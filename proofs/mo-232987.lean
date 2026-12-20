import OMAStatements.S_mo_232987
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

section Part1Section

/-!
# Part 1 of `mo-232987`: Spherical Integral Normalization, Hermitian Symmetry & Unitary Action

Proves for all `n ≥ 1`:
- `sphereInt 1 = 1` and `sphereInt (normSqPoly n * P) = sphereInt P`
- Hermitian symmetry `sphereInner P Q = starRingEnd ℂ (sphereInner Q P)`
- `unitaryAct` is a left group action (`1 · P = P`, `(U * V) · P = U · (V · P)`)
- Every unitary matrix `U` preserves `normSqPoly n`, preserves `IsBidegree j k`, and commutes
  with `complexLaplacian`.
-/

namespace OMA.S_mo_232987.Part1

private noncomputable def sphereWeight {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : ℂ :=
  if ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) then
    (((n - 1).factorial : ℂ) * ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ)) /
      (((n - 1 + ∑ i : Fin n, m (Sum.inl i)).factorial : ℂ))
  else 0

private lemma sphereInt_eq_finset_sum {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt P = ∑ m ∈ P.support, P.coeff m * sphereWeight m := rfl

private lemma sphereInt_zero {n : ℕ} :
    sphereInt (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
  simp [sphereInt]

private lemma sphereInt_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (P + Q) = sphereInt P + sphereInt Q := by
  classical
  simp only [sphereInt_eq_finset_sum]
  let S := P.support ∪ Q.support
  have hPQ : (P + Q).support ⊆ S := MvPolynomial.support_add
  have h1 : ∑ m ∈ (P + Q).support, (P + Q).coeff m * sphereWeight m =
      ∑ m ∈ S, (P + Q).coeff m * sphereWeight m := by
    refine Finset.sum_subset hPQ ?_
    intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  have h2 : ∑ m ∈ P.support, P.coeff m * sphereWeight m =
      ∑ m ∈ S, P.coeff m * sphereWeight m := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  have h3 : ∑ m ∈ Q.support, Q.coeff m * sphereWeight m =
      ∑ m ∈ S, Q.coeff m * sphereWeight m := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro m _ hm
    rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [MvPolynomial.coeff_add, add_mul]

private lemma sphereInt_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (∑ i ∈ s, f i) = ∑ i ∈ s, sphereInt (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [sphereInt_zero]
  · intro a s ha ih
    rw [Finset.sum_insert ha, sphereInt_add, ih, Finset.sum_insert ha]

private lemma sphereInt_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    sphereInt (MvPolynomial.monomial m c) = c * sphereWeight m := by
  classical
  rw [sphereInt_eq_finset_sum]
  by_cases hc : c = 0
  · subst hc
    simp
  · have hsup : (MvPolynomial.monomial m c).support = {m} := by
      ext d
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, hc, eq_comm]
    rw [hsup, Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

private lemma sphereInt_one {n : ℕ} :
    sphereInt (n := n) 1 = 1 := by
  have h1 : (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, sphereInt_monomial, one_mul]
  have hfac : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp [sphereWeight, hfac]

private lemma sphereInt_normSq_mul_monomial {n : ℕ} (hn : 1 ≤ n)
    (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    sphereInt (normSqPoly n * MvPolynomial.monomial m c) =
      sphereInt (MvPolynomial.monomial m c) := by
  let shift : Fin n → ((Fin n ⊕ Fin n) →₀ ℕ) :=
    fun i => m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1
  have hmul : normSqPoly n * MvPolynomial.monomial m c =
      ∑ i : Fin n, MvPolynomial.monomial (shift i) c := by
    rw [normSqPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [zVar, zbarVar, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
    congr 2
    show Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 + m = shift i
    dsimp [shift]
    abel
  rw [hmul, sphereInt_sum, sphereInt_monomial]
  simp_rw [sphereInt_monomial]
  rw [← Finset.mul_sum]
  congr 1
  by_cases hm : ∀ j : Fin n, m (Sum.inl j) = m (Sum.inr j)
  · have hm' : ∀ i j : Fin n, shift i (Sum.inl j) = shift i (Sum.inr j) := by
      intro i j
      simp only [shift, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, add_zero]
      rw [hm j]
    set d : ℕ := ∑ j : Fin n, m (Sum.inl j)
    have hsum_i : ∀ i : Fin n, ∑ j : Fin n, shift i (Sum.inl j) = d + 1 := by
      intro i
      have heq : (fun j : Fin n => shift i (Sum.inl j)) =
          (fun j : Fin n => m (Sum.inl j) + if i = j then 1 else 0) := by
        ext j
        simp [shift, Finsupp.add_apply, Finsupp.single_apply]
      rw [heq, Finset.sum_add_distrib]
      simp [d]
    have hprod_i : ∀ i : Fin n,
        (∏ j : Fin n, ((shift i (Sum.inl j)).factorial : ℂ)) =
        (((m (Sum.inl i) + 1 : ℕ) : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ)) := by
      intro i
      have hl := (Finset.mul_prod_erase Finset.univ
        (fun j : Fin n => ((shift i (Sum.inl j)).factorial : ℂ)) (Finset.mem_univ i)).symm
      have hr := (Finset.mul_prod_erase Finset.univ
        (fun j : Fin n => ((m (Sum.inl j)).factorial : ℂ)) (Finset.mem_univ i)).symm
      rw [hl, hr]
      have hrest :
          ∏ j ∈ Finset.univ.erase i, ((shift i (Sum.inl j)).factorial : ℂ) =
          ∏ j ∈ Finset.univ.erase i, ((m (Sum.inl j)).factorial : ℂ) := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
        simp [shift, Finsupp.add_apply, hne]
      rw [hrest, ← mul_assoc]
      congr 1
      have hi : shift i (Sum.inl i) = m (Sum.inl i) + 1 := by
        simp [shift, Finsupp.add_apply]
      rw [hi, Nat.factorial_succ, Nat.cast_mul]
    have hnd : n - 1 + (d + 1) = (n - 1 + d) + 1 := by omega
    have hterm : ∀ i : Fin n,
        sphereWeight (shift i) =
        (((m (Sum.inl i) + 1 : ℕ) : ℂ)) *
          ((((n - 1).factorial : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ)) /
            ((((n - 1 + d) + 1 : ℕ) : ℂ) * (((n - 1 + d).factorial : ℕ) : ℂ))) := by
      intro i
      rw [sphereWeight, if_pos (hm' i), hsum_i i, hprod_i i, hnd,
        Nat.factorial_succ, Nat.cast_mul]
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul]
    have hsum_coeff :
        (∑ i : Fin n, ((m (Sum.inl i) + 1 : ℕ) : ℂ)) = (((n - 1 + d) + 1 : ℕ) : ℂ) := by
      have hnat : ∑ i : Fin n, (m (Sum.inl i) + 1) = (n - 1 + d) + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        change d + n = n - 1 + d + 1
        omega
      rw [← Nat.cast_sum, hnat]
    rw [hsum_coeff]
    have hnz : ((((n - 1 + d) + 1 : ℕ) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [sphereWeight, if_pos hm]
    change (((n - 1 + d) + 1 : ℕ) : ℂ) *
      ((((n - 1).factorial : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ)) /
        ((((n - 1 + d) + 1 : ℕ) : ℂ) * (((n - 1 + d).factorial : ℕ) : ℂ))) =
      (((n - 1).factorial : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ)) /
        (((n - 1 + d).factorial : ℕ) : ℂ)
    field_simp [hnz]
  · have hm' : ∀ i : Fin n, ¬ (∀ j : Fin n, shift i (Sum.inl j) = shift i (Sum.inr j)) := by
      intro i h
      apply hm
      intro j
      have hj := h j
      simp only [shift, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, add_zero] at hj
      omega
    simp [sphereWeight, hm, hm']

private lemma sphereInt_normSq_mul {n : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (normSqPoly n * P) = sphereInt P := by
  refine MvPolynomial.induction_on' P ?_ ?_
  · intro m c
    exact sphereInt_normSq_mul_monomial hn m c
  · intro p q hp hq
    rw [mul_add, sphereInt_add, sphereInt_add, hp, hq]

private lemma polyConj_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (P + Q) = polyConj P + polyConj Q := by
  simp [polyConj]

private lemma polyConj_mul {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (P * Q) = polyConj P * polyConj Q := by
  simp [polyConj]

private lemma polyConj_polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (polyConj P) = P := by
  simp only [polyConj]
  rw [MvPolynomial.map_rename, MvPolynomial.map_map, MvPolynomial.rename_rename]
  have hswap : Sum.swap ∘ Sum.swap = (id : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
    ext x
    cases x <;> rfl
  have hstar : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext x
    simp
  rw [hswap, hstar, MvPolynomial.map_id, MvPolynomial.rename_id]
  rfl

private lemma sphereWeight_star {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) :
    starRingEnd ℂ (sphereWeight m) = sphereWeight m := by
  unfold sphereWeight
  split_ifs
  · simp [map_div₀, map_mul, map_prod]
  · simp

private lemma sphereInt_polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (polyConj P) = starRingEnd ℂ (sphereInt P) := by
  refine MvPolynomial.induction_on' P ?_ ?_
  · intro m c
    simp only [polyConj, MvPolynomial.map_monomial, MvPolynomial.rename_monomial,
      sphereInt_monomial, map_mul, sphereWeight_star]
    congr 1
    have hinj : Function.Injective (Sum.swap : Fin n ⊕ Fin n → Fin n ⊕ Fin n) :=
      (Equiv.sumComm (Fin n) (Fin n)).injective
    have hswap_inl : ∀ i : Fin n,
        Finsupp.mapDomain Sum.swap m (Sum.inl i) = m (Sum.inr i) := by
      intro i
      have h : (Sum.inl i : Fin n ⊕ Fin n) = Sum.swap (Sum.inr i) := rfl
      rw [h, Finsupp.mapDomain_apply hinj]
    have hswap_inr : ∀ i : Fin n,
        Finsupp.mapDomain Sum.swap m (Sum.inr i) = m (Sum.inl i) := by
      intro i
      have h : (Sum.inr i : Fin n ⊕ Fin n) = Sum.swap (Sum.inl i) := rfl
      rw [h, Finsupp.mapDomain_apply hinj]
    unfold sphereWeight
    have hiff : (∀ i : Fin n, Finsupp.mapDomain Sum.swap m (Sum.inl i) =
        Finsupp.mapDomain Sum.swap m (Sum.inr i)) ↔
        (∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i)) := by
      constructor
      · intro h i
        have hi := h i
        rw [hswap_inl, hswap_inr] at hi
        exact hi.symm
      · intro h i
        rw [hswap_inl, hswap_inr]
        exact (h i).symm
    by_cases hm : ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i)
    · rw [if_pos (hiff.mpr hm), if_pos hm]
      simp_rw [hswap_inl, ← hm]
    · rw [if_neg (mt hiff.mp hm), if_neg hm]
  · intro p q hp hq
    rw [polyConj_add, sphereInt_add, sphereInt_add, map_add, hp, hq]

private lemma sphereInner_conj_symm {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner P Q = starRingEnd ℂ (sphereInner Q P) := by
  rw [sphereInner, sphereInner, ← sphereInt_polyConj, polyConj_mul, polyConj_polyConj, mul_comm]

private lemma unitaryAct_one {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    unitaryAct (1 : Matrix (Fin n) (Fin n) ℂ) P = P := by
  unfold unitaryAct
  have h : MvPolynomial.aeval
      (Sum.elim
        (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ ((1 : Matrix (Fin n) (Fin n) ℂ) l i) • zVar l)
        (fun i : Fin n => ∑ l : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) l i • zbarVar l)) =
      AlgHom.id ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ) := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i =>
      simp [Matrix.one_apply, zVar]
    | inr i =>
      simp [Matrix.one_apply, zbarVar]
  exact congrArg (fun f => f P) h

private lemma unitaryAct_mul {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    unitaryAct (U * V) P = unitaryAct U (unitaryAct V P) := by
  unfold unitaryAct
  let fUV : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval
      (Sum.elim
        (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ ((U * V) l i) • zVar l)
        (fun i : Fin n => ∑ l : Fin n, (U * V) l i • zbarVar l))
  let fU : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval
      (Sum.elim
        (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l)
        (fun i : Fin n => ∑ l : Fin n, U l i • zbarVar l))
  let fV : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval
      (Sum.elim
        (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ (V l i) • zVar l)
        (fun i : Fin n => ∑ l : Fin n, V l i • zbarVar l))
  have h : fUV = fU.comp fV := by
    apply MvPolynomial.algHom_ext
    intro v
    cases v with
    | inl i =>
      simp only [fUV, fU, fV, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl,
        Matrix.mul_apply, map_sum, map_mul, map_smul, zVar]
      simp_rw [Finset.sum_smul, Finset.smul_sum, mul_comm (starRingEnd ℂ (U _ _)), mul_smul]
      exact Finset.sum_comm
    | inr i =>
      simp only [fUV, fU, fV, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr,
        Matrix.mul_apply, map_sum, map_smul, zbarVar]
      simp_rw [Finset.sum_smul, Finset.smul_sum, mul_comm (U _ _), mul_smul]
      exact Finset.sum_comm
  exact congrArg (fun g => g P) h

private lemma unitaryAct_normSq {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : IsUnitary U) :
    unitaryAct U (normSqPoly n) = normSqPoly n := by
  unfold unitaryAct normSqPoly
  rw [map_sum]
  have hexp : ∀ i : Fin n,
      MvPolynomial.aeval
        (Sum.elim
          (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l)
          (fun i : Fin n => ∑ l : Fin n, U l i • zbarVar l))
        (zVar i * zbarVar i) =
      ∑ l : Fin n, ∑ m : Fin n, (U m i * starRingEnd ℂ (U l i)) • (zVar l * zbarVar m) := by
    intro i
    simp only [map_mul, zVar, zbarVar, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin n,
      (∑ i : Fin n, (U m i * starRingEnd ℂ (U l i)) • (zVar l * zbarVar m)) =
        (if m = l then (1 : ℂ) else 0) • (zVar l * zbarVar m) := by
    intro m
    rw [← Finset.sum_smul]
    congr 1
    have hml : (U * matConjTrans U) m l = (1 : Matrix (Fin n) (Fin n) ℂ) m l :=
      congrArg (fun M => M m l) hU.2
    rw [Matrix.mul_apply, Matrix.one_apply] at hml
    simpa [matConjTrans] using hml
  simp_rw [hinner]
  simp

private lemma isBidegree_zero {n j k : ℕ} :
    IsBidegree (n := n) j k 0 := by
  intro m hm
  simp at hm

private lemma isBidegree_add {n j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) :
    IsBidegree j k (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma isBidegree_sum {n j k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (hf : ∀ i ∈ s, IsBidegree j k (f i)) :
    IsBidegree j k (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; exact isBidegree_zero
  · intro a s ha ih hfs
    rw [Finset.sum_insert ha]
    exact isBidegree_add (hfs a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfs i (Finset.mem_insert_of_mem hi)))

private lemma isBidegree_smul {n j k : ℕ} (c : ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) :
    IsBidegree j k (c • P) := by
  intro m hm
  exact hP m (MvPolynomial.support_smul hm)

private lemma isBidegree_C {n : ℕ} (c : ℂ) :
    IsBidegree (n := n) 0 0 (MvPolynomial.C c) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_cases hm0 : 0 = m
  · subst hm0
    simp
  · simp [hm0] at hm

private lemma isBidegree_mul {n j₁ k₁ j₂ k₂ : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j₁ k₁ P) (hQ : IsBidegree j₂ k₂ Q) :
    IsBidegree (j₁ + j₂) (k₁ + k₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hP m₁ hm₁
  have h2 := hQ m₂ hm₂
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩

private lemma isBidegree_pow {n j k r : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) :
    IsBidegree (r * j) (r * k) (P ^ r) := by
  induction r with
  | zero =>
    simpa [MvPolynomial.C_1] using isBidegree_C (n := n) (1 : ℂ)
  | succ r ih =>
    rw [pow_succ]
    have hmul := isBidegree_mul ih hP
    simpa [Nat.succ_mul] using hmul

private lemma isBidegree_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (j k : ι → ℕ) (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (hf : ∀ i ∈ s, IsBidegree (j i) (k i) (f i)) :
    IsBidegree (∑ i ∈ s, j i) (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _
    simpa [MvPolynomial.C_1] using isBidegree_C (n := n) (1 : ℂ)
  · intro a s ha ih hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact isBidegree_mul (hfs a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfs i (Finset.mem_insert_of_mem hi)))

private lemma isBidegree_zVar {n : ℕ} (i : Fin n) :
    IsBidegree 1 0 (zVar i) := by
  intro m hm
  have hm' : m = Finsupp.single (Sum.inl i) 1 := by
    have h := MvPolynomial.support_X (R := ℂ) (σ := Fin n ⊕ Fin n) (n := Sum.inl i)
    rw [zVar, h] at hm
    exact Finset.mem_singleton.mp hm
  subst hm'
  simp [Finsupp.single_apply]

private lemma isBidegree_zbarVar {n : ℕ} (i : Fin n) :
    IsBidegree 0 1 (zbarVar i) := by
  intro m hm
  have hm' : m = Finsupp.single (Sum.inr i) 1 := by
    have h := MvPolynomial.support_X (R := ℂ) (σ := Fin n ⊕ Fin n) (n := Sum.inr i)
    rw [zbarVar, h] at hm
    exact Finset.mem_singleton.mp hm
  subst hm'
  simp [Finsupp.single_apply]

private lemma isBidegree_unitaryAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    {j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : IsBidegree j k P) :
    IsBidegree j k (unitaryAct U P) := by
  rw [MvPolynomial.as_sum P, unitaryAct, map_sum]
  refine isBidegree_sum P.support _ ?_
  intro m hm
  have hmk := hP m hm
  let f : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval
      (Sum.elim
        (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l)
        (fun i : Fin n => ∑ l : Fin n, U l i • zbarVar l))
  change IsBidegree j k (f (MvPolynomial.monomial m (P.coeff m)))
  rw [MvPolynomial.monomial_eq, map_mul]
  have hprod_eq :
      f (m.prod fun v e => MvPolynomial.X v ^ e) =
      (∏ i : Fin n, (∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l) ^ m (Sum.inl i)) *
      (∏ i : Fin n, (∑ l : Fin n, U l i • zbarVar l) ^ m (Sum.inr i)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, map_mul,
      map_prod, map_prod]
    simp [f]
  rw [hprod_eq]
  have h1 : IsBidegree (∑ i : Fin n, m (Sum.inl i)) (∑ _ : Fin n, 0)
      (∏ i : Fin n, (∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l) ^ m (Sum.inl i)) := by
    refine isBidegree_prod Finset.univ (fun i => m (Sum.inl i)) (fun _ => 0) _ ?_
    intro i _
    have hlin : IsBidegree 1 0 (∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l) :=
      isBidegree_sum Finset.univ _ (fun l _ => isBidegree_smul _ (isBidegree_zVar l))
    simpa using isBidegree_pow (r := m (Sum.inl i)) hlin
  have h2 : IsBidegree (∑ _ : Fin n, 0) (∑ i : Fin n, m (Sum.inr i))
      (∏ i : Fin n, (∑ l : Fin n, U l i • zbarVar l) ^ m (Sum.inr i)) := by
    refine isBidegree_prod Finset.univ (fun _ => 0) (fun i => m (Sum.inr i)) _ ?_
    intro i _
    have hlin : IsBidegree 0 1 (∑ l : Fin n, U l i • zbarVar l) :=
      isBidegree_sum Finset.univ _ (fun l _ => isBidegree_smul _ (isBidegree_zbarVar l))
    simpa using isBidegree_pow (r := m (Sum.inr i)) hlin
  have h12 := isBidegree_mul h1 h2
  have hC : IsBidegree 0 0 (f (MvPolynomial.C (P.coeff m))) := by
    simpa [f] using isBidegree_C (n := n) (P.coeff m)
  have hall := isBidegree_mul hC h12
  simpa [hmk.1, hmk.2] using hall

private lemma pderiv_inl_unitaryAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (l : Fin n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial.pderiv (Sum.inl l) (unitaryAct U P) =
      ∑ i : Fin n, starRingEnd ℂ (U l i) • unitaryAct U (MvPolynomial.pderiv (Sum.inl i) P) := by
  refine MvPolynomial.induction_on (motive := fun P =>
      MvPolynomial.pderiv (Sum.inl l) (unitaryAct U P) =
        ∑ i : Fin n, starRingEnd ℂ (U l i) • unitaryAct U (MvPolynomial.pderiv (Sum.inl i) P))
    P ?_ ?_ ?_
  · intro c
    simp [unitaryAct]
  · intro p q hp hq
    simp only [unitaryAct, map_add, smul_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  · intro p v hp
    have hleib : ∀ (a : Fin n ⊕ Fin n) (f g : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        MvPolynomial.pderiv a (f * g) =
          f * MvPolynomial.pderiv a g + g * MvPolynomial.pderiv a f := by
      intro a f g
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
    rw [unitaryAct, map_mul, hleib]
    change unitaryAct U p * MvPolynomial.pderiv (Sum.inl l) (unitaryAct U (MvPolynomial.X v)) +
        unitaryAct U (MvPolynomial.X v) * MvPolynomial.pderiv (Sum.inl l) (unitaryAct U p) =
      ∑ i : Fin n, starRingEnd ℂ (U l i) •
        unitaryAct U (MvPolynomial.pderiv (Sum.inl i) (p * MvPolynomial.X v))
    rw [hp]
    have hrhs : ∀ i : Fin n,
        starRingEnd ℂ (U l i) •
          unitaryAct U (MvPolynomial.pderiv (Sum.inl i) (p * MvPolynomial.X v)) =
        starRingEnd ℂ (U l i) •
          (unitaryAct U p * unitaryAct U (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X v))) +
        starRingEnd ℂ (U l i) •
          (unitaryAct U (MvPolynomial.X v) * unitaryAct U (MvPolynomial.pderiv (Sum.inl i) p)) := by
      intro i
      rw [hleib, unitaryAct, map_add, map_mul, map_mul, smul_add]; rfl
    simp_rw [hrhs]
    rw [Finset.sum_add_distrib]
    have h2 :
        unitaryAct U (MvPolynomial.X v) *
          (∑ i : Fin n, starRingEnd ℂ (U l i) • unitaryAct U (MvPolynomial.pderiv (Sum.inl i) p)) =
        ∑ i : Fin n, starRingEnd ℂ (U l i) •
          (unitaryAct U (MvPolynomial.X v) * unitaryAct U (MvPolynomial.pderiv (Sum.inl i) p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Algebra.mul_smul_comm]
    rw [h2]
    congr 1
    cases v with
    | inl j =>
      have hL : MvPolynomial.pderiv (Sum.inl l) (unitaryAct U (MvPolynomial.X (Sum.inl j))) =
          MvPolynomial.C (starRingEnd ℂ (U l j)) := by
        simp [unitaryAct, zVar, MvPolynomial.pderiv_X, Pi.single_apply, Algebra.smul_def]
      have hR : (∑ i : Fin n, starRingEnd ℂ (U l i) •
          (unitaryAct U p * unitaryAct U (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl j))))) =
          starRingEnd ℂ (U l j) • unitaryAct U p := by
        have hterm : ∀ i : Fin n,
            starRingEnd ℂ (U l i) •
              (unitaryAct U p * unitaryAct U (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inl j)))) =
            if i = j then starRingEnd ℂ (U l j) • unitaryAct U p else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp [MvPolynomial.pderiv_X, unitaryAct]
          · have hne : (Sum.inl j : Fin n ⊕ Fin n) ≠ Sum.inl i := by
              intro h; exact hij (Sum.inl.inj h).symm
            simp [MvPolynomial.pderiv_X, hne, hij, unitaryAct]
        simp_rw [hterm]
        simp
      rw [hL, hR, Algebra.smul_def, mul_comm]; rfl
    | inr j =>
      have hL : MvPolynomial.pderiv (Sum.inl l) (unitaryAct U (MvPolynomial.X (Sum.inr j))) = 0 := by
        simp [unitaryAct, zbarVar, MvPolynomial.pderiv_X]
      have hR : ∀ i : Fin n,
          MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
        intro i
        simp [MvPolynomial.pderiv_X]
      rw [hL]; simp [hR, unitaryAct]

private lemma pderiv_inr_unitaryAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (l : Fin n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial.pderiv (Sum.inr l) (unitaryAct U P) =
      ∑ i : Fin n, U l i • unitaryAct U (MvPolynomial.pderiv (Sum.inr i) P) := by
  refine MvPolynomial.induction_on (motive := fun P =>
      MvPolynomial.pderiv (Sum.inr l) (unitaryAct U P) =
        ∑ i : Fin n, U l i • unitaryAct U (MvPolynomial.pderiv (Sum.inr i) P))
    P ?_ ?_ ?_
  · intro c
    simp [unitaryAct]
  · intro p q hp hq
    simp only [unitaryAct, map_add, smul_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  · intro p v hp
    have hleib : ∀ (a : Fin n ⊕ Fin n) (f g : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        MvPolynomial.pderiv a (f * g) =
          f * MvPolynomial.pderiv a g + g * MvPolynomial.pderiv a f := by
      intro a f g
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm]
    rw [unitaryAct, map_mul, hleib]
    change unitaryAct U p * MvPolynomial.pderiv (Sum.inr l) (unitaryAct U (MvPolynomial.X v)) +
        unitaryAct U (MvPolynomial.X v) * MvPolynomial.pderiv (Sum.inr l) (unitaryAct U p) =
      ∑ i : Fin n, U l i •
        unitaryAct U (MvPolynomial.pderiv (Sum.inr i) (p * MvPolynomial.X v))
    rw [hp]
    have hrhs : ∀ i : Fin n,
        U l i • unitaryAct U (MvPolynomial.pderiv (Sum.inr i) (p * MvPolynomial.X v)) =
        U l i •
          (unitaryAct U p * unitaryAct U (MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.X v))) +
        U l i •
          (unitaryAct U (MvPolynomial.X v) * unitaryAct U (MvPolynomial.pderiv (Sum.inr i) p)) := by
      intro i
      rw [hleib, unitaryAct, map_add, map_mul, map_mul, smul_add]; rfl
    simp_rw [hrhs]
    rw [Finset.sum_add_distrib]
    have h2 :
        unitaryAct U (MvPolynomial.X v) *
          (∑ i : Fin n, U l i • unitaryAct U (MvPolynomial.pderiv (Sum.inr i) p)) =
        ∑ i : Fin n, U l i •
          (unitaryAct U (MvPolynomial.X v) * unitaryAct U (MvPolynomial.pderiv (Sum.inr i) p)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Algebra.mul_smul_comm]
    rw [h2]
    congr 1
    cases v with
    | inl j =>
      have hL : MvPolynomial.pderiv (Sum.inr l) (unitaryAct U (MvPolynomial.X (Sum.inl j))) = 0 := by
        simp [unitaryAct, zVar, MvPolynomial.pderiv_X]
      have hR : ∀ i : Fin n,
          MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.X (Sum.inl j) : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
        intro i
        simp [MvPolynomial.pderiv_X]
      rw [hL]; simp [hR, unitaryAct]
    | inr j =>
      have hL : MvPolynomial.pderiv (Sum.inr l) (unitaryAct U (MvPolynomial.X (Sum.inr j))) =
          MvPolynomial.C (U l j) := by
        simp [unitaryAct, zbarVar, MvPolynomial.pderiv_X, Pi.single_apply, Algebra.smul_def]
      have hR : (∑ i : Fin n, U l i •
          (unitaryAct U p * unitaryAct U (MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.X (Sum.inr j))))) =
          U l j • unitaryAct U p := by
        have hterm : ∀ i : Fin n,
            U l i •
              (unitaryAct U p * unitaryAct U (MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.X (Sum.inr j)))) =
            if i = j then U l j • unitaryAct U p else 0 := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp [MvPolynomial.pderiv_X, unitaryAct]
          · have hne : (Sum.inr j : Fin n ⊕ Fin n) ≠ Sum.inr i := by
              intro h; exact hij (Sum.inr.inj h).symm
            simp [MvPolynomial.pderiv_X, hne, hij, unitaryAct]
        simp_rw [hterm]
        simp
      rw [hL, hR, Algebra.smul_def, mul_comm]; rfl

private lemma complexLaplacian_unitaryAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : IsUnitary U) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (unitaryAct U P) = unitaryAct U (complexLaplacian P) := by
  unfold complexLaplacian
  have hstep : ∀ l : Fin n,
      MvPolynomial.pderiv (Sum.inl l) (MvPolynomial.pderiv (Sum.inr l) (unitaryAct U P)) =
      ∑ i : Fin n, ∑ j : Fin n,
        (U l i * starRingEnd ℂ (U l j)) •
          unitaryAct U (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr i) P)) := by
    intro l
    rw [pderiv_inr_unitaryAct, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Derivation.map_smul, pderiv_inl_unitaryAct, Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [smul_smul]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hmid : ∀ i : Fin n,
      (∑ l : Fin n, ∑ j : Fin n,
        (U l i * starRingEnd ℂ (U l j)) •
          unitaryAct U (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr i) P))) =
      unitaryAct U (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr i) P)) := by
    intro i
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin n,
        (∑ l : Fin n, (U l i * starRingEnd ℂ (U l j)) •
          unitaryAct U (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr i) P))) =
        (if j = i then (1 : ℂ) else 0) •
          unitaryAct U (MvPolynomial.pderiv (Sum.inl j) (MvPolynomial.pderiv (Sum.inr i) P)) := by
      intro j
      rw [← Finset.sum_smul]
      congr 1
      have hji : (matConjTrans U * U) j i = (1 : Matrix (Fin n) (Fin n) ℂ) j i :=
        congrArg (fun M => M j i) hU.1
      rw [Matrix.mul_apply, Matrix.one_apply] at hji
      have hji' : ∑ l : Fin n, U l i * starRingEnd ℂ (U l j) = if j = i then 1 else 0 := by
        rw [← hji]
        refine Finset.sum_congr rfl ?_
        intro l _
        rw [matConjTrans, Matrix.of_apply, mul_comm]
      exact hji'
    simp_rw [hinner]
    simp
  simp_rw [hmid]
  rw [unitaryAct, map_sum]
  rfl

theorem part1_spherical_integral_and_unitary_action :
    ∀ (n : ℕ), 1 ≤ n →
      sphereInt (n := n) 1 = 1 ∧
      (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ, sphereInt (normSqPoly n * P) = sphereInt P) ∧
      (∀ P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ,
        sphereInner P Q = starRingEnd ℂ (sphereInner Q P)) ∧
      (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ, unitaryAct (1 : Matrix (Fin n) (Fin n) ℂ) P = P) ∧
      (∀ (U V : Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        unitaryAct (U * V) P = unitaryAct U (unitaryAct V P)) ∧
      (∀ (U : Matrix (Fin n) (Fin n) ℂ), IsUnitary U →
        unitaryAct U (normSqPoly n) = normSqPoly n ∧
        (∀ j k P, IsBidegree j k P → IsBidegree j k (unitaryAct U P)) ∧
        (∀ P, complexLaplacian (unitaryAct U P) = unitaryAct U (complexLaplacian P))) := by
  intro n hn
  refine ⟨sphereInt_one, sphereInt_normSq_mul hn, sphereInner_conj_symm,
    unitaryAct_one, unitaryAct_mul, fun U hU =>
      ⟨unitaryAct_normSq U hU, fun _ _ _ hP => isBidegree_unitaryAct U hP,
       complexLaplacian_unitaryAct U hU⟩⟩

end OMA.S_mo_232987.Part1

end Part1Section

section Part2Section

namespace OMA.S_mo_232987.Part2

open OMA.S_mo_232987

/-! ### Section 1: Basic `sphereInt`, `polyConj`, `sphereInner`, and `IsBidegree` helpers -/

private lemma sum_swap_injective {α β : Type*} : Function.Injective (@Sum.swap α β) := by
  intro x y h
  cases x <;> cases y <;> simp_all

private lemma re_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_re, ih]

private lemma im_sum_local {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Complex.add_im, ih]

private lemma pderiv_mul_local {σ : Type*} (i : σ) (P Q : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (P * Q) =
      MvPolynomial.pderiv i P * Q + P * MvPolynomial.pderiv i Q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (MvPolynomial.pderiv i P) Q]

private lemma pderiv_smul_local {σ : Type*} (i : σ) (c : ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (c • P) = c • MvPolynomial.pderiv i P := by
  rw [MvPolynomial.smul_eq_C_mul, pderiv_mul_local, MvPolynomial.pderiv_C, zero_mul, zero_add,
    ← MvPolynomial.smul_eq_C_mul]

private noncomputable def sphereWeight (n : ℕ) (m : (Fin n ⊕ Fin n) →₀ ℕ) : ℂ :=
  if ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) then
    (((n - 1).factorial : ℂ) * ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ)) /
      (((n - 1 + ∑ i : Fin n, m (Sum.inl i)).factorial : ℂ))
  else 0

private lemma sphereInt_eq_sum_of_subset {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)) (hs : P.support ⊆ s) :
    sphereInt P = ∑ m ∈ s, P.coeff m * sphereWeight n m := by
  unfold sphereInt sphereWeight
  exact Finset.sum_subset hs (fun m _ hm => by
    have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.1 hm
    simp [h0])

private lemma sphereInt_zero {n : ℕ} : sphereInt (n := n) 0 = 0 := by
  simp [sphereInt]

private lemma sphereInt_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (P + Q) = sphereInt P + sphereInt Q := by
  have h1 : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [sphereInt_eq_sum_of_subset (P + Q) (P.support ∪ Q.support) h1,
    sphereInt_eq_sum_of_subset P (P.support ∪ Q.support) Finset.subset_union_left,
    sphereInt_eq_sum_of_subset Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_mul]

private lemma sphereInt_sub {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (P - Q) = sphereInt P - sphereInt Q := by
  have h := sphereInt_add (P - Q) Q
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma sphereInt_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (c • P) = c * sphereInt P := by
  rw [sphereInt_eq_sum_of_subset (c • P) P.support MvPolynomial.support_smul,
    sphereInt_eq_sum_of_subset P P.support Finset.Subset.rfl, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma sphereInt_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (∑ i ∈ s, f i) = ∑ i ∈ s, sphereInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereInt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sphereInt_add, ih]

private lemma sphereInt_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    sphereInt (MvPolynomial.monomial m c) = c * sphereWeight n m := by
  rw [sphereInt_eq_sum_of_subset (MvPolynomial.monomial m c) {m} MvPolynomial.support_monomial_subset]
  simp

private lemma sphereInt_normSqPoly_mul {n : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (normSqPoly n * P) = sphereInt P := by
  rw [P.as_sum, Finset.mul_sum, sphereInt_sum, sphereInt_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold normSqPoly zVar zbarVar
  rw [Finset.sum_mul, sphereInt_sum, sphereInt_monomial]
  have hterm : ∀ i : Fin n,
      sphereInt (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) *
        MvPolynomial.monomial m (P.coeff m)) =
      P.coeff m * sphereWeight n
        (m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) := by
    intro i
    have hm : MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) *
        MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.monomial
          (m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ))
          (P.coeff m) := by
      simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      congr 1
      rw [add_comm _ m, ← add_assoc]
    rw [hm, sphereInt_monomial]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  by_cases hdiag : ∀ l : Fin n, m (Sum.inl l) = m (Sum.inr l)
  · have hdiag_i : ∀ i : Fin n,
        ∀ l : Fin n,
          ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl l) =
          ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inr l) := by
      intro i l
      simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, add_zero]
      rw [hdiag l]
    have hsum_i : ∀ i : Fin n,
        (∑ l : Fin n,
          ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl l)) =
        (∑ l : Fin n, m (Sum.inl l)) + 1 := by
      intro i
      simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, reduceCtorEq,
        ↓reduceIte, add_zero, Finset.sum_add_distrib]
      simp
    have hprod_i : ∀ i : Fin n,
        (∏ l : Fin n,
          ((((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
            (Sum.inl l)).factorial : ℂ)) =
        (∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ)) * (((m (Sum.inl i) : ℂ) + 1)) := by
      intro i
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hi : ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl i) =
          m (Sum.inl i) + 1 := by
        simp
      have hrest :
          (∏ l ∈ Finset.univ.erase i,
            ((((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
              (Sum.inl l)).factorial : ℂ)) =
          (∏ l ∈ Finset.univ.erase i, ((m (Sum.inl l)).factorial : ℂ)) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hli : i ≠ l := (Finset.mem_erase.1 hl).1.symm
        simp [hli]
      rw [hi, hrest, Nat.factorial_succ]
      push_cast
      ring
    set d := ∑ l : Fin n, m (Sum.inl l)
    have hden_eq : n - 1 + (d + 1) = (n - 1 + d) + 1 := by omega
    have hnd_ne : ((n - 1 + d + 1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n - 1 + d)
    have hstep : ∀ i : Fin n,
        sphereWeight n (m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) =
        sphereWeight n m * (((m (Sum.inl i) : ℂ) + 1) * (((n - 1 + d + 1 : ℕ) : ℂ)⁻¹)) := by
      intro i
      unfold sphereWeight
      rw [if_pos (hdiag_i i), if_pos hdiag, hsum_i i, hprod_i i, hden_eq, Nat.factorial_succ]
      rw [show (∑ l : Fin n, m (Sum.inl l)) = d from rfl]
      rw [Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
    have hnum : (∑ i : Fin n, ((m (Sum.inl i) : ℂ) + 1)) = ((n - 1 + d + 1 : ℕ) : ℂ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      have hcast : (∑ i : Fin n, (m (Sum.inl i) : ℂ)) = (d : ℂ) := by
        simp [d]
      rw [hcast]
      have hnat : n - 1 + d + 1 = d + n := by omega
      rw [hnat]
      push_cast
      rfl
    rw [hnum, mul_inv_cancel₀ hnd_ne, mul_one]
  · unfold sphereWeight
    rw [if_neg hdiag]
    apply Finset.sum_eq_zero
    intro i _
    have hnot : ¬ ∀ l : Fin n,
        ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl l) =
        ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inr l) := by
      intro hall
      apply hdiag
      intro l
      have hl := hall l
      simp only [Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, add_zero] at hl
      by_cases hli : i = l <;> simp [hli] at hl <;> omega
    rw [if_neg hnot]

private lemma sphereInt_normSqPoly_pow_mul {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (normSqPoly n ^ r * P) = sphereInt P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, mul_comm (normSqPoly n) P, ← mul_assoc, mul_comm (normSqPoly n ^ r * P),
      sphereInt_normSqPoly_mul hn, ih]

private lemma polyConj_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (P + Q) = polyConj P + polyConj Q := by
  simp [polyConj]

private lemma polyConj_sub {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (P - Q) = polyConj P - polyConj Q := by
  simp [polyConj]

private lemma polyConj_mul {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (P * Q) = polyConj P * polyConj Q := by
  simp [polyConj]

private lemma polyConj_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (c • P) = starRingEnd ℂ c • polyConj P := by
  rw [MvPolynomial.smul_eq_C_mul, polyConj_mul, MvPolynomial.smul_eq_C_mul]
  simp [polyConj]

private lemma polyConj_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (∑ i ∈ s, f i) = ∑ i ∈ s, polyConj (f i) := by
  simp [polyConj]

private lemma polyConj_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    polyConj (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m.mapDomain Sum.swap) (starRingEnd ℂ c) := by
  simp [polyConj, MvPolynomial.map_monomial, MvPolynomial.rename_monomial]

private lemma polyConj_polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (polyConj P) = P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [polyConj_sum, polyConj_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [polyConj_monomial, polyConj_monomial, starRingEnd_self_apply, ← Finsupp.mapDomain_comp]
  have hswap : Sum.swap ∘ Sum.swap = (id : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
    funext x
    cases x <;> rfl
  rw [hswap, Finsupp.mapDomain_id]

private lemma polyConj_normSqPoly {n : ℕ} :
    polyConj (normSqPoly n) = normSqPoly n := by
  unfold normSqPoly zVar zbarVar
  rw [polyConj_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [polyConj, mul_comm]

private lemma sphereWeight_conj {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) :
    starRingEnd ℂ (sphereWeight n m) = sphereWeight n m := by
  unfold sphereWeight
  split_ifs <;> simp

private lemma sphereWeight_swap {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) :
    sphereWeight n (m.mapDomain Sum.swap) = sphereWeight n m := by
  have hswap_inl : ∀ i : Fin n, m.mapDomain Sum.swap (Sum.inl i) = m (Sum.inr i) := by
    intro i
    have := Finsupp.mapDomain_apply sum_swap_injective m (Sum.inr i)
    simpa using this
  have hswap_inr : ∀ i : Fin n, m.mapDomain Sum.swap (Sum.inr i) = m (Sum.inl i) := by
    intro i
    have := Finsupp.mapDomain_apply sum_swap_injective m (Sum.inl i)
    simpa using this
  unfold sphereWeight
  by_cases hdiag : ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i)
  · have hdiag' : ∀ i : Fin n,
        m.mapDomain Sum.swap (Sum.inl i) = m.mapDomain Sum.swap (Sum.inr i) := by
      intro i
      rw [hswap_inl, hswap_inr, hdiag i]
    rw [if_pos hdiag', if_pos hdiag]
    have hprod : (∏ i : Fin n, (((m.mapDomain Sum.swap (Sum.inl i)).factorial : ℂ))) =
        ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hswap_inl i, hdiag i]
    have hsum : (∑ i : Fin n, m.mapDomain Sum.swap (Sum.inl i)) = ∑ i : Fin n, m (Sum.inl i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hswap_inl i, hdiag i]
    rw [hprod, hsum]
  · have hdiag' : ¬ ∀ i : Fin n,
        m.mapDomain Sum.swap (Sum.inl i) = m.mapDomain Sum.swap (Sum.inr i) := by
      intro hall
      apply hdiag
      intro i
      have hi := hall i
      rw [hswap_inl, hswap_inr] at hi
      exact hi.symm
    rw [if_neg hdiag', if_neg hdiag]

private lemma sphereInt_polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (polyConj P) = starRingEnd ℂ (sphereInt P) := by
  rw [P.as_sum, polyConj_sum, sphereInt_sum, sphereInt_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [polyConj_monomial, sphereInt_monomial, sphereInt_monomial, map_mul,
    sphereWeight_swap, sphereWeight_conj]

private lemma sphereInner_symm {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner P Q = starRingEnd ℂ (sphereInner Q P) := by
  unfold sphereInner
  rw [← sphereInt_polyConj, polyConj_mul, polyConj_polyConj, mul_comm]

private lemma sphereInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner (∑ i ∈ s, f i) Q = ∑ i ∈ s, sphereInner (f i) Q := by
  unfold sphereInner
  rw [Finset.sum_mul, sphereInt_sum]

private lemma sphereInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner P (∑ i ∈ s, f i) = ∑ i ∈ s, sphereInner P (f i) := by
  unfold sphereInner
  rw [polyConj_sum, Finset.mul_sum, sphereInt_sum]

private lemma sphereInner_smul_right {n : ℕ} (c : ℂ) (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner P (c • Q) = starRingEnd ℂ c * sphereInner P Q := by
  unfold sphereInner
  rw [polyConj_smul, mul_smul_comm, sphereInt_smul]

private lemma sphereInner_normSqPoly_pow_left {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner (normSqPoly n ^ r * P) Q = sphereInner P Q := by
  unfold sphereInner
  rw [mul_assoc, sphereInt_normSqPoly_pow_mul hn]

/-! ### Section 2: Fischer inner product, adjointness, and harmonic decomposition -/

private noncomputable def fischerWeight {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : ℂ :=
  ∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℂ)

private lemma ofReal_prod_local {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∏ i ∈ s, f i : ℝ) : ℂ) = ∏ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Complex.ofReal_mul, ih]

private lemma fischerWeight_eq_ofReal {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) :
    fischerWeight m =
      Complex.ofReal (∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℝ)) := by
  unfold fischerWeight
  rw [ofReal_prod_local]
  apply Finset.prod_congr rfl
  intro i _
  simp

private noncomputable def fischerInner {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  ∑ m ∈ P.support, fischerWeight m * P.coeff m * starRingEnd ℂ (Q.coeff m)

private lemma fischerInner_eq_sum_of_subset {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)) (hs : P.support ⊆ s) :
    fischerInner P Q = ∑ m ∈ s, fischerWeight m * P.coeff m * starRingEnd ℂ (Q.coeff m) := by
  unfold fischerInner
  exact Finset.sum_subset hs (fun m _ hm => by
    have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.1 hm
    simp [h0])

private lemma fischerInner_zero_right {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P 0 = 0 := by
  simp [fischerInner]

private lemma fischerInner_add_left {n : ℕ} (P₁ P₂ Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner (P₁ + P₂) Q = fischerInner P₁ Q + fischerInner P₂ Q := by
  rw [fischerInner_eq_sum_of_subset (P₁ + P₂) Q (P₁.support ∪ P₂.support) MvPolynomial.support_add,
    fischerInner_eq_sum_of_subset P₁ Q (P₁.support ∪ P₂.support) Finset.subset_union_left,
    fischerInner_eq_sum_of_subset P₂ Q (P₁.support ∪ P₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add]
  ring

private lemma fischerInner_add_right {n : ℕ} (P Q₁ Q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P (Q₁ + Q₂) = fischerInner P Q₁ + fischerInner P Q₂ := by
  unfold fischerInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, map_add]
  ring

private lemma fischerInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner (∑ i ∈ s, f i) Q = ∑ i ∈ s, fischerInner (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fischerInner_add_left, ih]

private lemma fischerInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P (∑ i ∈ s, f i) = ∑ i ∈ s, fischerInner P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fischerInner_add_right, ih]

private lemma fischerInner_smul_right {n : ℕ} (c : ℂ) (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P (c • Q) = starRingEnd ℂ c * fischerInner P Q := by
  unfold fischerInner
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul]
  ring

private lemma fischerInner_monomial {n : ℕ} (m m' : (Fin n ⊕ Fin n) →₀ ℕ) (c d : ℂ) :
    fischerInner (MvPolynomial.monomial m c) (MvPolynomial.monomial m' d) =
      if m = m' then fischerWeight m * c * starRingEnd ℂ d else 0 := by
  rw [fischerInner_eq_sum_of_subset (MvPolynomial.monomial m c) (MvPolynomial.monomial m' d)
    {m} MvPolynomial.support_monomial_subset]
  simp only [Finset.sum_singleton, MvPolynomial.coeff_monomial, ↓reduceIte]
  by_cases h : m = m'
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma fischerInner_symm {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P Q = starRingEnd ℂ (fischerInner Q P) := by
  rw [fischerInner_eq_sum_of_subset P Q (P.support ∪ Q.support) Finset.subset_union_left,
    fischerInner_eq_sum_of_subset Q P (P.support ∪ Q.support) Finset.subset_union_right, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hw : starRingEnd ℂ (fischerWeight m) = fischerWeight m := by
    unfold fischerWeight
    simp
  simp only [map_mul, hw, starRingEnd_self_apply]
  ring

private lemma fischerInner_self_re_im {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    0 ≤ (fischerInner P P).re ∧ (fischerInner P P).im = 0 := by
  have hterm : ∀ m : (Fin n ⊕ Fin n) →₀ ℕ,
      (fischerWeight m * P.coeff m * starRingEnd ℂ (P.coeff m)).re =
        (∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℝ)) *
          ((P.coeff m).re * (P.coeff m).re + (P.coeff m).im * (P.coeff m).im) ∧
      (fischerWeight m * P.coeff m * starRingEnd ℂ (P.coeff m)).im = 0 := by
    intro m
    rw [fischerWeight_eq_ofReal m]
    set w : ℝ := ∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℝ)
    constructor
    · simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    · simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
  unfold fischerInner
  rw [re_sum_local, im_sum_local]
  constructor
  · apply Finset.sum_nonneg
    intro m _
    rw [(hterm m).1]
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
    · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  · apply Finset.sum_eq_zero
    intro m _
    exact (hterm m).2

private lemma fischerInner_self_eq_zero {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (h : fischerInner P P = 0) : P = 0 := by
  have hre : (fischerInner P P).re = 0 := by rw [h]; rfl
  have hterm : ∀ m : (Fin n ⊕ Fin n) →₀ ℕ,
      (fischerWeight m * P.coeff m * starRingEnd ℂ (P.coeff m)).re =
        (∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℝ)) *
          ((P.coeff m).re * (P.coeff m).re + (P.coeff m).im * (P.coeff m).im) := by
    intro m
    rw [fischerWeight_eq_ofReal m]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  unfold fischerInner at hre
  rw [re_sum_local] at hre
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => by
    rw [hterm m]
    apply mul_nonneg
    · exact Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _)
    · exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).1 hre
  ext m
  by_cases hm : m ∈ P.support
  · have hm0 := hall m hm
    rw [hterm m] at hm0
    have hprod_pos :
        0 < ∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℝ) := by
      apply Finset.prod_pos
      intro i _
      exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have hsq : (P.coeff m).re * (P.coeff m).re + (P.coeff m).im * (P.coeff m).im = 0 :=
      (mul_eq_zero.1 hm0).resolve_left (ne_of_gt hprod_pos)
    have hre0 : (P.coeff m).re = 0 := by nlinarith
    have him0 : (P.coeff m).im = 0 := by nlinarith
    have hc0 : P.coeff m = 0 := Complex.ext hre0 him0
    rw [hc0, MvPolynomial.coeff_zero]
  · rw [MvPolynomial.notMem_support_iff.1 hm, MvPolynomial.coeff_zero]

private lemma fischerInner_normSqPoly_adjoint {n : ℕ}
    (Q P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner (normSqPoly n * Q) P = fischerInner Q (complexLaplacian P) := by
  rw [Q.as_sum, P.as_sum, Finset.mul_sum, fischerInner_sum_left, fischerInner_sum_left]
  apply Finset.sum_congr rfl
  intro m _
  have hlap_sum : complexLaplacian (∑ m' ∈ P.support, MvPolynomial.monomial m' (P.coeff m')) =
      ∑ m' ∈ P.support, complexLaplacian (MvPolynomial.monomial m' (P.coeff m')) := by
    unfold complexLaplacian
    simp_rw [map_sum]
    exact Finset.sum_comm
  rw [hlap_sum, fischerInner_sum_right, fischerInner_sum_right]
  apply Finset.sum_congr rfl
  intro m' _
  unfold normSqPoly zVar zbarVar complexLaplacian
  rw [Finset.sum_mul, fischerInner_sum_left, fischerInner_sum_right]
  apply Finset.sum_congr rfl
  intro i _
  have hlhs : MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) *
      MvPolynomial.monomial m (Q.coeff m) =
      MvPolynomial.monomial
        (m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ))
        (Q.coeff m) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 1
    rw [add_comm _ m, ← add_assoc]
  rw [hlhs, fischerInner_monomial, MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
    fischerInner_monomial]
  have hrhs_c :
      ((m' - Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl i) = m' (Sum.inl i) := by
    simp
  rw [hrhs_c]
  by_cases hmatch : m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) = m'
  · subst hmatch
    have hsub : m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) -
        Finsupp.single (Sum.inr i) (1 : ℕ) - Finsupp.single (Sum.inl i) (1 : ℕ) = m := by
      ext x
      cases x with
      | inl j =>
        by_cases hij : i = j <;> simp [hij]
      | inr j =>
        by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    simp only [↓reduceIte]
    have hw : fischerWeight
        (m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) =
        fischerWeight m * (((m (Sum.inl i) + 1 : ℕ) : ℂ) * ((m (Sum.inr i) + 1 : ℕ) : ℂ)) := by
      unfold fischerWeight
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hrest :
          (∏ l ∈ Finset.univ.erase i,
            (((((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
              (Sum.inl l)).factorial *
             (((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
              (Sum.inr l)).factorial : ℕ) : ℂ)) =
          (∏ l ∈ Finset.univ.erase i,
            (((m (Sum.inl l)).factorial * (m (Sum.inr l)).factorial : ℕ) : ℂ)) := by
        apply Finset.prod_congr rfl
        intro l hl
        have hli : i ≠ l := (Finset.mem_erase.1 hl).1.symm
        simp [hli]
      rw [hrest]
      have hi1 : ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
          (Sum.inl i) = m (Sum.inl i) + 1 := by simp
      have hi2 : ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
          (Sum.inr i) = m (Sum.inr i) + 1 := by simp
      rw [hi1, hi2, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hw]
    have hi1 : ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
        (Sum.inl i) = m (Sum.inl i) + 1 := by simp
    have hi2 : ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ))
        (Sum.inr i) = m (Sum.inr i) + 1 := by simp
    rw [hi1, hi2]
    simp only [map_mul, map_natCast]
    ring
  · simp only [hmatch, ↓reduceIte]
    by_cases hsub : m = m' - Finsupp.single (Sum.inr i) (1 : ℕ) - Finsupp.single (Sum.inl i) (1 : ℕ)
    · simp only [hsub, ↓reduceIte]
      have hzero : m' (Sum.inl i) = 0 ∨ m' (Sum.inr i) = 0 := by
        by_contra hpos
        push Not at hpos
        apply hmatch
        rw [hsub]
        ext x
        cases x with
        | inl j =>
          by_cases hij : i = j
          · subst hij; simp; omega
          · simp [hij]
        | inr j =>
          by_cases hij : i = j
          · subst hij; simp; omega
          · simp [hij]
      rcases hzero with h0 | h0 <;> simp [h0]
    · simp [hsub]

private lemma isBidegree_zero {n j k : ℕ} : IsBidegree (n := n) j k 0 := by
  intro m hm
  simp at hm

private lemma isBidegree_add {n j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) : IsBidegree j k (P + Q) := by
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private lemma isBidegree_smul {n j k : ℕ} (c : ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree j k (c • P) :=
  fun m hm => hP m (MvPolynomial.support_smul hm)

private lemma isBidegree_sub {n j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) : IsBidegree j k (P - Q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Q]
  exact isBidegree_add hP (isBidegree_smul (-1) hQ)

private lemma isBidegree_sum {n j k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (hf : ∀ i ∈ s, IsBidegree j k (f i)) :
    IsBidegree j k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isBidegree_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBidegree_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isBidegree_mul {n j₁ k₁ j₂ k₂ : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j₁ k₁ P) (hQ : IsBidegree j₂ k₂ Q) :
    IsBidegree (j₁ + j₂) (k₁ + k₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.1 (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hP m₁ hm₁
  have h2 := hQ m₂ hm₂
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]
  exact ⟨by rw [h1.1, h2.1], by rw [h1.2, h2.2]⟩

private lemma isBidegree_normSqPoly {n : ℕ} : IsBidegree 1 1 (normSqPoly n) := by
  unfold normSqPoly zVar zbarVar
  apply isBidegree_sum
  intro i _
  have hm : MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) =
      MvPolynomial.monomial
        (Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) (1 : ℂ) := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [hm]
  intro m hmem
  have heq : m = Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hmem)
  subst heq
  simp [Finsupp.single_apply]

private lemma isBidegree_normSqPoly_pow {n : ℕ} (r : ℕ) : IsBidegree r r (normSqPoly n ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero]
    intro m hm
    have h1 : (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = MvPolynomial.monomial 0 (1 : ℂ) := rfl
    rw [h1] at hm
    have heq : m = 0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
    subst heq
    simp
  | succ r ih =>
    rw [pow_succ]
    exact isBidegree_mul ih isBidegree_normSqPoly

private lemma isBidegree_polyConj {n j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree k j (polyConj P) := by
  rw [P.as_sum, polyConj_sum]
  apply isBidegree_sum
  intro m hm
  rw [polyConj_monomial]
  intro m' hm'
  have heq : m' = m.mapDomain Sum.swap :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm')
  subst heq
  have h1 := hP m hm
  have hswap_inl : ∀ i : Fin n, m.mapDomain Sum.swap (Sum.inl i) = m (Sum.inr i) := by
    intro i
    simpa using Finsupp.mapDomain_apply sum_swap_injective m (Sum.inr i)
  have hswap_inr : ∀ i : Fin n, m.mapDomain Sum.swap (Sum.inr i) = m (Sum.inl i) := by
    intro i
    simpa using Finsupp.mapDomain_apply sum_swap_injective m (Sum.inl i)
  simp only [hswap_inl, hswap_inr]
  exact ⟨h1.2, h1.1⟩

private lemma isBidegree_pderiv_inl {n j k : ℕ} (i : Fin n) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree (j - 1) k (MvPolynomial.pderiv (Sum.inl i) P) := by
  rw [P.as_sum, map_sum]
  apply isBidegree_sum
  intro m hm
  rw [MvPolynomial.pderiv_monomial]
  intro m' hm'
  have hne : P.coeff m * (m (Sum.inl i) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.monomial_zero] at hm'
    simp at hm'
  have hpos : 0 < m (Sum.inl i) := by
    by_contra h0
    have h0' : m (Sum.inl i) = 0 := by omega
    apply hne
    simp [h0']
  have heq : m' = m - Finsupp.single (Sum.inl i) (1 : ℕ) :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm')
  subst heq
  have h1 := hP m hm
  constructor
  · have hsum : (∑ l : Fin n, ((m - Finsupp.single (Sum.inl i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl l)) + 1 =
        ∑ l : Fin n, m (Sum.inl l) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest :
          (∑ l ∈ Finset.univ.erase i, ((m - Finsupp.single (Sum.inl i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl l)) =
          ∑ l ∈ Finset.univ.erase i, m (Sum.inl l) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hli : i ≠ l := (Finset.mem_erase.1 hl).1.symm
        simp [hli]
      rw [hrest]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    omega
  · rw [← h1.2]
    apply Finset.sum_congr rfl
    intro l _
    simp

private lemma isBidegree_pderiv_inr {n j k : ℕ} (i : Fin n) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree j (k - 1) (MvPolynomial.pderiv (Sum.inr i) P) := by
  rw [P.as_sum, map_sum]
  apply isBidegree_sum
  intro m hm
  rw [MvPolynomial.pderiv_monomial]
  intro m' hm'
  have hne : P.coeff m * (m (Sum.inr i) : ℂ) ≠ 0 := by
    intro h0
    rw [h0, MvPolynomial.monomial_zero] at hm'
    simp at hm'
  have hpos : 0 < m (Sum.inr i) := by
    by_contra h0
    have h0' : m (Sum.inr i) = 0 := by omega
    apply hne
    simp [h0']
  have heq : m' = m - Finsupp.single (Sum.inr i) (1 : ℕ) :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm')
  subst heq
  have h1 := hP m hm
  constructor
  · rw [← h1.1]
    apply Finset.sum_congr rfl
    intro l _
    simp
  · have hsum : (∑ l : Fin n, ((m - Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inr l)) + 1 =
        ∑ l : Fin n, m (Sum.inr l) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest :
          (∑ l ∈ Finset.univ.erase i, ((m - Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inr l)) =
          ∑ l ∈ Finset.univ.erase i, m (Sum.inr l) := by
        apply Finset.sum_congr rfl
        intro l hl
        have hli : i ≠ l := (Finset.mem_erase.1 hl).1.symm
        simp [hli]
      rw [hrest]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    omega

private lemma complexLaplacian_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (P + Q) = complexLaplacian P + complexLaplacian Q := by
  unfold complexLaplacian
  simp_rw [map_add, Finset.sum_add_distrib]

private lemma complexLaplacian_sub {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (P - Q) = complexLaplacian P - complexLaplacian Q := by
  unfold complexLaplacian
  simp_rw [map_sub, Finset.sum_sub_distrib]

private lemma complexLaplacian_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (c • P) = c • complexLaplacian P := by
  unfold complexLaplacian
  simp_rw [pderiv_smul_local, Finset.smul_sum]

private lemma complexLaplacian_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (∑ i ∈ s, f i) = ∑ i ∈ s, complexLaplacian (f i) := by
  unfold complexLaplacian
  simp_rw [map_sum]
  exact Finset.sum_comm

private lemma isBidegree_complexLaplacian {n j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree (j - 1) (k - 1) (complexLaplacian P) := by
  unfold complexLaplacian
  apply isBidegree_sum
  intro i _
  exact isBidegree_pderiv_inl i (isBidegree_pderiv_inr i hP)

private lemma complexLaplacian_eq_zero_of_zero {n j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hjk : j = 0 ∨ k = 0) : complexLaplacian P = 0 := by
  rw [P.as_sum, complexLaplacian_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have h1 := hP m hm
  unfold complexLaplacian
  apply Finset.sum_eq_zero
  intro i _
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  rcases hjk with rfl | rfl
  · have hi : m (Sum.inl i) = 0 :=
      Finset.sum_eq_zero_iff.1 h1.1 i (Finset.mem_univ i)
    simp [hi]
  · have hi : m (Sum.inr i) = 0 :=
      Finset.sum_eq_zero_iff.1 h1.2 i (Finset.mem_univ i)
    simp [hi]

private lemma normSqPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : normSqPoly n ≠ 0 := by
  intro h0
  let i0 : Fin n := ⟨0, hn⟩
  let m0 : (Fin n ⊕ Fin n) →₀ ℕ :=
    Finsupp.single (Sum.inl i0) (1 : ℕ) + Finsupp.single (Sum.inr i0) (1 : ℕ)
  have hc : (normSqPoly n).coeff m0 = 1 := by
    unfold normSqPoly zVar zbarVar
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single i0]
    · have hm : MvPolynomial.X (Sum.inl i0) * MvPolynomial.X (Sum.inr i0) =
          MvPolynomial.monomial m0 (1 : ℂ) := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul, m0]
      rw [hm, MvPolynomial.coeff_monomial]
      simp
    · intro i _ hi
      have hm : MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) =
          MvPolynomial.monomial
            (Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) (1 : ℂ) := by
        simp [MvPolynomial.X, MvPolynomial.monomial_mul]
      rw [hm, MvPolynomial.coeff_monomial]
      have hne : Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ) ≠ m0 := by
        intro heq
        have := congrArg (fun f : (Fin n ⊕ Fin n) →₀ ℕ => f (Sum.inl i)) heq
        simp [m0, hi.symm] at this
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  rw [h0, MvPolynomial.coeff_zero] at hc
  exact zero_ne_one hc

private def bidegSub (n j k : ℕ) : Submodule ℂ (MvPolynomial (Fin n ⊕ Fin n) ℂ) where
  carrier := {P | IsBidegree j k P}
  add_mem' := isBidegree_add
  zero_mem' := isBidegree_zero
  smul_mem' := fun c _ hP => isBidegree_smul c hP

private lemma bidegSub_finite (n j k : ℕ) : Module.Finite ℂ (bidegSub n j k) := by
  let toCoord : bidegSub n j k →ₗ[ℂ] (((Fin n ⊕ Fin n) → Fin (j + k + 1)) → ℂ) :=
    { toFun := fun P f => P.1.coeff (Finsupp.equivFunOnFinite.symm (fun x => (f x).val))
      map_add' := fun P Q => by ext f; exact MvPolynomial.coeff_add _ _ _
      map_smul' := fun c P => by ext f; simp }
  apply Module.Finite.of_injective toCoord
  intro P Q hPQ
  apply Subtype.ext
  ext m
  by_cases hbound : ∀ x : Fin n ⊕ Fin n, m x < j + k + 1
  · let f : (Fin n ⊕ Fin n) → Fin (j + k + 1) := fun x => ⟨m x, hbound x⟩
    have hf : Finsupp.equivFunOnFinite.symm (fun x => (f x).val) = m := by
      ext x; rfl
    have h := congrFun hPQ f
    simpa [toCoord, hf] using h
  · push Not at hbound
    rcases hbound with ⟨x, hx⟩
    have hnot : ∀ R : bidegSub n j k, m ∉ R.1.support := by
      intro R hm
      have hR := R.2 m hm
      cases x with
      | inl i =>
        have hle : m (Sum.inl i) ≤ ∑ l : Fin n, m (Sum.inl l) :=
          Finset.single_le_sum (f := fun l : Fin n => m (Sum.inl l))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      | inr i =>
        have hle : m (Sum.inr i) ≤ ∑ l : Fin n, m (Sum.inr l) :=
          Finset.single_le_sum (f := fun l : Fin n => m (Sum.inr l))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
    rw [MvPolynomial.notMem_support_iff.1 (hnot P), MvPolynomial.notMem_support_iff.1 (hnot Q)]

private lemma harmonic_decomposition {n : ℕ} (hn : 1 ≤ n) (j k : ℕ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (hP : IsBidegree j k P) :
    (∃ H Q : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      IsComplexHarmonic j k H ∧
      (j = 0 ∨ k = 0 → Q = 0) ∧
      (1 ≤ j → 1 ≤ k → IsBidegree (j - 1) (k - 1) Q) ∧
      P = H + normSqPoly n * Q) ∧
    (∀ H₁ H₂ Q₁ Q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      IsComplexHarmonic j k H₁ → IsComplexHarmonic j k H₂ →
      (j = 0 ∨ k = 0 → Q₁ = 0 ∧ Q₂ = 0) →
      (1 ≤ j → 1 ≤ k → IsBidegree (j - 1) (k - 1) Q₁ ∧ IsBidegree (j - 1) (k - 1) Q₂) →
      H₁ + normSqPoly n * Q₁ = H₂ + normSqPoly n * Q₂ →
      H₁ = H₂ ∧ Q₁ = Q₂) := by
  by_cases hjk : j = 0 ∨ k = 0
  · refine ⟨⟨P, 0, ⟨hP, complexLaplacian_eq_zero_of_zero hP hjk⟩, fun _ => rfl,
      fun hj hk => by omega, by simp⟩, ?_⟩
    intro H₁ H₂ Q₁ Q₂ _ _ hQ0 _ heq
    rcases hQ0 hjk with ⟨rfl, rfl⟩
    simp only [mul_zero, add_zero] at heq
    exact ⟨heq, rfl⟩
  · push Not at hjk
    have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hjk.1
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hjk.2
    let : Module.Finite ℂ (bidegSub n (j - 1) (k - 1)) := bidegSub_finite n (j - 1) (k - 1)
    let L : bidegSub n (j - 1) (k - 1) →ₗ[ℂ] bidegSub n (j - 1) (k - 1) :=
      { toFun := fun Q =>
          ⟨complexLaplacian (normSqPoly n * Q.1), by
            have hmul : IsBidegree j k (normSqPoly n * Q.1) := by
              have h1 := isBidegree_mul isBidegree_normSqPoly Q.2
              have hj' : 1 + (j - 1) = j := by omega
              have hk' : 1 + (k - 1) = k := by omega
              rwa [hj', hk'] at h1
            exact isBidegree_complexLaplacian hmul⟩
        map_add' := fun Q₁ Q₂ => by
          apply Subtype.ext
          change complexLaplacian (normSqPoly n * (Q₁.1 + Q₂.1)) =
            complexLaplacian (normSqPoly n * Q₁.1) + complexLaplacian (normSqPoly n * Q₂.1)
          rw [mul_add, complexLaplacian_add]
        map_smul' := fun c Q => by
          apply Subtype.ext
          change complexLaplacian (normSqPoly n * (c • Q.1)) =
            c • complexLaplacian (normSqPoly n * Q.1)
          rw [mul_smul_comm, complexLaplacian_smul] }
    have hLinj : Function.Injective L := by
      intro Q₁ Q₂ hQ
      have h0 : L (Q₁ - Q₂) = 0 := by rw [map_sub, hQ, sub_self]
      have hlap0 : complexLaplacian (normSqPoly n * (Q₁.1 - Q₂.1)) = 0 :=
        congrArg Subtype.val h0
      have hf0 : fischerInner (normSqPoly n * (Q₁.1 - Q₂.1)) (normSqPoly n * (Q₁.1 - Q₂.1)) = 0 := by
        rw [fischerInner_normSqPoly_adjoint, hlap0, fischerInner_zero_right]
      have hmul0 : normSqPoly n * (Q₁.1 - Q₂.1) = 0 := fischerInner_self_eq_zero _ hf0
      have hsub0 : Q₁.1 - Q₂.1 = 0 :=
        (mul_eq_zero.1 hmul0).resolve_left (normSqPoly_ne_zero hn)
      exact Subtype.ext (sub_eq_zero.1 hsub0)
    have hLsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hLinj
    constructor
    · rcases hLsurj ⟨complexLaplacian P, isBidegree_complexLaplacian hP⟩ with ⟨Q, hQ⟩
      have hQlap : complexLaplacian (normSqPoly n * Q.1) = complexLaplacian P :=
        congrArg Subtype.val hQ
      have hmulB : IsBidegree j k (normSqPoly n * Q.1) := by
        have h1 := isBidegree_mul isBidegree_normSqPoly Q.2
        have hj' : 1 + (j - 1) = j := by omega
        have hk' : 1 + (k - 1) = k := by omega
        rwa [hj', hk'] at h1
      refine ⟨P - normSqPoly n * Q.1, Q.1,
        ⟨isBidegree_sub hP hmulB, by rw [complexLaplacian_sub, hQlap, sub_self]⟩,
        fun h => by omega, fun _ _ => Q.2, by ring⟩
    · intro H₁ H₂ Q₁ Q₂ hH₁ hH₂ _ hQb heq
      rcases hQb hj hk with ⟨hQ₁, hQ₂⟩
      have hlap := congrArg complexLaplacian heq
      rw [complexLaplacian_add, complexLaplacian_add, hH₁.2, hH₂.2, zero_add, zero_add] at hlap
      have hLQ : L ⟨Q₁, hQ₁⟩ = L ⟨Q₂, hQ₂⟩ := Subtype.ext hlap
      have hQeq : Q₁ = Q₂ := congrArg Subtype.val (hLinj hLQ)
      subst hQeq
      exact ⟨add_right_cancel heq, rfl⟩

/-! ### Section 3: Exact link `sphereInner Y P = ((n - 1)! / (n - 1 + j + k)!) * fischerInner Y P` -/

private lemma pderiv_comm_local {σ : Type*} (i j : σ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  classical
  rw [P.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
    MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
  have hsub : m - Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ) =
      m - Finsupp.single i (1 : ℕ) - Finsupp.single j (1 : ℕ) := by
    ext x
    simp only [Finsupp.tsub_apply]
    omega
  rw [hsub]
  congr 1
  by_cases hij : i = j
  · subst hij; ring
  · have h1 : (m - Finsupp.single j (1 : ℕ)) i = m i := by simp [Ne.symm hij]
    have h2 : (m - Finsupp.single i (1 : ℕ)) j = m j := by simp [hij]
    rw [h1, h2]
    ring

private lemma pderiv_iter_monomial {σ : Type*} (i : σ) (k : ℕ) (α : σ →₀ ℕ) (c : ℂ) :
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α - Finsupp.single i k) (c * ((Nat.descFactorial (α i) k : ℕ) : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial]
    have hsub : α - Finsupp.single i k - Finsupp.single i (1 : ℕ) = α - Finsupp.single i (k + 1) := by
      ext x
      by_cases hix : i = x
      · subst hix; simp; omega
      · simp [hix]
    rw [hsub]
    have hi : (α - Finsupp.single i k) i = α i - k := by simp
    congr 1
    rw [hi, Nat.descFactorial_succ, Nat.cast_mul]
    ring

private lemma pderiv_iter_comm {σ : Type*} (i j : σ) (k : ℕ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i ((MvPolynomial.pderiv j)^[k] P) =
      (MvPolynomial.pderiv j)^[k] (MvPolynomial.pderiv i P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderiv_comm_local, ih]

private lemma pderiv_iter_add {σ : Type*} (i : σ) (k : ℕ) (P Q : MvPolynomial σ ℂ) :
    (MvPolynomial.pderiv i)^[k] (P + Q) =
      (MvPolynomial.pderiv i)^[k] P + (MvPolynomial.pderiv i)^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma pderiv_iter_smul {σ : Type*} (i : σ) (k : ℕ) (c : ℂ) (P : MvPolynomial σ ℂ) :
    (MvPolynomial.pderiv i)^[k] (c • P) = c • (MvPolynomial.pderiv i)^[k] P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_smul_local]

private noncomputable def pderivMultiAux {n : ℕ} :
    ∀ (m : ℕ), m ≤ n → (Fin n →₀ ℕ) → MvPolynomial (Fin n) ℂ → MvPolynomial (Fin n) ℂ
  | 0, _, _, Q => Q
  | m + 1, hm, β, Q =>
      (MvPolynomial.pderiv ⟨m, hm⟩)^[β ⟨m, hm⟩] (pderivMultiAux m (Nat.le_of_succ_le hm) β Q)

private noncomputable def pderivMulti {n : ℕ} (β : Fin n →₀ ℕ)
    (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  pderivMultiAux n le_rfl β Q

private lemma pderivMultiAux_zero {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (Q : MvPolynomial (Fin n) ℂ),
      pderivMultiAux m hm 0 Q = Q
  | 0, _, _ => rfl
  | m + 1, hm, Q => by
    simp [pderivMultiAux, pderivMultiAux_zero m (Nat.le_of_succ_le hm) Q]

private lemma pderivMulti_zero {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    pderivMulti 0 Q = Q :=
  pderivMultiAux_zero n le_rfl Q

private lemma pderivMultiAux_add {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (β : Fin n →₀ ℕ) (P Q : MvPolynomial (Fin n) ℂ),
      pderivMultiAux m hm β (P + Q) = pderivMultiAux m hm β P + pderivMultiAux m hm β Q
  | 0, _, _, _, _ => rfl
  | m + 1, hm, β, P, Q => by
    simp only [pderivMultiAux, pderivMultiAux_add m (Nat.le_of_succ_le hm), pderiv_iter_add]

private lemma pderivMulti_add {n : ℕ} (β : Fin n →₀ ℕ) (P Q : MvPolynomial (Fin n) ℂ) :
    pderivMulti β (P + Q) = pderivMulti β P + pderivMulti β Q :=
  pderivMultiAux_add n le_rfl β P Q

private lemma pderivMultiAux_smul {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (β : Fin n →₀ ℕ) (c : ℂ) (Q : MvPolynomial (Fin n) ℂ),
      pderivMultiAux m hm β (c • Q) = c • pderivMultiAux m hm β Q
  | 0, _, _, _, _ => rfl
  | m + 1, hm, β, c, Q => by
    simp only [pderivMultiAux, pderivMultiAux_smul m (Nat.le_of_succ_le hm), pderiv_iter_smul]

private lemma pderivMulti_smul {n : ℕ} (β : Fin n →₀ ℕ) (c : ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    pderivMulti β (c • Q) = c • pderivMulti β Q :=
  pderivMultiAux_smul n le_rfl β c Q

private lemma pderivMultiAux_comm_pderiv {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (β : Fin n →₀ ℕ) (i : Fin n) (Q : MvPolynomial (Fin n) ℂ),
      MvPolynomial.pderiv i (pderivMultiAux m hm β Q) =
        pderivMultiAux m hm β (MvPolynomial.pderiv i Q)
  | 0, _, _, _, _ => rfl
  | m + 1, hm, β, i, Q => by
    simp only [pderivMultiAux]
    rw [pderiv_iter_comm, pderivMultiAux_comm_pderiv m (Nat.le_of_succ_le hm)]

private lemma pderivMultiAux_step {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (β : Fin n →₀ ℕ) (i : Fin n) (Q : MvPolynomial (Fin n) ℂ),
      i.val < m → 1 ≤ β i →
      pderivMultiAux m hm β Q =
        pderivMultiAux m hm (β - Finsupp.single i (1 : ℕ)) (MvPolynomial.pderiv i Q)
  | 0, _, _, _, _, hi, _ => by omega
  | m + 1, hm, β, i, Q, hi, hβ => by
    simp only [pderivMultiAux]
    by_cases him : i.val = m
    · have hi_eq : i = ⟨m, hm⟩ := Fin.ext him
      subst hi_eq
      have hrest : pderivMultiAux m (Nat.le_of_succ_le hm)
          (β - Finsupp.single (⟨m, hm⟩ : Fin n) (1 : ℕ))
          (MvPolynomial.pderiv ⟨m, hm⟩ Q) =
          pderivMultiAux m (Nat.le_of_succ_le hm) β (MvPolynomial.pderiv ⟨m, hm⟩ Q) := by
        clear hβ hi
        generalize hQ : MvPolynomial.pderiv ⟨m, hm⟩ Q = R
        clear hQ Q
        have haux : ∀ (r : ℕ) (hr : r ≤ n), r ≤ m →
            pderivMultiAux r hr (β - Finsupp.single (⟨m, hm⟩ : Fin n) (1 : ℕ)) R =
            pderivMultiAux r hr β R := by
          intro r hr hrm
          induction r with
          | zero => rfl
          | succ r ih =>
            simp only [pderivMultiAux]
            have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨r, hr⟩ := by
              intro h
              have := congrArg Fin.val h
              dsimp at this
              omega
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, hne, ↓reduceIte, Nat.sub_zero]
            rw [ih (Nat.le_of_succ_le hr) (by omega)]
        exact haux m (Nat.le_of_succ_le hm) le_rfl
      rw [hrest, ← pderivMultiAux_comm_pderiv]
      have hpow : β ⟨m, hm⟩ = (β - Finsupp.single (⟨m, hm⟩ : Fin n) (1 : ℕ)) ⟨m, hm⟩ + 1 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      conv_lhs => rw [hpow, Function.iterate_succ_apply]
    · have hilt : i.val < m := by omega
      have hne : i ≠ ⟨m, hm⟩ := fun h => him (congrArg Fin.val h)
      have hval : (β - Finsupp.single i (1 : ℕ)) ⟨m, hm⟩ = β ⟨m, hm⟩ := by
        simp [hne]
      rw [hval, pderivMultiAux_step m (Nat.le_of_succ_le hm) β i Q hilt hβ]

private lemma pderivMulti_step {n : ℕ} (β : Fin n →₀ ℕ) (i : Fin n) (hβ : 1 ≤ β i)
    (Q : MvPolynomial (Fin n) ℂ) :
    pderivMulti β Q = pderivMulti (β - Finsupp.single i (1 : ℕ)) (MvPolynomial.pderiv i Q) :=
  pderivMultiAux_step n le_rfl β i Q i.isLt hβ

private lemma pderivMultiAux_monomial {n : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (β α : Fin n →₀ ℕ) (c : ℂ),
      pderivMultiAux m hm β (MvPolynomial.monomial α c) =
        MvPolynomial.monomial
          (α - Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < m then β i else 0))
          (c * ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
            ((Nat.descFactorial (α i) (β i) : ℕ) : ℂ))
  | 0, _, β, α, c => by
    have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < 0 then β i else 0) = 0 := by
      ext i; simp
    have hf : Finset.univ.filter (fun i : Fin n => i.val < 0) = ∅ := by
      ext i; simp
    rw [pderivMultiAux, h0, hf, Finset.prod_empty, mul_one, tsub_zero]
  | m + 1, hm, β, α, c => by
    rw [pderivMultiAux, pderivMultiAux_monomial m (Nat.le_of_succ_le hm) β α c,
      pderiv_iter_monomial]
    have hαm :
        (α - Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < m then β i else 0))
          ⟨m, hm⟩ = α ⟨m, hm⟩ := by
      simp
    rw [hαm]
    have hsub :
        α - Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < m then β i else 0) -
          Finsupp.single ⟨m, hm⟩ (β ⟨m, hm⟩) =
        α - Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < m + 1 then β i else 0) := by
      ext i
      change α i - (if i.val < m then β i else 0) - Finsupp.single (⟨m, hm⟩ : Fin n) (β ⟨m, hm⟩) i =
        α i - (if i.val < m + 1 then β i else 0)
      by_cases him : i.val < m
      · have hne : (⟨m, hm⟩ : Fin n) ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hlt1 : i.val < m + 1 := by omega
        simp [him, hne, hlt1]
      · by_cases heq : (⟨m, hm⟩ : Fin n) = i
        · subst heq; simp
        · have hne_val : i.val ≠ m := fun h => heq (Fin.ext h.symm)
          have hnot1 : ¬ (i.val < m + 1) := by omega
          simp [him, heq, hnot1]
    have hfilt :
        Finset.univ.filter (fun i : Fin n => i.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun i : Fin n => i.val < m)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        by_cases h : i.val = m
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (by omega)
      · rintro (rfl | hlt)
        · exact Nat.lt_succ_self m
        · omega
    have hnot : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => i.val < m) := by
      simp
    rw [hsub, hfilt, Finset.prod_insert hnot]
    congr 1
    ring

private lemma pderivMulti_monomial {n : ℕ} (β α : Fin n →₀ ℕ) (c : ℂ) :
    pderivMulti β (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (α - β)
        (c * ∏ i : Fin n, ((Nat.descFactorial (α i) (β i) : ℕ) : ℂ)) := by
  unfold pderivMulti
  rw [pderivMultiAux_monomial n le_rfl β α c]
  have h1 : Finsupp.equivFunOnFinite.symm (fun i : Fin n => if i.val < n then β i else 0) = β := by
    ext i; simp
  have h2 : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [h1, h2]

private lemma factorial_mul_descFactorial_local (a b : ℕ) (h : b ≤ a) :
    (a - b).factorial * Nat.descFactorial a b = a.factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ]
    have h1 : a - b = (a - (b + 1)) + 1 := by omega
    have h2 : (a - (b + 1)).factorial * ((a - b) * Nat.descFactorial a b) =
        ((a - (b + 1) + 1) * (a - (b + 1)).factorial) * Nat.descFactorial a b := by
      rw [← h1]; ring
    rw [h2, ← Nat.factorial_succ, ← h1]
    exact ih (by omega)

private noncomputable def leftPart {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => m (Sum.inl i))

private noncomputable def rightPart {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => m (Sum.inr i))

private noncomputable def diffAct {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ m ∈ P.support, P.coeff m • pderivMulti (rightPart m) (MvPolynomial.monomial (leftPart m) 1 * Q)

private lemma diffAct_eq_sum_of_subset {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)) (hs : P.support ⊆ s) :
    diffAct P Q = ∑ m ∈ s, P.coeff m •
      pderivMulti (rightPart m) (MvPolynomial.monomial (leftPart m) 1 * Q) := by
  unfold diffAct
  exact Finset.sum_subset hs (fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul])

private lemma diffAct_zero {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    diffAct (n := n) 0 Q = 0 := by
  simp [diffAct]

private lemma diffAct_add {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    diffAct (P₁ + P₂) Q = diffAct P₁ Q + diffAct P₂ Q := by
  rw [diffAct_eq_sum_of_subset (P₁ + P₂) Q (P₁.support ∪ P₂.support) MvPolynomial.support_add,
    diffAct_eq_sum_of_subset P₁ Q (P₁.support ∪ P₂.support) Finset.subset_union_left,
    diffAct_eq_sum_of_subset P₂ Q (P₁.support ∪ P₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

private lemma diffAct_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    diffAct (∑ i ∈ s, f i) Q = ∑ i ∈ s, diffAct (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diffAct_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, diffAct_add, ih]

private lemma diffAct_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    diffAct (MvPolynomial.monomial m c) Q =
      c • pderivMulti (rightPart m) (MvPolynomial.monomial (leftPart m) 1 * Q) := by
  rw [diffAct_eq_sum_of_subset (MvPolynomial.monomial m c) Q {m}
    MvPolynomial.support_monomial_subset]
  simp

private noncomputable def diffActPass {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ m ∈ P.support, P.coeff m • (MvPolynomial.monomial (leftPart m) 1 * pderivMulti (rightPart m) Q)

private lemma diffActPass_eq_sum_of_subset {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)) (hs : P.support ⊆ s) :
    diffActPass P Q = ∑ m ∈ s, P.coeff m •
      (MvPolynomial.monomial (leftPart m) 1 * pderivMulti (rightPart m) Q) := by
  unfold diffActPass
  exact Finset.sum_subset hs (fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_smul])

private lemma diffActPass_add {n : ℕ} (P₁ P₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    diffActPass (P₁ + P₂) Q = diffActPass P₁ Q + diffActPass P₂ Q := by
  rw [diffActPass_eq_sum_of_subset (P₁ + P₂) Q (P₁.support ∪ P₂.support) MvPolynomial.support_add,
    diffActPass_eq_sum_of_subset P₁ Q (P₁.support ∪ P₂.support) Finset.subset_union_left,
    diffActPass_eq_sum_of_subset P₂ Q (P₁.support ∪ P₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

private lemma diffActPass_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (Q : MvPolynomial (Fin n) ℂ) :
    diffActPass (∑ i ∈ s, f i) Q = ∑ i ∈ s, diffActPass (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diffActPass]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, diffActPass_add, ih]

private lemma diffActPass_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ)
    (Q : MvPolynomial (Fin n) ℂ) :
    diffActPass (MvPolynomial.monomial m c) Q =
      c • (MvPolynomial.monomial (leftPart m) 1 * pderivMulti (rightPart m) Q) := by
  rw [diffActPass_eq_sum_of_subset (MvPolynomial.monomial m c) Q {m}
    MvPolynomial.support_monomial_subset]
  simp

private lemma diffAct_harmonic_eq_pass {n : ℕ} :
    ∀ (k j : ℕ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      IsComplexHarmonic j k Y →
      ∀ (Q : MvPolynomial (Fin n) ℂ), diffAct Y Q = diffActPass Y Q := by
  intro k
  induction k with
  | zero =>
    intro j Y hY Q
    unfold diffAct diffActPass
    apply Finset.sum_congr rfl
    intro m hm
    have hr0 : rightPart m = 0 := by
      ext i
      exact Finset.sum_eq_zero_iff.1 (hY.1 m hm).2 i (Finset.mem_univ i)
    rw [hr0, pderivMulti_zero, pderivMulti_zero]
  | succ k ih =>
    intro j Y hY Q
    have hscale : ((k + 1 : ℕ) : ℂ) • diffAct Y Q = ((k + 1 : ℕ) : ℂ) • diffActPass Y Q := by
      have hstep_lhs :
          ((k + 1 : ℕ) : ℂ) • diffAct Y Q =
          diffAct (complexLaplacian Y) Q +
          ∑ i : Fin n, diffAct (MvPolynomial.pderiv (Sum.inr i) Y) (MvPolynomial.pderiv i Q) := by
        have hlhs1 : ((k + 1 : ℕ) : ℂ) • diffAct Y Q =
            ∑ m ∈ Y.support, ∑ i : Fin n,
              (Y.coeff m * (m (Sum.inr i) : ℂ)) •
                pderivMulti (rightPart m) (MvPolynomial.monomial (leftPart m) 1 * Q) := by
          unfold diffAct
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro m hm
          have hsum : (∑ i : Fin n, (m (Sum.inr i) : ℂ)) = ((k + 1 : ℕ) : ℂ) := by
            have := (hY.1 m hm).2
            exact_mod_cast this
          rw [← hsum, Finset.sum_smul]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul, mul_comm]
        have hrhs1 : diffAct (complexLaplacian Y) Q =
            ∑ i : Fin n, ∑ m ∈ Y.support,
              (Y.coeff m * (m (Sum.inr i) : ℂ) * (m (Sum.inl i) : ℂ)) •
                pderivMulti (rightPart m - Finsupp.single i (1 : ℕ))
                  (MvPolynomial.monomial (leftPart m - Finsupp.single i (1 : ℕ)) 1 * Q) := by
          conv_lhs => rw [Y.as_sum, complexLaplacian_sum, diffAct_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro m _
          unfold complexLaplacian
          rw [diffAct_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial, diffAct_monomial]
          have h1 : ((m - Finsupp.single (Sum.inr i) (1 : ℕ) : (Fin n ⊕ Fin n) →₀ ℕ)) (Sum.inl i) = m (Sum.inl i) := by simp
          have h2 : leftPart (m - Finsupp.single (Sum.inr i) (1 : ℕ) - Finsupp.single (Sum.inl i) (1 : ℕ)) =
              leftPart m - Finsupp.single i (1 : ℕ) := by
            ext l; by_cases hil : i = l <;> simp [leftPart, Finsupp.single_apply, hil]
          have h3 : rightPart (m - Finsupp.single (Sum.inr i) (1 : ℕ) - Finsupp.single (Sum.inl i) (1 : ℕ)) =
              rightPart m - Finsupp.single i (1 : ℕ) := by
            ext l; by_cases hil : i = l <;> simp [rightPart, Finsupp.single_apply, hil]
          rw [h1, h2, h3]
        have hrhs2 :
            (∑ i : Fin n, diffAct (MvPolynomial.pderiv (Sum.inr i) Y) (MvPolynomial.pderiv i Q)) =
            ∑ i : Fin n, ∑ m ∈ Y.support,
              (Y.coeff m * (m (Sum.inr i) : ℂ)) •
                pderivMulti (rightPart m - Finsupp.single i (1 : ℕ))
                  (MvPolynomial.monomial (leftPart m) 1 * MvPolynomial.pderiv i Q) := by
          apply Finset.sum_congr rfl
          intro i _
          conv_lhs => rw [Y.as_sum, map_sum, diffAct_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [MvPolynomial.pderiv_monomial, diffAct_monomial]
          have h2 : leftPart (m - Finsupp.single (Sum.inr i) (1 : ℕ)) = leftPart m := by
            ext l; simp [leftPart]
          have h3 : rightPart (m - Finsupp.single (Sum.inr i) (1 : ℕ)) =
              rightPart m - Finsupp.single i (1 : ℕ) := by
            ext l; by_cases hil : i = l <;> simp [rightPart, Finsupp.single_apply, hil]
          rw [h2, h3]
        rw [hlhs1, hrhs1, hrhs2, Finset.sum_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm0 : m (Sum.inr i) = 0
        · simp [hm0]
        · have hpos : 1 ≤ rightPart m i := by
            change 1 ≤ m (Sum.inr i); omega
          rw [pderivMulti_step (rightPart m) i hpos, pderiv_mul_local,
            MvPolynomial.pderiv_monomial, one_mul, pderivMulti_add, smul_add]
          have hsm :
              MvPolynomial.monomial (leftPart m - Finsupp.single i (1 : ℕ)) ((leftPart m i : ℂ)) * Q =
              ((m (Sum.inl i) : ℂ)) •
                (MvPolynomial.monomial (leftPart m - Finsupp.single i (1 : ℕ)) 1 * Q) := by
            change MvPolynomial.monomial (leftPart m - Finsupp.single i (1 : ℕ))
                ((m (Sum.inl i) : ℂ)) * Q = _
            rw [← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hsm, pderivMulti_smul, smul_smul]
      have hharm_i : ∀ i : Fin n, IsComplexHarmonic j k (MvPolynomial.pderiv (Sum.inr i) Y) := by
        intro i
        refine ⟨isBidegree_pderiv_inr i hY.1, ?_⟩
        have hcomm : complexLaplacian (MvPolynomial.pderiv (Sum.inr i) Y) =
            MvPolynomial.pderiv (Sum.inr i) (complexLaplacian Y) := by
          unfold complexLaplacian
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [pderiv_comm_local (Sum.inr i) (Sum.inl l), pderiv_comm_local (Sum.inr i) (Sum.inr l)]
        rw [hcomm, hY.2, map_zero]
      rw [hstep_lhs, hY.2, diffAct_zero, zero_add]
      have hih :
          (∑ i : Fin n, diffAct (MvPolynomial.pderiv (Sum.inr i) Y) (MvPolynomial.pderiv i Q)) =
          ∑ i : Fin n, diffActPass (MvPolynomial.pderiv (Sum.inr i) Y) (MvPolynomial.pderiv i Q) := by
        apply Finset.sum_congr rfl
        intro i _
        exact ih j (MvPolynomial.pderiv (Sum.inr i) Y) (hharm_i i) (MvPolynomial.pderiv i Q)
      rw [hih]
      have hpass_sum :
          (∑ i : Fin n, diffActPass (MvPolynomial.pderiv (Sum.inr i) Y) (MvPolynomial.pderiv i Q)) =
          ∑ i : Fin n, ∑ m ∈ Y.support,
            (Y.coeff m * (m (Sum.inr i) : ℂ)) •
              (MvPolynomial.monomial (leftPart m) 1 * pderivMulti (rightPart m) Q) := by
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [Y.as_sum, map_sum, diffActPass_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [MvPolynomial.pderiv_monomial, diffActPass_monomial]
        have h2 : leftPart (m - Finsupp.single (Sum.inr i) (1 : ℕ)) = leftPart m := by
          ext l; simp [leftPart]
        have h3 : rightPart (m - Finsupp.single (Sum.inr i) (1 : ℕ)) =
            rightPart m - Finsupp.single i (1 : ℕ) := by
          ext l; by_cases hil : i = l <;> simp [rightPart, Finsupp.single_apply, hil]
        rw [h2, h3]
        by_cases hm0 : m (Sum.inr i) = 0
        · simp [hm0]
        · have hpos : 1 ≤ rightPart m i := by
            change 1 ≤ m (Sum.inr i); omega
          rw [← pderivMulti_step (rightPart m) i hpos]
      rw [hpass_sum, Finset.sum_comm]
      unfold diffActPass
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hsum : (∑ i : Fin n, (m (Sum.inr i) : ℂ)) = ((k + 1 : ℕ) : ℂ) := by
        have := (hY.1 m hm).2
        exact_mod_cast this
      rw [← hsum, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, mul_comm]
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact smul_right_injective _ hne hscale

private lemma sphereInner_harmonic_eq_fischer {n : ℕ} (j k : ℕ)
    (Y P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (hY : IsComplexHarmonic j k Y) (hP : IsBidegree j k P) :
    sphereInner Y P =
      (((n - 1).factorial : ℂ) / ((n - 1 + j + k).factorial : ℂ)) * fischerInner Y P := by
  rw [P.as_sum, sphereInner_sum_right, fischerInner_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m' hm'
  have h1 : MvPolynomial.monomial m' (P.coeff m') =
      P.coeff m' • MvPolynomial.monomial m' 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h1, sphereInner_smul_right, fischerInner_smul_right]
  suffices hunit :
      sphereInner Y (MvPolynomial.monomial m' 1) =
        (((n - 1).factorial : ℂ) / ((n - 1 + j + k).factorial : ℂ)) *
          fischerInner Y (MvPolynomial.monomial m' 1) by
    rw [hunit]; ring
  set γ : Fin n →₀ ℕ := leftPart m'
  set δ : Fin n →₀ ℕ := rightPart m'
  have hδ : (∑ i : Fin n, δ i) = k := (hP m' hm').2
  have hdiff := congrArg (fun f => f.coeff γ)
    (diffAct_harmonic_eq_pass k j Y hY (MvPolynomial.monomial δ 1))
  have hlhs_coeff :
      (diffAct Y (MvPolynomial.monomial δ 1)).coeff γ *
        (∏ i : Fin n, ((γ i).factorial : ℂ)) =
      ∑ m ∈ Y.support,
        if ∀ i : Fin n, m (Sum.inl i) + δ i = m (Sum.inr i) + γ i then
          Y.coeff m * ∏ i : Fin n, ((m (Sum.inl i) + δ i).factorial : ℂ)
        else 0 := by
    unfold diffAct
    rw [MvPolynomial.coeff_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.monomial_mul, one_mul,
      pderivMulti_monomial, MvPolynomial.coeff_monomial, one_mul]
    by_cases heq : ∀ i : Fin n, m (Sum.inl i) + δ i = m (Sum.inr i) + γ i
    · have hsub : leftPart m + δ - rightPart m = γ := by
        ext i
        change m (Sum.inl i) + δ i - m (Sum.inr i) = γ i
        have hi := heq i
        omega
      rw [if_pos hsub, if_pos heq, mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hi := heq i
      have hle : m (Sum.inr i) ≤ m (Sum.inl i) + δ i := by omega
      have hsub_i : m (Sum.inl i) + δ i - m (Sum.inr i) = γ i := by omega
      have hfac := factorial_mul_descFactorial_local (m (Sum.inl i) + δ i) (m (Sum.inr i)) hle
      rw [hsub_i] at hfac
      change ((Nat.descFactorial (m (Sum.inl i) + δ i) (m (Sum.inr i)) : ℕ) : ℂ) *
          ((γ i).factorial : ℂ) = ((m (Sum.inl i) + δ i).factorial : ℂ)
      rw [← Nat.cast_mul, mul_comm, hfac]
    · rw [if_neg heq]
      by_cases hsub : leftPart m + δ - rightPart m = γ
      · rw [if_pos hsub]
        have hlt : ∃ i : Fin n, m (Sum.inl i) + δ i < m (Sum.inr i) := by
          by_contra hall
          push Not at hall
          apply heq
          intro i
          have hi : m (Sum.inl i) + δ i - m (Sum.inr i) = γ i :=
            congrArg (fun f : Fin n →₀ ℕ => f i) hsub
          have hge := hall i
          omega
        rcases hlt with ⟨i, hi⟩
        have hdesc0 : Nat.descFactorial ((leftPart m + δ) i) (rightPart m i) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.2 (by change m (Sum.inl i) + δ i < m (Sum.inr i); exact hi)
        have hprod0 :
            (∏ l : Fin n, ((Nat.descFactorial ((leftPart m + δ) l) (rightPart m l) : ℕ) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hdesc0]; simp)
        rw [hprod0, mul_zero, zero_mul]
      · rw [if_neg hsub, mul_zero, zero_mul]
  have hrhs_coeff :
      (diffActPass Y (MvPolynomial.monomial δ 1)).coeff γ *
        (∏ i : Fin n, ((γ i).factorial : ℂ)) =
      fischerInner Y (MvPolynomial.monomial m' 1) := by
    unfold diffActPass
    rw [MvPolynomial.coeff_sum, Finset.sum_mul]
    unfold fischerInner
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.coeff_smul, smul_eq_mul, pderivMulti_monomial, one_mul,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hmm' : m = m'
    · subst hmm'
      have hsub : δ - rightPart m = 0 := tsub_self _
      have hadd : leftPart m + (δ - rightPart m) = γ := by rw [hsub, add_zero]
      simp only [hadd, ↓reduceIte, map_one, mul_one]
      have hdesc : ∀ i : Fin n, Nat.descFactorial (δ i) (rightPart m i) = (δ i).factorial := by
        intro i
        exact Nat.descFactorial_self (δ i)
      simp_rw [hdesc]
      unfold fischerWeight
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      have hprod :
          (∏ i : Fin n, (((δ i).factorial : ℂ) * ((γ i).factorial : ℂ))) =
          ∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℂ) := by
        apply Finset.prod_congr rfl
        intro i _
        change ((m (Sum.inr i)).factorial : ℂ) * ((m (Sum.inl i)).factorial : ℂ) = _
        push_cast
        ring
      rw [hprod, mul_comm]
    · simp only [Ne.symm hmm', ↓reduceIte, map_zero, mul_zero]
      by_cases hreq : rightPart m = δ
      · have hlne : leftPart m ≠ γ := by
          intro hleq
          apply hmm'
          ext x
          cases x with
          | inl i => exact congrArg (fun f : Fin n →₀ ℕ => f i) hleq
          | inr i => exact congrArg (fun f : Fin n →₀ ℕ => f i) hreq
        have hsub : δ - rightPart m = 0 := by rw [hreq, tsub_self]
        rw [hsub, add_zero, if_neg hlne, mul_zero, zero_mul]
      · have hlt : ∃ i : Fin n, δ i < rightPart m i := by
          by_contra hall
          push Not at hall
          apply hreq
          have hsum_eq : (∑ i : Fin n, rightPart m i) = ∑ i : Fin n, δ i := by
            rw [hδ]; exact (hY.1 m hm).2
          have hall_eq : ∀ i : Fin n, rightPart m i = δ i := by
            intro i
            by_contra hne
            have hlt_i : rightPart m i < δ i := lt_of_le_of_ne (hall i) hne
            have hsum_lt : (∑ l : Fin n, rightPart m l) < ∑ l : Fin n, δ l :=
              Finset.sum_lt_sum (fun l _ => hall l) ⟨i, Finset.mem_univ i, hlt_i⟩
            omega
          ext i
          exact hall_eq i
        rcases hlt with ⟨i, hi⟩
        have hdesc0 : Nat.descFactorial (δ i) (rightPart m i) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.2 hi
        have hprod0 :
            (∏ l : Fin n, ((Nat.descFactorial (δ l) (rightPart m l) : ℕ) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hdesc0]; simp)
        rw [hprod0]
        simp
  have hinner_lhs :
      sphereInner Y (MvPolynomial.monomial m' 1) =
        (((n - 1).factorial : ℂ) / ((n - 1 + j + k).factorial : ℂ)) *
          (∑ m ∈ Y.support,
            if ∀ i : Fin n, m (Sum.inl i) + δ i = m (Sum.inr i) + γ i then
              Y.coeff m * ∏ i : Fin n, ((m (Sum.inl i) + δ i).factorial : ℂ)
            else 0) := by
    unfold sphereInner
    rw [polyConj_monomial, map_one]
    conv_lhs => rw [Y.as_sum, Finset.sum_mul, sphereInt_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [MvPolynomial.monomial_mul, mul_one, sphereInt_monomial]
    unfold sphereWeight
    have hswap_inl : ∀ i : Fin n, m'.mapDomain Sum.swap (Sum.inl i) = δ i := by
      intro i
      simpa [δ, rightPart] using Finsupp.mapDomain_apply sum_swap_injective m' (Sum.inr i)
    have hswap_inr : ∀ i : Fin n, m'.mapDomain Sum.swap (Sum.inr i) = γ i := by
      intro i
      simpa [γ, leftPart] using Finsupp.mapDomain_apply sum_swap_injective m' (Sum.inl i)
    simp only [Finsupp.add_apply, hswap_inl, hswap_inr]
    split_ifs with hdiag
    · have hsum_deg : (∑ i : Fin n, (m (Sum.inl i) + δ i)) = j + k := by
        rw [Finset.sum_add_distrib, (hY.1 m hm).1, hδ]
      rw [hsum_deg, ← add_assoc]
      ring
    · simp
  rw [hinner_lhs, ← hlhs_coeff, hdiff, hrhs_coeff]

/-! ### Section 4: Mutual orthogonality and positivity of `sphereInner` -/

private lemma sphereInner_orthogonal {n : ℕ} (hn : 1 ≤ n) (j k j' k' : ℕ)
    (Y Y' : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (hY : IsComplexHarmonic j k Y) (hY' : IsComplexHarmonic j' k' Y')
    (hne : j ≠ j' ∨ k ≠ k') : sphereInner Y Y' = 0 := by
  by_cases hbal : j + k' = k + j'
  · have hlt_or : j < j' ∨ j' < j := by
      rcases lt_trichotomy j j' with h | h | h
      · exact Or.inl h
      · exfalso; rcases hne with hne | hne <;> omega
      · exact Or.inr h
    have hcore : ∀ a b a' b' (A B : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic a b A → IsComplexHarmonic a' b' B →
        a + b' = b + a' → a < a' → sphereInner A B = 0 := by
      intro a b a' b' A B hA hB hEq hlt
      set r := a' - a
      have hr : 1 ≤ r := by omega
      have hdeg : IsBidegree a' b' (normSqPoly n ^ r * A) := by
        have h1 := isBidegree_mul (isBidegree_normSqPoly_pow r) hA.1
        have ha' : r + a = a' := by omega
        have hb' : r + b = b' := by omega
        rwa [ha', hb'] at h1
      rw [← sphereInner_normSqPoly_pow_left hn r A B, sphereInner_symm,
        sphereInner_harmonic_eq_fischer a' b' B (normSqPoly n ^ r * A) hB hdeg,
        map_mul, ← fischerInner_symm]
      have hr1 : r = 1 + (r - 1) := by omega
      rw [hr1, pow_add, pow_one, mul_assoc, fischerInner_normSqPoly_adjoint, hB.2,
        fischerInner_zero_right, mul_zero]
    rcases hlt_or with hlt | hgt
    · exact hcore j k j' k' Y Y' hY hY' hbal hlt
    · rw [sphereInner_symm, hcore j' k' j k Y' Y hY' hY (by omega) hgt, map_zero]
  · unfold sphereInner
    have hmulB : IsBidegree (j + k') (k + j') (Y * polyConj Y') :=
      isBidegree_mul hY.1 (isBidegree_polyConj hY'.1)
    unfold sphereInt
    apply Finset.sum_eq_zero
    intro m hm
    have hnot : ¬ ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) := by
      intro hall
      apply hbal
      have h1 := hmulB m hm
      rw [← h1.1, ← h1.2]
      apply Finset.sum_congr rfl
      intro i _
      exact hall i
    simp [hnot]

private lemma bidegree_congr_harmonic_sum {n : ℕ} (hn : 1 ≤ n) :
    ∀ (j k : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ), IsBidegree j k P →
      ∃ (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (R : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        (∀ p ∈ S, IsComplexHarmonic p.1 p.2 (H p)) ∧
        P = (∑ p ∈ S, H p) + (normSqPoly n - 1) * R := by
  intro j
  induction j with
  | zero =>
    intro k P hP
    refine ⟨{(0, k)}, fun _ => P, 0, ?_, by simp⟩
    intro p hp
    have heq : p = (0, k) := Finset.mem_singleton.1 hp
    subst heq
    exact ⟨hP, complexLaplacian_eq_zero_of_zero hP (Or.inl rfl)⟩
  | succ j ih =>
    intro k P hP
    rcases (harmonic_decomposition hn (j + 1) k P hP).1 with ⟨H₀, Q, hH₀, hQ0, hQb, hPe⟩
    by_cases hk0 : k = 0
    · rw [hQ0 (Or.inr hk0), mul_zero, add_zero] at hPe
      refine ⟨{(j + 1, k)}, fun _ => H₀, 0, ?_, by simp [hPe]⟩
      intro p hp
      have heq : p = (j + 1, k) := Finset.mem_singleton.1 hp
      subst heq
      exact hH₀
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
      have hQdeg : IsBidegree j (k - 1) Q := hQb (Nat.succ_pos j) hk1
      rcases ih (k - 1) Q hQdeg with ⟨S, H, R, hH, hQe⟩
      by_cases hmem : (j + 1, k) ∈ S
      · refine ⟨S, fun p => if p = (j + 1, k) then H₀ + H p else H p, Q + R, ?_, ?_⟩
        · intro p hp
          dsimp only
          split_ifs with heq
          · subst heq
            exact ⟨isBidegree_add hH₀.1 (hH _ hp).1,
              by rw [complexLaplacian_add, hH₀.2, (hH _ hp).2, add_zero]⟩
          · exact hH p hp
        · have hsum : (∑ p ∈ S, if p = (j + 1, k) then H₀ + H p else H p) =
              H₀ + ∑ p ∈ S, H p := by
            rw [← Finset.add_sum_erase _ _ hmem]
            conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
            simp only [↓reduceIte]
            have hrest :
                (∑ p ∈ S.erase (j + 1, k), if p = (j + 1, k) then H₀ + H p else H p) =
                ∑ p ∈ S.erase (j + 1, k), H p := by
              apply Finset.sum_congr rfl
              intro p hp
              have hne : p ≠ (j + 1, k) := (Finset.mem_erase.1 hp).1
              simp [hne]
            rw [hrest]
            ring
          rw [hsum, hPe]
          calc
            H₀ + normSqPoly n * Q = H₀ + Q + (normSqPoly n - 1) * Q := by ring
            _ = H₀ + ((∑ p ∈ S, H p) + (normSqPoly n - 1) * R) + (normSqPoly n - 1) * Q := by
                  rw [← hQe]
            _ = H₀ + (∑ p ∈ S, H p) + (normSqPoly n - 1) * (Q + R) := by ring
      · refine ⟨insert (j + 1, k) S, fun p => if p = (j + 1, k) then H₀ else H p, Q + R, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.1 hp with rfl | hpS
          · simpa using hH₀
          · have hne : p ≠ (j + 1, k) := fun h => hmem (h ▸ hpS)
            simpa [hne] using hH p hpS
        · rw [Finset.sum_insert hmem]
          simp only [↓reduceIte]
          have hrest :
              (∑ p ∈ S, if p = (j + 1, k) then H₀ else H p) = ∑ p ∈ S, H p := by
            apply Finset.sum_congr rfl
            intro p hp
            have hne : p ≠ (j + 1, k) := fun h => hmem (h ▸ hp)
            simp [hne]
          rw [hrest, hPe]
          calc
            H₀ + normSqPoly n * Q = H₀ + Q + (normSqPoly n - 1) * Q := by ring
            _ = H₀ + ((∑ p ∈ S, H p) + (normSqPoly n - 1) * R) + (normSqPoly n - 1) * Q := by
                  rw [← hQe]
            _ = H₀ + (∑ p ∈ S, H p) + (normSqPoly n - 1) * (Q + R) := by ring

private lemma poly_congr_harmonic_sum {n : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    ∃ (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → MvPolynomial (Fin n ⊕ Fin n) ℂ)
      (R : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      (∀ p ∈ S, IsComplexHarmonic p.1 p.2 (H p)) ∧
      P = (∑ p ∈ S, H p) + (normSqPoly n - 1) * R := by
  have hsingle : ∀ m : (Fin n ⊕ Fin n) →₀ ℕ,
      ∃ (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (R : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        (∀ p ∈ S, IsComplexHarmonic p.1 p.2 (H p)) ∧
        MvPolynomial.monomial m (P.coeff m) = (∑ p ∈ S, H p) + (normSqPoly n - 1) * R := by
    intro m
    have hdeg : IsBidegree (∑ i : Fin n, m (Sum.inl i)) (∑ i : Fin n, m (Sum.inr i))
        (MvPolynomial.monomial m (P.coeff m)) := by
      intro m' hm'
      have heq : m' = m := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm')
      subst heq
      exact ⟨rfl, rfl⟩
    exact bidegree_congr_harmonic_sum hn _ _ _ hdeg
  have hmerge : ∀ (A B : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      (∃ (S₁ : Finset (ℕ × ℕ)) (H₁ : ℕ × ℕ → MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (R₁ : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        (∀ p ∈ S₁, IsComplexHarmonic p.1 p.2 (H₁ p)) ∧
        A = (∑ p ∈ S₁, H₁ p) + (normSqPoly n - 1) * R₁) →
      (∃ (S₂ : Finset (ℕ × ℕ)) (H₂ : ℕ × ℕ → MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (R₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        (∀ p ∈ S₂, IsComplexHarmonic p.1 p.2 (H₂ p)) ∧
        B = (∑ p ∈ S₂, H₂ p) + (normSqPoly n - 1) * R₂) →
      ∃ (S : Finset (ℕ × ℕ)) (H : ℕ × ℕ → MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (R : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        (∀ p ∈ S, IsComplexHarmonic p.1 p.2 (H p)) ∧
        A + B = (∑ p ∈ S, H p) + (normSqPoly n - 1) * R := by
    rintro A B ⟨S₁, H₁, R₁, hH₁, hA⟩ ⟨S₂, H₂, R₂, hH₂, hB⟩
    refine ⟨S₁ ∪ S₂,
      fun p => (if p ∈ S₁ then H₁ p else 0) + (if p ∈ S₂ then H₂ p else 0),
      R₁ + R₂, ?_, ?_⟩
    · intro p _
      have h1 : IsComplexHarmonic p.1 p.2 (if p ∈ S₁ then H₁ p else 0) := by
        split_ifs with hp
        · exact hH₁ p hp
        · exact ⟨isBidegree_zero, by simp [complexLaplacian]⟩
      have h2 : IsComplexHarmonic p.1 p.2 (if p ∈ S₂ then H₂ p else 0) := by
        split_ifs with hp
        · exact hH₂ p hp
        · exact ⟨isBidegree_zero, by simp [complexLaplacian]⟩
      exact ⟨isBidegree_add h1.1 h2.1, by rw [complexLaplacian_add, h1.2, h2.2, add_zero]⟩
    · rw [Finset.sum_add_distrib]
      have hs1 : (∑ p ∈ S₁ ∪ S₂, if p ∈ S₁ then H₁ p else 0) = ∑ p ∈ S₁, H₁ p := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · apply Finset.sum_congr rfl; intro p hp; simp [hp]
        · intro p _ hp; simp [hp]
      have hs2 : (∑ p ∈ S₁ ∪ S₂, if p ∈ S₂ then H₂ p else 0) = ∑ p ∈ S₂, H₂ p := by
        rw [← Finset.sum_subset Finset.subset_union_right]
        · apply Finset.sum_congr rfl; intro p hp; simp [hp]
        · intro p _ hp; simp [hp]
      rw [hs1, hs2, hA, hB]
      ring
  rw [P.as_sum]
  induction P.support using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun _ => 0, 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  | insert m s hm ih =>
    rw [Finset.sum_insert hm]
    exact hmerge _ _ (hsingle m) ih

private lemma sphereInner_positivity {n : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    0 ≤ (sphereInner P P).re ∧ (sphereInner P P).im = 0 := by
  rcases poly_congr_harmonic_sum hn P with ⟨S, H, R, hH, hP⟩
  have hvanish : ∀ A : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      sphereInt ((normSqPoly n - 1) * A) = 0 := by
    intro A
    rw [sub_mul, one_mul, sphereInt_sub, sphereInt_normSqPoly_mul hn, sub_self]
  have hinner_eq : sphereInner P P = sphereInner (∑ p ∈ S, H p) (∑ p ∈ S, H p) := by
    set G := ∑ p ∈ S, H p
    rw [hP]
    unfold sphereInner
    rw [polyConj_add, polyConj_mul, polyConj_sub, polyConj_normSqPoly]
    have h1 : polyConj (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 1 := by simp [polyConj]
    rw [h1]
    have hexp : (G + (normSqPoly n - 1) * R) * (polyConj G + (normSqPoly n - 1) * polyConj R) =
        G * polyConj G +
        (normSqPoly n - 1) * (R * polyConj G + G * polyConj R + (normSqPoly n - 1) * R * polyConj R) := by
      ring
    rw [hexp, sphereInt_add, hvanish, add_zero]
  rw [hinner_eq, sphereInner_sum_left]
  have hdiag :
      (∑ p ∈ S, sphereInner (H p) (∑ q ∈ S, H q)) =
      ∑ p ∈ S, sphereInner (H p) (H p) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [sphereInner_sum_right, Finset.sum_eq_single p]
    · intro q hq hqp
      have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra hall
        push Not at hall
        exact hqp (Prod.ext hall.1.symm hall.2.symm)
      exact sphereInner_orthogonal hn p.1 p.2 q.1 q.2 (H p) (H q) (hH p hp) (hH q hq) hne
    · intro hnot; exact absurd hp hnot
  rw [hdiag, re_sum_local, im_sum_local]
  constructor
  · apply Finset.sum_nonneg
    intro p hp
    rw [sphereInner_harmonic_eq_fischer p.1 p.2 (H p) (H p) (hH p hp) (hH p hp).1]
    set r : ℝ := ((n - 1).factorial : ℝ) / ((n - 1 + p.1 + p.2).factorial : ℝ)
    have hcoeff :
        (((n - 1).factorial : ℂ) / ((n - 1 + p.1 + p.2).factorial : ℂ)) = (r : ℂ) := by
      simp only [r, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (fischerInner_self_re_im (H p)).1
  · apply Finset.sum_eq_zero
    intro p hp
    rw [sphereInner_harmonic_eq_fischer p.1 p.2 (H p) (H p) (hH p hp) (hH p hp).1]
    set r : ℝ := ((n - 1).factorial : ℝ) / ((n - 1 + p.1 + p.2).factorial : ℝ)
    have hcoeff :
        (((n - 1).factorial : ℂ) / ((n - 1 + p.1 + p.2).factorial : ℂ)) = (r : ℂ) := by
      simp only [r, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hcoeff, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      (fischerInner_self_re_im (H p)).2, mul_zero]

theorem part2_positivity_orthogonality_and_decomposition :
    ∀ (n : ℕ), 1 ≤ n →
      (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ,
        0 ≤ (sphereInner P P).re ∧ (sphereInner P P).im = 0) ∧
      (∀ j k j' k' (Y Y' : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic j k Y → IsComplexHarmonic j' k' Y' →
        (j ≠ j' ∨ k ≠ k') → sphereInner Y Y' = 0) ∧
      (∀ j k (P : MvPolynomial (Fin n ⊕ Fin n) ℂ), IsBidegree j k P →
        (∃ H Q : MvPolynomial (Fin n ⊕ Fin n) ℂ,
          IsComplexHarmonic j k H ∧
          (j = 0 ∨ k = 0 → Q = 0) ∧
          (1 ≤ j → 1 ≤ k → IsBidegree (j - 1) (k - 1) Q) ∧
          P = H + normSqPoly n * Q) ∧
        (∀ H₁ H₂ Q₁ Q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ,
          IsComplexHarmonic j k H₁ → IsComplexHarmonic j k H₂ →
          (j = 0 ∨ k = 0 → Q₁ = 0 ∧ Q₂ = 0) →
          (1 ≤ j → 1 ≤ k → IsBidegree (j - 1) (k - 1) Q₁ ∧ IsBidegree (j - 1) (k - 1) Q₂) →
          H₁ + normSqPoly n * Q₁ = H₂ + normSqPoly n * Q₂ →
          H₁ = H₂ ∧ Q₁ = Q₂)) := by
  intro n hn
  exact ⟨sphereInner_positivity hn, sphereInner_orthogonal hn, harmonic_decomposition hn⟩

end OMA.S_mo_232987.Part2

end Part2Section

section Part3Section

namespace OMA.S_mo_232987.Part3

open OMA.S_mo_232987

private abbrev BasePoly (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℂ
private abbrev WPoly (n : ℕ) := MvPolynomial (Fin n) (BasePoly n)
private abbrev LiftPoly (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) (BasePoly n)

private noncomputable def mL {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  m.comapDomain Sum.inl Sum.inl_injective.injOn

private noncomputable def mR {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n →₀ ℕ :=
  m.comapDomain Sum.inr Sum.inr_injective.injOn

private lemma mL_apply {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (i : Fin n) :
    mL m i = m (Sum.inl i) := rfl

private lemma mR_apply {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (i : Fin n) :
    mR m i = m (Sum.inr i) := rfl

private lemma mL_add {n : ℕ} (m₁ m₂ : (Fin n ⊕ Fin n) →₀ ℕ) :
    mL (m₁ + m₂) = mL m₁ + mL m₂ := by
  ext i; rfl

private lemma mR_add {n : ℕ} (m₁ m₂ : (Fin n ⊕ Fin n) →₀ ℕ) :
    mR (m₁ + m₂) = mR m₁ + mR m₂ := by
  ext i; rfl

private lemma mL_single_inr {n : ℕ} (i : Fin n) (k : ℕ) :
    mL (Finsupp.single (Sum.inr i) k) = 0 := by
  ext j
  simp [mL_apply]

private lemma mR_single_inr {n : ℕ} (i : Fin n) (k : ℕ) :
    mR (Finsupp.single (Sum.inr i) k) = Finsupp.single i k := by
  ext j
  simp only [mR_apply, Finsupp.single_apply, Sum.inr.injEq]

private lemma mL_mapDomain_inl {n : ℕ} (β : Fin n →₀ ℕ) :
    mL (β.mapDomain Sum.inl) = β := by
  ext i
  exact Finsupp.mapDomain_apply Sum.inl_injective β i

private lemma mR_mapDomain_inl {n : ℕ} (β : Fin n →₀ ℕ) :
    mR (β.mapDomain Sum.inl) = 0 := by
  ext i
  rw [mR_apply, Finsupp.coe_zero, Pi.zero_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨j, h⟩
  cases h

private lemma descFactorial_mul_factorial_sub {b k : ℕ} (h : k ≤ b) :
    b.descFactorial k * (b - k).factorial = b.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k ≤ b := Nat.le_of_succ_le h
    have hsub : b - k = (b - (k + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ, mul_comm (b - k), mul_assoc]
    have hfac : (b - k) * (b - (k + 1)).factorial = (b - k).factorial := by
      rw [hsub, Nat.factorial_succ]
    rw [hfac]
    exact ih hk

private lemma smul_complex_eq_C_smul {n : ℕ} (c : ℂ) (P : WPoly n) :
    c • P = (MvPolynomial.C c : BasePoly n) • P := by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.smul_eq_C_mul]

private lemma pderiv_smul_complex {n : ℕ} (i : Fin n) (c : ℂ) (P : WPoly n) :
    MvPolynomial.pderiv i (c • P) = c • MvPolynomial.pderiv i P := by
  rw [smul_complex_eq_C_smul, smul_complex_eq_C_smul]
  exact (MvPolynomial.pderiv i).map_smul (MvPolynomial.C c) P

private lemma pderiv_comm_gen {σ R : Type*} [CommRing R]
    (x y : σ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv x (MvPolynomial.pderiv y P) =
      MvPolynomial.pderiv y (MvPolynomial.pderiv x P) := by
  classical
  by_cases hxy : x = y
  · subst hxy; rfl
  · apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
    have hadd : m + Finsupp.single x 1 + Finsupp.single y 1 =
        m + Finsupp.single y 1 + Finsupp.single x 1 := add_right_comm _ _ _
    have h1 : (m + Finsupp.single x 1 : σ →₀ ℕ) y = m y := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hxy), add_zero]
    have h2 : (m + Finsupp.single y 1 : σ →₀ ℕ) x = m x := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxy, add_zero]
    rw [hadd, h1, h2, mul_right_comm]

private lemma coeff_X_mul_gen {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (x : σ) (P : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (MvPolynomial.X x * P).coeff m =
      if 1 ≤ m x then P.coeff (m - Finsupp.single x 1) else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hpos : 1 ≤ m x
    · rw [if_pos hpos]
      have hiff : Finsupp.single x 1 + β = m ↔ β = m - Finsupp.single x 1 := by
        constructor
        · intro h
          ext y
          have hy := DFunLike.congr_fun h y
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hy ⊢
          split_ifs at hy ⊢ <;> omega
        · intro h
          ext y
          have hy := DFunLike.congr_fun h y
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hy ⊢
          split_ifs at hy ⊢ with hxy
          · subst hxy; omega
          · omega
      by_cases h : Finsupp.single x 1 + β = m
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]
    · rw [if_neg hpos]
      have hne : Finsupp.single x 1 + β ≠ m := by
        intro h
        have hx := DFunLike.congr_fun h x
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hx
        omega
      rw [if_neg hne]
  | add p q ihp ihq =>
    rw [mul_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, ihp, ihq]
    split_ifs <;> simp

private lemma pderiv_iterate_add {n : ℕ} (i : Fin n) (k : ℕ) (P Q : WPoly n) :
    (MvPolynomial.pderiv i)^[k] (P + Q) =
      (MvPolynomial.pderiv i)^[k] P + (MvPolynomial.pderiv i)^[k] Q := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, map_add]
    exact ih _ _

private lemma pderiv_iterate_zero {n : ℕ} (i : Fin n) (k : ℕ) :
    (MvPolynomial.pderiv i)^[k] (0 : WPoly n) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, map_zero]
    exact ih

private lemma pderiv_iterate_smul_base {n : ℕ} (i : Fin n) (k : ℕ)
    (r : BasePoly n) (P : WPoly n) :
    (MvPolynomial.pderiv i)^[k] (r • P) = r • (MvPolynomial.pderiv i)^[k] P := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [(MvPolynomial.pderiv i).map_smul r P]
    exact ih _

private lemma iterate_comm_gen {α : Type*} (f g : α → α) (h : ∀ x, g (f x) = f (g x))
    (k : ℕ) (x : α) : g (f^[k] x) = f^[k] (g x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h]

private lemma pderiv_iterate_comm {n : ℕ} (i j : Fin n) (k : ℕ) (P : WPoly n) :
    MvPolynomial.pderiv j ((MvPolynomial.pderiv i)^[k] P) =
      (MvPolynomial.pderiv i)^[k] (MvPolynomial.pderiv j P) :=
  iterate_comm_gen (MvPolynomial.pderiv i) (MvPolynomial.pderiv j)
    (fun Q => pderiv_comm_gen j i Q) k P

private lemma pderiv_iterate_monomial {n : ℕ} (i : Fin n) (k : ℕ)
    (β : Fin n →₀ ℕ) (r : BasePoly n) :
    (MvPolynomial.pderiv i)^[k] (MvPolynomial.monomial β r) =
      if k ≤ β i then
        ((β i).descFactorial k : ℕ) •
          MvPolynomial.monomial (β - Finsupp.single i k) r
      else 0 := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    by_cases h1 : k + 1 ≤ β i
    · have hk : k ≤ β i := Nat.le_of_succ_le h1
      rw [if_pos hk, if_pos h1, map_nsmul, MvPolynomial.pderiv_monomial]
      have hsub : (β - Finsupp.single i k) i = β i - k := by
        simp [Finsupp.tsub_apply]
      rw [hsub]
      have hsingle : (β - Finsupp.single i k) - Finsupp.single i 1 =
          β - Finsupp.single i (k + 1) := by
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hj : i = j
        · subst hj; simp; omega
        · simp [hj]
      rw [hsingle]
      have hmul : (MvPolynomial.monomial (β - Finsupp.single i (k + 1))) (r * ((β i - k : ℕ) : BasePoly n)) =
          (β i - k) • MvPolynomial.monomial (β - Finsupp.single i (k + 1)) r := by
        rw [mul_comm, ← nsmul_eq_mul, map_nsmul]
      rw [hmul, smul_smul, mul_comm ((β i).descFactorial k), ← Nat.descFactorial_succ]
    · rw [if_neg h1]
      by_cases hk : k ≤ β i
      · rw [if_pos hk, map_nsmul, MvPolynomial.pderiv_monomial]
        have hsub : (β - Finsupp.single i k) i = 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        simp [hsub]
      · rw [if_neg hk, map_zero]

private noncomputable def pderivFold {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ)
    (P : WPoly n) : WPoly n :=
  l.foldl (fun acc i => (MvPolynomial.pderiv i)^[α i] acc) P

private lemma pderivFold_nil {n : ℕ} (α : Fin n →₀ ℕ) (P : WPoly n) :
    pderivFold [] α P = P := rfl

private lemma pderivFold_cons {n : ℕ} (i : Fin n) (l : List (Fin n)) (α : Fin n →₀ ℕ)
    (P : WPoly n) :
    pderivFold (i :: l) α P = pderivFold l α ((MvPolynomial.pderiv i)^[α i] P) := rfl

private noncomputable def pderivMulti {n : ℕ} (α : Fin n →₀ ℕ) (P : WPoly n) : WPoly n :=
  pderivFold (List.finRange n) α P

private lemma pderivFold_add {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ)
    (P Q : WPoly n) :
    pderivFold l α (P + Q) = pderivFold l α P + pderivFold l α Q := by
  induction l generalizing P Q with
  | nil => rfl
  | cons i l ih =>
    rw [pderivFold_cons, pderivFold_cons, pderivFold_cons, pderiv_iterate_add]
    exact ih _ _

private lemma pderivFold_zero {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ) :
    pderivFold l α 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [pderivFold_cons, pderiv_iterate_zero]
    exact ih

private lemma pderivFold_smul_base {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ)
    (r : BasePoly n) (P : WPoly n) :
    pderivFold l α (r • P) = r • pderivFold l α P := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    rw [pderivFold_cons, pderivFold_cons, pderiv_iterate_smul_base]
    exact ih _

private lemma pderivFold_nsmul {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ)
    (k : ℕ) (P : WPoly n) :
    pderivFold l α (k • P) = k • pderivFold l α P := by
  induction k with
  | zero => simp [pderivFold_zero]
  | succ k ih =>
    rw [succ_nsmul, pderivFold_add, ih, succ_nsmul]

private lemma pderivFold_comm_pderiv {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ)
    (j : Fin n) (P : WPoly n) :
    MvPolynomial.pderiv j (pderivFold l α P) =
      pderivFold l α (MvPolynomial.pderiv j P) := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    rw [pderivFold_cons, pderivFold_cons, ih, pderiv_iterate_comm]

private lemma pderivFold_add_single {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (α : Fin n →₀ ℕ) (j : Fin n) (P : WPoly n) :
    pderivFold l (α + Finsupp.single j 1) P =
      if j ∈ l then MvPolynomial.pderiv j (pderivFold l α P)
      else pderivFold l α P := by
  induction l generalizing P with
  | nil => simp [pderivFold_nil]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hi_not_mem, hl_nodup⟩
    rw [pderivFold_cons, pderivFold_cons]
    simp only [List.mem_cons]
    by_cases hji : j = i
    · subst hji
      rw [if_pos (Or.inl rfl)]
      have hα : (α + Finsupp.single j 1 : Fin n →₀ ℕ) j = α j + 1 := by
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
      rw [hα, Function.iterate_succ_apply']
      have h1 := ih hl_nodup (MvPolynomial.pderiv j ((MvPolynomial.pderiv j)^[α j] P))
      rw [if_neg hi_not_mem] at h1
      rw [h1, pderivFold_comm_pderiv]
    · have hα : (α + Finsupp.single j 1 : Fin n →₀ ℕ) i = α i := by
        rw [Finsupp.add_apply, Finsupp.single_apply, if_neg hji, add_zero]
      rw [hα]
      have h1 := ih hl_nodup ((MvPolynomial.pderiv i)^[α i] P)
      by_cases hmem : j ∈ l
      · rw [if_pos hmem] at h1
        rw [if_pos (Or.inr hmem)]
        exact h1
      · rw [if_neg hmem] at h1
        rw [if_neg (by simp [hji, hmem])]
        exact h1

private lemma pderivMulti_add {n : ℕ} (α : Fin n →₀ ℕ) (P Q : WPoly n) :
    pderivMulti α (P + Q) = pderivMulti α P + pderivMulti α Q :=
  pderivFold_add _ _ _ _

private lemma pderivMulti_zero {n : ℕ} (α : Fin n →₀ ℕ) :
    pderivMulti α 0 = 0 :=
  pderivFold_zero _ _

private lemma pderivMulti_smul_base {n : ℕ} (α : Fin n →₀ ℕ) (r : BasePoly n) (P : WPoly n) :
    pderivMulti α (r • P) = r • pderivMulti α P :=
  pderivFold_smul_base _ _ _ _

private lemma pderivMulti_zero_idx {n : ℕ} (P : WPoly n) :
    pderivMulti 0 P = P := by
  have h : ∀ l : List (Fin n), ∀ Q : WPoly n, pderivFold l 0 Q = Q := by
    intro l
    induction l with
    | nil => intro Q; rfl
    | cons i l ih =>
      intro Q
      rw [pderivFold_cons]
      simp only [Finsupp.coe_zero, Pi.zero_apply, Function.iterate_zero, id_eq]
      exact ih Q
  exact h (List.finRange n) P

private lemma pderivMulti_add_single {n : ℕ} (α : Fin n →₀ ℕ) (j : Fin n) (P : WPoly n) :
    pderivMulti (α + Finsupp.single j 1) P = MvPolynomial.pderiv j (pderivMulti α P) := by
  unfold pderivMulti
  rw [pderivFold_add_single _ (List.nodup_finRange n), if_pos (List.mem_finRange j)]

private lemma pderivFold_monomial {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (α β : Fin n →₀ ℕ) (r : BasePoly n) :
    pderivFold l α (MvPolynomial.monomial β r) =
      if ∀ i ∈ l, α i ≤ β i then
        (l.map (fun i => (β i).descFactorial (α i))).prod •
          MvPolynomial.monomial (β - l.foldl (fun acc i => acc + Finsupp.single i (α i)) 0) r
      else 0 := by
  induction l generalizing β with
  | nil =>
    simp [pderivFold_nil]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rcases hl with ⟨hi_not_mem, hl_nodup⟩
    rw [pderivFold_cons, pderiv_iterate_monomial]
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    have hfold_shift : ∀ (l' : List (Fin n)) (a : Fin n →₀ ℕ),
        l'.foldl (fun acc j => acc + Finsupp.single j (α j)) a =
          a + l'.foldl (fun acc j => acc + Finsupp.single j (α j)) 0 := by
      intro l'
      induction l' with
      | nil => intro a; simp
      | cons x xs ih' =>
        intro a
        simp only [List.foldl_cons, zero_add]
        rw [ih', ih' (Finsupp.single x (α x)), add_assoc]
    by_cases hi : α i ≤ β i
    · rw [if_pos hi, pderivFold_nsmul, ih hl_nodup]
      have hβ_other : ∀ j ∈ l, (β - Finsupp.single i (α i)) j = β j := by
        intro j hj
        have hne : i ≠ j := fun h => hi_not_mem (h ▸ hj)
        simp [Finsupp.tsub_apply, hne]
      have hcond : (∀ j ∈ l, α j ≤ (β - Finsupp.single i (α i)) j) ↔
          (∀ j ∈ i :: l, α j ≤ β j) := by
        constructor
        · intro h j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hi
          · rw [← hβ_other j hj']; exact h j hj'
        · intro h j hj
          rw [hβ_other j hj]
          exact h j (List.mem_cons_of_mem i hj)
      by_cases hall : ∀ j ∈ i :: l, α j ≤ β j
      · rw [if_pos (hcond.mpr hall), if_pos hall, smul_smul]
        have hmap : l.map (fun j => ((β - Finsupp.single i (α i)) j).descFactorial (α j)) =
            l.map (fun j => (β j).descFactorial (α j)) :=
          List.map_congr_left (fun j hj => by rw [hβ_other j hj])
        rw [hmap, zero_add, hfold_shift l (Finsupp.single i (α i))]
        apply congrArg (fun d => ((β i).descFactorial (α i) *
            (l.map (fun j => (β j).descFactorial (α j))).prod) • MvPolynomial.monomial d r)
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.add_apply]
        omega
      · rw [if_neg (mt hcond.mp hall), if_neg hall, smul_zero]
    · rw [if_neg hi, pderivFold_zero]
      have hnot : ¬ ∀ j ∈ i :: l, α j ≤ β j := fun h => hi (h i (List.mem_cons_self))
      rw [if_neg hnot]

private lemma pderivMulti_monomial_coeff_zero {n : ℕ} (α β : Fin n →₀ ℕ) (r : BasePoly n) :
    (pderivMulti α (MvPolynomial.monomial β r)).coeff 0 =
      if α = β then (∏ i : Fin n, (α i).factorial) • r else 0 := by
  unfold pderivMulti
  rw [pderivFold_monomial _ (List.nodup_finRange n)]
  have hfold_eq : (List.finRange n).foldl (fun acc i => acc + Finsupp.single i (α i)) 0 = α := by
    have hsum : ∀ (l : List (Fin n)) (a : Fin n →₀ ℕ),
        l.foldl (fun acc i => acc + Finsupp.single i (α i)) a =
          a + (l.map (fun i => Finsupp.single i (α i))).sum := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x xs ih =>
        intro a
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        rw [ih, add_assoc]
    rw [hsum, zero_add]
    ext j
    have hcoeff : ∀ (l : List (Fin n)),
        ((l.map (fun i => Finsupp.single i (α i))).sum) j =
          if j ∈ l then (l.count j) * α j else 0 := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih,
          Finsupp.single_apply, List.mem_cons]
        by_cases hxj : x = j
        · subst hxj
          rw [if_pos rfl, if_pos (Or.inl rfl), List.count_cons_self]
          by_cases hmem : x ∈ xs
          · rw [if_pos hmem, Nat.add_mul, one_mul, add_comm]
          · rw [if_neg hmem, List.count_eq_zero.mpr hmem]
            simp
        · have hne : j ≠ x := Ne.symm hxj
          rw [if_neg hxj, zero_add, List.count_cons_of_ne hxj]
          simp [hne]
    rw [hcoeff, if_pos (List.mem_finRange j)]
    have hc : (List.finRange n).count j = 1 :=
      (List.Nodup.count (a := j) (List.nodup_finRange n)).trans (if_pos (List.mem_finRange j))
    rw [hc, one_mul]
  rw [hfold_eq]
  by_cases hαβ : α = β
  · subst hαβ
    have hall : ∀ i ∈ List.finRange n, α i ≤ α i := fun _ _ => le_rfl
    rw [if_pos hall, if_pos rfl, tsub_self, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_monomial, if_pos rfl]
    congr 1
    have hprod : ((List.finRange n).map (fun i => (α i).descFactorial (α i))).prod =
        ∏ i : Fin n, (α i).factorial := by
      have h1 : (List.finRange n).map (fun i => (α i).descFactorial (α i)) =
          (List.finRange n).map (fun i => (α i).factorial) :=
        List.map_congr_left (fun i _ => Nat.descFactorial_self (α i))
      rw [h1, ← Fin.prod_univ_def]
    exact hprod
  · rw [if_neg hαβ]
    by_cases hall : ∀ i ∈ List.finRange n, α i ≤ β i
    · rw [if_pos hall, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hne : β - α ≠ 0 := by
        intro h0
        apply hαβ
        ext i
        have h1 : β i - α i = 0 := by
          have := DFunLike.congr_fun h0 i
          simpa [Finsupp.tsub_apply] using this
        have h2 : α i ≤ β i := hall i (List.mem_finRange i)
        omega
      rw [if_neg hne, smul_zero]
    · rw [if_neg hall, MvPolynomial.coeff_zero]

private noncomputable def diffToPoly {n : ℕ} (F : LiftPoly n) : WPoly n :=
  ∑ m ∈ F.support, pderivMulti (mR m) (MvPolynomial.monomial (mL m) (F.coeff m))

private lemma diffToPoly_eq_sum {n : ℕ} (F : LiftPoly n)
    (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)) (hs : F.support ⊆ s) :
    diffToPoly F =
      ∑ m ∈ s, pderivMulti (mR m) (MvPolynomial.monomial (mL m) (F.coeff m)) := by
  unfold diffToPoly
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, pderivMulti_zero]

private lemma diffToPoly_zero {n : ℕ} : diffToPoly (0 : LiftPoly n) = 0 := by
  simp [diffToPoly]

private lemma diffToPoly_add {n : ℕ} (F G : LiftPoly n) :
    diffToPoly (F + G) = diffToPoly F + diffToPoly G := by
  classical
  let s := F.support ∪ G.support
  have hFG : (F + G).support ⊆ s := MvPolynomial.support_add
  rw [diffToPoly_eq_sum (F + G) s hFG,
    diffToPoly_eq_sum F s Finset.subset_union_left,
    diffToPoly_eq_sum G s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, map_add, pderivMulti_add]

private lemma diffToPoly_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → LiftPoly n) :
    diffToPoly (∑ x ∈ s, f x) = ∑ x ∈ s, diffToPoly (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [diffToPoly_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, diffToPoly_add, ih, Finset.sum_insert ha]

private lemma diffToPoly_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (r : BasePoly n) :
    diffToPoly (MvPolynomial.monomial m r) =
      pderivMulti (mR m) (MvPolynomial.monomial (mL m) r) := by
  by_cases hr : r = 0
  · subst hr; simp [diffToPoly_zero, pderivMulti_zero]
  · unfold diffToPoly
    rw [MvPolynomial.support_monomial, if_neg hr, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma diffToPoly_C_mul {n : ℕ} (r : BasePoly n) (F : LiftPoly n) :
    diffToPoly (MvPolynomial.C r * F) = MvPolynomial.C r * diffToPoly F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.C_mul_monomial, diffToPoly_monomial, diffToPoly_monomial,
      ← MvPolynomial.smul_eq_C_mul, ← pderivMulti_smul_base, MvPolynomial.smul_monomial,
      smul_eq_mul]
  | add p q ihp ihq =>
    rw [mul_add, diffToPoly_add, diffToPoly_add, mul_add, ihp, ihq]

private lemma diffToPoly_X_inr_mul {n : ℕ} (i : Fin n) (F : LiftPoly n) :
    diffToPoly (MvPolynomial.X (Sum.inr i) * F) =
      MvPolynomial.pderiv i (diffToPoly F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
      diffToPoly_monomial, diffToPoly_monomial,
      mL_add, mL_single_inr, zero_add,
      mR_add, mR_single_inr, add_comm, pderivMulti_add_single]
  | add p q ihp ihq =>
    rw [mul_add, diffToPoly_add, diffToPoly_add, map_add, ihp, ihq]

private noncomputable def Dz {n : ℕ} (P : WPoly n) : WPoly n :=
  ∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.pderiv i P

private lemma Dz_zero {n : ℕ} : Dz (0 : WPoly n) = 0 := by
  simp [Dz]

private lemma Dz_smul_complex {n : ℕ} (c : ℂ) (P : WPoly n) :
    Dz (c • P) = c • Dz P := by
  simp only [Dz, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_smul_complex, mul_smul_comm]

private lemma Dz_iterate_zero {n : ℕ} (a : ℕ) : Dz^[a] (0 : WPoly n) = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply, Dz_zero, ih]

private lemma Dz_iterate_smul_complex {n : ℕ} (a : ℕ) (c : ℂ) (P : WPoly n) :
    Dz^[a] (c • P) = c • Dz^[a] P := by
  induction a generalizing P with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply, Dz_smul_complex, ih, Function.iterate_succ_apply]

private lemma diffToPoly_Lz_mul {n : ℕ} (F : LiftPoly n) :
    diffToPoly ((∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i)) * F) =
      Dz (diffToPoly F) := by
  rw [Finset.sum_mul, diffToPoly_sum]
  unfold Dz
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, diffToPoly_C_mul, diffToPoly_X_inr_mul]

private lemma diffToPoly_Lz_pow_mul {n : ℕ} (a : ℕ) (F : LiftPoly n) :
    diffToPoly ((∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i)) ^ a * F) =
      Dz^[a] (diffToPoly F) := by
  induction a generalizing F with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, diffToPoly_Lz_mul, ih, Function.iterate_succ_apply']

private lemma sphereIntPoly_eq_diffToPoly_coeff_zero {n d : ℕ} (F : LiftPoly n)
    (hdeg : ∀ m ∈ F.support, (∑ i : Fin n, m (Sum.inl i)) = d) :
    sphereIntPoly F =
      (((n - 1).factorial : ℂ) / ((n - 1 + d).factorial : ℂ)) •
        (diffToPoly F).coeff 0 := by
  unfold sphereIntPoly diffToPoly
  rw [MvPolynomial.coeff_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [pderivMulti_monomial_coeff_zero]
  by_cases hEq : ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i)
  · have hmEq : mR m = mL m := by
      ext i; exact (hEq i).symm
    rw [if_pos hEq, if_pos hmEq, hdeg m hm]
    have hnsmul : (∏ i : Fin n, (mR m i).factorial) • F.coeff m =
        ((∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ))) • F.coeff m := by
      have hprod : (∏ i : Fin n, (mR m i).factorial : ℕ) =
          ∏ i : Fin n, (m (Sum.inl i)).factorial := by
        apply Finset.prod_congr rfl
        intro i _
        rw [mR_apply, hEq i]
      rw [hprod, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_prod]
    rw [hnsmul, smul_smul, mul_div_right_comm]
  · have hmNe : mR m ≠ mL m := by
      intro h
      apply hEq
      intro i
      exact (DFunLike.congr_fun h i).symm
    rw [if_neg hEq, if_neg hmNe, zero_smul, smul_zero]

private noncomputable def embedInl {n : ℕ} : WPoly n →ₐ[BasePoly n] LiftPoly n :=
  MvPolynomial.aeval (fun i => MvPolynomial.X (Sum.inl i))

private lemma embedInl_monomial {n : ℕ} (β : Fin n →₀ ℕ) (r : BasePoly n) :
    embedInl (MvPolynomial.monomial β r) =
      MvPolynomial.monomial (β.mapDomain Sum.inl) r := by
  unfold embedInl
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
  have h1 : Finsupp.prod (β.mapDomain Sum.inl) (fun x k => (MvPolynomial.X x : LiftPoly n) ^ k) =
      Finsupp.prod β (fun i k => (MvPolynomial.X (Sum.inl i) : LiftPoly n) ^ k) := by
    rw [Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
  rw [h1]

private noncomputable def Lzbar {n : ℕ} : WPoly n :=
  ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X i

private lemma embedInl_Lzbar {n : ℕ} :
    embedInl (Lzbar : WPoly n) =
      ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i) := by
  unfold Lzbar embedInl
  simp [map_sum, map_mul]

private noncomputable def applyY {n : ℕ} (Y : BasePoly n) (P : WPoly n) : WPoly n :=
  diffToPoly (embedInl P * MvPolynomial.map MvPolynomial.C Y)

private lemma applyY_zero {n : ℕ} (P : WPoly n) : applyY 0 P = 0 := by
  simp [applyY, diffToPoly_zero]

private lemma applyY_add {n : ℕ} (Y₁ Y₂ : BasePoly n) (P : WPoly n) :
    applyY (Y₁ + Y₂) P = applyY Y₁ P + applyY Y₂ P := by
  simp only [applyY, map_add, mul_add, diffToPoly_add]

private lemma applyY_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → BasePoly n)
    (P : WPoly n) :
    applyY (∑ x ∈ s, f x) P = ∑ x ∈ s, applyY (f x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyY_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, applyY_add, ih, Finset.sum_insert ha]

private lemma applyY_smul {n : ℕ} (c : ℂ) (Y : BasePoly n) (P : WPoly n) :
    applyY (c • Y) P = c • applyY Y P := by
  unfold applyY
  have hmap : MvPolynomial.map (MvPolynomial.C : ℂ →+* BasePoly n) (c • Y) =
      MvPolynomial.C (MvPolynomial.C c) * MvPolynomial.map MvPolynomial.C Y := by
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  rw [hmap, ← mul_assoc, mul_comm (embedInl P), mul_assoc, diffToPoly_C_mul,
    ← MvPolynomial.smul_eq_C_mul, ← smul_complex_eq_C_smul]

private lemma applyY_zbarVar_mul {n : ℕ} (i : Fin n) (Y : BasePoly n) (P : WPoly n) :
    applyY (zbarVar i * Y) P = MvPolynomial.pderiv i (applyY Y P) := by
  unfold applyY zbarVar
  rw [map_mul, MvPolynomial.map_X, ← mul_assoc, mul_comm (embedInl P), mul_assoc,
    diffToPoly_X_inr_mul]

private noncomputable def evalWZbar {n : ℕ} : BasePoly n →ₐ[ℂ] WPoly n :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (zbarVar i)))

private lemma evalWZbar_zVar {n : ℕ} (i : Fin n) :
    evalWZbar (zVar i) = MvPolynomial.X i := by
  simp [evalWZbar, zVar]

private lemma evalWZbar_zbarVar {n : ℕ} (i : Fin n) :
    evalWZbar (zbarVar i) = MvPolynomial.C (zbarVar i) := by
  simp [evalWZbar, zbarVar]

private lemma pderiv_evalWZbar {n : ℕ} (i : Fin n) (Y : BasePoly n) :
    MvPolynomial.pderiv i (evalWZbar Y) = evalWZbar (MvPolynomial.pderiv (Sum.inl i) Y) := by
  induction Y using MvPolynomial.induction_on with
  | C a =>
    simp [evalWZbar]
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p x ih =>
    cases x with
    | inl j =>
      have hX : evalWZbar (MvPolynomial.X (Sum.inl j) : BasePoly n) = MvPolynomial.X j :=
        evalWZbar_zVar j
      rw [map_mul, hX, Derivation.leibniz, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, hX, ih, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    | inr j =>
      have hX : evalWZbar (MvPolynomial.X (Sum.inr j) : BasePoly n) = MvPolynomial.C (zbarVar j) :=
        evalWZbar_zbarVar j
      rw [map_mul, hX, Derivation.leibniz, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul, hX, ih, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
      simp

private lemma pderiv_Lzbar {n : ℕ} (i : Fin n) :
    MvPolynomial.pderiv i (Lzbar : WPoly n) = MvPolynomial.C (zbarVar i) := by
  unfold Lzbar
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · simp [Derivation.leibniz, MvPolynomial.pderiv_X]
  · intro j _ hji
    simp [Derivation.leibniz, MvPolynomial.pderiv_X, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma pderiv_Lzbar_pow {n : ℕ} (i : Fin n) (m : ℕ) :
    MvPolynomial.pderiv i ((Lzbar : WPoly n) ^ (m + 1)) =
      ((m + 1 : ℕ) : ℂ) • (Lzbar ^ m * MvPolynomial.C (zbarVar i)) := by
  have h1 : MvPolynomial.pderiv i ((Lzbar : WPoly n) ^ (m + 1)) =
      ((m + 1 : ℕ) : WPoly n) * Lzbar ^ m * MvPolynomial.pderiv i Lzbar := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
  rw [h1, pderiv_Lzbar, mul_assoc, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma euler_inr {n j k : ℕ} {Y : BasePoly n} (hbi : IsBidegree j k Y) :
    (k : ℂ) • Y = ∑ i : Fin n, zbarVar i * MvPolynomial.pderiv (Sum.inr i) Y := by
  ext m
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin n,
      (zbarVar i * MvPolynomial.pderiv (Sum.inr i) Y).coeff m =
        (m (Sum.inr i) : ℂ) * Y.coeff m := by
    intro i
    unfold zbarVar
    rw [coeff_X_mul_gen]
    by_cases hpos : 1 ≤ m (Sum.inr i)
    · rw [if_pos hpos, MvPolynomial.coeff_pderiv]
      have hle : Finsupp.single (Sum.inr i) 1 ≤ m := by
        intro x
        simp only [Finsupp.single_apply]
        split_ifs with hx
        · subst hx; exact hpos
        · exact Nat.zero_le _
      rw [tsub_add_cancel_of_le hle]
      have hsub : ((m - Finsupp.single (Sum.inr i) 1 : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr i) : ℂ) + 1 =
          (m (Sum.inr i) : ℂ) := by
        have hnat : (m - Finsupp.single (Sum.inr i) 1 : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr i) + 1 =
            m (Sum.inr i) := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        exact_mod_cast hnat
      rw [hsub, mul_comm]
    · have hm0 : m (Sum.inr i) = 0 := by omega
      rw [if_neg hpos, hm0, Nat.cast_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, smul_eq_mul]
  by_cases hm : m ∈ Y.support
  · rw [(hbi m hm).2]
  · simp [MvPolynomial.notMem_support_iff.mp hm]

private lemma isBidegree_pderiv_inr {n j k : ℕ} {Y : BasePoly n}
    (hbi : IsBidegree j (k + 1) Y) (i : Fin n) :
    IsBidegree j k (MvPolynomial.pderiv (Sum.inr i) Y) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single (Sum.inr i) 1 ∈ Y.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0
    apply hm
    simp [h0]
  have h := hbi _ hmem
  constructor
  · have h1 : (∑ l : Fin n, (m + Finsupp.single (Sum.inr i) 1 : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l)) =
        ∑ l : Fin n, m (Sum.inl l) := by
      apply Finset.sum_congr rfl
      intro l _
      simp [Finsupp.add_apply]
    rw [← h1]
    exact h.1
  · have h2 : (∑ l : Fin n, (m + Finsupp.single (Sum.inr i) 1 : (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr l)) =
        (∑ l : Fin n, m (Sum.inr l)) + 1 := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have := h.2
    omega

private lemma complexLaplacian_pderiv_inr {n : ℕ} {Y : BasePoly n}
    (hL : complexLaplacian Y = 0) (i : Fin n) :
    complexLaplacian (MvPolynomial.pderiv (Sum.inr i) Y) = 0 := by
  unfold complexLaplacian at hL ⊢
  have hcomm : (∑ l : Fin n,
      MvPolynomial.pderiv (Sum.inl l) (MvPolynomial.pderiv (Sum.inr l)
        (MvPolynomial.pderiv (Sum.inr i) Y))) =
      MvPolynomial.pderiv (Sum.inr i)
        (∑ l : Fin n, MvPolynomial.pderiv (Sum.inl l) (MvPolynomial.pderiv (Sum.inr l) Y)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [pderiv_comm_gen (Sum.inr l) (Sum.inr i),
      pderiv_comm_gen (Sum.inl l) (Sum.inr i)]
  rw [hcomm, hL, map_zero]

private lemma applyY_bidegree_zero {n j : ℕ} {Y : BasePoly n}
    (hbi : IsBidegree j 0 Y) (P : WPoly n) :
    applyY Y P = P * evalWZbar Y := by
  have hY : Y = ∑ m ∈ Y.support, MvPolynomial.monomial m (Y.coeff m) :=
    MvPolynomial.as_sum Y
  conv_lhs => rw [hY]
  conv_rhs => rw [hY]
  rw [applyY_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hmR : mR m = 0 := by
    ext i
    have hsum : ∑ l : Fin n, m (Sum.inr l) = 0 := (hbi m hm).2
    have hle : m (Sum.inr i) ≤ ∑ l : Fin n, m (Sum.inr l) :=
      Finset.single_le_sum (f := fun l => m (Sum.inr l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [mR_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hm_eq : m = (mL m).mapDomain Sum.inl := by
    ext x
    cases x with
    | inl i =>
      rw [Finsupp.mapDomain_apply Sum.inl_injective, mL_apply]
    | inr i =>
      have h0 : m (Sum.inr i) = 0 := by
        have := DFunLike.congr_fun hmR i
        simpa [mR_apply] using this
      rw [h0]
      symm
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨l, h⟩
      cases h
  have hmon : evalWZbar (MvPolynomial.monomial m (Y.coeff m)) =
      MvPolynomial.monomial (mL m) (MvPolynomial.C (Y.coeff m)) := by
    have h1 : MvPolynomial.monomial m (Y.coeff m) =
        MvPolynomial.monomial ((mL m).mapDomain Sum.inl) (Y.coeff m) := by
      rw [← hm_eq]
    rw [h1]
    unfold evalWZbar
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
    have hC : (algebraMap ℂ (WPoly n)) (Y.coeff m) = MvPolynomial.C (MvPolynomial.C (Y.coeff m)) := by
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    rw [hC]
    congr 1
    rw [Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
    rfl
  rw [hmon]
  unfold applyY
  rw [MvPolynomial.map_monomial]
  induction P using MvPolynomial.induction_on' with
  | monomial β r =>
    rw [embedInl_monomial, MvPolynomial.monomial_mul, diffToPoly_monomial,
      mR_add, mR_mapDomain_inl, hmR, add_zero, pderivMulti_zero_idx,
      mL_add, mL_mapDomain_inl, MvPolynomial.monomial_mul]
  | add p q ihp ihq =>
    rw [map_add, add_mul, diffToPoly_add, ihp, ihq, add_mul]

private lemma applyY_Lzbar_pow {n k : ℕ} :
    ∀ (j b : ℕ) (Y : BasePoly n),
      IsBidegree j k Y →
      complexLaplacian Y = 0 →
      applyY Y (Lzbar ^ b) =
        if k ≤ b then
          (b.descFactorial k : ℂ) • (Lzbar ^ (b - k) * evalWZbar Y)
        else 0 := by
  induction k with
  | zero =>
    intro j b Y hbi _
    simp [applyY_bidegree_zero hbi]
  | succ k ih =>
    intro j b Y hbi hL
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hstep : ((k + 1 : ℕ) : ℂ) • applyY Y (Lzbar ^ b) =
        ∑ i : Fin n, MvPolynomial.pderiv i
          (applyY (MvPolynomial.pderiv (Sum.inr i) Y) (Lzbar ^ b)) := by
      rw [← applyY_smul, euler_inr hbi, applyY_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact applyY_zbarVar_mul i _ _
    have hih : ∀ i : Fin n,
        applyY (MvPolynomial.pderiv (Sum.inr i) Y) (Lzbar ^ b) =
          if k ≤ b then
            (b.descFactorial k : ℂ) •
              (Lzbar ^ (b - k) * evalWZbar (MvPolynomial.pderiv (Sum.inr i) Y))
          else 0 := by
      intro i
      exact ih j b _ (isBidegree_pderiv_inr hbi i) (complexLaplacian_pderiv_inr hL i)
    simp_rw [hih] at hstep
    by_cases hkb : k ≤ b
    · simp only [if_pos hkb] at hstep
      simp_rw [pderiv_smul_complex, ← Finset.smul_sum, Derivation.leibniz, smul_eq_mul,
        Finset.sum_add_distrib] at hstep
      have hlap_zero : ∑ i : Fin n,
          Lzbar ^ (b - k) * MvPolynomial.pderiv i
            (evalWZbar (MvPolynomial.pderiv (Sum.inr i) Y)) = 0 := by
        rw [← Finset.mul_sum]
        have hsum : ∑ i : Fin n,
            MvPolynomial.pderiv i (evalWZbar (MvPolynomial.pderiv (Sum.inr i) Y)) = 0 := by
          simp_rw [pderiv_evalWZbar, ← map_sum]
          change evalWZbar (complexLaplacian Y) = 0
          rw [hL, map_zero]
        rw [hsum, mul_zero]
      rw [hlap_zero, zero_add] at hstep
      by_cases hk1b : k + 1 ≤ b
      · rw [if_pos hk1b]
        have hsub : b - k = (b - (k + 1)) + 1 := by omega
        rw [hsub] at hstep
        simp_rw [pderiv_Lzbar_pow, mul_smul_comm, ← Finset.smul_sum] at hstep
        have heuler : ∑ i : Fin n,
            evalWZbar (MvPolynomial.pderiv (Sum.inr i) Y) *
              (Lzbar ^ (b - (k + 1)) * MvPolynomial.C (zbarVar i)) =
            ((k + 1 : ℕ) : ℂ) • (Lzbar ^ (b - (k + 1)) * evalWZbar Y) := by
          have h1 : ∑ i : Fin n,
              evalWZbar (MvPolynomial.pderiv (Sum.inr i) Y) *
                (Lzbar ^ (b - (k + 1)) * MvPolynomial.C (zbarVar i)) =
              Lzbar ^ (b - (k + 1)) *
                ∑ i : Fin n, evalWZbar (zbarVar i * MvPolynomial.pderiv (Sum.inr i) Y) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [map_mul, evalWZbar_zbarVar]
            ring
          rw [h1, ← map_sum, ← euler_inr hbi, map_smul, mul_smul_comm]
        rw [heuler] at hstep
        have hcoeff : ((k + 1 : ℕ) : ℂ) • applyY Y (Lzbar ^ b) =
            ((k + 1 : ℕ) : ℂ) •
              ((b.descFactorial (k + 1) : ℂ) • (Lzbar ^ (b - (k + 1)) * evalWZbar Y)) := by
          rw [hstep, smul_smul, smul_smul, smul_smul]
          congr 1
          rw [← hsub, Nat.descFactorial_succ]
          push_cast
          ring
        exact smul_right_injective (WPoly n) hk_ne hcoeff
      · rw [if_neg hk1b]
        have hbk : b - k = 0 := by omega
        rw [hbk, pow_zero] at hstep
        simp only [Derivation.map_one_eq_zero, mul_zero, Finset.sum_const_zero, smul_zero] at hstep
        exact smul_right_injective (WPoly n) hk_ne (by simpa using hstep)
    · have hk1b : ¬ k + 1 ≤ b := by omega
      rw [if_neg hk1b]
      simp only [if_neg hkb, map_zero, Finset.sum_const_zero] at hstep
      exact smul_right_injective (WPoly n) hk_ne (by simpa using hstep)

private def IsWHomog {n : ℕ} (d : ℕ) (F : WPoly n) : Prop :=
  ∀ m ∈ F.support, (∑ i : Fin n, m i) = d

private lemma isWHomog_zero {n d : ℕ} : IsWHomog d (0 : WPoly n) := by
  intro m hm; simp at hm

private lemma isWHomog_C {n : ℕ} (r : BasePoly n) :
    IsWHomog 0 (MvPolynomial.C r : WPoly n) := by
  intro m hm
  have hm0 : m = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    by_contra hne
    exact hm (if_neg (Ne.symm hne))
  subst hm0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero]

private lemma isWHomog_X {n : ℕ} (i : Fin n) :
    IsWHomog 1 (MvPolynomial.X i : WPoly n) := by
  intro m hm
  rw [MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
  subst hm
  rw [Finset.sum_eq_single i]
  · exact Finsupp.single_eq_same
  · intro l _ hli; exact Finsupp.single_eq_of_ne hli
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isWHomog_add {n d : ℕ} {F G : WPoly n}
    (hF : IsWHomog d F) (hG : IsWHomog d G) : IsWHomog d (F + G) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hF m h
  · exact hG m h

private lemma isWHomog_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → WPoly n) (hf : ∀ x ∈ s, IsWHomog d (f x)) :
    IsWHomog d (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isWHomog_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isWHomog_add (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma isWHomog_mul {n d₁ d₂ : ℕ} {F G : WPoly n}
    (hF : IsWHomog d₁ F) (hG : IsWHomog d₂ G) : IsWHomog (d₁ + d₂) (F * G) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul F G hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, hF m₁ hm₁, hG m₂ hm₂]

private lemma isWHomog_pow {n d : ℕ} {F : WPoly n} (hF : IsWHomog d F) (k : ℕ) :
    IsWHomog (k * d) (F ^ k) := by
  induction k with
  | zero => simpa using isWHomog_C (1 : BasePoly n)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isWHomog_mul ih hF

private lemma isWHomog_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (d : ι → ℕ) (f : ι → WPoly n) (hf : ∀ x ∈ s, IsWHomog (d x) (f x)) :
    IsWHomog (∑ x ∈ s, d x) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isWHomog_C (1 : BasePoly n)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact isWHomog_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma euler_W {n d : ℕ} {F : WPoly n} (hF : IsWHomog d F) :
    (d : ℂ) • F = ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i F := by
  apply MvPolynomial.ext
  intro m
  rw [MvPolynomial.coeff_sum]
  have hsmul : ((d : ℂ) • F).coeff m = (d : BasePoly n) * F.coeff m := by
    have h1 : (d : ℂ) • F = (d : ℕ) • F := Nat.cast_smul_eq_nsmul ℂ d F
    rw [h1, MvPolynomial.coeff_smul, nsmul_eq_mul]
  rw [hsmul]
  have hterm : ∀ i : Fin n,
      (MvPolynomial.X i * MvPolynomial.pderiv i F).coeff m =
        (m i : BasePoly n) * F.coeff m := by
    intro i
    rw [coeff_X_mul_gen]
    by_cases hpos : 1 ≤ m i
    · rw [if_pos hpos, MvPolynomial.coeff_pderiv]
      have hle : Finsupp.single i 1 ≤ m := by
        intro x
        simp only [Finsupp.single_apply]
        split_ifs with hx
        · subst hx; exact hpos
        · exact Nat.zero_le _
      rw [tsub_add_cancel_of_le hle]
      have hsub : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : BasePoly n) + 1 = (m i : BasePoly n) := by
        have hnat : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        rw [← Nat.cast_add_one, hnat]
      rw [hsub, mul_comm]
    · have hm0 : m i = 0 := by omega
      rw [if_neg hpos, hm0, Nat.cast_zero, zero_mul]
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  by_cases hm : m ∈ F.support
  · rw [hF m hm]
  · simp [MvPolynomial.notMem_support_iff.mp hm]

private lemma isWHomog_pderiv {n d : ℕ} {F : WPoly n}
    (hF : IsWHomog (d + 1) F) (i : Fin n) :
    IsWHomog d (MvPolynomial.pderiv i F) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hmem : m + Finsupp.single i 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; apply hm; simp [h0]
  have hdeg := hF _ hmem
  simp only [Finsupp.add_apply, Finset.sum_add_distrib] at hdeg
  have hs : (∑ l : Fin n, Finsupp.single i 1 l) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [Ne.symm hli]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  omega

private lemma isWHomog_Dz {n d : ℕ} {F : WPoly n}
    (hF : IsWHomog (d + 1) F) :
    IsWHomog d (Dz F) := by
  unfold Dz
  apply isWHomog_sum
  intro i _
  have h2 := isWHomog_mul (isWHomog_C (zVar i)) (isWHomog_pderiv hF i)
  rwa [zero_add] at h2

private lemma Dz_iterate_coeff_zero {n a : ℕ} :
    ∀ F : WPoly n, IsWHomog a F →
      (Dz^[a] F).coeff 0 = (a.factorial : ℂ) • MvPolynomial.aeval zVar F := by
  induction a with
  | zero =>
    intro F hF
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_smul]
    have hC : F = MvPolynomial.C (F.coeff 0) := by
      apply MvPolynomial.ext
      intro m
      by_cases hm : m = 0
      · subst hm; simp
      · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
        by_contra hne
        have hmem : m ∈ F.support := MvPolynomial.mem_support_iff.mpr hne
        have hdeg := hF m hmem
        apply hm
        ext i
        have hle : m i ≤ ∑ l : Fin n, m l :=
          Finset.single_le_sum (f := fun l => m l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
    conv_rhs => rw [hC]
    simp
  | succ a ih =>
    intro F hF
    rw [Function.iterate_succ_apply, ih (Dz F) (isWHomog_Dz hF)]
    have haeval : MvPolynomial.aeval zVar (Dz F) =
        ((a + 1 : ℕ) : ℂ) • MvPolynomial.aeval zVar F := by
      have h1 : MvPolynomial.aeval zVar (Dz F) =
          MvPolynomial.aeval zVar (∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i F) := by
        unfold Dz
        simp [map_sum, map_mul]
      rw [h1, ← euler_W hF]
      have h2 : ((a + 1 : ℕ) : ℂ) • F = (a + 1) • F :=
        Nat.cast_smul_eq_nsmul ℂ (a + 1) F
      rw [h2, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [haeval, smul_smul, Nat.factorial_succ, mul_comm (a + 1)]
    push_cast
    rfl

private lemma isWHomog_Lzbar {n : ℕ} : IsWHomog 1 (Lzbar : WPoly n) := by
  unfold Lzbar
  apply isWHomog_sum
  intro i _
  simpa using isWHomog_mul (isWHomog_C (zbarVar i)) (isWHomog_X i)

private lemma isWHomog_evalWZbar {n j k : ℕ} {Y : BasePoly n}
    (hbi : IsBidegree j k Y) :
    IsWHomog j (evalWZbar Y) := by
  have hY : Y = ∑ m ∈ Y.support, MvPolynomial.monomial m (Y.coeff m) :=
    MvPolynomial.as_sum Y
  rw [hY, map_sum]
  apply isWHomog_sum
  intro m hm
  unfold evalWZbar
  rw [MvPolynomial.aeval_monomial]
  have hC : IsWHomog 0 (algebraMap ℂ (WPoly n) (Y.coeff m)) := by
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
    exact isWHomog_C _
  have hprod : IsWHomog j (Finsupp.prod m (fun x e =>
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (zbarVar i)) x : WPoly n) ^ e)) := by
    have hsplit : Finsupp.prod m (fun x e =>
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (zbarVar i)) x : WPoly n) ^ e) =
        (∏ i : Fin n, (MvPolynomial.X i : WPoly n) ^ m (Sum.inl i)) *
        (∏ i : Fin n, (MvPolynomial.C (zbarVar i) : WPoly n) ^ m (Sum.inr i)) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
      rfl
    rw [hsplit]
    have hL : IsWHomog j (∏ i : Fin n, (MvPolynomial.X i : WPoly n) ^ m (Sum.inl i)) := by
      rw [← (hbi m hm).1]
      apply isWHomog_prod Finset.univ (fun i => m (Sum.inl i))
      intro i _
      simpa using isWHomog_pow (isWHomog_X i) (m (Sum.inl i))
    have hR : IsWHomog 0 (∏ i : Fin n, (MvPolynomial.C (zbarVar i) : WPoly n) ^ m (Sum.inr i)) := by
      have h0 : (0 : ℕ) = ∑ _i : Fin n, 0 := by simp
      rw [h0]
      apply isWHomog_prod Finset.univ (fun _ => 0)
      intro i _
      simpa using isWHomog_pow (isWHomog_C (zbarVar i)) (m (Sum.inr i))
    simpa using isWHomog_mul hL hR
  simpa using isWHomog_mul hC hprod

private lemma aeval_zVar_Lzbar {n : ℕ} :
    MvPolynomial.aeval zVar (Lzbar : WPoly n) = normSqPoly n := by
  unfold Lzbar normSqPoly
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private lemma aeval_zVar_evalWZbar {n : ℕ} (Y : BasePoly n) :
    MvPolynomial.aeval zVar (evalWZbar Y) = Y := by
  induction Y using MvPolynomial.induction_on with
  | C a =>
    unfold evalWZbar
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq]
  | mul_X p x ih =>
    rw [map_mul, map_mul, ih]
    cases x with
    | inl i =>
      rw [show evalWZbar (MvPolynomial.X (Sum.inl i) : BasePoly n) = MvPolynomial.X i from
        evalWZbar_zVar i, MvPolynomial.aeval_X]
      rfl
    | inr i =>
      rw [show evalWZbar (MvPolynomial.X (Sum.inr i) : BasePoly n) = MvPolynomial.C (zbarVar i) from
        evalWZbar_zbarVar i, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rfl

private def IsLiftBidegree {n : ℕ} (dL dR : ℕ) (F : LiftPoly n) : Prop :=
  ∀ m ∈ F.support,
    (∑ i : Fin n, m (Sum.inl i)) = dL ∧ (∑ i : Fin n, m (Sum.inr i)) = dR

private lemma isLiftBidegree_zero {n dL dR : ℕ} :
    IsLiftBidegree dL dR (0 : LiftPoly n) := by
  intro m hm; simp at hm

private lemma isLiftBidegree_one {n : ℕ} :
    IsLiftBidegree 0 0 (1 : LiftPoly n) := by
  intro m hm
  have hm0 : m = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    by_contra hne
    exact hm (if_neg (Ne.symm hne))
  subst hm0
  simp

private lemma isLiftBidegree_add {n dL dR : ℕ} {F G : LiftPoly n}
    (hF : IsLiftBidegree dL dR F) (hG : IsLiftBidegree dL dR G) :
    IsLiftBidegree dL dR (F + G) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hF m h
  · exact hG m h

private lemma isLiftBidegree_sum {n dL dR : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → LiftPoly n) (hf : ∀ x ∈ s, IsLiftBidegree dL dR (f x)) :
    IsLiftBidegree dL dR (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isLiftBidegree_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isLiftBidegree_add (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma isLiftBidegree_mul {n dL₁ dR₁ dL₂ dR₂ : ℕ} {F G : LiftPoly n}
    (hF : IsLiftBidegree dL₁ dR₁ F) (hG : IsLiftBidegree dL₂ dR₂ G) :
    IsLiftBidegree (dL₁ + dL₂) (dR₁ + dR₂) (F * G) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul F G hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have h1 := hF m₁ hm₁
  have h2 := hG m₂ hm₂
  simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1.1, h1.2, h2.1, h2.2, and_self]

private lemma isLiftBidegree_pow {n dL dR : ℕ} {F : LiftPoly n}
    (hF : IsLiftBidegree dL dR F) (k : ℕ) :
    IsLiftBidegree (k * dL) (k * dR) (F ^ k) := by
  induction k with
  | zero => simpa using isLiftBidegree_one
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact isLiftBidegree_mul ih hF

private lemma isLiftBidegree_C_mul_X_inr {n : ℕ} (r : BasePoly n) (i : Fin n) :
    IsLiftBidegree 0 1 (MvPolynomial.C r * MvPolynomial.X (Sum.inr i)) := by
  intro m hm
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
  by_cases hr : r = 0
  · subst hr; simp at hm
  · rw [MvPolynomial.support_monomial, if_neg hr, Finset.mem_singleton] at hm
    subst hm
    constructor
    · simp
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isLiftBidegree_C_mul_X_inl {n : ℕ} (r : BasePoly n) (i : Fin n) :
    IsLiftBidegree 1 0 (MvPolynomial.C r * MvPolynomial.X (Sum.inl i)) := by
  intro m hm
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one] at hm
  by_cases hr : r = 0
  · subst hr; simp at hm
  · rw [MvPolynomial.support_monomial, if_neg hr, Finset.mem_singleton] at hm
    subst hm
    constructor
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli; simp [Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp

private lemma isLiftBidegree_map_C {n j k : ℕ} {Y : BasePoly n}
    (hbi : IsBidegree j k Y) :
    IsLiftBidegree j k (MvPolynomial.map MvPolynomial.C Y) := by
  intro m hm
  have hm' : m ∈ Y.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_map] at hm
    intro h0; apply hm; simp [h0]
  exact hbi m hm'

private lemma funkHeckeMonom_harmonic {n j k a b : ℕ} {Y : BasePoly n}
    (hH : IsComplexHarmonic j k Y) :
    funkHeckeMonom a b Y =
      if a + k = b + j ∧ j ≤ a then
        funkHeckeMonomEig n j k a b • (normSqPoly n ^ (a - j) * Y)
      else 0 := by
  rcases hH with ⟨hbi, hL⟩
  unfold funkHeckeMonom
  set Lz : LiftPoly n :=
    ∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i)
  set Lb : LiftPoly n :=
    ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i)
  have hLz_bi : IsLiftBidegree 0 1 Lz :=
    isLiftBidegree_sum Finset.univ _ (fun i _ => isLiftBidegree_C_mul_X_inr _ i)
  have hLb_bi : IsLiftBidegree 1 0 Lb :=
    isLiftBidegree_sum Finset.univ _ (fun i _ => isLiftBidegree_C_mul_X_inl _ i)
  have hF_bi : IsLiftBidegree (b + j) (a + k) (Lz ^ a * Lb ^ b * MvPolynomial.map MvPolynomial.C Y) := by
    have h1 := isLiftBidegree_mul (isLiftBidegree_pow hLz_bi a) (isLiftBidegree_pow hLb_bi b)
    have h2 := isLiftBidegree_mul h1 (isLiftBidegree_map_C hbi)
    simpa [mul_zero, mul_one, zero_add, add_zero] using h2
  by_cases hbal : a + k = b + j
  · have hdegL : ∀ m ∈ (Lz ^ a * Lb ^ b * MvPolynomial.map MvPolynomial.C Y).support,
        (∑ i : Fin n, m (Sum.inl i)) = a + k := by
      intro m hm
      rw [(hF_bi m hm).1, hbal]
    rw [sphereIntPoly_eq_diffToPoly_coeff_zero _ hdegL, mul_assoc, diffToPoly_Lz_pow_mul]
    have hLb_eq : Lb ^ b = embedInl (Lzbar ^ b) := by
      rw [map_pow, embedInl_Lzbar]
    rw [hLb_eq]
    change (((n - 1).factorial : ℂ) / ((n - 1 + (a + k)).factorial : ℂ)) •
        (Dz^[a] (applyY Y (Lzbar ^ b))).coeff 0 = _
    rw [applyY_Lzbar_pow j b Y hbi hL]
    by_cases hja : j ≤ a
    · have hkb : k ≤ b := by omega
      have hsub : b - k = a - j := by omega
      rw [if_pos hkb, if_pos ⟨hbal, hja⟩, hsub, Dz_iterate_smul_complex,
        MvPolynomial.coeff_smul]
      have hhom : IsWHomog a (Lzbar ^ (a - j) * evalWZbar Y) := by
        have h1 : IsWHomog (a - j) (Lzbar ^ (a - j) : WPoly n) := by
          simpa using isWHomog_pow isWHomog_Lzbar (a - j)
        have h2 := isWHomog_mul h1 (isWHomog_evalWZbar hbi)
        have hsum : a - j + j = a := Nat.sub_add_cancel hja
        rwa [hsum] at h2
      rw [Dz_iterate_coeff_zero _ hhom, map_mul, map_pow, aeval_zVar_Lzbar,
        aeval_zVar_evalWZbar, smul_smul, smul_smul]
      congr 1
      unfold funkHeckeMonomEig
      rw [if_pos ⟨hbal, hja⟩]
      have hfac1 : ((a - j).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac2 : ((n - 1 + a + k).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdesc : (b.descFactorial k : ℂ) * ((a - j).factorial : ℂ) = (b.factorial : ℂ) := by
        rw [← hsub, ← Nat.cast_mul, descFactorial_mul_factorial_sub hkb]
      have hadd : n - 1 + (a + k) = n - 1 + a + k := (add_assoc _ _ _).symm
      rw [hadd]
      field_simp [hfac1, hfac2]
      push_cast
      rw [← hdesc]
      ring
    · have hkb : ¬ k ≤ b := by omega
      rw [if_neg hkb, if_neg (by tauto), Dz_iterate_zero, MvPolynomial.coeff_zero, smul_zero]
  · rw [if_neg (by tauto)]
    unfold sphereIntPoly
    apply Finset.sum_eq_zero
    intro m hm
    have hnot : ¬ ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) := by
      intro hEq
      apply hbal
      have hsum : (∑ i : Fin n, m (Sum.inl i)) = ∑ i : Fin n, m (Sum.inr i) :=
        Finset.sum_congr rfl (fun i _ => hEq i)
      rw [(hF_bi m hm).1, (hF_bi m hm).2] at hsum
      exact hsum.symm
    rw [if_neg hnot, zero_smul]

private lemma evalAt_normSqPoly {n : ℕ} {z : Fin n → ℂ}
    (hz : (∑ i : Fin n, z i * starRingEnd ℂ (z i)) = 1) :
    evalAt z (normSqPoly n) = 1 := by
  unfold evalAt normSqPoly zVar zbarVar
  simp only [map_sum, map_mul, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  exact hz

private lemma evalAt_smul {n : ℕ} (z : Fin n → ℂ) (c : ℂ) (P : BasePoly n) :
    evalAt z (c • P) = c * evalAt z P := by
  unfold evalAt
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

theorem part3_complex_funk_hecke_theorem :
    ∀ (n : ℕ), 1 ≤ n →
      (∀ j k a b (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic j k Y →
        funkHeckeMonom a b Y =
          if a + k = b + j ∧ j ≤ a then
            funkHeckeMonomEig n j k a b • (normSqPoly n ^ (a - j) * Y)
          else 0) ∧
      (∀ j k (K : MvPolynomial (Fin 2) ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ)
          (z : Fin n → ℂ),
        IsComplexHarmonic j k Y →
        (∑ i : Fin n, z i * starRingEnd ℂ (z i)) = 1 →
        evalAt z (funkHeckeOp K Y) = funkHeckeEig n j k K * evalAt z Y) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n' =>
    refine ⟨fun j k a b Y hH => funkHeckeMonom_harmonic hH, ?_⟩
    intro j k K Y z hH hz
    unfold funkHeckeOp funkHeckeEig
    rw [evalAt, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    change evalAt z (K.coeff m • funkHeckeMonom (m 0) (m 1) Y) =
      K.coeff m * funkHeckeMonomEig (n' + 1) j k (m 0) (m 1) * evalAt z Y
    rw [evalAt_smul, funkHeckeMonom_harmonic hH]
    by_cases hcond : m 0 + k = m 1 + j ∧ j ≤ m 0
    · rw [if_pos hcond, evalAt_smul, evalAt, map_mul, map_pow]
      change K.coeff m * (funkHeckeMonomEig (n' + 1) j k (m 0) (m 1) *
        (evalAt z (normSqPoly (n' + 1)) ^ (m 0 - j) * evalAt z Y)) = _
      rw [evalAt_normSqPoly hz, one_pow, one_mul, mul_assoc]
    · rw [if_neg hcond]
      unfold funkHeckeMonomEig
      rw [if_neg hcond, evalAt, map_zero, mul_zero, zero_mul]

end OMA.S_mo_232987.Part3

end Part3Section

section Part4Section

namespace OMA.S_mo_232987.Part4

open OMA.S_mo_232987

private lemma sum_swap_injective {n : ℕ} :
    Function.Injective (Sum.swap : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
  intro a b h
  cases a <;> cases b <;> simp_all

private lemma mem_support_C {σ R : Type*} [CommSemiring R] {r : R} {m : σ →₀ ℕ}
    (hm : m ∈ (MvPolynomial.C r).support) : m = 0 := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  by_contra h
  exact hm (if_neg (Ne.symm h))

private lemma mem_support_X {σ R : Type*} [CommSemiring R] {a : σ} {m : σ →₀ ℕ}
    (hm : m ∈ (MvPolynomial.X (R := R) a).support) : m = Finsupp.single a 1 := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  by_contra h
  exact hm (if_neg (Ne.symm h))

private lemma prod_monomial {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → σ →₀ ℕ) (c : ι → R) :
    (∏ i ∈ s, MvPolynomial.monomial (f i) (c i)) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      MvPolynomial.monomial_mul]

private lemma rename_map_comm {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : σ → τ) (g : R →+* S) (P : MvPolynomial σ R) :
    MvPolynomial.rename f (MvPolynomial.map g P) = MvPolynomial.map g (MvPolynomial.rename f P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private lemma coeff_C_zero {σ R : Type*} [CommSemiring R] (r : R) :
    (MvPolynomial.C (σ := σ) r).coeff 0 = r := by
  simp

private lemma mem_support_one {σ R : Type*} [CommSemiring R] {m : σ →₀ ℕ}
    (hm : m ∈ (1 : MvPolynomial σ R).support) : m = 0 :=
  mem_support_C (r := (1 : R)) (by rwa [map_one])

private lemma mapDomain_finset_sum {α β M ι : Type*} [AddCommMonoid M]
    (f : α → β) (s : Finset ι) (g : ι → α →₀ M) :
    (∑ i ∈ s, g i).mapDomain f = ∑ i ∈ s, (g i).mapDomain f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.mapDomain_add, ih]

private lemma C_smul_eq_smul_C {n : ℕ} (c : ℂ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    (MvPolynomial.C (c • p) :
      MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) =
    c • MvPolynomial.C p := by
  ext m
  simp only [MvPolynomial.coeff_C, MvPolynomial.coeff_smul]
  split_ifs <;> simp

private lemma coeff_mul_C {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) (r : R)
    (m : σ →₀ ℕ) : (p * MvPolynomial.C r).coeff m = p.coeff m * r := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma pderiv_C_mul {σ R : Type*} [CommRing R] (a : σ) (r : R) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv a (MvPolynomial.C r * P) = MvPolynomial.C r * MvPolynomial.pderiv a P := by
  rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]

private lemma pderiv_smul_alg {σ R : Type*} [CommRing R] [Algebra ℂ R] (a : σ) (c : ℂ)
    (P : MvPolynomial σ R) :
    MvPolynomial.pderiv a (c • P) = c • MvPolynomial.pderiv a P := by
  have h1 : c • P = MvPolynomial.C (algebraMap ℂ R c) * P := by
    rw [Algebra.smul_def, MvPolynomial.C_eq_algebraMap]
    rfl
  have h2 : c • MvPolynomial.pderiv a P = MvPolynomial.C (algebraMap ℂ R c) * MvPolynomial.pderiv a P := by
    rw [Algebra.smul_def, MvPolynomial.C_eq_algebraMap]
    rfl
  rw [h1, h2, pderiv_C_mul]

private noncomputable def unitaryActHom {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i : Fin n => ∑ l : Fin n, (starRingEnd ℂ (U l i)) • zVar l)
      (fun i : Fin n => ∑ l : Fin n, (U l i) • zbarVar l))

private lemma unitaryAct_eq_hom {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    unitaryAct U P = unitaryActHom U P := rfl

/-! ### 1. Linearity, `|z|^2`-Invariance, and Hermitian Symmetry of `sphereInt` -/

private noncomputable def sphWeight (n : ℕ) (m : Fin n ⊕ Fin n →₀ ℕ) : ℂ :=
  if ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) then
    (((n - 1).factorial : ℂ) * ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ)) /
      (((n - 1 + ∑ i : Fin n, m (Sum.inl i)).factorial : ℂ))
  else 0

private lemma sphereInt_eq_sum {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt P = ∑ m ∈ P.support, P.coeff m * sphWeight n m := rfl

private lemma sphereIntPoly_eq_sum {n : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    sphereIntPoly F = ∑ m ∈ F.support, sphWeight n m • F.coeff m := rfl

private lemma sphereInt_eq_sum_of_subset {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (s : Finset (Fin n ⊕ Fin n →₀ ℕ)) (hs : P.support ⊆ s) :
    sphereInt P = ∑ m ∈ s, P.coeff m * sphWeight n m := by
  rw [sphereInt_eq_sum]
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

private lemma sphereIntPoly_eq_sum_of_subset {n : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ))
    (s : Finset (Fin n ⊕ Fin n →₀ ℕ)) (hs : F.support ⊆ s) :
    sphereIntPoly F = ∑ m ∈ s, sphWeight n m • F.coeff m := by
  rw [sphereIntPoly_eq_sum]
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, smul_zero]

private lemma sphereInt_zero {n : ℕ} : sphereInt (n := n) 0 = 0 := by
  simp [sphereInt_eq_sum]

private lemma sphereInt_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (P + Q) = sphereInt P + sphereInt Q := by
  classical
  let s := P.support ∪ Q.support
  rw [sphereInt_eq_sum_of_subset (P + Q) s MvPolynomial.support_add,
    sphereInt_eq_sum_of_subset P s Finset.subset_union_left,
    sphereInt_eq_sum_of_subset Q s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_mul]

private lemma sphereInt_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (c • P) = c * sphereInt P := by
  rw [sphereInt_eq_sum_of_subset (c • P) P.support MvPolynomial.support_smul,
    sphereInt_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma sphereInt_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (∑ i ∈ s, f i) = ∑ i ∈ s, sphereInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereInt_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sphereInt_add, ih]

private lemma sphereInt_monomial {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) (c : ℂ) :
    sphereInt (MvPolynomial.monomial m c) = c * sphWeight n m := by
  by_cases hc : c = 0
  · subst hc; simp [sphereInt_zero]
  · rw [sphereInt_eq_sum, MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma sphereIntPoly_zero {n : ℕ} : sphereIntPoly (n := n) 0 = 0 := by
  simp [sphereIntPoly_eq_sum]

private lemma sphereIntPoly_add {n : ℕ}
    (F G : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    sphereIntPoly (F + G) = sphereIntPoly F + sphereIntPoly G := by
  classical
  let s := F.support ∪ G.support
  rw [sphereIntPoly_eq_sum_of_subset (F + G) s MvPolynomial.support_add,
    sphereIntPoly_eq_sum_of_subset F s Finset.subset_union_left,
    sphereIntPoly_eq_sum_of_subset G s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, smul_add]

private lemma sphereIntPoly_smul {n : ℕ} (c : ℂ)
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    sphereIntPoly (c • F) = c • sphereIntPoly F := by
  rw [sphereIntPoly_eq_sum_of_subset (c • F) F.support MvPolynomial.support_smul,
    sphereIntPoly_eq_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_comm]

private lemma sphereIntPoly_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    sphereIntPoly (∑ i ∈ s, f i) = ∑ i ∈ s, sphereIntPoly (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereIntPoly_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sphereIntPoly_add, ih]

private lemma sphereIntPoly_monomial {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ)
    (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereIntPoly (MvPolynomial.monomial m p) = sphWeight n m • p := by
  by_cases hp : p = 0
  · subst hp; simp [sphereIntPoly_zero]
  · rw [sphereIntPoly_eq_sum, MvPolynomial.support_monomial, if_neg hp, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma sphereInt_normSqPoly_mul {n : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (normSqPoly n * P) = sphereInt P := by
  rw [P.as_sum, Finset.mul_sum, sphereInt_sum, sphereInt_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [normSqPoly, Finset.sum_mul, sphereInt_sum, sphereInt_monomial]
  have hterm : ∀ i : Fin n,
      sphereInt (zVar i * zbarVar i * MvPolynomial.monomial m (P.coeff m)) =
      P.coeff m * sphWeight n (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) := by
    intro i
    have hmul : zVar i * zbarVar i * MvPolynomial.monomial m (P.coeff m) =
        MvPolynomial.monomial (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)
          (P.coeff m) := by
      simp only [zVar, zbarVar, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
      congr 1
      ac_rfl
    rw [hmul, sphereInt_monomial]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  by_cases hdiag : ∀ j : Fin n, m (Sum.inl j) = m (Sum.inr j)
  · have hdiag_i : ∀ i : Fin n,
        ∀ j : Fin n,
          ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j) =
          ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr j) := by
      intro i j
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        add_zero, Sum.inl.injEq, Sum.inr.injEq, hdiag j]
    have hsph_m : sphWeight n m =
        (((n - 1).factorial : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ)) /
          (((n - 1 + ∑ j : Fin n, m (Sum.inl j)).factorial : ℂ)) := by
      unfold sphWeight; exact if_pos hdiag
    have hsph_i : ∀ i : Fin n,
        sphWeight n (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) =
        (((n - 1).factorial : ℂ) *
          ∏ j : Fin n,
            ((((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial : ℂ)) /
          (((n - 1 + ∑ j : Fin n,
            ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial : ℂ)) := by
      intro i; unfold sphWeight; exact if_pos (hdiag_i i)
    rw [hsph_m, Finset.sum_congr rfl (fun i _ => hsph_i i)]
    set d : ℕ := ∑ j : Fin n, m (Sum.inl j)
    have hden_ne : ((n - 1 + d).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnd_ne : ((n + d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum_i : ∀ i : Fin n,
        (∑ j : Fin n, ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)) =
        d + 1 := by
      intro i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        add_zero, Sum.inl.injEq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, d]
    have hprod_i : ∀ i : Fin n,
        (∏ j : Fin n,
          ((((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial : ℂ)) =
        ((m (Sum.inl i) + 1 : ℕ) : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ) := by
      intro i
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => ((m (Sum.inl j)).factorial : ℂ)) (Finset.mem_univ i)]
      have hi_val :
          ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl i) =
          m (Sum.inl i) + 1 := by
        simp
      rw [hi_val, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [hne]
    have hfac : (n - 1 + (d + 1)).factorial = (n + d) * (n - 1 + d).factorial := by
      rw [show n - 1 + (d + 1) = (n - 1 + d) + 1 by omega, Nat.factorial_succ]
      congr 1; omega
    have hterm_eq : ∀ i : Fin n,
        (((n - 1).factorial : ℂ) *
          ∏ j : Fin n,
            ((((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial : ℂ)) /
          (((n - 1 + ∑ j : Fin n,
            ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial : ℂ)) =
        ((m (Sum.inl i) + 1 : ℕ) : ℂ) *
          ((((n - 1).factorial : ℂ) * ∏ j : Fin n, ((m (Sum.inl j)).factorial : ℂ)) /
            (((n + d : ℕ) : ℂ) * ((n - 1 + d).factorial : ℂ))) := by
      intro i
      rw [hsum_i i, hprod_i i, hfac, Nat.cast_mul]
      rw [← mul_assoc, mul_comm (((n - 1).factorial : ℂ)) (((m (Sum.inl i) + 1 : ℕ) : ℂ)),
        mul_assoc, mul_div_assoc]
    rw [Finset.sum_congr rfl (fun i _ => hterm_eq i), ← Finset.sum_mul]
    have hsum_cast : (∑ i : Fin n, ((m (Sum.inl i) + 1 : ℕ) : ℂ)) = ((n + d : ℕ) : ℂ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, add_comm]
    rw [hsum_cast, mul_div_assoc', mul_div_mul_left _ _ hnd_ne]
  · have hdiag_i : ∀ i : Fin n,
        ¬ ∀ j : Fin n,
          ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j) =
          ((m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr j) := by
      intro i h
      apply hdiag
      intro j
      have hj := h j
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        add_zero, Sum.inl.injEq, Sum.inr.injEq] at hj
      by_cases hij : i = j
      · subst hij; simp at hj; omega
      · simp [hij] at hj; exact hj
    simp only [sphWeight, hdiag, hdiag_i, ↓reduceIte, Finset.sum_const_zero]

private lemma sphereInt_normSqPoly_pow_mul {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (normSqPoly n ^ r * P) = sphereInt P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, sphereInt_normSqPoly_mul hn, ih]

private lemma sphereInt_eq_zero_of_ne_deg {n : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (h : ∀ m ∈ P.support, (∑ i : Fin n, m (Sum.inl i)) ≠ (∑ i : Fin n, m (Sum.inr i))) :
    sphereInt P = 0 := by
  rw [sphereInt_eq_sum]
  apply Finset.sum_eq_zero
  intro m hm
  have hne : ¬ ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) := by
    intro heq
    exact h m hm (Finset.sum_congr rfl (fun i _ => heq i))
  simp [sphWeight, hne]

private lemma polyConj_mul {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (P * Q) = polyConj P * polyConj Q := by
  simp [polyConj, map_mul]

private lemma polyConj_polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    polyConj (polyConj P) = P := by
  unfold polyConj
  rw [rename_map_comm, MvPolynomial.rename_rename]
  have hswap : Sum.swap ∘ Sum.swap = (id : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
    funext x; cases x <;> rfl
  have hconj : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by
    ext z; simp
  rw [hswap, MvPolynomial.rename_id, AlgHom.id_apply, MvPolynomial.map_map, hconj, MvPolynomial.map_id]

private lemma sphWeight_swap {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) :
    sphWeight n (m.mapDomain Sum.swap) = sphWeight n m := by
  have h1 : ∀ i : Fin n, (m.mapDomain Sum.swap) (Sum.inl i) = m (Sum.inr i) := by
    intro i
    have := Finsupp.mapDomain_apply sum_swap_injective m (Sum.inr i)
    simpa [Sum.swap] using this
  have h2 : ∀ i : Fin n, (m.mapDomain Sum.swap) (Sum.inr i) = m (Sum.inl i) := by
    intro i
    have := Finsupp.mapDomain_apply sum_swap_injective m (Sum.inl i)
    simpa [Sum.swap] using this
  unfold sphWeight
  simp_rw [h1, h2]
  by_cases h : ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i)
  · have h' : ∀ i : Fin n, m (Sum.inr i) = m (Sum.inl i) := fun i => (h i).symm
    rw [if_pos h', if_pos h]
    congr 2
    · apply Finset.prod_congr rfl; intro i _; rw [h i]
    · congr 2; apply Finset.sum_congr rfl; intro i _; rw [h i]
  · have h' : ¬ ∀ i : Fin n, m (Sum.inr i) = m (Sum.inl i) := fun hc => h (fun i => (hc i).symm)
    rw [if_neg h', if_neg h]

private lemma star_sphWeight {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) :
    starRingEnd ℂ (sphWeight n m) = sphWeight n m := by
  unfold sphWeight
  split_ifs
  · simp [map_div₀, map_mul, map_prod]
  · simp

private lemma sphereInt_polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (polyConj P) = starRingEnd ℂ (sphereInt P) := by
  rw [P.as_sum, sphereInt_sum, map_sum]
  have hpc : polyConj (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)) =
      ∑ m ∈ P.support, MvPolynomial.monomial (m.mapDomain Sum.swap) (starRingEnd ℂ (P.coeff m)) := by
    unfold polyConj
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial]
  rw [hpc, sphereInt_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [sphereInt_monomial, sphereInt_monomial, map_mul, sphWeight_swap, star_sphWeight]

private lemma sphereInner_symm {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner P Q = starRingEnd ℂ (sphereInner Q P) := by
  unfold sphereInner
  rw [← sphereInt_polyConj, polyConj_mul, polyConj_polyConj, mul_comm]

private lemma sphereInner_smul_left {n : ℕ} (c : ℂ) (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner (c • P) Q = c * sphereInner P Q := by
  unfold sphereInner
  rw [smul_mul_assoc, sphereInt_smul]

private lemma sphereInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner (∑ i ∈ s, f i) Q = ∑ i ∈ s, sphereInner (f i) Q := by
  unfold sphereInner
  rw [Finset.sum_mul, sphereInt_sum]

private lemma sphereInner_normSqPoly_pow_mul_left {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInner (normSqPoly n ^ r * P) Q = sphereInner P Q := by
  unfold sphereInner
  rw [mul_assoc, sphereInt_normSqPoly_pow_mul hn]

/-! ### 2. Pure `inl`/`inr` Pairing and Differential Adjointness -/

private def IsPureInl {n : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin n ⊕ Fin n) R) : Prop :=
  ∀ m ∈ F.support, ∀ i : Fin n, m (Sum.inr i) = 0

private def IsPureInr {n : ℕ} {R : Type*} [CommRing R]
    (G : MvPolynomial (Fin n ⊕ Fin n) R) : Prop :=
  ∀ m ∈ G.support, ∀ i : Fin n, m (Sum.inl i) = 0

private def IsInlHomog {n : ℕ} {R : Type*} [CommRing R] (d : ℕ)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) : Prop :=
  IsPureInl F ∧ ∀ m ∈ F.support, (∑ i : Fin n, m (Sum.inl i)) = d

private def IsInrHomog {n : ℕ} {R : Type*} [CommRing R] (d : ℕ)
    (G : MvPolynomial (Fin n ⊕ Fin n) R) : Prop :=
  IsPureInr G ∧ ∀ m ∈ G.support, (∑ i : Fin n, m (Sum.inr i)) = d

private lemma isPureInl_zero {n : ℕ} {R : Type*} [CommRing R] :
    IsPureInl (n := n) (R := R) 0 := by
  intro m hm; simp at hm

private lemma isPureInl_add {n : ℕ} {R : Type*} [CommRing R]
    {F₁ F₂ : MvPolynomial (Fin n ⊕ Fin n) R} (h₁ : IsPureInl F₁) (h₂ : IsPureInl F₂) :
    IsPureInl (F₁ + F₂) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact h₁ m h
  · exact h₂ m h

private lemma isPureInl_mul {n : ℕ} {R : Type*} [CommRing R]
    {F₁ F₂ : MvPolynomial (Fin n ⊕ Fin n) R} (h₁ : IsPureInl F₁) (h₂ : IsPureInl F₂) :
    IsPureInl (F₁ * F₂) := by
  intro m hm i
  rcases Finset.mem_add.mp (MvPolynomial.support_mul F₁ F₂ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp [h₁ m₁ hm₁ i, h₂ m₂ hm₂ i]

private lemma isPureInl_C {n : ℕ} {R : Type*} [CommRing R] (r : R) :
    IsPureInl (n := n) (MvPolynomial.C r) := by
  intro m hm i
  have hm0 : m = 0 := mem_support_C hm
  simp [hm0]

private lemma isPureInl_X_inl {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    IsPureInl (n := n) (R := R) (MvPolynomial.X (Sum.inl j)) := by
  intro m hm i
  have hms : m = Finsupp.single (Sum.inl j) 1 :=
    mem_support_X hm
  simp [hms]

private lemma isPureInl_sum {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) R) (hf : ∀ i ∈ s, IsPureInl (f i)) :
    IsPureInl (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPureInl_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isPureInl_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isPureInr_zero {n : ℕ} {R : Type*} [CommRing R] :
    IsPureInr (n := n) (R := R) 0 := by
  intro m hm; simp at hm

private lemma isPureInr_add {n : ℕ} {R : Type*} [CommRing R]
    {G₁ G₂ : MvPolynomial (Fin n ⊕ Fin n) R} (h₁ : IsPureInr G₁) (h₂ : IsPureInr G₂) :
    IsPureInr (G₁ + G₂) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact h₁ m h
  · exact h₂ m h

private lemma isPureInr_mul {n : ℕ} {R : Type*} [CommRing R]
    {G₁ G₂ : MvPolynomial (Fin n ⊕ Fin n) R} (h₁ : IsPureInr G₁) (h₂ : IsPureInr G₂) :
    IsPureInr (G₁ * G₂) := by
  intro m hm i
  rcases Finset.mem_add.mp (MvPolynomial.support_mul G₁ G₂ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp [h₁ m₁ hm₁ i, h₂ m₂ hm₂ i]

private lemma isPureInr_C {n : ℕ} {R : Type*} [CommRing R] (r : R) :
    IsPureInr (n := n) (MvPolynomial.C r) := by
  intro m hm i
  have hm0 : m = 0 := mem_support_C hm
  simp [hm0]

private lemma isPureInr_X_inr {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    IsPureInr (n := n) (R := R) (MvPolynomial.X (Sum.inr j)) := by
  intro m hm i
  have hms : m = Finsupp.single (Sum.inr j) 1 :=
    mem_support_X hm
  simp [hms]

private lemma isPureInr_sum {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) R) (hf : ∀ i ∈ s, IsPureInr (f i)) :
    IsPureInr (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isPureInr_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isPureInr_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isInlHomog_lin_pow {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (d : ℕ) :
    IsInlHomog d ((∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)) ^ d) := by
  induction d with
  | zero =>
    refine ⟨by simpa using isPureInl_C (1 : R), ?_⟩
    intro m hm
    have hm0 : m = 0 := mem_support_one (by rwa [pow_zero] at hm)
    simp [hm0]
  | succ d ih =>
    have h1 : IsInlHomog 1 (∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)) := by
      refine ⟨isPureInl_sum _ _ (fun i _ => isPureInl_mul (isPureInl_C _) (isPureInl_X_inl i)), ?_⟩
      intro m hm
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨j, _, hmj⟩
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmj) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have h1' : m₁ = 0 := mem_support_C hm₁
      have h2' : m₂ = Finsupp.single (Sum.inl j) 1 :=
        mem_support_X hm₂
      subst h1'; subst h2'
      simp [Finsupp.single_apply]
    rw [pow_succ]
    refine ⟨isPureInl_mul ih.1 h1.1, ?_⟩
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [ih.2 m₁ hm₁, h1.2 m₂ hm₂]

private lemma isInrHomog_lin_pow {n : ℕ} {R : Type*} [CommRing R]
    (b : Fin n → R) (d : ℕ) :
    IsInrHomog d ((∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr i)) ^ d) := by
  induction d with
  | zero =>
    refine ⟨by simpa using isPureInr_C (1 : R), ?_⟩
    intro m hm
    have hm0 : m = 0 := mem_support_one (by rwa [pow_zero] at hm)
    simp [hm0]
  | succ d ih =>
    have h1 : IsInrHomog 1 (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr i)) := by
      refine ⟨isPureInr_sum _ _ (fun i _ => isPureInr_mul (isPureInr_C _) (isPureInr_X_inr i)), ?_⟩
      intro m hm
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨j, _, hmj⟩
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmj) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      have h1' : m₁ = 0 := mem_support_C hm₁
      have h2' : m₂ = Finsupp.single (Sum.inr j) 1 :=
        mem_support_X hm₂
      subst h1'; subst h2'
      simp [Finsupp.single_apply]
    rw [pow_succ]
    refine ⟨isPureInr_mul ih.1 h1.1, ?_⟩
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
    rw [ih.2 m₁ hm₁, h1.2 m₂ hm₂]

private noncomputable def pairInlInr {n : ℕ} {R : Type*} [CommRing R]
    (F G : MvPolynomial (Fin n ⊕ Fin n) R) : R :=
  ∑ m ∈ F.support, (∏ i : Fin n, (m (Sum.inl i)).factorial) •
    (F.coeff m * G.coeff (m.mapDomain Sum.swap))

private lemma pairInlInr_eq_sum_of_subset {n : ℕ} {R : Type*} [CommRing R]
    (F G : MvPolynomial (Fin n ⊕ Fin n) R) (s : Finset (Fin n ⊕ Fin n →₀ ℕ))
    (hs : F.support ⊆ s) :
    pairInlInr F G =
      ∑ m ∈ s, (∏ i : Fin n, (m (Sum.inl i)).factorial) •
        (F.coeff m * G.coeff (m.mapDomain Sum.swap)) := by
  unfold pairInlInr
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul, smul_zero]

private lemma pairInlInr_zero_left {n : ℕ} {R : Type*} [CommRing R]
    (G : MvPolynomial (Fin n ⊕ Fin n) R) : pairInlInr (0 : MvPolynomial (Fin n ⊕ Fin n) R) G = 0 := by
  simp [pairInlInr]

private lemma pairInlInr_zero_right {n : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin n ⊕ Fin n) R) : pairInlInr F (0 : MvPolynomial (Fin n ⊕ Fin n) R) = 0 := by
  simp [pairInlInr]

private lemma pairInlInr_add_left {n : ℕ} {R : Type*} [CommRing R]
    (F₁ F₂ G : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr (F₁ + F₂) G = pairInlInr F₁ G + pairInlInr F₂ G := by
  classical
  let s := F₁.support ∪ F₂.support
  rw [pairInlInr_eq_sum_of_subset (F₁ + F₂) G s MvPolynomial.support_add,
    pairInlInr_eq_sum_of_subset F₁ G s Finset.subset_union_left,
    pairInlInr_eq_sum_of_subset F₂ G s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_mul, smul_add]

private lemma pairInlInr_add_right {n : ℕ} {R : Type*} [CommRing R]
    (F G₁ G₂ : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr F (G₁ + G₂) = pairInlInr F G₁ + pairInlInr F G₂ := by
  unfold pairInlInr
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, mul_add, smul_add]

private lemma pairInlInr_C_mul_right {n : ℕ} {R : Type*} [CommRing R]
    (F G : MvPolynomial (Fin n ⊕ Fin n) R) (r : R) :
    pairInlInr F (MvPolynomial.C r * G) = r * pairInlInr F G := by
  unfold pairInlInr
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_C_mul, mul_smul_comm]
  congr 1
  ac_rfl

private lemma pairInlInr_sum_right {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (F : MvPolynomial (Fin n ⊕ Fin n) R)
    (g : ι → MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr F (∑ i ∈ s, g i) = ∑ i ∈ s, pairInlInr F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairInlInr_zero_right]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pairInlInr_add_right, ih]

private lemma pairInlInr_sum_left {n : ℕ} {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n ⊕ Fin n) R)
    (G : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr (∑ i ∈ s, f i) G = ∑ i ∈ s, pairInlInr (f i) G := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairInlInr_zero_left]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pairInlInr_add_left, ih]

private lemma pairInlInr_one_right {n : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr F 1 = F.coeff 0 := by
  classical
  rw [pairInlInr_eq_sum_of_subset F 1 (insert 0 F.support) (Finset.subset_insert _ _)]
  rw [Finset.sum_eq_single 0]
  · simp [MvPolynomial.coeff_one]
  · intro m _ hm0
    have hswap0 : m.mapDomain Sum.swap ≠ 0 := by
      intro h
      apply hm0
      ext x
      have := Finsupp.ext_iff.mp h (Sum.swap x)
      rw [Finsupp.mapDomain_apply sum_swap_injective] at this
      simpa using this
    simp [MvPolynomial.coeff_one, Ne.symm hswap0]
  · intro h
    exfalso; exact h (Finset.mem_insert_self _ _)

private lemma pairInlInr_monomial_left {n : ℕ} {R : Type*} [CommRing R]
    (m : Fin n ⊕ Fin n →₀ ℕ) (r : R) (G : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr (MvPolynomial.monomial m r) G =
      (∏ i : Fin n, (m (Sum.inl i)).factorial) • (r * G.coeff (m.mapDomain Sum.swap)) := by
  classical
  by_cases hr : r = 0
  · subst hr; simp [pairInlInr_zero_left]
  · unfold pairInlInr
    rw [MvPolynomial.support_monomial, if_neg hr, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma pairInlInr_X_inr_mul {n : ℕ} {R : Type*} [CommRing R]
    (F G : MvPolynomial (Fin n ⊕ Fin n) R) (i : Fin n) :
    pairInlInr F (MvPolynomial.X (Sum.inr i) * G) =
      pairInlInr (MvPolynomial.pderiv (Sum.inl i) F) G := by
  rw [F.as_sum, map_sum, pairInlInr_sum_left, pairInlInr_sum_left]
  apply Finset.sum_congr rfl
  intro m _
  rw [pairInlInr_monomial_left, MvPolynomial.pderiv_monomial]
  have hcoeff_X : (MvPolynomial.X (Sum.inr i) * G).coeff (m.mapDomain Sum.swap) =
      if 1 ≤ m (Sum.inl i) then
        G.coeff ((m - Finsupp.single (Sum.inl i) 1).mapDomain Sum.swap)
      else 0 := by
    have hval : (m.mapDomain Sum.swap) (Sum.inr i) = m (Sum.inl i) := by
      have := Finsupp.mapDomain_apply sum_swap_injective m (Sum.inl i)
      simpa [Sum.swap] using this
    by_cases h0 : m (Sum.inl i) = 0
    · rw [if_neg (by omega)]
      have h0' : (m.mapDomain Sum.swap) (Sum.inr i) = 0 := by rw [hval, h0]
      rw [MvPolynomial.coeff_X_mul']
      simp [h0']
    · rw [if_pos (by omega)]
      have h1 : 1 ≤ (m.mapDomain Sum.swap) (Sum.inr i) := by rw [hval]; omega
      have hsub : (m - Finsupp.single (Sum.inl i) 1).mapDomain Sum.swap +
          Finsupp.single (Sum.inr i) 1 = m.mapDomain Sum.swap := by
        rw [show Finsupp.single (Sum.inr i) (1 : ℕ) = (Finsupp.single (Sum.inl i) 1).mapDomain Sum.swap by
            rw [Finsupp.mapDomain_single]; rfl, ← Finsupp.mapDomain_add]
        congr 1
        ext x
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hx : Sum.inl i = x
        · subst hx; simp; omega
        · simp [hx]
      rw [← hsub, add_comm, MvPolynomial.coeff_X_mul]
  rw [hcoeff_X]
  by_cases h0 : m (Sum.inl i) = 0
  · rw [if_neg (by omega), mul_zero, smul_zero, h0, Nat.cast_zero, mul_zero,
      MvPolynomial.monomial_zero, pairInlInr_zero_left]
  · rw [if_pos (by omega), pairInlInr_monomial_left]
    have hprod : (∏ j : Fin n, (m (Sum.inl j)).factorial) =
        (∏ j : Fin n, (((m - Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial) *
          m (Sum.inl i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
          (fun j => (((m - Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial) (Finset.mem_univ i)]
      have hi_val : ((m - Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl i) = m (Sum.inl i) - 1 := by
        simp
      have hfac : (m (Sum.inl i)).factorial = m (Sum.inl i) * (m (Sum.inl i) - 1).factorial := by
        cases h : m (Sum.inl i) with
        | zero => omega
        | succ k => simp [Nat.factorial_succ]
      rw [hi_val, hfac, mul_comm (m (Sum.inl i)) _, mul_assoc, mul_comm (m (Sum.inl i)) _,
        ← mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [hne]
    rw [hprod, mul_comm _ (m (Sum.inl i)), mul_smul, nsmul_eq_mul, mul_smul_comm]
    congr 1
    ac_rfl

private noncomputable def dirDeriv {n : ℕ} {R : Type*} [CommRing R] (b : Fin n → R)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) : MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.pderiv (Sum.inl i) F

private lemma pairInlInr_dirDeriv {n : ℕ} {R : Type*} [CommRing R] (b : Fin n → R)
    (F G : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr F ((∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr i)) * G) =
      pairInlInr (dirDeriv b F) G := by
  rw [Finset.sum_mul, pairInlInr_sum_right, dirDeriv, pairInlInr_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, pairInlInr_C_mul_right, pairInlInr_X_inr_mul]
  conv_lhs => unfold pairInlInr
  rw [Finset.mul_sum]
  rw [pairInlInr_eq_sum_of_subset (MvPolynomial.C (b i) * MvPolynomial.pderiv (Sum.inl i) F) G
    (MvPolynomial.pderiv (Sum.inl i) F).support (by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [MvPolynomial.coeff_C_mul] at hm
      exact fun h => hm (by rw [h, mul_zero]))]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_C_mul, mul_smul_comm, mul_assoc]

private lemma pairInlInr_lin_pow {n : ℕ} {R : Type*} [CommRing R] (b : Fin n → R) (d : ℕ)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr F ((∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr i)) ^ d) =
      ((dirDeriv b)^[d] F).coeff 0 := by
  induction d generalizing F with
  | zero => simp [pairInlInr_one_right]
  | succ d ih =>
    rw [pow_succ', pairInlInr_dirDeriv, ih, Function.iterate_succ_apply]

private lemma sphereIntPoly_mul_eq_pairInlInr {n : ℕ} {d : ℕ}
    {F G : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)}
    (hF : IsInlHomog d F) (hG : IsInrHomog d G) :
    sphereIntPoly (F * G) =
      (((n - 1).factorial : ℂ) / (((n - 1 + d).factorial : ℂ))) • pairInlInr F G := by
  rw [pairInlInr, Finset.smul_sum]
  conv_lhs => rw [F.as_sum]
  rw [Finset.sum_mul, sphereIntPoly_sum]
  apply Finset.sum_congr rfl
  intro m₁ hm₁
  conv_lhs => rw [G.as_sum]
  rw [Finset.mul_sum, sphereIntPoly_sum]
  have hm₁_inr : ∀ i : Fin n, m₁ (Sum.inr i) = 0 := hF.1 m₁ hm₁
  have hm₁_deg : (∑ i : Fin n, m₁ (Sum.inl i)) = d := hF.2 m₁ hm₁
  have hterm : ∀ m₂ ∈ G.support,
      sphereIntPoly (MvPolynomial.monomial m₁ (F.coeff m₁) * MvPolynomial.monomial m₂ (G.coeff m₂)) =
      if m₂ = m₁.mapDomain Sum.swap then
        ((((n - 1).factorial : ℂ) / (((n - 1 + d).factorial : ℂ))) •
          ((∏ i : Fin n, (m₁ (Sum.inl i)).factorial) • (F.coeff m₁ * G.coeff m₂)))
      else 0 := by
    intro m₂ hm₂
    have hm₂_inl : ∀ i : Fin n, m₂ (Sum.inl i) = 0 := hG.1 m₂ hm₂
    rw [MvPolynomial.monomial_mul, sphereIntPoly_monomial]
    have hdiag_iff : (∀ i : Fin n, (m₁ + m₂) (Sum.inl i) = (m₁ + m₂) (Sum.inr i)) ↔
        m₂ = m₁.mapDomain Sum.swap := by
      constructor
      · intro h
        ext x
        cases x with
        | inl i =>
          have hsw : (m₁.mapDomain Sum.swap) (Sum.inl i) = m₁ (Sum.inr i) := by
            have := Finsupp.mapDomain_apply sum_swap_injective m₁ (Sum.inr i)
            simpa [Sum.swap] using this
          rw [hm₂_inl i, hsw, hm₁_inr i]
        | inr i =>
          have hsw : (m₁.mapDomain Sum.swap) (Sum.inr i) = m₁ (Sum.inl i) := by
            have := Finsupp.mapDomain_apply sum_swap_injective m₁ (Sum.inl i)
            simpa [Sum.swap] using this
          have hi := h i
          simp only [Finsupp.coe_add, Pi.add_apply, hm₂_inl i, hm₁_inr i, add_zero, zero_add] at hi
          rw [hsw, hi]
      · intro h i
        subst h
        have hsw1 : (m₁.mapDomain Sum.swap) (Sum.inl i) = m₁ (Sum.inr i) := by
          have := Finsupp.mapDomain_apply sum_swap_injective m₁ (Sum.inr i)
          simpa [Sum.swap] using this
        have hsw2 : (m₁.mapDomain Sum.swap) (Sum.inr i) = m₁ (Sum.inl i) := by
          have := Finsupp.mapDomain_apply sum_swap_injective m₁ (Sum.inl i)
          simpa [Sum.swap] using this
        simp [hsw1, hsw2, hm₁_inr i]
    by_cases heq : m₂ = m₁.mapDomain Sum.swap
    · rw [if_pos heq]
      have hdiag := hdiag_iff.mpr heq
      unfold sphWeight
      rw [if_pos hdiag]
      have hval : ∀ i : Fin n, (m₁ + m₂) (Sum.inl i) = m₁ (Sum.inl i) := by
        intro i; simp [hm₂_inl i]
      simp_rw [hval, hm₁_deg]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_div_right_comm, Nat.cast_prod]
    · rw [if_neg heq]
      have hnd : ¬ ∀ i : Fin n, (m₁ + m₂) (Sum.inl i) = (m₁ + m₂) (Sum.inr i) :=
        fun hd => heq (hdiag_iff.mp hd)
      unfold sphWeight
      rw [if_neg hnd, zero_smul]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : m₁.mapDomain Sum.swap ∈ G.support
  · rw [Finset.sum_ite_eq', if_pos hmem]
  · rw [Finset.sum_ite_eq', if_neg hmem, MvPolynomial.notMem_support_iff.mp hmem,
      mul_zero, smul_zero, smul_zero]

/-! ### 3. `U(n)`-Invariance of `sphereInt` and `U(n)`-Equivariance of `funkHeckeOp` -/

private lemma dirDeriv_C_mul {n : ℕ} {R : Type*} [CommRing R] (b : Fin n → R) (r : R)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    dirDeriv b (MvPolynomial.C r * F) = MvPolynomial.C r * dirDeriv b F := by
  unfold dirDeriv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_C_mul, mul_left_comm]

private lemma dirDeriv_iter_C_mul {n : ℕ} {R : Type*} [CommRing R] (b : Fin n → R) (d : ℕ) (r : R)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    (dirDeriv b)^[d] (MvPolynomial.C r * F) = MvPolynomial.C r * (dirDeriv b)^[d] F := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, dirDeriv_C_mul, ih, Function.iterate_succ_apply]

private lemma dirDeriv_lin_pow {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n → R) (d : ℕ) :
    dirDeriv b ((∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)) ^ (d + 1)) =
      ((d + 1 : ℕ) : R) •
        (MvPolynomial.C (∑ i : Fin n, a i * b i) *
          (∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)) ^ d) := by
  set L : MvPolynomial (Fin n ⊕ Fin n) R :=
    ∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)
  have hpL : ∀ i : Fin n, MvPolynomial.pderiv (Sum.inl i) L = MvPolynomial.C (a i) := by
    intro i
    simp only [L, map_sum, pderiv_C_mul, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Sum.inl j ≠ (Sum.inl i : Fin n ⊕ Fin n) := fun h => hji (Sum.inl.inj h)
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  unfold dirDeriv
  have hpow : ∀ i : Fin n,
      MvPolynomial.pderiv (Sum.inl i) (L ^ (d + 1)) =
        (d + 1 : ℕ) • (L ^ d * MvPolynomial.C (a i)) := by
    intro i
    rw [Derivation.leibniz_pow, hpL i, Nat.add_sub_cancel, smul_eq_mul]
  simp_rw [hpow, mul_smul_comm, ← Finset.smul_sum]
  rw [show (d + 1 : ℕ) • (∑ i : Fin n, MvPolynomial.C (b i) * (L ^ d * MvPolynomial.C (a i))) =
      ((d + 1 : ℕ) : R) • (∑ i : Fin n, MvPolynomial.C (b i) * (L ^ d * MvPolynomial.C (a i))) by
    simp [Algebra.smul_def]]
  congr 1
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ac_rfl

private lemma dirDeriv_iter_lin_pow {n : ℕ} {R : Type*} [CommRing R] (a b : Fin n → R) (d : ℕ) :
    (dirDeriv b)^[d] ((∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)) ^ d) =
      (d.factorial : R) • MvPolynomial.C ((∑ i : Fin n, a i * b i) ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, dirDeriv_lin_pow]
    have hsmul : ∀ (r : R) (F : MvPolynomial (Fin n ⊕ Fin n) R),
        (dirDeriv b)^[d] (r • F) = r • (dirDeriv b)^[d] F := by
      intro r F
      rw [Algebra.smul_def, Algebra.smul_def]
      exact dirDeriv_iter_C_mul b d r F
    rw [hsmul, dirDeriv_iter_C_mul, ih, mul_smul_comm, smul_smul, ← map_mul, ← pow_succ',
      Nat.factorial_succ, Nat.cast_mul]

private lemma sphereIntPoly_lin_pow_mul {n : ℕ} (d : ℕ)
    (a b : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereIntPoly
      ((∑ i : Fin n, MvPolynomial.C (a i) * MvPolynomial.X (Sum.inl i)) ^ d *
       (∑ i : Fin n, MvPolynomial.C (b i) * MvPolynomial.X (Sum.inr i)) ^ d) =
      ((((n - 1).factorial * d.factorial : ℕ) : ℂ) / (((n - 1 + d).factorial : ℕ) : ℂ)) •
        (∑ i : Fin n, a i * b i) ^ d := by
  rw [sphereIntPoly_mul_eq_pairInlInr (isInlHomog_lin_pow a d) (isInrHomog_lin_pow b d),
    pairInlInr_lin_pow, dirDeriv_iter_lin_pow]
  rw [MvPolynomial.coeff_smul, coeff_C_zero, smul_eq_mul,
    show ((d.factorial : MvPolynomial (Fin n ⊕ Fin n) ℂ) * (∑ i : Fin n, a i * b i) ^ d) =
      ((d.factorial : ℂ) • (∑ i : Fin n, a i * b i) ^ d) by
      simp [Algebra.smul_def]]
  rw [smul_smul, Nat.cast_mul, mul_div_right_comm]

private noncomputable def unitaryActW {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) →ₐ[MvPolynomial (Fin n ⊕ Fin n) ℂ]
      MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i : Fin n => ∑ l : Fin n, (starRingEnd ℂ (U l i)) • MvPolynomial.X (Sum.inl l))
      (fun i : Fin n => ∑ l : Fin n, (U l i) • MvPolynomial.X (Sum.inr l)))

private noncomputable def extractInnerCoeff {n : ℕ} (α : Fin n ⊕ Fin n →₀ ℕ)
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ m ∈ F.support, MvPolynomial.monomial m ((F.coeff m).coeff α)

private lemma coeff_sphereIntPoly {n : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ))
    (α : Fin n ⊕ Fin n →₀ ℕ) :
    (sphereIntPoly F).coeff α = sphereInt (extractInnerCoeff α F) := by
  rw [sphereIntPoly_eq_sum, MvPolynomial.coeff_sum, extractInnerCoeff, sphereInt_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, sphereInt_monomial, mul_comm]

private lemma extractInnerCoeff_eq_sum_of_subset {n : ℕ} (α : Fin n ⊕ Fin n →₀ ℕ)
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ))
    (s : Finset (Fin n ⊕ Fin n →₀ ℕ)) (hs : F.support ⊆ s) :
    extractInnerCoeff α F = ∑ m ∈ s, MvPolynomial.monomial m ((F.coeff m).coeff α) := by
  unfold extractInnerCoeff
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.coeff_zero, MvPolynomial.monomial_zero]

private lemma extractInnerCoeff_add {n : ℕ} (α : Fin n ⊕ Fin n →₀ ℕ)
    (F G : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    extractInnerCoeff α (F + G) = extractInnerCoeff α F + extractInnerCoeff α G := by
  classical
  let s := F.support ∪ G.support
  rw [extractInnerCoeff_eq_sum_of_subset α (F + G) s MvPolynomial.support_add,
    extractInnerCoeff_eq_sum_of_subset α F s Finset.subset_union_left,
    extractInnerCoeff_eq_sum_of_subset α G s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, map_add]

private lemma extractInnerCoeff_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (α : Fin n ⊕ Fin n →₀ ℕ)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    extractInnerCoeff α (∑ i ∈ s, f i) = ∑ i ∈ s, extractInnerCoeff α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [extractInnerCoeff]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, extractInnerCoeff_add, ih]

private lemma extractInnerCoeff_C_mul_mapC {n : ℕ} (α : Fin n ⊕ Fin n →₀ ℕ)
    (p Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    extractInnerCoeff α (MvPolynomial.C p * MvPolynomial.map MvPolynomial.C Q) =
      p.coeff α • Q := by
  rw [Q.as_sum, map_sum, Finset.mul_sum, extractInnerCoeff_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
  by_cases h : p * MvPolynomial.C (Q.coeff m) = 0
  · rw [h, MvPolynomial.monomial_zero, extractInnerCoeff, MvPolynomial.support_zero,
      Finset.sum_empty]
    have hc : (p * MvPolynomial.C (Q.coeff m)).coeff α = 0 := by rw [h, MvPolynomial.coeff_zero]
    rw [coeff_mul_C] at hc
    rw [MvPolynomial.smul_monomial, smul_eq_mul, hc, MvPolynomial.monomial_zero]
  · rw [extractInnerCoeff, MvPolynomial.support_monomial, if_neg h, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl, coeff_mul_C,
      MvPolynomial.smul_monomial, smul_eq_mul]

private lemma unitaryActW_mapC {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    unitaryActW U (MvPolynomial.map MvPolynomial.C P) =
      MvPolynomial.map MvPolynomial.C (unitaryAct U P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, unitaryAct_eq_hom, unitaryActHom, MvPolynomial.aeval_C,
      unitaryActW, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  | add p q hp hq =>
    rw [unitaryAct_eq_hom] at hp hq ⊢
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p x hp =>
    rw [unitaryAct_eq_hom] at hp ⊢
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    rw [MvPolynomial.map_X, unitaryActW, MvPolynomial.aeval_X, unitaryActHom, MvPolynomial.aeval_X]
    cases x with
    | inl i =>
      simp only [Sum.elim_inl, zVar, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.map_X,
        MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
      rfl
    | inr i =>
      simp only [Sum.elim_inr, zbarVar, map_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, MvPolynomial.map_X,
        MvPolynomial.algebraMap_eq, MvPolynomial.map_C]
      rfl

private lemma extractInnerCoeff_unitaryActW {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (α : Fin n ⊕ Fin n →₀ ℕ)
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    extractInnerCoeff α (unitaryActW U F) = unitaryAct U (extractInnerCoeff α F) := by
  rw [unitaryAct_eq_hom, F.as_sum, map_sum, extractInnerCoeff_sum, extractInnerCoeff_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hmon : MvPolynomial.monomial m (F.coeff m) =
      MvPolynomial.C (F.coeff m) * MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial m 1) := by
    rw [MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, show unitaryActW U (MvPolynomial.C (F.coeff m)) = MvPolynomial.C (F.coeff m) by
      simp [unitaryActW],
    unitaryActW_mapC, extractInnerCoeff_C_mul_mapC, extractInnerCoeff_C_mul_mapC]
  rw [unitaryAct_eq_hom, map_smul]

private lemma exists_fun_with_counts {n d : ℕ} (α : Fin n →₀ ℕ)
    (hα : (∑ i : Fin n, α i) = d) :
    ∃ f : Fin d → Fin n, (∑ t : Fin d, Finsupp.single (f t) 1) = α := by
  induction d generalizing α with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext i
    have h0 : α i = 0 := by
      have hle : α i ≤ ∑ j : Fin n, α j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [h0]
  | succ d ih =>
    have hne : ∃ i : Fin n, 0 < α i := by
      by_contra hall
      push Not at hall
      have hsum : (∑ i : Fin n, α i) = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      omega
    rcases hne with ⟨i₀, hi₀⟩
    let α' : Fin n →₀ ℕ := α - Finsupp.single i₀ 1
    have hα' : (∑ i : Fin n, α' i) = d := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => α i) (Finset.mem_univ i₀)
      have hsplit' := Finset.add_sum_erase Finset.univ (fun i => α' i) (Finset.mem_univ i₀)
      have heq_erase : ∑ i ∈ Finset.univ.erase i₀, α' i = ∑ i ∈ Finset.univ.erase i₀, α i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hne' : i₀ ≠ i := Ne.symm (Finset.ne_of_mem_erase hi)
        simp [α', hne']
      have hi₀' : α' i₀ = α i₀ - 1 := by simp [α']
      omega
    rcases ih α' hα' with ⟨f', hf'⟩
    refine ⟨Fin.cons i₀ f', ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hf']
    ext j
    simp only [Finsupp.coe_add, Pi.add_apply, α', Finsupp.coe_tsub, Pi.sub_apply,
      Finsupp.single_apply]
    by_cases hj : i₀ = j
    · subst hj; simp; omega
    · simp [hj]

private lemma sphereInt_unitaryAct_monom_eq_deg {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) (d : ℕ) (α β : Fin n →₀ ℕ)
    (hα : (∑ i : Fin n, α i) = d) (hβ : (∑ i : Fin n, β i) = d) :
    sphereInt (unitaryAct U (MvPolynomial.monomial
      (α.mapDomain Sum.inl + β.mapDomain Sum.inr) 1)) =
    sphereInt (MvPolynomial.monomial (α.mapDomain Sum.inl + β.mapDomain Sum.inr) 1) := by
  let Lz : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    ∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inl i)
  let Lzb : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inr i)
  let a' : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    fun l => ∑ i : Fin n, starRingEnd ℂ (U l i) • zVar i
  let b' : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    fun l => ∑ i : Fin n, U l i • zbarVar i
  have hLz : unitaryActW U Lz = ∑ l : Fin n, MvPolynomial.C (a' l) * MvPolynomial.X (Sum.inl l) := by
    simp only [Lz, unitaryActW, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Sum.elim_inl, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [a', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.algebraMap_eq, mul_smul_comm, ← smul_mul_assoc, ← C_smul_eq_smul_C]
  have hLzb : unitaryActW U Lzb = ∑ l : Fin n, MvPolynomial.C (b' l) * MvPolynomial.X (Sum.inr l) := by
    simp only [Lzb, unitaryActW, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Sum.elim_inr, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    simp only [b', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.algebraMap_eq, mul_smul_comm, ← smul_mul_assoc, ← C_smul_eq_smul_C]
  have hdot : (∑ l : Fin n, a' l * b' l) = ∑ i : Fin n, zVar i * zbarVar i := by
    simp only [a', b', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin n,
        (∑ l : Fin n, (starRingEnd ℂ (U l y) • zVar y) * (U l i • zbarVar i)) =
        ((matConjTrans U * U) y i) • (zVar y * zbarVar i) := by
      intro y
      rw [Matrix.mul_apply, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro l _
      rw [matConjTrans, Matrix.of_apply, smul_mul_smul_comm]
    have hinner' : ∀ y : Fin n,
        (∑ l : Fin n, (starRingEnd ℂ (U l y) • zVar y) * (U l i • zbarVar i)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) y i • (zVar y * zbarVar i) := by
      intro y; rw [hinner y, hU.1]
    rw [Finset.sum_congr rfl (fun y _ => hinner' y)]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, one_smul]
    · intro y _ hyi; rw [Matrix.one_apply_ne hyi, zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsp_eq : sphereIntPoly (unitaryActW U (Lz ^ d * Lzb ^ d)) = sphereIntPoly (Lz ^ d * Lzb ^ d) := by
    rw [map_mul, map_pow, map_pow, hLz, hLzb, sphereIntPoly_lin_pow_mul, sphereIntPoly_lin_pow_mul, hdot]
  let γ : Fin n ⊕ Fin n →₀ ℕ := α.mapDomain Sum.inl + β.mapDomain Sum.inr
  have hcoeff_eq := congrArg (MvPolynomial.coeff γ) hsp_eq
  rw [coeff_sphereIntPoly, coeff_sphereIntPoly, extractInnerCoeff_unitaryActW] at hcoeff_eq
  have hextract : extractInnerCoeff γ (Lz ^ d * Lzb ^ d) =
      (((Finset.univ.filter (fun f : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (f t) 1) = α)).card *
        (Finset.univ.filter (fun g : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (g t) 1) = β)).card : ℕ) : ℂ) •
      MvPolynomial.monomial γ 1 := by
    have hLz_pow : Lz ^ d = ∑ f : Fin d → Fin n,
        MvPolynomial.C (∏ t : Fin d, zVar (f t)) *
          MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (∑ t : Fin d, Finsupp.single (Sum.inl (f t)) 1) 1) := by
      rw [show Lz ^ d = (∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inl i)) ^ d from rfl,
        Fintype.sum_pow]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.prod_mul_distrib, ← map_prod]
      congr 1
      rw [MvPolynomial.map_monomial, map_one]
      simp only [MvPolynomial.X, prod_monomial, Finset.prod_const_one]
    have hLzb_pow : Lzb ^ d = ∑ g : Fin d → Fin n,
        MvPolynomial.C (∏ t : Fin d, zbarVar (g t)) *
          MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (∑ t : Fin d, Finsupp.single (Sum.inr (g t)) 1) 1) := by
      rw [show Lzb ^ d = (∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inr i)) ^ d from rfl,
        Fintype.sum_pow]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.prod_mul_distrib, ← map_prod]
      congr 1
      rw [MvPolynomial.map_monomial, map_one]
      simp only [MvPolynomial.X, prod_monomial, Finset.prod_const_one]
    rw [hLz_pow, hLzb_pow, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [extractInnerCoeff_sum]
    simp_rw [extractInnerCoeff_sum]
    have hterm : ∀ (f g : Fin d → Fin n),
        extractInnerCoeff γ
          ((MvPolynomial.C (∏ t : Fin d, zVar (f t)) *
            MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (∑ t : Fin d, Finsupp.single (Sum.inl (f t)) 1) 1)) *
           (MvPolynomial.C (∏ t : Fin d, zbarVar (g t)) *
            MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (∑ t : Fin d, Finsupp.single (Sum.inr (g t)) 1) 1))) =
        if (∑ t : Fin d, Finsupp.single (f t) 1) = α ∧ (∑ t : Fin d, Finsupp.single (g t) 1) = β then
          MvPolynomial.monomial γ 1
        else 0 := by
      intro f g
      have hrearr :
          (MvPolynomial.C (∏ t : Fin d, zVar (f t)) *
            MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (∑ t : Fin d, Finsupp.single (Sum.inl (f t)) 1) 1)) *
          (MvPolynomial.C (∏ t : Fin d, zbarVar (g t)) *
            MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (∑ t : Fin d, Finsupp.single (Sum.inr (g t)) 1) 1)) =
          MvPolynomial.C ((∏ t : Fin d, zVar (f t)) * (∏ t : Fin d, zbarVar (g t))) *
            MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial
              ((∑ t : Fin d, Finsupp.single (Sum.inl (f t)) 1) +
               (∑ t : Fin d, Finsupp.single (Sum.inr (g t)) 1)) 1) := by
        rw [map_mul, ← mul_assoc, mul_assoc (MvPolynomial.C _), mul_comm (MvPolynomial.map _ _),
          ← mul_assoc, mul_assoc, ← map_mul (MvPolynomial.map MvPolynomial.C),
          MvPolynomial.monomial_mul, mul_one]
      rw [hrearr, extractInnerCoeff_C_mul_mapC]
      have hprod_mon : (∏ t : Fin d, zVar (f t)) * (∏ t : Fin d, zbarVar (g t)) =
          MvPolynomial.monomial
            ((∑ t : Fin d, Finsupp.single (f t) 1).mapDomain Sum.inl +
             (∑ t : Fin d, Finsupp.single (g t) 1).mapDomain Sum.inr) 1 := by
        simp only [zVar, zbarVar, MvPolynomial.X, prod_monomial, Finset.prod_const_one,
          MvPolynomial.monomial_mul, mul_one]
        congr 1
        rw [mapDomain_finset_sum, mapDomain_finset_sum]
        simp only [Finsupp.mapDomain_single]
      have hsum_eq : (∑ t : Fin d, Finsupp.single (Sum.inl (f t)) (1 : ℕ)) +
          (∑ t : Fin d, Finsupp.single (Sum.inr (g t)) (1 : ℕ)) =
          (∑ t : Fin d, Finsupp.single (f t) 1).mapDomain Sum.inl +
          (∑ t : Fin d, Finsupp.single (g t) 1).mapDomain Sum.inr := by
        rw [mapDomain_finset_sum, mapDomain_finset_sum]
        simp only [Finsupp.mapDomain_single]
      rw [hprod_mon, hsum_eq, MvPolynomial.coeff_monomial]
      have heq_iff : ((∑ t : Fin d, Finsupp.single (f t) 1).mapDomain Sum.inl +
            (∑ t : Fin d, Finsupp.single (g t) 1).mapDomain Sum.inr = γ) ↔
          ((∑ t : Fin d, Finsupp.single (f t) 1) = α ∧ (∑ t : Fin d, Finsupp.single (g t) 1) = β) := by
        constructor
        · intro h
          constructor
          · ext i
            have := Finsupp.ext_iff.mp h (Sum.inl i)
            simp only [γ, Finsupp.coe_add, Pi.add_apply] at this
            rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inl_injective,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              add_zero, add_zero] at this
            exact this
          · ext i
            have := Finsupp.ext_iff.mp h (Sum.inr i)
            simp only [γ, Finsupp.coe_add, Pi.add_apply] at this
            rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              zero_add, zero_add] at this
            exact this
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      by_cases hc : (∑ t : Fin d, Finsupp.single (f t) 1) = α ∧
          (∑ t : Fin d, Finsupp.single (g t) 1) = β
      · rw [if_pos (heq_iff.mpr hc), if_pos hc, one_smul, hc.1, hc.2]
      · rw [if_neg (fun h => hc (heq_iff.mp h)), if_neg hc, zero_smul]
    simp_rw [hterm]
    have hsplit :
        (∑ f : Fin d → Fin n, ∑ g : Fin d → Fin n,
          if (∑ t : Fin d, Finsupp.single (f t) 1) = α ∧ (∑ t : Fin d, Finsupp.single (g t) 1) = β
          then MvPolynomial.monomial γ (1 : ℂ) else 0) =
        (((Finset.univ.filter (fun f : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (f t) 1) = α)).card *
          (Finset.univ.filter (fun g : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (g t) 1) = β)).card : ℕ) : ℂ) •
        MvPolynomial.monomial γ 1 := by
      simp_rw [← Finset.sum_filter]
      have hinner : ∀ f : Fin d → Fin n,
          (∑ g ∈ Finset.univ.filter (fun g : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (f t) 1) = α ∧
              (∑ t : Fin d, Finsupp.single (g t) 1) = β), MvPolynomial.monomial γ (1 : ℂ)) =
          if (∑ t : Fin d, Finsupp.single (f t) 1) = α then
            ((Finset.univ.filter (fun g : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (g t) 1) = β)).card : ℂ) •
              MvPolynomial.monomial γ 1
          else 0 := by
        intro f
        by_cases hf : (∑ t : Fin d, Finsupp.single (f t) 1) = α
        · rw [if_pos hf]
          simp only [hf, true_and, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
        · rw [if_neg hf]
          simp [hf]
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, Nat.cast_mul]
    exact hsplit
  rw [hextract, unitaryAct_eq_hom, map_smul, sphereInt_smul, sphereInt_smul] at hcoeff_eq
  rcases exists_fun_with_counts α hα with ⟨f₀, hf₀⟩
  rcases exists_fun_with_counts β hβ with ⟨g₀, hg₀⟩
  have hc1 : 0 < (Finset.univ.filter (fun f : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (f t) 1) = α)).card :=
    Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  have hc2 : 0 < (Finset.univ.filter (fun g : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (g t) 1) = β)).card :=
    Finset.card_pos.mpr ⟨g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀⟩⟩
  have hne : (((Finset.univ.filter (fun f : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (f t) 1) = α)).card *
      (Finset.univ.filter (fun g : Fin d → Fin n => (∑ t : Fin d, Finsupp.single (g t) 1) = β)).card : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hc1) (Nat.ne_of_gt hc2))
  exact mul_left_cancel₀ hne hcoeff_eq

private lemma isBidegree_add {n : ℕ} {j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) : IsBidegree j k (P + Q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma isBidegree_smul {n : ℕ} {j k : ℕ} (c : ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree j k (c • P) := by
  intro m hm
  exact hP m (MvPolynomial.support_smul hm)

private lemma isBidegree_mul {n : ℕ} {j₁ k₁ j₂ k₂ : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j₁ k₁ P) (hQ : IsBidegree j₂ k₂ Q) :
    IsBidegree (j₁ + j₂) (k₁ + k₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  exact ⟨by rw [(hP m₁ hm₁).1, (hQ m₂ hm₂).1], by rw [(hP m₁ hm₁).2, (hQ m₂ hm₂).2]⟩

private lemma isBidegree_sum {n : ℕ} {j k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) (hf : ∀ i ∈ s, IsBidegree j k (f i)) :
    IsBidegree j k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isBidegree_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isBidegree_zVar {n : ℕ} (i : Fin n) : IsBidegree 1 0 (zVar i) := by
  intro m hm
  have hms : m = Finsupp.single (Sum.inl i) 1 :=
    mem_support_X hm
  subst hms
  simp [Finsupp.single_apply]

private lemma isBidegree_zbarVar {n : ℕ} (i : Fin n) : IsBidegree 0 1 (zbarVar i) := by
  intro m hm
  have hms : m = Finsupp.single (Sum.inr i) 1 :=
    mem_support_X hm
  subst hms
  simp [Finsupp.single_apply]

private lemma isBidegree_unitaryAct_monomial {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (m : Fin n ⊕ Fin n →₀ ℕ) :
    IsBidegree (∑ i : Fin n, m (Sum.inl i)) (∑ i : Fin n, m (Sum.inr i))
      (unitaryAct U (MvPolynomial.monomial m 1)) := by
  have hmon : MvPolynomial.monomial m (1 : ℂ) =
      (∏ i : Fin n, zVar i ^ m (Sum.inl i)) * (∏ i : Fin n, zbarVar i ^ m (Sum.inr i)) := by
    simp only [zVar, zbarVar, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
      prod_monomial, Finset.prod_const_one, MvPolynomial.monomial_mul, mul_one]
    have hexp : m = (∑ i : Fin n, m (Sum.inl i) • Finsupp.single (Sum.inl i) (1 : ℕ)) +
        (∑ i : Fin n, m (Sum.inr i) • Finsupp.single (Sum.inr i) (1 : ℕ)) := by
      ext x
      cases x with
      | inl i => simp [Finsupp.single_apply]
      | inr i => simp [Finsupp.single_apply]
    rw [← hexp]
  rw [hmon, unitaryAct_eq_hom, map_mul, map_prod, map_prod]
  simp only [← unitaryAct_eq_hom]
  have h1 : IsBidegree (∑ i : Fin n, m (Sum.inl i)) 0
      (∏ i : Fin n, unitaryAct U (zVar i ^ m (Sum.inl i))) := by
    have hstep : ∀ s : Finset (Fin n),
        IsBidegree (∑ i ∈ s, m (Sum.inl i)) 0
          (∏ i ∈ s, unitaryAct U (zVar i ^ m (Sum.inl i))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro m' hm'
        have hm0 : m' = 0 := by simpa using hm'
        simp [hm0]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, unitaryAct_eq_hom, map_pow, ← unitaryAct_eq_hom]
        have ha1 : IsBidegree 1 0 (unitaryAct U (zVar a)) := by
          simp only [unitaryAct, zVar, MvPolynomial.aeval_X, Sum.elim_inl]
          exact isBidegree_sum _ _ (fun l _ => isBidegree_smul _ (isBidegree_zVar l))
        have hap : ∀ k : ℕ, IsBidegree k 0 (unitaryAct U (zVar a) ^ k) := by
          intro k
          induction k with
          | zero =>
            intro m' hm'
            have hm0 : m' = 0 := by simpa using hm'
            simp [hm0]
          | succ k ihk =>
            rw [pow_succ]
            simpa using isBidegree_mul ihk ha1
        simpa using isBidegree_mul (hap (m (Sum.inl a))) ih
    exact hstep Finset.univ
  have h2 : IsBidegree 0 (∑ i : Fin n, m (Sum.inr i))
      (∏ i : Fin n, unitaryAct U (zbarVar i ^ m (Sum.inr i))) := by
    have hstep : ∀ s : Finset (Fin n),
        IsBidegree 0 (∑ i ∈ s, m (Sum.inr i))
          (∏ i ∈ s, unitaryAct U (zbarVar i ^ m (Sum.inr i))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        intro m' hm'
        have hm0 : m' = 0 := by simpa using hm'
        simp [hm0]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, unitaryAct_eq_hom, map_pow, ← unitaryAct_eq_hom]
        have ha1 : IsBidegree 0 1 (unitaryAct U (zbarVar a)) := by
          simp only [unitaryAct, zbarVar, MvPolynomial.aeval_X, Sum.elim_inr]
          exact isBidegree_sum _ _ (fun l _ => isBidegree_smul _ (isBidegree_zbarVar l))
        have hap : ∀ k : ℕ, IsBidegree 0 k (unitaryAct U (zbarVar a) ^ k) := by
          intro k
          induction k with
          | zero =>
            intro m' hm'
            have hm0 : m' = 0 := by simpa using hm'
            simp [hm0]
          | succ k ihk =>
            rw [pow_succ]
            simpa using isBidegree_mul ihk ha1
        simpa using isBidegree_mul (hap (m (Sum.inr a))) ih
    exact hstep Finset.univ
  simpa using isBidegree_mul h1 h2

private lemma sphereInt_unitaryAct {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitary U)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (unitaryAct U P) = sphereInt P := by
  rw [unitaryAct_eq_hom, P.as_sum, map_sum, sphereInt_sum, sphereInt_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hsm : MvPolynomial.monomial m (P.coeff m) = P.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, sphereInt_smul, sphereInt_smul, ← unitaryAct_eq_hom]
  congr 1
  by_cases hdeg : (∑ i : Fin n, m (Sum.inl i)) = (∑ i : Fin n, m (Sum.inr i))
  · let α : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m (Sum.inl i))
    let β : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => m (Sum.inr i))
    have hm_eq : m = α.mapDomain Sum.inl + β.mapDomain Sum.inr := by
      ext x
      cases x with
      | inl i =>
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
          add_zero]
        rfl
      | inr i =>
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
          zero_add]
        rfl
    rw [hm_eq]
    exact sphereInt_unitaryAct_monom_eq_deg hU (∑ i : Fin n, m (Sum.inl i)) α β rfl hdeg.symm
  · have h1 : sphereInt (unitaryAct U (MvPolynomial.monomial m 1)) = 0 := by
      apply sphereInt_eq_zero_of_ne_deg
      intro m' hm'
      have hb := isBidegree_unitaryAct_monomial U m m' hm'
      rw [hb.1, hb.2]; exact hdeg
    have h2 : sphereInt (MvPolynomial.monomial m 1) = 0 := by
      apply sphereInt_eq_zero_of_ne_deg
      intro m' hm'
      have heq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
      rw [heq]; exact hdeg
    rw [h1, h2]

private lemma sphereIntPoly_unitaryActW {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitary U)
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    sphereIntPoly (unitaryActW U F) = sphereIntPoly F := by
  ext α
  rw [coeff_sphereIntPoly, coeff_sphereIntPoly, extractInnerCoeff_unitaryActW,
    sphereInt_unitaryAct hU]

private lemma unitaryAct_sphereIntPoly {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    unitaryAct U (sphereIntPoly F) =
      sphereIntPoly (MvPolynomial.map (unitaryActHom U).toRingHom F) := by
  rw [unitaryAct_eq_hom, F.as_sum, sphereIntPoly_sum, map_sum, map_sum, sphereIntPoly_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.map_monomial, sphereIntPoly_monomial, sphereIntPoly_monomial,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]

private lemma funkHeckeMonom_unitaryAct {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitary U)
    (a b : ℕ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    funkHeckeMonom a b (unitaryAct U Y) = unitaryAct U (funkHeckeMonom a b Y) := by
  unfold funkHeckeMonom
  dsimp only
  rw [unitaryAct_sphereIntPoly]
  conv_rhs => rw [← sphereIntPoly_unitaryActW hU]
  congr 1
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
  have hY : unitaryActW U (MvPolynomial.map (unitaryActHom U).toRingHom (MvPolynomial.map MvPolynomial.C Y)) =
      MvPolynomial.map MvPolynomial.C (unitaryAct U Y) := by
    have hcomp : MvPolynomial.map (unitaryActHom U).toRingHom (MvPolynomial.map MvPolynomial.C Y) =
        MvPolynomial.map MvPolynomial.C Y := by
      rw [MvPolynomial.map_map,
        show (unitaryActHom U).toRingHom.comp MvPolynomial.C = MvPolynomial.C by
          apply RingHom.ext; intro c; simp [unitaryActHom]]
    rw [hcomp, unitaryActW_mapC]
  have hK1 :
      unitaryActW U (MvPolynomial.map (unitaryActHom U).toRingHom
        (∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i))) =
      ∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i) := by
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [unitaryActHom, zVar, MvPolynomial.aeval_X, Sum.elim_inl, unitaryActW,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Sum.elim_inr]
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin n,
        (∑ i : Fin n, ∑ m : Fin n,
          MvPolynomial.C (starRingEnd ℂ (U l i) • (MvPolynomial.X (Sum.inl l) : MvPolynomial (Fin n ⊕ Fin n) ℂ)) *
            (U m i • (MvPolynomial.X (Sum.inr m) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)))) =
        MvPolynomial.C (MvPolynomial.X (Sum.inl l) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) := by
      intro l
      rw [Finset.sum_comm]
      have hmid : ∀ m : Fin n,
          (∑ i : Fin n, MvPolynomial.C (starRingEnd ℂ (U l i) • (MvPolynomial.X (Sum.inl l) : MvPolynomial (Fin n ⊕ Fin n) ℂ)) *
            (U m i • (MvPolynomial.X (Sum.inr m) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)))) =
          ((U * matConjTrans U) m l) •
            (MvPolynomial.C (MvPolynomial.X (Sum.inl l) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
              (MvPolynomial.X (Sum.inr m) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ))) := by
        intro m
        simp only [Matrix.mul_apply, matConjTrans, Matrix.of_apply, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [C_smul_eq_smul_C, smul_mul_smul_comm, mul_comm (starRingEnd ℂ (U l i)) (U m i)]
      rw [Finset.sum_congr rfl (fun m _ => hmid m)]
      simp_rw [hU.2, Matrix.one_apply]
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [hml]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    exact Finset.sum_congr rfl (fun l _ => hinner l)
  have hK2 :
      unitaryActW U (MvPolynomial.map (unitaryActHom U).toRingHom
        (∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i))) =
      ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i) := by
    simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    simp only [unitaryActHom, zbarVar, MvPolynomial.aeval_X, Sum.elim_inr, unitaryActW,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Sum.elim_inl]
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin n,
        (∑ i : Fin n, ∑ m : Fin n,
          MvPolynomial.C (U l i • (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin n) ℂ)) *
            (starRingEnd ℂ (U m i) • (MvPolynomial.X (Sum.inl m) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)))) =
        MvPolynomial.C (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
          (MvPolynomial.X (Sum.inl l) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) := by
      intro l
      rw [Finset.sum_comm]
      have hmid : ∀ m : Fin n,
          (∑ i : Fin n, MvPolynomial.C (U l i • (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin n) ℂ)) *
            (starRingEnd ℂ (U m i) • (MvPolynomial.X (Sum.inl m) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)))) =
          ((U * matConjTrans U) l m) •
            (MvPolynomial.C (MvPolynomial.X (Sum.inr l) : MvPolynomial (Fin n ⊕ Fin n) ℂ) *
              (MvPolynomial.X (Sum.inl m) : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ))) := by
        intro m
        simp only [Matrix.mul_apply, matConjTrans, Matrix.of_apply, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i _
        rw [C_smul_eq_smul_C, smul_mul_smul_comm]
      rw [Finset.sum_congr rfl (fun m _ => hmid m)]
      simp_rw [hU.2, Matrix.one_apply]
      rw [Finset.sum_eq_single l]
      · simp
      · intro m _ hml; simp [Ne.symm hml]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    exact Finset.sum_congr rfl (fun l _ => hinner l)
  rw [hY, hK1, hK2]

private lemma funkHeckeOp_unitaryAct {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUnitary U)
    (K : MvPolynomial (Fin 2) ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    funkHeckeOp K (unitaryAct U Y) = unitaryAct U (funkHeckeOp K Y) := by
  unfold funkHeckeOp
  simp_rw [unitaryAct_eq_hom, map_sum, map_smul, ← unitaryAct_eq_hom, funkHeckeMonom_unitaryAct hU]

/-! ### 4. Multi-Index Partial Derivatives, Harmonic Leibniz Cancellation, and Funk–Hecke -/

private lemma pderiv_comm {σ R : Type*} [CommRing R] (a b : σ) (P : MvPolynomial σ R) :
    MvPolynomial.pderiv a (MvPolynomial.pderiv b P) =
      MvPolynomial.pderiv b (MvPolynomial.pderiv a P) := by
  classical
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hab : a = b
  · subst hab; rfl
  · simp only [MvPolynomial.pderiv_monomial]
    have h1 : ((m - Finsupp.single b 1) : σ →₀ ℕ) a = m a := by simp [Ne.symm hab]
    have h2 : ((m - Finsupp.single a 1) : σ →₀ ℕ) b = m b := by simp [hab]
    have hsub : m - Finsupp.single b 1 - Finsupp.single a 1 =
        m - Finsupp.single a 1 - Finsupp.single b 1 := by
      ext x; simp [Finsupp.single_apply]; omega
    rw [h1, h2, hsub]
    congr 1
    rw [mul_right_comm]

private noncomputable def pderivMulti {n : ℕ} {R : Type*} [CommRing R]
    (β : Fin n →₀ ℕ) (F : MvPolynomial (Fin n ⊕ Fin n) R) : MvPolynomial (Fin n ⊕ Fin n) R :=
  (List.finRange n).foldr (fun i acc => (MvPolynomial.pderiv (Sum.inl i))^[β i] acc) F

private lemma pderivMulti_zero {n : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    pderivMulti 0 F = F := by
  unfold pderivMulti
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i t ih => simp only [List.foldr_cons]; rw [ih]; rfl

private lemma pderiv_iter_comm {σ R : Type*} [CommRing R] (a b : σ) (k : ℕ)
    (F : MvPolynomial σ R) :
    MvPolynomial.pderiv a ((MvPolynomial.pderiv b)^[k] F) =
      (MvPolynomial.pderiv b)^[k] (MvPolynomial.pderiv a F) := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', pderiv_comm, ih, Function.iterate_succ_apply']

private lemma pderivMulti_add_single {n : ℕ} {R : Type*} [CommRing R]
    (β : Fin n →₀ ℕ) (j : Fin n) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    pderivMulti (β + Finsupp.single j 1) F = MvPolynomial.pderiv (Sum.inl j) (pderivMulti β F) := by
  unfold pderivMulti
  have hmem : j ∈ List.finRange n := List.mem_finRange j
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  generalize List.finRange n = l at hmem hnodup
  induction l with
  | nil => simp at hmem
  | cons i t ih =>
    simp only [List.nodup_cons] at hnodup
    simp only [List.mem_cons] at hmem
    simp only [List.foldr_cons]
    rcases hmem with rfl | ht
    · have hne : ∀ x ∈ t, x ≠ j := fun x hx h => hnodup.1 (h ▸ hx)
      have htail :
          t.foldr (fun x acc => (MvPolynomial.pderiv (Sum.inl x))^[((β + Finsupp.single j (1 : ℕ)) x)] acc) F =
          t.foldr (fun x acc => (MvPolynomial.pderiv (Sum.inl x))^[β x] acc) F := by
        clear hnodup ih
        induction t with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.foldr_cons]
          have hyj : y ≠ j := hne y (List.mem_cons_self ..)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hyj, add_zero,
            ihy (fun x hx => hne x (List.mem_cons_of_mem _ hx))]
      rw [htail, Finsupp.add_apply, Finsupp.single_eq_same, Function.iterate_succ_apply']
    · have hij : i ≠ j := fun h => hnodup.1 (h ▸ ht)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero,
        ih ht hnodup.2, pderiv_iter_comm]

private lemma pairInlInr_monomial_inr_mul {n : ℕ} {R : Type*} [CommRing R]
    (β : Fin n →₀ ℕ) (F G : MvPolynomial (Fin n ⊕ Fin n) R) :
    pairInlInr F (MvPolynomial.monomial (β.mapDomain Sum.inr) 1 * G) =
      pairInlInr (pderivMulti β F) G := by
  induction β using Finsupp.induction generalizing F with
  | zero => simp [pderivMulti_zero]
  | single_add i k β' hi hk ih =>
    have hstep : ∀ m : ℕ, ∀ G' : MvPolynomial (Fin n ⊕ Fin n) R,
        pairInlInr F (MvPolynomial.monomial (Finsupp.single (Sum.inr i) m) 1 * G') =
          pairInlInr (pderivMulti (Finsupp.single i m) F) G' := by
      clear ih
      intro m
      induction m generalizing F with
      | zero => intro G'; simp [pderivMulti_zero]
      | succ m ihm =>
        intro G'
        have hmon : MvPolynomial.monomial (Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) (m + 1)) (1 : R) =
            MvPolynomial.X (Sum.inr i) * MvPolynomial.monomial (Finsupp.single (Sum.inr i : Fin n ⊕ Fin n) m) 1 := by
          simp only [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add,
            add_comm 1 m]
        rw [hmon, mul_assoc, pairInlInr_X_inr_mul, ihm]
        have hadd : Finsupp.single i (m + 1) = Finsupp.single i m + Finsupp.single i 1 := by
          rw [← Finsupp.single_add]
        rw [hadd, pderivMulti_add_single]
        -- commute pderiv (inl i) with pderivMulti (single i m)
        clear ihm hmon hadd
        have hcomm : ∀ (γ : Fin n →₀ ℕ) (j : Fin n) (H : MvPolynomial (Fin n ⊕ Fin n) R),
            pderivMulti γ (MvPolynomial.pderiv (Sum.inl j) H) =
              MvPolynomial.pderiv (Sum.inl j) (pderivMulti γ H) := by
          intro γ j H
          unfold pderivMulti
          generalize List.finRange n = l
          induction l with
          | nil => rfl
          | cons a t iht => simp only [List.foldr_cons, iht, pderiv_iter_comm]
        rw [hcomm]
    have hsplit : (Finsupp.single i k + β').mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) =
        Finsupp.single (Sum.inr i) k + β'.mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [hsplit, ← mul_one (1 : R), ← MvPolynomial.monomial_mul, mul_assoc, hstep, ih]
    -- pderivMulti β' (pderivMulti (single i k) F) = pderivMulti (single i k + β') F
    have hcomp : ∀ (γ₁ γ₂ : Fin n →₀ ℕ) (H : MvPolynomial (Fin n ⊕ Fin n) R),
        pderivMulti γ₂ (pderivMulti γ₁ H) = pderivMulti (γ₁ + γ₂) H := by
      intro γ₁ γ₂ H
      induction γ₂ using Finsupp.induction with
      | zero => simp [pderivMulti_zero]
      | single_add a b γ' _ _ ihγ =>
        have hadd1 : ∀ (γ₀ : Fin n →₀ ℕ) (m : ℕ) (H' : MvPolynomial (Fin n ⊕ Fin n) R),
            pderivMulti (Finsupp.single a m + γ₀) H' =
              (MvPolynomial.pderiv (Sum.inl a))^[m] (pderivMulti γ₀ H') := by
          intro γ₀ m
          induction m with
          | zero => intro H'; simp
          | succ m ihm =>
            intro H'
            rw [show Finsupp.single a (m + 1) + γ₀ = (Finsupp.single a m + γ₀) + Finsupp.single a 1 by
                rw [add_right_comm, ← Finsupp.single_add],
              pderivMulti_add_single, ihm, Function.iterate_succ_apply']
        rw [hadd1, ihγ, ← add_assoc, add_comm γ₁ (Finsupp.single a b), add_assoc, hadd1]
    rw [hcomp]

private lemma pderivMulti_lin_pow {n : ℕ} (b : ℕ) (β : Fin n →₀ ℕ) :
    pderivMulti β ((∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i)) ^ b) =
      if (∑ i : Fin n, β i) ≤ b then
        ((b.factorial / (b - ∑ i : Fin n, β i).factorial : ℕ) : ℂ) •
          (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ β i) *
            (∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i)) ^
              (b - ∑ i : Fin n, β i))
      else 0 := by
  set L : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i)
  have hpL : ∀ i : Fin n, MvPolynomial.pderiv (Sum.inl i) L = MvPolynomial.C (zbarVar i) := by
    intro i
    simp only [L, map_sum, pderiv_C_mul, MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : Sum.inl j ≠ (Sum.inl i : Fin n ⊕ Fin n) := fun h => hji (Sum.inl.inj h)
      simp [Pi.single_eq_of_ne hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  induction β using Finsupp.induction with
  | zero =>
    simp [pderivMulti_zero, Nat.div_self (Nat.factorial_pos b)]
  | single_add i k β' hi hk ih =>
    have hstep : ∀ (m : ℕ) (γ : Fin n →₀ ℕ),
        (pderivMulti (γ + Finsupp.single i m) (L ^ b) =
          if (∑ j : Fin n, (γ + Finsupp.single i m) j) ≤ b then
            ((b.factorial / (b - ∑ j : Fin n, (γ + Finsupp.single i m) j).factorial : ℕ) : ℂ) •
              (MvPolynomial.C (∏ j : Fin n, zbarVar j ^ (γ + Finsupp.single i m) j) *
                L ^ (b - ∑ j : Fin n, (γ + Finsupp.single i m) j))
          else 0) →
        pderivMulti (γ + Finsupp.single i (m + 1)) (L ^ b) =
          if (∑ j : Fin n, (γ + Finsupp.single i (m + 1)) j) ≤ b then
            ((b.factorial / (b - ∑ j : Fin n, (γ + Finsupp.single i (m + 1)) j).factorial : ℕ) : ℂ) •
              (MvPolynomial.C (∏ j : Fin n, zbarVar j ^ (γ + Finsupp.single i (m + 1)) j) *
                L ^ (b - ∑ j : Fin n, (γ + Finsupp.single i (m + 1)) j))
          else 0 := by
      intro m γ ihγ
      conv_lhs =>
        rw [show γ + Finsupp.single i (m + 1) = (γ + Finsupp.single i m) + Finsupp.single i 1 by
          rw [add_assoc, ← Finsupp.single_add]]
      rw [pderivMulti_add_single, ihγ]
      set s := ∑ j : Fin n, (γ + Finsupp.single i m) j
      have hs1 : (∑ j : Fin n, (γ + Finsupp.single i (m + 1)) j) = s + 1 := by
        simp only [s, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        omega
      rw [hs1]
      by_cases hle : s + 1 ≤ b
      · rw [if_pos (by omega), if_pos hle]
        rw [← smul_mul_assoc, ← C_smul_eq_smul_C, pderiv_C_mul]
        have hsub : b - s = (b - (s + 1)) + 1 := by omega
        rw [hsub, Derivation.leibniz_pow, hpL i, Nat.add_sub_cancel, smul_eq_mul]
        have hprod : (∏ j : Fin n, zbarVar j ^ (γ + Finsupp.single i (m + 1)) j) =
            (∏ j : Fin n, zbarVar j ^ (γ + Finsupp.single i m) j) * zbarVar i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j => zbarVar j ^ (γ + Finsupp.single i m) j)
              (Finset.mem_univ i)]
          have hi_eq : (γ + Finsupp.single i (m + 1)) i = (γ + Finsupp.single i m) i + 1 := by
            simp [add_assoc]
          rw [hi_eq, pow_succ, mul_right_comm]
          congr 2
          apply Finset.prod_congr rfl
          intro j hj
          have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
          simp [hne]
        have hdiv : (b.factorial / (b - (s + 1)).factorial) =
            (b.factorial / ((b - (s + 1)) + 1).factorial) * (b - (s + 1) + 1) := by
          have hdvd1 : ((b - (s + 1)) + 1).factorial ∣ b.factorial :=
            Nat.factorial_dvd_factorial (by omega)
          have hdvd2 : (b - (s + 1)).factorial ∣ b.factorial :=
            Nat.factorial_dvd_factorial (by omega)
          apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (b - (s + 1)))
          rw [Nat.div_mul_cancel hdvd2, mul_assoc, ← Nat.factorial_succ, Nat.div_mul_cancel hdvd1]
        rw [hprod, hdiv, Nat.cast_mul, map_mul, C_smul_eq_smul_C, smul_mul_assoc,
          ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm, smul_smul]
        apply congrArg (_ • ·)
        have hrearr : ∀ (x₁ x₂ x₃ : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)),
            x₁ * (x₂ * x₃) = (x₁ * x₃) * x₂ := fun x₁ x₂ x₃ => by ac_rfl
        exact hrearr _ _ _
      · by_cases hle0 : s ≤ b
        · rw [if_pos hle0, if_neg hle]
          have hbs : b - s = 0 := by omega
          rw [hbs, pow_zero, mul_one, ← C_smul_eq_smul_C, MvPolynomial.pderiv_C]
        · rw [if_neg hle0, if_neg hle, map_zero]
    rw [add_comm]
    clear hk hi
    induction k with
    | zero => simpa using ih
    | succ k ihk => exact hstep k β' ihk

private lemma pderivMulti_monomial_eq_deg {n : ℕ} {R : Type*} [CommRing R]
    (β δ : Fin n →₀ ℕ) (hdeg : (∑ i : Fin n, β i) = (∑ i : Fin n, δ i)) :
    pderivMulti β (MvPolynomial.monomial (δ.mapDomain Sum.inl) (1 : R)) =
      if β = δ then (∏ i : Fin n, (δ i).factorial) • 1 else 0 := by
  have hgen : ∀ (γ η : Fin n →₀ ℕ),
      pderivMulti γ (MvPolynomial.monomial (η.mapDomain Sum.inl) (1 : R)) =
        if ∀ i : Fin n, γ i ≤ η i then
          (∏ i : Fin n, (η i).factorial / (η i - γ i).factorial) •
            MvPolynomial.monomial ((η - γ).mapDomain Sum.inl) (1 : R)
        else 0 := by
    intro γ η
    induction γ using Finsupp.induction with
    | zero =>
      simp [pderivMulti_zero, Nat.div_self (Nat.factorial_pos _)]
    | single_add i k γ' hi hk ihγ =>
      have hstep : ∀ (m : ℕ),
          (pderivMulti (γ' + Finsupp.single i m) (MvPolynomial.monomial (η.mapDomain Sum.inl) (1 : R)) =
            if ∀ j : Fin n, (γ' + Finsupp.single i m) j ≤ η j then
              (∏ j : Fin n, (η j).factorial / (η j - (γ' + Finsupp.single i m) j).factorial) •
                MvPolynomial.monomial ((η - (γ' + Finsupp.single i m)).mapDomain Sum.inl) (1 : R)
            else 0) →
          pderivMulti (γ' + Finsupp.single i (m + 1)) (MvPolynomial.monomial (η.mapDomain Sum.inl) (1 : R)) =
            if ∀ j : Fin n, (γ' + Finsupp.single i (m + 1)) j ≤ η j then
              (∏ j : Fin n, (η j).factorial / (η j - (γ' + Finsupp.single i (m + 1)) j).factorial) •
                MvPolynomial.monomial ((η - (γ' + Finsupp.single i (m + 1))).mapDomain Sum.inl) (1 : R)
            else 0 := by
        intro m ihm
        conv_lhs =>
          rw [show γ' + Finsupp.single i (m + 1) = (γ' + Finsupp.single i m) + Finsupp.single i 1 by
            rw [add_assoc, ← Finsupp.single_add]]
        rw [pderivMulti_add_single, ihm]
        by_cases hle1 : ∀ j : Fin n, (γ' + Finsupp.single i (m + 1)) j ≤ η j
        · have hle0 : ∀ j : Fin n, (γ' + Finsupp.single i m) j ≤ η j := by
            intro j
            have hj := hle1 j
            by_cases hij : i = j
            · subst hij; simp at hj ⊢; omega
            · simpa [Finsupp.single_apply, hij] using hj
          rw [if_pos hle0, if_pos hle1, map_nsmul, MvPolynomial.pderiv_monomial]
          rw [Finsupp.mapDomain_apply Sum.inl_injective]
          have hsub_map : (η - (γ' + Finsupp.single i m)).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) -
                Finsupp.single (Sum.inl i) 1 =
              (η - (γ' + Finsupp.single i (m + 1))).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) := by
            ext x
            cases x with
            | inl j =>
              rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapDomain_apply Sum.inl_injective,
                Finsupp.mapDomain_apply Sum.inl_injective]
              by_cases hij : i = j
              · subst hij; simp; omega
              · simp [hij]
            | inr j =>
              rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
                Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.single_apply]
              simp
          rw [hsub_map, one_mul,
            show MvPolynomial.monomial ((η - (γ' + Finsupp.single i (m + 1))).mapDomain Sum.inl)
              (((η - (γ' + Finsupp.single i m)) i : ℕ) : R) =
              ((η - (γ' + Finsupp.single i m)) i : ℕ) •
                MvPolynomial.monomial ((η - (γ' + Finsupp.single i (m + 1))).mapDomain Sum.inl) (1 : R) by
              rw [MvPolynomial.smul_monomial, nsmul_eq_mul, mul_one],
            smul_smul]
          congr 1
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ
              (fun j => (η j).factorial / (η j - (γ' + Finsupp.single i (m + 1)) j).factorial)
              (Finset.mem_univ i)]
          have hprod_rest :
              (∏ j ∈ Finset.univ.erase i,
                (η j).factorial / (η j - (γ' + Finsupp.single i m) j).factorial) =
              (∏ j ∈ Finset.univ.erase i,
                (η j).factorial / (η j - (γ' + Finsupp.single i (m + 1)) j).factorial) := by
            apply Finset.prod_congr rfl
            intro j hj
            have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
            simp [hne]
          rw [hprod_rest, mul_right_comm]
          congr 1
          have hi1 : (γ' + Finsupp.single i (m + 1)) i ≤ η i := hle1 i
          have hdiff : η i - (γ' + Finsupp.single i m) i = (η i - (γ' + Finsupp.single i (m + 1)) i) + 1 := by
            simp at hi1 ⊢; omega
          have hdvd1 : (η i - (γ' + Finsupp.single i m) i).factorial ∣ (η i).factorial :=
            Nat.factorial_dvd_factorial (Nat.sub_le _ _)
          have hdvd2 : (η i - (γ' + Finsupp.single i (m + 1)) i).factorial ∣ (η i).factorial :=
            Nat.factorial_dvd_factorial (Nat.sub_le _ _)
          apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (η i - (γ' + Finsupp.single i (m + 1)) i))
          rw [Nat.div_mul_cancel hdvd2, mul_assoc, Finsupp.tsub_apply, mul_comm (η i - (γ' + Finsupp.single i m) i) _]
          have hfac : (η i - (γ' + Finsupp.single i m) i).factorial =
              (η i - (γ' + Finsupp.single i (m + 1)) i).factorial *
                (η i - (γ' + Finsupp.single i m) i) := by
            rw [hdiff, Nat.factorial_succ, mul_comm]
          rw [← hfac, Nat.div_mul_cancel hdvd1]
        · rw [if_neg hle1]
          by_cases hle0 : ∀ j : Fin n, (γ' + Finsupp.single i m) j ≤ η j
          · rw [if_pos hle0, map_nsmul, MvPolynomial.pderiv_monomial,
              Finsupp.mapDomain_apply Sum.inl_injective]
            have hi0 : (η - (γ' + Finsupp.single i m)) i = 0 := by
              by_contra hne
              apply hle1
              intro j
              by_cases hij : i = j
              · subst hij
                have h0 := hle0 i
                simp at h0 hne ⊢
                omega
              · simpa [Finsupp.single_apply, hij] using hle0 j
            rw [hi0, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero, smul_zero]
          · rw [if_neg hle0, map_zero]
      rw [add_comm]
      clear hi hk
      induction k with
      | zero => simpa using ihγ
      | succ k ihk => exact hstep k ihk
  rw [hgen β δ]
  have hiff : (∀ i : Fin n, β i ≤ δ i) ↔ β = δ := by
    constructor
    · intro hle
      ext i
      by_contra hne
      have hlt : β i < δ i := lt_of_le_of_ne (hle i) hne
      have hsum_lt : (∑ j : Fin n, β j) < (∑ j : Fin n, δ j) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    · rintro rfl i; exact le_refl _
  by_cases heq : β = δ
  · rw [if_pos (hiff.mpr heq), if_pos heq, heq]
    simp [MvPolynomial.monomial_zero']
  · rw [if_neg (fun h => heq (hiff.mp h)), if_neg heq]

private noncomputable def inlPart {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (Sum.inl i))

private noncomputable def inrPart {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (Sum.inr i))

private lemma inlPart_apply {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) :
    inlPart m i = m (Sum.inl i) := rfl

private lemma inrPart_apply {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) :
    inrPart m i = m (Sum.inr i) := rfl

private lemma split_monomial {n : ℕ} (m : Fin n ⊕ Fin n →₀ ℕ) :
    m = (inlPart m).mapDomain Sum.inl + (inrPart m).mapDomain Sum.inr := by
  ext x
  cases x with
  | inl i =>
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      add_zero, inlPart_apply]
  | inr i =>
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
      zero_add, inrPart_apply]

private lemma euler_inr {n : ℕ} {j k : ℕ} {Y : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hY : IsBidegree j k Y) :
    (k : ℂ) • Y = ∑ i : Fin n, zbarVar i * MvPolynomial.pderiv (Sum.inr i) Y := by
  ext m
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin n,
      (zbarVar i * MvPolynomial.pderiv (Sum.inr i) Y).coeff m =
        (m (Sum.inr i) : ℂ) * Y.coeff m := by
    intro i
    by_cases h0 : m (Sum.inr i) = 0
    · rw [h0, Nat.cast_zero, zero_mul, zbarVar, MvPolynomial.coeff_X_mul']
      simp [h0]
    · have hsub : (m - Finsupp.single (Sum.inr i) 1) + Finsupp.single (Sum.inr i) 1 = m := by
        ext x
        simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hx : Sum.inr i = x
        · subst hx; simp; omega
        · simp [hx]
      conv_lhs => rw [← hsub]
      rw [add_comm, zbarVar, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_pderiv, hsub]
      have hval : ((m - Finsupp.single (Sum.inr i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr i) + 1 = m (Sum.inr i) := by
        simp; omega
      rw [← Nat.cast_add_one, hval, mul_comm]
  simp_rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum]
  by_cases hm : m ∈ Y.support
  · rw [(hY m hm).2]
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, mul_zero]

private lemma isComplexHarmonic_pderiv_inr {n : ℕ} {j k : ℕ}
    {Y : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hY : IsComplexHarmonic j (k + 1) Y) (i : Fin n) :
    IsComplexHarmonic j k (MvPolynomial.pderiv (Sum.inr i) Y) := by
  constructor
  · intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hmem : m + Finsupp.single (Sum.inr i) 1 ∈ Y.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0; exact hm (by rw [h0, zero_mul])
    have hb := hY.1 _ hmem
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
      add_zero, Sum.inr.injEq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ] at hb
    exact ⟨hb.1, by omega⟩
  · unfold complexLaplacian
    have hcomm : ∀ l : Fin n,
        MvPolynomial.pderiv (Sum.inl l) (MvPolynomial.pderiv (Sum.inr l) (MvPolynomial.pderiv (Sum.inr i) Y)) =
        MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.pderiv (Sum.inl l) (MvPolynomial.pderiv (Sum.inr l) Y)) := by
      intro l
      rw [pderiv_comm (Sum.inr l) (Sum.inr i), pderiv_comm (Sum.inl l) (Sum.inr i)]
    simp_rw [hcomm, ← map_sum]
    change MvPolynomial.pderiv (Sum.inr i) (complexLaplacian Y) = 0
    rw [hY.2, map_zero]

private noncomputable def applyBarDeriv {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ m ∈ Y.support, Y.coeff m •
    pderivMulti (inrPart m) (F * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1)

private noncomputable def applyBarDerivSplit {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    MvPolynomial (Fin n ⊕ Fin n) R :=
  ∑ m ∈ Y.support, Y.coeff m •
    (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1 * pderivMulti (inrPart m) F)

private lemma applyBarDeriv_eq_sum_of_subset {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R)
    (s : Finset (Fin n ⊕ Fin n →₀ ℕ)) (hs : Y.support ⊆ s) :
    applyBarDeriv Y F = ∑ m ∈ s, Y.coeff m •
      pderivMulti (inrPart m) (F * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1) := by
  unfold applyBarDeriv
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]

private lemma applyBarDerivSplit_eq_sum_of_subset {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R)
    (s : Finset (Fin n ⊕ Fin n →₀ ℕ)) (hs : Y.support ⊆ s) :
    applyBarDerivSplit Y F = ∑ m ∈ s, Y.coeff m •
      (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1 * pderivMulti (inrPart m) F) := by
  unfold applyBarDerivSplit
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_smul]

private lemma applyBarDeriv_add {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (Y₁ Y₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDeriv (Y₁ + Y₂) F = applyBarDeriv Y₁ F + applyBarDeriv Y₂ F := by
  classical
  let s := Y₁.support ∪ Y₂.support
  rw [applyBarDeriv_eq_sum_of_subset (Y₁ + Y₂) F s MvPolynomial.support_add,
    applyBarDeriv_eq_sum_of_subset Y₁ F s Finset.subset_union_left,
    applyBarDeriv_eq_sum_of_subset Y₂ F s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

private lemma applyBarDeriv_smul {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (c : ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDeriv (c • Y) F = c • applyBarDeriv Y F := by
  rw [applyBarDeriv_eq_sum_of_subset (c • Y) F Y.support MvPolynomial.support_smul,
    applyBarDeriv, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma applyBarDeriv_sum {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDeriv (∑ i ∈ s, f i) F = ∑ i ∈ s, applyBarDeriv (f i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyBarDeriv]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, applyBarDeriv_add, ih]

private lemma applyBarDerivSplit_add {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (Y₁ Y₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDerivSplit (Y₁ + Y₂) F = applyBarDerivSplit Y₁ F + applyBarDerivSplit Y₂ F := by
  classical
  let s := Y₁.support ∪ Y₂.support
  rw [applyBarDerivSplit_eq_sum_of_subset (Y₁ + Y₂) F s MvPolynomial.support_add,
    applyBarDerivSplit_eq_sum_of_subset Y₁ F s Finset.subset_union_left,
    applyBarDerivSplit_eq_sum_of_subset Y₂ F s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, add_smul]

private lemma applyBarDerivSplit_smul {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (c : ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDerivSplit (c • Y) F = c • applyBarDerivSplit Y F := by
  rw [applyBarDerivSplit_eq_sum_of_subset (c • Y) F Y.support MvPolynomial.support_smul,
    applyBarDerivSplit, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma applyBarDerivSplit_sum {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDerivSplit (∑ i ∈ s, f i) F = ∑ i ∈ s, applyBarDerivSplit (f i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [applyBarDerivSplit]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, applyBarDerivSplit_add, ih]

private lemma applyBarDeriv_monomial {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (m : Fin n ⊕ Fin n →₀ ℕ) (c : ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDeriv (MvPolynomial.monomial m c) F =
      c • pderivMulti (inrPart m) (F * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1) := by
  by_cases hc : c = 0
  · subst hc; simp [applyBarDeriv]
  · unfold applyBarDeriv
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma applyBarDerivSplit_monomial {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (m : Fin n ⊕ Fin n →₀ ℕ) (c : ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDerivSplit (MvPolynomial.monomial m c) F =
      c • (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1 * pderivMulti (inrPart m) F) := by
  by_cases hc : c = 0
  · subst hc; simp [applyBarDerivSplit]
  · unfold applyBarDerivSplit
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma applyBarDeriv_zbarVar_mul {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (i : Fin n) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    applyBarDeriv (zbarVar i * Y) F = MvPolynomial.pderiv (Sum.inl i) (applyBarDeriv Y F) := by
  rw [Y.as_sum, Finset.mul_sum, applyBarDeriv_sum, applyBarDeriv_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hmul : zbarVar i * MvPolynomial.monomial m (Y.coeff m) =
      MvPolynomial.monomial (m + Finsupp.single (Sum.inr i) 1) (Y.coeff m) := by
    simp only [zbarVar, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
  rw [hmul, applyBarDeriv_monomial, applyBarDeriv_monomial]
  have hinl : inlPart (m + Finsupp.single (Sum.inr i) 1) = inlPart m := by
    ext j; simp [inlPart_apply]
  have hinr : inrPart (m + Finsupp.single (Sum.inr i) 1) = inrPart m + Finsupp.single i 1 := by
    ext j; simp [inrPart_apply, Finsupp.single_apply]
  rw [hinl, hinr, pderivMulti_add_single]
  rw [pderiv_smul_alg]

private lemma pderiv_applyBarDerivSplit {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (i : Fin n) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R) :
    MvPolynomial.pderiv (Sum.inl i) (applyBarDerivSplit Y F) =
      applyBarDerivSplit (MvPolynomial.pderiv (Sum.inl i) Y) F +
      applyBarDerivSplit (zbarVar i * Y) F := by
  rw [Y.as_sum, map_sum, Finset.mul_sum, applyBarDerivSplit_sum, applyBarDerivSplit_sum,
    applyBarDerivSplit_sum, map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [applyBarDerivSplit_monomial, MvPolynomial.pderiv_monomial, applyBarDerivSplit_monomial]
  have hmul : zbarVar i * MvPolynomial.monomial m (Y.coeff m) =
      MvPolynomial.monomial (m + Finsupp.single (Sum.inr i) 1) (Y.coeff m) := by
    simp only [zbarVar, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm]
  rw [hmul, applyBarDerivSplit_monomial]
  have hinl_r : inlPart (m + Finsupp.single (Sum.inr i) 1) = inlPart m := by
    ext j; simp [inlPart_apply]
  have hinr_r : inrPart (m + Finsupp.single (Sum.inr i) 1) = inrPart m + Finsupp.single i 1 := by
    ext j; simp [inrPart_apply, Finsupp.single_apply]
  have hinr_l : inrPart (m - Finsupp.single (Sum.inl i) 1) = inrPart m := by
    ext j; simp [inrPart_apply]
  have hinl_l : (inlPart (m - Finsupp.single (Sum.inl i) 1)).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) =
      (inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) - Finsupp.single (Sum.inl i) 1 := by
    ext x
    cases x with
    | inl j =>
      rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_apply Sum.inl_injective, inlPart_apply, inlPart_apply,
        Finsupp.coe_tsub, Pi.sub_apply]
    | inr j =>
      rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.single_apply]
      simp
  rw [hinl_r, hinr_r, hinr_l, hinl_l, pderivMulti_add_single]
  rw [show MvPolynomial.pderiv (Sum.inl i)
      (Y.coeff m • (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1 * pderivMulti (inrPart m) F)) =
      Y.coeff m • MvPolynomial.pderiv (Sum.inl i)
        (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1 * pderivMulti (inrPart m) F) by
      rw [pderiv_smul_alg]]
  rw [Derivation.leibniz, smul_add, MvPolynomial.pderiv_monomial,
    Finsupp.mapDomain_apply Sum.inl_injective, inlPart_apply, one_mul, add_comm]
  congr 1
  rw [smul_eq_mul, mul_comm (pderivMulti (inrPart m) F),
    show MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl - Finsupp.single (Sum.inl i) 1)
      ((m (Sum.inl i) : ℕ) : R) =
      (m (Sum.inl i) : ℕ) • MvPolynomial.monomial
        ((inlPart m).mapDomain Sum.inl - Finsupp.single (Sum.inl i) 1) (1 : R) by
      rw [MvPolynomial.smul_monomial, nsmul_eq_mul, mul_one],
    smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (Y.coeff m) _]

private lemma applyBarDeriv_eq_of_harmonic {n : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R] :
    ∀ (k j : ℕ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (F : MvPolynomial (Fin n ⊕ Fin n) R),
      IsComplexHarmonic j k Y → applyBarDeriv Y F = applyBarDerivSplit Y F := by
  intro k
  induction k with
  | zero =>
    intro j Y F hY
    unfold applyBarDeriv applyBarDerivSplit
    apply Finset.sum_congr rfl
    intro m hm
    have hm_inr : inrPart m = 0 := by
      ext i
      have hsum : (∑ l : Fin n, m (Sum.inr l)) = 0 := (hY.1 m hm).2
      have hle : m (Sum.inr i) ≤ ∑ l : Fin n, m (Sum.inr l) :=
        Finset.single_le_sum (f := fun l => m (Sum.inr l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp [inrPart_apply]; omega
    rw [hm_inr, pderivMulti_zero, pderivMulti_zero, mul_comm]
  | succ k ih =>
    intro j Y F hY
    have heuler := euler_inr hY.1
    have hL : ((k + 1 : ℕ) : ℂ) • applyBarDeriv Y F =
        ∑ i : Fin n, MvPolynomial.pderiv (Sum.inl i)
          (applyBarDeriv (MvPolynomial.pderiv (Sum.inr i) Y) F) := by
      rw [← applyBarDeriv_smul, heuler, applyBarDeriv_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact applyBarDeriv_zbarVar_mul i _ F
    have hR : ∑ i : Fin n, MvPolynomial.pderiv (Sum.inl i)
          (applyBarDerivSplit (MvPolynomial.pderiv (Sum.inr i) Y) F) =
        ((k + 1 : ℕ) : ℂ) • applyBarDerivSplit Y F := by
      simp_rw [pderiv_applyBarDerivSplit, Finset.sum_add_distrib, ← applyBarDerivSplit_sum]
      have hlap : (∑ i : Fin n, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr i) Y)) = 0 :=
        hY.2
      rw [hlap, show applyBarDerivSplit (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) F = 0 by
          simp [applyBarDerivSplit],
        zero_add, ← heuler, applyBarDerivSplit_smul]
    have heq_smul : ((k + 1 : ℕ) : ℂ) • applyBarDeriv Y F = ((k + 1 : ℕ) : ℂ) • applyBarDerivSplit Y F := by
      rw [hL, ← hR]
      apply Finset.sum_congr rfl
      intro i _
      rw [ih j _ F (isComplexHarmonic_pderiv_inr hY i)]
    have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hinv := congrArg (fun x => (((k + 1 : ℕ) : ℂ)⁻¹) • x) heq_smul
    simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
    exact hinv

private lemma dirDeriv_iter_eval_homog {n : ℕ} (a : ℕ)
    (H : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ))
    (hH : IsInlHomog a H) :
    ((dirDeriv (zVar (n := n)))^[a] H).coeff 0 =
      ((a.factorial : ℕ) : ℂ) •
        MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ => 0)) H := by
  induction a generalizing H with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, one_smul]
    rw [H.as_sum, map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : m = 0 := by
      ext x
      cases x with
      | inl i =>
        have hle : m (Sum.inl i) ≤ ∑ l : Fin n, m (Sum.inl l) :=
          Finset.single_le_sum (f := fun l => m (Sum.inl l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        have h0 := hH.2 m hm
        rw [h0] at hle
        simpa using Nat.eq_zero_of_le_zero hle
      | inr i => exact hH.1 m hm i
    subst hm0
    simp
  | succ a ih =>
    have hD : IsInlHomog a (dirDeriv (zVar (n := n)) H) := by
      constructor
      · unfold dirDeriv
        apply isPureInl_sum
        intro i _
        apply isPureInl_mul (isPureInl_C _)
        intro m hm j
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
        have hmem : m + Finsupp.single (Sum.inl i) 1 ∈ H.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; exact hm (by rw [h0, zero_mul])
        have hj := hH.1 _ hmem j
        simpa [Finsupp.single_apply] using hj
      · intro m hm
        unfold dirDeriv at hm
        rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, _, hmi⟩
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmi) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        have hm10 : m₁ = 0 := mem_support_C hm₁
        subst hm10
        rw [zero_add]
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm₂
        have hmem : m₂ + Finsupp.single (Sum.inl i) 1 ∈ H.support := by
          rw [MvPolynomial.mem_support_iff]
          intro h0; exact hm₂ (by rw [h0, zero_mul])
        have hdeg := hH.2 _ hmem
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
          Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdeg
        omega
    rw [Function.iterate_succ_apply, ih _ hD]
    have heuler_eval :
        MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ => 0)) (dirDeriv (zVar (n := n)) H) =
        ((a + 1 : ℕ) : ℂ) • MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ => 0)) H := by
      rw [H.as_sum]
      simp only [dirDeriv, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hterm : ∀ i : Fin n,
          MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ => 0))
            (MvPolynomial.C (zVar i) * MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.monomial m (H.coeff m))) =
          ((m (Sum.inl i) : ℕ) : ℂ) •
            MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ => 0)) (MvPolynomial.monomial m (H.coeff m)) := by
        intro i
        rw [MvPolynomial.pderiv_monomial, map_mul, MvPolynomial.aeval_C,
          MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
        by_cases h0 : m (Sum.inl i) = 0
        · simp [h0]
        · have hprod : zVar i * (m - Finsupp.single (Sum.inl i) 1).prod
              (fun x k => Sum.elim (zVar (n := n)) (fun _ => 0) x ^ k) =
            m.prod (fun x k => Sum.elim (zVar (n := n)) (fun _ => 0) x ^ k) := by
            have hadd : (m - Finsupp.single (Sum.inl i) 1) + Finsupp.single (Sum.inl i) 1 = m := by
              ext x
              simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply]
              by_cases hx : Sum.inl i = x
              · subst hx; simp; omega
              · simp [hx]
            conv_rhs => rw [← hadd]
            rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (h := fun x k => Sum.elim (zVar (n := n)) (fun _ => 0) x ^ k) (pow_zero _),
              pow_one, Sum.elim_inl, mul_comm]
          rw [← hprod]
          simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, map_natCast]
          ac_rfl
      simp_rw [hterm, ← Finset.sum_smul, ← Nat.cast_sum, hH.2 m hm]
    rw [heuler_eval, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm (a.factorial : ℂ) _]

private lemma funkHeckeMonom_of_harmonic {n : ℕ} (j k a b : ℕ)
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (hY : IsComplexHarmonic j k Y) :
    funkHeckeMonom a b Y =
      if a + k = b + j ∧ j ≤ a then
        funkHeckeMonomEig n j k a b • (normSqPoly n ^ (a - j) * Y)
      else 0 := by
  unfold funkHeckeMonom
  dsimp only
  set Lz : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    ∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i)
  set Lzb : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    ∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i)
  by_cases hdeg : a + k = b + j
  · have hsum_Y :
        Lz ^ a * Lzb ^ b * MvPolynomial.map MvPolynomial.C Y =
        ∑ m ∈ Y.support, Y.coeff m •
          ((Lzb ^ b * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1) *
           (MvPolynomial.monomial ((inrPart m).mapDomain Sum.inr) 1 * Lz ^ a)) := by
      conv_lhs => rw [Y.as_sum]
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [MvPolynomial.map_monomial]
      have hsplit : (MvPolynomial.monomial m (MvPolynomial.C (Y.coeff m)) :
            MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) =
          Y.coeff m • (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1 *
            MvPolynomial.monomial ((inrPart m).mapDomain Sum.inr) 1) := by
        rw [MvPolynomial.monomial_mul, mul_one, ← split_monomial m, MvPolynomial.smul_monomial,
          Algebra.smul_def, MvPolynomial.C_eq_algebraMap, mul_one]
      rw [hsplit, mul_smul_comm]
      apply congrArg (Y.coeff m • ·)
      have hrearr : ∀ (x₁ x₂ x₃ x₄ : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)),
          x₁ * x₂ * (x₃ * x₄) = (x₂ * x₃) * (x₄ * x₁) := fun x₁ x₂ x₃ x₄ => by ac_rfl
      exact hrearr (Lz ^ a) (Lzb ^ b) _ _
    rw [hsum_Y, sphereIntPoly_sum]
    have hterm : ∀ m ∈ Y.support,
        sphereIntPoly (Y.coeff m •
          ((Lzb ^ b * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1) *
           (MvPolynomial.monomial ((inrPart m).mapDomain Sum.inr) 1 * Lz ^ a))) =
        (((n - 1).factorial : ℂ) / (((n - 1 + (a + k)).factorial : ℂ))) •
          pairInlInr
            (Y.coeff m • pderivMulti (inrPart m)
              (Lzb ^ b * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1))
            (Lz ^ a) := by
      intro m hm
      have hb_m := hY.1 m hm
      have hF : IsInlHomog (b + j) (Lzb ^ b * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1) := by
        have h1 := isInlHomog_lin_pow (zbarVar (n := n)) b
        have h2 : IsInlHomog j (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl)
            (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ)) := by
          refine ⟨?_, ?_⟩
          · intro m' hm' i
            have heq : m' = (inlPart m).mapDomain Sum.inl :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
            rw [heq, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          · intro m' hm'
            have heq : m' = (inlPart m).mapDomain Sum.inl :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
            rw [heq]
            simp_rw [Finsupp.mapDomain_apply Sum.inl_injective, inlPart_apply]
            exact hb_m.1
        refine ⟨isPureInl_mul h1.1 h2.1, ?_⟩
        intro m' hm'
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm') with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        rw [h1.2 m₁ hm₁, h2.2 m₂ hm₂]
      have hG : IsInrHomog (a + k) (MvPolynomial.monomial ((inrPart m).mapDomain Sum.inr) 1 * Lz ^ a) := by
        have h1 := isInrHomog_lin_pow (zVar (n := n)) a
        have h2 : IsInrHomog k (MvPolynomial.monomial ((inrPart m).mapDomain Sum.inr)
            (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ)) := by
          refine ⟨?_, ?_⟩
          · intro m' hm' i
            have heq : m' = (inrPart m).mapDomain Sum.inr :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
            rw [heq, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          · intro m' hm'
            have heq : m' = (inrPart m).mapDomain Sum.inr :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
            rw [heq]
            simp_rw [Finsupp.mapDomain_apply Sum.inr_injective, inrPart_apply]
            exact hb_m.2
        refine ⟨isPureInr_mul h2.1 h1.1, ?_⟩
        intro m' hm'
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm') with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        rw [h2.2 m₁ hm₁, h1.2 m₂ hm₂, add_comm]
      rw [sphereIntPoly_smul, sphereIntPoly_mul_eq_pairInlInr (hdeg ▸ hF) hG,
        pairInlInr_monomial_inr_mul, smul_comm]
      congr 1
      conv_lhs => unfold pairInlInr
      rw [pairInlInr_eq_sum_of_subset
        (Y.coeff m • pderivMulti (inrPart m) (Lzb ^ b * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1))
        (Lz ^ a)
        (pderivMulti (inrPart m) (Lzb ^ b * MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1)).support
        MvPolynomial.support_smul, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro m' _
      rw [MvPolynomial.coeff_smul, smul_mul_assoc, smul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← pairInlInr_sum_left]
    change (((n - 1).factorial : ℂ) / (((n - 1 + (a + k)).factorial : ℂ))) •
      pairInlInr (applyBarDeriv Y (Lzb ^ b)) (Lz ^ a) = _
    rw [applyBarDeriv_eq_of_harmonic k j Y (Lzb ^ b) hY]
    by_cases hja : j ≤ a
    · have hkb : k ≤ b := by omega
      have hab : b - k = a - j := by omega
      rw [if_pos ⟨hdeg, hja⟩]
      have hsplit_eq :
          applyBarDerivSplit Y (Lzb ^ b) =
          ((b.factorial / (b - k).factorial : ℕ) : ℂ) •
            (Lzb ^ (a - j) *
              ∑ m ∈ Y.support, Y.coeff m •
                (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ inrPart m i) *
                  MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1)) := by
        unfold applyBarDerivSplit
        rw [Finset.mul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        have hsum_inr : (∑ i : Fin n, inrPart m i) = k := (hY.1 m hm).2
        rw [pderivMulti_lin_pow, hsum_inr, if_pos hkb, hab, mul_smul_comm, smul_comm]
        rw [mul_smul_comm]
        apply congrArg (_ • ·)
        apply congrArg (Y.coeff m • ·)
        have hrearr : ∀ (x₁ x₂ x₃ : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)),
            x₁ * (x₂ * x₃) = x₃ * (x₂ * x₁) := fun x₁ x₂ x₃ => by ac_rfl
        exact hrearr _ _ (Lzb ^ (a - j))
      rw [hsplit_eq, pairInlInr_lin_pow]
      set H : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
        Lzb ^ (a - j) *
          ∑ m ∈ Y.support, Y.coeff m •
            (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ inrPart m i) *
              MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1)
      have hH_homog : IsInlHomog a H := by
        have h1 := isInlHomog_lin_pow (zbarVar (n := n)) (a - j)
        have h2 : IsInlHomog j (∑ m ∈ Y.support, Y.coeff m •
            (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ inrPart m i) *
              MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1)) := by
          refine ⟨isPureInl_sum _ _ (fun m _ => ?_), ?_⟩
          · intro m' hm' i
            have hm'' := MvPolynomial.support_smul hm'
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm'') with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
            have h10 : m₁ = 0 := mem_support_C hm₁
            have h2e : m₂ = (inlPart m).mapDomain Sum.inl :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
            rw [h10, zero_add, h2e, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          · intro m' hm'
            rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm') with ⟨m, hm, hm''⟩
            have hm3 := MvPolynomial.support_smul hm''
            rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm3) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
            have h10 : m₁ = 0 := mem_support_C hm₁
            have h2e : m₂ = (inlPart m).mapDomain Sum.inl :=
              Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)
            rw [h10, zero_add, h2e]
            simp_rw [Finsupp.mapDomain_apply Sum.inl_injective, inlPart_apply]
            exact (hY.1 m hm).1
        refine ⟨isPureInl_mul h1.1 h2.1, ?_⟩
        intro m' hm'
        rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm') with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        rw [h1.2 m₁ hm₁, h2.2 m₂ hm₂]; omega
      have hsmul_iter : ∀ (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)),
          (dirDeriv (zVar (n := n)))^[a] (c • P) = c • (dirDeriv (zVar (n := n)))^[a] P := by
        intro c P
        have h1 : c • P = MvPolynomial.C (MvPolynomial.C c) * P := by
          rw [Algebra.smul_def]; rfl
        have h2 : c • (dirDeriv (zVar (n := n)))^[a] P =
            MvPolynomial.C (MvPolynomial.C c) * (dirDeriv (zVar (n := n)))^[a] P := by
          rw [Algebra.smul_def]; rfl
        rw [h1, h2, dirDeriv_iter_C_mul]
      rw [hsmul_iter, MvPolynomial.coeff_smul, dirDeriv_iter_eval_homog a H hH_homog]
      have heval_H :
          MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ => 0)) H =
          normSqPoly n ^ (a - j) * Y := by
        simp only [H, Lzb, map_mul, map_pow, map_sum, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Sum.elim_inl, Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        · unfold normSqPoly
          congr 1
          apply Finset.sum_congr rfl
          intro i _; exact mul_comm _ _
        · conv_rhs => rw [Y.as_sum]
          apply Finset.sum_congr rfl
          intro m _
          have hsm_ev : MvPolynomial.aeval (Sum.elim (zVar (n := n)) (fun _ : Fin n => (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ)))
              (Y.coeff m • (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ inrPart m i) *
                MvPolynomial.monomial ((inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n)) 1)) =
              Y.coeff m • ((∏ i : Fin n, zbarVar i ^ inrPart m i) *
                (Finsupp.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) (inlPart m)).prod
                  (fun x k => Sum.elim (zVar (n := n)) (fun _ : Fin n => (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ)) x ^ k)) := by
            rw [show Y.coeff m • (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ inrPart m i) *
                MvPolynomial.monomial ((inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n)) 1) =
                MvPolynomial.C (MvPolynomial.C (Y.coeff m)) *
                  (MvPolynomial.C (∏ i : Fin n, zbarVar i ^ inrPart m i) *
                    MvPolynomial.monomial ((inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n)) 1) by
                rw [Algebra.smul_def]; rfl]
            rw [map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
              MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
              RingHom.id_apply, RingHom.id_apply, one_mul, Algebra.smul_def]
            rfl
          rw [hsm_ev]
          have hprod_eq : (∏ i : Fin n, zbarVar i ^ inrPart m i) *
              (Finsupp.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) (inlPart m)).prod
                (fun x k => Sum.elim (zVar (n := n)) (fun _ : Fin n => (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ)) x ^ k) =
              MvPolynomial.monomial m 1 := by
            rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
            simp only [Sum.elim_inl]
            rw [show (inlPart m).prod (fun i k => zVar i ^ k) = ∏ i : Fin n, zVar i ^ inlPart m i by
                rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]]
            simp only [zVar, zbarVar, MvPolynomial.X, MvPolynomial.monomial_pow, one_pow,
              prod_monomial, Finset.prod_const_one, MvPolynomial.monomial_mul, mul_one]
            apply congrArg (fun s => MvPolynomial.monomial s (1 : ℂ))
            ext x
            cases x with
            | inl i => simp [inlPart_apply, Finsupp.single_apply]
            | inr i => simp [inrPart_apply, Finsupp.single_apply]
          rw [hprod_eq, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [heval_H, smul_smul, smul_smul]
      congr 1
      unfold funkHeckeMonomEig
      rw [if_pos ⟨hdeg, hja⟩, ← hab]
      have hdvd : (b - k).factorial ∣ b.factorial := Nat.factorial_dvd_factorial (Nat.sub_le b k)
      have hfac_ne : (((b - k).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hdiv_cast : ((b.factorial / (b - k).factorial : ℕ) : ℂ) =
          (b.factorial : ℂ) / ((b - k).factorial : ℂ) := by
        apply eq_div_of_mul_eq hfac_ne
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      rw [hdiv_cast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, add_assoc]
      rw [div_mul_div_comm, div_mul_eq_mul_div]
      congr 1 <;> ac_rfl
    · have hkb : ¬ k ≤ b := by omega
      rw [if_neg (fun h => hja h.2)]
      have h0 : applyBarDerivSplit Y (Lzb ^ b) = 0 := by
        unfold applyBarDerivSplit
        apply Finset.sum_eq_zero
        intro m hm
        have hsum_inr : (∑ i : Fin n, inrPart m i) = k := (hY.1 m hm).2
        rw [pderivMulti_lin_pow, hsum_inr, if_neg hkb, mul_zero, smul_zero]
      rw [h0, pairInlInr_zero_left, smul_zero]
  · rw [if_neg (fun h => hdeg h.1)]
    have hsupport : ∀ m ∈ (Lz ^ a * Lzb ^ b * MvPolynomial.map MvPolynomial.C Y).support,
        (∑ i : Fin n, m (Sum.inl i)) ≠ (∑ i : Fin n, m (Sum.inr i)) := by
      intro m hm
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm₁) with ⟨mₐ, hmₐ, m_b, hm_b, rfl⟩
      have ha_h := isInrHomog_lin_pow (zVar (n := n)) a
      have hb_h := isInlHomog_lin_pow (zbarVar (n := n)) b
      have hm₂_Y : m₂ ∈ Y.support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map] at hm₂
        rw [MvPolynomial.mem_support_iff]
        intro h0; exact hm₂ (by rw [h0, map_zero])
      have hY_m₂ := hY.1 m₂ hm₂_Y
      have ha_inl : (∑ i : Fin n, mₐ (Sum.inl i)) = 0 :=
        Finset.sum_eq_zero (fun i _ => ha_h.1 mₐ hmₐ i)
      have hb_inr : (∑ i : Fin n, m_b (Sum.inr i)) = 0 :=
        Finset.sum_eq_zero (fun i _ => hb_h.1 m_b hm_b i)
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, ha_inl, hb_inr,
        ha_h.2 mₐ hmₐ, hb_h.2 m_b hm_b, hY_m₂.1, hY_m₂.2, zero_add, add_zero]
      omega
    rw [sphereIntPoly_eq_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have hnd : ¬ ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) :=
      fun hd => hsupport m hm (Finset.sum_congr rfl (fun i _ => hd i))
    simp [sphWeight, hnd]

/-! ### 5. Fischer Inner Product, Mutual Orthogonality, and Diagonalization -/

private noncomputable def fischerInner {n : ℕ}
    (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  ∑ m ∈ P.support,
    (∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℂ)) *
      P.coeff m * starRingEnd ℂ (Q.coeff m)

private lemma fischerInner_eq_sum_of_subset {n : ℕ}
    (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) (s : Finset (Fin n ⊕ Fin n →₀ ℕ))
    (hs : P.support ⊆ s) :
    fischerInner P Q =
      ∑ m ∈ s,
        (∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℂ)) *
          P.coeff m * starRingEnd ℂ (Q.coeff m) := by
  unfold fischerInner
  refine Finset.sum_subset hs ?_
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, zero_mul]

private lemma fischerInner_add_right {n : ℕ}
    (P Q₁ Q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P (Q₁ + Q₂) = fischerInner P Q₁ + fischerInner P Q₂ := by
  unfold fischerInner
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.coeff_add, map_add, mul_add]

private lemma fischerInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) (g : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P (∑ i ∈ s, g i) = ∑ i ∈ s, fischerInner P (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischerInner]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fischerInner_add_right, ih]

private lemma fischerInner_monomial_right {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (m : Fin n ⊕ Fin n →₀ ℕ) (c : ℂ) :
    fischerInner P (MvPolynomial.monomial m c) =
      (∏ i : Fin n, (((m (Sum.inl i)).factorial * (m (Sum.inr i)).factorial : ℕ) : ℂ)) *
        P.coeff m * starRingEnd ℂ c := by
  classical
  rw [fischerInner_eq_sum_of_subset P (MvPolynomial.monomial m c) (insert m P.support)
    (Finset.subset_insert _ _)]
  rw [Finset.sum_eq_single m]
  · simp [MvPolynomial.coeff_monomial]
  · intro m' _ hne
    simp [MvPolynomial.coeff_monomial, Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_insert_self _ _) hm

private lemma fischerInner_normSqPoly_mul_right {n : ℕ}
    (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    fischerInner P (normSqPoly n * Q) = fischerInner (complexLaplacian P) Q := by
  rw [Q.as_sum, Finset.mul_sum, fischerInner_sum_right, fischerInner_sum_right]
  apply Finset.sum_congr rfl
  intro m _
  rw [normSqPoly, Finset.sum_mul, fischerInner_sum_right, fischerInner_monomial_right,
    complexLaplacian, MvPolynomial.coeff_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hmul : zVar i * zbarVar i * MvPolynomial.monomial m (Q.coeff m) =
      MvPolynomial.monomial (m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)
        (Q.coeff m) := by
    simp only [zVar, zbarVar, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    congr 1; ac_rfl
  rw [hmul, fischerInner_monomial_right, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
  have hadd_comm : m + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 =
      m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1 := by
    ac_rfl
  rw [hadd_comm]
  have hval1 : ((m + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr i) = m (Sum.inr i) := by
    simp
  rw [hval1]
  have hprod :
      (∏ j : Fin n,
        (((((m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial *
          (((m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr j)).factorial : ℕ) : ℂ)) =
      (((m (Sum.inl i) + 1) * (m (Sum.inr i) + 1) : ℕ) : ℂ) *
        ∏ j : Fin n, (((m (Sum.inl j)).factorial * (m (Sum.inr j)).factorial : ℕ) : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ
        (fun j => (((m (Sum.inl j)).factorial * (m (Sum.inr j)).factorial : ℕ) : ℂ))
        (Finset.mem_univ i)]
    have hi1 : ((m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl i) =
        m (Sum.inl i) + 1 := by simp
    have hi2 : ((m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr i) =
        m (Sum.inr i) + 1 := by simp
    rw [hi1, hi2, Nat.factorial_succ, Nat.factorial_succ]
    have hrest :
        (∏ j ∈ Finset.univ.erase i,
          (((((m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inl j)).factorial *
            (((m + Finsupp.single (Sum.inr i) 1 + Finsupp.single (Sum.inl i) 1) : Fin n ⊕ Fin n →₀ ℕ) (Sum.inr j)).factorial : ℕ) : ℂ)) =
        (∏ j ∈ Finset.univ.erase i,
          (((m (Sum.inl j)).factorial * (m (Sum.inr j)).factorial : ℕ) : ℂ)) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [hne]
    rw [hrest]
    simp only [Nat.cast_mul]
    ac_rfl
  rw [hprod]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ac_rfl

private lemma sphereInner_eq_fischerInner_of_harmonic {n : ℕ} {j k : ℕ}
    {Y P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hY : IsComplexHarmonic j k Y) (hP : IsBidegree j k P) :
    sphereInner Y P =
      (((n - 1).factorial : ℂ) / (((n - 1 + j + k).factorial : ℂ))) * fischerInner Y P := by
  rw [P.as_sum, fischerInner_sum_right]
  unfold sphereInner
  have hpc : polyConj (∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m)) =
      ∑ m ∈ P.support, starRingEnd ℂ (P.coeff m) •
        MvPolynomial.monomial (m.mapDomain Sum.swap) 1 := by
    unfold polyConj
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.map_monomial, MvPolynomial.rename_monomial, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [hpc, Finset.mul_sum, sphereInt_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m₀ hm₀
  rw [mul_smul_comm, sphereInt_smul, fischerInner_monomial_right]
  have hm₀_deg := hP m₀ hm₀
  have hsplit_m₀ : m₀.mapDomain Sum.swap =
      (inrPart m₀).mapDomain Sum.inl + (inlPart m₀).mapDomain Sum.inr := by
    ext x
    cases x with
    | inl i =>
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hnot : (Finsupp.mapDomain Sum.inr (inlPart m₀)) (Sum.inl i) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      rw [Finsupp.mapDomain_apply Sum.inl_injective, hnot, add_zero, inrPart_apply]
      have := Finsupp.mapDomain_apply sum_swap_injective m₀ (Sum.inr i)
      simpa [Sum.swap] using this
    | inr i =>
      simp only [Finsupp.coe_add, Pi.add_apply]
      have hnot : (Finsupp.mapDomain Sum.inl (inrPart m₀)) (Sum.inr i) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      rw [Finsupp.mapDomain_apply Sum.inr_injective, hnot, zero_add, inlPart_apply]
      have := Finsupp.mapDomain_apply sum_swap_injective m₀ (Sum.inl i)
      simpa [Sum.swap] using this
  have hInt :
      sphereInt (Y * MvPolynomial.monomial (m₀.mapDomain Sum.swap) 1) =
      (((n - 1).factorial : ℂ) / (((n - 1 + j + k).factorial : ℂ))) *
        ((∏ i : Fin n, (((m₀ (Sum.inl i)).factorial * (m₀ (Sum.inr i)).factorial : ℕ) : ℂ)) *
          Y.coeff m₀) := by
    have hcoeff_bridge :
        sphereInt (Y * MvPolynomial.monomial (m₀.mapDomain Sum.swap) 1) =
        (((n - 1).factorial : ℂ) / (((n - 1 + j + k).factorial : ℂ))) *
          pairInlInr
            (applyBarDeriv Y (MvPolynomial.monomial ((inrPart m₀).mapDomain Sum.inl) (1 : ℂ)))
            (MvPolynomial.monomial ((inlPart m₀).mapDomain Sum.inr) (1 : ℂ)) := by
      conv_lhs => rw [Y.as_sum]
      rw [Finset.sum_mul, sphereInt_sum]
      unfold applyBarDeriv
      rw [pairInlInr_sum_left, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [MvPolynomial.monomial_mul, sphereInt_monomial]
      have hsmul_pair :
          pairInlInr
            (Y.coeff m • pderivMulti (inrPart m)
              (MvPolynomial.monomial ((inrPart m₀).mapDomain Sum.inl) 1 *
                MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1))
            (MvPolynomial.monomial ((inlPart m₀).mapDomain Sum.inr) 1) =
          Y.coeff m *
            pairInlInr
              (pderivMulti (inrPart m)
                (MvPolynomial.monomial ((inrPart m₀).mapDomain Sum.inl) 1 *
                  MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) 1))
              (MvPolynomial.monomial ((inlPart m₀).mapDomain Sum.inr) 1) := by
        rw [pairInlInr_eq_sum_of_subset _ _ _ MvPolynomial.support_smul, pairInlInr, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m' _
        rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul_comm, mul_assoc]
      rw [hsmul_pair, ← pairInlInr_monomial_inr_mul, MvPolynomial.monomial_mul,
        MvPolynomial.monomial_mul, mul_one, mul_one, pairInlInr_monomial_left, one_mul,
        MvPolynomial.coeff_monomial]
      have hdiag_iff :
          (∀ i : Fin n, (m + m₀.mapDomain Sum.swap) (Sum.inl i) =
            (m + m₀.mapDomain Sum.swap) (Sum.inr i)) ↔
          (inrPart m).mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) +
              (inlPart m₀).mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) =
            ((inrPart m₀).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) +
              (inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n)).mapDomain Sum.swap := by
        rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        have hsw : Sum.swap ∘ Sum.inl = (Sum.inr : Fin n → Fin n ⊕ Fin n) := rfl
        rw [hsw, hsplit_m₀]
        constructor
        · intro h
          ext x
          cases x with
          | inl i =>
            simp only [Finsupp.coe_add, Pi.add_apply]
            rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          | inr i =>
            simp only [Finsupp.coe_add, Pi.add_apply]
            rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_apply Sum.inr_injective,
              inrPart_apply, inlPart_apply, inrPart_apply, inlPart_apply]
            have hi := h i
            simp only [Finsupp.coe_add, Pi.add_apply] at hi
            rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.mapDomain_of_notMem_range _ _ (by simp),
              add_zero, zero_add, inrPart_apply, inlPart_apply] at hi
            omega
        · intro h i
          have hi := Finsupp.ext_iff.mp h (Sum.inr i)
          simp only [Finsupp.coe_add, Pi.add_apply] at hi ⊢
          rw [Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_apply Sum.inr_injective,
            Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_apply Sum.inr_injective,
            inrPart_apply, inlPart_apply, inrPart_apply, inlPart_apply] at hi
          rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inr_injective,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.mapDomain_of_notMem_range _ _ (by simp),
            add_zero, zero_add, inrPart_apply, inlPart_apply]
          omega
      by_cases hdiag : ∀ i : Fin n, (m + m₀.mapDomain Sum.swap) (Sum.inl i) =
          (m + m₀.mapDomain Sum.swap) (Sum.inr i)
      · rw [if_pos (hdiag_iff.mp hdiag)]
        unfold sphWeight
        rw [if_pos hdiag]
        have hval : ∀ i : Fin n, (m + m₀.mapDomain Sum.swap) (Sum.inl i) =
            ((inrPart m₀).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) +
              (inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n)) (Sum.inl i) := by
          intro i
          rw [hsplit_m₀]
          simp only [Finsupp.coe_add, Pi.add_apply]
          rw [Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_apply Sum.inl_injective,
            Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero, inrPart_apply, inlPart_apply,
            add_comm]
        have hsum_deg : (∑ i : Fin n, (m + m₀.mapDomain Sum.swap) (Sum.inl i)) = j + k := by
          simp_rw [hval]
          simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
          simp_rw [Finsupp.mapDomain_apply Sum.inl_injective, inrPart_apply, inlPart_apply]
          rw [hm₀_deg.2, (hY.1 m hm).1, add_comm]
        rw [hsum_deg, ← add_assoc]
        simp_rw [hval]
        rw [nsmul_eq_mul, mul_one, Nat.cast_prod, mul_div_assoc', mul_comm (Y.coeff m) _,
          mul_assoc, mul_comm (Y.coeff m) _, ← mul_assoc, mul_div_right_comm, mul_div_right_comm,
          mul_assoc]
      · rw [if_neg (fun h => hdiag (hdiag_iff.mpr h)), smul_zero, mul_zero, mul_zero]
        unfold sphWeight
        rw [if_neg hdiag, mul_zero]
    rw [hcoeff_bridge, applyBarDeriv_eq_of_harmonic k j Y _ hY]
    congr 1
    unfold applyBarDerivSplit
    rw [pairInlInr_sum_left]
    have hterm : ∀ m ∈ Y.support,
        pairInlInr
          (Y.coeff m • (MvPolynomial.monomial ((inlPart m).mapDomain Sum.inl) (1 : ℂ) *
            pderivMulti (inrPart m) (MvPolynomial.monomial ((inrPart m₀).mapDomain Sum.inl) 1)))
          (MvPolynomial.monomial ((inlPart m₀).mapDomain Sum.inr) 1) =
        if m = m₀ then
          (∏ i : Fin n, (((m₀ (Sum.inl i)).factorial * (m₀ (Sum.inr i)).factorial : ℕ) : ℂ)) *
            Y.coeff m₀
        else 0 := by
      intro m hm
      rw [pderivMulti_monomial_eq_deg (inrPart m) (inrPart m₀)
        (by simp only [inrPart_apply]; rw [(hY.1 m hm).2, hm₀_deg.2])]
      by_cases hinr : inrPart m = inrPart m₀
      · rw [if_pos hinr, mul_smul_comm, mul_one, MvPolynomial.smul_monomial,
          MvPolynomial.smul_monomial, smul_eq_mul,
          pairInlInr_monomial_left, MvPolynomial.coeff_monomial]
        have heq_inl : ((inlPart m₀).mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) =
            ((inlPart m).mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n)).mapDomain Sum.swap) ↔ inlPart m = inlPart m₀ := by
          rw [← Finsupp.mapDomain_comp]
          have hsw : Sum.swap ∘ Sum.inl = (Sum.inr : Fin n → Fin n ⊕ Fin n) := rfl
          rw [hsw]
          constructor
          · intro h
            ext i
            have hi := Finsupp.ext_iff.mp h (Sum.inr i)
            rw [Finsupp.mapDomain_apply Sum.inr_injective,
              Finsupp.mapDomain_apply Sum.inr_injective] at hi
            exact hi.symm
          · intro h; rw [h]
        by_cases hinl : inlPart m = inlPart m₀
        · have hm_eq : m = m₀ := by rw [split_monomial m, split_monomial m₀, hinl, hinr]
          rw [if_pos (heq_inl.mpr hinl), if_pos hm_eq, hm_eq]
          simp_rw [Finsupp.mapDomain_apply Sum.inl_injective, inlPart_apply, inrPart_apply]
          rw [nsmul_eq_mul, mul_one, Nat.cast_prod, nsmul_eq_mul, Nat.cast_prod,
            mul_one, mul_comm (Y.coeff m₀) _, ← mul_assoc, ← Finset.prod_mul_distrib]
          simp only [Nat.cast_mul]
        · have hm_ne : m ≠ m₀ := fun h => hinl (by rw [h])
          rw [if_neg (fun h => hinl (heq_inl.mp h)), if_neg hm_ne, mul_zero, smul_zero]
      · have hm_ne : m ≠ m₀ := fun h => hinr (by rw [h])
        rw [if_neg hinr, if_neg hm_ne, mul_zero, smul_zero, pairInlInr_zero_left]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : m₀ ∈ Y.support
    · rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [Finset.sum_ite_eq', if_neg hmem, MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
  rw [hInt]
  ac_rfl

private lemma sphereInner_eq_zero_of_ne_bidegree {n : ℕ} (hn : 1 ≤ n)
    {j₁ k₁ j₂ k₂ : ℕ} {Y₁ Y₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hY₁ : IsComplexHarmonic j₁ k₁ Y₁) (hY₂ : IsComplexHarmonic j₂ k₂ Y₂)
    (hne : j₁ ≠ j₂ ∨ k₁ ≠ k₂) :
    sphereInner Y₁ Y₂ = 0 := by
  by_cases hdiff : j₁ + k₂ = k₁ + j₂
  · have hlt_or : j₁ < j₂ ∨ j₂ < j₁ := by omega
    rcases hlt_or with hlt | hlt
    · let r : ℕ := j₂ - j₁
      have hr : 1 ≤ r := by omega
      have hbi_r : IsBidegree j₂ k₂ (normSqPoly n ^ r * Y₁) := by
        have hns : IsBidegree 1 1 (normSqPoly n) :=
          isBidegree_sum _ _ (fun i _ => isBidegree_mul (isBidegree_zVar i) (isBidegree_zbarVar i))
        have hnsp : ∀ t : ℕ, IsBidegree t t (normSqPoly n ^ t) := by
          intro t
          induction t with
          | zero =>
            intro m hm
            have hm0 : m = 0 := by simpa using hm
            simp [hm0]
          | succ t iht => rw [pow_succ]; exact isBidegree_mul iht hns
        have hmul := isBidegree_mul (hnsp r) hY₁.1
        rwa [show r + j₁ = j₂ by omega, show r + k₁ = k₂ by omega] at hmul
      rw [← sphereInner_normSqPoly_pow_mul_left hn r Y₁ Y₂, sphereInner_symm,
        sphereInner_eq_fischerInner_of_harmonic hY₂ hbi_r]
      have hpow : normSqPoly n ^ r * Y₁ = normSqPoly n * (normSqPoly n ^ (r - 1) * Y₁) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
      rw [hpow, fischerInner_normSqPoly_mul_right, hY₂.2,
        show fischerInner (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) _ = 0 by simp [fischerInner],
        mul_zero, map_zero]
    · rw [sphereInner_symm]
      let r : ℕ := j₁ - j₂
      have hr : 1 ≤ r := by omega
      have hbi_r : IsBidegree j₁ k₁ (normSqPoly n ^ r * Y₂) := by
        have hns : IsBidegree 1 1 (normSqPoly n) :=
          isBidegree_sum _ _ (fun i _ => isBidegree_mul (isBidegree_zVar i) (isBidegree_zbarVar i))
        have hnsp : ∀ t : ℕ, IsBidegree t t (normSqPoly n ^ t) := by
          intro t
          induction t with
          | zero =>
            intro m hm
            have hm0 : m = 0 := by simpa using hm
            simp [hm0]
          | succ t iht => rw [pow_succ]; exact isBidegree_mul iht hns
        have hmul := isBidegree_mul (hnsp r) hY₂.1
        rwa [show r + j₂ = j₁ by omega, show r + k₂ = k₁ by omega] at hmul
      rw [← sphereInner_normSqPoly_pow_mul_left hn r Y₂ Y₁, sphereInner_symm,
        sphereInner_eq_fischerInner_of_harmonic hY₁ hbi_r]
      have hpow : normSqPoly n ^ r * Y₂ = normSqPoly n * (normSqPoly n ^ (r - 1) * Y₂) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]
      rw [hpow, fischerInner_normSqPoly_mul_right, hY₁.2,
        show fischerInner (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) _ = 0 by simp [fischerInner],
        mul_zero, map_zero, map_zero]
  · unfold sphereInner
    apply sphereInt_eq_zero_of_ne_deg
    intro m hm
    rcases Finset.mem_add.mp (MvPolynomial.support_mul Y₁ (polyConj Y₂) hm) with
      ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    have h1 := hY₁.1 m₁ hm₁
    have hpc_bideg : IsBidegree k₂ j₂ (polyConj Y₂) := by
      intro m' hm'
      have hm_eq : m' = (m'.mapDomain Sum.swap).mapDomain Sum.swap := by
        rw [← Finsupp.mapDomain_comp]
        have hsw : Sum.swap ∘ Sum.swap = (id : Fin n ⊕ Fin n → Fin n ⊕ Fin n) := by
          funext x; cases x <;> rfl
        rw [hsw, Finsupp.mapDomain_id]
      rw [hm_eq] at hm'
      unfold polyConj at hm'
      rw [MvPolynomial.mem_support_iff,
        MvPolynomial.coeff_rename_mapDomain _ sum_swap_injective,
        MvPolynomial.coeff_map] at hm'
      have hmem : m'.mapDomain Sum.swap ∈ Y₂.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0; exact hm' (by rw [h0, map_zero])
      have h2' := hY₂.1 _ hmem
      have h1_sw : ∀ i : Fin n, (m'.mapDomain Sum.swap) (Sum.inl i) = m' (Sum.inr i) := by
        intro i; simpa [Sum.swap] using Finsupp.mapDomain_apply sum_swap_injective m' (Sum.inr i)
      have h2_sw : ∀ i : Fin n, (m'.mapDomain Sum.swap) (Sum.inr i) = m' (Sum.inl i) := by
        intro i; simpa [Sum.swap] using Finsupp.mapDomain_apply sum_swap_injective m' (Sum.inl i)
      simp_rw [h1_sw, h2_sw] at h2'
      exact ⟨h2'.2, h2'.1⟩
    have h2 := hpc_bideg m₂ hm₂
    simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h1.1, h1.2, h2.1, h2.2]
    exact hdiff

theorem part4_unitary_invariance_and_diagonalization :
    ∀ (n : ℕ), 1 ≤ n →
      (∀ (U : Matrix (Fin n) (Fin n) ℂ), IsUnitary U →
        (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ, sphereInt (unitaryAct U P) = sphereInt P) ∧
        (∀ (K : MvPolynomial (Fin 2) ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
          funkHeckeOp K (unitaryAct U Y) = unitaryAct U (funkHeckeOp K Y))) ∧
      (∀ j₁ k₁ j₂ k₂ (K : MvPolynomial (Fin 2) ℂ)
          (Y₁ Y₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic j₁ k₁ Y₁ → IsComplexHarmonic j₂ k₂ Y₂ →
        sphereInner (funkHeckeOp K Y₁) Y₂ =
          if j₁ = j₂ ∧ k₁ = k₂ then
            funkHeckeEig n j₁ k₁ K * sphereInner Y₁ Y₂
          else 0) := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro U hU
    exact ⟨sphereInt_unitaryAct hU, funkHeckeOp_unitaryAct hU⟩
  · intro j₁ k₁ j₂ k₂ K Y₁ Y₂ hY₁ hY₂
    have hdiag : sphereInner (funkHeckeOp K Y₁) Y₂ =
        funkHeckeEig n j₁ k₁ K * sphereInner Y₁ Y₂ := by
      unfold funkHeckeOp funkHeckeEig
      rw [sphereInner_sum_left, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [sphereInner_smul_left, funkHeckeMonom_of_harmonic j₁ k₁ (m 0) (m 1) Y₁ hY₁]
      by_cases hc : m 0 + k₁ = m 1 + j₁ ∧ j₁ ≤ m 0
      · rw [if_pos hc, sphereInner_smul_left, sphereInner_normSqPoly_pow_mul_left hn, mul_assoc]
      · rw [if_neg hc, show sphereInner (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) Y₂ = 0 by
            simp [sphereInner, sphereInt_zero],
          mul_zero]
        unfold funkHeckeMonomEig
        rw [if_neg hc, mul_zero, zero_mul]
    rw [hdiag]
    by_cases hjk : j₁ = j₂ ∧ k₁ = k₂
    · rw [if_pos hjk]
    · rw [if_neg hjk]
      have hne : j₁ ≠ j₂ ∨ k₁ ≠ k₂ := by
        by_contra hall; push Not at hall; exact hjk hall
      rw [sphereInner_eq_zero_of_ne_bidegree hn hY₁ hY₂ hne, mul_zero]

end OMA.S_mo_232987.Part4

end Part4Section

section Part5Section

/-!
# Flagship #6 `mo-232987` — Part 5: Disk Polynomials, Zonal Harmonics & Reproducing Kernel

Self-contained proof of `part5_disk_polynomial_zonal_reproducing_kernel` inside
`namespace OMA.S_mo_232987.Part5`.
-/

namespace OMA.S_mo_232987.Part5

open OMA.S_mo_232987

/-! ### 1. Disk Polynomial Coefficients and Recurrence -/

private noncomputable def diskCoeff (n j k r : ℕ) : ℂ :=
  (((-1 : ℤ) ^ r : ℂ) * ((Nat.choose j r * Nat.choose k r : ℕ) : ℂ)) /
    ((Nat.choose (j + k + n - 2) r : ℕ) : ℂ)

private lemma diskCoeff_comm (n j k r : ℕ) : diskCoeff n j k r = diskCoeff n k j r := by
  unfold diskCoeff
  rw [Nat.mul_comm (Nat.choose j r), Nat.add_comm j k]

private lemma diskCoeff_zero (n j k : ℕ) : diskCoeff n j k 0 = 1 := by
  unfold diskCoeff
  simp

private lemma star_diskCoeff (n j k r : ℕ) :
    starRingEnd ℂ (diskCoeff n j k r) = diskCoeff n j k r := by
  unfold diskCoeff
  simp only [map_div₀, map_mul, map_pow, map_natCast, map_intCast]

private lemma choose_denom_pos (n j k r : ℕ) (hn2 : 2 ≤ n) (hr : r ≤ min j k) :
    0 < Nat.choose (j + k + n - 2) r := by
  apply Nat.choose_pos
  omega

private lemma diskCoeff_recurrence (n j k r : ℕ) (hn2 : 2 ≤ n) (hr : r + 1 ≤ min j k) :
    diskCoeff n j k (r + 1) * ((r + 1 : ℕ) : ℂ) * ((j + k + n - 2 - r : ℕ) : ℂ) +
      diskCoeff n j k r * ((j - r : ℕ) : ℂ) * ((k - r : ℕ) : ℂ) = 0 := by
  unfold diskCoeff
  have hpos0 : ((Nat.choose (j + k + n - 2) r : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (choose_denom_pos n j k r hn2 (by omega)))
  have hpos1 : ((Nat.choose (j + k + n - 2) (r + 1) : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (choose_denom_pos n j k (r + 1) hn2 hr))
  have hj : Nat.choose j (r + 1) * (r + 1) = Nat.choose j r * (j - r) :=
    Nat.choose_succ_right_eq j r
  have hk : Nat.choose k (r + 1) * (r + 1) = Nat.choose k r * (k - r) :=
    Nat.choose_succ_right_eq k r
  have hN : Nat.choose (j + k + n - 2) (r + 1) * (r + 1) =
      Nat.choose (j + k + n - 2) r * (j + k + n - 2 - r) :=
    Nat.choose_succ_right_eq (j + k + n - 2) r
  have hjC : ((Nat.choose j (r + 1) : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) =
      ((Nat.choose j r : ℕ) : ℂ) * ((j - r : ℕ) : ℂ) := by exact_mod_cast hj
  have hkC : ((Nat.choose k (r + 1) : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) =
      ((Nat.choose k r : ℕ) : ℂ) * ((k - r : ℕ) : ℂ) := by exact_mod_cast hk
  have hNC : ((Nat.choose (j + k + n - 2) (r + 1) : ℕ) : ℂ) * ((r + 1 : ℕ) : ℂ) =
      ((Nat.choose (j + k + n - 2) r : ℕ) : ℂ) * ((j + k + n - 2 - r : ℕ) : ℂ) := by
    exact_mod_cast hN
  have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  field_simp [hpos0, hpos1]
  rw [mul_zero]
  apply mul_left_cancel₀ hr1
  rw [mul_zero]
  push_cast [pow_succ]
  calc
    (↑r + 1) *
        ((-1 : ℂ) ^ r * -1 * (↑(Nat.choose j (r + 1)) * ↑(Nat.choose k (r + 1))) *
            (↑r + 1) * ↑(j + k + n - 2 - r) * ↑(Nat.choose (j + k + n - 2) r) +
          ↑(Nat.choose (j + k + n - 2) (r + 1)) *
            (-1 : ℂ) ^ r * (↑(Nat.choose j r) * ↑(Nat.choose k r)) * ↑(j - r) * ↑(k - r))
      = -((-1 : ℂ) ^ r) *
          (↑(Nat.choose j (r + 1)) * ((r + 1 : ℕ) : ℂ)) *
          (↑(Nat.choose k (r + 1)) * ((r + 1 : ℕ) : ℂ)) *
          (↑(Nat.choose (j + k + n - 2) r) * ↑(j + k + n - 2 - r)) +
        (-1 : ℂ) ^ r * ↑(Nat.choose j r) * ↑(Nat.choose k r) * ↑(j - r) * ↑(k - r) *
          (↑(Nat.choose (j + k + n - 2) (r + 1)) * ((r + 1 : ℕ) : ℂ)) := by
          push_cast; ring
    _ = -((-1 : ℂ) ^ r) *
          (↑(Nat.choose j r) * ↑(j - r)) *
          (↑(Nat.choose k r) * ↑(k - r)) *
          (↑(Nat.choose (j + k + n - 2) r) * ↑(j + k + n - 2 - r)) +
        (-1 : ℂ) ^ r * ↑(Nat.choose j r) * ↑(Nat.choose k r) * ↑(j - r) * ↑(k - r) *
          (↑(Nat.choose (j + k + n - 2) r) * ↑(j + k + n - 2 - r)) := by
          rw [hjC, hkC, hNC]
    _ = 0 := by ring

/-! ### 2. Bidegree & Harmonicity of `zonalHarmonic` -/

private lemma isBidegree_zero {n : ℕ} (j k : ℕ) :
    IsBidegree (n := n) j k 0 := by
  intro m hm
  simp at hm

private lemma isBidegree_one {n : ℕ} :
    IsBidegree (n := n) 0 0 1 := by
  intro m hm
  rw [MvPolynomial.support_one] at hm
  rcases Finset.mem_singleton.mp hm with rfl
  simp

private lemma isBidegree_add {n : ℕ} {j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) : IsBidegree j k (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hP m h
  · exact hQ m h

private lemma isBidegree_smul {n : ℕ} {j k : ℕ} (c : ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree j k (c • P) := by
  intro m hm
  exact hP m (MvPolynomial.support_smul hm)

private lemma isBidegree_sum {n : ℕ} {ι : Type*} {s : Finset ι} {j k : ℕ}
    {f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hf : ∀ i ∈ s, IsBidegree j k (f i)) :
    IsBidegree j k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBidegree_zero j k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isBidegree_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isBidegree_mul {n : ℕ} {j₁ k₁ j₂ k₂ : ℕ}
    {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j₁ k₁ P) (hQ : IsBidegree j₂ k₂ Q) :
    IsBidegree (j₁ + j₂) (k₁ + k₂) (P * Q) := by
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have ⟨h1l, h1r⟩ := hP m₁ hm₁
  have ⟨h2l, h2r⟩ := hQ m₂ hm₂
  constructor
  · simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h1l, h2l]
  · simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, h1r, h2r]

private lemma isBidegree_pow {n : ℕ} {j k : ℕ} {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (r : ℕ) : IsBidegree (r * j) (r * k) (P ^ r) := by
  induction r with
  | zero => simpa using isBidegree_one
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact isBidegree_mul ih hP

private lemma isBidegree_zVar {n : ℕ} (i : Fin n) :
    IsBidegree (n := n) 1 0 (zVar i) := by
  intro m hm
  unfold zVar at hm
  rw [MvPolynomial.support_X] at hm
  rcases Finset.mem_singleton.mp hm with rfl
  constructor
  · simp [Finsupp.single_apply]
  · simp

private lemma isBidegree_zbarVar {n : ℕ} (i : Fin n) :
    IsBidegree (n := n) 0 1 (zbarVar i) := by
  intro m hm
  unfold zbarVar at hm
  rw [MvPolynomial.support_X] at hm
  rcases Finset.mem_singleton.mp hm with rfl
  constructor
  · simp
  · simp [Finsupp.single_apply]

private lemma isBidegree_normSqPoly (n : ℕ) :
    IsBidegree (n := n) 1 1 (normSqPoly n) := by
  apply isBidegree_sum
  intro i _
  exact isBidegree_mul (isBidegree_zVar i) (isBidegree_zbarVar i)

private lemma zonalHarmonic_isBidegree (n j k : ℕ) (hn1 : 1 ≤ n) :
    IsBidegree j k (zonalHarmonic n j k hn1) := by
  unfold zonalHarmonic
  apply isBidegree_sum
  intro r hr
  have hrle : r ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  apply isBidegree_smul
  have h1 := isBidegree_pow (isBidegree_zVar (⟨0, hn1⟩ : Fin n)) (j - r)
  have h2 := isBidegree_pow (isBidegree_zbarVar (⟨0, hn1⟩ : Fin n)) (k - r)
  have h3 := isBidegree_pow (isBidegree_normSqPoly n) r
  have h123 := isBidegree_mul (isBidegree_mul h1 h2) h3
  have hj : (j - r) * 1 + (k - r) * 0 + r * 1 = j := by omega
  have hk : (j - r) * 0 + (k - r) * 1 + r * 1 = k := by omega
  rwa [hj, hk] at h123

private lemma pderiv_smul {n : ℕ} (v : Fin n ⊕ Fin n) (c : ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial.pderiv v (c • P) = c • MvPolynomial.pderiv v P := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
    zero_mul, zero_add, ← MvPolynomial.smul_eq_C_mul]

private lemma complexLaplacian_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (P + Q) = complexLaplacian P + complexLaplacian Q := by
  unfold complexLaplacian
  simp only [map_add, Finset.sum_add_distrib]

private lemma complexLaplacian_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (c • P) = c • complexLaplacian P := by
  unfold complexLaplacian
  simp only [pderiv_smul, Finset.smul_sum]

private lemma complexLaplacian_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLaplacian (∑ i ∈ s, f i) = ∑ i ∈ s, complexLaplacian (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [complexLaplacian]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, complexLaplacian_add, ih, Finset.sum_insert ha]

private lemma pderiv_inl_zVar {n : ℕ} (i l : Fin n) :
    MvPolynomial.pderiv (Sum.inl i) (zVar l) = if l = i then 1 else 0 := by
  unfold zVar
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

private lemma pderiv_inl_zbarVar {n : ℕ} (i l : Fin n) :
    MvPolynomial.pderiv (Sum.inl i) (zbarVar l) = 0 := by
  unfold zbarVar
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  simp

private lemma pderiv_inr_zVar {n : ℕ} (i l : Fin n) :
    MvPolynomial.pderiv (Sum.inr i) (zVar l) = 0 := by
  unfold zVar
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  simp

private lemma pderiv_inr_zbarVar {n : ℕ} (i l : Fin n) :
    MvPolynomial.pderiv (Sum.inr i) (zbarVar l) = if l = i then 1 else 0 := by
  unfold zbarVar
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

private lemma pderiv_inl_normSqPoly {n : ℕ} (i : Fin n) :
    MvPolynomial.pderiv (Sum.inl i) (normSqPoly n) = zbarVar i := by
  unfold normSqPoly
  rw [map_sum]
  simp only [MvPolynomial.pderiv_mul, pderiv_inl_zVar, pderiv_inl_zbarVar, mul_zero, add_zero]
  simp

private lemma pderiv_inr_normSqPoly {n : ℕ} (i : Fin n) :
    MvPolynomial.pderiv (Sum.inr i) (normSqPoly n) = zVar i := by
  unfold normSqPoly
  rw [map_sum]
  simp only [MvPolynomial.pderiv_mul, pderiv_inr_zVar, pderiv_inr_zbarVar, zero_mul, zero_add]
  simp

private lemma pderiv_inl_zVar_pow {n : ℕ} (i l : Fin n) (p : ℕ) :
    MvPolynomial.pderiv (Sum.inl i) (zVar l ^ p) =
      if l = i then (p : ℂ) • zVar l ^ (p - 1) else 0 := by
  rw [MvPolynomial.pderiv_pow, pderiv_inl_zVar]
  split_ifs <;> simp [Algebra.smul_def]

private lemma pderiv_inl_zbarVar_pow {n : ℕ} (i l : Fin n) (q : ℕ) :
    MvPolynomial.pderiv (Sum.inl i) (zbarVar l ^ q) = 0 := by
  rw [MvPolynomial.pderiv_pow, pderiv_inl_zbarVar, mul_zero]

private lemma pderiv_inr_zVar_pow {n : ℕ} (i l : Fin n) (p : ℕ) :
    MvPolynomial.pderiv (Sum.inr i) (zVar l ^ p) = 0 := by
  rw [MvPolynomial.pderiv_pow, pderiv_inr_zVar, mul_zero]

private lemma pderiv_inr_zbarVar_pow {n : ℕ} (i l : Fin n) (q : ℕ) :
    MvPolynomial.pderiv (Sum.inr i) (zbarVar l ^ q) =
      if l = i then (q : ℂ) • zbarVar l ^ (q - 1) else 0 := by
  rw [MvPolynomial.pderiv_pow, pderiv_inr_zbarVar]
  split_ifs <;> simp [Algebra.smul_def]

private lemma pderiv_inl_normSqPoly_pow {n : ℕ} (i : Fin n) (r : ℕ) :
    MvPolynomial.pderiv (Sum.inl i) (normSqPoly n ^ r) =
      (r : ℂ) • (normSqPoly n ^ (r - 1) * zbarVar i) := by
  rw [MvPolynomial.pderiv_pow, pderiv_inl_normSqPoly]
  simp [Algebra.smul_def, mul_assoc]

private lemma pderiv_inr_normSqPoly_pow {n : ℕ} (i : Fin n) (r : ℕ) :
    MvPolynomial.pderiv (Sum.inr i) (normSqPoly n ^ r) =
      (r : ℂ) • (normSqPoly n ^ (r - 1) * zVar i) := by
  rw [MvPolynomial.pderiv_pow, pderiv_inr_normSqPoly]
  simp [Algebra.smul_def, mul_assoc]

private lemma complexLaplacian_monom_term {n : ℕ} (hn1 : 1 ≤ n) (e0 : Fin n) (p q r : ℕ) :
    complexLaplacian (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ r) =
      ((p * q : ℕ) : ℂ) • (zVar e0 ^ (p - 1) * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r) +
      ((r * (p + q + n + r - 1) : ℕ) : ℂ) •
        (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) := by
  unfold complexLaplacian
  have hterm : ∀ i : Fin n,
      MvPolynomial.pderiv (Sum.inl i)
        (MvPolynomial.pderiv (Sum.inr i) (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ r)) =
      (if e0 = i then
          ((p * q : ℕ) : ℂ) • (zVar e0 ^ (p - 1) * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r) +
          ((q * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) +
          ((p * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1))
        else 0) +
      (r : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) +
      ((r * (r - 1) : ℕ) : ℂ) •
        (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 2) * (zVar i * zbarVar i)) := by
    intro i
    have h1 : MvPolynomial.pderiv (Sum.inr i)
          (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ r) =
        (if e0 = i then
            (q : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r)
          else 0) +
        (r : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1) * zVar i) := by
      simp only [MvPolynomial.pderiv_mul, pderiv_inr_zVar_pow, pderiv_inr_zbarVar_pow,
        pderiv_inr_normSqPoly_pow, zero_mul, zero_add]
      split_ifs <;> simp [Algebra.smul_def] <;> ring
    rw [h1, map_add, pderiv_smul]
    have hA : MvPolynomial.pderiv (Sum.inl i)
          (if e0 = i then
            (q : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r)
          else 0) =
        if e0 = i then
          ((p * q : ℕ) : ℂ) • (zVar e0 ^ (p - 1) * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r) +
          ((q * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1))
        else 0 := by
      split_ifs with hi
      · subst hi
        rw [pderiv_smul]
        simp only [MvPolynomial.pderiv_mul, pderiv_inl_zVar_pow, pderiv_inl_zbarVar_pow,
          pderiv_inl_normSqPoly_pow, ite_true, mul_zero, add_zero]
        cases q with
        | zero => simp
        | succ q' =>
          simp only [Nat.add_sub_cancel, pow_succ]
          push_cast
          simp only [Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
          ring
      · simp
    have hB : (r : ℂ) • MvPolynomial.pderiv (Sum.inl i)
          (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1) * zVar i) =
        (if e0 = i then
          ((p * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1))
        else 0) +
        (r : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) +
        ((r * (r - 1) : ℕ) : ℂ) •
          (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 2) * (zVar i * zbarVar i)) := by
      have hr2 : r - 1 - 1 = r - 2 := by omega
      simp only [MvPolynomial.pderiv_mul, pderiv_inl_zVar_pow, pderiv_inl_zbarVar_pow,
        pderiv_inl_normSqPoly_pow, pderiv_inl_zVar, ite_true, mul_zero, add_zero, mul_one, hr2]
      split_ifs with hi
      · subst hi
        cases p with
        | zero =>
          simp only [Nat.cast_zero, zero_smul, zero_mul, zero_add]
          push_cast
          simp only [Algebra.smul_def, map_mul, map_natCast]
          ring
        | succ p' =>
          simp only [Nat.add_sub_cancel, pow_succ]
          push_cast
          simp only [Algebra.smul_def, map_mul, map_add, map_natCast, map_one]
          ring
      · push_cast
        simp only [Algebra.smul_def, map_mul, map_natCast]
        ring
    rw [hA, hB]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsum1 :
      (∑ i : Fin n,
        if e0 = i then
          ((p * q : ℕ) : ℂ) • (zVar e0 ^ (p - 1) * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r) +
          ((q * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) +
          ((p * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1))
        else 0) =
      ((p * q : ℕ) : ℂ) • (zVar e0 ^ (p - 1) * zbarVar e0 ^ (q - 1) * normSqPoly n ^ r) +
      ((q * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) +
      ((p * r : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) := by
    simp
  have hsum2 :
      (∑ _i : Fin n, (r : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1))) =
      ((r * n : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    push_cast; rw [mul_comm]
  have hsum3 :
      (∑ i : Fin n,
        ((r * (r - 1) : ℕ) : ℂ) •
          (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 2) * (zVar i * zbarVar i))) =
      ((r * (r - 1) : ℕ) : ℂ) • (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 1)) := by
    rw [← Finset.smul_sum, ← Finset.mul_sum]
    change ((r * (r - 1) : ℕ) : ℂ) •
        (zVar e0 ^ p * zbarVar e0 ^ q * normSqPoly n ^ (r - 2) * normSqPoly n) = _
    rcases r with _ | _ | r'
    · simp
    · simp
    · have hpow : normSqPoly n ^ (r' + 1 + 1 - 2) * normSqPoly n =
          normSqPoly n ^ (r' + 1 + 1 - 1) := by
        simp [pow_succ]
      rw [mul_assoc (zVar e0 ^ p * zbarVar e0 ^ q), hpow]
  rw [hsum1, hsum2, hsum3]
  cases r with
  | zero => simp
  | succ r' =>
    have hcoeff :
        ((q * (r' + 1) : ℕ) : ℂ) +
          (((p * (r' + 1) : ℕ) : ℂ) +
            ((((r' + 1) * n : ℕ) : ℂ) + (((r' + 1) * ((r' + 1) - 1) : ℕ) : ℂ))) =
        (((r' + 1) * (p + q + n + (r' + 1) - 1) : ℕ) : ℂ) := by
      have hnat : q * (r' + 1) + (p * (r' + 1) + ((r' + 1) * n + (r' + 1) * r')) =
          (r' + 1) * (p + q + n + (r' + 1) - 1) := by
        have hsub : p + q + n + (r' + 1) - 1 = p + q + n + r' := by omega
        rw [hsub]; ring
      simpa using congrArg (Nat.cast : ℕ → ℂ) hnat
    rw [add_assoc, add_assoc, add_assoc, ← add_smul, ← add_smul, ← add_smul, hcoeff]

private lemma zonalHarmonic_harmonic (n : ℕ) (hn2 : 2 ≤ n) (j k : ℕ) (hn1 : 1 ≤ n) :
    IsComplexHarmonic j k (zonalHarmonic n j k hn1) := by
  refine ⟨zonalHarmonic_isBidegree n j k hn1, ?_⟩
  unfold zonalHarmonic
  rw [complexLaplacian_sum]
  simp_rw [complexLaplacian_smul, complexLaplacian_monom_term hn1]
  simp_rw [smul_add, smul_smul]
  rw [Finset.sum_add_distrib]
  set m := min j k
  change
      (∑ r ∈ Finset.range (m + 1),
        (diskCoeff n j k r * (((j - r) * (k - r) : ℕ) : ℂ)) •
          (zVar ⟨0, hn1⟩ ^ (j - r - 1) * zbarVar ⟨0, hn1⟩ ^ (k - r - 1) * normSqPoly n ^ r)) +
      (∑ r ∈ Finset.range (m + 1),
        (diskCoeff n j k r * ((r * (j - r + (k - r) + n + r - 1) : ℕ) : ℂ)) •
          (zVar ⟨0, hn1⟩ ^ (j - r) * zbarVar ⟨0, hn1⟩ ^ (k - r) * normSqPoly n ^ (r - 1))) = 0
  have hA :
      (∑ r ∈ Finset.range (m + 1),
        (diskCoeff n j k r * (((j - r) * (k - r) : ℕ) : ℂ)) •
          (zVar ⟨0, hn1⟩ ^ (j - r - 1) * zbarVar ⟨0, hn1⟩ ^ (k - r - 1) * normSqPoly n ^ r)) =
      ∑ r ∈ Finset.range m,
        (diskCoeff n j k r * ((j - r : ℕ) : ℂ) * ((k - r : ℕ) : ℂ)) •
          (zVar ⟨0, hn1⟩ ^ (j - r - 1) * zbarVar ⟨0, hn1⟩ ^ (k - r - 1) * normSqPoly n ^ r) := by
    rw [Finset.sum_range_succ]
    have hlast : (j - m) * (k - m) = 0 := by
      rcases min_cases j k with ⟨hm, _⟩ | ⟨hm, _⟩ <;> simp [m, hm]
    rw [hlast, Nat.cast_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1; push_cast; ring
  have hB :
      (∑ r ∈ Finset.range (m + 1),
        (diskCoeff n j k r * ((r * (j - r + (k - r) + n + r - 1) : ℕ) : ℂ)) •
          (zVar ⟨0, hn1⟩ ^ (j - r) * zbarVar ⟨0, hn1⟩ ^ (k - r) * normSqPoly n ^ (r - 1))) =
      ∑ r ∈ Finset.range m,
        (diskCoeff n j k (r + 1) * ((r + 1 : ℕ) : ℂ) * ((j + k + n - 2 - r : ℕ) : ℂ)) •
          (zVar ⟨0, hn1⟩ ^ (j - r - 1) * zbarVar ⟨0, hn1⟩ ^ (k - r - 1) * normSqPoly n ^ r) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.cast_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrlt : r < m := Finset.mem_range.mp hr
    have hjr : j - (r + 1) = j - r - 1 := by omega
    have hkr : k - (r + 1) = k - r - 1 := by omega
    have hdeg : j - r - 1 + (k - r - 1) + n + (r + 1) - 1 = j + k + n - 2 - r := by omega
    rw [hjr, hkr, hdeg, Nat.add_sub_cancel]
    congr 1; push_cast; ring
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrle : r + 1 ≤ min j k := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
  rw [← add_smul, add_comm, diskCoeff_recurrence n j k r hn2 hrle, zero_smul]

/-! ### 3. Dimension Identity -/

private lemma complexHarmonicDim_mul (n : ℕ) (hn2 : 2 ≤ n) (j k : ℕ) :
    complexHarmonicDim n j k * (n - 1) =
      (j + k + n - 1) * Nat.choose (j + n - 2) (n - 2) * Nat.choose (k + n - 2) (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub1 : m + 2 - 1 = m + 1 := by omega
  have hsub2 : m + 2 - 2 = m := by omega
  unfold complexHarmonicDim
  rw [hsub1, hsub2]
  have hpos : 0 < m + 1 := Nat.succ_pos m
  apply Nat.mul_right_cancel hpos
  have habs1 : ∀ x : ℕ, Nat.choose (x + (m + 1)) (m + 1) * (m + 1) =
      (x + m + 1) * Nat.choose (x + m) m := by
    intro x
    apply Nat.mul_right_cancel (Nat.factorial_pos m)
    apply Nat.mul_right_cancel (Nat.factorial_pos x)
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ x + (m + 1))
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ x + m)
    have hs1 : x + (m + 1) - (m + 1) = x := by omega
    have hs2 : x + m - m = x := by omega
    rw [hs1] at h1
    rw [hs2] at h2
    have hf1 : (x + (m + 1)).factorial = (x + m + 1) * (x + m).factorial := by
      have heq : x + (m + 1) = (x + m) + 1 := by omega
      rw [heq, Nat.factorial_succ]
    calc
      Nat.choose (x + (m + 1)) (m + 1) * (m + 1) * m.factorial * x.factorial
        = Nat.choose (x + (m + 1)) (m + 1) * (m + 1).factorial * x.factorial := by
          rw [Nat.factorial_succ]; ring
      _ = (x + (m + 1)).factorial := h1
      _ = (x + m + 1) * (x + m).factorial := hf1
      _ = (x + m + 1) * (Nat.choose (x + m) m * m.factorial * x.factorial) := by rw [h2]
      _ = (x + m + 1) * Nat.choose (x + m) m * m.factorial * x.factorial := by ring
  have habs2 : ∀ x : ℕ, Nat.choose (x + m) (m + 1) * (m + 1) =
      x * Nat.choose (x + m) m := by
    intro x
    have h := Nat.choose_succ_right_eq (x + m) m
    have hsub : x + m - m = x := by omega
    rw [hsub] at h
    linarith
  have hj1 : j + (m + 2) - 1 = j + (m + 1) := by omega
  have hk1 : k + (m + 2) - 1 = k + (m + 1) := by omega
  have hj2 : j + (m + 2) - 2 = j + m := by omega
  have hk2 : k + (m + 2) - 2 = k + m := by omega
  rw [hj1, hk1, hj2, hk2]
  have hmul :
      (Nat.choose (j + (m + 1)) (m + 1) * Nat.choose (k + (m + 1)) (m + 1) -
        if j = 0 ∨ k = 0 then 0 else
          Nat.choose (j + m) (m + 1) * Nat.choose (k + m) (m + 1)) *
        (m + 1) * (m + 1) =
      Nat.choose (j + (m + 1)) (m + 1) * (m + 1) *
          (Nat.choose (k + (m + 1)) (m + 1) * (m + 1)) -
        (if j = 0 ∨ k = 0 then 0 else
          Nat.choose (j + m) (m + 1) * (m + 1) *
            (Nat.choose (k + m) (m + 1) * (m + 1))) := by
    rw [Nat.sub_mul, Nat.sub_mul]
    congr 1
    · ring
    · split_ifs <;> ring
  rw [hmul, habs1 j, habs1 k, habs2 j, habs2 k]
  have hsubTerm :
      (if j = 0 ∨ k = 0 then 0 else
        j * Nat.choose (j + m) m * (k * Nat.choose (k + m) m)) =
      j * k * (Nat.choose (j + m) m * Nat.choose (k + m) m) := by
    split_ifs with h
    · rcases h with rfl | rfl <;> simp
    · ring
  rw [hsubTerm]
  have hterm1 :
      (j + m + 1) * Nat.choose (j + m) m * ((k + m + 1) * Nat.choose (k + m) m) =
      (j + m + 1) * (k + m + 1) * (Nat.choose (j + m) m * Nat.choose (k + m) m) := by ring
  rw [hterm1, ← Nat.sub_mul]
  have halg : (j + m + 1) * (k + m + 1) - j * k = (j + k + m + 1) * (m + 1) := by
    have h1 : (j + m + 1) * (k + m + 1) = j * k + (j + k + m + 1) * (m + 1) := by ring
    omega
  rw [halg]
  have hjk : j + k + (m + 2) - 1 = j + k + m + 1 := by omega
  rw [hjk]
  ring

/-! ### 4. Purely Algebraic Polynomial Integral & Rodrigues Formula -/

private noncomputable def polyInt (f : Polynomial ℂ) : ℂ :=
  ∑ d ∈ f.support, f.coeff d / ((d + 1 : ℕ) : ℂ)

private lemma polyInt_eq_sum (f : Polynomial ℂ) (s : Finset ℕ) (hs : f.support ⊆ s) :
    polyInt f = ∑ d ∈ s, f.coeff d / ((d + 1 : ℕ) : ℂ) := by
  unfold polyInt
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [Polynomial.notMem_support_iff.mp hd, zero_div]

private lemma polyInt_zero : polyInt 0 = 0 := by
  simp [polyInt]

private lemma polyInt_add (f g : Polynomial ℂ) :
    polyInt (f + g) = polyInt f + polyInt g := by
  classical
  have hsub : (f + g).support ⊆ f.support ∪ g.support := Polynomial.support_add
  rw [polyInt_eq_sum (f + g) _ hsub,
    polyInt_eq_sum f _ Finset.subset_union_left,
    polyInt_eq_sum g _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_add, add_div]

private lemma polyInt_smul (c : ℂ) (f : Polynomial ℂ) :
    polyInt (c • f) = c * polyInt f := by
  rw [polyInt_eq_sum (c • f) f.support (Polynomial.support_smul c f),
    polyInt_eq_sum f f.support (Finset.Subset.refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_smul, smul_eq_mul, mul_div_assoc]

private lemma polyInt_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyInt (∑ i ∈ s, f i) = ∑ i ∈ s, polyInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyInt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, polyInt_add, ih, Finset.sum_insert ha]

private lemma polyInt_monomial (d : ℕ) (c : ℂ) :
    polyInt (Polynomial.monomial d c) = c / ((d + 1 : ℕ) : ℂ) := by
  by_cases hc : c = 0
  · subst hc; simp [polyInt_zero]
  · unfold polyInt
    rw [Polynomial.support_monomial d hc, Finset.sum_singleton, Polynomial.coeff_monomial_same]

private lemma polyInt_X_pow (d : ℕ) :
    polyInt (Polynomial.X ^ d) = 1 / ((d + 1 : ℕ) : ℂ) := by
  simpa [Polynomial.X_pow_eq_monomial] using polyInt_monomial d 1

private lemma polyInt_derivative (f : Polynomial ℂ) :
    polyInt (Polynomial.derivative f) = f.eval 1 - f.eval 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, polyInt_add, ihp, ihq, Polynomial.eval_add, Polynomial.eval_add]
    ring
  | monomial d c =>
    cases d with
    | zero =>
      simp [polyInt_zero]
    | succ d =>
      rw [Polynomial.derivative_monomial, polyInt_monomial,
        Polynomial.eval_monomial, Polynomial.eval_monomial]
      have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      simp only [one_pow, mul_one, zero_pow (Nat.succ_ne_zero d), mul_zero, sub_zero]
      exact mul_div_cancel_right₀ c hd

private lemma polyInt_ibp (g h : Polynomial ℂ) (h0 : h.eval 0 = 0) (h1 : h.eval 1 = 0) :
    polyInt (g * Polynomial.derivative h) = -polyInt (Polynomial.derivative g * h) := by
  have hprod := polyInt_derivative (g * h)
  rw [Polynomial.derivative_mul, polyInt_add, Polynomial.eval_mul, Polynomial.eval_mul,
    h0, h1, mul_zero, mul_zero, sub_self] at hprod
  exact eq_neg_of_add_eq_zero_right hprod

private lemma polyInt_iter_ibp (j : ℕ) (g h : Polynomial ℂ)
    (hh : ∀ i < j, (Polynomial.derivative^[i] h).eval 0 = 0 ∧
      (Polynomial.derivative^[i] h).eval 1 = 0) :
    polyInt (g * Polynomial.derivative^[j] h) =
      (-1 : ℂ) ^ j * polyInt (Polynomial.derivative^[j] g * h) := by
  induction j generalizing g h with
  | zero => simp
  | succ j ih =>
    have hstep : Polynomial.derivative^[j + 1] h =
        Polynomial.derivative^[j] (Polynomial.derivative h) :=
      Function.iterate_succ_apply Polynomial.derivative j h
    rw [hstep]
    have hh' : ∀ i < j, (Polynomial.derivative^[i] (Polynomial.derivative h)).eval 0 = 0 ∧
        (Polynomial.derivative^[i] (Polynomial.derivative h)).eval 1 = 0 := by
      intro i hi
      rw [← Function.iterate_succ_apply Polynomial.derivative i h]
      exact hh (i + 1) (Nat.succ_lt_succ hi)
    rw [ih g (Polynomial.derivative h) hh']
    have h01 := hh 0 (Nat.zero_lt_succ j)
    simp only [Function.iterate_zero, id_eq] at h01
    rw [polyInt_ibp _ h h01.1 h01.2, ← Function.iterate_succ_apply' Polynomial.derivative j g,
      pow_succ]
    ring

private lemma polyInt_beta (p q : ℕ) :
    polyInt (Polynomial.X ^ p * (1 - Polynomial.X) ^ q) =
      ((p.factorial * q.factorial : ℕ) : ℂ) / (((p + q + 1).factorial : ℕ) : ℂ) := by
  induction q generalizing p with
  | zero =>
    rw [pow_zero, mul_one, polyInt_X_pow]
    simp only [Nat.factorial_zero, mul_one, add_zero, Nat.factorial_succ, Nat.cast_mul]
    have hp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    field_simp [hp]
  | succ q ih =>
    have hprod := polyInt_derivative (Polynomial.X ^ (p + 1) * (1 - Polynomial.X) ^ (q + 1))
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub] at hprod
    simp only [Nat.add_sub_cancel, mul_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_self] at hprod
    rw [polyInt_add] at hprod
    have hL : Polynomial.C ((p + 1 : ℕ) : ℂ) * Polynomial.X ^ p * (1 - Polynomial.X) ^ (q + 1) =
        ((p + 1 : ℕ) : ℂ) • (Polynomial.X ^ p * (1 - Polynomial.X) ^ (q + 1)) := by
      rw [Polynomial.smul_eq_C_mul, mul_assoc]
    have hR : Polynomial.X ^ (p + 1) *
        (Polynomial.C ((q + 1 : ℕ) : ℂ) * (1 - Polynomial.X) ^ q * -1) =
        (-((q + 1 : ℕ) : ℂ)) • (Polynomial.X ^ (p + 1) * (1 - Polynomial.X) ^ q) := by
      rw [Polynomial.smul_eq_C_mul, map_neg]
      ring
    rw [hL, hR, polyInt_smul, polyInt_smul, ih (p + 1)] at hprod
    have hp1 : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
    have hden : (((p + (q + 1) + 1).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsum : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    rw [hsum] at hprod
    apply mul_left_cancel₀ hp1
    have hprod' : ((p + 1 : ℕ) : ℂ) * polyInt (Polynomial.X ^ p * (1 - Polynomial.X) ^ (q + 1)) =
        ((q + 1 : ℕ) : ℂ) *
          ((((p + 1).factorial * q.factorial : ℕ) : ℂ) /
            (((p + (q + 1) + 1).factorial : ℕ) : ℂ)) := by
      have h0 := eq_neg_of_add_eq_zero_left hprod
      rw [neg_mul, neg_neg] at h0
      exact h0
    rw [hprod']
    have hfac : (q + 1) * ((p + 1).factorial * q.factorial) =
        (p + 1) * (p.factorial * (q + 1).factorial) := by
      rw [Nat.factorial_succ p, Nat.factorial_succ q]
      ring
    have hfacC : ((q + 1 : ℕ) : ℂ) * (((p + 1).factorial * q.factorial : ℕ) : ℂ) =
        ((p + 1 : ℕ) : ℂ) * ((p.factorial * (q + 1).factorial : ℕ) : ℂ) := by
      exact_mod_cast hfac
    rw [← mul_div_assoc, ← mul_div_assoc, hfacC]

private lemma dvd_iter_deriv_X_pow (i k : ℕ) (f : Polynomial ℂ) (hf : Polynomial.X ^ k ∣ f) :
    Polynomial.X ^ (k - i) ∣ Polynomial.derivative^[i] f := by
  induction i generalizing f with
  | zero => simpa using hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hcur := ih f hf
    rcases hcur with ⟨g, hg⟩
    rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    cases hki : k - i with
    | zero =>
      have : k - (i + 1) = 0 := by omega
      rw [this, pow_zero]
      exact one_dvd _
    | succ d =>
      have hsub : k - (i + 1) = d := by omega
      rw [hsub, Nat.add_sub_cancel]
      refine dvd_add ?_ ?_
      · exact ⟨Polynomial.C ((d + 1 : ℕ) : ℂ) * g, by ring⟩
      · exact ⟨Polynomial.X * Polynomial.derivative g, by rw [pow_succ]; ring⟩

private lemma dvd_iter_deriv_one_sub_X_pow (i k : ℕ) (f : Polynomial ℂ)
    (hf : (1 - Polynomial.X) ^ k ∣ f) :
    (1 - Polynomial.X) ^ (k - i) ∣ Polynomial.derivative^[i] f := by
  induction i generalizing f with
  | zero => simpa using hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hcur := ih f hf
    rcases hcur with ⟨g, hg⟩
    rw [hg, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    cases hki : k - i with
    | zero =>
      have : k - (i + 1) = 0 := by omega
      rw [this, pow_zero]
      exact one_dvd _
    | succ d =>
      have hsub : k - (i + 1) = d := by omega
      rw [hsub, Nat.add_sub_cancel]
      refine dvd_add ?_ ?_
      · exact ⟨-Polynomial.C ((d + 1 : ℕ) : ℂ) * g, by ring⟩
      · exact ⟨(1 - Polynomial.X) * Polynomial.derivative g, by rw [pow_succ]; ring⟩

private lemma iter_deriv_vanish_01 (j k m : ℕ) (hjk : j ≤ k) (i : ℕ) (hi : i < j) :
    (Polynomial.derivative^[i] (Polynomial.X ^ k * (1 - Polynomial.X : Polynomial ℂ) ^ (m + j))).eval 0 = 0 ∧
    (Polynomial.derivative^[i] (Polynomial.X ^ k * (1 - Polynomial.X : Polynomial ℂ) ^ (m + j))).eval 1 = 0 := by
  constructor
  · have hdvd : (Polynomial.X : Polynomial ℂ) ^ j ∣
        Polynomial.X ^ k * (1 - Polynomial.X : Polynomial ℂ) ^ (m + j) :=
      dvd_mul_of_dvd_left (pow_dvd_pow (Polynomial.X : Polynomial ℂ) hjk) _
    rcases dvd_iter_deriv_X_pow i j _ hdvd with ⟨g, hg⟩
    rw [hg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      zero_pow (by omega), zero_mul]
  · have hdvd : (1 - Polynomial.X : Polynomial ℂ) ^ j ∣
        Polynomial.X ^ k * (1 - Polynomial.X : Polynomial ℂ) ^ (m + j) :=
      dvd_mul_of_dvd_right (pow_dvd_pow (1 - Polynomial.X : Polynomial ℂ) (Nat.le_add_left j m)) _
    rcases dvd_iter_deriv_one_sub_X_pow i j _ hdvd with ⟨g, hg⟩
    rw [hg, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, sub_self, zero_pow (by omega), zero_mul]

private lemma iter_deriv_smul (j : ℕ) (c : ℂ) (p : Polynomial ℂ) :
    Polynomial.derivative^[j] (c • p) = c • Polynomial.derivative^[j] p := by
  induction j with
  | zero => rfl
  | succ t iht => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht, map_smul]

private lemma iter_deriv_X_pow (j a : ℕ) :
    Polynomial.derivative^[j] (Polynomial.X ^ a : Polynomial ℂ) =
      if j ≤ a then
        (((a.factorial : ℕ) : ℂ) / (((a - j).factorial : ℕ) : ℂ)) • Polynomial.X ^ (a - j)
      else 0 := by
  induction j generalizing a with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
    cases a with
    | zero =>
      simp
    | succ a' =>
      rw [Nat.add_sub_cancel, ← Polynomial.smul_eq_C_mul, iter_deriv_smul, ih a']
      by_cases h : j ≤ a'
      · have h1 : j + 1 ≤ a' + 1 := Nat.succ_le_succ h
        rw [if_pos h, if_pos h1, smul_smul, Nat.succ_sub_succ]
        congr 1
        rw [Nat.factorial_succ a']
        push_cast
        ring
      · have h1 : ¬ (j + 1 ≤ a' + 1) := by omega
        rw [if_neg h, if_neg h1, smul_zero]

private lemma iter_deriv_one_sub_X_pow (j b : ℕ) :
    Polynomial.derivative^[j] ((1 - Polynomial.X : Polynomial ℂ) ^ b) =
      if j ≤ b then
        ((-1 : ℂ) ^ j * (((b.factorial : ℕ) : ℂ) / (((b - j).factorial : ℕ) : ℂ))) •
          (1 - Polynomial.X) ^ (b - j)
      else 0 := by
  induction j generalizing b with
  | zero =>
    simp [Nat.factorial_ne_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.derivative_X, zero_sub]
    cases b with
    | zero =>
      simp
    | succ b' =>
      rw [Nat.add_sub_cancel]
      have hrew : Polynomial.C ((b' + 1 : ℕ) : ℂ) * (1 - Polynomial.X) ^ b' * -1 =
          (-((b' + 1 : ℕ) : ℂ)) • (1 - Polynomial.X : Polynomial ℂ) ^ b' := by
        rw [Polynomial.smul_eq_C_mul, map_neg]; ring
      rw [hrew, iter_deriv_smul, ih b']
      by_cases h : j ≤ b'
      · have h1 : j + 1 ≤ b' + 1 := Nat.succ_le_succ h
        rw [if_pos h, if_pos h1, smul_smul, Nat.succ_sub_succ]
        congr 1
        rw [Nat.factorial_succ b', pow_succ]
        push_cast
        ring
      · have h1 : ¬ (j + 1 ≤ b' + 1) := by omega
        rw [if_neg h, if_neg h1, smul_zero]

private lemma iter_deriv_mul (j : ℕ) (f g : Polynomial ℂ) :
    Polynomial.derivative^[j] (f * g) =
      ∑ s ∈ Finset.range (j + 1),
        (Nat.choose j s : ℂ) • (Polynomial.derivative^[s] f * Polynomial.derivative^[j - s] g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [map_smul, Polynomial.derivative_mul, smul_add, Finset.sum_add_distrib]
    have h1 :
        (∑ s ∈ Finset.range (j + 1),
          (Nat.choose j s : ℂ) •
            (Polynomial.derivative (Polynomial.derivative^[s] f) *
              Polynomial.derivative^[j - s] g)) =
        ∑ s ∈ Finset.range (j + 2),
          (if s = 0 then 0 else (Nat.choose j (s - 1) : ℂ)) •
            (Polynomial.derivative^[s] f * Polynomial.derivative^[j + 1 - s] g) := by
      symm
      rw [Finset.sum_range_succ', if_pos rfl, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [if_neg (Nat.succ_ne_zero s), Nat.add_sub_cancel, Nat.succ_sub_succ,
        Function.iterate_succ_apply' Polynomial.derivative s f]
    have h2 :
        (∑ s ∈ Finset.range (j + 1),
          (Nat.choose j s : ℂ) •
            (Polynomial.derivative^[s] f *
              Polynomial.derivative (Polynomial.derivative^[j - s] g))) =
        ∑ s ∈ Finset.range (j + 2),
          (if s = j + 1 then 0 else (Nat.choose j s : ℂ)) •
            (Polynomial.derivative^[s] f * Polynomial.derivative^[j + 1 - s] g) := by
      symm
      rw [Finset.sum_range_succ, if_pos rfl, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hslt : s < j + 1 := Finset.mem_range.mp hs
      rw [if_neg (Nat.ne_of_lt hslt)]
      have hsub : j + 1 - s = (j - s) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply' Polynomial.derivative (j - s) g]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [← add_smul]
    congr 1
    have hsle : s ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    cases s with
    | zero =>
      rw [if_pos rfl, if_neg (Nat.succ_ne_zero j).symm, zero_add]
      simp
    | succ s' =>
      by_cases htop : s' + 1 = j + 1
      · have hs' : s' = j := by omega
        rw [hs', if_neg (Nat.succ_ne_zero j), if_pos rfl, add_zero, Nat.add_sub_cancel,
          Nat.choose_self, Nat.choose_self]
      · rw [if_neg (Nat.succ_ne_zero s'), if_neg htop, Nat.add_sub_cancel, Nat.choose_succ_succ]
        push_cast; ring

private noncomputable def diskPoly1D (m j k : ℕ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (j + 1), diskCoeff (m + 2) j k r • Polynomial.X ^ (k - r)

private lemma choose_mul_symm (j r u : ℕ) (hru : r + u ≤ j) :
    Nat.choose j (r + u) * Nat.choose (r + u) u = Nat.choose j r * Nat.choose (j - r) u := by
  apply Nat.mul_right_cancel (Nat.factorial_pos r)
  apply Nat.mul_right_cancel (Nat.factorial_pos u)
  apply Nat.mul_right_cancel (Nat.factorial_pos (j - (r + u)))
  have h1 : Nat.choose j (r + u) * (r + u).factorial * (j - (r + u)).factorial = j.factorial :=
    Nat.choose_mul_factorial_mul_factorial hru
  have h2 : Nat.choose (r + u) u * u.factorial * r.factorial = (r + u).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ r + u)
    have hsub : r + u - u = r := by omega
    rwa [hsub] at h
  have h3 : Nat.choose j r * r.factorial * (j - r).factorial = j.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ j)
  have h4 : Nat.choose (j - r) u * u.factorial * (j - (r + u)).factorial = (j - r).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : u ≤ j - r)
    have hsub : j - r - u = j - (r + u) := by omega
    rwa [hsub] at h
  calc
    Nat.choose j (r + u) * Nat.choose (r + u) u * r.factorial * u.factorial *
        (j - (r + u)).factorial
      = Nat.choose j (r + u) * (Nat.choose (r + u) u * u.factorial * r.factorial) *
        (j - (r + u)).factorial := by ring
    _ = Nat.choose j (r + u) * (r + u).factorial * (j - (r + u)).factorial := by rw [h2]
    _ = j.factorial := h1
    _ = Nat.choose j r * r.factorial * (j - r).factorial := h3.symm
    _ = Nat.choose j r * r.factorial *
        (Nat.choose (j - r) u * u.factorial * (j - (r + u)).factorial) := by rw [h4]
    _ = Nat.choose j r * Nat.choose (j - r) u * r.factorial * u.factorial *
        (j - (r + u)).factorial := by ring

private lemma vandermonde_coeff_identity (m j k r : ℕ) (hjk : j ≤ k) (hr : r ≤ j) :
    (((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
      ∑ u ∈ Finset.range (j - r + 1),
        (Nat.choose j (r + u) : ℂ) * (Nat.choose (r + u) u : ℂ) *
          (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
          ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ)) =
      ((Nat.choose j r * Nat.choose k r : ℕ) : ℂ) / ((Nat.choose (j + k + m) r : ℕ) : ℂ) := by
  have hcv :
      (∑ u ∈ Finset.range (j - r + 1),
        Nat.choose (j - r) u * Nat.choose (k + m) (k - r - u)) =
      Nat.choose (j + k + m - r) (k - r) := by
    have hv := Nat.add_choose_eq (j - r) (k + m) (k - r)
    have hN : (j - r) + (k + m) = j + k + m - r := by omega
    rw [hN] at hv
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hle : j - r ≤ k - r := by omega
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun u hu hnot => ?_
    have hgt : j - r < u := by
      have := Finset.mem_range.mp hu
      have := mt Finset.mem_range.mpr hnot
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]
  have hcvC :
      (∑ u ∈ Finset.range (j - r + 1),
        ((Nat.choose (j - r) u : ℕ) : ℂ) * ((Nat.choose (k + m) (k - r - u) : ℕ) : ℂ)) =
      ((Nat.choose (j + k + m - r) (k - r) : ℕ) : ℂ) := by
    exact_mod_cast hcv
  have hterm : ∀ u ∈ Finset.range (j - r + 1),
      (Nat.choose j (r + u) : ℂ) * (Nat.choose (r + u) u : ℂ) *
        (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
        ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ)) =
      (((Nat.choose j r : ℕ) : ℂ) * (k.factorial : ℂ) * ((m + j).factorial : ℂ) /
          ((k + m).factorial : ℂ)) *
        (((Nat.choose (j - r) u : ℕ) : ℂ) * ((Nat.choose (k + m) (k - r - u) : ℕ) : ℂ)) := by
    intro u hu
    have hule : u ≤ j - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have h1 : Nat.choose j (r + u) * Nat.choose (r + u) u =
        Nat.choose j r * Nat.choose (j - r) u :=
      choose_mul_symm j r u (by omega)
    have h2 : Nat.choose (k + m) (k - r - u) * (k - r - u).factorial * (m + (r + u)).factorial =
        (k + m).factorial := by
      have hsub : k + m - (k - r - u) = m + (r + u) := by omega
      conv_lhs => rw [← hsub]
      exact Nat.choose_mul_factorial_mul_factorial (by omega : k - r - u ≤ k + m)
    have h1C : ((Nat.choose j (r + u) : ℕ) : ℂ) * ((Nat.choose (r + u) u : ℕ) : ℂ) =
        ((Nat.choose j r : ℕ) : ℂ) * ((Nat.choose (j - r) u : ℕ) : ℂ) := by exact_mod_cast h1
    have h2C : ((Nat.choose (k + m) (k - r - u) : ℕ) : ℂ) *
        ((k - (r + u)).factorial : ℂ) * ((m + (r + u)).factorial : ℂ) =
        ((k + m).factorial : ℂ) := by
      have heq : k - r - u = k - (r + u) := by omega
      rw [← heq]
      exact_mod_cast h2
    have hd1 : ((k - (r + u)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd2 : ((m + (r + u)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd3 : ((k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hd1, hd2, hd3]
    calc
      ((Nat.choose j (r + u) : ℕ) : ℂ) * ((Nat.choose (r + u) u : ℕ) : ℂ) *
          (k.factorial : ℂ) * ((m + j).factorial : ℂ) * ((k + m).factorial : ℂ)
        = ((Nat.choose j r : ℕ) : ℂ) * ((Nat.choose (j - r) u : ℕ) : ℂ) *
          (k.factorial : ℂ) * ((m + j).factorial : ℂ) *
          (((Nat.choose (k + m) (k - r - u) : ℕ) : ℂ) *
            ((k - (r + u)).factorial : ℂ) * ((m + (r + u)).factorial : ℂ)) := by
          rw [h1C, h2C]
      _ = (k.factorial : ℂ) * ((k - (r + u)).factorial : ℂ) * ((m + j).factorial : ℂ) *
          ((m + (r + u)).factorial : ℂ) * ((Nat.choose j r : ℕ) : ℂ) *
          ((Nat.choose (j - r) u : ℕ) : ℂ) * ((Nat.choose (k + m) (k - r - u) : ℕ) : ℂ) := by
          ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hcvC]
  have hf1 : ((k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((j + k + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcN : ((Nat.choose (j + k + m) r : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hck : Nat.choose k r * r.factorial * (k - r).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hcNr : Nat.choose (j + k + m) r * r.factorial * (j + k + m - r).factorial =
      (j + k + m).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  have hcCV : Nat.choose (j + k + m - r) (k - r) * (k - r).factorial * (m + j).factorial =
      (j + k + m - r).factorial := by
    have hsub : j + k + m - r - (k - r) = m + j := by omega
    conv_lhs => rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hident :
      (k.factorial * (m + j).factorial * Nat.choose (j + k + m - r) (k - r)) *
        Nat.choose (j + k + m) r =
      Nat.choose k r * (j + k + m).factorial := by
    apply Nat.mul_right_cancel (Nat.factorial_pos r)
    apply Nat.mul_right_cancel (Nat.factorial_pos (k - r))
    calc
      (k.factorial * (m + j).factorial * Nat.choose (j + k + m - r) (k - r)) *
          Nat.choose (j + k + m) r * r.factorial * (k - r).factorial
        = k.factorial * (Nat.choose (j + k + m) r * r.factorial *
            (Nat.choose (j + k + m - r) (k - r) * (k - r).factorial * (m + j).factorial)) := by ring
      _ = (Nat.choose k r * r.factorial * (k - r).factorial) *
            (Nat.choose (j + k + m) r * r.factorial * (j + k + m - r).factorial) := by
            rw [hcCV, hck]
      _ = Nat.choose k r * (j + k + m).factorial * r.factorial * (k - r).factorial := by
            rw [hcNr]; ring
  have hidentC :
      ((k.factorial : ℂ) * ((m + j).factorial : ℂ) *
        ((Nat.choose (j + k + m - r) (k - r) : ℕ) : ℂ)) *
        ((Nat.choose (j + k + m) r : ℕ) : ℂ) =
      ((Nat.choose k r : ℕ) : ℂ) * ((j + k + m).factorial : ℂ) := by exact_mod_cast hident
  field_simp [hf1, hf2, hcN]
  push_cast
  calc
    ((Nat.choose j r : ℕ) : ℂ) * (k.factorial : ℂ) * ((m + j).factorial : ℂ) *
        ((Nat.choose (j + k + m - r) (k - r) : ℕ) : ℂ) * ((Nat.choose (j + k + m) r : ℕ) : ℂ)
      = ((Nat.choose j r : ℕ) : ℂ) *
        (((k.factorial : ℂ) * ((m + j).factorial : ℂ) *
          ((Nat.choose (j + k + m - r) (k - r) : ℕ) : ℂ)) *
          ((Nat.choose (j + k + m) r : ℕ) : ℂ)) := by ring
    _ = ((Nat.choose j r : ℕ) : ℂ) *
        (((Nat.choose k r : ℕ) : ℂ) * ((j + k + m).factorial : ℂ)) := by rw [hidentC]
    _ = ((j + k + m).factorial : ℂ) * (((Nat.choose j r : ℕ) : ℂ) * ((Nat.choose k r : ℕ) : ℂ)) := by
        ring

private lemma diskPoly1D_alt (m j k : ℕ) (hjk : j ≤ k) :
    diskPoly1D m j k =
      ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ)) •
        ∑ s ∈ Finset.range (j + 1),
          ((-1 : ℂ) ^ s * (Nat.choose j s : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - s).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + s).factorial : ℕ) : ℂ))) •
            (Polynomial.X ^ (k - s) * (1 - Polynomial.X : Polynomial ℂ) ^ s) := by
  have hexp : ∀ s : ℕ,
      (Polynomial.X ^ (k - s) * (1 - Polynomial.X : Polynomial ℂ) ^ s) =
      ∑ u ∈ Finset.range (s + 1),
        ((-1 : ℂ) ^ u * (Nat.choose s u : ℂ)) • Polynomial.X ^ (k - s + u) := by
    intro s
    have hbin : (1 - Polynomial.X : Polynomial ℂ) ^ s =
        ∑ u ∈ Finset.range (s + 1),
          ((-1 : ℂ) ^ u * (Nat.choose s u : ℂ)) • Polynomial.X ^ u := by
      have h := add_pow (-Polynomial.X : Polynomial ℂ) 1 s
      rw [add_comm, ← sub_eq_add_neg] at h
      rw [h]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.smul_eq_C_mul]
      simp [map_mul, map_pow]
      ring
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, ← pow_add]
  simp_rw [hexp, Finset.smul_sum, smul_smul]
  have hswap :
      (∑ s ∈ Finset.range (j + 1), ∑ u ∈ Finset.range (s + 1),
        ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
          ((-1 : ℂ) ^ s * (Nat.choose j s : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - s).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + s).factorial : ℕ) : ℂ)) *
            ((-1 : ℂ) ^ u * (Nat.choose s u : ℂ)))) • (Polynomial.X ^ (k - s + u) : Polynomial ℂ)) =
      ∑ r ∈ Finset.range (j + 1),
        (∑ u ∈ Finset.range (j - r + 1),
          ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ)) *
          ((-1 : ℂ) ^ (r + u) * (Nat.choose j (r + u) : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ)) *
            ((-1 : ℂ) ^ u * (Nat.choose (r + u) u : ℂ)))) • Polynomial.X ^ (k - r) := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨s, u⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro ⟨s₁, u₁⟩ hp₁ ⟨s₂, u₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hs : s₁ - u₁ = s₂ - u₂ := congrArg Sigma.fst heq
      have hu : u₁ = u₂ := by
        have h2 := congrArg Sigma.snd heq
        simpa using h2
      subst hu
      have : s₁ = s₂ := by omega
      subst this; rfl
    · intro ⟨r, u⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨r + u, u⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
      · exact Sigma.ext (Nat.add_sub_cancel r u) (HEq.rfl)
    · intro ⟨s, u⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsu : s - u + u = s := by omega
      have hexp' : k - s + u = k - (s - u) := by omega
      rw [hsu, hexp']
  rw [hswap]
  unfold diskPoly1D
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  congr 1
  unfold diskCoeff
  have hsign : ∀ u : ℕ, (-1 : ℂ) ^ (r + u) * (-1 : ℂ) ^ u = (-1 : ℂ) ^ r := by
    intro u
    rw [pow_add, mul_assoc]
    have hsq : (-1 : ℂ) ^ u * (-1 : ℂ) ^ u = 1 := by
      rw [← mul_pow]; norm_num
    rw [hsq, mul_one]
  have hfac :
      (∑ u ∈ Finset.range (j - r + 1),
        (((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (r + u) * (Nat.choose j (r + u) : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ)) *
            ((-1 : ℂ) ^ u * (Nat.choose (r + u) u : ℂ)))) =
      (-1 : ℂ) ^ r *
        ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
          ∑ u ∈ Finset.range (j - r + 1),
            (Nat.choose j (r + u) : ℂ) * (Nat.choose (r + u) u : ℂ) *
              (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
              ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hs := hsign u
    calc
      (((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
          ((-1 : ℂ) ^ (r + u) * (Nat.choose j (r + u) : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ)) *
            ((-1 : ℂ) ^ u * (Nat.choose (r + u) u : ℂ)))
        = ((-1 : ℂ) ^ (r + u) * (-1 : ℂ) ^ u) *
            ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
              ((Nat.choose j (r + u) : ℕ) : ℂ) * ((Nat.choose (r + u) u : ℕ) : ℂ) *
              (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
              ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ))) := by ring
      _ = (-1 : ℂ) ^ r *
            ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
              ((Nat.choose j (r + u) : ℕ) : ℂ) * ((Nat.choose (r + u) u : ℕ) : ℂ) *
              (((k.factorial : ℕ) : ℂ) / (((k - (r + u)).factorial : ℕ) : ℂ)) *
              ((((m + j).factorial : ℕ) : ℂ) / (((m + (r + u)).factorial : ℕ) : ℂ))) := by rw [hs]
      _ = _ := by ring
  rw [hfac, vandermonde_coeff_identity m j k r hjk hrle]
  have hsub2 : j + k + (m + 2) - 2 = j + k + m := by omega
  rw [hsub2]
  push_cast
  ring

private lemma diskPoly1D_rodrigues (m j k : ℕ) (hjk : j ≤ k) :
    (1 - Polynomial.X) ^ m * diskPoly1D m j k =
      ((-1 : ℂ) ^ j * (((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ)) •
        Polynomial.derivative^[j] (Polynomial.X ^ k * (1 - Polynomial.X) ^ (m + j)) := by
  rw [diskPoly1D_alt m j k hjk, iter_deriv_mul, mul_smul_comm, Finset.mul_sum, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [iter_deriv_X_pow s k, if_pos (by omega : s ≤ k),
    iter_deriv_one_sub_X_pow (j - s) (m + j), if_pos (by omega : j - s ≤ m + j)]
  have hsub : m + j - (j - s) = m + s := by omega
  rw [hsub, smul_mul_smul_comm, smul_smul, smul_smul, mul_smul_comm, smul_smul]
  have hpow : (1 - Polynomial.X : Polynomial ℂ) ^ m *
      (Polynomial.X ^ (k - s) * (1 - Polynomial.X) ^ s) =
      Polynomial.X ^ (k - s) * (1 - Polynomial.X) ^ (m + s) := by
    rw [pow_add]; ring
  rw [hpow]
  congr 1
  have hsign : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j - s) = (-1 : ℂ) ^ s := by
    have hsplit : j = (j - s) + s := by omega
    conv_lhs => arg 1; rw [hsplit, pow_add]
    have hsq : (-1 : ℂ) ^ (j - s) * (-1 : ℂ) ^ (j - s) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : ℂ) ^ (j - s) * (-1 : ℂ) ^ s * (-1 : ℂ) ^ (j - s)
        = ((-1 : ℂ) ^ (j - s) * (-1 : ℂ) ^ (j - s)) * (-1 : ℂ) ^ s := by ring
      _ = 1 * (-1 : ℂ) ^ s := by rw [hsq]
      _ = (-1 : ℂ) ^ s := one_mul _
  calc
    (((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
        ((-1 : ℂ) ^ s * (Nat.choose j s : ℂ) *
          (((k.factorial : ℕ) : ℂ) / (((k - s).factorial : ℕ) : ℂ)) *
          ((((m + j).factorial : ℕ) : ℂ) / (((m + s).factorial : ℕ) : ℂ)))
      = (-1 : ℂ) ^ s *
          ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
            (Nat.choose j s : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - s).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + s).factorial : ℕ) : ℂ))) := by ring
    _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (j - s)) *
          ((((k + m).factorial : ℕ) : ℂ) / (((j + k + m).factorial : ℕ) : ℂ) *
            (Nat.choose j s : ℂ) *
            (((k.factorial : ℕ) : ℂ) / (((k - s).factorial : ℕ) : ℂ)) *
            ((((m + j).factorial : ℕ) : ℂ) / (((m + s).factorial : ℕ) : ℂ))) := by rw [hsign]
    _ = _ := by ring

/-! ### 5. Exact Value at `e0` (Conjuncts 3 & 4) -/

private lemma sum_diskCoeff_closed (n : ℕ) (hn2 : 2 ≤ n) (j k : ℕ) :
    (∑ r ∈ Finset.range (min j k + 1), diskCoeff n j k r) =
      (((j + n - 2).factorial * (k + n - 2).factorial : ℕ) : ℂ) /
        (((n - 2).factorial * (j + k + n - 2).factorial : ℕ) : ℂ) := by
  have hle : ∀ j' k' : ℕ, j' ≤ k' →
      (∑ r ∈ Finset.range (j' + 1), diskCoeff n j' k' r) =
        (((j' + n - 2).factorial * (k' + n - 2).factorial : ℕ) : ℂ) /
          (((n - 2).factorial * (j' + k' + n - 2).factorial : ℕ) : ℂ) := by
    intro j' k' hjk
    set m := n - 2
    have hn : m + 2 = n := by omega
    have hev := congrArg (Polynomial.eval (1 : ℂ)) (diskPoly1D_alt m j' k' hjk)
    simp only [diskPoly1D, Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_one, one_pow, mul_one, sub_self] at hev
    rw [hn] at hev
    rw [hev, Finset.sum_eq_single 0]
    · simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
        add_zero, mul_one]
      have hfk : (k'.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfN : ((j' + k' + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hj' : j' + n - 2 = m + j' := by omega
      have hk' : k' + n - 2 = k' + m := by omega
      have hjk' : j' + k' + n - 2 = j' + k' + m := by omega
      rw [hj', hk', hjk']
      push_cast
      field_simp [hfk, hfm, hfN]
    · intro s _ hs0
      rw [zero_pow hs0, mul_zero, mul_zero]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ j')))
  by_cases h : j ≤ k
  · rw [min_eq_left h]
    exact hle j k h
  · have hk : k ≤ j := by omega
    rw [min_eq_right hk]
    have hcomm : (∑ r ∈ Finset.range (k + 1), diskCoeff n j k r) =
        ∑ r ∈ Finset.range (k + 1), diskCoeff n k j r :=
      Finset.sum_congr rfl fun r _ => diskCoeff_comm n j k r
    rw [hcomm, hle k j hk]
    have hjk : k + j + n - 2 = j + k + n - 2 := by omega
    rw [hjk, Nat.mul_comm (k + n - 2).factorial]

private lemma evalAt_e0_zonalHarmonic (n : ℕ) (hn1 : 1 ≤ n) (j k : ℕ) :
    evalAt (fun i : Fin n => if i.val = 0 then (1 : ℂ) else 0) (zonalHarmonic n j k hn1) =
      ∑ r ∈ Finset.range (min j k + 1), diskCoeff n j k r := by
  unfold zonalHarmonic evalAt
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hz : MvPolynomial.eval
        (Sum.elim (fun i : Fin n => if i.val = 0 then (1 : ℂ) else 0)
          (fun i : Fin n => starRingEnd ℂ (if i.val = 0 then (1 : ℂ) else 0)))
        (zVar (⟨0, hn1⟩ : Fin n)) = 1 := by
    simp [zVar]
  have hzb : MvPolynomial.eval
        (Sum.elim (fun i : Fin n => if i.val = 0 then (1 : ℂ) else 0)
          (fun i : Fin n => starRingEnd ℂ (if i.val = 0 then (1 : ℂ) else 0)))
        (zbarVar (⟨0, hn1⟩ : Fin n)) = 1 := by
    simp [zbarVar]
  have hnorm : MvPolynomial.eval
        (Sum.elim (fun i : Fin n => if i.val = 0 then (1 : ℂ) else 0)
          (fun i : Fin n => starRingEnd ℂ (if i.val = 0 then (1 : ℂ) else 0)))
        (normSqPoly n) = 1 := by
    unfold normSqPoly
    rw [map_sum]
    rw [Finset.sum_eq_single (⟨0, hn1⟩ : Fin n)]
    · simp [zVar, zbarVar]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [zVar, zbarVar, hne]
    · intro h0; exact False.elim (h0 (Finset.mem_univ _))
  simp only [map_mul, map_pow, hz, hzb, hnorm, one_pow, mul_one]
  rfl

private lemma val0_eq_dim_mul_eig (n : ℕ) (hn2 : 2 ≤ n) (j k : ℕ) :
    (((j + n - 2).factorial * (k + n - 2).factorial : ℕ) : ℂ) /
      (((n - 2).factorial * (j + k + n - 2).factorial : ℕ) : ℂ) =
    (complexHarmonicDim n j k : ℂ) * funkHeckeMonomEig n j k j k := by
  unfold funkHeckeMonomEig
  rw [if_pos ⟨by omega, le_rfl⟩, Nat.sub_self, Nat.factorial_zero, one_mul]
  have hdim : (complexHarmonicDim n j k : ℂ) * ((n - 1 : ℕ) : ℂ) =
      ((j + k + n - 1 : ℕ) : ℂ) * ((Nat.choose (j + n - 2) (n - 2) : ℕ) : ℂ) *
        ((Nat.choose (k + n - 2) (n - 2) : ℕ) : ℂ) := by
    exact_mod_cast complexHarmonicDim_mul n hn2 j k
  have hn1pos : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((n - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((j + k + n - 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((n - 1 + j + k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcj : Nat.choose (j + n - 2) (n - 2) * (n - 2).factorial * j.factorial =
      (j + n - 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - 2 ≤ j + n - 2)
    have hsub : j + n - 2 - (n - 2) = j := by omega
    rwa [hsub] at h
  have hck : Nat.choose (k + n - 2) (n - 2) * (n - 2).factorial * k.factorial =
      (k + n - 2).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - 2 ≤ k + n - 2)
    have hsub : k + n - 2 - (n - 2) = k := by omega
    rwa [hsub] at h
  have hfn1 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    have heq : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [heq, Nat.factorial_succ]
    rw [heq]
  have hftop : (n - 1 + j + k).factorial = (j + k + n - 1) * (j + k + n - 2).factorial := by
    have heq : n - 1 + j + k = (j + k + n - 2) + 1 := by omega
    have heq2 : j + k + n - 1 = (j + k + n - 2) + 1 := by omega
    rw [heq, heq2, Nat.factorial_succ]
  have hcjC : ((Nat.choose (j + n - 2) (n - 2) : ℕ) : ℂ) * ((n - 2).factorial : ℂ) *
      (j.factorial : ℂ) = ((j + n - 2).factorial : ℂ) := by exact_mod_cast hcj
  have hckC : ((Nat.choose (k + n - 2) (n - 2) : ℕ) : ℂ) * ((n - 2).factorial : ℂ) *
      (k.factorial : ℂ) = ((k + n - 2).factorial : ℂ) := by exact_mod_cast hck
  have hfn1C : ((n - 1).factorial : ℂ) = ((n - 1 : ℕ) : ℂ) * ((n - 2).factorial : ℂ) := by
    exact_mod_cast hfn1
  have hftopC : ((n - 1 + j + k).factorial : ℂ) =
      ((j + k + n - 1 : ℕ) : ℂ) * ((j + k + n - 2).factorial : ℂ) := by
    exact_mod_cast hftop
  push_cast
  field_simp [hf1, hf2, hf3]
  apply mul_right_cancel₀ hn1pos
  calc
    ((j + n - 2).factorial : ℂ) * ((k + n - 2).factorial : ℂ) *
        ((n - 1 + j + k).factorial : ℂ) * ((n - 1 : ℕ) : ℂ)
      = (((Nat.choose (j + n - 2) (n - 2) : ℕ) : ℂ) * ((n - 2).factorial : ℂ) * (j.factorial : ℂ)) *
        (((Nat.choose (k + n - 2) (n - 2) : ℕ) : ℂ) * ((n - 2).factorial : ℂ) * (k.factorial : ℂ)) *
        (((j + k + n - 1 : ℕ) : ℂ) * ((j + k + n - 2).factorial : ℂ)) * ((n - 1 : ℕ) : ℂ) := by
        rw [hcjC, hckC, hftopC]
    _ = (((j + k + n - 1 : ℕ) : ℂ) * ((Nat.choose (j + n - 2) (n - 2) : ℕ) : ℂ) *
          ((Nat.choose (k + n - 2) (n - 2) : ℕ) : ℂ)) *
        (((n - 1 : ℕ) : ℂ) * ((n - 2).factorial : ℂ)) *
        (j.factorial : ℂ) * (k.factorial : ℂ) *
        ((n - 2).factorial : ℂ) * ((j + k + n - 2).factorial : ℂ) := by ring
    _ = ((complexHarmonicDim n j k : ℂ) * ((n - 1 : ℕ) : ℂ)) *
        ((n - 1).factorial : ℂ) * (j.factorial : ℂ) * (k.factorial : ℂ) *
        ((n - 2).factorial : ℂ) * ((j + k + n - 2).factorial : ℂ) := by
        rw [hdim, hfn1C]
    _ = ((n - 2).factorial : ℂ) * ((j + k + n - 2).factorial : ℂ) *
        (complexHarmonicDim n j k : ℂ) * ((n - 1).factorial : ℂ) * (j.factorial : ℂ) *
        (k.factorial : ℂ) * ((n - 1 : ℕ) : ℂ) := by ring

/-! ### 6. Spherical Integral Reduction & Disk-Polynomial Integral Formula (Conjunct 6) -/

private noncomputable def sphereWeight (n : ℕ) (m : (Fin n ⊕ Fin n) →₀ ℕ) : ℂ :=
  if ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) then
    (((n - 1).factorial : ℂ) * ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ)) /
      (((n - 1 + ∑ i : Fin n, m (Sum.inl i)).factorial : ℂ))
  else 0

private lemma sphereInt_eq_sum {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (s : Finset ((Fin n ⊕ Fin n) →₀ ℕ)) (hs : P.support ⊆ s) :
    sphereInt P = ∑ m ∈ s, P.coeff m * sphereWeight n m := by
  unfold sphereInt sphereWeight
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

private lemma sphereInt_zero {n : ℕ} : sphereInt (n := n) 0 = 0 := by
  simp [sphereInt]

private lemma sphereInt_add {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (P + Q) = sphereInt P + sphereInt Q := by
  classical
  rw [sphereInt_eq_sum (P + Q) (P.support ∪ Q.support) MvPolynomial.support_add,
    sphereInt_eq_sum P (P.support ∪ Q.support) Finset.subset_union_left,
    sphereInt_eq_sum Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

private lemma sphereInt_smul {n : ℕ} (c : ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (c • P) = c * sphereInt P := by
  rw [sphereInt_eq_sum (c • P) P.support MvPolynomial.support_smul,
    sphereInt_eq_sum P P.support (Finset.Subset.refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma sphereInt_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (∑ i ∈ s, f i) = ∑ i ∈ s, sphereInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sphereInt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, sphereInt_add, ih, Finset.sum_insert ha]

private lemma sphereInt_monomial {n : ℕ} (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    sphereInt (MvPolynomial.monomial m c) = c * sphereWeight n m := by
  by_cases hc : c = 0
  · subst hc; simp [sphereInt_zero]
  · unfold sphereInt sphereWeight
    rw [MvPolynomial.support_monomial, if_neg hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private lemma sphereInt_normSqPoly_mul {n : ℕ} (hn1 : 1 ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (normSqPoly n * P) = sphereInt P := by
  induction P using MvPolynomial.induction_on' with
  | add p q ihp ihq =>
    rw [mul_add, sphereInt_add, ihp, ihq, sphereInt_add]
  | monomial m c =>
    unfold normSqPoly
    rw [Finset.sum_mul, sphereInt_sum, sphereInt_monomial]
    have hterm : ∀ i : Fin n,
        zVar i * zbarVar i * MvPolynomial.monomial m c =
        MvPolynomial.monomial
          ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
            (Fin n ⊕ Fin n) →₀ ℕ) c := by
      intro i
      unfold zVar zbarVar
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, one_mul]
      congr 1
      rw [add_comm (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) m, add_assoc]
    simp_rw [hterm, sphereInt_monomial, ← Finset.mul_sum]
    congr 1
    unfold sphereWeight
    by_cases hdiag : ∀ l : Fin n, m (Sum.inl l) = m (Sum.inr l)
    · rw [if_pos hdiag]
      have hdiag' : ∀ i : Fin n,
          ∀ l : Fin n,
            ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
              (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l) =
            ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
              (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr l) := by
        intro i l
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
          Sum.inr.injEq, reduceCtorEq, ite_false, add_zero]
        rw [hdiag l]
      have hsum_i : ∀ i : Fin n,
          (∑ l : Fin n,
            ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
              (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l)) =
          (∑ l : Fin n, m (Sum.inl l)) + 1 := by
        intro i
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
          reduceCtorEq, ite_false, add_zero, Finset.sum_add_distrib]
        simp
      have hprod_i : ∀ i : Fin n,
          (∏ l : Fin n,
            ((((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
              (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l)).factorial : ℂ)) =
          ((m (Sum.inl i) + 1 : ℕ) : ℂ) * ∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ) := by
        intro i
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
            (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl i) = m (Sum.inl i) + 1 := by simp
        rw [hi, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl fun l hl => ?_
        have hne : l ≠ i := Finset.ne_of_mem_erase hl
        congr 2
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
          reduceCtorEq, ite_false, add_zero, Ne.symm hne]
      have hterm_i : ∀ i : Fin n,
          (if ∀ l : Fin n,
              ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
                (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l) =
              ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
                (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inr l) then
            (((n - 1).factorial : ℂ) *
              ∏ l : Fin n,
                ((((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
                  (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l)).factorial : ℂ)) /
              (((n - 1 + ∑ l : Fin n,
                ((m + Finsupp.single (Sum.inl i) (1 : ℕ) + Finsupp.single (Sum.inr i) (1 : ℕ)) :
                  (Fin n ⊕ Fin n) →₀ ℕ) (Sum.inl l)).factorial : ℂ))
          else 0) =
          (((n - 1).factorial : ℂ) *
            (((m (Sum.inl i) + 1 : ℕ) : ℂ) * ∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ))) /
            (((n - 1 + ((∑ l : Fin n, m (Sum.inl l)) + 1)).factorial : ℂ)) := by
        intro i
        rw [if_pos (hdiag' i), hsum_i i, hprod_i i]
      rw [Finset.sum_congr rfl fun i _ => hterm_i i]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      set d := ∑ l : Fin n, m (Sum.inl l)
      have hpull :
          (∑ i : Fin n,
            (((n - 1).factorial : ℂ) *
              (((m (Sum.inl i) + 1 : ℕ) : ℂ) * ∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ)))) =
          ((d + n : ℕ) : ℂ) *
            (((n - 1).factorial : ℂ) * ∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ)) := by
        have hrew : ∀ i : Fin n,
            (((n - 1).factorial : ℂ) *
              (((m (Sum.inl i) + 1 : ℕ) : ℂ) * ∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ))) =
            ((m (Sum.inl i) + 1 : ℕ) : ℂ) *
              (((n - 1).factorial : ℂ) * ∏ l : Fin n, ((m (Sum.inl l)).factorial : ℂ)) :=
          fun i => by ring
        simp_rw [hrew, ← Finset.sum_mul]
        congr 1
        have hnat : (∑ i : Fin n, (m (Sum.inl i) + 1)) = d + n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp [d]
        exact_mod_cast hnat
      rw [hpull]
      have hfac : (n - 1 + (d + 1)).factorial = (d + n) * (n - 1 + d).factorial := by
        have heq : n - 1 + (d + 1) = (n - 1 + d) + 1 := by omega
        have heq2 : d + n = (n - 1 + d) + 1 := by omega
        rw [heq, heq2, Nat.factorial_succ]
      rw [hfac, Nat.cast_mul]
      have hdn : ((d + n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hdn]
    · rw [if_neg hdiag]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro h
      apply hdiag
      intro l
      have hl := h l
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, ite_false, add_zero] at hl
      omega

private lemma sphereInt_normSqPoly_pow_mul {n : ℕ} (hn1 : 1 ≤ n) (r : ℕ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    sphereInt (P * normSqPoly n ^ r) = sphereInt P := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_comm (P * normSqPoly n ^ r), sphereInt_normSqPoly_mul hn1, ih]

private lemma sphereInt_z0_pow {n : ℕ} (hn1 : 1 ≤ n) (p q : ℕ) :
    sphereInt (zVar ⟨0, hn1⟩ ^ p * zbarVar ⟨0, hn1⟩ ^ q) =
      if p = q then
        (((n - 1).factorial * p.factorial : ℕ) : ℂ) / (((n - 1 + p).factorial : ℕ) : ℂ)
      else 0 := by
  set mu : (Fin n ⊕ Fin n) →₀ ℕ :=
    Finsupp.single (Sum.inl (⟨0, hn1⟩ : Fin n)) p +
    Finsupp.single (Sum.inr (⟨0, hn1⟩ : Fin n)) q
  have hm : zVar ⟨0, hn1⟩ ^ p * zbarVar ⟨0, hn1⟩ ^ q = MvPolynomial.monomial mu 1 := by
    unfold zVar zbarVar
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      one_mul]
  rw [hm, sphereInt_monomial, one_mul]
  unfold sphereWeight
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos, if_pos rfl]
    · have hprod : (∏ i : Fin n, ((mu (Sum.inl i)).factorial : ℂ)) = (p.factorial : ℂ) := by
        rw [Finset.prod_eq_single (⟨0, hn1⟩ : Fin n)]
        · simp [mu]
        · intro i _ hi
          simp [mu, Ne.symm hi]
        · intro h0; exact False.elim (h0 (Finset.mem_univ _))
      have hsum : (∑ i : Fin n, mu (Sum.inl i)) = p := by
        rw [Finset.sum_eq_single (⟨0, hn1⟩ : Fin n)]
        · simp [mu]
        · intro i _ hi
          simp [mu, Ne.symm hi]
        · intro h0; exact False.elim (h0 (Finset.mem_univ _))
      rw [hprod, hsum]
      push_cast; rfl
    · intro i
      simp [mu, Finsupp.single_apply]
  · rw [if_neg, if_neg hpq]
    intro h
    have h0 := h ⟨0, hn1⟩
    simp [mu] at h0
    exact hpq h0

private lemma polyConj_zonalHarmonic (n : ℕ) (hn1 : 1 ≤ n) (j k : ℕ) :
    polyConj (zonalHarmonic n j k hn1) =
      ∑ r ∈ Finset.range (min j k + 1),
        diskCoeff n j k r •
          (zbarVar ⟨0, hn1⟩ ^ (j - r) * zVar ⟨0, hn1⟩ ^ (k - r) * normSqPoly n ^ r) := by
  unfold polyConj zonalHarmonic
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, map_mul, MvPolynomial.map_C, MvPolynomial.rename_C]
  change MvPolynomial.C (starRingEnd ℂ (diskCoeff n j k r)) *
      MvPolynomial.rename Sum.swap
        (MvPolynomial.map (starRingEnd ℂ)
          (zVar ⟨0, hn1⟩ ^ (j - r) * zbarVar ⟨0, hn1⟩ ^ (k - r) * normSqPoly n ^ r)) = _
  rw [star_diskCoeff, ← MvPolynomial.smul_eq_C_mul]
  congr 1
  have hz : MvPolynomial.rename Sum.swap
      (MvPolynomial.map (starRingEnd ℂ) (zVar (⟨0, hn1⟩ : Fin n))) = zbarVar ⟨0, hn1⟩ := by
    simp [zVar, zbarVar]
  have hzb : MvPolynomial.rename Sum.swap
      (MvPolynomial.map (starRingEnd ℂ) (zbarVar (⟨0, hn1⟩ : Fin n))) = zVar ⟨0, hn1⟩ := by
    simp [zVar, zbarVar]
  have hnorm : MvPolynomial.rename Sum.swap
      (MvPolynomial.map (starRingEnd ℂ) (normSqPoly n)) = normSqPoly n := by
    unfold normSqPoly
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [zVar, zbarVar, mul_comm]
  simp only [map_mul, map_pow, hz, hzb, hnorm]

private lemma sphereInt_z0_pow_mul_polyConj_zonal (n : ℕ) (hn1 : 1 ≤ n) (j k a b : ℕ) :
    sphereInt (zVar ⟨0, hn1⟩ ^ a * zbarVar ⟨0, hn1⟩ ^ b * polyConj (zonalHarmonic n j k hn1)) =
      if a + k = b + j then
        ∑ r ∈ Finset.range (min j k + 1),
          diskCoeff n j k r *
            ((((n - 1).factorial * (a + k - r).factorial : ℕ) : ℂ) /
              (((n - 1 + (a + k - r)).factorial : ℕ) : ℂ))
      else 0 := by
  rw [polyConj_zonalHarmonic, Finset.mul_sum, sphereInt_sum]
  have hterm : ∀ r ∈ Finset.range (min j k + 1),
      sphereInt (zVar ⟨0, hn1⟩ ^ a * zbarVar ⟨0, hn1⟩ ^ b *
        (diskCoeff n j k r •
          (zbarVar ⟨0, hn1⟩ ^ (j - r) * zVar ⟨0, hn1⟩ ^ (k - r) * normSqPoly n ^ r))) =
      if a + k = b + j then
        diskCoeff n j k r *
          ((((n - 1).factorial * (a + k - r).factorial : ℕ) : ℂ) /
            (((n - 1 + (a + k - r)).factorial : ℕ) : ℂ))
      else 0 := by
    intro r hr
    have hrle : r ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [mul_smul_comm, sphereInt_smul]
    have hrearr :
        zVar ⟨0, hn1⟩ ^ a * zbarVar ⟨0, hn1⟩ ^ b *
          (zbarVar ⟨0, hn1⟩ ^ (j - r) * zVar ⟨0, hn1⟩ ^ (k - r) * normSqPoly n ^ r) =
        (zVar ⟨0, hn1⟩ ^ (a + k - r) * zbarVar ⟨0, hn1⟩ ^ (b + j - r)) * normSqPoly n ^ r := by
      have ha : a + (k - r) = a + k - r := by omega
      have hb : b + (j - r) = b + j - r := by omega
      rw [← ha, ← hb, pow_add, pow_add]; ring
    rw [hrearr, sphereInt_normSqPoly_pow_mul hn1, sphereInt_z0_pow hn1]
    have heq : (a + k - r = b + j - r) ↔ (a + k = b + j) := by omega
    by_cases h : a + k = b + j
    · rw [if_pos (heq.mpr h), if_pos h]
    · rw [if_neg (mt heq.mp h), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  split_ifs
  · rfl
  · simp

private lemma disk_integral_identity (n : ℕ) (hn2 : 2 ≤ n) (j k a b : ℕ) (heq : a + k = b + j) :
    (∑ r ∈ Finset.range (min j k + 1),
      diskCoeff n j k r *
        ((((n - 1).factorial * (a + k - r).factorial : ℕ) : ℂ) /
          (((n - 1 + (a + k - r)).factorial : ℕ) : ℂ))) =
    ((((j + n - 2).factorial * (k + n - 2).factorial : ℕ) : ℂ) /
      (((n - 2).factorial * (j + k + n - 2).factorial : ℕ) : ℂ)) *
      funkHeckeMonomEig n j k a b := by
  have hle : ∀ j' k' a' b' : ℕ, j' ≤ k' → a' + k' = b' + j' →
      (∑ r ∈ Finset.range (j' + 1),
        diskCoeff n j' k' r *
          ((((n - 1).factorial * (a' + k' - r).factorial : ℕ) : ℂ) /
            (((n - 1 + (a' + k' - r)).factorial : ℕ) : ℂ))) =
      ((((j' + n - 2).factorial * (k' + n - 2).factorial : ℕ) : ℂ) /
        (((n - 2).factorial * (j' + k' + n - 2).factorial : ℕ) : ℂ)) *
        funkHeckeMonomEig n j' k' a' b' := by
    intro j' k' a' b' hjk hab
    set m := n - 2
    have hn : m + 2 = n := by omega
    have hLHS :
        (∑ r ∈ Finset.range (j' + 1),
          diskCoeff n j' k' r *
            ((((n - 1).factorial * (a' + k' - r).factorial : ℕ) : ℂ) /
              (((n - 1 + (a' + k' - r)).factorial : ℕ) : ℂ))) =
        ((m + 1 : ℕ) : ℂ) *
          polyInt (Polynomial.X ^ a' * ((1 - Polynomial.X) ^ m * diskPoly1D m j' k')) := by
      unfold diskPoly1D
      rw [Finset.mul_sum, Finset.mul_sum, polyInt_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [mul_smul_comm, mul_smul_comm, polyInt_smul]
      have hpow : Polynomial.X ^ a' * ((1 - Polynomial.X : Polynomial ℂ) ^ m *
          Polynomial.X ^ (k' - r)) =
          Polynomial.X ^ (a' + k' - r) * (1 - Polynomial.X) ^ m := by
        have hex : a' + (k' - r) = a' + k' - r := by omega
        rw [← hex, pow_add]; ring
      rw [hpow, polyInt_beta, hn]
      have hfn1 : (n - 1).factorial = (m + 1) * m.factorial := by
        have h1 : n - 1 = m + 1 := by omega
        rw [h1, Nat.factorial_succ]
      have hden : a' + k' - r + m + 1 = n - 1 + (a' + k' - r) := by omega
      rw [hden, hfn1]
      push_cast; ring
    rw [hLHS, diskPoly1D_rodrigues m j' k' hjk, mul_smul_comm, polyInt_smul,
      polyInt_iter_ibp j' _ _ (iter_deriv_vanish_01 j' k' m hjk), iter_deriv_X_pow j' a']
    unfold funkHeckeMonomEig
    by_cases haj : j' ≤ a'
    · rw [if_pos haj, if_pos ⟨hab, haj⟩, smul_mul_assoc, polyInt_smul]
      have hpow2 : Polynomial.X ^ (a' - j') *
          (Polynomial.X ^ k' * (1 - Polynomial.X : Polynomial ℂ) ^ (m + j')) =
          Polynomial.X ^ b' * (1 - Polynomial.X) ^ (m + j') := by
        have hb : a' - j' + k' = b' := by omega
        rw [← mul_assoc, ← pow_add, hb]
      rw [hpow2, polyInt_beta]
      have hsign : (-1 : ℂ) ^ j' * (-1 : ℂ) ^ j' = 1 := by
        rw [← mul_pow]; norm_num
      have hfn1 : (n - 1).factorial = (m + 1) * m.factorial := by
        have h1 : n - 1 = m + 1 := by omega
        rw [h1, Nat.factorial_succ]
      have hj' : j' + n - 2 = m + j' := by omega
      have hk' : k' + n - 2 = k' + m := by omega
      have hjk' : j' + k' + n - 2 = j' + k' + m := by omega
      have htop : b' + (m + j') + 1 = n - 1 + a' + k' := by omega
      rw [hj', hk', hjk', htop, hfn1]
      have hd1 : ((j' + k' + m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd2 : ((a' - j').factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd3 : ((n - 1 + a' + k').factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd4 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      field_simp [hd1, hd2, hd3, hd4]
      have hsq : ((-1 : ℂ) ^ j') ^ 2 = 1 := by
        rw [sq]; exact hsign
      rw [hsq, one_mul]
    · rw [if_neg haj, if_neg (fun h => haj h.2), zero_mul, polyInt_zero, mul_zero, mul_zero,
        mul_zero, mul_zero]
  by_cases h : j ≤ k
  · rw [min_eq_left h]
    exact hle j k a b h heq
  · have hk : k ≤ j := by omega
    rw [min_eq_right hk]
    have hcomm :
        (∑ r ∈ Finset.range (k + 1),
          diskCoeff n j k r *
            ((((n - 1).factorial * (a + k - r).factorial : ℕ) : ℂ) /
              (((n - 1 + (a + k - r)).factorial : ℕ) : ℂ))) =
        ∑ r ∈ Finset.range (k + 1),
          diskCoeff n k j r *
            ((((n - 1).factorial * (b + j - r).factorial : ℕ) : ℂ) /
              (((n - 1 + (b + j - r)).factorial : ℕ) : ℂ)) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [diskCoeff_comm n j k r, heq]
    rw [hcomm, hle k j b a hk heq.symm]
    have hjk : k + j + n - 2 = j + k + n - 2 := by omega
    rw [hjk, Nat.mul_comm (k + n - 2).factorial]
    congr 1
    unfold funkHeckeMonomEig
    have hiff : (b + j = a + k ∧ k ≤ b) ↔ (a + k = b + j ∧ j ≤ a) := by omega
    by_cases hcond : a + k = b + j ∧ j ≤ a
    · rw [if_pos (hiff.mpr hcond), if_pos hcond]
      have hsub : b - k = a - j := by omega
      have htop : n - 1 + b + j = n - 1 + a + k := by omega
      rw [hsub, htop, mul_assoc (n - 1).factorial, mul_assoc (n - 1).factorial,
        Nat.mul_comm b.factorial]
    · rw [if_neg (mt hiff.mp hcond), if_neg hcond]

/-! ### 7. Reproducing Kernel Projection (Conjunct 5) -/

private lemma funkHeckeEig_eq_sum (n j k : ℕ) (K : MvPolynomial (Fin 2) ℂ)
    (s : Finset (Fin 2 →₀ ℕ)) (hs : K.support ⊆ s) :
    funkHeckeEig n j k K = ∑ m ∈ s, K.coeff m * funkHeckeMonomEig n j k (m 0) (m 1) := by
  unfold funkHeckeEig
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

private lemma funkHeckeEig_zero (n j k : ℕ) : funkHeckeEig n j k 0 = 0 := by
  simp [funkHeckeEig]

private lemma funkHeckeEig_add (n j k : ℕ) (K₁ K₂ : MvPolynomial (Fin 2) ℂ) :
    funkHeckeEig n j k (K₁ + K₂) = funkHeckeEig n j k K₁ + funkHeckeEig n j k K₂ := by
  classical
  rw [funkHeckeEig_eq_sum n j k (K₁ + K₂) (K₁.support ∪ K₂.support) MvPolynomial.support_add,
    funkHeckeEig_eq_sum n j k K₁ (K₁.support ∪ K₂.support) Finset.subset_union_left,
    funkHeckeEig_eq_sum n j k K₂ (K₁.support ∪ K₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

private lemma funkHeckeEig_smul (n j k : ℕ) (c : ℂ) (K : MvPolynomial (Fin 2) ℂ) :
    funkHeckeEig n j k (c • K) = c * funkHeckeEig n j k K := by
  rw [funkHeckeEig_eq_sum n j k (c • K) K.support MvPolynomial.support_smul,
    funkHeckeEig_eq_sum n j k K K.support (Finset.Subset.refl _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private lemma funkHeckeEig_sum {ι : Type*} (n j k : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) ℂ) :
    funkHeckeEig n j k (∑ i ∈ s, f i) = ∑ i ∈ s, funkHeckeEig n j k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [funkHeckeEig_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, funkHeckeEig_add, ih, Finset.sum_insert ha]

private lemma funkHeckeEig_X_pow_mul (n j k a b : ℕ) :
    funkHeckeEig n j k (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      funkHeckeMonomEig n j k a b := by
  have hm : (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      one_mul]
  rw [hm]
  unfold funkHeckeEig
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl, one_mul]
  simp

private lemma funkHeckeEig_diskPoly_eq (n j k j' k' : ℕ) :
    funkHeckeEig n j' k' (diskPoly n j k) =
      ∑ r ∈ Finset.range (min j k + 1),
        diskCoeff n j k r * funkHeckeMonomEig n j' k' (j - r) (k - r) := by
  unfold diskPoly
  rw [funkHeckeEig_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [funkHeckeEig_smul, funkHeckeEig_X_pow_mul]
  rfl

private lemma funkHeckeEig_diskPoly_orthog (n : ℕ) (hn2 : 2 ≤ n) (j k j' k' : ℕ)
    (hne : ¬ (j' = j ∧ k' = k)) :
    funkHeckeEig n j' k' (diskPoly n j k) = 0 := by
  rw [funkHeckeEig_diskPoly_eq]
  by_cases hdiff : j + k' ≠ k + j'
  · refine Finset.sum_eq_zero fun r hr => ?_
    have hrle : r ≤ min j k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    unfold funkHeckeMonomEig
    rw [if_neg (fun h => hdiff (by omega)), mul_zero]
  · push Not at hdiff
    by_cases hlt : j < j'
    · refine Finset.sum_eq_zero fun r _ => ?_
      unfold funkHeckeMonomEig
      rw [if_neg (fun h => by omega), mul_zero]
    · have hjlt : j' < j := by omega
      have horth_le : ∀ j₁ k₁ j₂ k₂ : ℕ, j₁ ≤ k₁ → j₂ < j₁ → j₁ + k₂ = k₁ + j₂ →
          (∑ r ∈ Finset.range (j₁ + 1),
            diskCoeff n j₁ k₁ r * funkHeckeMonomEig n j₂ k₂ (j₁ - r) (k₁ - r)) = 0 := by
        intro j₁ k₁ j₂ k₂ hjk1 hlt12 heq12
        have hjk2 : j₂ ≤ k₂ := by omega
        set m := n - 2
        have hn : m + 2 = n := by omega
        set val0' : ℂ :=
          (((j₂ + n - 2).factorial * (k₂ + n - 2).factorial : ℕ) : ℂ) /
            (((n - 2).factorial * (j₂ + k₂ + n - 2).factorial : ℕ) : ℂ)
        have hval0' : val0' ≠ 0 := by
          apply div_ne_zero <;>
            exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
        apply mul_left_cancel₀ hval0'
        rw [mul_zero, Finset.mul_sum]
        have hsub : ∀ r ∈ Finset.range (j₁ + 1),
            val0' * (diskCoeff n j₁ k₁ r * funkHeckeMonomEig n j₂ k₂ (j₁ - r) (k₁ - r)) =
            diskCoeff n j₁ k₁ r *
              ∑ s ∈ Finset.range (j₂ + 1),
                diskCoeff n j₂ k₂ s *
                  ((((n - 1).factorial * ((j₁ - r) + k₂ - s).factorial : ℕ) : ℂ) /
                    (((n - 1 + ((j₁ - r) + k₂ - s)).factorial : ℕ) : ℂ)) := by
          intro r hr
          have hrle : r ≤ j₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have h1 : val0' * (diskCoeff n j₁ k₁ r * funkHeckeMonomEig n j₂ k₂ (j₁ - r) (k₁ - r)) =
              diskCoeff n j₁ k₁ r * (val0' * funkHeckeMonomEig n j₂ k₂ (j₁ - r) (k₁ - r)) := by ring
          rw [h1]
          congr 1
          have hid := disk_integral_identity n hn2 j₂ k₂ (j₁ - r) (k₁ - r) (by omega)
          rw [min_eq_left hjk2] at hid
          exact hid.symm
        rw [Finset.sum_congr rfl hsub]
        let g : Polynomial ℂ :=
          ∑ s ∈ Finset.range (j₂ + 1),
            diskCoeff n j₂ k₂ s • (Polynomial.X ^ (j₂ - s) : Polynomial ℂ)
        have htoPoly :
            (∑ r ∈ Finset.range (j₁ + 1),
              diskCoeff n j₁ k₁ r *
                ∑ s ∈ Finset.range (j₂ + 1),
                  diskCoeff n j₂ k₂ s *
                    ((((n - 1).factorial * ((j₁ - r) + k₂ - s).factorial : ℕ) : ℂ) /
                      (((n - 1 + ((j₁ - r) + k₂ - s)).factorial : ℕ) : ℂ))) =
            ((m + 1 : ℕ) : ℂ) *
              polyInt (g * ((1 - Polynomial.X) ^ m * diskPoly1D m j₁ k₁)) := by
          unfold diskPoly1D
          rw [Finset.mul_sum, Finset.mul_sum, polyInt_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrle : r ≤ j₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [mul_smul_comm, mul_smul_comm, polyInt_smul]
          dsimp only [g]
          rw [Finset.sum_mul, polyInt_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsle : s ≤ j₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          rw [smul_mul_assoc, polyInt_smul]
          have hpow : Polynomial.X ^ (j₂ - s) *
              ((1 - Polynomial.X : Polynomial ℂ) ^ m * Polynomial.X ^ (k₁ - r)) =
              Polynomial.X ^ ((j₁ - r) + k₂ - s) * (1 - Polynomial.X) ^ m := by
            have hex : (j₂ - s) + (k₁ - r) = (j₁ - r) + k₂ - s := by omega
            rw [← hex, pow_add]; ring
          rw [hpow, polyInt_beta, hn]
          have hfn1 : (n - 1).factorial = (m + 1) * m.factorial := by
            have h1 : n - 1 = m + 1 := by omega
            rw [h1, Nat.factorial_succ]
          have hden : (j₁ - r) + k₂ - s + m + 1 = n - 1 + ((j₁ - r) + k₂ - s) := by omega
          rw [hden, hfn1]
          push_cast; ring
        rw [htoPoly, diskPoly1D_rodrigues m j₁ k₁ hjk1, mul_smul_comm, polyInt_smul,
          polyInt_iter_ibp j₁ g _ (iter_deriv_vanish_01 j₁ k₁ m hjk1)]
        have hdeg : g.natDegree < j₁ := by
          have hle_deg : g.natDegree ≤ j₂ := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro d hd
            dsimp only [g]
            rw [Polynomial.finsetSum_coeff]
            refine Finset.sum_eq_zero fun s _ => ?_
            rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, if_neg (by omega), smul_zero]
          omega
        rw [Polynomial.iterate_derivative_eq_zero hdeg, zero_mul, polyInt_zero, mul_zero,
          mul_zero, mul_zero]
      by_cases hjk : j ≤ k
      · rw [min_eq_left hjk]
        exact horth_le j k j' k' hjk hjlt hdiff
      · have hkj : k ≤ j := by omega
        rw [min_eq_right hkj]
        have hrew :
            (∑ r ∈ Finset.range (k + 1),
              diskCoeff n j k r * funkHeckeMonomEig n j' k' (j - r) (k - r)) =
            ∑ r ∈ Finset.range (k + 1),
              diskCoeff n k j r * funkHeckeMonomEig n k' j' (k - r) (j - r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          rw [diskCoeff_comm n j k r]
          congr 1
          unfold funkHeckeMonomEig
          have hiff : ((j - r) + k' = (k - r) + j' ∧ j' ≤ j - r) ↔
              ((k - r) + j' = (j - r) + k' ∧ k' ≤ k - r) := by omega
          by_cases hc : (j - r) + k' = (k - r) + j' ∧ j' ≤ j - r
          · rw [if_pos hc, if_pos (hiff.mp hc)]
            have h1 : j - r - j' = k - r - k' := by omega
            have h2 : n - 1 + (j - r) + k' = n - 1 + (k - r) + j' := by omega
            rw [h1, h2, mul_assoc (n - 1).factorial, mul_assoc (n - 1).factorial,
              Nat.mul_comm (j - r).factorial]
          · rw [if_neg hc, if_neg (mt hiff.mpr hc)]
        rw [hrew]
        exact horth_le k j k' j' hkj (by omega) (by omega)

/-! ### 8. Main Public Export -/

theorem part5_disk_polynomial_zonal_reproducing_kernel :
    ∀ (n : ℕ) (hn2 : 2 ≤ n) (j k : ℕ),
      let hn1 : 1 ≤ n := by omega;
      let e0 : Fin n → ℂ := fun i => if i.val = 0 then 1 else 0;
      let val0 : ℂ := evalAt e0 (zonalHarmonic n j k hn1);
      IsComplexHarmonic j k (zonalHarmonic n j k hn1) ∧
      complexHarmonicDim n j k * (n - 1) =
        (j + k + n - 1) * Nat.choose (j + n - 2) (n - 2) * Nat.choose (k + n - 2) (n - 2) ∧
      val0 = (complexHarmonicDim n j k : ℂ) * funkHeckeMonomEig n j k j k ∧
      val0 ≠ 0 ∧
      (∀ j' k' : ℕ,
        funkHeckeEig n j' k' (((complexHarmonicDim n j k : ℂ) / val0) • diskPoly n j k) =
          if j' = j ∧ k' = k then 1 else 0) ∧
      (∀ a b : ℕ,
        funkHeckeMonomEig n j k a b =
          sphereInt (zVar ⟨0, hn1⟩ ^ a * zbarVar ⟨0, hn1⟩ ^ b *
            polyConj (zonalHarmonic n j k hn1)) / val0) := by
  intro n hn2 j k
  dsimp only
  have hn1 : 1 ≤ n := by omega
  set e0 : Fin n → ℂ := fun i => if i.val = 0 then 1 else 0
  set val0 : ℂ := evalAt e0 (zonalHarmonic n j k hn1)
  have hval0_closed :
      val0 =
        (((j + n - 2).factorial * (k + n - 2).factorial : ℕ) : ℂ) /
          (((n - 2).factorial * (j + k + n - 2).factorial : ℕ) : ℂ) := by
    change evalAt e0 (zonalHarmonic n j k hn1) = _
    rw [evalAt_e0_zonalHarmonic n hn1 j k, sum_diskCoeff_closed n hn2 j k]
  have hval0_dim : val0 = (complexHarmonicDim n j k : ℂ) * funkHeckeMonomEig n j k j k := by
    rw [hval0_closed]
    exact val0_eq_dim_mul_eig n hn2 j k
  have hval0_ne : val0 ≠ 0 := by
    rw [hval0_closed]
    apply div_ne_zero <;>
      exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  refine ⟨zonalHarmonic_harmonic n hn2 j k hn1,
    complexHarmonicDim_mul n hn2 j k,
    hval0_dim,
    hval0_ne, ?_, ?_⟩
  · intro j' k'
    rw [funkHeckeEig_smul]
    by_cases h : j' = j ∧ k' = k
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, funkHeckeEig_diskPoly_eq, Finset.sum_eq_single 0]
      · rw [diskCoeff_zero, one_mul, Nat.sub_zero, Nat.sub_zero]
        field_simp [hval0_ne]
        exact hval0_dim.symm
      · intro r hr hr0
        have hrle : r ≤ min j' k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        unfold funkHeckeMonomEig
        rw [if_neg (fun hc => by omega), mul_zero]
      · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
    · rw [if_neg h, funkHeckeEig_diskPoly_orthog n hn2 j k j' k' h, mul_zero]
  · intro a b
    rw [sphereInt_z0_pow_mul_polyConj_zonal n hn1 j k a b]
    by_cases hab : a + k = b + j
    · rw [if_pos hab, disk_integral_identity n hn2 j k a b hab, ← hval0_closed]
      field_simp [hval0_ne]
    · rw [if_neg hab, zero_div]
      unfold funkHeckeMonomEig
      rw [if_neg (fun h => hab h.1)]

end OMA.S_mo_232987.Part5

end Part5Section

section Part6Section

/-!
# Flagship `mo-232987` — Part 6: Abstract Complex Schur's Lemma & `U(1)` Center Character Separation

This standalone module proves `part6_schurs_lemma_and_center_separation`:
1. Complex Schur's Lemma (endomorphisms): any `ℂ`-linear self-intertwiner of an irreducible
   finite-dimensional nontrivial complex representation is a unique scalar multiple of the identity.
2. Complex Schur's Lemma (intertwiners): any `ℂ`-linear intertwiner between irreducible complex
   representations is either zero or bijective.
3. Center `U(1)` character separation: the scalar matrix `θ • 1` acts on every polynomial of
   bidegree `(j, k)` by `(starRingEnd ℂ θ) ^ j * θ ^ k`.
-/

namespace OMA.S_mo_232987.Part6

open OMA.S_mo_232987

private lemma schur_endomorphism {G V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [Nontrivial V] (ρ : G → V →ₗ[ℂ] V) (T : V →ₗ[ℂ] V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hcomm : ∀ g : G, T.comp (ρ g) = (ρ g).comp T) :
    ∃! c : ℂ, T = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  have hT_eq : T = c • LinearMap.id := by
    let W : Submodule ℂ V := LinearMap.ker (T - c • LinearMap.id)
    have hW_inv : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W := by
      intro g v hv
      have hTv : T v = c • v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have h1 : T (ρ g v) = ρ g (T v) := LinearMap.congr_fun (hcomm g) v
      rw [h1, hTv, map_smul, sub_self]
    have hW_ne_bot : W ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      intro hbot
      have hvW : v ∈ W := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          hv.apply_eq_smul, sub_self]
      rw [hbot, Submodule.mem_bot] at hvW
      exact hv.2 hvW
    have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne_bot
    ext v
    have hv : v ∈ W := by rw [hW_top]; exact Submodule.mem_top
    have hTv : T v - c • v = 0 := LinearMap.mem_ker.mp hv
    exact sub_eq_zero.mp hTv
  refine ⟨c, hT_eq, ?_⟩
  intro c' hc'
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hT_c : T v = c • v := by rw [hT_eq]; rfl
  have hT_c' : T v = c' • v := by rw [hc']; rfl
  have hsub : (c' - c) • v = 0 := by rw [sub_smul, ← hT_c', ← hT_c, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

private lemma schur_intertwiner {G V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (ρ₁ : G → V₁ →ₗ[ℂ] V₁) (ρ₂ : G → V₂ →ₗ[ℂ] V₂) (T : V₁ →ₗ[ℂ] V₂)
    (hirr₁ : ∀ W : Submodule ℂ V₁, (∀ g : G, ∀ v ∈ W, ρ₁ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hirr₂ : ∀ W : Submodule ℂ V₂, (∀ g : G, ∀ v ∈ W, ρ₂ g v ∈ W) → W = ⊥ ∨ W = ⊤)
    (hcomm : ∀ g : G, T.comp (ρ₁ g) = (ρ₂ g).comp T) :
    T = 0 ∨ Function.Bijective T := by
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker T, ρ₁ g v ∈ LinearMap.ker T := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 : T (ρ₁ g v) = ρ₂ g (T v) := LinearMap.congr_fun (hcomm g) v
    rw [h1, hv, map_zero]
  have hran_inv : ∀ g : G, ∀ w ∈ LinearMap.range T, ρ₂ g w ∈ LinearMap.range T := by
    intro g w hw
    rcases LinearMap.mem_range.mp hw with ⟨v, rfl⟩
    refine LinearMap.mem_range.mpr ⟨ρ₁ g v, ?_⟩
    exact LinearMap.congr_fun (hcomm g) v
  rcases hirr₁ (LinearMap.ker T) hker_inv with hker_bot | hker_top
  · rcases hirr₂ (LinearMap.range T) hran_inv with hran_bot | hran_top
    · left
      ext v
      have hv : T v ∈ LinearMap.range T := LinearMap.mem_range_self T v
      rw [hran_bot, Submodule.mem_bot] at hv
      exact hv
    · right
      exact ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩
  · left
    ext v
    have hv : v ∈ LinearMap.ker T := by rw [hker_top]; exact Submodule.mem_top
    exact LinearMap.mem_ker.mp hv

private lemma unitaryAct_smul_one_inl {n : ℕ} (θ : ℂ) (i : Fin n) :
    (∑ l : Fin n, starRingEnd ℂ ((θ • (1 : Matrix (Fin n) (Fin n) ℂ)) l i) • zVar l) =
      starRingEnd ℂ θ • zVar i := by
  rw [Finset.sum_eq_single i]
  · simp [Matrix.smul_apply]
  · intro l _ hli
    simp [Matrix.smul_apply, hli]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma unitaryAct_smul_one_inr {n : ℕ} (θ : ℂ) (i : Fin n) :
    (∑ l : Fin n, (θ • (1 : Matrix (Fin n) (Fin n) ℂ)) l i • zbarVar l) =
      θ • zbarVar i := by
  rw [Finset.sum_eq_single i]
  · simp [Matrix.smul_apply]
  · intro l _ hli
    simp [Matrix.smul_apply, hli]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma prod_smul_pow {n : ℕ} (c : ℂ) (f : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (e : Fin n → ℕ) :
    (∏ i : Fin n, (c • f i) ^ e i) = (c ^ (∑ i : Fin n, e i)) • (∏ i : Fin n, f i ^ e i) := by
  have h1 : ∀ i : Fin n, (c • f i) ^ e i = MvPolynomial.C (c ^ e i) * f i ^ e i := by
    intro i
    rw [smul_pow, MvPolynomial.smul_eq_C_mul]
  simp_rw [h1]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, MvPolynomial.smul_eq_C_mul]

private lemma unitaryAct_smul_one_monomial {n : ℕ} (θ : ℂ)
    (m : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    unitaryAct (θ • (1 : Matrix (Fin n) (Fin n) ℂ)) (MvPolynomial.monomial m c) =
      ((starRingEnd ℂ θ) ^ (∑ i : Fin n, m (Sum.inl i)) *
        θ ^ (∑ i : Fin n, m (Sum.inr i))) • MvPolynomial.monomial m c := by
  unfold unitaryAct
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, unitaryAct_smul_one_inl, unitaryAct_smul_one_inr]
  rw [prod_smul_pow, prod_smul_pow]
  have hmon : MvPolynomial.monomial m c =
      MvPolynomial.C c * ((∏ i : Fin n, zVar i ^ m (Sum.inl i)) *
        (∏ i : Fin n, zbarVar i ^ m (Sum.inr i))) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type]
    rfl
  rw [hmon, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, mul_comm]

private lemma center_character_separation (n : ℕ) (θ : ℂ) (j k : ℕ)
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) (hY : IsBidegree j k Y) :
    unitaryAct (θ • (1 : Matrix (Fin n) (Fin n) ℂ)) Y =
      ((starRingEnd ℂ θ) ^ j * θ ^ k) • Y := by
  conv_lhs => rw [Y.as_sum]
  unfold unitaryAct
  rw [map_sum]
  have hterm : ∀ m ∈ Y.support,
      MvPolynomial.aeval
        (Sum.elim
          (fun i : Fin n =>
            ∑ l : Fin n, starRingEnd ℂ ((θ • (1 : Matrix (Fin n) (Fin n) ℂ)) l i) • zVar l)
          (fun i : Fin n =>
            ∑ l : Fin n, (θ • (1 : Matrix (Fin n) (Fin n) ℂ)) l i • zbarVar l))
        (MvPolynomial.monomial m (Y.coeff m)) =
      ((starRingEnd ℂ θ) ^ j * θ ^ k) • MvPolynomial.monomial m (Y.coeff m) := by
    intro m hm
    rcases hY m hm with ⟨hj, hk⟩
    have h := unitaryAct_smul_one_monomial θ m (Y.coeff m)
    rw [hj, hk] at h
    exact h
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← Y.as_sum]

theorem part6_schurs_lemma_and_center_separation :
    (∀ {G V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
      (ρ : G → V →ₗ[ℂ] V) (T : V →ₗ[ℂ] V),
      (∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ g : G, T.comp (ρ g) = (ρ g).comp T) →
      ∃! c : ℂ, T = c • LinearMap.id) ∧
    (∀ {G V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
      (ρ₁ : G → V₁ →ₗ[ℂ] V₁) (ρ₂ : G → V₂ →ₗ[ℂ] V₂) (T : V₁ →ₗ[ℂ] V₂),
      (∀ W : Submodule ℂ V₁, (∀ g : G, ∀ v ∈ W, ρ₁ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ W : Submodule ℂ V₂, (∀ g : G, ∀ v ∈ W, ρ₂ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∀ g : G, T.comp (ρ₁ g) = (ρ₂ g).comp T) →
      T = 0 ∨ Function.Bijective T) ∧
    (∀ (n : ℕ) (θ : ℂ) (j k : ℕ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
      IsBidegree j k Y →
      unitaryAct (θ • (1 : Matrix (Fin n) (Fin n) ℂ)) Y =
        ((starRingEnd ℂ θ) ^ j * θ ^ k) • Y) :=
  ⟨fun ρ T hirr hcomm => schur_endomorphism ρ T hirr hcomm,
   fun ρ₁ ρ₂ T hirr₁ hirr₂ hcomm => schur_intertwiner ρ₁ ρ₂ T hirr₁ hirr₂ hcomm,
   center_character_separation⟩

end OMA.S_mo_232987.Part6

end Part6Section

section Part7Section

namespace OMA.S_mo_232987.Part7

/-!
## Part 7: Concrete Complex Spheres `S^1 ⊂ ℂ^1` and `S^3 ⊂ ℂ^2` (Frank–Lieb Prop. 5.2)
-/

/-! ### Section 1: `S^1 ⊂ ℂ^1` Vanishing of `H_{j, k}` (`j, k ≥ 1`) and Fourier Eigenvalues -/

private lemma s1_harmonic_vanish (j k : ℕ) (Y : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hY : IsComplexHarmonic j k Y) : Y = 0 := by
  rcases hY with ⟨hbid, hlap⟩
  let m₀ : (Fin 1 ⊕ Fin 1) →₀ ℕ :=
    Finsupp.single (Sum.inl (0 : Fin 1)) j + Finsupp.single (Sum.inr (0 : Fin 1)) k
  have hm_eq : ∀ m ∈ Y.support, m = m₀ := by
    intro m hm
    rcases hbid m hm with ⟨hmj, hmk⟩
    simp only [Fin.sum_univ_one] at hmj hmk
    ext v
    rcases v with i | i
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [m₀, hmj]
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp [m₀, hmk]
  have hY_mon : Y = MvPolynomial.monomial m₀ (Y.coeff m₀) := by
    ext m
    by_cases hm : m ∈ Y.support
    · have hmeq := hm_eq m hm
      subst hmeq
      simp [MvPolynomial.coeff_monomial]
    · have h0 : Y.coeff m = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0, MvPolynomial.coeff_monomial]
      split_ifs with h
      · subst h
        exact h0.symm
      · rfl
  have hm₀_inr : m₀ (Sum.inr (0 : Fin 1)) = k := by simp [m₀]
  have hm₀_inl :
      ((m₀ - Finsupp.single (Sum.inr (0 : Fin 1)) 1 : (Fin 1 ⊕ Fin 1) →₀ ℕ) (Sum.inl (0 : Fin 1))) = j := by
    simp [m₀]
  have hlap_eq :
      complexLaplacian Y =
        MvPolynomial.monomial
          (m₀ - Finsupp.single (Sum.inr (0 : Fin 1)) 1 - Finsupp.single (Sum.inl (0 : Fin 1)) 1)
          (Y.coeff m₀ * (k : ℂ) * (j : ℂ)) := by
    rw [hY_mon, complexLaplacian, Fin.sum_univ_one]
    rw [MvPolynomial.pderiv_monomial, hm₀_inr, MvPolynomial.pderiv_monomial, hm₀_inl]
    simp [MvPolynomial.coeff_monomial]
  rw [hlap_eq] at hlap
  have hcoeff := congrArg (MvPolynomial.coeff
    (m₀ - Finsupp.single (Sum.inr (0 : Fin 1)) 1 - Finsupp.single (Sum.inl (0 : Fin 1)) 1)) hlap
  simp only [MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_zero] at hcoeff
  have hj_ne : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc0 : Y.coeff m₀ = 0 := by
    rcases mul_eq_zero.mp hcoeff with h1 | h2
    · rcases mul_eq_zero.mp h1 with h3 | h4
      · exact h3
      · exact absurd h4 hk_ne
    · exact absurd h2 hj_ne
  rw [hY_mon, hc0, map_zero]

private lemma s1_funkHeckeMonomEig (j a b : ℕ) :
    funkHeckeMonomEig 1 j 0 a b = if a = b + j then 1 else 0 := by
  unfold funkHeckeMonomEig
  by_cases h : a = b + j
  · have hcond : a + 0 = b + j ∧ j ≤ a := ⟨by omega, by omega⟩
    have hsub : a - j = b := by omega
    rw [if_pos hcond, if_pos h, hsub]
    have hzero : 1 - 1 = 0 := rfl
    rw [hzero, Nat.factorial_zero, one_mul, zero_add, add_zero]
    have hne : ((b.factorial * a.factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero b) (Nat.factorial_ne_zero a))
    rw [Nat.mul_comm a.factorial b.factorial]
    exact div_self hne
  · have hcond : ¬ (a + 0 = b + j ∧ j ≤ a) := by omega
    rw [if_neg hcond, if_neg h]

/-! ### Section 2: `S^3 ⊂ ℂ^2` Dimension Formula & Explicit Harmonics `Y11`, `Y22` -/

private lemma s3_complexHarmonicDim (j k : ℕ) :
    complexHarmonicDim 2 j k = j + k + 1 := by
  unfold complexHarmonicDim
  have h1 : (2 : ℕ) - 1 = 1 := rfl
  simp only [h1]
  have hc1 : Nat.choose (j + 2 - 1) 1 = j + 1 := by
    have : j + 2 - 1 = j + 1 := by omega
    rw [this, Nat.choose_one_right]
  have hc2 : Nat.choose (k + 2 - 1) 1 = k + 1 := by
    have : k + 2 - 1 = k + 1 := by omega
    rw [this, Nat.choose_one_right]
  rw [hc1, hc2]
  by_cases hjk : j = 0 ∨ k = 0
  · simp only [hjk, ↓reduceIte, Nat.sub_zero]
    rcases hjk with rfl | rfl <;> omega
  · simp only [hjk, ↓reduceIte]
    have hc3 : Nat.choose (j + 2 - 2) 1 = j := by
      have : j + 2 - 2 = j := by omega
      rw [this, Nat.choose_one_right]
    have hc4 : Nat.choose (k + 2 - 2) 1 = k := by
      have : k + 2 - 2 = k := by omega
      rw [this, Nat.choose_one_right]
    rw [hc3, hc4]
    have hexp : (j + 1) * (k + 1) = j * k + (j + k + 1) := by ring
    omega

private lemma isBidegree_zVar {n : ℕ} (i : Fin n) : IsBidegree 1 0 (zVar i) := by
  intro m hm
  have hmeq : Finsupp.single (Sum.inl i) 1 = m := by simpa [zVar, MvPolynomial.X] using hm
  subst hmeq
  simp [Finsupp.single_apply]

private lemma isBidegree_zbarVar {n : ℕ} (i : Fin n) : IsBidegree 0 1 (zbarVar i) := by
  intro m hm
  have hmeq : Finsupp.single (Sum.inr i) 1 = m := by simpa [zbarVar, MvPolynomial.X] using hm
  subst hmeq
  simp [Finsupp.single_apply]

private lemma isBidegree_add {n j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) : IsBidegree j k (P + Q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hP m h1
  · exact hQ m h2

private lemma isBidegree_smul {n j k : ℕ} (c : ℂ) {P : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) : IsBidegree j k (c • P) := by
  intro m hm
  exact hP m (MvPolynomial.support_smul hm)

private lemma isBidegree_sub {n j k : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j k P) (hQ : IsBidegree j k Q) : IsBidegree j k (P - Q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Q]
  exact isBidegree_add hP (isBidegree_smul (-1) hQ)

private lemma isBidegree_mul {n j₁ k₁ j₂ k₂ : ℕ} {P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    (hP : IsBidegree j₁ k₁ P) (hQ : IsBidegree j₂ k₂ Q) :
    IsBidegree (j₁ + j₂) (k₁ + k₂) (P * Q) := by
  intro m hm
  have hmem := MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rcases hP m₁ hm₁ with ⟨hj₁, hk₁⟩
  rcases hQ m₂ hm₂ with ⟨hj₂, hk₂⟩
  simp [Finset.sum_add_distrib, hj₁, hk₁, hj₂, hk₂]

private lemma s3_explicit_harmonics :
    let Y11 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      zVar ⟨0, by omega⟩ * zbarVar ⟨0, by omega⟩ -
      zVar ⟨1, by omega⟩ * zbarVar ⟨1, by omega⟩;
    let Y22 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      zVar ⟨0, by omega⟩ ^ 2 * zbarVar ⟨0, by omega⟩ ^ 2 -
      (4 : ℂ) • (zVar ⟨0, by omega⟩ * zVar ⟨1, by omega⟩ *
        zbarVar ⟨0, by omega⟩ * zbarVar ⟨1, by omega⟩) +
      zVar ⟨1, by omega⟩ ^ 2 * zbarVar ⟨1, by omega⟩ ^ 2;
    IsComplexHarmonic 1 1 Y11 ∧ Y11 ≠ 0 ∧
    IsComplexHarmonic 2 2 Y22 ∧ Y22 ≠ 0 := by
  dsimp only
  let e0 : Fin 2 → ℂ := fun i => if i.val = 0 then 1 else 0
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact isBidegree_sub
      (isBidegree_mul (isBidegree_zVar ⟨0, by omega⟩) (isBidegree_zbarVar ⟨0, by omega⟩))
      (isBidegree_mul (isBidegree_zVar ⟨1, by omega⟩) (isBidegree_zbarVar ⟨1, by omega⟩))
  · simp [complexLaplacian, zVar, zbarVar, Fin.sum_univ_two, MvPolynomial.pderiv_X]
  · intro h0
    have hev := congrArg (evalAt e0) h0
    simp [evalAt, zVar, zbarVar, e0] at hev
  · refine isBidegree_add (isBidegree_sub ?_ ?_) ?_
    · rw [pow_two, pow_two]
      exact isBidegree_mul
        (isBidegree_mul (isBidegree_zVar ⟨0, by omega⟩) (isBidegree_zVar ⟨0, by omega⟩))
        (isBidegree_mul (isBidegree_zbarVar ⟨0, by omega⟩) (isBidegree_zbarVar ⟨0, by omega⟩))
    · exact isBidegree_smul (4 : ℂ)
        (isBidegree_mul
          (isBidegree_mul
            (isBidegree_mul (isBidegree_zVar ⟨0, by omega⟩) (isBidegree_zVar ⟨1, by omega⟩))
            (isBidegree_zbarVar ⟨0, by omega⟩))
          (isBidegree_zbarVar ⟨1, by omega⟩))
    · rw [pow_two, pow_two]
      exact isBidegree_mul
        (isBidegree_mul (isBidegree_zVar ⟨1, by omega⟩) (isBidegree_zVar ⟨1, by omega⟩))
        (isBidegree_mul (isBidegree_zbarVar ⟨1, by omega⟩) (isBidegree_zbarVar ⟨1, by omega⟩))
  · simp [complexLaplacian, zVar, zbarVar, Fin.sum_univ_two, pow_two,
      MvPolynomial.pderiv_X, MvPolynomial.smul_eq_C_mul]
    simp only [map_ofNat]
    ring
  · intro h0
    have hev := congrArg (evalAt e0) h0
    simp [evalAt, zVar, zbarVar, e0] at hev

/-! ### Section 3: Truncated Frank–Lieb Kernel & Eigenvalue Monotonicity on `S^3` -/

private noncomputable def diagExp (a : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) a

private lemma diagExp_apply_zero (a : ℕ) : diagExp a 0 = a := by
  simp [diagExp]

private lemma diagExp_apply_one (a : ℕ) : diagExp a 1 = a := by
  simp [diagExp]

private lemma diagExp_injective : Function.Injective diagExp := by
  intro a b h
  have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  simpa [diagExp_apply_zero] using this

private lemma X_mul_X_eq_monomial_diagExp (a : ℕ) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ a *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ^ a =
      MvPolynomial.monomial (diagExp a) (1 : ℂ) := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
    one_mul]
  rfl

private lemma s3_truncated_frank_lieb_kernel (N j : ℕ) :
    let KN : MvPolynomial (Fin 2) ℂ :=
      ∑ a ∈ Finset.range (N + 1), MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ a;
    funkHeckeEig 2 j j KN =
      ∑ a ∈ Finset.Icc j N,
        (((a.factorial * a.factorial : ℕ) : ℂ) /
          (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℂ)) := by
  dsimp only
  set KN : MvPolynomial (Fin 2) ℂ :=
    ∑ a ∈ Finset.range (N + 1), MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ a
  have hKN_coeff : ∀ m : Fin 2 →₀ ℕ,
      KN.coeff m = if m ∈ (Finset.range (N + 1)).image diagExp then 1 else 0 := by
    intro m
    simp only [KN, MvPolynomial.coeff_sum, X_mul_X_eq_monomial_diagExp, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ (Finset.range (N + 1)).image diagExp
    · rw [if_pos hm]
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : diagExp b ≠ diagExp a := fun h => hba (diagExp_injective h)
        simp [hne]
      · intro hna
        exact absurd ha hna
    · rw [if_neg hm]
      refine Finset.sum_eq_zero ?_
      intro a ha
      have hne : diagExp a ≠ m := fun h => hm (Finset.mem_image.mpr ⟨a, ha, h⟩)
      simp [hne]
  have hKN_supp : KN.support = (Finset.range (N + 1)).image diagExp := by
    ext m
    simp [MvPolynomial.mem_support_iff, hKN_coeff]
  unfold funkHeckeEig
  rw [hKN_supp, Finset.sum_image (fun a _ b _ h => diagExp_injective h)]
  have hterm : ∀ a ∈ Finset.range (N + 1),
      KN.coeff (diagExp a) * funkHeckeMonomEig 2 j j (diagExp a 0) (diagExp a 1) =
        if j ≤ a then
          (((a.factorial * a.factorial : ℕ) : ℂ) /
            (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℂ))
        else 0 := by
    intro a ha
    have hmem : diagExp a ∈ (Finset.range (N + 1)).image diagExp :=
      Finset.mem_image.mpr ⟨a, ha, rfl⟩
    rw [hKN_coeff, if_pos hmem, one_mul, diagExp_apply_zero, diagExp_apply_one]
    unfold funkHeckeMonomEig
    have h1 : (2 : ℕ) - 1 = 1 := rfl
    have hadd : 1 + a + j = a + j + 1 := by omega
    simp only [h1, Nat.factorial_one, one_mul, true_and, hadd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (N + 1)).filter (fun a => j ≤ a) = Finset.Icc j N := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfilt]

private lemma s3_eig_re (j a : ℕ) :
    (funkHeckeMonomEig 2 j j a a).re =
      if j ≤ a then
        ((a.factorial * a.factorial : ℕ) : ℝ) /
          (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℝ)
      else 0 := by
  unfold funkHeckeMonomEig
  have h1 : (2 : ℕ) - 1 = 1 := rfl
  have hadd : 1 + a + j = a + j + 1 := by omega
  simp only [h1, Nat.factorial_one, one_mul, true_and, hadd]
  split_ifs
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  · simp

private lemma s3_eigenvalue_nonneg_and_mono (j a : ℕ) :
    0 ≤ (funkHeckeMonomEig 2 j j a a).re ∧
    (funkHeckeMonomEig 2 (j + 1) (j + 1) a a).re ≤ (funkHeckeMonomEig 2 j j a a).re := by
  have hnonneg : ∀ k : ℕ, 0 ≤ (funkHeckeMonomEig 2 k k a a).re := by
    intro k
    rw [s3_eig_re]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_refl 0
  refine ⟨hnonneg j, ?_⟩
  by_cases hja : j + 1 ≤ a
  · have hja' : j ≤ a := by omega
    rw [s3_eig_re (j + 1) a, s3_eig_re j a, if_pos hja, if_pos hja']
    have hnum_nonneg : (0 : ℝ) ≤ ((a.factorial * a.factorial : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden1_pos : (0 : ℝ) < (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    have hden_le_nat :
        (a - j).factorial * (a + j + 1).factorial ≤
        (a - (j + 1)).factorial * (a + (j + 1) + 1).factorial := by
      have hs1 : a - j = (a - (j + 1)) + 1 := by omega
      have hs2 : a + (j + 1) + 1 = (a + j + 1) + 1 := by omega
      calc (a - j).factorial * (a + j + 1).factorial
          = (a - (j + 1) + 1) * (a - (j + 1)).factorial * (a + j + 1).factorial := by
            rw [hs1, Nat.factorial_succ]
        _ = (a - (j + 1) + 1) * ((a - (j + 1)).factorial * (a + j + 1).factorial) := by ring
        _ ≤ (a + j + 1 + 1) * ((a - (j + 1)).factorial * (a + j + 1).factorial) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (a - (j + 1)).factorial * ((a + j + 1 + 1) * (a + j + 1).factorial) := by ring
        _ = (a - (j + 1)).factorial * (a + (j + 1) + 1).factorial := by
            rw [hs2, Nat.factorial_succ (a + j + 1)]
    have hden_le :
        (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℝ) ≤
        (((a - (j + 1)).factorial * (a + (j + 1) + 1).factorial : ℕ) : ℝ) :=
      Nat.cast_le.mpr hden_le_nat
    exact div_le_div_of_nonneg_left hnum_nonneg hden1_pos hden_le
  · rw [s3_eig_re (j + 1) a, if_neg hja]
    exact hnonneg j

/-! ### Section 4: Public Export -/

theorem part7_concrete_spheres_and_frank_lieb_eigenvalues :
    (∀ j k (Y : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ),
      1 ≤ j → 1 ≤ k → IsComplexHarmonic j k Y → Y = 0) ∧
    (∀ j a b : ℕ,
      funkHeckeMonomEig 1 j 0 a b = if a = b + j then 1 else 0) ∧
    (∀ j k : ℕ, complexHarmonicDim 2 j k = j + k + 1) ∧
    (let Y11 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      zVar ⟨0, by omega⟩ * zbarVar ⟨0, by omega⟩ -
      zVar ⟨1, by omega⟩ * zbarVar ⟨1, by omega⟩;
     let Y22 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      zVar ⟨0, by omega⟩ ^ 2 * zbarVar ⟨0, by omega⟩ ^ 2 -
      (4 : ℂ) • (zVar ⟨0, by omega⟩ * zVar ⟨1, by omega⟩ *
        zbarVar ⟨0, by omega⟩ * zbarVar ⟨1, by omega⟩) +
      zVar ⟨1, by omega⟩ ^ 2 * zbarVar ⟨1, by omega⟩ ^ 2;
     IsComplexHarmonic 1 1 Y11 ∧ Y11 ≠ 0 ∧
     IsComplexHarmonic 2 2 Y22 ∧ Y22 ≠ 0) ∧
    (∀ (N j : ℕ),
      let KN : MvPolynomial (Fin 2) ℂ :=
        ∑ a ∈ Finset.range (N + 1), MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ a;
      funkHeckeEig 2 j j KN =
        ∑ a ∈ Finset.Icc j N,
          (((a.factorial * a.factorial : ℕ) : ℂ) /
            (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℂ))) ∧
    (∀ (j a : ℕ),
      0 ≤ (funkHeckeMonomEig 2 j j a a).re ∧
      (funkHeckeMonomEig 2 (j + 1) (j + 1) a a).re ≤ (funkHeckeMonomEig 2 j j a a).re) :=
  ⟨s1_harmonic_vanish, s1_funkHeckeMonomEig, s3_complexHarmonicDim,
   s3_explicit_harmonics, s3_truncated_frank_lieb_kernel, s3_eigenvalue_nonneg_and_mono⟩

end OMA.S_mo_232987.Part7

end Part7Section

theorem OMA.solution : type_of% @OMA.S_mo_232987.main := by
  exact ⟨OMA.S_mo_232987.Part1.part1_spherical_integral_and_unitary_action,
         OMA.S_mo_232987.Part2.part2_positivity_orthogonality_and_decomposition,
         OMA.S_mo_232987.Part3.part3_complex_funk_hecke_theorem,
         OMA.S_mo_232987.Part4.part4_unitary_invariance_and_diagonalization,
         OMA.S_mo_232987.Part5.part5_disk_polynomial_zonal_reproducing_kernel,
         OMA.S_mo_232987.Part6.part6_schurs_lemma_and_center_separation,
         OMA.S_mo_232987.Part7.part7_concrete_spheres_and_frank_lieb_eigenvalues⟩
