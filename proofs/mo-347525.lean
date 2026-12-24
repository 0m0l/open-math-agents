import OMAStatements.S_mo_347525
import Mathlib

namespace OMA.P_mo_347525

open OMA.S_mo_347525

private lemma orth_plane_split (d : ℕ) :
    ∃ (P : Fin (d / 2) → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      (∀ j, Module.finrank ℝ (P j) = 2) ∧
      (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, inner ℝ u v = 0) ∧
      (d % 2 = 0 → L = ⊥) ∧
      (d % 2 = 1 → Module.finrank ℝ L = 1) ∧
      (∀ j, ∀ u ∈ P j, ∀ v ∈ L, inner ℝ u v = 0) ∧
      (⨆ j, P j) ⊔ L = ⊤ := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i => EuclideanSpace.single i (1 : ℝ)
  have he_inner : ∀ i j : Fin d, inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, eq_comm]
  have he_ne : ∀ i : Fin d, e i ≠ 0 := fun i h => by
    have := he_inner i i; rw [h, inner_zero_left] at this; simp at this
  let P : Fin (d / 2) → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun j =>
    Submodule.span ℝ {e ⟨2 * j.1, by omega⟩, e ⟨2 * j.1 + 1, by omega⟩}
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    if h : d % 2 = 1 then Submodule.span ℝ {e ⟨d - 1, by omega⟩} else ⊥
  refine ⟨P, L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    let a : Fin d := ⟨2 * j.1, by have := j.2; omega⟩
    let b : Fin d := ⟨2 * j.1 + 1, by have := j.2; omega⟩
    have hab : a ≠ b := fun h => by have hv : 2 * j.1 = 2 * j.1 + 1 := congrArg Fin.val h; omega
    have hli : LinearIndependent ℝ ![e a, e b] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 := congrArg (fun x => inner ℝ (e a) x) hc
      have h1 := congrArg (fun x => inner ℝ (e b) x) hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_right,
        inner_smul_right, inner_zero_right, he_inner, hab, hab.symm, ↓reduceIte,
        mul_one, mul_zero, add_zero, zero_add] at h0 h1
      intro t; fin_cases t <;> assumption
    have hset : ({e a, e b} : Set (EuclideanSpace ℝ (Fin d))) = Set.range ![e a, e b] := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
        Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    change Module.finrank ℝ (Submodule.span ℝ {e a, e b}) = 2
    rw [hset, finrank_span_eq_card hli, Fintype.card_fin]
  · intro i j hij u hu v hv
    have hpair : ∀ x ∈ ({e ⟨2 * i.1, by omega⟩, e ⟨2 * i.1 + 1, by omega⟩} : Set _),
        ∀ y ∈ ({e ⟨2 * j.1, by omega⟩, e ⟨2 * j.1 + 1, by omega⟩} : Set _),
        inner ℝ x y = 0 := by
      intro x hx y hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        (rw [he_inner, if_neg]; intro h; have hv : _ = _ := congrArg Fin.val h;
         dsimp at hv; exact hij (Fin.ext (by omega)))
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro y hy; exact hpair x hx y hy
      · simp
      · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
      · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro r a _ ha; rw [inner_smul_left, ha, mul_zero]
  · intro h0; simp [L, show ¬ d % 2 = 1 by omega]
  · intro h1
    change Module.finrank ℝ ↥(if h : d % 2 = 1 then Submodule.span ℝ {e ⟨d - 1, by omega⟩} else ⊥) = 1
    rw [dif_pos h1]
    exact finrank_span_singleton (K := ℝ) (V := EuclideanSpace ℝ (Fin d)) (he_ne ⟨d - 1, by omega⟩)
  · intro j u hu v hv
    by_cases h1 : d % 2 = 1
    · simp only [L, dif_pos h1] at hv
      have hpair : ∀ x ∈ ({e ⟨2 * j.1, by omega⟩, e ⟨2 * j.1 + 1, by omega⟩} : Set _),
          inner ℝ x (e ⟨d - 1, by omega⟩) = 0 := by
        intro x hx
        rcases hx with rfl | rfl <;>
          (rw [he_inner, if_neg]; intro h; have hv : _ = _ := congrArg Fin.val h;
           dsimp at hv; have := j.2; omega)
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hpair x hx
        · simp
        · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
        · intro r a _ ha; rw [inner_smul_right, ha, mul_zero]
      · simp
      · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
      · intro r a _ ha; rw [inner_smul_left, ha, mul_zero]
    · simp only [L, dif_neg h1, Submodule.mem_bot] at hv
      rw [hv, inner_zero_right]
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin d, x i • e i := by
      ext k
      change x.ofLp k = (∑ i : Fin d, x i • e i).ofLp k
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [e, EuclideanSpace.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (x i) ?_
    by_cases hlt : i.1 / 2 < d / 2
    · let j : Fin (d / 2) := ⟨i.1 / 2, hlt⟩
      have hmem : e i ∈ P j := by
        apply Submodule.subset_span
        by_cases hm : i.1 % 2 = 0
        · left; congr 1; apply Fin.ext; dsimp [j]; omega
        · right; congr 1; apply Fin.ext; dsimp [j]; omega
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem j hmem)
    · have h1 : d % 2 = 1 := by omega
      have hi : i = ⟨d - 1, by omega⟩ := by apply Fin.ext; dsimp; have := i.2; omega
      apply Submodule.mem_sup_right
      simp only [L, dif_pos h1, hi]
      exact Submodule.subset_span (Set.mem_singleton _)

private lemma signedPermHom_X (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (i : Fin n) :
    signedPermHom n σ ε (MvPolynomial.X i) =
      (if ε i then (-1 : ℚ) else 1) • MvPolynomial.X (σ i) := by
  simp [signedPermHom]

private lemma signedPermHom_monomial (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (s : Fin n →₀ ℕ) (c : ℚ) :
    signedPermHom n σ ε (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (s.mapDomain σ)
        (c * ∏ i : Fin n, (if ε i then (-1 : ℚ) else 1) ^ s i) := by
  unfold signedPermHom
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rw [Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun i _ => by simp)]
  simp only [smul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_pow,
    Finset.prod_mul_distrib, ← map_prod, MvPolynomial.C_mul]
  have hX : ∏ i : Fin n, (MvPolynomial.X (σ i) : MvPolynomial (Fin n) ℚ) ^ s i =
      MvPolynomial.monomial (s.mapDomain σ) 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun _ _ => pow_zero _)]
  have hc : (MvPolynomial.C c : MvPolynomial (Fin n) ℚ) *
      ∏ x : Fin n, MvPolynomial.C (if ε x = true then (-1 : ℚ) else 1) ^ s x =
      MvPolynomial.C (c * ∏ x : Fin n, (if ε x = true then (-1 : ℚ) else 1) ^ s x) := by
    rw [map_mul, map_prod]; congr 1; apply Finset.prod_congr rfl; intro i _; rw [map_pow]
  rw [hX, ← mul_assoc, hc, MvPolynomial.C_mul_monomial, mul_one]

private lemma signedPermHom_coeff (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (f : MvPolynomial (Fin n) ℚ) (t : Fin n →₀ ℕ) :
    MvPolynomial.coeff t (signedPermHom n σ ε f) =
      (∏ i : Fin n, (if ε i then (-1 : ℚ) else 1) ^ (t (σ i))) *
        MvPolynomial.coeff (t.mapDomain σ.symm) f := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [signedPermHom_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : s.mapDomain σ = t ↔ s = t.mapDomain σ.symm := by
      constructor
      · intro h; rw [← h, ← Finsupp.mapDomain_comp]
        simp [Equiv.symm_comp_self]
      · intro h; rw [h, ← Finsupp.mapDomain_comp]
        simp [Equiv.self_comp_symm]
    by_cases h : s.mapDomain σ = t
    · rw [if_pos h, if_pos (hiff.mp h)]
      have hst : ∀ i : Fin n, t (σ i) = s i := fun i => by
        rw [← h, Finsupp.mapDomain_apply σ.injective]
      simp_rw [hst]; ring
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h')), mul_zero]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]

private lemma signedPermHom_comp_flip (n : ℕ) (i : Fin n) (f : MvPolynomial (Fin n) ℚ) :
    signedPermHom n 1 (fun j => decide (j = i)) (signedPermHom n 1 (fun j => decide (j = i)) f) = f := by
  have h : (signedPermHom n 1 (fun j => decide (j = i))).comp
      (signedPermHom n 1 (fun j => decide (j = i))) = AlgHom.id ℚ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, signedPermHom_X, Equiv.Perm.one_apply,
      map_smul, smul_smul]
    by_cases hji : j = i <;> simp [hji]
  exact congrArg (fun φ => φ f) h

private lemma signedPermHom_flip_comm (n : ℕ) (i j : Fin n) (f : MvPolynomial (Fin n) ℚ) :
    signedPermHom n 1 (fun k => decide (k = i)) (signedPermHom n 1 (fun k => decide (k = j)) f) =
      signedPermHom n 1 (fun k => (decide (k = i)) != (decide (k = j))) f := by
  have h : (signedPermHom n 1 (fun k => decide (k = i))).comp
      (signedPermHom n 1 (fun k => decide (k = j))) =
      signedPermHom n 1 (fun k => (decide (k = i)) != (decide (k = j))) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, signedPermHom_X, Equiv.Perm.one_apply, map_smul, smul_smul]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp [hki, hkj, hij, neg_one_mul, neg_neg]
  exact congrArg (fun φ => φ f) h

private lemma signedPermHom_perm_flip (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (f : MvPolynomial (Fin n) ℚ) :
    signedPermHom n σ (fun _ => false) (signedPermHom n 1 (fun k => decide (k = i)) f) =
      signedPermHom n 1 (fun k => decide (k = σ i)) (signedPermHom n σ (fun _ => false) f) := by
  have h : (signedPermHom n σ (fun _ => false)).comp (signedPermHom n 1 (fun k => decide (k = i))) =
      (signedPermHom n 1 (fun k => decide (k = σ i))).comp (signedPermHom n σ (fun _ => false)) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, signedPermHom_X, Equiv.Perm.one_apply, map_smul]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, show σ k ≠ σ i from fun h => hki (σ.injective h)]
  exact congrArg (fun φ => φ f) h

private noncomputable def sqMap (n : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval fun i : Fin n => MvPolynomial.X i ^ 2

private lemma sqMap_pontryagin (n : ℕ) (q : MvPolynomial (Fin n) ℚ)
    (hq : MvPolynomial.IsSymmetric q) :
    ∃ g : MvPolynomial (Fin n) ℚ, sqMap n q = pontryaginEval n g := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)
  refine ⟨e.symm ⟨q, hq⟩, ?_⟩
  have hcomp : (sqMap n).comp
      ((MvPolynomial.symmetricSubalgebra (Fin n) ℚ).val.comp
        (MvPolynomial.esymmAlgHom (Fin n) ℚ n)) = pontryaginEval n := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [sqMap, pontryaginEval, pontryaginPoly, MvPolynomial.esymmAlgHom]
  have happly := congrArg (fun φ => φ (e.symm ⟨q, hq⟩)) hcomp
  simp only [AlgHom.comp_apply] at happly
  have he : (MvPolynomial.symmetricSubalgebra (Fin n) ℚ).val
      (MvPolynomial.esymmAlgHom (Fin n) ℚ n (e.symm ⟨q, hq⟩)) = q := by
    have := e.apply_symm_apply ⟨q, hq⟩
    exact congrArg Subtype.val this
  rw [he] at happly
  exact happly

private lemma sqMap_rename_comm (n : ℕ) (σ : Equiv.Perm (Fin n)) (q : MvPolynomial (Fin n) ℚ) :
    signedPermHom n σ (fun _ => false) (sqMap n q) = sqMap n (MvPolynomial.rename σ q) := by
  have h : (signedPermHom n σ (fun _ => false)).comp (sqMap n) =
      (sqMap n).comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [signedPermHom, sqMap]
  exact congrArg (fun φ => φ q) h

private lemma sqMap_injective (n : ℕ) : Function.Injective (sqMap n) := by
  have hcoeff : ∀ (q : MvPolynomial (Fin n) ℚ) (s : Fin n →₀ ℕ),
      MvPolynomial.coeff (2 • s) (sqMap n q) = MvPolynomial.coeff s q := by
    intro q s
    induction q using MvPolynomial.induction_on' with
    | monomial t c =>
      have hm : sqMap n (MvPolynomial.monomial t c) = MvPolynomial.monomial (2 • t) c := by
        unfold sqMap
        rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
        congr 1
        rw [Finsupp.prod_of_support_subset t (Finset.subset_univ t.support) _ (fun _ _ => pow_zero _)]
        rw [Finsupp.prod_of_support_subset (2 • t) (Finset.subset_univ (2 • t).support) _
          (fun _ _ => pow_zero _)]
        apply Finset.prod_congr rfl; intro i _
        simp [pow_mul]
      rw [hm, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : 2 • t = 2 • s ↔ t = s := by
        constructor
        · intro h; ext i; have := congrArg (fun f : Fin n →₀ ℕ => f i) h
          simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at this; omega
        · intro h; rw [h]
      by_cases h : t = s <;> simp [h, hiff]
    | add p q hp hq => simp [map_add, MvPolynomial.coeff_add, hp, hq]
  intro p q hpq
  ext s
  rw [← hcoeff p s, ← hcoeff q s, hpq]

private lemma wb_eq_sqMap (n : ℕ) (f : MvPolynomial (Fin n) ℚ) (hf : IsWBInvariant n f) :
    ∃ g : MvPolynomial (Fin n) ℚ, f = pontryaginEval n g := by
  have heven : ∀ t : Fin n →₀ ℕ, (∃ i : Fin n, t i % 2 = 1) → MvPolynomial.coeff t f = 0 := by
    rintro t ⟨i, hi⟩
    have hinv := congrArg (MvPolynomial.coeff t) (hf 1 (fun k => decide (k = i)))
    rw [signedPermHom_coeff] at hinv
    have hprod : ∏ j : Fin n, (if decide (j = i) then (-1 : ℚ) else 1) ^ t j = -1 := by
      rw [Finset.prod_eq_single i]
      · simp [(Nat.odd_iff.mpr hi).neg_one_pow]
      · intro j _ hji; simp [hji]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    simp only [Equiv.Perm.one_apply, hprod,
      show (⇑(1 : Equiv.Perm (Fin n)) : Fin n → Fin n) = id from rfl,
      show (1 : Equiv.Perm (Fin n)).symm = 1 from rfl, Finsupp.mapDomain_id, neg_one_mul] at hinv
    exact eq_zero_of_neg_eq hinv
  let q : MvPolynomial (Fin n) ℚ :=
    ∑ t ∈ f.support, MvPolynomial.monomial (t.mapRange (· / 2) (by simp)) (MvPolynomial.coeff t f)
  have hfq : sqMap n q = f := by
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have halleven : ∀ i : Fin n, t i % 2 = 0 := fun i => by
      by_contra hodd
      have h1 : t i % 2 = 1 := by omega
      exact (MvPolynomial.mem_support_iff.mp ht) (heven t ⟨i, h1⟩)
    unfold sqMap
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    apply Finset.prod_congr rfl; intro i _
    rw [Finsupp.mapRange_apply, ← pow_mul, show 2 * (t i / 2) = t i by have := halleven i; omega]
  have hqsym : MvPolynomial.IsSymmetric q := by
    intro σ
    apply sqMap_injective n
    rw [← sqMap_rename_comm n σ q, hfq]
    exact hf σ (fun _ => false)
  obtain ⟨g, hg⟩ := sqMap_pontryagin n q hqsym
  exact ⟨g, by rw [← hfq, hg]⟩

private lemma pontryaginPoly_wb (n k : ℕ) : IsWBInvariant n (pontryaginPoly n k) := by
  intro σ ε
  have hcomp : (signedPermHom n σ ε).comp (sqMap n) =
      (sqMap n).comp (MvPolynomial.rename σ) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, sqMap, signedPermHom, MvPolynomial.aeval_X,
      MvPolynomial.rename_X, map_pow, smul_pow]
    by_cases hε : ε i <;> simp [hε]
  change (signedPermHom n σ ε) (sqMap n (MvPolynomial.esymm (Fin n) ℚ k)) =
    sqMap n (MvPolynomial.esymm (Fin n) ℚ k)
  have h := congrArg (fun φ => φ (MvPolynomial.esymm (Fin n) ℚ k)) hcomp
  simp only [AlgHom.comp_apply] at h
  rw [h, (MvPolynomial.esymm_isSymmetric (Fin n) ℚ k) σ]

private lemma pontryaginEval_wb (n : ℕ) (g : MvPolynomial (Fin n) ℚ) :
    IsWBInvariant n (pontryaginEval n g) := by
  intro σ ε
  have h : (signedPermHom n σ ε).comp (pontryaginEval n) = pontryaginEval n := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, pontryaginEval, MvPolynomial.aeval_X]
    exact pontryaginPoly_wb n (k.1 + 1) σ ε
  exact congrArg (fun φ => φ g) h

private lemma eulerPoly_wd (n : ℕ) : IsWDInvariant n (eulerPoly n) := by
  intro σ ε heven
  unfold eulerPoly
  rw [map_prod]
  simp_rw [signedPermHom_X, Algebra.smul_def, MvPolynomial.algebraMap_eq, Finset.prod_mul_distrib,
    ← map_prod]
  have hsgn : ∏ i : Fin n, (if ε i then (-1 : ℚ) else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    exact (Nat.even_iff.mpr heven).neg_one_pow
  rw [hsgn, map_one, one_mul]
  exact Fintype.prod_equiv σ (fun i => MvPolynomial.X (σ i)) (fun i => MvPolynomial.X i)
    (fun _ => rfl)

private lemma wd_decomp (n : ℕ) (f : MvPolynomial (Fin n) ℚ) (hf : IsWDInvariant n f) :
    ∃ g h : MvPolynomial (Fin n) ℚ, f = pontryaginEval n g + eulerPoly n * pontryaginEval n h := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨f, 0, ?_⟩
    simp only [map_zero, mul_zero, add_zero]
    have hconst : f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
      ext s; have hs : s = 0 := Subsingleton.elim s 0
      subst hs; simp [MvPolynomial.coeff_C]
    rw [hconst, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  · let i0 : Fin n := ⟨0, by omega⟩
    let flip : Fin n → MvPolynomial (Fin n) ℚ → MvPolynomial (Fin n) ℚ :=
      fun i => signedPermHom n 1 (fun k => decide (k = i))
    have hflip_eq : ∀ i : Fin n, flip i f = flip i0 f := by
      intro i
      by_cases hi : i = i0
      · rw [hi]
      · have hcard : (Finset.univ.filter (fun k : Fin n => (decide (k = i0) != decide (k = i)) = true)).card % 2 = 0 := by
          have hs : Finset.univ.filter (fun k : Fin n => (decide (k = i0) != decide (k = i)) = true) = {i0, i} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            by_cases hk0 : k = i0 <;> by_cases hki : k = i <;> simp [hk0, hki, hi, Ne.symm hi]
          rw [hs, Finset.card_pair (Ne.symm hi)]
        have hcomp := signedPermHom_flip_comm n i0 i f
        have hfix := hf 1 (fun k => decide (k = i0) != decide (k = i)) hcard
        have := congrArg (flip i0) (hcomp.trans hfix)
        dsimp only [flip] at this ⊢
        rwa [signedPermHom_comp_flip] at this
    have hperm : ∀ σ : Equiv.Perm (Fin n), signedPermHom n σ (fun _ => false) f = f := by
      intro σ; exact hf σ (fun _ => false) (by simp)
    have hperm_flip : ∀ σ : Equiv.Perm (Fin n),
        signedPermHom n σ (fun _ => false) (flip i0 f) = flip i0 f := by
      intro σ
      calc signedPermHom n σ (fun _ => false) (flip i0 f)
          = flip (σ i0) (signedPermHom n σ (fun _ => false) f) := signedPermHom_perm_flip n σ i0 f
        _ = flip (σ i0) f := by rw [hperm σ]
        _ = flip i0 f := hflip_eq (σ i0)
    let fp : MvPolynomial (Fin n) ℚ := ((1 : ℚ) / 2) • (f + flip i0 f)
    let fm : MvPolynomial (Fin n) ℚ := ((1 : ℚ) / 2) • (f - flip i0 f)
    have hfp_wb : IsWBInvariant n fp := by
      have hflip_p : ∀ i : Fin n, flip i fp = fp := by
        intro i
        dsimp only [fp, flip]
        rw [map_smul, map_add]
        have h1 : flip i f = flip i0 f := hflip_eq i
        have h2 : flip i (flip i0 f) = f := by
          dsimp only [flip]
          rw [signedPermHom_flip_comm, show (fun k : Fin n => decide (k = i) != decide (k = i0)) =
              (fun k : Fin n => decide (k = i0) != decide (k = i)) by
            funext k; cases decide (k = i) <;> cases decide (k = i0) <;> rfl]
          rw [← signedPermHom_flip_comm]
          have h3 : flip i f = flip i0 f := hflip_eq i
          dsimp only [flip] at h3
          rw [h3, signedPermHom_comp_flip]
        change (1 / 2 : ℚ) • (flip i f + flip i (flip i0 f)) = (1 / 2 : ℚ) • (f + flip i0 f)
        rw [h1, h2, add_comm]
      have hflips : ∀ ε : Fin n → Bool, signedPermHom n 1 ε fp = fp := by
        intro ε
        have hgen : ∀ S : Finset (Fin n),
            signedPermHom n 1 (fun k => decide (k ∈ S)) fp = fp := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            have : signedPermHom n 1 (fun _ => false) = AlgHom.id ℚ _ := by
              apply MvPolynomial.algHom_ext; intro k; simp [signedPermHom]
            simpa using congrArg (fun φ => φ fp) this
          | @insert a s ha ih =>
            have hcmp : signedPermHom n 1 (fun k => decide (k ∈ insert a s)) fp =
                flip a (signedPermHom n 1 (fun k => decide (k ∈ s)) fp) := by
              have hhom : signedPermHom n 1 (fun k => decide (k ∈ insert a s)) =
                  (signedPermHom n 1 (fun k => decide (k = a))).comp
                    (signedPermHom n 1 (fun k => decide (k ∈ s))) := by
                apply MvPolynomial.algHom_ext; intro k
                simp only [AlgHom.comp_apply, signedPermHom_X, Equiv.Perm.one_apply,
                  map_smul, smul_smul, Finset.mem_insert]
                by_cases hka : k = a
                · subst hka; simp [ha]
                · by_cases hks : k ∈ s <;> simp [hka, hks]
              exact congrArg (fun φ => φ fp) hhom
            rw [hcmp, ih, hflip_p a]
        have hε : (fun k => decide (k ∈ Finset.univ.filter fun j => ε j = true)) = ε := by
          funext k; cases h : ε k <;> simp [h]
        rw [← hε]; exact hgen (Finset.univ.filter fun j => ε j = true)
      intro σ ε
      have hcomp : signedPermHom n σ ε =
          (signedPermHom n σ (fun _ => false)).comp (signedPermHom n 1 ε) := by
        apply MvPolynomial.algHom_ext; intro k
        simp only [AlgHom.comp_apply, signedPermHom_X, Equiv.Perm.one_apply, map_smul]
        by_cases h : ε k <;> simp [h]
      rw [hcomp, AlgHom.comp_apply]
      have hpp : signedPermHom n σ (fun _ => false) fp = fp := by
        simp only [fp, map_smul, map_add, hperm σ, hperm_flip σ]
      rw [hflips ε, hpp]
    have hfm_odd : ∀ t : Fin n →₀ ℕ, (∃ i : Fin n, t i % 2 = 0) → MvPolynomial.coeff t fm = 0 := by
      rintro t ⟨i, hi⟩
      have hflip_m : flip i fm = -fm := by
        dsimp only [fm, flip]
        rw [map_smul, map_sub]
        have h1 : flip i f = flip i0 f := hflip_eq i
        have h2 : flip i (flip i0 f) = f := by
          dsimp only [flip]
          rw [signedPermHom_flip_comm, show (fun k : Fin n => decide (k = i) != decide (k = i0)) =
              (fun k : Fin n => decide (k = i0) != decide (k = i)) by
            funext k; cases decide (k = i) <;> cases decide (k = i0) <;> rfl]
          rw [← signedPermHom_flip_comm]
          have h3 : flip i f = flip i0 f := hflip_eq i
          dsimp only [flip] at h3
          rw [h3, signedPermHom_comp_flip]
        change (1 / 2 : ℚ) • (flip i f - flip i (flip i0 f)) = -((1 / 2 : ℚ) • (f - flip i0 f))
        rw [h1, h2, ← smul_neg, neg_sub]
      have hinv := congrArg (MvPolynomial.coeff t) hflip_m
      rw [signedPermHom_coeff, MvPolynomial.coeff_neg] at hinv
      have hprod : ∏ j : Fin n, (if decide (j = i) then (-1 : ℚ) else 1) ^ t j = 1 := by
        rw [Finset.prod_eq_single i]
        · simp [(Nat.even_iff.mpr hi).neg_one_pow]
        · intro j _ hji; simp [hji]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      simp only [Equiv.Perm.one_apply, hprod,
        show (⇑(1 : Equiv.Perm (Fin n)) : Fin n → Fin n) = id from rfl,
        show (1 : Equiv.Perm (Fin n)).symm = 1 from rfl, Finsupp.mapDomain_id, one_mul] at hinv
      exact eq_zero_of_neg_eq hinv.symm
    have hfm_perm : ∀ σ : Equiv.Perm (Fin n), signedPermHom n σ (fun _ => false) fm = fm := by
      intro σ; simp only [fm, map_smul, map_sub, hperm σ, hperm_flip σ]
    let q : MvPolynomial (Fin n) ℚ :=
      ∑ t ∈ fm.support, MvPolynomial.monomial (t.mapRange (· / 2) (by simp)) (MvPolynomial.coeff t fm)
    have hfm_eq : eulerPoly n * sqMap n q = fm := by
      rw [map_sum, Finset.mul_sum]
      conv_rhs => rw [fm.as_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have hallodd : ∀ i : Fin n, t i % 2 = 1 := fun i => by
        by_contra hev
        have h0 : t i % 2 = 0 := by omega
        exact (MvPolynomial.mem_support_iff.mp ht) (hfm_odd t ⟨i, h0⟩)
      unfold eulerPoly sqMap
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq,
          mul_left_comm]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      rw [← Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl; intro i _
      rw [Finsupp.mapRange_apply, ← pow_mul, ← pow_succ',
          show 2 * (t i / 2) + 1 = t i by have := hallodd i; omega]
    have hqsym : MvPolynomial.IsSymmetric q := by
      intro σ
      apply sqMap_injective n
      have hmul : eulerPoly n * sqMap n (MvPolynomial.rename σ q) = eulerPoly n * sqMap n q := by
        rw [← sqMap_rename_comm n σ q, hfm_eq]
        have he : signedPermHom n σ (fun _ => false) (eulerPoly n) = eulerPoly n :=
          eulerPoly_wd n σ (fun _ => false) (by simp)
        calc eulerPoly n * signedPermHom n σ (fun _ => false) (sqMap n q)
            = signedPermHom n σ (fun _ => false) (eulerPoly n) *
                signedPermHom n σ (fun _ => false) (sqMap n q) := by rw [he]
          _ = signedPermHom n σ (fun _ => false) (eulerPoly n * sqMap n q) := by rw [map_mul]
          _ = signedPermHom n σ (fun _ => false) fm := by rw [hfm_eq]
          _ = fm := hfm_perm σ
      have he_ne : eulerPoly n ≠ 0 := by
        unfold eulerPoly
        exact Finset.prod_ne_zero_iff.mpr fun i _ => MvPolynomial.X_ne_zero i
      exact mul_left_cancel₀ he_ne hmul
    obtain ⟨g, hg⟩ := wb_eq_sqMap n fp hfp_wb
    obtain ⟨h, hh⟩ := sqMap_pontryagin n q hqsym
    refine ⟨g, h, ?_⟩
    rw [← hg, ← hh, hfm_eq]
    simp only [fp, fm, ← smul_add, add_add_sub_cancel, ← two_smul ℚ f, smul_smul]
    norm_num

end OMA.P_mo_347525

open OMA.P_mo_347525 OMA.S_mo_347525 in
theorem OMA.solution : type_of% @OMA.S_mo_347525.main := by
  refine ⟨orth_plane_split, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ d k h P ⟨hsym, hidem, htr, horth, hsum⟩
    exact ⟨fun j x => hsym j (h x), fun j x => hidem j (h x), fun j x => htr j (h x),
      fun i j x hij => horth i j (h x) hij, fun x => hsum (h x)⟩
  · intro n f
    constructor
    · exact wb_eq_sqMap n f
    · rintro ⟨g, rfl⟩; exact pontryaginEval_wb n g
  · intro n f
    constructor
    · exact wd_decomp n f
    · rintro ⟨g, h, rfl⟩ σ ε heven
      rw [map_add, map_mul,
          pontryaginEval_wb n g σ ε, eulerPoly_wd n σ ε heven, pontryaginEval_wb n h σ ε]
  · intro n g
    refine ⟨?_, ?_⟩
    · apply wb_eq_sqMap n
      intro σ ε
      rw [map_prod]
      have hterm : ∀ i : Fin n,
          signedPermHom n σ ε (Polynomial.aeval (MvPolynomial.X i ^ 2) g) =
            Polynomial.aeval (MvPolynomial.X (σ i) ^ 2) g := by
        intro i
        have hcomp : (signedPermHom n σ ε).comp
            (Polynomial.aeval (MvPolynomial.X i ^ 2 : MvPolynomial (Fin n) ℚ)) =
            Polynomial.aeval (MvPolynomial.X (σ i) ^ 2 : MvPolynomial (Fin n) ℚ) := by
          apply Polynomial.algHom_ext
          simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_pow, signedPermHom_X, smul_pow]
          by_cases hε : ε i <;> simp [hε]
        exact congrArg (fun φ => φ g) hcomp
      simp_rw [hterm]
      exact Fintype.prod_equiv σ
        (fun i => Polynomial.aeval (MvPolynomial.X (σ i) ^ 2) g)
        (fun i => Polynomial.aeval (MvPolynomial.X i ^ 2) g) (fun _ => rfl)
    · intro hg0 x
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, hg0]
  · intro m hm e hsum
    have hzero : ∀ i : Fin m, e i = 0 := by
      intro i
      have hle : e i ^ 2 ≤ 0 := by
        have hmem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
        have := Finset.single_le_sum (fun j _ => sq_nonneg (e j)) hmem
        linarith
      nlinarith [sq_nonneg (e i)]
    have hprod0 : ∏ i : Fin m, e i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, hm⟩) (hzero ⟨0, hm⟩)
    linarith
