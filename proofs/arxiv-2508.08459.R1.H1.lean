-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2508_08459_R1

namespace OMA.Proof_arxiv_2508_08459_R1_H1

open Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius

private def indFlipRate (α β : ℝ) (a : Bool) : ℝ :=
  if a then β else α

private lemma flipRate_eq_indFlipRate {p : Bool → Bool → ℝ}
    (hfalse : p false false = p false true) (htrue : p true false = p true true)
    {n : ℕ} (x : OMA.S_arxiv_2508_08459.Config n) (i : Fin n) :
    OMA.S_arxiv_2508_08459.flipRate p x i =
      indFlipRate (p false false) (1 - p true false) (x i) := by
  unfold OMA.S_arxiv_2508_08459.flipRate indFlipRate
  cases hx : x i <;> cases hr : OMA.S_arxiv_2508_08459.rightNeighbor x i <;>
    simp [hfalse, htrue]

private noncomputable def twoStateProb (α β t : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => (β + α * Real.exp (-(α + β) * t)) / (α + β)
  | false, true  => (α - α * Real.exp (-(α + β) * t)) / (α + β)
  | true,  false => (β - β * Real.exp (-(α + β) * t)) / (α + β)
  | true,  true  => (α + β * Real.exp (-(α + β) * t)) / (α + β)

private lemma twoStateProb_zero {α β : ℝ} (hγ : α + β ≠ 0) (a b : Bool) :
    twoStateProb α β 0 a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp only [twoStateProb, mul_zero, Real.exp_zero, mul_one,
    Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, sub_self, zero_div]
  · rw [add_comm, div_self hγ]
  · exact div_self hγ

private lemma twoStateProb_sum_bool {α β : ℝ} (hγ : α + β ≠ 0) (t : ℝ) (a : Bool) :
    ∑ b : Bool, twoStateProb α β t a b = 1 := by
  rw [Fintype.sum_bool]
  cases a <;> simp only [twoStateProb] <;> field_simp <;> ring

private lemma hasDerivAt_twoStateProb {α β : ℝ} (hγ : α + β ≠ 0) (a b : Bool) (t : ℝ) :
    HasDerivAt (fun s => twoStateProb α β s a b)
      (twoStateProb α β t a (!b) * indFlipRate α β (!b) -
        twoStateProb α β t a b * indFlipRate α β b) t := by
  have hexp : HasDerivAt (fun s => Real.exp (-(α + β) * s))
      (-(α + β) * Real.exp (-(α + β) * t)) t := by
    have hlin : HasDerivAt (fun s => -(α + β) * s) (-(α + β)) t := by
      have h0 := (hasDerivAt_id' t).const_mul (-(α + β))
      rw [mul_one] at h0
      exact h0
    have hexp0 := hlin.exp
    rw [mul_comm] at hexp0
    exact hexp0
  cases a <;> cases b
  · have h1 : HasDerivAt (fun s => (β + α * Real.exp (-(α + β) * s)) / (α + β))
        ((α * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) t :=
      ((hexp.const_mul α).const_add β).div_const (α + β)
    have hd : ((α * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) =
        twoStateProb α β t false (!false) * indFlipRate α β (!false) -
          twoStateProb α β t false false * indFlipRate α β false := by
      change (α * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β) =
        ((α - α * Real.exp (-(α + β) * t)) / (α + β)) * β -
          ((β + α * Real.exp (-(α + β) * t)) / (α + β)) * α
      field_simp
      ring
    rw [← hd]
    exact h1
  · have h1 : HasDerivAt (fun s => (α - α * Real.exp (-(α + β) * s)) / (α + β))
        ((0 - α * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) t :=
      ((hasDerivAt_const t α).sub (hexp.const_mul α)).div_const (α + β)
    have hd : ((0 - α * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) =
        twoStateProb α β t false (!true) * indFlipRate α β (!true) -
          twoStateProb α β t false true * indFlipRate α β true := by
      change (0 - α * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β) =
        ((β + α * Real.exp (-(α + β) * t)) / (α + β)) * α -
          ((α - α * Real.exp (-(α + β) * t)) / (α + β)) * β
      field_simp
      ring
    rw [← hd]
    exact h1
  · have h1 : HasDerivAt (fun s => (β - β * Real.exp (-(α + β) * s)) / (α + β))
        ((0 - β * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) t :=
      ((hasDerivAt_const t β).sub (hexp.const_mul β)).div_const (α + β)
    have hd : ((0 - β * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) =
        twoStateProb α β t true (!false) * indFlipRate α β (!false) -
          twoStateProb α β t true false * indFlipRate α β false := by
      change (0 - β * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β) =
        ((α + β * Real.exp (-(α + β) * t)) / (α + β)) * β -
          ((β - β * Real.exp (-(α + β) * t)) / (α + β)) * α
      field_simp
      ring
    rw [← hd]
    exact h1
  · have h1 : HasDerivAt (fun s => (α + β * Real.exp (-(α + β) * s)) / (α + β))
        ((β * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) t :=
      ((hexp.const_mul β).const_add α).div_const (α + β)
    have hd : ((β * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β)) =
        twoStateProb α β t true (!true) * indFlipRate α β (!true) -
          twoStateProb α β t true true * indFlipRate α β true := by
      change (β * (-(α + β) * Real.exp (-(α + β) * t))) / (α + β) =
        ((β - β * Real.exp (-(α + β) * t)) / (α + β)) * α -
          ((α + β * Real.exp (-(α + β) * t)) / (α + β)) * β
      field_simp
      ring
    rw [← hd]
    exact h1

private noncomputable def prodTransition (α β t : ℝ) (n : ℕ) :
    Matrix (OMA.S_arxiv_2508_08459.Config n) (OMA.S_arxiv_2508_08459.Config n) ℝ :=
  Matrix.of fun x y => ∏ i : Fin n, twoStateProb α β t (x i) (y i)

private lemma prodTransition_zero {α β : ℝ} (hγ : α + β ≠ 0) (n : ℕ) :
    prodTransition α β 0 n = 1 := by
  ext x y
  simp only [prodTransition, Matrix.of_apply, twoStateProb_zero hγ, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra h
      exact hxy (funext fun i => not_not.mp fun hne => h ⟨i, hne⟩)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma update_not_eq_iff {n : ℕ} (z y : OMA.S_arxiv_2508_08459.Config n) (i : Fin n) :
    Function.update z i (!(z i)) = y ↔ z = Function.update y i (!(y i)) := by
  constructor <;> intro h <;> ext j <;> by_cases hj : j = i
  · subst hj
    have hi : (!z j) = y j := by
      have hj' := congrFun h j
      rwa [Function.update_self] at hj'
    rw [Function.update_self, ← hi, Bool.not_not]
  · have h' : z j = y j := by
      have hj' := congrFun h j
      rwa [Function.update_of_ne hj] at hj'
    rw [Function.update_of_ne hj, h']
  · subst hj
    have hi : z j = !(y j) := by
      have hj' := congrFun h j
      rwa [Function.update_self] at hj'
    rw [Function.update_self, hi, Bool.not_not]
  · have h' : z j = y j := by
      have hj' := congrFun h j
      rwa [Function.update_of_ne hj] at hj'
    rw [Function.update_of_ne hj, h']

private lemma prod_erase_mul_flip {α β t : ℝ} {n : ℕ}
    (x y : OMA.S_arxiv_2508_08459.Config n) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, twoStateProb α β t (x j) (y j)) *
      twoStateProb α β t (x i) (!(y i)) =
    prodTransition α β t n x (Function.update y i (!(y i))) := by
  simp only [prodTransition, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => twoStateProb α β t (x j) (Function.update y i (!(y i)) j)) (Finset.mem_univ i),
    mul_comm]
  congr 1
  · rw [Function.update_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma hasDerivAt_prodTransition_entry {p : Bool → Bool → ℝ}
    (hγ : p false false + (1 - p true false) ≠ 0)
    (hfalse : p false false = p false true) (htrue : p true false = p true true)
    (n : ℕ) (x y : OMA.S_arxiv_2508_08459.Config n) (t : ℝ) :
    HasDerivAt (fun s => prodTransition (p false false) (1 - p true false) s n x y)
      ((prodTransition (p false false) (1 - p true false) t n *
        OMA.S_arxiv_2508_08459.generator p n) x y) t := by
  set α := p false false
  set β := 1 - p true false
  have hprod : HasDerivAt
      (fun s => ∏ i : Fin n, twoStateProb α β s (x i) (y i))
      (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, twoStateProb α β t (x j) (y j)) •
          (twoStateProb α β t (x i) (!(y i)) * indFlipRate α β (!(y i)) -
            twoStateProb α β t (x i) (y i) * indFlipRate α β (y i))) t :=
    HasDerivAt.fun_finsetProd fun i _ => hasDerivAt_twoStateProb hγ (x i) (y i) t
  have hderiv_eq :
      (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, twoStateProb α β t (x j) (y j)) •
          (twoStateProb α β t (x i) (!(y i)) * indFlipRate α β (!(y i)) -
            twoStateProb α β t (x i) (y i) * indFlipRate α β (y i))) =
      (prodTransition α β t n * OMA.S_arxiv_2508_08459.generator p n) x y := by
    have hlhs :
        (∑ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, twoStateProb α β t (x j) (y j)) •
            (twoStateProb α β t (x i) (!(y i)) * indFlipRate α β (!(y i)) -
              twoStateProb α β t (x i) (y i) * indFlipRate α β (y i))) =
        (∑ i : Fin n,
          prodTransition α β t n x (Function.update y i (!(y i))) *
            indFlipRate α β (!(y i))) -
        (∑ i : Fin n,
          prodTransition α β t n x y * indFlipRate α β (y i)) := by
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, prod_erase_mul_flip]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc]
        congr 1
        simp only [prodTransition, Matrix.of_apply]
        rw [mul_comm, Finset.mul_prod_erase Finset.univ
          (fun j => twoStateProb α β t (x j) (y j)) (Finset.mem_univ i)]
    have hrhs :
        (prodTransition α β t n * OMA.S_arxiv_2508_08459.generator p n) x y =
        (∑ i : Fin n,
          prodTransition α β t n x (Function.update y i (!(y i))) *
            indFlipRate α β (!(y i))) -
        (∑ i : Fin n,
          prodTransition α β t n x y * indFlipRate α β (y i)) := by
      simp only [Matrix.mul_apply, OMA.S_arxiv_2508_08459.generator, Matrix.of_apply,
        mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm :
            ∑ z : OMA.S_arxiv_2508_08459.Config n,
              prodTransition α β t n x z *
                (if Function.update z i (!(z i)) = y then
                  OMA.S_arxiv_2508_08459.flipRate p z i else 0) =
            ∑ z : OMA.S_arxiv_2508_08459.Config n,
              if z = Function.update y i (!(y i)) then
                prodTransition α β t n x z * indFlipRate α β (z i) else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [flipRate_eq_indFlipRate hfalse htrue, mul_ite, mul_zero,
            update_not_eq_iff, α, β]
        rw [hterm]
        simp [Function.update_self]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hterm :
            ∑ z : OMA.S_arxiv_2508_08459.Config n,
              prodTransition α β t n x z *
                (if z = y then OMA.S_arxiv_2508_08459.flipRate p z i else 0) =
            ∑ z : OMA.S_arxiv_2508_08459.Config n,
              if z = y then prodTransition α β t n x z * indFlipRate α β (z i) else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [flipRate_eq_indFlipRate hfalse htrue, mul_ite, mul_zero]
        rw [hterm]
        simp
    rw [hlhs, hrhs]
  simpa only [prodTransition, Matrix.of_apply, hderiv_eq] using hprod

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) :
    A = ∑ x : m, ∑ y : m, (A x y) • Matrix.single x y (1 : ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  have hinner : ∀ x : m, (∑ y : m, if x = a ∧ y = b then A x y else 0) =
      if x = a then A x b else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx
      simp
    · simp [hx]
  simp [hinner]

private lemma hasDerivAt_prodTransition {p : Bool → Bool → ℝ}
    (hγ : p false false + (1 - p true false) ≠ 0)
    (hfalse : p false false = p false true) (htrue : p true false = p true true)
    (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => prodTransition (p false false) (1 - p true false) s n)
      (prodTransition (p false false) (1 - p true false) t n *
        OMA.S_arxiv_2508_08459.generator p n) t := by
  have hsum : HasDerivAt
      (fun s => ∑ x : OMA.S_arxiv_2508_08459.Config n,
        ∑ y : OMA.S_arxiv_2508_08459.Config n,
          (prodTransition (p false false) (1 - p true false) s n x y) •
            Matrix.single x y (1 : ℝ))
      (∑ x : OMA.S_arxiv_2508_08459.Config n,
        ∑ y : OMA.S_arxiv_2508_08459.Config n,
          ((prodTransition (p false false) (1 - p true false) t n *
            OMA.S_arxiv_2508_08459.generator p n) x y) •
            Matrix.single x y (1 : ℝ)) t := by
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
    exact (hasDerivAt_prodTransition_entry hγ hfalse htrue n x y t).smul_const
      (Matrix.single x y (1 : ℝ))
  have hfun : (fun s => ∑ x : OMA.S_arxiv_2508_08459.Config n,
        ∑ y : OMA.S_arxiv_2508_08459.Config n,
          (prodTransition (p false false) (1 - p true false) s n x y) •
            Matrix.single x y (1 : ℝ)) =
      (fun s => prodTransition (p false false) (1 - p true false) s n) := by
    funext s
    exact (matrix_eq_sum_single _).symm
  rw [hfun, ← matrix_eq_sum_single] at hsum
  exact hsum

private lemma prodTransition_eq_exp {p : Bool → Bool → ℝ}
    (hγ : p false false + (1 - p true false) ≠ 0)
    (hfalse : p false false = p false true) (htrue : p true false = p true true)
    (n : ℕ) (t : ℝ) :
    prodTransition (p false false) (1 - p true false) t n =
      NormedSpace.exp (t • OMA.S_arxiv_2508_08459.generator p n) := by
  let G := OMA.S_arxiv_2508_08459.generator p n
  let M := fun s : ℝ => prodTransition (p false false) (1 - p true false) s n
  let F := fun s : ℝ => M s * NormedSpace.exp (s • (-G))
  have hconst : F t = F 0 := by
    refine is_const_of_deriv_eq_zero (f := F) ?_ ?_ t 0
    · intro s
      exact ((hasDerivAt_prodTransition hγ hfalse htrue n s).fun_mul
        (hasDerivAt_exp_smul_const' (-G) s)).differentiableAt
    · intro s
      have hmul := (hasDerivAt_prodTransition hγ hfalse htrue n s).fun_mul
        (hasDerivAt_exp_smul_const' (-G) s)
      have hzero : (M s * G) * NormedSpace.exp (s • (-G)) +
          M s * ((-G) * NormedSpace.exp (s • (-G))) = 0 := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, add_neg_cancel]
      exact hmul.deriv.trans hzero
  have hF0 : F 0 = 1 := by
    simp only [F, M, zero_smul, NormedSpace.exp_zero, mul_one]
    exact prodTransition_zero hγ n
  have hFt : M t * NormedSpace.exp (t • (-G)) = 1 := hconst.trans hF0
  have hcomm : Commute (t • (-G)) (t • G) := by
    simp only [Commute, SemiconjBy, smul_neg, neg_mul, mul_neg]
  have hinv : NormedSpace.exp (t • (-G)) * NormedSpace.exp (t • G) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • (-G)) (t • G) hcomm]
    simp [smul_neg]
  calc M t = M t * 1 := (mul_one _).symm
    _ = M t * (NormedSpace.exp (t • (-G)) * NormedSpace.exp (t • G)) := by rw [hinv]
    _ = (M t * NormedSpace.exp (t • (-G))) * NormedSpace.exp (t • G) := by
        rw [Matrix.mul_assoc]
    _ = 1 * NormedSpace.exp (t • G) := by rw [hFt]
    _ = NormedSpace.exp (t • G) := one_mul _

private lemma cylinderProbability_eq_prod {p : Bool → Bool → ℝ}
    (hγ : p false false + (1 - p true false) ≠ 0)
    (hfalse : p false false = p false true) (htrue : p true false = p true true)
    {k n : ℕ} (hkn : k ≤ n) (pattern : OMA.S_arxiv_2508_08459.Config k)
    (initial : ℕ → Bool) (t : ℝ) :
    OMA.S_arxiv_2508_08459.cylinderProbability p pattern initial t n =
      ∏ i : Fin k, twoStateProb (p false false) (1 - p true false) t
        (initial i.val) (pattern i) := by
  set α := p false false
  set β := 1 - p true false
  unfold OMA.S_arxiv_2508_08459.cylinderProbability
  rw [← prodTransition_eq_exp hγ hfalse htrue n t]
  let w : Fin n → Bool → ℝ := fun j b =>
    if h : j.val < k then
      if b = pattern ⟨j.val, h⟩ then twoStateProb α β t (initial j.val) b else 0
    else
      twoStateProb α β t (initial j.val) b
  have hcond_iff : ∀ y : OMA.S_arxiv_2508_08459.Config n,
      (∀ i : Fin k, ∃ j : Fin n, j.val = i.val ∧ y j = pattern i) ↔
      (∀ j : Fin n, ∀ h : j.val < k, y j = pattern ⟨j.val, h⟩) := by
    intro y
    constructor
    · intro h j hlt
      obtain ⟨j', hj', hy'⟩ := h ⟨j.val, hlt⟩
      have hjj : j' = j := Fin.ext hj'
      rwa [hjj] at hy'
    · intro h i
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, rfl, ?_⟩
      exact h ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩ i.isLt
  have hterm : ∀ y : OMA.S_arxiv_2508_08459.Config n,
      (if ∀ i : Fin k, ∃ j : Fin n, j.val = i.val ∧ y j = pattern i then
        prodTransition α β t n (fun i => initial i.val) y else 0) =
      ∏ j : Fin n, w j (y j) := by
    intro y
    by_cases hy : ∀ i : Fin k, ∃ j : Fin n, j.val = i.val ∧ y j = pattern i
    · rw [if_pos hy]
      have hy' := (hcond_iff y).mp hy
      simp only [prodTransition, Matrix.of_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only [w]
      split_ifs with hlt heq
      · rfl
      · exact False.elim (heq (hy' j hlt))
      · rfl
    · rw [if_neg hy]
      have hnot : ¬ ∀ j : Fin n, ∀ h : j.val < k, y j = pattern ⟨j.val, h⟩ :=
        fun h => hy ((hcond_iff y).mpr h)
      have hex : ∃ j₀ : Fin n, ∃ h : j₀.val < k, y j₀ ≠ pattern ⟨j₀.val, h⟩ := by
        by_contra h
        exact hnot fun j hlt => not_not.mp fun hne => h ⟨j, hlt, hne⟩
      obtain ⟨j₀, hlt, hne⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [w, hlt, hne]
  have hsum_eq :
      (∑ y : OMA.S_arxiv_2508_08459.Config n,
        if ∀ i : Fin k, ∃ j : Fin n, j.val = i.val ∧ y j = pattern i then
          prodTransition α β t n (fun i => initial i.val) y else 0) =
      ∏ j : Fin n, ∑ b : Bool, w j b := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun y _ => hterm y
  rw [hsum_eq]
  have hfactor : ∀ j : Fin n,
      ∑ b : Bool, w j b =
        if h : j.val < k then twoStateProb α β t (initial j.val) (pattern ⟨j.val, h⟩) else 1 := by
    intro j
    dsimp only [w]
    split_ifs with hlt
    · simp
    · exact twoStateProb_sum_bool hγ t (initial j.val)
  simp_rw [hfactor]
  let e : Fin k ↪ Fin n := Fin.castLEEmb hkn
  have hsub : (Finset.univ.map e) ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi : (e i).val < k := i.isLt
    simp only [hi, ↓reduceDIte]
    rfl
  · intro j _ hj
    have hnot : ¬ j.val < k := by
      intro hlt
      apply hj
      rw [Finset.mem_map]
      refine ⟨⟨j.val, hlt⟩, Finset.mem_univ _, ?_⟩
      ext
      rfl
    simp [hnot]

private lemma tendsto_twoStateProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (a b : Bool) :
    Tendsto (fun t : ℝ => twoStateProb α β t a b) atTop
      (𝓝 (if b then α / (α + β) else β / (α + β))) := by
  have hγ : 0 < α + β := add_pos hα hβ
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(α + β) * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ => -(α + β) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  cases a <;> cases b <;> simp only [twoStateProb, Bool.false_eq_true, ↓reduceIte]
  · simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.add (hexp.const_mul α)).div_const (α + β))
  · simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds.sub (hexp.const_mul α)).div_const (α + β))
  · simpa only [mul_zero, sub_zero] using
      ((tendsto_const_nhds.sub (hexp.const_mul β)).div_const (α + β))
  · simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds.add (hexp.const_mul β)).div_const (α + β))

end OMA.Proof_arxiv_2508_08459_R1_H1

theorem OMA.solution : OMA.R_arxiv_2508_08459_R1.H1 := by
  open OMA.Proof_arxiv_2508_08459_R1_H1 Filter in
  intro p _hp hpos hfalse htrue k pattern _hk initial
  have hα : 0 < p false false := (hpos false).1
  have hβ : 0 < 1 - p true false := sub_pos.mpr (hpos false).2
  have hγ : p false false + (1 - p true false) ≠ 0 := ne_of_gt (add_pos hα hβ)
  refine ⟨fun t => ∏ i : Fin k,
    twoStateProb (p false false) (1 - p true false) t (initial i.val) (pattern i), ?_, ?_⟩
  · intro t _ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hkn
    exact (cylinderProbability_eq_prod hγ hfalse htrue hkn pattern initial t).symm
  · exact tendsto_finsetProd Finset.univ fun i _ =>
      tendsto_twoStateProb hα hβ (initial i.val) (pattern i)
