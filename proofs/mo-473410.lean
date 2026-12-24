import OMAStatements.S_mo_473410

open OMA.S_mo_473410

namespace OMA_Helpers

lemma hd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : DifferentiableAt ℝ f x) (i : Fin n) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s)) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
  have h2 : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact h.hasFDerivAt
  exact h2.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))

lemma pd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : DifferentiableAt ℝ f x) (i : Fin n) :
    pderiv i f x = fderiv ℝ f x (Pi.single i 1) := (hd h i).deriv

lemma hp {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : DifferentiableAt ℝ f x) (i : Fin n) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s)) (pderiv i f x) (x i) := by
  rw [pd h]; exact hd h i

lemma dp {n : ℕ} {f : (Fin n → ℝ) → ℝ} (h : ContDiff ℝ 2 f) (i : Fin n) :
    Differentiable ℝ (pderiv i f) := by
  have e : pderiv i f = fun y => fderiv ℝ f y (Pi.single i 1) := by
    funext y
    exact pd (h.differentiable (by norm_num) y) i
  rw [e]
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact (h1.differentiable (by norm_num)).clm_apply (differentiable_const _)

lemma num {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    mcNum f x = lapl f x * gradNormSq f x
      - ∑ i, pderiv i f x * ∑ j, pderiv i (pderiv j f) x * pderiv j f x := by
  unfold mcNum gradNormSq
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Bmat, hess, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · simp; ring
  · exact Finset.sum_congr rfl fun j _ => by ring

lemma gpos {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : grad f x ≠ 0) :
    0 < gradNormSq f x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

lemma part1 (n : ℕ) (P : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (h : ContDiff ℝ 2 P) (hg : grad P x ≠ 0) :
    divVec (unitNormal P) x = mcNum P x / (gradNorm P x) ^ 3 := by
  have G := gpos hg
  have N : 0 < gradNorm P x := Real.sqrt_pos.mpr G
  have NN : gradNorm P x ^ 2 = gradNormSq P x := Real.sq_sqrt G.le
  have key : ∀ i, pderiv i (fun y => unitNormal P y i) x =
      (pderiv i (pderiv i P) x * gradNormSq P x
        - pderiv i P x * ∑ j, pderiv i (pderiv j P) x * pderiv j P x) / gradNorm P x ^ 3 := by
    intro i
    have a : HasDerivAt (fun s : ℝ => gradNormSq P (Function.update x i s))
        (2 * ∑ j, pderiv i (pderiv j P) x * pderiv j P x) (x i) := by
      unfold gradNormSq
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hp (dp h j x) i).fun_pow 2).congr_deriv ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp; ring
    have b := a.sqrt (by simpa using G.ne')
    have c := (hp (dp h i x) i).fun_div b (by simpa using (Real.sqrt_pos.mpr G).ne')
    refine c.deriv.trans ?_
    simp only [Function.update_eq_self]
    change (_ * gradNorm P x - _ * (_ / (2 * gradNorm P x))) / gradNorm P x ^ 2 = _
    rw [← NN]
    field_simp
  unfold divVec
  rw [Finset.sum_congr rfl fun i _ => key i, ← Finset.sum_div, Finset.sum_sub_distrib,
    ← Finset.sum_mul, num]
  rfl

lemma pmul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  refine ((hp hf i).fun_mul (hp hg i)).deriv.trans ?_
  simp

lemma padd {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x :=
  ((hp hf i).fun_add (hp hg i)).deriv

lemma part2 (n : ℕ) (f P : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hf : ContDiff ℝ 2 f) (h : ContDiff ℝ 2 P) (h0 : P x = 0) :
      mcNum (fun y => f y * P y) x = (f x) ^ 3 * mcNum P x ∧
      (f x ≠ 0 → grad P x ≠ 0 →
        divVec (unitNormal (fun y => f y * P y)) x =
          (if 0 < f x then (1 : ℝ) else -1) * divVec (unitNormal P) x) := by
  have Df := hf.differentiable (by norm_num)
  have DP := h.differentiable (by norm_num)
  have g1 : ∀ i, pderiv i (fun y => f y * P y) = 
      fun y => pderiv i f y * P y + f y * pderiv i P y := fun i => by
    funext y; exact pmul (Df y) (DP y) i
  have g2 : ∀ i, pderiv i (fun y => f y * P y) x = f x * pderiv i P x := fun i => by
    rw [g1]; simp [h0]
  have g3 : ∀ i j, pderiv i (pderiv j (fun y => f y * P y)) x =
      pderiv j f x * pderiv i P x + pderiv i f x * pderiv j P x
        + f x * pderiv i (pderiv j P) x := fun i j => by
    rw [g1, padd ((dp hf j x).fun_mul (DP x)) ((Df x).fun_mul (dp h j x)),
      pmul (dp hf j x) (DP x), pmul (Df x) (dp h j x), h0]
    ring
  have gn : gradNormSq (fun y => f y * P y) x = f x ^ 2 * gradNormSq P x := by
    simp only [gradNormSq, g2, mul_pow, Finset.mul_sum]
  have A : mcNum (fun y => f y * P y) x = (f x) ^ 3 * mcNum P x := by
    rw [num, num, gn]
    have l : lapl (fun y => f y * P y) x =
        2 * (∑ i, pderiv i f x * pderiv i P x) + f x * lapl P x := by
      simp only [lapl, g3, Finset.sum_add_distrib, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have m : ∀ i, ∑ j, pderiv i (pderiv j (fun y => f y * P y)) x * pderiv j (fun y => f y * P y) x
        = f x * (pderiv i P x * (∑ j, pderiv j f x * pderiv j P x)
          + pderiv i f x * gradNormSq P x
          + f x * ∑ j, pderiv i (pderiv j P) x * pderiv j P x) := fun i => by
      simp only [g2, g3, gradNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have m2 : ∑ i, pderiv i (fun y => f y * P y) x *
        ∑ j, pderiv i (pderiv j (fun y => f y * P y)) x * pderiv j (fun y => f y * P y) x
        = f x ^ 2 * (gradNormSq P x * (∑ j, pderiv j f x * pderiv j P x)
          + (∑ j, pderiv j f x * pderiv j P x) * gradNormSq P x
          + f x * ∑ i, pderiv i P x * ∑ j, pderiv i (pderiv j P) x * pderiv j P x) := by
      simp only [m]
      simp only [g2]
      conv_rhs => rw [show gradNormSq P x * (∑ j, pderiv j f x * pderiv j P x) = ∑ i, pderiv i P x ^ 2 * (∑ j, pderiv j f x * pderiv j P x) from Finset.sum_mul _ _ _, Finset.sum_mul, Finset.mul_sum (a := f x),
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [l, m2]
    ring
  refine ⟨A, fun fx hg => ?_⟩
  have hg' : grad (fun y => f y * P y) x ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    change pderiv i _ x ≠ 0
    rw [g2]
    exact mul_ne_zero fx hi
  have N : gradNorm P x ≠ 0 := (Real.sqrt_pos.mpr (gpos hg)).ne'
  rw [part1 n _ x (hf.mul h) hg', part1 n P x h hg, A]
  have e : gradNorm (fun y => f y * P y) x = |f x| * gradNorm P x := by
    rw [gradNorm, gn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]; rfl
  rw [e]
  split_ifs with s
  · rw [abs_of_pos s]; field_simp
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp s) fx)]; field_simp

lemma part3 (n : ℕ) (R : ℝ) (x : Fin n → ℝ) (hR : 0 < R)
    (h0 : (∑ i : Fin n, (x i) ^ 2) - R ^ 2 = 0) :
    divVec (unitNormal (fun y : Fin n → ℝ => (∑ i : Fin n, (y i) ^ 2) - R ^ 2)) x
      = (n - 1) / R := by
  have g1 : ∀ i, pderiv i (fun y : Fin n → ℝ => (∑ i : Fin n, (y i) ^ 2) - R ^ 2)
      = fun y => 2 * y i := fun i => by
    funext y
    have a := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hasDerivAt_pi.mp (hasDerivAt_update y i (y i)) j).fun_pow 2).sub_const (R ^ 2)
    refine a.deriv.trans ?_
    simp [Pi.single_apply]
  have g2 : ∀ i j, pderiv i (fun y : Fin n → ℝ => 2 * y j) x = if i = j then 2 else 0 :=
    fun i j => by
    have a := (hasDerivAt_pi.mp (hasDerivAt_update x i (x i)) j).const_mul 2
    refine a.deriv.trans ?_
    simp [Pi.single_apply, eq_comm]
  have hs : ∑ i, x i ^ 2 = R ^ 2 := by linarith
  have gn : gradNormSq (fun y : Fin n → ℝ => (∑ i : Fin n, (y i) ^ 2) - R ^ 2) x = (2 * R) ^ 2 := by
    simp only [gradNormSq, g1, mul_pow, ← Finset.mul_sum, hs]
  have gg : gradNorm (fun y : Fin n → ℝ => (∑ i : Fin n, (y i) ^ 2) - R ^ 2) x = 2 * R := by
    rw [gradNorm, gn, Real.sqrt_sq (by positivity)]
  rw [part1 n _ x (by fun_prop), gg, num, gn]
  · simp only [lapl, g1, g2]
    simp only [if_true, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ∑ i, 2 * x i * (2 * (2 * x i)) = 8 * R ^ 2 := by
      rw [← hs, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    field_simp
    ring
  · intro h
    have : gradNormSq (fun y : Fin n → ℝ => (∑ i : Fin n, (y i) ^ 2) - R ^ 2) x = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      change pderiv i _ x = 0 at this
      rw [this]; norm_num
    rw [gn] at this
    exact absurd this (by positivity)

lemma part4 (x : Fin 3 → ℝ) : mcNum (fun y : Fin 3 → ℝ => y 2 - y 0 * y 1) x = 2 * x 0 * x 1 := by
  have c : ∀ (i j : Fin 3) (y : Fin 3 → ℝ), HasDerivAt (fun s : ℝ => Function.update y i s j)
      ((Pi.single i 1 : Fin 3 → ℝ) j) (y i) := fun i j y =>
    hasDerivAt_pi.mp (hasDerivAt_update y i (y i)) j
  have g : ∀ i, pderiv i (fun y : Fin 3 → ℝ => y 2 - y 0 * y 1) = fun y =>
      (Pi.single i 1 : Fin 3 → ℝ) 2 - ((Pi.single i 1 : Fin 3 → ℝ) 0 * y 1
        + y 0 * (Pi.single i 1 : Fin 3 → ℝ) 1) := fun i => by
    funext y
    refine ((c i 2 y).fun_sub ((c i 0 y).fun_mul (c i 1 y))).deriv.trans ?_
    simp
  have g2 : ∀ i j, pderiv i (pderiv j (fun y : Fin 3 → ℝ => y 2 - y 0 * y 1)) x =
      - ((Pi.single j 1 : Fin 3 → ℝ) 0 * (Pi.single i 1 : Fin 3 → ℝ) 1
        + (Pi.single i 1 : Fin 3 → ℝ) 0 * (Pi.single j 1 : Fin 3 → ℝ) 1) := fun i j => by
    rw [g]
    exact ((((c i 1 x).const_mul _).fun_add ((c i 0 x).mul_const _)).const_sub _).deriv
  rw [num]
  simp only [lapl, gradNormSq, g2, Fin.sum_univ_three]
  simp only [g]
  simp [Pi.single_apply]
  ring

open MvPolynomial in
lemma tdp {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [pderiv_monomial]
  by_cases h : s i = 0
  · simp [h]
  refine (totalDegree_monomial_le _ _).trans ?_
  have h1 := le_totalDegree hs
  have h2 : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]; omega
  have h3 : (s - Finsupp.single i 1).degree + (Finsupp.single i 1).degree = s.degree := by
    rw [← map_add, tsub_add_cancel_of_le h2]
  simp only [Finsupp.degree_single] at h3
  change s.degree ≤ _ at h1
  change (s - Finsupp.single i 1).degree ≤ _
  omega

open MvPolynomial in
lemma part5 (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
      (P.totalDegree ≤ 1 → mcPoly P = 0) ∧
      (∀ d : ℕ, 2 ≤ d → P.totalDegree ≤ d → (mcPoly P).totalDegree ≤ 3 * d - 4) := by
  constructor
  · intro h
    have z : ∀ i j, MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0 := fun i j => by
      have := tdp P j
      rw [totalDegree_eq_zero_iff_eq_C.mp (show (MvPolynomial.pderiv j P).totalDegree = 0 by omega)]
      simp
    simp [mcPoly, z]
  · intro d hd h
    have a : ∀ i, (MvPolynomial.pderiv i P).totalDegree ≤ d - 1 := fun i => by
      have := tdp P i
      omega
    have b : ∀ i j, (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).totalDegree ≤ d - 2 :=
      fun i j => by
        have := tdp (MvPolynomial.pderiv j P) i
        have := a j
        omega
    unfold mcPoly
    refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ => ?_
    have c : ((if i = j then ∑ k, MvPolynomial.pderiv k (MvPolynomial.pderiv k P) else 0) -
        MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).totalDegree ≤ d - 2 := by
      refine (totalDegree_sub _ _).trans (max_le ?_ (b i j))
      split_ifs
      · exact totalDegree_finsetSum_le fun k _ => b k k
      · simp
    refine (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_mul _ _).trans
      (add_le_add (a i) c)) (a j)).trans ?_)
    omega

open MvPolynomial in
lemma part6 (d : ℕ) (hd : 2 ≤ d) :
    (mcPoly (X 0 ^ d + X 1 ^ d + X 2 ^ d : MvPolynomial (Fin 3) ℝ)).totalDegree = 3 * d - 4 := by
  have hP : (X 0 ^ d + X 1 ^ d + X 2 ^ d : MvPolynomial (Fin 3) ℝ).IsHomogeneous d :=
    ((isHomogeneous_X_pow 0 d).add (isHomogeneous_X_pow 1 d)).add (isHomogeneous_X_pow 2 d)
  refine IsHomogeneous.totalDegree (n := 3 * d - 4) ?_ ?_
  · unfold mcPoly
    have b := fun i j => (hP.pderiv (i := j)).pderiv (i := i)
    refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    have c : ((if i = j then ∑ k, MvPolynomial.pderiv k (MvPolynomial.pderiv k (X 0 ^ d + X 1 ^ d + X 2 ^ d : MvPolynomial (Fin 3) ℝ)) else 0) -
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (X 0 ^ d + X 1 ^ d + X 2 ^ d))).IsHomogeneous (d - 1 - 1) := by
      refine IsHomogeneous.sub ?_ (b i j)
      split_ifs
      · exact IsHomogeneous.sum _ _ _ fun k _ => b k k
      · exact isHomogeneous_zero _ _ _
    have := ((hP.pderiv (i := i)).mul c).mul (hP.pderiv (i := j))
    convert this using 1
    omega
  · intro h
    have e := congrArg (eval (fun _ => (1:ℝ))) h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    simp [mcPoly, Fin.sum_univ_three, pderiv_X, Pi.single_apply, Derivation.leibniz_pow, Derivation.leibniz] at e
    have : (0:ℝ) ≤ k := k.cast_nonneg
    ring_nf at e
    have : (0:ℝ) < 48 + (k:ℝ) * 120 + (k:ℝ) ^ 2 * 108 + (k:ℝ) ^ 3 * 42 + (k:ℝ) ^ 4 * 6 := by
      positivity
    linarith

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_473410.main := by
  refine ⟨part1, part2, ?_, ?_, part5, part6⟩
  · intro n R x hn hR P h0
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (n:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n:ℝ) ≠ 0 := by linarith
    rw [part3 n R x hR h0]
    constructor
    · field_simp
    · intro h
      field_simp at h
      linarith
  · intro x P
    have := part4 x
    refine ⟨this, ?_⟩
    rw [this]
    simp
