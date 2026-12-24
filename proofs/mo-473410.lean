import OMAStatements.S_mo_473410
import Mathlib

open Real OMA.S_mo_473410

private lemma hasDerivAt_pderiv_of_contDiff {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s : ℝ => f (Function.update x i s)) (pderiv i f x) (x i) := by
  have hupd : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hji : j = i
    · subst hji
      simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
    · simpa only [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
        hasDerivAt_const (x i) (x j)
  have hfd : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have h0 : Function.update x i (x i) = x := Function.update_eq_self i x
  have hfd' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [h0]; exact hfd.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => f (Function.update x i s))
      (fderiv ℝ f x (Pi.single i 1)) (x i) :=
    hfd'.comp_hasDerivAt (x i) hupd
  have hd : pderiv i f x = fderiv ℝ f x (Pi.single i 1) := hcomp.deriv
  rw [hd]
  exact hcomp

private lemma contDiff_pderiv_of_contDiff {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {m : ℕ} (hf : ContDiff ℝ (m + 1) f) (i : Fin n) :
    ContDiff ℝ m (pderiv i f) := by
  have heq : pderiv i f = fun x => fderiv ℝ f x (Pi.single i 1) := by
    funext x
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos m)
    have hupd : HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
      · simpa only [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
          hasDerivAt_const (x i) (x j)
    have h0 : Function.update x i (x i) = x := Function.update_eq_self i x
    have hfd' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      rw [h0]; exact (hf1.differentiable one_ne_zero x).hasFDerivAt
    exact (hfd'.comp_hasDerivAt (x i) hupd).deriv
  rw [heq]
  have hdf : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp hdf

private lemma gradNormSq_pos {n : ℕ} {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : grad P x ≠ 0) : 0 < gradNormSq P x := by
  have hnn : 0 ≤ gradNormSq P x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro hz
  apply hg
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (pderiv j P x))).mp hz.symm
    i (Finset.mem_univ _)
  exact sq_eq_zero_iff.mp hi

private lemma div_unitNormal_eq {n : ℕ} {P : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hP : ContDiff ℝ 2 P) (hg : grad P x ≠ 0) :
    divVec (unitNormal P) x = mcNum P x / (gradNorm P x) ^ 3 := by
  have hSpos : 0 < gradNormSq P x := gradNormSq_pos hg
  have hrpos : 0 < gradNorm P x := Real.sqrt_pos.mpr hSpos
  have hr2 : gradNorm P x ^ 2 = gradNormSq P x := Real.sq_sqrt hSpos.le
  have hpd1 : ∀ j : Fin n, ContDiff ℝ 1 (pderiv j P) := fun j =>
    contDiff_pderiv_of_contDiff (m := 1) hP j
  have hterm : ∀ i : Fin n,
      pderiv i (fun y => unitNormal P y i) x =
        (pderiv i (pderiv i P) x * gradNormSq P x -
          ∑ j : Fin n, pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x) /
        (gradNorm P x) ^ 3 := by
    intro i
    have hPi : HasDerivAt (fun s => pderiv i P (Function.update x i s))
        (pderiv i (pderiv i P) x) (x i) := hasDerivAt_pderiv_of_contDiff (hpd1 i) x i
    have hS : HasDerivAt (fun s => gradNormSq P (Function.update x i s))
        (∑ j : Fin n, 2 * pderiv j P x * pderiv i (pderiv j P) x) (x i) := by
      change HasDerivAt (fun s => ∑ j : Fin n, (pderiv j P (Function.update x i s)) ^ 2) _ (x i)
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hj := hasDerivAt_pderiv_of_contDiff (hpd1 j) x i
      have hpow : HasDerivAt (fun s => (pderiv j P (Function.update x i s)) ^ 2)
          (↑(2 : ℕ) * (pderiv j P (Function.update x i (x i))) ^ (2 - 1) *
            pderiv i (pderiv j P) x) (x i) := hj.pow 2
      exact hpow.congr_deriv (by rw [Function.update_eq_self]; push_cast; ring)
    have hsq : HasDerivAt (fun s => gradNorm P (Function.update x i s))
        ((∑ j : Fin n, 2 * pderiv j P x * pderiv i (pderiv j P) x) /
          (2 * gradNorm P x)) (x i) := by
      change HasDerivAt (fun s => Real.sqrt (gradNormSq P (Function.update x i s))) _ (x i)
      have h0 : gradNormSq P (Function.update x i (x i)) ≠ 0 := by
        rw [Function.update_eq_self]; exact hSpos.ne'
      have hsr := hS.sqrt h0
      exact hsr.congr_deriv (by simp only [Function.update_eq_self, gradNorm])
    have h0r : gradNorm P (Function.update x i (x i)) ≠ 0 := by
      rw [Function.update_eq_self]; exact hrpos.ne'
    have hdiv_raw := hPi.div hsq h0r
    have hd : pderiv i (fun y => unitNormal P y i) x =
        (pderiv i (pderiv i P) x * gradNorm P x -
          pderiv i P x * ((∑ j : Fin n, 2 * pderiv j P x * pderiv i (pderiv j P) x) /
            (2 * gradNorm P x))) / (gradNorm P x) ^ 2 := by
      have hd' := hdiv_raw.deriv
      rw [Function.update_eq_self] at hd'
      exact hd'
    rw [hd]
    have hrne : gradNorm P x ≠ 0 := hrpos.ne'
    have hsum_half :
        (∑ j : Fin n, 2 * pderiv j P x * pderiv i (pderiv j P) x) / 2 =
          ∑ j : Fin n, pderiv i (pderiv j P) x * pderiv j P x := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_mul :
        pderiv i P x * ∑ j : Fin n, pderiv i (pderiv j P) x * pderiv j P x =
          ∑ j : Fin n, pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    field_simp [hrne]
    rw [hr2]
    have : pderiv i P x * ∑ j : Fin n, 2 * pderiv j P x * pderiv i (pderiv j P) x =
        2 * ∑ j : Fin n, pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x := by
      rw [← hsum_mul, ← hsum_half]; ring
    linarith
  simp only [divVec, hterm, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp only [mcNum, Bmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hess, lapl, gradNormSq]
  have h1 : ∑ i : Fin n, ∑ j : Fin n,
      pderiv i P x * ((∑ k : Fin n, pderiv k (pderiv k P) x) * (if i = j then 1 else 0)) *
        pderiv j P x =
      (∑ k : Fin n, pderiv k (pderiv k P) x) * ∑ i : Fin n, (pderiv i P x) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    ring
  have hsub : ∑ i : Fin n, ∑ j : Fin n,
      pderiv i P x * ((∑ k : Fin n, pderiv k (pderiv k P) x) * (if i = j then 1 else 0) -
        pderiv i (pderiv j P) x) * pderiv j P x =
      (∑ i : Fin n, ∑ j : Fin n,
        pderiv i P x * ((∑ k : Fin n, pderiv k (pderiv k P) x) * (if i = j then 1 else 0)) *
          pderiv j P x) -
      ∑ i : Fin n, ∑ j : Fin n,
        pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub, h1]

private lemma pderiv_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : Fin n → ℝ) (i : Fin n) :
    pderiv i (fun y => f y * g y) x = pderiv i f x * g x + f x * pderiv i g x := by
  have hd := ((hasDerivAt_pderiv_of_contDiff hf x i).mul
    (hasDerivAt_pderiv_of_contDiff hg x i)).deriv
  rw [Function.update_eq_self] at hd
  exact hd

private lemma mcNum_eq_formula {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    mcNum f x = lapl f x * gradNormSq f x -
      ∑ i : Fin n, ∑ j : Fin n, pderiv i f x * pderiv i (pderiv j f) x * pderiv j f x := by
  simp only [mcNum, Bmat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hess, gradNormSq]
  have hsub : ∑ i : Fin n, ∑ j : Fin n,
      pderiv i f x * (lapl f x * (if i = j then 1 else 0) - pderiv i (pderiv j f) x) *
        pderiv j f x =
      (∑ i : Fin n, ∑ j : Fin n,
        pderiv i f x * (lapl f x * (if i = j then 1 else 0)) * pderiv j f x) -
      ∑ i : Fin n, ∑ j : Fin n,
        pderiv i f x * pderiv i (pderiv j f) x * pderiv j f x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsub]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  ring

private lemma mcPoly_pderiv_totalDegree_le {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : MvPolynomial.coeff (s + Finsupp.single i 1) P ≠ 0 := by
    intro h0; simp [h0] at hs
  have hdeg : (s + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun t => t.sum (fun _ e => e)) (MvPolynomial.mem_support_iff.mpr hne)
  have hsum_eq : (s + Finsupp.single i 1).sum (fun _ e => e) = s.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  omega

private lemma mcPoly_pderiv_eq_zero_of_totalDegree_eq_zero {n : ℕ} (P : MvPolynomial (Fin n) ℝ)
    (h : P.totalDegree = 0) (i : Fin n) : MvPolynomial.pderiv i P = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h]
  simp

private lemma mcPoly_totalDegree_bound {n : ℕ} (P : MvPolynomial (Fin n) ℝ) {d : ℕ}
    (hd : 2 ≤ d) (hP : P.totalDegree ≤ d) : (mcPoly P).totalDegree ≤ 3 * d - 4 := by
  simp only [mcPoly]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun i _ => (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  have hdi : (MvPolynomial.pderiv i P).totalDegree ≤ d - 1 :=
    (mcPoly_pderiv_totalDegree_le P i).trans (Nat.sub_le_sub_right hP 1)
  have hdj : (MvPolynomial.pderiv j P).totalDegree ≤ d - 1 :=
    (mcPoly_pderiv_totalDegree_le P j).trans (Nat.sub_le_sub_right hP 1)
  have hdij : ∀ a b : Fin n,
      (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)).totalDegree ≤ d - 2 := fun a b => by
    have hb : (MvPolynomial.pderiv b P).totalDegree ≤ d - 1 :=
      (mcPoly_pderiv_totalDegree_le P b).trans (Nat.sub_le_sub_right hP 1)
    have ha := (mcPoly_pderiv_totalDegree_le (MvPolynomial.pderiv b P) a).trans
      (Nat.sub_le_sub_right hb 1)
    exact ha.trans (by omega)
  have hΔ : (∑ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k P)).totalDegree ≤ d - 2 :=
    (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => hdij k k)
  have hB : ((if i = j then ∑ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k P) else 0) -
      MvPolynomial.pderiv i (MvPolynomial.pderiv j P)).totalDegree ≤ d - 2 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hdij i j))
    split_ifs
    · exact hΔ
    · simp
  have h1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.pderiv i P)
    ((if i = j then ∑ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k P) else 0) -
      MvPolynomial.pderiv i (MvPolynomial.pderiv j P))
  have h2 := MvPolynomial.totalDegree_mul
    (MvPolynomial.pderiv i P *
      ((if i = j then ∑ k : Fin n, MvPolynomial.pderiv k (MvPolynomial.pderiv k P) else 0) -
        MvPolynomial.pderiv i (MvPolynomial.pderiv j P)))
    (MvPolynomial.pderiv j P)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_473410.main := by
  refine ⟨fun n P x hP hg => div_unitNormal_eq hP hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro n f P x hf hP hPx
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
    have hP1 : ContDiff ℝ 1 P := hP.of_le (by norm_num)
    have hfd1 : ∀ j, ContDiff ℝ 1 (pderiv j f) := fun j => contDiff_pderiv_of_contDiff (m := 1) hf j
    have hPd1 : ∀ j, ContDiff ℝ 1 (pderiv j P) := fun j => contDiff_pderiv_of_contDiff (m := 1) hP j
    have hg1 : ∀ j, pderiv j (fun y => f y * P y) x = f x * pderiv j P x := by
      intro j; rw [pderiv_mul hf1 hP1 x j, hPx]; ring
    have hg2 : ∀ i j, pderiv i (pderiv j (fun y => f y * P y)) x =
        pderiv i f x * pderiv j P x + pderiv j f x * pderiv i P x +
        f x * pderiv i (pderiv j P) x := by
      intro i j
      have heq : pderiv j (fun y => f y * P y) =
          fun y => pderiv j f y * P y + f y * pderiv j P y := funext fun y => pderiv_mul hf1 hP1 y j
      rw [heq]
      have hA := (hasDerivAt_pderiv_of_contDiff (hfd1 j) x i).mul
        (hasDerivAt_pderiv_of_contDiff hP1 x i)
      have hB := (hasDerivAt_pderiv_of_contDiff hf1 x i).mul
        (hasDerivAt_pderiv_of_contDiff (hPd1 j) x i)
      have hd := (hA.add hB).deriv
      rw [Function.update_eq_self] at hd
      change pderiv i (fun y => pderiv j f y * P y + f y * pderiv j P y) x = _
      have hd' : pderiv i (fun y => pderiv j f y * P y + f y * pderiv j P y) x =
          (pderiv i (pderiv j f) x * P x + pderiv j f x * pderiv i P x) +
          (pderiv i f x * pderiv j P x + f x * pderiv i (pderiv j P) x) := hd
      rw [hd', hPx]; ring
    have hS : gradNormSq (fun y => f y * P y) x = (f x) ^ 2 * gradNormSq P x := by
      simp only [gradNormSq, hg1, mul_pow, ← Finset.mul_sum]
    have hlap : lapl (fun y => f y * P y) x =
        f x * lapl P x + 2 * ∑ i : Fin n, pderiv i f x * pderiv i P x := by
      simp only [lapl, hg2]
      calc ∑ i : Fin n, (pderiv i f x * pderiv i P x + pderiv i f x * pderiv i P x +
              f x * pderiv i (pderiv i P) x)
          = ∑ i : Fin n, (f x * pderiv i (pderiv i P) x + 2 * (pderiv i f x * pderiv i P x)) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = f x * ∑ i : Fin n, pderiv i (pderiv i P) x +
              2 * ∑ i : Fin n, pderiv i f x * pderiv i P x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hQeq : mcNum (fun y => f y * P y) x = (f x) ^ 3 * mcNum P x := by
      rw [mcNum_eq_formula, mcNum_eq_formula, hlap, hS]
      have hquad :
          ∑ i : Fin n, ∑ j : Fin n,
            pderiv i (fun y => f y * P y) x *
              pderiv i (pderiv j (fun y => f y * P y)) x *
              pderiv j (fun y => f y * P y) x =
          (f x) ^ 3 * ∑ i : Fin n, ∑ j : Fin n,
            pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x +
          2 * (f x) ^ 2 * (∑ i : Fin n, pderiv i f x * pderiv i P x) * gradNormSq P x := by
        simp only [hg1, hg2, gradNormSq]
        have hsp :
            ∑ i : Fin n, ∑ j : Fin n,
              f x * pderiv i P x *
                (pderiv i f x * pderiv j P x + pderiv j f x * pderiv i P x +
                  f x * pderiv i (pderiv j P) x) *
                (f x * pderiv j P x) =
            ∑ i : Fin n, ∑ j : Fin n,
              (f x) ^ 3 * (pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x) +
            ∑ i : Fin n, ∑ j : Fin n,
              (f x) ^ 2 * (pderiv i f x * pderiv i P x) * (pderiv j P x) ^ 2 +
            ∑ i : Fin n, ∑ j : Fin n,
              (f x) ^ 2 * (pderiv i P x) ^ 2 * (pderiv j f x * pderiv j P x) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsp]
        have ha : ∑ i : Fin n, ∑ j : Fin n,
            (f x) ^ 3 * (pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x) =
            (f x) ^ 3 * ∑ i : Fin n, ∑ j : Fin n,
              pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x := by
          simp only [Finset.mul_sum]
        have hb : ∑ i : Fin n, ∑ j : Fin n,
            (f x) ^ 2 * (pderiv i f x * pderiv i P x) * (pderiv j P x) ^ 2 =
            (f x) ^ 2 * (∑ i : Fin n, pderiv i f x * pderiv i P x) *
              ∑ j : Fin n, (pderiv j P x) ^ 2 := by
          calc ∑ i : Fin n, ∑ j : Fin n,
                (f x) ^ 2 * (pderiv i f x * pderiv i P x) * (pderiv j P x) ^ 2
              = ∑ i : Fin n, ((f x) ^ 2 * (pderiv i f x * pderiv i P x)) *
                  ∑ j : Fin n, (pderiv j P x) ^ 2 :=
                Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = (∑ i : Fin n, (f x) ^ 2 * (pderiv i f x * pderiv i P x)) *
                  ∑ j : Fin n, (pderiv j P x) ^ 2 := (Finset.sum_mul _ _ _).symm
            _ = (f x) ^ 2 * (∑ i : Fin n, pderiv i f x * pderiv i P x) *
                  ∑ j : Fin n, (pderiv j P x) ^ 2 := by rw [← Finset.mul_sum]
        have hc : ∑ i : Fin n, ∑ j : Fin n,
            (f x) ^ 2 * (pderiv i P x) ^ 2 * (pderiv j f x * pderiv j P x) =
            (f x) ^ 2 * (∑ i : Fin n, pderiv i f x * pderiv i P x) *
              ∑ j : Fin n, (pderiv j P x) ^ 2 := by
          rw [Finset.sum_comm]
          calc ∑ j : Fin n, ∑ i : Fin n,
                (f x) ^ 2 * (pderiv i P x) ^ 2 * (pderiv j f x * pderiv j P x)
              = ∑ j : Fin n, ∑ i : Fin n,
                (f x) ^ 2 * (pderiv j f x * pderiv j P x) * (pderiv i P x) ^ 2 :=
                Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            _ = (f x) ^ 2 * (∑ j : Fin n, pderiv j f x * pderiv j P x) *
                  ∑ i : Fin n, (pderiv i P x) ^ 2 := hb
        rw [ha, hb, hc]; ring
      rw [hquad]; ring
    refine ⟨hQeq, ?_⟩
    intro hfx hgP
    have hgg : grad (fun y => f y * P y) x ≠ 0 := by
      intro hz; apply hgP; funext j
      have := congrFun hz j
      change pderiv j (fun y => f y * P y) x = 0 at this
      rw [hg1 j] at this
      exact (mul_eq_zero.mp this).resolve_left hfx
    rw [div_unitNormal_eq (hf.mul hP) hgg, div_unitNormal_eq hP hgP, hQeq]
    have hnorm : gradNorm (fun y => f y * P y) x = |f x| * gradNorm P x := by
      simp only [gradNorm, hS, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
    rw [hnorm, mul_pow]
    have hSpos := gradNormSq_pos hgP
    have hrne : gradNorm P x ≠ 0 := (Real.sqrt_pos.mpr hSpos).ne'
    split_ifs with hp
    · rw [abs_of_pos hp]; field_simp [hp.ne', hrne]
    · have hn : f x < 0 := lt_of_le_of_ne (not_lt.mp hp) hfx
      rw [abs_of_neg hn]; field_simp [hn.ne, hrne]
  · intro n R x hn hR P hPx
    have hPcd : ContDiff ℝ 2 P :=
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2).sub contDiff_const
    have hp1 : ∀ (i : Fin n) (y : Fin n → ℝ), pderiv i P y = 2 * y i := by
      intro i y
      have hsum : HasDerivAt (fun s : ℝ => ∑ j : Fin n, (Function.update y i s j) ^ 2)
          (∑ j : Fin n, if j = i then 2 * y i else 0) (y i) := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (↑(2 : ℕ) * (y j) ^ (2 - 1) * 1) (y j) :=
            (hasDerivAt_id' (y j)).pow 2
          simpa only [Function.update_self, if_true] using
            hsq.congr_deriv (by push_cast; ring)
        · simpa only [Function.update_of_ne hji, if_neg hji] using
            hasDerivAt_const (y i) ((y j) ^ 2)
      have hd := (hsum.sub_const (R ^ 2)).deriv
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_zero] at hd
      exact hd
    have hp2 : ∀ (i j : Fin n) (y : Fin n → ℝ),
        pderiv i (pderiv j P) y = if i = j then 2 else 0 := by
      intro i j y
      have heq : pderiv j P = fun z => 2 * z j := funext (hp1 j)
      rw [heq]
      change deriv (fun s : ℝ => 2 * Function.update y i s j) (y i) = _
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, if_true]
        exact ((hasDerivAt_id' (y i)).const_mul (2 : ℝ)).congr_deriv (by ring) |>.deriv
      · simp only [Function.update_of_ne (Ne.symm hij), if_neg hij, deriv_const]
    have hsumsq : ∑ i : Fin n, (x i) ^ 2 = R ^ 2 := by
      change (∑ i : Fin n, (x i) ^ 2) - R ^ 2 = 0 at hPx; linarith
    have hS : gradNormSq P x = 4 * R ^ 2 := by
      simp only [gradNormSq, hp1]
      calc ∑ i : Fin n, (2 * x i) ^ 2 = 4 * ∑ i : Fin n, (x i) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = 4 * R ^ 2 := by rw [hsumsq]
    have hgn : gradNorm P x = 2 * R := by
      simp only [gradNorm, hS]
      have : (4 : ℝ) * R ^ 2 = (2 * R) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    have hgne : grad P x ≠ 0 := by
      intro hz
      have h0 : gradNormSq P x = 0 := by
        simp only [gradNormSq]; exact Finset.sum_eq_zero fun i _ => by
          have := congrFun hz i; simp only [grad, Pi.zero_apply] at this; simp [this]
      linarith [sq_pos_of_pos hR]
    have hlap : lapl P x = 2 * (n : ℝ) := by
      simp only [lapl, hp2, if_true, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hQ : mcNum P x = 8 * ((n : ℝ) - 1) * R ^ 2 := by
      rw [mcNum_eq_formula, hlap, hS]
      have hq : ∑ i : Fin n, ∑ j : Fin n, pderiv i P x * pderiv i (pderiv j P) x * pderiv j P x =
          8 * R ^ 2 := by
        simp only [hp1, hp2, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        calc ∑ i : Fin n, 2 * x i * 2 * (2 * x i) = 8 * ∑ i : Fin n, (x i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 8 * R ^ 2 := by rw [hsumsq]
      rw [hq]; ring
    have hdiv : divVec (unitNormal P) x = ((n : ℝ) - 1) / R := by
      rw [div_unitNormal_eq hPcd hgne, hQ, hgn]; field_simp [hR.ne']; ring
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hdiv]
    constructor
    · field_simp [hn1, hR.ne']
    · intro h
      field_simp [hnpos.ne', hR.ne'] at h
      linarith
  · intro x P
    have hp0 : ∀ y : Fin 3 → ℝ, pderiv 0 P y = -y 1 := fun y => by
      have heq : (fun s : ℝ => P (Function.update y 0 s)) = fun s => y 2 - s * y 1 := by
        funext s; simp only [P, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
      change deriv (fun s : ℝ => P (Function.update y 0 s)) (y 0) = -y 1
      rw [heq]
      exact (((hasDerivAt_const (y 0) (y 2)).sub ((hasDerivAt_id' (y 0)).mul_const (y 1))).congr_deriv
        (by ring)).deriv
    have hp1 : ∀ y : Fin 3 → ℝ, pderiv 1 P y = -y 0 := fun y => by
      have heq : (fun s : ℝ => P (Function.update y 1 s)) = fun s => y 2 - y 0 * s := by
        funext s; simp only [P, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
      change deriv (fun s : ℝ => P (Function.update y 1 s)) (y 1) = -y 0
      rw [heq]
      exact (((hasDerivAt_const (y 1) (y 2)).sub ((hasDerivAt_id' (y 1)).const_mul (y 0))).congr_deriv
        (by ring)).deriv
    have hp2 : ∀ y : Fin 3 → ℝ, pderiv 2 P y = 1 := fun y => by
      have heq : (fun s : ℝ => P (Function.update y 2 s)) = fun s => s - y 0 * y 1 := by
        funext s; simp only [P, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      change deriv (fun s : ℝ => P (Function.update y 2 s)) (y 2) = 1
      rw [heq]
      exact (((hasDerivAt_id' (y 2)).sub_const (y 0 * y 1)).congr_deriv (by ring)).deriv
    have h00 : pderiv 0 (pderiv 0 P) x = 0 := by
      rw [show pderiv 0 P = fun y => -y 1 from funext hp0]
      simp [pderiv, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0), deriv_const]
    have h11 : pderiv 1 (pderiv 1 P) x = 0 := by
      rw [show pderiv 1 P = fun y => -y 0 from funext hp1]
      simp [pderiv, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), deriv_const]
    have h22 : pderiv 2 (pderiv 2 P) x = 0 := by
      rw [show pderiv 2 P = fun _ => 1 from funext hp2]
      simp [pderiv, deriv_const]
    have h01 : pderiv 0 (pderiv 1 P) x = -1 := by
      rw [show pderiv 1 P = fun y => -y 0 from funext hp1]
      change deriv (fun s : ℝ => -(Function.update x 0 s 0)) (x 0) = -1
      simp only [Function.update_self]; exact (hasDerivAt_id' (x 0)).neg.deriv
    have h10 : pderiv 1 (pderiv 0 P) x = -1 := by
      rw [show pderiv 0 P = fun y => -y 1 from funext hp0]
      change deriv (fun s : ℝ => -(Function.update x 1 s 1)) (x 1) = -1
      simp only [Function.update_self]; exact (hasDerivAt_id' (x 1)).neg.deriv
    have h02 : pderiv 0 (pderiv 2 P) x = 0 := by
      rw [show pderiv 2 P = fun _ => 1 from funext hp2]; simp [pderiv, deriv_const]
    have h12 : pderiv 1 (pderiv 2 P) x = 0 := by
      rw [show pderiv 2 P = fun _ => 1 from funext hp2]; simp [pderiv, deriv_const]
    have h20 : pderiv 2 (pderiv 0 P) x = 0 := by
      rw [show pderiv 0 P = fun y => -y 1 from funext hp0]
      simp [pderiv, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), deriv_const]
    have h21 : pderiv 2 (pderiv 1 P) x = 0 := by
      rw [show pderiv 1 P = fun y => -y 0 from funext hp1]
      simp [pderiv, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), deriv_const]
    have hlap : lapl P x = 0 := by
      simp only [lapl, Fin.sum_univ_three, h00, h11, h22]; norm_num
    have hQ : mcNum P x = 2 * x 0 * x 1 := by
      rw [mcNum_eq_formula, hlap, zero_mul, zero_sub]
      simp only [Fin.sum_univ_three, hp0, hp1, hp2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
      ring
    rw [hQ]
    exact ⟨rfl, by simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or]⟩
  · intro n P
    constructor
    · intro hle
      simp only [mcPoly]
      by_cases h0 : P.totalDegree = 0
      · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp [mcPoly_pderiv_eq_zero_of_totalDegree_eq_zero P h0 i]
      · have hdeg1 : ∀ i j : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = 0 := by
          intro i j
          have hd1 : (MvPolynomial.pderiv j P).totalDegree = 0 := by
            have := mcPoly_pderiv_totalDegree_le P j; omega
          exact mcPoly_pderiv_eq_zero_of_totalDegree_eq_zero _ hd1 i
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        simp [hdeg1]
    · intro d hd hP
      exact mcPoly_totalDegree_bound P hd hP
  · intro d hd P
    have hPdeg : P.totalDegree ≤ d := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        · simp [MvPolynomial.totalDegree_X_pow]
      · simp [MvPolynomial.totalDegree_X_pow]
    have hle : (mcPoly P).totalDegree ≤ 3 * d - 4 := mcPoly_totalDegree_bound P hd hPdeg
    have hge : 3 * d - 4 ≤ (mcPoly P).totalDegree := by
      have hp1 : ∀ i : Fin 3, MvPolynomial.pderiv i P =
          MvPolynomial.C (d : ℝ) * MvPolynomial.X i ^ (d - 1) := by
        intro i
        have hpx : ∀ a b : Fin 3, MvPolynomial.pderiv a (MvPolynomial.X b ^ d : MvPolynomial (Fin 3) ℝ) =
            if a = b then MvPolynomial.C (d : ℝ) * MvPolynomial.X b ^ (d - 1) else 0 := by
          intro a b
          rw [Derivation.leibniz_pow]
          by_cases hab : a = b
          · subst hab
            simp only [if_true, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, nsmul_eq_mul,
              MvPolynomial.C_eq_coe_nat]
          · simp only [if_neg hab, MvPolynomial.pderiv_X_of_ne (Ne.symm hab), mul_zero, smul_zero]
        fin_cases i <;> simp [P, map_add, hpx]
      have hp2 : ∀ i j : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
          if i = j then
            MvPolynomial.C ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) * MvPolynomial.X i ^ (d - 2)
          else 0 := by
        intro i j
        rw [hp1 j]
        by_cases hij : i = j
        · subst hij
          simp only [if_true, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
            Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, mul_one, nsmul_eq_mul,
            map_mul, Nat.sub_sub, zero_add, mul_zero]
          have hcn : ((d - 1 : ℕ) : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C ((d - 1 : ℕ) : ℝ) :=
            (MvPolynomial.C_eq_coe_nat (d - 1)).symm
          rw [hcn]; ring
        · simp only [if_neg hij, Derivation.leibniz, MvPolynomial.pderiv_C, smul_eq_mul,
            Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (Ne.symm hij), mul_zero,
            smul_zero, zero_add]
      let m : Fin 3 →₀ ℕ := Finsupp.single 0 (2 * d - 2) + Finsupp.single 1 (d - 2)
      have hcoeff : MvPolynomial.coeff m (mcPoly P) =
          if d = 2 then 2 * (d : ℝ) ^ 3 * ((d - 1 : ℕ) : ℝ)
          else (d : ℝ) ^ 3 * ((d - 1 : ℕ) : ℝ) := by
        have hm01 : MvPolynomial.coeff m
            ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ (2 * d - 2) *
              MvPolynomial.X 1 ^ (d - 2)) = 1 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]
        have hm02 : MvPolynomial.coeff m
            ((MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ (2 * d - 2) *
              MvPolynomial.X 2 ^ (d - 2)) = if d = 2 then 1 else 0 := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
          by_cases hd2 : d = 2
          · subst hd2; rw [if_pos rfl, if_pos (by simp [m])]; norm_num
          · rw [if_neg hd2, if_neg]; intro heq
            have h2 := DFunLike.congr_fun heq 2
            simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
              Fin.val_one, Fin.val_two] at h2; norm_num at h2; omega
        have hm_zero : ∀ a b : Fin 3, a ≠ b → ¬(a = 0 ∧ b = 1) → ¬(a = 0 ∧ b = 2) →
            MvPolynomial.coeff m
              ((MvPolynomial.X a : MvPolynomial (Fin 3) ℝ) ^ (2 * d - 2) *
                MvPolynomial.X b ^ (d - 2)) = 0 := by
          intro a b hab hne01 hne02
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have h0 := DFunLike.congr_fun heq 0
          fin_cases a <;> fin_cases b
          · exact hab rfl
          · exact hne01 ⟨rfl, rfl⟩
          · exact hne02 ⟨rfl, rfl⟩
          · simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
              Fin.val_one, Fin.val_two] at h0; norm_num at h0; omega
          · exact hab rfl
          · simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
              Fin.val_one, Fin.val_two] at h0; norm_num at h0; omega
          · simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
              Fin.val_one, Fin.val_two] at h0; norm_num at h0; omega
          · simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
              Fin.val_one, Fin.val_two] at h0; norm_num at h0; omega
          · exact hab rfl
        have hΔ : (∑ k : Fin 3, MvPolynomial.pderiv k (MvPolynomial.pderiv k P)) =
            MvPolynomial.C ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
              ∑ k : Fin 3, MvPolynomial.X k ^ (d - 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by simp only [hp2, if_true]
        have hterm_eq : ∀ i : Fin 3,
            (∑ j : Fin 3,
              MvPolynomial.pderiv i P *
                ((if i = j then ∑ k : Fin 3, MvPolynomial.pderiv k (MvPolynomial.pderiv k P) else 0) -
                  MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) *
                MvPolynomial.pderiv j P) =
            MvPolynomial.C ((d : ℝ) ^ 3 * ((d - 1 : ℕ) : ℝ)) *
              (MvPolynomial.X i ^ (2 * d - 2) *
                ((∑ k : Fin 3, MvPolynomial.X k ^ (d - 2)) - MvPolynomial.X i ^ (d - 2))) := by
          intro i
          rw [Finset.sum_eq_single i]
          · rw [if_pos rfl, hΔ, hp2 i i, if_pos rfl, hp1 i]
            have hexp : (MvPolynomial.X i ^ (d - 1) : MvPolynomial (Fin 3) ℝ) *
                MvPolynomial.X i ^ (d - 1) = MvPolynomial.X i ^ (2 * d - 2) := by
              rw [← pow_add]; congr 1; omega
            have hc : (MvPolynomial.C (d : ℝ) : MvPolynomial (Fin 3) ℝ) *
                MvPolynomial.C ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
                MvPolynomial.C (d : ℝ) = MvPolynomial.C ((d : ℝ) ^ 3 * ((d - 1 : ℕ) : ℝ)) := by
              rw [← map_mul, ← map_mul]; congr 1; ring
            rw [← mul_sub, mul_comm (MvPolynomial.C (d : ℝ)) (MvPolynomial.X i ^ (d - 1))]
            calc MvPolynomial.X i ^ (d - 1) * MvPolynomial.C (d : ℝ) *
                  (MvPolynomial.C ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
                    ((∑ k : Fin 3, MvPolynomial.X k ^ (d - 2)) - MvPolynomial.X i ^ (d - 2))) *
                  (MvPolynomial.X i ^ (d - 1) * MvPolynomial.C (d : ℝ))
                = (MvPolynomial.C (d : ℝ) * MvPolynomial.C ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) *
                    MvPolynomial.C (d : ℝ)) *
                  ((MvPolynomial.X i ^ (d - 1) * MvPolynomial.X i ^ (d - 1)) *
                    ((∑ k : Fin 3, MvPolynomial.X k ^ (d - 2)) - MvPolynomial.X i ^ (d - 2))) := by
                  ring
              _ = MvPolynomial.C ((d : ℝ) ^ 3 * ((d - 1 : ℕ) : ℝ)) *
                    (MvPolynomial.X i ^ (2 * d - 2) *
                      ((∑ k : Fin 3, MvPolynomial.X k ^ (d - 2)) - MvPolynomial.X i ^ (d - 2))) := by
                  rw [hc, hexp]
          · intro j _ hji
            rw [if_neg (Ne.symm hji), hp2 i j, if_neg (Ne.symm hji), sub_zero, mul_zero, zero_mul]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        have hsimpl : mcPoly P = ∑ i : Fin 3,
            MvPolynomial.C ((d : ℝ) ^ 3 * ((d - 1 : ℕ) : ℝ)) *
              (MvPolynomial.X i ^ (2 * d - 2) *
                ((∑ k : Fin 3, MvPolynomial.X k ^ (d - 2)) - MvPolynomial.X i ^ (d - 2))) := by
          unfold mcPoly; dsimp only
          exact Finset.sum_congr rfl fun i _ => hterm_eq i
        rw [hsimpl, Fin.sum_univ_three]
        simp only [Fin.sum_univ_three, Fin.isValue, map_add, MvPolynomial.coeff_C_mul]
        have h0s : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ (d - 2) +
            MvPolynomial.X 1 ^ (d - 2) + MvPolynomial.X 2 ^ (d - 2) - MvPolynomial.X 0 ^ (d - 2) =
            MvPolynomial.X 1 ^ (d - 2) + MvPolynomial.X 2 ^ (d - 2) := by abel
        have h1s : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ (d - 2) +
            MvPolynomial.X 1 ^ (d - 2) + MvPolynomial.X 2 ^ (d - 2) - MvPolynomial.X 1 ^ (d - 2) =
            MvPolynomial.X 0 ^ (d - 2) + MvPolynomial.X 2 ^ (d - 2) := by abel
        have h2s : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ^ (d - 2) +
            MvPolynomial.X 1 ^ (d - 2) + MvPolynomial.X 2 ^ (d - 2) - MvPolynomial.X 2 ^ (d - 2) =
            MvPolynomial.X 0 ^ (d - 2) + MvPolynomial.X 1 ^ (d - 2) := by abel
        rw [h0s, h1s, h2s, mul_add, mul_add, mul_add]
        simp only [MvPolynomial.coeff_add, mul_assoc, MvPolynomial.coeff_C_mul]
        have hdm : d * 2 = 2 * d := mul_comm d 2
        simp only [MvPolynomial.coeff_add, hdm, hm01, hm02,
          hm_zero 1 0 (by decide) (by decide) (by decide),
          hm_zero 1 2 (by decide) (by decide) (by decide)]
        simp only [mul_add, MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, mul_one]
        by_cases hd2 : d = 2
        · simp only [hd2, if_true]
          rw [if_neg (by intro heq; have h0 := DFunLike.congr_fun heq 0; simp [m] at h0; omega),
              if_neg (by intro heq; have h0 := DFunLike.congr_fun heq 0; simp [m] at h0; omega)]
          ring
        · simp only [hd2, if_false]
          rw [if_neg (by intro heq; have h0 := DFunLike.congr_fun heq 0; simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0; norm_num at h0; omega),
              if_neg (by intro heq; have h0 := DFunLike.congr_fun heq 0; simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0; norm_num at h0; omega)]
          ring
      have hne : MvPolynomial.coeff m (mcPoly P) ≠ 0 := by
        rw [hcoeff]
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hd1pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 1)
        split_ifs <;> positivity
      have hmem : m ∈ (mcPoly P).support := MvPolynomial.mem_support_iff.mpr hne
      have hmsum : m.sum (fun _ e => e) = 3 * d - 4 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
        simp only [m, Finsupp.add_apply, Finsupp.single_apply, Fin.ext_iff, Fin.val_zero,
          Fin.val_one, Fin.val_two]
        norm_num; omega
      rw [← hmsum]
      exact Finset.le_sup (f := fun t => t.sum (fun _ e => e)) hmem
    exact le_antisymm hle hge
