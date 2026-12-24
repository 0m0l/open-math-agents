import OMAStatements.S_mo_423253
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

open OMA.S_mo_423253
open Polynomial

namespace OMA.P_mo_423253

@[simp] lemma qzero (a : ℝ) : scaledHermitePoly a 0 = 1 := by simp [scaledHermitePoly, hermitePoly]
@[simp] lemma qone (a : ℝ) : scaledHermitePoly a 1 = C (Real.sqrt a) * X := by simp [scaledHermitePoly, hermitePoly]
lemma qrec (a : ℝ) (m : ℕ) : scaledHermitePoly a (m+2) =
    C (Real.sqrt a) * X * scaledHermitePoly a (m+1) - C (m+1 : ℝ) * scaledHermitePoly a m := by
  simp [scaledHermitePoly, hermitePoly, sub_comp, mul_comp]

lemma qdeg (a : ℝ) (ha : 0 < a) : ∀ m, (scaledHermitePoly a m).natDegree = m := by
  refine Nat.twoStepInduction (by simp) (by simp [natDegree_C_mul_X _ (Real.sqrt_ne_zero'.mpr ha)]) ?_
  intro m h0 h1
  have hn : scaledHermitePoly a (m+1) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at h1
    omega
  rw [qrec, natDegree_sub_eq_left_of_natDegree_lt, mul_assoc,
    natDegree_C_mul (Real.sqrt_ne_zero'.mpr ha), natDegree_X_mul hn, h1]
  rw [mul_assoc, natDegree_C_mul (Real.sqrt_ne_zero'.mpr ha), natDegree_X_mul hn, h1]
  exact (natDegree_C_mul_le _ _).trans_lt (by rw [h0]; omega)

lemma qder (a : ℝ) : ∀ m, derivative (scaledHermitePoly a (m+1)) =
    C (Real.sqrt a * (m+1 : ℝ)) * scaledHermitePoly a m := by
  refine Nat.twoStepInduction (by simp) ?_ ?_
  · rw [show 1+1=2 by decide, qrec]
    simp [derivative_mul, derivative_sub, map_mul, map_add]
    ring
  · intro m h0 h1
    rw [show m+2+1=m+1+2 by omega, qrec (a:=a) (m+1)]
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add,
      mul_one, h1, h0]
    rw [qrec a m]
    push_cast
    simp only [map_mul, map_add, map_one, C_ofNat]
    ring

lemma qeigen (a : ℝ) (ha : 0 < a) (m : ℕ) :
    wittenLaplacian1D a (scaledHermitePoly a m) = -C (a * (m : ℝ)) * scaledHermitePoly a m := by
  have hs : C (Real.sqrt a) * C (Real.sqrt a) = C a := by
    rw [← map_mul, Real.mul_self_sqrt ha.le]
  rcases m with _ | _ | m
  · simp [wittenLaplacian1D]
  · simp [wittenLaplacian1D, derivative_mul, map_mul]
    ring
  · rw [wittenLaplacian1D, qder a (m+1), derivative_mul, derivative_C, zero_mul, zero_add, qder a m]
    rw [qrec a m]
    push_cast
    simp only [map_mul, map_add, map_one, ← hs]
    ring

lemma countTuples (n M : ℕ) :
    Fintype.card { m : Fin n → Fin (M+1) // ∑ i : Fin n, (m i : ℕ) ≤ M } =
      Nat.choose (M+n) n := by
  classical
  let e : { m : Fin n → Fin (M+1) // ∑ i : Fin n, (m i : ℕ) ≤ M } ≃
      { f : Fin (n+1) → ℕ // ∑ i, f i = M } :=
    { toFun := fun f => ⟨Fin.cons (M - ∑ i, (f.val i : ℕ)) (fun i => (f.val i : ℕ)), by
        rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; omega⟩
      invFun := fun f => ⟨fun i => ⟨f.val i.succ, by
          have h := Finset.single_le_sum (f := f.val) (fun j _ => Nat.zero_le (f.val j)) (Finset.mem_univ i.succ)
          rw [f.property] at h
          omega⟩, by
        have h := f.property
        rw [Fin.sum_univ_succ] at h
        exact Nat.le_of_add_left_le h.le⟩
      left_inv := by
        intro f; apply Subtype.ext; funext i; apply Fin.ext; simp
      right_inv := by
        intro f; apply Subtype.ext; funext i
        have h := f.property
        rw [Fin.sum_univ_succ] at h
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; omega
        · simp }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype (Fin (n+1)) M).symm),
    Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show n+1+M-1=M+n by omega, Nat.choose_symm_add]

lemma chooseLarge (n k : ℕ) (hn : 1 ≤ n) : k < (k+n).choose n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp
  | succ k ih =>
    change k < (k+(r+1)).choose r.succ at ih
    rw [show k+1+(r+1)=k+(r+1)+1 by omega, Nat.choose_succ_succ]
    have h := Nat.choose_pos (by omega : r ≤ k+(r+1))
    omega

lemma eigenLE (n k M : ℕ) (hn : 1 ≤ n) :
    gaussianEigenvalue n k ≤ M ↔ k < (M+n).choose n := by
  have hm := Nat.sInf_mem (s := {m : ℕ | k < (m+n).choose n}) ⟨k, chooseLarge n k hn⟩
  change k < (gaussianEigenvalue n k+n).choose n at hm
  exact ⟨fun h => hm.trans_le (Nat.choose_le_choose n (by omega)), fun h => Nat.sInf_le h⟩

lemma eigenZero (n : ℕ) (hn : 1 ≤ n) : gaussianEigenvalue n 0 = 0 := by
  exact Nat.eq_zero_of_le_zero ((eigenLE n 0 0 hn).2 (by simp))

lemma eigenOne (n : ℕ) (hn : 1 ≤ n) : gaussianEigenvalue n 1 = 1 := by
  have h := (eigenLE n 1 1 hn).2 (by rw [add_comm, Nat.choose_succ_self_right]; omega)
  have h' : ¬ gaussianEigenvalue n 1 ≤ 0 := by simp [eigenLE n 1 0 hn]
  omega

lemma eigenBounds (n k : ℕ) (hn : 1 ≤ n) :
    (gaussianEigenvalue n k)^n ≤ n.factorial*k ∧ n.factorial*k < (gaussianEigenvalue n k+n)^n ∧
    (gaussianEigenvalue n k : ℝ) ≤ ((n.factorial : ℝ)*(k : ℝ))^((1 : ℝ)/(n : ℝ)) ∧
    ((n.factorial : ℝ)*(k : ℝ))^((1 : ℝ)/(n : ℝ)) < (gaussianEigenvalue n k : ℝ)+(n : ℝ) := by
  let l := gaussianEigenvalue n k
  have hu : k < (l+n).choose n := (eigenLE n k l hn).1 le_rfl
  have hU : n.factorial*k < (l+n)^n := by
    calc
      _ < n.factorial * (l+n).choose n := Nat.mul_lt_mul_of_pos_left hu (Nat.factorial_pos _)
      _ = (l+n).descFactorial n := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ _ := Nat.descFactorial_le_pow _ _
  have hL : l^n ≤ n.factorial*k := by
    by_cases hl : l = 0
    · simp [hl, show n ≠ 0 by omega]
    have hx : (l-1+n).choose n ≤ k := Nat.le_of_not_gt (fun h => by
      have := (eigenLE n k (l-1) hn).2 h
      change l ≤ l-1 at this
      omega)
    have h := Nat.pow_sub_le_descFactorial (l-1+n) n
    rw [show l-1+n+1-n=l by omega, Nat.descFactorial_eq_factorial_mul_choose] at h
    exact h.trans (Nat.mul_le_mul_left _ hx)
  have hr : (((n.factorial : ℝ)*(k : ℝ))^((1 : ℝ)/(n : ℝ)))^n = (n.factorial : ℝ)*(k : ℝ) := by
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega : n ≠ 0)]
  refine ⟨hL, hU, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).1
    rw [hr]; exact_mod_cast hL
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : n ≠ 0)).1
    rw [hr]; exact_mod_cast hU

end OMA.P_mo_423253

open OMA.P_mo_423253

theorem OMA.solution : type_of% @OMA.S_mo_423253.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨fun m => ⟨?_, qdeg a ha m, qeigen a ha m⟩, ?_⟩
    · cases m with
      | zero => simp
      | succ m => intro h; have hd := qdeg a ha (m+1); rw [h, natDegree_zero] at hd; omega
    · intro n m x
      simp_rw [qeigen a ha, eval_mul, eval_neg, eval_C]
      calc
        _ = ∑ i : Fin n, (-(a * (m i : ℝ))) *
            ∏ j : Fin n, eval (x j) (scaledHermitePoly a (m j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun j : Fin n => eval (x j) (scaledHermitePoly a (m j))) hi]
        _ = _ := by rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  · intro n hn
    exact ⟨countTuples n, eigenZero n hn, eigenOne n hn, fun k M => eigenLE n k M hn, fun k => eigenBounds n k hn⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · intro c k B hc hk
      have h : 0 < gaussianEigenvalue n k := by
        by_contra! h
        have := (eigenLE n k 0 hn).1 h
        simp at this
        omega
      have hp : 0 < (gaussianEigenvalue n k : ℝ) := by exact_mod_cast h
      refine ⟨max c (B / (gaussianEigenvalue n k : ℝ) + 1), le_max_left _ _, ?_⟩
      apply (div_lt_iff₀ hp).1
      exact (lt_add_one _).trans_le (le_max_right _ _)
    · intro a k ha
      rw [eigenOne n hn, Nat.cast_one, mul_one]
      exact mul_le_mul_of_nonneg_left (eigenBounds n k hn).2.2.1 ha.le
  · intro a p
    simp [wittenLaplacian1D, derivative_sub, derivative_mul]
  · intro a lam p ha hd he
    have hp : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hd; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p.natDegree ≠ 0)
    change p.natDegree = m+1 at hm
    have hz : (derivative (derivative p)).coeff p.natDegree = 0 :=
      coeff_eq_zero_of_natDegree_lt ((natDegree_derivative_le _).trans_lt (by
        have := natDegree_derivative_le p
        omega))
    have h := congrArg (fun q : Polynomial ℝ => q.coeff p.natDegree) he
    simp only [wittenLaplacian1D, coeff_sub, hz, mul_assoc, coeff_C_mul, neg_mul, coeff_neg] at h
    rw [hm, coeff_X_mul, coeff_derivative] at h
    have hl : p.coeff (m+1) ≠ 0 := by
      rw [← hm, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hp
    have heq : lam = a * (p.natDegree : ℝ) := by
      rw [hm]
      push_cast
      apply mul_right_cancel₀ hl
      linarith only [h]
    exact ⟨heq, by rw [heq]; exact le_mul_of_one_le_right ha.le (by exact_mod_cast hd)⟩
