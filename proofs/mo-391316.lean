import OMAStatements.S_mo_391316

open OMA.S_mo_391316
open scoped Matrix BigOperators
open Finset Matrix Polynomial

namespace OMA.P_mo_391316

lemma gram {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    (spike v t)ᵀ * spike v t =
      1 + vecMulVec (fun i => (t^2 - 1) * v i) v := by
  have hdot : v ⬝ᵥ (fun i => (t - 1) * v i) = t - 1 := by
    calc
      _ = (t - 1) * ∑ i, v i ^ 2 := by
        rw [dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hv, mul_one]
  have he : (vecMulVec (fun i => (t - 1) * v i) v)ᵀ =
      vecMulVec (fun i => (t - 1) * v i) v := by
    ext i j
    simp [vecMulVec]
    ring
  unfold spike
  rw [transpose_add, transpose_one, he, add_mul, mul_add, mul_add,
    one_mul, one_mul, mul_one, vecMulVec_mul_vecMulVec, hdot]
  ext i j
  simp [vecMulVec]
  ring

lemma cp {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (a : ℝ)
    (h : 1 ≤ Fintype.card ι) :
    (1 + vecMulVec (fun i => a * v i) v).charpoly =
      (X - 1) ^ (Fintype.card ι - 1) *
        (X - C (1 + a * ∑ i, v i ^ 2)) := by
  have hd : (fun i => a * v i) ⬝ᵥ v = a * ∑ i, v i ^ 2 := by
    simp only [dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hs : (1 + vecMulVec (fun i => a * v i) v : Matrix ι ι ℝ) =
      vecMulVec (fun i => a * v i) v - Matrix.scalar ι (-1) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.one_apply, hij, vecMulVec] <;> ring
  rw [hs, charpoly_sub_scalar, charpoly_vecMulVec, hd]
  rw [show Fintype.card ι = Fintype.card ι - 1 + 1 by omega]
  -- keep the exponent of the smaller power unchanged
  simp [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.sub_comp,
    Polynomial.pow_comp, Polynomial.C_add, Polynomial.C_neg, pow_succ, sub_eq_add_neg]
  ring

lemma sample {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (hv : ∑ i, v i ^ 2 = 1)
    (s : Finset (Fin n)) :
    sampleGram (spike v t) s = 1 +
      vecMulVec (fun i : ↥s => (t^2 - 1) * v i) (fun i : ↥s => v i) := by
  have he : sampleGram (spike v t) s =
      ((spike v t)ᵀ * spike v t).submatrix ((↑) : ↥s → Fin n) ((↑) : ↥s → Fin n) := rfl
  rw [he, gram v t hv]
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, vecMulVec_apply]
  by_cases hij : i = j
  · subst j
    simp
  · have hij' : (i : Fin n) ≠ (j : Fin n) := fun h => hij (Subtype.ext h)
    simp only [hij, hij', if_false]

lemma condFormula {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (hv : ∑ i, v i ^ 2 = 1)
    (ht : 1 < t) (s : Finset (Fin n)) (hs : 2 ≤ s.card) :
    caseCondSq (spike v t) s = 1 + (t^2 - 1) * ∑ j ∈ s, v j^2 := by
  let c := 1 + (t^2 - 1) * ∑ j ∈ s, v j^2
  have hsum : (∑ i : ↥s, v i ^ 2) = ∑ j ∈ s, v j ^ 2 :=
    (Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => v i ^ 2)).symm
  have hcard : 2 ≤ Fintype.card ↥s := by simpa using hs
  have hpos : 0 < Fintype.card ↥s - 1 := by omega
  have hc : 1 ≤ c := by
    dsimp [c]
    have ha : 0 ≤ t^2 - 1 := by nlinarith
    have hb : 0 ≤ ∑ j ∈ s, v j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [mul_nonneg ha hb]
  have hE : eigenSet (sampleGram (spike v t) s) = {1, c} := by
    ext x
    change (sampleGram (spike v t) s).charpoly.IsRoot x ↔ x ∈ ({1, c} : Set ℝ)
    rw [sample v t hv s, cp (fun i : ↥s => v i) (t^2 - 1) (by omega), hsum]
    simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
      mul_eq_zero, pow_eq_zero_iff hpos.ne', sub_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff, c]
  unfold caseCondSq
  dsimp only
  rw [hE, csSup_pair, csInf_pair, sup_eq_right.mpr hc, inf_eq_left.mpr hc, div_one]

lemma fullCP {n : ℕ} (v : Fin n → ℝ) (t : ℝ) (hv : ∑ i, v i ^ 2 = 1)
    (hn : 1 ≤ n) :
    ((spike v t)ᵀ * spike v t).charpoly =
      (X - 1) ^ (n-1) * (X - C (t^2)) := by
  rw [gram v t hv, cp v (t^2-1) (by simpa using hn), hv]
  simp

end OMA.P_mo_391316

open OMA.P_mo_391316

theorem OMA.solution : type_of% @OMA.S_mo_391316.main := by
  classical
  refine ⟨fun n v t hv ht s hs => condFormula v t hv ht s hs, ?_⟩
  intro n k t hk hkn ht
  have hn : 0 < n := by omega
  letI : NeZero n := ⟨hn.ne'⟩
  let v : Fin n → ℝ := fun i => if i = 0 then 1 else 0
  let w : Fin n → ℝ := fun _ => 1 / Real.sqrt n
  have hv : ∑ i, v i ^ 2 = 1 := by
    simp [v, apply_ite]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hwval : (1 / Real.sqrt n)^2 = 1 / (n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hnR.le]
  have hw : ∑ i, w i ^ 2 = 1 := by
    simp [w, hwval, Nat.ne_of_gt hn, hnR.ne']
  let c := 1 + (t^2 - 1) * (k / (n : ℝ))
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hknR : (k : ℝ) < n := by exact_mod_cast hkn
  have hr : 0 < (k : ℝ) / n := div_pos hkR hnR
  have hr' : (k : ℝ) / n < 1 := (div_lt_iff₀ hnR).2 (by linarith)
  have ha : 0 < t^2 - 1 := by nlinarith
  have hc : c ∈ Set.Ioo 1 (t^2) := by
    constructor
    · dsimp [c]
      linarith [mul_pos ha hr]
    · dsimp [c]
      nlinarith [mul_pos ha (sub_pos.mpr hr')]
  have hpv := fullCP v t hv (by omega)
  have hpw := fullCP w t hw (by omega)
  refine ⟨spike v t, spike w t, hpv.trans hpw.symm, hpv, c, hc, ?_, ?_⟩
  · unfold chance
    rw [Finset.filter_false_of_mem]
    · simp
    intro s hs hmem
    have hcard := (Finset.mem_powersetCard.mp hs).2
    rw [Set.mem_singleton_iff, condFormula v t hv ht s (by omega)] at hmem
    have hsum : (∑ j ∈ s, v j ^ 2) = if (0 : Fin n) ∈ s then 1 else 0 := by
      simp [v, apply_ite]
    rw [hsum] at hmem
    split at hmem
    · simp only [mul_one] at hmem
      linarith [hc.2]
    · simp only [mul_zero, add_zero] at hmem
      linarith [hc.1]
  · unfold chance
    rw [Finset.filter_true_of_mem]
    · rw [Finset.card_powersetCard]
      simp [Nat.choose_pos hkn.le |>.ne']
    intro s hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    rw [Set.mem_singleton_iff, condFormula w t hw ht s (by omega)]
    simp [w, hwval, hcard, c, div_eq_mul_inv]
