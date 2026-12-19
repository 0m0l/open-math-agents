import OMAStatements.S_mo_280106
import Mathlib
-- Credit: @pankajarm

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

lemma gint (s : ℝ) (hs : -1 < s) :
    Integrable (indicator (Ioi 0) (fun t : ℝ => t ^ s * exp (-(1/2) * t ^ 2))) ∧
    ∫ t, indicator (Ioi 0) (fun t : ℝ => t ^ s * exp (-(1/2) * t ^ 2)) t =
      (1/2:ℝ) ^ (-(s+1)/2) * (1/2) * Gamma ((s+1)/2) := by
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).2
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num) hs), ?_⟩
  rw [integral_indicator measurableSet_Ioi]
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (b := 1/2) (by norm_num) hs (by norm_num)
  simp only [rpow_two] at this
  rw [this]

lemma kern_true (b t : ℝ) (k : ℕ) :
    t ^ k * kernel true b t =
      indicator (Ioi 0) (fun t : ℝ => t ^ (b + k - 1) * exp (-(1/2) * t ^ 2)) t := by
  unfold kernel
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), if_neg (by
      rintro (h | ⟨-, h⟩) <;> linarith), abs_of_pos ht, ← mul_assoc]
    congr 1
    rw [show b + k - 1 = (b - 1) + k by ring, rpow_add_natCast ht.ne', mul_comm]
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), if_pos (by
      rcases eq_or_lt_of_le (not_lt.1 ht) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨rfl, h⟩), mul_zero]

lemma int_true (b : ℝ) (k : ℕ) (h : 0 < b + k) :
    Integrable (fun t => t ^ k * kernel true b t) ∧
    ∫ t, t ^ k * kernel true b t = factor true b k := by
  simp_rw [kern_true]
  obtain ⟨h1, h2⟩ := gint (b + k - 1) (by linarith)
  refine ⟨h1, ?_⟩
  rw [h2]; unfold factor
  simp only [if_true, one_mul]
  congr 3 <;> ring

lemma kern_false (t : ℝ) (k : ℕ) :
    t ^ k * kernel false 1 t =
      indicator (Ioi 0) (fun t : ℝ => t ^ (k:ℝ) * exp (-(1/2) * t ^ 2)) t +
      (-1) ^ k * indicator (Ioi 0) (fun t : ℝ => t ^ (k:ℝ) * exp (-(1/2) * t ^ 2)) (-t) := by
  unfold kernel
  rcases lt_trichotomy t 0 with ht | ht | ht
  · rw [indicator_of_notMem (show t ∉ Ioi 0 from fun h => by simp at h; linarith),
      indicator_of_mem (show -t ∈ Ioi 0 from by simp; linarith), if_neg (by
      rintro (h | ⟨h, -⟩) <;> simp_all)]
    simp only [sub_self, rpow_zero, one_mul, rpow_natCast, zero_add, neg_sq, ← mul_assoc,
      ← mul_pow]
    norm_num
  · subst ht; simp
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht),
      indicator_of_notMem (show -t ∉ Ioi 0 from by simp; linarith), if_neg (by
      rintro (h | ⟨h, -⟩) <;> simp_all)]
    simp

lemma int_false (k : ℕ) :
    Integrable (fun t => t ^ k * kernel false 1 t) ∧
    ∫ t, t ^ k * kernel false 1 t = factor false 1 k := by
  simp_rw [kern_false]
  obtain ⟨h1, h2⟩ := gint (k:ℝ) (by have := k.cast_nonneg (α := ℝ); linarith)
  have h3 : Integrable (fun t : ℝ => (-1:ℝ) ^ k *
      indicator (Ioi 0) (fun t : ℝ => t ^ (k:ℝ) * exp (-(1/2) * t ^ 2)) (-t)) :=
    (h1.comp_neg).const_mul _
  refine ⟨h1.add h3, ?_⟩
  rw [integral_add h1 h3, integral_const_mul,
    integral_neg_eq_self (fun t => indicator (Ioi 0) (fun t : ℝ => t ^ (k:ℝ) * exp (-(1/2) * t ^ 2)) t), h2]
  unfold factor
  simp only [Bool.false_eq_true, if_false]
  rw [show (-((k:ℝ) + 1) / 2) = -(1 + k) / 2 by ring, show ((k:ℝ) + 1) / 2 = (1 + k) / 2 by ring]
  ring

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

def Dx {d : ℕ} (x : Idx d → ℝ) : ℝ := ∏ j : Fin d, x (.inr (j,j))

lemma eval_D {d : ℕ} (x : Idx d → ℝ) : eval x (D d) = Dx x := by
  simp [D, Dx, map_prod]

lemma lower_eval {d : ℕ} (x : Idx d → ℝ) :
    (lower (d := d) (X : Idx d → Poly d)).map (eval x) = lower x := by
  ext i j; simp only [lower, map_apply]; split_ifs <;> simp

lemma sym_eval {d : ℕ} (S : Mat d) (x : Idx d → ℝ) :
    (symbolic S).map (eval x) = S * lower x := by
  unfold symbolic
  rw [Matrix.map_mul (f := eval x), lower_eval, Matrix.map_map]
  congr 1; ext i j; simp

lemma sym_eval_entry {d : ℕ} (S : Mat d) (x : Idx d → ℝ) (i j : Fin d) :
    eval x (symbolic S i j) = (S * lower x) i j := by
  rw [← sym_eval]; rfl

lemma det_lower {d : ℕ} (x : Idx d → ℝ) : (lower x).det = Dx x := by
  rw [det_of_isLowerTriangular]
  · simp [lower, Dx]
  · intro i j h
    simp only [lower]
    rw [if_neg]
    exact not_le.2 h

lemma adj_eval {d : ℕ} (S : Mat d) (x : Idx d → ℝ) (i j : Fin d) :
    eval x ((symbolic S).adjugate i j) = (S * lower x).adjugate i j := by
  have := RingHom.map_adjugate (eval x) (symbolic S)
  have h2 := congrFun (congrFun this i) j
  simp only [RingHom.mapMatrix_apply, map_apply] at h2
  rw [h2]
  congr 1
  rw [← sym_eval]

lemma value_eq {d : ℕ} (m : Fin d → ℝ) (lam : ℝ) (S : Mat d) (hS : S.det ≠ 0)
    (x : Idx d → ℝ) (hx : Dx x ≠ 0) (e : Expr d) :
    e.value (mean m lam S x) (precision S x) =
      eval x (e.numerator m lam S) / (Dx x) ^ e.degree := by
  induction e with
  | const r => simp [Expr.value, Expr.numerator, Expr.degree]
  | mu i =>
    simp only [Expr.value, Expr.numerator, Expr.degree, mean, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, map_add, map_mul, eval_C, eval_D, pow_one]
    rw [inv_def, det_mul, det_lower, Ring.inverse_eq_inv']
    simp only [mulVec, dotProduct, transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [map_sum]
    simp only [map_mul, eval_X, adj_eval]
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    field_simp
  | prec i j =>
    simp only [Expr.value, Expr.numerator, Expr.degree, pow_zero, div_one, precision]
    have : (symbolic S * (symbolic S)ᵀ).map (eval x) = (S * lower x) * (S * lower x)ᵀ := by
      rw [Matrix.map_mul (f := eval x), transpose_map, sym_eval]
    rw [← this]; rfl
  | add p q hp hq =>
    simp only [Expr.value, Expr.numerator, Expr.degree, map_add, map_mul, map_pow, eval_D, hp, hq]
    have h1 := le_max_left p.degree q.degree
    have h2 := le_max_right p.degree q.degree
    have e1 : Dx x ^ max p.degree q.degree = Dx x ^ (max p.degree q.degree - p.degree) * Dx x ^ p.degree := by
      rw [← pow_add, Nat.sub_add_cancel h1]
    have e2 : Dx x ^ max p.degree q.degree = Dx x ^ (max p.degree q.degree - q.degree) * Dx x ^ q.degree := by
      rw [← pow_add, Nat.sub_add_cancel h2]
    rw [add_div]
    congr 1
    · rw [e1, mul_comm (eval x _), mul_div_mul_left _ _ (pow_ne_zero _ hx)]
    · rw [e2, mul_comm (eval x _), mul_div_mul_left _ _ (pow_ne_zero _ hx)]
  | mul p q hp hq =>
    simp only [Expr.value, Expr.numerator, Expr.degree, map_mul, hp, hq, pow_add]
    field_simp

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

lemma kernel_zero (δ : Bool) (b : ℝ) : kernel δ b 0 = 0 := by simp [kernel]

lemma kern_shift {d : ℕ} (ν : ℝ) (q : ℕ) (i : Idx d) (t : ℝ) :
    kernel (diagOnly i) (shape ν 0 i) t =
      (if diagOnly i then t ^ q else 1) * kernel (diagOnly i) (shape ν q i) t := by
  rcases i with a | ⟨a, b⟩
  · simp [diagOnly, shape]
  · by_cases hab : a = b
    · subst hab
      simp only [diagOnly, shape, decide_true, if_true, CharP.cast_eq_zero, sub_zero]
      unfold kernel
      by_cases ht : t = 0 ∨ (true = true ∧ t < 0)
      · rw [if_pos ht, if_pos ht, mul_zero]
      · rw [if_neg ht, if_neg ht]
        have htp : 0 < t := by
          rcases lt_trichotomy t 0 with h | h | h
          · exact absurd (Or.inr ⟨rfl, h⟩) ht
          · exact absurd (Or.inl h) ht
          · exact h
        rw [abs_of_pos htp, ← mul_assoc, show t ^ q = t ^ (q:ℝ) from (rpow_natCast t q).symm, ← rpow_add htp]
        congr 2; ring
    · simp [diagOnly, shape, hab]

lemma prod_diag {d : ℕ} (x : Idx d → ℝ) (q : ℕ) :
    ∏ i : Idx d, (if diagOnly i then x i ^ q else 1) = (Dx x) ^ q := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [diagOnly, Bool.false_eq_true, if_false, Finset.prod_const_one, one_mul,
    decide_eq_true_eq]
  simp only [Finset.prod_ite_eq, Finset.mem_univ, if_true, Dx, Finset.prod_pow]

noncomputable def FF {d : ℕ} (ν : ℝ) (q : ℕ) (P : Poly d) (x : Idx d → ℝ) : ℝ :=
  eval x P * (∏ i, kernel (diagOnly i) (shape ν q i) (x i)) / Z d ν

lemma f_eq {d : ℕ} (ν lam : ℝ) (S : Mat d) (hS : S.det ≠ 0) (m : Fin d → ℝ) (e : Expr d)
    (x : Idx d → ℝ) :
    e.value (mean m lam S x) (precision S x) * density ν x =
      FF ν e.degree (e.numerator m lam S) x := by
  unfold density FF
  by_cases hx : Dx x = 0
  · obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
    rw [Finset.prod_eq_zero (i := .inr (j,j)) (Finset.mem_univ _) (by rw [hj, kernel_zero]),
      Finset.prod_eq_zero (i := .inr (j,j)) (Finset.mem_univ _) (by rw [hj, kernel_zero])]
    simp only [mul_zero, zero_div]
  · rw [value_eq m lam S hS x hx]
    simp_rw [kern_shift ν e.degree]
    rw [Finset.prod_mul_distrib, prod_diag]
    field_simp

lemma FF_expand {d : ℕ} (ν : ℝ) (q : ℕ) (P : Poly d) (x : Idx d → ℝ) :
    FF ν q P x = (∑ e ∈ P.support, coeff e P *
      ∏ i, (x i ^ e i * kernel (diagOnly i) (shape ν q i) (x i))) / Z d ν := by
  unfold FF
  rw [eval_eq', Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

lemma one_d {d : ℕ} (ν : ℝ) (q : ℕ) (i : Idx d) (k : ℕ) (h : 0 < shape ν q i + k) :
    Integrable (fun t => t ^ k * kernel (diagOnly i) (shape ν q i) t) ∧
    ∫ t, t ^ k * kernel (diagOnly i) (shape ν q i) t = factor (diagOnly i) (shape ν q i) k := by
  rcases i with a | ⟨a, b⟩
  · simpa [diagOnly, shape] using int_false k
  · by_cases hab : a = b
    · subst hab
      simp only [diagOnly, shape, decide_true, if_true] at h ⊢
      exact int_true _ k h
    · simpa [diagOnly, shape, hab] using int_false k

lemma suff {d : ℕ} (ν : ℝ) (q : ℕ) (P : Poly d) (h : admissible ν q P) :
    Integrable (FF ν q P) ∧ ∫ x, FF ν q P x = formula ν q P := by
  have hm : ∀ e ∈ P.support,
      Integrable (fun x : Idx d → ℝ => ∏ i, (x i ^ e i * kernel (diagOnly i) (shape ν q i) (x i))) ∧
      ∫ x : Idx d → ℝ, ∏ i, (x i ^ e i * kernel (diagOnly i) (shape ν q i) (x i)) =
        ∏ i, factor (diagOnly i) (shape ν q i) (e i) := by
    intro e he
    refine ⟨Integrable.fintype_prod (f := fun i t => t ^ e i * kernel (diagOnly i) (shape ν q i) t)
      (fun i => (one_d ν q i (e i) (h e he i)).1), ?_⟩
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun i t => t ^ e i * kernel (diagOnly i) (shape ν q i) t)]
    exact Finset.prod_congr rfl fun i _ => (one_d ν q i (e i) (h e he i)).2
  have hF : FF ν q P = fun x => (∑ e ∈ P.support, coeff e P *
      ∏ i, (x i ^ e i * kernel (diagOnly i) (shape ν q i) (x i))) / Z d ν :=
    funext (FF_expand ν q P)
  rw [hF]
  refine ⟨(integrable_finsetSum _ fun e he => (hm e he).1.const_mul _).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun e he => (hm e he).1.const_mul _]
  unfold formula
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [integral_const_mul, (hm e he).2]

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

noncomputable def phi {d : ℕ} (il : Idx d) : Poly d →ₐ[ℝ] Poly d :=
  aeval (Function.update X il 0)

lemma eval_phi {d : ℕ} (il : Idx d) (y : Idx d → ℝ) (p : Poly d) :
    eval y (phi il p) = eval (Function.update y il 0) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [phi]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, phi, aeval_X] at *
    congr 1
    by_cases h : i = il
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma phi_ne {d : ℕ} (il : Idx d) (p : Poly d) (y : Idx d → ℝ) (hy : y il = 0)
    (h : eval y p ≠ 0) : phi il p ≠ 0 := by
  intro h0
  have := eval_phi il y p
  have hu : Function.update y il 0 = y := by
    funext k
    by_cases hk : k = il
    · subst hk; simp [hy]
    · simp [Function.update_of_ne hk]
  rw [h0, map_zero, hu] at this
  exact h this.symm

lemma exists_exp {d : ℕ} (il : Idx d) (p : Poly d) (h : phi il p ≠ 0) :
    ∃ e ∈ p.support, e il = 0 := by
  by_contra hc
  push Not at hc
  apply h
  apply MvPolynomial.funext
  intro y
  rw [eval_phi, map_zero, eval_eq']
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.prod_eq_zero (i := il) (Finset.mem_univ _), mul_zero]
  simp [zero_pow (hc e he)]

lemma evalPrecision {d : ℕ} (S : Mat d) (y : Idx d → ℝ) (i j : Fin d) :
    eval y ((symbolic S * (symbolic S)ᵀ) i j) = precision S y i j := by
  have : (symbolic S * (symbolic S)ᵀ).map (eval y) = (S * lower y) * (S * lower y)ᵀ := by
    rw [Matrix.map_mul (f := eval y), transpose_map, sym_eval]
  rw [precision, ← this]; rfl

lemma eval_mu {d : ℕ} (m : Fin d → ℝ) (lam : ℝ) (S : Mat d) (y : Idx d → ℝ) (i : Fin d) :
    eval y ((Expr.mu i).numerator m lam S) = m i * Dx y +
      (Real.sqrt lam)⁻¹ * S.det⁻¹ * ∑ j, (S * lower y).adjugate j i * y (.inl j) := by
  simp only [Expr.numerator, map_add, map_mul, eval_C, eval_D, mulVec, dotProduct,
    transpose_apply, map_sum, eval_X, adj_eval]

/-- the point used for precision factors -/
noncomputable def yP {n : ℕ} (S : Mat (n+1)) : Idx (n+1) → ℝ
  | .inl _ => 0
  | .inr (a, b) => if b = 0 then (S⁻¹ *ᵥ fun _ => 1) a else 0

lemma prec_ne {n : ℕ} (S : Mat (n+2)) (hS : S.det ≠ 0) (i j : Fin (n+2)) :
    phi (.inr (Fin.last (n+1), Fin.last (n+1))) ((symbolic S * (symbolic S)ᵀ) i j) ≠ 0 := by
  apply phi_ne _ _ (yP S)
  · simp [yP, Fin.last_pos.ne']
  · rw [evalPrecision]
    have hA : S * lower (yP S) = Matrix.of fun a b => if b = 0 then (1:ℝ) else 0 := by
      have hL : lower (yP S) = Matrix.of fun c b => if b = 0 then (S⁻¹ *ᵥ fun _ => (1:ℝ)) c else 0 := by
        ext c b
        simp only [lower, yP, of_apply]
        by_cases hb : b = 0
        · subst hb; simp
        · simp [hb]
      rw [hL]
      ext a b
      rw [Matrix.mul_apply]
      simp only [of_apply]
      by_cases hb : b = 0
      · subst hb
        have := congrFun (show S *ᵥ (S⁻¹ *ᵥ fun _ => (1:ℝ)) = fun _ => 1 by
          rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hS), one_mulVec]) a
        simp only [if_true]
        exact this
      · simp [hb]
    rw [precision, hA, Matrix.mul_apply]
    simp [of_apply]

/-- the point used for mean factors -/
noncomputable def yM {n : ℕ} (a : Fin (n+1) → ℝ) : Idx (n+1) → ℝ
  | .inl j => if j = Fin.last n then 1 else 0
  | .inr (j, b) => if j = Fin.last n then (if b = Fin.last n then 0 else a b)
      else (if j = b then 1 else 0)

lemma yM_lower {n : ℕ} (a : Fin (n+1) → ℝ) (j b : Fin (n+1)) :
    lower (yM a) j b = if j = Fin.last n then (if b = Fin.last n then 0 else a b)
      else (if j = b then 1 else 0) := by
  simp only [lower, yM]
  by_cases hj : j = Fin.last n
  · subst hj; simp [Fin.le_last]
  · by_cases hbj : b ≤ j
    · simp [hbj]
    · rw [if_neg hbj, if_neg hj, if_neg]
      rintro rfl; exact hbj le_rfl

lemma yM_adj {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin (n+1)) :
    (lower (yM a)).adjugate (Fin.last n) b = if b = Fin.last n then 1 else - a b := by
  have hdet : (lower (yM a)).det = 0 := by
    rw [det_lower]
    apply Finset.prod_eq_zero (i := Fin.last n) (Finset.mem_univ _)
    simp [yM]
  have hll : (lower (yM a)).adjugate (Fin.last n) (Fin.last n) = 1 := by
    rw [adjugate_apply]
    have : (lower (yM a)).updateRow (Fin.last n) (Pi.single (Fin.last n) 1) = 1 := by
      ext j c
      by_cases hj : j = Fin.last n
      · subst hj; simp [updateRow_self, Pi.single_apply, one_apply, eq_comm]
      · rw [updateRow_ne hj, yM_lower, if_neg hj, one_apply]
    rw [this, det_one]
  by_cases hb : b = Fin.last n
  · subst hb; rw [hll, if_pos rfl]
  rw [if_neg hb]
  have h := congrFun (congrFun (adjugate_mul (lower (yM a))) (Fin.last n)) b
  rw [hdet, zero_smul, Matrix.mul_apply] at h
  simp only [Matrix.zero_apply] at h
  rw [Finset.sum_eq_add_of_mem (Fin.last n) b (Finset.mem_univ _) (Finset.mem_univ _) (Ne.symm hb)
    (fun c _ hc => by rw [yM_lower, if_neg hc.1, if_neg hc.2, mul_zero])] at h
  rw [yM_lower, yM_lower, if_pos rfl, if_neg hb, hll, if_neg hb, if_pos rfl] at h
  linarith

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

lemma mu_ne {n : ℕ} (m : Fin (n+1) → ℝ) (lam : ℝ) (hlam : 0 < lam) (S : Mat (n+1))
    (hS : S.det ≠ 0) (i : Fin (n+1)) :
    phi (.inr (Fin.last n, Fin.last n)) ((Expr.mu i).numerator m lam S) ≠ 0 := by
  have hcol : ∃ k, S.adjugate k i ≠ 0 := by
    by_contra hc
    push Not at hc
    have h := congrFun (congrFun (mul_adjugate S) i) i
    rw [Matrix.mul_apply] at h
    simp [hc] at h
    exact hS h.symm
  obtain ⟨a, ha⟩ : ∃ a : Fin (n+1) → ℝ,
      ∑ k, (if k = Fin.last n then 1 else -a k) * S.adjugate k i ≠ 0 := by
    by_cases hl : S.adjugate (Fin.last n) i = 0
    · obtain ⟨k0, hk0⟩ := hcol
      have hk0l : k0 ≠ Fin.last n := by rintro rfl; exact hk0 hl
      refine ⟨fun k => if k = k0 then -1 else 0, ?_⟩
      rw [Finset.sum_eq_add_of_mem (Fin.last n) k0 (Finset.mem_univ _) (Finset.mem_univ _)
        (Ne.symm hk0l) (fun c _ hc => by simp [hc.1, hc.2])]
      simp [hk0l, hl, hk0]
    · refine ⟨0, ?_⟩
      rw [Finset.sum_eq_single (Fin.last n) (fun c _ hc => by simp [hc]) (by simp)]
      simpa using hl
  apply phi_ne _ _ (yM a)
  · simp [yM]
  · rw [eval_mu]
    have hD : Dx (yM a) = 0 :=
      Finset.prod_eq_zero (i := Fin.last n) (Finset.mem_univ _) (by simp [yM])
    have hsum : ∑ j, (S * lower (yM a)).adjugate j i * yM a (.inl j) =
        ∑ k, (if k = Fin.last n then 1 else -a k) * S.adjugate k i := by
      rw [Finset.sum_eq_single (Fin.last n) (fun c _ hc => by simp [yM, hc]) (by simp)]
      simp only [yM, if_true, mul_one]
      rw [adjugate_mul_distrib, Matrix.mul_apply]
      simp_rw [yM_adj]
    rw [hD, hsum, mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 hlam).ne') (inv_ne_zero hS)) ha

lemma raw_ne {n : ℕ} (m : Fin (n+2) → ℝ) (lam : ℝ) (hlam : 0 < lam) (S : Mat (n+2))
    (hS : S.det ≠ 0) (e : Expr (n+2)) (he : e.raw) :
    phi (.inr (Fin.last (n+1), Fin.last (n+1))) (e.numerator m lam S) ≠ 0 := by
  induction e with
  | const c =>
    simp only [Expr.raw] at he
    simp [Expr.numerator, phi, he]
  | mu i => exact mu_ne m lam hlam S hS i
  | prec i j => exact prec_ne S hS i j
  | add p q _ _ => exact absurd he (by simp [Expr.raw])
  | mul p q hp hq =>
    simp only [Expr.numerator, map_mul]
    exact mul_ne_zero (hp he.1) (hq he.2)

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real

lemma marg {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (g : ι → ℝ → ℝ)
    (hpos : ∀ i, i ≠ i0 → ∫ t, |g i t| ≠ 0) (hm : AEStronglyMeasurable (g i0))
    (h : Integrable (fun x : ι → ℝ => ∏ i, g i (x i))) : Integrable (g i0) := by
  obtain ⟨p, hp⟩ : ∃ p : ι → Prop, p = fun i => i = i0 := ⟨_, rfl⟩
  letI : DecidablePred p := Classical.decPred p
  have hpi : ∀ i, p i ↔ i = i0 := fun i => by rw [hp]
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) p
  have he : MeasurePreserving e volume
      ((Measure.pi fun _ : Subtype p => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {i // ¬ p i} => (volume : Measure ℝ))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => volume) p
  let G' : ((Subtype p → ℝ) × ({i // ¬ p i} → ℝ)) → ℝ :=
    fun uv => (∏ i : Subtype p, g i (uv.1 i)) * ∏ j : {i // ¬ p i}, g j (uv.2 j)
  have hG : (fun x : ι → ℝ => ∏ i, g i (x i)) = G' ∘ e := by
    funext x
    simp only [G', Function.comp_apply]
    exact (Fintype.prod_subtype_mul_prod_subtype p fun i => g i (x i)).symm
  rw [hG, he.integrable_comp_emb e.measurableEmbedding] at h
  have h2 := h.integral_norm_prod_left
  have hC : ∀ u : Subtype p → ℝ, ∫ v, ‖G' (u, v)‖ ∂(Measure.pi fun _ : {i // ¬ p i} => (volume : Measure ℝ)) =
      ‖∏ i : Subtype p, g i (u i)‖ * ∏ j : {i // ¬ p i}, ∫ t, |g j t| := by
    intro u
    simp only [G', norm_mul]
    rw [integral_const_mul]
    congr 1
    simp only [norm_prod, Real.norm_eq_abs]
    exact integral_fintype_prod_eq_prod (fun (j : {i // ¬ p i}) t => |g j t|)
  simp_rw [hC] at h2
  have hCne : ∏ j : {i // ¬ p i}, ∫ t, |g j t| ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => hpos j (fun hj => j.2 ((hpi _).2 hj))
  have h3 := h2.div_const (∏ j : {i // ¬ p i}, ∫ t, |g j t|)
  simp_rw [mul_div_cancel_right₀ _ hCne] at h3
  letI : Unique (Subtype p) := ⟨⟨⟨i0, (hpi _).2 rfl⟩⟩, fun ⟨i, hi⟩ => Subtype.ext ((hpi _).1 hi)⟩
  have hu := measurePreserving_piUnique (fun _ : Subtype p => (volume : Measure ℝ))
  have h4 : (fun u : Subtype p → ℝ => ‖∏ i : Subtype p, g i (u i)‖) =
      (fun t => ‖g i0 t‖) ∘ (MeasurableEquiv.piUnique (fun _ : Subtype p => ℝ)) := by
    funext u
    simp only [Fintype.prod_unique, Function.comp_apply]
    have hd : ((default : Subtype p) : ι) = i0 := by
      exact (hpi _).1 (default : Subtype p).2
    rw [hd]; rfl
  rw [h4, hu.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)] at h3
  exact (integrable_norm_iff hm).1 h3

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

noncomputable def Qf {ι : Type} [Fintype ι] [DecidableEq ι] (P : MvPolynomial ι ℝ) (i0 : ι) (k0 : ℕ)
    (x : ι → ℝ) : ℝ :=
  ∑ e ∈ P.support, coeff e P * (x i0 ^ (e i0 - k0) * ∏ i ∈ Finset.univ.erase i0, x i ^ e i)

lemma eval_Qf {ι : Type} [Fintype ι] [DecidableEq ι] (P : MvPolynomial ι ℝ) (i0 : ι) (k0 : ℕ)
    (hk0 : ∀ e ∈ P.support, k0 ≤ e i0) (x : ι → ℝ) :
    eval x P = x i0 ^ k0 * Qf P i0 k0 x := by
  rw [eval_eq', Qf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  conv_lhs => rw [show e i0 = k0 + (e i0 - k0) from (Nat.add_sub_cancel' (hk0 e he)).symm, pow_add]
  ring

lemma Qf_cont {ι : Type} [Fintype ι] [DecidableEq ι] (P : MvPolynomial ι ℝ) (i0 : ι) (k0 : ℕ) :
    Continuous (Qf P i0 k0) := by
  unfold Qf
  fun_prop

lemma Qf_exists {ι : Type} [Fintype ι] [DecidableEq ι] (P : MvPolynomial ι ℝ) (i0 : ι) (k0 : ℕ)
    (hk0 : ∀ e ∈ P.support, k0 ≤ e i0) (es : ι →₀ ℕ) (hes : es ∈ P.support) (hesk : es i0 = k0) :
    ∃ xs : ι → ℝ, xs i0 = 0 ∧ (∀ i, i ≠ i0 → 0 < xs i) ∧ Qf P i0 k0 xs ≠ 0 := by
  classical
  let P0 : MvPolynomial ι ℝ :=
    ∑ e ∈ P.support.filter (fun e => e i0 = k0), monomial e (coeff e P)
  have hP0 : P0 ≠ 0 := by
    intro h
    have := congrArg (coeff es) h
    rw [coeff_zero] at this
    simp only [P0, coeff_sum, coeff_monomial] at this
    rw [Finset.sum_eq_single_of_mem es (Finset.mem_filter.2 ⟨hes, hesk⟩)
      (fun b _ hb => if_neg hb), if_pos rfl] at this
    exact (mem_support_iff.1 hes) this
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ Set.pi Set.univ (fun _ : ι => Ioi (0:ℝ)), eval x P0 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hP0
    exact funext_set (fun _ => Ioi (0:ℝ)) (fun _ => Ioi_infinite 0)
      (fun x hx => by rw [hc x hx, map_zero])
  refine ⟨Function.update x i0 0, by simp, fun i hi => ?_, ?_⟩
  · rw [Function.update_of_ne hi]; exact hx i (Set.mem_univ _)
  · have hxi0 : 0 < x i0 := hx i0 (Set.mem_univ _)
    have key : x i0 ^ k0 * Qf P i0 k0 (Function.update x i0 0) = eval x P0 := by
      simp only [P0, map_sum, eval_monomial, Qf, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      have hprod : ∏ i ∈ Finset.univ.erase i0, Function.update x i0 0 i ^ e i =
          ∏ i ∈ Finset.univ.erase i0, x i ^ e i :=
        Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod, Function.update_self]
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      by_cases hk : e i0 = k0
      · rw [if_pos hk, hk, Nat.sub_self, pow_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), hk]
        ring
      · rw [if_neg hk, zero_pow (by have := hk0 e he; omega)]
        ring
    intro h0
    rw [h0, mul_zero] at key
    exact hx0 key.symm

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

lemma kernel_nonneg (δ : Bool) (b t : ℝ) : 0 ≤ kernel δ b t := by
  unfold kernel; split_ifs
  · exact le_refl _
  · positivity

lemma kern_pos (δ : Bool) (b t : ℝ) (ht : 0 < t) : 0 < kernel δ b t := by
  unfold kernel
  rw [if_neg (by rintro (h | ⟨-, h⟩) <;> linarith)]
  have : 0 < |t| := abs_pos.2 ht.ne'
  positivity

lemma kern_cont (δ : Bool) (b t : ℝ) (ht : 0 < t) : ContinuousAt (kernel δ b) t := by
  have h : kernel δ b =ᶠ[nhds t] fun s => |s| ^ (b-1) * exp (-(1/2) * s ^ 2) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    unfold kernel
    rw [if_neg (by rintro (h | ⟨-, h⟩) <;> simp_all <;> linarith)]
  refine ContinuousAt.congr ?_ h.symm
  refine ContinuousAt.mul ?_ (by fun_prop)
  exact (continuous_abs.continuousAt).rpow_const (Or.inl (abs_pos.2 ht.ne').ne')

lemma nec {d : ℕ} (ν : ℝ) (q : ℕ) (P : Poly d) (hZ : 0 < Z d ν)
    (hint : Integrable (FF ν q P)) : admissible ν q P := by
  intro e he i0
  by_contra hbad
  push Not at hbad
  have hek : (0:ℝ) ≤ e i0 := Nat.cast_nonneg _
  obtain ⟨j, rfl⟩ : ∃ j, i0 = .inr (j,j) := by
    rcases i0 with a | ⟨a, b⟩
    · simp only [shape] at hbad; linarith
    · by_cases hab : a = b
      · exact ⟨a, by rw [hab]⟩
      · simp only [shape, if_neg hab] at hbad; linarith
  set i0 : Idx d := .inr (j,j) with hi0
  have hdiag : diagOnly i0 = true := by simp [i0, diagOnly]
  set b0 := shape ν q i0 with hb0
  let k0 := P.support.inf' ⟨e, he⟩ (fun e => e i0)
  have hk0 : ∀ e' ∈ P.support, k0 ≤ e' i0 := fun e' he' => Finset.inf'_le _ he'
  obtain ⟨es, hes, hesk⟩ := Finset.exists_mem_eq_inf' ⟨e, he⟩ (fun e => e i0)
  have hs : b0 + k0 ≤ 0 := le_trans (by gcongr; exact_mod_cast hk0 e he) hbad
  obtain ⟨xs, hxs0, hxspos, hQ⟩ := Qf_exists P i0 k0 hk0 es hes hesk.symm
  let H : (Idx d → ℝ) → ℝ := fun x => |Qf P i0 k0 x| * exp (-(1/2) * x i0 ^ 2) *
    ∏ i ∈ Finset.univ.erase i0, kernel (diagOnly i) (shape ν q i) (x i)
  have hHc : ContinuousAt H xs := by
    refine ContinuousAt.mul (ContinuousAt.mul ((Qf_cont P i0 k0).continuousAt.abs)
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply i0).pow 2))).continuousAt) ?_
    have := tendsto_finsetProd (Finset.univ.erase i0) (x := nhds xs)
      (f := fun i (x : Idx d → ℝ) => kernel (diagOnly i) (shape ν q i) (x i))
      (a := fun i => kernel (diagOnly i) (shape ν q i) (xs i))
      (fun i hi => (kern_cont _ _ _ (hxspos i (Finset.ne_of_mem_erase hi))).tendsto.comp
        ((continuous_apply i).continuousAt))
    exact this
  have hHpos : 0 < H xs := by
    refine mul_pos (mul_pos (abs_pos.2 hQ) (exp_pos _)) ?_
    exact Finset.prod_pos fun i hi => kern_pos _ _ _ (hxspos i (Finset.ne_of_mem_erase hi))
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hHc (H xs / 2) (half_pos hHpos)
  let g : Idx d → ℝ → ℝ := fun i => if i = i0 then indicator (Ioo 0 r) (fun t => t ^ (b0 + k0 - 1))
    else indicator (Ioo (xs i - r) (xs i + r)) 1
  have hg0 : g i0 = indicator (Ioo 0 r) (fun t => t ^ (b0 + k0 - 1)) := by simp [g]
  have hgm : ∀ i, Measurable (g i) := by
    intro i
    by_cases hi : i = i0
    · rw [hi, hg0]; exact (measurable_id.pow_const _).indicator measurableSet_Ioo
    · simp only [g, if_neg hi]; exact measurable_const.indicator measurableSet_Ioo
  have hgnn : ∀ i t, 0 ≤ g i t := by
    intro i t
    by_cases hi : i = i0
    · rw [hi, hg0]; apply indicator_nonneg; intro t ht; exact rpow_nonneg ht.1.le _
    · simp only [g, if_neg hi]; apply indicator_nonneg; intro t _; exact zero_le_one
  set c := H xs / 2 / Z d ν with hc
  have hcpos : 0 < c := by positivity
  have hGle : ∀ x, c * ∏ i, g i (x i) ≤ ‖FF ν q P x‖ := by
    intro x
    by_cases hx : ∀ i, g i (x i) ≠ 0
    · have hx0 : x i0 ∈ Ioo 0 r := by
        have := hx i0; rw [hg0] at this
        by_contra hn; exact this (indicator_of_notMem hn _)
      have hxi : ∀ i, i ≠ i0 → x i ∈ Ioo (xs i - r) (xs i + r) := by
        intro i hi
        have := hx i; simp only [g, if_neg hi] at this
        by_contra hn; exact this (indicator_of_notMem hn _)
      have hdist : dist x xs < r := by
        rw [dist_pi_lt_iff hr]
        intro i
        by_cases hi : i = i0
        · rw [hi, hxs0, Real.dist_eq, sub_zero, abs_of_pos hx0.1]; exact hx0.2
        · have := hxi i hi
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [this.1, this.2]
      have hHx : H xs / 2 < H x := by
        have := hball hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith [this.1]
      have hprod : ∏ i, g i (x i) = x i0 ^ (b0 + k0 - 1) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), hg0,
          indicator_of_mem hx0]
        rw [Finset.prod_eq_one (fun i hi => by
          simp only [g, if_neg (Finset.ne_of_mem_erase hi)]
          rw [indicator_of_mem (hxi i (Finset.ne_of_mem_erase hi))]; rfl), mul_one]
      have hFF : ‖FF ν q P x‖ = x i0 ^ (b0 + k0 - 1) * H x / Z d ν := by
        unfold FF
        rw [eval_Qf P i0 k0 hk0, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
        have hk : kernel (diagOnly i0) b0 (x i0) = x i0 ^ (b0 - 1) * exp (-(1/2) * x i0 ^ 2) := by
          unfold kernel
          rw [if_neg (by rintro (h | ⟨-, h⟩) <;> linarith [hx0.1]), abs_of_pos hx0.1]
        rw [hk]
        have hpp : 0 ≤ ∏ i ∈ Finset.univ.erase i0, kernel (diagOnly i) (shape ν q i) (x i) :=
          Finset.prod_nonneg fun i _ => kernel_nonneg _ _ _
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hZ, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hpp, abs_mul, abs_of_pos (exp_pos _), abs_pow, abs_of_pos hx0.1,
          abs_of_pos (rpow_pos_of_pos hx0.1 _)]
        have : x i0 ^ (b0 + k0 - 1) = x i0 ^ k0 * x i0 ^ (b0 - 1) := by
          rw [show b0 + k0 - 1 = (b0 - 1) + k0 by ring, rpow_add_natCast hx0.1.ne', mul_comm]
        rw [this]
        simp only [H]
        ring
      rw [hprod, hFF, hc]
      have hxp : 0 < x i0 ^ (b0 + k0 - 1) := rpow_pos_of_pos hx0.1 _
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hZ]
      nlinarith
    · push Not at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
      exact norm_nonneg _
  have hGint : Integrable (fun x : Idx d → ℝ => ∏ i, g i (x i)) := by
    have hm : Measurable (fun x : Idx d → ℝ => c * ∏ i, g i (x i)) :=
      (Finset.measurable_prod _ fun i _ => (hgm i).comp (measurable_pi_apply i)).const_mul _
    have h1 : Integrable (fun x : Idx d → ℝ => c * ∏ i, g i (x i)) :=
      Integrable.mono' hint.norm hm.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcpos.le
          (Finset.prod_nonneg fun i _ => hgnn i _))]
        exact hGle x)
    have h2 := h1.const_mul c⁻¹
    simp_rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul] at h2
    exact h2
  have hpos : ∀ i, i ≠ i0 → ∫ t, |g i t| ≠ 0 := by
    intro i hi
    simp only [g, if_neg hi]
    have : (fun t => |indicator (Ioo (xs i - r) (xs i + r)) (1 : ℝ → ℝ) t|) =
        indicator (Ioo (xs i - r) (xs i + r)) 1 := by
      funext t; exact abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one) t)
    rw [this, integral_indicator_one measurableSet_Ioo, volume_real_Ioo_of_le (by linarith)]
    linarith
  have hfin := marg i0 g hpos (hgm i0).aestronglyMeasurable hGint
  rw [hg0, integrable_indicator_iff measurableSet_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff hr] at hfin
  linarith

end OMA.X280106

namespace OMA.X280106
open MeasureTheory Matrix MvPolynomial Set Real
open OMA.S_mo_280106

lemma shape0_pos {d : ℕ} (ν : ℝ) (hν : (d : ℝ) - 1 < ν) (i : Idx d) : 0 < shape ν 0 i := by
  rcases i with a | ⟨a, b⟩
  · simp [shape]
  · by_cases hab : a = b
    · subst hab
      simp only [shape, if_true, CharP.cast_eq_zero, sub_zero]
      have : (a.val : ℝ) ≤ d - 1 := by
        have := a.isLt
        have h2 : (a.val : ℝ) + 1 ≤ d := by exact_mod_cast this
        linarith
      linarith
    · simp [shape, hab]

lemma factor0_pos (δ : Bool) (b : ℝ) (hb : 0 < b) : 0 < factor δ b 0 := by
  unfold factor
  have hg : 0 < Gamma ((b + (0:ℕ)) / 2) := Gamma_pos_of_pos (by simp; linarith)
  have h1 : 0 < (if δ then 1 else 1 + (-1:ℝ) ^ (0:ℕ)) := by split_ifs <;> norm_num
  have h2 : 0 < (1/2:ℝ) ^ (-(b + (0:ℕ))/2) := rpow_pos_of_pos (by norm_num) _
  positivity

lemma Z_pos {d : ℕ} (ν : ℝ) (hν : (d : ℝ) - 1 < ν) : 0 < Z d ν :=
  Finset.prod_pos fun i _ => factor0_pos _ _ (shape0_pos ν hν i)

lemma density_eq {d : ℕ} (ν : ℝ) : density (d := d) ν = FF ν 0 (C 1) := by
  funext x
  simp [density, FF]

lemma adm_one {d : ℕ} (ν : ℝ) (hν : (d : ℝ) - 1 < ν) : admissible (d := d) ν 0 (C 1) := by
  intro e he i
  rw [C_1, support_one, Finset.mem_singleton] at he
  subst he
  simpa using shape0_pos ν hν i

lemma formula_one {d : ℕ} (ν : ℝ) (hν : (d : ℝ) - 1 < ν) : formula (d := d) ν 0 (C 1) = 1 := by
  unfold formula
  rw [C_1, support_one, Finset.sum_singleton, coeff_zero_one, one_mul]
  exact div_self (Z_pos ν hν).ne'

theorem solution_aux : ∀ (d : ℕ) (ν lam : ℝ) (S : Mat d) (m : Fin d → ℝ),
    (d : ℝ) - 1 < ν → 0 < lam → S.det ≠ 0 →
    (∀ x : Idx d → ℝ, 0 ≤ density ν x) ∧
    (∫ x : Idx d → ℝ, density ν x) = 1 ∧
    ∀ e : Expr d,
      let f := fun x => e.value (mean m lam S x) (precision S x) * density ν x
      let P := e.numerator m lam S
      (Integrable f ↔ admissible ν e.degree P) ∧
      (Integrable f → (∫ x, f x) = formula ν e.degree P) ∧
      (2 ≤ d → e.raw → (Integrable f ↔ (e.degree : ℝ) < ν - d + 1)) := by
  intro d ν lam S m hν hlam hS
  have hZ := Z_pos ν hν
  refine ⟨fun x => div_nonneg (Finset.prod_nonneg fun i _ => kernel_nonneg _ _ _) hZ.le, ?_, ?_⟩
  · rw [density_eq, (suff ν 0 (C 1) (adm_one ν hν)).2, formula_one ν hν]
  intro e
  dsimp only
  have hf : (fun x => e.value (mean m lam S x) (precision S x) * density ν x) =
      FF ν e.degree (e.numerator m lam S) := funext (f_eq ν lam S hS m e)
  rw [hf]
  have hiff : Integrable (FF ν e.degree (e.numerator m lam S)) ↔
      admissible ν e.degree (e.numerator m lam S) :=
    ⟨nec ν e.degree _ hZ, fun h => (suff ν e.degree _ h).1⟩
  refine ⟨hiff, fun h => (suff ν e.degree _ (hiff.1 h)).2, ?_⟩
  intro hd hraw
  rw [hiff]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  push_cast
  constructor
  · intro hadm
    obtain ⟨e', he', he'0⟩ := exists_exp _ _ (raw_ne m lam hlam S hS e hraw)
    have := hadm e' he' (.inr (Fin.last (n+1), Fin.last (n+1)))
    rw [he'0] at this
    simp only [shape, if_true, Fin.val_last, CharP.cast_eq_zero, add_zero] at this
    push_cast at this
    linarith
  · intro hdeg e' _ i
    have hek : (0:ℝ) ≤ e' i := Nat.cast_nonneg _
    rcases i with a | ⟨a, b⟩
    · simp only [shape]; linarith
    · by_cases hab : a = b
      · subst hab
        simp only [shape, if_true]
        have : (a.val : ℝ) ≤ n + 1 := by
          have := a.isLt
          have h2 : (a.val : ℝ) + 1 ≤ n + 2 := by exact_mod_cast this
          linarith
        linarith
      · simp only [shape, if_neg hab]; linarith

end OMA.X280106

theorem OMA.solution : type_of% @OMA.S_mo_280106.main := OMA.X280106.solution_aux
