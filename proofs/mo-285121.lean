import OMAStatements.S_mo_285121
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Polynomial.Roots

open OMA.S_mo_285121
namespace OMA.MoHelper
open Finset Filter

lemma step (x : ℝ) (n : ℕ) : poch x (n+1) = poch x n * (x+n) :=
  prod_range_succ _ _

lemma pp {x : ℝ} (h : 0 < x) (n : ℕ) : 0 < poch x n :=
  prod_pos fun i _ => by positivity

lemma shift {x : ℝ} (h : 0 < x) (n : ℕ) :
    poch x n / poch (x+1) n = x / (x+n) := by
  rw [div_eq_div_iff (pp (by positivity) n).ne' (by positivity)]
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [step, step, Nat.cast_succ, ih, add_right_comm x 1, add_assoc, mul_assoc]

noncomputable def b (a : ℝ) (n : ℕ) :=
  poch a n ^ 2 / (poch (2*a) n * n.factorial)

lemma bp {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < b a n := by
  unfold b
  have := pp ha n
  have := pp (show 0 < 2*a by positivity) n
  positivity

lemma three {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hyper3F2Term a n = a / (a+n) * b a n := by
  rw [← shift ha]
  simp only [hyper3F2Term, b, div_mul_div_comm, ← mul_assoc, pow_succ']

lemma four {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hyper4F3Term a n = a / (a+n) * hyper3F2Term a n := by
  rw [← shift ha]
  simp only [hyper4F3Term, hyper3F2Term, div_mul_div_comm, ← mul_assoc, pow_succ']
  ring

lemma conv {a : ℝ} (ha : 0 < a) : Summable (hyper3F2Term a) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*a^2 + 2*a + 1)
  have bound (n : ℕ) (hn : N ≤ n) :
      hyper3F2Term a n ≤ 8*a*b a n - 8*a*b a (n+1) := by
    have recu : b a (n+1) = b a n * ((a+n)^2 / ((2*a+n)*(n+1:ℝ))) := by
      unfold b
      rw [step, step, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, div_mul_div_comm]
      ring
    have hh := hN.trans_le (Nat.cast_le.mpr hn)
    have h1 : 2*a + n ≤ 2*(n:ℝ) := by nlinarith
    have h2 : (n:ℝ)+1 ≤ 2*n := by nlinarith
    have h3 : (n:ℝ)/2 ≤ (2*a+n)*(n+1:ℝ)-(a+n)^2 := by nlinarith
    have h4 : (2*a+n)*(n+1:ℝ) ≤ 8*(a+n)*((2*a+n)*(n+1:ℝ)-(a+n)^2) := by
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ a+n by positivity)]
    rw [three ha, recu, show 8*a*b a n - 8*a*(b a n * ((a+n)^2/((2*a+n)*(n+1:ℝ)))) =
      (8*a*(1-(a+n)^2/((2*a+n)*(n+1:ℝ)))) * b a n by ring]
    apply mul_le_mul_of_nonneg_right _ (bp ha n).le
    field_simp
    linarith
  rw [← summable_nat_add_iff N]
  refine summable_of_sum_range_le (c := 8*a*b a N) (fun n => ?_) fun n => ?_
  · rw [three ha]
    exact mul_nonneg (by positivity) (bp ha _).le
  · refine (sum_le_sum (s := range n) (fun i _ => bound (i+N) (by omega))).trans ?_
    simp_rw [show ∀ i : ℕ, i+N+1 = i+1+N from fun i => by omega]
    rw [sum_range_sub' (fun i => 8*a*b a (i+N)), zero_add]
    exact sub_le_self _ (mul_nonneg (by positivity) (bp ha _).le)

lemma conv4 {a : ℝ} (ha : 0 < a) : Summable (hyper4F3Term a) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (conv ha)
  · rw [four ha, three ha]
    have := bp ha n
    positivity
  · rw [four ha, three ha]
    have := bp ha n
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by simp))

lemma pg {x : ℝ} (h : 0 < x) (n : ℕ) :
    Real.Gamma (x+n) = poch x n * Real.Gamma x := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, step]
    ring

lemma gamma {a : ℝ} (ha : 0 < a) (n : ℕ) :
    hyper4F3Term a n = (a^2 * Real.Gamma (2*a) / Real.Gamma a ^ 2) *
      (Real.Gamma (a+n)^2 / ((a+n)^2 * Real.Gamma (2*a+n) * n.factorial)) := by
  rw [four ha, three ha, pg ha, pg (show 0 < 2*a by positivity)]
  unfold b
  have := Real.Gamma_pos_of_pos ha
  have := Real.Gamma_pos_of_pos (show 0 < 2*a by positivity)
  have := pp (show 0 < 2*a by positivity) n
  field_simp

lemma gprod (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : 0 ≤ x) :
    Real.Gamma (x+m) = Real.Gamma (x+1) * ∏ j ∈ Ico 1 m, (x+j) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity),
      ih, prod_Ico_succ_top hm]
    ring

lemma fact (k : ℕ) : ∏ i ∈ range k, ((i:ℝ)+1) = k.factorial := by
  rw [Nat.factorial_eq_prod_range_add_one]
  push_cast
  rfl

lemma erased (m k : ℕ) (hk : k < m) :
    (∏ j ∈ (range m).erase k, (-(k:ℝ)+j)) =
      (-1:ℝ)^k * k.factorial * (m-1-k).factorial := by
  have he : (range m).erase k = range k ∪ Ico (k+1) m := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  rw [he, prod_union (by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega), prod_Ico_eq_prod_range, show m-(k+1) = m-1-k by omega]
  congr 1
  · rw [← prod_range_reflect, ← fact, show (-1:ℝ)^k = ∏ _i ∈ range k, (-1:ℝ) by simp,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  · rw [← fact]
    refine prod_congr rfl fun i _ => ?_
    push_cast
    ring

noncomputable def res (m k : ℕ) : ℝ :=
  (-1:ℝ)^(m-k-1) * (m+k-1).choose k * (m-1).choose k

lemma atNode (m k : ℕ) (hk : k < m) :
    (∏ j ∈ Ico 1 m, (-(k:ℝ) + -(j:ℝ))) =
      res m k * ∏ j ∈ (range m).erase k, (-(k:ℝ)+j) := by
  have hm : 1 ≤ m := by omega
  have c1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m+k-1 by omega)
  rw [show m+k-1-k = m-1 by omega] at c1
  have c2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m-1 by omega)
  have hc : ((m+k-1).choose k : ℝ) * k.factorial * (m-1).factorial =
      (m+k-1).factorial := by exact_mod_cast c1
  have hd : ((m-1).choose k : ℝ) * k.factorial * (m-1-k).factorial =
      (m-1).factorial := by exact_mod_cast c2
  have gp := gprod m hm k (by positivity)
  have e : (k:ℝ)+m = ((m+k-1:ℕ):ℝ)+1 := by exact_mod_cast (show k+m = m+k-1+1 by omega)
  rw [e, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial] at gp
  simp_rw [← neg_add, prod_neg, Nat.card_Ico]
  rw [erased m k hk, res]
  apply mul_left_cancel₀ (show (k.factorial:ℝ) ≠ 0 by positivity)
  calc
    _ = (-1:ℝ)^(m-1) * (m+k-1).factorial := by rw [gp]; ring
    _ = (-1:ℝ)^(m-k-1) * (-1:ℝ)^k *
        (((m+k-1).choose k:ℝ) * k.factorial *
         (((m-1).choose k:ℝ) * k.factorial * (m-1-k).factorial)) := by
      rw [hd, hc, ← pow_add, show m-k-1+k = m-1 by omega]
    _ = _ := by ring

open Polynomial

lemma deg (s : Finset ℕ) (f : ℕ → ℝ) :
    (∏ j ∈ s, (X + C (f j))).natDegree ≤ s.card := by
  apply (natDegree_prod_le _ _).trans
  simp

lemma pf (m : ℕ) (hm : 1 ≤ m) :
    (∏ j ∈ Ico 1 m, (X + C (-(j:ℝ)))) =
      ∑ k ∈ range m, C (res m k) * ∏ j ∈ (range m).erase k, (X + C (j:ℝ)) := by
  let f : Fin m → ℝ := fun i => -(i.val:ℝ)
  have hf : Function.Injective f := by
    intro i j h
    simpa [f, Fin.ext_iff] using h
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hf
  · intro i
    simp only [f, eval_prod, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul]
    rw [sum_eq_single_of_mem i.val (mem_range.mpr i.isLt)]
    · exact atNode m i.val i.isLt
    · intro k _ hne
      rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_range.mpr i.isLt⟩)
        (by simp), mul_zero]

  · rw [Fintype.card_fin, max_lt_iff]
    constructor
    · exact (deg _ _).trans_lt (by rw [Nat.card_Ico]; omega)
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := m-1) _ _ ?_) (by omega)
    intro k hk
    refine (natDegree_C_mul_le _ _).trans ((deg _ _).trans ?_)
    rw [card_erase_of_mem hk, card_range]

lemma splitPF (m : ℕ) (hm : 1 ≤ m) :
    (∏ j ∈ Ico 1 m, (X + C (-(j:ℝ)))) =
      C ((-1:ℝ)^(m-1)) * (∏ j ∈ Ico 1 m, (X + C (j:ℝ))) +
      X * ∑ k ∈ Ico 1 m, C (res m k) * ∏ j ∈ (Ico 1 m).erase k, (X + C (j:ℝ)) := by
  have hr : range m = insert 0 (Ico 1 m) := by
    ext i
    simp only [mem_insert, mem_range, mem_Ico]
    omega
  rw [pf m hm, hr, sum_insert (by simp), erase_insert (by simp), mul_sum]
  rw [show res m 0 = (-1:ℝ)^(m-1) by simp [res]]
  rw [add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by have := mem_Ico.mp hk; omega
  rw [erase_insert_of_ne hk0.symm, prod_insert (by simp)]
  simp only [Nat.cast_zero, map_zero, add_zero]
  ring

lemma cf (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ j ∈ s, (X + C (f j))).coeff 1 = (∏ j ∈ s, f j) * ∑ j ∈ s, 1 / f j := by
  induction s using Finset.induction with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have h := hf a (mem_insert_self _ _)
    rw [prod_insert ha, add_mul, coeff_add, coeff_X_mul, coeff_C_mul,
      ih (fun i hi => hf i (mem_insert_of_mem hi)), prod_insert ha, sum_insert ha,
      coeff_zero_eq_eval_zero, eval_prod]
    simp only [eval_add, eval_X, eval_C, zero_add]
    field_simp

lemma lin (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Ico 1 m, res m k / k = (-1:ℝ)^m * (2 * harmonicSum m) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff 1) (splitPF m hm)
  have hn (i : ℕ) (hi : i ∈ Ico 1 m) : (i:ℝ) ≠ 0 := by
    have := (mem_Ico.mp hi).1
    positivity
  simp only [coeff_add, coeff_C_mul, coeff_X_mul, finsetSum_coeff] at h
  rw [cf _ _ (fun i hi => neg_ne_zero.mpr (hn i hi)), cf _ _ hn] at h
  simp only [prod_neg, Nat.card_Ico, div_neg, sum_neg_distrib, coeff_zero_eq_eval_zero, eval_prod,
    eval_C, eval_add, eval_X, zero_add] at h
  let P := ∏ j ∈ Ico 1 m, (j:ℝ)
  have he : ∑ k ∈ Ico 1 m, res m k * ∏ j ∈ (Ico 1 m).erase k, (j:ℝ) =
      (∑ k ∈ Ico 1 m, res m k / k) * P := by
    rw [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    dsimp [P]
    rw [← mul_prod_erase _ (fun j : ℕ => (j:ℝ)) hk]
    field_simp [hn k hk]
  rw [he] at h
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr hn
  apply mul_right_cancel₀ hP
  rw [show (-1:ℝ)^m = (-1:ℝ)^(m-1) * (-1) by rw [← pow_succ, Nat.sub_add_cancel hm]]
  unfold harmonicSum
  dsimp [P] at *
  linarith

noncomputable def R (m : ℕ) (x : ℝ) :=
  (∏ j ∈ Ico 1 m, (x + -(j:ℝ))) / ∏ j ∈ Ico 1 m, (x + j)

lemma expandR (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (hx : 0 < x) :
    R m x / x^3 =
      (-1:ℝ)^(m-1) * (1/x^3) + (-1:ℝ)^m * (2 * harmonicSum m) * (1/x^2) +
      ∑ k ∈ Ico 1 m, pfResidue m k * (1/(x+k) - 1/x) := by
  have h := congrArg (Polynomial.eval x) (splitPF m hm)
  simp only [eval_prod, eval_add, eval_X, eval_C, eval_mul, eval_finsetSum] at h
  have hp : 0 < ∏ j ∈ Ico 1 m, (x + j) := prod_pos fun _ _ => by positivity
  unfold R
  rw [h, add_div, mul_div_cancel_right₀ _ hp.ne', add_div, ← lin m hm, add_assoc,
    sum_mul, ← sum_add_distrib, mul_sum, sum_div, sum_div, mul_one_div]
  rw [add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have := (mem_Ico.mp hk).1
  have hq : 0 < ∏ j ∈ (Ico 1 m).erase k, (x + j) := prod_pos fun _ _ => by positivity
  rw [← mul_prod_erase _ (fun j : ℕ => x+j) hk]
  change _ = _ + res m k / (k:ℝ)^2 * _
  field_simp
  ring

noncomputable def pref (m : ℕ) :=
  (m:ℝ) * Real.Gamma (2*m+1) / (2 * Real.Gamma m ^ 2)

lemma term (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    hyper4F3Term m n = pref m * (R m (m+n) / ((m:ℝ)+n)^3) := by
  let x : ℝ := m+n
  have hx : 0 < x := by dsimp [x]; positivity
  have hL : Real.Gamma x = (n.factorial:ℝ) * ∏ j ∈ Ico 1 m, (x + -(j:ℝ)) := by
    dsimp [x]
    rw [add_comm (m:ℝ) n, gprod m hm n (by positivity), Real.Gamma_nat_eq_factorial]
    apply congrArg ((n.factorial:ℝ) * ·)
    refine prod_bij (fun i _ => m-i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [mem_Ico] at *
      omega
    · intro i hi j hj
      simp only [mem_Ico] at hi hj
      omega
    · intro j hj
      rw [mem_Ico] at hj
      exact ⟨m-j, mem_Ico.mpr (by omega), by omega⟩
    · intro i hi
      rw [Nat.cast_sub (mem_Ico.mp hi).2.le]
      ring
  have hQ : Real.Gamma (2*m+(n:ℝ)) = x * Real.Gamma x * ∏ j ∈ Ico 1 m, (x+j) := by
    rw [show 2*m+(n:ℝ) = x+m by dsimp [x]; ring, gprod m hm x hx.le, Real.Gamma_add_one hx.ne']
  have hp : (m:ℝ)^2 * Real.Gamma (2*m) / Real.Gamma m ^ 2 = pref m := by
    unfold pref
    rw [Real.Gamma_add_one (by positivity)]
    ring
  rw [gamma (by positivity), hp, hQ]
  change pref m * (Real.Gamma x ^ 2 / (x^2 * (x * Real.Gamma x * _) * _)) = _
  have := Real.Gamma_pos_of_pos hx
  have hq : 0 < ∏ j ∈ Ico 1 m, (x+j) := prod_pos fun _ _ => by positivity
  apply congrArg (pref m * ·)
  change _ = R m x / x^3
  unfold R
  field_simp
  rw [hL]

lemma tel (m k : ℕ) (hm : 1 ≤ m) :
    HasSum (fun n : ℕ => 1 / ((m:ℝ)+n+k) - 1 / ((m:ℝ)+n))
      (- ∑ j ∈ range k, (1:ℝ) / ((m+j:ℕ):ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let f : ℕ → ℝ := fun n => 1 / ((m:ℝ)+n+k)
    have ht : Tendsto f atTop (nhds 0) := by
      apply tendsto_const_nhds.div_atTop
      exact (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
        tendsto_natCast_atTop_atTop))
    have hs : HasSum (fun n => f n - f (n+1)) (f 0) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
      · apply sub_nonneg.mpr
        exact one_div_le_one_div_of_le (by positivity)
          (by push_cast; linarith)
      · simp_rw [sum_range_sub']
        simpa using (tendsto_const_nhds (x := f 0)).sub ht
    rw [sum_range_succ, neg_add]
    have h0 : (1:ℝ) / ((m+k:ℕ):ℝ) = f 0 := by simp [f]
    rw [h0]
    refine (ih.add hs.neg).congr_fun fun n => ?_
    dsimp [f]
    push_cast
    rw [show (m:ℝ)+(n+1)+k = m+n+(k+1:ℝ) by ring]
    ring

lemma tail (m p : ℕ) (hm : 1 ≤ m) (hp : 1 < p) :
    HasSum (fun n : ℕ => 1 / ((m:ℝ)+n)^p)
      ((∑' n : ℕ, (1:ℝ) / (n:ℝ)^p) - ∑ j ∈ Ico 1 m, (1:ℝ) / (j:ℝ)^p) := by
  have h := (hasSum_nat_add_iff' m).mpr (Real.summable_one_div_nat_pow.mpr hp).hasSum
  rw [sum_range_eq_add_Ico _ hm] at h
  simpa [add_comm, show p ≠ 0 by omega] using h

lemma sq (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun n : ℕ => 1 / ((m:ℝ)+n)^2)
      (Real.pi^2 / 6 - ∑ j ∈ Ico 1 m, (1:ℝ) / (j:ℝ)^2) := by
  rw [← hasSum_zeta_two.tsum_eq]
  exact tail m 2 hm (by decide)

lemma cube (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun n : ℕ => 1 / ((m:ℝ)+n)^3)
      (zeta3 - ∑ j ∈ Ico 1 m, (1:ℝ) / (j:ℝ)^3) := by
  have hz := tail 1 3 (le_refl 1) (by decide)
  have he : zeta3 = ∑' n : ℕ, (1:ℝ) / (n:ℝ)^3 := by
    simpa [zeta3, add_comm] using hz.tsum_eq
  rw [he]
  exact tail m 3 hm (by decide)

lemma formula (m : ℕ) (hm : 1 ≤ m) :
    hyper4F3Val m = pref m *
      ((-1:ℝ)^(m-1) * (-(1/2:ℝ) * tetragamma m) +
       (-1:ℝ)^m * (2 * harmonicSum m) * trigamma m + ratTelescope m) := by
  have ht : HasSum (fun n : ℕ => 1 / ((m:ℝ)+n)^3) (-(1/2:ℝ) * tetragamma m) := by
    unfold tetragamma
    rw [← mul_assoc, show -(1/2:ℝ) * -2 = 1 by norm_num, one_mul]
    exact (cube m hm).summable.hasSum
  have hs : HasSum (fun n : ℕ => 1 / ((m:ℝ)+n)^2) (trigamma m) :=
    (sq m hm).summable.hasSum
  have hr : HasSum (fun n : ℕ => ∑ k ∈ Ico 1 m,
      pfResidue m k * (1 / ((m:ℝ)+n+k) - 1 / ((m:ℝ)+n))) (ratTelescope m) := by
    unfold ratTelescope
    rw [← sum_neg_distrib]
    refine hasSum_sum fun k _ => ?_
    rw [← mul_neg]
    exact (tel m k hm).mul_left _
  have h := (((ht.mul_left ((-1:ℝ)^(m-1))).add
    (hs.mul_left ((-1:ℝ)^m * (2 * harmonicSum m)))).add hr).mul_left (pref m)
  unfold hyper4F3Val
  refine (h.congr_fun fun n => ?_).tsum_eq
  rw [term m hm, expandR m hm _ (by positivity)]

lemma formula2 (m : ℕ) (hm : 1 ≤ m) :
    hyper4F3Val m = pref m *
      ((-1:ℝ)^(m-1) * zeta3 + (-1:ℝ)^m * (harmonicSum m / 3) * Real.pi^2 +
        ((-1:ℝ)^m * ∑ j ∈ Ico 1 m, (1:ℝ) / (j:ℝ)^3 +
        (-1:ℝ)^(m+1) * (2 * harmonicSum m) * ∑ j ∈ Ico 1 m, (1:ℝ) / (j:ℝ)^2 +
        ratTelescope m)) := by
  rw [formula m hm, tetragamma, trigamma, (sq m hm).tsum_eq, (cube m hm).tsum_eq,
    pow_succ (-1:ℝ) m, show (-1:ℝ)^m = (-1:ℝ)^(m-1) * (-1) by rw [← pow_succ, Nat.sub_add_cancel hm]]
  ring

lemma one4 : hyper4F3Val 1 = zeta3 := by
  have h := formula2 1 (by decide)
  norm_num [pref, Real.Gamma_one, harmonicSum, ratTelescope] at h
  exact h

lemma two4 : hyper4F3Val 2 = -24 * zeta3 + 8 * Real.pi^2 - 48 := by
  have h := formula2 2 (by decide)
  norm_num [pref, harmonicSum, ratTelescope, pfResidue,
    show Ico 1 2 = {1} by decide, Nat.choose] at h
  linarith

lemma three4 : hyper4F3Val 3 = 270 * zeta3 - 135 * Real.pi^2 + 2025/2 := by
  have h := formula2 3 (by decide)
  norm_num [pref, harmonicSum, ratTelescope, pfResidue,
    show Ico 1 3 = {1,2} by decide, Nat.choose, sum_range_succ] at h
  linarith

lemma half :
    trigamma (1/2) = 3 * trigamma 1 ∧ trigamma (3/2) = 3 * trigamma 1 - 4 := by
  let f : ℕ → ℝ := fun n => 1 / (1+(n:ℝ))^2
  have hs : Summable f := by simpa [f] using (sq 1 (by decide)).summable
  have ht : HasSum f (trigamma 1) := hs.hasSum
  have he : Summable (fun k : ℕ => f (2*k)) :=
    hs.comp_injective (i := fun k : ℕ => 2*k) (by intro i j h; dsimp at h; omega)
  have ho : HasSum (fun k : ℕ => f (2*k+1)) (1/4 * trigamma 1) := by
    refine (ht.mul_left (1/4)).congr_fun fun k => ?_
    dsimp [f]
    push_cast
    field_simp
    ring
  have h := (HasSum.even_add_odd (f := f) he.hasSum ho).unique ht
  have hh : HasSum (fun k : ℕ => 1 / (1/2+(k:ℝ))^2) (3 * trigamma 1) := by
    rw [show 3 * trigamma 1 = 4 * (∑' k : ℕ, f (2*k)) by linarith]
    refine (he.hasSum.mul_left 4).congr_fun fun k => ?_
    dsimp [f]
    push_cast
    field_simp
    ring
  refine ⟨hh.tsum_eq, ?_⟩
  have ht' := (hasSum_nat_add_iff' 1).mpr hh
  norm_num [sum_range_one] at ht'
  rw [← ht'.tsum_eq]
  unfold trigamma
  refine tsum_congr fun n => ?_
  ring

lemma one3 :
    hyper3F2Val 1 = Real.Gamma 3 / (4 * Real.Gamma 1 ^ 2) *
      (trigamma (1/2) - trigamma 1) := by
  have h (n : ℕ) : hyper3F2Term 1 n = 1 / (1+(n:ℝ))^2 := by
    have hh := term 1 (by decide) n
    rw [four (by positivity)] at hh
    norm_num [pref, R] at hh
    have hn : (0:ℝ) < 1+n := by positivity
    field_simp at hh ⊢
    linarith
  unfold hyper3F2Val
  simp_rw [h]
  change trigamma 1 = _
  rw [half.1]
  norm_num
  ring

lemma two3 :
    hyper3F2Val 2 = Real.Gamma 5 / (4 * Real.Gamma 2 ^ 2) *
      (trigamma 1 - trigamma (3/2)) := by
  have hs : HasSum (fun n : ℕ => 1 / (2+(n:ℝ))^2) (Real.pi^2/6 - 1) := by
    simpa [show Ico 1 2 = {1} by decide] using sq 2 (by decide)
  have ht : HasSum (fun n : ℕ => 1 / (2+(n:ℝ)+1) - 1 / (2+(n:ℝ))) (-(1/2)) := by
    simpa using tel 2 1 (by decide)
  have h : HasSum (hyper3F2Term 2) (-12 * (Real.pi^2/6 - 1) + -24 * -(1/2)) := by
    refine ((hs.mul_left (-12)).add (ht.mul_left (-24))).congr_fun fun n => ?_
    have hh := term 2 (by decide) n
    rw [four (by positivity)] at hh
    norm_num [pref, R, show Ico 1 2 = {1} by decide] at hh
    field_simp at hh ⊢
    linarith
  have h1 : trigamma 1 = Real.pi^2/6 := by simpa [trigamma] using (sq 1 (by decide)).tsum_eq
  rw [hyper3F2Val, h.tsum_eq, half.2, h1]
  norm_num
  ring

end OMA.MoHelper

open OMA.MoHelper in
theorem OMA.solution : type_of% @OMA.S_mo_285121.main := by
  exact ⟨fun _ ha => ⟨conv4 ha, conv ha, gamma ha⟩,
    fun m hm => ⟨formula m hm, formula2 m hm⟩,
    ⟨one4, two4, three4⟩, ⟨one3, two3⟩⟩
