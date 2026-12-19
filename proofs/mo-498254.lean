import OMAStatements.S_mo_498254
import Mathlib

namespace OMA.Aux498254

open Finset Complex Polynomial Filter
open scoped Topology BigOperators Interval

noncomputable def node (n j : ℕ) : ℝ := Real.sqrt (((n : ℝ)+1)^2+j) - (n+1)

lemma root_sq (n j : ℕ) : (node n j + (n+1:ℝ))^2 = ((n:ℝ)+1)^2+j := by
  simp only [node, sub_add_cancel]
  exact Real.sq_sqrt (by positivity)

lemma node_mem {n j : ℕ} (hj : j ≤ n) : node n j ∈ Set.Icc 0 1 := by
  have h := root_sq n j
  have hp : 0 ≤ node n j + (n+1:ℝ) := by simp [node, Real.sqrt_nonneg]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  constructor
  · have hsq : ((n:ℝ)+1)^2 ≤ (node n j+((n:ℝ)+1))^2 := by rw [h]; linarith [show (0:ℝ) ≤ j by positivity]
    have := (sq_le_sq₀ (by positivity) hp).mp hsq
    linarith
  · have hsq : (node n j+((n:ℝ)+1))^2 ≤ ((n:ℝ)+2)^2 := by rw [h]; nlinarith [show 0 ≤ (n:ℝ) by positivity]
    have := (sq_le_sq₀ hp (by positivity)).mp hsq
    linarith

lemma node_diff (n i j : ℕ) :
    (node n j-node n i)*(node n j+node n i+2*((n:ℝ)+1)) = (j:ℝ)-i := by
  nlinarith only [root_sq n i, root_sq n j]

lemma node_inj (n : ℕ) : Function.Injective (node n) := by
  intro i j h
  have hh := node_diff n i j
  rw [h] at hh
  simpa using (show (i:ℝ) = j by linarith)

lemma distprod (n j : ℕ) (hj : j ≤ n) :
    ∏ i ∈ (range (n+1)).erase j, |(j:ℝ)-i| =
      (j.factorial : ℝ) * (n-j).factorial := by
  induction n with
  | zero => have : j = 0 := by omega
            subst j
            norm_num
  | succ n ih =>
    by_cases hjn : j ≤ n
    · have hn : n+1 ≠ j := by omega
      rw [Finset.range_add_one, erase_insert_of_ne hn, prod_insert (by simp),
        ih hjn, abs_of_nonpos (by exact_mod_cast (show (j:ℤ) - (n+1) ≤ 0 by omega)),
        show n+1-j = (n-j)+1 by omega, Nat.factorial_succ]
      push_cast
      have hcast : (↑(n-j):ℝ) = n-j := Nat.cast_sub hjn
      rw [hcast]
      ring
    · have : j = n+1 := by omega
      subst j
      rw [Finset.range_add_one, erase_insert (by simp), Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
      have hr := Finset.prod_range_reflect (fun i => ((i+1:ℕ):ℝ)) (n+1)
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← hr]
      apply prod_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ (↑(n+1):ℤ) - i by omega))]
      exact_mod_cast (show (n+1:ℤ)-i = ↑(n+1-1-i+1) by omega)

noncomputable def bas (n j : ℕ) := Lagrange.basis (range (n+1)) (node n) j

noncomputable def wt (n j : ℕ) : ℝ := ∫ t in (0:ℝ)..1, (bas n j).eval t

lemma moment (n m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ range (n+1), wt n j * node n j ^ m = 1/((m:ℝ)+1) := by
  have hp := Lagrange.eq_interpolate (f := (X:ℝ[X])^m)
    (s := range (n+1)) (node_inj n).injOn (by rw [degree_X_pow,card_range]; exact_mod_cast (show m < n+1 by omega))
  have he (t:ℝ) : t^m = ∑ j ∈ range (n+1), node n j^m * (bas n j).eval t := by
    simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, bas] using congrArg (eval t) hp
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ j ∈ range (n+1), node n j^m * (bas n j).eval t := by
      rw [intervalIntegral.integral_finsetSum]
      · simp [wt, mul_comm]
      · intro i hi
        exact (continuous_const.mul (bas n i).continuous).intervalIntegrable ..
    _ = ∫ t in (0:ℝ)..1, t^m := by simp only [← he]
    _ = _ := by rw [integral_pow]; simp


lemma basis_bound (n j : ℕ) (hj : j ≤ n) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    |(bas n j).eval t| ≤ (2*((n:ℝ)+2))^n / (j.factorial*(n-j).factorial:ℝ) := by
  let s := (range (n+1)).erase j
  have hjv := node_mem hj
  have hle (i : ℕ) (hi : i ∈ s) :
      |(node n j-node n i)⁻¹ * (t-node n i)| ≤
       (2*((n:ℝ)+2)) / |(j:ℝ)-i| := by
    have ⟨hne, hir⟩ := mem_erase.mp hi
    have hiv := node_mem (show i ≤ n by have := mem_range.mp hir; omega)
    have hne' : node n j - node n i ≠ 0 := sub_ne_zero.mpr (fun h => hne ((node_inj n h).symm))
    have hj' : (j:ℝ) ≠ i := by exact_mod_cast hne.symm
    rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hj')), ← node_diff n i j, abs_mul, abs_mul,
      abs_inv, abs_of_nonneg (show 0 ≤ node n j+node n i+2*((n:ℝ)+1) by linarith [hjv.1,hiv.1, (show 0 ≤ (n:ℝ) by positivity)])]
    calc
      _ = |t - node n i| * (node n j+node n i+2*((n:ℝ)+1)) := by
        field_simp [abs_ne_zero.mpr hne']
      _ ≤ 1 * (2*((n:ℝ)+2)) := by
        apply mul_le_mul
        · exact abs_le.mpr ⟨by linarith [ht.1,hiv.2], by linarith [ht.2,hiv.1]⟩
        · linarith [hjv.2,hiv.2]
        · linarith [hjv.1,hiv.1, (show 0 ≤ (n:ℝ) by positivity)]
        · norm_num
      _ = _ := one_mul _
  calc
    _ = ∏ i ∈ s, |(node n j-node n i)⁻¹*(t-node n i)| := by
      simp [bas, Lagrange.basis,Lagrange.basisDivisor,Polynomial.eval_prod,Finset.abs_prod,s]
    _ ≤ ∏ i ∈ s, (2*((n:ℝ)+2)) / |(j:ℝ)-i| :=
      Finset.prod_le_prod (by intros; positivity) hle
    _ = _ := by
      have hc : s.card = n := by
        rw [show s = _ from rfl, card_erase_of_mem (mem_range.mpr (by omega : j < n+1)),card_range]
        omega
      simp [s,prod_div_distrib,distprod n j hj,show ((range (n+1)).erase j).card = n from hc]

lemma weight_bound (n j : ℕ) (hj : j ≤ n) : |wt n j| ≤ Real.exp (4*((n:ℝ)+2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => (bas n j).eval t) (a:=0) (b:=1)
    (fun t ht => basis_bound n j hj t (by
      rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩))
  have hfac := Nat.choose_mul_factorial_mul_factorial hj
  have hfac' : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by exact_mod_cast hfac
  have hch : (n.choose j : ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.choose_le_two_pow n j
  calc
    _ ≤ (2*((n:ℝ)+2))^n / (j.factorial*(n-j).factorial:ℝ) := by simpa [wt,Real.norm_eq_abs] using h
    _ = (2*((n:ℝ)+2))^n / n.factorial * n.choose j := by
      have ha : (0:ℝ) < j.factorial := by positivity
      have hb : (0:ℝ) < (n-j).factorial := by positivity
      have hc : (0:ℝ) < n.factorial := by positivity
      field_simp
      all_goals nlinarith only [hfac']
    _ ≤ (2*((n:ℝ)+2))^n / n.factorial * 2^n := by gcongr
    _ = (4*((n:ℝ)+2))^n / n.factorial := by rw [div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) n


noncomputable def tay (n : ℕ) (w : ℂ) : ℂ := ∑ m ∈ range n, w^m / m.factorial

lemma exp_sum (a : ℝ) : HasSum (fun m : ℕ => a^m / m.factorial) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

lemma tail_bound (n : ℕ) (w : ℂ) {R C : ℝ} (hw : ‖w‖ ≤ R) (hC : 1 ≤ C) :
    ‖Complex.exp w - tay n w‖ ≤ C⁻¹^n * Real.exp (C*R) := by
  have hR := (norm_nonneg w).trans hw
  have hpos : 0 < C := by linarith
  have hci : 0 ≤ C⁻¹ := by positivity
  have hc1 : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hs := exp_sum ‖w‖
  have hb := exp_sum (C*R)
  have hs' := (summable_nat_add_iff n).mpr hs.summable
  have hb' := (summable_nat_add_iff n).mpr hb.summable
  calc
    _ ≤ Real.exp ‖w‖ - ∑ m ∈ range n, ‖w‖^m / m.factorial :=
      Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w n
    _ = ∑' k : ℕ, ‖w‖^(k+n) / (k+n).factorial := by
      have h := hs.summable.sum_add_tsum_nat_add n
      rw [hs.tsum_eq] at h
      linarith
    _ ≤ ∑' k : ℕ, C⁻¹^n*((C*R)^(k+n)/(k+n).factorial) := by
      apply hs'.tsum_le_tsum _ (hb'.mul_left _)
      intro k
      calc
        _ ≤ R^(k+n) / (k+n).factorial := by gcongr
        _ = C⁻¹^(k+n)*((C*R)^(k+n)/(k+n).factorial) := by
          rw [mul_pow,inv_pow]; field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_of_le_one hci hc1 (Nat.le_add_left n k)
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := hb.summable.sum_add_tsum_nat_add n
      rw [hb.tsum_eq] at h
      linarith [show 0 ≤ ∑ m ∈ range n, (C*R)^m/(m.factorial:ℝ) by positivity]

noncomputable def row (n : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ range (n+1), (wt n j:ℂ) * Complex.exp ((node n j:ℂ)*w)

lemma cancellation (n : ℕ) (w : ℂ) :
    w*(∑ j ∈ range (n+1), (wt n j:ℂ)*tay n ((node n j:ℂ)*w)) =
    tay (n+1) w - 1 := by
  unfold tay
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_range_succ',pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  simp only [add_sub_cancel_right]
  apply sum_congr rfl
  intro m hm
  have h : ∑ j ∈ range (n+1), (wt n j:ℂ)*(node n j:ℂ)^m = 1/((m:ℂ)+1) := by
    have h' := congrArg (fun y : ℝ => (y:ℂ)) (moment n m (by have := mem_range.mp hm; omega))
    push_cast at h'
    exact h'
  calc
    _ = (∑ j ∈ range (n+1), (wt n j:ℂ)*(node n j:ℂ)^m)*(w^(m+1)/m.factorial) := by
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [mul_pow,pow_succ]
      ring
    _ = _ := by rw [h,Nat.factorial_succ]; push_cast; simp only [div_eq_mul_inv,mul_inv_rev]; ring

noncomputable def err (n : ℕ) (w : ℂ) : ℂ :=
    Complex.exp (((n:ℂ)+1)*w) * (w*row n w - (Complex.exp w-1))

lemma err_diff (n : ℕ) : Differentiable ℂ (err n) := by
  unfold err row
  fun_prop

lemma sums_wt (n : ℕ) : (∑ j ∈ range (n+1), |wt n j|) ≤ Real.exp (5*((n:ℝ)+2)) := by
  calc
    _ ≤ ∑ _j ∈ range (n+1), Real.exp (4*((n:ℝ)+2)) := by
      apply sum_le_sum
      intro j hj
      apply weight_bound
      have := mem_range.mp hj
      omega
    _ = ((n:ℝ)+1)*Real.exp (4*((n:ℝ)+2)) := by simp
    _ ≤ Real.exp ((n:ℝ)+2)*Real.exp (4*((n:ℝ)+2)) := by
      gcongr
      linarith [Real.add_one_le_exp ((n:ℝ)+2)]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring


lemma err_bound {R : ℝ} (hR : 0 ≤ R) (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ R) :
    ‖err n w‖ ≤ ((R+1)*Real.exp (R+10)*Real.exp ((2*Real.exp (R+5))*R)) * (1/2:ℝ)^n := by
  let C := 2*Real.exp (R+5)
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [Real.add_one_le_exp (R+5)]
  let T := C⁻¹^n * Real.exp (C*R)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let P := ∑ j ∈ range (n+1), (wt n j:ℂ)*tay n ((node n j:ℂ)*w)
  have hrow : ‖row n w - P‖ ≤ Real.exp (5*((n:ℝ)+2))*T := by
    calc
      _ = ‖∑ j ∈ range (n+1), (wt n j:ℂ) * (Complex.exp ((node n j:ℂ)*w) - tay n ((node n j:ℂ)*w))‖ := by
        simp [row,P,mul_sub,sum_sub_distrib]
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range (n+1), |wt n j| * T := by
        apply sum_le_sum
        intro j hj
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        apply tail_bound _ _ _ hC
        have hn := node_mem (show j ≤ n by have := mem_range.mp hj; omega)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn.1]
        exact (mul_le_mul_of_nonneg_right hn.2 (norm_nonneg _)).trans (by simpa using hw)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (sums_wt _) hT
  have htail : ‖Complex.exp w - tay (n+1) w‖ ≤ T := by
    apply (tail_bound _ _ hw hC).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hC) (by omega)
  have hcorr : ‖w*row n w - (Complex.exp w-1)‖ ≤
      (R+1)*Real.exp (5*((n:ℝ)+2))*T := by
    have hp : w*P = tay (n+1) w - 1 := cancellation n w
    calc
      _ = ‖w*(row n w-P) - (Complex.exp w - tay (n+1) w)‖ := by
        congr 1
        linear_combination hp
      _ ≤ _ := norm_sub_le _ _
      _ ≤ R*(Real.exp (5*((n:ℝ)+2))*T)+T := by rw [norm_mul]; gcongr
      _ ≤ _ := by
        have he : 1 ≤ Real.exp (5*((n:ℝ)+2)) := Real.one_le_exp (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_right he hT]
  have hexp : ‖Complex.exp (((n:ℂ)+1)*w)‖ ≤ Real.exp (((n:ℝ)+1)*R) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.add_re,Complex.natCast_re,Complex.one_re, Complex.add_im,
      Complex.natCast_im,Complex.one_im,add_zero,zero_mul,sub_zero]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm w).trans hw) (by positivity)
  rw [err,norm_mul]
  apply (mul_le_mul hexp hcorr (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  dsimp [T,C]
  rw [show ((n:ℝ)+1)*R = R+(n:ℝ)*R by ring,
    show 5*((n:ℝ)+2) = 10+(n:ℝ)*5 by ring, Real.exp_add,Real.exp_add,
    Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
  simp only [mul_inv_rev,inv_pow,mul_pow,one_div]
  field_simp

noncomputable def num (w : ℂ) : ℂ := (∑' n, err n w) - Complex.exp w

lemma err_summable (w : ℂ) : Summable (fun n => err n w) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
  exact fun n => err_bound (norm_nonneg _) n w le_rfl

lemma num_diff : Differentiable ℂ num := by
  intro w
  let R := ‖w‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hd := Complex.differentiableOn_tsum_of_summable_norm
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _)
    (fun i => (err_diff i).differentiableOn (s:=Metric.ball (0:ℂ) R)) Metric.isOpen_ball
    (fun n x hx => err_bound hR n x (by simpa using (Metric.mem_ball.mp hx).le))
  have hmem : w ∈ Metric.ball (0:ℂ) R := by simp [R]
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).sub (Complex.differentiable_exp w)

lemma num_zero : num 0 = -1 := by simp [num,err]


abbrev Ix := (n : ℕ) × Fin (n+1)

def idx (q : Ix) : ℕ := q.1^2 + 2*q.1 + q.2.val

lemma idx_lt_of_lt {a b : Ix} (hab : a.1 < b.1) : idx a < idx b := by
  have h : a.1+1 ≤ b.1 := hab
  have hsq : (a.1+1)^2 ≤ b.1^2 := Nat.pow_le_pow_left h 2
  have ha := a.2.isLt
  unfold idx
  nlinarith

lemma idx_inj : Function.Injective idx := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have hab : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · exact False.elim ((idx_lt_of_lt (a:=⟨a,i⟩) (b:=⟨b,j⟩) h).ne he)
    · exact h
    · exact False.elim ((idx_lt_of_lt (a:=⟨b,j⟩) (b:=⟨a,i⟩) h).ne he.symm)
  subst b
  have hij : i=j := Fin.ext (by simpa [idx] using he)
  subst j
  rfl

noncomputable def freq (q : Ix) : ℝ := (q.1:ℝ)+1+node q.1 q.2

lemma freq_eq (q : Ix) : ((idx q:ℝ)+1)^(1/(2:ℝ)) = freq q := by
  rw [← Real.sqrt_eq_rpow]
  simp only [freq,node,idx,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring_nf

noncomputable def pole : ℂ := 1-20*I
noncomputable def W (z : ℂ) : ℂ := I*(z-pole)
noncomputable def F (z : ℂ) : ℂ := num (W z)/W z
noncomputable def coef (k : ℕ) : ℂ :=
  Function.extend idx (fun q => (wt q.1 q.2:ℂ)*Complex.exp (-(freq q:ℂ)*I*pole)) 0 (k-1)
noncomputable def entry (w : ℂ) (q : Ix) : ℂ := (wt q.1 q.2:ℂ)*Complex.exp ((freq q:ℂ)*w)

lemma row_hasSum (n : ℕ) (w : ℂ) : HasSum (fun j : Fin (n+1) => entry w ⟨n,j⟩)
    (Complex.exp (((n:ℂ)+1)*w)*row n w) := by
  convert! (hasSum_fintype (fun j : Fin (n+1) => entry w ⟨n,j⟩)) using 1
  unfold row
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j hj
  simp only [entry,freq,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,
    add_mul,Complex.exp_add]
  ring

lemma blocks (w : ℂ) (hw : w.re < 0) :
    HasSum (fun n : ℕ => Complex.exp (((n:ℂ)+1)*w)*row n w) (num w/w) := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have hq : ‖Complex.exp w‖ < 1 := by rw [Complex.norm_exp,Real.exp_lt_one_iff]; exact hw
  have hq' : 1 - Complex.exp w ≠ 0 := sub_ne_zero.mpr (by
    intro h; rw [← h] at hq; simp at hq)
  have hg := (hasSum_geometric_of_norm_lt_one hq).mul_right (Complex.exp w*(Complex.exp w-1))
  have h := ((err_summable w).hasSum.add hg).div_const w
  convert! h using 1
  · ext n
    simp only [err,add_mul,one_mul,Complex.exp_add,Complex.exp_nat_mul]
    field_simp
    ring
  · unfold num
    field_simp
    ring

lemma entry_sum (w : ℂ) (hw : w.re < -20) : Summable (entry w) := by
  apply Summable.of_norm
  apply (summable_sigma_of_nonneg (fun q : Ix => norm_nonneg (entry w q))).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  apply Summable.of_nonneg_of_le (fun n => tsum_nonneg (fun _ => norm_nonneg _)) _
    ((summable_geometric_of_lt_one (Real.exp_nonneg (-15)) (by simp)).mul_left (Real.exp (-10)))
  intro n
  rw [tsum_fintype]
  calc
    _ ≤ ∑ j : Fin (n+1), |wt n j| * Real.exp (-20*((n:ℝ)+1)) := by
      apply sum_le_sum
      intro j hj
      rw [entry,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,freq]
      have hv := (node_mem (n:=n) (j:=j) (by omega)).1
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hv (le_trans hw.le (by norm_num)),
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (n:ℝ) by positivity) (show w.re+20 ≤ 0 by linarith)]
    _ = (∑ j ∈ range (n+1), |wt n j|)*Real.exp (-20*((n:ℝ)+1)) := by rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun j => |wt n j|)]
    _ ≤ Real.exp (5*((n:ℝ)+2))*Real.exp (-20*((n:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (sums_wt n) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]; congr 1; ring

lemma expansion (z : ℂ) (hz : 0 < z.im) :
    HasSum (OMA.S_mo_498254.term 2 coef z) (F z) := by
  have hw : (W z).re < -20 := by simpa [W,pole] using hz
  have hs := (blocks (W z) (by linarith)).sigma_of_hasSum (fun n => row_hasSum n (W z))
    (entry_sum (W z) hw)
  apply (idx_inj.hasSum_iff (f:=OMA.S_mo_498254.term 2 coef z) (fun x hx => ?_)).mp
  · convert! hs using 1
    funext q
    simp only [Function.comp_apply,OMA.S_mo_498254.term,coef,Nat.add_sub_cancel,
      idx_inj.extend_apply,Nat.cast_ofNat,entry,W]
    change (wt q.1 q.2:ℂ)*Complex.exp (-(freq q:ℂ)*I*pole)*Complex.exp (I * (↑(((idx q:ℝ)+1)^(1/(2:ℝ))):ℂ) * z) = _
    rw [freq_eq,mul_assoc,← Complex.exp_add]
    congr 2
    ring
  · simp [OMA.S_mo_498254.term,coef,Function.extend_apply' _ _ _ hx]


lemma W_diff : Differentiable ℂ W := by unfold W; fun_prop

lemma mer : Meromorphic F := fun z =>
  ((num_diff.comp W_diff).analyticAt z).meromorphicAt.div ((W_diff.analyticAt z).meromorphicAt)

lemma W_ne {z : ℂ} (hz : z ≠ pole) : W z ≠ 0 := mul_ne_zero I_ne_zero (sub_ne_zero.mpr hz)

lemma pole_order : meromorphicOrderAt F pole = ((-1:ℤ):WithTop ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff (mer pole)).mpr
  refine ⟨fun z => num (W z)/I, ((num_diff.comp W_diff).analyticAt pole).div analyticAt_const I_ne_zero, ?_, ?_⟩
  · simp [W,num_zero]
  · exact Filter.Eventually.of_forall (fun z => by simp [F,W,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc])

lemma only_pole (z : ℂ) (h : meromorphicOrderAt F z < 0) : z = pole := by
  by_contra hz
  exact (not_lt_of_ge (((num_diff.comp W_diff).analyticAt z).div
    (W_diff.analyticAt z) (W_ne hz)).meromorphicOrderAt_nonneg) h

end OMA.Aux498254

open OMA.Aux498254
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498254.main) := by
  intro h
  have hp : pole ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    norm_num [pole] at this
  have hb := h 2 coef F (by decide) expansion mer (fun z hz => only_pole z hz ▸ pole_order)
    ⟨{pole}, fun z hz => ⟨pole, by simp, hp, 1, by norm_num, by simpa using only_pole z hz⟩⟩
    pole (by rw [pole_order]; decide)
  norm_num [pole,pow_two,Complex.mul_im] at hb

