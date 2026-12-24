import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R2 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3
-- Credit: @connoranderson

/-!
# A quantitative signed-relation test for lonely runners

The Riesz product with factors 2 - 2 cos(2π bᵢ wᵢ t) is dominated on
a bad cover by weighted single-sign flips. Integration yields an integer
test on signed relations, valid independently for every choice of positive
multipliers. In particular if 10 (max bᵢ² + ∑ bᵢ²) < (k+1)² an odd signed
relation in the scaled speeds is necessary. The residual tests use only
bounded integer witnesses for a fixed k.
-/

open MeasureTheory Finset

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2

private lemma box_orth (q : ℤ) (u : ℝ) :
    (∫ t in (0 : ℝ)..1, (u : ℂ) *
      Complex.exp ((q : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))) =
      ((if q = 0 then u else 0 : ℝ) : ℂ) := by
  rw [intervalIntegral.integral_const_mul]
  by_cases h : q = 0
  · subst q
    simp [intervalIntegral.integral_const]
  have hn : (q : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast h)
      (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero)
  simp [integral_exp_mul_complex hn, Complex.exp_int_mul_two_pi_mul_I, h]

private lemma box_factor (w : ℕ) (c d t : ℝ) :
    ((c + 2 * d * Real.cos (2 * Real.pi * (t * (w : ℝ))) : ℝ) : ℂ) =
      ∑ j : Fin 3, ((if j.val = 1 then c else d : ℝ) : ℂ) *
        Complex.exp (((((j.val : ℤ) - 1) * (w : ℤ) : ℤ) : ℂ) *
          (2 * Real.pi * Complex.I) * (t : ℂ)) := by
  rw [Fin.sum_univ_three]
  norm_num [Complex.ofReal_cos, Complex.cos]
  ring_nf

private lemma box_expand {k : ℕ} (f : Fin k → Fin 3 → ℝ) (q : Fin k → Fin 3 → ℤ) :
    (∫ t in (0 : ℝ)..1, ∏ i, ∑ j : Fin 3, (f i j : ℂ) *
      Complex.exp ((q i j : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))) =
      ∑ e : Fin k → Fin 3,
        ((if (∑ i, q i (e i)) = 0 then ∏ i, f i (e i) else 0 : ℝ) : ℂ) := by
  let u := fun e : Fin k → Fin 3 => ∏ i, f i (e i)
  let v := fun e : Fin k → Fin 3 => ∑ i, q i (e i)
  let F := fun (e : Fin k → Fin 3) (t : ℝ) => (u e : ℂ) *
    Complex.exp ((v e : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))
  have rep (t : ℝ) :
      (∏ i, ∑ j : Fin 3, (f i j : ℂ) *
        Complex.exp ((q i j : ℂ) * (2 * Real.pi * Complex.I) * (t : ℂ))) = ∑ e, F e t := by
    rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin 3)]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [F, u, v]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, Complex.ofReal_prod, Int.cast_sum,
      Finset.sum_mul, Finset.sum_mul]
  have hc (e : Fin k → Fin 3) : Continuous (F e) := by
    dsimp [F]
    fun_prop
  simp_rw [rep]
  rw [intervalIntegral.integral_finsetSum
    (fun e _ => (hc e).intervalIntegrable (0 : ℝ) 1)]
  exact Finset.sum_congr rfl fun e _ => box_orth (v e) (u e)

theorem mean_box {k : ℕ} (w : Fin k → ℕ) (c d : Fin k → ℝ) :
    (∫ t in (0 : ℝ)..1, ∏ i, (c i + 2 * d i * Real.cos (2 * Real.pi * (t * (w i : ℝ))))) =
      ∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * (w i : ℤ)) = 0 then
        (∏ i, if (e i).val = 1 then c i else d i) else 0 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_prod, box_factor]
  exact box_expand (fun i j => if j.val = 1 then c i else d i)
    (fun i j => ((j.val : ℤ) - 1) * (w i : ℤ))


/-- At a bad time a multiplier can be used at an explicit cost.
Here a is a relative weight and D is its common denominator. -/
private lemma cost {k b a D : ℕ} (x : ℝ)
    (h : dist (x : UnitAddCircle) 0 < 1 / ((k+1 : ℕ) : ℝ))
    (ha : 10 * b^2 * (D+a) ≤ a * (k+1)^2) :
    (D : ℝ) * (2 + 2 * (-1) * Real.cos (2 * Real.pi * (b * x))) ≤
      (a : ℝ) * (2 + 2 * 1 * Real.cos (2 * Real.pi * (b * x))) := by
  rw [dist_zero_right, UnitAddCircle.norm_eq] at h
  let u := Real.pi * b * (x - round x)
  have hu : Real.cos (2 * Real.pi * (b * x)) = 1 - 2 * Real.sin u ^ 2 := by
    rw [← Real.cos_sub_int_mul_two_pi _ ((b : ℤ) * round x)]
    have hid : 2 * Real.pi * ((b : ℝ) * x) - ((↑((b : ℤ) * round x)) : ℝ) *
        (2 * Real.pi) = 2 * u := by unfold u; push_cast; ring
    rw [hid, Real.cos_two_mul, Real.sin_sq]
    ring
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hp : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  have hsin : |Real.sin u| * ((k:ℝ)+1) ≤ Real.pi * b := by
    apply le_trans (mul_le_mul_of_nonneg_right Real.abs_sin_le_abs hk.le)
    unfold u
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * b), mul_assoc]
    push_cast at h
    exact mul_le_of_le_one_right (by positivity) ((lt_div_iff₀ hk).mp h).le
  have hs : Real.sin u ^ 2 * ((k:ℝ)+1)^2 ≤ 10 * (b:ℝ)^2 := by
    have g := pow_le_pow_left₀ (by positivity) hsin 2
    rw [mul_pow, sq_abs, mul_pow] at g
    exact g.trans (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
  have ha' : 10 * (b:ℝ)^2 * ((D:ℝ)+a) ≤ a * ((k:ℝ)+1)^2 := by exact_mod_cast ha
  have hbound : Real.sin u ^ 2 * ((D:ℝ)+a) ≤ a := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk)
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans ha'
  rw [hu]
  linarith

/-- If the bad arcs cover, the product is dominated by a weighted sum of
products in which just one minus sign has changed to a plus sign. -/
private lemma cover {k q D : ℕ} (w b a : Fin k → ℕ)
    (ha : ∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (q+1)^2)
    (hbad : ∀ t : ℝ, 0 ≤ t → ∃ i, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 <
      1 / ((q+1 : ℕ) : ℝ)) :
    let v := fun i => b i * w i
    let P := fun (d : Fin k → ℝ) (t : ℝ) =>
      ∏ i, (2 + 2 * d i * Real.cos (2 * Real.pi * (t * (v i : ℝ))))
    (D : ℝ) * (∫ t in (0:ℝ)..1, P (fun _ => -1) t) ≤
      ∑ i, (a i : ℝ) * (∫ t in (0:ℝ)..1, P (fun j => if j = i then 1 else -1) t) := by
  intro v P
  let q (i : Fin k) (j : Fin k) : ℝ := if j = i then 1 else -1
  have hc (d : Fin k → ℝ) : Continuous (P d) := by unfold P; fun_prop
  have hq (i : Fin k) : Continuous (fun t => (a i : ℝ) * P (q i) t) :=
    continuous_const.mul (hc _)
  change _ ≤ ∑ i, (a i : ℝ) * ∫ t in (0:ℝ)..1, P (q i) t
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun i _ => (hq i).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_const.mul (hc _)).intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun i _ => hq i)).intervalIntegrable _ _)
  intro t ht
  obtain ⟨i,hi⟩ := hbad t ht.1
  let F (r : ℝ) (j : Fin k) := 2 + 2 * r * Real.cos (2 * Real.pi * (t * (v j : ℝ)))
  have hminus (j : Fin k) : 0 ≤ F (-1) j := by
    unfold F
    linarith [Real.cos_le_one (2 * Real.pi * (t * (v j : ℝ)))]
  have hplus (j : Fin k) : 0 ≤ F 1 j := by
    unfold F
    linarith [Real.neg_one_le_cos (2 * Real.pi * (t * (v j : ℝ)))]
  have hn (l : Fin k) (_ : l ∈ univ) : 0 ≤ (a l : ℝ) * P (q l) t := by
    apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro j _
    change 0 ≤ F (q l j) j
    unfold q
    split
    · exact hplus _
    · exact hminus _
  refine le_trans ?_ (single_le_sum hn (mem_univ i))
  have h := cost _ hi (ha i)
  rw [show (b i : ℝ) * (t * w i) = t * (v i : ℝ) by unfold v; push_cast; ring] at h
  have hprod : P (q i) t = F 1 i * ∏ j ∈ univ.erase i, F (-1) j := by
    unfold P
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [q, F]
    · apply prod_congr rfl
      intro j hj
      simp [q, F, (mem_erase.mp hj).1]
  change (D : ℝ) * (∏ j, F (-1) j) ≤ (a i : ℝ) * P (q i) t
  rw [hprod, ← mul_prod_erase _ _ (mem_univ i), ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (prod_nonneg fun j _ => hminus j)

private lemma flip {k : ℕ} (e : Fin k → Fin 3) (i : Fin k) :
    (∏ j, if (e j).val = 1 then (2:ℝ) else if j = i then 1 else -1) =
      (if (e i).val = 1 then 1 else -1) *
        (∏ j, if (e j).val = 1 then (2:ℝ) else -1) := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
    (fun j => if (e j).val = 1 then (2:ℝ) else -1) (mem_univ i), ← mul_assoc]
  congr 1
  · by_cases h : (e i).val = 1 <;> simp [h]
  · apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]

/-- A necessary integer inequality for every choice of multipliers.
The digit 1 represents zero frequency, while 0 and 2 represent -1 and +1. -/
theorem relation_bound {k q D : ℕ} (w b a : Fin k → ℕ)
    (ha : ∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (q+1)^2)
    (hbad : ∀ t : ℝ, 0 ≤ t → ∃ i, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 <
      1 / ((q+1 : ℕ) : ℝ)) :
    (∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
      then ((D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)) *
        (∏ i, if (e i).val = 1 then (2 : ℤ) else -1) else 0) ≤ 0 := by
  let v := fun i => b i * w i
  let E (e : Fin k → Fin 3) : ℝ := ∏ j, if (e j).val = 1 then (2:ℝ) else -1
  let q (e : Fin k → Fin 3) := ∑ i, (((e i).val : ℤ) - 1) * (v i : ℤ)
  let s (e : Fin k → Fin 3) (i : Fin k) : ℝ := if (e i).val = 1 then 1 else -1
  have H := cover w b a ha hbad
  change (D : ℝ) * (∫ t in (0:ℝ)..1, ∏ i, (2 + 2 * (-1) *
      Real.cos (2 * Real.pi * (t * (v i : ℝ))))) ≤
    ∑ i, (a i : ℝ) * ∫ t in (0:ℝ)..1, ∏ j, (2 + 2 * (if j = i then 1 else -1) *
      Real.cos (2 * Real.pi * (t * (v j : ℝ)))) at H
  rw [mean_box v (fun _ => 2) (fun _ => -1)] at H
  have hflip (i : Fin k) : (∫ t in (0:ℝ)..1, ∏ j, (2 + 2 * (if j = i then 1 else -1) *
      Real.cos (2 * Real.pi * (t * (v j : ℝ))))) =
      ∑ e, if q e = 0 then s e i * E e else 0 := by
    rw [mean_box v (fun _ => 2) (fun j => if j = i then 1 else -1)]
    simp_rw [flip]
    rfl
  simp_rw [hflip, mul_sum] at H
  rw [sum_comm (s := univ) (t := univ) (f := fun i e =>
    (a i : ℝ) * if q e = 0 then s e i * E e else 0)] at H
  have hreal : (∑ e, if q e = 0 then ((D : ℝ) - ∑ i, (a i : ℝ) * s e i) * E e else 0) ≤ 0 := by
    apply le_trans _ (sub_nonpos.mpr H)
    rw [← sum_sub_distrib]
    apply le_of_eq
    apply sum_congr rfl
    intro e _
    change _ = (D : ℝ) * (if q e = 0 then E e else 0) -
      ∑ i, (a i : ℝ) * (if q e = 0 then s e i * E e else 0)
    by_cases h : q e = 0
    · simp only [if_pos h, sub_mul, sum_mul, mul_assoc]
    · simp [h]
  unfold q v E s at hreal
  exact_mod_cast hreal

private lemma cost_bounds {k D M H : ℕ} (e : Fin k → Fin 3) (a : Fin k → ℕ)
    (hM : ∀ i, a i ≤ M) (hd : D = H + ∑ i, a i) :
    let L := (D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)
    (H : ℤ) ≤ L ∧ L ≤ (H : ℤ) + 2 * M * (univ.filter (fun i => (e i).val ≠ 1)).card := by
  intro L
  let s := univ.filter (fun i => (e i).val ≠ 1)
  have he : L = (H : ℤ) + 2 * ∑ i ∈ s, (a i : ℤ) := by
    unfold L s
    rw [hd, Nat.cast_add, Nat.cast_sum, add_sub_assoc, ← sum_sub_distrib, sum_filter, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases h : (e i).val = 1 <;> simp [h]; ring
  rw [he]
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have hsum : (∑ i ∈ s, (a i : ℤ)) ≤ (s.card : ℤ) * M := by
    simpa using (sum_le_sum (s := s) (fun i _ => (Int.ofNat_le.mpr (hM i))))
  apply add_le_add_right
  change 2 * _ ≤ 2 * (M:ℤ) * s.card
  linarith

private lemma decay {H M r s : ℕ} (hr : 1 ≤ r) (hs : r ≤ s) :
    H + 2*M*s ≤ (H + 2*M*r) * 2^(s-r) := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    rw [show s+1-r = (s-r)+1 by omega, pow_succ, ← mul_assoc]
    have := Nat.mul_le_mul_left (2*M) (hr.trans hs)
    nlinarith

/-- If every odd signed relation in the dilated speeds has at least r
terms, then a failure of loneliness forces exponentially many relations.
Both choices of overall sign are counted. -/
theorem count_bound {k q D H M r : ℕ} (w b a : Fin k → ℕ)
    (ha : ∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (q+1)^2)
    (hM : ∀ i, a i ≤ M) (hd : D = H + ∑ i, a i)
    (hbad : ∀ t : ℝ, 0 ≤ t → ∃ i, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 <
      1 / ((q+1 : ℕ) : ℝ))
    (hr : 1 ≤ r)
    (hshort : ∀ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 →
      Odd (univ.filter (fun i => (e i).val ≠ 1)).card → r ≤ (univ.filter (fun i => (e i).val ≠ 1)).card) :
    H * 2^r ≤ (univ.filter (fun e : Fin k → Fin 3 =>
      (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
      Odd (univ.filter (fun i => (e i).val ≠ 1)).card)).card * (H+2*M*r) := by
  let R := (univ.filter (fun e : Fin k → Fin 3 =>
      (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
      Odd (univ.filter (fun i => (e i).val ≠ 1)).card))
  let z : Fin k → Fin 3 := fun _ => 1
  let L (e : Fin k → Fin 3) := (D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)
  let f (e : Fin k → Fin 3) := if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 then
    L e * (∏ i, if (e i).val = 1 then (2:ℤ) else -1) else 0
  let P : ℤ := H * 2^r * (2 : ℤ)^k
  let N : ℤ := (H+2*(M:ℤ)*r) * 2^k
  have hpoint (e : Fin k → Fin 3) :
      (if e = z then P else 0) - (if e ∈ R then N else 0) ≤ f e * 2^r := by
    obtain ⟨hlo,hhi⟩ := cost_bounds e a hM hd
    change (H : ℤ) ≤ L e at hlo
    by_cases he : e = z
    · subst e
      have hz : z ∉ R := by simp [R,z]
      rw [if_pos rfl, if_neg hz, sub_zero]
      have hf : f z = L z * 2^k := by simp [f,z]
      rw [hf]
      unfold P
      rw [mul_right_comm (H:ℤ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo (by positivity))
        (by positivity)
    rw [if_neg he, zero_sub]
    by_cases hq : (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
    · unfold f
      rw [if_pos hq, prod_ite (fun _ => (2:ℤ)) (fun _ => -1), prod_const, prod_const]
      let s := (univ.filter (fun i => (e i).val ≠ 1)).card
      let u := (univ.filter (fun i => (e i).val = 1)).card
      have hu : u+s = k := by
        simpa [u,s] using (card_filter_add_card_filter_not (s := univ) (fun i => (e i).val = 1))
      change _ ≤ L e * (2^u * (-1)^s) * 2^r
      rcases Nat.even_or_odd s with h | h
      · rw [h.neg_one_pow]
        have h0 : 0 ≤ L e := le_trans (by positivity) hlo
        have h1 : 0 ≤ N := by unfold N; positivity
        exact le_trans (neg_nonpos.mpr (by split; exact h1; exact le_rfl))
          (by positivity)
      · have hmem : e ∈ R := mem_filter.mpr ⟨mem_univ _, hq, h⟩
        rw [if_pos hmem, h.neg_one_pow, mul_neg_one, mul_neg, neg_mul, neg_le_neg_iff]
        have hs : r ≤ s := hshort e hq h
        have hx : L e ≤ ((H:ℤ)+2*M*r) * 2^(s-r) := by
          exact hhi.trans (by exact_mod_cast decay (H := H) (M := M) hr hs)
        calc
          _ ≤ (((H:ℤ)+2*M*r) * 2^(s-r)) * 2^u * 2^r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by positivity)) (by positivity)
          _ = N := by
            unfold N
            rw [mul_assoc _ (2^u), mul_assoc, ← pow_add, ← pow_add, show s-r+(u+r)=k by omega]
    · have hnot : e ∉ R := fun h => hq (mem_filter.mp h).2.1
      simp only [f,if_neg hq,if_neg hnot,neg_zero,zero_mul,le_refl]
  have hsum := sum_le_sum (s := univ) (fun e _ => hpoint e)
  rw [sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_filter, sum_const,
    nsmul_eq_mul, ← sum_mul] at hsum
  have hu : (∑ e, f e) ≤ 0 := relation_bound w b a ha hbad
  have ht := hsum.trans (mul_nonpos_of_nonpos_of_nonneg hu (by positivity))
  rw [sub_nonpos, filter_mem_eq_inter, univ_inter] at ht
  change (H:ℤ) * 2^r * 2^k ≤ R.card * (((H:ℤ)+2*M*r) * 2^k) at ht
  rw [← mul_assoc] at ht
  have ht' := le_of_mul_le_mul_right ht (by positivity)
  exact_mod_cast ht'

/-- If the sum of the squared multipliers plus their largest square
is small enough, some odd signed relation is compulsory. The target
denominator q+1 need not coincide with the number of runners. -/
theorem scaled_odd {k q m : ℕ} (w b : Fin k → ℕ)
    (hm : ∀ i, b i ≤ m)
    (hb : 10 * (m^2 + ∑ i, (b i)^2) < (q+1)^2)
    (hbad : ∀ t : ℝ, 0 ≤ t → ∃ i, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 <
      1 / ((q+1 : ℕ) : ℝ)) :
    ∃ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
      Odd (univ.filter (fun i => (e i).val ≠ 1)).card := by
  let a := fun i => 10 * (b i)^2
  let M := 10 * m^2
  let D := (q+1)^2 - M
  let H := D - ∑ i, a i
  have hM : ∀ i, a i ≤ M := fun i => Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (hm i) 2)
  have hd : M + ∑ i, a i < (q+1)^2 := by
    unfold M a
    rw [← mul_sum, ← Nat.left_distrib]
    exact hb
  have ha (i : Fin k) : 10 * (b i)^2 * (D+a i) ≤ a i * (q+1)^2 := by
    apply Nat.mul_le_mul_left
    have := hM i
    unfold D
    omega
  have hD : D = H + ∑ i, a i := by unfold H D; omega
  have hpos : 0 < H := by unfold H D; omega
  have hi := count_bound w b a ha hM hD hbad (r := 1) le_rfl
    (fun e _ h => by obtain ⟨v,hv⟩ := h; omega)
  by_contra! he
  have hem : (univ.filter (fun e : Fin k → Fin 3 =>
      (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
      Odd (univ.filter (fun i => (e i).val ≠ 1)).card)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e h
    obtain ⟨_,hv,ho⟩ := mem_filter.mp h
    exact he e hv ho
  rw [hem,card_empty,zero_mul] at hi
  omega

/-- Odd-relation-free speeds attain a square-root scale of separation. -/
theorem separation {k q : ℕ} (w : Fin k → ℕ)
    (h : 10 * (k+1) < (q+1)^2)
    (hn : ∀ e : Fin k → Fin 3,
      (∑ i, (((e i).val : ℤ) - 1) * (w i : ℤ)) = 0 →
      Even (univ.filter (fun i => (e i).val ≠ 1)).card) :
    ∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((q+1 : ℕ) : ℝ) := by
  by_contra! bad
  obtain ⟨e,he,ho⟩ := scaled_odd w (fun _ => 1) (m := 1) (fun _ => le_rfl)
    (by simpa [add_comm] using h) bad
  exact Nat.not_even_iff_odd.mpr ho (hn e (by simpa using he))

/-- All endpoints can be checked in the naturals. For a successful t
move left to the latest left endpoint of the k current safe intervals. -/
theorem endpoints {k : ℕ} (hk : 0 < k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) :
    (∃ t : ℝ, t ≥ 0 ∧ ∀ i : Fin k,
      dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((k+1 : ℕ) : ℝ)) ↔
    ∃ i : Fin k, ∃ p : ℕ, p < w i ∧ ∀ j : Fin k, ∃ z : ℕ, z < w j ∧
      ((k+1)*z+1) * w i ≤ ((k+1)*p+1) * w j ∧
      ((k+1)*p+1) * w j + w i ≤ ((k+1)*(z+1)) * w i := by
  let D : ℝ := ↑(k+1 : ℕ)
  have hD : 0 < D := by unfold D; positivity
  have hp (i : Fin k) : 0 < (w i : ℝ) := by exact_mod_cast hw i
  constructor
  · rintro ⟨t,_,ht⟩
    let u := Int.fract t
    let z (i : Fin k) := ⌊u * w i⌋.toNat
    have hZ (i : Fin k) : (z i : ℤ) = ⌊u * w i⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) (hp i).le))
    have hz (i : Fin k) : z i < w i := by
      have h := mul_lt_of_lt_one_left (hp i) (Int.fract_lt_one t)
      have he : (z i : ℤ) < (w i : ℤ) := by
        rw [hZ, Int.floor_lt, Int.cast_natCast]
        exact h
      exact_mod_cast he
    have H (i : Fin k) : (D*z i+1) ≤ u*(D*w i) ∧
        u*(D*w i) + 1 ≤ D*((z i : ℝ)+1) := by
      have hf : Int.fract (t * w i) = u*w i - z i := by
        rw [show t * (w i : ℝ) = u*w i + ((⌊t⌋ * (w i : ℤ) : ℤ) : ℝ) by
          unfold u Int.fract; push_cast; ring, Int.fract_add_intCast]
        unfold Int.fract
        rw [← hZ, Int.cast_natCast]
      have h := ht i
      rw [ge_iff_le, dist_zero_right, UnitAddCircle.norm_eq, abs_sub_round_eq_min,
        hf, le_min_iff, div_le_iff₀ hD, div_le_iff₀ hD] at h
      constructor <;> linarith
    let L (i : Fin k) := (D*z i+1)/(D*w i)
    obtain ⟨i,_,hi⟩ := univ.exists_max_image L ⟨⟨0,hk⟩,mem_univ _⟩
    refine ⟨i,z i,hz i,fun j => ⟨z j,hz j,?_,?_⟩⟩
    · have h := (div_le_div_iff₀ (mul_pos hD (hp j)) (mul_pos hD (hp i))).mp (hi j (mem_univ _))
      have h' : (D*z j+1)*w i ≤ (D*z i+1)*w j := by
        apply le_of_mul_le_mul_left _ hD
        linarith only [h]
      unfold D at h'
      exact_mod_cast h'
    · have hj := mul_le_mul_of_nonneg_right (H j).2 (hp i).le
      have hi' := mul_le_mul_of_nonneg_right (H i).1 (hp j).le
      have h' : (D*z i+1)*w j+w i ≤ D*((z j : ℝ)+1)*w i := by linarith only [hj,hi']
      unfold D at h'
      exact_mod_cast h'
  · rintro ⟨i,p,_,hh⟩
    have hi := hp i
    refine ⟨(D*p+1)/(D*w i), by positivity, fun j => ?_⟩
    obtain ⟨z,_,h₁,h₂⟩ := hh j
    have ha : (D*z+1)*w i ≤ (D*p+1)*w j := by unfold D; exact_mod_cast h₁
    have hb : (D*p+1)*w j + w i ≤ D*((z : ℝ)+1)*w i := by unfold D; exact_mod_cast h₂
    let x := (D*p+1)/(D*w i)*w j
    have h₃ : 1 / D ≤ x-z := by
      unfold x
      field_simp
      linarith
    have h₄ : 1 / D ≤ (z:ℝ)+1-x := by
      unfold x
      field_simp
      linarith
    change 1 / D ≤ dist (x : UnitAddCircle) 0
    rw [dist_zero_right, UnitAddCircle.norm_eq]
    rcases le_or_gt (round x) (z:ℤ) with hr|hr
    · have ht : (round x : ℝ) ≤ z := by exact_mod_cast hr
      exact le_trans (by linarith) (le_abs_self _)
    · have ht : (z:ℝ)+1 ≤ round x := by exact_mod_cast Int.add_one_le_iff.mpr hr
      exact le_trans (by linarith) (neg_le_abs _)

/-- Finite test when a speed is the sum of two different smaller speeds. -/
def H1 : Prop := ∀ k : ℕ, 10 ≤ k → ∀ w : Fin k → ℕ,
    (∀ i, 0 < w i) → StrictMono w →
    univ.gcd w = 1 → (∀ i : Fin k, (univ.erase i).gcd w = 1) →
    (∃ i, (k+1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k-1) * w j < 2*k*w i) →
    (∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    (∃ i j l : Fin k, i < j ∧ j < l ∧ w i + w j = w l) →
    (∀ (b a : Fin k → ℕ) (D : ℕ), D ≤ (k+1)^(2*k) →
      (∀ i, 1 ≤ b i) → (∑ i, a i) < D →
      (∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (k+1)^2) →
      (∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
        then ((D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)) *
          (∏ i, if (e i).val = 1 then (2 : ℤ) else -1) else 0) ≤ 0 ∧
      (∀ M r : ℕ, M < D → (∀ i, a i ≤ M) → 1 ≤ r → r ≤ k+1 →
        (∀ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 →
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card → r ≤ (univ.filter (fun i => (e i).val ≠ 1)).card) →
        (D - ∑ i, a i) * 2^r ≤ (univ.filter (fun e : Fin k → Fin 3 =>
          (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card)).card *
          ((D - ∑ i, a i) + 2*M*r))) →
    ∃ i : Fin k, ∃ p : ℕ, p < w i ∧ ∀ j : Fin k, ∃ z : ℕ, z < w j ∧
      ((k+1)*z+1) * w i ≤ ((k+1)*p+1) * w j ∧
      ((k+1)*p+1) * w j + w i ≤ ((k+1)*(z+1)) * w i

/-- Finite test in the absence of such a triple. -/
def H2 : Prop := ∀ k : ℕ, 10 ≤ k → ∀ w : Fin k → ℕ,
    (∀ i, 0 < w i) → StrictMono w →
    univ.gcd w = 1 → (∀ i : Fin k, (univ.erase i).gcd w = 1) →
    (∃ i, (k+1) ∣ w i) →
    (∃ i j : Fin k, i.val + 1 = j.val ∧ j.val + 1 < k ∧ (k-1) * w j < 2*k*w i) →
    (∑ S ∈ (univ : Finset (Fin k)).powerset.erase ∅, S.gcd w) ≤
      (Nat.choose (k + 1) 2) ^ (k - 1) →
    (¬ ∃ i j l : Fin k, i < j ∧ j < l ∧ w i + w j = w l) →
    (∀ (b a : Fin k → ℕ) (D : ℕ), D ≤ (k+1)^(2*k) →
      (∀ i, 1 ≤ b i) → (∑ i, a i) < D →
      (∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (k+1)^2) →
      (∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
        then ((D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)) *
          (∏ i, if (e i).val = 1 then (2 : ℤ) else -1) else 0) ≤ 0 ∧
      (∀ M r : ℕ, M < D → (∀ i, a i ≤ M) → 1 ≤ r → r ≤ k+1 →
        (∀ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 →
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card → r ≤ (univ.filter (fun i => (e i).val ≠ 1)).card) →
        (D - ∑ i, a i) * 2^r ≤ (univ.filter (fun e : Fin k → Fin 3 =>
          (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card)).card *
          ((D - ∑ i, a i) + 2*M*r))) →
    ∃ i : Fin k, ∃ p : ℕ, p < w i ∧ ∀ j : Fin k, ∃ z : ℕ, z < w j ∧
      ((k+1)*z+1) * w i ≤ ((k+1)*p+1) * w j ∧
      ((k+1)*p+1) * w j + w i ≤ ((k+1)*(z+1)) * w i

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2.H3 := by
  intro h₁ h₂ k hk w hw hmono hg hg' hm hgap hsum
  by_contra! hbad
  have hguard : (∀ (b a : Fin k → ℕ) (D : ℕ), D ≤ (k+1)^(2*k) →
      (∀ i, 1 ≤ b i) → (∑ i, a i) < D →
      (∀ i, 10 * (b i)^2 * (D+a i) ≤ a i * (k+1)^2) →
      (∑ e : Fin k → Fin 3, if (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0
        then ((D : ℤ) - ∑ i, (a i : ℤ) * (if (e i).val = 1 then 1 else -1)) *
          (∏ i, if (e i).val = 1 then (2 : ℤ) else -1) else 0) ≤ 0 ∧
      (∀ M r : ℕ, M < D → (∀ i, a i ≤ M) → 1 ≤ r → r ≤ k+1 →
        (∀ e : Fin k → Fin 3, (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 →
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card → r ≤ (univ.filter (fun i => (e i).val ≠ 1)).card) →
        (D - ∑ i, a i) * 2^r ≤ (univ.filter (fun e : Fin k → Fin 3 =>
          (∑ i, (((e i).val : ℤ) - 1) * ((b i * w i : ℕ) : ℤ)) = 0 ∧
          Odd (univ.filter (fun i => (e i).val ≠ 1)).card)).card *
          ((D - ∑ i, a i) + 2*M*r))) := by
    intro b a D _ _ hd ha
    refine ⟨relation_bound w b a ha hbad, ?_⟩
    intro M r _ hM hr _ hs
    exact count_bound w b a ha hM (Nat.sub_add_cancel hd.le).symm hbad hr hs
  have hep := endpoints (show 0 < k by omega) w hw
  have he : ∃ i : Fin k, ∃ p : ℕ, p < w i ∧ ∀ j : Fin k, ∃ z : ℕ, z < w j ∧
      ((k+1)*z+1) * w i ≤ ((k+1)*p+1) * w j ∧
      ((k+1)*p+1) * w j + w i ≤ ((k+1)*(z+1)) * w i := by
    by_cases htr : ∃ i j l : Fin k, i < j ∧ j < l ∧ w i + w j = w l
    · exact h₁ k hk w hw hmono hg hg' hm hgap hsum htr hguard
    · exact h₂ k hk w hw hmono hg hg' hm hgap hsum htr hguard
  obtain ⟨t,ht,hall⟩ := hep.mpr he
  obtain ⟨i,hi⟩ := hbad t ht
  exact hi.not_ge (hall i)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R2
