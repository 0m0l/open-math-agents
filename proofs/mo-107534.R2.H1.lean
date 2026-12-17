import OMAReductions.R_mo_107534_R2

/-!
Proof of the lower positive strip in the power-sum ratio reduction R2.
The argument proves the stronger statement for every n >= 1 and every x <= 1.
It combines exact product-put certificates for adjacent half-endpoint grids,
a finite-support convex-order comparison, and an integral representation of log².
All finite certificates are checked by Lean's kernel using exact integer arithmetic.
Credit: @matteson.
-/
open Lean.Grind.CommRing (Expr Context Poly)

open MeasureTheory Set Finset
namespace PowerSumPut

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma hasDerivAt_exp_log (p a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun a : ℝ => Real.exp (p*Real.log a))
      (p*Real.exp ((p-1)*Real.log a)) a := by
  have h := ((Real.hasDerivAt_log ha.ne').const_mul p).exp
  convert h using 1
  rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log ha]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma primitive_deriv (p m a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun a : ℝ => p*(a-m)*Real.exp ((p-1)*Real.log a)-Real.exp (p*Real.log a))
      ((a-m)*(p*(p-1)*Real.exp ((p-2)*Real.log a))) a := by
  have h := (((hasDerivAt_id a).sub_const m).const_mul p).mul (hasDerivAt_exp_log (p-1) a ha)
  have h := h.sub (hasDerivAt_exp_log p a ha)
  convert h using 1 <;> try rfl
  simp only [id_eq]
  have he : p-1-1=p-2 := by ring
  rw [he]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma integral_kernel (p m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    (∫ a in m..M,(a-m)*(p*(p-1)*Real.exp ((p-2)*Real.log a))) =
      Real.exp (p*Real.log m)-Real.exp (p*Real.log M)-
        p*(m-M)*Real.exp ((p-1)*Real.log M) := by
  have hc : ContinuousOn (fun a : ℝ => (a-m)*(p*(p-1)*Real.exp ((p-2)*Real.log a))) (Icc m M) := by
    intro a ha
    have ha0 : 0 < a := hm.trans_le ha.1
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hderiv (a : ℝ) (ha : a ∈ uIcc m M) := primitive_deriv p m a
    (hm.trans_le (show a ∈ Icc m M by simpa only [uIcc_of_le hmM] using ha).1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hc.intervalIntegrable_of_Icc hmM)
  simp only [sub_self,mul_zero,zero_mul,zero_sub] at h
  convert h using 1; ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma hinge_continuous (p m e M : ℝ) (he : 0 < e) :
    ContinuousOn (fun a : ℝ => max (a-m) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a))) (Icc e M) := by
  intro a ha
  have ha0 : 0 < a := he.trans_le ha.1
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch := positivity)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma exp_log_representation (p e m M : ℝ) (he : 0 < e) (hem : e ≤ m) (hmM : m ≤ M) :
    Real.exp (p*Real.log m) = Real.exp (p*Real.log M)+
      p*(m-M)*Real.exp ((p-1)*Real.log M)+
      ∫ a in e..M,max (a-m) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a)) := by
  have hm0 := he.trans_le hem
  have hI := (hinge_continuous p m e M he).intervalIntegrable_of_Icc (μ := volume) (hem.trans hmM)
  have hIe : IntervalIntegrable (fun a : ℝ => max (a-m) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a))) volume e m := by
    apply hI.mono_set
    simp only [uIcc_of_le hem,uIcc_of_le (hem.trans hmM)]
    exact Icc_subset_Icc_right hmM
  have hIm : IntervalIntegrable (fun a : ℝ => max (a-m) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a))) volume m M := by
    apply hI.mono_set
    simp only [uIcc_of_le hmM,uIcc_of_le (hem.trans hmM)]
    exact Icc_subset_Icc_left hem
  have hleft : (∫ a in e..m,max (a-m) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a)))=0 := by
    trans ∫ a in e..m,(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro a ha
      have ha' : a ∈ Icc e m := by simpa only [uIcc_of_le hem] using ha
      dsimp only
      rw [max_eq_right (sub_nonpos.mpr ha'.2)]
      ring
    · simp
  have hright : (∫ a in m..M,max (a-m) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a))) =
      Real.exp (p*Real.log m)-Real.exp (p*Real.log M)-
        p*(m-M)*Real.exp ((p-1)*Real.log M) := by
    rw [← integral_kernel p m M hm0 hmM]
    apply intervalIntegral.integral_congr
    intro a ha
    have ha' : a ∈ Icc m M := by simpa only [uIcc_of_le hmM] using ha
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr ha'.1)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIe hIm
  rw [hleft,hright] at hsplit
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma exp_log_nonneg_of_puts {ι : Type*} (s : Finset ι) (d b : ι → ℝ)
    (p e M : ℝ) (hp : p ≤ 0) (he : 0 < e) (heM : e ≤ M)
    (hb : ∀ i ∈ s, e ≤ b i ∧ b i ≤ M)
    (hd : 0 ≤ ∑ i ∈ s,d i)
    (hput : ∀ a ∈ Icc e M, 0 ≤ ∑ i ∈ s,d i*max (a-b i) 0) :
    0 ≤ ∑ i ∈ s,d i*Real.exp (p*Real.log (b i)) := by
  have hkernel : ∀ a : ℝ, 0 ≤ p*(p-1)*Real.exp ((p-2)*Real.log a) := by
    intro a
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hp (by linarith)) (Real.exp_nonneg _)
  have hint (i : ι) (hi : i ∈ s) : IntervalIntegrable
      (fun a : ℝ => d i*(max (a-b i) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a)))) volume e M :=
    ((hinge_continuous p (b i) e M he).const_mul (d i)).intervalIntegrable_of_Icc heM
  have hsum : (∑ i ∈ s,d i*Real.exp (p*Real.log (b i))) =
      (∑ i ∈ s,d i)*Real.exp (p*Real.log M)+
      (-p*Real.exp ((p-1)*Real.log M))*(∑ i ∈ s,d i*(M-b i))+
      ∫ a in e..M,(∑ i ∈ s,d i*max (a-b i) 0)*(p*(p-1)*Real.exp ((p-2)*Real.log a)) := by
    calc
      _ = ∑ i ∈ s,(d i*Real.exp (p*Real.log M)+
          d i*(p*(b i-M)*Real.exp ((p-1)*Real.log M))+
          ∫ a in e..M,d i*(max (a-b i) 0*(p*(p-1)*Real.exp ((p-2)*Real.log a)))) := by
        apply sum_congr rfl
        intro i hi
        rw [exp_log_representation p e (b i) M he (hb i hi).1 (hb i hi).2,
          mul_add,mul_add,intervalIntegral.integral_const_mul]
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,← sum_mul,
          ← intervalIntegral.integral_finsetSum hint]
        congr 1
        · rw [mul_sum]
          congr 1
          apply sum_congr rfl
          intro i hi
          ring
        · apply intervalIntegral.integral_congr
          intro a ha
          dsimp only
          rw [sum_mul]
          apply sum_congr rfl
          intro i hi
          ring
  rw [hsum]
  apply add_nonneg
  · apply add_nonneg
    · exact mul_nonneg hd (Real.exp_nonneg _)
    · apply mul_nonneg
      · exact mul_nonneg (neg_nonneg.mpr hp) (Real.exp_nonneg _)
      · have h := hput M ⟨heM,le_rfl⟩
        have heq : (∑ i ∈ s,d i*max (M-b i) 0) = ∑ i ∈ s,d i*(M-b i) := by
          apply sum_congr rfl
          intro i hi
          rw [max_eq_left (sub_nonneg.mpr (hb i hi).2)]
        exact heq ▸ h
  · apply intervalIntegral.integral_nonneg heM
    intro a ha
    exact mul_nonneg (hput a ha) (hkernel a)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma exp_nonneg_of_weighted_puts {ι : Type*} (s : Finset ι) (c b : ι → ℝ)
    (x e M : ℝ) (hx : x≤1) (he : 0<e) (heM : e≤M)
    (hb : ∀ i ∈ s,e≤b i ∧ b i≤M)
    (htotal : 0≤∑ i ∈ s,c i*b i)
    (hput : ∀ a ∈ Icc e M,0≤∑ i ∈ s,(c i*b i)*max (a-b i) 0) :
    0≤∑ i ∈ s,c i*Real.exp (x*Real.log (b i)) := by
  have h := exp_log_nonneg_of_puts s (fun i => c i*b i) b (x-1) e M
    (by linarith) he heM hb htotal hput
  have heq : (∑ i ∈ s,(c i*b i)*Real.exp ((x-1)*Real.log (b i))) =
      ∑ i ∈ s,c i*Real.exp (x*Real.log (b i)) := by
    apply sum_congr rfl
    intro i hi
    have hb0 := he.trans_le (hb i hi).1
    have hpow : b i*Real.exp ((x-1)*Real.log (b i))=Real.exp (x*Real.log (b i)) := by
      calc
        b i*Real.exp ((x-1)*Real.log (b i)) =
            Real.exp (Real.log (b i))*Real.exp ((x-1)*Real.log (b i)) := by rw [Real.exp_log hb0]
        _ = Real.exp (x*Real.log (b i)) := by
          rw [← Real.exp_add]
          congr 1
          ring
    rw [mul_assoc,hpow]
  exact heq ▸ h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma cross_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (A f : ι→ℝ) (B g : κ→ℝ) :
    (∑ i ∈ s, ∑ j ∈ t, A i*B j*(g j-f i)) =
      (∑ i ∈ s,A i)*(∑ j ∈ t,B j*g j)-
        (∑ j ∈ t,B j)*(∑ i ∈ s,A i*f i) := by
  simp only [mul_sub,sum_sub_distrib]
  congr 1
  · simp_rw [mul_assoc,← mul_sum]
    rw [← sum_mul]
  · have he : (∑ i ∈ s,∑ j ∈ t,A i*B j*f i) =
        ∑ i ∈ s,∑ j ∈ t,B j*(A i*f i) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      ring
    rw [he]
    simp_rw [← sum_mul]
    rw [← mul_sum]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma product_exp_comparison {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u B f : ι→ℝ) (v C g : κ→ℝ) (x e M : ℝ) (hx : x≤1)
    (hB : ∀ i∈s,0<B i) (hC : ∀ j∈t,0<C j)
    (he : 0<e) (heM : e≤M)
    (hb : ∀ i∈s,∀ j∈t,e≤B i*C j ∧ B i*C j≤M)
    (htotal : 0≤∑ i∈s,∑ j∈t,(u i*v j*(g j-f i))*(B i*C j))
    (hput : ∀ a∈Icc e M,0≤∑ i∈s,∑ j∈t,
      ((u i*v j*(g j-f i))*(B i*C j))*max (a-B i*C j) 0) :
    0≤(∑ i∈s,u i*Real.exp (x*Real.log (B i)))*
        (∑ j∈t,(v j*Real.exp (x*Real.log (C j)))*g j)-
      (∑ j∈t,v j*Real.exp (x*Real.log (C j)))*
        (∑ i∈s,(u i*Real.exp (x*Real.log (B i)))*f i) := by
  classical
  have hbound : ∀ z∈s×ˢt,e≤B z.1*C z.2 ∧ B z.1*C z.2≤M := by
    intro z hz
    exact hb z.1 (mem_product.mp hz).1 z.2 (mem_product.mp hz).2
  have ht' : 0≤∑ z∈s×ˢt,(u z.1*v z.2*(g z.2-f z.1))*(B z.1*C z.2) := by
    simpa only [sum_product] using htotal
  have hp' : ∀ a∈Icc e M,0≤∑ z∈s×ˢt,
      ((u z.1*v z.2*(g z.2-f z.1))*(B z.1*C z.2))*max (a-B z.1*C z.2) 0 := by
    intro a ha
    simpa only [sum_product] using hput a ha
  have h := exp_nonneg_of_weighted_puts (s×ˢt)
    (fun z => u z.1*v z.2*(g z.2-f z.1)) (fun z => B z.1*C z.2)
    x e M hx he heM hbound ht' hp'
  have heq : (∑ z∈s×ˢt,(u z.1*v z.2*(g z.2-f z.1))*
      Real.exp (x*Real.log (B z.1*C z.2))) =
      (∑ i∈s,u i*Real.exp (x*Real.log (B i)))*
        (∑ j∈t,(v j*Real.exp (x*Real.log (C j)))*g j)-
      (∑ j∈t,v j*Real.exp (x*Real.log (C j)))*
        (∑ i∈s,(u i*Real.exp (x*Real.log (B i)))*f i) := by
    rw [sum_product,← cross_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [Real.log_mul (hB i hi).ne' (hC j hj).ne',mul_add,Real.exp_add]
    ring
  exact heq ▸ h
end PowerSumPut
namespace PowerSumOne
open Finset Set

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma sum_polynomial (m : ℕ) (y : ℝ) :
    ∑ k ∈ Icc 1 m, (k:ℝ)*(y-k)^2 =
      (m:ℝ)*(m+1)*(6*y^2-4*y*(2*m+1)+3*m*(m+1))/12 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),ih]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma hasDerivAt_polynomial_ratio (m : ℝ) (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => m*(m+1)*(6*y^2-4*y*(2*m+1)+3*m*(m+1))/12/y^4)
      (m*(m+1)*(y-m)*(m+1-y)/y^5) y := by
  have h := (((((hasDerivAt_id y).pow 2).const_mul 6).sub
    ((hasDerivAt_id y).mul_const (4*(2*m+1)))).add_const (3*m*(m+1)))
  have h := ((h.const_mul (m*(m+1))).div_const 12).div ((hasDerivAt_id y).pow 4) (pow_ne_zero 4 hy)
  simp only [Pi.sub_apply,Pi.pow_apply,id_eq] at h
  convert h using 1 <;> try rfl
  · funext z
    simp only [Pi.div_apply,Pi.pow_apply,id_eq]
    ring
  · norm_num only [Nat.cast_ofNat,Nat.reduceSub] 
    field_simp [hy]
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma polynomial_ratio_monotone (m : ℕ) (hm : 1 ≤ m) :
    MonotoneOn (fun y : ℝ =>
      (∑ k ∈ Icc 1 m, (k:ℝ)*(y-k)^2)/y^4) (Set.Icc (m:ℝ) (m+1)) := by
  simp_rw [sum_polynomial]
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (m:ℝ) (m+1))
    (f' := fun y => (m:ℝ)*(m+1)*(y-m)*(m+1-y)/y^5)
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (hm0.trans_le hy.1)
    exact (hasDerivAt_polynomial_ratio m y hy0).continuousAt.continuousWithinAt
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt (hm0.trans_le (interior_subset hy).1)
    exact (hasDerivAt_polynomial_ratio m y hy0).hasDerivWithinAt
  · intro y hy
    have h := interior_subset hy
    have hylo : (m:ℝ) ≤ y := h.1
    have hyhi : y ≤ (m:ℝ)+1 := h.2
    have hy0 : 0 ≤ y := hm0.le.trans h.1
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (by positivity)) (by linarith)) (by linarith)) (pow_nonneg hy0 5)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncated_eq_polynomial (m : ℕ) (y : ℝ) (hy : (m:ℝ) ≤ y) :
    (∑ k ∈ Icc 1 m, (k:ℝ)*(max (y-k) 0)^2) =
      ∑ k ∈ Icc 1 m, (k:ℝ)*(y-k)^2 := by
  apply sum_congr rfl
  intro k hk
  have hkm : (k:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  rw [max_eq_left (by linarith)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncated_succ_eq (m : ℕ) (y : ℝ) (hy : y ≤ (m:ℝ)+1) :
    (∑ k ∈ Icc 1 (m+1), (k:ℝ)*(max (y-k) 0)^2) =
      ∑ k ∈ Icc 1 m, (k:ℝ)*(max (y-k) 0)^2 := by
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1)]
  push_cast
  rw [max_eq_right (by linarith)]
  simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncated_ratio_monotone (m : ℕ) :
    MonotoneOn (fun y : ℝ =>
      (∑ k ∈ Icc 1 m, (k:ℝ)*(max (y-k) 0)^2)/y^4)
      (Set.Ioc 0 ((m:ℝ)+1)) := by
  induction m with
  | zero => intro a ha b hb hab; simp
  | succ m ih =>
    have hm0 : (0:ℝ) < m+1 := by positivity
    have hleft : MonotoneOn (fun y : ℝ =>
        (∑ k ∈ Icc 1 (m+1), (k:ℝ)*(max (y-k) 0)^2)/y^4)
        (Set.Ioc 0 ((m:ℝ)+1)) := by
      intro a ha b hb hab
      dsimp only
      rw [truncated_succ_eq m a ha.2,truncated_succ_eq m b hb.2]
      exact ih ha hb hab
    have hright : MonotoneOn (fun y : ℝ =>
        (∑ k ∈ Icc 1 (m+1), (k:ℝ)*(max (y-k) 0)^2)/y^4)
        (Set.Icc ((m:ℝ)+1) ((m:ℝ)+2)) := by
      intro a ha b hb hab
      dsimp only
      rw [truncated_eq_polynomial (m+1) a (by simpa using ha.1),
        truncated_eq_polynomial (m+1) b (by simpa using hb.1)]
      apply polynomial_ratio_monotone (m+1) (by omega) ?_ ?_ hab
      · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using ha
      · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hb
    have hu := hleft.union_right hright
      (show IsGreatest (Set.Ioc (0:ℝ) (m+1)) (m+1) from ⟨⟨hm0,le_rfl⟩,fun _ h => h.2⟩)
      (show IsLeast (Set.Icc ((m:ℝ)+1) (m+2)) (m+1) from ⟨⟨le_rfl,by linarith⟩,fun _ h => h.1⟩)
    intro a ha b hb hab
    apply hu ?_ ?_ hab
    · by_cases h : a ≤ (m:ℝ)+1
      · exact Or.inl ⟨ha.1,h⟩
      · exact Or.inr ⟨by linarith,by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using ha.2⟩
    · by_cases h : b ≤ (m:ℝ)+1
      · exact Or.inl ⟨hb.1,h⟩
      · exact Or.inr ⟨by linarith,by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hb.2⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncated_sum_stable (n m : ℕ) (hnm : n ≤ m) (y : ℝ) (hy : y ≤ n) :
    (∑ k ∈ Icc 1 m, (k:ℝ)*(max (y-k) 0)^2) =
      ∑ k ∈ Icc 1 n, (k:ℝ)*(max (y-k) 0)^2 := by
  symm
  apply sum_subset (Icc_subset_Icc_right hnm)
  intro k hk hkn
  have hkn' : n < k := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    simp only [Finset.mem_Icc,not_and] at hkn
    exact Nat.lt_of_not_ge (hkn hk1)
  have hknR : (n:ℝ) < k := by exact_mod_cast hkn'
  rw [max_eq_right (by linarith)]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_truncated_sum (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    (∑ k ∈ Icc 1 n, (k:ℝ)*(max (a-(k:ℝ)/n) 0)^2)/(n:ℝ)^2 =
      a^4*((∑ k ∈ Icc 1 m, (k:ℝ)*(max (a*n-k) 0)^2)/(a*n)^4) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rw [truncated_sum_stable n m hnm (a*n) (by nlinarith)]
  have hs : (∑ k ∈ Icc 1 n, (k:ℝ)*(max (a*n-k) 0)^2) =
      (n:ℝ)^2*(∑ k ∈ Icc 1 n, (k:ℝ)*(max (a-(k:ℝ)/n) 0)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    have he : a*n-k=(a-(k:ℝ)/n)*n := by field_simp
    have hm : max ((a-(k:ℝ)/n)*n) 0 = max (a-(k:ℝ)/n) 0*n := by
      simpa only [zero_mul] using (max_mul_of_nonneg (a-(k:ℝ)/n) 0 hn0.le).symm
    rw [he,hm]
    ring
  rw [hs]
  field_simp [ha0.ne',hn0.ne']

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma linear_quadratic_hinge_step (n : ℕ) (hn : 1 ≤ n)
    (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∑ k ∈ Icc 1 n, (k:ℝ)*(max (a-(k:ℝ)/n) 0)^2)/(n:ℝ)^2 ≤
      (∑ k ∈ Icc 1 (n+1), (k:ℝ)*(max (a-(k:ℝ)/(n+1)) 0)^2)/((n:ℝ)+1)^2 := by
  by_cases ha : a=0
  · subst a
    have hs : ∀ m : ℕ, (∑ k ∈ Icc 1 m, (k:ℝ)*(max (0-(k:ℝ)/m) 0)^2)=0 := by
      intro m
      apply sum_eq_zero
      intro k hk
      rw [max_eq_right (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m)])]
      ring
    simp only [hs,zero_div]
    positivity
  · have ha : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    rw [normalized_truncated_sum n (n+1) hn (by omega) a ha ha1]
    have hnew := normalized_truncated_sum (n+1) (n+1) (by omega) (by omega) a ha ha1
    norm_num only [Nat.cast_add,Nat.cast_one] at hnew
    rw [hnew]
    apply mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha0 4)
    apply truncated_ratio_monotone (n+1)
    · constructor
      · positivity
      · push_cast
        nlinarith
    · constructor
      · positivity
      · push_cast
        nlinarith
    · nlinarith

end PowerSumOne
open MeasureTheory Set Finset
namespace HingeLog
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def kernel (a : ℝ) := (3-2*Real.log a)/a^3
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def primitive (t a : ℝ) :=
  3*Real.log a-(Real.log a)^2-2*t*(2*Real.log a-1)/a+t^2*(Real.log a-1)/a^2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma primitive_deriv (t a : ℝ) (ha : 0 < a) :
    HasDerivAt (primitive t) ((a-t)^2*kernel a) a := by
  have hl := Real.hasDerivAt_log ha.ne'
  have h1 := (hl.const_mul 3).sub (hl.pow 2)
  have h2 := (((hl.const_mul 2).sub_const 1).const_mul (2*t)).div (hasDerivAt_id a) ha.ne'
  have h3 := ((hl.sub_const 1).const_mul (t^2)).div ((hasDerivAt_id a).pow 2) (pow_ne_zero _ ha.ne')
  convert (h1.sub h2).add h3 using 1 <;> try rfl
  all_goals simp only [kernel,id_eq,Pi.pow_apply,Nat.cast_ofNat]
  all_goals field_simp [ha.ne']
  all_goals ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma integral_kernel (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (∫ a in t..1,(a-t)^2*kernel a)=(Real.log t)^2-(1-t)^2 := by
  have hcont : ContinuousOn (fun a : ℝ => (a-t)^2*kernel a) (Icc t 1) := by
    intro a ha
    have ha0 : 0 < a := ht.trans_le ha.1
    have hane : a≠0 := ha0.ne'
    apply ContinuousAt.continuousWithinAt
    dsimp [kernel]
    have ha3 : a^3≠0 := pow_ne_zero 3 hane
    fun_prop (disch := assumption)
  have hint := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht1 hcont
  have hderiv (a : ℝ) (ha : a ∈ uIcc t 1) : HasDerivAt (primitive t) ((a-t)^2*kernel a) a := by
    have ha' : a ∈ Icc t 1 := by simpa only [uIcc_of_le ht1] using ha
    exact primitive_deriv t a (ht.trans_le ha'.1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  dsimp [primitive] at h
  norm_num at h
  convert h using 1
  field_simp [ht.ne']
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma hinge_continuous (t e : ℝ) (he : 0 < e) :
    ContinuousOn (fun a : ℝ => (max (a-t) 0)^2*kernel a) (Icc e 1) := by
  intro a ha
  have ha0 : 0 < a := he.trans_le ha.1
  have hane : a ≠ 0 := ha0.ne'
  apply ContinuousAt.continuousWithinAt
  dsimp [kernel]
  have ha3 : a^3 ≠ 0 := pow_ne_zero 3 hane
  fun_prop (disch := assumption)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma log_sq_representation (e t : ℝ) (he : 0 < e) (het : e ≤ t) (ht : t ≤ 1) :
    (Real.log t)^2 = (1-t)^2 + ∫ a in e..1,(max (a-t) 0)^2*kernel a := by
  have ht0 := he.trans_le het
  have hc := hinge_continuous t e he
  have hI : IntervalIntegrable (fun a : ℝ => (max (a-t) 0)^2*kernel a) volume e 1 :=
    hc.intervalIntegrable_of_Icc (het.trans ht)
  have hleft : (∫ a in e..t,(max (a-t) 0)^2*kernel a)=0 := by
    trans ∫ a in e..t,(0:ℝ)
    · apply intervalIntegral.integral_congr
      intro a ha
      have ha' : a ∈ Icc e t := by simpa only [uIcc_of_le het] using ha
      dsimp only
      rw [max_eq_right (sub_nonpos.mpr ha'.2)]
      simp
    · simp
  have hright : (∫ a in t..1,(max (a-t) 0)^2*kernel a)=(Real.log t)^2-(1-t)^2 := by
    rw [← integral_kernel t ht0 ht]
    apply intervalIntegral.integral_congr
    intro a ha
    have ha' : a ∈ Icc t 1 := by simpa only [uIcc_of_le ht] using ha
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr ha'.1)]
  have hIe : IntervalIntegrable (fun a : ℝ => (max (a-t) 0)^2*kernel a) volume e t := by
    apply hI.mono_set
    simp only [uIcc_of_le het, uIcc_of_le (het.trans ht)]
    exact Icc_subset_Icc_right ht
  have hIt : IntervalIntegrable (fun a : ℝ => (max (a-t) 0)^2*kernel a) volume t 1 := by
    apply hI.mono_set
    simp only [uIcc_of_le ht, uIcc_of_le (het.trans ht)]
    exact Icc_subset_Icc_left het
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIe hIt
  rw [hleft,hright] at hsplit
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma log_sq_order_of_hinges {ι : Type*} (s : Finset ι) (c z : ι → ℝ)
    (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (hz : ∀ i ∈ s, e ≤ z i ∧ z i ≤ 1)
    (h : ∀ a ∈ Icc e 1, 0 ≤ ∑ i ∈ s, c i*(max (a-z i) 0)^2) :
    0 ≤ ∑ i ∈ s, c i*(Real.log (z i))^2 := by
  have hker : ∀ a ∈ Icc e 1, 0 ≤ kernel a := by
    intro a ha
    have ha0 : 0 < a := he.trans_le ha.1
    have hlog : Real.log a ≤ 0 := Real.log_nonpos ha0.le ha.2
    exact div_nonneg (by linarith) (pow_nonneg ha0.le 3)
  have hint (i : ι) (hi : i ∈ s) :
      IntervalIntegrable (fun a : ℝ => c i*((max (a-z i) 0)^2*kernel a)) volume e 1 := by
    exact ((hinge_continuous (z i) e he).const_mul (c i)).intervalIntegrable_of_Icc he1
  have hsum : (∑ i ∈ s, c i*(Real.log (z i))^2) =
      (∑ i ∈ s, c i*(1-z i)^2) +
        ∫ a in e..1, (∑ i ∈ s, c i*(max (a-z i) 0)^2)*kernel a := by
    calc
      _ = ∑ i ∈ s, (c i*(1-z i)^2 +
            ∫ a in e..1,c i*((max (a-z i) 0)^2*kernel a)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [log_sq_representation e (z i) he (hz i hi).1 (hz i hi).2,
          mul_add,intervalIntegral.integral_const_mul]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finsetSum hint]
        congr 1
        apply intervalIntegral.integral_congr
        intro a ha
        dsimp only
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  rw [hsum]
  apply add_nonneg
  · have h1 := h 1 ⟨he1, le_rfl⟩
    have heq : (∑ i ∈ s, c i * max (1-z i) 0 ^ 2) =
        ∑ i ∈ s, c i * (1-z i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [max_eq_left (sub_nonneg.mpr (hz i hi).2)]
    exact heq ▸ h1
  · apply intervalIntegral.integral_nonneg he1
    intro a ha
    exact mul_nonneg (h a ha) (hker a ha)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma log_sq_comparison_of_hinges {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w z : ι → ℝ) (v y : κ → ℝ) (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (hz : ∀ i ∈ s, e ≤ z i ∧ z i ≤ 1)
    (hy : ∀ j ∈ t, e ≤ y j ∧ y j ≤ 1)
    (h : ∀ a ∈ Icc e 1,
      (∑ i ∈ s, w i*(max (a-z i) 0)^2) ≤
      ∑ j ∈ t, v j*(max (a-y j) 0)^2) :
    (∑ i ∈ s, w i*(Real.log (z i))^2) ≤
      ∑ j ∈ t, v j*(Real.log (y j))^2 := by
  classical
  have hh := log_sq_order_of_hinges (s.disjSum t)
    (Sum.elim (fun i => -w i) v) (Sum.elim z y) e he he1
  have hz' : ∀ k ∈ s.disjSum t, e ≤ Sum.elim z y k ∧ Sum.elim z y k ≤ 1 := by
    intro k hk
    cases k with
    | inl i => exact hz i (by simpa using hk)
    | inr j => exact hy j (by simpa using hk)
  have hm : ∀ a ∈ Icc e 1, 0 ≤ ∑ k ∈ s.disjSum t,
      Sum.elim (fun i => -w i) v k * (max (a-Sum.elim z y k) 0)^2 := by
    intro a ha
    simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib, neg_add_eq_sub] using sub_nonneg.mpr (h a ha)
  have hresult := hh hz' hm
  have heq : (∑ k ∈ s.disjSum t, Sum.elim (fun i => -w i) v k *
      (Real.log (Sum.elim z y k))^2) =
      (∑ j ∈ t, v j*(Real.log (y j))^2) - ∑ i ∈ s, w i*(Real.log (z i))^2 := by
    simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul,
      Finset.sum_neg_distrib]
    ring
  rw [heq] at hresult
  exact sub_nonneg.mp hresult
end HingeLog
open Finset

namespace PowerSumPutAssembly
open Finset
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def endpoint (N k : ℕ) : ℝ := if k=N then 1/2 else 1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def gridMass (N : ℕ) (x : ℝ) :=
  ∑ k∈Finset.Icc 1 N, endpoint N k*Real.exp (x*Real.log k)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def gridHinge (N : ℕ) (x a : ℝ) :=
  ∑ k∈Finset.Icc 1 N, (endpoint N k*Real.exp (x*Real.log k))*(max (a-(k:ℝ)/N) 0)^2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def gridLog (N : ℕ) (x : ℝ) :=
  ∑ k∈Finset.Icc 1 N, (endpoint N k*Real.exp (x*Real.log k))*(Real.log ((k:ℝ)/N))^2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def productPut (N : ℕ) (a T : ℝ) :=
  ∑ i∈Finset.Icc 1 N,∑ j∈Finset.Icc 1 (N+1),
    ((endpoint N i*endpoint (N+1) j*
      ((max (a-(j:ℝ)/(N+1)) 0)^2-(max (a-(i:ℝ)/N) 0)^2))*((i:ℝ)*j))*
      max (T-(i:ℝ)*j) 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_pos (N k : ℕ) : 0<endpoint N k := by
  dsimp [endpoint]
  split <;> norm_num

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_sum_zero (N : ℕ) (F : ℕ→ℝ) (hF : F N=0) :
    (∑ k∈Finset.Icc 1 N,endpoint N k*F k)=∑ k∈Finset.Icc 1 N,F k := by
  apply sum_congr rfl
  intro k hk
  by_cases h:k=N
  · subst k
    simp [hF]
  · simp [endpoint,h]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma sum_cast (n : ℕ) : (∑ k∈Finset.Icc 1 n,(k:ℝ))=(n:ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ n+1),ih]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_mass_one (N : ℕ) : (∑ k∈Finset.Icc 1 N,endpoint N k*(k:ℝ))=(N:ℝ)^2/2 := by
  cases N with
  | zero => simp
  | succ n =>
    rw [sum_Icc_succ_top (by omega : 1≤ n+1)]
    have he : (∑ k∈Finset.Icc 1 n,endpoint (n+1) k*(k:ℝ))=∑ k∈Finset.Icc 1 n,(k:ℝ) := by
      apply sum_congr rfl
      intro k hk
      have hkn : k≠n+1 := by have := (Finset.mem_Icc.mp hk).2; omega
      simp [endpoint,hkn]
    rw [he,sum_cast]
    simp only [endpoint,ite_true]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_hinge_one (N : ℕ) (hN : 1≤ N) (a : ℝ) (ha : a≤1) :
    (∑ k∈Finset.Icc 1 N,(endpoint N k*(k:ℝ))*(max (a-(k:ℝ)/N) 0)^2)=
      ∑ k∈Finset.Icc 1 N,(k:ℝ)*(max (a-(k:ℝ)/N) 0)^2 := by
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have hF : (N:ℝ)*(max (a-(N:ℝ)/N) 0)^2=0 := by
    rw [div_self hN0,max_eq_right (by linarith)]
    ring
  simpa only [mul_assoc] using endpoint_sum_zero N (fun k => (k:ℝ)*(max (a-(k:ℝ)/N) 0)^2) hF

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma product_total_nonneg (N : ℕ) (hN : 1≤ N) (a : ℝ) (ha0 : 0≤ a) (ha1 : a≤1) :
    0≤∑ i∈Finset.Icc 1 N,∑ j∈Finset.Icc 1 (N+1),
      (endpoint N i*endpoint (N+1) j*
        ((max (a-(j:ℝ)/(N+1)) 0)^2-(max (a-(i:ℝ)/N) 0)^2))*((i:ℝ)*j) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hM0 : (0:ℝ)<(N:ℝ)+1 := by positivity
  have he : (∑ i∈Finset.Icc 1 N,∑ j∈Finset.Icc 1 (N+1),
      (endpoint N i*endpoint (N+1) j*
        ((max (a-(j:ℝ)/(N+1)) 0)^2-(max (a-(i:ℝ)/N) 0)^2))*((i:ℝ)*j)) =
      (∑ i∈Finset.Icc 1 N,endpoint N i*(i:ℝ))*
        (∑ j∈Finset.Icc 1 (N+1),(endpoint (N+1) j*(j:ℝ))*(max (a-(j:ℝ)/(N+1)) 0)^2)-
      (∑ j∈Finset.Icc 1 (N+1),endpoint (N+1) j*(j:ℝ))*
        (∑ i∈Finset.Icc 1 N,(endpoint N i*(i:ℝ))*(max (a-(i:ℝ)/N) 0)^2) := by
    rw [← PowerSumPut.cross_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  have hnew := endpoint_hinge_one (N+1) (by omega) a ha1
  norm_num only [Nat.cast_add,Nat.cast_one] at hnew
  rw [he,endpoint_mass_one,endpoint_mass_one,endpoint_hinge_one N hN a ha1,hnew]
  have hs := PowerSumOne.linear_quadratic_hinge_step N hN a ha0 ha1
  have hs' := (div_le_div_iff₀ (sq_pos_of_pos hN0) (sq_pos_of_pos hM0)).mp hs
  push_cast
  nlinarith only [hs']

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma gridMass_pos (N : ℕ) (hN : 1≤ N) (x : ℝ) : 0<gridMass N x := by
  apply sum_pos
  · intro k hk
    exact mul_pos (endpoint_pos N k) (Real.exp_pos _)
  · exact ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hN⟩⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma grid_hinge_step (N : ℕ) (hN : 1≤ N) (x a : ℝ) (hx : x≤1)
    (ha0 : 0≤ a) (ha1 : a≤1)
    (hput : ∀ T∈Set.Icc 1 ((N:ℝ)*((N:ℝ)+1)),0≤ productPut N a T) :
    gridHinge N x a/gridMass N x ≤ gridHinge (N+1) x a/gridMass (N+1) x := by
  have hN1 : (1:ℝ)≤ N := by exact_mod_cast hN
  have hM1 : (1:ℝ)≤(N:ℝ)+1 := by linarith
  have hB : ∀ k∈Finset.Icc 1 N,(0:ℝ)<k := by
    intro k hk
    exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0<k)
  have hC : ∀ k∈Finset.Icc 1 (N+1),(0:ℝ)<k := by
    intro k hk
    exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0<k)
  have hb : ∀ i∈Finset.Icc 1 N,∀ j∈Finset.Icc 1 (N+1),
      (1:ℝ)≤(i:ℝ)*j ∧ (i:ℝ)*j≤(N:ℝ)*((N:ℝ)+1) := by
    intro i hi j hj
    have hi1 : (1:ℝ)≤ i := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hj1 : (1:ℝ)≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hiN : (i:ℝ)≤ N := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have hjM : (j:ℝ)≤(N:ℝ)+1 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
    constructor
    · nlinarith
    · exact mul_le_mul hiN hjM (by linarith) (by linarith)
  have h := PowerSumPut.product_exp_comparison (Finset.Icc 1 N) (Finset.Icc 1 (N+1))
    (endpoint N) (fun k : ℕ => (k:ℝ)) (fun k => (max (a-(k:ℝ)/N) 0)^2)
    (endpoint (N+1)) (fun k : ℕ => (k:ℝ)) (fun k => (max (a-(k:ℝ)/(N+1)) 0)^2)
    x 1 ((N:ℝ)*((N:ℝ)+1)) hx hB hC (by norm_num) (by nlinarith) hb
    (product_total_nonneg N hN a ha0 ha1) hput
  have hcross : 0≤ gridMass N x*gridHinge (N+1) x a-gridMass (N+1) x*gridHinge N x a := by
    simpa only [gridMass,gridHinge,Nat.cast_add,Nat.cast_one] using h
  apply (div_le_div_iff₀ (gridMass_pos N hN x) (gridMass_pos (N+1) (by omega) x)).mpr
  nlinarith only [hcross]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma grid_log_step (N : ℕ) (hN : 1≤ N) (x : ℝ) (hx : x≤1)
    (hput : ∀ a∈Set.Icc 0 1,∀ T∈Set.Icc 1 ((N:ℝ)*((N:ℝ)+1)),0≤ productPut N a T) :
    gridLog N x/gridMass N x ≤ gridLog (N+1) x/gridMass (N+1) x := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hM0 : (0:ℝ)<(N:ℝ)+1 := by positivity
  have hz : ∀ k∈Finset.Icc 1 N, 1/((N:ℝ)+1)≤(k:ℝ)/N ∧ (k:ℝ)/N≤1 := by
    intro k hk
    have hk1 : (1:ℝ)≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkN : (k:ℝ)≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    constructor
    · apply (div_le_div_iff₀ hM0 hN0).mpr
      nlinarith
    · exact (div_le_one hN0).mpr hkN
  have hy : ∀ k∈Finset.Icc 1 (N+1), 1/((N:ℝ)+1)≤(k:ℝ)/(N+1) ∧ (k:ℝ)/(N+1)≤1 := by
    intro k hk
    have hk1 : (1:ℝ)≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hkM : (k:ℝ)≤(N:ℝ)+1 := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    exact ⟨div_le_div_of_nonneg_right hk1 hM0.le,(div_le_one hM0).mpr hkM⟩
  have hh : ∀ a∈Set.Icc (1/((N:ℝ)+1)) 1,
      (∑ k∈Finset.Icc 1 N,(endpoint N k*Real.exp (x*Real.log k)/gridMass N x)*
        (max (a-(k:ℝ)/N) 0)^2) ≤
      ∑ k∈Finset.Icc 1 (N+1),(endpoint (N+1) k*Real.exp (x*Real.log k)/gridMass (N+1) x)*
        (max (a-(k:ℝ)/(N+1)) 0)^2 := by
    intro a ha
    have ha0 : 0≤ a := (one_div_pos.mpr hM0).le.trans ha.1
    simpa only [gridHinge,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,← sum_div] using grid_hinge_step N hN x a hx ha0 ha.2 (hput a ⟨ha0,ha.2⟩)
  have h := HingeLog.log_sq_comparison_of_hinges (Finset.Icc 1 N) (Finset.Icc 1 (N+1))
    (fun k => endpoint N k*Real.exp (x*Real.log k)/gridMass N x) (fun k => (k:ℝ)/N)
    (fun k => endpoint (N+1) k*Real.exp (x*Real.log k)/gridMass (N+1) x) (fun k => (k:ℝ)/(N+1))
    (1/((N:ℝ)+1)) (one_div_pos.mpr hM0) ((div_le_one hM0).mpr (by linarith)) hz hy hh
  simpa only [gridLog,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div,← sum_div] using h

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma gridMass_succ (n : ℕ) (x : ℝ) : gridMass (n+1) x =
    (∑ k∈Finset.Icc 1 n,Real.exp (x*Real.log k))+Real.exp (x*Real.log (n+1:ℕ))/2 := by
  dsimp [gridMass]
  rw [sum_Icc_succ_top (by omega : 1≤n+1)]
  have he : (∑ k∈Finset.Icc 1 n,endpoint (n+1) k*Real.exp (x*Real.log k)) =
      ∑ k∈Finset.Icc 1 n,Real.exp (x*Real.log k) := by
    apply sum_congr rfl
    intro k hk
    have hkn : k≠n+1 := by have := (Finset.mem_Icc.mp hk).2; omega
    simp [endpoint,hkn]
  rw [he]
  simp only [endpoint,ite_true]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma gridLog_succ (n : ℕ) (x : ℝ) : gridLog (n+1) x =
    ∑ k∈Finset.Icc 1 n,Real.exp (x*Real.log k)*(Real.log (n+1:ℕ)-Real.log k)^2 := by
  have hN : (0:ℝ)<(n+1:ℕ) := by positivity
  have hF : Real.exp (x*Real.log (n+1:ℕ))*(Real.log ((n+1:ℕ)/(n+1:ℕ)))^2=0 := by
    simp [div_self hN.ne']
  have he := endpoint_sum_zero (n+1)
    (fun k => Real.exp (x*Real.log k)*(Real.log ((k:ℝ)/(n+1:ℕ)))^2) hF
  have he' : gridLog (n+1) x =
      ∑ k∈Finset.Icc 1 (n+1),Real.exp (x*Real.log k)*(Real.log ((k:ℝ)/(n+1:ℕ)))^2 := by
    simpa only [gridLog,mul_assoc] using he
  rw [he',sum_Icc_succ_top (by omega : 1≤n+1),hF,add_zero]
  apply sum_congr rfl
  intro k hk
  have hk0 : (0:ℝ)<k := by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : 0<k)
  rw [Real.log_div hk0.ne' hN.ne']
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_ratio_grid (n : ℕ) (x : ℝ) :
    (∑ k∈Finset.Icc 1 n,Real.exp (x*(Real.log k-Real.log (n+1:ℕ)))*
      (Real.log (n+1:ℕ)-Real.log k)^2)/
      ((∑ k∈Finset.Icc 1 n,Real.exp (x*(Real.log k-Real.log (n+1:ℕ))))+1/2) =
        gridLog (n+1) x/gridMass (n+1) x := by
  have h := PowerSumMonotone.ratio_exp_normalize x 0 n
  simp only [sub_zero] at h
  rw [← h,gridLog_succ,gridMass_succ]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma gap_ratio_monotone_of_puts (x : ℝ) (hx : x≤1)
    (hput : ∀ N : ℕ,1≤N → ∀ a∈Set.Icc 0 1,
      ∀ T∈Set.Icc 1 ((N:ℝ)*((N:ℝ)+1)),0≤productPut N a T) :
    Monotone (fun n : ℕ =>
    (∑ k∈Finset.Icc 1 n,Real.exp (x*(Real.log k-Real.log (n+1:ℕ)))*
      (Real.log (n+1:ℕ)-Real.log k)^2)/
      ((∑ k∈Finset.Icc 1 n,Real.exp (x*(Real.log k-Real.log (n+1:ℕ))))+1/2)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [normalized_ratio_grid,normalized_ratio_grid]
  exact grid_log_step (n+1) (by omega) x hx (hput (n+1) (by omega))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma exp_gap_moment_of_puts (n : ℕ) (hn : 1≤n) (x : ℝ) (hx : x≤1)
    (hput : ∀ N : ℕ,1≤N → ∀ a∈Set.Icc 0 1,
      ∀ T∈Set.Icc 1 ((N:ℝ)*((N:ℝ)+1)),0≤productPut N a T) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k∈Finset.Icc 1 n,w k
    0≤(1+2*S)*(∑ k∈Finset.Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k∈Finset.Icc 1 n,w k*g k^2) :=
  PowerSumMonotone.exp_gap_moment_of_monotone_ratio x (gap_ratio_monotone_of_puts x hx hput) n hn
end PowerSumPutAssembly

namespace SmallPut
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def R1 (N p a : ℝ) := a^2*p*(p+1)/2-a*p*(p+1)*(2*p+1)/(3*N)+p^2*(p+1)^2/(4*N^2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def R2 (N p a : ℝ) := a^2*p*(p+1)*(2*p+1)/6-a*p^2*(p+1)^2/(2*N)+p*(p+1)*(2*p+1)*(3*p^2+3*p-1)/(30*N^2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def G (N p q a : ℝ) :=
  N*(p+1)*(N^2/2*R1 (N+1) q a-(N+1)^2/2*R1 N p a)-
    (N*(2*N^2+1)/6*R2 (N+1) q a-(N+1)*(2*(N+1)^2+1)/6*R2 N p a)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma same_b0_nonneg (v r : ℝ) (hv : 0≤ v) (hr : 0≤ r) :
  0≤26*v^7+122*v^6*r+395*v^6+186*v^5*r^2+1455*v^5*r+2462*v^5+110*v^4*r^3+1680*v^4*r^2+6900*v^4*r+8135*v^4+20*v^3*r^4+680*v^3*r^3+5680*v^3*r^2+16495*v^3*r+15284*v^3+60*v^2*r^4+1390*v^2*r^3+8790*v^2*r^2+20638*v^2*r+16130*v^2+40*v*r^4+1060*v*r^3+6044*v*r^2+12530*v*r+8688*v+240*r^3+1440*r^2+2820*r+1800 := by positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma same_b1_nonneg (v r : ℝ) (hv : 0≤ v) (hr : 0≤ r) :
  0≤26*v^7+122*v^6*r+395*v^6+216*v^5*r^2+1545*v^5*r+2522*v^5+170*v^4*r^3+2190*v^4*r^2+7965*v^4*r+8750*v^4+50*v^3*r^4+1310*v^3*r^3+8680*v^3*r^2+21385*v^3*r+17774*v^3+270*v^2*r^4+3700*v^2*r^3+16800*v^2*r^2+31513*v^2*r+21095*v^2+460*v*r^4+4480*v*r^3+15794*v*r^2+24110*v*r+13518*v+240*r^4+1920*r^3+5700*r^2+7440*r+3600 := by positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma same_b2_nonneg (v r : ℝ) (hv : 0≤ v) (hr : 0≤ r) :
  0≤26*v^7+122*v^6*r+395*v^6+186*v^5*r^2+1515*v^5*r+2522*v^5+110*v^4*r^3+1890*v^4*r^2+7770*v^4*r+8795*v^4+20*v^3*r^4+890*v^3*r^3+7630*v^3*r^2+21085*v^3*r+18134*v^3+120*v^2*r^4+2620*v^2*r^3+15180*v^2*r^2+31858*v^2*r+22130*v^2+220*v*r^4+3280*v*r^3+14714*v*r^2+25250*v*r+14778*v+120*r^4+1440*r^3+5460*r^2+8100*r+4140 := by positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma same_nonneg (v r t : ℝ) (hv : 0≤ v) (hr : 0≤ r) (ht : 0≤ t) (ht1 : t≤1) :
    0≤ G (v+r+2) (v+1) ((v+1)+0) ((v+1)/(v+r+2)+t*((v+r+2)-(v+1))/((v+r+2)*((v+r+2)+1))) := by
  have hN : (v+r+2) ≠ 0 := by positivity
  have hM : (v+r+2)+1 ≠ 0 := by positivity
  have hb0 := same_b0_nonneg v r hv hr
  have hb1 := same_b1_nonneg v r hv hr
  have hb2 := same_b2_nonneg v r hv hr
  have hp : 0≤(26*v^7+122*v^6*r+395*v^6+186*v^5*r^2+1455*v^5*r+2462*v^5+110*v^4*r^3+1680*v^4*r^2+6900*v^4*r+8135*v^4+20*v^3*r^4+680*v^3*r^3+5680*v^3*r^2+16495*v^3*r+15284*v^3+60*v^2*r^4+1390*v^2*r^3+8790*v^2*r^2+20638*v^2*r+16130*v^2+40*v*r^4+1060*v*r^3+6044*v*r^2+12530*v*r+8688*v+240*r^3+1440*r^2+2820*r+1800)*(1-t)^2+2*(26*v^7+122*v^6*r+395*v^6+216*v^5*r^2+1545*v^5*r+2522*v^5+170*v^4*r^3+2190*v^4*r^2+7965*v^4*r+8750*v^4+50*v^3*r^4+1310*v^3*r^3+8680*v^3*r^2+21385*v^3*r+17774*v^3+270*v^2*r^4+3700*v^2*r^3+16800*v^2*r^2+31513*v^2*r+21095*v^2+460*v*r^4+4480*v*r^3+15794*v*r^2+24110*v*r+13518*v+240*r^4+1920*r^3+5700*r^2+7440*r+3600)*t*(1-t)+(26*v^7+122*v^6*r+395*v^6+186*v^5*r^2+1515*v^5*r+2522*v^5+110*v^4*r^3+1890*v^4*r^2+7770*v^4*r+8795*v^4+20*v^3*r^4+890*v^3*r^3+7630*v^3*r^2+21085*v^3*r+18134*v^3+120*v^2*r^4+2620*v^2*r^3+15180*v^2*r^2+31858*v^2*r+22130*v^2+220*v*r^4+3280*v*r^3+14714*v*r^2+25250*v*r+14778*v+120*r^4+1440*r^3+5460*r^2+8100*r+4140)*t^2 := by positivity
  have he : G (v+r+2) (v+1) ((v+1)+0) ((v+1)/(v+r+2)+t*((v+r+2)-(v+1))/((v+r+2)*((v+r+2)+1))) =
      ((26*v^7+122*v^6*r+395*v^6+186*v^5*r^2+1455*v^5*r+2462*v^5+110*v^4*r^3+1680*v^4*r^2+6900*v^4*r+8135*v^4+20*v^3*r^4+680*v^3*r^3+5680*v^3*r^2+16495*v^3*r+15284*v^3+60*v^2*r^4+1390*v^2*r^3+8790*v^2*r^2+20638*v^2*r+16130*v^2+40*v*r^4+1060*v*r^3+6044*v*r^2+12530*v*r+8688*v+240*r^3+1440*r^2+2820*r+1800)*(1-t)^2+2*(26*v^7+122*v^6*r+395*v^6+216*v^5*r^2+1545*v^5*r+2522*v^5+170*v^4*r^3+2190*v^4*r^2+7965*v^4*r+8750*v^4+50*v^3*r^4+1310*v^3*r^3+8680*v^3*r^2+21385*v^3*r+17774*v^3+270*v^2*r^4+3700*v^2*r^3+16800*v^2*r^2+31513*v^2*r+21095*v^2+460*v*r^4+4480*v*r^3+15794*v*r^2+24110*v*r+13518*v+240*r^4+1920*r^3+5700*r^2+7440*r+3600)*t*(1-t)+(26*v^7+122*v^6*r+395*v^6+186*v^5*r^2+1515*v^5*r+2522*v^5+110*v^4*r^3+1890*v^4*r^2+7770*v^4*r+8795*v^4+20*v^3*r^4+890*v^3*r^3+7630*v^3*r^2+21085*v^3*r+18134*v^3+120*v^2*r^4+2620*v^2*r^3+15180*v^2*r^2+31858*v^2*r+22130*v^2+220*v*r^4+3280*v*r^3+14714*v*r^2+25250*v*r+14778*v+120*r^4+1440*r^3+5460*r^2+8100*r+4140)*t^2)/(360*(v+r+2)^2*((v+r+2)+1)^2) := by
    dsimp [G,R1,R2]
    field_simp [hN,hM]
    <;> ring
  rw [he]
  exact div_nonneg hp (by positivity)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma extra_b0_nonneg (v r : ℝ) (hv : 0≤ v) (hr : 0≤ r) :
  0≤26*v^7+122*v^6*r+213*v^6+186*v^5*r^2+783*v^5*r+698*v^5+110*v^4*r^3+960*v^4*r^2+2025*v^4*r+1200*v^4+20*v^3*r^4+450*v^3*r^3+1930*v^3*r^2+2715*v^3*r+1184*v^3+60*v^2*r^4+610*v^2*r^3+1770*v^2*r^2+1903*v^2*r+657*v^2+40*v*r^4+270*v*r^3+614*v*r^2+552*v*r+162*v := by positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma extra_b1_nonneg (v r : ℝ) (hv : 0≤ v) (hr : 0≤ r) :
  0≤26*v^7+92*v^6*r+213*v^6+126*v^5*r^2+663*v^5*r+743*v^5+80*v^4*r^3+750*v^4*r^2+1935*v^4*r+1425*v^4+20*v^3*r^4+360*v^3*r^3+1660*v^3*r^2+2865*v^3*r+1589*v^3+60*v^2*r^4+520*v^2*r^3+1620*v^2*r^2+2143*v^2*r+972*v^2+40*v*r^4+240*v*r^3+584*v*r^2+642*v*r+252*v := by positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma extra_b2_nonneg (v r : ℝ) (hv : 0≤ v) (hr : 0≤ r) :
  0≤26*v^7+122*v^6*r+243*v^6+186*v^5*r^2+933*v^5*r+938*v^5+110*v^4*r^3+1140*v^4*r^2+2865*v^4*r+1920*v^4+20*v^3*r^4+510*v^3*r^3+2650*v^3*r^2+4455*v^3*r+2204*v^3+60*v^2*r^4+790*v^2*r^3+2850*v^2*r^2+3583*v^2*r+1347*v^2+40*v*r^4+450*v*r^3+1334*v*r^2+1302*v*r+342*v+60*r^3+180*r^2+120*r := by positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma extra_nonneg (v r t : ℝ) (hv : 0≤ v) (hr : 0≤ r) (ht : 0≤ t) (ht1 : t≤1) :
    0≤ G (v+r+1) (v) ((v)+1) (((v)+1)/((v+r+1)+1)+t*((v)+1)/((v+r+1)*((v+r+1)+1))) := by
  have hN : (v+r+1) ≠ 0 := by positivity
  have hM : (v+r+1)+1 ≠ 0 := by positivity
  have hb0 := extra_b0_nonneg v r hv hr
  have hb1 := extra_b1_nonneg v r hv hr
  have hb2 := extra_b2_nonneg v r hv hr
  have hp : 0≤(26*v^7+122*v^6*r+213*v^6+186*v^5*r^2+783*v^5*r+698*v^5+110*v^4*r^3+960*v^4*r^2+2025*v^4*r+1200*v^4+20*v^3*r^4+450*v^3*r^3+1930*v^3*r^2+2715*v^3*r+1184*v^3+60*v^2*r^4+610*v^2*r^3+1770*v^2*r^2+1903*v^2*r+657*v^2+40*v*r^4+270*v*r^3+614*v*r^2+552*v*r+162*v)*(1-t)^2+2*(26*v^7+92*v^6*r+213*v^6+126*v^5*r^2+663*v^5*r+743*v^5+80*v^4*r^3+750*v^4*r^2+1935*v^4*r+1425*v^4+20*v^3*r^4+360*v^3*r^3+1660*v^3*r^2+2865*v^3*r+1589*v^3+60*v^2*r^4+520*v^2*r^3+1620*v^2*r^2+2143*v^2*r+972*v^2+40*v*r^4+240*v*r^3+584*v*r^2+642*v*r+252*v)*t*(1-t)+(26*v^7+122*v^6*r+243*v^6+186*v^5*r^2+933*v^5*r+938*v^5+110*v^4*r^3+1140*v^4*r^2+2865*v^4*r+1920*v^4+20*v^3*r^4+510*v^3*r^3+2650*v^3*r^2+4455*v^3*r+2204*v^3+60*v^2*r^4+790*v^2*r^3+2850*v^2*r^2+3583*v^2*r+1347*v^2+40*v*r^4+450*v*r^3+1334*v*r^2+1302*v*r+342*v+60*r^3+180*r^2+120*r)*t^2 := by positivity
  have he : G (v+r+1) (v) ((v)+1) (((v)+1)/((v+r+1)+1)+t*((v)+1)/((v+r+1)*((v+r+1)+1))) =
      ((26*v^7+122*v^6*r+213*v^6+186*v^5*r^2+783*v^5*r+698*v^5+110*v^4*r^3+960*v^4*r^2+2025*v^4*r+1200*v^4+20*v^3*r^4+450*v^3*r^3+1930*v^3*r^2+2715*v^3*r+1184*v^3+60*v^2*r^4+610*v^2*r^3+1770*v^2*r^2+1903*v^2*r+657*v^2+40*v*r^4+270*v*r^3+614*v*r^2+552*v*r+162*v)*(1-t)^2+2*(26*v^7+92*v^6*r+213*v^6+126*v^5*r^2+663*v^5*r+743*v^5+80*v^4*r^3+750*v^4*r^2+1935*v^4*r+1425*v^4+20*v^3*r^4+360*v^3*r^3+1660*v^3*r^2+2865*v^3*r+1589*v^3+60*v^2*r^4+520*v^2*r^3+1620*v^2*r^2+2143*v^2*r+972*v^2+40*v*r^4+240*v*r^3+584*v*r^2+642*v*r+252*v)*t*(1-t)+(26*v^7+122*v^6*r+243*v^6+186*v^5*r^2+933*v^5*r+938*v^5+110*v^4*r^3+1140*v^4*r^2+2865*v^4*r+1920*v^4+20*v^3*r^4+510*v^3*r^3+2650*v^3*r^2+4455*v^3*r+2204*v^3+60*v^2*r^4+790*v^2*r^3+2850*v^2*r^2+3583*v^2*r+1347*v^2+40*v*r^4+450*v*r^3+1334*v*r^2+1302*v*r+342*v+60*r^3+180*r^2+120*r)*t^2)/(360*(v+r+1)^2*((v+r+1)+1)^2) := by
    dsimp [G,R1,R2]
    field_simp [hN,hM]
    <;> ring
  rw [he]
  exact div_nonneg hp (by positivity)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma affine_parameter (lo hi a : ℝ) (hl : lo ≤ a) (hu : a ≤ hi) :
    ∃ t : ℝ, 0≤ t ∧ t≤1 ∧ a=lo+t*(hi-lo) := by
  by_cases he : hi=lo
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  · have hd : 0<hi-lo := sub_pos.mpr (lt_of_le_of_ne (hl.trans hu) (Ne.symm he))
    refine ⟨(a-lo)/(hi-lo),div_nonneg (by linarith) hd.le,?_,?_⟩
    · exact (div_le_one hd).mpr (by linarith)
    · field_simp
      <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma same_interval (N p a : ℝ) (hp : 1≤ p) (hNp : p+1≤ N)
    (hl : p/N≤ a) (hu : a≤(p+1)/(N+1)) : 0≤ G N p p a := by
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  obtain ⟨t,ht,ht1,ha⟩ := affine_parameter (p/N) ((p+1)/(N+1)) a hl hu
  have hc := same_nonneg (p-1) (N-p-1) t (by linarith) (by linarith) ht ht1
  have heN : p-1+(N-p-1)+2=N := by ring
  have hep : p-1+1=p := by ring
  rw [heN,hep,add_zero] at hc
  have had : (p+1)/(N+1)-p/N=(N-p)/(N*(N+1)) := by
    field_simp
    <;> ring
  rw [had] at ha
  rw [ha]
  simpa only [mul_div_assoc] using hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma extra_interval (N p a : ℝ) (hp : 0≤ p) (hNp : p+1≤ N)
    (hl : (p+1)/(N+1)≤ a) (hu : a≤(p+1)/N) : 0≤ G N p (p+1) a := by
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  obtain ⟨t,ht,ht1,ha⟩ := affine_parameter ((p+1)/(N+1)) ((p+1)/N) a hl hu
  have hc := extra_nonneg p (N-p-1) t hp (by linarith) ht ht1
  have heN : p+(N-p-1)+1=N := by ring
  rw [heN] at hc
  have had : (p+1)/N-(p+1)/(N+1)=(p+1)/(N*(N+1)) := by
    field_simp
    <;> ring
  rw [had] at ha
  rw [ha]
  simpa only [mul_div_assoc] using hc

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma zero_same (N a : ℝ) : G N 0 0 a=0 := by simp [G,R1,R2]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma boundary_nonneg (p : ℝ) (hp : 1≤ p) : 0≤ G p p (p+1) 1 := by
  have hp0 : p≠0 := by linarith
  have hp1 : p+1≠0 := by linarith
  have hpol : 0≤13*p^4+26*p^3+5*p^2-8*p-6 := by
    have he : 13*p^4+26*p^3+5*p^2-8*p-6 =
      13*(p-1)^4+78*(p-1)^3+161*(p-1)^2+132*(p-1)+30 := by ring
    rw [he]
    positivity
  have he : G p p (p+1) 1 =
      (2*p+1)*(13*p^4+26*p^3+5*p^2-8*p-6)/(360*p*(p+1)) := by
    dsimp [G,R1,R2]
    field_simp
    <;> ring
  rw [he]
  apply div_nonneg (mul_nonneg (by linarith) hpol)
  positivity

open Finset
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma R1_sum (N a : ℝ) (hN : N≠0) (p : ℕ) :
    (∑ k ∈ Icc 1 p,(k:ℝ)*(a-(k:ℝ)/N)^2)=R1 N p a := by
  induction p with
  | zero => simp [R1]
  | succ p ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ p+1),ih]
    dsimp [R1]
    push_cast
    field_simp
    <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma R2_sum (N a : ℝ) (hN : N≠0) (p : ℕ) :
    (∑ k ∈ Icc 1 p,(k:ℝ)^2*(a-(k:ℝ)/N)^2)=R2 N p a := by
  induction p with
  | zero => simp [R2]
  | succ p ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ p+1),ih]
    dsimp [R2]
    push_cast
    field_simp
    <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncated_sum_eq (n p r : ℕ) (N a : ℝ) (hN : 0<N) (hp : p≤ n)
    (hl : (p:ℝ)/N≤ a) (hu : a≤((p:ℝ)+1)/N) :
    (∑ k ∈ Icc 1 n,(k:ℝ)^r*(max (a-(k:ℝ)/N) 0)^2)=
      ∑ k ∈ Icc 1 p,(k:ℝ)^r*(a-(k:ℝ)/N)^2 := by
  calc
    _ = ∑ k ∈ Icc 1 p,(k:ℝ)^r*(max (a-(k:ℝ)/N) 0)^2 := by
      symm
      apply sum_subset (Icc_subset_Icc_right hp)
      intro k hk hkp
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hpk : p+1≤ k := by
        simp only [Finset.mem_Icc,not_and] at hkp
        omega
      have hpkR : (p:ℝ)+1≤ k := by exact_mod_cast hpk
      rw [max_eq_right (by linarith [div_le_div_of_nonneg_right hpkR hN.le])]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      have hkp : (k:ℝ)≤ p := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      rw [max_eq_left (by linarith [div_le_div_of_nonneg_right hkp hN.le])]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma R1_hinge_sum (n p : ℕ) (N a : ℝ) (hN : 0<N) (hp : p≤ n)
    (hl : (p:ℝ)/N≤ a) (hu : a≤((p:ℝ)+1)/N) :
    (∑ k ∈ Icc 1 n,(k:ℝ)*(max (a-(k:ℝ)/N) 0)^2)=R1 N p a := by
  have h := truncated_sum_eq n p 1 N a hN hp hl hu
  simp only [pow_one] at h
  exact h.trans (R1_sum N a hN.ne' p)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma R2_hinge_sum (n p : ℕ) (N a : ℝ) (hN : 0<N) (hp : p≤ n)
    (hl : (p:ℝ)/N≤ a) (hu : a≤((p:ℝ)+1)/N) :
    (∑ k ∈ Icc 1 n,(k:ℝ)^2*(max (a-(k:ℝ)/N) 0)^2)=R2 N p a := by
  exact (truncated_sum_eq n p 2 N a hN hp hl hu).trans (R2_sum N a hN.ne' p)

end SmallPut
namespace PowerSumPutAssembly
open Finset
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def crossMoment (N : ℕ) (a : ℝ) (r : ℕ) :=
  ∑ i∈Finset.Icc 1 N,∑ j∈Finset.Icc 1 (N+1),
    (endpoint N i*endpoint (N+1) j*
      ((max (a-(j:ℝ)/(N+1)) 0)^2-(max (a-(i:ℝ)/N) 0)^2))*((i:ℝ)*j)^r

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma sum_sq_cast (n : ℕ) : (∑ k∈Finset.Icc 1 n,(k:ℝ)^2)=(n:ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ n+1),ih]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_mass_two (N : ℕ) :
    (∑ k∈Finset.Icc 1 N,endpoint N k*(k:ℝ)^2)=(N:ℝ)*(2*(N:ℝ)^2+1)/6 := by
  cases N with
  | zero => simp
  | succ n =>
    rw [sum_Icc_succ_top (by omega : 1≤ n+1)]
    have he : (∑ k∈Finset.Icc 1 n,endpoint (n+1) k*(k:ℝ)^2)=∑ k∈Finset.Icc 1 n,(k:ℝ)^2 := by
      apply sum_congr rfl
      intro k hk
      have hkn : k≠n+1 := by have := (Finset.mem_Icc.mp hk).2; omega
      simp [endpoint,hkn]
    rw [he,sum_sq_cast]
    simp only [endpoint,ite_true]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_hinge_power (N r : ℕ) (hN : 1≤ N) (a : ℝ) (ha : a≤1) :
    (∑ k∈Finset.Icc 1 N,(endpoint N k*(k:ℝ)^r)*(max (a-(k:ℝ)/N) 0)^2)=
      ∑ k∈Finset.Icc 1 N,(k:ℝ)^r*(max (a-(k:ℝ)/N) 0)^2 := by
  have hN0 : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have hF : (N:ℝ)^r*(max (a-(N:ℝ)/N) 0)^2=0 := by
    rw [div_self hN0,max_eq_right (by linarith)]
    ring
  simpa only [mul_assoc] using endpoint_sum_zero N (fun k => (k:ℝ)^r*(max (a-(k:ℝ)/N) 0)^2) hF

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma crossMoment_eq (N : ℕ) (a : ℝ) (r : ℕ) : crossMoment N a r =
    (∑ i∈Finset.Icc 1 N,endpoint N i*(i:ℝ)^r)*
      (∑ j∈Finset.Icc 1 (N+1),(endpoint (N+1) j*(j:ℝ)^r)*(max (a-(j:ℝ)/(N+1)) 0)^2)-
    (∑ j∈Finset.Icc 1 (N+1),endpoint (N+1) j*(j:ℝ)^r)*
      (∑ i∈Finset.Icc 1 N,(endpoint N i*(i:ℝ)^r)*(max (a-(i:ℝ)/N) 0)^2) := by
  rw [← PowerSumPut.cross_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [mul_pow]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma productPut_affine (N p q : ℕ) (hN : 1≤ N) (hpN : p≤ N) (hqp : q≤ p+1)
    (a T : ℝ) (haN : a≤((p:ℝ)+1)/N) (haM : a≤((q:ℝ)+1)/((N:ℝ)+1))
    (hT : (N:ℝ)*((p:ℝ)+1)≤ T) :
    productPut N a T=T*crossMoment N a 1-crossMoment N a 2 := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hM0 : (0:ℝ)<(N:ℝ)+1 := by positivity
  dsimp [productPut,crossMoment]
  simp only [pow_one]
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hiN : (i:ℝ)≤ N := by exact_mod_cast (Finset.mem_Icc.mp hi).2
  have hjM : (j:ℝ)≤(N:ℝ)+1 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have hi0 : (0:ℝ)≤ i := Nat.cast_nonneg i
  have hj0 : (0:ℝ)≤ j := Nat.cast_nonneg j
  have hpNr : (p:ℝ)≤ N := by exact_mod_cast hpN
  have hqpr : (q:ℝ)≤(p:ℝ)+1 := by exact_mod_cast hqp
  by_cases hij : (i:ℝ)*j≤ T
  · rw [max_eq_left (sub_nonneg.mpr hij)]
    ring
  · have hpi : p+1≤ i := by
      by_contra h
      have hip : (i:ℝ)≤ p := by exact_mod_cast (by omega : i≤ p)
      have hh := mul_le_mul hip hjM hj0 (Nat.cast_nonneg (α := ℝ) p)
      nlinarith
    have hqj : q+1≤ j := by
      by_contra h
      have hjq : (j:ℝ)≤ q := by exact_mod_cast (by omega : j≤ q)
      have hh := mul_le_mul hiN hjq hj0 hN0.le
      have hh2 := mul_le_mul_of_nonneg_left hqpr hN0.le
      nlinarith
    have hpiR : (p:ℝ)+1≤ i := by exact_mod_cast hpi
    have hqjR : (q:ℝ)+1≤ j := by exact_mod_cast hqj
    have hfi : max (a-(i:ℝ)/N) 0=0 :=
      max_eq_right (by linarith [div_le_div_of_nonneg_right hpiR hN0.le])
    have hgj : max (a-(j:ℝ)/((N:ℝ)+1)) 0=0 :=
      max_eq_right (by linarith [div_le_div_of_nonneg_right hqjR hM0.le])
    rw [hfi,hgj]
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma crossMoment_one_polynomial (N p q : ℕ) (hN : 1≤ N) (hp : p≤ N) (hq : q≤ N+1)
    (a : ℝ) (ha1 : a≤1) (hpl : (p:ℝ)/N≤ a) (hpu : a≤((p:ℝ)+1)/N)
    (hql : (q:ℝ)/((N:ℝ)+1)≤ a) (hqu : a≤((q:ℝ)+1)/((N:ℝ)+1)) :
    crossMoment N a 1=(N:ℝ)^2/2*SmallPut.R1 ((N:ℝ)+1) q a-
      ((N:ℝ)+1)^2/2*SmallPut.R1 N p a := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hM0 : (0:ℝ)<(N:ℝ)+1 := by positivity
  have hnew := endpoint_hinge_one (N+1) (by omega) a ha1
  norm_num only [Nat.cast_add,Nat.cast_one] at hnew
  rw [crossMoment_eq]
  simp only [pow_one]
  rw [endpoint_mass_one,endpoint_mass_one,endpoint_hinge_one N hN a ha1,hnew]
  rw [SmallPut.R1_hinge_sum N p N a hN0 hp hpl hpu,
    SmallPut.R1_hinge_sum (N+1) q ((N:ℝ)+1) a hM0 hq hql hqu]
  push_cast
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma crossMoment_two_polynomial (N p q : ℕ) (hN : 1≤ N) (hp : p≤ N) (hq : q≤ N+1)
    (a : ℝ) (ha1 : a≤1) (hpl : (p:ℝ)/N≤ a) (hpu : a≤((p:ℝ)+1)/N)
    (hql : (q:ℝ)/((N:ℝ)+1)≤ a) (hqu : a≤((q:ℝ)+1)/((N:ℝ)+1)) :
    crossMoment N a 2=(N:ℝ)*(2*(N:ℝ)^2+1)/6*SmallPut.R2 ((N:ℝ)+1) q a-
      ((N:ℝ)+1)*(2*((N:ℝ)+1)^2+1)/6*SmallPut.R2 N p a := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hM0 : (0:ℝ)<(N:ℝ)+1 := by positivity
  have hnew := endpoint_hinge_power (N+1) 2 (by omega) a ha1
  norm_num only [Nat.cast_add,Nat.cast_one] at hnew
  rw [crossMoment_eq,endpoint_mass_two,endpoint_mass_two,
    endpoint_hinge_power N 2 hN a ha1,hnew]
  rw [SmallPut.R2_hinge_sum N p N a hN0 hp hpl hpu,
    SmallPut.R2_hinge_sum (N+1) q ((N:ℝ)+1) a hM0 hq hql hqu]
  push_cast
  rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma productPut_small_nonneg (N p q : ℕ) (hN : 1≤N) (hpN : p≤N)
    (hqp : q=p ∨ q=p+1) (a T : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (hpl : (p:ℝ)/N≤a) (hpu : a≤((p:ℝ)+1)/N)
    (hql : (q:ℝ)/((N:ℝ)+1)≤a) (hqu : a≤((q:ℝ)+1)/((N:ℝ)+1))
    (hT : (N:ℝ)*((p:ℝ)+1)≤T) : 0≤productPut N a T := by
  have hNr : (1:ℝ)≤N := by exact_mod_cast hN
  have hN0 : (N:ℝ)≠0 := by linarith
  have hqp' : q≤p+1 := by rcases hqp with h|h <;> omega
  have hqN : q≤N+1 := by omega
  have hG : 0≤SmallPut.G N p q a := by
    rcases hqp with hq|hq
    · subst q
      by_cases hpEq : p=N
      · subst p
        have ha : a=1 := by simp only [div_self hN0] at hpl; linarith
        subst a
        have he : SmallPut.G (N:ℝ) N N 1=SmallPut.G (N:ℝ) N ((N:ℝ)+1) 1 := by
          dsimp [SmallPut.G,SmallPut.R1,SmallPut.R2]
          field_simp
          <;> ring
        rw [he]
        exact SmallPut.boundary_nonneg N hNr
      · by_cases hp0 : p=0
        · subst p
          simp only [Nat.cast_zero,SmallPut.zero_same,le_refl]
        · apply SmallPut.same_interval
          · exact_mod_cast (by omega : 1≤p)
          · exact_mod_cast (by omega : p+1≤N)
          · exact hpl
          · simpa only [Nat.cast_add,Nat.cast_one] using hqu
    · subst q
      by_cases hpEq : p=N
      · subst p
        have ha : a=1 := by simp only [div_self hN0] at hpl; linarith
        subst a
        simpa only [Nat.cast_add,Nat.cast_one] using SmallPut.boundary_nonneg N hNr
      · have hpNr : (p:ℝ)+1≤N := by exact_mod_cast (by omega : p+1≤N)
        simpa only [Nat.cast_add,Nat.cast_one] using
          SmallPut.extra_interval N p a (Nat.cast_nonneg p) hpNr
            (by simpa only [Nat.cast_add,Nat.cast_one] using hql) hpu
  have hA := productPut_affine N p q hN hpN hqp' a T hpu hqu hT
  have h1 := crossMoment_one_polynomial N p q hN hpN hqN a ha1 hpl hpu hql hqu
  have h2 := crossMoment_two_polynomial N p q hN hpN hqN a ha1 hpl hpu hql hqu
  have hGid : SmallPut.G N p q a=(N:ℝ)*((p:ℝ)+1)*crossMoment N a 1-crossMoment N a 2 := by
    rw [h1,h2]
    rfl
  have htotal : 0≤crossMoment N a 1 := by
    simpa only [crossMoment,pow_one] using product_total_nonneg N hN a ha0 ha1
  have hmul := mul_nonneg (sub_nonneg.mpr hT) htotal
  rw [hGid] at hG
  rw [hA]
  nlinarith only [hG,hmul]
end PowerSumPutAssembly


namespace PowerSumPutAssembly
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_sum (n : ℕ) (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 n, (if i=n then (1/2:ℝ) else 1)*f i) =
      (∑ i ∈ Icc 1 n,f i)-(1/2:ℝ)*f n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),sum_Icc_succ_top (by omega : 1 ≤ m+1)]
  have hs : (∑ i ∈ Icc 1 m,(if i=m+1 then (1/2:ℝ) else 1)*f i)=
      ∑ i ∈ Icc 1 m,f i := by
    apply sum_congr rfl
    intro i hi
    have hne : i≠m+1 := by have hh := (Finset.mem_Icc.mp hi).2;omega
    simp [hne]
  rw [hs]
  simp only [ite_true]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma endpoint_succ_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 (n+1), (if i=n+1 then (1/2:ℝ) else 1)*f i) =
      (∑ i ∈ Icc 1 n,f i)+(1/2:ℝ)*f (n+1) := by
  rw [endpoint_sum (n+1) (by omega),sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma matrix_reduction (n : ℕ) (hn : 1 ≤ n) (H : ℕ → ℕ → ℝ)
    (hH : ∀ i j,H i j=H j i) (f g : ℕ → ℝ) (hf : f n=0) (hg : g (n+1)=0) :
    (∑ i ∈ Icc 1 n,∑ j ∈ Icc 1 (n+1),
      (if i=n then (1/2:ℝ) else 1)*(if j=n+1 then (1/2:ℝ) else 1)*
        H i j*(g j-f i)) =
      ∑ k ∈ Icc 1 n,((∑ i ∈ Icc 1 n,H i k)*(g k-f k)-
        (1/2:ℝ)*H n k*g k-(1/2:ℝ)*H (n+1) k*f k) := by
  have hin : ∀ i,(∑ j ∈ Icc 1 (n+1),
      (if i=n then (1/2:ℝ) else 1)*(if j=n+1 then (1/2:ℝ) else 1)*H i j*(g j-f i)) =
      (if i=n then (1/2:ℝ) else 1)*
        ((∑ j ∈ Icc 1 n,H i j*(g j-f i))-(1/2:ℝ)*H i (n+1)*f i) := by
    intro i
    have he : (∑ j ∈ Icc 1 (n+1),
        (if i=n then (1/2:ℝ) else 1)*(if j=n+1 then (1/2:ℝ) else 1)*H i j*(g j-f i)) =
        (if i=n then (1/2:ℝ) else 1)*
          (∑ j ∈ Icc 1 (n+1),(if j=n+1 then (1/2:ℝ) else 1)*(H i j*(g j-f i))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    rw [he,endpoint_succ_sum,hg]
    ring
  simp_rw [hin]
  rw [endpoint_sum n hn]
  rw [hf]
  simp only [sub_zero,mul_zero]
  have hswap : (∑ i ∈ Icc 1 n,∑ j ∈ Icc 1 n,H i j*g j) =
      ∑ j ∈ Icc 1 n,(∑ i ∈ Icc 1 n,H i j)*g j := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [sum_mul]
  simp_rw [mul_sub,sum_sub_distrib]
  rw [hswap]
  simp_rw [← sum_mul]
  have hsym : (∑ k ∈ Icc 1 n,(1/2:ℝ)*H k (n+1)*f k) =
      ∑ k ∈ Icc 1 n,(1/2:ℝ)*H (n+1) k*f k := by
    apply sum_congr rfl
    intro k hk
    rw [hH]
  rw [hsym]
  have hrow : (∑ i ∈ Icc 1 n,(∑ j ∈ Icc 1 n,H i j)*f i) =
      ∑ i ∈ Icc 1 n,(∑ j ∈ Icc 1 n,H j i)*f i := by
    apply sum_congr rfl
    intro i hi
    congr 1
    apply sum_congr rfl
    intro j hj
    exact hH i j
  rw [hrow]
  have hhalf : (∑ k ∈ Icc 1 n,(1/2:ℝ)*H n k*g k) =
      (1/2:ℝ)*(∑ k ∈ Icc 1 n,H n k*g k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    ring
  rw [hhalf]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma hinge_node_difference (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (k : ℕ) :
    0 ≤ (max (a-(k:ℝ)/((n:ℝ)+1)) 0)^2-(max (a-(k:ℝ)/n) 0)^2 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hdiv : (k:ℝ)/((n:ℝ)+1) ≤ k/n :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg k) hn0 (by linarith)
  have hmax : max (a-(k:ℝ)/n) 0 ≤ max (a-(k:ℝ)/((n:ℝ)+1)) 0 :=
    max_le_max (by linarith) le_rfl
  exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_right _ _) hmax 2)

end PowerSumPutAssembly

namespace PowerSumPutRows
open Finset

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma sum_linear_polynomial (m : ℕ) (r : ℝ) :
    ∑ i ∈ Icc 1 m, (i:ℝ)*(r-i) =
      (m:ℝ)*(m+1)*(3*r-2*m-1)/6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m+1),ih]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncated_linear_sum_lower (n : ℕ) (r : ℝ) (hr0 : 0 ≤ r) (hrn : r ≤ n) :
    (r^3-r)/6 ≤ ∑ i ∈ Icc 1 n, (i:ℝ)*max (r-i) 0 := by
  let m := Nat.floor r
  have hmn : m ≤ n := Nat.floor_le_of_le hrn
  have hmr : (m:ℝ) ≤ r := Nat.floor_le hr0
  have hrm : r < (m:ℝ)+1 := Nat.lt_floor_add_one r
  have hs : (∑ i ∈ Icc 1 n, (i:ℝ)*max (r-i) 0) =
      ∑ i ∈ Icc 1 m, (i:ℝ)*(r-i) := by
    have hsub : (∑ i ∈ Icc 1 m, (i:ℝ)*max (r-i) 0) =
        ∑ i ∈ Icc 1 n, (i:ℝ)*max (r-i) 0 := by
      apply sum_subset (Icc_subset_Icc_right hmn)
      intro i hi him
      have him' : m < i := by
        have hi1 := (Finset.mem_Icc.mp hi).1
        simp only [Finset.mem_Icc,not_and] at him
        exact Nat.lt_of_not_ge (him hi1)
      have himR : (m:ℝ)+1 ≤ i := by exact_mod_cast him'
      rw [max_eq_right (by linarith)]
      ring
    rw [← hsub]
    apply sum_congr rfl
    intro i hi
    have himR : (i:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    rw [max_eq_left (by linarith)]
  rw [hs,sum_linear_polynomial]
  have ht1 : 0 ≤ r-m := by linarith
  have ht2 : 0 ≤ (m:ℝ)+1-r := by linarith
  have ht3 : 0 ≤ 2*(m:ℝ)+r+1 := by positivity
  have hprod := mul_nonneg (mul_nonneg ht1 ht2) ht3
  nlinarith only [hprod]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma put_row_full (n : ℕ) (k T : ℝ) (hk0 : 0 ≤ k) (hT : (n:ℝ)*k ≤ T) :
    (∑ i ∈ Icc 1 n, (i:ℝ)*k*max (T-i*k) 0) =
      k*T*n*(n+1)/2-k^2*n*(n+1)*(2*n+1)/6 := by
  have hs : (∑ i ∈ Icc 1 n, (i:ℝ)*k*max (T-i*k) 0) =
      ∑ i ∈ Icc 1 n, (i:ℝ)*k*(T-i*k) := by
    apply sum_congr rfl
    intro i hi
    have hin : (i:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    have hp := mul_le_mul_of_nonneg_right hin hk0
    rw [max_eq_left (by linarith)]
  rw [hs]
  clear hs hT hk0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma put_row_lower (n : ℕ) (k T : ℝ) (hk : 0 < k)
    (hT0 : 0 ≤ T) (hTn : T ≤ (n:ℝ)*k) :
    T^3/(6*k)-T*k/6 ≤ ∑ i ∈ Icc 1 n, (i:ℝ)*k*max (T-i*k) 0 := by
  have hr0 : 0 ≤ T/k := div_nonneg hT0 hk.le
  have hrn : T/k ≤ n := (div_le_iff₀ hk).mpr hTn
  have hh := mul_le_mul_of_nonneg_left (truncated_linear_sum_lower n (T/k) hr0 hrn) (sq_nonneg k)
  have hs : k^2*(∑ i ∈ Icc 1 n, (i:ℝ)*max (T/k-i) 0) =
      ∑ i ∈ Icc 1 n, (i:ℝ)*k*max (T-i*k) 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have he : T-i*k=(T/k-i)*k := by field_simp
    have hm : max ((T/k-i)*k) 0=max (T/k-i) 0*k := by
      simpa only [zero_mul] using (max_mul_of_nonneg (T/k-i) 0 hk.le).symm
    rw [he,hm]
    ring
  rw [hs] at hh
  convert hh using 1 <;> try rfl
  field_simp [hk.ne']

end PowerSumPutRows

namespace PowerSumPutGlobal
open Finset
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def node (n : ℕ) (a : ℝ) (k : ℕ) : ℝ := (max (a-(k:ℝ)/n) 0)^2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def kernel (T : ℝ) (i j : ℕ) : ℝ := (i:ℝ)*j*max (T-i*j) 0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def row (n : ℕ) (T : ℝ) (k : ℕ) : ℝ := ∑ i∈Icc 1 n,kernel T i k
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def rawPut (n : ℕ) (a T : ℝ) : ℝ :=
  ∑ i∈Icc 1 n,∑ j∈Icc 1 (n+1),
    (if i=n then (1/2:ℝ) else 1)*(if j=n+1 then (1/2:ℝ) else 1)*
      kernel T i j*(node (n+1) a j-node n a i)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def fullRow (n : ℕ) (T : ℝ) (k : ℕ) : ℝ :=
  (k:ℝ)*T*n*(n+1)/2-(k:ℝ)^2*n*(n+1)*(2*n+1)/6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def tailRow (T : ℝ) (k : ℕ) : ℝ := T^3/(6*k)-T*k/6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def lowerRow (n m : ℕ) (T : ℝ) (k : ℕ) : ℝ :=
  if k≤ m then fullRow n T k else tailRow T k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma kernel_symm (T : ℝ) (i j : ℕ) : kernel T i j=kernel T j i := by
  simp only [kernel,mul_comm]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma node_endpoint (n : ℕ) (hn : 1≤ n) (a : ℝ) (ha : a≤1) : node n a n=0 := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  simp [node,div_self hn0,max_eq_right (by linarith : a-1≤0)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma rawPut_reduction (n : ℕ) (hn : 1≤ n) (a T : ℝ) (ha : a≤1) :
    rawPut n a T=∑ k∈Icc 1 n,
      (row n T k*(node (n+1) a k-node n a k)-
        (1/2:ℝ)*kernel T n k*node (n+1) a k-
        (1/2:ℝ)*kernel T (n+1) k*node n a k) := by
  exact PowerSumPutAssembly.matrix_reduction n hn (kernel T) (kernel_symm T)
    (node n a) (node (n+1) a) (node_endpoint n hn a ha)
    (node_endpoint (n+1) (by omega) a ha)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma rawPut_short (n : ℕ) (hn : 1≤ n) (a T : ℝ) (ha : a≤1) (hT : T≤ n) :
    0≤rawPut n a T := by
  rw [rawPut_reduction n hn a T ha]
  apply sum_nonneg
  intro k hk
  have hk1 : (1:ℝ)≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hn0 : 0≤(n:ℝ) := Nat.cast_nonneg n
  have hp : T-(n:ℝ)*k≤0 := by nlinarith
  have hp' : T-((n:ℝ)+1)*k≤0 := by nlinarith
  have hker : kernel T n k=0 := by simp [kernel,max_eq_right hp]
  have hker' : kernel T (n+1) k=0 := by simp [kernel,max_eq_right hp']
  rw [hker,hker']
  simp only [mul_zero,zero_mul,sub_zero]
  apply mul_nonneg
  · apply sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg k)) (le_max_right _ _)
  · simpa only [node,Nat.cast_add,Nat.cast_one] using PowerSumPutAssembly.hinge_node_difference n hn a k

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma row_lower (n m : ℕ) (T : ℝ) (hT0 : 0≤T)
    (hTm : (n:ℝ)*m≤T) (hTm1 : T≤(n:ℝ)*(m+1)) (k : ℕ) (hk : 1≤ k) :
    lowerRow n m T k≤row n T k := by
  have hk0 : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  dsimp [lowerRow]
  split_ifs with hkm
  · have hkmR : (k:ℝ)≤ m := by exact_mod_cast hkm
    have hfull := PowerSumPutRows.put_row_full n (k:ℝ) T hk0.le (by nlinarith [(show 0≤(n:ℝ) from Nat.cast_nonneg n)])
    exact le_of_eq hfull.symm
  · have hmkR : (m:ℝ)+1≤ k := by exact_mod_cast (by omega : m+1≤ k)
    exact PowerSumPutRows.put_row_lower n (k:ℝ) T hk0 hT0 (by nlinarith [(show 0≤(n:ℝ) from Nat.cast_nonneg n)])

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma rawPut_lower (n m : ℕ) (hn : 1≤ n) (a T : ℝ) (ha : a≤1) (hT0 : 0≤T)
    (hTm : (n:ℝ)*m≤T) (hTm1 : T≤(n:ℝ)*(m+1)) :
    (∑ k∈Icc 1 n,(lowerRow n m T k*(node (n+1) a k-node n a k)-
      (1/2:ℝ)*kernel T n k*node (n+1) a k-
      (1/2:ℝ)*kernel T (n+1) k*node n a k)) ≤rawPut n a T := by
  rw [rawPut_reduction n hn a T ha]
  apply sum_le_sum
  intro k hk
  apply sub_le_sub_right
  apply sub_le_sub_right
  exact mul_le_mul_of_nonneg_right (row_lower n m T hT0 hTm hTm1 k (Finset.mem_Icc.mp hk).1)
    (by simpa only [node,Nat.cast_add,Nat.cast_one] using PowerSumPutAssembly.hinge_node_difference n hn a k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma truncate_linear (n m : ℕ) (b T : ℝ) (hb : 0≤b) (hmn : m≤ n)
    (hTm : b*m≤T) (hTm1 : T≤b*(m+1)) (f : ℕ→ℝ) :
    (∑ k∈Icc 1 n,b*k*max (T-b*k) 0*f k)=
      ∑ k∈Icc 1 m,b*k*(T-b*k)*f k := by
  have hs : (∑ k∈Icc 1 m,b*k*max (T-b*k) 0*f k)=
      ∑ k∈Icc 1 n,b*k*max (T-b*k) 0*f k := by
    apply sum_subset (Icc_subset_Icc_right hmn)
    intro k hk hkm
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hmk : m<k := by simp only [Finset.mem_Icc,not_and] at hkm;omega
    have hmkR : (m:ℝ)+1≤ k := by exact_mod_cast hmk
    have hh : T-b*k≤0 := by nlinarith
    simp [max_eq_right hh]
  rw [←hs]
  apply sum_congr rfl
  intro k hk
  have hkmR : (k:ℝ)≤ m := by exact_mod_cast (Finset.mem_Icc.mp hk).2
  rw [max_eq_left (by nlinarith)]


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def D1 (N a : ℝ) := 2*a/(N*(N+1))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def D2 (N : ℝ) := (2*N+1)/(N^2*(N+1)^2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def S1 (z : ℝ) := z*(z+1)/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def S2 (z : ℝ) := z*(z+1)*(2*z+1)/6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def S3 (z : ℝ) := z^2*(z+1)^2/4
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def S4 (z : ℝ) := z*(z+1)*(2*z+1)*(3*z^2+3*z-1)/30
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def fullPrefix (N m a T : ℝ) :=
  N*(N+1)*T/2*(D1 N a*S2 m-D2 N*S3 m)-
    N*(N+1)*(2*N+1)/6*(D1 N a*S3 m-D2 N*S4 m)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def tailPrefix (N m a T : ℝ) :=
  (T^3*(D1 N a*m-D2 N*S1 m)-T*(D1 N a*S2 m-D2 N*S3 m))/6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def R1 (N p a : ℝ) :=
  a^2*p*(p+1)/2-a*p*(p+1)*(2*p+1)/(3*N)+p^2*(p+1)^2/(4*N^2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def R2 (N p a : ℝ) :=
  a^2*p*(p+1)*(2*p+1)/6-a*p^2*(p+1)^2/(2*N)+
    p*(p+1)*(2*p+1)*(3*p^2+3*p-1)/(30*N^2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def boundaryPrefix (b N p a T : ℝ) := b*T*R1 N p a-b^2*R2 N p a
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def largeExpr (N m p ell a T : ℝ) (extra : Bool) :=
  fullPrefix N m a T+tailPrefix N p a T-tailPrefix N m a T-
    boundaryPrefix N (N+1) m a T/2-boundaryPrefix (N+1) N ell a T/2+
    if extra then (T^3/(6*(p+1))-T*(p+1)/6)*(a-(p+1)/(N+1))^2 else 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma full_prefix_sum (n m : ℕ) (a T : ℝ) :
    (∑ k∈Icc 1 m,fullRow n T k*((k:ℝ)*(D1 n a-D2 n*k)))=
      fullPrefix n m a T := by
  induction m with
  | zero => simp [fullPrefix,S2,S3,S4]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ m+1),ih]
    dsimp [fullPrefix,fullRow,S2,S3,S4]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma tail_prefix_sum (n m : ℕ) (a T : ℝ) :
    (∑ k∈Icc 1 m,((T^3-T*(k:ℝ)^2)/6)*(D1 n a-D2 n*k))=
      tailPrefix n m a T := by
  induction m with
  | zero => simp [tailPrefix,S1,S2,S3]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ m+1),ih]
    dsimp [tailPrefix,S1,S2,S3]
    push_cast
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma boundary_prefix_sum (n m : ℕ) (b a T : ℝ) (hn : 0<n) :
    (∑ k∈Icc 1 m,b*k*(T-b*k)*(a-(k:ℝ)/n)^2)=boundaryPrefix b n m a T := by
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  induction m with
  | zero => simp [boundaryPrefix,R1,R2]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1≤ m+1),ih]
    dsimp [boundaryPrefix,R1,R2]
    push_cast
    field_simp
    ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma node_difference_eq (n : ℕ) (hn : 1≤ n) (a : ℝ) (k : ℕ)
    (hk : (k:ℝ)/n≤ a) :
    node (n+1) a k-node n a k=(k:ℝ)*(D1 n a-D2 n*k) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hM : 0<(n:ℝ)+1 := by positivity
  have hk' : (k:ℝ)/((n:ℝ)+1)≤ a :=
    le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hn0 (by linarith)) hk
  dsimp [node,D1,D2]
  push_cast
  rw [max_eq_left (by linarith),max_eq_left (by linarith)]
  field_simp
  ring


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma sum_piecewise_cut (p m : ℕ) (hm : m≤ p) (f g : ℕ→ℝ) :
    (∑ k∈Icc 1 p,if k≤ m then f k else g k)=
      (∑ k∈Icc 1 m,f k)+(∑ k∈Icc 1 p,g k)-(∑ k∈Icc 1 m,g k) := by
  have hs : (∑ k∈Icc 1 m,(f k-g k))=
      ∑ k∈Icc 1 p,if k≤ m then f k-g k else 0 := by
    calc
      _ = ∑ k∈Icc 1 m,if k≤ m then f k-g k else 0 := by
        apply sum_congr rfl
        intro k hk
        rw [if_pos (Finset.mem_Icc.mp hk).2]
      _ = _ := by
        apply sum_subset (Icc_subset_Icc_right hm)
        intro k hk hkm
        have hmk : ¬k≤ m := by
          intro hkm'
          exact hkm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,hkm'⟩)
        rw [if_neg hmk]
  have he : (∑ k∈Icc 1 p,if k≤ m then f k else g k)=
      (∑ k∈Icc 1 p,g k)+(∑ k∈Icc 1 p,if k≤ m then f k-g k else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    split_ifs <;> ring
  rw [he,←hs,sum_sub_distrib]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma node_support (n p top : ℕ) (hn : 0<n) (hp : p≤ top) (a : ℝ)
    (ha : a≤((p:ℝ)+1)/n) (f : ℕ→ℝ) :
    (∑ k∈Icc 1 top,f k*node n a k)=∑ k∈Icc 1 p,f k*node n a k := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  symm
  apply sum_subset (Icc_subset_Icc_right hp)
  intro k hk hkp
  have hpk : p<k := by
    have hk1 := (Finset.mem_Icc.mp hk).1
    simp only [Finset.mem_Icc,not_and] at hkp
    omega
  have hpkR : (p:ℝ)+1≤k := by exact_mod_cast hpk
  have hdiv := (div_le_div_iff_of_pos_right hn0).mpr hpkR
  have hh : a-(k:ℝ)/n≤0 := by linarith
  simp [node,max_eq_right hh]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma common_prefix (n m p : ℕ) (hmp : m≤ p) (a T : ℝ) :
    (∑ k∈Icc 1 p,lowerRow n m T k*((k:ℝ)*(D1 n a-D2 n*k)))=
      fullPrefix n m a T+tailPrefix n p a T-tailPrefix n m a T := by
  have he : (∑ k∈Icc 1 p,lowerRow n m T k*((k:ℝ)*(D1 n a-D2 n*k)))=
      ∑ k∈Icc 1 p,if k≤ m then fullRow n T k*((k:ℝ)*(D1 n a-D2 n*k))
        else ((T^3-T*(k:ℝ)^2)/6)*(D1 n a-D2 n*k) := by
    apply sum_congr rfl
    intro k hk
    have hk0 : (k:ℝ)≠0 := by exact_mod_cast (by have hh:=(Finset.mem_Icc.mp hk).1;omega : k≠0)
    dsimp [lowerRow]
    split_ifs
    · rfl
    · dsimp [tailRow]
      field_simp
  rw [he,sum_piecewise_cut p m hmp,full_prefix_sum,tail_prefix_sum,tail_prefix_sum]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma row_node_prefix (n m p q : ℕ) (hn : 1≤ n) (hp : p≤ n) (hq : q≤ n)
    (hmp : m≤ p) (a T : ℝ) (hl : (p:ℝ)/n≤ a) (hu : a≤((p:ℝ)+1)/n)
    (hqu : a≤((q:ℝ)+1)/(n+1)) (hqp : q=p ∨ q=p+1) :
    (∑ k∈Icc 1 n,lowerRow n m T k*(node (n+1) a k-node n a k))=
      fullPrefix n m a T+tailPrefix n p a T-tailPrefix n m a T+
      if q=p+1 then tailRow T (p+1)*node (n+1) a (p+1) else 0 := by
  have hsold := node_support n p n (by omega) hp a hu (lowerRow n m T)
  have hsnew := node_support (n+1) q n (by omega) hq a (by simpa only [Nat.cast_add,Nat.cast_one] using hqu) (lowerRow n m T)
  simp_rw [mul_sub]
  rw [sum_sub_distrib,hsold,hsnew]
  have hpre : (∑ k∈Icc 1 p,lowerRow n m T k*node (n+1) a k)-
      (∑ k∈Icc 1 p,lowerRow n m T k*node n a k)=
      fullPrefix n m a T+tailPrefix n p a T-tailPrefix n m a T := by
    rw [←sum_sub_distrib]
    simp_rw [←mul_sub]
    have he : (∑ k∈Icc 1 p,lowerRow n m T k*(node (n+1) a k-node n a k))=
        ∑ k∈Icc 1 p,lowerRow n m T k*((k:ℝ)*(D1 n a-D2 n*k)) := by
      apply sum_congr rfl
      intro k hk
      rw [node_difference_eq n hn a k]
      have hn0 : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      exact le_trans ((div_le_div_iff_of_pos_right hn0).mpr (by exact_mod_cast (Finset.mem_Icc.mp hk).2)) hl
    rw [he,common_prefix n m p hmp]
  rcases hqp with hqp|hqp
  · subst q
    rw [if_neg (by omega : p≠p+1)]
    simpa only [add_zero] using hpre
  · subst q
    rw [if_pos rfl,sum_Icc_succ_top (by omega : 1≤ p+1)]
    have ht : lowerRow n m T (p+1)=tailRow T (p+1) := by
      simp [lowerRow,show ¬p+1≤ m by omega]
    rw [ht]
    linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma boundary_node_prefix (top n r p : ℕ) (hn : 0 < n) (hrp : r ≤ p) (hpt : p ≤ top)
    (b a T : ℝ) (hb : 0 ≤ b) (hl : (p:ℝ)/n ≤ a)
    (hTr : b*r ≤ T) (hTr1 : T ≤ b*((r:ℝ)+1)) :
    (∑ k∈Icc 1 top,b*k*max (T-b*k) 0*node n a k)=boundaryPrefix b n r a T := by
  rw [truncate_linear top r b T hb (hrp.trans hpt) hTr hTr1]
  have he : (∑ k∈Icc 1 r,b*k*(T-b*k)*node n a k)=
      ∑ k∈Icc 1 r,b*k*(T-b*k)*(a-(k:ℝ)/n)^2 := by
    apply sum_congr rfl
    intro k hk
    have hkp : (k:ℝ) ≤ p := by exact_mod_cast ((Finset.mem_Icc.mp hk).2.trans hrp)
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hka : (k:ℝ)/n ≤ a := (div_le_div_of_nonneg_right hkp hn0.le).trans hl
    simp only [node,max_eq_left (sub_nonneg.mpr hka)]
  rw [he,boundary_prefix_sum n r b a T hn]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma rawPut_ge_largeExpr (n m p q ell : ℕ) (hn : 1 ≤ n) (hp : p ≤ n) (hq : q ≤ n)
    (hmp : m ≤ p) (hell : ell ≤ m) (a T : ℝ) (ha : a ≤ 1) (hT0 : 0 ≤ T)
    (hl : (p:ℝ)/n ≤ a) (hu : a ≤ ((p:ℝ)+1)/n)
    (hql : (q:ℝ)/((n:ℝ)+1) ≤ a) (hqu : a ≤ ((q:ℝ)+1)/((n:ℝ)+1))
    (hqp : q=p ∨ q=p+1) (hTm : (n:ℝ)*m ≤ T) (hTm1 : T ≤ (n:ℝ)*((m:ℝ)+1))
    (hTell : ((n:ℝ)+1)*ell ≤ T) (hTell1 : T ≤ ((n:ℝ)+1)*((ell:ℝ)+1)) :
    largeExpr n m p ell a T (decide (q=p+1)) ≤ rawPut n a T := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hM0 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hlM : (p:ℝ)/((n:ℝ)+1) ≤ a :=
    (div_le_div_of_nonneg_left (Nat.cast_nonneg p) hn0 (by linarith)).trans hl
  have hb1 := boundary_node_prefix n (n+1) m p (by omega) hmp hp (n:ℝ) a T hn0.le
    (by simpa only [Nat.cast_add,Nat.cast_one] using hlM) hTm hTm1
  have hb2 := boundary_node_prefix n n ell p (by omega) (hell.trans hmp) hp ((n:ℝ)+1) a T hM0.le hl hTell hTell1
  have hb1' : (∑ k∈Icc 1 n,kernel T n k*node (n+1) a k)=boundaryPrefix n (n+1) m a T := by
    simpa only [kernel,Nat.cast_add,Nat.cast_one] using hb1
  have hb2' : (∑ k∈Icc 1 n,kernel T (n+1) k*node n a k)=boundaryPrefix ((n:ℝ)+1) n ell a T := by
    simpa only [kernel,Nat.cast_add,Nat.cast_one] using hb2
  have hhalf1 : (∑ k∈Icc 1 n,(1/2:ℝ)*kernel T n k*node (n+1) a k)=
      (∑ k∈Icc 1 n,kernel T n k*node (n+1) a k)/2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    ring
  have hhalf2 : (∑ k∈Icc 1 n,(1/2:ℝ)*kernel T (n+1) k*node n a k)=
      (∑ k∈Icc 1 n,kernel T (n+1) k*node n a k)/2 := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    ring
  have hextra : (if q=p+1 then tailRow T (p+1)*node (n+1) a (p+1) else 0)=
      if decide (q=p+1) then
        (T^3/(6*((p:ℝ)+1))-T*((p:ℝ)+1)/6)*(a-((p:ℝ)+1)/((n:ℝ)+1))^2 else 0 := by
    by_cases h : q=p+1
    · have hqla : ((p:ℝ)+1)/((n:ℝ)+1) ≤ a := by
        simpa only [h,Nat.cast_add,Nat.cast_one] using hql
      simp only [h,ite_true,decide_true]
      dsimp [tailRow,node]
      push_cast
      rw [max_eq_left (sub_nonneg.mpr hqla)]
    · simp [h]
  have hs : (∑ k∈Icc 1 n,(lowerRow n m T k*(node (n+1) a k-node n a k)-
      (1/2:ℝ)*kernel T n k*node (n+1) a k-
      (1/2:ℝ)*kernel T (n+1) k*node n a k)) =
      largeExpr n m p ell a T (decide (q=p+1)) := by
    rw [sum_sub_distrib,sum_sub_distrib,
      row_node_prefix n m p q hn hp hq hmp a T hl hu hqu hqp,hhalf1,hhalf2,hb1',hb2',hextra]
    dsimp [largeExpr]
    push_cast
    ring
  rw [← hs]
  exact rawPut_lower n m hn a T ha hT0 hTm hTm1

end PowerSumPutGlobal
namespace PowerSumPutCells

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma clamped_floor_bounds (N : ℕ) (hN : 1≤ N) (a : ℝ) (ha0 : 0≤ a) (ha1 : a≤1) :
    let p := min (Nat.floor (a*(N:ℝ))) (N-1)
    p≤ N-1 ∧ (p:ℝ)/N≤ a ∧ a≤((p:ℝ)+1)/N := by
  let p := min (Nat.floor (a*(N:ℝ))) (N-1)
  change p≤ N-1 ∧ (p:ℝ)/N≤ a ∧ a≤ ((p:ℝ)+1)/N
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hp : p≤ N-1 := Nat.min_le_right _ _
  have hpf : p≤ Nat.floor (a*(N:ℝ)) := Nat.min_le_left _ _
  have hfloor : (Nat.floor (a*(N:ℝ)):ℝ)≤ a*N := Nat.floor_le (mul_nonneg ha0 hN0.le)
  have hpfR : (p:ℝ)≤ (Nat.floor (a*(N:ℝ)):ℝ) := by exact_mod_cast hpf
  have hpr : (p:ℝ)≤ a*N := hpfR.trans hfloor
  refine ⟨hp,(div_le_iff₀ hN0).mpr hpr,?_⟩
  apply (le_div_iff₀ hN0).mpr
  by_cases hf : Nat.floor (a*(N:ℝ))≤ N-1
  · have he : p=Nat.floor (a*(N:ℝ)) := Nat.min_eq_left hf
    rw [he]
    exact (Nat.lt_floor_add_one (a*(N:ℝ))).le
  · have he : p=N-1 := Nat.min_eq_right (by omega)
    have hcast : ((N-1:ℕ):ℝ)+1=N := by exact_mod_cast (Nat.sub_add_cancel hN)
    rw [he,hcast]
    nlinarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma grid_cells (N : ℕ) (hN : 1≤ N) (a : ℝ) (ha0 : 0≤ a) (ha1 : a≤1) :
    ∃ p q : ℕ, p≤ N-1 ∧ q≤ N ∧ (q=p ∨ q=p+1) ∧
      (p:ℝ)/N≤ a ∧ a≤((p:ℝ)+1)/N ∧
      (q:ℝ)/((N:ℝ)+1)≤ a ∧ a≤((q:ℝ)+1)/((N:ℝ)+1) := by
  let fp := Nat.floor (a*(N:ℝ))
  let fq := Nat.floor (a*((N:ℝ)+1))
  let p := min fp (N-1)
  let q := min fq N
  have hN0 : (0:ℝ)≤ N := Nat.cast_nonneg N
  have hp0 : 0≤ a*(N:ℝ) := mul_nonneg ha0 hN0
  have hpq : fp≤ fq := Nat.floor_mono (by nlinarith)
  have hqp : fq≤ fp+1 := by
    have h := Nat.floor_mono (show a*((N:ℝ)+1)≤ a*N+1 by nlinarith)
    simpa only [Nat.floor_add_one hp0] using h
  have hpN : fp≤ N := Nat.floor_le_of_le (by nlinarith : a*(N:ℝ)≤ N)
  have hqN : fq≤ N+1 := Nat.floor_le_of_le (by push_cast; nlinarith : a*((N:ℝ)+1)≤(N+1:ℕ))
  have hpc := clamped_floor_bounds N hN a ha0 ha1
  have hqc := clamped_floor_bounds (N+1) (by omega) a ha0 ha1
  change p≤ N-1 ∧ (p:ℝ)/N≤ a ∧ a≤((p:ℝ)+1)/N at hpc
  have hqeq : min (Nat.floor (a*((N+1:ℕ):ℝ))) (N+1-1)=q := by
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    rfl
  rw [hqeq] at hqc
  norm_num only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at hqc
  have hpeq : p≤ q := by dsimp [p,q];omega
  have hqle : q≤ p+1 := by dsimp [p,q];omega
  refine ⟨p,q,hpc.1,hqc.1,by omega,hpc.2.1,hpc.2.2,hqc.2.1,hqc.2.2⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma cutoff_floor_bounds (N : ℕ) (hN : 1≤ N) (T : ℝ) (hT : (N:ℝ)≤ T) :
    let m := Nat.floor (T/(N:ℝ))
    1≤ m ∧ (N:ℝ)*m≤ T ∧ T≤(N:ℝ)*((m:ℝ)+1) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hratio : 1≤ T/(N:ℝ) := (le_div_iff₀ hN0).mpr (by linarith)
  have hmpos : 0<Nat.floor (T/(N:ℝ)) := Nat.floor_pos.mpr hratio
  have hlow := Nat.floor_le (show 0≤ T/(N:ℝ) by linarith)
  have hhigh := (Nat.lt_floor_add_one (T/(N:ℝ))).le
  exact ⟨by omega,(by have h := (le_div_iff₀ hN0).mp hlow; nlinarith only [h]),
    by have h := (div_le_iff₀ hN0).mp hhigh; nlinarith only [h]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma small_cutoff_bound (N p : ℕ) (hN : 1≤ N) (T : ℝ) (hT : 0≤ T)
    (hp : p<Nat.floor (T/(N:ℝ))) : (N:ℝ)*((p:ℝ)+1)≤ T := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hfloor := Nat.floor_le (div_nonneg hT hN0.le)
  have hpf : (p:ℝ)+1≤ Nat.floor (T/(N:ℝ)) := by exact_mod_cast hp
  have h := (le_div_iff₀ hN0).mp (hpf.trans hfloor)
  nlinarith only [h]
end PowerSumPutCells
namespace PowerSumPutAssembly
open Finset
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma productPut_eq_rawPut (N : ℕ) (a T : ℝ) :
    productPut N a T=PowerSumPutGlobal.rawPut N a T := by
  unfold productPut PowerSumPutGlobal.rawPut
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  dsimp [endpoint,PowerSumPutGlobal.kernel,PowerSumPutGlobal.node]
  push_cast
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma productPut_nonneg_of_large
    (hlarge : ∀ n m p q ell : ℕ, 1≤n → 1≤ m → m≤p → p≤n-1 → q≤n →
      (q=p ∨ q=p+1) → (ell=m-1 ∨ ell=m) →
      ∀ a T : ℝ, 0≤a → a≤1 → (p:ℝ)/n≤a → a≤((p:ℝ)+1)/n →
      (q:ℝ)/((n:ℝ)+1)≤a → a≤((q:ℝ)+1)/((n:ℝ)+1) →
      (n:ℝ)*m≤T → T≤(n:ℝ)*((m:ℝ)+1) →
      ((n:ℝ)+1)*ell≤T → T≤((n:ℝ)+1)*((ell:ℝ)+1) →
      0≤PowerSumPutGlobal.largeExpr n m p ell a T (decide (q=p+1)))
    (N : ℕ) (hN : 1≤N) (a : ℝ) (ha : a∈Set.Icc 0 1)
    (T : ℝ) (hT : T∈Set.Icc 1 ((N:ℝ)*((N:ℝ)+1))) :
    0≤productPut N a T := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  by_cases hshort : T≤N
  · rw [productPut_eq_rawPut]
    exact PowerSumPutGlobal.rawPut_short N hN a T ha.2 hshort
  obtain ⟨p,q,hp,hq,hqp,hl,hu,hql,hqu⟩ :=
    PowerSumPutCells.grid_cells N hN a ha.1 ha.2
  let m := Nat.floor (T/(N:ℝ))
  have hm := PowerSumPutCells.cutoff_floor_bounds N hN T (by linarith : (N:ℝ)≤T)
  change 1≤ m ∧ (N:ℝ)*m≤T ∧ T≤(N:ℝ)*((m:ℝ)+1) at hm
  by_cases hpm : p < m
  · exact productPut_small_nonneg N p q hN (by omega) hqp a T ha.1 ha.2 hl hu hql hqu
      (PowerSumPutCells.small_cutoff_bound N p hN T (by linarith [hT.1]) hpm)
  let ell := Nat.floor (T/((N:ℝ)+1))
  have hell0 : 0≤T/((N:ℝ)+1) := div_nonneg (by linarith [hT.1]) (by positivity)
  have hell : ((N:ℝ)+1)*ell≤T := by
    have hh := (le_div_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp (Nat.floor_le hell0)
    change (ell:ℝ)*((N:ℝ)+1)≤T at hh
    nlinarith only [hh]
  have hell1 : T≤((N:ℝ)+1)*((ell:ℝ)+1) := by
    have hh := (div_le_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp
      (Nat.lt_floor_add_one (T/((N:ℝ)+1))).le
    change T≤((ell:ℝ)+1)*((N:ℝ)+1) at hh
    nlinarith only [hh]
  have hellm : ell≤ m := Nat.floor_mono (div_le_div_of_nonneg_left
    (by linarith [hT.1]) hN0 (by linarith))
  have hmp : m≤p := by omega
  have hmN : (m:ℝ)≤(N:ℝ) := by exact_mod_cast (show m≤N by omega)
  have hmell : m≤ell+1 := by
    by_contra hh
    have hhR : (ell:ℝ)+2≤ m := by exact_mod_cast (show ell+2≤ m by omega)
    have hupper := Nat.lt_floor_add_one (T/((N:ℝ)+1))
    change T/((N:ℝ)+1)<(ell:ℝ)+1 at hupper
    have hhT := (div_lt_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp hupper
    nlinarith only [hm.2.1,hmN,hhR,hhT]
  have hcases : ell=m-1 ∨ ell=m := by omega
  have hE := hlarge N m p q ell hN hm.1 hmp hp hq hqp hcases a T ha.1 ha.2 hl hu hql hqu
    hm.2.1 hm.2.2 hell hell1
  rw [productPut_eq_rawPut]
  exact hE.trans (PowerSumPutGlobal.rawPut_ge_largeExpr N m p q ell hN (by omega) hq
    hmp hellm a T ha.2 (by linarith [hT.1]) hl hu hql hqu hqp hm.2.1 hm.2.2 hell hell1)
end PowerSumPutAssembly

namespace PutBernstein
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def cubic (c : Fin 4 → ℝ) (t : ℝ) : ℝ := c 0+c 1*t+c 2*t^(2:ℕ)+c 3*t^(3:ℕ)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quadratic (c : Fin 3 → ℝ) (a : ℝ) : ℝ := c 0+c 1*a+c 2*a^(2:ℕ)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval (C : Fin 3 → Fin 4 → ℝ) (a T : ℝ) : ℝ :=
  quadratic (fun i => cubic (C i) T) a
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quadCoeffs (C : Fin 3 → Fin 4 → ℝ) (a d : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![fun j => C 0 j+a*C 1 j+a^(2:ℕ)*C 2 j,
    fun j => C 0 j+a*C 1 j+a^(2:ℕ)*C 2 j+d/2*(C 1 j+2*a*C 2 j),
    fun j => C 0 j+a*C 1 j+a^(2:ℕ)*C 2 j+d*(C 1 j+2*a*C 2 j)+d^(2:ℕ)*C 2 j]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def cubicCoeffs (c : Fin 4 → ℝ) (t d : ℝ) : Fin 4 → ℝ :=
  ![cubic c t,
    cubic c t+d/3*(c 1+2*t*c 2+3*t^(2:ℕ)*c 3),
    cubic c t+2*d/3*(c 1+2*t*c 2+3*t^(2:ℕ)*c 3)+d^(2:ℕ)/3*(c 2+3*t*c 3),
    cubic c t+d*(c 1+2*t*c 2+3*t^(2:ℕ)*c 3)+d^(2:ℕ)*(c 2+3*t*c 3)+d^(3:ℕ)*c 3]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma cubic_identity (c : Fin 4 → ℝ) (t d w : ℝ) :
    cubic c (t+d*w)=
      cubicCoeffs c t d 0*(1-w)^(3:ℕ)+3*cubicCoeffs c t d 1*w*(1-w)^(2:ℕ)+
      3*cubicCoeffs c t d 2*w^(2:ℕ)*(1-w)+cubicCoeffs c t d 3*w^(3:ℕ) := by
  simp only [cubic,cubicCoeffs,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma cubic_nonneg (c : Fin 4 → ℝ) (t d w : ℝ) (hw : 0 ≤ w) (hW : w ≤ 1)
    (hc : ∀ j,0 ≤ cubicCoeffs c t d j) : 0 ≤ cubic c (t+d*w) := by
  rw [cubic_identity]
  have hw1 : 0 ≤ 1-w := by linarith
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma quad_identity (C : Fin 3 → Fin 4 → ℝ) (a d u T : ℝ) :
    eval C (a+d*u) T=
      cubic (quadCoeffs C a d 0) T*(1-u)^(2:ℕ)+
      2*cubic (quadCoeffs C a d 1) T*u*(1-u)+
      cubic (quadCoeffs C a d 2) T*u^(2:ℕ) := by
  simp only [eval,quadratic,quadCoeffs,cubic,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma eval_nonneg (C : Fin 3 → Fin 4 → ℝ) (a da t dt u w : ℝ)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1)
    (hcoeff : ∀ i j,0 ≤ cubicCoeffs (quadCoeffs C a da i) t dt j) :
    0 ≤ eval C (a+da*u) (t+dt*w) := by
  rw [quad_identity]
  have hu1 : 0 ≤ 1-u := by linarith
  have h0 := cubic_nonneg (quadCoeffs C a da 0) t dt w hw hW (hcoeff 0)
  have h1 := cubic_nonneg (quadCoeffs C a da 1) t dt w hw hW (hcoeff 1)
  have h2 := cubic_nonneg (quadCoeffs C a da 2) t dt w hw hW (hcoeff 2)
  positivity

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma eval_scale (C D : Fin 3 → Fin 4 → ℝ) (b : ℝ)
    (h : ∀ i j,C i j=b^i.val*D i j) (a T : ℝ) :
    eval C a T=eval D (b*a) T := by
  dsimp only [eval,quadratic,cubic]
  rw [h 0 0,h 0 1,h 0 2,h 0 3,h 1 0,h 1 1,h 1 2,h 1 3,h 2 0,h 2 1,h 2 2,h 2 3]
  simp only [show (0:Fin 3).val=0 by rfl,show (1:Fin 3).val=1 by rfl,show (2:Fin 3).val=2 by rfl,pow_zero,pow_one,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  ring


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def poly4 (c : Fin 5→ℝ) (z : ℝ) := c 0+c 1*z+c 2*z^(2:ℕ)+c 3*z^(3:ℕ)+c 4*z^(4:ℕ)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def shift4 (c : Fin 5→ℝ) (a : ℝ) : Fin 5→ℝ :=
  ![poly4 c a,
    c 1+2*a*c 2+3*a^(2:ℕ)*c 3+4*a^(3:ℕ)*c 4,
    c 2+3*a*c 3+6*a^(2:ℕ)*c 4,
    c 3+4*a*c 4,
    c 4]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma poly4_shift (c : Fin 5→ℝ) (a z : ℝ) : poly4 c (a+z)=poly4 (shift4 c a) z := by
  simp only [poly4,shift4,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_four,Matrix.head_cons,Matrix.tail_cons]
  ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma poly4_nonneg (c : Fin 5→ℝ) (z : ℝ) (hz : 0 ≤ z) (hc : ∀ i,0 ≤ c i) :
    0 ≤ poly4 c z := by
  dsimp only [poly4]
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  positivity
end PutBernstein
namespace PutBernstein
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff00 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + p)*(((((-3:ℝ) + ((-45:ℝ)*(m)^(3:ℕ))) + (((-23:ℝ)*(n)^(2:ℕ)) + (((-20:ℝ)*(n)^(3:ℕ)) + ((-13:ℝ)*n)))) + ((((-10:ℝ)*(n)^(4:ℕ)) + (18*(m)^(4:ℕ))) + ((30*(m)^(2:ℕ)) + (((-195:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-165:ℝ)*n*(m)^(3:ℕ)))))) + (((((-60:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + (60*(m)^(3:ℕ)*(n)^(4:ℕ))) + ((60*(m)^(4:ℕ)*(n)^(4:ℕ)) + ((78*n*(m)^(4:ℕ)) + (100*(m)^(2:ℕ)*(n)^(4:ℕ))))) + (((120*(m)^(4:ℕ)*(n)^(3:ℕ)) + (130*n*(m)^(2:ℕ))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((200*(m)^(2:ℕ)*(n)^(3:ℕ)) + (230*(m)^(2:ℕ)*(n)^(2:ℕ)))))))), ((1:ℝ)/4*(1 + p)*(((((p)^(2:ℕ) + (p)^(4:ℕ)) + (((-4:ℝ)*(m)^(2:ℕ)) + ((-4:ℝ)*(m)^(4:ℕ)))) + (((2*(p)^(3:ℕ)) + (4*(m)^(3:ℕ))) + (((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-18:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ))))) + (((((-14:ℝ)*n*(m)^(2:ℕ)) + ((-14:ℝ)*n*(m)^(4:ℕ))) + (((-12:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-12:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))) + ((((-12:ℝ)*(m)^(4:ℕ)*(n)^(3:ℕ)) + (2*n*(p)^(2:ℕ))) + ((2*n*(p)^(4:ℕ)) + ((4*n*(p)^(3:ℕ)) + (8*n*(m)^(3:ℕ)))))))), 0, ((-1:ℝ)/2*(1 + p)*(1 + (2*n))*(p + ((-1:ℝ)*m))*(1 + (m + p)))],
    ![((-1:ℝ)/2*n*(m)^(2:ℕ)*(1 + n)*(1 + p)*(((3 + (((-6:ℝ)*m) + (3*(m)^(2:ℕ)))) + ((8*(n)^(3:ℕ)) + ((10*n) + (12*(n)^(2:ℕ))))) + ((((-16:ℝ)*m*n) + (((-12:ℝ)*m*(n)^(2:ℕ)) + (4*m*(n)^(3:ℕ)))) + ((8*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((10*n*(m)^(2:ℕ)) + (12*(m)^(2:ℕ)*(n)^(2:ℕ))))))), ((-1:ℝ)/3*n*(1 + n)*(1 + p)*(((p + (((-8:ℝ)*(m)^(3:ℕ)) + ((-4:ℝ)*m))) + ((2*(p)^(3:ℕ)) + ((3*(p)^(2:ℕ)) + (6*(m)^(2:ℕ))))) + ((((-18:ℝ)*n*(m)^(3:ℕ)) + (((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-9:ℝ)*m*n))) + (((-9:ℝ)*m*(n)^(2:ℕ)) + (((-9:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + (9*n*(m)^(2:ℕ))))))), 0, (2*n*(1 + n)*(1 + p)*(p + ((-1:ℝ)*m)))],
    ![((1:ℝ)/2*m*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + p)*(((1 + ((-3:ℝ)*m)) + ((2*n) + (2*(m)^(2:ℕ)))) + (((2*(n)^(2:ℕ)) + ((-6:ℝ)*m*n)) + ((4*n*(m)^(2:ℕ)) + (4*(m)^(2:ℕ)*(n)^(2:ℕ)))))), ((-3:ℝ)/2*m*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + p)*((-1:ℝ) + (m + (2*m*n)))), 0, 0]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff01 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + m)*(1 + p)*(1 + (2*m))*(1 + (n + (n)^(2:ℕ)))*((-1:ℝ) + ((3*m) + (3*(m)^(2:ℕ))))*(3 + ((10*n) + (10*(n)^(2:ℕ))))), ((1:ℝ)/4*(1 + p)*(1 + (2*n))*((((p)^(2:ℕ) + ((p)^(4:ℕ) + ((-8:ℝ)*(m)^(3:ℕ)))) + (((-4:ℝ)*(m)^(2:ℕ)) + (((-4:ℝ)*(m)^(4:ℕ)) + (2*(p)^(3:ℕ))))) + ((((-12:ℝ)*n*(m)^(3:ℕ)) + (((-12:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-6:ℝ)*n*(m)^(2:ℕ)))) + (((-6:ℝ)*n*(m)^(4:ℕ)) + (((-6:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-6:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ))))))), 0, ((-1:ℝ)/2*(1 + p)*(1 + (2*n))*(p + ((-1:ℝ)*m))*(1 + (m + p)))],
    ![((-1:ℝ)/2*n*(m)^(2:ℕ)*((1 + m))^(2:ℕ)*(1 + n)*(1 + p)*(1 + (2*n))*(3 + ((4*n) + (4*(n)^(2:ℕ))))), ((-1:ℝ)/3*n*(1 + n)*(1 + p)*(((p + (((-12:ℝ)*(m)^(2:ℕ)) + ((-8:ℝ)*(m)^(3:ℕ)))) + (((-4:ℝ)*m) + ((2*(p)^(3:ℕ)) + (3*(p)^(2:ℕ))))) + ((((-27:ℝ)*n*(m)^(2:ℕ)) + (((-27:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-18:ℝ)*n*(m)^(3:ℕ)))) + (((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-9:ℝ)*m*n) + ((-9:ℝ)*m*(n)^(2:ℕ))))))), 0, (2*n*(1 + n)*(1 + p)*(p + ((-1:ℝ)*m)))],
    ![((1:ℝ)/2*m*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + m)*(1 + p)*(1 + (2*m))*(1 + ((2*n) + (2*(n)^(2:ℕ))))), ((-3:ℝ)/2*m*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + m)*(1 + p)*(1 + (2*n))), 0, 0]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff10 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + p)*(((((-3:ℝ) + ((-45:ℝ)*(m)^(3:ℕ))) + (((-23:ℝ)*(n)^(2:ℕ)) + (((-20:ℝ)*(n)^(3:ℕ)) + ((-13:ℝ)*n)))) + ((((-10:ℝ)*(n)^(4:ℕ)) + (18*(m)^(4:ℕ))) + ((30*(m)^(2:ℕ)) + (((-195:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-165:ℝ)*n*(m)^(3:ℕ)))))) + (((((-60:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + (60*(m)^(3:ℕ)*(n)^(4:ℕ))) + ((60*(m)^(4:ℕ)*(n)^(4:ℕ)) + ((78*n*(m)^(4:ℕ)) + (100*(m)^(2:ℕ)*(n)^(4:ℕ))))) + (((120*(m)^(4:ℕ)*(n)^(3:ℕ)) + (130*n*(m)^(2:ℕ))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((200*(m)^(2:ℕ)*(n)^(3:ℕ)) + (230*(m)^(2:ℕ)*(n)^(2:ℕ)))))))), ((1:ℝ)/4*(1 + p)*(((((p)^(2:ℕ) + (p)^(4:ℕ)) + (((-4:ℝ)*(m)^(2:ℕ)) + (((-4:ℝ)*(m)^(4:ℕ)) + ((-4:ℝ)*(n)^(2:ℕ))))) + (((2*(p)^(3:ℕ)) + (4*(m)^(3:ℕ))) + (((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + (((-18:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((-14:ℝ)*n*(m)^(2:ℕ)))))) + (((((-14:ℝ)*n*(m)^(4:ℕ)) + ((-12:ℝ)*p*(n)^(2:ℕ))) + (((-12:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ)) + (((-12:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-12:ℝ)*(m)^(4:ℕ)*(n)^(3:ℕ))))) + ((((-12:ℝ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (((-4:ℝ)*(n)^(2:ℕ)*(p)^(3:ℕ)) + (2*n*(p)^(2:ℕ)))) + ((2*n*(p)^(4:ℕ)) + ((4*n*(p)^(3:ℕ)) + (8*n*(m)^(3:ℕ)))))))), 0, ((-1:ℝ)/2*(1 + p)*(((p + (p)^(2:ℕ)) + (((-1:ℝ)*m) + (((-1:ℝ)*(m)^(2:ℕ)) + ((-2:ℝ)*(n)^(2:ℕ))))) + ((((-2:ℝ)*m*n) + ((-2:ℝ)*n*(m)^(2:ℕ))) + (((-2:ℝ)*p*(n)^(2:ℕ)) + ((2*n*p) + (2*n*(p)^(2:ℕ)))))))],
    ![((-1:ℝ)/2*n*(m)^(2:ℕ)*(1 + n)*(1 + p)*(((3 + (((-6:ℝ)*m) + (3*(m)^(2:ℕ)))) + ((8*(n)^(3:ℕ)) + ((10*n) + (12*(n)^(2:ℕ))))) + ((((-16:ℝ)*m*n) + (((-12:ℝ)*m*(n)^(2:ℕ)) + (4*m*(n)^(3:ℕ)))) + ((8*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((10*n*(m)^(2:ℕ)) + (12*(m)^(2:ℕ)*(n)^(2:ℕ))))))), ((-1:ℝ)/3*n*(1 + n)*(1 + p)*(((p + (((-8:ℝ)*(m)^(3:ℕ)) + ((-6:ℝ)*n))) + ((((-4:ℝ)*m) + (2*(p)^(3:ℕ))) + ((3*(p)^(2:ℕ)) + (6*(m)^(2:ℕ))))) + (((((-18:ℝ)*n*(m)^(3:ℕ)) + ((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-12:ℝ)*n*p) + ((-9:ℝ)*m*n))) + ((((-9:ℝ)*m*(n)^(2:ℕ)) + ((-9:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ))) + (((-6:ℝ)*n*(p)^(2:ℕ)) + (9*n*(m)^(2:ℕ))))))), 0, (2*n*(1 + n)*(1 + p)*(p + (((-1:ℝ)*m) + ((-1:ℝ)*n))))],
    ![((1:ℝ)/2*m*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + p)*(((1 + ((-3:ℝ)*m)) + ((2*n) + (2*(m)^(2:ℕ)))) + (((2*(n)^(2:ℕ)) + ((-6:ℝ)*m*n)) + ((4*n*(m)^(2:ℕ)) + (4*(m)^(2:ℕ)*(n)^(2:ℕ)))))), ((-1:ℝ)/2*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + p)*((2 + ((-3:ℝ)*m)) + ((2*p) + ((3*(m)^(2:ℕ)) + (6*n*(m)^(2:ℕ)))))), 0, ((n)^(2:ℕ)*((1 + n))^(2:ℕ))]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff11 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + m)*(1 + p)*(1 + (2*m))*(1 + (n + (n)^(2:ℕ)))*((-1:ℝ) + ((3*m) + (3*(m)^(2:ℕ))))*(3 + ((10*n) + (10*(n)^(2:ℕ))))), ((1:ℝ)/4*(1 + p)*(((((p)^(2:ℕ) + (p)^(4:ℕ)) + (((-8:ℝ)*(m)^(3:ℕ)) + (((-4:ℝ)*(m)^(2:ℕ)) + ((-4:ℝ)*(m)^(4:ℕ))))) + ((((-4:ℝ)*(n)^(2:ℕ)) + ((2*(p)^(3:ℕ)) + ((-36:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)))) + (((-28:ℝ)*n*(m)^(3:ℕ)) + (((-24:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-18:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((-14:ℝ)*n*(m)^(2:ℕ))) + (((-14:ℝ)*n*(m)^(4:ℕ)) + (((-12:ℝ)*p*(n)^(2:ℕ)) + ((-12:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ))))) + ((((-12:ℝ)*(m)^(4:ℕ)*(n)^(3:ℕ)) + (((-12:ℝ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((-4:ℝ)*(n)^(2:ℕ)*(p)^(3:ℕ)))) + ((2*n*(p)^(2:ℕ)) + ((2*n*(p)^(4:ℕ)) + (4*n*(p)^(3:ℕ)))))))), 0, ((-1:ℝ)/2*(1 + p)*(((p + (p)^(2:ℕ)) + (((-1:ℝ)*m) + (((-1:ℝ)*(m)^(2:ℕ)) + ((-2:ℝ)*(n)^(2:ℕ))))) + ((((-2:ℝ)*m*n) + ((-2:ℝ)*n*(m)^(2:ℕ))) + (((-2:ℝ)*p*(n)^(2:ℕ)) + ((2*n*p) + (2*n*(p)^(2:ℕ)))))))],
    ![((-1:ℝ)/2*n*(m)^(2:ℕ)*((1 + m))^(2:ℕ)*(1 + n)*(1 + p)*(1 + (2*n))*(3 + ((4*n) + (4*(n)^(2:ℕ))))), ((-1:ℝ)/3*n*(1 + n)*(1 + p)*(((p + (((-12:ℝ)*(m)^(2:ℕ)) + ((-8:ℝ)*(m)^(3:ℕ)))) + ((((-6:ℝ)*n) + ((-4:ℝ)*m)) + ((2*(p)^(3:ℕ)) + (3*(p)^(2:ℕ))))) + (((((-27:ℝ)*n*(m)^(2:ℕ)) + ((-27:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ))) + (((-18:ℝ)*n*(m)^(3:ℕ)) + ((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)))) + ((((-12:ℝ)*n*p) + ((-9:ℝ)*m*n)) + (((-9:ℝ)*m*(n)^(2:ℕ)) + ((-6:ℝ)*n*(p)^(2:ℕ))))))), 0, (2*n*(1 + n)*(1 + p)*(p + (((-1:ℝ)*m) + ((-1:ℝ)*n))))],
    ![((1:ℝ)/2*m*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + m)*(1 + p)*(1 + (2*m))*(1 + ((2*n) + (2*(n)^(2:ℕ))))), ((-1:ℝ)/2*(n)^(2:ℕ)*((1 + n))^(2:ℕ)*(1 + p)*((2 + ((2*p) + (3*m))) + ((3*(m)^(2:ℕ)) + ((6*m*n) + (6*n*(m)^(2:ℕ)))))), 0, ((n)^(2:ℕ)*((1 + n))^(2:ℕ))]]

end PutBernstein
namespace PutGrind
open Lean.Grind.CommRing

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma grind_mon_nonneg (ctx : Context ℝ) (hc : ∀ i, 0 ≤ ctx.get i) (m : Mon) :
    0 ≤ m.denote ctx := by
  induction m with
  | unit => exact zero_le_one
  | mult pw m ih =>
    apply mul_nonneg _ ih
    rcases pw with ⟨x,k⟩
    cases k with
    | zero => exact zero_le_one
    | succ k =>
      cases k with
      | zero => exact hc x
      | succ k => exact pow_nonneg (hc x) _

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma grind_poly_nonneg (ctx : Context ℝ) (hc : ∀ i, 0 ≤ ctx.get i) (p : Poly)
    (hp : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) p = true) :
    0 ≤ p.denote ctx := by
  induction p with
  | num k =>
    have hk : 0 ≤ k := of_decide_eq_true hp
    exact Int.cast_nonneg hk
  | add k m p ih =>
    have hh := hp
    change ((decide (0 ≤ k)) &&
      (Poly.rec (fun k => decide (0 ≤ k)) (fun k _ _ ih => (decide (0 ≤ k)) && ih) p)) = true at hh
    obtain ⟨hk,hp⟩ := Bool.and_eq_true_iff.mp hh
    have hkn : 0 ≤ k := of_decide_eq_true hk
    have hm := grind_mon_nonneg ctx hc m
    have hi := ih hp
    simpa only [Poly.denote, Lean.Grind.Ring.zsmul_eq_intCast_mul] using
      add_nonneg (mul_nonneg (Int.cast_nonneg hkn) hm) hi

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma grind_expr_nonneg (ctx : Context ℝ) (hc : ∀ i, 0 ≤ ctx.get i) (e : Expr)
    (he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true) :
    0 ≤ e.denote ctx := by
  rw [← Expr.denote_toPoly]
  exact grind_poly_nonneg ctx hc e.toPoly he

end PutGrind
namespace PutBernstein
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def scaled00 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + p)*(((((-3:ℝ) + ((-45:ℝ)*(m)^(3:ℕ))) + (((-23:ℝ)*(n)^(2:ℕ)) + (((-20:ℝ)*(n)^(3:ℕ)) + ((-13:ℝ)*n)))) + ((((-10:ℝ)*(n)^(4:ℕ)) + (18*(m)^(4:ℕ))) + ((30*(m)^(2:ℕ)) + (((-195:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-165:ℝ)*n*(m)^(3:ℕ)))))) + (((((-60:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + (60*(m)^(3:ℕ)*(n)^(4:ℕ))) + ((60*(m)^(4:ℕ)*(n)^(4:ℕ)) + ((78*n*(m)^(4:ℕ)) + (100*(m)^(2:ℕ)*(n)^(4:ℕ))))) + (((120*(m)^(4:ℕ)*(n)^(3:ℕ)) + (130*n*(m)^(2:ℕ))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((200*(m)^(2:ℕ)*(n)^(3:ℕ)) + (230*(m)^(2:ℕ)*(n)^(2:ℕ)))))))), ((1:ℝ)/4*(1 + p)*(((((p)^(2:ℕ) + (p)^(4:ℕ)) + (((-4:ℝ)*(m)^(2:ℕ)) + ((-4:ℝ)*(m)^(4:ℕ)))) + (((2*(p)^(3:ℕ)) + (4*(m)^(3:ℕ))) + (((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-18:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ))))) + (((((-14:ℝ)*n*(m)^(2:ℕ)) + ((-14:ℝ)*n*(m)^(4:ℕ))) + (((-12:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-12:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))) + ((((-12:ℝ)*(m)^(4:ℕ)*(n)^(3:ℕ)) + (2*n*(p)^(2:ℕ))) + ((2*n*(p)^(4:ℕ)) + ((4*n*(p)^(3:ℕ)) + (8*n*(m)^(3:ℕ)))))))), 0, ((-1:ℝ)/2*(1 + p)*(1 + (2*n))*(p + ((-1:ℝ)*m))*(1 + (m + p)))],
    ![((-1:ℝ)/2*(m)^(2:ℕ)*(1 + p)*(((3 + (((-6:ℝ)*m) + (3*(m)^(2:ℕ)))) + ((8*(n)^(3:ℕ)) + ((10*n) + (12*(n)^(2:ℕ))))) + ((((-16:ℝ)*m*n) + (((-12:ℝ)*m*(n)^(2:ℕ)) + (4*m*(n)^(3:ℕ)))) + ((8*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((10*n*(m)^(2:ℕ)) + (12*(m)^(2:ℕ)*(n)^(2:ℕ))))))), ((-1:ℝ)/3*(1 + p)*(((p + (((-8:ℝ)*(m)^(3:ℕ)) + ((-4:ℝ)*m))) + ((2*(p)^(3:ℕ)) + ((3*(p)^(2:ℕ)) + (6*(m)^(2:ℕ))))) + ((((-18:ℝ)*n*(m)^(3:ℕ)) + (((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-9:ℝ)*m*n))) + (((-9:ℝ)*m*(n)^(2:ℕ)) + (((-9:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + (9*n*(m)^(2:ℕ))))))), 0, (2*(1 + p)*(p + ((-1:ℝ)*m)))],
    ![((1:ℝ)/2*m*(1 + p)*(((1 + ((-3:ℝ)*m)) + ((2*n) + (2*(m)^(2:ℕ)))) + (((2*(n)^(2:ℕ)) + ((-6:ℝ)*m*n)) + ((4*n*(m)^(2:ℕ)) + (4*(m)^(2:ℕ)*(n)^(2:ℕ)))))), ((-3:ℝ)/2*m*(1 + p)*((-1:ℝ) + (m + (2*m*n)))), 0, 0]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff_scale00 (n m p : ℝ) (i : Fin 3) (j : Fin 4) :
    coeff00 n m p i j=(n*(n+1))^i.val*scaled00 n m p i j := by
  fin_cases i <;> fin_cases j
  all_goals simp only [coeff00,scaled00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad00 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + p)*((((((-3:ℝ) + (((-45:ℝ)*(m)^(3:ℕ)) + ((-23:ℝ)*(n)^(2:ℕ)))) + (((-20:ℝ)*(n)^(3:ℕ)) + (((-13:ℝ)*n) + ((-10:ℝ)*(n)^(4:ℕ))))) + (((15*(p)^(2:ℕ)) + ((18*(m)^(4:ℕ)) + (30*(m)^(2:ℕ)))) + (((-195:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-165:ℝ)*n*(m)^(3:ℕ)) + ((-60:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))))) + (((((-45:ℝ)*m*p) + (((-45:ℝ)*m*(p)^(2:ℕ)) + ((-45:ℝ)*p*(m)^(3:ℕ)))) + ((30*(m)^(2:ℕ)*(p)^(2:ℕ)) + ((30*(n)^(4:ℕ)*(p)^(2:ℕ)) + (60*n*(p)^(2:ℕ))))) + (((60*(m)^(3:ℕ)*(n)^(4:ℕ)) + ((60*(m)^(4:ℕ)*(n)^(4:ℕ)) + (78*n*(m)^(4:ℕ)))) + ((90*p*(m)^(2:ℕ)) + ((90*(n)^(3:ℕ)*(p)^(2:ℕ)) + (100*(m)^(2:ℕ)*(n)^(4:ℕ))))))) + (((((105*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((120*(m)^(4:ℕ)*(n)^(3:ℕ)) + (130*n*(m)^(2:ℕ)))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((200*(m)^(2:ℕ)*(n)^(3:ℕ)) + (230*(m)^(2:ℕ)*(n)^(2:ℕ))))) + ((((-330:ℝ)*m*p*(n)^(2:ℕ)) + (((-330:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-300:ℝ)*m*p*(n)^(3:ℕ)))) + (((-300:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + (((-225:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((-195:ℝ)*m*n*p))))) + (((((-195:ℝ)*n*p*(m)^(3:ℕ)) + (((-180:ℝ)*m*n*(p)^(2:ℕ)) + ((-120:ℝ)*m*p*(n)^(4:ℕ)))) + (((-120:ℝ)*p*(m)^(3:ℕ)*(n)^(4:ℕ)) + (((-90:ℝ)*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((-60:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ))))) + (((60*(m)^(2:ℕ)*(n)^(4:ℕ)*(p)^(2:ℕ)) + ((120*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (120*p*(m)^(2:ℕ)*(n)^(3:ℕ)))) + (((180*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (210*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ))) + ((330*n*p*(m)^(2:ℕ)) + (420*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*((((((p)^(2:ℕ) + ((-12:ℝ)*(m)^(3:ℕ))) + ((5*(p)^(4:ℕ)) + (6*(p)^(3:ℕ)))) + (((12*(m)^(2:ℕ)) + (12*(m)^(4:ℕ))) + (((-32:ℝ)*p*(m)^(3:ℕ)) + ((-24:ℝ)*n*(m)^(3:ℕ))))) + (((((-18:ℝ)*m*(p)^(2:ℕ)) + ((-16:ℝ)*m*p)) + (((-2:ℝ)*n*(p)^(2:ℕ)) + (2*n*(p)^(4:ℕ)))) + (((18*(m)^(2:ℕ)*(p)^(2:ℕ)) + (24*p*(m)^(2:ℕ))) + ((36*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((36*(m)^(3:ℕ)*(n)^(3:ℕ)) + (36*(m)^(4:ℕ)*(n)^(3:ℕ))))))) + (((((42*n*(m)^(2:ℕ)) + (42*n*(m)^(4:ℕ))) + ((54*(m)^(2:ℕ)*(n)^(2:ℕ)) + (54*(m)^(4:ℕ)*(n)^(2:ℕ)))) + ((((-144:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-104:ℝ)*n*p*(m)^(3:ℕ))) + (((-72:ℝ)*m*p*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ))))) + (((((-52:ℝ)*m*n*p) + ((-36:ℝ)*m*n*(p)^(2:ℕ))) + (((-36:ℝ)*m*p*(n)^(3:ℕ)) + ((-36:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)))) + ((((-18:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ))) + ((60*n*p*(m)^(2:ℕ)) + ((72*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (90*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + (((-1:ℝ)*m) + ((-2:ℝ)*n))) + ((3*p) + (((-2:ℝ)*m*n) + (2*n*p)))))],
    ![((1:ℝ)/60*m*(1 + p)*((((((-6:ℝ) + (((-90:ℝ)*(m)^(3:ℕ)) + ((-46:ℝ)*(n)^(2:ℕ)))) + (((-40:ℝ)*(n)^(3:ℕ)) + (((-26:ℝ)*n) + ((-20:ℝ)*(n)^(4:ℕ))))) + (((36*(m)^(4:ℕ)) + ((60*(m)^(2:ℕ)) + ((-540:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)))) + ((((-375:ℝ)*n*(m)^(3:ℕ)) + ((-300:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ))) + (((-180:ℝ)*m*(n)^(3:ℕ)) + ((-150:ℝ)*m*(n)^(2:ℕ)))))) + (((((-120:ℝ)*m*(n)^(4:ℕ)) + (((-45:ℝ)*m*n) + ((-45:ℝ)*m*p))) + (((-45:ℝ)*p*(m)^(3:ℕ)) + ((30*n*p) + (30*n*(p)^(2:ℕ))))) + (((60*p*(n)^(4:ℕ)) + ((60*(n)^(4:ℕ)*(p)^(2:ℕ)) + (90*p*(m)^(2:ℕ)))) + (((90*p*(n)^(2:ℕ)) + (90*(n)^(2:ℕ)*(p)^(2:ℕ))) + ((120*p*(n)^(3:ℕ)) + (120*(m)^(4:ℕ)*(n)^(4:ℕ))))))) + (((((120*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((140*(m)^(2:ℕ)*(n)^(4:ℕ)) + (156*n*(m)^(4:ℕ)))) + ((240*(m)^(4:ℕ)*(n)^(3:ℕ)) + ((276*(m)^(4:ℕ)*(n)^(2:ℕ)) + (350*n*(m)^(2:ℕ))))) + (((580*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((700*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-750:ℝ)*m*p*(n)^(2:ℕ)))) + ((((-660:ℝ)*m*p*(n)^(3:ℕ)) + ((-480:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-480:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-330:ℝ)*m*n*p))))) + (((((-270:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (((-240:ℝ)*m*p*(n)^(4:ℕ)) + ((-240:ℝ)*n*p*(m)^(3:ℕ)))) + (((-240:ℝ)*p*(m)^(3:ℕ)*(n)^(4:ℕ)) + (((-180:ℝ)*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((-90:ℝ)*m*n*(p)^(2:ℕ))))) + (((60*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + ((120*(m)^(2:ℕ)*(n)^(4:ℕ)*(p)^(2:ℕ)) + (180*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)))) + (((240*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (480*n*p*(m)^(2:ℕ))) + ((540*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + (840*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*((((((p)^(4:ℕ) + ((-1:ℝ)*(p)^(2:ℕ))) + (((-12:ℝ)*(m)^(3:ℕ)) + (12*(m)^(2:ℕ)))) + (((12*(m)^(4:ℕ)) + ((-40:ℝ)*n*(m)^(3:ℕ))) + (((-36:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-18:ℝ)*m*(n)^(2:ℕ)) + ((-18:ℝ)*m*(n)^(3:ℕ)))))) + (((((-16:ℝ)*p*(m)^(3:ℕ)) + ((-8:ℝ)*m*n)) + (((-8:ℝ)*m*p) + (2*n*p))) + (((2*n*(p)^(4:ℕ)) + (4*n*(p)^(2:ℕ))) + ((4*n*(p)^(3:ℕ)) + ((12*p*(m)^(2:ℕ)) + (18*(m)^(2:ℕ)*(n)^(3:ℕ))))))) + (((((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + (42*n*(m)^(4:ℕ))) + ((54*n*(m)^(2:ℕ)) + (54*(m)^(4:ℕ)*(n)^(2:ℕ)))) + (((72*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-108:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-72:ℝ)*m*p*(n)^(2:ℕ)) + (((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-68:ℝ)*n*p*(m)^(3:ℕ)))))) + (((((-52:ℝ)*m*n*p) + ((-36:ℝ)*m*p*(n)^(3:ℕ))) + (((-18:ℝ)*m*n*(p)^(2:ℕ)) + ((-18:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)))) + (((18*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ))) + ((54*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((60*n*p*(m)^(2:ℕ)) + (72*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + p) + (((-1:ℝ)*m) + (((-2:ℝ)*m*n) + (2*n*p)))))],
    ![((1:ℝ)/30*m*(1 + p)*((((((-3:ℝ) + ((-45:ℝ)*(m)^(3:ℕ))) + (((-13:ℝ)*n) + (((-8:ℝ)*(n)^(2:ℕ)) + (10*(n)^(3:ℕ))))) + (((18*(m)^(4:ℕ)) + ((20*(n)^(4:ℕ)) + (30*(m)^(2:ℕ)))) + (((-345:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-270:ℝ)*m*(n)^(3:ℕ)) + ((-240:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))))) + (((((-210:ℝ)*n*(m)^(3:ℕ)) + (((-195:ℝ)*m*(n)^(2:ℕ)) + ((-120:ℝ)*m*(n)^(4:ℕ)))) + (((-60:ℝ)*(m)^(3:ℕ)*(n)^(4:ℕ)) + (((-45:ℝ)*m*n) + (15*(n)^(2:ℕ)*(p)^(2:ℕ))))) + (((30*p*(n)^(2:ℕ)) + ((30*(n)^(3:ℕ)*(p)^(2:ℕ)) + (30*(n)^(4:ℕ)*(p)^(2:ℕ)))) + ((60*p*(n)^(3:ℕ)) + ((60*p*(n)^(4:ℕ)) + (60*(m)^(4:ℕ)*(n)^(4:ℕ))))))) + (((((78*n*(m)^(4:ℕ)) + ((100*(m)^(2:ℕ)*(n)^(4:ℕ)) + (120*(m)^(4:ℕ)*(n)^(3:ℕ)))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((220*n*(m)^(2:ℕ)) + (440*(m)^(2:ℕ)*(n)^(3:ℕ))))) + (((500*(m)^(2:ℕ)*(n)^(2:ℕ)) + (((-360:ℝ)*m*p*(n)^(3:ℕ)) + ((-240:ℝ)*m*p*(n)^(2:ℕ)))) + (((-180:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + (((-150:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-120:ℝ)*m*p*(n)^(4:ℕ)))))) + (((((-120:ℝ)*p*(m)^(3:ℕ)*(n)^(4:ℕ)) + (((-90:ℝ)*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((-45:ℝ)*m*n*p))) + (((-45:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (((-45:ℝ)*n*p*(m)^(3:ℕ)) + (30*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ))))) + (((60*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + ((60*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (60*(m)^(2:ℕ)*(n)^(4:ℕ)*(p)^(2:ℕ)))) + ((90*n*p*(m)^(2:ℕ)) + ((300*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + (300*p*(m)^(2:ℕ)*(n)^(3:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(((((((-12:ℝ)*(m)^(3:ℕ)) + ((-6:ℝ)*(p)^(3:ℕ))) + (((-3:ℝ)*(p)^(2:ℕ)) + ((-3:ℝ)*(p)^(4:ℕ)))) + (((12*(m)^(2:ℕ)) + (12*(m)^(4:ℕ))) + (((-72:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-56:ℝ)*n*(m)^(3:ℕ))))) + (((((-54:ℝ)*m*(n)^(2:ℕ)) + ((-36:ℝ)*m*(n)^(3:ℕ))) + (((-36:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-16:ℝ)*m*n))) + (((2*n*(p)^(4:ℕ)) + (4*n*p)) + ((8*n*(p)^(3:ℕ)) + ((10*n*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ))))))) + (((((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + (42*n*(m)^(4:ℕ))) + ((54*(m)^(4:ℕ)*(n)^(2:ℕ)) + (66*n*(m)^(2:ℕ)))) + (((108*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-72:ℝ)*m*p*(n)^(2:ℕ))) + (((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ))))) + (((((-36:ℝ)*m*p*(n)^(3:ℕ)) + ((-32:ℝ)*n*p*(m)^(3:ℕ))) + (((-18:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((-16:ℝ)*m*n*p))) + (((18*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (24*n*p*(m)^(2:ℕ))) + ((36*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (72*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + (((-1:ℝ)*m) + ((-1:ℝ)*p))) + ((2*n) + (((-2:ℝ)*m*n) + (2*n*p)))))]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad_identity00 (n m p : ℝ) :
    quadCoeffs (scaled00 n m p) ((p*(1 + n))) ((n + ((-1:ℝ)*p)))=quad00 n m p := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [quadCoeffs,scaled00,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_00_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 0) ((m*n)) (m) 0=
      ((m*(1 + p))/60)*((((-6:ℝ)+(30*(p^(2:ℕ))))+(m*((m*((60+(m*(((-90:ℝ)+((-90:ℝ)*p))+(36*m))))+(p*(180+(60*p)))))+(p*((-90:ℝ)+((-90:ℝ)*p))))))+(n*((((-26:ℝ)+(m*((m*((200+(m*(((-270:ℝ)+((-230:ℝ)*p))+(96*m))))+(p*(540+(150*p)))))+(p*((-310:ℝ)+((-270:ℝ)*p))))))+(n*((((-46:ℝ)+(m*((m*((250+(m*(((-270:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(540+(60*p)))))+(p*((-400:ℝ)+((-270:ℝ)*p))))))+(n*((((-40:ℝ)+(180*(p^(2:ℕ))))+(m*((m*((130+((-90:ℝ)*m))+(210*p)))+(p*((-240:ℝ)+((-90:ℝ)*p))))))+(n*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m))))))))+((p^(2:ℕ))*(220+((-10:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*(115+(p*((-30:ℝ)+((-25:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_00_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 0 := by
  rw [quad_identity00,b000_00_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-6)) (M (C 30) (P ep 2))) (M em (A (M em (A (A (C 60) (M em (A (A (C (-90)) (M (C (-90)) ep)) (M (C 36) em)))) (M ep (A (C 180) (M (C 60) ep))))) (M ep (A (C (-90)) (M (C (-90)) ep)))))) (M en (A (A (A (C (-26)) (M em (A (M em (A (A (C 200) (M em (A (A (C (-270)) (M (C (-230)) ep)) (M (C 96) em)))) (M ep (A (C 540) (M (C 150) ep))))) (M ep (A (C (-310)) (M (C (-270)) ep)))))) (M en (A (A (A (C (-46)) (M em (A (M em (A (A (C 250) (M em (A (A (C (-270)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 540) (M (C 60) ep))))) (M ep (A (C (-400)) (M (C (-270)) ep)))))) (M en (A (A (A (C (-40)) (M (C 180) (P ep 2))) (M em (A (M em (A (A (C 130) (M (C (-90)) em)) (M (C 210) ep))) (M ep (A (C (-240)) (M (C (-90)) ep)))))) (M en (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em)))))))) (M (P ep 2) (A (C 220) (M (C (-10)) (P ep 2))))))) (M (P ep 2) (A (C 115) (M ep (A (C (-30)) (M (C (-25)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_01_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 0) ((m*n)) (m) 1=
      ((m*(1 + p))/180)*((((-18:ℝ)+(m*((m*((120+(m*(((-210:ℝ)+((-110:ℝ)*p))+(48*m))))+(p*(420+(90*p)))))+(p*((-190:ℝ)+((-180:ℝ)*p))))))+(n*((((-78:ℝ)+(m*((m*((390+(m*(((-690:ℝ)+((-170:ℝ)*p))+(78*m))))+(p*(1320+(90*p)))))+(p*((-670:ℝ)+((-630:ℝ)*p))))))+(n*((((-138:ℝ)+(m*((m*((480+(1530*p))+(m*(((-720:ℝ)+((-60:ℝ)*p))+(18*m)))))+(p*((-840:ℝ)+((-720:ℝ)*p))))))+(n*((((-120:ℝ)+(540*(p^(2:ℕ))))+(m*((m*((210+((-270:ℝ)*m))+(630*p)))+(p*((-540:ℝ)+((-270:ℝ)*p))))))+(n*(((-60:ℝ)+(180*(p^(2:ℕ))))+(m*(((-180:ℝ)*p)+(60*m))))))))+((p^(2:ℕ))*(660+((-30:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*(355+(p*((-90:ℝ)+((-85:ℝ)*p))))))))+((p^(2:ℕ))*(85+(p*((-30:ℝ)+((-25:ℝ)*p)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_01_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 1 := by
  rw [quad_identity00,b000_01_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M em (A (M em (A (A (C 120) (M em (A (A (C (-210)) (M (C (-110)) ep)) (M (C 48) em)))) (M ep (A (C 420) (M (C 90) ep))))) (M ep (A (C (-190)) (M (C (-180)) ep)))))) (M en (A (A (A (C (-78)) (M em (A (M em (A (A (C 390) (M em (A (A (C (-690)) (M (C (-170)) ep)) (M (C 78) em)))) (M ep (A (C 1320) (M (C 90) ep))))) (M ep (A (C (-670)) (M (C (-630)) ep)))))) (M en (A (A (A (C (-138)) (M em (A (M em (A (A (C 480) (M (C 1530) ep)) (M em (A (A (C (-720)) (M (C (-60)) ep)) (M (C 18) em))))) (M ep (A (C (-840)) (M (C (-720)) ep)))))) (M en (A (A (A (C (-120)) (M (C 540) (P ep 2))) (M em (A (M em (A (A (C 210) (M (C (-270)) em)) (M (C 630) ep))) (M ep (A (C (-540)) (M (C (-270)) ep)))))) (M en (A (A (C (-60)) (M (C 180) (P ep 2))) (M em (A (M (C (-180)) ep) (M (C 60) em)))))))) (M (P ep 2) (A (C 660) (M (C (-30)) (P ep 2))))))) (M (P ep 2) (A (C 355) (M ep (A (C (-90)) (M (C (-85)) ep)))))))) (M (P ep 2) (A (C 85) (M ep (A (C (-30)) (M (C (-25)) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_02_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 0) ((m*n)) (m) 2=
      ((m*(1 + p))/180)*((((-18:ℝ)+(m*((m*((60+(300*p))+(m*(((-150:ℝ)+((-12:ℝ)*m))+(50*p)))))+(p*((-110:ℝ)+((-90:ℝ)*p))))))+(n*((((-78:ℝ)+(m*((m*((180+(930*p))+(m*(((-480:ℝ)+((-42:ℝ)*m))+((-10:ℝ)*p)))))+(p*((-410:ℝ)+((-450:ℝ)*p))))))+(n*((((-138:ℝ)+(m*((m*((210+(1260*p))+(m*(((-450:ℝ)+((-60:ℝ)*p))+(18*m)))))+(p*((-480:ℝ)+((-630:ℝ)*p))))))+(n*((((-120:ℝ)+(540*(p^(2:ℕ))))+(m*((m*((30+((-270:ℝ)*m))+(630*p)))+(p*((-360:ℝ)+((-270:ℝ)*p))))))+(n*(((-60:ℝ)+(180*(p^(2:ℕ))))+(m*(((-180:ℝ)*p)+(60*m))))))))+((p^(2:ℕ))*(660+((-30:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*(365+(p*((-90:ℝ)+((-95:ℝ)*p))))))))+((p^(2:ℕ))*(80+(p*((-60:ℝ)+((-50:ℝ)*p)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_02_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 2 := by
  rw [quad_identity00,b000_02_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M em (A (M em (A (A (C 60) (M (C 300) ep)) (M em (A (A (C (-150)) (M (C (-12)) em)) (M (C 50) ep))))) (M ep (A (C (-110)) (M (C (-90)) ep)))))) (M en (A (A (A (C (-78)) (M em (A (M em (A (A (C 180) (M (C 930) ep)) (M em (A (A (C (-480)) (M (C (-42)) em)) (M (C (-10)) ep))))) (M ep (A (C (-410)) (M (C (-450)) ep)))))) (M en (A (A (A (C (-138)) (M em (A (M em (A (A (C 210) (M (C 1260) ep)) (M em (A (A (C (-450)) (M (C (-60)) ep)) (M (C 18) em))))) (M ep (A (C (-480)) (M (C (-630)) ep)))))) (M en (A (A (A (C (-120)) (M (C 540) (P ep 2))) (M em (A (M em (A (A (C 30) (M (C (-270)) em)) (M (C 630) ep))) (M ep (A (C (-360)) (M (C (-270)) ep)))))) (M en (A (A (C (-60)) (M (C 180) (P ep 2))) (M em (A (M (C (-180)) ep) (M (C 60) em)))))))) (M (P ep 2) (A (C 660) (M (C (-30)) (P ep 2))))))) (M (P ep 2) (A (C 365) (M ep (A (C (-90)) (M (C (-95)) ep)))))))) (M (P ep 2) (A (C 80) (M ep (A (C (-60)) (M (C (-50)) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_03_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 0) ((m*n)) (m) 3=
      ((m*(1 + p))/60)*((((-6:ℝ)+(m*(((-10:ℝ)*p)+(m*((m*(((-50:ℝ)*p)+(6*m)))+(p*(30+(60*p))))))))+(n*((((-26:ℝ)+(m*((m*(((-10:ℝ)+(m*(((-190:ℝ)*p)+(36*m))))+(p*(90+(120*p)))))+(p*((-50:ℝ)+((-90:ℝ)*p))))))+(n*((((-46:ℝ)+(m*((m*(((-20:ℝ)+(m*(((-140:ℝ)*p)+(66*m))))+(p*(270+(60*p)))))+(p*((-40:ℝ)+((-180:ℝ)*p))))))+(n*((((-40:ℝ)+(180*(p^(2:ℕ))))+(m*((m*(((-50:ℝ)+((-90:ℝ)*m))+(210*p)))+(p*((-60:ℝ)+((-90:ℝ)*p))))))+(n*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m))))))))+((p^(2:ℕ))*(220+((-10:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*(125+(p*((-30:ℝ)+((-35:ℝ)*p))))))))+((p^(2:ℕ))*(25+(p*((-30:ℝ)+((-25:ℝ)*p)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_03_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 3 := by
  rw [quad_identity00,b000_03_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-6)) (M em (A (M (C (-10)) ep) (M em (A (M em (A (M (C (-50)) ep) (M (C 6) em))) (M ep (A (C 30) (M (C 60) ep)))))))) (M en (A (A (A (C (-26)) (M em (A (M em (A (A (C (-10)) (M em (A (M (C (-190)) ep) (M (C 36) em)))) (M ep (A (C 90) (M (C 120) ep))))) (M ep (A (C (-50)) (M (C (-90)) ep)))))) (M en (A (A (A (C (-46)) (M em (A (M em (A (A (C (-20)) (M em (A (M (C (-140)) ep) (M (C 66) em)))) (M ep (A (C 270) (M (C 60) ep))))) (M ep (A (C (-40)) (M (C (-180)) ep)))))) (M en (A (A (A (C (-40)) (M (C 180) (P ep 2))) (M em (A (M em (A (A (C (-50)) (M (C (-90)) em)) (M (C 210) ep))) (M ep (A (C (-60)) (M (C (-90)) ep)))))) (M en (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em)))))))) (M (P ep 2) (A (C 220) (M (C (-10)) (P ep 2))))))) (M (P ep 2) (A (C 125) (M ep (A (C (-30)) (M (C (-35)) ep)))))))) (M (P ep 2) (A (C 25) (M ep (A (C (-30)) (M (C (-25)) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_10_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 1) ((m*n)) (m) 0=
      ((m*(1 + p))/60)*(((-6:ℝ)+(m*(((-45:ℝ)*p)+(m*((60+(90*p))+(m*(((-90:ℝ)+((-45:ℝ)*p))+(36*m))))))))+(n*((((-26:ℝ)+(m*(((-45:ℝ)+(m*((290+(m*(((-315:ℝ)+((-160:ℝ)*p))+(96*m))))+(p*(420+(60*p))))))+(p*((-290:ℝ)+((-90:ℝ)*p))))))+(n*((((-46:ℝ)+(m*(((-110:ℝ)+(m*((430+(m*(((-340:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(540+(90*p))))))+(p*((-490:ℝ)+((-180:ℝ)*p))))))+(n*((((-40:ℝ)+(m*(((-90:ℝ)+(m*((220+((-90:ℝ)*m))+(150*p))))+(p*((-300:ℝ)+((-90:ℝ)*p))))))+(n*(((-20:ℝ)+(m*(((-30:ℝ)+((-60:ℝ)*p))+(50*m))))+(p*(60+(60*p))))))+(p*(120+(120*p))))))+(p*(80+(p*(70+(p*((-20:ℝ)+((-10:ℝ)*p))))))))))+(p*(30+(p*(35+((-5:ℝ)*(p^(2:ℕ)))))))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_10_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 0 := by
  rw [quad_identity00,b000_10_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (C (-6)) (M em (A (M (C (-45)) ep) (M em (A (A (C 60) (M (C 90) ep)) (M em (A (A (C (-90)) (M (C (-45)) ep)) (M (C 36) em)))))))) (M en (A (A (A (C (-26)) (M em (A (A (C (-45)) (M em (A (A (C 290) (M em (A (A (C (-315)) (M (C (-160)) ep)) (M (C 96) em)))) (M ep (A (C 420) (M (C 60) ep)))))) (M ep (A (C (-290)) (M (C (-90)) ep)))))) (M en (A (A (A (C (-46)) (M em (A (A (C (-110)) (M em (A (A (C 430) (M em (A (A (C (-340)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 540) (M (C 90) ep)))))) (M ep (A (C (-490)) (M (C (-180)) ep)))))) (M en (A (A (A (C (-40)) (M em (A (A (C (-90)) (M em (A (A (C 220) (M (C (-90)) em)) (M (C 150) ep)))) (M ep (A (C (-300)) (M (C (-90)) ep)))))) (M en (A (A (C (-20)) (M em (A (A (C (-30)) (M (C (-60)) ep)) (M (C 50) em)))) (M ep (A (C 60) (M (C 60) ep)))))) (M ep (A (C 120) (M (C 120) ep)))))) (M ep (A (C 80) (M ep (A (C 70) (M ep (A (C (-20)) (M (C (-10)) ep)))))))))) (M ep (A (C 30) (M ep (A (C 35) (M (C (-5)) (P ep 2)))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_11_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 1) ((m*n)) (m) 1=
      ((m*(1 + p))/180)*((((-18:ℝ)+(m*(((-95:ℝ)*p)+(m*((120+(210*p))+(m*(((-210:ℝ)+((-55:ℝ)*p))+(48*m))))))))+(n*((((-78:ℝ)+(m*(((-95:ℝ)+(m*((600+(m*(((-745:ℝ)+((-140:ℝ)*p))+(78*m))))+(p*(960+(90*p))))))+(p*((-610:ℝ)+((-180:ℝ)*p))))))+(n*((((-138:ℝ)+(m*(((-240:ℝ)+(m*((930+(m*(((-750:ℝ)+((-60:ℝ)*p))+(18*m))))+(p*(1170+(90*p))))))+(p*((-1110:ℝ)+((-450:ℝ)*p))))))+(n*((((-120:ℝ)+(m*(((-180:ℝ)+(m*((570+((-270:ℝ)*m))+(450*p))))+(p*((-720:ℝ)+((-270:ℝ)*p))))))+(n*(((-60:ℝ)+(m*(((-90:ℝ)+((-180:ℝ)*p))+(150*m))))+(p*(180+(180*p))))))+(p*(360+(360*p))))))+(p*(240+(p*(210+(p*((-60:ℝ)+((-30:ℝ)*p))))))))))+(p*(80+(p*(85+(p*((-20:ℝ)+((-25:ℝ)*p))))))))))+((p^(2:ℕ))*(5+((-5:ℝ)*(p^(2:ℕ)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_11_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 1 := by
  rw [quad_identity00,b000_11_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M em (A (M (C (-95)) ep) (M em (A (A (C 120) (M (C 210) ep)) (M em (A (A (C (-210)) (M (C (-55)) ep)) (M (C 48) em)))))))) (M en (A (A (A (C (-78)) (M em (A (A (C (-95)) (M em (A (A (C 600) (M em (A (A (C (-745)) (M (C (-140)) ep)) (M (C 78) em)))) (M ep (A (C 960) (M (C 90) ep)))))) (M ep (A (C (-610)) (M (C (-180)) ep)))))) (M en (A (A (A (C (-138)) (M em (A (A (C (-240)) (M em (A (A (C 930) (M em (A (A (C (-750)) (M (C (-60)) ep)) (M (C 18) em)))) (M ep (A (C 1170) (M (C 90) ep)))))) (M ep (A (C (-1110)) (M (C (-450)) ep)))))) (M en (A (A (A (C (-120)) (M em (A (A (C (-180)) (M em (A (A (C 570) (M (C (-270)) em)) (M (C 450) ep)))) (M ep (A (C (-720)) (M (C (-270)) ep)))))) (M en (A (A (C (-60)) (M em (A (A (C (-90)) (M (C (-180)) ep)) (M (C 150) em)))) (M ep (A (C 180) (M (C 180) ep)))))) (M ep (A (C 360) (M (C 360) ep)))))) (M ep (A (C 240) (M ep (A (C 210) (M ep (A (C (-60)) (M (C (-30)) ep)))))))))) (M ep (A (C 80) (M ep (A (C 85) (M ep (A (C (-20)) (M (C (-25)) ep)))))))))) (M (P ep 2) (A (C 5) (M (C (-5)) (P ep 2)))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_12_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 1) ((m*n)) (m) 2=
      ((m*(1 + p))/180)*((((-18:ℝ)+(m*(((-55:ℝ)*p)+(m*((60+(150*p))+(m*(((-150:ℝ)+((-12:ℝ)*m))+(25*p))))))))+(n*((((-78:ℝ)+(m*(((-55:ℝ)+(m*((330+(m*(((-455:ℝ)+((-42:ℝ)*m))+(20*p))))+(p*(570+(90*p))))))+(p*((-350:ℝ)+((-90:ℝ)*p))))))+(n*((((-138:ℝ)+(m*(((-150:ℝ)+(m*((570+(m*(((-480:ℝ)+((-60:ℝ)*p))+(18*m))))+(p*(720+(90*p))))))+(p*((-750:ℝ)+((-360:ℝ)*p))))))+(n*((((-120:ℝ)+(m*(((-90:ℝ)+(m*((480+((-270:ℝ)*m))+(450*p))))+(p*((-540:ℝ)+((-270:ℝ)*p))))))+(n*(((-60:ℝ)+(m*(((-90:ℝ)+((-180:ℝ)*p))+(150*m))))+(p*(180+(180*p))))))+(p*(360+(360*p))))))+(p*(240+(p*(210+(p*((-60:ℝ)+((-30:ℝ)*p))))))))))+(p*(70+(p*(65+(p*((-40:ℝ)+((-35:ℝ)*p))))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_12_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 2 := by
  rw [quad_identity00,b000_12_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M em (A (M (C (-55)) ep) (M em (A (A (C 60) (M (C 150) ep)) (M em (A (A (C (-150)) (M (C (-12)) em)) (M (C 25) ep)))))))) (M en (A (A (A (C (-78)) (M em (A (A (C (-55)) (M em (A (A (C 330) (M em (A (A (C (-455)) (M (C (-42)) em)) (M (C 20) ep)))) (M ep (A (C 570) (M (C 90) ep)))))) (M ep (A (C (-350)) (M (C (-90)) ep)))))) (M en (A (A (A (C (-138)) (M em (A (A (C (-150)) (M em (A (A (C 570) (M em (A (A (C (-480)) (M (C (-60)) ep)) (M (C 18) em)))) (M ep (A (C 720) (M (C 90) ep)))))) (M ep (A (C (-750)) (M (C (-360)) ep)))))) (M en (A (A (A (C (-120)) (M em (A (A (C (-90)) (M em (A (A (C 480) (M (C (-270)) em)) (M (C 450) ep)))) (M ep (A (C (-540)) (M (C (-270)) ep)))))) (M en (A (A (C (-60)) (M em (A (A (C (-90)) (M (C (-180)) ep)) (M (C 150) em)))) (M ep (A (C 180) (M (C 180) ep)))))) (M ep (A (C 360) (M (C 360) ep)))))) (M ep (A (C 240) (M ep (A (C 210) (M ep (A (C (-60)) (M (C (-30)) ep)))))))))) (M ep (A (C 70) (M ep (A (C 65) (M ep (A (C (-40)) (M (C (-35)) ep)))))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_13_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 1) ((m*n)) (m) 3=
      ((m*(1 + p))/60)*((((-6:ℝ)+(m*(((-5:ℝ)*p)+(m*((30*(p^(2:ℕ)))+(m*(((-25:ℝ)*p)+(6*m))))))))+(n*((((-26:ℝ)+(m*(((-5:ℝ)+((-30:ℝ)*p))+(m*((20+(m*(((-25:ℝ)+((-120:ℝ)*p))+(36*m))))+(p*(30+(120*p))))))))+(n*((((-46:ℝ)+(m*(((-20:ℝ)+(m*((70+(m*(((-70:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(90+(90*p))))))+(p*((-130:ℝ)+((-90:ℝ)*p))))))+(n*((((-40:ℝ)+(m*((m*((130+((-90:ℝ)*m))+(150*p)))+(p*((-120:ℝ)+((-90:ℝ)*p))))))+(n*(((-20:ℝ)+(m*(((-30:ℝ)+((-60:ℝ)*p))+(50*m))))+(p*(60+(60*p))))))+(p*(120+(120*p))))))+(p*(80+(p*(70+(p*((-20:ℝ)+((-10:ℝ)*p))))))))))+(p*(20+(p*(15+(p*((-20:ℝ)+((-15:ℝ)*p))))))))))+((p^(2:ℕ))*(5+((-5:ℝ)*(p^(2:ℕ)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_13_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 3 := by
  rw [quad_identity00,b000_13_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-6)) (M em (A (M (C (-5)) ep) (M em (A (M (C 30) (P ep 2)) (M em (A (M (C (-25)) ep) (M (C 6) em)))))))) (M en (A (A (A (C (-26)) (M em (A (A (C (-5)) (M (C (-30)) ep)) (M em (A (A (C 20) (M em (A (A (C (-25)) (M (C (-120)) ep)) (M (C 36) em)))) (M ep (A (C 30) (M (C 120) ep)))))))) (M en (A (A (A (C (-46)) (M em (A (A (C (-20)) (M em (A (A (C 70) (M em (A (A (C (-70)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C (-130)) (M (C (-90)) ep)))))) (M en (A (A (A (C (-40)) (M em (A (M em (A (A (C 130) (M (C (-90)) em)) (M (C 150) ep))) (M ep (A (C (-120)) (M (C (-90)) ep)))))) (M en (A (A (C (-20)) (M em (A (A (C (-30)) (M (C (-60)) ep)) (M (C 50) em)))) (M ep (A (C 60) (M (C 60) ep)))))) (M ep (A (C 120) (M (C 120) ep)))))) (M ep (A (C 80) (M ep (A (C 70) (M ep (A (C (-20)) (M (C (-10)) ep)))))))))) (M ep (A (C 20) (M ep (A (C 15) (M ep (A (C (-20)) (M (C (-15)) ep)))))))))) (M (P ep 2) (A (C 5) (M (C (-5)) (P ep 2)))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_20_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 2) ((m*n)) (m) 0=
      ((m*(1 + p))/60)*(((-6:ℝ)+(n*((((-26:ℝ)+(m*(((-90:ℝ)+((-90:ℝ)*p))+(m*((380+(180*p))+(m*(((-360:ℝ)+((-90:ℝ)*p))+(96*m))))))))+(n*((((-16:ℝ)+(m*(((-310:ℝ)+(m*((670+(m*(((-410:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(480+(60*p))))))+(p*((-400:ℝ)+((-90:ℝ)*p))))))+(n*(((20+(m*(((-270:ℝ)+(m*((340+((-90:ℝ)*m))+(210*p))))+(p*((-360:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(120+(60*p))))))+(p*(40+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p))))))))+((m^(2:ℕ))*(60+(m*((-90:ℝ)+(36*m)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_20_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 0 := by
  rw [quad_identity00,b000_20_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (C (-6)) (M en (A (A (A (C (-26)) (M em (A (A (C (-90)) (M (C (-90)) ep)) (M em (A (A (C 380) (M (C 180) ep)) (M em (A (A (C (-360)) (M (C (-90)) ep)) (M (C 96) em)))))))) (M en (A (A (A (C (-16)) (M em (A (A (C (-310)) (M em (A (A (C 670) (M em (A (A (C (-410)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 480) (M (C 60) ep)))))) (M ep (A (C (-400)) (M (C (-90)) ep)))))) (M en (A (A (A (C 20) (M em (A (A (C (-270)) (M em (A (A (C 340) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-360)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 40) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep)))))))) (M (P em 2) (A (C 60) (M em (A (C (-90)) (M (C 36) em))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_21_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 2) ((m*n)) (m) 1=
      ((m*(1 + p))/180)*((((-18:ℝ)+(n*((((-78:ℝ)+(m*(((-190:ℝ)+((-190:ℝ)*p))+(m*((810+(420*p))+(m*(((-800:ℝ)+((-110:ℝ)*p))+(78*m))))))))+(n*((((-48:ℝ)+(m*(((-660:ℝ)+(m*((1470+(990*p))+(m*(((-780:ℝ)+((-60:ℝ)*p))+(18*m))))))+(p*((-840:ℝ)+((-180:ℝ)*p))))))+(n*(((60+(m*(((-630:ℝ)+(m*((840+((-270:ℝ)*m))+(630*p))))+(p*((-900:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(360+(180*p))))))+(p*(120+(p*((-60:ℝ)+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-5:ℝ)+(p*(50+(35*p))))))))))+((m^(2:ℕ))*(120+(m*((-210:ℝ)+(48*m))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_21_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 1 := by
  rw [quad_identity00,b000_21_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M en (A (A (A (C (-78)) (M em (A (A (C (-190)) (M (C (-190)) ep)) (M em (A (A (C 810) (M (C 420) ep)) (M em (A (A (C (-800)) (M (C (-110)) ep)) (M (C 78) em)))))))) (M en (A (A (A (C (-48)) (M em (A (A (C (-660)) (M em (A (A (C 1470) (M (C 990) ep)) (M em (A (A (C (-780)) (M (C (-60)) ep)) (M (C 18) em)))))) (M ep (A (C (-840)) (M (C (-180)) ep)))))) (M en (A (A (A (C 60) (M em (A (A (C (-630)) (M em (A (A (C 840) (M (C (-270)) em)) (M (C 630) ep)))) (M ep (A (C (-900)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 120) (M ep (A (C (-60)) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-5)) (M ep (A (C 50) (M (C 35) ep)))))))))) (M (P em 2) (A (C 120) (M em (A (C (-210)) (M (C 48) em)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_22_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 2) ((m*n)) (m) 2=
      ((m*(1 + p))/180)*((((-18:ℝ)+(n*((((-78:ℝ)+(m*(((-110:ℝ)+((-110:ℝ)*p))+(m*((480+(m*(((-430:ℝ)+((-42:ℝ)*m))+(50*p))))+(p*(210+((-90:ℝ)*p))))))))+(n*((((-48:ℝ)+(m*(((-390:ℝ)+(m*((930+(720*p))+(m*(((-510:ℝ)+((-60:ℝ)*p))+(18*m))))))+(p*((-480:ℝ)+((-90:ℝ)*p))))))+(n*(((60+(m*(((-450:ℝ)+(m*((660+((-270:ℝ)*m))+(630*p))))+(p*((-720:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(360+(180*p))))))+(p*(120+(p*((-60:ℝ)+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*((-40:ℝ)+(p*((-55:ℝ)+(p*(10+(25*p))))))))))+((m^(2:ℕ))*(60+(m*((-150:ℝ)+((-12:ℝ)*m))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_22_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 2 := by
  rw [quad_identity00,b000_22_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M en (A (A (A (C (-78)) (M em (A (A (C (-110)) (M (C (-110)) ep)) (M em (A (A (C 480) (M em (A (A (C (-430)) (M (C (-42)) em)) (M (C 50) ep)))) (M ep (A (C 210) (M (C (-90)) ep)))))))) (M en (A (A (A (C (-48)) (M em (A (A (C (-390)) (M em (A (A (C 930) (M (C 720) ep)) (M em (A (A (C (-510)) (M (C (-60)) ep)) (M (C 18) em)))))) (M ep (A (C (-480)) (M (C (-90)) ep)))))) (M en (A (A (A (C 60) (M em (A (A (C (-450)) (M em (A (A (C 660) (M (C (-270)) em)) (M (C 630) ep)))) (M ep (A (C (-720)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 120) (M ep (A (C (-60)) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C (-40)) (M ep (A (C (-55)) (M ep (A (C 10) (M (C 25) ep)))))))))) (M (P em 2) (A (C 60) (M em (A (C (-150)) (M (C (-12)) em)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_23_identity (n m p : ℝ) :
    cubicCoeffs (quad00 n m p 2) ((m*n)) (m) 3=
      ((m*(1 + p))/60)*((((-6:ℝ)+(n*((((-26:ℝ)+(m*(((-10:ℝ)+((-10:ℝ)*p))+(m*((50+(m*(((-50:ℝ)+((-50:ℝ)*p))+(36*m))))+(p*(30+((-30:ℝ)*p))))))))+(n*((((-16:ℝ)+(m*(((-40:ℝ)+((-40:ℝ)*p))+(m*((130+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(210+(60*p))))))))+(n*(((20+(m*(((-90:ℝ)+(m*((160+((-90:ℝ)*m))+(210*p))))+(p*((-180:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(120+(60*p))))))+(p*(40+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-35:ℝ)+(p*((-10:ℝ)+(5*p))))))))))+((m^(2:ℕ))*((6*(m^(2:ℕ)))+(p*((-30:ℝ)+((-30:ℝ)*p))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))) := by
  simp only [cubicCoeffs,cubic,quad00,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b000_23_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled00 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 3 := by
  rw [quad_identity00,b000_23_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-6)) (M en (A (A (A (C (-26)) (M em (A (A (C (-10)) (M (C (-10)) ep)) (M em (A (A (C 50) (M em (A (A (C (-50)) (M (C (-50)) ep)) (M (C 36) em)))) (M ep (A (C 30) (M (C (-30)) ep)))))))) (M en (A (A (A (C (-16)) (M em (A (A (C (-40)) (M (C (-40)) ep)) (M em (A (A (C 130) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 210) (M (C 60) ep)))))))) (M en (A (A (A (C 20) (M em (A (A (C (-90)) (M em (A (A (C 160) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-180)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 40) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-35)) (M ep (A (C (-10)) (M (C 5) ep)))))))))) (M (P em 2) (A (M (C 6) (P em 2)) (M ep (A (C (-30)) (M (C (-30)) ep)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_scaled_000_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (scaled00 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1 + (v+h+r+2)))+((v+h+r+2) + ((-1:ℝ)*(v+h+1)))*u) (((v+1)*(v+h+r+2))+(v+1)*w) := by
  apply eval_nonneg _ _ _ _ _ _ _ hu hU hw hW
  intro i j
  fin_cases i <;> fin_cases j
  · exact b000_00_nonneg v h r hv hh hr
  · exact b000_01_nonneg v h r hv hh hr
  · exact b000_02_nonneg v h r hv hh hr
  · exact b000_03_nonneg v h r hv hh hr
  · exact b000_10_nonneg v h r hv hh hr
  · exact b000_11_nonneg v h r hv hh hr
  · exact b000_12_nonneg v h r hv hh hr
  · exact b000_13_nonneg v h r hv hh hr
  · exact b000_20_nonneg v h r hv hh hr
  · exact b000_21_nonneg v h r hv hh hr
  · exact b000_22_nonneg v h r hv hh hr
  · exact b000_23_nonneg v h r hv hh hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_000_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (coeff00 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1/((v+h+r+2))^(1:ℕ)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u) (((v+1)*(v+h+r+2))+(v+1)*w) := by
  have hn : v+h+r+2≠0 := by positivity
  have hM : 1+(v+h+r+2)≠0 := by positivity
  rw [eval_scale _ _ _ (coeff_scale00 _ _ _)]
  have he : ((v+h+r+2)*((v+h+r+2)+1))*(((v+h+1)*(1/((v+h+r+2))^(1:ℕ)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u)=((v+h+1)*(1 + (v+h+r+2)))+((v+h+r+2) + ((-1:ℝ)*(v+h+1)))*u := by
    field_simp [hn,hM]
    <;> ring
  rw [he]
  exact eval_scaled_000_nonneg v h r u w hv hh hr hu hU hw hW

end PutBernstein

namespace PutBernstein
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def scaled01 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + m)*(1 + p)*(1 + (2*m))*(1 + (n + (n)^(2:ℕ)))*((-1:ℝ) + ((3*m) + (3*(m)^(2:ℕ))))*(3 + ((10*n) + (10*(n)^(2:ℕ))))), ((1:ℝ)/4*(1 + p)*(1 + (2*n))*((((p)^(2:ℕ) + ((p)^(4:ℕ) + ((-8:ℝ)*(m)^(3:ℕ)))) + (((-4:ℝ)*(m)^(2:ℕ)) + (((-4:ℝ)*(m)^(4:ℕ)) + (2*(p)^(3:ℕ))))) + ((((-12:ℝ)*n*(m)^(3:ℕ)) + (((-12:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-6:ℝ)*n*(m)^(2:ℕ)))) + (((-6:ℝ)*n*(m)^(4:ℕ)) + (((-6:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-6:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ))))))), 0, ((-1:ℝ)/2*(1 + p)*(1 + (2*n))*(p + ((-1:ℝ)*m))*(1 + (m + p)))],
    ![((-1:ℝ)/2*(m)^(2:ℕ)*((1 + m))^(2:ℕ)*(1 + p)*(1 + (2*n))*(3 + ((4*n) + (4*(n)^(2:ℕ))))), ((-1:ℝ)/3*(1 + p)*(((p + (((-12:ℝ)*(m)^(2:ℕ)) + ((-8:ℝ)*(m)^(3:ℕ)))) + (((-4:ℝ)*m) + ((2*(p)^(3:ℕ)) + (3*(p)^(2:ℕ))))) + ((((-27:ℝ)*n*(m)^(2:ℕ)) + (((-27:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-18:ℝ)*n*(m)^(3:ℕ)))) + (((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-9:ℝ)*m*n) + ((-9:ℝ)*m*(n)^(2:ℕ))))))), 0, (2*(1 + p)*(p + ((-1:ℝ)*m)))],
    ![((1:ℝ)/2*m*(1 + m)*(1 + p)*(1 + (2*m))*(1 + ((2*n) + (2*(n)^(2:ℕ))))), ((-3:ℝ)/2*m*(1 + m)*(1 + p)*(1 + (2*n))), 0, 0]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff_scale01 (n m p : ℝ) (i : Fin 3) (j : Fin 4) :
    coeff01 n m p i j=(n*(n+1))^i.val*scaled01 n m p i j := by
  fin_cases i <;> fin_cases j
  all_goals simp only [coeff01,scaled01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad01 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + m)*(1 + p)*((((((-3:ℝ) + ((-23:ℝ)*(n)^(2:ℕ))) + (((-20:ℝ)*(n)^(3:ℕ)) + (((-13:ℝ)*n) + ((-10:ℝ)*(n)^(4:ℕ))))) + (((3*m) + (15*(p)^(2:ℕ))) + ((18*(m)^(3:ℕ)) + ((27*(m)^(2:ℕ)) + ((-45:ℝ)*m*p))))) + (((((-45:ℝ)*p*(m)^(2:ℕ)) + (10*m*(n)^(4:ℕ))) + ((13*m*n) + ((20*m*(n)^(3:ℕ)) + (23*m*(n)^(2:ℕ))))) + (((30*m*(p)^(2:ℕ)) + (30*(n)^(4:ℕ)*(p)^(2:ℕ))) + ((60*n*(p)^(2:ℕ)) + ((60*(m)^(3:ℕ)*(n)^(4:ℕ)) + (78*n*(m)^(3:ℕ))))))) + (((((90*(m)^(2:ℕ)*(n)^(4:ℕ)) + (90*(n)^(3:ℕ)*(p)^(2:ℕ))) + ((105*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((117*n*(m)^(2:ℕ)) + (120*(m)^(3:ℕ)*(n)^(3:ℕ))))) + (((138*(m)^(3:ℕ)*(n)^(2:ℕ)) + (180*(m)^(2:ℕ)*(n)^(3:ℕ))) + ((207*(m)^(2:ℕ)*(n)^(2:ℕ)) + (((-330:ℝ)*m*p*(n)^(2:ℕ)) + ((-330:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-300:ℝ)*m*p*(n)^(3:ℕ)) + ((-300:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ))) + (((-195:ℝ)*m*n*p) + (((-195:ℝ)*n*p*(m)^(2:ℕ)) + ((-120:ℝ)*m*p*(n)^(4:ℕ))))) + ((((-120:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + (60*m*(n)^(4:ℕ)*(p)^(2:ℕ))) + ((120*m*n*(p)^(2:ℕ)) + ((180*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (210*m*(n)^(2:ℕ)*(p)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*((((((p)^(2:ℕ) + (5*(p)^(4:ℕ))) + ((6*(p)^(3:ℕ)) + (12*(m)^(2:ℕ)))) + (((12*(m)^(4:ℕ)) + (24*(m)^(3:ℕ))) + (((-48:ℝ)*p*(m)^(2:ℕ)) + (((-32:ℝ)*p*(m)^(3:ℕ)) + ((-16:ℝ)*m*p))))) + (((((-2:ℝ)*n*(p)^(2:ℕ)) + (2*n*(p)^(4:ℕ))) + ((18*m*(p)^(2:ℕ)) + (18*(m)^(2:ℕ)*(p)^(2:ℕ)))) + (((36*(m)^(2:ℕ)*(n)^(3:ℕ)) + (36*(m)^(4:ℕ)*(n)^(3:ℕ))) + ((42*n*(m)^(2:ℕ)) + ((42*n*(m)^(4:ℕ)) + (54*(m)^(2:ℕ)*(n)^(2:ℕ))))))) + (((((54*(m)^(4:ℕ)*(n)^(2:ℕ)) + (72*(m)^(3:ℕ)*(n)^(3:ℕ))) + ((84*n*(m)^(3:ℕ)) + (108*(m)^(3:ℕ)*(n)^(2:ℕ)))) + ((((-216:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-156:ℝ)*n*p*(m)^(2:ℕ))) + (((-144:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-108:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-104:ℝ)*n*p*(m)^(3:ℕ)))))) + (((((-72:ℝ)*m*p*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ))) + (((-52:ℝ)*m*n*p) + (((-36:ℝ)*m*p*(n)^(3:ℕ)) + (36*m*(n)^(3:ℕ)*(p)^(2:ℕ))))) + (((36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (72*m*n*(p)^(2:ℕ))) + ((72*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + ((90*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (90*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + (((-1:ℝ)*m) + ((-2:ℝ)*n))) + ((3*p) + (((-2:ℝ)*m*n) + (2*n*p)))))],
    ![((1:ℝ)/60*m*(1 + m)*(1 + p)*((((((-6:ℝ) + ((-46:ℝ)*(n)^(2:ℕ))) + (((-40:ℝ)*(n)^(3:ℕ)) + (((-26:ℝ)*n) + ((-20:ℝ)*(n)^(4:ℕ))))) + (((6*m) + (36*(m)^(3:ℕ))) + ((54*(m)^(2:ℕ)) + (((-140:ℝ)*m*(n)^(3:ℕ)) + ((-104:ℝ)*m*(n)^(2:ℕ)))))) + (((((-100:ℝ)*m*(n)^(4:ℕ)) + ((-45:ℝ)*m*p)) + (((-45:ℝ)*p*(m)^(2:ℕ)) + (((-19:ℝ)*m*n) + (30*n*p)))) + (((30*n*(p)^(2:ℕ)) + ((60*p*(n)^(4:ℕ)) + (60*(m)^(2:ℕ)*(n)^(4:ℕ)))) + ((60*(n)^(4:ℕ)*(p)^(2:ℕ)) + ((90*p*(n)^(2:ℕ)) + (90*(n)^(2:ℕ)*(p)^(2:ℕ))))))) + (((((120*p*(n)^(3:ℕ)) + (120*(m)^(3:ℕ)*(n)^(4:ℕ))) + ((120*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((156*n*(m)^(3:ℕ)) + (180*(m)^(2:ℕ)*(n)^(3:ℕ))))) + (((189*n*(m)^(2:ℕ)) + (240*(m)^(3:ℕ)*(n)^(3:ℕ))) + ((264*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((276*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-480:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-480:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-300:ℝ)*m*p*(n)^(2:ℕ))) + (((-240:ℝ)*m*p*(n)^(3:ℕ)) + (((-240:ℝ)*n*p*(m)^(2:ℕ)) + ((-240:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ))))) + ((((-180:ℝ)*m*n*p) + (((-120:ℝ)*m*p*(n)^(4:ℕ)) + (60*m*n*(p)^(2:ℕ)))) + ((120*m*(n)^(4:ℕ)*(p)^(2:ℕ)) + ((180*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (240*m*(n)^(3:ℕ)*(p)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*((((((p)^(4:ℕ) + ((-1:ℝ)*(p)^(2:ℕ))) + ((12*(m)^(2:ℕ)) + (12*(m)^(4:ℕ)))) + (((24*(m)^(3:ℕ)) + ((-24:ℝ)*p*(m)^(2:ℕ))) + (((-18:ℝ)*m*(n)^(2:ℕ)) + (((-18:ℝ)*m*(n)^(3:ℕ)) + ((-18:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ)))))) + (((((-16:ℝ)*p*(m)^(3:ℕ)) + ((-8:ℝ)*m*n)) + (((-8:ℝ)*m*p) + (2*n*p))) + (((2*n*(p)^(4:ℕ)) + (4*n*(p)^(2:ℕ))) + ((4*n*(p)^(3:ℕ)) + ((18*n*(m)^(2:ℕ)) + (36*(m)^(3:ℕ)*(n)^(3:ℕ))))))) + (((((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + (42*n*(m)^(4:ℕ))) + ((54*(m)^(4:ℕ)*(n)^(2:ℕ)) + (68*n*(m)^(3:ℕ)))) + (((72*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-108:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ))) + (((-108:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-84:ℝ)*n*p*(m)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)))))) + (((((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-68:ℝ)*n*p*(m)^(3:ℕ))) + (((-16:ℝ)*m*n*p) + (18*m*n*(p)^(2:ℕ)))) + (((18*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (36*m*(n)^(3:ℕ)*(p)^(2:ℕ))) + ((36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((54*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (54*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + p) + (((-1:ℝ)*m) + (((-2:ℝ)*m*n) + (2*n*p)))))],
    ![((1:ℝ)/30*m*(1 + m)*(1 + p)*((((((-3:ℝ) + ((-13:ℝ)*n)) + (((-8:ℝ)*(n)^(2:ℕ)) + (3*m))) + (((10*(n)^(3:ℕ)) + (18*(m)^(3:ℕ))) + ((20*(n)^(4:ℕ)) + (27*(m)^(2:ℕ))))) + (((((-100:ℝ)*m*(n)^(3:ℕ)) + ((-97:ℝ)*m*(n)^(2:ℕ))) + (((-50:ℝ)*m*(n)^(4:ℕ)) + ((-32:ℝ)*m*n))) + ((((-30:ℝ)*(m)^(2:ℕ)*(n)^(4:ℕ)) + (15*(n)^(2:ℕ)*(p)^(2:ℕ))) + ((30*p*(n)^(2:ℕ)) + ((30*(n)^(3:ℕ)*(p)^(2:ℕ)) + (30*(n)^(4:ℕ)*(p)^(2:ℕ))))))) + (((((57*(m)^(2:ℕ)*(n)^(2:ℕ)) + (60*p*(n)^(3:ℕ))) + ((60*p*(n)^(4:ℕ)) + (60*(m)^(3:ℕ)*(n)^(4:ℕ)))) + (((72*n*(m)^(2:ℕ)) + (78*n*(m)^(3:ℕ))) + ((120*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((138*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-180:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)))))) + (((((-150:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-120:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ))) + (((-90:ℝ)*m*p*(n)^(2:ℕ)) + ((-60:ℝ)*m*p*(n)^(3:ℕ)))) + ((((-45:ℝ)*m*n*p) + ((-45:ℝ)*n*p*(m)^(2:ℕ))) + ((30*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((60*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (60*m*(n)^(4:ℕ)*(p)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(((((((-6:ℝ)*(p)^(3:ℕ)) + ((-3:ℝ)*(p)^(2:ℕ))) + (((-3:ℝ)*(p)^(4:ℕ)) + (12*(m)^(2:ℕ)))) + (((12*(m)^(4:ℕ)) + (24*(m)^(3:ℕ))) + (((-36:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-36:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ))))) + (((((-18:ℝ)*m*(n)^(2:ℕ)) + ((-16:ℝ)*m*n)) + (((-6:ℝ)*n*(m)^(2:ℕ)) + (2*n*(p)^(4:ℕ)))) + (((4*n*p) + (8*n*(p)^(3:ℕ))) + ((10*n*(p)^(2:ℕ)) + (36*(m)^(3:ℕ)*(n)^(2:ℕ)))))) + (((((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + (42*n*(m)^(4:ℕ))) + ((52*n*(m)^(3:ℕ)) + (54*(m)^(4:ℕ)*(n)^(2:ℕ)))) + ((((-72:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-48:ℝ)*n*p*(m)^(2:ℕ))))) + (((((-36:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-32:ℝ)*n*p*(m)^(3:ℕ))) + (((-16:ℝ)*m*n*p) + (18*m*(n)^(2:ℕ)*(p)^(2:ℕ)))) + (((18*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (36*m*p*(n)^(3:ℕ))) + ((36*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + (((-1:ℝ)*m) + ((-1:ℝ)*p))) + ((2*n) + (((-2:ℝ)*m*n) + (2*n*p)))))]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad_identity01 (n m p : ℝ) :
    quadCoeffs (scaled01 n m p) ((p*(1 + n))) ((n + ((-1:ℝ)*p)))=quad01 n m p := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [quadCoeffs,scaled01,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_00_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/60)*((m*(((-6:ℝ)+(m*(((-10:ℝ)*p)+(m*((m*(((-50:ℝ)*p)+(6*m)))+(p*(30+(60*p))))))))+((p^(2:ℕ))*(25+(p*((-30:ℝ)+((-25:ℝ)*p)))))))+(n*((m*(((-26:ℝ)+(m*((m*(((-10:ℝ)+(m*(((-190:ℝ)*p)+(36*m))))+(p*(90+(120*p)))))+(p*((-50:ℝ)+((-90:ℝ)*p))))))+((p^(2:ℕ))*(125+(p*((-30:ℝ)+((-35:ℝ)*p)))))))+(n*((m*(((-46:ℝ)+(m*((m*(((-20:ℝ)+(m*(((-140:ℝ)*p)+(66*m))))+(p*(270+(60*p)))))+(p*((-40:ℝ)+((-180:ℝ)*p))))))+((p^(2:ℕ))*(220+((-10:ℝ)*(p^(2:ℕ)))))))+(n*((m*(((-40:ℝ)+(180*(p^(2:ℕ))))+(m*((m*(((-50:ℝ)+((-90:ℝ)*m))+(210*p)))+(p*((-60:ℝ)+((-90:ℝ)*p)))))))+((m*n)*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m)))))))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_00_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity01,b010_00_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-6)) (M em (A (M (C (-10)) ep) (M em (A (M em (A (M (C (-50)) ep) (M (C 6) em))) (M ep (A (C 30) (M (C 60) ep)))))))) (M (P ep 2) (A (C 25) (M ep (A (C (-30)) (M (C (-25)) ep))))))) (M en (A (M em (A (A (C (-26)) (M em (A (M em (A (A (C (-10)) (M em (A (M (C (-190)) ep) (M (C 36) em)))) (M ep (A (C 90) (M (C 120) ep))))) (M ep (A (C (-50)) (M (C (-90)) ep)))))) (M (P ep 2) (A (C 125) (M ep (A (C (-30)) (M (C (-35)) ep))))))) (M en (A (M em (A (A (C (-46)) (M em (A (M em (A (A (C (-20)) (M em (A (M (C (-140)) ep) (M (C 66) em)))) (M ep (A (C 270) (M (C 60) ep))))) (M ep (A (C (-40)) (M (C (-180)) ep)))))) (M (P ep 2) (A (C 220) (M (C (-10)) (P ep 2)))))) (M en (A (M em (A (A (C (-40)) (M (C 180) (P ep 2))) (M em (A (M em (A (A (C (-50)) (M (C (-90)) em)) (M (C 210) ep))) (M ep (A (C (-60)) (M (C (-90)) ep))))))) (M (M em en) (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em))))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_01_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*((m*((60+(m*((30+((-100:ℝ)*p))+(6*m))))+(p*(30+(180*p)))))+(p*((-140:ℝ)+(90*p))))))+((p^(2:ℕ))*(155+(p*((-150:ℝ)+((-125:ℝ)*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-60:ℝ)+((-410:ℝ)*p))+(m*((120+(m*((90+((-580:ℝ)*p))+(66*m))))+(p*((-80:ℝ)+(360*p))))))))+(p*(80+(p*(650+(p*((-180:ℝ)+((-200:ℝ)*p)))))))))+(n*(((m*(((-276:ℝ)+(m*(((-210:ℝ)+(m*((90+(m*((240+((-480:ℝ)*p))+(216*m))))+(p*(430+(180*p))))))+(p*((-180:ℝ)+((-270:ℝ)*p))))))+(p*(260+(p*(960+((-60:ℝ)*(p^(2:ℕ)))))))))+(n*((m*(((-240:ℝ)+(m*(((-270:ℝ)+(m*(((-210:ℝ)+((-180:ℝ)*m))+(540*p))))+(p*(90+((-180:ℝ)*p))))))+(p*(360+(630*p)))))+((m*n)*(((-120:ℝ)+(m*((-180:ℝ)+((-60:ℝ)*m))))+(p*(180+(180*p))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-5:ℝ)+(p*((-30:ℝ)+((-25:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_01_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity01,b010_01_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M em (A (A (C 60) (M em (A (A (C 30) (M (C (-100)) ep)) (M (C 6) em)))) (M ep (A (C 30) (M (C 180) ep))))) (M ep (A (C (-140)) (M (C 90) ep)))))) (M (P ep 2) (A (C 155) (M ep (A (C (-150)) (M (C (-125)) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-60)) (M (C (-410)) ep)) (M em (A (A (C 120) (M em (A (A (C 90) (M (C (-580)) ep)) (M (C 66) em)))) (M ep (A (C (-80)) (M (C 360) ep)))))))) (M ep (A (C 80) (M ep (A (C 650) (M ep (A (C (-180)) (M (C (-200)) ep))))))))) (M en (A (A (M em (A (A (C (-276)) (M em (A (A (C (-210)) (M em (A (A (C 90) (M em (A (A (C 240) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C 430) (M (C 180) ep)))))) (M ep (A (C (-180)) (M (C (-270)) ep)))))) (M ep (A (C 260) (M ep (A (C 960) (M (C (-60)) (P ep 2)))))))) (M en (A (M em (A (A (C (-240)) (M em (A (A (C (-270)) (M em (A (A (C (-210)) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C 90) (M (C (-180)) ep)))))) (M ep (A (C 360) (M (C 630) ep))))) (M (M em en) (A (A (C (-120)) (M em (A (C (-180)) (M (C (-60)) em)))) (M ep (A (C 180) (M (C 180) ep)))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2))))))) (M (P ep 2) (A (C (-5)) (M ep (A (C (-30)) (M (C (-25)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_02_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*((m*((120+(m*((105+((-80:ℝ)*p))+(21*m))))+(p*((-165:ℝ)+(135*p)))))+(p*((-220:ℝ)+(180*p))))))+((p^(2:ℕ))*(160+(p*((-120:ℝ)+((-100:ℝ)*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-120:ℝ)+(m*((210+(m*((225+((-380:ℝ)*p))+(51*m))))+(p*((-475:ℝ)+(225*p))))))+(p*((-430:ℝ)+(270*p))))))+(p*(160+(p*(550+(p*((-180:ℝ)+((-190:ℝ)*p)))))))))+(n*(((m*(((-276:ℝ)+(m*(((-375:ℝ)+(m*((75+(m*((300+((-300:ℝ)*p))+(126*m))))+(p*((-130:ℝ)+(90*p))))))+(p*((-30:ℝ)+(90*p))))))+(p*(475+(p*(735+((-60:ℝ)*(p^(2:ℕ)))))))))+(n*((m*(((-240:ℝ)+(m*(((-405:ℝ)+(360*p))+(m*((-165:ℝ)+(180*p))))))+(p*(585+(405*p)))))+((m*n)*(((-120:ℝ)+(m*(((-270:ℝ)+((-150:ℝ)*m))+(180*p))))+(p*(270+(90*p))))))))+((p^(2:ℕ))*(20+((-20:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-10:ℝ)+(p*((-60:ℝ)+((-50:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_02_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity01,b010_02_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M em (A (A (C 120) (M em (A (A (C 105) (M (C (-80)) ep)) (M (C 21) em)))) (M ep (A (C (-165)) (M (C 135) ep))))) (M ep (A (C (-220)) (M (C 180) ep)))))) (M (P ep 2) (A (C 160) (M ep (A (C (-120)) (M (C (-100)) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-120)) (M em (A (A (C 210) (M em (A (A (C 225) (M (C (-380)) ep)) (M (C 51) em)))) (M ep (A (C (-475)) (M (C 225) ep)))))) (M ep (A (C (-430)) (M (C 270) ep)))))) (M ep (A (C 160) (M ep (A (C 550) (M ep (A (C (-180)) (M (C (-190)) ep))))))))) (M en (A (A (M em (A (A (C (-276)) (M em (A (A (C (-375)) (M em (A (A (C 75) (M em (A (A (C 300) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-130)) (M (C 90) ep)))))) (M ep (A (C (-30)) (M (C 90) ep)))))) (M ep (A (C 475) (M ep (A (C 735) (M (C (-60)) (P ep 2)))))))) (M en (A (M em (A (A (C (-240)) (M em (A (A (C (-405)) (M (C 360) ep)) (M em (A (C (-165)) (M (C 180) ep)))))) (M ep (A (C 585) (M (C 405) ep))))) (M (M em en) (A (A (C (-120)) (M em (A (A (C (-270)) (M (C (-150)) em)) (M (C 180) ep)))) (M ep (A (C 270) (M (C 90) ep)))))))) (M (P ep 2) (A (C 20) (M (C (-20)) (P ep 2))))))) (M (P ep 2) (A (C (-10)) (M ep (A (C (-60)) (M (C (-50)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_03_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*((m*((120+(m*((135+((-100:ℝ)*p))+(39*m))))+(p*((-255:ℝ)+(105*p)))))+(p*((-200:ℝ)+(180*p))))))+((p^(2:ℕ))*(110+(p*((-60:ℝ)+((-50:ℝ)*p)))))))+(n*(((m*(((-104:ℝ)+(m*(((-120:ℝ)+(m*((185+(m*((285+((-300:ℝ)*p))+(84*m))))+(p*((-580:ℝ)+(180*p))))))+(p*((-285:ℝ)+(315*p))))))+(p*(160+(p*(300+(p*((-120:ℝ)+((-120:ℝ)*p)))))))))+(n*(((m*(((-184:ℝ)+(m*(((-375:ℝ)+(m*(((-65:ℝ)+(m*((210+((-200:ℝ)*p))+(84*m))))+(p*((-220:ℝ)+(60*p))))))+(p*(230+(90*p))))))+(p*(475+(p*(295+((-40:ℝ)*(p^(2:ℕ)))))))))+(n*(((m*(((-145:ℝ)+(m*(((-345:ℝ)+(480*p))+(m*((-200:ℝ)+(120*p))))))+(p*(480+(180*p)))))+(n*((m*(((-50:ℝ)+(m*(((-150:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(120+(60*p)))))+(p*((-30:ℝ)+(30*p))))))+(p*((-15:ℝ)+(45*p))))))+((p^(2:ℕ))*(20+((-20:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-10:ℝ)+(p*((-60:ℝ)+((-50:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_03_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity01,b010_03_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (M em (A (A (C 120) (M em (A (A (C 135) (M (C (-100)) ep)) (M (C 39) em)))) (M ep (A (C (-255)) (M (C 105) ep))))) (M ep (A (C (-200)) (M (C 180) ep)))))) (M (P ep 2) (A (C 110) (M ep (A (C (-60)) (M (C (-50)) ep))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-120)) (M em (A (A (C 185) (M em (A (A (C 285) (M (C (-300)) ep)) (M (C 84) em)))) (M ep (A (C (-580)) (M (C 180) ep)))))) (M ep (A (C (-285)) (M (C 315) ep)))))) (M ep (A (C 160) (M ep (A (C 300) (M ep (A (C (-120)) (M (C (-120)) ep))))))))) (M en (A (A (M em (A (A (C (-184)) (M em (A (A (C (-375)) (M em (A (A (C (-65)) (M em (A (A (C 210) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-220)) (M (C 60) ep)))))) (M ep (A (C 230) (M (C 90) ep)))))) (M ep (A (C 475) (M ep (A (C 295) (M (C (-40)) (P ep 2)))))))) (M en (A (A (M em (A (A (C (-145)) (M em (A (A (C (-345)) (M (C 480) ep)) (M em (A (C (-200)) (M (C 120) ep)))))) (M ep (A (C 480) (M (C 180) ep))))) (M en (A (M em (A (A (C (-50)) (M em (A (A (C (-150)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 120) (M (C 60) ep))))) (M ep (A (C (-30)) (M (C 30) ep)))))) (M ep (A (C (-15)) (M (C 45) ep)))))) (M (P ep 2) (A (C 20) (M (C (-20)) (P ep 2))))))) (M (P ep 2) (A (C (-10)) (M ep (A (C (-60)) (M (C (-50)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_10_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/60)*((m*(((-6:ℝ)+(m*(((-5:ℝ)*p)+(m*((30*(p^(2:ℕ)))+(m*(((-25:ℝ)*p)+(6*m))))))))+((p^(2:ℕ))*(5+((-5:ℝ)*(p^(2:ℕ)))))))+(n*((m*(((-26:ℝ)+(m*(((-5:ℝ)+((-30:ℝ)*p))+(m*((20+(m*(((-25:ℝ)+((-120:ℝ)*p))+(36*m))))+(p*(30+(120*p))))))))+(p*(20+(p*(15+(p*((-20:ℝ)+((-15:ℝ)*p)))))))))+(n*((m*(((-46:ℝ)+(m*(((-20:ℝ)+(m*((70+(m*(((-70:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(90+(90*p))))))+(p*((-130:ℝ)+((-90:ℝ)*p))))))+(p*(80+(p*(70+(p*((-20:ℝ)+((-10:ℝ)*p)))))))))+(n*((m*(((-40:ℝ)+(m*((m*((130+((-90:ℝ)*m))+(150*p)))+(p*((-120:ℝ)+((-90:ℝ)*p))))))+(p*(120+(120*p)))))+((m*n)*(((-20:ℝ)+(m*(((-30:ℝ)+((-60:ℝ)*p))+(50*m))))+(p*(60+(60*p)))))))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_10_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity01,b010_10_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-6)) (M em (A (M (C (-5)) ep) (M em (A (M (C 30) (P ep 2)) (M em (A (M (C (-25)) ep) (M (C 6) em)))))))) (M (P ep 2) (A (C 5) (M (C (-5)) (P ep 2)))))) (M en (A (M em (A (A (C (-26)) (M em (A (A (C (-5)) (M (C (-30)) ep)) (M em (A (A (C 20) (M em (A (A (C (-25)) (M (C (-120)) ep)) (M (C 36) em)))) (M ep (A (C 30) (M (C 120) ep)))))))) (M ep (A (C 20) (M ep (A (C 15) (M ep (A (C (-20)) (M (C (-15)) ep))))))))) (M en (A (M em (A (A (C (-46)) (M em (A (A (C (-20)) (M em (A (A (C 70) (M em (A (A (C (-70)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C (-130)) (M (C (-90)) ep)))))) (M ep (A (C 80) (M ep (A (C 70) (M ep (A (C (-20)) (M (C (-10)) ep))))))))) (M en (A (M em (A (A (C (-40)) (M em (A (M em (A (A (C 130) (M (C (-90)) em)) (M (C 150) ep))) (M ep (A (C (-120)) (M (C (-90)) ep)))))) (M ep (A (C 120) (M (C 120) ep))))) (M (M em en) (A (A (C (-20)) (M em (A (A (C (-30)) (M (C (-60)) ep)) (M (C 50) em)))) (M ep (A (C 60) (M (C 60) ep))))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_11_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-70:ℝ)*p)+(m*((60+(m*((30+((-50:ℝ)*p))+(6*m))))+(p*((-30:ℝ)+(90*p))))))))+((p^(2:ℕ))*(25+((-25:ℝ)*(p^(2:ℕ)))))))+(n*(((m*(((-156:ℝ)+(m*(((-130:ℝ)+(m*((180+(m*((40+((-340:ℝ)*p))+(66*m))))+(p*((-160:ℝ)+(450*p))))))+(p*((-230:ℝ)+(180*p))))))+(p*(170+(p*(110+(p*((-100:ℝ)+((-80:ℝ)*p)))))))))+(n*(((m*(((-236:ℝ)+(m*(((-300:ℝ)+((-540:ℝ)*p))+(m*((260+(m*(((-480:ℝ)*p)+(216*m))))+(p*((-290:ℝ)+(360*p))))))))+(p*(560+(p*(330+(p*((-120:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*(((-150:ℝ)+(m*(((-90:ℝ)+(m*((420+((-180:ℝ)*m))+(180*p))))+(p*((-270:ℝ)+((-180:ℝ)*p))))))+(p*(720+(450*p)))))+((m*n)*(((-30:ℝ)+(m*((-90:ℝ)+(120*m))))+(p*(360+(180*p))))))))+(p*((-10:ℝ)+(p*((-20:ℝ)+(p*((-20:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(5+((-5:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_11_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity01,b010_11_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M (C (-70)) ep) (M em (A (A (C 60) (M em (A (A (C 30) (M (C (-50)) ep)) (M (C 6) em)))) (M ep (A (C (-30)) (M (C 90) ep)))))))) (M (P ep 2) (A (C 25) (M (C (-25)) (P ep 2)))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-130)) (M em (A (A (C 180) (M em (A (A (C 40) (M (C (-340)) ep)) (M (C 66) em)))) (M ep (A (C (-160)) (M (C 450) ep)))))) (M ep (A (C (-230)) (M (C 180) ep)))))) (M ep (A (C 170) (M ep (A (C 110) (M ep (A (C (-100)) (M (C (-80)) ep))))))))) (M en (A (A (M em (A (A (C (-236)) (M em (A (A (C (-300)) (M (C (-540)) ep)) (M em (A (A (C 260) (M em (A (M (C (-480)) ep) (M (C 216) em)))) (M ep (A (C (-290)) (M (C 360) ep)))))))) (M ep (A (C 560) (M ep (A (C 330) (M ep (A (C (-120)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C (-150)) (M em (A (A (C (-90)) (M em (A (A (C 420) (M (C (-180)) em)) (M (C 180) ep)))) (M ep (A (C (-270)) (M (C (-180)) ep)))))) (M ep (A (C 720) (M (C 450) ep))))) (M (M em en) (A (A (C (-30)) (M em (A (C (-90)) (M (C 120) em)))) (M ep (A (C 360) (M (C 180) ep)))))))) (M ep (A (C (-10)) (M ep (A (C (-20)) (M ep (A (C (-20)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 5) (M (C (-5)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_12_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-110:ℝ)*p)+(m*((120+(m*((105+((-40:ℝ)*p))+(21*m))))+(p*((-105:ℝ)+(45*p))))))))+((p^(2:ℕ))*(20+((-20:ℝ)*(p^(2:ℕ)))))))+(n*(((m*(((-156:ℝ)+(m*(((-230:ℝ)+(m*((150+(m*((185+((-230:ℝ)*p))+(51*m))))+(p*((-365:ℝ)+(315*p))))))+(p*((-190:ℝ)+(270*p))))))+(p*(220+(p*(130+(p*((-80:ℝ)+((-70:ℝ)*p)))))))))+(n*(((m*(((-196:ℝ)+(m*(((-435:ℝ)+(m*((55+(m*((150+((-300:ℝ)*p))+(126*m))))+(p*((-580:ℝ)+(270*p))))))+(p*((-300:ℝ)+(270*p))))))+(p*(595+(p*(285+(p*((-120:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*(((-60:ℝ)+(m*(((-135:ℝ)+((-90:ℝ)*p))+(m*(195+((-180:ℝ)*p))))))+(p*(675+(315*p)))))+((m*n)*((60+(m*((30*m)+(180*p))))+(p*(360+(90*p))))))))+(p*((-20:ℝ)+(p*((-40:ℝ)+(p*((-40:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_12_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity01,b010_12_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M (C (-110)) ep) (M em (A (A (C 120) (M em (A (A (C 105) (M (C (-40)) ep)) (M (C 21) em)))) (M ep (A (C (-105)) (M (C 45) ep)))))))) (M (P ep 2) (A (C 20) (M (C (-20)) (P ep 2)))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-230)) (M em (A (A (C 150) (M em (A (A (C 185) (M (C (-230)) ep)) (M (C 51) em)))) (M ep (A (C (-365)) (M (C 315) ep)))))) (M ep (A (C (-190)) (M (C 270) ep)))))) (M ep (A (C 220) (M ep (A (C 130) (M ep (A (C (-80)) (M (C (-70)) ep))))))))) (M en (A (A (M em (A (A (C (-196)) (M em (A (A (C (-435)) (M em (A (A (C 55) (M em (A (A (C 150) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-580)) (M (C 270) ep)))))) (M ep (A (C (-300)) (M (C 270) ep)))))) (M ep (A (C 595) (M ep (A (C 285) (M ep (A (C (-120)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C (-60)) (M em (A (A (C (-135)) (M (C (-90)) ep)) (M em (A (C 195) (M (C (-180)) ep)))))) (M ep (A (C 675) (M (C 315) ep))))) (M (M em en) (A (A (C 60) (M em (A (M (C 30) em) (M (C 180) ep)))) (M ep (A (C 360) (M (C 90) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-40)) (M ep (A (C (-40)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_13_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*(((-100:ℝ)*p)+(m*((120+(m*((135+((-50:ℝ)*p))+(39*m))))+(p*((-135:ℝ)+(15*p))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))))+(n*(((m*(((-104:ℝ)+(m*(((-220:ℝ)+(m*((65+(m*((235+((-200:ℝ)*p))+(84*m))))+(p*((-380:ℝ)+(180*p))))))+(p*((-85:ℝ)+(225*p))))))+(p*(180+(p*(100+(p*((-40:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*(((-104:ℝ)+(m*(((-395:ℝ)+(m*(((-175:ℝ)+(m*((110+((-200:ℝ)*p))+(84*m))))+(p*((-400:ℝ)+(180*p))))))+(p*(50+(270*p))))))+(p*(435+(p*(145+(p*((-80:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((35+(m*(((-75:ℝ)+(60*p))+(m*((-20:ℝ)+((-120:ℝ)*p))))))+(p*(360+(120*p)))))+(n*((30*(p^(2:ℕ)))+(m*((100+(m*((90+(20*m))+(120*p))))+(p*(180+(60*p))))))))+(p*((-15:ℝ)+(15*p))))))+(p*((-20:ℝ)+(p*((-40:ℝ)+(p*((-40:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_13_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity01,b010_13_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (M (C (-100)) ep) (M em (A (A (C 120) (M em (A (A (C 135) (M (C (-50)) ep)) (M (C 39) em)))) (M ep (A (C (-135)) (M (C 15) ep)))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-220)) (M em (A (A (C 65) (M em (A (A (C 235) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-380)) (M (C 180) ep)))))) (M ep (A (C (-85)) (M (C 225) ep)))))) (M ep (A (C 180) (M ep (A (C 100) (M ep (A (C (-40)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-395)) (M em (A (A (C (-175)) (M em (A (A (C 110) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-400)) (M (C 180) ep)))))) (M ep (A (C 50) (M (C 270) ep)))))) (M ep (A (C 435) (M ep (A (C 145) (M ep (A (C (-80)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 35) (M em (A (A (C (-75)) (M (C 60) ep)) (M em (A (C (-20)) (M (C (-120)) ep)))))) (M ep (A (C 360) (M (C 120) ep))))) (M en (A (M (C 30) (P ep 2)) (M em (A (A (C 100) (M em (A (A (C 90) (M (C 20) em)) (M (C 120) ep)))) (M ep (A (C 180) (M (C 60) ep)))))))) (M ep (A (C (-15)) (M (C 15) ep)))))) (M ep (A (C (-20)) (M ep (A (C (-40)) (M ep (A (C (-40)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_20_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/60)*((m*(((-6:ℝ)+((m^(2:ℕ))*((6*(m^(2:ℕ)))+(p*((-30:ℝ)+((-30:ℝ)*p))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))+(n*((m*(((-26:ℝ)+(m*(((-10:ℝ)+((-10:ℝ)*p))+(m*((50+(m*(((-50:ℝ)+((-50:ℝ)*p))+(36*m))))+(p*(30+((-30:ℝ)*p))))))))+(p*((-20:ℝ)+(p*((-35:ℝ)+(p*((-10:ℝ)+(5*p)))))))))+(n*((m*(((-16:ℝ)+(m*(((-40:ℝ)+((-40:ℝ)*p))+(m*((130+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(210+(60*p))))))))+(p*(40+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*((m*((20+(m*(((-90:ℝ)+(m*((160+((-90:ℝ)*m))+(210*p))))+(p*((-180:ℝ)+((-90:ℝ)*p))))))+(p*(120+(60*p)))))+((m*n)*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p)))))))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_20_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity01,b010_20_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-6)) (M (P em 2) (A (M (C 6) (P em 2)) (M ep (A (C (-30)) (M (C (-30)) ep)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))) (M en (A (M em (A (A (C (-26)) (M em (A (A (C (-10)) (M (C (-10)) ep)) (M em (A (A (C 50) (M em (A (A (C (-50)) (M (C (-50)) ep)) (M (C 36) em)))) (M ep (A (C 30) (M (C (-30)) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-35)) (M ep (A (C (-10)) (M (C 5) ep))))))))) (M en (A (M em (A (A (C (-16)) (M em (A (A (C (-40)) (M (C (-40)) ep)) (M em (A (A (C 130) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 210) (M (C 60) ep)))))))) (M ep (A (C 40) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (M em (A (A (C 20) (M em (A (A (C (-90)) (M em (A (A (C 160) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-180)) (M (C (-90)) ep)))))) (M ep (A (C 120) (M (C 60) ep))))) (M (M em en) (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep))))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_21_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*((60+(m*(30+(6*m))))+(p*((-90:ℝ)+((-90:ℝ)*p))))))+((p^(2:ℕ))*(75+(p*(150+(75*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-200:ℝ)+(m*((240+(m*(((-10:ℝ)+((-100:ℝ)*p))+(66*m))))+(p*((-60:ℝ)+((-180:ℝ)*p))))))+(p*((-230:ℝ)+((-90:ℝ)*p))))))+(p*((-100:ℝ)+(p*((-160:ℝ)+(p*((-20:ℝ)+(40*p)))))))))+(n*(((m*(((-16:ℝ)+(m*(((-300:ℝ)+(90*(p^(2:ℕ))))+(m*((340+(m*(((-240:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*(430+(180*p))))))))+(p*(320+(p*((-120:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((210+(m*(((-360:ℝ)+(m*((330+((-180:ℝ)*m))+(540*p))))+(p*((-270:ℝ)+((-180:ℝ)*p))))))+(p*(720+(270*p)))))+((m*n)*((240+(m*((-180:ℝ)+((-60:ℝ)*m))))+(p*(540+(180*p))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_21_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity01,b010_21_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (A (C 60) (M em (A (C 30) (M (C 6) em)))) (M ep (A (C (-90)) (M (C (-90)) ep)))))) (M (P ep 2) (A (C 75) (M ep (A (C 150) (M (C 75) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-200)) (M em (A (A (C 240) (M em (A (A (C (-10)) (M (C (-100)) ep)) (M (C 66) em)))) (M ep (A (C (-60)) (M (C (-180)) ep)))))) (M ep (A (C (-230)) (M (C (-90)) ep)))))) (M ep (A (C (-100)) (M ep (A (C (-160)) (M ep (A (C (-20)) (M (C 40) ep))))))))) (M en (A (A (M em (A (A (C (-16)) (M em (A (A (C (-300)) (M (C 90) (P ep 2))) (M em (A (A (C 340) (M em (A (A (C (-240)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C 430) (M (C 180) ep)))))))) (M ep (A (C 320) (M ep (A (C (-120)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 210) (M em (A (A (C (-360)) (M em (A (A (C 330) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C (-270)) (M (C (-180)) ep)))))) (M ep (A (C 720) (M (C 270) ep))))) (M (M em en) (A (A (C 240) (M em (A (C (-180)) (M (C (-60)) em)))) (M ep (A (C 540) (M (C 180) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_22_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*((120+(m*(105+(21*m))))+(p*((-45:ℝ)+((-45:ℝ)*p))))))+((p^(2:ℕ))*(60+(p*(120+(60*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-340:ℝ)+(m*((90+(m*((145+((-80:ℝ)*p))+(51*m))))+(p*((-255:ℝ)+((-135:ℝ)*p))))))+(p*((-310:ℝ)+((-90:ℝ)*p))))))+(p*((-80:ℝ)+(p*((-110:ℝ)+(p*(20+(50*p)))))))))+(n*(((m*((64+(m*(((-315:ℝ)+(m*((35+(m*(((-300:ℝ)*p)+(126*m))))+(p*(50+(90*p))))))+(p*(150+(90*p))))))+(p*(355+(p*((-165:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((300+(m*(((-225:ℝ)+(180*p))+(m*(15+(180*p))))))+(p*(765+(225*p)))))+((m*n)*((240+(m*(((-90:ℝ)+((-150:ℝ)*m))+(180*p))))+(p*(450+(90*p))))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_22_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity01,b010_22_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (A (C 120) (M em (A (C 105) (M (C 21) em)))) (M ep (A (C (-45)) (M (C (-45)) ep)))))) (M (P ep 2) (A (C 60) (M ep (A (C 120) (M (C 60) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-340)) (M em (A (A (C 90) (M em (A (A (C 145) (M (C (-80)) ep)) (M (C 51) em)))) (M ep (A (C (-255)) (M (C (-135)) ep)))))) (M ep (A (C (-310)) (M (C (-90)) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-110)) (M ep (A (C 20) (M (C 50) ep))))))))) (M en (A (A (M em (A (A (C 64) (M em (A (A (C (-315)) (M em (A (A (C 35) (M em (A (M (C (-300)) ep) (M (C 126) em)))) (M ep (A (C 50) (M (C 90) ep)))))) (M ep (A (C 150) (M (C 90) ep)))))) (M ep (A (C 355) (M ep (A (C (-165)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 300) (M em (A (A (C (-225)) (M (C 180) ep)) (M em (A (C 15) (M (C 180) ep)))))) (M ep (A (C 765) (M (C 225) ep))))) (M (M em en) (A (A (C 240) (M em (A (A (C (-90)) (M (C (-150)) em)) (M (C 180) ep)))) (M ep (A (C 450) (M (C 90) ep)))))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_23_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/240)*((m*(((-24:ℝ)+((m^(2:ℕ))*((120+(m*(135+(39*m))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))+(n*(((m*(((-104:ℝ)+(m*(((-320:ℝ)+(m*(((-55:ℝ)+(m*((185+((-100:ℝ)*p))+(84*m))))+(p*((-300:ℝ)+((-60:ℝ)*p))))))+(p*((-245:ℝ)+((-45:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-40:ℝ)+(p*(40+(40*p)))))))))+(n*(((m*((96+(m*(((-235:ℝ)+(m*(((-225:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-100:ℝ)+(60*p))))))+(p*(230+(90*p))))))+(p*(275+(p*((-125:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((275+(m*((15+(360*p))+(m*((-80:ℝ)+(120*p))))))+(p*(480+(60*p)))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b010_23_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity01,b010_23_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M (P em 2) (A (A (C 120) (M em (A (C 135) (M (C 39) em)))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-320)) (M em (A (A (C (-55)) (M em (A (A (C 185) (M (C (-100)) ep)) (M (C 84) em)))) (M ep (A (C (-300)) (M (C (-60)) ep)))))) (M ep (A (C (-245)) (M (C (-45)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-40)) (M ep (A (C 40) (M (C 40) ep))))))))) (M en (A (A (M em (A (A (C 96) (M em (A (A (C (-235)) (M em (A (A (C (-225)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-100)) (M (C 60) ep)))))) (M ep (A (C 230) (M (C 90) ep)))))) (M ep (A (C 275) (M ep (A (C (-125)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 275) (M em (A (A (C 15) (M (C 360) ep)) (M em (A (C (-80)) (M (C 120) ep)))))) (M ep (A (C 480) (M (C 60) ep))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_scaled_010_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (scaled01 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1 + (v+h+r+2)))+((v+h+r+2) + ((-1:ℝ)*(v+h+1)))*u) (((v+1)*(1 + (v+h+r+2)))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  apply eval_nonneg _ _ _ _ _ _ _ hu hU hw hW
  intro i j
  fin_cases i <;> fin_cases j
  · exact b010_00_nonneg v h r hv hh hr
  · exact b010_01_nonneg v h r hv hh hr
  · exact b010_02_nonneg v h r hv hh hr
  · exact b010_03_nonneg v h r hv hh hr
  · exact b010_10_nonneg v h r hv hh hr
  · exact b010_11_nonneg v h r hv hh hr
  · exact b010_12_nonneg v h r hv hh hr
  · exact b010_13_nonneg v h r hv hh hr
  · exact b010_20_nonneg v h r hv hh hr
  · exact b010_21_nonneg v h r hv hh hr
  · exact b010_22_nonneg v h r hv hh hr
  · exact b010_23_nonneg v h r hv hh hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_010_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (coeff01 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1/((v+h+r+2))^(1:ℕ)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u) (((v+1)*(1 + (v+h+r+2)))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  have hn : v+h+r+2≠0 := by positivity
  have hM : 1+(v+h+r+2)≠0 := by positivity
  rw [eval_scale _ _ _ (coeff_scale01 _ _ _)]
  have he : ((v+h+r+2)*((v+h+r+2)+1))*(((v+h+1)*(1/((v+h+r+2))^(1:ℕ)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u)=((v+h+1)*(1 + (v+h+r+2)))+((v+h+r+2) + ((-1:ℝ)*(v+h+1)))*u := by
    field_simp [hn,hM]
    <;> ring
  rw [he]
  exact eval_scaled_010_nonneg v h r u w hv hh hr hu hU hw hW

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_00_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*((m*((120+(m*((135+((-100:ℝ)*p))+(39*m))))+(p*((-255:ℝ)+(105*p)))))+(p*((-200:ℝ)+(180*p))))))+((p^(2:ℕ))*(110+(p*((-60:ℝ)+((-50:ℝ)*p)))))))+(n*(((m*(((-104:ℝ)+(m*(((-120:ℝ)+(m*((185+(m*((285+((-300:ℝ)*p))+(84*m))))+(p*((-580:ℝ)+(180*p))))))+(p*((-285:ℝ)+(315*p))))))+(p*(160+(p*(300+(p*((-120:ℝ)+((-120:ℝ)*p)))))))))+(n*(((m*(((-184:ℝ)+(m*(((-375:ℝ)+(m*(((-65:ℝ)+(m*((210+((-200:ℝ)*p))+(84*m))))+(p*((-220:ℝ)+(60*p))))))+(p*(230+(90*p))))))+(p*(475+(p*(295+((-40:ℝ)*(p^(2:ℕ)))))))))+(n*(((m*(((-145:ℝ)+(m*(((-345:ℝ)+(480*p))+(m*((-200:ℝ)+(120*p))))))+(p*(480+(180*p)))))+(n*((m*(((-50:ℝ)+(m*(((-150:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(120+(60*p)))))+(p*((-30:ℝ)+(30*p))))))+(p*((-15:ℝ)+(45*p))))))+((p^(2:ℕ))*(20+((-20:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-10:ℝ)+(p*((-60:ℝ)+((-50:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_00_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity01,b011_00_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (M em (A (A (C 120) (M em (A (A (C 135) (M (C (-100)) ep)) (M (C 39) em)))) (M ep (A (C (-255)) (M (C 105) ep))))) (M ep (A (C (-200)) (M (C 180) ep)))))) (M (P ep 2) (A (C 110) (M ep (A (C (-60)) (M (C (-50)) ep))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-120)) (M em (A (A (C 185) (M em (A (A (C 285) (M (C (-300)) ep)) (M (C 84) em)))) (M ep (A (C (-580)) (M (C 180) ep)))))) (M ep (A (C (-285)) (M (C 315) ep)))))) (M ep (A (C 160) (M ep (A (C 300) (M ep (A (C (-120)) (M (C (-120)) ep))))))))) (M en (A (A (M em (A (A (C (-184)) (M em (A (A (C (-375)) (M em (A (A (C (-65)) (M em (A (A (C 210) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-220)) (M (C 60) ep)))))) (M ep (A (C 230) (M (C 90) ep)))))) (M ep (A (C 475) (M ep (A (C 295) (M (C (-40)) (P ep 2)))))))) (M en (A (A (M em (A (A (C (-145)) (M em (A (A (C (-345)) (M (C 480) ep)) (M em (A (C (-200)) (M (C 120) ep)))))) (M ep (A (C 480) (M (C 180) ep))))) (M en (A (M em (A (A (C (-50)) (M em (A (A (C (-150)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 120) (M (C 60) ep))))) (M ep (A (C (-30)) (M (C 30) ep)))))) (M ep (A (C (-15)) (M (C 45) ep)))))) (M (P ep 2) (A (C 20) (M (C (-20)) (P ep 2))))))) (M (P ep 2) (A (C (-10)) (M ep (A (C (-60)) (M (C (-50)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_01_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*((m*((240+(m*((300+((-220:ℝ)*p))+(96*m))))+(p*((-600:ℝ)+(180*p)))))+(p*((-380:ℝ)+(360*p))))))+((p^(2:ℕ))*(170+(p*((-60:ℝ)+((-50:ℝ)*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-240:ℝ)+(m*((345+(m*((630+((-520:ℝ)*p))+(201*m))))+(p*((-1265:ℝ)+(315*p))))))+(p*((-425:ℝ)+(675*p))))))+(p*(320+(p*(350+(p*((-180:ℝ)+((-170:ℝ)*p)))))))))+(n*(((m*(((-276:ℝ)+(m*(((-750:ℝ)+(m*(((-270:ℝ)+(m*((330+((-300:ℝ)*p))+(126*m))))+(p*((-530:ℝ)+(90*p))))))+(p*(720+(180*p))))))+(p*(950+(p*(150+((-60:ℝ)*(p^(2:ℕ)))))))))+(n*(((m*(((-195:ℝ)+(m*(((-630:ℝ)+(1080*p))+(m*((-435:ℝ)+(180*p))))))+(p*(855+(135*p)))))+(n*((m*(((-30:ℝ)+(m*(((-180:ℝ)+((-150:ℝ)*m))+(180*p))))+(p*(90+(90*p)))))+(p*((-90:ℝ)+(90*p))))))+(p*((-45:ℝ)+(135*p))))))+((p^(2:ℕ))*(40+((-40:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-20:ℝ)+(p*((-120:ℝ)+((-100:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_01_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity01,b011_01_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M em (A (A (C 240) (M em (A (A (C 300) (M (C (-220)) ep)) (M (C 96) em)))) (M ep (A (C (-600)) (M (C 180) ep))))) (M ep (A (C (-380)) (M (C 360) ep)))))) (M (P ep 2) (A (C 170) (M ep (A (C (-60)) (M (C (-50)) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-240)) (M em (A (A (C 345) (M em (A (A (C 630) (M (C (-520)) ep)) (M (C 201) em)))) (M ep (A (C (-1265)) (M (C 315) ep)))))) (M ep (A (C (-425)) (M (C 675) ep)))))) (M ep (A (C 320) (M ep (A (C 350) (M ep (A (C (-180)) (M (C (-170)) ep))))))))) (M en (A (A (M em (A (A (C (-276)) (M em (A (A (C (-750)) (M em (A (A (C (-270)) (M em (A (A (C 330) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-530)) (M (C 90) ep)))))) (M ep (A (C 720) (M (C 180) ep)))))) (M ep (A (C 950) (M ep (A (C 150) (M (C (-60)) (P ep 2)))))))) (M en (A (A (M em (A (A (C (-195)) (M em (A (A (C (-630)) (M (C 1080) ep)) (M em (A (C (-435)) (M (C 180) ep)))))) (M ep (A (C 855) (M (C 135) ep))))) (M en (A (M em (A (A (C (-30)) (M em (A (A (C (-180)) (M (C (-150)) em)) (M (C 180) ep)))) (M ep (A (C 90) (M (C 90) ep))))) (M ep (A (C (-90)) (M (C 90) ep)))))) (M ep (A (C (-45)) (M (C 135) ep)))))) (M (P ep 2) (A (C 40) (M (C (-40)) (P ep 2))))))) (M (P ep 2) (A (C (-20)) (M ep (A (C (-120)) (M (C (-100)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_02_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*((m*((300+(m*((420+((-380:ℝ)*p))+(156*m))))+(p*((-840:ℝ)+(270*p)))))+(p*((-460:ℝ)+(450*p))))))+((p^(2:ℕ))*(175+(p*((-30:ℝ)+((-25:ℝ)*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-300:ℝ)+(m*((390+(m*((900+((-860:ℝ)*p))+(366*m))))+(p*((-1660:ℝ)+(540*p))))))+(p*((-400:ℝ)+(810*p))))))+(p*(400+(p*(250+(p*((-180:ℝ)+((-160:ℝ)*p)))))))))+(n*(((m*(((-276:ℝ)+(m*(((-960:ℝ)+(m*(((-600:ℝ)+(m*((300+((-480:ℝ)*p))+(216*m))))+(p*((-370:ℝ)+(180*p))))))+(p*(1320+((-90:ℝ)*p))))))+(p*(1210+(p*((-210:ℝ)+((-60:ℝ)*(p^(2:ℕ)))))))))+(n*(((m*(((-150:ℝ)+(m*(((-720:ℝ)+(m*(((-750:ℝ)+((-180:ℝ)*m))+(540*p))))+(p*(1530+((-180:ℝ)*p))))))+(p*(900+(90*p)))))+(n*((m*((60+((-60:ℝ)*(m^(2:ℕ))))+(p*((-180:ℝ)+(180*p)))))+(p*((-180:ℝ)+(180*p))))))+(p*((-90:ℝ)+(270*p))))))+((p^(2:ℕ))*(50+((-50:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-25:ℝ)+(p*((-150:ℝ)+((-125:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_02_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity01,b011_02_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M em (A (A (C 300) (M em (A (A (C 420) (M (C (-380)) ep)) (M (C 156) em)))) (M ep (A (C (-840)) (M (C 270) ep))))) (M ep (A (C (-460)) (M (C 450) ep)))))) (M (P ep 2) (A (C 175) (M ep (A (C (-30)) (M (C (-25)) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-300)) (M em (A (A (C 390) (M em (A (A (C 900) (M (C (-860)) ep)) (M (C 366) em)))) (M ep (A (C (-1660)) (M (C 540) ep)))))) (M ep (A (C (-400)) (M (C 810) ep)))))) (M ep (A (C 400) (M ep (A (C 250) (M ep (A (C (-180)) (M (C (-160)) ep))))))))) (M en (A (A (M em (A (A (C (-276)) (M em (A (A (C (-960)) (M em (A (A (C (-600)) (M em (A (A (C 300) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C (-370)) (M (C 180) ep)))))) (M ep (A (C 1320) (M (C (-90)) ep)))))) (M ep (A (C 1210) (M ep (A (C (-210)) (M (C (-60)) (P ep 2)))))))) (M en (A (A (M em (A (A (C (-150)) (M em (A (A (C (-720)) (M em (A (A (C (-750)) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C 1530) (M (C (-180)) ep)))))) (M ep (A (C 900) (M (C 90) ep))))) (M en (A (M em (A (A (C 60) (M (C (-60)) (P em 2))) (M ep (A (C (-180)) (M (C 180) ep))))) (M ep (A (C (-180)) (M (C 180) ep)))))) (M ep (A (C (-90)) (M (C 270) ep)))))) (M (P ep 2) (A (C 50) (M (C (-50)) (P ep 2))))))) (M (P ep 2) (A (C (-25)) (M ep (A (C (-150)) (M (C (-125)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_03_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/60)*((m*(((-6:ℝ)+(30*(p^(2:ℕ))))+(m*((m*((60+(m*((90+((-90:ℝ)*p))+(36*m))))+(p*((-180:ℝ)+(60*p)))))+(p*((-90:ℝ)+(90*p)))))))+(n*(((m*(((-26:ℝ)+(m*(((-60:ℝ)+(m*((80+(m*((210+((-230:ℝ)*p))+(96*m))))+(p*((-380:ℝ)+(150*p))))))+(p*((-70:ℝ)+(180*p))))))+(p*(80+(p*(25+(p*((-30:ℝ)+((-25:ℝ)*p)))))))))+(n*(((m*(((-46:ℝ)+(m*(((-210:ℝ)+(m*(((-170:ℝ)+(m*((60+((-140:ℝ)*p))+(66*m))))+(p*((-20:ℝ)+(60*p))))))+(p*(380+((-90:ℝ)*p))))))+(p*(260+(p*((-140:ℝ)+((-10:ℝ)*(p^(2:ℕ)))))))))+(n*(((m*(((-10:ℝ)+(150*p))+(m*(((-150:ℝ)+(m*(((-230:ℝ)+((-90:ℝ)*m))+(210*p))))+(p*(390+((-90:ℝ)*p)))))))+(n*((m*((40+(m*((60+((-60:ℝ)*p))+(20*m))))+(p*((-120:ℝ)+(60*p)))))+(p*((-60:ℝ)+(60*p))))))+(p*((-30:ℝ)+(90*p))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ))))))))+((p^(2:ℕ))*((-5:ℝ)+(p*((-30:ℝ)+((-25:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_03_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity01,b011_03_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-6)) (M (C 30) (P ep 2))) (M em (A (M em (A (A (C 60) (M em (A (A (C 90) (M (C (-90)) ep)) (M (C 36) em)))) (M ep (A (C (-180)) (M (C 60) ep))))) (M ep (A (C (-90)) (M (C 90) ep))))))) (M en (A (A (M em (A (A (C (-26)) (M em (A (A (C (-60)) (M em (A (A (C 80) (M em (A (A (C 210) (M (C (-230)) ep)) (M (C 96) em)))) (M ep (A (C (-380)) (M (C 150) ep)))))) (M ep (A (C (-70)) (M (C 180) ep)))))) (M ep (A (C 80) (M ep (A (C 25) (M ep (A (C (-30)) (M (C (-25)) ep))))))))) (M en (A (A (M em (A (A (C (-46)) (M em (A (A (C (-210)) (M em (A (A (C (-170)) (M em (A (A (C 60) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C (-20)) (M (C 60) ep)))))) (M ep (A (C 380) (M (C (-90)) ep)))))) (M ep (A (C 260) (M ep (A (C (-140)) (M (C (-10)) (P ep 2)))))))) (M en (A (A (M em (A (A (C (-10)) (M (C 150) ep)) (M em (A (A (C (-150)) (M em (A (A (C (-230)) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C 390) (M (C (-90)) ep))))))) (M en (A (M em (A (A (C 40) (M em (A (A (C 60) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C (-120)) (M (C 60) ep))))) (M ep (A (C (-60)) (M (C 60) ep)))))) (M ep (A (C (-30)) (M (C 90) ep)))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2))))))) (M (P ep 2) (A (C (-5)) (M ep (A (C (-30)) (M (C (-25)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_10_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*(((-100:ℝ)*p)+(m*((120+(m*((135+((-50:ℝ)*p))+(39*m))))+(p*((-135:ℝ)+(15*p))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))))+(n*(((m*(((-104:ℝ)+(m*(((-220:ℝ)+(m*((65+(m*((235+((-200:ℝ)*p))+(84*m))))+(p*((-380:ℝ)+(180*p))))))+(p*((-85:ℝ)+(225*p))))))+(p*(180+(p*(100+(p*((-40:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*(((-104:ℝ)+(m*(((-395:ℝ)+(m*(((-175:ℝ)+(m*((110+((-200:ℝ)*p))+(84*m))))+(p*((-400:ℝ)+(180*p))))))+(p*(50+(270*p))))))+(p*(435+(p*(145+(p*((-80:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((35+(m*(((-75:ℝ)+(60*p))+(m*((-20:ℝ)+((-120:ℝ)*p))))))+(p*(360+(120*p)))))+(n*((30*(p^(2:ℕ)))+(m*((100+(m*((90+(20*m))+(120*p))))+(p*(180+(60*p))))))))+(p*((-15:ℝ)+(15*p))))))+(p*((-20:ℝ)+(p*((-40:ℝ)+(p*((-40:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_10_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity01,b011_10_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (M (C (-100)) ep) (M em (A (A (C 120) (M em (A (A (C 135) (M (C (-50)) ep)) (M (C 39) em)))) (M ep (A (C (-135)) (M (C 15) ep)))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-220)) (M em (A (A (C 65) (M em (A (A (C 235) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-380)) (M (C 180) ep)))))) (M ep (A (C (-85)) (M (C 225) ep)))))) (M ep (A (C 180) (M ep (A (C 100) (M ep (A (C (-40)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-395)) (M em (A (A (C (-175)) (M em (A (A (C 110) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-400)) (M (C 180) ep)))))) (M ep (A (C 50) (M (C 270) ep)))))) (M ep (A (C 435) (M ep (A (C 145) (M ep (A (C (-80)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 35) (M em (A (A (C (-75)) (M (C 60) ep)) (M em (A (C (-20)) (M (C (-120)) ep)))))) (M ep (A (C 360) (M (C 120) ep))))) (M en (A (M (C 30) (P ep 2)) (M em (A (A (C 100) (M em (A (A (C 90) (M (C 20) em)) (M (C 120) ep)))) (M ep (A (C 180) (M (C 60) ep)))))))) (M ep (A (C (-15)) (M (C 15) ep)))))) (M ep (A (C (-20)) (M ep (A (C (-40)) (M ep (A (C (-40)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_11_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-190:ℝ)*p)+(m*((240+((-300:ℝ)*p))+(m*((300+((-110:ℝ)*p))+(96*m))))))))+((p^(2:ℕ))*(10+((-10:ℝ)*(p^(2:ℕ)))))))+(n*(((m*(((-156:ℝ)+(m*(((-430:ℝ)+(m*((45+(m*((520+((-370:ℝ)*p))+(201*m))))+(p*((-775:ℝ)+(225*p))))))+(p*((-65:ℝ)+(405*p))))))+(p*(320+(p*(170+(p*((-40:ℝ)+((-50:ℝ)*p)))))))))+(n*(((m*(((-116:ℝ)+(m*(((-750:ℝ)+(m*(((-580:ℝ)+(m*((180+((-300:ℝ)*p))+(126*m))))+(p*((-620:ℝ)+(270*p))))))+(p*(450+(540*p))))))+(p*(710+(p*(150+(p*((-120:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((165+(m*(((-90:ℝ)+(270*p))+(m*((-255:ℝ)+((-180:ℝ)*p))))))+(p*(405+(45*p)))))+(n*((90*(p^(2:ℕ)))+(m*((240+(m*((270+(30*m))+(180*p))))+(p*(180+(90*p))))))))+(p*((-45:ℝ)+(45*p))))))+(p*((-40:ℝ)+(p*((-80:ℝ)+(p*((-80:ℝ)+((-40:ℝ)*p))))))))))+((p^(2:ℕ))*(20+((-20:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_11_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity01,b011_11_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M (C (-190)) ep) (M em (A (A (C 240) (M (C (-300)) ep)) (M em (A (A (C 300) (M (C (-110)) ep)) (M (C 96) em)))))))) (M (P ep 2) (A (C 10) (M (C (-10)) (P ep 2)))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-430)) (M em (A (A (C 45) (M em (A (A (C 520) (M (C (-370)) ep)) (M (C 201) em)))) (M ep (A (C (-775)) (M (C 225) ep)))))) (M ep (A (C (-65)) (M (C 405) ep)))))) (M ep (A (C 320) (M ep (A (C 170) (M ep (A (C (-40)) (M (C (-50)) ep))))))))) (M en (A (A (M em (A (A (C (-116)) (M em (A (A (C (-750)) (M em (A (A (C (-580)) (M em (A (A (C 180) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-620)) (M (C 270) ep)))))) (M ep (A (C 450) (M (C 540) ep)))))) (M ep (A (C 710) (M ep (A (C 150) (M ep (A (C (-120)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 165) (M em (A (A (C (-90)) (M (C 270) ep)) (M em (A (C (-255)) (M (C (-180)) ep)))))) (M ep (A (C 405) (M (C 45) ep))))) (M en (A (M (C 90) (P ep 2)) (M em (A (A (C 240) (M em (A (A (C 270) (M (C 30) em)) (M (C 180) ep)))) (M ep (A (C 180) (M (C 90) ep)))))))) (M ep (A (C (-45)) (M (C 45) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-80)) (M ep (A (C (-80)) (M (C (-40)) ep)))))))))) (M (P ep 2) (A (C 20) (M (C (-20)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_12_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-230:ℝ)*p)+(m*((300+((-420:ℝ)*p))+(m*((420+((-190:ℝ)*p))+(156*m))))))))+((p^(2:ℕ))*(5+((-5:ℝ)*(p^(2:ℕ)))))))+(n*(((m*(((-156:ℝ)+(m*(((-530:ℝ)+(m*(((-30:ℝ)+(m*((710+((-620:ℝ)*p))+(366*m))))+(p*((-980:ℝ)+(270*p))))))+(p*(20+(450*p))))))+(p*(370+(p*(190+(p*((-20:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*(((-76:ℝ)+(m*(((-930:ℝ)+(m*(((-1010:ℝ)+(m*((60+((-480:ℝ)*p))+(216*m))))+(p*((-370:ℝ)+(360*p))))))+(p*(960+(540*p))))))+(p*(790+(p*(60+(p*((-120:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((300+(m*((m*(((-480:ℝ)+((-180:ℝ)*m))+(180*p)))+(p*(450+((-180:ℝ)*p))))))+(p*(180+((-90:ℝ)*p)))))+(n*((180*(p^(2:ℕ)))+(m*((330+(180*(p^(2:ℕ))))+(m*(450+(120*m))))))))+(p*((-90:ℝ)+(90*p))))))+(p*((-50:ℝ)+(p*((-100:ℝ)+(p*((-100:ℝ)+((-50:ℝ)*p))))))))))+((p^(2:ℕ))*(25+((-25:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_12_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity01,b011_12_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (M (C (-230)) ep) (M em (A (A (C 300) (M (C (-420)) ep)) (M em (A (A (C 420) (M (C (-190)) ep)) (M (C 156) em)))))))) (M (P ep 2) (A (C 5) (M (C (-5)) (P ep 2)))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-530)) (M em (A (A (C (-30)) (M em (A (A (C 710) (M (C (-620)) ep)) (M (C 366) em)))) (M ep (A (C (-980)) (M (C 270) ep)))))) (M ep (A (C 20) (M (C 450) ep)))))) (M ep (A (C 370) (M ep (A (C 190) (M ep (A (C (-20)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C (-76)) (M em (A (A (C (-930)) (M em (A (A (C (-1010)) (M em (A (A (C 60) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C (-370)) (M (C 360) ep)))))) (M ep (A (C 960) (M (C 540) ep)))))) (M ep (A (C 790) (M ep (A (C 60) (M ep (A (C (-120)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 300) (M em (A (M em (A (A (C (-480)) (M (C (-180)) em)) (M (C 180) ep))) (M ep (A (C 450) (M (C (-180)) ep)))))) (M ep (A (C 180) (M (C (-90)) ep))))) (M en (A (M (C 180) (P ep 2)) (M em (A (A (C 330) (M (C 180) (P ep 2))) (M em (A (C 450) (M (C 120) em)))))))) (M ep (A (C (-90)) (M (C 90) ep)))))) (M ep (A (C (-50)) (M ep (A (C (-100)) (M ep (A (C (-100)) (M (C (-50)) ep)))))))))) (M (P ep 2) (A (C 25) (M (C (-25)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_13_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/60)*((m*((-6:ℝ)+(m*(((-45:ℝ)*p)+(m*((60+((-90:ℝ)*p))+(m*((90+((-45:ℝ)*p))+(36*m)))))))))+(n*(((m*(((-26:ℝ)+(m*(((-105:ℝ)+(m*(((-10:ℝ)+(m*((165+((-160:ℝ)*p))+(96*m))))+(p*((-220:ℝ)+(60*p))))))+(p*(10+(90*p))))))+(p*(70+(p*(35+((-5:ℝ)*(p^(2:ℕ)))))))))+(n*(((m*(((-6:ℝ)+(m*(((-200:ℝ)+(m*(((-270:ℝ)+(m*(((-10:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*((-20:ℝ)+(90*p))))))+(p*(290+(90*p))))))+(p*(160+(p*((-20:ℝ)+(p*((-20:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((80+(m*((30+(m*(((-140:ℝ)+((-90:ℝ)*m))+(150*p))))+(p*(150+((-90:ℝ)*p))))))+(p*((-30:ℝ)+((-60:ℝ)*p)))))+(n*((60*(p^(2:ℕ)))+(m*((70+(m*((120+((-60:ℝ)*p))+(50*m))))+(p*((-60:ℝ)+(60*p))))))))+(p*((-30:ℝ)+(30*p))))))+(p*((-10:ℝ)+(p*((-20:ℝ)+(p*((-20:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(5+((-5:ℝ)*(p^(2:ℕ)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_13_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity01,b011_13_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (C (-6)) (M em (A (M (C (-45)) ep) (M em (A (A (C 60) (M (C (-90)) ep)) (M em (A (A (C 90) (M (C (-45)) ep)) (M (C 36) em))))))))) (M en (A (A (M em (A (A (C (-26)) (M em (A (A (C (-105)) (M em (A (A (C (-10)) (M em (A (A (C 165) (M (C (-160)) ep)) (M (C 96) em)))) (M ep (A (C (-220)) (M (C 60) ep)))))) (M ep (A (C 10) (M (C 90) ep)))))) (M ep (A (C 70) (M ep (A (C 35) (M (C (-5)) (P ep 2)))))))) (M en (A (A (M em (A (A (C (-6)) (M em (A (A (C (-200)) (M em (A (A (C (-270)) (M em (A (A (C (-10)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C (-20)) (M (C 90) ep)))))) (M ep (A (C 290) (M (C 90) ep)))))) (M ep (A (C 160) (M ep (A (C (-20)) (M ep (A (C (-20)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 80) (M em (A (A (C 30) (M em (A (A (C (-140)) (M (C (-90)) em)) (M (C 150) ep)))) (M ep (A (C 150) (M (C (-90)) ep)))))) (M ep (A (C (-30)) (M (C (-60)) ep))))) (M en (A (M (C 60) (P ep 2)) (M em (A (A (C 70) (M em (A (A (C 120) (M (C (-60)) ep)) (M (C 50) em)))) (M ep (A (C (-60)) (M (C 60) ep)))))))) (M ep (A (C (-30)) (M (C 30) ep)))))) (M ep (A (C (-10)) (M ep (A (C (-20)) (M ep (A (C (-20)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 5) (M (C (-5)) (P ep 2)))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_20_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/240)*((m*(((-24:ℝ)+((m^(2:ℕ))*((120+(m*(135+(39*m))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))+(n*(((m*(((-104:ℝ)+(m*(((-320:ℝ)+(m*(((-55:ℝ)+(m*((185+((-100:ℝ)*p))+(84*m))))+(p*((-300:ℝ)+((-60:ℝ)*p))))))+(p*((-245:ℝ)+((-45:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-40:ℝ)+(p*(40+(40*p)))))))))+(n*(((m*((96+(m*(((-235:ℝ)+(m*(((-225:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-100:ℝ)+(60*p))))))+(p*(230+(90*p))))))+(p*(275+(p*((-125:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((275+(m*((15+(360*p))+(m*((-80:ℝ)+(120*p))))))+(p*(480+(60*p)))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_20_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity01,b011_20_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M (P em 2) (A (A (C 120) (M em (A (C 135) (M (C 39) em)))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-320)) (M em (A (A (C (-55)) (M em (A (A (C 185) (M (C (-100)) ep)) (M (C 84) em)))) (M ep (A (C (-300)) (M (C (-60)) ep)))))) (M ep (A (C (-245)) (M (C (-45)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-40)) (M ep (A (C 40) (M (C 40) ep))))))))) (M en (A (A (M em (A (A (C 96) (M em (A (A (C (-235)) (M em (A (A (C (-225)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-100)) (M (C 60) ep)))))) (M ep (A (C 230) (M (C 90) ep)))))) (M ep (A (C 275) (M ep (A (C (-125)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 275) (M em (A (A (C 15) (M (C 360) ep)) (M em (A (C (-80)) (M (C 120) ep)))))) (M ep (A (C 480) (M (C 60) ep))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_21_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*(240+(m*(300+(96*m))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-620:ℝ)+(m*(((-255:ℝ)+(m*((410+((-220:ℝ)*p))+(201*m))))+(p*((-645:ℝ)+((-45:ℝ)*p))))))+(p*((-425:ℝ)+((-45:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-10:ℝ)+(p*(100+(70*p)))))))))+(n*(((m*((224+(m*(((-390:ℝ)+(m*(((-710:ℝ)+(m*((30+((-300:ℝ)*p))+(126*m))))+(p*((-350:ℝ)+(90*p))))))+(p*(540+(180*p))))))+(p*(470+(p*((-210:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((525+(m*((270+(900*p))+(m*((-255:ℝ)+(180*p))))))+(p*(675+((-45:ℝ)*p)))))+(n*((m*((150+(m*(((-150:ℝ)*m)+(180*p))))+(p*(270+(90*p)))))+(p*(90+(90*p))))))+(p*((-45:ℝ)+((-45:ℝ)*p))))))+(p*((-80:ℝ)+(p*((-200:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p))))))))))+((p^(2:ℕ))*(60+(p*(120+(60*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_21_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity01,b011_21_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (C 240) (M em (A (C 300) (M (C 96) em)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-620)) (M em (A (A (C (-255)) (M em (A (A (C 410) (M (C (-220)) ep)) (M (C 201) em)))) (M ep (A (C (-645)) (M (C (-45)) ep)))))) (M ep (A (C (-425)) (M (C (-45)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-10)) (M ep (A (C 100) (M (C 70) ep))))))))) (M en (A (A (M em (A (A (C 224) (M em (A (A (C (-390)) (M em (A (A (C (-710)) (M em (A (A (C 30) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-350)) (M (C 90) ep)))))) (M ep (A (C 540) (M (C 180) ep)))))) (M ep (A (C 470) (M ep (A (C (-210)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 525) (M em (A (A (C 270) (M (C 900) ep)) (M em (A (C (-255)) (M (C 180) ep)))))) (M ep (A (C 675) (M (C (-45)) ep))))) (M en (A (M em (A (A (C 150) (M em (A (M (C (-150)) em) (M (C 180) ep)))) (M ep (A (C 270) (M (C 90) ep))))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C (-45)) (M (C (-45)) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-200)) (M ep (A (C (-160)) (M (C (-40)) ep)))))))))) (M (P ep 2) (A (C 60) (M ep (A (C 120) (M (C 60) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_22_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*(300+(m*(420+(156*m))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-760:ℝ)+((-460:ℝ)*p))+(m*(((-450:ℝ)+((-840:ℝ)*p))+(m*((520+((-380:ℝ)*p))+(366*m))))))))+(p*((-20:ℝ)+(p*(40+(p*(140+(80*p)))))))))+(n*(((m*((304+(m*(((-450:ℝ)+(m*(((-1150:ℝ)+(m*(((-180:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*((-370:ℝ)+(180*p))))))+(p*(780+(270*p))))))+(p*(550+(p*((-210:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((660+(m*((630+(m*(((-210:ℝ)+((-180:ℝ)*m))+(540*p))))+(p*(1170+((-180:ℝ)*p))))))+(p*(540+((-270:ℝ)*p)))))+(n*((m*((60+((-60:ℝ)*(m^(2:ℕ))))+(p*(180+(180*p)))))+(p*(180+(180*p))))))+(p*((-90:ℝ)+((-90:ℝ)*p))))))+(p*((-100:ℝ)+(p*((-250:ℝ)+(p*((-200:ℝ)+((-50:ℝ)*p))))))))))+((p^(2:ℕ))*(75+(p*(150+(75*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_22_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity01,b011_22_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (C 300) (M em (A (C 420) (M (C 156) em)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-760)) (M (C (-460)) ep)) (M em (A (A (C (-450)) (M (C (-840)) ep)) (M em (A (A (C 520) (M (C (-380)) ep)) (M (C 366) em)))))))) (M ep (A (C (-20)) (M ep (A (C 40) (M ep (A (C 140) (M (C 80) ep))))))))) (M en (A (A (M em (A (A (C 304) (M em (A (A (C (-450)) (M em (A (A (C (-1150)) (M em (A (A (C (-180)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C (-370)) (M (C 180) ep)))))) (M ep (A (C 780) (M (C 270) ep)))))) (M ep (A (C 550) (M ep (A (C (-210)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 660) (M em (A (A (C 630) (M em (A (A (C (-210)) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C 1170) (M (C (-180)) ep)))))) (M ep (A (C 540) (M (C (-270)) ep))))) (M en (A (M em (A (A (C 60) (M (C (-60)) (P em 2))) (M ep (A (C 180) (M (C 180) ep))))) (M ep (A (C 180) (M (C 180) ep)))))) (M ep (A (C (-90)) (M (C (-90)) ep)))))) (M ep (A (C (-100)) (M ep (A (C (-250)) (M ep (A (C (-200)) (M (C (-50)) ep)))))))))) (M (P ep 2) (A (C 75) (M ep (A (C 150) (M (C 75) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_23_identity (n m p : ℝ) :
    cubicCoeffs (quad01 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/60)*((m*((-6:ℝ)+((m^(2:ℕ))*(60+(m*(90+(36*m)))))))+(n*(((m*(((-26:ℝ)+(m*(((-150:ℝ)+((-90:ℝ)*p))+(m*(((-100:ℝ)+((-180:ℝ)*p))+(m*((120+((-90:ℝ)*p))+(96*m))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))+(n*(((m*((64+(m*(((-100:ℝ)+(m*(((-310:ℝ)+(m*(((-80:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*((-80:ℝ)+(60*p))))))+(p*(200+(90*p))))))+(p*(120+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((140+(m*((210+(m*(((-20:ℝ)+((-90:ℝ)*m))+(210*p))))+(p*(270+((-90:ℝ)*p))))))+(p*(30+((-120:ℝ)*p)))))+(n*((m*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m)))))+(p*(60+(60*p))))))+(p*((-30:ℝ)+((-30:ℝ)*p))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad01,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b011_23_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled01 (v+h+r+2) (v+1) (v+h+1)) (((v+h+1)*(1 + (v+h+r+2)))) (((v+h+r+2) + ((-1:ℝ)*(v+h+1)))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity01,b011_23_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (C (-6)) (M (P em 2) (A (C 60) (M em (A (C 90) (M (C 36) em))))))) (M en (A (A (M em (A (A (C (-26)) (M em (A (A (C (-150)) (M (C (-90)) ep)) (M em (A (A (C (-100)) (M (C (-180)) ep)) (M em (A (A (C 120) (M (C (-90)) ep)) (M (C 96) em)))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))) (M en (A (A (M em (A (A (C 64) (M em (A (A (C (-100)) (M em (A (A (C (-310)) (M em (A (A (C (-80)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C (-80)) (M (C 60) ep)))))) (M ep (A (C 200) (M (C 90) ep)))))) (M ep (A (C 120) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 140) (M em (A (A (C 210) (M em (A (A (C (-20)) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C 270) (M (C (-90)) ep)))))) (M ep (A (C 30) (M (C (-120)) ep))))) (M en (A (M em (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em))))) (M ep (A (C 60) (M (C 60) ep)))))) (M ep (A (C (-30)) (M (C (-30)) ep)))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_scaled_011_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (scaled01 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1 + (v+h+r+2)))+((v+h+r+2) + ((-1:ℝ)*(v+h+1)))*u) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  apply eval_nonneg _ _ _ _ _ _ _ hu hU hw hW
  intro i j
  fin_cases i <;> fin_cases j
  · exact b011_00_nonneg v h r hv hh hr
  · exact b011_01_nonneg v h r hv hh hr
  · exact b011_02_nonneg v h r hv hh hr
  · exact b011_03_nonneg v h r hv hh hr
  · exact b011_10_nonneg v h r hv hh hr
  · exact b011_11_nonneg v h r hv hh hr
  · exact b011_12_nonneg v h r hv hh hr
  · exact b011_13_nonneg v h r hv hh hr
  · exact b011_20_nonneg v h r hv hh hr
  · exact b011_21_nonneg v h r hv hh hr
  · exact b011_22_nonneg v h r hv hh hr
  · exact b011_23_nonneg v h r hv hh hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_011_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (coeff01 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1/((v+h+r+2))^(1:ℕ)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  have hn : v+h+r+2≠0 := by positivity
  have hM : 1+(v+h+r+2)≠0 := by positivity
  rw [eval_scale _ _ _ (coeff_scale01 _ _ _)]
  have he : ((v+h+r+2)*((v+h+r+2)+1))*(((v+h+1)*(1/((v+h+r+2))^(1:ℕ)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u)=((v+h+1)*(1 + (v+h+r+2)))+((v+h+r+2) + ((-1:ℝ)*(v+h+1)))*u := by
    field_simp [hn,hM]
    <;> ring
  rw [he]
  exact eval_scaled_011_nonneg v h r u w hv hh hr hu hU hw hW

end PutBernstein


namespace PutBernstein
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def scaled10 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + p)*(((((-3:ℝ) + ((-45:ℝ)*(m)^(3:ℕ))) + (((-23:ℝ)*(n)^(2:ℕ)) + (((-20:ℝ)*(n)^(3:ℕ)) + ((-13:ℝ)*n)))) + ((((-10:ℝ)*(n)^(4:ℕ)) + (18*(m)^(4:ℕ))) + ((30*(m)^(2:ℕ)) + (((-195:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-165:ℝ)*n*(m)^(3:ℕ)))))) + (((((-60:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + (60*(m)^(3:ℕ)*(n)^(4:ℕ))) + ((60*(m)^(4:ℕ)*(n)^(4:ℕ)) + ((78*n*(m)^(4:ℕ)) + (100*(m)^(2:ℕ)*(n)^(4:ℕ))))) + (((120*(m)^(4:ℕ)*(n)^(3:ℕ)) + (130*n*(m)^(2:ℕ))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((200*(m)^(2:ℕ)*(n)^(3:ℕ)) + (230*(m)^(2:ℕ)*(n)^(2:ℕ)))))))), ((1:ℝ)/4*(1 + p)*(((((p)^(2:ℕ) + (p)^(4:ℕ)) + (((-4:ℝ)*(m)^(2:ℕ)) + (((-4:ℝ)*(m)^(4:ℕ)) + ((-4:ℝ)*(n)^(2:ℕ))))) + (((2*(p)^(3:ℕ)) + (4*(m)^(3:ℕ))) + (((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + (((-18:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((-14:ℝ)*n*(m)^(2:ℕ)))))) + (((((-14:ℝ)*n*(m)^(4:ℕ)) + ((-12:ℝ)*p*(n)^(2:ℕ))) + (((-12:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ)) + (((-12:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-12:ℝ)*(m)^(4:ℕ)*(n)^(3:ℕ))))) + ((((-12:ℝ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (((-4:ℝ)*(n)^(2:ℕ)*(p)^(3:ℕ)) + (2*n*(p)^(2:ℕ)))) + ((2*n*(p)^(4:ℕ)) + ((4*n*(p)^(3:ℕ)) + (8*n*(m)^(3:ℕ)))))))), 0, ((-1:ℝ)/2*(1 + p)*(((p + (p)^(2:ℕ)) + (((-1:ℝ)*m) + (((-1:ℝ)*(m)^(2:ℕ)) + ((-2:ℝ)*(n)^(2:ℕ))))) + ((((-2:ℝ)*m*n) + ((-2:ℝ)*n*(m)^(2:ℕ))) + (((-2:ℝ)*p*(n)^(2:ℕ)) + ((2*n*p) + (2*n*(p)^(2:ℕ)))))))],
    ![((-1:ℝ)/2*(m)^(2:ℕ)*(1 + p)*(((3 + (((-6:ℝ)*m) + (3*(m)^(2:ℕ)))) + ((8*(n)^(3:ℕ)) + ((10*n) + (12*(n)^(2:ℕ))))) + ((((-16:ℝ)*m*n) + (((-12:ℝ)*m*(n)^(2:ℕ)) + (4*m*(n)^(3:ℕ)))) + ((8*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((10*n*(m)^(2:ℕ)) + (12*(m)^(2:ℕ)*(n)^(2:ℕ))))))), ((-1:ℝ)/3*(1 + p)*(((p + (((-8:ℝ)*(m)^(3:ℕ)) + ((-6:ℝ)*n))) + ((((-4:ℝ)*m) + (2*(p)^(3:ℕ))) + ((3*(p)^(2:ℕ)) + (6*(m)^(2:ℕ))))) + (((((-18:ℝ)*n*(m)^(3:ℕ)) + ((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-12:ℝ)*n*p) + ((-9:ℝ)*m*n))) + ((((-9:ℝ)*m*(n)^(2:ℕ)) + ((-9:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ))) + (((-6:ℝ)*n*(p)^(2:ℕ)) + (9*n*(m)^(2:ℕ))))))), 0, (2*(1 + p)*(p + (((-1:ℝ)*m) + ((-1:ℝ)*n))))],
    ![((1:ℝ)/2*m*(1 + p)*(((1 + ((-3:ℝ)*m)) + ((2*n) + (2*(m)^(2:ℕ)))) + (((2*(n)^(2:ℕ)) + ((-6:ℝ)*m*n)) + ((4*n*(m)^(2:ℕ)) + (4*(m)^(2:ℕ)*(n)^(2:ℕ)))))), ((-1:ℝ)/2*(1 + p)*((2 + ((-3:ℝ)*m)) + ((2*p) + ((3*(m)^(2:ℕ)) + (6*n*(m)^(2:ℕ)))))), 0, 1]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff_scale10 (n m p : ℝ) (i : Fin 3) (j : Fin 4) :
    coeff10 n m p i j=(n*(n+1))^i.val*scaled10 n m p i j := by
  fin_cases i <;> fin_cases j
  all_goals simp only [coeff10,scaled10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad10 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + p)*((((((-3:ℝ) + ((-45:ℝ)*(m)^(3:ℕ))) + (((-13:ℝ)*n) + (((-8:ℝ)*(n)^(2:ℕ)) + (10*(n)^(3:ℕ))))) + (((18*(m)^(4:ℕ)) + ((20*(n)^(4:ℕ)) + (30*(m)^(2:ℕ)))) + (((-345:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-270:ℝ)*m*(n)^(3:ℕ)) + ((-240:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))))) + (((((-210:ℝ)*n*(m)^(3:ℕ)) + (((-195:ℝ)*m*(n)^(2:ℕ)) + ((-120:ℝ)*m*(n)^(4:ℕ)))) + (((-60:ℝ)*(m)^(3:ℕ)*(n)^(4:ℕ)) + (((-45:ℝ)*m*n) + (15*(n)^(2:ℕ)*(p)^(2:ℕ))))) + (((30*p*(n)^(2:ℕ)) + ((30*(n)^(3:ℕ)*(p)^(2:ℕ)) + (30*(n)^(4:ℕ)*(p)^(2:ℕ)))) + ((60*p*(n)^(3:ℕ)) + ((60*p*(n)^(4:ℕ)) + (60*(m)^(4:ℕ)*(n)^(4:ℕ))))))) + (((((78*n*(m)^(4:ℕ)) + ((100*(m)^(2:ℕ)*(n)^(4:ℕ)) + (120*(m)^(4:ℕ)*(n)^(3:ℕ)))) + ((138*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((220*n*(m)^(2:ℕ)) + (440*(m)^(2:ℕ)*(n)^(3:ℕ))))) + (((500*(m)^(2:ℕ)*(n)^(2:ℕ)) + (((-360:ℝ)*m*p*(n)^(3:ℕ)) + ((-240:ℝ)*m*p*(n)^(2:ℕ)))) + (((-180:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + (((-150:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-120:ℝ)*m*p*(n)^(4:ℕ)))))) + (((((-120:ℝ)*p*(m)^(3:ℕ)*(n)^(4:ℕ)) + (((-90:ℝ)*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + ((-45:ℝ)*m*n*p))) + (((-45:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (((-45:ℝ)*n*p*(m)^(3:ℕ)) + (30*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ))))) + (((60*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + ((60*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (60*(m)^(2:ℕ)*(n)^(4:ℕ)*(p)^(2:ℕ)))) + ((90*n*p*(m)^(2:ℕ)) + ((300*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + (300*p*(m)^(2:ℕ)*(n)^(3:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(((((((-12:ℝ)*(m)^(3:ℕ)) + ((-6:ℝ)*(p)^(3:ℕ))) + (((-3:ℝ)*(p)^(2:ℕ)) + ((-3:ℝ)*(p)^(4:ℕ)))) + (((12*(m)^(2:ℕ)) + (12*(m)^(4:ℕ))) + (((-72:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-56:ℝ)*n*(m)^(3:ℕ))))) + (((((-54:ℝ)*m*(n)^(2:ℕ)) + ((-36:ℝ)*m*(n)^(3:ℕ))) + (((-36:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-16:ℝ)*m*n))) + (((2*n*(p)^(4:ℕ)) + (4*n*p)) + ((8*n*(p)^(3:ℕ)) + ((10*n*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ))))))) + (((((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + (42*n*(m)^(4:ℕ))) + ((54*(m)^(4:ℕ)*(n)^(2:ℕ)) + (66*n*(m)^(2:ℕ)))) + (((108*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-72:ℝ)*m*p*(n)^(2:ℕ))) + (((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ))))) + (((((-36:ℝ)*m*p*(n)^(3:ℕ)) + ((-32:ℝ)*n*p*(m)^(3:ℕ))) + (((-18:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((-16:ℝ)*m*n*p))) + (((18*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (24*n*p*(m)^(2:ℕ))) + ((36*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (72*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + (((-1:ℝ)*m) + ((-1:ℝ)*p))) + ((2*n) + (((-2:ℝ)*m*n) + (2*n*p)))))],
    ![((1:ℝ)/60*m*(1 + p)*((((((-6:ℝ) + (((-135:ℝ)*(m)^(3:ℕ)) + ((-45:ℝ)*m))) + ((4*n) + ((36*(m)^(4:ℕ)) + (40*(n)^(4:ℕ))))) + (((44*(n)^(2:ℕ)) + ((80*(n)^(3:ℕ)) + (150*(m)^(2:ℕ)))) + ((((-870:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-750:ℝ)*m*(n)^(2:ℕ))) + (((-660:ℝ)*m*(n)^(3:ℕ)) + ((-600:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))))) + (((((-570:ℝ)*n*(m)^(3:ℕ)) + (((-330:ℝ)*m*n) + ((-240:ℝ)*m*(n)^(4:ℕ)))) + ((((-120:ℝ)*(m)^(3:ℕ)*(n)^(4:ℕ)) + ((-45:ℝ)*m*p)) + (((-45:ℝ)*p*(m)^(3:ℕ)) + (30*n*(p)^(2:ℕ))))) + (((60*n*p) + ((60*(n)^(4:ℕ)*(p)^(2:ℕ)) + (90*p*(m)^(2:ℕ)))) + (((90*(n)^(2:ℕ)*(p)^(2:ℕ)) + (120*p*(n)^(4:ℕ))) + ((120*(m)^(4:ℕ)*(n)^(4:ℕ)) + (120*(n)^(3:ℕ)*(p)^(2:ℕ))))))) + (((((156*n*(m)^(4:ℕ)) + ((180*p*(n)^(2:ℕ)) + (200*(m)^(2:ℕ)*(n)^(4:ℕ)))) + (((240*p*(n)^(3:ℕ)) + (240*(m)^(4:ℕ)*(n)^(3:ℕ))) + ((276*(m)^(4:ℕ)*(n)^(2:ℕ)) + (740*n*(m)^(2:ℕ))))) + (((940*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((1300*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-1020:ℝ)*m*p*(n)^(2:ℕ)))) + ((((-840:ℝ)*m*p*(n)^(3:ℕ)) + ((-480:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-480:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-420:ℝ)*m*n*p))))) + (((((-270:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (((-240:ℝ)*m*p*(n)^(4:ℕ)) + ((-240:ℝ)*n*p*(m)^(3:ℕ)))) + ((((-240:ℝ)*p*(m)^(3:ℕ)*(n)^(4:ℕ)) + ((-180:ℝ)*m*(n)^(3:ℕ)*(p)^(2:ℕ))) + (((-90:ℝ)*m*n*(p)^(2:ℕ)) + (60*n*(m)^(2:ℕ)*(p)^(2:ℕ))))) + (((120*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + ((120*(m)^(2:ℕ)*(n)^(4:ℕ)*(p)^(2:ℕ)) + (180*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)))) + (((240*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (540*n*p*(m)^(2:ℕ))) + ((780*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + (1020*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*((((((p)^(4:ℕ) + ((-28:ℝ)*(m)^(3:ℕ))) + (((-8:ℝ)*m) + ((2*p) + (4*(p)^(3:ℕ))))) + (((5*(p)^(2:ℕ)) + (12*(m)^(4:ℕ))) + ((24*(m)^(2:ℕ)) + (((-108:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-92:ℝ)*n*(m)^(3:ℕ)))))) + (((((-72:ℝ)*m*(n)^(2:ℕ)) + ((-52:ℝ)*m*n)) + (((-36:ℝ)*m*(n)^(3:ℕ)) + (((-36:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-16:ℝ)*p*(m)^(3:ℕ))))) + ((((-8:ℝ)*m*p) + (2*n*(p)^(4:ℕ))) + ((4*n*p) + ((8*n*(p)^(3:ℕ)) + (10*n*(p)^(2:ℕ))))))) + (((((12*p*(m)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ))) + ((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + ((42*n*(m)^(4:ℕ)) + (54*(m)^(4:ℕ)*(n)^(2:ℕ))))) + (((102*n*(m)^(2:ℕ)) + (126*(m)^(2:ℕ)*(n)^(2:ℕ))) + (((-108:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-90:ℝ)*m*p*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)))))) + (((((-70:ℝ)*m*n*p) + ((-68:ℝ)*n*p*(m)^(3:ℕ))) + (((-36:ℝ)*m*p*(n)^(3:ℕ)) + (((-18:ℝ)*m*n*(p)^(2:ℕ)) + ((-18:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ))))) + (((18*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + ((36*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)))) + ((54*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((78*n*p*(m)^(2:ℕ)) + (126*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(1 + (2*n))*(p + ((-1:ℝ)*m))*(1 + (p + ((-1:ℝ)*m))))],
    ![((1:ℝ)/30*m*(1 + p)*(((((12 + (((-90:ℝ)*m) + ((-90:ℝ)*(m)^(3:ℕ)))) + (((15*(p)^(2:ℕ)) + (18*(m)^(4:ℕ))) + ((20*(n)^(4:ℕ)) + (30*p)))) + (((47*n) + ((70*(n)^(3:ℕ)) + (82*(n)^(2:ℕ)))) + (((150*(m)^(2:ℕ)) + ((-555:ℝ)*m*(n)^(2:ℕ))) + (((-525:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-390:ℝ)*m*(n)^(3:ℕ)))))) + (((((-375:ℝ)*m*n) + (((-360:ℝ)*n*(m)^(3:ℕ)) + ((-360:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)))) + ((((-135:ℝ)*m*p) + ((-120:ℝ)*m*(n)^(4:ℕ))) + (((-60:ℝ)*(m)^(3:ℕ)*(n)^(4:ℕ)) + ((-45:ℝ)*m*(p)^(2:ℕ))))) + (((((-45:ℝ)*p*(m)^(3:ℕ)) + (30*(m)^(2:ℕ)*(p)^(2:ℕ))) + ((30*(n)^(4:ℕ)*(p)^(2:ℕ)) + (60*n*(p)^(2:ℕ)))) + (((60*p*(n)^(4:ℕ)) + (60*(m)^(4:ℕ)*(n)^(4:ℕ))) + ((78*n*(m)^(4:ℕ)) + (90*(n)^(3:ℕ)*(p)^(2:ℕ))))))) + (((((100*(m)^(2:ℕ)*(n)^(4:ℕ)) + ((105*(n)^(2:ℕ)*(p)^(2:ℕ)) + (120*n*p))) + (((120*(m)^(4:ℕ)*(n)^(3:ℕ)) + (138*(m)^(4:ℕ)*(n)^(2:ℕ))) + ((150*p*(m)^(2:ℕ)) + (180*p*(n)^(3:ℕ))))) + ((((210*p*(n)^(2:ℕ)) + (500*(m)^(2:ℕ)*(n)^(3:ℕ))) + ((580*n*(m)^(2:ℕ)) + (860*(m)^(2:ℕ)*(n)^(2:ℕ)))) + ((((-780:ℝ)*m*p*(n)^(2:ℕ)) + ((-555:ℝ)*m*n*p)) + (((-480:ℝ)*m*p*(n)^(3:ℕ)) + ((-330:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)))))) + (((((-300:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + (((-225:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((-195:ℝ)*n*p*(m)^(3:ℕ)))) + ((((-180:ℝ)*m*n*(p)^(2:ℕ)) + ((-120:ℝ)*m*p*(n)^(4:ℕ))) + (((-120:ℝ)*p*(m)^(3:ℕ)*(n)^(4:ℕ)) + ((-90:ℝ)*m*(n)^(3:ℕ)*(p)^(2:ℕ))))) + ((((60*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + (60*(m)^(2:ℕ)*(n)^(4:ℕ)*(p)^(2:ℕ))) + ((120*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (180*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)))) + (((210*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (480*p*(m)^(2:ℕ)*(n)^(3:ℕ))) + ((570*n*p*(m)^(2:ℕ)) + (840*p*(m)^(2:ℕ)*(n)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(((((12 + ((-44:ℝ)*(m)^(3:ℕ))) + (((-34:ℝ)*m) + ((5*(p)^(4:ℕ)) + (12*(m)^(4:ℕ))))) + (((26*(p)^(3:ℕ)) + ((40*p) + (49*(p)^(2:ℕ)))) + ((54*(m)^(2:ℕ)) + (((-144:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-128:ℝ)*n*(m)^(3:ℕ)))))) + (((((-90:ℝ)*m*(n)^(2:ℕ)) + ((-88:ℝ)*m*n)) + (((-52:ℝ)*m*p) + (((-36:ℝ)*m*(n)^(3:ℕ)) + ((-36:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ))))) + ((((-32:ℝ)*p*(m)^(3:ℕ)) + (((-18:ℝ)*m*(p)^(2:ℕ)) + (2*n*(p)^(4:ℕ)))) + ((4*n*p) + ((8*n*(p)^(3:ℕ)) + (10*n*(p)^(2:ℕ))))))) + (((((18*(m)^(2:ℕ)*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ))) + ((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + ((42*n*(m)^(4:ℕ)) + (54*(m)^(4:ℕ)*(n)^(2:ℕ))))) + (((60*p*(m)^(2:ℕ)) + ((144*(m)^(2:ℕ)*(n)^(2:ℕ)) + (174*n*(m)^(2:ℕ)))) + (((-144:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-124:ℝ)*m*n*p) + ((-108:ℝ)*m*p*(n)^(2:ℕ)))))) + (((((-104:ℝ)*n*p*(m)^(3:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ))) + (((-36:ℝ)*m*n*(p)^(2:ℕ)) + (((-36:ℝ)*m*p*(n)^(3:ℕ)) + ((-18:ℝ)*m*(n)^(2:ℕ)*(p)^(2:ℕ))))) + (((36*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)) + (72*n*(m)^(2:ℕ)*(p)^(2:ℕ)))) + ((90*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((180*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + (204*n*p*(m)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(1 + (p + ((-1:ℝ)*m)))*((2 + ((-1:ℝ)*m)) + ((3*p) + (((-2:ℝ)*m*n) + (2*n*p)))))]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad_identity10 (n m p : ℝ) :
    quadCoeffs (scaled10 n m p) ((n*(1 + p))) ((1 + p))=quad10 n m p := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [quadCoeffs,scaled10,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_00_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 0) ((m*n)) (m) 0=
      ((m*(1 + p))/60)*(((-6:ℝ)+(n*((((-26:ℝ)+(m*(((-90:ℝ)+((-90:ℝ)*p))+(m*((380+(180*p))+(m*(((-360:ℝ)+((-90:ℝ)*p))+(96*m))))))))+(n*((((-16:ℝ)+(m*(((-310:ℝ)+(m*((670+(m*(((-410:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(480+(60*p))))))+(p*((-400:ℝ)+((-90:ℝ)*p))))))+(n*(((20+(m*(((-270:ℝ)+(m*((340+((-90:ℝ)*m))+(210*p))))+(p*((-360:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(120+(60*p))))))+(p*(40+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p))))))))+((m^(2:ℕ))*(60+(m*((-90:ℝ)+(36*m)))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_00_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 0 := by
  rw [quad_identity10,b100_00_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (C (-6)) (M en (A (A (A (C (-26)) (M em (A (A (C (-90)) (M (C (-90)) ep)) (M em (A (A (C 380) (M (C 180) ep)) (M em (A (A (C (-360)) (M (C (-90)) ep)) (M (C 96) em)))))))) (M en (A (A (A (C (-16)) (M em (A (A (C (-310)) (M em (A (A (C 670) (M em (A (A (C (-410)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 480) (M (C 60) ep)))))) (M ep (A (C (-400)) (M (C (-90)) ep)))))) (M en (A (A (A (C 20) (M em (A (A (C (-270)) (M em (A (A (C 340) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-360)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 40) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep)))))))) (M (P em 2) (A (C 60) (M em (A (C (-90)) (M (C 36) em))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_01_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 0) ((m*n)) (m) 1=
      ((m*(1 + p))/180)*((((-18:ℝ)+(n*((((-78:ℝ)+(m*(((-190:ℝ)+((-190:ℝ)*p))+(m*((810+(420*p))+(m*(((-800:ℝ)+((-110:ℝ)*p))+(78*m))))))))+(n*((((-48:ℝ)+(m*(((-660:ℝ)+(m*((1470+(990*p))+(m*(((-780:ℝ)+((-60:ℝ)*p))+(18*m))))))+(p*((-840:ℝ)+((-180:ℝ)*p))))))+(n*(((60+(m*(((-630:ℝ)+(m*((840+((-270:ℝ)*m))+(630*p))))+(p*((-900:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(360+(180*p))))))+(p*(120+(p*((-60:ℝ)+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-5:ℝ)+(p*(50+(35*p))))))))))+((m^(2:ℕ))*(120+(m*((-210:ℝ)+(48*m))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_01_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 1 := by
  rw [quad_identity10,b100_01_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M en (A (A (A (C (-78)) (M em (A (A (C (-190)) (M (C (-190)) ep)) (M em (A (A (C 810) (M (C 420) ep)) (M em (A (A (C (-800)) (M (C (-110)) ep)) (M (C 78) em)))))))) (M en (A (A (A (C (-48)) (M em (A (A (C (-660)) (M em (A (A (C 1470) (M (C 990) ep)) (M em (A (A (C (-780)) (M (C (-60)) ep)) (M (C 18) em)))))) (M ep (A (C (-840)) (M (C (-180)) ep)))))) (M en (A (A (A (C 60) (M em (A (A (C (-630)) (M em (A (A (C 840) (M (C (-270)) em)) (M (C 630) ep)))) (M ep (A (C (-900)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 120) (M ep (A (C (-60)) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-5)) (M ep (A (C 50) (M (C 35) ep)))))))))) (M (P em 2) (A (C 120) (M em (A (C (-210)) (M (C 48) em)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_02_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 0) ((m*n)) (m) 2=
      ((m*(1 + p))/180)*((((-18:ℝ)+(n*((((-78:ℝ)+(m*(((-110:ℝ)+((-110:ℝ)*p))+(m*((480+(m*(((-430:ℝ)+((-42:ℝ)*m))+(50*p))))+(p*(210+((-90:ℝ)*p))))))))+(n*((((-48:ℝ)+(m*(((-390:ℝ)+(m*((930+(720*p))+(m*(((-510:ℝ)+((-60:ℝ)*p))+(18*m))))))+(p*((-480:ℝ)+((-90:ℝ)*p))))))+(n*(((60+(m*(((-450:ℝ)+(m*((660+((-270:ℝ)*m))+(630*p))))+(p*((-720:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(360+(180*p))))))+(p*(120+(p*((-60:ℝ)+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*((-40:ℝ)+(p*((-55:ℝ)+(p*(10+(25*p))))))))))+((m^(2:ℕ))*(60+(m*((-150:ℝ)+((-12:ℝ)*m))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_02_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 2 := by
  rw [quad_identity10,b100_02_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M en (A (A (A (C (-78)) (M em (A (A (C (-110)) (M (C (-110)) ep)) (M em (A (A (C 480) (M em (A (A (C (-430)) (M (C (-42)) em)) (M (C 50) ep)))) (M ep (A (C 210) (M (C (-90)) ep)))))))) (M en (A (A (A (C (-48)) (M em (A (A (C (-390)) (M em (A (A (C 930) (M (C 720) ep)) (M em (A (A (C (-510)) (M (C (-60)) ep)) (M (C 18) em)))))) (M ep (A (C (-480)) (M (C (-90)) ep)))))) (M en (A (A (A (C 60) (M em (A (A (C (-450)) (M em (A (A (C 660) (M (C (-270)) em)) (M (C 630) ep)))) (M ep (A (C (-720)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 120) (M ep (A (C (-60)) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C (-40)) (M ep (A (C (-55)) (M ep (A (C 10) (M (C 25) ep)))))))))) (M (P em 2) (A (C 60) (M em (A (C (-150)) (M (C (-12)) em)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_03_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 0) ((m*n)) (m) 3=
      ((m*(1 + p))/60)*((((-6:ℝ)+(n*((((-26:ℝ)+(m*(((-10:ℝ)+((-10:ℝ)*p))+(m*((50+(m*(((-50:ℝ)+((-50:ℝ)*p))+(36*m))))+(p*(30+((-30:ℝ)*p))))))))+(n*((((-16:ℝ)+(m*(((-40:ℝ)+((-40:ℝ)*p))+(m*((130+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(210+(60*p))))))))+(n*(((20+(m*(((-90:ℝ)+(m*((160+((-90:ℝ)*m))+(210*p))))+(p*((-180:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(120+(60*p))))))+(p*(40+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-35:ℝ)+(p*((-10:ℝ)+(5*p))))))))))+((m^(2:ℕ))*((6*(m^(2:ℕ)))+(p*((-30:ℝ)+((-30:ℝ)*p))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_03_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(v+h+r+2))) ((v+1)) 3 := by
  rw [quad_identity10,b100_03_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-6)) (M en (A (A (A (C (-26)) (M em (A (A (C (-10)) (M (C (-10)) ep)) (M em (A (A (C 50) (M em (A (A (C (-50)) (M (C (-50)) ep)) (M (C 36) em)))) (M ep (A (C 30) (M (C (-30)) ep)))))))) (M en (A (A (A (C (-16)) (M em (A (A (C (-40)) (M (C (-40)) ep)) (M em (A (A (C 130) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 210) (M (C 60) ep)))))))) (M en (A (A (A (C 20) (M em (A (A (C (-90)) (M em (A (A (C 160) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-180)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 40) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-35)) (M ep (A (C (-10)) (M (C 5) ep)))))))))) (M (P em 2) (A (M (C 6) (P em 2)) (M ep (A (C (-30)) (M (C (-30)) ep)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_10_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 1) ((m*n)) (m) 0=
      ((m*(1 + p))/60)*(((-6:ℝ)+(m*(((-45:ℝ)+((-45:ℝ)*p))+(m*((150+(90*p))+(m*(((-135:ℝ)+((-45:ℝ)*p))+(36*m))))))))+(n*(((4+(m*(((-290:ℝ)+(m*((620+(m*(((-430:ℝ)+((-160:ℝ)*p))+(96*m))))+(p*(480+(60*p))))))+(p*((-380:ℝ)+((-90:ℝ)*p))))))+(n*(((44+(m*(((-490:ℝ)+(m*((790+(m*(((-410:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(630+(90*p))))))+(p*((-670:ℝ)+((-180:ℝ)*p))))))+(n*(((80+(m*(((-300:ℝ)+(m*((310+((-90:ℝ)*m))+(180*p))))+(p*((-390:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(240+(120*p))))))+(p*(160+(p*(40+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*(50+(p*(5+(p*((-20:ℝ)+((-5:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_10_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 0 := by
  rw [quad_identity10,b100_10_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (C (-6)) (M em (A (A (C (-45)) (M (C (-45)) ep)) (M em (A (A (C 150) (M (C 90) ep)) (M em (A (A (C (-135)) (M (C (-45)) ep)) (M (C 36) em)))))))) (M en (A (A (A (C 4) (M em (A (A (C (-290)) (M em (A (A (C 620) (M em (A (A (C (-430)) (M (C (-160)) ep)) (M (C 96) em)))) (M ep (A (C 480) (M (C 60) ep)))))) (M ep (A (C (-380)) (M (C (-90)) ep)))))) (M en (A (A (A (C 44) (M em (A (A (C (-490)) (M em (A (A (C 790) (M em (A (A (C (-410)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 630) (M (C 90) ep)))))) (M ep (A (C (-670)) (M (C (-180)) ep)))))) (M en (A (A (A (C 80) (M em (A (A (C (-300)) (M em (A (A (C 310) (M (C (-90)) em)) (M (C 180) ep)))) (M ep (A (C (-390)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 240) (M (C 120) ep)))))) (M ep (A (C 160) (M ep (A (C 40) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C 50) (M ep (A (C 5) (M ep (A (C (-20)) (M (C (-5)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_11_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 1) ((m*n)) (m) 1=
      ((m*(1 + p))/180)*((((-18:ℝ)+(m*(((-95:ℝ)+((-95:ℝ)*p))+(m*((330+(210*p))+(m*(((-265:ℝ)+((-55:ℝ)*p))+(48*m))))))))+(n*(((12+(m*(((-610:ℝ)+(m*((1350+(m*(((-830:ℝ)+((-140:ℝ)*p))+(78*m))))+(p*(1050+(90*p))))))+(p*((-790:ℝ)+((-180:ℝ)*p))))))+(n*(((132+(m*(((-1110:ℝ)+(m*((1740+(m*(((-780:ℝ)+((-60:ℝ)*p))+(18*m))))+(p*(1350+(90*p))))))+(p*((-1560:ℝ)+((-450:ℝ)*p))))))+(n*(((240+(m*(((-720:ℝ)+(m*((750+((-270:ℝ)*m))+(540*p))))+(p*((-990:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(720+(360*p))))))+(p*(480+(p*(120+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*(130+(p*((-35:ℝ)+(p*((-100:ℝ)+((-25:ℝ)*p))))))))))+(p*((-10:ℝ)+(p*((-25:ℝ)+(p*((-20:ℝ)+((-5:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_11_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 1 := by
  rw [quad_identity10,b100_11_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M em (A (A (C (-95)) (M (C (-95)) ep)) (M em (A (A (C 330) (M (C 210) ep)) (M em (A (A (C (-265)) (M (C (-55)) ep)) (M (C 48) em)))))))) (M en (A (A (A (C 12) (M em (A (A (C (-610)) (M em (A (A (C 1350) (M em (A (A (C (-830)) (M (C (-140)) ep)) (M (C 78) em)))) (M ep (A (C 1050) (M (C 90) ep)))))) (M ep (A (C (-790)) (M (C (-180)) ep)))))) (M en (A (A (A (C 132) (M em (A (A (C (-1110)) (M em (A (A (C 1740) (M em (A (A (C (-780)) (M (C (-60)) ep)) (M (C 18) em)))) (M ep (A (C 1350) (M (C 90) ep)))))) (M ep (A (C (-1560)) (M (C (-450)) ep)))))) (M en (A (A (A (C 240) (M em (A (A (C (-720)) (M em (A (A (C 750) (M (C (-270)) em)) (M (C 540) ep)))) (M ep (A (C (-990)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 720) (M (C 360) ep)))))) (M ep (A (C 480) (M ep (A (C 120) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C 130) (M ep (A (C (-35)) (M ep (A (C (-100)) (M (C (-25)) ep)))))))))) (M ep (A (C (-10)) (M ep (A (C (-25)) (M ep (A (C (-20)) (M (C (-5)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_12_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 1) ((m*n)) (m) 2=
      ((m*(1 + p))/180)*((((-18:ℝ)+(m*(((-55:ℝ)+((-55:ℝ)*p))+(m*((210+(150*p))+(m*(((-125:ℝ)+((-12:ℝ)*m))+(25*p))))))))+(n*(((12+(m*(((-350:ℝ)+(m*((840+(m*(((-460:ℝ)+((-42:ℝ)*m))+(20*p))))+(p*(750+(90*p))))))+(p*((-440:ℝ)+((-90:ℝ)*p))))))+(n*(((132+(m*(((-750:ℝ)+(m*((1110+(m*(((-510:ℝ)+((-60:ℝ)*p))+(18*m))))+(p*(990+(90*p))))))+(p*((-1110:ℝ)+((-360:ℝ)*p))))))+(n*(((240+(m*(((-540:ℝ)+(m*((570+((-270:ℝ)*m))+(540*p))))+(p*((-810:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(720+(360*p))))))+(p*(480+(p*(120+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*(110+(p*((-85:ℝ)+(p*((-140:ℝ)+((-35:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_12_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 2 := by
  rw [quad_identity10,b100_12_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-18)) (M em (A (A (C (-55)) (M (C (-55)) ep)) (M em (A (A (C 210) (M (C 150) ep)) (M em (A (A (C (-125)) (M (C (-12)) em)) (M (C 25) ep)))))))) (M en (A (A (A (C 12) (M em (A (A (C (-350)) (M em (A (A (C 840) (M em (A (A (C (-460)) (M (C (-42)) em)) (M (C 20) ep)))) (M ep (A (C 750) (M (C 90) ep)))))) (M ep (A (C (-440)) (M (C (-90)) ep)))))) (M en (A (A (A (C 132) (M em (A (A (C (-750)) (M em (A (A (C 1110) (M em (A (A (C (-510)) (M (C (-60)) ep)) (M (C 18) em)))) (M ep (A (C 990) (M (C 90) ep)))))) (M ep (A (C (-1110)) (M (C (-360)) ep)))))) (M en (A (A (A (C 240) (M em (A (A (C (-540)) (M em (A (A (C 570) (M (C (-270)) em)) (M (C 540) ep)))) (M ep (A (C (-810)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 720) (M (C 360) ep)))))) (M ep (A (C 480) (M ep (A (C 120) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C 110) (M ep (A (C (-85)) (M ep (A (C (-140)) (M (C (-35)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_13_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 1) ((m*n)) (m) 3=
      ((m*(1 + p))/60)*((((-6:ℝ)+(m*(((-5:ℝ)+((-5:ℝ)*p))+(m*((30+(m*(((-25:ℝ)+((-25:ℝ)*p))+(6*m))))+(p*(60+(30*p))))))))+(n*(((4+(m*(((-30:ℝ)+((-30:ℝ)*p))+(m*((110+(m*(((-120:ℝ)+((-120:ℝ)*p))+(36*m))))+(p*(240+(120*p))))))))+(n*(((44+(m*(((-130:ℝ)+(m*((160+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(270+(90*p))))))+(p*((-220:ℝ)+((-90:ℝ)*p))))))+(n*(((80+(m*(((-120:ℝ)+(m*((130+((-90:ℝ)*m))+(180*p))))+(p*((-210:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(240+(120*p))))))+(p*(160+(p*(40+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*(30+(p*((-45:ℝ)+(p*((-60:ℝ)+((-15:ℝ)*p))))))))))+(p*((-10:ℝ)+(p*((-25:ℝ)+(p*((-20:ℝ)+((-5:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_13_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(v+h+r+2))) ((v+1)) 3 := by
  rw [quad_identity10,b100_13_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-6)) (M em (A (A (C (-5)) (M (C (-5)) ep)) (M em (A (A (C 30) (M em (A (A (C (-25)) (M (C (-25)) ep)) (M (C 6) em)))) (M ep (A (C 60) (M (C 30) ep)))))))) (M en (A (A (A (C 4) (M em (A (A (C (-30)) (M (C (-30)) ep)) (M em (A (A (C 110) (M em (A (A (C (-120)) (M (C (-120)) ep)) (M (C 36) em)))) (M ep (A (C 240) (M (C 120) ep)))))))) (M en (A (A (A (C 44) (M em (A (A (C (-130)) (M em (A (A (C 160) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 270) (M (C 90) ep)))))) (M ep (A (C (-220)) (M (C (-90)) ep)))))) (M en (A (A (A (C 80) (M em (A (A (C (-120)) (M em (A (A (C 130) (M (C (-90)) em)) (M (C 180) ep)))) (M ep (A (C (-210)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 240) (M (C 120) ep)))))) (M ep (A (C 160) (M ep (A (C 40) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C 30) (M ep (A (C (-45)) (M ep (A (C (-60)) (M (C (-15)) ep)))))))))) (M ep (A (C (-10)) (M ep (A (C (-25)) (M ep (A (C (-20)) (M (C (-5)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_20_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 2) ((m*n)) (m) 0=
      ((m*(1 + p))/60)*(((24+(m*(((-180:ℝ)+(m*((300+(m*(((-180:ℝ)+((-90:ℝ)*p))+(36*m))))+(p*(300+(60*p))))))+(p*((-270:ℝ)+((-90:ℝ)*p))))))+(n*(((34+(m*(((-580:ℝ)+(m*((890+(m*(((-500:ℝ)+((-230:ℝ)*p))+(96*m))))+(p*(840+(150*p))))))+(p*((-850:ℝ)+((-270:ℝ)*p))))))+(n*(((164+(m*(((-670:ℝ)+(m*((850+(m*(((-410:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(660+(60*p))))))+(p*((-940:ℝ)+((-270:ℝ)*p))))))+(n*(((140+(m*(((-330:ℝ)+(m*((340+((-90:ℝ)*m))+(210*p))))+(p*((-420:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(360+(180*p))))))+(p*(400+(p*(160+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*(40+(p*((-125:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p))))))))))+(p*(60+(30*p)))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_20_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 0 := by
  rw [quad_identity10,b100_20_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C 24) (M em (A (A (C (-180)) (M em (A (A (C 300) (M em (A (A (C (-180)) (M (C (-90)) ep)) (M (C 36) em)))) (M ep (A (C 300) (M (C 60) ep)))))) (M ep (A (C (-270)) (M (C (-90)) ep)))))) (M en (A (A (A (C 34) (M em (A (A (C (-580)) (M em (A (A (C 890) (M em (A (A (C (-500)) (M (C (-230)) ep)) (M (C 96) em)))) (M ep (A (C 840) (M (C 150) ep)))))) (M ep (A (C (-850)) (M (C (-270)) ep)))))) (M en (A (A (A (C 164) (M em (A (A (C (-670)) (M em (A (A (C 850) (M em (A (A (C (-410)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 660) (M (C 60) ep)))))) (M ep (A (C (-940)) (M (C (-270)) ep)))))) (M en (A (A (A (C 140) (M em (A (A (C (-330)) (M em (A (A (C 340) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-420)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 400) (M ep (A (C 160) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C 40) (M ep (A (C (-125)) (M ep (A (C (-130)) (M (C (-25)) ep)))))))))) (M ep (A (C 60) (M (C 30) ep))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_21_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 2) ((m*n)) (m) 1=
      ((m*(1 + p))/180)*(((12+(m*(((-370:ℝ)+(m*((630+(m*(((-320:ℝ)+((-110:ℝ)*p))+(48*m))))+(p*(600+(90*p))))))+(p*((-550:ℝ)+((-180:ℝ)*p))))))+(n*(((102+(m*(((-1300:ℝ)+(m*((1800+(m*(((-860:ℝ)+((-170:ℝ)*p))+(78*m))))+(p*(1500+(90*p))))))+(p*((-1930:ℝ)+((-630:ℝ)*p))))))+(n*(((492+(m*(((-1560:ℝ)+(m*((2010+(1530*p))+(m*(((-780:ℝ)+((-60:ℝ)*p))+(18*m))))))+(p*((-2280:ℝ)+((-720:ℝ)*p))))))+(n*(((420+(m*(((-810:ℝ)+(m*((840+((-270:ℝ)*m))+(630*p))))+(p*((-1080:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(1080+(540*p))))))+(p*(1200+(p*(480+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*(100+(p*((-425:ℝ)+(p*((-430:ℝ)+((-85:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-155:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_21_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 1 := by
  rw [quad_identity10,b100_21_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C 12) (M em (A (A (C (-370)) (M em (A (A (C 630) (M em (A (A (C (-320)) (M (C (-110)) ep)) (M (C 48) em)))) (M ep (A (C 600) (M (C 90) ep)))))) (M ep (A (C (-550)) (M (C (-180)) ep)))))) (M en (A (A (A (C 102) (M em (A (A (C (-1300)) (M em (A (A (C 1800) (M em (A (A (C (-860)) (M (C (-170)) ep)) (M (C 78) em)))) (M ep (A (C 1500) (M (C 90) ep)))))) (M ep (A (C (-1930)) (M (C (-630)) ep)))))) (M en (A (A (A (C 492) (M em (A (A (C (-1560)) (M em (A (A (C 2010) (M (C 1530) ep)) (M em (A (A (C (-780)) (M (C (-60)) ep)) (M (C 18) em)))))) (M ep (A (C (-2280)) (M (C (-720)) ep)))))) (M en (A (A (A (C 420) (M em (A (A (C (-810)) (M em (A (A (C 840) (M (C (-270)) em)) (M (C 630) ep)))) (M ep (A (C (-1080)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 1080) (M (C 540) ep)))))) (M ep (A (C 1200) (M ep (A (C 480) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C 100) (M ep (A (C (-425)) (M ep (A (C (-430)) (M (C (-85)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-155)) (M ep (A (C (-130)) (M (C (-25)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_22_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 2) ((m*n)) (m) 2=
      ((m*(1 + p))/180)*((((-48:ℝ)+(m*(((-200:ℝ)+(m*((360+(300*p))+(m*(((-100:ℝ)+((-12:ℝ)*m))+(50*p))))))+(p*((-290:ℝ)+((-90:ℝ)*p))))))+(n*(((102+(m*(((-860:ℝ)+(m*((1110+(930*p))+(m*(((-490:ℝ)+((-42:ℝ)*m))+((-10:ℝ)*p))))))+(p*((-1310:ℝ)+((-450:ℝ)*p))))))+(n*(((492+(m*(((-1110:ℝ)+(m*((1470+(1260*p))+(m*(((-510:ℝ)+((-60:ℝ)*p))+(18*m))))))+(p*((-1740:ℝ)+((-630:ℝ)*p))))))+(n*(((420+(m*(((-630:ℝ)+(m*((660+((-270:ℝ)*m))+(630*p))))+(p*((-900:ℝ)+((-270:ℝ)*p))))))+(n*((120+(m*(((-180:ℝ)+((-180:ℝ)*p))+(60*m))))+(p*(360+(180*p))))))+(p*(1080+(540*p))))))+(p*(1200+(p*(480+(p*((-120:ℝ)+((-30:ℝ)*p))))))))))+(p*(80+(p*((-475:ℝ)+(p*((-470:ℝ)+((-95:ℝ)*p))))))))))+(p*((-220:ℝ)+(p*((-400:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_22_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 2 := by
  rw [quad_identity10,b100_22_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-48)) (M em (A (A (C (-200)) (M em (A (A (C 360) (M (C 300) ep)) (M em (A (A (C (-100)) (M (C (-12)) em)) (M (C 50) ep)))))) (M ep (A (C (-290)) (M (C (-90)) ep)))))) (M en (A (A (A (C 102) (M em (A (A (C (-860)) (M em (A (A (C 1110) (M (C 930) ep)) (M em (A (A (C (-490)) (M (C (-42)) em)) (M (C (-10)) ep)))))) (M ep (A (C (-1310)) (M (C (-450)) ep)))))) (M en (A (A (A (C 492) (M em (A (A (C (-1110)) (M em (A (A (C 1470) (M (C 1260) ep)) (M em (A (A (C (-510)) (M (C (-60)) ep)) (M (C 18) em)))))) (M ep (A (C (-1740)) (M (C (-630)) ep)))))) (M en (A (A (A (C 420) (M em (A (A (C (-630)) (M em (A (A (C 660) (M (C (-270)) em)) (M (C 630) ep)))) (M ep (A (C (-900)) (M (C (-270)) ep)))))) (M en (A (A (C 120) (M em (A (A (C (-180)) (M (C (-180)) ep)) (M (C 60) em)))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 1080) (M (C 540) ep)))))) (M ep (A (C 1200) (M ep (A (C 480) (M ep (A (C (-120)) (M (C (-30)) ep)))))))))) (M ep (A (C 80) (M ep (A (C (-475)) (M ep (A (C (-470)) (M (C (-95)) ep)))))))))) (M ep (A (C (-220)) (M ep (A (C (-400)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_23_identity (n m p : ℝ) :
    cubicCoeffs (quad10 n m p 2) ((m*n)) (m) 3=
      ((m*(1 + p))/60)*((((-36:ℝ)+(m*(((-10:ℝ)+((-10:ℝ)*p))+(m*((90+(m*(((-50:ℝ)+((-50:ℝ)*p))+(6*m))))+(p*(150+(60*p))))))))+(n*(((34+(m*(((-140:ℝ)+(m*((200+(m*(((-190:ℝ)+((-190:ℝ)*p))+(36*m))))+(p*(330+(120*p))))))+(p*((-230:ℝ)+((-90:ℝ)*p))))))+(n*(((164+(m*(((-220:ℝ)+(m*((310+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(390+(60*p))))))+(p*((-400:ℝ)+((-180:ℝ)*p))))))+(n*(((140+(m*(((-150:ℝ)+(m*((160+((-90:ℝ)*m))+(210*p))))+(p*((-240:ℝ)+((-90:ℝ)*p))))))+(n*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p))))))+(p*(360+(180*p))))))+(p*(400+(p*(160+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*(20+(p*((-175:ℝ)+(p*((-170:ℝ)+((-35:ℝ)*p))))))))))+(p*((-140:ℝ)+(p*((-215:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad10,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b100_23_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled10 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(v+h+r+2))) ((v+1)) 3 := by
  rw [quad_identity10,b100_23_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (A (A (C (-36)) (M em (A (A (C (-10)) (M (C (-10)) ep)) (M em (A (A (C 90) (M em (A (A (C (-50)) (M (C (-50)) ep)) (M (C 6) em)))) (M ep (A (C 150) (M (C 60) ep)))))))) (M en (A (A (A (C 34) (M em (A (A (C (-140)) (M em (A (A (C 200) (M em (A (A (C (-190)) (M (C (-190)) ep)) (M (C 36) em)))) (M ep (A (C 330) (M (C 120) ep)))))) (M ep (A (C (-230)) (M (C (-90)) ep)))))) (M en (A (A (A (C 164) (M em (A (A (C (-220)) (M em (A (A (C 310) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 390) (M (C 60) ep)))))) (M ep (A (C (-400)) (M (C (-180)) ep)))))) (M en (A (A (A (C 140) (M em (A (A (C (-150)) (M em (A (A (C 160) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-240)) (M (C (-90)) ep)))))) (M en (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep)))))) (M ep (A (C 360) (M (C 180) ep)))))) (M ep (A (C 400) (M ep (A (C 160) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C 20) (M ep (A (C (-175)) (M ep (A (C (-170)) (M (C (-35)) ep)))))))))) (M ep (A (C (-140)) (M ep (A (C (-215)) (M ep (A (C (-130)) (M (C (-25)) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_scaled_100_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (scaled10 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+r+2)*(1 + (v+h+1)))+(1 + (v+h+1))*u) (((v+1)*(v+h+r+2))+(v+1)*w) := by
  apply eval_nonneg _ _ _ _ _ _ _ hu hU hw hW
  intro i j
  fin_cases i <;> fin_cases j
  · exact b100_00_nonneg v h r hv hh hr
  · exact b100_01_nonneg v h r hv hh hr
  · exact b100_02_nonneg v h r hv hh hr
  · exact b100_03_nonneg v h r hv hh hr
  · exact b100_10_nonneg v h r hv hh hr
  · exact b100_11_nonneg v h r hv hh hr
  · exact b100_12_nonneg v h r hv hh hr
  · exact b100_13_nonneg v h r hv hh hr
  · exact b100_20_nonneg v h r hv hh hr
  · exact b100_21_nonneg v h r hv hh hr
  · exact b100_22_nonneg v h r hv hh hr
  · exact b100_23_nonneg v h r hv hh hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_100_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (coeff10 (v+h+r+2) (v+1) (v+h+1))
      (((1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))*u) (((v+1)*(v+h+r+2))+(v+1)*w) := by
  have hn : v+h+r+2≠0 := by positivity
  have hM : 1+(v+h+r+2)≠0 := by positivity
  rw [eval_scale _ _ _ (coeff_scale10 _ _ _)]
  have he : ((v+h+r+2)*((v+h+r+2)+1))*(((1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))*u)=((v+h+r+2)*(1 + (v+h+1)))+(1 + (v+h+1))*u := by
    field_simp [hn,hM]
    <;> ring
  rw [he]
  exact eval_scaled_100_nonneg v h r u w hv hh hr hu hU hw hW

end PutBernstein

namespace PutBernstein
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def scaled11 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + m)*(1 + p)*(1 + (2*m))*(1 + (n + (n)^(2:ℕ)))*((-1:ℝ) + ((3*m) + (3*(m)^(2:ℕ))))*(3 + ((10*n) + (10*(n)^(2:ℕ))))), ((1:ℝ)/4*(1 + p)*(((((p)^(2:ℕ) + (p)^(4:ℕ)) + (((-8:ℝ)*(m)^(3:ℕ)) + (((-4:ℝ)*(m)^(2:ℕ)) + ((-4:ℝ)*(m)^(4:ℕ))))) + ((((-4:ℝ)*(n)^(2:ℕ)) + ((2*(p)^(3:ℕ)) + ((-36:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)))) + (((-28:ℝ)*n*(m)^(3:ℕ)) + (((-24:ℝ)*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-18:ℝ)*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((-14:ℝ)*n*(m)^(2:ℕ))) + (((-14:ℝ)*n*(m)^(4:ℕ)) + (((-12:ℝ)*p*(n)^(2:ℕ)) + ((-12:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ))))) + ((((-12:ℝ)*(m)^(4:ℕ)*(n)^(3:ℕ)) + (((-12:ℝ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((-4:ℝ)*(n)^(2:ℕ)*(p)^(3:ℕ)))) + ((2*n*(p)^(2:ℕ)) + ((2*n*(p)^(4:ℕ)) + (4*n*(p)^(3:ℕ)))))))), 0, ((-1:ℝ)/2*(1 + p)*(((p + (p)^(2:ℕ)) + (((-1:ℝ)*m) + (((-1:ℝ)*(m)^(2:ℕ)) + ((-2:ℝ)*(n)^(2:ℕ))))) + ((((-2:ℝ)*m*n) + ((-2:ℝ)*n*(m)^(2:ℕ))) + (((-2:ℝ)*p*(n)^(2:ℕ)) + ((2*n*p) + (2*n*(p)^(2:ℕ)))))))],
    ![((-1:ℝ)/2*(m)^(2:ℕ)*((1 + m))^(2:ℕ)*(1 + p)*(1 + (2*n))*(3 + ((4*n) + (4*(n)^(2:ℕ))))), ((-1:ℝ)/3*(1 + p)*(((p + (((-12:ℝ)*(m)^(2:ℕ)) + ((-8:ℝ)*(m)^(3:ℕ)))) + ((((-6:ℝ)*n) + ((-4:ℝ)*m)) + ((2*(p)^(3:ℕ)) + (3*(p)^(2:ℕ))))) + (((((-27:ℝ)*n*(m)^(2:ℕ)) + ((-27:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ))) + (((-18:ℝ)*n*(m)^(3:ℕ)) + ((-18:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)))) + ((((-12:ℝ)*n*p) + ((-9:ℝ)*m*n)) + (((-9:ℝ)*m*(n)^(2:ℕ)) + ((-6:ℝ)*n*(p)^(2:ℕ))))))), 0, (2*(1 + p)*(p + (((-1:ℝ)*m) + ((-1:ℝ)*n))))],
    ![((1:ℝ)/2*m*(1 + m)*(1 + p)*(1 + (2*m))*(1 + ((2*n) + (2*(n)^(2:ℕ))))), ((-1:ℝ)/2*(1 + p)*((2 + ((2*p) + (3*m))) + ((3*(m)^(2:ℕ)) + ((6*m*n) + (6*n*(m)^(2:ℕ)))))), 0, 1]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def coeff_scale11 (n m p : ℝ) (i : Fin 3) (j : Fin 4) :
    coeff11 n m p i j=(n*(n+1))^i.val*scaled11 n m p i j := by
  fin_cases i <;> fin_cases j
  all_goals simp only [coeff11,scaled11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad11 (n m p : ℝ) : Fin 3 → Fin 4 → ℝ :=
    ![![((1:ℝ)/30*m*(1 + m)*(1 + p)*((((((-3:ℝ) + ((-13:ℝ)*n)) + (((-8:ℝ)*(n)^(2:ℕ)) + (3*m))) + (((10*(n)^(3:ℕ)) + (18*(m)^(3:ℕ))) + ((20*(n)^(4:ℕ)) + (27*(m)^(2:ℕ))))) + (((((-100:ℝ)*m*(n)^(3:ℕ)) + ((-97:ℝ)*m*(n)^(2:ℕ))) + (((-50:ℝ)*m*(n)^(4:ℕ)) + ((-32:ℝ)*m*n))) + ((((-30:ℝ)*(m)^(2:ℕ)*(n)^(4:ℕ)) + (15*(n)^(2:ℕ)*(p)^(2:ℕ))) + ((30*p*(n)^(2:ℕ)) + ((30*(n)^(3:ℕ)*(p)^(2:ℕ)) + (30*(n)^(4:ℕ)*(p)^(2:ℕ))))))) + (((((57*(m)^(2:ℕ)*(n)^(2:ℕ)) + (60*p*(n)^(3:ℕ))) + ((60*p*(n)^(4:ℕ)) + (60*(m)^(3:ℕ)*(n)^(4:ℕ)))) + (((72*n*(m)^(2:ℕ)) + (78*n*(m)^(3:ℕ))) + ((120*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((138*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-180:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)))))) + (((((-150:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-120:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ))) + (((-90:ℝ)*m*p*(n)^(2:ℕ)) + ((-60:ℝ)*m*p*(n)^(3:ℕ)))) + ((((-45:ℝ)*m*n*p) + ((-45:ℝ)*n*p*(m)^(2:ℕ))) + ((30*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((60*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (60*m*(n)^(4:ℕ)*(p)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(((((((-6:ℝ)*(p)^(3:ℕ)) + ((-3:ℝ)*(p)^(2:ℕ))) + (((-3:ℝ)*(p)^(4:ℕ)) + (12*(m)^(2:ℕ)))) + (((12*(m)^(4:ℕ)) + (24*(m)^(3:ℕ))) + (((-36:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-36:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ))))) + (((((-18:ℝ)*m*(n)^(2:ℕ)) + ((-16:ℝ)*m*n)) + (((-6:ℝ)*n*(m)^(2:ℕ)) + (2*n*(p)^(4:ℕ)))) + (((4*n*p) + (8*n*(p)^(3:ℕ))) + ((10*n*(p)^(2:ℕ)) + (36*(m)^(3:ℕ)*(n)^(2:ℕ)))))) + (((((36*(m)^(4:ℕ)*(n)^(3:ℕ)) + (42*n*(m)^(4:ℕ))) + ((52*n*(m)^(3:ℕ)) + (54*(m)^(4:ℕ)*(n)^(2:ℕ)))) + ((((-72:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ))) + (((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-48:ℝ)*n*p*(m)^(2:ℕ))))) + (((((-36:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-32:ℝ)*n*p*(m)^(3:ℕ))) + (((-16:ℝ)*m*n*p) + (18*m*(n)^(2:ℕ)*(p)^(2:ℕ)))) + (((18*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + (36*m*p*(n)^(3:ℕ))) + ((36*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ)))))))), 0, ((1:ℝ)/2*(1 + p)*(p + ((-1:ℝ)*m))*(((-1:ℝ) + (((-1:ℝ)*m) + ((-1:ℝ)*p))) + ((2*n) + (((-2:ℝ)*m*n) + (2*n*p)))))],
    ![((1:ℝ)/60*m*(1 + m)*(1 + p)*((((((-6:ℝ) + ((-39:ℝ)*m)) + ((4*n) + ((9*(m)^(2:ℕ)) + (36*(m)^(3:ℕ))))) + (((40*(n)^(4:ℕ)) + (44*(n)^(2:ℕ))) + ((80*(n)^(3:ℕ)) + (((-254:ℝ)*m*(n)^(2:ℕ)) + ((-200:ℝ)*m*(n)^(3:ℕ)))))) + (((((-154:ℝ)*m*n) + ((-120:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ))) + (((-100:ℝ)*m*(n)^(4:ℕ)) + (((-66:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-60:ℝ)*(m)^(2:ℕ)*(n)^(4:ℕ))))) + ((((-45:ℝ)*m*p) + ((-45:ℝ)*p*(m)^(2:ℕ))) + (((-6:ℝ)*n*(m)^(2:ℕ)) + ((30*n*(p)^(2:ℕ)) + (60*n*p)))))) + (((((60*(n)^(4:ℕ)*(p)^(2:ℕ)) + (90*(n)^(2:ℕ)*(p)^(2:ℕ))) + ((120*p*(n)^(4:ℕ)) + ((120*(m)^(3:ℕ)*(n)^(4:ℕ)) + (120*(n)^(3:ℕ)*(p)^(2:ℕ))))) + (((156*n*(m)^(3:ℕ)) + (180*p*(n)^(2:ℕ))) + ((240*p*(n)^(3:ℕ)) + ((240*(m)^(3:ℕ)*(n)^(3:ℕ)) + (276*(m)^(3:ℕ)*(n)^(2:ℕ)))))) + (((((-480:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-480:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ))) + (((-240:ℝ)*n*p*(m)^(2:ℕ)) + (((-240:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + ((-120:ℝ)*m*n*p)))) + ((((-120:ℝ)*m*p*(n)^(2:ℕ)) + (60*m*n*(p)^(2:ℕ))) + ((120*m*(n)^(4:ℕ)*(p)^(2:ℕ)) + ((180*m*(n)^(2:ℕ)*(p)^(2:ℕ)) + (240*m*(n)^(3:ℕ)*(p)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(1 + (2*n))*(((((p)^(4:ℕ) + (((-12:ℝ)*(m)^(2:ℕ)) + ((-8:ℝ)*m))) + ((2*p) + ((4*(p)^(3:ℕ)) + (5*(p)^(2:ℕ))))) + (((8*(m)^(3:ℕ)) + ((12*(m)^(4:ℕ)) + ((-24:ℝ)*p*(m)^(2:ℕ)))) + (((-18:ℝ)*n*(m)^(2:ℕ)) + (((-18:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-16:ℝ)*p*(m)^(3:ℕ)))))) + (((((-8:ℝ)*m*p) + ((18*n*(m)^(4:ℕ)) + (18*(m)^(4:ℕ)*(n)^(2:ℕ)))) + (((-36:ℝ)*n*p*(m)^(3:ℕ)) + (((-36:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((-18:ℝ)*n*p*(m)^(2:ℕ))))) + ((((-18:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((18*m*n*p) + (18*m*n*(p)^(2:ℕ)))) + (((18*m*p*(n)^(2:ℕ)) + (18*m*(n)^(2:ℕ)*(p)^(2:ℕ))) + ((18*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (18*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)))))))), 0, ((1:ℝ)/2*(1 + p)*(1 + (2*n))*(p + ((-1:ℝ)*m))*(1 + (p + ((-1:ℝ)*m))))],
    ![((1:ℝ)/30*m*(1 + m)*(1 + p)*(((((12 + ((-18:ℝ)*(m)^(2:ℕ))) + (((-12:ℝ)*m) + ((15*(p)^(2:ℕ)) + (18*(m)^(3:ℕ))))) + (((20*(n)^(4:ℕ)) + ((30*p) + (47*n))) + ((70*(n)^(3:ℕ)) + ((82*(n)^(2:ℕ)) + ((-123:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-120:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-100:ℝ)*m*(n)^(3:ℕ))) + (((-97:ℝ)*m*(n)^(2:ℕ)) + (((-78:ℝ)*n*(m)^(2:ℕ)) + ((-62:ℝ)*m*n)))) + ((((-50:ℝ)*m*(n)^(4:ℕ)) + (((-45:ℝ)*p*(m)^(2:ℕ)) + ((-30:ℝ)*(m)^(2:ℕ)*(n)^(4:ℕ)))) + ((15*m*p) + ((30*m*(p)^(2:ℕ)) + (30*(n)^(4:ℕ)*(p)^(2:ℕ))))))) + (((((60*n*(p)^(2:ℕ)) + (60*p*(n)^(4:ℕ))) + ((60*(m)^(3:ℕ)*(n)^(4:ℕ)) + ((78*n*(m)^(3:ℕ)) + (90*(n)^(3:ℕ)*(p)^(2:ℕ))))) + (((105*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((120*n*p) + (120*(m)^(3:ℕ)*(n)^(3:ℕ)))) + ((138*(m)^(3:ℕ)*(n)^(2:ℕ)) + ((180*p*(n)^(3:ℕ)) + (210*p*(n)^(2:ℕ)))))) + (((((-330:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)) + ((-300:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ))) + (((-195:ℝ)*n*p*(m)^(2:ℕ)) + (((-120:ℝ)*p*(m)^(2:ℕ)*(n)^(4:ℕ)) + (45*m*n*p)))) + (((60*m*p*(n)^(3:ℕ)) + ((60*m*(n)^(4:ℕ)*(p)^(2:ℕ)) + (90*m*p*(n)^(2:ℕ)))) + ((120*m*n*(p)^(2:ℕ)) + ((180*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (210*m*(n)^(2:ℕ)*(p)^(2:ℕ))))))))), ((-1:ℝ)/12*(1 + p)*(((((12 + ((-18:ℝ)*(m)^(2:ℕ))) + (((-8:ℝ)*(m)^(3:ℕ)) + ((2*m) + (5*(p)^(4:ℕ))))) + (((12*(m)^(4:ℕ)) + (26*(p)^(3:ℕ))) + ((40*p) + ((49*(p)^(2:ℕ)) + ((-72:ℝ)*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-42:ℝ)*n*(m)^(2:ℕ)) + ((-36:ℝ)*(m)^(2:ℕ)*(n)^(3:ℕ))) + (((-36:ℝ)*(m)^(3:ℕ)*(n)^(2:ℕ)) + (((-32:ℝ)*p*(m)^(3:ℕ)) + ((-20:ℝ)*n*(m)^(3:ℕ))))) + ((((-12:ℝ)*p*(m)^(2:ℕ)) + ((2*n*(p)^(4:ℕ)) + (4*n*p))) + ((8*n*(p)^(3:ℕ)) + ((10*n*(p)^(2:ℕ)) + (18*m*(n)^(2:ℕ))))))) + (((((18*m*(p)^(2:ℕ)) + (18*(m)^(2:ℕ)*(p)^(2:ℕ))) + ((20*m*n) + ((20*m*p) + (36*(m)^(4:ℕ)*(n)^(3:ℕ))))) + (((42*n*(m)^(4:ℕ)) + ((54*(m)^(4:ℕ)*(n)^(2:ℕ)) + ((-144:ℝ)*p*(m)^(3:ℕ)*(n)^(2:ℕ)))) + (((-104:ℝ)*n*p*(m)^(3:ℕ)) + (((-72:ℝ)*p*(m)^(3:ℕ)*(n)^(3:ℕ)) + ((-36:ℝ)*p*(m)^(2:ℕ)*(n)^(2:ℕ)))))) + (((((-36:ℝ)*p*(m)^(2:ℕ)*(n)^(3:ℕ)) + ((-12:ℝ)*n*p*(m)^(2:ℕ))) + ((36*m*p*(n)^(3:ℕ)) + ((36*m*(n)^(3:ℕ)*(p)^(2:ℕ)) + (36*(m)^(2:ℕ)*(n)^(3:ℕ)*(p)^(2:ℕ))))) + (((72*m*n*(p)^(2:ℕ)) + ((72*n*(m)^(2:ℕ)*(p)^(2:ℕ)) + (90*m*(n)^(2:ℕ)*(p)^(2:ℕ)))) + ((90*(m)^(2:ℕ)*(n)^(2:ℕ)*(p)^(2:ℕ)) + ((92*m*n*p) + (108*m*p*(n)^(2:ℕ))))))))), 0, ((1:ℝ)/2*(1 + p)*(1 + (p + ((-1:ℝ)*m)))*((2 + ((-1:ℝ)*m)) + ((3*p) + (((-2:ℝ)*m*n) + (2*n*p)))))]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def quad_identity11 (n m p : ℝ) :
    quadCoeffs (scaled11 n m p) ((n*(1 + p))) ((1 + p))=quad11 n m p := by
  funext i j
  fin_cases i <;> fin_cases j
  all_goals simp only [quadCoeffs,scaled11,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  all_goals field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_00_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/60)*((m*(((-6:ℝ)+((m^(2:ℕ))*((6*(m^(2:ℕ)))+(p*((-30:ℝ)+((-30:ℝ)*p))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))+(n*((m*(((-26:ℝ)+(m*(((-10:ℝ)+((-10:ℝ)*p))+(m*((50+(m*(((-50:ℝ)+((-50:ℝ)*p))+(36*m))))+(p*(30+((-30:ℝ)*p))))))))+(p*((-20:ℝ)+(p*((-35:ℝ)+(p*((-10:ℝ)+(5*p)))))))))+(n*((m*(((-16:ℝ)+(m*(((-40:ℝ)+((-40:ℝ)*p))+(m*((130+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(210+(60*p))))))))+(p*(40+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*((m*((20+(m*(((-90:ℝ)+(m*((160+((-90:ℝ)*m))+(210*p))))+(p*((-180:ℝ)+((-90:ℝ)*p))))))+(p*(120+(60*p)))))+((m*n)*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p)))))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_00_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity11,b110_00_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-6)) (M (P em 2) (A (M (C 6) (P em 2)) (M ep (A (C (-30)) (M (C (-30)) ep)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))) (M en (A (M em (A (A (C (-26)) (M em (A (A (C (-10)) (M (C (-10)) ep)) (M em (A (A (C 50) (M em (A (A (C (-50)) (M (C (-50)) ep)) (M (C 36) em)))) (M ep (A (C 30) (M (C (-30)) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-35)) (M ep (A (C (-10)) (M (C 5) ep))))))))) (M en (A (M em (A (A (C (-16)) (M em (A (A (C (-40)) (M (C (-40)) ep)) (M em (A (A (C 130) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 210) (M (C 60) ep)))))))) (M ep (A (C 40) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (M em (A (A (C 20) (M em (A (A (C (-90)) (M em (A (A (C 160) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-180)) (M (C (-90)) ep)))))) (M ep (A (C 120) (M (C 60) ep))))) (M (M em en) (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep))))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_01_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*((60+(m*(30+(6*m))))+(p*((-90:ℝ)+((-90:ℝ)*p))))))+((p^(2:ℕ))*(75+(p*(150+(75*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-200:ℝ)+(m*((240+(m*(((-10:ℝ)+((-100:ℝ)*p))+(66*m))))+(p*((-60:ℝ)+((-180:ℝ)*p))))))+(p*((-230:ℝ)+((-90:ℝ)*p))))))+(p*((-100:ℝ)+(p*((-160:ℝ)+(p*((-20:ℝ)+(40*p)))))))))+(n*(((m*(((-16:ℝ)+(m*(((-300:ℝ)+(90*(p^(2:ℕ))))+(m*((340+(m*(((-240:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*(430+(180*p))))))))+(p*(320+(p*((-120:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((210+(m*(((-360:ℝ)+(m*((330+((-180:ℝ)*m))+(540*p))))+(p*((-270:ℝ)+((-180:ℝ)*p))))))+(p*(720+(270*p)))))+((m*n)*((240+(m*((-180:ℝ)+((-60:ℝ)*m))))+(p*(540+(180*p))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_01_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity11,b110_01_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (A (C 60) (M em (A (C 30) (M (C 6) em)))) (M ep (A (C (-90)) (M (C (-90)) ep)))))) (M (P ep 2) (A (C 75) (M ep (A (C 150) (M (C 75) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-200)) (M em (A (A (C 240) (M em (A (A (C (-10)) (M (C (-100)) ep)) (M (C 66) em)))) (M ep (A (C (-60)) (M (C (-180)) ep)))))) (M ep (A (C (-230)) (M (C (-90)) ep)))))) (M ep (A (C (-100)) (M ep (A (C (-160)) (M ep (A (C (-20)) (M (C 40) ep))))))))) (M en (A (A (M em (A (A (C (-16)) (M em (A (A (C (-300)) (M (C 90) (P ep 2))) (M em (A (A (C 340) (M em (A (A (C (-240)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C 430) (M (C 180) ep)))))))) (M ep (A (C 320) (M ep (A (C (-120)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 210) (M em (A (A (C (-360)) (M em (A (A (C 330) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C (-270)) (M (C (-180)) ep)))))) (M ep (A (C 720) (M (C 270) ep))))) (M (M em en) (A (A (C 240) (M em (A (C (-180)) (M (C (-60)) em)))) (M ep (A (C 540) (M (C 180) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_02_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*((120+(m*(105+(21*m))))+(p*((-45:ℝ)+((-45:ℝ)*p))))))+((p^(2:ℕ))*(60+(p*(120+(60*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-340:ℝ)+(m*((90+(m*((145+((-80:ℝ)*p))+(51*m))))+(p*((-255:ℝ)+((-135:ℝ)*p))))))+(p*((-310:ℝ)+((-90:ℝ)*p))))))+(p*((-80:ℝ)+(p*((-110:ℝ)+(p*(20+(50*p)))))))))+(n*(((m*((64+(m*(((-315:ℝ)+(m*((35+(m*(((-300:ℝ)*p)+(126*m))))+(p*(50+(90*p))))))+(p*(150+(90*p))))))+(p*(355+(p*((-165:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((300+(m*(((-225:ℝ)+(180*p))+(m*(15+(180*p))))))+(p*(765+(225*p)))))+((m*n)*((240+(m*(((-90:ℝ)+((-150:ℝ)*m))+(180*p))))+(p*(450+(90*p))))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_02_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity11,b110_02_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (A (C 120) (M em (A (C 105) (M (C 21) em)))) (M ep (A (C (-45)) (M (C (-45)) ep)))))) (M (P ep 2) (A (C 60) (M ep (A (C 120) (M (C 60) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-340)) (M em (A (A (C 90) (M em (A (A (C 145) (M (C (-80)) ep)) (M (C 51) em)))) (M ep (A (C (-255)) (M (C (-135)) ep)))))) (M ep (A (C (-310)) (M (C (-90)) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-110)) (M ep (A (C 20) (M (C 50) ep))))))))) (M en (A (A (M em (A (A (C 64) (M em (A (A (C (-315)) (M em (A (A (C 35) (M em (A (M (C (-300)) ep) (M (C 126) em)))) (M ep (A (C 50) (M (C 90) ep)))))) (M ep (A (C 150) (M (C 90) ep)))))) (M ep (A (C 355) (M ep (A (C (-165)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 300) (M em (A (A (C (-225)) (M (C 180) ep)) (M em (A (C 15) (M (C 180) ep)))))) (M ep (A (C 765) (M (C 225) ep))))) (M (M em en) (A (A (C 240) (M em (A (A (C (-90)) (M (C (-150)) em)) (M (C 180) ep)))) (M ep (A (C 450) (M (C 90) ep)))))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_03_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/240)*((m*(((-24:ℝ)+((m^(2:ℕ))*((120+(m*(135+(39*m))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))+(n*(((m*(((-104:ℝ)+(m*(((-320:ℝ)+(m*(((-55:ℝ)+(m*((185+((-100:ℝ)*p))+(84*m))))+(p*((-300:ℝ)+((-60:ℝ)*p))))))+(p*((-245:ℝ)+((-45:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-40:ℝ)+(p*(40+(40*p)))))))))+(n*(((m*((96+(m*(((-235:ℝ)+(m*(((-225:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-100:ℝ)+(60*p))))))+(p*(230+(90*p))))))+(p*(275+(p*((-125:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((275+(m*((15+(360*p))+(m*((-80:ℝ)+(120*p))))))+(p*(480+(60*p)))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_03_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity11,b110_03_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M (P em 2) (A (A (C 120) (M em (A (C 135) (M (C 39) em)))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-320)) (M em (A (A (C (-55)) (M em (A (A (C 185) (M (C (-100)) ep)) (M (C 84) em)))) (M ep (A (C (-300)) (M (C (-60)) ep)))))) (M ep (A (C (-245)) (M (C (-45)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-40)) (M ep (A (C 40) (M (C 40) ep))))))))) (M en (A (A (M em (A (A (C 96) (M em (A (A (C (-235)) (M em (A (A (C (-225)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-100)) (M (C 60) ep)))))) (M ep (A (C 230) (M (C 90) ep)))))) (M ep (A (C 275) (M ep (A (C (-125)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 275) (M em (A (A (C 15) (M (C 360) ep)) (M em (A (C (-80)) (M (C 120) ep)))))) (M ep (A (C 480) (M (C 60) ep))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_10_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/60)*((m*(((-6:ℝ)+(m*(((-5:ℝ)+((-5:ℝ)*p))+(m*((30+(m*(((-25:ℝ)+((-25:ℝ)*p))+(6*m))))+(p*(60+(30*p))))))))+(p*((-10:ℝ)+(p*((-25:ℝ)+(p*((-20:ℝ)+((-5:ℝ)*p)))))))))+(n*((m*((4+(m*(((-30:ℝ)+((-30:ℝ)*p))+(m*((110+(m*(((-120:ℝ)+((-120:ℝ)*p))+(36*m))))+(p*(240+(120*p))))))))+(p*(30+(p*((-45:ℝ)+(p*((-60:ℝ)+((-15:ℝ)*p)))))))))+(n*((m*((44+(m*(((-130:ℝ)+(m*((160+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(270+(90*p))))))+(p*((-220:ℝ)+((-90:ℝ)*p))))))+(p*(160+(p*(40+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*((m*((80+(m*(((-120:ℝ)+(m*((130+((-90:ℝ)*m))+(180*p))))+(p*((-210:ℝ)+((-90:ℝ)*p))))))+(p*(240+(120*p)))))+((m*n)*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p)))))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_10_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity11,b110_10_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-6)) (M em (A (A (C (-5)) (M (C (-5)) ep)) (M em (A (A (C 30) (M em (A (A (C (-25)) (M (C (-25)) ep)) (M (C 6) em)))) (M ep (A (C 60) (M (C 30) ep)))))))) (M ep (A (C (-10)) (M ep (A (C (-25)) (M ep (A (C (-20)) (M (C (-5)) ep))))))))) (M en (A (M em (A (A (C 4) (M em (A (A (C (-30)) (M (C (-30)) ep)) (M em (A (A (C 110) (M em (A (A (C (-120)) (M (C (-120)) ep)) (M (C 36) em)))) (M ep (A (C 240) (M (C 120) ep)))))))) (M ep (A (C 30) (M ep (A (C (-45)) (M ep (A (C (-60)) (M (C (-15)) ep))))))))) (M en (A (M em (A (A (C 44) (M em (A (A (C (-130)) (M em (A (A (C 160) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 270) (M (C 90) ep)))))) (M ep (A (C (-220)) (M (C (-90)) ep)))))) (M ep (A (C 160) (M ep (A (C 40) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (M em (A (A (C 80) (M em (A (A (C (-120)) (M em (A (A (C 130) (M (C (-90)) em)) (M (C 180) ep)))) (M ep (A (C (-210)) (M (C (-90)) ep)))))) (M ep (A (C 240) (M (C 120) ep))))) (M (M em en) (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep))))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_11_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-70:ℝ)+((-70:ℝ)*p))+(m*((120+(m*(((-20:ℝ)+((-50:ℝ)*p))+(6*m))))+(p*(150+(90*p))))))))+(p*((-50:ℝ)+(p*((-125:ℝ)+(p*((-100:ℝ)+((-25:ℝ)*p)))))))))+(n*(((m*((64+(m*(((-200:ℝ)+(m*((320+(m*(((-250:ℝ)+((-340:ℝ)*p))+(66*m))))+(p*(650+(450*p))))))+(p*(40+(180*p))))))+(p*(240+(p*((-220:ℝ)+(p*((-320:ℝ)+((-80:ℝ)*p)))))))))+(n*(((m*((344+(m*(((-570:ℝ)+((-360:ℝ)*p))+(m*((250+(m*(((-240:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*(520+(360*p))))))))+(p*(950+(p*(150+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((480+(m*(((-450:ℝ)+(m*((150+((-180:ℝ)*m))+(360*p))))+(p*((-360:ℝ)+((-180:ℝ)*p))))))+(p*(1170+(450*p)))))+((m*n)*((240+(m*((-180:ℝ)+((-60:ℝ)*m))))+(p*(540+(180*p))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*((-10:ℝ)+(p*((-25:ℝ)+(p*((-20:ℝ)+((-5:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_11_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity11,b110_11_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (A (C (-70)) (M (C (-70)) ep)) (M em (A (A (C 120) (M em (A (A (C (-20)) (M (C (-50)) ep)) (M (C 6) em)))) (M ep (A (C 150) (M (C 90) ep)))))))) (M ep (A (C (-50)) (M ep (A (C (-125)) (M ep (A (C (-100)) (M (C (-25)) ep))))))))) (M en (A (A (M em (A (A (C 64) (M em (A (A (C (-200)) (M em (A (A (C 320) (M em (A (A (C (-250)) (M (C (-340)) ep)) (M (C 66) em)))) (M ep (A (C 650) (M (C 450) ep)))))) (M ep (A (C 40) (M (C 180) ep)))))) (M ep (A (C 240) (M ep (A (C (-220)) (M ep (A (C (-320)) (M (C (-80)) ep))))))))) (M en (A (A (M em (A (A (C 344) (M em (A (A (C (-570)) (M (C (-360)) ep)) (M em (A (A (C 250) (M em (A (A (C (-240)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C 520) (M (C 360) ep)))))))) (M ep (A (C 950) (M ep (A (C 150) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 480) (M em (A (A (C (-450)) (M em (A (A (C 150) (M (C (-180)) em)) (M (C 360) ep)))) (M ep (A (C (-360)) (M (C (-180)) ep)))))) (M ep (A (C 1170) (M (C 450) ep))))) (M (M em en) (A (A (C 240) (M em (A (C (-180)) (M (C (-60)) em)))) (M ep (A (C 540) (M (C 180) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C (-10)) (M ep (A (C (-25)) (M ep (A (C (-20)) (M (C (-5)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_12_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-110:ℝ)+((-110:ℝ)*p))+(m*((60+(m*((65+((-40:ℝ)*p))+(21*m))))+(p*((-15:ℝ)+(45*p))))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p)))))))))+(n*(((m*((104+(m*(((-220:ℝ)+(m*((70+(m*(((-5:ℝ)+((-230:ℝ)*p))+(51*m))))+(p*(175+(315*p))))))+(p*(170+(270*p))))))+(p*(300+(p*((-170:ℝ)+(p*((-280:ℝ)+((-70:ℝ)*p)))))))))+(n*(((m*((424+(m*(((-405:ℝ)+(m*(((-145:ℝ)+(m*(((-300:ℝ)*p)+(126*m))))+(p*(50+(270*p))))))+(p*(240+(270*p))))))+(p*(985+(p*(105+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((480+(m*(((-315:ℝ)+((-165:ℝ)*m))+(90*p))))+(p*(1035+(315*p)))))+((m*n)*((240+(m*(((-90:ℝ)+((-150:ℝ)*m))+(180*p))))+(p*(450+(90*p))))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_12_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity11,b110_12_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (A (C (-110)) (M (C (-110)) ep)) (M em (A (A (C 60) (M em (A (A (C 65) (M (C (-40)) ep)) (M (C 21) em)))) (M ep (A (C (-15)) (M (C 45) ep)))))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep))))))))) (M en (A (A (M em (A (A (C 104) (M em (A (A (C (-220)) (M em (A (A (C 70) (M em (A (A (C (-5)) (M (C (-230)) ep)) (M (C 51) em)))) (M ep (A (C 175) (M (C 315) ep)))))) (M ep (A (C 170) (M (C 270) ep)))))) (M ep (A (C 300) (M ep (A (C (-170)) (M ep (A (C (-280)) (M (C (-70)) ep))))))))) (M en (A (A (M em (A (A (C 424) (M em (A (A (C (-405)) (M em (A (A (C (-145)) (M em (A (M (C (-300)) ep) (M (C 126) em)))) (M ep (A (C 50) (M (C 270) ep)))))) (M ep (A (C 240) (M (C 270) ep)))))) (M ep (A (C 985) (M ep (A (C 105) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 480) (M em (A (A (C (-315)) (M (C (-165)) em)) (M (C 90) ep)))) (M ep (A (C 1035) (M (C 315) ep))))) (M (M em en) (A (A (C 240) (M em (A (A (C (-90)) (M (C (-150)) em)) (M (C 180) ep)))) (M ep (A (C 450) (M (C 90) ep)))))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_13_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*(((-100:ℝ)+((-100:ℝ)*p))+(m*((m*((85+((-50:ℝ)*p))+(39*m)))+(p*((-105:ℝ)+(15*p))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((96+(m*(((-160:ℝ)+(m*(((-105:ℝ)+(m*((85+((-200:ℝ)*p))+(84*m))))+(p*((-110:ℝ)+(180*p))))))+(p*(185+(225*p))))))+(p*(240+(p*((-80:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((336+(m*(((-145:ℝ)+(m*(((-285:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-40:ℝ)+(180*p))))))+(p*(500+(270*p))))))+(p*(665+(p*(25+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((305+(m*(((-105:ℝ)+((-200:ℝ)*m))+(240*p))))+(p*(570+(120*p)))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*(15+(15*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_13_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity11,b110_13_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (A (C (-100)) (M (C (-100)) ep)) (M em (A (M em (A (A (C 85) (M (C (-50)) ep)) (M (C 39) em))) (M ep (A (C (-105)) (M (C 15) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 96) (M em (A (A (C (-160)) (M em (A (A (C (-105)) (M em (A (A (C 85) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-110)) (M (C 180) ep)))))) (M ep (A (C 185) (M (C 225) ep)))))) (M ep (A (C 240) (M ep (A (C (-80)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 336) (M em (A (A (C (-145)) (M em (A (A (C (-285)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-40)) (M (C 180) ep)))))) (M ep (A (C 500) (M (C 270) ep)))))) (M ep (A (C 665) (M ep (A (C 25) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 305) (M em (A (A (C (-105)) (M (C (-200)) em)) (M (C 240) ep)))) (M ep (A (C 570) (M (C 120) ep))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C 15) (M (C 15) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_20_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/60)*((m*(((-36:ℝ)+(m*(((-10:ℝ)+((-10:ℝ)*p))+(m*((90+(m*(((-50:ℝ)+((-50:ℝ)*p))+(6*m))))+(p*(150+(60*p))))))))+(p*((-140:ℝ)+(p*((-215:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p)))))))))+(n*((m*((34+(m*(((-140:ℝ)+(m*((200+(m*(((-190:ℝ)+((-190:ℝ)*p))+(36*m))))+(p*(330+(120*p))))))+(p*((-230:ℝ)+((-90:ℝ)*p))))))+(p*(20+(p*((-175:ℝ)+(p*((-170:ℝ)+((-35:ℝ)*p)))))))))+(n*((m*((164+(m*(((-220:ℝ)+(m*((310+(m*(((-140:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(390+(60*p))))))+(p*((-400:ℝ)+((-180:ℝ)*p))))))+(p*(400+(p*(160+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*((m*((140+(m*(((-150:ℝ)+(m*((160+((-90:ℝ)*m))+(210*p))))+(p*((-240:ℝ)+((-90:ℝ)*p))))))+(p*(360+(180*p)))))+((m*n)*((40+(m*(((-60:ℝ)+((-60:ℝ)*p))+(20*m))))+(p*(120+(60*p)))))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_20_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity11,b110_20_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (A (C (-10)) (M (C (-10)) ep)) (M em (A (A (C 90) (M em (A (A (C (-50)) (M (C (-50)) ep)) (M (C 6) em)))) (M ep (A (C 150) (M (C 60) ep)))))))) (M ep (A (C (-140)) (M ep (A (C (-215)) (M ep (A (C (-130)) (M (C (-25)) ep))))))))) (M en (A (M em (A (A (C 34) (M em (A (A (C (-140)) (M em (A (A (C 200) (M em (A (A (C (-190)) (M (C (-190)) ep)) (M (C 36) em)))) (M ep (A (C 330) (M (C 120) ep)))))) (M ep (A (C (-230)) (M (C (-90)) ep)))))) (M ep (A (C 20) (M ep (A (C (-175)) (M ep (A (C (-170)) (M (C (-35)) ep))))))))) (M en (A (M em (A (A (C 164) (M em (A (A (C (-220)) (M em (A (A (C 310) (M em (A (A (C (-140)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 390) (M (C 60) ep)))))) (M ep (A (C (-400)) (M (C (-180)) ep)))))) (M ep (A (C 400) (M ep (A (C 160) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (M em (A (A (C 140) (M em (A (A (C (-150)) (M em (A (A (C 160) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C (-240)) (M (C (-90)) ep)))))) (M ep (A (C 360) (M (C 180) ep))))) (M (M em en) (A (A (C 40) (M em (A (A (C (-60)) (M (C (-60)) ep)) (M (C 20) em)))) (M ep (A (C 120) (M (C 60) ep))))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_21_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-156:ℝ)+(m*(((-50:ℝ)+(m*((270+(m*(((-70:ℝ)+((-100:ℝ)*p))+(6*m))))+(p*(390+(180*p))))))+(p*(40+(90*p))))))+(p*((-640:ℝ)+(p*((-1045:ℝ)+(p*((-650:ℝ)+((-125:ℝ)*p)))))))))+(n*((((-60:ℝ)+(m*((194+(m*(((-470:ℝ)+((-410:ℝ)*p))+(m*((400+(m*(((-490:ℝ)+((-580:ℝ)*p))+(66*m))))+(p*(640+(360*p))))))))+(p*(40+(p*((-1090:ℝ)+(p*((-980:ℝ)+((-200:ℝ)*p))))))))))+(n*(((m*((884+(m*(((-660:ℝ)+(m*((700+(m*(((-240:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*(790+(180*p))))))+(p*((-720:ℝ)+((-270:ℝ)*p))))))+(p*(1940+(p*(600+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((750+(m*(((-360:ℝ)+(m*((330+((-180:ℝ)*m))+(540*p))))+(p*((-270:ℝ)+((-180:ℝ)*p))))))+(p*(1620+(630*p)))))+((m*n)*((240+(m*((-180:ℝ)+((-60:ℝ)*m))))+(p*(540+(180*p))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*((-200:ℝ)+(p*((-245:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_21_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity11,b110_21_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-156)) (M em (A (A (C (-50)) (M em (A (A (C 270) (M em (A (A (C (-70)) (M (C (-100)) ep)) (M (C 6) em)))) (M ep (A (C 390) (M (C 180) ep)))))) (M ep (A (C 40) (M (C 90) ep)))))) (M ep (A (C (-640)) (M ep (A (C (-1045)) (M ep (A (C (-650)) (M (C (-125)) ep))))))))) (M en (A (A (A (C (-60)) (M em (A (A (C 194) (M em (A (A (C (-470)) (M (C (-410)) ep)) (M em (A (A (C 400) (M em (A (A (C (-490)) (M (C (-580)) ep)) (M (C 66) em)))) (M ep (A (C 640) (M (C 360) ep)))))))) (M ep (A (C 40) (M ep (A (C (-1090)) (M ep (A (C (-980)) (M (C (-200)) ep)))))))))) (M en (A (A (M em (A (A (C 884) (M em (A (A (C (-660)) (M em (A (A (C 700) (M em (A (A (C (-240)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C 790) (M (C 180) ep)))))) (M ep (A (C (-720)) (M (C (-270)) ep)))))) (M ep (A (C 1940) (M ep (A (C 600) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 750) (M em (A (A (C (-360)) (M em (A (A (C 330) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C (-270)) (M (C (-180)) ep)))))) (M ep (A (C 1620) (M (C 630) ep))))) (M (M em en) (A (A (C 240) (M em (A (C (-180)) (M (C (-60)) em)))) (M ep (A (C 540) (M (C 180) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C (-200)) (M ep (A (C (-245)) (M ep (A (C (-130)) (M (C (-25)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_22_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-96:ℝ)+(m*(((-40:ℝ)+(m*((90+(m*((25+((-80:ℝ)*p))+(21*m))))+(p*(105+(135*p))))))+(p*(140+(180*p))))))+(p*((-440:ℝ)+(p*((-800:ℝ)+(p*((-520:ℝ)+((-100:ℝ)*p)))))))))+(n*((((-120:ℝ)+(m*((184+(m*(((-280:ℝ)+(m*(((-40:ℝ)+(m*(((-155:ℝ)+((-380:ℝ)*p))+(51*m))))+(p*((-25:ℝ)+(225*p))))))+(p*(110+(270*p))))))+(p*((-40:ℝ)+(p*((-1130:ℝ)+(p*((-940:ℝ)+((-190:ℝ)*p))))))))))+(n*(((m*((874+(m*(((-315:ℝ)+(m*((35+(m*(((-300:ℝ)*p)+(126*m))))+(p*(50+(90*p))))))+(p*(150+(90*p))))))+(p*(1705+(p*(375+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*((m*((750+(m*(((-45:ℝ)+(360*p))+(m*(15+(180*p))))))+(p*(1395+(405*p)))))+((m*n)*((240+(m*(((-90:ℝ)+((-150:ℝ)*m))+(180*p))))+(p*(450+(90*p))))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+(p*((-400:ℝ)+(p*((-490:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_22_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity11,b110_22_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-96)) (M em (A (A (C (-40)) (M em (A (A (C 90) (M em (A (A (C 25) (M (C (-80)) ep)) (M (C 21) em)))) (M ep (A (C 105) (M (C 135) ep)))))) (M ep (A (C 140) (M (C 180) ep)))))) (M ep (A (C (-440)) (M ep (A (C (-800)) (M ep (A (C (-520)) (M (C (-100)) ep))))))))) (M en (A (A (A (C (-120)) (M em (A (A (C 184) (M em (A (A (C (-280)) (M em (A (A (C (-40)) (M em (A (A (C (-155)) (M (C (-380)) ep)) (M (C 51) em)))) (M ep (A (C (-25)) (M (C 225) ep)))))) (M ep (A (C 110) (M (C 270) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-1130)) (M ep (A (C (-940)) (M (C (-190)) ep)))))))))) (M en (A (A (M em (A (A (C 874) (M em (A (A (C (-315)) (M em (A (A (C 35) (M em (A (M (C (-300)) ep) (M (C 126) em)))) (M ep (A (C 50) (M (C 90) ep)))))) (M ep (A (C 150) (M (C 90) ep)))))) (M ep (A (C 1705) (M ep (A (C 375) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (M em (A (A (C 750) (M em (A (A (C (-45)) (M (C 360) ep)) (M em (A (C 15) (M (C 180) ep)))))) (M ep (A (C 1395) (M (C 405) ep))))) (M (M em en) (A (A (C 240) (M em (A (A (C (-90)) (M (C (-150)) em)) (M (C 180) ep)))) (M ep (A (C 450) (M (C 90) ep)))))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M ep (A (C (-400)) (M ep (A (C (-490)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_23_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((m*(1 + n))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*(((-20:ℝ)+(m*(((-30:ℝ)+(m*((35+((-100:ℝ)*p))+(39*m))))+(p*((-45:ℝ)+(105*p))))))+(p*(160+(180*p))))))+(p*((-160:ℝ)+(p*((-370:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))))+(n*((((-120:ℝ)+(m*((116+(m*(((-90:ℝ)+(m*(((-215:ℝ)+(m*(((-15:ℝ)+((-300:ℝ)*p))+(84*m))))+(p*((-220:ℝ)+(180*p))))))+(p*(345+(315*p))))))+(p*((-80:ℝ)+(p*((-780:ℝ)+(p*((-600:ℝ)+((-120:ℝ)*p))))))))))+(n*(((m*((546+(m*(((-55:ℝ)+(m*(((-225:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-100:ℝ)+(60*p))))))+(p*(410+(90*p))))))+(p*(905+(p*(55+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((30+(m*((515+(m*((135+(480*p))+(m*((-80:ℝ)+(120*p))))))+(p*(840+(180*p))))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*(75+(45*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+(p*((-400:ℝ)+(p*((-490:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b110_23_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) (((v+1)*(1 + (v+h+r+2)))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity11,b110_23_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (A (C (-20)) (M em (A (A (C (-30)) (M em (A (A (C 35) (M (C (-100)) ep)) (M (C 39) em)))) (M ep (A (C (-45)) (M (C 105) ep)))))) (M ep (A (C 160) (M (C 180) ep)))))) (M ep (A (C (-160)) (M ep (A (C (-370)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))) (M en (A (A (A (C (-120)) (M em (A (A (C 116) (M em (A (A (C (-90)) (M em (A (A (C (-215)) (M em (A (A (C (-15)) (M (C (-300)) ep)) (M (C 84) em)))) (M ep (A (C (-220)) (M (C 180) ep)))))) (M ep (A (C 345) (M (C 315) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-780)) (M ep (A (C (-600)) (M (C (-120)) ep)))))))))) (M en (A (A (M em (A (A (C 546) (M em (A (A (C (-55)) (M em (A (A (C (-225)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-100)) (M (C 60) ep)))))) (M ep (A (C 410) (M (C 90) ep)))))) (M ep (A (C 905) (M ep (A (C 55) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (A (C 30) (M em (A (A (C 515) (M em (A (A (C 135) (M (C 480) ep)) (M em (A (C (-80)) (M (C 120) ep)))))) (M ep (A (C 840) (M (C 180) ep)))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C 75) (M (C 45) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M ep (A (C (-400)) (M ep (A (C (-490)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_scaled_110_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (scaled11 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+r+2)*(1 + (v+h+1)))+(1 + (v+h+1))*u) (((v+1)*(1 + (v+h+r+2)))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  apply eval_nonneg _ _ _ _ _ _ _ hu hU hw hW
  intro i j
  fin_cases i <;> fin_cases j
  · exact b110_00_nonneg v h r hv hh hr
  · exact b110_01_nonneg v h r hv hh hr
  · exact b110_02_nonneg v h r hv hh hr
  · exact b110_03_nonneg v h r hv hh hr
  · exact b110_10_nonneg v h r hv hh hr
  · exact b110_11_nonneg v h r hv hh hr
  · exact b110_12_nonneg v h r hv hh hr
  · exact b110_13_nonneg v h r hv hh hr
  · exact b110_20_nonneg v h r hv hh hr
  · exact b110_21_nonneg v h r hv hh hr
  · exact b110_22_nonneg v h r hv hh hr
  · exact b110_23_nonneg v h r hv hh hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_110_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (coeff11 (v+h+r+2) (v+1) (v+h+1))
      (((1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))*u) (((v+1)*(1 + (v+h+r+2)))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  have hn : v+h+r+2≠0 := by positivity
  have hM : 1+(v+h+r+2)≠0 := by positivity
  rw [eval_scale _ _ _ (coeff_scale11 _ _ _)]
  have he : ((v+h+r+2)*((v+h+r+2)+1))*(((1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))*u)=((v+h+r+2)*(1 + (v+h+1)))+(1 + (v+h+1))*u := by
    field_simp [hn,hM]
    <;> ring
  rw [he]
  exact eval_scaled_110_nonneg v h r u w hv hh hr hu hU hw hW

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_00_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/240)*((m*(((-24:ℝ)+((m^(2:ℕ))*((120+(m*(135+(39*m))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))+(n*(((m*(((-104:ℝ)+(m*(((-320:ℝ)+(m*(((-55:ℝ)+(m*((185+((-100:ℝ)*p))+(84*m))))+(p*((-300:ℝ)+((-60:ℝ)*p))))))+(p*((-245:ℝ)+((-45:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-40:ℝ)+(p*(40+(40*p)))))))))+(n*(((m*((96+(m*(((-235:ℝ)+(m*(((-225:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-100:ℝ)+(60*p))))))+(p*(230+(90*p))))))+(p*(275+(p*((-125:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((275+(m*((15+(360*p))+(m*((-80:ℝ)+(120*p))))))+(p*(480+(60*p)))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*((-15:ℝ)+((-15:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_00_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity11,b111_00_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M (P em 2) (A (A (C 120) (M em (A (C 135) (M (C 39) em)))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))) (M en (A (A (M em (A (A (C (-104)) (M em (A (A (C (-320)) (M em (A (A (C (-55)) (M em (A (A (C 185) (M (C (-100)) ep)) (M (C 84) em)))) (M ep (A (C (-300)) (M (C (-60)) ep)))))) (M ep (A (C (-245)) (M (C (-45)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-40)) (M ep (A (C 40) (M (C 40) ep))))))))) (M en (A (A (M em (A (A (C 96) (M em (A (A (C (-235)) (M em (A (A (C (-225)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-100)) (M (C 60) ep)))))) (M ep (A (C 230) (M (C 90) ep)))))) (M ep (A (C 275) (M ep (A (C (-125)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 275) (M em (A (A (C 15) (M (C 360) ep)) (M em (A (C (-80)) (M (C 120) ep)))))) (M ep (A (C 480) (M (C 60) ep))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C (-15)) (M (C (-15)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_01_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*(240+(m*(300+(96*m))))))+((p^(2:ℕ))*(30+(p*(60+(30*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-620:ℝ)+(m*(((-255:ℝ)+(m*((410+((-220:ℝ)*p))+(201*m))))+(p*((-645:ℝ)+((-45:ℝ)*p))))))+(p*((-425:ℝ)+((-45:ℝ)*p))))))+(p*((-40:ℝ)+(p*((-10:ℝ)+(p*(100+(70*p)))))))))+(n*(((m*((224+(m*(((-390:ℝ)+(m*(((-710:ℝ)+(m*((30+((-300:ℝ)*p))+(126*m))))+(p*((-350:ℝ)+(90*p))))))+(p*(540+(180*p))))))+(p*(470+(p*((-210:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((525+(m*((270+(900*p))+(m*((-255:ℝ)+(180*p))))))+(p*(675+((-45:ℝ)*p)))))+(n*((m*((150+(m*(((-150:ℝ)*m)+(180*p))))+(p*(270+(90*p)))))+(p*(90+(90*p))))))+(p*((-45:ℝ)+((-45:ℝ)*p))))))+(p*((-80:ℝ)+(p*((-200:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p))))))))))+((p^(2:ℕ))*(60+(p*(120+(60*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_01_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity11,b111_01_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (C 240) (M em (A (C 300) (M (C 96) em)))))) (M (P ep 2) (A (C 30) (M ep (A (C 60) (M (C 30) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-620)) (M em (A (A (C (-255)) (M em (A (A (C 410) (M (C (-220)) ep)) (M (C 201) em)))) (M ep (A (C (-645)) (M (C (-45)) ep)))))) (M ep (A (C (-425)) (M (C (-45)) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-10)) (M ep (A (C 100) (M (C 70) ep))))))))) (M en (A (A (M em (A (A (C 224) (M em (A (A (C (-390)) (M em (A (A (C (-710)) (M em (A (A (C 30) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-350)) (M (C 90) ep)))))) (M ep (A (C 540) (M (C 180) ep)))))) (M ep (A (C 470) (M ep (A (C (-210)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 525) (M em (A (A (C 270) (M (C 900) ep)) (M em (A (C (-255)) (M (C 180) ep)))))) (M ep (A (C 675) (M (C (-45)) ep))))) (M en (A (M em (A (A (C 150) (M em (A (M (C (-150)) em) (M (C 180) ep)))) (M ep (A (C 270) (M (C 90) ep))))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C (-45)) (M (C (-45)) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-200)) (M ep (A (C (-160)) (M (C (-40)) ep)))))))))) (M (P ep 2) (A (C 60) (M ep (A (C 120) (M (C 60) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_02_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+((m^(2:ℕ))*(300+(m*(420+(156*m))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))+(n*(((m*(((-156:ℝ)+(m*(((-760:ℝ)+((-460:ℝ)*p))+(m*(((-450:ℝ)+((-840:ℝ)*p))+(m*((520+((-380:ℝ)*p))+(366*m))))))))+(p*((-20:ℝ)+(p*(40+(p*(140+(80*p)))))))))+(n*(((m*((304+(m*(((-450:ℝ)+(m*(((-1150:ℝ)+(m*(((-180:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*((-370:ℝ)+(180*p))))))+(p*(780+(270*p))))))+(p*(550+(p*((-210:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((660+(m*((630+(m*(((-210:ℝ)+((-180:ℝ)*m))+(540*p))))+(p*(1170+((-180:ℝ)*p))))))+(p*(540+((-270:ℝ)*p)))))+(n*((m*((60+((-60:ℝ)*(m^(2:ℕ))))+(p*(180+(180*p)))))+(p*(180+(180*p))))))+(p*((-90:ℝ)+((-90:ℝ)*p))))))+(p*((-100:ℝ)+(p*((-250:ℝ)+(p*((-200:ℝ)+((-50:ℝ)*p))))))))))+((p^(2:ℕ))*(75+(p*(150+(75*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_02_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity11,b111_02_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M (P em 2) (A (C 300) (M em (A (C 420) (M (C 156) em)))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))) (M en (A (A (M em (A (A (C (-156)) (M em (A (A (C (-760)) (M (C (-460)) ep)) (M em (A (A (C (-450)) (M (C (-840)) ep)) (M em (A (A (C 520) (M (C (-380)) ep)) (M (C 366) em)))))))) (M ep (A (C (-20)) (M ep (A (C 40) (M ep (A (C 140) (M (C 80) ep))))))))) (M en (A (A (M em (A (A (C 304) (M em (A (A (C (-450)) (M em (A (A (C (-1150)) (M em (A (A (C (-180)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C (-370)) (M (C 180) ep)))))) (M ep (A (C 780) (M (C 270) ep)))))) (M ep (A (C 550) (M ep (A (C (-210)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 660) (M em (A (A (C 630) (M em (A (A (C (-210)) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C 1170) (M (C (-180)) ep)))))) (M ep (A (C 540) (M (C (-270)) ep))))) (M en (A (M em (A (A (C 60) (M (C (-60)) (P em 2))) (M ep (A (C 180) (M (C 180) ep))))) (M ep (A (C 180) (M (C 180) ep)))))) (M ep (A (C (-90)) (M (C (-90)) ep)))))) (M ep (A (C (-100)) (M ep (A (C (-250)) (M ep (A (C (-200)) (M (C (-50)) ep)))))))))) (M (P ep 2) (A (C 75) (M ep (A (C 150) (M (C 75) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_03_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 0) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/60)*((m*((-6:ℝ)+((m^(2:ℕ))*(60+(m*(90+(36*m)))))))+(n*(((m*(((-26:ℝ)+(m*(((-150:ℝ)+((-90:ℝ)*p))+(m*(((-100:ℝ)+((-180:ℝ)*p))+(m*((120+((-90:ℝ)*p))+(96*m))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))+(n*(((m*((64+(m*(((-100:ℝ)+(m*(((-310:ℝ)+(m*(((-80:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*((-80:ℝ)+(60*p))))))+(p*(200+(90*p))))))+(p*(120+(p*((-20:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((140+(m*((210+(m*(((-20:ℝ)+((-90:ℝ)*m))+(210*p))))+(p*(270+((-90:ℝ)*p))))))+(p*(30+((-120:ℝ)*p)))))+(n*((m*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m)))))+(p*(60+(60*p))))))+(p*((-30:ℝ)+((-30:ℝ)*p))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+((p^(2:ℕ))*(15+(p*(30+(15*p)))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_03_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 0) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity11,b111_03_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (C (-6)) (M (P em 2) (A (C 60) (M em (A (C 90) (M (C 36) em))))))) (M en (A (A (M em (A (A (C (-26)) (M em (A (A (C (-150)) (M (C (-90)) ep)) (M em (A (A (C (-100)) (M (C (-180)) ep)) (M em (A (A (C 120) (M (C (-90)) ep)) (M (C 96) em)))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))) (M en (A (A (M em (A (A (C 64) (M em (A (A (C (-100)) (M em (A (A (C (-310)) (M em (A (A (C (-80)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C (-80)) (M (C 60) ep)))))) (M ep (A (C 200) (M (C 90) ep)))))) (M ep (A (C 120) (M ep (A (C (-20)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 140) (M em (A (A (C 210) (M em (A (A (C (-20)) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C 270) (M (C (-90)) ep)))))) (M ep (A (C 30) (M (C (-120)) ep))))) (M en (A (M em (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em))))) (M ep (A (C 60) (M (C 60) ep)))))) (M ep (A (C (-30)) (M (C (-30)) ep)))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M (P ep 2) (A (C 15) (M ep (A (C 30) (M (C 15) ep))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_10_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*(((-100:ℝ)+((-100:ℝ)*p))+(m*((m*((85+((-50:ℝ)*p))+(39*m)))+(p*((-105:ℝ)+(15*p))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((96+(m*(((-160:ℝ)+(m*(((-105:ℝ)+(m*((85+((-200:ℝ)*p))+(84*m))))+(p*((-110:ℝ)+(180*p))))))+(p*(185+(225*p))))))+(p*(240+(p*((-80:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((336+(m*(((-145:ℝ)+(m*(((-285:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-40:ℝ)+(180*p))))))+(p*(500+(270*p))))))+(p*(665+(p*(25+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((305+(m*(((-105:ℝ)+((-200:ℝ)*m))+(240*p))))+(p*(570+(120*p)))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*(15+(15*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_10_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity11,b111_10_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (A (C (-100)) (M (C (-100)) ep)) (M em (A (M em (A (A (C 85) (M (C (-50)) ep)) (M (C 39) em))) (M ep (A (C (-105)) (M (C 15) ep)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 96) (M em (A (A (C (-160)) (M em (A (A (C (-105)) (M em (A (A (C 85) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-110)) (M (C 180) ep)))))) (M ep (A (C 185) (M (C 225) ep)))))) (M ep (A (C 240) (M ep (A (C (-80)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 336) (M em (A (A (C (-145)) (M em (A (A (C (-285)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-40)) (M (C 180) ep)))))) (M ep (A (C 500) (M (C 270) ep)))))) (M ep (A (C 665) (M ep (A (C 25) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 305) (M em (A (A (C (-105)) (M (C (-200)) em)) (M (C 240) ep)))) (M ep (A (C 570) (M (C 120) ep))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C 15) (M (C 15) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_11_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-190:ℝ)+((-190:ℝ)*p))+(m*(((-60:ℝ)+((-300:ℝ)*p))+(m*((190+((-110:ℝ)*p))+(96*m))))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((184+(m*(((-260:ℝ)+(m*(((-385:ℝ)+(m*((260+((-370:ℝ)*p))+(201*m))))+(p*((-505:ℝ)+(225*p))))))+(p*(385+(405*p))))))+(p*(420+(p*((-70:ℝ)+(p*((-200:ℝ)+((-50:ℝ)*p)))))))))+(n*(((m*((584+(m*(((-30:ℝ)+(m*(((-710:ℝ)+(m*((30+((-300:ℝ)*p))+(126*m))))+(p*((-170:ℝ)+(270*p))))))+(p*(1260+(540*p))))))+(p*(1010+(p*((-30:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((435+(m*(((-435:ℝ)*m)+(630*p))))+(p*(675+(45*p)))))+(n*((m*((150+(m*(((-150:ℝ)*m)+(180*p))))+(p*(270+(90*p)))))+(p*(90+(90*p))))))+(p*(45+(45*p))))))+(p*((-80:ℝ)+(p*((-200:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p))))))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_11_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity11,b111_11_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (A (C (-190)) (M (C (-190)) ep)) (M em (A (A (C (-60)) (M (C (-300)) ep)) (M em (A (A (C 190) (M (C (-110)) ep)) (M (C 96) em)))))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 184) (M em (A (A (C (-260)) (M em (A (A (C (-385)) (M em (A (A (C 260) (M (C (-370)) ep)) (M (C 201) em)))) (M ep (A (C (-505)) (M (C 225) ep)))))) (M ep (A (C 385) (M (C 405) ep)))))) (M ep (A (C 420) (M ep (A (C (-70)) (M ep (A (C (-200)) (M (C (-50)) ep))))))))) (M en (A (A (M em (A (A (C 584) (M em (A (A (C (-30)) (M em (A (A (C (-710)) (M em (A (A (C 30) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-170)) (M (C 270) ep)))))) (M ep (A (C 1260) (M (C 540) ep)))))) (M ep (A (C 1010) (M ep (A (C (-30)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 435) (M em (A (M (C (-435)) em) (M (C 630) ep)))) (M ep (A (C 675) (M (C 45) ep))))) (M en (A (M em (A (A (C 150) (M em (A (M (C (-150)) em) (M (C 180) ep)))) (M ep (A (C 270) (M (C 90) ep))))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C 45) (M (C 45) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-200)) (M ep (A (C (-160)) (M (C (-40)) ep)))))))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_12_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*(((-36:ℝ)+(m*(((-230:ℝ)+((-230:ℝ)*p))+(m*(((-120:ℝ)+((-420:ℝ)*p))+(m*((230+((-190:ℝ)*p))+(156*m))))))))+(p*((-10:ℝ)+(p*((-25:ℝ)+(p*((-20:ℝ)+((-5:ℝ)*p)))))))))+(n*(((m*((224+(m*(((-280:ℝ)+(m*(((-590:ℝ)+(m*((280+((-620:ℝ)*p))+(366*m))))+(p*((-710:ℝ)+(270*p))))))+(p*(470+(450*p))))))+(p*(480+(p*((-20:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((m*((664+(m*((180+(m*(((-880:ℝ)+(m*(((-180:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*(80+(360*p))))))+(p*(1680+(540*p))))))+(p*(1000+(p*((-120:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((m*((390+(m*((180+(m*(((-390:ℝ)+((-180:ℝ)*m))+(360*p))))+(p*(720+((-180:ℝ)*p))))))+(p*(450+((-90:ℝ)*p)))))+(n*((m*((60+((-60:ℝ)*(m^(2:ℕ))))+(p*(180+(180*p)))))+(p*(180+(180*p))))))+(p*(90+(90*p))))))+(p*((-100:ℝ)+(p*((-250:ℝ)+(p*((-200:ℝ)+((-50:ℝ)*p))))))))))+(p*((-50:ℝ)+(p*((-125:ℝ)+(p*((-100:ℝ)+((-25:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_12_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity11,b111_12_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-36)) (M em (A (A (C (-230)) (M (C (-230)) ep)) (M em (A (A (C (-120)) (M (C (-420)) ep)) (M em (A (A (C 230) (M (C (-190)) ep)) (M (C 156) em)))))))) (M ep (A (C (-10)) (M ep (A (C (-25)) (M ep (A (C (-20)) (M (C (-5)) ep))))))))) (M en (A (A (M em (A (A (C 224) (M em (A (A (C (-280)) (M em (A (A (C (-590)) (M em (A (A (C 280) (M (C (-620)) ep)) (M (C 366) em)))) (M ep (A (C (-710)) (M (C 270) ep)))))) (M ep (A (C 470) (M (C 450) ep)))))) (M ep (A (C 480) (M ep (A (C (-20)) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (M em (A (A (C 664) (M em (A (A (C 180) (M em (A (A (C (-880)) (M em (A (A (C (-180)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C 80) (M (C 360) ep)))))) (M ep (A (C 1680) (M (C 540) ep)))))) (M ep (A (C 1000) (M ep (A (C (-120)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (M em (A (A (C 390) (M em (A (A (C 180) (M em (A (A (C (-390)) (M (C (-180)) em)) (M (C 360) ep)))) (M ep (A (C 720) (M (C (-180)) ep)))))) (M ep (A (C 450) (M (C (-90)) ep))))) (M en (A (M em (A (A (C 60) (M (C (-60)) (P em 2))) (M ep (A (C 180) (M (C 180) ep))))) (M ep (A (C 180) (M (C 180) ep)))))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C (-100)) (M ep (A (C (-250)) (M ep (A (C (-200)) (M (C (-50)) ep)))))))))) (M ep (A (C (-50)) (M ep (A (C (-125)) (M ep (A (C (-100)) (M (C (-25)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_13_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 1) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/60)*((m*((-6:ℝ)+(m*(((-45:ℝ)+((-45:ℝ)*p))+(m*(((-30:ℝ)+((-90:ℝ)*p))+(m*((45+((-45:ℝ)*p))+(36*m)))))))))+(n*(((m*((44+(m*(((-50:ℝ)+(m*(((-140:ℝ)+(m*((50+((-160:ℝ)*p))+(96*m))))+(p*((-160:ℝ)+(60*p))))))+(p*(100+(90*p))))))+(p*(90+(p*(5+(p*((-20:ℝ)+((-5:ℝ)*p)))))))))+(n*(((m*((124+(m*((80+(m*(((-190:ℝ)+(m*(((-80:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(70+(90*p))))))+(p*(380+(90*p))))))+(p*(150+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((m*((50+((-60:ℝ)*(p^(2:ℕ))))+(m*((90+(m*(((-50:ℝ)+((-90:ℝ)*m))+(180*p))))+(p*(150+((-90:ℝ)*p)))))))+(n*((m*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m)))))+(p*(60+(60*p))))))+(p*(30+(30*p))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*((-10:ℝ)+(p*((-25:ℝ)+(p*((-20:ℝ)+((-5:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_13_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 1) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity11,b111_13_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (C (-6)) (M em (A (A (C (-45)) (M (C (-45)) ep)) (M em (A (A (C (-30)) (M (C (-90)) ep)) (M em (A (A (C 45) (M (C (-45)) ep)) (M (C 36) em))))))))) (M en (A (A (M em (A (A (C 44) (M em (A (A (C (-50)) (M em (A (A (C (-140)) (M em (A (A (C 50) (M (C (-160)) ep)) (M (C 96) em)))) (M ep (A (C (-160)) (M (C 60) ep)))))) (M ep (A (C 100) (M (C 90) ep)))))) (M ep (A (C 90) (M ep (A (C 5) (M ep (A (C (-20)) (M (C (-5)) ep))))))))) (M en (A (A (M em (A (A (C 124) (M em (A (A (C 80) (M em (A (A (C (-190)) (M em (A (A (C (-80)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 70) (M (C 90) ep)))))) (M ep (A (C 380) (M (C 90) ep)))))) (M ep (A (C 150) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (M em (A (A (C 50) (M (C (-60)) (P ep 2))) (M em (A (A (C 90) (M em (A (A (C (-50)) (M (C (-90)) em)) (M (C 180) ep)))) (M ep (A (C 150) (M (C (-90)) ep))))))) (M en (A (M em (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em))))) (M ep (A (C 60) (M (C 60) ep)))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C (-10)) (M ep (A (C (-25)) (M ep (A (C (-20)) (M (C (-5)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_20_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 0=
      ((1 + p)/240)*((m*(((-24:ℝ)+(m*(((-20:ℝ)+(m*(((-30:ℝ)+(m*((35+((-100:ℝ)*p))+(39*m))))+(p*((-45:ℝ)+(105*p))))))+(p*(160+(180*p))))))+(p*((-160:ℝ)+(p*((-370:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))))+(n*((((-120:ℝ)+(m*((116+(m*(((-90:ℝ)+(m*(((-215:ℝ)+(m*(((-15:ℝ)+((-300:ℝ)*p))+(84*m))))+(p*((-220:ℝ)+(180*p))))))+(p*(345+(315*p))))))+(p*((-80:ℝ)+(p*((-780:ℝ)+(p*((-600:ℝ)+((-120:ℝ)*p))))))))))+(n*(((m*((546+(m*(((-55:ℝ)+(m*(((-225:ℝ)+(m*((10+((-200:ℝ)*p))+(84*m))))+(p*((-100:ℝ)+(60*p))))))+(p*(410+(90*p))))))+(p*(905+(p*(55+(p*((-160:ℝ)+((-40:ℝ)*p)))))))))+(n*(((30+(m*((515+(m*((135+(480*p))+(m*((-80:ℝ)+(120*p))))))+(p*(840+(180*p))))))+(n*((m*((130+(m*(((-30:ℝ)+((-100:ℝ)*m))+(120*p))))+(p*(240+(60*p)))))+(p*(30+(30*p))))))+(p*(75+(45*p))))))+(p*((-40:ℝ)+(p*((-100:ℝ)+(p*((-80:ℝ)+((-20:ℝ)*p))))))))))+(p*((-400:ℝ)+(p*((-490:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_20_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 0 := by
  rw [quad_identity11,b111_20_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C (-24)) (M em (A (A (C (-20)) (M em (A (A (C (-30)) (M em (A (A (C 35) (M (C (-100)) ep)) (M (C 39) em)))) (M ep (A (C (-45)) (M (C 105) ep)))))) (M ep (A (C 160) (M (C 180) ep)))))) (M ep (A (C (-160)) (M ep (A (C (-370)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))) (M en (A (A (A (C (-120)) (M em (A (A (C 116) (M em (A (A (C (-90)) (M em (A (A (C (-215)) (M em (A (A (C (-15)) (M (C (-300)) ep)) (M (C 84) em)))) (M ep (A (C (-220)) (M (C 180) ep)))))) (M ep (A (C 345) (M (C 315) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-780)) (M ep (A (C (-600)) (M (C (-120)) ep)))))))))) (M en (A (A (M em (A (A (C 546) (M em (A (A (C (-55)) (M em (A (A (C (-225)) (M em (A (A (C 10) (M (C (-200)) ep)) (M (C 84) em)))) (M ep (A (C (-100)) (M (C 60) ep)))))) (M ep (A (C 410) (M (C 90) ep)))))) (M ep (A (C 905) (M ep (A (C 55) (M ep (A (C (-160)) (M (C (-40)) ep))))))))) (M en (A (A (A (C 30) (M em (A (A (C 515) (M em (A (A (C 135) (M (C 480) ep)) (M em (A (C (-80)) (M (C 120) ep)))))) (M ep (A (C 840) (M (C 180) ep)))))) (M en (A (M em (A (A (C 130) (M em (A (A (C (-30)) (M (C (-100)) em)) (M (C 120) ep)))) (M ep (A (C 240) (M (C 60) ep))))) (M ep (A (C 30) (M (C 30) ep)))))) (M ep (A (C 75) (M (C 45) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-100)) (M ep (A (C (-80)) (M (C (-20)) ep)))))))))) (M ep (A (C (-400)) (M ep (A (C (-490)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_21_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 1=
      ((1 + p)/360)*((m*((24+(m*(((-20:ℝ)+(m*(((-180:ℝ)+(m*((80+((-220:ℝ)*p))+(96*m))))+(p*((-240:ℝ)+(180*p))))))+(p*(340+(360*p))))))+(p*((-40:ℝ)+(p*((-310:ℝ)+(p*((-260:ℝ)+((-50:ℝ)*p)))))))))+(n*((((-240:ℝ)+(m*((164+(m*((10+(m*(((-605:ℝ)+(m*((110+((-520:ℝ)*p))+(201*m))))+(p*((-635:ℝ)+(315*p))))))+(p*(925+(675*p))))))+(p*((-200:ℝ)+(p*((-1210:ℝ)+(p*((-860:ℝ)+((-170:ℝ)*p))))))))))+(n*(((m*((764+(m*((150+(m*(((-710:ℝ)+(m*((30+((-300:ℝ)*p))+(126*m))))+(p*((-350:ℝ)+(90*p))))))+(p*(1080+(180*p))))))+(p*(1010+(p*((-210:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((90+(m*((795+(m*((450+(1080*p))+(m*((-255:ℝ)+(180*p))))))+(p*(1125+(135*p))))))+(n*((m*((150+(m*(((-150:ℝ)*m)+(180*p))))+(p*(270+(90*p)))))+(p*(90+(90*p))))))+(p*(225+(135*p))))))+(p*((-80:ℝ)+(p*((-200:ℝ)+(p*((-160:ℝ)+((-40:ℝ)*p))))))))))+(p*((-800:ℝ)+(p*((-980:ℝ)+(p*((-520:ℝ)+((-100:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_21_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 1 := by
  rw [quad_identity11,b111_21_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C 24) (M em (A (A (C (-20)) (M em (A (A (C (-180)) (M em (A (A (C 80) (M (C (-220)) ep)) (M (C 96) em)))) (M ep (A (C (-240)) (M (C 180) ep)))))) (M ep (A (C 340) (M (C 360) ep)))))) (M ep (A (C (-40)) (M ep (A (C (-310)) (M ep (A (C (-260)) (M (C (-50)) ep))))))))) (M en (A (A (A (C (-240)) (M em (A (A (C 164) (M em (A (A (C 10) (M em (A (A (C (-605)) (M em (A (A (C 110) (M (C (-520)) ep)) (M (C 201) em)))) (M ep (A (C (-635)) (M (C 315) ep)))))) (M ep (A (C 925) (M (C 675) ep)))))) (M ep (A (C (-200)) (M ep (A (C (-1210)) (M ep (A (C (-860)) (M (C (-170)) ep)))))))))) (M en (A (A (M em (A (A (C 764) (M em (A (A (C 150) (M em (A (A (C (-710)) (M em (A (A (C 30) (M (C (-300)) ep)) (M (C 126) em)))) (M ep (A (C (-350)) (M (C 90) ep)))))) (M ep (A (C 1080) (M (C 180) ep)))))) (M ep (A (C 1010) (M ep (A (C (-210)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (A (C 90) (M em (A (A (C 795) (M em (A (A (C 450) (M (C 1080) ep)) (M em (A (C (-255)) (M (C 180) ep)))))) (M ep (A (C 1125) (M (C 135) ep)))))) (M en (A (M em (A (A (C 150) (M em (A (M (C (-150)) em) (M (C 180) ep)))) (M ep (A (C 270) (M (C 90) ep))))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C 225) (M (C 135) ep)))))) (M ep (A (C (-80)) (M ep (A (C (-200)) (M ep (A (C (-160)) (M (C (-40)) ep)))))))))) (M ep (A (C (-800)) (M ep (A (C (-980)) (M ep (A (C (-520)) (M (C (-100)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_22_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 2=
      ((1 + p)/360)*((m*((84+(m*(((-10:ℝ)+(m*(((-270:ℝ)+(m*((40+((-380:ℝ)*p))+(156*m))))+(p*((-300:ℝ)+(270*p))))))+(p*(440+(450*p))))))+(p*(160+(p*((-65:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p)))))))))+(n*((((-300:ℝ)+(m*((154+(m*((110+(m*(((-730:ℝ)+(m*((40+((-860:ℝ)*p))+(366*m))))+(p*((-580:ℝ)+(540*p))))))+(p*(1220+(810*p))))))+(p*((-280:ℝ)+(p*((-1250:ℝ)+(p*((-820:ℝ)+((-160:ℝ)*p))))))))))+(n*(((m*((664+(m*((270+(m*(((-790:ℝ)+(m*(((-180:ℝ)+((-480:ℝ)*p))+(216*m))))+(p*((-10:ℝ)+(180*p))))))+(p*(1140+((-90:ℝ)*p))))))+(p*(550+(p*((-570:ℝ)+(p*((-240:ℝ)+((-60:ℝ)*p)))))))))+(n*(((180+(m*((840+(m*((630+(m*(((-210:ℝ)+((-180:ℝ)*m))+(540*p))))+(p*(1170+((-180:ℝ)*p))))))+(p*(1080+(90*p))))))+(n*((m*((60+((-60:ℝ)*(m^(2:ℕ))))+(p*(180+(180*p)))))+(p*(180+(180*p))))))+(p*(450+(270*p))))))+(p*((-100:ℝ)+(p*((-250:ℝ)+(p*((-200:ℝ)+((-50:ℝ)*p))))))))))+(p*((-1000:ℝ)+(p*((-1225:ℝ)+(p*((-650:ℝ)+((-125:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_22_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 2 := by
  rw [quad_identity11,b111_22_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C 84) (M em (A (A (C (-10)) (M em (A (A (C (-270)) (M em (A (A (C 40) (M (C (-380)) ep)) (M (C 156) em)))) (M ep (A (C (-300)) (M (C 270) ep)))))) (M ep (A (C 440) (M (C 450) ep)))))) (M ep (A (C 160) (M ep (A (C (-65)) (M ep (A (C (-130)) (M (C (-25)) ep))))))))) (M en (A (A (A (C (-300)) (M em (A (A (C 154) (M em (A (A (C 110) (M em (A (A (C (-730)) (M em (A (A (C 40) (M (C (-860)) ep)) (M (C 366) em)))) (M ep (A (C (-580)) (M (C 540) ep)))))) (M ep (A (C 1220) (M (C 810) ep)))))) (M ep (A (C (-280)) (M ep (A (C (-1250)) (M ep (A (C (-820)) (M (C (-160)) ep)))))))))) (M en (A (A (M em (A (A (C 664) (M em (A (A (C 270) (M em (A (A (C (-790)) (M em (A (A (C (-180)) (M (C (-480)) ep)) (M (C 216) em)))) (M ep (A (C (-10)) (M (C 180) ep)))))) (M ep (A (C 1140) (M (C (-90)) ep)))))) (M ep (A (C 550) (M ep (A (C (-570)) (M ep (A (C (-240)) (M (C (-60)) ep))))))))) (M en (A (A (A (C 180) (M em (A (A (C 840) (M em (A (A (C 630) (M em (A (A (C (-210)) (M (C (-180)) em)) (M (C 540) ep)))) (M ep (A (C 1170) (M (C (-180)) ep)))))) (M ep (A (C 1080) (M (C 90) ep)))))) (M en (A (M em (A (A (C 60) (M (C (-60)) (P em 2))) (M ep (A (C 180) (M (C 180) ep))))) (M ep (A (C 180) (M (C 180) ep)))))) (M ep (A (C 450) (M (C 270) ep)))))) (M ep (A (C (-100)) (M ep (A (C (-250)) (M ep (A (C (-200)) (M (C (-50)) ep)))))))))) (M ep (A (C (-1000)) (M ep (A (C (-1225)) (M ep (A (C (-650)) (M (C (-125)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_23_identity (n m p : ℝ) :
    cubicCoeffs (quad11 n m p 2) ((((1:ℝ)/2*n) + (((-1:ℝ)/2*m) + (m*(1 + n))))) ((((1:ℝ)/2*n) + ((-1:ℝ)/2*m))) 3=
      ((1 + p)/60)*((m*((24+(m*((m*(((-60:ℝ)+(m*(((-90:ℝ)*p)+(36*m))))+(p*((-60:ℝ)+(60*p)))))+(p*(90+(90*p))))))+(p*(60+(30*p)))))+(n*((((-60:ℝ)+(m*((24+(m*((50+(m*(((-150:ℝ)+(m*(((-20:ℝ)+((-230:ℝ)*p))+(96*m))))+(p*((-80:ℝ)+(150*p))))))+(p*(290+(180*p))))))+(p*((-60:ℝ)+(p*((-215:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p))))))))))+(n*(((m*((64+(m*((80+(m*(((-130:ℝ)+(m*(((-80:ℝ)+((-140:ℝ)*p))+(66*m))))+(p*(100+(60*p))))))+(p*(200+((-90:ℝ)*p))))))+(p*((-60:ℝ)+(p*((-200:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p)))))))))+(n*(((60+(m*((140+(150*p))+(m*((150+(m*(((-20:ℝ)+((-90:ℝ)*m))+(210*p))))+(p*(210+((-90:ℝ)*p))))))))+(n*((m*(((-20:ℝ)+(60*(p^(2:ℕ))))+(m*(((-60:ℝ)*p)+(20*m)))))+(p*(60+(60*p))))))+(p*(150+(90*p))))))+(p*((-20:ℝ)+(p*((-50:ℝ)+(p*((-40:ℝ)+((-10:ℝ)*p))))))))))+(p*((-200:ℝ)+(p*((-245:ℝ)+(p*((-130:ℝ)+((-25:ℝ)*p)))))))))) := by
  simp only [cubicCoeffs,cubic,quad11,Fin.reduceFinMk,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
  field_simp <;> grind only

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def b111_23_nonneg (v h r : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ cubicCoeffs (quadCoeffs (scaled11 (v+h+r+2) (v+1) (v+h+1)) (((v+h+r+2)*(1 + (v+h+1)))) ((1 + (v+h+1))) 2) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))) ((((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))) 3 := by
  rw [quad_identity11,b111_23_identity]
  apply mul_nonneg (by positivity)
  let ctx : Context ℝ := .branch 1 (.leaf v) (.branch 2 (.leaf h) (.leaf r))
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let N := Expr.neg
  let en : Expr := A (A (A (.var 0) (.var 1)) (.var 2)) (C 2)
  let em : Expr := A (.var 0) (C 1)
  let ep : Expr := A (A (.var 0) (.var 1)) (C 1)
  let A := Expr.add
  let M := Expr.mul
  let P := Expr.pow
  let C := Expr.num
  let S := Expr.sub
  let e : Expr := (A (M em (A (A (C 24) (M em (A (M em (A (A (C (-60)) (M em (A (M (C (-90)) ep) (M (C 36) em)))) (M ep (A (C (-60)) (M (C 60) ep))))) (M ep (A (C 90) (M (C 90) ep)))))) (M ep (A (C 60) (M (C 30) ep))))) (M en (A (A (A (C (-60)) (M em (A (A (C 24) (M em (A (A (C 50) (M em (A (A (C (-150)) (M em (A (A (C (-20)) (M (C (-230)) ep)) (M (C 96) em)))) (M ep (A (C (-80)) (M (C 150) ep)))))) (M ep (A (C 290) (M (C 180) ep)))))) (M ep (A (C (-60)) (M ep (A (C (-215)) (M ep (A (C (-130)) (M (C (-25)) ep)))))))))) (M en (A (A (M em (A (A (C 64) (M em (A (A (C 80) (M em (A (A (C (-130)) (M em (A (A (C (-80)) (M (C (-140)) ep)) (M (C 66) em)))) (M ep (A (C 100) (M (C 60) ep)))))) (M ep (A (C 200) (M (C (-90)) ep)))))) (M ep (A (C (-60)) (M ep (A (C (-200)) (M ep (A (C (-40)) (M (C (-10)) ep))))))))) (M en (A (A (A (C 60) (M em (A (A (C 140) (M (C 150) ep)) (M em (A (A (C 150) (M em (A (A (C (-20)) (M (C (-90)) em)) (M (C 210) ep)))) (M ep (A (C 210) (M (C (-90)) ep)))))))) (M en (A (M em (A (A (C (-20)) (M (C 60) (P ep 2))) (M em (A (M (C (-60)) ep) (M (C 20) em))))) (M ep (A (C 60) (M (C 60) ep)))))) (M ep (A (C 150) (M (C 90) ep)))))) (M ep (A (C (-20)) (M ep (A (C (-50)) (M ep (A (C (-40)) (M (C (-10)) ep)))))))))) (M ep (A (C (-200)) (M ep (A (C (-245)) (M ep (A (C (-130)) (M (C (-25)) ep))))))))))
  have hc : ∀ i, 0 ≤ ctx.get i := by
    intro i
    change (0:ℝ) ≤ Bool.rec v (Bool.rec h r (Nat.ble 2 i)) (Nat.ble 1 i)
    cases Nat.ble 1 i <;> cases Nat.ble 2 i <;> assumption
  have he : Poly.rec (fun k => decide (0 ≤ k))
      (fun k _ _ ih => (decide (0 ≤ k)) && ih) e.toPoly = true := by decide +kernel
  have ht := PutGrind.grind_expr_nonneg ctx hc e he
  let n : ℝ := v+h+r+2
  let m : ℝ := v+1
  let p : ℝ := v+h+1
  exact ht

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_scaled_111_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (scaled11 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+r+2)*(1 + (v+h+1)))+(1 + (v+h+1))*u) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  apply eval_nonneg _ _ _ _ _ _ _ hu hU hw hW
  intro i j
  fin_cases i <;> fin_cases j
  · exact b111_00_nonneg v h r hv hh hr
  · exact b111_01_nonneg v h r hv hh hr
  · exact b111_02_nonneg v h r hv hh hr
  · exact b111_03_nonneg v h r hv hh hr
  · exact b111_10_nonneg v h r hv hh hr
  · exact b111_11_nonneg v h r hv hh hr
  · exact b111_12_nonneg v h r hv hh hr
  · exact b111_13_nonneg v h r hv hh hr
  · exact b111_20_nonneg v h r hv hh hr
  · exact b111_21_nonneg v h r hv hh hr
  · exact b111_22_nonneg v h r hv hh hr
  · exact b111_23_nonneg v h r hv hh hr

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
noncomputable def eval_111_nonneg (v h r u w : ℝ) (hv : 0 ≤ v) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (hu : 0 ≤ u) (hU : u ≤ 1) (hw : 0 ≤ w) (hW : w ≤ 1) :
    0 ≤ eval (coeff11 (v+h+r+2) (v+1) (v+h+1))
      (((1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))*u) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w) := by
  have hn : v+h+r+2≠0 := by positivity
  have hM : 1+(v+h+r+2)≠0 := by positivity
  rw [eval_scale _ _ _ (coeff_scale11 _ _ _)]
  have he : ((v+h+r+2)*((v+h+r+2)+1))*(((1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))+((1/((v+h+r+2))^(1:ℕ))*(1/((1 + (v+h+r+2)))^(1:ℕ))*(1 + (v+h+1)))*u)=((v+h+r+2)*(1 + (v+h+1)))+(1 + (v+h+1))*u := by
    field_simp [hn,hM]
    <;> ring
  rw [he]
  exact eval_scaled_111_nonneg v h r u w hv hh hr hu hU hw hW

end PutBernstein


namespace PowerSumPutGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma coeff_identity00 (N m p a T : ℝ) (hN : N≠0) (hM : N+1≠0) (hp : p+1≠0) :
    6*(p+1)*N^2*(N+1)^2*largeExpr N m p (m-1) a T false=
      PutBernstein.eval (PutBernstein.coeff00 N m p) a T := by
  simp only [largeExpr,fullPrefix,tailPrefix,boundaryPrefix,R1,R2,D1,D2,S1,S2,S3,S4,
    PutBernstein.eval,PutBernstein.quadratic,PutBernstein.cubic,PutBernstein.coeff00, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  field_simp [hN,hM,hp]
  <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma coeff_identity01 (N m p a T : ℝ) (hN : N≠0) (hM : N+1≠0) (hp : p+1≠0) :
    6*(p+1)*N^2*(N+1)^2*largeExpr N m p (m) a T false=
      PutBernstein.eval (PutBernstein.coeff01 N m p) a T := by
  simp only [largeExpr,fullPrefix,tailPrefix,boundaryPrefix,R1,R2,D1,D2,S1,S2,S3,S4,
    PutBernstein.eval,PutBernstein.quadratic,PutBernstein.cubic,PutBernstein.coeff01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  field_simp [hN,hM,hp]
  <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma coeff_identity10 (N m p a T : ℝ) (hN : N≠0) (hM : N+1≠0) (hp : p+1≠0) :
    6*(p+1)*N^2*(N+1)^2*largeExpr N m p (m-1) a T true=
      PutBernstein.eval (PutBernstein.coeff10 N m p) a T := by
  simp only [largeExpr,fullPrefix,tailPrefix,boundaryPrefix,R1,R2,D1,D2,S1,S2,S3,S4,
    PutBernstein.eval,PutBernstein.quadratic,PutBernstein.cubic,PutBernstein.coeff10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  field_simp [hN,hM,hp]
  <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma coeff_identity11 (N m p a T : ℝ) (hN : N≠0) (hM : N+1≠0) (hp : p+1≠0) :
    6*(p+1)*N^2*(N+1)^2*largeExpr N m p (m) a T true=
      PutBernstein.eval (PutBernstein.coeff11 N m p) a T := by
  simp only [largeExpr,fullPrefix,tailPrefix,boundaryPrefix,R1,R2,D1,D2,S1,S2,S3,S4,
    PutBernstein.eval,PutBernstein.quadratic,PutBernstein.cubic,PutBernstein.coeff11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true]
  field_simp [hN,hM,hp]
  <;> ring

end PowerSumPutGlobal
namespace PowerSumPutGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma interval_parameter (l d a : ℝ) (hd : 0<d) (hl : l≤a) (hu : a≤l+d) :
    ∃ u : ℝ, 0≤u ∧ u≤1 ∧ l+d*u=a := by
  refine ⟨(a-l)/d,div_nonneg (by linarith) hd.le,?_,?_⟩
  · exact (div_le_one hd).mpr (by linarith)
  · field_simp
    <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr00_nonneg (N m p a T : ℝ) (hN : 0<N) (hp : 0≤p)
    (he : 0≤PutBernstein.eval (PutBernstein.coeff00 N m p) a T) :
    0≤largeExpr N m p (m-1) a T false := by
  have hM : 0<N+1 := by linarith
  have hp1 : 0<p+1 := by linarith
  have hh := coeff_identity00 N m p a T (ne_of_gt hN) (ne_of_gt hM) (ne_of_gt hp1)
  have hfac : 0<6*(p+1)*N^2*(N+1)^2 := by positivity
  rw [←hh] at he
  exact (mul_nonneg_iff_of_pos_left hfac).mp he

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr01_nonneg (N m p a T : ℝ) (hN : 0<N) (hp : 0≤p)
    (he : 0≤PutBernstein.eval (PutBernstein.coeff01 N m p) a T) :
    0≤largeExpr N m p (m) a T false := by
  have hM : 0<N+1 := by linarith
  have hp1 : 0<p+1 := by linarith
  have hh := coeff_identity01 N m p a T (ne_of_gt hN) (ne_of_gt hM) (ne_of_gt hp1)
  have hfac : 0<6*(p+1)*N^2*(N+1)^2 := by positivity
  rw [←hh] at he
  exact (mul_nonneg_iff_of_pos_left hfac).mp he

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr10_nonneg (N m p a T : ℝ) (hN : 0<N) (hp : 0≤p)
    (he : 0≤PutBernstein.eval (PutBernstein.coeff10 N m p) a T) :
    0≤largeExpr N m p (m-1) a T true := by
  have hM : 0<N+1 := by linarith
  have hp1 : 0<p+1 := by linarith
  have hh := coeff_identity10 N m p a T (ne_of_gt hN) (ne_of_gt hM) (ne_of_gt hp1)
  have hfac : 0<6*(p+1)*N^2*(N+1)^2 := by positivity
  rw [←hh] at he
  exact (mul_nonneg_iff_of_pos_left hfac).mp he

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr11_nonneg (N m p a T : ℝ) (hN : 0<N) (hp : 0≤p)
    (he : 0≤PutBernstein.eval (PutBernstein.coeff11 N m p) a T) :
    0≤largeExpr N m p (m) a T true := by
  have hM : 0<N+1 := by linarith
  have hp1 : 0<p+1 := by linarith
  have hh := coeff_identity11 N m p a T (ne_of_gt hN) (ne_of_gt hM) (ne_of_gt hp1)
  have hfac : 0<6*(p+1)*N^2*(N+1)^2 := by positivity
  rw [←hh] at he
  exact (mul_nonneg_iff_of_pos_left hfac).mp he
end PowerSumPutGlobal
namespace PutBernstein

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_000 (hcert : ∀ (v h r u w : ℝ) (hv : 0≤v) (hh : 0≤h) (hr : 0≤r)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1),
    0≤eval (coeff00 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1/((v+h+r+2))^1))+((1/((v+h+r+2))^1)*(1/((1 + (v+h+r+2)))^1)*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u) (((v+1)*(v+h+r+2))+(v+1)*w))
    (N m p u w : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1) :
    0≤eval (coeff00 N m p) ((p/N)+((N-p)/(N*(N+1)))*u) ((m*N)+(m)*w) := by
  have h := hcert (m-1) (p-m) (N-p-1) u w (by linarith) (by linarith) (by linarith) hu hU hw hW
  have heN : (m-1)+(p-m)+(N-p-1)+2=N := by ring
  have hem : (m-1)+1=m := by ring
  have hep : (m-1)+(p-m)+1=p := by ring
  rw [heN,hem,hep] at h
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  convert h using 1 <;> congr 1 <;> field_simp [hN, hM, show 1+N≠0 by linarith] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_010 (hcert : ∀ (v h r u w : ℝ) (hv : 0≤v) (hh : 0≤h) (hr : 0≤r)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1),
    0≤eval (coeff01 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1/((v+h+r+2))^1))+((1/((v+h+r+2))^1)*(1/((1 + (v+h+r+2)))^1)*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u) (((v+1)*(1 + (v+h+r+2)))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w))
    (N m p u w : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1) :
    0≤eval (coeff01 N m p) ((p/N)+((N-p)/(N*(N+1)))*u) ((m*(N+1))+((N-m)/2)*w) := by
  have h := hcert (m-1) (p-m) (N-p-1) u w (by linarith) (by linarith) (by linarith) hu hU hw hW
  have heN : (m-1)+(p-m)+(N-p-1)+2=N := by ring
  have hem : (m-1)+1=m := by ring
  have hep : (m-1)+(p-m)+1=p := by ring
  rw [heN,hem,hep] at h
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  convert h using 1 <;> congr 1 <;> field_simp [hN, hM, show 1+N≠0 by linarith] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_011 (hcert : ∀ (v h r u w : ℝ) (hv : 0≤v) (hh : 0≤h) (hr : 0≤r)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1),
    0≤eval (coeff01 (v+h+r+2) (v+1) (v+h+1))
      (((v+h+1)*(1/((v+h+r+2))^1))+((1/((v+h+r+2))^1)*(1/((1 + (v+h+r+2)))^1)*((v+h+r+2) + ((-1:ℝ)*(v+h+1))))*u) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w))
    (N m p u w : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1) :
    0≤eval (coeff01 N m p) ((p/N)+((N-p)/(N*(N+1)))*u) ((m*(N+1)+(N-m)/2)+((N-m)/2)*w) := by
  have h := hcert (m-1) (p-m) (N-p-1) u w (by linarith) (by linarith) (by linarith) hu hU hw hW
  have heN : (m-1)+(p-m)+(N-p-1)+2=N := by ring
  have hem : (m-1)+1=m := by ring
  have hep : (m-1)+(p-m)+1=p := by ring
  rw [heN,hem,hep] at h
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  convert h using 1 <;> congr 1 <;> field_simp [hN, hM, show 1+N≠0 by linarith] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_100 (hcert : ∀ (v h r u w : ℝ) (hv : 0≤v) (hh : 0≤h) (hr : 0≤r)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1),
    0≤eval (coeff10 (v+h+r+2) (v+1) (v+h+1))
      (((1/((1 + (v+h+r+2)))^1)*(1 + (v+h+1)))+((1/((v+h+r+2))^1)*(1/((1 + (v+h+r+2)))^1)*(1 + (v+h+1)))*u) (((v+1)*(v+h+r+2))+(v+1)*w))
    (N m p u w : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1) :
    0≤eval (coeff10 N m p) (((p+1)/(N+1))+((p+1)/(N*(N+1)))*u) ((m*N)+(m)*w) := by
  have h := hcert (m-1) (p-m) (N-p-1) u w (by linarith) (by linarith) (by linarith) hu hU hw hW
  have heN : (m-1)+(p-m)+(N-p-1)+2=N := by ring
  have hem : (m-1)+1=m := by ring
  have hep : (m-1)+(p-m)+1=p := by ring
  rw [heN,hem,hep] at h
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  convert h using 1 <;> congr 1 <;> field_simp [hN, hM, show 1+N≠0 by linarith] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_110 (hcert : ∀ (v h r u w : ℝ) (hv : 0≤v) (hh : 0≤h) (hr : 0≤r)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1),
    0≤eval (coeff11 (v+h+r+2) (v+1) (v+h+1))
      (((1/((1 + (v+h+r+2)))^1)*(1 + (v+h+1)))+((1/((v+h+r+2))^1)*(1/((1 + (v+h+r+2)))^1)*(1 + (v+h+1)))*u) (((v+1)*(1 + (v+h+r+2)))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w))
    (N m p u w : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1) :
    0≤eval (coeff11 N m p) (((p+1)/(N+1))+((p+1)/(N*(N+1)))*u) ((m*(N+1))+((N-m)/2)*w) := by
  have h := hcert (m-1) (p-m) (N-p-1) u w (by linarith) (by linarith) (by linarith) hu hU hw hW
  have heN : (m-1)+(p-m)+(N-p-1)+2=N := by ring
  have hem : (m-1)+1=m := by ring
  have hep : (m-1)+(p-m)+1=p := by ring
  rw [heN,hem,hep] at h
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  convert h using 1 <;> congr 1 <;> field_simp [hN, hM, show 1+N≠0 by linarith] <;> ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma normalized_111 (hcert : ∀ (v h r u w : ℝ) (hv : 0≤v) (hh : 0≤h) (hr : 0≤r)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1),
    0≤eval (coeff11 (v+h+r+2) (v+1) (v+h+1))
      (((1/((1 + (v+h+r+2)))^1)*(1 + (v+h+1)))+((1/((v+h+r+2))^1)*(1/((1 + (v+h+r+2)))^1)*(1 + (v+h+1)))*u) ((((1:ℝ)/2*(v+h+r+2)) + (((-1:ℝ)/2*(v+1)) + ((v+1)*(1 + (v+h+r+2)))))+(((1:ℝ)/2*(v+h+r+2)) + ((-1:ℝ)/2*(v+1)))*w))
    (N m p u w : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (hu : 0≤u) (hU : u≤1) (hw : 0≤w) (hW : w≤1) :
    0≤eval (coeff11 N m p) (((p+1)/(N+1))+((p+1)/(N*(N+1)))*u) ((m*(N+1)+(N-m)/2)+((N-m)/2)*w) := by
  have h := hcert (m-1) (p-m) (N-p-1) u w (by linarith) (by linarith) (by linarith) hu hU hw hW
  have heN : (m-1)+(p-m)+(N-p-1)+2=N := by ring
  have hem : (m-1)+1=m := by ring
  have hep : (m-1)+(p-m)+1=p := by ring
  rw [heN,hem,hep] at h
  have hN : N≠0 := by linarith
  have hM : N+1≠0 := by linarith
  convert h using 1 <;> congr 1 <;> field_simp [hN, hM, show 1+N≠0 by linarith] <;> ring
end PutBernstein
namespace PowerSumPutGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma eval_nonneg_on_rectangle (C : Fin 3 → Fin 4 → ℝ) (a0 da t0 dt a T : ℝ)
    (hda : 0<da) (hdt : 0<dt) (ha0 : a0≤a) (ha1 : a≤a0+da)
    (hT0 : t0≤T) (hT1 : T≤t0+dt)
    (hc : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval C (a0+da*u) (t0+dt*w)) :
    0≤PutBernstein.eval C a T := by
  obtain ⟨u,hu,hU,ha⟩ := interval_parameter a0 da a hda ha0 ha1
  obtain ⟨w,hw,hW,hT⟩ := interval_parameter t0 dt T hdt hT0 hT1
  simpa only [ha,hT] using hc u w hu hU hw hW
end PowerSumPutGlobal
namespace PowerSumPutGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr00_cell (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : p/N≤a) (ha1 : a≤(p+1)/(N+1)) (hT0 : m*N≤T) (hT1 : T≤(N+1)*m)
    (hc0 : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval (PutBernstein.coeff00 N m p) ((p/N)+((N-p)/(N*(N+1)))*u) ((m*N)+(m)*w))
     :
    0≤largeExpr N m p (m-1) a T false := by
  have hN : 0<N := by linarith
  have hM : 0<N+1 := by linarith
  have hp : 0≤p := by linarith
  have hda : 0<(N-p)/(N*(N+1)) := by apply div_pos <;> nlinarith
  have hdt : 0< m := by linarith
  have hea : (p+1)/(N+1)=(p/N)+((N-p)/(N*(N+1))) := by field_simp <;> ring
  have hea1 : a≤(p/N)+((N-p)/(N*(N+1))) := by rw [←hea]; exact ha1
  apply largeExpr00_nonneg N m p a T hN hp
  exact eval_nonneg_on_rectangle _ (p/N) ((N-p)/(N*(N+1))) (m*N) (m) a T hda hdt ha0 hea1 hT0
    (by nlinarith only [hT1]) hc0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr01_cell (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : p/N≤a) (ha1 : a≤(p+1)/(N+1)) (hT0 : m*(N+1)≤T) (hT1 : T≤N*(m+1))
    (hc0 : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval (PutBernstein.coeff01 N m p) ((p/N)+((N-p)/(N*(N+1)))*u) ((m*(N+1))+((N-m)/2)*w))
    (hc1 : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval (PutBernstein.coeff01 N m p) ((p/N)+((N-p)/(N*(N+1)))*u) (((m*(N+1))+((N-m)/2))+((N-m)/2)*w)) :
    0≤largeExpr N m p (m) a T false := by
  have hN : 0<N := by linarith
  have hM : 0<N+1 := by linarith
  have hp : 0≤p := by linarith
  have hda : 0<(N-p)/(N*(N+1)) := by apply div_pos <;> nlinarith
  have hdt : 0< (N-m)/2 := by linarith
  have hea : (p+1)/(N+1)=(p/N)+((N-p)/(N*(N+1))) := by field_simp <;> ring
  have hea1 : a≤(p/N)+((N-p)/(N*(N+1))) := by rw [←hea]; exact ha1
  apply largeExpr01_nonneg N m p a T hN hp
  by_cases hmid : T≤(m*(N+1))+((N-m)/2)
  · exact eval_nonneg_on_rectangle _ (p/N) ((N-p)/(N*(N+1))) (m*(N+1)) ((N-m)/2) a T hda hdt ha0 hea1 hT0 hmid hc0
  · exact eval_nonneg_on_rectangle _ (p/N) ((N-p)/(N*(N+1))) ((m*(N+1))+((N-m)/2)) ((N-m)/2) a T hda hdt ha0 hea1
      (by linarith) (by nlinarith only [hT1]) hc1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr10_cell (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : (p+1)/(N+1)≤a) (ha1 : a≤(p+1)/N) (hT0 : m*N≤T) (hT1 : T≤(N+1)*m)
    (hc0 : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval (PutBernstein.coeff10 N m p) (((p+1)/(N+1))+((p+1)/(N*(N+1)))*u) ((m*N)+(m)*w))
     :
    0≤largeExpr N m p (m-1) a T true := by
  have hN : 0<N := by linarith
  have hM : 0<N+1 := by linarith
  have hp : 0≤p := by linarith
  have hda : 0<(p+1)/(N*(N+1)) := by apply div_pos <;> nlinarith
  have hdt : 0< m := by linarith
  have hea : (p+1)/N=((p+1)/(N+1))+((p+1)/(N*(N+1))) := by field_simp <;> ring
  have hea1 : a≤((p+1)/(N+1))+((p+1)/(N*(N+1))) := by rw [←hea]; exact ha1
  apply largeExpr10_nonneg N m p a T hN hp
  exact eval_nonneg_on_rectangle _ ((p+1)/(N+1)) ((p+1)/(N*(N+1))) (m*N) (m) a T hda hdt ha0 hea1 hT0
    (by nlinarith only [hT1]) hc0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr11_cell (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : (p+1)/(N+1)≤a) (ha1 : a≤(p+1)/N) (hT0 : m*(N+1)≤T) (hT1 : T≤N*(m+1))
    (hc0 : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval (PutBernstein.coeff11 N m p) (((p+1)/(N+1))+((p+1)/(N*(N+1)))*u) ((m*(N+1))+((N-m)/2)*w))
    (hc1 : ∀ u w : ℝ, 0≤u → u≤1 → 0≤w → w≤1 →
      0≤PutBernstein.eval (PutBernstein.coeff11 N m p) (((p+1)/(N+1))+((p+1)/(N*(N+1)))*u) (((m*(N+1))+((N-m)/2))+((N-m)/2)*w)) :
    0≤largeExpr N m p (m) a T true := by
  have hN : 0<N := by linarith
  have hM : 0<N+1 := by linarith
  have hp : 0≤p := by linarith
  have hda : 0<(p+1)/(N*(N+1)) := by apply div_pos <;> nlinarith
  have hdt : 0< (N-m)/2 := by linarith
  have hea : (p+1)/N=((p+1)/(N+1))+((p+1)/(N*(N+1))) := by field_simp <;> ring
  have hea1 : a≤((p+1)/(N+1))+((p+1)/(N*(N+1))) := by rw [←hea]; exact ha1
  apply largeExpr11_nonneg N m p a T hN hp
  by_cases hmid : T≤(m*(N+1))+((N-m)/2)
  · exact eval_nonneg_on_rectangle _ ((p+1)/(N+1)) ((p+1)/(N*(N+1))) (m*(N+1)) ((N-m)/2) a T hda hdt ha0 hea1 hT0 hmid hc0
  · exact eval_nonneg_on_rectangle _ ((p+1)/(N+1)) ((p+1)/(N*(N+1))) ((m*(N+1))+((N-m)/2)) ((N-m)/2) a T hda hdt ha0 hea1
      (by linarith) (by nlinarith only [hT1]) hc1
end PowerSumPutGlobal
namespace PowerSumPutGlobal
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr_nat_of_cells
    (h00 : ∀ N m p a T : ℝ, 1≤ m → m≤p → p+1≤N → p/N≤a → a≤(p+1)/(N+1) →
      m*N≤T → T≤(N+1)*m → 0≤largeExpr N m p (m-1) a T false)
    (h01 : ∀ N m p a T : ℝ, 1≤ m → m≤p → p+1≤N → p/N≤a → a≤(p+1)/(N+1) →
      m*(N+1)≤T → T≤N*(m+1) → 0≤largeExpr N m p m a T false)
    (h10 : ∀ N m p a T : ℝ, 1≤ m → m≤p → p+1≤N → (p+1)/(N+1)≤a → a≤(p+1)/N →
      m*N≤T → T≤(N+1)*m → 0≤largeExpr N m p (m-1) a T true)
    (h11 : ∀ N m p a T : ℝ, 1≤ m → m≤p → p+1≤N → (p+1)/(N+1)≤a → a≤(p+1)/N →
      m*(N+1)≤T → T≤N*(m+1) → 0≤largeExpr N m p m a T true)
    (n m p q ell : ℕ) (hn : 1≤n) (hm : 1≤ m) (hmp : m≤p) (hp : p≤n-1) (hq : q≤n)
    (hqp : q=p ∨ q=p+1) (hell : ell=m-1 ∨ ell=m)
    (a T : ℝ) (ha0 : 0≤a) (ha1 : a≤1)
    (hl : (p:ℝ)/n≤a) (hu : a≤((p:ℝ)+1)/n)
    (hql : (q:ℝ)/((n:ℝ)+1)≤a) (hqu : a≤((q:ℝ)+1)/((n:ℝ)+1))
    (hTm : (n:ℝ)*m≤T) (hTm1 : T≤(n:ℝ)*((m:ℝ)+1))
    (hTell : ((n:ℝ)+1)*ell≤T) (hTell1 : T≤((n:ℝ)+1)*((ell:ℝ)+1)) :
    0≤largeExpr n m p ell a T (decide (q=p+1)) := by
  have hmR : (1:ℝ)≤ m := by exact_mod_cast hm
  have hmpR : (m:ℝ)≤p := by exact_mod_cast hmp
  have hpR : (p:ℝ)+1≤n := by exact_mod_cast (show p+1≤n by omega)
  have hcast : ((m-1:ℕ):ℝ)=(m:ℝ)-1 := by rw [Nat.cast_sub hm]; norm_num
  rcases hqp with hqp|hqp
  · subst q
    simp only [show p≠p+1 by omega,decide_false,Bool.false_eq_true,ite_false]
    rcases hell with hell|hell
    · subst ell
      rw [hcast]
      exact h00 n m p a T hmR hmpR hpR hl hqu (by nlinarith only [hTm])
        (by rw [hcast] at hTell1; nlinarith only [hTell1])
    · subst ell
      exact h01 n m p a T hmR hmpR hpR hl hqu (by nlinarith only [hTell]) hTm1
  · subst q
    simp only [decide_true]
    have hql' : ((p:ℝ)+1)/((n:ℝ)+1)≤a := by simpa only [Nat.cast_add,Nat.cast_one] using hql
    rcases hell with hell|hell
    · subst ell
      rw [hcast]
      exact h10 n m p a T hmR hmpR hpR hql' hu (by nlinarith only [hTm])
        (by rw [hcast] at hTell1; nlinarith only [hTell1])
    · subst ell
      exact h11 n m p a T hmR hmpR hpR hql' hu (by nlinarith only [hTell]) hTm1
end PowerSumPutGlobal
namespace PowerSumPutGlobal

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr00_verified (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : p/N≤a) (ha1 : a≤(p+1)/(N+1)) (hT0 : m*N≤T) (hT1 : T≤(N+1)*m) :
    0≤largeExpr N m p (m-1) a T false := by
  apply largeExpr00_cell N m p a T hm hmp hpN ha0 ha1 hT0 hT1
  · intro u w hu hU hw hW
    exact PutBernstein.normalized_000 PutBernstein.eval_000_nonneg N m p u w hm hmp hpN hu hU hw hW

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr01_verified (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : p/N≤a) (ha1 : a≤(p+1)/(N+1)) (hT0 : m*(N+1)≤T) (hT1 : T≤N*(m+1)) :
    0≤largeExpr N m p (m) a T false := by
  apply largeExpr01_cell N m p a T hm hmp hpN ha0 ha1 hT0 hT1
  · intro u w hu hU hw hW
    exact PutBernstein.normalized_010 PutBernstein.eval_010_nonneg N m p u w hm hmp hpN hu hU hw hW
  · intro u w hu hU hw hW
    exact PutBernstein.normalized_011 PutBernstein.eval_011_nonneg N m p u w hm hmp hpN hu hU hw hW

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr10_verified (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : (p+1)/(N+1)≤a) (ha1 : a≤(p+1)/N) (hT0 : m*N≤T) (hT1 : T≤(N+1)*m) :
    0≤largeExpr N m p (m-1) a T true := by
  apply largeExpr10_cell N m p a T hm hmp hpN ha0 ha1 hT0 hT1
  · intro u w hu hU hw hW
    exact PutBernstein.normalized_100 PutBernstein.eval_100_nonneg N m p u w hm hmp hpN hu hU hw hW

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma largeExpr11_verified (N m p a T : ℝ) (hm : 1≤ m) (hmp : m≤p) (hpN : p+1≤N)
    (ha0 : (p+1)/(N+1)≤a) (ha1 : a≤(p+1)/N) (hT0 : m*(N+1)≤T) (hT1 : T≤N*(m+1)) :
    0≤largeExpr N m p (m) a T true := by
  apply largeExpr11_cell N m p a T hm hmp hpN ha0 ha1 hT0 hT1
  · intro u w hu hU hw hW
    exact PutBernstein.normalized_110 PutBernstein.eval_110_nonneg N m p u w hm hmp hpN hu hU hw hW
  · intro u w hu hU hw hW
    exact PutBernstein.normalized_111 PutBernstein.eval_111_nonneg N m p u w hm hmp hpN hu hU hw hW
end PowerSumPutGlobal
namespace PowerSumPutAssembly

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma productPut_nonneg (N : ℕ) (hN : 1≤N) (a : ℝ) (ha : a∈Set.Icc 0 1)
    (T : ℝ) (hT : T∈Set.Icc 1 ((N:ℝ)*((N:ℝ)+1))) : 0≤productPut N a T := by
  apply productPut_nonneg_of_large _ N hN a ha T hT
  exact PowerSumPutGlobal.largeExpr_nat_of_cells
    PowerSumPutGlobal.largeExpr00_verified PowerSumPutGlobal.largeExpr01_verified
    PowerSumPutGlobal.largeExpr10_verified PowerSumPutGlobal.largeExpr11_verified

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
lemma exp_gap_moment_le_one (n : ℕ) (hn : 1≤n) (x : ℝ) (hx : x≤1) :
    let w := fun k : ℕ => Real.exp (x*(Real.log k-Real.log ((n:ℝ)+1)))
    let g := fun k : ℕ => Real.log ((n:ℝ)+1)-Real.log k
    let S := ∑ k∈Finset.Icc 1 n,w k
    0≤(1+2*S)*(∑ k∈Finset.Icc 1 n,w k*g k)^2-
      S*(1+S)*(∑ k∈Finset.Icc 1 n,w k*g k^2) :=
  exp_gap_moment_of_puts n hn x hx productPut_nonneg
end PowerSumPutAssembly

theorem OMA.solution : OMA.R_mo_107534_R2.H1 := by
  intro n hn x hx0 hx1
  exact PowerSumPutAssembly.exp_gap_moment_le_one n (by omega) x hx1


