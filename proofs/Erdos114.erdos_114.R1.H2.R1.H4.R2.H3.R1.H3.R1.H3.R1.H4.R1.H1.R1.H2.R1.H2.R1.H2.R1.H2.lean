import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib


noncomputable section
namespace EHP
open Polynomial Complex Finset Metric Set
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def IsCentered (p : ℂ[X]) : Prop := p.coeff (p.natDegree-1)=0
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def imaginaryPart (p : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp ⟨p.toFinsupp.coeff.mapRange Complex.im (by simp)⟩

@[simp] theorem imaginaryPart_coeff (p : ℂ[X]) (j : ℕ) :
    (imaginaryPart p).coeff j = (p.coeff j).im := rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_natDegree_le (p : ℂ[X]) :
    (imaginaryPart p).natDegree  ≤  p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [coeff_eq_zero_of_natDegree_lt hj]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem imaginaryPart_eval (p : ℂ[X]) (x : ℝ) :
    (imaginaryPart p).eval x = (p.eval (x : ℂ)).im := by
  rw [eval_eq_sum_range' ((imaginaryPart_natDegree_le p).trans_lt (Nat.lt_succ_self _)),
    eval_eq_sum_range]
  simp only [imaginaryPart_coeff, Complex.im_sum, ← Complex.ofReal_pow,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realSlice (p : ℂ[X]) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (p.comp (C u * X + C (u * (h : ℂ) * Complex.I)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_eval (p : ℂ[X]) (u : ℂ) (h x : ℝ) :
    (realSlice p u h).eval x = (p.eval (u * ((x : ℂ) + (h : ℂ) * Complex.I))).im := by
  rw [realSlice, imaginaryPart_eval, eval_comp]
  congr 2
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realSlice_natDegree_le (p : ℂ[X]) (u : ℂ) (h : ℝ) :
    (realSlice p u h).natDegree  ≤  p.natDegree := by
  refine (imaginaryPart_natDegree_le _).trans (natDegree_comp_le.trans ?_)
  have hl : (C u * X + C (u * (h : ℂ) * Complex.I)).natDegree  ≤  1 :=
    natDegree_linear_le
  simpa using Nat.mul_le_mul_left p.natDegree hl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def rotatedHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) : ℂ[X] :=
  C ((p.natDegree.choose d : ℂ)⁻¹) * hasseDeriv d (p.comp (C u * X))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def realHasseSlice (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) : ℝ[X] :=
  imaginaryPart (taylor ((h:ℂ)*I) (rotatedHasseSlice p d u))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    (rotatedHasseSlice p d u).coeff j =
      ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) * p.coeff (j+d) * u^(j+d) := by
  simp only [rotatedHasseSlice,coeff_C_mul,hasseDeriv_coeff,comp_C_mul_X_coeff]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem rotatedHasseSlice_natDegree_le (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    (rotatedHasseSlice p d u).natDegree  ≤  p.natDegree-d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d)]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_coeff_sum (p : ℂ[X]) (d : ℕ) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree  ≤  j+M+d) :
    (realHasseSlice p d u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j:ℂ)*(rotatedHasseSlice p d u).coeff (l+j)) *
        ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedHasseSlice p d u) j
  have hrot := rotatedHasseSlice_natDegree_le p d u
  rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedHasseSlice p d u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem source_rotation_pow (θ : ℝ) (n : ℕ) :
    exp ((θ:ℂ)*I)^n = exp (((n:ℝ)*θ:ℝ)*I) := by
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_absolute_sine_phase (z : ℂ) :
    ∃ γ ∈ Set.Icc (0:ℝ) Real.pi, ∀ θ : ℝ,
      |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+γ)| := by
  have eqn (θ : ℝ) : |(z*Complex.exp ((θ:ℂ)*I)).im| = ‖z‖*|Real.sin (θ+z.arg)| := by
    have he : z*Complex.exp ((θ:ℂ)*I) =
        (‖z‖:ℂ)*Complex.exp (((θ+z.arg:ℝ):ℂ)*I) := by
      conv_lhs => lhs; rw [←Complex.norm_mul_exp_arg_mul_I z]
      rw [Complex.ofReal_add,add_mul,Complex.exp_add]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.exp_ofReal_mul_I_im,abs_mul,abs_of_nonneg (norm_nonneg _)]
  by_cases hs : 0  ≤  z.arg
  · exact ⟨z.arg, ⟨hs,Complex.arg_le_pi z⟩, eqn⟩
  · refine ⟨z.arg+Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z], by linarith⟩, ?_⟩
    intro θ
    rw [eqn, ←add_assoc θ, Real.sin_add_pi, abs_neg]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem exists_closed_strip_cell (N : ℕ) (hN : 0 < N) (a x : ℝ) (hx : 0  ≤  x)
    (ht : x  ≤  (N:ℝ)*a) :
    ∃ i < N, (i:ℝ)*a  ≤  x ∧ x  ≤  (i+1:ℕ)*a := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : (n:ℝ)*a  ≤  x
    · exact ⟨n, Nat.lt_succ_self _, hn, ht⟩
    · have hn0 : 0 < n := by
        apply Nat.pos_of_ne_zero
        intro hz
        exact hn (by simpa only [hz,Nat.cast_zero,zero_mul] using hx)
      obtain ⟨i,hi,hh⟩ := ih hn0 (le_of_not_ge hn)
      exact ⟨i, Nat.lt_succ_of_lt hi, hh⟩


end EHP

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripAngleMargin (N start width : ℕ) : ℕ :=
  min (start % N) (N - start % N - width)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSineLower (N d : ℕ) : ℚ :=
  let t := (d:ℚ)/N
  max (2*t) (3*t-(3*t)^3/6)

end EHP.Certificates

namespace EHP.Certificates



set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_nonneg (N d : ℕ) : 0  ≤  stripSineLower N d :=
  (by positivity : 0  ≤  2*((d:ℚ)/N)).trans (le_max_left ..)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem sine_margin {x t : ℝ} (ht : 0  ≤  t)
    (hlo : Real.pi*t  ≤  x) (hhi : x  ≤  Real.pi-Real.pi*t) :
    max (2*t) (3*t-(3*t)^3/6)  ≤  |Real.sin x| := by
  let y := min x (Real.pi-x)
  have hmin : Real.pi*t  ≤  y := le_min hlo (by linarith)
  have hy0 : 0  ≤  y := (mul_nonneg Real.pi_pos.le ht).trans hmin
  have hyπ : y  ≤  Real.pi/2 := by
    rcases le_total x (Real.pi/2) with h|h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  have hsin : Real.sin y = Real.sin x := by
    rcases le_total x (Real.pi-x) with h|h
    · simp only [y,min_eq_left h]
    · simp only [y,min_eq_right h,Real.sin_pi_sub]
  rw [←hsin, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith only [hyπ,Real.pi_pos]))]
  refine max_le ?_ ?_
  · apply le_trans _ (Real.mul_le_sin hy0 hyπ)
    have := mul_le_mul_of_nonneg_left hmin (by positivity : 0  ≤  2/Real.pi)
    convert this using 1 <;> field_simp <;> ring
  · have h3 : 3*t  ≤  y := (mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht).trans hmin
    exact (Real.sin_ge_sub_cube (mul_nonneg (by norm_num) ht)).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht,Real.pi_pos]) hyπ h3)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSineLower_le {N start width d : ℕ} (hN : 0 < N)
    (hd : d  ≤  stripAngleMargin N start width) (θ : ℝ)
    (hlo : start*(Real.pi/(N:ℝ))  ≤  θ)
    (hhi : θ  ≤  (start+width:ℕ)*(Real.pi/(N:ℝ))) :
    (stripSineLower N d : ℝ)  ≤  |Real.sin θ| := by
  by_cases hd0 : d=0
  · simp [hd0,stripSineLower, abs_nonneg]
  have hNat := Nat.mod_add_div start N
  have hr := Nat.mod_lt start hN
  have h₁ := hd.trans (min_le_left (start%N) (N-start%N-width))
  have h₂ := hd.trans (min_le_right (start%N) (N-start%N-width))
  have hsum : d + start%N + width  ≤  N := by omega
  have hlowNat : N*(start/N)+d  ≤  start := by omega
  have hhighNat : start+width+d  ≤  N*(start/N)+N := by omega
  let a := Real.pi/(N:ℝ)
  let k := start/N
  have ha : 0 < a := div_pos Real.pi_pos (by exact_mod_cast hN)
  have hNa : (N:ℝ)*a = Real.pi := by dsimp only [a]; field_simp
  have hk : (N*k:ℕ)*a = (k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have h₃ := mul_le_mul_of_nonneg_right (show ((N*k+d:ℕ):ℝ)  ≤  start by exact_mod_cast hlowNat) ha.le
  have h₄ := mul_le_mul_of_nonneg_right (show ((start+width+d:ℕ):ℝ)  ≤  (N*k+N:ℕ) by exact_mod_cast hhighNat) ha.le
  simp only [Nat.cast_add, add_mul, hk, hNa] at h₃ h₄
  change (start:ℝ)*a  ≤  θ at hlo
  change θ  ≤  (start+width:ℕ)*a at hhi
  push_cast at hhi
  have he : Real.pi*((d:ℝ)/N) = d*a := by dsimp only [a]; ring
  have h := sine_margin (x := θ-(k:ℝ)*Real.pi) (t := (d:ℝ)/N) (by positivity)
    (by rw [he]; linarith only [h₃,hlo]) (by rw [he]; linarith only [h₄,hhi])
  have hperiod : |Real.sin θ| = |Real.sin (θ-(k:ℝ)*Real.pi)| := by
    have hx := Real.sin_add_nat_mul_pi (θ-(k:ℝ)*Real.pi) k
    rw [sub_add_cancel] at hx
    rw [hx,abs_mul,abs_pow]; norm_num
  rw [hperiod]
  simpa only [stripSineLower,Rat.cast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_natCast] using h

end EHP.Certificates

namespace EHP.Certificates


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedBin (N P Q i start width : ℕ) : ℕ :=
  if (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N then
    1+(2*Q*stripAngleMargin N start width)/N else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def stripSignedUpper {K : Type*} [Field K] (Q bin : ℕ) (B b₀ b₁ X : K) : K :=
  if bin=0 then 2*B*b₁ else -(2*B*b₀*X*((bin-1:ℕ):K)/(Q:K))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem signed_sine_on_strip {N start width : ℕ} (hN : 0<N)
    (cover : start%N+width ≤ N) (t : ℝ)
    (hl : start*(Real.pi/N) ≤ t) (hr : t ≤ (start+width:ℕ)*(Real.pi/N)) :
    Real.sin t=(-1:ℝ)^((start/N)%2)*|Real.sin t| := by
  let k := start/N
  let a := Real.pi/(N:ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hNa : (N:ℝ)*a=Real.pi := by dsimp [a]; field_simp
  have hk : ((N*k:ℕ):ℝ)*a=(k:ℝ)*Real.pi := by push_cast; rw [←hNa]; ring
  have rem := Nat.mod_add_div start N
  have hlo : N*k ≤ start := by dsimp only [k]; omega
  have hhi : start+width ≤ N*k+N := by dsimp only [k]; omega
  have l := mul_le_mul_of_nonneg_right (show ((N*k:ℕ):ℝ) ≤ (start:ℝ) by exact_mod_cast hlo) ha
  have r := mul_le_mul_of_nonneg_right
    (show ((start+width:ℕ):ℝ) ≤ ((N*k+N:ℕ):ℝ) by exact_mod_cast hhi) ha
  change (start:ℝ)*a ≤ t at hl
  change t ≤ ((start+width:ℕ):ℝ)*a at hr
  rw [hk] at l
  have rkey : ((N*k+N:ℕ):ℝ)*a=(k:ℝ)*Real.pi+Real.pi := by rw [Nat.cast_add,add_mul,hk,hNa]
  rw [rkey] at r
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t-k*Real.pi by linarith only [hl,l])
    (show t-k*Real.pi ≤ Real.pi by linarith only [hr,r])
  have eqn := Real.sin_add_nat_mul_pi (t-(k:ℝ)*Real.pi) k
  rw [sub_add_cancel] at eqn
  have mag : |Real.sin t|=Real.sin (t-k*Real.pi) := by
    rw [eqn,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg nonneg]
  rw [mag,eqn,neg_one_pow_eq_pow_mod_two k]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedBin_le (N P Q i start width : ℕ) (hN : 0<N) :
    stripSignedBin N P Q i start width  ≤  Q+1 := by
  unfold stripSignedBin
  split_ifs
  · have h := Nat.mod_lt start hN
    have h₁ := min_le_left (start%N) (N-start%N-width)
    have h₂ := min_le_right (start%N) (N-start%N-width)
    have hmin : 2*stripAngleMargin N start width ≤ N := by
      unfold stripAngleMargin; omega
    have num : 2*Q*stripAngleMargin N start width ≤ Q*N := by
      calc _=Q*(2*stripAngleMargin N start width) := by ring
           _ ≤ _ := Nat.mul_le_mul_left Q hmin
    have hb := Nat.div_le_div_right (c:=N) num
    rw [Nat.mul_div_cancel _ hN] at hb
    omega
  · omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem stripSignedUpper_sound {N P Q i start width : ℕ} (hN : 0<N) (hP : 0<P) (hQ : 0<Q)
    (t v X B b₀ b b₁ : ℝ)
    (hl : (i:ℝ)*(Real.pi/P) ≤ t) (hr : t ≤ (i+1:ℕ)*(Real.pi/P))
    (vl : (start:ℝ)*(Real.pi/N) ≤ v) (vr : v ≤ (start+width:ℕ)*(Real.pi/N))
    (hX : 0 ≤ X) (hx : X ≤ |Real.sin t|) (hB : 0 ≤ B) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) :
    -(2*Real.sin t*(B*(b*Real.sin v)))  ≤ 
      stripSignedUpper Q (stripSignedBin N P Q i start width) B b₀ b₁ X := by
  have bpos := hb₀.trans hb
  have b₁pos := bpos.trans hb₁
  by_cases ok : (i/P)%2=(start/N)%2 ∧ start%N+width ≤ N
  · let M := stripAngleMargin N start width
    let J := 2*Q*M/N
    have nonnegSin := stripSineLower_le (start:=start) (width:=width) hN le_rfl v vl vr
    have l : 2*((M:ℚ)/N)  ≤  stripSineLower N M := le_max_left ..
    have lr : ((2*((M:ℚ)/N):ℚ):ℝ)  ≤  (stripSineLower N M:ℝ) := Rat.cast_le.mpr l
    push_cast at lr
    have l' : 2*((M:ℝ)/N)  ≤  |Real.sin v| := lr.trans nonnegSin
    have jj : J*N ≤ 2*Q*M := Nat.div_mul_le_self _ _
    have jy : (J:ℝ)/Q  ≤  2*((M:ℝ)/N) := by
      have jj' : (J:ℝ)*N ≤ 2*Q*M := by exact_mod_cast jj
      rw [div_le_iff₀ (by exact_mod_cast hQ : (0:ℝ)<Q)]
      field_simp [show (0:ℝ)<N by exact_mod_cast hN] at jj' ⊢
      linarith only [jj']
    have tphase := signed_sine_on_strip (start:=i) (width:=1) hP (by have := Nat.mod_lt i hP; omega) t hl hr
    have vphase := signed_sine_on_strip hN ok.2 v vl vr
    have product : Real.sin t*Real.sin v=|Real.sin t| * |Real.sin v| := by
      conv_lhs => rw [tphase,vphase,ok.1]
      calc _=((-1:ℝ)^((start/N)%2))^2*(|Real.sin t| * |Real.sin v|) := by ring
           _=_ := by rw [pow_right_comm]; norm_num
    have ordered : 2*B*b₀*X*((J:ℝ)/Q)  ≤  2*B*b*(|Real.sin t| * |Real.sin v|) := by
      rw [←mul_assoc]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*B)) hx hX
        (mul_nonneg (by positivity) bpos)) (jy.trans l') (by positivity) (by positivity)
    simp only [stripSignedBin,if_pos ok,stripSignedUpper,Nat.add_eq_zero_iff,
      Nat.one_ne_zero,false_and,if_false,Nat.add_sub_cancel_left] 
    change -(2*Real.sin t*(B*(b*Real.sin v)))  ≤  -(2*B*b₀*X*(J:ℝ)/Q)
    calc _ = -(2*B*b*(Real.sin t*Real.sin v)) := by ring
         _  ≤  _ := by rw [product,mul_div_assoc]; linarith only [ordered]
  · simp only [stripSignedBin,if_neg ok,stripSignedUpper,if_pos rfl]
    have absprod : |2*Real.sin t*(B*(b*Real.sin v))|  ≤  2*B*b₁ := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hB,abs_of_nonneg bpos,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have ht : |Real.sin t| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
      have hv : |Real.sin v| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin v,Real.sin_le_one v⟩
      calc _  ≤  2*1*(B*(b₁*1)) := by gcongr
           _ = _ := by ring
    exact (neg_le_abs _).trans absprod

end EHP.Certificates


noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem normalized_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    let P : ℝ[X] := ∏ i ∈ s, (1 - C (r i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = ∑ i ∈ s, r i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert i s hi ih =>
    dsimp only at ih ⊢
    rw [prod_insert hi, sum_insert hi]
    let P : ℝ[X] := ∏ j ∈ s, (1 - C (r j) * X)
    change P.coeff 0 = 1 ∧ P.coeff 1 ^ 2 - 2 * P.coeff 2 = _ at ih
    change ((1 - C (r i) * X) * P).coeff 0 = 1 ∧
      ((1 - C (r i) * X) * P).coeff 1 ^ 2 - 2 * ((1 - C (r i) * X) * P).coeff 2 = _
    simp only [sub_mul, one_mul, mul_assoc, coeff_sub, coeff_C_mul, coeff_X_mul_zero,
      coeff_X_mul, ih.1, mul_zero, sub_zero, mul_one, true_and]
    linarith only [ih.2]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem scaled_product_moment {ι : Type*} (s : Finset ι) (r : ι → ℝ)
    (q : ℝ[X]) (a : ℝ) (he : q = C a * ∏ i ∈ s, (1 - C (r i) * X)) :
    q.coeff 1 ^ 2 - 2 * a * q.coeff 2 = a ^ 2 * ∑ i ∈ s, r i ^ 2 := by
  have h := (normalized_product_moment s r).2
  rw [he, coeff_C_mul, coeff_C_mul, ← h]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem reverse_linear_product {ι : Type*} (s : Finset ι) (r : ι → ℝ) :
    (∏ i ∈ s, (X - C (r i))).reverse = ∏ i ∈ s, (1 - C (r i) * X) := by
  classical
  have h1 : (1 : ℝ[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ℝ)
  have hX : (X : ℝ[X]).reverse = 1 := by
    simpa only [one_mul] using ((reverse_mul_X (1 : ℝ[X])).trans h1)
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using h1
  | @insert i s hi ih =>
    simp only [prod_insert hi, reverse_mul_of_domain, ih]
    congr 1
    rw [sub_eq_add_neg, ← map_neg, reverse_add_C, hX, natDegree_X, pow_one, map_neg, neg_mul]
    rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem enumerate_split_real_roots (q : ℝ[X]) (hs : q.Splits) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots := by
  classical
  let L := q.roots.toList
  have hl : L.length = q.natDegree := by simp only [L, Multiset.length_toList, hs.natDegree_eq_card_roots]
  let r (i : Fin q.natDegree) := L.get (Fin.cast hl.symm i)
  have hlist : List.ofFn r = L := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp [r, List.get_eq_getElem]
  have hr : (List.ofFn r : Multiset ℝ) = q.roots := by rw [hlist]; exact Multiset.coe_toList _
  exact ⟨r,hr⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_real_root_factorization (q : ℝ[X]) (hs : q.Splits) (r : Fin q.natDegree → ℝ)
    (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q = C q.leadingCoeff * ∏ i, (X - C (r i)) := by
  have hfac := hs.eq_prod_roots
  rw [← hr] at hfac
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply] at hfac
  exact hfac

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem split_forward_sum_numerator (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (r : Fin q.natDegree → ℝ) (hr : (List.ofFn r : Multiset ℝ) = q.roots) :
    q.coeff (q.natDegree-1)^2 - 2*q.leadingCoeff*q.coeff (q.natDegree-2) =
      q.leadingCoeff^2 * ∑ i, r i^2 := by
  have hfac := split_real_root_factorization q hs r hr
  have hrq : q.reverse = C q.leadingCoeff * ∏ i, (1 - C (r i) * X) := by
    calc q.reverse = _ := congrArg Polynomial.reverse hfac
         _ = _ := by rw [reverse_mul_of_domain, reverse_C, reverse_linear_product]
  have h := scaled_product_moment univ r q.reverse q.leadingCoeff hrq
  rw [coeff_reverse, revAt_le (by omega : 1  ≤  q.natDegree),
    coeff_reverse, revAt_le hm] at h
  exact h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_centered_sum_nonneg (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree) :
    q.coeff (q.natDegree-1)^2  ≤  (q.natDegree:ℝ)*
      (q.coeff (q.natDegree-1)^2-2*q.leadingCoeff*q.coeff (q.natDegree-2)) := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have h₁ := hs.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  rw [nextCoeff_of_natDegree_pos (by omega),←hr] at h₁
  simp only [Multiset.sum_coe,List.sum_ofFn] at h₁
  rw [split_forward_sum_numerator q hs hm r hr,h₁]
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin q.natDegree => (1:ℝ)) r
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  calc
    _ = q.leadingCoeff^2 * (∑ i, r i)^2 := by ring
    _  ≤  q.leadingCoeff^2 * ((q.natDegree:ℝ) * ∑ i, r i^2) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_root_moments (q : ℝ[X]) (hs : q.Splits) (hm : 2  ≤  q.natDegree)
    (hzero : q.coeff 0  ≠  0) :
    ∃ r : Fin q.natDegree → ℝ, (List.ofFn r : Multiset ℝ) = q.roots ∧
      (∀ i, r i  ≠  0) ∧ q.coeff 0 = q.leadingCoeff * ∏ i, -r i ∧
      (∑ i, r i ^ 2) =
        (q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
          2 * q.coeff (q.natDegree - 2) / q.leadingCoeff ∧
      (∑ i, (r i)⁻¹ ^ 2) = (q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0 := by
  classical
  obtain ⟨r,hr⟩ := enumerate_split_real_roots q hs
  have hnz (i) : r i  ≠  0 := by
    intro h
    apply hzero
    have hmroot : r i ∈ q.roots := by
      rw [← hr]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    simpa only [IsRoot, coeff_zero_eq_eval_zero, h] using isRoot_of_mem_roots hmroot
  have hfac := split_real_root_factorization q hs r hr
  have hconst := hs.eval_eq_prod_roots 0
  rw [← hr, ← coeff_zero_eq_eval_zero] at hconst
  simp only [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn,
    Function.comp_apply, zero_sub] at hconst
  refine ⟨r, hr, hnz, hconst, ?_, ?_⟩
  · have h := split_forward_sum_numerator q hs hm r hr
    have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun hq => hzero (by simp [hq]))
    field_simp [hlc]
    linarith only [h]
  · have factor (i) : (X - C (r i) : ℝ[X]) = C (-r i) * (1 - C (r i)⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hnz i)]
      simp [sub_eq_add_neg, add_comm]
    have hq : q = C (q.coeff 0) * ∏ i, (1 - C (r i)⁻¹ * X) := by
      calc q = _ := hfac
           _ = _ := by simp_rw [factor]; rw [prod_mul_distrib, ← map_prod, hconst, map_mul, mul_assoc]
    have h := scaled_product_moment univ (fun i => (r i)⁻¹) q (q.coeff 0) hq
    calc
      _ = (q.coeff 1^2 - 2*q.coeff 0*q.coeff 2) / q.coeff 0^2 :=
        (eq_div_iff (pow_ne_zero _ hzero)).mpr (by linarith only [h])
      _ = _ := by field_simp [hzero]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_moment_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ) ^ 2  ≤ 
      ((q.coeff (q.natDegree - 1) / q.leadingCoeff) ^ 2 -
        2 * q.coeff (q.natDegree - 2) / q.leadingCoeff) *
      ((q.coeff 1 / q.coeff 0) ^ 2 - 2 * q.coeff 2 / q.coeff 0) := by
  obtain ⟨r, _, hnz, _, h₂, hneg⟩ := split_real_root_moments q hs hm hzero
  rw [← h₂, ← hneg]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i => (r i)⁻¹)
  simpa only [mul_inv_cancel₀ (hnz _), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem real_root_count_add_two_le_of_not_splits (q : ℝ[X]) (hs : ¬q.Splits) :
    q.roots.toFinset.card + 2  ≤  q.natDegree := by
  classical
  obtain ⟨g, he, hd, _⟩ := q.exists_prod_multiset_X_sub_C_mul
  have hg : 2  ≤  g.natDegree := by
    by_contra! hh
    apply hs
    rw [← he]
    apply Splits.mul _ (Splits.of_natDegree_le_one (by omega))
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  have := Multiset.toFinset_card_le q.roots
  omega

end EHP

noncomputable section

open Polynomial Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem inverse_moment_upper (q : ℝ[X]) {D A B : ℝ} (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) :
    (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0  ≤  (A/D)^2 + B/D := by
  have hzero := hD.trans_le hd
  have h1 : |q.coeff 1 / q.coeff 0|  ≤  A/D := by
    rw [abs_div]
    exact div_le_div₀ ((abs_nonneg _).trans ha) ha hD hd
  have h2 : -(2 * q.coeff 2 / q.coeff 0)  ≤  B/D := by
    apply (neg_le_abs _).trans
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
    exact div_le_div₀ ((mul_nonneg (by norm_num) (abs_nonneg _)).trans hb) hb hD hd
  have hp := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at hp
  linarith only [hp, h2]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_moment_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    (D A B T : ℝ) (hD : 0 < D) (hd : D  ≤  |q.coeff 0|)
    (ha : |q.coeff 1|  ≤  A) (hb : 2 * |q.coeff 2|  ≤  B) (hT : 0  ≤  T)
    (htop : (q.coeff (q.natDegree-1) / q.leadingCoeff)^2 -
      2 * q.coeff (q.natDegree-2) / q.leadingCoeff  ≤  T)
    (htest : T * (A^2 + D*B) < (q.natDegree : ℝ)^2 * D^2) : ¬q.Splits := by
  intro hs
  have hzero := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r, _, _, _, _, he⟩ := split_real_root_moments q hs hm hzero
  have hnn : 0  ≤  (q.coeff 1 / q.coeff 0)^2 - 2 * q.coeff 2 / q.coeff 0 := by
    rw [← he]
    positivity
  have h := (split_real_reciprocal_moment_bound q hs hm hzero).trans
    (mul_le_mul htop (inverse_moment_upper q hD hd ha hb) hnn hT)
  have heq : T * ((A/D)^2 + B/D) = T * (A^2 + D*B) / D^2 := by
    field_simp
  rw [heq] at h
  exact (not_lt_of_ge ((le_div_iff₀ (sq_pos_of_pos hD)).mp h)) htest


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_reciprocal_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.leadingCoeff / q.coeff 0)^2  ≤ 
      ((q.coeff 1 / q.coeff 0)^2 - 2*q.coeff 2 / q.coeff 0)^q.natDegree := by
  classical
  obtain ⟨r, _, hnz, hconst, _, hsecond⟩ := split_real_root_moments q hs hm hzero
  have hdeg : 0 < q.natDegree := by omega
  have hdeg' : (0:ℝ) < q.natDegree := by exact_mod_cast hdeg
  have hp : ∏ i, (r i)⁻¹ ^ 2 = (q.leadingCoeff / q.coeff 0)^2 := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hzero)).mpr
    calc (∏ i, (r i)⁻¹ ^ 2) * q.coeff 0^2 =
        q.leadingCoeff^2 * ((∏ i, (r i)⁻¹ ^ 2) * ∏ i, (-r i)^2) := by
          simp only [hconst, mul_pow, prod_pow]
          ring
      _ = _ := by
        rw [← prod_mul_distrib]
        simp only [neg_sq, ←mul_pow, inv_mul_cancel₀ (hnz _), one_pow, prod_const_one, mul_one]
  have h := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => (r i)⁻¹ ^ 2) (fun _ _ => zero_le_one) (by simpa using hdeg')
    (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) h q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hdeg.ne',
    div_pow] at hpow
  rw [← hp, ← hsecond, mul_comm]
  exact (le_div_iff₀ (pow_pos hdeg' _)).mp hpow

end EHP

noncomputable section

open Polynomial

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_reciprocal_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D A B : ℝ} (hX : 0  ≤  X) (hl : X  ≤  |q.leadingCoeff|) (hD : 0 < D)
    (hd : D  ≤  |q.coeff 0|) (ha : |q.coeff 1|  ≤  A) (hb : 2*|q.coeff 2|  ≤  B)
    (htest : (A^2/D+B)^q.natDegree <
      (q.natDegree : ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)) :
    ¬ q.Splits := by
  intro hs
  let s := |q.coeff 0|
  let v := (q.coeff 1/q.coeff 0)^2 - 2*q.coeff 2/q.coeff 0
  have hpos : 0 < s := hD.trans_le hd
  have hz := abs_pos.mp hpos
  have hprod := split_real_reciprocal_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at hprod
  obtain ⟨r, _, _, _, _, hv⟩ := split_real_root_moments q hs hm hz
  have hnn : 0  ≤  v := by dsimp [v]; rw [←hv]; positivity
  have hsquare : (q.coeff 0)^2 = s^2 := (sq_abs _).symm
  have hratio : (q.leadingCoeff/q.coeff 0)^2 * s^2 = |q.leadingCoeff|^2 := by
    rw [div_pow, ←hsquare, sq_abs, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
  have hmain : (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2)
         ≤  (s*v)^q.natDegree := by
    calc
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) *
          (s^(q.natDegree-2)*s^2) := by rw [←hratio]; ring
      _ = ((q.natDegree:ℝ)^q.natDegree * (q.leadingCoeff/q.coeff 0)^2) * s^q.natDegree := by
        rw [←pow_add, Nat.sub_add_cancel hm]
      _  ≤  _ := by rw [mul_pow, mul_comm (s^q.natDegree)]; gcongr
  have h1 : s*(q.coeff 1/q.coeff 0)^2 = |q.coeff 1|^2/s := by
    rw [div_pow, hsquare, sq_abs]
    field_simp [hpos.ne'] <;> simp only [s, sq_abs] <;> ring
  have h2 : s* (-(2*q.coeff 2/q.coeff 0))  ≤  2*|q.coeff 2| := by
    calc
      _  ≤  s*|2*q.coeff 2/q.coeff 0| := mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le
      _ = _ := by rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)  ≤  2)]
                  change s * (2*|q.coeff 2|/s) = _; field_simp
  have hbound : s*v  ≤  A^2/D+B := by
    dsimp only [v]
    rw [sub_eq_add_neg, mul_add, h1]
    exact add_le_add (div_le_div₀ (sq_nonneg A)
      (pow_le_pow_left₀ (abs_nonneg _) ha 2) hD hd) (h2.trans hb)
  have hex := pow_le_pow_left₀ (mul_nonneg hpos.le hnn) hbound q.natDegree
  have hlower : (q.natDegree:ℝ)^q.natDegree * X^2 * D^(q.natDegree-2)  ≤ 
      (q.natDegree:ℝ)^q.natDegree * |q.leadingCoeff|^2 * s^(q.natDegree-2) := by
    gcongr
  exact (not_lt_of_ge (hlower.trans (hmain.trans hex))) htest

end EHP

noncomputable section
open Polynomial Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem split_real_forward_product_bound (q : ℝ[X]) (hs : q.Splits)
    (hm : 2  ≤  q.natDegree) (hzero : q.coeff 0  ≠  0) :
    (q.natDegree : ℝ)^q.natDegree * (q.coeff 0 / q.leadingCoeff)^2  ≤ 
      ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
        2*q.coeff (q.natDegree-2)/q.leadingCoeff)^q.natDegree := by
  classical
  obtain ⟨r, _, _, hconst, hsums, _⟩ := split_real_root_moments q hs hm hzero
  have hm' : 0 < q.natDegree := by omega
  have hlc : q.leadingCoeff  ≠  0 := leadingCoeff_ne_zero.mpr (fun e => hzero (by simp [e]))
  have hp : (∏ i, r i ^ 2) = (q.coeff 0 / q.leadingCoeff)^2 := by
    rw [hconst, mul_div_cancel_left₀ _ hlc, ← prod_pow]
    simp only [neg_sq]
  have hg := Real.geom_mean_le_arith_mean univ (fun _ : Fin q.natDegree => (1:ℝ))
    (fun i => r i ^ 2) (fun _ _ => zero_le_one)
    (by simpa using (show (0:ℝ)<q.natDegree by exact_mod_cast hm')) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hg
  have hpow := pow_le_pow_left₀
    (Real.rpow_nonneg (prod_nonneg (fun _ _ => sq_nonneg _)) _) hg q.natDegree
  rw [Real.rpow_inv_natCast_pow (prod_nonneg (fun _ _ => sq_nonneg _)) hm'.ne',
    div_pow,hp,hsums] at hpow
  rw [mul_comm]
  exact (le_div_iff₀ (pow_pos (by exact_mod_cast hm' : (0:ℝ)<q.natDegree) _)).mp hpow


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem not_splits_of_forward_product_test (q : ℝ[X]) (hm : 2  ≤  q.natDegree)
    {X D T : ℝ} (hX : 0<X) (hx : X ≤ |q.leadingCoeff|) (hD : 0<D)
    (hd : D ≤ |q.coeff 0|)
    (htop : |q.leadingCoeff| * ((q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
      2*q.coeff (q.natDegree-2)/q.leadingCoeff)  ≤  T)
    (htest : T^q.natDegree < (q.natDegree:ℝ)^q.natDegree * X^(q.natDegree-2) * D^2) :
    ¬q.Splits := by
  intro hs
  let a := |q.leadingCoeff|
  let v := (q.coeff (q.natDegree-1)/q.leadingCoeff)^2 -
    2*q.coeff (q.natDegree-2)/q.leadingCoeff
  have ha : 0<a := hX.trans_le hx
  have hz := abs_pos.mp (hD.trans_le hd)
  obtain ⟨r,_,_,_,hr,_⟩ := split_real_root_moments q hs hm hz
  have hv : 0 ≤ v := by dsimp only [v]; rw [←hr]; positivity
  have he := split_real_forward_product_bound q hs hm hz
  change _  ≤  v^q.natDegree at he
  have hqa : q.leadingCoeff^2=a^2 := (sq_abs _).symm
  have hpow : a^(q.natDegree-2)*a^2=a^q.natDegree := by rw [←pow_add,Nat.sub_add_cancel hm]
  have hcancel : (q.coeff 0/q.leadingCoeff)^2 * a^2 = |q.coeff 0|^2 := by
    rw [div_pow,hqa,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),sq_abs]
  have hid : ((q.natDegree:ℝ)^q.natDegree*(q.coeff 0/q.leadingCoeff)^2) * a^q.natDegree =
      (q.natDegree:ℝ)^q.natDegree * a^(q.natDegree-2) * |q.coeff 0|^2 := by
    rw [←hpow,←hcancel]
    ring
  have hscl := mul_le_mul_of_nonneg_right he (pow_nonneg ha.le q.natDegree)
  rw [hid,←mul_pow,mul_comm v a] at hscl
  have hb := hscl.trans (pow_le_pow_left₀ (mul_nonneg ha.le hv) htop _)
  have hlow : (q.natDegree:ℝ)^q.natDegree*X^(q.natDegree-2)*D^2  ≤ 
      (q.natDegree:ℝ)^q.natDegree*a^(q.natDegree-2)*|q.coeff 0|^2 := by gcongr
  exact (not_lt_of_ge (hlow.trans hb)) htest

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_top (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ) :
    let q := realHasseSlice p d u h
    let E := u^(m+d)
    let G := rotatedHasseSlice p d u
    q.coeff m=E.im ∧ q.coeff (m-1)=(m:ℝ)*h*E.re ∧
      q.coeff (m-2)=(G.coeff (m-2)).im-((m:ℝ)*((m:ℝ)-1)/2)*h^2*E.im := by
  dsimp only
  let G := rotatedHasseSlice p d u
  have hmd : 1 ≤ m := by omega
  have hmₙ : p.coeff (m+d)=1 := hd ▸ hp.coeff_natDegree
  have hc₁ : p.coeff (m-1+d)=0 := by
    rw [show m-1+d=p.natDegree-1 by omega]
    exact hc
  have htop : G.coeff m=u^(m+d) := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hd,hmₙ,div_self (by exact_mod_cast (Nat.choose_pos (by omega : d ≤ m+d)).ne')]
    simp
  have hzero : G.coeff (m-1)=0 := by
    dsimp only [G]
    rw [rotatedHasseSlice_coeff,hc₁]
    ring
  have top := realHasseSlice_coeff_sum p d u h m 0 (by omega)
  have sub := realHasseSlice_coeff_sum p d u h (m-1) 1 (by omega)
  have third := realHasseSlice_coeff_sum p d u h (m-2) 2 (by omega)
  change (realHasseSlice p d u h).coeff _ =
    (∑ l ∈ range _, (((l+_).choose _ : ℂ)*G.coeff (l+_))*((h:ℂ)*I)^l).im at top sub third
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_self,Nat.cast_one,
    one_mul,pow_zero,mul_one,htop] at top
  have e₁ : 1+(m-1)=m := by omega
  have e₂ : 1+(m-2)=m-1 := by omega
  have e₃ : 2+(m-2)=m := by omega
  have ch₁ : m.choose (m-1)=m := by rw [Nat.choose_symm hmd]; simp
  have ch₂ : (m.choose (m-2):ℂ)=(m:ℂ)*((m:ℂ)-1)/2 := by
    rw [Nat.choose_symm hm,Nat.cast_choose_two]
  norm_num only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one,e₁,e₂,e₃,ch₁,ch₂,htop,hzero,mul_zero,zero_mul,
    add_zero,zero_add] at sub third
  refine ⟨top, ?_, ?_⟩
  · rw [sub]
    simp [Complex.mul_im,Complex.mul_re]
    ring
  · rw [third]
    rw [mul_pow,Complex.I_sq,←Complex.ofReal_pow]
    simp [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.div_ofNat_im,Complex.div_ofNat_re]
    simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,G]
    ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_natDegree_of_im_ne_zero (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) : (realHasseSlice p d u h).natDegree=m := by
  have ht := (realHasseSlice_top p hp hm hd hc u h).1
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero (ht ▸ ha))
  intro j hj
  rw [realHasseSlice_coeff_sum p d u h j 0 (by omega)]
  simp only [zero_add,sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,mul_one,
    rotatedHasseSlice_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<j+d),mul_zero,
    zero_mul,Complex.zero_im]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_moment (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ) :
    let q := realHasseSlice p d u h
    let a := (u^(m+d)).im
    q.coeff (m-1)^2-2*a*q.coeff (m-2) =
      (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨_,hb,he⟩ := realHasseSlice_top p hp hm hd hc u h
  dsimp only at hb he ⊢
  have hunit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at hunit
  rw [hb,he,mul_pow,mul_pow,←hunit]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_centered_moment_nonneg_of_hasse_splits (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (h : ℝ)
    (ha : (u^(m+d)).im ≠ 0) (hs : (realHasseSlice p d u h).Splits) :
    0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im := by
  obtain ⟨ha',hb,_⟩ := realHasseSlice_top p hp hm hd hc u h
  have moment := realHasseSlice_moment p hp hm hd hc u hu h
  have deg := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have hv := split_real_centered_sum_nonneg _ hs (by omega)
  dsimp only at ha' hb moment
  rw [deg,leadingCoeff,deg,ha',moment,hb] at hv
  have unit := Complex.sq_norm_sub_sq_im (u^(m+d))
  rw [norm_pow,hu,one_pow,one_pow] at unit
  rw [mul_pow,mul_pow,←unit] at hv
  have hp₀ : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply (mul_nonneg_iff_of_pos_left hp₀).mp
  linarith only [hv]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_signed_product (p : ℂ[X]) (hp : p.Monic) {d m : ℕ}
    (hm : 2 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    (h X D T : ℝ) (hx : 0<X) (hXa : X ≤ |(u^(m+d)).im|) (hD : 0<D)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hT : (m:ℝ)*h^2*((m:ℝ)-(u^(m+d)).im^2)-2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im  ≤  T)
    (test : T^m < (m:ℝ)^m * X^(2*m-2) * D^2) : ¬(realHasseSlice p d u h).Splits := by
  intro hs
  let q := realHasseSlice p d u h
  let a := (u^(m+d)).im
  have ha : a ≠ 0 := abs_pos.mp (hx.trans_le hXa)
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  let V := (q.coeff (m-1)/a)^2 - 2*q.coeff (m-2)/a
  have hV : 0 ≤ V := by
    obtain ⟨r,_,_,_,hsum,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have hpos : 0 ≤ (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
        2*q.coeff (q.natDegree-2)/q.leadingCoeff := hsum ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    simpa only [deg,top,V] using hpos
  have hVT : a^2*V ≤ T := by
    calc a^2*V = q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp [V]; field_simp [ha]
         _  ≤  T := (realHasseSlice_moment p hp hm hd hc u hu h).le.trans hT
  have hprod := split_real_forward_product_bound q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
  rw [deg,top] at hprod
  change (m:ℝ)^m*(q.coeff 0/a)^2  ≤  V^m at hprod
  have hscaled := mul_le_mul_of_nonneg_left hprod (pow_nonneg (sq_nonneg a) m)
  have hexp : 2*m=2*m-2+2 := by omega
  have heq : (a^2)^m*((m:ℝ)^m*(q.coeff 0/a)^2) =
      (m:ℝ)^m * |a|^(2*m-2) * |q.coeff 0|^2 := by
    rw [←pow_mul,←pow_abs_two_mul (n:=m) a]
    conv_lhs => rw [hexp,pow_add]
    rw [sq_abs,sq_abs,div_pow]
    field_simp [ha]
  have hlow : (m:ℝ)^m*X^(2*m-2)*D^2  ≤  (m:ℝ)^m*|a|^(2*m-2)*|q.coeff 0|^2 := by gcongr
  rw [heq,←mul_pow] at hscaled
  exact (not_lt_of_ge (hlow.trans (hscaled.trans (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg a) hV) hVT m)))) test

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def evenSliceTail {K : Type*} [CommSemiring K] (m : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ i ∈ range m, if Even (i+1) then B (i+1)*H^(i+1) else 0

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem even_average (m : ℕ) (a : ℕ → ℂ) (t : ℂ) :
    ((∑ j ∈ range (m+1), a j*t^j)+(∑ j ∈ range (m+1), a j*(-t)^j))/2-a 0 =
      ∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0 := by
  have split : (∑ j ∈ range m, if Even (j+1) then a (j+1)*t^(j+1) else 0) =
      ((∑ j ∈ range m, a (j+1)*t^(j+1))+(∑ j ∈ range m, a (j+1)*(-t)^(j+1)))/2 := by
    rw [←sum_add_distrib,Finset.sum_div]
    apply sum_congr rfl
    intro j _
    by_cases h : Even (j+1)
    · rw [if_pos h,h.neg_pow]
      ring
    · rw [if_neg h,(Nat.not_even_iff_odd.mp h).neg_pow]
      ring
  rw [split,sum_range_succ',sum_range_succ' (f:=fun j => a j*(-t)^j)]
  simp only [pow_zero,mul_one]
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem realHasseSlice_constant_sum (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h : ℝ) :
    (realHasseSlice p d u h).coeff 0 =
      (∑ j ∈ range (m+1), (rotatedHasseSlice p d u).coeff j*((h:ℂ)*I)^j).im := by
  simpa only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    realHasseSlice_coeff_sum p d u h 0 m (by omega)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_constant_im (p : ℂ[X]) (d : ℕ) (u : ℂ) :
    ((rotatedHasseSlice p d u).coeff 0).im = (p.coeff d*u^d).im/(p.natDegree.choose d:ℝ) := by
  rw [rotatedHasseSlice_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_div,mul_assoc,
    ←Complex.ofReal_natCast,←Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_eval_tail_bound (P : ℂ[X]) (k j : ℕ) (hp : P.natDegree < k) (hj : j < k)
    (H : ℝ) (w : ℂ) (hw : ‖w‖ ≤ H) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < k → ‖P.coeff t‖ ≤ B t) :
    ‖(hasseDeriv j P).eval w-P.coeff j‖  ≤ 
      ∑ l∈range (k-1-j), ((l+1+j).choose j:ℝ)*B (l+1+j)*H^(l+1) := by
  let b := k-1-j
  have hn : (hasseDeriv j P).natDegree  <  b+1 :=
    (natDegree_hasseDeriv_le P j).trans_lt (by dsimp [b]; omega)
  rw [Polynomial.eval_eq_sum_range' hn w,sum_range_succ']
  simp only [hasseDeriv_coeff,zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,
    mul_one,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro l hl
  have ht := hB (l+1+j) (by omega) (by have := mem_range.mp hl; dsimp [b] at this; omega)
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  have hpos := (norm_nonneg _).trans ht
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hw _) (pow_nonneg (norm_nonneg _) _) (by positivity)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d) (u : ℂ)
    (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im| / (p.natDegree.choose d:ℝ) -
      (∑ j ∈ range m, B (j+1)*H^(j+1))  ≤  |(realHasseSlice p d u h).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have hbound := hasse_eval_tail_bound G (m+1) 0 (by
    have e := natDegree_hasseDeriv_le (p.comp (C u*X)) d
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    apply lt_of_le_of_lt e
    have hrot : (p.comp (C u*X)).natDegree  ≤  p.natDegree := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      rw [comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
    omega) (by omega) H t ht B (fun j hj hj' => hB j hj (by omega))
  simp only [hasseDeriv_zero,LinearMap.id_apply,Nat.add_one_sub_one,Nat.sub_zero,
    Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] at hbound
  have hn := (abs_im_le_norm _).trans hbound
  rw [Complex.sub_im] at hn
  have hs : (realHasseSlice p d u h).coeff 0=(G.eval t).im := by
    rw [realHasseSlice,imaginaryPart_coeff,taylor_coeff_zero]
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [hs,←hgabs]
  have hab := abs_sub_abs_le_abs_sub (G.coeff 0).im (G.eval t).im
  rw [abs_sub_comm] at hab
  linarith only [hab,hn]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasse_opposite_constant_lower (p : ℂ[X]) (d m : ℕ) (hd : p.natDegree=m+d)
    (u : ℂ) (h H : ℝ) (hh : |h| ≤ H) (B : ℕ → ℝ)
    (hB : ∀ j, 0<j → j ≤ m → ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j) :
    |(p.coeff d*u^d).im|/(p.natDegree.choose d:ℝ)-evenSliceTail m B H  ≤ 
      max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| := by
  let G := rotatedHasseSlice p d u
  let t : ℂ := (h:ℂ)*I
  let A := ∑ j ∈ range (m+1), G.coeff j*t^j
  let B' := ∑ j ∈ range (m+1), G.coeff j*(-t)^j
  have ha : (realHasseSlice p d u h).coeff 0=A.im := realHasseSlice_constant_sum p d m hd u h
  have hb : (realHasseSlice p d u (-h)).coeff 0=B'.im := by
    simpa only [B',t,G,Complex.ofReal_neg,neg_mul] using realHasseSlice_constant_sum p d m hd u (-h)
  have ht : ‖t‖ ≤ H := by simpa [t] using hh
  have bound : ‖(A+B')/2-G.coeff 0‖  ≤  evenSliceTail m B H := by
    rw [show (A+B')/2-G.coeff 0=_ from even_average m G.coeff t]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j hj
    by_cases he : Even (j+1)
    · simp only [if_pos he,norm_mul,norm_pow]
      apply mul_le_mul (hB _ (by omega) (by have := mem_range.mp hj; omega))
        (pow_le_pow_left₀ (norm_nonneg t) ht _)
        (pow_nonneg (norm_nonneg _) _) ((norm_nonneg _).trans (hB _ (by omega) (by have := mem_range.mp hj; omega)))
    · simp [he]
  have hdiff := (abs_im_le_norm _).trans bound
  rw [Complex.sub_im,Complex.div_ofNat_im,Complex.add_im] at hdiff
  have hsum : |(A.im+B'.im)/2|  ≤  max |A.im| |B'.im| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith only [abs_add_le A.im B'.im,le_max_left |A.im| |B'.im|,le_max_right |A.im| |B'.im|]
  have he := abs_sub_abs_le_abs_sub (G.coeff 0).im ((A.im+B'.im)/2)
  rw [abs_sub_comm] at he
  have hg := rotatedHasseSlice_constant_im p d u
  change (G.coeff 0).im=_ at hg
  have hgabs := congrArg abs hg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ p.natDegree.choose d)] at hgabs
  rw [ha,hb,←hgabs]
  linarith only [hdiff,hsum,he]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseHeightCoefficient {K : Type*} [CommSemiring K] (m j : ℕ) (B : ℕ → K) (H : K) : K :=
  ∑ l ∈ range (m-j+1), ((l+j).choose j:K)*B (l+j)*H^l

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem realHasseSlice_abs_coeff_le (p : ℂ[X]) {d m j : ℕ} (hd : p.natDegree=m+d)
    (hj : 1 ≤ j) (hm : j ≤ m) (u : ℂ) {h H : ℝ} (hh : |h| ≤ H) (B : ℕ→ℝ)
    (hB : ∀ k, 0<k → k ≤ m → ‖(rotatedHasseSlice p d u).coeff k‖ ≤ B k) :
    |(realHasseSlice p d u h).coeff j|  ≤  hasseHeightCoefficient m j B H := by
  rw [realHasseSlice_coeff_sum p d u h j (m-j) (by omega)]
  refine (abs_im_le_norm _).trans ((norm_sum_le ..).trans (sum_le_sum ?_))
  intro l hl
  have hk : l+j ≤ m := by have := mem_range.mp hl; omega
  simp only [norm_mul,norm_natCast,norm_pow,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hB _ (by omega) hk) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg h) hh l) (pow_nonneg (abs_nonneg _) _)
    (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hB _ (by omega) hk)))


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def signedHasseStripTest {K : Type*} [Field K] [LinearOrder K] (m : ℕ)
    (H X A D W Z : K) : Prop :=
  let T := (m:K)*H^2*((m:K)-X^2)+A
  0<X ∧ ((m:K)*((m:K)-1)*H^2+A<0 ∨ (0<D ∧
    ((W^2/D+Z)^m<(m:K)^m*X^2*D^(m-2) ∨
     T^m<(m:K)^m*X^(2*m-2)*D^2 ∨
     (T/X^2)*(W^2+D*Z)<(m:K)^2*D^2)))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signedHasseStripTest_cast (m : ℕ) (H X A D W Z : ℚ)
    (ht : signedHasseStripTest m H X A D W Z) :
    signedHasseStripTest m (H:ℝ) X A D W Z := by
  unfold signedHasseStripTest at ht ⊢
  dsimp only at ht ⊢
  exact_mod_cast ht


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_strip_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1)
    {h H X A D W Z : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤  A)
    (hDq : D ≤ |(realHasseSlice p d u h).coeff 0|)
    (hW : |(realHasseSlice p d u h).coeff 1| ≤ W)
    (hZ : 2*|(realHasseSlice p d u h).coeff 2| ≤ Z)
    (test : signedHasseStripTest m H X A D W Z) : ¬(realHasseSlice p d u h).Splits := by
  let a := (u^(m+d)).im
  let b := ((rotatedHasseSlice p d u).coeff (m-2)).im
  let q := realHasseSlice p d u h
  let T := (m:ℝ)*H^2*((m:ℝ)-X^2)+A
  obtain ⟨hx,criteria⟩ := test
  change (m:ℝ)*((m:ℝ)-1)*H^2+A<0 ∨ 0<D ∧
    ((W^2/D+Z)^m<(m:ℝ)^m*X^2*D^(m-2) ∨ T^m<(m:ℝ)^m*X^(2*m-2)*D^2 ∨
     T/X^2*(W^2+D*Z)<(m:ℝ)^2*D^2) at criteria
  have hapos : 0 < |a| := hx.trans_le hX
  have ha := abs_pos.mp hapos
  have hh₂ : h^2 ≤ H^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hA' : -(2*a*b) ≤ A := hA
  rcases criteria with center|⟨hD,tests⟩
  · intro hs
    have v := signed_centered_moment_nonneg_of_hasse_splits p hp hm hd hc u hu h ha hs
    change 0 ≤ (m:ℝ)*((m:ℝ)-1)*h^2-2*a*b at v
    have hh' := mul_le_mul_of_nonneg_left hh₂ (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hm₁))
    linarith only [v,hA',hh',center]
  have deg : q.natDegree=m := realHasseSlice_natDegree_of_im_ne_zero p hp hm hd hc u h ha
  have top : q.leadingCoeff=a := (show q.leadingCoeff=q.coeff m by rw [leadingCoeff,deg]).trans
    (realHasseSlice_top p hp hm hd hc u h).1
  have xa : X^2 ≤ a^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hx.le hX 2
  have aunit : |a| ≤ 1 := (abs_im_le_norm _).trans (by rw [norm_pow,hu,one_pow])
  have a₂ : a^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg a) aunit 2
  have prod := mul_le_mul (mul_le_mul_of_nonneg_left hh₂ (Nat.cast_nonneg m))
    (sub_le_sub_left xa (m:ℝ)) (sub_nonneg.mpr (a₂.trans hm₁))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg H))
  have hT : (m:ℝ)*h^2*((m:ℝ)-a^2)-2*a*b  ≤  T := by
    dsimp only [T]; linarith only [prod,hA']
  rcases tests with hr|hf|hM
  · apply not_splits_of_reciprocal_product_test q (by omega) hx.le (top ▸ hX) hD hDq hW hZ
    simpa only [deg] using hr
  · exact nonsplit_hasse_of_signed_product p hp hm hd hc u hu h X D T hx hX hD hDq hT hf
  · intro hs
    let V := (q.coeff (m-1)/a)^2-2*q.coeff (m-2)/a
    obtain ⟨r,_,_,_,hv,_⟩ := split_real_root_moments q hs (by omega) (abs_pos.mp (hD.trans_le hDq))
    have vnonneg : 0 ≤ V := by
      have hn : 0  ≤  (q.coeff (q.natDegree-1)/q.leadingCoeff)^2-
          2*q.coeff (q.natDegree-2)/q.leadingCoeff := hv ▸ sum_nonneg (fun _ _ => sq_nonneg _)
      simpa only [deg,top,V] using hn
    have raw := realHasseSlice_moment p hp hm hd hc u hu h
    have vT : a^2*V ≤ T := by
      calc a^2*V=q.coeff (m-1)^2-2*a*q.coeff (m-2) := by dsimp only [V]; field_simp [ha]
           _  ≤  T := raw.le.trans hT
    have vbound : V ≤ T/X^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr
      ((mul_le_mul_of_nonneg_left xa vnonneg).trans ((mul_comm V (a^2)).le.trans vT))
    apply not_splits_of_reciprocal_moment_test q (by omega) D W Z (T/X^2) hD hDq hW hZ
      (vnonneg.trans vbound) _ _ hs
    · simpa only [deg,top] using vbound
    · simpa only [deg] using hM


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem signed_coefficient_envelope {x X X₁ b b₀ b₁ j j₀ B : ℝ}
    (hB : 0 ≤ B) (hX : 0 ≤ X) (hx : X ≤ x) (hx₁ : x ≤ X₁)
    (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b) (hb₁ : b ≤ b₁) (hj : j₀ ≤ j) :
    -(2*B*b*x*j)  ≤  if 0 ≤ j₀ then -(2*B*b₀*X*j₀) else -(2*B*b₁*X₁*j₀) := by
  have hb' : 0 ≤ b := hb₀.trans hb
  have hx' : 0 ≤ x := hX.trans hx
  have base := mul_le_mul_of_nonneg_left hj (mul_nonneg (mul_nonneg (by positivity) hb') hx')
  split_ifs with hz
  · have v : 2*B*b₀*X*j₀  ≤  2*B*b*x*j₀ := by gcongr
    linarith only [base,v]
  · have v := mul_le_mul_of_nonpos_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hb₁ (by positivity : 0 ≤ 2*B)) hx₁ hx'
        (mul_nonneg (by positivity) (hb'.trans hb₁))) (le_of_not_ge hz)
    linarith only [base,v]

end EHP

noncomputable section
open Polynomial Complex Finset

namespace EHP

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseRatio (K : Type*) [DivisionSemiring K] (n d k : ℕ) : K :=
  (k.choose d:K)/(n.choose d:K)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseCoeffBound {K : Type*} [DivisionSemiring K] (n d : ℕ) (cap : ℕ→K) (j : ℕ) : K :=
  hasseRatio K n d (j+d) * cap (j+d)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_im (p : ℂ[X]) (d : ℕ) (u : ℂ) (j : ℕ) :
    ((rotatedHasseSlice p d u).coeff j).im =
      hasseRatio ℝ p.natDegree d (j+d)*(p.coeff (j+d)*u^(j+d)).im := by
  rw [rotatedHasseSlice_coeff,mul_assoc]
  have scalar : ((j+d).choose d:ℂ)/(p.natDegree.choose d:ℂ) =
      (hasseRatio ℝ p.natDegree d (j+d):ℂ) := by simp [hasseRatio]
  rw [scalar,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem rotatedHasseSlice_coeff_norm (p : ℂ[X]) (d : ℕ) (u : ℂ) (hu : ‖u‖=1) (j : ℕ) :
    ‖(rotatedHasseSlice p d u).coeff j‖ =
      hasseRatio ℝ p.natDegree d (j+d)*‖p.coeff (j+d)‖ := by
  simp [rotatedHasseSlice_coeff,hasseRatio,norm_mul,norm_div,norm_pow,hu]


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseStripConstant {K : Type*} [Field K] (m n d : ℕ) (B : ℕ→K) (H S : K) (pair : Bool) : K :=
  S/(n.choose d:K) - if pair then evenSliceTail m B H else ∑ j ∈ range m, B (j+1)*H^(j+1)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def hasseGridTest {K : Type*} [Field K] [LinearOrder K] (m d : ℕ) (cap : ℕ→K)
    (H X S A : K) (pair : Bool) : Prop :=
  let B := hasseCoeffBound (m+d) d cap
  signedHasseStripTest m H X A (hasseStripConstant m (m+d) d B H S pair)
    (hasseHeightCoefficient m 1 B H) (2*hasseHeightCoefficient m 2 B H)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem hasseGridTest_cast (m d : ℕ) (cap : ℕ→ℚ) (H X S A : ℚ) (pair : Bool)
    (ht : hasseGridTest m d cap H X S A pair) :
    hasseGridTest m d (fun j => (cap j:ℝ)) (H:ℝ) X S A pair := by
  let B := hasseCoeffBound (m+d) d cap
  have hB : hasseCoeffBound (m+d) d (fun j => (cap j:ℝ)) = fun j => (B j:ℝ) := by
    funext j
    simp [B,hasseCoeffBound,hasseRatio]
  have hcoef (j : ℕ) : hasseHeightCoefficient m j (fun k => (B k:ℝ)) (H:ℝ) =
      (hasseHeightCoefficient m j B H:ℚ) := by
    simp [hasseHeightCoefficient,Rat.cast_sum]
  have hconst : hasseStripConstant m (m+d) d (fun k => (B k:ℝ)) H S pair =
      (hasseStripConstant m (m+d) d B H S pair:ℚ) := by
    cases pair <;> simp [hasseStripConstant,evenSliceTail,Rat.cast_sum,apply_ite]
  unfold hasseGridTest
  dsimp only
  rw [hB,hcoef,hcoef,hconst]
  have ht' := signedHasseStripTest_cast m _ _ _ _ _ _ ht
  push_cast only [Rat.cast_mul,Rat.cast_ofNat] at ht'
  exact ht'

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem nonsplit_hasse_of_grid_test (p : ℂ[X]) (hp : p.Monic) {d m : ℕ} (hm : 2 ≤ m)
    (hd : p.natDegree=m+d) (hc : IsCentered p) (u : ℂ) (hu : ‖u‖=1) (cap : ℕ→ℝ)
    (hcap : ∀ j, d<j → j ≤ m+d → ‖p.coeff j‖ ≤ cap j)
    {h H X S A : ℝ} (hh : |h| ≤ H) (hX : X ≤ |(u^(m+d)).im|) (hS : S ≤ |(p.coeff d*u^d).im|)
    (hA : -(2*(u^(m+d)).im*((rotatedHasseSlice p d u).coeff (m-2)).im) ≤ A)
    (pair : Bool) (test : hasseGridTest m d cap H X S A pair) :
    if pair then (¬(realHasseSlice p d u h).Splits ∨ ¬(realHasseSlice p d u (-h)).Splits)
    else ¬(realHasseSlice p d u h).Splits := by
  let B := hasseCoeffBound (m+d) d cap
  have bounds (j : ℕ) (hj : 0<j) (hjm : j ≤ m) : ‖(rotatedHasseSlice p d u).coeff j‖ ≤ B j := by
    rw [rotatedHasseSlice_coeff_norm p d u hu j,hd]
    exact mul_le_mul_of_nonneg_left (hcap _ (by omega) (by omega)) (by unfold hasseRatio; positivity)
  let D := hasseStripConstant m (m+d) d B H S pair
  have bad (t : ℝ) (ht : |t| ≤ H) (hD : D ≤ |(realHasseSlice p d u t).coeff 0|) :
      ¬(realHasseSlice p d u t).Splits :=
    nonsplit_hasse_of_strip_test p hp hm hd hc u hu ht hX hA hD
      (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 1) (by omega) u ht B bounds)
      (mul_le_mul_of_nonneg_left (realHasseSlice_abs_coeff_le p hd (by decide : 1 ≤ 2) hm u ht B bounds)
        (by norm_num : (0:ℝ) ≤ 2)) test
  have hdiv := div_le_div_of_nonneg_right hS (Nat.cast_nonneg (p.natDegree.choose d) : (0:ℝ) ≤ _)
  cases pair with
  | false =>
    simp only [Bool.false_eq_true,if_false]
    apply bad h hh
    have e := hasse_constant_lower p d m hd u h H hh B bounds
    exact (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
  | true =>
    simp only [if_true]
    have e := hasse_opposite_constant_lower p d m hd u h H hh B bounds
    have choice : D  ≤  max |(realHasseSlice p d u h).coeff 0| |(realHasseSlice p d u (-h)).coeff 0| :=
      (sub_le_sub_right (hd ▸ hdiv) _).trans (hd ▸ e)
    rcases le_max_iff.mp choice with yes|yes
    · left; exact bad h hh yes
    · right; exact bad (-h) (by simpa only [abs_neg] using hh) yes

end EHP

open Finset

/-! Draft verifier for the outward-rounded midpoint screen. Not kernel checked. -/


namespace EHP.Certificates

/-- Closed real interval with integer endpoints. Products are exact at
the four vertices, so no rounding convention is needed. -/
structure IntSpan where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace IntSpan

def Contains (I : IntSpan) (x : ℝ) : Prop := (I.lo:ℝ)  ≤  x ∧ x  ≤  (I.hi:ℝ)
def point (a : ℤ) : IntSpan := ⟨a,a⟩
def add (I J : IntSpan) : IntSpan := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : IntSpan) : IntSpan := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : IntSpan) : IntSpan := ⟨-I.hi,-I.lo⟩
def scale (n : ℕ) (I : IntSpan) : IntSpan := ⟨(n:ℤ)*I.lo,(n:ℤ)*I.hi⟩
def mul (I J : IntSpan) : IntSpan :=
  let a := I.lo*J.lo
  let b := I.lo*J.hi
  let c := I.hi*J.lo
  let d := I.hi*J.hi
  ⟨min (min a b) (min c d),max (max a b) (max c d)⟩
def absLo (I : IntSpan) : ℤ := max 0 (max I.lo (-I.hi))
def absHi (I : IntSpan) : ℤ := max (-I.lo) I.hi
def square (I : IntSpan) : IntSpan := ⟨I.absLo^2,I.absHi^2⟩

theorem point_mem (a : ℤ) : (point a).Contains (a:ℝ) := ⟨le_rfl,le_rfl⟩

theorem add_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add] using ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem sub_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub] using ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem neg_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg] using ⟨neg_le_neg hx.2,neg_le_neg hx.1⟩

theorem scale_mem (n : ℕ) {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    (scale n I).Contains ((n:ℝ)*x) := by
  simpa only [Contains,scale,Int.cast_mul,Int.cast_natCast] using
    ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg n : (0:ℝ) ≤ n),
     mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)⟩

private theorem between_mul {u v t L U : ℝ} (k : ℝ) (hu : u ≤ t) (hv : t ≤ v)
    (hl : L ≤ u*k ∧ L ≤ v*k) (hh : u*k ≤ U ∧ v*k ≤ U) : L ≤ t*k ∧ t*k ≤ U := by
  by_cases h : 0 ≤ k
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hu h),
      (mul_le_mul_of_nonneg_right hv h).trans hh.2⟩
  · exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hv (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_right hu (le_of_not_ge h)).trans hh.1⟩

theorem mul_mem {I J : IntSpan} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  let L := ((I.mul J).lo:ℝ)
  let U := ((I.mul J).hi:ℝ)
  have hcorn : (L ≤ (I.lo:ℝ)*J.lo ∧ L ≤ (I.lo:ℝ)*J.hi) ∧
      (L ≤ (I.hi:ℝ)*J.lo ∧ L ≤ (I.hi:ℝ)*J.hi) ∧
      ((I.lo:ℝ)*J.lo ≤ U ∧ (I.lo:ℝ)*J.hi ≤ U) ∧
      ((I.hi:ℝ)*J.lo ≤ U ∧ (I.hi:ℝ)*J.hi ≤ U) := by
    dsimp [L,U,mul]
    push_cast
    simp [min_le_iff,le_max_iff]
  have l := between_mul (I.lo:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.1)
    (by simpa only [mul_comm] using hcorn.2.2.1)
  have r := between_mul (I.hi:ℝ) hy.1 hy.2 (by simpa only [mul_comm] using hcorn.2.1)
    (by simpa only [mul_comm] using hcorn.2.2.2)
  rw [mul_comm y] at l r
  exact between_mul y hx.1 hx.2 ⟨l.1,r.1⟩ ⟨l.2,r.2⟩

theorem square_mem {I : IntSpan} {x : ℝ} (hx : I.Contains x) :
    I.square.Contains (x^2) := by
  have hl : (I.absLo:ℝ) ≤ |x| := by
    simp only [absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  have hu : |x| ≤ (I.absHi:ℝ) := by
    simp only [absHi,Int.cast_max,Int.cast_neg]
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left (-(I.lo:ℝ)) (I.hi:ℝ))).trans
      (by simpa using hx.1),hx.2.trans (le_max_right _ _)⟩
  have h₀ : (0:ℝ) ≤ (I.absLo:ℝ) := by exact_mod_cast (le_max_left 0 (max I.lo (-I.hi)))
  constructor
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ h₀ hl 2)
  · simpa only [square,Int.cast_pow,sq_abs] using (pow_le_pow_left₀ (abs_nonneg x) hu 2)

end IntSpan

/-- Both coordinates have the same implicit scale, supplied by the caller. -/
structure IntRectangle where
  re : IntSpan
  im : IntSpan
  deriving Inhabited

namespace IntRectangle

def Contains (I : IntRectangle) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im
def realPoint (a : ℤ) : IntRectangle := ⟨.point a,.point 0⟩
def add (I J : IntRectangle) : IntRectangle := ⟨I.re.add J.re,I.im.add J.im⟩
def sub (I J : IntRectangle) : IntRectangle := ⟨I.re.sub J.re,I.im.sub J.im⟩
def neg (I : IntRectangle) : IntRectangle := ⟨I.re.neg,I.im.neg⟩
def scale (n : ℕ) (I : IntRectangle) : IntRectangle := ⟨.scale n I.re,.scale n I.im⟩
def mul (I J : IntRectangle) : IntRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im),(I.re.mul J.im).add (I.im.mul J.re)⟩
def square (I : IntRectangle) : IntRectangle :=
  ⟨I.re.square.sub I.im.square,.scale 2 (I.re.mul I.im)⟩
def normSq (I : IntRectangle) : IntSpan := I.re.square.add I.im.square
def det (I J : IntRectangle) : IntSpan := (I.re.mul J.im).sub (I.im.mul J.re)

theorem realPoint_mem (a : ℤ) : (realPoint a).Contains (a:ℂ) := by
  simpa only [Contains,realPoint,Complex.intCast_re,Complex.intCast_im,Int.cast_zero] using
    And.intro (IntSpan.point_mem a) (IntSpan.point_mem 0)

theorem add_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) := ⟨IntSpan.add_mem hz.1 hw.1,IntSpan.add_mem hz.2 hw.2⟩

theorem sub_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) := ⟨IntSpan.sub_mem hz.1 hw.1,IntSpan.sub_mem hz.2 hw.2⟩

theorem neg_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨IntSpan.neg_mem hz.1,IntSpan.neg_mem hz.2⟩

theorem scale_mem (n : ℕ) {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    (scale n I).Contains ((n:ℂ)*z) := by
  simpa only [Contains,scale,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero,zero_add,add_zero] using
    And.intro (IntSpan.scale_mem n hz.1) (IntSpan.scale_mem n hz.2)

theorem mul_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) := by
  simp only [Contains,mul,Complex.mul_re,Complex.mul_im]
  exact ⟨IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.1) (IntSpan.mul_mem hz.2 hw.2),
    IntSpan.add_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)⟩

theorem square_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.square.Contains (z^2) := by
  have hr := IntSpan.sub_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)
  have hi := IntSpan.scale_mem 2 (IntSpan.mul_mem hz.1 hz.2)
  simp only [Contains,square,pow_two,Complex.mul_re,Complex.mul_im]
  constructor
  · simpa only [sq] using hr
  · rw [show z.re*z.im+z.im*z.re=2*(z.re*z.im) by ring]
    exact hi

theorem normSq_mem {I : IntRectangle} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply,←sq,←sq]
  exact IntSpan.add_mem (IntSpan.square_mem hz.1) (IntSpan.square_mem hz.2)

theorem det_mem {I J : IntRectangle} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.det J).Contains (z.re*w.im-z.im*w.re) :=
  IntSpan.sub_mem (IntSpan.mul_mem hz.1 hw.2) (IntSpan.mul_mem hz.2 hw.1)

end IntRectangle
end EHP.Certificates


noncomputable section

open scoped BigOperators

namespace EHP

/-- Integer derivatives at zero, in the order `(sin, cos)`. -/
def trigZeroCoeff : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((trigZeroCoeff n).2, -(trigZeroCoeff n).1)

theorem trigZeroCoeff_spec (n : ℕ) :
    iteratedDeriv n Real.sin 0 = ((trigZeroCoeff n).1 : ℝ) ∧
    iteratedDeriv n Real.cos 0 = ((trigZeroCoeff n).2 : ℝ) := by
  induction n with
  | zero => simp [trigZeroCoeff]
  | succ n ih =>
    simp only [Real.iteratedDeriv_add_one_sin, Real.iteratedDeriv_add_one_cos,
      Pi.neg_apply, trigZeroCoeff, Int.cast_neg]
    exact ⟨ih.2, congrArg Neg.neg ih.1⟩

def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).1 : ℝ) * x ^ k / (k.factorial : ℝ)

def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), ((trigZeroCoeff k).2 : ℝ) * x ^ k / (k.factorial : ℝ)

/-- A Taylor bound with the factorial of the first omitted degree. -/
theorem taylor_at_zero_bound (f : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hb : ∀ y, |iteratedDeriv (n + 1) f y|  ≤  1) :
    |f x - ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ)|  ≤ 
        |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst x
    have hz : (∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * (0 : ℝ) ^ k / (k.factorial : ℝ)) = f 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k hk hk0
        simp [zero_pow hk0]
      · simp
    rw [hz]
    simp
  have hneq : (0 : ℝ)  ≠  x := Ne.symm hx
  have hT := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hneq
    ((hf.of_le (by simp)).contDiffOn)
  obtain ⟨y, _, hy⟩ := hT
  have hpoly : taylorWithinEval f n (Set.uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n + 1),
        iteratedDeriv k f 0 * x ^ k / (k.factorial : ℝ) := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneq)
      ((hf.of_le (by simp)).contDiffAt) (Set.left_mem_uIcc)]
    simp only [sub_zero, smul_eq_mul]
    ring
  rw [hpoly, sub_zero] at hy
  rw [hy, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (n + 1).factorial : (0 : ℝ)  ≤  _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb y))
    (Nat.cast_nonneg _)

theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [sinTaylor, (trigZeroCoeff_spec _).1] using
    taylor_at_zero_bound Real.sin n x Real.contDiff_sin
      (Real.abs_iteratedDeriv_sin_le_one (n + 1))

theorem cosTaylor_error (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x|  ≤  |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  simpa only [cosTaylor, (trigZeroCoeff_spec _).2] using
    taylor_at_zero_bound Real.cos n x Real.contDiff_cos
      (Real.abs_iteratedDeriv_cos_le_one (n + 1))

/-- Rational data enclose a sine value once the polynomial and remainder
bounds have been checked. -/
theorem sin_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  sinTaylor n x) (hb : sinTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.sin x ∈ Set.Icc a b := by
  have H := abs_le.mp ((sinTaylor_error n x).trans he)
  constructor <;> linarith

theorem cos_mem_of_taylor (n : ℕ) (x a b e : ℝ)
    (ha : a + e  ≤  cosTaylor n x) (hb : cosTaylor n x  ≤  b - e)
    (he : |x| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e) :
    Real.cos x ∈ Set.Icc a b := by
  have H := abs_le.mp ((cosTaylor_error n x).trans he)
  constructor <;> linarith

/-- Evaluation at a rational center also encloses a nearby irrational
argument. The displacement is controlled by the exact Lipschitz constant. -/
theorem sin_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  sinTaylor n y) (hb : sinTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.sin x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((sinTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_sin_sub_sin_le x y).trans hδ)
  constructor <;> linarith

theorem cos_mem_of_taylor_center (n : ℕ) (x y a b e δ : ℝ)
    (ha : a + e + δ  ≤  cosTaylor n y) (hb : cosTaylor n y  ≤  b - e - δ)
    (he : |y| ^ (n + 1) / ((n + 1).factorial : ℝ)  ≤  e)
    (hδ : |x - y|  ≤  δ) : Real.cos x ∈ Set.Icc a b := by
  have happrox := abs_le.mp ((cosTaylor_error n y).trans he)
  have hnear := abs_le.mp ((Real.abs_cos_sub_cos_le x y).trans hδ)
  constructor <;> linarith

end EHP


namespace EHP.Certificates.QuinticSineGrid

noncomputable def angle (k : ℕ) : ℝ := k*Real.pi/512

/-- Numerator of the degree-eleven Taylor polynomial of sine at 355k/57856,
with common denominator 11! · 57856¹¹. -/
def numerator (k : ℕ) : ℤ :=
  let x : ℤ := 355*k
  let d : ℤ := 57856
  x*(39916800*d^10 - 6652800*x^2*d^8 + 332640*x^4*d^6 -
      7920*x^6*d^4 + 110*x^8*d^2 - x^10)

def denominator : ℤ := 39916800*57856^11

def quarterCheck (a : ℕ → ℤ) (k : ℕ) : Bool :=
  decide (|denominator * a k - 65536*numerator k|  ≤  denominator)

private theorem taylor_numerator (k : ℕ) :
    (denominator:ℝ) * EHP.sinTaylor 12 (355*(k:ℝ)/57856) = (numerator k:ℝ) := by
  simp only [numerator,denominator,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_pow]
  norm_num [EHP.sinTaylor, Finset.sum_range_succ,EHP.trigZeroCoeff,Nat.factorial]
  ring

private theorem quarter_correct (a : ℕ → ℤ) (k : ℕ) (hk : k ≤ 256) (hc : quarterCheck a k=true) :
    |65536 * Real.sin (angle k) - (a k:ℝ)|  ≤  2 := by
  let x := 355*(k:ℝ)/57856
  have hk₀ : (0:ℝ)  ≤  k := Nat.cast_nonneg k
  have hk₁ : (k:ℝ)  ≤  256 := by exact_mod_cast hk
  have hdist : |angle k - x|  ≤  1/1000000 := by
    have hπ : |Real.pi-355/113|  ≤  1/1000000 := by
      rw [abs_le]; constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6]
    have hform : angle k - x = ((k:ℝ)/512) * (Real.pi-355/113) := by dsimp [angle,x]; ring
    rw [hform,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)/512)]
    calc
      _  ≤  (k:ℝ)/512*(1/1000000) := mul_le_mul_of_nonneg_left hπ (by positivity)
      _  ≤  _ := by linarith only [hk₁]
  have hnear := (Real.abs_sin_sub_sin_le (angle k) x).trans hdist
  have hx : |x|  ≤  2 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    dsimp [x]; linarith only [hk₁]
  have hT := EHP.sinTaylor_error 12 x
  have htail : |Real.sin x-EHP.sinTaylor 12 x|  ≤  (1/100000:ℝ) := by
    refine hT.trans ?_
    have hb := pow_le_pow_left₀ (abs_nonneg x) hx 13
    norm_num [Nat.factorial] at hb ⊢
    linarith only [hb]
  have hnum : |denominator*a k - 65536*numerator k|  ≤  denominator := of_decide_eq_true hc
  have hr : |(denominator:ℝ)*(a k:ℝ)-65536*(numerator k:ℝ)|  ≤  (denominator:ℝ) := by
    exact_mod_cast hnum
  rw [←taylor_numerator k] at hr
  change |(denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x)|  ≤  _ at hr
  have hpos : 0 < (denominator:ℝ) := by norm_num [denominator]
  have hfactor : (denominator:ℝ)*(a k:ℝ)-65536*((denominator:ℝ)*EHP.sinTaylor 12 x) =
      (denominator:ℝ)*((a k:ℝ)-65536*EHP.sinTaylor 12 x) := by ring
  rw [hfactor,abs_mul,abs_of_pos hpos] at hr
  have herr : |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  1 :=
    le_of_mul_le_mul_left (by simpa only [mul_one] using hr :
      (denominator:ℝ) * |(a k:ℝ)-65536*EHP.sinTaylor 12 x|  ≤  (denominator:ℝ)*1) hpos
  rcases abs_le.mp hnear with ⟨ha,hb⟩
  rcases abs_le.mp htail with ⟨hc,hd⟩
  rcases abs_le.mp herr with ⟨he,hf⟩
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hc,hd,he,hf]

def sample (a : ℕ → ℤ) (k : ℕ) : ℤ :=
  let r := k % 1024
  if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
  else if r ≤ 768 then -a (r-512) else -a (1024-r)

private theorem sin_mod_angle (k : ℕ) :
    Real.sin (angle k)=Real.sin (angle (k%1024)) := by
  have hk : (k : ℝ)=(k%1024 : ℕ)+1024*(k/1024 : ℕ) := by
    exact_mod_cast (Nat.mod_add_div k 1024).symm
  have he : angle k=angle (k%1024)+((k/1024:ℕ):ℝ)*(2*Real.pi) := by
    unfold angle
    conv_lhs => rw [hk]
    ring
  rw [he,Real.sin_add_nat_mul_two_pi]

theorem sample_correct (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    |65536*Real.sin (angle k)-(sample a k:ℝ)|  ≤  2 := by
  have hQ (j : ℕ) (hj : j ≤ 256) := quarter_correct a j hj
    (List.all_eq_true.mp hv j (List.mem_range.mpr (by omega)))
  let r := k%1024
  have hr : r<1024 := Nat.mod_lt k (by decide)
  rw [sin_mod_angle]
  change |65536*Real.sin (angle r)-((if r ≤ 256 then a r else if r ≤ 512 then a (512-r)
    else if r ≤ 768 then -a (r-512) else -a (1024-r):ℤ):ℝ)| ≤ 2
  split_ifs with h₁ h₂ h₃
  · exact hQ r h₁
  · have H := hQ (512-r) (by omega)
    have he : angle (512-r)=Real.pi-angle r := by
      unfold angle; rw [Nat.cast_sub h₂]; norm_num; ring
    simpa only [he,Real.sin_pi_sub] using H
  · have hn : 512 ≤ r := by omega
    have H := hQ (r-512) (by omega)
    have he : angle r=angle (r-512)+Real.pi := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_add_pi,Int.cast_neg,show
      65536*(-Real.sin (angle (r-512)))- -(a (r-512):ℝ) =
      -(65536*Real.sin (angle (r-512))-(a (r-512):ℝ)) by ring,abs_neg]
    exact H
  · have hn : r ≤ 1024 := hr.le
    have H := hQ (1024-r) (by omega)
    have he : angle r=2*Real.pi-angle (1024-r) := by
      unfold angle; rw [Nat.cast_sub hn]; norm_num; ring
    rw [he,Real.sin_two_pi_sub,Int.cast_neg,show
      65536*(-Real.sin (angle (1024-r)))- -(a (1024-r):ℝ) =
      -(65536*Real.sin (angle (1024-r))-(a (1024-r):ℝ)) by ring,abs_neg]
    exact H

def span (a : ℕ → ℤ) (k : ℕ) : IntSpan := ⟨sample a k - 2,sample a k + 2⟩

theorem sin_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a k).Contains (65536*Real.sin (angle k)) := by
  have hh := abs_le.mp (sample_correct a hv k)
  simp only [IntSpan.Contains,span,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  constructor <;> linarith only [hh.1,hh.2]

theorem cos_mem (a : ℕ → ℤ) (hv : (List.range 257).all (quarterCheck a)=true) (k : ℕ) :
    (span a (k+256)).Contains (65536*Real.cos (angle k)) := by
  have h := sin_mem a hv (k+256)
  rw [show angle (k+256)=angle k+Real.pi/2 by unfold angle; push_cast; ring,Real.sin_add_pi_div_two] at h
  exact h

end EHP.Certificates.QuinticSineGrid

namespace EHP.Certificates.QuinticPaired

def packedQuarter : ℕ → ℕ
  | 0 => 0xbc3857d828cc12d508a203ec81c420c8f057f025b00fb40648025b00c9003240000
  | 1 => 0x18330bb6c5aa02bc4151b8a2a84e3a25901201089cc41ca1f560ee3870dc354e1917
  | 2 => 0x246711d348b9444472161904f87f723e331e568ec98733e38171b470d41466f631f1
  | 3 => 0x304197c38bb305c222d55164c4af70563e2a6194d1ca394504d27679354097a04a50
  | 4 => 0x3ba51d794e900731938d89c124ddbe6d7436041aa6cd25a67bd332699370c6d461f7
  | 5 => 0x467522e69149088f543d0a192d09e8839c41212039cff167e2e3e681edc0f41e78ad
  | 6 => 0x5097a7fd93d789d7f4e2126c093384987f4b9e257d929609368490f2434d1f0e8e39
  | 7 => 0x59f3acb216350b08557b0ab8ed5a28abeb55602a65150cca7365302a9349473aa267
  | 8 => 0x6271b0f8985bcc1d860682ff1d7d78bdae5e502ee3d74f8b9685c292dce96c40b504
  | 9 => 0x69fd34c61a466d14d683233de99d1acd9f665732eed958ec9d1646c31f798dc4c5e4
  | 10 => 0x708338119bf06debe6efb374b5b8c2db946d62367c9b23cd8486bb835a55ab72d4db
  | 11 => 0x75f43ad2dd556ea0974b2ba2fdd02ce76b735f3983dcabce4aa71fa38cf1c504e1c5
  | 12 => 0x7a423d02de722f314794a3c84de31ef10978403bfd5ded0eed877233b6c9da38ec83
  | 13 => 0x7d62be9cdf43cf9c77cb73e449f168f8537bf8bde2dee48f6ba7b26bd779eadaf4fa
  | 14 => 0x7f4dbf9c1fc86fe137ef03f6adfae8fd3a7e7f3f2fdf8fcfc3b7dfabeeb1f6c2fb14
  | 15 => 0x7fff3ffedffe8ffec7ff0bff4dff86ffb17fce3fe11fed4ff4e7f97bfc39fdd4fec4
  | 16 => 0xffff
  | _ => 0

def quarter (k : ℕ) : ℤ :=
  (((packedQuarter (k/16)) >>> (17*(k%16))) % 131072 : ℕ)

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem quarter_valid : (List.range 257).all (QuinticSineGrid.quarterCheck quarter) = true := by
  decide +kernel

end EHP.Certificates.QuinticPaired


namespace EHP
open Polynomial Complex
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem coefficient_phase_projection (z : ℂ) (k : ℕ) (θ φ : ℝ)
    (hz : z=(‖z‖:ℂ)*exp ((φ:ℂ)*I)) :
    (z*exp ((θ:ℂ)*I)^k).im=‖z‖*Real.sin ((k:ℝ)*θ+φ) := by
  rw [source_rotation_pow]
  conv_lhs => rw [hz,mul_assoc,←Complex.exp_add,←add_mul,
    ←Complex.ofReal_add,add_comm φ]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.exp_ofReal_mul_I_im]


end EHP

namespace EHP.Certificates
namespace FineStrip

/- Index of the sine sample nearest the midpoint. Soundness only uses
the distances to that sample at the two ends of the angular interval. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def center (N l w : ℕ) := ((2*l+w)*512+N)/(2*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def gap (a b : ℕ) := (a-b)+(b-a)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def reach (N l w k : ℕ) := max (gap (512*l) (N*k)) (gap (512*(l+w)) (N*k))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def padding (N e : ℕ) := 3 + 2816*e/(7*N)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def sinBox (N l w : ℕ) : IntSpan :=
  let k := center N l w
  let p : ℤ := padding N (reach N l w k)
  let v := QuinticSineGrid.sample QuinticPaired.quarter k
  ⟨max (-65536) (v-p), min 65536 (v+p)⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem cast_gap (a b : ℕ) : |(a:ℝ)-(b:ℝ)|=(gap a b:ℝ) := by
  rcases le_total b a with h|h
  · simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (b:ℝ) ≤ a by exact_mod_cast h))]
  · rw [abs_sub_comm]
    simp [gap,Nat.sub_eq_zero_of_le h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (show (a:ℝ) ≤ b by exact_mod_cast h))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem endpoint_distance (N j k : ℕ) (hN : 0 < N) :
    |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| =
      (gap (512*j) (N*k):ℝ)*(Real.pi/(512*(N:ℝ))) := by
  rw [←cast_gap,←abs_of_nonneg (by positivity : 0 ≤ Real.pi/(512*(N:ℝ))),←abs_mul]
  congr 1
  unfold QuinticSineGrid.angle
  push_cast
  field_simp

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem pad_ge (N e : ℕ) (hN : 0 < N) :
    2+65536*((e:ℝ)*(Real.pi/(512*(N:ℝ))))  ≤  (padding N e:ℝ) := by
  have hd : 0 < 7*N := by omega
  have hmod := Nat.mod_lt (2816*e) hd
  have heq := Nat.mod_add_div (2816*e) (7*N)
  have hint : 2816*e ≤ (7*N)*(2816*e/(7*N)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hrat : (2816:ℝ)*e  ≤  (7*(N:ℝ))*((2816*e/(7*N):ℕ)+1) := by exact_mod_cast hint
  have hπ : Real.pi  ≤  22/7 := by linarith only [Real.pi_lt_d4]
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hh := mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg e : 0 ≤ (e:ℝ))
  simp only [padding,Nat.cast_add,Nat.cast_ofNat]
  field_simp [hN'.ne']
  nlinarith only [hrat,hh]

/- A rational enclosure for sine on the entire closed cell in units of π/N. -/
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem sinBox_mem (N l w : ℕ) (hN : 0 < N) (t : ℝ)
    (hl : (l:ℝ)*(Real.pi/N) ≤ t) (hu : t ≤ ((l+w:ℕ):ℝ)*(Real.pi/N)) :
    (sinBox N l w).Contains (65536*Real.sin t) := by
  let k := center N l w
  let e := reach N l w k
  let d := (e:ℝ)*(Real.pi/(512*(N:ℝ)))
  have dist (j : ℕ) (le : gap (512*j) (N*k) ≤ e) :
      |(j:ℝ)*(Real.pi/N)-QuinticSineGrid.angle k| ≤ d := by
    rw [endpoint_distance N j k hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by positivity)
  have L := (abs_le.mp (dist l (le_max_left ..))).1
  have U := (abs_le.mp (dist (l+w) (le_max_right ..))).2
  have hd : |t-QuinticSineGrid.angle k| ≤ d := abs_le.mpr ⟨by linarith only [hl,L],by linarith only [hu,U]⟩
  have hsin := (Real.abs_sin_sub_sin_le t (QuinticSineGrid.angle k)).trans hd
  have old := QuinticSineGrid.sample_correct _ QuinticPaired.quarter_valid k
  have near := abs_le.mp hsin
  have sample := abs_le.mp old
  have pad : 2+65536*d ≤ (padding N e:ℝ) := pad_ge N e hN
  have lower := Real.neg_one_le_sin t
  have upper := Real.sin_le_one t
  change ((max (-65536) (QuinticSineGrid.sample QuinticPaired.quarter k-(padding N e:ℤ)):ℤ):ℝ) ≤ _ ∧
    _ ≤ ((min 65536 (QuinticSineGrid.sample QuinticPaired.quarter k+(padding N e:ℤ)):ℤ):ℝ)
  push_cast
  constructor
  · apply max_le <;> linarith only [near.1,sample.1,pad,lower]
  · apply le_min <;> linarith only [near.2,sample.2,pad,upper]

end FineStrip
end EHP.Certificates


namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def magBin (Q : ℕ) (s : IntSpan) : ℕ := s.absLo.toNat*Q/65536
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def productBin (Q : ℕ) (s t : IntSpan) : ℤ := ((s.mul t).lo*(Q:ℤ))/4294967296

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem magBin_le (Q : ℕ) (hQ : 0 < Q) (s : IntSpan) (x : ℝ)
    (hx : s.Contains (65536*x)) :
    (magBin Q s:ℝ)/Q  ≤  |x| := by
  have hn : 0 ≤ s.absLo := le_max_left ..
  have habs : (s.absLo:ℝ)  ≤  |65536*x| := by
    simp only [IntSpan.absLo,Int.cast_max,Int.cast_zero,Int.cast_neg,max_le_iff]
    exact ⟨abs_nonneg _,hx.1.trans (le_abs_self _),(neg_le_neg hx.2).trans (neg_le_abs _)⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 65536)] at habs
  have hin : magBin Q s * 65536  ≤  s.absLo.toNat*Q := Nat.div_mul_le_self _ _
  have hr : (magBin Q s:ℝ)*65536  ≤  ((s.absLo.toNat:ℕ):ℝ)*Q := by exact_mod_cast hin
  rw [show ((s.absLo.toNat:ℕ):ℝ)=(s.absLo:ℝ) by exact_mod_cast Int.toNat_of_nonneg hn] at hr
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem productBin_le (Q : ℕ) (hQ : 0 < Q) (s t : IntSpan) (x y : ℝ)
    (hx : s.Contains (65536*x)) (hy : t.Contains (65536*y)) :
    (productBin Q s t:ℝ)/Q  ≤  x*y := by
  have hm := (IntSpan.mul_mem hx hy).1
  have hi : productBin Q s t*4294967296  ≤  (s.mul t).lo*(Q:ℤ) := by
    unfold productBin
    omega
  have hr : (productBin Q s t:ℝ)*4294967296  ≤  ((s.mul t).lo:ℝ)*(Q:ℝ) := by exact_mod_cast hi
  apply (div_le_iff₀ (show 0 < (Q:ℝ) by exact_mod_cast hQ)).mpr
  linarith only [hr,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

structure Grid where
  count : ℕ
  xDen : ℕ
  yDen : ℕ
  prodDen : ℕ
  heightDen : ℕ

/- Endpoints of both closed phase intervals in units of π/count. -/
structure Phase where
  topStart : ℕ
  topWidth : ℕ
  lowStart : ℕ
  lowWidth : ℕ

structure Bin where
  x : ℕ
  y : ℕ
  prod : ℤ

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.bin (g : Grid) (n d : ℕ) (b : Phase) (i : ℕ) : Bin :=
  let X := sinBox g.count (n*i) n
  let Y := sinBox g.count (d*i+b.lowStart) (d+b.lowWidth)
  let T := sinBox g.count ((n-2)*i+b.topStart) (n-2+b.topWidth)
  ⟨magBin g.xDen X,magBin g.yDen Y,productBin g.prodDen X T⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def correction {K : Type*} [Field K] [LinearOrder K] (b lo hi A : K) : K :=
  -(2*b*((if 0 ≤ A then lo else hi)*A))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem correction_bound (b lo v hi A actual : ℝ) (hb : 0 ≤ b) (hlo : 0 ≤ lo)
    (hlo' : lo ≤ v) (hv : v ≤ hi) (ha : A ≤ actual) :
    -(2*b*(v*actual)) ≤ correction b lo hi A := by
  have pos := hlo.trans hlo'
  have hvA := mul_le_mul_of_nonneg_left ha pos
  unfold correction
  split_ifs with hA
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hlo' hA).trans hvA) (by positivity))
  · exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonpos_right hv (le_of_not_ge hA)).trans hvA) (by positivity))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.test (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Prop :=
  let B := hasseRatio ℚ (m+d) d (m+d-2)
  hasseGridTest m d caps ((h:ℚ)/g.heightDen) ((s.x:ℚ)/g.xDen)
    (lower*((s.y:ℚ)/g.yDen)) (correction B top (caps (m+d-2)) ((s.prod:ℚ)/g.prodDen)) pair

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ) (pair : Bool) : Decidable (g.test m d caps lower top s h pair) := by
  unfold Grid.test hasseGridTest signedHasseStripTest
  infer_instance

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.valid (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Prop :=
  h.1 ≤ h.2 ∧ (0 < h.1 → g.test m d caps lower top s h.1 false) ∧
    (0 < h.2 → g.test m d caps lower top s h.2 true)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
instance (g : Grid) (m d : ℕ) (caps : ℕ→ℚ) (lower top : ℚ) (s : Bin)
    (h : ℕ×ℕ) : Decidable (g.valid m d caps lower top s h) := by
  unfold Grid.valid
  infer_instance

end EHP.Certificates.FineStrip


noncomputable section
open Polynomial Complex Set Finset
open EHP.Certificates EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Phase.Contains (b : Phase) (step φ γ : ℝ) : Prop :=
  φ∈Icc ((b.topStart:ℝ)*step) ((b.topStart+b.topWidth:ℕ)*step) ∧
  γ∈Icc ((b.lowStart:ℝ)*step) ((b.lowStart+b.lowWidth:ℕ)*step)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
def Grid.mass (g : Grid) (n d : ℕ) (height : Bin → ℕ×ℕ) (b : Phase) : ℕ :=
  ∑ i ∈ range g.count, let h := height (g.bin n d b i); h.1+h.2

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
private theorem phase_bounds (k i l w : ℕ) (a θ φ : ℝ)
    (hθ : θ∈Icc ((i:ℝ)*a) ((i+1:ℕ)*a))
    (hφ : φ∈Icc ((l:ℝ)*a) ((l+w:ℕ)*a)) :
    (k:ℝ)*θ+φ∈Icc ((k*i+l:ℕ)*a) ((k*i+l+(k+w):ℕ)*a) := by
  have hl := add_le_add (mul_le_mul_of_nonneg_left hθ.1 (Nat.cast_nonneg k)) hφ.1
  have hr := add_le_add (mul_le_mul_of_nonneg_left hθ.2 (Nat.cast_nonneg k)) hφ.2
  constructor
  · convert hl using 1 <;> push_cast <;> ring
  · convert hr using 1 <;> push_cast <;> ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 24000 in
theorem Grid.slice_of_test (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (p : ℂ[X]) (hp : p.Monic) (m d : ℕ)
    (hm : 3 ≤ m) (hd : p.natDegree=m+d) (hc : IsCentered p) (caps : ℕ→ℚ)
    (v top : ℚ) (htop₀ : 0 ≤ top)
    (hcap : ∀j,d < j → j ≤ m+d → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff d‖) (htop : (top:ℝ) ≤ ‖p.coeff (m+d-2)‖)
    (φ γ θ : ℝ) (phase : p.coeff (m+d-2)=(‖p.coeff (m+d-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff d*exp ((t:ℂ)*I)).im|=‖p.coeff d‖*|Real.sin (t+γ)|)
    (b : Phase) (phasebox : b.Contains (Real.pi/g.count) φ γ) (i : ℕ)
    (hθ : θ∈Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)))
    (t : ℕ) (pa : Bool) (test : g.test m d caps v top (g.bin (m+d) d b i) t pa)
    (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :
    if pa then (¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits ∨
      ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) (-h)).Splits)
    else ¬(realHasseSlice p d (exp ((θ:ℂ)*I)) h).Splits := by
  let n := m+d
  let u := exp ((θ:ℂ)*I)
  let s := g.bin n d b i
  let B := hasseRatio ℚ n d (n-2)
  let magX : ℚ := s.x/g.xDen
  let Y : ℚ := s.y/g.yDen
  let A : ℚ := s.prod/g.prodDen
  have bnd (k start width : ℕ) (β : ℝ)
      (hm' : β∈Icc ((start:ℝ)*(Real.pi/g.count)) ((start+width:ℕ)*(Real.pi/g.count))) :=
    phase_bounds k i start width _ θ β hθ hm'
  have θ₀ := bnd n 0 0 0 (by simp)
  simp only [add_zero] at θ₀
  have tX := sinBox_mem g.count (n*i) n gN _ θ₀.1 θ₀.2
  have tl := bnd d _ _ γ phasebox.2
  have tY := sinBox_mem g.count _ _ gN _ tl.1 tl.2
  have tt := bnd (n-2) _ _ φ phasebox.1
  have tT := sinBox_mem g.count _ _ gN _ tt.1 tt.2
  have castX : (magX:ℝ)=(s.x:ℝ)/g.xDen := by simp [magX]
  have castY : (Y:ℝ)=(s.y:ℝ)/g.yDen := by simp [Y]
  have castA : (A:ℝ)=(s.prod:ℝ)/g.prodDen := by simp [A]
  have lead : (u^n).im=Real.sin ((n:ℝ)*θ) := by
    rw [show u^n=_ from source_rotation_pow θ n,exp_ofReal_mul_I_im]
  have hx : (magX:ℝ) ≤ |(u^n).im| := by rw [lead,castX]; exact magBin_le _ gx _ _ tX
  have hy : (Y:ℝ) ≤ |Real.sin ((d:ℝ)*θ+γ)| := by rw [castY]; exact magBin_le _ gy _ _ tY
  have hY : 0 ≤ (Y:ℝ) := by rw [castY]; positivity
  have hS : ((v*Y:ℚ):ℝ) ≤ |(p.coeff d*u^d).im| := by
    rw [show u^d=_ from source_rotation_pow θ d,low,Rat.cast_mul]
    exact mul_le_mul hlin hy hY (norm_nonneg _)
  have prod : (A:ℝ) ≤ Real.sin ((n:ℝ)*θ)*Real.sin ((n-2:ℕ)*θ+φ) := by
    rw [castA]; exact productBin_le _ ga _ _ _ _ tX tT
  have hB : (B:ℝ)=hasseRatio ℝ n d (n-2) := by simp [B,hasseRatio]
  have subcoeff : ((rotatedHasseSlice p d u).coeff (m-2)).im=
      (B:ℝ)*(‖p.coeff (n-2)‖*Real.sin ((n-2:ℕ)*θ+φ)) := by
    rw [rotatedHasseSlice_coeff_im,show m-2+d=n-2 by dsimp only [n]; omega,hd,hB,
      show (p.coeff (n-2)*u^(n-2)).im = _ from coefficient_phase_projection _ (n-2) θ φ phase]
  have hcorr : -(2*(u^n).im*((rotatedHasseSlice p d u).coeff (m-2)).im)  ≤ 
      ((correction B top (caps (n-2)) A:ℚ):ℝ) := by
    have cast : ((correction B top (caps (n-2)) A:ℚ):ℝ)=
        correction (B:ℝ) (top:ℝ) (caps (n-2):ℝ) (A:ℝ) := by
      unfold correction
      split_ifs <;> push_cast at * <;> first | rfl | norm_cast at *
    rw [cast,lead,subcoeff]
    convert correction_bound (B:ℝ) (top:ℝ) ‖p.coeff (n-2)‖ _ (A:ℝ) _
      (by rw [hB]; unfold hasseRatio; positivity) (by exact_mod_cast htop₀) htop
      (hcap _ (by dsimp [n]; omega) (by dsimp [n]; omega)) prod using 1 <;> ring
  have ok := hasseGridTest_cast m d caps ((t:ℚ)/g.heightDen) magX (v*Y)
    (correction B top (caps (n-2)) A) pa test
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at ok
  exact nonsplit_hasse_of_grid_test p hp (by omega) hd hc u (norm_exp_ofReal_mul_I _) _ hcap hh hx hS hcorr pa ok

end EHP.Certificates.FineStrip


namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section

def localCheck (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Prop :=
  g.valid m 1 caps v top (g.bin (m+1) 1 b i) (heights i)

instance (g : Grid) (m : ℕ) (caps : ℕ → ℚ) (v top : ℚ) (b : Phase)
    (heights : ℕ → ℕ × ℕ) (i : ℕ) : Decidable (localCheck g m caps v top b heights i) := by
  unfold localCheck
  infer_instance

theorem localWitness (g : Grid) (gN : 0 < g.count) (gx : 0 < g.xDen)
    (gy : 0 < g.yDen) (ga : 0 < g.prodDen) (gh : 0 < g.heightDen)
    (m : ℕ) (hm : 3 ≤ m) (caps : ℕ → ℚ) (v top : ℚ) (htop : 0 ≤ top)
    (b : Phase) (heights : ℕ → ℕ × ℕ) (units : ℕ)
    (checked : ∀ i < g.count, localCheck g m caps v top b heights i)
    (mass : units ≤ ∑ i ∈ range g.count, ((heights i).1+(heights i).2))
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=m+1) (hc : IsCentered p)
    (hcap : ∀ j, 1 < j → j ≤ m+1 → ‖p.coeff j‖ ≤ (caps j:ℝ))
    (hlin : (v:ℝ) ≤ ‖p.coeff 1‖) (hsmall : (top:ℝ) ≤ ‖p.coeff (m+1-2)‖)
    (φ γ : ℝ) (phase : p.coeff (m+1-2)=(‖p.coeff (m+1-2)‖:ℂ)*exp ((φ:ℂ)*I))
    (low : ∀ t : ℝ, |(p.coeff 1*exp ((t:ℂ)*I)).im|=‖p.coeff 1‖*|Real.sin (t+γ)|)
    (hb : b.Contains (Real.pi/g.count) φ γ) :
    ∃ A C : ℕ → ℝ,
      (∀ i < g.count, 0 ≤ A i ∧ A i ≤ C i) ∧
      (let bad := fun θ h : ℝ => ¬(realHasseSlice p 1 (exp ((θ:ℂ)*I)) h).Splits
       ∀ i < g.count, ∀ θ ∈ Icc ((i:ℝ)*(Real.pi/g.count)) ((i+1:ℕ)*(Real.pi/g.count)),
         (∀ h ∈ Ioc 0 (A i), bad θ h ∧ bad θ (-h)) ∧
         (∀ h ∈ Ioc (A i) (C i), bad θ h ∨ bad θ (-h))) ∧
      (Real.pi/g.count)*((units:ℝ)/g.heightDen) ≤
        (Real.pi/g.count)*∑ i ∈ range g.count,(A i+C i) := by
  let A (i : ℕ) := ((heights i).1:ℝ)/g.heightDen
  let C (i : ℕ) := ((heights i).2:ℝ)/g.heightDen
  have pos (i : ℕ) (hi : i < g.count) : 0 ≤ A i ∧ A i ≤ C i := by
    have h : (heights i).1 ≤ (heights i).2 := (checked i hi).1
    exact ⟨by dsimp [A]; positivity,div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)⟩
  refine ⟨A,C,pos,?_,?_⟩
  · dsimp only
    intro i hi θ hθ
    have useTest (t : ℕ) (pair : Bool)
        (ht : g.test m 1 caps v top (g.bin (m+1) 1 b i) t pair)
        (h : ℝ) (hh : |h| ≤ (t:ℝ)/g.heightDen) :=
      g.slice_of_test gN gx gy ga p hp m 1 hm hd hc caps v top htop hcap hlin hsmall
        φ γ θ phase low b hb i hθ t pair ht h hh
    constructor
    · intro h hh
      have ht : 0 < (heights i).1 := by
        by_contra! hz
        have he : A i=0 := by simp [A,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hh.1)
      have y : |h| ≤ A i := by rw [abs_of_pos hh.1]; exact hh.2
      exact ⟨useTest _ false ((checked i hi).2.1 ht) h y,
        useTest _ false ((checked i hi).2.1 ht) (-h) (by simpa only [abs_neg] using y)⟩
    · intro h hh
      have hpos : 0 < h := (pos i hi).1.trans_lt hh.1
      have ht : 0 < (heights i).2 := by
        by_contra! hz
        have he : C i=0 := by simp [C,Nat.eq_zero_of_le_zero hz]
        exact (not_lt_of_ge hh.2) (he ▸ hpos)
      have y : |h| ≤ C i := by rw [abs_of_pos hpos]; exact hh.2
      exact useTest _ true ((checked i hi).2.2 ht) h y
  · have sum : (units:ℝ) ≤ ∑ i ∈ range g.count,(((heights i).1:ℝ)+(heights i).2) := by exact_mod_cast mass
    have h := div_le_div_of_nonneg_right sum (Nat.cast_nonneg g.heightDen : (0:ℝ) ≤ g.heightDen)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [A,C,←add_div,sum_div] using h
end
end EHP.Certificates.FineStrip

namespace EHP.Certificates.FineStrip
open Polynomial Complex Set Finset
noncomputable section
def localGrid : Grid := ⟨768,32,32,32,1024⟩
def localCaps : ℕ → ℚ
| 2 => 786/1000
  | 3 => 600/1000
  | 4 => 750/1000
  | 6 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f1d00,0x401d00,0x110011401d01,0x1e001d401d02,0x2a0029401d03,0x350033401d04,0x3f003d401d05,0x490046401d06,0x50004c411d06,0x590054411d07,0x62005c411d08,0x6a0064411d09,0x78006f421d0a,0x800076421d0b,0x8c0080431d0c,0x940086431d0d,0x9f0090441d0e,0xa70095441d0f,0xaa0098451d0f,0xb2009e451d10,0xbb00a4461c11,0xc500ab471c12,0xcf00b2481c13,0xd700b6481c14,0xd900b8491c14,0xe000bc491c15,0xe300be4a1c15,0xea00c24a1c16,0xf400c84b1c17,0xf600c94c1c17,0xfd00cc4c1c18,0xff00ce4d1c18,0x10600d14d1c19,0x10900d24e1c19,0x10b00d44f1c19,0x11200d64f1c1a,0x11400d8501c1a,0x11b00da501c1b,0x11b00d7511b1b,0x12200d9511b1c,0x12400da521b1c,0x12d00dd531b1d,0x12f00de541b1d,0x13800e0551b1e,0x13a00e0561b1e,0x13b00e1571b1e,0x14200e2571b1f,0x14400e3581b1f,0x14200dd581a1f,0x14400de591a1f,0x14500de5a1a1f,0x14000de5b1a1e,0x13c00d85a191e,0x13e00d85b191e,0x13500d85a191d,0x12f00d75a191c,0x12d00d659191c,0x12600d659191b,0x11e00d458191a,0x11300cd571819,0x10b00cb561818,0x10200c9551817,0xfa00c6541816,0xf400c4541815]
  | 1 => #[0xf100c3531815,0xeb00c1531814,0xe900bf521814,0xe000bb511813,0xd800b5511712,0xd600b4501712,0xd000b1501711,0xcd00af4f1711,0xc400aa4e1710,0xbe00a64e170f,0xbb00a44d170f,0xb2009e4c170e,0xac009a4c170d,0xa300934b170c,0x9f00904a170c,0x95008849160b,0x8e008349160a,0x8b008048160a,0x800077471609,0x7a0073471608,0x6f0069461607,0x64005f451606,0x580055441605,0x4b0049431604,0x440043431503,0x3c003b421503,0x2b002a411502,0x240024411501,0x401500,0x3f1500,0x3e1500,0x3d1501,0x3d1502,0x3c1503,0x3b1503,0x3b1404,0x3a1405,0x3a1406,0x391406,0x391407,0x381408,0x381409,0x37140a,0x36130b,0x1b001136130c,0x24001835130d,0x39002b35130e,0x49003835130f,0x40002f34130f,0x4f003c341310,0x5c0046341311,0x68004f341312,0x65004c341212,0x700054341213,0x7b005b341214,0x80005e331215,0x850062341215,0x8e0068341216,0x98006e341217,0xa10073341218,0x9d006f341118,0xa60073341119,0xaa0076351119,0xb2007a35111a]
  | 2 => #[0xbb007e35111b,0xbe008036111b,0xc6008436111c,0xc3007e36101c,0xc6008037101c,0xce008337101d,0xd1008538101d,0xdb008939101e,0xde008a3a101e,0xda00843a0f1e,0xdd00863b0f1e,0xe400873b0f1f,0xe700883c0f1f,0xea00893d0f1f,0xed008a3e0f1f,0xeb00843f0e1f,0xee0085400e1f,0xf00086410e1f,0xf20086420e1f,0xf40087430e1f,0xea007f430d1e,0xec007f440d1e,0xee0080450d1e,0xea0080460d1d,0xec0080470d1d,0xe20078470c1c,0xe50078480c1c,0xdf0078480c1b,0xe10078490c1b,0xdc0078490c1a,0xd60078490c19,0xd30070490b19,0xd500724a0b19,0xd000724a0b18,0xca00724a0b17,0xc500724a0b16,0xbd00724a0a15,0xb800724a0a14,0xb300724a0a13,0xae00724a0a12,0xa900724a0a11,0x9e006c490910,0x99006c49090f,0x94006c49090e,0x8c006648090d,0x87006648090c,0x7e005f47090b,0x78005f47080a,0x6e0058460809,0x6a0058460808,0x600050450807,0x5b0050450806,0x55004b440806,0x500048440705,0x44003e430704,0x40003e430703,0x370034420703,0x270026410702,0x240024410701,0x400700,0x3f0700,0x3e0600,0x3d0601,0x3c0602]
  | 3 => #[0x3c0603,0x3b0603,0x3a0604,0x390605,0x380606,0x380506,0x370507,0x360508,0x350509,0x35050a,0x34050a,0x33050b,0x32040c,0x31040d,0x30040e,0x30040f,0x2f040f,0x2e0410,0x2e0411,0x2d0411,0x2c0312,0x2b0313,0x2b0314,0x2a0314,0x290315,0x290215,0x280216,0x280217,0x270217,0x270218,0x260218,0x260219,0x250219,0x24011a,0x23011b,0x23011c,0x22011c,0x22011d,0x21001d,0x21001e,0x20001e,0x21001f,0x22001f,0x23001f,0x24001f,0x25001f,0x25001e,0x26001e,0x27001e,0x27011e,0x28011d,0x29011d,0x2a011d,0x2a011c,0x2b011c,0x2c011c,0x2c021b,0x2d021b,0x2e021a,0x2f0219,0x300219,0x310218,0x130001320317,0x270007330317]
  | 4 => #[0x130002330316,0x150002340315,0x170003350314,0x3a0013360414,0x2f000e360413,0x2f000f370412,0x300011380411,0x3b0017390411,0x310012390410,0x3300153a040f,0x3c001f3b050e,0x32001a3b050d,0x2700133b050c,0x34001d3c050c,0x2a00163c050b,0x2d001b3d050a,0x2700193d0609,0x2b001f3e0608,0x2000163e0607,0x1000093e0606,0x1c00163f0605,0xe000a3f0604,0x3f0603,0x3f0703,0x3f0702,0x3f0701,0x3f0803,0x3e0803,0x3e0804,0x3e0805,0x1800123e0806,0x3d0806,0xe00083d0807,0xb00053c0908,0x2300183c0909,0x3100233c090a,0x2100153b090a,0x3000213b090b,0x30001f3a090c,0x31001f39090d,0x43002d390a0e,0x45002d380a0f,0x47002d370a10,0x4a002e360a11,0x4d002e350a12,0x50002f340a13,0x5a0036330b14,0x5e0038320b15,0x560032310b15,0x620039310b16,0x66003a300b17,0x5f00362f0b17,0x7000422f0c18,0x6a003e2e0c18,0x6f003f2d0c19,0x69003b2c0c19,0x6e003d2b0c1a,0x73003f2a0c1b,0x740041290d1b,0x7f0048290d1c,0x7a0044280d1c,0x7f0046270d1d,0x7a0042260d1d,0x75003e250d1d]
  | 5 => #[0x800045250d1e,0x820048240e1e,0x7c0044230e1e,0x830047220e1f,0x7e0043210e1f,0x840049210f1f,0x7f0045200f1f,0x85004c20101f,0x79004420101e,0x7e004821101e,0x71004021101d,0x77004621111d,0x7d004a22111d,0x70004222111c,0x76004723111c,0x68003d23111b,0x60003824111a,0x5d0039251219,0x64003f261219,0x550033261218,0x5c003a271218,0x4c002d271217,0x540034281217,0x420027281216,0x38001f291215,0x33001d2a1314,0x3e00272b1314,0x2500132b1313,0x1200052c1312,0x2d1311,0x19000b2e1311,0x2e1310,0x2f130f,0x30130f,0x30130e,0x31140d,0x32140c,0x33140b,0x34140a,0x35140a,0x351409,0x361408,0x371407,0x381506,0x391506,0x391505,0x3a1504,0x240024411601,0x2b002a411602,0x3c003b421603,0x52004f431605,0x5f005a441606,0x6a0065451607,0x71006a451608,0x790070451709,0x84007946170a,0x8b007e46170b,0x95008747170c,0x9c008b47170d,0xa3009047170e,0xaa009447170f,0xad009748170f,0xb4009b481710,0xbc00a1481811]
  | 6 => #[0xc300a5481812,0xca00a9481813,0xd100ac481814,0xd800b0481815,0xdf00b3481816,0xe400b4471817,0xeb00b7471818,0xed00bb471918,0xf400be471919,0xf200bc461919,0xf900bf46191a,0xf700bd45191a,0xff00c045191b,0x10400c244191c,0x10a00c343191d,0x10700c142191d,0x10a00c5421a1d,0x11000c7411a1e,0x10e00c6401a1e,0x10b00c43f1a1e,0x11300c73f1a1f,0x11100c53e1a1f,0x10e00c33d1a1f,0x10b00c23c1a1f,0x10900c03b1a1f,0x10900c23a1b1f,0x10600c0391b1f,0x10300be381b1f,0x10100bc371b1f,0xf800b9371b1e,0xf500b6361b1e,0xf200b4351b1e,0xe600ad341b1d,0xe300ab331b1d,0xdd00a9331c1c,0xd900a7321c1c,0xd000a1321c1b,0xc6009b321c1a,0xb90092311c19,0xaf008b311c18,0xa50084311c17,0x9a007c311c16,0x8f0074311c15,0x84006b311c14,0x780062311c13,0x73005f321d12,0x660055321d11,0x5f004f331d10,0x500042331d0f,0x49003c341d0e,0x36002c341d0d,0x1a0012341d0c,0x2c0023351d0c,0x351d0b,0x361d0a,0x371d09,0x371d08,0x381d07,0x391d06,0x3a1d05,0x3a1d04,0x3b1d03,0x3c1d03,0x3d1d02]
  | 7 => #[0x3d1e01,0x3e1e00,0x3f1e00,0x401e00,0x240024411e01,0x2c002c411e02,0x3e003d421e03,0x460045431e03,0x540052441e04,0x5b0058441e05,0x670064451e06,0x6c0068461e06,0x73006e461e07,0x7e0078471e08,0x890082481e09,0x900087481e0a,0x94008b491e0a,0x9e00944a1e0b,0xa8009c4b1e0c,0xb200a34c1e0d,0xbb00ab4d1e0e,0xc200b04d1e0f,0xc500b24e1e0f,0xce00b94f1e10,0xd500bd4f1e11,0xd800bf501e11,0xde00c3501e12,0xe100c5511e12,0xea00cb521e13,0xf100cf521e14,0xf300d1531e14,0xfa00d4531e15,0xfc00d6541e15,0x10300d9541e16,0x10c00dd551e17,0x11500e1561e18,0x11c00e4561e19,0x11e00e5571e19,0x11f00e8571f19,0x12500e7571e1a,0x12700e9581e1a,0x12f00ee581f1b,0x12e00eb581e1b,0x13500ec581e1c,0x13800f1591f1c,0x14000f3591f1d,0x14700f5591f1e,0x14f00f6591f1f,0x14d00f5581f1f,0x14b00f4571f1f,0x14a00f4561f1f,0x14800f3551f1f,0x13e00f0541f1e,0x13d00ef531f1e,0x13b00ee521f1e,0x13300ec521f1d,0x13100eb511f1d,0x13000e7511e1d,0x12e00e6501e1d,0x12800e7501f1c,0x12400e34f1e1c,0x11d00e24e1f1b,0x11b00df4e1e1b,0x11100da4d1e1a]
  | 8 => #[0x10f00d94c1e1a,0x10800d64c1e19,0x10600d44b1e19,0xfc00cf4a1e18,0xf200c9491e17,0xf000c7481e17,0xe800c3481e16,0xde00bd471e15,0xd400b6461e14,0xca00af451e13,0xc200aa451e12,0xbf00a7441e12,0xb800a2441e11,0xad009a431e10,0xa50094431e0f,0xa10091421e0f,0x99008b421e0e,0x910084421e0d,0x85007a411e0c,0x7c0073411e0b,0x74006c411e0a,0x6f0067401e0a,0x660060401e09,0x5d0057401e08,0x53004f401e07,0x4a0046401e06,0x40003d3f1e06,0x3400323f1e05,0x2700253f1e04,0x1600153f1e03,0x3f1e02,0x3f1e01,0x61005b411c08,0x6a0063411c09,0x77006e421c0a,0x7f0075421c0b,0x8b007f431c0c,0x930085431c0d,0x9e008e441c0e,0xa60094441c0f,0xa90097451c0f,0xb1009c451c10,0xe100bc4a1b15,0xe800c04a1b16,0xf200c54b1b17,0xf400c64c1b17,0xfb00c94c1b18,0xfe00cb4d1b18,0x10500ce4d1b19,0x10700cf4e1b19,0x10900d14f1b19,0x11000d34f1b1a,0x11200d4501b1a,0x11900d6501b1b,0x12b00d8531a1d,0x12d00d9541a1d,0x13600db551a1e,0x13700db561a1e,0x13900dc571a1e,0x14000dd571a1f,0x14100d859191f,0x14300d85a191f,0x13a00d25a181e,0x13300d25a181d]
  | 9 => #[0x12c00d15a181c,0x12b00d159181c,0x12400d059181b,0x11c00cf58181a,0x11100c8571719,0x10900c7561718,0x10100c5551717,0xf800c2541716,0xf200c1541715,0xf000bf531715,0xea00bd531714,0xe700bc521714,0xdd00b5511613,0xd700b2511612,0xd500b1501612,0xce00ae501611,0xcc00ac4f1611,0xc300a74e1610,0xbd00a44e160f,0xba00a24d160f,0xb1009c4c160e,0xab00984c160d,0xa100904b150c,0x9d008d4a150c,0x94008649150b,0x8e008249150a,0x8a007f48150a,0x800076471509,0x790072471508,0x6f0069461507,0x63005f451506,0x570054441505,0x4b0048431504,0x440042431403,0x3c003a421403,0x2b002a411402,0x240024411401,0x401400,0x3f1400,0x3e1400,0x3d1401,0x3d1302,0x3c1303,0x3b1303,0x3b1304,0x3a1305,0x3a1306,0x391306,0x391307,0x381308,0x381309,0x37130a,0x37120a,0x36120b,0x15000c36120c,0x1f001435120d,0x36002735120e,0x46003535120f,0x3c002b34120f,0x4c0038341210,0x590043341211,0x56003f341111,0x620048341112,0x6d0050341113]
  | 10 => #[0x780058341114,0x7c005a331115,0x82005e341115,0x8b0064341116,0x910065341017,0x9a006a341018,0xa3006f341019,0xa70072351019,0xaf007535101a,0xb30074350f1b,0xb70076360f1b,0xbf0079360f1c,0xc2007b370f1c,0xca007d370f1d,0xcd007f380f1d,0xd3007c390e1e,0xd6007e3a0e1e,0xd9007f3b0e1e,0xe000803b0e1f,0xe300813c0e1f,0xe500833d0e1f,0xe1007b3d0d1f,0xe4007c3e0d1f,0xe6007d3f0d1f,0xe9007e400d1f,0xeb007e410d1f,0xed007f420d1f,0xe90077420c1f,0xeb0077430c1f,0xe50077430c1e,0xe70077440c1e,0xe90078450c1e,0xe1006f460b1d,0xe3006f470b1d,0xde006f470b1c,0xe00070480b1c,0xd60067480a1b,0xd8006c490a1b,0xd3006c490a1a,0xce006c490a19,0xd100724a0a19,0xcc00724a0a18,0xc300724a0917,0xbe00724a0916,0xb900724a0915,0xb400724a0914,0xaf00724a0913,0xa700724a0812,0xa300724a0811,0x9b006c490810,0x96006c49080f,0x8f006c49070e,0x87006648070d,0x83006648070c,0x7a005f47070b,0x76005f47070a,0x6d0058460709,0x680058460708,0x5d0050450607,0x590050450606,0x530048440606,0x4f0048440605,0x43003e430604,0x3f003e430603]
  | 11 => #[0x370033420603,0x270025410602,0x240024410501,0x400500,0x3f0500,0x3e0500,0x3d0501,0x3c0502,0x3c0403,0x3b0403,0x3a0404,0x390405,0x380406,0x370407,0x360408,0x350409,0x35030a,0x34030a,0x33030b,0x32030c,0x31030d,0x30020e,0x30020f,0x2f020f,0x2e0210,0x2e0211,0x2d0211,0x2c0212,0x2b0213,0x2b0114,0x2a0114,0x290115,0x280116,0x280117,0x270117,0x270118,0x260018,0x260019,0x250019,0x24001a,0x23001b,0x23001c,0x22001c,0x22001d,0x23011f,0x24011f,0x25011f,0x25021e,0x26021e,0x27021e,0x28021d,0x29021d,0x2a021d,0x2a031c,0x2b031c,0x2c031c,0x2c031b,0x2d031b,0x2e031a,0x2a00082e041a,0x2800072f0419,0x34000c300419,0x33000c310418,0x31000c320417]
  | 12 => #[0x3c0011330417,0x30000c330416,0x3e0016340515,0x3d0017350514,0x46001c360514,0x3c0017360513,0x3b0018370512,0x430021380611,0x4c0027390611,0x430023390610,0x4200243a060f,0x4200263b060e,0x3900203b060d,0x2e001a3b060c,0x3e00293c070c,0x3400223c070b,0x3600253d070a,0x2b001e3d0709,0x2f00233e0708,0x23001a3e0707,0x15000e3e0706,0x21001b3f0805,0x1300103f0804,0x3f0802,0x3f0801,0x3f0800,0x3f0900,0x3f0901,0x3f0902,0x3f0903,0x3e0903,0x3e0904,0x400023e0a05,0x1e00183e0a06,0x3d0a06,0x1800113d0a07,0x13000b3c0a08,0x26001c3c0a09,0x3400273c0a0a,0x26001a3b0a0a,0x3400253b0a0b,0x3800283a0b0c,0x3a0028390b0d,0x460031390b0e,0x490032380b0f,0x4c0032370b10,0x530038360c11,0x570039350c12,0x5b003a340c13,0x5f003c330c14,0x63003d320c15,0x61003d310d15,0x6c0044310d16,0x710046300d17,0x6b00422f0d17,0x7500482f0d18,0x7000442e0d18,0x7500462d0d19,0x6f00412c0d19,0x7a00492b0e1a,0x7f004c2a0e1b,0x7a0048290e1b,0x85004e290e1c,0x80004a280e1c]
  | 13 => #[0x86004c270e1d,0x810049260e1d,0x86004f260f1d,0x81004b250f1d,0x8d0051250f1e,0x88004e240f1e,0x83004a230f1e,0x89004d220f1f,0x8f005322101f,0x8a005021101f,0x8b005220111f,0x7f004a20111e,0x8a005421121e,0x7d004c21121d,0x82005022121d,0x75004722121c,0x7b004c23121c,0x6d004323121b,0x6b004324131a,0x62003e251319,0x690044261319,0x5a0039261318,0x61003f271318,0x510033271317,0x590039281317,0x48002c281316,0x3e0025291315,0x43002a291415,0x3900222a1414,0x43002c2b1414,0x2d00192b1413,0x1d000e2c1412,0x2d1411,0x2100122e1411,0x2e1410,0x2f150f,0x30150f,0x30150e,0x31150d,0x32150c,0x33150b,0x34150a,0x35150a,0x351509,0x361508,0x371507,0x381606,0x391606,0x391605,0x3a1604,0x3b1603,0x3c1603,0x3d1602,0x3d1601,0x3e1600,0x3f1600,0x3f1700,0x401700,0x240024411701,0x2b002a411702,0x3d003b421703,0x4b0049431704,0x52004f431705,0x5f005b441706]
  | 14 => #[0x6b0065451707,0x72006c451808,0x790071451809,0x84007b46180a,0x8b008046180b,0x96008847180c,0x9d008d47180d,0xa4009147180e,0xab009647180f,0xae009948180f,0xb5009d481810,0xbd00a3481911,0xc400a7481912,0xcb00ab481913,0xd200af481914,0xd900b3481915,0xe100b6481916,0xe500b8471917,0xf400c0461a19,0xfb00c3461a1a,0xf900c1451a1a,0x10100c4451a1b,0x10600c5441a1c,0x10c00c7431a1d,0x11000ca401b1e,0x10d00c83f1b1e,0x11600cb3f1b1f,0x11300c93e1b1f,0x11100c73d1b1f,0x10e00c63c1b1f,0x10b00c43b1b1f,0x10600c2381c1f,0x10300c0371c1f,0xfa00bc371c1e,0xf800ba361c1e,0xf500b8351c1e,0xe900b1341c1d,0xe600af331c1d,0xbb0095311d19,0xb1008e311d18,0xa70087311d17,0x9c007f311d16,0x910077311d15,0x86006e311d14,0x7a0064311d13,0x361e0a,0x371e09,0x371e08,0x381e07,0x391e06,0x3a1e05,0x3a1e04,0x3b1e03,0x3c1e03,0x3d1e02,0xeb00cd521f13,0xfb00d6531f15,0x10d00e0551f17,0x11600e4561f18,0x11d00e7561f19,0x12600eb571f1a,0x12800ec581f1a,0x13700f0581f1c,0x14700ef561e1f]
  | 15 => #[0x14600ef551e1f,0x13c00ec541e1e,0x13b00eb531e1e,0x13900ea521e1e,0x13100e8521e1d,0x12600e4501e1c,0x65005f401d09,0x5c0057401d08,0x53004e401d07,0x40003c3f1d06,0x3400313f1d05,0x2600253f1d04,0x1500143f1d03,0x3f1d02,0x3f1d01,0x3f1c00,0x401c00,0x110011401c01,0x1e001d401c02,0x290028401c03,0x340033401c04,0x3f003c401c05,0x490045401c06,0x4f004c411c06,0x580054411c07,0x9d008d441b0e,0xa50092441b0f,0xa80095451b0f,0xaf009a451b10,0xba00a2461b11,0xc400a9471b12,0xce00b0481b13,0xd500b4481b14,0xd800b6491b14,0xdf00ba491b15,0xfa00c64c1a18,0xfc00c84d1a18,0x10300ca4d1a19,0x10500cc4e1a19,0x10700cd4f1a19,0x10e00cf4f1a1a,0x11000d0501a1a,0x11700d2501a1b,0x11900d3511a1b,0x12000d5511a1c,0x12200d6521a1c,0x12b00d454191d,0x13300d655191e,0x13500d656191e,0x13700d757191e,0x13e00d757191f,0x13f00d858191f,0x14000d25a181f,0x13b00d25b181e,0x13100cc5a171d,0x12a00cc5a171c,0x12800cb59171c,0x12200cb59171b,0x11a00ca58171a,0x10f00c3571619,0x10700c2561618,0xff00c0551617,0xf700be541616,0xf000bd541615]
  | 16 => #[0xee00bb531615,0xe600b6531514,0xe400b4521514,0xdc00b1511513,0xd600af511512,0xd300ad501512,0xcd00ab501511,0xcb00a94f1511,0xc200a54e1510,0xbc00a24e150f,0xb900a04d150f,0xb0009a4c150e,0xaa00974c150d,0xa0008f4b140c,0x9c008c4a140c,0x93008549140b,0x8d008149140a,0x89007d48140a,0x7f0075471409,0x790071471408,0x6e0068461407,0x63005e451406,0x62005e451306,0x570053441305,0x4a0047431304,0x440042431303,0x3c003a421303,0x2a002a411302,0x240024411301,0x401300,0x3f1300,0x3e1300,0x3d1201,0x3d1202,0x3c1203,0x3b1203,0x3b1204,0x3a1205,0x3a1206,0x391206,0x391207,0x381208,0x381109,0x37110a,0x36110b,0xc000536110c,0x19000e35110d,0x32002335110e,0x43003135110f,0x34002334100f,0x450031341010,0x53003b341011,0x5f0045341012,0x6a004d341013,0x740054341014,0x760051330f15,0x7b0056340f15,0x84005b340f16,0x8e0061340f17,0x960065340f18,0x9f006a340f19,0x9f0067350e19,0xa7006b350e1a,0xaf006e350e1b]
  | 17 => #[0xb30070360e1b,0xba0073360e1c,0xbe0075370e1c,0xc50077370e1d,0xc40072380d1d,0xce0076390d1e,0xd100773a0d1e,0xd400783b0d1e,0xdb00793b0d1f,0xd900733c0c1f,0xdc00743d0c1f,0xdf00753e0c1f,0xe100753f0c1f,0xdf006e400b1f,0xe1006e410b1f,0xe3006f420b1f,0xe5006f430b1f,0xda0066430a1e,0xdd0066440a1e,0xdf0066450a1e,0xdc0067460a1d,0xde0067470a1d,0xd4005f47091c,0xd6006648091c,0xd1006648091b,0xd3006c49091b,0xcf006c49091a,0xca006c490919,0xc5006c490819,0xc700724a0819,0xc300724a0818,0xbe00724a0817,0xba00724a0816,0xb100724a0715,0xac00724a0714,0xa800724a0713,0xa400724a0712,0xa000724a0711,0x94006c490610,0x90006c49060f,0x8c006c49060e,0x84006648060d,0x80006648060c,0x78005f47060b,0x72005f47050a,0x690058460509,0x650058460508,0x5c0050450507,0x580050450506,0x520048440506,0x4d0048440405,0x42003e430404,0x3e003e430403,0x350033420403,0x260024410402,0x240024410401,0x400400,0x3f0400,0x3e0300,0x3d0301,0x3c0302,0x3c0303,0x3b0303,0x3a0304]
  | 18 => #[0x390205,0x380206,0x370207,0x360208,0x350209,0x35020a,0x34020a,0x33020b,0x32010c,0x31010d,0x30010e,0x30010f,0x2f010f,0x2e0110,0x2e0111,0x2d0011,0x2c0012,0x2b0013,0x2b0014,0x2a0014,0x290015,0x280016,0x280017,0x270017,0x270018,0x20011e,0x21011e,0x21011f,0x22021f,0x23021f,0x24021f,0x24031f,0x25031f,0x25031e,0x26031e,0x27041e,0x28041d,0x12000129041d,0x2600062a041d,0x400002a041c,0x2200052b041c,0x3000092c041c,0x39000e2c051b,0x4200132d051b,0x3f00122e051a,0x3d00122f0519,0x460016300519,0x50001f310618,0x4d001f320617,0x550024330617,0x4b001f330616,0x49001f340615,0x47001f350614,0x57002c360714,0x4d0027360713,0x4c0028370712,0x4a0028380711,0x52002e390711,0x490029390710,0x48002b3a070f,0x4c00323b080e,0x43002c3b080d,0x3800253b080c,0x42002e3c080c]
  | 19 => #[0x3800273c080b,0x39002a3d080a,0x3200263d0909,0x3400293e0908,0x2900213e0907,0x1b00153e0906,0x22001d3f0905,0x1500123f0904,0x3f0a03,0x3f0a02,0x3f0a01,0x3f0a00,0x3f0b03,0x3e0b03,0x3e0b04,0xb00073e0b05,0x20001a3e0b06,0x3d0b06,0x1b00153d0b07,0x1c00143c0c08,0x2d00233c0c09,0x39002d3c0c0a,0x2d00213b0c0a,0x3a002c3b0c0b,0x3c002c3a0c0c,0x3e002c390c0d,0x4d0039390d0e,0x50003a380d0f,0x53003b370d10,0x57003c360d11,0x5b003e350d12,0x5f003f340d13,0x670046330e14,0x6c0048320e15,0x660043310e15,0x70004a310e16,0x75004c300e17,0x7000472f0e17,0x7a004d2f0e18,0x7500492e0e18,0x7f00512d0f19,0x79004c2c0f19,0x7f004f2b0f1a,0x8500512a0f1b,0x80004d290f1b,0x8a0054290f1c,0x850050280f1c,0x8b005628101c,0x91005827101d,0x8c005526101d,0x87005125101d,0x92005725101e,0x8d005424101e,0x89005023101e,0x8e005623111e,0x95005922111f,0x90005621111f,0x91005820121f,0x85005020121e,0x8a005520131e,0x8f005921131e,0x82005121131d,0x87005522131d,0x7b004d22131c]
  | 20 => #[0x80005123131c,0x73004823131b,0x78004d23141b,0x70004824141a,0x670043251419,0x6e0049261419,0x5f003e261418,0x660044271418,0x560038271417,0x620043281517,0x520036281516,0x48002f291515,0x3e00282a1514,0x4800302b1514,0x33001f2b1513,0x2500152c1512,0x1100062d1511,0x2800182e1511,0x2e1510,0x2f160f,0x7000130160f,0x30160e,0x31160d,0x32160c,0x33160b,0x34160a,0x35160a,0x351609,0x361708,0x371707,0x381706,0x391706,0x391705,0x3a1704,0x3b1703,0x3c1703,0x3d1702,0x3d1701,0x3e1700,0x3f1800,0x401800,0x240024411801,0x2b002b411802,0x3d003b421803,0x4b0049431804,0x530050431805,0x5f005b441806,0x6b0066451807,0x7a0072451909,0x85007c46190a,0x8c008146190b,0x97008947190c,0x9e008e47190d,0xa5009347190e,0xac009847190f,0xaf009b48190f,0xb6009f481910,0xc500aa481a12,0xcd00ae481a13,0xd400b2481a14,0xdb00b5481a15,0xe200b9481a16,0xe700bb471a17,0xef00be471a18]
  | 21 => #[0xf600c1471a19,0xfb00c4451b1a,0x10300c8451b1b,0x10800c9441b1c,0x10e00cb431b1d,0x10c00c9421b1d,0x11200cb411b1e,0x11600cd3e1c1f,0x11300cb3d1c1f,0x11000ca3c1c1f,0x10e00c83b1c1f,0x10b00c63a1c1f,0x10900c4391c1f,0xeb00b4341d1d,0xe800b2331d1d,0xdf00ad331d1c,0xdc00aa321d1c,0xd200a4321d1b,0xc9009e321d1a,0x750062321e12,0x680057321e11,0x610051331e10,0x520045331e0f,0x4b003f341e0e,0x38002e341e0d,0x1e0016341e0c,0x2f0026351e0c,0x80003351e0b,0x9f00944a1f0b,0xb200a54c1f0d,0xc600b34e1f0f,0xcf00ba4f1f10,0xd600bf4f1f11,0xd900c1501f11,0xdf00c5501f12,0xe200c7511f12,0xf200d1521f14,0xf400d3531f14,0xfd00d8541f15,0x10400db541f16,0x14500f0591e1e,0x14d00f2591e1f,0x14b00f1581e1f,0x14900f0571e1f,0xb600a0441d11,0xac0098431d10,0xa40092431d0f,0xa0008f421d0f,0x980089421d0e,0x900083421d0d,0x840079411d0c,0x7c0072411d0b,0x73006b411d0a,0x6e0066401d0a,0x3f1b00,0x401b00,0x110011401b01,0x1e001d401b02,0x290028401b03,0x290028401a03,0x340032401a04,0x3e003b401a05,0x480044401a06,0x4e004b411a06]
  | 22 => #[0x570052411a07,0x60005a411a08,0x680061411a09,0x75006c421a0a,0x7d0073421a0b,0x89007d431a0c,0x910083431a0d,0x9c008b441a0e,0xa2008f44190f,0xa6009245190f,0xad0097451910,0xb7009e461911,0xc100a5471912,0xd500b1491914,0xdc00b5491915,0xde00b74a1915,0xe500ba4a1916,0xef00be4b1917,0xf100c04c1917,0xf600bf4c1818,0xf800c04d1818,0xff00c34d1819,0x10100c44e1819,0x10300c54f1819,0x10a00c74f181a,0x10c00c850181a,0x11300c950181b,0x11500ca51181b,0x11c00cc51181c,0x11e00cd52181c,0x12400c953171d,0x12600c954171d,0x12e00ca55171e,0x13000cb56171e,0x13200cb57171e,0x13900cb57171f,0x13a00cc58171f,0x13c00cc59171f,0x13900c559161f,0x13b00c65a161f,0x13600c65b161e,0x13400bf5b151e,0x13200bf5a151e,0x12c00bf5a151d,0x12500bf5a151c,0x12400be59151c,0x12100b859141c,0x11b00b859141b,0x11300b758141a,0x10b00b7571419,0x10300b6561418,0xfb00b5551417,0xf900af551317,0xf100ae541316,0xeb00ae541315,0xe900ad531315,0xe300ac531314,0xe100ab521314,0xd900a9511313,0xd300a8511312,0xd000a6501312,0xca00a5501311,0xc6009f4f1211,0xbe009b4e1210]
  | 23 => #[0xb8009a4e120f,0xb500974d120f,0xad00934c120e,0xa700904c120d,0x9e008b4b120c,0x9a00884a120c,0x91008149120b,0x8a007c49110a,0x87007948110a,0x7d0071471109,0x77006e471108,0x6c0065461107,0x61005c451106,0x560052441105,0x490046431104,0x430042431103,0x3b0039421103,0x2a0029411002,0x240024411001,0x401000,0x3f1000,0x3e1000,0x3d1001,0x3d1002,0x3c1003,0x3b0f03,0x3b0f04,0x3a0f05,0x3a0f06,0x390f06,0x390f07,0x380f08,0x380f09,0x370f0a,0x370e0a,0x360e0b,0x360e0c,0x350e0d,0x230015350e0e,0x370025350e0f,0x2a0019340e0f,0x3c0028340e10,0x47002e340d11,0x530038340d12,0x690046340d14,0x6e0048330d15,0x73004c340d15,0x78004c340c16,0x810051340c17,0x8a0055340c18,0x920059340c19,0x920056350b19,0x9a0059350b1a,0xa1005b350b1b,0xa5005d360b1b,0xac005f360b1c,0xb00061370b1c,0xb70063370b1d,0xb5005d380a1d,0xbe005f390a1e,0xc200613a0a1e,0xc500623b0a1e,0xcb00623b0a1f,0xc7005b3c091f]
  | 24 => #[0xca005b3d091f,0xcd005c3e091f,0xd0005c3f091f,0xcc005440081f,0xce005441081f,0xd0005442081f,0xd3005443081f,0xc7004a43071e,0xc9004a44071e,0xcb005045071e,0xc9005846071d,0xcb005f47071d,0xbf005f47061c,0xc2006648061c,0xbe006648061b,0xc0006c49061b,0xbc006c49061a,0xb9006c490619,0xb1006c490519,0xb300724a0519,0xb000724a0518,0xad00724a0517,0xa900724a0516,0x9e00724a0415,0x9b00724a0414,0x9800724a0413,0x9500724a0412,0x9200724a0411,0x85006c490310,0x82006c49030f,0x7f006c49030e,0x79006648030d,0x76006648030c,0x70006648020c,0x69005f47020b,0x67005f47020a,0x600058460209,0x5d0058460208,0x550050450207,0x520050450206,0x4c0048440206,0x480048440105,0x3e003e430104,0x3e003e430103,0x330033420103,0x240024410102,0x240024410101,0x400100,0x3f0100,0x3f0000,0x3e0000,0x3d0001,0x3c0002,0x3c0003,0x3b0003,0x3a0004,0x390005,0x380006,0x370007,0x360008,0x350009,0x35000a,0x34000a,0x33000b]
  | 25 => #[0x32000c,0x31000d,0x30000e,0x30000f,0x2f000f,0x2e0010,0x2e0011,0x21021d,0x21021e,0x20021e,0x21021f,0x21031f,0x22031f,0x22041f,0x23041f,0x24041f,0x25041f,0x25051e,0x20000426051e,0x2f000927051e,0x29000728051d,0x36000c29051d,0x49001629061d,0x51001a2a061d,0x4500152a061c,0x4d00192b061c,0x54001d2c061c,0x4900182c061b,0x51001c2d061b,0x4e001c2e061a,0x5900252e071a,0x5600242f0719,0x5d0028300719,0x5a0028310718,0x570027320717,0x5e002c330717,0x540027330716,0x59002f340815,0x57002e350814,0x5e0033360814,0x54002e360813,0x52002f370812,0x550035380911,0x5c003a390911,0x530035390910,0x5100363a090f,0x5000373b090e,0x4700313b090d,0x3c002a3b090c,0x4900363c0a0c,0x3f002f3c0a0b,0x3f00313d0a0a,0x3500293d0a09,0x36002c3e0a08,0x2b00233e0a07,0x2500213f0b05,0x1800153f0b04,0x3f0b02,0x3f0b01,0x3f0b00,0x3f0c00,0x3f0c01,0x3f0c02,0x3f0c03]
  | 26 => #[0x3e0c03,0x3e0c04,0xe000b3e0c05,0x24001e3e0d06,0x3d0d06,0x21001a3d0d07,0x1f00173c0d08,0x2f00263c0d09,0x3c00303c0d0a,0x3000253b0d0a,0x3d00303b0d0b,0x3f00303a0d0c,0x4200333a0e0c,0x440034390e0d,0x50003d390e0e,0x53003e380e0f,0x57003f370e10,0x5b0041360e11,0x5f0042350e12,0x620047350f12,0x670048340f13,0x6b004a330f14,0x70004c320f15,0x6a0047310f15,0x75004f310f16,0x7a0051300f17,0x74004c2f0f17,0x8300582f1018,0x7e00532e1018,0x8300562d1019,0x7e00522c1019,0x8400542b101a,0x8900572a101b,0x85005329101b,0x94005f29111c,0x8f005b28111c,0x96005e27111d,0x91005a26111d,0x8c005725111d,0x97005d25111e,0x93005a24111e,0x93005b23121e,0x9a005f22121f,0x95005b21121f,0x96005d20131f,0x8f005b20141e,0x94005f21141e,0x87005621141d,0x8c005b22141d,0x7f005222141c,0x85005623141c,0x7c005223151b,0x74004d24151a,0x6c0048251519,0x72004d261519,0x640042261518,0x6a0048271518,0x5b003d271517,0x56003b281616,0x4d0034291615,0x43002d2a1614,0x4c00352b1614,0x3800242b1613,0x2c001a2c1612]
  | 27 => #[0x1c000e2d1611,0x2d001d2e1611,0x2e1610,0x14000a30170f,0x30170e,0x31170d,0x32170c,0x33170b,0x34170a,0x35170a,0x351709,0x3a1804,0x3b1803,0x3c1803,0x3d1802,0x3d1801,0x3e1800,0x3d003c421903,0x4c004a431904,0x530050431905,0x60005c441906,0x6c0067451907,0x73006c451908,0xad0099471a0f,0xb0009c481a0f,0xb700a1481a10,0xbe00a5481a11,0xf000c1471b18,0xf800c4471b19,0xf600c3461b19,0xfd00c6461b1a,0x11200cd401c1e,0x11000cc3f1c1e,0x11800cf3f1c1f,0x13700ed591e1c,0x13e00ef591e1d,0x14300ec591d1e,0x14a00ed591d1f,0x14900ec581d1f,0x14700ec571d1f,0x14500eb561d1f,0x14400ea551d1f,0x13a00e8541d1e,0x13900e7531d1e,0x13700e6521d1e,0x12f00e4521d1d,0x12e00e3511d1d,0x12c00e2501d1d,0x12400e0501d1c,0x12200df4f1d1c,0x11900db4e1d1b,0x11000d74d1d1a,0x10e00d64c1d1a,0x10600d34c1d19,0x10400d14b1d19,0xf900c94a1c18,0xef00c4491c17,0xed00c2481c17,0xe500be481c16,0xdc00b8471c15,0xd200b2461c14,0xc700ab451c13,0xc000a6451c12,0xbd00a4441c12]
  | 28 => #[0xb5009f441c11,0xaa0096431c10,0xa30091431c0f,0x9f008e421c0f,0x970088421c0e,0x8f0082421c0d,0x830078411c0c,0x7b0071411c0b,0x72006a411c0a,0x6e0065401c0a,0x64005d401b09,0x5b0055401b08,0x52004d401b07,0x480044401b06,0x3e003b3f1b06,0x3300303f1b05,0x2500243f1b04,0x1400133f1b03,0x3f1b02,0x3f1b01,0x3f1900,0x401900,0x110010401901,0x1d001d401902,0x290027401903,0x330031401904,0x3d003a401905,0x470043401906,0x4e004a411906,0x570052411907,0x5e0058411808,0x67005f411809,0x74006a42180a,0x7c007042180b,0x87007a43180c,0x8f008043180d,0x9a008844180e,0xa1008d44180f,0xa5009045180f,0xac0095451810,0xb5009a461711,0xbe00a0471712,0xc800a6481713,0xcf00aa481714,0xd200ac491714,0xd900af491715,0xdb00b14a1715,0xe200b34a1716,0xeb00b74b1717,0xed00b94c1717,0xf400bb4c1718,0xf600bd4d1718,0xfb00ba4d1619,0xfd00bb4e1619,0xff00bc4f1619,0x10600be4f161a,0x10800bf50161a,0x10e00c050161b,0x11000c051161b,0x11700c151161c,0x11900c252161c,0x12100c353161d,0x12300c454161d,0x12100bd54151d]
  | 29 => #[0x12900be55151e,0x12b00be56151e,0x12d00be57151e,0x13300be57151f,0x13500bf58151f,0x13200b858141f,0x13300b859141f,0x13500b85a141f,0x13200b85a131f,0x12e00bc5b131e,0x12c00b85a131e,0x12600b85a131d,0x12300b85a121d,0x11d00b85a121c,0x11c00b559121c,0x11600b559121b,0x10e00b158121a,0x10600ad571219,0x10400ad571119,0xfc00a9561118,0xf500a5551117,0xed00a1541116,0xe700a1541115,0xe500a1531115,0xdf00a0531114,0xdd00a0521114,0xd30098511013,0xce0098511012,0xcb0097501012,0xc60097501011,0xc300964f1011,0xbb00934e1010,0xb500924e100f,0xb200904d100f,0xaa008d4c100e,0xa300874c0f0d,0x9a00834b0f0c,0x9700804a0f0c,0x8e007b490f0b,0x880079490f0a,0x850075480f0a,0x7b006e470f09,0x75006b470f08,0x6b0063460f07,0x600059450e06,0x540050440e05,0x480045430e04,0x420040430e03,0x3a0038420e03,0x290028410e02,0x240024410e01,0x400e00,0x3f0d00,0x3e0d00,0x3d0d01,0x3d0d02,0x3c0d03,0x3b0d03,0x3b0d04,0x3a0d05,0x3a0c06,0x390c06,0x390c07,0x380c08]
  | 30 => #[0x380c09,0x370c0a,0x360b0b,0x360b0c,0x350b0d,0x350b0e,0x260014350b0f,0xe0003340b0f,0x2b0017340b10,0x3c0024340b11,0x36001d340a11,0x440027340a12,0x5b0036340a14,0x5f0037330a15,0x65003c340a15,0x6f0041340a16,0x72003e340917,0x7a0042340918,0x820045340919,0x870048350919,0x8e004b35091a,0x88004335081a,0x8f004535081b,0x93004736081b,0x9a004936081c,0x9e004a37081c,0xa4004c37081d,0xa0004438071d,0xa9004639071e,0xad00473a071e,0xb000483b071e,0xb500483b071f,0xb0003f3c061f,0xb300403d061f,0xb600403e061f,0xb900403f061f,0xb1003640051f,0xb3003641051f,0xb6003642051f,0xb8003e43051f,0xa8003e43041e,0xab004844041e,0xad005045041e,0xac005846041d,0xae005f47041d,0x9d005f47031c,0x9f006648031c,0x9d006648031b,0x9f006c49031b,0x9d006c49031a,0x8a006c49021a,0x89006c490219,0x8b00724a0219,0x8a00724a0218,0x8900724a0217,0x8800724a0216,0x7200724a0115,0x7200724a0114,0x7200724a0113,0x7200724a0112,0x7200724a0111,0x7200724a0011,0x6c006c490010,0x6c006c49000f]
  | 31 => #[0x6c006c49000e,0x66006648000d,0x66006648000c,0x5f005f47000b,0x5f005f47000a,0x580058460009,0x580058460008,0x500050450007,0x500050450006,0x480048440006,0x480048440005,0x3e003e430004,0x3e003e430003,0x330033420003,0x240024410002,0x240024410001,0x400000,0x2b0214,0x2a0214,0x280317,0x270317,0x270318,0x260318,0x260319,0x250319,0x250419,0x24041a,0x23041b,0x23041c,0x22041c,0x22041d,0x21051d,0x21051e,0x20051e,0x21061e,0x21061f,0x18000222061f,0x36000d22071f,0x41001223071f,0x4a001624071f,0x52001a25071f,0x53001e25081e,0x5a002226081e,0x61002627081e,0x5c002428081d,0x62002829081d,0x6c003129091d,0x7200342a091d,0x68002f2a091c,0x6e00332b091c,0x7300372c091c,0x6900322c091b,0x6f00362d091b,0x6b00352e091a,0x72003c2e0a1a,0x6e003b2f0a19,0x74003f300a19,0x70003e310a18,0x6c003d320a17,0x720041330a17,0x69003c330a16,0x6a0042340b15,0x670041350b14,0x6d0046360b14]
  | 32 => #[0x640040360b13,0x610040370b12,0x5e003f380b11,0x640045390b11,0x5f0044390c10,0x5c00433a0c0f,0x5a00433b0c0e,0x50003d3b0c0d,0x4600353b0c0c,0x4f003d3c0c0c,0x4700393c0d0b,0x4600393d0d0a,0x3b00313d0d09,0x3b00333e0d08,0x30002a3e0d07,0x2800243f0d05,0x1c00193f0e04,0x500033f0e03,0x3f0e02,0x3f0e01,0x3f0e00,0x3f0f01,0x3f0f02,0x700063f0f03,0x3e0f03,0x3e0f04,0x1600123e0f05,0x2700223e0f06,0xf000b3d0f06,0x25001f3d0f07,0x2600203c1008,0x36002d3c1009,0x4200373c100a,0x37002d3b100a,0x4400383b100b,0x4700393a100c,0x4a003a39100d,0x55004339100e,0x5c004838110f,0x60004a371110,0x64004c361111,0x68004e351112,0x720053331114,0x770055321115,0x750054311215,0x80005c311216,0x85005e301217,0x80005a2f1217,0x8a00612f1218,0x86005d2e1218,0x8b005f2d1219,0x86005b2c1219,0x9000632b131a,0x9600662a131b,0x92006229131b,0x9d006929131c,0x98006528131c,0x9f006827131d,0x9a006526131d,0x9a006625141d,0xa5006d25141e,0xa1006924141e,0x9d006623141e,0xa4006922141f]
  | 33 => #[0x9f006621141f,0xa4006b21151f,0x9f006720151f,0xa4006c20161f,0x98006520161e,0x9c006821161e,0x90006021161d,0x95006422161d,0x88005c22161c,0x91006423171c,0x84005b23171b,0x7c005624171a,0x740051251719,0x7a0056261719,0x6c004b261718,0x720051271718,0x630045271717,0x6a004b281717,0x5a003f281716,0x510038291715,0x55003c291815,0x4c00352a1814,0x54003d2b1814,0x41002d2b1813,0x3600242c1812,0x29001a2d1811,0x3700262e1811,0x17000b2e1810,0x2f180f,0x1c001030180f,0x30180e,0x31190d,0x32190c,0x33190b,0x34190a,0x35190a,0x351909,0x361908,0x371907,0x381906,0x391906,0x391905,0x3a1904,0x3b1903,0x3c1903,0x3d1a02,0x3d1a01,0x3e1a00,0x3f1a00,0x401a00,0x240024411a01,0x2c002b411a02,0x3d003c421a03,0x4c004a431a04,0x530050431a05,0x60005c441a06,0x6c0067451a07,0x74006e451b08,0x7b0074451b09,0x87007d461b0a,0x8e0083461b0b,0x99008c471b0c,0xa00091471b0d,0xa70096471b0e]
  | 34 => #[0xae009b471b0f,0xb1009e481b0f,0xb800a3481b10,0xbf00a7481b11,0xc700ac481b12,0xde00ba481c15,0xeb00c0471c17,0xf200c4471c18,0xfa00c8471c19,0xf800c6461c19,0xff00c9461c1a,0xfd00c8451c1a,0x10500cb451c1b,0x10b00cd441c1c,0x11000ce431c1d,0x10e00cd421c1d,0x11400cf411c1e,0x11500d1401d1e,0x11200cf3f1d1e,0x11a00d33f1d1f,0x11800d13e1d1f,0x11500cf3d1d1f,0x11300cd3c1d1f,0x11000cc3b1d1f,0x10e00ca3a1d1f,0x10b00c8391d1f,0x10800c6381d1f,0x10600c4371d1f,0xfd00c0371d1e,0xfa00be361d1e,0xf700bb351d1e,0xbd0098311e19,0xb30091311e18,0xa90089311e17,0x9e0081311e16,0x930079311e15,0x880070311e14,0x7c0067311e13,0xfb00d3541d15,0x10100d6541d16,0x10a00da551d17,0x11300de561d18,0x11a00e1561d19,0x11c00e2571d19,0x12300e4571d1a,0x12500e5581d1a,0x12c00e7581d1b,0x13300e8581d1c,0x13500e9591d1c,0x13c00eb591d1d,0x14300e6561c1f,0x14100e6551c1f,0x13800e4541c1e,0x13600e3531c1e,0x13500e2521c1e,0x12d00e0521c1d,0x12c00df511c1d,0x12a00de501c1d,0x12200dc501c1c,0x12000db4f1c1c,0x11700d84e1c1b,0x10e00d44d1c1a,0x10c00d24c1c1a,0x10400d04c1c19]
  | 35 => #[0x10200ce4b1c19,0xf700c64a1b18,0xed00c1491b17,0xeb00bf481b17,0xe400bc481b16,0xda00b6471b15,0xd000b0461b14,0xc600a9451b13,0xbe00a4451b12,0xbc00a2441b12,0xb4009d441b11,0xa90095431b10,0xa1008f431b0f,0x9e008c421b0f,0x960086421b0e,0x8d007f421a0d,0x810075411a0c,0x79006f411a0b,0x710068411a0a,0x6c0063401a0a,0x63005c401a09,0x5a0054401a08,0x51004c401a07,0x3e003a3f1a06,0x32002f3f1a05,0x2500233f1a04,0x1400123f1a03,0x3f1902,0x3f1901,0x3e003c411d04,0x470044411d05,0x5f005a421d07,0x670061421d08,0x6f0068421d09,0x7c0073431d0a,0x88007e441d0b,0x900084441d0c,0x930087451d0c,0x9b008d451d0d,0xa60096461d0e,0xad009b461d0f,0xb800a3471d10,0xc100a9481c11,0xcb00b0491c12,0xd400b64a1c13,0xdb00bb4a1c14,0xde00bd4b1c14,0xe700c24c1c15,0xf100c84d1c16,0xf800cb4d1c17,0xfa00cd4e1c17,0x10300d14f1c18,0x10d00d5501c19,0x10f00d7511c19,0x11800da521c1a,0x12100de531c1b,0x11f00da531b1b,0x12800dc541b1c,0x12a00dd551b1c,0x13100de551b1d,0x13200df561b1d,0x13400e0571b1d,0x13d00e2581b1e,0x13f00e2591b1e]
  | 36 => #[0x14600e3591b1f,0x14800e45a1b1f,0x14700df5b1a1f,0x14900df5c1a1f,0x14200de5c1a1e,0x13700d85b191d,0x11500ce581819,0xcb00ad4e1711,0xb800a14c170f,0xa900974b170d,0x76006e461608,0x3e1501,0x3b1405,0x391408,0x391409,0x9000438140a,0x27001d38130b,0x2d002237130c,0x3f003137130d,0x4d003d37130e,0x59004737130f,0x52004036130f,0x5e004a361310,0x690052361311,0x74005a361312,0x710057361212,0x7b005e361213,0x850064361214,0x8e006a361215,0x970070361216,0xa40078371217,0xad007c371218,0xaa0078371118,0xb2007c371119,0xb5007f381119,0xbd008238111a,0xc1008439111a,0xc8008739111b,0xd3008c3a111c,0xd000863a101c,0xd300883b101c,0xda008a3b101d,0xdd008c3c101d,0xe7008f3d101e,0xea00903e101e,0xe600893e0f1e,0xe9008b3f0f1e,0xef008b3f0f1f,0xf2008c400f1f,0xf4008d410f1f,0xf6008e420f1f,0xf8008e430f1f,0xf60087440e1f,0xf80088450e1f,0xfa0088460e1f,0xfc0088470e1f,0xf20080470d1e,0xf40081480d1e,0xf60081490d1e,0xf10081490d1d,0xf300814a0d1d,0xeb00784b0c1c,0xe600784b0c1b,0xe8007d4c0c1b]
  | 37 => #[0xe3007d4c0c1a,0xdd007d4c0c19,0xda007d4c0b19,0xd4007d4c0b18,0xd700824d0b18,0xd200824d0b17,0xcf007d4c0b17,0xcd00824d0b16,0xc2007d4c0a15,0xbd007d4c0a14,0xb8007d4c0a13,0xb3007d4c0a12,0xac00784b0a11,0xa400784b0910,0xa000784b090f,0x9c00724a090f,0x9800724a090e,0x8f006c49090d,0x8b006c49090c,0x82006648090b,0x7c006648080a,0x73005f470809,0x650058460807,0x22001e,0x23001e,0x26001f,0x27001f,0x28001f,0x28001e,0x29001e,0x2a001e,0x2b011e,0x2b011d,0x2c011d,0x2d011d,0x2e011c,0x2f011c,0x2f021b,0x30021b,0x31021a,0x320219,0x1f0003330219,0x210004340218,0x3d000f350317,0x460013360317,0x3e0010360316,0x3e0011370315,0x3f0013380314,0x4c001c380414,0x4c001e390413,0x44001b390412,0x4c001f3a0412,0x45001c3a0411,0x4d00213b0411,0x46001e3b0410,0x4700203c040f,0x4e002b3d050e,0x4700283d050d,0x3f00253d050c,0x48002b3e050c,0x4100283e050b,0x3900243e050a,0x40002e3f0609,0x38002a3f0608]
  | 38 => #[0x3000253f0607,0x27001e3f0606,0x260021400604,0x1e001b400603,0x1f001d400703,0x160015400702,0xd000c400701,0x3e0702,0x3d0804,0x3d0805,0x3c0806,0x3c0807,0x3b0908,0x3b0909,0x3a090a,0x39090b,0x21001239090c,0x38090c,0x22001238090d,0x2b0019370a0e,0x2e001a360a0f,0x32001c350a10,0x3a001f330a12,0x2e0016320a12,0x3f0021320a13,0x4a002a310b14,0x410022300b14,0x4f002c300b15,0x4600252f0b15,0x4b00282e0b16,0x5800302e0b17,0x51002a2d0b17,0x5d00342c0c18,0x6300362b0c19,0x5c00312a0c19,0x620034290c1a,0x5b002f280c1a,0x680036280c1b,0x680038270d1b,0x6e003b260d1c,0x680037250d1c,0x6f003a240d1d,0x690035230d1d,0x75003d230d1e,0x770040220e1e,0x71003b210e1e,0x78003f200e1f,0x33140c,0x34140b,0x361409,0x371408,0x381407,0x3a1505,0x3b1504,0x330032411603,0x440041421604,0x590055431606,0x650060441607,0x6c0065441608,0x74006c441709,0x80007645170a,0x87007b45170b,0x8e008045170c,0x98008846170d]
  | 39 => #[0x9f008d46170e,0xa6009146170f,0xae0096461710,0xb6009c461811,0xbd00a0461812,0xc400a4461813,0xcc00a8461814,0xc900a6451814,0xd000aa451815,0xd700ad451816,0xdf00b1451817,0xdc00af441817,0xe400b2441818,0xe600b6441918,0xed00b9441919,0xeb00b7431919,0xf000b942191a,0xf800bc42191b,0xf600ba41191b,0xfe00bd41191c,0xfb00bc40191c,0x10100bd3f191d,0x10000bf3e1a1d,0x10600c03d1a1e,0x10300bf3c1a1e,0x10000bd3b1a1e,0x10600be3a1a1f,0x10300bc391a1f,0x10100ba381a1f,0xfe00b9371a1f,0xfe00ba361b1f,0xfb00b8351b1f,0xf800b6341b1f,0xf500b4331b1f,0xec00b0331b1e,0xe900ae321b1e,0xe600ab311b1e,0xdd00a6311b1d,0xda00a4301b1d,0xd300a1301c1c,0xd0009f2f1c1c,0xc600992f1c1b,0xbc00922f1c1a,0xb8008f2e1c1a,0xae00882e1c19,0xa300802e1c18,0x9800782e1c17,0x9100742f1c16,0x85006b2f1c15,0x7900612f1c14,0x6c00572f1c13,0x670054301d12,0x580047301d11,0x5f004e311d11,0x500041311d10,0x3e0031311d0f,0x48003a321d0f,0x330028321d0e,0x28001e331d0d,0x331d0c,0x341d0b,0x351d0a,0x361d09,0x371d07]
  | 40 => #[0x381d06,0x391d05,0x3c1d02,0x370036421e02,0x770073471e07,0x10a00dc541e17,0x11300e0551e18,0x12300e6561e1a,0x12e00ed571f1b,0x12c00e9571e1b,0x13300eb571e1c,0x13500ef571f1c,0x13c00f1571f1d,0x13e00f2581f1d,0x14400f3571f1e,0x14600f2541f1f,0x14400f1531f1f,0x14300f0521f1f,0x13900ed511f1e,0x13700ec501f1e,0x13600eb4f1f1e,0x12e00e94f1f1d,0x12c00e74e1f1d,0x12a00e44e1e1d,0x12800e34d1e1d,0x12200e34d1f1c,0x11f00df4c1e1c,0x11700de4b1f1b,0x11300d94a1e1b,0x10b00d64a1e1a,0x10900d4491e1a,0x10100d1491e19,0xff00cf481e19,0xf500ca471e18,0xeb00c4461e17,0xe100bd451e16,0xd900b9451e15,0xd700b7441e15,0xcf00b2441e14,0xcd00af431e14,0xc500aa431e13,0xbd00a5431e12,0xba00a2421e12,0xb2009d421e11,0xaf009a411e11,0xa60094411e10,0x9e008e411e0f,0x9b008a401e0f,0x920084401e0e,0x8a007d401e0d,0x810076401e0c,0x7c00713f1e0c,0x7300693f1e0b,0x6900613f1e0a,0x6000593f1e09,0x5600503f1e08,0x4b00473f1e07,0x660061421c08,0x6f0068421c09,0x7b0073431c0a,0x87007d441c0b,0x8f0083441c0c,0x920086451c0c,0x9a008c451c0d]
  | 41 => #[0xa50095461c0e,0xac009a461c0f,0xb600a2471c10,0xe600c04c1b15,0xef00c54d1b16,0xf600c84d1b17,0xf900ca4e1b17,0x10200ce4f1b18,0x10b00d2501b19,0x10d00d3511b19,0x11600d7521b1a,0x12f00da551a1d,0x13000da561a1d,0x13200db571a1d,0x13b00dd581a1e,0x13d00dd591a1e,0x14400d95b191f,0x14600d95c191f,0x13f00d95c191e,0x13500d25b181d,0xc900aa4e1611,0xb7009f4c160f,0xa800964b160d,0x75006e461508,0x5e005a441506,0x3e1401,0x3b1305,0x391308,0x391309,0x38130a,0x38120a,0x24001a38120b,0x2a001e37120c,0x3c002e37120d,0x4a003a37120e,0x57004437120f,0x4f003d36120f,0x5b0047361210,0x67004f361211,0x6f0054361112,0x79005a361113,0x820061361114,0x8b0066361115,0x94006c361116,0x9e0070371017,0xa60074371018,0xae0077371019,0xb2007a381019,0xba007d38101a,0xbd007f39101a,0xc1007d390f1b,0xcc00813a0f1c,0xcf00823b0f1c,0xd600843b0f1d,0xd900863c0f1d,0xdf00823d0e1e,0xe200833e0e1e,0xe500843f0e1e,0xf0007f430d1f,0xf20080440d1f,0xf40080450d1f,0xf60080460d1f,0xf10078460c1f,0xf30078470c1f]
  | 42 => #[0xed0078470c1e,0xf00078480c1e,0xf20078490c1e,0xe80070490b1d,0xea00724a0b1d,0xe700784b0b1c,0xdd00784b0a1b,0xdf007d4c0a1b,0xda007d4c0a1a,0xd5007d4c0a19,0xd1007d4c0a18,0xd300824d0a18,0xca00824d0917,0xc8007d4c0917,0xc600824d0916,0xbe007d4c0915,0xba007d4c0914,0xb5007d4c0913,0xad007d4c0812,0xa600784b0811,0xa100784b0810,0x9d00784b080f,0x9a00724a080f,0x9300724a070e,0x8b006c49070d,0x87006c49070c,0x7e006648070b,0x7a006648070a,0x71005f470709,0x630058460607,0x26011f,0x27011f,0x28011f,0x28021e,0x29021e,0x2a021e,0x2b021e,0x2b021d,0x2c021d,0x2d021d,0x2a00062e031c,0x35000a2f031c,0x2900062f031b,0x34000a30031b,0x34000a31031a,0x48001431041a,0x470015320419,0x4f0018330419,0x4e0019340418,0x4d0019350417,0x54001d360417,0x4c001a360416,0x560024370515,0x560025380514,0x550026390513,0x4d0023390512,0x5500283a0512,0x54002c3a0611,0x5b00313b0611,0x53002e3b0610,0x5300303c060f,0x5300323d060e,0x4c002f3d060d,0x44002b3d060c]
  | 43 => #[0x5000373e070c,0x4900333e070b,0x41002f3e070a,0x4200323f0709,0x3b002d3f0708,0x3200283f0707,0x2900213f0706,0x290025400804,0x20001e400803,0x170016400802,0xd000d400801,0x400800,0x3e0902,0x3d0904,0x3d0a05,0x3c0a06,0x3c0a07,0x3b0a08,0xe00073b0a09,0xc00043a0a0a,0xc0004390a0b,0x2c001d390b0c,0x19000d380b0c,0x2e001d380b0d,0x31001e370b0e,0x340020360b0f,0x380022350b10,0x420029340c11,0x46002b330c12,0x3c0023320c12,0x4b002e320c13,0x500030310c14,0x470029300c14,0x550032300c15,0x5300322f0d15,0x5800342e0d16,0x64003d2e0d17,0x5e00372d0d17,0x63003a2c0d18,0x69003c2b0d19,0x6200372a0d19,0x6e0041290e1a,0x68003c280e1a,0x750043280e1b,0x6f003f270e1b,0x750042260e1c,0x6f003d250e1c,0x7b0045250e1d,0x760041240e1d,0x7c0047240f1d,0x770043230f1d,0x7d0046220f1e,0x780042210f1e,0x33150c,0x34150b,0x361509,0x371508,0x381507,0x3a1605,0x3b1604,0x330032411703,0x440042421704,0x590055431706,0x660061441707]
  | 44 => #[0x6e0067441808,0x75006d441809,0x80007745180a,0x88007c45180b,0x8f008145180c,0x99008a46180d,0xa1008e46180e,0xa8009346180f,0xaf0098461810,0xbf00a3461912,0xc600a7461913,0xcd00ab461914,0xca00a9451914,0xd200ad451915,0xd900b0451916,0xe100b4451917,0xde00b2441917,0xed00ba431a19,0xf200bc421a1a,0xfa00bf421a1b,0xf800be411a1b,0x10000c1411a1c,0xfe00c0401a1c,0x10300c13f1a1d,0x10600c23c1b1e,0x10300c13b1b1e,0xfb00ba341c1f,0xf800b8331c1f,0xef00b3331c1e,0xec00b1321c1e,0xe900af311c1e,0xe000aa311c1d,0xdd00a7301c1d,0xb0008b2e1d19,0xa500832e1d18,0x9a007b2e1d17,0x9300772f1d16,0x88006e2f1d15,0x7b00642f1d14,0x6e00592f1d13,0x351e0a,0x361e09,0x371e07,0x381e06,0x391e05,0x3c1e02,0x10b00de541f17,0x11400e3551f18,0x12400ea561f1a,0x14400ee541e1f,0x14200ed531e1f,0x14100ec521e1f,0x13700e9511e1e,0x13500e8501e1e,0x13400e74f1e1e,0x12c00e54f1e1d,0x12000e04d1e1c,0x11500da4b1e1b,0x5f00583f1d09,0x55004f3f1d08,0x4b00463f1d07,0x3d003c411c04,0x460044411c05,0x5e0059421c07]
  | 45 => #[0xa40093461b0e,0xab0098461b0f,0xb500a0471b10,0xc900ae491b12,0xd300b44a1b13,0xda00b84a1b14,0xdd00ba4b1b14,0x10000cb4f1a18,0x10900ce501a19,0x10b00d0511a19,0x11400d3521a1a,0x11d00d5531a1b,0x12600d8541a1c,0x12800d9551a1c,0x13000d657191d,0x13900d758191e,0x13a00d859191e,0x14200d35b181f,0x14400d35c181f,0x13d00d35c181e,0x13200cc5b171d,0x11100c4581619,0xc800a74e1511,0xb6009d4c150f,0xa700944b150d,0x74006d461408,0x5d0058441306,0x3e1201,0x3b1205,0x391208,0x391109,0x38110a,0x20001638110b,0x26001a37110c,0x39002b37110d,0x47003737110e,0x54004137110f,0x49003636100f,0x560040361010,0x610048361011,0x6c0050361012,0x760057361013,0x7f005d361014,0x85005e360f15,0x8e0063360f16,0x9b006b370f17,0xa3006f370f18,0xab0072370f19,0xaf0075380f19,0xab006f380e19,0xb30072380e1a,0xb60074390e1a,0xbd0077390e1b,0xc8007b3a0e1c,0xcb007c3b0e1c,0xd2007e3b0e1d,0xd100783c0d1d,0xda007b3d0d1e,0xdd007c3e0d1e,0xe0007d3f0d1e,0xe40076400c1f,0xe60077410c1f,0xe8006f440b1f,0xea006f450b1f]
  | 46 => #[0xec006f460b1f,0xee0070470b1f,0xe30067470a1e,0xe50067480a1e,0xe7006c490a1e,0xe2006c490a1d,0xe500724a0a1d,0xdc00784b091c,0xd800784b091b,0xda007d4c091b,0xd5007d4c091a,0xd1007d4c0919,0xcc007d4c0819,0xc8007d4c0818,0xca00824d0818,0xc600824d0817,0xc3007d4c0817,0xc100824d0816,0xb6007d4c0715,0xb2007d4c0714,0xae007d4c0713,0xaa007d4c0712,0xa300784b0711,0x9b00784b0610,0x9700784b060f,0x9400724a060f,0x9000724a060e,0x88006c49060d,0x84006c49060c,0x7c006648060b,0x76006648050a,0x6e005f470509,0x610058460507,0x22011e,0x23011e,0x25021f,0x26021f,0x27021f,0x27031f,0x28031f,0x28031e,0x29031e,0x36000a2a041e,0x40000e2b041e,0x33000a2b041d,0x3d000e2c041d,0x4600112d041d,0x4400112e041c,0x4c00142f041c,0x52001b2f051b,0x59001e30051b,0x57001e31051a,0x55001e320519,0x5c0022330519,0x64002b340618,0x62002b350617,0x68002f360617,0x60002c360616,0x5f002d370615,0x5e002d380614,0x640035380714,0x630036390713,0x5b0032390712,0x6100373a0712]
  | 47 => #[0x5900333a0711,0x6000383b0711,0x5900353b0710,0x5800363c070f,0x5b003d3d080e,0x54003a3d080d,0x4b00353d080c,0x53003c3e080c,0x4c00373e080b,0x4400333e080a,0x4700393f0909,0x3f00343f0908,0x36002d3f0907,0x2d00263f0906,0x2a0026400904,0x21001f400903,0x22001f400a03,0x180017400a02,0xe000d400a01,0x400a00,0x3e0a02,0x3d0b04,0x3d0b05,0x3c0b06,0x3c0b07,0x3b0c08,0x1a00123b0c09,0x1b00113a0c0a,0x1d0012390c0b,0x300021390c0c,0x200013380c0c,0x330022380c0d,0x3a0028370d0e,0x3e002a360d0f,0x42002c350d10,0x4b0031330d12,0x420029320d12,0x500033320d13,0x5a003b310e14,0x520034300e14,0x5f003d300e15,0x5800372f0e15,0x5d003a2e0e16,0x6a00422e0e17,0x63003d2d0e17,0x6900402c0e18,0x7400482b0f19,0x6e00432a0f19,0x740046290f1a,0x6e0042280f1a,0x7a0049280f1b,0x750045270f1b,0x7b0048260f1c,0x7b004a25101c,0x82004d24101d,0x7d004923101d,0x84004c22101e,0x84004e21111e,0x33160c,0x34160b,0x361609,0x371708,0x381707,0x3a1705]
  | 48 => #[0x3b1704,0x330032411803,0x440042421804,0x5a0056431806,0x670061441807,0x76006e441909,0x81007845190a,0x88007d45190b,0x90008345190c,0x9a008b46190d,0xa2009046190e,0xa9009546190f,0xb0009a461910,0xc000a5461a12,0xc700a9461a13,0xcf00ad461a14,0xcc00ab451a14,0xd300af451a15,0xdb00b3451a16,0xe200b7451a17,0xe000b5441a17,0xe800b9441a18,0xef00bc441a19,0xf400c0421b1a,0xfc00c3421b1b,0xfa00c1411b1b,0x10200c5411b1c,0x10000c3401b1c,0x10500c53f1b1d,0x10300c33e1b1d,0x10800c43d1b1e,0x10100be361c1f,0xfe00bc351c1f,0xe200ad311d1d,0xdf00aa301d1d,0xd500a5301d1c,0xd200a22f1d1c,0xc8009c2f1d1b,0xbe00952f1d1a,0xba00922e1d1a,0x690056301e12,0x5a004a301e11,0x610051311e11,0x520043311e10,0x400033311e0f,0x4a003d321e0f,0x36002b321e0e,0x2b0021331e0d,0x331e0c,0x341e0b,0x14200ef571e1e,0xb0009b421d11,0xad0098411d11,0xa50092411d10,0x9d008c411d0f,0x9a0089401d0f,0x910082401d0e,0x89007c401d0d,0x800075401d0c,0x7b00703f1d0c,0x7200683f1d0b,0x6800603f1d0a,0x3d003b411a04,0x460043411a05]
  | 49 => #[0x5d0058421a07,0x65005f421a08,0x6d0066421a09,0x7a0071431a0a,0x85007b441a0b,0x8d0080441a0c,0x910084451a0c,0x980089451a0d,0xa30092461a0e,0xb3009c471910,0xc700aa491912,0xd000b04a1913,0xd700b34a1914,0xda00b54b1914,0xe300ba4c1915,0xec00bf4d1916,0xf300c24d1917,0xf500c34e1917,0xfc00c34f1818,0x10500c6501819,0x10700c8511819,0x11000ca52181a,0x11900cc53181b,0x12100ce54181c,0x12300cf55181c,0x12800ca55171d,0x12900ca56171d,0x12b00cb57171d,0x13400cb58171e,0x13500cc59171e,0x13e00cc5a171f,0x13d00c65b161f,0x13e00c65c161f,0x13800c65c161e,0x13500bf5c151e,0x12d00bf5b151d,0x10d00b7581419,0xc800a34f1311,0xc4009d4e1211,0xb200954c120f,0xa4008e4b120d,0x720069461108,0x5c0057441106,0x3e1001,0x3c0f03,0x3b0f05,0x390f08,0x390f09,0x380f0a,0x380e0a,0xd0006380e0b,0x15000b370e0c,0x2e001f370e0d,0x3e002c370e0e,0x4b0037370e0f,0x42002e360e0f,0x4f0038360e10,0x620044360d12,0x6c004a360d13,0x750050360d14,0x7e0055360d15,0x830054360c16,0x90005b370c17,0x97005e370c18]
  | 50 => #[0x9f0061370c19,0xa30064380c19,0x9e005d380b19,0xa60060380b1a,0xa90062390b1a,0xb00063390b1b,0xba00663a0b1c,0xbe00683b0b1c,0xc400693b0b1d,0xc200623c0a1d,0xcb00633d0a1e,0xce00643e0a1e,0xd100653f0a1e,0xd600653f0a1f,0xd3005d40091f,0xd5005d41091f,0xd7005d42091f,0xda005d43091f,0xd5005444081f,0xd7005445081f,0xd9005846081f,0xdb005f47081f,0xcf005f47071e,0xd1006648071e,0xd3006c49071e,0xcf006c49071d,0xd200724a071d,0xc800784b061c,0xc500784b061b,0xc7007d4c061b,0xc3007d4c061a,0xc0007d4c0619,0xb8007d4c0519,0xb5007d4c0518,0xb700824d0518,0xb400824d0517,0xb2007d4c0517,0xb100824d0516,0xa4007d4c0415,0xa1007d4c0414,0x9e007d4c0413,0x9b007d4c0412,0x9500784b0411,0x8c00784b0310,0x8900784b030f,0x8600724a030f,0x8300724a030e,0x7d006c49030d,0x7a006c49030c,0x74006c49020c,0x6e006648020b,0x6b006648020a,0x65005f470209,0x5b0058460207,0x22021d,0x22021e,0x23021e,0x23031f,0x26041f,0x20000327041f,0x2e000728041f,0x3a000d28051e,0x43001129051e,0x4c00152a051e]
  | 51 => #[0x5300182b051e,0x4800142b051d,0x5000182c051d,0x5e00212c061d,0x6500252d061d,0x6200242e061c,0x6800272f061c,0x5f00242f061b,0x65002730061b,0x62002731061a,0x6c003031071a,0x690030320719,0x6f0033330719,0x6d0033340718,0x6a0033350717,0x700037360717,0x680034360716,0x6c003b370815,0x6a003c380814,0x68003d390813,0x600039390812,0x66003d3a0812,0x63003f3a0911,0x6900443b0911,0x6100403b0910,0x6000413c090f,0x5f00433d090e,0x57003e3d090d,0x4f003a3d090c,0x5900443e0a0c,0x51003f3e0a0b,0x49003a3e0a0a,0x49003c3f0a09,0x4100363f0a08,0x3800303f0a07,0x2f00283f0a06,0x2b0028400b04,0x220020400b03,0x190018400b02,0xe000e400b01,0x400b00,0x3e0c02,0x3d0c04,0x3d0c05,0x3c0d06,0x3c0d07,0x3b0d08,0x1f00163b0d09,0x2000163a0d0a,0x220017390d0b,0x340025390d0c,0x2a001d380e0c,0x3a002a380e0d,0x460031350e10,0x4b0033340e11,0x500035330e12,0x4c0033320f12,0x59003d320f13,0x5e003f310f14,0x570039300f14,0x630042300f15,0x5d003c2f0f15,0x62003f2e0f16,0x6e00472e0f17]
  | 52 => #[0x6800422d0f17,0x73004a2c1018,0x79004d2b1019,0x7300492a1019,0x79004c29101a,0x74004728101a,0x7f004f28101b,0x7a004b27101b,0x86005326111c,0x81004f25111c,0x87005324111d,0x82004f23111d,0x89005222111e,0x33170c,0x34170b,0x361709,0x3b1804,0x450043421904,0x5a0056431906,0x670062441907,0x6e0068441908,0xaa0097461a0f,0xb1009b461a10,0xb900a0461a11,0xea00bc441b18,0xf100bf441b19,0xef00be431b19,0x10800c63c1c1e,0x10500c43b1c1e,0x13a00ed571e1d,0x13c00ee581e1d,0x14000ea571d1e,0x14200e9541d1f,0x14000e9531d1f,0x13e00e8521d1f,0x13500e5511d1e,0x13300e4501d1e,0x13100e34f1d1e,0x12a00e14f1d1d,0x12800e04e1d1d,0x12600df4d1d1d,0x11f00dc4d1d1c,0x11d00db4c1d1c,0x11300d74b1d1b,0x11100d64a1d1b,0x10900d34a1d1a,0x10700d1491d1a,0x10000ce491d19,0xfe00cc481d19,0xe800be461c17,0xde00b8451c16,0xd700b4451c15,0xd400b2441c15,0xcc00ad441c14,0xca00ab431c14,0xc200a6431c13,0xba00a1431c12,0xb7009f421c12,0xaf0099421c11,0xac0096411c11,0xa40091411c10,0x9c008b411c0f,0x990087401c0f,0x900081401c0e]
  | 53 => #[0x88007a401c0d,0x7f0074401c0c,0x7a006f3f1c0c,0x7100673f1c0b,0x68005f3f1c0a,0x5d00563f1b09,0x53004e3f1b08,0x4900453f1b07,0x3c003a411904,0x450042411905,0x5c0057421907,0x64005d421808,0x6c0064421809,0x78006f43180a,0x84007844180b,0x8b007e44180c,0x96008645180d,0xb2009a471810,0xba009f481711,0xc400a5491712,0xcd00aa4a1713,0xd400ae4a1714,0xd700af4b1714,0xe000b44c1715,0xe900b84d1716,0xef00bb4d1717,0xf200bc4e1717,0xfb00bf4f1718,0x10100bd501619,0x10300be511619,0x10c00c052161a,0x11400c253161b,0x11d00c354161c,0x11f00c455161c,0x12500c455161d,0x12700c456161d,0x12400be56151d,0x12600be57151d,0x12e00bf58151e,0x13000bf59151e,0x13600bf59151f,0x13800bf5a151f,0x13700bc5b141f,0x13900bf5c141f,0x13500bf5c131f,0x12f00bf5c131e,0x12800bc5b131d,0x10800b1581219,0xc000944e1011,0xb0008e4c100f,0xa000854b0f0d,0x710067460f08,0x5a0054440e06,0x3e0d01,0x3b0d05,0x390c08,0x390c09,0x380c0a,0x380b0b,0x370b0c,0x1d000f370b0d,0x3f0029370b0f,0x43002a360b10,0x4f0033360b11]
  | 54 => #[0x550035360a12,0x5f003b360a13,0x680040360a14,0x710044360a15,0x7a0048360a16,0x810048370917,0x89004b370918,0x90004d370919,0x940050380919,0x9b005138091a,0x99004b39081a,0x9f004c39081b,0xa9004f3a081c,0xad00503b081c,0xb200503b081d,0xae00483c071d,0xb700493d071e,0xba00493e071e,0xbd004a3f071e,0xc1004a3f071f,0xbb004040061f,0xbe004041061f,0xc0004042061f,0xc2004143061f,0xba004844051f,0xbc005045051f,0xbe005846051f,0xc0005f47051f,0xb1005f47041e,0xb3006648041e,0xb4006c49041e,0xb2006c49041d,0xb400724a041d,0xa400784b031c,0xa300784b031b,0xa5007d4c031b,0xa3007d4c031a,0x8e007d4c021a,0x8d007d4c0219,0x8d007d4c0218,0x8e00824d0218,0x8d00824d0217,0x8c007d4c0217,0x8d00824d0216,0x7d007d4c0115,0x7d007d4c0114,0x7d007d4c0113,0x7d007d4c0112,0x7800784b0111,0x7800784b0011,0x7800784b0010,0x7800784b000f,0x7200724a000f,0x7200724a000e,0x6c006c49000d,0x6c006c49000c,0x66006648000b,0x66006648000a,0x5f005f470009,0x580058460007,0x22051d,0x22051e,0x23051e,0x23061e]
  | 55 => #[0x2a000723061f,0x36000c24061f,0x59001e26071f,0x5f002227071f,0x66002528071f,0x67002a28081e,0x6d002d29081e,0x7200302a081e,0x7800332b081e,0x6e00302b081d,0x7400332c081d,0x7c003b2c091d,0x81003e2d091d,0x7e003d2e091c,0x8300402f091c,0x7a003d2f091b,0x7f004030091b,0x7c003f31091a,0x820046310a1a,0x7e0046320a19,0x830049330a19,0x800049340a18,0x7d0049350a17,0x82004c360a17,0x7b004e370b15,0x78004e380b14,0x75004e390b13,0x6d004a390b12,0x73004e3a0b12,0x6a004a3a0b11,0x70004e3b0b11,0x6b004e3b0c10,0x69004f3c0c0f,0x67004f3d0c0e,0x5f004a3d0c0d,0x5600443d0c0c,0x5e004b3e0c0c,0x5700483e0d0b,0x4e00423e0d0a,0x4e00433f0d09,0x45003c3f0d08,0x3c00353f0d07,0x33002d3f0d06,0x2d002b400e04,0x240022400e03,0x1a0019400e02,0xf000e400e01,0x3e0f02,0x3d0f04,0x3d0f05,0x3c0f06,0x900043c0f07,0xe00093b1008,0x28001f3b1009,0x2a00203a100a,0x2d002239100b,0x3d002f39100c,0x31002438100c,0x40003138100d,0x45003437100e,0x4c003a36110f,0x51003c351110,0x5b0042331112,0x54003b321112]
  | 56 => #[0x600045321113,0x660048311114,0x5f0042301114,0x6b004b301115,0x69004a2f1215,0x6f004d2e1216,0x7b00552e1217,0x7500512d1217,0x7b00542c1218,0x8100572b1219,0x7c00532a1219,0x87005b29131a,0x82005728131a,0x8d005e28131b,0x88005a27131b,0x8f005e26131c,0x8a005a25131c,0x96006125131d,0x91005d24131d,0x91005e23141d,0x98006222141e,0x9b006220141f,0x33190c,0x34190b,0x361909,0x371908,0x381907,0x3a1905,0x3b1904,0x340033411a03,0x450043421a04,0x5b0057431a06,0x680063441a07,0x700069441b08,0x770070441b09,0x83007a451b0a,0x8a007f451b0b,0x910085451b0c,0x9c008e461b0d,0xb2009d461b10,0xc100a7461b12,0xc900ab461b13,0xcf00b0451c14,0xe600bd451c17,0xe400bb441c17,0xeb00bf441c18,0xf300c2441c19,0xf100c1431c19,0xf600c3421c1a,0xfe00c6421c1b,0xfc00c5411c1b,0x10400c8411c1c,0x10200c7401c1c,0x10800c83f1c1d,0x10500c63e1c1d,0x10b00c83d1c1e,0x10a00ca3c1d1e,0x10800c83b1d1e,0x10300c2361d1f,0x10000c0351d1f,0xfe00be341d1f,0xfb00bc331d1f,0xf200b7331d1e,0xef00b5321d1e]
  | 57 => #[0xec00b2311d1e,0xb2008e2e1e19,0xa700862e1e18,0x9c007e2e1e17,0x9500792f1e16,0x8a00702f1e15,0x7e00672f1e14,0x71005c2f1e13,0xf800d1531d15,0x10800d9541d17,0x11100dd551d18,0x12100e3561d1a,0x12a00e6571d1b,0x13100e7571d1c,0x13800e9571d1d,0x13a00ea581d1d,0x14000e5541c1f,0x13e00e4531c1f,0x13c00e3521c1f,0x13300e1511c1e,0x13100e0501c1e,0x12f00df4f1c1e,0x12800dd4f1c1d,0x12600dc4e1c1d,0x12400db4d1c1d,0x11d00d94d1c1c,0x11b00d84c1c1c,0x11100d44b1c1b,0x10f00d24a1c1b,0x10800cf4a1c1a,0x10600ce491c1a,0xfe00cb491c19,0xfc00c9481c19,0xe700bc461b17,0xdd00b6451b16,0xd500b2451b15,0xd300b0441b15,0xcb00ab441b14,0xc800a9431b14,0xc000a4431b13,0xb9009f431b12,0xb6009d421b12,0xae0097421b11,0xab0094411b11,0xa3008f411b10,0x9b0089411b0f,0x970086401b0f,0x8f0080401b0e,0x860078401a0d,0x7d0071401a0c,0x78006c3f1a0c,0x6f00653f1a0b,0x66005d3f1a0a,0x5c00553f1a09,0x53004d3f1a08,0x4800443f1a07]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 5 1 localCaps (575/1000) (600/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 6 1 phase i
  let t := packedBin k
  k < 3704 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
instance (phase : Phase) (a : Array ℕ) (i : ℕ) : Decidable (refOK phase a i) := by
  unfold refOK
  infer_instance
theorem bin_eq (s t : Bin) (x : s.x=t.x) (y : s.y=t.y) (z : s.prod=t.prod) : s=t := by
  cases s
  cases t
  simp_all

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_0 : ∀ i : Fin 32, validPacked (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_32 : ∀ i : Fin 32, validPacked (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_64 : ∀ i : Fin 32, validPacked (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_96 : ∀ i : Fin 32, validPacked (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_128 : ∀ i : Fin 32, validPacked (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_160 : ∀ i : Fin 32, validPacked (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_192 : ∀ i : Fin 32, validPacked (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_224 : ∀ i : Fin 32, validPacked (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_256 : ∀ i : Fin 32, validPacked (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_288 : ∀ i : Fin 32, validPacked (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_320 : ∀ i : Fin 32, validPacked (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_352 : ∀ i : Fin 32, validPacked (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_384 : ∀ i : Fin 32, validPacked (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_416 : ∀ i : Fin 32, validPacked (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_448 : ∀ i : Fin 32, validPacked (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_480 : ∀ i : Fin 32, validPacked (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_512 : ∀ i : Fin 32, validPacked (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_544 : ∀ i : Fin 32, validPacked (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_576 : ∀ i : Fin 32, validPacked (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_608 : ∀ i : Fin 32, validPacked (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_640 : ∀ i : Fin 32, validPacked (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_672 : ∀ i : Fin 32, validPacked (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_704 : ∀ i : Fin 32, validPacked (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_736 : ∀ i : Fin 32, validPacked (736+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_768 : ∀ i : Fin 32, validPacked (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_800 : ∀ i : Fin 32, validPacked (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_832 : ∀ i : Fin 32, validPacked (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_864 : ∀ i : Fin 32, validPacked (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_896 : ∀ i : Fin 32, validPacked (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_928 : ∀ i : Fin 32, validPacked (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_960 : ∀ i : Fin 32, validPacked (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_992 : ∀ i : Fin 32, validPacked (992+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1024 : ∀ i : Fin 32, validPacked (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1056 : ∀ i : Fin 32, validPacked (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1088 : ∀ i : Fin 32, validPacked (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1120 : ∀ i : Fin 32, validPacked (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1152 : ∀ i : Fin 32, validPacked (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1184 : ∀ i : Fin 32, validPacked (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1216 : ∀ i : Fin 32, validPacked (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1248 : ∀ i : Fin 32, validPacked (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1280 : ∀ i : Fin 32, validPacked (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1312 : ∀ i : Fin 32, validPacked (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1344 : ∀ i : Fin 32, validPacked (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1376 : ∀ i : Fin 32, validPacked (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1408 : ∀ i : Fin 32, validPacked (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1440 : ∀ i : Fin 32, validPacked (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1472 : ∀ i : Fin 32, validPacked (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1504 : ∀ i : Fin 32, validPacked (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1536 : ∀ i : Fin 32, validPacked (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1568 : ∀ i : Fin 32, validPacked (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1600 : ∀ i : Fin 32, validPacked (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1632 : ∀ i : Fin 32, validPacked (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1664 : ∀ i : Fin 32, validPacked (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1696 : ∀ i : Fin 32, validPacked (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1728 : ∀ i : Fin 32, validPacked (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1760 : ∀ i : Fin 32, validPacked (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1792 : ∀ i : Fin 32, validPacked (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1824 : ∀ i : Fin 32, validPacked (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1856 : ∀ i : Fin 32, validPacked (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1888 : ∀ i : Fin 32, validPacked (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1920 : ∀ i : Fin 32, validPacked (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1952 : ∀ i : Fin 32, validPacked (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_1984 : ∀ i : Fin 32, validPacked (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2016 : ∀ i : Fin 32, validPacked (2016+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2048 : ∀ i : Fin 32, validPacked (2048+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2080 : ∀ i : Fin 32, validPacked (2080+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2112 : ∀ i : Fin 32, validPacked (2112+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2144 : ∀ i : Fin 32, validPacked (2144+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2176 : ∀ i : Fin 32, validPacked (2176+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2208 : ∀ i : Fin 32, validPacked (2208+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2240 : ∀ i : Fin 32, validPacked (2240+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2272 : ∀ i : Fin 32, validPacked (2272+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2304 : ∀ i : Fin 32, validPacked (2304+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2336 : ∀ i : Fin 32, validPacked (2336+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2368 : ∀ i : Fin 32, validPacked (2368+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2400 : ∀ i : Fin 32, validPacked (2400+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2432 : ∀ i : Fin 32, validPacked (2432+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2464 : ∀ i : Fin 32, validPacked (2464+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2496 : ∀ i : Fin 32, validPacked (2496+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2528 : ∀ i : Fin 32, validPacked (2528+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2560 : ∀ i : Fin 32, validPacked (2560+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2592 : ∀ i : Fin 32, validPacked (2592+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2624 : ∀ i : Fin 32, validPacked (2624+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2656 : ∀ i : Fin 32, validPacked (2656+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2688 : ∀ i : Fin 32, validPacked (2688+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2720 : ∀ i : Fin 32, validPacked (2720+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2752 : ∀ i : Fin 32, validPacked (2752+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2784 : ∀ i : Fin 32, validPacked (2784+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2816 : ∀ i : Fin 32, validPacked (2816+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2848 : ∀ i : Fin 32, validPacked (2848+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2880 : ∀ i : Fin 32, validPacked (2880+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2912 : ∀ i : Fin 32, validPacked (2912+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2944 : ∀ i : Fin 32, validPacked (2944+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_2976 : ∀ i : Fin 32, validPacked (2976+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3008 : ∀ i : Fin 32, validPacked (3008+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3040 : ∀ i : Fin 32, validPacked (3040+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3072 : ∀ i : Fin 32, validPacked (3072+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3104 : ∀ i : Fin 32, validPacked (3104+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3136 : ∀ i : Fin 32, validPacked (3136+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3168 : ∀ i : Fin 32, validPacked (3168+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3200 : ∀ i : Fin 32, validPacked (3200+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3232 : ∀ i : Fin 32, validPacked (3232+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3264 : ∀ i : Fin 32, validPacked (3264+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3296 : ∀ i : Fin 32, validPacked (3296+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3328 : ∀ i : Fin 32, validPacked (3328+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3360 : ∀ i : Fin 32, validPacked (3360+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3392 : ∀ i : Fin 32, validPacked (3392+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3424 : ∀ i : Fin 32, validPacked (3424+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3456 : ∀ i : Fin 32, validPacked (3456+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3488 : ∀ i : Fin 32, validPacked (3488+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3520 : ∀ i : Fin 32, validPacked (3520+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3552 : ∀ i : Fin 32, validPacked (3552+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3584 : ∀ i : Fin 32, validPacked (3584+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3616 : ∀ i : Fin 32, validPacked (3616+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3648 : ∀ i : Fin 32, validPacked (3648+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3680 : ∀ i : Fin 24, validPacked (3680+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3704) : validPacked i := by
  by_cases h0 : i < 32
  · have hh := validCert_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := validCert_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := validCert_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := validCert_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := validCert_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := validCert_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := validCert_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := validCert_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := validCert_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := validCert_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := validCert_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := validCert_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := validCert_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := validCert_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := validCert_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := validCert_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := validCert_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := validCert_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := validCert_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := validCert_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := validCert_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := validCert_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := validCert_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h736 : i < 768
  · have hh := validCert_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := validCert_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := validCert_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := validCert_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := validCert_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := validCert_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := validCert_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := validCert_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h992 : i < 1024
  · have hh := validCert_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := validCert_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := validCert_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := validCert_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := validCert_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := validCert_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := validCert_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := validCert_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := validCert_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := validCert_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := validCert_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := validCert_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := validCert_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := validCert_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := validCert_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := validCert_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := validCert_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := validCert_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := validCert_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := validCert_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := validCert_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := validCert_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := validCert_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := validCert_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := validCert_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := validCert_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := validCert_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := validCert_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := validCert_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := validCert_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := validCert_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := validCert_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2016 : i < 2048
  · have hh := validCert_2016 ⟨i-2016,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2048 : i < 2080
  · have hh := validCert_2048 ⟨i-2048,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2080 : i < 2112
  · have hh := validCert_2080 ⟨i-2080,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2112 : i < 2144
  · have hh := validCert_2112 ⟨i-2112,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2144 : i < 2176
  · have hh := validCert_2144 ⟨i-2144,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2176 : i < 2208
  · have hh := validCert_2176 ⟨i-2176,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2208 : i < 2240
  · have hh := validCert_2208 ⟨i-2208,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2240 : i < 2272
  · have hh := validCert_2240 ⟨i-2240,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2272 : i < 2304
  · have hh := validCert_2272 ⟨i-2272,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2304 : i < 2336
  · have hh := validCert_2304 ⟨i-2304,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2336 : i < 2368
  · have hh := validCert_2336 ⟨i-2336,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2368 : i < 2400
  · have hh := validCert_2368 ⟨i-2368,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2400 : i < 2432
  · have hh := validCert_2400 ⟨i-2400,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2432 : i < 2464
  · have hh := validCert_2432 ⟨i-2432,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2464 : i < 2496
  · have hh := validCert_2464 ⟨i-2464,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2496 : i < 2528
  · have hh := validCert_2496 ⟨i-2496,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2528 : i < 2560
  · have hh := validCert_2528 ⟨i-2528,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2560 : i < 2592
  · have hh := validCert_2560 ⟨i-2560,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2592 : i < 2624
  · have hh := validCert_2592 ⟨i-2592,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2624 : i < 2656
  · have hh := validCert_2624 ⟨i-2624,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2656 : i < 2688
  · have hh := validCert_2656 ⟨i-2656,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2688 : i < 2720
  · have hh := validCert_2688 ⟨i-2688,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2720 : i < 2752
  · have hh := validCert_2720 ⟨i-2720,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2752 : i < 2784
  · have hh := validCert_2752 ⟨i-2752,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2784 : i < 2816
  · have hh := validCert_2784 ⟨i-2784,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2816 : i < 2848
  · have hh := validCert_2816 ⟨i-2816,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2848 : i < 2880
  · have hh := validCert_2848 ⟨i-2848,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2880 : i < 2912
  · have hh := validCert_2880 ⟨i-2880,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2912 : i < 2944
  · have hh := validCert_2912 ⟨i-2912,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2944 : i < 2976
  · have hh := validCert_2944 ⟨i-2944,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h2976 : i < 3008
  · have hh := validCert_2976 ⟨i-2976,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3008 : i < 3040
  · have hh := validCert_3008 ⟨i-3008,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3040 : i < 3072
  · have hh := validCert_3040 ⟨i-3040,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3072 : i < 3104
  · have hh := validCert_3072 ⟨i-3072,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3104 : i < 3136
  · have hh := validCert_3104 ⟨i-3104,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3136 : i < 3168
  · have hh := validCert_3136 ⟨i-3136,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3168 : i < 3200
  · have hh := validCert_3168 ⟨i-3168,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3200 : i < 3232
  · have hh := validCert_3200 ⟨i-3200,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3232 : i < 3264
  · have hh := validCert_3232 ⟨i-3232,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3264 : i < 3296
  · have hh := validCert_3264 ⟨i-3264,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3296 : i < 3328
  · have hh := validCert_3296 ⟨i-3296,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3328 : i < 3360
  · have hh := validCert_3328 ⟨i-3328,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3360 : i < 3392
  · have hh := validCert_3360 ⟨i-3360,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3392 : i < 3424
  · have hh := validCert_3392 ⟨i-3392,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3424 : i < 3456
  · have hh := validCert_3424 ⟨i-3424,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3456 : i < 3488
  · have hh := validCert_3456 ⟨i-3456,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3488 : i < 3520
  · have hh := validCert_3488 ⟨i-3488,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3520 : i < 3552
  · have hh := validCert_3520 ⟨i-3520,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3552 : i < 3584
  · have hh := validCert_3552 ⟨i-3552,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3584 : i < 3616
  · have hh := validCert_3584 ⟨i-3584,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3616 : i < 3648
  · have hh := validCert_3616 ⟨i-3616,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3648 : i < 3680
  · have hh := validCert_3648 ⟨i-3648,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_3680 ⟨i-3680,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨0,32,444,12⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x290028002800270026002500240023002200210020001f001e001d001c001b,0x310031003100310030002f002f002e002d002c002c002b002b002a002a002a,0x36003600360034003500340033003300320032003200320032003200320032,0x3e003d003d003c003c003b003b003b003a003a003900390038003800370036,0x4e004d004c004b004a0049004800470046004500440043004200410040003f,0x5d005c005b005a00590058005700560055005500540053005200510050004f,0x6b006a006a0069006800670066006500640063006200610060005f005e005d,0x780077007600760075007400730072007200710070006f006e006d006c006c,0x8500840083008200810080007f007f007e007d007d007c007b007a007a0079,0x8f008e008e008d008d008c008c008b008a0089008800870087008600860086,0x9800970097009600960095009500940093009300920092009100900090008f,0xa300a200a200a100a100a0009f009e009d009d009c009b009a009a00990098,0xad00ad00ac00ab00aa00aa00a900a800a800a700a700a600a500a500a400a4,0xbc00bb00ba00b900b800b700b600b500b400b300b200b100b000af00af00ae,0xcb00ca00c900c800c700c600c500c400c300c200c100c000bf00be00bd00bc,0xd900d800d700d600d500d400d400d300d200d100d000cf00ce00cd00cc00cc,0xe500e400e400e300e200e200e100e100e000e000df00de00dd00dc00db00da,0xea00ea00ea00ea00e900e900e900e900e700e700e700e800e700e600e600e6,0xf300f300f200f100f000ef00ef00ee00ed00ec00ec00ec00eb00eb00eb00eb,0x10000ff00fe00fd00fd00fc00fb00fb00fa00fa00f900f800f700f600f500f4,0x10d010c010b010a010901090108010701060105010501040103010201010101,0xbc00bc01190118011701160115011401130113011201110110010f010f010e,0x12501240123012201210120011f011e011d011c011b011a0118011900bc00bc,0x130012f012e012e012d012c012c012b012b012a012901290128012701260126,0x13d013c013c013b013a01390138013801370136013601350134013301320131,0x145014501450144014301430143014301420142014101410140013f013e013e,0x14b014a014a0149014801480148014801470147014601460146014601460146,0x157015601550154015301520151015101500150014f014f014e014d014d014c,0x16401640163016201610160015f015e015d015c015c015b015a015901580158,0x5d005e005f006000610062016e016d016c016b016a01690168016701660165,0x178017701770176017501740173017301720057017101710170016f005c005d,0x183018301820182018101800180017f017f017e017d017c017b017a01790179,0x18e018d018d018d018c018c018b018a01890189018801870186018501850184,0x1980197019701960196019501950194019301920192019101910190018f018e,0x1a001a001a0019f019f019e019e019d019c019b019b019a019a019901990198,0x1a901a801a801a701a701a601a601a601a501a501a401a401a301a201a201a1,0x1b401b301b201b101b001b001af01ae01ae01ad01ad01ac01ab01ab01aa01aa,0x1c201c101c001bf01be01bd01bc01bb01ba01ba01b901b801b701b601b601b5,0x1d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c2,0x1e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d2,0x1ed01ec01ec01eb01ea01e901e801e701e601e501e401e301e301e201e201e1,0x1f101f001f001f001ef01ef01ef01ef01ee01ee01ee01ee01ee01ed01ed01ed,0x1f901f801f701f601f501f501f401f401f301f301f301f201f201f101f101f1,0x2060205020402030203020202020201020001ff01fe01fd01fc01fc01fb01fa,0x212021202110210020f020e020d020c020c020b020a02090208020802070207,0x1c2021f021e021d021d021c021b021a0219021802170216021502140213]
def localHeights0 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs0 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_0 : ∀ i : Fin 32, refOK localPhase0 refs0 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_32 : ∀ i : Fin 32, refOK localPhase0 refs0 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_64 : ∀ i : Fin 32, refOK localPhase0 refs0 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_96 : ∀ i : Fin 32, refOK localPhase0 refs0 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_128 : ∀ i : Fin 32, refOK localPhase0 refs0 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_160 : ∀ i : Fin 32, refOK localPhase0 refs0 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_192 : ∀ i : Fin 32, refOK localPhase0 refs0 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_224 : ∀ i : Fin 32, refOK localPhase0 refs0 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_256 : ∀ i : Fin 32, refOK localPhase0 refs0 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_288 : ∀ i : Fin 32, refOK localPhase0 refs0 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_320 : ∀ i : Fin 32, refOK localPhase0 refs0 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_352 : ∀ i : Fin 32, refOK localPhase0 refs0 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_384 : ∀ i : Fin 32, refOK localPhase0 refs0 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_416 : ∀ i : Fin 32, refOK localPhase0 refs0 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_448 : ∀ i : Fin 32, refOK localPhase0 refs0 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_480 : ∀ i : Fin 32, refOK localPhase0 refs0 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_512 : ∀ i : Fin 32, refOK localPhase0 refs0 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_544 : ∀ i : Fin 32, refOK localPhase0 refs0 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_576 : ∀ i : Fin 32, refOK localPhase0 refs0 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_608 : ∀ i : Fin 32, refOK localPhase0 refs0 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_640 : ∀ i : Fin 32, refOK localPhase0 refs0 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_672 : ∀ i : Fin 32, refOK localPhase0 refs0 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_704 : ∀ i : Fin 32, refOK localPhase0 refs0 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_736 : ∀ i : Fin 32, refOK localPhase0 refs0 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 768) : refOK localPhase0 refs0 i := by
  by_cases h0 : i < 32
  · have hh := refChecked0_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked0_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked0_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked0_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked0_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked0_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked0_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked0_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked0_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked0_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked0_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked0_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked0_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked0_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked0_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked0_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked0_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked0_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked0_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked0_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked0_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked0_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked0_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 6 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨0,32,456,12⟩
def refs1 : Array ℕ := #[0x223022202220221022000090008000700060005000400040003000200010000,0x22a001900180017001600150015001400140229022802270226022502240224,0x2360028002800270026023502340233023202310230022f022e022d022c022b,0x23c023c00310031003000300030023b023a0239023902380238023702370237,0x23f023f023f023e0035003400350035023d023d023d023d023d023d023d023d,0x247024602460245024502440244003b0243024302420242024102410240023f,0x2570256025502540253025202510250024f024e024d024c024b024a02490248,0x266026502640263026202610260025f025e025e025d025c025b025a02590258,0x27502740273027202710270026f026e026d026c026b026a0269026802670266,0x282028102800280027f027e027e027d027c027b027a02790278027702760276,0x28d028c028b028b028a02890288028802870286028602850285028402840283,0x2970296029602950294029302930292029102900290028f028f028e028e028e,0x2a102a002a0029f029f029e029e029d029c029c029b029a0299029802980297,0x2ab02aa02aa02a902a902a802a702a702a602a602a502a402a302a302a202a1,0x2b502b502b402b302b202b202b102b002b002af02af02ae02ad02ad02ac02ac,0x2c402c302c202c102c002bf02be02bd02bc02bb02ba02b902b802b702b702b6,0x2d202d102d002cf02ce02cd02cc02cc02cb02ca02c902c802c702c602c502c4,0x2df02df02de02dd02dc02db02db02da02d902d802d702d602d502d402d302d3,0x2eb02ea02ea02e902e802e802e702e702e602e602e502e402e302e202e102e0,0xea00ea00ea00ea00e900e900e900e900e700e700e700e800e700e600e600e6,0x2f302f302f202f102f102f002f002ef02ee02ed02ed02ed02ec02ec02ec02ec,0x301030002ff02fe02fe02fd02fc02fc02fb02fa02f902f802f702f602f502f4,0x30e030d030c030b030a030a0309030803070306030603050304030303020302,0x31a031903180317011a011a031603150314031403130312031103100310030f,0x32803270326032503240323032203210320031f031e031d031c031b031a031a,0x3330332033103310330032f032f032e032e032d032c032c032b032a03290329,0x340033f033f033e033d033c033b033b033a0339033903380337033603350334,0x349034903490349034803480347034703460346034503450344034303420341,0x34d034d034d034c034b034b034b034b034a034a034a034a034a014701470147,0x359035803570356035503540353035303520352035103510350034f034f034e,0x36703670366036503640363036203610360035f035f035e035d035c035b035a,0x3770376037503740373037203710370036f036e036d036c036b036a03690368,0x38403830383038203810380037f037f037e037d037c037c037b037a03790378,0x38f038f038e038e038d038c038c038b017f038a038903880387038603850385,0x397039603960396039503950394039303920392018801870187039103910390,0x39e039d039d039c039c039b039b039a03990398039801910191019001900397,0x3a403a403a403a303a303a203a203a103a0039f039f019a019a01990199039e,0x3a903a803a803a703a703a603a601a601a501a501a401a401a301a201a203a5,0x1b401b301b201b101b001b001af01ae01ae01ad01ad03ac03ab03ab03aa03aa,0x1c201c101c003b603b503b403b303b203b103b103b003af03ae03ad03ad01b5,0x1d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c2,0x1e003b801de01dd03b701db01da01d901d801d701d601d501d401d301d201d2,0x1ed01ec01ec03be01e901e903bd03bc01e601e603bb03ba03ba03b903b901e1,0x1f101f001f001f001ef01ef01ef01ef01ee01ee01ee01ee01ee01ed01ed01ed,0x1f901f903c403c303c203c203c101f403c003c001f303bf03bf01f101f101f1,0x2060205020402030203020202020201020001ff01fe01fe01fc01fc03c501fa,0x212021202110210020f020e020d020c020c020b020a02090208020802070207,0x3ce03cd03cc03cc03cb03ca03c9000703c803c703c6021502140213]
def localHeights1 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs1 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_0 : ∀ i : Fin 32, refOK localPhase1 refs1 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_32 : ∀ i : Fin 32, refOK localPhase1 refs1 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_64 : ∀ i : Fin 32, refOK localPhase1 refs1 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_96 : ∀ i : Fin 32, refOK localPhase1 refs1 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_128 : ∀ i : Fin 32, refOK localPhase1 refs1 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_160 : ∀ i : Fin 32, refOK localPhase1 refs1 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_192 : ∀ i : Fin 32, refOK localPhase1 refs1 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_224 : ∀ i : Fin 32, refOK localPhase1 refs1 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_256 : ∀ i : Fin 32, refOK localPhase1 refs1 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_288 : ∀ i : Fin 32, refOK localPhase1 refs1 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_320 : ∀ i : Fin 32, refOK localPhase1 refs1 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_352 : ∀ i : Fin 32, refOK localPhase1 refs1 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_384 : ∀ i : Fin 32, refOK localPhase1 refs1 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_416 : ∀ i : Fin 32, refOK localPhase1 refs1 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_448 : ∀ i : Fin 32, refOK localPhase1 refs1 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_480 : ∀ i : Fin 32, refOK localPhase1 refs1 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_512 : ∀ i : Fin 32, refOK localPhase1 refs1 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_544 : ∀ i : Fin 32, refOK localPhase1 refs1 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_576 : ∀ i : Fin 32, refOK localPhase1 refs1 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_608 : ∀ i : Fin 32, refOK localPhase1 refs1 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_640 : ∀ i : Fin 32, refOK localPhase1 refs1 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_672 : ∀ i : Fin 32, refOK localPhase1 refs1 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_704 : ∀ i : Fin 32, refOK localPhase1 refs1 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_736 : ∀ i : Fin 32, refOK localPhase1 refs1 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 768) : refOK localPhase1 refs1 i := by
  by_cases h0 : i < 32
  · have hh := refChecked1_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked1_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked1_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked1_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked1_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked1_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked1_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked1_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked1_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked1_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked1_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked1_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked1_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked1_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked1_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked1_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked1_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked1_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked1_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked1_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked1_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked1_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked1_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 6 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨0,32,468,12⟩
def refs2 : Array ℕ := #[0x223022202220221022003d803d703d603d503d403d303d303d203d103d003cf,0x22a03e203e103e003df03de03de03dd03dd03dc03db03da03d9022502240224,0x23603ed03ed03ec03eb03ea03e903e803e703e603e503e403e3022d022c022b,0x23c023c023c023c03f303f303f303f203f103f003f003ef03ef03ee02370237,0x3f603f603f6023e03f5023e03f503f503f403f403f403f403f403f403f403f4,0x3fe03fd03fd03fc03fc03fb03fb03fb03fa03fa03f903f903f803f803f703f6,0x40e040d040c040b040a040904080407040604050404040304020401040003ff,0x41e041d041c041b041a0419041804170416041504140413041204110410040f,0x42c042b042b042a0429042804270426042504240423042204210420041f041e,0x43804370436043604350434043404330433043204310430042f042e042d042d,0x4430442044104410440043f043e043e043d043c043c043b043b043a043a0439,0x44c044b044b044a044a04490449044804470446044604450445044404440444,0x455045404540453045304520452045104500450044f044f044e044d044d044c,0x460045f045f045e045e045d045c045b045a045a045904580457045704560455,0x46a046a04690468046704670466046504650464046404630462046204610461,0x479047804770476047504740473047204710470046f046e046d046c046c046b,0x48704860485048404830482048104810480047f047e047d047c047b047a0479,0x494049404930492049104900490048f048e048d048c048b048a048904880488,0x2eb02ea02ea02e902e802e802e702e702e602e602e502e40498049704960495,0x49c049c049c049c049b049b049b049b049a049a049a049900e700e600e600e6,0x4a504a504a404a304a304a204a204a104a0049f049f049e049d049d049d049d,0x4b204b104b004af04af04ae04ad04ad04ac04ac04ab04aa04a904a804a704a6,0x4bf04be04bd04bc04bb04bb04ba04b904b804b704b704b604b504b404b304b3,0x4cb04cb04ca04c904c8031d04c704c604c504c504c404c304c204c104c104c0,0x4d704d604d504d404d304d204d104d004cf04ce04cd04cc04c904ca04cb04cb,0x4e204e104e004e004df04de04de04dd04dd04dc04db04db04da04d904d804d8,0x4f004ef04ee04ed04ec04eb04ea04ea04e904e804e804e704e604e504e404e3,0x4f804f804f804f804f704f704f704f704f604f504f404f404f304f204f104f1,0x4fd04fd04fd04fc04fb04fb04fa04fa04f904f904f904f904f904f904f904f9,0x50a05090508050705060505050405040503050305020501050004ff04ff04fe,0x51705170516051505140513051205110510050f050f050e050d050c050b050b,0x5270526052505240523052205210520051f051e051d051c051b051a05190518,0x5320531053105300381052f052e052e052d052c052b052b052a052905280527,0x53c053c053b053b053a0539038c038b038b0538053705360535053405330533,0x5440543054305430542054205410393039203920540053f053f053e053e053d,0x54a054905490548054805470547039a03990398039805460546054505450544,0x54d054d054d03a303a303a203a203a103a0039f039f054c054c054b054b054a,0x3a903a803a803a703a703a603a603a605520552055105510550054f054f054e,0x55a055905580557055605560555055405540553055303ac03ab03ab03aa03aa,0x1c201c101c003b603b503b403b303b203b103b103b003af03ae03ad03ad055b,0x55c01d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c2,0x56603b80565056403b70563056205610560055f055e01d501d4055d01d201d2,0x1ed01ec01ec03be01e901e903bd03bc01e601e603bb03ba03ba03b903b90567,0x56b056a056a01f00569056901ef0569056801ee01ee01ee01ee01ed01ed01ed,0x1f901f903c403c303c203c203c103c103c003c003c003bf03bf056b056b056b,0x2060205020402030203020202020201020001ff01fe01fe01fc01fc03c501fa,0x572057205710570056f056e056d056c056c020b020a02090208020802070207,0x3cf000003ce03cd03cc03cc03cb03ca03c9000703c803c703c6057505740573]
def localHeights2 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs2 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_0 : ∀ i : Fin 32, refOK localPhase2 refs2 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_32 : ∀ i : Fin 32, refOK localPhase2 refs2 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_64 : ∀ i : Fin 32, refOK localPhase2 refs2 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_96 : ∀ i : Fin 32, refOK localPhase2 refs2 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_128 : ∀ i : Fin 32, refOK localPhase2 refs2 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_160 : ∀ i : Fin 32, refOK localPhase2 refs2 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_192 : ∀ i : Fin 32, refOK localPhase2 refs2 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_224 : ∀ i : Fin 32, refOK localPhase2 refs2 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_256 : ∀ i : Fin 32, refOK localPhase2 refs2 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_288 : ∀ i : Fin 32, refOK localPhase2 refs2 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_320 : ∀ i : Fin 32, refOK localPhase2 refs2 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_352 : ∀ i : Fin 32, refOK localPhase2 refs2 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_384 : ∀ i : Fin 32, refOK localPhase2 refs2 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_416 : ∀ i : Fin 32, refOK localPhase2 refs2 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_448 : ∀ i : Fin 32, refOK localPhase2 refs2 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_480 : ∀ i : Fin 32, refOK localPhase2 refs2 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_512 : ∀ i : Fin 32, refOK localPhase2 refs2 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_544 : ∀ i : Fin 32, refOK localPhase2 refs2 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_576 : ∀ i : Fin 32, refOK localPhase2 refs2 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_608 : ∀ i : Fin 32, refOK localPhase2 refs2 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_640 : ∀ i : Fin 32, refOK localPhase2 refs2 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_672 : ∀ i : Fin 32, refOK localPhase2 refs2 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_704 : ∀ i : Fin 32, refOK localPhase2 refs2 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_736 : ∀ i : Fin 32, refOK localPhase2 refs2 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 768) : refOK localPhase2 refs2 i := by
  by_cases h0 : i < 32
  · have hh := refChecked2_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked2_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked2_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked2_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked2_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked2_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked2_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked2_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked2_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked2_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked2_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked2_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked2_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked2_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked2_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked2_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked2_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked2_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked2_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked2_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked2_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked2_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked2_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 6 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨0,32,480,24⟩
def refs3 : Array ℕ := #[0x58405830583058205810580057f057e057d057c057b057a0579057805770576,0x58f058e058d038e038d058c058c058b058b058a058905880587058605850585,0x59e059d059d059c059b059a0599059805970596059505940593059205910590,0x5a605a605a605a505a405a405a405a305a205a105a105a005a0059f059f059f,0x5ab05ab05ab05aa05a905aa05a905a805a705a705a705a705a705a705a705a7,0x5b505b405b305b205b205b105b105b105b005b005af05af05ae05ad05ac05ab,0x5c505c405c305c205c105c005bf05be05bd05bc05bb05ba05b905b805b705b6,0x5d405d305d205d105d005cf05ce05cd05cc05cc05cb05ca05c905c805c705c6,0x5e305e205e105e005df05de05dd05dc05db05da05d905d805d705d605d505d4,0x5ee05ed05ec05ec04df05eb05eb05ea05ea05e905e805e705e605e505e405e4,0x5f905f805f705f705f605f505f405f405f305f205f205f105f105f005f005ef,0x602060106010600060005ff05ff05fe05fd05fc05fc05fb05fb05fa05fa05fa,0x60b060a060a0609060906080608060706060606060506050604060306030602,0x616061506150614061406130612061106100610060f060e060d060d060c060b,0x6210620061f061e061d061d061c061b061b061a061a06190618061806170617,0x630062f062e062d062c062b062a062906280627062606250624062306230622,0x63f063e063d063c063b063a0639063906380637063606350634063306320631,0x494049404930492049104900490048f06460645064406430642064106400640,0xe500e400e400e300e200e200e100e102e602e602e502e40498049704960495,0x64d064c064c064c064b064b064b064a06480648064806490648064706470647,0x65606550654065306530652065206510650064f064f064f064e064e064e064e,0x66406630662066106610660065f065f065e065d065c065b065a065906580657,0x6710670066f066e066d066d066c066b066a0669066906680667066606650665,0x67b067b067a067904cc04cc0678067703210321067606750674067306730672,0x68a0689068806870686068506840683068206810680067f067e067d067c067b,0x697069606950695069406930692069106910690068f068f068e068d068c068b,0x6a406a306a306a206a106a0069f069f069e069d069d069c069b069a06990698,0x6ab06ab06ab06ab06aa06aa06aa06aa06a904f606a806a806a706a606a506a5,0x6af06af06af06ae06ad06ad04fb04fb06ac06ac06ac06ac06ac06ac06ac06ac,0x6ba050906b906b806b706b606b506b506b406b406b3050206b206b106b106b0,0x6c606c606c506c406c3051306c206c106c006bf06bf06be06bd06bc06bb06bb,0x52706d006cf06ce06cd06cc06cb0520051f051e051d051c06ca06c906c806c7,0x53205310531053006d606d506d406d406d306d206d1052b052a052905280527,0x53c053c053b053b053a0539053906da06da06d906d806d70535053405330533,0x54405430543054305420542054106de06dd06dd06dc06db06db053e053e053d,0x54a05490549054805480547054706e106e006df06df05460546054505450544,0x54d054d054d03a303a303a203a203a103a0039f039f054c054c054b054b054a,0x3a903a803a803a703a703a603a603a605520552055105510550054f054f054e,0x1b401b301b201b101b001b001af01ae01ae01ad01ad03ac03ab03ab03aa03aa,0x1c201c101c003b603b503b403b303b203b103b103b003af03ae03ad03ad01b5,0x1d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c2,0x1e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d2,0x6e306e206e201eb01ea01ea01e801e701e501e501e401e301e301e201e201e1,0x6e706e606e606e606e506e506e506e506e4056805680568056806e306e306e3,0x6ee06ee06ed06ec06eb06eb06ea06ea06e906e906e906e806e806e706e706e7,0x6fa06f906f806f706f706f606f606f506f406f306f206f206f106f106f006ef,0x7060706070507040703070207010700070006ff06fe06fd06fc06fc06fb06fb,0x576057607130712071107110710070f070e070d070c070b070a070907080707]
def localHeights3 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs3 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_0 : ∀ i : Fin 32, refOK localPhase3 refs3 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_32 : ∀ i : Fin 32, refOK localPhase3 refs3 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_64 : ∀ i : Fin 32, refOK localPhase3 refs3 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_96 : ∀ i : Fin 32, refOK localPhase3 refs3 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_128 : ∀ i : Fin 32, refOK localPhase3 refs3 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_160 : ∀ i : Fin 32, refOK localPhase3 refs3 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_192 : ∀ i : Fin 32, refOK localPhase3 refs3 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_224 : ∀ i : Fin 32, refOK localPhase3 refs3 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_256 : ∀ i : Fin 32, refOK localPhase3 refs3 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_288 : ∀ i : Fin 32, refOK localPhase3 refs3 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_320 : ∀ i : Fin 32, refOK localPhase3 refs3 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_352 : ∀ i : Fin 32, refOK localPhase3 refs3 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_384 : ∀ i : Fin 32, refOK localPhase3 refs3 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_416 : ∀ i : Fin 32, refOK localPhase3 refs3 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_448 : ∀ i : Fin 32, refOK localPhase3 refs3 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_480 : ∀ i : Fin 32, refOK localPhase3 refs3 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_512 : ∀ i : Fin 32, refOK localPhase3 refs3 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_544 : ∀ i : Fin 32, refOK localPhase3 refs3 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_576 : ∀ i : Fin 32, refOK localPhase3 refs3 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_608 : ∀ i : Fin 32, refOK localPhase3 refs3 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_640 : ∀ i : Fin 32, refOK localPhase3 refs3 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_672 : ∀ i : Fin 32, refOK localPhase3 refs3 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_704 : ∀ i : Fin 32, refOK localPhase3 refs3 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_736 : ∀ i : Fin 32, refOK localPhase3 refs3 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 768) : refOK localPhase3 refs3 i := by
  by_cases h0 : i < 32
  · have hh := refChecked3_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked3_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked3_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked3_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked3_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked3_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked3_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked3_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked3_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked3_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked3_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked3_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked3_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked3_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked3_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked3_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked3_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked3_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked3_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked3_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked3_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked3_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked3_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 6 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨0,32,504,24⟩
def refs4 : Array ℕ := #[0x72107200720071f071e071d071c071b071a0719071807180717071607150714,0x72e072d072c072b072a07290729072807280727072607250724072307220722,0x73d073c073c073b073a0739073807370736073507340733073207310730072f,0x746074607460746074507440744074307420741074107400740073f073f073e,0x74b074b074b074a0749074a0749074907480748074707470747074707470747,0x755075407540753075307520752075107500750074f074f074e074e074d074c,0x76507640763076207610760075f075e075d075c075b075a0759075807570756,0x7740773077207710770076f076e076d076c076c076b076a0769076807670766,0x782078107810780077f077e077d077c077b077a077907780777077607750774,0x78e078d078c078c012d078b078b078a07890788078707860785078407830783,0x79a07990798079807970796079507940793079207920791079107900790078f,0x7a307a207a207a107a107a007a0079f079e079d079d079c079c079b079b079b,0x7ac07ab07ab07aa07aa07a907a907a807a707a707a607a607a507a407a407a3,0x7b707b607b607b507b507b407b307b307b207b107b007af07ae07ae07ad07ac,0x7c207c207c107c007bf07bf07be07bd07bc07bb07bb07ba07b907b907b807b8,0x63107d007cf07ce07cd07cc07cb07ca07c907c807c707c607c507c407c407c3,0x63f063e063d063c063b063a0639063906380637063606350634063306320631,0xd900d907d207d102dc02db02db02da048e048d048c048b048a048904880488,0x7de07dd07dd07dc07db07db07da07da07d907d807d707d607d507d407d300da,0x7e507e407e407e407e307e307e307e307e207e007e007e107e007df07df07df,0x7ee07ed07ec07eb07eb07ea07ea07e907e807e707e707e707e607e607e607e6,0x7fc07fb07fa07f907f907f807f707f707f607f507f407f307f207f107f007ef,0x8090808080708060805080508040803080208010801080007ff07fe07fd07fd,0x814081408130812081108110810080f06830683080e080d080c080b080b080a,0x82208210820081f081e081d081c081b081a0819081808170816081508140814,0x82c082b082a082a027f08290829082808280827082608260825082408230823,0x839083808380837083608350834083408330832083208310830082f082e082d,0x841084108410840083f083f083f083f083e083e083d083d083c083b083a083a,0x846084608460845084408440844084408430842084208420842084208420842,0x85208510850084f084e084d084c084c084b084b084a084a0849084808480847,0x8600860085f085e085d085c085b085a08590858085808570856085508540853,0x870086f086e086d086c086b086a086908680867086608650864086308620861,0x87c087b087b087a087908780877087708760875087408740873087208710870,0x8850885001703e003df0884088408830883088208810880087f087e087d087d,0x88e088d088d088d088c088c088b088a088908890888088708870886088606fa,0x897089608960895089508940894089308920891089108900890088f088f088e,0x54d054d054d089e089e089d089d089c089b089a089a08990899089808980897,0x8a208a108a108a008a0089f089f03a605520552055105510550054f054f054e,0x55a055905580557055605560555055405540553055308a508a408a408a308a3,0x1c201c101c003b603b503b403b303b203b103b103b003af03ae03ad03ad055b,0x1d101d001cf01ce01cd01cc01cb01ca01c901c801c701c601c501c401c301c2,0x8a601df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d2,0x8b108b008b008af08ae08ae08ad08ac08ab08ab08aa08a908a908a808a808a7,0x6e706e606e606e606e506e506e506e506e406e406e406e406e408b108b108b1,0x8b808b808b708b608b508b508b408b408b308b308b308b208b206e706e706e7,0x8c408c308c208c108c108c008c008bf08be08bd08bc08bc08bb08bb08ba08b9,0x8d008d008cf08ce08cd08cc08cb08ca08ca08c908c808c708c608c608c508c5,0x714071408dc08db08da08da08d908d808d7057e08d608d508d408d308d208d1]
def localHeights4 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs4 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_0 : ∀ i : Fin 32, refOK localPhase4 refs4 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_32 : ∀ i : Fin 32, refOK localPhase4 refs4 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_64 : ∀ i : Fin 32, refOK localPhase4 refs4 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_96 : ∀ i : Fin 32, refOK localPhase4 refs4 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_128 : ∀ i : Fin 32, refOK localPhase4 refs4 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_160 : ∀ i : Fin 32, refOK localPhase4 refs4 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_192 : ∀ i : Fin 32, refOK localPhase4 refs4 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_224 : ∀ i : Fin 32, refOK localPhase4 refs4 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_256 : ∀ i : Fin 32, refOK localPhase4 refs4 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_288 : ∀ i : Fin 32, refOK localPhase4 refs4 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_320 : ∀ i : Fin 32, refOK localPhase4 refs4 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_352 : ∀ i : Fin 32, refOK localPhase4 refs4 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_384 : ∀ i : Fin 32, refOK localPhase4 refs4 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_416 : ∀ i : Fin 32, refOK localPhase4 refs4 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_448 : ∀ i : Fin 32, refOK localPhase4 refs4 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_480 : ∀ i : Fin 32, refOK localPhase4 refs4 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_512 : ∀ i : Fin 32, refOK localPhase4 refs4 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_544 : ∀ i : Fin 32, refOK localPhase4 refs4 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_576 : ∀ i : Fin 32, refOK localPhase4 refs4 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_608 : ∀ i : Fin 32, refOK localPhase4 refs4 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_640 : ∀ i : Fin 32, refOK localPhase4 refs4 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_672 : ∀ i : Fin 32, refOK localPhase4 refs4 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_704 : ∀ i : Fin 32, refOK localPhase4 refs4 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_736 : ∀ i : Fin 32, refOK localPhase4 refs4 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 768) : refOK localPhase4 refs4 i := by
  by_cases h0 : i < 32
  · have hh := refChecked4_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked4_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked4_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked4_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked4_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked4_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked4_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked4_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked4_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked4_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked4_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked4_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked4_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked4_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked4_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked4_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked4_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked4_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked4_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked4_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked4_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked4_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked4_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 6 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨32,32,444,12⟩
def refs5 : Array ℕ := #[0x8e308e208e208e108e008df0008000808de08dd000400040003000200010000,0x8ef08ef08ee08ed08ec08eb08eb08ea08ea08e908e808e808e708e608e508e4,0x8fb08fa08f908f908f808f708f608f608f508f408f408f308f308f208f108f0,0x902090209020032003209010900090008ff08fe08fe08fe002d08fd08fc08fc,0x905090509050035003500350904090409030903090309030903090209020902,0x3e003d003d003c003c003b003b0906003a003a003900390038003700370036,0x4e004e0909004b0908004a0048090700470045004500430042004200400040,0x5d005c005b005a0059005900570056017300550054090a005200510051004f,0x910090f090f090e090d006700650065090c0063006100610060090b005e005d,0x91c091c091b091b091a09190918091709170916091509140913091209110911,0x92909280927092609250925092409230922092209210920091f091e091e091d,0x93093309320932093109300930092f092e092d092c092b092b092a092a092a,0x93c093c093b093a093a09390939093809370936093609360935093509340093,0x947094609450944094309420942094109400940093f093e093d093d093d093c,0x952095209510950094f094e094d094c094c094b094b094a0949094909480948,0xbc00bb00ba00b900b800b700b600b500b300b3095600b1095500af09540953,0xcb00ca00c900c800c700c600c500c400c300c200c100c000bf00be00bd00bc,0xd900d800d700d600d500d400d400d300d200d100d000cf00ce00cd00cc00cc,0xe500e300e300e300e200e200e100e100e000e000df00de00dd00dc00db00da,0xed00ec00ec00ec00eb00eb00eb00eb0958095809570957095702eb02eb02eb,0x96109610960095f095e095d095d095c095b095a095a095a0959095900ed00ed,0x96d096c096b096a096a09690968096809670967096609650964096309630962,0x97b097a09790978097709770976097509740973097209710970096f096e096e,0xbc00bb098609850984098309820114098109810980097f097e097d097d097c,0x98f098e098e098d098c098b098a011f09890988011b011b0987011900bc00bc,0x99c099b099a0999099809970996078a078a0995099409940993099209910990,0x13f09a809a709a709a609a509a409a309a209a209a109a009a0099f099e099d,0x1460146014609ae09ae09ae09ae09ae09ad09ad09ac09ac09ab09aa09a909a9,0x14b014a014a0149014801480148014801470147014601460146014601460146,0x157015601550154015301520151015101500150014f014f014e014d014d014c,0x9af01640163016201610160015f015e015d015c015c015b015a015901580158,0x5d005e005f00600061006209b509b4016c016b09b309b209b10167016609b0,0x9bd09bc09bc09bb09ba09b909b809b8017209b7017109b60170016f005c005d,0x9c809c809c709c609c509c409c409c309c309c209c109c109c009bf09be09be,0x9d509d409d409d309d209d109d009d009cf09cf09ce09cd09cc09cb09ca09c9,0x9dd09dc09dc09db09db09da09da019809d909d809d809d709d709d609d509d5,0x9e609e609e509e409e409e309e309e209e109e009e009df09df09df09de09dd,0x9ef09ee09ee09ed09ed09ec09ec09ec09eb09ea09e909e909e809e809e709e6,0x1b309fb09fa09f909f809f709f609f509f409f309f309f209f109f109f009f0,0x1c201c101c00a0201be01bd01bc0a0101ba0a0009ff01b809fe09fd09fd09fc,0x1d101d001d001ce01cd0a0401cb01ca01c901c801c701c60a0301c401c301c2,0x1df01df01dd01dd01dc01db01da01d901d801d701d601d501d401d301d201d2,0xa0c0a0b0a0b0a0a0a090a0801e70a0703bb01e401e40a060a0601e20a0501e1,0x1f301f301f201f201f201f201f101f10a0e0a0e0a0e0a0e0a0e0a0c0a0c0a0d,0xa170a160a150a140a130a130a120a120a110a110a100a100a0f0a0f0a0f01f3,0xa230a220a220a210a210a200a200a1f0a1e0a1d0a1c0a1b0a1a0a1a0a190a18,0xa330a320a310a300a2f0a2e0a2d0a2c0a2b0a2a0a290a280a270a260a250a24,0x1c2021f021e021d021d021c021b021a021a0a380a370a360a350a350a34]
def localHeights5 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs5 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_0 : ∀ i : Fin 32, refOK localPhase5 refs5 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_32 : ∀ i : Fin 32, refOK localPhase5 refs5 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_64 : ∀ i : Fin 32, refOK localPhase5 refs5 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_96 : ∀ i : Fin 32, refOK localPhase5 refs5 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_128 : ∀ i : Fin 32, refOK localPhase5 refs5 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_160 : ∀ i : Fin 32, refOK localPhase5 refs5 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_192 : ∀ i : Fin 32, refOK localPhase5 refs5 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_224 : ∀ i : Fin 32, refOK localPhase5 refs5 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_256 : ∀ i : Fin 32, refOK localPhase5 refs5 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_288 : ∀ i : Fin 32, refOK localPhase5 refs5 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_320 : ∀ i : Fin 32, refOK localPhase5 refs5 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_352 : ∀ i : Fin 32, refOK localPhase5 refs5 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_384 : ∀ i : Fin 32, refOK localPhase5 refs5 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_416 : ∀ i : Fin 32, refOK localPhase5 refs5 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_448 : ∀ i : Fin 32, refOK localPhase5 refs5 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_480 : ∀ i : Fin 32, refOK localPhase5 refs5 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_512 : ∀ i : Fin 32, refOK localPhase5 refs5 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_544 : ∀ i : Fin 32, refOK localPhase5 refs5 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_576 : ∀ i : Fin 32, refOK localPhase5 refs5 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_608 : ∀ i : Fin 32, refOK localPhase5 refs5 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_640 : ∀ i : Fin 32, refOK localPhase5 refs5 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_672 : ∀ i : Fin 32, refOK localPhase5 refs5 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_704 : ∀ i : Fin 32, refOK localPhase5 refs5 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_736 : ∀ i : Fin 32, refOK localPhase5 refs5 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 768) : refOK localPhase5 refs5 i := by
  by_cases h0 : i < 32
  · have hh := refChecked5_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked5_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked5_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked5_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked5_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked5_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked5_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked5_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked5_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked5_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked5_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked5_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked5_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked5_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked5_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked5_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked5_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked5_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked5_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked5_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked5_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked5_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked5_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 6 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨32,32,456,12⟩
def refs6 : Array ℕ := #[0xa3c0a3b0a3b0a3a0a3908df0008000808de08dd000400040003000200010000,0xa4308ef08ee08ed08ec08eb08eb08ea08ea0a420a410a410a400a3f0a3e0a3d,0xa4b08fa08f908f908f808f80a4a0a4a0a490a480a480a470a470a460a450a44,0xa500a500902003200320032003100310a4f0a4e0a4e0a4e023a0a4d0a4c0a4c,0xa530a530a5303f5003500350a520a520a510a510a510a510a510a500a500a50,0x24702460246024502450244024409060243024302420242024102400240023f,0x25702570a5602540a55025302510a540250024e024e024c024b024b02490249,0x266026502640263026202620260025f0a58025e025d0a57025b025a025a0258,0xa5f0a5e0a5d0a5c0a5b0270026e026e0a5a026c026a026a02690a5902670266,0xa6a0a6a0a690a690a680a670a6708280a660a650a640a630a620a610a600a60,0xa750a740a730a730a720a720a710a700a6f0a6f0a6e0a6d0a6d0a6c0a6c0a6b,0xa7a0a7a029a029a009100900090008f0a790a780a780a770a770a760a760a76,0xa840a840a830a820a820a810a810a800a7f0a7e0a7e0a7d0a7c0a7c0a7b0a7a,0xa8e0a8d0a8c0a8b0a8a0a890a890a890a880a880a870a860a850a850a850a84,0xa990a990a980a970a960a950a940a930a930a920a920a910a900a900a8f0a8f,0x2c402c302c202c102c002bf02be02bd02bb02bb0a9d02b90a9c02b70a9b0a9a,0x2d202d102d002cf02ce02cd02cc02cc02cb02ca02c902c802c702c602c502c4,0x2df02df02de02dd02dc02db02db02da02d902d802d702d602d502d402d302d3,0x2eb02e902e902e902e802e802e702e702e602e602e502e402e302e202e102e0,0xed00ec00ec00ec00eb00eb00eb00eb0958095809570957095702eb02eb02eb,0xaa60aa60aa50aa40aa30aa20aa20aa10aa00a9f0a9f0a9f0a9e0a9e02ee02ee,0xab30ab20ab10ab00ab00aaf0aae0aae0aad0aac0aab0aaa0aa90aa80aa80aa7,0xac00abf0abe0abd0abc0abc0abb0aba0ab90ab80ab70ab60ab50ab50ab40ab4,0x31a0acb0aca0ac90ac80ac80ac703150ac60ac60ac50ac40ac30ac20ac20ac1,0xad40ad30ad30ad20ad10ad00acf03220ace0acd031e031e0acc031b031a031a,0xae20ae10ae00adf0ade0add0adc0adb0adb0ada0ad90ad90ad80ad70ad60ad5,0xaef0aee0aed0aed0aec0aeb0aea0ae90ae80ae80ae70ae60ae60ae50ae40ae3,0x14701470147014701470147014601460af40af40af30af303460af20af10af0,0x34d034d034d034c034b034b034b034b034a034a034a034a034a014701470147,0x359035803570356035503540353035303520352035103510350034f034f034e,0xaf503670366036503640363036203610360035f035f035e035d035c035b035a,0x377037603750374037303720afb0afa036f036e0af90af80af7036a03690af6,0xb030b020b020b010b000aff0afe0afe037e0afd037c0afc037b037a03790378,0xb0d0b0d0b0c0b0b0b0a0b090b09058b09c30b080b070b070b060b050b040b04,0xb170b160b160b150b140b130b120b120b110b1109ce09cd09cd0b100b0f0b0e,0x19c019b019b019a019a01990199039e0b190b180b1809d709d709d60b170b17,0xb200b200b1f0b1e0b1e0b1d0b1d0b1c0b1b0b1a0b1a09df09df09df09de019c,0xb240b230b230b220b220b210b2109ec09eb09ea09e909e909e809e809e70b20,0x1b309fb09fa09f909f809f709f609f509f409f309f30b270b260b260b250b25,0x1c201c101c00b2d03b503b403b30b2c03b10b2b0b2a03af0b290b280b2809fc,0x1d101d001d001ce01cd0a0401cb01ca01c901c801c701c60a0301c401c301c2,0x1df03b801dd01dd03b701db01da01d901d801d701d601d501d401d301d201d2,0xa0c0a0b0a0b0a0b0a080a0803bc0b3003bb03bb03bb0b2f0b2f03b90b2e01e1,0x1f301f301f201f201f201f201f101f10a0e0a0e0a0e0a0e0a0e0a0c0a0c0a0d,0xa170a170b370b360b350b350b340a120b330b330a100b320b310a0f0a0f01f3,0xa230a220a220a210a210a200a200a1f0a1e0a1d0a1c0b390a1a0a1a0b380a18,0xa330a320a310a300a2f0a2e0a2d0a2c0a2b0a2a0a290a280a270a260a250a24,0x3ce03cd03cc03cc03cb03ca03c903c90b3c0b3b0b3a0a350a350a34]
def localHeights6 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs6 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_0 : ∀ i : Fin 32, refOK localPhase6 refs6 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_32 : ∀ i : Fin 32, refOK localPhase6 refs6 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_64 : ∀ i : Fin 32, refOK localPhase6 refs6 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_96 : ∀ i : Fin 32, refOK localPhase6 refs6 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_128 : ∀ i : Fin 32, refOK localPhase6 refs6 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_160 : ∀ i : Fin 32, refOK localPhase6 refs6 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_192 : ∀ i : Fin 32, refOK localPhase6 refs6 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_224 : ∀ i : Fin 32, refOK localPhase6 refs6 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_256 : ∀ i : Fin 32, refOK localPhase6 refs6 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_288 : ∀ i : Fin 32, refOK localPhase6 refs6 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_320 : ∀ i : Fin 32, refOK localPhase6 refs6 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_352 : ∀ i : Fin 32, refOK localPhase6 refs6 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_384 : ∀ i : Fin 32, refOK localPhase6 refs6 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_416 : ∀ i : Fin 32, refOK localPhase6 refs6 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_448 : ∀ i : Fin 32, refOK localPhase6 refs6 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_480 : ∀ i : Fin 32, refOK localPhase6 refs6 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_512 : ∀ i : Fin 32, refOK localPhase6 refs6 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_544 : ∀ i : Fin 32, refOK localPhase6 refs6 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_576 : ∀ i : Fin 32, refOK localPhase6 refs6 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_608 : ∀ i : Fin 32, refOK localPhase6 refs6 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_640 : ∀ i : Fin 32, refOK localPhase6 refs6 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_672 : ∀ i : Fin 32, refOK localPhase6 refs6 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_704 : ∀ i : Fin 32, refOK localPhase6 refs6 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_736 : ∀ i : Fin 32, refOK localPhase6 refs6 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 768) : refOK localPhase6 refs6 i := by
  by_cases h0 : i < 32
  · have hh := refChecked6_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked6_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked6_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked6_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked6_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked6_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked6_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked6_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked6_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked6_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked6_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked6_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked6_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked6_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked6_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked6_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked6_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked6_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked6_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked6_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked6_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked6_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked6_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 6 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨32,32,468,12⟩
def refs7 : Array ℕ := #[0xa3c0a3b0a3b0a3a0a390b3f03d703d70b3e0b3d03d303d303d203d103d003cf,0xa430a430b460b450b440b430b43088308830b420b410b410b400a3f0a3e0a3d,0xa4b0b4d0b4c0b4c0b4b0b4b0b4a0b4a0b490b480b480b470b470a460a450a44,0xa500a500a50023d023d023d023c023c0b500b4f0b4f0b4f03f10b4e0a4c0a4c,0xb540b540b5403f503f503f50b530b530b520b520b520b520b520b510b510b51,0x3fe03fd03fd03fc03fc03fb03fb0b5503fa03fa03f903f903f803f703f703f6,0x40e040e0b58040b0b57040a04080b5604070405040504030402040204000400,0x41e041d041c041b041a041a041804170b5a041504140b59041204110411040f,0xb600b5f0b5f0b5e0b5d0428042604260b5c04240422042204210b5b041f041e,0xb6b0b6b0b6a0b6a0b690b680b680b670b670b660b650b640b630b620b610b61,0xb770b760b750b750b740b740b730b720b710b700b6f0b6e0b6e0b6d0b6d0b6c,0x29c029c029b029b0b7d0b7c0b7c02970b7b0b7a0b7a0b790b790b780b780b78,0xb860b860b850b840b840b830b830b820b810b800b800b800b7f0b7f0b7e029c,0xb910b900b8f0b8e0b8d0b8c0b8c0b8b0b8a0b8a0b890b880b870b870b870b86,0xb9c0b9c0b9b0b9a0b990b980b970b960b960b950b950b940b930b930b920b92,0x4790478047704760475047404730472047004700ba0046e0b9f046c0b9e0b9d,0x48704860485048404830482048104810480047f047e047d047c047b047a0479,0x494049404930492049104900490048f048e048d048c048b048a048904880488,0x2eb02e902e902e902e802e802e702e702e602e602e502e40498049704960495,0xba3049e049e049e02ec02ec02ec02ec0ba20ba20ba10ba1095702eb02eb02eb,0xbad0bad0bac0bab0baa0ba90ba90ba80ba70ba60ba60ba50ba40ba40ba30ba3,0xbb90bb80bb70bb60bb60bb50bb40bb40bb30bb30bb20bb10bb00baf0baf0bae,0xbc70bc60bc50bc40bc30bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bba0bba,0x4cb0bd30bd20bd10bd00bcf0bce04c60bcd0bcd0bcc0bcb0bca0bc90bc90bc8,0xbdc0bdb0bdb0bda0bd90bd80bd704d10bd60bd504cd04cd0bd404ca04cb04cb,0xbe90be80be70be60be50be40be305ea05ea0be20be10be10be00bdf0bde0bdd,0x4f20bf50bf40bf40bf30bf20bf10bf00bef0bef0bee0bed0bed0bec0beb0bea,0x34a034a034a034a034a034a034a034a0bf901490bf80bf804f50bf70bf60bf6,0x4fd04fd04fd04fc04fb04fb04fa04fa04f904f904f904f904f904f904f904f9,0x50a05090508050705060505050405040503050305020501050004ff04ff04fe,0xbfa05170516051505140513051205110510050f050f050e050d050c050b050b,0x527052605250524052305220c000bff051f051e0bfe0bfd0bfc051a05190bfb,0xc070c060c060c050b000c040c030c03052d0c02052b0c01052a052905280527,0xc110c110c100c0f0c0e0c0d0b09058b058b0c0c0c0b0c0b0c0a0c090c080c08,0xc1c0c1b0c1b0c1a0c190c180c170b120b110b110c160c150c150c140c130c12,0x3a0039f039f054c054c054b054b039e0b190b180b180c1e0c1e0c1d0c1c0c1c,0xc220c220c210b1e0b1e0b1d0b1d0b1c0b1b0b1a0b1a0c200c200c200c1f03a0,0xb240b230b230b220b220b210b210b210c270c260c250c250c240c240c230c22,0x5590c300c2f0c2e0c2d0c2c0c2b0c2a0c290c280c280b270b260b260b250b25,0x1c201c101c00b2d03b503b403b30b2c03b10b2b0b2a03af0b290b280b280c31,0x55c01d001d001ce01cd0a0401cb01ca01c901c801c701c60a0301c401c301c2,0x3b803b80564056403b70563056205610560055f055e01d501d4055d01d201d2,0xa0c0a0b0a0b0a0b0a080a0803bc0b3003bb03bb03bb0b2f0b2f03b90b2e0567,0x3c003c003bf01f203bf03bf01f1056b0c320a0e0a0e0a0e0a0e0a0c0a0c0a0d,0xa170a170b370b360b350b350b340b340b330b330b320b320b310b310b3103c0,0xa230a220a220a210a210a200a200a1f0a1e0a1d0a1c0b390a1a0a1a0b380a18,0xc3b0c3a0c390c380c370c360c350c340c330a2a0a290a280a270a260a250a24,0x3cf000003ce03cd03cc03cc03cb03ca03c903c90b3c0b3b0b3a0c3d0c3d0c3c]
def localHeights7 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs7 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_0 : ∀ i : Fin 32, refOK localPhase7 refs7 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_32 : ∀ i : Fin 32, refOK localPhase7 refs7 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_64 : ∀ i : Fin 32, refOK localPhase7 refs7 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_96 : ∀ i : Fin 32, refOK localPhase7 refs7 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_128 : ∀ i : Fin 32, refOK localPhase7 refs7 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_160 : ∀ i : Fin 32, refOK localPhase7 refs7 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_192 : ∀ i : Fin 32, refOK localPhase7 refs7 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_224 : ∀ i : Fin 32, refOK localPhase7 refs7 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_256 : ∀ i : Fin 32, refOK localPhase7 refs7 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_288 : ∀ i : Fin 32, refOK localPhase7 refs7 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_320 : ∀ i : Fin 32, refOK localPhase7 refs7 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_352 : ∀ i : Fin 32, refOK localPhase7 refs7 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_384 : ∀ i : Fin 32, refOK localPhase7 refs7 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_416 : ∀ i : Fin 32, refOK localPhase7 refs7 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_448 : ∀ i : Fin 32, refOK localPhase7 refs7 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_480 : ∀ i : Fin 32, refOK localPhase7 refs7 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_512 : ∀ i : Fin 32, refOK localPhase7 refs7 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_544 : ∀ i : Fin 32, refOK localPhase7 refs7 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_576 : ∀ i : Fin 32, refOK localPhase7 refs7 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_608 : ∀ i : Fin 32, refOK localPhase7 refs7 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_640 : ∀ i : Fin 32, refOK localPhase7 refs7 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_672 : ∀ i : Fin 32, refOK localPhase7 refs7 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_704 : ∀ i : Fin 32, refOK localPhase7 refs7 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_736 : ∀ i : Fin 32, refOK localPhase7 refs7 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 768) : refOK localPhase7 refs7 i := by
  by_cases h0 : i < 32
  · have hh := refChecked7_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked7_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked7_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked7_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked7_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked7_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked7_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked7_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked7_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked7_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked7_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked7_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked7_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked7_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked7_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked7_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked7_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked7_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked7_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked7_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked7_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked7_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked7_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 6 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

def localPhase8 : Phase := ⟨32,32,480,24⟩
def refs8 : Array ℕ := #[0xc440c430c430c420c410c40057f057f0c3f0c3e057b057a0579057805770576,0xc4e0c4e0c4d0c4c0c4b0c4a0c4a038b038b0c490c0b0c0b0c480c470c460c45,0xc590c580c570c570c560c560c550c550c540c530c530c520c520c510c500c4f,0xc5f0c5f0c5f0c5e0c5e0c5e05a505a50c5d0c5c0c5c0c5c05a20c5b0c5a0c5a,0xc630c630c6305a905a905a90c620c610c600c600c600c600c600c5f0c5f0c5f,0x5b505b405b305b205b205b105b10c6405b005b005af05af05ae05ac05ac05ab,0x5c505c50c6805c20c6705c105bf0c660c6505bc05bc05ba05b905b905b705b7,0x5d405d305d205d105d005d005ce05cd0c6a05cc05cb0c6905c905c805c805c6,0xc720c710c700c6f0c6e05de05dc05dc0c6d05da0c6c05d805d70c6b05d505d4,0xc7c0c7c0c7b0c7b0c7a0c790c7904dd04dd0c780c770c760c750c740c730c73,0xc880c870c860c860c850c850c840c830c820c810c800c7f0c7f0c7e0c7e0c7d,0xc910c910c900c900c8f0c8e0c8e0c8d0c8c0c8b0c8b0c8a0c8a0c890c890c89,0xc9a0c9a0c990c980c980c970c970c960c950c940c940c940c930c930c920c91,0xca50ca40ca30ca20ca10ca00ca00c9f0c9e0c9e0c9d0c9c0c9b0c9b0c9b0c9a,0xcb10cb00caf0cae0cad0cac0cab0caa0caa0ca90ca90ca80ca70ca70ca60ca6,0x630062f062e062d062c062b062a0629062706270cb506250cb406230cb30cb2,0x63f063e063d063c063b063a0639063906380637063606350634063306320631,0x494049404930492049104900490048f06460645064406430642064106400640,0xe500e300e300e300e200e200e100e102e602e602e502e40498049704960495,0x650049f049f049f0cb90cb90cb9049d0cb80cb80cb70cb70cb70cb60cb60cb6,0xcc30cc20cc10cc00cbf0cbe0cbe0cbd0cbc0cbb0cbb0cbb0cba0cba06500650,0xcd00ccf0cce0ccd0ccd0ccc0ccb0ccb0cca0cc90cc80cc70cc60cc50cc50cc4,0xcdd0cdc0cdb0cda0cd90cd90cd80cd70cd60cd50cd40cd30cd20cd20cd10cd1,0x67b0ce80ce70ce60ce50ce50ce406770ce30ce30ce20ce10ce00cdf0cdf0cde,0xcf10cf00cf00cef0cee0ced0cec06840ceb0cea068006800ce9067d067c067b,0xcfd0cfc0cfb0cfa0cf90cf80cf70cf60cf60cf50c770c770c750cf40cf30cf2,0x6a60d090d080d080d070d060d050d040d030d030d020d010d010d000cff0cfe,0x4f904f904f904f904f904f904f904f9034c0bf90d0c0d0c04f60d0b0d0a0d0a,0x6af06af06af06ae06ad06ad04fb04fb06ac06ac06ac06ac06ac06ac06ac06ac,0x6ba050906b906b806b706b606b506b506b406b406b3050206b206b106b106b0,0xd0d06c606c506c406c3051306c206c106c006bf06bf06be06bd06bc06bb06bb,0x52706d006cf06ce06cd06cc0d100bff051f051e0bfe0bfd0d0f06c906c80d0e,0xc070c060c060c050d140d130d120d1206d30d1106d10c01052a052905280527,0xc110c110c100c0f0c0e0c0d0c0d0d170d170d160d150d150c0a0c090c080c08,0xc1c0c1b0c1b0c1a0c190c180c170c170d1a0d1a0d190d180d180c140c130c12,0x3a0039f039f054c054c054b054b054a0d1c0d1b0d1b0c1e0c1e0c1d0c1c0c1c,0xc220c220c210b1e0b1e0b1d0b1d0b1c0b1b0b1a0b1a0c200c200c200c1f03a0,0xb240b230b230b220b220b210b210b210c270c260c250c250c240c240c230c22,0x1b309fb09fa09f909f809f709f609f509f409f309f30b270b260b260b250b25,0x1c201c101c00b2d03b503b403b30b2c03b10b2b0b2a03af0b290b280b2809fc,0x1d101d001d001ce01cd0a0401cb01ca01c901c801c701c60a0301c401c301c2,0x1df01df01dd01dd01dc01db01da01d901d801d701d601d501d401d301d201d2,0xd1d0a0a0a0a0a0a0a090a0901e70a0701e401e401e40a060a0601e20a0501e1,0x6e906e906e806e806e806e806e706e70d1f0c320c320c320c320d1d0d1d0d1e,0xd270d270d260d250d240d240d230d230d220d220d210d210d200d200d2006e9,0xd320d310d31088708870d300d300d2f0d2e0d2d0d2c0d2b0d2a0d2a0d290d28,0xd420d410d400d3f0d3e0d3d0d3c0d3b0d3a0d390d380d370d360d350d340d33,0x576057607130712071107110710070f070e070e0d470d460d450d440d440d43]
def localHeights8 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs8 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_0 : ∀ i : Fin 32, refOK localPhase8 refs8 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_32 : ∀ i : Fin 32, refOK localPhase8 refs8 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_64 : ∀ i : Fin 32, refOK localPhase8 refs8 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_96 : ∀ i : Fin 32, refOK localPhase8 refs8 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_128 : ∀ i : Fin 32, refOK localPhase8 refs8 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_160 : ∀ i : Fin 32, refOK localPhase8 refs8 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_192 : ∀ i : Fin 32, refOK localPhase8 refs8 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_224 : ∀ i : Fin 32, refOK localPhase8 refs8 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_256 : ∀ i : Fin 32, refOK localPhase8 refs8 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_288 : ∀ i : Fin 32, refOK localPhase8 refs8 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_320 : ∀ i : Fin 32, refOK localPhase8 refs8 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_352 : ∀ i : Fin 32, refOK localPhase8 refs8 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_384 : ∀ i : Fin 32, refOK localPhase8 refs8 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_416 : ∀ i : Fin 32, refOK localPhase8 refs8 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_448 : ∀ i : Fin 32, refOK localPhase8 refs8 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_480 : ∀ i : Fin 32, refOK localPhase8 refs8 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_512 : ∀ i : Fin 32, refOK localPhase8 refs8 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_544 : ∀ i : Fin 32, refOK localPhase8 refs8 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_576 : ∀ i : Fin 32, refOK localPhase8 refs8 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_608 : ∀ i : Fin 32, refOK localPhase8 refs8 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_640 : ∀ i : Fin 32, refOK localPhase8 refs8 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_672 : ∀ i : Fin 32, refOK localPhase8 refs8 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_704 : ∀ i : Fin 32, refOK localPhase8 refs8 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked8_736 : ∀ i : Fin 32, refOK localPhase8 refs8 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked8 (i : ℕ) (hi : i < 768) : refOK localPhase8 refs8 i := by
  by_cases h0 : i < 32
  · have hh := refChecked8_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked8_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked8_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked8_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked8_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked8_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked8_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked8_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked8_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked8_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked8_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked8_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked8_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked8_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked8_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked8_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked8_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked8_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked8_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked8_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked8_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked8_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked8_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked8_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked8 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase8 localHeights8 i := by
  have ok := refChecked8 i hi
  have eq : localGrid.bin 6 1 localPhase8 i = packedBin (refAt refs8 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights8
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass8 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights8 i).1+(localHeights8 i).2) := by decide +kernel

def localPhase9 : Phase := ⟨32,32,504,24⟩
def refs9 : Array ℕ := #[0xd4e0d4d0d4d0d4c0d4b0d4a071c071c0d490d48071807180717071607150714,0xd570d570d560d550d540d530d530d520d520d510b070b070b060d500b040d4f,0xd620d610d600d600d5f0d5f0d5e0d5e0d5d0d5c0d5c0d5b0d5b0d5a0d590d58,0xd6a0d6a0d6a074707470d690d680d680d670d660d660d6607420d650d640d63,0xd6e0d6e0d6e0749074907490d6d0d6d0d6c0d6c0d6b0d6b0d6b0d6a0d6a0d6a,0x7550754075407530753075207520d6f07500750074f074f074e074d074d074c,0x76507650d7207620d710761075f0d70075e075c075c075a0759075907570757,0x77407730772077107700770076e076d0d74076c076b0d730769076807680766,0xd7a0d790d790d780d77077e077c077c0d76077a0778077807770d7507750774,0xd830d830d820d820d810d800d80012b0d7f0d7e0ad90d7d0ad80d7c0d7b0d7b,0xd8e0d8d0d8c0d8c0d8b0d8b0d8a0d890d880d880d870d860d860d850d850d84,0xd970d970d960d960d950d940d940d930d920d910d910d900d900d8f0d8f0d8f,0xda00da00d9f0d9e0d9e0d9d0d9d0d9c0d9b0d9a0d9a0d9a0d990d990d980d97,0xdab0daa0da90da80da70da60da60da60da50da40da30da20da10da10da10da0,0xdb70db70db60db50db40db30db20db10db00daf0daf0dae0dad0dad0dac0dac,0x63107d007cf07ce07cd07cc07cb07ca07c807c80dbb07c60dba07c40db90db8,0x63f063e063d063c063b063a0639063906380637063606350634063306320631,0xd900d907d207d102dc02db02db02da048e048d048c048b048a048904880488,0x7de07dc07dc07dc07db07db07da07da07d907d807d707d607d507d407d300da,0x7e80dc10dc10dc10dc00dc00dc00dc00dbf0dbe0dbd0dbd0dbd0dbc0dbc0dbc,0xdcb0dca0dc90dc80dc70dc60dc60dc50dc40dc30dc30dc30dc20dc207e807e8,0xd840dd70dd60dd50dd50dd40dd30dd30dd20dd10dd00dcf0dce0dcd0dcd0dcc,0xde40de30de20de10de00de00ddf0dde0ddd0ddc0ddb0dda0dd90dd90dd80dd8,0x81407730dee0ded0dec0dec0deb080f0dea0dea0de90de80de70de60de60de5,0xdf70df60df60df50df40df30df2081c0df10df0081808180def081508140814,0xe040e030e020e010e000dff0dfe027d027d0dfd0dfc0dfc0dfb0dfa0df90df8,0xe110e100e0f0e0f0e0e0e0d0e0c0e0b0e0a0e0a0e090e080e080e070e060e05,0x842084208420e150e150e150e150e1506ae06ae0e140e14083e0e130e120e12,0x846084608460845084408440844084408430842084208420842084208420842,0x85208510850084f084e084d084c084c084b084b084a084a0849084808480847,0xe160860085f085e085d085c085b085a08590858085808570856085508540853,0x870086f086e086d086c086b0e1c0e1b086808670e1a0e190e18086308620e17,0xe240e230e230e220e210e200e1f0e1f08760e1e08740e1d0873087208710870,0xd330d330e2a08c60e290e280e2803dd03dd0e270b410b410b400e260e250e25,0xe350e340e340e330e320e310e300e300e2f0e2f0e2e0e2d0e2d0e2c0e2b0d32,0x89b089a089a089908990898089808970e390e380e380e370e370e360e350e35,0xc220c220c210e400e400e3f0e3f0e3e0e3d0e3c0e3c0e3b0e3b0e3b0e3a089b,0xe440e430e430e420e420e410e410b210c270c260c250c250c240c240c230c22,0x5590c300c2f0c2e0c2d0c2c0c2b0c2a0c290c280c280e470e460e460e450e45,0x1c201c101c00b2d03b503b403b30b2c03b10b2b0b2a03af0b290b280b280c31,0x1d101d001d001ce01cd0a0401cb01ca01c901c801c701c60a0301c401c301c2,0xe4801df01dd01dd01dc01db01da01d901d801d701d601d501d401d301d201d2,0xe4e0e4d0e4d0e4d0e4c0e4c08ac0e4b08aa08aa08aa0e4a0e4a08a80e4908a7,0x6e906e906e806e806e806e806e706e70d1f0d1f0d1f0d1f0d1f0e4e0e4e0e4f,0xe570e570e560e550e540e540e530e530e520e520e510e510e500d200d2006e9,0xe620e610e6106db06db0e600e600e5f0e5e0e5d0e5c0e5b0e5a0e5a0e590e58,0xe720e710e700e6f0e6e0e6d0e6c0e6b0e6a0e690e680e670e660e650e640e63,0x714071408dc08db08da08da08d908d808d708d70e770e760e750e740e740e73]
def localHeights9 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs9 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_0 : ∀ i : Fin 32, refOK localPhase9 refs9 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_32 : ∀ i : Fin 32, refOK localPhase9 refs9 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_64 : ∀ i : Fin 32, refOK localPhase9 refs9 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_96 : ∀ i : Fin 32, refOK localPhase9 refs9 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_128 : ∀ i : Fin 32, refOK localPhase9 refs9 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_160 : ∀ i : Fin 32, refOK localPhase9 refs9 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_192 : ∀ i : Fin 32, refOK localPhase9 refs9 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_224 : ∀ i : Fin 32, refOK localPhase9 refs9 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_256 : ∀ i : Fin 32, refOK localPhase9 refs9 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_288 : ∀ i : Fin 32, refOK localPhase9 refs9 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_320 : ∀ i : Fin 32, refOK localPhase9 refs9 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_352 : ∀ i : Fin 32, refOK localPhase9 refs9 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_384 : ∀ i : Fin 32, refOK localPhase9 refs9 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_416 : ∀ i : Fin 32, refOK localPhase9 refs9 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_448 : ∀ i : Fin 32, refOK localPhase9 refs9 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_480 : ∀ i : Fin 32, refOK localPhase9 refs9 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_512 : ∀ i : Fin 32, refOK localPhase9 refs9 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_544 : ∀ i : Fin 32, refOK localPhase9 refs9 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_576 : ∀ i : Fin 32, refOK localPhase9 refs9 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_608 : ∀ i : Fin 32, refOK localPhase9 refs9 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_640 : ∀ i : Fin 32, refOK localPhase9 refs9 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_672 : ∀ i : Fin 32, refOK localPhase9 refs9 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_704 : ∀ i : Fin 32, refOK localPhase9 refs9 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked9_736 : ∀ i : Fin 32, refOK localPhase9 refs9 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked9 (i : ℕ) (hi : i < 768) : refOK localPhase9 refs9 i := by
  by_cases h0 : i < 32
  · have hh := refChecked9_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked9_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked9_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked9_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked9_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked9_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked9_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked9_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked9_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked9_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked9_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked9_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked9_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked9_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked9_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked9_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked9_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked9_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked9_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked9_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked9_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked9_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked9_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked9_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked9 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase9 localHeights9 i := by
  have ok := refChecked9 i hi
  have eq : localGrid.bin 6 1 localPhase9 i = packedBin (refAt refs9 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights9
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass9 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights9 i).1+(localHeights9 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro F hF hd hc c0 c1 c2 c3 c4 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 6 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 6 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c3]
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((575/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c4]
  have hsmall : ((600/1000:ℚ):ℝ) ≤ ‖F.coeff 4‖  := by norm_num <;> linarith only [c2]
  by_cases hcut0 : φ ≤ ((32:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((468:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((444:ℝ)*(Real.pi/768)) ((468:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((456:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((444:ℝ)*(Real.pi/768)) ((456:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((468:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((468:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((468:ℝ)*(Real.pi/768)) ((480:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((504:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((468:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((444:ℝ)*(Real.pi/768)) ((468:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((456:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((444:ℝ)*(Real.pi/768)) ((456:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((456:ℝ)*(Real.pi/768)) ((468:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
          182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((468:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((468:ℝ)*(Real.pi/768)) ((480:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
          182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((504:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((480:ℝ)*(Real.pi/768)) ((504:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
            182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((504:ℝ)*(Real.pi/768)) ((528:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
