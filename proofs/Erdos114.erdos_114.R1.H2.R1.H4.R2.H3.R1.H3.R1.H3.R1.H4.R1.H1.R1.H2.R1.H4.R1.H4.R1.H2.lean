import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
  | 0 => #[0x3f1600,0x401500,0x100010401501,0x2b002a411502,0x330031411503,0x3c003b421503,0x430041421504,0x51004e431505,0x580054431506,0x5e005a441506,0x65005f441507,0x700068451408,0x76006d451409,0x81007646140a,0x85007a47140a,0x8c007e47140b,0x96008548140c,0x9f008c49140d,0xa900924a140e,0xaf00964a140f,0xb200984b140f,0xba009b4c1310,0xc0009d4c1311,0xc3009f4d1311,0xcb00a34e1312,0xd400a64f1313,0xdc00a9501314,0xe400ab511315,0xeb00a7521216,0xf300a8531217,0xfb00a8541218,0x10200a9551219,0x10400a9561219,0x10c00ad57121a,0x10a00ad57111a,0x11100b158111b,0x11900b559111c,0x12000b85a111d,0x12200bc5b111d,0x12700bc5b111e,0x12400bc5b101e,0x12600bf5c101e,0x12b00bf5c101f,0x12d00c25d101f,0x12900c25d0f1f,0x12700bf5c0f1f,0x12300bf5c0e1f,0x11c00bc5b0e1e,0x11b00b85a0e1e,0x11600b85a0e1d,0x11000b5590d1d,0x10900b1580d1c,0x10700ad570d1c,0x10200ad570d1b,0x10000a9560d1b,0xfb00a9560d1a,0xf900a5550d1a,0xf100a5550c19,0xef00a1540c19,0xe8009d530c18,0xe60099520c18,0xe10099520c17,0xde0095510c17,0xd60095510b16]
  | 1 => #[0xcf0090500b15,0xcd008c4f0b15,0xc8008c4f0b14,0xc500874e0b14,0xc000874e0b13,0xb900824d0b12,0xb6007d4c0b12,0xb1007d4c0b11,0xac00784b0a11,0xa400724a0a10,0x9f00724a0a0f,0x9b006c490a0f,0x930066480a0e,0x8e0066480a0d,0x850064470a0c,0x7c0061460a0b,0x75005b46090a,0x70005845090a,0x6b0057450909,0x610052440908,0x56004a430907,0x500047430906,0x43003d420905,0x3d0038420804,0x2d002b410803,0x170016400802,0xd000d400801,0x400800,0x3f0800,0x3f0700,0x3e0701,0x3e0702,0x3e0703,0x3d0703,0x3d0704,0x3d0705,0x3d0706,0x3d0606,0x3c0607,0x3c0608,0x1000073c0609,0x2300143c060a,0x30001d3c060b,0x3a00233c060c,0x34001d3c050c,0x3e00223c050d,0x4600253c050e,0x4e00283c050f,0x55002d3d050f,0x5c002f3d0510,0x6200303d0511,0x5b00273d0411,0x6100283d0412,0x67002a3e0412,0x6c002a3e0413,0x71002b3e0414,0x7b002b3f0415,0x7f002c3f0416,0x7d0021400317,0x840024410318,0x870024410319,0x8a0033420319,0x7a0033420219,0x7e003e43021a]
  | 2 => #[0x82004844021b,0x86005045021c,0x87005846021c,0x88005846021d,0x66005f47011d,0x66006648011d,0x6c006c49011e,0x7200724a011e,0x7800784b011e,0x7800784b001f,0x7d007d4c001f,0x8200824d001f,0x8700874e001f,0x8c008c4f001f,0x90009050001f,0x95009551001f,0x99009952001f,0x99009952001e,0x9d009d53001e,0x9d009d53001d,0x9d009d53001c,0xa100a154001c,0xa100a154001b,0x9d009d53001b,0x9d009d53001a,0x9d009d530019,0x9d009d530018,0x990099520017,0x990099520016,0x990099520115,0x950095510115,0x950095510114,0x900090500113,0x900090500112,0x8c008c4f0112,0x8c008c4f0111,0x8a00874e0211,0x8a00874e0210,0x8600824d020f,0x82007d4c020e,0x80007d4c020d,0x7b00784b020c,0x7600724a020b,0x74006c49030a,0x6d0066480309,0x66005f470308,0x63005f470307,0x5b0058460306,0x560050450406,0x530050450405,0x490048440404,0x3e003e430403,0x350033420403,0x330033420402,0x240024410401,0x400400,0x3f0400,0x3f0500,0x3e0500,0x3d0501,0x3c0502,0x3c0503,0x3b0503,0x3a0504]
  | 3 => #[0x390605,0x380606,0x370607,0x360608,0x350609,0x35060a,0x34060a,0x33070b,0x32070c,0x31070d,0x30070e,0x30070f,0x2f070f,0x2f0710,0x2e0711,0x2e0811,0x2d0812,0x2c0813,0x2c0814,0x2b0814,0x2b0815,0x2b0915,0x2a0916,0x1100022a0917,0x2f00102a0918,0x370014290919,0x43001c290a19,0x520025290a1a,0x5e002d290a1b,0x6a0033290a1c,0x750038290a1d,0x8100432a0b1d,0x8b00482a0b1e,0x8f004b2b0b1e,0x9c00512c0b1f,0xa300582c0c1f,0xa7005a2d0c1f,0xab005d2e0c1f,0xae005f2f0c1f,0xb400662f0d1f,0xb80068300d1f,0xbb006a310d1f,0xbf006c320d1f,0xc2006e330d1f,0xba006b330d1e,0xc30074340e1e,0xc60076350e1e,0xc20075360e1d,0xc50077370e1d,0xc90079380e1d,0xc10077380e1c,0xc9007f390f1c,0xc5007f3a0f1b,0xc1007e3b0f1a,0xbd007e3c0f19,0xc100803d0f19,0xbd00833d1018,0xc000853e1018,0xb900833e1017,0xbc00853f1017,0xb500833f1016,0xae00803f1015,0xb20083401015,0xab0080401014]
  | 4 => #[0xa90083411113,0xa20080411112,0x9f007f421111,0x98007b421110,0x91007842110f,0x8a007442110e,0x82006f42110d,0x7b006b42110c,0x7d006d42120c,0x75006842120b,0x6e006242120a,0x67005d421209,0x5f0057421208,0x580052421207,0x50004c421206,0x4a0046421305,0x3a0038411304,0x320031411303,0x2a002a411302,0x10000f401301,0x401300,0x3f1300,0x3e1300,0x3e1401,0x3d1402,0x3d1403,0x3c1403,0x3c1404,0x3b1405,0x3a1406,0x391407,0x381408,0x381409,0x37150a,0x36150a,0x35150b,0x4000035150c,0x34150c,0x33150d,0xb000332150e,0x2f002132150f,0x1f001231150f,0x2b001c301510,0x3a00292f1611,0x4300302e1612,0x3900262d1612,0x43002e2c1613,0x55003c2c1614,0x4c00352b1614,0x55003b2a1615,0x5e0041291616,0x660047281617,0x5f0041271617,0x720051271718,0x6c004b261718,0x7a0056261719,0x740051251719,0x7c005624171a,0x84005b23171b,0x91006423171c,0x8c006022171c,0x99006922171d,0x94006521171d,0x98006921181d]
  | 5 => #[0xa4007121181e,0xa0006e20181e,0xac007620181f,0xb0007a20191f,0xa4007220191e,0xac007a211a1e,0xa00071211a1d,0xa40075221a1d,0x97006d221a1c,0x9c0070231a1c,0x8f0067231a1b,0x94006c241a1b,0x870062241a1a,0x8c0067251a1a,0x840061261a19,0x890066271a19,0x850064281b18,0x7d005f291b17,0x8200642a1b17,0x7500592a1b16,0x6d00542b1b15,0x7300592c1b15,0x65004e2c1b14,0x6b00542d1b14,0x63004e2e1b13,0x5b00482f1b12,0x530042301b11,0x5b0049311b11,0x530044321b10,0x430035321b0f,0x4c003e331b0f,0x440038341b0e,0x340029341c0d,0x2a0021351c0c,0x37002e361c0c,0x300027371c0b,0x11000b371c0a,0x280021381c0a,0x20001a391c09,0x391c08,0x3a1c07,0x3a1c06,0x3b1c06,0x3c1c05,0x3c1c04,0x3d1c03,0x3e1c02,0x3e1c01,0x3f1c00,0x401c00,0x110011401c01,0x1e001d401c02,0x290028401c03,0x350034411d03,0x3e003c411d04,0x470044411d05,0x50004c411d06,0x590054411d07,0x62005c411d08,0x6a0064411d09,0x73006b411d0a,0x7c0072411d0b,0x840079411d0c,0x8c007f411d0d]
  | 6 => #[0x910082401d0e,0x9a0089401d0f,0xa2008f401d10,0xa600923f1d11,0xaf00983f1d12,0xb4009a3e1d13,0xbc00a03e1d14,0xb8009c3d1d14,0xc100a23d1d15,0xc600a53c1d16,0xcf00aa3c1d17,0xcb00a73b1d17,0xd400ad3b1d18,0xd100aa3a1d18,0xda00af3a1d19,0xd700ac391d19,0xd300aa381d19,0xdc00af381d1a,0xdb00af371e1a,0xe400b5371e1b,0xe100b2361e1b,0xea00b7361e1c,0xe700b5351e1c,0xee00b8341e1d,0xeb00b5331e1d,0xe800b3321e1d,0xf100b8321e1e,0xee00b6311e1e,0xeb00b3301e1e,0xe800b12f1e1e,0xf200b62f1e1f,0xef00b42e1e1f,0xec00b12d1e1f,0xe900af2c1e1f,0xe600ac2b1e1f,0xe300aa2a1e1f,0xe000a7291e1f,0xdc00a5281e1f,0xd2009e281e1e,0xce009b271e1e,0xc30094271e1d,0xb8008d271e1c,0xad0085271e1b,0xa1007c271e1a,0x950073271e19,0x8d006e281e18,0x800063281e17,0x850068291e17,0x77005d291e16,0x680051291e15,0x6f00572a1e15,0x5f004a2a1e14,0x6600502b1e14,0x5600422b1e13,0x4b003a2c1e12,0x4100312d1e11,0x4a003a2e1e11,0x3500272e1e10,0x27001b2f1e0f,0x350029301e0f,0x120009301e0e,0x311e0d,0x321e0c,0x321d0c]
  | 7 => #[0x331d0b,0x341d0a,0x351d0a,0x351d09,0x361d08,0x371d07,0x381d06,0x391d05,0x3a1d04,0x3b1d03,0x3c1d03,0x3c1d02,0x3d1d01,0x3e1d00,0x3f1d00,0x401d00,0x240024411d01,0x370036421d02,0x3e003d421d03,0x460045431d03,0x530051441d04,0x5a0058441d05,0x670063451d06,0x6c0068461d06,0x73006e461d07,0x7e0078471d08,0x890081481d09,0x8f0087481d0a,0x93008a491d0a,0x9d00934a1d0b,0xa400984a1d0c,0xa7009b4b1d0c,0xae009f4b1d0d,0xb700a64c1c0e,0xbe00aa4c1c0f,0xc000ad4d1c0f,0xc700b14d1c10,0xd000b74e1c11,0xd700bb4e1c12,0xda00bd4f1c12,0xe000c14f1c13,0xe700c54f1c14,0xea00c6501c14,0xf100ca501c15,0xf700cd501c16,0x10100d1511c17,0x10800d4511c18,0x10f00d7511c19,0x11600d9511c1a,0x11d00db511c1b,0x11b00d7511b1b,0x12200d9511b1c,0x12900db511b1d,0x12800da501b1d,0x12f00dc501b1e,0x12d00db4f1b1e,0x12b00da4e1b1e,0x13300db4e1b1f,0x13100db4d1b1f,0x12d00d54c1a1f,0x12b00d44b1a1f,0x12900d34a1a1f,0x12700d2491a1f,0x12500d1481a1f]
  | 8 => #[0x12300d0471a1f,0x11c00ce471a1e,0x11a00cd461a1e,0x11800cc451a1e,0x11500c845191e,0x10c00c444191d,0x10a00c343191d,0x10000bf42191c,0xfe00bd41191c,0xf600ba41191b,0xf400b940191b,0xec00b540191a,0xe900b33f191a,0xe100b03f1919,0xde00ad3e1919,0xd400a63e1818,0xd100a33d1818,0xc9009f3d1817,0xbd00983c1816,0xb500933c1815,0xac008d3c1814,0xa8008a3b1814,0xa000843b1813,0x97007e3b1812,0x8c00763b1711,0x7e006a3a1710,0x7400633a170f,0x6a005b3a170e,0x5f00523a170d,0x5400483a170c,0x5000463b170b,0x44003b3b170a,0x35002e3b1709,0x23001e3b1708,0x3b1607,0x3c1606,0x3c1605,0x3d1604,0x3d1603,0x3e1602,0x3e1601,0x4b0048431504,0x6a0064451507,0x74006d461408,0x7b0071461409,0x89007d48140a,0x8f008148140b,0x99008849140c,0xa3008f4a140d,0xac00954b140e,0xb5009b4c140f,0xbd009d4d1310,0xc500a14e1311,0xce00a54f1312,0xd600a8501313,0xde00aa511314,0xe700ac521315,0xe900ad531315,0xed00a7531216,0xf500a8541217,0xfd00a9551218,0x10600ad571219,0x10c00b158111a,0x11300b559111b]
  | 9 => #[0x11a00b85a111c,0x12500bc5b0f1f,0x12100bc5b0e1f,0x11900b5590e1e,0x11400b5590e1d,0x11200b1580e1d,0x10e00b1580d1d,0x10c00ad570d1d,0x10500a9560d1c,0xfe00a5550d1b,0xf700a1540d1a,0xed009d530c19,0xeb0099520c19,0xe30095510c18,0xdc0090500c17,0xda008c4f0c17,0xd2008c4f0b16,0xca00874e0b15,0xc300824d0b14,0xc0007d4c0b14,0xbb007d4c0b13,0xb300784b0b12,0xab00724a0b11,0xa6006c490a11,0xa0006c490a10,0x980066480a0f,0x8f0065470a0e,0x8a0065470a0d,0x810062460a0c,0x7d0060450a0c,0x77005e450a0b,0x6c005544090a,0x660054440909,0x5b004d430908,0x490041420906,0x3b0035410905,0x34002f410804,0x20001e400803,0x3f0701,0x3e0704,0x3e0705,0x15000e3e0706,0x1000093e0606,0x2000163e0607,0x19000e3d0608,0x3500253e0609,0x3d002a3e060a,0x45002e3e060b,0x4d00313e060c,0x48002b3e050c,0x4f002d3e050d,0x56002f3e050e,0x5c00303e050f,0x6300333f050f,0x6800343f0510,0x6e00343f0511,0x68002b3f0411,0x72002c400412,0x76002c400413,0x7f002c410414,0x860033420415,0x8a0033420416,0x87003e430317,0x8d0048440318]
  | 10 => #[0x920050450319,0x830058460219,0x85005846021a,0x87005f47021a,0x88005f47021b,0x89006648021b,0x8a006648021c,0x8c006c49021c,0x8d00724a021d,0x7800784b011d,0x7d007d4c011e,0x8200824d011e,0x8700874e011e,0x9d009d53001f,0xa100a154001f,0xa500a555001e,0xa500a555001d,0xa900a956001d,0xa900a956001c,0xa500a555001c,0xa900a956001b,0xa500a555001b,0xa500a555001a,0xa500a5550019,0xa100a1540018,0xa100a1540017,0x9d009d530017,0x9d009d530016,0x9d009d530115,0x990099520114,0x950095510113,0x950095510112,0x900090500111,0x8c008c4f0211,0x8800874e020f,0x8500824d020e,0x34070b,0x33070c,0x32070d,0x31070e,0x31070f,0x300710,0x2f0711,0x2f0811,0x2e0812,0x2e0813,0x2d0814,0x2d0815,0x1000022d0915,0x1e00082c0916,0x3500142c0917,0x45001e2c0918,0x5300262c0919,0x5b002d2c0a19,0x6700342c0a1a,0x7100392c0a1b,0x7b003e2c0a1c,0x8900452d0a1d,0x90004c2d0b1d,0x9800502d0b1e,0x9c00532e0b1e,0xa000552f0b1e,0xa800582f0b1f,0xb20061300c1f]
  | 11 => #[0xb60063310c1f,0xb90065320c1f,0xc5006f340d1f,0xc90071350d1f,0xcc0073360d1f,0xcf0074370d1f,0xc80073370d1e,0xd0007b380e1e,0xd3007c390e1e,0xcf007c3a0e1d,0xd2007e3b0e1d,0xd5007f3c0e1d,0xce007e3c0e1c,0xd500863d0f1c,0xd200863e0f1b,0xce00863f0f1a,0xc700843f0f19,0xca0086400f19,0xc9008b411018,0xc30089411017,0xc5008b421017,0xbf0089421016,0xb80087421015,0xbb0089431015,0xb40086431014,0xaf0088431113,0xa90085431112,0xac0087441112,0xa50084441111,0x9e0081441110,0x98007e44110f,0x91007a44110e,0x8a007644110d,0x83007244110c,0x85007444120c,0x7e007044120b,0x77006b44120a,0x6c0062431209,0x65005d431208,0x5e0057431207,0x570052431206,0x420040421304,0x3c003a421303,0x3b1404,0x3a1405,0x391406,0x381407,0x371408,0x371409,0x35150a,0x34150b,0x33150c,0x32150d,0x31150e,0x30150f,0x18000b2f1510,0x2d001d2e1611,0x1c000e2d1611,0x2c001a2c1612,0x3800242b1613,0x43002d2a1614,0x4d0034291615,0x56003b281616,0xa80079231a1d]
  | 12 => #[0xa00074241a1c,0x990070251a1b,0x91006b261a1a,0x96006f271a1a,0x8e006a281a19,0x93006f291a19,0x8a0069291b18,0x8e006d2a1b18,0x8700682b1b17,0x8000642c1b16,0x78005e2d1b15,0x7100592e1b14,0x77005f2f1b14,0x70005a301b13,0x62004f301b12,0x690055311b12,0x620050321b11,0x680056331b11,0x5b004b331b10,0x540046341b0f,0x5c004d351b0f,0x4d0040351b0e,0x49003d361c0d,0x420038371c0c,0x3c0033381c0b,0x36002e391c0a,0x30002a3a1c09,0x1800133a1c08,0x10000d3b1c07,0xa00073c1c06,0x3d1c04,0x3e1c03,0x2a0029401d03,0x350033401d04,0x3f003d401d05,0x490046401d06,0x53004e401d07,0x5c0057401d08,0x65005f401d09,0x6e0066401d0a,0x7200683f1d0b,0x7b00703f1d0c,0x8400773f1d0d,0x8800793e1d0e,0x9100803e1d0f,0x9500833d1d10,0x9e008a3d1d11,0xa3008d3c1d12,0xac00933c1d13,0xb100963b1d14,0xb600993a1d15,0xb30095391d15,0xbc009b391d16,0xc500a1391d17,0xc1009e381d17,0xc700a1371d18,0xcd00a4361d19,0xc900a1351d19,0xcf00a4341d1a,0xd200a7341e1a,0xd800aa331e1b,0xde00ad321e1c,0xdb00ab311e1c,0xe100ae301e1d]
  | 13 => #[0xde00ab2f1e1d,0xe500ae2e1e1e,0xe200ac2d1e1e,0xdf00a92c1e1e,0xd900a2271e1f,0xd6009f261e1f,0xd2009c251e1f,0xc70095251e1e,0xc40092241e1e,0xb8008b241e1d,0xad0083241e1c,0xb10086251e1c,0xa5007e251e1b,0x980074251e1a,0x8b006a251e19,0x90006f261e19,0x830064261e18,0x880069271e18,0x7a005e271e17,0x710058281e16,0x85007d471d09,0x9a008f491d0b,0xab009d4a1d0d,0xb400a34b1c0e,0xbb00a74b1c0f,0xc400ae4c1c10,0xcb00b34c1c11,0xce00b54d1c11,0xd500b94d1c12,0xde00bf4e1c13,0xe500c34e1c14,0xec00c64e1c15,0xee00c84f1c15,0xf500cb4f1c16,0xfc00ce4f1c17,0x10300d14f1c18,0x10b00d44f1c19,0x11200d64f1c1a,0x11900d94f1c1b,0x11500d44e1b1b,0x11c00d64e1b1c,0x12400d84e1b1d,0x12200d74d1b1d,0x12900d94d1b1e,0x12700d84c1b1e,0x12600d74b1b1e,0x12d00d94b1b1f,0x12b00d84a1b1f,0x12900d7491b1f,0x12100cf461a1f,0x11f00ce451a1f,0x11d00cd441a1f,0x11c00cc431a1f,0x11400c9431a1e,0x11200c8421a1e,0x11000c7411a1e,0x10d00c341191e,0x10300bf40191d,0x10100bd3f191d,0xf900ba3f191c,0xf600b83e191c,0xf300b63d191c,0xeb00b23d191b,0xe000ac3c191a]
  | 14 => #[0xd800a83c1919,0xd500a63b1919,0xca009e3b1818,0xc7009b3a1818,0xbe00963a1817,0xb2008e391816,0xa90089391815,0xa00083391814,0x97007c391813,0x890071381812,0x7d0068381711,0x730060381710,0x68005738170f,0x5d004e38170e,0x58004b39170d,0x4c004039170c,0x3e003439170b,0x2c002439170a,0x3900313a170a,0x2700213a1709,0x3a1708,0x3a1607,0x3b1606,0x3c1604,0x3c1603,0x3d1602,0x3e1600,0x240024411501,0x63005f451506,0x7f0075471409,0x9c008c4a140c,0x10a00a956121a,0x10f00ad57111b,0x11700b158111c,0x11c00b158111d,0x11e00b559111d,0x12400b559111e,0x12000b559101e,0x12600b559101f,0x12200b5590f1f,0x12000b1580f1f,0x11f00ad570f1f,0x11a00ad570e1f,0x11900a9560e1f,0x11300a9560e1e,0x11200a5550e1e,0x11000a1540e1e,0x10a00a1540e1d,0x109009d530e1d,0x105009d530d1d,0x1030099520d1d,0xfd0099520d1c,0xfc0095510d1c,0xf40090500d1b,0xed008c4f0d1a,0xe200874e0c19,0xe000824d0c19,0xd8007d4c0c18,0xd000784b0c17,0xc500724a0b16,0xc000724a0b15,0xbd006f490b15,0xb8006f490b14,0xb5006f480b14]
  | 15 => #[0xb0006f480b13,0xa7006e470b12,0xa4006d460b12,0x9f006c460b11,0x9c0065460a11,0x930064450a10,0x8e0063450a0f,0x8a0061440a0f,0x840060440a0e,0x7a005c430a0d,0x74005a430a0c,0x6a0054420a0b,0x62004e42090a,0x560046410909,0x4f0042410908,0x49003e410907,0x42003a410906,0x3a0032400906,0x32002c400905,0x290025400804,0x3f0702,0x3f0703,0x11000d3f0704,0x1f00193f0705,0x2900213f0706,0x27001e3f0606,0x3000253f0607,0x38002a3f0608,0x40002e3f0609,0x4700313f060a,0x4e00343f060b,0x5400363f060c,0x58003340050c,0x5e003440050d,0x63003540050e,0x69003540050f,0x6d003641050f,0x720036410510,0x770036410511,0x760033420411,0x7a0033420412,0x82003e430413,0x86003e430414,0x890048440414,0x8d0048440415,0x900050450415,0x930050450416,0x8f0058460317,0x94005f470318,0x990066480319,0x89006c490219,0x8a006c49021a,0x8b00724a021a,0x8c00724a021b,0x8d00784b021b,0x8e00784b021c,0x8f007d4c021c,0x8f00824d021d,0x8200824d011d,0x8700874e011d,0x8c008c4f011e,0x90009050011e,0x95009551011e,0xa500a555001f]
  | 16 => #[0xa900a956001f,0xa900a956001e,0xa100a1540019,0x83007d4c020f,0x7d00784b020d,0x7800724a020c,0x72006c49020b,0x70006648030a,0x69005f470309,0x5d0058460307,0x550050450306,0x4d0048440405,0x42003e430404,0x260024410402,0x360609,0x32070e,0x310710,0x300711,0x300811,0x300812,0x2f0812,0x2f0813,0x2f0814,0x1400042e0815,0x27000d2e0915,0x3a00192e0916,0x4900222e0917,0x5600292e0918,0x61002f2e0919,0x6800372e0a19,0x72003c2e0a1a,0x7c00412e0a1b,0x8100442f0a1b,0x8a00482f0a1c,0x96004d300a1d,0x9c0055300b1d,0xa00057310b1d,0xa8005a310b1e,0xac005c320b1e,0xb0005e330b1e,0xb70060330b1f,0xbd0067330c1f,0xc00068340c1f,0xc3006a350c1f,0xc7006c360c1f,0xd20076380d1f,0xd50077390d1f,0xd800783a0d1f,0xdb00793b0d1f,0xd400783b0d1e,0xdc00803c0e1e,0xdf00823d0e1e,0xdb00823e0e1d,0xde00833f0e1d,0xdb0083400e1c,0xde008a400f1c,0xe1008b410f1c,0xda008a410f1b,0xdd008b420f1b,0xd6008a420f1a,0xd2008a430f19,0xd1008f441018,0xca008e441017,0xcd008f451017]
  | 17 => #[0xc7008e451016,0xc0008c451015,0xba008a451014,0xb8008e461113,0xb2008c461112,0xab0089461111,0xa50086461110,0x9e008346110f,0x98008046110e,0x8e007945110d,0x87007645110c,0x89007845120c,0x82007345120b,0x7b006f45120a,0x700066441209,0x6a0061441208,0x63005c441207,0x50004d431305,0x3d1401,0x3c1402,0x3b1403,0x3a1404,0x391405,0x381406,0x371407,0x361408,0x351409,0x34150a,0x33150b,0x32150c,0x31150d,0x30150e,0x2f150f,0x2e1510,0xa8007621191e,0xb0007d221a1e,0xac007c241a1d,0xa50078251a1c,0xa9007c261a1c,0x9d0074261a1b,0xa10077271a1b,0x9a0073281a1a,0x9700732a1a19,0x9300712b1b18,0x9800762c1b18,0x8c006d2c1b17,0x9100712d1b17,0x8a006d2e1b16,0x8300682f1b15,0x7c0064301b14,0x820069311b14,0x76005f311b13,0x6f005b321b12,0x750060331b12,0x6f005c341b11,0x690058351b10,0x630053361b0f,0x5d004f371b0e,0x510046371c0d,0x4b0041381c0c,0x540049391c0c,0x46003d391c0b,0x4100393a1c0a,0x3c00363b1c09]
  | 18 => #[0x2b00263b1c08,0x2700233c1c07,0x2500223d1c06,0x700053d1c05,0x3f1c01,0x3f1c02,0x1500143f1c03,0x1500143f1d03,0x2600253f1d04,0x3400313f1d05,0x3400313e1d06,0x41003d3e1d07,0x4d00473e1d08,0x5000493d1d09,0x5b00533d1d0a,0x5f00563c1d0b,0x6a005f3c1d0c,0x6300593b1d0c,0x6e00623b1d0d,0x78006b3b1d0e,0x7d006e3a1d0f,0x820071391d10,0x8c0079391d11,0x880075381d11,0x8d0078371d12,0x93007c361d13,0x9d0083361d14,0x99007f351d14,0x9f0083341d15,0xa50087331d16,0xaf008e331d17,0xab008a321d17,0xb1008e311d18,0xb80092301d19,0xb4008e2f1d19,0xba00922e1d1a,0xb900922d1e1a,0xc300992d1e1b,0xc000962c1e1b,0xc700992b1e1c,0xc300962a1e1c,0xcb009a291e1d,0xc70097281e1d,0xcb0098261e1e,0xcf009a241e1f,0xcc0097231e1f,0xc80094221e1f,0xc40091211e1f,0xc1008e201e1f,0xb50085201e1e,0xb90089211e1e,0xad0080211e1d,0xb10084221e1d,0xa4007b221e1c,0xa8007f231e1c,0x9c0076231e1b,0x940070241e1a,0x2c002b411d02,0x4d004b431d04,0x540052431d05,0x62005e441d06,0x6e0069451d07,0x75006f451d08,0x810079461d09]
  | 19 => #[0x88007f461d0a,0x8c0083471d0a,0x930089471d0b,0x9a008e471d0c,0x9e0091481d0c,0xa50097481d0d,0xab009a481c0e,0xb500a2491c0f,0xbc00a7491c10,0xc300ab491c11,0xcd00b24a1c12,0xd400b64a1c13,0xdb00bb4a1c14,0xe300be4a1c15,0xea00c24a1c16,0xf100c64a1c17,0xf900c94a1c18,0xfe00cb491c19,0x10600ce491c1a,0x10b00d0481c1b,0x10900cc481b1b,0x11100cf481b1c,0x10f00cd471b1c,0x11600d0471b1d,0x11400cf461b1d,0x11a00d0451b1e,0x11800cf441b1e,0x11600cd431b1e,0x11e00d0431b1f,0x11c00cf421b1f,0x11a00ce411b1f,0x11800c9411a1f,0x11600c8401a1f,0x11300c73f1a1f,0x11100c53e1a1f,0x10e00c33d1a1f,0x10b00c23c1a1f,0x10900c03b1a1f,0x10000bd3b1a1e,0xfe00bb3a1a1e,0xfb00b9391a1e,0xf800b539191e,0xed00af38191d,0xea00ad37191d,0xe200a937191c,0xde00a636191c,0xd600a236191b,0xd2009f35191b,0xca009a35191a,0xc00095351919,0xbd0092341919,0xb10089341818,0xa80083341817,0x9a0079331816,0x900072331815,0x85006a331814,0x7a0062331813,0x6e0059331812,0x74005e341812,0x660052341711,0x590048341710,0x4b003c34170f,0x53004335170f,0x45003735170e]
  | 20 => #[0x33002735170d,0x17000e35170c,0x2b002136170c,0x36170b,0x37170a,0x381709,0x381708,0x391607,0x391606,0x3a1606,0x3a1605,0x3b1604,0x3b1603,0x3d1601,0x5d0057441206,0x6e0066451208,0x75006b451209,0x80007346120a,0x84007747120a,0x8a007b47120b,0x94008248120c,0x92008048110c,0x9c008649110d,0xa5008b4a110e,0xab008d4a110f,0xae00904b110f,0xb700944c1110,0xbd00964c1111,0xbf00974d1111,0xc8009a4e1112,0xd0009d4f1113,0xd60098501014,0xde0099511015,0xe60099521016,0xee009d531017,0xf600a1541018,0xfa00a5550f19,0xfc00a9560f19,0x10400ad570f1a,0x10b00b1580f1b,0x11200b5590f1c,0x10f00b5590e1c,0x11700bc5b0e1d,0x11e00bf5c0e1e,0x11a00bf5c0d1e,0x11e00bf5c0d1f,0x12000c25d0d1f,0x11b00c25d0c1f,0x11a00bf5c0c1f,0x11400bf5c0b1f,0x10e00bc5b0b1e,0x10d00b85a0b1e,0x10800b85a0b1d,0x10700b5590b1d,0x10100b5590a1d,0xfc00b1580a1c,0xfa00ad570a1c,0xf600ad570a1b,0xf400a9560a1b,0xef00a9560a1a,0xed00a5550a1a,0xe900a5550a19,0xe200a1540919,0xdc009d530918]
  | 21 => #[0xda0099520918,0xd60099520917,0xd40095510917,0xcf0095510916,0xc80090500915,0xc2008c4f0815,0xbe008c4f0814,0xbb00874e0814,0xb700874e0813,0xb000824d0812,0xad007d4c0812,0xa9007d4c0811,0xa300784b0711,0x9b00724a0710,0x9700724a070f,0x94006c49070f,0x8c006648070e,0x87006648070d,0x7f005f47070c,0x76005846070b,0x6f005846060a,0x6b005045060a,0x660050450609,0x5c0048440608,0x52003f430607,0x4d003e430606,0x400037420605,0x3a0033420504,0x2b0027410503,0x150013400502,0xc000b400501,0x400500,0x3e0401,0x3e0402,0x3e0403,0x3d0403,0x3d0404,0x3d0405,0x3d0406,0x3d0306,0x3c0307,0x3c0308,0x3c0309,0x3c030a,0x3c020b,0x1300033c020c,0x2000083c020d,0x2a000b3c020e,0x32000e3c020f,0x3c00123d020f,0x4200133d0210,0x4700133d0211,0x3400093d0111,0x3900093d0112,0x41000a3e0112,0x44000a3e0113,0x47000b3e0114,0x50000b3f0115,0x3f0016,0x400017,0x240024410018,0x240024410019,0x330033420019,0x3e003e43001a]
  | 22 => #[0x48004844001b,0x50005045001c,0x58005846001c,0x58005846001d,0x5f005f47001d,0x66006648001d,0x6c006c49001e,0x7200724a001e,0x7800784b001e,0x99009952011e,0x9d009d53011e,0x9d009d53011d,0x9d009d53021d,0x9d009d53021c,0xa100a154021c,0xa100a154021b,0x9d009d53021b,0x9d009d53021a,0x9d009d530219,0xac009d530319,0xac009d530318,0xa90099520317,0xb40099520416,0xb20099520415,0xb00095510415,0xad0095510414,0xa90090500413,0xa60090500412,0xa3008c4f0412,0xa1008c4f0411,0xa300874e0511,0xa000874e0510,0x9a00824d050f,0x93007d4c050e,0x90007d4c050d,0x8900784b050c,0x8c00784b060c,0x8400724a060b,0x7c006c49060a,0x740066480609,0x6c005f470608,0x68005f470607,0x5f0058460606,0x5a0050450706,0x560050450705,0x4b0048440704,0x40003e430703,0x370034420703,0x330033420702,0x240024410701,0x400700,0x3e0800,0x3d0801,0x3c0802,0x3c0803,0x3b0803,0x3a0804,0x390905,0x380906,0x370907,0x360908,0x350909,0x35090a,0x34090a]
  | 23 => #[0x330a0b,0x320a0c,0x310a0d,0x300a0e,0x300a0f,0x2f0a0f,0x2f0a10,0x2e0a11,0x2e0b11,0x2d0b12,0x2c0b13,0x2c0b14,0x2b0b14,0x2b0b15,0x1700052a0b16,0x3e001d2a0c17,0x4e00282a0c18,0x54002b290c19,0x68003a290d1a,0x740041290d1b,0x7f0048290d1c,0x89004d290d1d,0x8e00512a0d1d,0x9400572a0e1d,0x9d005b2a0e1e,0xa1005e2b0e1e,0xae00652c0e1f,0xb3006b2c0f1f,0xb7006e2d0f1f,0xbb00702e0f1f,0xbe00722f0f1f,0xc20074300f1f,0xca007c31101f,0xcd007e32101f,0xd0008033101f,0xc8007e33101e,0xcc008034101e,0xcf008235101e,0xd3008735111e,0xce008736111d,0xd1008937111d,0xd4008b38111d,0xcd008838111c,0xd0008a39111c,0xcc00893a111b,0xc800893b111a,0xcb008e3b121a,0xc6008d3c1219,0xca008f3d1219,0xc2008d3d1218,0xc6008f3e1218,0xbe008c3e1217,0xc2008e3f1217,0xbb008c3f1216,0xb5008c3f1315,0xb9008f401315,0xb2008b401314,0xad008a411313,0xa60086411312,0xa20085421311,0x9b0081421310,0x95007f42140f,0x8e007a42140e,0x86007542140d]
  | 24 => #[0x7f007042140c,0x78006b42140b,0x70006542140a,0x680060421409,0x61005a421408,0x5a0054421507,0x52004e421506,0x4b0047421505,0x3b0039411504,0x3b1605,0x36170a,0x35170b,0x34170c,0x33170d,0x1c001132170e,0x37002932170f,0x29001c31170f,0x340025301710,0x3e002c2f1711,0x4b00372e1812,0x41002e2d1812,0x4b00362c1813,0x5c00442c1814,0x54003d2b1814,0x5d00432a1815,0x650049291816,0x6d004f281817,0x670049271817,0x760055271818,0x70004f261818,0x81005e261919,0x7c0059251919,0x84005e24191a,0x8c006423191b,0x99006d23191c,0x94006922191c,0xa0007122191d,0x9c006d21191d,0xa80076201a1e,0xb3007e201a1f,0xb70082201b1f,0xab007a201b1e,0xaf007e211b1e,0xa30075211b1d,0xa70079221b1d,0x9b0070221b1c,0x9f0074231b1c,0x93006b231b1b,0x9a0073241c1b,0x8e0069241c1a,0x92006e251c1a,0x8a0068261c19,0x8f006d271c19,0x870068281c18,0x7f0062291c17,0x8500672a1c17,0x77005c2a1c16,0x6f00572b1c15,0x75005c2c1c15,0x6700512c1c14,0x6e00572d1c14,0x6600512e1c13,0x5e004b2f1c12,0x560045301c11]
  | 25 => #[0x5d004c311c11,0x560046321c10,0x450038321c0f,0x4e0040331c0f,0x47003a341c0e,0x36002c341d0d,0x2c0023351d0c,0x390030361d0c,0x32002a371d0b,0x15000f371d0a,0x2a0023381d0a,0x22001c391d09,0x391d08,0x3a1d07,0x3a1d06,0x3b1d06,0x3c1d05,0x3c1d04,0x3d1d03,0x3e1d02,0x3e1d01,0x110011401d01,0x1e001d401d02,0x85007a411e0c,0x8d0081411e0d,0x920084401e0e,0x9b008a401e0f,0xa30091401e10,0xa800933f1e11,0xb000993f1e12,0xb5009c3e1e13,0xbe00a23e1e14,0xba009f3d1e14,0xc300a43d1e15,0xc800a73c1e16,0xd100ad3c1e17,0xcd00aa3b1e17,0xd600af3b1e18,0xd300ac3a1e18,0xdc00b23a1e19,0xd800af391e19,0xd500ac381e19,0xde00b2381e1a,0x9e0079271d1a,0x920070271d19,0x8a006b281d18,0x7d0060281d17,0x820065291d17,0x74005a291d16,0x66004e291d15,0x6c00542a1d15,0x5c00472a1d14,0x63004d2b1d14,0x53003f2b1d13,0x4900372c1d12,0x3e002e2d1d11,0x4800372e1d11,0x3100242e1d10,0x2200172f1d0f,0x320025301d0f,0x70001301d0e,0x311d0d,0x3c1c03,0x3c1c02]
  | 26 => #[0x3d1c01,0x3e1c00,0x240024411c01,0x360036421c02,0x3e003c421c03,0x460044431c03,0x530051441c04,0x5a0057441c05,0x660063451c06,0x6b0068461c06,0x72006d461c07,0x7d0077471c08,0x880080481c09,0x8f0086481c0a,0x920089491c0a,0x9d00924a1c0b,0xa300974a1c0c,0xa6009a4b1c0c,0xad009e4b1c0d,0xb600a44c1b0e,0xbd00a94c1b0f,0xbf00ab4d1b0f,0xc600af4d1b10,0xcf00b54e1b11,0xd600b94e1b12,0xd900bb4f1b12,0xdf00bf4f1b13,0xe600c24f1b14,0xe800c4501b14,0xef00c7501b15,0xf600ca501b16,0xff00ce511b17,0x10600d1511b18,0x10b00d0511a19,0x11200d2511a1a,0x11900d3511a1b,0x12000d5511a1c,0x12700d6511a1d,0x12500d6501a1d,0x12d00d7501a1e,0x12800d14f191e,0x12700d14e191e,0x12e00d24e191f,0x12c00d14d191f,0x12a00d04c191f,0x12800cf4b191f,0x12600ce4a191f,0x12200c949181f,0x12000c848181f,0x11e00c747181f,0x11700c547181e,0x11500c446181e,0x11300c345181e,0x10900c044181d,0x10500ba43171d,0xfb00b642171c,0xf900b541171c,0xf100b241171b,0xef00b140171b,0xe700ae40171a,0xe400ac3f171a,0xdd00a93f1719,0xda00a63e1719,0xd200a33e1718]
  | 27 => #[0xcf00a03d1718,0xc400993d1617,0xb900913c1616,0xb1008d3c1615,0xa900883c1614,0xa500843b1614,0x9c007f3b1613,0x9300793b1612,0x8b00733b1611,0x7a00653a1510,0x71005e3a150f,0x6700563a150e,0x5c004e3a150d,0x5100443a150c,0x4d00423b150b,0x4100383b150a,0x3000293b1409,0x1d00173b1408,0x3b1407,0x3c1406,0x3c1405,0x3d1404,0x3e1402,0x4a0047431304,0x680061451207,0x73006b461208,0x79006f461209,0x87007a48120a,0x8d007e48120b,0x97008549120c,0x96008349110c,0x9f00884a110d,0xa8008e4b110e,0xb100924c110f,0xba00964d1110,0xc200994e1111,0xca009c4f1112,0xd3009e501113,0xd90099511014,0xe10099521015,0xe3009d531015,0xe8009d531016,0xf000a1541017,0xf800a5551018,0xff00ad570f19,0x10600b1580f1a,0x10d00b5590f1b,0x11400b85a0f1c,0x11000b85a0e1c,0x11800bc5b0c1f,0x11300bc5b0b1f,0x10b00b5590b1e,0x10500b1580b1d,0xfe00ad570a1d,0xf800a9560a1c,0xf200a5550a1b,0xeb00a1540a1a,0xe5009d530a19,0xde0099520919,0xd80095510918,0xd10090500917,0xcf008c4f0917,0xca008c4f0916,0xc300874e0915]
  | 28 => #[0xc000874e0815,0xb900824d0814,0xb6007d4c0814,0xb2007d4c0813,0xaa00784b0812,0xa300724a0811,0x9c006c490711,0x98006c490710,0x90006648070f,0x88005f47070e,0x83005f47070d,0x7b005846070c,0x77005045070c,0x72005045070b,0x66004844060a,0x610048440609,0x57003f430608,0x460039420606,0x380030410605,0x31002a410504,0x1d001a400503,0x3f0401,0x3e0404,0x3e0405,0x3e0406,0x3e0306,0xd00043e0307,0x3d0308,0x2600133e0309,0x2f00173e030a,0x2e00103e020b,0x3400123e020c,0x3a00133e020d,0x4000143e020e,0x4500143e020f,0x4d00163f020f,0x5100163f0210,0x5500163f0211,0x45000b3f0111,0x4e000b400112,0x50000b400113,0x560024410114,0x5b0033420115,0x330033420016,0x3e003e430017,0x480048440018,0x500050450019,0x580058460019,0x58005846001a,0x5f005f47001a,0x5f005f47001b,0x66006648001b,0x66006648001c,0x6c006c49001c,0x7200724a001d,0x7800784b001d,0x7d007d4c001e,0x8200824d001e,0x8700874e001e,0xa500a555011e,0xa500a555011d,0xa900a956011d,0xa900a956021d,0xa900a956021c]
  | 29 => #[0xa500a555021c,0xa900a956021b,0xa500a555021b,0xa500a555021a,0xa500a5550219,0xaf00a5550319,0xad00a1540318,0xac00a1540317,0xab009d530317,0xb6009d530416,0xb4009d530415,0xb00099520414,0xab0095510413,0xa90095510412,0xa40090500411,0xa6008c4f0511,0x9d00874e050f,0x9600824d050e,0x340a0b,0x330a0c,0x320a0d,0x310a0e,0x310a0f,0x300a10,0x2f0a11,0x2f0b11,0x2e0b12,0x2e0b13,0x1200042d0b14,0x3000152d0b15,0x3800192c0b16,0x50002b2c0c17,0x5d00342c0c18,0x69003b2c0c19,0x7a00482c0d1a,0x84004d2c0d1b,0x8e00522c0d1c,0x9b005a2d0d1d,0xa100602d0e1d,0xa900642d0e1e,0xad00662e0e1e,0xb100692f0e1e,0xb9006c2f0e1f,0xbd006e300e1f,0xc50076310f1f,0xc80078320f1f,0xcc007a330f1f,0xcf007c340f1f,0xd6008435101f,0xda008636101f,0xdd008737101f,0xd5008537101e,0xd8008738101e,0xdb008939101e,0xdf008f39111e,0xdb008e3a111d,0xde00903b111d,0xe100923c111d,0xd900903c111c,0xdc00913d111c,0xd800913e111b,0xd400913f111a,0xd700963f121a,0xd000943f1219]
  | 30 => #[0xd30096401219,0xcf0095411218,0xc80093411217,0xca0094421217,0xc30092421216,0xbf0093421315,0xc10095431315,0xba0092431314,0xb3008f431313,0xac008b431312,0xaf008e441312,0xa9008a441311,0xa20087441310,0x9c008544140f,0x95008144140e,0x8e007c44140d,0x87007844140c,0x80007344140b,0x79006e44140a,0x6d0064431409,0x66005f431408,0x60005a431507,0x381607,0x371708,0x371709,0x35170a,0x34170b,0x33170c,0x32170d,0x31170e,0x14000a30170f,0x2600182f1710,0x3200222e1711,0x2300142d1711,0x3600242c1812,0x41002d2b1813,0x4c00352a1814,0x55003c291815,0x5e0043281816,0xab007d231b1d,0xa40078241b1c,0x9c0073251b1b,0x9f0077251c1b,0x970072261c1a,0x9c0076271c1a,0x940071281c19,0x990075291c19,0x8c006c291c18,0x9100702a1c18,0x8a006b2b1c17,0x8200662c1c16,0x7b00612d1c15,0x74005c2e1c14,0x7900612f1c14,0x72005c301c13,0x650051301c12,0x6b0057311c12,0x640052321c11,0x6a0058331c11,0x5d004d331c10,0x560048341c0f,0x5e004f351c0f,0x4f0043351c0e,0x4a003f361d0d]
  | 31 => #[0x44003a371d0c,0x3d0035381d0b,0x370030391d0a,0x32002c3a1d09,0x1a00163a1d08,0x13000f3b1d07,0xd000a3c1d06,0x3d1d04,0x3e1d03,0x7c00713f1e0c,0x8500783f1e0d,0x89007b3e1e0e,0x9200823e1e0f,0x9700853d1e10,0xa0008c3d1e11,0xa4008e3c1e12,0xad00953c1e13,0xb300983b1e14,0xb8009b3a1e15,0xb40097391e15,0xbd009e391e16,0xc600a4391e17,0xc300a1381e17,0xc900a4371e18,0xcf00a7361e19,0xcb00a4351e19,0x950071251d1a,0x880067251d19,0x8d006c261d19,0x800061261d18,0x850066271d18,0x77005b271d17,0x6f0055281d16,0x84007d471c09,0x99008e491c0b,0xaa009b4a1c0d,0xb300a24b1b0e,0xba00a64b1b0f,0xc300ad4c1b10,0xca00b14c1b11,0xcd00b34d1b11,0xd400b74d1b12,0xdd00bd4e1b13,0xe400c04e1b14,0xeb00c34e1b15,0xed00c54f1b15,0xf400c84f1b16,0xfb00cb4f1b17,0x10200ce4f1b18,0x10700cd4f1a19,0x10e00cf4f1a1a,0x11500d14f1a1b,0x11300d04e1a1b,0x11a00d24e1a1c,0x12200d44e1a1d,0x12000d34d1a1d,0x12700d44d1a1e,0x12300cf4c191e,0x12100ce4b191e,0x12400ce49191f,0x12300cd48191f,0x12100cc47191f,0x11f00cb46191f,0x11c00c646181f]
  | 32 => #[0x11a00c545181f,0x11800c444181f,0x11600c343181f,0x10f00c143181e,0x10d00c042181e,0x10b00be41181e,0x10100bb40181d,0xfb00b43f171d,0xf400b23f171c,0xf100b03e171c,0xee00ae3d171c,0xe600ab3d171b,0xdb00a53c171a,0xd300a13c1719,0xd0009f3b1719,0xc8009b3b1718,0xc500983a1718,0xba00903a1617,0xae0088391616,0xa50083391615,0x9c007d391614,0x930077391613,0x85006c381612,0x7b0065381611,0x6f005b381510,0x65005338150f,0x59004938150e,0x55004739150d,0x48003c39150c,0x3a003039150b,0x28001f39150a,0x36002d3a150a,0x2000193a1409,0x3a1408,0x3a1407,0x3b1406,0x240024411301,0x62005d451206,0x7d0073471209,0x9900864a110c,0x10200a9560f1a,0x10900ad570f1b,0x11000b1580f1c,0x10d00b1580e1c,0x11500b5590d1e,0x11900b5590d1f,0x11800b1580d1f,0x11300b1580c1f,0x11100ad570c1f,0x10a00a9560b1f,0x10600a9560b1e,0x10400a5550b1e,0x10200a1540b1e,0xfd00a1540b1d,0xfc009d530b1d,0xf50099520a1d,0xf00099520a1c,0xee0095510a1c,0xe80090500a1b,0xe1008c4f0a1a,0xda00874e0a19,0xd500874e0919,0xd300824d0919,0xcc007d4c0918]
  | 33 => #[0xc500784b0917,0xbe00724a0916,0xb900724a0915,0xb2006c490815,0xae006c490814,0xab0066480814,0xa60066480813,0x9e005f470812,0x9b0058460812,0x960058460811,0x930058460711,0x8a0050450710,0x85005045070f,0x82004a44070f,0x7c004a44070e,0x73004943070d,0x6e004943070c,0x63004642070b,0x5b003e42060a,0x50003a410609,0x4a0038410608,0x440036410607,0x3e0033410606,0x35002b400606,0x2e0027400605,0x25001f400504,0x3f0402,0x3f0403,0x3f0404,0x16000f3f0405,0x2100173f0406,0x1d00113f0306,0x2600163f0307,0x2d00193f0308,0x34001c3f0309,0x3b001d3f030a,0x3900153f020b,0x3f00153f020c,0x47001640020c,0x4c001640020d,0x50001640020e,0x54001640020f,0x59002441020f,0x5d0024410210,0x600024410211,0x540033420111,0x560033420112,0x5b003e430113,0x5c003e430114,0x5f0048440114,0x600048440115,0x620050450115,0x500050450016,0x580058460017,0x5f005f470018,0x660066480019,0x6c006c490019,0x6c006c49001a,0x7200724a001a,0x7200724a001b,0x7800784b001b,0x7800784b001c,0x7d007d4c001c,0x8200824d001d]
  | 34 => #[0x8700874e001d,0x8c008c4f001e,0x90009050001e,0x95009551001e,0xa900a956011e,0xae00a1540319,0x97007d4c050f,0x8c00784b050d,0x8800724a060c,0x80006c49060b,0x78006648060a,0x70005f470609,0x630058460607,0x590050450606,0x500048440705,0x44003e430704,0x270026410702,0x360909,0x320a0e,0x310a10,0x300a11,0x300b11,0x120004300b12,0x2f0b12,0x1f000b2f0b13,0x36001a2f0b14,0x3c001e2e0b15,0x4b00282e0b16,0x5f00372e0c17,0x6a003e2e0c18,0x7500442e0c19,0x84004f2e0d1a,0x8e00542e0d1b,0x9200572f0d1b,0x9b005b2f0d1c,0xa80062300d1d,0xac0068300e1d,0xb0006a310e1d,0xb8006d310e1e,0xbc0070320e1e,0xbf0072330e1e,0xc70074330e1f,0xd2007e350f1f,0xd50080360f1f,0xd80081370f1f,0xdb0083380f1f,0xe3008b39101f,0xe5008c3a101f,0xe8008d3b101f,0xe1008c3b101e,0xe4008d3c101e,0xe7008f3d101e,0xeb00953d111e,0xe600953e111d,0xe900963f111d,0xe5009640111c,0xe8009741111c,0xe1009641111b,0xe3009742111b,0xdc009542111a,0xdf009b42121a,0xdb009a431219,0xd6009a441218,0xd00098441217]
  | 35 => #[0xd20099451217,0xcb0097451216,0xc70099451315,0xc00096451314,0xbc0096461313,0xb50093461312,0xaf0090461311,0xa8008c461310,0xa3008b46140f,0x9c008746140e,0x92008045140d,0x8b007b45140c,0x84007745140b,0x7d007245140a,0x720069441409,0x6b0064441408,0x3c1602,0x3a1604,0x391605,0x381606,0x371607,0x361708,0x351709,0x34170a,0x33170b,0x32170c,0x31170d,0x30170e,0x2f170f,0xb00032e1710,0xb30081221b1e,0xaf0080241b1d,0xa8007c251b1c,0xac007f261b1c,0xa00077261b1b,0xa7007e271c1b,0xa0007a281c1a,0x9d00792a1c19,0x9600752b1c18,0x9a00792c1c18,0x8f00702c1c17,0x9300742d1c17,0x8c00702e1c16,0x85006b2f1c15,0x7f0066301c14,0x84006b311c14,0x780062311c13,0x71005d321c12,0x770063331c12,0x71005e341c11,0x6a005a351c10,0x640055361c0f,0x5e0051371c0e,0x530047371d0d,0x4d0043381d0c,0x55004b391d0c,0x47003f391d0b,0x42003b3a1d0a,0x3d00373b1d09,0x2d00283b1d08,0x2900253c1d07,0x2600233d1d06,0xa00083d1d05,0x3f1d01]
  | 36 => #[0x3f1d02,0x64005a3b1e0c,0x6f00633b1e0d,0x7a006c3b1e0e,0x7f006f3a1e0f,0x840073391e10,0x8e007b391e11,0x890076381e11,0x8f007a371e12,0x94007e361e13,0x9f0085361e14,0x9a0081351e14,0xa00085341e15,0xa70089331e16,0xb10090331e17,0xad008d321e17,0xb30091311e18,0xba0094301e19,0xb600912f1e19,0xbd00952e1e1a,0x91006d241d1a,0x2c002b411c02,0x4d004b431c04,0x540051431c05,0x61005d441c06,0x6d0069451c07,0x75006f451c08,0x800079461c09,0x87007e461c0a,0x8b0082471c0a,0x920088471c0b,0x99008d471c0c,0x9d0090481c0c,0xa40095481c0d,0xaa0099481b0e,0xb400a1491b0f,0xbb00a5491b10,0xc200aa491b11,0xcc00b04a1b12,0xd300b44a1b13,0xda00b84a1b14,0xe100bc4a1b15,0xe800c04a1b16,0xf000c34a1b17,0xf700c64a1b18,0xfa00c4491a19,0x10200c7491a1a,0x10700c8481a1b,0x10e00cb481a1c,0x10c00ca471a1c,0x11400cc471a1d,0x11200cb461a1d,0x11300c644191e,0x11100c543191e,0x11900c743191f,0x11700c642191f,0x11500c541191f,0x11300c440191f,0x11000c23f191f,0x10e00c13e191f,0x10900bb3d181f,0x10600b93c181f,0x10300b73b181f,0xfb00b53b181e]
  | 37 => #[0xf800b33a181e,0xf600b139181e,0xea00ab38181d,0xe800a738171d,0xe500a537171d,0xdc00a137171c,0xd9009f36171c,0xd1009b36171b,0xcd009835171b,0xc4009335171a,0xbc008e351719,0xb8008b341719,0xaf0086341718,0xa3007d341617,0x950073331616,0x8b006c331615,0x800064331614,0x75005c331613,0x6a0053331612,0x700059341612,0x64004f341611,0x540042341510,0x46003634150f,0x4f003e35150f,0x3f003135150e,0x2c002035150d,0x24001a36150c,0x36150b,0x3f1100,0x401100,0xf000f401101,0x2a0029411102,0x31002f411003,0x3b0039421003,0x41003f421004,0x4f004b431005,0x550050431006,0x5b0056441006,0x62005a441007,0x6d0064451008,0x730068451009,0x7d006e460f0a,0x810072470f0a,0x860075470f0b,0x90007b480f0c,0x990080490f0d,0xa200854a0f0e,0xa800864a0f0f,0xab00884b0f0f,0xb200864c0e10,0xb700874c0e11,0xba00884d0e11,0xc200894e0e12,0xca008c4f0e13,0xd20090500e14,0xda0095510e15,0xd70095510d15,0xdf0099520d16,0xe6009d530d17,0xed00a1540d18,0xf400a5550d19,0xf600a9560d19,0xfa00ad570c1a,0x10000b1580c1b]
  | 38 => #[0x10700b5590c1c,0x10a00bc5b0b1d,0x11000bf5c0b1e,0x10e00bf5c0a1f,0x11000c25d0a1f,0x10900c25d091f,0x10800bf5c091f,0x10300bc5b091e,0xfc00bc5b081e,0xfa00b85a081e,0xf700b85a081d,0xf500b559081d,0xed00b559071d,0xe900b158071c,0xe700ad57071c,0xe400ad57071b,0xe200a956071b,0xdf00a956071a,0xdd00a555071a,0xda00a5550719,0xd100a1540619,0xcc009d530618,0xca0099520618,0xc60099520617,0xc40095510617,0xc10095510616,0xbb0090500615,0xb3008c4f0515,0xb0008c4f0514,0xad00874e0514,0xaa00874e0513,0xa400824d0512,0xa1007d4c0512,0x9d007d4c0511,0x9500784b0411,0x8f00724a0410,0x8c00724a040f,0x88006c49040f,0x81006648040e,0x7e006648040d,0x76005f47040c,0x6e005846040b,0x67005846030a,0x62005045030a,0x5f0050450309,0x560048440308,0x4c003e430307,0x48003e430306,0x45003e430206,0x3a0033420205,0x360033420204,0x280024410203,0x11000e400202,0xa0009400201,0x400200,0x3f0200,0x3f0100,0x3e0101,0x3e0102,0x3e0103,0x3d0103,0x3d0104,0x3d0105,0x3d0006]
  | 39 => #[0x3c0007,0x3c0008,0x3c0009,0x3c000a,0x3c000b,0x3c000c,0x3c000d,0x3c000e,0x3c000f,0x3d000f,0x3d0010,0x3d0011,0x3d0012,0x3e0012,0x3e0013,0x3e0014,0x3f0015,0x8f00784b021f,0x8f007d4c021f,0x9000824d021f,0x9000874e021f,0x90008c4f021f,0xad008c4f031f,0xae009050031f,0xae009551031f,0xc4009952041f,0xc2009952041e,0xc4009d53041e,0xc2009d53041d,0xd0009d53051d,0xce009d53051c,0xcf00a154051c,0xcd00a154051b,0xcc009d53051b,0xc9009d53051a,0xd2009d53061a,0xcf009d530619,0xc90099520716,0xc50099520715,0xc30095510715,0xbf0095510714,0xb90090500713,0xb50090500712,0xb2008c4f0712,0xae008c4f0711,0xaf00874e0811,0xaa00874e0810,0xa300824d080f,0x9c007d4c080e,0x98007d4c080d,0x9000784b080c,0x9200784b090c,0x8a00724a090b,0x81006c49090a,0x790066480909,0x70005f470908,0x6b005f470907,0x620058460906,0x5d0054450a06,0x580052450a05,0x4d0049440a04,0x41003f430a03,0x390036420a03,0x330033420a02]
  | 40 => #[0x240024410a01,0x400a00,0x3f0a00,0x3f0b00,0x3e0b00,0x3d0b01,0x3c0b02,0x3c0b03,0x3b0b03,0x3a0b04,0x390b05,0x380b06,0x380c06,0x370c07,0x360c08,0x350c09,0x350c0a,0x340c0a,0x330c0b,0x320d0c,0x310d0d,0x300d0e,0x300d0f,0x2f0d0f,0x2f0d10,0x2e0d11,0x2d0e12,0x2c0e13,0x2700112c0e14,0x1000032b0e14,0x3200182b0e15,0x3b001e2a0e16,0x4d002b2a0e17,0x5300312a0f17,0x61003b2a0f18,0x68003e290f19,0x740046290f1a,0x80004d290f1b,0x85005329101b,0x8f005929101c,0x9a005f29101d,0x9e00622a101d,0xa800672a101e,0xac006d2a111e,0xb000702b111e,0xbd00772c111f,0xc000792d111f,0xc4007b2e111f,0xcc00832f121f,0xcf008530121f,0xd2008731121f,0xd5008a32121f,0xd8008c33121f,0xd4008e33131e,0xd7009034131e,0xda009235131e,0xd5009136131d,0xd8009337131d,0xdb009538131d,0xd4009238131c,0xda009939141c,0xd500983a141b,0xd000973b141a,0xcc00963c1419]
  | 41 => #[0xcf00983d1419,0xc800953d1418,0xcb00973e1418,0xc600983e1517,0xc9009a3f1517,0xc100973f1516,0xba00933f1515,0xbd0096401515,0xb60092401514,0xb10090411513,0xaa008c411512,0xa7008d421611,0xa00088421610,0x98008342160f,0x90007e42160e,0x89007942160d,0x81007342160c,0x7a006e42160b,0x72006842160a,0x6b0063421709,0x63005c421708,0x5b0056421707,0x53004f421706,0x4c0049421705,0x3c003a411704,0x330032411703,0x2b002a411702,0x100010401701,0x401700,0x3f1700,0x3e1800,0x3e1801,0x3d1802,0x3d1803,0x3c1803,0x3c1804,0x3b1805,0x3a1806,0x391807,0x381808,0x381809,0x37190a,0x36190a,0x35190b,0x20001735190c,0x34190c,0x17000e33190d,0x26001a32190e,0x3d002f32190f,0x31002431190f,0x3c002c301910,0x4500342f1911,0x4e003b2e1912,0x4500322d1912,0x4e003a2c1913,0x62004b2c1a14,0x5b00442b1a14,0x63004a2a1a15,0x6c0051291a16,0x740056281a17,0x6e0051271a17,0x7c005c271a18,0x770057261a18,0x7f005d251a19]
  | 42 => #[0xba0086201c1f,0xae007e201c1e,0xb20082211c1e,0xa60079211c1d,0xaa007d221c1d,0x9e0074221c1c,0xa20078231c1c,0x96006f231c1b,0x9d0076241d1b,0x87006a2a1d17,0x7a005f2a1d16,0x72005a2b1d15,0x78005f2c1d15,0x6a00542c1d14,0x7000592d1d14,0x6800532e1d13,0x60004d2f1d12,0x580047301d11,0x5f004e311d11,0x580048321d10,0x48003a321d0f,0x500042331d0f,0x49003c341d0e,0x3c1e04,0x3d1e03,0x3e1e02,0x3e1e01,0x3f1e00,0x401e00,0x110011401e01,0x1e001e401e02,0x2a0029401e03,0x350034411e03,0x3e003c411e04,0x470045411e05,0x50004d411e06,0x590055411e07,0x62005d411e08,0x6b0064411e09,0x74006c411e0a,0x7c0073411e0b,0xe300a92b1d1f,0xe000a62a1d1f,0xdd00a4291d1f,0xda00a1281d1f,0xcf009b281d1e,0xcc0098271d1e,0xc10091271d1d,0xb6008a271d1c,0xaa0082271d1b,0x61004a2b1c14,0x50003c2b1c13,0x4500342c1c12,0x3a002b2d1c11,0x4500342e1c11,0x2d00202e1c10,0x1d00122f1c0f,0x2e0022301c0f,0x301c0e,0x311c0d,0x321c0c,0x331c0b,0x341c0a,0x351c0a]
  | 43 => #[0x351c09,0x361c08,0x371c07,0x381c06,0x391c05,0x3a1c04,0x3b1c03,0x3c1b03,0x3c1b02,0x3d1b01,0x3e1b00,0x3f1b00,0x401b00,0x240024411b01,0x360036421b02,0x3d003c421b03,0x450044431b03,0x530051441b04,0x5a0057441b05,0x660062451b06,0x6b0067461b06,0x72006d461b07,0x7d0076471b08,0x870080481b09,0x8e0084481a0a,0x910087491a0a,0x9b00904a1a0b,0xa200944a1a0c,0xa500974b1a0c,0xab009c4b1a0d,0xb500a34c1a0e,0xbc00a74c1a0f,0xbe00a94d1a0f,0xc500ad4d1a10,0xce00b34e1a11,0xd500b74e1a12,0xd700b94f1a12,0xde00bc4f1a13,0xe300bd4f1914,0xe600bf501914,0xec00c1501915,0xf300c4501916,0xfc00c8511917,0x10200ca511918,0x10900cc511919,0x11000cd51191a,0x11700cf51191b,0x11500ca51181b,0x11c00cc51181c,0x12300cd51181d,0x12100cc50181d,0x12800cd50181e,0x12600cc4f181e,0x12100c64e171e,0x12800c74e171f,0x12700c74d171f,0x12500c64c171f,0x12300c54b171f,0x12100c44a171f,0x11f00c449171f,0x11a00bd48161f,0x11800bd47161f,0x11100bb47161e,0x10f00ba46161e]
  | 44 => #[0x10d00b945161e,0x10400b744161d,0x10200b543161d,0xf600ad42151c,0xf300ac41151c,0xec00aa41151b,0xea00a840151b,0xe200a640151a,0xdf00a43f151a,0xd800a13f1519,0xd5009f3e1519,0xc000913d1417,0xb4008b3c1416,0xac00863c1415,0xa400823c1414,0xa0007e3b1414,0x9800793b1413,0x9000743b1412,0x8d00713b1312,0x85006b3b1311,0x7700603a1310,0x6d00593a130f,0x6300523a130e,0x5800493a130d,0x4d00403a130c,0x48003c3b120b,0x3b00323b120a,0x2c00243b1209,0x1700113b1208,0x3b1207,0x3c1206,0x3c1205,0x3d1104,0x3d1103,0x3e1102,0x3e1101,0x490046431004,0x67005f451007,0x720068461008,0x78006c461009,0x850075480f0a,0x8a0078480f0b,0x94007e490f0c,0x9d00834a0f0d,0xa500874b0f0e,0xae008a4c0f0f,0xb500874d0e10,0xbd00884e0e11,0xc5008c4f0e12,0xcd0090500e13,0xd40095510e14,0xdc0099520e15,0xdc009d530d15,0xe1009d530d16,0xe800a1540d17,0xef00a5550d18,0xf800ad570d19,0xfc00b1580c1a,0x10200b5590c1b,0x10900b85a0c1c,0x10600bc5b091f,0x10100b85a091e,0xf800b559081e,0xf300b158081d]
  | 45 => #[0xea00ad57071d,0xe500a956071c,0xe000a555071b,0xdb00a154071a,0xd6009d530719,0xcd0099520619,0xc80095510618,0xc20090500617,0xc0008c4f0617,0xbc008c4f0616,0xb600874e0615,0xb000874e0515,0xaa00824d0514,0xa8007d4c0514,0xa4007d4c0513,0x9e00784b0512,0x9700724a0511,0x8f006c490411,0x8b006c490410,0x85006648040f,0x7d005f47040e,0x7a005f47040d,0x72005846040c,0x6d005045040c,0x69005045040b,0x5d004844030a,0x590048440309,0x4f003e430308,0x400033420306,0x3d0033420206,0x300024410205,0x2c0024410204,0x180012400203,0x3f0101,0x3e0104,0x3e0105,0x3e0006,0x3e0007,0x3d0008,0x3e0009,0x3e000a,0x3e000b,0x3e000c,0x3e000d,0x3e000e,0x3e000f,0x3f000f,0x3f0010,0x3f0011,0x400012,0x400013,0x240024410014,0x330033420015,0x90009050021f,0x95009551021f,0x99009952021f,0xaf009952031f,0xb0009d53031f,0xb000a154031f,0xc600a154041f,0xc600a555041e,0xc500a555041d,0xc600a956041d,0xd500a956051d]
  | 46 => #[0xd300a956051c,0xd100a555051c,0xd100a956051b,0xcf00a555051b,0xcd00a555051a,0xd600a555061a,0xd300a5550619,0xce00a1540618,0xcb00a1540617,0xc9009d530617,0xcb009d530716,0xc7009d530715,0xc10099520714,0xbb0095510713,0xb80095510712,0xb10090500711,0xb2008c4f0811,0xa600874e080f,0x9f00824d080e,0x340c0b,0x330d0c,0x320d0d,0x310d0e,0x310d0f,0x300d10,0x2f0d11,0x2e0e12,0x2c00162e0e13,0x35001c2d0e14,0x4700292d0e15,0x4e002e2c0e16,0x5c00372c0e17,0x62003d2c0f17,0x6e00452c0f18,0x79004c2c0f19,0x8400532c0f1a,0x8e00592c0f1b,0x93005e2c101b,0x9d00642c101c,0xaa006b2d101d,0xb300702d101e,0xbb00782e111e,0xbf007a2f111e,0xc7007e2f111f,0xcb008030111f,0xce008231111f,0xd1008432111f,0xdb008e34121f,0xdf008f35121f,0xe2009136121f,0xe5009337121f,0xe0009637131e,0xe3009838131e,0xe6009939131e,0xe100993a131d,0xe4009b3b131d,0xe7009c3c131d,0xe0009a3c131c,0xe600a13d141c,0xe100a03e141b,0xdd009f3f141a,0xd5009d3f1419,0xd9009f401419,0xd4009e411418]
  | 47 => #[0xcf009f411517,0xd100a1421517,0xca009e421516,0xc3009a421515,0xc5009c431515,0xbe0099431514,0xb70095431513,0xb00091431512,0xb30094441512,0xad0092441611,0xa6008e441610,0x9f008944160f,0x98008544160e,0x90008044160d,0x89007b44160c,0x82007644160b,0x7b007044160a,0x700067431709,0x680061431708,0x61005b431707,0x590055431706,0x440042421704,0x3d003b421703,0x3b1804,0x3a1805,0x391806,0x381807,0x371808,0x371809,0x35190a,0x34190b,0x33190c,0x32190d,0xc000431190e,0x22001530190f,0x2f00212f1910,0x3b002a2e1911,0x2e001e2d1911,0x3a00292c1912,0x4500312b1913,0x53003d2a1a14,0x5c0044291a15,0x65004b281a16,0xae0080231c1d,0xa7007c241c1c,0xa2007a251d1b,0x9a0075261d1a,0x970074281d19,0x9b0078291d19,0x8f006f291d18,0x9400732a1d18,0x8c006e2b1d17,0x8500692c1d16,0x7d00642d1d15,0x76005f2e1d14,0x7b00642f1d14,0x74005f301d13,0x670054301d12,0x6d005a311d12,0x660055321d11,0x6c005b331d11,0x5f004f331d10,0x58004a341d0f,0x5f0051351d0f]
  | 48 => #[0x510045351d0e,0x3d1e04,0x3e1e03,0x350033401e04,0x40003d401e05,0x4a0046401e06,0x53004f401e07,0x5d0057401e08,0x660060401e09,0x6f0067401e0a,0x7300693f1e0b,0xd6009e271d1f,0xd3009c261d1f,0xcf0099251d1f,0xc50092251d1e,0xc1008f241d1e,0xb50087241d1d,0xaa007f241d1c,0xae0083251d1c,0x84007c471b09,0x98008c491a0b,0xa800994a1a0d,0xb200a04b1a0e,0xb900a44b1a0f,0xc200ab4c1a10,0xc900af4c1a11,0xcc00b14d1a11,0xd200b54d1a12,0xdc00ba4e1a13,0xe100bb4e1914,0xe800be4e1915,0xea00c04f1915,0xf100c24f1916,0xf700c54f1917,0xfe00c74f1918,0x10500c94f1919,0x10c00cb4f191a,0x11300cd4f191b,0x10f00c74e181b,0x11600c94e181c,0x11d00ca4e181d,0x11b00c94d181d,0x12200cb4d181e,0x12000ca4c181e,0x11e00c94b181e,0x11c00c44b171e,0x11d00c348171f,0x11b00c247171f,0x11900c146171f,0x11700c045171f,0x11500bb45161f,0x11300ba44161f,0x11100b943161f,0x10900b743161e,0x10700b642161e,0x10500b541161e,0xfb00b240161d,0xf900b03f161d,0xee00a93f151c,0xec00a73e151c,0xe900a53d151c,0xe100a33d151b,0xd6009d3c151a,0xce009a3c1519]
  | 49 => #[0xcb00973b1519,0xc100903b1418,0xbd008d3a1418,0xb500893a1417,0xa90081391416,0xa1007c391415,0x980077391414,0x8f0071391413,0x810067381412,0x7f0064381312,0x75005d381311,0x6b0056381310,0x60004e38130f,0x55004438130e,0x51004239130d,0x44003839130c,0x33002839120b,0x1f001639120a,0x2f00263a120a,0x1a00133a1209,0x3a1208,0x3a1207,0x3b1206,0x3c1104,0x3c1103,0x3d1102,0x3e1100,0x3f0e00,0x400e00,0xf000e400e01,0x290028410e02,0x30002e410e03,0x3a0038420e03,0x40003d420e04,0x4d0049430d05,0x53004d430d06,0x590053440d06,0x5f0057440d07,0x6a005f450d08,0x700063450d09,0x7a006a460d0a,0x840070470d0b,0x8c0071480c0c,0x950074490c0d,0x9a0075490c0e,0xa300774a0c0f,0xa600784b0c0f,0xab00784b0c10,0xbb00874e0b12,0xd20095510b15,0xd30095510a16,0xda0099520a17,0xe0009d530a18,0xe700a1540a19,0xeb00a956091a,0xef00a956091b,0xf000ad57091b,0xf400ad57091c,0xf600b158091c,0xfa00b158091d,0xfc00b559091d,0xf400b85a071f,0xf600bc5b071f,0xea00b85a061f]
  | 50 => #[0xe900b559061f,0xe600b559061e,0xda00b559051e,0xd900b158051e,0xd600ad57051d,0xc500a956041c,0xc400a555041c,0xc100a154041b,0xbe009d53041a,0xba0099520419,0xab0099520319,0xaa0095510319,0xa90095510318,0xa70090500318,0xa4008c4f0317,0x8e00874e0216,0x8d00874e0215,0x8c00824d0215,0x8b00824d0214,0x89007d4c0214,0x8600784b0213,0x8500784b0212,0x8200724a0212,0x8100724a0211,0x6c006c490111,0x6c006c490110,0x66006648010f,0x62005f47010f,0x62005f47010e,0x5e005846010d,0x5d005846010c,0x58005045010c,0x50005045000b,0x48004844000a,0x3e003e430009,0x3e003e430008,0x3e003e430007,0x330033420006,0x240024410005,0x240024410004,0x240024410003,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3e0003,0x3d0003,0x3d0004,0x3d0005,0x6800163f0216,0x6f0016400217,0x750024410218,0x8f003e43031a,0x95004844031b,0x99005045031c,0x9b005846031c,0xac005846041d,0xae005f47041d,0xb0006648041d,0xb3006648041e,0xb4006c49041e]
  | 51 => #[0xb600724a041e,0xc700784b051f,0xc9007d4c051f,0xcb00824d051f,0xcc00874e051f,0xd700874e061f,0xd9008c4f061f,0xdb009050061f,0xdd009551061f,0xe6009551071f,0xe3009551071e,0xe5009952071e,0xe1009952071d,0xe3009d53071d,0xea009d53081d,0xe7009d53081c,0xe3009d53081b,0xdf009d53081a,0xe5009d53091a,0xce0095510a15,0xcc0090500a15,0xc70090500a14,0xc0008c4f0a13,0xbc008c4f0a12,0xb400874e0a11,0xb700874e0b11,0xaf00824d0b10,0xaa00824d0b0f,0xa7007d4c0b0f,0xa2007d4c0b0e,0x9a00784b0b0d,0x9200724a0b0c,0x89006d490b0b,0x850070490c0a,0x81006d480c0a,0x780068470c09,0x730066470c08,0x69005f460c07,0x64005c460c06,0x5e0057450c06,0x54004f440d05,0x4e004b440d04,0x420040430d03,0x3a0038420d03,0x340033420d02,0x240024410d01,0x400d00,0x3f0d00,0x3e0e00,0x3d0e01,0x3c0e02,0x3c0e03,0x3b0e03,0x3a0e04,0x390e05,0x380e06,0x370f07,0x360f08,0x350f09,0x350f0a,0x340f0a,0x330f0b,0x320f0c,0x310f0d]
  | 52 => #[0x30100e,0x30100f,0x2f100f,0x2e1010,0x2e1011,0x2d1011,0x2c1012,0x1c000b2c1013,0x32001b2b1114,0x3c00232a1115,0x4f00302a1116,0x5e003c2a1117,0x560036291117,0x650040291118,0x720049291119,0x76004e291219,0x82005629121a,0x8e005d29121b,0x98006429121c,0xa3006a29121d,0xa7006f29131d,0xab00722a131d,0xb500772a131e,0xb8007a2b131e,0xc2007f2b131f,0xc500812c131f,0xc900862c141f,0xcd00892d141f,0xd0008b2e141f,0xd3008d2f141f,0xd6008f30141f,0xda009231141f,0xe0009932151f,0xe3009b33151f,0xdb009733151e,0xde009934151e,0xe1009b35151e,0xdc009a36151d,0xdf009c37151d,0xe200a137161d,0xe500a338161d,0xdd009f38161c,0xe000a239161c,0xdb00a03a161b,0xd6009f3b161a,0xd1009e3c1619,0xd400a03d1619,0xca009f3e1717,0xcd00a13f1717,0xc5009d3f1716,0xbe00993f1715,0xc1009c401715,0xb90098401714,0xb50096411713,0xad0091411712,0xa5008c411711,0xa9008f421711,0xa2008c421810,0x9b008742180f,0x93008242180e,0x8b007c42180d,0x83007642180c,0x7c007042180b,0x74006a42180a]
  | 53 => #[0x6c0064421809,0x64005d421808,0x5c0057421907,0x540050421906,0x4c0049421905,0x3c003a411904,0x340033411903,0x1d001d401902,0x110010401901,0x401900,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3c1a03,0x3b1a04,0x3a1a05,0x3a1a06,0x391a06,0x381a07,0x371a08,0x361a09,0x361a0a,0x351a0a,0x341a0b,0x331a0c,0x321a0c,0x321a0d,0x1b0011311b0e,0x2b001e301b0f,0x17000c2f1b0f,0x29001c2e1b10,0x4100312e1b11,0x3600272d1b11,0x4200302c1b12,0x4c00392b1b13,0x5e00472b1b14,0x5600402a1b14,0x600047291b15,0x69004e281b16,0x77005a281b17,0x710054271b17,0x7f0060271b18,0x7a005b261b18,0x850064251c19,0xbe008a201d1f,0xb20082201d1e,0xb60085211d1e,0xa9007d211d1d,0xae0080221d1d,0xa10078221d1c,0xa6007b231d1c,0x990072231d1b,0x75005c2b1e15,0x6c00562c1e14,0x72005c2d1e14,0x6400502d1e13,0x5b00492e1e12,0x6200502f1e12,0x5a004a301e11,0x520043311e10,0x4a003d321e0f,0x520045331e0f,0x4b003f341e0e]
  | 54 => #[0x38002e341e0d,0x2f0026351e0c,0x3b0032361e0c,0x25001d361e0b,0x190013371e0a,0x2c0025381e0a,0x40001381e09,0x391e08,0x3a1e07,0x3a1e06,0x3b1e06,0x3c1e05,0x8e007f3f1e0e,0x9b00893e1e10,0xaa00913b1e13,0xaf00943a1e14,0xd600a7331d1b,0xdc00aa321d1c,0xd900a7311d1c,0xdf00aa301d1d,0xdc00a82f1d1d,0xd900a52e1d1d,0xe300ab2e1d1e,0xdf00a82d1d1e,0xdc00a62c1d1e,0xd900a32b1d1e,0xbe008b241c1e,0xb20084241c1d,0x7d005e261c18,0x820063271c18,0x740058271c17,0x7a005d281c17,0x6c0051281c16,0x63004b291c15,0x5900442a1c14,0x301b0e,0x311b0d,0x321b0c,0x331b0b,0x341b0a,0x351b0a,0x351b09,0x361b08,0x371a07,0x381a06,0x391a05,0x3a1a04,0x3b1a03,0x3c1a02,0x3d1a01,0x3e1a00,0x3f1a00,0x401a00,0x240024411a01,0x2c002b411a02,0x3d003c421903,0x450044431903,0x4c004a431904,0x590056441905,0x650061451906,0x71006b461907,0x770071461908,0x82007a471909,0x89007f47190a]
  | 55 => #[0x8d008348190a,0x97008b49190b,0x9e009049190c,0xa100934a190c,0xa800974a190d,0xad009a4a180e,0xb700a14b180f,0xc000a74c1810,0xc700ab4c1811,0xd000b04d1812,0xd600b34d1813,0xdd00b64d1814,0xdf00b84e1814,0xe600bb4e1815,0xe400b84e1715,0xeb00ba4e1716,0xf200bc4e1717,0xf800be4e1718,0xff00c04e1719,0x10600c14e171a,0x10d00c34e171b,0x11400c44e171c,0x11100bf4e161c,0x11600bf4d161d,0x11b00bf4c161e,0x11900bf4b161e,0x11e00bf4a161f,0x11b00b94a151f,0x11900b949151f,0x11700b848151f,0x11500b747151f,0x11400b646151f,0x10e00b045141f,0x10c00af44141f,0x10a00ae43141f,0x10300ad43141e,0x10100ac42141e,0xff00ab41141e,0xf600a840141d,0xf300a340131d,0xf000a13f131d,0xe6009e3e131c,0xdb00993d131b,0xd100953c131a,0xc3008b3b1219,0xbb00883b1218,0xb800853a1218,0xb000813a1217,0xa4007a391216,0x9c0075391215,0x990072391115,0x91006d391114,0x880068391113,0x7a005e381112,0x700057381111,0x660050381110,0x5c004838110f,0x4d003c38100e,0x4a003a39100d,0x3d002f39100c,0x2d002239100b,0x16000e39100a,0x11000a3a1009,0x3a1008]
  | 56 => #[0x3a0f07,0x3b0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f03,0x3d0f02,0x3e0f01,0x240024411101,0x61005b451006,0x7c0070471009,0x9700804a0f0c,0xda0099520d15,0xf800a9560c1a,0xfe00ad570c1b,0x10500b1580c1c,0x10900b5590a1f,0x10800b1580a1f,0x10100b158091f,0x10000ad57091f,0xfe00a956091f,0xfa00a956091e,0xf200a555081e,0xf000a154081e,0xec00a154081d,0xde009952071c,0xdc009551071c,0xd6009050071b,0xd1008c4f071a,0xcb00874e0719,0xc400874e0619,0xc200824d0619,0xbc007d4c0618,0xb600784b0617,0xb000724a0616,0xac00724a0615,0xa3006c490515,0x9f006c490514,0x9c0066480514,0x990066480513,0x91005f470512,0x8e0058460512,0x8a0058460511,0x850058460411,0x7d0050450410,0x79005045040f,0x75004844040f,0x71004844040e,0x68003e43040d,0x64003e43040c,0x5a003342040b,0x52003342030a,0x460024410309,0x420024410308,0x3d0024410307,0x380024410306,0x2a0016400206,0x240015400205,0x1e0014400204,0x3f0102,0x3f0103,0x3f0104,0x3f0105,0x3f0006]
  | 57 => #[0x3f0007,0x3f0008,0x3f0009,0x3f000a,0x3f000b,0x3f000c,0x40000c,0x40000d,0x40000e,0x40000f,0x24002441000f,0x240024410010,0x240024410011,0x330033420011,0x330033420012,0x3e003e430013,0x3e003e430014,0x480048440014,0x480048440015,0x500050450015,0x9d009d53021f,0xa100a154021f,0xb000a555031f,0xb100a956031f,0xc800a956041f,0xc700a956041e,0xa0007d4c080f,0x9400784b080d,0x8e00724a090c,0x86006c49090b,0x7d006648090a,0x74005f470909,0x660058460907,0x5c0052450906,0x52004c440a05,0x460042430a04,0x280027410a02,0x360c09,0x320d0e,0x310d10,0x300d11,0x32001c300e12,0x2200102f0e12,0x3900212f0e13,0x4a002d2f0e14,0x5000312e0e15,0x5d003a2e0e16,0x6a00422e0e17,0x6e00472e0f17,0x79004e2e0f18,0x8400552e0f19,0x8e005a2e0f1a,0x9700602e0f1b,0xa000682f101b,0xa9006d2f101c,0xb6007330101d,0xb9007631101d,0xc1007931101e,0xc6007f31111e,0xc9008132111e,0xcc008333111e,0xd4008633111f,0xd8008834111f,0xdb008a35111f]
  | 58 => #[0xde008c36111f,0xe7009538121f,0xea009639121f,0xed00983a121f,0xf000993b121f,0xec009d3b131e,0xef009e3c131e,0xf200a03d131e,0xed00a03e131d,0xec00a140131c,0xee00a640141c,0xf100a741141c,0xe900a541141b,0xec00a742141b,0xe500a442141a,0xe000a4431419,0xdb00a3441418,0xd600a4441517,0xd900a6451517,0xd200a3451516,0xcb00a0451515,0xc4009d451514,0xc0009c461513,0xb90099461512,0xb30098461611,0xac0094461610,0xa5008f46160f,0x9e008b46160e,0x94008345160d,0x8d007e45160c,0x86007945160b,0x7f007445160a,0x74006c441709,0x6d0066441708,0x660061441707,0x52004f431705,0x3d1801,0x3c1802,0x3b1803,0x3a1804,0x391805,0x381806,0x371807,0x361808,0x351809,0x34190a,0x33190b,0x32190c,0x31190d,0x30190e,0x2f190f,0x1e00122e1910,0xb60085221c1e,0xab007f251c1c,0xaf0083261c1c,0xa3007b261c1b,0xa3007d281d1a,0xa0007c2a1d19,0x9800782b1d18,0x9d007c2c1d18,0x9100732c1d17,0x9600772d1d17,0x8f00722e1d16,0x88006e2f1d15]
  | 59 => #[0x810069301d14,0x86006e311d14,0x7a0064311d13,0x73005f321d12,0x790065331d12,0x720060341d11,0x6c005c351d10,0x660057361d0f,0x600053371d0e,0x3f1e01,0x3f1e02,0x1600153f1e03,0x2700253f1e04,0x3400323f1e05,0x3500323e1e06,0x42003e3e1e07,0x4e00483e1e08,0x51004a3d1e09,0x5c00543d1e0a,0x6000573c1e0b,0x6b00603c1e0c,0xc50090221d1f,0xc1008d211d1f,0x2c002b411b02,0x4c004a431b04,0x540051431b05,0x61005d441b06,0x6d0068451b07,0x74006e451b08,0x800078461b09,0x86007d461a0a,0x8a0080471a0a,0x910085471a0b,0x98008b471a0c,0x9b008e481a0c,0xa20093481a0d,0xa90098481a0e,0xb3009f491a0f,0xba00a3491a10,0xc100a8491a11,0xcb00ae4a1a12,0xd200b24a1a13,0xd700b34a1914,0xde00b74a1915,0xe500ba4a1916,0xec00bd4a1917,0xf300c04a1918,0xf800c1491919,0x10000c349191a,0x10500c448191b,0x10300c048181b,0x10a00c248181c,0x10800c147181c,0x10f00c347181d,0x10d00c246181d,0x11100c244181e,0x10c00bc43171e,0x11300be43171f,0x11100bd42171f,0x10f00bc41171f,0x10d00bb40171f,0x10b00b93f171f,0x10800b83e171f,0x10600b63d171f]
  | 60 => #[0x10000b03c161f,0xfd00ae3b161f,0xf500ac3b161e,0xf300aa3a161e,0xf000a839161e,0xd7009937151c,0xd3009736151c,0xcb009336151b,0xc8009035151b,0xbf008c35151a,0xb60087351519,0xb30084341519,0xa7007b341418,0x9d0076341417,0x90006c331416,0x850065331415,0x7b005e331414,0x700056331413,0x64004d331412,0x68004f341312,0x5c0046341311,0x4f003c341310,0x40002f34130f,0x49003835130f,0x39002b35130e,0x24001835130d,0x35130c,0x1b001136130c,0x36120b,0x37120a,0x381209,0x381208,0x391207,0x391206,0x3a1206,0x3a1205,0x3b1104,0x3b1103,0x3d1101,0x240024410e01,0x480045430e04,0x5f0058450d06,0x65005c450d07,0x6f0064460d08,0x79006b470d09,0x7e006d470d0a,0x820070480d0a,0x880073480d0b,0x900073490c0c,0x9300754a0c0c,0x9800764a0c0d,0xa100784b0c0e,0xa9007d4c0c0f,0xb100824d0c10,0xbe008c4f0b12,0xc60090500b13,0xca0090500b14,0xcd0095510b14,0xd40099520b15,0xd8009d530a16,0xdc009d530a17,0xde00a1540a17,0xe300a1540a18,0xe500a5550a18]
  | 61 => #[0xeb00a9560a19,0xed00ad57091a,0xf300b559071f,0xf100b158071f,0xe700b158061f,0xe600ad57061f,0xe400a956061f,0xe200a956061e,0xd500a555051e,0xd400a154051e,0xd200a154051d,0xc1009952041d,0xbf009952041c,0xbe009551041c,0xbb009050041b,0xb7008c4f041a,0xb300874e0419,0xa500874e0319,0xa300824d0319,0xa0007d4c0318,0x9c00784b0317,0x8800724a0216,0x8600724a0215,0x84006c490215,0x83006c490214,0x800066480214,0x7e0066480213,0x79005f470212,0x760058460212,0x740058460211,0x610058460111,0x5e0050450110,0x5d005045010f,0x59004844010f,0x57004844010e,0x51003e43010d,0x4f003e43010c,0x33003342000b,0x33003342000a,0x240024410009,0x240024410008,0x240024410007,0x240024410006,0x400006,0x400005,0x400004,0x3f0001,0x3f0002,0x3f0003,0x3f0004,0x3f0005,0x7c0050450216,0x800058460217,0x84005f470218,0x870066480219,0x9f00724a031a,0xa100724a031b,0xa300784b031b,0xa400784b031c,0xa6007d4c031c,0xb900824d041d,0xbb00874e041d,0xbe008c4f041e,0xc0009050041e]
  | 62 => #[0xc1009551041e,0xd1009551051f,0xd3009952051f,0xd4009d53051f,0xd500a154051f,0xe100a154061f,0xe300a555061f,0xee00a956071f,0xeb00a956071e,0xe800a956071d,0xf000a956081d,0xec00a956081c,0xe900a956081b,0xe300a555081a,0xe900a555091a,0xe500a5550919,0xde00a1540918,0xd8009d530917,0xd10099520a15,0xca0095510a14,0xc30090500a13,0xbe0090500a12,0xb7008c4f0a11,0xb200874e0b10,0x9500784b0b0c,0x480044430d04,0x290028410d02,0x360f09,0x340f0b,0x330f0c,0x320f0d,0x32100e,0x31100f,0x1d000e311010,0x280016301011,0x3d0027301012,0x32001d2f1012,0x44002c2f1013,0x58003c2f1114,0x5e00402e1115,0x6b00492e1116,0x7700512e1117,0x8200582e1118,0x8c005f2e1119,0x9000632e1219,0x9a00692e121a,0xa4006f2e121b,0xa800722f121b,0xb100772f121c,0xbe007e30121d,0xc1008330131d,0xc5008531131d,0xcd008931131e,0xd1008b32131e,0xdc009133131f,0xe3009834141f,0xe6009a35141f,0xe9009c36141f,0xec009e37141f,0xef009f38141f,0xf100a139141f,0xf700a83a151f,0xfa00a93b151f,0xf200a73b151e]
  | 63 => #[0xf500a93c151e,0xf800aa3d151e,0xf300aa3e151d,0xf400af40161c,0xf600b141161c,0xef00ae41161b,0xf100b042161b,0xea00ad42161a,0xe500ac431619,0xe200af441718,0xda00ac441717,0xdd00ad451717,0xd600aa451716,0xce00a7451715,0xc700a3451714,0xc300a2461713,0xbc009e461712,0xb5009a461711,0xaf0098461810,0xa8009346180f,0xa1008e46180e,0x96008645180d,0x8f008145180c,0x88007c45180b,0x80007745180a,0x7c007344180a,0x75006d441809,0x6e0067441808,0x670062441907,0x5a0056431906,0x530050431905,0x450043421904,0x2b002b411902,0x3d1901,0x3c1902,0x361a08,0x351a09,0x341a0a,0x331a0b,0x311a0d,0xb90089221d1e,0xb20084231d1d,0xb20086261d1c,0xa6007e261d1b,0x8a00702f1e15,0x83006b301e14,0x880070311e14,0x7c0067311e13,0x750062321e12,0x7b0067331e12,0x6e005d331e11,0x740062341e11,0x6e005e351e10,0x610053351e0f,0x680059361e0f,0x620055371e0e,0x540049371e0d,0x4e0045381e0c,0x56004c391e0c,0x490040391e0b,0x43003c3a1e0a,0x3e00383b1e09,0x2e00293b1e08,0x2a00263c1e07]
  | 64 => #[0xf000c3c1e06,0x2700243d1e06,0xd000a3d1e05,0xb7008f2d1d1a,0xc100962d1d1b,0xbd00932c1d1b,0xc400962b1d1c,0xc100932a1d1c,0xc80097291d1d,0xc40094281d1d,0xc80095261d1e,0xcc0096241d1f,0xc90093231d1f,0x60005c441906,0x6c0067451907,0x73006c451908,0x7e0076461909,0x85007c46190a,0x90008447190b,0x97008947190c,0x9a008d48190c,0xa1009148190d,0xa7009448180e,0xb1009c49180f,0xb800a0491810,0xbe00a4491811,0xc800aa4a1812,0xcf00ad4a1813,0xd600b04a1814,0xdd00b44a1815,0xdb00b14a1715,0xe200b34a1716,0xe900b64a1717,0xf000b84a1718,0xf400b9491719,0xfb00bb49171a,0x10000bc48171b,0x10800be48171c,0x10300b847161c,0x10a00ba47161d,0x10800b946161d,0x10b00b844161e,0x10c00b342151f,0x10a00b241151f,0x10700b140151f,0x10500af3f151f,0x10200ae3e151f,0xfc00a73d141f,0xfa00a63c141f,0xf700a43b141f,0xef00a23b141e,0xec00a03a141e,0xea009e39141e,0xdf009a38141d,0xd0009037131c,0xcd008e36131c,0xc5008a36131b,0xc1008735131b,0xb9008335131a,0xad007b351219,0xa90078341219,0xa10073341218,0x98006e341217,0x8a0064331216]
  | 65 => #[0x80005e331215,0x7c005a331115,0x720053331114,0x67004b331113,0x5b0042331112,0x620048341112,0x56003f341111,0x480035341110,0x38002734110f,0x43003135110f,0x2e001f35100e,0x11000735100d,0x35100c,0x36100c,0x36100b,0x37100a,0x381009,0x381008,0x390f07,0x390f06,0x3a0f06,0x3a0f05,0x3b0f04,0x3b0f03,0x3d0f01]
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
  k < 4185 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3680 : ∀ i : Fin 32, validPacked (3680+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3712 : ∀ i : Fin 32, validPacked (3712+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3744 : ∀ i : Fin 32, validPacked (3744+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3776 : ∀ i : Fin 32, validPacked (3776+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3808 : ∀ i : Fin 32, validPacked (3808+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3840 : ∀ i : Fin 32, validPacked (3840+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3872 : ∀ i : Fin 32, validPacked (3872+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3904 : ∀ i : Fin 32, validPacked (3904+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3936 : ∀ i : Fin 32, validPacked (3936+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_3968 : ∀ i : Fin 32, validPacked (3968+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4000 : ∀ i : Fin 32, validPacked (4000+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4032 : ∀ i : Fin 32, validPacked (4032+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4064 : ∀ i : Fin 32, validPacked (4064+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4096 : ∀ i : Fin 32, validPacked (4096+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4128 : ∀ i : Fin 32, validPacked (4128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem validCert_4160 : ∀ i : Fin 25, validPacked (4160+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4185) : validPacked i := by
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
  by_cases h3680 : i < 3712
  · have hh := validCert_3680 ⟨i-3680,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3712 : i < 3744
  · have hh := validCert_3712 ⟨i-3712,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3744 : i < 3776
  · have hh := validCert_3744 ⟨i-3744,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3776 : i < 3808
  · have hh := validCert_3776 ⟨i-3776,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3808 : i < 3840
  · have hh := validCert_3808 ⟨i-3808,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3840 : i < 3872
  · have hh := validCert_3840 ⟨i-3840,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3872 : i < 3904
  · have hh := validCert_3872 ⟨i-3872,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3904 : i < 3936
  · have hh := validCert_3904 ⟨i-3904,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3936 : i < 3968
  · have hh := validCert_3936 ⟨i-3936,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h3968 : i < 4000
  · have hh := validCert_3968 ⟨i-3968,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4000 : i < 4032
  · have hh := validCert_4000 ⟨i-4000,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4032 : i < 4064
  · have hh := validCert_4032 ⟨i-4032,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4064 : i < 4096
  · have hh := validCert_4064 ⟨i-4064,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4096 : i < 4128
  · have hh := validCert_4096 ⟨i-4096,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h4128 : i < 4160
  · have hh := validCert_4128 ⟨i-4128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := validCert_4160 ⟨i-4160,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,32,552,24⟩
def refs0 : Array ℕ := #[0xf000e000d000c000b000a0009000800070006000500040003000200010000,0x1b001b001a001a001900180018001700160015001400130012001100100010,0x25002400240024002300230022002100200020001f001e001e001d001d001c,0x2c002c002c002b002b002a002a002a00290029002900280027002600250025,0x32003100310030002f002f002f002f002e002e002d002d002d002d002c002c,0x3f003e003d003c003b003a003a003900380037003600350034003300330032,0x4e004e004d004c004b004a0049004800470046004500440043004200410040,0x5c005b005a005900580058005700560055005500540053005200510050004f,0x6a00690069006800670066006500640063006200610060005f005e005d005d,0x780078007700770076007500740073007200710070006f006e006d006c006b,0x8300820081008100800080007f007f007e007d007c007b007b007a007a0079,0x8d008c008b008b008b008a008a008900880087008700860086008500840084,0x9300930093009200920091009100910090008f008f008f008e008e008d008d,0x9c009b009b009a009a00990099009900980098009700960095009400940093,0xa900a900a800a700a600a600a500a400a300a200a100a0009f009f009e009d,0xb800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00ab00aa,0xc700c600c500c400c300c200c100c100c000bf00be00bd00bc00bb00ba00b9,0xd500d400d300d200d100d000d000cf00ce00cd00cc00cb00ca00c900c800c8,0xde00dd00dd00dd00dc00dc00db00db00da00d900d900d800d800d700d700d6,0xe600e500e500e400e400e300e300e200e100e100e100e000e000df00df00df,0xf000f000ef00ee00ee00ed00ed00ec00eb00ea00ea00e900e900e800e800e7,0xfc00fb00fa00f900f800f700f600f600f500f500f400f400f300f300f200f1,0x1080107010601050104010401030102010201010101010000ff00ff00fe00fd,0x115011401130112011101110110010f010e010e010d010c010b010a010a0109,0x123012201210120011f011e011d011d011c011b011a01190118011701160115,0x13101310130012f012e012d012c012b012b012a012901280127012601250124,0x13d013c013c013b013a013a0139013901380138013701360135013401330132,0x143014301430142014201420142014201410141014101410140013f013f013e,0x146014601460145014401440144014401430143014301430143014301430143,0x1530152015101500150014f014e014e014d014c014b014a0149014801480147,0x16201610160015f015e015d015c015b015a0159015901580157015601550154,0x1700170016f016e016d016d016c016b016a0169016801670166016501640163,0x17d017c017c017b017a01790178017801770176017501740173017201710170,0x188018801870186018501840184018301830182018101810180017f017e017e,0x19701960196019501940193019201910190018f018e018d018c018b018a0189,0x1a201a101a101a001a0019f019f019e019d019c019c019b019a019901980198,0x1a801a801a801a701a701a601a601a601a501a401a401a401a301a301a201a2,0x1b001af01ae01ad01ad01ac01ac01ac01ab01ab01aa01aa01a901a901a901a8,0x1bf01be01bd01bc01bb01ba01b901b801b701b601b601b501b401b301b201b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x1dd01dc01db01da01d901d801d701d601d501d401d301d201d101d001cf01ce,0x1eb01eb01ea01e901e801e701e601e501e501e401e301e201e101e001df01de,0x1f401f301f301f301f201f101f001f001ef01ef01ef01ee01ee01ed01ed01ec,0x1fc01fb01fb01fa01fa01fa01f901f901f801f701f701f701f601f501f501f5,0x2060205020502040203020202020201020001ff01ff01fe01fe01fd01fd01fc,0x212021102110210020f020e020d020d020c020b020a02090208020702070206,0x21d021d021c021b021a021a0219021802180217021702160215021402130213,0x2280227022602260225022402230223022202210220021f021f021e]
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

def localPhase1 : Phase := ⟨160,32,552,24⟩
def refs1 : Array ℕ := #[0x22e022d000e022c022b022a0009000900070229000500040003000200010000,0x2390238023702370236023502350234001702330232001402310230022f022f,0x25024002400024023f0023023e0021023d023d0020023c023c023b023b023a,0x2d002d002d002a002a002a002a002a00290029002900290027002600260026,0x24602450244024302430030003000300242024202410241002d002d002d002d,0x250024f024e024d024d024c024c024b024a024a024902490248024800340247,0x25d025c025b025a025902590258025702560255025502540253025202510251,0x5c005b005a0059026500580264026302620262005402610260025f025f025e,0x26f026e026e026d026c026b026a02690268026700600060005f0266005d005d,0x27c027c027b027b027a02790279027802770276027502740273027202710270,0x2880287028702860285028402830282028102800280027f027f027e027e027d,0x90008f008f008f008e008e008d008d028c028c028b028b028a028902890289,0x29102910290028f028f028f028f028f028e028e028e028d028d028d00900090,0x29b029a02990298029802970297029702960296029502940293029202920291,0xa900a900a802a300a602a200a502a102a000a1029f029e009f029d009d029c,0xb800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00ab00aa,0x2a400c600c500c400c300c200c100c100c000bf00be00bd00bc00bb00ba00b9,0x2b002af02ae02ae02ad02ac02ac02ab02aa02a900cb02a802a702a600c802a5,0x2b902b802b802b802b702b702b602b602b502b402b402b302b302b202b202b1,0x2c102c102c102c002c002bf02bf02be02bd02bc02bc02bc02bb02ba02ba02ba,0x2ca02c902c902c802c802c702c702c602c502c402c302c302c302c202c200eb,0x2d502d402d302d202d202d102d102d002cf02cf02ce02ce02cd02cd02cc02cb,0x2e202e102e002df02de02de02dd02dc02dc02db02da02d902d802d802d702d6,0x115011401130112011102ea02e9010f010e02e802e702e602e502e402e402e3,0x2f202f1012202f002ef02ee02ed011d02ec02eb011a011a0118011701160115,0x2fd02fd02fc013002fb02fa012d02f902f802f702f6012902f502f402f30125,0x13d013c013c013b013a013a01390139013801380137013601350134013302fe,0x143014301430142014201420142014201410141014101410140013f013f013e,0x147014701460145014401440144014401430143014301430143014301430143,0x309030803080307030603050304014f030303020301030103000300014902ff,0x31703170316031503140313031203110310030f030e030d030c030b030a030a,0x1700170016f016e031f016d031e016b031d016a031c031b031a031901650318,0x328032703270326032503240323032303220321032001740173017201710170,0x3330332033103310330032f032f032e032e032d032c032c032b032a03290329,0x33f033e033d033d033c033c033b033a03390338033803370337033603350334,0x1a501a401a401a401a301a301a201a20343034303420342034103400340033f,0x3490349034903480347034703470347034603450345034503440344034401a5,0x35301ae035203510350034f034f034e034d034d034c034c034b034a034a0349,0x1bf01be01bd01bc01bb01ba01b901b801b701b601b601b501b401b301b101b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x35501db01db035401d901d801d701d601d501d401d301d201d101d001cf01ce,0x360035f035e035e035d035c035c035b035a035901e203580357035601de01de,0x369036803680368036703660365036503640364036403630363036203620361,0x1ff01ff01fe03700370036f036f036e036d036d036c036c036b036a036a036a,0x37a037903790378037703760376037503740373037203720371037103710200,0x3850384038403830382038103810380037f037f037e037e037d037c037b037a,0x38f038f038e038d038c038c038b038a038a0389038903880387038703860386,0x39a02280399022603980397022403960396039503940393039203910390]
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

def localPhase2 : Phase := ⟨192,64,552,24⟩
def refs2 : Array ℕ := #[0x22e022d000e039d022b022a039c000900070229000500050003039b00010000,0x23802380237001a0236023502350234023402330232023202310230039e022f,0x3a203a103a103a103a003a00022039f0020001f001f023c001e023b001d023a,0x3a803a703a703a603a603a603a603a603a503a503a503a503a403a303a303a2,0x3b103b003af03ae03ad03ad03ad03ac03ab03aa03a903a903a903a803a803a8,0x3bb03ba03ba03b903b903b803b703b703b603b603b503b503b403b403b303b2,0x3ca03ca03c903c803c703c603c503c403c303c203c103c003bf03be03bd03bc,0x5c005b005a00590265026503d303d203d103d003cf03ce03cd03cc03cc03cb,0x3de03dd03dd03dc03db03da03d903d803d703d603d503d503d40266005d005d,0x3ed03ec03eb03ea03e903e803e803e703e603e503e403e303e203e103e003df,0x3f903f803f803f703f603f503f403f303f203f103f103f003f003ef03ef03ee,0x28e028e028d028d009000900090008f03fe03fd03fd03fc03fc03fb03fb03fa,0x291029102910401040104010401040104000400040003ff03ff03ff03ff028e,0x29b029a029a0298029804020297029702960296029402940292029202920291,0x40500a9040400a7040300a600a500a400a300a200a100a0009f009f009d009d,0xb800b700b6040d00b400b3040c040b00b0040a040900ad0408040700ab0406,0x2a400c500c5040e00c300c200c100c100c000bf00be00bd00bc00bb00ba00b9,0x41804170416041604150414041304120411041002a802a8040f02a602a502a5,0x4220421042104210420041f041e041e041d041c041c041b041b041a041a0419,0x42c042c042c042b042b042a0429042804270426042604250425042404230423,0x43504340434043304330432043204310430042f042f042e042e042d042d02c5,0x440043f043e043d043d043c043c043c043b043b043a04390438043704360435,0x44b044a04490448044704470446044504450444044404430442044204410441,0x115011401130112011102ea02e9045102e802e80450044f044e02e4044d044c,0x45c045b02f1045a0459045804570457045604550454011a0453045201160115,0x2fd02fd02fc013002fb02fa02fa02f902f80461046002f6045f045e045d045d,0x13d013c013c013b013a013a01390139013801380137013601350134013302fe,0x143014301430142014201420142014201410141014101410140013f013f013e,0x2ff02ff01470463046204620144014401430143014301430143014301430143,0x46f046e046d046c046b046a046a030504690469046804670466046503000464,0x47c047b047a0479047803140477047603110475047404730472047104700470,0x17001700484016e031f031f031e04830482031d04810480047f047e047e047d,0x48f048e048e048d048c048b048a048a04890488048704860485048401700170,0x49c049c049b049a049904980498049704960495049404940493049204910490,0x4a904a804a704a704a604a504a404a304a204a204a104a004a0049f049e049d,0x4ae04ae04ae04ad04ad04ad04ac04ac0347034704ab04ab01a704aa04aa04a9,0x4b304b304b304b204b104b104b104b104b004b004b004b004b004af04af04af,0x35301ae035203510350034f034e034e04b804b804b704b704b604b504b504b4,0x1bf01be01bd01bc01bb01ba01b901b801b701b601b601b501b401b301b101b1,0x1ce01cd01cc01cb01ca01c901c801c701c601c601c501c401c301c201c101c0,0x4c204c104c004bf04be04bd04bc04bc04bb04ba01d201d204b901d001cf01ce,0x4cd04cd04cc04cc04cb04ca04ca04c904c904c804c704c704c604c504c404c3,0x4d704d604d604d504d404d304d204d204d104d104d104d004d004cf04cf04ce,0x4e104e004df04de04de04dd04dd04dc04db04da04da04d904d904d804d804d8,0x4ea04ea04ea04e904e804e704e704e604e504e404e404e304e304e204e204e1,0x4f504f404f404f304f304f204f204f104f004f004ef04ee04ed04ed04ec04eb,0x5020501050004ff04fe04fd04fc04fb04fb04fa04f904f804f704f704f604f6,0x39a050d03990398050c050b050a05090508050705060505050405040503]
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

def localPhase3 : Phase := ⟨128,32,576,24⟩
def refs3 : Array ℕ := #[0x513051205110510050f0450050e02e8045102e902ea01110112011301140115,0x5200520051f051f051e051d051d051c051b051a051905180517051605150514,0x31052905280528052705270526052605250525052405230523052205220521,0x52e052e052e052e052e052d052d052d052c052b052b002f002f052a00310031,0x5350534053405330532053205320532053105300530053005300530052f052f,0x543054205410540053f053e053e053d053c053b053a05390538053705370536,0x552055205510550054f054e054d054c054b054a054905480547054605450544,0xb9055f055e055d055c055c055b055a05590559055805570556055505540553,0x56c056b056b056a056905680567056605650564056305620561056000b800b8,0x57905790578057805770576057505740573057205710570056f056e056d056d,0x58305820581058105800580057f057f057e057e057d057c057c057b057b057a,0x8d008c008b008b008b008a008a008905880587058705860586058505840584,0x58b058b058b058a058a0589058905890090008f008f008f008e008e008d008d,0x5960595059505940594059305930592059105910590058f058e058d058d058c,0x5a405a305a205a105a005a0059f059e059d059c059b059a0599059905980597,0x5d05b205b105b005af05ae05ad05ac05ab05aa05a905a805a705a605a605a5,0x5c005bf05be05bd05bc05bb05ba05ba05b905b805b705b605b505b405b3005c,0x5cd05cd05cc05cb05ca05c905c905c805c705c605c505c405c305c205c105c1,0x5d505d405d405d405d305d305d205d205d105d105d105d005d005cf05cf05ce,0x5de05dd05dd05dc05dc05db05da05da05d905d905d905d805d805d705d705d6,0x5e805e805e705e605e505e405e405e305e205e105e105e005e005df05df05de,0x5f505f405f305f205f105f005ef05ef05ee05ed05ec05ec05eb05eb05ea05e9,0x600060005ff05fe05fd05fd05fc05fb05fb05fa05fa05f905f805f805f705f6,0x100020003000400040608060706060606060506040603060206020601,0x60b060a050405050506050705090509060903970398022603990228039a0000,0x6180618061706160615061406130612061206110610060f060e060d060c0501,0x6240623062306220621062106200620061f061f061e061d061c061b061a0619,0x627062706270627062706270627062706260626062606260462062506250625,0x62b062b062b062a062906290629062906280628062806280628062706270627,0x6380637063606350635063406330633063206310630062f062e062d062d062c,0x6470646064506440643064206410640063f063e063e063d063c063b063a0639,0x1ce01ce065406530652065206510650064f064e064d064c064b064a06490648,0x17d017c017c017b017a01790178017801770176017503200656065501cf01ce,0x66106610660065f065e065d065d065c065c065b065a065a065906580657017e,0x197019601960195019401930192066a06690668066706660665066406630662,0x1a201a101a101a001a0019f019f019e019d019c019c019b019a019901980198,0x1a801a801a801a701a701a601a601a601a501a401a401a401a301a301a201a2,0x670066f066e066d066d066c066c066c066b01ab01aa01aa01a901a901a901a8,0x1bf01bf067d067c067b067a0679067806770676067606750674067306720671,0x17006810680067f067e01c901c801c701c601c601c501c401c301c201c101c0,0x68f068e068d068c068b068a0689068806870686068506840683068201710170,0x69d069d069c069b069a06990698069706970696069506940693069206910690,0x6a506a406a406a406a306a306a206a206a106a106a106a006a0069f069f069e,0x6ad06ac06ac06ab06ab06ab06aa06aa06a906a806a806a806a706a606a606a6,0x6b606b506b506b406b406b306b306b206b106b006b006af06af06ae06ae06ad,0x6c206c106c106c006bf06be06bd06bd06bc06bb06ba06b906b806b706b706b6,0x6cd06cd06cc06cb06ca06ca06c906c806c806c706c706c606c506c406c306c3,0x1150115011706d60119011906d506d406d306d306d206d106d006cf06cf06ce]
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

def localPhase4 : Phase := ⟨160,32,576,24⟩
def refs4 : Array ℕ := #[0x6dc06db051206da06d906d8050e050e045106d702ea01110112011301140115,0x6e806e706e606e606e506e406e406e3051c06e206e1051906e006df06de06dd,0x3106f006ef052806ee052706ed052606ec06ec052506eb06eb06ea06ea06e9,0x52d052d052d052d052d052d052d052d052c052b052b052b002f052a052a052a,0x6f406f4053506f306f305330533053306f206f106f106f10530053005300530,0x6fe06fd06fc06fb06fb06fa06fa06f906f806f806f706f706f606f6053806f5,0x70c070b070a07090708070807070706070507040704070307020701070006ff,0xb9055f055e055d0714055c071307120711071105580710070f070e070e070d,0x71e071d071d071c071b071a0719071807170716056205620561071500b800b8,0x72a072a072907290728072707270726072507240723072207210720071f071f,0x7360735073507340733073207310730072f072e072e072d072d072c072c072b,0x90008f008f008f008e008e008d008d073a073a073907390738073707370737,0x73d073d073c073b073b073b073b073b028e028e028e028d028d028d00900090,0x749074807470746074607450745074407430743074207410740073f073f073e,0x5a405a305a2075105a00750059f074f074e059b074d074c0599074b0597074a,0x5d05b205b105b005af05ae05ad05ac05ab05aa05a905a805a705a605a605a5,0x75205bf05be05bd05bc05bb05ba05ba05b905b805b705b605b505b405b3005c,0x75d075d075c075c075b075a075a07590758075705c407560755075405c10753,0x765076407640764076307630762076207610761076107600760075f075f075e,0x76d076d076d076c076c05df076b076a07690768076807680767076607660765,0x778077707770776077507740774077307720771077007700770076f076f076e,0x784078307820781078107800780077f077e077d077c077c077b077b077a0779,0x7900790078f078e078d078d078c078b078b078a078907880787078707860785,0x100020003000400050006060706060008079507940793079207920791,0x79a0799060a07980797079605080509050a050b0398039803990228039a0000,0x7a507a507a4061707a307a2061407a107a0079f079e0610079d079c079b060c,0x6240623062306220621062106200620061f061f061e061d061c061b061a07a6,0x627062706270627062706270627062706260626062606260462062506250625,0x62c062c062b062a062906290629062906280628062806280628062706270627,0x7b207b107b107b007af07ae07ad063407ac07ab07aa07a907a807a8062e07a7,0x7c007c007bf07be07bd07bc07bb07ba07b907b807b707b607b507b407b307b3,0x1ce01ce0654065307c8065207c7065007c6064f07c507c407c307c2064a07c1,0x328032703270326032503240323032303220321032003200656065501cf01ce,0x7d307d207d107d107d007cf07cf07ce07ce07cd07cc07cc07cb07ca07c90329,0x33f033e033d033d033c033c033b033b07d907d807d807d707d707d607d507d4,0x1a501a401a401a401a301a301a201a20343034303420342034103400340033f,0x3490349034903480347034703470347034603450345034503440344034401a5,0x7e0066e07df07de07dd07dc07dc07db07da034d034c034c034b034a034a0349,0x1bf01bf067d067c067b067a0679067806770676067606750674067306710671,0x17006810680067f067e01c901c801c701c601c601c501c401c301c201c101c0,0x7e2068d068d07e1068b068a0689068806870686068506840683068201710170,0x7ed07ec07eb07eb07ea07e907e907e807e707e6069407e507e407e306900690,0x7f607f507f507f507f407f307f207f207f107f107f107f007f007ef07ef07ee,0x7fc07fc07fb07fb07fb06ae06ae06ad07fa07fa07f907f907f807f707f707f7,0x8070806080608050805080408040803080208010800080007ff07fe07fe07fd,0x812081108110810080f080e080e080d080c080c080b080b080a080908080807,0x81c081c081b081a081908190818081708170816081608150814081408130813,0x1150116011701180119011a011b06d408230823082208210820081f081e081d]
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

def localPhase5 : Phase := ⟨192,64,576,24⟩
def refs5 : Array ℕ := #[0x6dc06db0512082606d906d80825050e045106d702ea02ea0112082401140115,0x6e706e706e6051f06e506e406e406e306e306e206e106e106e006df082706dd,0x245082b082a082a082908290526082805250524052406eb052306ea052206e9,0x82e082d082d082d082d082d082d082d082c0243024302430243024402440245,0x836083608350834083308330833083208310830083008300830082f082f082f,0x84108400840083f083f083e083d083c083b083b083a083a0839083908380837,0x8500850084f084e084d084c084b084a08490848084708460845084408430842,0xb9055f055e055d071407140859085808570856085508540853085208520851,0x86408630863086208610860085f085e085d085c085b085b085a071500b800b8,0x873087208710870086f086e086e086d086c086b086a08690868086708660865,0x87f087e087e087d087c087b087a087908780877087708760876087508750874,0x28e028e028d028d009000900090008f0883088208820881088108800880087f,0x73d073d073d0884088408840884088404000400040003ff03ff03ff03ff028e,0x74907480748074607460885074507440743074307410741073f073f073f073e,0x88805a3088705a1088605a0059f059e059d059c059b059a0599059905970597,0x5d05b205b1089005af05ae088f088e05ab088d088c05a8088b088a05a60889,0x75205be05be089105bc05bb05ba05ba05b905b805b705b605b505b405b3005c,0x89a089a08990899089808970896089508940893075607560892075407530753,0x8a308a208a208a208a108a0089f089f089e089e089e089d089d089c089c089b,0x8ab08ab08ab08aa08aa076f08a908a908a808a708a708a608a608a508a408a3,0x8b608b508b508b408b308b208b208b108b008af08af08ae08ae08ad08ad08ac,0x8c108c008bf08be08be08bd08bd08bd08bc08bb08ba08b908b808b708b708b6,0x8cb08cb08ca08c908c808c808c708c608c608c508c508c408c308c308c208c2,0x100020003000400050006000700080008000a08cf08ce079208cd08cc,0x8d808d7079908d608d508d408d308d308d208d1050c039808d0050d039a0000,0x7a507a507a4061707a307a207a207a107a008dd08dc079e08db08da08d908d9,0x6240623062306220621062106200620061f061f061e061d061c061b061a07a6,0x627062706270627062706270627062706260626062606260462062506250625,0x7a707a7062c08de062a062a0629062906280628062806280628062706270627,0x8ea08e908e808e708e608e508e507ae08e408e408e308e208e108e007a808df,0x8f708f608f508f408f307bd08f208f107ba08f008ef08ee08ed08ec08eb08eb,0x1ce01ce08ff065307c807c807c708fe08fd07c608fc08fb08fa08f908f908f8,0x48f048e048e048d048c048b048a048a0489048804870487090008ff01ce01ce,0x90c090c090b090a090909080908090709060905090409040903090209010490,0x4a904a804a704a704a604a504a4091309120912091109100910090f090e090d,0x4ae04ae04ae04ad04ad04ad04ac04ac0347034704ab04ab01a704aa04aa04a9,0x4b304b304b304b204b104b104b104b104b004b004b004b004b004af04af04af,0x7e0066e07df07de07dd07dc07db07db091404b804b704b704b604b504b504b4,0x1bf01bf067d067c067b067a0679067806770676067606750674067306710671,0x17006810680067f067e01c901c801c701c601c601c501c401c301c201c101c0,0x91e091d091c091b091a09190918091809170916068406840915068201710170,0x92909290928092809270926092609250925092409230923092209210920091f,0x932093109310930092f092f092e092e092d092d092d092c092c092b092b092a,0x93a093909380938093809370937093609350934093402040203093309330933,0x943094209420941094109400940093f093e093d093d093c093c093b093b093a,0x94e094d094d094c094c094b094b094a09490949094809470946094609450944,0x95a0124095909580957095609550954095409530952095109500950094f094f,0x115011604520118011a045402eb02ec011d02ed011e011f012001210121095b]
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

def localPhase6 : Phase := ⟨128,32,600,24⟩
def refs6 : Array ℕ := #[0x96b096a0969096809670966096509640963096209610960095f095e095d095c,0x9780977097609760975097409740973097209710970096f096e096d096c096c,0x534098009800980097f097f097e097e097d097d097c097b097b097a097a0979,0x984098409840984098409830983098309820982098205320532098105340534,0x98b098a098a0989098809880988098709860986098609860986098609850984,0x9990998099709960995099409940993099209910990098f098e098d098d098c,0x9a809a809a709a609a509a409a309a209a109a0099f099e099d099c099b099a,0x9b709b609b509b409b309b309b209b109b009af09ae09ad09ac09ab09aa09a9,0x9c409c309c309c209c109c009bf09bf09be09bd09bc09bb09ba09b909b809b8,0x9d009d009cf09cf09ce09cd09cc09cb09cb09ca09c909c809c709c609c509c5,0x58305820581058105800580057f057f057e057e057d057c057c057b057b057a,0x9d509d409d309d309d309d209d209d100880087008700860086008500840084,0x9dc09dc09dc09db09db09da09da09da09d909d809d809d809d709d709d609d5,0x9e5099709970995099509e409e409e409e309e209e109e009df09de09de09dd,0x9f309f209f109f009ef09ef09ee09ed09ec09eb09ea09e909e809e809e709e6,0xa020a010a0009ff09fe09fd09fc09fb09fa09f909f809f709f609f509f509f4,0xa120a110a100a0f0a0e0a0d0a0c0a0b0a0a0a090a080a070a060a050a040a03,0xa1e0a1e0a1d0a1c0a1b0a1a0a1a0a190a190a180a170a160a150a140a130a13,0xa280a270a270a270a260a250a240a240a230a230a230a220a220a210a200a1f,0xa300a2f0a2f0a2e0a2e0a2d0a2d0a2d0a2c0a2c0a2c0a2b0a2a0a290a290a29,0xa390a390a380a370a370a360a360a350a340a330a330a320a320a310a310a30,0xa450a440a430a420a410a400a3f0a3f0a3e0a3e0a3d0a3d0a3c0a3c0a3b0a3a,0xa500a500a4f0a4e0a4d0a4d0a4c0a4b0a4b0a4a0a4a0a490a480a480a470a46,0xa5d0a5c0a5b0a5a0a590a590a580a570a560a560a550a540a530a520a520a51,0xa6b0a6a0a690a680a670a660a650a650a640a630a620a610a600a5f0a5e0a5d,0xa790a790a780a770a760a750a740a730a730a720a710a700a6f0a6e0a6d0a6c,0x62c062d062d062e062f014a014c014c0a7f0a7f014e0a7e0a7d0a7c0a7b0a7a,0xa800a800a80062806280628062806280629062906290629062a062b062b062b,0xa830a830a830a820a810a810a810a810a800a800a800a800a800a800a800a80,0xa8a0a89066f066d066d066c07dc07dc07da09140a880a870a860a850a850a84,0x647064606450a960a950a940a930a920a910a900a900a8f0a8e0a8d0a8c0a8b,0xa9b0a9b0a9a0a990a980a980a970650064f064e064d064c064b064a06490648,0xaa80aa70aa70aa60aa50aa40aa30aa30aa20aa10aa00a9f0a9e0a9d0a9c0a9b,0x66106610660065f065e065d065d065c065c065b065a065a0659065806570657,0x197019601960195019401930192066a06690668066706660665066406630662,0xaa901a101a101a001a0019f019f019e019d019c019c019b019a019901980198,0xaaf0aaf0aaf0aae0aae0aad0aad0aad0aac0aab0aab0aab0aaa0aaa0aa90aa9,0x670066f066e066d066d066c066c066c066b066b0ab10ab10ab00ab00ab00aaf,0xabc0abc0abb0aba0ab90ab80ab70ab60ab50ab40ab40ab30ab2067306720671,0xacb0aca0ac90ac80ac70ac60ac50ac40ac30ac30ac20ac10ac00abf0abe0abd,0xada0ad90ad80ad70ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acc0acb,0xae80ae80ae70ae60ae50ae40ae30ae20ae20ae10ae00adf0ade0add0adc0adb,0xaf10af00af00af00aef0aee0aed0aed0aec0aec0aec0aeb0aeb0aea0aea0ae9,0xaf90af80af80af70af70af70af60af60af50af40af40af40af30af20af20af2,0xb020b010b010b000b000aff0aff0afe0afd0afc0afc0afb0afb0afa0afa0af9,0xb0c0b0b0b0b0a410a420b0a0b090b090b080b070b060b050b040b030b030b02,0xb180b180b170b160b150b150b140b130b130b120b110b100b0f0b0e0b0d0b0d,0x95c095c0b230b220b210b210b200b1f0b1e0b1e0b1d0b1c0b1b0b1a0b1a0b19]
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

def localPhase7 : Phase := ⟨160,32,600,24⟩
def refs7 : Array ℕ := #[0xb290b28096a0b270b260b250965096509630b2409610960095f095e095d095c,0xb340b330b320b320b310b300b300b2f09730b2e0b2d09700b2c0b2b0b2a0b2a,0x5340b3b0b3b09800b3a097f0b39097e0b380b38097d0b370b370b360b360b35,0x983098309830983098309830983098309820982098209820532098109810981,0xb3f0b3f098b0b3e0b3e098909890b3d0b3c0b3c0b3c0b3c0986098609860983,0xb490b480b470b460b460b450b450b440b430b430b420b420b410b41098e0b40,0xb570b560b550b540b530b530b520b510b500b4f0b4f0b4e0b4d0b4c0b4b0b4a,0x9b709b609b509b40b6009b30b5f0b5e0b5d0b5c09ae0b5b0b5a0b590b590b58,0xb690b680b680b670b660b650b640b640b630b6209bb09bb09ba0b6109b809b8,0xb740b740b730b730b720b710b710b700b700b6f0b6e0b6d0b6c0b6b0b6a0b6a,0x7360735073507340733073207310730072f072e072e072d072d072c072c072b,0xb770b760b760b760b750b7509d509d5028c028c028b028b028a028902890289,0xb7e0b7e0b7d0b7c0b7c0b7c0b7c0b7c0b7b0b7a0b7a0b790b790b790b780b77,0xb8a0b890b880b870b870b860b860b860b850b840b830b820b810b800b800b7f,0x9f309f209f10b9209ef0b9109ee0b900b8f09ea0b8e0b8d09e80b8c09e60b8b,0xa020a010a0009ff09fe09fd09fc09fb09fa09f909f809f709f609f509f509f4,0xb930a110a100a0f0a0e0a0d0a0c0a0b0a0a0a090a080a070a060a050a040a03,0xb9d0b9d0b9c0b9c0b9b0b9a0b9a0b990b990b980a160b970b960b950a130b94,0xba70ba60ba60ba60ba50ba40ba30ba30ba20ba20ba20ba10ba10ba00b9f0b9e,0xa330bae0bae0bad0bad0bac0bac0bab0baa0ba90ba90ba90ba80ba70ba70ba7,0xbb70bb60bb60bb50bb50bb40bb40bb30bb20bb10bb00bb00bb00baf0baf0a34,0xbc20bc10bc00bbf0bbf0bbe0bbe0bbd0bbc0bbc0bbb0bbb0bba0bba0bb90bb8,0xbce0bce0bcd0bcc0bcb0bcb0bca0bc90bc90bc80bc70bc60bc50bc50bc40bc3,0xa5d0a5c0a5b0a5a0a590bd60bd50a570a560bd40bd30bd20bd10bd00bd00bcf,0xbde0bdd0a6a0bdc0bdb0bda0bd90a650bd80bd70a620a620a600a5f0a5e0a5d,0xbe90be90be80a780be70be60a750be50be40be30be20a710be10be00bdf0a6d,0x62c062d062d062e062f014a014c014c0a7f0a7f014e0a7e0a7d0a7c0a7b0bea,0xa800a800a80062806280628062806280629062906290629062a062b062b062b,0xa840a840a830a820a810a810a810a810a800a800a800a800a800a800a800a80,0xbf40bf30bf30bf20bf10bf00bef066c066b0bee0bed07aa0bec0bec0a860beb,0x7c007c007bf0c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf80bf70bf60bf50bf5,0xa9b0a9b0a9a0a990c020a980c01065007c6064f07c507c407c307c2064a07c1,0xc0a0c090c090c080c070c060c050c050c040c030a9f0a9f0a9e0a9d0a9c0a9b,0x7d307d207d107d107d007cf07cf07ce07ce07cd07cc07cc07cb07ca07c907c9,0x33f033e033d033d033c033c033b033b07d907d807d807d707d707d607d507d4,0xaac01a401a401a401a301a301a201a20343034303420342034103400340033f,0xc100c100c100c0f0c0e0c0e0c0e0c0e0c0d0c0c0c0c0c0c0c0b0c0b0c0b0aac,0x7e0066e07df07de07dd07dc07dc07db07da07da0bed0bed0c120c110c110c10,0xabc0abc0abb0aba0ab90ab80ab70ab60ab50ab40ab40ab30ab2067306710671,0xacb0aca0ac90ac80ac70ac60ac50ac40ac30ac30ac20ac10ac00abf0abe0abd,0xc140ad80ad80c130ad60ad50ad40ad30ad20ad10ad00acf0ace0acd0acc0acb,0xc1f0c1e0c1d0c1d0c1c0c1b0c1b0c1a0c190c180adf0c170c160c150adb0adb,0xc280c270c270c270c260c250c240c240c230c230c230c220c220c210c210c20,0xc2e0c2e0afb0afb0afb0afa0afa0af90c2d0c2c0c2b0c2b0c2a0c290c290c29,0xc390c380c380c370c370c360c360c350c340c330c320c310c300c300c300c2f,0xc440c430c430c420c410c400c400c3f0c3e0c3e0c3d0c3d0c3c0c3b0c3a0c39,0xc4f0c4f0c4e0c4d0c4c0c4c0c4b0c4a0c4a0c490c480c470c460c460c450c45,0x95c0c5a0b230c590b210c580c570b1f0c560c560c550c540c530c520c510c50]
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

def localPhase8 : Phase := ⟨128,64,624,24⟩
def refs8 : Array ℕ := #[0xc690c680c680c670c660c650c640c630c620c610c600c5f0c5e0c5d0c5c0c5b,0xc7100400042004200440c700045004700470c6f0c6e0c6d0c6c0c6b0c6a0c6a,0xc7b0c7a0c790c790c780c770c76053c053d0c750c750c740c740c730c730c72,0xc7d0c7d0c7d0c7e0c7d0c7d0c7d0c7d09890989098909890b3e098b098b0c7c,0xc840c840c840c830c830c830c820c810c800c800c7f0c7f0c7f0c7f0c7f0c7d,0xc8f0c8e0c8e0c8d0c8c0c8b0c8a0c890c880c880c870c870c860c860c850b7e,0xc9f0c9e0c9d0c9c0c9b0c9a0c990c980c970c960c950c940c930c920c910c90,0xcad0cac0cab0caa0ca90ca80ca70ca60ca50ca50ca40ca30ca20ca10ca10ca0,0x9c409c309c309c209c109c009bf09bf0cb30cb20cb10cb00caf0cae0cad0cad,0x579057905780578057705760575057409cb09ca09c809c809c709c609c509c5,0xcbb0cba0cb90cb90cb80cb80cb7007f007e007e007e0cb60cb60cb50cb50cb4,0xcc50cc40cc30cc30cc20cc20cc10cc10cc00cc00cbf0cbf0cbe0cbd0cbc0cbc,0xccd0ccc0ccc0ccb0ccb0ccb0cca0cca0cc90cc80cc70cc70cc70cc60cc60cc6,0xc72054205410540054006fa06fa06fa0cd20cd10cd00cd00ccf0ccf0ccf0cce,0xcdf0cdf0cde0cdd0cdc0cdb0cda0cd90cd80cd70cd70cd60cd50cd50cd40cd3,0xcef0cee0ced0cec0ceb0cea0ce90ce80ce70ce60ce50ce40ce30ce20ce10ce0,0xcfd0cfc0cfb0cfa0cf90cf80cf70cf70cf60cf50cf40cf30cf20cf10cf00cef,0xd090d090d080d080d070d060d060d050d040d030d020d010d000cff0cfe0cfe,0xd130d120d120d120d110d110d100d100d0f0d0e0d0e0d0d0d0d0d0c0d0b0d0a,0xd1d0d1c0d1b0d1b0d1b0d1a0d190d180d170d170d160d160d160d150d140d14,0xd270d260d250d240d240d230d230d220d210d200d200d1f0d1e0d1e0d1e0d1d,0xd310d300d2f06bf06c00d2e0d2d0d2d0d2c0d2c0d2b0d2b0d2a0d2a0d290d28,0xd3d0d3d0d3c0d3b0d3a0d3a0d390d380d370d360d360d350d340d340d330d32,0xd4a0d490d480d470d460d460d450d440d430d430d420d410d400d3f0d3f0d3e,0xd580d570d560d550d540d530d520d510d500d4f0d4e0d4e0d4d0d4c0d4b0d4a,0xd660d660d650d640d630d620d620d610d600d5f0d5e0d5d0d5c0d5b0d5a0d59,0xa840a850a850a860a870a87063106310d6c0d6c06330d6b0d6a0d690d680d67,0xd6d0d6d0d6d0a800a800a800a800a800a810a810a810a810a820a830a830a83,0xd700d700d700d6f0d6e0d6e0d6e0d6e0d6d0d6d0d6d0d6d0d6d0d6d0d6d0d6d,0xa8a066f066e07de07de07dc07db07db091409140d740d740d730d720d720d71,0xd820d810d800d7f0d7e0d7d0d7c0d7b0d7b0d7a0d790d780d770d760d750672,0xa9b0a9b0a9a0a990a980a980a970d8b0d8a0d890d880d870d860d850d840d83,0xc0a0c090c090c080c070c060c050c050c040c030a9f0a9f0a9e0a9d0a9c0a9b,0x7d207d20d8f07d10d8e07cf07cf07ce07ce0d8d07cc07cc0d8c07ca07c907c9,0xd930d920d920d910d900d90033a033a033907d807d807d707d707d607d607d4,0xaac0aac0aab0aab0aab0aaa0aaa0aa90d990d980d980d970d960d950d940d93,0xd9b0d9b0d9b0d9a0d9a0c0f0c0f0c0f0c0d0c0d0c0d0c0c0c0c0c0b0c0b0c0b,0xda00d9f0d9e0d9d0d9c06330d6c0d6c06310631063006300bec0bec0bec0beb,0xda50da50da40da30d5d0d5e0d5f0d600d610d620d620d630d640da20da10da1,0xdb30db20db10db00d4e0daf0dae0dad0dac0dac0dab0daa0da90da80da70da6,0xdc10dc00dbf0dbe0dbd0dbc0dbb0dbb0dba0db90db80db70db60db50db40db3,0xdce0dcd0dcc0dcb0dca0dc90dc90dc80dc80dc70dc60dc60dc50dc40dc30dc2,0xdd70dd60dd60dd50dd40dd40dd30dd30dd20dd20dd20dd10dd10dd00dd00dcf,0xdde0ddd0ddd0ddc0ddc0ddb0ddb0dda0dd90dd90dd80dd80dd80dd70dd70dd7,0xde80de70de60de50de50de40de40de30de20de10de10de00de00ddf0ddf0dde,0xdf00def0def0dee0ded0dec0dec05ef0deb0deb0dea0dea0de90de90de90de8,0xdfb0dfb0dfa0df90df80df80df70df60df60df50df50df40df30df30df20df1,0xc5b0cf00e070e060e050e040e030e020e010e010e000dff0dfe0dfd0dfd0dfc]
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

def localPhase9 : Phase := ⟨192,64,600,24⟩
def refs9 : Array ℕ := #[0xb290b28096a0e0a0b260b250e09096509630b2409610961095f0e08095d095c,0xe0c0b330b3209760b310b300b300b2f0b2f0b2e0b2d0b2d0b2c0b2b0e0b0b2a,0x6f40e0f0e0f0e0f0e0e0e0e097e0e0d097d097c097c0b37097b0b36097a0b35,0xe110e100e100e100e100e100e100e1006f306f306f306f306f30535053506f4,0xcce0cce0e180e170e160e160e160e150e140e130e130e130e130e120e120e11,0xe220e210e210e200e200e1f0e1e0e1d0e1c0e1c0e1b0e1b0e1a0e1a0e190ccc,0xe310e310e300e2f0e2e0e2d0e2c0e2b0e2a0e290e280e270e260e250e240e23,0x9b709b609b509b40b600b600e3a0e390e380e370e360e350e340e330e330e32,0xe440e430e430e420e410e400e3f0e3f0e3e0e3d0e3c0e3c0e3b0b6109b809b8,0xe530e520e510e500e4f0e4e0e4e0e4d0e4c0e4b0e4a0e490e480e470e460e45,0x87f087e087e087d087c087b087a087908780877087708760876087508750874,0xe550e550e540e540b770b770b770b7603fe03fd03fd03fc03fc03fb03fb03fa,0xb7e0b7e0b7e0e590e590e590e590e590e580e570e570e560e560e560e560e55,0xb8a0b890b890b870b8709940b860b860b850b840b820b820b800b800b800b7f,0xe5c09f20e5b09f00e5a09ef09ee09ed09ec09eb09ea09e909e809e809e609e6,0xa020a010a000e6409fe09fd0e630e6209fa0e610e6009f70e5f0e5e09f50e5d,0xb930a100a100e650a0e0a0d0a0c0a0b0a0a0a090a080a070a060a050a040a03,0xe6d0e6d0e6c0e6c0e6b0e6a0e690e680e680e670b970b970e660b950b940b94,0xe770e760e760e760e750e740e730e730e720e720e720e710e710e700e6f0e6e,0xbb10e800e800e7f0e7f0e7e0e7d0e7d0e7c0e7b0e7b0e7a0e790e780e770e77,0xde80e880e880e870e870e860e860e850e840e830e830e820e820e810e810bb2,0xe930e920e910e900e900e8f0e8f0e8f0e8e0e8e0e8d0e8c0e8b0e8a0e890de8,0xe9d0e9d0e9c0e9b0e9a0e9a0e990e980e980e970e970e960e950e950e940e94,0xa5d0a5c0a5b0a5a0a590bd60bd50ea30bd40bd40ea20ea10ea00bd00e9f0e9e,0xeae0ead0bdd0eac0eab0eaa0ea90ea90ea80ea70ea60a620ea50ea40a5e0a5d,0xbe90be90be80a780be70be60be60be50be40eb30eb20be20eb10eb00eaf0eaf,0x62c062d062d062e062f014a014c014c0a7f0a7f014e0a7e0a7d0a7c0a7b0bea,0xa800a800a80062806280628062806280629062906290629062a062b062b062b,0xbeb0beb0a840eb40a820a820a810a810a800a800a800a800a800a800a800a80,0xebe0ebd0ebc0ebb0eba0eb90eb90bf00eb80eb80ab10eb70eb60eb50bec0d9b,0x8f708f608f50ec80ec70bff0ec60ec50bfc0ec40ec30ec20ec10ec00ebf0ebf,0xa9b0a9b0ec90a990c020c020c0108fe08fd07c608fc08fb08fa08f908f908f8,0xed30ed20ed20ed10ed00ecf0ece0ece0ecd0ecc0ecb0ecb0eca0ec90a9b0a9b,0x90c090c090b090a090909080908090709060905090409040903090209010ed4,0x4a904a804a704a704a604a504a4091309120912091109100910090f090e090d,0xed504ae04ae04ad04ad04ad04ac04ac0347034704ab04ab01a704aa04aa04a9,0xd700d700d700d6f0d6e0d6e0d6e0d6e0d6d0d6d0d6d0d6d0d6d0ed60ed60ed6,0x7e0066e07df07de07dd07dc07db07db091409140d740d740d730d720d720d71,0xabc0abc0abb0aba0ab90ab80ab70ab60ab50ab40ab40ab30ab2067306710671,0xacb0aca0ac90ac80ac70ac60ac50ac40ac30ac30ac20ac10ac00abf0abe0abd,0xee00edf0ede0edd0edc0edb0eda0eda0ed90ed80acf0acf0ed70acd0acc0acb,0xeeb0eeb0eea0eea0ee90ee80ee80ee70ee70ee60ee50ee50ee40ee30ee20ee1,0xef50ef40ef40ef30ef20ef10ef00ef00eef0eef0eef0eee0eee0eed0eed0eec,0xefd0efc0efb0efb0efb0efa0efa0ef90ef80ef70ef706b406b40ef60ef60ef6,0xd280d280d280f040f040f030f030f020f010f000f000eff0eff0efe0efe0efd,0xf0e0f0d0f0d0f0c0f0c0f0b0f0b0f0a0f090f090f080f070f060f060f050d27,0xf1b0f1a0f190f180f170f160f150f140f140f130f120f110f100f100f0f0f0f,0x95c0c5a0f260c590c580f250f240f230f220f210f200f1f0f1e0f1d0f1d0f1c]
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

def localPhase10 : Phase := ⟨192,64,624,24⟩
def refs10 : Array ℕ := #[0xf2f0f2e0f2d0f2c0f2b0f2a0f290c640c620f280c600c600c5e0f270c5c0c5b,0xf3a0f3a0f390f380f370f360f360cd90cd90f350f340f340f330f320f310f30,0xc7b0c7a0c7a0c7a0c780c780f41053b0f40053d053d0f3f0f3e0f3d0f3c0f3b,0xf430f420f420f420f420f420f420f420b3e0b3e0b3e0b3e0b3e098b098b0c7b,0x9dd09dd0f4a0f490f480f480f480f470f460f450f450f450f450f440f440f43,0xf550f540f540f530f530f520f510f500f4f0f4f0f4e0f4e0f4d0f4d0f4c0f4b,0xf640f640f630f620f610f600f5f0f5e0f5d0f5c0f5b0f5a0f590f580f570f56,0xcad0cac0cab0caa0ca90ca90f6d0f6c0f6b0f6a0f690f680f670f660f660f65,0xe440e430e430e420e410e400e3f0e3f0f720f710f700f700f6f0f6e0cad0cad,0x873087208710870086f086e086e086d0e4c0e4b0e4a0e490e480e470e460e45,0xf7c0f7b0f7b0f7a0f790f780f7703f303f20f760f760f750f750f740f740f73,0xf850f840f830f830f820f820f820f810f800f7f0f7f0f7e0f7e0f7d0f7d0f7c,0xf890f890f890f880f880f880f880f880f870f460f460f860f860f860f860f85,0xf3b0f910f910f900f90053e0f8f0f8f0f8e0f8d0f8c0f8c0f8b0f8b0f8b0f8a,0xcdf0f980cde0cdd0cdc0cdb0f970cd90f960cd70f950f940f930f930f920f92,0xcef0cee0ced0f9a0ceb0cea0f990ce80ce70ce70ce50ce40ce30ce20ce10ce0,0xf9c0cfb0cfb0f9b0cf90cf80cf70cf70cf60cf50cf40cf30cf20cf10cf00cef,0xfa70fa70fa60fa60fa50fa40fa30fa20fa20fa10fa00fa00f9f0f9e0f9d0f9d,0xfb10fb00fb00fb00faf0fae0fad0fad0fac0fab0fab0faa0faa0fa90fa90fa8,0xfb90fb90fb90fb80fb80fb70fb60fb60a350fb50fb50fb40fb40fb30fb20fb2,0xc390fc20fc20fc10fc10fc00fc00fbf0fbe0fbd0fbd0fbc0fbc0fbb0fbb0fba,0xfcc0fcb0fca0fc90fc90fc80fc80fc80fc70fc70fc60fc50fc40fc30fc30c39,0xfd60fd60fd50fd40fd30fd30fd20fd10fd10fd00fd00fcf0fce0fce0fcd0fcd,0xd4a0d490d480fe00d460db70fdf0fde0fdd0fdd0fdc0fdb0fda0fd90fd80fd7,0xfe60fe50d570fe40fe30dab0dac0dac0dad0dae0daf0d4e0fe20fe10d4b0d4a,0xd660d660d650d640d630d620d620d610d600d5f0d5e0d5d0da30fe70d5a0d5a,0xa840a850a850a860a870a87063106310d6c0d6c06330d6b0d6a0d690d680d67,0xd6d0d6d0d6d0a800a800a800a800a800a810a810a810a810a820a830a830a83,0xfe90fe90d710fe80d6f0d6f0d6e0d6e0d6d0d6d0d6d0d6d0d6d0d6d0d6d0d6d,0xebe0ebd0ebc0ebb0eba0eb90eb90bf00eb80eb80ab10feb0fea0c120c110c10,0xffa0ff90ff80ff70ff60ff50ff40ff30ff20ff10ff00fef0fee0fed0fec0ebf,0xa9b0a9b0ec90a990c020c020c011002100110000fff0ffe0ffd0ffc0ffc0ffb,0xed30ed20ed20ed10ed00ecf0ece0ece0ecd0ecc0ecb0ecb0eca0ec90a9b0a9b,0x90c090c090b090a090909080908090709060905090409040903090209010ed4,0x100810071006100610051004100304a304a20912091109100910090f090e090d,0xed50ed50ed5100c100c100c100b100b0c0e0c0e100a100a0aae100910091008,0xa830a830a830a820a810d6e0d6e0d6e0d6d0d6d0d6d0d6d0d6d0ed60ed60ed6,0xda00d9f0d9e0d9d0d9c06330d6c0d6c063106310a870a870a860a850a850a84,0xda50da50da40da30d5d0d5e0d5f0d600d610d620d620d630d640da20da10da1,0xdb30db20db10db00d4e0daf0dae0dad0dac0dac0dab0daa0da90da80da70da6,0x10120dbf10111010100f100e100d100d0fde0db90db70db70db60db50db40db3,0x101e101d101c101c101b101a101a101910191018101710171016101510141013,0x102710261026102510241024102310231022102210221021102110201020101f,0x102d102c102b102b102b102a102a0c340c35102910290b000b00102810281028,0xa3a0a3a103510341034103310331032103110301030102f102f102e102e102d,0x103f103e103e103d103d103c103c103b103a103a103910381037103710360a39,0x104d104c104b104a104910481047104610461045104410431042104210411040,0xc5b0cf010580e060e0410571056105510541053105210511050104f104f104e]
def localHeights10 (i : ℕ) : ℕ×ℕ := packedHeights (refAt refs10 i)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_0 : ∀ i : Fin 32, refOK localPhase10 refs10 (0+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_32 : ∀ i : Fin 32, refOK localPhase10 refs10 (32+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_64 : ∀ i : Fin 32, refOK localPhase10 refs10 (64+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_96 : ∀ i : Fin 32, refOK localPhase10 refs10 (96+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_128 : ∀ i : Fin 32, refOK localPhase10 refs10 (128+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_160 : ∀ i : Fin 32, refOK localPhase10 refs10 (160+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_192 : ∀ i : Fin 32, refOK localPhase10 refs10 (192+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_224 : ∀ i : Fin 32, refOK localPhase10 refs10 (224+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_256 : ∀ i : Fin 32, refOK localPhase10 refs10 (256+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_288 : ∀ i : Fin 32, refOK localPhase10 refs10 (288+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_320 : ∀ i : Fin 32, refOK localPhase10 refs10 (320+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_352 : ∀ i : Fin 32, refOK localPhase10 refs10 (352+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_384 : ∀ i : Fin 32, refOK localPhase10 refs10 (384+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_416 : ∀ i : Fin 32, refOK localPhase10 refs10 (416+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_448 : ∀ i : Fin 32, refOK localPhase10 refs10 (448+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_480 : ∀ i : Fin 32, refOK localPhase10 refs10 (480+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_512 : ∀ i : Fin 32, refOK localPhase10 refs10 (512+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_544 : ∀ i : Fin 32, refOK localPhase10 refs10 (544+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_576 : ∀ i : Fin 32, refOK localPhase10 refs10 (576+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_608 : ∀ i : Fin 32, refOK localPhase10 refs10 (608+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_640 : ∀ i : Fin 32, refOK localPhase10 refs10 (640+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_672 : ∀ i : Fin 32, refOK localPhase10 refs10 (672+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_704 : ∀ i : Fin 32, refOK localPhase10 refs10 (704+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked10_736 : ∀ i : Fin 32, refOK localPhase10 refs10 (736+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked10 (i : ℕ) (hi : i < 768) : refOK localPhase10 refs10 i := by
  by_cases h0 : i < 32
  · have hh := refChecked10_0 ⟨i-0,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h32 : i < 64
  · have hh := refChecked10_32 ⟨i-32,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h64 : i < 96
  · have hh := refChecked10_64 ⟨i-64,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h96 : i < 128
  · have hh := refChecked10_96 ⟨i-96,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h128 : i < 160
  · have hh := refChecked10_128 ⟨i-128,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h160 : i < 192
  · have hh := refChecked10_160 ⟨i-160,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h192 : i < 224
  · have hh := refChecked10_192 ⟨i-192,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h224 : i < 256
  · have hh := refChecked10_224 ⟨i-224,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h256 : i < 288
  · have hh := refChecked10_256 ⟨i-256,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h288 : i < 320
  · have hh := refChecked10_288 ⟨i-288,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h320 : i < 352
  · have hh := refChecked10_320 ⟨i-320,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h352 : i < 384
  · have hh := refChecked10_352 ⟨i-352,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h384 : i < 416
  · have hh := refChecked10_384 ⟨i-384,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h416 : i < 448
  · have hh := refChecked10_416 ⟨i-416,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h448 : i < 480
  · have hh := refChecked10_448 ⟨i-448,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h480 : i < 512
  · have hh := refChecked10_480 ⟨i-480,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h512 : i < 544
  · have hh := refChecked10_512 ⟨i-512,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h544 : i < 576
  · have hh := refChecked10_544 ⟨i-544,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h576 : i < 608
  · have hh := refChecked10_576 ⟨i-576,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h608 : i < 640
  · have hh := refChecked10_608 ⟨i-608,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h640 : i < 672
  · have hh := refChecked10_640 ⟨i-640,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h672 : i < 704
  · have hh := refChecked10_672 ⟨i-672,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h704 : i < 736
  · have hh := refChecked10_704 ⟨i-704,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked10_736 ⟨i-736,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked10 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 5 localCaps (575/1000) (600/1000) localPhase10 localHeights10 i := by
  have ok := refChecked10 i hi
  have eq : localGrid.bin 6 1 localPhase10 i = packedBin (refAt refs10 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights10
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass10 : 182741 ≤ ∑ i ∈ range localGrid.count, ((localHeights10 i).1+(localHeights10 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((600:ℝ)*(Real.pi/768))
  · have hL0 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((576:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((552:ℝ)*(Real.pi/768)) ((576:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((160:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : φ ≤ ((192:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((576:ℝ)*(Real.pi/768)) ((600:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((160:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
          182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        by_cases hcut3 : φ ≤ ((192:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((192:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((624:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        by_cases hcut3 : φ ≤ ((160:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((160:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((160:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL1.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR3 hL2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
          182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((624:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((600:ℝ)*(Real.pi/768)) ((624:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
          182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((624:ℝ)*(Real.pi/768)) ((648:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
          182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
