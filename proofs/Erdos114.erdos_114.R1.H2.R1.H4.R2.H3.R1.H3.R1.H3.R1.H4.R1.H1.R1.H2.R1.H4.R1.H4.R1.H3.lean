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
  | 0 => #[0x3f0b00,0x400b00,0xe000e400b01,0x280027410b02,0x2f002d410b03,0x390037420b03,0x3f003b420b04,0x4c0047430b05,0x510049430a06,0x57004f440a06,0x5d0052440a07,0x670059450a08,0x6d005b450a09,0x760060460a0a,0x800063470a0b,0x890066480a0c,0x87006648090c,0x8f006c49090d,0x94006c49090e,0x9c00724a090f,0xa000784b090f,0xa400784b0910,0xac007d4c0911,0xb000824d0812,0xb300874e0812,0xb700874e0813,0xbe008c4f0814,0xc50090500815,0xc70095510815,0xc60095510716,0xcc0099520717,0xd2009d530718,0xd800a1540719,0xda00a5550719,0xdd00a555071a,0xd800a956061a,0xda00a956061b,0xdc00ad57061b,0xdf00ad57061c,0xe000b158061c,0xe300b158061d,0xe400b559061d,0xd900b559051d,0xda00b559051e,0xdb00b85a051e,0xcb00b85a041f,0xcb00bc5b041f,0xb800b85a031f,0xb500b559031f,0xb500b559021f,0xb500b559021e,0xb100b158021e,0xad00ad57021d,0xa900a956011d,0xa900a956011c,0xa500a555011c,0xa100a154011b,0x9d009d53011a,0x990099520019,0x950095510019,0x950095510018,0x900090500018,0x8c008c4f0017,0x8700874e0016]
  | 1 => #[0x8700874e0015,0x8200824d0015,0x8200824d0014,0x7d007d4c0014,0x7800784b0013,0x7800784b0012,0x7200724a0012,0x7200724a0011,0x6c006c490011,0x6c006c490010,0x66006648000f,0x5f005f47000f,0x5f005f47000e,0x58005846000d,0x58005846000c,0x50005045000c,0x50005045000b,0x48004844000a,0x3e003e430009,0x3e003e430008,0x3e003e430007,0x330033420006,0x240024410005,0x240024410004,0x240024410003,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x3f0100,0x3e0101,0x3e0102,0x3e0103,0x3d0103,0x3d0104,0x3d0105,0x3d0206,0x3c0207,0x3c0208,0x3c0209,0x3c020a,0x3c020b,0x1300033c020c,0x24000d3c030c,0x2e00123c030d,0x3600153c030e,0x3e00183c030f,0x4d001d3d0310,0x5b00273d0411,0x6100283d0412,0x67002a3e0412,0x6c002a3e0413,0x71002b3e0414,0x7b002b3f0415,0x8700363f0516,0x900036400517,0x980036410518,0x9f0036420519,0xa60040420619,0xae004043061a,0xb4004844061b,0xbb005045061c,0xbd005846061c]
  | 2 => #[0xc9005846071d,0xcb005f47071d,0xcd006648071d,0xd1006648071e,0xd3006c49071e,0xd500724a071e,0xe300784b081f,0xe5007d4c081f,0xe700824d081f,0xe900874e081f,0xf000874e091f,0xf1008c4f091f,0xf3009050091f,0xf5009551091f,0xfb0095510a1f,0xf70095510a1e,0xf90099520a1e,0xf50099520a1d,0xf6009d530a1d,0xfc009d530b1d,0xf7009d530b1c,0xf2009d530b1b,0xee009d530b1a,0xe70099520b19,0xeb0099520c19,0xe60099520c18,0xe10099520c17,0xde0095510c17,0xd90095510c16,0xd70095510d15,0xd50090500d15,0xd00090500d14,0xc8008c4f0d13,0xc3008c4f0d12,0xbb00874e0d11,0xb500874d0e10,0xaf00874d0e0f,0xac00854c0e0f,0xa700844c0e0e,0x9f00814b0e0d,0x96007d4a0e0c,0x8d0079490e0b,0x870076490e0a,0x850075480f0a,0x7b006e470f09,0x75006b470f08,0x6b0063460f07,0x66005f460f06,0x60005a450f06,0x550051440f05,0x4f004c440f04,0x430041430f03,0x3b0039421003,0x350034421002,0x240024411001,0x401000,0x3f1000,0x3e1000,0x3d1001,0x3c1002,0x3c1103,0x3b1103,0x3a1104,0x391105]
  | 3 => #[0x381106,0x371107,0x361108,0x351109,0x35110a,0x34110a,0x33120b,0x32120c,0x31120d,0x30120e,0x30120f,0x2f120f,0x2e1210,0xa00022e1211,0x2d1311,0x1200052c1312,0x34001f2c1313,0x3e00272b1314,0x48002e2a1315,0x58003b2a1316,0x6700452a1317,0x650044291417,0x72004e291418,0x7f0057291419,0x8b005f29141a,0x96006729141b,0xa1006d29141c,0xa4007229151c,0xaf007829151d,0xb3007b2a151d,0xbc00812a151e,0xc000832b151e,0xc400882b161e,0xcd008d2b161f,0xd1008f2c161f,0xd400922d161f,0xd700942e161f,0xda00972f161f,0xdd009930161f,0xe1009d30171f,0xe400a031171f,0xe700a232171f,0xea00a433171f,0xe100a033171e,0xe400a234171e,0xe700a435171e,0xe200a336171d,0xe500a537171d,0xe800a738171d,0xe200a738181c,0xe500aa39181c,0xe000a83a181b,0xdb00a63b181a,0xd600a53c1819,0xd900a73d1819,0xd100a33d1818,0xd400a63e1818,0xce00a53e1917,0xd100a73f1917,0xc900a33f1916,0xc1009f3f1915,0xc500a1401915,0xbd009d401914,0xb8009b411913]
  | 4 => #[0xb00096411912,0xa80091411911,0xab0093421911,0xa4008e421910,0x9c008942190f,0x950085421a0e,0x8d007f421a0d,0x850079421a0c,0x7d0073421a0b,0x75006c421a0a,0x6d0066421a09,0x65005f421a08,0x5d0058421a07,0x550051421a06,0x4d004a421a05,0x3d003b411a04,0x340033411a03,0x340033411b03,0x1e001d401b02,0x110011401b01,0x401b00,0x3f1b00,0x3e1b00,0x3e1b01,0x3d1b02,0x3c1b03,0x3b1b04,0x3a1b05,0x3a1b06,0x391b06,0x381b07,0x371b08,0x361b09,0x361c0a,0x351c0a,0x341c0b,0x331c0c,0x321c0c,0x70002321c0d,0x200016311c0e,0x2e0022301c0f,0x1d00122f1c0f,0x2d00202e1c10,0x4500342e1c11,0x3a002b2d1c11,0x4500342c1c12,0x50003c2b1c13,0x61004a2b1c14,0x5900442a1c14,0x63004b291c15,0x6c0051281c16,0x7a005d281c17,0x740058271c17,0x820063271c18,0x7d005e261c18,0x8d006c261d19,0x880067251d19,0x91006d241d1a,0x990072231d1b,0xa6007b231d1c,0xa10078221d1c,0xae0080221d1d,0xa9007d211d1d,0xb60085211d1e]
  | 5 => #[0xb20082201d1e,0xbe008a201d1f,0xb50085201e1e,0xb90089211e1e,0xad0080211e1d,0xb10084221e1d,0xa4007b221e1c,0xa8007f231e1c,0x9c0076231e1b,0x940070241e1a,0x8b006a251e19,0x90006f261e19,0x880069271e18,0x800063281e17,0x850068291e17,0x7d00622a1e16,0x6f00572a1e15,0x75005c2b1e15,0x6c00562c1e14,0x72005c2d1e14,0x6400502d1e13,0x5b00492e1e12,0x6200502f1e12,0x5a004a301e11,0x520043311e10,0x4a003d321e0f,0x520045331e0f,0x4b003f341e0e,0x38002e341e0d,0x2f0026351e0c,0x3b0032361e0c,0x25001d361e0b,0x190013371e0a,0x2c0025381e0a,0x40001381e09,0x391e08,0x3a1e07,0x3a1e06,0x3b1e06,0x3c1e05,0x3c1e04,0x3d1e03,0x3e1e02,0x3e1e01,0x3f1e00,0x401e00,0x110011401e01,0x1e001e401e02,0x2a0029401e03,0x350033401e04,0x40003d401e05,0x4a0046401e06,0x53004f401e07,0x5d0057401e08,0x660060401e09,0x6f0067401e0a,0x7200683f1d0b,0x7b00703f1d0c,0x8400773f1d0d,0x8d007e3f1d0e,0x9100803e1d0f,0x9a00873e1d10,0x9e008a3d1d11,0xa3008d3c1d12]
  | 6 => #[0xa8008f3b1d13,0xb100963b1d14,0xad00923a1d14,0xb600993a1d15,0xbc009b391d16,0xc1009e381d17,0xc700a1371d18,0xcd00a4361d19,0xc900a1351d19,0xcf00a4341d1a,0xd600a7331d1b,0xdc00aa321d1c,0xd900a7311d1c,0xdf00aa301d1d,0xdc00a82f1d1d,0xd900a52e1d1d,0xe000a72e1c1e,0xdd00a52d1c1e,0xd900a22c1c1e,0xd600a02b1c1e,0xe000a52b1c1f,0xdd00a32a1c1f,0xda00a0291c1f,0xd7009e281c1f,0xd3009b271c1f,0xd00098261c1f,0xcc0095251c1f,0xbe008b241c1e,0xbb0088241b1e,0xaf0080241b1d,0xab007d231b1d,0xa40078241b1c,0x97006f241b1b,0x8b0066241b1a,0x820060251b19,0x870065261b19,0x7a005b261b18,0x7f0060271b18,0x6e0051271a17,0x740056281a17,0x65004b281a16,0x5c0044291a15,0x53003d2a1a14,0x5b00442b1a14,0x4900352b1a13,0x3e002d2c1a12,0x3200232d1a11,0x3e002e2e1a11,0x2400172e1a10,0xd00052f1a0f,0x26001a301a0f,0x30190e,0x31190d,0x32190c,0x33190b,0x34190a,0x35190a,0x351909,0x361908,0x371907,0x381906,0x391905,0x3a1904,0x3b1903]
  | 7 => #[0x3c1803,0x3c1802,0x3d1801,0x3e1800,0x3f1800,0x401800,0x240024411801,0x2b002b411802,0x3d003b421803,0x450043431803,0x4b0049431804,0x580055441705,0x640060451706,0x70006a461707,0x76006f461708,0x810078471709,0x88007d47170a,0x8b008148170a,0x95008949170b,0x9c008d49170c,0x9f00904a170c,0xa600944a170d,0xac00984a170e,0xb6009f4b170f,0xb4009d4b160f,0xbe00a34c1610,0xc400a64c1611,0xcd00ab4d1612,0xd300ad4d1613,0xda00b04d1614,0xdc00b24e1614,0xe300b44e1615,0xe900b64e1616,0xee00b44e1517,0xf400b54e1518,0xfb00b64e1519,0x10100b84e151a,0x10800b94e151b,0x10600b34e141b,0x10c00b44e141c,0x11100b44d141d,0x11500b44c141e,0x11000ad4b131e,0x11500ad4a131f,0x11300ad49131f,0x11100ac48131f,0x10f00ab47131f,0x10c00a547121f,0x10a00a446121f,0x10800a445121f,0x10600a344121f,0x10400a243121f,0xfd00a143121e,0xf7009a42111e,0xf5009941111e,0xec009740111d,0xe900963f111d,0xdf00933e111c,0xd2008a3d101b,0xc800863c101a,0xc000833c1019,0xbd00813b1019,0xb5007e3b1018,0xb2007c3a1018]
  | 8 => #[0xa700743a0f17,0x9b006d390f16,0x930069390f15,0x8b0065390f14,0x830060390f13,0x740056380f12,0x710052380e12,0x68004c380e11,0x5e0046380e10,0x53003e380e0f,0x480035380e0e,0x440034390e0d,0x370029390e0c,0x340025390d0c,0x220017390d0b,0x390d0a,0x3a0d09,0x3a0d08,0x3a0d07,0x3b0d06,0x3b0c05,0x3c0c04,0x3c0c03,0x3d0c03,0x3d0c02,0x3e0c01,0x3e0c00,0x3f0900,0x400800,0xd000d400801,0x280026410802,0x2d002b410803,0x380035420803,0x3d0038420804,0x4a0043430805,0x4e0042430706,0x540048440706,0x590048440707,0x630050450708,0x680050450709,0x71005846070a,0x7a005f47070b,0x83006648070c,0x80006648060c,0x88006c49060d,0x8c006c49060e,0x9400724a060f,0x9700784b060f,0x9b00784b0610,0xa2007d4c0611,0xa400824d0512,0xa700874e0512,0xaa00874e0513,0xb0008c4f0514,0xb50090500515,0xb80095510515,0xb20095510416,0xb60099520417,0xba009d530418,0xbe00a1540419,0xbf00a5550419,0xc100a555041a,0xb000a956031a,0xb000a956031b]
  | 9 => #[0xb000ad57031b,0xb000ad57031c,0xb100b158031c,0xb100b158021d,0xb500b559021d,0xb800b85a021e,0xb800b85a011f,0xbc00bc5b011f,0xb800b85a001f,0xb500b559001f,0xb500b559001e,0xb100b158001e,0xad00ad57001d,0xa900a956001d,0xa900a956001c,0xa500a555001c,0xa100a154001b,0x9d009d53001a,0x6c006c490111,0x6c006c490110,0x66006648010f,0x62005f47010f,0x62005f47010e,0x5e005846010d,0x5d005846010c,0x58005045010c,0x60005045020b,0x58004844020a,0x4f003e430209,0x4c003e430208,0x48003e430207,0x3d0033420206,0x300024410205,0x2e0024410304,0x290024410303,0x1a0015400303,0x130010400302,0xb000a400301,0x400300,0x3f0400,0x3e0401,0x3e0402,0x3e0403,0x3d0403,0x3d0404,0x3d0405,0x3d0506,0x3c0507,0x3c0508,0x3c0509,0x1c000d3c050a,0x30001d3c060b,0x3a00233c060c,0x4300283c060d,0x4b002c3c060e,0x5300303c060f,0x6100363d0610,0x6c003f3d0711,0x7300413d0712,0x7800443e0712,0x7e00453e0713,0x8400463e0714,0x8e00483f0715,0x9900513f0816]
  | 10 => #[0xa30052400817,0xab0053410818,0xb30054420819,0xb8005d420919,0xc0005d43091a,0xc8005d44091b,0xcf005d45091c,0xd1005d46091c,0xdc0067460a1d,0xde0067470a1d,0xe00067480a1d,0xe50067480a1e,0xe7006c490a1e,0xe900724a0a1e,0xf600784b0b1f,0xf8007d4c0b1f,0xfa00824d0b1f,0xfc00874e0b1f,0xfd008c4f0b1f,0x103008c4f0c1f,0x1040090500c1f,0x1060095510c1f,0x1060095510d1e,0x1080099520d1e,0x1030099520d1d,0x105009d530d1d,0x103009d530e1c,0xfe009d530e1b,0xf9009d530e1a,0xf10099520e19,0xf40099520f19,0xef0099520f18,0xe90099520f17,0xe70095510f17,0xe20095510f16,0xdc0095510f15,0xda0091500f15,0xd40091500f14,0xd60098501014,0xce00974f1013,0xc900964f1012,0xc000944e1011,0xb800924d1010,0xb200904d100f,0xb0008e4c100f,0xab00904c110e,0xa2008b4b110d,0x9900864a110c,0x90008049110b,0x8a007c49110a,0x87007948110a,0x7d0071471109,0x77006e471108,0x6c0065461107,0x670061461106,0x62005d451206,0x560053441205,0x50004e441204,0x430042431203,0x3b003a421203,0x350034421202,0x240024411201,0x401200,0x3f1200]
  | 11 => #[0x3f1300,0x3e1300,0x3d1301,0x3c1302,0x3c1303,0x3b1303,0x3a1304,0x391305,0x381306,0x371407,0x361408,0x351409,0x35140a,0x34140a,0x33140b,0x32140c,0x31140d,0x30140e,0x30140f,0x2f150f,0x2e1510,0x2800182e1511,0x1100062d1511,0x2500152c1512,0x3e00292c1513,0x4800302b1514,0x5100372a1515,0x55003b2a1615,0x6500482a1616,0x7200522a1617,0x6c004d291617,0x7a0057291618,0x860060291619,0x92006829161a,0x9d006f29161b,0xa0007329171b,0xab007a29171c,0xb6008129171d,0xb900842a171d,0xc400892a171e,0xc7008c2b171e,0xd100912b171f,0xd700982c181f,0xdb009b2d181f,0xde009d2e181f,0xe1009f2f181f,0xe400a230181f,0xe700a431181f,0xed00aa32191f,0xf000ac33191f,0xe700a833191e,0xea00aa34191e,0xed00ad35191e,0xe700ab36191d,0xea00ad37191d,0xed00af38191d,0xe500ab38191c,0xe800ad39191c,0xe400af3a1a1b,0xdf00ad3b1a1a,0xda00ab3c1a19,0xdd00ae3d1a19,0xd500aa3d1a18,0xd800ac3e1a18]
  | 12 => #[0xd000a83e1a17,0xd300aa3f1a17,0xcb00a63f1a16,0xc300a13f1a15,0xc600a4401a15,0xbe009f401a14,0xc000a2401b14,0xbb009f411b13,0xb3009a411b12,0xab0094411b11,0xae0097421b11,0xa60092421b10,0x9e008c421b0f,0x960086421b0e,0x8e0080421b0d,0x86007a421b0c,0x7e0074421b0b,0x76006d421b0a,0x6e0067421b09,0x660060421b08,0x5e0059421c07,0x560052421c06,0x4e004b421c05,0x3d003c411c04,0x350033411c03,0x1e001d401c02,0x110011401c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3b1c04,0x3a1c05,0x3a1c06,0x391c06,0x381c07,0x371c08,0x361c09,0x361d0a,0x351d0a,0x341d0b,0x331d0c,0x321d0c,0x12000a321d0d,0x25001a311d0e,0x320025301d0f,0x2200172f1d0f,0x3100242e1d10,0x4800372e1d11,0x3e002e2d1d11,0x4900372c1d12,0x53003f2b1d13,0x63004d2b1d14,0x5c00472a1d14,0x66004e291d15,0x6f0055281d16,0x7d0060281d17,0x77005b271d17,0x850066271d18,0x800061261d18,0xc1008e201e1f,0x3b1d06]
  | 13 => #[0x3c1d05,0x3c1d04,0x3d1d03,0x3e1d02,0x3e1d01,0x3f1d00,0x401d00,0x110011401d01,0x1e001d401d02,0x2a0029401d03,0x350033401d04,0x3f003d401d05,0x490046401d06,0x53004e401d07,0x5c0057401d08,0x65005f401d09,0x6e0066401d0a,0xa6008d3b1c13,0xaf00943b1c14,0xac00903a1c14,0xb500963a1c15,0xba0099391c16,0xbf009c381c17,0xc5009e371c18,0xcb00a1361c19,0xc7009e351c19,0xcd00a1341c1a,0xd300a4331c1b,0xd900a7321c1c,0xd600a4311c1c,0xdd00a7301c1d,0xd900a42f1c1d,0xd600a22e1c1d,0xdd00a42e1b1e,0xda00a12d1b1e,0xd7009f2c1b1e,0xd3009c2b1b1e,0xdd00a22b1b1f,0xda009f2a1b1f,0xd7009c291b1f,0xd4009a281b1f,0xd00097271b1f,0xcd0094261b1f,0xc6008e251a1f,0xb70084241a1e,0xac007c241a1d,0xa80079231a1d,0xa00074241a1c,0x91006824191b,0x84005e24191a,0x7c0059251919,0x81005e261919,0x730053261918,0x790058271918,0x6b004d271917,0x710053281917,0x620047281916,0x590040291915,0x4f00392a1914,0x54003d2b1814,0x41002d2b1813,0x3600242c1812,0x29001a2d1811,0x3700262e1811]
  | 14 => #[0x17000b2e1810,0x2f180f,0x1c001030180f,0x30180e,0x31180d,0x32180c,0x32170c,0x33170b,0x34170a,0x35170a,0x351709,0x361708,0x371707,0x381706,0x391705,0x3a1704,0x3b1703,0x3c1703,0x3c1702,0x3d1601,0x3e1600,0x3f1600,0x401600,0x240024411601,0x2b002a411602,0x3c003b421603,0x440043431603,0x4b0049431604,0x580055441605,0x64005f451606,0x63005f451506,0x6f0069461507,0x75006e461508,0x800076471509,0x86007b47150a,0x8a007f48150a,0x94008649150b,0x9a008a49150c,0x9d008d4a150c,0xa400914a150d,0xa900924a140e,0xb200984b140f,0xbb009e4c1410,0xc100a04c1411,0xca00a54d1412,0xd000a74d1413,0xd700a94d1414,0xd900aa4e1414,0xdd00a84e1315,0xe400a94e1316,0xea00aa4e1317,0xf000ab4e1318,0xf600ac4e1319,0xfa00a64e121a,0x10000a74e121b,0x10600a74e121c,0x10b00a74d121d,0x10800a04d111d,0x10c00a04c111e,0x10a00a04b111e,0x10e00a04a111f,0x10c009f49111f,0x108009849101f,0x106009848101f]
  | 15 => #[0x104009747101f,0x102009746101f,0x100009645101f,0xfa008f440f1f,0xf8008e430f1f,0xf2008e430f1e,0xf0008d420f1e,0xee008c410f1e,0xe5008b400f1d,0xe10084400e1d,0xde00833f0e1d,0xd500813e0e1c,0xcb007e3d0e1b,0xc1007b3c0e1a,0xbd00743c0d1a,0xb600733c0d19,0xb200713b0d19,0xab006f3b0d18,0xa8006c3a0d18,0xa0006a3a0d17,0x940064390d16,0x89005b390c15,0x810057390c14,0x790053390c13,0x6b004a380c12,0x5e003f380b11,0x540039380b10,0x490032380b0f,0x3d0029380b0e,0x3a0028390b0d,0x2c001d390b0c,0xc0004390a0b,0x390a0a,0x3a0a09,0x3a0a08,0x3a0a07,0x3b0a06,0x3b0a05,0x3c0904,0x3c0903,0x3d0903,0x3d0902,0x3e0901,0x3e0900,0x3f0600,0x400500,0xc000b400501,0x260024410502,0x2b0027410503,0x360033420503,0x3a0033420504,0x47003e430505,0x4a003e430406,0x500048440406,0x540048440407,0x5e0050450408,0x620050450409,0x6a005846040a,0x72005f47040b,0x7a006648040c,0x76006648030c,0x7d006c49030d,0x7f006c49030e,0x8600724a030f]
  | 16 => #[0x8900784b030f,0x8c00784b0310,0x86007d4c0211,0x8900824d0212,0x8b00874e0212,0x8c00874e0213,0x8e008c4f0214,0x900090500215,0x950095510215,0x950095510116,0x990099520117,0x9d009d530118,0xa100a1540119,0xa500a5550119,0xa500a555001a,0xa900a956001a,0xa900a956001b,0xad00ad57001b,0xad00ad57001c,0xb100b158001c,0xb100b158001d,0xb500b559001d,0xb800b85a001e,0xbc00bc5b001f,0x990099520219,0x950095510219,0x950095510218,0x900090500218,0x8f008c4f0217,0x8e00874e0216,0x8d00874e0215,0x9c00824d0315,0x9a00824d0314,0x98007d4c0314,0x9300784b0313,0x9000784b0312,0x8e00724a0312,0x9200724a0411,0x8f006c490411,0x8b006c490410,0x85006648040f,0x81005f47040f,0x7d005f47040e,0x76005846040d,0x72005846040c,0x6d005045040c,0x6d005045050b,0x63004844050a,0x59003e430509,0x55003e430508,0x50003e430507,0x440035420506,0x460039420606,0x380030410605,0x32002c410604,0x2c0029410603,0x1e001b400603,0x160014400602,0xc000c400601,0x400600,0x3f0700,0x3e0701,0x3e0702,0x3e0703]
  | 17 => #[0x3d0703,0x3d0704,0x3d0705,0x3d0806,0x3c0807,0x3c0808,0x1e00133c0809,0x2d001f3c080a,0x3c002b3c090b,0x4600323c090c,0x4f00383c090d,0x58003d3c090e,0x6000413c090f,0x6e00493d0910,0x7800523d0a11,0x7f00543d0a12,0x8400583e0a12,0x8b005a3e0a13,0x91005c3e0a14,0x9c005f3f0a15,0xa600673f0b16,0xb0006a400b17,0xb9006c410b18,0xc1006d420b19,0xc9006e430b1a,0xce0076430c1a,0xd60077440c1b,0xde0077450c1c,0xe00078460c1c,0xe60078460c1d,0xec0080470d1d,0xee0080480d1d,0xf40081480d1e,0xf60081490d1e,0xf800814a0d1e,0x10000814b0d1f,0x10400894b0e1f,0x10600894c0e1f,0x10800894d0e1f,0x10a00894e0e1f,0x10c008c4f0e1f,0x11000914f0f1f,0x1120091500f1f,0x1140095510f1f,0x10e0095510f1e,0x1100099520f1e,0x114009952101e,0x10e009952101d,0x110009d53101d,0x10a009d53101c,0x10700a153111b,0x10200a153111a,0xfa00a1521119,0xf400a1521118,0xee00a1521117,0xec00a0511117,0xe800a6511216,0xe200a6511215,0xe000a5501215,0xda00a4501214,0xd200a24f1213,0xcc00a04f1212,0xc4009d4e1211,0xc500a14e1311]
  | 18 => #[0xbd009d4d1310,0xb7009a4d130f,0xb400984c130f,0xae00954c130e,0xa500904b130d,0x9c008a4a130c,0x92008349130b,0x8c007f49130a,0x89007d48140a,0x7f0075471409,0x790071471408,0x6e0068461407,0x680063461406,0x63005e451406,0x570054441405,0x51004f441404,0x440042431403,0x3c003a421403,0x350035421402,0x240024411501,0x401500,0x3f1500,0x3e1500,0x3d1501,0x3c1502,0x3c1503,0x3b1503,0x3a1504,0x391605,0x381606,0x371607,0x361608,0x351609,0x35160a,0x34160a,0x33160b,0x32160c,0x31160d,0x30170e,0x14000a30170f,0x2f170f,0xb00032e1710,0x3200222e1711,0x2300142d1711,0x3100202c1712,0x4700322c1713,0x5000392b1714,0x59003f2a1715,0x68004b2a1716,0x79005a2a1817,0x730055291817,0x81005e291818,0x8d0067291819,0x98007029181a,0xa4007729181b,0xaf007e29181c,0xb2008229191c,0xbc008929191d,0xc0008c2a191d,0xca00922a191e,0xcd00942b191e,0xd7009a2b191f,0xdb009c2c191f,0xde009f2d191f]
  | 19 => #[0xe100a32d1a1f,0xe400a52e1a1f,0xe700a72f1a1f,0xea00aa301a1f,0xed00ac311a1f,0xf000ae321a1f,0xf300b0331a1f,0xea00ac331a1e,0xed00ae341a1e,0xf200b4351b1e,0xec00b2361b1d,0xef00b4371b1d,0xf200b7381b1d,0xe900b2381b1c,0xec00b5391b1c,0xe700b33a1b1b,0xe100b13b1b1a,0xdc00af3c1b19,0xdf00b13d1b19,0xd700ad3d1b18,0xda00af3e1b18,0xd300ad3e1c17,0xd700b03f1c17,0xce00ab3f1c16,0xc600a63f1c15,0xca00a9401c15,0xc200a4401c14,0xbc00a1411c13,0xb4009c411c12,0xac0096411c11,0xaf0099421c11,0xa70094421c10,0x9f008e421c0f,0x970088421c0e,0x8f0082421c0d,0x87007b421c0c,0x7f0075421c0b,0x77006e421c0a,0x6f0068421c09,0x660061421c08,0x5f005a421d07,0x560053421d06,0x4e004b421d05,0x3e003c411d04,0x350034411d03,0x3e1d00,0x3d1d02,0x3c1d03,0x3b1d04,0x3a1d05,0x3a1d06,0x391d06,0x381d07,0x371d08,0x361d09,0x4b003a2c1e12,0x5600422b1e13,0x6600502b1e14,0x5f004a2a1e14,0x680051291e15,0x710058281e16,0x7a005e271e17,0x830064261e18,0x7a005f2a1d16]
  | 20 => #[0x6c00542a1d15,0x72005a2b1d15,0x6a00542c1d14,0x7000592d1d14,0x62004d2d1d13,0x5900472e1d12,0x60004d2f1d12,0x580047301d11,0x500041311d10,0x48003a321d0f,0x500042331d0f,0x49003c341d0e,0x36002c341d0d,0x2c0023351d0c,0x390030361d0c,0x22001a361d0b,0x15000f371d0a,0x2a0023381d0a,0x381d09,0x391d08,0x3a1d07,0x290028401c03,0x340033401c04,0x3f003c401c05,0x490045401c06,0x52004e401c07,0x5c0056401c08,0x65005e401c09,0x6e0065401c0a,0x7100673f1c0b,0x7a006f3f1c0c,0x8300763f1c0d,0x8c007d3f1c0e,0x90007f3e1c0f,0x9800863e1c10,0x9d00883d1c11,0xa2008b3c1c12,0xa5008b3b1b13,0xae00913b1b14,0xaa008e3a1b14,0xb300943a1b15,0xb80096391b16,0xbd0099381b17,0xc3009c371b18,0xc8009e361b19,0xc5009b351b19,0xcb009e341b1a,0xd100a1331b1b,0xd700a3321b1c,0xd1009d311a1c,0xd700a0301a1d,0xd4009d2f1a1d,0xd1009b2e1a1d,0xda00a02e1a1e,0xd7009e2d1a1e,0xd4009b2c1a1e,0xd000982b1a1e,0xda009e2b1a1f,0xd7009b2a1a1f,0xd40099291a1f,0xd1009529191f,0xcd009228191f,0xca008f27191f,0xc6008c26191f]
  | 21 => #[0xc3008925191f,0xb4008024191e,0xb1007c24181e,0xa5007424181d,0xa1007123181d,0x9a006c24181c,0x8d006424181b,0x80005a24181a,0x7c005624171a,0x740051251719,0x7a0056261719,0x6c004b261718,0x720051271718,0x630045271717,0x6a004b281717,0x5a003f281716,0x510038291715,0x4700312a1714,0x3d00292b1713,0x2c001a2c1612,0x1c000e2d1611,0x2d001d2e1611,0x2e1610,0x2f160f,0x7000130160f,0x30160e,0x34150a,0x35150a,0x351509,0x361508,0x371507,0x381506,0x391505,0x3c1403,0x3c1402,0x3d1401,0x3e1400,0x3f1400,0x401400,0x240024411401,0x2b002a411402,0x4a0047431304,0x570053441305,0x62005e451306,0x6e0067461307,0x74006c461308,0x7e0074471309,0x84007847130a,0x88007c48130a,0x97008549120c,0x9a00884a120c,0xa0008b4a120d,0xa6008e4a120e,0xaf00934b120f,0xb800974c1210,0xbe009a4c1211,0xc500994d1112,0xcb009a4d1113,0xd1009b4d1114,0xd3009c4e1114,0xd9009d4e1115,0xdf009e4e1116,0xe5009e4e1117,0xeb009f4e1118]
  | 22 => #[0xe900984e1018,0xee00984e1019,0xf400994e101a,0xfa00994e101b,0x10000994e101c,0xfd00914e0f1c,0x10100914d0f1d,0x10400914c0f1e,0xff00894b0e1e,0x10200894a0e1f,0x1000089490e1f,0xfe0089480e1f,0xf80080470d1f,0xf60080460d1f,0xf40080450d1f,0xf20080440d1f,0xf0007f430d1f,0xe50077430c1e,0xe30077420c1e,0xe10076410c1e,0xd80075400c1d,0xd0006d3f0b1d,0xc7006b3e0b1c,0xbe00693d0b1b,0xb400673c0b1a,0xa9005f3c0a19,0xa5005d3b0a19,0x9f005b3b0a18,0x9b00593a0a18,0x9400573a0a17,0x880052390a16,0x810050390a15,0x7c0049390915,0x750046390914,0x6d0043390913,0x5e003a380912,0x550035380911,0x460029380810,0x3a002238080f,0x2d001838080e,0x2c001939080d,0x19000b39080c,0x39070b,0x39070a,0x3a0709,0x3a0708,0x3a0707,0x3b0706,0x3b0705,0x3c0604,0x3c0603,0x3d0603,0x3d0602,0x3e0601,0x3e0600,0x3f0200,0x400200,0xa0009400201,0x240024410202,0x280024410203,0x330033420203,0x360033420204,0x42003e430205,0x41003e430106]
  | 23 => #[0x480048440106,0x4a0048440107,0x520050450108,0x540050450109,0x5a005846010a,0x5f005f47010b,0x66006648000c,0x6c006c49000d,0x6c006c49000e,0x7200724a000f,0x7800784b000f,0x7800784b0010,0x7d007d4c0011,0x8200824d0012,0x8700874e0012,0x8700874e0013,0x8c008c4f0014,0x900090500015,0x950095510015,0x950095510016,0x990099520017,0x9d009d530018,0xa100a1540019,0xa500a5550019,0xb800b85a021f,0xb500b559031e,0xb100b158031e,0xb100ad57031d,0xc700ad57041d,0xc600a956041d,0xc500a956041c,0xc400a555041c,0xc100a154041b,0xbe009d53041a,0xc50099520519,0xc30095510519,0xc00095510518,0xbe0090500518,0xb9008c4f0517,0xba00874e0616,0xb600874e0615,0xb400824d0615,0xb000824d0614,0xad007d4c0614,0xa700784b0613,0xa300784b0612,0xa000724a0612,0xa000724a0711,0x9c006c490711,0x98006c490710,0x90006648070f,0x8d005f47070f,0x88005f47070e,0x80005846070d,0x7b005846070c,0x77005045070c,0x74005345080b,0x6a005044080a,0x5f004c430809,0x5a004a430808,0x540048430807,0x48003f420806,0x490041420906,0x3b0035410905]
  | 24 => #[0x350031410904,0x2e002c410903,0x21001f400903,0x180017400902,0xd000d400901,0x400900,0x3f0a00,0x3e0a01,0x3e0a02,0x3e0a03,0x3d0a03,0x3d0a04,0x3d0a05,0x3d0b06,0x3c0b07,0x1800103c0b08,0x2a001f3c0b09,0x37002a3c0b0a,0x4200333c0b0b,0x4c003a3c0b0c,0x4f003d3c0c0c,0x5800443c0c0d,0x6100493c0c0e,0x69004f3c0c0f,0x7700583d0c10,0x7e005b3d0c11,0x8100603d0d11,0x8800633d0d12,0x8d00673e0d12,0x94006a3e0d13,0x9b006d3e0d14,0xa600713f0d15,0xad00733f0d16,0xba007d400e17,0xc30080410e18,0xcc0082420e19,0xd50084430e1a,0xe1008c440f1b,0xea008e450f1c,0xec008e460f1c,0xf2008f460f1d,0xf4008f470f1d,0xf60090480f1d,0x100009748101e,0x102009849101e,0x10400984a101e,0x10c00994b101f,0x10e00994c101f,0x11400a04d111f,0x11600a14e111f,0x11800a14f111f,0x11900a150111f,0x11b00a151111f,0x11f00a951121f,0x11900a851121e,0x11a00a952121e,0x11400a852121d,0x11600a953121d,0x11900b053131d,0x11300b053131c,0x10d00af53131b,0x10700af53131a,0xff00ae521319,0x10100b4521419]
  | 25 => #[0xfb00b4521418,0xf500b3521417,0xf200b2511417,0xec00b1511416,0xe600b0511415,0xe400af501415,0xde00ad501414,0xd500aa4f1413,0xd100ac4f1512,0xc800a74e1511,0xbf00a24d1510,0xb900a04d150f,0xb6009d4c150f,0xb0009a4c150e,0xa700944b150d,0x9e008f4a160c,0x95008849160b,0x8e008349160a,0x8b008048160a,0x800077471609,0x7a0073471608,0x6f0069461607,0x690064461606,0x51004f441604,0x3d003b421703,0x360035421702,0x240024411701,0x401700,0x3f1700,0x3e1700,0x3d1701,0x381806,0x371807,0x361808,0x351809,0x35180a,0x34180a,0x33180b,0x2f190f,0x1e00122e1910,0x3b002a2e1911,0x2e001e2d1911,0x3a00292c1912,0x4e003a2c1913,0x5700402b1914,0x6000472a1915,0x6f00532a1916,0x7c005d2a1917,0x770058291917,0x840062291918,0x870065291a18,0x93006f291a19,0x9f0077291a1a,0xaa007f291a1b,0xb50086291a1c,0xbf008c291a1d,0xc3008f2a1a1d,0xd000992a1b1e,0xe100a42c1b1f,0xe400a72d1b1f,0xe700a92e1b1f,0xea00ab2f1b1f,0xed00ae301b1f,0xf000b0311b1f]
  | 26 => #[0xf500b6321c1f,0xf800b8331c1f,0xef00b3331c1e,0xf200b6341c1e,0xf500b8351c1e,0xef00b6361c1d,0xf200b8371c1d,0xf400ba381c1d,0xec00b6381c1c,0xef00b8391c1c,0xe900b63a1c1b,0xe300b43b1c1a,0xde00b13c1c19,0xe100b43d1c19,0xd900af3d1c18,0xdc00b23e1c18,0xd500b03e1d17,0xd800b23f1d17,0xd000ad3f1d16,0xc800a83f1d15,0xcb00ab401d15,0xc300a6401d14,0xbe00a3411d13,0xb6009e411d12,0xad0098411d11,0xb0009b421d11,0xa80095421d10,0xa0008f421d0f,0x980089421d0e,0x900083421d0d,0x88007d421d0c,0x800076421d0b,0x78006f421d0a,0x6f0068421d09,0x670061421d08,0x3e1e00,0x3d1e02,0x3c1e03,0x3b1e04,0x3a1e05,0x391e06,0x381e07,0x371e08,0x361e09,0x361e0a,0x351e0a,0x341e0b,0x331e0c,0x321e0c,0x18000f321e0d,0x28001e311e0e,0x350029301e0f,0x27001b2f1e0f,0x3500272e1e10,0x4a003a2e1e11,0x4100312d1e11,0x820065291d17,0x4e0040331c0f,0x47003a341c0e,0x340029341c0d,0x2a0021351c0c,0x37002e361c0c,0x1f0017361c0b,0x11000b371c0a]
  | 27 => #[0x280021381c0a,0x381c09,0x391c08,0x3a1c07,0x3b1c06,0x3c1c05,0x3c1c04,0x3d1c03,0x3e1c02,0x290028401b03,0x340032401b04,0x3e003c401b05,0x480044401b06,0x52004d401b07,0x5b0055401b08,0x64005d401b09,0x6d0064401b0a,0x7000663f1b0b,0x79006d3f1b0c,0x8200743f1b0d,0x8a007b3f1b0e,0x8e007d3e1b0f,0x8d007c3e1a0f,0x9600823e1a10,0x9a00843d1a11,0x9f00873c1a12,0xa300893b1a13,0xac008f3b1a14,0xa8008b3a1a14,0xb100913a1a15,0xb60094391a16,0xbb0096381a17,0xc10099371a18,0xbf0096371918,0xc40098361919,0xc00095351919,0xc6009834191a,0xcc009a33191b,0xd2009c32191c,0xce009a31191c,0xd4009c30191d,0xd1009a2f191d,0xce00972e191d,0xd400982e181e,0xd100962d181e,0xce00932c181e,0xca00902b181e,0xd400962b181f,0xd100932a181f,0xcd009029181f,0xca008e28181f,0xc6008928171f,0xc3008727171f,0xbf008426171f,0xbc008125171f,0xad007724171e,0x9e006c24161d,0x99006823161d,0x92006424161c,0x86005b24161b,0x78005224161a,0x70004d251619,0x6c0048251519,0x72004d261519]
  | 28 => #[0x640042261518,0x6a0048271518,0x5b003d271517,0x620043281517,0x520036281516,0x48002f291515,0x3e00282a1514,0x43002c2b1414,0x2d00192b1413,0x1d000e2c1412,0x2d1411,0x2100122e1411,0x2e1410,0x2f140f,0x32130c,0x33130b,0x34130a,0x35130a,0x351309,0x361308,0x371307,0x391205,0x3a1204,0x3b1203,0x3c1203,0x3c1202,0x3d1201,0x3e1200,0x401100,0x240024411101,0x2a0029411102,0x3b0039421103,0x430042431103,0x490046431104,0x560052441105,0x61005c451106,0x720069461108,0x7c0070471009,0x82007347100a,0x86007748100a,0x8f007d49100b,0x95008049100c,0x9800834a100c,0x9e00864a100d,0xa400884a100e,0xad008c4b100f,0xab00884b0f0f,0xb4008b4c0f10,0xb9008c4c0f11,0xc2008e4d0f12,0xc7008f4d0f13,0xcd008f4d0f14,0xcf00904e0f14,0xd200894e0e15,0xd800894e0e16,0xdd00894e0e17,0xe300894e0e18,0xe900894e0e19,0xe500874e0d19,0xeb00874e0d1a,0xf000874e0d1b,0xf500874e0d1c,0xf900824d0d1d,0xf400824d0c1d]
  | 29 => #[0xf8007d4c0c1e,0xf600784b0c1e,0xf100784b0b1e,0xf400724a0b1f,0xf20070490b1f,0xf00070480b1f,0xee0070470b1f,0xe80067470a1f,0xe60067460a1f,0xe40067450a1f,0xe20066440a1f,0xe00066430a1f,0xda0066430a1e,0xd2005d42091e,0xd0005d41091e,0xc8005c40091d,0xc5005c3f091d,0xb700523e081c,0xae00513d081b,0xa500503c081a,0x9900463c0719,0x9500453b0719,0x8f00443b0718,0x8a00423a0718,0x8400413a0717,0x79003d390716,0x72003b390715,0x6b0033390615,0x640031390614,0x5c002e390613,0x4d0026380612,0x430021380611,0x2f0013380510,0x20000b38050f,0x38050e,0x8000139050d,0x39050c,0x39040b,0x39040a,0x3a0409,0x3a0408,0x3a0407,0x3b0406,0x3b0405,0x3c0304,0x3c0303,0x3d0303,0x3d0302,0x3e0301,0x3e0300,0x240024410002,0x330033420003,0x330033420004,0x3e003e430005,0x3e003e430006,0x480048440006,0x480048440007,0x500050450008,0x500050450009,0x58005846000a,0x5f005f47000b,0xa500a555021a,0xa900a956021a,0xa900a956021b]
  | 30 => #[0xad00ad57021b,0xad00ad57021c,0xb100b158021c,0xb500b559031d,0xb800b85a031e,0xca00b85a041e,0xdd00b85a051f,0xdc00b559051f,0xe900b559061f,0xe600b559061e,0xe500b158061e,0xe100ad57061d,0xea00ad57071d,0xe800a956071d,0xe500a956071c,0xe400a555071c,0xde00a154071b,0xd9009d53071a,0xd90099520819,0xd70095510819,0xd30095510818,0xd10090500818,0xca008c4f0817,0xc800874e0916,0xc300874e0915,0xc100824d0915,0xbc00824d0914,0xba007d4c0914,0xb200784b0913,0xae00784b0912,0xab00724a0912,0xa900724a0a11,0xa6006c490a11,0xa0006c490a10,0x980066480a0f,0x950066470a0f,0x8f0065470a0e,0x860063460a0d,0x810062460a0c,0x7d0060450a0c,0x790062450b0b,0x6f005d440b0a,0x640055430b09,0x5e0052430b08,0x58004e430b07,0x4b0044420b06,0x3d0038410b05,0x370033410c04,0x2f002d410c03,0x230021400c03,0x190018400c02,0xe000e400c01,0x400c00,0x3f0c00,0x3f0d00,0x3e0d01,0x3e0d02,0x3e0d03,0x3d0d03,0x3d0d04,0x3d0d05,0x3d0d06,0xa00063d0e06,0x3c0e07]
  | 31 => #[0x22001a3c0e08,0x3100283c0e09,0x3e00333c0e0a,0x49003b3c0e0b,0x5300433c0e0c,0x5f004d3c0f0d,0x6800533c0f0e,0x7000593c0f0f,0x7e00633d0f10,0x8600673d0f11,0x8e006c3d0f12,0x92006f3e0f12,0x9c00773e1013,0xa3007a3e1014,0xae00803f1015,0xb500833f1016,0xc00088401017,0xc9008b411018,0xcc0090411118,0xd60094421119,0xdf009743111a,0xe8009944111b,0xf1009b45111c,0xf3009c46111c,0xfc00a346121d,0xff00a447121d,0x10100a448121d,0x10700a548121e,0x10900a649121e,0x10b00a64a121e,0x11700ae4b131f,0x11900ae4c131f,0x11b00ae4d131f,0x11d00af4e131f,0x11e00af4f131f,0x12200b64f141f,0x12300b650141f,0x12500b651141f,0x11f00b651141e,0x12100b652141e,0x11d00bd52151d,0x11f00bd53151d,0x11800bd53151c,0x11200bc53151b,0x10c00bc53151a,0x10e00c153161a,0x10500bf521619,0xff00be521618,0xf900bd521617,0xf600bc511617,0xf000ba511616,0xea00b9511615,0xe700b7501615,0xe100b5501614,0xe300b8501714,0xda00b44f1713,0xd400b24f1712,0xcb00ad4e1711,0xc200a74d1710,0xbb00a44d170f,0xb800a14c170f,0xb2009e4c170e,0xa900974b170d,0x90008549180a]
  | 32 => #[0x8c008248180a,0x820079471809,0x7b0074471808,0x70006b461807,0x6a0066461806,0x650061451806,0x590056441805,0x520050441804,0x360035421802,0x240024411901,0x401900,0x3f1900,0x3e1900,0x3d1901,0x3c1902,0x3c1903,0x351a09,0x351a0a,0x341a0a,0x331a0b,0x321a0c,0x311a0d,0x301a0e,0x5500402c1b13,0x5e00472b1b14,0x66004e2a1b15,0x7500592a1b16,0x8200642a1b17,0x7d005f291b17,0x8a0069291b18,0x960072291b19,0xa1007a291b1a,0xad0082291b1b,0xb80089291b1c,0xba008d291c1c,0xc50094291c1d,0xc900972a1c1d,0xd3009d2a1c1e,0xe300a82c1c1f,0xe600aa2d1c1f,0xea00ad2e1c1f,0xed00af2f1c1f,0xef00b1301c1f,0xf200b4311c1f,0xf800b9321d1f,0xfb00bc331d1f,0xf200b7331d1e,0xf400b9341d1e,0xf700bb351d1e,0xf100b9361d1d,0xf400bb371d1d,0xf700bd381d1d,0xee00b9381d1c,0xf100bb391d1c,0xeb00b93a1d1b,0xe500b73b1d1a,0xe000b43c1d19,0xe300b73d1d19,0xda00b23d1d18,0xde00b53e1d18,0xaa0097421e10,0xa10091421e0f,0x99008b421e0e,0x910084421e0d]
  | 33 => #[0x89007e421e0c,0x810077421e0b,0x780070421e0a,0x700069421e09,0x670062421e08,0x5f005b421e07,0x570053421e06,0x4e004c421e05,0x3e003c411e04,0x350034411e03,0xa20078231c1c,0x96006f231c1b,0x8e0069241c1a,0x850064251c19,0x8a0068261c19,0x7f0062291c17,0x77005c2a1c16,0x6900512a1c15,0x6f00572b1c15,0x6700512c1c14,0x6e00572d1c14,0x5f004a2d1c13,0x5600442e1c12,0x5e004b2f1c12,0x560045301c11,0x4e003e311c10,0x450038321c0f,0x4c003e331b0f,0x440038341b0e,0x310026341b0d,0x27001e351b0c,0x35002b361b0c,0x1c0014361b0b,0xb0006371b0a,0x25001e381b0a,0x381b09,0x391b08,0x3a1b07,0x3b1b06,0x3c1b05,0x3c1b04,0x3d1b03,0x3e1b02,0x3e1a01,0x3f1a00,0x401a00,0x110010401a01,0x1d001d401a02,0x290028401a03,0x340032401a04,0x3e003b401a05,0x480044401a06,0x51004c401a07,0x5a0054401a08,0x62005b401909,0x6b006240190a,0x6e00643f190b,0x77006b3f190c,0x7f00713f190d,0x8800783f190e,0x8c007a3e190f,0x9400803e1910,0x9900823d1911,0x9d00843c1912]
  | 34 => #[0xa000843b1813,0xa8008a3b1814,0xa400863a1814,0xad008c3a1815,0xb2008e391816,0xb70090381817,0xbc0093371818,0xc20095361819,0xbc008e351719,0xc1009134171a,0xc7009333171b,0xcc009532171c,0xc9009231171c,0xcf009430171d,0xcb00922f171d,0xc8008f2e171d,0xd100942e171e,0xce00922d171e,0xc7008b2c161e,0xca008a2a161f,0xc6008829161f,0xc3008528161f,0xbf008227161f,0xbb007e27151f,0xb8007b26151f,0xb4007825151f,0xa5006e24151e,0xa1006924141e,0x96006224141d,0x91005e23141d,0x8a005b24141c,0x7d005224141b,0x6b004324131a,0x62003e251319,0x690044261319,0x5a0039261318,0x61003f271318,0x510033271317,0x590039281317,0x48002c281316,0x38001f291215,0x2b00162a1214,0x3900212b1214,0x1c000b2b1213,0x2c1212,0x2d1211,0x2e1110,0x2f110f,0x30110f,0x30110e,0x31110d,0x32110c,0x33110b,0x361008,0x371007,0x381006,0x391005,0x3a1004,0x3b1003,0x3c1003,0x3d0f01,0x3e0f00,0x3f0f00,0x400f00]
  | 35 => #[0x240024410f01,0x2a0029410f02,0x3a0039420f03,0x480045430e04,0x540050440e05,0x600059450e06,0x6a0062460e07,0x700065460e08,0x7a006d470e09,0x80006f470e0a,0x840073480e0a,0x8c0076490d0b,0x910077490d0c,0x95007a4a0d0c,0x9a007b4a0d0d,0x9f007c4a0d0e,0xa8007e4b0d0f,0xb000804c0d10,0xb500804c0d11,0xb3007d4c0c11,0xbb00824d0c12,0xc000824d0c13,0xc500824d0c14,0xc800874e0c14,0xcd00874e0c15,0xca00874e0b15,0xcf00874e0b16,0xd400874e0b17,0xd900874e0b18,0xde00874e0b19,0xdf00874e0a1a,0xe300874e0a1b,0xe800874e0a1c,0xeb00824d0a1d,0xe500824d091d,0xe7007d4c091e,0xe500784b091e,0xe800724a091f,0xe100724a081f,0xdf006c49081f,0xdd006648081f,0xdb005f47081f,0xd3005f47071f,0xd1005846071f,0xcf005045071f,0xcd004a44071f,0xcb004a43071f,0xc7004a43071e,0xbc004042061e,0xba004041061e,0xb3004040061d,0xb000403f061d,0x9f00363e051c,0x9700353d051b,0x8e00343c051a,0x80002a3c0419,0x7b00293b0419,0x7600293b0418,0x7200273a0418,0x6c00273a0417,0x610023390416,0x5a0022390415,0x4e0018390315,0x480016390314]
  | 36 => #[0x400014390313,0x2c000c380312,0x380211,0x380210,0x38020f,0x38020e,0x39020d,0x39020c,0x39010b,0x39010a,0x3a0109,0x3a0108,0x3a0107,0x3b0106,0x3b0005,0x3c0004,0x3c0003,0x3d0003,0x3d0002,0x3e0001,0x3e0000,0x240024410b01,0x470043430b04,0x5d0054450a06,0x620056450a07,0x6c005d460a08,0x760062470a09,0x7b0063470a0a,0x7f0066480a0a,0x840066480a0b,0x8c006c490a0c,0x8e00724a090c,0x9300724a090d,0x9b00784b090e,0xa3007d4c090f,0xaa00824d0910,0xb200874e0911,0xb6008c4f0812,0xbc0090500813,0xc10090500814,0xc30095510814,0xc90099520815,0xcb009d530716,0xcf009d530717,0xd100a1540717,0xd400a1540718,0xd600a5550718,0xdc00a9560719,0xdf00a956071a,0xd900ad57061a,0xca00b559041f,0xc900b158041f,0xb100b158031f,0xb100ad57031f,0xa900a956021f,0xa900a956021e,0xa500a555021e,0xa100a154021e,0xa100a154021d,0x9d009d53021d,0x99009952011d,0x99009952011c,0x95009551011c,0x90009050011b]
  | 37 => #[0x8c008c4f011a,0x8700874e0019,0x8200824d0019,0x7d007d4c0018,0x7800784b0017,0x7200724a0016,0x7200724a0015,0x6c006c490015,0x6c006c490014,0x660066480014,0x660066480013,0x5f005f470012,0x580058460012,0x580058460011,0x500050450010,0x50005045000f,0x48004844000f,0x48004844000e,0x3e003e43000d,0x3e003e43000c,0x33003342000b,0x33003342000a,0x240024410009,0x240024410008,0x240024410007,0x240024410006,0x400006,0x400005,0x400004,0x3f0101,0x3f0102,0x3f0103,0x3f0104,0x3f0105,0x17000b3f0206,0x20000f3f0207,0x2700113f0208,0x2e00133f0209,0x3400143f020a,0x3900153f020b,0x3f00153f020c,0x4f002140030c,0x53002140030d,0x58002140030e,0x5d002140030f,0x62002441030f,0x660024410310,0x71002c410411,0x760033420411,0x7a0033420412,0x82003e430413,0x86003e430414,0x890048440414,0x8d0048440415,0x900050450415,0x9b0050450516,0xa20058460517,0xa8005f470518,0xaf0066480519,0xb9006c490619,0xbc006c49061a,0xbf00724a061a,0xc200724a061b,0xc500784b061b]
  | 38 => #[0xc800784b061c,0xca007d4c061c,0xd800824d071d,0xda00874e071d,0xdf008c4f071e,0xe1009050071e,0xe3009551071e,0xee009551081f,0xf0009952081f,0xf2009d53081f,0xf300a154081f,0xfa00a154091f,0xfc00a555091f,0xfe00a956091f,0x10400a9560a1f,0x10000a9560a1e,0xfc00a9560a1d,0x10100a9560b1d,0xfd00a9560b1c,0xf800a9560b1b,0xf200a5550b1a,0xed00a5550b19,0xf100a5550c19,0xef00a1540c19,0xea00a1540c18,0xe3009d530c17,0xde009d530c16,0xda0099520d15,0xd20095510d14,0xca0090500d13,0xc50090500d12,0xbe008c4f0d11,0xb800884e0e10,0x9900804b0e0c,0x480045430f04,0x2a0029411002,0x361109,0x34120b,0x33120c,0x32120d,0x32120e,0x31120f,0x2b001a311210,0x340021301211,0x390026301311,0x4a0035301312,0x41002c2f1312,0x5200392f1313,0x6000442f1314,0x6600482e1315,0x7300522e1316,0x7e005a2e1317,0x82005e2e1417,0x8d00652e1418,0x97006c2e1419,0xa100722e141a,0xab00782e141b,0xaf007b2f141b,0xb800802f141c,0xbc00842f151c,0xc8008c30151d,0xcc008e31151d,0xd4009331151e,0xd8009532151e]
  | 39 => #[0xde009c33161e,0xe7009f33161f,0xea00a134161f,0xed00a335161f,0xef00a536161f,0xf200a737161f,0xf500a938161f,0xfb00af39171f,0xfe00b13a171f,0x10000b33b171f,0xf800b03b171e,0xfb00b23c171e,0xfe00b43d171e,0xf900b33e171d,0xfb00b43f171d,0xf900b840181c,0xfb00b941181c,0xf400b641181b,0xf600b842181b,0xee00b542181a,0xe900b4431819,0xe400b2441818,0xde00b2441917,0xe100b4451917,0xd900b0451916,0xd200ad451915,0xca00a9451914,0xc600a7461913,0xbf00a3461912,0xb7009e461911,0xb0009a461910,0xa9009546190f,0xa30092461a0e,0x980089451a0d,0x910084451a0c,0x89007e451a0b,0x820079451a0a,0x7e0075441a0a,0x76006f441a09,0x6f0069441a08,0x680063441a07,0x5b0057431a06,0x530050431a05,0x450043421a04,0x3d003c421a03,0x2c002b411b02,0x3d1b01,0x3c1b02,0x3b1b03,0x3a1b04,0x391b05,0x381b06,0x371b07,0x361b08,0x351b09,0x341c0a,0x331c0b,0x311c0d,0x301c0e,0xbc008c221e1e,0xb40087231e1d,0xb8008b241e1d,0xad0083241e1c,0xb10086251e1c]
  | 40 => #[0xb40089261e1c,0xa90081261e1b,0xad0085271e1b,0xa50080281e1a,0x9e007b291e19,0xa2007f2a1e19,0x9b007a2b1e18,0x9f007e2c1e18,0x9300762c1e17,0x98007a2d1e17,0x9100752e1e16,0x8a00702f1e15,0x83006b301e14,0x880070311e14,0x7c0067311e13,0x750062321e12,0x7b0067331e12,0x6e005d331e11,0x740062341e11,0x6e005e351e10,0x610053351e0f,0x680059361e0f,0x620055371e0e,0x540049371e0d,0x4e0045381e0c,0x56004c391e0c,0x490040391e0b,0x43003c3a1e0a,0x3e00383b1e09,0x2e00293b1e08,0x2a00263c1e07,0xf000c3c1e06,0x2700243d1e06,0xd000a3d1e05,0x3d1e04,0x3e1e03,0x3f1e01,0x3f1e02,0x1600153f1e03,0x2700253f1e04,0x3400323f1e05,0x3500323e1e06,0x42003e3e1e07,0x4e00483e1e08,0x51004a3d1e09,0x5c00543d1e0a,0x5f00563c1d0b,0x6a005f3c1d0c,0x6300593b1d0c,0x6e00623b1d0d,0x78006b3b1d0e,0x7d006e3a1d0f,0x820071391d10,0x8c0079391d11,0x880075381d11,0x8d0078371d12,0x93007c361d13,0x9d0083361d14,0x99007f351d14,0x9f0083341d15,0xa50087331d16,0xaf008e331d17,0xab008a321d17,0xb1008e311d18]
  | 41 => #[0xb80092301d19,0xb4008e2f1d19,0xba00922e1d1a,0xb7008f2d1d1a,0xc100962d1d1b,0xbd00932c1d1b,0xc400962b1d1c,0xc100932a1d1c,0xc80097291d1d,0xc40094281d1d,0xc90094271c1e,0xc50091261c1e,0xc2008e251c1e,0xc90092241c1f,0xc5008f231c1f,0xc2008c221c1f,0xbe0089211c1f,0xba0086201c1f,0xae007e201c1e,0xab007a201b1e,0xaf007e211b1e,0xa30075211b1d,0xa70079221b1d,0x9b0070221b1c,0x9f0074231b1c,0x93006b231b1b,0x52004f431705,0x5f005b441706,0x6b0065451707,0x72006b451708,0x7d0074461709,0x84007946170a,0x8e008247170b,0x95008747170c,0x99008a48170c,0x9f008e48170d,0xa6009348170e,0xb0009a49170f,0xaf009849160f,0xb5009b491610,0xbc009f491611,0xc500a44a1612,0xcc00a84a1613,0xd300aa4a1614,0xd900ad4a1615,0xe000b04a1616,0xe500ae4a1517,0xeb00b04a1518,0xf000b1491519,0xf700b249151a,0xfc00b348151b,0xf900ae48141b,0x10000af48141c,0xfe00ae47141c,0x10500af47141d,0x10300ae46141d,0x10700af45141e,0x10500ae44141e,0x10200a844131e,0x10000a743131e,0x10700a843131f,0x10500a742131f,0x10300a741131f,0x10100a640131f]
  | 42 => #[0xfe00a43f131f,0xfb009f3f121f,0xf8009d3e121f,0xf5009c3d121f,0xf3009b3c121f,0xf000993b121f,0xe900973b121e,0xe200903a111e,0xdf008f39111e,0xd4008b38111d,0xd1008937111d,0xca008637111c,0xc6008436111c,0xbb007b36101b,0xb7007935101b,0xaf007535101a,0xa70072351019,0xa3006f341019,0x9a006a341018,0x8e0061340f17,0x7f0057330f16,0x760051330f15,0x6b004a330f14,0x600043330f13,0x54003a330f12,0x57003c340e12,0x4b0033340e11,0x3c0028340e10,0x2a0019340e0f,0x370025350e0f,0x230015350e0e,0x350e0d,0x350e0c,0x360d0c,0x360d0b,0x370d0a,0x380d09,0x380d08,0x390d07,0x390d06,0x3a0d06,0x3a0c05,0x3b0c04,0x3b0c03,0x3d0c01,0x240024410501,0x43003e430504,0x4e0048440505,0x560050450406,0x600058460407,0x630058460408,0x6b005f470409,0x73006648040a,0x7b006c49040b,0x7e00724a030c,0x8400784b030d,0x8a007d4c030e,0x8c007d4c030f,0x8f00824d030f,0x9500874e0310,0x8a00874e0211,0x8c008c4f0211,0x900090500212,0x950095510213]
  | 43 => #[0x990099520214,0x9d009d530215,0xa100a1540116,0xa500a5550117,0xa900a9560118,0xad00ad570119,0xb100b1580119,0xb100b158001a,0xb500b559001b,0xb500b559001c,0xb800b85a001c,0xb800b85a001d,0xbc00bc5b001d,0xbc00bc5b001e,0xbf00bf5c001e,0xbf00bf5c001f,0xad00ad57001e,0xa500a555001d,0xa100a154001c,0x9d009d53001b,0x99009952001a,0x900090500019,0x8c008c4f0018,0x8700874e0017,0x8200824d0017,0x8200824d0016,0x7d007d4c0015,0x7800784b0014,0x7200724a0014,0x7200724a0013,0x6c006c490012,0x660066480011,0x660066480111,0x63005f470110,0x60005846010f,0x5f005846010e,0x5a005045010d,0x54004844010c,0x5b004844020b,0x52003e43020a,0x490033420209,0x450033420208,0x410033420207,0x350024410206,0x3f0300,0x3f0401,0x3f0402,0x3f0403,0x3f0404,0x16000f3f0405,0x24001b3f0506,0x2d00213f0507,0x3500253f0508,0x3d00293f0509,0x44002c3f050a,0x4e00343f060b,0x5400363f060c,0x5c003b40060c,0x62003c40060d,0x67003d40060e,0x6d003e40060f,0x72003f41060f,0x77003f410610,0x810048410711]
  | 44 => #[0x840049420711,0x8a004a420712,0x8d004a430712,0x92004a430713,0x97004a430714,0x9b004a440714,0x9f004a440715,0xa20050450715,0xac0054450816,0xb40058460817,0xbb005f470818,0xc20066480819,0xc5006c490819,0xc9006c49081a,0xd100724a091a,0xd600724a091b,0xd800784b091b,0xdf007d4c091c,0xe100824d091c,0xed00874e0a1d,0xef008c4f0a1d,0xf3008c4f0a1e,0xf50090500a1e,0x1030099520b1f,0x105009d530b1f,0x10700a1540b1f,0x10800a5550b1f,0x10e00a5550c1f,0x10f00a9560c1f,0x11100ad570c1f,0x10c00ad570c1e,0x11100ad570d1e,0x10c00ad570d1d,0x10e00b1580d1d,0x10700ad570d1c,0x10b00ad570e1c,0x10600ad570e1b,0x10100ad570e1a,0xff00a9560e1a,0xfa00a9560e19,0xf200a5550e18,0xf500a5550f18,0xf000a5550f17,0xee00a1540f17,0xe800a1540f16,0xe1009d530f15,0xd90099520f14,0xd40099520f13,0xce0098511012,0xcb0097501012,0xc60097501011,0xc300964f1011,0xbe00954f1010,0xb500924e100f,0xad008f4d100e,0xa4008b4c100d,0x9c00864b100c,0x9d00884b110c,0x9400834a110b,0x810075481109,0x71006a471107,0x50004d441104,0x391306,0x371308]
  | 45 => #[0x361309,0x34140b,0x34140c,0x33140c,0x33140d,0x32140e,0x2b001d32140f,0x18000c31140f,0x340024311410,0x470033311411,0x3d002a301411,0x4e0038301412,0x5900412f1513,0x66004c2f1514,0x7300552f1515,0x7f005e2f1516,0x8500612e1517,0x9000692e1518,0x9a00702e1519,0x9d00742e1619,0xa8007a2e161a,0xac007e2f161a,0xb500832f161b,0xbf00892f161c,0xc2008b30161c,0xcb009030161d,0xcf009331161d,0xdb009b31171e,0xde009e32171e,0xed00a634171f,0xf000a835171f,0xf300aa36171f,0xf500ac37171f,0xf800ae38171f,0xfb00b238181f,0xfe00b439181f,0x10100b63a181f,0x10300b73b181f,0xfb00b53b181e,0xfe00b63c181e,0x10100b83d181e,0xfb00b73e181d,0xfe00b93f181d,0xfb00bc40191c,0xfe00bd41191c,0xf600ba41191b,0xf800bc42191b,0xf000b942191a,0xeb00b7431919,0xed00b9441919,0xe600b6441918,0xcf00ad461a14,0xc700a9461a13,0xc000a5461a12,0xb900a0461a11,0xb1009b461a10,0xaa0097461a0f,0x9b008d461a0d,0x540051431b05,0x450043421b04,0x3d003c421b03,0x240024411b01,0x351b0a,0x341b0a]
  | 46 => #[0x341b0b,0x331b0c,0x321b0c,0x311b0d,0x9e0074221c1c,0xaa007d221c1d,0xa60079211c1d,0xb20082211c1e,0xb60085221c1e,0xba0088231c1e,0xae0080231c1d,0xb20084241c1d,0xb60087251c1d,0xab007f251c1c,0xaf0083261c1c,0xa7007e271c1b,0xab0082281c1b,0xa0007a281c1a,0xa4007e291c1a,0x9d00792a1c19,0xa1007d2b1c19,0x9a00792c1c18,0x9300742d1c17,0x9800782e1c17,0x8c00702e1c16,0x85006b2f1c15,0x8a0070301c15,0x7f0066301c14,0x84006b311c14,0x7d0067321c13,0x71005d321c12,0x770063331c12,0x71005e341c11,0x6a005a351c10,0x640055361c0f,0x5e0051371c0e,0x59004d381c0d,0x4b0041381c0c,0x540049391c0c,0x46003d391c0b,0x4100393a1c0a,0x3c00363b1c09,0x2b00263b1c08,0x2700233c1c07,0xa00073c1c06,0x2500223d1c06,0x700053d1c05,0x3d1c04,0x3e1c03,0x3f1b01,0x3300303f1b05,0x3e003b3f1b06,0x4900453f1b07,0x53004e3f1b08,0x5d00563f1b09,0x6000583e1b0a,0x6a00603e1b0b,0x7300683e1b0c,0x6d00623d1b0c,0x77006a3d1b0d,0x8100723d1b0e,0x8500743c1b0f,0x8900773b1b10,0x93007e3b1b11]
  | 47 => #[0x8d00783a1a11,0x96007f3a1a12,0x91007a391a12,0x9b0081391a13,0xa00084381a14,0xa50087371a15,0xab008a361a16,0xb40090361a17,0xb0008d351a17,0xb6008f341a18,0xbc0092331a19,0xb8008f321a19,0xbe0092311a1a,0xc40095301a1b,0xc100922f1a1b,0xca00982f1a1c,0xc400912e191c,0xca00942d191d,0xc700912c191d,0xc3008f2b191d,0xc7008f29191e,0xc3008c28191e,0xbf008525181f,0xbc008224181f,0xb8007f23181f,0xad007823181e,0xa9007522181e,0x9d006d22181d,0x99006922171d,0x91006423171c,0x84005b23171b,0x5f0041271617,0x660047281617,0x56003b281616,0x4d0034291615,0x43002d2a1614,0x4c00352b1614,0x3800242b1613,0x30150f,0x30150e,0x31150d,0x32150c,0x33150b,0x381406,0x391405,0x3a1404,0x3b1403,0x401300,0x240024411301,0x2a002a411302,0x3c003a421303,0x440042431303,0x7d0073471209,0x84007747120a,0x87007a48120a,0x8d007e48120b,0x9d008849120d,0xac00904a120f,0xb400924b1110,0xba00944b1111,0xc300974c1112,0xc800994c1113,0xce009a4c1114,0xd4009b4c1115]
  | 48 => #[0xdd009d4d1116,0xde00974c1017,0xe000974d1017,0xe600984d1018,0xe400974c1018,0xea00984c1019,0xf000984c101a,0xf600984c101b,0xf100904b0f1b,0xf700914b0f1c,0xfb00914a0f1d,0xf80090490f1d,0xfe0090490f1e,0xfa0089490e1e,0xf80088480e1e,0xf60088470e1e,0xfc0088470e1f,0xfa0088460e1f,0xf80088450e1f,0xed007f420d1f,0xeb007e410d1f,0xe9007e400d1f,0xe40076400c1f,0xe100753f0c1f,0xdb00753f0c1e,0xd900743e0c1e,0xd600733d0c1e,0xcc00713c0c1d,0xc7006a3c0b1d,0xc400693b0b1d,0xbe00683b0b1c,0xba00663a0b1c,0xb00063390b1b,0xa90062390b1a,0xa60060380b1a,0x9a0057380a19,0x950054370a19,0x8e0052370a18,0x87004f370a17,0x7a0048360a16,0x6c003e360915,0x63003a360914,0x5a0035360913,0x50002f360912,0x3e0021360811,0x300018360810,0x1d000c36080f,0x2e001837080f,0x1b000b37080e,0x37080d,0x37080c,0x38070b,0x38070a,0x390709,0x390708,0x390707,0x3a0706,0x3b0604,0x3f003e430503,0x68005f470408,0x78006c49040a,0x8100784b030c,0x87007d4c030d,0x9200874e030f]
  | 49 => #[0x900090500211,0x950095510212,0x9d009d530214,0xa100a1540215,0xb100b158001f,0xad00ad57001f,0xa900a956001e,0xa500a555001e,0xa100a154001d,0x9d009d53001d,0x99009952001c,0x95009551001c,0x95009551001b,0x90009050001b,0x90009050001a,0x8c008c4f001a,0x8c008c4f0019,0x8200824d0018,0x7d007d4c0017,0x610058460111,0x5e0050450110,0x5d005045010f,0x59004844010f,0x57004844010e,0x51003e43010d,0x4f003e43010c,0x50003342020b,0x4c003342020a,0x420024410209,0x3d0024410208,0x390024410207,0x2a0016400206,0x240015400205,0x210019400304,0x330028400506,0x3a002b400507,0x40002e400508,0x460030400509,0x4c003140050a,0x53003441050a,0x5b003c41060b,0x61003d41060c,0x6b004042060d,0x71004042060e,0x76004042060f,0x7a004043060f,0x7f0040430610,0x8c004a440711,0x91004a440712,0x940050450712,0x990050450713,0xa10058460714,0xa8005f470715,0xb40066480816,0xb90066480817,0xbc006c490817,0xc300724a0818,0xca00784b0819,0xcc007d4c0819,0xd0007d4c081a,0xd800824d091a,0xde00874e091b,0xe5008c4f091c,0xe7009050091c]
  | 50 => #[0xeb009050091d,0xf30095510a1d,0xfb009d530a1e,0xfd00a1540a1e,0x10a00a9560b1f,0x10c00ad570b1f,0x11300b1580c1f,0x11500b5590c1f,0x11000b5590c1e,0x11500b5590d1e,0x11000b5590d1d,0x10b00b5590d1c,0x10d00b1580e1c,0x10800b1580e1b,0x10300b1580e1a,0xfc00ad570e19,0xf400a9560e18,0xf700a9560f18,0xe300a1540f15,0xdb009d530f14,0x2a0029411202,0x3d1202,0x3a1305,0x381307,0x371309,0x36130a,0x35140b,0x35140c,0x13000934140d,0x30002334140e,0x38002933140f,0x490037331410,0x50003b321411,0x5d0047321412,0x67004e311513,0x730057311514,0x7e005f311515,0x890067311516,0x93006e311517,0x9d0074311518,0xa7007a311519,0xaa007e311619,0xb7008732161a,0xc0008c32161b,0xc9009132161c,0xcd009333161c,0xd5009833161d,0xd8009a34161d,0xea00a636171e,0xed00a937171e,0x10300b53c171f,0x10600b93c181f,0x10900bb3d181f,0x10b00bc3e181f,0x10e00be3f181f,0x10600bb3f181e,0x10800bd40181e,0x10b00be41181e,0x10500bd42181d,0x10700be43181d,0x10400c244191c,0xff00c045191b,0xf700bd45191a,0xf900bf46191a]
  | 51 => #[0xf200bc461919,0xf400be471919,0xed00bb471918,0xe500b8471917,0xe100b6481916,0xd900b3481915,0xd200af481914,0xd400b2481a14,0xcd00ae481a13,0xc500aa481a12,0xbe00a5481a11,0xb700a1481a10,0xb0009c481a0f,0xad0099471a0f,0xa60095471a0e,0x9f0090471a0d,0x98008b471a0c,0x8d0082461a0b,0x86007d461a0a,0x7b0073451a09,0x74006d451a08,0x6c0067451a07,0x60005c441a06,0x4c004a431b04,0x331b0b,0xba008a261c1d,0xbe008d271c1d,0xb70089281c1c,0xaf0085291c1b,0xb300892a1c1b,0xac00852b1c1a,0xa500812c1c19,0xaa00842d1c19,0xa300802e1c18,0xa700842f1c18,0x9c007c2f1c17,0xa00080301c17,0x9a007c311c16,0x8f0074311c15,0x940078321c15,0x8e0074331c14,0x880071341c13,0x82006d351c12,0x7c0069361c11,0x760065371c10,0x710061381c0f,0x6c005e391c0e,0x600054391c0d,0x5b00513a1c0c,0x57004d3b1c0b,0x4a00423b1c0a,0x52004b3c1c0a,0x4600403c1c09,0x3800333c1c08,0x3500313d1c07,0x3400303e1c06,0x2500223e1c05,0xd000b3e1c04,0x1500143f1c03,0x3f1c02,0x3f1b02,0x1400133f1b03,0x2500243f1b04,0x3300303e1b06]
  | 52 => #[0x40003b3e1b07,0x4b00463e1b08,0x4e00473d1b09,0x5900513d1b0a,0x5d00533c1b0b,0x67005c3c1b0c,0x6100563b1b0c,0x6c005f3b1b0d,0x7600673b1b0e,0x7a006a3a1b0f,0x7f006d391b10,0x890075391b11,0x83006e381a11,0x880072371a12,0x8d0075361a13,0x97007c361a14,0x930078351a14,0x99007b341a15,0x9e007f331a16,0xa80086331a17,0xa40082321a17,0xaa0085311a18,0xb00089301a19,0xad00852f1a19,0xb300892e1a1a,0xb9008c2d1a1b,0xb600892c1a1b,0xc0008f2c1a1c,0xb900882b191c,0xb600852a191c,0xb9008628191d,0xbf008927191e,0xbc008626191e,0xb8008325191e,0xbf008624191f,0xbb008323191f,0xb4007c22181f,0xb0007921181f,0xa4007121181e,0xa0006e20181e,0x98006921181d,0x94006521171d,0x8c006022171c,0x5d0058441306,0x690062451307,0x79006f461209,0x8a007b47120b,0x94008248120c,0x9a008548120d,0xa3008b49120e,0xa9008e49120f,0xae008e491110,0xb700924a1111,0xbd00944a1112,0xc300964a1113,0xc900974a1114,0xd000984a1115,0xd6009a4a1116,0xd900954a1017,0xe000964a1018,0xe600964a1019,0xe30096491019,0xe9009649101a,0xf0009749101b]
  | 53 => #[0xea008f480f1b,0xf00090480f1c,0xee008f470f1c,0xf6008f450f1e,0xf20087450e1e,0xf00087440e1e,0xee0086430e1e,0xf40087430e1f,0xf20086420e1f,0xf00086410e1f,0xe6007d3f0d1f,0xe4007c3e0d1f,0xe1007b3d0d1f,0xde007a3c0d1f,0xd900733c0c1f,0xd600723b0c1f,0xd000713b0c1e,0xcc00703a0c1e,0xc9006f390c1e,0xbf006c380c1d,0xba0065380b1d,0xb70063370b1d,0xb00061370b1c,0xac005f360b1c,0xa5005d360b1b,0xa1005b350b1b,0x9a0059350b1a,0x8d004f350a19,0x88004c340a19,0x800049340a18,0x780045340a17,0x6f0041340a16,0x600035340915,0x590030330915,0x550030340914,0x4a0029340913,0x3e0021340912,0x25000f340811,0x340810,0x34080f,0x35080f,0x35080e,0x35080d,0x36080c,0x36070b,0x37070a,0x380709,0x380708,0x390706,0x3a0705,0x3b0603,0x3d0601,0x240024410201,0x3f003e430204,0x500050450106,0x500050450107,0x580058460108,0x5f005f470109,0x5f005f47010a,0x66006648010a,0x66006648010b,0x6c006c49000c,0x7200724a000c,0x7200724a000d]
  | 54 => #[0x7800784b000e,0x7d007d4c000f,0x8200824d0010,0x8700874e0011,0x8c008c4f0012,0x900090500013,0x900090500014,0x950095510014,0x990099520015,0x9d009d530016,0x9d009d530017,0xa100a1540017,0xa100a1540018,0xa500a5550018,0xa900a9560019,0xad00ad57001a,0xb500b559011f,0xb100b158011f,0xb100b158021f,0xad00ad57021f,0xb000a555031e,0xb000a154031e,0xaf00a154031d,0xaf009d53031d,0xc2009d53041d,0xc1009952041d,0xbf009952041c,0xbe009551041c,0xbb009050041b,0xb7008c4f041a,0xbc00874e0519,0xba00824d0519,0xb5007d4c0518,0xaf00784b0517,0xb000724a0616,0xac00724a0615,0xa9006c490615,0xa5006c490614,0xa20066480614,0x9e0066480613,0x96005f470612,0x930058460612,0x930058460711,0x8a0050450710,0x85005045070f,0x82004a44070f,0x7c004a44070e,0x73004943070d,0x6e004943070c,0x66004b42080b,0x60004a42080a,0x540043410809,0x4e0040410808,0x47003c410807,0x410038410806,0x3a0032400906,0x32002c400905,0x2a0026400904,0x3f0a01,0x3f0a02,0x3f0a03,0x1700143f0a04,0x24001f3f0a05,0x30002a3f0b06]
  | 55 => #[0x3a00323f0b07,0x4200383f0b08,0x4b003e3f0b09,0x5300443f0b0a,0x5b00493f0b0b,0x62004d3f0b0c,0x6a0056400c0c,0x71005a400c0d,0x78005d400c0e,0x7f0061400c0f,0x830064410c0f,0x8a0066410c10,0x900069410c11,0x960070420d11,0x9d0072420d12,0xa60076430d13,0xac0077430d14,0xaf0079440d14,0xb6007a440d15,0xb8007b450d15,0xbe007c450d16,0xca0085460e17,0xd30086470e18,0xdb0087480e19,0xdd0088490e19,0xe30088490e1a,0xe500884a0e1a,0xef00904a0f1b,0xf900914c0f1c,0x10300914e0f1d,0x10e00994f101e,0x110009950101e,0x112009951101e,0x118009951101f,0x119009952101f,0x11f00a153111f,0x12100a154111f,0x12300a555111f,0x12400a956111f,0x12800a956121f,0x12200a956121e,0x11c00a956121d,0x11f00b056131d,0x11900b056131c,0x11300b056131b,0x10b00b055131a,0x10500b0551319,0x10500b6541419,0xff00b5541418,0xf700b4531417,0xf100b3531416,0xe900b1521415,0xe000af511414,0xd800ac501413,0xd300ad501512,0xcb00a94f1511,0xc200a54e1510,0xa100904b150c,0x2b002a411702,0x361809,0x34180b,0x33180c,0x32180d,0x21001632180e]
  | 56 => #[0x2e002031180f,0x31002431190f,0x460036311910,0x4e003c301911,0x5d0049301912,0x5600422f1912,0x65004e2f1913,0x7200592f1914,0x79005e2e1915,0x8500672e1916,0x90006f2e1917,0x9b00772e1918,0x9e007a2e1a18,0xa900822e1a19,0xbd008f2e1a1b,0xda00a3311a1d,0xe600ab311b1e,0xe900ae321b1e,0xec00b0331b1e,0xf500b4331b1f,0xf800b6341b1f,0xfb00b8351b1f,0xfe00ba361b1f,0x10100bc371b1f,0x10300be381b1f,0x10600c0391b1f,0x10b00c63a1c1f,0x10e00c83b1c1f,0x10500c43b1c1e,0x10800c63c1c1e,0x10b00c83d1c1e,0x10500c63e1c1d,0x10800c83f1c1d,0x10200c7401c1c,0x10400c8411c1c,0xfc00c5411c1b,0xfe00c6421c1b,0xf600c3421c1a,0xf100c1431c19,0xeb00bf441c18,0xe500bd441d17,0xe800bf451d17,0xe000bb451d16,0xd800b6451d15,0xd000b2451d14,0xcb00af461d13,0xc400ab461d12,0xbc00a6461d11,0xb500a1461d10,0xad009b461d0f,0xa60096461d0e,0x9b008d451d0d,0x930087451d0c,0x8c0081451d0b,0x84007b451d0a,0x800078441d0a,0x780071441d09,0x71006b441d08,0x690064441d07,0x5c0059431d06,0x540052431d05,0x460044421d04,0x3e003d421d03,0x2c002b411d02]
  | 57 => #[0x3d1e01,0x3c1e02,0x3b1e03,0x3a1e04,0x391e05,0x381e06,0x371e07,0x361e08,0x351e09,0x341e0a,0x331e0b,0x311e0d,0x120009301e0e,0xb90089221d1e,0xb20084231d1d,0xb50087241d1d,0xaa007f241d1c,0xae0083251d1c,0xb20086261d1c,0xa6007e261d1b,0xaa0082271d1b,0xa3007d281d1a,0x9b0078291d19,0xa0007c2a1d19,0x9800782b1d18,0x9d007c2c1d18,0x9100732c1d17,0x9600772d1d17,0x8f00722e1d16,0x88006e2f1d15,0x810069301d14,0x86006e311d14,0x7a0064311d13,0x73005f321d12,0x790065331d12,0x6c005b331d11,0x720060341d11,0x6c005c351d10,0x5f0051351d0f,0x510046371c0d,0x3f1c01,0x7900693a1a0f,0x7e006b391a10,0x880073391a11,0xa80082311918,0xae0085301919,0xaa00822f1919,0xb000852e191a,0xac00822d191a,0xb700882d191b,0xb300852c191b,0xbc008527181e,0xb8008226181e,0xb5007f25181e,0xb0007822171f,0xac007421171f,0xa8007120171f,0x9c006920171e,0xa0006d21171e,0x90006021161d,0x95006422161d,0x88005c22161c,0x8d006023161c,0x80005723161b]
  | 58 => #[0x4f004c431105,0x5c0057441106,0x670060451107,0x6e0065451108,0x78006c461009,0x7e007046100a,0x88007747100b,0x8e007a47100c,0x91007d48100c,0x97008048100d,0x9d008348100e,0xa6008849100f,0xa50084490f0f,0xab0086490f10,0xb10088490f11,0xb9008b4a0f12,0xbf008c4a0f13,0xc5008d4a0f14,0xc800874a0e15,0xce00874a0e16,0xd400884a0e17,0xda00884a0e18,0xda0080490d19,0xe00080490d1a,0xe30080480d1b,0xe90080480d1c,0xe70080470d1c,0xe90078450c1e,0xe70077440c1e,0xe0006f430b1e,0xe5006f430b1f,0xe3006f420b1f,0xe1006e410b1f,0xdf006e400b1f,0xdc006d3f0b1f,0xd600653f0a1f,0xd400643e0a1f,0xd100643d0a1f,0xce00633c0a1f,0xcb00623b0a1f,0xc500623b0a1e,0xbb00583a091e,0xb8005739091e,0xae005538091d,0xab005437091d,0x9e004a37081c,0x9a004936081c,0x93004736081b,0x8f004535081b,0x88004335081a,0x7a0039350719,0x740036340719,0x6d0033340718,0x640030340717,0x540027330716,0x4a0022330715,0x40001a330615,0x330013330614,0x21000a330613,0x330612,0x1f0009340612,0x340611,0x340510,0x34050f]
  | 59 => #[0x35050f,0x35050e,0x35050d,0x35050c,0x36050c,0x36040b,0x37040a,0x380409,0x380408,0x390407,0x390406,0x3a0406,0x3a0405,0x3b0304,0x3b0303,0x3d0301,0x240024410001,0x3e003e430004,0x500050450006,0x500050450007,0x580058460008,0x5f005f470009,0x5f005f47000a,0x66006648000a,0x66006648000b,0x9d009d530116,0x9d009d530117,0xa100a1540117,0xa100a1540118,0xa500a5550118,0xa900a9560119,0xad00ad57021a,0xca00b559041e,0xda00b158051f,0xd900ad57051f,0xe400a956061f,0xe200a956061e,0xe000a555061e,0xdf00a154061e,0xdc00a154061d,0xda009d53061d,0xe3009d53071d,0xe1009952071d,0xde009952071c,0xdc009551071c,0xd6009050071b,0xd1008c4f071a,0xd000874e0819,0xce00824d0819,0xc8007d4c0818,0xc100784b0817,0xbe00724a0916,0xb900724a0915,0xb6006c490915,0xb2006c490914,0xaf0066480914,0xaa0066480913,0xa2005f470912,0x9e005d460912,0x9c0065460a11,0x930064450a10,0x8e0063450a0f,0x8a0061440a0f,0x840060440a0e]
  | 60 => #[0x7a005c430a0d,0x74005a430a0c,0x6c0058420b0b,0x650054420b0a,0x59004c410b09,0x520047410b08,0x4b0042410b07,0x44003d410b06,0x3c0036400b06,0x34002f400b05,0x2c0029400c04,0x3f0d01,0x3f0d02,0x3f0d03,0x1b00183f0d04,0x2800243f0d05,0x33002d3f0d06,0x34002f3f0e06,0x3e00373f0e07,0x47003e3f0e08,0x5000453f0e09,0x58004b3f0e0a,0x6000513f0e0b,0x6800563f0e0c,0x6e005c400e0c,0x770063400f0d,0x7e0067400f0e,0x86006b400f0f,0x89006f410f0f,0x900072410f10,0x970075410f11,0x9b0078420f11,0xa1007b420f12,0xad0084431013,0xb40086431014,0xb70088441014,0xbd008a441015,0xc0008c451015,0xc7008e451016,0xd00091461017,0xd80093471018,0xdb0099471118,0xe4009b481119,0xe6009c491119,0xec009d49111a,0xef009d4a111a,0xf5009e4a111b,0xf7009f4b111b,0xfd009f4b111c,0xff009f4c111c,0x10d00a74e121d,0x11500a84f121e,0x11700a850121e,0x12200b051131f,0x12400b052131f,0x12600b053131f,0x12800b054131f,0x12900b055131f,0x12c00b755141f,0x12e00b756141f,0x12800b756141e,0x12400be56151d,0x11e00be56151c,0x11800bd56151b]
  | 61 => #[0x11000bd55151a,0x11200c255161a,0x10b00c2551619,0x10900c1541619,0x10300c0541618,0xfb00be531617,0xf400bd531616,0xec00ba521615,0xe300b7511614,0xe500ba511714,0xdc00b6501713,0xd600b4501712,0xcd00af4f1711,0xc400aa4e1710,0xa300934b170c,0x361a09,0x341a0b,0x331a0c,0x321a0d,0x2a001e321a0e,0x350027311a0f,0x480039311a10,0x51003f301a11,0x60004c301a12,0x5900452f1a12,0x6a00542f1b13,0x77005f2f1b14,0x7e00642e1b15,0x8a006d2e1b16,0x9500752e1b17,0xa0007d2e1b18,0xab00852e1b19,0xb5008c2e1b1a,0xc000922e1b1b,0xc300952f1b1b,0xcd009b2f1b1c,0xd0009f2f1c1c,0xe000aa311c1d,0xe900af311c1e,0xec00b1321c1e,0xfb00ba341c1f,0xfe00bc351c1f,0x10100be361c1f,0x10300c0371c1f,0x10600c2381c1f,0x10900c4391c1f,0x10e00ca3a1d1f,0x11000cc3b1d1f,0x10800c83b1d1e,0x10a00ca3c1d1e,0x10d00cc3d1d1e,0x10700ca3e1d1d,0x10a00cc3f1d1d,0x10400ca401d1c,0x10600cc411d1c,0xfe00c8411d1b,0x10000ca421d1b,0xf800c6421d1a,0xf300c4431d19,0xed00c1441d18,0xb600a2461e10,0xae009d461e0f,0xa70097461e0e,0x9c008e451e0d]
  | 62 => #[0x940088451e0c,0x8c0082451e0b,0x85007c451e0a,0x810078441e0a,0x790072441e09,0x71006b441e08,0x690065441e07,0x5c0059431e06,0x550052431e05,0x460044421e04,0x3e003d421e03,0x2c002c411e02,0xa3007b261c1b,0x990075291c19,0x9600752b1c18,0x8f00702c1c17,0x780062311c13,0x6a0058331c11,0x5e004f351c0f,0x630053361b0f,0x5d004f371b0e,0x4f0044371b0d,0x4a003f381b0c,0x520048391b0c,0x44003b391b0b,0x3f00383a1b0a,0x3b00343b1b09,0x2a00253b1b08,0x2600223c1b07,0x400023c1b06,0x2400213d1b06,0x100003d1b05,0x3d1b04,0x3e1b03,0x3f1a01,0x3f1a02,0x1400123f1a03,0x2500233f1a04,0x32002f3f1a05,0x32002f3e1a06,0x3f003a3e1a07,0x4a00453e1a08,0x4c00453d1909,0x57004e3d190a,0x5a00503c190b,0x6500593c190c,0x5e00533b190c,0x69005c3b190d,0x7300643b190e,0x7700673a190f,0x7c0069391910,0x860071391911,0x81006c381911,0x86006f371912,0x890070361813,0x930077361814,0x8f0073351814,0x940076341815,0x9a0079331816,0xa40080331817,0xa0007c321817,0xa5007f311818,0xab0082301819,0xa7007e2f1819]
  | 63 => #[0xa4007b2f1719,0xab007e2e171a,0xa7007b2d171a,0xb100812d171b,0xad007e2c171b,0xb300812b171c,0xaf007e2a171c,0xb2007d28171d,0xb9008127171e,0xb5007e26171e,0xb1007926161e,0xad007625161e,0xb4007924161f,0xb0007623161f,0xac007322161f,0xa8007021161f,0xa4006b21151f,0x9f006720151f,0x93006020151e,0x8f005b20141e,0x94005f21141e,0x87005621141d,0x8c005b22141d,0x7f005222141c,0x85005623141c,0x78004d23141b,0x4e004a430e05,0x5a0054440e06,0x65005d450e07,0x6b0061450e08,0x760069460e09,0x7b006c460e0a,0x840070470d0b,0x8a0072470d0c,0x8d0075480d0c,0x930076480d0d,0x990078480d0e,0xa1007b490d0f,0xa7007c490d10,0xad007d490d11,0xaa0077490c11,0xb300784a0c12,0xb800784a0c13,0xbe00784a0c14,0xc300784a0c15,0xc000724a0b15,0xc500724a0b16,0xca00724a0b17,0xd000724a0b18,0xd30070490b19,0xd3006c490a1a,0xd60067480a1b,0xdb0067480a1c,0xd90067470a1c,0xd6005d46091d,0xd9005d45091e,0xd7005d44091e,0xd5005d43091e,0xda005d43091f,0xd0005442081f,0xce005441081f,0xcc005440081f,0xc900533f081f,0xc1004a3f071f]
  | 64 => #[0xbe004a3e071f,0xbb00493d071f,0xb800493c071f,0xb500483b071f,0xb000483b071e,0xa4003e3a061e,0xa1003d39061e,0x98003b38061d,0x94003a37061d,0x84003037051c,0x80002e36051c,0x7a002d36051b,0x75002b35051b,0x6f002a35051a,0x5c001e350419,0x56001b340419,0x4e0019340418,0x450016340417,0x30000c330416,0x200006330415,0x330315,0x330314,0x330313,0x330312,0x340312,0x340211,0x340210,0x34020f,0x35020f,0x35020e,0x35020d,0x35020c,0x36020c,0x36010b,0x37010a,0x380109,0x380108,0x390107,0x390106,0x3a0106,0x3a0005,0x3b0004,0x3b0003,0x3d0001]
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
  k < 4140 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4128 : ∀ i : Fin 12, validPacked (4128+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4140) : validPacked i := by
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
  have hh := validCert_4128 ⟨i-4128,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨128,64,648,24⟩
def refs0 : Array ℕ := #[0xe000d000d000c000b000a0009000800070006000500040003000200010000,0x1c001b001a001a00190018001700160016001500140013001200110010000f,0x280027002600260025002400230022002100200020001f001f001e001e001d,0x2d002d002d002e002d002d002d002d002c002c002c002c002b002a002a0029,0x34003400340033003300330032003200310030002f002f002f002f002f002d,0x3f003e003e003d003c003b003a003a00390039003800380037003700360035,0x4f004e004d004c004b004a0049004800470046004500440043004200410040,0x5d005c005b005a005900580057005600550055005400530052005100510050,0x6a006900690068006700660065006500640063006200610060005f005e005e,0x76007600750075007400730072007100710070006f006f006e006d006c006b,0x80007f007e007e007d007d007c007c007b007a007a00790079007800780077,0x8a008900880088008700870086008600850085008400840083008200810081,0x9200910091009000900090008f008f008e008d008c008c008c008b008b008b,0x9c009b009a0099009900980098009700960096009500950094009400940093,0xa800a800a700a600a500a400a300a200a200a100a100a0009f009f009e009d,0xb800b700b600b500b400b300b200b100b000af00ae00ad00ac00ab00aa00a9,0xc600c500c400c300c200c100c000c000bf00be00bd00bc00bb00ba00b900b8,0xd200d200d100d100d000cf00cf00ce00cd00cc00cb00ca00c900c800c700c7,0xdc00db00db00da00d900d900d800d800d700d700d700d600d600d500d400d3,0xe500e400e300e300e300e200e200e100e000df00de00de00de00dd00dc00dc,0xef00ef00ee00ed00ed00ec00ec00eb00ea00e900e900e800e700e600e600e5,0xfb00fa00f900f800f700f600f500f500f400f400f300f300f200f200f100f0,0x107010701060105010401040103010201010100010000ff00fe00fe00fd00fc,0x11501140113011201110110010f010e010d010d010c010b010a010901090108,0x123012201210120011f011e011d011c011b011a011901190118011701160115,0x13101310130012f012e012d012d012c012b012a012901280127012601250124,0x13d013c013c013b013a013a0139013901380138013701360135013401330132,0x14101410141014101410141014101410140014001400140013f013e013e013e,0x144014401440143014201420142014001410141014101410141014101410141,0x14f014e014d014c014c014b014a014a01490149014801480147014601460145,0x15e015d015c015b015a01590158015701570156015501540153015201510150,0x16c016c016b016a01690169016801670166016501640163016201610160015f,0x17801770177017601750174017301730172017101700170016f016e016d016c,0x1830183018201810180017f017f017e017e017d017c017c017b017a01790179,0x18d018c018c018b018a018a0189018901880187018701860186018501850184,0x197019701960196019601950195019401930192019201910190018f018e018d,0x19d019d019d019c019c019b019b019b019a019a019a01990199019801980198,0x1a801a701a601a501a401a301a201a201a101a101a001a0019f019f019f019e,0x1b501b501b401b301b201b101b001af01ae01ad01ad01ac01ab01aa01a901a9,0x1c401c301c201c101c001bf01be01bd01bc01bc01bb01ba01b901b801b701b6,0x1d201d101d001cf01ce01cd01cc01cc01cb01ca01c901c801c701c601c501c4,0x1df01df01de01dd01dc01db01db01da01da01d901d801d701d601d501d401d3,0x1e801e701e701e701e601e501e401e401e301e301e301e201e201e101e101e0,0x1ee01ed01ed01ec01ec01eb01eb01eb01ea01ea01e901e901e901e801e801e8,0x1f801f701f701f601f601f501f501f401f301f201f201f101f101f001f001ef,0x2010200020001ff01fe01fd01fd01fc01fb01fb01fa01fa01f901f901f901f8,0x20d020c020b020a020902090208020702070206020502040203020302020202,0x21a02190218021702160215021402130213021202110210020f020f020e]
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

def localPhase1 : Phase := ⟨128,64,672,24⟩
def refs1 : Array ℕ := #[0x2290228022802270226022502240223022202210220021f021e021d021c021b,0x237023602350235023402330232023102310230022f022e022d022c022b022a,0x2430242024102410240023f023e023d023c023b023b023a023a023902390238,0x246024602460247024602460246024602450245024502450032024402440244,0x24c024c024c024b024b024b024a024a02490249024802480248024802480248,0x3f003e003e003d003c003b003a003a0251025102500250024f024f024e024d,0x259025802570256025502540253025200470046004500440043004200410040,0x2670266026502640263026202610260025f025f025e025d025c025b025b025a,0x2730272027202710270026f026e026e026d026c026b026a0269026802670267,0x27e027e027d027d027c027b027a027902790278027702770276027502740274,0x28802870286028602850285028402840283028202820281028102800280027f,0x291029102900290028f028f028e028e028d028d028c028c028b028a02890289,0x299029802980297029702970296029602950295029402940294029302930292,0x2a202a102a0029f029f029e029d029d029c029c029b029b029a029a029a0299,0x2af02af02ae02ad02ac02ab02aa02a902a902a802a802a702a602a502a402a3,0x2bf02be02bd02bc02bb02ba02b902b802b702b602b502b402b302b202b102b0,0x2ce02cd02cc02cb02ca02c902c802c802c702c602c502c402c302c202c102c0,0x2db02da02d902d902d802d702d702d602d502d402d302d202d102d002cf02cf,0x2e502e402e402e402e302e202e102e102e002e002e002df02df02de02dd02dc,0x2ed02ec02eb02eb02eb02ea02ea02e902e802e802e702e702e702e602e502e5,0x2f602f602f502f402f402f302f302f202f102f002f002ef02ee02ee02ee02ed,0x3020301030002ff02fe02fd02fc02fc02fb02fb02fa02fa02f902f902f802f7,0x30f030f030e030d030c030c030b030a03090308030803070306030503040303,0x31c031b031a0319031803180317031603150315031403130312031103110310,0x32a03290328032703260325032403230322032103200320031f031e031d031c,0x3380338033703360335033403340333033203310330032f032e032d032c032b,0x13d013c013c013b013a013a01390139013801380137033d033c033b033a0339,0x33e033e033e033e033e033e033e033e0142014201420142014301440144013e,0x1440144014401430142014201420142033e033e033e033e033e033e033e033e,0x14f014e014d014c014c014b014a014a01490149014801480147014601460145,0x15e015d015c015b015a01590158015701570156015501540153015201510150,0x3450345034403430342034203410340033f016501640163016201610160015f,0x17803500350034f034e034d034c034c034b034a034903490348034703460345,0x3540354035303520351017f017f017e017e017d017c017c017b017a01790179,0x35e035d035d035c035b035b035a035a03590358035803570357035603560355,0x3680368036703670367036603660365036403630363036203610360035f035e,0x36d036d036d036c036c036c036c036c036b036b036b036a036a036903690369,0x37803770376037503740373037203720371037103700370036f036f036f036e,0x386038503840383038203810380037f037e037d037d037c037b037a03790379,0x39503940393039203910390038f038e038d038d038c038b038a038903880387,0x3a403a303a203a103a0039f039e039d039c039b039a03990398039703960395,0x3b003b003af03ae03ad03ac03ac03ab03ab03aa03a903a903a803a703a603a5,0x3b803b703b703b703b603b603b503b503b403b403b403b303b303b203b203b1,0x3c003bf03bf03be03bd03bc03bc03bc03bb03bb03ba03ba03ba03b903b903b8,0x3ca03c903c803c703c703c603c603c503c403c303c303c203c203c103c103c0,0x3d403d303d303d203d103d003d003cf03ce03cd03cc03cc03cb03cb03cb03ca,0x3de03de03dd03dc03db03db03da03d903d903d803d803d703d603d603d503d5,0x21b03eb03ea03e903e803e703e603e503e403e403e303e203e103e003e003df]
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

def localPhase2 : Phase := ⟨128,64,696,24⟩
def refs2 : Array ℕ := #[0x3fa03f903f903f803f703f603f503f403f303f203f103f003ef03ee03ed03ec,0x408040704060406040504040403040204020401040003ff03fe03fd03fc03fb,0x41404130412041204110410040f040e040d040c040c040b040b040a040a0409,0x24802480248041702480248024802480416041604160416024a041504150415,0x24c024c024c024b024b024b024a024a02490249024802480248024802480248,0x41d041c041c041b041a04190418041800390039003800380037003700360035,0x42d042c042b042a0429042804270426042504240423042204210420041f041e,0x43c043b043a0439043804370436043504340433043204310430042f042f042e,0x4480447044704460445044404430443044204410440043f043e043d043c043c,0x45304530452045204510450044f044e044e044d044c044c044b044a04490449,0x45d045c045b045b045a045a0459045804570457045704560456045504550454,0x467046704660466046504650464046304620462046104610460045f045e045e,0x470046f046f046e046e046d046c046c046b046b046a046a046a046904680468,0x478047704760475047504740474047404730473047204720471047104710470,0x485048504840483048204810480047f047e047d047d047c047b047b047a0479,0x49504940493049204910490048f048e048d048c048b048a0489048804870486,0x4a304a204a104a0049f049e049d049d049c049b049a04990498049704960495,0x4af04af04ae04ae04ad04ac04ac04ab04aa04a904a804a704a604a504a404a4,0x4b904b804b804b704b604b604b504b504b404b404b404b304b304b204b104b0,0x4c204c104c004c004bf04be04be04bd04bc04bc04bb04bb04bb04ba04b904b9,0x4cb04cb04ca04c904c904c804c804c704c604c504c504c404c304c304c304c2,0x4d704d604d504d404d304d204d104d104d004d004cf04cf04ce04ce04cd04cc,0x4e304e304e204e104e004e004df04de04dd04dc04dc04db04da04da04d904d8,0x34503460347034804ec04ec04eb04ea04e904e904e804e704e604e504e504e4,0x32a0329032804f604f504f404f304f204f104f004ef04ef04ee034404ed0345,0x4fb04fb04fa04f904f804f704f70333033203310330032f032e032d032c032b,0x1450146014601470148014801490149014a014a014b04fe014c04fd014d04fc,0x33e033e033e033e033e033e033e033e01420142014201420143014401440144,0x1440144014401430142014201420142033e033e033e033e033e033e033e033e,0x4ff014e014d014c014c014b014a014a01490149014801480147014601460145,0x50e050d050c050b050a05090508050705070506050505040503050205010500,0x3450345034403430342034203410340033f04f205140513051205110510050f,0x51d051c051c051b051a05190518051805170516051505150319034703460345,0x528052805270526052505240524052305230522052105210520051f051e051e,0x532053105310530052f052f052e052e052d052c052c052b052b052a052a0529,0x53d053d053c053c053b053a053a053905380537053705360535053405330532,0x5430543054305420542054105410541054005400540053f053f053e053e053e,0x54f054e054d054c054b054a0549054905480547054605460545054505450544,0x4a404a404a505590558055705560555055405530553055204ae055105500550,0x5650564056305620561049a049b0560055f055f055e055d055c055b055a04a3,0x4860570056f056e056d056c056b056b056a0569049004910568056705660565,0x57c057c057b057a057905780578057705770576057505750574057305720571,0x58605850585058405830583058205820581058105810580057f057e057e057d,0x58c058b058b058a058a05890589058905880588058705870587058605860586,0x59505940594059305930592059205910590058f058f058e058e058d058d058c,0x59e059d059d059c059b059a059a059905980598059705970596059605960595,0x5a905a905a805a705a605a605a505a405a405a305a305a205a105a105a0059f,0x3ec05b605b505b405b305b205b105b005af05af05ae05ad05ac05ab05ab05aa]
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

def localPhase3 : Phase := ⟨128,64,720,24⟩
def refs3 : Array ℕ := #[0x5c505c405c405c305c205c105c005bf05be05bd05bc05bb05ba05b905b805b7,0x5d205d105d005d005cf05ce05cd05cc05cc05cb05ca05c905c805c705c605c6,0x41404130412041204110410040f040e05d705d605d605d505d505d405d405d3,0x24602460246024702460246024602460416041604160416024a041504150415,0x5dc05db05db05da05da05da05d900320031003105d805d805d805d805d805d8,0x5e705e605e605e505e405e305e205e205e105e105e005e005df05df05de05dd,0x5f705f605f505f405f305f205f105f005ef05ee05ed05ec05eb05ea05e905e8,0x60606050604060306020601060005ff05fe05fd05fc05fb05fa05f905f905f8,0x612061106110610060f060e060d060d060c060b060a06090608060706060606,0x61f061f061e061e061d061c061b061a06190618061706170616061506140613,0x628062706260626062506250624062406230623062306220622062106210620,0x631063106300630062f062f062e062e062d062d062c062c062b062a06290629,0x639063806380637063706370636063606350634063306330633063206320632,0x6430642064106400640063f063e063e063d063d063c063c063b063b063b063a,0x64f03a6064e064d064c064b064a064906490648064806470646064606450644,0x65c065b065a06590658039a0657039c039d0656065506540653065206510650,0x66506640663066206610660065f038d038e038f039003910392065e065d065c,0x66d066d066c066c066b066a066a066906680667066603820383038403850385,0x6770676067606760675067506740674067306730673067206710670066f066e,0x67d067c067b067b067b067a067a036503640364067906790679067806770677,0x6860686068506840684068306830682068106800680067f067e067e067e067d,0x69206910690068f068e068d068c068c068b068b068a068a0689068906880687,0x69e069e069d069c069b069b069a069906980697069706960695069506940693,0x34503460347034804ec04ec04eb04ea04e904e904e806a206a106a006a0069f,0x6ae06ad06ac06ab06aa06a906a8016506a706a606a506a506a4016b06a30345,0x4fb04fb04fa04f904f804f704f706b706b606b506b406b306b206b106b006af,0x1450146014601470148014801490149014a014a014b04fe014c04fd014d04fc,0x33e033e033e033e033e033e033e033e01420142014201420143014401440144,0x13e013e013e013f01400140014001400141033e033e033e033e033e033e033e,0x4ff06b8033a033c033c01370138013801390139013a013a013b013c013c013d,0x6bd06bc06bb06ba06b905090508050705070506050505040503050205010500,0x31c031c031e06c806c706c706c606c506c4032306c306c206c106c006bf06be,0x6d106d006d006cf06ce06cd06cc06cc06cb06ca06c906c90112031a031b031c,0x6dd06dd06dc06db06da06d906d906d806d806d706d606d506d406d306d206d2,0x6e806e706e706e606e506e506e406e406e306e206e206e106e006df06df06de,0x6f306f206f106f106f106f006f006ef06ee06ed06ed06ec06eb06ea06e906e8,0x6f806f806f806f706f706f706f706f706f606f606f606f506f506f406f406f4,0x704070307020701070006ff06fe06fd06fc06fc06fb06fb06fa06fa06fa06f9,0x70e070e02d002d102d2070d070c070b070a0709070907080707070607050705,0x2bf071b071a0719071807170716071502c802c807140713071207110710070f,0x728072707260725072402b507230723072207210720071f071e071d071c02bf,0x73507350734073307320731073107300730072f072e072d072c072b072a0729,0x73e073d073d073d073c073c073b073b073a0739073907380738073707370736,0x746074507450744074407430743074307420741074007400740073f073f073f,0x750074f074f074e074e074d074d074c074b074a074a07490749074807480747,0x759075807580757075607550755075407530753075207520751075107510750,0x764076407630762076107610760075f075f075e075e075d075c075c075b075a,0x5b707710770076f076e076d076c076b076a076a076907680767076607660765]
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

def localPhase4 : Phase := ⟨128,64,744,24⟩
def refs4 : Array ℕ := #[0x77c077b077b077a077907780777077607750774077300580772005b005c005d,0x5d205d105d005d005cf05ce05cd05cc05cc05cb05ca05c905c805c705c605c6,0x2430782078107810780077f077e077d040d040c040c040b040b040a040a0409,0x2d002d002d002e002d002d002d002d078507840784078405d9078307830244,0x78c078b078b078a078a078a0789078907880787078607860786078607860786,0x79707960796079507940793079207920791079107900790078f078f078e078d,0x7a707a607a507a407a307a207a107a0079f079e079d079c079b079a07990798,0x7b507b407b307b207b107b007af07ae07ad07ad07ac07ab07aa07a907a907a8,0x7c307c207c207c107c007bf07be07bd07bc07bb07ba07b907b807b707b607b6,0x7ce07ce07cd07cd07cc07cb07ca07c907c907c807c707c707c607c507c407c4,0x7d807d707d607d607d507d507d407d407d307d307d307d207d107d007d007cf,0x7e107e107e007e007df07df07de07de07dd07dd07dc07dc07db07da07d907d9,0x7e907e807e807e707e707e707e607e607e507e507e407e407e407e307e207e2,0x7f207f107f007ef07ef07ee07ee07ee07ed07ec07eb07eb07ea07ea07ea07e9,0x1d401d407fe07fd07fc07fb07fa07f907f907f807f807f707f607f507f407f3,0x80b080a0809080801c801c90807080608050804080308020801080007ff01d2,0x81308120811081001ba01bb01bc01bc01bd01be01bf080f080e080d080c080b,0x819081908180818081701ad01ad01ae01af01b001b101b20816081508140814,0x82308220822082108200820081f081f081e081e081e081d081d081c081b081a,0x829082808270827082708260826019401930193082508250825082408230823,0x8320832083108300830082f082f082e082d082c082c082b082a082a082a0829,0x69206910690083b083a08390838083808370837083608360835083508340833,0x8400840083f083e083d083d083c069906980697069706960695069506940693,0x16c016d016e016f084908490848084708460846084508440843084208420841,0x6ae06ad06ac06ab06aa06a906a8016506a706a606a506a506a4016b06a3016c,0x4fb04fb04fa04f904f804f704f706b706b606b506b406b306b206b106b006af,0x13d0146014601470148014801490149014a014a014b04fe014c04fd014d04fc,0x14101410141014101410141014101410140014001400140013f013e013e013e,0x13e013e013e013f014001400140014001410141014101410141014101410141,0x850084f013301350135084e084d084d084c084c084b084b084a013c013c013d,0x85f085e085d085c085b085a0859085808580857085608550854085308520851,0x86c086c086b086a08690869086808670866011c086508640863086208610860,0x87808770877087608750874087308730872087108700870086f086e086d086c,0x8830883088208810880087f087f087e087e087d087c087c087b087a08790879,0x88d088c088c088b088a088a0889088908880887088708860886088508850884,0x89508950894089408940893089300e100e00892089208910890088f088e088d,0x89c089c089c089b089b089a089a089a08990899089908980898089708970896,0x8a708a608a508a408a308a208a108a108a008a0089f089f089e089e089e089d,0x8b308b308b208b108b008af08ae00cd08ad08ac08ac08ab08aa08a908a808a8,0x8be08bd08bc00bb08bb08ba08b908b808b708b708b608b500c300c400c508b4,0x8cb08ca08c908c808c708c608c508c508c408c300b308c208c108c008bf08be,0x8d908d808d708d608d508d408d408d308d208d108d008d008cf08ce08cd08cc,0x8e108e008e008e008df08df08de08de08dd08dd08dd08dc08dc08db08db08da,0x8e908e808e808e708e708e608e608e508e408e408e308e308e308e208e208e1,0x8f308f208f208f108f108f008f008ef08ee08ed08ed08ec08ec08eb08eb08ea,0x8fc08fb08fb08fa08f908f808f808f708f608f608f508f508f408f408f408f3,0x9070907090609050904090409030902090209010901090008ff08ff08fe08fd,0x5d09140913091209110910090f090e090d090d090c090b090a090909090908]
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

def localPhase5 : Phase := ⟨192,64,648,24⟩
def refs5 : Array ℕ := #[0x91d091c091b091a091909180917000900070916000500050003091500010000,0x9290929092809270926092509250924092409230922092209210920091f091e,0x280027002700270025002509310930092f00210021092e092d092c092b092a,0x9330932093209320932093209320932002b002b002b002b002b002a002a0028,0x93b093b093a0939093809380938093709360935093509350935093409340933,0x945094409440943094309420941094109400940093f093f093e093e093d093c,0x9530953095209510950094f094e094d094d094c094b094a0949094809470946,0x5d005c005b005a00590059095c095b095a0959095809570956095509550954,0x967096609660965096409630962096209610960095f095f095e095d005e005e,0x9760975097409730972097109710970096f096e096d096c096b096a09690968,0x982098109810980097f097e097d097c097b097a097a09790979097809780977,0x98b098a09890989098809880988098709860985098509840984098309830982,0x99009900990098f098f098f098f098f098e098d098d098c098c098c098c098b,0x99a099909990998099809970996099509940994099309930992099209920991,0xa809a100a700a600a500a409a000a2099f00a1099e099d099c099c099b099b,0xb800b700b609a300b400b309a200b100b000b000ae00ad00ac00ab00aa00a9,0x9a500c400c409a400c200c100c000c000bf00be00bd00bc00bb00ba00b900b8,0x9b109b109b009b009af09ae09ad09ac09ab09aa09a909a909a809a709a609a6,0x9bc09bb09bb09ba09b909b809b709b709b609b609b609b509b509b409b309b2,0x9c409c409c409c309c309c209c109c109c009bf09bf09be09be09bd09bc09bc,0x9ce09cd09cd09cc09cc09cb09cb09ca09c909c809c809c709c709c609c609c5,0x9d809d709d609d509d509d409d409d409d309d309d209d109d009cf09cf09ce,0x9e209e209e109e009df09df09de09dd09dd09dc09dc09db09da09da09d909d9,0x1150114011309ed011109ec09eb09ea09e909e909e809e709e609e509e409e3,0x9f809f7012209f609f509f409f309f309f209f109f0011909ef09ee01160115,0x13101310130012f012e012d012d012c012b012a0129012809fa09f901250125,0x13d013c013c013b013a013a0139013901380138013701360135013401330132,0x14101410141014101410141014101410140014001400140013f013e013e013e,0x9fc09fc014509fb014301430142014001410141014101410141014101410141,0xa0a0a090a080a070a060a050a050a040a030a030a020a010a0009ff09fe09fd,0xa190a180a170a160a150a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0b,0x16c016c0a24016a0a230a230a220a210a200a1f0a1e0a1d0a1c0a1b0a1b0a1a,0xa2e0a2d0a2d0a2c0a2b0a2a0a290a290a280a270a260a260a250a24016c016c,0xa3b0a3b0a3a0a390a380a370a370a360a350a340a330a330a320a310a300a2f,0xa480a470a460a460a450a440a430a420a410a410a400a3f0a3f0a3e0a3d0a3c,0xa4f0a4f0a4f0a4e0a4e0a4e0a4d0a4d0a4c0a4c0a4b0a4b0a4a0a490a490a48,0xa550a550a550a540a530a520a520a520a510a510a510a510a510a500a500a50,0x1a801a701a601a501a401a301a201a201a101a10a590a590a580a570a570a56,0x1b501b501b401b301b201b101b001af01ae01ad01ad01ac01ab01aa01a901a9,0x1c401c301c201c101c001bf01be01bd01bc01bc01bb01ba01b901b801b701b6,0xa6001d00a5f0a5e0a5d0a5c0a5b0a5b0a5a01ca01c801c801c701c601c501c4,0xa6c0a6c0a6b0a6b0a6a0a690a690a680a680a670a660a650a640a630a620a61,0xa760a750a750a740a730a720a710a710a700a700a700a6f0a6f0a6e0a6e0a6d,0xa800a7f0a7e0a7e0a7e0a7d0a7d0a7c0a7b0a7a0a790a780a780a770a770a77,0xa890a890a890a880a880a870a870a860a850a840a840a830a830a820a820a81,0xa940a930a930a920a920a910a910a900a8f0a8f0a8e0a8d0a8c0a8c0a8b0a8a,0xaa10aa00a9f0a9e0a9d0a9c0a9b0a9a0a9a0a990a980a970a960a960a950a95,0x21a0aac021802160aab0aaa0aa90aa80aa70aa60aa50aa40aa30aa30aa2]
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

def localPhase6 : Phase := ⟨192,32,672,48⟩
def refs6 : Array ℕ := #[0xab50ab40ab40ab30ab20ab10ab003f50aaf0aae03f103f103ef0aad03ed03ec,0xac10ac10ac00ac00abf0abe0abe0abd0abc0abb0aba0ab90ab80ab70ab60ab6,0xacb0aca0aca0ac90ac80ac80ac70ac70ac60ac50ac50ac40ac40ac30ac30ac2,0x417041704170acf0acf0acf0acf0acf0ace0ace0acd0acd0acd0acc0acc0acc,0x24d024d024c0ad0024b024b024b024a02490249024802480248041704170417,0xad90ad80ad70ad60ad60ad50ad5003b0ad40ad40ad30ad30ad20ad2024f0ad1,0xae502590ae40ae30ae20ae20ae10ae00adf0ade0ade0add0adc0adb0ada0ada,0xaec02660265026402630263026102600aeb0aeb0aea0ae90ae80ae70ae70ae6,0xaf70af60af60af50af40af30af20af20af10af00aef0aef0aee0aed02670267,0xb070b060b050b040b030b020b010b000aff0afe0afd0afc0afb0afa0af90af8,0x8e20b120b110b110b100b0f0b0e0b0d0b0c0b0b0b0b0b0a0b0a0b090b090b08,0xb1a0b190b190b190b180b180b170b17008f008f0b160b160b150b140b130b13,0xb210b200b200b1f0b1f0b1f0b1e0b1e0b1d0b1d0b1c0b1c0b1c0b1c0b1b0b1a,0xb2c0b2b0b2a0b290b280b270b270b270b260b250b240b240b230b220b220b20,0xb390b380b370b3602ab0b350b340b330b320b310b300b2f0b2e0b2e0b2d0b2d,0x2bf02be02bd02bc02bb02ba0b3d0722072302b60b3c02b40b3b02b102b10b3a,0xb41071107110b400b3f071402c80b3e02c702c602c502c40719071a071b02bf,0xb4e0b4e0b4d0b4d0b4c0b4b0b4b0b4a0b490b480b470b460b450b440b430b42,0xb590b580b570b570b560b560b550b540b530b520b520b510b510b500b500b4f,0xb600b5f0b5e0b5e0b5e0b5d0b5d00ea00eb0b5c0b5c0b5b0b5b0b5a0b590b59,0xb6a0b6a0b690b680b680b670b670b660b650b640b640b630b630b620b610b60,0x9d809d709d60b720b720b710b700b700b6f0b6f0b6e0b6d0b6c0b6b0b6b0b6a,0x9e209e20b7909e00b780b780b770b760b760b750b750b740b7309da09d909d9,0x11501140b7d09ed01110b7c0b7b0b7a09e909e909e809e709e609e409e409e3,0xb800b7f0b7e0120011f011e09f3011d011b011a09f00119011809ee01160115,0x13101310130012f012e012d012d012c012b012a0129012809fa0b830b820b81,0xb850b840b84084a084b084b084c084c084d084d084e01360135013401330132,0xa510a510a510a510a510a510a510a510a520a520a520a520b870b860b860b86,0xb8b0b8b0b8a0b890b880b880b870b870a510a510a510a510a510a510a510a51,0xb980b970b960b950b950b940b930b930b920b910b900b8f0b8e0b8e0b8d0b8c,0xba60ba50ba40ba30ba20ba20ba10ba00ba00b9f0b9e0b9d0b9c0b9b0b9a0b99,0x11501150bb106c80bb00bb00baf0bae0bad0bac0bab0baa0ba90ba80ba80ba7,0xbb80bb70bb70bb60bb50bb40bb30bb30bb206ca06c906c90112011301140115,0xbc50bc50bc40bc40bc30bc20bc10bc00bbf0bbe0bbd0bbd0bbc0bbb0bba0bb9,0xbd10bd00bd00bcf0bce0bcd0bcc0bcc0bcb0bcb0bca0bc90bc90bc80bc70bc6,0xbd60540053f053f053e053e053e053d0bd50bd40bd404bb04bc0bd30bd20bd2,0xbdc0bdc0bdb0bda0bda0bda0bd90bd90bd80bd80bd80bd80bd70bd70bd70bd6,0xbe10be00bdf054c054b054a05490549054805480bde0bde0bdd0bdd0bdd0bdc,0xbe90be90be80be70be602d302d405550554055305530be50be40be30be20be2,0x56505640563056205610bee0bed0bec0beb0beb02c9055d055c055b055a0bea,0xbf70bf60bf50bf4056d056c056b056b056a05690bf30bf20bf10bf00bef0565,0xbff0bff0bfe0bfe0bfd0bfc0bfc0bfb0bfb0bfa05750bf905740bf805710571,0xc0a0c090c090c090c080c070c060c060c050c050c050c040c030c020c010c00,0x590058f058e0c120c110c110c110c100c0f0c0e0c0e0c0d0c0c0c0b0c0a0c0a,0xc1c0c1b0c1b0c1a0c1a0c190c190c180c170c160c150c140c130c1305900590,0xc270c260c260c250c250c240c230c230c220c210c200c200c1f0c1f0c1e0c1d,0xc320c320c310c300c2f0c2e0c2d0c2c0c2c0c2b0c2b0c2a0c290c290c280c28,0x3ec05b605b505b405b205b20c3905b00c380c380c370c360c350c340c340c33]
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

def localPhase7 : Phase := ⟨224,32,672,48⟩
def refs7 : Array ℕ := #[0xab50c3c0ab40ab30c3b0ab10ab00ab00aaf0aae0c3a03f103ef0aad03ed03ec,0xc430ac10c420ac00abf0c410abe0c400abd0abb0c3f0aba0ab80c3e0c3d0ab6,0xacb0aca0ac90ac90ac80ac80ac70ac70ac50ac50ac50ac40ac40ac30ac30ac2,0x24802480248024802480248024802480acd0acd04160acd04160acb0acb0acb,0xc480c480c480c470c470c460c460ad00c450c440c440c440249024902490249,0x94509440c5209430c51094209410c500c4f0c4e0c4d0c4c0c4b0c4a0c4a0c49,0xc590c590c580c570c560c550c540c53094d094b094b094a0949094809470946,0xaec026602650264026302630c610c600c5f0aeb0c5e0c5d0c5c0c5b0c5b0c5a,0xc680c670c660c650c640c630c620af20af10af00aef0aef0aee0aed02670267,0xc740c740c730c730c720c710c700c6f0c6f0c6e0c6d0c6c0c6b0c6a0c690c69,0xc800c7f0c7e0c7e0c7d0c7d0c7c0c7b0c7a0c790c790c780c780c770c760c75,0xc850c850c850c840c840b1a0b1a0b1a0c830c830c820c82009000910c810c81,0xc8a0c8a0c8a0c890c890c890c880c880c870c870c870c870c860c860c860c85,0xb2c0b2a0b2a0c910c900b270c8f0c8f0b250c8e0c8d0c8d0c8c0c8b0c8b0c8a,0xb390b380b370b3602ab0b350b340b330b320b310b300b2f0b2e0c930b2d0c92,0x2bf02be02bd0c9402bb02ba0b3d0722072302b602b502b40b3b02b202b10b3a,0xc9a0c990c990c980b3f0c970b3e0b3e0c9602c602c502c40c95071a071b02bf,0xca40ca40ca30ca30ca20ca10ca10ca00ca00c9f0c9e0c9e0c9d0c9c0b420c9b,0xcae0cad0cad0cac0cab0cab0caa0caa0ca90ca80ca80ca70ca70ca60ca60ca5,0x9c909c809c809c709c70b610b610b600cb10cb00cb000ed00ed0caf0caf0caf,0xcbb0cba0cba0cb90cb90cb80cb80cb70cb60cb50cb50cb40cb40cb30cb209c9,0xcc40cc30cc30cc20cc20cc10cc00cc00cbf0cbe0cbd0cbd0cbc0cbc0cbc0cbb,0xcd00cd00ccf0cce0ccd0ccc0ccb0cca0cca0cc90cc90cc80cc70cc60cc50cc5,0x11501140b7d09ed0b7c0b7c0cd70b7a0cd60cd60cd50cd40cd30cd20cd20cd1,0xcd80b7f0b7e09f609f509f409f3011d09f209f109f00119011809ee01160115,0x13101310130012f012e012d012d012c012b012a0129012809fa0b830b820b82,0xb850b840b84084a084b084b084c084c084d084d084e01360135013401330132,0xa510a510a510a510a510a510a510a510a520a520a520a520b870b860b860b86,0xcd90cd90b8c0a4c019b019b0b890b890a4f0a4f0a4f0a4f0a500a500a500a50,0xce50ce40ce30ce20ce10ce00ce00cdf0cde0cde0cdd0cdc08220cdb0cdb0cda,0xcf00cf00cef0cee0ced0ced0cec0ceb0ceb0cea0cea0ce90ce80ce80ce70ce6,0x11501150bb10cfb0cfa0bb00cf90cf80cf70bad0cf60cf50cf40cf30cf20cf1,0xd040d030d030d020d010d000cff0cff0bb20cfe0cfd0cfd0cfc0bb101150115,0xd110d110d100d0f0d0e0d0d0d0d0d0c0d0b0d0a0d090d090d080d070d060d05,0x4ba0d1d0d1c0d1b0d1a0d190d180d180d170d170d160d150d150d140d130d12,0xbd80d230d230d230d220d220d2205400d210d200d200d1f0d1f0d1e04b904b9,0xd290d290d280d260d270d260d260d260d250d250d250d250d240d240d240d24,0xbe10be00bdf054c054b054a05490549054805480bde0bde0bdd0d2a0d2a0bdc,0xbe90be90be80be70be602d302d405550554055305530be50be40be30be20be2,0x56505640563056205610bee0bed0bec0beb0beb02c9055d055c055b055a0bea,0xd2e0bf50bf50d2d056d0d2c056b0d2b056a05690bf30bf20bf10bf00bef0565,0xd380d380d370d370d360d350d350d340d340d330d320d320d310d300d2f0d2f,0x6290d420d410d410d400d3f0d3e0d3e0d3d0d3d0d3c0d3b0d3b0d3a0d3a0d39,0xd4a0c150c150d490d480d480d470d470d460d450d450d440d43062806280629,0xd540d530d530d520d520d510d510d500d4f0d4e0d4d0d4c0d4c0d4b0d4b0d4a,0xd5f0d5e0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d580d570d570d560d55,0xd6b0d6b0d6a0d690d680d670d660d650d650d640d640d630d620d620d610d60,0x3ec05b60d7305b405b20d720c390d710c380d700c370d6f0d6e0d6d0d6d0d6c]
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

def localPhase8 : Phase := ⟨192,64,720,24⟩
def refs8 : Array ℕ := #[0xd7c0d7b0d7a0d790d780d770d7605c005be0d7505bc05bc05ba0d7405b805b7,0xd880d880d870d860d850d840d840d830d830d820d810d810d800d7f0d7e0d7d,0x414041304130413041104110d8f040f0d8e05d705d70d8d0d8c0d8b0d8a0d89,0xd910d900d900d900d900d900d900d90024a024a024a024a024a041504150414,0xd980d970d960d950d940d940d94093709360d930d930d930d930d920d920d92,0xda20da10da10da00da00d9f0d9e0d9e0d9d0d9d0d9c0d9c0d9b0d9b0d9a0d99,0xdb00db00daf0dae0dad0dac0dab0daa0daa0da90da80da70da60da50da40da3,0x606060506040603060206020db90db80db70db60db50db40db30db20db20db1,0xdc40dc30dc30dc20dc10dc00dbf0dbf0dbe0dbd0dbc0dbc0dbb0dba06060606,0xdd30dd20dd10dd00dcf0dce0dce0dcd0dcc0dcb0dca0dc90dc80dc70dc60dc5,0x5860ddc0ddc0c090c080ddb0dda0dd90dd80dd70dd70dd60dd60dd50dd50dd4,0xde40de40de30de30de20de20de20de10de00ddf0ddf0dde0dde0ddd0ddd0586,0xde90de90de90de80de80de80de80de80de70de60de60de50de50de50de50de4,0xdf20df10df10df00df00def0dee0dee0ded0ded0dec0dec0deb0deb0deb0dea,0x64f0df9064e064d064c064b0df806490df706480df60df50df40df40df30df3,0x65c065b065a0dfa0658039a039b039c039d039d065506540653065206510650,0xdfc066306630dfb06610660065f038d038e038f039003910392065e065d065c,0xe080e080e070e070e060e050e040e030e030e020e010e000dff0dfe0dfd0dfd,0x5320bcf0bcf0bcf0bce0e0e0d180d180e0d0e0d0e0d0e0c0e0b0e0a0e0a0e09,0xe160e160e160e150e150e140e130e130e120e110e110e100e100e0f05320532,0xe200e1f0e1f0e1e0e1e0e1d0e1d0e1c0e1b0e1a0e1a0e190e190e180e180e17,0xe2a0e290e280e270e270e260e260e260e250e250e240e230e220e210e210e20,0xe340e340e330e320e310e310e300e2f0e2f0e2e0e2e0e2d0e2c0e2c0e2b0e2b,0x345034603470e3f04ec0e3e0e3d0e3c0e3b0e3b0e3a0e390e380e370e360e35,0xe4a0e4906ad0e480e470e460e450e450e440e430e4206a50e410e4006a30345,0x4fb04fb04fa04f904f804f704f706b706b606b506b406b30e4c0e4b06b006b0,0x1450146014601470148014801490149014a014a014b04fe014c04fd014d04fc,0x33e033e033e033e033e033e033e033e01420142014201420143014401440144,0xe4e0e4e013d0e4d013f013f014001400141033e033e033e033e033e033e033e,0xe5c0e5b0e5a0e590e580e570e570e560e550e550e540e530e520e510e500e4f,0xba60ba50e670ba30ba20e660e650e640e630e620e610e600e5f0e5e0e5d0e5d,0x31c031c0e6806c80bb00bb00baf0bae0bad0bac0bab0baa0ba90ba80ba80ba7,0xd040d030d030d020d010d000cff0cff0bb20cfe0cfd0cfd0cfc0e68031c031c,0xd110d110d100d0f0d0e0d0d0d0d0d0c0e6b0e6a0e690d090d080d070d060d05,0x4b90d1d0d1c0d1c0e720e710e700e6f0e6e0e6e0e6d0e6c0d150d140d130d12,0xe760d240d240bd80bd80bd80bd70bd70e750e750e740e740e730d1e0d1e04b9,0xe7b0e7b0e7b0e7a0e790e790e790e790e780e780e780e780e780e770e770e77,0x704070307020701070006ff06fe06fd06fc06fc0e7f0e7f0e7e0e7d0e7d0e7c,0x70e070e02d002d102d2070d070c070b070a0709070907080707070607050705,0x2bf071b071a0719071807170716071502c802c807140713071207110710070f,0xe8607260e850e840e830e820e810e810e800721071f071f071e071d071c02bf,0xe920e920e910e910e900e8f0e8f0e8e0e8e0e8d0e8c0e8b0e8a0e890e880e87,0x45e0e9a0e9a0e990e980e980e970e970e960dd80dd80e950e950e940e940e93,0xea20ea10ea00ea00ea00e9f0e9f0e9e0e9d0e9c0e9c0e9b0e9b045d045d045d,0xeab0eab0eab0eaa0eaa0ea90ea90ea80ea70ea60ea60ea50ea50ea40ea40ea3,0xeb60eb50eb50eb40eb40eb30eb30eb20eb10eb10eb00eaf0eae0eae0ead0eac,0xec40ec30ec20ec10ec00ebf0ebe0ebd0ebd0ebc0ebb0eba0eb90eb90eb80eb7,0x5b707710ecf076f076d0ece0ecd0ecc0ecb0eca0ec90ec80ec70ec60ec60ec5]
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

def localPhase9 : Phase := ⟨192,64,744,24⟩
def refs9 : Array ℕ := #[0xed80ed70ed60ed50ed40ed30ed2077707750ed10773077307720ed0005c005d,0xd880d880d870d860d850d840d840d830d830d820d810d810d800d7f0d7e0d7d,0x243078207820782078007800edf077e0ede040d040d0edd0edc0edb0eda0ed9,0x93309320932093209320932093209320ee005d905d905d905d9078307830243,0xee90ee80ee70ee60ee50ee50ee50ee40ee30ee20ee20ee20ee20ee10ee10ee1,0xef30ef20ef20ef10ef10ef00eef0eef0eee0eee0eed0eed0eec0eec0eeb0eea,0xf010f010f000eff0efe0efd0efc0efb0efb0efa0ef90ef80ef70ef60ef50ef4,0x7b507b407b307b207b107b10f0a0f090f080f070f060f050f040f030f030f02,0xf160f150f150f140f130f120f110f100f0f0f0e0f0d0f0d0f0c0f0b07b607b6,0xf250f240f230f220f210f200f200f1f0f1e0f1d0f1c0f1b0f1a0f190f180f17,0x3b80f310f310f300f2f0f2e0f2d0f2c0f2b0f2a0f2a0f290f280f270f270f26,0xf380f380f370f370f360f360f360f3506360f340f340f330f330f320f3203b8,0xf3d0f3d0f3d0f3c0f3c0f3c0f3c0f3c0f3b0f3b0f3b0f3a0f3a0f3a0f390f38,0xf460f450f450f440f440f430f420f420f410f400f3f0f3f0f3e0f3e0f3e0f3d,0x1d40f4e07fe07fd07fc07fb0f4d07f90f4c07f80f4b0f4a0f490f480f470f47,0x80b080a080901c701c801c901ca080608050805080308020801080007ff01d2,0xf50081108110f4f01ba01bb01bc01bc01bd01be01bf080f080e080d080c080b,0xf5b0f5b0f5a0f5a0f590f580f570f560f560f550f540f540f530f520f510f51,0x35e0f640f640f630f620f610f600f600f5f0f5f0f5f0f5e0f5e0f5d0f5d0f5c,0xf6a0f6a0f6a0f690f690f680681068106820f670f670f660f660f65035e035e,0xf740f730f730f720f720f710f710f700f6f0f6e0f6e0f6d0f6d0f6c0f6c0f6b,0xe2a0e290e280f7b0f7b0f7a0f7a0f7a0f790f790f780f770f760f750f750f74,0xf800f800f7f0f7e0f7d0f7d0f7c0e2f0e2f0e2e0e2e0e2d0e2c0e2c0e2b0e2b,0x16c016d016e0f8b08490f8a0f890f880f870f870f860f850f840f830f820f81,0xe4a0e4906ad0e480e470e460e450e450e440e430e4206a50e410e4006a3016c,0x4fb04fb04fa04f904f804f704f706b706b606b506b406b30e4c0e4b06b006b0,0x13d0146014601470148014801490149014a014a014b04fe014c04fd014d04fc,0x14101410141014101410141014101410140014001400140013f013e013e013e,0xe4e0e4e013d0e4d013f013f0140014001410141014101410141014101410141,0xb980b960f8f0b950f8e0b930b930f8d0b910b910b8f0f8c0b8e0e510e500e4f,0xf970f960f950f940f930f920ba10ba00f910b9f0b9e0f900b9c0b9b0b990b99,0x86c086c0fa2086a0fa10fa10fa00f9f0f9e0f9d0f9c0f9b0f9a0f990f990f98,0xfac0fab0fab0faa0fa90fa80fa70fa70fa60fa50fa40fa40fa30fa2086c086c,0xfb90fb90fb80fb70fb60fb50fb50fb40fb30fb20fb10fb10fb00faf0fae0fad,0x2e50fc60fc50fc50fc40fc30fc20fc10fc00fbf0fbe0fbd0fbd0fbc0fbb0fba,0xfce0fce0fce0fcd0fcd0fcd0fcc0fcc0fcb0fcb0fca0fc90fc80fc70fc702e5,0xfd50fd50fd50fd40fd30fd20fd20fd20fd10fd10fd10fd10fd10fd00fd00fcf,0x8a708a608a508a408a308a208a108a108a008a00fd90fd90fd80fd70fd70fd6,0x8b308b308b208b108b008af08ae00cd08ad08ac08ac08ab08aa08a908a808a8,0x8be08bd08bc00bb08bb08ba08b908b808b708b708b608b500c300c400c508b4,0xfe008c90fdf0fde0fdd0fdc0fdb0fdb0fda08c308c208c208c108c008bf08be,0xfed0fec0feb0feb0fea0fe90fe90fe80fe70fe60fe50fe50fe40fe30fe20fe1,0x2890ff50ff50ff40ff30ff30ff20ff20ff10ff10ff10ff00ff00fef0fef0fee,0xffe0ffd0ffc0ffc0ffc0ffb0ffb0ffa0ff90ff80ff80ff70ff70ff60ff60288,0x1007100710071006100610051005100410031002100210011001100010000fff,0x10121011101110101010100f100f100e100d100d100c100b100a100a10091008,0x1020101f101e101d101c101b101a101910191018101710161015101510141013,0x5d0914102b09120910102a1029102810271026102510241023102210221021]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  by_cases hcut0 : φ ≤ ((192:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((128:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((696:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((696:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((696:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
          182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((696:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((720:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((696:ℝ)*(Real.pi/768)) ((720:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
          182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((720:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((744:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((720:ℝ)*(Real.pi/768)) ((744:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
            182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((744:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL0 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((720:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((720:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((672:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((648:ℝ)*(Real.pi/768)) ((672:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((672:ℝ)*(Real.pi/768)) ((720:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((224:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((224:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((224:ℝ)*(Real.pi/768)) ((256:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR0.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((720:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((744:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((720:ℝ)*(Real.pi/768)) ((744:ℝ)*(Real.pi/768)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
          182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((744:ℝ)*(Real.pi/768)) ((768:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
          182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
