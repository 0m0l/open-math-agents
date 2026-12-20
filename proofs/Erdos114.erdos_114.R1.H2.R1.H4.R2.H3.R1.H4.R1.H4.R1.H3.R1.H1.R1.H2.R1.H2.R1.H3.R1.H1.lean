import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
def localGrid : Grid := ⟨1024,32,32,24,1024⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 755/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f0000,0x400000,0x400001,0x200020410002,0x200020410003,0x2d002d420004,0x2d002d420005,0x370037430006,0x410037430107,0x4a0040440108,0x520048450109,0x54004845010a,0x5b004f46010b,0x5e004f46010c,0x62005547010c,0x64005547010d,0x70005b48020d,0x73005b48020e,0x77005b48020f,0x7a006049020f,0x7d0060490210,0x8000654a0210,0x8300654a0211,0x89006a4b0212,0x8c006a4b0213,0x97006f4c0313,0x9a006f4c0314,0x9d00744d0314,0xa000744d0315,0xa600784e0316,0xa900784e0317,0xab007c4f0317,0xae007c4f0318,0xb00081500318,0xbc0081500419,0xc1008451041a,0xc5008451041b,0xc7008852041b,0xca008852041c,0xd2008852051c,0xd8008c53051d,0xdb008c53051e,0xe3008c53061e,0xe7008c53061f,0xed008c53071f,0xec008852071f,0xea008451071f,0xe6008451071e,0xe9008150081e,0xe5008150081d,0xe3007c4f081d,0xdc00794e081c,0xde00854d091c,0xd900854d091b,0xd200854c091a,0xd000854b091a,0xcb00854b0919,0xc800844a0919,0xc300844a0918,0xc4008d490a18,0xbe008c490a17,0xb70089480a16,0xb10088480a15,0xae0086470a15]
  | 1 => #[0xa90085470a14,0xa60083460a14,0xa00081460a13,0x98007c450a12,0x9a0081450b12,0x94007d450b11,0x91007b440b11,0x8b0077440b10,0x850074440b0f,0x810071430b0f,0x7b006d430b0e,0x750068430b0d,0x710065420b0d,0x6b0060420b0c,0x6c0062420c0c,0x66005d420c0b,0x5a0054410c0a,0x54004e410c09,0x4d0048410c08,0x3f003c400c07,0x380035400c06,0x30002e400c05,0x280026400c04,0x280027400d04,0x1f001f400d03,0x160016400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0d01,0x3f0d02,0x3f0e03,0x1300123f0e04,0x2100203f0e05,0x2c002a3f0e06,0x3600333f0e07,0x3f003b3f0e08,0x4800433f0e09,0x580052400e0a,0x60005a400f0b,0x680060400f0c,0x6f0066400f0d,0x7a006f410f0e,0x810074410f0f,0x88007a410f10,0x8b007d420f10,0x920082420f11,0x9a0089421012,0x9d008c431012,0xa40090431013,0xab0095431014,0xad0097441014,0xb4009b441015,0xbd00a2451016,0xc400a5451017,0xc600a7461017,0xce00af461118,0xd100b0471118,0xd700b4471119,0xd900b6481119,0xe000b948111a,0xe200ba49111a,0xe800bd49111b,0xea00bf4a111b]
  | 2 => #[0xf100c24a111c,0xf500c84b121c,0xfc00ca4b121d,0xfd00cb4c121d,0xff00cd4d121d,0x10600cf4d121e,0x10700d04e121e,0x10e00d24e121f,0x11000d34f121f,0x11200d84f131f,0x11400d950131f,0x11500da51131f,0x11700db52131f,0x11900e052141f,0x11300de52141e,0x10c00dc52141d,0x10600d952141c,0x10600dc51151c,0xff00d851151b,0xf900d551151a,0xf000d0501519,0xea00cc501518,0xe800cb4f1518,0xe100c74f1517,0xdb00c34f1516,0xda00c34e1616,0xd400bf4e1615,0xcb00b94d1614,0xc500b44d1613,0xc200b24c1613,0xbc00ad4c1612,0xb900ab4b1612,0xb300a64b1611,0xaa009f4a1610,0xa1009749160f,0x9b009249160e,0x92008b48170d,0x8b008548170c,0x88008247170c,0x82007d47170b,0x7e007946170b,0x78007346170a,0x71006e461709,0x6d006a451709,0x670064451708,0x5c005a441707,0x50004f431706,0x4a0048431705,0x440042421705,0x3d003c421704,0x360035421703,0x2e002d411803,0x260026411802,0xe000e401801,0x401800,0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3c1805,0x3b1805,0x3b1806]
  | 3 => #[0x3a1806,0x3a1807,0x400033a1908,0xa0007391909,0x10000c39190a,0x10000b38190a,0x17001338190b,0x30002b38190c,0x35002f37190d,0x45003e37190e,0x52004b37190f,0x57004f361910,0x64005a361911,0x6f0064361912,0x7a006e361913,0x860079361a14,0x8f0081361a15,0x990089361a16,0xa30091361a17,0xac0099361a18,0xb500a0361a19,0xb900a4371a19,0xc200ab371a1a,0xcb00b2371a1b,0xce00b5381a1b,0xd700bb381a1c,0xd900be381b1c,0xdc00c0391b1c,0xe400c7391b1d,0xe800c93a1b1d,0xf000cf3a1b1e,0xf300d23b1b1e,0xf600d43c1b1e,0xfe00da3c1b1f,0x10100dc3d1b1f,0x10400df3e1b1f,0x10600e13f1b1f,0x10900e3401b1f,0x10b00e5411b1f,0x10c00e7411c1f,0x10e00e9421c1f,0x10800e5431c1e,0x10a00e7441c1e,0x10200e2441c1d,0x10400e3451c1d,0xfe00e0461c1c,0xf600db461c1b,0xf800dc471c1b,0xf100d7471c1a,0xe900d2471c19,0xe200cc471c18,0xe400ce481c18,0xdc00c9481c17,0xd600c5481d16,0xcf00bf481d15,0xc800b9481d14,0xc000b4481d13,0xb900ae481d12,0xaf00a5471d11,0xa8009f471d10,0xa10099471d0f,0x9a0093471d0e,0x90008a461d0d,0x890084461d0c]
  | 4 => #[0x82007d461d0b,0x7e007a451d0b,0x770074451d0a,0x70006d451d09,0x650063441d08,0x5e005c441d07,0x520051431d06,0x4b004a431d05,0x3e003d421d04,0x370036421d03,0x2e002e411d03,0x270027411d02,0x200020411d01,0xe000e401d01,0x401d00,0x3f1d00,0x3e1d00,0x3e1d01,0x3d1d02,0x3c1d03,0x3c1d04,0x3b1d04,0x700053b1d05,0x11000c3a1d06,0x1600113a1e06,0x1e0016391e07,0x24001b391e08,0x24001b381e08,0x2a0020381e09,0x2f0024371e0a,0x340027361e0b,0x38002a361e0c,0x38002a351e0c,0x3c002d351e0d,0x3c002d341e0d,0x400030341e0e,0x430039341e0f,0x430032331e0f,0x46003f331e10,0x460035321e10,0x4e0046321e11,0x55004c311e12,0x630059311e13,0x5c0052301e13,0x6a005f301e14,0x6300582f1e14,0x7100652f1e15,0x78006b2e1e16,0x8400762e1e17,0x7f00702d1e17,0x8b007b2d1e18,0x8600762c1e18,0x9200812c1e19,0x9900862b1e1a,0xa0008c2a1e1b,0xab00952a1e1c,0xa70091291e1c,0xb2009b291e1d,0xbd00a3291e1e,0xcc00af2a1e1f,0xcf00b32b1e1f,0xd300b62c1e1f,0xd600b92d1e1f,0xd900bc2e1e1f]
  | 5 => #[0xcf00b42e1e1e,0xd300b72f1e1e,0xd600bb301e1e,0xd000b6311e1d,0xd300b9321e1d,0xca00b2321e1c,0xcd00b5331e1c,0xc700b1341e1b,0xcb00b4351e1b,0xc100ad351e1a,0xc500b0361e1a,0xbc00a9361e19,0xbf00ac371e19,0xb600a5371e18,0xb900a6381d18,0xaf009f381d17,0xb300a3391d17,0xaa009b391d16,0xa500983a1d15,0xa100943b1d14,0x98008c3b1d13,0x9c00913c1d13,0x9300893c1d12,0x8f00863d1d11,0x86007e3d1d10,0x7e00763d1d0f,0x83007b3e1d0f,0x7a00743e1d0e,0x71006c3e1d0d,0x6e00693f1d0c,0x6600613f1d0b,0x5d00593f1d0a,0x5300513f1d09,0x520050401d08,0x4a0048401d07,0x41003f401d06,0x370036401d05,0x2e002d401d04,0x240024401d03,0x1a0019401d02,0x3f1d01,0x3e1d02,0x3e1d03,0x3e1c03,0x3d1c04,0x100013d1c05,0xf000e3d1c06,0xa00073c1c06,0x12000d3c1c07,0x12000d3b1c07,0x1900123b1c08,0x2800263b1c09,0x2c00283a1c0a,0x30002c391c0b,0x350030381c0c,0x44003f381c0d,0x3a0035371c0d,0x490043371c0e,0x4f0048361c0f,0x54004d351c10,0x5a0052341c11,0x600057331c12,0x66005c321c13,0x730067321c14]
  | 6 => #[0x6d0061311c14,0x79006c311c15,0x730066301c15,0x7d006f301b16,0x78006a2f1b16,0x8400742f1b17,0x7e006f2e1b17,0x8a00792e1b18,0x8500742d1b18,0x91007e2d1b19,0x8c00792c1b19,0x9700832c1b1a,0x93007f2b1b1a,0x9e00882b1b1b,0x9900842a1b1b,0xa5008d2a1b1c,0xa00089291b1c,0xac0092291b1d,0xa7008e281b1d,0xb30097281b1e,0xb00094281a1e,0xbb009d281a1f,0xae009128191e,0xa2008828191d,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x95007e2a191b,0x9900832b191b,0x8e00792b191a,0x82006f2b1919,0x8500712c1819,0x7900672c1818,0x7e006c2d1818,0x7200622d1817,0x6b005c2e1816,0x5e00502e1815,0x6500572f1815,0x56004a2f1814,0x5e0052301814,0x4f0044301813,0x57004c311813,0x48003e311812,0x510047321812,0x410038321811,0x4b0041331811,0x37002f331710,0x30002934170f,0x28002235170e,0x21001b36170d,0xa000636170c,0x19001437170c,0x5000337170b,0x38170a,0x391709,0x3a1708,0x3a1707,0x3b1706,0x3b1606,0x3c1605,0x3d1604,0x3d1603,0x3d1602,0x3e1602]
  | 7 => #[0x3e1601,0x3f1600,0x401600,0xd000d401601,0x180018401602,0x220022401603,0x220022401503,0x340033411504,0x3c003b411505,0x440042411506,0x4c0049411507,0x530050411508,0x5b0057411509,0x63005e41150a,0x6a006541150b,0x72006c41150c,0x71006a41140c,0x78007141140d,0x80007741140e,0x7c007440140e,0x84007a40140f,0x8b0080401410,0x930086401411,0x9600883f1412,0x9e008e3f1413,0xa100903e1414,0x9f008e3e1314,0xa700933e1315,0xab00953d1316,0xb3009b3d1317,0xaf00973c1317,0xb6009d3c1318,0xbb009f3b1319,0xb7009c3a1319,0xbf00a13a131a,0xc100a039121b,0xbd009d38121b,0xc600a238121c,0xc2009f37121c,0xc700a136121d,0xc3009e35121d,0xcc00a335121e,0xc800a034121e,0xc5009c34111e,0xc2009933111e,0xc7009b32111f,0xc3009831111f,0xbf009530111f,0xb8008d2f101f,0xb4008a2e101f,0xb000872d101f,0xa700812d101e,0xa3007c2d0f1e,0x9f00782c0f1e,0x9500712c0f1d,0x8b006a2c0f1c,0x8000622c0f1b,0x7c005d2c0e1b,0x7000542c0e1a,0x64004b2c0e19,0x6b00512d0e19,0x5e00472d0e18,0x50003b2d0e17,0x5800432e0e17]
  | 8 => #[0x4a00372e0e16,0x4500312e0d16,0x3e002d2f0d15,0x380028300d14,0x210014300d13,0x17000c310d12,0x20000320d11,0x320d10,0x330d10,0x330c0f,0x340c0e,0x350c0d,0x360c0c,0x360c0b,0x370c0b,0x370c0a,0x380c09,0x390c08,0x390b07,0x3a0b07,0x3a0b06,0x3b0b05,0x3c0b04,0x3c0b03,0x3d0b03,0x3d0b02,0x3e0b01,0x3e0a01,0x3f0a00,0x400a00,0x200020410a01,0x240024410a02,0x330032420a03,0x380037420a04,0x40003e430a04,0x450042430a05,0x490046430906,0x4f004b440906,0x54004f440907,0x5e0058450908,0x63005b450909,0x6d006346090a,0x72006646090b,0x7b006c47090c,0x79006947080c,0x7e006b47080d,0x82006d48080d,0x87006f48080e,0x8c007148080f,0x8f007349080f,0x940074490810,0x990075490811,0x9e0076490812,0x9e006c4a0712,0xa3006c4a0713,0xa8006c4a0714,0xad006c4a0715,0xb4006c4b0716,0xb9006c4b0717,0xbe006c4b0718,0xb9006a4b0618,0xbe006a4b0619,0xc3006a4b061a,0xc000654a061a]
  | 9 => #[0xc500654a061b,0xca00654a061c,0xc300654a051c,0xc700654a051d,0xc5006049051d,0xc9006049051e,0xc8005b48051e,0xbe005b48041e,0xbd005547041e,0xc0005547041f,0xbe004f46041f,0xbd004845041f,0xb0004845031f,0xae004044031f,0xac003743031f,0xaa003242031f,0xa8003241031f,0xa5003241031e,0x94002241021e,0x92002240021e,0x8f00223f021e,0x8b00223f021d,0x8800223e021d,0x8400223e021c,0x6700113d011c,0x6400113d011b,0x5f00103c011b,0x5c00103c011a,0x5600103b011a,0x52000f3b0119,0x3b0018,0x3a0018,0x3a0017,0x3a0016,0x390016,0x390015,0x390014,0x390013,0x390012,0x390011,0x390010,0x39000f,0x39000e,0x39000d,0x3a000c,0x3a000b,0x3a000a,0x3a0009,0x3b0008,0x3b0007,0x3b0006,0x3c0006,0x3c0005,0x3c0004,0x3d0004,0x3d0003,0x3d0002,0x3e0001,0x3f0300,0x400300,0xa0009400301,0x220021410302,0x260023410303,0x34002e420304]
  | 10 => #[0x38002f420305,0x430037430306,0x49003d430407,0x530041440408,0x5c0048450409,0x60004845040a,0x65004f46040a,0x69004f46040b,0x71005547040c,0x75005547040d,0x7b005b48050d,0x80005b48050e,0x87006049050f,0x8f00654a0510,0x96006a4b0511,0x9a006a4b0512,0xa1006f4c0513,0xa5006f4c0613,0xac00744d0614,0xb300784e0615,0xb700784e0616,0xb9007c4f0616,0xbe007c4f0617,0xc00081500617,0xc40081500618,0xc90081500718,0xcb0084510718,0xcf0084510719,0xd6008852071a,0xdc008c53071b,0xe0008c53071c,0xe2009054071c,0xe7009054081c,0xec009054081d,0xf2009355081e,0xf7009355091e,0xfb009355091f,0x1000093550a1f,0xfe0091540a1f,0xfd0091530a1f,0xf80091530a1e,0xfa009d520b1e,0xf4009d520b1d,0xf3009c510b1d,0xeb009c500b1c,0xed00a54f0c1c,0xe700a54f0c1b,0xe500a44e0c1b,0xe000a34e0c1a,0xde00a34d0c1a,0xd800a24d0c19,0xd600a14c0c19,0xd0009f4c0c18,0xce009e4b0c18,0xc8009d4b0c17,0xc800a14a0d17,0xc2009f4a0d16,0xba009a490d15,0xb20096480d14,0xac0092480d13,0xa90090470d13,0xa3008d470d12,0xa0008b460d12,0x9a0087460d11]
  | 11 => #[0x9c008a460e11,0x930083450e10,0x8d007f450e0f,0x830077440e0e,0x7d0072440e0d,0x73006a430e0c,0x6c0065430e0b,0x61005b420e0a,0x5b0056420f09,0x550051420f08,0x4f004b410f08,0x480045410f07,0x41003e410f06,0x320030400f05,0x290028400f04,0x20001f400f03,0x170016400f02,0xd000d401001,0x401000,0x3f1000,0x3f1001,0x3f1002,0x3f1003,0x1500143f1004,0x2300213f1005,0x2400223f1105,0x2f002d3f1106,0x3900363f1107,0x42003f3f1108,0x4b00473f1109,0x5b005640110a,0x62005c40110b,0x6a006340110c,0x71006940110d,0x73006a40120d,0x7e007441120e,0x85007a41120f,0x8c0080411210,0x8f0083421210,0x960088421211,0x9d008e421212,0xa00090431212,0xa70095431213,0xae009a431214,0xb0009d441214,0xb700a1441215,0xb900a4441315,0xc200ab451316,0xc900af451317,0xcb00b1461317,0xd200b5461318,0xd400b7471318,0xdb00bb471319,0xdd00bd481319,0xe400c148131a,0xe600c249131a,0xed00c649131b,0xf100cb4a141b,0xf700ce4a141c,0xf900d04b141c,0x10000d34b141d,0x10200d44c141d,0x10300d64d141d,0x10a00d84d141e]
  | 12 => #[0x10c00da4e141e,0x11000df4f151e,0x11600e24f151f,0x11800e350151f,0x11a00e451151f,0x11b00e552151f,0x11d00e952161f,0x11f00ea53161f,0x11800e853161e,0x11200e553161d,0x10b00e253161c,0x10d00e553171c,0x10b00e452171c,0x10400e052171b,0xfe00dd52171a,0xf500d7511719,0xef00d3511718,0xed00d2501718,0xe600ce501717,0xe000c9501716,0xdf00c94f1816,0xd800c54f1815,0xcf00be4e1814,0xc700b74d1813,0xc000b24d1812,0xbe00b04c1812,0xb700ab4c1811,0xb500a94b1811,0xae00a44b1810,0xa5009c4a180f,0x9f00974a180e,0x9c009449180e,0x96008f49180d,0x8c008648180c,0x8d008748190c,0x83007e47190b,0x7c007847190a,0x72006f461909,0x680065451908,0x61005f451907,0x5d005b441907,0x560054441906,0x4a0049431905,0x3d003c421904,0x360036421903,0x2e002d411903,0x260026411902,0x200020411901,0x401900,0x3f1900,0x3f1a00,0x3e1a00,0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3c1a05,0x3b1a05,0x3b1a06,0x500033a1a07,0xc00083a1a08,0x12000c391a09,0x170010391a0a,0x1c0016381a0b]
  | 13 => #[0x31002d381a0c,0x43003e381b0d,0x480042371b0e,0x55004e371b0f,0x62005a371b10,0x67005e361b11,0x720068361b12,0x7d0071361b13,0x87007a361b14,0x910083361b15,0x9b008b361b16,0xa40093361b17,0xae009b361b18,0xbb00a6371b19,0xc400ad371b1a,0xc500af371c1a,0xce00b6371c1b,0xd200b9381c1b,0xda00c0381c1c,0xde00c3391c1c,0xe600c9391c1d,0xe900cc3a1c1d,0xf200d23a1c1e,0xf500d43b1c1e,0xf800d73c1c1e,0x10000dd3c1c1f,0x10300df3d1c1f,0x10500e13e1c1f,0x10800e43f1c1f,0x10b00e6401c1f,0x10e00ea411d1f,0x11000ec421d1f,0x10a00e8431d1e,0x10b00e9441d1e,0x10400e4441d1d,0x10500e6451d1d,0xff00e2461d1c,0xf800dd461d1b,0xfa00df471d1b,0xf200d9471d1a,0xea00d4471d19,0xec00d6481d19,0xe500d0481d18,0xde00cb481d17,0xb200a8481d11,0x94008e471e0d,0x91008b461e0d,0x890084461e0c,0x82007e461e0b,0x780074451e0a,0x71006e451e09,0x660063441e08,0x5f005d441e07,0x530051431e06,0x4b004a431e05,0x3e003d421e04,0x370037421e03,0x270027411e02,0x200020411e01,0xe000e401e01,0x401e00,0x3f1e00,0x3e1e00,0x3e1e01]
  | 14 => #[0x3d1e02,0x3c1e03,0x200013c1e04,0x200013b1e04,0xd000a3b1e05,0xb6009e2a1e1d,0xc100a72a1e1e,0xd100b32c1d1f,0xd400b62d1d1f,0xd700b92e1d1f,0xd100b52f1d1e,0xd400b8301d1e,0xd800bb311d1e,0xce00b4311d1d,0xd100b7321d1d,0xcb00b3331d1c,0xc600af341d1b,0xc900b2351d1b,0xc000ab351d1a,0xc300ae361d1a,0xba00a7361d19,0xbe00aa371d19,0xb500a3371d18,0xae009f3a1d16,0x86007d3d1c10,0x7d00753d1c0f,0x82007a3e1c0f,0x7900733e1c0e,0x70006b3e1c0d,0x6e00693f1c0c,0x6500613f1c0b,0x5c00583f1c0a,0x5300503f1c09,0x52004f401c08,0x490047401c07,0x40003f401c06,0x370036401c05,0x2e002d401c04,0x240023401c03,0x190019401c02,0xe000e401c01,0x401c00,0x3f1c00,0x3f1c01,0x3e1b02,0x3e1b03,0x3e1b04,0x3d1b05,0xe000c3d1b06,0xc00083c1b07,0x2500233c1b08,0x2700243b1b09,0x3800343b1b0a,0x3b00373a1b0b,0x3f003a391b0c,0x4c0047391b0d,0x51004a381b0e,0x5d0056381b0f,0x5a0053361b10,0x600057351b11,0x6c0062351b12,0x64005a341a12,0x700064341a13,0x750069331a14]
  | 15 => #[0x800073331a15,0x7b006d321a15,0x860077321a16,0x810072311a16,0x8c007c311a17,0x870077301a17,0x8d007b2f1a18,0x9300802e1a19,0x9a00852d1a1a,0xa0008a2c1a1b,0xa4008c2b191c,0xab00902a191d,0xb8009a28191f,0xb6009628181f,0xab008e28181e,0x9d008228171d,0xa1008629171d,0x96007d29171c,0x9b00812a171c,0x9000782a171b,0x94007d2b171b,0x8900732b171a,0x7d00692b1719,0x82006e2c1719,0x7300612c1618,0x7900662d1618,0x6d005c2d1617,0x6600572e1616,0x6000512f1615,0x59004c301614,0x530047311613,0x4c0042321612,0x46003c331611,0x3d0035341510,0x2a002234150f,0x37003035150f,0x22001b35150e,0x32002b36150e,0x19001436150d,0x10000b37150c,0x38150b,0x38150a,0x39150a,0x391509,0x3a1509,0x3a1508,0x3a1407,0x3b1406,0x3c1405,0x3d1404,0x3d1403,0x3e1402,0x3e1401,0x3f1400,0x401400,0x401300,0xd000d401301,0x180017401302,0x2c002c411303,0x340033411304,0x3b003a411305,0x430041411306,0x4b0048411307,0x50004d421307]
  | 16 => #[0x570054421308,0x5e005a421309,0x65006042120a,0x6c006642120b,0x73006c42120c,0x7a007242120d,0x81007742120e,0x88007d42120f,0x930085411211,0x9a008b411212,0x990089411112,0xa0008e411113,0x9d008b401113,0xa40090401114,0xac0095401115,0xa800923f1115,0xaf00973f1116,0xb6009c3f1117,0xb200983e1117,0xba009d3e1118,0xb8009a3e1018,0xbb009b3d1019,0xbf009c3c101a,0xc700a13c101b,0xc3009e3b101b,0xcb00a23b101c,0xc7009f3a101c,0xc10098390f1c,0xc8009c390f1d,0xc50099380f1d,0xc9009b370f1e,0xc60098360f1e,0xc20095350f1e,0xca009a350f1f,0xc70094350e1f,0xc30091340e1f,0xc0008f330e1f,0xbc008c320e1f,0xb80089310e1f,0xb40083310d1f,0xb00080300d1f,0xa400782f0d1e,0x96006e2e0d1d,0x9100682e0c1d,0x8800622e0c1c,0x7e005b2e0c1b,0x7300542e0c1a,0x68004c2e0c19,0x6300462e0b19,0x56003c2e0b18,0x5100392f0b17,0x43002e2f0b16,0x3d002a300b15,0x370023300a15,0x210011300a14,0x18000b310a13,0x310a12,0x320a11,0x320a10,0x330a10,0x330a0f,0x340a0e,0x34090e,0x35090d]
  | 17 => #[0x36090c,0x36090b,0x37090b,0x37090a,0x380909,0x390908,0x390807,0x3a0807,0x3a0806,0x3b0805,0x3c0804,0x3c0803,0x3d0803,0x3d0802,0x3e0801,0x3e0701,0x3f0700,0x400700,0x200020410701,0x230023410702,0x2e002d420702,0x320031420703,0x370035420704,0x3e003c430704,0x430040430705,0x4d0047440606,0x56004e450607,0x5b0051450608,0x640056460609,0x69005846060a,0x6d005b47060a,0x71005c47060b,0x79005e48060c,0x77005b48050c,0x83006049050e,0x8b00654a050f,0x9300654a0511,0x96006a4b0412,0x9a006a4b0413,0x9e006a4b0414,0xa0006f4c0414,0xa4006f4c0415,0xa8006f4c0416,0xac006f4c0417,0xa4006f4c0317,0xa7006f4c0318,0xad00744d0319,0xab006f4c0319,0xae006f4c031a,0xb000744d031a,0xb1006f4c031b,0xb4006f4c031c,0xa4006f4c021c,0xa6006f4c021d,0xa4006a4b021d,0xa6006a4b021e,0x8200654a011e,0x8300654a011f,0x82006049011f,0x81005b48011f,0x55005547001f,0x4f004f46001f,0x48004845001f,0x40004044001f]
  | 18 => #[0x40004044001e,0x37003743001e,0x2d002d42001e,0x20002041001d,0x40001d,0x40001c,0x3f001c,0x3f001b,0x3e001b,0x3e001a,0x3d0019,0x3d0018,0x3c0018,0x3c0017,0x3c0016,0x3b0016,0x3b0015,0x3b0014,0x3b0013,0x3b0012,0x3a0012,0x3b0011,0x3a0010,0x3a000f,0x3a000e,0x3b000d,0x3b010d,0x3b010c,0x3b010b,0x3b010a,0x3b0109,0x3b0108,0x3c0108,0x3c0107,0x3c0206,0x3d0205,0x3d0204,0x3d0203,0x3e0202,0x3e0201,0x3f0200,0x200020410301,0x3f0037430305,0x4f0040440407,0x580048450408,0x6d005547040b,0x79005b48040d,0x92006a4b0510,0x9d006f4c0512,0xa700744d0613,0xae00784e0614,0xd10088520719,0xf0009054081e,0xf5009054091e,0xfa009054091f,0xfb0091520a1f,0xf60091520a1e,0xf40091510a1e,0xf8009c510b1e,0xf1009c500b1d,0xef009c4f0b1d,0xea009c4f0b1c,0xe8009b4e0b1c,0xeb00a54e0c1c]
  | 19 => #[0xe300a34d0c1b,0xdc00a24c0c1a,0xd400a04b0c19,0xcc009d4a0c18,0xc4009a490c17,0xc6009f490d17,0xbe009b480d16,0xb80099480d15,0xb50097470d15,0xaf0094470d14,0xa7008e460d13,0x9e0088450d12,0x970084450d11,0x960085440e11,0x900080440e10,0x89007c440e0f,0x860079430e0f,0x800074430e0e,0x79006f430e0d,0x6f0066420e0c,0x680061420e0b,0x5d0057410e0a,0x560052410f09,0x42003f400f07,0x3a0037400f06,0x320030401005,0x330031401105,0x3b0039401106,0x430040401107,0x4b0048401108,0x53004f401109,0x5f005a41110a,0x67006041110b,0x6e006741110c,0x75006d41110d,0x920086431210,0x99008b431211,0x9c008e441211,0xa30093441212,0xac009a451213,0xb3009f451214,0xbc00a6461215,0xbe00a8461315,0xc400ad461316,0xc700af471316,0xce00b3471317,0xd000b5481317,0xd600b9481318,0xd800bb491318,0xdf00bf491319,0xe100c04a1319,0xe800c44a131a,0xea00c54b131a,0xf000c94b131b,0xf200cc4b141b,0xf400ce4c141b,0xfb00d14c141c,0xfd00d34d141c,0x10500d74e141d,0x10700d84f141d,0x10e00db4f141e,0x10f00dc50141e,0x11100e050151e,0x11d00e653151f]
  | 20 => #[0x12100eb54161f,0x11a00e954161e,0x11300e654161d,0x10600e253171b,0xf700d9521719,0xac00a14a1810,0x79007546190a,0x6f006b451909,0x51004f431906,0x3e1a02,0x3d1a03,0x500033b1a07,0x12000c3a1a09,0x2d0029391a0b,0x3d0038391a0c,0x680060381b10,0x73006a381b11,0x7d0073381b12,0x87007c381b13,0x910084381b14,0x9a008c381b15,0xa30094381b16,0xad009b381b17,0xb600a2381b18,0xc200ad391b19,0xcb00b4391b1a,0xcc00b6391c1a,0xd800bf3a1c1b,0xe100c63a1c1c,0xe400c93b1c1c,0xef00d13c1c1d,0xf200d43d1c1d,0xfa00da3d1c1e,0xfd00dc3e1c1e,0x10000de3f1c1e,0x11000ea431c1f,0x11200ed431d1f,0x11300ee441d1f,0x11500f0451d1f,0x10d00eb451d1e,0x10f00ec461d1e,0x10900e9471d1d,0x10b00ea481d1d,0x10300e5481d1c,0xfb00e0481d1b,0xfd00e2491d1b,0xf600dd491d1a,0xee00d7491d19,0xe700d2491d18,0xe900d44a1d18,0xe200ce4a1d17,0xda00c94a1d16,0xd300c34a1d15,0xd100c1491d15,0xca00bc491d14,0xc300b6491d13,0xbb00b0491d12,0xb400aa491d11,0xab00a2481d10,0xa4009c481d0f,0x9d0096481d0e,0x8d0088471e0c,0x7b0078461e0a,0x6a0067451e08]
  | 21 => #[0x580056441e06,0x450044431e04,0x9d008b2c1e1a,0xa400902b1e1b,0xaf00992b1e1c,0xba00a22b1e1d,0xc500aa2b1e1e,0xc800ae2c1e1e,0xdb00bc2f1d1f,0xde00bf301d1f,0xdb00be321d1e,0xde00c1331d1e,0xd500ba331d1d,0xd800bd341d1d,0xd200b9351d1c,0xd600bc361d1c,0xcd00b5361d1b,0xd000b8371d1b,0xc700b1371d1a,0xca00b5381d1a,0xc200ae381d19,0xc500b1391d19,0xbc00aa391d18,0xc000ad3a1d18,0xb700a63a1d17,0xbb00aa3b1d17,0xb200a33b1d16,0xad009f3c1d15,0xa500983c1d14,0xa9009c3d1d14,0xa000953d1d13,0x9c00923e1d12,0x94008a3e1d11,0x8b00833e1d10,0x8f00873f1c10,0x87007f3f1c0f,0x7f00783f1c0e,0x7600703f1c0d,0x7c0076401c0d,0x73006e401c0c,0x6b0067401c0b,0x63005f401c0a,0x5a0057401c09,0x3e1c01,0x3d1b04,0x400033c1b06,0xc00083b1b07,0x12000d3b1b08,0x2a00273a1b0a,0x2e002a391b0b,0x33002e381b0c,0x4d0046361b0f,0x53004b351b10,0x590050341b11,0x65005c341b12,0x5d0053331a12,0x69005e331a13,0x6f0063321a14,0x750068311a15,0x7b006d301a16,0x8200722f1a17,0x8800772e1a18,0x8f007c2d1a19,0x9500812c1a1a]
  | 22 => #[0x90007c2b1a1a,0x9c00862b1a1b,0x7300622e1617,0x6d005d2f1616,0x660058301615,0x600053311614,0x5a004e321613,0x55004a331612,0x4f0045341611,0x2c002637150d,0x27002238150c,0x3b1508,0x3b1407,0x3c1406,0x3d1405,0x210021401303,0x52004f411308,0x5a0056411309,0x60005b41120a,0x68006241120b,0x6f006841120c,0x76006e41120d,0x7a007140120e,0x82007740120f,0x89007d401210,0x900083401211,0x9300843f1212,0x9200823f1112,0x9900873f1113,0x9c00893e1114,0xa4008e3e1115,0xa700903d1116,0xab00913c1117,0xb200973c1118,0xb000933c1018,0xb400953b1019,0xb000913a1019,0xb800963a101a,0xbc009839101b,0xc0009a38101c,0xbd009737101c,0xba0092370f1c,0xbe0094360f1d,0xba0091350f1d,0xbf0092340f1e,0xbb0090330f1e,0xc00091320f1f,0xb50086300e1f,0xb100832f0e1f,0xac007d2f0d1f,0xa8007a2e0d1f,0x9b00712d0d1e,0x91006a2d0d1d,0x8d00642d0c1d,0x8800602c0c1d,0x7d00592c0c1c,0x7200512c0c1b,0x7800572d0c1b,0x6d004f2d0c1a,0x6100462d0c19,0x5c003f2d0b19,0x4e00352d0b18,0x4900312e0b17,0x3800242e0b16]
  | 23 => #[0x31001f2f0b15,0x2900172f0a15,0x300a13,0x51004a440607,0x76005c47060c,0x73005547050c,0x8c0060490510,0x900060490511,0x9700654a0512,0x9300654a0412,0x9700654a0413,0x9b00654a0414,0xa2006a4b0415,0xa6006a4b0416,0xaa006a4b0417,0xa2006a4b0317,0xa5006a4b0318,0xa9006a4b0319,0xac006a4b031a,0xaf006a4b031b,0xb000654a031c,0xa000654a021c,0xa300654a021d,0xa1006049021d,0xa3006049021e,0xa1005b48021e,0x81005b48011e,0x81005547011f,0x80004f46011f,0x7f004845011f,0x37003743001f,0x2d002d42001f,0x20002041001f,0x20002041001e,0x40001e,0x3f001e,0x3f001d,0x3e001d,0x3d001c,0x3d001b,0x3c001b,0x3c001a,0x3b001a,0x3b0019,0x3a010d,0x3a010c,0x3a010b,0x3a010a,0x3b0107,0x3c0205,0x3c0204,0x3d0202,0x3f0600,0x400600,0xb000b400601,0x230022410602,0x280027410603,0x360034420604,0x3b0038420605,0x480043430706,0x4d0047430707,0x57004f440708,0x610056450709,0x66005945070a]
  | 24 => #[0x6a005d46070a,0x6f005f46070b,0x78006447070c,0x7c006547070d,0x9700754a0810,0x9f00774b0811,0xa300784b0812,0xab00784c0813,0xae00834c0913,0xb500844d0914,0xbc00854e0915,0xc200854e0916,0xc400854f0916,0xc900854f0917,0xcb0085500917,0xd00085500918,0xd30091500a18,0xd50091510a18,0xda0091510a19,0xe10091520a1a,0xe80091530a1b,0xed0091530a1c,0xef0091540a1c,0xf3009d540b1c,0xf8009d540b1d,0xff009d550b1e,0x10200a8550c1e,0x10800a8550c1f,0x10900b1540d1f,0x10800b1530d1f,0x10200b1530d1e,0x10100b1520d1e,0x10400b9520e1e,0xfe00b8520e1d,0xfc00b8510e1d,0xf400b6500e1c,0xf300b54f0e1c,0xed00b44f0e1b,0xeb00b34e0e1b,0xe500b24e0e1a,0xe700b84e0f1a,0xe500b64d0f1a,0xdf00b44d0f19,0xdd00b34c0f19,0xd700b04c0f18,0xd500af4b0f18,0xcf00ac4b0f17,0xcd00ab4a0f17,0xc700a74a0f16,0xbe00a2490f15,0xc000a6491015,0xb700a0481014,0xb1009c481013,0xae009a471013,0xa80096471012,0xa50093461012,0x9f008f461011,0x960087451010,0x8f008345100f,0x87007c44110e,0x80007744110d,0x76006e43110c,0x6f006843110b,0x64005f42110a]
  | 25 => #[0x5d0058421109,0x560052421108,0x51004d411108,0x490047411107,0x420040411206,0x330032401205,0x2a0029401204,0x210021401203,0x180017401202,0xd000d401201,0x401200,0x3f1200,0x3f1201,0x3f1301,0x3f1302,0x3f1303,0x1700163f1304,0x2500243f1305,0x30002e3f1306,0x3a00383f1307,0x4400403f1308,0x4d00493f1309,0x5d005840130a,0x65006040140b,0x6d006740140c,0x75006d40140d,0x87007d41140f,0x8f0083411410,0x920086421410,0x99008c421411,0xa00092421412,0xa30094431412,0xab009b431513,0xb200a1431514,0xb500a3441514,0xbc00a8441515,0xc500b0451516,0xcc00b4451517,0xcf00b6461517,0xd600bb461518,0xd800bd471518,0xdf00c1471519,0xe100c3481519,0xe200c6481619,0xe900ca48161a,0xeb00cc49161a,0xf200d049161b,0xf400d24a161b,0xfb00d54a161c,0xfd00d74b161c,0x10400db4b161d,0x10600dc4c161d,0x10700dd4d161d,0x10e00e14d161e,0x11000e24e161e,0x11200e64e171e,0x11400e74f171e,0x11b00ea4f171f,0x11c00eb50171f,0x11e00ec51171f,0x11f00ed52171f,0x12100f152181f,0x12300f253181f,0x11c00ef53181e]
  | 26 => #[0x11500ec53181d,0x10e00e853181c,0x10d00e752181c,0x10e00ea52191c,0x10700e652191b,0x10100e252191a,0xf800dc511919,0xf100d8511918,0xef00d6501918,0xe900d2501917,0xe200cd501916,0xe000cb4f1916,0xd900c74f1915,0xd100c04e1914,0xc800b94d1913,0xc900ba4d1a13,0xc200b54d1a12,0xc000b34c1a12,0xb900ae4c1a11,0xb700ab4b1a11,0xb000a64b1a10,0xa7009e4a1a0f,0xa000994a1a0e,0x9e0096491a0e,0x970090491a0d,0x8d0088481a0c,0x84007f471a0b,0x7d0079471a0a,0x73006f461a09,0x680066451a08,0x620060451a07,0x5e005b441b07,0x570055441b06,0x4b004a431b05,0x3d003d421b04,0x370036421b03,0x2e002e411b03,0x270026411b02,0x200020411b01,0x401b00,0x3f1b00,0x3e1b00,0x3e1b01,0x3d1b02,0x3c1b03,0x3c1b04,0x3c1b05,0x3b1b05,0x400033b1b06,0xc00083a1b07,0x12000d3a1b08,0x180012391b09,0x1f0016391c09,0x24001a391c0a,0x28001e381c0b,0x570050371c0f,0x63005b371c10,0x68005f361c11,0x730069361c12,0x7e0073361c13,0x89007c361c14,0x930085361c15,0x9c008d361c16,0xa60095361c17]
  | 27 => #[0xaf009d361c18,0xbc00a8371c19,0xd300bc381d1b,0xdc00c2381d1c,0xdf00c5391d1c,0xe800cc391d1d,0xeb00ce3a1d1d,0xf400d43a1d1e,0xf600d73b1d1e,0xf900da3c1d1e,0x10200df3c1d1f,0x10400e23d1d1f,0x10700e43e1d1f,0x10a00e63f1d1f,0x10c00e9401d1f,0x10100e4461e1c,0xf900df461e1b,0xfb00e1471e1b,0xf300db471e1a,0xec00d6471e19,0xee00d7481e19,0xe600d2481e18,0xdf00cc481e17,0xd700c6481e16,0xd000c1481e15,0xc900bb481e14,0xc100b5481e13,0xba00af481e12,0xb300a9481e11,0xa900a0471e10,0xa2009a471e0f,0x9b0094471e0e,0x8900792d1d18,0x8400742c1d18,0x90007e2c1d19,0x9700842b1d1a,0x9e00892a1d1b,0xa900932a1d1c,0xb4009c2a1d1d,0xbf00a42a1d1e,0xc900ad2a1d1f,0xcd00b02b1d1f,0xcc00b1311c1d,0xd000b4321c1d,0xca00b0331c1c,0xc400ac341c1b,0xc700b0351c1b,0xbe00a9351c1a,0xc200ac361c1a,0xb900a5361c19,0xb300a1371c18,0xb700a4381c18,0xae009d381c17,0xb200a1391c17,0xa90099391c16,0xad009d3a1c16,0xa400963a1c15,0x9f00923b1c14,0x97008b3b1c13,0x9b008f3c1c13,0x9200883c1c12,0x8d00833d1b11,0x84007c3d1b10,0x7c00743d1b0f]
  | 28 => #[0x8100793e1b0f,0x7800723e1b0e,0x70006a3e1b0d,0x6d00683f1b0c,0x6400603f1b0b,0x5b00583f1b0a,0x52004f3f1b09,0x51004f401b08,0x490047401b07,0x40003e401b06,0x370036401b05,0x2d002d401b04,0x240023401b03,0x190019401b02,0xe000e401b01,0x401a00,0x3f1a01,0x3e1a03,0x3e1a04,0x3d1a05,0xc000a3d1a06,0x500033c1a07,0x2400223c1a08,0x2600233b1a09,0x3600333b1a0a,0x3a00353a1a0b,0x3800343a190b,0x3c003739190c,0x4a004439190d,0x4e004738190e,0x5a005338190f,0x5f0056371910,0x5d0053351911,0x69005e351912,0x620058341912,0x6e0062341913,0x730067331914,0x7f0071331915,0x79006b321915,0x840075321916,0x7f0070311916,0x880077311817,0x830072301817,0x8900762f1818,0x8f007b2e1819,0x9500802d181a,0x9c00842c181b,0x9700802b181b,0xa200892b181c,0x9e00852a181c,0xa8008d2a181d,0xa8008b28171e,0xb3009328171f,0xb0008f28161f,0xa5008728161e,0x97007b28151d,0x9c007f29151d,0x90007629151c,0x95007a2a151c,0x8a00712a151b,0x8f00762b151b,0x83006d2b151a,0x7700632b1519,0x7a00652c1419]
  | 29 => #[0x6e005a2c1418,0x7400602d1418,0x6700552d1417,0x6100502e1416,0x5a004b2f1415,0x540046301414,0x4d0041311413,0x440039321312,0x3e0034331311,0x38002f341310,0x22001a34130f,0x32002a35130f,0x19001335130e,0x2c002536130e,0xe000936130d,0x37130c,0x38130b,0x38130a,0x39120a,0x391209,0x3a1209,0x3a1208,0x3a1207,0x3b1206,0x3c1205,0x3d1204,0x3d1203,0x3e1202,0x3e1201,0x3f1100,0x401100,0xd000d401101,0x170017401102,0x2c002b411103,0x330032411104,0x3a0039411105,0x41003f411006,0x490046411007,0x4e004b421007,0x550052421008,0x5c0058421009,0x63005d42100a,0x6a006342100b,0x71006942100c,0x78006f42100d,0x7d0072420f0e,0x840078420f0f,0x8f007f410f11,0x960084410f12,0x9d0089410f13,0x9a0086400f13,0xa1008b400f14,0x9f0087400e14,0xa6008c400e15,0xa200883f0e15,0xa9008d3f0e16,0xb000913f0e17,0xac008d3e0e17,0xb300923e0e18,0xb600933d0e19,0xb7008f3c0d1a,0xbe00923c0d1b,0xba008f3b0d1b,0xc200933b0d1c]
  | 30 => #[0xbe00903a0d1c,0xba008d390d1c,0xc20091390d1d,0xbe008e380d1d,0xbb0088380c1d,0xbe0089370c1e,0xbb0087360c1e,0xb70084350c1e,0xbf0088350c1f,0xbb0085340c1f,0xb3007b330b1f,0xaf0079320b1f,0xab0076310b1f,0xa70073300b1f,0xa2006b300a1f,0x9500642f0a1e,0x87005b2e0a1d,0x8100532e091d,0x77004d2e091c,0x6d00472e091b,0x6200402e091a,0x5700382e0919,0x4f002f2e0819,0x4100252e0818,0x3c00232f0817,0x2900152f0816,0x230011300815,0x100004300715,0x300714,0x310713,0x310712,0x320711,0x320710,0x330710,0x33070f,0x34070e,0x34060e,0x35060d,0x36060c,0x36060b,0x37060b,0x37060a,0x380609,0x390608,0x390507,0x3a0507,0x3a0506,0x3b0505,0x3c0504,0x3c0503,0x3d0503,0x3d0502,0x3e0501,0x3e0401,0x3f0400,0x400400,0x200020410401,0x220021410402,0x2d002d420402,0x31002e420403,0x350031420404,0x3b0037430304,0x490040440306,0x520048450307]
  | 31 => #[0x560048450308,0x5e004f460309,0x62004f46030a,0x66005547030a,0x6a005547030b,0x71005b48030c,0x6d005b48020c,0x77006049020e,0x7d00654a020f,0x7a006a4b0112,0x7b006a4b0113,0x7c006a4b0114,0x7e006f4c0114,0x7f006f4c0115,0x80006f4c0116,0x81006f4c0117,0x6f006f4c0017,0x6f006f4c0018,0x7400744d0019,0x6f006f4c0019,0x6f006f4c001a,0x7400744d001a,0x6f006f4c001b,0x6f006f4c001c,0x6f006f4c001d,0x6a006a4b001d,0x6a006a4b001e,0x6500654a001e,0x6500654a001f,0x60006049001f,0x5b005b48001f,0x72001140011c,0x6f00113f011c,0x6c00113f011b,0x6800113e011b,0x6600113e011a,0x5e00113d0119,0x6f00213d0218,0x6900203c0218,0x6500203c0217,0x5f001f3c0216,0x59001e3b0216,0x53001d3b0215,0x4d001c3b0214,0x59002a3b0314,0x5200283b0313,0x4b00253b0312,0x4200203a0312,0x4300223b0311,0x2f00173a0310,0x23000f3a030f,0x1000043a030e,0x19000a3b030d,0x2400153b040d,0x1300083b040c,0x3b040b,0x3b040a,0x3b0409,0x3b0408,0x3c0408,0x3c0407,0x3c0506,0x3d0505,0x3d0504]
  | 32 => #[0x3e0502,0x3f0500,0x200020410601,0x42003e430605,0x52004c440707,0x5c0054450708,0x73006247070b,0x80006748070d,0x8a007149080e,0x9200744a080f,0x9a00774b0810,0xa600784c0812,0xb000834d0913,0xb700854e0914,0xdc0091520a19,0xfd009d540b1e,0x10100a7540c1e,0x10600a7540c1f,0x10600b1520d1f,0xff00b0510d1e,0x10200b9510e1e,0xfa00b7500e1d,0xf900b64f0e1d,0xf100b54e0e1c,0xe900b24d0e1b,0xe100af4c0e1a,0xe300b54c0f1a,0xdb00b14b0f19,0xd300ad4a0f18,0xcb00a9490f17,0xc200a4480f16,0xbc00a0480f15,0xbb00a2471015,0xb5009e471014,0xac0097461013,0xa30091451012,0x9c008c451011,0x990089441011,0x930085441010,0x8c008044100f,0x89007d43100f,0x83007943110e,0x7c007443110d,0x72006a42110c,0x6b006542110b,0x580054411109,0x3c003a401206,0x340032401305,0x3c003a401306,0x440042401307,0x4d0049401308,0x550051401309,0x61005c41130a,0x69006441140b,0x7c007442140d,0x83007a42140e,0x8a008042140f,0x950089431410,0x9c008f431411,0x9e0091441411,0xa50097441412,0xb000a0451513,0xb700a6451514,0xc100ad461515]
  | 33 => #[0xc800b2461516,0xca00b4471516,0xd100b8471517,0xd300ba481517,0xda00bf481518,0xdc00c0491518,0xe300c5491519,0xe600c94a1619,0xed00cd4a161a,0xef00cf4b161a,0xf600d34b161b,0xf800d54c161b,0xff00d84c161c,0x10100da4d161c,0x10900df4e161d,0x10b00e04f161d,0x11200e34f161e,0x11500e850171e,0x12100ef53171f,0x12400f354181f,0x11e00f054181e,0x11700ed54181d,0x11000eb53191c,0x10900e853191b,0xfa00de521919,0xae00a44a1a10,0x790075461a0a,0x6f006c451a09,0x5d005b441a07,0x520050431b06,0x3d1b03,0x1800123a1b09,0x1f00163a1c09,0x40003b391c0c,0x52004c381c0e,0x5e0057381c0f,0x690062381c10,0x74006b381c11,0x7f0074381c12,0x88007d381c13,0x920086381c14,0x9c008e381c15,0xa50095381c16,0xc400af391c19,0xce00b8391d1a,0xda00c23a1d1b,0xe200c83a1d1c,0xe600cb3b1d1c,0xf100d43c1d1d,0xf400d63d1d1d,0xfc00dc3d1d1e,0xff00df3e1d1e,0x10200e13f1d1e,0x10500e8481e1c,0xfd00e2481e1b,0xff00e4491e1b,0xf700df491e1a,0xf000d9491e19,0xe800d4491e18,0xea00d54a1e18,0xe300d04a1e17,0xdb00ca4a1e16,0xd400c54a1e15,0xd200c3491e15]
  | 34 => #[0xcb00bd491e14,0xc400b7491e13,0xbc00b1491e12,0xb500ab491e11,0xac00a3481e10,0xa5009d481e0f,0x9e0097481e0e,0x9b00882c1d1a,0xa2008d2b1d1b,0xad00972b1d1c,0xb8009f2b1d1d,0xc300a82b1d1e,0xc600ab2c1d1e,0xd300b8331c1d,0xd600bb341c1d,0xd100b7351c1c,0xd400ba361c1c,0xcb00b3361c1b,0xc900b3381c1a,0xc000ac381c19,0xbb00a8391c18,0xbe00ab3a1c18,0xb600a43a1c17,0xba00a83b1c17,0xb100a13b1c16,0xac009e3c1c15,0xa400973c1c14,0xa8009b3d1c14,0x9f00933d1c13,0x9b00903e1c12,0x9200883e1b11,0x8900813e1b10,0x8e00853f1b10,0x86007e3f1b0f,0x7e00773f1b0e,0x75006f3f1b0d,0x7b0075401b0d,0x73006e401b0c,0x6b0066401b0b,0x62005f401b0a,0x5a0057401b09,0x3d1a04,0x3c1a06,0xc00083b1a08,0x2900253a1a0a,0x2b002739190b,0x40003a38190d,0x4a004336190f,0x4f0047351910,0x55004c341911,0x5b0051331912,0x68005c331913,0x6d0061321914,0x730066311915,0x79006a301916,0x7d006d2f1817,0x8400712e1818,0x8a00762d1819,0x90007b2c181a,0x8b00762b181a,0x92007b2a181b,0x99008029181c,0xa4008929181d,0x7d00682c1519]
  | 35 => #[0x6e005b2e1417,0x6700572f1416,0x610052301415,0x5b004d311414,0x560049321413,0x4d0042331312,0x48003d341311,0x27002037130d,0x22001c38130c,0x39130a,0x3b1208,0x3b1207,0x3c1206,0x3d1205,0x210020401103,0x50004c411008,0x570053411009,0x5f005941100a,0x66005f41100b,0x6d006541100c,0x74006b41100d,0x76006c400f0e,0x7d0071400f0f,0x850077400f10,0x8c007c400f11,0x8e007d3f0f12,0x9500823f0f13,0x9800833e0f14,0x9600803e0e14,0x9d00853e0e15,0xa000863d0e16,0xa400873c0e17,0xab008b3c0e18,0xaf008c3b0e19,0xab00893a0e19,0xaf00893a0d1a,0xb3008a390d1b,0xb7008b380d1c,0xb30088370d1c,0xb70089360d1d,0xaf0080350c1d,0xb30081340c1e,0xb0007e330c1e,0xb40080320c1f,0xb0007d310c1f,0xa300702f0b1f,0x9f006c2e0b1f,0x9900652e0a1f,0x8b005c2d0a1e,0x8200572d0a1d,0x7d00522c0a1d,0x76004b2c091d,0x6b00442c091c,0x60003c2c091b,0x6700422d091b,0x5b003a2d091a,0x4e00312d0919,0x4600282d0819,0x36001c2d0818,0x3000192e0817,0x1400062e0816,0x2f0815,0x2f0715,0x300713]
  | 36 => #[0x4d0040440307,0x6e005547030c,0x69005547020c,0x800060490211,0x8600654a0212,0x7700654a0112,0x7900654a0113,0x7a00654a0114,0x7d006a4b0115,0x7e006a4b0116,0x7f006a4b0117,0x6a006a4b0017,0x6a006a4b0018,0x6a006a4b0019,0x6a006a4b001a,0x6a006a4b001b,0x6500654a001c,0x6500654a001d,0x60006049001d,0x60006049001e,0x5b005b48001e,0x64001f3b0218,0x5e001e3a0218,0x58001d3a0217,0x52001c3a0216,0x430017390215,0x3b0014390214,0x490022390314,0x41001e390313,0x370019390312,0x2d0014390311,0x1f000c390310,0x39030f,0x39030e,0x39030d,0x700013a040d,0x3a040c,0x3a040b,0x3a040a,0x3b0407,0x3c0505,0x3f0900,0x400900,0xc000b400901,0x240023410902,0x2a0028410903,0x380036420904,0x3d003b420905,0x4a0047430a06,0x50004b430a07,0x5a0055440a08,0x64005d450a09,0x6a0061450a0a,0x730068460a0b,0x79006c460a0c,0x7c006f470a0c,0x820072470a0d,0x860078480b0d,0x8c007c480b0e,0x91007f480b0f,0x940081490b0f,0x9a0084490b10,0x9c00864a0b10,0xa200894a0b11]
  | 37 => #[0xaa008d4b0b12,0xaf008f4b0b13,0xb400964c0c13,0xb900984c0c14,0xbc009a4d0c14,0xc1009c4d0c15,0xc9009f4e0c16,0xcf00a04e0c17,0xd100a14f0c17,0xd600a24f0c18,0xd800a3500c18,0xe000ac500d19,0xe800ae510d1a,0xee00ae510d1b,0xf000af520d1b,0xf500b0520d1c,0xfd00b0530d1d,0x10000b9530e1d,0x10500ba530e1e,0x10b00ba530e1f,0x10e00c2530f1f,0x10c00c2520f1f,0x10f00c952101f,0x10e00c851101f,0x10700c751101e,0x10600c650101e,0x10000c550101d,0xfe00c44f101d,0x10000ca4f111d,0xf800c64e111c,0xf600c54d111c,0xf000c34d111b,0xe800bf4c111a,0xe600bd4b111a,0xdf00ba4b1119,0xdf00bd4a1219,0xd900b94a1218,0xd700b7491218,0xd000b4491217,0xc700ae481216,0xc100aa481215,0xbe00a8471215,0xb800a3471214,0xb500a1461214,0xaf009c461213,0xa60095451212,0xa70097451312,0xa00092451311,0x9d0090441311,0x96008a441310,0x90008544130f,0x8c008243130f,0x85007c43130e,0x7f007643130d,0x7b007342130d,0x74006d42130c,0x6d006742130b,0x5a0056411409,0x530050411408,0x450043401407,0x3d003b401406,0x340033401405,0x2b002a401404,0x220021401403]
  | 38 => #[0x180018401402,0xd000d401401,0x3f1500,0x3f1501,0x3f1502,0x3f1503,0x1800183f1504,0x2600253f1505,0x3100303f1506,0x3c00393f1507,0x4600433f1608,0x4f004b3f1609,0x5f005b40160a,0x67006240160b,0x6f006940160c,0x77007040160d,0x82007a41160e,0x89008041160f,0x910086411610,0x940089421610,0x9b008f421611,0xa40097421712,0xa60099431712,0xae009f431713,0xb500a5431714,0xb700a7441714,0xbf00ad441715,0xc800b4451716,0xcf00b9451717,0xd200bb461717,0xd900c0461718,0xdb00c2471718,0xe200c7471719,0xe500cb481819,0xed00d048181a,0xef00d149181a,0xf600d649181b,0xf800d74a181b,0xff00dc4a181c,0x10100dd4b181c,0x10800e14b181d,0x10900e34c181d,0x10b00e44d181d,0x11200e84d181e,0x11400e94e181e,0x11600ec4e191e,0x11d00f04e191f,0x11e00f14f191f,0x12000f250191f,0x12200f451191f,0x12300f552191f,0x11c00f152191e,0x11e00f5521a1e,0x11700f1521a1d,0x11000ed521a1c,0x10e00eb511a1c,0x10700e7511a1b,0x10000e3511a1a,0xf800dd501a19,0xf900df501b19,0xf200da501b18,0xf000d94f1b18,0xe900d44f1b17,0xe200cf4f1b16]
  | 39 => #[0xe000cd4e1b16,0xd900c84e1b15,0xd100c14d1b14,0xca00bc4d1b13,0xc800ba4c1b13,0xc100b44c1b12,0xbe00b24b1b12,0xb800ad4b1b11,0xae00a54a1b10,0xa5009d491b0f,0x9e0097491b0e,0x95008e481b0d,0x8e0088481b0c,0x8b0085471b0c,0x84007f471b0b,0x81007d461c0b,0x7a0077461c0a,0x740071461c09,0x70006d451c09,0x690066451c08,0x5e005c441c07,0x520050431c06,0x4b004a431c05,0x450044421c05,0x3e003d421c04,0x370036421c03,0x2e002e411c03,0x270026411c02,0x3e1c00,0x3d1c02,0x3c1c03,0x3c1c04,0x100013c1c05,0x100013b1c05,0xa00073b1c06,0xa00073a1c06,0x12000d3a1c07,0x1f00173a1d08,0x25001b391d09,0x2a001f391d0a,0x2a001f381d0a,0x2e0022381d0b,0x360032381d0c,0x3c0036371d0d,0x4b0045371d0e,0x580051371d0f,0x5d0056361d10,0x690061361d11,0x75006b361d12,0x800075361d13,0x8a007e361d14,0x940087361d15,0x9e008f361d16,0xa70097361d17,0xb1009f361d18,0xf800d93b1e1e,0xfb00dc3c1e1e,0x10300e23c1e1f,0x10600e43d1e1f,0x10900e73e1e1f,0x10c00e93f1e1f,0x10e00eb401e1f,0x11000ed411e1f,0x11200ee421e1f]
  | 40 => #[0x10b00ea431e1e,0x10d00ec441e1e,0x10500e7441e1d,0x10700e8451e1d,0xe400d0471e18,0xb000a6471e11,0x7f007b451e0b,0x2f002e411e03,0x180012391d07,0x1f0017391d08,0x1f0017381d08,0x25001b381d09,0x2a001f371d0a,0x2e0022361d0b,0x330026361d0c,0x330026351d0c,0x360028351d0d,0x360028341d0d,0x3a002b341d0e,0x3d0037341d0f,0x3d002e331d0f,0x45003d331d10,0x400033321d10,0x4c0044321d11,0x53004a311d12,0x610057311d13,0x5a0050301d13,0x68005d301d14,0x6100562f1d14,0x6f00632f1d15,0x7600682e1d16,0x8200732e1d17,0x7d006e2d1d17,0xa5008f291d1c,0xb00098291d1d,0xae0095291c1d,0xb9009e291c1e,0xc700aa2a1c1f,0xcb00ad2b1c1f,0xce00b02c1c1f,0xd200b32d1c1f,0xd500b72e1c1f,0xcb00af2e1c1e,0xcf00b22f1c1e,0xd000b3301b1e,0xca00af311b1d,0xce00b2321b1d,0xc400ab321b1c,0xc800ae331b1c,0xc200aa341b1b,0xc600ad351b1b,0xbc00a6351b1a,0xc000aa361b1a,0xb700a3361b19,0xb2009f371b18,0xb0009f391b17,0xa80098391b16,0xa300943a1b15,0x9d008f3b1a14,0x9400883b1a13,0x99008c3c1a13,0x9000853c1a12,0x8c00823d1a11,0x83007b3d1a10]
  | 41 => #[0x7b00733d1a0f,0x8000783e1a0f,0x7700703e1a0e,0x6f00693e1a0d,0x6c00673f1a0c,0x63005f3f1a0b,0x5b00573f1a0a,0x52004e3f1a09,0x50004e401908,0x480046401907,0x3f003d401906,0x360035401905,0x2d002c401904,0x230023401903,0x190019401902,0xe000e401901,0x3f1901,0x3e1901,0x3e1902,0x3e1903,0x3e1803,0x3d1804,0x3d1805,0x600043d1806,0x3c1806,0x3c1807,0x3b1807,0x3b1808,0x2300203b1809,0x2600223a180a,0x29002539180b,0x2e002938180c,0x3f003938180d,0x33002d37180d,0x43003d37180e,0x48004136180f,0x46003f36170f,0x4c0043351710,0x510048341711,0x57004c331712,0x5d0051321713,0x69005c321714,0x630056311714,0x6f0061311715,0x69005b301715,0x750065301716,0x6f00602f1716,0x7b006a2f1717,0x7f006c2e1618,0x8500702d1619,0x80006b2c1619,0x8b00752c161a,0x8600702b161a,0x9200792b161b,0x8d00752a161b,0x98007e2a161c,0x93007a29161c,0x9f008329161d,0xa2008328151e,0xad008b28151f,0xaa008728141f,0x9f007f28141e,0x9c007b28131e,0x90007328131d]
  | 42 => #[0x95007729131d,0x8a006e29131c,0x8f00732a131c,0x84006a2a131b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219,0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5a00492e1216,0x4b003c2e1215,0x5400442f1215,0x4000322f1114,0x4a003b301114,0x39002c301113,0x440036311113,0x310026311112,0x3d0031321112,0x2a001f321111,0x37002c331111,0x210018331110,0x17001034110f,0xa000535110e,0x35100e,0x36100d,0x36100c,0x37100c,0x37100b,0x38100a,0x391009,0x3a1008,0x3a1007,0x3b1006,0x3b0f06,0x3c0f05,0x3d0f04,0x3d0f03,0x3d0f02,0x3e0f02,0x3e0f01,0x3f0f00,0x400f00,0x400e00,0xc000c400e01,0x170016400e02,0x20001f400e03,0x320031410e04,0x390037410e05,0x40003e410e06,0x470044410e07,0x4e004a410e08,0x55004f410d09,0x5c0055410d0a,0x63005b410d0b,0x690060410d0c,0x700066410d0d,0x77006b410d0e,0x730067400d0e,0x7a006d400d0f,0x810072400d10,0x80006f400c10,0x860073400c11]
  | 43 => #[0x8800743f0c12,0x8f00783f0c13,0x9200783e0c14,0x99007d3e0c15,0x9b007d3d0c16,0x9900783d0b16,0x9f007c3d0b17,0x9b00793c0b17,0xa2007c3c0b18,0xa5007d3b0b19,0xa1007a3a0b19,0xa9007d3a0b1a,0xa80077390a1b,0xa40074380a1b,0xab0077380a1c,0xa70075370a1c,0xab0075360a1d,0xa70072350a1d,0xae0076350a1e,0xa5006b34091e,0xa1006833091e,0xa5006932091f,0xa0006631091f,0x9a005d31081f,0x96005a30081f,0x9100572f081f,0x8c00542e081f,0x85004b2e071f,0x8000472d071f,0x7600432d071e,0x71003e2c071e,0x6600392c071d,0x5c002e2c061d,0x5000272c061c,0x43001f2c061b,0x3300152c061a,0x1b00082c0619,0x2c0519,0x1600042d0519,0x2d0518,0x2d0517,0x2e0517,0x2e0516,0x2f0515,0x2f0415,0x300414,0x300413,0x310412,0x320411,0x320410,0x330410,0x33030f,0x34030e,0x35030d,0x36030c,0x36030b,0x37030b,0x37030a,0x380309,0x390308,0x390207,0x3a0207,0x3a0206,0x3b0205]
  | 44 => #[0x3c0203,0x3e0101,0x3f0100,0x400100,0x200020410101,0x200020410102,0x2e002d420103,0x31002d420104,0x370037430004,0x370037430005,0x400040440006,0x400040440007,0x480048450008,0x480048450009,0x4f004f46000a,0x4f004f46000b,0x55005547000c,0x55005547000d,0x5b005b48000d,0x5b005b48000e,0x5b005b48000f,0x60006049000f,0x600060490010,0x600060490011,0x600060490012,0x6500654a0012,0x6500654a0013,0x6500654a0014,0x6500654a0015,0x6a006a4b0016,0x6500654a001a,0x6500654a001b,0x80005547011e,0x9e004845021f,0x9d004044021f,0x9b003743021f,0x99002d42021f,0xa2003240031e,0x9f00323f031e,0x9b00323f031d,0x9700323e031d,0x9300323e031c,0x9a00403d041c,0x9500403d041b,0x90003f3c041b,0x8b003f3c041a,0x86003e3b041a,0x81003d3b0419,0x8200483b0518,0x7d00463a0518,0x7700443a0517,0x7000423a0516,0x6a003e390516,0x62003b390515,0x5b0037390514,0x610040390614,0x59003b390613,0x500036390612,0x460030390611,0x3c0029390610,0x30002039060f,0x28001b39070e,0x13000a39070d,0x16000d3a070c]
  | 45 => #[0x3a070b,0x3a070a,0x3a0709,0x3b0708,0x3b0707,0x3b0806,0x3c0806,0x3c0805,0x3d0804,0x3f0800,0x3f0c00,0x400c00,0xc000c400c01,0x250024410c02,0x2b002a410c03,0x390038420c04,0x3f003d420c05,0x4b0048430c06,0x52004e430d07,0x5d0058440d08,0x670061450d09,0x6d0066450d0a,0x77006e460d0b,0x7c0072460d0c,0x800076470d0c,0x86007a470d0d,0x89007d480d0d,0x8e0081480d0e,0x960087480e0f,0x98008a490e0f,0x9e008d490e10,0xa100904a0e10,0xa700934a0e11,0xaf00994b0e12,0xb5009c4b0e13,0xb7009e4c0e13,0xbd00a14c0e14,0xc000a34d0e14,0xc500a64d0e15,0xc700aa4d0f15,0xcf00ae4e0f16,0xd500b14e0f17,0xd700b24f0f17,0xdd00b54f0f18,0xdf00b6500f18,0xe500b8500f19,0xed00bb510f1a,0xef00c151101a,0xf500c251101b,0xf700c352101b,0xfd00c552101c,0x10500c753101d,0x10b00c953101e,0x10d00cf53111e,0x11400d053111f,0x11600d753121f,0x11400d652121f,0x11300d551121f,0x10c00d351121e,0x10d00d750131e,0x10700d550131d,0x10500d44f131d,0xfd00d04e131c,0xfb00ce4d131c]
  | 46 => #[0xf400cb4d131b,0xec00c74c131a,0xee00ca4c141a,0xec00c94b141a,0xe500c54b1419,0xe300c34a1419,0xdc00bf4a1418,0xda00be491418,0xd300ba491417,0xcb00b3481416,0xc400af481415,0xc200ad471415,0xbb00a8471414,0xba00a8461514,0xb300a3461513,0xa9009b451512,0xa20096451511,0xa00093441511,0x99008d441510,0x92008844150f,0x8f008543150f,0x87007f43150e,0x80007943150d,0x7d007542150d,0x76006f42150c,0x76007042160c,0x6f006a42160b,0x63005f41160a,0x5c0058411609,0x540051411608,0x460044401607,0x3e003c401606,0x350034401605,0x2c002b401604,0xe000d401701,0x401700,0x3f1700,0x3f1701,0x3f1702,0x3f1703,0x1a00193f1704,0x2700263f1705,0x3300313f1706,0x3d003b3f1707,0x4700443f1808,0x50004d3f1809,0x60005c40180a,0x68006440180b,0x70006b40180c,0x78007240180d,0x84007c41180e,0x8b008341180f,0x930089411810,0x96008c421810,0x9d0092421811,0xa50098421812,0xa8009b431812,0xb000a2431913,0xb700a8431914,0xba00ab441914,0xc100b0441915,0xcb00b8451916,0xd200bd451917,0xd400bf461917]
  | 47 => #[0xdc00c5461918,0xde00c6471918,0xe500cb471919,0xe700cd481919,0xee00d248191a,0xf000d449191a,0xf700d849191b,0xf900da4a191b,0x10200e14a1a1c,0x10400e34b1a1c,0x10b00e74b1a1d,0x10d00e94c1a1d,0x10f00ea4d1a1d,0x11600ee4d1a1e,0x11700ef4e1a1e,0x11f00f34e1a1f,0x12000f54f1a1f,0x12200f6501a1f,0x12400f9501b1f,0x12500fa511b1f,0x12700fb521b1f,0x12000f8521b1e,0x11800f4521b1d,0x11100ef521b1c,0x11000ee511b1c,0x10900ea511b1b,0x10a00ec511c1b,0x10300e8511c1a,0xfa00e1501c19,0xf300dc501c18,0xf100db4f1c18,0xea00d64f1c17,0xe300d14f1c16,0xe100cf4e1c16,0xda00ca4e1c15,0xd200c24d1c14,0xcb00bd4d1c13,0xc800bb4c1c13,0xc200b64c1c12,0xbf00b34b1c12,0xb800ae4b1c11,0xaf00a64a1c10,0xa6009e491c0f,0x9f0098491c0e,0x95008f481c0d,0x8f0089481c0c,0x8c0087471d0c,0x850081471d0b,0x7b0077461d0a,0x740071461d09,0x690067451d08,0x450044421d05,0x700053c1d05,0x11000c3b1d06,0x1800123a1d07,0x76006d361e12,0x810076361e13,0x8b0080361e14,0x950088361e15,0x9f0091361e16,0xa90099361e17,0xb200a1361e18,0xc900b3371e1a,0xd200bb371e1b]
  | 48 => #[0xd500be381e1b,0xde00c4381e1c,0xe100c7391e1c,0xea00ce391e1d,0xed00d13a1e1d,0xf500d73a1e1e,0x380029331c0f,0x43003b331c10,0x3b0031321c10,0x4a0042321c11,0x510048311c12,0x600055311c13,0x58004e301c13,0x66005b301c14,0x5f00542f1c14,0x6d00612f1c15,0x7400662e1c16,0x8000712e1c17,0x7b006c2d1c17,0x8700772d1c18,0x8200722c1c18,0x8e007c2c1c19,0x9500812b1c1a,0x9c00872a1c1b,0xa700902a1c1c,0xa3008c291c1c,0xb7009b291b1e,0xc500a72a1b1f,0xc900aa2b1b1f,0xcc00ad2c1b1f,0xd000b12d1b1f,0xd100b12e1a1f,0xc700aa2e1a1e,0xcb00ad2f1a1e,0xce00b0301a1e,0xc800ac311a1d,0xcc00af321a1d,0xc200a8321a1c,0xc600ab331a1c,0xc000a8341a1b,0xc400ab351a1b,0xbb00a4351a1a,0xbd00a536191a,0xb3009e361919,0xb700a2371919,0xae009a371918,0xb2009e381918,0xa90097381917,0xad009b391917,0xa50094391916,0xa000913a1915,0x9c008d3b1914,0x9300863b1913,0x97008b3c1913,0x8f00833c1912,0x8b00813d1911,0x8200793d1910,0x8100783d1810,0x7900703d180f,0x7e00763e180f,0x75006e3e180e,0x6d00663e180d,0x6a00653f180c,0x62005d3f180b]
  | 49 => #[0x5900553f180a,0x50004d401808,0x470045401807,0x3f003d401806,0x360034401805,0x2c002b401704,0x230022401703,0x190018401702,0x3e1701,0x3e1702,0x3e1703,0x3d1704,0x3d1605,0x3d1606,0x3c1606,0x3c1607,0x3b1607,0x3b1608,0x20001c3b1609,0x22001e3a160a,0x25002139160b,0x2a002538160c,0x3b003538160d,0x2f002937160d,0x40003937160e,0x44003d36160f,0x42003a36150f,0x47003e351510,0x4d0043341511,0x520047331512,0x58004c321513,0x650057321514,0x5e0050311514,0x6b005b311515,0x640055301515,0x700060301516,0x6a005a2f1516,0x7400612f1417,0x7a00652e1418,0x80006a2d1419,0x86006e2c141a,0x8000692b141a,0x8c00722b141b,0x87006e2a141b,0x9200772a141c,0xa6008328131f,0xa3007f28121f,0x9f007a28111f,0x94007228111e,0x89006a28111d,0x8e006e29111d,0x7f006129101c,0x8400662a101c,0x79005d2a101b,0x7e00622b101b,0x7300592b101a,0x66004e2b1019,0x6c00552c1019,0x5b00452c0f18,0x62004c2d0f18,0x5500412d0f17,0x4f003c2e0f16,0x3e002e2e0f15,0x4800372f0f15]
  | 50 => #[0x3700282f0f14,0x420032300f14,0x2f0022300f13,0x3c002e310f13,0x200015310e12,0x310024320e12,0x15000c320e11,0x2a001f330e11,0x330e10,0x340e0f,0x350e0e,0x360e0d,0x360e0c,0x370e0c,0x370d0b,0x380d0a,0x390d09,0x3a0d08,0x3a0d07,0x3b0d06,0x3c0d05,0x3d0d04,0x3d0c03,0x3d0c02,0x3e0c02,0x3e0c01,0x160016400c02,0x1f001e400c03,0x1f001e400b03,0x31002f410b04,0x370035410b05,0x3e003b410b06,0x450041410b07,0x4c0047410b08,0x53004c410b09,0x580050410a0a,0x5f0055410a0b,0x65005a410a0c,0x6c005e410a0d,0x720063410a0e,0x6e005f400a0e,0x750064400a0f,0x7b0068400a10,0x82006c400a11,0x800068400911,0x8100673f0912,0x88006a3f0913,0x89006a3e0914,0x90006d3e0915,0x92006d3d0916,0x8e00663d0816,0x9500683d0817,0x9000653c0817,0x9700683c0818,0x9900683b0819,0x9500653a0819,0x9c00673a081a,0x99005e39071b,0x95005c38071b,0x9c005e38071c,0x97005b37071c,0x9a005b36071d,0x96005935071d,0x9d005b35071e]
  | 51 => #[0x91004e34061e,0x8d004c33061e,0x8f004c32061f,0x8b004931061f,0x81003d31051f,0x7c003b30051f,0x7700382f051f,0x7100352e051f,0x6400282e041f,0x5d00242d041f,0x5300202d041e,0x4b001b2c041e,0x3e00152c041d,0x2200062c031d,0x2c031c,0x2c031b,0x2c031a,0x2c0319,0x2c0219,0x2d0219,0x2d0218,0x2d0217,0x2e0217,0x2e0216,0x2f0215,0x2f0115,0x300114,0x300113,0x310112,0x320111,0x320110,0x330110,0x33000f,0x34000e,0x35000d,0x36000c,0x36000b,0x37000b,0x37000a,0x380009,0x390008,0x390007,0x3a0007,0x3a0006,0x3b0005,0x3c0003,0x200020410001,0x2d002d420003,0x7c00654a0115,0x96006a4b0217,0x99006a4b0218,0x9b006a4b0219,0x9e006a4b021a,0x9c00654a021a,0x9e00654a021b,0xad00654a031b,0xb300654a031d,0xb1006049031d,0xb4006049031e,0xb3005b48031e,0xc6005045051f,0xc4005044051f,0xc2005043051f,0xc0005042051f]
  | 52 => #[0xc6005e41061f,0xc1005e41061e,0xbf005e40061e,0xbb005d3f061e,0xb6005d3f061d,0xb3005c3e061d,0xb900693e071d,0xb300683e071c,0xaf00673d071c,0xa900663d071b,0xa500643c071b,0x9f00633c071a,0x9b00613b071a,0x95005f3b0719,0x9300653b0818,0x8e00623a0818,0x87005f3a0817,0x80005b3a0816,0x7a0057390816,0x730053390815,0x6b004e390814,0x6f0054390914,0x66004e390913,0x5d0048390912,0x540042390911,0x4a003a390910,0x3f003139090f,0x36002b390a0e,0x27001e390a0d,0x27001f3a0a0c,0x10000a3a0a0b,0x3a0a0a,0x3a0a09,0x3b0a08,0x3b0a07,0x3b0b06,0x3c0b06,0x3c0b05,0x3d0b04,0x3f0b00,0x3f0e00,0xd000c400f01,0x250025410f02,0x2b002b410f03,0x3a0039420f04,0x41003f420f05,0x4d004b430f06,0x530050430f07,0x5e005a440f08,0x690064450f09,0x6f006a45100a,0x79007246100b,0x7f007746100c,0x83007a47100c,0x89007f47100d,0x8c008248100d,0x92008748100e,0x98008b48100f,0x9b008e49100f,0xa10092491010,0xa400954a1010,0xab009b4a1111,0xb400a14b1112,0xba00a54b1113]
  | 53 => #[0xbc00a74c1113,0xc200ab4c1114,0xc400ad4d1114,0xca00b14d1115,0xd300b64e1116,0xd900b94e1117,0xdd00be4f1217,0xe300c14f1218,0xe500c3501218,0xeb00c6501219,0xf300ca51121a,0xf900cc51121b,0xfb00ce52121b,0x10100d052121c,0x10400d552131c,0x10c00d853131d,0x11200da53131e,0x11800dc53131f,0x11b00e153141f,0x11300e151151e,0x10b00dd50151d,0x10900dc4f151d,0x10000d84e151c,0xfa00d64d161b,0xf100d14c161a,0xe800cb4b1619,0xdf00c54a1618,0xdd00c3491618,0xd600bf491617,0xcd00b8481616,0xc700b3481615,0xc600b3471715,0xbf00ae471714,0xbc00ac461714,0xb500a6461713,0xac009e451712,0xa50099451711,0xa20096441711,0x9b0090441710,0x94008a44170f,0x91008743170f,0x89008143170e,0x82007b43170d,0x7f007842170d,0x77007142170c,0x78007242180c,0x70006c42180b,0x65006141180a,0x5d0059411809,0x550052411808,0x2c002c401804,0x230022401803,0x190018401802,0x3f1902,0x3f1903,0x1b001a3f1904,0x2800273f1905,0x3400323f1906,0x3e003c3f1907,0x4800453f1908,0x51004e3f1909,0x61005d40190a,0x69006440190b,0x72006d401a0c]
  | 54 => #[0x7a0074401a0d,0x85007e411a0e,0x8d0085411a0f,0x95008c411a10,0x98008e421a10,0x9f0095421a11,0xa7009b421a12,0xaa009e431a12,0xb100a4431a13,0xb900aa431a14,0xbb00ac441a14,0xc200b2441a15,0xcc00ba451a16,0xd400bf451a17,0xd700c3461b17,0xde00c9461b18,0xe000cb471b18,0xe800d0471b19,0xea00d2481b19,0xf100d7481b1a,0xf300d8491b1a,0xfa00dd491b1b,0xfc00df4a1b1b,0x10400e44a1b1c,0x10500e54b1b1c,0x10d00ea4b1b1d,0x10e00eb4c1b1d,0x11000ed4d1b1d,0x11700f14d1b1e,0x11900f24e1b1e,0x12000f64e1b1f,0x12400fb4f1c1f,0x12500fc501c1f,0x12700fd511c1f,0x12800fe521c1f,0x12100fa521c1e,0x11a00f6521c1d,0x11300f2521c1c,0x11300f3511d1c,0x10b00ee511d1b,0x10400ea511d1a,0xfb00e3501d19,0xf400de501d18,0xf200dd4f1d18,0xeb00d74f1d17,0xe400d24f1d16,0xe200d04e1d16,0xdb00cb4e1d15,0xd200c44d1d14,0xcc00be4d1d13,0xc900bc4c1d13,0xc200b74c1d12,0xc000b54b1d12,0xb900af4b1d11,0xb000a74a1d10,0xa6009e491d0f,0xa00099491d0e,0x960090481d0d,0x8f008a481d0c,0xd000a3c1e05,0x1600113b1e06,0x1e00163a1e07,0x24001b3a1e08,0x2a0020391e09]
  | 55 => #[0x2f0024391e0a,0x2f0024381e0a,0x340027381e0b,0x380033381e0c,0x3d0038371e0d,0x4c0046371e0e,0x590053371e0f,0x5f0057361e10,0x6b0062361e11,0xe300ce471d18,0x200020411c01,0x3b1c04,0x12000d391c07,0x190012391c08,0x190012381c08,0x1f0016381c09,0x24001a371c0a,0x28001e361c0b,0x2d0021361c0c,0x2d0021351c0c,0x310024351c0d,0x310024341c0d,0x2e0021341b0e,0x390033341b0f,0x320026331b0f,0x410039331b10,0x35002e321b10,0x48003f321b11,0x4f0046311b12,0x5e0053311b13,0x56004c301b13,0x640059301b14,0x5d00522f1b14,0x6b005e2f1b15,0x7200642e1b16,0x7900692d1b17,0x80006f2c1b18,0x9700812a1a1b,0xa2008b2a1a1c,0x9e0086291a1c,0xa90090291a1d,0xb40098291a1e,0xc300a42a1a1f,0xc000a12a191f,0xc400a42b191f,0xc700a72c191f,0xcb00ab2d191f,0xce00ae2e191f,0xc500a72e191e,0xc800aa2f191e,0xcc00ad30191e,0xc400a631181d,0xc700aa32181d,0xbe00a332181c,0xc200a633181c,0xbc00a234181b,0xc000a635181b,0xb7009f35181a,0xbb00a236181a,0xb2009c361819,0xb5009f371819,0xad0098371818,0xb1009c381818,0xa60093381717]
  | 56 => #[0xaa0096391717,0xa10090391716,0x9d008d3a1715,0x99008a3b1714,0x9000833b1713,0x9500873c1713,0x8c00803c1712,0x89007e3d1711,0x8000763d1710,0x77006f3d170f,0x7c00733e160f,0x73006c3e160e,0x6b00643e160d,0x6900633f160c,0x60005b3f160b,0x5800533f160a,0x4f004c401608,0x2b002b401504,0x180018401502,0xd000d401501,0x401500,0x3e1501,0x3e1502,0x3e1503,0x3e1403,0x3d1406,0x3c1407,0x3b1408,0x1c00183b1409,0x1d00193a140a,0x21001c39140b,0x25001f38140c,0x35002e38130d,0x39003237130e,0x3e003536130f,0x430039351310,0x530046321313,0x600051321314,0x59004a311314,0x630052311215,0x5c004b301215,0x680056301216,0x6100502f1216,0x6e005a2f1217,0x6700542e1217,0x74005e2e1218,0x7a00622d1219,0x7f00672c121a,0x8200662b111b,0x7d00612a111b,0x88006a2a111c,0x83006629111c,0x90006d28101e,0x9b007528101f,0x97006f280f1f,0x8c0068280f1e,0x870062280e1e,0x7c005a280e1d,0x81005f290e1d,0x760056290e1c,0x7c005b2a0e1c,0x6b004d2a0d1b,0x7100522b0d1b,0x6500492b0d1a]
  | 57 => #[0x58003e2b0d19,0x5f00452c0d19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17,0x3f002b2e0c16,0x2b001a2e0c15,0x3800262f0c15,0x2200142f0c14,0x320022300c14,0x17000b300c13,0x2b001c310c13,0x310c12,0x240017320c12,0x320c11,0x1d0011330c11,0x330b10,0x340b0f,0x350b0e,0x360b0d,0x360b0c,0x370b0c,0x370b0b,0x380b0a,0x380a0a,0x390a09,0x3a0a08,0x3a0a07,0x3b0a06,0x3c0a05,0x3d0a04,0x3d0a03,0x3d0a02,0x3e0902,0x3e0901,0x150014400902,0x1e001d400903,0x1d001c400803,0x2f002d410804,0x350033410805,0x3c0038410806,0x42003d410807,0x480042410808,0x4f0047410809,0x53004941070a,0x59004d41070b,0x60005041070c,0x66005441070d,0x6c005741070e,0x68005340070e,0x6e005740070f,0x74005a400710,0x7a005c400711,0x770055400611,0x7700533f0612,0x7d00553f0613,0x7e00543e0614,0x8400563e0615,0x8500553d0616,0x80004a3d0516,0x86004b3d0517,0x8100493c0517,0x87004a3c0518,0x8800493b0519]
  | 58 => #[0x8400473a0519,0x8a00493a051a,0x83003b39041b,0x7e003a38041b,0x84003b38041c,0x7f003937041c,0x81003836041d,0x6f002935031d,0x75002a35031e,0x70002834031e,0x6a002633031e,0x6c002532031f,0x66002331031f,0x50001431021f,0x48001130021f,0x40000e2f021f,0x36000a2e021f,0x2e011f,0x2d011f,0x2d011e,0x2c011e,0x2c011d,0x2c001d,0x2c001c,0x2c001b,0x2c001a,0x2c0019,0x2d0019,0x2d0018,0x2d0017,0x2e0017,0x2e0016,0x2f0015,0x300014,0x300013,0x310012,0x320011,0x320010,0x330010,0x3a0037430204,0x3e0037430205,0x410037430206,0x470040440206,0x4b0040440207,0x530048450208,0x570048450209,0x5f004f46020a,0x66004f46030b,0x71005547030d,0x75005b48030d,0x79005b48030e,0x7d005b48030f,0x80006049030f,0x830060490310,0x870060490311,0x8b0060490312,0x9f00654a0415,0xb0006a4b0517,0xb4006a4b0518,0xb8006a4b0519,0xbd006a4b051a,0xba00654a051a,0xbf00654a051b,0xce00654a061d]
  | 59 => #[0xcc006049061d,0xd1006049061e,0xd5006c48071e,0xd3006c47071e,0xd8006c47071f,0xd6006c46071f,0xd4006c45071f,0xda007845081f,0xd8007844081f,0xd6007843081f,0xd4007842081f,0xd8008241091f,0xd2008241091e,0xd0008140091e,0xcd00803f091e,0xc6007f3f091d,0xc3007e3e091d,0xc800873e0a1d,0xc100853e0a1c,0xbe00833d0a1c,0xb700813d0a1b,0xb3007f3c0a1b,0xad007c3c0a1a,0xa9007a3b0a1a,0xa200773b0a19,0x9e00793b0b18,0x9a00763a0b18,0x9200723a0b17,0x8b006d3a0b16,0x860069390b16,0x7e0064390b15,0x76005e390b14,0x790062390c14,0x70005c390c13,0x670055390c12,0x5e004e390c11,0x540046390c10,0x49003d390c0f,0x3d0033390c0e,0x2f0026390c0d,0x32002a390d0d,0x3100293a0d0c,0x2000193a0d0b,0x3a0d0a,0x3a0d09,0x3b0d08,0x3b0d07,0x3c0d06,0x3c0e05,0x3c0e04,0x3d0e04,0x3d0e03,0x3d0e02,0x3e0e01]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (470/1000) (500/1000) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 3830 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3808 : ∀ i : Fin 22, validPacked (3808+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3830) : validPacked i := by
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
  have hh := validCert_3808 ⟨i-3808,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨219,74,0,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x190018001700170016001500140013001200110010000f000e000d000c000b,0x230023002300220022002100200020001f001e001d001d001c001c001b001a,0x2a002900290029002900290028002800280028002700260026002500250024,0x2d002d002d002d002c002c002c002b002b002b002b002b002b002b002b002b,0x340033003300330032003200320031003000300030002f002f002f002e002d,0x3f003e003d003d003c003c003b003a00390038003800370036003600350035,0x4e004d004c004b004a00490048004700460045004400430042004200410040,0x5a00590059005800570056005500540054005300520052005100500050004f,0x64006300630062006100610060005f005f005e005d005d005c005c005c005b,0x6f006e006e006d006c006b006a006a00690069006800670067006600650065,0x7b007a007a0079007800770077007600750075007400740073007200710070,0x860085008500840083008300830082008100800080007f007e007e007d007c,0x8b008b008b008b008b008a008a008a008a008a008900880088008700860086,0x900090008f008f008f008f008e008e008e008e008e008e008d008c008c008b,0x99009800970097009600950094009400940093009300920092009200910090,0xa400a300a300a200a100a100a000a0009f009e009d009c009b009b009a009a,0xb300b200b100b000af00ae00ad00ad00ac00ab00aa00a900a800a700a600a5,0xc000bf00be00bd00bc00bb00ba00ba00b900b800b700b700b600b600b500b4,0xcc00cb00ca00ca00c900c900c800c700c700c600c500c400c300c300c200c1,0xd400d300d300d200d200d100d100d000d000cf00cf00ce00ce00cd00cd00cc,0xde00dd00dd00dc00dc00db00da00d900d900d800d800d700d600d600d500d5,0xe500e400e400e400e300e300e300e200e200e200e100e000e000df00df00de,0xec00ec00ec00eb00ea00ea00e900e900e900e800e800e800e700e600e600e5,0xf400f400f300f200f100f100f000f000f000ef00ee00ee00ed00ed00ed00ec,0xfc00fc00fb00fb00fa00fa00f900f900f800f700f700f600f600f500f500f4,0x1080107010601060105010501040103010201020101010000ff00fe00fe00fd,0x1160115011401130112011201110110010f010f010e010d010c010b010a0109,0x12501240123012201210120011f011e011d011d011c011b011a011901180117,0x13201310130012f012f012e012e012d012c012b012a01290129012801270126,0x139013901390138013701370136013601360135013501350134013401330133,0x13c013c013c013c013b013b013b013b013b013a013a013a013a013a013a0139,0x143014201420141014101410140013f013f013e013e013e013e013d013d013d,0x14e014d014c014b014a01490149014801470147014601460145014401440143,0x1580158015701560156015501540153015301520152015101510150014f014e,0x16301630162016101610160015f015f015e015d015d015c015c015b015a0159,0x16b016a016901110168010f010f010f010e010d016701670166016501650164,0x17901780177017601750175017401740173017201710170016f016e016d016c,0x18501840183018201810180017f017e017d017d017c017c017b017b017a017a,0x1910190018f018f018e018e018d018c018c018b018a01890188018701860185,0x195019501950195019501950195019401940193019301930192019101910191,0x196019601960196019601950195019501950195019501950195019501950195,0x19f019e019d019d019c019b019b019a019a0199019901980198019801970196,0x1ac01ab01aa01a901a801a701a601a501a401a301a301a201a201a101a0019f,0x1b801b701b601b601b501b501b401b301b201b101b001b001af01af01ae01ad,0x1c401c301c201c201c101c101c101c001bf01be01bd01bc01bb01bb01ba01b9,0x1d001cf01ce01ce01cd01cc01cc01cb01ca01ca01c901c801c801c701c601c5,0x1db01db01da01d901d801d801d701d701d601d601d501d501d401d301d201d1,0x1e501e501e401e301e301e201e201e101e001e001df01df01de01dd01dc01dc,0x1ee01ed01ed01ed01ec01ec01eb01ea01ea01e901e801e701e701e701e601e6,0x1f301f301f201f201f101f101f101f001f001f001f001ef01ef01ef01ee01ee,0x1fa01fa01f901f801f801f701f701f701f601f601f601f601f601f501f401f3,0x205020402030203020202020201020001ff01fe01fe01fd01fd01fc01fb01fb,0x2100210020f020e020d020c020b020b020a020a020902080207020602060205,0x21d021d021c021c021b021a0219021802170216021502150214021302120211,0x22a022902290228022702270226022502240223022202210220021f021f021e,0x2370237023602360235023402330233023202310230022f022e022d022c022b,0x2400240023f023e023e023d023d023d023c023b023a023a0239023902380238,0x249024902480247024702460246024502440244024402430242024202420241,0x250024f024f024f024e024e024e024d024d024c024c024b024a024a024a0249,0x25a025a02590258025802570256025602550255025402530253025302520251,0x2640264026302630262026102600260025f025f025e025d025d025c025c025b,0x26e026d026c026c026b026b026a026902690268026802670266026602650265,0x27902790278027702760275027402730272027102700270026f026e]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_768 : ∀ i : Fin 32, refOK localPhase0 refs0 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_800 : ∀ i : Fin 32, refOK localPhase0 refs0 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_832 : ∀ i : Fin 32, refOK localPhase0 refs0 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_864 : ∀ i : Fin 32, refOK localPhase0 refs0 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_896 : ∀ i : Fin 32, refOK localPhase0 refs0 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_928 : ∀ i : Fin 32, refOK localPhase0 refs0 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_960 : ∀ i : Fin 32, refOK localPhase0 refs0 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_992 : ∀ i : Fin 32, refOK localPhase0 refs0 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 1024) : refOK localPhase0 refs0 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked0_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked0_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked0_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked0_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked0_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked0_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked0_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked0_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨219,37,32,32⟩
def refs1 : Array ℕ := #[0x2850284028302830282028102810280027f027f027e027d027c027c027b027a,0x2910290028f028f028e028d028d028c028c028b028a02890288028802870286,0x29c029c029c029b029b029a0299029802970296029502940293029302920292,0x2a302a202a202a202a202a202a102a102a102a102a0029f029e029d029d029d,0x2a602a602a602a602a602a502a502a402a402a402a402a402a402a402a402a4,0x2ad02ac02ac02ac02ab02ab02ab02aa02a902a902a902a802a802a802a702a6,0x2b902b902b802b802b702b602b502b402b302b302b202b102b002b002af02ae,0x2c502c502c402c402c302c202c202c102c002bf02be02bd02bc02bb02ba02ba,0x2d102d002d002cf02ce02ce02cd02cc02cc02cb02ca02c902c802c702c702c6,0x2dc02db02db02da02d902d802d702d602d602d502d402d402d302d302d202d2,0x2e802e702e702e602e502e402e302e302e202e102e002df02df02de02dd02dd,0x2f502f502f402f302f202f102f102f002ef02ef02ee02ed02ec02eb02ea02e9,0x300030002ff02fe02fe02fd02fd02fc02fb02fb02fa02f902f902f802f702f6,0x306030503050305030403040304030403030303030303030302030203010300,0x30b030a03090309030903090308030803080308030803080307030603060306,0x31403130312031203110310030f030f030f030e030e030d030d030d030c030c,0x320031f031e031d031c031c031b031a03190318031703170316031603150315,0x32d032c032b032a032a03290328032703260325032503240323032303220321,0x33a033a033903380337033603350335033403330332033103300330032f032e,0x34503440343034303420342034103400340033f033e033e033d033d033c033b,0x34d034c034c034b034b034a034a034903490348034803470347034603460345,0x35603550355035403540353035303520352035103510350034f034e034d034d,0x35d035d035c035c035b035b035b035a035a035a035903580358035703570357,0x36303630363036203610361036003600360035f035f035f035e035e035e035d,0x36b036b036a036a036903680367036703670366036603650364036403640363,0xfc00fc00fb00fb036c036c00f900f900f800f700f700f600f600f500f5036b,0x37703760375037503740374037303720371037103700370036f036e036d00fd,0x38403830382038103800380037f037e037d037d037c037b037a037903780378,0x12501240123012201210120011f011e011d011d011c011b011a011901180118,0x13201310130012f012f012e012e012d012c012b012a01290129012801270126,0x385038503850137013701370136013601360135013501350134013401330133,0x387013d013c013c013c013c013c013b013b0386038603860386038603860385,0x38d038c038b038b038a038a038a038903890389038803880388038803870387,0x14e039603950394039303930392039103900390038f038f038f038e038e038d,0x3980158015701560156015501540153015301520152039701510150014f014e,0x3a303a303a203a103a103a0039f039f039e039d039d039c039c039b039a0399,0x3ad03ad03ac03ab03ab03aa03aa03aa03a903a803a703a703a603a503a503a4,0x3b803b703b703b603b503b503b403b403b303b203b103b103b003b003af03ae,0x3c403c303c203c103c003bf03bf03be03bd03bc03bb034503ba0344034303b9,0x3cb019a03ca03ca019c03c903c903c803c803c803c703c703c603c603c503c5,0x3cd03cc03cc03cc03cc03cc03cc0196019601960196019601980198019803cb,0x3ce03ce03ce03ce03ce03cd03cd03cd03cd03cd03cd03cd03cd03cd03cd03cd,0x3d703d603d503d503d403d303d303d203d203d103d103d003d003d003cf03ce,0x3e003df03df03de03de03dd03dd03dc03dc03db03db03da03da03d903d803d7,0x3ee03ed03ec03eb03ea03e903e803e703e703e603e503e403e303e203e103e0,0x3f903f803f703f603f503f503f503f403f303f303f203f103f003f003ef03ef,0x404040404030403040204010401040003ff03fe03fd03fc03fc03fb03fa03fa,0x40f040e040d040d040c040b040a04090408040802e502e60407040604060405,0x41a041904180418041704160416041504150415041404130412041104100410,0x4230423042204210420041f041f041e041e041e041d041d041d041c041b041a,0x429042904280428042804280427042604260425042504250424042404240423,0x42e042e042d042d042d042c042c042c042b042b042b042a042a042904290429,0x43804370436043604350434043304330432043204320431043104300430042f,0x44404440443044204410440043f043f043e043d043c043b043a043904390438,0x451045104500450044f044e044d044c044b044a044904490448044704460445,0x45f045e045d045c045b045b045a045904590458045704560455045404530452,0x4680467046604660465028f04640464028d0463028c0462028a028a04610460,0x4720472047004710470046e046f046e046d046d046c046b046a046a04690469,0x47a047904780478047804770477047704760476047604750474047404740473,0x47f047f047e047e047e047d047d047d047c047c047c047b047b047b047a047a,0x488048704870486048504850484048304830483048204820482048104810480,0x491049104900490048f048e048d048d048c048b048b048a048a048904890489,0x49d049c049b049b049a04990498049704970496049604950494049304920492,0x27a04a804a704a704a604a504a404a404a304a204a204a104a0049f049e049d]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_768 : ∀ i : Fin 32, refOK localPhase1 refs1 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_800 : ∀ i : Fin 32, refOK localPhase1 refs1 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_832 : ∀ i : Fin 32, refOK localPhase1 refs1 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_864 : ∀ i : Fin 32, refOK localPhase1 refs1 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_896 : ∀ i : Fin 32, refOK localPhase1 refs1 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_928 : ∀ i : Fin 32, refOK localPhase1 refs1 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_960 : ∀ i : Fin 32, refOK localPhase1 refs1 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_992 : ∀ i : Fin 32, refOK localPhase1 refs1 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 1024) : refOK localPhase1 refs1 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked1_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked1_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked1_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked1_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked1_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked1_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked1_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked1_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨256,37,32,32⟩
def refs2 : Array ℕ := #[0x286028404ac028304ab0281028104aa027f027f027e027d04a9027c027b027a,0x4b1029004b004b0028e04af028d0463028c0462028a04ae0288028804ad0286,0x29c029c029c04b3029b029a029a029802970297029502950293029304b20292,0x4b504b404b404b404b404b402a102a102a102a102a0029e029e029d029d029d,0x2a702a702a702a702a702a602a604b604b604b604b604b604b604b604b604b6,0x4bf04be04be04bd04bc04bc04bb04bb04ba04ba04ba04b904b804b804b704b7,0x4c804c704c604c604c504c404c304c304c204c204c204c104c104c104c004c0,0x4d304d304d204d204d104d004cf04ce04cd04cc04cb04cb04ca04ca04c904c9,0x2d102d002d002cf02ce02ce02cd04d804d804d702ca02ca04d604d504d504d4,0x4dd04dc04dc04db04da04d902d702d602d602d502d402d402d302d302d202d2,0x4e604e504e404e304e3040704060406040504e204e104e004e004df04de04de,0x4f204f104f104f004ef04ee04ed04ed04ec04eb04ea04e904e804e804e704e6,0x4fd04fc04fc04fb04fa04fa04fa02fe04f904f904f804f704f604f504f404f3,0x30704ff04ff04ff04ff04ff0305030503050305030403040304030404fe04fd,0x30b030a03090309050205020501050105010501050105010500050005000307,0x31403130312031203100310030f030f0504030e030e030d05030503030b030b,0x320031f031e031d0505031c031b031a03190319031703170316031603150315,0x32d032c032b032a032a05080328032803260507032505060323032303220321,0x33a033a033803380337050a03350509033403330332033103300330032f032e,0x510050f03b903b903b803b80341050e050e050d033e033e050c050c033c050b,0x518051705170516051605150515051405140513051305120512051105110510,0x520051f051e051e051e051d051d051d051c051b051b051b051a051905180518,0x52300e800e800e800e700e7035d035d035d035c035c05220521052105210520,0x529052905290529052805280528052805270526052605250525052505240523,0x532053205310530052f052f052e052e052e052d052d052c052b052b052b052a,0x53b053b053a053a053905390538053805370536053605350534053305330532,0x54103760375054003740374053f0372053e053e03700370053d036d036d053c,0x38403830382038103800380037f037e037d037d037c037b037a037903780378,0x12501240123012201210120011f011e011d011d011c011b011a011901180118,0x13201310130012f012f012e012e012d012c012b012a01290129012801270126,0x545054505450544054405440543054305430135054205420134013401330133,0x389013f013e013e013e013d013d013d013d0547054705460546054605460545,0x54c054b054a054a054a038c038c054905490549054905480548054803890389,0x557055605550554055305530552055105500550054f054e054e054d054d054d,0x56205610560055f055f055e055e055d055c055b055b055a055a055905580557,0x3a303a303a203a103a1056a0569056905680567056705660565056405630563,0x3ad03ad03ac056b03ab03aa03aa03aa03a903a803a703a703a603a503a503a4,0x342034103410572057105710570057003b3056f056e03b1056d03b003af056c,0x57c057b057b057a057a05790579057805770576057503bb057403ba05730343,0x1980199019a019a019b058105810580057f057f057e057e057d057d057c057c,0x3cd03cc03cc03cc03cc03cc03cc019601960196019601960197019801980198,0x3ce03ce03ce03ce03ce03cd03cd03cd03cd03cd03cd03cd03cd03cd03cd03cd,0x3d703d703d503d503d403d303d303d203d203d103d103d003d003d003cf03ce,0x3e0058703df058603de0585058505840584058305830582058203d903d903d7,0x58c058b03ec03ec03ea03ea03e8058a03e7058903e503e503e303e303e10588,0x3f903f803f703f603f503f503f503f403f303f303f203f1058e03f0058d03ef,0x594059405930593059205910591059003fe03fe03fd03fc03fc03fb058f058f,0x59e059e059d059d059c059c059b059a05990599059805980597059602e30595,0x5a705a705a605a605a605a505a505a405a305a305a205a105a005a0059f059f,0x4250425042505ae05ad05ad05ac05ac0420042005ab05aa05aa05aa05a905a8,0x5b305b305b205b205b205b205b105b005b005b005af05af05af042604260426,0x5ba05ba05b905b805b805b705b705b705b605b605b505b405b405b305b305b3,0x43805c20436043605c105c005bf05bf05be05be05be05bd05bd05bc05bc05bb,0x44404440443044204410440043f043f043e043d043c043b043a043904390438,0x451045104500450044f044e044d044c044b044a044904490448044704460445,0x45f045d045d045c045b045b05c3045904590458045704560455045304530452,0x46705cb05ca05ca05c905c8046405c705c6028c028c028b028a028a05c505c4,0x5d305d305d205d205d205d105d105d105d005d005cf05ce05cd05cd05cc05cc,0x5db05db05da05da05da05d905d805d805d705d705d605d605d505d505d505d4,0x5e005df05df05df05de05de047f047f047f047e047e05dd05dc05dc05dc05dc,0x5e805e805e705e605e605e605e505e505e405e405e305e305e205e205e105e1,0x2640264026302630261026102600260025f025f025e05eb05eb05ea05e905e9,0x5ef05ee05ed05ed05ec026b026a026902690268026802670266026602650265,0x27a04a804a704a705f304a504a405f205f104a204a205f0049f049f049e05ef]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_768 : ∀ i : Fin 32, refOK localPhase2 refs2 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_800 : ∀ i : Fin 32, refOK localPhase2 refs2 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_832 : ∀ i : Fin 32, refOK localPhase2 refs2 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_864 : ∀ i : Fin 32, refOK localPhase2 refs2 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_896 : ∀ i : Fin 32, refOK localPhase2 refs2 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_928 : ∀ i : Fin 32, refOK localPhase2 refs2 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_960 : ∀ i : Fin 32, refOK localPhase2 refs2 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_992 : ∀ i : Fin 32, refOK localPhase2 refs2 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 1024) : refOK localPhase2 refs2 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked2_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked2_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked2_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked2_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked2_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked2_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked2_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked2_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

def localPhase3 : Phase := ⟨219,37,64,32⟩
def refs3 : Array ℕ := #[0x5ff05fe05fd05fd05fc05fb05fb05fa05f905f905f805f705f605f605f505f4,0x60806070606060606050604060402310231022f022e06030602060206010600,0x613061306130612061206110610060f060e060d060c060b060a060a06090609,0x61a061906190619061906190618061806180618061706160615061406140614,0x61c061c061c061c061c061b061b061b061b061b061b061b061b061b061b061b,0x62406230623062306220622062206210620061f061f061e061e061e061d061c,0x632063106300630062f062e062d062c062b062b062a06290628062706260625,0x63d063d063c063c063b063a063a063906380638063706360635063406330633,0x649064806480647064606460645064406440643064206410640063f063f063e,0x654065306530652065106510650064f064f064e064d064c064b064b064a064a,0x65e065d065d065c065b065a01d201d206590659065806570657065606550655,0x66b066a0669066806670666066606650664066406630663066206610660065f,0x6770676067506740674067306730672067106710670066f066f066e066d066c,0x67d067c067c067c067b067b067b067b067a067a067a067a0679067906780677,0x68106810680068006800680067f067f067f067f067f067f067e067d067d067d,0x68b068a06890689068806870686068606860685068506840684068406830682,0x698069706960695069406940693069206910690068f068e068d068d068c068c,0x6a406a306a206a106a106a0069f069e069d069c069c069b069a069a06990699,0x6b006b006af06ae06ad06ac06ab06ab06aa06a906a806a806a706a706a606a5,0x6b906b806b706b70179017901770176017606b606b506b506b406b306b206b1,0x6c106c006c006bf06bf06be06be06bd06bd06bc06bc06bb06bb06ba06ba06b9,0x6c706c606c606c506c506c406c406c306c306c206c2055105520552039506c1,0x6ce06ce06cd06cd06cc06cc06cc06cb06cb06cb06ca06c906c906c806c806c8,0x36303630363036203610361036003600360035f035f035f035e035e035e06ce,0x6d606d606d506d506d406d306d206d206d206d106d106d006cf06cf06cf0363,0x6de06de06dd06dd06dc06dc06db06db06da06d906d906d806d806d706d706d6,0x37703760375037503740374037303720371037103700370036f036e036d06df,0x38403830382038103800380037f037e037d037d037c037b037a037903780378,0x12501240123012201210120011f011e011d011d011c011b011a011901180118,0x6e001310130012f012f012e012e012d012c012b012a01290129012801270126,0x6e606e606e606e506e506e506e406e406e406e306e306e306e206e206e106e1,0x387038706e906e906e906e906e906e806e806e706e706e706e706e706e706e6,0x6ea038c038b038b038a038a038a038903890389038803880388038803870387,0x6f306f206c106f106f006f006ef06ee06ed06ed06ec06ec06ec06eb06eb06ea,0x6fe06fe06fd06fc06fc06fb06fa06f906f906f806f806f706f606f506f406f3,0x7090709070807070707070607050705070407030703070207020701070006ff,0x7110711050907100710033203320332070f070e070d070d070c070b070b070a,0x71d071c071c071b071a07190718071807170716071507150714071407130712,0x729072807270726072507240724072307220721072000cc00cb071f00ca071e,0x732073107300730072f072e072e072d072d072d072c072c072b072b072a072a,0x7340734073407340734073407340733073307330733073303d003d003d00732,0x736073607360736073607350735073507350735073507350735073507350734,0x73f073e073d073d073c073b073b073a073a0739073907380738073807370736,0x74807470747074607460745074507440744074307430742074207410740073f,0x756075507540753075207510750074f074f074e074d074c074b074a07490748,0x760075f075e075e075d075d075d075c075b075b075a07590758075807570757,0x76b076b076a076a076907680768076707660765076407630763076207610761,0x7760775077407730772077107700770076f076f006c006d076e076d076d076c,0x780077f077e077e077d077c077c077b077b077b077a077a0779077807770777,0x789078907880788078707860786078507850785078407830783078207810780,0x78f078f078e078e078e078d078c078c078c078b078b078b078a078a078a0789,0x794079407930793079307920792079207910790079007900790078f078f078f,0x79e079d079c079c079b079a0799079907980798079807970797079607960795,0x7aa07aa07a907a807a707a607a507a507a407a307a207a107a0079f079f079e,0x7b707b707b607b607b507b407b307b207b107b007af07af07ae07ad07ac07ab,0x7c407c307c207c107c007c007bf07be07be04aa07bd07bc07bb07ba07b907b8,0x7cc07cb07ca07ca07c9001700160016001507c8001307c70010001007c607c5,0x7d607d607d407d507d407d207d307d207d107d107d007cf07ce07ce07cd07cd,0x7dd07dc07db07db07db07da07da07da07d907d907d907d807d707d707d707d7,0x47f047f047e047e047e047d047d047d047c047c047c07de07de07de07dd07dd,0x7e207e107e107e007df04850484048304830483048204820482048104810480,0x7ec07eb07ea07ea07e907e807e707e707e607e507e507e407e407e307e307e3,0x7f807f707f607f607f507f407f307f207f207f107f107f007ef07ee07ed07ed,0x5f4080107b407b4080007b207ff07ff07fe07fd07fd07fc07fb07fa07f907f8]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_768 : ∀ i : Fin 32, refOK localPhase3 refs3 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_800 : ∀ i : Fin 32, refOK localPhase3 refs3 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_832 : ∀ i : Fin 32, refOK localPhase3 refs3 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_864 : ∀ i : Fin 32, refOK localPhase3 refs3 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_896 : ∀ i : Fin 32, refOK localPhase3 refs3 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_928 : ∀ i : Fin 32, refOK localPhase3 refs3 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_960 : ∀ i : Fin 32, refOK localPhase3 refs3 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked3_992 : ∀ i : Fin 32, refOK localPhase3 refs3 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked3 (i : ℕ) (hi : i < 1024) : refOK localPhase3 refs3 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked3_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked3_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked3_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked3_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked3_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked3_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked3_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked3_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked3_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked3 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase3 localHeights3 i := by
  have ok := refChecked3 i hi
  have eq : localGrid.bin 7 1 localPhase3 i = packedBin (refAt refs3 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights3
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass3 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights3 i).1+(localHeights3 i).2) := by decide +kernel

def localPhase4 : Phase := ⟨256,37,64,32⟩
def refs4 : Array ℕ := #[0x60005fe080505fd080405fb05fb080305f905f905f805f7080205f605f505f4,0x80c0607080b080b0605080a0604080902310808022e08070602060208060600,0x61306130613080e061206110611060f060e060e060c060c060a060a080d0609,0x810080f080f080f080f080f0618061806180618061706150615061406140614,0x61d061d061d061d061d08110811081108110811081108110811081108110811,0x81708170817062408160816081508150814081308130813061f061f08120812,0x820081f081e081e081d081d081c081c081b081b081b081a081a081908180818,0x82b082b082a082a082908280827082608250824082308230822082208210821,0x649064806480647064606460645082e082e04dc06420642082d04df04df082c,0x832083108310830082f082f0650064f064f064e064d064c064b064b064a064a,0x83c083b083a08390839083808370837083601d101d008350835083408330833,0x847084608460845084408430842084208410840083f083f083e083e083d083c,0x85108500850084f084e084e084e0674084d084d084c084b084a084a08490848,0x67e08520852085208520852067c067c067c067c067b067b067b067b08510851,0x68106810680068008550855085408540854085408540854085308530853067e,0x68b068a06890689068706870686068608580685068506840857085708560681,0x698069706960695085906940693069206910691068f068e068d068d068c068c,0x6a406a306a206a106a1085d069f085c069d085b069c085a069a069a06990699,0x6b006b006ae06ae06ad085e06ab03ac06aa06a906a806a806a706a706a606a5,0x86508640863086308620862017708610861017506b506b50860085f06b2056e,0x86b06f306f306f406f4086a086a086908690868086808670867086608660865,0x8720871087008700870086f086f086f086e086d086d086d086c086c0555086b,0x524035f035f035f035e035e06ce06ce06ce06cd06cd08740873087308730872,0x529052905290529052805280528052805270526052605250525052505240524,0x87c087c087b087a08790879087808780878087708770876087508750875052a,0x8850885088408840883088308820882088108800880087f087e087d087d087c,0x54103760375054003740374053f0372053e053e03700370053d036d036d0886,0x38403830382038103800380037f037e037d037d037c037b037a037903780378,0x12501240123012201210120011f011e011d011d011c011b011a011901180118,0x6e001310130012f012f012e012e012d012c012b012a01290129012801270126,0x88a088a088a08890889088908880888088806e30887088706e206e206e106e1,0x38903890388038803880387038703870387088c088c088b088b088b088b088a,0x88d054b054a054a054a038c038c054905490549054905480548054803890389,0x8950894086b089308920892034f0350089108910890088f088f088e088e088e,0x8a0089f089e089d089d089c089c089b089a0899089908980898089708960895,0x709070907080707070708a808a708a708a608a508a508a408a308a208a108a1,0x7110711050903340710033203320332070f070e070d070d070c070b070b070a,0xc908ae08ae00c708ad050d08ac08ac071708ab050b071508aa0714071308a9,0x8b708b608b608b508b508b408b408b308b2072208b1072008b000cb08af00ca,0x8be08bd0731073108bc072f072f08bb08ba08ba08b908b908b808b808b708b7,0x7340734073407340734073407340733073307330733073303cf03d003d008be,0x736073607360736073607350735073507350735073507350735073507350734,0x73f08bf073d073d073c073b073b073a073a0739073907380738073807370736,0x74808c5074708c4074608c308c308c208c208c108c108c008c007410741073f,0x8cb08ca07540754075208c9075008c8074f08c7074d074d074b074b074908c6,0x760075f075e075e075d075d075d075c075b075b075a075908cd075808cc0757,0x8d308d308d208d208d108d008d008cf07650765076407630763076208ce08ce,0x8dd08dd08dc08db08da08da08d908d908d808d808d708d708d608d5006a08d4,0x8e508e508e408e408e408e308e308e208e108e108e008e008df08df08de08de,0x8eb08eb08eb08eb08ea08ea08e908e90787078708e808e708e708e708e608e6,0x8f008f008ef08ef08ef08ee08ed08ed08ed08ed078d078d078d078c078c08ec,0x8f708f708f608f508f508f408f408f408f308f208f108f108f108f008f008f0,0x79e08ff079c079c08fe08fd08fc08fc08fb08fb08fb08fa08fa08f908f908f8,0x7aa07aa07a907a807a707a607a507a507a407a307a207a107a0079f079f079e,0x7b707b707b607b607b507b407b307b207b107b007af07af07ae07ad07ac07ab,0x7c407c207c207c107c007c0090007be07be04aa07bd07bc07bb07b907b907b8,0x7cb090709060906090509040016090300140013001300110010001009020901,0x90f090f090e090e090e090d090d090d090c090c090b090a0909090909080908,0x47c047c09140914091409140913091309120912091109110910091009100910,0x5e005df05df05df05de05de047f047f047f047e047e047e047d047d047d047d,0x25a025a02590258025805e605e505e505e405e405e305e305e205e205e105e1,0x91b091a091909190918091809170917091609160915025d025d025c025b025b,0x92609250924092409230922092109200920091f091f091e091d091d091c091c,0x5f4080107b407b407b307b207ff07b0092807fd07fd092707fa07fa07f90926]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_768 : ∀ i : Fin 32, refOK localPhase4 refs4 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_800 : ∀ i : Fin 32, refOK localPhase4 refs4 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_832 : ∀ i : Fin 32, refOK localPhase4 refs4 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_864 : ∀ i : Fin 32, refOK localPhase4 refs4 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_896 : ∀ i : Fin 32, refOK localPhase4 refs4 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_928 : ∀ i : Fin 32, refOK localPhase4 refs4 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_960 : ∀ i : Fin 32, refOK localPhase4 refs4 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked4_992 : ∀ i : Fin 32, refOK localPhase4 refs4 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked4 (i : ℕ) (hi : i < 1024) : refOK localPhase4 refs4 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked4_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked4_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked4_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked4_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked4_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked4_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked4_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked4_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked4_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked4 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase4 localHeights4 i := by
  have ok := refChecked4 i hi
  have eq : localGrid.bin 7 1 localPhase4 i = packedBin (refAt refs4 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights4
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass4 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights4 i).1+(localHeights4 i).2) := by decide +kernel

def localPhase5 : Phase := ⟨219,74,96,32⟩
def refs5 : Array ℕ := #[0x934093309320932093109300930092f092e092e092d092c092b092b092a0929,0x942094109400940093f093e093d093c093b093a093909380937093609350934,0x94c094c094c094b094b094a0949094909480947094609460945094509440943,0x952095209520952095209520951095109510950094f094f094f094e094e094d,0x956095509550955095409540954095409540954095409540954095309530953,0x95e095d095d095d095c095b095b095a09590959095909580958095809570956,0x9690968096709670966096609650964096309620962096109600960095f095f,0x97709770976097509740973097209710970096f096e096d096c096c096b096a,0x98109800980097f097e097e097d097c097c097b097a097a0979083408340978,0x98a0989098909880987098709860985098509840983098309820982098203f6,0x9950994099409930992099109900990098f098f098e098d098d098c098b098b,0x9a109a009a0099f099e099d099d099c099b099b099a099a0999099809970996,0x9ac09ab09ab09aa09a909a909a909a809a709a609a609a509a409a409a309a2,0x9b109b109b109b109b109b009b009b009b009b009af09af09af09ae09ad09ac,0x9b609b609b509b509b509b509b409b409b409b409b409b309b209b209b209b1,0x9c009bf09be09be09bd09bc09bb09ba09ba09b909b909b809b809b809b709b6,0x9cb09ca09ca09c909c809c809c709c709c609c509c409c309c209c209c109c1,0x9da09d909d809d709d609d509d409d409d309d209d109d009cf09ce09cd09cc,0x9e309e209e109e009df09de09dd09dd056b09dc03aa03aa03a903a903a809db,0x9ef09ee09ed09ed09ec09ec09eb09ea09ea09e909e809e709e609e609e509e4,0x39409f609f609f509f509f409f409f309f309f209f209f109f109f009f009ef,0x6c706c606c606c506c506c406c306c306c306c206c205510552055203950395,0x9fd09fc09fc09fc09fb09fb09fb09fa09fa09fa09f909f809f809f709f706c7,0xa030a030a030a020a010a010a000a000a0009ff09ff09ff09fe09fe09fe09fd,0x6d606d606d50a0406d306d306d206d206d206d106d006d006cf06cf06cf0a03,0x6de06de06dd06dd0a050a0506db06db06da06d906d906d806d806d706d706d6,0x3770376037503750374037403730372037103710a060370036f036e036e06df,0x11603830382038103800380037f037e037d037d037c037b037a03790a070378,0xa140a130a120a110a100a0f0a0e0a0d0a0c0a0c0a0b0a0a0a090a0801170117,0x6e00a200a1f0a1e0a1e0a1d0a1d0a1c0a1b0a1a0a190a180a180a170a160a15,0xa230a220a220a2106e506e506e406e406e406e306e306e306e206e206e106e1,0xa260a260a260a260a250a250a250a250a250a240a240a240a240a240a240a23,0xa2d0a2c0a2c0a2b0a2b0a2b0a2a0a290a290a280a280a280a280a270a270a27,0x5170a36034d0a350a340a330a330a320a310a310a300a300a2f0a2e0a2e0a2d,0xa3f0a3f0a3e0a3d0a3d0a3c0a3b0a3a0a3a0a390a390a380a380a3705160517,0xa4a0a4a0a490a480a480a470a460a460a450a440a440a430a430a420a410a40,0xa540a530a520a510a5003310331033103300a4f0a4e0a4e0a4d0a4c0a4c0a4b,0xa620a610a600a5f0a5e0a5e0a5d0a5d0a5c0a5b0a5a0a590a580a570a560a55,0xa6f0a6e0a6d0a6c0a6b0a6a0a690a680a670a670a660a660a650a650a640a63,0xa790a780a770a770a760a760a750a740a740a730a720a7103d90a7005820a6f,0xa7c0a7b0a7b0a7b0a7b0a7b0a7b0a7a0a7a0a7a0a7a0a7a0737073807380a79,0xa7e0a7e0a7e0a7d0a7d0a7c0a7c0a7c0a7c0a7c0a7c0a7c0a7c0a7c0a7c0a7c,0xa870a860a850a850a840a830a830a820a820a810a810a800a800a800a7f0a7e,0xa940a930a920a910a900a8f0a8e0a8d0a8c0a8b0a8b0a8a0a8a0a890a880a87,0xaa10aa00a9f0a9f0a9e0a9e0a9d0a9c0a9b0a9a0a990a980a970a970a960a95,0xaae0aad0aac0aab0aaa0aaa0aaa0aa90aa80aa70aa60aa50aa40aa40aa30aa2,0xab80ab80ab70ab70ab60ab50ab50ab40ab30ab30ab20ab10ab10ab00aaf0aaf,0xac30ac30ac20ac20ac10ac10ac00ac00abf0abf0abe0abd0abc0abb0aba0ab9,0xace0ace0acd0acc0acc0acb0acb0aca0ac90ac90ac80ac80ac70ac60ac50ac4,0xad60ad50ad50ad50ad40ad40ad30ad30ad30ad20ad10ad00ad00ad00acf0acf,0xadd0add0adc0adc0adb0ada0ada0ad90ad90ad90ad90ad80ad80ad80ad70ad6,0xae30ae30ae20ae20ae20ae10ae10ae10ae00adf0adf0adf0adf0ade0add0add,0xaef0aee0aed0aed0aec0aeb0aea0aea0ae90ae80ae80ae70ae70ae60ae50ae4,0xafa0afa0af90af80af70af60af50af50af40af40af30af20af10af00af00aef,0xb030b030b020b020b0104a705f304a50b0005f20aff0aff0afe0afd0afc0afb,0xb0f0b0e0b0e0b0d0b0c0b0c0b0b0b0a00070b090b080b070b060b050b050b04,0xb1b0b1b0b1a0b1a0b190b180b170b170b160b150b140b130b120b110b100b10,0xb1f0b1f0b1e090e090e090d090d090d090c090c090b090b0b1d0b1d0b1c0b1c,0x5db05db0b2005da05da09140914091309120912091209110910091009100910,0x2500b240b240b240b230b230b230b220b220b210b2105dd05dc05dc05dc05db,0xb2c0b2c0b2b0b2a0b2a0b290b280b280b270b270b260b250b250b2502510251,0xb370b360b350b350b340b330b320b320b310b310b300b2f0b2f0b2e0b2e0b2d,0xb410b400b3f0b3f0b3e0b3e0b3d0b3c0b3c0b3b0b3b0b3a0b390b390b380b38,0x9290b49044e044e044d044c0b48044a0b470b460b450b440b430b430b420b41]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_768 : ∀ i : Fin 32, refOK localPhase5 refs5 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_800 : ∀ i : Fin 32, refOK localPhase5 refs5 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_832 : ∀ i : Fin 32, refOK localPhase5 refs5 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_864 : ∀ i : Fin 32, refOK localPhase5 refs5 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_896 : ∀ i : Fin 32, refOK localPhase5 refs5 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_928 : ∀ i : Fin 32, refOK localPhase5 refs5 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_960 : ∀ i : Fin 32, refOK localPhase5 refs5 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked5_992 : ∀ i : Fin 32, refOK localPhase5 refs5 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked5 (i : ℕ) (hi : i < 1024) : refOK localPhase5 refs5 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked5_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked5_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked5_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked5_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked5_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked5_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked5_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked5_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked5_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked5 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase5 localHeights5 i := by
  have ok := refChecked5 i hi
  have eq : localGrid.bin 7 1 localPhase5 i = packedBin (refAt refs5 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights5
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass5 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights5 i).1+(localHeights5 i).2) := by decide +kernel

def localPhase6 : Phase := ⟨219,74,128,32⟩
def refs6 : Array ℕ := #[0xb550b540b530b530b520b510b510b500b4f0b4f0b4e0b4d0b4c0b4c0b4b0b4a,0xb630b620b610b610b600b5f0b5e0b5d0b5c0b5b0b5a0b590b580b570b560b55,0xb6f0b6e0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b690b680b680b670b660b650b64,0xb750b750b750b750b750b740b730b730b730b730b720b720b720b710b710b70,0xb780b780b780b780b770b770b770b770b770b760b760b760b760b760b760b76,0xb7f0b7e0b7e0b7e0b7d0b7d0b7d0b7c0b7b0b7b0b7b0b7a0b7a0b7a0b790b78,0xb8b0b8a0b890b890b880b880b870b860b850b840b840b830b820b810b800b80,0xb990b980b970b960b950b940b930b920b910b900b8f0b8f0b8e0b8e0b8d0b8c,0xba201c401c401c50ba10ba10ba00b9f0b9f0b9e0b9d0b9d0b9c0b9b0b9b0b9a,0xbac0bab0bab0baa0ba90ba90ba80ba70ba70ba60ba50ba50ba40ba40ba40ba3,0xbb70bb60bb60bb50bb40bb30bb20bb20bb10bb10bb00baf0baf0bae0bad0bad,0xbc30bc20bc20bc10bc00bbf0bbf0bbe0bbd0bbd0bbc0bbc0bbb0bba0bb90bb8,0xbce0bcd0bcd0bcc0bcb0bcb0bcb0bca0bc90bc80bc80bc70bc60bc60bc50bc4,0xbd30bd30bd30bd30bd30bd20bd20bd10bd10bd10bd00bd00bd00bcf0bce0bce,0xbd70bd70bd60bd60bd60bd60bd50bd50bd50bd50bd50bd50bd40bd40bd40bd3,0xbe10be00bdf0bdf0bde0bdd0bdc0bdc0bdc0bdb0bdb0bda0bda0bd90bd80bd7,0xbec0beb0beb0bea0be90be90be80be80be70be60be50be40be30be30be20be2,0x10a010901080bf301070106010501050bf201030bf10bf001000bef0bee0bed,0x1170bf501160bf4011401130112011201110110010f010f010e010e010d010b,0x9ef09ee09ed09ed09ec09ec09eb09ea09ea09e909e809e709e609e609e50bf6,0x14b0bfd0bfd0bfc0bfc0bfb0bfb0bfa0bfa0bf90bf90bf80bf80bf70bf709ef,0xc050c040c040c030c030c020c010c010c010c000c000bff0bfe0bfe014c014c,0x9fd09fc09fc09fc09fb09fb09fb09fa09fa09fa09f909f809f809f709f70c05,0xa030a030a030a020a010a010a000a000a0009ff09ff09ff09fe09fe09fe09fd,0x6d606d606d50a0406d306d306d206d206d206d106d006d006cf06cf06cf0a03,0xfc06de06dd06dd0a050a0506db06db06da06d906d906d806d806d706d706d6,0x1080107010601060105010501040103010201020101010000ff00fe00fe00fd,0x1160115011401130112011201110110010f010f010e010d010c010b010a0109,0xc060a130a120a110a100a0f0a0e0a0d0a0c0a0c0a0b0a0a0a090a0801170117,0xc130c120c110c100c100c0f0c0f0c0e0c0d0c0c0c0b0c0a0c0a0c090c080c07,0x191019101910c190c180c180c170c170c170c160c160c160c150c150c140c14,0xc1c0c1c0c1c0c1c0c1b0c1b0c1b0c1b0c1b0c1a0c1a0c1a0c1a0c1a0c1a0191,0xc230c220c220c210c210c210c200c1f0c1f0c1e0c1e0c1e0c1e0c1d0c1d0c1d,0xc2e0c2d0c2c0c2b0c2a0c290c290c280c270c270c260c260c250c240c240c23,0xc390c380c370c360c360c350c340c330c330c320c320c310c310c300c2f0c2e,0xc430c430c420c410c410bad0c400c400c3f0c3e0c3e0c3d0c3d0c3c0c3b0c3a,0xc4a0c4a0c490c480ba50ba40ba40ba40ba30ba20c470c470c460c450c450c44,0xc580c570c560c550c540c540c530c530c520c510c500c4f0c4e0c4d0c4c0c4b,0xc650c640c630c620c610c600c5f0c5e0c5d0c5d0c5c0c5c0c5b0c5b0c5a0c59,0xa800a810a820c6c0c6b0c6b0c6a0c690c690c68073f0c6707410c6608c00c65,0xc6e0c6e0c6e0c6e0c6e0c6d0c6d0a7e0a7e0a7e0a7e0a7e0a7f0a800a800a80,0xc700c700c700c700c700c6f0c6f0c6e0c6e0c6e0c6e0c6e0c6e0c6e0c6e0c6e,0xc790c780c770c770c760c750c750c740c740c730c730c720c720c720c710c70,0xc860c850c840c830c820c810c800c7f0c7e0c7d0c7d0c7c0c7c0c7b0c7a0c79,0xc920c910c900c900c8f0c8f0c8e0c8d0c8c0c8b0c8a0c8a0c890c890c880c87,0xc9a0b4c0b4b0b4b0b4a0b4a0b4a0c990c980c970c960c950c940c940c930c93,0xca50ca50ca40ca40ca30ca20ca20ca10ca00ca00c9f0c9e0c9e0c9d0c9c0c9b,0xcb00cb00caf0caf0cae0cae0cad0cad0cac0cab0caa0caa0ca90ca80ca70ca6,0xcbb0cbb0cba0cb90cb90cb80cb80cb70cb60cb60cb50cb50cb40cb30cb20cb1,0xcc30cc20cc20cc20cc10cc10cc00cc00cc00cbf0cbe0cbd0cbd0cbd0cbc0cbc,0xcca0cca0cc90cc90cc80cc70cc70cc60cc60cc60cc60cc50cc50cc50cc40cc3,0xcd00cd00ccf0ccf0ccf0cce0cce0cce0ccd0ccd0ccd0ccc0ccc0ccb0cca0cca,0xcdc0cdb0cda0cda0cd90cd80cd70cd70cd60cd50cd50cd40cd40cd30cd20cd1,0xce70ce70ce60ce50ce40ce30ce20ce20ce10ce10ce00cdf0cde0cdd0cdd0cdc,0x100010000000002790279027802770ced02750cec0cec0ceb0cea0ce90ce8,0xb0f0b0e0b0e0b0d0b0c0b0c0b0b0b0a00070b090b0800050cef000300030cee,0x90709070906090609050b180b170b170b160b150b140b130b120b110b100b10,0xcf70cf60cf50cf40cf40cf30cf30cf30cf20cf20cf1090a090909090cf00cf0,0x24902490248024702470cfb0cfb0cfa0cf90cf90cf90cf805d405d405d405d4,0xd000cff0cff0cff0cfe0cfe0cfe0cfd0cfd0cfc0cfc024b024a024a024a0249,0xd0a0d0a0d090d080d080d070d060d050d040d040d030d020d020d020d010d01,0xd150d140d130d130d120d110d100d100d0f0d0f0d0e0d0d0d0d0d0c0d0c0d0b,0xd1f0d1e0d1d0d1d0d1c0d1c0d1b0d1a0d1a0d190d190d180d170d170d160d16,0xb4a0d27021a021a021902180d2602160d250d240d230d220d210d210d200d1f]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_768 : ∀ i : Fin 32, refOK localPhase6 refs6 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_800 : ∀ i : Fin 32, refOK localPhase6 refs6 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_832 : ∀ i : Fin 32, refOK localPhase6 refs6 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_864 : ∀ i : Fin 32, refOK localPhase6 refs6 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_896 : ∀ i : Fin 32, refOK localPhase6 refs6 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_928 : ∀ i : Fin 32, refOK localPhase6 refs6 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_960 : ∀ i : Fin 32, refOK localPhase6 refs6 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked6_992 : ∀ i : Fin 32, refOK localPhase6 refs6 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked6 (i : ℕ) (hi : i < 1024) : refOK localPhase6 refs6 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked6_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked6_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked6_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked6_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked6_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked6_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked6_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked6_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked6_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked6 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase6 localHeights6 i := by
  have ok := refChecked6 i hi
  have eq : localGrid.bin 7 1 localPhase6 i = packedBin (refAt refs6 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights6
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass6 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights6 i).1+(localHeights6 i).2) := by decide +kernel

def localPhase7 : Phase := ⟨219,74,160,32⟩
def refs7 : Array ℕ := #[0xd320d310d300d300d2f0d2e0d2e0d2d0d2c0d2c0d2b0d2a0d290aad0aac0d28,0xd400d3f0d3e0d3e0d3d0d3c0d3b0d3a0d390d380d370d360d350d340d330d32,0xd4a0d4a0d4a0d490d490d480d470d470d460d450d440d440d430d430d420d41,0xd500d500d500d500d500d500d4f0d4f0d4f0d4f0d4e0d4d0d4d0d4c0d4c0d4b,0x8d008d008d008d0d520d520d520d520d520d520d520d520d520d510d510d51,0x84d0d560d560d560d550d550d550d5404fe04fe04fe0d530d530d530304008d,0xd5f0d5e0d5d0d5d0d5c0d5c0d5b0d5a08470d590d5908490d580d580d570d57,0xd6d0d6c0d6b0d6a0d690d680d670d660d650d640d630d630d620d620d610d60,0xb50d740d740d730d720d720c440c430c430c420d710d710d700d6f0d6f0d6e,0xd7b0d7a0d7a0d790d780d780d770d760d760d750a500a5003310331033100b6,0xd860d850d850d840d830d820d810d810d800d800d7f0d7e0d7e0d7d0d7c0d7c,0xd920d910d910d900d8f0d8e0d8e0d8d0d8c0d8c0d8b0d8b0d8a0d890d880d87,0xd9d0d9c0d9c0d9b0d9a0d9a0d9a0d990d980d970d970d960d950d950d940d93,0xda10da10da10da10da10da00da00da00da00da00d9f0d9f0d9f0d9e0d9d0d9d,0xda50da50da40da40da40da40da30da30da30da30da30da30da20da20da20da1,0xdae0dad0dac0dac0dab0daa0da90da90da90da80da80da70da70da70da60da5,0xdb90db80db80db70db60db60db50db50db40db30db20db10db00db00daf0daf,0x10a010901080bf301070106010501050bf201030bf10bf001000bef0bee0dba,0x1180dbc03840dbb0382038103800380037f037e037d037d037c037c037b010b,0xdc80dc70dc60dc60dc50dc50dc40dc30dc30dc20dc10dc00dbf0dbf0dbe0dbd,0x14b0bfd0bfd0bfc0bfc0bfb0bfb0bfa0bfa0bf90bf90bf80bf80bf70bf70dc8,0xc050c040c040c030c030c020c010c010c010c000c000bff0bfe0bfe014c014c,0x9fd09fc09fc09fc09fb09fb09fb09fa09fa09fa09f909f809f809f709f70c05,0x3630a030a030a020a010a010a000a000a0009ff09ff09ff09fe09fe09fe09fd,0x36b036b036a0dc9036803680367036703670366036503650364036403640363,0xfc00fc00fb00fb00fa00fa00f900f900f800f700f700f600f600f500f5036b,0x9d80107010601060105010501040103010201020101010000ff00fe00fe00fd,0x9e10dcb09df09de09dd09dd056b09dc03aa03aa03a903a80dca09db09da09d9,0xdd80dd70dd60dd50dd40dd30dd20dd10dd00dd00dcf0dce0dcd0dcc09e309e3,0x1880de301860de20de20de10de10de00ddf0dde0ddd0ddc0ddc0ddb0dda0dd9,0xde80de80de80de70de60de60de50de50de5018c018c018c018a018a0de40de4,0xdec0dec0dec0dec0deb0dea0dea0dea0dea0de90de90de90de90de90de90de8,0xdf30df20df20df10df10df10df00def0def0dee0dee0dee0dee0ded0ded0ded,0xdfe0dfd0dfc0dfb0dfa0df90df90df80df70df70df60df60df50df40df40df3,0xe080e080e070e060e060e050e040e030e030e020e020e010e010e000dff0dfe,0xb9f0b9f0b9e0e100e10098b0e0f0e0f0e0e0e0d0e0d0e0c0e0c0e0b0e0a0e09,0xe180e170e160e1509830982098209820e140e130e120e1201c60e110e110ba0,0xe2108c70e200e1f0e1e0e1e0e1d0e1d0e1c0e1b058c0e1a058d0e19058e03f1,0xe2b0e2a0e290e280e270e260e250e2408c508c508c608c60e230e230e220e22,0xc720e330e320e320e310e310e300a850a850e2f0a870e2e0a890e2d0e2c0e2b,0xe350e350e350e350e350e350e350e340e340e340e340c700c710c720c720c72,0xe380e380e380e370e370e360e360e360e360e360e360e360e360e360e360e35,0xe410e400e3f0e3f0e3e0e3d0e3d0e3c0e3c0e3b0e3b0e3a0e3a0e3a0e390e38,0xe4e0e4d0e4c0e4b0e4a0e490e480e470e460e450e450e440e440e430e420e41,0xe5b0e5a0e590e590e580e570e560e550e540e530e520e520e510e510e500e4f,0xe63092b092a092a0929092909290e620e610e600e5f0e5e0e5d0e5d0e5c0e5c,0xe6e0e6e0e6d0e6d0e6c0e6b0e6b0e6a0e690e690e680e670e670e660e650e64,0xe790e790e780e780e770e770e760e760e750e740e730e730e720e710e700e6f,0xe840e840e830e820e820e810e810e800e7f0e7f0e7e0e7e0e7d0e7c0e7b0e7a,0xe8c0e8b0e8b0e8b0e8a0e8a0e890e890e890e880e870e860e860e860e850e85,0xe930e930e920e920e910e900e900e8f0e8f0e8f0e8f0e8e0e8e0e8e0e8d0e8c,0xe990e990e980e980e980e970e970e970e960e960e960e950e950e940e930e93,0xea30ea20ea10ea10ea00ea00e9f0e9f0e9e0e9d0e9d0e9c0e9c0e9b0e9a0e9a,0xce70ce70ce60ce50ce40ce30ce20ce20ce10ce10ce00ea60ea50ea40ea40ea3,0xb030b030b020b020b010279027802770ced02750cec0cec0ceb0cea0ce90ce8,0xeaf0eae0eae0ead0eac0eac0eab0eaa0ea90ea80ea70b070b060b050b050b04,0x5cb05cb05ca05ca05c90eb70eb60eb60eb50eb40eb30eb20eb10eb009010901,0x2400ebe0ebd0ebc0ebc0ebb0ebb0ebb0eba0eba0eb905ce05cd05cd0eb80eb8,0xec40ec40ec30ec20ec20ec20ec20ec10ec00ec00ec00ebf0241024102410241,0xecb0eca0eca0eca0ec90ec90ec90ec80ec80ec70ec70ec60ec50ec50ec50ec4,0xed50ed50ed40ed30ed30ed20ed10ed00ecf0ecf0ece0ecd0ecd0ecd0ecc0ecc,0xee00edf0ede0ede0edd0edc0edb0edb0eda0eda0ed90ed80ed80ed70ed70ed6,0xeeb0eea0ee90ee90ee80ee70ee60ee50ee50ee40ee40ee30ee20ee20ee10ee1,0xd280d280ef50ef50ef40ef30ef20ef10ef00eef0c930eee0eed0eed0eec0eeb]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_768 : ∀ i : Fin 32, refOK localPhase7 refs7 (768+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_800 : ∀ i : Fin 32, refOK localPhase7 refs7 (800+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_832 : ∀ i : Fin 32, refOK localPhase7 refs7 (832+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_864 : ∀ i : Fin 32, refOK localPhase7 refs7 (864+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_896 : ∀ i : Fin 32, refOK localPhase7 refs7 (896+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_928 : ∀ i : Fin 32, refOK localPhase7 refs7 (928+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_960 : ∀ i : Fin 32, refOK localPhase7 refs7 (960+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked7_992 : ∀ i : Fin 32, refOK localPhase7 refs7 (992+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked7 (i : ℕ) (hi : i < 1024) : refOK localPhase7 refs7 i := by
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
  by_cases h736 : i < 768
  · have hh := refChecked7_736 ⟨i-736,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h768 : i < 800
  · have hh := refChecked7_768 ⟨i-768,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h800 : i < 832
  · have hh := refChecked7_800 ⟨i-800,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h832 : i < 864
  · have hh := refChecked7_832 ⟨i-832,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h864 : i < 896
  · have hh := refChecked7_864 ⟨i-864,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h896 : i < 928
  · have hh := refChecked7_896 ⟨i-896,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h928 : i < 960
  · have hh := refChecked7_928 ⟨i-928,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h960 : i < 992
  · have hh := refChecked7_960 ⟨i-960,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked7_992 ⟨i-992,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked7 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (470/1000) (500/1000) localPhase7 localHeights7 i := by
  have ok := refChecked7 i hi
  have eq : localGrid.bin 7 1 localPhase7 i = packedBin (refAt refs7 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights7
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass7 : 244989 ≤ ∑ i ∈ range localGrid.count, ((localHeights7 i).1+(localHeights7 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro F hF hd hc c0 c1 c2 c3 c4 c5 φ hφ hphase γ hγ hlow
  have hcenter : EHP.IsCentered F := by simpa [EHP.IsCentered,hd] using hc
  have htop : F.coeff 7 = 1 := by simpa [hd] using hF.coeff_natDegree
  have hcap : ∀ j, 1 < j → j ≤ 7 → ‖F.coeff j‖ ≤ (localCaps j:ℝ) := by
    intro j hj hj'
    interval_cases j
    · norm_num [localCaps] <;> linarith only [c0]
    · norm_num [localCaps] <;> linarith only [c1]
    · norm_num [localCaps] <;> linarith only [c2]
    · norm_num [localCaps] <;> linarith only [c3]
    · simp [localCaps,hc]
    · simp [localCaps,htop]
  have hlin : ((470/1000:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((500/1000:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((64:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((64:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((32:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((0:ℝ)*(Real.pi/1024)) ((32:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL1
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
        244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((32:ℝ)*(Real.pi/1024)) ((64:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((96:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((96:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((96:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((128:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((96:ℝ)*(Real.pi/1024)) ((128:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        by_cases hcut3 : γ ≤ ((160:ℝ)*(Real.pi/1024))
        · have hL3 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((160:ℝ)*(Real.pi/1024)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
            244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((160:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
            244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
