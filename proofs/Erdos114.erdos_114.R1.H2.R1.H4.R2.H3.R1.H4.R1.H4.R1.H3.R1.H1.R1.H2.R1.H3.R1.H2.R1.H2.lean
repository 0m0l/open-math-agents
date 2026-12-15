import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
  | 0 => #[0x3f1e00,0x401e00,0xe000e401e01,0x1a0019401e02,0x240024401e03,0x370036411e04,0x3f003e411e05,0x4d004c421e06,0x550053421e07,0x5d005a421e08,0x62005f431f08,0x690066431f09,0x71006d431f0a,0x750071441f0a,0x7c0078441f0b,0x870082451f0c,0x8e0088451f0d,0x91008c461f0d,0x980092461f0e,0xa00098461f0f,0xa3009b471f0f,0xaa00a1471f10,0xac00a4481f10,0xb400aa481f11,0xbd00b2491f12,0xc400b8491f13,0xc700ba4a1f13,0xce00c04a1f14,0xd000c24b1f14,0xd700c84b1f15,0xd900ca4c1f15,0xe100d04c1f16,0xea00d74d1f17,0xf300de4e1f18,0xfc00e54f1f19,0x10500ec501f1a,0x10e00f3511f1b,0x11700f9521f1c,0x12000ff531f1d,0x1290105541f1e,0x12a0106551f1e,0x132010a551f1f,0x1300108551e1f,0x1320109561e1f,0x1290104551e1e,0x1270102541e1e,0x12000fe541e1d,0x11f00fd531e1d,0x11700f8531e1c,0x11600f7521e1c,0x10e00f2521e1b,0x10600ec511e1a,0xfd00e5501e19,0xfb00e34f1e19,0xf400de4f1e18,0xeb00d74e1e17,0xe300d24e1e16,0xe200d04d1e16,0xda00cb4d1e15,0xd800c94c1e15,0xd100c34c1e14,0xcf00c14b1e14,0xc800bb4b1e13,0xbf00b34a1e12]
  | 1 => #[0xb500ab491e11,0xac00a3481e10,0xa5009d481e0f,0xa2009a471e0f,0x9b0094471e0e,0x94008e471e0d,0x91008b461e0d,0x890084461e0c,0x860081451d0c,0x7e007a451d0b,0x770074451d0a,0x740070441d0a,0x6c0069441d09,0x61005e431d08,0x590058431d07,0x4d004b421d06,0x450044421d05,0x360036411d04,0x2e002e411d03,0x270027411d02,0x1a0019401d02,0xe000e401d01,0x401d00,0x3f1d00,0x3f1d01,0x3e1d02,0x3e1d03,0x3e1d04,0x1600153e1d05,0x700053d1d05,0x11000f3d1d06,0x2700253d1d07,0x3500323d1c08,0x41003e3d1c09,0x4c00493d1c0a,0x5700533d1c0b,0x61005c3d1c0c,0x6a00653d1c0d,0x74006d3d1c0e,0x7d00753d1c0f,0x86007d3d1c10,0x8e00853d1c11,0x9300893e1c11,0x9b00903e1c12,0xa400973e1c13,0xac009e3e1c14,0xb000a23f1c14,0xb800a93f1c15,0xc000af3f1c16,0xcb00b9401c17,0xca00b7401b17,0xd400bf411b18,0xdc00c5411b19,0xde00c7421b19,0xe500cc421b1a,0xe700ce431b1a,0xef00d3431b1b,0xf100d5441b1b,0xf900da441b1c,0xfb00dc451b1c,0x10200e1451b1d,0x10400e2461b1d,0x10600e4471b1d,0x10d00e9471b1e]
  | 2 => #[0x10d00e7481a1e,0x11700ed491a1f,0x11800ee4a1a1f,0x11a00ef4b1a1f,0x11b00f14c1a1f,0x11d00f24d1a1f,0x11f00f34e1a1f,0x11d00f04e191f,0x11600ec4e191e,0x11700ee4f191e,0x11000ea4f191d,0x10900e64f191c,0x10200e24f191b,0xfa00db4f181a,0xf300d74f1819,0xec00d24f1818,0xe300cc4e1817,0xdd00c84e1816,0xd600c34e1815,0xd400c14d1815,0xcd00bc4d1814,0xc700b74d1813,0xc300b44c1713,0xbd00af4c1712,0xb400a74b1711,0xae00a24b1710,0xab00a04a1710,0xa5009b4a170f,0x9e00964a170e,0x9b009349170e,0x95008e49170d,0x8b008548170c,0x85008048170b,0x82007d47170b,0x7b007747170a,0x71006d461609,0x660063451608,0x60005e451607,0x550053441606,0x4f004e441605,0x490048431605,0x430042431604,0x360035421603,0x260026411602,0x200020411601,0x401600,0x3f1600,0x3f1500,0x3e1500,0x3e1501,0x3d1502,0x3c1503,0x3c1504,0x3b1505,0x3a1506,0x391507,0x391508,0x381509,0x381409,0x37140a,0x36140b,0x36140c,0x35140d,0x1e001735140e]
  | 3 => #[0x26001f34140f,0x3b0032341410,0x410037331411,0x4d0042331312,0x530046321313,0x600051321314,0x6c005c321315,0x71005f311316,0x7c0069311317,0x84006e311218,0x8e0076311219,0x98007d31121a,0xa2008431121b,0xab008b31121c,0xaf008f32121c,0xb5009032111d,0xb9009433111d,0xc2009933111e,0xc5009c34111e,0xce00a134111f,0xd100a435111f,0xce009f35101f,0xd100a236101f,0xd400a437101f,0xd800a738101f,0xdb00a939101f,0xd800a4390f1f,0xdb00a63a0f1f,0xd700a53b0f1e,0xda00a73c0f1e,0xd600a63d0f1d,0xd600a33e0e1d,0xd200a23f0e1c,0xcf00a1400e1b,0xc8009e400e1a,0xca00a0410e1a,0xc3009d410e19,0xc30099420d19,0xbc0097420d18,0xb60093420d17,0xb80095430d17,0xb20092430d16,0xab008f430d15,0xa30087430c14,0xa50089440c14,0x9f0086440c13,0x990082440c12,0x93007f440c11,0x8d007b440c10,0x860077440c0f,0x800072440c0e,0x79006c440b0d,0x730068440b0c,0x6d0063440b0b,0x63005b430b0a,0x5c0056430b09,0x560051430b08,0x51004c430b07,0x50004b430a07,0x440041420a06,0x3e003c420a05,0x380037420a04,0x2a0029410a03,0x240024410a02]
  | 4 => #[0xc000c400a01,0x400a00,0x3f0a00,0x3f0900,0x3e0901,0x3e0902,0x3d0902,0x3d0903,0x3c0904,0x3b0905,0x3b0906,0x3a0806,0x3a0807,0x390808,0x380809,0x38080a,0x37080a,0x37080b,0x36080c,0x35080d,0x34070e,0x34070f,0x33070f,0x330710,0x320710,0x320711,0x310712,0x310713,0x300713,0x300614,0x2f0614,0x2f0615,0x2e0616,0x2e0617,0x2d0617,0x1100032d0618,0x2c0618,0x2c0518,0x2c0519,0x2b051a,0x500002a051b,0x2b000d2a051c,0x2a041c,0x29041c,0x5000029041d,0x15000328041e,0x28031f,0x28021f,0x29021f,0x29021e,0x2a021e,0x2a011e,0x2b011e,0x2b011d,0x2c011d,0x2d011d,0x2d011c,0x2e001c,0x2e001b,0x2f001b,0x2f001a,0x30001a,0x310019,0x320018]
  | 5 => #[0x330018,0x330017,0x340016,0x350015,0x360014,0x370013,0x370012,0x380012,0x380011,0x390010,0x39000f,0x3a000f,0x3a000e,0x3b000d,0x3b000c,0x3c000c,0x3c000b,0x3c000a,0x3d000a,0x3d0009,0x3d0108,0x3e0107,0x3e0106,0x3e0105,0x3e0104,0x3f0104,0x3f0103,0x3f0102,0x3f0202,0x3f0201,0x3f0200,0x3f0203,0x3f0303,0x3f0304,0xc00083f0305,0x1900133f0306,0x3e0307,0x18000f3e0308,0x2300173e0309,0x2c001d3e030a,0x2200173d040a,0x2d001f3d040b,0x28001a3c040c,0x3300213c040d,0x3c00273c040e,0x3a00243b040f,0x4300293b0410,0x3900213a0410,0x4200273a0411,0x400028390511,0x4a002e390512,0x4a002d380513,0x530032380514,0x4b002c370514,0x540031370515,0x560031360516,0x5f003a350617,0x580034340617,0x61003a340618,0x5a0035330618,0x64003a330619,0x67003a32061a,0x60003531061a,0x71004431071b]
  | 6 => #[0x6b004030071b,0x75004530071c,0x6f00412f071c,0x7300422e071d,0x6d003d2d071d,0x7500472d081d,0x7900482c081e,0x7300442b081e,0x7d00492b081f,0x7800452a081f,0x7a004a29091f,0x74004628091f,0x7b004e280a1f,0x700047280a1e,0x64003f280a1d,0x6b0044290a1d,0x650043290b1c,0x6c00492a0b1c,0x5f00402a0b1b,0x6600462b0b1b,0x5a003c2b0b1a,0x4b00312b0b19,0x5a003f2c0c19,0x4c00342c0c18,0x54003c2d0c18,0x4500302d0c17,0x3f002b2e0c16,0x2b001a2e0c15,0x3800262f0c15,0x2200142f0c14,0x320022300c14,0x210014300d13,0x17000c310d12,0x20000320d11,0x320d10,0x330d0f,0x340d0e,0x340e0e,0x350e0d,0x350e0c,0x360e0c,0x360e0b,0x370e0a,0x380e09,0x390e08,0x390e07,0x3a0e06,0x3a0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0x401000,0xd000d401001,0x250025411002,0x2c002b411003,0x3b003a421004,0x41003f421005,0x4d004b431006,0x540051431007]
  | 7 => #[0x5a0056431008,0x660061441109,0x6c006744110a,0x73006c44110b,0x7d007545110c,0x83007a45110d,0x8a007f45110e,0x90008445110f,0x970089451110,0x98008b451210,0x9f0090451211,0xa60095451212,0xac009a451213,0xb3009f451214,0xba00a3451215,0xc100a8451216,0xc500aa441217,0xc700ad441317,0xce00b2441318,0xd500b6441319,0xd300b4431319,0xda00b843131a,0xdf00bb42131b,0xe600bf42131c,0xe600c141141c,0xee00c541141d,0xec00c340141d,0xe900c13f141d,0xf000c53f141e,0xed00c33e141e,0xea00c03d141e,0xf200c53d141f,0xf100c63c151f,0xee00c43b151f,0xec00c13a151f,0xe900bf39151f,0xe500bc38151f,0xe500be37161f,0xdc00b837161e,0xd900b536161e,0xd600b335161e,0xcd00ad35161d,0xca00aa34161d,0xc100a334161c,0xb6009c33171b,0xad009533171a,0xa3008e331719,0x9a0086331718,0x90007e331717,0x860075331716,0x7b006c331715,0x7d006e331815,0x720065331814,0x6c0060341813,0x600056341812,0x53004a341811,0x44003c341810,0x4e0045351810,0x3e003735180f,0x2b002535180e,0x24001e36180d,0x1c001737180c,0x15000e37190b,0x10000b38190a]
  | 8 => #[0xa0007381909,0x40003391908,0x391907,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1902,0x3e1901,0x3f1900,0x3f1a00,0x401a00,0x200020411a01,0x260026411a02,0x300030421a02,0x360036421a03,0x3d003c421a04,0x440043431a04,0x4a0049431a05,0x560055441a06,0x620060451a07,0x680066451a08,0x6c006a461a08,0x73006f461a09,0x7d0079471a0a,0x870082481a0b,0x8d0088481a0c,0x8e0088481b0c,0x980091491b0d,0xa1009a4a1b0e,0xa8009f4a1b0f,0xaa00a24b1b0f,0xb100a74b1b10,0xb800ad4b1b11,0xba00af4c1b11,0xc100b44c1b12,0xca00bc4d1b13,0xd100c14d1b14,0xd300c34e1b14,0xd900c84e1b15,0xe200cf4f1b16,0xe900d44f1b17,0xf000d94f1b18,0xf300dc501c18,0xfa00e1501c19,0x10100e6501c1a,0x10800eb501c1b,0x11100f1511c1c,0x11800f5511c1d,0x11700f4501c1d,0x11e00f8501c1e,0x12500fc501c1f,0x12400fb4f1c1f,0x12500fd4f1d1f,0x12400fc4e1d1f,0x12200fb4d1d1f,0x12100fa4c1d1f,0x11f00f84b1d1f,0x11700f44b1d1e,0x11600f24a1d1e,0x11400f1491d1e,0x10c00ec491d1d]
  | 9 => #[0x10b00ea481d1d,0x10900e9471d1d,0x10100e4471d1c,0xff00e2461d1c,0xf800dd461d1b,0xf600db451d1b,0xee00d6451d1a,0xee00d6441e1a,0xe600d0441e19,0xe400ce431e19,0xdc00c8431e18,0xda00c6421e18,0xd200c0421e17,0xca00ba421e16,0xc800b8411e16,0xc000b2411e15,0xb600a9401e14,0xae00a2401e13,0xa200973f1e12,0x9900903f1e11,0x9100893f1e10,0x84007c3e1e0f,0x7b00753e1e0e,0x72006c3e1e0d,0x6900643e1e0c,0x60005c3e1e0b,0x5600523e1e0a,0x4c00493e1e09,0x41003f3e1e08,0x3600343e1e07,0x2800273e1e06,0x1700163e1e05,0x200013e1e04,0x3e1e03,0x3e1e02,0x3f1e01,0x61005f431e08,0x690066431e09,0x70006d431e0a,0x740071441e0a,0x7c0077441e0b,0x860081451e0c,0x8e0088451e0d,0x980091461e0e,0x9f0097461e0f,0xa900a0471e10,0xb300a9481e11,0xbc00b1491e12,0xc400b7491e13,0xc600b94a1e13,0xcd00bf4a1e14,0xd600c74b1e15,0xdf00ce4c1e16,0xe900d64d1e17,0xf200dd4e1e18,0x10400ea501e1a,0x10d00f0511e1b,0x1270101551d1e,0x12f0105551d1f,0x1300106561d1f,0x1260100541d1e,0x11f00fb541d1d,0x11d00fa531d1d,0x11600f6531d1c]
  | 10 => #[0x11400f4521d1c,0x10d00f0521d1b,0x10400ea511d1a,0xfb00e3501d19,0xfa00e24f1d19,0xf200dd4f1d18,0xe900d64e1d17,0xe200d04e1d16,0xe000cf4d1d16,0xd900c94d1d15,0xd600c64c1c15,0xcf00c04c1c14,0xcd00be4b1c14,0xc600b94b1c13,0xbd00b14a1c12,0xb400a9491c11,0xaa00a1481c10,0xa3009b481c0f,0xa00098471c0f,0x990092471c0e,0x92008c471c0d,0x8f0089461c0d,0x880083461c0c,0x850080451c0c,0x7e0079451c0b,0x770073451c0a,0x73006f441c0a,0x6c0069441c09,0x60005e431c08,0x590057431c07,0x4c004b421c06,0x450044421c05,0x360035411c04,0x2e002e411c03,0x270026411b02,0x190019401b02,0xe000e401b01,0x401b00,0x3f1b00,0x3f1b01,0x3e1b02,0x3e1b03,0x3e1b04,0x1400133e1b05,0x3d1b05,0xe000c3d1b06,0x2500233d1b07,0x3400323d1b08,0x40003d3d1b09,0x4c00483d1b0a,0x5600523d1b0b,0x60005b3d1b0c,0x6900643d1b0d,0x6900633d1a0d,0x72006b3d1a0e,0x7b00733d1a0f,0x83007b3d1a10,0x8c00823d1a11,0x9100873e1a11,0x99008e3e1a12,0xa100953e1a13,0xa9009b3e1a14,0xad009f3f1a14,0xb500a53f1a15]
  | 11 => #[0xbd00ac3f1a16,0xc900b5401a17,0xd100bb411918,0xd900c0411919,0xdb00c2421919,0xe200c842191a,0xe400c943191a,0xec00cf43191b,0xee00d044191b,0xf500d544191c,0xf700d745191c,0xff00db45191d,0x10100dd46191d,0x10200de47191d,0x10a00e347191e,0x10a00e148181e,0x11300e649181f,0x11400e84a181f,0x11600e94b181f,0x11800ea4c181f,0x11900eb4d181f,0x11700e84d171f,0x11900e94e171f,0x11200e64e171e,0x11400e74f171e,0x10d00e34f171d,0x10600e04f171c,0x10400dd4f161c,0xfd00d94f161b,0xf700d54f161a,0xf000d14f1619,0xe900cd4f1618,0xe100c84e1617,0xda00c34e1616,0xd400bf4e1615,0xd000bb4d1515,0xca00b74d1514,0xc300b24d1513,0xc100b04c1513,0xbb00ab4c1512,0xb200a44b1511,0xac00a04b1510,0xa9009d4a1510,0xa300984a150f,0x9d00934a150e,0x9a009149150e,0x93008a49140d,0x89008248140c,0x83007d48140b,0x80007a47140b,0x7a007547140a,0x70006c461409,0x660062451408,0x5f005d451407,0x540052441406,0x4e004d441405,0x490047431405,0x420041431304,0x350035421303,0x260025411302,0x200020411301,0x401300,0x3f1300,0x3e1300]
  | 12 => #[0x3e1301,0x3d1302,0x3c1303,0x3c1204,0x3b1205,0x3a1206,0x391207,0x391208,0x381209,0x37120a,0x36120b,0x36120c,0x35110d,0xa000535110e,0x17001034110f,0x310027341110,0x37002c331111,0x48003b331112,0x4d003f321113,0x570047321014,0x640052321015,0x690055311016,0x74005e311017,0x7e0066311018,0x89006e311019,0x85006a310f19,0x8f0071310f1a,0x980078310f1b,0xa2007e310f1c,0xa60082320f1c,0xaf0087320f1d,0xab0082320e1d,0xaf0085330e1d,0xb7008a330e1e,0xbb008d340e1e,0xc30091340e1f,0xc70094350e1f,0xc60091360d1f,0xca0093370d1f,0xcd0095380d1f,0xd10098390d1f,0xd4009a3a0d1f,0xd000933a0c1f,0xcc00923b0c1e,0xd000943c0c1e,0xcc00943d0c1d,0xcf00963e0c1d,0xc8008f3f0b1c,0xc5008f400b1b,0xbf008d400b1a,0xc1008e410b1a,0xbb008c410b19,0xba0086420a19,0xb40084420a18,0xae0082420a17,0xb00084430a17,0xaa0082430a16,0xa40080430a15,0x9e007d430a14,0xa1007f440a14,0x980077440913,0x920074440912,0x8d0072440911,0x87006f440910]
  | 13 => #[0x81006c44090f,0x7b006944090e,0x74006244080d,0x6e005f44080c,0x69005c44080b,0x5f005443080a,0x590051430809,0x53004d430808,0x4e0049430807,0x4d0047430707,0x42003d420706,0x3c0039420705,0x370035420704,0x290027410703,0x230023410702,0xb000b400701,0x400700,0x3f0700,0x3f0600,0x3e0601,0x3e0602,0x3d0602,0x3d0603,0x3c0604,0x3b0605,0x3b0606,0x3a0506,0x3a0507,0x390508,0x380509,0x38050a,0x37050a,0x37050b,0x36050c,0x35040d,0x34040e,0x34040f,0x33040f,0x330410,0x320410,0x320411,0x310412,0x310313,0x300313,0x300314,0x2f0314,0x2f0315,0x2e0316,0x2e0317,0x2d0317,0x2d0318,0x2c0318,0x2c0218,0x2c0219,0x2b021a,0x2a021b,0x2a021c,0x2a011c,0x29011c,0x29011d,0x28011e,0x28001e,0x28001f,0x29001f]
  | 14 => #[0x29001e,0x2a001e,0x2b001e,0x2b001d,0x2c001d,0x2d001d,0x2d001c,0x370112,0x380112,0x380111,0x390110,0x39010f,0x3a010f,0x3a010e,0x3b010d,0x3b020c,0xf00043c020c,0x3c020b,0x3c020a,0xb00033d020a,0x3d0209,0x3d0208,0x3e0207,0x3e0206,0x3e0306,0x3e0305,0x3e0304,0x3f0302,0x3f0301,0x3f0300,0x3f0401,0x3f0402,0x3f0403,0x3f0404,0x11000d3f0405,0x1d00183f0406,0xe00083e0407,0x14000f3e0507,0x22001b3e0508,0x2c00233e0509,0x35002a3e050a,0x27001d3d050a,0x3200253d050b,0x2f00213c050c,0x3900283c050d,0x4600353c060e,0x4600333b060f,0x4f00383b0610,0x4600313a0610,0x4f00373a0611,0x460030390611,0x500036390612,0x510035380613,0x5f0042380714,0x58003c370714,0x610042370715,0x630042360716,0x660042350717,0x5f003d340717,0x690043340718,0x62003e330718,0x6b0043330719,0x72004b330819,0x75004c32081a]
  | 15 => #[0x6f004731081a,0x78004d31081b,0x73004930081b,0x7c004e30081c,0x76004a2f081c,0x8100532e091d,0x7c004f2d091d,0x8000512c091e,0x7b004c2b091e,0x8b005a2b0a1f,0x8600572a0a1f,0x810052290a1f,0x820056280b1f,0x77004e280b1e,0x7d0056280c1e,0x71004d280c1d,0x770052290c1d,0x6b004a290c1c,0x72004f2a0c1c,0x6500462a0c1b,0x7100522b0d1b,0x6500492b0d1a,0x58003e2b0d19,0x5f00452c0d19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17,0x4500312e0d16,0x3900282e0e15,0x4400322f0e15,0x3100222f0e14,0x3d002d300e14,0x29001c300e13,0x200015310e12,0x15000c320e11,0x320e10,0x330e0f,0x330f0f,0x340f0e,0x350f0d,0x350f0c,0x360f0c,0x360f0b,0x370f0a,0x380f09,0x390f08,0x391007,0x3a1006,0x3b1005,0x3c1004,0x3c1003,0x3d1002,0x3e1001,0x3e1000,0x3f1000,0x3f1100,0x401100,0xd000d401101,0x250025411102,0x2c002b411103,0x3b003a421104,0x410040421105,0x4e004c431106,0x540051431107]
  | 16 => #[0x550052431207,0x5b0058431208,0x660062441209,0x6d006844120a,0x74006d44120b,0x7e007645120c,0x84007c45120d,0x8b008145120e,0x91008645120f,0x99008d451310,0xa00092451311,0xa70097451312,0xae009c451313,0xb400a1451314,0xbb00a6451315,0xc200ab451316,0xc900b0441417,0xd000b4441418,0xd700b9441419,0xd500b7431419,0xdc00bc43141a,0xe100be42141b,0xe800c242141c,0xe800c441151c,0xf000c841151d,0xee00c740151d,0xeb00c53f151d,0xf200c93f151e,0xef00c63e151e,0xed00c43d151e,0xf400c83d151f,0xf400ca3c161f,0xf100c83b161f,0xee00c53a161f,0xeb00c339161f,0xe800c038161f,0xdc00b936171e,0xd800b635171e,0xd000b035171d,0xcc00ad34171d,0xc300a634171c,0xaf009833181a,0xa60090331819,0x9c0088331818,0x920080331817,0x870077331816,0x55004c341911,0x46003e341910,0x4f0047351910,0x40003935190f,0x2e002835190e,0x26002136190d,0x1f001a37190c,0x3b1a05,0x3c1a04,0x3c1a03,0x3d1a03,0x3d1a02,0x3e1a01,0x620060451b07,0x690066451b08,0x6d006a461b08,0x730070461b09,0x7e007a471b0a]
  | 17 => #[0x870083481b0b,0xe300d14f1c16,0xea00d64f1c17,0xf100db4f1c18,0xec00d4441d1a,0xe500ce441d19,0xe300cc431d19,0xdb00c7431d18,0xd900c5421d18,0xd100bf421d17,0xc900b9421d16,0xc700b6411d16,0xbf00b0411d15,0xb500a7401d14,0xad00a1401d13,0xc500b84a1d13,0xcc00be4a1d14,0xce00c04b1d14,0xd500c54b1d15,0xd700c74c1d15,0xde00cd4c1d16,0xe800d44d1d17,0xf100db4e1d18,0x10300e8501d1a,0x10b00ee511d1b,0x12d0102551c1f,0x12600fe551c1e,0x12400fd541c1e,0x11d00f9541c1d,0x11c00f8531c1d,0x11500f3531c1c,0x11300f2521c1c,0x10c00ee521c1b,0x10300e8511c1a,0xf800e04f1c19,0xe800d44e1c17,0xe100cf4e1c16,0xde00cb4d1b16,0xd700c64d1b15,0xd500c44c1b15,0xce00bf4c1b14,0xcc00bd4b1b14,0xc500b84b1b13,0xbc00b04a1b12,0xb300a8491b11,0xa900a0481b10,0xa2009a481b0f,0xa00097471b0f,0x990091471b0e,0x92008b471b0d,0x8f0088461b0d,0x880082461b0c,0x84007f451b0c,0x7d0079451b0b,0x760072451b0a,0x73006f441b0a,0x6b0068441b09,0x60005d431b08,0x590057431b07,0x4c004a421a06,0x440043421a05,0x360035411a04,0x2e002d411a03,0x190019401a02]
  | 18 => #[0xe000e401a01,0x3f1a01,0x3e1a02,0x3e1a03,0x3e1a04,0x1300123e1a05,0x3d1905,0x900083d1906,0x2300213d1907,0x3200303d1908,0x3f003c3d1909,0x4a00463d190a,0x5400503d190b,0x5e00593d190c,0x6800613d190d,0x71006a3d190e,0x7a00723d190f,0x8200793d1910,0x8b00813d1911,0x9000853e1911,0x97008b3e1812,0x9f00913e1813,0xa700983e1814,0xab009c3f1814,0xb300a23f1815,0xba00a83f1816,0xc600b1401817,0xd000b9411818,0xd700be411819,0xd900c0421819,0xe100c542181a,0xe100c443171a,0xe900c943171b,0xeb00cb44171b,0xf200cf44171c,0xf400d145171c,0xfb00d545171d,0xfd00d746171d,0xff00d847171d,0x10600dc47171e,0x10800de48171e,0x10600da48161e,0x10f00df49161f,0x11000e04a161f,0x11200e14b161f,0x11400e34c161f,0x11500e44d161f,0x11300e04d151f,0x11500e14e151f,0x10e00de4e151e,0x11000df4f151e,0x10900dc4f151d,0x10200d94f151c,0x10000d54f141c,0xfa00d24f141b,0xf300cf4f141a,0xed00cb4f1419,0xe600c84f1418,0xde00c24e1417,0xdc00c04e1317,0xd600bc4e1316,0xd000b84e1315,0xcd00b64d1315,0xc700b24d1314]
  | 19 => #[0xc100ae4d1313,0xbf00ac4c1313,0xb800a84c1312,0xb000a14b1311,0xaa009d4b1310,0xa600984a1210,0xa000944a120f,0x9a008f4a120e,0x97008d49120e,0x91008849120d,0x88008048120c,0x82007b48120b,0x7e007847120b,0x78007347120a,0x6f006a461209,0x640061451208,0x5e005c451207,0x5e005b451107,0x530051441106,0x4d004c441105,0x480046431105,0x420041431104,0x350034421103,0x200020411101,0x350f0e,0x340f0f,0x340e0f,0x240019340e10,0x2a001f330e11,0x3d002f330e12,0x420033320e13,0x50003f320e14,0x5d004a320e15,0x5e0048310d16,0x690051310d17,0x740059310d18,0x7e0061310d19,0x880068310d1a,0x91006e310d1b,0x8d0068310c1b,0x96006e310c1c,0x9b0072320c1c,0xa30077320c1d,0xa7007a330c1d,0xb0007e330c1e,0xab0078330b1e,0xaf007a340b1e,0xb7007e340b1f,0xba0080350b1f,0xbe0083360b1f,0xb9007b360a1f,0xbd007d370a1f,0xc0007f380a1f,0xc40081390a1f,0xc700833a0a1f,0xbf007a3b091e,0xc3007c3c091e,0xc0007c3d091d,0xc3007e3e091d,0xbc00743f081c,0xb9007440081b,0xb3007340081a,0xb6007441081a,0xb00073410819]
  | 20 => #[0xae006a420719,0xa80069420718,0xa30068420717,0xa50069430717,0xa00069430716,0x9a0068430715,0x950067430714,0x980068440714,0x8f005d440613,0x8a005c440612,0x84005c440611,0x7f005b440610,0x7a005a44060f,0x75005944060e,0x6d004e44050d,0x68004e44050c,0x63004d44050b,0x59004843050a,0x540046430509,0x4f0044430508,0x4a0042430507,0x49003d430407,0x3e0036420406,0x390034420405,0x350031420404,0x270025410403,0x220021410402,0xa000a400401,0x400300,0x3e0301,0x3e0302,0x3d0302,0x3d0303,0x3c0304,0x3b0305,0x3b0306,0x3a0206,0x3a0207,0x390208,0x380209,0x38020a,0x37020a,0x37020b,0x36020c,0x35010d,0x34010e,0x34010f,0x33010f,0x330110,0x320110,0x320111,0x310112,0x310013,0x300013,0x300014,0x2f0014,0x2f0015,0x2e0016,0x2e0017,0x2d0017,0x2d0018,0x2c0018,0x2c0019,0x2b001a]
  | 21 => #[0x2a001b,0x2a001c,0x29001c,0x29001d,0x2e021c,0x2e021b,0x2f021b,0x2f021a,0x30021a,0x310219,0x320218,0x28000b320318,0x350012330318,0x27000b330317,0x27000c340316,0x27000c350315,0x28000e360314,0x29000f370313,0x2a0013370412,0x37001d380412,0x2b0015380411,0x2c0017390410,0x1d000d39040f,0x2e001a3a040f,0x2100113a040e,0x2400153b040d,0x1e00123b050c,0x2200173c050b,0x1000083c050a,0x1a00123d0509,0x3d0508,0x3e0506,0x3e0606,0x3e0605,0x3e0604,0x3f0604,0x3f0603,0x3f0602,0x3f0601,0x3f0701,0x3f0702,0x3f0703,0x500033f0704,0x1900163f0705,0x2400203f0706,0x1b00173e0707,0x1e001a3e0807,0x2a00253e0808,0x34002d3e0809,0x3d00353e080a,0x32002a3d080a,0x3c00323d080b,0x3b00303c080c,0x4400383c080d,0x5000433c090e,0x5100423b090f,0x5a00493b0910,0x5200423a0910,0x5c00483a0911,0x540042390911,0x5d0048390912,0x600049380913,0x6c0054380a14,0x66004e370a14]
  | 22 => #[0x6f0055370a15,0x720056360a16,0x750057350a17,0x6f0052340a17,0x790058340a18,0x730053330a18,0x7c0059330a19,0x81005f330b19,0x850061320b1a,0x7f005c310b1a,0x890062310b1b,0x84005e300b1b,0x8d0064300b1c,0x8800602f0b1c,0x9100682e0c1d,0x8d00642d0c1d,0x9100672c0c1e,0x8d00632b0c1e,0x9600692b0c1f,0x97006c2a0d1f,0x920068290d1f,0x8d0064280d1f,0x92006a280e1f,0x870062280e1e,0x7c005a280e1d,0x81005f290e1d,0x860064290f1d,0x7b005c290f1c,0x8000612a0f1c,0x7400582a0f1b,0x7a005d2b0f1b,0x6e00542b0f1a,0x62004a2b0f19,0x6c00552c1019,0x5f004a2c1018,0x6600502d1018,0x5900452d1017,0x5300412e1016,0x4300332e1015,0x4c003c2f1015,0x3c002d2f1014,0x460037301014,0x39002c301113,0x310026311112,0x2a001f321111,0x321110,0x33110f,0x34110e,0x35120c,0xd000d401301,0x2c002c411303,0x3c003b421304,0x430041421405,0x4f004d431406,0x560053431407,0x5d0059431408,0x680064441409,0x6e006a44140a,0x75006f44140b,0x7f007945140c,0x86007e45140d,0x8e008545150e,0x95008b45150f,0x9c0090451510]
  | 23 => #[0xa20096451511,0xa9009b451512,0xb000a0451513,0xb700a6451514,0xbe00ab451515,0xc000ad451615,0xc700b2451616,0xcc00b5441617,0xd300ba441618,0xda00bf441619,0xd800bd431619,0xdf00c243161a,0xe500c542161b,0xec00c942161c,0xec00cb41171c,0xf400cf41171d,0xf200ce40171d,0xef00cb3f171d,0xf700d03f171e,0xf400cd3e171e,0xf100cb3d171e,0xf900d03d171f,0xf600cd3c171f,0xf800d13c181f,0xf500ce3b181f,0xf200cc3a181f,0xef00c939181f,0xec00c738181f,0xe900c437181f,0xe100bf37181e,0xde00bc36181e,0xe000bf36191e,0xdd00bc35191e,0xd400b635191d,0xd000b334191d,0xc700ac34191c,0xba00a233191b,0xb1009a33191a,0xa70093331919,0x9e008b331918,0x950085331a17,0x8b007c331a16,0x800073331a15,0x750069331a14,0x700064341a13,0x64005a341a12,0x57004e341a11,0x480041341a10,0x510049351a10,0x42003b351a0f,0x30002a351a0e,0x290024361a0d,0x2b0026361b0d,0x27001f371b0c,0x220019371b0b,0x1e0015381b0a,0x180012381b09,0x12000d391b08,0xc0008391b07,0xc00083a1b07,0x400033a1b06,0x3b1b05,0x3c1b04,0x3c1b03]
  | 24 => #[0x3d1b03,0x3d1b02,0x3e1b01,0x200020411b01,0x300030421b02,0x370036421c03,0x3e003d421c04,0x440044431c04,0x4b004a431c05,0x570056441c06,0x620060451c07,0x690066451c08,0x6d006b461c08,0x740071461c09,0x7e007a471c0a,0x880083481c0b,0x8f0089481c0c,0x980092491c0d,0xa2009a4a1c0e,0xa800a04a1c0f,0xab00a34b1c0f,0xb200a84b1c10,0xb800ae4b1c11,0xbb00b04c1c11,0xc200b64c1c12,0xcb00bd4d1c13,0xd200c24d1c14,0xd400c44e1c14,0xda00ca4e1c15,0xdb00cb4e1d15,0xe400d24f1d16,0xeb00d74f1d17,0xf400de501d18,0x10a00ed501d1b,0x11300f3511d1c,0x11a00f7511d1d,0x11800f6501d1d,0x12000fa501d1e,0x12700ff501d1f,0x11700f54a1e1e,0x11600f3491e1e,0x10e00ee491e1d,0x10c00ed481e1d,0x10a00eb471e1d,0x10300e6471e1c,0x10100e4461e1c,0xf900df461e1b,0xf700dd451e1b,0xf000d8451e1a,0x240024401d03,0x3f003e411d05,0x550053421d07,0x5c005a421d08,0x680065431d09,0x70006c431d0a,0x7b0077441d0b,0x8d0087451d0d,0x90008a461d0d,0x970090461d0e,0x9e0096461d0f,0xa10099471d0f,0xa8009f471d10,0xab00a2481d10,0xb200a8481d11]
  | 25 => #[0xbb00b0491d12,0xc300b6491d13,0x10a00ec511c1b,0x12f0103561c1f,0x12d0100561b1f,0x12b00ff551b1f,0x12400fb551b1e,0x12300fa541b1e,0x11c00f6541b1d,0x11a00f5531b1d,0x11300f1531b1c,0x11100ef521b1c,0x10a00eb521b1b,0x10200e5511b1a,0xf900df501b19,0xf600db4f1a19,0xef00d74f1a18,0xe600d04e1a17,0xdf00cb4e1a16,0xdd00ca4d1a16,0xd600c54d1a15,0xd400c34c1a15,0xcd00bd4c1a14,0xcb00bb4b1a14,0xc400b64b1a13,0xbb00af4a1a12,0xb200a7491a11,0xa8009f481a10,0xa20099481a0f,0x9f0096471a0f,0x97008f47190e,0x90008a47190d,0x8d008746190d,0x86008146190c,0x83007d45190c,0x7c007745190b,0x75007145190a,0x72006d44190a,0x6b0067441909,0x5f005c431908,0x580056431907,0x4b004a421906,0x440043421905,0x350035411904,0x2e002d411903,0x260026411902,0x190019401902,0xe000e401801,0x401800,0x3f1800,0x3f1801,0x3e1802,0x3e1803,0x3e1804,0x1100103e1805,0x3d1805,0x600043d1806,0x2200203d1807,0x31002f3d1808,0x3e003b3d1809,0x3d003a3d1709,0x4800443d170a,0x52004e3d170b,0x5c00573d170c]
  | 26 => #[0x66005f3d170d,0x6f00673d170e,0x77006f3d170f,0x8000763d1710,0x89007e3d1711,0x8d00823e1711,0x9500893e1712,0x9c008e3e1613,0xa400943e1614,0xa800983f1614,0xb0009e3f1615,0xb700a43f1616,0xc300ad401617,0xcc00b4411618,0xd400b9411619,0xd600bb421619,0xdd00c042161a,0xde00bf43151a,0xe500c343151b,0xe700c544151b,0xee00c944151c,0xf000cb45151c,0xf700cf45151d,0xf900d046151d,0xfb00d147151d,0x10200d547151e,0x10200d248141e,0x10a00d749141f,0x10c00d84a141f,0x10e00d94b141f,0x10f00da4c141f,0x10d00d54c131f,0x10f00d64d131f,0x11000d74e131f,0x10a00d54e131e,0x10b00d64f131e,0x10500d44f131d,0x10300cf4f121d,0xfc00cd4f121c,0xf600ca4f121b,0xef00c74f121a,0xe900c44f1219,0xe700c04f1119,0xe100be4f1118,0xd900b94e1117,0xd300b64e1116,0xcd00b24e1115,0xca00b14d1115,0xc400ad4d1114,0xbe00a94d1113,0xbb00a54c1013,0xb500a14c1012,0xac009b4b1011,0xa600974b1010,0xa400954a1010,0x9e00904a100f,0x98008c4a100e,0x95008949100e,0x8f008549100d,0x86007e48100c,0x85007c480f0c,0x7f0078480f0b,0x7c0074470f0b,0x760070470f0a]
  | 27 => #[0x6d0068460f09,0x63005f450f08,0x5d005a450f07,0x520050440f06,0x4d004b440f05,0x470045430f05,0x410040430e04,0x340033420e03,0x250025410e02,0x200020410e01,0x400e00,0x3f0e00,0x3e0e00,0x3e0e01,0x3d0e02,0x3d0d02,0x3c0d03,0x3c0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d09,0x370d0a,0x370c0a,0x360c0b,0x360c0c,0x350c0d,0x350c0e,0x340c0f,0x14000b340c10,0x1d0011330c11,0x2d001f330b12,0x330023320b13,0x430030320b14,0x50003b320b15,0x55003e310b16,0x5b0041310a17,0x660049310a18,0x710050310a19,0x7b0056310a1a,0x84005c310a1b,0x87005a31091c,0x8c005d32091c,0x95006232091d,0x99006533091d,0xa1006833091e,0x9b006033081e,0x9f006234081e,0xa7006534081f,0xab006735081f,0xae006936081f,0xa8005f36071f,0xac006137071f,0xaf006338071f,0xb3006439071f,0xb700663a071f,0xad005a3b061e,0xb1005b3c061e,0xaf005b3d061d,0xb3005c3e061d,0xaa004f3f051c,0xa8005040051b,0xa3004f40051a]
  | 28 => #[0xa6005041051a,0xa10050410519,0x9c0041420419,0x970041420418,0x930041420417,0x950041430417,0x910041430416,0x8c0041430415,0x810037430314,0x840040440314,0x800040440313,0x7b0040440312,0x770040440311,0x730040440310,0x6e004044030f,0x6a004044030e,0x61004044020d,0x5d004044020c,0x59004044020b,0x50003743020a,0x4c0037430209,0x480037430208,0x450037430207,0x410037430107,0x37002d420106,0x34002d420105,0x31002d420104,0x230020410103,0x200020410102,0x80007400101,0x400000,0x3f0000,0x3e0001,0x3e0002,0x3d0002,0x3d0003,0x3c0004,0x3b0005,0x3b0006,0x3a0006,0x3a0007,0x390008,0x380009,0x38000a,0x37000a,0x37000b,0x36000c,0x35000d,0x34000e,0x34000f,0x33000f,0x330010,0x320010,0x320011,0x310012,0x28021e,0x16000229031f,0x29031e,0xd00002a031e,0x3700112a041e,0x4200162b041e,0x33000f2b041d,0x3e00152c041d,0x48001b2d041d]
  | 29 => #[0x3b00142d041c,0x5400272e051c,0x4900202e051b,0x5100262f051b,0x45001f2f051a,0x4e002530051a,0x4b0025310519,0x490025320518,0x53002f320618,0x50002e330617,0x4e002e340616,0x4c002e350615,0x4a002e360614,0x4f0036370713,0x44002e370712,0x4d0036380712,0x42002f380711,0x41002f390710,0x36002639070f,0x4100303a070f,0x3600283a070e,0x3600293b070d,0x2e00243b080c,0x3000273c080b,0x22001b3c080a,0x2600203d0809,0x1600113d0808,0xb00083e0806,0xf000c3e0906,0x3e0905,0x3e0904,0xc000a3f0904,0x3f0903,0x3f0902,0x3f0901,0x3f0a01,0x3f0a02,0x3f0a03,0xe000c3f0a04,0x1d001b3f0a05,0x2800253f0a06,0x22001f3e0a07,0x2400213e0b07,0x30002b3e0b08,0x3a00343e0b09,0x43003c3e0b0a,0x3800323d0b0a,0x43003b3d0b0b,0x43003a3c0b0c,0x4c00423c0b0d,0x58004c3c0c0e,0x59004c3b0c0f,0x6200543b0c10,0x5b004d3a0c10,0x6400543a0c11,0x5e004e390c11,0x670055390c12,0x6a0056380c13,0x73005d380c14,0x6d0058370c14,0x790063370d15,0x7d0064360d16,0x800066350d17,0x7b0061340d17]
  | 30 => #[0x840068340d18,0x7f0063330d18,0x88006a330d19,0x8d006c320d1a,0x900071320e1a,0x8c006d310e1a,0x950073310e1b,0x90006f300e1b,0x9a0075300e1c,0x9500712f0e1c,0x9a00742e0e1d,0x9500702d0e1d,0x9900752d0f1d,0x9f00782c0f1e,0x9a00742b0f1e,0xa4007b2b0f1f,0xa000772a0f1f,0xa0007929101f,0x9b007528101f,0x94007228111e,0x89006a28111d,0x8e006e29111d,0x83006629111c,0x8c006f2a121c,0x8000662a121b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219,0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5d004d2e1316,0x4f00402e1315,0x5700482f1315,0x48003a2f1314,0x510043301314,0x410034301313,0x39002e311312,0x320028321311,0x16000e321310,0x33130f,0xc000633140f,0x34140e,0x35140c,0x391408,0x391407,0x3a1406,0x401500,0xd000d401501,0x2d002d411603,0x3c003b421604,0x430042421605,0x50004e431606,0x570054431607,0x5e005b431608,0x690065441609,0x70006b44160a,0x77007144160b,0x81007b45160c,0x82007c45170c,0x89008245170d,0x90008745170e,0x97008d45170f]
  | 31 => #[0x9e0093451710,0xa50099451711,0xac009e451712,0xb300a4451713,0xba00a9451714,0xc100af451715,0xc200b1451815,0xca00b6451816,0xcf00b9441817,0xd600bf441818,0xdd00c4441819,0xdb00c2431819,0xe300c743181a,0xe800ca42181b,0xf000cf42181c,0xee00cd41181c,0xf000d041191c,0xf700d541191d,0xf600d440191d,0xf300d13f191d,0xfb00d63f191e,0xf800d43e191e,0xf500d13d191e,0xfd00d63d191f,0xfa00d43c191f,0xf700d23b191f,0xf400cf3a191f,0xf400d0391a1f,0xf100cd381a1f,0xee00ca371a1f,0xe500c4371a1e,0xe200c2361a1e,0xdf00bf351a1e,0xd600b8351a1d,0xd200b5341a1d,0xc900af341a1c,0xcb00b1341b1c,0xbe00a7331b1b,0xb5009f331b1a,0xab0097331b19,0xa1008f331b18,0x970087331b17,0x8d007e331b16,0x820075331b15,0x77006b331b14,0x710066341b13,0x65005c341b12,0x590050341b11,0x4c0044341c10,0x54004d351c10,0x46003f351c0f,0x34002f351c0e,0x310028361c0d,0x2d0022371c0c,0x28001e371c0b,0x24001a381c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0x12000d3a1c07,0xa00073a1c06,0x100013b1c05,0x3c1c04,0x3c1c03]
  | 32 => #[0x3d1c03,0x3d1c02,0x3e1c01,0x3f1c00,0x401c00,0x200020411c01,0x310030421d02,0x370036421d03,0x3e003d421d04,0x440044431d04,0x4b004a431d05,0x570056441d06,0x630061451d07,0x690067451d08,0x6d006b461d08,0x740071461d09,0x7e007b471d0a,0x880084481d0b,0x8f008a481d0c,0x990093491d0d,0xa2009b4a1d0e,0xa900a14a1d0f,0xac00a44b1d0f,0xb200a94b1d10,0xb900af4b1d11,0xbc00b14c1d11,0xc200b74c1d12,0xcc00be4d1d13,0xd200c44d1d14,0xd500c64e1d14,0x11400f5511e1c,0x11b00fa511e1d,0x11a00f8501e1d,0x12100fd501e1e,0x1290101501e1f,0x12701004f1e1f,0x12500ff4e1e1f,0x12400fe4d1e1f,0x12200fc4c1e1f,0x12100fb4b1e1f,0x11900f64b1e1e,0x6f006c431c0a,0x7a0076441c0b,0x8c0086451c0d,0x96008f461c0e,0x9e0096461c0f,0xa7009e471c10,0xb100a7481c11,0xbb00af491c12,0xc200b4491c13,0xc400b74a1c13,0xcb00bc4a1c14,0xd400c44b1c15,0xdd00cb4c1c16,0xe600d24d1c17,0xef00d94e1c18,0x10000e4501b1a,0x10900ea511b1b,0x12b00fd561a1f,0x12a00fc551a1f,0x12300f8551a1e,0x12100f7541a1e,0x11a00f3541a1d,0x11700ef53191d]
  | 33 => #[0x11000eb53191c,0x10e00ea52191c,0x10700e652191b,0xff00e151191a,0xf600db501919,0xf400d94f1919,0xed00d54f1918,0xe500ce4e1917,0xde00ca4e1916,0xdc00c84d1916,0xd500c34d1915,0xd200bf4c1815,0xcb00ba4c1814,0xc900b84b1814,0xc200b34b1813,0xb900ac4a1812,0xb000a4491811,0xa7009c481810,0xa0009748180f,0x9d009447180f,0x96008e47180e,0x90008947180d,0x8d008646180d,0x86008046180c,0x82007d45180c,0x7c007745180b,0x74007045170a,0x70006c44170a,0x690066441709,0x5e005b431708,0x570055431707,0x4b0049421706,0x440042421705,0x350034411704,0x2d002d411703,0x260026411702,0x190018401702,0xe000d401701,0x401700,0x3f1601,0x3e1602,0x3e1603,0x3e1604,0xe000d3e1605,0x3d1605,0x3d1606,0x20001e3d1607,0x30002d3d1608,0x3c00393d1609,0x3b00383d1509,0x4600423d150a,0x50004b3d150b,0x5a00543d150c,0x63005c3d150d,0x6c00643d150e,0x75006c3d150f,0x7e00733d1510,0x86007a3d1511,0x8b007f3e1511,0x9100843e1412,0x99008a3e1413,0xa100903e1414,0xa500943f1414,0xad00993f1415]
  | 34 => #[0xb4009f3f1416,0xbf00a8401417,0xc900af411418,0xce00b0411319,0xd100b2421319,0xd800b742131a,0xe100bc43131b,0xe300be44131b,0xea00c244131c,0xec00c345131c,0xf300c745131d,0xf500c846131d,0xf200c446121d,0xf400c547121d,0xfb00c847121e,0xfd00c948121e,0x10500cd49121f,0x10700ce4a121f,0x10900cf4b121f,0x10600ca4b111f,0x10800cb4c111f,0x10a00cc4d111f,0x10b00cc4e111f,0x10500cb4e111e,0x10200c54e101e,0x10400c64f101e,0xfe00c44f101d,0xf800c24f101c,0xf500bc4f0f1c,0xef00bb4f0f1b,0xe900b94f0f1a,0xe300b74f0f19,0xdd00b54f0f18,0xd500b14e0f17,0xd300ac4e0e17,0xcd00aa4e0e16,0xc800a74e0e15,0xc500a64d0e15,0xc000a34d0e14,0xba00a04d0e13,0xb7009e4c0e13,0xb2009b4c0e12,0xa900964b0e11,0xa800934b0d11,0xa200904b0d10,0xa0008d4a0d10,0x9a008a4a0d0f,0x9400864a0d0e,0x910084490d0e,0x8c0080490d0d,0x830079480d0c,0x7e0075480d0b,0x7a0072470d0b,0x75006d470d0a,0x6a0064460c09,0x61005c450c08,0x5b0057450c07,0x51004e440c06,0x4c0049440c05,0x460044430c05,0x40003f430c04,0x340033420c03,0x250024410c02,0x200020410b01]
  | 35 => #[0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b02,0x3c0b03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x360a0b,0x36090c,0x35090d,0x35090e,0x34090f,0x340910,0x330911,0xb0003330812,0x150008320813,0x2e001b320814,0x3e0027320815,0x420029310816,0x47002a310717,0x530032310718,0x5e0039310719,0x68003f31071a,0x72003f31061c,0x78004332061c,0x80004632061d,0x85004933061d,0x8d004c33061e,0x84004033051e,0x88004334051e,0x8f004434051f,0x94004635051f,0x98004836051f,0x8d003b36041f,0x92003c37041f,0x96003d38041f,0x9a003e39041f,0x9e003f3a041f,0x9100303a031f,0x9000313b031e,0x9400313c031e,0x9300313d031d,0x9700323e031d,0x8800223f021c,0x88002240021b,0x85002240021a,0x87002241021a,0x840022410219,0x71002d420119,0x6e002d420118,0x6c002d420117,0x6f0037430117,0x6d0037430116,0x6a0037430115,0x370037430014,0x400040440014,0x400040440013,0x400040440012]
  | 36 => #[0x400040440011,0x400040440010,0x40004044000f,0x40004044000e,0x40004044000d,0x40004044000c,0x40004044000b,0x37003743000a,0x370037430009,0x370037430008,0x370037430007,0x2d002d420006,0x2d002d420005,0x2d002d420004,0x200020410003,0x200020410002,0x400001,0x310213,0x300213,0x300214,0x2f0214,0x2f0215,0x2e0216,0x2e0217,0x2d0217,0x2c0319,0x2b031a,0x2a031b,0x2a031c,0x36001228051e,0x46001a28051f,0x56002728061f,0x5d002c29061f,0x5d003029071e,0x6400352a071e,0x6a003a2b071e,0x5f00342b071d,0x6600392c071d,0x6200372d071c,0x7100452e081c,0x66003f2e081b,0x6d00442f081b,0x62003d2f081a,0x69004330081a,0x650041310819,0x620040320818,0x680047320918,0x6e004d330918,0x640046330917,0x610045340916,0x5e0044350915,0x5b0043360914,0x5c0047370a13,0x520040370a12,0x5a0047380a12,0x50003f380a11,0x4e003e390a10,0x430035390a0f,0x4c003e3a0a0f,0x4100353a0a0e,0x4100363b0a0d,0x38002f3b0b0c,0x3800303c0b0b,0x2b00253c0b0a]
  | 37 => #[0x2d00283d0b09,0x1f001b3d0b08,0x1400123e0b06,0x1600143e0c06,0x3e0c05,0x3e0c04,0x11000f3f0c04,0x3f0c03,0x3f0c02,0x3f0c01,0x3f0c00,0x3f0d01,0x3f0d02,0x3f0d03,0x1200113f0d04,0x20001f3f0d05,0x2b00293f0d06,0x2700243e0d07,0x33002f3e0d08,0x3e00393e0e09,0x4700423e0e0a,0x3e00383d0e0a,0x4800413d0e0b,0x4900413c0e0c,0x5200493c0e0d,0x5c00513c0e0e,0x5e00523b0e0f,0x6700593b0e10,0x6200563a0f10,0x6b005d3a0f11,0x650057390f11,0x6e005f390f12,0x720061380f13,0x7b0068380f14,0x750063370f14,0x7f006a370f15,0x82006c360f16,0x890072351017,0x84006d341017,0x8e0074341018,0x890070331018,0x920077331019,0x97007a32101a,0x92007531101a,0x9c007c31101b,0x97007830101b,0x9a007c30111b,0xa4008330111c,0xa0007f2f111c,0xa500822e111d,0xa1007f2d111d,0xa600822c111e,0xa500832b121e,0xaf008a2b121f,0xab00862a121f,0xa7008229121f,0xa6008328131f,0x9c007b28131e,0x90007328131d,0x95007729131d,0x99007b29141d,0x8d007229141c,0x9200772a141c,0x87006e2a141b]
  | 38 => #[0x8c00722b141b,0x8000692b141a,0x74005f2b1419,0x7a00652c1419,0x71005e2c1518,0x7700632d1518,0x6a00592d1517,0x6300532e1516,0x5500472e1515,0x5d004e2f1515,0x4e00412f1514,0x560049301514,0x47003b301513,0x400035311512,0x3c0032321611,0x26001e321610,0x1b001433160f,0xa000634160e,0x5000335160d,0x1000035160c,0x1000036160c,0x36160b,0x37160a,0x381609,0x391608,0x391707,0x3a1706,0x3b1705,0x3c1704,0x3c1703,0x3d1702,0x3e1701,0x3e1700,0x3f1700,0x260026411802,0x2e002d411803,0x3d003c421804,0x440043421805,0x51004f431806,0x580055431807,0x5f005c431808,0x6a0066441809,0x71006d44180a,0x78007344180b,0x89008345180d,0x91008a45190e,0x98009045190f,0x9f0096451910,0xa7009b451911,0xae00a1451912,0xb500a7451913,0xbc00ad451914,0xc400b2451915,0xcb00b8451916,0xd000bb441917,0xd700c1441918,0xd900c3441a18,0xe000c8441a19,0xde00c6431a19,0xe600cc431a1a,0xec00cf421a1b,0xf300d4421a1c,0xf100d3411a1c,0xf900d8411a1d]
  | 39 => #[0xf700d6401a1d,0xf500d43f1a1d,0xfc00d93f1a1e,0xfa00d73e1a1e,0xfb00d93e1b1e,0xf900d73d1b1e,0x10100dc3d1b1f,0xfe00da3c1b1f,0xfb00d73b1b1f,0xf800d53a1b1f,0xf600d2391b1f,0xf300d0381b1f,0xf000cd371b1f,0xe700c7371b1e,0xe400c4361b1e,0xe100c2351b1e,0xda00be351c1d,0xd600bb341c1d,0xcd00b4341c1c,0xc000a9331c1b,0xb700a1331c1a,0xad009a331c19,0xa30091331c18,0x990089331c17,0x8f0080331c16,0x840077331c15,0x79006d331c14,0x730068341c13,0x67005d341c12,0x5c0053341d11,0x4e0046341d10,0x56004e351d10,0x470041351d0f,0x3a0031351d0e,0x36002a361d0d,0x330026371d0c,0x2e0022371d0b,0x2a001f381d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x1800123a1d07,0x11000c3a1d06,0x700053b1d05,0x3c1d04,0x3c1d03,0x3d1d03,0x3d1d02,0x3e1d01,0x200020411d01,0x90008b481e0c,0x990093491e0d,0xa3009c4a1e0e,0xaa00a24a1e0f,0xac00a44b1e0f,0xb300aa4b1e10,0xba00b04b1e11,0xbc00b24c1e11,0xc300b84c1e12,0xcc00c04d1e13,0xd300c54d1e14,0xd600c74e1e14,0xdc00cd4e1e15,0xe500d44f1e16]
  | 40 => #[0xed00d94f1e17,0xf500e0501e18,0x10b00ef501e1b,0xa100963f1d12,0x98008f3f1d11,0x9000883f1d10,0x83007b3e1d0f,0x7a00743e1d0e,0x71006c3e1d0d,0x6800633e1d0c,0x5f005b3e1d0b,0x5500523e1d0a,0x4b00483e1d09,0x41003e3e1d08,0x3500333e1d07,0x2800263e1d06,0xee00d74e1b18,0xf700de4f1b19,0x12100f555191e,0x11f00f454191e,0x11900f054191d,0xf500d8501819,0xdb00c64d1816,0xb800aa4a1712,0xaf00a3491711,0xa6009b481710,0x9f009648170f,0x9c009347170f,0x96008d47170e,0x8f008847170d,0x8c008546170d,0x85007f46170c,0x7b007645170b,0x4a0049421606,0x350034411604,0x180018401602,0xd000d401601,0x3f1501,0x3e1502,0x3e1503,0x3e1504,0xd000c3e1505,0x3d1505,0x3d1506,0x1f001d3d1507,0x2e002c3d1508,0x4f004a3d140b,0x5900533d140c,0x62005b3d140d,0x6b00633d140e,0x74006a3d140f,0x7c00723d1410,0x8500783d1411,0x8a007d3e1411,0x9800883e1313,0x9f008e3e1314,0xa400923f1314,0xab00973f1315,0xb3009c3f1316,0xbe00a5401317,0xc700ac411318,0xcc00ad411219,0xcf00af421219,0xd600b342121a]
  | 41 => #[0xd800b543121a,0xdf00b943121b,0xe100ba44121b,0xe800be44121c,0xea00bf45121c,0xf100c245121d,0xf000bf46111d,0xf200c047111d,0xf900c347111e,0xfa00c448111e,0x10300c849111f,0x10500c94a111f,0x10200c34a101f,0x10400c44b101f,0x10500c44c101f,0x10700c54d101f,0x10900c64e101f,0x10600bf4e0f1f,0x10000be4e0f1e,0x10100bf4f0f1e,0xfb00be4f0f1d,0xf300b54f0e1c,0xed00b44f0e1b,0xe700b34f0e1a,0xe100b14f0e19,0xdb00af4f0e18,0xd900a94f0d18,0xd100a74e0d17,0xcb00a54e0d16,0xc600a34e0d15,0xc300a14d0d15,0xbe009f4d0d14,0xb8009c4d0d13,0xb400964c0c13,0xae00944c0c12,0xa6008f4b0c11,0xa1008c4b0c10,0x9e008a4a0c10,0x9900874a0c0f,0x9300844a0c0e,0x900081490c0e,0x8b007e490c0d,0x820077480c0c,0x810075480b0c,0x7c0071480b0b,0x78006e470b0b,0x73006a470b0a,0x6a0063460b09,0x60005b450b08,0x5b0056450b07,0x50004d440b06,0x4b0048440a05,0x450042430a05,0x40003e430a04,0x330032420a03,0x200020410a01,0x3e0a00,0x3c0903,0x3a0906,0x390907,0x36080b,0x35080e,0x34080f,0x340710]
  | 42 => #[0x330711,0x330712,0x320713,0x230011320714,0x2a0014320615,0x2e0016310616,0x3e0020310617,0x4b0029310618,0x560030310619,0x56002b31051a,0x60003031051b,0x69003431051c,0x6f003832051c,0x6c002e32041d,0x71003133041d,0x79003433041e,0x7e003634041e,0x84003734041f,0x89003935041f,0x7b002b35031f,0x80002c36031f,0x84002e37031f,0x89002f38031f,0x7b002039021f,0x8000213a021f,0x8000213b021e,0x8400213c021e,0x6900113c011e,0x6a00113d011d,0x6e00113e011d,0x6f00113f011c,0x70001140011b,0x40001b,0x40001a,0x20002041001a,0x200020410019,0x2d002d420019,0x2d002d420018,0x2d002d420017,0x370037430017,0x370037430016,0x370037430015,0x400200,0x3e0201,0x3e0202,0x3d0202,0x3d0203,0x3c0204,0x3a0306,0x3a0307,0x390308,0x380309,0x38030a,0x37030a,0x37030b,0x36040c,0x310513,0x300513,0x300514,0x2f0514,0x2f0515,0x2e0516,0x2e0517,0x2d0517]
  | 43 => #[0x1b00082c0619,0x24000c2b061a,0x2b000f2a061b,0x3b001c2a071b,0x4b00262a071c,0x41001f29071c,0x50002829071d,0x55002b28071e,0x60003528081e,0x6c003c28081f,0x76004c290a1e,0x7c00502a0a1e,0x8100542b0a1e,0x77004e2b0a1d,0x7d00522c0a1d,0x8200572d0a1d,0x7800502d0a1c,0x83005c2e0b1c,0x7900552e0b1b,0x7e005a2f0b1b,0x7400532f0b1a,0x7a0058300b1a,0x760056310b19,0x720054320b18,0x760059320c18,0x7b005e330c18,0x720057330c17,0x6e0055340c16,0x6a0054350c15,0x670052360c14,0x630050370c13,0x5c004c370d12,0x630053380d12,0x59004b380d11,0x560049390d10,0x4c0040390d0f,0x5400483a0d0f,0x4a003f3a0d0e,0x48003f3b0d0d,0x3f00373b0e0c,0x3e00373c0e0b,0x32002d3c0e0a,0x32002e3d0e09,0x2500223d0e08,0x2800253e0e07,0x1a00183e0e06,0x3e0e05,0x3e0f04,0x1400133f0f04,0x3f0f03,0x3f0f02,0x3f0f01,0x3f1002,0x3f1003,0x1500143f1004,0x2300213f1005,0x2e002c3f1006,0x2b00283e1007,0x3600333e1008,0x40003c3e1009,0x4a00453e100a,0x42003d3d110a,0x4c00463d110b,0x4d00473c110c]
  | 44 => #[0x57004f3c110d,0x6100573c110e,0x6300593b110f,0x6c00613b1110,0x66005b3a1110,0x6f00623a1111,0x6b005f391211,0x750067391212,0x780069381213,0x820071381214,0x7c006c371214,0x860073371215,0x8a0076361216,0x8e0079351217,0x8a0074341217,0x93007c341218,0x91007a331318,0x9a0082331319,0x9f008532131a,0x9b008131131a,0xa5008831131b,0xa0008430131b,0xaa008b30131c,0xa600872f131c,0xae008f2e141d,0xaa008b2d141d,0xb0008f2c141e,0xac008b2b141e,0xb600922b141f,0xb2008f2a141f,0xb500932a151f,0xb1008f29151f,0xad008b28151f,0xa5008728161e,0x9a007e28161d,0x9f008329161d,0x93007a29161c,0x98007e2a161c,0x8d00752a161b,0x94007d2b171b,0x8900732b171a,0x7d00692b1719,0x82006e2c1719,0x7600642c1718,0x7c00692d1718,0x6f005f2d1717,0x6900592e1716,0x5b004d2e1715,0x6200542f1715,0x5400472f1714,0x5c004f301714,0x4f0044301813,0x48003e311812,0x410038321811,0x2d0025321810,0x23001c33180f,0x1a001234180e,0x16000f35180d,0x12000c35180c,0x12000c36180c,0xd000936180b,0x8000637180a,0x10000b37190a,0x3e1900]
  | 45 => #[0x401900,0x510050431a06,0x580056431a07,0x60005d431a08,0x6b0068441a09,0x72006e441a0a,0x790075441a0b,0x84007e451a0c,0x8b0084451a0d,0x93008c451b0e,0x9a0092451b0f,0xa10098451b10,0xa9009e451b11,0xb000a4451b12,0xb700aa451b13,0xbf00b0451b14,0xc600b6451b15,0xcd00bc451b16,0xd300bf441b17,0xda00c5441b18,0xe200ca441b19,0xe100cb431c19,0xe900d0431c1a,0xef00d4421c1b,0xf700d9421c1c,0xf500d8411c1c,0xfd00dd411c1d,0xfb00db401c1d,0xf800d93f1c1d,0x10000de3f1c1e,0xfd00dc3e1c1e,0xfa00da3d1c1e,0x10300df3d1c1f,0x10000dd3c1c1f,0xfd00da3b1c1f,0xff00dd3b1d1f,0xfc00da3a1d1f,0xf900d8391d1f,0xf600d5381d1f,0xf300d3371d1f,0xeb00cc371d1e,0xe800ca361d1e,0xe500c7351d1e,0xdb00c0351d1d,0xd800bd341d1d,0xcf00b6341d1c,0xc200ab331d1b,0xb800a4331d1a,0xaf009c331d19,0xb0009e331e19,0xa60095331e18,0x9c008d331e17,0x920084331e16,0x87007a331e15,0x7c0070331e14,0x76006c341e13,0x6a0061341e12,0x5d0055341e11,0x4f0048341e10,0x570050351e10,0x490043351e0f,0x400032351e0e,0x3c002d361e0d,0x38002a371e0c]
  | 46 => #[0x340027371e0b,0x2f0024381e0a,0x2a0020381e09,0x24001b391e08,0x1e0016391e07,0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x200020411e01,0x270027411e02,0x310030421e02,0x370037421e03,0x3e003d421e04,0x450044431e04,0x4b004a431e05,0x580056441e06,0x630061451e07,0x6a0067451e08,0x6e006b461e08,0x750072461e09,0x7f007c471f0a,0x890085481f0b,0x90008b481f0c,0x9a0094491f0d,0xa4009d4a1f0e,0xaa00a34a1f0f,0xad00a54b1f0f,0xb400ab4b1f10,0xbb00b14b1f11,0xbd00b34c1f11,0xc400b94c1f12,0xcd00c14d1f13,0xd400c64d1f14,0xd600c84e1f14,0xdd00ce4e1f15,0xe600d54f1f16,0xee00db4f1f17,0xf500e04f1f18,0xf700e2501f18,0xfe00e7501f19,0x10c00f1501f1b,0x11500f7511f1c,0x11d00fc511f1d,0x11b00fb501f1d,0x12300ff501f1e,0x12a0104501f1f,0x12901034f1f1f,0xe000e401c01,0x190019401c02,0x240023401c03,0x3e003d411c05,0x540052421c07,0x5c0059421c08,0x680065431c09,0xa7009d471b10,0xb000a5481b11,0xba00ae491b12,0xc100b3491b13,0xc300b54a1b13]
  | 47 => #[0xca00bb4a1b14,0xd300c24b1b15,0xdc00c94c1b16,0xe500d04d1b17,0xfe00e1501a1a,0x10700e7511a1b,0x11000ed521a1c,0x11900f2531a1d,0x12800f855191f,0x12900f956191f,0x11f00f255181e,0x11e00f054181e,0x11700ed54181d,0x11500ec53181d,0x10e00e853181c,0x10d00e752181c,0x10600e352181b,0xfd00de51181a,0xf300d6501719,0xf100d44f1719,0xeb00d04f1718,0xe200ca4e1717,0xdb00c64e1716,0xd900c44d1716,0xd300bf4d1715,0xd100bd4c1715,0xca00b84c1714,0xc800b64b1714,0xc100b14b1713,0xb700a94a1612,0xae00a1491611,0xa5009a481610,0x9e009448160f,0x9b009247160f,0x95008c47160e,0x8e008747160d,0x8b008446160d,0x84007e46160c,0x7a007545160b,0x74006f45160a,0x5d005a431508,0x560054431507,0x4a0048421506,0x430042421505,0x340033411504,0x2d002c411503,0x260026411502,0x180018401502,0x3f1400,0x3f1401,0x3e1402,0x3e1403,0x3e1404,0xb000a3e1405,0x3d1405,0x3d1406,0x1d001b3d1407,0x2d002b3d1408,0x3a00363d1409,0x3900353d1309,0x4400403d130a,0x4e00493d130b,0x5800513d130c,0x61005a3d130d]
  | 48 => #[0x6a00613d130e,0x7200693d130f,0x7b00703d1310,0x8200753d1211,0x8700793e1211,0x8e00803e1212,0x9600863e1213,0x9e008b3e1214,0xa2008f3f1214,0xa900953f1215,0xb1009a3f1216,0xbc00a2401217,0xc300a5411118,0xca00a9411119,0xcd00ab421119,0xd300af42111a,0xd600b143111a,0xdd00b443111b,0xdf00b644111b,0xe500b944111c,0xe500b645101c,0xec00b945101d,0xee00ba46101d,0xef00bb47101d,0xf600be47101e,0xf800bf48101e,0x10000c249101f,0xfd00bb490f1f,0xff00bc4a0f1f,0x10100bd4b0f1f,0x10200be4c0f1f,0x10400bf4d0f1f,0x10100b74d0e1f,0x10300b84e0e1f,0xfd00b74e0e1e,0xff00b74f0e1e,0xf900b64f0e1d,0xf600af4f0d1d,0xf000ae4f0d1c,0xea00ad4f0d1b,0xe200a44f0c1a,0xdc00a34f0c19,0xd600a24f0c18,0xcf00a04e0c17,0xc9009f4e0c16,0xc4009d4e0c15,0xbf00954d0b15,0xba00944d0b14,0xb400934d0b13,0xb200914c0b13,0xad008f4c0b12,0xa5008b4b0b11,0x9f00894b0b10,0x9b00824a0a10,0x9600804a0a0f,0x90007d4a0a0e,0x8d007b490a0e,0x880078490a0d,0x800072480a0c,0x7a006f480a0b,0x77006c470a0b,0x720068470a0a,0x690061460a09,0x5e0058450908]
  | 49 => #[0x590054450907,0x4f004b440906,0x4a0047440905,0x440041430905,0x3f003d430904,0x330032420903,0x240023410902,0x200020410801,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0802,0x3c0803,0x3c0804,0x3b0805,0x3b0705,0x3a0706,0x390707,0x390708,0x380709,0x37070a,0x36070b,0x36060c,0x35060d,0x35060e,0x34060f,0x340610,0x330611,0x330512,0x320513,0x320514,0x190007320515,0x1d0009310516,0x1d0007310417,0x300011310418,0x3e0019310419,0x49001f31041a,0x54002431041b,0x4d001a31031c,0x55001e32031c,0x5d002132031d,0x63002433031d,0x6a002633031e,0x56001733021e,0x5d001934021e,0x63001a34021f,0x68001c35021f,0x6e001d36021f,0x4f000d36011f,0x55000e37011f,0x5a000f38011f,0x5f000f39011f,0x6300103a011f,0x3a001f,0x3b001e,0x3c001e,0x3d001d,0x3e001d,0x3f001c,0x630040440111,0x600040440110,0x5e004044010f,0x5b004044010e]
  | 50 => #[0x58004044010d,0x55004044010c,0x52004044010b,0x3a002d420206,0x36002d420205,0x34002e420304,0x260023410303,0x220021410302,0xa0009400301,0x3e0401,0x3e0402,0x3d0402,0x3d0403,0x3c0404,0x3b0405,0x3b0406,0x3a0406,0x3a0407,0x390408,0x35050d,0x34050e,0x34050f,0x33060f,0x330610,0x320610,0x320611,0x310612,0x310613,0x300613,0x2f0715,0x2e0716,0x21000d2e0717,0x2d0717,0x2800112d0718,0x1200042c0718,0x2f00152c0719,0x3b00202c0819,0x4100232b081a,0x4700262a081b,0x5500302a081c,0x4d002a29081c,0x5a003329081d,0x63003c29091d,0x68003e28091e,0x87005a290b1f,0x7d0053290b1e,0x8200582a0b1e,0x87005c2b0b1e,0x82005c2b0c1d,0x8800602c0c1d,0x83005e2d0c1c,0x8800622e0c1c,0x7e005b2e0c1b,0x8300602f0c1b,0x7900592f0c1a,0x7e005e300c1a,0x830063300d1a,0x7a005e320d18,0x75005c330d17,0x71005a340d16,0x71005c350e15,0x6d005a360e14,0x690058370e13,0x5f0050370e12]
  | 51 => #[0x660056380e12,0x5c004e380e11,0x59004c390e10,0x4e0043390e0f,0x58004e3a0f0f,0x4e00453a0f0e,0x4c00433b0f0d,0x41003a3b0f0c,0x4a00433c0f0c,0x4000393c0f0b,0x34002f3c0f0a,0x3f003a3d0f0a,0x3400303d0f09,0x2700233d0f08,0x1d001b3e1006,0x3e1005,0x3e1004,0x3f1001,0x3f1101,0x3f1102,0x3f1103,0x1600153f1104,0x2400223f1105,0x2f002d3f1106,0x2c00293e1107,0x2d002a3e1207,0x3800353e1208,0x42003f3e1209,0x4c00473e120a,0x43003e3d120a,0x4d00473d120b,0x4f00483c120c,0x5900513c120d,0x6200593c120e,0x65005b3b120f,0x6e00633b1210,0x69005f3a1310,0x7300673a1311,0x6d0061391311,0x760069391312,0x7a006c381313,0x840073381314,0x7e006e371314,0x880076371315,0x8c0079361316,0x93007f351417,0x8e007a341417,0x980082341418,0x93007d331418,0x9d0085331419,0xa2008832141a,0x9e008431141a,0xa7008c31141b,0xa3008830141b,0xad008f30141c,0xab008f2f151c,0xb100922e151d,0xad008f2d151d,0xb300922c151e,0xaf008f2b151e,0xb900962b151f,0xb800962a161f,0xb4009329161f,0xb0008f28161f]
  | 52 => #[0xa8008b28171e,0x9d008228171d,0xa1008629171d,0x96007d29171c,0x9b00812a171c,0x9000782a171b,0x9700802b181b,0x8b00762b181a,0x80006c2b1819,0x8500712c1819,0x7900672c1818,0x7e006c2d1818,0x7200622d1817,0x6b005c2e1816,0x5e00502e1815,0x6500572f1815,0x56004a2f1814,0x5e0052301814,0x520047301913,0x4b0041311912,0x43003b321911,0x300028321910,0x27002033190f,0x21001734190e,0x1d001435190d,0x19001235190c,0x19001236190c,0x15000e36190b,0x12000c381a09,0xc0008391a08,0x50003391a07,0x3a1a06,0x3e1a00,0x2e002e411b03,0x3d003d421b04,0x450044421b05,0x520050431b06,0x7a0075441b0b,0x8c0085451b0d,0xa9009f451c11,0xb100a5451c12,0xb800ab451c13,0xc000b1451c14,0xc700b7451c15,0xcf00bd451c16,0xd400c1441c17,0xdc00c7441c18,0xe300cc441c19,0xf600da411d1c,0xfe00e0411d1d,0xfc00de401d1d,0xfa00db3f1d1d,0x10200e13f1d1e,0xff00df3e1d1e,0xfc00dc3d1d1e,0x10400e23d1d1f,0x10200df3c1d1f,0xe900cc361e1e,0xe600c9351e1e,0xdd00c2351e1d,0xda00bf341e1d,0xd100b8341e1c,0xc400ae331e1b,0xba00a6331e1a]
  | 53 => #[0x3f1f00,0x401f00,0x200020411f01,0x270027411f02,0x310031421f02,0x370037421f03,0x3e003e421f04,0x450044431f04,0x4c004b431f05,0x580056441f06,0x630061451f07,0x6a0068451f08,0x6e006c461f08,0x750072461f09,0x4c004b421b06,0x540052421b07,0x5b0059421b08,0x670064431b09,0x6f006b431b0a,0x96008e461b0e,0x9d0095461b0f,0xc200b44a1a13,0xc900b94a1a14,0xd200c14b1a15,0xdb00c84c1a16,0xe400ce4d1a17,0xed00d54e1a18,0x12600f555181f,0x12800f656181f,0x11d00ee55171e,0x11c00ed54171e,0x11500ea54171d,0x11300e853171d,0x10d00e553171c,0x10b00e452171c,0x10400e052171b,0xfc00db51171a,0xf200d3501619,0xd800c24d1616,0xd200bd4d1615,0xcf00bb4c1615,0xc900b74c1614,0xc700b44b1614,0xc000b04b1613,0xb600a74a1512,0xad00a0491511,0xa40098481510,0x9d009348150f,0x9a009047150f,0x94008b47150e,0x8d008647150d,0x8a008346150d,0x84007d46150c,0x80007a45150c,0x7a007445150b,0x73006e45150a,0x6f006a44150a,0x4a0048421406,0x340033411404,0x2d002c411403,0x260025411402,0x180018401402,0xd000d401401,0x401400]
  | 54 => #[0x3f1301,0x3e1302,0x3e1303,0x3e1304,0x900083e1305,0x3d1305,0x3d1306,0x1b00183d1207,0x2b00283d1208,0x3800343d1209,0x5700503d120c,0x6000583d120d,0x6900603d120e,0x7100673d120f,0x78006c3d1110,0x8000723d1111,0x8500773e1111,0x8d007d3e1112,0x9400833e1113,0x9c00893e1114,0xa0008d3f1114,0xa800923f1115,0xaf00973f1116,0xad00943f1016,0xb8009b401017,0xc100a2411018,0xc800a6411019,0xca00a7421019,0xd100ab42101a,0xd300ad43101a,0xda00b043101b,0xd800ab430f1b,0xda00ad440f1b,0xe000af440f1c,0xe200b1450f1c,0xe900b3450f1d,0xeb00b4460f1d,0xed00b6470f1d,0xf300b8470f1e,0xf200b2480e1e,0xfa00b4490e1f,0xfc00b54a0e1f,0xfe00b64b0e1f,0xfc00ae4c0d1f,0xfe00af4d0d1f,0x10000af4e0d1f,0xfa00af4e0d1e,0xf600a64e0c1e,0xf800a64f0c1e,0xf200a64f0c1d,0xed00a54f0c1c,0xea009c4f0b1c,0xe4009b4f0b1b,0xdf009b4f0b1a,0xd9009b4f0b19,0xd4009a4f0b18,0xd100904f0a18,0xca00904e0a17,0xc4008f4e0a16,0xbf008f4e0a15,0xbd008e4d0a15,0xb8008d4d0a14,0xb2008c4d0a13,0xb0008b4c0a13]
  | 55 => #[0xab00894c0a12,0xa800824c0912,0xa100804b0911,0x9c007e4b0910,0x99007d4a0910,0x94007b4a090f,0x8f00794a090e,0x8c007749090e,0x87007549090d,0x7e006f48090c,0x7d006b48080c,0x78006948080b,0x74006647080b,0x6f006447080a,0x66005d460809,0x5d0056450808,0x580053450807,0x4e004a440806,0x4a0047440805,0x440041430805,0x3e003c430704,0x320031420703,0x200020410701,0x3e0700,0x3c0603,0x3a0606,0x390607,0x36050b,0x35050e,0x35040e,0x340410,0x330411,0x330412,0x320413,0x320414,0x320315,0x310316,0x310317,0x120002310318,0x29000b310319,0x10000131021a,0x26000731021b,0x34000b31021c,0x3e000f32021c,0x17000132011d,0x28000433011d,0x32000633011e,0x3b000934011e,0x34001f,0x35001f,0x36001f,0x37001f,0x38001f,0x39001f,0x770037430214,0x7b0040440214,0x770040440213,0x730040440212,0x700040440211,0x6c0040440210,0x68004044020f,0x66004044030d,0x61004044030c,0x5d004044030b]
  | 56 => #[0x54003743030a,0x500037430309,0x4e003e430408,0x400500,0x3f0500,0x3e0501,0x3e0502,0x3d0502,0x3d0503,0x3c0504,0x3a0607,0x390608,0x380609,0x38060a,0x37060a,0x37060b,0x36070c,0x35070d,0x310812,0x310813,0x300813,0x300814,0x2f0814,0x2f0815,0x1400062e0816,0x3000192e0817,0x1f000c2d0817,0x3f00262d0918,0x34001c2c0918,0x4500292c0919,0x4b002c2b091a,0x5100302a091b,0x5900382a0a1b,0x6500412a0a1c,0x5e003b290a1c,0x88005d280c1f,0x8d0061290c1f,0x82005a290c1e,0x88005e2a0c1e,0x8d00652a0d1e,0x9200692b0d1e,0x8700622b0d1d,0x8c00662c0d1d,0x91006a2d0d1d,0x8700642d0d1c,0x90006d2e0e1c,0x8600662e0e1b,0x8b006b2f0e1b,0x8100642f0e1a,0x870068300e1a,0x820066310e19,0x7d0063320e18,0x830068330e18,0x7c0065330f17,0x780062340f16,0x730060350f15,0x6f005d360f14,0x6c005b370f13,0x620053370f12,0x680059380f12,0x600054381011,0x5d0052391010,0x53004839100f,0x5a00503a100f]
  | 57 => #[0x5000473a100e,0x4e00463b100d,0x43003c3b100c,0x4c00453c100c,0x41003b3c100b,0x3500303c100a,0x3700333d1109,0x2a00273d1108,0x1e001c3e1106,0x3e1105,0x3e1104,0x3f1202,0x3f1201,0x3f1200,0x3f1203,0x1600153f1204,0x2400233f1205,0x2f002d3f1206,0x30002e3f1306,0x2e002b3e1307,0x3900363e1308,0x4300403e1309,0x4d00483e130a,0x50004a3c130c,0x5a00533c130d,0x65005d3c140e,0x68005f3b140f,0x7100673b1410,0x6b00613a1410,0x7400693a1411,0x6f0063391411,0x78006b391412,0x7c006e381413,0x860076381414,0x800071371414,0x8a0079371415,0x90007e361516,0x950081351517,0x90007d341517,0x9a0085341518,0x950080331518,0x9f0088331519,0xa4008b32151a,0xa0008731151a,0xaa008f31151b,0xa6008b30151b,0xa8008e30161b,0xb2009630161c,0xae00922f161c,0xb400962e161d,0xb000922d161d,0xb600962c161e,0xb200922b161e,0xbc009a2b161f,0xbb009a2a171f,0xb7009629171f,0xb3009328171f,0xab008e28181e,0xa0008528181d,0xa4008929181d,0x99008029181c,0x9e00852a181c,0x92007b2a181b,0x9900832b191b]
  | 58 => #[0x8e00792b191a,0x82006f2b1919,0x8700742c1919,0x7b006a2c1918,0x81006f2d1918,0x7400642d1917,0x6e005f2e1916,0x6000532e1915,0x6700592f1915,0x59004d2f1914,0x600054301914,0x4d0043311a12,0x46003d321a11,0x33002b321a10,0x2b0023331a0f,0x28001c341a0e,0x24001a351a0d,0x200017351a0c,0x200017361a0c,0x1c0014361a0b,0x170010371a0a,0x3e1b00,0x93008c451c0e,0x9b0093451c0f,0xa20099451c10,0xd000bf451d16,0xd500c3441d17,0xdd00c9441d18,0xea00d2431d1a,0xf000d6421d1b,0xf800dc421d1c,0x10100df3b1e1f,0xfe00dd3a1e1f,0xfb00da391e1f,0xf800d8381e1f,0xf500d5371e1f,0xec00cf371e1e,0x350028381f0a,0x2f0024381f09,0x2a0020391f08,0x23001b391f07,0x23001b3a1f07,0x1c00153a1f06,0x13000e3b1f05,0x800063c1f04,0x3c1f03,0x3d1f03,0x3d1f02,0x3e1f01,0x5500513e1c0a,0x4b00483e1c09,0x40003e3e1c08,0x3400323e1c07,0x2700263e1c06,0x1500143e1c05,0x3e1c04,0x3e1c03,0x3e1c02,0x3f1c01]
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
  k < 3771 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3744 : ∀ i : Fin 27, validPacked (3744+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3771) : validPacked i := by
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
  have hh := validCert_3744 ⟨i-3744,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨109,37,464,16⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050005000400030002000200010000,0x1a00190018001800170016001500140013001200110010000f000f000e000d,0x23002300230022002200210021002100200020001f001f001e001d001c001b,0x28002800270027002700270026002600260026002500250025002400240024,0x2a002b002b002b002b002b002b002b002b002b002a002a002a002900290029,0x31003000300030002f002e002e002e002d002c002c002c002c002c002a002a,0x3b003a00390038003700370036003600350034003400330033003300320032,0x48004700460045004400430042004100400040003f003f003e003e003d003c,0x55005400530052005100510050004f004f004e004d004d004c004b004a0049,0x60005f005f005e005d005c005b005a005a0059005800580057005700560056,0x6b006a00690068006800670066006600650065006400630063006200610061,0x75007500740073007300720072007100700070006f006f006e006d006c006b,0x80007f007f007e007d007d007c007c007b007a007a00790078007800770076,0x85008500840084008400830083008300820082008200810081008100800080,0x8b008b008a008a008a008a0089008900880088008800880087008600850085,0x91009100900090008f008f008e008e008e008d008d008c008c008c008b008b,0x9e009d009c009b009a00990098009800970097009600950094009400930092,0xaa00aa00a900a800a700a600a500a500a400a300a300a200a100a0009f009f,0xb600b600b500b500b400b300b200b200b100b000af00ae00ad00ad00ac00ab,0xc200c100c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00b900b800b7,0xca00c900c900c800c800c700c700c600c600c500c500c400c400c300c300c2,0xd100d000cf00cf00cf00ce00ce00ce00cd00cc00cc00cc00cb00cb00ca00ca,0xd800d800d700d700d600d600d600d500d500d400d300d200d200d200d100d1,0xdf00de00de00de00dd00dd00dd00dc00dc00db00db00db00da00d900d900d8,0xe700e700e600e600e500e400e300e300e200e100e100e100e000e000e000df,0xf100f100f000f000ef00ef00ee00ee00ed00ec00eb00ea00ea00e900e900e8,0xfd00fc00fb00fb00fa00f900f800f700f600f600f500f500f400f300f300f2,0x10901080108010701060105010401030103010201010100010000ff00fe00fe,0x11601150114011301130112011201110110010f010e010d010d010c010b010a,0x1230122012101200120011f011f011e011d011c011b011a011a011901180117,0x12c012c012c012b012a01290128012801280127012701270126012601250124,0x12e012e012e012e012e012e012e012e012e012d012d012d012d012d012d012c,0x1350134013401330133013201310130013001300130012f012f012f012f012e,0x13f013f013e013e013d013d013c013b013b013a013901380138013701360136,0x149014901480147014601450145014401440143014301420142014101410140,0x15601560155015401540153015201510150014f014e014d014d014c014b014a,0x160015f015c015d015d015e015e015e015e015d015c015b015a015901580157,0x16c016b016b016a016901690168016701660165016401640163016301620161,0x17801770177017601760175017401730172017201710170016f016e016d016d,0x18301820182018101800180017f017e017d017d017c017c017b017a01790178,0x18a018901890189018901880188018701870186018601860185018401840183,0x18d018d018d018d018d018c018c018b018b018b018b018a018a018a018a018a,0x1960195019401940193019201920191019101900190018f018f018f018e018d,0x1a101a001a0019f019f019e019d019c019b019a019a01990199019801970196,0x1ad01ac01ab01ab01aa01aa01a901a801a701a601a501a401a301a301a201a1,0x1ba01b901b801b701b601b601b501b401b301b301b201b101b001b001af01ae,0x1c401c401c301c301c201c101c101c001bf01bf01be01bd01bd01bc01bb01bb,0x1ce01ce01cd01cd01cc01cc01cb01cb01ca01ca01c901c801c701c601c601c5,0x1d801d701d601d601d601d501d501d401d401d301d201d201d101d001cf01cf,0x1e001e001e001df01de01dd01dd01dd01dc01dc01db01da01da01d901d801d8,0x1e701e601e501e501e501e401e401e301e301e301e301e201e201e101e101e1,0x1ed01ed01ec01ec01ec01eb01eb01eb01ea01ea01ea01e901e901e801e701e7,0x1f601f501f401f401f301f201f101f101f001f001f001ef01ef01ee01ee01ee,0x200020001ff01fe01fe01fd01fc01fc01fb01fb01fa01f901f801f701f701f6,0x20d020d020c020b020a020a0209020802070206020502050204020302020201,0x21b021a021a02190218021702160215021502140213021202110210020f020e,0x2280227022602260225022502240223022202210220021f021e021e021d021c,0x2300230022f022f022f022e022e022e022d022c022b022b022a022a02290229,0x236023502340234023402340234023402330232023302320231023102310231,0x23b023b023a023a023a02390239023902390238023802380237023702370236,0x24502440244024302420242024102400240023f023e023e023d023d023d023c,0x2500250024f024f024e024d024c024c024b024a024a02490248024702470246,0x25a025902580258025702570256025502550254025402530252025202510251,0x26302630262026102600260025f025e025e025d025c025c025b025a]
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

def localPhase1 : Phase := ⟨109,37,480,32⟩
def refs1 : Array ℕ := #[0x266026502640009000800070007000600050005000400030002000200010000,0x2710270026f026f026e0041026d0043026c026b0046026a0269026902680267,0x27702770277003500350276027602760275027502740274003b0273003d0272,0x279002c002d002d002d002d002f002f002f002f003100310031027802780278,0x27a027b027b027b027b027b027b027b027b027b027a027a027a027a027a027a,0x280027f027f027f027e027d027d027d027c02790279027902790279027a027a,0x28a028902880287028602860285028502840283028302820282028202810281,0x2970296029502940293029202910290028f028f028e028e028d028d028c028b,0x2a402a302a202a102a002a0029f029e029e029d029c029c029b029a02990298,0x2af02ae02ae02ad02ac02ab02aa02a902a902a802a702a702a602a602a502a5,0x2bb02ba02b902b802b802b702b602b602b502b402b302b202b202b102b002b0,0x2c402c402c302c202c202c102c102c102c002c002bf02bf02be02bd02bc02bb,0x2cf02ce02ce02cd02cc02cc02cb02cb02ca02c902c902c802c702c702c602c5,0x2d402d402d302d302d302d202d202d202d102d102d102d002d002d002cf02cf,0x2da02da02d902d902d902d902d802d802d702d702d702d702d602d602d502d4,0x2e102e102e002e002df02df02de02de02de02dd02dd02dc02dc02dc02db02da,0x2ee02ed02ec02eb02ea02e902e802e802e702e702e602e502e402e402e302e2,0x2fa02fa02f902f802f702f602f502f502f402f302f302f202f102f002ef02ef,0x3050305030403040303030203010301030002ff02fe02fe02fd02fd02fc02fb,0x310030f030e030e030d030d030c030b030b030a030903090308030803070306,0x318031703170316031603150315031403140313031303120312031103110310,0x3210320031f031e031e031d031d031d031c031b031b031b031a031a03190318,0x327032703260326032503250325032403240324032303220322032203210321,0x32e032d032d032d032c032c032c032b032b032a032a03290328032803280327,0x33603360335033503340333033203320331033003300330032f032f032f032e,0x3400340033f033f033e033e033d033d033c033b033a03390339033803380337,0x34c034b034a034a034903480347034603450345034403440343034203420341,0x3580357035703560355035403530352035203510350034f034f034e034d034d,0x3650364036303620362036103610360035f035e035d035c035c035b035a0359,0x37203710370036f036f036e036e036d036c036b036a03690369036803670366,0x37b037b037b037a037903780377037703770376037603760375037503740373,0x37e037e037e037e037e037e037e037e037e037d037d037c037c037c037c037b,0x383038203820381038103810380037f037f037f037f037e037e037e037e037e,0x13f013f013e013e013d013d013c013b013b013a013903860386038503840384,0x38a038a03890388038701450145014401440143014301420142014101410140,0x398039703960395039503940393039203910390038f038e038e038d038c038b,0x3a003a0039f039e039e039d039d039d039d039c039b039b01600161039a0399,0x3ad03ac03ac03ab03aa03aa03a903a803a703a603a503a403a303a303a203a1,0x3b903b803b803b703b703b603b503b403b303b303b203b103b003af03ae03ae,0x3c503c403c403c303c203c203c103c003bf03bf03be03bd03bc03bb03ba03b9,0x3cb03ca03ca03ca03ca03c903c903c803c803c703c703c703c603c603c603c5,0x3ce03cd03cd03cd03cd03cc03cc03cc03cc03cc03cc03cb03cb03cb03cb03cb,0x3d703d603d503d503d403d303d303d203d203d103d103d003d003d003cf03ce,0x3e203e103e103e003e003df03de03dd03dc03db03db03da03da03d903d803d7,0x3ee03ed03ec03ec03eb03eb03ea03e903e803e703e603e603e503e403e303e2,0x3fa03f903f803f803f703f603f503f403f303f303f203f103f003f003ef03ef,0x4050405040404040403040204020401040003ff03fe03fd03fd03fc03fb03fb,0x40e040e040d040d040c040c040b040b040a040a040901c90408040704070406,0x1d804160415041504150414041404130413041204110411041001d1040f040f,0x41f01e001e0041e041d041c041c041c041b041b041a041904190418041701d8,0x42401e601e501e501e504230423042204220422042204210421042004200420,0x42901ed01ec01ec01ec04280428042804270427042704260426042504240424,0x1f601f501f401f401f301f3042d042d042c042c042c042b042b042a042a042a,0x200020001ff01fe01fe0434043304330432043204310430042f042e042e01f6,0x20d020d020c020c043a043a0439043804370436043502050204020302020201,0x440043f043f043e043d043c043b0215021502140213021202110210020f020e,0x2280227022602260225022502240223022202210220021f021e021e021d021d,0x2300230022f022f022f022e022e022e022d0443044204420441022a02290229,0x236023502340234023402340234023402330232023302320231023102310231,0x23b023b023a023a023a02390239023902390238023802380237023702370236,0x24502440244024302420242024102400240023f023e023e023d023d023d023c,0x44d044d044c044c044b044a0449044904480447044704460445044404440246,0x25a02590258025802570257025602550255025402540253025202520251044e,0x26302630262026102600260025f025e025e025d025c025c025b025a]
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

def localPhase2 : Phase := ⟨109,37,512,32⟩
def refs2 : Array ℕ := #[0x266026502640009000800070007000600050005000400030002000200010000,0x44f0270026f026f026e0041026d0043026c026b0046026a0269026902680267,0x457045704570284028404560456045604550455045404540453045204510450,0x2790279027c027c027c027c027e027e027e027e028002800280045804580458,0x459027b027b027b027b027b027b027b027b027b027a027a027a027a027a027a,0x45f045e045e045e045d045c045c045c045b045a045a045a045a045a04590459,0x46704660465046404630463044304430462022e022e04610461046104600460,0x4740473047204710470046f046e046d046c046c046b046b046a046a04690468,0x480047f020f047e047d047d047c047b047b047a047904790478047704760475,0x48904880488048704860485048404830483048204810481020c020c020d020d,0x49404930492049104910490048f048f048e048e048d048c048c048b048a048a,0x49d049d049c049b049b049a049a049a04990499049804980497049604950494,0x4a804a704a704a604a504a504a404a404a304a204a204a104a004a0049f049e,0x4ae04ae04ad04ad04ad04ac04ac04ac04ab04ab04ab04aa04aa04aa04a904a8,0x4b504b404b304b304b304b304b204b204b104b104b104b104b004b004af04ae,0x4bc04bc04bb04ba04b904b904b804b804b804b704b704b604b604b604b504b5,0x4c904c804c704c604c504c404c304c304c204c204c104c004bf04bf04be04bd,0x4d604d604d504d404d304d204d104d004cf04ce04ce04cd04cc04cb04ca04ca,0x3ef03ef03f003f003f103f203f303f303f403f503f603f703f803f804d703fa,0x4dc04db04da04d904d804d803e703e903e903ea03eb03eb03ec03ec03ed03ee,0x4e404e304e304e204e204e104e104e004e004df04df04de04de04dd04dd04dc,0x4ec04eb04ea04ea04ea04e904e904e904e804e704e704e604e504e504e404e4,0x4f404f404f304f304f204f104f104f004f004f004ef04ee04ee04ee04ed04ec,0x4fa04f904f904f904f804f804f804f704f704f604f604f604f504f504f504f4,0x502050205010501050004ff04fe04fe04fd04fc04fc04fc04fb04fb04fb04fa,0x50c050c050b050b050a050a0509050905080507050605050505050405040503,0x51805170516051605150514051305120511051105100510050f050e050e050d,0x522052105210520051f051e051d039d039d039d051c051b051b051a05190519,0x52f052e052d052c052c052b052b052a05290528052705260526052505240523,0x53c053b053a0539053905380538053705360535053405330533053205310530,0x54305430543054205410541054005400540053f053f053f053e053e053d053d,0x37e037e037e037e037e037e037e037e037e037d037d037d037d037d037d0543,0x135013401340133013303810380037f037f037f037f037e037e037e037e037e,0x54b054a05490549054805480547054605460545054401380138013701360136,0x55505550554055305520551055105500550054f054f054e054e054d054d054c,0x560055f03a5055e055e055d03a9055c055b03ab055a05590559055805570556,0x569056905680567056703510351035203520566056505650564056305620561,0x57605750575057405730573057205710570056f056e056d056c056c056b056a,0x5820581058105800580057f057e057d057c057c057b057a0579057805770577,0x58e058d058d058c058b058b058a058905880588058705860585058405830582,0x59405930593059305930592059205910591059005900590058f058f058f058e,0x597059705970597059705960596059605960595059505940594059405940594,0x5a105a0059f059f059e059d059d059c059c059b059b059a059a059905980597,0x5ac05ab05ab05aa05aa05a905a805a705a605a505a505a405a405a305a205a1,0x30603070308030803090309030a030b05b0030c05af05af05ae05ae05ad05ac,0x2fb05b102fd02fd02fe02fe02ff030003010301030203030304030403050305,0x5bb05bb05ba05ba05b905b805b805b705b605b605b505b405b405b305b205b2,0x5c505c405c305c305c205c205c105c105c005c005bf05bf05be05bd05bd05bc,0x5ce05cd05cc05cc05cc05cb05cb05ca05ca05c905c805c805c705c705c605c6,0x5d705d605d605d505d405d305d305d305d205d205d105d005d005cf05ce05ce,0x5de05dd05dc05dc05dc05db05db05da05da05da05da05d905d905d805d805d8,0x5e505e505e405e405e405e305e305e305e205e205e205e105e105e005df05de,0x5ed05ec05eb05eb05ea05ea05e905e905e805e805e805e705e705e605e605e6,0x5f805f805f705f605f605f505f405f305f205f205f105f005ef05ee05ee05ed,0x2a502a502a602a6060206020601060005ff05fe05fd05fd05fc05fb05fa05f9,0x60f060e060e060d060c060b060a060906090608060706060605060402a20603,0x61b061a06190619061806180617061606150614061306120611061106100610,0x621062104570457045702830283028306200285061f061f061e061e061d061c,0x237062606250625062506250625062506240623062406230622062206220622,0x23b023b023a023a023a02390239023902390238023802380237023702370237,0x62f062e062e062d062c062c062b062a062a062906280628062706270627023c,0x2500250024f024f024e024d024c024c024b024a024a02490248024702470630,0x25a025902580258025702570256025502550254025402530252025202510251,0x26302630262026102600260025f025e025e025d025c025c025b025a]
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

def localPhase3 : Phase := ⟨109,37,544,32⟩
def refs3 : Array ℕ := #[0x6360635004d06340633004f004f063200510051063100540055005500560057,0x44f064106400640063f063e063d063c063b063a06390638004800480637004b,0x22f045704570284028404560456045604550455045404540453045204510450,0x45a045a045b045b045b045b045d045d045d045d045f045f045f064206420642,0x645064406440643064306430643064306430643045904590459045904590459,0x64b064a064a064a064906480648064806470646064606460646064606450645,0x6550654065306520651065106500650064f064e064e064d064d064d064c064c,0x66206610660065f065e065d065c065b065a065a065906590658065806570656,0x66f066e066d066c066b066b066a066906690668066706670666066506640663,0x67a067906790678067706760675067406740673067206720671067106700670,0x686068506840683068306820681068106800680067f067e067e067d067c067b,0x68f068f068e068d068d068c068c068c068b068b068a068a0689068806870686,0x69a069906990698069706970696069606950694069406930692069206910690,0x6a006a0069f069e069e069d069d069d069c069c069c069b069b069b069a069a,0x6a606a606a506a506a506a406a306a306a206a206a206a206a106a106a006a0,0x6ad06ad06ac06ac06ab06ab06aa06a906a906a806a806a706a706a706a606a6,0x6ba06b906b806b706b606b506b406b406b306b306b206b106b006b006af06ae,0x6c706c706c606c506c406c306c206c206c106c006c006bf06be06bd06bc06bb,0x6d306d306d206d206d106d006cf06ce06cd06cc06cb06cb06ca06ca06c906c8,0x6df06de06dd06dd06dc06dc06db06da06da06d906d806d706d606d606d506d4,0x6e706e606e606e506e506e406e406e306e306e206e206e106e106e006e006df,0x6ee06ed06ec06ec06ec06eb06eb06eb06ea06e906e906e906e806e806e706e7,0x6f606f606f506f506f406f306f306f206f206f206f106f006f006f006ef06ee,0x6fc06fb06fb06fb06fa06fa06fa06f906f906f806f806f806f706f706f706f6,0x704070407030703070207010700070006ff06fe06fe06fe06fd06fd06fd06fc,0x70e070e070d070d070c070c070b070b070a0709070807070707070607060705,0x71a07190718071807170716071507140713071307120712071107100710070f,0x725072407240723072207210720071f071f071f071e071d071d071c071b071b,0x73207310730072f072f072e072e072d072c072b072a07290729072807270726,0x53c053b053a0539053905380538053705360535053407360736073507340733,0x37b037b037b037a03790541054005400540053f053f053f053e053e053d053d,0x12e012f012f012f012f012f012f012f012f07370737037c037c037c037c037b,0x73d073c073c073b073b073a07390738073807380738012e012e012e012e012e,0x748074707460746074507450744074307430742074107400740073f073e073e,0x75107510750074f074e074d074d074c074c074b074b074a074a07490749017b,0x75c075b056e075a075a07590572075807570574075607550755075407530752,0x765076507640763076301020102010301030762076107610760075f075e075d,0x772077107710770076f076f076e076d076c076b076a07690768076807670766,0x77e077d077d077c077c077b077a077907780778077707760775077407730773,0x78a0789078907880787078707860785078407830782078207810780077f077e,0x7910790079007900790078f078f078e078e078d078d078d078c078b078b078a,0x793079307930793079307920792079207920792079207910791079107910791,0x79c079b079a079a079907980798079707970796079607950795079507940793,0x7a707a607a607a507a507a407a307a207a107a007a0079f079f079e079d079c,0x7ae07ad00ba00ba00bb00bb00bc00bd07ac00be07ab07ab07aa07a907a807a7,0xab07b107b007b000af00af00b000b100b200b200b300b400b500b500b607af,0x7bc07bb07ba07ba07b907b807b807b707b607b607b507b407b407b307b207b2,0x7c607c507c407c407c307c307c207c207c107c107c007c007bf07be07be07bd,0x7cf07ce07cd07cd07cd07cc07cc07cb07cb07ca07c907c907c807c807c707c7,0x7d807d807d807d707d607d507d507d507d407d407d307d207d207d107d007cf,0x7df07de07dd07dd07dd07dc07dc07db07db07db07db07da07da07d907d907d9,0x7e607e607e507e507e507e407e407e307e207e207e207e107e107e007df07df,0x7ee07ed07ec07ec07eb07eb07ea07ea07e907e907e907e807e807e707e707e7,0x7f807f807f707f607f607f507f407f407f307f307f207f107f007ef07ef07ee,0x804080408030803080208020801080007ff07fe07fd07fd07fc07fb07fa07f9,0x81108100810080f080e080d080c080b080b080a080908080807080600530805,0x81d081c081b081b081a081a0819081808170816081508140813081308120812,0x621062104570457045702830283028306200285061f061f061e061e061d061d,0x82308220821082108210821082108210820081f0820081f081e081e081e0622,0x827082708260826082608250825082508250824082408240823082308230823,0x62f062e062e062d062c062c062b062a062a0629062806280627062706270828,0x2500250024f024f024e024d024c024c024b024a024a02490248024702470630,0x25a025902580258025702570256025502550254025402530252025202510251,0x570000026302630262026102600260025f025e025e025d025c025c025b025a]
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

def localPhase4 : Phase := ⟨109,37,576,32⟩
def refs4 : Array ℕ := #[0x8290635004d06340633004f004f063200510051063100540055005500560057,0x832083108300830082f0290082e0292082d082c0295082b02970297082a029a,0x83808380838046204620837083708370836083608350835028a0834028c0833,0x646064606470647064706470649064906490649064b064b064b083908390839,0x83b083a083a083a083a083a083a083a083a0644064506450645064506450645,0x841084008400840083f083e083e083e083d083c083c083c083c083c083b083b,0x84b084a08490848084708470846084608450844084408430843084308420842,0x858085708560855085408530852085108500850084f084f084e084e084d084c,0x865086408630862086108610860085f085f085e085d085d085c085b085a0859,0x86f086e086e086d086c086b086a0869086908680867086700ae00ae00ad0866,0x87b087a08790878087808770876087608750875087408730873087208710870,0x884088408830882088208810881088108800880087f087f087e087d087c087b,0x88f088e088e088d088c088b088a088a08890888088808870886088601d50885,0x8950895089408940894089308930892089108910891089008900890088f088f,0x89b089b089a089a089a089a0899089908980898089808970896089608950895,0x8a308a308a208a108a008a0089f089f089f089e089e089d089d089d089c089b,0x8b108b008af08ae08ad08ac08ab08aa08a908a908a808a708a608a608a508a4,0x8bd08bd08bc08bb08ba08b908b808b808b708b608b608b508b408b308b208b2,0x8c808c808c708c708c608c508c408c408c308c208c108c108c008c008bf08be,0x8d308d208d108d108d008d008cf08ce08ce08cd08cc08cc08cb08cb08ca08c9,0x8db08da08da08d908d908d808d808d708d708d608d608d508d508d408d408d3,0x8e108e008df08df08df08de08de08de08dd017f017f017f08dc08dc08db08db,0x8e908e908e808e808e708e608e608e508e508e508e408e308e308e308e208e1,0x8f008ef08ef08ef08ee08ee08ee08ed08ed08ec08ec08eb08ea08ea08ea08e9,0x8f808f808f708f708f608f508f408f408f308f208f208f208f108f108f108f0,0x9020902090109010900090008ff08ff08fe08fd08fc08fb08fb08fa08fa08f9,0x90d090c090b090b090a090a0909090809070907090609060905090409040903,0x725072407240723072207210720071f071f071f071e09100910090f090e090e,0x52f052e052d052c052c072e072e072d072c072b072a07290729072807270726,0x372091809170916091609150915091409130912091105330533053205310530,0x12c012c012c012b012a091c091b091b091b091a091a091a0919091903730373,0x91f091e091e091e091e091e091e091e091e091d091d012d012d012d012d012c,0x9240923092309220922092209210920092009200920091f091f091f091f091f,0x92e092d092c092c092b092b092a092909290928092709260926018409250925,0x93809380937093609350934093409330933093209320931093109300930092f,0x9430942076a094109410940076e093f093e0770093d093c093c093b093a0939,0x94d094d094c094b094b094a094a094a094a0949094809480947094609450944,0x9590958095809570956095609550954095309520951095109500950094f094e,0x9650964096409630963096209610960095f095f095e095d095c095b095a095a,0x97109700970096f096e096d096c096b096a096a096909690968096709660965,0x977097609760976097609750975097409740973097309730972097209720971,0x979097909790979097909780978097809780978097809770977097709770977,0x9830982098109810980097f097f097e097e097d097d097c097c097b097a0979,0x98e098d098d098c098c098b098a098909880987098709860986098509840983,0x9990998099709970996099609950994099309920991099109900990098f098e,0x9a208650866086609a109a109a0099f099e099e099d099c099b099b099a099a,0x858085809ab09ab09aa09a909a909a809a709a709a609a509a509a409a309a3,0x9b409b409b309b309b209b209b109b109b009b009af09af09ae09ad09ad09ac,0x9be09bd09bc09bc09bc09bb09bb09ba09ba09b909b809b709b609b609b509b5,0x9c709c709c709c609c509c409c409c309c209c209c109c009c009bf09be09be,0x9ce09cd09cc09cc09cc09cb09cb09ca09ca09ca09ca09c909c909c809c809c8,0x9d409d409d309d309d309d209d209d209d109d109d109d009d009cf09ce09ce,0x9dc09db09da09da09d909d909d809d809d709d709d709d609d609d509d509d5,0x9e609e609e509e409e409e309e209e209e109e109e009df09de09dd09dd09dc,0x5600560057005709f009f009ef09ee09ed09ec09eb09eb09ea09e909e809e7,0x81108100810080f080e080d080c080b080b080a0809080808070806005309f1,0x9fd09fc09fb09fb09fa09fa09f909f809f709f609f509f409f309f309f20812,0xa020a020277027702770034003400340a0100360a000a0009ff09ff09fe09fe,0x82308220821082108210821082108210820081f0820081f081e081e081e081e,0x827082708260826082608250825082508250824082408240823082308230823,0x62f062e062e062d062c062c062b062a062a0629062806280627062706270828,0x44d0250024f024f024e024d024c024c024b024a024a02490248024702470630,0xa0b0a0a0a090a090a080a080a070a060a060a050a050a040a030a03044e044e,0x570057005800580059005a005b005b005c0a0f0a0f0a0e0a0d0a0d0a0c0a0b]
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

def localPhase5 : Phase := ⟨109,37,608,16⟩
def refs5 : Array ℕ := #[0x8290635004d06340633004f004f063200510051063100540055005500560057,0x832083108300830082f0290082e0292082d082c0295082b02970297082a029a,0x838083808380a110a110a100a1008370836083608350835028a0834028c0833,0x83c064606470647064706470649064906490649064b064b064b083908390839,0x83b083a083a083a083a083a083a083a083a083a083b083b083b083b083b083b,0x841084008400840083f0a140a140a140a130a120a120a120a12083c083b083b,0x84b00930a16009100900090008f008f008e0a150a1508430843084308420842,0x7bc0a1f0a1e0a1d0a1c0a1b0a1a0a190a180a180a17084f084e084e084d084c,0xa240a2300ab07b20a220a2207b40a210a2107b607b7085d085c085b085a0a20,0xa2d0a2c0a2c0a2b0a2a0a290a280a270a270a260a25086700ae00ae00ad00ad,0x87b0a350a340a330a330a320a310a310a300a300a2f0a2e0a2e087208710871,0xa3e0a3e0a3d0a3c0a3c0a3b0a3b0a3b0a3a0a3a0a390a390a380a370a36087b,0xa490a480a480a470a46088c0a450a450a440a430a430a420a410a410a400a3f,0xa4f0a4f0a4e0a4e0a4e0a4d0a4d0a4d0a4c0a4b0a4b0a4a0a4a0a4a0a490a49,0xa55089c0a540a540a540a540a530a530a520a520a520a520a510a500a4f0a4f,0xa5c0a5c0a5b0a5b0a5a0a590a580a580a580a570a570a560a560a560a550a55,0xa690a680a670a660a650a640a630a630a620a620a610a600a5f0a5f0a5e0a5d,0xa760a760a750a740a730a720a710a710a700a6f0a6f0a6e0a6d0a6c0a6b0a6a,0xa7a0a7a0109010901080a790106010601040a7801020102010101010a7700ff,0xa800a7f01150a7e0a7d0a7d0113011201120a7c01100110010e010e010d0a7b,0xa880a870a870a860a860a850a850a840a840a830a830a820a820a810a810a80,0xa8f0a8e0a8d0a8d0a8d0a8c0a8c0a8c0a8b0a8a0a8a0a8a0a890a8907460a88,0xa960a960a950a950a940a940a940a930a930a920a910a900a900a900a8f0a8f,0xa9d0a9c0a9c0a9c0a9b0a9a0a9a0a990a990a980a980a980a970a970a970a96,0xaa60aa60aa50aa50aa40aa30aa20aa20aa10aa00aa00a9f0a9e0a9e0a9e0a9d,0x9020902090109010900090008ff08ff08fe08fd08fc0aa90aa90aa80aa80aa7,0x71a0719071807180717090a0909090809070907090609060905090409040903,0x5220aaf0aaf0aae0aad0aac0aab015e015e015e0aaa071d071d071c071b071b,0x36503640363036203620ab70ab70ab60ab50ab40ab30ab20ab20ab10ab00523,0x1230abf0abe0abd0abd0abc0abc0abb0aba0ab90ab803690369036803670366,0xac60ac60ac60ac50ac40ac40ac30ac20ac20ac10ac10ac10ac00ac001240124,0x18b0ac90ac90ac90ac90ac90ac90ac90ac90ac80ac80ac80ac80ac70ac70ac6,0xacd0acc0acc0acb0acb0acb0aca018a018a018a018a018b018b018b018b018b,0xad80ad70ad60ad60ad50ad50ad40ad30ad30ad20ad10ad00ad00acf0ace0ace,0xae20ae20ae10ae00adf0ade0ade0add0add0adc0adc0adb0adb0ada0ada0ad9,0xaed0aed0aec0aeb0aeb0aea09550ae90ae809570ae70ae60ae60ae50ae40ae3,0xaf50af50af40af30af301b601b601b601b60af30af20af20af10af00aef0aee,0xb010b000b000aff0afe0afe0afd0afc0afb0afa0af90af90af80af80af70af6,0xb0d0b0c0b0c0b0b0b0b0b0a0b090b080b070b070b060b050b040b030b020b02,0xb180b170b170b160b150b150b140b130b120b120b110b110b100b0f0b0e0b0d,0xb1f0b1e0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1a0b1a0b1a0b190b190b190b18,0xb210b210b210b210b210b200b200b200b200b200b200b1f0b1f0b1f0b1f0b1f,0xb2a0b290b280b280b270b260b260b250b250b240b240b230b230b230b220b21,0xb350b340b340b330b330b320b310b300b2f0b2e0b2e0b2d0b2d0b2c0b2b0b2a,0x2020201020002000b3e0b3d0b3c0b3b0b3a0b390b380b380b370b370b360b35,0x20f0480020d0b40020b020b0b3f020a02090209020702060205020502040204,0xb470b470b460b460b450b440b440b430b420b420b41047c047c0212047e047e,0xb500b500b4f0b4f0b4e0b4e0b4d0b4d0b4c0b4c0b4b0b4b0b4a0b490b490b48,0xb590b580b570b570b570b560b560b550b550b540b530b530b520b520b510b51,0xb610b610b610b600b5f0b5e0b5e0b5e0b5d0b5d0b5c0b5b0b5b0b5a0b590b59,0xb690b680b670b670b670b660b660b650b650b650b650b640b640b630b630b62,0xb6f0b6f0b6e0b6e0b6e0b6d0b6d0b6d0b6c0b6c0b6c0b6b0b6b0b6a0b690b69,0xb780b770b760b760b750b750b740b740b730b730b730b720b720b710b710b70,0xb820b820b810b800b800b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7a0b790b790b78,0x10001000000000b8c0b8c0b8b0b8a0b890b880b870b870b860b850b840b83,0xb9a0b990b990b980b970b960b950b940b940b930b920b910b900b8f0b8e0b8d,0xba60ba50ba40ba40ba30ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9c0b9b0b9b,0xbad0bad0023002300230bac0bac0bac0bab0baa0ba90ba90ba80ba80ba70ba7,0xbb30bb20bb10bb10bb10bb10bb10bb10bb00baf0bb00baf0bae0bae0bae0bae,0x8270827082608260826082508250825082508240824082408230bb30bb30bb3,0x62f062e062e062d062c062c062b062a062a0629062806280627062706270828,0x2500250024f024f024e024d024c024c024b024a024a02490248024702470630,0xa0b025902580258025702570256025502550254025402530252025202510251,0x570057005800580059005a005b005b005c0a0f0a0f0a0e0a0d0a0d0a0c0a0b]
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

def localPhase6 : Phase := ⟨109,37,624,16⟩
def refs6 : Array ℕ := #[0x8290bba029c0bb90bb8029e029e0bb702a002a00bb60bb50bb40bb408040803,0xbbf0bbe0bbd0bbd0bbc046d0bbb0292082d082c0295082b02970297082a029a,0xbc4083808380a110a110a100a100a100bc30bc30bc20bc204670bc104690bc0,0x83c083c083d083d083d083d0bc70bc70bc70bc70bc60bc60bc60bc50bc50bc5,0xbc80bc90bc90bc90bc90bc90bc90bc90bc90bc90bc80bc80bc8083b083b083b,0xbcf0bce0bce0bce0bcd0bcc0bcc0bcc0bcb0bca0bca0a120a120a120bc80bc8,0xbd90bd80bd70bd60bd50bd50bd40bd40bd30bd20bd20bd10bd10bd10bd00bd0,0x7bb0be50be40be30be20be10be00bdf0bde0bde0bdd0a170bdc0bdc0bdb0bda,0x7b10bef0bee0bed0bec0bec0beb0bea0bea0be90be807b707b807b90be70be6,0xbf90bf80bf80bf70bf60bf50bf40bf30bf30bf20bf10bf10bf000af07b007b0,0xc050c040c030c020c020c010c000c000bff0bff0bfe0bfd0bfd0bfc0bfb0bfa,0xc0e0c0e0c0d0c0c0c0c0c0b0c0b0c0b0c0a0c0a0c090c090c080c070c060c05,0xc190c180c180c170c160c160c150c150c140c130c130c120c110c110c100c0f,0xc200c1f0c1e0c1e0c1e0c1d0c1d0c1d0c1c0c1c0c1c0c1b0c1b0c1a0c190c19,0xc260c260c250c250c250c240c230c230c220c220c220c220c210c210c200c20,0xc2c0c2c0c2b0c2b0c2a0c2a0c290c290c290c280c280c270c270c270c260c26,0xc390c380c370c360c350c340c330c330c320c320c310c300c2f0c2f0c2e0c2d,0xc450c450c440c430c420c410c400c400c3f0c3e0c3e0c3d0c3c0c3b0c3a0c3a,0xc510c510c500c4f0c4e0c4d0c4c0c4c0c4b0c4a0c490c490c480c480c470c46,0xc5c0c5b0c5a0c5a0c590c590c580c570c570c560c550c550c540c540c530c52,0xc640c630c630c620c620c610c610c600c600c5f0c5f0c5e0c5e0c5d0c5d0c5c,0xc6b0c6a0c690c690c690c680c680c680c670c660c660c660c650c650c640c64,0xc730c730c720c720c710c700c700c6f0c6f0c6f0c6e0c6d0c6d0c6d0c6c0c6b,0xc7a0c790c790c790c780c780c780c770c770c760c760c750c740c740c740c73,0xaa60aa60aa50aa50aa40aa30aa20aa20aa10aa00aa00aa00c7b0c7b0c7b0c7a,0xc7e0c7e0c7d0c7d0c7c090008ff08ff08fe08fd08fc0aa90aa90aa80aa80aa7,0xc850c840c830c8307160716071507140713071307120c820c810c800c800c7f,0xc8e0c8d0c8d0c8c0c8b0c8a0c89039d039d039d051c0c880c880c870c860c86,0xc960c950c940c930c93036103610360035f035e035d0c920c920c910c900c8f,0xca10ca00c9f0c9e0c9e0c9d0c9d011e011d0c9c0c9b0c9a0c9a0c990c980c97,0xcaa0ca90ca90ca80ca70ca70ca60ca60ca60ca50ca50ca50ca40ca30ca20ca2,0x18c018c018c018c018c018c018c018b018b0cab0cab0cab0cab0cab0cab0caa,0xcb00caf0caf0cae0cae0cae0cad0cac0cac0cac0cac018c018c018c018c018c,0xcb90cb904e404e40cb80cb70cb60cb50cb50cb40cb30cb20cb2058f0cb10cb1,0xcc20cc20cc10cc00cbf0cbe0cbe0cbd0cbd0cbc0cbc0cbb0cbb0cba0cba0781,0xcce0cce0af90ccd0ccd0ccc0ccb0cca0cc90cc80cc70cc60cc60cc50cc40cc3,0xcd40cd40cd30cd20cd203f703f703f603f60cd10af40af40af50af60cd00ccf,0xce10ce00ce00cdf0cde0cde0cdd0cdc0cdb0cda0cd90cd80cd70cd70cd60cd5,0xced0cec0cec0ceb0ceb0cea0ce90ce80ce70ce70ce60ce50ce40ce30ce20ce2,0xcf80cf70cf70cf60cf50cf50cf40cf30cf20cf20cf10cf10cf00cef0cee0ced,0xcfe0cfd0cfd0cfd0cfd0cfc0cfc0cfb0cfb0cfa0cfa0cfa0cf90cf90cf90cf8,0xd000d000d000d000d000cff0cff0cff0cff0cff0cff0cfe0cfe0cfe0cfe0cfe,0xd090d080d070d070d060d050d050d040d040d030d030d020d020d020d010d00,0xd140d130d130d120d120d110d100d0f0d0e0d0d0d0d0d0c0d0c0d0b0d0a0d09,0xd1e0d1d0d1c02000b3e0b3e0d1b0d1a0d190d180d170d170d160d160d150d14,0x20f0480020d020d020c020c0d20043a0439043904370436043504350d1f0d1f,0x47404740d250d250477047804780479047a047a0d240d230d230d220d21047e,0xd2b0d2b0d2a0d2a0d290d290d280d280d270b4c0b4b0b4b0b4a0b490b490d26,0xb590b580b570b570b570b560b560b550b550d2f0d2e0d2e0d2d0d2d0d2c0d2c,0xd380d380d380d370d360d350d350d350d340d340d330d320d320d310d300b59,0xb690b680b670b670b670b660b660b650b650b650b650b640b640b630b630b63,0xd3f0d3f0d3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3c0d3b0d3b0d3a0d390b69,0xb780b770b760b760b750b750b740b740b730b730b730b720b720b710b710b71,0xb820b820b810b800b800b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7a0b790b790b78,0xd410d410d4000000b8c0b8c0b8b0b8a0b890b880b870b870b860b850b840b83,0xb9a0b990b990d4d0d4c0d4b0d4a0d490d490d480d470d460d450d440d430d42,0xba60ba50ba40ba40ba30ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9c0b9b0b9b,0xbad0bad0023002300230bac0bac0bac0bab0baa0ba90ba90ba80ba80ba70ba7,0x82308220821082108210821082108210820081f0820081f081e0bae0bae0bae,0x827082708260826082608250825082508250824082408240823082308230823,0x62f062e062e062d062c062c062b062a062a0629062806280627062706270828,0x44d0250024f024f024e024d024c024c024b024a024a02490248024702470630,0xa0b0a0a0a090a090a080a080a070a060a060a050a050a040a030a03044e044e,0x8030057005800580059005a005b005b005c0a0f0a0f0a0e0a0d0a0d0a0c0a0b]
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

def localPhase7 : Phase := ⟨109,37,640,16⟩
def refs7 : Array ℕ := #[0xd520d5104790d500d4f0d4e0d4e0bb702a002a00bb60bb50bb40bb408040803,0xd550bbe0bbd0bbd0bbc046d0bbb046f0d540d5304720d26047404740d250477,0xbc40bc40bc4064f064f0d5a0d5a0d5a0d590d590d580d5806550d5706570d56,0xa120a120a130a130a130a13083f083f083f083f0841084108410bc50bc50bc5,0xd5b0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5c0d5b0bc80bc80bc80bc80bc8,0xd620d610d610d610d600d5f0d5f0d5f0d5e0d5d0d5d0bca0bca0bca0d5b0d5b,0xd680d670d6602e102e002e002df02df02de0d650d650d640d640d640d630d63,0xd750d740d730d720d710d700d6f0d6e0d6d0d6d0d6c0bdd0d6b0d6b0d6a0d69,0xd7e0d7d0d7c0d7b0d7a0d7a05b40d790d7905b605b705b705b80d780d770d76,0xd880d870d870d860d850d840d830d820d820d810d800d8002fe02fe02fd0d7f,0xd910d900d8f0d8e0d8e0d8d0d8c0d8c0d8b0d8b0d8a0cde0cde0cdd0d890d89,0xd9b0d9b0d9a0d990d990d980d980d980d970d960d950d950d940d930d920d91,0xda70da60da60da50da40da40da30da30da20da10da10da00d9f0d9e0d9d0d9c,0xdac0dac0dab0dab0dab0daa0daa0daa0da90da90da90da80da80da80da70da7,0xdb20db20db10db10db10db10db00db00daf0daf0daf0dae0dad0dad0dac0dac,0xdba0dba0db90db90db80db70db60db60db60db50db50db40db40db40db30db2,0xdc80dc70dc60dc50dc40dc30dc20dc20dc10dc00dbf0dbe0dbd0dbd0dbc0dbb,0xdd50dd50dd40dd30dd20dd10dd00dd00dcf0dce0dce0dcd0dcc0dcb0dca0dc9,0xdd90dd90358035803570dd80355035503530dd703510351035003500dd6034e,0xddf0dde036403640ddd0ddc0c93036103610ddb035f035f035d035d035c0dda,0xde70de60de60de50de50de40de40de30de30de20de20de10de10de00de00ddf,0xdee0ded0dec0dec0dec0deb0deb0deb0dea0de90de90de90de80de805490de7,0xdf40df40df30df30df20df20df20df10df10df10df00def0def0def0dee0dee,0xc7a0c790c790c790c780c780c780c770c770c760c760c760df50df50df50df4,0x8f808f808f708f708f60aa30aa20aa20aa10aa00aa00aa00c7b0c7b0c7b0c7a,0x70e0dfc0dfb0dfb0dfa0dfa0df90df90df80df70df608fb08fb08fa08fa08f9,0x518051705160516051505150e020e010e000e000dff0dff0dfe0dfd0dfd070f,0x3580e090e090e080e070e060e050e040e040e040e03051b051b051a05190519,0x116011501140e110e110e100e100e0f0e0e0e0d0e0c0e0b0e0b0e0a0dd90359,0xe1b0e1a0e190e180e180e170e170e160e150e140e130e120e12011901180117,0x18f018f018f0e220e210e210e200e1f0e1f0e1e0e1e0e1e0e1d0e1d0e1c0e1c,0xe2303cc03cc03cc03cc03cc03cc03cc03cc03cd03cd018d018d018d018d018f,0xe290e280e280e270e270e260e250e240e240e240e240e230e230e230e230e23,0xe330e330e320e320e310e310e300e2f0e2f0e2e0e2d0e2c0e2c0e2b0e2a0e2a,0xe3d0e3d0e3c0e3b0e3a0e390e390e380e380e370e370e360e360e350e350e34,0xe480e480cd80e470e470e460afd0e450e440e430e420e410e410e400e3f0e3e,0xe4e0e4e0e4b0e4c0e4c0e4d0e4d0e4d0e4d0e4c0e4b0cd30cd40cd50e4a0e49,0xe590e580e580e570bfd0bfd0bfc0e560e550e540e530e530e520e510e500e4f,0xe650e640e640e630e630e620e610e600e5f0e5f0e5e0e5d0e5c0e5b0e5a0e5a,0xe710e700e700e6f0e6e0e6d0e6c0e6b0e6a0e6a0e690e690e680e670e660e65,0xe770e760e760e760e760e750e750e740e740e730e730e730e720e720e720e71,0xe790e790e790e790e790e780e780e780e780e780e780e770e770e770e770e77,0xe820e810e800e800e7f0e7e0e7e0e7d0e7d0e7c0e7c0e7b0e7b0e7b0e7a0e79,0xe8c0e8b0e8b0d120d120e8a0e890e880e870e860e860e850e850e840e830e82,0xd1e0d1d0d1c0d1c0e940e940e930e920e910e900e8f0e8f0e8e0e8e0e8d0e8c,0x2a202a402a502a502a602a60e9506020601060105ff05fe05fd05fd05fc0d1f,0x2970297082a082a029a029b029b029c029d047a0d240d230d230d220d210d21,0xd2b0d2b0d2a0d2a0d290d290d280d280d270d270e980e980e970e960e96082b,0xd300e9e0e9d0e9d0e9d0e9c0e9c0446044604450e9b0e9b0e9a0e9a0e990d2c,0xd380d380d380d370d360d350d350d350d340d340d330d320d320d310d300d30,0xd390ea40ea30ea30ea30ea20ea20ea10ea10ea10ea10ea00ea00e9f0e9f0b63,0xd3f0d3f0d3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3c0d3b0d3b0d3a0d390d39,0xb780b770b760b760b750b750b740b740b730b730b730b720b720b710b710b71,0xea60ea60ea50b800b800b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7a0b790b790b78,0xd410d410d400d400eb00eb00eaf0eae0ead0eac0eab0eab0eaa0ea90ea80ea7,0xb9a0b990b990d4d0d4c0d4b0d4a0d490d490d480d470d460d450d440d430d42,0xba60ba50ba40ba40ba30ba30ba20ba10ba00b9f0b9e0b9d0b9c0b9c0b9b0b9b,0xa020a020277027702770034003400340a0100360a000a0009ff0ba80ba70ba7,0x82308220821082108210821082108210820081f0820081f081e081e081e081e,0x827082708260826082608250825082508250824082408240823082308230823,0x245062e062e062d062c062c062b062a062a0629062806280627062706270828,0x44d044d044c044c044b044a0449044904480447044704460445044404440246,0xeb10a0a0a090a090a080a080a070a060a060a050a050a040a030a03044e044e,0x80308030eba0eba0eb90eb80eb70eb70eb60eb50eb50eb40eb30eb30eb20eb1]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((576:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((512:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((480:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((464:ℝ)*(Real.pi/1024)) ((480:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((480:ℝ)*(Real.pi/1024)) ((512:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((544:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((512:ℝ)*(Real.pi/1024)) ((544:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((544:ℝ)*(Real.pi/1024)) ((576:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((624:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((624:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((608:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((576:ℝ)*(Real.pi/1024)) ((608:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((608:ℝ)*(Real.pi/1024)) ((624:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((640:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((624:ℝ)*(Real.pi/1024)) ((640:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
