import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
def localGrid : Grid := ⟨2048,64,64,48,2048⟩
def localCaps : ℕ → ℚ
| 2 => 425/1000
  | 3 => 271/1000
  | 4 => 660/1000
  | 5 => 853/1000
  | 7 => 1000/1000
  | _ => 0

set_option maxRecDepth 60000 in
def packedRows : ℕ → Array ℕ
  | 0 => #[0x3f2c00,0x402c00,0xf000f402c01,0x390039412c02,0x3f003f412c03,0x570056422c04,0x5c005b422c05,0x6f006e432c06,0x750073432c07,0x850083442c08,0x8b0089442d09,0x9a0097452d0a,0xa800a5462d0b,0xae00aa462d0c,0xbb00b6472d0d,0xc100bc472d0e,0xc800c2482d0e,0xce00c7482d0f,0xda00d3492d10,0xdf00d8492d11,0xeb00e24a2d12,0xf600ed4b2d13,0xf700ed4b2e13,0x10200f74c2e14,0x10700fc4c2e15,0x11201064d2e16,0x118010a4d2e17,0x12201144e2e18,0x12d011d4f2e19,0x1370126502e1a,0x13d012a502e1b,0x1470133512e1c,0x150013b522e1d,0x1570140522f1e,0x15b0144532f1e,0x1610148532f1f,0x16a0150542f20,0x1740158552f21,0x17d015f562f22,0x1870167572f23,0x18c016b572f24,0x190016e582f24,0x1960172582f25,0x19f0178592f26,0x1a901815a3027,0x1b201875b3028,0x1b8018b5b3029,0x1bb018e5c3029,0x1c401945d302a,0x1ca01975d302b,0x1d3019d5e302c,0x1db01a35f302d,0x1e401a860302e,0x1ea01ab60302f,0x1ee01b061312f,0x1f401b3613130,0x1f601b2623030,0x1f701b5623130,0x1fd01b8623131,0x20601bd633132,0x20e01c1643133,0x21701c6653134,0x21f01ca663135,0x22501cc663136]
  | 1 => #[0x22801ce673136,0x22f01d3673237,0x23201d5683237,0x23801d7683238,0x23a01d9693238,0x24001da693239,0x24901de6a323a,0x24f01df6a323b,0x25101e16b323b,0x25901e66b333c,0x25701e26b323c,0x25b01e76c333c,0x26101e96c333d,0x26701ea6c333e,0x26901eb6d333e,0x27101f16d343f,0x26f01ed6d333f,0x26f01f06c343f,0x26d01ef6b343f,0x26f01f36b353f,0x26601f16a353e,0x26401ef69353e,0x25b01ec68353d,0x25901eb67353d,0x25301e967353c,0x25101e866353c,0x24a01e566353b,0x24a01e765363b,0x24101e364363a,0x23e01e263363a,0x23801df633639,0x23601dd623639,0x22f01db623638,0x22d01d9613638,0x22601d6613637,0x22401d4603637,0x21b01cf5f3636,0x21501cc5f3635,0x21201ca5e3635,0x20f01c85d3635,0x20901c45d3634,0x20a01c75d3734,0x20101c15c3733,0x1f801bb5b3732,0x1f501b95a3732,0x1ef01b55a3731,0x1e501af593730,0x1e301ac583730,0x1dc01a858372f,0x1d301a257372e,0x1c9019b56372d,0x1c0019455372c,0x1b9019055372b,0x1b6018d54372b,0x1b0018854372a,0x1ad018553372a,0x1a60181533729,0x19d017b523828,0x1920171513727,0x1930173513827,0x189016b503826,0x1830166503825,0x179015d4f3824,0x16f01554e3823]
  | 2 => #[0x16801504e3822,0x164014c4d3822,0x15e01474d3821,0x153013e4c3820,0x14c01384c381f,0x14801354b381f,0x142012f4b381e,0x13701254a381d,0x13001204a381c,0x125011649381b,0x11e011049381a,0x11a010c48381a,0x1130106483819,0x10800fc473918,0x10100f6473917,0xf900ef473816,0xf500eb463916,0xee00e4463915,0xe100d9453914,0xda00d2453913,0xd300cc453912,0xc500bf443911,0xbe00b9443910,0xb700b244390f,0xb000ab43390f,0xa800a443390e,0xa1009d43390d,0x91008e42390c,0x8a008742390b,0x82007f42390a,0x6f006d413909,0x670065413908,0x5f005e413907,0x570056413906,0x4f004e413905,0x3c003c403905,0x320031403904,0x270027403903,0x270027403a03,0x1c001c403a02,0xf000f403901,0xf000f403a01,0x403a00,0x3f3a00,0x3f3a01,0x3f3a02,0x3f3a03,0x3f3a04,0x1b001a3f3a05,0x2d002c3f3a06,0x3b003a3f3a07,0x4800463f3a08,0x5300513f3a09,0x5e005b3f3a0a,0x6800653f3a0b,0x72006f3f3a0c,0x7c00783f3a0d,0x8500813f3a0e,0x8e00893f3a0f,0x9700923f3a10,0xa0009a3f3a11,0xa900a23f3a12,0xb200aa3f3a13,0xc200ba403a14]
  | 3 => #[0xca00c2403a15,0xd200c9403a16,0xdb00d1403b17,0xe200d7403a18,0xe900de413b18,0xf100e5413b19,0xf900ec413b1a,0x10000f3413b1b,0x10d00fe423b1c,0x1150105423b1d,0x11c010b423b1e,0x1290116433b1f,0x130011d433b20,0x13c0127443b21,0x143012d443b22,0x14f0137453b23,0x156013d453b24,0x1610147463b25,0x168014d463b26,0x1730156473b27,0x17b015c473b28,0x17e015f483b28,0x1850165483b29,0x190016d493b2a,0x1970173493b2b,0x19a01764a3b2b,0x1a2017b4a3b2c,0x1ac01834b3b2d,0x1b301884b3b2e,0x1b6018b4c3b2e,0x1c001934d3b2f,0x1c701984d3b30,0x1d1019f4e3b31,0x1db01a74f3b32,0x1e601b0503c33,0x1e501ae503b33,0x1ef01b5513b34,0x1f001b7513c34,0x1fa01be523c35,0x1f901bc523b35,0x20401c4533c36,0x20601c7543c36,0x20d01cb543c37,0x21001cd553c37,0x21701d1553c38,0x21a01d3563c38,0x22101d7563c39,0x22301d9573c39,0x22d01df583c3a,0x23601e5593c3b,0x23801e65a3c3b,0x23b01e85b3c3b,0x24201ec5b3c3c,0x24401ee5c3c3c,0x24b01f15c3c3d,0x24d01f35d3c3d,0x25001f45e3c3d,0x25901f95f3c3e,0x25b01fb603c3e,0x25d01fc613c3e,0x26401ff613c3f,0x2660201623c3f,0x2680202633c3f,0x26b0204643c3f]
  | 4 => #[0x26d0205653c3f,0x26f0207663c3f,0x2680204663c3e,0x26b0205673c3e,0x2640203673c3d,0x25d0200673c3c,0x25701fd673c3b,0x25001fa673c3a,0x24a01f7673c39,0x24301f4673c38,0x24101f2663c38,0x23a01ef663c37,0x23401ec663c36,0x23201ea653c36,0x22b01e7653c35,0x22501e3653c34,0x22201e1643c34,0x21c01dd643c33,0x21501da643c32,0x21301d8633c32,0x20c01d4633c31,0x20301ce623c30,0x1fd01ca623c2f,0x1fa01c8613c2f,0x1f401c4613c2e,0x1ee01c0613c2d,0x1eb01bd603c2d,0x1e501b9603c2c,0x1dc01b25f3c2b,0x1d301ac5e3c2a,0x1cc01a75e3c29,0x1c901a55d3c29,0x1c301a05d3c28,0x1ba01995c3c27,0x1b401945c3c26,0x1b101925b3c26,0x1aa018d5b3c25,0x1a101855a3c24,0x198017e593c23,0x18e0176583c22,0x1880171583c21,0x185016e573c21,0x17f0169573c20,0x1750161563c1f,0x16f015c563c1e,0x16b0158553c1e,0x1650154553c1d,0x1610150543c1d,0x15b014b543c1c,0x1550146543c1b,0x1510142533c1b,0x14b013d533c1a,0x1410134523c19,0x137012b513c18,0x12d0122503c17,0x127011d503c16,0x12201184f3c16,0x11c01134f3c15,0x11201094e3c14,0x10700ff4d3c13,0x10100fa4d3c12,0xfc00f54c3c12,0xf600f04c3c11,0xf100ea4b3c11]
  | 5 => #[0xeb00e54b3c10,0xdf00da4a3c0f,0xd300ce493c0e,0xcd00c9493c0d,0xc000bd483c0c,0xb400b1473c0b,0xae00ab473c0a,0xa600a4463c0a,0xa0009e463c09,0x9a0099463c08,0x920090453c08,0x820081443c07,0x7c007b443b06,0x7c007b443c06,0x6b006b433c05,0x660065433b04,0x580057423b04,0x520052423c03,0x3a003a413c02,0x380038413b01,0xf000f403b01,0x403b00,0x3f3b00,0x3e3b01,0x3d3b02,0x3d3b03,0x3c3b03,0x3c3b04,0x3b3b05,0x3b3b06,0x3a3b07,0x3a3b08,0x393b08,0x393b09,0x383b0a,0x383b0b,0x373b0c,0x363b0d,0x363b0e,0x40003353b0f,0xb0007353b10,0x11000c343b11,0x170010343b12,0x1c0014333b13,0x220018333b14,0x27001b323b15,0x35002d323b16,0x4f0046323b17,0x390030313b17,0x520049313b18,0x66005c313b19,0x6a005f303b1a,0x7b006f303b1b,0x8a007d303b1c,0x7e00722f3b1c,0x8c007e2f3a1d,0x9c008d2f3b1e,0xa800982f3a1f,0xac009b2e3a20,0xb800a62e3a21,0xc400b12e3a22,0xd000bc2e3a23,0xdb00c62e3a24,0xd400bf2d3a24]
  | 6 => #[0xdf00c92d3a25,0xea00d32d3a26,0xf500dc2d3a27,0x10000e52d3a28,0x10a00ee2d3a29,0x11400f72d3a2a,0x11e00ff2d3a2b,0x12801072d3a2c,0x131010f2d3a2d,0x13b01172d3a2e,0x145011f2d3a2f,0x14e01272d3a30,0x15c01322e3a31,0x16301382e3932,0x165013a2e3a32,0x16e01412e3a33,0x16c013f2e3933,0x17901492f3934,0x18201502f3935,0x18f015a303936,0x1980161303937,0x1a4016a313938,0x1ad0170313939,0x1b00174323939,0x1b9017932393a,0x1bc017d33393a,0x1c5018233393b,0x1c8018534393b,0x1d4018e35393c,0x1d2018b35383c,0x1d7019136393c,0x1de019336383d,0x1e1019637383d,0x1e4019938383d,0x1ec019e38383e,0x1f001a139383e,0x1f301a33a383e,0x1fe01ab3b383f,0x20101ad3c383f,0x20401b03d383f,0x20701b23e383f,0x20a01b53f383f,0x20801b23f373f,0x20d01b740383f,0x20b01b440373f,0x20e01b641373f,0x21101b842373f,0x21301ba43373f,0x21601bc44373f,0x20e01b844373e,0x21101ba45373e,0x21401bd46373e,0x20f01bb47373d,0x21201bd48373d,0x20a01b948373c,0x20b01b849363c,0x20e01ba4a363c,0x20701b64a363b,0x20901b84b363b,0x20201b44b363a,0x20501b64c363a,0x1fe01b34c3639,0x20001b54d3639,0x1f901b14d3638]
  | 7 => #[0x1fc01b34e3638,0x1f501af4e3637,0x1ee01ab4e3636,0x1ef01ab4f3536,0x1e801a74f3535,0x1e201a34f3534,0x1e401a5503534,0x1dd01a1503533,0x1d7019d503532,0x1d00198503531,0x1d3019b513531,0x1cc0197513530,0x1c5019251352f,0x1bf018e51352e,0x1b7018851342d,0x1b8018a51352d,0x1b1018551352c,0x1b0018351342c,0x1aa017f51342b,0x1a3017a51342a,0x19d0176513429,0x1960171513428,0x190016d513427,0x1890168513426,0x1830163513425,0x179015b503424,0x1720157503423,0x1720155503323,0x16c0152503422,0x165014c503321,0x15f0147503320,0x155013f4f331f,0x14e013a4f331e,0x14801354f331d,0x13e012c4e331c,0x13801274e331b,0x13201224e331a,0x12d011e4d331a,0x12701194d3319,0x12101134d3318,0x116010a4c3317,0x11601094c3217,0x11001054c3316,0x10a01004c3315,0x10500fa4b3215,0xfe00f54b3214,0xf900f04b3213,0xed00e54a3212,0xe700e04a3211,0xdc00d5493210,0xd600d049320f,0xc900c448320e,0xbd00b847320d,0xb700b347320c,0xaa00a646320b,0xa400a146320a,0xa400a146310a,0x950093453109,0x90008e453108,0x81007f443107,0x7b007a443106,0x6a0069433105,0x650064433104,0x570056423104]
  | 8 => #[0x520051423103,0x3a0039413102,0x380038413101,0xf000f403101,0x403100,0x3f3100,0x3f3000,0x3e3100,0x3e3101,0x3d3002,0x3c3003,0x3c3004,0x3b3004,0x3b3005,0x3a3006,0x3a3007,0x393007,0x393008,0x383008,0x383009,0x37300a,0x36300b,0x36300c,0x35300d,0x352f0d,0x342f0e,0x342f0f,0x332f0f,0x332f10,0x322f11,0x312f12,0x302f13,0x302f14,0x2f2f15,0x2e2f16,0x2e2f17,0x2d2f17,0x2d2e17,0x2c2e18,0x2c2e19,0x2b2e1a,0x2a2e1b,0x2a2e1c,0x292e1c,0x292e1d,0x282e1e,0x272e1f,0x2d001e272e20,0x262e20,0x380027262e21,0x252d21,0x3c002a252d22,0x590044252d23,0x450032242d23,0x60004a242d24,0x4e003a232d24,0x670050232d25,0x570041222d25,0x6e0056222d26,0x74005b212d27,0x87006c212d28,0x7b0061202d28,0x8e0071202d29,0x9400761f2d2a]
  | 9 => #[0x9100731f2c2a,0xa100811f2c2b,0x9700781e2c2b,0xa700861e2c2c,0x9d007d1d2c2c,0xad008b1d2c2d,0xb3008f1c2c2e,0xc1009c1c2c2f,0xb900941b2c2f,0xc700a01b2c30,0xbf00981a2c30,0xcd00a41a2c31,0xc6009d192c31,0xc20099192b31,0xd000a5192b32,0xde00b0192b33,0xd600a9182b33,0xe400b4182b34,0xdc00ae172b34,0xe900b8172b35,0xf600c3172b36,0xfc00c7162b37,0xf900c3162a37,0x10500cc162a38,0x11100d6162a39,0x10b00d0152a39,0x11600d9152a3a,0x12200e2152a3b,0x11f00de15293b,0x12a00e615293c,0x13500ee15293d,0x14400fa16293e,0x14100f616283e,0x150010217283f,0x155010618283f,0x152010218273f,0x157010619273f,0x15b010a1a273f,0x160010e1b273f,0x16401111c273f,0x161010d1c263f,0x16601111d263f,0x15c010b1d263e,0x161010f1e263e,0x16501121f263e,0x15c010c1f263d,0x15d010c20253d,0x162011021253d,0x159010a21253c,0x15d010e22253c,0x162011223253c,0x159010c23253b,0x15d011024253b,0x15a010b24243b,0x162011325253b,0x159010e25253a,0x15a010d26243a,0x1520108262439,0x156010c272439,0x152010a282438,0x157010e292438,0x14e0108292437,0x152010c2a2437,0x14e010a2b2436]
  | 10 => #[0x14c01072b2336,0x14801052c2335,0x13f00ff2c2334,0x14401042d2334,0x14101022e2333,0x14501062f2333,0x13d01012f2332,0x13500fb2f2331,0x13700fc302231,0x13400fb312230,0x12b00f531222f,0x13100f932222f,0x12d00f833222e,0x12500f333222d,0x12a00f734222d,0x12200f234222c,0x12000ee34212c,0x11d00ed35212b,0x11b00ed36212a,0x11300e7362129,0x11800ec372129,0x11000e6372128,0x10e00e6382127,0x10600e0382126,0xfc00d7382025,0x10200dd392025,0xfa00d7392024,0x10000dc3a2024,0xf800d63a2023,0xf000d13a2022,0xef00d03b2021,0xe700ca3b2020,0xed00d13c2020,0xe500cb3c201f,0xe400c83c1f1f,0xdc00c23c1f1e,0xdb00c33d1f1d,0xd400bd3d1f1c,0xcc00b73d1f1b,0xcc00b83e1f1a,0xc400b13e1f19,0xbc00ab3e1f18,0xb400a53e1f17,0xb300a33e1e17,0xbb00ab3f1e17,0xb400a53f1e16,0xac009e3f1e15,0xa500983f1e14,0x9d00913f1e13,0x95008b3f1e12,0x9f0094401e12,0x97008e401e11,0x900087401e10,0x870080401d0f,0x800079401d0e,0x780072401d0d,0x70006b401d0c,0x680064401d0b,0x60005d401d0a,0x580055401d09,0x50004d401d08,0x470045401c07,0x3e003d401c06,0x360034401c05]
  | 11 => #[0x2c002c401c04,0x230022401c03,0x190018401c02,0xe000e401c01,0x401c00,0x3f1c00,0x3f1b00,0x3f1b01,0x3f1b02,0x3f1b03,0x3e1b03,0x3e1b04,0x3e1b05,0x3e1b06,0x3d1b07,0x3d1a07,0x3d1a08,0x3d1a09,0x3c1a0a,0x3c1a0b,0x3b1a0c,0x3b1a0d,0x20001a3b1a0e,0x3a1a0e,0x400013a1a0f,0x3a190f,0x391910,0x1e0015391911,0x37002d391912,0xa0004381912,0x300025381913,0x440038381914,0x29001e371914,0x400033371915,0x3c002e361916,0x4e003f361917,0x4b003c361817,0x490038351818,0x590047351819,0x470036341819,0x58004534181a,0x57004333181b,0x67005033181c,0x57004232181c,0x67004f32181d,0x74005b32181e,0x67004f31181e,0x71005731171f,0x63004a30171f,0x720056301720,0x7300562f1721,0x7500562e1722,0x8200612e1723,0x7200512d1623,0x8400612d1724,0x8600622c1725,0x81005d2c1625,0x7500522b1625,0x83005d2b1626,0x85005e2a1627,0x9200682a1628,0x88005e291628,0x950069291629,0x8a005f281629]
  | 12 => #[0x92006428152a,0x88005b27152a,0x95006527152b,0x8b005c26152b,0x98006626152c,0x8d005d25152c,0x9b006725152d,0x91005e24152d,0x9e006824152e,0xa1006923152f,0x91005a22142f,0x9e0064221430,0xa20065211431,0xa50067201432,0xa900681f1433,0x9f00611e1433,0xac006a1e1434,0xa300621d1434,0x9c005b1d1334,0xa900641d1335,0xa0005c1c1335,0xad00651c1336,0xa4005e1b1336,0xb100671b1337,0xa800601a1337,0xa000581a1237,0xac0062191338,0xa4005a191238,0xa8005b181239,0xac005d17123a,0xa3005616123a,0xb0005f16123b,0xa7005616113b,0x9e004f15113b,0xac005815113c,0xa2005114113c,0x99004a13113c,0xa7005313113d,0x9d004c12113d,0x92004212103d,0xa1004b12103e,0x97004511103e,0x7f0033100f3e,0x8c003d10103e,0x9c004710103f,0x8f003c100f3f,0x810031100e3f,0x700026100d3f,0x5b001b100d3e,0x41000e100c3e,0x110001100c3d,0x39000b110c3d,0x110c3c,0x120b3c,0x120b3b,0x130b3b,0x130b3a,0x140b39,0x140a39,0x140a38,0x150a38,0x150a37,0x160a36,0x160936]
  | 13 => #[0x160a35,0x170935,0x170934,0x180934,0x180933,0x190932,0x190831,0x1a0831,0x1b0831,0x1b0830,0x1c082f,0x1d082e,0x1d072e,0x1d082d,0x1e082d,0x1e072c,0x1f072c,0x20072b,0x20072a,0x210729,0x220729,0x220728,0x220628,0x230627,0x240626,0x250625,0x260624,0x270623,0x270622,0x280622,0x280521,0x290521,0x290520,0x2a051f,0x2b051e,0x2c051d,0x2c041c,0x2d041c,0x2d041b,0x2e041a,0x2f0419,0x300418,0x300417,0x310417,0x310416,0x320415,0x320315,0x320314,0x330314,0x330313,0x340312,0x350311,0x350310,0x360210,0x36030f,0x37030e,0x37020d,0x38020c,0x39020b,0x39020a,0x3a020a,0x3a0209,0x3a0208,0x3b0108]
  | 14 => #[0x3b0107,0x3c0106,0x3c0105,0x3d0104,0x3d0103,0x3e0002,0x3e0101,0x3f0101,0x3f0000,0x400000,0x400001,0x380038410002,0x380038410003,0x380038410004,0x4f004f420005,0x4f004f420006,0x4f004f420007,0x4f004f420008,0x610061430008,0x610061430009,0x61006143000a,0x61006143000b,0x70007044000c,0x70007044000d,0x70007044000e,0x70007044000f,0x700070440010,0x7d007d450011,0x7d007d450012,0x7d007d450013,0x7d007d450014,0x7d007d450015,0x7d007d450016,0x7d007d450017,0x7d007d450018,0x7d007d450019,0x7d007d45001a,0x7d007d45001b,0x7d007d45001c,0x7d007d45001d,0x7d007d45001e,0x7d007d45001f,0x7d007d450020,0x7d007d450021,0x7d007d450022,0x7d007d450023,0x700070440023,0x700070440024,0x700070440025,0x700070440026,0x610061430027,0x610061430028,0x610061430029,0x4f004f420029,0x4f004f42002a,0x4f004f42002b,0x38003841002c,0x38003841002d,0x40002e,0x40002f,0x3f0030,0x3f0031,0x3e0031,0x9a000e3e0132]
  | 15 => #[0x3e0032,0x97000e3d0133,0x99000e3d0134,0x95000e3c0134,0x91000e3b0135,0xbf001d3b0236,0xba001c3a0236,0xbd001d3a0237,0xb8001c390237,0xbb001c390238,0xb6001c380238,0xd0002a370339,0xb3001b370239,0xcf002936033a,0xca002935033a,0xcd002935033b,0xc8002834033b,0xc2002733033b,0xde003633043c,0xd8003532043c,0xd8003431043d,0xd2003330043d,0xcc00312f043d,0xd100322f043e,0xdf003e2e053e,0xda003d2d053e,0xd4003b2c053e,0xd9003c2c053f,0xeb00492c063f,0xe500472b063f,0xdf00462a063f,0xd9004429063f,0xd3004128063f,0xe3004e28073f,0xdd004c27073f,0xd6004926073f,0xd0004725073f,0xd8005024083f,0xc1004124073e,0xd0004d24083e,0xc9004a23083e,0xc2004722083e,0xba004422083d,0xc8004f22093d,0xc0004b21093d,0xb7004821093c,0xaf004320093c,0xbc004f200a3c,0xb2004a200a3b,0xa5003f20093b,0xaa00451f0a3b,0x9f00401f0a3a,0x94003b1f0a39,0xa100451f0b39,0x95003f1f0b38,0x8900391f0b37,0x7b00311f0b36,0x6c00291f0b35,0x7b00341f0c35,0x6b002b1f0c34,0x5900201f0c33,0x4300141f0c32,0x3e00131f0d31,0x1b0004200c30]
  | 16 => #[0x3a0011200d30,0x200d2f,0x200d2e,0x210d2d,0x210e2c,0x210e2b,0x220e2b,0x220e2a,0x220e29,0x230e29,0x230e28,0x230e27,0x240e26,0x240f26,0x240f25,0x250f24,0x250f23,0x260f23,0x260f22,0x271021,0x271020,0x270f20,0x28101f,0x29101e,0x29101d,0x2a101c,0x2b101b,0x2b111a,0x2c1119,0x2c1118,0x2d1117,0x2e1117,0x2e1116,0x2e1115,0x2f1115,0x301114,0x301113,0x301213,0x311212,0x321211,0x321210,0x33120f,0x34120f,0x34120e,0x34120d,0x35130d,0x36130c,0x36120b,0x36130b,0x37130a,0x381309,0x381308,0x391307,0x3a1307,0x3a1306,0x3a1405,0x3b1405,0x3c1404,0x3c1403,0x3d1402,0x3e1401,0x3e1400,0x3f1400,0x401400]
  | 17 => #[0xd000d401401,0x380038411501,0x380038411502,0x4f004f421503,0x620061431504,0x660064431505,0x720070441505,0x760074441506,0x81007e451506,0x850082451507,0x92008e461508,0x960092461509,0x970092461609,0xa3009e47160a,0xaf00a948160b,0xb400ac48160c,0xbf00b649160d,0xc400ba49160e,0xca00c04a160e,0xcf00c34a160f,0xd600ca4b170f,0xda00cd4b1710,0xe400d44c1611,0xe500d64c1711,0xef00de4d1712,0xf300e14d1713,0xfd00e84e1714,0x10200eb4e1715,0x10700f04f1715,0x10b00f24f1716,0x10c00f44f1816,0x11600fb501817,0x11b00fd501818,0x1240104511819,0x129010651181a,0x12d010952181a,0x132010c52181b,0x13b011153181c,0x140011253181d,0x148011754181e,0x14a011b54191e,0x14f011d54191f,0x152011f55191f,0x1570121551920,0x1600125561921,0x1650126561922,0x16a0127561923,0x16d0129571923,0x172012a571924,0x1790131571a25,0x1810133581a26,0x1860134581a27,0x18f0136591a28,0x1940137591a29,0x1990137591a2a,0x19c01385a1a2a,0x1a101395a1a2b,0x1a301405a1b2b,0x1a801415a1b2c,0x1b001425b1b2d,0x1b501425b1b2e,0x1bb01425b1b2f,0x1c001435b1b30,0x1c7014b5b1c31]
  | 18 => #[0x1cf014c5c1c32,0x1d4014c5c1c33,0x1da014c5c1c34,0x1df014d5c1c35,0x1e101555c1d35,0x1e701555c1d36,0x1ec01555c1d37,0x1e901555b1d37,0x1ef01555b1d38,0x1f401555b1d39,0x1f7015d5b1e39,0x1fc015e5b1e3a,0x1fa015d5a1e3a,0x1ff015d5a1e3b,0x202015d591e3c,0x2050165591f3c,0x20b0165591f3d,0x2080165581f3d,0x20b0165571f3e,0x2090164561f3e,0x20b016c56203e,0x209016b55203e,0x20f016c55203f,0x20c016b54203f,0x20a016a53203f,0x20d017153213f,0x20a017052213f,0x208016f51213f,0x205016f50213f,0x202016e4f213f,0x20301734e223f,0x1fa01714d223e,0x1f7016f4c223e,0x1f5016e4b223e,0x1f2016d4a223e,0x1ee01714a233d,0x1eb016f49233d,0x1e9016e48233d,0x1e2016c48233c,0x1df016a47233c,0x1dd016946233c,0x1d6016746233b,0x1d8016b46243b,0x1d6016a45243b,0x1cf016745243a,0x1cc016544243a,0x1c9016343243a,0x1c20160432439,0x1bf015e422439,0x1b8015b422438,0x1b50159412438,0x1b8015d412538,0x1b1015a412537,0x1ab0154402437,0x1a70154402536,0x1a301523f2536,0x19c014e3f2535,0x198014b3e2535,0x19101473e2534,0x18601403d2533,0x17f013c3d2532,0x181013f3d2632,0x17d013c3c2632,0x17601383c2631]
  | 19 => #[0x16e01333c2630,0x16a01303b2630,0x163012b3b262f,0x15b01263b262e,0x15701223a262e,0x14f011d3a262d,0x15101203a272d,0x145011639272c,0x13d011139272b,0x135010b39272a,0x12d0105392729,0x1280101382729,0x12000fb382728,0x11800f5382727,0x11000ee382726,0x11200f1382826,0x10a00ea382825,0xfa00dc372724,0xfb00de372824,0xf300d7372823,0xea00d0372822,0xe100c8372821,0xd800c1372820,0xcf00b937281f,0xc600b137281e,0xbd00ab37291d,0xb400a237291c,0xa9009937291b,0x9f009037291a,0x940086372919,0x89007c372918,0x7d0071372917,0x700065372916,0x710067382a15,0x64005b382a14,0x53004b382913,0x55004d382a13,0x43003c382a12,0x460040392a11,0x32002c392a10,0xb0007392a0f,0x392a0e,0x3a2a0d,0x3a2a0c,0x3a2a0b,0x3a2b0b,0x3a2b0a,0x3b2b0a,0x3b2b09,0x3b2b08,0x3c2b07,0x3c2b06,0x3d2b05,0x3d2b04,0x3d2b03,0x3e2b02,0x3e2b01,0x950092452d09,0xa300a0462d0a,0xb500b1472d0c,0xd400ce492d0f,0xe500dd4a2d11,0xf000e84b2d12,0xfc00f24c2e13]
  | 20 => #[0x10c01014d2e15,0x11d010f4e2e17,0x12701184f2e18,0x1310121502e19,0x141012e512e1b,0x14b0136522e1c,0x154013f532e1d,0x15f0148542f1e,0x165014c542f1f,0x16e0154552f20,0x177015b562f21,0x1810163572f22,0x1990175592f25,0x1a2017b5a2f26,0x1ac01845b3027,0x1be01905d3029,0x1cd019a5e302b,0x1d6019f5f302c,0x1de01a560302d,0x1e701aa61302e,0x1ed01ad61302f,0x20001ba633131,0x20801bf643132,0x21101c3653133,0x21901c7663134,0x26d01ec6c333f,0x26b01ee6a343f,0x26c01f26a353f,0x26201ee68353e,0x26001ed67353e,0x25701ea66353d,0x24e01e665353c,0x24601e264353b,0x24701e664363b,0x23c01e062363a,0x23301dc613639,0x22a01d7603638,0x22801d55f3638,0x22101d25f3637,0x21f01d05e3637,0x21801cd5e3636,0x20d01c65c3635,0x20601c25c3634,0x20501c35b3734,0x1fe01bf5b3733,0x1fc01bd5a3733,0x1f301b7593732,0x1ec01b3593731,0x1e901b0583731,0x1e001aa573730,0x1d901a657372f,0x1d601a356372f,0x1d0019f56372e,0x1cd019d55372e,0x1c6019855372d,0x1c3019654372d,0x1bd019154372c,0x1b3018a53372b,0x1a9018252372a,0x1a0017b513729,0x19a0178513828,0x1970174503828,0x18f016e503727,0x18d016c4f3827]
  | 21 => #[0x18601674f3826,0x17c015f4e3825,0x175015a4e3824,0x17201574d3824,0x16b01514d3823,0x16001484c3822,0x15a01434c3821,0x14f013a4b3820,0x14401314a381f,0x13e012b4a381e,0x139012749381e,0x133012149381d,0x12c011c49381c,0x120011148381b,0x115010747381a,0x10e0101473819,0x10300f7463918,0xfc00f1463917,0xf400ea463816,0xef00e5453916,0xe800df453915,0xd400cc443913,0xcd00c6443912,0xbf00b8433911,0xb700b2433910,0xa0009c42390e,0x99009542390d,0x80007d41390b,0x77007541390a,0x460045403906,0x980093403a0f,0xa1009b403a10,0xa900a3403a11,0xb200ab403a12,0xba00b3403a13,0xd100c8413a15,0xd900cf413a16,0xe100d7413b17,0xe800dd413a18,0xef00e3423b18,0xf600ea423b19,0xfe00f1423b1a,0x10b00fd433b1b,0x1120103433b1c,0x11a010a433b1d,0x1260114443b1e,0x12d011b443b1f,0x1340121443b20,0x1390125453b20,0x140012b453b21,0x1470131453b22,0x14b0135463b22,0x153013b463b23,0x15a0141463b24,0x15e0145473b24,0x165014b473b25,0x1700154483b26,0x17b015d493b27,0x1820162493b28,0x1890168493b29,0x18c016b4a3b29,0x19301704a3b2a,0x19701744b3b2a,0x19e01794b3b2b]
  | 22 => #[0x1a801814c3b2c,0x1af01864c3b2d,0x1b201894d3b2d,0x1b9018e4d3b2e,0x1bc01914e3b2e,0x1c301964e3b2f,0x1cd019d4f3b30,0x1d701a5503b31,0x1e101ac513b32,0x1e901b2513c33,0x1ec01b5523c33,0x1eb01b3523b33,0x1f501ba533b34,0x1f601bc533c34,0x1fd01c0533c35,0x1fe01c0543b35,0x1ff01c2543c35,0x20901c9553c36,0x20c01cb563c36,0x21301cf563c37,0x21501d1573c37,0x21c01d5573c38,0x21f01d7583c38,0x22601db583c39,0x22801dd593c39,0x23101e35a3c3a,0x23d01ea5c3c3b,0x24601ef5d3c3c,0x24901f15e3c3c,0x25201f65f3c3d,0x25401f8603c3d,0x25f01fe623c3e,0x2710208673c3f,0x2730209683c3f,0x26d0207683c3e,0x2660204683c3d,0x2600202683c3c,0x25901ff683c3b,0x25301fc683c3a,0x24c01f9683c39,0x23d01f1673c37,0x22e01e9663c35,0x21e01e0653c33,0x20601d0633c30,0x1a7018a5a3c25,0x1470139523c1a,0x13d0130513c19,0x1330127503c18,0x118010f4e3c15,0x393b0a,0x383b0c,0x373b0d,0x40003363b0f,0x11000c353b11,0x170010353b12,0x1c0014343b13,0x2f0028343b14,0x31002a333b15,0x4c0044333b16,0x630059323b18,0x740069323b19,0x77006c313b1a,0x86007a313b1b,0x940087313b1c]
  | 23 => #[0x970089303a1d,0xa50096303b1e,0xb000a0303a1f,0xbc00ab303a20,0xc000ae2f3a21,0xcc00b92f3a22,0xd700c32f3a23,0xe200cd2f3a24,0xed00d62f3a25,0xf100d92e3a26,0xf700df2f3a26,0x10100e82f3a27,0x10600eb2e3a28,0x11000f42e3a29,0x11a00fc2e3a2a,0x11f01012f3a2a,0x12901092f3a2b,0x13201112f3a2c,0x12d010c2e3a2c,0x13b01192f3a2d,0x14501212f3a2e,0x14e01282f3a2f,0x157012f2f3a30,0x165013b303a31,0x16c0140303932,0x16e0142303a32,0x1760149303a33,0x1750146303933,0x179014a313933,0x1820151313934,0x18a0157313935,0x1970161323936,0x19f0168323937,0x1a3016b333937,0x1ac0171333938,0x1af0174343938,0x1b8017a343939,0x1c4018335393a,0x1c7018636393a,0x1cf018b36393b,0x1d3018e37393b,0x1db019437393c,0x1dc019438383c,0x1de019738393c,0x1e8019c39383d,0x1eb019f3a383d,0x1f601a63b383e,0x1f901a93c383e,0x1fc01ab3d383e,0x21001b941383f,0x21201bb42383f,0x21901be45373f,0x21b01c046373f,0x21601bf47373e,0x21901c148373e,0x21b01c349373e,0x21401bf49373d,0x21701c14a373d,0x21901c34b373d,0x21201bf4b373c,0x21001bc4b363c,0x21301be4c363c,0x20f01bc4d363b,0x20a01bb4e363a]
  | 24 => #[0x20601b94f3639,0x1ff01b54f3638,0x20101b7503638,0x1fa01b3503637,0x1f401af503636,0x1f501af513536,0x1ee01ab513535,0x1e701a7513534,0x1ea01aa523534,0x1e301a6523533,0x1dc01a2523532,0x1d6019d523531,0x1cf0199523530,0x1c8019552352f,0x1cb019853352f,0x1c5019353352e,0x1c2019152352e,0x1bd018d53342d,0x1be018f53352d,0x1b8018b53352c,0x1b3018652342c,0x1b0018553342b,0x1a9018053342a,0x1a6017d52342a,0x1a00179523429,0x1990174523428,0x1930170523427,0x18d016b523426,0x1860167523425,0x1800162523424,0x176015a513423,0x1750159513323,0x1700155513422,0x169014f513321,0x162014b513320,0x158014250331f,0x152013d50331e,0x14201304f331c,0x13c012b4f331b,0x13601264f331a,0x12b011d4e3319,0x12501184e3318,0x11b010e4d3317,0x11a010e4d3217,0x11501094d3316,0x10a00ff4c3215,0x10400fa4c3214,0xf300eb4b3212,0xe100db4a3210,0xd000cb49320e,0xc400bf48320d,0xbe00ba48320c,0xb100ae47320b,0x9e009c463109,0xca00a11a2b31,0xea00bb192b34,0xf000bf182b35,0xfc00c8182b36,0x10200cc172b37,0xff00c9172a37,0x10b00d2172a38,0x11600db172a39,0x11c00de162a3a,0x12700e7162a3b]
  | 25 => #[0x12400e316293b,0x12f00eb16293c,0x13400f017293c,0x13f00f717293d,0x14900ff17293e,0x14600fb17283e,0x14b00ff18283e,0x15a010a19283f,0x15e010e1a283f,0x16901151d273f,0x16a01151e263f,0x16a011620263e,0x16e011a21263e,0x165011421263d,0x166011422253d,0x16b011723253d,0x166011524253c,0x16a011925253c,0x166011726253b,0x163011326243b,0x16a011b27253b,0x162011527253a,0x163011528243a,0x15f0113292439,0x16401172a2439,0x15b01122a2438,0x16001152b2438,0x15701102b2437,0x15c01142c2437,0x153010e2c2436,0x155010e2d2336,0x151010d2e2335,0x14e010c2f2334,0x14a010a302333,0x14f010e312333,0x1470109312332,0x13e0104312331,0x1410104322231,0x13e0103332230,0x13600fe33222f,0x13a010234222f,0x13200fd34222e,0x137010135222e,0x12f00fc35222d,0x134010036222d,0x12d00fb36222c,0x12a00f836212c,0x12800f737212b,0x12000f137212a,0x12500f638212a,0x11d00f1382129,0x11b00f0392128,0x11300eb392127,0x11100ea3a2126,0x10800e23a2025,0x10d00e73b2025,0x10600e23b2024,0xfe00dc3b2023,0x10400e13c2023,0xfc00dc3c2022,0xf500d63c2021,0xf300d63d2020,0xec00d13d201f,0xea00cf3d1f1f]
  | 26 => #[0xe900cf3e1f1e,0xe200c93e1f1d,0xdb00c33e1f1c,0xda00c43f1f1b,0xd300be3f1f1a,0xcb00b93f1f19,0xc400b33f1f18,0xbd00ac3f1f17,0xc300b2401e17,0xbc00ad401e16,0xb500a7401e15,0xad00a1401e14,0xa6009a401e13,0x990090411e10,0x910089411d0f,0x8a0083411d0e,0x82007c411d0d,0x7b0076411d0c,0x740070411d0b,0x6d0069411d0a,0x660063411d09,0x5f005c411d08,0x570055411c07,0x3d1b05,0x3d1b06,0x3c1a08,0x3c1a09,0x3b1a0b,0x3a1a0d,0x391a0f,0x39190f,0x381911,0x371913,0x210016361915,0x19000e351916,0x38002a351917,0x340026351817,0x300021341818,0x2d001e331819,0x45003333181a,0x44003132181b,0x44003031181c,0x57004131181d,0x57004030181e,0x53003a2f171f,0x6400492f1720,0x6500492e1721,0x6700492d1722,0x69004a2c1723,0x6300442c1623,0x7800562c1724,0x7a00572b1725,0x6700452a1625,0x7700522a1626,0x7a0053291627,0x7c0054281628,0x7f0055271629,0x7c005026152a,0x7f005225152b,0x82005324152c,0x86005523152d,0x94006023152e,0x89005622152e,0x97006122152f]
  | 27 => #[0x8d005821152f,0x86005121142f,0x94005c211430,0x98005d201431,0x8e00551f1431,0x9c005f1f1432,0x9100571e1432,0x9500591d1433,0x9a005a1c1434,0x9200531c1334,0x9600551b1335,0x9a00571a1336,0x9e0059191337,0x8b0048181237,0xa3005b181338,0x90004a171238,0x9f0054171239,0x95004d161239,0x99004f15123a,0xa8005815123b,0x94004814113b,0x8e004312113c,0x93004511113d,0x87003b11103d,0x170a35,0x190933,0x1a0932,0x1c0830,0x1d082f,0x1f082d,0x20072c,0x21072a,0x230728,0x230628,0x240627,0x250626,0x260625,0x270624,0x280623,0x2a0520,0x2b051f,0x2c051e,0x2e041b,0x2f041a,0x300419,0x320416,0x340314,0x340313,0x350312,0x360310,0x37030f,0x38020d,0x39020c,0x3b0208,0x3e0103,0x380038410005,0x61006143000c,0x61006143000d,0x700070440011,0x700070440012,0x700070440013,0x700070440014,0x700070440015,0x700070440016]
  | 28 => #[0x700070440017,0x700070440018,0x700070440019,0x70007044001a,0x70007044001b,0x70007044001c,0x70007044001d,0x70007044001e,0x70007044001f,0x700070440020,0x610061430021,0x610061430022,0x610061430023,0x610061430024,0x4f004f420025,0x4f004f420026,0x4f004f420027,0x380038410027,0x380038410028,0x380038410029,0x40002a,0x40002b,0x3f002c,0x3f002d,0x3e002d,0x3e002e,0x3e002f,0x3d002f,0x3d0030,0x3d0031,0x3c0031,0x91000e3c0132,0x3b0032,0x8d000e3b0133,0x8a000e3a0134,0x84000d390134,0x87000d390135,0xaf001c380236,0xad001b370237,0xa7001a360237,0xaa001b360238,0xa4001a350238,0xc50028350339,0xc00027340339,0xa20019340239,0xbe002733033a,0xbc002632033b,0xb6002531033b,0xcd003230043c,0xc700312f043c,0xc600302e043d,0xc0002e2d043d,0xc5002f2d043e,0xbf002e2c043e,0xce00392b053e,0xc700372a053e,0xcd00382a053f,0xc7003629053f,0xcd003f27063f,0xc6003d26063f,0xbf003a25063f,0xc9004424073f,0xc2004123073f,0xbb003d22073f]
  | 29 => #[0xcb004a22083f,0xb3003b22073e,0xbb004321083e,0xb3003f20083e,0xaa003c20083d,0xb100431f093d,0xa7003f1f093c,0x9e003a1e093c,0xac00451e0a3c,0xa100401e0a3b,0x9200351e093b,0x96003b1e0a3a,0x8c00351d0a3a,0x7e002e1d0a39,0x8d00391d0b39,0x8000321d0b38,0x71002a1d0b37,0x6000211d0b36,0x4c00161d0b35,0x5f00221d0c35,0x4a00171d0c34,0x2d00091d0c33,0x4700161e0c33,0x2700071e0c32,0x1d00041e0d31,0x1e0c30,0x1e0d30,0x1300021f0d30,0x1f0d2f,0x1f0d2e,0x200d2d,0x200e2c,0x210e2a,0x210e29,0x220e28,0x230e26,0x230f26,0x240f24,0x261021,0x27101f,0x28101e,0x29101c,0x2a101b,0xe900d94c1712,0xf800e44d1714,0x11f0100501819,0x137010d52181c,0x144011453181e,0x146011853191e,0x153011e541920,0x15c0122551921,0x1610124551922,0x16f0128561924,0x17e0132571a26,0x1830133571a27,0x18b0135581a28,0x1900136581a29,0x1960136581a2a,0x19e0138591a2b,0x1a0013f591b2b,0x1a50140591b2c,0x1aa0140591b2d,0x1b201425a1b2e,0x1b801425a1b2f]
  | 30 => #[0x1bd01425a1b30,0x1c4014a5a1c31,0x1ca014b5a1c32,0x1cf014b5a1c33,0x1d4014b5a1c34,0x1da014c5a1c35,0x1dc01545a1d35,0x1e101545a1d36,0x1e701545a1d37,0x1ec01555a1d38,0x1ea0154591d38,0x1ef0154591d39,0x1f2015c591e39,0x1f7015d591e3a,0x1f5015c581e3a,0x1fa015c581e3b,0x1f8015c571e3b,0x1fd015c571e3c,0x2000164571f3c,0x2030164561f3d,0x2000163551f3d,0x2060164551f3e,0x2040163541f3e,0x204016953203e,0x207016952203f,0x205016951203f,0x202016850203f,0x200016d4e213f,0x1fd016c4d213f,0x1fb016a4c213f,0x1fd01714c223f,0x1fb01704b223f,0x1ef016b49223e,0x1ec016a48223e,0x1e6016c47233d,0x1e3016b46233d,0x1da016745233c,0x1d7016544233c,0x1cd016143233b,0x1d0016643243b,0x1cd016442243b,0x1c6016142243a,0x1c3015f41243a,0x1bc015c412439,0x1b9015a402439,0x1b20157402438,0x1af01543f2438,0x1b101593f2538,0x1a601523e2537,0x1a4014e3e2437,0x19f014f3e2536,0x19c014c3d2536,0x19401483d2535,0x19101453c2535,0x18901413c2534,0x185013e3b2534,0x17e013a3b2533,0x17701353b2532,0x17501353a2632,0x16d01313a2631,0x166012c3a2630,0x1620128392630,0x15a012339262f,0x14e011a38262e]
  | 31 => #[0x146011538262d,0x148011738272d,0x140011238272c,0x13b010e37272c,0x133010837272b,0x12b010237272a,0x12300fc372729,0x11e00f7362729,0x11600f1362728,0x10d00ea362727,0x10500e4362726,0x10600e6362826,0xfe00df362825,0xf400d6362724,0xf500d8362824,0xec00d1362823,0xe300c9362822,0xdd00c3352822,0xda00c2362821,0xd100ba362820,0xca00b3352820,0xc800b236281f,0xbe00aa36281e,0xad009b35291d,0xb500a336291d,0xab009a36291c,0xa0009036291b,0x95008636291a,0x8a007c362919,0x7d0071362918,0x700065362917,0x63005a372a15,0x54004b372a14,0x3f0037372913,0x410039372a13,0x280021372a12,0x2d0026382a11,0x382a10,0x382a0f,0x392a0d,0x392a0c,0x3b2b07,0x3c2b05,0x403000,0xf000f403001,0x3a0039413002,0x40003f413003,0x570056423004,0x5d005c423005,0x70006f433006,0x760074433007,0x860084443008,0x8c008a443009,0x9b009945310a,0xa900a646300b,0xa900a646310b,0xaf00ab46310c,0xbd00b847310d,0xc300bd47310e,0xcf00c948310f,0xd500cf483110,0xdb00d5493110,0xe100da493111,0xed00e54a3112]
  | 32 => #[0xf800ef4b3113,0xfe00f44b3114,0x10900fe4c3115,0x10f01034c3116,0x11401094d3216,0x12501174e3218,0x12b011c4e3219,0x12f01204f3219,0x13501254f321a,0x13f012e50321b,0x149013751321c,0x14f013b51321d,0x153013f52321d,0x159014452321e,0x15d014753321e,0x163014c53321f,0x16d0154543220,0x174015a543321,0x177015d553321,0x17c0160553222,0x1810165563322,0x1870169563323,0x1900171573324,0x1990178583325,0x19f017c583326,0x1a3017f593326,0x1a90183593327,0x1ac01865a3327,0x1b2018a5a3328,0x1bb01915b3329,0x1c401975c332a,0x1ca019b5c332b,0x1cd019e5d332b,0x1d401a35d342c,0x1d701a65e342c,0x1dc01a75e332d,0x1dd01a95e342d,0x1e001ac5f342d,0x1e601af5f342e,0x1ef01b560342f,0x1f801bb613430,0x20101c0623431,0x20701c3623432,0x20901c5633432,0x21001c8633433,0x21801cd643434,0x21a01d0643534,0x22201d5653535,0x22101d2653435,0x22801d7653536,0x22b01d9663536,0x23101dc663537,0x23401dd673537,0x23a01e0673538,0x23c01e1683538,0x24201e4683539,0x24901e668353a,0x24b01e869353a,0x25101ea69353b,0x25501ef6a363b,0x25b01f16a363c,0x26101f36a363d,0x26401f46b363d,0x26a01f66b363e]
  | 33 => #[0x27001f86b363f,0x27201fc6b373f,0x27001fa6a373f,0x26e01f969373f,0x26701f769373e,0x26501f668373e,0x26701f968383e,0x26401f867383e,0x26301f567373e,0x25e01f667383d,0x25c01f466383d,0x25901f365383d,0x25301f165383c,0x25101ef64383c,0x24a01ec64383b,0x24801eb63383b,0x23f01e662383a,0x23d01e561383a,0x23601e2613839,0x23401e0603839,0x22d01dd603838,0x22b01db5f3838,0x22c01de5f3938,0x22501da5f3937,0x22201d65e3837,0x22301d85e3937,0x21c01d55e3936,0x21a01d35d3936,0x21301cf5d3935,0x21101cd5c3935,0x20e01cb5b3935,0x20801c75b3934,0x1fe01c15a3933,0x1f501bb593932,0x1ec01b5583931,0x1e501b1583930,0x1e201ae573930,0x1d901a756392f,0x1d201a356392e,0x1cf01a055392e,0x1c8019c55392d,0x1c6019954392d,0x1bf019554392c,0x1bc019253392c,0x1b5018d53392b,0x1ac0187523a2a,0x1a2017e513929,0x1a3017f513a29,0x19c017a513a28,0x1990177503a28,0x1920172503a27,0x18e016f4f3a27,0x188016a4f3a26,0x18401674e3a26,0x17e01624e3a25,0x177015c4e3a24,0x17301594d3a24,0x16d01544d3a23,0x16901504c3a23,0x162014b4c3a22,0x15701424b3a21,0x151013c4b3a20,0x14601334a3a1f,0x13f012d4a3a1e]
  | 34 => #[0x13b0129493a1e,0x1340123493a1d,0x12d011d493a1c,0x1220113483a1b,0x11b010d483a1a,0x1160109473a1a,0x10f0103473a19,0x10300f8463a18,0xfc00f1463a17,0xf500eb463a16,0xe900e0453a15,0xe100d9453a14,0xd400cd443a13,0xd500cd443b13,0xcd00c7443b12,0xc600c0443a11,0xbf00b9433b11,0xb800b3433b10,0xb100ac433b0f,0xa1009d423b0e,0x990096423b0d,0x92008f423b0c,0x8a0087423b0b,0x80007d413b0b,0x780076413b0a,0x70006e413b09,0x680066413b08,0x5f005e413b07,0x470046403b06,0x3d003c403b05,0x320032403b04,0x270027403b03,0x1c001c403b02,0x3f3b01,0x3f3b02,0x3f3b03,0x3f3b04,0x1b001b3f3b05,0x2d002d3f3b06,0x3c003a3f3b07,0x4800463f3b08,0x5300513f3b09,0x5e005c3f3b0a,0x6800663f3b0b,0x72006f3f3b0c,0x7c00783f3b0d,0x8500813f3b0e,0x8f008a3f3c0f,0x9800923f3b10,0xa1009b3f3c11,0xaa00a43f3c12,0xb200ab3f3b13,0xbb00b4403c13,0xc300bb403c14,0xcb00c3403c15,0xd400ca403c16,0xdc00d2403c17,0xea00df413c18,0xf100e6413c19,0xf900ed413c1a,0x10100f3413c1b,0x10e00ff423c1c,0x1150106423c1d,0x11d010c423c1e]
  | 35 => #[0x1290117433c1f,0x131011e433c20,0x13d0128443c21,0x144012e443c22,0x14b0135443c23,0x14f0138453c23,0x157013e453c24,0x1620148463c25,0x169014e463c26,0x16d0152473c26,0x1740157473c27,0x17c015d473c28,0x17f0160483c28,0x1860166483c29,0x191016f493c2a,0x1980174493c2b,0x1a3017d4a3c2c,0x1ad01854b3c2d,0x1b4018a4b3c2e,0x1b7018d4c3c2e,0x1be01924c3c2f,0x1c9019a4d3c30,0x1cb019c4e3c30,0x1d301a14e3c31,0x1dd01a94f3c32,0x1e401ad4f3c33,0x1f701bb513c35,0x25601f75e3c3e,0x2620201663c3d,0x25501fc663c3b,0x24e01f9663c3a,0x24701f6663c39,0x23f01f1653c38,0x23801ed653c37,0x22901e5643c35,0x21901db633c33,0x21001d6623c32,0x20a01d2623c31,0x20101cc613c30,0x1f801c5603c2f,0x1f101c1603c2e,0x1ea01bb603b2d,0x1e801bb5f3c2d,0x1e201b75f3c2c,0x1d801ae5e3b2b,0x1d901b05e3c2b,0x1d001a95d3c2a,0x1c801a35d3b29,0x1c501a05c3b29,0x1bf019c5c3b28,0x1b901985c3b27,0x1b601955b3b27,0x1b001905b3b26,0x1ad018d5a3b26,0x1a601895a3b25,0x19d0181593b24,0x1940179583b23,0x18e0175583b22,0x184016d573b21,0x17a0165563b20,0x171015c553b1f,0x16b0158553b1e,0x161014f543b1d,0x1570146533b1c]
  | 36 => #[0x1510142533b1b,0x14d013e523b1b,0x1470139523b1a,0x13d0130513b19,0x137012b513b18,0x1320126503b18,0x128011d4f3b17,0x12201184f3b16,0x117010e4e3b15,0x11101094e3b14,0x10d01044d3b14,0x10700ff4d3b13,0xfc00f44c3b12,0xf000ea4b3b11,0xe500df4a3b10,0xdf00da4a3b0f,0xd300ce493b0e,0xc600c2483b0d,0xc000bd483b0c,0xc000bd483a0c,0xb300b0473b0b,0xad00ab473b0a,0xa600a3463a0a,0xa0009e463a09,0x910090453a08,0x820081443a07,0x7c007b443a06,0x710070433a06,0x6b006a433a05,0x580057423a04,0x520052423a03,0x3a003a413a02,0x380038413a01,0x3e3a01,0x3d3a02,0x3d3a03,0x3c3a03,0x3c3a04,0x3b3a05,0x3a3a06,0x3a3a07,0x393a08,0x393a09,0x383a0a,0x383a0b,0x373a0c,0x363a0d,0x36390d,0x363a0e,0x353a0f,0x353910,0x40003343911,0xa0007343912,0xa0007333912,0x10000b333913,0x15000e333914,0x1a0012323915,0x300028323916,0x34002b313917,0x4e0045313918,0x630058313919,0x520048303919,0x66005b30391a,0x78006b30391b]
  | 37 => #[0x87007a30391c,0x7b006e2f391c,0x8b007d2f391d,0x99008a2f391e,0x9d008d2e391f,0xaa00992e3920,0xb700a52e3921,0xc100ae2e3822,0xc300b02e3922,0xcf00ba2e3923,0xd100bc2d3824,0xdd00c62d3825,0xe800cf2d3826,0xf200d92d3827,0xfd00e22d3828,0x10700eb2d3829,0x11100f32d382a,0x11b00fc2d382b,0x12501042d382c,0x12e010c2d382d,0x13801142d382e,0x141011b2d382f,0x14b01232d3830,0x14901212d3730,0x154012a2d3831,0x159012e2e3831,0x157012c2e3731,0x16001332e3732,0x169013a2e3733,0x17201412e3734,0x17601452f3734,0x17f014c2f3735,0x18801522f3736,0x18c0156303736,0x194015c303737,0x1a10165313738,0x1a9016b313739,0x1ad016f323739,0x1b5017432373a,0x1b7017533363a,0x1c0017b33363b,0x1c3017e34363b,0x1cf018635363c,0x1d2018936363c,0x1da018e36363d,0x1de019137363d,0x1e1019338363d,0x1e9019838363e,0x1ec019b39363e,0x1ef019e3a363e,0x1f1019d3b353e,0x1f801a23b353f,0x1fb01a43c353f,0x1ff01a73d353f,0x20201a93e353f,0x20501ac3f353f,0x20801ae40353f,0x20a01b041353f,0x20d01b242353f,0x20b01af42343f,0x21001b443353f,0x20e01b143343f,0x21001b344343f,0x20901af44343e]
  | 38 => #[0x20c01b145343e,0x20e01b346343e,0x20a01b247343d,0x20c01b448343d,0x20501b048343c,0x20601af49333c,0x20801b249343c,0x20901b14a333c,0x20201ad4a333b,0x20401af4b333b,0x1fd01ac4b333a,0x20001ae4c333a,0x1f901aa4c3339,0x1fc01ac4d3339,0x1f501a84d3338,0x1f001a74e3337,0x1ef01a44e3237,0x1ea01a34e3336,0x1e801a04e3236,0x1eb01a34f3236,0x1e4019f4f3235,0x1dd019b4f3234,0x1d90199503233,0x1d30196503232,0x1cc0192503231,0x1c80190513230,0x1c2018c51322f,0x1c0018a51312f,0x1ba018651312e,0x1b3018251312d,0x1ad017d51312c,0x1a6017951312b,0x1a0017551312a,0x1990171513129,0x193016c513128,0x18b0166513027,0x18d0168513127,0x1860163513126,0x17b015a503025,0x17f015d513025,0x1750156503024,0x16f0151503023,0x169014d503022,0x1620148503021,0x15801404f3020,0x152013b4f301f,0x14c01364f301e,0x142012e4e301d,0x13c01294e301c,0x13b01284e2f1c,0x13501234e2f1b,0x12f011e4e2f1a,0x12b011a4d2f1a,0x12401154d2f19,0x11e01104d2f18,0x11401074c2f17,0x10e01024c2f16,0x10800fd4c2f15,0x10300f84b2f15,0xfd00f34b2f14,0xf200e94a2f13,0xec00e44a2f12,0xeb00e34a2e12,0xe600de4a2e11]
  | 39 => #[0xda00d3492e10,0xd400ce492e0f,0xc800c3482e0e,0xbc00b7472e0d,0xb600b2472e0c,0xa900a5462e0b,0xa300a0462e0a,0x950092452e09,0x8f008d452e08,0x80007e442e07,0x80007e442d07,0x7a0079442d06,0x6a0069432d05,0x650064432d04,0x570056422d04,0x510051422d03,0x3f003f412d03,0x390039412d02,0x380038412d01,0xf000f402d01,0x402d00,0x3f2d00,0x3e2d00,0x3e2d01,0x3d2d02,0x3d2c02,0x3c2c03,0x3c2c04,0x3b2c04,0x3b2c05,0x3a2c06,0x3a2c07,0x392c07,0x392c08,0x382c08,0x382c09,0x372c0a,0x362c0b,0x362c0c,0x352c0d,0x352b0d,0x342b0e,0x342b0f,0x332b0f,0x332b10,0x322b11,0x312b12,0x302b13,0x302b14,0x2f2b15,0x2e2b16,0x2e2b17,0x2d2b17,0x2d2a17,0x2c2a18,0x2c2a19,0x2b2a1a,0x2a2a1b,0x2a2a1c,0x292a1c,0x292a1d,0x282a1e,0x272a1f,0x27291f]
  | 40 => #[0x272a20,0x262a20,0x70001262921,0x252921,0x200010252922,0x470033252923,0x2e001c242923,0x4f0039242924,0x390025232924,0x570040232925,0x43002d222925,0x5e0046222926,0x65004c212927,0x7a005e212928,0x68004d202828,0x7c005f202829,0x8300641f282a,0x9400731f282b,0x8900691e282b,0x9a00781e282c,0x8f006e1d282c,0xa0007c1d282d,0xa600811c282e,0xa2007d1c272e,0xb5008d1c282f,0xac00851b282f,0xa800811b272f,0xb7008e1b2730,0xae00851a2730,0xbd00921a2731,0xb5008a192731,0xc30096192732,0xd100a1192733,0xc9009a182733,0xd600a5182734,0xcf009e172734,0xd900a5172635,0xde00a9162636,0xeb00b3162637,0xe400ad152637,0xf100b7152638,0xfd00c0152639,0xf900bc152539,0x10500c515253a,0x10b00c814253b,0x11600d014253c,0x11300cc14243c,0x11c00d515253c,0x12300d915243d,0x12e00e015243e,0x13300e516243e,0x13000e016233e,0x13a00e716233f,0x13f00ec17233f,0x14400f018233f,0x14000eb18223f,0x14500ef19223f,0x14a00f31a223f,0x14f00f71b223f,0x15000f61c213f,0x14600f01c213e,0x14b00f41d213e,0x15000f81e213e,0x15500fc1f213e]
  | 41 => #[0x14b00f61f213d,0x14d00f520203d,0x15100f921203d,0x14800f321203c,0x14d00f722203c,0x15200fb23203c,0x14900f623203b,0x14d00fa24203b,0x14a00f5241f3b,0x14f00f9251f3b,0x14600f3251f3a,0x14b00f7261f3a,0x14200f2261f39,0x14700f6271f39,0x14300f5281f38,0x13f00f3291f37,0x13c00ef291e37,0x14100f32a1e37,0x13800ed2a1e36,0x13d00f22b1e36,0x13a00f02c1e35,0x13100eb2c1e34,0x13600ef2d1e34,0x13300ee2e1e33,0x13000ea2e1d33,0x12d00e92f1d32,0x12500e42f1d31,0x12a00e8301d31,0x12700e8311d30,0x11f00e2311d2f,0x12400e7321d2f,0x12100e6331d2e,0x11f00e2331c2e,0x11700dd331c2d,0x11c00e2341c2d,0x11400dd341c2c,0x11200dc351c2b,0x10f00dc361c2a,0x10700d7361c29,0x10d00dc371c29,0x10500d7371c28,0x10300d3371b28,0x10100d3381b27,0xf900ce381b26,0xf800ce391b25,0xf000c8391b24,0xf600ce3a1b24,0xef00c93a1b23,0xe700c33a1b22,0xe600c43b1b21,0xe400c13b1a21,0xdc00bb3b1a20,0xe300c23c1a20,0xdb00bc3c1a1f,0xd400b73c1a1e,0xd400b83d1a1d,0xcc00b23d1a1c,0xc500ac3d1a1b,0xc500ae3e1a1a,0xc300ac3e191a,0xbc00a63e1919,0xb400a03e1918,0xad009a3e1917,0xb500a23f1917]
  | 42 => #[0xae009c3f1916,0xa700973f1915,0x9f00913f1914,0x98008a3f1913,0x9000843f1912,0x99008c401812,0x920086401811,0x8a0080401810,0x83007a40180f,0x7c007440180e,0x74006d40180d,0x6d006740180c,0x65006040180b,0x5d005940180a,0x5d005840170a,0x550051401709,0x4d004a401708,0x450042401707,0x3c003a401706,0x340032401705,0x2b002a401604,0x2b002a401704,0x220021401703,0x180017401602,0xd000d401601,0x401600,0x3f1600,0x3f1601,0x3f1502,0x3e1503,0x3e1504,0x3d1505,0x3d1506,0x3d1507,0x3c1508,0x3c1509,0x3c150a,0x3c140a,0x3b140b,0x3b140c,0x3a140d,0x3a140e,0x39140f,0x391410,0x381411,0x381412,0x381312,0x371313,0x371314,0x361314,0x361315,0x351316,0x90002351317,0x351217,0x341318,0x2c001b341319,0x331219,0x1d000d33121a,0x15000732121b,0x37002132121c,0xa000131121c,0x35001e31121d,0x32001c30121e,0x42002730111f]
  | 43 => #[0x2500102f111f,0x23000e2e1120,0x4000242e1121,0x4000232d1122,0x4000222c1123,0x4100222b1124,0x5600312b1125,0x4200222a1125,0x3600182a1025,0x4e00292a1026,0x4f0029291027,0x390019281027,0x510029281028,0x53002a271029,0x490021260f2a,0x55002a26102a,0x57002b25102b,0x4c0022250f2b,0x4e0023240f2c,0x510024230f2d,0x540025220f2e,0x570026210f2f,0x49001c210e2f,0x4c001d200e30,0x61002a200e31,0x50001f1f0e31,0x5400201e0e32,0x5800221d0e33,0x5c00241c0e34,0x32000c1b0d34,0x4f001a1b0d35,0x39000e1a0d35,0x53001c1a0d36,0x3f0011190d36,0x58001e190d37,0x440013180d37,0x250006180c37,0x5c0020180d38,0x4a0016170d38,0x2e0008170c38,0x4c0015170c39,0x35000b160c39,0x3c000d150c3a,0x190002140c3a,0x430010140c3b,0x180002140b3b,0x240004130b3c,0x110b3c,0x110b3d,0x100a3d,0x100a3e,0x10093e,0x100a3f,0x10093f,0x10083f,0x10073f,0x10073e,0x10063e,0x10063d,0x11063d,0x11063c,0x12053c,0x12053b,0x13053b]
  | 44 => #[0x13053a,0x13043a,0x140439,0x140438,0x150438,0x150437,0x160436,0x160336,0x160335,0x170335,0x170334,0x180334,0x180333,0x180233,0x190332,0x190232,0x190231,0x1a0231,0x1a0230,0x1b0230,0x1b022f,0x1c022e,0x1c012e,0x1d012d,0x1e012c,0x1f012c,0x1f012b,0x20012a,0x20002a,0x200129,0x210129,0x210028,0x220028,0x220027,0x230027,0x230026,0x240026,0x240025,0x250025,0x250024,0x260024,0x260023,0x270022,0x280021,0x290020,0x29001f,0x2a001f,0x2a001e,0x2b001e,0x2b001d,0x2c001c,0x2d001b,0x2d001a,0x2e001a,0x2e0019,0x2f0019,0x2f0018,0x300017,0x310016,0x310015,0x320015,0x320014,0x330014,0x330013]
  | 45 => #[0x340012,0x350011,0x350010,0x36000f,0x37000e,0x37000d,0x38000c,0x39000b,0x39000a,0x3a0009,0x3a0008,0x3b0008,0x3b0007,0x3c0006,0x3c0005,0x3d0004,0x3d0003,0x3e0001,0x3f0001,0x6d006143010d,0x6f006143010e,0x7c007044010f,0x7e0070440110,0x800070440111,0x820070440112,0x840070440113,0x860070440114,0x920070440214,0x950070440215,0x980070440216,0x9b0070440217,0x9e0070440218,0xa10070440219,0xae007044031a,0xb1007044031b,0xa6007044021b,0xb4007044031c,0xb8007044031d,0xbb007044031e,0xbe007044031f,0xc20070440320,0xc90061430421,0xcd0061430422,0xd10061430423,0xd40061430424,0xcf004f420424,0xd3004f420425,0xd6004f420426,0xda004f420427,0xe4004f420527,0xe30048410528,0xe70048410529,0xe6004840052a,0xea004840052b,0xf4005640062b,0xf300563f062c,0xf700563f062d,0xf600553e062e,0xfb00553e062f,0xfa00553d0630,0xf900553c0631,0x10300623c0731,0x10700623c0732,0x10200613b0732]
  | 46 => #[0x10700623b0733,0x10700613a0734,0x110006d390835,0x1020060380735,0x110006d380836,0x111006c370837,0x111006b360838,0x10c006a350838,0x1150076350938,0x11b0077350939,0x1160076340939,0x11c007634093a,0x117007533093a,0x112007332093a,0x117007432093b,0x1210080320a3b,0x11c007e310a3b,0x112007331093b,0x122007f310a3c,0x11d007e300a3c,0x118007c2f0a3c,0x11e007d2f0a3d,0x119007b2e0a3d,0x11d00842d0b3d,0x11e00842c0b3e,0x11900822b0b3e,0x114007f2a0b3e,0x116007f290b3f,0x11f0089290c3f,0x11a0087280c3f,0x1150085270c3f,0x10f0082260c3f,0x118008c260d3f,0x1120089250d3f,0x10a007f250c3f,0x10d0086240d3f,0x1080083230d3f,0x10a008a220e3f,0xfc0083210e3e,0xf6007f200e3e,0xed007b200e3d,0xef00801f0f3d,0xdf00771e0f3c,0xe700801e103c,0xde007b1e103b,0xd600721e0f3b,0xd700761d103b,0xcc00701d103a,0xc2006a1d1039,0xc900721d1139,0xbe006c1d1138,0xb300641d1137,0xa6005c1d1136,0x9900541d1135,0xa2005c1d1235,0x9400531d1234,0x8500491d1233,0x75003d1d1232,0x7a00441e1331,0x5e002e1e1230,0x6800371e1330,0x5300271e132f,0x3700141e132e,0x4e00241f132e]
  | 47 => #[0x3000101f132d,0xf00021f142c,0x39001720142c,0x20142b,0x20142a,0x21142a,0x211429,0x211428,0x221428,0x221427,0x221426,0x231526,0x231525,0x241524,0x241523,0x251523,0x251522,0x261521,0x261520,0x271520,0x27161f,0x28161f,0x28161e,0x29161d,0x29161c,0x2a161c,0x2a161b,0x2b161a,0x2b171a,0x2c1719,0x2c1618,0x2c1718,0x2d1717,0x2e1717,0x2e1716,0x2e1715,0x2f1715,0x301714,0x301713,0x301813,0x311812,0x321811,0x321810,0x33180f,0x34180f,0x34180e,0x34180d,0x35180d,0x36180c,0x36180b,0x36190b,0x37190a,0x381909,0x381908,0x391907,0x3a1907,0x3a1906,0x3a1905,0x3b1905,0x3c1904,0x3c1903,0x3c1a03,0x3d1a02,0x3e1a01]
  | 48 => #[0x3e1a00,0x3f1a00,0x401a00,0xd000d401a01,0x380038411a01,0x380038411a02,0x50004f421a03,0x540054421b04,0x670066431b05,0x730072441b05,0x770076441b06,0x860084451b07,0x8b0088451b08,0x980095461b09,0xa500a1471b0a,0xaa00a5471b0b,0xb200ac481b0b,0xb700b0481c0c,0xc200bb491c0d,0xc700bf491c0e,0xce00c54a1c0e,0xd200c94a1c0f,0xdd00d34b1c10,0xe200d64b1c11,0xe800dc4c1c11,0xed00df4c1c12,0xf200e34c1c13,0xf700e84d1c13,0xfd00ed4d1d14,0x10700f54e1d15,0x11100fd4f1d16,0x11601004f1d17,0x11f0108501d18,0x124010b501d19,0x12e0112511d1a,0x1330115511d1b,0x138011b521e1b,0x13d011e521e1c,0x1420121521e1d,0x14c0128531e1e,0x151012a531e1f,0x155012e541e1f,0x15a0130541e20,0x1630136551e21,0x1680138551e22,0x16f013e551f23,0x1720141561f23,0x1770143561f24,0x17d0145561f25,0x185014a571f26,0x18b014c571f27,0x190014e571f28,0x1930150581f28,0x1990152581f29,0x19a0156582029,0x1a0015858202a,0x1a5015a58202b,0x1a8015c59202b,0x1ae015d59202c,0x1b3015f59202d,0x1b9016059202e,0x1be016259202f,0x1c0016759212f,0x1c9016a5a2130]
  | 49 => #[0x1ce016b5a2131,0x1d4016c5a2132,0x1d9016d5a2133,0x1df016e5a2134,0x1e101745a2234,0x1e701755a2235,0x1ed01765a2236,0x1ea0175592236,0x1f201775a2237,0x1f00176592237,0x1f50177592238,0x1f8017d592338,0x1fd017e592339,0x203017f59233a,0x201017e58233a,0x207017f58233b,0x204017e57233b,0x206018457243b,0x20c018557243c,0x210018556243d,0x20d018455243d,0x213018655243e,0x213018a54253e,0x211018454243e,0x211018953253e,0x214018952253f,0x212018851253f,0x20f018750253f,0x212018d50263f,0x20f018b4f263f,0x20d018a4e263f,0x20a01894d263f,0x20801874c263f,0x20a018d4c273f,0x207018b4b273f,0x20101894b273e,0x1fe01884a273e,0x1fc018649273e,0x1f9018448273e,0x1f0018047273d,0x1f2018547283d,0x1ef018346283d,0x1ed017f46273d,0x1e5017e45283c,0x1e3017d44283c,0x1d9017843283b,0x1d6017542283b,0x1cf017242283a,0x1d1017642293a,0x1ce017441293a,0x1c70171412939,0x1c4016e402939,0x1ba01683f2938,0x1af01613e2937,0x1a8015d3e2936,0x1a6015e3d2a36,0x19d01563d2935,0x19f01593d2a35,0x19b01563c2a35,0x19301523c2a34,0x190014e3b2a34,0x188014a3b2a33,0x18101453b2a32,0x17d01413a2a32]
  | 50 => #[0x175013c3a2a31,0x16d01373a2a30,0x16b0136392b30,0x1630131392b2f,0x15b012b392b2e,0x1570127382b2e,0x14f0122382b2d,0x147011c382b2c,0x1420118372b2c,0x13a0112372b2b,0x132010b372b2a,0x12a0105372b29,0x12b0107372c29,0x11e00fc362c28,0x11500f5362c27,0x10d00ee362c26,0x10400e7362c25,0xfb00e0362c24,0xf200d9362c23,0xe900d1362c22,0xe000c9362c21,0xd900c3352c21,0xd700c1362c20,0xd800c3362d20,0xcf00bb362d1f,0xbd00ab352d1e,0xc500b2362d1e,0xbb00a9362d1d,0xb100a0362d1c,0xa60097362d1b,0x9b008d362d1a,0x8f0082362d19,0x830077362d18,0x76006b362d17,0x68005e362d16,0x77006d372e16,0x690060372e15,0x5a0051372e14,0x480041372e13,0x32002b372e12,0x4a0043382e12,0x35002f382e11,0x10000b382e10,0x382e0f,0x392e0e,0x392e0d,0x392e0c,0x392e0b,0x3a2f0b,0x3a2f0a,0x3b2f09,0x3b2f08,0x3b2f07,0x3c2f06,0x3c2f05,0x3d2f04,0x3d2f03,0x3e2f02,0x3e2f01]
  | _ => #[]

def packedEntry (i : ℕ) : ℕ := ((packedRows (i/64))[i%64]?).getD 0
def packedBin (i : ℕ) : Bin :=
  ⟨packedEntry i%256,(packedEntry i >>> 8)%256,((packedEntry i >>> 16)%256:ℤ)-64⟩
def packedHeights (i : ℕ) : ℕ×ℕ := ((packedEntry i >>> 24)%65536,(packedEntry i >>> 40)%65536)
def validPacked (i : ℕ) : Prop :=
  localGrid.valid 6 1 localCaps (2/5) (151/200) (packedBin i) (packedHeights i)
instance (i : ℕ) : Decidable (validPacked i) := by unfold validPacked; infer_instance
def refAt (a : Array ℕ) (i : ℕ) : ℕ := ((a[i/16]?.getD 0) >>> (16*(i%16)))%65536
def refOK (phase : Phase) (a : Array ℕ) (i : ℕ) : Prop :=
  let k := refAt a i
  let s := localGrid.bin 7 1 phase i
  let t := packedBin k
  k < 3259 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3232 : ∀ i : Fin 27, validPacked (3232+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3259) : validPacked i := by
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
  have hh := validCert_3232 ⟨i-3232,by omega⟩
  convert hh using 1 <;> simp <;> omega
def localPhase0 : Phase := ⟨439,36,512,64⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050004000400030002000200010000,0x17001600150014001400130012001200110010000f000e000d000c000c000b,0x22002100200020001f001e001e001d001c001c001b001b001a001900190018,0x2c002c002b002b002a00290029002800270026002600250025002400240023,0x3600350034003400330033003300320032003100310030002f002e002e002d,0x3f003e003e003e003d003d003d003c003c003b003b003b003a003900380037,0x47004600460046004600450045004500440043004300430042004100400040,0x4d004d004c004c004c004c004c004c004b0049004a00490049004800480048,0x5100510051004f005100510050004f004f004e004e004e004e004d004e004e,0x54005400520053005300520052005200520051005100510051005100510051,0x59005800580057005700560056005600560055005500550055005400540054,0x6100610060005f005f005e005e005d005c005c005c005b005b005b005a0059,0x6c006b006b006a006a00690068006700660066006500640064006300630062,0x760075007400730073007200720071007100700070006f006e006e006d006d,0x810080007f007f007e007e007d007c007c007b007a00790079007800780077,0x8d008c008c008b008a00890089008800870086008600850084008300830082,0x990099009800970096009500950094009300930092009100910090008f008e,0xa600a500a400a300a200a100a100a0009f009e009e009d009c009c009b009a,0xb200b100b000b000af00ae00ae00ad00ac00ab00ab00ab00aa00a900a800a7,0xbc00bb00bb00ba00ba00b900b800b800b700b600b600b500b400b300b300b2,0xc800c700c600c600c500c400c300c200c200c100c000c000bf00be00be00bd,0xd100d000d000cf00cf00ce00ce00cd00cc00cc00cb00cb00ca00c900c900c8,0xdb00db00da00da00d900d800d700d700d600d600d500d400d300d200d200d2,0xe500e400e300e200e200e100e100e000e000df00df00df00de00dd00dd00dc,0xef00ef00ef00ee00ed00ec00ec00eb00ea00e900e900e800e800e600e700e6,0xf700f700f700f600f500f400f400f400f300f200f200f100f100f000f000f0,0xfd00fd00fd00fc00fc00fb00fb00fa00fa00f900f900f900f900f800f800f8,0x10101000100010001000100010000ff00ff00ff00ff00ff00fe00fe00fe00fe,0x104010401040104010301030103010301030102010201020101010101010101,0x108010801070107010701070106010601060106010501050105010501050104,0x110010f010f010e010e010e010d010c010b010b010b010a010a010901090108,0x11a011a01190118011701160116011501150114011401130112011201110111,0x1250124012401230122012101210120011f011e011e011d011c011c011c011b,0x13201310130012f012e012d012c012b012a012a012901280127012601260125,0x13f013e013d013c013b013a013a013901380137013601350135013401340133,0x14d014c014b014a014901480147014601450144014401430142014101410140,0x15a0159015801570157015601560156015501540153015201510150014f014e,0x166016501650164016401630162016201610160015f015e015d015c015c015b,0x17201710170016f016e016d016d016c016c016b016a016a0169016801680167,0x17c017c017b017b017a01790179017801780177017601750174017301730172,0x186018501850184018401830183018201820181018101800180017f017e017d,0x18e018d018c018c018c018b018b018a018a0189018901880188018701870187,0x19501950194019401940193019301930192019201920191019101900190018f,0x19c019d019c019c019b019b019b019a01990199019801980197019701960195,0x1a501a401a401a401a401a301a301a201a201a101a001a001a0019f019f019e,0x1ad01ac01ac01ab01a901aa01a901a801a801a701a701a701a601a601a601a5,0x1b301b301b301b201b201b201b101b101b001af01af01af01ae01ae01ad01ad,0x1bb01ba01ba01ba01b901b801b801b701b701b701b601b501b501b401b401b4,0x1c401c301c201c201c101c101c101c001bf01bf01be01be01bd01bc01bc01bc,0x1cc01cc01cc01cb01ca01c901c901c801c801c701c701c701c601c501c501c4,0x1d601d601d501d501d401d401d301d301d201d201d101d001cf01ce01cd01cd,0x1e001e001df01df01de01dd01dd01dc01dc01db01da01d901d801d801d801d7,0x1ed01ed01ec01eb01ea01e901e801e701e601e601e501e401e301e201e201e1,0x1f901f801f701f601f501f501f401f301f301f201f201f101f001ef01ef01ee,0x2070206020502040203020202010200020001ff01fe01fd01fc01fb01fb01fa,0x215021402140213021202110210020f020e020d020c020b020a020902090208,0x222022102210220021f021e021e021d021d021c021b021a0219021802170216,0x22f022e022e022d022c022b022b022a02290228022802270226022502240223,0x23e023d023c023b023a023a0239023802370236023502340233023202310230,0x24a0249024802480247024602460245024502440243024202410240023f023e,0x2550254025402540253025302520251025102500250024f024e024d024c024b,0x25b025c025b025b025a025a025a025902580258025802570257025602550255,0x2600260025f025f025f025e025e025e025e025e025d025d025d025d025d025b,0x264026402640262026202630262026202610261026102610261026002600260,0x26a026a026a0269026802680267026602660266026602650265026502650264,0x27302720271027102710270026f026f026e026e026d026c026c026b026b026b,0x27e027d027d027c027b027a027a027a02790278027802770276027502740274,0x2880288028702860285028402840283028302820281028102800280027f027e,0x29302920292029102910290028f028e028d028c028c028b028b028a02890289,0x29f029e029e029d029c029c029b029a02990298029702970296029502950294,0x2ac02ab02aa02a902a802a702a702a602a502a502a502a402a302a202a102a0,0x2b802b702b702b602b502b502b402b302b302b202b102b002af02ae02ae02ad,0x2c302c202c202c102c002c002bf02be02bd02bd02bc02bc02bb02ba02ba02b9,0x2d002cf02ce02cd02cc02cb02cb02ca02c902c802c702c702c602c602c502c4,0x2de02dd02dc02db02da02d902d802d702d602d502d402d402d302d202d202d1,0x2ec02eb02ea02e902e802e802e702e602e502e402e302e202e102e102e002df,0x2fa02f902f802f702f602f502f402f302f302f202f202f102f002ef02ee02ed,0x30803080307030603050304030303020301030002ff02fe02fd02fc02fb02fb,0x313031203110310030f030e030e030d030d030c030c030c030b030a03090309,0x31e031d031d031c031c031c031b031a031a0319031803170316031603150314,0x3270327032603250325032403240323032303230322032103210320031f031e,0x32d032d032d032d032d032d032d032c032b032a032903290329032903290328,0x32f032f032e032e032e032e032e032e032e032e032e032e032e032e032d032d,0x33403330333033303330332033203300330033103300330033003300330032f,0x33b033a03390339033803380338033803370336033603360335033503340334,0x3440344034403430342034103410340033e033f033e033d033d033d033c033b,0x3500350034f034e034d034c034b034a034a0349034903480347034603450345,0x35b035a035a0359035903580358035703570356035503540353035203520351,0x36803670367036603650364036303620362036103610360035f035e035d035c,0x3760375037403730372037203710370036f036e036d036c036b036a03690368,0x3830382038203810380037f037e037d037c037b037a03790379037803780377,0x38e038d038d038c038b038a038a038903880388038803870386038503840384,0x39a0399039903980397039603960395039403940393039203910390038f038f,0x3a403a303a303a203a203a103a003a0039f039e039e039d039c039c039b039b,0x3af03ae03ad03ac03ab03ab03aa03aa03a903a803a803a703a703a603a503a5,0x3b803b703b703b703b603b503b403b403b303b203b203b103b103b003b003af,0x3c103c103c003bf03bf03be03bd03bc03bc03bb03bb03bb03ba03b903b903b9,0x3cb03ca03ca03ca03c903c803c803c703c603c503c403c403c403c303c303c2,0x3d403d303d303d303d203d203d103d003d003cf03ce03ce03cd03cd03cc03cb,0x3dd03dc03db03db03da03d903d903d803d803d803d703d703d603d503d503d4,0x3e303e303e203e203e203e103e003e003e003df03df03df03de03de03dd03dd,0x3ec03eb03ea03e903e903e803e803e803e803e703e603e503e503e403e403e3,0x3f303f303f303f003f203f003f103f003ef03ee03ed03ed03ec03ec03ec03ec,0x3fa03fa03f903f803f803f803f803f703f703f603f603f603f503f503f403f4,0x4020402040204010400040003ff03fe03fe03fd03fd03fc03fc03fc03fb03fb,0x40d040d040c040b040a040a0409040804070407040604050404040404030403,0x419041804180417041604160415041404130412041204110410040f040f040e,0x426042504240423042204210420041f041e041d041d041c041b041b041a0419,0x43404330433043204310430042f042e042d042c042b042a0429042804280427,0x44204410440043f043e043e043d043c043b043a043a04390438043704360435,0x450044f044e044e044d044c044b044a04490448044704460445044404430443,0x45f045e045d045c045b045a0459045904580457045604550454045304520451,0x46c046b046b046a046904680467046604650464046404630462046104610460,0x47604750475047404740473047304720472047104700470046f046e046d046d,0x47f047f047e047e047e047d047d047c047c047b047b047a047a047904780477,0x487048704860485048504840483048304830482048204810481048004800480,0x48e048d048d048d048d048c048c048b048b048a048904890489048804880488,0x494049404930492049204920492049104910491049104910490048f048e048e,0x49b049b049a049a049a04990498049804980497049704970496049604950494,0x4a104a004a004a004a0049f049f049e049e049e049d049d049d049c049c049c,0x4ab04aa04a904a804a704a704a704a604a504a404a404a404a404a304a204a1,0x4b604b604b504b404b304b204b104b104b004af04af04ae04ad04ad04ac04ab,0x4c104c104c004bf04be04bd04bc04bb04bb04ba04ba04ba04b904b804b804b7,0x4cc04cb04cb04ca04c904c804c804c704c704c604c504c504c404c304c204c2,0x4d704d604d604d504d504d404d404d304d204d204d104d004cf04ce04cd04cd,0x4e104e004e004df04de04de04dd04dd04dc04db04db04da04d904d904d804d8,0x4ee04ed04ec04eb04ea04e904e904e804e704e704e604e504e504e404e304e2,0x4f804f804f704f604f604f504f404f304f304f204f104f104f004ef]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1024 : ∀ i : Fin 32, refOK localPhase0 refs0 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1056 : ∀ i : Fin 32, refOK localPhase0 refs0 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1088 : ∀ i : Fin 32, refOK localPhase0 refs0 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1120 : ∀ i : Fin 32, refOK localPhase0 refs0 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1152 : ∀ i : Fin 32, refOK localPhase0 refs0 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1184 : ∀ i : Fin 32, refOK localPhase0 refs0 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1216 : ∀ i : Fin 32, refOK localPhase0 refs0 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1248 : ∀ i : Fin 32, refOK localPhase0 refs0 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1280 : ∀ i : Fin 32, refOK localPhase0 refs0 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1312 : ∀ i : Fin 32, refOK localPhase0 refs0 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1344 : ∀ i : Fin 32, refOK localPhase0 refs0 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1376 : ∀ i : Fin 32, refOK localPhase0 refs0 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1408 : ∀ i : Fin 32, refOK localPhase0 refs0 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1440 : ∀ i : Fin 32, refOK localPhase0 refs0 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1472 : ∀ i : Fin 32, refOK localPhase0 refs0 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1504 : ∀ i : Fin 32, refOK localPhase0 refs0 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1536 : ∀ i : Fin 32, refOK localPhase0 refs0 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1568 : ∀ i : Fin 32, refOK localPhase0 refs0 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1600 : ∀ i : Fin 32, refOK localPhase0 refs0 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1632 : ∀ i : Fin 32, refOK localPhase0 refs0 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1664 : ∀ i : Fin 32, refOK localPhase0 refs0 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1696 : ∀ i : Fin 32, refOK localPhase0 refs0 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1728 : ∀ i : Fin 32, refOK localPhase0 refs0 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1760 : ∀ i : Fin 32, refOK localPhase0 refs0 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1792 : ∀ i : Fin 32, refOK localPhase0 refs0 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1824 : ∀ i : Fin 32, refOK localPhase0 refs0 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1856 : ∀ i : Fin 32, refOK localPhase0 refs0 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1888 : ∀ i : Fin 32, refOK localPhase0 refs0 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1920 : ∀ i : Fin 32, refOK localPhase0 refs0 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1952 : ∀ i : Fin 32, refOK localPhase0 refs0 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_1984 : ∀ i : Fin 32, refOK localPhase0 refs0 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked0_2016 : ∀ i : Fin 32, refOK localPhase0 refs0 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked0 (i : ℕ) (hi : i < 2048) : refOK localPhase0 refs0 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked0_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked0_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked0_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked0_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked0_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked0_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked0_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked0_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked0_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked0_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked0_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked0_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked0_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked0_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked0_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked0_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked0_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked0_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked0_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked0_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked0_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked0_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked0_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked0_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked0_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked0_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked0_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked0_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked0_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked0_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked0_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked0_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked0_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked0 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase0 localHeights0 i := by
  have ok := refChecked0 i hi
  have eq : localGrid.bin 7 1 localPhase0 i = packedBin (refAt refs0 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights0
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass0 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights0 i).1+(localHeights0 i).2) := by decide +kernel

def localPhase1 : Phase := ⟨475,37,512,64⟩
def refs1 : Array ℕ := #[0xb04f900090009000800070007000600050004000400030002000200010000,0x1704ff001504fe001404fd0012001204fc00100010000e04fb000c000c04fa,0x507002205060020050505040504001d0503001c0502001b0501001900190500,0x50e002c050d050d050c0029002900290027050b0026050a0025050900240508,0x3605140513003405120033003305110032051000310030050f002f002f002d,0x40003e003e003e0518003d003d0517003c05160516003b0515003900380039,0x47004600460046004600450045004500440043004300430042004100400040,0x4d004d004c004c004c004c004c004c00490049004a00490049004800480048,0x5100510051005100510051051900510051004d004d004d004d004d004d004d,0x550055051a051b051b051a051a005200520052005200520052005200520051,0x51f051f0059051e051e051e005700570057051d051c051c051c051c00550055,0x52505240524052305230523005f05220522005d005d0521052105210520051f,0x52e052e006c052d052c052b052a052905290067006705280528052705260526,0x53a053905390538053805370536053505340533053205310531006f0530052f,0x54505450544054405430542054105400540053f053e053d053c053b053b053a,0x550054f054f054e008b054d054d054c054b054a054905480548054705470546,0x559055900980098055805570095055605550555009205540554055305520551,0xa600a500a400a300a3055d055d00a0009f009e009e055c055b009c009b055a,0xb200b100b000b000af00ae00ae00ad00ac00ab00ab00ab00aa00a900a800a7,0x560055f055f055e055e00b900b800b800b700b600b600b500b400b300b300b2,0x56b056a056905690568056705660565056505640563056300bf056205620561,0x57705760575057405740573057205710570056f056e056e056d056c056c056b,0x582058105800580057f057f057e057d057c057b057a057a0579057805780578,0x58d058c058b058a058905880588058705870586058605860585058405830583,0x5980598059805970596059505950594059305920591059105910590058f058e,0x59d059d00f800f8059c059b059b059b059a059a059a00f300f3059905990599,0xff00ff00fe00fe00fe059f059f059f059f00fb00fb00fb00fa059e059e059e,0x5a005a005a005a0010101010101010101010100010001000100010000ff00ff,0x5a305a305a305a305a205a205a205a205a205a205a205a205a105a005a005a0,0x5a705a705a605a605a605a605a505a505a505a505a405a405a405a405a405a3,0x10f010f010f05a905a905a9010c010c010b05a805a8010901090109010905a7,0x11a011a01190118011601160116011505ab01140114011201120112011105aa,0x12505ac012401230122012101210120011f011e011e011d011c011c011c011b,0x13201320130012f012e012d012d012b012a012a012901280127012601260125,0x13f013e013d013c013b013a013a05b001380138013605af013505ae013405ad,0x14d014c014b014a014a01480147014601450144014401430142014101410140,0x15a01590158015701570156015601560155015401530152015101500150014e,0x16605b305b3016405b20163016205b10161015f015f015e015d015c015c015b,0x5bc05bb016f016f05ba05b905b9016c05b805b7016a05b605b50168016805b4,0x5c505c505c405c405c305c205c205c105c105c0017505bf05be05bd05bd0172,0x5d005cf05ce05cd05cd05cc05cc05cb05cb05ca05c905c805c805c705c705c6,0x5d905d805d705d705d705d605d605d505d505d405d405d305d305d105d205d1,0x5e205e205e105e105e005df05df05df05de05de05de05dd05dd05dc05db05da,0x5eb05ea05e905e905e805e705e705e705e605e505e505e505e405e405e405e3,0x1a805f005f005ef05ef05ef05ee05ee05ee05ed05ed05ed05ec05ec05ec05eb,0x1af01af01af05f205f201ae05f105f105f101ab01ab01a901a901a901a801a8,0x5f705f705f605f605f605f505f505f505f405f405f305f305f305f301b001b0,0x5ff05fe05fe05fe05fe05fd05fd05fd05fc05fc05fb05fa05f905f905f805f8,0x60606050604060406030603060306020602060106000600060005ff05ff05ff,0x60e060d060d060c060b060b060b060a060a0609060906090608060706070606,0x61a061a0619061906180618061706160615061506140613061206110610060f,0x62406240623062306220621062106200620061f061e061d061c061c061c061b,0x1ed062e062d01eb062c062b062a06290628062801e4062706260625062501e1,0x63501f801f7063401f50633063201f3063101f201f2063001f001ef062f01ee,0x2070206020502040203020202010200020001fe01fe01fd01fc01fb01fb01fa,0x215021402140213021202110210020f020e020d020c020b020a020902090208,0x222022102210220021f021e021e021d021d021c021b021a0219021802170216,0x22f022e022e022d022c022b022b022a02290228022802270226022502240223,0x23e023d023c023b023a023a0239023802370236023502340233023202310230,0x24a0249024802480247024602460245024502440243024202410240023f023e,0x63a02540254063906380638025102510637024f024f024f024e0636024b024b,0x63f0640063f063f063e063e063e0258063d063d0258063c063c063b063a063a,0x64606450644064406440643064306430643064306410642064106410641063f,0x266026602650648064802650647064706470647026202620262064606460646,0x26c026c026c064a064a064a0649064906490649026702670267026702660266,0x27606510650065006500272064f064f064e064e064d064c064c064b064b064b,0x65c065b065b065a065906580657065706570656065606550654065306520652,0x665066506640663066206610661066006600660065f065f065e065e065d065c,0x67206710670066f066f066e066d066c066b066a066906680668066706660666,0x67d067c067c067b067a06790678067806770676067506750674067306730672,0x688068806870686068506840684068306820682068206810680067f067e067d,0x69106900690068f068e068e068d02b302b302b202b2068c068b068a068a0689,0x2c302c202c202c102c002c002bf02be06960696069506950694069306930692,0x69902cf02ce0698069702cb02cb02ca02ca02c802c702c702c602c602c502c4,0x6a002dd02dd069f02da069e069d02d702d7069c02d402d4069b02d202d2069a,0x6aa06a902eb06a806a706a706a602e706a506a406a306a206a106a102e002e0,0x6b506b402f906b306b206b106b006af06af06ae06ae06ad06ac02f006ab06ab,0x6be06bd06bc030706bb030506ba030306b906b906b806b806b706b706b606b6,0x6ca06c906c8031106c706c7030f06c606c506c406c306c306c206c106c006bf,0x6d2031e031e06d106d006d006cf06ce06ce06cd06cc06cc06cb06cb06cb06ca,0x6d706d706d60326032606d506d5032403240324032406d406d406d406d306d2,0x32d032d032d032d032d032d032d032c032b032a032b032b032b032b032b0329,0x32f032f032e032e032e032e032e032e032e032e032e032e032e032e032d032d,0x33403330333033303330332033203300330033103300330033003300330032f,0x33b033a03390339033803380338033803370336033603360335033503340334,0x6d906d90344034303430341034106d8033e033f033e033d033d033d033c033b,0x6de0350035006dd034e034c034b06dc034a06db034903480348034706da06da,0x6e606e506e506e406e406e306e306e206e206e106e00354035406df06df0351,0x36806eb036706ea03650365036306e9036206e8036106e7035f035f035d035d,0x6f2037506f1037306f0037206ef06ee0370036e036d06ed036b036b036906ec,0x3830382038203810380037f06f5037d037c037b037a06f4037906f303780377,0x6f7038d038d038c038b038a038a038903880388038803870386038506f60384,0x39a03990399039806f906f806f80395039403940393039103910390038f038f,0x7030702070207010701070006ff06ff06fe06fd06fd06fc06fb06fb06fa06fa,0x70d070c070c070b070a070a0709070907080707070707060706070507040704,0x7160715071507150714071307130713071207110710070f070f070e070e070d,0x72107210720071f071f071e071d071c071c071b071a071a0719071807170717,0x72a072907280728072807270726072607250725072407240724072307220722,0x3d607310731073007300730072f072f072e072e072d072d072d072d072c072b,0x3df03df073907380737073707360736073603da073507340733073307320732,0x73e073d073d03e403e403e4073c073b073b073b073a073a073a073a03e003e0,0x745074507440743074307430742074207420742074107400740073f073e073e,0x74c074c074b074907490749074a074907480747074607460745074507450745,0x75307530752075107510751075107500750074f074f074f074e074e074d074d,0x75d075d075d075c075b075a0759075807580757075707560756075507540754,0x76407640763040b07620762040807610760076004050405075f075f075e075e,0x76904180418076804160767041504140766041204120410041007650765040e,0x426042504240423042204210420041f041e041d041d041c041b041b076a0419,0x43404330433043204310430042f042e042d042c042b042a0429042804280427,0x44204410440043f043e043e043d043c043b043a043a04390438043704360435,0x450044f044e044e044d044c044b044a04490447044704460445044404430443,0x45f045e045d045b045b076c04590459076b0457045604550454045304520451,0x77207710771046904690770076f0466076e0464046404620462076d076d0460,0x77907780778077707770776077607750775047104700774046e046e046d0773,0x7810781078007800780077f077f077e077e077d077d077c077c077b077a0476,0x788078807880787078707860785078507850784078407830783078207820782,0x7910790078f078f078f078e078e078d078d078c078b078b078b078a07890789,0x797079707960796079607950795079407930793079307930793079207910791,0x79b079b049d049d049c049c079a079907990799079807980798079807970797,0x7a107a007a004a204a204a204a1079f079f079e079d079c079c079c079b079b,0x7a707a707a607a507a507a507a407a407a307a307a307a207a207a207a107a1,0x7b307b207b107b007af07ae07ae07ad07ac07ac07ab07aa07aa07aa07a907a8,0x7bd07bd07bc07bb07ba07ba07b907b807b807b707b607b607b507b507b407b3,0x7c807c707c607c607c507c407c407c307c207c107c007c007bf07bf07be07be,0x7d507d407d307d207d207d107d007cf07ce07ce07cd07cc07cb07ca07c907c9,0x7df04e004e007de07dd07dd07dc07dc07db07da07da07d907d807d707d607d6,0x4ee04ed04ec07e807e704e904e907e607e507e507e404e507e307e207e107e0,0x4f804f804f704f604f604f507ea04f304f307e904f104f104f004ee]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1024 : ∀ i : Fin 32, refOK localPhase1 refs1 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1056 : ∀ i : Fin 32, refOK localPhase1 refs1 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1088 : ∀ i : Fin 32, refOK localPhase1 refs1 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1120 : ∀ i : Fin 32, refOK localPhase1 refs1 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1152 : ∀ i : Fin 32, refOK localPhase1 refs1 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1184 : ∀ i : Fin 32, refOK localPhase1 refs1 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1216 : ∀ i : Fin 32, refOK localPhase1 refs1 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1248 : ∀ i : Fin 32, refOK localPhase1 refs1 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1280 : ∀ i : Fin 32, refOK localPhase1 refs1 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1312 : ∀ i : Fin 32, refOK localPhase1 refs1 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1344 : ∀ i : Fin 32, refOK localPhase1 refs1 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1376 : ∀ i : Fin 32, refOK localPhase1 refs1 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1408 : ∀ i : Fin 32, refOK localPhase1 refs1 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1440 : ∀ i : Fin 32, refOK localPhase1 refs1 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1472 : ∀ i : Fin 32, refOK localPhase1 refs1 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1504 : ∀ i : Fin 32, refOK localPhase1 refs1 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1536 : ∀ i : Fin 32, refOK localPhase1 refs1 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1568 : ∀ i : Fin 32, refOK localPhase1 refs1 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1600 : ∀ i : Fin 32, refOK localPhase1 refs1 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1632 : ∀ i : Fin 32, refOK localPhase1 refs1 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1664 : ∀ i : Fin 32, refOK localPhase1 refs1 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1696 : ∀ i : Fin 32, refOK localPhase1 refs1 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1728 : ∀ i : Fin 32, refOK localPhase1 refs1 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1760 : ∀ i : Fin 32, refOK localPhase1 refs1 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1792 : ∀ i : Fin 32, refOK localPhase1 refs1 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1824 : ∀ i : Fin 32, refOK localPhase1 refs1 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1856 : ∀ i : Fin 32, refOK localPhase1 refs1 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1888 : ∀ i : Fin 32, refOK localPhase1 refs1 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1920 : ∀ i : Fin 32, refOK localPhase1 refs1 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1952 : ∀ i : Fin 32, refOK localPhase1 refs1 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_1984 : ∀ i : Fin 32, refOK localPhase1 refs1 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked1_2016 : ∀ i : Fin 32, refOK localPhase1 refs1 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked1 (i : ℕ) (hi : i < 2048) : refOK localPhase1 refs1 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked1_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked1_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked1_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked1_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked1_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked1_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked1_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked1_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked1_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked1_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked1_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked1_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked1_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked1_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked1_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked1_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked1_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked1_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked1_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked1_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked1_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked1_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked1_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked1_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked1_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked1_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked1_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked1_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked1_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked1_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked1_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked1_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked1_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked1 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase1 localHeights1 i := by
  have ok := refChecked1 i hi
  have eq : localGrid.bin 7 1 localPhase1 i = packedBin (refAt refs1 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights1
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass1 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights1 i).1+(localHeights1 i).2) := by decide +kernel

def localPhase2 : Phase := ⟨439,73,576,64⟩
def refs2 : Array ℕ := #[0x7f507f407f307f307f207f107f107f007ef07ee07ee07ed07ec07ec07eb0206,0x8010800080007ff07ff07fe07fd07fc07fb07fa07fa07f907f807f707f607f5,0x80e080d080c080b080a0809080908080807080608050805062b080408030802,0x81b081a0819081808170816081608160815081408130812081108100810080f,0x827082708260826082508240823082208210820081f081e081d081d081d081c,0x831082f0830082f082e082d082d082c082c082b082a082a0829082808280828,0x83a083908390839083808370837083708360835083508350834083308320832,0x83f083f083e083e083e083e083d083d083c083c083c083c083c083b083a083a,0x84108410841084108410841084008400840083f083f083f083f083f083f083f,0x845084408430843084308430843084208420842084208420842084208420842,0x84d084c084c084b084a084a084a084a08490847084808470846084508450845,0x8560855085408530852085208520851085008500850084f084f084e084e084d,0x8610861086108600860085f085f085e085d085d085c085b085a085908580857,0x86d086c086c086b086a08690868086708660865086508640864086308620862,0x87b087b087a0879087808770876087508740873087208710870086f086e086d,0x887088608860885088408830883088208810880087f087e087e087d087d087c,0x89308930892089208910890088f088e088d088c088b088a088a088908890888,0x89f089f089e089d089d089c089c089b089a0899089908980897089608950894,0x8a708a608a508a508a408a308a308a208a101560156015601550154015408a0,0x8b108b008b008af08af08ae08ad08ad08ac08ab08ab08aa08a908a808a808a7,0x8bd08bc08bb08bb08ba08b908b908b808b808b708b608b608b508b408b308b2,0x8c708c608c608c508c408c308c308c208c108c108c008c008bf08be08be08bd,0x8d108d108d008d008cf08cf08ce08ce08cd08cd08cc08cb08ca08c908c808c8,0xe500e500e200e208d908d808d808d708d708d608d508d508d408d308d308d2,0xef00ef00ee00ee00ed00ec00ec00eb00ea00e900e800e800e800e600e608da,0xf700f700f600f600f500f400f400f400f200f200f100f100f100f000f000f0,0xfd00fd00fc00fc00fc00fa00fa00fa00f900f900f900f908db00f800f800f7,0x10001000100010000ff00ff00ff00ff00ff00fe00fe00fe00fe00fe00fd00fd,0x104010408dc08dc010201020102010201020102010201020101010101000100,0x8df08df08de08de08de08de08dd08dd01060106010501050105010501050104,0x1100110011008e208e2010e010d010d08e108e108e108e0010a010a010a08df,0x8ea08e9011a08e808e70117011708e6011508e508e508e40113011308e308e3,0x8f708f608f608f508f408f308f208f108f008ef08ef08ee08ed08ec08ec08eb,0x901090008ff08fe08fe08fd08fd08fc08fb08fb08fa08fa08f908f808f808f7,0x90d090d090c090c090b090a0909090809070907090609050904090309030902,0x91b091a09190918091809170916091509140913091209110910090f090f090e,0x924092309220921092100ab00ab00ab00aa00a90920091f091e091d091d091c,0x930092f092e092d092d092c092b092b092a0929092909280927092609260925,0x93c093b093a093a093909380938093709370936093509340933093209320931,0x94809470946094609450944094409430943094209410940093f093e093e093d,0x95109500950094f094f094e094e094d094d094c094c094b094b094a094a0949,0x95b095b095a0959095809570956095509550954095409530953095209520952,0x9630963096209620962096109610960095f095f095f095e095d095c095c095c,0x96a096a096a096a096909690969096809670967096609660965096509640963,0x973097209710971097009700970096f096f096e096d096d096d096c096c096b,0x979097809780978097709770977097609760976097509750974097409740973,0x98109810981098009800980097f097f097e097d097d097c097a097b097a0979,0x98a098909890988098809870987098609860985098409830983098209820982,0x994099309920991098f0990098f098e098e098e098d098d098c098b098b098b,0x99b099b099a0999099809980998099709970996099609960995099509950994,0x9a409a309a209a209a109a109a009a0099f099f099e099e099d099d099c099c,0x9ae09ae09ad09ad09ac09ab09ab09aa09aa09a909a909a809a609a709a609a5,0x9bb09bb09ba09b909b809b709b709b609b509b509b409b309b209b109b009af,0x9c709c609c609c509c409c409c309c209c209c109c109c009bf09be09bd09bc,0x9d609d509d509d409d309d209d109d009cf09ce09cd09cc09cb09ca09c909c8,0x9e509e409e409e309e209e109e009df09de09dd09dc09db09da09d909d809d7,0x9f209f109f109f009ef09ee09ee09ed09ed09ec09eb09ea09e909e809e709e6,0xa0009ff09fe09fd09fc09fb09fb09fa09f909f809f809f709f609f509f409f3,0xa0f0a0e0a0d0a0c0a0b0a0b0a0a0a090a080a070a060a050a040a030a020a01,0xa1c0a1b0a1a0a190a180a170a160a150a150a140a130a120a110a100a100a0f,0xa260a250a250a250a240a240a230a230a220a210a210a200a1f0a1e0a1e0a1d,0xa2c0a2c0a2c0a2c0a2b0a2b0a2b0a2a0a2a0a2a0a290a280a280a270a270a27,0xa310a310a310a310a310a300a300a300a300a300a2e0a2f0a2d0a2e0a2d0a2c,0xa380a370a360a360a360a360a350a350a350a350a340a340a340a330a320a32,0xa3d0a3d0a3c0a3b0a3b0a3b0a3a0a3a0a3a0a390a390a390a390a380a380a38,0xa460a450a440a440a430a430a420a410a410a410a400a3f0a3e0a3e0a3e0a3d,0xa500a500a4f0a4e0a4e0a4d0a4d0a4d0a4c0a4b0a4a0a4a0a490a480a470a46,0xa5b0a5b0a5a0a590a580a580a570a560a560a550a540a540a530a530a520a51,0xa660a650a650a640a640a630a630a620a610a600a5f0a5e0a5e0a5d0a5c0a5c,0xa730a720a710a700a6f0a6f0a6e0a6d0a6c0a6c0a6b0a6b0a6a0a690a680a67,0xa7f0a7f0a7e0a7d0a7c0a7b0a7a0a790a780a780a780a770a760a750a750a74,0xa8b0a8a0a8a0a890a880a880a870a860a860a850a840a830a820a810a810a80,0xa980a970a970a960a950a940a930a920a910a910a900a900a8f0a8e0a8d0a8c,0xaa20aa10aa10aa00a9f0a9e0a9e0a9d0a9d0a9c0a9b0a9b0a9a0a9a0a9a0a99,0xaaf0aae0aad0aac0aab0aaa0aaa0aa90aa90aa80aa70aa70aa60aa50aa40aa3,0xabd0abc0abb0aba0ab90ab90ab80ab70ab60ab50ab40ab30ab20ab20ab10ab0,0xac90ac80ac70ac60ac50ac40ac40ac30ac30ac20ac20ac10ac00abf0abe0abe,0xad40ad40ad30ad30ad20ad20ad10ad00acf0ace0acd0acd0acc0acc0acb0aca,0xade0add0adc0adc0adb0adb0adb0ada0ada0ad90ad90ad80ad70ad60ad50ad5,0xaea0aea0aea0ae90ae90ae80ae70ae60ae50ae40ae30ae20ae10ae00ae00adf,0xaf10af10af00af00af00aef0aef0335033503350aee033703370aed0aec0aeb,0xaf50af50af50af50af50af50af50af40af20af30af20af20af20af20af20af2,0xaf70af70af70af60af60af70af60af60af60af60af60af60af60af60af50af5,0xafc0afb0afb0afb0afb0afa0afa0af90af90af90af80af80af80af80af80af7,0xb030b020b020b020b010b010b000b000aff0afe0afe0afe0afd0afd0afc0afc,0xb0c0b0d0b0c0b0b0b0a0b090b090b080b070b070b060b050b050b050b040b03,0xb190b180b180b170b170b160b150b140b140b130b120b110b110b100b0f0b0e,0xb290b280b270b260b250b240b230b220b210b200b1f0b1e0b1d0b1c0b1b0b1a,0xb360b350b340b330b320b320b310b300b2f0b2e0b2d0b2c0b2b0b2b0b2a0b2a,0xb430b420b420b410b400b400b3f0b3e0b3d0b3c0b3b0b3a0b390b390b380b37,0xb4f0b4e0b4e0b4d0b4c0b4b0b4a0b490b480b480b470b460b460b450b450b44,0x6f7038d038d038c038b038a038a03890388038803880b520b5103850b500b50,0xb560b5503990b540b5306f806f80395039403940393039103910390038f038f,0xb610b600b600b5f0b5f0b5e0b5d0b5d0b5c0b5b0b5a0b590b580b580b570b57,0xb6c0b6b0b6b0b6a0b690b690b680b680b670b660b660b650b650b640b630b62,0xb770b760b750b750b740b730b730b730b720b710b700b6f0b6f0b6e0b6e0b6d,0xb800b800b7f0b7f0b7e0b7d0b7c0b7b0b7b0b7a0b7a0b7a0b790b780b780b78,0xb890b880b870b860b860b850b850b850b840b840b830b820b820b810b810b81,0xb950b940b940b930b930b920b910b900b8f0b8e0b8d0b8c0b8c0b8b0b8a0b8a,0xb9c0b9c0b9b0b9b0b9a0b9a0b990b990b980b980b980b980b970b970b960b96,0xba40ba30ba30ba30ba10ba10ba20ba10ba00b9f0b9f0b9e0b9e0b9d0b9d0b9d,0xba90ba90ba80ba70ba70ba70ba70ba60ba60ba60ba60ba50ba50ba50ba40ba4,0xbaf0baf0baf0bae0bae0bac0bad0bac0bab0baa0baa0baa0ba90ba90ba90ba9,0xbb60bb60bb50bb40bb40bb40bb40bb30bb30bb20bb20bb20bb10bb10bb00bb0,0xbbf0bbf0bbe0bbd0bbc0bbc0bbb0bba0bba0bb90bb90bb80bb80bb80bb70bb7,0xbcb0bcb0bca0bc90bc80bc70bc60bc60bc50bc40bc30bc30bc20bc10bc00bc0,0xbd80bd70bd70bd60bd50bd40bd30bd20bd10bd00bd00bcf0bce0bcd0bcd0bcc,0xbe80be70be60be50be40be30be20be10be00bdf0bde0bdd0bdc0bdb0bda0bd9,0xbf60bf50bf50bf40bf30bf20bf10bf00bef0bee0bed0bec0beb0bea0bea0be9,0xc050c040c030c020c010c010c000bff0bfe0bfd0bfc0bfb0bfa0bf90bf80bf7,0xc120c110c100c0f0c0e0c0d0c0d0c0c0c0b0c0a0c0a0c090c080c070c060c06,0xc1f0c1e0c1e0c1d0c1d0c1c0c1b0c1a0c190c180c170c160c150c150c140c13,0xc2b0c2a0c2a0c290c280c270c270c260c250c240c230c220c220c210c210c20,0xc370c360c350c340c330c320c320c310c310c300c2f0c2f0c2e0c2d0c2c0c2c,0xc400c400c3f0c3f0c3f0c3e0c3d0c3c0c3c0c3b0c3b0c3a0c3a0c390c380c37,0xc490c490c480c470c460c450c450c450c450c440c430c420c420c410c410c41,0xc520c510c500c4f0c4f0c4e0c4e0c4e0c4d0c4c0c4c0c4c0c4c0c4b0c4a0c4a,0xc580c560c570c560c560c550c550c540c540c530c530c530c530c520c520c52,0xc5e0c5d0c5d0c5d0c5c0c5c0c5b0c5b0c5a0c5a0c5a0c590c590c590c580c58,0xc650c650c650c650c640c640c630c620c620c610c600c600c5f0c5f0c5f0c5e,0xc6d0c6d0c6d0c6c0c6c0c6b0c6b0c6b0c690c690c6a0c690c680c670c660c66,0xc770c760c750c750c740c740c740c740c730c730c720c710c710c700c6f0c6e,0xc820c820c810c800c7f0c7f0c7e0c7d0c7d0c7c0c7b0c7b0c7a0c790c780c77,0xc8d0c8c0c8b0c8b0c8a0c890c890c880c870c860c860c860c850c840c830c83,0xc980c970c960c950c940c930c930c920c910c910c910c900c8f0c8f0c8e0c8e,0xca40ca30ca20ca10ca00ca00c9f0c9f0c9e0c9d0c9d0c9c0c9b0c9b0c9a0c99,0xcb10cb00caf0cae0cad0cac0cac0cab0caa0caa0ca90ca80ca70ca60ca60ca5,0x20602060cba0cba0cb90cb80cb80cb70cb60cb50cb50cb40cb30cb30cb20cb1]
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

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1024 : ∀ i : Fin 32, refOK localPhase2 refs2 (1024+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1056 : ∀ i : Fin 32, refOK localPhase2 refs2 (1056+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1088 : ∀ i : Fin 32, refOK localPhase2 refs2 (1088+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1120 : ∀ i : Fin 32, refOK localPhase2 refs2 (1120+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1152 : ∀ i : Fin 32, refOK localPhase2 refs2 (1152+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1184 : ∀ i : Fin 32, refOK localPhase2 refs2 (1184+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1216 : ∀ i : Fin 32, refOK localPhase2 refs2 (1216+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1248 : ∀ i : Fin 32, refOK localPhase2 refs2 (1248+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1280 : ∀ i : Fin 32, refOK localPhase2 refs2 (1280+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1312 : ∀ i : Fin 32, refOK localPhase2 refs2 (1312+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1344 : ∀ i : Fin 32, refOK localPhase2 refs2 (1344+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1376 : ∀ i : Fin 32, refOK localPhase2 refs2 (1376+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1408 : ∀ i : Fin 32, refOK localPhase2 refs2 (1408+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1440 : ∀ i : Fin 32, refOK localPhase2 refs2 (1440+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1472 : ∀ i : Fin 32, refOK localPhase2 refs2 (1472+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1504 : ∀ i : Fin 32, refOK localPhase2 refs2 (1504+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1536 : ∀ i : Fin 32, refOK localPhase2 refs2 (1536+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1568 : ∀ i : Fin 32, refOK localPhase2 refs2 (1568+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1600 : ∀ i : Fin 32, refOK localPhase2 refs2 (1600+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1632 : ∀ i : Fin 32, refOK localPhase2 refs2 (1632+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1664 : ∀ i : Fin 32, refOK localPhase2 refs2 (1664+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1696 : ∀ i : Fin 32, refOK localPhase2 refs2 (1696+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1728 : ∀ i : Fin 32, refOK localPhase2 refs2 (1728+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1760 : ∀ i : Fin 32, refOK localPhase2 refs2 (1760+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1792 : ∀ i : Fin 32, refOK localPhase2 refs2 (1792+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1824 : ∀ i : Fin 32, refOK localPhase2 refs2 (1824+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1856 : ∀ i : Fin 32, refOK localPhase2 refs2 (1856+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1888 : ∀ i : Fin 32, refOK localPhase2 refs2 (1888+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1920 : ∀ i : Fin 32, refOK localPhase2 refs2 (1920+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1952 : ∀ i : Fin 32, refOK localPhase2 refs2 (1952+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_1984 : ∀ i : Fin 32, refOK localPhase2 refs2 (1984+i.val) := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem refChecked2_2016 : ∀ i : Fin 32, refOK localPhase2 refs2 (2016+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem refChecked2 (i : ℕ) (hi : i < 2048) : refOK localPhase2 refs2 i := by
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
  by_cases h992 : i < 1024
  · have hh := refChecked2_992 ⟨i-992,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1024 : i < 1056
  · have hh := refChecked2_1024 ⟨i-1024,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1056 : i < 1088
  · have hh := refChecked2_1056 ⟨i-1056,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1088 : i < 1120
  · have hh := refChecked2_1088 ⟨i-1088,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1120 : i < 1152
  · have hh := refChecked2_1120 ⟨i-1120,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1152 : i < 1184
  · have hh := refChecked2_1152 ⟨i-1152,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1184 : i < 1216
  · have hh := refChecked2_1184 ⟨i-1184,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1216 : i < 1248
  · have hh := refChecked2_1216 ⟨i-1216,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1248 : i < 1280
  · have hh := refChecked2_1248 ⟨i-1248,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1280 : i < 1312
  · have hh := refChecked2_1280 ⟨i-1280,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1312 : i < 1344
  · have hh := refChecked2_1312 ⟨i-1312,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1344 : i < 1376
  · have hh := refChecked2_1344 ⟨i-1344,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1376 : i < 1408
  · have hh := refChecked2_1376 ⟨i-1376,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1408 : i < 1440
  · have hh := refChecked2_1408 ⟨i-1408,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1440 : i < 1472
  · have hh := refChecked2_1440 ⟨i-1440,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1472 : i < 1504
  · have hh := refChecked2_1472 ⟨i-1472,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1504 : i < 1536
  · have hh := refChecked2_1504 ⟨i-1504,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1536 : i < 1568
  · have hh := refChecked2_1536 ⟨i-1536,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1568 : i < 1600
  · have hh := refChecked2_1568 ⟨i-1568,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1600 : i < 1632
  · have hh := refChecked2_1600 ⟨i-1600,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1632 : i < 1664
  · have hh := refChecked2_1632 ⟨i-1632,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1664 : i < 1696
  · have hh := refChecked2_1664 ⟨i-1664,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1696 : i < 1728
  · have hh := refChecked2_1696 ⟨i-1696,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1728 : i < 1760
  · have hh := refChecked2_1728 ⟨i-1728,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1760 : i < 1792
  · have hh := refChecked2_1760 ⟨i-1760,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1792 : i < 1824
  · have hh := refChecked2_1792 ⟨i-1792,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1824 : i < 1856
  · have hh := refChecked2_1824 ⟨i-1824,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1856 : i < 1888
  · have hh := refChecked2_1856 ⟨i-1856,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1888 : i < 1920
  · have hh := refChecked2_1888 ⟨i-1888,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1920 : i < 1952
  · have hh := refChecked2_1920 ⟨i-1920,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1952 : i < 1984
  · have hh := refChecked2_1952 ⟨i-1952,by omega⟩
    convert hh using 1 <;> simp <;> omega
  by_cases h1984 : i < 2016
  · have hh := refChecked2_1984 ⟨i-1984,by omega⟩
    convert hh using 1 <;> simp <;> omega
  have hh := refChecked2_2016 ⟨i-2016,by omega⟩
  convert hh using 1 <;> simp <;> omega

theorem checked2 (i : ℕ) (hi : i < localGrid.count) : localCheck localGrid 6 localCaps (2/5) (151/200) localPhase2 localHeights2 i := by
  have ok := refChecked2 i hi
  have eq : localGrid.bin 7 1 localPhase2 i = packedBin (refAt refs2 i) :=
    bin_eq _ _ ok.2.1 ok.2.2.1 ok.2.2.2
  unfold localCheck localHeights2
  rw [eq]
  exact validCert _ ok.1
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem mass2 : 979956 ≤ ∑ i ∈ range localGrid.count, ((localHeights2 i).1+(localHeights2 i).2) := by decide +kernel

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hlin : ((2/5:ℚ):ℝ) ≤ ‖F.coeff 1‖ := by norm_num; linarith only [c5]
  have hsmall : ((151/200:ℚ):ℝ) ≤ ‖F.coeff 5‖  := by norm_num <;> linarith only [c4]
  by_cases hcut0 : γ ≤ ((576:ℝ)*(Real.pi/2048))
  · have hL0_g : γ ∈ Icc ((512:ℝ)*(Real.pi/2048)) ((576:ℝ)*(Real.pi/2048)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((475:ℝ)*(Real.pi/2048))
    · have hL1_p : φ ∈ Icc ((439:ℝ)*(Real.pi/2048)) ((475:ℝ)*(Real.pi/2048)) := ⟨hφ.1,hcut1⟩
      have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1_p hL0_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase0 localHeights0
        979956 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
    · have hR1_p : φ ∈ Icc ((475:ℝ)*(Real.pi/2048)) ((512:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
        simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR1_p hL0_g
      have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
        6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase1 localHeights1
        979956 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
        (by simpa using hlow) hb
      rcases w with ⟨A, C, hw1, hw2, hw3⟩
      have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
        dsimp [localGrid]; norm_num
      refine ⟨A, C, ?_, ?_, ?_⟩
      · simpa [localGrid] using hw1
      · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
      · simpa [localGrid] using htarget.trans hw3
  · have hR0_g : γ ∈ Icc ((576:ℝ)*(Real.pi/2048)) ((640:ℝ)*(Real.pi/2048)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
      simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hR0_g
    have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
      6 (by decide) localCaps (2/5) (151/200) (by norm_num) localPhase2 localHeights2
      979956 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
      (by simpa using hlow) hb
    rcases w with ⟨A, C, hw1, hw2, hw3⟩
    have htarget : (Real.pi/localGrid.count)*((489978:ℝ)/1024) ≤ (Real.pi/localGrid.count)*((979956:ℝ)/localGrid.heightDen) := by
      dsimp [localGrid]; norm_num
    refine ⟨A, C, ?_, ?_, ?_⟩
    · simpa [localGrid] using hw1
    · simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using hw2
    · simpa [localGrid] using htarget.trans hw3
