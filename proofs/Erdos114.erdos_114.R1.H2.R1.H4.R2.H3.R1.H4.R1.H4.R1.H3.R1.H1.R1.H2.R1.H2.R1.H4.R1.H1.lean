import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
  | 0 => #[0x3f1700,0x401700,0xe000d401701,0x260026411702,0x2d002d411703,0x3d003c421704,0x440042421705,0x50004f431706,0x580055431807,0x630060441808,0x6e006a451809,0x75007045180a,0x78007446180a,0x7f007a46180b,0x89008347180c,0x90008947180d,0x93008c48180d,0x99009148180e,0xa3009949180f,0xac00a14a1810,0xb600aa4b1911,0xbd00af4b1912,0xc600b74c1913,0xce00be4d1914,0xd700c54e1915,0xde00ca4e1916,0xe000cb4f1916,0xe700d04f1917,0xe900d2501917,0xef00d6501918,0xf100d8511918,0xf800dc511919,0x10200e5521a1a,0x10b00ea531a1b,0x11200ee531a1c,0x11300f0541a1c,0x11a00f3541a1d,0x12300f8551a1e,0x12a00fc551a1f,0x12b00ff551b1f,0x12a00fe541b1f,0x12800fd531b1f,0x12100f9531b1e,0x12000f8521b1e,0x12100fa521c1e,0x11a00f6521c1d,0x11800f5511c1d,0x10f00ef501c1c,0x10e00ee4f1c1c,0x10700e94f1c1b,0x10500e84e1c1b,0xfe00e34e1c1a,0xfc00e14d1c1a,0xf500dc4d1c19,0xf300db4c1c19,0xec00d54c1c18,0xea00d44b1c18,0xe200ce4b1c17,0xe000cd4a1c17,0xd900c74a1c16,0xd000c0491c15,0xc700b8481c14,0xc800b9481d14,0xc000b4481d13]
  | 1 => #[0xbe00b1471d13,0xb700ab471d12,0xb400a9461d12,0xad00a3461d11,0xa3009a451d10,0x9c0094451d0f,0x91008a441d0e,0x8a0084441d0d,0x7f007a431d0c,0x770073431d0b,0x6c0068421d0a,0x640061421d09,0x5c005a421d08,0x570055411d08,0x4f004d411d07,0x470045411d06,0x370036401d05,0x2e002d401d04,0x240024401d03,0x1a0019401d02,0xe000e401d01,0x401d00,0x401e00,0x3f1e00,0x3f1e01,0x3f1e02,0x600053f1e03,0x1d001c3f1e04,0x2a00293f1e05,0x3600353f1e06,0x41003f3f1e07,0x4a00483f1e08,0x5400513f1e09,0x640061401e0a,0x6c0068401e0b,0x750070401e0c,0x7d0077401e0d,0x890082411e0e,0x910089411e0f,0x980090411e10,0x9b0093421e10,0xa3009a421e11,0xab00a0421e12,0xae00a3431e12,0xb500a9431e13,0xbd00b0431e14,0xbf00b2441e14,0xc700b8441e15,0xd100c0451e16,0xd800c6451e17,0xdb00c8461e17,0xe200ce461e18,0xe400d0471e18,0xec00d6471e19,0xee00d7481e19,0xf500dd481e1a,0xf700df491e1a,0xff00e4491e1b,0x10000e64a1e1b,0x10800eb4a1e1c,0x10a00ec4b1e1c,0x11100f14b1e1d,0x11300f34c1e1d,0x11500f44d1e1d]
  | 2 => #[0x11e00fb4d1f1e,0x11f00fd4e1f1e,0x12100fe4f1f1e,0x12901034f1f1f,0x12a0104501f1f,0x12c0105511f1f,0x12d0107521f1f,0x12f0108531f1f,0x1270103531f1e,0x12000ff531f1d,0x11900fa531f1c,0x11700f9521f1c,0x11000f4521f1b,0x10800ef521f1a,0x10000e9511f19,0xf800e3511f18,0xf700e2501f18,0xef00dc501f17,0xe800d7501f16,0xe600d54f1f16,0xdf00d04f1f15,0xd600c84e1f14,0xd600c74e1e14,0xcc00c04d1e13,0xc600ba4d1e12,0xc300b84c1e12,0xbc00b24c1e11,0xba00b04b1e11,0xb300aa4b1e10,0xaa00a24a1e0f,0xa3009c4a1e0e,0xa00099491e0e,0x990093491e0d,0x90008b481e0c,0x860081471e0b,0x7f007b471e0a,0x750072461e09,0x6a0067451e08,0x630061451e07,0x5f005d441e07,0x580056441e06,0x4b004a431e05,0x3e003d421e04,0x370037421e03,0x2f002e411e03,0x270027411e02,0x200020411e01,0x3e1e00,0x3e1e01,0x3d1e02,0x3c1e03,0x200013c1e04,0xd000a3c1e05,0xd000a3b1e05,0x1600113b1e06,0x1e00163a1e07,0x24001b3a1e08,0x2a0020391e09,0x2f0024391e0a,0x340027381e0b,0x380033381e0c,0x470042381e0d,0x4c0046371e0e,0x590053371e0f]
  | 3 => #[0x66005e371e10,0x690061361d11,0x75006b361d12,0x800075361d13,0x8a007e361d14,0x940087361d15,0x9e008f361d16,0xa70097361d17,0xb1009f361d18,0xbe00aa371d19,0xc700b1371d1a,0xd000b8371d1b,0xd300bc381d1b,0xdc00c2381d1c,0xdf00c5391d1c,0xe800cc391d1d,0xeb00ce3a1d1d,0xf200d23a1c1e,0xf500d43b1c1e,0xf800d73c1c1e,0x10000dd3c1c1f,0x10300df3d1c1f,0x10500e13e1c1f,0x10800e43f1c1f,0x10b00e6401c1f,0x10c00e7411c1f,0x10e00e9421c1f,0x10800e5431c1e,0x10600e3431b1e,0x10800e4441b1e,0x10000df441b1d,0x10200e1451b1d,0xfc00de461b1c,0xf500d8461b1b,0xf700da471b1b,0xef00d5471b1a,0xe800d0471b19,0xea00d2481b19,0xe200cc481b18,0xdb00c7481b17,0xda00c5481a17,0xd300c0481a16,0xcc00ba481a15,0xc400b5481a14,0xbd00af481a13,0xb600aa481a12,0xaf00a4481a11,0xa6009c471a10,0x9f0096471a0f,0x980090471a0e,0x91008a471a0d,0x8e0087461a0d,0x86008146190c,0x80007b46190b,0x75007145190a,0x6f006b451909,0x640061441908,0x5d005b441907,0x51004f431906,0x4a0049431905,0x3d003c421904,0x360036421903,0x260026411902,0x200020411901]
  | 4 => #[0xe000e401901,0x401800,0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1804,0x3b1805,0x3a1806,0x391807,0x391808,0x381808,0x381709,0x37170a,0x5000336170b,0xa000636170c,0xa000635170c,0xe000935170d,0xe000934170d,0x12000c34170e,0x30002934170f,0x1f001833170f,0x37002f331710,0x290022321710,0x3e0035321711,0x46003b311712,0x530047311613,0x4a003e301613,0x59004c301614,0x5100442f1614,0x6000512f1615,0x6600572e1616,0x7300622e1617,0x6d005c2d1617,0x7900662d1618,0x7300612c1618,0x80006b2c1619,0x8600702b161a,0x83006d2b151a,0x8a00712a151b,0x95007a2a151c,0xa000832a151d,0xab008b2a151e,0xa800872a141e,0xb2008f2a141f,0xb600922b141f,0xba00962c141f,0xb700912c131f,0xbb00952d131f,0xbe00982e131f,0xb900952f131e,0xbd009830131e,0xba009430121e,0xbd009731121e,0xb4009131121d,0xb8009532121d,0xb3009233121c,0xae008f34121b,0xb2009335121b,0xa9008d35121a,0xad009036121a,0xab008d36111a]
  | 5 => #[0xa20087361119,0xa7008a371119,0x9e0084371118,0xa20088381118,0x9a0082381117,0x9e0086391117,0x960080391116,0x9a00843a1116,0x92007e3a1115,0x8c00793b1014,0x8400733b1013,0x8900783c1013,0x8100723c1012,0x7e00703d1011,0x76006a3d1010,0x6e00633d100f,0x7400693e100f,0x6c00623e100e,0x62005a3e0f0d,0x6100593f0f0c,0x5900533f0f0b,0x51004c3f0f0a,0x4900443f0f09,0x4a0046400f08,0x42003f400f07,0x3a0037400f06,0x390037400e06,0x31002f400e05,0x290027400e04,0x20001f400e03,0x170016400e02,0xc000c400e01,0x400e00,0x3f0e00,0x3f0d01,0x3e0d02,0x3e0d03,0x3e0d04,0x3d0d05,0x3d0d06,0x3c0d07,0x3c0c07,0x3c0c08,0x3b0c09,0x1c00173b0c0a,0x1c00153a0c0b,0x1c0015390c0c,0x2f0026390c0d,0x310027380c0e,0x3f0034380c0f,0x300024370b0f,0x3e0031370b10,0x330026360b10,0x410032360b11,0x360028350b11,0x450034350b12,0x3a002b340b12,0x480036340b13,0x4c0039330b14,0x54003d330a15,0x4b0035320a15,0x57003f320a16,0x4f0037310a16,0x5b0041310a17]
  | 6 => #[0x54003a300a17,0x58003c2f0a18,0x5d003f2e0a19,0x6200412d0a1a,0x5b003a2d091a,0x60003c2c091b,0x5900362b091b,0x65003f2b091c,0x5e00392a091c,0x6a00412a091d,0x5a003329081d,0x60003528081e,0x6c003c28081f,0x62003228071f,0x56002728061f,0x48001f28061e,0x20000728051d,0x31001029051d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0416,0x2f0315,0x300314,0x310313,0x320312,0x330311,0x340210,0x34020f,0x35020f,0x35020e,0x36020e,0x36020d,0x37020c,0x38020b,0x38020a,0x39010a,0x390109,0x3a0109,0x3a0108,0x3a0107,0x3b0106,0x3c0105,0x3d0104,0x3d0003,0x3e0002,0x3e0001,0x3f0000,0x400000,0x400001,0x400002,0x200020410003,0x200020410004,0x200020410005,0x200020410006,0x200020410007,0x2d002d420007]
  | 7 => #[0x2d002d420008,0x2d002d420009,0x2d002d42000a,0x2d002d42000b,0x2d002d42000c,0x2d002d42000d,0x2d002d42000e,0x2d002d42000f,0x2d002d420010,0x200020410010,0x200020410011,0x200020410012,0x200020410013,0x5a0011400113,0x5d0011400114,0x600011400115,0x5b00113f0115,0x5e00113f0116,0x6100113f0117,0x5c00113e0117,0x5f00113e0118,0x7400213e0218,0x7300213d0219,0x7300213c021a,0x7700213c021b,0x7300203b021b,0x7700203b021c,0x82002f3a031c,0x7d002e39031c,0x83002f39031d,0x7e002d38031d,0x7f002d37031e,0x87003a36041e,0x83003835041e,0x89003935041f,0x84003734041f,0x80003533041f,0x7b003332041f,0x86004032051f,0x81003d31051f,0x7c003b30051f,0x6e00342f051e,0x7900402f061e,0x6a00372e061d,0x5f00322e061c,0x69003c2e071c,0x5e00362e071b,0x53002f2e071a,0x4600262e0719,0x4100252e0818,0x3c00232f0817,0x2900152f0816,0x230011300815,0x300814,0x310813,0x310912,0x320911,0x320910,0x330910,0x33090f,0x34090e,0x35090d,0x350a0d,0x360a0c]
  | 8 => #[0x360a0b,0x370a0b,0x370a0a,0x380a09,0x390a08,0x390a07,0x3a0a07,0x3a0a06,0x3b0a05,0x3b0b05,0x3c0b04,0x3c0b03,0x3d0b03,0x3d0b02,0x3e0b01,0x3f0b00,0x400b00,0x400c00,0x200020410c01,0x250024410c02,0x2f002e420c02,0x340033420c03,0x390038420c04,0x40003f430c04,0x460044430c05,0x51004e440c06,0x5b0057450c07,0x61005c450c08,0x61005d450d08,0x6b0065460d09,0x71006a460d0a,0x75006d470d0a,0x7a0072470d0b,0x830079480d0c,0x89007d480d0d,0x910084490d0e,0x98008a490e0f,0x9b008c4a0e0f,0xa100904a0e10,0xa700934a0e11,0xaf00994b0e12,0xb5009c4b0e13,0xbb009f4b0e14,0xbd00a14c0e14,0xc300a44c0e15,0xc500a84c0f15,0xcb00ab4c0f16,0xd100ae4c0f17,0xd700b04c0f18,0xdf00b44d0f19,0xdd00b34c0f19,0xe300b54c0f1a,0xe500b64d0f1a,0xe600ba4c101a,0xec00bd4c101b,0xf200bf4c101c,0xf900c14c101d,0xf700c04b101d,0xfd00c24b101e,0x10000c84b111e,0xfe00c64a111e,0x10500c94a111f,0x10300c849111f,0x10100c748111f]
  | 9 => #[0x10200cb47121f,0x10000ca46121f,0xfe00c845121f,0xfd00c744121f,0xf600c444121e,0xf400c343121e,0xf400c642131e,0xeb00c141131d,0xe900bf40131d,0xe200bb40131c,0xdf00b93f131c,0xd800b53f131b,0xd600b53e141b,0xcf00b13e141a,0xc400a83d1419,0xbc00a33d1418,0xb800a03c1418,0xb1009a3c1417,0xa900943c1416,0xa400903b1416,0x9c008a3b1415,0x9e008c3b1515,0x9600863b1514,0x8d007f3b1513,0x8400783b1512,0x7f00733a1512,0x7c00703b1511,0x6c00633a1510,0x63005a3a150f,0x5800513a150e,0x55004e3b150d,0x5600503b160d,0x4b00463b160c,0x3f003b3b160b,0x31002e3b160a,0x20001c3b1609,0x3b1608,0x1f001c3c1608,0x3c1607,0x3c1606,0x3d1605,0x3d1604,0x3d1603,0x3e1702,0x3e1701,0x200020411701,0x4a0048431705,0x5c005a441807,0x670065451808,0x82007d47180b,0x9c009449180e,0xa5009c4a180f,0xae00a44b1810,0xbf00b24c1912,0xc800b94d1913,0xd100c04e1914,0xfa00de521919,0x12100f7541a1e,0x12800fb541a1f,0x12700fb521b1f,0x11e00f6511b1e,0x12000f9511c1e,0x11700f4501c1d,0x11500f24f1c1d]
  | 10 => #[0x10c00ec4e1c1c,0x10300e64d1c1b,0xfa00e04c1c1a,0xf100d94b1c19,0xe800d24a1c18,0xde00cb491c17,0xd500c3481c16,0xce00be481c15,0xcc00bc471c15,0xc400b6471c14,0xc500b7471d14,0xbc00af461d13,0xb200a7451d12,0xaa00a0451d11,0xa8009e441d11,0xa00097441d10,0x990091441d0f,0x96008e431d0f,0x8e0087431d0e,0x870081431d0d,0x7b0076421d0c,0x74006f421d0b,0x680064411d0a,0x60005d411d09,0x4a0048401d07,0x41003f401d06,0x380037401e05,0x410040401e06,0x4a0048401e07,0x530050401e08,0x5b0059401e09,0x680065411e0a,0x70006c411e0b,0x790074411e0c,0x81007b411e0d,0x84007e421e0d,0x8c0085421e0e,0x94008c421e0f,0x9e0096431e10,0xa6009c431e11,0xa9009f441e11,0xb000a5441e12,0xba00ae451e13,0xc200b4451e14,0xcb00bc461e15,0xd300c2461e16,0xd500c4471e16,0xdd00ca471e17,0xdf00cc481e17,0xe600d2481e18,0xe800d4491e18,0xf000d9491e19,0xf200db4a1e19,0xf900e04a1e1a,0xfb00e24b1e1a,0x10200e74b1e1b,0x10400e94c1e1b,0x10c00ee4c1e1c,0x10d00ef4d1e1c,0x11600f64e1e1d,0x11800f74f1e1d,0x12300ff501f1e,0x1300109541f1f,0x1290105541f1e]
  | 11 => #[0x1220100541f1d,0x11100f6531f1b,0x10100ea521f19,0xb100a84a1e10,0x7b0078461e0a,0x71006e451e09,0x530051431e06,0x3e1e02,0x3d1e03,0x1e00163b1e07,0x2a00203a1e09,0x34002f391e0b,0x42003e391e0c,0x54004f381e0e,0x61005a381e0f,0x6c0064381e10,0x75006d381d11,0x800076381d12,0x8a007f381d13,0x930087381d14,0x9d008f381d15,0xa60097381d16,0xaf009f381d17,0xb900a6381d18,0xc500b1391d19,0xce00b8391d1a,0xda00c23a1d1b,0xe200c83a1d1c,0xe600cb3b1d1c,0xf100d43c1d1d,0xf400d63d1d1d,0xfa00da3d1c1e,0xfd00dc3e1c1e,0x10000de3f1c1e,0x11000ea431c1f,0x11200ec441c1f,0x11300ed451c1f,0x10c00e8451c1e,0x10d00ea461c1e,0x10c00e7461b1e,0x10600e4471b1d,0x10800e5481b1d,0x10000e1481b1c,0xf900dc481b1b,0xfa00dd491b1b,0xf300d8491b1a,0xec00d3491b19,0xe400ce491b18,0xe600d04a1b18,0xdf00cb4a1b17,0xde00c94a1a17,0xd700c44a1a16,0xd000bf4a1a15,0xce00bd491a15,0xc700b7491a14,0xc000b2491a13,0xb900ac491a12,0xb200a7491a11,0xa8009f481a10,0xa20099481a0f,0x9b0093481a0e,0x8a008447190c,0x79007546190a,0x680065451908]
  | 12 => #[0x560054441906,0x440043431904,0x8b00752c161a,0x8900722c151a,0x8f00762b151b,0x9a007f2b151c,0xa500872b151d,0xaf008f2b151e,0xac008b2b141e,0xb0008f2c141e,0xbe00992d141f,0xc1009c2e141f,0xc2009b2f131f,0xc6009e30131f,0xc0009b31131e,0xc4009f32131e,0xc1009a32121e,0xc5009e33121e,0xbc009833121d,0xc0009b34121d,0xbb009935121c,0xbe009c36121c,0xb6009636121b,0xba009a37121b,0xb1009437121a,0xb5009738121a,0xb3009438111a,0xab008e381119,0xaf0092391119,0xa6008c391118,0xaa00903a1118,0xa2008a3a1117,0xa7008e3b1117,0x9f00883b1116,0x9b00863c1115,0x91007e3c1014,0x9600823d1014,0x8e007c3d1013,0x8b007b3e1012,0x8400753e1011,0x7c006f3e1010,0x8100743f1010,0x7a006e3f100f,0x7200683f100e,0x6900603f0f0d,0x6f0066400f0d,0x680060400f0c,0x60005a400f0b,0x590053400f0a,0x51004d400f09,0x3e0d01,0x3d0d04,0x3c0d06,0x3b0c07,0x3b0c08,0x3a0c0a,0x390c0b,0x380c0c,0x1e0016380c0d,0x210018370c0e,0x340029370c0f,0x1f0015360b0f,0x230018350b10,0x28001b340b11]
  | 13 => #[0x2d001f330b12,0x3e002d330b13,0x430030320b14,0x42002d310a15,0x460030300a16,0x4b00332f0a17,0x5000352e0a18,0x5500382d0a19,0x5b003b2c0a1a,0x5300342c091a,0x4b002c2b091a,0x5100302a091b,0x56003329091c,0x63003c29091d,0x53002d28081d,0x2e0417,0x2f0416,0x300315,0x310314,0x320313,0x330312,0x340311,0x37020d,0x38020c,0x39020a,0x3b0108,0x3b0107,0x3c0106,0x3d0105,0x400003,0x200020410008,0x200020410009,0x20002041000a,0x20002041000b,0x20002041000c,0x20002041000d,0x20002041000e,0x40000e,0x40000f,0x400010,0x400011,0x3f0012,0x3f0013,0x5400113f0113,0x5100113e0114,0x5500113e0115,0x5200103d0116,0x5000103c0117,0x5400103c0118,0x6900203c0218,0x6900203b0219,0x63001e3a0219,0x68001f3a021a,0x68001e39021b,0x68001e38021c,0x78002d38031c,0x73002b37031c,0x74002a36031d,0x6f002935031d,0x75002a35031e,0x70002834031e,0x7e003634041e,0x79003433041e,0x75003131041f]
  | 14 => #[0x70002e30041f,0x7700382f051f,0x7100352e051f,0x62002d2d051e,0x6d00382d061e,0x6300332d061d,0x5c002e2c061d,0x5000272c061c,0x5b00322c071c,0x4f002a2c071b,0x5700302d071b,0x4a00282d071a,0x3b001e2d0719,0x36001c2d0818,0x3000192e0817,0x1400062e0816,0x2f0815,0x300813,0x560053440c07,0x800076470d0c,0x8e0081480d0e,0x9e008d490e10,0xa40091490e11,0xad00974a0e12,0xb3009a4a0e13,0xb9009d4a0e14,0xc100a24b0e15,0xc300a64b0f15,0xc900a94b0f16,0xcf00ac4b0f17,0xd500af4b0f18,0xdb00b14b0f19,0xe100b44b0f1a,0xe400b94b101a,0xea00bb4b101b,0xef00bd4a101c,0xf500bf4a101d,0xf300be49101d,0xfa00c049101e,0xfc00c549111e,0xfa00c448111e,0xff00c547111f,0xfe00c446111f,0xfc00c345111f,0xfb00c643121f,0xf900c542121f,0xf700c341121f,0xf000c041121e,0xee00bf40121e,0xf100c340131e,0xee00c13f131e,0xe600bd3f131d,0xe300bb3e131d,0xd900b43d131c,0xd100af3d131b,0xce00ac3c131b,0xd000b03c141b,0xc800ab3c141a,0xc500a83b141a,0xbd00a23b1419,0xb5009c3b1418,0xb100993a1418,0xa900933a1417,0xa0008c3a1416]
  | 15 => #[0x930082391415,0x950084391515,0x8c007d391514,0x830075391513,0x7a006d391512,0x700065391511,0x66005c391510,0x5c005339150f,0x50004939150e,0x44003d39150d,0x4e00483a160d,0x42003d3a160c,0x34002f3a160b,0x22001e3a160a,0x3b1607,0x3c1605,0x3c1604,0x3d1702,0xe000e401801,0x260026411802,0x2e002d411803,0x3d003c421804,0x440043421805,0x51004f431806,0x580056431907,0x90008a47190d,0x93008d48190d,0x9a009248190e,0xa1009848190f,0xa3009a49190f,0xaa00a0491910,0xad00a24a1910,0xb300a84a1911,0xbd00b14b1a12,0xc400b64b1a13,0xc700b84c1a13,0xcd00bd4c1a14,0xcf00bf4d1a14,0xd600c54d1a15,0xdf00cb4e1a16,0xe600d04e1a17,0xe800d24f1a17,0xef00d74f1a18,0xf100d8501a18,0xf800dd501a19,0x10000e3511a1a,0x10700e7511a1b,0x10a00eb521b1b,0x11100ef521b1c,0x11a00f5531b1d,0x12a0100531c1f,0x12800fe521c1f,0x12700fd511c1f,0x11e00f8501c1e,0x10a00eb4d1c1c,0x10400e84d1d1b,0xfb00e24c1d1a,0xfa00e04b1d1a,0xf200db4b1d19,0xf000d94a1d19,0xe900d44a1d18,0xe700d2491d18,0xe000cc491d17,0xd600c5481d16]
  | 16 => #[0xcf00bf481d15,0xcd00bd471d15,0xc300b5461d14,0x83007d421d0d,0x60005d411e09,0x580056411e08,0x2e002d401e04,0x240024401e03,0x1a0019401e02,0xe000e401e01,0xed00d7471f19,0xef00d9481f19,0xf700df481f1a,0xf800e1491f1a,0x10000e6491f1b,0x10200e84a1f1b,0x10900ed4a1f1c,0x10b00ee4b1f1c,0x11300f44b1f1d,0x11400f54c1f1d,0x11600f64d1f1d,0x12701014e1f1f,0x1260102521f1e,0x11e00fe521f1d,0x11500f7511f1c,0x10e00f3511f1b,0x10d00f0511e1b,0x10600ec511e1a,0xfd00e5501e19,0xf500e0501e18,0xf400de4f1e18,0xed00d94f1e17,0xe500d44f1e16,0xe300d24e1e16,0xdc00cd4e1e15,0xd300c54d1e14,0xca00be4c1e13,0xc100b64b1e12,0xa7009f491e0f,0x970091481e0d,0x8d0088471e0c,0x82007e461e0b,0x450044421e05,0x11000c3a1d06,0x1800123a1d07,0x1f00173a1d08,0x25001b391d09,0x2a001f391d0a,0x2a001f381d0a,0x2e0022381d0b,0x360032381d0c,0x3c0036371d0d,0x4b0045371d0e,0x580051371d0f,0x5d0056361d10,0xb900a5361c19,0xbc00a8371c19,0xc500af371c1a,0xce00b6371c1b,0xd200b9381c1b,0xda00c0381c1c,0xde00c3391c1c,0xe600c9391c1d,0xe900cc3a1c1d]
  | 17 => #[0x10400df3e1b1f,0x10600e13f1b1f,0x10900e3401b1f,0x10b00e5411b1f,0x10c00e6421b1f,0x10100de451a1d,0xfb00db461a1c,0xf300d6461a1b,0xf500d8471a1b,0xee00d3471a1a,0xe600ce471a19,0xdf00c9471a18,0xe100ca481a18,0xca00b9481915,0xc300b3481914,0xbc00ae481913,0xb500a9481912,0xac00a1471911,0xa5009b471910,0x9e009547190f,0x97008f47190e,0x8d008746190d,0x7c007745180b,0x4a0049431805,0x360036421803,0x200020411801,0x3e1700,0x3c1703,0x3c1704,0x3b1704,0x3b1705,0x3a1706,0x391707,0x391708,0x381708,0x381609,0x37160a,0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0x5000334160d,0xa000634160e,0x2d002634160f,0x1b001433160f,0x34002c331610,0x26001e321610,0x3c0032321611,0x430038311612,0x500044311513,0x47003b301513,0x560049301514,0x4e00412f1514,0x5d004e2f1515,0x6300532e1516,0x70005f2e1517,0x6a00592d1517,0x7700632d1518,0x71005e2c1518,0x7d00682c1519,0x7a00652c1419,0x8000692b141a,0x87006e2a141b,0x9200772a141c]
  | 18 => #[0x8d007229141c,0x99007b29141d,0xa0007f29131e,0xaf008a2a131f,0xb3008e2b131f,0xaf008a2b121f,0xb3008d2c121f,0xb700902d121f,0xbb00942e121f,0xb2008d2e121e,0xb600912f121e,0xb3008c2f111e,0xb6009030111e,0xb1008d31111d,0xb5009032111d,0xac008b32111c,0xb0008e33111c,0xab008c34111b,0xa9008734101b,0xad008b35101b,0xa4008535101a,0xa8008936101a,0xa00083361019,0xa40087371019,0x9b0081371018,0xa00085381018,0x97007f381017,0x9c0083391017,0x91007a390f16,0x8e00783a0f15,0x8a00763b0f14,0x8200703b0f13,0x8700753c0f13,0x7f006f3c0f12,0x7d006e3d0f11,0x7500673d0f10,0x7300653d0e10,0x6b005f3d0e0f,0x7100643e0e0f,0x69005e3e0e0e,0x6100583e0e0d,0x6000583f0e0c,0x5800513f0e0b,0x50004a3f0e0a,0x4800433f0e09,0x480044400d08,0x40003d400d07,0x380036400d06,0x30002e400d05,0x280027400d04,0x1f001f400d03,0x160016400d02,0x160016400c02,0xc000c400c01,0x3f0c00,0x3f0c01,0x3e0c01,0x3e0c02,0x3e0c03,0x3d0c04,0x3d0b05,0x3d0b06,0x3c0b06,0x3c0b07]
  | 19 => #[0x3b0b07,0x3b0b08,0x3b0b09,0x3a0b0a,0x390b0b,0x390a0b,0x380a0c,0x100009380a0d,0x370a0d,0x13000a370a0e,0x17000d360a0f,0x1c0010350a10,0x210014340a11,0x260018330a12,0x1c000f330912,0x220013320913,0x360023320914,0x280017310914,0x3b0025310915,0x2e001b300915,0x400028300916,0x34001e2f0916,0x44002b2f0917,0x4600282d0819,0x3b00202c0819,0x4b002b2c081a,0x4100232b081a,0x50002d2b081b,0x4700262a081b,0x5500302a081c,0x4b00262a071c,0x41001f29071c,0x50002829071d,0x47002228071d,0x55002b28071e,0x46001a28051f,0x15000328041e,0x28041d,0x5000029041d,0x29041c,0x2a031c,0x2a031b,0x2b031b,0x2b031a,0x2b0319,0x2c0319,0x2c0218,0x2d0218,0x2d0217,0x2e0216,0x2e0215,0x2f0215,0x2f0214,0x300214,0x300113,0x310113,0x310112,0x320112,0x320111,0x330111,0x330110,0x34010f,0x35010e,0x35000e]
  | 20 => #[0x36000d,0x36000c,0x37000c,0x37000b,0x38000a,0x390009,0x3a0008,0x3a0007,0x3b0006,0x3c0005,0x3d0004,0x3d0002,0x3e002041010a,0x42002041010b,0x46002041010c,0x49002041010d,0x4d002041010e,0x48001140010e,0x4c001140010f,0x4f0011400110,0x5c0022400210,0x600022400211,0x5e00213f0212,0x6300213f0213,0x6200213e0214,0x6600213e0215,0x7100303e0315,0x7100303d0316,0x7600303d0317,0x71002f3c0317,0x76002f3c0318,0x77002f3b0319,0x71002d3a0319,0x82003c3a041a,0x83003b39041b,0x7e003a38041b,0x84003b38041c,0x7f003937041c,0x81003836041d,0x86004335051d,0x8d004535051e,0x88004334051e,0x84004033051e,0x8b004931061f,0x86004630061f,0x8100432f061f,0x85004b2e071f,0x8000472d071f,0x7600432d071e,0x71003e2c071e,0x6f00422c081d,0x64003b2c081c,0x5800342c081b,0x4500292c0919,0x4e00312d0919,0x3f00262d0918,0x2d00172d0917,0x3a00222e0917,0x2500122e0916,0x30001c2e0a16,0x2900172f0a15,0x210011300a14,0x300a13,0x310a12]
  | 21 => #[0x320a11,0x320a10,0x330a10,0x330b0f,0x340b0e,0x350b0d,0x360b0c,0x360b0b,0x370b0b,0x370b0a,0x380b09,0x380c09,0x390c08,0x390c07,0x3a0c07,0x3a0c06,0x3b0c05,0x3c0c04,0x3c0c03,0x3d0c03,0x3d0c02,0x3f0d00,0x400d00,0x200020410d01,0x250024410d02,0x340033420d03,0x3a0038420d04,0x410040430e04,0x470045430e05,0x4c004a430e06,0x52004f440e06,0x580054440e07,0x62005e450e08,0x680062450e09,0x72006b460e0a,0x780070460e0b,0x810077470e0c,0x820079470f0c,0x88007e470f0d,0x8b0081480f0d,0x910085480f0e,0x970089480f0f,0x9a008c490f0f,0xa00090490f10,0xa60094490f11,0xac0098490f12,0xae009a4a0f12,0xb4009d4a0f13,0xb600a04a1013,0xbc00a44a1014,0xc200a84a1015,0xcb00ad4b1016,0xd100b04b1017,0xd700b34b1018,0xdd00b64b1019,0xdf00ba4b1119,0xe600bd4b111a,0xe400bc4a111a,0xea00bf4a111b,0xf100c24a111c,0xf700c44a111d,0xf800c849121d,0xff00ca49121e,0xfd00c948121e]
  | 22 => #[0xfb00c847121e,0x10300ce46131f,0x10100cd45131f,0xff00cc44131f,0xfd00cb43131f,0xfc00c942131f,0xfc00cc41141f,0xf500c941141e,0xf300c740141e,0xf000c53f141e,0xe900c13f141d,0xe600be3e141d,0xde00ba3e141c,0xdb00b73d141c,0xd500b63d151b,0xd200b33c151b,0xca00ae3c151a,0xc700ab3b151a,0xbf00a53b1519,0xb7009f3b1518,0xb3009c3a1518,0xab00953a1517,0xa2008f3a1516,0xa0008d391616,0x970086391615,0x8e007f391614,0x850077391613,0x7b006f391612,0x720067391611,0x68005e391610,0x5d005539160f,0x52004b39160e,0x45003f39160d,0x47004139170d,0x43003e3a170c,0x3500313a170b,0x2400203a170a,0x3a1709,0x3b1708,0x3b1707,0x3b1706,0x3c1706,0x3c1705,0x3d1704,0x3d1703,0x3f1900,0x401900,0x2e002d411903,0x440043421905,0x640061441a08,0x6f006c451a09,0x760072451a0a,0x80007b461a0b,0x870081461a0c,0x8a0085471a0c,0x94008d481a0d,0xa4009c491a0f,0xab00a1491a10,0xae00a44a1a10,0xb400a94a1a11,0xd100c14d1b14,0xd700c64d1b15,0xe000cd4e1b16,0xe700d24e1b17]
  | 23 => #[0xe900d44f1b17,0xf000d94f1b18,0xf200da501b18,0xf900df501b19,0x10200e5511b1a,0x10900ea511b1b,0x11c00f8531c1d,0x12300fc531c1e,0x1290100511d1f,0x12100fc511d1e,0x12000fa501d1e,0x11800f6501d1d,0x11700f54f1d1d,0x10e00ef4e1d1c,0x10c00ed4d1d1c,0xc400b6461e14,0xbd00b0461e13,0xb300a8451e12,0xab00a1451e11,0xa10098441e10,0x990092441e0f,0x97008f431e0f,0x8f0088431e0e,0x870081431e0d,0x7c0077421e0c,0x740070421e0b,0xa4009b421f11,0xac00a1421f12,0xae00a4431f12,0xb600ab431f13,0xbe00b1431f14,0xc000b3441f14,0xc800ba441f15,0xd200c2451f16,0xda00c8451f17,0xdc00ca461f17,0xe300d0461f18,0xe500d2471f18,0x12c0104521e1f,0x1240100521e1e,0x11d00fb521e1d,0x11600f7521e1c,0x11400f5511e1c,0x2e002e411d03,0x270027411d02,0x3f1d00,0x3e1d00,0x3e1d01,0x3d1d02,0x3c1d03,0x3c1d04,0x700053c1d05,0x700053b1d05,0x11000c3b1d06,0x68005f361c11,0x730069361c12,0x7e0073361c13,0x89007c361c14,0x930085361c15,0x9c008d361c16,0xa60095361c17,0xaf009d361c18,0xd900be381b1c,0xdc00c0391b1c]
  | 24 => #[0xe400c7391b1d,0xe800c93a1b1d,0xf000cf3a1b1e,0xf300d23b1b1e,0xf600d43c1b1e,0xfe00da3c1b1f,0x10100dc3d1b1f,0x10700e0401a1f,0x10900e2411a1f,0x10b00e3421a1f,0x10500e0431a1e,0x10600e1441a1e,0xff00dd441a1d,0xf900d846191c,0xf200d446191b,0xf400d547191b,0xec00d047191a,0xe500cb471919,0xde00c6471918,0xe000c8481918,0xd900c3481917,0xd100be481916,0xc200b2481814,0xbb00ac481813,0xb400a7481812,0xab009f471811,0xa4009a471810,0x9d009447180f,0x96008e47180e,0x8d008646180d,0x86008046180c,0x7b007645170b,0x74007045170a,0x6d006a451709,0x630060441708,0x5c005a441707,0x360035421703,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3b1604,0x3b1605,0x3a1606,0x391607,0x391608,0x381608,0x381509,0x37150a,0x36150b,0x36150c,0x35150c,0x35150d,0x34150d,0x34150e,0x2a002234150f,0x15000e33150f,0x310029331510,0x210019321510,0x39002f321511,0x3d0032311412,0x4d0041311413]
  | 25 => #[0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x6100502e1416,0x6e005b2e1417,0x6700552d1417,0x7400602d1418,0x6e005a2c1418,0x6a00562c1318,0x7700612c1319,0x7d00652b131a,0x84006a2a131b,0x8f00732a131c,0x8a006e29131c,0x92007329121d,0x9d007b29121e,0xab00862a121f,0xa800812a111f,0xac00852b111f,0xb000882c111f,0xb4008c2d111f,0xb4008a2e101f,0xab00842e101e,0xaf00882f101e,0xb3008b30101e,0xae008931101d,0xb2008c32101d,0xa60082320f1c,0xaa0085330f1c,0xa60083340f1b,0xaa0087350f1b,0xa10081350f1a,0xa50085360f1a,0x9d007f360f19,0xa10083370f19,0x99007d370f18,0x9a007d380e18,0x920077380e17,0x97007b390e17,0x8f0076390e16,0x8b00743a0e15,0x8800733b0e14,0x80006d3b0e13,0x8500723c0e13,0x7b00693c0d12,0x7900683d0d11,0x7100623d0d10,0x69005c3d0d0f,0x6f00623e0d0f,0x67005c3e0d0e,0x5f00563e0d0d,0x5d00543f0c0c,0x55004e3f0c0b,0x4e00473f0c0a,0x4500403f0c09,0x470042400c08,0x3f003c400c07,0x380035400c06,0x30002e400c05,0x270026400b04,0x1f001e400b03,0x160015400b02,0xc000c400b01]
  | 26 => #[0x3f0a01,0x3e0a01,0x3e0a02,0x3e0a03,0x3d0a04,0x3d0a05,0x3d0a06,0x3c0a06,0x3c0a07,0x3b0a07,0x3b0a08,0x3b0909,0x3a090a,0x39090b,0x38090c,0x38090d,0x37090d,0x37090e,0x8000236090f,0x36080f,0x350810,0x340811,0xb0003330812,0x150008320813,0x2e001b320814,0x1c000c310814,0x32001d310815,0x2c0016300716,0x1a00092f0716,0x3100192f0717,0x21000d2e0717,0x36001b2e0718,0x2800112d0718,0x2f00152c0719,0x4100212c071a,0x24000c2b061a,0x3800182b061b,0x2b000f2a061b,0x3e001a2a061c,0x32001329061c,0x43001d29061d,0x36001228051e,0x2f000c28041f,0x28031f,0x28031e,0x28021d,0x29021d,0x29021c,0x2a021c,0x2a021b,0x2b011b,0x2b011a,0x2b0119,0x2c0119,0x2c0118,0x2d0118,0x2d0117,0x2e0016,0x2e0015,0x2f0015,0x2f0014,0x300014,0x300013,0x310013]
  | 27 => #[0x310012,0x320012,0x320011,0x330011,0x330010,0x34000f,0x3f0100,0x400100,0x80007400101,0xe000c400102,0x14000e400103,0x270020410104,0x2b0020410105,0x320022410206,0x370022410207,0x3c0022410208,0x400022410209,0x45002241020a,0x4a002241020b,0x4e002241020c,0x53003141030c,0x58003141030d,0x5d003141030e,0x59003140030e,0x5e003140030f,0x630031400310,0x680031400311,0x6700313f0312,0x6e003e3f0412,0x73003f3f0413,0x73003e3e0414,0x79003f3e0415,0x79003e3d0416,0x7f003e3d0417,0x7a003d3c0417,0x80003e3c0418,0x87004a3c0518,0x8800493b0519,0x8400473a0519,0x8a00493a051a,0x8c004839051b,0x87004638051b,0x8d004838051c,0x95005338061c,0x91005137061c,0x93005136061d,0x8f004e35061d,0x96005035061e,0x91004e34061e,0x99005934071e,0x94005633071e,0x97005632071f,0x93005431071f,0x8e005130071f,0x96005a30081f,0x9100572f081f,0x8c00542e081f,0x8800512d081f,0x7e004c2d081e,0x8500552d091e,0x8000512c091e,0x76004b2c091d,0x6b00442c091c,0x72004c2c0a1c]
  | 28 => #[0x6700442c0a1b,0x4d00312c0a19,0x47002e2d0a18,0x3f00292d0b17,0x4900312e0b17,0x3800242e0b16,0x31001f2f0b15,0x2a001a300b14,0x300b13,0x310c12,0x320c11,0x320c10,0x330c10,0x330c0f,0x340c0e,0x350c0d,0x360c0c,0x360d0b,0x370d0b,0x370d0a,0x380d09,0x390d08,0x390d07,0x3a0d07,0x3a0d06,0x3b0d05,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e03,0x3d0e02,0x3e0e01,0x200020410e01,0x250025410f02,0x340034420f03,0x3a0039420f04,0x410040430f04,0x470045430f05,0x4d004b430f06,0x520050440f06,0x580055440f07,0x63005f450f08,0x690064450f09,0x73006d46100a,0x79007246100b,0x83007a47100c,0x89007f47100d,0x8c008248100d,0x92008748100e,0x98008b48100f,0x9b008e49100f,0xa10092491010,0xa70096491011,0xa80098491111,0xaf009d491112,0xb1009f4a1112,0xb700a34a1113,0xbd00a74a1114,0xc400ab4a1115,0xcc00b04b1116,0xd300b44b1117,0xd400b74b1217,0xdb00bb4b1218,0xe100be4b1219]
  | 29 => #[0xe800c24b121a,0xe600c04a121a,0xed00c34a121b,0xf300c64a121c,0xf500ca4a131c,0xfc00ce4a131d,0xfa00cc49131d,0x10100cf49131e,0xff00ce48131e,0xfe00cd47131e,0x10400d047131f,0x10700d447141f,0x10500d346141f,0x10300d245141f,0x10200d044141f,0x10000cf43141f,0xfe00ce42141f,0x10000d242151f,0xfe00d041151f,0xf700cd41151e,0xf500cb40151e,0xf200c93f151e,0xeb00c53f151d,0xe800c23e151d,0xe000bd3e151c,0xdf00be3d161c,0xd700b93d161b,0xd400b63c161b,0xcc00b13c161a,0xc900ad3b161a,0xc100a83b1619,0xb800a23b1618,0xb5009e3a1618,0xac00983a1617,0xa400913a1616,0xa10090391716,0x990088391715,0x900081391714,0x860079391713,0x7d0071391712,0x730069391711,0x690060391710,0x5f005639170f,0x53004c39170e,0x48004239180d,0x4500403a180c,0x3700333a180b,0x2600223a180a,0x300023a1809,0x3b1808,0x3b1807,0x3b1806,0x3c1806,0x3c1805,0x3d1804,0x3d1803,0x3d1902,0x3e1901,0x2e002d411a03,0x3d003c421a04,0x440043421a05,0x510050431a06,0x580056431a07,0x790075461a0a]
  | 30 => #[0xae00a54a1b10,0xb800ad4b1b11,0xbe00b24b1b12,0xc800ba4c1b13,0xd900c84e1b15,0xe200cf4f1b16,0xeb00d6501b17,0xf400dc511b18,0xfb00e1511b19,0x10300e7521b1a,0x10c00ed531b1b,0x11500f3531c1c,0x11600f5541c1c,0x11d00f9541c1d,0x12600fe551c1e,0x12d0102551c1f,0x12c0101541c1f,0x12c0102531d1f,0x12400fe531d1e,0x12300fd521d1e,0x11b00f9521d1d,0x11a00f7511d1d,0x11100f1501d1c,0x10f00f04f1d1c,0x10800eb4f1d1b,0x10600ea4e1d1b,0xff00e54e1d1a,0xfd00e34d1d1a,0xf600de4d1d19,0xf400dd4c1d19,0xed00d74c1d18,0xeb00d64b1d18,0xe400d04b1d17,0xe200ce4a1d17,0xda00c94a1d16,0xd100c1491d15,0x6c0069421e0a,0x650062421e09,0x5d005a421e08,0x50004e411e07,0x470046411e06,0x11c00f94d1e1e,0x11e00fa4e1e1e,0x11f00fc4f1e1e,0x12701004f1e1f,0x1290101501e1f,0x12a0103511e1f,0x12a0101521d1f,0x11d00fa531d1d,0x11600f6531d1c,0x11400f4521d1c,0x10d00f0521d1b,0x10600eb521d1a,0xfd00e5511d19,0xf600e0511d18,0xf400de501d18,0xed00d9501d17,0xe600d4501d16,0xe400d24f1d16,0xde00cd4f1d15,0xd500c64e1d14,0xcc00be4d1d13,0xc500b94d1d12,0xc200b74c1d12]
  | 31 => #[0xbc00b14c1d11,0xb900af4b1d11,0xb200a94b1d10,0xa900a14a1d0f,0xa2009b4a1d0e,0xa00099491d0e,0x980092491c0d,0x8f0089481c0c,0x850080471c0b,0x7e007a471c0a,0x740071461c09,0x690066451c08,0x620060451c07,0x5e005c441c07,0x570056441c06,0x4b004a431c05,0x3e003d421c04,0x370036421c03,0x2e002e411c03,0x270026411c02,0x200020411c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x100013c1c05,0x3b1b05,0x400033b1b06,0xc00083a1b07,0x12000d3a1b08,0x180012391b09,0x1e0015391b0a,0x220019381b0b,0x33002e381b0c,0x43003e381b0d,0x480042371b0e,0x55004e371b0f,0x62005a371b10,0x67005e361b11,0x720068361b12,0x7d0071361b13,0x87007a361b14,0x8f0081361a15,0x990089361a16,0xa30091361a17,0xac0099361a18,0xb900a4371a19,0xc200ab371a1a,0xcb00b2371a1b,0xce00b5381a1b,0xd700bb381a1c,0xda00be391a1c,0xe100c139191d,0xe400c43a191d,0xec00ca3a191e,0xef00cc3b191e,0xf200cf3c191e,0xfa00d43c191f,0xfd00d63d191f,0x10000d93e191f,0x10200db3f191f]
  | 32 => #[0x10500dd40191f,0x10300da40181f,0x10500db41181f,0x10700dd42181f,0x10100da43181e,0x10300db44181e,0xfb00d744181d,0xfd00d845181d,0xf600d346171c,0xee00ce46171b,0xf000d047171b,0xe900cb47171a,0xe200c7471719,0xe400c8481719,0xdd00c4481718,0xd600bf481717,0xcd00b8481616,0xc700b3481615,0xc000ae481614,0xb900a9481613,0xb200a4481612,0xab009f481611,0xa20097471610,0x9b009247160f,0x95008c47160e,0x8d008647150d,0x8a008346150d,0x84007d46150c,0x7d007746150b,0x73006e45150a,0x6c0069451509,0x62005f441508,0x5b0059441507,0x50004e431506,0x490048431505,0x3c003b421404,0x350035421403,0x260025411402,0x200020411401,0xd000d401401,0x401400,0x3f1400,0x3e1400,0x3e1401,0x3d1402,0x3c1403,0x3c1304,0x3b1304,0x3b1305,0x3a1306,0x391307,0x391308,0x381308,0x381309,0x37130a,0x36130b,0x36130c,0x35130c,0x35120d,0x34120d,0x34120e,0x1d001634120f,0x33120f,0x26001d331210]
  | 33 => #[0xc0005321210,0x2e0024321211,0x36002a311212,0x47003a311213,0x3d0030301213,0x4d003f301214,0x4400362f1214,0x5000402f1115,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a,0x7300592b101a,0x79005d2a101b,0x8400662a101c,0x8f006e2a101d,0x9600702a0f1e,0xa000772a0f1f,0xa4007b2b0f1f,0xa000752b0e1f,0xa400792c0e1f,0xa9007c2d0e1f,0xad00802e0e1f,0xa400782f0d1e,0xa8007b300d1e,0xac007e310d1e,0xa30079310d1d,0xa7007d320d1d,0xa3007b330d1c,0x9f0075330c1c,0x9b0074340c1b,0x9f0077350c1b,0x970072350c1a,0x9b0076360c1a,0x930071360c19,0x980075370c19,0x900070370c18,0x940074380c18,0x89006a380b17,0x8e006e390b17,0x860069390b16,0x8b006d3a0b16,0x8300683a0b15,0x8000683b0b14,0x7900623b0b13,0x7e00673c0b13,0x74005e3c0a12,0x72005e3d0a11,0x6a00593d0a10,0x6300533d0a0f,0x6900593e0a0f,0x6200543e0a0e,0x5a004e3e0a0d,0x5a004f3f0a0c,0x5100473f090b,0x4900413f090a,0x41003b3f0909,0x43003e400908,0x3c0038400907,0x350032400906,0x2d002b400905]
  | 34 => #[0x250023400804,0x1d001c400803,0x140014400802,0xb000b400801,0x400800,0x3f0800,0x3f0701,0x3e0702,0x3e0703,0x3e0704,0x3d0705,0x3d0706,0x3c0707,0x3c0708,0x3b0609,0x3b060a,0x3a060b,0x39060c,0x39060d,0x38060e,0x20001238060f,0x37050f,0x100005370510,0x360510,0xf0004360511,0x350511,0x100004350512,0x340512,0x120005340513,0x150006330514,0x180006330415,0x320415,0x1a0006320416,0x310416,0x1d0007310417,0x300417,0x2f0418,0x2e0419,0x2e0319,0x2d031a,0x2c031b,0x2b031c,0x2a031d,0x28021e,0x28021f,0x28011f,0x28001f,0x28001e,0x28001d,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2b001b,0x2b001a,0x2b0019,0x2c0019,0x2c0018,0x2d0018,0x2d0017,0x340010,0x35000f,0x36000e,0x38000b]
  | 35 => #[0x3d0203,0x3e0202,0x3e0201,0x3f0200,0x400200,0x90008400201,0x110010400302,0x260023410303,0x2b0026410304,0x300029410305,0x35002b410306,0x3a002d410307,0x410031420307,0x450031420308,0x4a0031420309,0x52003d42040a,0x57003e42040b,0x5c003f42040c,0x61004042040d,0x66004042040e,0x6b004142040f,0x700041420410,0x71004c410510,0x76004d410511,0x7c004d410512,0x81004e410513,0x7e004d400513,0x83004e400514,0x89004e400515,0x8900583f0615,0x8f00593f0616,0x95005a3f0617,0x9000583e0617,0x9600593e0618,0x9800593d0619,0x9f00633c071a,0xa500643c071b,0xa100623b071b,0xa800643b071c,0xa400623a071c,0xa0006039071c,0xa6006139071d,0xa2006038071d,0xa8006938081d,0xab006937081e,0xa7006736081e,0xa3006535081e,0xab006735081f,0xa7006534081f,0xad006e34091f,0xa9006c33091f,0xa5006932091f,0xa0006631091f,0xa6006e310a1f,0xa2006b300a1f,0x9500642f0a1e,0x87005b2e0a1d,0x8c00622e0b1d,0x83005c2e0b1c,0x7900552e0b1b,0x6e004e2e0b1a,0x7300542e0c1a,0x68004c2e0c19,0x5c00422e0c18]
  | 36 => #[0x57003f2f0c17,0x4900342f0c16,0x430030300c15,0x480036300d15,0x380028300d14,0x320023310d13,0x17000c310d12,0x20000320d11,0x320d10,0x330d10,0x330d0f,0x340d0e,0x340e0e,0x350e0d,0x360e0c,0x360e0b,0x370e0b,0x370e0a,0x380e09,0x390e08,0x390e07,0x3a0e07,0x3a0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f03,0x3d0f02,0x3e0f01,0x3f0f00,0x400f00,0x401000,0x200020411001,0x250025411002,0x2f002f421002,0x350034421003,0x3b003a421004,0x420040431004,0x470046431005,0x530050441006,0x5e005a451007,0x63005f451008,0x640060451108,0x6e0069461109,0x74006e46110a,0x78007247110a,0x7e007747110b,0x87007f48110c,0x8d008448110d,0x96008b49110e,0x9c009049110f,0x9f00924a110f,0xa600984a1210,0xac009d4a1211,0xb500a34b1212,0xbb00a84b1213,0xc100ac4b1214,0xc400ae4c1214,0xca00b24c1215,0xd000b54c1216,0xd600b94c1217,0xd800bc4c1317,0xdf00c04c1318,0xe700c54d1319]
  | 37 => #[0xe500c34c1319,0xec00c74c131a,0xee00c84d131a,0xf200ca4c131b,0xf900cd4c131c,0xfb00d14c141c,0x10200d44c141d,0x10000d34b141d,0x10700d64b141e,0x10500d54a141e,0x10c00d84a141f,0x10a00d749141f,0x10d00db49151f,0x10b00da48151f,0x10900d847151f,0x10700d746151f,0x10600d645151f,0x10400d544151f,0x10600d844161f,0xff00d544161e,0xfd00d343161e,0xfb00d242161e,0xf200cc41161d,0xf000ca40161d,0xe800c640161c,0xe500c33f161c,0xde00be3f161b,0xdc00bf3e171b,0xd500b93e171a,0xc900b13d1719,0xc100ab3d1718,0xbe00a83c1718,0xb600a13c1717,0xae009b3c1716,0xaa00973b1716,0xa100913b1715,0x99008a3b1714,0x9a008c3b1814,0x9100843b1813,0x89007d3b1812,0x8400783a1812,0x8000753b1811,0x7100683a1810,0x67005f3a180f,0x5c00553a180e,0x5900533b180d,0x4e00483b180c,0x42003d3b180b,0x3400303b180a,0x2400213b1909,0x400033b1908,0x2300213c1908,0x3c1907,0x3c1906,0x3d1905,0x3d1904,0x3d1903,0x3e1902,0x3f1b00,0x401b00,0xe000e401b01,0x270026411b02,0x2e002e411b03,0x3d003d421b04]
  | 38 => #[0x450044421b05,0x520050431b06,0x590057431b07,0x640062441b08,0x6f006c451b09,0x760072451b0a,0x7a0076461b0a,0x81007c461b0b,0x8b0085471b0c,0x8b0086471c0c,0x92008c471c0d,0x95008f481c0d,0x9c0095481c0e,0xa6009e491c0f,0xaf00a64a1c10,0xb800ae4b1c11,0xbf00b34b1c12,0xc800bb4c1c13,0xd200c24d1c14,0xda00ca4e1c15,0xe100cf4e1c16,0xe300d14f1c16,0xea00d64f1c17,0xec00d8501c17,0xf300dc501c18,0xf500de511c18,0xfc00e3511c19,0x10500e9521c1a,0x10d00ef531c1b,0x10f00f1531d1b,0x11800f7541d1c,0x11f00fb541d1d,0x1270101551d1e,0x12f0105551d1f,0x12d0104541d1f,0x10800ec4e1e1b,0x10000e74e1e1a,0xfe00e54d1e1a,0xf700e04d1e19,0xf500de4c1e19,0xee00d94c1e18,0xec00d74b1e18,0xe500d24b1e17,0xe300d04a1e17,0xdb00ca4a1e16,0xd200c3491e15,0xc900bb481e14,0xc100b5481e13,0xbf00b3471e13,0xb800ad471e12,0xb500aa461e12,0xae00a4461e11,0xa4009b451e10,0x9c0095451e0f,0x92008b441e0e,0x8a0085441e0d,0x80007b431e0c,0x780074431e0b,0xec00d6481d19,0xf400db481d1a,0xf600dd491d1a,0xfd00e2491d1b,0xff00e34a1d1b,0x10700e94a1d1c]
  | 39 => #[0x10800ea4b1d1c,0x11000ef4b1d1d,0x11200f04c1d1d,0x11300f24d1d1d,0x11b00f64d1d1e,0x11c00f84e1d1e,0x11e00f94f1d1e,0x12500fd4f1d1f,0x12700ff501d1f,0x11300f2521c1c,0x10c00ee521c1b,0xe500d3501c16,0xdd00cc4f1c15,0xd400c44e1c14,0xcb00bd4d1c13,0xc400b84d1c12,0xc200b64c1c12,0xbb00b04c1c11,0xb200a84b1c10,0xa800a04a1c0f,0xa1009a4a1b0e,0x9e0097491b0e,0x980091491b0d,0x8e0088481b0c,0x84007f471b0b,0x7e007a471b0a,0x730070461b09,0x690066451b08,0x620060451b07,0x5e005b441b07,0x570055441b06,0x4b004a431b05,0x370036421b03,0x200020411b01,0x3e1b00,0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3c1a05,0x3b1a05,0x3b1a06,0x500033a1a07,0xc00083a1a08,0x12000c391a09,0x170010391a0a,0x1c0016381a0b,0x31002d381a0c,0x42003c381a0d,0x460040371a0e,0x45003e37190e,0x52004b37190f,0x5f0056371910,0x64005a361911,0x6f0064361912,0x7a006e361913,0x840077361914,0x8e007f361915,0x980087361916,0xa1008f361917,0xaa0097361918,0xb5009f371819,0xbe00a637181a,0xc700ac37181b]
  | 40 => #[0xcb00b038181b,0xd300b638181c,0xd600b939181c,0xdf00be39181d,0xe200c13a181d,0xea00c73a181e,0xed00c93b181e,0xeb00c63b171e,0xee00c93c171e,0xf600cd3c171f,0xf900d03d171f,0xfc00d23e171f,0xfe00d43f171f,0x10100d640171f,0x10100d441161f,0x10300d642161f,0xf700d144161d,0xf900d245161d,0xf200cc46151c,0xeb00c846151b,0xed00ca47151b,0xe600c647151a,0xdf00c1471519,0xe100c3481519,0xda00bf481518,0xd300ba481517,0xd100b8481417,0xcb00b3481416,0xc400af481415,0xbd00aa481414,0xb600a5481413,0xb000a0481412,0xa9009c481411,0xa00094471410,0x9f0092471310,0x98008d47130f,0x92008847130e,0x8c008347130d,0x88008046130d,0x82007b46130c,0x7c007646130b,0x72006d45130a,0x6b0067451309,0x61005d441308,0x5a0058441307,0x5a0057441207,0x4e004c431206,0x480047431205,0x3b003a421204,0x350034421203,0x260025411202,0x200020411201,0xd000d401201,0x401200,0x3f1200,0x3e1200,0x3e1101,0x3d1102,0x3c1103,0x3c1104,0x3b1104,0x3b1105,0x3a1106,0x391107]
  | 41 => #[0x391108,0x381108,0x381009,0x37100a,0x36100b,0x36100c,0x35100c,0x35100d,0x34100d,0x34100e,0xf000834100f,0x33100f,0x1b0012331010,0x320f10,0x1e0014320f11,0x27001b310f12,0x3c002e310f13,0x2f0022300f13,0x420032300f14,0x3700282f0f14,0x4800372f0f15,0x4f003c2e0f16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6a004f2b0e1a,0x7000522a0e1b,0x6b004d2a0d1b,0x7700562a0d1c,0x82005e2a0d1d,0x8d00652a0d1e,0x88005e2a0c1e,0x9200652a0c1f,0x9600692b0c1f,0x9b006c2c0c1f,0x9600662c0b1f,0x9a00692d0b1f,0x9f006c2e0b1f,0x9a006b2f0b1e,0x990067300a1e,0x9e006a310a1e,0x950066310a1d,0x9a0069320a1d,0x960068330a1c,0x920067340a1b,0x8e006034091b,0x92006435091b,0x8a006035091a,0x8f006336091a,0x87005f360919,0x8c0063370919,0x84005e370918,0x890062380918,0x7d0057380817,0x82005b390817,0x7a0057390816,0x80005b3a0816,0x7800573a0815,0x7600583b0814,0x6f00533b0813,0x7500583c0813,0x6a004e3c0712]
  | 42 => #[0x69004f3d0711,0x62004b3d0710,0x5a00463d070f,0x61004c3e070f,0x5a00483e070e,0x5300433e070d,0x5300453f070c,0x4a003d3f060b,0x4300383f060a,0x3b00333f0609,0x3f0037400608,0x380032400607,0x31002d400606,0x2a0027400605,0x220020400504,0x1b0019400503,0x130012400502,0xa000a400501,0x400500,0x3f0500,0x3f0401,0x3e0402,0x3e0403,0x3e0404,0x3d0405,0x3d0406,0x3c0407,0x3c0307,0x3c0308,0x3b0309,0x3b030a,0x3a030b,0x39030c,0x39030d,0x38030e,0x38030f,0x37020f,0x370210,0x360210,0x360211,0x350211,0x350212,0x340212,0x340213,0x330214,0x330115,0x320115,0x320116,0x310116,0x310117,0x300117,0x2f0118,0x2e0119,0x2e0019,0x2d001a,0x2c001b,0x2b001c,0x2a001d,0x310213,0x320212,0x340310,0x34030f,0x35030f,0x35030e]
  | 43 => #[0x36030e,0x36030d,0x37030c,0x38030b,0x38030a,0x39040a,0x390409,0x3a0409,0x3a0408,0x3a0407,0x3b0406,0x3c0405,0x3d0404,0x3d0503,0x3e0502,0x3e0501,0x130013400602,0x280027410603,0x2e002b410604,0x340030410605,0x390035410606,0x3f0039410607,0x46003f420607,0x4b0043420608,0x530049420709,0x58004d42070a,0x5e005142070b,0x64005442070c,0x6a005742070d,0x70005a42070e,0x75005d42070f,0x7b005f420710,0x7a0062410810,0x800065410811,0x860068410812,0x8c006a410813,0x890068400813,0x8f006a400814,0x96006c400815,0x9400703f0915,0x9b00733f0916,0xa100753f0917,0x9d00733e0917,0xa400753e0918,0xa600753d0919,0xad007c3c0a1a,0xb3007f3c0a1b,0xb0007c3b0a1b,0xb6007f3b0a1c,0xb3007c3a0a1c,0xaf007a390a1c,0xb6007d390a1d,0xb2007a380a1d,0xb70082380b1d,0xba0082370b1e,0xb70080360b1e,0xb3007d350b1e,0xba0080350b1f,0xb7007e340b1f,0xbb0085340c1f,0xb80082330c1f,0xb40080320c1f,0xb0007d310c1f,0xac007a300c1f]
  | 44 => #[0xb00080300d1f,0x96006e2e0d1d,0x9a00742e0e1d,0x90006d2e0e1c,0x8600662e0e1b,0x7c005f2e0e1a,0x7100562e0e19,0x6900522e0f18,0x64004e2f0f17,0x5700442f0f16,0x510040300f15,0x2d0021311012,0x24001a321011,0x321010,0x36110b,0x37110b,0x37110a,0x381109,0x3a1107,0x3c1203,0x3d1203,0x3d1202,0x3e1201,0x30002f421202,0x420041431304,0x480047431305,0x540052441306,0x5f005c451307,0x650062451308,0x6f006b461309,0x75007046130a,0x79007447130a,0x7f007947130b,0x89008148130c,0x8f008648130d,0x90008748140d,0x99008f49140e,0x9f009449140f,0xa200974a140f,0xa8009c4a1410,0xae00a04a1411,0xb700a74b1412,0xbe00ac4b1413,0xc400b04b1414,0xc600b24c1414,0xcd00b74c1415,0xce00b94c1515,0xd500bd4c1516,0xdb00c24c1517,0xe200c64c1518,0xeb00cb4d1519,0xe900ca4c1519,0xef00ce4c151a,0xf100cf4d151a,0xf600d14c151b,0xf800d54c161b,0xff00d84c161c,0x10600dc4c161d,0x10400db4b161d,0x10b00de4b161e,0x10900dd4a161e,0x11000e04a161f,0x11100e349171f,0x10f00e148171f]
  | 45 => #[0x10d00e047171f,0x10c00df46171f,0x10a00dd45171f,0x10800dc44171f,0x10a00e044181f,0xff00d842181e,0xf600d241181d,0xf400d140181d,0xec00cc40181c,0xe900c93f181c,0xe100c43f181b,0xde00c13e181b,0xd600bc3e181a,0xd800be3e191a,0xcd00b53d1919,0xc500af3d1918,0xc100ac3c1918,0xb900a63c1917,0xb1009f3c1916,0xad009b3b1916,0xa400953b1915,0x9c008d3b1914,0x9300863b1913,0x8a007f3b1912,0x85007a3a1912,0x8100773b1911,0x73006b3a1a10,0x6900623a1a0f,0x5f00583a1a0e,0x5b00553b1a0d,0x50004b3b1a0c,0x4400403b1a0b,0x3600333b1a0a,0x2600233b1a09,0xc00083b1a08,0x2400223c1a08,0x500033c1a07,0x3c1a06,0x3d1a05,0x3d1a04,0x3d1b04,0x3d1b03,0x3e1b02,0x3e1b01,0x4a0049431a05,0x5d005b441a07,0x680066451a08,0x84007f471a0b,0x9e0096491a0e,0xa7009e4a1a0f,0xb100a74b1b10,0xc100b44c1b12,0xca00bc4d1b13,0xd300c34e1b14,0xfc00e2521b19,0x12400fd541c1e,0x12100fd501e1e,0x12d0105531e1f,0x1260100541d1e,0xff00e6521d19,0xb000a74a1d10,0x7a0077461c0a,0x70006d451c09,0x520050431c06]
  | 46 => #[0x3e1c02,0x3d1c03,0x3c1b05,0xc00083b1b07,0x1800123a1b09,0x2e002a391b0b,0x3f003a391b0c,0x51004a381b0e,0x5d0056381b0f,0x680060381b10,0x73006a381b11,0x7d0073381b12,0x87007c381b13,0x910084381b14,0x99008a381a15,0xa20092381a16,0xab0099381a17,0xb400a0381a18,0xc000ab391a19,0xc900b1391a1a,0xd500bb3a1a1b,0xdd00c13a1a1c,0xe000c43b1a1c,0xea00c93c191d,0xed00cc3d191d,0xf500d13d191e,0xf800d43e191e,0xfb00d63f191e,0x10700df41191f,0x10900e042191f,0x10800de43181f,0x10c00e145181f,0x10400dd45181e,0x10600de46181e,0x10100db47181d,0x10200dd48181d,0xf900d648171c,0xf200d148171b,0xf400d349171b,0xed00cf49171a,0xe600ca491719,0xdf00c6491718,0xe100c74a1718,0xda00c34a1717,0xd200bc4a1616,0xcb00b74a1615,0xc900b5491615,0xc200b0491614,0xbb00ab491613,0xb500a6491612,0xae00a1491611,0xa5009a481610,0x9e009448160f,0x98008f48160e,0x87008047150c,0x77007246150a,0x660063451508,0x550053441506,0x430042431404,0x7c00622c111a,0x78005e2c101a,0x7e00622b101b,0x89006a2b101c,0x9400722b101d]
  | 47 => #[0x9a00742b0f1e,0x9f00782c0f1e,0xa8007e2c0f1f,0xad00822d0f1f,0xb100832f0e1f,0xb50086300e1f,0xb00081320d1e,0xb40084330d1e,0xab0080330d1d,0xaf0083340d1d,0xab0082350d1c,0xab007f360c1c,0xa4007b360c1b,0xa8007e370c1b,0xa0007a370c1a,0xa4007d380c1a,0x9c0078380c19,0xa0007c390c19,0x990077390c18,0x9d007b3a0c18,0x9200723a0b17,0x9700753b0b17,0x8f00713b0b16,0x8d00703c0b15,0x85006c3c0b14,0x8a00703d0b14,0x83006c3d0b13,0x7e00673e0a12,0x7700633e0a11,0x70005e3e0a10,0x7600633f0a10,0x6f005f3f0a0f,0x68005a3f0a0e,0x6100553f0a0d,0x68005b400a0d,0x610056400a0c,0x58004e40090b,0x51004940090a,0x4b0044400909,0x3e0701,0x3d0704,0x3c0706,0x3b0707,0x3b0708,0x3a060a,0x39060b,0x38060c,0x38060d,0x37060e,0x37060f,0x36050f,0x350510,0x340511,0x330512,0x330513,0x320514,0x310415,0x300416,0x2f0417,0x2e0418,0x2d0419,0x2d0319,0x2c031a,0x29031c]
  | 48 => #[0x29031d,0x2e0017,0x2f0016,0x300015,0x310014,0x320013,0x330012,0x340011,0x37000d,0x38000c,0x39000a,0x180016400303,0x3f002e410308,0x440030410309,0x4d003a41040a,0x52003c41040b,0x57003d41040c,0x5d003e41040d,0x62003f41040e,0x5e003d40040e,0x63003e40040f,0x69003f400410,0x6d004a400510,0x73004b400511,0x73004a3f0512,0x79004b3f0513,0x79004a3e0514,0x7f004b3e0515,0x8400563e0615,0x8500553d0616,0x8700543c0617,0x8d00553c0618,0x8f00553b0619,0x8a00523a0619,0x97005e3a071a,0x99005e39071b,0x9c005e38071c,0x97005b37071c,0x9a005b36071d,0x9c006235081d,0x9f006234081e,0x9b006033081e,0x9e006032081f,0x9c006330091f,0x9800602f091f,0x9e00682f0a1f,0x9900652e0a1f,0x8b005c2d0a1e,0x8200572d0a1d,0x87005e2d0b1d,0x82005a2c0b1d,0x7800532c0b1c,0x6d004b2c0b1b,0x7300502d0b1b,0x6800482d0b1a,0x6d004f2d0c1a,0x6100462d0c19,0x54003c2d0c18,0x4e00382e0c17,0x3f002b2e0c16,0x3800262f0c15,0x3e002d2f0d15,0x210014300d13,0x590056441007]
  | 49 => #[0x84007c47110c,0x93008848110e,0xa30096491210,0xaa009a491211,0xb200a14a1212,0xb900a54a1213,0xbf00aa4a1214,0xc800b04b1215,0xce00b44b1216,0xd600ba4b1317,0xdd00be4b1318,0xe300c24b1319,0xea00c54b131a,0xf000c94b131b,0xf700ce4a141c,0xfe00d24a141d,0xfc00d049141d,0x10300d449141e,0x10200d248141e,0x10200d343151f,0xf900d041161e,0xf700cf40161e,0xf500cc3f161e,0xed00c83f161d,0xea00c53e161d,0xd600b93c171b,0xce00b33c171a,0xcb00b03b171a,0xc200aa3b1719,0xba00a43b1718,0xb600a13a1718,0xae009a3a1717,0xa600943a1716,0x910083391814,0x88007b391813,0x7e0073391812,0x75006b391811,0x6b0062391810,0x60005839180f,0x55004e39180e,0x51004b3a180d,0x3b1907,0x3c1905,0x3c1904,0x9f0098491c0e,0xfe00e4521c19,0x10600ea4d1e1b,0xfd00e44c1e1a,0xf300dd4b1e19,0xea00d54a1e18,0xe100ce491e17,0xd700c6481e16,0xd000c1481e15,0xce00bf471e15,0xc600b9471e14,0xf800de4a1d1a,0x10100e54b1d1b,0x10300e74c1d1b,0x10a00ec4c1d1c,0x11500f34e1d1d,0x3e1a02,0x3d1a03,0x500033b1a07,0x12000c3a1a09]
  | 50 => #[0x2d0029391a0b,0x3d0038391a0c,0x4f0049381a0e,0x4e004738190e,0x5a005338190f,0x66005d381910,0x700067381911,0x7a0070381912,0x840078381913,0x8e0080381914,0x970088381915,0xa00090381916,0xa90097381917,0xb2009e381918,0xbd00a6391819,0xc500ac39181a,0xd100b63a181b,0xda00bc3a181c,0xdd00be3b181c,0xe800c73c181d,0xeb00c93d181d,0xf300ce3d181e,0xf400cd3e171e,0xf700d03f171e,0x10300d841171f,0x10500d942171f,0x10600db43171f,0x10400d743161f,0x10800da45161f,0x10000d645161e,0x10200d746161e,0xfd00d547161d,0xff00d648161d,0xf600cf48151c,0xef00cb48151b,0xf100cd49151b,0xea00c949151a,0xe300c5491519,0xdc00c0491518,0xde00c24a1518,0xd700be4a1517,0xd600bb4a1417,0xcf00b74a1416,0xc800b34a1415,0xc600b1491415,0xbf00ac491414,0xb900a8491413,0xb200a3491412,0xac009e491411,0xa30097481410,0xa20095481310,0x9b009048130f,0x95008b48130e,0x85007e47130c,0x540052441206,0x420041431204,0x7000542c0e1a,0x7600582b0e1b,0x7100522b0d1b,0x7d005a2b0d1c,0x8700622b0d1d,0x9200692b0d1e,0x9100672c0c1e,0x9f00702d0c1f]
  | 51 => #[0xa400732e0c1f,0xa300702f0b1f,0xa70073300b1f,0xa30072310b1e,0xa2006d320a1e,0xa60070330a1e,0x9e006c330a1d,0xa20070340a1d,0x9f006f350a1c,0xa30072360a1c,0x9b006e360a1b,0x97006736091b,0x9b006a37091b,0x94006637091a,0x98006a38091a,0x910066380919,0x950069390919,0x8e0066390918,0x9200693a0918,0x87005f3a0817,0x8c00623b0817,0x85005f3b0816,0x83005f3c0815,0x7c005c3c0814,0x8100603d0814,0x7a005d3d0813,0x7500573e0712,0x6f00543e0711,0x6800503e0710,0x6e00553f0710,0x6800523f070f,0x61004e3f070e,0x5a004a3f070d,0x61005040070d,0x5b004c40070c,0x52004440060b,0x4c004040060a,0x45003c400609,0x3e0401,0x3c0406,0x3b0307,0x3b0308,0x3a030a,0x39030b,0x38030c,0x38030d,0x37030e,0x37030f,0x36020f,0x350210,0x340211,0x330212,0x330213,0x320214,0x310115,0x300116,0x2f0117,0x2e0118,0x2d0119,0x2d0019,0x2c001a,0x2e0117,0x2f0216,0x300215]
  | 52 => #[0x310214,0x320213,0x37030d,0x39030a,0x3b0408,0x3b0407,0x1c001a400603,0x45003d410608,0x4d0044410709,0x53004941070a,0x59004d41070b,0x60005041070c,0x66005441070d,0x6c005741070e,0x68005340070e,0x6e005740070f,0x74005a400710,0x77005f400810,0x7d0062400811,0x7e00613f0812,0x8400643f0813,0x8600643e0814,0x8c00663e0815,0x90006d3e0915,0x92006d3d0916,0x94006d3c0917,0x9b00703c0918,0x9e00703b0919,0x9a006d3a0919,0xa500773a0a1a,0xa80077390a1b,0xab0077380a1c,0xa70075370a1c,0xab0075360a1d,0xab007a350b1d,0xaf007a340b1e,0xab0078330b1e,0xaf0079320b1f,0xa800772f0c1f,0xa8007a2e0d1f,0x9b00712d0d1e,0x91006a2d0d1d,0x8c00662c0d1d,0x91006c2c0e1d,0x8600652c0e1c,0x7c005d2c0e1b,0x8100622d0e1b,0x76005a2d0e1a,0x6b00512d0e19,0x62004c2d0f18,0x5d00482e0f17,0x96008d48140e,0xa50099491410,0xb500a54a1412,0xbb00aa4a1413,0xc200ae4a1414,0xcb00b54b1415,0xcc00b74b1515,0xd300bb4b1516,0xd900c04b1517,0xe000c44b1518,0xe700c84b1519,0xed00cc4b151a,0xf400d04b151b]
  | 53 => #[0xf600d34b161b,0xfb00d54a161c,0x10200d94a161d,0x10000d849161d,0x10800db49161e,0x10600da48161e,0x10b00dc47161f,0xfd00d741181e,0xfb00d540181e,0xf900d33f181e,0xf100ce3f181d,0xee00cc3e181d,0xe300c43d181c,0xdb00be3d181b,0xd800bc3c181b,0xd000b63c181a,0xd100b83c191a,0xce00b53b191a,0xc600af3b1919,0xbe00a93b1918,0xba00a53a1918,0xb1009f3a1917,0xa900983a1916,0x9c008c391915,0x930085391914,0x89007d391913,0x800075391912,0x76006c391911,0x6d0065391a10,0x63005b391a0f,0x570051391a0e,0x4b0045391a0d,0x53004e3a1a0d,0x4700423a1a0c,0x3a00353a1a0b,0x2900253a1a0a,0x3d1b02]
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
  k < 3429 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3424 : ∀ i : Fin 5, validPacked (3424+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3429) : validPacked i := by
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
  have hh := validCert_3424 ⟨i-3424,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨219,37,272,16⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x160016001500150014001300130012001200110010000f000e000e000d000c,0x2000200020001f001f001e001d001d001c001b001a00190018001800170017,0x25002500250025002500250024002400240024002300230022002100210021,0x28002800280028002800270027002700270027002700270027002700270026,0x30002f002f002f002e002e002e002d002c002b002b002a002a002a00290028,0x3c003c003b003b003a00390038003700360036003500340033003300320031,0x48004800470047004600450045004400430043004200410040003f003e003d,0x54005300530052005100510050004f004f004e004d004c004b004a004a0049,0x5f005e005e005d005c005c005b005a005a0059005800580057005700560055,0x6a006900690068006700660065006500640064006300620062006100600060,0x76007600750074007300720072007100700070006f006f006e006d006c006b,0x8100810080007f007f007e007e007d007c007c007b007a007a007900780077,0x86008600860086008500850085008500840084008400840083008300820081,0x8a008a00890089008900890088008800880088008800880087008600860086,0x930092009100910090008f008e008e008e008d008d008c008c008c008b008b,0xa0009f009e009d009c009c009b009a00990098009700970096009500940094,0xac00ab00aa00a900a900a800a700a600a500a400a400a300a200a200a100a1,0xb600b600b500b400b300b200b100b100b000af005700570056005600ae00ad,0xc100c000bf00bf00be00be00bd00bc00bc00bb00ba00ba00b900b900b800b7,0xc900c800c800c700c700c600c600c500c500c400c400c300c300c200c200c1,0xd100d000d000cf00cf00ce00ce00cd00cd00cc00cc00cb00ca00ca00c900c9,0xd800d800d700d700d600d600d600d500d500d500d400d300d300d200d200d2,0xdf00df00df00de00dd00dd00dc00db00db00da00da00da00d900d900d900d8,0xe800e700e600e600e500e400e300e300e300e200e200e100e000e000e000df,0xf000f000ef00ef00ee00ee00ed00ed00ec00eb00eb00ea00ea00e900e900e8,0xfc00fb00fa00fa00f900f900f800f700f600f600f500f500f400f300f200f1,0x1090108010701060105010501040103010201020101010000ff00fe00fd00fd,0x1170116011501140113011201110110010f010f010e010d010c010b010a010a,0x124012301220121012101200120011f011e011d011c011b011b011a01190118,0x12b012b012b012a012a012a0129012901290128012801270126012601250125,0x1300130012f012f012f012f012f012e012e012d012d012d012d012c012c012b,0x138013701360135013401340134013301330133013201320132013201310130,0x143014201410140013f013e013d013c013b013b013a013a013a013901390138,0x14e014e014d014c014c014b014a014901490148014801470146014501440143,0x15a01590158015701570156015501550154015301530152015201510150014f,0x16401640163016201620161016101610160015f015e015e015d015c015c015b,0x170016f016f016e016d016d016c016c016b016a016901680167016701660165,0x17f017e017d017c017b017a017a017901780177017601750174017301720171,0x189018801870187018601850185018401840183018201820181018101800180,0x18d018d018d018c018c018c018c018b018b018b018b018b018a018a018a0189,0x18f018f018f018f018f018e018e018e018e018d018d018d018d018d018d018d,0x19801970196019601950194019401930193019201920191019101910190018f,0x1a101a001a0019f019f019e019e019d019d019c019c019b019b019a01990198,0x1af01ae01ad01ac01ab01aa01a901a801a801a701a601a501a401a301a201a1,0x1b901b801b701b701b601b601b601b501b401b401b301b201b101b101b001b0,0x1c401c401c301c301c201c101c101c001bf01be01bd01bc01bc01bb01ba01ba,0x1d001cf01ce01ce01cd01cc01cb01cb01ca01ca01c901c801c701c601c601c5,0x1db01da01d901d901d801d701d701d601d601d601d501d401d301d201d101d1,0x1e301e301e201e201e101e001e001df01df01df01de01de01de01dd01dc01db,0x1ea01e901e801e801e801e801e701e701e701e601e601e501e401e401e401e3,0x1ef01ef01ee01ee01ee01ed01ed01ec01eb01eb01eb01eb01eb01ea01ea01ea,0x1f701f601f501f501f401f401f301f301f201f201f201f101f101f001f001f0,0x203020302020201020001ff01fe01fd01fc01fc01fb01fa01f901f801f801f7,0x2110210020f020f020e020e020d020c020b020a020902080207020602050204,0x220021f021e021d021c021b021a021902190218021702160215021402130212,0x22b022a02290229022802280227022702260225022402230222022202210221,0x236023602350234023302310232023102300230022f022f022e022e022d022c,0x23e023d023c023c023c023b023b023a02390239023902380237023702370237,0x2430243024202420242024102410241024002400240023f023f023f023e023e,0x24c024b024b024a024902490248024702470247024602460246024502450244,0x25602560255025402530252025102510250024f024f024e024e024d024d024d,0x262026102600260025f025e025d025c025c025b025b025a0259025802570257,0x26c026c026b026a0269026902680267026702660265026402630262]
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

def localPhase1 : Phase := ⟨256,37,272,16⟩
def refs1 : Array ℕ := #[0xc000a02700009026f00070007026e0005000500040003026d000200010000,0x27600160275027500140274001302730012027200100010000e000e0271000c,0x20002000200278001f001e001e001d001c001c001a001a0018001802770017,0x279027902790279027902790024002400240024002300220022002100210021,0x2900290029002900290028002800280028002800280028002800280028027a,0x280028002800030027f027f027e027e027d027c027c027c002b002b027b027b,0x288028702860286028502850284028402830283028302820282028202810281,0x294029402930293029202910290028f028e028d028c028c028b028b028a0289,0x54005300530052005100510050029902990298004d004d0297029602960295,0x29d029c029c029b029a029a005b005a005a0059005800580057005700560055,0x2a902a802a702a602a602a502a402a402a302a202a102a002a0029f029e029e,0x2b402b302b302b202b102b002af02af02ae02ad02ac02ac02ab02ab02aa02a9,0x2bd0082008202bc02bb02bb02bb007f02ba02ba02b902b802b702b702b602b5,0x87008700870087008700870086008600860086008500850085008502bd02bd,0x8a008a0089008902c002c002bf02bf02bf02bf02bf02bf02be02be02be0087,0x93009200910091008f008f008e008e02c2008d008d008c02c102c1008a008a,0xa0009f009e009d02c3009c009b009a00990099009700970096009500940094,0xac00ab00aa00a900a902c600a700a700a502c500a402c400a200a200a100a1,0xb600b600b400b400b302c800b102c700b000af005700570056005600ae00ad,0x2d002cf02ce02ce02cd02cd00bd02cc02cc02cb00ba00ba02ca02ca00b802c9,0x2d802d702d702d602d602d502d502d402d402d302d302d202d202d102d102d0,0x2df02de02dd02dd02dd02dc02dc02dc02db02da02da02da02d902d902d802d8,0x2e200da00da00da00d900d900d800d800d800d700d702e102e002e002e002df,0x2e802e802e802e802e702e702e702e602e502e402e402e302e302e302e202e2,0x2f202f102f002ef02ee02ee02ed02ed02ed02ec02ec02eb02ea02ea02ea02e9,0x2fb02fb02fa02fa02f902f902f802f802f702f602f602f502f402f302f302f2,0x30100fb00fa030000f900f902ff00f702fe02fe00f500f502fd00f200f202fc,0x1090108010701060105010501040103010201020101010000ff00fe00fd00fd,0x1170116011501140113011201110110010f010f010e010d010c010b010a010a,0x124012301220121012101200120011f011e011d011c011b011b011a01190118,0x306030603060305030503050304030403040128030303020126012601250125,0x30b030b030a030a030a01300130013001300309030903080308030703070306,0x31203110310030f030f030e030e030d030d030d030d030c030c030c0133030b,0x31e031d031c031b031a03190318031703160316031503140314031303130313,0x3290328032703260326032503250324032303220322032103210320031f031e,0x15a0159015801570157033103300330032f032e032e032d032c032b032a032a,0x16401640163033201620161016101610160015f015e015e015d015c015c015b,0x33b033a033a03390338033803370337016b0336033501680334016701660333,0x345034403440343034303420342034103400178033f0176033e0174033d033c,0x34d034c01880188034b01860186034a03490348034703470346034603450345,0x18d018d018d018c018c018c018c018b018b018b018b018b034e018a018a034d,0x18f018f018f018f018f018e018e018e018e018d018d018d018d018d018d018d,0x19801980196019601950194019401930193019201920191019101910190018f,0x1a1035401a00353019f035203520351035103500350034f034f019a019a0198,0x35a035901ad01ad01ab035801a9035701a8035601a601a601a401a401a20355,0x1b901b801b701b701b601b601b601b501b401b401b301b2035c01b1035b01b0,0x3620362036103610360035f035f035e01be01be01bd01bc01bc01bb035d035d,0x36d036d036c036c036b036a0369036903680368036703670366036503640363,0x37703760375037503750374037403730372037203710370036f036f036e036e,0x1e501e501e501e5037e037e037d037c037b037b037a03790379037903780378,0x38403830382038203820382038103810381038101e803800380037f037f037f,0x38b038b038a0389038903880388038703860386038503850385038403840384,0x1f7039101f501f503900390038f038f038e038e038e038d038d038c038c038c,0x203020302020201020001ff01fe01fd01fc01fc01fb01fa01f901f801f801f7,0x2110210020f020f020e020e020d020c020b020a020902080207020602050204,0x220021e021e021d021c021b0392021902190218021702160215021302130212,0x22a039903980398039703970227039603950224022403940222022203930393,0x3a203a203a103a003a0039f039f039f039e039e039d039d039c039c039b039a,0x3a903a903a803a803a803a803a703a603a503a503a403a403a303a303a303a3,0x3ae03ad03ad03ad03ac03ac0243024302430242024203ab03aa03aa03aa03aa,0x3b803b703b603b503b503b503b403b403b303b303b203b203b103b003af03af,0x3c203c203c103c003bf03bf03be03be03bd03bd03bc03bb03bb03ba03b903b9,0x3cd03cc03cb03cb03ca03c903c803c703c703c603c603c503c403c403c303c3,0x26c026c03d1026a026903d003cf0267026703ce02640264026303cd]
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

def localPhase2 : Phase := ⟨219,74,288,16⟩
def refs2 : Array ℕ := #[0xf600f700f800f803d803d703d703d603d503d503d403d303d203d201010102,0x3e303e203e1001503e003df03de03dd03dc03db03da03d902fd00f400f500f6,0x3ed03ed03ed03ec03ec03eb03ea03ea03e903e803e703e703e603e603e503e4,0x2a002a002a002a002a002a03f103f103f103f103f003f003f003ef03ef03ee,0x3f303f303f303f303f203f203f203f203f20029002900290029002900290029,0x3f6028002800280027f027f027f027e03f503f503f5027d027d027d03f403f3,0x401040003ff03ff03fe03fe03fd03fc03fb03fa03fa03f903f803f803f70281,0x294029404030293029202910290028f028e028d028c028c028b028b0402028a,0x40904080408040704060406029a029b029b029c040504050404029f029f0295,0x5f005e005e005d005c005c005b005a005a0059005800580057005700570056,0x6a006900690068006700660065006500640064006300620062006100600060,0x40b040a040a0074007300720072007100700070006f006f006e006d006c006b,0x810080008004140413041304130412041104100410040f040e040e040d040c,0x85008500850085008500840084008400840084008300830083041500810081,0x8b008b04170417041704170416041604160416041604160086008600860085,0x4210420041f041f041e041d041c041c041c041b041b041a041a04190418008b,0x427009f009f042602c302c3009b009b04250099042400970423042304220422,0xac00ab00aa042a00a902c600a700a700a502c500a402c4042900a2042800a1,0x42b00b600b500b400b300b200b100b100b000af0057005700560056040900ad,0xc10436043504350434043404330432043204310430042f042e042e042d042c,0x43700c800c800c700c700c600c600c500c500c400c400c300c300c200c200c1,0xd1043f043f043e043e043d043c043c043c043b043b043a0439043904380438,0x44204410441044104400440044000d500d500d500d400d300d300d200d200d1,0x44500df00df00de00dd00dd00dc00dc00dc0444044404440443044304430442,0xe800e8044c044b044a044a0449044904490448044704470446044604460445,0x4530453045204520451045104500450044f044e044e044d044d00e900e900e8,0x3d5045703d703d7026f026f0009000a000b000b045600f500f4045504550454,0x45e045d045c045b03d103d1026c045a00000000000103d2045903d303d40458,0x46c046b046a04690468046704660465046404640463046204610460045f045f,0x479047804770476047604750475047404730472047104700470046f046e046d,0x481048104810480047f047f047e047e047e047d047d047d047c047b047a047a,0x485048504850484048304830483048304830482048204820482048204820481,0x48d048c048c048b048b048a0489048804880487048704870487048604860486,0x49904980497049604950494049404930492049104900490048f048e048e048d,0x4a404a304a204a104a104a0049f049e049e049d049d049c049c049b049a0499,0x4af04af04ae04ad04ad04ac04ab04ab04aa04a904a904a804a804a704a604a5,0x4ba04ba04b904b804b704b604b604b6021104b504b404b304b204b104b104b0,0x4c904c804c704c604c504c404c304c304c204c104c004bf04be04bd04bc04bb,0x4d604d504d404d304d204d104d004cf04ce04cd04cc04cc04cb04cb04ca04ca,0x4e004df04de04dd04dc04dc04db04da04da04d904d804d7038d01f1038e04d6,0x18e018e018e018e018e018e018e018f018f04e204e204e204e104e004e004e0,0x4e404e404e404e404e404e304e304e304e304e304e304e304e304e304e3018e,0x4ed04ec04eb04eb04ea04e904e904e804e804e704e704e604e604e604e504e4,0x4fa04f904f804f704f604f504f404f304f204f104f104f004f004ef04ee04ed,0x50705060505050505040504050305020501050004ff04fe04fd04fd04fc04fb,0x1b901b801b701b701b601b601b601b501b4050b01b3050a0509050905080508,0x50e050e050d050d050c035f035f035e01be01be01bd01bc01bc01bb035d035d,0x51a05190518051805170517051605160515051505140513051205110510050f,0x5240524052305220522052105210520051f051f051e051e051d051c051b051b,0x52b01e601e601e6052a052a0529052905290528052705260526052605250525,0x5300530052f052f052e052e052e052d052d052d052d052c052c052c052b052b,0x34904d905340534053405330533053305320532053205320532053105300530,0x53f053e053d053d053c053c053b053a05390538053805370537053605350535,0x54b054a0549054805470546054505450544054405430542054105400540053f,0x556055605550555033204b8055405530552055105500550054f054e054d054c,0x56305620562056105600560055f055e055d055c055b055a0559055805580557,0x57105710570056f056e056d056c056c056b056a056905680567056605650564,0x57a057a05790578057805770577057605750575057405740573057305720572,0x24002400580057f057f057f057f057e057d057d057d057c057b057b057b057b,0x586058505850585058405840584058305830582058205820581024102410240,0x58f058f058e058d058d058c058b058b058a058a058905880588058805870587,0x599059905980598059705960595059505940594059305920592059105910590,0x5a405a305a205a205a105a0059f059e059e059d059d059c059b059b059a059a,0x102010201040104010505ac05ab045c05aa05a905a805a705a605a605a505a4]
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

def localPhase3 : Phase := ⟨219,74,304,16⟩
def refs3 : Array ℕ := #[0x5b305b205b100f803d800fa00fa05b000fc00fc05af00fe0100010005ae05ad,0x3e303e203e103e105bb05ba05b905b802fb02fc05b700f205b605b505b405b3,0x5c405c405c405c305c305c205c105c105c005bf05be05be05bd05bd05bc03e4,0x5c705c705c705c705c705c705c605c605c603f103f003f003f003ef03ef05c5,0x3f303f303f303f303f203f203f203f203f203f203f203f203f203f203f203f2,0x5ce05cd05cd05cd05cc05cc05cc05cb05ca05ca05ca05c905c905c905c803f3,0x401040003ff03ff03fe03fe03fd03fc03fb03fa03fa03f903f803f803f703f7,0x5d805d802a305d705d605d505d405d302a805d205d105d105d005d005cf028a,0x40904080408040704060406029a029b029b029c040504050404029f029f05d9,0x5f005e005e005d005c005c005b005a005a0059005800580057005700570056,0x5db05da05da0068006700660065006500640064006300620062006100600060,0x40b040a040a05e505e405e305e305e205e105e105e005e005df05de05dd05dc,0x810080008004140413041304130412041104100410040f040e040e040d040c,0x85008500850085008500840084008400840084008300830083041500810081,0x5e905e905e805e805e805e805e705e705e705e705e705e705e6008600860085,0x4210420041f041f041e041d041c041c041c041b041b041a041a041a05ea05e9,0x427009f009f042602c302c3009b009b04250099042400970423042304220422,0x5eb00ab00aa042a00a902c600a700a700a502c500a402c4042900a2042800a1,0x42b05f505f405f305f205f105f005f005ef05ee05ed05ed00550055005405ec,0x5f60436043504350434043404330432043204310430042f042e042e042d042c,0x43705fd05fd05fc05fc05fb05fb05fa05fa05f905f905f805f805f705f705f6,0x602060106010600060005ff05fe043c043c043b043b043a0439043904380438,0x607044104410441044004400440060606060606060506040604060306030602,0x44504450445060c060b060b060a060a060a0609060906090608060806080607,0x61406140613061206110611061006100610060f060e060e060d044604460445,0x61b061b061a061a0619061906180618061706160616044d044d061506150614,0x5026e00070007062306230622062106200620061f000d061e061d061d061c,0x62c062b03d0062a06290629062806270626062606250002026d000300040624,0x63a06390638063706360635063406330632063206310630062f062e062d062d,0x647064606450644064406430643064206410640063f063e063e063d063c063b,0x64f064f064f064e064d064d064c064c064c064b064b064b064a064a06490648,0x65306530653065306520651065106510651065006500650065006500650064f,0x65a065906590658065806580657065606560655065506550655065406540654,0x665066406630662066106600660065f065e065e065d065d065c065b065b065a,0x66f066f066e066d066d066c066b066a066a0669066906680668066706660665,0x67a067a06790678067806770676067606750674067406730673067206710670,0x6830683068206810680020f020f020f0210067f067e067e067d067c067c067b,0x6910690068f068e068d068d068c068c068b068a068906880687068606850684,0x69d069c069b01f4069a06990698069706960696069506950694069406930692,0x6a806a706a606a606a506a506a406a306a306a206a1038c06a0069f069e069d,0x6aa06aa06aa06aa06aa04e304e306a906a906a906a906a901900191019106a8,0x6ac06ac06ac06ac06ac06ab06ab06ab06ab06aa06aa06aa06aa06aa06aa06aa,0x6b506b406b306b306b206b106b106b006b006af06af06ae06ae06ae06ad06ac,0x6c206c106c006bf06be06bd06bc06bb06ba06b906b906b806b806b706b606b5,0x50705060505050505040504050305020501050004ff04ff06c506c506c406c3,0x6c906c806c706c706c601b601b601b501b4050b01b3050a0509050905080508,0x6d406d306d206d206d106d006d006cf06ce06ce06cd06cc06cc06cb06ca06ca,0x6df06df06de06de06dd06dd06dc06db06da06da06d906d906d806d706d606d5,0x6eb06ea06e906e806e806e706e706e606e506e506e406e306e206e106e006e0,0x6f406f306f306f306f206f206f106f006f006ef06ee06ed06ed06ed06ec06ec,0x6fb06fa06f906f906f806f806f806f706f706f706f706f606f606f506f406f4,0x348034807000700070006ff06ff06fe06fd06fd06fd06fd06fd06fc06fb06fb,0x709070807070707070607060705070507040703070307020702034707010701,0x71407140713071207110710070f070f070e070e070d070c070b070a070a0709,0x160016001610161071f071f071e071d071c071b071a07190718071707160715,0x72c072b072b072a072907290728072707260725072407230722072107210720,0x73907390738073807370736073507340733073207310730072f072e072d072d,0x7420742074107400740073f073f073f073e073e073d073c073b073b073a073a,0x74b074a07490748074807480748074707460746074607450744074307430743,0x752075107510750074f074f074f074e074e074d074d074d074c074c074c074b,0x75b075b075a0759075907580757075707560756075507540754075407530753,0x765076507640764076307620761076107600760075f075e075e075d075d075c,0x76f076e076d076d076c05a1076b076a076a0769076907680767076707660766,0x5ad05ad0779077907780777077601070775077407730772077107710770076f]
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

def localPhase4 : Phase := ⟨219,37,320,32⟩
def refs4 : Array ℕ := #[0x5b305b205b105b1077e077d077d077c077b077b077a00fe0100010005ae05ad,0x78307830782078207810780078005b805b802fc05b700f205b605b605b4077f,0x7890789078907880788078705c205c2078605c0078505be0784078405bc05bc,0x78e078e078e078e078e078e078d078d078d078d078c078c078b078a078a078a,0x7900790079007900790078f078f078f078f078f078f078f078f078f078f078f,0x797079607960796079507950795079407930793079307920792079207910790,0x7a307a307a207a207a107a0079f079e079d079d079c079b079a079a07990798,0x48004800470047004600450045004400430043004200410040003f003e003e,0x40904080408040704060406029a07a807a807a7040507a607a507a407a40049,0x5f005e005e005d005c005c005b005a005a0059005800580057005700560056,0x6a006900690068006700660065006500640064006300620062006100600060,0x76007600750074007300720072007100700070006f006f006e006d006c006b,0x7aa07aa07a9007f007f007e007e007d007c007c007b007a007a007900780077,0x7af05e605e605e607ae07ae07ae07ae07ad07ad07ad07ad07ac07ac07ab07aa,0x7b107b107b007b007b007b0079207920792079207920792079107af07af07af,0x7ba07b907b807b807b707b607b507b507b507b407b407b307b307b307b207b2,0x7c607c507c407c307c207c207c107c007bf07be07bd07bd07bc07bc07bb07bb,0x7d207d107d007cf07cf07ce07cd07cc07cb07ca07ca07c907c807c807c707c7,0x7de07de07dd07dc07db07da07d907d907d807d707d607d607d507d507d407d3,0x7e907e807e707e707e607e607e507e407e407e307e207e207e107e107e007df,0x7f107f007f007ef07ef07ee07ee07ed07ed07ec07ec07eb07eb07ea07ea07e9,0x7f907f807f807f707f707f607f607f507f507f407f407f307f207f207f107f1,0x801080007ff07ff07fe07fe07fe07fd07fd07fd07fc07fb07fb07fa07fa07fa,0x807080708070806080508050804080408040803080308030802080208020801,0x80f080f080e080e080d080c080b080b080b080a080a08090808080808080807,0x81708170816081608150815081408140813081208120811081108100810080f,0x82308220821082108200820081f081e081d081d081c081c081b081a08190818,0x830082f082e082d082c082c082b082a08290829082808270826082508240824,0x83e083d083c083b083a08390838083708360836083508340833083208310831,0x84b084a0849084808480847084708460845084408430842084208410840083f,0x85208520852085108510851085008500850084f084f084e084d084d084c084c,0x857085708560855085508550855085408540853085308530853085308530852,0x85d085c085b085b085a085a085a085908590859085808580858085808570857,0x8680867086608650864086408630862086108610860085f085f085e085e085d,0x87308730872087108710870086f086e086e086d086d086c086b086a08690868,0x87e087e087d087c087c087b087a087a08790878087808770877087608750874,0x88808880887088608860885088508850884088308820882088108800880087f,0x89308920892089108900890088f088f088e088d088c088c088b088b088a0889,0x8a208a108a0089f089e089d089d089c089b089a089908980897089608950894,0x8aa04e808a908a904ea08a808a808a708a708a708a608a508a408a408a308a3,0x8ad08ad08ad08ad08ad08ac08ac08ab08ab08ab08ab08ab06ae06ae06ae08aa,0x8af08af08af08af08af08ae08ae08ae08ae08ae08ae08ad08ad08ad08ad08ad,0x8b808b708b608b608b508b408b408b308b308b208b208b108b108b108b008af,0x6c306c106c106bf06bf06bd06bd06bb06bb06b906b908bb08bb08ba08b908b8,0x1af01ae01ad01ac01ab050408bf05020502050008be04ff08bd06c508bc06c3,0x8c608c508c408c408c308c308c308c208c108c108c001b201b101b101b001b0,0x8d108d108d008d008cf08ce08ce08cd08cc08cb08ca08c908c908c808c708c7,0x8dd08dc08db08db08da08d908d808d808d708d708d608d508d408d308d308d2,0x8e708e608e508e508e408e308e308e208e208e208e108e108e008df08de08de,0x8f108f008ef08ef08ee08ed08ed08ec08ec08ec08eb08ea08ea08e908e808e7,0x8f708f708f608f608f608f608f508f408f408f308f308f308f208f208f208f1,0x8fd08fc08fb08fb08fb08fa08fa08fa08f908f908f908f808f808f708f708f7,0x906090509040904090309020901090109000900090008ff08ff08fe08fe08fe,0x912091209110910090f090e090d090d090c090b090a09090908090709070906,0x91f091e091d091d091c091c091b091a09190918091709170916091509140913,0x92e092d092c092b092a09290928092709270926092509240923092209210920,0x9390938093709370936093609350935093409330932093109300930092f092f,0x9430943094109420941093f0940093f093e093e093d093c093b093b093a093a,0x94b094a09490949094909480948094809470947094709460945094409440944,0x9520951095009500950094f094f094f094e094e094e094d094d094d094c094b,0x95b095a095a0959095809580957095609560956095509550955095409540953,0x9650964096309630962096109600960095f095e095e095d095d095c095c095c,0x970096f096e096e096d096d096c096b096b096a096a09690968096709660966,0x5ad05ad07790779097909780977097709760975097509740973097209710970]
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

def localPhase5 : Phase := ⟨219,37,352,32⟩
def refs5 : Array ℕ := #[0x9850984098309830982098109810980097f097f097e097d097c097c097b097a,0x991099109900990098f098e098e098d098d098c098b098a0989098809870986,0x99b099b099b099a099a09990998099809970996099509940993099309920992,0x9a009a009a009a009a009a0099f099f099f099f099e099e07b1099d099d099c,0x9a209a209a209a209a209a109a109a109a109a109a109a109a109a109a109a1,0x7970796079607960795079507950794079307930793079207920792079109a2,0x9ad09ad09ac09ac09ab09aa09a909a809a709a709a609a509a409a409a30798,0x9b809b809b709b709b609b509b509b409b309b309b209b109b009af09ae09ae,0x40904080408040704060406029a07a807a807a7040507a607a507a407a409b9,0x5f005e005e005d005c005c005b005a005a0059005800580057005700560056,0x6a006900690068006700660065006500640064006300620062006100600060,0x9ba007600750074007300720072007100700070006f006f006e006d006c006b,0x9c509c509c409c309c309c209c209c109c009c009bf09be09be09bd09bc09bb,0x7af07af07af07af05c805c805c805c809c809c809c809c809c709c709c609c5,0x78b07b107b007b007b007b0079207920792079207920792079107af07af07af,0x99509cb0997099709980999099a099a099a099b099b09ca09ca09ca09c909c9,0x9d609d509d409d309d209d2098f09d109d009cf09ce09ce09cd09cd09cc09cc,0x97e09e0097f09df09df09de09dd09dc09db09da09da09d909d809d809d709d7,0x9e909e909e809e709e609e509e409e409e309e2097a097a097b097b09e1097d,0x9f509f409f309f309f209f109f009ef09ef09ee09ed09ed09ec09ec09eb09ea,0x9fd09fc09fc09fb09fb09fa09fa09f909f909f809f809f709f709f609f609f5,0xa050a040a040a030a030a020a020a010a010a000a0009ff09fe09fe09fd09fd,0xa0d0a0d0a0c0a0c0a0b0a0b0a0b0a0a0a0a0a0a0a090a080a080a070a070a06,0xa110a110a110a10095309530954095409540a0f0a0f0a0f0a0e0a0e0a0e0a0d,0xa1a0a190a180a180a170a160a150a150a150a140a140a130a120a120a120a11,0xa230a230a220a210a200a200a1f0a1f0a1e0a1d0a1d0a1c0a1c0a1b0a1b0a1a,0xa300a2f0a2e0a2e0a2d0a2c0a2b0a2a0a290a290a280a280a270a260a250a24,0xa3d0a3c0a3b0a3a0a390a390a380a370a360a360a350a340a330a320a310a31,0xa4b0a4a0a490a480a470a460a450a440a430a430a420a410a400a3f0a3e0a3e,0xa580a570a560a550a550a540a540a530a520a510a500a4f0a4f0a4e0a4d0a4c,0xa5f0a5f0a5f0a5e0a5e0a5e0a5d0a5c0a5c0a5b0a5b0a5b0a5a0a5a0a590a59,0xa640a640a630a630a630a630a630a620a620a610a610a600a600a600a600a5f,0xa6b0a6a0a690a6908f70a680a680a670a670a670a660a660a660a660a650a64,0xa760a750a740a730a720a720a710a700a6f0a6e0a6d0a6d0a6d0a6c0a6c0a6b,0xa810a810a800a7f0a7f0a7e0a7d0a7c0a7c0a7b0a7b0a7a0a790a780a770a76,0xa8c0a8c0a8b0a8a0a8a0a890a880a880a870a860a860a850a850a840a830a82,0xa960a960a950a940a940a930a930a930a920a910a900a900a8f0a8e0a8e0a8d,0xaa20aa10aa10aa00a9f0a9f0a9e0a9e0a9d0a9c0a9b0a9a0a990a990a980a97,0xab10ab00aaf0aae0aad0aac0aac0aab0aaa0aa90aa80aa70aa60aa50aa40aa3,0xab908b30ab80ab808b50ab70ab70ab60ab60ab60ab50ab40ab30ab30ab20ab2,0x8ae08ae08ae08ae08ae08ae08ae08af08af08af08af08af08b108b108b10ab9,0x8af08af08af08af08af08ae08ae08ae08ae08ae08ae08ae08ae08ae08ae08ae,0x6b506b406b306b306b208b408b408b308b308b208b208b108b108b108b008af,0x1a10abb0abb0aba0aba04f504f504f304f304f104f106b806b806b706b606b5,0xac90ac80ac70ac60ac50ac40ac30ac20ac20ac10ac00abf0abe0abd0abc01a1,0xad00a910a920a920a930a930a930acf0ace0ace0acd0acc0acb0acb0aca0aca,0xadb0adb0ada0ada0ad90ad80ad80ad70ad60ad50ad40ad30ad30ad20ad10ad1,0xae70ae60ae50ae50ae40ae30ae20ae20ae10ae10ae00adf0ade0add0add0adc,0xaf10af00aef0aef0aee0aed0aed0aec0aec0aec0aeb0aeb0aea0ae90ae80ae8,0xafb0afa0af90af90af80af70af70af60af60af60af50af40af40af30af20af1,0x85a085a0b000b000b000aff0afe0afe0afe0afd0afd0afd0afc0afc0afc0afb,0xb050b050b040b040b040b030b030b030b020b010b010b010b01085a085a085a,0xb0b0a500a520a520b0a0b0a0b090b090b080b080b080b070b070b060b060b06,0xb110b110b100b0f0b0e0a450a470a470a490a490a4b0a4c0b0d0b0c0b0c0b0b,0xa350a350a360a360b160b160b150b140b130a3b0a3d0a3d0a3e0b120a3f0a40,0xb200b1f0b1e0b1d0b1c0b1c0b1b0b1a0b1a0b190b180a300a310b170a320a33,0xb2c0b2b0b2a0b2a0b290b290b280b280b270b260b250b240b230b220b210b21,0xb370b360b340b350b340b320b330b320b310b310b300b300b2f0b2f0b2e0b2d,0xb3e0b3d0b3c0b3c0b3c0b3b0b3b0b3b0b3a0b3a0b3a0b390b380b380b380b38,0xb440b430b420b420b420b410b410b410b400b400b400b3f0b3f0b3f0b3e0b3e,0xb4b0b4a0b4a0b490b480b480b470b460b460b460b450b450b45080408040805,0xb550b550b540b540b530b520b510b510b500b4f0b4f0b4e0b4e0b4d0b4d0b4c,0xb600b5f0b5e0b5e0b5d0b5d0b5c0b5b0b5b0b5a0b5a0b590b580b570b560b56,0x97a097a0b6b0b6b0b6a0b690b680b670b660b650b650b640b630b620b610b60]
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

def localPhase6 : Phase := ⟨256,37,320,32⟩
def refs6 : Array ℕ := #[0x77f05b20b6e05b10b6d077d077d0b6c077b077b077a00fe00ff010005ae05ad,0xb7407830b730b7307810b7207800b7105b80b7005b705b705b605b60b6f077f,0x789078907890b7607880787078705c20786078607850785078407840b7505bc,0xb770b770b770b770b770b77078d078d078d078d078c078b078b078a078a078a,0x3f203f203f203f203f207900790079007900790079007900790079007900790,0x5cd05cd05cd079705cc05cc05cb05cb05c905c905c905c90793079307af03f3,0x401040003ff03ff03fe03fe03fc03fc03fa03fa03fa03f803f803f803f703f7,0x294029402930293029202910290028f028e028d028c028c028b028b028a028a,0x40904080408040704060406029a029b029b029c040504050404029f029f0295,0x29d029c029c029b029a029a005b005a005a0059005800580057005700560056,0x2a902a802a702a602a602a502a402a402a302a202a102a002a0029f029e029e,0x2b402b302b302b202b102b002af02af02ae02ad02ac02ac02ab02ab02aa02a9,0xb7807ab07ab02bc02bb02bb02bb007f02ba02ba02b902b802b702b702b602b5,0x7910b790b790b790b790b7905e605e605e605e607ae07ae07ae07ae0b780b78,0x7b107b107b007b0099f099f0b7a0b7a0b7a0b7a0b7a0b7a09a209a209a20791,0x7ba07b907b807b807b607b607b507b50b7b07b407b407b3099d099d07b107b1,0x7c607c507c407c30b7c07c207c107c007bf07bf07bd07bd07bc07bc07bb07bb,0x7d207d107d007cf07cf0b7f07cd07cd07cb0b7e07ca0b7d07c807c807c707c7,0x7de07de0b8207dc07db0b8107d90b8007d807d707d607d607d507d507d407d3,0xb8a0b890b880b880b870b8707e50b860b860b8507e207e20b840b8407e00b83,0xb920b910b910b900b900b8f0b8f0b8e0b8e0b8d0b8d0b8c0b8c0b8b0b8b0b8a,0xb990b980b970b970b970b960b960b960b950b940b940b940b930b930b920b92,0xb9e0b9d0b9d0b9d0b9c0b9c08000800080007ff07ff0b9b0b9a0b9a0b9a0b99,0xba20ba20ba20ba20ba10ba10ba10ba10ba00b9f0b9f0b440b440b440b9e0b9e,0xbab0bab0baa0ba90ba80ba80ba70ba70ba70ba60ba60ba50ba40ba40ba40ba3,0xbb40bb40bb30bb30bb20bb20bb10bb10bb00baf0baf0bae0bad0bac0bac0bab,0xbba082208210bb9082008200bb8081e0bb70bb7081c081c0bb6081908190bb5,0x830082f082e082d082c082c082b082a08290829082808270826082508240824,0x83e083d083c083b083a08390838083708360836083508340833083208310831,0x84b084a0849084808480847084708460845084408430842084208410840083f,0xbbf0bbf0bbf0bbe0bbe0bbe0bbd0bbd0bbd084f0bbc0bbb084d084d084c084c,0x859085908580bc30bc30bc20bc20bc20bc20bc10bc10bc00bc00bc00bc00bbf,0xbc80bc70bc60bc60bc6085c085c0bc50bc50bc50bc50bc40bc40bc408590859,0xbd30bd20bd10bd00bcf0bcf0bce0bcd0bcc0bcc0bcb0bca0bca0bc90bc90bc9,0xbde0bdd0bdc0bdb0bdb0bda0bda0bd90bd80bd70bd70bd60bd60bd50bd40bd3,0x87e087e087d087c087c0be60be50be50be40be30be30be20be10be00bdf0bdf,0x888088808870be708860885088508850884088308820882088108800880087f,0xbf00bef0bef0bee0bed0bed0bec0bec088e0beb0bea088c0be9088b088a0be8,0xbfa0bf90bf90bf80bf80bf70bf70bf60bf5089b0bf408990bf308970bf20bf1,0xc000bff04e804e804e904ea04ea04eb0bfe0bfe0bfd0bfc0bfb0bfb0bfa0bfa,0x8ad08ad08ad08ad08ad08ac08ac08ab08ab08ab08ab08ab06ad06ae06ae0c00,0x8af08af08af08af08af08ae08ae08ae08ae08ae08ae08ad08ad08ad08ad08ad,0x8b808b808b608b608b508b408b408b308b308b208b208b108b108b108b008af,0x6c30c0606c10c0506bf0c040c040c030c030c020c020c010c0108ba08ba08b8,0x35a035901ad01ad01ab0c0a08bf0c0905020c0808be08be08bd08bd08bc0c07,0x8c608c508c408c408c308c308c308c208c108c108c001b2035c01b1035b01b0,0xc100c100c0f0c0f0c0e0c0d0c0d0c0c08cb08cb08ca08c908c908c80c0b0c0b,0xc1c0c1b0c1a0c1a0c190c190c180c180c170c170c160c150c140c130c120c11,0xc240c240c230c230c230c220c220c210c200c200c1f0c1f0c1e0c1e0c1d0c1d,0x8f30c2a0c2a0c2a0c290c290c280c2808ee08ee0c270c260c260c260c250c25,0xc2f0c2f0c2e0c2e0c2e0c2e0c2d0c2c0c2c0c2c0c2b0c2b0c2b08f408f408f4,0xc370c360c350c340c340c330c330c330c320c320c310c300c300c2f0c2f0c2f,0x9060c3e090409040c3d0c3c0c3b0c3b0c3a0c3a0c3a0c390c390c380c380c38,0x912091209110910090f090e090d090d090c090b090a09090908090709070906,0x91f091e091d091d091c091c091b091a09190918091709170916091509140913,0x92e092c092c092b092a09290c3f092709270926092509240923092109210920,0x9380c460c450c450c440c4409350c430c42093209320c41093009300c400c40,0xc4d0c4d0c4c0c4c0c4c0c4b0c4b0c4b0c4a0c4a0c49073d0c480c480c470c47,0x74b074b0c520c520c520c520c510c510c500c500c4f0c4f0c4e074407440744,0xa0e0751075107510c530c53095109510951095009500950094f094f094f074c,0xc59075b075a0759075907590c580c580c570c570c560c560c550c550c540c54,0xc610765076407640c600c600c5f0c5f0c5e0c5e0c5d0c5c0c5c0c5b0c5a0c5a,0x76f076e076d076d0c68076c0c670c660c660c650c650c640c630c630c620c62,0x5ad05ad077907790778097809770c6b0c6a097509750c69097209720971076f]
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

def localPhase7 : Phase := ⟨256,37,352,32⟩
def refs7 : Array ℕ := #[0x986098409db098309dd0981098109df097f097f097e097d09e1097c097b097a,0x9ce099109d009d0098f09d2098e09d3098d0c6c098b098b0989098809d80986,0x99b099b099b0c6d099a09990999099809970997099509950993099309cd0992,0xb7a0b7a0b7a0b7a0b7a0b7a099f099f099f099f099e07b107b1099d099d099c,0x791079107910791079109a209a209a209a209a209a209a209a209a209a209a2,0x5cd05cd05cd079705cc05cc05cb05cb05c905c905c905c90793079307af07af,0xc750c740c730c730c720c720c710c710c700c700c700c6f0c6f0c6f0c6e03f7,0x5d805d805d705d705d605d505d405d302a805d205d105d105d005d00c760c76,0x40904080408040704060406029a029b029b029c040504050404029f029f05d9,0x29d029c029c029b029a029a005b005a005a0059005800580057005700560056,0x2a902a802a702a602a602a502a402a402a302a202a102a002a0029f029e029e,0x3fb02b302b302b202b102b002af02af02ae02ad02ac02ac02ab02ab02aa02a9,0x5ca09c609c605cc0c7b0c7b0c7b09c305ce05ce0c7a0c790c780c7803f90c77,0x7910791079107910791079107af07af07af07af05c805c805c805c805ca05ca,0x78b07b107b007b0099f099f0b7a0b7a0b7a0b7a0b7a0b7a09a209a209a20791,0x99509cb0997099709990999099a099a0c6d099b099b09ca099c099c078b078b,0x9d609d509d409d3098e09d2098f09d109d009d009ce09ce09cd09cd09cc09cc,0x97e09e0097f09df09df098109dd09dd09db098409da098609d809d809d709d7,0x9e909e909e709e709e60c7d09e40c7c09e309e2097a097a097b097b09e1097d,0xc860c850c840c840c830c8209f00c810c810c8009ed09ed0c7f0c7f09eb0c7e,0xc8e0c8d0c8d0c8c0c8c0c8b0c8b0c8a0c8a0c890c890c880c880c870c870c86,0xc950c940c930c930c930c920c920c920c910c900c900c900c8f0c8f0c8e0c8e,0xc9a0c990c990c990c980c980a0d0a0d0a0d0a0c0a0c0c970c960c960c960c95,0xc9f0c9f0c9f0c9f0c9e0c9e0c9e0c9e0c9d0c9c0c9c0952095209520c9b0c9a,0xca90ca80ca70ca60ca50ca50ca40ca40ca40ca30ca30ca20ca10ca10ca10ca0,0xcb30cb30cb20cb10cb00cb00caf0caf0cae0cad0cad0cac0cab0caa0caa0ca9,0xcb70a2f0a2e0cb60a2d0a2c0b1c0a2a0b1e0b1e0a280a280cb50a250a250cb4,0xa3d0a3c0a3b0a3a0a390a390a380a370a360a360a350a340a330a320a310a31,0xa4b0a4a0a490a480a470a460a450a440a430a430a420a410a400a3f0a3e0a3e,0xa580a570a560a550a550a540a540a530a520a510a500a4f0a4f0a4e0a4d0a4c,0xcbc0cbc0cbc0cbb0cbb0cbb0cba0cb90cb90a5b0cb80cb80a5a0a5a0a590a59,0xcc00cc00cbf0cbf0cbf0a640a640a640a640cbe0cbe0cbd0cbd0cbd0cbd0cbc,0xcc60cc50cc40cc40cc40cc30cc30cc20cc20cc20cc20cc10cc10cc10a670cc0,0xcd20cd10cd00ccf0cce0cce0ccd0ccc0ccb0cca0cc90cc80cc80cc70cc70cc7,0xcdd0cdc0cdb0cda0cda0cd90cd90cd80cd70cd60cd60cd50cd50cd40cd30cd2,0xa8c0a8c0a8b0a8a0a8a0ce50ce40ce40ce30ce20ce20ce10ce00cdf0cde0cde,0xa960a960a950ce60a940a930a930a930a920a910a900a900a8f0a8e0a8e0a8d,0xcee0ced0ced0cec0ceb0ceb0cea0cea0a9d0ce90ce80a9a0ce70a990a980acc,0xcf80cf70cf70cf60cf60cf50cf50cf40cf30aaa0cf20aa80cf10aa60cf00cef,0x8b108b208b308b308b408b508b508b60cfc0cfc0cfb0cfa0cf90cf90cf80cf8,0x8ae08ae08ae08ae08ae08ae08ae08af08af08af08af08af08b008b108b108b1,0x8af08af08af08af08af08ae08ae08ae08ae08ae08ae08ae08ae08ae08ae08ae,0x6b506b506b306b306b208b408b408b308b308b208b208b108b108b108b008af,0x1a10cf30abb0d010aba0d000d000cff0cff0cfe0cfe0cfd0cfd06b706b706b5,0xd050d040ac70ac70ac50d030ac30cec0ac20d020ac00ac00abe0abe0abc0355,0xad00a910a920a920a930a930a930acf0ace0ace0acd0acc0a980acb0ce70aca,0xd0b0d0b0d0a0d0a0d090d080d080d070ad50ad50ad40ad30ad30ad20d060d06,0xd170d160d150d150d140d140d130d130d120d120d110d100d0f0d0e0d0d0d0c,0xd1f0d1f0d1e0d1e0d1e0d1d0d1d0d1c0d1b0d1b0d1a0d1a0d190d190d180d18,0xafd0d250d250d250d240d240d230d230af80af80d220d210d210d210d200d20,0xd280d280d270d270d270cc00d260d260d260d260aff0aff0aff0afe0afe0afe,0xd2f0d2f0d2e0d2d0d2d0d2c0d2c0d2c0d2b0d2a0d290d290d290d280d280d28,0xb0b0a510a520a520a540a540a550a550d320d320d320d310d310d300d300d30,0xb110b110b100b0f0b0e0a450a470a470a490a490a4b0a4c0b0d0b0c0b0c0b0b,0xa350a350a360a360b160b160b150b140b130a3b0a3d0a3d0a3e0b120a3f0a40,0xb200b1e0b1e0b1d0b1c0b1c0a2c0b1a0b1a0b190b180a300a310a320a320a33,0xb2b0d370d360d360d350d350b280cb00d340b250b250d330b230b220cb50cb5,0xd400d3f0d3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3b0d3b0d3a0d3a0d390d38,0xb400d460d450d450d450d450d440d440d430d430d420d420d410d410d410d41,0x8020c990c990c990c9a0c9a0b430b430b430b420b420b420b410b410b410b41,0xd4e0d4e0d4d0d4c0d4c0d4c0d4b0d4b0d4a0d4a0d490d490d480d480d470d47,0xd580d580d570d570d560d560d550d550d540d540d530d520d520d510d500d4f,0xd630d620d610d610d600d5f0d5e0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d59,0x97a097a0b6b0b6b0d640b690b6809e609e70b650b650c7e0b620b620b610d63]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((320:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((272:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((288:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((272:ℝ)*(Real.pi/1024)) ((288:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((256:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hR2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((304:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((304:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((304:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((320:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : φ ≤ ((256:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((352:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((320:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((352:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((320:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR0.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
