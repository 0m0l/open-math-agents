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
  | 0 => #[0x3f1c00,0x401c00,0xe000e401c01,0x270026411c02,0x2e002e411c03,0x3e003d421c04,0x450044421c05,0x520050431c06,0x590057431c07,0x650062441c08,0x70006d451c09,0x770073451c0a,0x7a0077461c0a,0x82007d461d0b,0x8c0087471d0c,0x93008d471d0d,0x960090481d0d,0x9d0096481d0e,0xa6009e491d0f,0xb000a74a1d10,0xb900af4b1d11,0xc000b54b1d12,0xc900bc4c1d13,0xd200c44d1d14,0xdb00cb4e1d15,0xe200d04e1d16,0xe400d24f1d16,0xeb00d74f1d17,0xed00d9501d17,0xf400de501d18,0xf600e0511d18,0xfd00e5511d19,0x10600eb521d1a,0x10f00f1531d1b,0x11600f6531d1c,0x11800f7541d1c,0x11f00fb541d1d,0x1270101551d1e,0x12f0105551d1f,0x1300108551e1f,0x12f0106541e1f,0x12d0105531e1f,0x1260101531e1e,0x1240100521e1e,0x11d00fb521e1d,0x11b00fa511e1d,0x11200f4501e1c,0x11100f24f1e1c,0x10900ed4f1e1b,0x10800ec4e1e1b,0x10000e74e1e1a,0xfe00e54d1e1a,0xf700e04d1e19,0xf500de4c1e19,0xee00d94c1e18,0xec00d74b1e18,0xe500d24b1e17,0xe300d04a1e17,0xdb00ca4a1e16,0xd200c3491e15,0xc900bb481e14,0xc100b5481e13,0xbf00b3471e13,0xb800ad471e12]
  | 1 => #[0xb500aa461e12,0xae00a4461e11,0xa4009b451e10,0x9c0095451e0f,0x92008b441e0e,0x8a0085441e0d,0x80007b431e0c,0x780074431e0b,0x6c0069421e0a,0x650062421e09,0x5d005a421e08,0x580056411e08,0x50004e411e07,0x470046411e06,0x380037401e05,0x2e002d401e04,0x240024401e03,0x1a0019401e02,0xe000e401e01,0x401e00,0x3f1e00,0x3f1e01,0x3f1e02,0x600053f1e03,0x1d001c3f1e04,0x2a00293f1e05,0x3600353f1e06,0x41003f3f1e07,0x4a00483f1d08,0x5300513f1d09,0x630060401d0a,0x6c0068401d0b,0x74006f401d0c,0x7c0077401d0d,0x880081411d0e,0x900088411d0f,0x98008f411d10,0x9b0092421d10,0xa20099421d11,0xaa009f421d12,0xad00a2431d12,0xb400a8431d13,0xbc00ae431d14,0xbe00b1441d14,0xc600b7441d15,0xd000bf451d16,0xd700c5451d17,0xd900c7461d17,0xe100cc461d18,0xe300ce471d18,0xea00d4471d19,0xec00d6481d19,0xf400db481d1a,0xf600dd491d1a,0xfd00e2491d1b,0xff00e34a1d1b,0x10700e94a1d1c,0x10800ea4b1d1c,0x11000ef4b1d1d,0x11200f04c1d1d,0x11300f24d1d1d,0x11b00f64d1d1e,0x11c00f84e1d1e,0x11b00f54e1c1e]
  | 2 => #[0x11c00f64f1c1e,0x12400fb4f1c1f,0x12500fc501c1f,0x12700fd511c1f,0x12800fe521c1f,0x12a0100531c1f,0x12300fc531c1e,0x11c00f8531c1d,0x11a00f5531b1d,0x11300f1531b1c,0x11100ef521b1c,0x10a00eb521b1b,0x10300e7521b1a,0xfb00e1511b19,0xf400dc511b18,0xf200da501b18,0xeb00d6501b17,0xe400d1501b16,0xe200cf4f1b16,0xdb00ca4f1b15,0xd300c34e1b14,0xca00bc4d1b13,0xc300b74d1b12,0xc000b34c1a12,0xb900ae4c1a11,0xb700ab4b1a11,0xb000a64b1a10,0xa7009e4a1a0f,0xa000994a1a0e,0x9e0096491a0e,0x970090491a0d,0x8d0088481a0c,0x84007f471a0b,0x7d0079471a0a,0x73006f461a09,0x680066451a08,0x620060451a07,0x5d005b441a07,0x560055441a06,0x4a0049431905,0x3d003c421904,0x360036421903,0x2e002d411903,0x260026411902,0x200020411901,0x401900,0x3f1900,0x3e1900,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3c1905,0x3b1905,0x3b1906,0x3b1806,0x3a1807,0x3a1808,0x30002391809,0xb000839180a,0x14001038180b,0x2e002938180c,0x3f003938180d,0x43003d37180e]
  | 3 => #[0x51004937180f,0x5d0055371810,0x620058361811,0x6c0060361712,0x76006a361713,0x810073361714,0x8a007b361715,0x940083361716,0x9d008b361717,0xa70092361718,0xb4009d371719,0xb2009a371619,0xba00a037161a,0xc300a737161b,0xc700aa38161b,0xcf00b038161c,0xd200b339161c,0xdb00b839161d,0xde00bb3a161d,0xe600c03a161e,0xe900c33b161e,0xe700bf3b151e,0xea00c23c151e,0xf100c63c151f,0xf400c83d151f,0xf700cb3e151f,0xfa00cd3f151f,0xfd00cf40151f,0xfa00cb40141f,0xfc00cc41141f,0xfe00ce42141f,0xf900cc43141e,0xfa00cd44141e,0xf300c944141d,0xf300c745131d,0xee00c546131c,0xe700c146131b,0xe900c347131b,0xe200bf47131a,0xdb00bb471319,0xdb00b9481219,0xd500b6481218,0xce00b2481217,0xc700ae481216,0xc100aa481215,0xba00a5481214,0xb400a1481213,0xad009d481212,0xac009a481112,0xa60096481111,0x9d008f471110,0x96008a47110f,0x90008547110e,0x8a008147110d,0x87007d46110d,0x80007846110c,0x7a007346110b,0x79007246100b,0x6f006a45100a,0x690064451009,0x5f005b441008,0x590056441007,0x4d004b431006,0x470046431005]
  | 4 => #[0x3b003a421004,0x350034421003,0x340034420f03,0x250025410f02,0x200020410f01,0xd000c400f01,0x400f00,0x3f0f00,0x3e0f00,0x3e0f01,0x3d0f02,0x3c0f03,0x3c0e04,0x3b0e04,0x3b0e05,0x3a0e06,0x390e07,0x390e08,0x380e08,0x380e09,0x370e0a,0x360e0b,0x360d0c,0x350d0c,0x350d0d,0x340d0d,0x340d0e,0x340d0f,0x330d0f,0x330d10,0x320d10,0x20000320d11,0x17000c310d12,0x2b001c310c13,0x17000b300c13,0x320022300c14,0x2200142f0c14,0x3800262f0c15,0x3f002b2e0c16,0x4e00382e0c17,0x4500302d0c17,0x54003c2d0c18,0x4c00342c0c18,0x45002d2c0b18,0x5400392c0b19,0x5a003c2b0b1a,0x5f00402a0b1b,0x6c00492a0b1c,0x6500412a0a1c,0x7100492a0a1d,0x7c00502a0a1e,0x7f004e2a091f,0x8500522b091f,0x8a00562c091f,0x82004d2c081f,0x8800512d081f,0x8c00542e081f,0x8900532f081e,0x81004a2f071e,0x86004d30071e,0x8b005031071e,0x83004d31071d,0x88005032071d,0x85005033071c]
  | 5 => #[0x82005034071b,0x7b004634061b,0x80004935061b,0x78004635061a,0x7e004936061a,0x760046360619,0x7b004a370619,0x740047370618,0x79004a380618,0x6b003d380517,0x710041390517,0x6a003e390516,0x7000423a0516,0x69003f3a0515,0x6800403b0514,0x61003d3b0513,0x6700423c0513,0x5a00353c0412,0x5b00373d0411,0x5400353d0410,0x4d00323d040f,0x5500373e040f,0x4f00343e040e,0x4800313e040d,0x46002c3f030c,0x3f00293f030b,0x3900273f030a,0x3200243f0309,0x38002a400308,0x320027400307,0x2c0024400306,0x260020400305,0x1d0018400204,0x170014400203,0x10000f400202,0x90008400201,0x400200,0x3f0200,0x3f0101,0x3e0102,0x3e0103,0x3e0104,0x3d0105,0x3d0106,0x3c0107,0x3c0007,0x3c0008,0x3b0009,0x3b000a,0x3a000b,0x39000c,0x39000d,0x38000e,0x38000f,0x37000f,0x370010,0x360010,0x360011,0x350011,0x350012,0x340012,0x340013,0x330014,0x330015]
  | 6 => #[0x320015,0x320016,0x310016,0x310017,0x300017,0x2f0018,0x2e0019,0x2d001a,0x2c001b,0x2b001b,0x2b001c,0x2a001c,0x2a001d,0x29001d,0x28001e,0x28001f,0x28011f,0x28021f,0x28021e,0x28031e,0x28031d,0x29031d,0x29031c,0x2a031c,0x2a031b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0516,0x2f0515,0x300514,0x310513,0x320512,0x330611,0x340610,0x34060f,0x35060f,0x35060e,0x36060e,0x36060d,0x37060c,0x38070b,0x38070a,0x39070a,0x390709,0x3a0709,0x3a0708,0x3a0707,0x3b0706,0x3c0705,0x3d0704,0x3d0803,0x3e0802,0x3e0801,0x3f0800,0x400800,0xb000b400801,0x150014400902,0x2a0028410903,0x30002e410904]
  | 7 => #[0x360034410905,0x3d0039410906,0x43003f410907,0x490045420907,0x4f0049420908,0x570050420a09,0x5d0055420a0a,0x630059420a0b,0x69005e420a0c,0x700062420a0d,0x760066420a0e,0x7c006a420a0f,0x82006e420a10,0x81006f410b10,0x880073410b11,0x8e0077410b12,0x94007a410b13,0x910078400b13,0x98007c400b14,0x9f007f400b15,0x9d00803f0c15,0xa400843f0c16,0xaa00883f0c17,0xa700843e0c17,0xad00883e0c18,0xb000883d0c19,0xb400893c0c1a,0xbe00923c0d1b,0xba008f3b0d1b,0xc200933b0d1c,0xbe00903a0d1c,0xba008d390d1c,0xc20091390d1d,0xbe008e380d1d,0xc20090370d1e,0xc60095370e1e,0xc20093360e1e,0xbf0090350e1e,0xc70094350e1f,0xc30091340e1f,0xc0008f330e1f,0xc30094330f1f,0xc00091320f1f,0xbc008e310f1f,0xb8008b300f1f,0xac00832f0f1e,0xaf00882f101e,0xa2007e2e101d,0x9800772e101c,0x9100742e111b,0x87006c2e111a,0x7c00642e1119,0x70005a2e1118,0x6b00572f1117,0x6e005a2f1217,0x6100502f1216,0x5c004b301215,0x4d003f301214,0x47003a311213,0x36002a311212,0x2e0024321211,0xc0005321210,0x26001d331210,0x33130f]
  | 8 => #[0x34130e,0x35130d,0x36130c,0x36130b,0x37130b,0x37130a,0x381309,0x391308,0x391307,0x3a1307,0x3a1406,0x3b1405,0x3c1404,0x3c1403,0x3d1403,0x3d1402,0x3e1401,0x3f1400,0x401400,0x200020411401,0x260026411502,0x300030421502,0x360035421503,0x3c003b421504,0x430042431504,0x490048431505,0x550053441506,0x60005d451507,0x660063451508,0x70006c461509,0x77007246150a,0x7a007547150a,0x81007c47160b,0x8b008448160c,0x91008a48160d,0x9b009249160e,0xa1009749160f,0xa4009a4a160f,0xaa009f4a1610,0xb100a44a1611,0xb900ab4b1612,0xc000b04b1613,0xc700b44b1614,0xca00b84c1714,0xd100bd4c1715,0xd700c24c1716,0xde00c64c1717,0xe500cb4c1718,0xee00d14d1719,0xec00cf4c1719,0xf300d44c171a,0xf500d54d171a,0xfa00d84c171b,0xfb00da4c181b,0x10200df4c181c,0x10900e34c181d,0x10800e14b181d,0x10f00e54b181e,0x10d00e44a181e,0x11400e84a181f,0x11300e649181f,0x11500ea49191f,0x11300e848191f,0x11100e747191f]
  | 9 => #[0x11000e646191f,0x10e00e445191f,0x10c00e344191f,0x10500de44191e,0x10300dd43191e,0x10100db42191e,0x10300de421a1e,0xf900d8411a1d,0xf700d6401a1d,0xf000d1401a1c,0xed00cf3f1a1c,0xe500c93f1a1b,0xe200c63e1a1b,0xda00c13e1a1a,0xce00b83d1a19,0xc600b13d1a18,0xc300ae3c1a18,0xba00a83c1a17,0xbc00aa3c1b17,0xb300a33c1b16,0xb0009f3b1b16,0xa700983b1b15,0x9e00913b1b14,0x9500893b1b13,0x8c00823b1b12,0x88007d3a1b12,0x83007a3b1b11,0x74006c3a1b10,0x6a00633a1b0f,0x6000593a1b0e,0x5c00563b1b0d,0x51004c3b1b0c,0x4500413b1b0b,0x3800343b1b0a,0x2700243b1b09,0x12000d3b1b08,0x2600243c1c08,0x12000d3c1c07,0xa00073c1c06,0x100013d1c05,0x3d1c04,0x3d1c03,0x3e1c02,0x3e1c01,0x3f1d00,0x270027411e02,0x2f002e411e03,0x3e003d421e04,0x450044421e05,0x530051431e06,0x5a0058431e07,0x660063441e08,0x71006e451e09,0x780074451e0a,0x7b0078461e0a,0x82007e461e0b,0x8d0088471e0c,0x94008e471e0d,0x970091481e0d,0x9e0097481e0e,0xa7009f491e0f,0xb100a84a1e10,0xba00b04b1e11,0xc100b64b1e12]
  | 10 => #[0xca00be4c1e13,0xd300c54d1e14,0xdc00cd4e1e15,0xe300d24e1e16,0xe500d44f1e16,0xed00d94f1e17,0xee00db501e17,0xf500e0501e18,0xf700e2511e18,0xfe00e7511e19,0x10700ed521e1a,0x11000f3531e1b,0x11700f8531e1c,0x11900f9541e1c,0x12000fe541e1d,0x1290104551e1e,0x12a0106551f1e,0x132010a551f1f,0x1300109541f1f,0x12f0108531f1f,0x1270103531f1e,0x1260102521f1e,0x11e00fe521f1d,0x11d00fc511f1d,0x11400f6501f1c,0x11200f44f1f1c,0x10b00ef4f1f1b,0x10900ee4e1f1b,0x10100e94e1f1a,0x10000e74d1f1a,0xf800e24d1f19,0xf600e04c1f19,0xef00db4c1f18,0xed00d94b1f18,0xe600d34b1f17,0xe400d24a1f17,0xdc00cc4a1f16,0xd300c4491f15,0xc900bc481f14,0xc200b6481f13,0x4a00483f1e08,0x5400513f1e09,0x640061401e0a,0x6c0068401e0b,0x750070401e0c,0x7d0077401e0d,0x890082411e0e,0x910089411e0f,0x980090411e10,0x9b0093421e10,0xa3009a421e11,0x12100f9531b1e,0xe100cd4f1a16,0xda00c84f1a15,0xd200c24e1a14,0xc900ba4d1a13,0xc200b54d1a12,0x83007e47190b,0x7c007847190a,0x72006f461909,0x680065451908,0x61005f451907,0x5d005b441907,0x560054441906]
  | 11 => #[0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3c1805,0x3b1805,0x39170a,0x10000c38170b,0x2c002738170c,0x3d003738170d,0x41003b37170e,0x4f004737170f,0x5c0053371710,0x600056361711,0x7f0070361614,0x890079361615,0x920081361616,0x9c0088361617,0xa5008f361618,0xc400a738151b,0xcd00ad38151c,0xd000b039151c,0xd800b539151d,0xdb00b83a151d,0xe400bd3a151e,0xe700be3c141e,0xef00c23c141f,0xf200c53d141f,0xf500c73e141f,0xf800c93f141f,0xfa00c841131f,0xfc00c942131f,0xf600c743131e,0xf800c944131e,0xf100c544131d,0xf100c245121d,0xec00c146121c,0xe500bd46121b,0xe700bf47121b,0xe000bb47121a,0xd900b8471219,0xd900b6481119,0xd300b2481118,0xcc00af481117,0xc600ab481116,0xbf00a7481115,0xb900a3481114,0xb1009c481013,0xab0098481012,0xa40094481011,0x9b008d471010,0x95008847100f,0x8f008447100e,0x89007f47100d,0x86007c46100d,0x7e0076460f0c,0x780071460f0b,0x6f0068450f0a,0x690064450f09,0x5e005a440f08,0x580055440f07,0x4d004b430f06]
  | 12 => #[0x470045430f05,0x3a0039420e04,0x340033420e03,0x250025410e02,0x200020410e01,0xc000c400e01,0x400e00,0x3f0e00,0x3e0e00,0x3e0e01,0x3d0e02,0x3d0d02,0x3c0d03,0x3c0d04,0x3b0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d08,0x380c09,0x370c0a,0x360c0b,0x360c0c,0x350c0c,0x350c0d,0x340c0d,0x340c0e,0x340c0f,0x330c0f,0x330c10,0x320b10,0x320b11,0x310b12,0x230015310b13,0x300b13,0x2a001a300b14,0x1600092f0b14,0x31001f2f0b15,0x30001c2e0a16,0x42002a2e0a17,0x3700212d0a17,0x47002e2d0a18,0x3d00252c0a18,0x4d00312c0a19,0x5300352b0a1a,0x5100302a091b,0x5e00392a091c,0x6a00412a091d,0x6d003f2a081e,0x7800452a081f,0x7d00492b081f,0x7500402b071f,0x7a00442c071f,0x8000472d071f,0x85004b2e071f,0x7c00402e061f,0x7900402f061e,0x7e004330061e,0x83004631061e,0x7b004331061d,0x77003b32051d,0x75003b33051c,0x72003b34051b]
  | 13 => #[0x78003e35051b,0x70003c35051a,0x76003f36051a,0x6c003336041a,0x650030360419,0x6b0034370419,0x640031370418,0x6a0034380418,0x630032380417,0x690035390417,0x620033390416,0x6800373a0416,0x6200343a0415,0x59002a3b0314,0x5200283b0313,0x59002b3c0313,0x5300293c0312,0x54002b3d0311,0x4e002a3d0310,0x4700273d030f,0x47001f3e020f,0x41001e3e020e,0x3b001c3e020d,0x3f001f3f020c,0x3a001e3f020b,0x33001d3f020a,0x2d001b3f0209,0x2e0011400108,0x290011400107,0x240011400106,0x1f0011400105,0x1a0010400104,0x14000e400103,0xe000c400102,0x400002,0x400001,0x400000,0x3f0000,0x3f0001,0x3e0002,0x3e0003,0x3e0004,0x3d0005,0x3d0006,0x330115,0x320115,0x320116,0x310116,0x310117,0x300117,0x2f0118,0x2e0119,0x2e0219,0x2d021a,0x2c021b,0x2b021b,0x2b021c,0x2a021c,0x2a031d,0x2f000c28041f,0x46001a28051f,0x36001228051e,0x48001f28061e,0x38001628061d]
  | 14 => #[0x43001d29061d,0x32001329061c,0x3e001a2a061c,0x3b001c2a071b,0x4600232b071b,0x3500182b071a,0x1e00092b0719,0x2f00152c0719,0x1200042c0718,0x2800112d0718,0x1f000c2d0817,0x1400062e0816,0x2f0815,0x300814,0x310813,0x320812,0x330911,0x340910,0x34090f,0x35090f,0x35090e,0x36090e,0x36090d,0x37090c,0x380a0b,0x380a0a,0x390a0a,0x390a09,0x3a0a09,0x3a0a08,0x3a0a07,0x3b0a06,0x3c0a05,0x3d0a04,0x3d0b03,0x3e0b02,0x3e0b01,0x3f0b00,0x400b00,0xc000c400b01,0x160016400c02,0x2b002a410c03,0x310030410c04,0x380036410c05,0x3f003c410c06,0x460042410c07,0x4c0048420c07,0x52004d420c08,0x590053420c09,0x60005a420d0a,0x67005f420d0b,0x6d0064420d0c,0x740069420d0d,0x7b006e420d0e,0x810073420d0f,0x880078420d10,0x860077410e10,0x8d007c410e11,0x940081410e12,0x9b0086410e13,0x980083400e13,0x9f0087400e14,0xa6008c400e15,0xa200883f0e15]
  | 15 => #[0xa9008d3f0e16,0xab00903f0f16,0xb200953f0f17,0xae00913e0f17,0xb500963e0f18,0xb900973d0f19,0xbc00983c0f1a,0xc4009c3c0f1b,0xc000993b0f1b,0xc3009e3b101b,0xcb00a23b101c,0xc7009f3a101c,0xc4009d39101c,0xcb00a139101d,0xc8009e38101d,0xcc00a037101e,0xcc00a236111e,0xc9009f35111e,0xd100a435111f,0xce00a134111f,0xca009e33111f,0xc7009b32111f,0xca00a032121f,0xc6009d31121f,0xc3009a30121f,0xb600912f121e,0xab008b2e131d,0xa100842e131c,0x97007c2e131b,0x8d00742e131a,0x9000772e141a,0x85006f2e1419,0x7a00652e1418,0x7400612f1417,0x6700572f1416,0x610052301415,0x540046301414,0x560049301514,0x500044311513,0x400035311512,0x39002f321511,0x210019321510,0x310029331510,0x15000e33150f,0x34150e,0x35150d,0x36150c,0x36160b,0x37160b,0x37160a,0x381609,0x391608,0x391607,0x3a1607,0x3a1606,0x3b1605,0x3c1604,0x3c1603,0x3d1603,0x3d1602,0x3e1601,0x3e1701,0x3f1700,0x401700]
  | 16 => #[0x200020411701,0x260026411702,0x300030421702,0x360035421703,0x3d003c421704,0x430042431704,0x4a0048431705,0x560054441706,0x61005e451707,0x670064451708,0x670065451808,0x72006e461809,0x78007446180a,0x7c007847180a,0x82007d47180b,0x8c008648180c,0x93008c48180d,0x9c009449180e,0xa3009949180f,0xa5009c4a180f,0xac00a14a1810,0xb200a64a1811,0xbc00ae4b1812,0xbd00af4b1912,0xc300b54b1913,0xca00ba4b1914,0xcc00bc4c1914,0xd300c14c1915,0xda00c64c1916,0xe100cb4c1917,0xe800cf4c1918,0xf100d64d1919,0xef00d44c1919,0xf600d94c191a,0xf800da4d191a,0xf700db4c1a1a,0xfe00e04c1a1b,0x10600e44c1a1c,0x10d00e94c1a1d,0x10b00e74b1a1d,0x11200eb4b1a1e,0x11100ea4a1a1e,0x11800ee4a1a1f,0x11700ed491a1f,0x11800f0491b1f,0x11700ef481b1f,0x11500ed471b1f,0x11300ec461b1f,0x11200ea451b1f,0x11000e9441b1f,0x10800e4441b1e,0x10600e3431b1e,0x10500e1421b1e,0xfb00db411b1d,0xfd00dd411c1d,0xfb00db401c1d,0xf300d6401c1c,0xf000d33f1c1c,0xe800ce3f1c1b,0xe500cb3e1c1b,0xdd00c53e1c1a,0xd100bc3d1c19,0xc900b53d1c18,0xc600b23c1c18]
  | 17 => #[0xbd00ac3c1c17,0xb500a53c1c16,0xb100a13b1c16,0xa8009a3b1c15,0x9f00923b1c14,0x97008b3b1c13,0x98008c3b1d13,0x8f00853b1d12,0x8a00803a1d12,0x86007c3b1d11,0x77006f3a1d10,0x6c00653a1d0f,0x62005c3a1d0e,0x5e00593b1d0d,0x53004e3b1d0c,0x4700433b1d0b,0x3a00363b1d0a,0x2a00273b1d09,0x1f00173b1d08,0x2700253c1d08,0x1800123c1d07,0x11000c3c1d06,0x700053d1d05,0x3d1d04,0x3d1d03,0x3e1d02,0x3e1d01,0x10800ef521f1a,0x11100f6531f1b,0x11900fa531f1c,0x11a00fc541f1c,0x1220100541f1d,0xeb00d4481c19,0xf300d9481c1a,0xf400db491c1a,0xfc00e0491c1b,0xfe00e14a1c1b,0x10500e64a1c1c,0x10700e84b1c1c,0x10e00ec4b1c1d,0x11000ee4c1c1d,0x11200ef4d1c1d,0x11900f44d1c1e,0x12500fa511b1f,0x12700fb521b1f,0x12800fd531b1f,0x11200ee531a1c,0x11000ed521a1c,0x10900e9521a1b,0x10200e5521a1a,0xf900df511a19,0xf300da511a18,0xf100d8501a18,0xea00d4501a17,0xe300cf501a16,0xd100c04e1914,0xc800b94d1913,0xc100b44d1912,0xbf00b24c1912,0xb800ad4c1911,0xb600aa4b1911,0xaf00a54b1910,0xa6009d4a190f,0xa000984a190e]
  | 18 => #[0x9d009549190e,0x96008f49190d,0x8d008748190c,0x61005f451807,0x5c005a441807,0x560054441806,0x4a0049431805,0x3d003c421804,0x360036421803,0x2e002d411803,0x260026411802,0x200020411801,0x401800,0x3e1700,0x3d1702,0x3c1703,0x3c1704,0x3c1705,0x3b1705,0x3b1706,0x3a1707,0x3a1708,0x391709,0x39160a,0xa000638160b,0x2a002538160c,0x3b003538160d,0x40003937160e,0x4e004537160f,0x5a0051371610,0x5e0054361611,0x6a005e361612,0x750068361613,0x7d006e361514,0x870076361515,0x90007e361516,0x9a0086361517,0xa3008d361518,0xb00097371519,0xb8009e37151a,0xb6009b37141a,0xbf00a137141b,0xc200a438141b,0xca00a938141c,0xce00ac39141c,0xd600b139141d,0xd900b43a141d,0xe100b93a141e,0xe400bb3b141e,0xe200b73b131e,0xe500ba3c131e,0xec00be3c131f,0xef00c03d131f,0xf200c23e131f,0xf500c53f131f,0xf300c03f121f,0xf500c240121f,0xf700c341121f,0xf900c542121f,0xf400c343121e,0xf600c444121e,0xf300bf44111e,0xec00bc44111d,0xee00be45111d]
  | 19 => #[0xe900bc46111c,0xe300b946111b,0xe500bb47111b,0xdc00b347101a,0xd500b0471019,0xd700b2481019,0xd100ae481018,0xca00ab481017,0xc400a7481016,0xbc00a0480f15,0xb5009d480f14,0xaf0099480f13,0xa90095480f12,0xa30091480f11,0x9a008b470f10,0x940086470f0f,0x930084470e0f,0x8d0080470e0e,0x87007c470e0d,0x830079460e0d,0x7d0074460e0c,0x780070460e0b,0x6e0067450e0a,0x680062450e09,0x5e0059440e08,0x580054440e07,0x570053440d07,0x4c0049430d06,0x460044430d05,0x3a0038420d04,0x340033420d03,0x250024410d02,0x200020410d01,0xc000c400d01,0x400c00,0x3f0c00,0x3e0c00,0x3e0c01,0x3d0c02,0x3c0c03,0x3c0c04,0x3b0c04,0x3b0c05,0x3a0c06,0x3a0b06,0x390b07,0x390b08,0x380b08,0x380b09,0x370b0a,0x360b0b,0x360b0c,0x350b0c,0x350a0d,0x340a0d,0x340a0e,0x340a0f,0x330a0f,0x330a10,0x320a10,0x320a11,0x310a12,0x18000b310a13,0x300a13]
  | 20 => #[0x120006300914,0x2f0914,0x1c000d2f0915,0x2500122e0916,0x3a00222e0917,0x2d00172d0917,0x3f00262d0918,0x34001c2c0918,0x2700112c0818,0x3b00202c0819,0x4100232b081a,0x4700262a081b,0x5500302a081c,0x58002e2a071d,0x6400352a071e,0x6400312a061f,0x6b00352b061f,0x7100392c061f,0x65002d2c051f,0x6b00312d051f,0x7100352e051f,0x6e00342f051e,0x6100282f041e,0x68002b30041e,0x6e002e31041e,0x66002b31041d,0x6c002e32041d,0x6a002f33041c,0x68002f34041b,0x5b002234031b,0x61002535031b,0x5a002335031a,0x60002636031a,0x590024360319,0x600027370319,0x590024370318,0x5f0028380318,0x490017380217,0x51001a390217,0x4a0019390216,0x52001c3a0216,0x4b001a3a0215,0x4d001c3b0214,0x46001a3b0213,0x4f001d3c0213,0x36000d3c0112,0x3b000e3d0111,0x35000d3d0110,0x2f000c3d010f,0x3a000f3e010f,0x35000f3e010e,0x2f000e3e010d,0x3f000c,0x3f000b,0x3f000a,0x3f0009,0x400008,0x400007,0x400006,0x400005,0x400004,0x400003,0x3a010b,0x39010c]
  | 21 => #[0x39010d,0x38010e,0x38010f,0x37010f,0x370110,0x360110,0x360111,0x350211,0x350212,0x340212,0x340213,0x330214,0x330215,0x320215,0x320216,0x310216,0x310317,0x300317,0x2f0318,0x2e0319,0x2d031a,0x1800042c041b,0x1e00062b041c,0x2a041c,0x2400082a041d,0x5000029041d,0x15000328041e,0x56002728061f,0x62003228071f,0x55002b28071e,0x47002228071d,0x50002829071d,0x5a003329081d,0x4d002a29081c,0x50002d2b081b,0x2f00162b0819,0x4500292c0919,0x210011300a14,0xc0003320a12,0x330a11,0x340a10,0x350a0f,0x350a0e,0x360b0e,0x360b0d,0x370b0c,0x380b0b,0x380b0a,0x390b0a,0x390b09,0x3a0b09,0x3a0b08,0x3a0c07,0x3b0c06,0x3c0c05,0x3d0c04,0x3d0c03,0x3e0c02,0x3f0d00,0x400d00,0x160016400d02,0x2b002a410d03,0x320030410d04,0x390037410d05]
  | 22 => #[0x40003e410e06,0x470044410e07,0x4d004a420e07,0x540050420e08,0x5b0055420e09,0x61005b420e0a,0x680061420e0b,0x6f0066420e0c,0x75006b420e0d,0x7d0072420f0e,0x840078420f0f,0x8b007d420f10,0x88007a410f10,0x8f007f410f11,0x960084410f12,0x9d0089410f13,0x9a0086400f13,0xa1008b400f14,0xa3008e401014,0xaa0092401015,0xa6008f3f1015,0xad00943f1016,0xb400983f1017,0xb000953e1017,0xb8009a3e1018,0xbb009b3d1019,0xc200a03c111a,0xc900a53c111b,0xc600a23b111b,0xcd00a63b111c,0xca00a43a111c,0xc600a139111c,0xce00a539111d,0xcb00a338111d,0xce00a738121d,0xd200a937121e,0xcf00a636121e,0xcc00a335121e,0xd400a835121f,0xd100a634121f,0xcd00a333121f,0xd000a733131f,0xcd00a432131f,0xc900a131131f,0xc6009e30131f,0xb900952f131e,0xbc00992f141e,0xae008f2e141d,0xa400872e141c,0x9a00802e141b,0x9d00832e151b,0x92007b2e151a,0x8800722e1519,0x7c00692e1518,0x7600642f1517,0x6a005a2f1516,0x640055301515,0x660058301615,0x59004c301614,0x530047311613,0x430038311612,0x3c0032321611,0x26001e321610,0x34002c331610]
  | 23 => #[0x1b001433160f,0xa000634160e,0x5000335160d,0x1000036160c,0x5000336170b,0x5000337170b,0x37170a,0x381709,0x391708,0x391707,0x3a1706,0x3d1703,0x300030421802,0x430043431804,0x79007546190a,0x93008d48190d,0xa3009a49190f,0xad00a24a1910,0xb300a84a1911,0xc400b64b1a13,0xcb00bb4b1a14,0xcd00bd4c1a14,0xd400c34c1a15,0xdb00c84c1a16,0xe200cd4c1a17,0xe900d24c1a18,0xf200d84d1a19,0xf000d64c1a19,0xf900dd4d1a1a,0x10700e74c1b1c,0x10e00eb4c1b1d,0x10d00ea4b1b1d,0x11400ee4b1b1e,0x11200ed4a1b1e,0x11a00f14a1b1f,0x11700f0471c1f,0x11500ef461c1f,0x11300ed451c1f,0x11200ec441c1f,0x10a00e7441c1e,0x10800e5431c1e,0x10600e4421c1e,0xde00c73e1d1a,0xd300be3d1d19,0xca00b73d1d18,0xc700b43c1d18,0xbf00ad3c1d17,0xb600a63c1d16,0xb200a33b1d16,0xaa009b3b1d15,0xa100943b1d14,0x2b00283b1e09,0x24001b3b1e08,0x2800263c1e08,0x1e00163c1e07,0x1600113c1e06,0xd000a3d1e05,0x200013d1e04,0x3d1e03,0x3e1e02,0x3e1e01,0xc200b74b1f12,0xcb00bf4c1f13,0xd400c64d1f14]
  | 24 => #[0xdd00ce4e1f15,0xe500d34e1f16,0xe600d54f1f16,0xee00db4f1f17,0xef00dc501f17,0xf700e2501f18,0xf800e3511f18,0x10000e9511f19,0xe000e401d01,0x401d00,0x3f1d01,0x3f1d02,0x400043f1d03,0x1c001c3f1d04,0x2a00293f1d05,0x3600343f1d06,0x40003e3f1d07,0xa9009e421c12,0xac00a0431c12,0xb300a7431c13,0xbb00ad431c14,0xbd00af441c14,0xc500b5441c15,0xcf00bd451c16,0xd600c3451c17,0xd800c5461c17,0xe000cb461c18,0xe200cc471c18,0xe900d2471c19,0x11000ed4d1b1d,0x11700f14d1b1e,0x11900f24e1b1e,0x11b00f44f1b1e,0x12200f84f1b1f,0x12400f9501b1f,0x12500f8521a1f,0x12700f9531a1f,0x12000f6531a1e,0x11900f2531a1d,0x10700e652191b,0x10100e252191a,0xf800dc511919,0xf100d8511918,0xef00d6501918,0xe900d2501917,0xe200cd501916,0xe000cb4f1916,0xd900c74f1915,0xc700b74d1813,0xc000b24d1812,0xbe00b04c1812,0xb700ab4c1811,0xb500a94b1811,0xae00a44b1810,0x9f00974a180e,0x96008f49180d,0x71006e461709,0x5c005a441707,0x2d002d411703,0x3f1600,0x3e1600,0x3c1605,0x3b1606,0x3a1608]
  | 25 => #[0x391609,0x39150a,0x38150b,0x27002238150c,0x39003338150d,0x3e003637150e,0x4c004337150f,0x58004f371510,0x5d0052361511,0x68005c361512,0x710063361413,0x7b006c361414,0x850074361415,0x8e007c361416,0x980083361417,0xa1008a361418,0xae0094371419,0xab0091371319,0xb4009737131a,0xbc009d37131b,0xc000a038131b,0xc800a638131c,0xcc00a939131c,0xd400ae39131d,0xd400ac3a121d,0xdc00b13a121e,0xdf00b33b121e,0xe200b63c121e,0xea00ba3c121f,0xed00bc3d121f,0xf000be3e121f,0xed00b93e111f,0xf000bb3f111f,0xf300bd40111f,0xf400be41111f,0xf600c042111f,0xef00b943101e,0xf000ba44101e,0xea00b744101d,0xec00b945101d,0xe700b746101c,0xe400b2460f1c,0xde00b0460f1b,0xe000b1470f1b,0xd900ae470f1a,0xd300ac470f19,0xd500ad480f19,0xcf00aa480f18,0xc800a7480f17,0xc600a3480e17,0xc000a0480e16,0xba009d480e15,0xb40099480e14,0xae0096480e13,0xa80092480e12,0xa1008f480e11,0xa0008c480d11,0x970086470d10,0x910082470d0f,0x8b007e470d0e,0x86007a470d0d,0x820077460d0d,0x7c0072460d0c,0x77006e460d0b]
  | 26 => #[0x76006c460c0b,0x6c0065450c0a,0x660060450c09,0x5c0057440c08,0x560053440c07,0x4b0048430c06,0x460044430c05,0x390038420c04,0x340033420c03,0x330033420b03,0x240024410b02,0x200020410b01,0x3e0b00,0x3d0b02,0x3d0a02,0x3c0a03,0x3c0a04,0x3b0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a08,0x380a09,0x370a0a,0x37090a,0x36090b,0x36090c,0x35090c,0x35090d,0x34090d,0x34090e,0x33090f,0x330910,0x320810,0x320811,0x310812,0x300813,0x2f0814,0x21000d2e0717,0x2d0717,0x2b000f2a061b,0x4c00232a061d,0x4b001e2a051e,0x5700252a051f,0x5e00292b051f,0x4e001c2b041f,0x5600202c041f,0x5d00242d041f,0x6400282e041f,0x52001a2e031f,0x50001a2f031e,0x57001d30031e,0x5e002031031e,0x56001e31031d,0x47001232021d,0x47001233021c,0x47001334021b,0x4f001635021b,0x47001435021a,0x4f001736021a,0x30000736011a,0x260005360119,0x320008370119]
  | 27 => #[0x2a0006370118,0x350009380118,0x2d0008380117,0x38000b390117,0x310009390116,0x3b000c3a0116,0x3a0015,0x3b0014,0x3b0013,0x3c0013,0x3c0012,0x3d0011,0x3d0010,0x3d000f,0x3e000f,0x3e000e,0x3e000d,0x3c0207,0x3c0208,0x3b0209,0x3b020a,0x3a020b,0x39020c,0x39020d,0x38030e,0x38030f,0x37030f,0x370310,0x360310,0x360311,0x350311,0x350312,0x340312,0x340313,0x330414,0x180006330415,0x320415,0x1a0006320416,0x310416,0x1d0007310417,0x300417,0x2f0418,0x2e0419,0x2a000f2e0519,0x2f00112d051a,0x3300132c051b,0x24000a2b051b,0x3800152b051c,0x2b000d2a051c,0x6c003c28081f,0x60003528081e,0x68003e28091e,0x5c003628091d,0x63003c29091d,0x56003329091c,0x5900382a0a1b,0x60003e2b0a1b,0x4400292b0a19,0x3800242e0b16,0x1b000f320b12,0x1d0011330c11,0x14000b340c10,0x90003350c0f,0x350c0e]
  | 28 => #[0x360c0e,0x360c0d,0x370c0c,0x380c0b,0x380c0a,0x390d0a,0x390d09,0x3a0d09,0x3a0d08,0x3a0d07,0x3b0d06,0x3c0d05,0x3d0d04,0x3d0e03,0x3e0e02,0x170016400e02,0x2b002a410e03,0x2b002b410f03,0x320031410f04,0x3a0038410f05,0x41003e410f06,0x480045410f07,0x4e004b420f07,0x550051420f08,0x5b0056420f09,0x62005c420f0a,0x690062420f0b,0x6a006342100b,0x71006942100c,0x78006f42100d,0x7f007442100e,0x86007a42100f,0x8d007f421010,0x89007c411010,0x900081411011,0x970086411012,0x990089411112,0xa0008e411113,0x9d008b401113,0xa40090401114,0xac0095401115,0xa800923f1115,0xaf00973f1116,0xb6009c3f1117,0xb200983e1117,0xba009d3e1118,0xbc00a03e1218,0xc000a23d1219,0xc400a43c121a,0xcb00a93c121b,0xc800a63b121b,0xd000ab3b121c,0xcc00a83a121c,0xc900a539121c,0xd100aa39121d,0xd000ab38131d,0xd500ad37131e,0xd200aa36131e,0xce00a735131e,0xd700ad35131f,0xd300aa34131f,0xd600ae34141f,0xd300ab33141f,0xd000a832141f]
  | 29 => #[0xcc00a531141f,0xc900a230141f,0xcb00a630151f,0xbe009d2f151e,0xb100922e151d,0xa7008b2e151c,0x9f00862e161b,0x95007e2e161a,0x8a00752e1619,0x7f006c2e1618,0x7900672f1617,0x6d005d2f1616,0x69005b301715,0x5c004f301714,0x55004a311713,0x46003b311712,0x3e0035321711,0x290022321710,0x37002f331710,0x1f001833170f,0x12000c34170e,0xe000935170d,0xa000636170c,0xd000936180b,0xd000937180b,0x8000637180a,0x30002381809,0x391808,0x391807,0x3a1806,0x3d1803,0x300030421902,0x440043431904,0x790075461a0a,0x94008d481a0d,0xa4009c491a0f,0xae00a44a1a10,0xb400a94a1a11,0xbd00b14b1a12,0xd500c44c1b15,0xdc00c94c1b16,0xe300cf4c1b17,0xea00d44c1b18,0xf300da4d1b19,0xf100d94c1b19,0xf900dd4c1b1a,0xfa00df4d1b1a,0x10000e24c1b1b,0x11600f14b1c1e,0x11400f04a1c1e,0x11c00f44a1c1f,0x11a00f3491c1f,0x11800f1481c1f,0x10a00e8431d1e,0x10800e6421d1e,0xfe00e0411d1d,0xfc00de401d1d,0xf400d8401d1c,0xf100d63f1d1c,0xe900d03f1d1b,0xe600cd3e1d1b,0x99008e3b1e13,0x9000863b1e12,0x8b00813a1e12]
  | 30 => #[0x87007e3b1e11,0x7800703a1e10,0x6e00673a1e0f,0x63005d3a1e0e,0x5f005a3b1e0d,0x54004f3b1e0c,0x4800443b1e0b,0x3b00373b1e0a,0x200020411c01,0x4b004a431c05,0x5e005c441c07,0x690066451c08,0x850081471d0b,0xa00099491d0e,0xa900a14a1d0f,0xb200a94b1d10,0xc200b74c1d12,0xcc00be4d1d13,0xd500c64e1d14,0xff00e6521d19,0x1260100541d1e,0x12d0104541d1f,0x12c0104521e1f,0x12300fe511e1e,0x11a00f8501e1d,0x11800f74f1e1d,0x10f00f14e1e1c,0x10600ea4d1e1b,0xfd00e44c1e1a,0xf300dd4b1e19,0xea00d54a1e18,0xe100ce491e17,0xd700c6481e16,0xd000c1481e15,0xce00bf471e15,0xc600b9471e14,0xbd00b0461e13,0xb300a8451e12,0xab00a1451e11,0xa9009f441e11,0xa10098441e10,0x990092441e0f,0x97008f431e0f,0x8f0088431e0e,0x870081431e0d,0x7c0077421e0c,0x740070421e0b,0x680065411e0a,0x60005d411e09,0x4a0048401e07,0x410040401e06,0x520050401d08,0x5b0058401d09,0x680064411d0a,0x70006c411d0b,0x780073411d0c,0x80007a411d0d,0x83007d421d0d,0x8b0084421d0e,0x93008b421d0f,0x9d0095431d10,0xa5009b431d11,0xa8009e441d11,0xaf00a4441d12]
  | 31 => #[0xb900ad451d13,0xc100b3451d14,0xca00bb461d15,0xd200c1461d16,0xd400c3471d16,0xdb00c9471d17,0xde00cb481d17,0xe500d0481d18,0xe700d2491d18,0xee00d7491d19,0xf000d94a1d19,0xf800de4a1d1a,0xfa00e04b1d1a,0x10100e54b1d1b,0x10300e74c1d1b,0x10a00ec4c1d1c,0x10c00ed4d1d1c,0x11500f34e1d1d,0x11700f54f1d1d,0x11e00f94f1d1e,0x11e00f8501c1e,0x12c0101541c1f,0x12400fd541c1e,0x11d00f9541c1d,0x10c00ed531b1b,0xfc00e2521b19,0xc100b44c1b12,0x6f006c451a09,0x510050431a06,0x3e1902,0x3d1903,0x3b1807,0x300023a1809,0x29002539180b,0x3a003539180c,0x4c004638180e,0x59005138180f,0x64005b381810,0x6f0065381811,0x77006c381712,0x810074381713,0x8b007c381714,0x940084381715,0x9d008c381716,0xa60093381717,0xaf009a381718,0xbb00a4391719,0xb900a1391619,0xc200a739161a,0xcd00b03a161b,0xd600b63a161c,0xd900b83b161c,0xe400c03c161d,0xe700c33d161d,0xef00c83d161e,0xef00c63e151e,0xf200c93f151e,0xfe00d041151f,0x10000d242151f,0x10000cf43141f,0x10200d044141f,0x10300d245141f,0xfc00ce45141e,0xfe00d046141e]
  | 32 => #[0xf900ce47141d,0xf700ca47131d,0xf800cb48131d,0xf200c848131c,0xeb00c448131b,0xed00c649131b,0xe600c249131a,0xdf00bf491319,0xdd00bb491219,0xd700b7491218,0xd900b94a1218,0xd200b54a1217,0xcc00b24a1216,0xc500ae4a1215,0xc300ac491215,0xbd00a8491214,0xb600a3491213,0xb0009f491212,0xaf009d491112,0xa80098491111,0x9f0091481110,0x99008d48110f,0x93008848110e,0x84007c47110c,0x73006d46100a,0x63005f451008,0x530050441006,0x420040431004,0x6100422c0b1a,0x6600462b0b1b,0x72004e2b0b1c,0x6c00472b0a1c,0x77004e2b0a1d,0x8100542b0a1e,0x8600592c0a1e,0x8e005a2d091f,0x93005d2e091f,0x9100572f081f,0x96005a30081f,0x92005a31081e,0x90005332071e,0x94005633071e,0x8d005333071d,0x91005634071d,0x8e005635071c,0x93005936071c,0x8c005636071b,0x85004c36061b,0x8a004f37061b,0x83004c37061a,0x88004f38061a,0x81004d380619,0x860050390619,0x7f004d390618,0x8400503a0618,0x7700443a0517,0x7c00473b0517,0x7500453b0516,0x7400463c0515,0x6e00443c0514,0x7400473d0514,0x6d00453d0513,0x68003c3e0412,0x62003b3e0411]
  | 33 => #[0x5c00393e0410,0x62003c3f0410,0x5c003b3f040f,0x5600393f040e,0x5000373f040d,0x58003c40040d,0x4e003040030c,0x49002f40030b,0x43002e40030a,0x3e002c400309,0x3e0101,0x3d0104,0x3c0106,0x3b0007,0x3b0008,0x3a000a,0x39000b,0x38000c,0x38000d,0x37000e,0x36000f,0x350010,0x340011,0x330012,0x330013,0x320014,0x310015,0x300016,0x2f0017,0x2e0018,0x2d0019,0x2c001a,0x2b001a,0x2a001b,0x29001c,0x28001d,0x2e0417,0x2f0516,0x300515,0x310514,0x320513,0x330512,0x340611,0x37060d,0x38060c,0x3b0708,0x3b0707,0x3c0706,0x3d0705,0x1e001d400903,0x4a0044410908,0x51004b410a09,0x580050410a0a,0x5f0055410a0b,0x65005a410a0c,0x6c005e410a0d,0x720063410a0e,0x6e005f400a0e,0x750064400a0f,0x7b0068400a10,0x7e006c400b10,0x840070400b11,0x8600703f0b12,0x8d00743f0b13]
  | 34 => #[0x8f00743e0b14,0x9600783e0b15,0x99007d3e0c15,0x9b007d3d0c16,0x9e007e3c0c17,0xa500823c0c18,0xa900823b0c19,0xa5007f3a0c19,0xac00833a0c1a,0xb3008a390d1b,0xb7008b380d1c,0xb30088370d1c,0xb70089360d1d,0xb30086350d1d,0xbb008a350d1e,0xbb008d340e1e,0xb7008a330e1e,0xbc008c320e1f,0xb80089310e1f,0xb500882f0f1f,0xb100852e0f1f,0xa3007c2d0f1e,0xa700812d101e,0x9d007a2d101d,0x9900762c101d,0x8e006f2c101c,0x87006b2c111b,0x8c00702d111b,0x8200672d111a,0x76005e2d1119,0x6a00552d1118,0x6400502e1117,0x6700542e1217,0x5a00492e1216,0x5400442f1215,0x3d0030301213,0x5b0059441507,0x88008147160c,0x98008f48160e,0xa7009c491610,0xae00a1491611,0xb700a94a1612,0xbe00ae4a1613,0xc400b24a1614,0xc800b64b1714,0xce00bb4b1715,0xd500c04b1716,0xdc00c54b1717,0xe300c94b1718,0xea00ce4b1719,0xf100d24b171a,0xf800d64b171b,0xf900d94b181b,0xff00dc4a181c,0x10600e04a181d,0x10400de49181d,0x10b00e249181e,0x10a00e148181e,0x10f00e447181f,0x10e00e246181f,0x10a00e143191f,0x10900e042191f,0x10700df41191f,0xff00da41191e]
  | 35 => #[0xfd00d840191e,0xfb00d63f191e,0xfc00d93f1a1e,0xf500d43f1a1d,0xf200d13e1a1d,0xe700c93d1a1c,0xdf00c43d1a1b,0xdb00c13c1a1b,0xd300bb3c1a1a,0xd000b83b1a1a,0xc700b13b1a19,0xbf00ab3b1a18,0xbb00a73a1a18,0xb300a13a1a17,0xb400a33a1b17,0xac009b3a1b16,0x9f0090391b15,0x950088391b14,0x8c0080391b13,0x820078391b12,0x79006f391b11,0x6e0066391b10,0x64005d391b0f,0x590052391b0e,0x4c0047391b0d,0x55004f3a1b0d,0x4800443a1b0c,0x3b00373a1b0b,0x2a00273a1b0a,0x1900123b1c08,0x12000d3b1c07,0x100013c1c05,0x3c1c04,0x3d1c02,0x200020411e01,0x4b004a431e05,0x5f005d441e07,0x6a0067451e08,0x860081471e0b,0xa00099491e0e,0xaa00a24a1e0f,0xb300aa4b1e10,0xc300b84c1e12,0xcc00c04d1e13,0xd600c74e1e14,0x10000e8521e19,0x1270102541e1e,0x1290105541f1e,0x12d0107521f1f,0x1240101511f1e,0x11b00fb501f1d,0x11900f94f1f1d,0x11000f34e1f1c,0x10700ec4d1f1b,0xfe00e64c1f1a,0xf500de4b1f19,0xeb00d74a1f18,0xe200d0491f17,0xd800c8481f16,0xd100c2481f15,0xcf00c0471f15,0xc700ba471f14,0xbd00b2461f13,0x530050401e08]
  | 36 => #[0x5b0059401e09,0x70006c411e0b,0x790074411e0c,0x81007b411e0d,0x84007e421e0d,0x8c0085421e0e,0x94008c421e0f,0x9e0096431e10,0xa6009c431e11,0x12300fa541b1e,0x11c00f6541b1d,0x6f006b451909,0x51004f431906,0x3e1802,0x27002339170b,0x39003439170c,0x4b004438170e,0x57004f38170f,0x63005a381710,0x6d0063381711,0x89007a381614,0x920082381615,0x9b0089381616,0xa40090381617,0xad0097381618,0xcb00ad3a151b,0xd300b23a151c,0xd700b53b151c,0xe200bd3c151d,0xe500c03d151d,0xed00c43d151e,0xed00c33e141e,0xf000c53f141e,0xfd00cb43131f,0xff00cc44131f,0x10100cd45131f,0xfa00ca45131e,0xfc00cb46131e,0xf400c547121d,0xf600c648121d,0xef00c348121c,0xe900c048121b,0xeb00c249121b,0xe400be49121a,0xdb00b7491119,0xd500b4491118,0xd700b64a1118,0xd100b24a1117,0xca00af4a1116,0xc400ab4a1115,0xc200a9491115,0xbb00a5491114,0xb3009e491013,0xad009a491012,0xa70096491011,0x9e008f481010,0x98008b48100f,0x92008748100e,0x820079470f0c,0x72006c460f0a,0x63005f450f08,0x520050440f06,0x410040430e04,0x5b003b2c0a1a]
  | 37 => #[0x5900362b091b,0x65003f2b091c,0x7000462b091d,0x7300442b081e,0x7900482c081e,0x8a004e2f071f,0x8e005130071f,0x86004630061f,0x88004932061e,0x8d004c33061e,0x85004933061d,0x8a004c34061d,0x81004034051d,0x7f004135051c,0x84004336051c,0x7d004136051b,0x82004437051b,0x7b004237051a,0x80004438051a,0x78003838041a,0x710036380419,0x760039390419,0x700037390418,0x75003a3a0418,0x6f00383a0417,0x75003b3b0417,0x6e00393b0416,0x6e003a3c0415,0x60002c3c0314,0x66002f3d0314,0x60002e3d0313,0x61002f3e0312,0x5b002e3e0311,0x55002d3e0310,0x5c00303f0310,0x57002f3f030f,0x5000213f020f,0x4a00203f020e,0x4500203f020d,0x4d002140020d,0x49002140020c,0x44002140020b,0x3f002140020a,0x390021400209,0x3e0001,0x3d0004,0x3c0006,0x310115,0x300116,0x2f0117,0x2e0118,0x2d0119,0x2d0219,0x2c021a,0x2b021a,0x2a021b,0x29021c,0x3000192e0817,0x2900152f0816,0x230011300815,0x1c000c310814,0x150008320813,0xb0003330812,0x16000b340911]
  | 38 => #[0x37090d,0x38090c,0x3b0a08,0x3b0a07,0x3c0a06,0x3d0a05,0x1f001e400c03,0x4d0048410c08,0x54004e410c09,0x5c0055410d0a,0x63005b410d0b,0x690060410d0c,0x700066410d0d,0x77006b410d0e,0x730067400d0e,0x7a006d400d0f,0x810072400d10,0x830074400e10,0x8a0079400e11,0x8c007a3f0e12,0x93007f3f0e13,0x9600803e0e14,0x9d00853e0e15,0xa000863d0e16,0xa300893d0f16,0xa6008a3c0f17,0xae008f3c0f18,0xb100913b0f19,0xad008d3a0f19,0xb500923a0f1a,0xb90094390f1b,0xbc009839101b,0xc0009a38101c,0xbd009737101c,0xc1009836101d,0xbd009535101d,0xc6009a35101e,0xc2009734101e,0xc5009c34111e,0xc2009933111e,0xc3009831111f,0xbf009530111f,0xbf00972f121f,0xbb00942e121f,0xae008a2d121e,0xa700872d131d,0xa300832c131d,0x99007b2c131c,0x8e00732c131b,0x9300782d131b,0x88006f2d131a,0x8b00732d141a,0x80006a2d1419,0x7400602d1418,0x6e005b2e1417,0x6100502e1416,0x5a004b2f1415,0x47003b301513,0x89008347180c,0x99009148180e,0xa9009f491810,0xb000a4491811,0xb900ac4a1812,0xba00ad4a1912]
  | 39 => #[0xc100b24a1913,0xc800b84a1914,0xd100bf4b1915,0xd800c44b1916,0xdf00c94b1917,0xe600ce4b1918,0xed00d24b1919,0xf400d74b191a,0xf500d94b1a1a,0xfd00de4b1a1b,0x10200e14a1a1c,0x10900e64a1a1d,0x10800e4491a1d,0x10f00e9491a1e,0x10d00e7481a1e,0x11300ea471a1f,0x11100e9461a1f,0x10e00e8431b1f,0x10c00e6421b1f,0x10b00e5411b1f,0x10300e0411b1e,0x10100de401b1e,0xfe00dc3f1b1e,0xf600d63f1b1d,0xf800d93f1c1d,0xf500d63e1c1d,0xea00ce3d1c1c,0xe200c83d1c1b,0xdf00c53c1c1b,0xd600bf3c1c1a,0xd300bc3b1c1a,0xcb00b63b1c19,0xc200af3b1c18,0xbe00ab3a1c18,0xb600a43a1c17,0xad009d3a1c16,0xa00092391c15,0x97008a391c14,0x8d0082391c13,0x8f0083391d13,0x85007b391d12,0x7b0072391d11,0x710069391d10,0x66005f391d0f,0x5b0055391d0e,0x4f0049391d0d,0x5700513a1d0d,0x4b00463a1d0c,0x3d00393a1d0b,0x2d002a3a1d0a,0x1800123b1d07,0x700053c1d05,0x3c1d04,0x3d1d02,0xef00d74a1c19,0xf600dc4a1c1a,0xf800de4b1c1a,0x10000e34b1c1b,0x10100e44c1c1b,0x10900e94c1c1c,0x10a00eb4d1c1c,0x11300f14e1c1d,0x11500f24f1c1d,0x12a00fe541b1f]
  | 40 => #[0x10b00ea531a1b,0xfb00e0521a19,0x6e006a451809,0x51004f431806,0x3e1702,0x3b1707,0x3a1709,0x25002139160b,0x37003239160c,0x49004238160e,0x56004d38160f,0x610058381610,0x6c0061381611,0x76006a381612,0x800072381613,0x870078381514,0x910080381515,0x990087381516,0xa2008e381517,0xab0094381518,0xb7009e391519,0xc000a439151a,0xbe00a139141a,0xc900aa3a141b,0xd100af3a141c,0xd500b23b141c,0xe000b93c141d,0xe300bc3d141d,0xea00c03d141e,0xeb00bf3e131e,0xee00c13f131e,0xf800c740131f,0xfb00c643121f,0xfd00c744121f,0xfe00c845121f,0xf800c645121e,0xf900c746121e,0xf700c246111e,0xf200c047111d,0xf400c248111d,0xed00bf48111c,0xe600bc48111b,0xe800bd49111b,0xe000b649101a,0xd900b3491019,0xd300b0491018,0xd500b24a1018,0xcf00af4a1017,0xc800ab4a1016,0xc000a44a0f15,0xbe00a2490f15,0xb8009f490f14,0xb2009b490f13,0xac0098490f12,0xa60094490f11,0x9d008d480f10,0x970089480f0f,0x960087480e0f,0x900083480e0e,0x810077470e0c,0x72006b460e0a,0x62005e450e08,0x51004f440d06,0x41003f430d04]
  | 41 => #[0x4b002b2c081a,0x5d00362b081c,0x5f00342b071d,0x6a003a2b071e,0x71003e2c071e,0x76003d2d061f,0x7700382f051f,0x7c003b30051f,0x79003b31051e,0x73003132041e,0x79003433041e,0x71003133041d,0x77003434041d,0x75003435041c,0x7a003736041c,0x74003536041b,0x67002836031b,0x6d002a37031b,0x67002837031a,0x6c002b38031a,0x660029380319,0x6c002b390319,0x66002a390318,0x6b002c3a0318,0x58001d3a0217,0x5e001f3b0217,0x59001e3b0216,0x5a001f3c0215,0x54001e3c0214,0x5b00203d0214,0x56001f3d0213,0x4800103e0112,0x4400103e0111,0x3f00103e0110,0x4800113f0110,0x4300113f010f,0x3f00113f010e,0x3a00103f010d,0x44001140010d,0x40000c,0x40000b,0x40000a,0x400009,0x39010b,0x38010c,0x38010d,0x37010e,0x36010f,0x350110,0x350111,0x340211,0x330212,0x330213,0x320214,0x310215,0x300216,0x2f0317,0x2e0318,0x2d0319,0x2c031a,0x2b031a,0x2a041b,0x29041c,0x28041d]
  | 42 => #[0x34001e2f0916,0x2e001b300915,0x31001f310a14,0x2c001b320a13,0x260018330a12,0x210014340a11,0x360a0e,0x370b0d,0x380b0c,0x3b0b08,0x3b0c07,0x3c0c06,0x3d0c05,0x1f001f400d03,0x4e004a410e08,0x560051410e09,0x5d0057410e0a,0x64005c410e0b,0x6b0062410e0c,0x720068410e0d,0x7a006f410f0e,0x76006c400f0e,0x7d0071400f0f,0x850077400f10,0x8c007c400f11,0x8e007d3f0f12,0x9500823f0f13,0x9800833e0f14,0x9a00863e1014,0xa2008b3e1015,0xa5008d3d1016,0xa8008e3c1017,0xb000933c1018,0xb400953b1019,0xb000913a1019,0xba009a3a111a,0xbf009c39111b,0xc3009e38111c,0xbf009b37111c,0xc4009d36111d,0xc3009e35121d,0xc800a034121e,0xc5009e33121e,0xc2009b2f131f,0xbe00982e131f,0xb1008e2d131e,0xb400922d141e,0xaa008b2d141d,0xa600872c141d,0x9c007f2c141c,0x9100772c141b,0x98007f2d151b,0x8e00762d151a,0x82006d2d1519,0x7700632d1518,0x70005f2e1517,0x6300532e1516,0x5d004e2f1515,0x6000512f1615,0x4a003e301613,0x8a008447190c,0x9a009248190e,0xaa00a0491910,0xb100a5491911]
  | 43 => #[0xc200b44a1a13,0xc900b94a1a14,0xd200c14b1a15,0xd900c64b1a16,0xe000cb4b1a17,0xe700d04b1a18,0xee00d54b1a19,0x10400e44a1b1c,0x10b00e84a1b1d,0x10900e7491b1d,0x11100eb491b1e,0x10f00ea481b1e,0x11000ea431c1f,0x10e00e9421c1f,0x10c00e7411c1f,0x10500e2411c1e,0x10300e1401c1e,0x10000de3f1c1e,0xd800c13c1d1a,0xd500be3b1d1a,0xcc00b83b1d19,0xc300b13b1d18,0xc000ad3a1d18,0xb700a63a1d17,0xae009f3a1d16,0xa10093391d15,0x98008c391d14,0x1e00163b1e07,0xd000a3c1e05,0x200013c1e04,0x3d1e02,0xc400b94c1f12,0xcd00c14d1f13,0xd600c84e1f14,0x10100ea521f19,0x370036401d05,0x41003f401d06,0x4a0048401d07,0xae00a3441c12,0xb800ab451c13,0xc000b1451c14,0xc900b9461c15,0xd100bf461c16,0xd300c1471c16,0xda00c7471c17,0xdc00c9481c17,0xe400ce481c18,0xe600d0491c18,0xed00d5491c19,0x11200ee4e1b1d,0x11400ef4f1b1d,0x11c00f5501b1e,0x12800fb541a1f,0x12100f7541a1e,0x11a00f3541a1d,0x10900e853191b,0xfa00de521919,0x6d006a451709,0x50004f431706,0x3e1602,0x3b1607,0x3a1609,0x23001e39150b,0x35003039150c]
  | 44 => #[0x48004038150e,0x54004c38150f,0x5f0056381510,0x6a005f381511,0x740068381512,0x7c006e381413,0x860076381414,0x8f007d381415,0x980084381416,0xa0008b381417,0xa90092381418,0xb5009b391419,0xb30098391319,0xbb009e39131a,0xc700a63a131b,0xcf00ac3a131c,0xd200ae3b131c,0xdd00b63c131d,0xdb00b23c121d,0xde00b43d121d,0xe500b83d121e,0xe800ba3e121e,0xeb00bd3f121e,0xf800c143111f,0xfa00c244111f,0xfc00c345111f,0xf200bb45101e,0xf400bc46101e,0xef00bb47101d,0xf100bc48101d,0xeb00ba48101c,0xe800b5480f1c,0xe200b2480f1b,0xe400b4490f1b,0xdd00b1490f1a,0xd700af490f19,0xd100ac490f18,0xd300ad4a0f18,0xcd00ab4a0f17,0xcb00a64a0e17,0xc500a34a0e16,0xbf00a04a0e15,0xbc009f490e15,0xb6009b490e14,0xb00098490e13,0xaa0095490e12,0xa40091490e11,0xa3008e490d11,0x9a0088480d10,0x940085480d0f,0x8e0081480d0e,0x800076470d0c,0x700068460c0a,0x61005c450c08,0x51004e440c06,0x40003f430c04,0x4100212c071a,0x3800182b061b,0x4800212b061c,0x5500292b061d,0x5300242b051e,0x5b00282c051e,0x6a002b2f041f,0x70002e30041f]
  | 45 => #[0x60002030031f,0x65002332031e,0x6a002633031e,0x63002433031d,0x69002634031d,0x56001734021d,0x56001835021c,0x5c001a36021c,0x56001936021b,0x5d001b37021b,0x56001a37021a,0x5d001c38021a,0x42000c38011a,0x3c000b380119,0x44000d390119,0x3f000c390118,0x47000e3a0118,0x41000d3a0117,0x49000e3b0117,0x44000e3b0116,0x3c0015,0x3c0014,0x3d0014,0x3d0013,0x3e0012,0x3e0011,0x3e0010,0x3f0010,0x3f000f,0x3f000e,0x3f000d,0x40000d,0x3b0207,0x3b0208,0x3a020a,0x39020b,0x38020c,0x38020d,0x37030e,0x36030f,0x350310,0x340311,0x330312,0x330313,0x320414,0x310415,0x300416,0x2f0417,0x2e0418,0x2d0419,0x1600042d0519,0x1d00072c051a,0x2b051a,0x500002a051b,0x16000429051c,0x43002e2f0b16,0x3d002a300b15,0x380026310b14,0x330023320b13,0x2d001f330b12,0x2e0021340c11,0x370c0d,0x380c0c,0x390c0a]
  | 46 => #[0x3b0d08,0x3b0d07,0x3c0d06,0x3d0d05,0x20001f400e03,0x20001f400f03,0x4f004b410f08,0x560052410f09,0x5e0058410f0a,0x65005e410f0b,0x66005f41100b,0x6d006541100c,0x74006b41100d,0x7b007141100e,0x78006d40100e,0x7f007340100f,0x860079401010,0x8d007e401011,0x90007f3f1012,0x9200823f1112,0x9900873f1113,0x9c00893e1114,0xa4008e3e1115,0xa700903d1116,0xab00913c1117,0xb200973c1118,0xb4009a3c1218,0xb8009c3b1219,0xb500983a1219,0xbd009e3a121a,0xc100a039121b,0xc600a238121c,0xc2009f37121c,0xc700a136121d,0xc900a536131d,0xc600a235131d,0xcb00a534131e,0xc700a233131e,0xc5009f2f141f,0xc1009c2e141f,0xc400a02e151f,0xb700962d151e,0xad008f2d151d,0xa9008b2c151d,0x9e00832c151c,0x96007e2c161b,0x9b00822d161b,0x9000792d161a,0x8500702d1619,0x7900662d1618,0x7300622e1617,0x6600572e1616,0x6200542f1715,0x4d0041301713,0x8a0085471a0c,0x9b0093481a0e,0xab00a1491a10,0xb200a7491a11,0xbb00af4a1a12,0xd300c24b1b15,0xda00c74b1b16,0xe100cd4b1b17,0xe800d24b1b18,0xf000d74b1b19]
  | 47 => #[0xf700dc4b1b1a,0xfe00e14b1b1b,0x10b00e9491c1d,0x11200ee491c1e,0x11100ed481c1e,0x10600e5411d1e,0x10400e3401d1e,0x10200e13f1d1e,0xfa00db3f1d1d,0xf700d93e1d1d,0xec00d03d1d1c,0xe300ca3d1d1b,0xe000c73c1d1b,0x900085391e13,0x86007c391e12,0x7c0074391e11,0x72006a391e10,0x670060391e0f,0x5c0056391e0e,0x50004b391e0d,0x5800523a1e0d,0x4c00473a1e0c,0x3e003a3a1e0b,0x2f002b3a1e0a]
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
  k < 3032 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3008 : ∀ i : Fin 24, validPacked (3008+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3032) : validPacked i := by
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
  have hh := validCert_3008 ⟨i-3008,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨219,37,384,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x160016001500150014001300130012001200110010000f000e000e000d000c,0x2000200020001f001f001e001d001d001c001b001a00190018001800170017,0x25002500250025002500250024002400240024002300230022002100210021,0x28002800280028002800270027002700270027002700270027002700270026,0x2f002e002e002e002d002d002d002c002b002b002b002a002a002a00290028,0x3b003b003a003a003900380037003600350035003400330032003200310030,0x460046004500450044004300430042004100410040003f003e003d003c003c,0x52005100510050004f004f004e004d004d004c004b004a0049004800480047,0x5c005b005b005a005900590058005700570056005500550054005400530053,0x670066006600650064006300620062006100610060005f005f005e005d005d,0x730073007200710070006f006f006e006d006d006c006c006b006a00690068,0x7f007e007d007c007c007b007b007a00790079007800770077007600750074,0x8400840084008400830083008300830082008200820082008100810080007f,0x89008900880087008700870086008600860086008600860085008400840084,0x92009100900090008f008e008d008d008d008c008c008b008b008b008a008a,0x9e009d009c009b009a009a0099009800970096009500950094009400930093,0xaa00a900a800a700a700a600a500a400a300a200a200a100a000a0009f009f,0xb700b600b500b400b300b200b100b100b000af00ae00ae00ad00ad00ac00ab,0xc200c100c000c000bf00bf00be00bd00bd00bc00bb00bb00ba00ba00b900b8,0xca00c900c900c800c800c700c700c600c600c500c500c400c400c300c300c2,0xd300d200d200d100d100d000d000cf00cf00ce00ce00cd00cc00cc00cb00ca,0xdc00db00da00da00d900d900d900d800d800d800d700d600d600d500d500d4,0xe200e200e200e100e000e000df00df00df00de00de00de00dd00dd00dd00dc,0xea00ea00e900e900e800e700e600e600e600e500e500e400e300e300e300e2,0xf300f300f200f200f100f100f000ef00ee00ed00ed00ec00ec00eb00eb00ea,0x10000ff00fe00fe00fd00fd00fc00fb00fa00fa00f900f800f700f600f500f4,0x10e010d010c010b010a010a0109010801070107010601050104010301020101,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x129012801270126012601250125012401230122012101200120011f011e011d,0x1310131013101300130012f012e012e012e012d012d012d012c012c012b012a,0x135013501340134013401340134013301330132013201320132013201320131,0x13d013c013b013b013a01390139013801380138013701370137013701360135,0x148014701460145014401440143014201410140013f013f013f013e013e013d,0x15301530152015101510150014f014e014e014d014d014c014b014a01490148,0x15e015e015d015c015c015b015a015a01590158015801570157015601550154,0x16801680167016601660165016501650164016301620162016101600160015f,0x1740173017301720171017101700170016f016e016d016c016b016b016a0169,0x183018201810180017f017e017e017d017c017b017a01790178017701760175,0x18c018b018a018a018901880188018701870187018601860185018501840184,0x1900190019001900190018f018f018e018e018e018e018e018d018d018d018c,0x193019201920192019201910191019101910191019101900190019001900190,0x19c019b019a019a019901980198019701970196019601950195019501940193,0x1a501a401a401a301a301a201a201a101a101a001a0019f019f019e019d019c,0x1b301b201b101b001af01ae01ad01ac01ac01ab01aa01a901a801a701a601a5,0x1bd01bc01bb01bb01ba01ba01ba01b901b801b801b701b601b501b501b401b4,0x1c801c801c701c701c601c501c501c401c301c201c101c001c001bf01be01be,0x1d401d301d201d201d101d001cf01cf01ce01ce01cd01cc01cb01ca01ca01c9,0x1de01dd01dc01dc01db01da01da01d901d901d901d801d801d701d601d501d5,0x1e701e701e601e601e501e401e401e301e301e201e101e101e101e001df01de,0x1ee01ed01ec01ec01ec01ec01eb01eb01eb01ea01ea01ea01e901e801e801e7,0x1f201f201f101f101f101f001f001f001ef01ef01ef01ef01ef01ee01ee01ee,0x1fb01fa01f901f901f801f801f701f701f601f501f501f401f401f301f301f3,0x20602060205020402030202020102010200020001ff01fe01fd01fc01fc01fb,0x21202120211021102100210020f020e020d020c020b020b020a020902080207,0x220021f021e021d021c021c021b021a021a0219021802170216021502140213,0x22b022a02290229022802280227022702260225022402230222022202210221,0x2350234023202330232023002310230022f022f022e022e022d022d022c022c,0x23c023b023a023a023a02390239023902380238023802370236023602360236,0x2420242024102410241024002400240023f023f023f023e023e023e023d023c,0x24c024b024b024a024902490248024702470247024602450245024402440243,0x25602560255025502540253025202510250024f024f024e024e024d024d024d,0x2610260025f025f025e025e025d025c025c025b025b025a0259025802570257,0x26b026b026a02690268026802670266026602650264026302620261]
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

def localPhase1 : Phase := ⟨219,37,416,16⟩
def refs1 : Array ℕ := #[0x2750274027302730272027102710270026f026f026e026d005200520053026c,0x2800280027f027f027e027d027d027c027c027b027a02790278027802770276,0x28a028a028a0289028902880287028702860285028402830282028202810281,0x29002900290028f028f028f028e028e028e028e028d028d028c028b028b028b,0x292029202920292029202910291029102910291029102910291029102910291,0x299029802980298029702970297029602950295029502940294029402930292,0x2a502a502a402a402a302a202a102a0029f029f029e029d029c029c029b029a,0x460046004500450044004300430042004100410040003f003e02a702a602a6,0x52005100510050004f004f004e004d004d004c004b004a0049004800480047,0x2a8005b005b005a005900590058005700570056005500550054005400530053,0x6702b202b202b102b002af02ae02ae02ad02ad02ac02ab02ab02aa02a902a9,0x730073007200710070006f006f006e006d006d006c006c006b006a00690068,0x7f007e007d007c007c007b007b007a00790079007800770077007600750074,0x8400840084008400830083008300830082008200820082008100810080007f,0x890089008800880088008802b3008600860086008600860085008400840084,0x2b4009100900090008f008e008d008d008d008c008c008b008b008b008a008a,0x9e009d009c009b009a009a00990098009702b802b702b702b602b602b502b5,0xaa00a900a800a700a702bf02be02bd02bc02bb02bb02ba02b900a0009f009f,0xb700b702c702c602c502c402c302c302c202c102c000ae00ad00ad00ac00ab,0x2cf02ce02cd02cd02cc02cc02cb02ca02ca02c902c800bb00ba00ba00b900b8,0xcb02d402d402d302d302d202d202d102d102d002d000c400c400c300c302cf,0x2da02d902d902d802d802d702d702d602d602d502d500cd00cc00cc00cb00cb,0xdc00dc02df02df02de02de02de02dd02dd02dd02dc02db02db00d500d500d5,0x2e502e502e502e402e302e302e202e202e202e102e102e102e002e002e000dc,0x2ed02ed02ec02ec02eb02ea02e902e902e902e802e802e702e602e602e602e5,0x2f502f502f402f402f302f302f202f202f102f002f002ef02ef02ee02ee02ed,0x301030002ff02ff02fe02fe02fd02fc02fb02fb02fa02fa02f902f802f702f6,0x30f030e030d030c030b030a0309030803070307030603050304030303020302,0x31d031c031b031a031903180317031603150315031403130312031103100310,0x32a0329032803270327032603260325032403230322032103210320031f031e,0x33003300330032f032f032f032e032e032e032d032d032d032c032c032b032b,0x335033503340333033303330333033203320331033103310331033103310330,0x33c033b033a033a033903390339033803380337033603360336033603350335,0x3470346034503440343034203410340033f033f033e033e033e033d033d033c,0x3520352035103500350034f034e034d034d034c034c034b034a034903480347,0x35d035d035c035b035b035a0359035903580357035703560356035503540353,0x368036803670366036603650365036503640363036203610360035f035f035e,0x1740173017301720171017101700170016f016e016d016d036b036b036a0369,0x370036f036e036d036c017e017e017d017c017b017a01790178017701760175,0x37a037903780378037703760376037503750375037403730372037203710371,0x37b037b037b037b037b037b037b01930193019301930193019501950195037a,0x37e037d037d037d037d037c037c037c037c037c037c037b037b037b037b037b,0x3870386038503850384038303830382038203810381038003800380037f037e,0x390038f038f038e038e038d038d038c038c038b038b038a038a038903880387,0x39e039d039c039b039a03990398039703970396039503940393039203910390,0x3a803a703a603a603a503a503a503a403a303a303a203a103a003a0039f039f,0x3b303b303b203b203b103b003b003af03ae03ad03ac03ab03ab03aa03a903a9,0x3bf03be03bd03bd03bc03bb03ba03ba03b903b903b803b703b603b503b503b4,0x3cb03ca03c903c803c703c603c603c503c503c503c403c403c303c203c103c0,0x3d303d303d203d203d103d003d003cf03cf03cf03ce03ce03ce03cd03cc03cb,0x3d903d903d803d803d803d803d703d703d703d603d603d503d403d403d403d3,0x3de03dd03dc03dc03dc03db03db03db03da03da03da03da03da03d903d903d9,0x3e703e603e503e403e303e303e203e203e103e103e103e003e003df03df03df,0x3f203f203f103f003ef03ee03ed03ed03ec03ec03eb03ea03e903e803e803e7,0x3ff03ff03fe03fe03fd03fc03fb03fa03f903f803f703f703f603f503f403f3,0x40e040d040c040b040a04090408040704070406040504040403040204010400,0x41a0419041804180417041604150415041404130412041104100410040f040f,0x4240424042304220421041f0420041f041e041e041d041d041c041c041b041b,0x42b042a04290429042904280428042804270427042704260425042504250425,0x4310431043004300430042f042f042f042e042e042e042d042d042d042c042b,0x43b043a043a0439043804380437043604360435043404340434043304330432,0x4440444044304430442044104400440043f043e043e043d043d043c043c043c,0x450044f044e044e044d044d044c044b044b044a044a04490448044704460445,0x26c026c045a045a045904580457045704560455045504540453045204510450]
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

def localPhase2 : Phase := ⟨219,37,432,16⟩
def refs2 : Array ℕ := #[0x2750274027302730272027102710270026f026f026e026d0052005200530054,0x2800280027f027f027e027d027d027c027c027b027a02790278027802770276,0x45b045b045b0289028902880287028702860285028402830282028202810281,0x29002900290029002900290045f045f045f045f045e045e045d045c045c045c,0x292029202920292029202910291029102910291029102910291029102910291,0x299029802980298029702970297029602950295029502940294029402930292,0x3b003b003a003a003900380037003600350035003400330032029c029b029a,0x460046004500450044004300430042004100410040003f003e003d003c003c,0x52005100510050004f004f004e004d004d004c004b004a0049004800480047,0x5c005b005b005a005900590058005700570056005500550054005400530053,0x670066006600650064006300620062006100610060005f005f005e005d005d,0x4600073007200710070006f006f006e006d006d006c006c006b006a00690068,0x7f007f046a0469046904680468046704660466046504640464046304620461,0x46c046c046c046c046b046b046b00830082008200820082008100810080007f,0x46e0089008800880088008802b302b302b302b302b302b3046d046c046c046c,0x2b40476047504750474047304720472047204710471047004700470046f046f,0x4810480047f047e047d047d047c047b047a047904780478047702b602b502b5,0x4890488048704860486048504840483040a040b040b02ba02b902b904820482,0x4930493049204910490048f048e048e03fd048d03fe02c0048c048c048b048a,0x49e049d049c049c049b049b049a049904990498049702c80496049604950494,0x4a604a504a504a404a404a304a304a204a204a104a104a004a0049f049f049e,0x4af04ae04ae04ad04ad04ac04ac04ab04ab04aa04aa04a904a804a704a604a6,0x4b804b804b704b604b504b504b504b404b404b404b304b204b204b104b104b0,0x4bf04bf04bf04be04bd04bc04bb04bb04bb04ba04ba04ba04b904b904b904b8,0x4c704c704c604c604c504c404c304c304c304c204c204c104c004c004c004bf,0x4d004cf04ce04ce04cd04cd04cc04cc04cb04ca04ca04c904c904c804c804c7,0x4dd04dc04db04db04da04d904d804d704d604d604d504d504d404d304d204d1,0x4ea04e904e804e704e604e604e504e404e304e304e204e104e004df04de04de,0x4f904f804f704f604f504f404f304f204f104f104f004ef04ee04ed04ec04eb,0x5060505050405030503050205020501050004ff04fe04fd04fd04fc04fb04fa,0x50d050d050d050c050c050c050b050b050b050a050a050a0509050905080507,0x511051105100510051005100510050f050f050e050e050e050e050e050e050d,0x519051805170517051605150515051405140514051305130513051305120511,0x52405230522052105200520051f051e051d051c051b051b051b051a051a0519,0x52f052f052e052d052d052c052b052a052a0529052905280527052605250524,0x53a053a05390538053805370536053605350534053405330533053205310530,0x36803680367036603660365036503650364036303620362053d053c053c053b,0x54105400540053f053e017101700170016f016e016d016d036b036b036a0369,0x550054f054e054d054c054b054b054a05490548054705460545054405430542,0x558055705560556019905550555055405540554055305530552055205510551,0x55b037c037c037c037c037c037c037d037d037d037d055a0559055905590558,0x55d055d055d055d055d055c055c055b055b055b055b055b055b055b055b055b,0x5640563050a050a0562050b050b050c050c0561056105600560055f055e055d,0x5670566056604fe04fe05650565050205020503050305050505050605070564,0x5740573057205710570056f056e056d056d056c056b056a056904f805680567,0x57c04e1057b057b057a04e304e304e505790579057805770576057605750575,0x5870587058605860585058405840583058205810580057f057f057e057d057d,0x5940593059205910590058f058e058e058d058d058c058b058a058905890588,0x59e059d059c059c059b059a059a059905990599059805980597059605950595,0x5a705a705a605a605a505a405a405a305a305a305a205a105a105a0059f059e,0x5ae05ad05ac05ac05ac05ac05ab05ab05ab05aa05aa05aa05a905a805a805a7,0x5b305b305b205b105b105b005b005b005af05af05af05af05af05ae05ae05ae,0x5bc05bb05ba05ba05b905b805b705b705b605b605b605b505b505b405b405b4,0x5c705c705c605c505c405c305c205c205c105c105c005bf05be05bd05bd05bc,0x48c048c02c002c002c203fd048e05cb048f04900492049205ca049405c905c8,0x2b902ba05ce02bb02bc040a048304850485048605cd0487048805cc048a048b,0x5d505d405d304180417041705d205d205d1047e05d0048005cf05cf04820482,0x4240424042305dc042305da05db05da05d905d905d805d805d705d705d605d6,0x42c05e205e105e105e105e005e005e005df05df05df05de05dd05dd05dd0425,0x5e605e605e505e505e505e405e405e405e3042e042e042d042d042d042c042c,0x43b043a043a043904380438043704360436043605e905e905e905e805e805e7,0x5f205f205f105f105f005ef05ee05ee05ed05ec05ec05eb05eb05ea05ea043c,0x450044f044e044e044d044d044c044b044b044a044a04490448044704460446,0x54005405fc05fc05fb05fa05f905f905f805f705f705f605f505f405f30450]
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

def localPhase3 : Phase := ⟨219,37,448,16⟩
def refs3 : Array ℕ := #[0x2750274027302730272027102710270026f026f026e026d0052005200530054,0x5fe05fe05fd027f027e027d027d027c027c027b027a02790278027802770276,0x45b045b045b0607060706060605060506040603060206010600060005ff05ff,0x29002900290029002900290045f045f045f045f045e045e045d045c045c045c,0x292029202920292029202910291029102910291029102910291029102910291,0x2f002e002e002e002d002d002d002c002b002b002b002a002a029402930292,0x3b003b003a003a003900380037003600350035003400330032003200310030,0x460046004500450044004300430042004100410040003f003e003d003c003c,0x608005100510050004f004f004e004d004d004c004b004a0049004800480047,0x5c06100610060f060e060e060d060c060c060b060a060a026c026c06090609,0x6110066006600650064006300620062006100610060005f005f005e005d005d,0x4600460061c061b061a06190619061806170617061606160615061406130612,0x61f061f061e061d061d05de05de046704660466046504640464046304620461,0x623046c046c046c046b046b046b046b0622062206220622062106210620061f,0x46e046e06260626062606260625062506250625062506250624062306230623,0x62e062d062c062c062b062a06290629062906280628062706270470046f046f,0x6370411063604130635063506340633063206310630047804770477062f062f,0x63a0403040404060406040706390408040906380638040d040e040e040f040f,0x63e063e03f7063d03f803f903fb03fb03fc063c063b03fe03ff03ff04000401,0x6480647064606460645064506440643064306420641049706400640063f03f5,0x650064f064f064e064e064d064d064c064c064b064b064a064a064906490648,0x659065806580657065706560656065506550654065406530652065206510650,0x661066106600660065f065e065e065d065d065d065c065b065b065a065a065a,0x667066706670666066506650664066406640663066306630662066206620661,0x6710670066f066f066e066d066c066c066c066b066b066a0669066806680667,0x67a067a06790679067806770676067606750674067406730673067206720671,0x6870686068506850684068406830682068106810680067f067e067d067c067b,0x69206910690068f068e068d03a4068c03a503a503a603a7068b068a06890688,0x6a00392069f069e069d069c069b069a06990698069706960695069406930693,0x38906a806a7038b038b038c038c06a6038d06a5038e06a406a406a306a206a1,0x6aa06aa06aa03820382038206a906a906a90385038503850387038703880388,0x6af06af06ae06ae06ae06ad06ad06ac06ac06ab06ab06ab06ab06ab06ab06aa,0x6b606b506b406b406b306b306b306b206b206b106b006b006b006b006af06af,0x6c106c006bf06be06bd06bc06bb06ba06b906b906b806b806b806b706b706b6,0x6cc06cc06cb06ca06ca06c906c806c706c706c606c606c506c406c306c206c1,0x53a053a05390538053805370536053605350534053406d006d006cf06ce06cd,0x16801680167016601660365036503650364036303620362053d053c053c053b,0x6d806d706d706d606d506d506d406d406d306d206d1016c016b016b016a0169,0x6e706e606e506e406e306e206e206e106e006df06de06dd06dc06db06da06d9,0x6aa06f006ef06ef06ee06ed06ed06ec06ec06ec06eb06ea06e906e906e806e8,0x55c055c055c055c055c055c055c037e037e037e037e037e03800380038006aa,0x6f306f206f206f206f206f106f106f106f106f106f106f106f1055c055c055c,0x32c06f9032d032d06f806f706f7032f032f06f606f606f506f506f506f406f3,0x6fc06fb06fb03220322032403240326032606fa06fa03290329032a032b032c,0x709070807070706070507040703070207020701070006ff06fe031c06fd06fc,0x70f0305030603060307030703070309070e070e070d070c070b070b070a070a,0x71c071c071b071a071907180718071707160715071407130713071207110710,0x72907280727072707260725072407230722072207210720071f071e071e071d,0x734073307320732073107300730072f072f072f072e072d072c072b072a072a,0x73d073c073b073b073a07390739073807380738073707370737073607350734,0x74307430742074107410741074007400740073f073f073f073e073e073e073d,0x747074707460746074607450745074507440744074407440744074307430743,0x74f074e074d074d074c05b9074b074b074a074a074a07490749074807480748,0x75a075a0759075807570756075507550754075407530752075107500750074f,0xad00ad00ae00ae00b002c202c3075e02c402c502c702c7075d00b8075c075b,0xa000a1076102bb02bc02bc02bd02bf02bf00a7076000a800a9075f00ab00ac,0x5d505d405d305d307660766076507650764009b0763009d07620762009f009f,0x76f076f076d076e076d076b076c076b076a076a0769076907680768076705d6,0x7730772077107710771077007700770046705df05df05de05dd05dd05dd05dd,0x5e605e605e505e505e505e405e405e405e305e305e307740774077407730773,0x77c077b077b077a0779077907780777077707770776077607760775077505e7,0x5f205f205f105f105f005ef05ee05ee05ed05ec05ec05eb05eb05ea05ea05ea,0x78707860785078507840784078307820782078107810780077f077e077d0446,0x54005405fc05fc05fb05fa05f905f905f805f705f705f605f505f405f30787]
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

def localPhase4 : Phase := ⟨256,37,384,32⟩
def refs4 : Array ℕ := #[0xc000a078b0009078a00070007078900050005000400030788000200010000,0x7910016079007900014078f0013078e0012078d00100010000e000e078c000c,0x20002000200793001f001e001e001d001c001c001a001a0018001807920017,0x794079407940794079407940024002400240024002300220022002100210021,0x29002900290029002900280028002800280028002800280028002800280795,0x79a079a079a002f07990799079807980797079707970797002b002b07960796,0x7a207a107a007a0079f079f079e079e079d079d079d079c079c079c079b079b,0x7ad07ad07ac07ac07ab07aa07a907a807a707a607a507a507a407a407a307a3,0x52005100510050004f004f004e07b207b207b1004b004b07b007af07af07ae,0x7b307b107b107b2004e004e0058005700570056005500550054005400530053,0x7bf07be07bd07bc07bc07bb07ba07ba07b907b807b707b607b607b507b407b4,0x7ca07c907c907c807c707c607c507c507c407c307c207c207c107c107c007bf,0x7d407d307d307d207d107d107d1007c07d007d007cf07ce07cd07cd07cc07cb,0x85008500850085008500850084008400840084008300830083008307d407d4,0x8900890088008707d707d707d607d607d607d607d607d607d507d507d50085,0x92009100900090008e008e008d008d07d9008c008c008b07d807d800890089,0x9e009d009c009b0764009a00990098009707da009500950094009400930093,0xaa00a900a800a700a707dc00a500a500a307db00a2076100a000a0009f009f,0xb700b600b400b400b307de00b107dd00b000af00ae00ae00ad00ad00ac00ab,0x7e607e507e407e407e307e300be07e207e207e100bb00bb07e007e000b907df,0x7ee07ed07ed07ec07ec07eb07eb07ea07ea07e907e907e807e807e707e707e6,0x7f607f507f407f407f407f307f307f307f207f107f107f107f007f007ef07ee,0x7fb07fa07fa07fa07f907f900db00db00db00da00da07f807f707f707f707f6,0x80108010801080007ff07ff07ff07ff07fe07fd07fd07fc07fc07fc07fb07fb,0x80b080b080a0809080808070806080608060805080508040803080308030802,0x81508150814081408130813081208110810080f080f080e080d080c080c080b,0x81b00ff00fe081a00fd00fd081900fb0818081800f900f8081700f500f50816,0x10e010d010c010b010a010a0109010801070107010601050104010301020101,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x129012801270126012601250125012401230122012101200120011f011e011d,0x82008200820081f081f081e081d081d081d012d081c081c012c012c012b012a,0x824082408230823082301350135013501350822082208210821082108210820,0x82a082908280828082808270827082608260826082608250825082501380824,0x8360835083408330832083208310830082f082e082d082c082c082b082b082b,0x8410840083f083e083e083d083d083c083b083a083a08390839083808370836,0x15e015e015d015c015c08490848084808470846084608450844084308420842,0x16801680167084a01660165016501650164016301620162016101600160015f,0x85308520852085108500850084f084f016f084e084d016c084c016b016a084b,0x85c085b085b085a085a0859085908580857017c0856017a0855017808540176,0x18d0862018b018b0861018901890860085f085f085e085e085d085d085c085c,0x1900190019001900190018f018f018e018e018e018e018e0863018d018d018d,0x193019201920192019201910191019101910191019101900190019001900190,0x19c019c019a019a019901980198019701970196019601950195019501940193,0x1a5086901a4086801a308670867086608660865086508640864019e019e019c,0x86e086d01b101b101af01af01ad086c01ac086b01aa01aa01a801a801a6086a,0x1bd01bc01bb01bb01ba01ba01ba01b901b801b801b701b6087001b5086f01b4,0x876087608750875087408730873087201c201c201c101c001c001bf08710871,0x882088108800880087f087f087e087e087d087d087c087b087a087908780877,0x88a088a08890889088908880888088708860886088508850884088408830883,0x89108910891089108900890088f088f01e5088e088d088c088c088c088b088b,0x89608950894089408940894089308930893089301ec01ec01ec089208920892,0x89c089c089b089a089a08990899089908980898089708970897089608960896,0x1fb08a301f901f908a208a208a108a108a0089f089f089e089e089d089d089d,0x20602060205020402030202020102010200020001ff01fe01fd01fc01fc01fb,0x21202120211021102100210020f020e020d020c020b020b020a020902080207,0x220021e021e021d021c021c08a4021a021a0219021802170216021402140213,0x8ac08ab08aa08aa08a908a9022708a808a70224022408a60222022208a508a5,0x8b408b308b208b208b208b108b108b108b008b008af08af08ae08ae08ad08ad,0x8ba08ba08b908b908b908b908b808b808b708b708b608b608b508b508b508b5,0x8be08bd08bd08bd08bc08bc02420242024202410241024102400240024008bb,0x8c708c708c608c508c508c508c408c408c308c308c208c108c008c008bf08bf,0x8d108d108d008d008cf08cf08ce08cd08cc08cc08cb08ca08ca08c908c808c8,0x8dc08db08da08da08d908d808d708d608d608d508d508d408d308d308d208d2,0x26b026b08e10269026808e008df0266026608de08dd0263026208dc]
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

def localPhase5 : Phase := ⟨256,37,416,16⟩
def refs5 : Array ℕ := #[0x276027408e5027308e40271027108e3026f026f026e026d08e200520053026c,0x8eb028008ea08ea027e08e9027d08e8027c08e7027a027a0278027808e60276,0x28a028a028a08ed028902880288028702860286028402840282028208ec0281,0x8ef08ef08ef08ee08ee08ee028e028e028e028e028d028c028c028b028b028b,0x293029302930293029302920292029202920292029202920292029202920292,0x8f408f408f4029908f308f308f208f208f108f108f108f10295029508f008f0,0x8fc08fb08fa08fa08f908f908f808f808f708f708f708f608f608f608f508f5,0x7ad07ad07ac07ac07ab07aa07a907a807a707a607a507a507a408fe08fd08fd,0x52005100510050004f004f004e07b207b207b1004b004b07b007af07af07ae,0x8ff07b107b107b2004e004e0058005700570056005500550054005400530053,0x7bf07a70908090709070906090509050904090309020901090107af09000900,0x7ca07c907c907c807c707c607c507c507c407c307c207c207c107c107c007bf,0x7d407d307d307d207d107d107d1007c07d007d007cf07ce07cd07cd07cc07cb,0x85008500850085008500850084008400840084008300830083008307d407d4,0x89008900880088090a090a090907d607d607d607d607d607d507d507d50085,0x2b4009100900090008e008e008d008d07d9008c008c008b07d807d800890089,0x9e009d009c009b0764009a009900980097009702b702b702b602b602b502b5,0xaa00a900a800a700a7090c02be02be02bc090b02bb05ce02b900a0009f009f,0xb700b702c602c602c5075e02c3090d02c202c102c000ae00ad00ad00ac00ab,0x9130912091109110910091002cb090f090f090e02c800bb07e007e000b907df,0x7ef091809180917091709160916091509150914091407e807e807e707e70913,0x91e091d091c091c091c091b091b091b091a0919091907f107f007f007ef07ef,0x7fb00de00de00de00dd00dd00dc00dc00dc02df02df0920091f07f707f7091e,0x9260926092608010925092509250925092409230923092209220922092107fb,0x92f092f092e092d092c0808092b092b092b092a092a09290928092809280927,0x93809380937093709360936093509350934093309330932093109300930092f,0x93e030002ff093d02fe02fe093c02fc093b093b02fa02fa093a02f702f70939,0x30f030e030d030c030b030a0309030803070307030603050304030303020302,0x31d031c031b031a031903180317031603150315031403130312031103100310,0x32a0329032803270327032603260325032403230322032103210320031f031e,0x94209420942094109410941094009400940032d093f093f032c032c032b032b,0x337033703360137013701360136013601360944094409430943094309430942,0x94a0949094809480948033b033b094709470946094609450945094503370337,0x9570956095509540953095209510950094f094f094e094d094d094c094c094b,0x96209610960095f095f095e095e095d095c095b095b095a095a095909580957,0x35d035d035c035b035b096b096a096a09690968096809670966096509640963,0x36803680367096c036603650365036503640363036203610360035f035f035e,0x85308520852085108500850084f084f016f084e084d016d096e036b036a096d,0x97109700970096f096f0859085908580857017c0856017a0855017808540176,0x195097803790379097703770377097609750975097409730972097209710971,0x37b037b037b037b037b037b037b019301930193019301930194019501950195,0x37e037d037d037d037d037c037c037c037c037c037c037b037b037b037b037b,0x3870387038503850384038303830382038203810381038003800380037f037e,0x390097e038f097d038e097c097c097b097b097a097a09790979038903890387,0x9830982039c039c039a039a039809810397098003950395039303930391097f,0x3a803a703a603a603a503a503a503a403a303a303a203a1098503a00984039f,0x98b098b098a098a098909880988098703ad03ad03ac03ab03ab03aa09860986,0x99609960995099509940994099309930992099209910990098f098e098d098c,0x9a009a0099f099e099e099d099d099c099b099b099a099a0999099909980997,0x3d503d503d503d509a709a709a609a509a409a409a309a209a209a209a109a1,0x9ac09ac09ab09ab09ab09ab09aa09aa09aa09aa03d809a909a909a809a809a8,0x9b309b209b109b009b009af09af09af09ae09ae09ad09ad09ad09ac09ac09ac,0x3e709b903e503e409b809b809b709b709b609b609b609b509b509b409b409b4,0x3f203f203f103f003ef03ee03ed03ed03ec03ec03eb03ea03e903e803e803e7,0x3ff03ff03fe03fe03fd03fc03fb03fa03f903f803f703f703f603f503f403f3,0x40e040c040c040b040a04090639040704070406040504040403040104010400,0x41909c109c009c009bf09be041509bd09bc0412041209bb0410041009ba09ba,0x9c909c909c809c709c709c609c609c609c509c509c409c409c309c309c209c2,0x9cf09cf09ce09ce09ce09ce09cd09cd09cc09cc09cb09cb09ca09ca09ca09ca,0x9d309d209d209d209d109d1043104310431043004300430042f042f042f09d0,0x9dc09dc09db09da09da09da09d909d909d809d709d609d609d509d509d409d4,0x9e509e509e409e409e309e309e209e209e109e109e009df09df09de09dd09dd,0x9f109f009ef09ef09ee09ed09ec09eb09eb09ea09ea09e909e809e809e709e6,0x26c026c045a045a09f50458045709f409f30455045509f204520452045109f1]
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

def localPhase6 : Phase := ⟨256,37,432,16⟩
def refs6 : Array ℕ := #[0x276027408e5027308e40271027108e3026f026f026e026d08e2005200530054,0x8eb028008ea08ea027e08e9027d08e8027c08e7027a027a0278027808e60276,0x45b045b045b08ed028902880288028702860286028402840282028208ec0281,0x8ef08ef08ef08ef08ef08ef045f045f045f045f045e045d045d045c045c045c,0x293029302930293029302920292029202920292029202920292029202920292,0x8f408f408f4029908f308f308f208f208f108f108f108f10295029508f008f0,0x7a207a107a007a0079f079f079e079e079d079d079d079c079c08f608f508f5,0x7ad07ad07ac07ac07ab07aa07a907a807a707a607a507a507a407a407a307a3,0x52005100510050004f004f004e07b207b207b1004b004b07b007af07af07ae,0x7b307b107b107b2004e004e0058005700570056005500550054005400530053,0x7bf07be07bd07bc07bc07bb07ba07ba07b907b807b707b607b607b507b407b4,0x9f607c907c907c807c707c607c507c507c407c307c207c207c107c107c007bf,0x7d40080008009fe09fd09fd09fd046909fc09fc09fb09fa09f909f909f809f7,0x46d046d046d046d046d046d046c008400840084008300830083008307d407d4,0x46e008900880088090a090a09090909090909090909090909ff09ff09ff046d,0x2b404760475047504730473047204720a010471047104700a000a00046e046e,0x4810480047f047e05d1047d047c047b047a047a04780478047702b602b502b5,0x48904880487048604860a0304840484040a0a02040b05ce02b902b904820482,0x493049304910491049005cb048e0a0403fd048d03fe02c0048c048c048b048a,0xa0c0a0b0a0a0a0a0a090a09049a0a080a080a07049702c80a060a0604950a05,0xa140a130a130a120a120a110a110a100a100a0f0a0f0a0e0a0e0a0d0a0d0a0c,0xa1c0a1b0a1a0a1a0a1a0a190a190a190a180a170a170a170a160a150a140a14,0xa2004ba04ba02e102e002e00a1f0a1f0a1f04b604b60a1e0a1d0a1d0a1d0a1c,0xa260a260a260a260a250a240a240a240a230a220a220a210a210a210a200a20,0xa2f0a2f0a2e0a2d0a2c0a2c0a2b0a2b0a2b0a2a0a2a0a290a280a280a280a27,0xa390a380a370a370a360a360a350a350a340a330a330a320a310a300a300a2f,0xa3f04dc04db0a3e04da04d90a3d04d70a3c0a3c04d504d50a3b04d204d20a3a,0x4ea04e904e804e704e604e604e504e404e304e304e204e104e004df04de04de,0x4f904f804f704f604f504f404f304f204f104f104f004ef04ee04ed04ec04eb,0x5060505050405030503050205020501050004ff04fe04fd04fd04fc04fb04fa,0xa420a420a420a410a410a41056205620562050a0a400a400509050905080507,0x33803380a450a450a4505110511051105110a440a440a430a430a430a430a42,0xa4b0a4a0a490a490a490a480a480a470a470a470a470a460a460a4605140338,0xa570a560a550a540a530a530a520a510a500a4f0a4e0a4d0a4d0a4c0a4c0a4c,0xa620a610a600a5f0a5f0a5e0a5e0a5d0a5c0a5b0a5b0a5a0a5a0a590a580a57,0x53a053a0539053805380a6a0a690a690a680a670a670a660a650a640a630a63,0x36803680367096c03660365036503650364036303620362053d053c053c053b,0xa6e0a6d0a6d0a6c0a6b0850084f084f016f084e084d016d096e036b036a096d,0xa780a770a770a760a760a750a750a740a7305490a720a710a7005450a6f0543,0x5590a7e055705570a7d019901990a7c0a7b0a7b0a7a0a7a0a790a790a780a78,0x55b037c037c037c037c037c037c037d037d037d037d055a0a7f055905590559,0x55d055d055d055d055d055c055c055b055b055b055b055b055b055b055b055b,0x5640509050a050a0562050b050b050c050c0561056105600560055f055e055d,0x5670a8405660a8304fe0a820a820a810a810a800a8005040504050605060564,0xa8a0a890572057205700570056e0a88056d0a87056b0a860569056905680a85,0x57c04e1057b057b057a04e304e304e505790579057805770a8c05760a8b0575,0xa920a920a910a910a900a8f0a8f0a8e058105810580057f057f057e0a8d0a8d,0xa9d0a9d0a9c0a9b0a9a0a9a0a990a990a980a980a970a970a960a950a940a93,0xaa50aa50aa40aa40aa40aa30aa30aa20aa10aa10aa00aa00a9f0a9f0a9e0a9e,0x3d603d603d603d60aaa0aaa0aa90aa905a505a50aa80aa70aa70aa70aa60aa6,0xaae0aad0aac0aac0aac0aac0aab0aab0aab0aab05ac05ac05ac03d703d703d7,0xab40ab40ab30ab20ab20ab10ab10ab10ab00ab00aaf0aaf0aaf0aae0aae0aae,0x5bc0abb05ba05ba0aba0ab90ab80ab80ab70ab70ab70ab60ab60ab50ab50ab5,0x5c705c705c605c505c405c305c205c205c105c105c005bf05be05bd05bd05bc,0x48c048c02c002c002c203fd048e05cb048f04900492049205ca049405c905c8,0x2b905ce05ce02bb02bc040a048404850485048605cd04870488048a048a048b,0x5d40ac10ac009c009bf09bf05d20abf0abe05d005d00abd05cf05cf0abc0abc,0x9c909c909c809c809c80ac60ac60ac60ac50ac50ac40ac40ac30ac30ac20ac2,0x42e042e0acb0acb0acb0acb0aca0aca0ac90ac90ac80ac80ac70ac70ac709ca,0xace0acd0acd0acd0acc0acc05e605e605e6043004300430042f042f042f042f,0x9dc09dc09db09da09da09da09d909d909d809d80ad10ad10ad00ad00acf0acf,0xada0ada0ad90ad90ad80ad80ad70ad70ad60ad60ad50ad40ad40ad30ad209dd,0x9f109f009ef09ef09ee09ed09ec09eb09eb09ea09ea09e909e809e809e709e7,0x54005405fc05fc0ade05fa05f90add0adc05f705f70adb05f405f405f309f1]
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

def localPhase7 : Phase := ⟨256,37,448,16⟩
def refs7 : Array ℕ := #[0x276027408e5027308e40271027108e3026f026f026e026d08e2005200530054,0xae005fe0adf08ea027e08e9027d08e8027c08e7027a027a0278027808e60276,0x45b045b045b0ae206070606060606050604060406020602060006000ae105ff,0x8ef08ef08ef08ef08ef08ef045f045f045f045f045e045d045d045c045c045c,0x293029302930293029302920292029202920292029202920292029202920292,0x79a079a079a002f07990799079807980797079707970797002b029508f008f0,0x7a207a107a007a0079f079f079e079e079d079d079d079c079c079c079b079b,0x7ad07ad07ac07ac07ab07aa07a907a807a707a607a507a507a407a407a307a3,0x608005100510050004f004f004e07b207b207b1004b004b07b007af07af07ae,0x7b30ae50ae50ae40ae30ae3060d060c060c060b060a060a026c026c06090609,0xae607be07bd07bc07bc07bb07ba07ba07b907b807b707b607b607b507b407b4,0x9f60af00af00aef0aee0aed0aec0aec0aeb0aea0ae90ae90ae80ae80ae70ae6,0xaf3062006200af20af10af10af1046909fc09fc09fb09fa09f909f909f809f7,0x624046d046d046d046d046d046c046c046c046c046b046b046b046b0af30af3,0x46e046e062606260af60af60af50af50af50af50af50af50af40af40af40624,0x62e062d062c062c062a062a062906290af80628062806270af70a00046e046e,0x6370411063604130414063506340633063206320630047804770477062f062f,0x63a04030404040604060afa0639063904090af90638040c040e040e040f040f,0x63e063e063d063d03f803fa03fb0afb03fc063c063b03fe03ff03ff04000401,0xb030b020b010b010b000b0006440aff0aff0afe064104970afd0afd063f0afc,0xb0b0b0a0b0a0b090b090b080b080b070b070b060b060b050b050b040b040b03,0xb140b130b120b110b110b100b100b100b0f0b0e0b0e0b0e0b0d0b0d0b0c0b0b,0xb17066306630663066204b904b804b804b804b704b70b160b150b150b150b14,0xb1c0b1c0b1c0b1c0b1b0b1b0b1b0b1b0b1a0b190b190b180b180b180b170b17,0xb270b260b250b240b230b230b220b220b220b210b210b200b1f0b1e0b1e0b1d,0xb310b310b300b300b2f0b2e0b2d0b2d0b2c0b2b0b2b0b2a0b290b280b280b27,0xb37068606850b36068406840b3506820b340b340680067f0b33067c067c0b32,0x69206910690068f068e068d03a4068c03a503a503a603a7068b068a06890688,0x6a00392069f069e069d069c069b069a06990698069706960695069406930693,0x38906a806a7038b038b038c038c06a6038d06a5038e06a406a406a306a206a1,0xb3b0b3b0b3b0b3a0b3a0b3a0b390b390b3903850b380b380387038703880388,0x6b106b106b006b006b005120512051205120b3d0b3d0b3c0b3c0b3c0b3c0b3b,0xb430b420b410b410b4106b506b50b400b400b3f0b3f0b3e0b3e0b3e06b106b1,0xb500b4f0b4e0b4d0b4c0b4b0b4a0b490b480b480b470b460b460b450b450b44,0xb5b0b5a0b590b580b580b570b570b560b550b540b540b530b530b520b510b50,0x53a053a0539053805380a6a0a690a690a680a670a670b5f0b5e0b5d0b5c0b5c,0x16801680167084a01660365036503650364036303620362053d053c053c053b,0xb660b650b650b640b630b630b620b6206d30b610b60016c084c016b016a084b,0xb6f0b6e0b6e0b6d0b6d0b6c0b6c0b6b0b6a06e00b6906de0b6806dc0b6706da,0x3800b7606f006f00b7506ee06ee0b740b730b730b720b710b700b700b6f0b6f,0x55c055c055c055c055c055c055c037e037e037e037e037e037f038003800380,0x6f306f206f206f206f206f106f106f106f106f106f106f106f1055c055c055c,0x32c032c032d032d06f806f706f7032f032f06f606f606f506f506f506f406f3,0x6fc0b7b06fb0b7a03220b790b790b780b780b770b7703280328032a032a032c,0xb810b800707070707050b7f07030b7e07020b7d0700070006fe06fe06fd0b7c,0x70f0305030603060307030703070309070e070e070d070c0b83070b0b82070a,0xb8b0b8b0b8a0b890b880b870b870b860715071507140713071307120b850b84,0xb960b960b950b950b940b940b930b920b910b910b900b900b8f0b8e0b8d0b8c,0xb9f0b9f0b9e0b9e0b9e0b9d0b9d0b9c0b9b0b9b0b9a0b990b980b980b970b97,0x73f05aa05aa05aa0ba50ba50ba40ba4073a073a0ba30ba20ba20ba10ba00ba0,0xba90ba90ba80ba70ba70ba70ba60ba60ba60ba6074107410741074007400740,0xbaf0baf0bae0bad0bad0bac0bac0bac0bab0bab0baa0baa0baa0ba90ba90ba9,0x74f0bb5074d074d0bb40aba0bb30bb30bb20bb20bb20bb10bb10bb00bb00bb0,0x75a075a0759075807570756075507550754075407530752075107500750074f,0xad00ad00ae00ae00b002c202c3075e02c402c502c702c7075d00b8075c075b,0xa00761076102bb02bc02bc02be02bf02bf00a7076000a800a900ab00ab00ac,0x5d40ac10ac00ac00bba0bba07650bb90bb8076307630bb7076207620bb60bb6,0xbc10bc10bc00bc00bc00bbf0bbf0bbf0bbe0bbe0bbd0bbd0bbc0bbc0bbb0ac2,0x5e305e30bc40bc40bc40bc40bc30bc30bc20ac90ac80ac80ac70ac70ac70ac7,0xace0acd0acd0acd0acc0acc05e605e605e605e505e505e505e405e405e405e4,0xbcc0bcc0bcb0bca0bca0bca0bc90bc90bc80bc80bc70bc70bc60bc60bc50acf,0xada0ada0ad90ad90ad80ad80ad70ad70ad60ad60ad50ad40ad40ad30ad20ad2,0xbd70bd60bd50bd50bd40bd30bd20bd10bd10bd00bd00bcf0bce0bce0bcd09e7,0x54005405fc05fc0ade05fa05f90add0adc05f705f70adb05f405f405f30bd7]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((256:ℝ)*(Real.pi/1024))
  · have hL0 : φ ∈ Icc ((219:ℝ)*(Real.pi/1024)) ((256:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((432:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((416:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((448:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((256:ℝ)*(Real.pi/1024)) ((293:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : γ ≤ ((432:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((416:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : γ ≤ ((448:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hR0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hR0 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
