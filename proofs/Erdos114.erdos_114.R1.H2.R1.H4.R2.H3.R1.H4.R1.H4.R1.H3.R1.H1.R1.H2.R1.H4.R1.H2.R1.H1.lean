import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
  | 0 => #[0x3f1c00,0x401c00,0xe000e401c01,0x190019401c02,0x2e002e411c03,0x360035411c04,0x450044421c05,0x4c004b421b06,0x590057431b07,0x60005d431b08,0x6b0068441b09,0x73006f441b0a,0x760072451b0a,0x7d0079451b0b,0x84007f451b0c,0x880082461b0c,0x8f0088461b0d,0x92008b471b0d,0x990091471b0e,0xa00097471b0f,0xa2009a481b0f,0xa900a0481b10,0xac00a2491b10,0xb300a8491b11,0xbc00b04a1b12,0xc300b54a1b13,0xc400b64b1a13,0xcb00bb4b1a14,0xcd00bd4c1a14,0xd400c34c1a15,0xd600c54d1a15,0xdd00ca4d1a16,0xe600d04e1a17,0xef00d74f1a18,0xf800dd501a19,0x10000e3511a1a,0x10900e9521a1b,0x10e00ea52191c,0x11000eb53191c,0x11700ef53191d,0x11900f054191d,0x11f00f454191e,0x12100f555191e,0x12800f855191f,0x12900f956191f,0x12800f656181f,0x12600f555181f,0x11f00f255181e,0x11e00f054181e,0x11c00ed54171e,0x11500ea54171d,0x11300e853171d,0x10b00e452171c,0x10300df51171b,0xfa00da50171a,0xf000d14f1619,0xe700cc4e1618,0xdf00c64d1617,0xd800c24d1616,0xd600c04c1616,0xcf00bb4c1615,0xcd00b94b1615,0xc700b44b1614,0xc400b24a1614]
  | 1 => #[0xbe00ae4a1613,0xb500a6491612,0xb400a5491512,0xaa009d481511,0xa10096471510,0x9a009047150f,0x91008846150e,0x8a008346150d,0x87007f45150d,0x80007a45150c,0x76007044150b,0x6f006a44150a,0x630060431409,0x5d0059431408,0x51004e421407,0x4a0048421406,0x3c003a411405,0x340033411404,0x2d002c411403,0x180018401402,0xd000d401401,0x401400,0x401300,0x3f1300,0x3f1301,0x3f1302,0x3e1303,0x3e1304,0x900083e1305,0x20001e3e1306,0x2d002a3e1207,0x3800353e1208,0x42003f3e1209,0x4c00473e120a,0x55004f3e120b,0x5e00573e120c,0x66005f3e120d,0x6f00663e120e,0x77006c3e120f,0x8300763f1110,0x8a007c3f1111,0x9200823f1112,0x960086401112,0x9d008b401113,0xa40090401114,0xae0098411115,0xb5009c411116,0xb30099411016,0xbd00a0421017,0xc600a5431018,0xcd00a9431019,0xcf00ab441019,0xd500ae44101a,0xd800b045101a,0xde00b345101b,0xdc00ae450f1b,0xde00b0460f1b,0xe400b2460f1c,0xe600b3470f1c,0xed00b6470f1d,0xef00b7480f1d,0xf000b8490f1d,0xf700ba490f1e,0xf900bb4a0f1e]
  | 2 => #[0xf600b44a0e1e,0xf700b54b0e1e,0xfe00b64b0e1f,0xff00b64c0e1f,0x10100b74d0e1f,0x10000af4e0d1f,0x10100b04f0d1f,0x10300b0500d1f,0xfd00b0500d1e,0xfa00a6500c1e,0xf400a6500c1d,0xf600a7510c1d,0xf000a6510c1c,0xed009c510b1c,0xe8009c510b1b,0xe6009c500b1b,0xe1009b500b1a,0xdb009b500b19,0xd6009b500b18,0xd100904f0a18,0xcc00904f0a17,0xc600904f0a16,0xbf008f4e0a15,0xba008e4e0a14,0xb8008d4d0a14,0xb2008c4d0a13,0xab00894c0a12,0xa800824c0912,0xa300814c0911,0xa100804b0911,0x9c007e4b0910,0x94007b4a090f,0x8f00794a090e,0x8c007749090e,0x87007549090d,0x82007249090c,0x7d006b48080c,0x78006948080b,0x74006647080b,0x6f006447080a,0x66005d460809,0x5d0056450808,0x580053450807,0x4e004a440806,0x4a0047440805,0x440041430805,0x3e003c430704,0x320031420703,0x230023410702,0x200020410701,0x400700,0x3f0700,0x3e0700,0x3e0601,0x3d0602,0x3c0603,0x3c0604,0x3b0605,0x3a0606,0x390607,0x390508,0x380509,0x38050a,0x37050a]
  | 3 => #[0x37050b,0x37050c,0x36050c,0x36050d,0x36050e,0x35040e,0x35040f,0x350410,0x340411,0x340412,0x340413,0x330413,0x330414,0x330315,0x100002330316,0x27000b330317,0x350012330318,0x410017330319,0x270008330219,0x34000c33021a,0x3e001033021b,0x4f001534021c,0x33000734011d,0x3d000935011d,0x43000a35011e,0x4a000c36011e,0x50000d37011e,0x37001f,0x38001f,0x39001f,0x3a001f,0x3b001f,0x3c001f,0x3d001f,0x3e001e,0x3f001e,0x3f001d,0x40001d,0x20002041001d,0x20002041001c,0x2d002d42001c,0x2d002d42001b,0x37003743001a,0x370037430019,0x750040440119,0x730040440118,0x710040440117,0x740048450117,0x720048450116,0x700048450115,0x7e0048450214,0x7a0048450213,0x770048450212,0x730048450211,0x700048450210,0x6c004845020f,0x72004845030f,0x6e004845030e,0x6a004845030d,0x66004845030c,0x5d004044030b,0x59004044030a,0x550040440309,0x530041440408]
  | 4 => #[0x49003d430407,0x45003c430406,0x3e0036420406,0x390034420405,0x350031420404,0x31002e420403,0x270025410403,0x220021410402,0x200020410401,0xa000a400401,0x400500,0x3f0500,0x3e0500,0x3e0501,0x3d0502,0x3d0503,0x3c0504,0x3b0504,0x390608,0x380608,0x380609,0x37060a,0x36060b,0x36070c,0x35070c,0x35070d,0x34070d,0x34070e,0x34070f,0x33070f,0x330710,0x320710,0x320711,0x310812,0x310813,0x300813,0x300814,0x2f0814,0x2f0815,0x1400062e0816,0x3000192e0817,0x1f000c2d0817,0x3f00262d0918,0x34001c2c0918,0x4500292c0919,0x4b002c2b091a,0x5100302a091b,0x5900382a0a1b,0x6500412a0a1c,0x5e003b290a1c,0x6b0044290a1d,0x700047280a1e,0x77004e280b1e,0x820056280b1f,0x87005a290b1f,0x8d0061290c1f,0x9200652a0c1f,0x9600692b0c1f,0x8d00632b0c1e,0x96006d2c0d1e,0x9b00712d0d1e,0x91006a2d0d1d,0x96006e2e0d1d,0x91006c2f0d1c]
  | 5 => #[0x9500712f0e1c,0x90006f300e1b,0x950073310e1b,0x8c006d310e1a,0x900071320e1a,0x87006a320e19,0x8c006f330e19,0x830068330e18,0x88006c340e18,0x87006e350f17,0x82006c360f16,0x790065360f15,0x7f006a370f15,0x750063370f14,0x7b0068380f14,0x720061380f13,0x6e005f390f12,0x6d00603a1011,0x6400583a1010,0x6100573b100f,0x58004f3b100e,0x56004d3c100d,0x4c00453c100c,0x54004d3d100c,0x4b00443d100b,0x40003b3d100a,0x42003d3d110a,0x41003d3e1109,0x3700343e1108,0x2c00293e1107,0x2f002d3f1106,0x2400223f1105,0x1600153f1104,0x3f1103,0x3f1102,0x3f1202,0x3f1201,0x3f1200,0x3f1203,0x1600153f1204,0x600053e1205,0x1f001d3e1206,0x2e002b3e1307,0x1c001a3d1307,0x2c00293d1308,0x3900353d1309,0x4400403d130a,0x3a00353c130a,0x4500403c130b,0x4700413b130c,0x52004b3b130d,0x57004f3a140e,0x6100583a140f,0x65005a391410,0x68005d381411,0x720066381412,0x6c0060371412,0x770069371413,0x7b006c361414,0x80006f351415,0x8b007a351516,0x870075341516,0x90007d341517,0x8c0078331517]
  | 6 => #[0x91007c321518,0x960080311519,0x9c008330151a,0xa100872f151b,0x9f00862e161b,0xaa008e2e161c,0xa5008a2d161c,0xb000922d161d,0xac008e2c161d,0xa7008b2b161d,0xb200922b161e,0xae008f2a161e,0xb4009329161f,0xb7009629171f,0xb3009328171f,0xab008e28181e,0xa0008528181d,0xa4008929181d,0x99008029181c,0x9e00852a181c,0x92007b2a181b,0x9900832b191b,0x8e00792b191a,0x82006f2b1919,0x8700742c1919,0x7b006a2c1918,0x81006f2d1918,0x7400642d1917,0x6e005f2e1916,0x6000532e1915,0x6700592f1915,0x59004d2f1914,0x600054301914,0x520047301913,0x4d0043311a12,0x46003d321a11,0x33002b321a10,0x2b0023331a0f,0x28001c341a0e,0x24001a351a0d,0x200017351a0c,0x200017361a0c,0x1c0014371a0b,0x170010371a0a,0x170010381a0a,0x12000c381a09,0x12000c391a09,0xc0008391a08,0x500033a1a07,0x3a1a06,0x400033b1b06,0x3b1b05,0x3c1b05,0x3c1b04,0x3d1b03,0x3d1b02,0x3e1b02,0x3e1b01,0x3e1b00,0x3f1b00,0x401b00,0xe000e401b01,0x270026411b02,0x2e002e411b03]
  | 7 => #[0x3d003d421b04,0x450044421b05,0x590057431c07,0x60005e431c08,0x680065431c09,0x6f006c431c0a,0x7a0076441c0b,0x82007c441c0c,0x890083441c0d,0x900089441c0e,0x980090441c0f,0x9f0096441c10,0xa7009d441c11,0xae00a3441c12,0xb600a9441c13,0xbd00af441c14,0xbb00ad431c14,0xc200b3431c15,0xca00b9431c16,0xcb00bb431d16,0xd300c1431d17,0xd100bf421d17,0xd900c5421d18,0xe000cb421d19,0xde00c9411d19,0xe600cf411d1a,0xec00d3401d1b,0xf100d63f1d1c,0xef00d33e1d1c,0xf700d93e1d1d,0xf400d63d1d1d,0xfc00dc3d1d1e,0xf900da3c1d1e,0xf600d73b1d1e,0xfc00da3a1d1f,0xf900d8391d1f,0xf800d8381e1f,0xf500d5371e1f,0xf200d3361e1f,0xef00d0351e1f,0xec00cd341e1f,0xe300c6341e1e,0xe000c4331e1e,0xd700bc331e1d,0xd300b9321e1d,0xca00b2321e1c,0xbc00a7311e1b,0xb2009e311e1a,0xa80096311e19,0x9e008d311e18,0x930084311e17,0x88007a311e16,0x8d007f321e16,0x820075321e15,0x76006b321e14,0x6a0060321e13,0x63005a331e12,0x56004e331e11,0x4f0048341e10,0x430039341e0f,0x400032351e0e,0x3c002d351e0d,0x3c002d361e0d,0x38002a361e0c]
  | 8 => #[0x340027361e0b,0x340027371e0b,0x350028371f0a,0x2f0024381f09,0x2a0020391f08,0x23001b391f07,0x23001b3a1f07,0x1c00153a1f06,0x13000e3b1f05,0x800063c1f04,0x3c1f03,0x3d1f03,0x3d1f02,0x3e1f01,0x3f1f00,0x401f00,0x200020411f01,0x270027411f02,0x310031421f02,0x370037421f03,0x450044431f04,0x4c004b431f05,0x580056441f06,0x630061451f07,0x6a0068451f08,0x6e006c461f08,0x750072461f09,0x7f007c471f0a,0x890085481f0b,0x90008b481f0c,0x9a0094491f0d,0xa4009d4a1f0e,0xaa00a34a1f0f,0xb400ab4b1f10,0xbb00b14b1f11,0xc400b94c1f12,0xcb00bf4c1f13,0xcd00c14d1f13,0xd400c64d1f14,0xdb00cc4d1f15,0xdd00ce4e1f15,0xe500d34e1f16,0xe300d24e1e16,0xeb00d74e1e17,0xf400de4f1e18,0xfb00e34f1e19,0x10200e84f1e1a,0x10900ed4f1e1b,0x11100f24f1e1c,0x11800f74f1e1d,0x11f00fc4f1e1e,0x11e00fa4e1e1e,0x12500ff4e1e1f,0x12400fe4d1e1f,0x12200fc4c1e1f,0x12100fb4b1e1f,0x11f00f94a1e1f,0x11d00f8491e1f,0x11600f3491e1e,0x11400f2481e1e,0x11200f0471e1e,0x10900ea461e1d,0x10700e8451e1d,0xff00e3451e1c]
  | 9 => #[0xfd00e1441e1c,0xf500dc441e1b,0xf400da431e1b,0xf200d8431d1b,0xea00d2431d1a,0xe800d0421d1a,0xd700c3411d18,0xd400c1401d18,0xcc00ba401d17,0xc500b4401d16,0xc100b13f1d16,0xb900aa3f1d15,0xb100a43f1d14,0xad00a03e1d14,0xa500993e1d13,0x9c00923e1d12,0x94008a3e1d11,0x86007e3d1d10,0x7e00763d1d0f,0x74006e3d1d0e,0x6b00663d1d0d,0x62005d3d1d0c,0x5800543d1d0b,0x4c00493d1c0a,0x41003e3d1c09,0x3500323d1c08,0x2600243d1c07,0xf000e3d1c06,0x100013d1c05,0x3e1c04,0x3e1c03,0x3e1c02,0x3e1c01,0x3f1c01,0x190019401b02,0x360035411b04,0x72006e441a0a,0x760072451a0a,0x7d0078451a0b,0x84007e451a0c,0x870081461a0c,0x8e0087461a0d,0x91008a471a0d,0x980090471a0e,0x9f0096471a0f,0xa20099481a0f,0xa8009f481a10,0xab00a1491a10,0xb200a7491a11,0xbb00af4a1a12,0xc200b44a1a13,0xd500c34d1915,0xdc00c84d1916,0xe500ce4e1917,0xed00d54f1918,0xf600db501919,0xff00e151191a,0x10700e652191b,0x10e00e853181c,0x11500ec53181d,0x11700ed54181d,0x12600f256171f,0x12400f155171f,0x11d00ee55171e]
  | 10 => #[0x11a00e954161e,0x11300e654161d,0x11200e553161d,0x10900e052161c,0x10100dc51161b,0xf800d750161a,0xee00cf4f1519,0xe600c94e1518,0xdd00c34d1517,0xd700bf4d1516,0xd500bd4c1516,0xce00b94c1515,0xcc00b74b1515,0xc500b34b1514,0xc300b04a1514,0xbc00ac4a1513,0xbb00aa4a1413,0xb200a3491412,0xa9009c481411,0xa00094471410,0x99008f47140f,0x90008746140e,0x89008146140d,0x86007e45140d,0x7f007945140c,0x75006f44140b,0x6e006944130a,0x63005f431309,0x5c0059431308,0x50004d421307,0x490047421306,0x3b003a411305,0x340033411304,0x2c002c411303,0x180017401202,0xd000d401201,0x401200,0x3e1203,0x3e1204,0x3e1105,0x1e001c3e1106,0x4b00463e110a,0x54004e3e110b,0x5d00563e110c,0x65005d3e110d,0x64005b3e100d,0x6c00623e100e,0x7400693e100f,0x8100743f1010,0x89007a3f1011,0x90007f3f1012,0x940084401012,0x9c0089401013,0xa3008e401014,0xa1008b400f14,0xaa0092410f15,0xb10096410f16,0xba009c420f17,0xc400a2430f18,0xca00a5430f19,0xcc00a7440f19,0xca00a2440e19,0xd100a5440e1a,0xd300a6450e1a]
  | 11 => #[0xd900a9450e1b,0xdb00aa460e1b,0xe200ac460e1c,0xe400ad470e1c,0xea00af470e1d,0xec00b0480e1d,0xe900a9480d1d,0xeb00aa490d1d,0xf100ab490d1e,0xf300ac4a0d1e,0xf400ad4b0d1e,0xfa00ae4b0d1f,0xfc00ae4c0d1f,0xf900a54c0c1f,0xfa00a64d0c1f,0xfc00a64e0c1f,0xfe00a64f0c1f,0xfa009c4f0b1f,0xfc009c500b1f,0xf6009c500b1e,0xf1009c500b1d,0xef0091510a1d,0xea0091510a1c,0xe50091510a1b,0xe30091500a1b,0xdd0091500a1a,0xd50085500919,0xd00085500918,0xce00854f0918,0xc900854f0917,0xc400854f0916,0xbc00854e0915,0xba00794e0815,0xb500794e0814,0xb200794d0814,0xad00794d0813,0xa600784c0812,0xa100784c0811,0x9f00774b0811,0x9a00774b0810,0x9200744a080f,0x8b006b4a070e,0x88006a49070e,0x83006949070d,0x7f006849070c,0x7b006648070c,0x76006548070b,0x73006247070b,0x6e006047070a,0x65005a460709,0x5b0051450608,0x56004e450607,0x4d0047440606,0x480044440605,0x42003e430605,0x3e003b430604,0x320030420603,0x230022410602,0x200020410501,0x3c0503,0x3c0404,0x3b0405,0x3a0406,0x390407]
  | 12 => #[0x390408,0x380409,0x38040a,0x37040a,0x37040b,0x37030c,0x36030c,0x36030d,0x36030e,0x35030e,0x35030f,0x350310,0x340311,0x340212,0x340213,0x330213,0x330214,0x330215,0x330216,0x330117,0x330118,0x330119,0x33011a,0x33011b,0x33001b,0x34001c,0x34001d,0x35001d,0x35001e,0x36001e,0x37001e,0x7300113f011e,0x7100113f011d,0x74001140011d,0x76002041011d,0x74002041011c,0x76002d42011c,0x75002d42011b,0x8d002d42021b,0x8c003743021a,0x890037430219,0x8c0040440219,0x880040440218,0x850040440217,0x900040440317,0x930048450317,0x8f0048450316,0x8b0048450315,0x870048450314,0x830048450313,0x7f0048450312,0x840048450412,0x800048450411,0x7b0048450410,0x77004845040f,0x72004845040e,0x6e004845040d,0x69004845040c,0x60004144040b,0x63004d44050b,0x5e004b44050a,0x59004a440509,0x550048440508,0x4a0042430507]
  | 13 => #[0x46003f430506,0x3f0039420506,0x3a0036420505,0x360034420604,0x280027410603,0x200020410601,0xb000b400601,0x400600,0x3f0600,0x3e0600,0x3e0701,0x3d0702,0x3d0703,0x3c0704,0x3b0704,0x3b0705,0x3a0706,0x390707,0x390808,0x380808,0x380809,0x37080a,0x36080b,0x36080c,0x35080c,0x35080d,0x34080d,0x34080e,0x34080f,0x33090f,0x330910,0x320910,0x320911,0x310912,0x310913,0x300913,0x120006300914,0x2f0914,0x2900172f0a15,0x30001c2e0a16,0x42002a2e0a17,0x3700212d0a17,0x47002e2d0a18,0x3d00252c0a18,0x4d00312c0a19,0x5300352b0a1a,0x5a003c2b0b1a,0x5f00402a0b1b,0x6c00492a0b1c,0x650043290b1c,0x71004c290b1d,0x770052290c1d,0x7d0056280c1e,0x88005d280c1f,0x8d0064280d1f,0x920068290d1f,0x97006c2a0d1f,0x9c00722a0e1f,0xa000752b0e1f,0x96006f2b0e1e,0x9b00732c0e1e,0x9f00762d0e1e,0x9500702d0e1d,0x9e00792e0f1d]
  | 14 => #[0x9900762f0f1c,0x940074300f1b,0x980078310f1b,0x8f0071310f1a,0x940075320f1a,0x8a006f320f19,0x920077331019,0x890070331018,0x8e0074341018,0x890072351017,0x850070361016,0x7c0068361015,0x81006d371015,0x780066371014,0x7d006b381014,0x760067381113,0x730064391112,0x6f00623a1111,0x66005b3a1110,0x6300593b110f,0x5900513b110e,0x57004f3c110d,0x4f00483c120c,0x5700503d120c,0x4d00473d120b,0x43003e3d120a,0x2f002d3f1206,0x2400233f1205,0x3f1303,0x3f1403,0x1800173f1404,0xb000a3e1405,0x21001f3e1406,0x2f002c3e1407,0x1d001b3d1407,0x2d002b3d1408,0x3a00363d1409,0x4500413d140a,0x3b00373c140a,0x4700423c140b,0x4900433b140c,0x55004e3b150d,0x5800513a150e,0x63005a3a150f,0x66005c391510,0x6a005f381511,0x740068381512,0x6e0062371512,0x78006b371513,0x7d006e361514,0x840074351615,0x8d007c351616,0x890077341616,0x920080341617,0x8e007b331617,0x93007f321618,0x990083311619,0x9e008630161a,0xa4008a2f161b,0xa200892e171b,0xac00912e171c,0xa8008e2d171c,0xb200952d171d,0xae00922c171d]
  | 15 => #[0xaa008e2b171d,0xb400962b171e,0xb000922a171e,0xba009a29181f,0xb6009628181f,0xae009128191e,0xa2008828191d,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x95007e2a191b,0x90007c2b1a1a,0x8400722b1a19,0x8a00772c1a19,0x7d006c2c1a18,0x8300722d1a18,0x7700672d1a17,0x7000612e1a16,0x6200552e1a15,0x69005c2f1a15,0x5b004f2f1a14,0x620056301a14,0x540049301a13,0x35002e321b10,0x320026331b0f,0x2e0021341b0e,0x2b001f351b0d,0x27001c351b0c,0x27001c361b0c,0x220019371b0b,0x1e0015371b0a,0x1e0015381b0a,0x180012381b09,0x180012391b09,0x12000d391b08,0xc00083a1b07,0x400033a1b06,0x3e1c00,0x270026411c02,0x3e003d421c04,0x4c004b421c06,0x91008a441d0e,0x990091441d0f,0xa00097441d10,0xa8009e441d11,0xaf00a4441d12,0xb700aa441d13,0xbe00b1441d14,0xbc00ae431d14,0xc400b5431d15,0xf000d53e1e1c,0xf800db3e1e1d,0xf500d93d1e1d,0xfe00de3d1e1e,0xfb00dc3c1e1e,0xf800d93b1e1e,0xfe00dd3a1e1f,0xfb00da391e1f,0x78006d321f14,0x6b0061321f13,0x65005c331f12,0x57004f331f11,0x51004a341f10,0x48003b341f0f]
  | 16 => #[0x450034351f0e,0x410032351f0d,0x410032361f0d,0x3d002f361f0c,0x39002b361f0b,0x39002b371f0b,0x990093491e0d,0xa3009c4a1e0e,0xaa00a24a1e0f,0xb300aa4b1e10,0xba00b04b1e11,0xc300b84c1e12,0xca00be4c1e13,0xcc00c04d1e13,0xd300c54d1e14,0xda00cb4d1e15,0xdc00cd4e1e15,0x11c00f5491d1f,0x11400f1491d1e,0x11200ef481d1e,0x11100ee471d1e,0x10700e7461d1d,0x10500e6451d1d,0xfe00e1451d1c,0xfc00df441d1c,0xf400da441d1b,0xac009e3e1c14,0xa400973e1c13,0x9b00903e1c12,0x9300893e1c11,0x86007d3d1c10,0x7d00753d1c0f,0x74006d3d1c0e,0x6a00653d1c0d,0x61005c3d1c0c,0x5700533d1c0b,0x3e1b04,0x3e1b03,0x3f1b01,0x520050431b06,0x640062441b08,0x81007c461b0b,0x9b0094481b0e,0xa5009d491b0f,0xb500aa4a1b11,0xbe00b24b1b12,0xc500b84b1b13,0xc700b84c1a13,0xcf00bf4d1a14,0xdf00cb4e1a16,0xe800d24f1a17,0xf100d8501a18,0xf900df511a19,0x10200e5521a1a,0x10b00ea531a1b,0x12400f354181f,0x11a00ec53171e,0x11200e752171d,0x10900e351171c,0x10800e150171c,0x10100de50171b,0xf800d84f171a,0xee00d04e1619,0xec00ce4d1619]
  | 17 => #[0xe500ca4d1618,0xdd00c44c1617,0xd400be4b1616,0xcb00b74a1615,0xc200b0491614,0xbb00ab491613,0xb900a9481613,0xb200a4481612,0xb100a2481512,0xa8009b471511,0x9e0093461510,0x98008d46150f,0x8e008545150e,0x7d007644150c,0x72006d43150b,0x6b006643150a,0x580055421408,0x430041411406,0x220021401403,0x1700163f1304,0x4c00483f1209,0x54004f3f120a,0x5d00573f120b,0x65005e3f120c,0x6d00653f120d,0x75006b3f120e,0x7a007140120e,0x82007740120f,0x88007b401110,0x8f0080401111,0x920083411111,0x990089411112,0xa0008e411113,0xaa0095421114,0xb1009a421115,0xb3009c431115,0xba00a1431116,0xb8009e431016,0xc100a4441017,0xca00a9451018,0xd100ad451019,0xd300ae461019,0xda00b246101a,0xdc00b347101a,0xe200b647101b,0xe200b2480f1b,0xe800b5480f1c,0xea00b6490f1c,0xf200b94a0f1d,0xf400ba4b0f1d,0xfa00bc4b0f1e,0xfc00bc4c0f1e,0xf900b54c0e1e,0xfb00b64d0e1e,0x10300b84e0e1f,0x10400b84f0e1f,0x10500b1510d1f,0xff00b0510d1e,0xfc00a7510c1e,0xfd00a7520c1e,0xf800a7520c1d,0xf200a7520c1c,0xef009c520b1c,0xe3009c510b1a]
  | 18 => #[0xdd009c510b19,0xd30091500a18,0xce0091500a17,0xc1008f4f0a15,0xad008b4d0a12,0x53004e440807,0x3b0606,0x3a0607,0x390509,0x38050b,0x37050d,0x36040e,0x36040f,0x350411,0x350412,0x160006350413,0x2a0011350414,0x160006340414,0x100002340315,0x27000c340316,0x350012340317,0x400018340318,0x520020350319,0x3f0011350219,0x47001435021a,0x4f001635021b,0x56001936021b,0x5c001a36021c,0x4b000d37011d,0x56000e38011e,0x5b000f39011e,0x3e001f,0x3f001f,0x40001f,0x40001e,0x20002041001e,0x2d002d42001e,0x2d002d42001d,0x37003743001d,0x37003743001c,0x40004044001c,0x40004044001b,0x48004845001b,0x48004845001a,0x480048450019,0x79004f460119,0x78004f460118,0x76004f460117,0x74004f460116,0x750055470115,0x840055470214,0x800055470213,0x7d0055470212,0x7a0055470211,0x77004f460211,0x73004f460210,0x70004f46020f,0x76004f46030f,0x72004f46030e,0x6e004f46030d,0x62004845030b,0x5e004845030a,0x4f0040440407,0x76004c290a1e]
  | 19 => #[0x7d0053290b1e,0x8c005e2a0b1f,0x9b006c2c0c1f,0x96006a2d0c1e,0x9f00742e0d1e,0xa400782f0d1e,0x9a00722f0d1d,0x9f0076300d1d,0x960070300d1c,0x9a0074310d1c,0x9e0079310e1c,0x9a0077320e1b,0x9e007b330e1b,0x950075330e1a,0x9a0079340e1a,0x910073340e19,0x950077350e19,0x8d0071350e18,0x910075360e18,0x8c0073360f17,0x900077370f17,0x880071370f16,0x8c0075380f16,0x84006f380f15,0x890073390f15,0x80006d390f14,0x7d006b3a0f13,0x7400653a0f12,0x7a006a3b0f12,0x7300663b1011,0x6b005e3b1010,0x7100643c1010,0x68005d3c100f,0x66005c3d100e,0x5d00553d100d,0x5c00543e100c,0x53004d3e100b,0x4a00453e100a,0x4b00473f1109,0x42003f3f1108,0x3900363f1107,0x210020401103,0x170017401102,0x3d1306,0x1a00173c1308,0x2c00283c1309,0x2d00293b130a,0x3b00363b130b,0x3d00373a130c,0x4a00433a130d,0x4f004739140e,0x5a005139140f,0x52004a38140f,0x5e0054381410,0x620057371411,0x66005a361412,0x6b005d351413,0x750066351414,0x6f0061341414,0x7a006a341415,0x740064331415,0x810070331516,0x7c006b321516,0x870074321517]
  | 20 => #[0x81006f311517,0x8c0077311518,0x870073301518,0x91007b301519,0x8d00772f1519,0x97007f2f151a,0x92007b2e151a,0x9d00832e151b,0x98007f2d151b,0x9b00822d161b,0xa100862c161c,0x9d00822b161c,0xa300872a161d,0xaa008b29161e,0xa5008728161e,0xb0008f28161f,0x3e0037331a10,0x370030341a0f,0x30002a351a0e,0x290024361a0d,0x22001d371a0c,0xc00083a1a08,0x3b1a06,0x3e003d411b05,0x540052421b07,0x540052421c07,0x5c0059421c08,0x640061421c09,0x770072431c0b,0x7e0079431c0c,0x860080431c0d,0x8d0086431c0e,0x95008d431c0f,0x9d0094431c10,0xa4009a431c11,0xa9009e421c12,0xb100a4421c13,0xb800ab421c14,0xbe00af411c15,0xc600b5411c16,0xc700b6411d16,0xcf00bd411d17,0xd900c43f1d19,0xe100ca3f1d1a,0xde00c73e1d1a,0xe600cd3e1d1b,0xe300ca3d1d1b,0xec00d03d1d1c,0xe900ce3c1d1c,0xee00d13b1d1d,0xeb00ce3a1d1d,0xf400d43a1d1e,0xf100d2391d1e,0xee00cf381d1e,0xf300d3371d1f,0xf100d0361d1f,0xe900ca331e1f,0xe600c8321e1f,0xdd00c1321e1e,0xda00be311e1e,0xd000b6311e1d,0xcc00b3301e1d,0xc300ab301e1c,0xb900a3301e1b]
  | 21 => #[0xb5009f2f1e1b,0xaa00972f1e1a,0xa0008e2f1e19,0xa40092301e19,0x990089301e18,0x8e007f301e17,0x830075301e16,0x7c0070311e15,0x700065311e14,0x630059311e13,0x5c0053321e12,0x4e0046321e11,0x46003f331e10,0x400030341e0e,0x860082471f0b,0xa1009a491f0e,0xb100a94a1f10,0xc200b74b1f12,0xd200c44c1f14,0xe300d24d1f16,0xe200d04d1e16,0xe900d64d1e17,0xf200dd4e1e18,0xf900e24e1e19,0x10000e74e1e1a,0x10800ec4e1e1b,0x10f00f14e1e1c,0x11500f44d1e1d,0x11c00f94d1e1e,0x11b00f84c1e1e,0x11c00f7481e1f,0x11a00f5471e1f,0x11100ef461e1e,0x10f00ed451e1e,0x10d00ec441e1e,0x10500e7441e1d,0x10300e5431e1d,0xfa00de421e1c,0xf000d6411e1b,0xee00d4411d1b,0xe400cd401d1a,0xdc00c7401d19,0xd100be3f1d18,0xce00ba3e1d18,0xc600b43e1d17,0xbd00ad3e1d16,0xba00aa3d1d16,0xb100a33d1d15,0xa9009c3d1d14,0x9c00913c1d13,0x9300893c1d12,0x8a00813c1d11,0x8100793c1d10,0x7800713c1d0f,0x6f00683c1d0e,0x65005f3c1d0d,0x5b00563c1d0c,0x50004c3c1d0b,0x4300403c1c0a,0x3600333c1c09,0x2600243c1c08,0x12000d3c1c07,0x3d1c04,0x80007b461a0b]
  | 22 => #[0x9b0093481a0e,0xa4009c491a0f,0xb400a94a1a11,0xbd00b14b1a12,0xde00ca4e1916,0xe700d04f1917,0xef00d6501918,0xf800dc511919,0x10100e252191a,0x10900e853191b,0x12300f054171f,0x11800e853161e,0x11000e452161d,0x10800df51161c,0x10600de50161c,0xff00da50161b,0xf700d54f161a,0xec00cd4e1519,0xeb00cb4d1519,0xe400c74d1518,0xdb00c24c1517,0xd300bb4b1516,0xca00b54a1515,0xc100ae491514,0xba00aa491513,0xb600a5481413,0xb000a0481412,0xa70099471411,0x9d0091461410,0x97008c46140f,0x8d008445140e,0x7c007544140c,0x71006c43140b,0x6a006543130a,0x570054421308,0x430041411306,0x210021401303,0x53004e3f110a,0x5c00553f110b,0x64005c3f110c,0x6c00633f110d,0x6a00623f100d,0x7200683f100e,0x78006d40100e,0x7f007340100f,0x860079401010,0x8d007e401011,0x900081411011,0x970086411012,0x9e008b411013,0xa80093421014,0xa60090420f14,0xad0094420f15,0xb00096430f15,0xb6009a430f16,0xbf00a0440f17,0xc800a5450f18,0xcf00a8450f19,0xd100aa460f19,0xce00a5460e19,0xd500a8460e1a,0xd700a9470e1a,0xdd00ab470e1b,0xdf00ad480e1b]
  | 23 => #[0xe500af480e1c,0xe700b0490e1c,0xee00b1490e1d,0xf000b24a0e1d,0xee00ac4b0d1d,0xf600ae4c0d1e,0xf800ae4d0d1e,0xfe00af4d0d1f,0xff00a7500c1f,0x10100a7510c1f,0xfd009d510b1f,0xf8009c510b1e,0xfa009d520b1e,0xf4009d520b1d,0xf10091520a1d,0xec0091520a1c,0xdf0091510a1a,0xd70085510919,0xcb0085500917,0xbf00854f0915,0xa900794d0812,0x51004a440607,0x3b0406,0x3a0407,0x390409,0x38040b,0x37030d,0x36030f,0x350311,0x350212,0x350213,0x350214,0x340214,0x340215,0x340216,0x340117,0x340118,0x130001350119,0x22000435011a,0x2d000635011b,0x35001b,0x36001b,0x36001c,0x37001d,0x38001e,0x39001e,0x79002d42011e,0x78002d42011d,0x7a003743011d,0x78003743011c,0x7a004044011c,0x79004044011b,0x92004044021b,0x94004845021b,0x91004845021a,0x8e0048450219,0x90004f460219,0x8d004f460218,0x8a004f460217,0x96004f460317,0x92004f460316,0x900055470315,0x8d0055470314,0x890055470313]
  | 24 => #[0x850055470312,0x8a0055470412,0x860055470411,0x83004f460411,0x7f004f460410,0x7a004f46040f,0x76004f46040e,0x71004f46040d,0x65004845040b,0x67004f45050b,0x62004e45050a,0x500047440507,0x3c0703,0x82005a290c1e,0x9b006f2b0d1f,0xa400792c0e1f,0xa3007a2e0e1e,0xa8007d2f0e1e,0x9f00782f0e1d,0xa70080300f1d,0x9d007a300f1c,0xa2007e310f1c,0x9d007c320f1b,0xa1007f330f1b,0x980079330f1a,0x9d007d340f1a,0x940077340f19,0x9b007f351019,0x920079351018,0x97007d361018,0x8e0076361017,0x93007b371017,0x8a0074371016,0x8f0079381016,0x860072381015,0x8b0077391015,0x830070391014,0x8100713a1113,0x78006a3a1112,0x7e006f3b1112,0x7500683b1111,0x6c00613b1110,0x7200663c1110,0x6a005f3c110f,0x67005e3d110e,0x5e00563d110d,0x4300403f1208,0x3900373f1207,0x180017401302,0xd000d401301,0x3e1403,0x3e1404,0x3d1406,0x1c00193c1408,0x2d002a3c1409,0x2f002a3b140a,0x3d00383b140b,0x3f00393a140c,0x4d00463a150d,0x50004939150e,0x5c005339150f,0x54004c38150f,0x5f0056381510,0x640059371511]
  | 25 => #[0x68005c361512,0x6d0060351513,0x770069351514,0x720063341514,0x7e006f341615,0x79006a331615,0x830073331616,0x7e006e321616,0x890076321617,0x840072311617,0x8e007a311618,0x890076301618,0x94007e301619,0x8f007a2f1619,0x9a00822f161a,0x95007e2e161a,0x9e00852d171b,0xa4008a2c171c,0x9f00862b171c,0xa6008a2a171d,0xac008e29171e,0xa8008b28171e,0x410039331b10,0x390033341b0f,0x32002c351b0e,0x2b0026361b0d,0x27001f371b0c,0x12000d3a1b08,0x3e003d411c05,0x8e0087431d0e,0x96008e431d0f,0x9d0095431d10,0xa5009b431d11,0xaa009f421d12,0xb200a6421d13,0xba00ac421d14,0xbf00b0411d15,0xea00d03c1e1c,0xf000d33b1e1d,0xed00d13a1e1d,0xf500d73a1e1e,0xf200d4391e1e,0xef00d2381e1e,0x720067311f14,0x65005b311f13,0x5e0055321f12,0x4f0048321f11,0x4b0041331f10,0x450034341f0e,0xa00099491e0e,0xb100a84a1e10,0xc100b64b1e12,0xd100c34c1e14,0x11800f3471d1f,0x10f00ec461d1e,0x10d00eb451d1e,0x10b00e9441d1e,0x10400e4441d1d,0x10200e3431d1d,0xf800dc421d1c,0xa8009b3d1c14,0x9b008f3c1c13,0x9200883c1c12,0x8900803c1c11]
  | 26 => #[0x8000783c1c10,0x7700703c1c0f,0x6e00673c1c0e,0x64005e3c1c0d,0x5a00553c1c0c,0x4f004b3c1c0b,0x3d1b04,0x3f1900,0x401900,0xe000e401901,0x190019401902,0x2e002d411903,0x350035411904,0x440043421905,0x4b004a421906,0x580056431907,0x5f005c431908,0x6b0067441909,0x71006d44180a,0x75007045180a,0x7c007745180b,0x82007d45180c,0x86008046180c,0x8d008646180d,0x90008947180d,0x96008e47180e,0x9d009447180f,0xa0009748180f,0xa7009c481810,0xa9009f491810,0xb000a4491811,0xb900ac4a1812,0xc000b14a1813,0xc200b34b1813,0xc900b84b1814,0xca00b84c1714,0xd100bd4c1715,0xd300bf4d1715,0xd900c44d1716,0xe200ca4e1717,0xeb00d04f1718,0xf300d6501719,0xfc00db51171a,0x10400e052171b,0x10300dd52161b,0x10b00e253161c,0x11b00ea55161e,0x12200ed55161f,0x12000e855151f,0x12200e956151f,0x11e00e355141f,0x11700e155141e,0x11600e054141e,0x10f00de54141d,0x10e00dd53141d,0x10600d952141c,0x10400d552131c,0xfb00d151131b,0xf300cd50131a,0xeb00c84f1319,0xe300c34e1318,0xda00be4d1317,0xd900bb4d1217,0xd200b74d1216]
  | 27 => #[0xd000b54c1216,0xca00b24c1215,0xc800b04b1215,0xc100ac4b1214,0xbf00aa4a1214,0xb900a54a1213,0xb0009f491212,0xa70098481211,0x9e0091471210,0x96008a47110f,0x8d008246110e,0x87007d46110d,0x83007a45110d,0x7d007545110c,0x73006c44110b,0x6c006744110a,0x61005d431109,0x5b0057431108,0x5a0056431008,0x4e004b421007,0x480045421006,0x3a0038411005,0x330032411004,0x2c002b411003,0x170017401002,0xd000d401001,0x401000,0x400f00,0x3f0f00,0x3f0f01,0x3f0f02,0x3e0f03,0x3e0f04,0x3e0f05,0x1b00193e0f06,0x2800253e0e07,0x3400303e0e08,0x3e00393e0e09,0x4700423e0e0a,0x5000493e0e0b,0x5900513e0e0c,0x6100583e0e0d,0x69005e3e0e0e,0x67005c3e0d0e,0x6f00623e0d0f,0x7c006d3f0d10,0x8300723f0d11,0x8a00773f0d12,0x8f007b400d12,0x960080400d13,0x9d0084400d14,0xa6008a410d15,0xa40086410c15,0xaa0089410c16,0xb3008e420c17,0xbc0093430c18,0xc20095430c19,0xc50097440c19,0xcb0099440c1a,0xca0093450b1a,0xd00094450b1b,0xd20095460b1b,0xd80097460b1c,0xda0097470b1c]
  | 28 => #[0xe00098470b1d,0xe20099480b1d,0xde008f480a1d,0xe00090490a1d,0xe60090490a1e,0xe800904a0a1e,0xe900914b0a1e,0xef00914b0a1f,0xf100914c0a1f,0xee00854d091f,0xf000854e091f,0xf100854f091f,0xec007c4f081f,0xee008150081f,0xe9008150081e,0xe5008150081d,0xe1008451071d,0xdd008451071c,0xd8008451071b,0xd6008150071b,0xd2008150071a,0xc90081500619,0xc40081500618,0xc2007c4f0618,0xbe007c4f0617,0xb9007c4f0616,0xb300784e0615,0xae00784e0515,0xaa00784e0514,0xa800744d0514,0xa400744d0513,0x9d006f4c0512,0x99006f4c0511,0x96006a4b0511,0x92006a4b0510,0x8e006a4b0410,0x8700654a040f,0x8300654a040e,0x80006049040e,0x7c006049040d,0x78006049040c,0x75005b48040c,0x71005b48040b,0x6d005547040b,0x69005547040a,0x5e004f460309,0x560048450308,0x520048450307,0x490040440306,0x460040440305,0x3f0037430305,0x3b0037430304,0x30002d420303,0x220021410302,0x200020410201,0x400200,0x3f0200,0x3e0200,0x3e0201,0x3d0202,0x3c0203,0x3c0104,0x3b0105,0x3a0106]
  | 29 => #[0x390107,0x390108,0x380109,0x38010a,0x37000a,0x37000b,0x37000c,0x36000c,0x36000d,0x36000e,0x35000e,0x35000f,0x350010,0x340011,0x340012,0x340013,0x330013,0x330014,0x330015,0x330016,0x330017,0x330018,0x330019,0x33001a,0x5f000f39011f,0x6300103a011f,0x6700103b011f,0x6b00113c011f,0x8b00213d021f,0x8b00223e021e,0x8f00223f021e,0x8b00223f021d,0x8f002240021d,0x9e003240031d,0xa1003241031d,0x9d003241031c,0x9f003242031c,0x9b003242031b,0x9a003743031a,0x960037430319,0xa10041440419,0x9d0041440418,0x980041440417,0x9b0048450417,0x960048450416,0x920048450415,0x930050450514,0x8e0050450513,0x890050450512,0x840050450511,0x7f0050450510,0x7a005045050f,0x7d005b45060f,0x78005a45060e,0x73005945060d,0x6e005845060c,0x65005444060b,0x60005144060a,0x5b004f440609,0x57004f440708,0x4d0047430707,0x480043430706,0x42003d420706,0x3c0039420705]
  | 30 => #[0x370035420704,0x290027410703,0xb000b400701,0x400800,0x3f0800,0x3e0800,0x3e0801,0x3d0802,0x3d0803,0x3c0804,0x3b0804,0x3b0905,0x3a0906,0x390907,0x390908,0x380908,0x380909,0x37090a,0x36090b,0x360a0c,0x350a0c,0x350a0d,0x340a0d,0x340a0e,0x340a0f,0x330a0f,0x330a10,0x320a10,0x320a11,0x310a12,0x230015310b13,0x300b13,0x2a001a300b14,0x1600092f0b14,0x31001f2f0b15,0x3800242e0b16,0x4900312e0b17,0x3f00292d0b17,0x54003c2d0c18,0x4c00342c0c18,0x5a003f2c0c19,0x6000432b0c1a,0x6500462a0c1b,0x72004f2a0c1c,0x7700562a0d1c,0x710050290d1c,0x7d0059290d1d,0x82005c280d1e,0x92006a280e1f,0x97006e290e1f,0xa000772a0f1f,0xa4007b2b0f1f,0x9a00742b0f1e,0x9f00782c0f1e,0xa3007c2d0f1e,0x9d007a2d101d,0xa2007e2e101d,0x9c007b2f101c,0x97007830101b,0x9c007c31101b,0x92007531101a,0x97007a32101a,0x9a007e32111a,0x900077321119]
  | 31 => #[0x95007b331119,0x8c0074331118,0x900078341118,0x8c0075351117,0x880073361116,0x7e006c361115,0x830070371115,0x7c006c371214,0x820071381214,0x780069381213,0x750067391212,0x7100653a1211,0x68005d3a1210,0x65005b3b120f,0x5b00523b120e,0x5900513c120d,0x50004a3c130c,0x5800513d130c,0x4e00493d130b,0x4300403e1309,0x3900363e1308,0x30002e3f1306,0x2500243f1305,0x3f1402,0x3f1401,0x3f1400,0xd000c3e1505,0x2200203e1506,0x2f002d3e1507,0x1f001d3d1507,0x2e002c3d1508,0x3b00383d1509,0x4600423d150a,0x3c00383c150a,0x4800433c150b,0x4a00443b150c,0x5a00523a160e,0x64005c3a160f,0x68005e391610,0x6c0061381611,0x76006a381612,0x700064371612,0x7a006d371613,0x7f0070361614,0x940082341717,0x90007e331717,0x950081321718,0x9b0085311719,0xa0008930171a,0xa6008d2f171b,0xb500992d181d,0xb100952c181d,0xad00912b181d,0xb700992b181e,0xb300962a181e,0xb8009a28191f,0x9e0086291a1c,0xa2008b2a1a1c,0x9700812a1a1b,0x9c00862b1a1b,0x5d00522f1b14,0x640059301b14,0x56004c301b13,0x4f0046311b12]
  | 32 => #[0x48003f321b11,0x100013c1c05,0x3c1c04,0x3d1c03,0x3d1c02,0x2f0024371e0a,0x2a0020381e09,0x24001b391e08,0x1e0016391e07,0x1e00163a1e07,0x1600113a1e06,0xd000a3b1e05,0x200013c1e04,0x3c1e03,0x3d1e03,0x3d1e02,0x3e1e01,0x3f1e00,0x401e00,0x200020411e01,0x270027411e02,0x310030421e02,0x370037421e03,0x450044431e04,0x4b004a431e05,0x580056441e06,0x630061451e07,0x6a0067451e08,0x6e006b461e08,0x750072461e09,0x7f007b471e0a,0x880084481d0b,0x8f008a481d0c,0x990093491d0d,0xa2009b4a1d0e,0xa900a14a1d0f,0xb200a94b1d10,0xb900af4b1d11,0xc200b74c1d12,0xc900bc4c1d13,0xcc00be4d1d13,0xd200c44d1d14,0xd900c94d1d15,0xdb00cb4e1d15,0xe200d04e1d16,0xe900d64e1d17,0xf200dd4f1d18,0xfa00e24f1d19,0x10100e64f1d1a,0x10800eb4f1d1b,0x10f00f04f1d1c,0x11700f54f1d1d,0x11e00f94f1d1e,0x11c00f84e1d1e,0x12400fc4e1d1f,0x12200f94e1c1f,0x12100f84d1c1f,0x11f00f74c1c1f,0x11d00f54b1c1f,0x11c00f44a1c1f,0x11a00f3491c1f,0x11200ee491c1e,0x11100ed481c1e,0x10f00eb471c1e]
  | 33 => #[0x10600e5461c1d,0x10400e3451c1d,0xfc00de451c1c,0xfa00dd441c1c,0xf100d5441b1b,0xef00d3431b1b,0xe700ce431b1a,0xe500cc421b1a,0xde00c7421b19,0xdc00c5411b19,0xd400bf411b18,0xd200bd401b18,0xca00b7401b17,0xc200b1401b16,0xbe00ad3f1b16,0xb700a73f1b15,0xaf00a13f1b14,0xab009d3e1b14,0xa200963e1b13,0x9a008f3e1b12,0x9200883e1b11,0x84007c3d1b10,0x7b00733d1a0f,0x72006b3d1a0e,0x6900633d1a0d,0x5f005a3d1a0c,0x5500513d1a0b,0x4b00473d1a0a,0x40003d3d1a09,0x3300313d1a08,0x2400223d1a07,0xc000a3d1a06,0x3d1a05,0x3e1a04,0x3e1a03,0x3e1902,0x3e1901,0x3f1901,0x260026411902,0x3d003c421904,0x51004f431906,0x640061441908,0x7f007a46180b,0x99009148180e,0xa3009949180f,0xb200a64a1811,0xbc00ae4b1812,0xc400b54c1813,0xcb00ba4c1814,0xcc00ba4d1714,0xdb00c64e1716,0xe400cc4f1717,0xed00d2501718,0xf500d7511719,0xfe00dd52171a,0x10400df53161b,0x11c00e254141f,0x11400df53141e,0x10c00dc52141d,0x10400d851141c,0x10200d351131c,0x10000d250131c,0xfa00d050131b,0xf100cb4f131a]
  | 34 => #[0xe900c74e1319,0xe700c54d1319,0xe100c14d1318,0xd800bc4c1317,0xd600b94c1217,0xce00b44b1216,0xc500ae4a1215,0xbd00a8491214,0xb600a3491213,0xb400a1481213,0xad009d481212,0xa40095471211,0x9b008e461210,0x93008746110f,0x8a007f45110e,0x79007244110c,0x6f006843110b,0x68006343110a,0x560052421108,0x550052421008,0x41003f411006,0x210020401003,0x3f0f03,0x1400133f0f04,0x4800433f0e09,0x50004a3f0e0a,0x5800513f0e0b,0x6000583f0e0c,0x68005e3f0e0d,0x6f00643f0e0e,0x730067400d0e,0x7a006d400d0f,0x810072400d10,0x880077400d11,0x8b0079410d11,0x92007e410d12,0x990082410d13,0xa20089420d14,0xa9008c420d15,0xa9008a430c15,0xaf008d430c16,0xb80092440c17,0xc10096450c18,0xc70098450c19,0xc9009a460c19,0xcf009b460c1a,0xce0095470b1a,0xd40096470b1b,0xd60097480b1b,0xdc0098480b1c,0xde0099490b1c,0xe40099490b1d,0xe6009a4a0b1d,0xe400904b0a1d,0xeb00914c0a1e,0xed00914d0a1e,0xf200914d0a1f,0xf400914e0a1f,0xf3008550091f,0xf5008551091f,0xf0008451081f,0xeb008451081e,0xed008852081e,0xe8008852081d]
  | 35 => #[0xe3008852071d,0xdf008852071c,0xd4008451071a,0xcb0084510619,0xc00081500617,0xb5007c4f0615,0xa000744d0512,0x4d0040440307,0x3b0106,0x3a0107,0x390109,0x38000a,0x38000b,0x37000d,0x36000f,0x350011,0x350012,0x350013,0x350014,0x340014,0x340015,0x340016,0x340017,0x340018,0x350019,0x35001a,0x6f00113d011f,0x7200113e011f,0x7500113f011f,0x9200223f021f,0x95002240021f,0x92002240021e,0x94002241021e,0x96002d42021e,0x93002d42021d,0xa5003743031d,0xa1003743031c,0xa4004044031c,0xa0004044031b,0xa2004845031b,0x9e004845031a,0x9b0048450319,0xa6004f460419,0xa2004f460418,0x9d004f460417,0x99004f460416,0x970055470415,0x980055470514,0x940055470513,0x8f0055470512,0x8a0055470511,0x870050460511,0x820050460510,0x7e005046050f,0x81005d46060f,0x7c005c46060e,0x77005b46060d,0x69005745060b,0x64005545060a,0x52004c440707,0x3c0803,0x880061290d1e,0xa8007e2c0f1f,0xa7007f2e0f1e]
  | 36 => #[0xac00832f0f1e,0xa600822f101d,0xaa008530101d,0xa1007f30101c,0xa5008331101c,0xa0008032101b,0xa4008433101b,0x9b007e33101a,0xa3008534111a,0x9a007f341119,0x9e0083351119,0x95007c351118,0x9a0080361118,0x91007a361117,0x95007e371117,0x8d0077371116,0x91007c381116,0x890075381115,0x8d007a391115,0x870076391214,0x8300733a1213,0x7a006c3a1212,0x8000713b1212,0x77006a3b1211,0x6e00633b1210,0x7400683c1210,0x6b00613c120f,0x6900603d120e,0x6000583d120d,0x5f00593e130c,0x5600513e130b,0x4d00483e130a,0x4d00493f1309,0x4400403f1308,0x3a00383f1307,0x3d1506,0x1d001b3c1508,0x2f002b3c1509,0x30002c3b150a,0x3e00393b150b,0x41003b3a150c,0x52004b39160e,0x5d005539160f,0x56004d38160f,0x610058381610,0x65005b371611,0x6a005e361612,0x6f0062351613,0x79006b351614,0x740066341614,0x8b0079321717,0x860074311717,0x90007d311718,0x8c0078301718,0x960081301719,0x91007d2f1719,0x9c00852f171a,0x9700812e171a,0xa8008d2a181d,0xaf009229181e,0x850081471d0b,0xa00099491d0e,0xb000a74a1d10,0xc000b54b1d12]
  | 37 => #[0xd000c24c1d14,0xe000cf4d1d16,0xe800d44d1d17,0xf100db4e1d18,0xf800e04e1d19,0xff00e54e1d1a,0x10600ea4e1d1b,0x10e00ef4e1d1c,0x11300f24d1d1d,0x11b00f64d1d1e,0x11900f54c1d1e,0x12100fa4c1d1f,0x11800f1481c1f,0x11700f0471c1f,0x10d00ea461c1e,0x10c00e8451c1e,0x10a00e7441c1e,0x10200e2441c1d,0x10000e0431c1d,0xf700d9421c1c,0xeb00d0411b1b,0xe100c9401b1a,0xda00c3401b19,0xd600c03f1b19,0xce00ba3f1b18,0xcb00b73e1b18,0xc300b03e1b17,0xbb00aa3e1b16,0xb700a73d1b16,0xaf00a03d1b15,0xa700993d1b14,0x9a008e3c1b13,0x9100863c1b12,0x88007f3c1b11,0x7f00773c1b10,0x75006d3c1a0f,0x6c00653c1a0e,0x62005c3c1a0d,0x5800533c1a0c,0x4d00493c1a0b,0x41003e3c1a0a,0x3400313c1a09,0x2400223c1a08,0x500033c1a07,0x3d1a04,0x3f1800,0x401700,0xe000d401701,0x190018401702,0x2d002d411703,0x350034411704,0x440042421705,0x4b0049421706,0x570055431707,0x5e005b431708,0x690066441709,0x70006c44170a,0x7a007545160b,0x81007b45160c,0x84007e46160c,0x8b008446160d,0x95008c47160e,0x9b009247160f,0x9e009448160f]
  | 38 => #[0xa5009a481610,0xae00a1491611,0xb700a94a1612,0xdf00c54e1517,0xe800cb4f1518,0xf700d450151a,0xf500d050141a,0xfd00d551141b,0x11400db54131e,0x11a00dd54131f,0x11800d754121f,0x11600d753121f,0x11000d553121e,0x10e00d452121e,0x10800d252121d,0x10500cd52111d,0x10400cc51111d,0xfe00ca51111c,0xfc00c950111c,0xf400c54f111b,0xed00c34f111a,0xec00c24e111a,0xe300ba4e1019,0xe100b94d1019,0xdb00b64d1018,0xd900b54c1018,0xd300b24c1017,0xd100b04b1017,0xcb00ad4b1016,0xc200a84a1015,0xba00a2491014,0xb8009f490f14,0xb2009b490f13,0xaf0099480f13,0xa90095480f12,0xa60093470f12,0xa0008f470f11,0x970088460f10,0x910084460f0f,0x8e0081450f0f,0x88007c450f0e,0x810077450f0d,0x7d0072440e0d,0x76006d440e0c,0x6c0065430e0b,0x66005f430e0a,0x5f005a430e09,0x540050420e08,0x4d004a420e07,0x40003e410e06,0x390037410d05,0x320030410d04,0x280027400d04,0x1f001f400d03,0x160016400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0d01,0x3f0c01,0x3f0c02,0x3e0c03,0x3e0c04,0x3e0c05]
  | 39 => #[0x1600143e0c06,0x2600223e0c07,0x31002d3e0c08,0x3b00363e0c09,0x3a00343e0b09,0x43003c3e0b0a,0x4c00443e0b0b,0x54004a3e0b0c,0x5c00513e0b0d,0x6400573e0b0e,0x6b005c3e0b0f,0x7600633f0a10,0x7d00683f0a11,0x84006c3f0a12,0x890070400a12,0x8f0073400a13,0x950077400a14,0x9f007c410a15,0xa5007e410a16,0xa20078410916,0xaa007b420917,0xb3007e430918,0xb9007f430919,0xbb0080440919,0xc1008144091a,0xbf007745081a,0xc5007745081b,0xc7007846081b,0xcc007846081c,0xce007847081c,0xd3007847081d,0xd5007948081d,0xd0006c48071d,0xd2006c49071d,0xd7006c49071e,0xd9006c4a071e,0xe0006c4b071f,0xe1006f4c071f,0xdb006f4c061f,0xdd00744d061f,0xde00784e061f,0xe0007c4f061f,0xd8007c4f051f,0xd4007c4f051e,0xd6008150051e,0xd2008150051d,0xca008150041d,0xc6008150041c,0xc3008150041b,0xb6008150031a,0xb4007c4f031a,0xb1007c4f0319,0xae007c4f0318,0xab007c4f0317,0xa900784e0317,0xa600784e0316,0xa200784e0315,0x9600744d0215,0x9300744d0214,0x8e006f4c0213,0x8c006f4c0212,0x86006a4b0211,0x8000654a0210,0x7400654a0110]
  | 40 => #[0x7200654a010f,0x6d006049010e,0x6b006049010d,0x66005b48010c,0x60005547010b,0x59004f46010a,0x4f004f460009,0x480048450009,0x480048450008,0x480048450007,0x400040440007,0x400040440006,0x370037430005,0x2d002d420004,0x2d002d420003,0x200020410003,0x200020410002,0x200020410001,0x400000,0x3f0000,0x3e0000,0x3e0001,0x3d0002,0x3c0003,0x3c0004,0x3b0005,0x3a0006,0x390007,0x390008,0x380009,0x340010,0x330012,0x47001233021c,0x56001734021d,0x5c001a35021d,0x75002a35031e,0x7a002c36031e,0x7f002d37031e,0x84002e37031f,0x89002f38031f,0x8d003039031f,0x9a003e39041f,0x9e003f3a041f,0xa100403b041f,0xa500403c041f,0xb2004f3d051f,0xb0004f3e051e,0xb400503f051e,0xaf004f3f051d,0xb2005040051d,0xb9005d40061d,0xbc005e41061d,0xb6005e41061c,0xb9005e42061c,0xb4005e42061b,0xb1005e43061a,0xb6006b43071a,0xb0006a430719,0xb3006b440719,0xad006a440718,0xa8006a440717,0xa5006a450716,0xa0006a450715,0x9e0073450814]
  | 41 => #[0x980071450813,0x930070450812,0x8d006e450811,0x88006c450810,0x82006a45080f,0x84006f45090f,0x7f006c45090e,0x79006945090d,0x74006645090c,0x6a005f44090b,0x64005b44090a,0x5f0057440909,0x550050430a08,0x50004b430a07,0x4a0047430a06,0x440041420a06,0x3e003c420a05,0x380037420a04,0x2a0029410a03,0x240024410a02,0x200020410a01,0xc000c400a01,0x400b00,0x3f0b00,0x3e0b00,0x3e0b01,0x3d0b02,0x3c0b03,0x3c0b04,0x3b0b04,0x3b0c05,0x3a0c06,0x390c07,0x390c08,0x380c08,0x380c09,0x370c0a,0x360c0b,0x360c0c,0x350c0c,0x350d0d,0x340d0d,0x340d0e,0x340d0f,0x330d0f,0x330d10,0x320d10,0x20000320d11,0x17000c310d12,0x320023310d13,0x210014300d13,0x3d002d300e14,0x3100222f0e14,0x4400322f0e15,0x4a00372e0e16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6800502c0f19,0x6e00542b0f1a,0x7400582a0f1b,0x8000612a0f1c]
  | 42 => #[0x7b005c290f1c,0x860064290f1d,0x8a006929101d,0x90006d28101e,0x9b007528101f,0x9f007a28111f,0xa4007e29111f,0xa800812a111f,0xab00862a121f,0xa500832b121e,0xaa00862c121e,0xa400832d121d,0xa800872e121d,0x9e00802e121c,0xa300842f121c,0xa600872f131c,0xa0008430131b,0x9b008131131a,0x9f008532131a,0x96007e321319,0x9a0082331319,0x91007a331318,0x95007f341318,0x91007c351317,0x890077351416,0x8e007c361416,0x850074361415,0x8a0079371415,0x800071371414,0x860076381414,0x7c006e381413,0x78006b391412,0x7400693a1411,0x6b00613a1410,0x68005f3b140f,0x6900603b150f,0x5f00583b150e,0x5d00563c150d,0x53004d3c150c,0x5a00543d150c,0x50004b3d150b,0x4500423e1509,0x3b00383e1508,0x3100303f1506,0x3200303f1606,0x2700253f1605,0x1900183f1604,0x3f1603,0x3f1602,0x3f1601,0x3f1600,0x3e1703,0x3e1704,0x10000f3e1705,0x2300223e1706,0x3d1706,0x21001f3d1707,0x20001e3c1708,0x31002e3c1709,0x3e003a3c170a,0x33002f3b170a,0x41003c3b170b,0x43003e3a170c,0x5000493a170d]
  | 43 => #[0x47004139170d,0x55004e39180e,0x60005839180f,0x59005138180f,0x64005b381810,0x5d0055371810,0x69005f371811,0x6d0062361812,0x720066351813,0x7d0070351814,0x77006a341814,0x820073341815,0x7d006e331815,0x870077331816,0x820072321816,0x8d007c321817,0x880077311817,0x8a0079311917,0x90007e301918,0x9600822f1919,0x9c00872e191a,0xa2008b2d191b,0x9e00872c191b,0xa900902c191c,0xa4008c2b191c,0xaf00942b191d,0xab00902a191d,0xb2009529191e,0xb40098291a1e,0xb00094281a1e,0xbb009d281a1f,0xbd00a0281b1f,0xb30097281b1e,0xa7008e281b1d,0xac0092291b1d,0xa00089291b1c,0xa5008d2a1b1c,0x9900842a1b1b,0x9e00882b1b1b,0x93007f2b1b1a,0x8700752b1b19,0x8c00792c1b19,0x80006f2c1b18,0x8500742d1b18,0x7b006c2d1c17,0x7400662e1c16,0x67005a2e1c15,0x6d00612f1c15,0x5f00542f1c14,0x66005b301c14,0x58004e301c13,0x510048311c12,0x4a0042321c11,0x3b0031321c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x2d0021351c0c,0x2d0021361c0c,0x28001e361c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07]
  | 44 => #[0xa00073a1c06,0x11000c3a1d06,0x700053b1d05,0x700053c1d05,0x3c1d04,0x3c1d03,0x3d1d02,0x3e1d01,0x3e1d00,0x3f1d00,0x401d00,0xe000e401d01,0x1a0019401d02,0x2e002e411d03,0x360036411d04,0x3f003e411d05,0x450044421d05,0x4d004b421d06,0x550053421d07,0x5c005a421d08,0x640061421d09,0x70006c431d0a,0x770073431d0b,0x7f007a431d0c,0x870081431d0d,0xc800b8411e16,0xd000be411e17,0xce00bc401e17,0xd600c2401e18,0xdb00c63f1e19,0xe300cc3f1e1a,0xe000c93e1e1a,0xe800cf3e1e1b,0xe500cc3d1e1b,0xed00d33d1e1c,0xd600bb301e1e,0xbf00a82f1e1c,0x9500842f1e18,0x89007b2f1e17,0x77006b301e15,0x55004c311e12,0x460035321e10,0x430032331e0f,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x1800123a1d07,0x3d1d03,0x200020411d01,0x270027411d02,0x370036421d03,0x3e003d421d04,0x440044431d04,0x4b004a431d05,0x570056441d06,0x5e005c441d07,0x690067451d08,0x740071461d09,0x7b0077461d0a,0x7e007b471d0a,0x8c0087471d0c,0x960090481d0d,0xa6009e491d0f,0xb700ad4a1d11]
  | 45 => #[0xc700ba4b1d13,0xcf00c04c1c14,0xd600c64c1c15,0xdf00cd4d1c16,0xe600d24d1c17,0xed00d74d1c18,0xf500dc4d1c19,0xfc00e14d1c1a,0xfe00e34e1c1a,0x10300e64d1c1b,0x10500e84e1c1b,0x10a00eb4d1c1c,0x11200ef4d1c1d,0x11900f44d1c1e,0x11700f24c1c1e,0x11600f04c1b1e,0x11c00f34b1b1f,0x11a00f14a1b1f,0x11800f0491b1f,0x11700ef481b1f,0x11500ed471b1f,0x11300ec461b1f,0x10c00e7461b1e,0x10a00e6451b1e,0x10800e4441b1e,0x10000df441b1d,0xff00dd441a1d,0xfd00db431a1d,0xf300d4421a1c,0xea00ce411a1b,0xe000c6401a1a,0xd800c1401a19,0xd500be3f1a19,0xcd00b83f1a18,0xca00b53e1a18,0xc200af3e1a17,0xba00a83e1a16,0xb400a33d1916,0xac009c3d1915,0xa400963d1914,0x97008b3c1913,0x8f00833c1912,0x86007c3c1911,0x7d00743c1910,0x74006c3c190f,0x6b00643c190e,0x61005b3c190d,0x5700523c190c,0x4c00483c190b,0x3f003c3c180a,0x32002f3c1809,0x22001f3c1808,0x3c1807,0x600043d1806,0x3d1805,0x3d1804,0x3e1803,0x3e1802,0x3e1801,0x401500,0xd000d401501,0x180018401502,0x2d002c411503,0x340033411504]
  | 46 => #[0x430042421505,0x4a0048421506,0x560054431507,0x5d005a431508,0x680064441509,0x6e006a44140a,0x79007345140b,0x83007c46140c,0x93008a47140e,0x9c009248140f,0xa30097481410,0xac009e491411,0xb400a34a1312,0xba00a84a1313,0xc300ae4b1314,0xcb00b44c1315,0xd200b84c1316,0xd400ba4d1316,0xdc00c04e1317,0xe500c54f1318,0xe900c44f1219,0xf100c950121a,0xf900cc51121b,0x10100d052121c,0x10900d353121d,0x10700ce53111d,0x10d00cf53111e,0x10f00d054111e,0x11500d154111f,0x11200ca54101f,0x11100ca53101f,0x10e00c2530f1f,0x10800c2530f1e,0x10600c1520f1e,0x10100c0520f1d,0xff00bf510f1d,0xf900be510f1c,0xf400b6500e1c,0xed00b44f0e1b,0xe700b34f0e1a,0xe500b24e0e1a,0xdf00b04e0e19,0xdd00af4d0e19,0xd700ad4d0e18,0xd300a64c0d18,0xcd00a44c0d17,0xcb00a24b0d17,0xc500a04b0d16,0xbd009c4a0d15,0xb40098490d14,0xae0095490d13,0xac0092480d13,0xa6008f480d12,0xa10089470c12,0x9b0086470c11,0x930080460c10,0x8d007c460c0f,0x8a007a450c0f,0x840076450c0e,0x7e0071450c0d,0x7a006e440c0d,0x74006a440c0c,0x6a0061430c0b,0x63005b430b0a]
  | 47 => #[0x5c0056430b09,0x51004c420b08,0x4b0047420b07,0x3e003b410b06,0x370035410b05,0x31002f410b04,0x260025400a04,0x1e001d400a03,0x150015400a02,0x400a00,0x3f0a00,0x3f0a01,0x3f0a02,0x3e0903,0x3e0904,0x3e0905,0xf000c3e0906,0x20001c3e0907,0x2c00273e0908,0x3600303e0909,0x34002d3e0809,0x3d00353e080a,0x46003c3e080b,0x4e00423e080c,0x5500473e080d,0x5d004c3e080e,0x6400513e080f,0x6e00553f0710,0x7400583f0711,0x7b005b3f0712,0x80005f400712,0x860061400713,0x8c0062400714,0x950065410715,0x9b0066410716,0x96005c410616,0x9e005d420617,0xa6005e430618,0xab005e430619,0xae005e440619,0xb3005e44061a,0xaf005045051a,0xb4005045051b,0xb6005046051b,0xbb005046051c,0xbd005547051c,0xc1005547051d,0xc3005b48051d,0xbb005b48041d,0xbd006049041d,0xc0006049041e,0xc200654a041e,0xc8006a4b041f,0xbc006f4c031f,0xbe00744d031f,0xc000784e031f,0xc1007c4f031f,0xad007c4f021f,0xab007c4f021e,0xad008150021e,0xab008150021d,0x84008150011d,0x84008150011c,0x84008150011b]
  | 48 => #[0x81008150001a,0x7c007c4f001a,0x7c007c4f0019,0x7c007c4f0018,0x7c007c4f0017,0x7800784e0017,0x7800784e0016,0x7800784e0015,0x7400744d0015,0x7400744d0014,0x6f006f4c0013,0x6f006f4c0012,0x6a006a4b0011,0x6500654a0010,0x6500654a000f,0x60006049000e,0x60006049000d,0x5b005b48000c,0x55005547000b,0x4f004f46000a,0x37010a,0x37020a,0x37020b,0x36020c,0x36020d,0x35020e,0x35020f,0x340210,0x340312,0x330312,0x330313,0x330314,0x3a0019330417,0x46001f330418,0x500024330419,0x59002833041a,0x62002c33041b,0x6d003833051b,0x75003b33051c,0x7a003e34051c,0x81004034051d,0x86004335051d,0x96005035061e,0x9a005236061e,0x9e005437061e,0xa4005637061f,0xa8005738061f,0xaf006338071f,0xb3006439071f,0xb700663a071f,0xba00673b071f,0xbe00683c071f,0xc700743d081f,0xc400743e081e,0xc700753f081e,0xc200753f081d,0xc5007640081d,0xca008040091d,0xcc008141091d,0xc6008041091c,0xc8008142091c,0xc2008042091b,0xbf008043091a,0xc20089430a1a]
  | 49 => #[0xbc0087430a19,0xbf0089440a19,0xb90087440a18,0xb30085440a17,0xaf0085450a16,0xa90083450a15,0xa60086450b14,0xa00084450b13,0x9a0081450b12,0x94007d450b11,0x8e007a450b10,0x880077450b0f,0x78006d450c0c,0x6e0065440c0b,0x680061440c0a,0x62005c440c09,0x570052430c08,0x51004d430c07,0x52004e430d07,0x4c0049430d06,0x460043420d06,0x40003e420d05,0x3a0038420d04,0x2b002a410d03,0x250024410d02,0x200020410d01,0x3f0e00,0x3e0e00,0x3e0e01,0x3d0e02,0x3c0e03,0x3c0e04,0x3b0e04,0x3b0e05,0x3a0e06,0x390e07,0x390f08,0x380f08,0x380f09,0x370f0a,0x360f0b,0x360f0c,0x350f0c,0x350f0d,0x340f0d,0x340f0e,0x340f0f,0x33100f,0x1b0012331010,0x321010,0x24001a321011,0x2d0021311012,0x400032311013,0x340027301013,0x460037301014,0x3c002d2f1014,0x4c003c2f1015,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a]
  | 50 => #[0x8000662a121b,0x8c006f2a121c,0x87006a29121c,0x92007329121d,0x98007728121e,0x9c007b28131e,0xa6008328131f,0xab008729131f,0xae008b29141f,0xb2008f2a141f,0xac008b2b141e,0xb0008f2c141e,0xaa008b2d141d,0xad008f2d151d,0xb100922e151d,0xa7008b2e151c,0xab008f2f151c,0xa6008b30151b,0xa0008731151a,0xa4008b32151a,0x9b0084321519,0x9f0088331519,0x950080331518,0x9c0087341618,0x970084351617,0x920081361616,0x890079361615,0x8e007d371615,0x840075371614,0x89007a381614,0x800072381613,0x7b006f391612,0x77006d3a1611,0x6e00643a1610,0x6f00663a1710,0x6c00633b170f,0x62005b3b170e,0x5f00583c170d,0x55004f3c170c,0x5c00573d170c,0x52004e3d170b,0x4800443d170a,0x4700443e1709,0x3c003a3e1708,0x31002f3e1707,0x3300313f1706,0x3300313f1806,0x2800273f1805,0x1a00193f1804,0x3f1803,0x3f1802,0x3f1801,0x3e1804,0x1200113e1905,0x2500233e1906,0x900083d1906,0x2300213d1907,0x2300213c1908,0x3300303c1909,0x40003d3c190a,0x3500323b190a,0x43003f3b190b,0x4600413a190c,0x52004c3a190d]
  | 51 => #[0x4a004439190d,0x56004f39190e,0x61005a39190f,0x5a005338190f,0x66005d381910,0x5f0056371910,0x6a0061371911,0x6c0062371a11,0x700066361a12,0x76006a351a13,0x800074351a14,0x7b006e341a14,0x860078341a15,0x800073331a15,0x8b007c331a16,0x860077321a16,0x910080321a17,0x8c007c311a17,0x920080301a18,0x9800852f1a19,0x9e00892e1a1a,0xa700912d1b1b,0xa2008c2c1b1b,0xad00952c1b1c,0xa900912b1b1c,0xb4009a2b1b1d,0xb000962a1b1d,0xb7009b291b1e,0xc000a3281c1f,0xb5009a281c1e,0xaa0091281c1d,0xae0095291c1d,0xa3008c291c1c,0xa700902a1c1c,0x9c00872a1c1b,0xa0008b2b1c1b,0x9500812b1c1a,0x8900772b1c19,0x8e007c2c1c19,0x8400742c1d18,0x8900792d1d18,0x7d006e2d1d17,0x7600682e1d16,0x69005d2e1d15,0x6f00632f1d15,0x6100562f1d14,0x68005d301d14,0x5a0050301d13,0x53004a311d12,0x4c0044321d11,0x400033321d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026351d0c,0x330026361d0c,0x2e0022361d0b,0x2a001f371d0a,0x2f002e411e03,0x370036411e04,0x3f003e411e05,0x450044421e05,0x4d004c421e06,0x550053421e07]
  | 52 => #[0x5d005a421e08,0x650062421e09,0x70006d431e0a,0x780074431e0b,0x80007b431e0c,0x870081431e0d,0x8f0088431e0e,0x97008f431e0f,0x9e0096431e10,0xa6009c431e11,0xab00a0421e12,0xb300a7421e13,0xbb00ad421e14,0xc000b2411e15,0xa800952f1d1a,0x9e008c2f1d19,0x9300822f1d18,0x8700782f1d17,0x8d007d301d17,0x810073301d16,0x750069301d15,0x6f0063311d14,0x610057311d13,0x5b0052321d12,0x45003d331d10,0x2e0022371d0b,0x200020411c01,0x370036421c03,0x440044431c04,0x4b004a431c05,0x570056441c06,0x5e005c441c07,0x690066451c08,0x740071461c09,0x7a0077461c0a,0x7e007a471c0a,0x850080471c0b,0x8b0086471c0c,0x8f0089481c0c,0x95008f481c0d,0x9f0098491c0e,0xa6009e491c0f,0xa800a04a1c0f,0xaf00a64a1c10,0xb600ab4a1c11,0xbf00b34b1c12,0xc600b94b1c13,0xc800ba4c1b13,0xce00bf4c1b14,0xd500c44c1b15,0xde00cb4d1b16,0xe500d04d1b17,0xec00d54d1b18,0xf300da4d1b19,0xfa00df4d1b1a,0xfc00e14e1b1a,0x10200e44d1b1b,0x10300e54e1b1b,0x10900e84d1b1c,0x11000ed4d1b1d,0x10f00ea4d1a1d,0x11600ee4d1a1e,0x11400ed4c1a1e,0x11a00ef4b1a1f]
  | 53 => #[0x11800ee4a1a1f,0x11700ed491a1f,0x11500ec481a1f,0x11300e848191f,0x11100e747191f,0x11000e646191f,0x10800e146191e,0x10600e045191e,0x10500de44191e,0xfd00da44191d,0xfb00d843191d,0xf200d242191c,0xe800cb41191b,0xe600c841181b,0xdd00c140181a,0xd500bc401819,0xd200b93f1819,0xca00b43f1818,0xc700b03e1818,0xbf00aa3e1817,0xb700a43e1816,0xb300a13d1816,0xab009a3d1815,0xa300943d1814,0x9600893c1813,0x9500873c1713,0x8c00803c1712,0x8400793c1711,0x7b00713c1710,0x7200693c170f,0x6800613c170e,0x4a00453c170b,0x30002d3c1609,0x1f001c3c1608,0x3c1607,0x3d1606,0x3d1605,0x3d1604,0x3e1603,0x3e1602,0x3e1601]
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
  k < 3433 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3424 : ∀ i : Fin 9, validPacked (3424+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3433) : validPacked i := by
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

def localPhase0 : Phase := ⟨146,36,640,16⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x1a00190018001800170016001500140013001200110010000f000e000d000c,0x23002300230022002200210021002100200020001f001f001e001d001c001b,0x2a002a002a002a002900290028002800280027002600260025002400240024,0x2e002e002e002e002d002d002d002d002d002d002d002c002b002b002b002b,0x3400340034003400330033003300320031003100310030002f002f002e002e,0x3d003c003b003a003900390038003800370037003700360036003600350035,0x490049004800470046004500450044004300430042004100400040003f003e,0x54005300530052005100510050004f004f004e004d004d004c004b004b004a,0x5f005e005e005d005c005c005b005a005a0059005800580057005700560055,0x69006800680067006700660065006500640064006300620062006100600060,0x730073007200710071007000700070006f006e006d006d006c006c006b006a,0x80007f007e007d007c007c007c007b007a007a007900780077007600750074,0x86008500850085008500840084008400840083008300830082008200810080,0x8c008c008b008b008b008a0089008900890089008900880087008600860086,0x950095009400940093009200910091009100900090008f008e008e008d008c,0xa200a100a0009f009e009e009d009c009b009a009900990098009700960096,0xaf00af00ae00ad00ac00ab00aa00aa00a900a800a800a700a600a500a400a3,0xba00ba00b900b900b800b700b600b600b500b400b300b300b200b200b100b0,0xc800c700c600c600c500c400c300c200c100c000bf00be00bd00bd00bc00bb,0xd100d000d000cf00cf00ce00ce00cd00cd00cc00cc00cb00ca00c900c900c8,0xd800d700d700d600d600d500d500d500d500d400d400d400d300d300d200d1,0xdf00de00de00dd00dd00dd00dc00dc00dc00db00db00da00d900d900d900d8,0xe500e500e500e400e300e300e200e200e200e100e100e000e000e000df00df,0xee00ee00ed00ed00ec00eb00ea00ea00ea00e900e900e900e800e700e700e6,0xf800f700f600f600f500f500f400f400f300f200f200f100f100f000f000ef,0x1040103010201010100010000ff00fe00fd00fd00fc00fc00fb00fa00fa00f9,0xb901110110010f010e010e010d010c010b010b010a01090108010701060105,0x11d011c011b011a01190118011701160115011501140113011200bb00ba00ba,0x12a0129012801270127012601260125012401230122012101210120011f011e,0x13201320132013101300130012f012e012e012d012d012d012c012c012b012b,0x137013601360135013501350135013501350134013401330133013301330132,0x13d013c013b013b013b013a013a013901380138013801380138013701370137,0x1480147014601450144014401430142014101410140013f013f013e013e013d,0x1520152015101500150014f014f014e014d014c014b014a014a014901490148,0x15e015e015d015c015c015b015a015901580157015601550155015401530153,0x16601660163016401640165016501650165016401630162016101600160015f,0x17301720172017101700170016f016e016d016c016b016a005d016901680167,0x17e017d017c017b017b017a017a017901780177017601760175017501740174,0x1870186018601850184018301830182018201820181018101800180017f017f,0x18e018e018d018d018d018c018c018b018b018b018a018a0189018801880188,0x18f018f018f018f018f018e018e018e018e018e018e018e018e018e018e018e,0x19801970196019601950194019401930193019201920191019101910190018f,0x1a301a201a201a101a101a0019f019e019d019c019c019b019b019a01990198,0x1b001af01ae01ad01ac01ab01aa01a901a801a701a601a601a501a501a401a3,0x1be01bd01bc01bc01bb01bb01ba01b901b801b701b601b501b401b301b201b1,0x1c701c701c601c601c501c401c401c301c20008000701c101c101c001bf01bf,0x1d101d101d001cf01ce01ce01cd01cd01cc01cc01cb01cb01ca01c901c901c8,0x1db01db01da01da01da01d901d901d801d801d701d601d601d501d401d301d2,0x1e301e201e201e201e101e101e101e001e001df01de01de01dd01dd01dc01db,0x1e901e901e801e701e701e701e601e601e601e501e501e501e401e401e401e3,0x1ef01ef01ee01ee01ee01ed01ed01ed01ec01ec01ec01eb01eb01ea01ea01e9,0x1f801f701f601f601f501f501f401f301f201f201f201f101f101f001f001f0,0x203020302020201020001ff01fe01fd01fc01fc01fb01fa01fa01f901f901f8,0x20f020f020e020e020d020d020c020b020a0209020802080207020602050204,0x21c021b021b021a021902180217021602160215021402140213021202110210,0x2260226022502240223022302220222022102200220021f021e021e021d021d,0x22f022f022e022e022e022d022d022d022c022c022b022b022a022902280227,0x234023402330233023302320232023202310231023102310230023002300230,0x239023902380238023802370237023702370236023602360235023502350235,0x2430242024102400240023f023e023d023d023d023c023c023c023b023b023a,0x24d024c024b024b024a02490248024802470246024601d801d7024502450244,0x25702560255025502540254025302520252025102510250024f024f024e024e,0x2610260025f025e025d025d025c025b025b025a0259025902580257]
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

def localPhase1 : Phase := ⟨146,36,656,16⟩
def refs1 : Array ℕ := #[0x264000a0009000900080007000701c10263026301bf026201bd01bd01bc01bb,0x1a0272027102710270026f026e026d026c026b026a02690268026702660265,0x278027802780277027702760276027602750275027402740273001d001c001b,0x2f002f002f002f00300030027c027c027c027b027a00260025027902790279,0x27e027e027e027e027d027d027d027d027d027d027d002d002e002e002e002e,0x28302830283028302820282028202810280028002800031027f027f027e027e,0x28c028b028a0289028802880287028702860286028602850285028502840284,0x298029802970296029502940294029302920292029102910290028f028e028d,0x2a302a202a202a102a002a0029f029e029e029d029c029c029b029a029a0299,0x15c015d015d02a802a7016802a602a502a50163016401640165016502a402a4,0x2b202b102b102b002b002af02ae02ae02ad02ac02ab02aa02aa02a9015b015b,0x2bd02bc02bb02ba02ba02b902b902b902b802b802b702b702b602b502b402b3,0x2c902c902c802c702c602c502c502c402c302c302c202c102c002c002bf02be,0x2d002cf02cf02cf02cf02ce02ce02ce02ce02cd02cd02cc02cb02cb02ca02c9,0x2d602d602d502d502d502d402d302d302d302d302d302d302d202d102d102d0,0x2de02de02dd02dd02dc02db02da02da02da02d902d902d802d702d702d602d6,0x2eb02ea02e902e802e702e702e602e502e402e402e302e302e202e102e002df,0x2f802f802f702f602f502f402f302f302f202f102f102f002ef02ee02ed02ec,0x2fe02fe02fd02fd02fc02fb010e010e010d010c010b010b010a010a02fa02f9,0x30c030b030a030a0309030803070306030503040303030203010301030002ff,0x3150314031403130313031203120311031103100310030f030e030d030d030c,0x31c031b031b031a031a03190319031903190318031803170316031603150315,0xdf00de00de00dd00dd00dd00dc00dc00dc00db00db031e031d031d031d031c,0x321032103210320031f00e300e200e200e200e100e100e000e000e000df00df,0x32c032b032a032a032903280327032703270326032603250324032303230322,0x3360336033503350334033403330332033103300330032f032f032e032e032d,0x343034203410340033f033f033e033d033c033c033b033a0339033803380337,0x34f034e034d034c034b034b034a03490348034803470346034502f9034402f8,0x35d035c035b035a035903580357035603550355035403530352035103500350,0x36a0369036803670367036603660365036403630362036103610360035f035e,0x37303720372037103700370036f036f036f036e036e036d036c036c036b036b,0x377037703770376037603750375037503750374037403740374037403740373,0x37e037d037c037c037c037b037b037a03790379037903780378037703770377,0x388038703860385038403840383038203810381038003800380037f037f037e,0x3920392039103900390038f038f038e038d038c038b038a038a038903890388,0x39a039a005e005f005f00600399039903980397039603950395039403930393,0x39d039c0059005800580057005700570057005800590059039c01670167039b,0x3aa03a903a903a803a703a703a603a503a403a303a203a103a003a0039f039e,0x3b503b403b303b203b203b103b103b003af03ae03ad03ad03ac03ac03ab03ab,0x3be03bd03bd03bc03bb03ba03ba03b903b903b903b803b803b703b703b603b6,0x3c403c403c303c303c3018d018d03c203c203c203c103c103c003bf03bf03bf,0x3c503c503c503c503c503c403c403c403c403c403c403c403c403c403c403c4,0x3cd03cc03cb0196019503ca03ca03c903c903c803c803c703c703c703c603c5,0x1a301a201a203d603d603d503d403d303d203d103d103d003d003cf03ce03cd,0x3e303e203e103e003df03de03dd03dc03db03da03d903d903d803d803d701a3,0x3e60002000100010000000003e50260025f01b701b601b501b401b301b203e4,0x1c701c701c601c601c501c401c401c301c201c203e80006000603e700040004,0x3f103f103f003ef03ee03ee03ed03ed03ec03ec03eb03eb03ea03e903e901c8,0x1db01db01da01da01da01d901d901d801d801d701d601d601d501d401d301d3,0x3f903f803f803f803f703f703f703f603f603f503f403f403f303f303f201db,0x1e901e901e801e701e701e701e601e601e601e501e501e501e401e401e403f9,0x1ef01ef01ee01ee01ee01ed01ed01ed01ec01ec01ec01eb01eb01ea01ea01e9,0x3fc03fb03fa01f601f501f501f401f301f201f201f201f101f101f001f001f0,0x20302030202040504040403040204010400040003ff03fe03fe03fd03fd03fc,0x20f020f020e020e020d020d020c020b020a0209020802080207020602050204,0x21c021b021b021a021902180217021602160215021402140213021202110210,0x40e040e040d040c040b040b040a040a04090408040804070406021e021d021d,0x22f022f022e022e022e022d022d022d022c022c022b022b022a022a0410040f,0x234023402330233023302320232023202310231023102310230023002300230,0x411023902380238023802370237023702370236023602360235023502350235,0x243024304190418041804170416041504150415041404140414041304130412,0x41a024c024b024b024a02490248024802470246024601d801d7024502450244,0x257042304220422042104210420041f041f041e041e041d041c041c041b041b,0x1bb01bb042601b901b804250424025d025c025b025b025a0259025902580257]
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

def localPhase2 : Phase := ⟨182,37,640,16⟩
def refs2 : Array ℕ := #[0xc000a04280428000804270007000603e70005000403e60002000200010000,0x42f042e042d0018042c00160016042b0014042a00110011000f000f0429000c,0x43500230023043400220433043300210432043204310431001e001e0430001c,0x2a002a002a002a002a00290028002800280028002600260026043600240024,0x2e002e002e002e002e002e002e002e002e002e002e002b002b002b002b002b,0x43b043a043a043a043904390439003304380438043800300030003004370437,0x4430443044204420441044104400440043f043e043e043d043d043d043c043c,0x44d044d00480048044c044b044b044a0449044904480447044604450444003f,0x5400530053045200510051005004510451004e04500450004c044f044f044e,0x5f005e005e005d005c005c0453039c039c0059005800580057005700560055,0x45f045e045d045c045c045b045a045904580458045704560456045504540454,0x46904690468046704670466046604660465046404630462046104610460045f,0x474047304720471047104700470007d046f046f046e046d046d046c046b046a,0x478008700870087008704770477047704770476047604760084008404750474,0x47d047d047c047c047c047c047b047b047b047a047a04790478047804780478,0x9500950482048204810092009104800480047f047f008e008e008e047e047d,0xa200a100a0009f009e009e009c009c009b0484009900990097009700960483,0xaf00af00ae00ad00ad00ab048500aa00a900a800a800a700a600a500a400a3,0xba048600b900b900b800b700b600b600b500b400b300b300b200b200b100b0,0x48d00c7048c048c048b00c4048a00c100c1048900be00be0488048800bc0487,0x4960495049504940494049304930492049204910490048f048f048e048e048d,0x49d049c049c049c049c049b049b049b049b049a049904990498049804970496,0xe100e100e000e000e000df00df00df00de00de00de049e049e049e049d049d,0x4a604a504a504a504a404a304a304a204a204a104a004a004a0049f049f049f,0x4af04af04ae04ae04ad04ac04ab04ab04ab04aa04a904a904a804a804a704a6,0x4b904b804b704b704b604b504b404b404b304b204b204b104b104b004b004af,0x104010301010101010004be00ff00fe04bd04bd04bc04bc00fb04bb04bb04ba,0xb90111011002fb010e010e010d010c010b010b010a01090108010701060105,0x11d011c011b011a01190118011701160115011501140113011200bb00ba00ba,0x12a0129012801270127012601260125012401230122012101210120011f011e,0x13201320132013101300130012f012e012e012d012d012d012c012c012b012b,0x13804c104c104c10136013601360136013604c004c004bf04bf04bf04bf0132,0x4c604c504c404c4013c04c304c304c204c204c204c201390139013901390138,0x4d204d104d004cf04ce04cd04cd04cc04cb04cb04ca04c904c804c704c704c6,0x4df04de04dd04dc04db04da04da04d904d904d804d704d604d504d404d304d2,0x15e015e04e804e704e704e602a904e504e404e3015704e204e204e104e004e0,0x2a5016601630164016401650165016502a402a302a204ea04e901600160015f,0x4f204f104f104f004ef04ef04ee016f04ed04ec016b016b04eb0169016802a6,0x4ff04fe04fd04fc04fb04fa04f904f804f704f704f604f604f504f504f404f3,0x189050b050a050a0509050805070506050605050504050305020501050004ff,0x18e018e018e018e018e050f050f050e050d050d050d050d050c050c01890189,0x18f018f018f018f018f018e018e018e018e018e018e018e018e018e018e018e,0x19801970196019601950194019401930193019201920191019101910190018f,0x1a301a201a201a101a101a0019f019e019d019c019c019b019b019a01990198,0x1b0051501ae01ae01ac01ac01aa051401a90513051201a6051101a5051001a3,0x26201bd01bc01bc01bb01bb01bb01b901b801b701b601b501b401b301b20516,0x51d051d051c051c01c501c4051b051a05190518000701c10517026301bf01bf,0x526052605250525052405240523052305220522052105210520051f051f051e,0x52f052f052e052d052d052c052b052a052a052a024702470248052905280527,0x536053605360536053505350534053405330533053205310531053105300530,0x53b053a05390539053805380538053801e801e801e801e701e701e701e60537,0x5410541053f0540053f053e053e053e053d053d053d053d053c053b053b053b,0x54a054905480548054705470546054605450545054505440544054305430542,0x203020302020201020001ff01fd01fd054d054d01fb054c054c01f9054b054a,0x20f020f020e020e020d020d020c020b020a0209020802080207020602050204,0x54e021b021b021a021902180217021602160215021402140213021202110210,0x5520552022402240551055102220222055002200220054f021e021e021d021d,0x559055905580558055805570557055705560556055505550554055302270227,0x2360236055d055d055d055c055c055c055b055b055b055b055a055a055a055a,0x55f055f055f055f055e055e0239023902390239023802380238023702370237,0x567056605660565056505650564056405630563056205610561056105600560,0x5700570056f056f056e056d056c056c056b056a056a052a0569056805680568,0x57a057905780578057705770576057505750574057405730572057205710571,0x2610260025f025e057e057e025c025b025b057d057c057c057b057a]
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

def localPhase3 : Phase := ⟨182,37,656,16⟩
def refs3 : Array ℕ := #[0x265000a0428042800080427000701c101c0026301bf01be01bd01bd01bc01bb,0x42f001a058302710582026f026f0581026d0580026a026a02680268057f0265,0x588027802780587027705860586027605850585058405840273001e0430001c,0x2f002f002f002f002f0030027c027c027c027c027a00260026058902790279,0x27e027e027e027e027e027e027e027e027e027e027e002e002e002e002e002e,0x58e058d058d058d058c058c058c0282058b058b058b003100310031058a058a,0x5960596059505950594059405930593059205910591059005900590058f058f,0x59f059f02970297059e059d059d059c059b059b059a059a059905980597028e,0x2a302a202a205a402a002a0029f05a305a3029d05a205a2029b05a105a105a0,0x15c015d015d02a802a701680167016601660163016401640165016502a402a4,0x5b005af05ae05ad05ad05ac05ab05aa05a905a805a705a605a605a504e604e6,0x5bb05ba05b905b805b805b705b705b705b605b605b505b405b305b205b105b0,0x5c505c502ca05c405c405c305c305c205c105c105c005bf05bf05be05bd05bc,0x5c905c805c805c805c802d002d002d002d002cf02cf008505c705c705c605c5,0x5cf05cf05ce05ce05ce05cd05cc05cc05cc05cb05cb05cb05ca05ca05ca05c9,0x2de02de05d205d202db02db02da05d105d105d005d002d702d702d705cf05cf,0x2eb02ea02e902e802e702e702e502e502e405d402e302e302e102e102e005d3,0x2f802f802f702f602f602f405d502f302f202f102f102f002ef02ee02ed02ec,0x2fe05d602fd02fd02fc02fb010e010e010d010c010b010b010a010a02fa02f9,0x5dc030b05db05db0308030805da0305030505d90302030205d805d8030005d7,0x5e505e405e405e305e305e205e205e105e105e005df05de05de05dd05dd05dc,0x5ec05eb05eb05eb05eb05ea05ea05ea05ea05e905e805e705e605e605e505e5,0xe100e100e000e000e000df00df00df00de00de00de05ed05ed05ed05ec05ec,0x5f005ef05ef05ef05ee04a304a304a204a204a104a004a004a0049f049f049f,0x5fb05fa05f905f905f805f705f605f605f605f505f405f305f205f205f105f0,0x605060506040604060306020601060005ff05fe05fe05fd05fd05fc05fc05fb,0x343034203400340033f060b033e033d060a060a060906080339060706070606,0x34f034e034d060c034b034b034a03490348034803470346034502f9034402f8,0x35d035c035b035a035903580357035603550355035403530352035103500350,0x36a0369036803670367036603660365036403630362036103610360035f035e,0x37303720372037103700370036f036f036f036e036e036d036c036c036b036b,0x37803780378037803770137013701370137060d060d060d060d060d060d0373,0x612061106100610037d037d037d060f060f060f060f060e060e060e060e0378,0x61d061c061b061a061906180618061706160616061506150614061306130612,0x62a062906280627062606250625062406240623062206210620061f061e061d,0x39a039a062f062e062e045400610061006200630397062d062d062c062b062b,0x632039c005900580058005700570057005606310630063005a401670167039b,0x63b063a063a063906380638063703a60636063503a203a2063403a0039f0633,0x648064706460645064406430642064106400640063f063f063e063e063d063c,0x3c0065206510651065005090184064f064f064e064d064c064b064a06490648,0x3c403c403c403c403c4018e018e065506540654065406540653065303c003c0,0x3c503c503c503c503c503c403c403c403c403c403c403c403c403c403c403c4,0x3cd03cc03cb0196019503ca03ca03c903c903c803c803c703c703c703c603c5,0x1a301a201a203d603d603d503d403d303d203d103d103d003d003cf03ce03cd,0x3e3065b03e103e103df03df03dd065a03dc0659065803d9065703d8065601a3,0x30002000100010000000000000260025f01b701b601b501b401b301b201b2,0x51d051d051c051c01c501c4051b051a0519051903e80006065c000500040004,0x664066406630663066206620661066106600660065f065f065e065d065d051e,0x52f052f052e052d052d052c052b052a052a052a024702470248052905280528,0x1e501e501e501e5066a066a0669066906680668066706660666066606650530,0x53b053a05390539053805380538053801e801e801e801e701e701e701e601e6,0x5410541053f0540053f053e053e053e053d053d053d053d053c053b053b053b,0x66d066c066b0548054705470546054605450545054505440544054305430542,0x20302030202040504040403040104010670067003ff066f066f03fd066e066d,0x20f020f020e020e020d020d020c020b020a0209020802080207020602050204,0x54e021b021b021a021902180217021602160215021402140213021202110210,0x6740674040c040c06730673040a040a06720408040806710406021e021d021d,0x5590559055805580558055705570557055605560555055505540554040f040f,0x2360236055d055d055d055c055c055c055b055b055b055b055a055a055a055a,0x675055f055f055f055e055e0239023902390239023802380238023702370237,0x56705670567067b067b067b067a067a06790679067806770677067706760676,0x67c0570056f056f056e056d056c056c056b056a056a052a0569056805680568,0x57a0685068406840683068306820681068106800680067f067e067e067d067d,0x1bb01bb042601b901b804250686057e025c025b025b057d057c057c057b057a]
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

def localPhase4 : Phase := ⟨146,36,672,32⟩
def refs4 : Array ℕ := #[0x692069106900690068f068e068e068d068c068c068b068a0689068906880687,0x6a106a0069f069f069e069d069c069b069a0699069806970696069506940693,0x6aa06aa06aa06a906a906a806a806a806a706a706a606a606a506a406a306a2,0x6ae06ae06ae06ae02800280028102810281028206ad06ad028306ac06ac06ab,0x6b206b006b006b006b106b106b106b106b106b106b106b106b006b006b006af,0x6b806b806b806b706b606b606b606b506b406b406b406b406b306b306b206b2,0x6c206c106c006bf06be06bd06bc06bc06bb06bb06bb06ba06ba06ba06b906b9,0x6cd06cd06cc06cb06ca06c906c906c806c706c706c606c606c506c506c406c3,0x6d906d806d806d706d606d606d506d406d406d306d206d106d006cf06cf06ce,0x6e406e306e306e206e106e106e006df06df06de06dd06dd06dc06dc06db06da,0x6ef06ee06ee06ed06ed06ec06eb06ea06e906e906e806e706e706e606e506e5,0x6f906f906f806f706f706f606f606f606f506f506f406f306f206f206f106f0,0x705070507040703070207010701070006ff06ff06fe06fd06fc06fc06fb06fa,0x70b070a070a070a070a07090709070907090708070807080707070707060705,0x7110711071007100710070f070e070e070e070e070e070e070d070c070c070b,0x719071907180718071707160715071507150714071407130712071207110711,0x7270726072507240723072207210720071f071f071e071e071d071c071b071a,0x73407340733073207310730072f072f072e072d072d072c072b072a07290728,0x73f073f073e073e073d073c073b073b073a0739073807380737073707360735,0x74d074c074b074b074a07490748074707460745074407430742074207410740,0x75607550755075407540753075307520752075107510750074f074e074e074d,0x31c031b031b031a031a03190319031903190318031803180757075707560756,0x75a075907590758075800dd00dc00dc00dc00db00db031e031d031d031d031c,0x76107600760075f075e075e075d075d075d075c075c075b075b075b075a075a,0x76a076a07690769076807670766076607660765076507650764076307630762,0x7740773077207720771077107700770076f076e076e076d076d076c076c076b,0x780077f077e077d077c077c077b077a07790779077807780777077607760775,0x78b078a078907880787078707860785078407840783078200b100b0078100af,0x7990798079707960795079407930792079107910790078f078e078d078c078c,0x7a607a507a407a307a307a207a207a107a0079f079e079d079d079c079b079a,0x7ae07ae07ae07ad07ac07ab07aa07aa07aa07a907a907a907a807a807a707a7,0x7b107b107b107b007b007b007b007b007b007af07af07af07af07af07af07ae,0x7b707b607b507b507b507b407b407b307b207b207b207b207b207b107b107b1,0x7c207c107c007bf07be07bd07bc07bb07ba07ba07b907b907b907b807b807b7,0x7cc07cc07cb07ca07ca07c907c907c807c707c607c507c407c407c307c307c2,0x7d507d5016a07d407d407d3016e016e07d207d107d007cf07cf07ce07cd07cd,0x39d039d07d707d807d807d907d907d907d907d807d707d7039d0453045307d6,0x7e403a903a907e307e207e207e107e007df07de07dd07dc07db07db07da039e,0x7ec03b403b303b203b207eb07eb07ea07e907e807e707e707e607e607e507e5,0x7f203bd03bd03bc03bb07f107f107f007f007f007ef07ef07ee07ee07ed07ed,0x3c403c403c303c303c303c303c307f607f607f607f507f507f407f307f307f3,0x3c503c503c503c503c507f707f707f707f707f707f707f707f707f707f703c4,0x3cd03cc03cb03cb07fb07fa07fa07f907f907f807f803c703c703c703c603c5,0x80007ff07ff07fe07fe07fd07fc03d303d203d103d103d003d003cf03ce03cd,0x3e303e203e103e003df03de03dd03dc03db03da03d903d903d803d803d70800,0x3e60002000100010000000003e50260025f080408030802080101b301b203e4,0x1c701c701c601c601c501c401c401c301c201c203e80006000603e700040004,0x3f103f103f003ef03ee03ee03ed03ed03ec03ec03eb03eb03ea03e903e901c8,0x1db01db01da01da01da01d901d901d801d801d701d601d601d501d401d301d3,0x1e301e201e201e201e101e101e101e001e001df01de01de01dd01dd01dc01db,0x1e901e901e801e701e701e701e601e601e601e501e501e501e401e401e401e3,0x1ef01ef01ee01ee01ee01ed01ed01ed01ec01ec01ec01eb01eb01ea01ea01e9,0x1f801f701f601f601f501f501f401f301f201f201f201f101f101f001f001f0,0x806080608050201020001ff01fe01fd01fc01fc01fb01fa01fa01f901f901f8,0x81208120811081108100810080f080e080d080c080b080b080a080908080807,0x81f081e081e081d081c081b081a081908190818081708170816081508140813,0x829082908280827082608260825082508240823082308220821082108200820,0x8310831083008300830082f082f082f082e082e082d082d082c082c082b082a,0x837083608350835083508340834083408330833083308330832083208320832,0x83c083c083b083b083b083a083a083a083a0839083908390838083808380838,0x845084508440843084308420841084008400840083f083f083f083e083e083d,0x8510850084f084f084e084d084c084c084b084a084a08490848084708470846,0x85b085a08590859085808580857085608560855085508540853085308520852,0x68706870865086408630862086108610860085f085f085e085d085d085c085b]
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

def localPhase5 : Phase := ⟨182,37,672,32⟩
def refs5 : Array ℕ := #[0x693069108690869068f0868068e068d0867068c068b08660689068906880687,0x86f06a1086e069f086d069d069d086c069b086b0698069806960696086a0693,0x87606aa06aa087506a90874087406a8087308730872087206a506a508710870,0x6ae06ae06ae06ae06ae0280028102810281028106ad06ad06ad087706ac06ab,0x6b206b006b006b006b006b006b006b006b006b006b006b006b006b006b006af,0x87d087c087c087b087a087a087a06b608790879087906b406b406b408780878,0x8860886088508850884088308820882088108800880087f087f087f087e087e,0x88f088f06cc06cc088e088d088d088c088b088b088a088a08890888088706c4,0x6d906d806d8089506d606d606d50894089406d30893089206d0089108910890,0x6e406e306e306e206e106e108970896089606de06dd06dd06dc06dc06db06da,0x8a308a208a108a008a0089f089e089d089c089c089b089a089a089908980898,0x8ac08ac08ab08aa08aa08a908a908a908a808a808a708a608a508a508a408a3,0x8b608b6070608b508b508b408b408b308b208b208b108b008b008af08ae08ad,0x8bb08ba08ba08ba08ba070b070b070b070b08b908b908b908b808b808b708b6,0x8c108c108c008c008c008bf08be08be08be08bd08bd08bd08bc08bc08bc08bb,0x719071908c408c407160716071508c308c308c208c207120712071208c108c1,0x7270726072507240723072207200720071f08c6071e071e071c071c071b08c5,0x7340734073307320732073008c7072f072e072d072d072c072b072a07290728,0x73f08c8073e073e073d073c073b073b073a0739073807380737073707360735,0x8cf074c08ce08ce0749074908cd0746074608cc08cb074308ca08ca074108c9,0x8d808d708d708d608d608d508d508d408d408d308d208d108d108d008d008cf,0x5ec05eb05eb05eb05eb05ea05ea05ea05ea05e905e805e808d908d908d808d8,0x8da08da075b075b075b00df00df00df00de00de00de05ed05ed05ed05ec05ec,0x8e308e208e208e208e108e008e008df08df08de08dd08dc08dc08db08db08db,0x8ec08ec08eb08eb08ea08e908e808e808e808e708e608e608e508e508e408e3,0x8f608f508f408f408f308f208f108f108f008ef08ef08ee08ee08ed08ed08ec,0x780077f077d077d077c08fb077b077a08fa08fa08f908f9077708f808f808f7,0x78b078a078908fc0787078707860785078407840783078200b100b0078100af,0x7990798079707960795079407930792079107910790078f078e078d078c078c,0x7a607a507a407a307a307a207a207a107a0079f079e079d079d079c079b079a,0x7ae07ae07ae07ad07ac07ab07aa07aa07aa07a907a907a907a807a807a707a7,0x37903790379037907b107b107b107b107b108fd08fd08fd08fd08fd08fd07ae,0x901090008ff08ff07b607b607b608fe08fe08fe08fe07b307b3037a037a0379,0x90c090b090a0909090809070907090609050905090409040903090209020901,0x91909180917091609150914091409130913091209110910090f090e090d090c,0x7d507d50922092109210920091f091f091e091d07d1091c091c091b091a091a,0x632039d07d707d807d807d907d907d9005500540053005304520453045307d6,0x929063a063a092809270927092607e10925092407dd07dd092307db07da0633,0x932064706460645064409310930092f092e092e092d092d092c092c092b092a,0x7f40652065106510650065003bb093909390938093709360935093409330932,0x3c403c403c403c403c403c403c4018f093b093b093b093b093a093a07f407f4,0x3c503c503c503c503c507f707f707f707f707f707f707f707f707f707f703c4,0x3cd03cc03cb03cb07fb07fa07fa07f907f907f807f803c703c703c703c603c5,0x80007ff07ff07fe07fe07fd07fc03d303d203d103d103d003d003cf03ce03cd,0x3e3065b03e103e103df03df03dd065a03dc0659065803d9065703d806560800,0x30002000100010000000000000260025f080408030802080101b301b201b2,0x51d051d051c051c01c501c4051b051a0519051903e80006065c000500040004,0x664066406630663066206620661066106600660065f065f065e065d065d051e,0x52f052f052e052d052d052c052b052a052a052a024702470248052905280528,0x536053605360536053505350534053405330533053205310531053105300530,0x53b053a05390539053805380538053801e801e801e801e701e701e701e60537,0x5410541053f0540053f053e053e053e053d053d053d053d053c053b053b053b,0x54a054905480548054705470546054605450545054505440544054305430542,0x806080608050201020001ff01fd01fd054d054d01fb054c054c01f9054b054a,0x81208120811081108100810080f080e080d080c080b080b080a080908080807,0x93c081e081e081d081c081b081a081908190818081708170816081508140813,0x940094008270827093f093f08250825093e08230823093d0821082108200820,0x9460946094509450945094409440944094309430942094209410941082a082a,0x839094b094a094a094a09490949094909480948094809480947094709470947,0x94d094d094d094d094c094c083c083c083c083c083b083b083b083a083a083a,0x9540954095409530953095309520952095109510950094f094f094f094e094e,0x95e095e095d095d095c095b095a095a09590958095809570956095509550955,0x9680967096609660965096509640963096309620962096109600960095f095f,0x68706870865086408630862096c096c0860085f085f096b096a096a09690968]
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

def localPhase6 : Phase := ⟨146,73,704,32⟩
def refs6 : Array ℕ := #[0x97809770976097609750974097409730972097209710970096f096f096e096d,0x40004009820041098109800980097f097e097d097c097c097b097a09790978,0x9860985098502860286098402870287098302880289028a028b028b028d003e,0x9880988098808790879087906b606b606b6087a06b706b706b7098709870987,0x98a098a098a098a098a09890989098909890989098909890989098909890989,0x99209920992099109900990098f098e098d098d098c098c098c098c098b098b,0x99d099d099c099c099b099a0999099809970997099609950995099409930993,0x9ab09ab09aa09a909a809a709a609a509a409a409a309a209a109a0099f099e,0x9b709b609b609b509b409b309b209b109b109b009af09af09ae09ad09ad09ac,0x9c209c109c109c009bf09bf09be09bd09bd09bc09bb09ba09b909b909b809b8,0x9cd09cc09cc09cb09cb09ca09c909c909c809c809c709c609c609c509c409c3,0x9d709d709d609d509d509d409d409d409d309d209d109d109d009d009cf09ce,0x9e309e209e209e109e009df09df09de09dd09dc09dc09db09da09da09d909d8,0x9e809e809e809e809e709e709e709e709e609e509e509e409e409e409e309e3,0x9ef09ef09ee09ee09ee09ed09ec09ec09ec09eb09eb09eb09ea09ea09ea09e9,0x9f709f709f609f509f409f409f309f309f309f209f109f009f009f009ef09ef,0xa020a010a010a0009ff09fe09fd09fd09fc09fc09fb09fb09fa09fa09f909f8,0xa0f0a0e0a0d0a0c0a0c0a0b0a0a0a090a080a070a060a050a040a040a030a03,0xa1a0a1a0a190a190a180a170a160a160a150a140a130a130a120a120a110a10,0x74d0a1e074b074b074a074a0748074707470745074407440a1d0a1d0a1c0a1b,0x3150314031403130313075307530752075207510751075007500a1f074e074d,0xa230a220a220a210a2100d500d500d50a2000d400d403170316031603150315,0xa2b0a2a0a2a0a290a290a280a270a270a270a260a260a250a240a240a240a23,0xa320a310a310a300a2f0a2f0a2e0a2e0a2e0a2d0a2d0a2c0a2c0a2c0a2b0a2b,0xa3c0a3c0a3b0a3b0a3a0a390a380a370a370a360a360a360a350a340a340a33,0xa450a440a430a430a420a420a410a410a400a3f0a3f0a3e0a3e0a3d0a3d0a3c,0xa510a500a4f0a4e0a4d0a4d0a4c0a4b0a4a0a4a0a490a490a480a470a470a46,0xa5e0a5d0a5c0a5b0a5a0a5a0a590a580a570a570a560a550a540a530a520a52,0xa6c0a6b0a6a0a690a680a670a660a650a640a640a630a620a610a600a5f0a5f,0xa790a780a770a760a760a750a750a740a730a720a710a700a700a6f0a6e0a6d,0xa820a810a810a800a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7d0a7c0a7b0a7a0a7a,0xa850a850a850a850a850a840a840a840a840a830a830a830a830a830a830a82,0xa8b0a8a0a8a0a8a0a890a890a890a880a880a870a860a860a860a860a860a85,0xa960a950a940a930a920a910a910a900a900a900a8f0a8e0a8d0a8c0a8b0a8b,0xaa10aa10aa00a9f0a9f0a9e0a9e0a9d0a9c0a9b0a9a0a990a980a970a970a96,0xaac0aab07dc0aaa0aaa0aa907e007e00aa80aa70aa60aa50aa50aa40aa30aa2,0xab30aaf0ab00ab10ab10ab20ab20ab20ab20ab10ab00ab00aaf0aae0aae0aad,0xac10ac00abf0abe0abd0abd0abc0abb0aba0ab90ab80ab80ab70ab60ab50ab4,0xacf0ace0acd0acc0acb0aca0ac90ac80ac70ac70ac60ac60ac50ac40ac30ac2,0xad90ad80ad70ad70ad60ad50ad50ad40ad40ad40ad30ad30ad20ad20ad10ad0,0xade0ade0ade0ade0ade0ade0ade0add0add0add0adc0adb03c703c70ada0ada,0xae00ae00ae00ae00ae00adf0adf0ade0ade0ade0ade0ade0ade0ade0ade0ade,0xae90ae80ae70ae70ae60ae50ae50ae40ae40ae30ae30ae20ae20ae20ae10ae0,0xaf40af30af30af20af20af10af00aef0aee0aed0aed0aec0aec0aeb0aea0ae9,0xaff0afe0afd0afd0afc0afc0afb0afa0af90af80af70af70af60af60af50af4,0xb0c0b0b0b0a0b0a0b090b090b080b070b060b060b050b040b030b020b010b00,0xb170b170b160b160b150b140b140b130b120b120b110b100b0f0b0e0b0d0b0d,0x664066406630663066206620661066106600660065f065f065e065d065d0b18,0xb220b220b210b200b200b1f0b1e0b1d0b1d0b1d0b1c0b1c0b1b0b1a0b190528,0x1e501e501e501e5066a066a0669066906680668066706660666066606650665,0x53b053b05390539053905380538053801e801e801e801e701e701e701e601e6,0x54105410540054005400b240b24053e053d053d053d053d053d0b23053b053b,0xb280549054805480b270b2705460546054505450b260b250b25054205420542,0xb2b080608050201020001ff01fd01fd054d054d0b2a054c0b29054b054b054a,0xb0a0b0a0b090b090b070b070b060b2f0b050b040b020b020b010b2e0b2d0b2c,0x93c0b3b0b3a0b390b380b380b370b360b360b350b340b330b320b310b310b30,0xb41094008270b40093f093f0b3f0b3f093e08230b3e093d0b3d0b3d08200b3c,0xb4a0b490b480b470b470b460b460b460b450b450b440b440b430b430b420b42,0xb500b500b4f0b4e0b4e0b4e0b4d0b4d0b4c0b4c0b4c0b4c0b4b0b4b0b4b0b4b,0xb550b540b540b540b530b530b530b520b520b520b510b510b510b510b500b50,0xb5d0b5d0b5d0b5c0b5c0b5c0b5b0b5b0b5a0b590b580b580b570b570b560b56,0xb670b670b660b660b650b640b630b630b620b610b610b600b5f0b5e0b5e0b5e,0xb710b700b6f0b6f0b6e0b6e0b6d0b6c0b6c0b6b0b6b0b6a0b690b690b680b68,0x96d096d0b7a0b7a0b790b780b770b770b760b750b750b740b730b730b720b71]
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

def localPhase7 : Phase := ⟨146,73,736,32⟩
def refs7 : Array ℕ := #[0xb850b840b830b830b820b810b810b800b7f0b7f0b7e0b7d0b7c0b7c0b7b0ab2,0xb8d0b8d0b8c02910b8b0b8a0b8a0b8902940b88029602960b8702980b860b85,0xb950b950b950b940b940b9306bc06bc0b9206bd0b910b900b8f0b8f0b8e0b8e,0xb9b0b9b0b9b0b9a0b9a0b9a0b990b980b98098e0b970b970b970b960b960b96,0xb9d0b9d0b9d0b9d0b9d0b9d0b9d0b9d0b9d0b9d0b9d0b9c0b9c0b9c0b9c0b9c,0xba50ba50ba50ba40ba30ba30ba20ba20ba10ba10ba00ba00ba00ba00b9f0b9e,0xbb00bb00baf0baf0bae0bad0bac0bab0baa0baa0ba90ba80ba80ba70ba60ba6,0xbbd0bbd0bbc0bbb0bba0bb90bb80bb70bb60bb60bb50bb40bb30bb20bb10bb1,0xa550bc80bc80bc70bc60bc50bc40bc30bc30bc20bc10bc10bc00bbf0bbf0bbe,0xbd20bd10bd10bd00bcf0bcf0bce0bcd0bcd0bcc0bcb0bcb0bca0bca0bc90bc9,0xbdd0bdc0bdc0bdb0bdb0bda0bd90bd90bd80bd80bd70bd60bd60bd50bd40bd3,0xbe70be70be60be50be50be40be40be40be30be20be10be10be00be00bdf0bde,0xbf30bf20bf20bf10bf00bef0bef0bee0bed0bec0bec0beb0bea0bea0be90be8,0xbf70bf70bf70bf70bf60bf60bf60bf60bf50bf50bf50bf40bf40bf40bf30bf3,0xbfe0bfe0bfd0bfd0bfd0bfc0bfb0bfb0bfb0bfa0bfa0bfa0bf90bf90bf90bf8,0xc060c060c050c040c030c030c020c020c020c010c000bff0bff0bff0bfe0bfe,0xc100c0f0c0f0c0e0c0d0c0d0c0c0c0c0c0b0c0b0c0a0c0a0c090c090c080c07,0xa0f0a0e0a0d0a0c0a0c0a0b0a0a0a090a080a070a060c130c120c120c110c11,0x73f073f073e073e073d0a170a160a160a150a140a130a130a120a120a110a10,0x30c0c1b0c1a0c1a0c190c190c180c170c170c160c150c140742074207410740,0xc220c210c210c200c2000ce00ce00cd00cd0c1f0c1f0c1e0c1e0c1d0c1c030c,0xc2a0c290c290c280c280c270c270c270c260c250c250c240c230c230c220c22,0xc320c310c310c300c300c300c2f0c2e0c2e0c2d0c2d0c2c0c2b0c2b0c2b0c2a,0xc390c380c380c370c360c360c350c350c350c340c340c330c330c330c320c32,0xc430c430c420c420c410c400c3f0c3e0c3e0c3d0c3d0c3d0c3c0c3b0c3b0c3a,0xbb90c4b0c4a0c4a0c490c490c480c480c470c460c460c450c450c440c440c43,0xc560c550c540c530c520c510c500c4f0c4e0c4e0c4d0c4d0c4c0bbb0bbb0bba,0xc610c600c5f0c5e0c5d0c5d0c5c0c5b0c5a09b909b809b70c590c580c570c57,0xc6f0c6e0c6d0c6c0c6b0c6a0c690c680c670c670c660c650c640c630c620c62,0xc7c0c7b0c7a0c790c790c780c780c770c760c750c740c730c730c720c710c70,0xc830c830c830c820c810c810c800c800c800c7f0c7f0c7f0c7e0c7e0c7d0c7d,0xc860c860c860c860c860c860c860c860c860c850c850c840c840c840c840c83,0xc8c0c8b0c8b0c8b0c8a0c8a0c8a0c890c890c890c880c880c880c870c870c86,0xc970c960c950c940c930c920c920c910c910c910c900c900c8f0c8e0c8d0c8c,0xca20ca10ca00c9f0c9f0c9e0c9e0c9d0c9c0c9b0c9a0c9903b30c980c980c97,0xcae0cad0cac0cab0cab0caa0ca90ca90ca80ca70ca60ca50ca50ca40ca30ca3,0xb780cb10cb20cb30cb3096d096d096d096d0cb30cb20cb20cb10cb00cb00caf,0xcc10cc00cbf0cbe0cbd0cbd0cbc0cbb0cba0cb90cb80cb80cb70cb60cb50cb4,0xcd00ccf0cce0ccd0ccc0ccb0cca0cc90cc80cc80cc70cc60cc50cc40cc30cc2,0xcd90cd80cd70cd70cd60cd50cd50cd40cd40cd40cd30cd30cd20cd20cd10cd1,0xadf0adf0adf0adf0adf0adf0adf0ae00ae00ae00cdb0cdb0ae20ae20cda0cda,0xcdd0cdd0cdd0cdd0cdd0cdc0cdc0cdc0cdc0cdc0cdc0cdc0cdc0adf0adf0adf,0xce60ce50ce40ce40ce30ce20ce20ce10ce10ce00ce00cdf0cdf0cdf0cde0cdd,0xcf10cf00cf00cef0cef0cee0ced0cec0ceb0cea0cea0ce90ce90ce80ce70ce6,0xb2d0b2c0b2b0b2b0cf90cf90cf80cf70cf60cf50cf40cf40cf30cf30cf20cf1,0xb0c0b0b0b0a0b0a0b090b090b080b070b060b060b050b040b030b020b010b01,0xd040d040d030d030d020d010d010d000cff0cff0cfe0cfd0cfc0cfb0cfa0b0d,0xd0d0d0d0d0c0d0c0d0b0d0b0d0a0d0a0d090d090d080d080d070d060d060d05,0xb220b220b210b200b200b1f0b1e0b1d0b1d0b1d0b1c0b1c0b1b0b1a0b190b19,0x1e501e501e501e5066a066a0669066906680668066706660666066606650665,0x53b053b05390539053905380538053801e801e801e801e701e701e701e601e6,0xd0e05410540054005400b240b24053e053d053d053d053d053d0b23053b053b,0xcf00d160d150d150d140d140d130d130d120d120d110d100d100d0f0d0f0d0f,0xb2b0b2b0cf90d190cf80cf70cf50cf50cf40cf40cf30d180cf20cf10cf10d17,0x10b0a0b090b090b070b070b060b2f0b050b040b020b020b010b2e0b2d0b2c,0xd240d230d220d210d200d200d1f0d1e0d1e0d1d0d1c03e70d1b03e603e60d1a,0xd300d300d2f0d2e0d2d0d2d0d2c0d2c0d2b0d2a0d290d280d270d270d260d25,0xd390d380d370d360d360d350d350d350d340d340d330d330d320d320d310d31,0xd3f0d3f0d3e0d3e0d3e0d3e0d3d0d3d0d3c0d3b0d3b0d3b0d3a0d3a0d3a0d3a,0xd450d440d440d440d430d420d420d410d410d410d400d400d400d400d3f0d3f,0xd4d0d4c0d4c0d4b0d4b0d4b0d4a0d4a0d490d490d480d480d470d470d460d46,0xd570d570d560d560d550d540d530d530d520d510d510d500d4f0d4e0d4e0d4e,0xabb0d5f0ca60ca60ca50ca50d5e0d5d0d5d0d5c0d5c0d5b0d5a0d5a0d590d58,0xab20ab20d680d680d670d660d650d650d640d630d630d620d610d610d600abb]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  by_cases hcut0 : γ ≤ ((672:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : φ ≤ ((182:ℝ)*(Real.pi/1024))
    · have hL1 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((656:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hφ.2⟩
      by_cases hcut2 : γ ≤ ((656:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((640:ℝ)*(Real.pi/1024)) ((656:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((656:ℝ)*(Real.pi/1024)) ((672:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hR1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((672:ℝ)*(Real.pi/1024)) ((768:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((704:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((672:ℝ)*(Real.pi/1024)) ((704:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((768:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((736:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((704:ℝ)*(Real.pi/1024)) ((736:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((736:ℝ)*(Real.pi/1024)) ((768:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
