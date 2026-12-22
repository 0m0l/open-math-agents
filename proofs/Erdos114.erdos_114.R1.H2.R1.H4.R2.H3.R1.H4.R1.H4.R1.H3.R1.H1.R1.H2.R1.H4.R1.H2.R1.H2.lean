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
  | 0 => #[0x3f1300,0x401300,0xd000d401301,0x180017401302,0x2c002c411303,0x340033411304,0x420041421305,0x490047421306,0x550052431207,0x5b0058431208,0x660062441209,0x6d006844120a,0x77007145120b,0x7e007645120c,0x81007a46120c,0x88007f46120d,0x91008747120e,0x97008c47120f,0x9a008f48120f,0x9f0091481110,0xa80098491111,0xaf009d491112,0xb1009f4a1112,0xb700a34a1113,0xc000a94b1114,0xc800af4c1115,0xce00b24c1116,0xcf00b14d1016,0xd500b44d1017,0xd700b54e1017,0xdd00b84e1018,0xdf00b94f1018,0xe500bc4f1019,0xed00bf50101a,0xf500c251101b,0xf300bd510f1b,0xfb00bf520f1c,0x10100c0520f1d,0x10200c1530f1d,0x10800c2530f1e,0x10700ba540e1e,0x10d00ba540e1f,0x10900b1540d1f,0x10800b1530d1f,0x10200b1530d1e,0xff00a7530c1e,0xfd00a7520c1e,0xf800a7520c1d,0xf600a7510c1d,0xf000a6510c1c,0xef00a6500c1c,0xe700a54f0c1b,0xe4009b4f0b1b,0xdf009b4f0b1a,0xdd009b4e0b1a,0xd7009a4e0b19,0xd500994d0b19,0xd000994d0b18,0xcd00984c0b18,0xc800974c0b17,0xc3008e4b0a17,0xbe008d4b0a16,0xb6008b4a0a15,0xae0088490a14]
  | 1 => #[0xa80086490a13,0xa60084480a13,0xa00082480a12,0x9d0080470a12,0x98007e470a11,0x960079470911,0x8d0074460910,0x88007246090f,0x84006f45090f,0x7f006c45090e,0x79006945090d,0x75006644090d,0x70006244090c,0x66005b43090b,0x5f005443080a,0x590051430809,0x4e0048420808,0x480043420807,0x3c0038410806,0x350033410805,0x2f002d410804,0x240022400704,0x1c001b400703,0x140013400702,0xb000b400701,0x400700,0x3f0700,0x3f0701,0x3f0702,0x3e0603,0x3e0604,0x3e0605,0x3e0606,0x1800133e0607,0x25001f3e0608,0x2f00273e0609,0x2c00233e0509,0x35002a3e050a,0x3d002f3e050b,0x4500343e050c,0x4c00393e050d,0x53003c3e050e,0x5a00403e050f,0x62003c3f0410,0x68003d3f0411,0x6e003e3f0412,0x730040400412,0x790040400413,0x7e0040400414,0x860041410415,0x7f0032410315,0x830032410316,0x8b0032420317,0x920037430318,0x960037430319,0x980040440319,0x9c004044031a,0x91004845021a,0x94004845021b,0x96004f46021b,0x99004f46021c,0x9b005547021c,0x9d005547021d,0x9f005b48021d]
  | 2 => #[0x80005b48011d,0x81006049011d,0x82006049011e,0x8200654a011e,0x83006a4b011f,0x6f006f4c001f,0x7400744d001f,0x7800784e001f,0x7c007c4f001f,0x7c007c4f001e,0x81008150001e,0x81008150001d,0x81008150001c,0x81008150001b,0x81008150001a,0x7c007c4f001a,0x7c007c4f0019,0x7c007c4f0018,0x7c007c4f0017,0x7800784e0017,0x7800784e0016,0x7800784e0015,0x7400744d0015,0x7400744d0014,0x6f006f4c0013,0x6f006f4c0012,0x6a006a4b0011,0x6500654a0010,0x7400654a0110,0x7200654a010f,0x6d006049010e,0x6b006049010d,0x66005b48010c,0x60005547010b,0x59004f46010a,0x5b004f460209,0x570048450209,0x530048450208,0x500048450207,0x4b0040440207,0x470040440206,0x3e0037430205,0x32002d420204,0x2f002d420203,0x260023410303,0x220021410302,0x200020410301,0x400300,0x3f0300,0x3e0300,0x3e0301,0x3d0302,0x3c0303,0x3c0404,0x3b0405,0x3a0406,0x390407,0x390408,0x380409,0x37040a,0x37050a,0x37050b,0x36050c,0x36050d]
  | 3 => #[0x35050e,0x35050f,0x340510,0x340611,0x340612,0x330612,0x60000330613,0x270013330614,0x38001e330615,0x4d0030330716,0x580037330717,0x62003e330718,0x6b0043330719,0x74004833071a,0x7d004c33071b,0x83005533081b,0x8b005933081c,0x90005c34081c,0x98005f34081d,0x9c006235081d,0xa9006e35091e,0xad007036091e,0xb1007237091e,0xb8007537091f,0xbb007738091f,0xc0007f380a1f,0xc40081390a1f,0xc700833a0a1f,0xcb00853b0a1f,0xce00873c0a1f,0xd500913d0b1f,0xd200913e0b1e,0xd500923f0b1e,0xcf00913f0b1d,0xd20092400b1d,0xd6009a400c1d,0xd8009b410c1d,0xd10099410c1c,0xd3009a420c1c,0xcd0098420c1b,0xc90098430c1a,0xc20095430c19,0xc7009d440d19,0xc1009a440d18,0xbb0097440d17,0xb70096450d16,0xb00093450d15,0xaa008f450d14,0xa6008f450e13,0x9f008b450e12,0x990087450e11,0x930083450e10,0x8d007f450e0f,0x86007a450e0e,0x800075450e0d,0x7b0072450f0c,0x71006a440f0b,0x6b0065440f0a,0x64005f440f09,0x5a0056430f08,0x530050430f07,0x4d004b430f06,0x470045420f06,0x41003f420f05]
  | 4 => #[0x3b003a421004,0x2c002b411003,0x250025411002,0x200020411001,0xd000d401001,0x401000,0x3f1000,0x3e1000,0x3e1001,0x3d1002,0x3d1102,0x3c1103,0x3c1104,0x3b1104,0x3b1105,0x3a1106,0x391107,0x391108,0x381108,0x381109,0x37110a,0x37120a,0x36120b,0x36120c,0x35120c,0x35120d,0x34120d,0x34120e,0x1d001634120f,0x33120f,0x26001d331210,0xc0005321210,0x2e0024321211,0x36002a311212,0x4a003e311313,0x410034301313,0x510043301314,0x48003a2f1314,0x5700482f1315,0x5d004d2e1316,0x6b00582e1317,0x6400522d1317,0x71005c2d1318,0x6a00562c1318,0x7700612c1319,0x7a00652c1419,0x8000692b141a,0x87006e2a141b,0x9200772a141c,0x8d007229141c,0x99007b29141d,0xa2008328151e,0xad008b28151f,0xb0008f28161f,0xb4009329161f,0xb800962a161f,0xb200922b161e,0xb600962c161e,0xb200952d171d,0xb600992e171d,0xac00912e171c,0xb000952f171c,0xaa009130171b,0xa5008d31171a]
  | 5 => #[0xa9009132171a,0x9f008a321719,0xa3008e331719,0x9a0086331718,0xa0008c341818,0x9b0089351817,0x910081351816,0x960085361816,0x8c007d361815,0x910082371815,0x87007a371814,0x8c007e381814,0x830076381813,0x7e0073391812,0x7a00703a1811,0x7100683a1810,0x6d00653b180f,0x6e00663b190f,0x64005d3b190e,0x61005b3c190d,0x5700523c190c,0x5e00593d190c,0x5400503d190b,0x4a00463d190a,0x4800453e1909,0x3e003b3e1908,0x3200303e1907,0x3400323f1906,0x2800273f1905,0x1b001a3f1904,0x3f1903,0x3f1902,0x3f1a02,0x3f1a01,0x3f1a00,0x3f1a03,0x3e1a03,0x3e1a04,0x1300123e1a05,0x2600243e1a06,0xc000a3d1a06,0x2400223d1a07,0x2400223c1a08,0x3400313c1a09,0x41003e3c1a0a,0x3800343b1b0a,0x4500413b1b0b,0x4800443a1b0c,0x55004f3a1b0d,0x4c0047391b0d,0x590052391b0e,0x64005d391b0f,0x5d0056381b0f,0x680060381b10,0x62005a371b10,0x6d0064371b11,0x720068361b12,0x77006c351b13,0x820075351b14,0x7d0070341b14,0x87007a341b15,0x820075331b15,0x8d007e331b16,0x880079321b16]
  | 6 => #[0x930082321b17,0x8e007e311b17,0x940082301b18,0x960085301c18,0x9c00892f1c19,0xa2008e2e1c1a,0xa900932d1c1b,0xa5008f2c1c1b,0xaf00982c1c1c,0xab00942b1c1c,0xb6009d2b1c1d,0xb200992a1c1d,0xae0095291c1d,0xb9009e291c1e,0xb5009a281c1e,0xc000a3281c1f,0xc200a6281d1f,0xb7009d281d1e,0xac0094281d1d,0xb00098291d1d,0xa5008f291d1c,0xa900932a1d1c,0x9e00892a1d1b,0xa2008d2b1d1b,0x9700842b1d1a,0x8b007a2b1d19,0x90007e2c1d19,0x8400742c1d18,0x8900792d1d18,0x7d006e2d1d17,0x7600682e1d16,0x69005d2e1d15,0x6f00632f1d15,0x6100562f1d14,0x68005d301d14,0x5a0050301d13,0x53004a311d12,0x4c0044321d11,0x460035321e10,0x430032331e0f,0x400030341e0e,0x3c002d351e0d,0x38002a351e0c,0x38002a361e0c,0x340027361e0b,0x2f0024371e0a,0x2a0020381e09,0x24001b391e08,0x1e0016391e07,0x1600113a1e06,0xd000a3b1e05,0xd000a3c1e05,0x200013c1e04,0x3c1e03,0x3d1e02,0x3e1e01,0x3e1e00,0x3f1e00,0x401e00,0xe000e401e01,0x1a0019401e02,0x2f002e411e03,0x370036411e04,0x3f003e411e05]
  | 7 => #[0x450044421e05,0x4d004c421e06,0x550053421e07,0x5d005a421e08,0x650062421e09,0x70006d431e0a,0x780074431e0b,0x80007b431e0c,0x870081431e0d,0x8f0088431e0e,0x97008f431e0f,0x9e0096431e10,0xa6009c431e11,0xab00a0421e12,0xb300a7421e13,0xbb00ad421e14,0xc000b2411e15,0xc800b8411e16,0xd000be411e17,0xce00bc401e17,0xd600c2401e18,0xdb00c63f1e19,0xe300cc3f1e1a,0xe000c93e1e1a,0xe800cf3e1e1b,0xe500cc3d1e1b,0xed00d33d1e1c,0xea00d03c1e1c,0xf000d33b1e1d,0xed00d13a1e1d,0xf500d73a1e1e,0xf200d4391e1e,0xef00d2381e1e,0xf500d5371e1f,0xf300d3371d1f,0xf100d0361d1f,0xee00cd351d1f,0xeb00cb341d1f,0xe700c8331d1f,0xe400c5321d1f,0xd800bb311d1e,0xd400b8301d1e,0xcb00b1301d1d,0xc100a9301d1c,0xbd00a52f1d1c,0xb3009d2f1d1b,0xa800952f1d1a,0x9e008c2f1d19,0x9300822f1d18,0x8700782f1d17,0x8d007d301d17,0x810073301d16,0x750069301d15,0x6f0063311d14,0x610057311d13,0x510048311c12,0x590050321c12,0x4a0042321c11,0x3b0031321c10,0x43003b331c10,0x380029331c0f,0x340026341c0e,0x310024351c0d,0x2d0021361c0c]
  | 8 => #[0x28001e361c0b,0x28001e371c0b,0x24001a371c0a,0x1f0016381c09,0x190012391c08,0x12000d391c07,0x12000d3a1c07,0xa00073a1c06,0x100013b1c05,0x3c1c04,0x3c1c03,0x3d1c03,0x3d1c02,0x3e1c01,0x3f1c00,0x3f1b00,0x401b00,0x200020411b01,0x270026411b02,0x370036421b03,0x3d003d421b04,0x440043431b04,0x4b004a431b05,0x570055441b06,0x5e005b441b07,0x690066451b08,0x730070461b09,0x7a0076461b0a,0x7e007a471b0a,0x84007f471b0b,0x8b0085471b0c,0x8e0088481b0c,0x95008e481b0d,0x9e0097491b0e,0xa5009d491b0f,0xa8009f4a1b0f,0xae00a44a1a10,0xb400a94a1a11,0xbd00b14b1a12,0xc400b64b1a13,0xc700b84c1a13,0xcd00bd4c1a14,0xd400c34c1a15,0xdd00ca4d1a16,0xe400ce4d1a17,0xeb00d34d1a18,0xf200d84d1a19,0xf800da4d191a,0xf900dc4e191a,0xff00df4d191b,0x10000e04e191b,0x10600e34d191c,0x10d00e74d191d,0x11400eb4d191e,0x11200ea4c191e,0x11800ec4b191f,0x11600e94b181f,0x11400e84a181f,0x11300e649181f,0x11100e548181f,0x10f00e447181f,0x10e00e246181f,0x10600de46181e,0x10400db46171e]
  | 9 => #[0x10300da45171e,0x10100d844171e,0xf900d444171d,0xf700d243171d,0xee00cc42171c,0xe500c641171b,0xdb00bf40171a,0xd900bc40161a,0xd200b7401619,0xce00b43f1619,0xc700af3f1618,0xc300ac3e1618,0xbc00a63e1617,0xb400a03e1616,0xb0009d3d1616,0xa800963d1615,0xa000903d1614,0x9300853c1613,0x9200833c1513,0x89007c3c1512,0x8100753c1511,0x78006e3c1510,0x6f00663c150f,0x66005e3c150e,0x5d00563c150d,0x53004d3c150c,0x4800433c150b,0x3b00373c140a,0x2d002a3c1409,0x1c00193c1408,0x3c1407,0x3d1406,0x3d1405,0x3d1404,0x3e1403,0x3e1402,0x3e1401,0x3e1301,0x3f1100,0x401100,0xd000d401101,0x170017401102,0x330032411004,0x41003f421005,0x480045421006,0x540051431007,0x5a0056431008,0x650060441009,0x6b006644100a,0x75006d450f0b,0x7e0076460f0c,0x85007a460f0d,0x8e0082470f0e,0x940086470f0f,0x970089480f0f,0x9d008d480f10,0xa60094490f11,0xac0098490f12,0xad00974a0e12,0xb3009a4a0e13,0xbb009f4b0e14,0xc300a44c0e15,0xc900a74c0e16,0xcb00a84d0e16]
  | 10 => #[0xd100ab4d0e17,0xd300ac4e0e17,0xd900ae4e0e18,0xd700a84e0d18,0xd900a94f0d18,0xdf00ab4f0d19,0xe600ad500d1a,0xee00ae510d1b,0xf500b0520d1c,0xf200a7520c1c,0xf900a7530c1d,0x10100a7540c1e,0x10600a7540c1f,0x102009d540b1f,0xfe0091540a1f,0xfd0091530a1f,0xf80091530a1e,0xf60091520a1e,0xf2008852091e,0xed008852091d,0xeb008551091d,0xe6008551091c,0xe4008550091c,0xdd00854f091b,0xd9007c4f081b,0xd4007c4f081a,0xd200794e081a,0xcd00794e0819,0xcb00794d0819,0xc600794d0818,0xc400794c0818,0xbf00794c0817,0xb9006c4b0717,0xb4006c4b0716,0xad006c4a0715,0xa5006c490714,0xa0006b490713,0x9e006b480713,0x99006b480712,0x96006a470712,0x910069470711,0x8e005e470611,0x86005d460610,0x81005d46060f,0x7d005b45060f,0x78005a45060e,0x73005945060d,0x6f005744060d,0x6a005544060c,0x61005043060b,0x59004843050a,0x540046430509,0x4a003f420508,0x44003c420507,0x380032410506,0x32002e410505,0x2d002a410504,0x21001e400404,0x1a0018400403,0x120011400402,0xa000a400401,0x400400,0x3f0400,0x3f0401]
  | 11 => #[0x3f0301,0x3f0302,0x3e0303,0x3e0304,0x3e0305,0x3e0306,0x3e0307,0x18000f3e0308,0x2300173e0309,0x1b000e3e0209,0x2500143e020a,0x2d00183e020b,0x34001a3e020c,0x3b001c3e020d,0x41001e3e020e,0x47001f3e020f,0x4800113f0110,0x4c00113f0111,0x5000113f0112,0x570011400112,0x5a0011400113,0x5d0011400114,0x640020410115,0x200020410015,0x200020410016,0x2d002d420017,0x370037430018,0x370037430019,0x400040440019,0x40004044001a,0x48004845001a,0x48004845001b,0x4f004f46001b,0x4f004f46001c,0x55005547001c,0x55005547001d,0x5b005b48001d,0x60006049001d,0x60006049001e,0x6500654a001e,0x6a006a4b001f,0x84008150011d,0x84008150011c,0x84008150011b,0xa7008150021a,0xa5007c4f021a,0xa3007c4f0219,0xa1007c4f0218,0x9f007c4f0217,0x9d00784e0217,0x9b00784e0216,0xa600784e0316,0xa200784e0315,0xa000744d0315,0x9d00744d0314,0x97006f4c0313,0x93006f4c0312,0x8d006a4b0311,0x8700654a0310,0x8b00654a0410,0x8700654a040f,0x80006049040e,0x7c006049040d,0x75005b48040c]
  | 12 => #[0x6d005547040b,0x65004f46040a,0x62004f460509,0x5e004d450509,0x59004c450508,0x55004b450507,0x500047440507,0x4c0045440506,0x41003d430505,0x360033420504,0x31002f420503,0x280027410603,0x230022410602,0x200020410601,0x400600,0x3f0600,0x3e0600,0x3e0601,0x3d0602,0x3d0702,0x3c0703,0x3c0704,0x3b0705,0x3a0706,0x390707,0x390708,0x380709,0x37070a,0x37080a,0x37080b,0x36080c,0x36080d,0x35080e,0x35080f,0x340810,0x16000b340911,0x2e001e340912,0x1c000f330912,0x320020330913,0x41002d330914,0x4e0036330915,0x5f0045330a16,0x69004c330a17,0x730053330a18,0x7c0059330a19,0x85005f330a1a,0x8e0064330a1b,0x92006a330b1b,0x9b006f330b1c,0x9f0072340b1c,0xa70077340b1d,0xab007a350b1d,0xb70084350c1e,0xbb0087360c1e,0xbe0089370c1e,0xc6008c370c1f,0xc9008f380c1f,0xcd0091390c1f,0xd10098390d1f,0xd4009a3a0d1f,0xd7009c3b0d1f,0xda009e3c0d1f,0xdd00a03d0d1f,0xdd00a63e0e1e]
  | 13 => #[0xe000a83f0e1e,0xd900a53f0e1d,0xdc00a7400e1d,0xde00a8410e1d,0xd700a6410e1c,0xdc00ad420f1c,0xd600aa420f1b,0xd100a8430f1a,0xca00a5430f19,0xcc00a7440f19,0xc600a3440f18,0xbf00a0440f17,0xc100a4441017,0xbd00a2451016,0xb6009e451015,0xb00099451014,0xa90095451013,0xa30091451012,0x9c008c451011,0x9d008e451111,0x970089451110,0x90008445110f,0x8a007f45110e,0x83007a45110d,0x7d007545110c,0x73006c44110b,0x6c006744110a,0x4e004c431206,0x490047421206,0x420040421205,0x3b003a421204,0x2c002c411203,0x260025411202,0x200020411201,0xd000d401201,0x3e1300,0x3d1302,0x3c1303,0x3c1304,0x3b1304,0x3b1305,0x3a1306,0x391307,0x391408,0x381408,0x381409,0x37140a,0x36140b,0x36140c,0x35140c,0x35140d,0x34140d,0x34140e,0x26001f34140f,0xc000633140f,0x2e0025331410,0x210019321510,0x39002f321511,0x400035311512,0x500044311513,0x47003b301513,0x560049301514,0x4e00412f1514,0x5d004e2f1515]
  | 14 => #[0x6300532e1516,0x70005f2e1517,0x6a00592d1517,0x7900662d1618,0x7300612c1618,0x80006b2c1619,0x8600702b161a,0x8d00752a161b,0x98007e2a161c,0x93007a29161c,0x9f008329161d,0xa1008629171d,0xa8008b28171e,0xb3009328171f,0xb6009628181f,0xba009a29181f,0xbe009d2a181f,0xb700992b181e,0xbb009d2c181e,0xb500992d181d,0xb7009c2d191d,0xbb009f2e191d,0xb100972e191c,0xb5009b2f191c,0xaf009730191b,0xa9009331191a,0xad009732191a,0xa3008f321919,0xa70093331919,0x9e008b331918,0xa2008f341918,0x9d008b351917,0x930083351916,0x980087361916,0x8f0081361a15,0x940086371a15,0x8b007d371a14,0x8f0082381a14,0x86007a381a13,0x810076391a12,0x7d00733a1a11,0x73006b3a1a10,0x6f00683b1a0f,0x65005f3b1a0e,0x62005c3c1a0d,0x5800533c1a0c,0x5f005a3d1a0c,0x5500513d1a0b,0x4b00473d1a0a,0x4c00483d1b0a,0x4a00473e1b09,0x3f003d3e1b08,0x3400323e1b07,0x3500333f1b06,0x2900283f1b05,0x1c001b3f1b04,0x3f1b03,0x3f1b02,0x3f1b01,0x3e1b03,0x3e1b04,0x1400133e1b05,0x2600253e1b06,0xf000e3d1c06]
  | 15 => #[0x2600243d1c07,0x2600243c1c08,0x3600333c1c09,0x4300403c1c0a,0x3900353b1c0a,0x4600423b1c0b,0x4a00453a1c0c,0x5600503a1c0d,0x4e0048391c0d,0x5a0053391c0e,0x65005e391c0f,0x5e0057381c0f,0x690062381c10,0x63005b371c10,0x6e0065371c11,0x730069361c12,0x79006e351c13,0x830077351c14,0x7e0072341c14,0x89007c341c15,0x840077331c15,0x8f0080331c16,0x8a007b321c16,0x940084321c17,0x900080311c17,0x910082311d17,0x980087301d18,0xa400912e1d1a,0xab00952d1d1b,0xa700922c1d1b,0xb1009a2c1d1c,0xad00972b1d1c,0xb8009f2b1d1d,0xb4009c2a1d1d,0xbb00a1291d1e,0xae0097281e1d,0xb2009b291e1d,0xa70091291e1c,0xab00952a1e1c,0xa0008c2a1e1b,0xa400902b1e1b,0x9900862b1e1a,0x8d007c2b1e19,0x9200812c1e19,0x8600762c1e18,0x8b007b2d1e18,0x7f00702d1e17,0x78006b2e1e16,0x6b005f2e1e15,0x7100652f1e15,0x6300582f1e14,0x6a005f301e14,0x5c0052301e13,0x55004c311e12,0x4e0046321e11,0xbf00b0411d15,0xc700b6411d16,0xcf00bd411d17,0xcc00ba401d17,0xd400c1401d18,0xd900c43f1d19,0xe100ca3f1d1a,0xde00c73e1d1a,0xe600cd3e1d1b]
  | 16 => #[0xe300ca3d1d1b,0xec00d03d1d1c,0xe900ce3c1d1c,0xee00d13b1d1d,0xeb00ce3a1d1d,0xf400d43a1d1e,0xf100d2391d1e,0xee00cf381d1e,0xd600b9311c1e,0xd200b5301c1e,0xc900ae301c1d,0xbf00a6301c1c,0xbb00a32f1c1c,0xb1009b2f1c1b,0xa700922f1c1a,0x9100802f1c18,0x8600762f1c17,0x8b007b301c17,0x7f0071301c16,0x730066301c15,0x6d0061311c14,0x6b005f311b14,0x5e0053311b13,0x4f0046311b12,0x57004e321b12,0x48003f321b11,0x35002e321b10,0x410039331b10,0x320026331b0f,0x2e0021341b0e,0x2b001f351b0d,0x27001c361b0c,0x220019361b0b,0x220019371b0b,0x1e0015371b0a,0x180012381b09,0x12000d391b08,0xc0008391b07,0xc00083a1b07,0x400033a1b06,0x3b1b05,0x3c1b04,0x3c1a03,0x3d1a03,0x3d1a02,0x3e1a01,0x401a00,0x200020411a01,0x260026411a02,0x360036421a03,0x3d003c421a04,0x440043431a04,0x4a0049431a05,0x560055441a06,0x5d005b441a07,0x680066451a08,0x680065451908,0x72006f461909,0x79007546190a,0x7c007847190a,0x83007e47190b,0x8a008447190c,0x8d008748190c,0x93008d48190d]
  | 17 => #[0x9d009549190e,0xa3009a49190f,0xa6009d4a190f,0xad00a24a1910,0xb300a84a1911,0xbd00af4b1912,0xc300b54b1913,0xc600b74c1913,0xcc00bc4c1914,0xcb00ba4c1814,0xd200bf4c1815,0xdb00c64d1816,0xe100ca4d1817,0xe800cf4d1818,0xef00d34d1819,0xf600d84d181a,0xf800d94e181a,0xfd00dc4d181b,0xff00de4e181b,0x10400e04d181c,0x10200dd4d171c,0x10900e14d171d,0x11000e44d171e,0x10f00e34c171e,0x11400e54b171f,0x11200e14b161f,0x11000e04a161f,0x10f00df49161f,0x10d00de48161f,0x10b00dc47161f,0x10a00db46161f,0x10200d746161e,0x10000d446151e,0xfe00d245151e,0xfd00d144151e,0xf500cd44151d,0xf300cc43151d,0xea00c642151c,0xe100c041151b,0xdf00bc41141b,0xd500b640141a,0xce00b2401419,0xcb00af3f1419,0xc300aa3f1418,0xc000a63e1418,0xb800a13e1417,0xb0009b3e1416,0xad00983d1416,0xa500923d1415,0xa300903d1315,0x9b008a3d1314,0x8f007f3c1313,0x8600783c1312,0x7e00723c1311,0x75006a3c1310,0x6d00633c130f,0x63005b3c130e,0x5a00533c130d,0x5900513c120d,0x4f00483c120c,0x44003f3c120b,0x3800343c120a,0x2b00273c1209,0x1800153c1208]
  | 18 => #[0x3c1207,0x3d1206,0x3d1205,0x3d1204,0x3d1104,0x3e1103,0x3e1102,0x3e1101,0x3f0e00,0x400e00,0xc000c400e01,0x170016400e02,0x2b002a410e03,0x320031410e04,0x40003e420e05,0x460043420d06,0x52004e430d07,0x580054430d08,0x63005d440d09,0x690062440d0a,0x73006b450d0b,0x79006f450d0c,0x7c0072460d0c,0x820077460d0d,0x810075460c0d,0x8a007b470c0e,0x90007f470c0f,0x930082480c0f,0x980085480c10,0xa1008b490c11,0xa7008e490c12,0xa900904a0c12,0xaf00924a0c13,0xb700974b0c14,0xb500914b0b14,0xbd00944c0b15,0xc200964c0b16,0xc500974d0b16,0xca00984d0b17,0xcc00994e0b17,0xd200994e0b18,0xd4009a4f0b18,0xd600914f0a19,0xdd0091500a1a,0xe50091510a1b,0xec0091520a1c,0xf10091520a1d,0xee008c53091d,0xf3008c53091e,0xf5009054091e,0xfa009054091f,0xf5009054081f,0xef009054071f,0xed008c53071f,0xe9008c53071e,0xe7008852071e,0xe1008852061e,0xdd008852061d,0xdb008451061d,0xd7008451061c,0xd5008150061c,0xcf007c4f061b,0xc9007c4f051b,0xc5007c4f051a]
  | 19 => #[0xc300784e051a,0xbf00784e0519,0xbd00744d0519,0xb900744d0518,0xb6006f4c0518,0xb2006f4c0517,0xaa006a4b0417,0xa6006a4b0416,0x9f00654a0415,0x990060490414,0x940060490413,0x92005b480413,0x8d005b480412,0x850055470312,0x810055470311,0x7a004f460310,0x76004f46030f,0x72004845030f,0x6e004845030e,0x6a004845030d,0x66004044030d,0x61004044030c,0x59003743030b,0x50003743020a,0x4c0037430209,0x42002d420208,0x3e002d420207,0x320022410206,0x2e0021410205,0x290021410204,0x1a0010400104,0x14000e400103,0xe000c400102,0x80007400101,0x400100,0x3f0100,0x3f0101,0x3f0001,0x3f0002,0x3e0003,0x3e0004,0x3e0005,0x3e0006,0x3e0007,0x3e0008,0x3e0009,0x3e000a,0x3e000b,0x3e000c,0x3e000d,0x3e000e,0x3e000f,0x3f0010,0x3f0011,0x3f0012,0x400012,0x400013,0x400014,0xa9006f4c021f,0xaa00744d021f,0xac00784e021f,0xc000784e031f,0xc1007c4f031f,0xbf007c4f031e]
  | 20 => #[0xc0008150031e,0xbe008150031d,0xca008150041d,0xc6008150041c,0xc3008150041b,0xc7008150051a,0xc1007c4f0519,0xbd007c4f0518,0xb9007c4f0517,0xb700784e0517,0xb300784e0516,0xb700784e0616,0xb300784e0615,0xb000744d0615,0xac00744d0614,0xa5006f4c0613,0xa0006f4c0612,0x99006a4b0611,0x9c006c4b0711,0x94006b4a0710,0x90006b4a070f,0x88006a49070e,0x83006949070d,0x7b006648070c,0x73006247070b,0x6a005d46070a,0x66005d460809,0x620059450809,0x5d0056450808,0x580053450807,0x53004e440807,0x4e004a440806,0x440041430805,0x370036420804,0x320031420803,0x2a0028410903,0x240023410902,0x200020410901,0x400900,0x3f0900,0x3e0900,0x3e0901,0x3d0902,0x3d0a02,0x3c0a03,0x3c0a04,0x3b0a05,0x3a0a06,0x390a07,0x390a08,0x380a09,0x370a0a,0x370b0a,0x370b0b,0x360b0c,0x360b0d,0x350b0e,0x350b0f,0x340b10,0x2e0021340c11,0x3f0030340c12,0x330025330c12,0x430033330c13,0x51003e330c14]
  | 21 => #[0x5d0047330c15,0x670050330c16,0x75005c330d17,0x7f0063330d18,0x88006a330d19,0x920070330d1a,0x9a0076330d1b,0xa70080330e1c,0xab0084340e1c,0xb30089340e1d,0xb7008c350e1d,0xbf0090350e1e,0xc20093360e1e,0xc60098360f1e,0xc9009b370f1e,0xd1009f370f1f,0xd400a1380f1f,0xd800a4390f1f,0xdb00a63a0f1f,0xe100ae3b101f,0xe400b03c101f,0xe700b23d101f,0xe300b13e101e,0xe600b33f101e,0xe900b83f111e,0xe100b53f111d,0xe400b740111d,0xe600b841111d,0xdf00b541111c,0xe100b642111c,0xda00b342111b,0xd800b543121a,0xd100b1431219,0xd300b3441219,0xcc00ae441218,0xc500aa441217,0xc100a8451216,0xba00a3451215,0xb400a1451314,0xae009c451313,0xa70097451312,0xa00092451311,0x99008d451310,0x93008845130f,0x8c008245130e,0x85007d45130d,0x7f007945140c,0x75006f44140b,0x6e006a44140a,0x680064441409,0x5d0059431408,0x560053431407,0x4f004d431406,0x4a0048421406,0x430041421405,0x3c003b421404,0x2d002c411403,0x2d002c411503,0x260026411502,0x200020411501,0xd000d401501,0x401500,0x3f1500,0x3e1500]
  | 22 => #[0x3e1501,0x3d1502,0x3c1503,0x3c1504,0x3b1504,0x3b1605,0x3a1606,0x391607,0x391608,0x381608,0x381609,0x37160a,0x36160b,0x1000036160c,0x1000035160c,0x5000335160d,0x5000334160d,0xa000634160e,0x2d002634160f,0x1f001833170f,0x37002f331710,0x290022321710,0x3e0035321711,0x46003b311712,0x55004a311713,0x4d0041301713,0x5c004f301714,0x5400472f1714,0x6200542f1715,0x6900592e1716,0x7500652e1717,0x6f005f2d1717,0x7e006c2d1818,0x7900672c1818,0x8500712c1819,0x8b00762b181a,0x92007b2a181b,0x9e00852a181c,0x99008029181c,0xa4008929181d,0xae009128191e,0xb8009a28191f,0xbc009d29191f,0xbf00a0291a1f,0xc300a42a1a1f,0xbc009f2b1a1e,0xc000a32c1a1e,0xb9009e2d1a1d,0xbd00a22e1a1d,0xb3009a2e1a1c,0xb7009e2f1a1c,0xb10099301a1b,0xad0098311b1a,0xb1009b321b1a,0xa70093321b19,0xab0097331b19,0xa1008f331b18,0xa60093341b18,0xa0008f351b17,0x960087351b16,0x9b008b361b16,0x910083361b15,0x960088371b15,0x8c007f371b14]
  | 23 => #[0x910084381b14,0x87007c381b13,0x820078391b12,0x7e00753a1b11,0x74006c3a1b10,0x7000693b1b0f,0x6600603b1b0e,0x64005e3c1c0d,0x5a00553c1c0c,0x61005c3d1c0c,0x5700533d1c0b,0x4c00493d1c0a,0x4b00483e1c09,0x40003e3e1c08,0x3400323e1c07,0x3500343f1c06,0x2a00293f1c05,0x1c001b3f1c04,0x200013f1c03,0x3f1c02,0x3f1c01,0x3e1c03,0x3e1c04,0x1600153e1d05,0x2800263e1d06,0x11000f3d1d06,0x2700253d1d07,0x2700253c1d08,0x3700343c1d09,0x4400413c1d0a,0x3a00363b1d0a,0x4700433b1d0b,0x4b00463a1d0c,0x5700513a1d0d,0x4f0049391d0d,0x5b0055391d0e,0x66005f391d0f,0x5f0059381d0f,0x6b0063381d10,0x64005d371d10,0x700067371d11,0x75006b361d12,0x7a006f351d13,0x850079351d14,0x800074341d14,0x8a007d341d15,0x850079331d15,0x900082331d16,0x8b007d321d16,0x960086321d17,0xb6009e2a1e1d,0xbd00a3291e1e,0xb900a0281e1e,0xc400a9281e1f,0x1a0019401d02,0x2e002e411d03,0x360036411d04,0x3f003e411d05,0x450044421d05,0x4d004b421d06,0x550053421d07,0x5c005a421d08,0x640061421d09,0x70006c431d0a]
  | 24 => #[0x770073431d0b,0x7f007a431d0c,0x870081431d0d,0x8e0087431d0e,0x96008e431d0f,0x9d0095431d10,0xa5009b431d11,0xaa009f421d12,0xb200a6421d13,0xba00ac421d14,0xea00ce3d1c1c,0xe700cb3c1c1c,0xec00cf3b1c1d,0xe900cc3a1c1d,0xf200d23a1c1e,0xef00cf391c1e,0xec00cd381c1e,0xf200d0371c1f,0xef00cd361c1f,0xec00cb351c1f,0xe900c8341c1f,0xe500c5331c1f,0xe200c2321c1f,0xe000c0321b1f,0xd400b6311b1e,0xd000b3301b1e,0xc700ab301b1d,0xbd00a4301b1c,0xb900a02f1b1c,0xaf00982f1b1b,0xa500902f1b1a,0x9a00872f1b19,0x8f007e2f1b18,0x8400742f1b17,0x890079301b17,0x870077301a17,0x7b006d301a16,0x6f0062301a15,0x69005d311a14,0x5c0051311a13,0x4d0043311a12,0x55004b321a12,0x46003d321a11,0x33002b321a10,0x3e0037331a10,0x2b0023331a0f,0x28001c341a0e,0x24001a351a0d,0x200017361a0c,0x15000e36190b,0x15000e37190b,0x10000b37190a,0xa0007381909,0x40003391908,0x391907,0x3a1907,0x3a1906,0x3b1905,0x3c1904,0x3c1903,0x3d1903,0x3d1902,0x3e1901,0x3f1900]
  | 25 => #[0x401900,0x401800,0x200020411801,0x260026411802,0x360036421803,0x3d003c421804,0x430043431804,0x4a0049431805,0x560054441806,0x5c005a441807,0x670065451808,0x72006e461809,0x78007446180a,0x7c007847180a,0x82007d47180b,0x89008347180c,0x8b008548170c,0x92008b48170d,0x9b009349170e,0xa2009849170f,0xa5009b4a170f,0xab00a04a1710,0xb200a54a1711,0xbb00ac4b1712,0xc100b14b1713,0xc300b44c1713,0xca00b84c1714,0xd100bd4c1715,0xcf00bb4c1615,0xd800c24d1616,0xdf00c64d1617,0xe500ca4d1618,0xec00ce4d1619,0xf300d24d161a,0xf500d44e161a,0xfa00d64d161b,0xfc00d84e161b,0x10100da4d161c,0xff00d64d151c,0x10600da4d151d,0x10c00dd4d151e,0x10b00db4c151e,0x11000dd4b151f,0x10e00d94b141f,0x10c00d84a141f,0x10a00d749141f,0x10900d548141f,0x10700d447141f,0x10400d047131f,0x10300ce46131f,0xfc00cb46131e,0xfa00ca45131e,0xf800c944131e,0xf100c544131d,0xef00c443131d,0xe600bf42131c,0xe400bb42121c,0xdb00b541121b,0xd100af40121a,0xca00ab401219,0xc700a83f1219,0xbf00a43f1218,0xbc00a03e1218,0xb4009b3e1217]
  | 26 => #[0xb200983e1117,0xab00933e1116,0xa700903d1116,0x9f008a3d1115,0x9800853d1114,0x8b007a3c1113,0x8300743c1112,0x7b006d3c1111,0x7100643c1010,0x68005d3c100f,0x5f00563c100e,0x56004d3c100d,0x4c00453c100c,0x41003b3c100b,0x3500303c100a,0x2500213c0f09,0xf000c3c0f08,0x3c0f07,0x3d0f06,0x3d0f05,0x3d0f04,0x3e0f03,0x3e0f02,0x3e0f01,0x3e0e01,0x3f0c00,0x400b00,0xc000c400b01,0x160015400b02,0x2a0029410b03,0x31002f410b04,0x3f003c420b05,0x450042420b06,0x50004b430a07,0x550050430a08,0x600059440a09,0x66005d440a0a,0x6f0065450a0b,0x750069450a0c,0x79006c460a0c,0x7e006f460a0d,0x870076470a0e,0x8b007447090f,0x8e007748090f,0x930079480910,0x9b007c490911,0xa1007e490912,0xa3007f4a0912,0xa800804a0913,0xb000824b0914,0xad00784b0814,0xb500794c0815,0xba00794c0816,0xbc00794d0816,0xc100794d0817,0xc300794e0817,0xc800794e0818,0xca007c4f0818,0xcb007c4f0719,0xd2008150071a,0xd8008451071b,0xdf008852071c,0xe3008852071d,0xdf008c53061d]
  | 27 => #[0xe3008c53061e,0xe4009054061e,0xe8009054061f,0xe0009054051f,0xd6009054041f,0xd5008c53041f,0xd2008c53041e,0xc5008c53031e,0xc3008852031e,0xc1008852031d,0xbf008451031d,0xbd008451031c,0xbb008150031c,0xb7007c4f031b,0xa7007c4f021b,0xa300784e021a,0xa100784e0219,0x9f00744d0219,0x9d00744d0218,0x9b006f4c0218,0x99006f4c0217,0x7f006a4b0117,0x7e006a4b0116,0x7c00654a0115,0x780060490114,0x770060490113,0x74005b480113,0x72005b480112,0x550055470012,0x550055470011,0x4f004f460010,0x4f004f46000f,0x48004845000f,0x48004845000e,0x48004845000d,0x40004044000d,0x40004044000c,0x37003743000b,0x37003743000a,0x370037430009,0x2d002d420008,0x2d002d420007,0x200020410006,0x200020410005,0x200020410004,0x400004,0x400003,0x400002,0x400001,0x400000,0x3f0000,0x750022410215,0x790022410216,0x7f002d420217,0x860037430218,0x890037430219,0x8c0040440219,0x9e004845031a,0xa2004845031b,0xa4004f46031b,0xa8004f46031c,0xaa005547031c,0xad005547031d,0xaf005b48031d]
  | 28 => #[0xbb005b48041d,0xbd006049041d,0xc0006049041e,0xc200654a041e,0xc8006a4b041f,0xd3006f4c051f,0xd500744d051f,0xd600784e051f,0xde00784e061f,0xe0007c4f061f,0xdc007c4f061e,0xde008150061e,0xe4008150071e,0xdf008150071d,0xdb008150071c,0xd6008150071b,0xd6008150081a,0xcf007c4f0819,0xc6007c4f0817,0xbe00794e0816,0xc200854e0916,0xbc00854e0915,0xba00844d0915,0xb500844d0914,0xae00834c0913,0xa800824c0912,0xa100804b0911,0xa300864b0a11,0x9b00824a0a10,0x9600804a0a0f,0x8d007b490a0e,0x880078490a0d,0x800072480a0c,0x77006c470a0b,0x6e0065460a0a,0x6a0063460b09,0x65005f450b09,0x60005b450b08,0x5b0056450b07,0x560052440b07,0x50004d440b06,0x450043430b05,0x390037420b04,0x330033420b03,0x2b002a410c03,0x250024410c02,0x200020410c01,0x400c00,0x3e0c00,0x3e0c01,0x3d0c02,0x3c0c03,0x3c0d04,0x3b0d05,0x3a0d06,0x390d07,0x390d08,0x380d09,0x370d0a,0x370d0b,0x360e0c,0x360e0d,0x350e0e,0x1d0014350e0f]
  | 29 => #[0x240019340e10,0x38002b340e11,0x470039340e12,0x3d002f330e12,0x4f0040330f13,0x5c004b330f14,0x670054330f15,0x72005d330f16,0x7c0065330f17,0x86006c330f18,0x920077331019,0x9b007e33101a,0xa4008433101b,0xad008a33101c,0xb1008d34101c,0xbd009734111d,0xc0009a35111d,0xc9009f35111e,0xcc00a236111e,0xcf00a537111e,0xd700a937111f,0xde00b038121f,0xe100b339121f,0xe400b53a121f,0xe700b73b121f,0xea00ba3c121f,0xef00c03d131f,0xeb00bf3e131e,0xee00c13f131e,0xe600bd3f131d,0xe900bf40131d,0xeb00c141131d,0xe400bd41131c,0xe800c242141c,0xe100be42141b,0xdc00bc43141a,0xd500b7431419,0xd700b9441419,0xd000b4441418,0xc900b0441417,0xc500b0451516,0xbe00ab451515,0xb700a6451514,0xb000a0451513,0xa9009b451512,0xa20096451511,0x9c0090451510,0x95008b45150f,0x96008c45160f,0x8f008645160e,0x88008045160d,0x81007b45160c,0x77007144160b,0x70006b44160a,0x690065441609,0x5e005b431608,0x570054431607,0x50004e431606,0x4a0049421606,0x430042421605,0x3d003c421704,0x2d002d411703,0x260026411702,0x200020411701]
  | 30 => #[0xe000d401701,0x401700,0x3f1700,0x3e1700,0x3e1701,0x3d1702,0x3c1703,0x3c1704,0x3b1704,0x3b1805,0x3a1806,0x391807,0x391808,0x381808,0x30002381809,0x8000637180a,0xd000936180b,0x12000c36180c,0x12000c35180c,0x16000f35180d,0x16000f34180d,0x1a001234180e,0x33002b34180f,0x23001c33180f,0x3a0032331810,0x300028321910,0x43003b321911,0x4b0041311912,0x5a004f311913,0x520047301913,0x600054301914,0x59004d2f1914,0x6700592f1915,0x6e005f2e1916,0x7a006a2e1917,0x7400642d1917,0x81006f2d1918,0x7b006a2c1918,0x8700742c1919,0x8e00792b191a,0x90007c2b1a1a,0x9700812a1a1b,0xa2008b2a1a1c,0x9e0086291a1c,0xa90090291a1d,0xb00094281a1e,0xbb009d281a1f,0xbd00a0281b1f,0xc100a3291b1f,0xc500a72a1b1f,0xbe00a22b1b1e,0xc200a62c1b1e,0xbc00a12d1b1d,0xbf00a52e1b1d,0xb7009f2e1c1c,0xb5009e301c1b,0xaf009a311c1a,0xb3009e321c1a,0xa90096321c19,0xad009a331c19,0xa30091331c18,0xa70095341c18,0xa20091351c17,0x980089351c16]
  | 31 => #[0x9c008d361c16,0x930085361c15,0x970089371c15,0x8d0081371c14,0x920086381c14,0x88007d381c13,0x84007a391c12,0x7f00763a1c11,0x76006d3a1c10,0x71006a3b1c0f,0x72006b3b1d0f,0x6800623b1d0e,0x65005f3c1d0d,0x5b00563c1d0c,0x62005d3d1d0c,0x5800543d1d0b,0x4d004a3d1d0a,0x4b00483e1d09,0x41003e3e1d08,0x3500333e1d07,0x3600343f1d06,0x2a00293f1d05,0x1c001c3f1d04,0x400043f1d03,0x3f1d02,0x3f1d01,0x3f1d00,0x3e1d03,0x3e1d04,0x61005a381e0f,0x6c0064381e10,0x66005e371e10,0x710068371e11,0x76006d361e12,0x7c0071351e13,0x86007b351e14,0x810076341e14,0x8c007f341e15,0x87007a331e15,0x920084331e16,0x8d007f321e16,0x980088321e17,0x930084311e17,0x990089301e18,0xa0008e2f1e19,0xa600932e1e1a,0xad00982d1e1b,0xa900942c1e1b,0xb3009d2c1e1c,0xaf00992b1e1c,0xba00a22b1e1d,0x400033321d10,0x3d002e331d0f,0x3a002b341d0e,0x360028351d0d,0x330026351d0c,0x330026361d0c,0x2e0022361d0b,0x2a001f371d0a,0x25001b381d09,0x1f0017391d08,0x180012391d07,0x11000c3a1d06,0x700053b1d05]
  | 32 => #[0x700053c1d05,0x3c1d04,0x3c1d03,0x3d1d02,0x3e1d01,0x3e1d00,0x401d00,0xe000e401d01,0x7e0079431c0c,0x860080431c0d,0x8d0086431c0e,0x95008d431c0f,0x9d0094431c10,0xa4009a431c11,0xa9009e421c12,0xb100a4421c13,0xb800ab421c14,0xbe00af411c15,0xc600b5411c16,0xcd00bb411c17,0xcb00b9401c17,0xd300bf401c18,0xd800c23f1c19,0xe000c83f1c1a,0xdd00c53e1c1a,0xe500cb3e1c1b,0xe000c63d1b1b,0xe800cc3d1b1c,0xe500c93c1b1c,0xeb00cc3b1b1d,0xe800c93a1b1d,0xf000cf3a1b1e,0xed00cd391b1e,0xea00ca381b1e,0xf000cd371b1f,0xed00cb361b1f,0xea00c8351b1f,0xe700c5341b1f,0xe400c2341a1f,0xe100c0331a1f,0xde00bd321a1f,0xd200b3311a1e,0xce00b0301a1e,0xc500a9301a1d,0xbb00a1301a1c,0xab00932f191b,0xa0008b2f191a,0x9600822f1919,0x8b00792f1918,0x80006f2f1917,0x850074301917,0x79006a301916,0x6d0060301915,0x67005b311914,0x48003e311812,0x510047321812,0x410038321811,0x2d0025321810,0xd000937180b,0x391707,0x3a1707,0x3a1706,0x3b1705,0x3d1703]
  | 33 => #[0x260026411602,0x360035421603,0x3c003b421604,0x430042431604,0x490048431605,0x550053441606,0x5c0059441607,0x660063451608,0x71006d461609,0x77007346160a,0x7b007647160a,0x81007c47160b,0x88008147160c,0x8a008348150c,0x90008948150d,0x9a009149150e,0xa0009649150f,0xa300984a150f,0xa9009d4a1510,0xb000a24a1511,0xb800a94b1512,0xbf00ae4b1513,0xc100b04c1513,0xc800b54c1514,0xc600b24c1414,0xcd00b74c1415,0xd500bd4d1416,0xdc00c14d1417,0xe200c54d1418,0xe900c84d1419,0xef00cc4d141a,0xf000ca4e131a,0xf400cb4d131b,0xf600cd4e131b,0xfb00ce4d131c,0x10100d14d131d,0x10800d44d131e,0x10600d34c131e,0x10400ce4c121e,0x10900cf4b121f,0x10700ce4a121f,0x10500cd49121f,0x10100c748111f,0xff00c547111f,0xfe00c446111f,0xf700c246111e,0xf500c145111e,0xf300bf44111e,0xf000ba44101e,0xea00b744101d,0xe800b643101d,0xdf00b242101c,0xd600ad41101b,0xcd00a840101a,0xca00a3400f1a,0xc300a0400f19,0xc0009d3f0f19,0xb900993f0f18,0xb500963e0f18,0xae00913e0f17,0xa7008d3e0f16,0xa300893d0f16,0x9b00843d0f15,0x9900813d0e15]
  | 34 => #[0x92007c3d0e14,0x8500723c0e13,0x7d006c3c0e12,0x7500663c0e11,0x6d005f3c0e10,0x6400593c0e0f,0x5a004f3c0d0e,0x5000473c0d0d,0x47003f3c0d0c,0x3c00353c0d0b,0x30002a3c0d0a,0x21001c3c0d09,0x3c0d08,0x3c0d07,0x3d0c06,0x3d0c05,0x3d0c04,0x3e0c03,0x3e0c02,0x400800,0xb000b400801,0x140014400802,0x290028410803,0x3d003a420805,0x42003f420806,0x4d0047430707,0x52004b430708,0x5c0052440709,0x62005544070a,0x6b005c45070b,0x70005e45070c,0x74006146070c,0x79006346070d,0x81006647070e,0x84005e47060f,0x87005e48060f,0x8c005e480610,0x940060490611,0x980060490612,0x9b00654a0612,0xa000654a0613,0xa7006a4b0614,0xa3006a4b0514,0xaa006f4c0515,0xae006f4c0516,0xb000744d0516,0xb400744d0517,0xbb00784e0518,0xba007c4f0419,0xc0008150041a,0xc5008451041b,0xca008852041c,0xbe008852031c,0xc2008c53031d,0xc6009054031e,0xc8009054031f,0xb1009054021f,0x90009054011f,0x8c008c53011f,0x8c008c53011e,0x8c008c53001e,0x88008852001e,0x88008852001d,0x84008451001d]
  | 35 => #[0x84008451001c,0x7c007c4f001b,0x7800784e001a,0x7800784e0019,0x7400744d0019,0x7400744d0018,0x6f006f4c0018,0x6f006f4c0017,0x6a006a4b0017,0x6a006a4b0016,0x6500654a0015,0x600060490014,0x600060490013,0x5b005b480013,0x5b005b480012,0x3f0201,0x3f0202,0x3e0203,0x3e0204,0x3e0205,0x3e0206,0x3e0207,0x2c001d3e030a,0x3400223e030b,0x3c00253e030c,0x4300283e030d,0x49002a3e030e,0x4f002c3e030f,0x8c004f410515,0x91004f410516,0x990050420517,0xa10050430518,0xa60050430519,0xa80050440519,0xae005e440619,0xb3005e44061a,0xb5005e45061a,0xba005e45061b,0xbd005e46061b,0xc1005e46061c,0xc4005e47061c,0xc8005e47061d,0xd0006c48071d,0xd2006c49071d,0xd7006c49071e,0xd9006c4a071e,0xe0006c4b071f,0xe700794c081f,0xe900794d081f,0xeb00794e081f,0xf000854e091f,0xf100854f091f,0xec00854f091e,0xee008550091e,0xf20091500a1e,0xed0091500a1d,0xe80091500a1c,0xe30091500a1b,0xe1009b500b1a,0xd9009b4f0b19,0xce00994f0b17,0xc700984e0b16,0xc9009f4e0c16,0xc4009d4e0c15]
  | 36 => #[0xc1009c4d0c15,0xbc009a4d0c14,0xb400964c0c13,0xae00944c0c12,0xa6008f4b0c11,0x9e008a4a0c10,0xa0008d4a0d10,0x9a008a4a0d0f,0x910084490d0e,0x8c0080490d0d,0x830079480d0c,0x7a0072470d0b,0x71006a460d0a,0x6b0065460d09,0x670061450d09,0x62005e450e08,0x5c0059450e07,0x580054440e07,0x52004f440e06,0x470045430e05,0x3a0039420e04,0x340033420e03,0x250025410e02,0x200020410e01,0x400f00,0x3f0f00,0x3e0f00,0x3d0f02,0x3c0f03,0x3c0f04,0x3b0f05,0x3a0f06,0x3a1006,0x391007,0x391008,0x381009,0x37100a,0x37100b,0x36100c,0x36100d,0x35100e,0xa000535110e,0x2b002335110f,0x310027341110,0x420037341111,0x500044341112,0x48003b331112,0x550047331113,0x620052331114,0x70005e331215,0x7a0067331216,0x84006f331217,0x8e0077331218,0x98007e331219,0xa1008533121a,0xaa008c33121b,0xad008f33131b,0xb6009633131c,0xba009934131c,0xc2009f34131d,0xc600a235131d,0xce00a735131e,0xd200aa36131e,0xd400ae36141e]
  | 37 => #[0xd800b137141e,0xe000b637141f,0xe300b938141f,0xe600bb39141f,0xe900be3a141f,0xec00c03b141f,0xee00c43b151f,0xf100c63c151f,0xf400c83d151f,0xef00c63e151e,0xf200c93f151e,0xeb00c53f151d,0xee00c740151d,0xf000ca40161d,0xf200cc41161d,0xea00c741161c,0xec00c942161c,0xe500c542161b,0xdf00c243161a,0xd800bd431619,0xda00bf441619,0xd300ba441618,0xcc00b5441617,0xcd00b7441717,0xc800b4451716,0xc100af451715,0xba00a9451714,0xb300a4451713,0xac009e451712,0xa50099451711,0x9e0093451710,0x97008d45170f,0x97008e45180f,0x90008845180e,0x89008345180d,0x82007d45180c,0x78007344180b,0x71006d44180a,0x6a0066441809,0x5f005c431808,0x580055431807,0x51004f431806,0x4b0049421806,0x440043421805,0x2e002d411803,0x2e002d411903,0x260026411902,0x200020411901,0xe000e401901,0x3e1900,0x3b1904,0x40003381908,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017351a0c,0x24001a341a0d,0x370030341a0f,0x540049301a13,0x620056301a14,0x5b004f2f1a14,0x6b005e2f1b15,0x7200642e1b16,0x7e006f2e1b17]
  | 38 => #[0x7900692d1b17,0x8500742d1b18,0x80006f2c1b18,0x8c00792c1b19,0x93007f2b1b1a,0x9900842a1b1b,0xa5008d2a1b1c,0xa00089291b1c,0xac0092291b1d,0xb30097281b1e,0xc400a6291c1f,0xc700aa2a1c1f,0xc100a52b1c1e,0xc400a92c1c1e,0xbe00a42d1c1d,0xc000a62d1d1d,0xc300aa2e1d1d,0xb900a22e1d1c,0xb700a1301d1b,0xb1009c311d1a,0xb500a0321d1a,0xab0098321d19,0xaf009c331d19,0xa50093331d18,0xa90097341d18,0xa30093351d17,0x99008b351d16,0x9e008f361d16,0x940087361d15,0x99008b371d15,0x8f0083371d14,0x930087381d14,0x8a007f381d13,0x85007b391d12,0x8000773a1d11,0x77006f3a1d10,0x1d001c3f1e04,0x600053f1e03,0x3f1e02,0x3f1e01,0x3e1e03,0x200013e1e04,0x1700163e1e05,0x2800273e1e06,0x1600113d1e06,0x2800263d1e07,0x2800263c1e08,0x3800353c1e09,0x4500423c1e0a,0x3b00373b1e0a,0x4800443b1e0b,0x4c00473a1e0c,0x5800523a1e0d,0x50004b391e0d,0x5c0056391e0e,0x670060391e0f,0x100013c1c05,0x3e1c00,0x401c00,0xe000e401c01,0x190019401c02,0x2e002e411c03,0x360035411c04,0x3e003d411c05]
  | 39 => #[0x450044421c05,0x4c004b421c06,0x540052421c07,0x5c0059421c08,0x640061421c09,0x6f006c431c0a,0x770072431c0b,0x760072431b0b,0x7e0078431b0c,0x85007f431b0d,0x8d0086431b0e,0x94008c431b0f,0x9c0092431b10,0xa30099431b11,0xa8009d421b12,0xb000a3421b13,0xb700a9421b14,0xbd00ad411b15,0xc400b3411b16,0xcc00b9411b17,0xca00b7401b17,0xd200bd401b18,0xd600c03f1b19,0xd500be3f1a19,0xdd00c33f1a1a,0xda00c13e1a1a,0xe200c63e1a1b,0xdf00c43d1a1b,0xe700c93d1a1c,0xe400c63c1a1c,0xe900c93b1a1d,0xe600c73a1a1d,0xee00cd3a1a1e,0xeb00ca391a1e,0xe800c7381a1e,0xe600c438191e,0xec00c737191f,0xe900c536191f,0xe500c235191f,0xe200bf34191f,0xdf00bd33191f,0xdc00ba32191f,0xcf00b031191e,0xcd00ad31181e,0xca00aa30181e,0xc000a330181d,0xb6009c30181c,0xb300982f181c,0xa900902f181b,0x9e00882f181a,0x94007f2f1819,0x91007d2f1719,0x8700742f1718,0x7b006a2f1717,0x81006f301717,0x750065301716,0x69005b301715,0x630056311714,0x4f0044321712,0x3c0032321611,0x26001e321610,0x34002c331610,0x1b001433160f,0x37160b]
  | 40 => #[0x391507,0x3a1507,0x3a1506,0x3b1505,0x3d1503,0x401400,0x200020411401,0x260025411402,0x350035421403,0x430042431404,0x490047431405,0x540052441406,0x5b0058441407,0x660062451408,0x70006c461409,0x75007046130a,0x79007447130a,0x7f007947130b,0x85007e47130c,0x89008148130c,0x8f008648130d,0x98008e49130e,0x9e009349130f,0xa100954a130f,0xa7009a4a1310,0xad009f4a1311,0xb600a64b1312,0xb500a34b1212,0xbb00a84b1213,0xbd00aa4c1213,0xc400ae4c1214,0xca00b24c1215,0xd200b74d1216,0xd900bb4d1217,0xdf00be4d1218,0xe500c14d1219,0xe300bd4d1119,0xea00c04d111a,0xec00c24e111a,0xf000c34d111b,0xf200c44e111b,0xf600c54d111c,0xfd00c84d111d,0xfa00c24d101d,0x10100c44d101e,0xff00c34c101e,0x10400c44b101f,0x10100bd4b0f1f,0xff00bc4a0f1f,0xfd00bb490f1f,0xfb00ba480f1f,0xfa00b9470f1f,0xf700b3470e1f,0xf500b2460e1f,0xee00b0460e1e,0xed00af450e1e,0xeb00ae440e1e,0xe400ac440e1d,0xe200ab430e1d,0xdf00a4430d1d,0xd700a1420d1c,0xce009d410d1b,0xc50099400d1a,0xbe0096400d19]
  | 41 => #[0xbb00933f0d19,0xb1008b3f0c18,0xad00883e0c18,0xa700843e0c17,0xa000813e0c16,0x9b007d3d0c16,0x9400793d0c15,0x8d00743d0c14,0x81006b3c0c13,0x7e00673c0b13,0x7600623c0b12,0x6e005c3c0b11,0x6600563c0b10,0x5e00503c0b0f,0x5500493c0b0e,0x4c00423c0b0d,0x4a003f3c0a0d,0x4000373c0a0c,0x35002e3c0a0b,0x2900223c0a0a,0x1800133c0a09,0x3c0a08,0x3c0a07,0x3d0a06,0x3d0905,0x3d0904,0x3e0903,0x3e0902,0x400500,0xa000a400501,0x130012400502,0x280026410503,0x3a0036420505,0x3f0039420506,0x49003d430407,0x4e003e430408,0x570041440409,0x5c004144040a,0x65004845040b,0x69004845040c,0x6d004f46040c,0x71004f46040d,0x6e004f46030d,0x75005547030e,0x79005547030f,0x7d005b48030f,0x80005b480310,0x870060490311,0x8b0060490312,0x8e00654a0312,0x9100654a0313,0x98006a4b0314,0x8e006a4b0214,0x94006f4c0215,0x96006f4c0216,0x9800744d0216,0x9b00744d0217,0x9f00784e0218,0x84007c4f0119,0x84008150011a,0x84008451011b,0x88008852011c,0x88008852001c,0x8c008c53001d]
  | 42 => #[0x90009054001e,0x90009054001f,0x8c008c53001f,0x7d0055470212,0x7a0055470211,0x73004f460210,0x70004f46020f,0x6c004845020f,0x68004845020e,0x65004845020d,0x61004044020d,0x5d004044020c,0x54003743030a,0x500037430309,0x450031420308,0x410031420307,0x35002b410306,0x300029410305,0x2b0026410304,0x3f0501,0x3f0502,0x3e0503,0x3e0504,0x3e0505,0x3e0506,0x14000f3e0507,0x38002e3e060a,0x4100343e060b,0x48003a3e060c,0x50003e3e060d,0x5700433e060e,0x5a00483e070e,0x61004c3e070f,0x6e00553f0710,0x7400583f0711,0x7b005b3f0712,0x80005f400712,0x860061400713,0x8c0062400714,0x950065410715,0x98006e410815,0x9e0070410816,0xa70072420817,0xaf0074430818,0xb50075430819,0xb70076440819,0xbb0080440919,0xc1008144091a,0xc3008245091a,0xc9008245091b,0xcb008346091b,0xd1008346091c,0xd3008447091c,0xd8008447091d,0xde008f480a1d,0xe00090490a1d,0xe60090490a1e,0xe800904a0a1e,0xef00914b0a1f,0xf5009c4c0b1f,0xf7009c4d0b1f,0xf8009c4e0b1f,0xfc00a64e0c1f,0xfe00a64f0c1f]
  | 43 => #[0xf800a64f0c1e,0xfa00a6500c1e,0xf400a6500c1d,0xf700af500d1d,0xf200ae500d1c,0xec00ae500d1b,0xe400ac4f0d1a,0xe100b14f0e19,0xdb00af4f0e18,0xd500ad4f0e17,0xcd00aa4e0e16,0xc800a74e0e15,0xc500a64d0e15,0xc000a34d0e14,0xc100a74d0f14,0xb900a24c0f13,0xb3009e4c0f12,0xab00984b0f11,0xa200924a0f10,0x9d008e4a0f0f,0x940088490f0e,0x8f008549100d,0x86007e48100c,0x7d007647100b,0x73006d46100a,0x6d0068461009,0x690064451009,0x63005f451008,0x5e005a451007,0x590056441007,0x530050441006,0x480046431105,0x3b003a421104,0x350034421103,0x2c002b411103,0x250025411102,0x200020411101,0x3e1100,0x3e1201,0x3d1202,0x3c1203,0x3c1204,0x3b1205,0x3a1206,0x391207,0x391208,0x381209,0x37130a,0x37130b,0x36130c,0xe000936130d,0x19001335130e,0x32002a35130f,0x38002f341310,0x48003d341311,0x560049341312,0x4d0042331312,0x5d0050331413,0x69005b331414,0x740064331415,0x7f006d331416,0x890076331417,0x93007d331418,0x9d0085331419]
  | 44 => #[0x9f0088331519,0xa9008f33151a,0xb2009633151b,0xbb009d33151c,0xbf00a034151c,0xc700a634151d,0xcb00a935151d,0xd600b335161e,0xd900b536161e,0xdc00b837161e,0xe500be37161f,0xe800c038161f,0xeb00c339161f,0xee00c53a161f,0xf300cb3b171f,0xf600cd3c171f,0xf900d03d171f,0xf400cd3e171e,0xf700d03f171e,0xef00cb3f171d,0xf200ce40171d,0xf400d140181d,0xf600d241181d,0xee00cd41181c,0xf000cf42181c,0xe800ca42181b,0xe300c743181a,0xdb00c2431819,0xdd00c4441819,0xd600bf441818,0xcf00b9441817,0xcb00b8451916,0xc400b2451915,0xbc00ad451914,0xb500a7451913,0xae00a1451912,0xa7009b451911,0x9f0096451910,0x98009045190f,0x91008a45190e,0x8a008345190d,0x83007d45190c,0x79007444190b,0x790075441a0b,0x72006e441a0a,0x6b0068441a09,0x60005d431a08,0x580056431a07,0x510050431a06,0x4c004a421a06,0x440043421a05,0x2e002d411a03,0xe000e401a01,0x3e1a00,0x3e1b01,0x3d1b02,0x3c1b03,0x3b1b04,0x12000d381b08,0x27001c351b0c,0x2b001f341b0d,0x390033341b0f,0x600055311c13,0x58004e301c13]
  | 45 => #[0x66005b301c14,0x5f00542f1c14,0x6d00612f1c15,0x7400662e1c16,0x8000712e1c17,0x7b006c2d1c17,0x8700772d1c18,0x8200722c1c18,0x8e007c2c1c19,0x9500812b1c1a,0x9c00872a1c1b,0xa700902a1c1c,0xa3008c291c1c,0xc600a9291d1f,0xc900ad2a1d1f,0xc300a82b1d1e,0xc600ab2c1d1e,0xa50095351e17,0x9b008d351e16,0x9f0091361e16,0x950088361e15,0x9a008d371e15,0x900084371e14,0x950089381e14,0x8b0080381e13,0x86007c391e12,0x8200793a1e11,0x7800703a1e10,0x73006c3b1e0f,0x6900633b1e0e,0x6600603c1e0d,0x5b00573c1e0c,0x62005e3d1e0c,0x5800543d1e0b,0x4e004b3d1e0a,0x4c00493e1e09,0x41003f3e1e08,0x3600343e1e07,0x3600353f1e06,0x2a00293f1e05,0x67005a2e1c15,0x2d0021351c0c,0x3c1b05,0x3e1b00,0xe000e401b01,0x190019401b02,0x2e002e411b03,0x360035411b04,0x3e003d411b05,0x450044421b05,0x4c004b421b06,0x540052421b07,0x530051421a07,0x5b0058421a08,0x63005f421a09,0x6e006a431a0a,0x760071431a0b,0x7d0077431a0c,0x84007e431a0d,0x8c0085431a0e,0x93008b431a0f,0x9b0091431a10,0xa20098431a11,0xa7009b421a12]
  | 46 => #[0xaf00a1421a13,0xad00a0421913,0xb500a6421914,0xba00aa411915,0xc200af411916,0xc900b5411917,0xc700b3401917,0xcf00b9401918,0xd300bc3f1919,0xdb00c13f191a,0xd800be3e191a,0xe000c43e191b,0xdd00c13d191b,0xe500c73d191c,0xe300c43d181c,0xe000c13c181c,0xe500c43b181d,0xe200c13a181d,0xea00c73a181e,0xe700c439181e,0xe400c138181e,0xe900c437181f,0xe600c236181f,0xe400be36171f,0xe100bc35171f,0xde00b934171f,0xdb00b633171f,0xd700b332171f,0xcb00aa31171e,0xc800a731161e,0xc500a330161e,0xbb009d30161d,0xb2009630161c,0xae00922f161c,0xa4008a2f161b,0x9a00822f161a,0x8f007a2f1619,0x8d00772f1519,0x82006e2f1518,0x7600642f1517,0x7c006a301517,0x700060301516,0x640055301515,0x5e0050311514,0x3d0032311412,0x47003c321412,0x36002c321411,0x1c0014321410,0x37140b,0x381309,0x391308,0x3a1307,0x3d1303,0x3f1200,0x401200,0x350034421203,0x420041431204,0x480047431205,0x540052441206,0x590056441107,0x640060451108,0x6e0069461109,0x74006e46110a,0x78007247110a]
  | 47 => #[0x7e007747110b,0x84007c47110c,0x87007f48110c,0x8d008448110d,0x96008b49110e,0x9b008e49100f,0x9e00904a100f,0xa400954a1010,0xaa00994a1011,0xb2009f4b1012,0xb800a34b1013,0xbb00a54c1013,0xc100a84c1014,0xc700ac4c1015,0xc500a84c0f15,0xcd00ad4d0f16,0xd300af4d0f17,0xd900b24d0f18,0xdf00b44d0f19,0xe500b64d0f1a,0xe500b24e0e1a,0xe900b24d0e1b,0xeb00b34e0e1b,0xef00b44d0e1c,0xf500b54d0e1d,0xfb00b64d0e1e,0xf800ae4d0d1e,0xf600ae4c0d1e,0xfa00ae4b0d1f,0xf900ad4a0d1f,0xf500a44a0c1f,0xf300a4490c1f,0xf200a3480c1f,0xf000a3470c1f,0xee00a2460c1f,0xe800a1460c1e,0xe40098460b1e,0xe20098450b1e,0xe00097440b1e,0xda0096440b1d,0xd80095430b1d,0xd00093420b1c,0xcc008a420a1c,0xc40088410a1b,0xbb0085400a1a,0xb50083400a19,0xb100813f0a19,0xab007f3f0a18,0xa400753e0918,0x9d00733e0917,0x9700703e0916,0x92006d3d0916,0x8b006a3d0915,0x8400663d0914,0x78005e3c0913,0x7500583c0813,0x6d00543c0812,0x66004f3c0811,0x5e004a3c0810,0x5600453c080f,0x4d003f3c080e,0x4400383c080d,0x4100333c070d,0x37002c3c070c]
  | 48 => #[0x2c00223c070b,0x1e00163c070a,0x3c0709,0x3c0708,0x3c0707,0x3d0706,0x3d0605,0x3d0604,0x3e0602,0x400200,0x90008400201,0x10000f400202,0x250020410203,0x36002d420205,0x3a002d420206,0x410037430107,0x440037430108,0x4c0040440109,0x4f004044010a,0x57004845010b,0x5a004845010c,0x5e004f46010c,0x60004f46010d,0x4f004f46000d,0x55005547000e,0x55005547000f,0x5b005b48000f,0x5b005b480010,0x600060490011,0x600060490012,0x6500654a0012,0x6500654a0013,0x6a006a4b0014,0x6f006f4c0015,0x6f006f4c0016,0x7400744d0016,0x7400744d0017,0x7800784e0018,0x84008451001b,0xb0008c53021e,0xaf008852021e,0xae008852021d,0xad008451021d,0xab008451021c,0xaa008150021c,0xb4007c4f031a,0xb200784e031a,0xaf00784e0319,0xad00744d0319,0xaa00744d0318,0xa7006f4c0318,0xa4006f4c0317,0x8f0055470512,0x8a0055470511,0x820050460510,0x7e005046050f,0x7a005045050f,0x75005045050e,0x71004f45050d,0x6d004e44050d,0x68004e44050c,0x5b004e43060a,0x56004b430609,0x4b0043420608]
  | 49 => #[0x46003f420607,0x390035410606,0x340031410705,0x2e002c410704,0x3f0801,0x3f0802,0x3e0803,0x3e0804,0x3e0805,0xb00083e0806,0x1e001a3e0807,0x2c00273e0908,0x3600303e0909,0x3f00383e090a,0x48003f3e090b,0x5000453e090c,0x58004b3e090d,0x5f00503e090e,0x6200543e0a0e,0x6900593e0a0f,0x7600633f0a10,0x7d00683f0a11,0x84006c3f0a12,0x890070400a12,0x8f0073400a13,0x950077400a14,0x9f007c410a15,0xa10081410b15,0xa80084410b16,0xb10089420b17,0xb9008d430b18,0xbf008f430b19,0xc20090440b19,0xc50097440c19,0xcb0099440c1a,0xcd009a450c1a,0xd3009c450c1b,0xd5009d460c1b,0xdc009f460c1c,0xde00a0470c1c,0xe400a1470c1d,0xe600a2480c1d,0xe900a9480d1d,0xeb00aa490d1d,0xf100ab490d1e,0xf300ac4a0d1e,0xfc00ae4c0d1f,0xff00b64c0e1f,0x10100b74d0e1f,0x10300b84e0e1f,0x10400b84f0e1f,0x10700c04f0f1f,0x10100bf4f0f1e,0x10300c0500f1e,0xfd00be500f1d,0xf700bd500f1c,0xf900c350101c,0xf300c150101b,0xeb00be4f101a,0xe100be4f1118,0xdb00bb4f1117,0xd900b94e1117,0xd300b64e1116,0xcd00b24e1115]
  | 50 => #[0xca00b14d1115,0xc400ad4d1114,0xbc00a74c1113,0xb600a34c1112,0xb700a64c1212,0xaf009f4b1211,0xa600984a1210,0xa000944a120f,0x97008d49120e,0x91008849120d,0x88008048120c,0x7e007847120b,0x75006f46120a,0x6f006b461309,0x6b0067451309,0x650062451308,0x5f005c451307,0x5a0058441307,0x540052441306,0x480047431305,0x3c003b421304,0x350035421303,0x260025411302,0x200020411301,0x3f1400,0x3e1400,0x3d1402,0x3c1403,0x3c1404,0x3b1405,0x3a1406,0x391407,0x391508,0x381509,0x37150a,0x37150b,0x36150c,0x19001436150d,0x22001b35150e,0x37003035150f,0x3d0035341510,0x4f0045341611,0x5c0051341612,0x55004a331612,0x620055331613,0x6e0060331614,0x79006a331615,0x830073331616,0x8e007b331617,0x980083331618,0xad009533171a,0xb6009c33171b,0xc000a333171c,0xc300a634171c,0xcc00ad34171d,0xd000b035171d,0xda00b935181e,0xde00bc36181e,0xe100bf37181e,0xec00c738181f,0xef00c939181f,0xf200cc3a181f,0xf500ce3b181f,0xf700d23b191f]
  | 51 => #[0xfa00d43c191f,0xfd00d63d191f,0xf800d43e191e,0xfb00d63f191e,0xf300d13f191d,0xf600d440191d,0xf700d541191d,0xf000d041191c,0xf200d242191c,0xea00cd42191b,0xec00cf421a1b,0xe600cc431a1a,0xde00c6431a19,0xe000c8441a19,0xd900c3441a18,0xd100bd441a17,0xcc00ba451a16,0xc500b4451a15,0xbd00ae451a14,0xb600a9451a13,0xaf00a3451a12,0xb000a4451b12,0xa9009e451b11,0xa10098451b10,0x9a0092451b0f,0x93008c451b0e,0x8c0085451b0d,0x84007f451b0c,0x7a0075441b0b,0x73006f441b0a,0x6b0068441b09,0x60005d431b08,0x590057431b07,0x520050431b06,0x200020411c01,0x3b1c04,0x190012381c08,0x310024341c0d,0x3b0035341c0f,0x8200732e1d17,0xc800ac291e1f,0xcc00af2a1e1f,0xc500aa2b1e1e,0xc800ae2c1e1e,0xc200a92d1e1d,0xc500ac2e1e1d,0xbb00a42e1e1c,0xbf00a82f1e1c,0xb900a3301e1b,0xb2009e311e1a,0xb600a2321e1a,0xac009a321e19,0xb0009e331e19,0xa60095331e18,0xaa0099341e18,0xaa0091281c1d,0xa0008b2b1c1b,0x8700752b1b19,0x6500582e1b15,0x5d00522f1b14,0x640059301b14,0x56004c301b13,0xc0008391a08,0x50003391a07]
  | 52 => #[0x3a1a06,0x3b1a05,0x3c1a05,0x3c1a04,0x190019401902,0x350035411904,0x3d003c411905,0x440043421905,0x4b004a421906,0x530051421907,0x5a0058421908,0x62005f421909,0x6e006a43190a,0x75007043190b,0x7c007743190c,0x7c007643180c,0x83007c43180d,0x8a008243180e,0x92008943180f,0x99008f431810,0xa00095431811,0xa50098421812,0xac009e421813,0xb400a4421814,0xb900a8411815,0xc000ad411816,0xbf00ab411716,0xc600b1411717,0xc400af401717,0xcc00b4401718,0xd000b73f1719,0xd800bc3f171a,0xd500b93e171a,0xdc00bf3e171b,0xd900bc3d171b,0xe100c13d171c,0xde00be3c171c,0xdc00bb3c161c,0xe100be3b161d,0xde00bb3a161d,0xe600c03a161e,0xe300be39161e,0xe000bb38161e,0xe200bb36161f,0xdf00b736151f,0xdc00b535151f,0xd900b234151f,0xd600af33151f,0xd200ac32151f,0xc600a331151e,0xc3009f31141e,0xbf009c30141e,0xb6009630141d,0xad008f30141c,0xa9008b2f141c,0x9f00842f141b,0x9c00802f131b,0x9200782f131a,0x8700702f1319,0x7c00672f1318,0x71005e2f1317,0x770063301317,0x6b005a301316,0x5f004f301315]
  | 53 => #[0x5c004b301215,0x560047311214,0x47003a311213,0x410035321212,0x35110d,0x36110c,0x36110b,0x37110b,0x3a1107,0x3b1005,0x3c1004,0x3c1003,0x3d1003,0x250025410f02,0x340034420f03,0x3a0039420f04,0x410040430f04,0x470045430f05,0x520050440f06,0x580055440f07,0x63005f450f08,0x6d0068460f09,0x72006b460e0a,0x75006f470e0a,0x7b0073470e0b,0x810077470e0c,0x84007b480e0c,0x8a007f480e0d,0x930086490e0e,0x98008a490e0f,0x9b008c4a0e0f,0xa100904a0e10,0xa700934a0e11,0xa500904a0d11,0xae00964b0d12,0xb300994b0d13,0xb6009b4c0d13,0xbb009d4c0d14,0xc100a04c0d15,0xc900a34d0d16,0xcf00a54d0d17,0xcd009f4d0c17,0xd200a04d0c18,0xd800a24d0c19,0xde00a34d0c1a,0xe000a34e0c1a,0xe300a34d0c1b,0xe500a44e0c1b,0xe900a44d0c1c,0xe6009b4d0b1c,0xeb009b4d0b1d,0xf1009c4d0b1e,0xef009b4c0b1e,0xeb00914c0a1e,0xed00904a0a1f,0xeb0090490a1f,0xe7008549091f,0xe5008548091f,0xe3008547091f,0xe1008446091f,0xdc008446091e,0xd7007846081e,0xd5007845081e,0xd3007844081e]
  | 54 => #[0xcd007844081d,0xcb007743081d,0xc4007642081c,0xbe006b42071c,0xb7006a41071b,0xaf006940071a,0xa90068400719,0xa500673f0719,0x9f00663f0718,0x9600593e0618,0x9000583e0617,0x8a00573e0616,0x8500553d0616,0x7f00533d0615,0x7900513d0614,0x6c004a3c0613,0x6700423c0513,0x60003f3c0512,0x59003c3c0511,0x5200383c0510,0x4a00333c050f,0x42002e3c050e,0x3900283c050d,0x3300213c040d,0x28001a3c040c,0x1b00103c040b,0x3c040a,0x3c0409,0x3c0408,0x3c0407,0x3d0306,0x3d0305,0x3d0304,0x3e0302,0x200020410003,0x2d002d420005,0x2d002d420006,0x370037430007,0x370037430008,0x400040440009,0x40004044000a,0x48004845000b,0x48004845000c,0x4f004f46000c,0xac008852021c,0xaf008c53021d,0xb1009054021e,0xdb008c53051e,0xda008852051e,0xd6008852051d,0xd4008451051d,0xd0008451051c,0xcf008150051c,0xcb007c4f061a,0xc900784e061a,0xc400784e0619,0xc200744d0619,0xbe00744d0618,0xc0006f4c0718,0xbb006f4c0717,0x990073470812,0x930072470811,0x8b006e460810,0x85006d46080f]
  | 55 => #[0x82006a45080f,0x7d006845080e,0x77006545080d,0x74006244080d,0x6e005f44080c,0x60005743090a,0x5a0053430909,0x4f0049420908,0x490045420907,0x3d0039410906,0x370034410a05,0x30002f410a04,0x260025400a04,0x1e001d400a03,0x150015400a02,0xc000c400a01,0x400a00,0x3f0a00,0x3f0a01,0x3f0b01,0x3f0b02,0x3e0b03,0x3e0b04,0x3e0b05,0x1400123e0b06,0x2400213e0b07,0x31002d3e0c08,0x3b00363e0c09,0x45003e3e0c0a,0x4d00463e0c0b,0x56004d3e0c0c,0x5e00533e0c0d,0x6600593e0c0e,0x6d005f3e0c0f,0x7c006d3f0d10,0x8300723f0d11,0x8a00773f0d12,0x8f007b400d12,0x960080400d13,0x9d0084400d14,0xa6008a410d15,0xad008e410d16,0xaf0092410e16,0xb80098420e17,0xc1009d430e18,0xc800a0430e19,0xca00a2440e19,0xd100a5440e1a,0xd300a6450e1a,0xd900a9450e1b,0xdc00ae450f1b,0xde00b0460f1b,0xe400b2460f1c,0xe600b3470f1c,0xed00b6470f1d,0xef00b7480f1d,0xf000b8490f1d,0xf700ba490f1e,0xfb00c14a101e,0x10500c44c101f,0x10700c54d101f,0x10a00cc4d111f,0x10b00cc4e111f,0x10d00cd4f111f]
  | 56 => #[0x10700cc4f111e,0x10b00d250121e,0x10400d050121d,0xfe00ce50121c,0xf800cb50121b,0xf300cd50131a,0xf100cb4f131a,0xeb00c84f1319,0xe500c54f1318,0xde00c14f1317,0xdc00c04e1317,0xd600bc4e1316,0xd000b84e1315,0xcd00b64d1315,0xc700b24d1314,0xc900b44d1414,0xc000ae4c1413,0xba00aa4c1412,0xb100a34b1411,0xa8009c4a1410,0xa200974a140f,0x99008f49140e,0x93008a49140d,0x89008248140c,0x81007b47150b,0x77007246150a,0x70006c461509,0x6c0069451509,0x660063451508,0x60005d451507,0x5b0059441507,0x550053441506,0x490048431505,0x3c003b421504,0x360035421503,0x2d002d411603,0x200020411601,0x401600,0x3f1600,0x3e1600,0x3e1601,0x3d1602,0x3c1603,0x3c1604,0x391708,0x381709,0x37170a,0x5000337170b,0xa000636170c,0x21001b36170d,0x28002235170e,0x3c003535170f,0x42003a341710,0x53004a341811,0x600056341812,0x59004f331812,0x66005a331813,0x720065331814,0x7d006e331815,0x870077331816,0x920080331817,0x9c0088331818,0xa60090331819,0xb1009a33191a]
  | 57 => #[0xba00a233191b,0xc400a933191c,0xc700ac34191c,0xd000b334191d,0xd400b635191d,0xdd00bc35191e,0xe000bf36191e,0xe300c237191e,0xee00ca371a1f,0xf100cd381a1f,0xf400d0391a1f,0xf600d23a1a1f,0xf900d53b1a1f,0xfc00d73c1a1f,0xff00d93d1a1f,0xfa00d73e1a1e,0xfb00d93e1b1e,0xfe00dc3f1b1e,0xf600d63f1b1d,0xf900d9401b1d,0xfb00db411b1d,0xf300d5411b1c,0xf500d7421b1c,0xed00d2421b1b,0xe700ce431b1a,0xe000c9431b19,0xe200ca441b19,0xda00c5441b18,0xd300bf441b17,0xcd00bc451b16,0xc700b7451c15,0xc000b1451c14,0xb800ab451c13,0xb100a5451c12,0xa9009f451c11,0xa20099451c10,0x9b0093451c0f,0x93008c451c0e,0x8c0086451c0d,0x850080451c0c,0x7a0076441c0b,0x73006f441c0a,0x6c0069441c09,0x60005e431c08,0x590057431c07,0x520050431c06,0x3e003d421c04,0x270027411d02,0x200020411d01,0x3b1d04,0x1f0017381d08,0x360028341d0d,0x3d0037341d0f,0x45003d331d10,0xa7008e281b1d,0x9c00862b1a1b,0x8400722b1a19,0x8a00772c1a19,0x7d006c2c1a18,0x8300722d1a18,0x7700672d1a17,0x7000612e1a16,0x6200552e1a15,0x69005c2f1a15]
  | 58 => #[0x27002033190f,0x21001734190e,0x1d001435190d,0x19001235190c,0x19001236190c,0x3c1805,0x3c1804,0x3c1803,0x3d1802,0x3e1801,0x3e1800,0x3f1800,0xe000e401801,0x190018401802,0x350034411704,0x3d003c411705,0x440042421705,0x4b0049421706,0x520050421707,0x590057421708,0x61005d421709,0x6c006843170a,0x74006e43170b,0x7b007543170c,0x82007b43170d,0x88008043160e,0x90008643160f,0x97008c431610,0x9e0092431611,0xa30095421612,0xaa009b421613,0xb100a1421614,0xb600a4411615,0xbe00a9411616,0xbc00a7411516,0xc300ac411517,0xc100aa401517,0xc800af401518,0xcd00b13f1519,0xd400b63f151a,0xd100b43e151a,0xd900b93e151b,0xd500b63d151b,0xdd00bb3d151c,0xdb00b73d141c,0xd800b53c141c,0xdc00b73b141d,0xd900b43a141d,0xe100b93a141e,0xde00b639141e,0xdb00b438141e,0xdd00b237131f,0xda00af36131f,0xd700ad35131f,0xd300aa34131f,0xd000a733131f,0xca00a032121f,0xbd009731121e,0xba009430121e,0xb0008e30121d,0xa7008730121c,0xa0007f2f111c,0x9600782f111b,0x8c00712f111a]
  | 59 => #[0x8100692f1119,0x7600602f1118,0x6700532f1017,0x6e0058301017,0x62004f301016,0x550044301015,0x4f0040311014,0x400032311013,0x2d0021311012,0x3a002d321012,0x1e0014320f11,0x320f10,0x13000b330f10,0x330f0f,0x340f0e,0x350f0d,0x360f0c,0x360f0b,0x370f0b,0x370e0a,0x380e09,0x390e08,0x390e07,0x3a0e07,0x3a0e06,0x3b0e05,0x3c0e04,0x3c0e03,0x3d0e03,0x3d0d02,0x3e0d01,0x3f0d00,0x400d00,0x200020410d01,0x250024410d02,0x340033420d03,0x3a0038420d04,0x40003f430c04,0x460044430c05,0x51004e440c06,0x560053440c07,0x61005c450c08,0x6a0064460c09,0x700068460c0a,0x74006c470c0a,0x790070470c0b,0x7f0074470c0c,0x810075480b0c,0x860078480b0d,0x8f007e490b0e,0x940081490b0f,0x9700844a0b0f,0x9c00864a0b10,0xa200894a0b11,0xaa008d4b0b12,0xa800884b0a12,0xad00894b0a13,0xb0008b4c0a13,0xb5008c4c0a14,0xba008d4c0a15,0xc2008e4d0a16,0xc7008f4d0a17,0xcd00904d0a18,0xca00854d0918]
  | 60 => #[0xcf00854d0919,0xd400854d091a,0xd600854e091a,0xd900854d091b,0xdb00854e091b,0xde00854d091c,0xda00794d081c,0xdf00794d081d,0xe400794d081e,0xe200794c081e,0xdd006f4c071e,0xde006c4a071f,0xdc006c49071f,0xd5006049061f,0xd4005e48061f,0xd2005e47061f,0xd0005e46061f,0xcb005e46061e,0xc4005046051e,0xc2005045051e,0xc0005044051e,0xbb005044051d,0xb9005043051d,0xb2005042051c,0xaa004142041c,0xa3004141041b,0x9c004140041a,0x970041400419,0x9300413f0419,0x8500323f0318,0x8000313e0318,0x7b00313e0317,0x7600313e0316,0x7100303d0316,0x6b002f3d0315,0x66002f3d0314,0x59002b3c0313,0x4f001d3c0213,0x48001c3c0212,0x42001a3c0211,0x3b00183c0210,0x3300153c020f,0x2a00123c020e,0x1f000c3c020d,0x3c010d,0x3c010c,0x3c010b,0x3c010a,0x3c0109,0x3c0108,0x3c0107,0x3d0006,0x3d0005,0x3d0004,0x3e0002,0x3e0001]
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
  k < 3896 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3872 : ∀ i : Fin 24, validPacked (3872+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3896) : validPacked i := by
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
  have hh := validCert_3872 ⟨i-3872,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨146,73,768,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x17001700160015001400130013001200110010000f000f000e000d000c000b,0x210021002100200020001f001e001e001d001c001b001a0019001900180018,0x28002800280027002700270026002600260025002400240024002300230022,0x2a002a002a002a002a002a002a002900290029002900290029002900290029,0x3200320032003100300030002f002f002e002e002d002c002c002c002b002b,0x3e003e003d003d003c003b003a003900380038003700360036003500340033,0x4c004c004b004a0049004800470046004500440043004200410040003f003f,0x5800570057005600550054005300520052005100500050004f004e004e004d,0x62006100610060005f005f005e005d005d005c005b005b005a005a00590059,0x6d006c006c006b006b006a0069006900680068006700660066006500640063,0x770077007600750075007400740074007300730072007100700070006f006e,0x830082008200810080007f007f007e007d007c007c007b007a007a00790078,0x87008700870087008600860086008600850085008500840084008400830083,0x8c008c008b008b008b008b008a008a008a0089008900890088008800880088,0x9400940093009200910091009000900090008f008e008d008d008d008c008c,0x9f009e009e009d009c009b009a009a00990099009800980097009700960095,0xac00ab00aa00a900a900a800a700a600a500a400a300a200a100a100a000a0,0xb700b700b600b600b500b400b300b300b200b100b000b000af00af00ae00ad,0xc300c200c100c100c000c000bf00be00be00bd00bc00bb00ba00ba00b900b8,0xcc00cb00cb00ca00ca00c900c900c800c800c700c700c600c600c500c400c3,0xd400d300d300d200d200d100d100d100d000cf00cf00ce00cd00cd00cc00cc,0xdc00db00db00da00da00da00d900d800d800d700d700d600d500d500d500d4,0xe300e200e200e100e000e000df00df00df00de00de00dd00dd00dd00dc00dc,0xec00ec00eb00eb00ea00e900e800e800e800e700e700e700e600e500e500e4,0xf400f400f300f300f200f200f100f100f000ef00ef00ee00ee00ed00ed00ec,0x10000ff00fe00fd00fc00fc00fb00fa00f900f900f800f800f700f600f600f5,0x10e010d010c010b010a01090108010701060106010501040103010201010101,0x11d011c011b011a0119011801170116011501140113011201110110010f010f,0x12a0129012801270127012601260125012401230122012101210120011f011e,0x13201320132013101300130012f012f012f012e012e012e012d012c012b012b,0x135013401340134013401340134013401340133013301330133013301330132,0x13a013901390139013801380138013701370137013601360136013601360135,0x1440143014201410140013f013f013e013e013e013d013d013c013b013a013a,0x14f014f014e014d014d014c014c014b014a0149014801470146014501450144,0x15b015b015a0159015901580157015701560155015401530153015201510150,0x1640163016001610161016201620162016201610160015f015e015d015d015c,0x17201710170016f016e016e016d016c016b016a016901690168016701660165,0x180017f017e017d017c017b017a017901780178017701770176017501740173,0x18a018901880188018701860186018501850185018401840183018201810181,0x18f018f018f018f018f018f018f018e018e018e018d018d018c018c018b018b,0x19101910191019101910190019001900190019001900190019001900190018f,0x19a019901980198019701960196019501950194019401930193019301920191,0x1a501a401a401a301a301a201a101a0019f019e019e019d019d019c019b019a,0x1b001af01ae01ae01ad01ad01ac01ab01aa01a901a801a801a701a701a601a5,0x1bc01bb01ba01ba01b901b901b801b701b601b601b501b401b301b201b101b1,0x1c701c701c601c601c501c401c401c301c201c201c101c001bf01be01bd01bd,0x1d001d001cf01cf01ce01ce01cd01cd01cc01cc01cb01cb01ca01c901c901c8,0x1da01da01d901d801d801d701d601d501d501d501d401d401d301d201d101d1,0x1e201e101e101e101e001e001df01df01de01de01dd01dc01dc01dc01db01db,0x1e801e801e701e701e701e601e601e601e501e501e501e401e401e401e301e3,0x1ee01ee01ed01ed01ed01ec01ec01eb01ea01ea01ea01ea01ea01e901e801e8,0x1f701f601f501f501f401f401f301f301f201f201f101f001f001ef01ef01ef,0x203020302020201020001ff01fe01fe01fd01fd01fc01fb01fa01f901f901f8,0x2100210020f020e020d020d020c020b020a0209020802080207020602050204,0x21d021c021b021a021902190218021702170216021502140213021202120211,0x2290229022802270226022602250225022402230222022102200220021f021e,0x23202310230022f022f022e022e022e022d022d022c022c022b022b022a022a,0x238023702360236023602360235023502340234023402340233023302330233,0x23d023c023c023c023b023b023b023a023a023a023902390239023902380238,0x2450245024502440244024402430243024202420241024102400240023f023e,0x2500250024f024f024e024d024c024c024b024a024a02490248024702470246,0x25b025a02590259025802580257025602560255025502540253025302520251,0x265026402630262026102610260025f025f025e025d025d025c025b]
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

def localPhase1 : Phase := ⟨146,73,800,32⟩
def refs1 : Array ℕ := #[0x270026f026e026e026d026c026c026b026a026a010102690268026802670266,0x27b027b027a027902780277027702760275027402730273027200f702710270,0x286028602860285028502840283028202810280027f027e027d027d027c027c,0x28b028b028b002d002d002d028a028a028a002f028902880288028702870287,0x28e028e028e028e028e028d028d028d028d028d028d028d028d028d028d028c,0x2960296029602950294029402930293029202910290029002900290028f028f,0x2a202a202a102a102a0029f029e029d029c029c029b029a029a029902980297,0x2b002b002af02ae02ad02ac02ab02aa02a902a802a702a602a502a402a302a3,0x2bc02bb02bb02ba02b902b802b702b602b602b502b402b402b302b202b202b1,0x2c702c602c602c502c402c402c302c202c202c102c002bf02be02be02bd02bd,0x2d202d102d102d002d002cf02ce02ce02cd02cd02cc02cb02cb02ca02c902c8,0x2dc02dc02db02da02da02d902d902d902d802d802d702d602d502d502d402d3,0x2e702e602e602e502e402e402e402e302e202e102e102e002df02df02de02dd,0x87008700870087008600860086008600850085008502e802e802e802e702e7,0x2ea02ea02e902e902e9008b008a008a008a0089008900890088008800880088,0x2f302f202f102f002ef02ef02ee02ee02ee02ed02ec02eb02eb02eb02ea02ea,0x2fe02fd02fd02fc02fb02fa02f902f902f802f802f702f702f602f602f502f4,0x30b030a03090308030803070306030503040303030203010300030002ff02ff,0x317031703160316031503140313031203110310030f030f030e030e030d030c,0x32303220321032103200320031f031e031e031d031c031b031a031a03190318,0x32c032b032b032a032a03290329032803280327032703260326032503240323,0x33403330333033203320331033103310330032f032f032e032d032d032c032c,0x33c033b033b033a033a03390338033803380337033703360335033503350334,0x34203420342034103400340033f033f033f033e033e033d033d033d033c033c,0x34c034b034a034a034903480347034703470346034603460345034403440343,0x35503550354035403530352035103510350034f034f034e034e034d034d034c,0x35e035d035c035b000800080009000a000b035a035903590358035703570356,0x3680367036603650364036402650363000000000001036203610360035f035f,0x376037503740373037203710370036f036e036e036d036c036b036a03690369,0x3830382038103800380037f037f037e037d037c037b037a037a037903780377,0x38b038a038a0389038803880387038703870386038603860385038503840384,0x38e038d038d038d038d038d038d038d038d038c038c038c038c038c038c038b,0x393039203920392039103910391039003900390038f038f038f038f038f038e,0x39e039d039c039b039a03990399039803980398039703970396039503940393,0x3a903a903a803a703a703a603a603a503a403a303a203a103a0039f039f039e,0x3b503b503b403b303b303b203b103b003af03ae03ad03ac03ac03ab03aa03aa,0x3bb03b803b903ba03ba020f020f020f020f03ba03b903b903b803b703b703b6,0x3c903c803c703c603c503c503c403c303c203c103c003c003bf03be03bd03bc,0x3d703d603d503d403d303d203d103d003cf03cf03ce03ce03cd03cc03cb03ca,0x3e003df03de03de03dd03dc03dc03db03db03db01ef01ef03da03da03d903d8,0x19001900190019001900190019001910191019103e203e20193019303e103e1,0x191019101910191019101900190019001900190019001900190019001900190,0x3eb03ea03e903e903e803e703e703e603e603e503e503e403e403e403e30191,0x3f603f503f503f403f403f303f203f103f003ef03ef03ee03ee03ed03ec03eb,0x1b001af01ae01ae01ad01ad01ac01ab01aa01a901a801a801a701a701a603f6,0x1bc01bb01ba01ba01b901b901b801b701b601b601b501b401b301b201b101b1,0x1c701c701c601c601c501c401c401c301c201c201c101c001bf01be01bd01bd,0x3f701d001cf01cf01ce01ce01cd01cd01cc01cc01cb01cb01ca01c901c901c8,0x4010401040003ff03ff03fe03fd03fc03fc03fc03fb03fb03fa03f903f803f8,0x1e201e201e201e2040704070406040604050405040404030403040304020402,0x40801e801e701e701e701e601e601e601e501e501e501e401e401e401e301e3,0x40e040e040d040d040d040c040c040b040a040a040a040a040a040904080408,0x4170416041504140413041304120412041104110410040f040f018401840184,0x4230423042204210420041f041e041e041d041d041c041b041a041904190418,0x42e042e01620162042d042d042c042b042a0429042804280427042604250424,0x43c043b043a043904380437043604350435043404330432043104300430042f,0x44904480447044604450445044404440443044204410440043f043f043e043d,0x45204510450044f044f044e044e044e044d044d044c044c044b044b044a044a,0x458045804570457045704570456045604550455045504550454045404540453,0x45e045d045d045d045c045c045c045b045b045b045a045a045a045a04590458,0x46704660466046504650465046404640463046304620462046104610460045f,0x472047204710470046f046e046d046d046c046b046b046a0469046804680468,0x47d047c047b047b047a04790478047704770476047604750474047404730473,0x26602660487048704860485048404830482048104810480047f047f047e047d]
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

def localPhase2 : Phase := ⟨146,73,832,32⟩
def refs2 : Array ℕ := #[0x4930492049104910490048f048f048e048d048d048c048b048a048a04890488,0x4a004a0049f049e049d049c049c049b049a0499049804970496049504940493,0x4ab04ab04ab04aa04aa04a904a804a804a704a604a504a404a304a304a204a1,0x4b104b104b104b004b004b004af04af04af04ae04ad04ad04ad04ac04ac04ac,0x4b404b404b404b404b404b304b304b304b304b304b304b304b304b304b304b2,0x4bc04bc04bc04bb04ba04ba04b904b904b804b704b604b604b604b604b504b5,0x4c804c804c704c704c604c504c404c304c204c204c104c004c004bf04be04bd,0x4d504d504d404d304d204d104d004cf04ce04ce04cd04cc04cb04ca04c904c9,0x4e104e004e004df04de04dd04dc04db04db04da04d904d904d804d704d704d6,0x4ec04eb04eb04ea04e904e904e804e704e704e604e504e404e304e304e204e2,0x4f604f504f504f404f404f304f204f204f104f104f004ef04ef04ee04ed04ed,0x2dc02dc02db02da02da02d902d902d902d802d802d702d704f904f904f804f7,0x83008200820081008002e402e402e302e202e102e102e002df02df02de02dd,0x4fd04fc04fc04fc04fb04fb04fb04fb04fa04fa04fa00840084008400830083,0x5030503050205020502050105000500050004ff04ff04ff04fe04fe04fe04fe,0x50b050a050905080507050705060506050604bf050505040504050405030503,0x516051505150514051305130512051105100510050f050f050e050e050d050c,0x5230522052105200520051f051e051d051c051b051a05190518051805170517,0x52f052f052e052e052d052c052b052a05290528052705270526052605250524,0x53b053a05390539053805380537053605360535053405330532053205310530,0x54405430543054205420541054105400540053f053f053e053e053d053c053b,0x54b054a054a0549054905480548054805470546054605460545054505440544,0x55305520552055105510551055005500550054f054f054e054d054c054c054b,0x55a055a055a0559055805570556055605560555055505540554055405530553,0x56305630562056205610560055f055f055f055e055e055e055d055c055c055b,0x56b056b056a056a056905690568056805670566056605650565056405640563,0x577057605750574057305730572057105700570056f056f056e056d056d056c,0x585058405830582058105810580057f057e057e057d057c057b057a05790578,0x593059205910590058f058e058d058c058b058b058a05890588058705860586,0x5a0059f059e059d059d059c059c059b059a0599059805970597059605950594,0x5a705a705a705a605a505a505a405a405a405a305a305a305a205a205a105a1,0x5a905a905a905a905a905a905a905a905a905a805a805a805a805a805a805a7,0x5af05ae05ae05ae05ad05ad05ad05ac05ac05ac05ab05aa05aa05aa05aa05a9,0x5b905b805b705b605b505b405b405b305b305b305b205b205b105b005af05af,0x5c405c405c305c205c205c105c105c005bf05be05bd05bc05bb05ba05ba05b9,0x5cf05cf05ce05cd05cd05cc05cb05cb05ca05c905c805c705c705c605c505c5,0x5d505d205d305d405d4020e020e020e020e05d405d305d305d205d105d105d0,0x5e305e205e105e005df05df05de05dd05dc05db05da05da05d905d805d705d6,0x5f105f005ef05ee05ed05ec05eb05ea05e905e905e805e805e705e605e505e4,0x3e003df03de03de03dd03dc03dc03db03db03db01ef01ef03da03da03d903d9,0x5f505f505f505f505f505f505f505f405f405f405f305f303e403e405f203e1,0x5f405f405f405f405f405f505f505f505f505f505f505f505f505f505f505f5,0x3eb03ea03e903e903e803e703e703e603e603e503e503e403e403e403e305f4,0x3f603f503f503f403f403f303f203f103f003ef03ef03ee03ee03ed03ec03eb,0x1b001af01ae01ae01ad01ad01ac01ab01aa01a901a801a801a701a701a603f6,0x5f601bb01ba01ba01b901b901b801b701b601b601b501b401b301b201b101b1,0x60106010600060005ff05fe05fe05fd05fc05fc05fb05fa05f905f805f705f7,0x3f703f706090609060806080607060706060606060506050604060306030602,0x60a0401040003ff03ff03fe03fd03fc03fc03fc03fb03fb03fa03f903f803f8,0x61106110611061106100610060f060f060e060e060d060c060c060c060b060b,0x618061806170616061606150615061506140614061406130613061306120612,0x61e061e061d061d061d061c061c061b061a061a061a061a061a061906180618,0x628062706260626062506250624062406230622062106200620061f061f061f,0x63406340633063206310630062f062f062e062e062d062c062b062a062a0629,0x6410640063f063f063e063e063d063c063b063a063906390638063706360635,0x64e064d064c064b064a064a0649064806480647064606450644064306430642,0x65a065a0659065806570657065606560655065406530652065106510650064f,0x6640663066206610661066006600660065f065f065e065e065d065d065c065b,0x66b066a06690669066906690668066806670667066706670666066606660665,0x67106700670066f066e066e066e066d066d066d066c066c066c066c066b066b,0x679067906790678067806770676067606750675067406740673067306720672,0x684068406830683068206810680067f067e067d067d067c067b067a067a067a,0x68e068d068c068c068b068b068a068906890688068806870686068606850685,0x4880488069806970696069506940694069306920692069106900690068f068e]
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

def localPhase3 : Phase := ⟨146,73,864,32⟩
def refs3 : Array ℕ := #[0x6a406a306a206a206a106a006a0069f069e069e069d069c069b069b069a0699,0x6b006b006af06ae06ad06ac06ac06ab06aa06a906a806a806a706a606a506a4,0x6bb06bb06bb06ba06ba06b906b806b806b706b606b506b406b306b306b206b1,0x6c106c106c106c006c006c006bf06bf06bf06be06bd06bd06bd06bc06bc06bc,0x6c406c406c406c406c406c306c306c306c306c306c306c306c306c306c306c2,0x6cc06cc06cc06cb06ca06ca06c906c906c806c806c706c606c606c606c506c5,0x6d706d706d606d606d506d406d306d206d106d106d006cf06cf02ed06ce06cd,0x6e406e406e306e206e106e006df06de06dd06dd06dc06db06da06d906d806d8,0x6f006ef06ef06ee06ed06ec06eb06ea06ea06e906e806e806e706e606e606e5,0x4ec04eb04eb04ea04e904e904e804e704e704e604e504e506f206f206f106f1,0x2d202d102d102d002d004f304f204f204f104f104f004ef04ef04ee04ed04ed,0x7706f806f706f606f606f506f506f506f406f406f302d602d502d502d402d3,0x703070207020701070006ff06ff06fe06fd06fc06fc06fb06fa06fa06f90078,0x708070707070707070607060706070607050705070507040704070407030703,0x70e070e070d070d070d070d070c070b070b070a070a070a0709070907090709,0x714071306b7071206b906b907110711071102990710070f070f070f070e070e,0x71f071e071e071d071c071c071b071a07190719071807180717071707160715,0x72c072b072a0729072907280727072607250724072307220721072107200720,0x73607360735073507340733073207320731073006990699072f072f072e072d,0x7410740073f073f073e073e073d073c073c073b073a073a0739073907380737,0x74a074907490748074807470747074607460745074507440744074307420741,0x75107500750074f074f074e074e074e074d074c074c074c074b074b074a074a,0x758075707570756075607560755075507550754075407530752075207520751,0x75e075e075e075d075c075c075b075b075b075a075a07590759075907580758,0x76707670766076607650764076307630763076207620762076107600760075f,0x770076f076e076e076d076d076c076c076b076a076a07690769076807680767,0x77c077b077a0779077807780777077607750775077407740773077207720771,0x78907880787078607850785078407830782078207810780077f077e077d077d,0x7970796079507940793079207910790078f078f078e078d078c078b078a078a,0x7a407a307a207a107a107a007a0079f079e079d079c079b079b079a07990798,0x7ac07ac07ac07ab07aa07aa07a907a907a907a807a807a707a607a607a507a5,0x7af07af07af07af07af07af07af07ae07ae07ad07ad07ad07ad07ad07ad07ac,0x7b407b307b307b307b207b207b207b107b107b107b007b007b007b007b007af,0x7bd07bc07bb07ba07b907b807b807b707b707b7040c040c07b607b507b407b4,0x7c807c807c707c607c607c507c507c407c307c207c107c007bf07be07be07bd,0x7d407d407d307d207d207d107d007d007cf07ce07cd07cc07cc07cb07ca07c9,0x7db07d707d807d907d907da07da07da07da07d907d807d807d707d607d607d5,0x5e305e205e105e005df05df05de05dd05dc05db05da05da05d905d805d707dc,0x7e907e807e707e607e507e407e307e207e107e107e007e007df07de07dd05e4,0x7f207f107f007f007ef07ee07ee07ed07ed07ed07ec07ec07eb07eb07ea07ea,0x5f505f505f505f505f505f505f505f405f405f405f305f303e403e405f205f2,0x5f405f405f405f405f405f505f505f505f505f505f505f505f505f505f505f5,0x3eb03ea03e903e903e803e703e703e603e603e503e503e403e403e403e305f4,0x1a503f503f503f403f403f303f203f103f003ef03ef03ee03ee03ed03ec03eb,0x7fd07fc07fb07fb07fa07fa07f907f807f707f607f507f507f407f407f301a5,0x5f608070806080607da07da080508040803080308020801080007ff07fe07fe,0x80806010600060005ff05fe05fe05fd05fc05fc05fb05fa05f905f805f705f7,0x811081108100810080f080f080e080e080d080d080c080c080b080a080a0809,0x81b081b081a0819081908180817081608160816081508150814081308120812,0x8220822082208220821082108200820081f081f081e081d081d081d081c081c,0x829082908280828082808270827082708260825082508240824082408230823,0x82e082e082d082d082d05b205b2082c082b082b082b082b082b082a08290829,0x836079c08350835083408340833083308320832083108300830082f082f082f,0x78e078e078f083a079007910793079307950795079707980839083808380837,0x781078107820782078407840785083f07860787083e083e083d083c083b078c,0x84b084a0849084808470847084608450845084408430842084108400840077f,0x8580857085608550854085408530853085208510850084f084e084e084d084c,0x8610860085f085e085e085d085d085d085c085c085b085b085a085a08590859,0x867086708660866086608650864086408630863086308630862086208620862,0x86c086b086b086b086a086a086a086908690869086808680868086808670867,0x8740874087408730873087308720872087108710870086f086e086e086d086d,0x8800880087f087e087d087c087b087b087a0879087908780877087608760875,0x88a088908880888088708870886088508850884088408830882088208810881,0x6990699073107310892089108900890088f088e088e088d088c088c088b088a]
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

def localPhase4 : Phase := ⟨146,73,896,32⟩
def refs4 : Array ℕ := #[0x89c089b089a089a089908980898089700540054089608950894089408930527,0x8a808a808a708a608a508a408a408a308a208a108a008a0089f089e089d089c,0x8b108b108b108b008b0050708af08af050908ae08ad08ac08ab08ab08aa08a9,0x8b608b608b606c706c706c708b508b508b506c908b408b308b308b208b208b2,0x8b908b908b908b908b908b808b808b808b808b808b808b808b808b808b808b7,0x8c008c008c08c008bf08bf08be08be08bd08bd08bc08bb08bb08bb08ba08ba,0x8ca08ca08c908c908c808c708c608c508c408c408c308c208c2008f08c108c1,0x6e406e406e306e206e106e006df06de06dd06dd06dc08ce08cd08cc08cb08cb,0x4e104e004e004df04de06ec06eb06ea06ea06e906e806e806e706e606e606e5,0x2c708d508d508d408d308d308d208d108d108d008cf04e404e304e304e204e2,0x6d006c006c006b006b08db08da08da08d908d908d808d708d708d602c802c8,0x8e208e108e008df08df08de08de08de08dd08dd08dc007100700070006f006e,0x8ed08ec08ec08eb08ea08ea08ea08e908e808e708e708e608e508e508e408e3,0x8f208f108f108f108f008f008f008f008ef08ef08ef08ee08ee08ee08ed08ed,0x8f808f808f708f708f708f708f608f508f508f408f408f408f308f308f308f3,0x8fe08fd04a708fc04a904a908fb08fb08fb003508fa08f908f908f908f808f8,0x9090908090809070906090509040904090309030902090209010901090008ff,0x48c0915091409130913091209110910090f090e090d090c090b090b090a090a,0x920091f091e091e091d091c091b091b0697091a091909190918048909170916,0x92c092b092a092a092909280927092609260925092409240923092309220921,0x9350934093409330933093209320931093109300930092f092f092e092d092c,0x93d093c093c093b093b093a093a093a09390938093809370936093609350935,0x94509440944094309430943094209420942094109410940093f093e093e093d,0x94d094c094c094b094a094a0949094909490948094809470947094709460945,0x957095609550955095409530952095209520951095109510950094f094f094e,0x960095f095e095e095d095d095c095c095b095a095a09590959095809580957,0x645096b096a0969096809680967096609650965096409640963096209620961,0x6390972063a063b063d063d063e0971063f063f06400970096f096e096d096c,0x62d0979062e0978062f09770630097609750975097409730635063606380638,0x9810980097f097e097e097d097d097c097b097a062706280628062a062b062c,0x988098809880987098609860985098509850984098409840983098309820982,0x18f018f018f018f018f018f018f018f018f018e018e018e018e098909890988,0x98e098d098d098d098c098c098c098b098b098b098a098a098a098a098a018f,0x99809970996099509940993099309920992099201ec01ec09910990098f098e,0x9a309a309a209a109a109a009a0099f099e099d099c099b099a099909990998,0x7d407d407d307d207d207d107d007d007cf07ce07cd07cc07cc07cb07ca07ca,0x9a809a509a609a709a701b901b901b901b909a709a609a609a509a409a407d5,0x9b609b509b409b309b209b209b109b009af09ae09ad09ad09ac09ab09aa09a9,0x7e907e807e707e607e507e407e307e207e107e107e007e007df07de07dd09b7,0x7f207f107f007f007ef07ee07ee07ed07ed07ed07ec07ec07eb07eb07ea07ea,0x5f505f505f505f505f505f505f505f405f405f405f305f303e403e405f205f2,0x19105f405f405f405f405f505f505f505f505f505f505f505f505f505f505f5,0x19a019901980198019701960196019501950194019401930193019301920191,0x1a501a401a401a301a301a201a101a0019f019e019e019d019d019c019b019a,0x20507fc07fb07fb07fa07fa07f907f807f707f607f507f507f407f407f301a5,0x9bc09bb09ba09ba020e020e09b9020d020c020c020a020909b8020802070207,0x9c809c809c709c609c509c409c409c309c209c209c109c009bf09be09bd09bd,0x9d109d109d009d009cf09cf09ce09ce09cd09cd09cc09cc09cb09ca09ca09c9,0x9dc09dc09db09da09da09d909d809d709d709d609d509d509d409d309d209d2,0x9e409e409e409e409e309e209e109e109e009e009df09de09de09de09dd09dd,0x9eb09ea09e909e909e909e809e809e809e709e709e709e609e609e609e509e5,0x9f109f109f009f009f009ef09ef09ee09ed09ed09ed09ed09ed09ec09eb09eb,0x597059809f909f909f809f809f709f709f609f609f509f409f409f309f309f2,0x58a058a058b09ff058c058d058f058f0591059109fe09fd09fc09fb09fb09fa,0xa05057d057e057e0580058005810a04058205830a030a030a020a010a000588,0xa110a100a0f0a0e0a0d0a0d0a0c0a0b0a0b0a0a0a0905770a080a070a070a06,0xa1e0a1e0a1d0a1c0a1b0a1a0a190a190a180a170a160a150a140a140a130a12,0xa280a270a260a250a250a240a240a230a220a220a210a210a200a200a1f0a1f,0xa2e0a2e0a2d0a2d0a2d0a2d0a2c0a2c0a2b0a2b0a2b0a2a0a290a290a290a29,0xa350a340a340a330a320a320a320a310a310a310a300a300a300a300a2f0a2e,0xa3d0a3d0a3d0a3c0a3c0a3c0a3b0a3a0a390a390a380a380a370a370a360a36,0xa470a470a460a460a450a440a430a430a420a410a410a400a3f0a3e0a3e0a3e,0xa530a520a510a510a500a4f0a4e0a4d0a4d0a4c0a4c0a4b0a4a0a4a0a490a48,0x5270527052905290a5b0a5a0a590a590a580a570a570a560a550a550a540a53]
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

def localPhase5 : Phase := ⟨146,73,928,32⟩
def refs5 : Array ℕ := #[0xa650a640a630a630a620a610a610a6002b802b80a5f0a5e0a5d0a5d0a5c030f,0xa720a720a710a700a6f0a6e0a6e0a6d0a6c0a6b0a6a0a690a680a670a660a65,0xa7b0a7b0a7b0a7a0a7a02ef0a790a7902f10a780a770a760a750a750a740a73,0xa800a800a8008bc08bc08bc0a7f0a7f0a7f08be0a7e0a7d0a7d0a7c0a7c0a7c,0xa810a810a810a810a810a810a810a810a810a810a810a810a810a810a810a81,0x8c008c008c08c008bf08bf08be08be08bd08bd08bc08bc08bc08bc0a820a82,0x6d706d706d606d606d508c708c608c508c408c408c308c208c2008f08c108c1,0x4d50a8b0a8a0a890a880a870a860a850a840a840a8306db06da06d906d806d8,0x2bc02bb02bb02ba02b90a920a910a900a900a8f0a8e0a8e0a8d0a8c0a8c04d6,0x620a990a990a980a970a970a960a950a950a940a9302bf02be02be02bd02bd,0xaa30aa20aa20aa10aa10aa00a9f0a9e0a9d0a9d0a9c0a9b0a9b0a9a00630063,0xaae0aad0aac0aab0aab0aaa0aaa0aaa0aa90aa90aa80aa70aa60aa60aa50aa4,0xab90ab80ab80ab70ab60ab60ab60ab50ab40ab30ab30ab20ab10ab10ab00aaf,0xabe0abd0abd0abd0abc0abc0abc0abc0abb0abb0abb0aba0aba0aba0ab90ab9,0xac40ac40ac30ac30ac30ac20ac10ac10ac10ac00ac00ac00abf0abf0abf0abf,0xaca0aca02810ac90ac80ac80ac70ac70ac70ac602860ac50ac50ac50ac40ac4,0xad50ad40ad40ad30ad20ad20ad10ad10ad00ad00acf0acf0ace0acd0acc0acb,0xae20ae10ae00adf0adf0ade0add0adc0adb0ada0ad90ad80ad70ad70ad60ad6,0xaeb0aeb0aea0aea0ae90ae80ae70ae70ae60ae502660266026702670ae40ae3,0xaf60af50af40af40af30af30af20af10af10af00aef01150aee0aee0aed0aec,0xaff0afe0afe0afd0afd0afc0afc0afb0afb0afa0afa0af90af90af80af70af6,0xb070b060b060b050b050b040b040b040b030b020b020b020b010b010b000aff,0xb0e0b0d0b0d0b0c0b0c0b0c0b0b0b0b0b0b0b0a0b0a0b090b080b080b080b07,0xb150b140b140b130b120b120b110b110b110b100b100b0f0b0f0b0f0b0e0b0e,0xb1e0b1e0b1d0b1d0b1c0b1b0b1a0b1a0b1a0b190b190b190b180b170b170b16,0xb260b260b250b250b240b240b230b230b220b210b210b200b200b1f0b1f0b1e,0x4320b320b310b300b2f0b2f0b2e0b2d0b2c0b2c0b2b0b2a0b290b280b280b27,0x4280b3904290b380b370b370b360b3501620162042e0b34042f04300b330b33,0x41c0b3d041d0b3c041e0b3b041f04200422042204230b3a0424042504270427,0xb460b450b440b430b430b420b420b410b400b3f0b3e01f701f70419041a041b,0x18c018c018c0b4c0b4b0b4b0b4a0b4a0b4a0b490b490b490b480b480b470b47,0x19001900190019001900190019001900190019101910191019101910191018c,0x98f0b500b500b500b4f0b4f0b4f0b4e0b4e0b4e0b4d0b4d0b4d0b4d0b4d0190,0x99809970996099509940993099309920992099201ec01ec09910990098f098f,0xb5b0b5b0b5a0b590b590b580b580b570b560b550b540b530b520b510b510998,0xb660b660b650b640b640b630b620b620b610b600b5f0b5e0b5e0b5d0b5c0b5c,0x9a809a509a609a709a701b901b901b901b909a709a609a609a509a409a40b67,0x9b609b509b409b309b209b209b109b009af09ae09ad09ad09ac09ab09aa09a9,0x7e907e807e707e607e507e407e307e207e107e107e007e007df07de07dd09b7,0x3e007f107f007f007ef07ee07ee07ed07ed07ed07ec07ec07eb07eb07ea07ea,0x19001900190019001900190019001910191019103e203e20193019303e103e1,0x191019101910191019101900190019001900190019001900190019001900190,0xb48019901980198019701960196019501950194019401930193019301920191,0x1f901f701f70b3f0b3f0b400b410b420b680b430b430b450b450b460b470b48,0x42504240423020302020202020001ff0b6901fe01fd01fd01fc01fc01fa01f9,0xb6d0b6c02100210020f020f0b6b0b360b370b370b3804290b6a042804270427,0xb790b790b780b780b770b760b760b750b740b730b720b710b700b6f0b6e0b6e,0xb830b830b820b820b810b800b7f0b7f0b7e0b7e0b7d0b7d0b7c0b7b0b7b0b7a,0xb8e0b8d0b8c0b8b0b8b0b8a0b890b880b880b880b870b870b860b850b840b84,0xb950b950b950b950b940b940b930b930b920b920b910b900b900b900b8f0b8f,0xb9c0b9c0b9b0b9b0b9b0b9a0b9a0b9a0b990b990b990b980b980b980b970b96,0xba30ba30ba20ba20ba20ba10ba10ba00b9f0b9f0b9f0b9f0b9f0b9e0b9d0b9c,0xbac037b0bab0bab0baa0baa0ba90ba90ba80ba80ba70ba60ba60ba50ba50ba4,0xbb10bb10aef0bb0036f03700372037203740374037603770baf0bae0bae0bad,0xbb60bb60bb50bb50ae6026503640bb4036503660368036803690bb3036a0bb2,0xbc00bbf0bbe0bbd0bbc0bbc0bbb0bba0bba0bb90bb8035e0bb7036003600361,0xbcc0bcc0bcb0bca0bc90bc90bc80bc80bc70bc60bc50bc40bc30bc30bc20bc1,0xbd60bd50bd40bd30bd30bd20bd20bd20bd10bd10bd00bd00bcf0bcf0bce0bcd,0xbdc0bdc0bdb0bdb0bdb0bdb0bda0bd90bd80bd80bd80bd80bd70bd70bd70bd7,0xbe20be10be10be10be00be00be00bdf0bdf0bdf0bde0bdd0bdd0bdd0bdc0bdc,0xbeb0beb0beb0bea0bea0be90be80be80be70be70be60be60be50be50be40be3,0xbf50bf50bf40bf40bf30bf20bf10bf10bf00bef0bef0bee0bed0bec0bec0bec,0xc010c000bff0bff0bfe0bfd0bfc0bfb0bfb0bfa0bfa0bf90bf80bf80bf70bf6,0x30f030f031103110c08005d0c070c070c060c050c050c040c030c030c020c01]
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

def localPhase6 : Phase := ⟨146,73,960,32⟩
def refs6 : Array ℕ := #[0xc120c110c100c100c0f0c0e0c0e0c0d04dd04dd0c0c0c0b0c0a0c0a0c0900b0,0xc1f0c1f0c1e0c1d0c1c0c1b0c1b0c1a0c190c180c170c160c150c140c130c12,0x8e008e008e0090009000910c250c2500930c240c230c220c210c210c200c20,0xa800a800a8008bc08bc08bc0a7f0a7f0a7f08be0a7e0a7e0a7e0c260c260c26,0x8b908b908b908b908b90a810a810a810a810a810a810a810a810a810a810a81,0x6cc0c2c0c2c0c2b0c2a0c2a0c290c290c280c280c2708bb08bb08bb08ba08ba,0x4c804c804c704c704c60c330c320c310c300c300c2f0c2e0c2e0c2d06cd06cd,0x2b00c3c0c3b0c3a0c390c380c370c360c350c350c3404cc04cb04ca04c904c9,0x5800570057005600550c430c420c410c410c400c3f0c3f0c3e0c3d0c3d02b1,0xc4b0c4a0c4a0c490c480c480c470c460c460c450c44005b005a005a00590059,0xc560c550c550c540c540c530c520c510c500c500c4f0c4e0c4e0c4d0c4c0c4c,0xc610c600c5f0c5e0c5e0c5d0c5d0c5d0c5c0c5c0c5b0c5a0c590c590c580c57,0xc6d0c6c0c6c0c6b0c6a0c690c690c680c670c660c660c650c640c640c630c62,0xc710c710c710c710c700c700c700c700c6f0c6e0c6e0bdc0bdc0bdc0c6d0c6d,0xc780c770c760c760c760c760c750c750c750c740c740c740c730c720c720c72,0xc7e0c7e0c7d0c7c0c7b001f0020002000200c7a00210c790c790c790c780c78,0xc890c880c880c870c860c860c850c850c840c830c820c820c810c810c800c7f,0x40c950c940c930c930c920c910c900c8f0c8e0c8d0c8c0c8b0c8b0c8a0c8a,0xc9e0c9e0c9d0c9d0c9c0c9b0c9a0c9a02640c990c980c980a0500010c970c96,0xca90ca80ca70ca70ca60ca60ca50ca40ca40ca30ca20ca20ca10ca10ca00c9f,0x1420cb10cb10cb00cb00caf0caf0cae0cae0cad0cad0cac0cac0cab0caa0ca9,0xcb80cb70cb70cb60cb60cb50cb50cb50cb40cb30cb30cb30cb20cb201420142,0xcbe0cbd0cbd0cbc0cbc0cbc0cbb0cbb0cbb0b950b950cba0cb90cb90cb90cb8,0xcc50cc50cc50cc40cc30cc30cc20cc20cc20cc10cc10cc00cc00cc00cbf0cbe,0xccf0ccf0cce0cce0ccd0ccc0ccb0ccb0ccb0cca0cca0cc90cc80cc70cc70cc6,0xcd80cd80cd70cd70cd60cd60cd50cd40cd30cd20cd20cd10cd10cd00cd00ccf,0x2140b710b720ce10ce00ce00cdf0cde0cdd0cdd0cdc0cdc0cdb0cda0cda0cd9,0x2080ce30209020a020c020c020d09b9020e020e09ba09bb0ce202120b6e0b6e,0x1fc0ce601fd0ce501fe0b6901ff02000202020202030ce40204020502070207,0x19c019d0ce7019e019e01a001a001a101a201a301f601a401a401a507f301fb,0x19301930193019401950195019601960196019801980198019a019a019b019b,0x190019001900190019001900190019001900191019101910191019101910193,0xcec0ceb0ceb0ceb0cea0cea0cea0ce90ce90ce90ce80ce80ce80ce80ce80190,0xcf60cf50cf40cf30cf20cf10cf10cf00cf00cf00cef0cef0cee0ced0cec0cec,0xb5b0b5b0b5a0b590b590b580b580b570b560b550b540b530b520b510b510cf6,0xb660b660b650b640b640b630b620b620b610b600b5f0b5e0b5e0b5d0b5c0b5c,0x9a809a509a609a709a701b901b901b901b909a709a609a609a509a409a40b67,0x5e309b509b409b309b209b209b109b009af09ae09ad09ad09ac09ab09aa09a9,0x5f105f005ef05ee05ed05ec05eb05ea05e905e905e805e805e705e605e505e4,0x3e003df03de03de03dd03dc03dc03db03db03db01ef01ef03da03da03d903d9,0x18f01900190019001900190019001910191019103e203e20193019303e103e1,0x18e018e018e018e018e018f018f018f018f018f018f018f018f018f018f018f,0x9830cf909840b490cf80b4a0b4a0b4b0b4b0b4c0b4c018c018c018c0cf7018e,0x419041704170cfd0cfd0cfc0cfb097d0cfa097e097e09800980098109820983,0xcff0cfe0974097409750975097606300977041e041d041d041c041c041a0419,0xd04097006400640063f01620b35042d042c042c042a0d030d020d010d000d00,0xd0f0d0e0d0d0d0d0d0c0d0b0d0b0d0a0d090d090d080d070d060d05096d096d,0xd180d180d170d170d160d160d150d150d140d140d130d130d120d110d110d10,0xd230d230d220d210d210d200d1f0d1e0d1e0d1e0d1d0d1d0d1c0d1b0d1a0d19,0xb0a0b0a0b0a0b0a0d2a0d2a0d290d290d280d280d270d260d260d260d250d24,0xd320d310d300d300d300d2f0d2f0d2f0d2e0d2e0d2e0d2d0d2d0d2d0d2c0d2b,0xd390d390d380d370d370d360d360d350d340d340d340d340d340d330d320d32,0x1210d420d410d410d400d3f0d3e0d3e0d3d0d3d0d3c0d3b0d3b0d3a0d3a0d3a,0x113011301140d470d460d450d440119011b011b011d011e011f012001200d43,0x1050105010601060108010801090d4c0d4b0d4a0d49010e010f0d4801100111,0xd580d570d560d550d540d540d530d520d520d510d500d4f0d4e0d4d0d4d0103,0xd650d650d640d630d620d620d610d600d5f0d5e0d5d0d5c0d5b0d5b0d5a0d59,0xd6f0d6e0d6d0d6c0d6c0d6b0d6b0d6b0d6a0d6a0d690d680d670d670d660d66,0xaba0aba0d750d750d750d740d730d730d720d720d720d720d710d710d710d70,0xd7b0d7a0d7a0d7a0d790d790d790d780d780d770d760d760d760d760aba0aba,0xd840d840d840d830d830d820d810d810d800d800d7f0d7f0d7e0d7e0d7d0d7c,0xd8e0d8e0d8d0d8d0d8c0d8b0d8a0d8a0d890d880d880d870d860d850d850d85,0xd9a0d990d980d980d970d960d950d940d940d930d930d920d910d910d900d8f,0xb000b000b200b20da102c20da00da00d9f0d9e0d9e0d9d0d9c0d9c0d9b0d9a]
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

def localPhase7 : Phase := ⟨146,73,992,32⟩
def refs7 : Array ℕ := #[0xda80da70da60da60da50da40da40da306ec06ec0da206ef06f006f006f106f2,0xc1f0c1f0c1e0c1d0c1c0c1b0c1b0c1a0c190c180c170c170dab0daa0da90da8,0xa7b0a7b0a7b0a7a0a7a00910c250c2500930c240c230c220c210c210c200c20,0x8b60dae0dae0c270c270c270dad0dad0dad0c290dac0a7d0a7d0a7c0a7c0a7c,0x6c406c406c406c406c408b708b708b708b708b708b708b708b708b708b708b7,0x4bc0db40db40db30db20db20db10db10db00db00daf06c606c606c606c506c5,0x2a202a202a102a102a00dbb0dba0db90db80db80db70db60db60db504bd04bd,0x4c0dc40dc30dc20dc10dc00dbf0dbe0dbd0dbd0dbc02a602a502a402a302a3,0xdcf0dce0dce0dcd0dcc0dcb0dca0dc90dc90dc80dc70dc70dc60dc50dc5004d,0xdda0dd90dd90dd80dd70dd70dd60dd50dd50dd40dd30dd20dd10dd10dd00dd0,0xde40de30de30de20de20de10de00de00ddf0ddf0dde0ddd0ddd0ddc0ddb0ddb,0xdee0dee0ded0dec0dec0deb0deb0deb0dea0de90de80de80de70de70de60de5,0xdfa0df90df90df80df70df70df70df60df50df40df40df30df20df10df00def,0xdfe0dfe0dfe0dfe0dfd0dfc0dfc0dfc0dfb0dfb0dfb0a2e0a2e0a2e0dfa0dfa,0xe030e030e020e020e020e020e010e010e010e000e000e000dff0dff0dff0dff,0xe0b0e0b0e0a0e090e080e080e070e070e070e060e050e040e040e040e030e03,0xe160e150e150e140e130e130e120e120e110e110e100e100e0f0e0e0e0d0e0c,0xe230e220e210e200e200e1f0e1e0e1d0e1c0e1b0e1a0e190e180e18084d0e17,0x83d0586058505850e2b0e2a0e290e290e280e270e260e260e250e250e240840,0xe350e340e330e330e320e320e310e300e300e2f0e2e0e2e0e2d0e2d0e2c083b,0xe3e0e3d0e3d0e3c0e3c0e3b0e3b0e3a0e3a0e390e390e380e380e370e360e35,0xe450e440e440e430e430e420e420e420e410e400e400e400e3f0e3f039c0e3e,0xe4c0e4b0e4b0e4a0e4a0e4a0e490e490e490e480e480e470e460e460e460e45,0xe530e530e530e520e510e510e500e4f0e4f0e4e0e4e0e4d0e4d0e4d0e4c0e4c,0xe5c0e5c0e5b0e5b0e5a0e590e580e580e580e570e570e570e560e550e550e54,0xe640e640e630e630e620e620e610e610e600e5f0e5f0e5e0e5e0e5d0e5d0e5c,0xe6e09c009c10e6d0e6c0e6c0e6b0e6a0e690e690e680e680e670e660e660e65,0x7ff0e7108010802080308030804080507da07da080608070e700e6f05f709bd,0x7f40e7407f50e7307f607f707f807f907fa07fa07fb0e7207fc07fd07fe07fe,0x19c019d0ce7019e019e01a001a001a101a201a301f601a401a401a507f30e75,0x3e403e403e403e503e603e603e703e703e703e903e903e903eb03eb03ec019b,0x5f505f505f505f505f505f505f505f505f505f405f405f405f405f405f403e4,0xcec0ceb0ceb0ceb0cea0cea0cea0ce90ce90ce90ce80ce80ce80ce80ce805f5,0xcf60cf50cf40cf30cf20cf10cf10cf00cf00cf00cef0cef0cee0ced0cec0cec,0xb5b0b5b0b5a0b590b590b580b580b570b560b550b540b530b520b510b510cf6,0x7d40b660b650b640b640b630b620b620b610b600b5f0b5e0b5e0b5d0b5c0b5c,0x7db07d707d807d907d907da07da07da07da07d907d807d807d707d607d607d5,0x5e305e205e105e005df05df05de05dd05dc05db05da05da05d905d805d707dc,0x3d705f005ef05ee05ed05ec05eb05ea05e905e905e805e805e705e605e505e4,0x18a018901880188018701860186018501850185018401840183018303d803d8,0x7af07af07af018f018f018f018f018e018e018e018d018d018c018c018b018b,0x989098909890989098907af07af07af07af07af07af07af07af07af07af07af,0xe790e7807a807a80e7707a907a907aa07aa098709870988098809880e760989,0x79a079b079b079d079d097b097c0e7f0e7e0e7d0e7d0e7c0e7c0e7b0e7a0e79,0x78b0635063406340633063306310e840e830e820e810e810e800e800799079a,0xe8d0e8c064106410e8b0e8b0e8a0e890e880e880e870e860e850789078a078a,0xe970e970e960e960e950e940e940e930e920e920e910e900e8f0e8e077d096c,0xea00ea00e9f0e9f0e9e0e9e0e9d0e9d0e9c0e9c0e9b0e9b0e9a0e990e990e98,0xeac0eab0eaa0ea90ea90ea80ea70ea60ea60ea60ea50ea50ea40ea30ea20ea1,0xeb30eb30eb309410eb20eb20eb10eb10eb00eb00eaf0eae0eae0eae0ead0ead,0xeb90eb90eb80eb80eb80eb70eb70eb70eb60eb60eb60eb50eb50eb50eb40eb4,0xebf0ebf0ebe0ebe0ebe0ebd0ebd0ebc0ebb0ebb0ebb0ebb0ebb0eba0eb90eb9,0xec80ec70ec60ec60ec50ec50ec40ec40ec30ec30ec20ec10ec10ec00ec00ec0,0xed40ed40ed30ed20ed10ed00ecf0ecf0ece0ece0ecd0ecc0ecb0eca0eca0ec9,0xee00ee00edf0edf0ede0ede0edd0edc0edb0eda0ed90ed90ed80ed70ed60ed5,0xeed0eec0eeb0eea0ee90ee90ee80ee70ee70ee60ee50ee40ee30ee20ee20ee1,0xefa0efa0ef90ef80ef70ef60ef50ef50ef40ef30ef20ef10ef00ef00eef0eee,0xf040f030f020f010f010f000f000f000eff0efe0efd0efd0efc0efc0efb0efb,0x8ee08ee0f0a0f0a0f0a0f090f080f080f070f070f070f070f060f060f060f05,0xf100f0f0f0f0f0f0f0e0f0e0f0e0f0d0f0d0f0c0f0b0f0b0f0b0f0b08ee08ee,0xf190f190f190f180f180f170f160f160f150f150f140f140f130f130f120f11,0xf230f230f220f220f210f200f1f0f1f0f1e0f1d0f1d0f1c0f1b0f1a0f1a0f1a,0xf2f0f2e0f2d0f2d0f2c0f2b0f2a0f290f290f280f280f270f260f260f250f24,0x6f206f20f370f370f3604e70f350f350f340f330f330f320f310f310f300f2f]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((896:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((768:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((832:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((768:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((800:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((768:ℝ)*(Real.pi/1024)) ((800:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((800:ℝ)*(Real.pi/1024)) ((832:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((864:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((832:ℝ)*(Real.pi/1024)) ((864:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((864:ℝ)*(Real.pi/1024)) ((896:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((960:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((960:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((928:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((896:ℝ)*(Real.pi/1024)) ((928:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((928:ℝ)*(Real.pi/1024)) ((960:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((960:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((992:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((960:ℝ)*(Real.pi/1024)) ((992:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((992:ℝ)*(Real.pi/1024)) ((1024:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
