import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
  | 0 => #[0x3f1800,0x401800,0xe000e401801,0x190018401802,0x230022401803,0x350034411804,0x3d003c411805,0x4b0049421806,0x520050421807,0x5a0057421808,0x5f005c431808,0x660062431809,0x6d006943180a,0x71006d44180a,0x79007444190b,0x83007d45190c,0x8a008345190d,0x8d008746190d,0x94008c46190e,0x9b009246190f,0x9e009547190f,0xa5009b471910,0xa8009d481910,0xae00a3481911,0xb800ab491912,0xbf00b0491913,0xc100b24a1913,0xc800b84a1914,0xca00ba4b1914,0xd100bf4b1915,0xd300c14c1915,0xda00c64c1916,0xdb00c84c1a16,0xe400ce4d1a17,0xed00d54e1a18,0xf600db4f1a19,0xfe00e1501a1a,0x10700e7511a1b,0x11000ed521a1c,0x11900f2531a1d,0x11a00f5531b1d,0x12300fa541b1e,0x12400fb551b1e,0x12b00ff551b1f,0x12d0100561b1f,0x12600fe551c1e,0x12400fd541c1e,0x11d00f9541c1d,0x11c00f8531c1d,0x11500f3531c1c,0x11300f2521c1c,0x10c00ee521c1b,0x10300e8511c1a,0xfa00e1501c19,0xf800e04f1c19,0xf100db4f1c18,0xe800d44e1c17,0xe100cf4e1c16,0xdf00cd4d1c16,0xd800c84d1c15,0xd600c64c1c15,0xcf00c04c1c14,0xce00c04b1d14,0xc700ba4b1d13]
  | 1 => #[0xbe00b24a1d12,0xb400aa491d11,0xab00a2481d10,0xa4009c481d0f,0xa10099471d0f,0x9a0093471d0e,0x93008d471d0d,0x90008a461d0d,0x890084461d0c,0x860081451d0c,0x7e007a451d0b,0x770074451d0a,0x740070441d0a,0x6c0069441d09,0x61005e431d08,0x590058431d07,0x4d004b421d06,0x450044421d05,0x360036411d04,0x2e002e411d03,0x270027411d02,0x1a0019401d02,0xe000e401d01,0x401d00,0x3f1d00,0x3f1d01,0x3e1d02,0x3e1d03,0x3e1d04,0x1600153e1d05,0x700053d1d05,0x11000f3d1d06,0x2700253d1d07,0x3500333d1d08,0x42003f3d1d09,0x4300403d1e09,0x4e004b3d1e0a,0x5800543d1e0b,0x62005e3d1e0c,0x6c00673d1e0d,0x75006f3d1e0e,0x7e00773d1e0f,0x87007f3d1e10,0x9000873d1e11,0x95008c3e1e11,0x9d00933e1e12,0xa6009a3e1e13,0xae00a13e1e14,0xb200a53f1e14,0xba00ac3f1e15,0xc200b23f1e16,0xce00bc401e17,0xd800c4411e18,0xe000cb411e19,0xe200cc421e19,0xea00d2421e1a,0xec00d4431e1a,0xf400da431e1b,0xf500dc441e1b,0xfd00e1441e1c,0xff00e3451e1c,0x10700e8451e1d,0x10900ea461e1d,0x10a00eb471e1d]
  | 2 => #[0x11200f0471e1e,0x11400f2481e1e,0x11d00f8491e1f,0x11f00f94a1e1f,0x12100fb4b1e1f,0x12200fc4c1e1f,0x12400fe4d1e1f,0x12500ff4e1e1f,0x11e00fa4e1e1e,0x11f00fc4f1e1e,0x11800f74f1e1d,0x11100f24f1e1c,0x10900ed4f1e1b,0x10200e84f1e1a,0xfb00e34f1e19,0xf400de4f1e18,0xeb00d74e1e17,0xe300d24e1e16,0xe200d04e1d16,0xdb00cb4e1d15,0xd900c94d1d15,0xd200c44d1d14,0xcc00be4d1d13,0xc900bc4c1d13,0xc200b74c1d12,0xb900af4b1d11,0xb200a94b1d10,0xb000a74a1d10,0xa900a14a1d0f,0xa2009b4a1d0e,0xa00099491d0e,0x990093491d0d,0x8f008a481d0c,0x880084481d0b,0x850081471d0b,0x7e007b471d0a,0x740071461d09,0x690067451d08,0x630061451d07,0x570056441d06,0x510050441d05,0x4b004a431d05,0x440044431d04,0x370036421d03,0x200020411d01,0x3e1d00,0x3e1d01,0x3d1d02,0x3c1d03,0x3c1d04,0x700053b1d05,0x11000c3a1d06,0xa00073a1c06,0x12000d391c07,0x190012391c08,0x1f0016381c09,0x24001a371c0a,0x28001e361c0b,0x2d0021361c0c,0x310024351c0d,0x34002f351c0e,0x3b0035341c0f,0x4c0044341c10,0x52004a331c11]
  | 3 => #[0x600057331c12,0x66005c321c13,0x730067321c14,0x7f0071321c15,0x850076311c16,0x900080311c17,0x980087311b18,0xa3008f311b19,0xad0098311b1a,0xb700a0311b1b,0xc100a7311b1c,0xc400ab321b1c,0xce00b2321b1d,0xd100b5331b1d,0xda00bc331b1e,0xde00bf341b1e,0xe700c5341b1f,0xea00c8351b1f,0xe800c5351a1f,0xeb00c8361a1f,0xee00ca371a1f,0xf100cd381a1f,0xf400d0391a1f,0xf600d23a1a1f,0xf100cf3b1a1e,0xf400d23c1a1e,0xf200cf3c191e,0xed00cc3d191d,0xf000cf3e191d,0xeb00cc3f191c,0xe600c940191b,0xde00c440191a,0xe000c641191a,0xd900c0411919,0xdb00c2421919,0xd300bd421918,0xcc00b7421917,0xca00b5421817,0xcc00b7431817,0xc500b2431816,0xbe00ac431815,0xb600a7431814,0xb900a9441814,0xb100a3441813,0xaa009d441812,0xa30098441811,0x9c0092441810,0x95008c44180f,0x8d008544180e,0x85007e44170d,0x7e007844170c,0x77007244170b,0x6c006843170a,0x650062431709,0x5e005b431708,0x570055431707,0x4b0049421706,0x440042421705,0x3d003c421704,0x2d002d411703,0x2d002d411603,0x260026411602,0xd000d401601,0x401600]
  | 4 => #[0x3f1600,0x3e1601,0x3e1602,0x3d1602,0x3d1603,0x3c1604,0x3b1605,0x3b1606,0x3a1506,0x3a1507,0x391508,0x381509,0x38150a,0x37150a,0x37150b,0x36150c,0x35150d,0x34150e,0x2a002234150f,0xc000633140f,0x2e0025331410,0x1c0014321410,0x36002c321411,0x3d0032311412,0x4d0041311413,0x440038301413,0x540046301414,0x4b003e2f1414,0x5a004b2f1415,0x6100502e1416,0x6b00582e1317,0x6400522d1317,0x71005c2d1318,0x6a00562c1318,0x7700612c1319,0x7d00652b131a,0x84006a2a131b,0x8f00732a131c,0x8c006f2a121c,0x87006a29121c,0x92007329121d,0x98007728121e,0xa3007f28121f,0x9f007a28111f,0xa0007929101f,0x95007129101e,0x9a00752a101e,0x9e00792b101e,0x9400722b101d,0x9900762c101d,0x9500712c0f1d,0x9900752d0f1d,0x8f006e2d0f1c,0x9400722e0f1c,0x8a006b2e0f1b,0x8f00702f0f1b,0x8500682f0f1a,0x8a006d300f1a,0x85006a310f19,0x820066310e19,0x7d0063320e18,0x830068330e18,0x790061330e17,0x75005e340e16]
  | 5 => #[0x71005c350e15,0x6d005a360e14,0x660054370d13,0x5c004c370d12,0x630053380d12,0x59004b380d11,0x560049390d10,0x4c0040390d0f,0x5400483a0d0f,0x4a003f3a0d0e,0x48003f3b0d0d,0x3a00323b0c0c,0x45003c3c0c0c,0x3a00333c0c0b,0x2e00283c0c0a,0x3a00343d0c0a,0x2f002a3d0c09,0x22001e3d0c08,0x2600223e0c07,0x1600143e0c06,0x3e0c05,0x3e0b04,0xf000e3f0b04,0x3f0b03,0x3f0b02,0x3f0b01,0x3f0b00,0x3f0a01,0x3f0a02,0x3f0a03,0xe000c3f0a04,0x1d001b3f0a05,0x2800253f0a06,0x22001f3e0a07,0x2e00293e0a08,0x3600303e0909,0x3f00383e090a,0x34002d3d090a,0x3e00353d090b,0x3e00343c090c,0x47003b3c090d,0x5000433c090e,0x5100423b090f,0x4e003e3b080f,0x5700443b0810,0x4f003d3a0810,0x5800433a0811,0x50003c390811,0x590043390812,0x5b0043380813,0x640049380814,0x5d0043370814,0x610042370715,0x630042360716,0x660042350717,0x5f003d340717,0x690043340718,0x62003e330718,0x6b0043330719,0x6e004432071a,0x67003a32061a,0x60003531061a,0x69003b31061b,0x63003630061b]
  | 6 => #[0x6c003b30061c,0x6600372f061c,0x6a00372e061d,0x5700282d051d,0x5b00282c051e,0x5300242b051e,0x5e00292b051f,0x4500172a041f,0x3b001229041f,0x28031f,0x28031e,0x28021d,0x29021d,0x29021c,0x2a021c,0x2a021b,0x2b011b,0x2b011a,0x2b0119,0x2c0119,0x2c0118,0x2d0118,0x2d0117,0x2e0016,0x2e0015,0x2f0015,0x2f0014,0x300014,0x300013,0x310012,0x320011,0x320010,0x33000f,0x34000e,0x35000d,0x35000c,0x36000c,0x36000b,0x37000a,0x380009,0x390008,0x390007,0x3a0006,0x3b0005,0x3c0004,0x3c0003,0x3d0002,0x3e0001,0x3e0000,0x3f0000,0x400000,0x400001,0x200020410002,0x200020410003,0x2d002d420004,0x2d002d420005,0x370037430006,0x370037430007,0x370037430008,0x400040440009,0x4f004044010a,0x52004044010b,0x5a004845010c,0x5c004845010d]
  | 7 => #[0x5f004845010e,0x62004845010f,0x640048450110,0x700048450210,0x730048450211,0x770048450212,0x7a0048450213,0x7e0048450214,0x810048450215,0x8b0048450315,0x8f0048450316,0x900040440317,0x940040440318,0x980040440319,0x960037430319,0x9a003743031a,0xa5004142041b,0xaa004142041c,0xa7004141041c,0xac004141041d,0xaa004140041d,0xaf004f3f051d,0xb400503f051e,0xb0004f3e051e,0xad004f3d051e,0xb2004f3d051f,0xaf004e3c051f,0xb7005c3c061f,0xb3005b3b061f,0xb0005a3a061f,0xac005939061f,0xaf006338071f,0xac006137071f,0xa5005f37071e,0xa1005d36071e,0x9d005b35071e,0x96005935071d,0x98005f34081d,0x90005c34081c,0x83005533081b,0x7b005033081a,0x80005833091a,0x770053330919,0x6e004d330918,0x640046330917,0x5a003f330916,0x5f0045330a16,0x54003d330a15,0x470033330a14,0x430031340a13,0x350025340a12,0x210014340a11,0x340a10,0x1c0010350a10,0x350b0f,0x350b0e,0x360b0d,0x370b0c,0x370b0b,0x380b0a,0x380b09,0x380c09,0x390c08,0x390c07]
  | 8 => #[0x3a0c07,0x3a0c06,0x3b0c05,0x3c0c04,0x3c0c03,0x3d0c03,0x3d0c02,0x3e0c01,0x3e0d01,0x3f0d00,0x400d00,0x200020410d01,0x250024410d02,0x2f002f420d02,0x340033420d03,0x3a0038420d04,0x41003f430d04,0x460044430d05,0x52004f440e06,0x5c0059450e07,0x62005e450e08,0x660062460e08,0x6c0066460e09,0x75006f470e0a,0x7f0076480e0b,0x84007b480e0c,0x8d0082490e0d,0x8e0083490f0d,0x97008a4a0f0e,0x9d008e4a0f0f,0x9f00914b0f0f,0xa500954b0f10,0xab00984b0f11,0xad009b4c0f11,0xb3009e4c0f12,0xbb00a44d0f13,0xc100a74d0f14,0xc500ac4e1014,0xcb00af4e1015,0xd300b44f1016,0xd900b74f1017,0xdf00b94f1018,0xe100bb501018,0xe700bd501019,0xef00c450111a,0xf600c750111b,0xfe00ca51111c,0x10400cc51111d,0x10200cb50111d,0x10400d050121d,0x10b00d250121e,0x11100d450121f,0x11000d34f121f,0x10e00d24e121f,0x11000d74e131f,0x10f00d64d131f,0x10d00d54c131f,0x10b00d44b131f,0x10500d24b131e,0x10300d04a131e,0x10500d54a141e,0x10300d449141e,0xfc00d049141d,0xfb00cf48141d]
  | 9 => #[0xf900ce47141d,0xf200ca47141c,0xf000c946141c,0xe900c546141b,0xe700c345141b,0xe000bf45141a,0xe000c044151a,0xd800bc441519,0xd600ba431519,0xcf00b5431518,0xcd00b3421518,0xc600ae421517,0xbe00a9421516,0xbc00a7411516,0xb500a2411515,0xab009a401514,0xac009c401614,0xa50096401613,0x99008c3f1612,0x9100853f1611,0x89007f3f1610,0x7c00733e160f,0x73006c3e160e,0x6b00643e160d,0x62005c3e160c,0x5900543e160b,0x51004d3e170a,0x4700443e1709,0x3c003a3e1708,0x31002f3e1707,0x2300223e1706,0x10000f3e1705,0x3e1704,0x3e1703,0x3e1702,0x3f1701,0x3f1700,0x3f1900,0x401900,0xe000e401901,0x190019401902,0x230023401a03,0x360035411a04,0x3e003d411a05,0x4c004a421a06,0x530051421a07,0x5b0058421a08,0x60005d431a08,0x670064431a09,0x6e006a431a0a,0x72006e441a0a,0x790075441a0b,0x84007e451a0c,0x8b0084451a0d,0x8e0087461a0d,0x95008d461a0e,0x9c0093461a0f,0x9f0096471a0f,0xa7009d471b10,0xa900a0481b10,0xb000a5481b11,0xba00ae491b12,0xc100b3491b13,0xc300b54a1b13]
  | 10 => #[0xca00bb4a1b14,0xcc00bd4b1b14,0xd300c24b1b15,0xd500c44c1b15,0xdc00c94c1b16,0xe500d04d1b17,0xee00d74e1b18,0xf700de4f1b19,0x10000e4501b1a,0x10900ea511b1b,0x12d0102551c1f,0x12f0103561c1f,0x12f0105551d1f,0x1270101551d1e,0x1260100541d1e,0x11f00fb541d1d,0x11d00fa531d1d,0x11600f6531d1c,0x11400f4521d1c,0x10d00f0521d1b,0x10400ea511d1a,0xfb00e3501d19,0xfa00e24f1d19,0xf200dd4f1d18,0xe900d64e1d17,0xe000cf4d1d16,0xd700c74c1d15,0xd000c24c1d14,0x780074451e0a,0x740071441e0a,0x6d006a441e09,0x61005f431e08,0x5a0058431e07,0x4d004c421e06,0x450044421e05,0x370036411e04,0x2f002e411e03,0x270027411e02,0x1a0019401e02,0xe000e401e01,0x401e00,0x3f1e00,0x3f1e01,0x3e1e02,0x3e1e03,0x200013e1e04,0x1700163e1e05,0xd000a3d1e05,0x1600113d1e06,0x2800263d1e07,0x3600343d1e08,0x12200fb4d1d1f,0x12400fc4e1d1f,0x11c00f84e1d1e,0x11e00f94f1d1e,0x11700f54f1d1d,0x10f00f04f1d1c,0x10800eb4f1d1b,0x10100e64f1d1a,0x980092491c0d,0x8f0089481c0c,0x880083481c0b,0x850080471c0b,0x7e007a471c0a]
  | 11 => #[0x740071461c09,0x690066451c08,0x620060451c07,0x570056441c06,0x50004f441c05,0x4b004a431c05,0x440044431c04,0x370036421c03,0x270026411c02,0x200020411c01,0x401c00,0x3f1c00,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x100013b1c05,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x180012381b09,0x1e0015371b0a,0x220019361b0b,0x27001c361b0c,0x2b001f351b0d,0x32002c351b0e,0x390033341b0f,0x4a0043341b10,0x510048331b11,0x5f0055331b12,0x65005a321b13,0x710065321b14,0x7b006d321a15,0x810072311a16,0x8c007c311a17,0x970085311a18,0xa1008d311a19,0xab0095311a1a,0xb5009d311a1b,0xbf00a5311a1c,0xc200a8321a1c,0xca00ac32191d,0xcd00b033191d,0xd600b633191e,0xd900b934191e,0xe200bf34191f,0xe500c235191f,0xe900c536191f,0xec00c737191f,0xef00ca38191f,0xec00c738181f,0xef00c939181f,0xf200cc3a181f,0xed00c93b181e,0xf000cc3c181e,0xeb00c93d181d,0xee00cc3e181d,0xe700c63f171c,0xe300c440171b,0xdb00bf40171a,0xdd00c141171a,0xd600bc411719]
  | 12 => #[0xd800be421719,0xd000b8421718,0xc900b3421717,0xcb00b5431717,0xc200ae431616,0xbb00a8431615,0xb400a3431614,0xb600a5441614,0xaf00a0441613,0xa8009a441612,0xa10095441611,0x9a008f441610,0x93008944160f,0x8c008344160e,0x84007c44150d,0x7d007644150c,0x76007044150b,0x6b006643150a,0x640060431509,0x5d005a431508,0x560054431507,0x4a0048421506,0x430042421505,0x3c003b421404,0x2d002c411403,0x260025411402,0xd000d401401,0x401400,0x3f1400,0x3e1401,0x3e1402,0x3d1402,0x3d1403,0x3c1304,0x3b1305,0x3b1306,0x3a1306,0x3a1307,0x391308,0x381309,0x38130a,0x37130a,0x37130b,0x36130c,0x35120d,0x34120e,0x1d001634120f,0x33120f,0x26001d331210,0xc0005321210,0x2e0024321211,0x36002a311212,0x47003a311213,0x3d0030301213,0x4d003f301214,0x4400362f1214,0x5000402f1115,0x5700452e1116,0x6400502e1117,0x5d004a2d1117,0x6a00552d1118,0x63004e2c1118,0x7000592c1119,0x76005d2b111a]
  | 13 => #[0x7300592b101a,0x79005d2a101b,0x8400662a101c,0x7f006129101c,0x8a006929101d,0x8c0068280f1e,0x97006f280f1f,0x92006a280e1f,0x97006e290e1f,0x880061290d1e,0x8d00652a0d1e,0x9200692b0d1e,0x8700622b0d1d,0x8c00662c0d1d,0x91006a2d0d1d,0x8700642d0d1c,0x8800622e0c1c,0x7e005b2e0c1b,0x8300602f0c1b,0x7900592f0c1a,0x7e005e300c1a,0x7a005c310c19,0x760059320c18,0x7b005e330c18,0x6e0052330b17,0x6a0050340b16,0x66004f350b15,0x63004d360b14,0x60004c370b13,0x520040370a12,0x5a0047380a12,0x50003f380a11,0x4e003e390a10,0x430035390a0f,0x4c003e3a0a0f,0x4100353a0a0e,0x4100363b0a0d,0x35002c3b0a0c,0x4000373c0a0c,0x33002a3c090b,0x26001f3c090a,0x2900233d0909,0x1a00153d0908,0x20001c3e0907,0xf000c3e0906,0x3e0905,0x3e0804,0x900073f0804,0x3f0803,0x3f0802,0x3f0801,0x3f0800,0x3f0701,0x3f0702,0x3f0703,0x500033f0704,0x1900163f0705,0x2400203f0706,0x1b00173e0707,0x2800223e0708,0x2f00273e0609,0x38002e3e060a,0x2b00223d060a,0x36002a3d060b]
  | 14 => #[0x3300273c060c,0x3d002e3c060d,0x4600353c060e,0x4600333b060f,0x41002c3b050f,0x4a00313b0510,0x40002a3a0510,0x4900303a0511,0x400028390511,0x4a002e390512,0x4a002d380513,0x530032380514,0x4b002c370514,0x4b0027370415,0x4c0026360416,0x4d0025350417,0x44001f340417,0x4e0024340418,0x46001f330418,0x500024330419,0x410017330319,0x42001632031a,0x37001131031a,0x43001631031b,0x39001130031b,0x44001630031c,0x3a00112f031c,0x3c00112e031d,0x2d021d,0x2c021e,0x2b021e,0x2b021f,0x2a011f,0x29011f,0x28001f,0x28001e,0x28001d,0x29001d,0x29001c,0x2a001c,0x2a001b,0x2b001b,0x2b001a,0x2b0019,0x2c0019,0x2c0018,0x2d0018,0x2d0017,0x37010a,0x380109,0x390108,0x390107,0x3a0106,0x3b0105,0x3c0104,0x3c0203,0x3d0202,0x3e0201,0x3e0200,0x3f0200,0x400200,0x90008400201,0x220021410302,0x260023410303]
  | 15 => #[0x34002e420304,0x38002f420305,0x430037430306,0x470037430307,0x4b0037430308,0x550040440309,0x5c004144040a,0x60004144040b,0x69004845040c,0x6e004845040d,0x72004845040e,0x77004845040f,0x7b0048450410,0x7f0050450510,0x840050450511,0x890050450512,0x8e0050450513,0x930050450514,0x970050450515,0x9c005e450615,0xa1005e450616,0xa4005e440617,0xa9005e440618,0xae005e440619,0xab005e430619,0xb6006b43071a,0xb9006a42071b,0xbe006b42071c,0xbc006a41071c,0xc2006b41071d,0xc0006a40071d,0xc200753f081d,0xc700753f081e,0xc400743e081e,0xc100733d081e,0xc700743d081f,0xc400733c081f,0xc9007d3c091f,0xc6007c3b091f,0xc2007a3a091f,0xbf007839091f,0xc0007f380a1f,0xbd007d370a1f,0xb6007b370a1e,0xb20078360a1e,0xae0076350a1e,0xa70072350a1d,0xa70077340b1d,0x9f0072340b1c,0x92006a330b1b,0x8a0065330b1a,0x8e006b330c1a,0x850065330c19,0x720057330c17,0x670050330c16,0x5d0047330c15,0x60004c330d15,0x550042330d14,0x500040340d13,0x430035340d12,0x330027340d11,0x1d0013340d10,0x2f0023350d10,0x16000d350d0f]
  | 16 => #[0x350d0e,0x350e0e,0x360e0d,0x370e0c,0x370e0b,0x380e0a,0x380e09,0x390e08,0x390e07,0x3a0e07,0x3a0f06,0x3b0f05,0x3c0f04,0x3c0f03,0x3d0f03,0x3d0f02,0x3e0f01,0x3f0f00,0x400f00,0x401000,0x200020411001,0x250025411002,0x2f002f421002,0x350034421003,0x3b003a421004,0x420040431004,0x470046431005,0x530050441006,0x5e005a451007,0x63005f451008,0x680064461108,0x6e0069461109,0x78007247110a,0x81007a48110b,0x87007f48110c,0x90008749110d,0x99008e4a110e,0x9f00924a110f,0xa200954b110f,0xa9009b4b1210,0xaf009f4b1211,0xb100a24c1211,0xb700a64c1212,0xc000ac4d1213,0xc600b04d1214,0xc800b24e1214,0xce00b54e1215,0xd600bb4f1216,0xdd00be4f1217,0xde00c14f1317,0xe500c54f1318,0xe700c6501318,0xed00ca501319,0xf300cd50131a,0xfa00d050131b,0x10200d351131c,0x10400d851141c,0x10a00da51141d,0x10900d950141d,0x10f00dc50141e,0x11600de50141f,0x11400dd4f141f,0x11600e24f151f,0x11500e14e151f]
  | 17 => #[0x11300e04d151f,0x11200df4c151f,0x11000dd4b151f,0x11200e14b161f,0x10b00de4b161e,0x10900dd4a161e,0x10800db49161e,0x10000d849161d,0xff00d648161d,0xfd00d547161d,0xf600d147161c,0xf400cf46161c,0xed00cb46161b,0xec00cd45171b,0xe500c845171a,0xe300c644171a,0xdc00c1441719,0xda00bf431719,0xd200ba431718,0xc100ae421716,0xbf00ab411716,0xb700a6411715,0xad009e401714,0xaf009f401814,0xa70099401813,0x9b008f3f1812,0x9300883f1811,0x8b00813f1810,0x7e00763e180f,0x75006e3e180e,0x6d00663e180d,0x64005f3e180c,0x5b00563e180b,0x52004e3e180a,0x4800453e1909,0x3e003b3e1908,0x3200303e1907,0x2500233e1906,0x1200113e1905,0x3e1904,0x3e1903,0x3e1902,0x3f1901,0x3f1b00,0x401b00,0xe000e401b01,0x190019401b02,0x240023401b03,0x360035411b04,0x3e003d411b05,0x4c004b421b06,0x540052421b07,0x5b0059421b08,0x60005d431b08,0x670064431b09,0x6f006b431b0a,0x73006f441b0a,0x7a0075441b0b,0x84007f451b0c,0x850080451c0c,0x8c0086451c0d,0x8f0089461c0d,0x96008f461c0e,0x9e0096461c0f]
  | 18 => #[0xa00098471c0f,0xa7009e471c10,0xaa00a1481c10,0xb100a7481c11,0xbb00af491c12,0xc200b4491c13,0xc400b74a1c13,0xcb00bc4a1c14,0xcd00be4b1c14,0xd400c44b1c15,0xdd00cb4c1c16,0xe600d24d1c17,0xef00d94e1c18,0x10100e6501c1a,0x10a00ec511c1b,0x10b00ee511d1b,0x1300106561d1f,0x10e00f2521e1b,0x10600ec511e1a,0xfd00e5501e19,0xe200d04d1e16,0xda00cb4d1e15,0xd800c94c1e15,0xd100c34c1e14,0xcf00c14b1e14,0xc800bb4b1e13,0xbf00b34a1e12,0xb500ab491e11,0xac00a3481e10,0xa5009d481e0f,0xa2009a471e0f,0x9b0094471e0e,0x94008e471e0d,0x91008b461e0d,0x890084461e0c,0x860081451e0c,0x7f007b451e0b,0xe000cb421d19,0xe800d0421d1a,0xea00d2431d1a,0xf200d8431d1b,0xf400da441d1b,0xfc00df441d1c,0xfe00e1451d1c,0x10500e6451d1d,0x10700e7461d1d,0x10900e9471d1d,0x11100ee471d1e,0x11200ef481d1e,0x11c00f5491d1f,0x11d00f74a1d1f,0x11f00f84b1d1f,0x12100fa4c1d1f,0x10e00ee4f1c1c,0x10700e94f1c1b,0xff00e44f1c1a,0xda00ca4e1c15,0xd200c24d1c14,0xcb00bd4d1c13,0xc800bb4c1c13,0xc200b64c1c12,0xb800ae4b1c11,0xb200a84b1c10,0xaf00a64a1c10]
  | 19 => #[0xa800a04a1c0f,0xa1009a4a1b0e,0x9e0097491b0e,0x980091491b0d,0x8e0088481b0c,0x870083481b0b,0x84007f471b0b,0x7e007a471b0a,0x730070461b09,0x690066451b08,0x620060451b07,0x570055441b06,0x50004f441b05,0x4b004a431b05,0x440043431b04,0x370036421b03,0x270026411b02,0x200020411b01,0x3e1b00,0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3b1a05,0x3a1a06,0x50003391a07,0xc0008391a08,0x12000c381a09,0x170010371a0a,0x1c0014361a0b,0x200017361a0c,0x24001a351a0d,0x30002a351a0e,0x2e002835190e,0x35002e34190f,0x46003e341910,0x4d0044331911,0x5b0051331912,0x610056321913,0x6d0061321914,0x79006b321915,0x7f0070311916,0x8a0079311917,0x950082311918,0x9d0088311819,0xa7009031181a,0xb1009831181b,0xba009f31181c,0xbe00a332181c,0xc700aa32181d,0xcb00ad33181d,0xd400b333181e,0xd200b033171e,0xd500b334171e,0xde00b934171f,0xe100bc35171f,0xe400be36171f,0xe700c137171f,0xea00c438171f,0xeb00c339161f,0xee00c53a161f,0xe900c33b161e,0xec00c53c161e,0xe700c33d161d]
  | 20 => #[0xea00c53e161d,0xe300c03f151c,0xdf00be40151b,0xd700b940151a,0xd900bb41151a,0xd200b6411519,0xd400b8421519,0xc400ac421417,0xc600ae431417,0xbf00a9431416,0xb800a4431415,0xb1009f431414,0xb300a1441414,0xac009c441413,0xa50097441412,0x9e0091441411,0x98008c441410,0x96008a441310,0x90008544130f,0x89007f44130e,0x82007a44130d,0x7b007444130c,0x74006e44130b,0x6a006543130a,0x63005f431309,0x5c0059431308,0x550053431307,0x550052431207,0x490047421206,0x420040421205,0x3b003a421204,0x2c002c411203,0x260025411202,0xd000d401201,0x401200,0x3f1200,0x3e1101,0x3e1102,0x3d1102,0x3d1103,0x3c1104,0x3b1105,0x3b1106,0x3a1106,0x3a1107,0x391108,0x381009,0x38100a,0x37100a,0x37100b,0x36100c,0x35100d,0x34100e,0xf000834100f,0x33100f,0x1b0012331010,0x320f10,0x1e0014320f11,0x27001b310f12,0x3c002e310f13,0x2f0022300f13,0x420032300f14,0x3700282f0f14,0x4800372f0f15]
  | 21 => #[0x4f003c2e0f16,0x5800432e0e17,0x50003b2d0e17,0x5e00472d0e18,0x5700402c0e18,0x64004b2c0e19,0x6a004f2b0e1a,0x7000522a0e1b,0x6b004d2a0d1b,0x7700562a0d1c,0x710050290d1c,0x7d0059290d1d,0x82005c280d1e,0x7d0056280c1e,0x88005d280c1f,0x820056280b1f,0x87005a290b1f,0x7d0053290b1e,0x8200582a0b1e,0x7c00502a0a1e,0x8100542b0a1e,0x77004e2b0a1d,0x7d00522c0a1d,0x8200572d0a1d,0x7800502d0a1c,0x7d00552e0a1c,0x73004e2e0a1b,0x73004c2f091b,0x6900452f091a,0x6f004a30091a,0x6b0049310919,0x680047320918,0x5e003f330817,0x5b003e340816,0x59003d350815,0x56003d360814,0x54003c370813,0x44002e370712,0x4d0036380712,0x42002f380711,0x41002f390710,0x36002639070f,0x4100303a070f,0x3600283a070e,0x3600293b070d,0x2a001f3b070c,0x37002c3c070c,0x28001d3c060b,0x1800103c060a,0x1f00183d0609,0xa00053d0608,0x1800133e0607,0x3e0606,0x3e0605,0x3e0504,0x3f0504,0x3f0503,0x3f0502,0x3f0501,0x3f0500,0x3f0401,0x3f0402,0x3f0403,0x3f0404]
  | 22 => #[0x11000d3f0405,0x1d00183f0406,0xe00083e0407,0x3e0307,0x18000f3e0308,0x2300173e0309,0x2c001d3e030a,0x1a000f3d030a,0x2600173d030b,0x2000103c030c,0x2b00183c030d,0x35001d3c030e,0x32001a3b030f,0x25000d3b020f,0x2f00123b0210,0x1f00093a0210,0x2b000f3a0211,0x190006390211,0x27000c390212,0x23000a380213,0x2f000e380214,0x200007370214,0x370115,0x360116,0x350117,0x340117,0x340118,0x330118,0x330119,0x330019,0x32001a,0x31001a,0x31001b,0x30001b,0x30001c,0x2f001c,0x2e001d,0x2d001d,0x2c001e,0x2b001e,0x2b001f,0x2a001f,0x29001f,0x2e0216,0x2e0215,0x2f0215,0x2f0214,0x300214,0x300213,0x310212,0x320311,0x320310,0x33030f,0x34030e,0x35030d,0x35030c,0x36030c,0x36030b,0x37030a,0x37040a,0x380409,0x390408,0x390407,0x3a0406]
  | 23 => #[0x3b0405,0x3c0404,0x3c0503,0x3d0502,0x3e0501,0x3e0500,0x400500,0xa000a400501,0x230022410602,0x280027410603,0x360034420604,0x3b0038420605,0x470041430606,0x4c0045430607,0x510048430608,0x5c0052440709,0x62005544070a,0x67005844070b,0x70005e45070c,0x75006045070d,0x7b006245070e,0x80006445070f,0x850065450710,0x88006c450810,0x8d006e450811,0x930070450812,0x980071450813,0x9e0073450814,0xa30074450815,0xa6007c450915,0xac007e450916,0xaf007e440917,0xb5007f440918,0xbb0080440919,0xb9007f430919,0xc20089430a1a,0xc60089420a1b,0xcc008a420a1c,0xca0089410a1c,0xd0008b410a1d,0xce008a400a1d,0xcf00913f0b1d,0xd500923f0b1e,0xd200913e0b1e,0xcf008f3d0b1e,0xd500913d0b1f,0xd2008f3c0b1f,0xd600973c0c1f,0xd300953b0c1f,0xd000933a0c1f,0xcd0091390c1f,0xc9008f380c1f,0xca0093370d1f,0xc20090370d1e,0xbf008d360d1e,0xbb008a350d1e,0xb30086350d1d,0xaf0083340d1d,0xb30089340e1d,0xab0084340e1c,0x9e007b330e1b,0x950075330e1a,0x8c006f330e19,0x86006c330f18]
  | 24 => #[0x7c0065330f17,0x72005d330f16,0x670054330f15,0x5c004b330f14,0x570048340f13,0x4d0040341012,0x3f0033341011,0x2d0023341010,0x3a0030351010,0x27001e35100f,0x35100e,0x36100d,0x37100c,0x37110b,0x38110a,0x381109,0x391107,0x3c1203,0x3d1203,0x3d1202,0x3e1201,0x200020411201,0x30002f421202,0x350034421203,0x420041431304,0x480047431305,0x540052441306,0x5f005c451307,0x650062451308,0x690066461308,0x6f006b461309,0x79007447130a,0x83007c48130b,0x89008148130c,0x92008949130d,0x93008a49140d,0x9c00924a140e,0xa200974a140f,0xa500994b140f,0xab009e4b1410,0xb100a34b1411,0xb300a54c1411,0xba00aa4c1412,0xc200b04d1413,0xc900b44d1414,0xcb00b64e1414,0xd100bb4e1415,0xd200bd4e1515,0xdb00c34f1516,0xe100c74f1517,0xe800cb4f1518,0xea00cc501518,0xf000d0501519,0xf700d450151a,0xfd00d750151b,0xff00da50161b,0x10800df51161c,0x10e00e251161d,0x10d00e150161d,0x11300e450161e,0x11a00e750161f,0x11b00ea4f171f,0x11900e94e171f,0x11700e84d171f]
  | 25 => #[0x11600e64c171f,0x11400e54b171f,0x11600e94b181f,0x10f00e54b181e,0x10d00e44a181e,0x10b00e249181e,0x10400de49181d,0x10200dd48181d,0x10100db47181d,0xf900d747181c,0xf700d646181c,0xf000d146181b,0xee00cf45181b,0xe700ca45181a,0xe600cb44191a,0xdf00c6441919,0xdd00c4431919,0xd500bf431918,0xc400b2421916,0xc200af411916,0xba00aa411915,0xb000a1401914,0xa8009b401913,0x9c00903f1912,0x94008a3f1911,0x8d00843f1a10,0x8000783e1a0f,0x7700703e1a0e,0x6f00693e1a0d,0x6600613e1a0c,0x5d00583e1a0b,0x53004f3e1a0a,0x4900463e1a09,0x3f003c3e1a08,0x3300313e1a07,0x2600243e1a06,0x1300123e1a05,0x3e1a04,0x3e1b04,0x3e1b03,0x3e1b02,0x3f1b01,0x240024401d03,0x3f003e411d05,0x550053421d07,0x5c005a421d08,0x680065431d09,0x70006c431d0a,0x7b0077441d0b,0x8d0087451d0d,0x970090461d0e,0x9e0096461d0f,0xa8009f471d10,0xb200a8481d11,0xbb00b0491d12,0xc300b6491d13,0xc500b84a1d13,0xcc00be4a1d14,0xd600c74b1e15,0xdf00ce4c1e16,0xe900d64d1e17,0xf200dd4e1e18,0x10400ea501e1a,0x10d00f0511e1b]
  | 26 => #[0x11600f7521e1c,0x11f00fd531e1d,0x1270102541e1e,0x1290104551e1e,0x1300108551e1f,0x1320109561e1f,0x12000fe541e1d,0x11700f8531e1c,0x11900fa531f1c,0x11700f9521f1c,0x11000f4521f1b,0x10700ee511f1a,0xfe00e7501f19,0xfc00e54f1f19,0xf500e04f1f18,0xec00d94e1f17,0xe500d34e1f16,0xe300d24d1f16,0xdb00cc4d1f15,0xd900ca4c1f15,0xd200c44c1f14,0xd000c24b1f14,0xc900bd4b1f13,0xc000b54a1f12,0xb600ac491f11,0xac00a4481f10,0xa5009e481f0f,0xa3009b471f0f,0x9b0095471f0e,0x94008e471f0d,0x91008c461f0d,0x8a0085461f0c,0x870082451f0c,0x80007b451f0b,0x780075451f0a,0x750071441f0a,0x6d006a441f09,0x62005f431f08,0x5a0058431f07,0x4d004c421f06,0x460045421f05,0x370036411f04,0x2f002e411f03,0x270027411f02,0x1a001a401f02,0xe000e401f01,0x401f00,0x3f1f00,0xb800ad4b1b11,0xb100a74b1b10,0xae00a54a1b10,0xa8009f4a1b0f,0x360036421a03,0x260026411a02,0x200020411a01,0x401a00,0x3f1a00,0x3e1a00,0xa0007381909,0x10000b37190a,0x15000e36190b,0x19001236190c,0x1d001435190d,0x6b005f321814]
  | 27 => #[0x770069321815,0x7d006d311816,0x880077311817,0x930080311818,0xae009531171b,0xb8009c31171c,0xbc00a032171c,0xc500a632171d,0xc900aa33171d,0xdb00b534161f,0xdf00b835161f,0xe200bb36161f,0xe500be37161f,0xe800c038161f,0xec00c13a151f,0xe700bf3b151e,0xea00c23c151e,0xe500c03d151d,0xe800c23e151d,0xe100bd3f141c,0xdd00bb40141b,0xd500b640141a,0xd800b841141a,0xd000b3411419,0xd200b5421419,0xcb00b1421418,0xbe00a6431316,0xb600a2431315,0xaf009d431314,0xb2009f441314,0xab009a441313,0xa40095441312,0x9d0090441311,0x950089441210,0x8e008344120f,0x88007e44120e,0x81007844120d,0x7a007344120c,0x74006d44120b,0x69006443120a,0x62005e431209,0x5b0058431208,0x540051431107,0x480046421106,0x410040421105,0x3b003a421104,0x2c002b411103,0x250025411102,0xd000d401101,0x401100,0x3f1100,0x3f1000,0x3e1001,0x3e1002,0x3d1002,0x3d1003,0x3c1004,0x3b1005,0x3b1006,0x3a1006,0x3a1007,0x390f08,0x380f09,0x380f0a]
  | 28 => #[0x370f0a,0x370f0b,0x360f0c,0x350f0d,0x340f0e,0x340f0f,0x330e0f,0x330e10,0x320e10,0x15000c320e11,0x200015310e12,0x370029310e13,0x29001c300e13,0x3d002d300e14,0x3100222f0e14,0x4400322f0e15,0x4500312e0d16,0x54003e2e0d17,0x4b00362d0d17,0x5900412d0d18,0x51003a2c0d18,0x5f00452c0d19,0x6500492b0d1a,0x6000432b0c1a,0x6500462a0c1b,0x72004f2a0c1c,0x6b004a290c1c,0x770052290c1d,0x77004e280b1e,0x7b004e280a1f,0x810052290a1f,0x7a004a29091f,0x6f004329091e,0x7500482a091e,0x7b004c2b091e,0x7000462b091d,0x76004b2c091d,0x6f00422c081d,0x7500472d081d,0x6a00402d081c,0x7100452e081c,0x66003f2e081b,0x6d00442f081b,0x62003d2f081a,0x69004330081a,0x650041310819,0x5e0039310719,0x5b0038320718,0x580037330717,0x550037340716,0x530036350715,0x4a002e360614,0x48002e370613,0x3d0027370612,0x47002f380612,0x3c0028380611,0x3c0029390610,0x30002039060f,0x3600233a050f,0x2a001a3a050e,0x2c001d3b050d,0x1e00123b050c,0x2f00213c050c,0x2200173c050b]
  | 29 => #[0x1000083c050a,0x27001d3d050a,0x1a00123d0509,0x3d0408,0x3e0406,0x3e0405,0x3e0404,0x3f0300,0x3f0301,0x3f0302,0x3f0303,0x3f0304,0x3f0205,0x14000d3f0206,0x3e0207,0xd00053e0208,0x1b000e3e0209,0x2500143e020a,0xb00033d020a,0x1c000c3d020b,0x3d010b,0x3c010c,0x3c010d,0x1300033c010e,0x3b010f,0x1500033b0110,0x3a0110,0x3a0111,0x390011,0x390012,0x380013,0x380014,0x370014,0x370015,0x360016,0x350017,0x340017,0x340018,0x330018,0x28021f,0x28021e,0x28031d,0x29031d,0x29031c,0x2a031c,0x2a041b,0x2b041b,0x2b041a,0x2b0419,0x2c0419,0x2c0418,0x2d0418,0x2d0417,0x2e0516,0x2e0515,0x2f0515,0x2f0514,0x300514,0x300513,0x310512,0x320611,0x320610,0x33060f,0x34060e]
  | 30 => #[0x35060d,0x35060c,0x36060c,0x36070b,0x37070a,0x380709,0x390708,0x390707,0x3a0706,0x3b0705,0x3b0805,0x3c0804,0x3c0803,0x3d0802,0x3e0801,0x3e0800,0x400800,0xb000b400801,0x240023410902,0x2a0028410903,0x380036420904,0x3d003b420905,0x490046430906,0x4f004a430907,0x54004e430908,0x600059440a09,0x66005d440a0a,0x6b0061440a0b,0x750069450a0c,0x7b006c450a0d,0x800070450a0e,0x860073450a0f,0x8c0076450a10,0x8e007a450b10,0x94007d450b11,0x9a0081450b12,0xa00084450b13,0xa60086450b14,0xac0089450b15,0xae008e450c15,0xb40091450c16,0xb80092440c17,0xbe0094440c18,0xc50097440c19,0xc20095430c19,0xc90098430c1a,0xd0009f420d1b,0xd700a1420d1c,0xd400a0410d1c,0xdb00a2410d1d,0xd900a1400d1d,0xd900a53f0e1d,0xe000a83f0e1e,0xdd00a63e0e1e,0xda00a43d0e1e,0xe100a63d0e1f,0xde00a43c0e1f,0xdb00a23b0e1f,0xde00a83b0f1f,0xdb00a63a0f1f,0xd800a4390f1f,0xd400a1380f1f,0xd1009f370f1f,0xd400a437101f]
  | 31 => #[0xcc00a037101e,0xc9009d36101e,0xc6009a35101e,0xbd009535101d,0xba009234101d,0xb1008d34101c,0xb4009134111c,0xa7008833111b,0x9e008233111a,0x95007b331119,0x8c0074331118,0x84006f331217,0x7a0067331216,0x70005e331215,0x640055331214,0x5f0051341213,0x530047341212,0x45003a341211,0x38002f341310,0x430039351310,0x32002a35130f,0x19001335130e,0xe000936130d,0x37130c,0x381409,0x391408,0x391407,0x3a1407,0x3a1406,0x3b1405,0x3c1404,0x3c1403,0x3f1500,0x401500,0x200020411501,0x260026411502,0x300030421502,0x360035421503,0x3c003b421504,0x430042431504,0x490048431505,0x550053441506,0x60005d451507,0x660063451508,0x6b0068461608,0x71006d461609,0x7b007647160a,0x85007f48160b,0x8b008448160c,0x94008d49160d,0x9d00944a160e,0xa4009a4a160f,0xa6009c4b160f,0xad00a14b1610,0xb300a64b1611,0xb500a84c1611,0xbc00ad4c1612,0xbd00af4c1712,0xc600b64d1713,0xcc00ba4d1714,0xce00bc4e1714,0xd500c14e1715,0xde00c74f1716,0xe400cc4f1717]
  | 32 => #[0xeb00d04f1718,0xed00d2501718,0xf300d6501719,0xfc00dc50181a,0x10200e050181b,0x10b00e651181c,0x11200e951181d,0x11000e850181d,0x11700ec50181e,0x11900ef50191e,0x12000f250191f,0x11e00f14f191f,0x11d00f04e191f,0x11b00ef4d191f,0x11a00ee4c191f,0x11b00f14c1a1f,0x11a00ef4b1a1f,0x11200eb4b1a1e,0x11100ea4a1a1e,0x10f00e9491a1e,0x10800e4491a1d,0x10600e3481a1d,0x10400e1471a1d,0xfd00dd471a1c,0xfb00db461a1c,0xf300d6461a1b,0xf100d4451a1b,0xea00cf451a1a,0xe900d0441b1a,0xe200ca441b19,0xe000c9431b19,0xd800c3431b18,0xd600c1421b18,0xce00bb421b17,0xc700b5421b16,0xc400b3411b16,0xbd00ad411b15,0xb200a4401b14,0xab009e401b13,0x9e00933f1b12,0x96008c3f1b11,0x8e00853f1b10,0x82007a3e1c0f,0x7900733e1c0e,0x70006b3e1c0d,0x6700623e1c0c,0x5e005a3e1c0b,0x5500513e1c0a,0x4b00483e1c09,0x40003e3e1c08,0x3400323e1c07,0x2700263e1c06,0x1500143e1c05,0x3e1c04,0x3e1c03,0x3e1c02,0x3f1c01,0x7c0077441e0b,0x8e0088451e0d,0x980091461e0e,0x9f0097461e0f,0xa900a0471e10,0xb300a9481e11,0xbc00b1491e12]
  | 33 => #[0xc400b7491e13,0xc600b94a1e13,0xcd00bf4a1e14,0x133010b561f1f,0x132010a551f1f,0x12a0106551f1e,0x1290105541f1e,0x1220100541f1d,0x12000ff531f1d,0x12100f84d1c1f,0x12200f94e1c1f,0x11b00f54e1c1e,0x11c00f64f1c1e,0x11500f24f1c1d,0xf000d94f1b18,0xe700d24e1b17,0xe000cd4e1b16,0xd900c84e1b15,0xd700c64d1b15,0xd100c14d1b14,0xca00bc4d1b13,0xc800ba4c1b13,0xc100b44c1b12,0x970090491a0d,0x8d0088481a0c,0x870082481a0b,0x84007f471a0b,0x7d0079471a0a,0x73006f461a09,0x680066451a08,0x620060451a07,0x560055441a06,0x50004f441a05,0x4a0049431a05,0x440043431a04,0x3e1900,0x3e1901,0x3d1902,0x3c1903,0x3c1904,0x3b1905,0x3a1906,0x391907,0x40003391908,0x8000637180a,0xd000936180b,0x12000c36180c,0x16000f35180d,0x2b002535180e,0x33002b34180f,0x44003c341810,0x4b0041331811,0x59004f331812,0x5f0053321813,0x69005c321714,0x750067321715,0x7b006b311716,0x860074311717,0x90007d311718,0x9b0085311719,0xa5008d31171a,0xac009231161b,0xb6009931161c,0xba009d32161c]
  | 34 => #[0xc300a332161d,0xc600a633161d,0xcf00ad33161e,0xd300b034161e,0xd900b234151f,0xdc00b535151f,0xdf00b736151f,0xe200ba37151f,0xe500bc38151f,0xe900bf39151f,0xe600bb39141f,0xe900be3a141f,0xe400bb3b141e,0xe700be3c141e,0xe300bc3d141d,0xe600be3e141d,0xdf00b93f131c,0xdb00b740131b,0xd300b340131a,0xd600b541131a,0xce00b0411319,0xd100b2421319,0xc900ae421318,0xc800ab421218,0xc000a6421217,0xc300a8431217,0xbc00a4431216,0xb5009f431215,0xae009a431214,0xb0009d441214,0xaa0098441213,0xa30093441212,0x9c008e441211,0x9b008c441111,0x940087441110,0x8d008244110f,0x87007c44110e,0x80007744110d,0x79007244110c,0x73006c44110b,0x68006343110a,0x67006243100a,0x61005c431009,0x5a0056431008,0x540051431007,0x480045421006,0x41003f421005,0x2c002b411003,0xd000c400f01,0x3e0f02,0x3b0e05,0x3b0e06,0x3a0e06,0x370e0a,0x360e0c,0x350d0d,0x340d0e,0x340d0f,0x330d0f,0x330d10,0x320d10,0x20000320d11,0x17000c310d12,0x2b001c310c13]
  | 35 => #[0x17000b300c13,0x320022300c14,0x2200142f0c14,0x3800262f0c15,0x3f002b2e0c16,0x4e00382e0c17,0x4500302d0c17,0x54003c2d0c18,0x4c00342c0c18,0x45002d2c0b18,0x5400392c0b19,0x5a003c2b0b1a,0x5f00402a0b1b,0x6c00492a0b1c,0x6500412a0a1c,0x5e003b290a1c,0x6b0044290a1d,0x700047280a1e,0x74004628091f,0x6c003c28081f,0x72004129081f,0x67003a29081e,0x6d003f2a081e,0x6a003a2b071e,0x5f00342b071d,0x6600392c071d,0x6d003d2d071d,0x6200372d071c,0x69003c2e071c,0x5e00362e071b,0x5c00312f061b,0x51002b2f061a,0x59003030061a,0x560030310619,0x53002f320618,0x5a0035330618,0x470024330517,0x450024340516,0x430025350515,0x420025360514,0x410026370513,0x2a0013370412,0x37001d380412,0x2b0015380411,0x2c0017390410,0x1d000d39040f,0x2e001a3a040f,0x2100113a040e,0x2400153b040d,0x1300083b040c,0x28001a3c040c,0xe00053c030b,0x3c030a,0x3d0309,0x3d0308,0x3e0306,0x3e0305,0x3e0204,0x3f0204,0x3f0203,0x3f0202,0x3f0201,0x3f0101,0x3f0102]
  | 36 => #[0x3f0103,0x3f0104,0x3f0105,0x800023f0106,0x3e0107,0x3e0007,0x3e0008,0x3e0009,0x3e000a,0x3d000a,0x3d000b,0x3c000c,0x3c000d,0x3c000e,0x3b000f,0x3b0010,0x3a0010,0x3a0011,0x30011b,0x30011c,0x2f011c,0x2e011d,0x2d011d,0x2c011e,0x2a021f,0x16000229031f,0x2f000c28041f,0x15000328041e,0x28041d,0x5000029041d,0x16000429051c,0x2b000d2a051c,0x500002a051b,0x24000a2b051b,0x2b051a,0x2b0519,0x1b00082c0619,0x2c0618,0x1100032d0618,0x2d0617,0x2e0616,0x2e0615,0x2f0615,0x2f0714,0x300714,0x300713,0x310712,0x320711,0x320710,0x33070f,0x33080f,0x34080e,0x35080d,0x35080c,0x36080c,0x36080b,0x37080a,0x380809,0x390808,0x390907,0x3a0906,0x3b0905,0x3c0904,0x3c0903]
  | 37 => #[0x3d0902,0x3e0901,0x3e0a00,0x3f0a00,0x400a00,0xc000c400a01,0x240024410a02,0x2a0029410a03,0x380037420a04,0x3e003c420a05,0x4b0048430b06,0x51004c430b07,0x560051430b08,0x61005a440b09,0x67005f440b0a,0x6d0063440b0b,0x76006b450b0c,0x78006d450c0c,0x7e0071450c0d,0x840076450c0e,0x8a007a450c0f,0x90007d450c10,0x960081450c11,0x9c0085450c12,0xa20088450c13,0xa4008c450d13,0xaa008f450d14,0xb00093450d15,0xb70096450d16,0xbb0097440d17,0xc1009a440d18,0xc4009f440e18,0xca00a2440e19,0xc800a0430e19,0xce00a3430e1a,0xd300a5420e1b,0xda00a7420e1c,0xd700a6410e1c,0xda00ab410f1c,0xe100ae410f1d,0xdf00ad400f1d,0xdc00ab3f0f1d,0xe300ad3f0f1e,0xe000ab3e0f1e,0xdd00a93d0f1e,0xe400ac3d0f1f,0xe400b03c101f,0xe100ae3b101f,0xde00ab3a101f,0xdb00a939101f,0xdb00ab38111f,0xd700a937111f,0xcf00a537111e,0xcc00a236111e,0xc9009f35111e,0xc0009a35111d,0xc0009b34121d,0xb7009534121c,0xaa008c33121b,0xa1008533121a,0x98007e331219,0x91007a331318,0x870073331317,0x7d006a331316]
  | 38 => #[0x720061331315,0x670058331314,0x620054341313,0x58004c341412,0x4a0040341411,0x3b0032341410,0x45003c351410,0x35002d35140f,0x1e001735140e,0x15000f36140d,0x7000437140c,0x37140b,0x391507,0x3b1505,0x3c1504,0x3c1503,0x3d1503,0x3d1502,0x3e1501,0x200020411601,0x300030421602,0x360035421603,0x3c003b421604,0x430042431604,0x490048431605,0x550053441606,0x60005e451607,0x660063451608,0x6b0068461708,0x71006e461709,0x7b007747170a,0x85008048170b,0x8b008548170c,0x95008e49170d,0x9e00964a170e,0xa5009b4a170f,0xa7009d4b170f,0xae00a24b1710,0xb400a74b1711,0xb600aa4c1711,0xbe00b04c1812,0xc700b74d1813,0xcd00bc4d1814,0xcf00be4e1814,0xd600c34e1815,0xdf00c94f1816,0xe500ce4f1817,0xec00d24f1818,0xee00d4501818,0xf500d8501819,0xfd00df50191a,0x10400e350191b,0x10d00e951191c,0x11400ec51191d,0x11200eb50191d,0x11b00f2501a1e,0x12200f6501a1f,0x12000f54f1a1f,0x11f00f34e1a1f,0x11d00f24d1a1f,0x11200ed4a1b1e,0x11100eb491b1e,0x10900e7491b1d,0x10800e5481b1d]
  | 39 => #[0x10600e4471b1d,0xfe00df471b1c,0xfc00de461b1c,0xf500d8461b1b,0xf300d7451b1b,0xeb00d2451b1a,0xd700c3421c18,0xd000bd421c17,0xc800b7421c16,0xc600b5411c16,0xbe00af411c15,0xb400a6401c14,0xac009f401c13,0xa000953f1c12,0x97008e3f1c11,0x8f00873f1c10,0x4b00483e1d09,0x41003e3e1d08,0x3500333e1d07,0x2800263e1d06,0x240024401e03,0x3f003e411e05,0x550053421e07,0x5d005a421e08,0x690066431e09,0x70006d431e0a,0x9c00923e1d12,0xa500993e1d13,0xad00a03e1d14,0xb100a43f1d14,0xb900aa3f1d15,0xc100b13f1d16,0xcc00ba401d17,0xd700c3411d18,0xde00c9411d19,0x11100ed481c1e,0x11a00f3491c1f,0x11c00f44a1c1f,0x11d00f54b1c1f,0x11f00f74c1c1f,0x11b00f44f1b1e,0x11400ef4f1b1d,0x10c00eb4f1b1c,0x10500e74f1b1b,0xfe00e24f1b1a,0xdf00cb4e1a16,0xd800c74e1a15,0xd600c54d1a15,0xcf00bf4d1a14,0xc900ba4d1a13,0xc700b84c1a13,0xc000b34c1a12,0xb700ab4b1a11,0xb000a64b1a10,0xae00a44a1a10,0xa7009e4a1a0f,0xa000994a1a0e,0x9e0096491a0e,0x83007e47190b,0x7c007847190a,0x72006f461909,0x680065451908,0x61005f451907,0x560054441906]
  | 40 => #[0x50004f441905,0x4a0049431905,0x440043431904,0x360036421903,0x260026411902,0x200020411901,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1805,0x3a1806,0x391807,0x391808,0x30002381809,0x37170a,0x5000336170b,0xa000636170c,0xe000935170d,0x28002235170e,0x30002934170f,0x42003a341710,0x48003f331711,0x57004c331712,0x5d0051321713,0x67005a321614,0x730064321615,0x790068311616,0x840072311617,0x8e007a311618,0x990083311619,0xa2008a31161a,0xaa008f31151b,0xb3009631151c,0xb7009932151c,0xc000a032151d,0xc400a333151d,0xcd00a933151e,0xd000ac34151e,0xce00a834141e,0xd600ae34141f,0xd900b135141f,0xdd00b336141f,0xe000b637141f,0xe300b938141f,0xe300b739131f,0xe600b93a131f,0xe200b73b131e,0xe500ba3c131e,0xe000b83d131d,0xde00b43d121d,0xe100b73e121d,0xdd00b53f121c,0xd900b440121b,0xd100af40121a,0xd400b141121a,0xcc00ad411219,0xcd00ab421119,0xc600a7421118,0xbf00a3421117,0xc100a5431117,0xba00a1431116,0xb3009c431115]
  | 41 => #[0xac0098431114,0xaf009a441114,0xa70093441013,0xa0008e441012,0x990089441011,0x930085441010,0x8c008044100f,0x85007b44100e,0x7f007644100d,0x77006f440f0c,0x71006a440f0b,0x660061430f0a,0x60005b430f09,0x5a0056430f08,0x530050430f07,0x470045420f06,0x41003f420f05,0x3a0039420e04,0x2b002a410e03,0x250025410e02,0xc000c400e01,0x400e00,0x3f0e00,0x3e0e01,0x3e0e02,0x3d0d02,0x3d0d03,0x3c0d04,0x3b0d05,0x3b0d06,0x3a0d06,0x3a0d07,0x390d08,0x380c0a,0x370c0a,0x370c0b,0x360c0c,0x350c0d,0x340c0e,0x340c0f,0x330c0f,0x330c10,0x320b10,0x320b11,0x310b12,0x230015310b13,0x300b13,0x2a001a300b14,0x1600092f0b14,0x31001f2f0b15,0x30001c2e0a16,0x42002a2e0a17,0x3700212d0a17,0x47002e2d0a18,0x3d00252c0a18,0x4d00312c0a19,0x5300352b0a1a,0x5100302a091b,0x5e00392a091c,0x56003329091c,0x63003c29091d,0x60003528081e,0x62003228071f,0x68003729071f]
  | 42 => #[0x5d002c29061f,0x51002529061e,0x59002b2a061e,0x60002f2b061e,0x5500292b061d,0x5c002e2c061d,0x4f00222c051d,0x4c00212d051c,0x5400272e051c,0x4900202e051b,0x5100262f051b,0x45001f2f051a,0x4e002530051a,0x40001930041a,0x3e0019310419,0x3c0019320418,0x3a0019330417,0x390019340416,0x38001a350415,0x28000e360314,0x29000f370313,0x170006370312,0x2b0011380312,0x1b0009380311,0x1f000c390310,0x39030f,0xa00013a020f,0x3a020e,0x3b020d,0x3b020c,0xf00043c020c,0x3c020b,0x3c020a,0x3d0209,0x3d0108,0x3e0106,0x3e0105,0x3e0104,0x3f0002,0x3f0001,0x3f0003,0x3f0004,0x3f0005,0x3f0006,0x270008330219,0x26000732021a,0x10000131021a,0x26000731021b,0x10000130021b,0x26000630021c,0x1100012f021c,0x31000c2d031d,0x34000d2c031e,0x2600072b031e,0x4e001c2b041f,0x46001a28051f,0x36001228051e,0x48001f28061e,0x38001628061d,0x43001d29061d,0x32001329061c,0x3e001a2a061c,0x3b001c2a071b,0x4600232b071b]
  | 43 => #[0x3500182b071a,0x1e00092b0719,0x2f00152c0719,0x1200042c0718,0x2800112d0718,0x1f000c2d0817,0x1400062e0816,0x2e0815,0x2f0815,0x2f0814,0x300814,0x300813,0x310812,0x320911,0x320910,0x33090f,0x34090e,0x35090d,0x35090c,0x36090c,0x360a0b,0x370a0a,0x380a09,0x390a08,0x390a07,0x3a0a06,0x3b0a05,0x3c0a04,0x3c0b03,0x3d0b02,0x3e0b01,0x3e0b00,0x400b00,0xc000c400b01,0x250024410c02,0x2b002a410c03,0x390038420c04,0x3f003d420c05,0x4b0048430c06,0x51004d430c07,0x570052430c08,0x62005c440c09,0x690062440d0a,0x6f0067440d0b,0x79006f450d0c,0x7f0074450d0d,0x850078450d0e,0x8b007c450d0f,0x910080450d10,0x930083450e10,0x990087450e11,0x9f008b450e12,0xa6008f450e13,0xac0093450e14,0xb30097450e15,0xb9009a450e16,0xbb009e450f16,0xbf00a0440f17,0xc600a3440f18,0xcc00a7440f19,0xca00a5430f19,0xd100a8430f1a,0xd600aa420f1b,0xd800af42101b]
  | 44 => #[0xdf00b242101c,0xdd00b041101c,0xe400b341101d,0xe200b240101d,0xdf00b03f101d,0xe600b33f101e,0xe300b13e101e,0xe600b63e111e,0xe300b33d111e,0xea00b73d111f,0xe700b53c111f,0xe400b33b111f,0xe100b03a111f,0xe100b339121f,0xde00b038121f,0xda00ae37121f,0xd200a937121e,0xcf00a636121e,0xcc00a335121e,0xc600a235131d,0xc2009f34131d,0xba009934131c,0xad008f33131b,0xa4008933131a,0xa6008c33141a,0x9d0085331419,0x93007d331418,0x890076331417,0x7f006d331416,0x740064331415,0x69005b331414,0x6b005d331514,0x660059341513,0x5a004f341512,0x4d0043341511,0x3d0035341510,0x47003e351510,0x37003035150f,0x22001b35150e,0x19001436150d,0x10000b37150c,0x37160b,0x38160a,0x381609,0x391608,0x391607,0x3a1607,0x3a1606,0x3c1603,0x3e1701,0x401700,0x200020411701,0x260026411702,0x300030421702,0x360035421703,0x430042431704,0x4a0048431705,0x560054441706,0x61005e451707,0x670064451708,0x6c0069461808,0x72006e461809,0x7c007847180a,0x86008148180b]
  | 45 => #[0x8c008648180c,0x96008f49180d,0x9f00974a180e,0xa5009c4a180f,0xa8009f4b180f,0xae00a44b1810,0xb500a94b1811,0xb700ab4c1811,0xbf00b24c1912,0xc800b94d1913,0xce00be4d1914,0xd100c04e1914,0xd700c54e1915,0xe000cb4f1916,0xe700d04f1917,0xed00d54f1918,0xef00d6501918,0xf600db501919,0x10500e6501a1b,0x10e00eb511a1c,0x11500ef511a1d,0x11400ee501a1d,0x12200f84f1b1f,0x12000f64e1b1f,0x11f00f54d1b1f,0x11d00f44c1b1f,0x11c00f34b1b1f,0x11400ee4b1b1e,0x10900e8481c1d,0x10700e6471c1d,0x10000e2471c1c,0xfe00e0461c1c,0xf600db461c1b,0xf400d9451c1b,0xed00d4451c1a,0xeb00d2441c1a,0xe300cc441c19,0xe100cb431c19,0xd900c5431c18,0xad00a1401d13,0xa100963f1d12,0x98008f3f1d11,0x9000883f1d10,0x83007b3e1d0f,0x7a00743e1d0e,0x71006c3e1d0d,0x6800633e1d0c,0x5f005b3e1d0b,0x5500523e1d0a,0x10500ec501f1a,0x10e00f3511f1b,0x4d004a3d1d0a,0x5800543d1d0b,0x62005d3d1d0c,0x6b00663d1d0d,0x74006e3d1d0e,0x7e00763d1d0f,0x86007e3d1d10,0x8f00863d1d11,0x94008a3e1d11,0xdf00c9421c19,0xe700ce421c1a,0xe900d0431c1a,0xf100d6431c1b]
  | 46 => #[0xf300d7441c1b,0xfa00dd441c1c,0xfc00de451c1c,0x10400e3451c1d,0x10600e5461c1d,0x10f00eb471c1e,0x11900f24e1b1e,0x10b00e94f1a1c,0x10400e44f1a1b,0xfd00e04f1a1a,0xef00d74f1a18,0xe600d04e1a17,0xc600b74c1913,0xb600aa4b1911,0xaf00a54b1910,0xad00a24a1910,0xa6009d4a190f,0xa000984a190e,0x9d009549190e,0x96008f49190d,0x8d008748190c,0x86008148190b,0x670065451808,0x61005f451807,0x560054441806,0x50004e441805,0x4a0049431805,0x430043431804,0x360036421803,0x260026411802,0x200020411801,0x3e1700,0x3d1702,0x3c1703,0x3c1704,0x3b1705,0x3a1706,0x391707,0x391708,0x381709,0x37160a,0x36160b,0x1000036160c,0x5000335160d,0x25001f35160e,0x2d002634160f,0x400037341610,0x46003c331611,0x55004a331612,0x5a004e321613,0x650057321514,0x710061321515,0x760065311516,0x81006f311517,0x8c0077311518,0x960080311519,0xa0008731151a,0x9e008431141a,0xa7008c31141b,0xb1009231141c,0xb5009632141c,0xbe009c32141d,0xc100a033141d,0xca00a533141e]
  | 47 => #[0xc700a233131e,0xcb00a534131e,0xd300aa34131f,0xd700ad35131f,0xda00af36131f,0xdd00b237131f,0xe400b53a121f,0xdf00b33b121e,0xe200b63c121e,0xe000b13c111e,0xdb00b03d111d,0xde00b23e111d,0xda00b13f111c,0xd600b040111b,0xcd00a840101a,0xcf00a941101a,0xc800a6411019,0xca00a7421019,0xc300a4421018,0xbd00a0421017,0xbf00a2431017,0xb8009e431016,0xb00096430f15,0xa90092430f14,0xab0094440f14,0xa50090440f13,0x9e008c440f12,0x980087440f11,0x910082440f10,0x8b007e440f0f,0x89007c440e0f,0x830077440e0e,0x7d0072440e0d,0x76006d440e0c,0x700068440e0b,0x66005f430e0a,0x5f005a430e09,0x590055430e08,0x53004f430e07,0x52004e430d07,0x460043420d06,0x40003e420d05,0x2b002a410d03,0xc000c400d01,0x400c00,0x3f0c00,0x3e0c02,0x3b0c06,0x3a0b06,0x3a0b07,0x390b08,0x370b0a,0x360b0c,0x350a0d,0x340a0e,0x340a0f,0x330a0f,0x330a10,0x320a10,0x320a11,0x310a12,0x18000b310a13,0x300a13,0x120006300914]
  | 48 => #[0x2f0914,0x1c000d2f0915,0x2500122e0916,0x3a00222e0917,0x2d00172d0917,0x3f00262d0918,0x34001c2c0918,0x2700112c0818,0x3b00202c0819,0x4100232b081a,0x4700262a081b,0x5500302a081c,0x4d002a29081c,0x50002829071d,0x55002b28071e,0x56002728061f,0x4f002029051f,0x41001929051e,0x4b001e2a051e,0x3700112a041e,0x4200162b041e,0x33000f2b041d,0x3e00152c041d,0x48001b2d041d,0x3b00142d041c,0x45001a2e041c,0x3800132e041b,0x2c000b2f031b,0x1700032f031a,0x2a000b30031a,0x29000b310319,0x28000b320318,0x350012330318,0x330217,0x340216,0x350215,0x360214,0x60000370213,0x370112,0x380112,0x380111,0x390110,0x39010f,0x3a010f,0x3a010e,0x3b010d,0x3b000c,0x3c000b,0x3c000a,0x3d0009,0x3d0008,0x3e0006,0x3e0005,0x3e0004,0x2d000d370215,0x2b000b360216,0x400018350317,0x350012340317,0x400018340318,0x54002431041b,0x4c001f30041b,0x56002430041c,0x4e001f2f041c,0x50001f2e041d]
  | 49 => #[0x4b001b2c041e,0x5700252a051f,0x47002228071d,0x5a003329081d,0x50002d2b081b,0x2f00162b0819,0x4500292c0919,0x2e0915,0x2f0a14,0x210011300a14,0x340b0e,0x350b0d,0x350b0c,0x360b0b,0x3e0c00,0x4c004a430e06,0x64005e440e09,0x6a0063440e0a,0x7a0071450e0c,0x800075450e0d,0x88007c450f0e,0x8e0081450f0f,0x940085450f10,0x9b008a450f11,0xa1008e450f12,0xa80092450f13,0xae0096450f14,0xb00099451014,0xb6009e451015,0xbd00a2451016,0xc100a4441017,0xc800a7441018,0xcf00ab441019,0xcd00a9431019,0xd600b143111a,0xda00b342111b,0xe100b642111c,0xdf00b541111c,0xe600b841111d,0xe400b740111d,0xe400b93f121d,0xeb00bd3f121e,0xe800ba3e121e,0xe500b83d121e,0xed00bc3d121f,0xea00ba3c121f,0xe700b73b121f,0xe000b438131f,0xd500ad37131e,0xd400ae36141e,0xd100ab35141e,0xc800a635141d,0xc500a334141d,0xbc009d34141c,0xaf009333141b,0xb2009633151b,0xa9008f33151a,0x9f0088331519,0x950080331518,0x8c0078331517,0x810070331516,0x770067331515,0x79006a331615,0x6e0060331614]
  | 50 => #[0x68005c341613,0x5c0051341612,0x4f0045341611,0x4a0041351610,0x3a003235160f,0x1d001836160d,0x15001037160c,0x5000337170b,0x38170a,0x3a1707,0x3d1703,0x300030421802,0x3d003c421804,0x6c0069461908,0xa900a04b190f,0xb800ad4c1911,0xd200c24e1a14,0xe100cd4f1a16,0xe800d24f1a17,0xf100d8501a18,0xf800dd501a19,0x11000ee511b1c,0x11700f2511b1d,0x11500f1501b1d,0x11c00f5501b1e,0x12400f9501b1f,0x11600f14b1c1e,0x11400f04a1c1e,0x11200ee491c1e,0x10b00e9491c1d,0xec00d4441d1a,0xe500ce441d19,0xe300cc431d19,0xdb00c7431d18,0xd900c5421d18,0xd100bf421d17,0xc900b9421d16,0xc700b6411d16,0xbf00b0411d15,0xb500a7401d14,0x4c00493e1e09,0x41003f3e1e08,0x3600343e1e07,0x2800273e1e06,0xbd00b2491f12,0xc400b8491f13,0xc700ba4a1f13,0xce00c04a1f14,0xd700c84b1f15,0xe100d04c1f16,0xea00d74d1f17,0xf300de4e1f18,0x9b00903e1c12,0xa400973e1c13,0xac009e3e1c14,0xb000a23f1c14,0xb800a93f1c15,0xc000af3f1c16,0xcb00b9401c17,0xd500c1411c18,0xdd00c7411c19,0x10200e1451b1d,0x10400e2461b1d,0x10d00e9471b1e]
  | 51 => #[0x10f00ea481b1e,0x11800f0491b1f,0x11a00f14a1b1f,0x11700ef4e1a1e,0x11900f14f1a1e,0x11200ed4f1a1d,0x10200e24f191b,0xfb00dd4f191a,0xf400d94f1919,0xe500ce4e1917,0xde00ca4e1916,0xd500c34d1915,0xc400b54c1813,0xac00a14a1810,0x9c009449180e,0x82007d47180b,0x4f004e441705,0x3e1600,0x36150b,0x44003a331511,0x520047331512,0x560049321413,0x630054321414,0x6e005f321415,0x740063311416,0x7f006c311417,0x8a0074311418,0x94007d311419,0x910079311319,0x9b008131131a,0xa5008831131b,0xae008f31131c,0xb2009232131c,0xbb009932131d,0xb8009532121d,0xbc009833121d,0xc5009e33121e,0xc800a034121e,0xd100a634121f,0xd400a835121f,0xd700ab36121f,0xd400a636111f,0xde00ae39111f,0xda00aa3b101e,0xdd00ac3c101e,0xd900ab3d101d,0xdc00ad3e101d,0xd800ac3f101c,0xd500a73f0f1c,0xd100a7400f1b,0xca00a3400f1a,0xcd00a5410f1a,0xc600a1410f19,0xc800a3420f19,0xc100a0420f18,0xba009c420f17,0xb80098420e17,0xbb009a430e17,0xb40096430e16,0xae0093430e15,0xa7008f430e14,0xaa0091440e14,0xa3008d440e13,0x9d0089440e12]
  | 52 => #[0x960085440e11,0x950082440d11,0x8e007e440d10,0x880079440d0f,0x820075440d0e,0x7b0070440d0d,0x75006c440d0c,0x6e0065440c0b,0x64005c430c0a,0x5d0057430c09,0x450043420c06,0x2a0029410b03,0x240024410b02,0x3e0b02,0x3d0a02,0x3d0a03,0x3b0a06,0x3a0a07,0x380a0a,0x37090a,0x37090b,0x34090f,0x330910,0x320810,0x320811,0x310813,0x21000d2e0717,0x2d0717,0x2b000f2a061b,0x29031e,0xd00002a031e,0x2b031d,0x2200062c031d,0x2c021d,0x2d021c,0x2e021c,0x2e021b,0x2f021b,0x2f021a,0x30021a,0x30011a,0x310119,0x320118,0x330117,0x340116,0x350015,0x360014,0x370013,0x370012,0x380012,0x380011,0x390010,0x39000f,0x3a000f,0x3a000e,0x3b000d,0x1f000c3c020d,0x3b001f3b0310,0x2f00173a0310,0x39001c3a0311,0x2d0014390311,0x370019390312,0x360017380313,0x4b0028380414]
  | 53 => #[0x420022370414,0x5b0030330519,0x5d003032051a,0x56002b31051a,0x60003031051b,0x59002b30051b,0x62003030051c,0x5c002c2f051c,0x6300332d061d,0x6700342c061e,0x7500402b071f,0x6f003c2a071f,0x68003e28091e,0x5c003628091d,0x5900382a0a1b,0x60003e2b0a1b,0x4400292b0a19,0x3800242e0b16,0x2100112e0b15,0x320c11,0x320c10,0x350c0c,0x360c0b,0x370d0a,0x380d09,0x390d07,0x3c0e03,0x3d0e02,0x3e0e00,0x2b002b410f03,0x3a0039420f04,0x4d004b430f06,0x64005f440f09,0x6b0065440f0a,0x72006b44100b,0x7c007445100c,0x82007945100d,0x89007e45100e,0x8f008345100f,0x960087451010,0x9c008c451011,0xa30091451012,0xa40093451112,0xab0098451113,0xb1009c451114,0xb800a1451115,0xbf00a5451116,0xc300a7441117,0xca00ab441118,0xcc00ae441218,0xd300b3441219,0xd100b1431219,0xd800b543121a,0xdd00b742121b,0xe400bb42121c,0xe200b941121c,0xe900bd41121d,0xe900bf40131d,0xe600bd3f131d,0xee00c13f131e,0xeb00bf3e131e,0xe800bc3d131e,0xef00c03d131f,0xec00be3c131f]
  | 54 => #[0xef00c23c141f,0xec00c03b141f,0xda00b537151e,0xd700b236151e,0xd400af35151e,0xcb00a935151d,0xc700a634151d,0xbf00a034151c,0xb4009933161b,0xab009233161a,0xa1008b331619,0x980083331618,0x8e007b331617,0x830073331616,0x7b006c331715,0x700062331714,0x6a005e341713,0x5e0053341712,0x510048341711,0x4c0043351710,0x3c003535170f,0x21001b36170d,0x19001437170c,0xd000937180b,0x8000638180a,0x3a1807,0x3d1803,0x300030421902,0x3d003c421904,0xaa00a14b1a0f,0xb900ae4c1a11,0xe200cf4f1b16,0xe900d44f1b17,0xf200da501b18,0xf900df501b19,0x10700e8501b1b,0x11700f4501c1d,0x11e00f8501c1e,0x12500fc501c1f,0x12400fb4f1c1f,0x11600f24a1d1e,0x11400f1491d1e,0x10c00ec491d1d,0x10b00ea481d1d,0x10100e4471d1c,0xff00e2461d1c,0xf800dd461d1b,0xf600db451d1b,0xee00d6451d1a,0xae00a2401e13,0xa200973f1e12,0x9900903f1e11,0x9100893f1e10,0x84007c3e1e0f,0x7b00753e1e0e,0x72006c3e1e0d,0x6900643e1e0c,0x60005c3e1e0b,0x5600523e1e0a]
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
  k < 3515 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3488 : ∀ i : Fin 27, validPacked (3488+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3515) : validPacked i := by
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
  have hh := validCert_3488 ⟨i-3488,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨109,37,288,32⟩
def refs0 : Array ℕ := #[0xc000b000a0009000800070007000600050005000400030002000200010000,0x1a00190018001800170016001500140013001200110010000f000f000e000d,0x240024002400230023002200220022002100210020001f001e001d001c001b,0x2a002a00290029002900290028002700270027002600260026002500250025,0x2b002c002c002c002c002c002c002c002c002c002b002b002b002b002b002b,0x320031003100310030002f002f002f002e002d002d002d002d002a002b002b,0x3c003b003a0039003800380037003700360035003500340034003400330033,0x4900480047004600450044004300420041004100400040003f003f003e003d,0x5600550054005300520052005100500050004f004e004e004d004c004b004a,0x6100600060005f005e005d005c005b005b005a005900590058005800570057,0x6d006c006b006a006a00690068006800670067006600650065006400630062,0x76007600750074007400730073007300720072007100710070006f006e006d,0x8100800080007f007e007e007d007d007c007b007b007a0079007900780077,0x86008600850085008500840084008400830083008300820082008200810081,0x8b008b008a008a008a008a0089008900880088008800880087008700860086,0x92009100900090008f008f008e008e008e008d008d008c008c008c008b008b,0x9f009e009d009c009b009a0099009900980098009700960095009500940093,0xab00ab00aa00a900a800a700a600a600a500a400a400a300a200a100a000a0,0xb400b300b200b200b100b000af00af00ae00ad005800580057005700ac0054,0xbf00be00bd00bd00bc00bc00bb00ba00ba00b900b800b800b700b700b600b5,0xc700c600c600c500c500c400c400c300c300c200c200c100c100c000c000bf,0xce00cd00cc00cc00cc00cb00cb00cb00ca00c900c900c900c800c800c700c7,0xd500d500d400d400d300d300d300d200d200d100d000cf00cf00cf00ce00ce,0xdc00db00db00db00da00d900d900d800d800d700d700d700d600d600d600d5,0xe500e400e300e300e200e100e000e000df00de00de00de00dd00dd00dd00dc,0xef00ef00ee00ee00ed00ed00ec00ec00eb00ea00e900e800e800e700e700e6,0xfa00f900f800f800f700f700f600f500f400f400f300f300f200f100f100f0,0x10601050105010401030102010101000100010000ff00fe00fe00fd00fc00fb,0x1130112011101100110010f010f010e010d010c010b010a010a010901080107,0x120011f011e011d011d011c011c011b011a0119011801170117011601150114,0x128012801280127012601250124012401240123012301230122012201210121,0x12b012b012b012b012b012b012b012a012a0129012901290129012901290128,0x130012f012f012e012e012e012d012c012c012c012c012b012b012b012b012b,0x13c013c013b013a013901390138013701370136013501340134013301320131,0x1460146014501440143014201420141014101400140013f013f013e013e013d,0x15301530152015101510150014f014e014d014c014b014a014a014901480147,0x15d015d015c015b015b015a015a015a015a0159015801580157015601550154,0x1690168016801670166016601650164016301620161016101600160015f015e,0x176017501750174017401730172017101700170016f016e016d016c016b016a,0x182018101810180017f017f017e017d017c017b017a017a0179017801770176,0x188018701870187018701860186018501850184018401840183018301830182,0x18a018a018a018a018a01890189018901890189018901880188018801880188,0x1930192019101910190018f018f018e018e018d018d018c018c018c018b018a,0x19e019d019d019c019c019b019a019901980197019701960196019501940193,0x1a901a801a701a701a601a601a501a401a301a201a101a101a001a0019f019e,0x1b401b301b201b201b101b101b001af01ae01ae01ad01ac01ab01ab01aa01aa,0x1be01be01bd01bd01bc01bb01bb01ba01b901b901b801b701b701b601b501b5,0x1c901c801c701c701c601c601c501c501c401c401c301c201c101c001c001bf,0x1d201d101d001d001d001cf01cf01ce01ce01cd01cc01cc01cb01cb01ca01ca,0x1db01da01da01d901d801d701d701d701d601d601d501d401d401d301d201d2,0x1e201e101e001e001e001df01df01de01de01de01de01dd01dd01dc01dc01dc,0x1e901e801e701e701e701e601e601e601e501e501e501e401e401e301e201e2,0x1f201f101f001f001ef01ef01ee01ed01ec01ec01ec01eb01eb01ea01ea01ea,0x1fd01fc01fb01fa01fa01f901f801f801f701f701f601f501f401f301f301f2,0x20a020a02090209020802070206020502040203020202020201020001ff01fe,0x2180217021702160215021402130212021202110210020f020e020d020c020b,0x2250224022302230222022202210220021f021e021d021c021b021a02190219,0x22d022d022c022c022c022b022b022b022a0229022802280227022702260226,0x23402330232023202320232023202320231022f0230022f022e022e022e022e,0x239023902380238023802370237023702370236023602350234023402340234,0x244024302430242024102410240023f023f023e023d023d023c023b023b023a,0x250024f024e024e024d024c024b024b024a0249024902480247024602460245,0x25a025902580258025702570256025502550254025402530252025202510251,0x264026302630262026102600260025f025e025e025d025c025c025b025a]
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

def localPhase1 : Phase := ⟨109,37,320,32⟩
def refs1 : Array ℕ := #[0x2710270026f026e026d026c026c026b026a026a026902680267026702660265,0x27f027e027d027d027c027b027a027902780277027602750274027402730272,0x288028802880287028702860286028602850285028402840283028202810280,0x2d002d002e002e002e002e0030003000300030003200320032028902890289,0x28a028b028b028b028b028b028b028b028b028b028a028a028a028a028a028a,0x2920291029102910290028f028f028f028e028d028d028d028d028d028c028a,0x29a009402990092029802980297029702960295029502940294029402930293,0x4900480047004600450044004300420041004100400040003f003f003e029b,0x2a702a602a502a402a302a302a202a102a102a0029f029f029e029d029c004a,0x2b202b102b102b002af02ae02ad02ac02ac02ab02aa02aa02a902a902a802a8,0x6d006c006b006a006a00690068006800670067006600650065006400630063,0x76007600750074007400730073007300720072007100710070006f006e006d,0x8100800080007f007e007e007d007d007c007b007b007a0079007900780077,0x2b3008600850085008500840084008400830083008300820082008200810081,0x2b802b802b702b702b702b702b602b602b502b502b502b502b402b402b302b3,0x920092029802980297029702960296029602ba02ba02b902b902b902b802b8,0x2bb009e009d009c009b009a0099009900980098009700960095009500940093,0x2c702c702c602c502c402c302c202c202c102c002c002bf02be02bd02bc02bc,0x2d302d302d202d102d002cf02ce02ce02cd02cc02cb02cb02ca02ca02c902c8,0x2de02dd02dc02dc02db02db02da02d902d902d802d702d702d602d602d502d4,0x2e602e502e502e402e402e302e302e202e202e102e102e002e002df02df02de,0x2ed02ec02eb02eb02eb02ea02ea02ea02e902e802e802e802e702e702e602e6,0x2f402f302f202f202f102f102f102f002f002f002ef02ee02ee02ee02ed02ed,0x2fa02f902f902f902f802f802f802f702f702f602f602f602f502f502f502f4,0x302030203010301030002ff02fe02fe02fd02fc02fc02fc02fb02fb02fb02fa,0x30c030c030b030b030a030a0309030903080307030603050305030403040303,0x31703160315031503140314031303120311031103100310030f030e030e030d,0x322032103210320031f031e031d031c031c031c031b031a031a031903180318,0x32f032e032d032c032c032b032b032a03290328032703260326032503240323,0x33c033b033a0339033903380338033703360335033403330333033203310330,0x3440344034403430342034203410341034103400340033f033e033e033d033d,0x347034703470346034603460346034603460345034503450345034503450344,0x34c034b034b034a034a034a0349034803480348034803470347034703470347,0x3560356035503550354035403530352035203510350034f034f034e034d034d,0x3600360035f035e035d035c035c035b035b035a035a03590359035803580357,0x36c036c036b036a036a03690165036803670366036503640364036303620361,0x376037603750374037403730373037303730372037103710370036f036e036d,0x382038103810380037f037f037e037d037c037b037a037a0379037903780377,0x38f038e038e038d038d038c038b038a03890389038803870386038503840383,0x39b039a039a039903980398039703960395039503940393039203910390038f,0x3a103a003a003a003a0039f039f039e039e039d039d039d039c039c039c039b,0x3a303a303a303a303a303a203a203a203a203a203a203a103a103a103a103a1,0x3ac03ab03aa03aa03a903a803a803a703a703a603a603a503a503a503a403a3,0x19e019d019d019c019c019b019a019901980197019703af03af03ae03ad03ac,0x3b303b203b103b103b001a601a501a401a301a201a101a101a001a0019f019e,0x3be03bd03bc03bc03bb03bb03ba03b903b803b803b703b603b503b503b403b4,0x3c803c803c703c703c603c503c503c403c303c303c203c103c103c003bf03bf,0x3d303d203d103d103d003d003cf03cf03ce03ce03cd03cc03cb03ca03ca03c9,0x3dc03db03da03da03da03d903d903d803d803d703d603d603d503d503d403d4,0x3e503e403e403e303e203e103e103e103e003e003df03de03de03dd03dc03dc,0x3ec03eb03ea03ea03ea03e903e903e803e803e803e803e703e703e603e603e6,0x3f303f203f103f103f103f003f003f003ef03ef03ef03ee03ee03ed03ec03ec,0x3fb03fa03f903f903f803f703f603f603f503f503f50357035703f403f403f4,0x40604060405040404040403040204020401040003ff03fe03fd03fc03fc03fb,0x41304120411041104100410040f040e040d040c040b040b040a040904080407,0x42104200420041f041e041d041c041b041b041a041904180417041604150414,0x42d042c042b042b042a042a0429042804270426042504240423042304220422,0x43604360435043504350434043404340433043204310430042f042f042e042e,0x43d043c043b043b043b043b043b043b043a0439043a04390438043704370437,0x44304420441044104410440044004400440043f043f043f043e043e043e043d,0x44d044c044c044b044a044a0449044804480447044604460445044504450444,0x457045604550455045404530302030203010452045204510450044f044f044e,0x4610460045f045f045e045e045d045c045c045b045b045a0459045904580458,0x2650265046a046a046904680467046704660465046504640463046304620461]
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

def localPhase2 : Phase := ⟨109,37,352,32⟩
def refs2 : Array ℕ := #[0x477047604750474047304720472047104700470046f046e046d046d046c046b,0x4860485048404840483048204810480047f047e047d047c047b047a04790478,0x48d048d048d00360036048c048c048c048b048b048a048a003c048904880487,0x28d028d028e028e028e028e0290029002900290029202920292048f048f048e,0x28c049004900490049004900490049004900490028c028c028c028c028c028c,0x2920291029102910290028f028f028f028e028d028d028d028d028d028c028c,0x49604950494009100900090008f008f008e0493049304920492049204910293,0x4a304a204a104a0049f049e049d049c049b049b049a049a0499049904980497,0x2a702a602a502a402a302a302a202a102a102a0029f029f029e029d029c04a4,0x2b202b102b102b002af02ae02ad02ac02ac02ab02aa02aa02a902a902a802a8,0x6d006c006b006a006a00690068006800670067006600650065006400630063,0x4a5007600750074007400730073007300720072007100710070006f006e006d,0x4b004af04af04ae04ad04ad04ac04ac04ab04aa04aa04a904a804a804a704a6,0x2b302b304b404b404b404b304b304b304b204b204b204b104b104b104b004b0,0x4b502b802b702b702b702b702b602b602b502b502b502b502b402b402b302b3,0x390039003800380037003700360036003604b704b704b604b604b604b504b5,0x4c304c204c104c004bf04be04bd04bd04bc04bc04bb04ba04b904b9003b04b8,0x4cf04cf04ce04cd04cc04cb04ca04ca04c904c804c804c704c604c504c404c4,0x4d804d804d704d704d604d504d404d404d304d2046b046b046c046c04d104d0,0x4e404e304e204e204e104e004df04de04de04dd04dc04dc04db04db04da04d9,0x4ec04eb04eb04ea04ea04e904e904e804e804e704e704e604e604e504e504e4,0x4f304f204f104f104f104f004f004f004ef04ee04ee04ee04ed04ed04ec04ec,0x4fa04fa04f904f904f804f804f804f704f704f704f604f504f504f504f404f3,0x50004ff04ff04ff04fe04fe04fe04fd04fd04fc04fc04fc04fb04fb04fb04fa,0x507024b024a024a050605050504050405030502050205020501050105010500,0x512051205110510050f050f050e050e050d050c050b050a050a050905090508,0x51e051d051c051c051b051a0519051805170517051605160515051405140513,0x5290528052805270526052505240523052305230522052105210520051f051f,0x53605350534053305330532053205310530052f052e052d052d052c052b052a,0x5430542054105400540053f053f053e053d053c053b053a053a053905380537,0x54b054b054b054a054905490548054705470546054605460545054505440544,0x54e054e054e054e054e054e054e054e054e054d054d054c054c054c054c054b,0x5550554055405530553055205510550055005500550054f054f054f054f054e,0x55f055f055e055e055d055d055c055b055b055a055905580558055705560556,0x5680568056705660565056405640563056305620562056105610560056001eb,0x57405740573057205720571037e0570056f056e056d056c056c056b056a0569,0x57e057e057d057c057c057b057b057b057b057a057905790578057705760575,0x58b058a058a058905880588058705860585058405830582058105810580057f,0x59805970597059605960595059405930592059205910590058f058e058d058c,0x5a405a305a305a205a105a105a0059f059e059e059d059c059b059a05990598,0x5aa05a905a905a905a905a805a805a705a705a605a605a605a505a505a505a4,0x3a303a303a303a303a303a203a203a203a203a203a205aa05aa05aa05aa05aa,0x193019201910191019003a803a803a703a703a603a603a503a503a503a403a3,0x5b205b105b105b005b005af05ae05ad05ac05ab05ab01960196019501940193,0x5be05bd05bc05bc05bb05ba05b905b805b705b605b505b505b405b405b305b2,0x5c805c705c605c6057b057b05c505c405c305c305c205c105c005c005bf05bf,0x5d205d205d105d105d005cf05cf05ce05cd05cd05cc05cb05cb05ca05c905c9,0x5dd05dc05db05db05da05da05d905d905d805d805d705d605d505d405d405d3,0x5e605e505e405e405e405e305e305e205e205e105e005e005df05df05de05de,0x5ef05ee05ee05ed05ec05eb05eb05eb05ea05ea05e905e805e805e705e605e6,0x5f605f505f405f405f405f305f305f205f205f205f205f105f105f005f005f0,0x5fd05fd05fc05fc05fc05fb05fb05fb05fa05f905f905f805f805f705f605f6,0x605060406030603060206020601060106000600060005ff05ff05fe05fe05fe,0x60f060f060e060d060d060c060b060b060a060a060906080607060606060605,0x52205220523052306140614061306120611052805290529052b052c0610052d,0x620061f061f061e061d061c061b061a061a06190618051e0617061605200615,0x62d062c062b062b062a062a0629062806270626062506240623062206210621,0x6370636063506350635063406340634063306320631063106300630062f062e,0x63d063c063b063b063b063b063b063b063a0639063a06390638063806380638,0x6420641064006400640063f063f063f063f063e063e063e063d063d063d063d,0x64c064b064b064a064906490648064706470646064506450644064406440643,0x6550655065406540653065200e400e400e3065106510650064f064e064e064d,0x65f065e065d065d065c065c065b065a065a0659065906580657065706560656,0x46b046b0669066906680667066606650664066306630662066106610660065f]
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

def localPhase3 : Phase := ⟨109,37,384,16⟩
def refs3 : Array ℕ := #[0x66f066e004e066d066c00500050066b00520052066a005500560056005702cb,0x67806770676067606750042067400440673067200470671004900490670004c,0x67e067e067e008e008e067d067d067d067c067c067b067b0496067a04980679,0x683068306820682068206820681068106810681068006800680067f067f067f,0x684068506850685068506850685068506850685068406840684068406840684,0x689068806880687068106860686068606820683068306830683068306840684,0x693069206910690068f068f068e068e068d068c068c068b068b068b068a068a,0x6a0069f069e069d069c069b069a069906980698069706970696069606950694,0x6ad06ac06ab06aa06a906a906a806a706a706a606a506a506a406a306a206a1,0x2b202b102b102b002af02ae02ad02ac02ac02ab02aa02aa02a906af06ae06ae,0x6d006c006b006a006a00690068006800670067006600650065006400630063,0x76007600750074007400730073007300720072007100710070006f006e006d,0x4b000800080007f007e007e007d007d007c007b007b007a0079007900780077,0x2b302b304b404b404b404b304b304b304b204b204b204b104b104b104b004b0,0x4b502b802b702b702b702b702b602b602b502b502b502b502b402b402b302b3,0x390039003800380037003700360036003604b704b704b604b604b604b504b5,0x4c304c204c106b306b206b106b004bd04bc04bc04bb04ba04b904b9003b04b8,0x6b404cf04ce04cd04cc04cb04ca04ca04c904c804c804c704c604c504c404c4,0x4d804d804d704d704d604d504d404d404d306b906b806b806b706b706b606b5,0x4e404e304e204e204e104e106be06bd06bd06bc06bb06bb06ba04db04da04d9,0x4ec06c306c306c206c206c106c106c006c006bf06bf04e604e604e504e504e4,0x4f406c806c706c706c706c606c606c606c506c406c404ee04ed04ed04ec04ec,0x6cd06cd06cc06cc06cb06cb06cb06ca06ca06ca06c904f504f504f504f404f4,0x6d206d106d106d106d006d006d006cf06cf06ce06ce04fc04fb04fb04fb06cd,0x507050706d906d906d806d706d606d606d506d406d406d406d30501050106d2,0x6e206e206e1051106e006e006df06df06de06dd06dc06db06db06da06da0508,0x6ed06ec06eb06eb06ea051b06e906e806e706e706e606e606e506e406e406e3,0x6f906f806f806f706f606f506f406f306f306f206f106f006f006ef06ee06ee,0x7060705070407030703070207020701070006ff06fe06fd06fd06fc06fb06fa,0x7130712071107100710070f070f070e070d070c070b070a070a070907080707,0x71b071b071b071a071907190718071807180717071707160715071507140714,0x71d071d071d071d071d054f054f054f054f071c071c071c071c071c071c071b,0x723072207220721072107210720071f071f071e071e071d071d071d071d071d,0x72f072f072e072d072c072c072b072a072a0729072807270727072607250724,0x738073807370736073507340734073307330732073207310731073007300179,0x7440744058207430743074207410740073f073e073d073c073c073b073a0739,0x74a074a0749074807480747074707470747057c057d057d057e057f07460745,0x75707560756075507540753075207510750074f074e074e074d074d074c074b,0x76307620762076107610760075f075e075d075d075c075b075a075907580758,0x5a405a305a305a205a105a105a0059f059e059e059d059d0766076507640763,0x3a103a003a003a003a005a805a805a705a705a605a605a605a505a505a505a4,0x18a076807680768076807670767076707670767076703a103a103a103a103a1,0x7710770076f076f076e076d076d076c076c076b076b076a076a076a0769018a,0x77c077b077b077a077a07790778077707760775077507740774077307720771,0x787078607850785078407840783078207810780077f077f077e077e077d077c,0x79207910790079003730373078f078e078d078d078c078b078a078907880788,0x79c079c079b079b079a07990799079807970797079607950795079407930793,0x7a707a607a507a507a407a407a307a307a207a207a107a0079f079e079e079d,0x7b007af07ae07ae07ae07ad07ad07ac07ac07ab07aa07aa07a907a907a807a8,0x7b807b807b807b707b607b507b507b507b407b407b307b207b207b107b007b0,0x7c107c007bf07be07be07bd07bd07bc07bc07bc07bc07bb07bb07ba07ba07b9,0x7c807c807c707c707c707c607c607c507c407c407c407c307c307c207c107c1,0x7d007cf07ce07ce07cd07cd07cc07cc07cb07cb07cb07ca07ca07c907c907c9,0x7d803270328032a032a07d707d607d607d507d507d407d307d207d107d107d0,0x7e107e107e0031c031d031d031f032007df07de07dd07dd07dc07db07da07d9,0x7ef07ee07ee07ed07ec07eb07ea07e907e907e807e707e607e507e407e307e2,0x7fc07fb07fa07fa07f907f807f707f607f507f407f307f207f107f107f007f0,0x80408040803080308030802080208020801080007ff07ff07fe07fe07fd07fd,0x80b080a08090809080908080808080808070806080708060805080508050805,0x8100810080f080e080e080d080d080d080d080c080c080c080b080b080b080b,0x81a081908190818081708170816081508150814081308130812081208120811,0x82508250824082408230822082108210820081f081f081e081d081c081c081b,0x82f082e082d082d082c082c082b082a082a0829082908280827082708260826,0x2cb02cb0838083808370836083508350834083308330832083108310830082f]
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

def localPhase4 : Phase := ⟨109,37,400,16⟩
def refs4 : Array ℕ := #[0x66f066e004e066d066c00500050066b00520052066a00550056005600570058,0x8410840083f083f083e049c083d049e083c083b04a1083a04a304a30839004c,0x67e067e067e008e008e067d067d067d067c067c067b067b0496067a04980842,0x683068306820682068206820681068106810681068006800680067f067f067f,0x844084308430685068506850685068506850685068406840684068406840684,0x689068806880688084808470847084708460845084508450845084508440844,0x693069206910690068f068f068e068e068d068c068c068b068b068b068a068a,0x6a0069f069e069d069c069b069a069906980698069706970696069606950694,0x2a702a602a502a402a302a302a202a102a102a0029f029f029e06a306a206a1,0x2b202b102b102b002af02ae02ad02ac02ac02ab02aa02aa02a902a902a802a8,0x6d006c006b006a006a00690068006800670067006600650065006400630063,0x4a5007600750074007400730073007300720072007100710070006f006e006d,0x4b004af04af04ae04ad04ad04ac04ac04ab04aa04aa04a904a804a804a704a6,0x84902b304b404b404b404b304b304b304b204b204b204b104b104b104b004b0,0x4b504b5084d084d084d084d084c084c084b084b084b084b084a084a08490849,0x8500850084f084f084e084e02870036003604b704b704b604b604b604b504b5,0x85704c204c106b306b206b106b006b008560856085508540853085308520851,0x6b406b4086208610860085f085e085e085d085c085c085b085a085908580858,0x86908690868086808670866086508650864086302650265026606b706b606b5,0x87308720871087108700870086f086e086e086d086c06bb06ba06ba086b086a,0x87b087a087a0879087908780878087708770876087608750875087408740873,0x8820881088008800880087f087f087f087e087d087d06c4087c087c087b087b,0x888088808870887088608860886088508850885088408830883088308820882,0x88f088e088e088e088d088d088d088c088c088b088b088b088a088908890888,0x89808980897089608950894089308930892089108910891089008900890088f,0x8a308a308a208a208a108a0089f089f089e089d089c089b089b089a089a0899,0x41808ae08ad08ad08ac08ac08ab08aa08a908a808a708a708a608a508a508a4,0x8b2040c040c040e040f08b10410041104110411041208b008b0041508af08af,0x8ba08b908b808b708b708b608b6040408b50405040604070407040908b408b3,0x8c708c608c508c408c408c308c308c208c108c008bf08be08be08bd08bc08bb,0x8d008d008d008cf08ce08cd08cc08cc08cc08cb08cb08cb08ca08ca08c908c8,0x8d208d208d208d208d208d208d208d208d208d108d108d108d108d108d108d0,0x8d808d708d708d608d608d608d508d408d408d408d408d308d308d308d308d2,0x8e208e208e108e108e008e008df08de08de08dd08dc08db08db08da08d908d9,0x8ec08ec08eb08ea08e908e808e808e708e708e608e608e508e508e408e408e3,0x8f708f7058308f608f608f5058708f408f308f208f108f008f008ef08ee08ed,0x900090008ff08fe08fe03bb03bb03bb03bb08fd08fc08fc08fb08fa08f908f8,0x90d090c090c090b090a090a0909090809070906090509040903090309020901,0x76307620762076107610760075f075e075d075d075c09110910090f090e090e,0x915091409140913091205a105a0059f059e059e059d059d0766076507640763,0x9190918091809180918039f039f039e039e039d039d09170916091609160915,0x91b091b091b091b091b091a091a018901890189018909190919091909190919,0x924092309220922092109200920091f091f091e091e091d091d091d091c091b,0x92f092e092e092d092d092c092b092a09290928092809270927092609250924,0x93b093a0939093909380938093709360935093409330933093209310930092f,0x946094509440944094309430942094109400940093f093e093d093d093c093c,0x9510950094f094f094e094d094d094c094b094b094a09490949094809470947,0x95b095b095a095a095909580957095709560956095509550954095309530952,0x965096409630963096309620962096109610960095f095e095d095d095c095c,0x96e096e096e096d096c096b096b096b096a096a096909680968096709660965,0x975097409730973097309720972097109710971097109700970096f096f096f,0x97b097b097a097a097a09790979097909780978097809770977097609750975,0x98309820981098109800980097f097f097e097e097e097d097d097c097c097c,0x10b010b010c098b098b098a0989098909880988098709860985098409840983,0xff00ff010001000101099209910990098f098e098d098d01080109098c010a,0x99f099e099e099d099c099b099a099909990998099709960995099400fd0993,0x9ab09aa09a909a909a807f909a709a609a509a409a309a209a109a109a009a0,0x9b309b309b209b209b209b109b109b109b009af09ae09ae09ad09ad09ac09ac,0x9b909b809b70809080908090809080909b609b509b609b509b409b409b409b4,0x8100810080f080f080f09bb09bb09bb09bb09ba09ba09ba09b909b909b909b9,0x9c409c309c309c209c109c109c009bf09bf09be09bd09bd09bc09bc09bc0811,0x9cb09cb09ca09ca09c909c809c709c709c6081f081f081e081d081c081c09c5,0x82f082e082d082d082c082c082b082a082a09cf09cf09ce09cd09cd09cc09cc,0x58005800590059005a005b005c005c005d09d309d309d209d109d109d0082f]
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

def localPhase5 : Phase := ⟨109,37,416,16⟩
def refs5 : Array ℕ := #[0x9d909d8029f09d709d602a102a109d502a302a309d402a602a702a702a80058,0x8410840083f083f083e049c083d049e083c083b04a1083a04a304a30839029d,0x67e067e067e008e008e067d067d067d067c067c067b067b0496067a04980842,0x845084508460682068206820681068106810681068006800680067f067f067f,0x844084308430843084308430843084308430843084408440844084408440844,0x689068806880688084808470847084708460845084508450845084508440844,0x693069206910690068f068f068e068e068d068c068c068b068b068b068a068a,0x4a304a204a104a0049f049e049d049c049b049b049a049a0499069606950694,0x2a702a602a502a402a302a302a202a102a102a0029f029f029e029d029c04a4,0x2b202b102b102b002af02ae02ad02ac02ac02ab02aa02aa02a902a902a802a8,0x9da006c006b006a006a00690068006800670067006600650065006400630063,0x4a504a509e209e109e109e009e009e009df09df09de09de09dd09dc09db09da,0x9e304af04af04ae04ad04ad04ac04ac04ab04aa04aa04a904a804a804a704a6,0x849084909e709e709e709e609e609e609e509e509e509e409e409e409e309e3,0x9ea09ea09e909e909e909e909e8084c084b084b084b084b084a084a08490849,0x9ed0850084f084f084e084e02870287028709ec09ec09eb09eb09eb09ea09ea,0x85709f909f809f709f609f509f409f409f309f309f209f109f009f009ef09ee,0xa030a030a020a010a0009ff09fe09fe09fd09fc09fc09fb09fa085908580858,0xa0c0a0c0a0b0a0b0a0a0a090a080a080a070a0600000265026602660a050a04,0xa170a160a150a150a140a140a130a120a120a110a10086c0a0f0a0f0a0e0a0d,0xa1f0a1e0a1e0a1d0a1d0a1c0a1c0a1b0a1b0a1a0a1a0a190a190a180a180a17,0xa260a250a240a240a240a230a230a230a220a210a21087d0a200a200a1f0a1f,0xa2d0a2d0a2c0a2c0a2b0a2b0a2b0a2a0a2a0a2a0a290a280a280a270a260a26,0xa340a330a330a320a310a310a310a300a300a2f0a2f0a2f0a2e0a2e0a2e0a2d,0xa3c0a3c0a3b0a3b0a3a0a390a380a380a370a360a360a360a350a350a350a34,0xa460a460a450a450a440a440a430a430a420a410a400a3f0a3f0a3e0a3e0a3d,0xa510a500a4f0a4f0a4e0a4e0a4d0a4c0a4b0a4b0a4a0a4a0a490a480a480a47,0xa5c0a5b0a5b0a5a0a590a580a570a560a560a560a550a540a540a530a520a52,0xa680a670a660a650a650a640a640a630a620a6101fd0a600a600a5f0a5e0a5d,0xa750a740a730a720a720a710a710a700a6f0a6e0a6d0a6c0a6c0a6b0a6a0a69,0xa7c0a7c0a7c0a7b0a7a0a7a0a790a790a790a780a780a780a770a770a760a76,0xa7e0a7e0a7e08d308d308d308d308d308d30a7d0a7d0a7d0a7d0a7d0a7d0a7c,0xa840a830a830a820a820a820a810a800a800a7f0a7f0a7e0a7e0a7e0a7e0a7e,0xa8f0a8f0a8e0a8e0a8d0a8c0a8b0a8a0a8a0a890a880a870a8701830a860a85,0xa980a980a970a960a950a940a940a930a930a920a920a910a910a900a900392,0xaa30aa309040aa20aa20aa107520aa00a9f0a9e0a9d0a9c0a9c0a9b0a9a0a99,0xaa80aa80aa60aa70aa701b101b101b101b10aa70aa608ff090009010aa50aa4,0x90d090c090c090b090a090a0909090809070906090509050aab0aab0aaa0aa9,0x59805970597059605960760075f075e075d075d075c09110910090f090e090e,0x39b0ab20ab20ab10ab00ab00aaf0aae0aad0aad0aac059c059b059a05990598,0x18801870187018701870ab60ab60ab50ab50ab40ab40ab40ab30ab30ab3039b,0xab90ab80ab80ab80ab80ab70ab70ab70ab70ab70ab701880188018801880188,0xac20ac10ac00ac00abf0abe0abe0abd0abd0abc0abc0abb0abb0abb0aba0ab9,0xacd0acc0acc0acb0acb0aca0ac90ac80ac70ac60ac60ac50ac50ac40ac30ac2,0xad80ad70ad60ad60ad50ad50ad40ad30ad20ad10ad00ad00acf0acf0ace0acd,0xae20ae10ae00ae0015a015a0adf0ade0add0add0adc0adb0ada0ada0ad90ad9,0xaec0aec0aeb0aeb0aea0ae90ae90ae80ae70ae70ae60ae50ae50ae40ae30ae3,0xaf60af60af50af50af40af40af30af30af20af20af10af00aef0aee0aee0aed,0xb010b000aff0afe0afe0afd0afd0afc0afc0afb0afa0afa0af90af90af80af7,0xb0a0b0a0b0a0b090b080b070b070b060b050b050b040b030b030b020b010b01,0xb110b100b0f0b0f0b0f0b0e0b0e0b0d0b0d0b0d0b0d0b0c0b0c0b0b0b0b0b0b,0xb180b170b160b160b160b150b150b150b140b140b140b130b130b120b110b11,0xb210b200b1f0b1e0b1d0b1d0b1c0b1c0b1b0b1b0b1b0b1a0b1a0b190b190b19,0xb2b0b2b0b2a0b290b290b280b270b270b260b260b250b240b230b220b220b21,0xb320b32026402640b310101010301040b300105010601060b2f0b2e0b2d0b2c,0xb3f0b3e0b3e0b3d0b3c0b3b0b3a0b390b390b380b3700fa0b360b350b340b33,0xb4b0b4a0b490b490b4809a80b470b460b450b440b430b420b410b410b400b40,0xb520b52002409b209b20b510b510b510b500b4f0b4e0b4e0b4d0b4d0b4c0b4c,0x9b909b809b709b709b709b709b709b70b550b540b550b540b530b530b530b53,0xb5a0b5a0b590b590b590b580b580b580b580b570b570b570b560b560b5609b9,0xb610b600b600b5f0b5e0b5e0b5d0b5c0b5c09be09bd09bd09bc09bc09bc0b5b,0x9cb09cb09ca09ca09c909c809c709c709c60b660b660b650b640b630b630b62,0xb700b6f0b6e0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b680b6709cc,0x58005800590059005a005b005c005c005d09d309d309d209d109d109d00b70]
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

def localPhase6 : Phase := ⟨109,37,432,16⟩
def refs6 : Array ℕ := #[0x9d909d8029f09d709d602a102a109d502a302a309d402a602a702a702a802a9,0x8410840083f083f083e049c083d049e083c083b04a1083a04a304a30839029d,0xb710b710b71008e008e067d067d067d067c067c067b067b0496067a04980842,0x8450845084608460846084608480848084808480689068906890b720b720b72,0x844084308430843084308430843084308430843084408440844084408440844,0x689068806880688084808470847084708460845084508450845084508440844,0x49604950494009100900090008f008f008e0493049304920492068b068a068a,0x4a304a204a104a0049f049e049d049c049b049b049a049a0499049904980497,0x2a702a602a502a402a302a302a202a102a102a0029f029f029e029d029c04a4,0x6102b102b102b002af02ae02ad02ac02ac02ab02aa02aa02a902a902a802a8,0x9da0b7b0b7a0b790b790b780b770b770b760b760b750b740b740b7300620062,0xb7c04a509e209e109e109e009e009e009df09df09de09de09dd09dc09db09da,0x9e30b850b850b5d0b840b840b830b830b820b810b810b800b7f0b7f0b7e0b7d,0xb580b580b590b590b590b5a0b5a09e609e509e509e509e409e409e409e309e3,0xb8709ea09e909e909e909e909e809e80b860b860b860b860b570b570b580b58,0x9ed09ed0b8b0b8b0b8a0b8a0023002300230b890b890b880b880b880b870b87,0xb930b920b910b900b8f0b8e0b8d0b8d0b480b480b8c0b490b4a09f009ef09ee,0xb9c0b9c0b9b0b9a0b990b980b970b970b960b3d0b3d09fb09fa0b950b940b94,0xba40ba40ba30ba30ba20ba10ba00ba00b310b9f02640000000100010b9e0b9d,0xbaf0bae0bad0bad0bac0bac0bab0baa0baa0ba90ba80a100ba70ba70ba60ba5,0xbb70bb60bb60bb50bb50bb40bb40bb30bb30bb20bb20bb10bb10bb00bb00baf,0xbbf0bbe0bbd0bbd0bbd0bbc0bbc0bbc0bbb0bba0bba0bba0bb90bb80bb70bb7,0xb0e0b0e0b0f0bc50bc40bc40bc40bc30bc30bc30bc20bc10bc10bc10bc00bbf,0xbcb0bca0bca0bca0bc90bc80bc80bc70bc70bc60bc60bc60b0d0b0d0b0d0b0e,0xbd30bd30bd20bd20bd10bd00bcf0bcf0bce0bcd0bcd0bcd0bcc0bcc0bcc0bcb,0xbde0bdd0bdc0bdc0bdb0bdb0bda0bda0bd90bd80bd70bd60bd60bd50bd50bd4,0x20f0be90be80be80be70be60be50be40be30be30be20be20be10be00be00bdf,0x20202030203020502060bee02070bed0bed0bed0bec0beb0beb020c0bea0bea,0xbf80bf70bf60bf50bf50bf40bf401fa0bf301fb01fc0bf20bf20bf10bf00bef,0xc050c040c030c020c020c010c010c000bff0bfe0bfd0bfc0bfc0bfb0bfa0bf9,0xc0d0c0d0c0d0c0c0c0b0c0b0c0a0c0a0c0a0c090c090c090c080c080c070c06,0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0e0c0e0c0e0c0e0c0e0c0e0c0d,0xc150c140c140c130c130c120c110c100c100c100c100ab70ab70ab70ab70c0f,0xc1f0c1f0c1e0c1e0c1d0c1d0c1c0c1b0c1b0c1a0c190c180c180c170c160c16,0xc290c290c280c270c260c250c250c240c240c230c230c220c220c210c210c20,0xc330c3309050c320c320c3109090c300c2f090b0c2e0c2d0c2d0c2c0c2b0c2a,0xaa80aa80aa60aa70aa701b101b101b101b10aa70aa60aa60aa80aa90c350c34,0x7570756075607550754090a0909090809070906090509050aab0aab0aaa0aa9,0xc380c370c370c360c36059505940593059205920591075b075a075907580758,0xc3f0c3e0c3e0c3d0c3c0c3c0c3b039603950395039403940c200c3a0c390c38,0xa800c410c410c410c410186018601850185018401840c400c170c170c170c3f,0xc0e0c0e0c0e0c0e0c0e0a7e0a7e0c0f0c0f0c0f0c0f0a800a800a800a800a80,0xc460c450c090c090c440c0a0c0a0c0b0c0b0c0c0c0c0c430c430c0d0c420c0e,0xbfb0bfc0bfc0bfe0bfe0c490c480c010c470c020c020c040c040c050c060c46,0x1ff0bf201fc01fc0bf30bf30c4d0bf40c4c0c4b0c4a0bf60bf80bf80bfa0bfb,0x20c0beb020a020a02090bed0c4e020702060206020402030202020202010201,0xc520c520be20be20c510c500c500be50be60be60c4f0be90be9020f0bea0bea,0xc5c0c5c0c5b0c5a0c590c590c580c580c570c570c560c560c550c540c540c53,0xc650c640c630c630c630c620c620c610c610c600c5f0c5f0c5e0c5e0c5d0c5d,0xc6d0c6d0c6d0c6c0c6b0c6a0c6a0c6a0c690c690c680c670c670c660c650c65,0xc710c700bc50bc50bc50c6f0c6f0a2e0a2e0a2e0a2e0a2f0a2f0c6e0c6e0c6e,0xc780c780c770c760c760c750c750c750c740c740c740c730c730c720c710c71,0xc810c800c7f0c7f0c7e0c7d0c7c0c7c0c7b0c7b0c7b0c7a0c7a0c790c790c79,0xba70ba70c880c870c870c860c850c850bac0bac0c840c830bae0c820c820c81,0x10001000000000a070b310ba00c8a0ba10ba20ba30ba30ba40c890ba50ba6,0xb9509fb09fb09fc0c8d0b960b970b980b980b9a0b9b0c8c0b9c0c8b0b9d0b9e,0xc9009f009f10b490b480b480c8f0b8d0b8e0c8e0b900b910b930b930b940b94,0xb520b520024002400240c940c940c940c930b8a0c920c920c910c9109ee09ee,0xb560c990c980c980c980c980c980c980c970c960c970c960c950c950c950b53,0x9e609e609e709e709e708490849084908490b570b570b570b560b560b560b56,0xb610b600b600b5f0b5e0b5e0b5d0b5c0b5c0c9d0c9c0c9c0c9b0c9b0c9b0c9a,0xca70ca70ca60ca60ca50ca40ca30ca30ca20ca10ca10ca00c9f0c9e0c9e0b62,0xb700b6f0b6e0b6e0b6d0b6d0b6c0b6b0b6b0b6a0b6a0b690b680b680b670b67,0x2a902a902aa02aa02ab02ac02ad02ad02ae0cab0cab0caa0ca90ca90ca80b70]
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

def localPhase7 : Phase := ⟨109,37,448,16⟩
def refs7 : Array ℕ := #[0x9d909d8029f09d709d602a102a109d502a302a309d402a602a702a702a802a9,0xcae0cad0cac083f083e049c083d049e083c083b04a1083a04a304a30839029d,0xb710b710b71068d068d0cb30cb30cb30cb20cb20cb10cb106930cb006950caf,0x8450845084608460846084608480848084808480689068906890b720b720b72,0x844084308430843084308430843084308430843084408440844084408440844,0x680068706870687068106860686068606820683068306830683084508440844,0x49604950494009100900090008f008f008e0493049304920492049204910491,0x4a304a204a104a0049f049e049d049c049b049b049a049a0499049904980497,0x5602a602a502a402a302a302a202a102a102a0029f029f029e029d029c04a4,0x6100600060005f005e005d005c005b005b005a005900590058005800570057,0xcb40b7b0b7a0b790b790b780b770b770b760b760b750b740b740b7300620062,0xb7c0b7c0cbc0cbb0cbb0cba0cba0cba0cb90cb90cb80cb80cb70cb60cb50cb4,0xcc00cbf0cbf09c00cbe0cbe0cbd0b830b820b810b810b800b7f0b7f0b7e0b7d,0x9bb0b580b590b590b590b5a0b5a0b5a0cc20cc20cc20cc10cc10cc10cc00cc0,0xb870b870cc50cc50cc50cc50cc40cc40cc30cc30cc30cc309ba09ba09bb09bb,0xcca0cca0cc90cc90b4f0b4f0cc80cc80cc80cc70cc70cc60cc60b880b870b87,0xb410cce0b420b430ccd0b450b460b4609a809a80ccc0b490b4a0b4a0ccb0b4c,0xb360b360b370b380cd00b390b3a0b3a0b3b099d099d0b3e0ccf0b3f0b400b40,0xb2f0b2f0106010601050b300103010301010cd1010002640b320b320b330b34,0xcd30b23011201120b260b260110010f010f0cd2010d0ba80b2b0b2b0b2c0b2d,0xcdb0cda0cda0cd90cd90cd80cd80cd70cd70cd60cd60cd50cd50cd40cd40cd3,0xce40ce30ce20ce10ce10ce00ce00ce00cdf0cde0cde0cde0cdd0cdd0cdc0cdb,0x9720972097309730ce90ce80ce80ce70ce70ce70ce60ce50ce50ce50ce40ce4,0xcee0ced0ced0ced0cec0cec0cec0ceb0ceb0b0c0b0c0b0c0cea0cea0cea0972,0xcf80cf70cf60cf60cf50cf40cf30cf30cf20cf10cf10cf10cf00cef0cef0cee,0xd030d030d020d020d010d000cff0cff0cfe0cfd0cfc0cfb0cfb0cfa0cfa0cf9,0xae40ae50d0a0d0a0ae70ae70ae80d090d080d080d070aeb0d060d050d050d04,0xada0adb0adb0d0f0d0e0d0d0ade015a015a015a0ae00ae10ae10d0c0d0b0ae3,0xacf0d150ad00ad10ad10ad30ad30d140d130d120ad60ad70ad70d110ad90d10,0xac40d1b0d1a0ac60ac60ac80ac80ac90aca0acb0d190acc0acc0d180d170d16,0xabb0abb0abb0abc0abd0abd0d1c0d1c0d1c0ac00ac00ac00ac20ac20ac30ac3,0x91a091a091a091a091a0ab70ab70ab70ab70ab80ab80ab80ab80ab80ab80abb,0xd1f0ab50ab50d1e0d1e0d1e0d1d0919091901880188091a091a091a091a091a,0xd2a0d2a0d290d290d280d270d260d250d250d240d230d220d22039c0d210d20,0xd330d330d320d310d300d2f0d2f0d2e0d2e0d2d0d2d0d2c0d2c0d2b0d2b059b,0xc330c3309050c320c320c3109090c300c2f090b0c2e0d370d370d360d350d34,0x900090008ff08fe08fe01b101b101b101b10aa70aa60aa60aa80aa90c350c34,0x58b0d380d380a9e07530753075207510750074f074e09040903090309020901,0x38f038e038e038d038d0d400d3f0d3e0d3d0d3d0d3c0d3b0d3a0d39058c058c,0x1820d470d470d460d450d450d440d430d420d420d410393039203910390038f,0xa7f0d4b0d4b0d4b0d4b0d4a0d4a0a830a830d490d490d490d480d480d480182,0xd4c0a7d0a7d0a7d0a7d08d308d308d308d308d308d308d408d40a7f0a7f0a7f,0xa770d500a780a780d4f0d4e0d4e0a7a0a7a0a7b0a7b0a7c0a7c0a7c0d4d0d4c,0xd530a6c0a6c0a6e0a6e0a6f0a700a710d520d510d510a740a740a750a760a77,0xd590a600d580d580d570a620d560a640d550a650a660a660a680a680d540d53,0xa530a540a550a550a560a560d5c0a570d5b0d5b0d5a0a5b0a5c0a5c0a5e0a5e,0xd630d630d620a4a0d610d600d600a4d0a4e0a4e0d5f0a500a500d5e0d5d0a52,0xd6d0d6d0d6c0d6c0d6b0d6b0d6a0d690d680d680d670d670d660d650d650d64,0xd770d760d750d750d750d740d740d730d730d720d710d700d6f0d6f0d6e0d6e,0xd800d7f0d7f0d7e0d7d0d7c0d7c0d7c0d7b0d7b0d7a0d790d790d780d770d77,0xd830d8208870a2c0a2c0a2d0a2d088a088a088a088a088b088b0d810d810d81,0xd890d890d880d880d880d870d870d870d860d860d860d850d850d840d830d83,0xd910d900d8f0d8f0d8e0c7e0d8d0d8d0d8c0d8c0d8c0d8b0d8b0d8a0d8a0d8a,0xa0f0a0f0d980d970d970d960d950d950a140a140d940d930a160d920d920d91,0x26602660265026508640a070a080d9a0a090a0a0a0b0a0b0a0c0d990a0d0a0e,0x859085b085b09fc0c8d09fd09fe09ff09ff0a010a020d9c0a030d9b0a040a05,0xc9009f009f109f109f309f30d9e09f409f50d9d09f709f80857085708580858,0xda30da30288028802880da20da20da20da1084e0da00da00d9f0d9f085109ee,0xda70da60da50da50da50da50da50da50da40c960c970c960c950c950c950c95,0x9e609e609e709e709e70849084908490849084a084a084a0da70da70da70da7,0xdaf0dae0dae0dad0dac0dac04ae0dab0dab0daa0da90da90da80da80da80c9a,0xca70ca70ca60ca60ca50ca40ca30ca30ca20ca10ca10ca00c9f0c9e0c9e0db0,0xdba0db90db80db80db70db70db60db50db50db40db40db30db20db20db10b67,0x2a902a902aa02aa02ab02ac02ad02ad02ae0cab0cab0caa0ca90ca90ca80dba]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  by_cases hcut0 : γ ≤ ((400:ℝ)*(Real.pi/1024))
  · have hL0 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨hγ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((352:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨hL0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((320:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((288:ℝ)*(Real.pi/1024)) ((320:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase0 localHeights0
          244989 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((320:ℝ)*(Real.pi/1024)) ((352:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      by_cases hcut2 : γ ≤ ((384:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((352:ℝ)*(Real.pi/1024)) ((384:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((384:ℝ)*(Real.pi/1024)) ((400:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((432:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((416:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((400:ℝ)*(Real.pi/1024)) ((416:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((416:ℝ)*(Real.pi/1024)) ((432:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((448:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((432:ℝ)*(Real.pi/1024)) ((448:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((448:ℝ)*(Real.pi/1024)) ((464:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase7 localHeights7
          244989 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
