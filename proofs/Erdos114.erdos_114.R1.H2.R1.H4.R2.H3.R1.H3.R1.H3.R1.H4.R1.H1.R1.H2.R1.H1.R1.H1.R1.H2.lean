import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  | 0 => #[0x3f0b00,0x400c00,0xe000e400c01,0x190018400c02,0x230021400c03,0x2c0029400c04,0x350030400c05,0x3e0038400d06,0x460040410d06,0x4d0046410d07,0x55004b410d08,0x5c0050410d09,0x680059420d0a,0x6f005d420d0b,0x7a0065430d0c,0x7b0067430e0c,0x82006b430e0d,0x8c0071440e0e,0x920074440e0f,0x960077450e0f,0x9c0079450e10,0xa6007d460e11,0xac007f460e12,0xb10086470f12,0xba0089480f13,0xc0008a480f14,0xc2008b490f14,0xc8008c490f15,0xcb008d4a0f15,0xd1008e4a0f16,0xd9008f4b0f17,0xe400974c1018,0xec00984d1019,0xee00984e1019,0xf700994f101a,0xfe009950101b,0x10900a151111c,0x10b00a152111c,0x11100a152111d,0x11300a153111d,0x11500a154111d,0x11b00a154111e,0x11d00a555111e,0x12200a956121e,0x12800a956121f,0x12a00ad57121f,0x12b00b158121f,0x12f00b158131f,0x13000b559131f,0x12a00b559131e,0x12d00b859141e,0x12700b859141d,0x12500b858141d,0x11f00b758141c,0x11700b757141b,0x11a00be57151b,0x11300be57151a,0x11100bd56151a,0x10b00bd561519,0x10900bc551519,0x10300bc551518,0x10100bb541518,0xfb00ba541517,0xf900b9531517]
  | 1 => #[0xf400bd531616,0xec00ba521615,0xe300b7511614,0xe100b5501614,0xdb00b3501613,0xd200af4f1612,0xc900aa4e1611,0xc000a54d1610,0xb7009f4c160f,0xb800a14c170f,0xaf009b4b170e,0xa600944a170d,0x9f00904a170c,0x9c008d49170c,0x92008548170b,0x8b008148170a,0x88007d47170a,0x810078471709,0x76006f461708,0x6b0065451707,0x640060451706,0x5f005b441706,0x52004f431705,0x4b0049431804,0x3d003b421803,0x2b002b411802,0x240024411801,0x401800,0x3f1800,0x3e1800,0x3d1801,0x3d1802,0x3c1803,0x3b1903,0x3b1904,0x3a1905,0x3a1906,0x391906,0x391907,0x381908,0x381909,0x37190a,0x13000b36190b,0x30002636190c,0x20001735190c,0x38002d35190d,0x49003c35190e,0x5a004b351a0f,0x520043341a0f,0x60004f341a10,0x6d005a341a11,0x780063341a12,0x73005e331a12,0x7e0067331a13,0x89006f331a14,0x940077331a15,0x9e007f331a16,0xac0089341a17,0xb80092341b18,0xc20098341b19,0xc5009b351b19,0xce00a1351b1a,0xd700a6351b1b,0xdb00a9361b1b]
  | 2 => #[0xe300ae361b1c,0xe600b0371b1c,0xef00b4371b1d,0xf200b7381b1d,0xfe00bd391b1e,0x10300c23a1c1e,0x10500c43b1c1e,0x10e00c83b1c1f,0x11000ca3c1c1f,0x11300cb3d1c1f,0x11600cd3e1c1f,0x11800cf3f1c1f,0x11b00d0401c1f,0x11d00d2411c1f,0x11f00d3421c1f,0x12000d4431c1f,0x11800d1431c1e,0x11a00d3441c1e,0x11c00d4451c1e,0x11900d6461d1d,0x11b00d8471d1d,0x11300d5471d1c,0x11500d6481d1c,0x10d00d3481d1b,0x10700d1491d1a,0x10000ce491d19,0xfa00cc4a1d18,0xf300c94a1d17,0xec00c54a1d16,0xe400c14a1d15,0xdd00bd4a1d14,0xd600b94a1d13,0xce00b44a1d12,0xc400ad491d11,0xbd00a8491d10,0xb600a4491d0f,0xac009c481d0e,0xa50097481d0d,0x9e0091481d0c,0x9a008e471d0c,0x930089471d0b,0x8c0084471e0a,0x890080461e0a,0x81007a461e09,0x760070451e08,0x6e006a451e07,0x62005e441e06,0x550052431e05,0x4d004b431e04,0x3e003d421e03,0x2c002c411e02,0x240024411e01,0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3c1e02,0x3c1e03,0x3b1e03,0x3a1e04,0x391e05,0x381e06,0x371e07,0x361e08]
  | 3 => #[0x351e09,0x351e0a,0x341e0a,0x331e0b,0x321e0c,0x311e0d,0x120009301e0e,0x350029301e0f,0x27001b2f1e0f,0x3500272e1e10,0x4a003a2e1e11,0x4100312d1e11,0x4b003a2c1e12,0x5600422b1e13,0x6600502b1e14,0x5f004a2a1e14,0x680051291e15,0x710058281e16,0x800063281e17,0x7a005e271e17,0x880069271e18,0x830064261e18,0x90006f261e19,0x8b006a251e19,0x940070241e1a,0x9c0076231e1b,0xa8007f231e1c,0xa4007b221e1c,0xb10084221e1d,0xad0080211e1d,0xb90089211e1e,0xb50085201e1e,0xb20082201d1e,0xbe008a201d1f,0xc1008d211d1f,0xc50090221d1f,0xc90093231d1f,0xcc0096241d1f,0xc50092251d1e,0xc80095261d1e,0xcc0098271d1e,0xc40094281d1d,0xc80097291d1d,0xc100932a1d1c,0xc400962b1d1c,0xbd00932c1d1b,0xc100962d1d1b,0xb7008f2d1d1a,0xba00922e1d1a,0xb4008e2f1d19,0xb80092301d19,0xaf008b311c18,0xa90088321c17,0xad008b331c17,0xa30084331c16,0x9d0080341c15,0x97007d351c14,0x9b0081361c14,0x910079361c13,0x8b0076371c12,0x860073381c11,0x8b0077391c11,0x81006f391c10,0x7c006c3a1c0f]
  | 4 => #[0x7700693b1c0e,0x6d00613b1c0d,0x6200573b1c0c,0x68005e3c1c0c,0x5e00553c1c0b,0x5a00523d1c0a,0x4e00473d1b09,0x4b00463e1b08,0x40003b3e1b07,0x3300303e1b06,0x3300303f1b05,0x2500243f1b04,0x1400133f1b03,0x3f1b02,0x3f1b01,0x3f1b00,0x3e1b02,0x3e1b03,0x3e1a03,0x3d1a04,0x3d1a05,0x2300203d1a06,0x3c1a06,0x2500213c1a07,0x2800233b1a08,0x3a00333b1a09,0x3e00363a1a0a,0x43003a391a0b,0x510046391a0c,0x48003e381a0c,0x4e0042371a0d,0x5b004d371a0e,0x5f004f36190f,0x58004835190f,0x650053351910,0x6b0057341911,0x640051331911,0x71005b331912,0x6b0056321912,0x71005a311913,0x7d0063311914,0x78005e301914,0x7e00632f1915,0x8500672e1916,0x8c006b2d1917,0x8700672c1917,0x8f006c2c1818,0x8b00672b1818,0x92006c2a1819,0x8d0067291819,0x94006c28181a,0x9b007027181b,0x97006c26181b,0xa2007426181c,0x9e007025181c,0x9a006c24181c,0xa2007024171d,0x9d006c23171d,0x99006922171d,0xa5007022171e,0xa0006d21171e,0x9c006920171e,0xa8007120171f,0xa4006c20161f]
  | 5 => #[0x98006520161e,0x93006020151e,0x98006421151e,0x8c005b21151d,0x91005f22151d,0x84005722151c,0x85005623141c,0x78004d23141b,0x70004824141a,0x670043251419,0x6e0049261419,0x5f003e261418,0x660044271418,0x560038271417,0x590039281317,0x48002c281316,0x3e0025291315,0x33001d2a1314,0x3e00272b1314,0x2500132b1313,0x1200052c1312,0x2d1311,0xa00022e1211,0x2e1210,0x2f120f,0x30120f,0x30120e,0x31120d,0x32120c,0x33120b,0x34110a,0x35110a,0x351109,0x361108,0x371107,0x381106,0x391105,0x3a1104,0x3b1103,0x3c1103,0x3c1002,0x3d1001,0x3e1000,0x3f1000,0x401000,0xf000f401001,0x2a0029411002,0x31002f411003,0x3a0039420f03,0x41003e420f04,0x4e004a430f05,0x55004f430f06,0x610059440f07,0x67005e440f08,0x6d0062440f09,0x740066440f0a,0x770068450e0a,0x7d006b450e0b,0x83006f450e0c,0x8a0071450e0d,0x930077460e0e,0x990079460e0f,0x9f007b460e10,0xa30078460d11]
  | 6 => #[0xa9007a460d12,0xaf007b460d13,0xb2007a450d14,0xb8007b450d15,0xbb0075450c16,0xc10076450c17,0xbe0075440c17,0xc40076440c18,0xc80075430c19,0xc4006e430b19,0xc7006d420b1a,0xcd006e420b1b,0xca006d410b1b,0xd0006e410b1c,0xce006d400b1c,0xd0006d3f0b1d,0xcb00643f0a1d,0xc800643e0a1d,0xcb00633d0a1e,0xc800633c0a1e,0xc500623b0a1e,0xcb00623b0a1f,0xc100593a091f,0xbe005839091f,0xbb005738091f,0xb8005637091f,0xb4005536091f,0xad004c36081f,0xa9004b35081f,0xa6004a34081f,0xa2004833081f,0x93003e33071e,0x8f003c32071e,0x8b003a31071e,0x84003831071d,0x7f003630071d,0x6800272f061c,0x5f00242f061b,0x5800202e061b,0x4e001c2e061a,0x4200162e0619,0x32000d2e0519,0x1f00052e0518,0x2e0517,0x2e0516,0x2e0415,0x2f0414,0x2f0413,0x2f0412,0x300412,0x300411,0x310310,0x31030f,0x32030e,0x32030d,0x33030c,0x33020c,0x34020b,0x35020a,0x360209,0x360208,0x370207,0x380206,0x390105]
  | 7 => #[0x3a0104,0x3b0103,0x3c0103,0x3c0102,0x3d0101,0x3e0100,0x3f0100,0x3f0000,0x400000,0x240024410001,0x240024410002,0x330033420003,0x3e003e430003,0x3e003e430004,0x480048440005,0x500050450006,0x580058460007,0x5f005f470008,0x5f005f470009,0x66006648000a,0x6c006c49000a,0x6c006c49000b,0x7200724a000c,0x7800784b000c,0x7800784b000d,0x7d007d4c000e,0x7d007d4c000f,0x8200824d000f,0x8700874e0010,0x8700874e0011,0x8c008c4f0011,0x8c008c4f0012,0x900090500012,0x900090500013,0x950095510014,0x990099520015,0x9d009d530016,0x9d009d530017,0xa100a1540018,0xa100a1540019,0xa500a5550019,0xa500a555011a,0xa900a956011b,0xa900a956011c,0xa900a956011d,0xa900a956021d,0xa900a956021e,0xa900a956021f,0xb100a956031f,0xb000a555031f,0xc600a154041f,0xc5009d53041f,0xc4009952041f,0xc3009551041f,0xcf009551051e,0xcd009050051e,0xcc008c4f051e,0xc700874e051d,0xcf00824d061d,0xca007d4c061c,0xc800784b061c,0xc500784b061b,0xc200724a061b,0xbf00724a061a]
  | 8 => #[0xc3006c49071a,0xbf006c490719,0xbd0066480719,0xb6005f470718,0xaf0058460717,0xa70050450716,0xa70054450815,0xa40054440815,0x9f0054440814,0x9c0053430814,0x960053430813,0x8e0052420812,0x8b0059420911,0x880057410911,0x820056410910,0x7c005541090f,0x77005240090f,0x71005040090e,0x6b004e40090d,0x64004b40090c,0x60004a3f0a0c,0x5900463f0a0b,0x5100413f0a0a,0x49003c3f0a09,0x4100363f0a08,0x3800303f0a07,0x2f00283f0a06,0x2500213f0b05,0x1800153f0b04,0x3f0b03,0x3f0b02,0x3f0b01,0x3f0e00,0x400e00,0xf000f400f01,0x1a0019400f02,0x250023400f03,0x2e002b400f04,0x370033400f05,0x40003b400f06,0x480042410f06,0x4f0048410f07,0x58004f411008,0x5f0055411009,0x6c005f42100a,0x73006442100b,0x7e006c43100c,0x85007043100d,0x8f007744100e,0x98007e44110f,0x9b008145110f,0xa20084451110,0xab0089461111,0xb5008e471112,0xbe0092481113,0xc40094481114,0xc70096491114,0xcd0097491115,0xd2009d4a1215,0xd8009f4a1216,0xe100a14b1217,0xe300a24c1217,0xe900a34c1218,0xeb00a44d1218]
  | 9 => #[0xf200a54d1219,0xf400a64e1219,0xf600a64f1219,0xff00ad4f131a,0x10100ae50131a,0x10700ae50131b,0x10900af51131b,0x10f00af51131c,0x11100af52131c,0x11900b053131d,0x11b00b054131d,0x11e00b754141d,0x12600b755141e,0x12800b756141e,0x12a00b757141e,0x13000b857141f,0x13200b858141f,0x13300b859141f,0x13600bf59151f,0x13800bf5a151f,0x13b00c65a161f,0x13600c65b161e,0x13500c65a161e,0x12e00c55a161d,0x12800c55a161c,0x12600c559161c,0x12800cb59171c,0x12200cb59171b,0x11a00ca58171a,0x11100c8571719,0x10900c7561718,0x10100c5551717,0xf800c2541716,0xf200c1541715,0xf100c3531815,0xeb00c1531814,0xe900bf521814,0xe000bb511813,0xda00b8511812,0xd700b6501812,0xd100b3501811,0xce00b14f1811,0xc500ac4e1810,0xbf00a84e180f,0xbc00a64d180f,0xb300a04c180e,0xae009d4c190d,0xa400964b190c,0xa100934a190c,0x97008b49190b,0x91008649190a,0x8d008348190a,0x82007a471909,0x7c0075471908,0x71006b461907,0x650061451906,0x590056441905,0x4c004a431904,0x450044431903,0x3d003c421903,0x2c002b411a02,0x240024411a01,0x401a00,0x3f1a00]
  | 10 => #[0x3e1a00,0x3d1a01,0x3d1a02,0x3c1a03,0x3b1a03,0x3b1a04,0x3a1a05,0x3a1a06,0x391a06,0x391a07,0x381b08,0x381b09,0xb0006371b0a,0x1c0014361b0b,0x35002b361b0c,0x3d0032351b0d,0x4d0040351b0e,0x5c004d351b0f,0x540046341b0f,0x620051341b10,0x6f005c341b11,0x7a0065341b12,0x86006e341b13,0x900076341b14,0x920079341c14,0x98007c331c15,0xa70088341c16,0xb1008f341c17,0xba0095341c18,0xc4009b341c19,0xc7009e351c19,0xd000a4351c1a,0xda00a9351c1b,0xdd00ac361c1b,0xe600b1361c1c,0xe900b3371c1c,0xf200b8371c1d,0xf400ba381c1d,0x10000c0391c1e,0x10500c63a1d1e,0x10800c83b1d1e,0x11000cc3b1d1f,0x11300cd3c1d1f,0x11500cf3d1d1f,0x11800d13e1d1f,0x11a00d33f1d1f,0x11d00d4401d1f,0x11f00d6411d1f,0x12100d7421d1f,0x12300d8431d1f,0x11b00d5431d1e,0x11d00d6441d1e,0x11f00d8451d1e,0x10f00d4491d1b,0x10100d1491e19,0x10400d24a1e19,0xfc00cf4a1e18,0xf400cb4a1e17,0xed00c74a1e16,0xe600c34a1e15,0xde00bf4a1e14,0xd700bb4a1e13,0xcf00b64a1e12,0xc800b14a1e11]
  | 11 => #[0xbe00aa491e10,0xb700a5491e0f,0xb000a0491e0e,0xa50098481e0d,0x9e0092481e0c,0x94008a471e0b,0x7a0074461e08,0x670064451e06,0x5b0058441e05,0x460045431e03,0x66004e291d15,0x6f0055281d16,0x7d0060281d17,0x77005b271d17,0x850066271d18,0x800061261d18,0x8d006c261d19,0x880067251d19,0x91006d241d1a,0x990072231d1b,0xa6007b231d1c,0xa10078221d1c,0xae0080221d1d,0xa9007d211d1d,0xb60085211d1e,0xc5008f231c1f,0xc90092241c1f,0xcc0095251c1f,0xc2008e251c1e,0xc50091261c1e,0xc90094271c1e,0xc20091281c1d,0xc50094291c1d,0xc900972a1c1d,0xbe00902a1c1c,0xc200932b1c1c,0xc500962c1c1c,0xbb008f2c1c1b,0xbf00922d1c1b,0xb8008f2e1c1a,0xb1008b2f1c19,0xb5008f301c19,0xad0088311b18,0xa70085321b17,0xab0088331b17,0xa10081331b16,0x9b007e341b15,0x95007b351b14,0x99007f361b14,0x8f0077361b13,0x8a0074371b12,0x840071381b11,0x890075391b11,0x7f006d391b10,0x7a006a3a1b0f,0x7600673b1b0e,0x6a005d3b1a0d,0x6000543b1a0c,0x66005b3c1a0c,0x5c00523c1a0b,0x5800503d1a0a,0x4d00463d1a09,0x4a00453e1a08,0x3f003a3e1a07]
  | 12 => #[0x32002f3e1a06,0x32002f3f1a05,0x2500233f1a04,0x1400123f1a03,0x3f1902,0x3f1901,0x3f1900,0x1300123f1903,0x3e1903,0x600053e1904,0x22001f3e1905,0x31002e3e1906,0x22001e3d1906,0x33002e3d1907,0x34002e3c1808,0x42003b3c1809,0x4e00453c180a,0x45003d3b180a,0x5100483b180b,0x55004a3a180c,0x5a004d39180d,0x65005739180e,0x6a005a38180f,0x6f005d371810,0x72005d361711,0x780061351712,0x7d0064341713,0x830067331714,0x88006a321715,0x830066311715,0x8e006e311716,0x940071301717,0x90006d2f1717,0x9a00742f1718,0x9600702e1718,0x9900702d1619,0x95006c2c1619,0x9b00702b161a,0xa100732a161b,0x9d006f29161b,0xa8007629161c,0xa4007328161c,0xaa007627161d,0xa6007326161d,0xa2006e26151d,0x9e006b25151d,0xa9007125151e,0xa5006e24151e,0xa1006b23151e,0xa8006e22151f,0xa4006922141f,0x9f006621141f,0x9b006220141f,0x96005d20131f,0x8a005520131e,0x8f005921131e,0x82005121131d,0x82005022121d,0x75004722121c,0x7b004c23121c,0x6d004323121b,0x65003e24121a,0x5d0039251219,0x570033251119]
  | 13 => #[0x5f0039261119,0x4f002e261118,0x570034271118,0x450027271117,0x4e002f281117,0x3b0021281116,0x300019291115,0x22000f2a1114,0x32001b2b1114,0x2b1013,0x2c1012,0x2d1011,0x2e1011,0x2e1010,0x2f100f,0x30100f,0x30100e,0x310f0d,0x320f0c,0x330f0b,0x340f0a,0x350f0a,0x350f09,0x360f08,0x370f07,0x380e06,0x390e06,0x390e05,0x3a0e04,0x3b0e03,0x3c0e03,0x3d0e02,0x3d0e01,0x3e0e00,0x3f0d00,0x400d00,0x240024410d01,0x290028410d02,0x3a0038420d03,0x480044430d04,0x4d0049430d05,0x590052440c06,0x64005a450c07,0x69005d450c08,0x6f0060450c09,0x790067460c0a,0x7d0066460b0b,0x87006a470b0c,0x8c006b470b0d,0x91006c470b0e,0x97006c470b0f,0x9a006e480b0f,0xa0006e480b10,0xa5006e480b11,0xa20066480a11,0xa80066480a12,0xad0067480a13,0xb20067480a14,0xb70067480a15,0xbc0067480a16,0xbb005f470917,0xc0005f470918,0xc5005f470919,0xc2005d460919]
  | 14 => #[0xc7005d46091a,0xc0005445081a,0xc4005445081b,0xc7005444081c,0xc9005443081d,0xc2004a43071d,0xc0004a42071d,0xc2004a41071e,0xc0004a40071e,0xbd004a3f071e,0xc1004a3f071f,0xb600403e061f,0xb300403d061f,0xb0003f3c061f,0xac003f3b061f,0x9f00343a051f,0x9b003439051f,0x98003338051f,0x94003237051f,0x83002737041e,0x7f002636041e,0x7b002535041e,0x70002234041d,0x6b002133041d,0x55001533031c,0x4e001232031c,0x46001032031b,0x3d000e32031a,0x1d000332021a,0x310219,0x310218,0x310217,0x310216,0x310115,0x310114,0x310113,0x320112,0x320111,0x320011,0x330010,0x33000f,0x34000e,0x34000d,0x34000c,0x35000c,0x35000b,0x36000a,0x370009,0x370008,0x380007,0x390006,0x3a0005,0x3a0004,0x3b0003,0x3c0003,0x3d0002,0x3d0001,0x3e0000,0x480048440004,0x580058460006,0x660066480009,0x7200724a000b,0x7800784b010c,0x7d007d4c010d]
  | 15 => #[0x8200824d010e,0x8200824d010f,0x8700874e010f,0x8c008c4f0110,0x8c008c4f0111,0x900090500211,0x900090500212,0x950095510212,0x990099520213,0x990099520214,0x9d009d530214,0x9d009d530215,0xa100a1540215,0xa100a1540216,0xad00a5550317,0xaf00a9560318,0xaf00a9560319,0xb000ad570319,0xc200ad570419,0xc400ad57041a,0xc500b158041a,0xc600b158041b,0xc700b158041c,0xc800b559041c,0xc900b559041d,0xd900b559051d,0xda00b559051e,0xe600b559061e,0xe900b559061f,0xe700b158061f,0xf000ad57071f,0xee00a956071f,0xed00a555071f,0xf000a154081e,0xee009d53081e,0xec009952081e,0xe9009952081d,0xe7009551081d,0xed009551091d,0xeb009050091d,0xe7009050091c,0xe5008c4f091c,0xde00874e091b,0xd800824d091a,0xda007d4c0a1a,0xd5007d4c0a19,0xd300784b0a19,0xcc00724a0a18,0xc4006c490a17,0xc20067480a17,0xb8006f470b15,0xb0006e460b14,0xa7006d450b13,0xa1006c450b12,0x9e006a440b12,0x980069440b11,0x91006b430c10,0x8b0069430c0f,0x870067420c0f,0x810064420c0e,0x7a0061420c0d,0x6f005a410c0c,0x6a0059410d0b,0x630055410d0a]
  | 16 => #[0x5e0050400d0a,0x56004a400d09,0x4e0045400d08,0x46003f400d07,0x33002d3f0d06,0x2800243f0d05,0x1c00193f0e04,0x500033f0e03,0x3f0e02,0x3f0e01,0x380035410f04,0x40003c410f05,0x55004e420f07,0x5d0055421008,0x65005a421009,0x70006443100a,0x7c006c44100b,0x82007044100c,0x86007445100c,0x8d007745100d,0x96007d46100e,0x9e008346110f,0xa80089471110,0xb1008e481111,0xba0092491112,0xc300964a1113,0xc900974a1114,0xcc00994b1114,0xd4009b4c1115,0xd700a04c1215,0xdf00a34d1216,0xe500a34d1217,0xe800a44e1217,0xf000a64f1218,0xf800a7501219,0xfa00a7511219,0x10500af52131a,0x10d00af53131b,0x11500b054131c,0x11700b055131c,0x11d00b055131d,0x11f00b056131d,0x12300b757141d,0x12b00b858141e,0x13500b85a141f,0x13a00bf5b151f,0x13b00bf5c151f,0x13e00c65c161f,0x13800c65c161e,0x13000c65b161d,0x11300c9581719,0xf000bf531715,0xcc00af4e1811,0xba00a34c180f,0xab009a4b190d,0x770071461908,0x60005c441906,0x3e1a01,0x3b1a05,0x391b08,0x1e0018391b09,0x25001e381b0a,0x3a0031381b0b,0x400036371b0c]
  | 17 => #[0x4f0044371b0d,0x5d004f371b0e,0x69005a371b0f,0x630053361b0f,0x6f005e361b10,0x7a0067361b11,0x85006f361b12,0xa50088361c15,0xaf008f361c16,0xbc0099371c17,0xc5009e371c18,0xce00a4371c19,0xd100a7381c19,0xda00ac381c1a,0xdd00af391c1a,0xe600b3391c1b,0xf200ba3a1c1c,0xf400bc3b1c1c,0xfd00c03b1c1d,0x10000c23c1c1d,0x10b00c83d1c1e,0x11000cd3e1d1e,0x11200cf3f1d1e,0x12500d9441d1f,0x12700da451d1f,0x12900dc461d1f,0x12a00dd471d1f,0x12200da471d1e,0x12400db481d1e,0x12600dd491d1e,0x11e00da491d1d,0x12000db4a1d1d,0x11b00da4b1d1c,0x11300d74b1d1b,0x11500d94c1d1b,0x10e00d64c1d1a,0x10600d34c1d19,0x10800d64c1e19,0x10000d24c1e18,0x10200d44d1e18,0xfb00d04d1e17,0xf900cf4c1e17,0xf400cd4d1e16,0xea00c74c1e15,0xe300c34c1e14,0xdc00bf4c1e13,0xd500bb4c1e12,0xcb00b44b1e11,0xc400af4b1e10,0xbd00aa4b1e0f,0xba00a84a1e0f,0xb300a34a1e0e,0xa9009b491e0d,0xa20096491e0c,0x97008d481e0b,0x900087481e0a,0x85007e471e09,0x73006e461e07,0xb90089221d1e,0xbd008c231d1e,0xcf0099251d1f,0xd3009c261d1f,0xd00098261c1f,0xd3009b271c1f]
  | 18 => #[0xd7009e281c1f,0xcc0097281c1e,0xd0009a291c1e,0xd3009d2a1c1e,0xd600a02b1c1e,0xcc00992b1c1d,0xcf009c2c1c1d,0xd3009f2d1c1d,0xcc009c2e1c1c,0xd0009f2f1c1c,0xc600992f1c1b,0xc9009c301c1b,0xc30098311c1a,0xbd0095321c19,0xc00098331c19,0xb2008f351b17,0xb60093361b17,0xad008c361b16,0xa70089371b15,0xa20086381b14,0x9d0084391b13,0x93007d391b12,0x9800813a1b12,0x8e007a3a1b11,0x93007e3b1b11,0x8900773b1b10,0x8500743c1b0f,0x8100723d1b0e,0x7600693d1a0d,0x6c00613d1a0c,0x7200673e1a0c,0x69005f3e1a0b,0x5f00573e1a0a,0x5c00553f1a09,0x53004d3f1a08,0x4800443f1a07,0x3e003a3f1a06,0x340032401a04,0x290028401a03,0x1d001d401902,0x110010401901,0x401900,0x3e1902,0x3d1904,0x3d1905,0x3c1906,0x23001f3c1907,0x2500203b1808,0x3700303b1809,0x3b00333a180a,0x3f003639180b,0x4d004239180c,0x45003a38180c,0x52004638180d,0x58004937180e,0x5d004d36180f,0x630051351810,0x660052341711,0x6c0056331712,0x660050321712,0x72005a321713,0x78005d311714,0x720058301714,0x7e0061301715]
  | 19 => #[0x79005c2f1715,0x7f00602e1716,0x8b00692e1717,0x8600642d1717,0x8c00682c1718,0x9000682b1619,0x8b00642a1619,0x92006829161a,0x8d006428161a,0x99006c28161b,0x94006827161b,0x9b006c26161c,0x97006825161c,0xa2006f25161d,0x9e006c24161d,0x9a006724151d,0x95006323151d,0x9d006722151e,0x9f006720151f,0x330f0c,0x340f0b,0x360f09,0x370f08,0x380f07,0x3a0e05,0x3b0e04,0x30002e410d03,0x40003d420d04,0x53004c430c06,0x5e0055440c07,0x640059440c08,0x6a005c440c09,0x750063450c0a,0x790062450b0b,0x7f0064450b0c,0x880069460b0d,0x8e006a460b0e,0x93006b460b0f,0x99006c460b10,0x9f006c460b11,0x9c0065460a11,0xa10066460a12,0xa70066460a13,0xac0066460a14,0xa90065450a14,0xaf0066450a15,0xb40066450a16,0xb6005d450917,0xb3005d440917,0xb8005d440918,0xbd005d440919,0xbb005d430919,0xbd005d42091a,0xb8005442081a,0xbd005442081b,0xba005341081b,0xc0005441081c,0xbd005340081c,0xbf00533f081d,0xb8004a3f071d,0xb500493e071d,0xb700493d071e,0xb300483c071e,0xb000483b071e]
  | 20 => #[0xb500483b071f,0xa9003e3a061f,0xa6003d39061f,0xa2003c38061f,0x9f003c37061f,0x91003136051f,0x8d003035051f,0x89002e34051f,0x85002d33051f,0x72002233041e,0x6d002032041e,0x68001e31041e,0x61001c31041d,0x5b001a30041d,0x3f000d30031c,0x35000a2f031c,0x2900062f031b,0x1500022f031a,0x2e021a,0x2e0219,0x2e0218,0x2e0217,0x2f0216,0x2f0115,0x2f0114,0x2f0113,0x300112,0x300111,0x310011,0x310010,0x31000f,0x32000f,0x32000e,0x33000d,0x33000c,0x34000b,0x35000a,0x360009,0x370007,0x380006,0x390005,0x3c0002,0x330033420002,0x5f005f470007,0xac00a1540317,0xae00a5550318,0xc100a9560419,0xc200a956041a,0xc500ad57041b,0xc600ad57041c,0xc700ad57041d,0xd700b158051d,0xd600ad57051d,0xd800ad57051e,0xe400ad57061e,0xe600ad57061f,0xe400a956061f,0xe300a555061f,0xeb00a154071f,0xe9009d53071f,0xe8009952071f,0xea009551081e,0xe9009050081e,0xe7008c4f081e]
  | 21 => #[0xe3008c4f081d,0xe100874e081d,0xe700874e091d,0xe500824d091d,0xe100824d091c,0xdf007d4c091c,0xd800784b091b,0xd600724a091b,0xd100724a091a,0xd3006c490a1a,0xce006c490a19,0xcc0067480a19,0xc40067470a18,0xbc0066460a17,0xb2006e450b15,0xaf006d440b15,0xaa006c440b14,0xa7006b430b14,0xa1006a430b13,0x9b0069430b12,0x970067420b12,0x910066420b11,0x8e0064410b11,0x8a0066410c10,0x830064410c0f,0x7f0061400c0f,0x78005d400c0e,0x71005a400c0d,0x6a0056400c0c,0x6400513f0c0c,0x5e004e3f0d0b,0x5600493f0d0a,0x4e00433f0d09,0x45003c3f0d08,0x3c00353f0d07,0x3f1100,0x401100,0xf000f401101,0x1b001a401102,0x250024401103,0x2f002d401104,0x390036401205,0x42003e401206,0x4a0045411206,0x52004c411207,0x5a0052411208,0x610058411209,0x6e006242120a,0x75006842120b,0x82007243130c,0x89007743130d,0x94007f44130e,0x9b008344130f,0x9e008645130f,0xa5008a451310,0xaf0090461311,0xb80095471312,0xba0098471412,0xc3009d481413,0xca00a0481414,0xcd00a2491414,0xd300a4491415,0xd600a64a1415,0xdc00a84a1416]
  | 22 => #[0xe500ab4b1417,0xe700ad4c1417,0xee00ae4c1418,0xf000af4d1418,0xf900b54d1519,0xfb00b64e1519,0xfd00b74f1519,0x10400b84f151a,0x10600b950151a,0x10c00ba50151b,0x10e00bb51151b,0x11500bc51151c,0x11600bc52151c,0x12100c353161d,0x12300c454161d,0x12c00c455161e,0x12d00c556161e,0x12f00c557161e,0x13600c557161f,0x13700c558161f,0x13a00cc58171f,0x13c00cc59171f,0x13e00cc5a171f,0x13900cc5b171e,0x13b00d25b181e,0x13a00d25a181e,0x13300d25a181d,0x12c00d15a181c,0x12b00d159181c,0x12400d059181b,0x12600d659191b,0x11e00d458191a,0x11500d2571919,0x10d00d0561918,0x10400cd551917,0xfc00ca541916,0xf500c8541915,0xf300c6531915,0xec00c4531914,0xea00c2521914,0xe300c0511a13,0xdc00bd511a12,0xda00bb501a12,0xd300b8501a11,0xd100b64f1a11,0xc800b04e1a10,0xc100ac4e1a0f,0xbe00a94d1a0f,0xb500a34c1a0e,0xaf009f4c1a0d,0xa500974b1a0c,0xa200944a1a0c,0x98008c491a0b,0x910087491a0a,0x8e0084481a0a,0x84007c471b09,0x7d0076471b08,0x72006d461b07,0x660062451b06,0x5a0057441b05,0x4c004a431b04,0x450044431b03,0x3d003c421b03,0x2c002b411b02]
  | 23 => #[0x240024411b01,0x401b00,0x3e1b00,0x3d1b01,0x3d1b02,0x3c1b03,0x3b1c03,0x3b1c04,0x3a1c05,0x3a1c06,0x391c06,0x391c07,0x381c08,0x381c09,0x11000b371c0a,0x1f0017361c0b,0x37002e361c0c,0x3f0034351c0d,0x4f0043351c0e,0x5e004f351c0f,0x560048341c0f,0x640054341c10,0x71005e341c11,0x7c0068341c12,0x880071341c13,0x94007b341d14,0x9a007f331d15,0x9f0083341d15,0xa9008a341d16,0xb30091341d17,0xbc0098341d18,0xc6009e341d19,0xc900a1351d19,0xd300a7351d1a,0xdc00ac351d1b,0xdf00af361d1b,0xe800b4361d1c,0xeb00b7371d1c,0xf400bb371d1d,0xf700bd381d1d,0x10200c4391d1e,0x11f00d8401e1f,0x12100d9411e1f,0x12300db421e1f,0x12500dc431e1f,0x11d00d9431e1e,0x11f00da441e1e,0x12100db451e1e,0x11b00da461e1d,0x11d00db471e1d,0x11500d8471e1c,0x11700d9481e1c,0x10f00d6481e1b,0x11100d8491e1b,0x10900d4491e1a,0x391d05,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a,0x341d0a,0x331d0b,0x321d0c]
  | 24 => #[0x311d0d,0x70001301d0e,0x320025301d0f,0x2200172f1d0f,0x3100242e1d10,0x4800372e1d11,0x3e002e2d1d11,0x4900372c1d12,0x53003f2b1d13,0x63004d2b1d14,0x5c00472a1d14,0x96006f231c1b,0xa20078231c1c,0x9e0074221c1c,0xaa007d221c1d,0xa60079211c1d,0xb20082211c1e,0xae007e201c1e,0xbe0089211c1f,0xc2008c221c1f,0xc2008c231b1f,0xc6008f241b1f,0xc90091251b1f,0xbe008b251b1e,0xc2008e261b1e,0xc60091271b1e,0xbf008d281b1d,0xc20090291b1d,0xc600932a1b1d,0xbb008c2a1b1c,0xbf00902b1b1c,0xc300932c1b1c,0xb8008c2c1b1b,0xb9008c2d1a1b,0xb300892e1a1a,0xad00852f1a19,0xb00089301a19,0xaa0085311a18,0xa40082321a17,0xa80086331a17,0x99007b341a15,0x930078351a14,0x97007c361a14,0x8b0072361913,0x86006f371912,0x81006c381911,0x860071391911,0x7c0069391910,0x7700673a190f,0x7300643b190e,0x69005c3b190d,0x5e00533b190c,0x6500593c190c,0x5a00503c190b,0x57004e3d190a,0x4b00443d1809,0x4900433e1808,0x3d00383e1807,0x30002d3e1806,0x31002e3f1805,0x2400223f1804,0x1200113f1803,0x3f1802,0x3f1801]
  | 25 => #[0x3f1700,0x3f1701,0x3f1702,0x1100103f1703,0x3e1703,0x3e1704,0x20001d3e1705,0x30002c3e1706,0x1f001c3d1706,0x30002c3d1707,0x32002d3c1708,0x4000393c1709,0x4b00423c160a,0x4200393b160a,0x4f00443b160b,0x5200463a160c,0x57004939160d,0x62005239160e,0x66005538160f,0x6b0058371610,0x70005b361611,0x73005b351512,0x78005e341513,0x7e0061331514,0x830064321515,0x7e005f311515,0x890067311516,0x8f006a301517,0x8a00662f1517,0x9100692f1418,0x8d00652e1418,0x9200682d1419,0x8e00642c1419,0x9400672b141a,0x9a006a2a141b,0x96006729141b,0xa1006d29141c,0x9c006a28141c,0x98006528131c,0x9f006827131d,0x9a006526131d,0x96006125131d,0xa1006825131e,0x9c006424131e,0x98006123131e,0x9a005f22121f,0x95005b21121f,0x91005820121f,0x8b005220111f,0x7f004a20111e,0x7e004821101e,0x71004021101d,0x77004522101d,0x6a003c22101c,0x70004123101c,0x62003723101b,0x5b0031230f1b,0x53002c240f1a,0x4a0027250f19,0x52002d260f19,0x410021260f18,0x4a0028270f18,0x36001a270f17,0x39001c280e17]
  | 26 => #[0x1e000a280e16,0x290e15,0x2a0e14,0x1000032b0e14,0x2b0e13,0x2c0e12,0x2d0d11,0x2e0d11,0x2e0d10,0x2f0d0f,0x300d0f,0x300d0e,0x310d0d,0x320d0c,0x330c0b,0x340c0a,0x350c0a,0x350c09,0x360c08,0x370c07,0x380c06,0x390b06,0x390b05,0x3a0b04,0x3b0b03,0x3c0b03,0x3d0b02,0x3d0b01,0x3e0b00,0x3f0a00,0x400a00,0x240024410a01,0x280027410a02,0x390036420a03,0x460042430a04,0x4b0046430a05,0x57004f440a06,0x56004d440906,0x610054450907,0x660056450908,0x6b0057450909,0x75005b46090a,0x7a005c46090b,0x83005f47090c,0x81005f47080c,0x86005f47080d,0x8b005f47080e,0x90005f47080f,0x93006648080f,0x980066480810,0x9d0066480811,0x990066480711,0x9e0066480712,0xa20066480713,0xa70066480714,0xab0066480715,0xb00066480716,0xac005f470617,0xb0005f470618,0xb4005f470619,0xb10058460619,0xb5005846061a,0xab005045051a,0xae005045051b]
  | 27 => #[0xb0004844051c,0xb1003e43051d,0xa5003e43041d,0xa3003342041d,0xa4002c41041e,0xa2002c40041e,0x9f002c3f041e,0xa2002c3f041f,0x9000213e031f,0x8d00213d031f,0x8a00213c031f,0x7200153b021f,0x6f00153a021f,0x6b001439021f,0x67001438021f,0x63001337021f,0x40000737011e,0x39000636011e,0x32000535011e,0x22000234011d,0x33001d,0x33001c,0x32001c,0x32001b,0x32001a,0x310019,0x310018,0x310017,0x310016,0x310015,0x310014,0x310013,0x320012,0x3a0105,0x3d0102,0x3f0200,0x400200,0x240024410201,0x240024410202,0x330033420203,0x3e003e430203,0x480048440204,0x490048440205,0x520050450206,0x5b0058460306,0x5d0058460307,0x66005f470308,0x6d0066480309,0x70006648030a,0x74006c49030a,0x7f00724a040b,0x8600784b040c,0x8c007d4c040d,0x9200824d040e,0x9500824d040f,0x9800874e040f,0x9e008c4f0410,0xa1008c4f0411,0xa90090500511,0xac0090500512,0xaf0095510512,0xb40099520513,0xb70099520514,0xb9009d530514]
  | 28 => #[0xbc009d530515,0xc500a1540615,0xc800a1540616,0xcd00a5550617,0xd200a9560618,0xd500a9560619,0xd700ad570619,0xde00ad570719,0xe100ad57071a,0xe300b158071a,0xe600b158071b,0xe900b158071c,0xeb00b559071c,0xed00b559071d,0xf500b559081d,0xf800b559081e,0xff00b559091e,0x10300b559091f,0x10100b158091f,0x10600ad570a1f,0x10400a9560a1f,0x10300a5550a1f,0x10200a1540b1e,0x100009d530b1e,0xfe0099520b1e,0xfa0099520b1d,0xf80095510b1d,0xf60090500b1d,0xf50090500c1c,0xf3008c4f0c1c,0xec00874e0c1b,0xe500824d0c1a,0xe3007d4c0c1a,0xe100814c0d19,0xdf00814b0d19,0xd700804a0d18,0xcf0080490d17,0xcc007f480d17,0xc6007f480d16,0xbe007e470d15,0xc10084470e15,0xb80082460e14,0xaf007f450e13,0xa9007d450e12,0xa5007b440e12,0x9f0079440e11,0x950074430e10,0x910075430f0f,0x8d0072420f0f,0x86006e420f0e,0x7f006a420f0d,0x740062410f0c,0x6d005e410f0b,0x660059410f0a,0x600054400f0a,0x5a0050401009,0x520049401008,0x490043401007,0x41003c401006,0x3600313f1006,0x2b00273f1005,0x1e001b3f1004,0x900083f1003,0x3f1102]
  | 29 => #[0x3f1101,0x390037411104,0x42003e411205,0x580052421207,0x5f0057421208,0x67005d421209,0x73006743120a,0x7e007044120b,0x86007644130c,0x8a007a45130c,0x90007e45130d,0x9b008546130e,0xa1008946130f,0xab008f471310,0xb50094481311,0xbe0099491312,0xbf009c491412,0xc900a14a1413,0xcf00a44a1414,0xd200a54b1414,0xda00a94c1415,0xe300ac4d1416,0xea00ae4d1417,0xec00af4e1417,0xf400b14f1418,0xff00b8501519,0x10100b9511519,0x10a00bb52151a,0x11200bc53151b,0x11a00bd54151c,0x11c00bd55151c,0x12500c455161d,0x12700c456161d,0x12900c557161d,0x13100c558161e,0x13300c559161e,0x13900c559161f,0x13f00cc5b171f,0x14100cc5c171f,0x13b00cc5c171e,0x13d00d35c181e,0x13500d25b181d,0x11700d3581919,0xce00b34e1a11,0xbc00a74c1a0f,0xab009c4b1a0d,0x790072461b08,0x61005d441b06,0x3e1b01,0x3c1c03,0x3b1c05,0x391c08,0x20001a391c09,0x280021381c0a,0x3c0033381c0b,0x420038371c0c,0x510046371c0d,0x5e0051371c0e,0x6b005c371c0f,0x640055361c0f,0x700060361c10,0x7c0069361c11,0x870071361c12,0x9d0083361d14]
  | 30 => #[0xa7008b361d15,0xb10091361d16,0xbe009b371d17,0xc700a1371d18,0xd000a7371d19,0xd300aa381d19,0xdc00af381d1a,0xdf00b2391d1a,0xe800b7391d1b,0xf400bd3a1d1c,0xf700c03b1d1c,0xff00c43b1d1d,0x10200c63c1d1d,0x10d00cc3d1d1e,0x12700dd441e1f,0x12900de451e1f,0x12b00e0461e1f,0x12d00e1471e1f,0x12500de471e1e,0x12700df481e1e,0x12800e0491e1e,0x12100de491e1d,0x12200df4a1e1d,0x11d00dd4b1e1c,0x11500da4b1e1b,0x11700dc4c1e1b,0x10f00d94c1e1a,0xb60085221c1e,0xba0088231c1e,0xcd0094261b1f,0xd00097271b1f,0xd4009a281b1f,0xc90094281b1e,0xcd0096291b1e,0xd000992a1b1e,0xd3009c2b1b1e,0xc900962b1b1d,0xcd00992c1b1d,0xd0009c2d1b1d,0xca00992e1b1c,0xcd009b2f1b1c,0xc300952f1b1b,0xc40095301a1b,0xbe0092311a1a,0xb8008f321a19,0xbc0092331a19,0xb6008f341a18,0xb0008d351a17,0xb40090361a17,0xab008a361a16,0xa50087371a15,0xa00084381a14,0x99007f391913,0x900078391912,0x94007c3a1912,0x8b00763a1911,0x90007a3b1911,0x8600733b1910,0x8200713c190f,0x7e006e3d190e,0x7500673d190d,0x6b005f3d190c,0x7100653e190c,0x68005e3e190b]
  | 31 => #[0x5e00563e190a,0x5b00533f1809,0x51004b3f1808,0x4700423f1807,0x3c00393f1806,0x330031401804,0x280027401803,0x1d001c401802,0x100010401801,0x3e1702,0x3d1704,0x3d1705,0x3c1706,0x20001c3c1707,0x23001e3b1708,0x35002e3b1709,0x37002f3a160a,0x3c003239160b,0x4a003e39160c,0x41003538160c,0x4f004138160d,0x54004537160e,0x59004836160f,0x5e004c351610,0x64004f341611,0x670050331512,0x60004a321512,0x6d0053321513,0x730057311514,0x6d0052301514,0x79005b301515,0x7300552f1515,0x7900592e1516,0x8500612e1517,0x80005d2d1517,0x83005d2c1418,0x8900602b1419,0x84005c2a1419,0x8b005f29141a,0x86005b28141a,0x91006328141b,0x8c005f27141b,0x93006226141c,0x8a005a25131c,0x91005d24131d,0x8c005923131d,0x93005d22131e,0x330d0c,0x340c0b,0x360c09,0x370c08,0x380c07,0x3a0b05,0x3b0b04,0x2f002c410a03,0x3e003a420a04,0x510049430a06,0x500047430906,0x5b004f440907,0x610052440908,0x660054440909,0x70005845090a,0x76005945090b,0x7b005a45090c]
  | 32 => #[0x79005345080c,0x82005846080d,0x87005846080e,0x8c005846080f,0x910058460810,0x960058460811,0x930058460711,0x970058460712,0x9c0058460713,0xa10058460714,0x9e0050450714,0xa20050450715,0xa60050450617,0xa30048440617,0xa80048440618,0xac0048440619,0xa90040430619,0xab004042061a,0xa3003642051a,0xa7003642051b,0xa4003641051b,0xa8003641051c,0xa6003640051c,0xa600363f051d,0x9b002c3f041d,0x98002c3e041d,0x98002b3d041e,0x95002b3c041e,0x92002b3b041e,0x96002b3b041f,0x8300203a031f,0x80001f39031f,0x7c001f38031f,0x5f001236021f,0x5a001135021f,0x55001034021f,0x50000e33021f,0x1e000233011e,0xa000032011e,0x31011e,0x31011d,0x30011d,0x30001d,0x30001c,0x2f001c,0x2f001b,0x2f001a,0x2e001a,0x2e0019,0x2e0018,0x2e0017,0x2f0016,0x2f0015,0x2f0014,0x2f0013,0x300012,0x300011,0x330033420202,0x63005f470307,0xc2009d530615,0xcb00a1540617,0xd000a5550618,0xdc00a9560719,0xdf00a956071a]
  | 33 => #[0xe400ad57071b,0xe700ad57071c,0xea00ad57071d,0xf300b158081d,0xf200ad57081d,0xf500ad57081e,0xfc00ad57091e,0x10000ad57091f,0xfe00a956091f,0xfc00a555091f,0x10100a1540a1f,0xff009d530a1f,0xfd0099520a1f,0xfc0095510b1e,0xfb0090500b1e,0xf9008c4f0b1e,0xf4008c4f0b1d,0xf200874e0b1d,0xf000824d0b1d,0xef00824d0c1c,0xed007d4c0c1c,0xe600784b0c1b,0xe400784a0c1b,0xde00784a0c1a,0xdc0078490c1a,0xda0080490d19,0xd80080480d19,0xcf007f470d18,0xc7007e460d17,0xbe007c450d16,0xb80080440e15,0xb2007f440e14,0xaf007d430e14,0xa9007b430e13,0xa20079430e12,0x9f0077420e12,0x990074420e11,0x950072410e11,0x8e006f410e10,0x89006f410f0f,0x86006b400f0f,0x7e0067400f0e,0x770063400f0d,0x70005e400f0c,0x6a00593f0f0c,0x6200533f0f0b,0x59004d3f0f0a,0x5200483f1009,0x4900413f1008,0x40003a3f1007,0x2f002d410c03,0x370033410c04,0x3e0039410c05,0x4d0047420d06,0x5a0051430d07,0x600056430d08,0x6b005e440d09,0x720062440d0a,0x7c0069450d0b,0x82006c450d0c,0x870072460e0c,0x910077470e0d,0x97007a470e0e,0xa0007e480e0f]
  | 34 => #[0xa90081490e10,0xaf0083490e11,0xb200844a0e11,0xba00864b0e12,0xbc008c4b0f12,0xc5008e4c0f13,0xca008f4c0f14,0xcd008f4d0f14,0xd500904e0f15,0xdd00914f0f16,0xe300914f0f17,0xe50091500f17,0xef0099511018,0xf70099521019,0xf9009d531019,0x10100a154101a,0x10800a555101b,0x11300a956111c,0x11500ad57111c,0x11b00ad57111d,0x11c00b158111d,0x11e00b559111d,0x12400b559111e,0x12600b85a111e,0x12900b85a121e,0x13000bc5b121f,0x13200bf5c121f,0x13500bf5c131f,0x12f00bf5c131e,0x13200bf5c141e,0x13100bc5b141e,0x12b00bc5b141d,0x12900b85a141d,0x12300b85a141c,0x12100b859141c,0x11b00b859141b,0x11c00be58151b,0x11500be58151a,0x10d00bd571519,0xee00bb531615,0xc700a84d1611,0xb6009f4b170f,0x7d0074461709,0x330032411803,0x3e1801,0x3d1803,0x3c1903,0x3c1904,0x3c1905,0x3b1906,0x3a1907,0xf000a3a1908,0x2b00253a1909,0x3c00343a190a,0x30002939190a,0x41003839190b,0x4f004439190c,0x5c004f39190d,0x60005238190e,0x6e005e381a0f,0x780066381a10,0x83006e381a11,0x8d0076381a12,0x9b0081391a13]
  | 35 => #[0xa40088391a14,0xad008e391a15,0xb60094391a16,0xc2009c3a1a17,0xcd00a43a1b18,0xd000a73b1b18,0xd900ac3b1b19,0xdc00af3c1b19,0xe400b33c1b1a,0xf000b93d1b1b,0xf800bd3d1b1c,0xfb00bf3e1b1c,0xfd00c13f1b1c,0x10500c53f1b1d,0x10800c6401b1d,0x11200cb411b1e,0x11600d0421c1e,0x12200d5441c1f,0x12400d7451c1f,0x12600d8461c1f,0x12800d9471c1f,0x12a00da481c1f,0x12c00db491c1f,0x12e00dc4a1c1f,0x13000dd4b1c1f,0x12800db4b1c1e,0x12a00dc4c1c1e,0x12c00dd4d1c1e,0x12600df4d1d1d,0x12800e04e1d1d,0x12000de4e1d1c,0x11900db4e1d1b,0x11b00dc4f1d1b,0x11400da4f1d1a,0x10c00d74f1d19,0x10500d44f1d18,0xfe00d14f1d17,0xf700ce4f1d16,0xf000ca4f1d15,0xed00c94e1d15,0xe600c54e1d14,0xdf00c14e1d13,0xd600bb4d1d12,0xcf00b74d1d11,0xcc00b44c1d11,0xc500b04c1d10,0xbf00ac4c1d0f,0xbc00a94b1d0f,0xb500a44b1d0e,0xab009d4a1d0d,0xa400984a1d0c,0x9a008f491d0b,0x7e0078471e08,0x6c0068461e06,0x540052441e04,0x370036421e02,0x980074251e1a,0xa5007e251e1b,0xb10086251e1c,0xad0083241e1c,0xb8008b241e1d,0xc40092241e1e,0xc70095251e1e,0xd6009e271d1f]
  | 36 => #[0xda00a1281d1f,0xdd00a4291d1f,0xe000a62a1d1f,0xe300a92b1d1f,0xdc00a62c1d1e,0xdf00a82d1d1e,0xe300ab2e1d1e,0xdc00a82f1d1d,0xdf00aa301d1d,0xd900a7311d1c,0xdc00aa321d1c,0xd600a7331d1b,0xcf00a4341d1a,0xcd00a4361d19,0xbf009c381c17,0xc3009f391c17,0xba0099391c16,0xb10093391c15,0xb500963a1c15,0xaf00943b1c14,0xaa00913c1c13,0xa2008b3c1c12,0x9d00883d1c11,0x9400813d1c10,0x90007f3e1c0f,0x8700783e1c0e,0x8300763f1c0d,0x7a006f3f1c0c,0x7100673f1c0b,0x6e0065401c0a,0x64005d401b09,0x5b0055401b08,0x52004d401b07,0x480044401b06,0x3e003c401b05,0x340032401b04,0x290028401b03,0x1e001d401b02,0x110011401b01,0x3d1a03,0x3c1a05,0x3b1a06,0x900053b1a07,0x12000e3a1a08,0x2d00273a1a09,0x32002b391a0a,0x23001c381a0a,0x38002f381a0b,0x3e0034371a0c,0x450039361a0d,0x4b003e351a0e,0x50004134190f,0x570046331910,0x5d004b321911,0x640050311912,0x5d0049301912,0x6b0054301913,0x7200592f1914,0x6c00532e1914,0x7300582d1915,0x7a005d2c1916,0x8200622b1917,0x8600632a1818,0x81005e291818]
  | 37 => #[0x880063281819,0x83005f271819,0x8f006827181a,0x8a006326181a,0x92006825181b,0x95006823181c,0x94006521171d,0x2800162d1312,0x2f1210,0x31120f,0x31120e,0x32120d,0x33120c,0x34120c,0x34120b,0x36110a,0x371109,0x371108,0x381107,0x391106,0x3a1106,0x3a1105,0x3b1104,0x3d1002,0x3e1001,0x480043420f05,0x4e0049420f06,0x5b0054430f07,0x620059430f08,0x69005d430f09,0x730064440e0a,0x790068440e0b,0x7f006b440e0c,0x86006e440e0d,0x990077440e10,0x9d0074440d11,0xa30076440d12,0xa00074430d12,0xa60076430d13,0xac0077430d14,0xb30079430d15,0xb00077420d15,0xb30072420c16,0xb90073420c17,0xb60072410c17,0xbc0073410c18,0xc00073400c19,0xb8006a3f0b19,0xbf006b3f0b1a,0xc1006b3e0b1b,0xc4006a3d0b1c,0xc100693c0b1c,0xc7006a3c0b1d,0xbf00613b0a1d,0xbb00603a0a1d,0xbe005f390a1e,0xbb005e380a1e,0xb8005d370a1e,0xbe005e370a1f,0xb1005335091f,0xad005234091f,0xaa005033091f,0xa6004e32091f,0x9e004632081f]
  | 38 => #[0x9a004531081f,0x96004330081f,0x9200412f081f,0x8200362f071e,0x7d00332e071e,0x7800312d071e,0x70002d2d071d,0x54001d2c061c,0x4900182c061b,0x3c00122c061a,0x2c000b2c0619,0x900002c0519,0x2c0518,0x2c0517,0x2c0516,0x2d0415,0x2d0414,0x2e0413,0x2e0412,0x2f0411,0x300310,0x30030f,0x31030e,0x32030c,0x34020a,0x350209,0x500050450005,0x7d007d4c000d,0x8200824d000e,0x8700874e000f,0x900090500011,0x950095510012,0x950095510013,0x990099520014,0x9d009d530015,0xa100a1540017,0xa500a555011b,0xa500a555011c,0xa500a555021d,0xa500a555021e,0xa100a154021f,0xb000a154031f,0xb0009d53031f,0xaf009952031f,0xc1009050041f,0xc0008c4f041f,0xca00874e051e,0xc800824d051e,0xc6007d4c051e,0xc200784b051d,0xcb00784b061d,0xc900724a061d,0xc4006c49061c,0xc2006648061c,0xbe006648061b,0xbc005f47061b,0xb8005f47061a,0xbc005846071a,0xb80058460719,0xb50050450719,0xae004a440718,0xa6004a430717,0x9e004a420716,0x9e0053420815]
  | 39 => #[0x950052410814,0x8c0050400813,0x860050400812,0x7f00533f0911,0x7900513f0910,0x72004f3f090f,0x6c004b3e090f,0x6500483e090e,0x5e00443e090d,0x5600403e090c,0x5900443e0a0c,0x51003f3e0a0b,0x49003a3e0a0a,0x4000333e0a09,0x28001f3d0a08,0x2b00233e0a07,0x1e00183e0a06,0xb00073e0b05,0x3e0b04,0x3e0b03,0x3e0b02,0x31002f410f03,0x63005a431008,0x6e0063441009,0x75006844100a,0x80007045100b,0x8a007746100c,0x94007d47100d,0x9a008047100e,0xa5008948110f,0xae008e491110,0xb40090491111,0xb700924a1111,0xc000964b1112,0xc800994c1113,0xce009a4c1114,0xd1009b4d1114,0xd9009d4e1115,0xdb00a34e1215,0xe400a54f1216,0xea00a54f1217,0xec00a6501217,0xf400a7511218,0xfc00a8521219,0xfe00a8531219,0x10900b054131a,0x11100b055131b,0x11900b056131c,0x11b00b057131c,0x12100b057131d,0x12200b158131d,0x12f00b85a141e,0x13700bc5b141f,0x13900bf5c141f,0x12000ca58171b,0x11800c957171a,0x10f00c8561719,0x10700c6551718,0xff00c4541717,0xf600c1531716,0xef00c1521815,0xe600bd511814,0xde00b9501813,0xd500b44f1812]
  | 40 => #[0xc900ad4d1811,0xc300a94d1810,0xb700a14b180f,0xb0009d4b180e,0xa800974a190d,0x9e009049190c,0x94008848190b,0x89007f47190a,0x7e0076461909,0x6c0067451907,0x530050431905,0x340033411903,0x110010401a01,0x3c1a04,0x3a1a07,0x1500113a1b08,0x2f00283a1b09,0x3f00383a1b0a,0x34002d391b0a,0x44003b391b0b,0x520048391b0c,0x5f0052391b0d,0x640056381b0e,0x6f0060381b0f,0x7a0068381b10,0x8e0078381b12,0xa6008a391b14,0xa8008c391c14,0xc600a23a1c17,0xcf00a73a1c18,0xd200aa3b1c18,0xdb00af3b1c19,0xde00b13c1c19,0xe600b63c1c1a,0xf200bd3d1c1b,0xfa00c13d1c1c,0xfd00c33e1c1c,0xff00c53f1c1c,0x10800c83f1c1d,0x10a00ca401c1d,0x11400cf411c1e,0x11900d4421d1e,0x12c00de481d1f,0x12e00df491d1f,0x13000e04a1d1f,0x13200e14b1d1f,0x12a00df4b1d1e,0x12c00e04c1d1e,0x12e00e14d1d1e,0x10e00da4f1e19,0x10700d74f1e18,0xff00d44f1e17,0xf800d04f1e16,0xf100cd4f1e15,0xef00cb4e1e15,0xe800c74e1e14,0xe100c34e1e13,0xd700bd4d1e12,0xd000b84d1e11,0xcd00b64c1e11,0xc600b24c1e10,0xbf00ad4c1e0f,0xb600a64b1e0e,0xac009e4a1e0d]
  | 41 => #[0xa500994a1e0c,0x9b0090491e0b,0x950071251d1a,0xa2007a251d1b,0xae0083251d1c,0xaa007f241d1c,0xb50087241d1d,0xc1008f241d1e,0xda00a0291c1f,0xdd00a32a1c1f,0xe000a52b1c1f,0xd900a22c1c1e,0xdd00a52d1c1e,0xe000a72e1c1e,0xd900a42f1c1d,0xdd00a7301c1d,0xd600a4311c1c,0xd900a7321c1c,0xd300a4331c1b,0xcd00a1341c1a,0xcb00a1361c19,0xc3009c371b18,0xbd0099381b17,0xc1009c391b17,0xb80096391b16,0xaf0090391b15,0xb300943a1b15,0xae00913b1b14,0xa9008f3c1b13,0xa000893c1b12,0x9b00863d1b11,0x9300803d1b10,0x8e007d3e1b0f,0x8600773e1b0e,0x8100733f1a0d,0x78006c3f1a0c,0x6f00653f1a0b,0x6c0063401a0a,0x63005c401a09,0x5a0054401a08,0x51004c401a07,0x480044401a06,0x3e003b401a05,0x3e1901,0x3d1903,0x3b1907,0x900053a1808,0x2900233a1809,0x2e002739180a,0x1d001638180a,0x34002b38180b,0x3a003037180c,0x41003536180d,0x47003935180e,0x56004635180f,0x4e003e34180f,0x540043331810,0x60004c331711,0x580045321711,0x5f004a311712,0x580043301712,0x66004e301713,0x6c00532f1714,0x66004d2e1714]
  | 42 => #[0x6d00522d1715,0x7400562c1716,0x7b005b2b1717,0x83005f2a1718,0x7d005b291718,0x860060291619,0x81005b281619,0x7c0057271619,0x88006027161a,0x83005b26161a,0x8b006025161b,0x92006424161c,0x8d006023161c,0x99006823161d,0x95006422161d,0x2d1012,0x2f1010,0x31100f,0x31100e,0x320f0d,0x340f0c,0x360f0a,0x370f09,0x3a0e06,0x3e0e01,0xe000e400d01,0x460042420d05,0x4c0046420c06,0x590050430c07,0x5f0054430c08,0x650058430c09,0x70005f440c0a,0x75005f440b0b,0x7b0061440b0c,0x810063440b0d,0x860065440b0e,0x8c0067440b0f,0x920068440b10,0x950063440a11,0x9b0064440a12,0x980062430a12,0x9e0063430a13,0xa30064430a14,0xa90064430a15,0xa60063420a15,0xac0064420a16,0xad005c420917,0xaa005b410917,0xb0005c410918,0xb3005b400919,0xaf005b3f0919,0xb5005b3f091a,0xaf00523f081a,0xb100523e081b,0xb300523d081c,0xb000513c081c,0xb600513c081d,0xab00473b071d,0xa700473a071d,0xa9004639071e,0xa6004538071e,0xa2004437071e,0xa8004537071f,0x9b003a36061f]
  | 43 => #[0x98003935061f,0x94003834061f,0x90003633061f,0x8c003532061f,0x80002b32051f,0x7c002a31051f,0x77002830051f,0x7300262f051f,0x5c001a2f041e,0x5600172e041e,0x4f00142d041e,0x4600112d041d,0x2c031c,0x2c031b,0x2c031a,0x2c021a,0x2c0219,0x2c0218,0x2c0217,0x2c0216,0x2d0115,0x2d0114,0x2e0113,0x2e0112,0x2f0111,0x2f0011,0x300010,0x30000f,0x31000e,0x32000d,0x32000c,0x34000a,0x350009,0x360008,0x8700874e0110,0x950095510213,0x950095510214,0x990099520215,0x9d009d530216,0xab009d530317,0xad00a1540318,0xaf00a5550319,0xbf00a5550419,0xc100a555041a,0xc200a555041b,0xc400a956041b,0xc400a555041c,0xc500a956041c,0xc600a956041d,0xd500a956051d,0xd300a555051d,0xd500a555051e,0xe000a555061e,0xe100a154061f,0xe0009d53061f,0xde009952061f,0xe6009551071f,0xe4009050071f,0xe2008c4f071f,0xe500874e081e,0xe300824d081e,0xe1007d4c081e,0xdb00784b081d,0xe100784b091d]
  | 44 => #[0xdf00724a091d,0xd8006c49091c,0xd6006648091c,0xd1006648091b,0xcf005f47091b,0xca005f47091a,0xcc0066460a1a,0xc70066460a19,0xc50066450a19,0xbd0066440a18,0xb40065430a17,0xa9006a420b15,0xa00068410b14,0x970065400b13,0x900063400b12,0x85005e3f0b11,0x8100603f0c10,0x7a005d3f0c0f,0x7500583e0c0f,0x6d00543e0c0e,0x6500503e0c0d,0x5e004b3e0c0c,0x5700483e0d0b,0x4e00423e0d0a,0x45003b3e0d09,0x2f00273d0d08,0x30002a3e0d07,0x24001e3e0d06,0x11000e3e0d05,0x3e0e04,0x3e0e03,0x3e0e02,0x310030411103,0x50004c421206,0x5e0057431207,0x65005d431208,0x700066441209,0x77006b44120a,0x82007345120b,0x8d007d46130c,0x98008447130d,0x9e008847130e,0xa8008e48130f,0xb10094491310,0xb70097491311,0xba00994a1311,0xc3009d4b1312,0xc500a14b1412,0xce00a54c1413,0xd400a74c1414,0xd700a94d1414,0xdf00ac4e1415,0xe800af4f1416,0xee00b04f1417,0xf000b1501417,0xf900b3511418,0x10300ba521519,0x10500bb531519,0x10e00bc54151a,0x11600bd55151b,0x11e00be56151c,0x12000be57151c,0x12b00c558161d,0x12c00c559161d]
  | 45 => #[0x13d00c65b161f,0x12400d558191b,0x11c00d357191a,0x11300d1561919,0x10b00cf551918,0x10200cc541917,0xf900c8531916,0xf100c5521915,0xe800c0511914,0xe000be501a13,0xd700b94f1a12,0xcc00b14d1a11,0xc500ad4d1a10,0xb900a44b1a0f,0xb200a04b1a0e,0xa800994a1a0d,0x9e0091491a0c,0x940089481a0b,0x8a0080471a0a,0x800078461b09,0x6d0068451b07,0x540051431b05,0x340033411b03,0x3d1b03,0x3c1c04,0x3c1c05,0x3b1c06,0x3a1c07,0x1800133a1c08,0x30002a3a1c09,0x4100393a1c0a,0x36002e391c0a,0x46003d391c0b,0x540049391c0c,0x600054391c0d,0x650058381c0e,0x710061381c0f,0x7c006a381c10,0x90007a381c12,0x9e0086391c13,0xa9008f391d14,0xb30095391d15,0xbc009b391d16,0xc800a43a1d17,0xd100aa3a1d18,0xd400ad3b1d18,0xdd00b23b1d19,0xe000b43c1d19,0xe800b93c1d1a,0xf400c03d1d1b,0xfc00c43d1d1c,0xff00c63e1d1c,0x10200c83f1d1c,0x10a00cc3f1d1d,0x10c00ce401d1d,0x11700d2411d1e,0x12f00e2481e1f,0x13000e3491e1f,0x13200e44a1e1f,0x13400e54b1e1f,0x12c00e34b1e1e,0x12e00e44c1e1e,0x13000e54d1e1e,0x12800e34d1e1d]
  | 46 => #[0x12a00e44e1e1d,0x12200e14e1e1c,0x11b00df4e1e1b,0x11d00e04f1e1b,0x11500dd4f1e1a,0x9f0077251c1b,0xab007f251c1c,0xa7007c241c1c,0xb20084241c1d,0xbe008b241c1e,0xd7009c291b1f,0xda009f2a1b1f,0xdd00a22b1b1f,0xd7009f2c1b1e,0xda00a12d1b1e,0xdd00a42e1b1e,0xd700a12f1b1d,0xda00a4301b1d,0xd400a1311b1c,0xd700a3321b1c,0xd100a1331b1b,0xce009d331a1b,0xc9009b341a1a,0xc30098351a19,0xc6009b361a19,0xc10099371a18,0xbb0096381a17,0xbf0099391a17,0xb100913a1a15,0xac008f3b1a14,0xa6008a3c1913,0x9d00843c1912,0x9900823d1911,0x90007c3d1910,0x8c007a3e190f,0x8300733e190e,0x7f00713f190d,0x77006b3f190c,0x6e00643f190b,0x6b006240190a,0x62005a401809,0x590052401808,0x50004b401807,0x460043401806,0x3d003a401805,0x3e1701,0x3d1703,0x3c1705,0x3b1706,0x3b1707,0x3a1708,0x2700213a1709,0x2a002239160a,0x16000f38160a,0x30002638160b,0x36002b37160c,0x3c002f36160d,0x42003435160e,0x51004135160f,0x49003934160f,0x4f003d331610,0x5d0049331611,0x560042321611,0x590043311512]
  | 47 => #[0x52003c301512,0x600048301513,0x66004c2f1514,0x6000462e1514,0x67004b2d1515,0x6e004f2c1516,0x7500532b1517,0x7800532a1418,0x72004e291418,0x7f0057291419,0x790053281419,0x74004e271419,0x80005727141a,0x7b005226141a,0x82005625141b,0x8a005b24141c,0x80005123131c,0x87005522131d,0x2d0e12,0x2f0d10,0x310d0f,0x310d0e,0x320d0d,0x340d0c,0x360c0a,0x370c09,0x390c06,0x3a0b06,0x3e0b01,0xe000d400a01,0x44003f420a05,0x4a0043420a06,0x56004a430907,0x5b004d430908,0x61004f430909,0x6c005544090a,0x71005744090b,0x77005844090c,0x75005244080c,0x7a005244080d,0x7f005344080e,0x85005344080f,0x8a0053440810,0x8f0053440811,0x8c004a440711,0x91004a440712,0x8d004a430712,0x92004a430713,0x97004a430714,0x9c004a430715,0x99004a420715,0x9d0040420617,0x9a0040410617,0x9f0040410618,0xa10040400619,0x9d00403f0619,0xa200403f061a,0x9a00363f051a,0x9b00363e051b,0x9c00353d051c,0x9800353c051c,0x9d00353c051d,0x8e002a3b041d,0x8a002a3a041d]
  | 48 => #[0x8b002939041e,0x87002838041e,0x88002837041f,0x74001d36031f,0x70001c35031f,0x6b001a34031f,0x49000c32021f,0x43000b31021f,0x3b000930021f,0x3300062f021f,0x2f011e,0x2e011e,0x2d011e,0x2d011d,0x2d001d,0x2c001c,0x2c001b,0x2c001a,0x2c0019,0x2c0018,0x2c0017,0x2c0016,0x2d0015,0x2d0014,0x2e0013,0x2e0012,0x500050450205,0x9b00874e0410,0xb20095510513,0xb50095510514,0xba0099520515,0xc6009d530616,0xc9009d530617,0xce00a1540618,0xd300a5550619,0xda00a5550719,0xdd00a555071a,0xe000a555071b,0xe200a956071b,0xe400a555071c,0xe500a956071c,0xe800a956071d,0xf000a956081d,0xee00a555081d,0xf200a555081e,0xf800a555091e,0xfa00a154091f,0xf9009d53091f,0xf7009952091f,0xfb0095510a1f,0xfa0090500a1f,0xf8008c4f0a1f,0xf700874e0b1e,0xf500824d0b1e,0xf3007d4c0b1e,0xec00784b0b1d,0xea00724a0b1d,0xe70078490c1c,0xe50078480c1c,0xdf0078480c1b,0xdd0078470c1b,0xd70078470c1a,0xd50077460c1a,0xd3007f460d19]
  | 49 => #[0xd0007e450d19,0xc8007d440d18,0xbf007b430d17,0xb60079420d16,0xb3007d420e15,0xa90079410e14,0x9f0075400e13,0x980072400e12,0x8d006b3f0e11,0x8600683f0e10,0x8100673f0f0f,0x7b00633e0f0f,0x74005e3e0f0e,0x6c00593e0f0d,0x6300533e0f0c,0x5b004d3e0f0b,0x5200463e0f0a,0x4a00403e1009,0x35002d3d1008,0x35002f3e1007,0x2800233e1006,0x1700143e1005,0x3e1004,0x3e1003,0x3e1102,0x3f003c420c04,0x460041420c05,0x53004d430d06,0x65005b440d08,0x700063450d09,0x760066450d0a,0x7a006a460d0a,0x80006c460d0b,0x8a0072470d0c,0x8b0075470e0c,0x94007a480e0d,0x9a007c480e0e,0xa30080490e0f,0xa600824a0e0f,0xac00834a0e10,0xb400864b0e11,0xb700874c0e11,0xbd00874c0e12,0xc2008e4d0f12,0xca00904e0f13,0xcf00904e0f14,0xd200914f0f14,0xd700914f0f15,0xda0091500f15,0xe20095510f16,0xe70095510f17,0xe90099520f17,0xf10099521018,0xf4009d531018,0xfb00a1541019,0xfd00a5551019,0x10300a555101a,0x10500a956101a,0x10a00a956101b,0x10c00ad57101b,0x11700b158111c,0x12000b85a111d,0x12700bc5b111e,0x12b00bc5b121e]
  | 50 => #[0x13400c25d121f,0x13700c25d131f,0x11900b758141b,0xf200bb521616,0xea00b9511615,0xd800b14f1613,0xd000ad4e1612,0xc400a64c1611,0xbe00a34c1610,0xb4009d4b160f,0xb3009c4a170f,0xac00984a170e,0xa2009149170d,0x99008a48170c,0x8e008247170b,0x84007946170a,0x790070451709,0x72006b451708,0x660061441707,0x590055431706,0x440042421804,0x3e1802,0x2700213b1908,0x3800323b1909,0x46003e3b190a,0x5300493b190b,0x57004c3a190c,0x6200563a190d,0x6d005e3a190e,0x7900693a1a0f,0x8300703a1a10,0x91007c3b1a11,0x9a00833b1a12,0xa300893b1a13,0xb000923c1a14,0xb800983c1a15,0xc1009d3c1a16,0xcd00a53d1a17,0xd700ad3d1b18,0xda00af3e1b18,0xe200b33e1b19,0xe500b63f1b19,0xed00ba3f1b1a,0xf000bc401b1a,0xf800c0401b1b,0xfa00c1411b1b,0x10200c5411b1c,0x10400c6421b1c,0x10e00cb431b1d,0x11000cc441b1d,0x11a00d0451b1e,0x11e00d5461c1e,0x12000d6471c1e,0x13100de4c1c1f,0x13300df4d1c1f,0x13500e04e1c1f,0x12d00de4e1c1e,0x12f00df4f1c1e,0x13100e0501c1e,0x12c00e2501d1d,0x12e00e3511d1d,0x12600e1511d1c,0x11f00df511d1b,0x11800dd511d1a]
  | 51 => #[0x11000da511d19,0x10900d7511d18,0x10200d4511d17,0xf900d0501d16,0xf200cc501d15,0xeb00c9501d14,0xe900c74f1d14,0xe200c34f1d13,0xdb00bf4f1d12,0xd800bd4e1d12,0xd200b94e1d11,0xc800b24d1d10,0xc100ae4d1d0f,0xb800a74c1d0e,0xae009f4b1d0d,0xa7009b4b1d0c,0x9d00934a1d0b,0x94008b491e0a,0x890082481e09,0x6f00572a1e15,0x77005d291e16,0x850068291e17,0x8d006e281e18,0x950073271e19,0xa1007c271e1a,0xad0085271e1b,0xb8008d271e1c,0xc30094271e1d,0xce009b271e1e,0xd2009e281e1e,0xcf009b281d1e,0xe600ab2c1d1f,0xe900ae2d1d1f,0xec00b02e1d1f,0xef00b32f1d1f,0xe600ad2f1d1e,0xe900b0301d1e,0xec00b2311d1e,0xef00b5321d1e,0xe500af321d1d,0xe800b2331d1d,0xeb00b4341d1d,0xe500b2351d1c,0xe200b2371d1b,0xd900ac371d1a,0xd700ac391d19,0xda00af3a1d19,0xca00a53b1c17,0xcd00a83c1c17,0xc400a23c1c16,0xbf00a03d1c15,0xb7009a3d1c14,0xbb009e3e1c14,0xb200983e1c13,0xad00963f1c12,0xa500903f1c11,0xa1008e401c10,0x990087401c0f,0x900081401c0e,0x8c007e411c0d,0x830078411c0c,0x7b0071411c0b,0x72006a411c0a,0x690062411b09]
  | 52 => #[0x60005b411b08,0x580053411b07,0x4f004b411b06,0x460043411b05,0x3d003b411b04,0x391a08,0x1b0015391a09,0x371a0a,0x2b0023371a0b,0x330029361a0c,0x24001b351a0c,0x2e0023341a0d,0x420035341a0e,0x47003933190f,0x3d002f32190f,0x4f003e321910,0x560044311911,0x4e003c301911,0x5600422f1912,0x5e00482e1913,0x65004e2d1914,0x5f00472c1914,0x6d00532c1915,0x67004d2b1915,0x6f00532a1916,0x7c005d2a1917,0x770058291917,0x7b005a281818,0x7d005a261819,0x85005f25181a,0x80005a24181a,0x8d006424181b,0x88006023181b,0x90006422181c,0x510034291316,0x48002e2a1315,0x48002f2c1314,0x34001f2c1313,0x3600222e1312,0x2c001a2f1311,0x2500152f1211,0x17000a301210,0x20001232120f,0x32120e,0x33120d,0x35120c,0x35120b,0x37110a,0x381109,0x381108,0x391107,0x3b1105,0x3c1104,0x3d1103,0x5d0054420f08,0x640059420f09,0x6b005d420f0a,0x69005b420e0a,0x700060420e0b,0x770064420e0c,0x7e0068420e0d,0x85006b420e0e,0x8b006e420e0f,0x920071420e10]
  | 53 => #[0x960070420d11,0x990070410d12,0xa00072410d13,0xa30072400d14,0xaa0074400d15,0xa600713f0d15,0xa9006d3f0c16,0xb0006f3f0c17,0xac006d3e0c17,0xb3006f3e0c18,0xaf006d3d0c18,0xb6006e3d0c19,0xb2006c3c0c19,0xae00663c0b19,0xb100653b0b1a,0xb400653a0b1b,0xb70065390b1c,0xb30063380b1c,0xba0065380b1d,0xb1005c370a1d,0xae005a360a1d,0xb1005a350a1e,0xad0058340a1e,0xa90056330a1e,0xb10058330a1f,0xa2004d31091f,0x9e004b30091f,0x9a00492f091f,0x8e003e2e081f,0x8a003c2d081f,0x85003a2c081f,0x6e002b2b071e,0x6800282a071e,0x5e00232a071d,0x57002029071d,0x3b001029061c,0x29000929061b,0x29061a,0x290619,0x290519,0x2a0518,0x2a0517,0x2a0516,0x2b0415,0x2b0414,0x2c0414,0x2c0413,0x2d0412,0x2e0411,0x2f0310,0x2f030f,0x30030e,0x31030d,0x32020c,0x33020b,0x950095510015,0x990099520016,0x990099520017,0x9d009d530018,0x9d009d530019,0x9d009d53011a,0x9d009d53011b,0xa100a154011b,0xa100a154011c]
  | 54 => #[0x9d009d53011c,0x9d009d53011d,0x9d009d53021d,0x9d009d53021e,0x99009952021e,0x99009952021f,0xae009551031f,0xae009050031f,0xad008c4f031f,0xbf00874e041f,0xbd00824d041f,0xbc007d4c041f,0xba00784b041f,0xc500784b051e,0xc300724a051e,0xc1006c49051e,0xbc006648051d,0xba005f47051d,0xc3005f47061d,0xc1005846061d,0xbd005846061c,0xbb005045061c,0xb4004844061b,0xae004043061a,0xb5004a43071a,0xad004a420719,0xaa004a410719,0xa5004a410718,0x9d0049400717,0x9400483f0716,0x9300503f0815,0x89004e3e0814,0x83004c3e0813,0x7d004b3e0812,0x7700483d0812,0x75004c3d0911,0x6e00493d0910,0x6600463d090f,0x6000413c090f,0x58003d3c090e,0x4f00383c090d,0x4600323c090c,0x4900363c0a0c,0x3f002f3c0a0b,0x3400273c0a0a,0x26001c3c0a09,0x13000b3c0a08,0x3c0a07,0x3d0a06,0x3d0b05,0x3d0b04,0x3d0b03,0x68005f441008,0x730068451009,0x79006c45100a,0x7e007046100a,0x84007346100b,0x8e007a47100c,0x97008048100d,0x9d008348100e,0xa8008b49110f,0xab008d4a110f,0xb100904a1110,0xba00944b1111]
  | 55 => #[0xbd00964c1111,0xc300974c1112,0xc500994d1112,0xce009b4e1113,0xd3009c4e1114,0xd6009d4f1114,0xdc009e4f1115,0xe000a5501215,0xe800a6511216,0xee00a7511217,0xf000a7521217,0xf600a8521218,0xf800a8531218,0x10000a8541219,0x10200a9551219,0x10b00b055131a,0x10d00b056131a,0x11300b056131b,0x11500b057131b,0x11c00b158131c,0x12400b559131d,0x12600b85a131d,0x13d00c25d151f,0x10d00c7551719,0x10500c5541718,0xfc00c2531717,0xf400c0521716,0xeb00bc511715,0xed00c0511815,0xe400bc501814,0xdb00b74f1813,0xd200b24e1812,0xc700ab4c1811,0xc000a74c1810,0xb4009e4a180f,0xad009a4a180e,0xa4009449190d,0x9a008d48190c,0x90008447190b,0x85007c46190a,0x7a0072451909,0x73006c451908,0x670062441907,0x5a0056431906,0x450043421904,0x3e1a02,0x2a00253b1b08,0x3b00343b1b09,0x4900413b1b0a,0x55004c3b1b0b,0x5a004f3a1b0c,0x6500593a1b0d,0x7000623a1b0e,0x8400723a1b10,0x9c00853b1b12,0xa5008b3b1b13,0xb300973c1c14,0xbc009d3c1c15,0xd000aa3d1c17,0xd900af3d1c18,0xdc00b23e1c18,0xe400b63e1c19,0xe700b93f1c19,0xef00bd3f1c1a]
  | 56 => #[0xf200bf401c1a,0xfa00c3401c1b,0xfc00c5411c1b,0x10400c8411c1c,0x10600ca421c1c,0x11000ce431c1d,0x11200d0441c1d,0x12100d9461d1e,0x13400e24c1d1f,0x13500e34d1d1f,0x13700e44e1d1f,0x13000e24e1d1e,0x13100e34f1d1e,0x13300e4501d1e,0x11200dd511e19,0x10b00da511e18,0x10400d7511e17,0xfa00d2501e16,0xf300cf501e15,0xec00cb501e14,0xea00c94f1e14,0xe300c54f1e13,0xdc00c14f1e12,0xd900bf4e1e12,0xd300bb4e1e11,0xc900b44d1e10,0xc200b04d1e0f,0xb900a84c1e0e,0xaf00a14b1e0d,0xa8009c4b1e0c,0x9e00944a1e0b,0x74005a291d16,0x820065291d17,0x8a006b281d18,0x920070271d19,0x9e0079271d1a,0xaa0082271d1b,0xb6008a271d1c,0xc10091271d1d,0xe600aa2d1c1f,0xea00ad2e1c1f,0xed00af2f1c1f,0xe300aa2f1c1e,0xe600ac301c1e,0xe900af311c1e,0xec00b1321c1e,0xe300ac321c1d,0xe600af331c1d,0xe900b1341c1d,0xe300ae351c1c,0xe000ae371c1b,0xd700a9371c1a,0xd500aa391c19,0xd800ac3a1c19,0xc800a23b1b17,0xcb00a53c1b17,0xc300a03c1b16,0xbe009e3d1b15,0xb500983d1b14,0xb9009b3e1b14,0xb100963e1b13,0xac00943f1b12,0xa4008e3f1b11,0xa0008c401b10]
  | 57 => #[0x970086401b0f,0x8f0080401b0e,0x89007b411a0d,0x810075411a0c,0x79006f411a0b,0x710068411a0a,0x680061411a09,0x60005a411a08,0x570052411a07,0x4e004b411a06,0x460043411a05,0x3d003b411a04,0x340033411a03,0x391808,0x14000f391809,0x37180a,0x26001d37180b,0x2e002436180c,0x1c001335180c,0x27001d34180d,0x3d003034180e,0x45003633180f,0x3a002c32180f,0x4c003b321810,0x51003e311711,0x480036301711,0x50003c2f1712,0x5800412e1713,0x5f00472d1714,0x5800402c1714,0x67004c2c1715,0x6000462b1715,0x68004b2a1716,0x7600562a1717,0x700051291717,0x780056281718,0x760052261619,0x7e005725161a,0x78005224161a,0x86005b24161b,0x80005723161b,0x88005c22161c,0x90006021161d,0x460029291116,0x3c00232a1115,0x3e00252c1114,0x1c000b2c1013,0x2200102e1012,0x1200052f1011,0x301010,0xc000332100f,0x32100e,0x330f0d,0x350f0c,0x350f0b,0x370f0a,0x380f09,0x380f08,0x390f07,0x3b0e05,0x3c0e04,0x3d0e03,0x370034410d04,0x53004a420c07]
  | 58 => #[0x59004f420c08,0x600053420c09,0x670057420c0a,0x6c0058420b0b,0x72005b420b0c,0x78005d420b0d,0x7f0060420b0e,0x850062420b0f,0x8b0064420b10,0x8e0060420a11,0x91005f410a12,0x970060410a13,0x9a0060400a14,0xa00061400a15,0x9c005f3f0a15,0xa200603f0a16,0xa400593f0917,0xa000583e0917,0xa600593e0918,0xa200573d0918,0xa800583d0919,0xa400573c0919,0xa700563b091a,0xa1004e3b081a,0xa3004e3a081b,0xa5004d39081c,0xa2004c38081c,0xa8004d38081d,0x9d004337071d,0x99004236071d,0x9b004135071e,0x97004034071e,0x9a003f33071f,0x88003331061f,0x83003130061f,0x7f002f2f061f,0x6e00232e051f,0x6800212d051f,0x62001f2c051f,0x40000e2b041e,0x36000a2a041e,0x2600062a041d,0x12000129041d,0x29031c,0x29031b,0x29031a,0x29021a,0x290219,0x2a0218,0x2a0217,0x2a0216,0x2b0115,0x2b0114,0x2c0114,0x2c0113,0x2d0112,0x2e0111,0x2e0011,0x2f0010,0x2f000f,0x30000e,0x31000d,0x33000b,0x7d007d4c010e]
  | 59 => #[0x8700874e0111,0x8c008c4f0211,0x8d008c4f0212,0x900090500213,0x950095510215,0x990099520216,0xa90099520317,0xac009d530318,0xac009d530319,0xbc009d530419,0xbe009d53041a,0xbf009d53041b,0xc100a154041b,0xc200a154041c,0xc1009d53041c,0xc2009d53041d,0xd0009d53051d,0xd2009d53051e,0xd1009952051e,0xdc009952061e,0xdd009551061f,0xdb009050061f,0xd9008c4f061f,0xe100874e071f,0xdf00824d071f,0xdd007d4c071f,0xdb00784b071f,0xdf00784b081e,0xdd00724a081e,0xdb006c49081e,0xd4006648081d,0xd2005f47081d,0xd8005f47091d,0xd6005d46091d,0xd1005d46091c,0xcf005d45091c,0xc8005d44091b,0xc0005d43091a,0xc50066430a1a,0xbd0065420a19,0xba0064410a19,0xb40064410a18,0xac0063400a17,0x9f00663f0b15,0x9500623e0b14,0x8e00603e0b13,0x87005d3e0b12,0x82005a3d0b12,0x7b00573d0b11,0x7700583d0c10,0x6f00543d0c0f,0x69004f3c0c0f,0x6100493c0c0e,0x5800443c0c0d,0x4f003d3c0c0c,0x4700393c0d0b,0x3c00303c0d0a,0x2f00263c0d09,0x1f00173c0d08,0x3c0d07,0x3d0d06,0x3d0d05,0x3d0e04,0x42003f421104]
  | 60 => #[0x490046421205,0x570052431206,0x6a0061441208,0x75006b451209,0x7b006f45120a,0x80007346120a,0x86007746120b,0x91008047130c,0x9b008748130d,0xa1008b48130e,0xab009149130f,0xae00934a130f,0xb400964a1310,0xbd009b4b1311,0xc0009d4c1311,0xc6009f4c1312,0xca00a54d1412,0xd300a84e1413,0xd900aa4e1414,0xdb00ac4f1414,0xe200ad4f1415,0xe400af501415,0xec00b1511416,0xf200b2511417,0xf500b3521417,0xfb00b4521418,0xfd00b5531418,0x10700bc541519,0x11000bd55151a,0x11800bd56151b,0x12200be58151c,0x14300cd5d171f,0x12200d058181b,0x11100d0551919,0x10900cd541918,0x10000ca531917,0xf700c7521916,0xee00c3511915,0xe600bf501914,0xde00bc4f1a13,0xd500b74e1a12,0xc900af4c1a11,0xc200ab4c1a10,0xb600a24a1a0f,0xaf009d4a1a0e,0xa50096491a0d,0x9b008e481a0c,0x910085471a0b,0x86007d461a0a,0x7b0074451b09,0x74006e451b08,0x680063441b07,0x5b0057431b06,0x450043421b04,0x3d1c03,0x3d1c04,0xa00073c1c06,0x10000d3b1c07,0x2b00263b1c08,0x3c00363b1c09,0x4a00423b1c0a,0x57004d3b1c0b,0x5b00513a1c0c,0x67005a3a1c0d]
  | 61 => #[0x7100643a1c0e,0x8600743a1c10,0x9400803b1c11,0x9d00873b1c12,0xa6008d3b1c13,0xb500993c1d14,0xbe009f3c1d15,0xc600a53c1d16,0xd200ad3d1d17,0xda00b23d1d18,0xde00b53e1d18,0xe600b93e1d19,0xe900bc3f1d19,0xf100c03f1d1a,0xf400c2401d1a,0xfc00c6401d1b,0xfe00c8411d1b,0x10600cc411d1c,0x10800cd421d1c,0x11300d2431d1d,0x11500d3441d1d,0x13600e64c1e1f,0x13800e74d1e1f,0x13900e84e1e1f,0x13200e64e1e1e,0x13400e74f1e1e,0x13500e8501e1e,0x12e00e6501e1d,0x13000e7511e1d,0x12800e5511e1c,0x12100e2511e1b,0x11900e0511e1a,0x6c00542a1d15,0xa7007e271c1b,0xb30086271c1c,0xbe008d271c1d,0xe300a82c1c1f,0xe400a72d1b1f,0xe700a92e1b1f,0xea00ab2f1b1f,0xe000a62f1b1e,0xe300a9301b1e,0xe600ab311b1e,0xe900ae321b1e,0xe000a9321b1d,0xe300ab331b1d,0xe600ad341b1d,0xe000ab351b1c,0xdb00a8371a1b,0xd300a3371a1a,0xd600a6381a1a,0xcd00a1381a19,0xd000a4391a19,0xd400a63a1a19,0xcb00a13a1a18,0xce00a43b1a18,0xc6009f3b1a17,0xc900a23c1a17,0xbc009b3d1a15,0xb400963d1a14,0xb700993e1a14,0xad00913e1913,0xa9008f3f1912,0xa1008a3f1911]
  | 62 => #[0x9d0088401910,0x95008240190f,0x8d007c40190e,0x88007a41190d,0x80007441190c,0x78006d41190b,0x70006741190a,0x67005f411809,0x5e0058411808,0x560051411807,0x4d0049411806,0x450042411805,0x3c003a411804,0x3c1704,0x3a1706,0x3a1707,0x391708,0x10000a391709,0x37160a,0x1f001737160b,0x28001d36160c,0x11000935160c,0x1f001434160d,0x37002a34160e,0x3f003033160f,0x33002532160f,0x460035321610,0x4e003a311611,0x450032301611,0x4900342f1512,0x51003a2e1513,0x59003f2d1514,0x5100382c1514,0x6000442c1515,0x59003e2b1515,0x6100432a1516,0x6f004e2a1517,0x690049291517,0x6c0049281418,0x75004d25141a,0x7d005224141b,0x7f005222141c,0x7b004d22131c,0x2f0015290e16,0x23000d2a0e15,0x2700112c0e14,0x2c0e13,0x2e0e12,0x2f0d11,0x300d10,0x320d0f,0x320d0e,0x330d0d,0x350d0c,0x350c0b,0x370c0a,0x380c09,0x380c08,0x390c07,0x3a0c06,0x3b0b05,0x3c0b04,0x350032410a04,0x490041420906]
  | 63 => #[0x4f0045420907,0x550048420908,0x5c004b420909,0x62004e42090a,0x68005042090b,0x6e005242090c,0x6c004d42080c,0x71004e42080d,0x77004f42080e,0x7d005042080f,0x820051420810,0x880052420811,0x840049420711,0x860049410712,0x8b0049410713,0x8d0049400714,0x930049400715,0x8e00483f0715,0x93003f3f0617,0x8f003f3e0617,0x94003f3e0618,0x90003e3d0618,0x96003e3d0619,0x92003d3c0619,0x93003d3b061a,0x8a00333b051a,0x8b00333a051b,0x8d003239051c,0x89003138051c,0x8e003238051d,0x7e002737041d,0x7a002636041d,0x76002434041e,0x77002333041f,0x62001732031f,0x5c001631031f,0x56001430031f,0x2800042e021f,0x1900012d021f,0x2c021f,0x2b011e,0x2a011e,0x2a011d,0x29001d,0x29001c,0x29001b,0x29001a,0x290019,0x2a0018,0x2a0017,0x2a0016,0x2b0015,0x2b0014,0x2c0014,0x2c0013,0x2d0012,0x8f007d4c040e,0x9e00874e0411,0xa6008c4f0511,0xa9008c4f0512,0xaf0090500513,0xb80095510515,0xc00099520615,0xc30099520616]
  | 64 => #[0xc60099520617,0xcc009d530618,0xcf009d530619,0xd6009d530719,0xd9009d53071a,0xdc009d53071b,0xde00a154071b,0xe200a154071c,0xe0009d53071c,0xe3009d53071d,0xea009d53081d,0xf3009952091e,0xf5009551091f,0xf3009050091f,0xf1008c4f091f,0xf600874e0a1f,0xf400824d0a1f,0xf2007d4c0a1f,0xf000784b0a1f,0xf100784b0b1e,0xef00724a0b1e,0xed0070490b1e,0xe50070480b1d,0xe3006f470b1d,0xe1006f460b1d,0xe00078460c1c,0xde0077450c1c,0xd60077440c1b,0xce0076430c1a,0xc9007c420d19,0xc6007b410d19,0xc0007a410d18,0xb70077400d17,0xad00733f0d16,0xa900773f0e15,0x9e00713e0e14,0x97006e3e0e13,0x90006b3e0e12,0x8b00683d0e12,0x8400643d0e11,0x7c005f3d0e10,0x76005e3d0f0f,0x7000593c0f0f,0x6800533c0f0e,0x5f004d3c0f0d,0x5500463c0f0c,0x4b003e3c0f0b,0x4000353c0f0a,0x36002d3c1009,0x2600203c1008,0xe000a3c1007,0x12000e3d1006,0x3d1005,0x3d1004,0x3d1003,0x3e1101]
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
  k < 4152 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_4128 : ∀ i : Fin 24, validPacked (4128+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 4152) : validPacked i := by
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

def localPhase0 : Phase := ⟨0,64,96,24⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1c001b001a00190018001700160015001500140013001200110010000f000e,0x260025002400240023002300220022002100210020001f001f001e001e001d,0x2e002e002e002d002d002d002d002c002b002a002a002a0029002800270027,0x3400330033003200320032003100310030003000300030003000300030002f,0x40003f003e003d003c003b003b003a00390038003700360035003500350034,0x4d004c004b004a004900480047004600460045004500440043004200410041,0x5c005b005a00590058005800570056005500540053005200510050004f004e,0x6a00690069006800670066006500640063006200610060005f005e005d005c,0x770077007600760075007400730072007200710070006f006e006d006c006b,0x82008100800080007f007e007d007d007c007b007b007a007a007900790078,0x8b008a008a0089008900880088008700860085008500840084008300830083,0x930093009300920092009100910090008f008e008e008d008d008d008c008b,0x9c009b009b009a009a00990099009900980098009700970096009500950094,0xa700a600a500a400a300a300a200a100a100a000a0009f009e009e009d009d,0xb500b400b300b200b100b100b000af00ae00ae00ad00ac00ab00aa00a900a8,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0xd000d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0xdc00db00db00da00d900d900d800d800d700d700d600d500d400d300d200d1,0xe200e200e200e100e100e100e100e100e000df00df00df00de00dd00dd00dd,0xea00e900e900e800e700e700e600e600e500e500e400e400e400e300e300e3,0xf600f500f400f300f300f200f100f100f000ef00ee00ed00ec00ec00eb00ea,0x10301020101010000ff00ff00fe00fd00fc00fb00fb00fa00f900f800f700f7,0x10f010f010e010d010c010c010b010a01090109010801070106010501050104,0x11b011a011a0119011801170116011501140113011201110110010e010f010f,0x12a012a0129012801270126012501240123012201210120011f011e011d011c,0x1380137013601350134013301320132013101300130012f012e012d012c012b,0x13f013f013f013e013e013e013e013e013d013d013c013c013b013a01390139,0x1430143014301420141014101410140013f013f013f013f013f013f013f013f,0x14f014e014d014c014b014a0149014901480148014701470146014501450144,0x15c015c015b015a015901580157015601550154015401530152015101500150,0x16b016a01690168016701660165016401630163016201610160015f015e015d,0x1790178017701760175017401730173017201710170016f016e016d016c016b,0x183018301820182018101800180017f017f017e017d017d017c017b017a017a,0x18f018e018e018d018c018b018a018a01890188018801870187018601850184,0x199019801980197019701960196019501940193019301920192019101910190,0x1a301a301a201a101a101a001a0019f019e019e019d019c019c019b019b019a,0x1ac01ab01ab01aa01aa01a901a901a801a701a701a601a501a401a401a401a3,0x1b801b701b601b501b401b401b301b201b201b101b001af01ae01ae01ad01ad,0x1c601c501c401c301c201c101c001bf01be01be01bd01bc01bb01ba01ba01b9,0x1d501d401d301d201d101d001cf01cf01ce01cd01cc01cb01ca01c901c801c7,0x1e301e301e201e201e101e001df01de01dd01dc01db01da01d901d801d701d6,0x1ec01eb01eb01eb01ea01ea01e901e901e801e801e701e601e601e501e501e4,0x1f201f101f101f101f101f001f001ef01ee01ee01ee01ee01ee01ed01ed01ed,0x1fa01f901f901f801f801f701f701f601f501f401f401f401f301f301f201f2,0x2050204020402030203020202020201020001ff01fe01fd01fc01fb01fb01fa,0x2140213021202110210020f020e020d020c020b020b020a0209020802070206,0x21f021e021d021d021c021b021a021a021902180217021602160215]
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

def localPhase1 : Phase := ⟨0,32,120,24⟩
def refs1 : Array ℕ := #[0x22d022c022c022b022a02290228022702260225022402240223022202210220,0x23a023902380237023602350235023402340233023202310230022f022e022e,0x2490248024802470246024502440243024202410240023f023e023d023c023b,0x252025202520251025002500250024f024e024d024d024c024c024b024a024a,0x257025702570256025502560255025502540253025302530253025302530253,0x260025f025f025e025e025d025d025d025c025c025b025b025a025902580257,0x270026f026e026d026c026b026a026902680267026602650264026302620261,0x27f027e027d027c027b027a0279027802770277027602750274027302720271,0x28d028c028c028b028a0289028802870286028502840283028202810280027f,0xf7029902980297029602950295029402940293029202910290028f028e028e,0x2a402a302a202a202a102a0029f029f029e029d029d029c029c029b029b029a,0x2ad02ac02ac02ab02ab02aa02aa02a902a802a702a702a602a602a502a502a5,0x940093009302b402b402b302b302b202b102b102b002b002af02ae02ae02ad,0x2ba02b902b902b802b802b702b600990098009802b500970096009600950094,0x2c402c402c302c202c102c102c002bf02bf02be02be02bd02bc02bc02bb02bb,0xb500b400b300b200b102c900b002c800ae02c700ad02c600ab00a900a902c5,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0x2ca00d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0x2d602d502d502d402d302d302d202d202d102d102d002cf02ce02cd02cc02cb,0xe300e300e300e300e200e200e200e202d802d802d800e002d802d702d702d7,0x2e002e002df02de02de02dd02dd02dc02db02da02da02da02d900e400e400e4,0x2ed02ec02eb02ea02ea02e902e802e802e702e702e602e502e402e302e202e1,0x2fa02f902f802f702f602f602f502f402f302f202f202f102f002ef02ee02ee,0x30603060305030403030303030203010300030002ff02fe02fd02fc02fc02fb,0x31203110310030f030e030d030c030b030a0309030803070304030503060306,0x31d031c031b031b031a03190319031803180317031603160315031403130313,0x32a0329032903280327032603250325032403230323032203210320031f031e,0x333033303330333033203310331033103300330032f032f032e032d032c032b,0x338033803380337033603360336033603350335033403340334033403340334,0x34503440343034203410340033f033e033d033d033c033c033b033a033a0339,0x352035203510350034f034e034d034c034b034a034a03490348034703460346,0x36203610360035f035e035d035c035b035a0359035803570356035503540353,0x36e036d036d036c036b036a0369036903680367036603660365036403630362,0x37a037a037903790378037703770376037503740373037203710370036f036f,0x3840383038303830382038203810380037f037f037e037d037d037c037c037b,0x38e038d038d038c038c038b038b038a03890388038803870387038603860385,0x396039603960395039503940394039303920391039103900390038f038f038e,0x3a0039f039f039e039e039d039d039d039c039b039a039a0399039803980397,0x3ac03ab03aa03a903a803a803a703a603a503a403a403a303a203a203a103a1,0x1c703b903b803b703b603b503b403b303b203b203b103b003af03ae03ae03ad,0x3bd01d401d303bc01d101d003bb01cf01ce03ba01cc01cb01ca01c901c801c7,0x3cc03cb03ca03c903c803c703c603c503c403c303c203c103c003bf03be03be,0x3d803d703d703d603d503d503d403d303d203d103d003cf03cf03ce03ce03cd,0x3de03dd03dd03dd03dc03dc03dc03dc03db03da03da03da03da03d903d903d9,0x3e603e503e403e303e203e203e103e103e003e003e003df03df03de03de03de,0x37b03f103f003ef03ef03ee03ee03ed03ec03eb03ea03ea03e903e903e803e7,0x3fd03fd03fc03fb03fa03f903f803f703f703f603f503f403f303f303f203f2,0x220022004090408040704070406040504040007040304020401040003ff03fe]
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

def localPhase2 : Phase := ⟨32,32,120,24⟩
def refs2 : Array ℕ := #[0x410040f040f040e040d040c02280228040b040a022402240223022202210220,0x41d041c041b041a041904180418041704170416041504150414041304120411,0x4280427042604260425042504240424042304220422042104210420041f041e,0x42d042d042d042c042c042c025102510032042b042b042b024e042a04290429,0x4310431043102550255025504300430042f042e042e042e042e042d042d042d,0x260025f025f025e025e025d025d0432025c025c025b025b025a025802580257,0x27002700436026d0435026c026a043402690267026702650264026402620433,0x27f027e027d027c027b027b0279027804380277027604370274027302730271,0x43e043d043d043c043b028902870287043a028502830283028204390280027f,0x447044700f902f002f1044604460445044504440443044204410440043f043f,0x452045104500450044f044f044e044d044c044c044b044a044a044904490448,0x2b102b102b002b002af02ae02ae02ad04560455045504540454045304530453,0x45f045f045e045d045d045c045c045b045a04590459045904580458045702b1,0x46a04690468046704660465046504640463046304620461046004600460045f,0x475047504740473047204710470046f046f046e046e046d046c046c046b046b,0xb500b400b300b200b102c900b002c802c702c7047902c6047800a904770476,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0x2ca00d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0x2d602d402d402d402d302d302d202d202d102d102d002cf02ce02cd02cc02cb,0x47c00e500e500e500e400e400e400e4047b047b047a047a047a02d602d602d6,0x48604860485048404830482048204810480047f047f047f047e047d047c047c,0x4910490048f007a007a048e048d048d048c048c048b048a0489048804880487,0x49e049d049c049b049a049a0499049804970496049504940493049304920492,0x30604a904a804a704a604a604a5030104a404a404a304a204a104a004a0049f,0x4b204b104b104b004af04ae04ad030c04ac04ab0308030804aa030503060306,0x4c004bf04be04bd04bc04bb04ba04b904b904b804b704b704b604b504b404b3,0x4cd04cc04cb04cb04ca04c904c804c704c604c604c504c404c404c304c204c1,0x334033403340334033404d204d204d20142014204d104d1033004d004cf04ce,0x338033803380337033603360336033603350335033403340334033403340334,0x34503440343034203410340033f033e033d033d033c033c033b033a033a0339,0x4d3035203510350034f034e034d034c034b034a034a03490348034703460346,0x36203610360035f035e035d04d904d8035a035904d704d604d50355035404d4,0x4e104e004e004df04de04dd04dc04dc036804db036604da0365036403630362,0x4ed04ed04ec04eb04ea04e904e904e804e704e604e504e504e404e304e204e2,0x4fa04f904f904f804f704f604f504f404f304f304f204f104f104f004ef04ee,0x504050305030502050205010501050004ff04fe04fe04fd04fd04fc04fb04fb,0x50d050d050c050b050b050a050a050905080507050705060506050605050504,0x51605150515051405140513051305130512051105100510050f050f050e050d,0x3ab052205210520051f051e051d051c051b051a051a05190518051805170517,0x1c703b903b8052903b603b503b4052803b20527052603b00525052405240523,0x3bd01d401d403bc01d1052b03bb01cf01ce03ba01cc01cb052a01c901c801c7,0x3cb03cb03c903c903c803c703c603c503c403c303c203c103c003bf03be03be,0x5320531053105310530053003d3052f052e03d003d0052d052d03ce052c03cd,0x3e0053905380538053805380537053705360535053505350535053405340533,0x54205410540053f053e053e053d053d053c053c053b053b053a053a053a03e0,0x4ee054d054d054c054c054b054b054a05490548054705460545054505440543,0x55d055c055b055a0559055805570556055505540553055205510550054f054e,0x220022004090408040704070406040504040404056205610560055f055f055e]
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

def localPhase3 : Phase := ⟨0,32,144,24⟩
def refs3 : Array ℕ := #[0x570056f056f056e056d056c056b056a05690568056705670566056505640563,0x57e057d057c057b057a05790578057705770576057505740573057205710571,0x58d058c058c058b058a0589058805870586058505840583058205810580057f,0x5950595059505950594059305930592059105900590058f058f058e058e058e,0x59a059a059a0599059805990598059705960596059605960596059605960596,0x5a305a205a205a105a105a005a005a0059f059f059e059d059c059c059b059a,0x5b305b205b105b005af05ae05ad05ac05ab05aa05a905a805a705a605a505a4,0x10f05c105c005bf05be05bd05bc05bb05ba05ba05b905b805b705b605b505b4,0x5cf05ce05ce05cd05cc05cb05ca05c905c805c705c605c505c405c305c2010f,0x5db05da05d9029805d805d705d705d605d605d505d405d305d205d105d005d0,0x5e605e505e405e405e305e205e105e105e005df05df05de05de05dd05dd05dc,0x2ad02ac02ac02ab02ab02aa02aa02a902a802a702a705e805e805e705e705e7,0x5f105f005f005ef05ef05ee05ee05ed05ec05ec05eb05eb05ea05e905e902ad,0x2ba02b902b902b802b802b702b602b605f605f605f505f405f305f305f205f1,0x2c402c402c302c202c102c102c002bf02bf02be02be02bd02bc02bc02bb02bb,0xb500b400b300b200b102c900b002c800ae02c700ad02c600ab00a900a902c5,0x5fe05fd05fc05fb05fa05f905f805f805f700bb00ba00b900b800b700b600b5,0x2ca02ca060a0609060806070607060606050604060306020601060005ff05ff,0x60e060d060d060c060b02d302d202d202d102d102d002cf02ce02cd02cc02cb,0x613061306130613061206120612061206100610061006110610060f060f060f,0x61b061b061a061906190618061806170616061506150615061402d902d902d9,0x7806270626062506250624062306230622062206210620061f061e061d061c,0x63406330632063106300630062f062e062d062c062c062b062a062906280628,0x640005c063f063e063d063d063c063b063a063a063906380637063606360635,0x64e064d064c064b064a06490648064706460645064406430642064106400640,0x6590658065706570656065506550654065406530652065206510650064f064f,0x66706660665066406630662066106610660065f065f065e065d065c065b065a,0x66e066e066e066e066d066d066d066d066c066c066b066b066a066906680668,0x67306730673067206710671067106710670067006700670067006700670066f,0x680067f067e067d067c067b067a067a06790679067806770676067506750674,0x68d068d068c068b068a06890688068706860685068506840683068206810681,0x69c069b069a0699069806970696069506940693069206910690068f068e,0x6aa06a906a906a806a706a606a506a406a306a206a106a106a0069f069e069d,0x6b706b706b606b606b506b406b406b306b206b106b006af06ae06ad06ac06ab,0x6c106c006c006c006bf06bf06be06bd06bc06bc06bb06ba06ba06b906b906b8,0x6cb06ca06ca06c906c906c806c806c706c606c506c506c406c406c306c306c2,0x6d306d306d306d206d206d106d106d006cf06ce06ce06cd06cd06cc06cc06cb,0x6dc06db06db06da06da06d906d906d906d806d806d706d706d606d506d506d4,0x3ac03ab03aa03a903a803a803a703a603a606e006e006df06de06de06dd06dd,0x1c601c501c406e201c201c101c006e103b203b203b103b003af03ae03ae03ad,0x6f206f106f006ef06ee06ed06ec06eb06ea06e906e806e706e606e506e406e3,0x701070006ff06fe06fd06fc06fb06fa06f906f806f706f606f506f406f306f3,0x70d070c070c070b070a070a0709070807070706070507040704070307030702,0x71307120712071207110711071107110710070f070f070f070f070e070e070e,0x71a071a07190718071707170716071607150715071507140714071307130713,0x72607250724072307230722072207210720071f071e071e071d071d071c071b,0x7330733073207310730072f072e072d072d072c072b072a0729072907280727,0x56305630740073f073e073e073d073c073b073a073907380737073607350734]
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

def localPhase4 : Phase := ⟨32,32,144,24⟩
def refs4 : Array ℕ := #[0x74707460746074507440743056b056b07420741056705670566056505640563,0x75407540753075207510750074f074e074e074d074c074c074b074a07490748,0x75f075e075d075d075c075c075b075b075a0759075907580758075707560755,0x765076507650596059602540764076407630762076207620591076107600760,0x769076907690598059805980768076707660766076607660766076507650765,0x5a305a205a205a105a105a005a0076a059f059f059e059d059c059b059b059a,0x5b305b3076d05b0076c05af05ad076b05ac05aa05aa05a805a705a705a505a5,0x10f05c105c005bf05be05be05bc05bb076f05ba05b9076e05b705b605b605b4,0x776077507750774077305cb05c905c9077205c7077105c505c4077005c2010f,0x7800780077f00f900fa077e077e077d077d077c077b077a0779077807770777,0x78b078a07890789078807880787078607850785078407830783078207820781,0x2b102b102b002b002af02ae02ae02ad045604550455078d078d078c078c078c,0x79607960795079407940793079307920791079007900790078f078f078e02b1,0x46a0469046804670466046504650465079a079a079907980797079707970796,0x475047504740473047204710470046f046f046e046e046d046c046c046b046b,0xb500b400b300b200b102c900b002c802c702c7047902c6047800a904770476,0x5fe05fd05fc05fb05fa05f905f805f805f700bb00ba00b900b800b700b600b5,0x2ca02ca060a0609060806070607060606050604060306020601060005ff05ff,0x60e060c060c060c060b02d302d202d202d102d102d002cf02ce02cd02cc02cb,0x2db02da02da02da02d902d902d902d9079c079c079b079b079b060e060e060e,0x7a507a507a407a307a207a107a107a0079f079e079e079e079d047e02db02db,0x7b107b007af07ae07ae07ad07ac07ac07ab07ab07aa07a907a807a707a707a6,0x7be07bd07bc07bb07ba07ba07b907b807b707b607b507b407b307b307b207b2,0x640005b07c807c707c607c607c5063b07c407c407c307c207c107c007c007bf,0x7d107d007d007cf07ce07cd07cc064807cb07ca0644064407c9064106400640,0x7df07de07dd07dc07db07da07d907d807d807d707d607d607d507d407d307d2,0x66907eb07ea07ea07e907e807e707e607e507e507e407e307e307e207e107e0,0x66f066f066f066f066f066f066f066f0337033707ee07ee066c07ed07ec07ec,0x67306730673067206710671067106710670067006700670067006700670066f,0x680067f067e067d067c067b067a067a06790679067806770676067506750674,0x7ef068d068c068b068a06890688068706860685068506840683068206810681,0x69c069b069a0699069807f507f40695069407f307f207f10690068f07f0,0x7fe07fd07fd07fc07fb07fa07f907f806a307f706a107f606a0069f069e069d,0x80b080b080a08090808080708070806080508040803080308020801080007ff,0x817081608160815081408130812081108100810080f080e080e080d080c0205,0x6cf08200820081f081f081e081e081d081c081b081b081a081a081908180818,0x8290829082808270827082608260825082408230823082208220822082106cf,0x8330832083208310831083008300830082f082e082d082d082c082c082b082a,0x3ab052205210520051f051e051d051c08380837083708360835083508340834,0x1c601c501c401c301c201c101c001bf03b20527052603b00525052405240523,0x6f206f106f106ef06ee083a06ec06eb06ea06e906e806e7083906e506e406e3,0x83b070006fe06fe06fd06fc06fb06fa06f906f806f706f606f506f406f306f3,0x842084108410841084008400708083f083e07050705083d083d0703083c0702,0x715084908480848084808480847084708460845084508450845084408440843,0x85108510850084f084e084e084d084d084c084c084b084b084a084a084a0715,0x85d085c085c085b085b085a085a085908580857085608550854085408530852,0x86c086b086a0869086808670866086508640863086208610860085f085e0183,0x56305630740073f073e073e073d073c073b073b08710870086f086e086e086d]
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

def localPhase5 : Phase := ⟨64,32,96,24⟩
def refs5 : Array ℕ := #[0x87a087908790878087708760875087508740873087200040003000200010000,0x888088808870886088508840883088208810880087f087f087e087d087c087b,0x89308920891089108900890088f088f088e088d088d088c088c088b088a0889,0x89a089a089a089a089908990899089908980897089708960896089508940894,0x89f089f089f089e089d089d089c089c089b089b089b089b089b089b089b089b,0x40003e003e003c003c003a08a608a6003808a508a408a308a208a108a108a0,0x4d004d004b004a08a90048004708a8004600450045004400420042004108a7,0x5c005b07c8005908ab005800570056005500550053005208aa0050004f004e,0x8b708b608b508b408b308b208b108b108b008af08ae08ad005f08ac005d005c,0x8c108c108c008c008bf08be08be08bd08bd08bc08bb08bb08ba08b908b808b8,0x8cd08cc08cb08ca08c908c908c808c808c708c608c608c508c408c308c308c2,0x8d408d308d308d308d208d208d1008f009008d008d008cf08cf08ce08ce08cd,0x8dc08dc08dc08db08da08da08d908d908d808d708d708d608d608d608d508d5,0x8e508e408e408e308e308e208e208e208e108e108e008df08de08de08de08dd,0x8f208f208f108f008ef08ee08ed08ec08eb08ea08ea08e908e808e808e708e6,0xb500b400b308f700b102c908f602c802c708f5047908f404780477047708f3,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0xd000d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0x8fc08fb08fb08fa08f908f908f808f800d700d600d600d500d400d300d200d1,0x90008ff08ff08ff047d047d047d047c00e608fe08fe08fe08fd08fc08fc08fc,0x908090709070906090509050904090409030903090209020901090109010900,0x910090f090e044a044a090d090d05e0090c090c090b090b090a090a09090908,0x91b091b091a0919091809180917091609160915091509140913091309120911,0x10f05c1092609250924092409230922092109210920091f091e091d091d091c,0x92f092e092d092c092b092a09290116092801130927011101100770010f010f,0x93b093b093a0939093809370936093501240934093301210932093109300930,0x1390945013701370944094409430942094109400131093f093e093d093d093c,0x13f013f013f013e013e013e013e013e013d013d013d013d013c0946013a013a,0x1430143014301420141014101410140013f013f013f013f013f013f013f013f,0x14f014e014d014c014b014a0149014901480148014701470146014501450144,0x94d094c094b094a094901590948015601550947015401530152015101500150,0x16b016a09580957016701670956095509540953095209510950094f015f094e,0x95f095e0177095d095c095b0173095a095901710170016f016e016d016c016b,0x969096809670967096609650964096309630962001200120011096109600960,0x9740973097209720971097109700970096f096e096e096d096d096c096b096a,0x97d097c097c097b097b097b019a097a09790978097809770977097609760975,0x986098609860985098409840984098309820981098109800980097f097f097e,0x98e098d098d098c098c098b098b098a09890989098809880987098709870986,0x1b8099701b6099601b4099509940993099309920992099109900990098f098f,0x1c601c501c401c301c201c101c001bf01be01be01bd01bc099901ba099801b9,0x3bd01d401d403bc01d1052b03bb01cf099a03ba01cc01cb052a01c901c801c7,0x9a201e309a101e209a0099f01e0099e01de01dc099d01db099c099b01d701d7,0x1ec01eb01eb09a501ea09a401e901e901e801e801e801e601e609a301e501e4,0x1f409ab09aa09aa09aa09a909a909a809a709a709a709a709a709a601ed01ed,0x9b209b109b109b009af09af09ae09ae09ad09ad09ac09ac01f501f501f501f4,0x9be09bd09bd09bc09bc09bb09bb09ba09b909b809b709b609b509b409b409b3,0x9ca09c909c809c709c609c509c409c309c309c209c209c109c009c009bf09bf,0x21f09d409d309d309d209d109d009d009cf09ce09cd09cc09cc09cb]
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

def localPhase6 : Phase := ⟨64,32,120,24⟩
def refs6 : Array ℕ := #[0x9d909d809d809d709d6095b095a095a040b040a09d502240223022202210220,0x9e609e509e409e309e209e109e109e009df09de09dd09dd09dc09db09da0412,0x9f109f009ef09ef09ee09ee09ed09ed09ec09eb09eb09ea09ea09e909e809e7,0x42e042e042e09f509f409f409f409f409f309f309f300320032003309f209f2,0x4310431043102550430043004300430042f042e042e042e042e042e042e042e,0x9fb09fa09fa09f909f909f8025d025d09f7025c09f6025b025a025802580257,0xa050a050a040a030a0204350a010a00043409ff09ff09fe09fd09fd09fc0433,0x27f027e0a0c027c0a0b027b02790a0a043804380a0904370a080a0702730a06,0xa130a120a110a100a0f0a0e0929092909280a0d02830927028204390280027f,0x91109110a1b0a1a04940a190a1902f302f30a180a170a170a160a150a140a14,0xa260a250a240a230a220a220a210a210a200a1f0a1f0a1e0a1d0a1c0a1c0910,0x45a04590459045904580458045702b102b20a290a290a280a280a270a270a26,0x8dc08dc08dc0a300a2f0a2f0a2e0a2e0a2d0a2c0a2c0a2b0a2b0a2b0a2a0a2a,0xa340a330a330a320a320a310a3108e208e108e108e008df08de08de08de08dd,0xa400a400a3f0a3e04710a3d0a3c0a3b0a3a0a390a390a380a370a370a360a35,0xb500b400b308f700b102c908f602c802c708f5047908f40478047704770a41,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0x2ca00d000cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0xa460a450a450a440a430a430a420a4202d102d002d002cf02ce02cd02cc02cb,0x90008ff08ff08ff047d047d047d047c00e600e600e600e60a470a460a460a46,0xa4f0a4e0a4e0a4d0a4c0a4c0a4b0a4b0a4a0a4a0a490a490a48090109010900,0xa580a570a560a550a550a540a54029e0a530a530a520a520a510a510a500a4f,0xa630a630a620a610a600a600a5f0a5e0a5e0a5d0a5d0a5c0a5b0a5b0a5a0a59,0x30604a904a804a704a604a604a50a6a0a690a690a680a670a660a650a650a64,0xa720a710a700a6f0a6e0a6d08b104ad08b004ab0a6c030804aa0a6b03060306,0xa800a800a7f0a7e0a7d0a7c0a7b0a7a0a790a780a770a760a750a740a730a73,0xa8d0a8c0a8b0a8b0a8a0a8a0a890a880a870a860a850a840a830a820a820a81,0x334033403340334033404d204d204d201410141014101410142014301440a8e,0x338033803380337033603360336033603350335033403340334033403340334,0x34503440343034203410340033f033e033d033d033c033c033b033a033a0339,0xa9404d30a930a920a91034f0a90034c034b0a8f034a03490348034703460346,0x36203610a98035f035e035e04d904d80a97035a04d704d60a960a95035504d4,0xaa00a9f0a9f0a9e0a9d0a9c04dc0a9b0a9a04db036604da03650a9903630362,0xaac0aab0aaa0aaa0aa90aa80aa70aa603f70aa50aa40aa40aa30aa20aa10aa1,0xab80ab70ab60ab60ab50ab50ab40ab30ab20ab10ab10ab00ab00aaf0aae0aad,0xac20ac10ac10ac00ac00ac00abf0abe0abd0abc0abc0abb0abb0aba0aba0ab9,0xacb0acb0acb0aca0ac90ac90ac90ac80ac70ac60ac60ac50ac50ac40ac40ac3,0xad30ad20ad20ad10ad10ad00ad00ad00acf0ace0acd0acd0acc0acc0acc0acb,0x5220ade0add0adc051e0adb0ada0ad90ad80ad70ad70ad60ad50ad50ad40ad4,0x1c703b903b8052903b603b503b405280527052705260ae10ae005240adf0523,0x3bd01d401d403bc01d1052b03bb01cf099a03ba01cc01cb052a01c901c801c7,0x3cb0ae503c90ae40ae303c703c603c503c40ae203c203c103c003bf03be03be,0xaf00aef0aef0aee0aed0aec0aeb0aeb0aea0ae90ae90ae80ae8052c0ae70ae6,0x53c0af70af60af60af60af50af50af50af40af30af30af30af30af20af10af1,0xaff0afe0afe0afd0afc0afc0afb0afb0afa0afa0af90af90af80af80af8053c,0xaad0b0a0b0a0b090b090b080b080b070b060b050b040b030b020b010b010b00,0xb150b150b140b130b120b110b100b0f0b0f0b0e0b0e0b0d0b0c0b0c0b0b0b0b,0x220022004090b1f0b1e0b1e0b1d0b1c0b1b0b1b0b1a0b190b180b170b170b16]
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

def localPhase7 : Phase := ⟨64,32,144,24⟩
def refs7 : Array ℕ := #[0xb260b250b250b240b230b220b210b21074207410b2005670566056505640563,0xb330b330b320b310b300b2f0b2e0b2d0b2c0b2b0b2a0b2a0b290b280b270749,0x7610b3d0b3c0b3c0b3b0b3b0b3a0b3a0b390b380b380b370b370b360b350b34,0x76607660766076607650b400b400b40025602560256076307630b3f0b3e0b3e,0x769076907690598076807680768076707660766076607660766076607660766,0xb460b450b450b440b440b4305a005a00b42059f0b41059d059c059b059b059a,0xb500b500b4f0b4e0b4d076c0b4c0b4b076b0b4a0b4a0b490b480b480b4705a5,0x10f05c1092605bf0b5605be05bc0b55076f076f0b54076e0b530b5205b60b51,0xb600b5f0b5e0b5d0b5c0b5b0b5a0b5a0b590b5807710b5705c4077005c2010f,0xb690b690b680a1b0b670b660b6600fc00fc0b650b640b640b630b620b610b61,0xb750b740b730b720b710b710b700b700b6f0b6e0b6e0b6d0b6c0b6b0b6b0b6a,0x45a04590459045904580458045702b102b20a290a290b770b770b760b760b75,0xb7f0b7f0b7f0b7e0b7d0b7d0b7c0b7c0b7b0b7a0b7a0b790b790b790b780a2a,0xa340a330a330a320a320a310a310a310b840b840b830b820b810b810b810b80,0xa400a400a3f0a3e04710a3d0a3c0a3b0a3a0a390a390a380a370a370a360a35,0xb500b400b308f700b102c908f602c802c708f5047908f40478047704770a41,0x5fe05fd05fc05fb05fa05f905f805f805f700bb00ba00b900b800b700b600b5,0x2ca02ca060a0609060806070607060606050604060306020601060005ff05ff,0xb880b870b870b860b850a430a420a4202d102d002d002cf02ce02cd02cc02cb,0x480047f047f047f047e047e047e02db02dc02dc02dc02dc0b890b880b880b88,0xb910b900b900b8f0b8e0b8e0b8d0b8d0b8c0b8c0b8b0b8b0b8a0a480a480480,0x8c20b9b0b9a0b990b990b980b980b970b960b960b950b940b930b930b920b91,0xba50ba50ba40ba30ba20ba20ba10ba00ba00b9f0b9f0b9e0b9d0b9d0b9c08c1,0x640005b07c807c707c607c607c50bac0bab0bab0baa0ba90ba80ba70ba70ba6,0xbb60bb50bb40bb30bb20bb10bb007cc0baf07ca0bae064407c90bad06400640,0xbc40bc40bc30bc20bc10bc00bbf0bbe0bbd0bbc0bbb0bba0bb90bb80bb70bb7,0x7ed0bd00bcf0bcf0bce0bce0bcd0bcc0bcb0bca0bc90bc80bc70bc60bc60bc5,0x66f066f066f066f066f066f066f066f0336033603360336033703380bd10bd1,0x67306730673067206710671067106710670067006700670067006700670066f,0x680067f067e067d067c067b067a067a06790679067806770676067506750674,0xbd707ef0bd60bd50bd4068a0bd3068706860bd2068506840683068206810681,0x69c0bdc069a0699069907f507f40bdb0bda07f307f20bd90bd8069007f0,0xbe40be30be30be20be10be007f90bdf0bde07f706a107f606a00bdd069e069d,0xbf20bf10bf00bf00bef0bee0bed0bec0beb0bea0be90be90be80be70be60be5,0xbfd0bfc0bfb0bfb0bfa0bfa0bf90bf80bf70bf60bf60bf50bf50bf40bf309be,0x8240c050c050c040c040c040c030c0203930c010c010c000c000bff0bff0bfe,0xc0d0c0d0c0d0c0c0c0b0c0b0c0b0c0a0c090c080c080c070c070c060c060c06,0xc150c140c140c130c130c120c120c120c110c110c100c100c0f0c0f0c0f0c0e,0x5220ade0add0adc051e0adb0ada0ad90ad90c190c190c180c170c170c160c16,0x1c601c501c401c301c201c101c001bf0527052705260ae10ae005240adf0523,0x6f206f106f106ef06ee083a06ec06eb0c1a06e906e806e7083906e506e406e3,0x83b0c1e06fe0c1d0c1c06fc06fb06fa06f90c1b06f706f606f506f406f306f3,0xc290c280c280c270c260c250c240c240c230c220c220c210c21083c0c200c1f,0x84c0c300c2f0c2f0c2f0c2e0c2e0c2e0c2d0c2c0c2c0c2c0c2c0c2b0c2a0c2a,0xc370c370c370c360c350c350c340c340c330c330c320c320c310c310c31084c,0xc430c420c420c410c410c400c400c3f0c3e0c3d0c3c0c3b0c3a0c390c390c38,0xc4e0c4e0c4d0c4c0c4b0c4a0c490c480c480c470c470c460c450c450c440969,0x563056307400c580c570c570c560c550c540c540c530c520c510c500c500c4f]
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

def localPhase8 : Phase := ⟨96,32,96,24⟩
def refs8 : Array ℕ := #[0xc600c5f0c5e0c5d0c5c08760c5b0c5b0c5a0c59087208720003000200010000,0xc700c6f0c6e0c6d0c6c0c6b0c6a0c690c680c670c660c650c640c630c620c61,0x8950c7c0c7c08920c7b0c7a0c790c780c770c760c760c750c740c730c720c71,0xc800c80089a089a089a089a089a089a0c7f0c7e0c7e0c7e08970c7d0c7d0895,0x8a008a0089f089e089e089d089c089c089b089b089b0c810c810c810c810c81,0xc83003f003f003d003d003b003a003a0038003808a40c8208a208a208a208a0,0xc8d0c8d0c8c0c8b0c8a0c890c880c8708a80c860c860c85004300430c840c84,0x5c005b07c8005908ab00580c9400560c9300550c920c910c900c8f00500c8e,0xc990c980c980c970c960a6d04ad04ad08b004ab0a6c08ad0c9508ac005c005c,0xca30ca30ca20b9d0ca10ca00ca00c9f0c9f0c9e0c9d0c9d0c9c0c9b0c9a0c9a,0xcb00caf0caf0cae0cad0cac0cab0caa0ca90ca90ca80ca70ca60ca50ca50ca4,0x8d808d708d708d608d608d508d508d40cb40cb30cb30cb20cb20cb10cb10cb0,0xcbb0cbb0cbb0cba0cb90cb90cb90cb80cb70cb70cb60cb60cb60cb50cb508d8,0xcc30cc20cc20cc10cc10cc00cc00cc00cbf0cbf0cbe0cbe0cbd0cbd0cbd0cbc,0x8f20ccf0cce0ccd08ee0ccc0ccb0cca0cca0cc90cc80cc70cc60cc50cc40cc4,0xb500b400b308f700b102c908f602c802c708f5047908f40cd204770cd10cd0,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0xd00cd300cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0xcdb0cda0cda0cda0cd90cd90cd80cd80cd70cd70cd70cd60cd600d20cd50cd4,0x90309030902090209010901090109000cde0cdd0cdd0cdc0cdc0cdb0cdb0cdb,0xce80ce80ce70ce60ce50ce40ce40ce30ce20ce10ce10ce00ce00cdf0cdf0903,0xcf10cf00cef0a1e0a1d0cee0ced078507860cec0ceb05e305e40cea0cea0ce9,0xcfc0cfc0cfb0cfa0cf90cf90cf80cf70cf70cf60cf60cf50cf40cf30cf20cf2,0x10f05c10926092509240b560d040d030d020d020d010d000cff0cfe0cfe0cfd,0xd080d07092e0d060d050a0e0287092909280a0d09270b5701100770010f010f,0xd170d160d150d140d130d120d120d110d100d0f0d0e0d0d0d0c0d0b0d0a0d09,0x13a0d210d2109450d200d1f0d1e0d1d0d1c0d1c09410d1b0d1b0d1a0d190d18,0x13f013f013f013e013e013e013e013e013d013d013d013d013c094609460946,0x1430143014301420141014101410140013f013f013f013f013f013f013f013f,0xd22014e014d014c014b014a0149014901480148014701470146014501450144,0xd2d094d0d2c0d2b0d2a09490d290d280d270d2609470d250d2401520d230d23,0x16b016a095809570d3501670d340d33095409540d320d310d300d2f094f0d2e,0xd3a0d390d380d370d36040c095a095a0959040a09d5016f016e016d016c016b,0xd450d440d430d430d420d410d410d400d400d3f0d3e0d3e0d3d0d3c0d3b0d3b,0xd520d510d500d500d4f0d4f0d4e0d4e0d4d0d4c0d4b0d4a0d490d480d470d46,0xd5b0d5a0d5a0d590d59097e097e0d580d570d560d560d550d550d540d530d53,0xd610d610d610d600d600d5f0d5f0d5f0d5e0d5e0d5e0d5d0d5d0d5c0d5c0d5b,0xd6a0d690d690d680d680d670d670d660d650d650d640d640d630d630d630d62,0xd7509970d740d7309950d720d710d700d700d6f0d6f0d6e0d6d0d6c0d6b0d6b,0x1c601c501c401c301c201c101c001bf01be01be01bd01bc099901ba09980d76,0x3bd01d401d403bc01d1052b03bb01cf099a03ba01cc01cb052a01c901c801c7,0x1e30d7701e201e201e101e001df01de01dd01dc01db01db01d9099b01d701d7,0xd810d800d800d7f0d7e0d7d0d7c0d7c0d7b0d7b0d7b0d7a0d7a0d790d790d78,0x9ad0d880d870d870d860d860d860d850d840d840d840d830d830d820d820d82,0xd920d910d900d8f0d8f0d8e0d8e0d8d0d8c0d8b0d8b0d8a0d8a0d8a0d8909ad,0xd9d0d9c0d9c0d9b0d9b0d9a0d990d990d980d970d960d960d950d950d940d93,0xdaa0da90da80da70da60da50da40da30da30da20da10da00d9f0d9f0d9e0d9e,0xbdc09d409d30db30db20db10db00db00daf0dae0dad0dac0dac0dab]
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

def localPhase9 : Phase := ⟨96,32,120,24⟩
def refs9 : Array ℕ := #[0xdb80db70db60db50db4095b017301730959017109d509d50223022202210220,0xdc70dc60dc50dc40dc30dc20dc10dc00dbf0dbe0dbd0dbc0dbb0dba0db90db9,0xdd40dd30dd309f00dd20dd10dd00dcf0dce0dcd0dcd0dcc0dcb0dca0dc90dc8,0xdd60dd6042e09f509f509f509f509f5089e089e089e089e09f308a00dd50dd4,0x2570257043102550255043004300430042f042e042e0dd60dd60dd60dd60dd6,0xdda0dd90dd90dd80dd80dd709f809f809f709f709f609f6025a025902590257,0xde50de50de40de30de20a020de10de00a000ddf0ddf0dde0ddd0ddd0ddc0ddb,0x27f027e0a0c027c0a0b027b0dec0a0a0deb04380dea0de90de80de70a070de6,0xdf10df00df00def0dee092a0116011609280113092709270ded0439027f027f,0xdf90df90df80a5b0df70df60df6049804980df502f602f60df40df30df20df2,0xe050e040e040e030e020e010e000dff0dfe0dfe0dfd0dfc0dfb0dfa0dfa0cf1,0xa2d0a2c0a2c0a2b0a2b0a2a0a2a045a045b0e070e07009200920e060e060e05,0xcbb0cbb0cbb0e0d0e0c0e0c0e0c0e0b0e0a0e0a0e090e090e090e080e080a2d,0xe110e100e100e0f0e0f0e0e0e0e0cc00cbf0cbf0cbe0cbe0cbd0cbd0cbd0cbc,0xa400e1d0e1c0e1b0a3d0e1a0e190e180e180e170e160e150e140e130e120e12,0xb500b400b308f700b102c908f602c802c708f5047908f40cd204770cd10e1e,0xc300c200c100c000bf00be00bd00bd00bc00bb00ba00b900b800b700b600b5,0x2ca0cd300cf00ce00cd00cc00cc00cb00ca00c900c800c700c600c500c400c4,0xe260e250e250e250e240e240e230e230e220e220e220e210e2102cc0e200e1f,0x90309030902090209010901090109000cde0cde0cde00e800e80e260e260e26,0xe2f0e2f0e2e0e2d0e2c0e2b0e2b0e2a0e290e280e280e270e270cdf0cdf0903,0xe380e370e3608c508c40e350e34044c044d0e330e3202a102a20e310e310e30,0xe430e430e420e410e400e400e3f0e3e0e3e0e3d0e3d0e3c0e3b0e3a0e390e39,0x30604a904a804a704a60e4c0e4b0e4a0e490e490e480e470e460e450e450e44,0xe500e4f0a710e4e0e4d08b2006408b108b008af0a6c0a6c04aa0a6b03060306,0xe5f0e5e0e5d0e5c0e5b0e5a0e5a0e590e580e570e560e550e540e530e520e51,0xa8e0e690e690a8c0e680e670e660e650e640e640a870e630e630e620e610e60,0x334033403340334033404d204d204d201410141014101410142014301430e6a,0x338033803380337033603360336033603350335033403340334033403340334,0xe6b03440343034203410340033f033e033d033d033c033c033b033a033a0339,0xe750a940e740e730e720a910e710e700e700e6f0a8f0e6e0e6d03480e6c0e6c,0x36203610a98035f0e7d035e0e7c0e7b0a970a970e7a0e790e780e770a950e76,0xe830e820e820e810e800e7f0a9b0a9b0a9a0e7e04da04da03650a9903630362,0xe8e0e8d0e8c0e8c0e8b0e8a0e8a0e8905550e880e870e870e860e850e840e84,0xe9b0e9a0e990e990e980e980e970e960e950e950e940e930e920e910e900e8f,0xea30ea20ea20ea10ea10ac30ac30ea0019f0e9f0e9f0e9e0e9e0e9d0e9c0e9c,0xea90ea90ea90ea80ea80ea70ea70ea70ea60ea60ea60ea50ea50ea40ea40ea3,0xeb20eb10eb10eb00eb00eaf0eaf0eaf0eae0ead0eac0eac0eab0eab0eab0eaa,0xade0ade0ebd0ebc0adb0ebb0eba0eb90eb80eb70eb70eb60eb50eb40eb30eb3,0x1c703b903b8052903b603b503b405280527052705260ae10ae005240adf0ebe,0x3bd01d401d403bc01d1052b03bb01cf099a03ba01cc01cb052a01c901c801c7,0xae50ec40ae40ae40ec303c60ec20ec10ec00ae203c103c10ebf03bf03be03be,0xecf0ece0ece0ecd0ecc0ecb0eca0eca0ec90ec80ec80ec70ec70ec60ec60ec5,0xafa0ed60ed50ed50ed40ed40ed40af70ed30ed20ed20ed10ed10ed00ed00ed0,0xee00edf0ede0edd0edd0edc0edc0edb0eda0ed90ed90ed80ed80ed80ed70afa,0xe8f0eea0eea0ee90ee90ee80ee70ee70ee60ee50ee40ee40ee30ee30ee20ee1,0xef60ef60ef50ef40ef30ef20ef10ef00ef00eef0eee0eed0eec0eec0eeb0eeb,0x22002200a980b1f0b1e0e7d0efe0efd0efc0efc0efb0efa0ef90ef80ef80ef7]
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

def localPhase10 : Phase := ⟨96,32,144,24⟩
def refs10 : Array ℕ := #[0xf060f050f040f030f020b220f010f010f000eff0b200b200566056505640563,0xf150f140f130f120f110f100f0f0f0e0f0d0f0c0f0b0f0a0f090f080f070f07,0xb3f0f1e0f1e0b3d00370f1d00390f1c003b0f1b0f1b0f1a0f190f180f170f16,0xf1f0f1f076607660766042f042f042f02550255025502550256025702570b3f,0x59a059a0769059805980768076807670766076607660f1f0f1f0f1f0f1f0f1f,0xf240f230f230f220f220f210b430b430b420b420b410f20059c059c059c059a,0xf2e0f2e0f2d0f2c0f2b0b4d0f2a0f290b4b0f280f280f270f260f260f250f25,0x10f05c1092605bf0b5605be0f350b550f34076f0f330f320f310f300b520f2f,0xf3d0f3c0f3c0f3b0f3a0f390f380f380b590f370f360b5701100770010f010f,0xf460f460f4509130f440f430f430f420f420f4100ff00ff0f400f3f0f3e0f3e,0xf530f520f520f510f500f4f0f4e0f4d0f4c0f4c0f4b0f4a0f490f480f480f47,0xa2d0a2c0a2c0a2b0a2b0a2a0a2a045a045b0e070e0702b402b40f540f540f53,0xf5b0f5b0f5b0f5a0f590f590f590f580f570f570f560f560f560f550f550a2d,0xe110e100e100e0f0e0f0e0e0e0e0e0e0f5f0f5f0f5e0f5e0f5d0f5d0f5d0f5c,0xa400e1d0e1c0e1b0a3d0e1a0e190e180e180e170e160e150e140e130e120e12,0xb500b400b308f700b102c908f602c802c708f5047908f40cd204770cd10e1e,0x5fe05fd05fc05fb05fa05f905f805f805f700bb00ba00b900b800b700b600b5,0x2ca0f60060a0609060806070607060606050604060306020601060005ff05ff,0xf630f620f620f620f610e240e230e230e220e220e220e210e2102cc0e200e1f,0xa4a0a4a0a490a490a480a480a48048004810481048102de02de0f630f630f63,0xf6d0f6d0f6c0f6b0f6a0f690f690f680f670f660f660f650f650f640f640a4a,0xca40f790f780f770f760f750f740f730f720f710f70007f00800f6f0f6f0f6e,0xf840f840f830f820f810f810f800f7f0f7f0f7e0f7e0f7d0f7c0f7b0f7a0f7a,0x640005b07c807c707c608ab0f8c0f8b0f8a0f8a0f890f880f870f860f860f85,0xf930f920bb50f910f900f8f0f8e0bb00baf0f8d0bae0bae07c90bad06400640,0xfa20fa10fa00f9f0f9e0f9d0f9d0f9c0f9b0f9a0f990f980f970f960f950f94,0xbd10faa0fa9014601470fa801480fa7014a014a0bcb0fa60fa60fa50fa40fa3,0x66f066f066f066f066f066f066f066f03360336033603360337033803380338,0x67306730673067206710671067106710670067006700670067006700670066f,0xfab067f067e067d067c067b067a067a06790679067806770676067506750674,0xfb50bd70fb40fb30fb20bd40fb10fb00fb00faf0bd20fae0fad06830fac0fac,0x69c0bdc069a0db306990fbd0fbc0bdb0fbb0fba0fb90fb80fb70bd80fb6,0xfc40fc30fc30fc20fc10fc00fbf0bdf0bde0fbe07f607f606a00bdd069e069d,0xfd10fd00fcf0fcf0fce0fcd0fcd0fcc0fcb0fca0fc90fc90fc80fc70fc60fc5,0xfdd0fdc0fdb0fdb0fda0fda0fd90fd80fd70fd70fd60fd50fd40fd30fd20d9d,0xc090fe40fe40fe30fe30fe20fe20fe105090fe00fe0039503950fdf0fde0fde,0xfea0fea0fea0fe90fe90fe80fe80fe80fe70fe70fe70fe60fe60fe50fe50c09,0xff20ff10ff10ff00ff00fef0fef0fef0fee0fee0fed0fed0fec0fec0fec0feb,0xade0ade0ebd0ebc0adb0ebb0eba0eb90eb90ff70ff70ff60ff50ff40ff30ff3,0x1c601c501c401c301c201c101c001bf0527052705260ae10ae005240adf0ebe,0x6f206f106f106ef06ee083a06ec06eb0c1a06e906e806e7083906e506e406e3,0xffe0ffd0c1d0c1d0ffc06fb0ffb0ffa0ff90c1b06f606f60ff806f406f306f3,0x1009100810081007100610051004100410031002100210011001100010000fff,0xc33100e100d100d100c100c100c0c30100b03e303e303e203e2100a100a100a,0x10171017101610151015101410141013101210111011101010101010100f0c33,0x102110201020101f101f101e101d101d101c101c101b101b101a101a10191018,0x102d102d102c102b102a10291028102710271026102510241023102310220d45,0x563056310370c580c5710361035103410331033103210311030102f102f102e]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  by_cases hcut0 : φ ≤ ((64:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((144:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((120:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL0 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hL0.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR3 hR2
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((32:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
          182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
          182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : φ ≤ ((96:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((96:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((120:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
          182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((144:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
            182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
            182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((128:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((120:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((96:ℝ)*(Real.pi/768)) ((120:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
          182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((144:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((120:ℝ)*(Real.pi/768)) ((144:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((144:ℝ)*(Real.pi/768)) ((168:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
