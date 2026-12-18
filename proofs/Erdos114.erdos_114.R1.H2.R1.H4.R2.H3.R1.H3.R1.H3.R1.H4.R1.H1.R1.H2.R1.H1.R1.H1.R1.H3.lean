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
  | 0 => #[0x3f1300,0x401300,0x100010401401,0x1c001b401402,0x270025401403,0x31002f401404,0x3b0037401405,0x44003f401406,0x4b0047411406,0x53004e411407,0x5b0054411408,0x63005b411409,0x71006742150a,0x79006c42150b,0x84007643150c,0x8c007b43150d,0x96008344150e,0x9d008744150f,0xa1008a45150f,0xa8008f451510,0xb30098461611,0xbd009e471612,0xc700a3481613,0xcd00a7481614,0xd000a9491614,0xd700ab491615,0xd900ad4a1615,0xe200b14b1616,0xe900b44b1617,0xeb00b54c1617,0xf400bb4c1718,0xf600bd4d1718,0xfd00be4d1719,0xff00c04e1719,0x10100c14f1719,0x10800c24f171a,0x10a00c350171a,0x11300c651171b,0x11b00c752171c,0x11d00c853171c,0x12400c953171d,0x12600c954171d,0x12800cf54181d,0x12a00cf55181d,0x13100d055181e,0x13300d156181e,0x13400d157181e,0x13d00d258181f,0x13f00d259181f,0x14100d859191f,0x14300d85a191f,0x14400d95b191f,0x13e00d85b191e,0x14000de5b1a1e,0x13900de5b1a1d,0x13100dc5a1a1c,0x12a00db5a1a1b,0x12800db591a1b,0x12100da591a1a,0x11900d7581a19,0x11700d6571a19,0x11200d9571b18,0x10900d5561b17,0x10100d2551b16]
  | 1 => #[0xf800ce541b15,0xef00c9531b14,0xe600c5521b13,0xe000c1521b12,0xdd00bf511b12,0xd400ba501b11,0xcb00b44f1b10,0xc200ae4e1b0f,0xb900a74d1b0e,0xb000a14c1c0d,0xa6009a4b1c0c,0x9d00924a1c0b,0x920089491c0a,0x880080481c09,0x7d0077471c08,0x72006d461c07,0x6b0068461c06,0x660063451c06,0x5a0057441c05,0x530051441c04,0x460044431c03,0x3e003c421c03,0x2c002b411c02,0x240024411c01,0x401c00,0x3f1c00,0x3e1c00,0x3d1c01,0x3d1c02,0x3c1c03,0x3c1d03,0x3b1d04,0x3a1d05,0x3a1d06,0x391d06,0x391d07,0x381d08,0x381d09,0x15000f371d0a,0x32002a371d0b,0x390030361d0c,0x410036351d0d,0x510045351d0e,0x5f0051351d0f,0x660056341d10,0x720060341d11,0x7e006a341d12,0x890073341d13,0x94007b341d14,0x9f0083341d15,0xa9008a341d16,0xb30091341d17,0xbc0098341d18,0xc6009e341d19,0xc900a1351d19,0xd300a7351d1a,0xd500aa351e1a,0xe100b2361e1b,0xea00b7361e1c,0xed00ba371e1c,0xf600bf371e1d,0xf900c1381e1d,0x10500c7391e1e,0x10700c93a1e1e]
  | 2 => #[0x10a00cb3b1e1e,0x11300cf3b1e1f,0x11500d13c1e1f,0x11800d33d1e1f,0x11a00d53e1e1f,0x11d00d63f1e1f,0x11f00d8401e1f,0x12100d9411e1f,0x12300db421e1f,0x12500dc431e1f,0x11f00da441e1e,0x12100db451e1e,0x11b00da461e1d,0x11d00db471e1d,0x11500d8471e1c,0x11700d9481e1c,0x10f00d6481e1b,0x11100d8491e1b,0x10900d4491e1a,0x10100d1491e19,0x10400d24a1e19,0xfc00cf4a1e18,0xf400cb4a1e17,0xed00c74a1e16,0xe600c34a1e15,0xde00bf4a1e14,0xd700bb4a1e13,0xcf00b64a1e12,0xc800b14a1e11,0xc100ad4a1e10,0xb700a5491e0f,0xb000a0491e0e,0xa50098481e0d,0x9e0092481e0c,0x9e0091481d0c,0x930089471d0b,0x8c0083471d0a,0x810079461d09,0x7a0074461d08,0x6e0069451d07,0x670063451d06,0x62005e441d06,0x5a0058441d05,0x4d004b431d04,0x460045431d03,0x3e003d421d03,0x2c002b411d02,0x240024411d01,0x401d00,0x3f1d00,0x3e1d00,0x3d1d01,0x3d1d02,0x3b1d03,0x3a1d04,0x391d05,0x381d06,0x371d07,0x361d08,0x351d09,0x351d0a,0x341d0a,0x331d0b,0x321d0c]
  | 3 => #[0x311d0d,0x301c0e,0x2e0022301c0f,0x1d00122f1c0f,0x2d00202e1c10,0x4500342e1c11,0x3a002b2d1c11,0x4500342c1c12,0x50003c2b1c13,0x61004a2b1c14,0x5900442a1c14,0x63004b291c15,0x6c0051281c16,0x7a005d281c17,0x740058271c17,0x820063271c18,0x7d005e261c18,0x8a0068261c19,0x850064251c19,0x8e0069241c1a,0x96006f231c1b,0x93006b231b1b,0x9f0074231b1c,0x9b0070221b1c,0xa70079221b1d,0xa30075211b1d,0xaf007e211b1e,0xbb0085211b1f,0xbf0088221b1f,0xbb0084221a1f,0xbf0088231a1f,0xc3008b241a1f,0xc6008e251a1f,0xbf008a261a1e,0xc3008d271a1e,0xc3008c28191e,0xb9008628191d,0xbc008929191d,0xc0008c2a191d,0xb900882b191c,0xbd008b2c191c,0xb300852c191b,0xb700882d191b,0xb000852e191a,0xaa00822f1919,0xae0085301919,0xa5007f311818,0xa90082321818,0xa0007c321817,0xa40080331817,0x9a0079331816,0x940076341815,0x99007a351815,0x8f0073351814,0x930077361814,0x890070361813,0x84006d371812,0x7d0068381711,0x83006c391711,0x790065391710,0x7400633a170f,0x7000603b170e,0x6600583b170d,0x5b00503b170c]
  | 4 => #[0x6200563c170c,0x58004d3c170b,0x55004c3d170a,0x4a00423d1709,0x4800413e1708,0x3b00363e1607,0x2f002b3e1606,0x30002d3f1605,0x2200203f1604,0x11000f3f1603,0x3f1602,0x3f1601,0x3f1600,0x3f1500,0x3f1501,0x3f1502,0x10000e3f1503,0x3e1504,0x1e001b3e1505,0x2e002a3e1506,0x2e00293d1507,0x3a00343d1408,0x46003e3d1409,0x49003f3c140a,0x4b00413b140b,0x57004a3b140c,0x5a004c3a140d,0x6500543a140e,0x69005639140f,0x6b0056381310,0x75005d381311,0x6f0058371311,0x74005a361312,0x79005d351313,0x830064351314,0x7e005f341314,0x830061331315,0x850060321216,0x8a0062311217,0x8f0065301218,0x8a00612f1218,0x9500672f1219,0x9000632e1219,0x8b005f2d1219,0x9600662d121a,0x8d005d2c111a,0x9700632c111b,0x9300602b111b,0x9800622a111c,0x94005f29111c,0x9e006529111d,0x9a006128111d,0x96005e27111d,0x9c006026111e,0x97005b26101e,0x92005725101e,0x98005a24101f,0x94005723101f,0x8e0051230f1f,0x89004d220f1f,0x840049210f1f,0x78003f200e1f,0x6b0037200e1e,0x71003b210e1e]
  | 5 => #[0x630033210e1d,0x5b002c210d1d,0x620031220d1d,0x530027220d1c,0x5b002d230d1c,0x4b0023230d1b,0x42001e240d1a,0x2c000f250c19,0x390017260c19,0x1e0008260c18,0x2f0012270c18,0x270c17,0x23000b280c17,0x280b16,0x290b15,0x2a0b14,0x2b0b14,0x2b0b13,0x2c0b12,0x2d0b11,0x2e0a11,0x2e0a10,0x2f0a0f,0x300a0f,0x300a0e,0x310a0d,0x320a0c,0x330a0b,0x34090a,0x35090a,0x360909,0x360908,0x370907,0x380906,0x390906,0x3a0905,0x3a0804,0x3b0803,0x3c0803,0x3d0802,0x3d0801,0x3e0800,0x3f0800,0x3f0700,0x400700,0x240024410701,0x270026410702,0x370034420703,0x44003e430704,0x500048440705,0x540048440706,0x590050450606,0x5d0050450607,0x620050450608,0x6b0058460609,0x6f005846060a,0x74005f47060a,0x78005f47060b,0x7c005f47060c,0x7d006648050c,0x81006648050d,0x85006648050e,0x89006648050f,0x8d006c49050f]
  | 6 => #[0x90006c490510,0x94006c490511,0x8f006c490411,0x92006c490412,0x95006c490413,0x98006c490414,0x9c006c490415,0x9f006c490416,0x97006c490317,0x99006c490318,0x970066480318,0x990066480319,0x870066480219,0x87005f47021a,0x88005f47021b,0x86005846021b,0x87005846021c,0x86005045021c,0x87005045021d,0x65005045011d,0x64004844011d,0x64003e43011e,0x63003342011e,0x61002441011e,0x24002441001f,0x40001f,0x3f001f,0x3e001f,0x3d001f,0x3c001f,0x3b001f,0x3a001f,0x39001f,0x39001e,0x38001e,0x37001e,0x37001d,0x36001d,0x35001d,0x35001c,0x34001c,0x34001b,0x34001a,0x33001a,0x330019,0x330018,0x320017,0x320016,0x320115,0x320114,0x330114,0x330113,0x330112,0x330111,0x330211,0x340210,0x34020f,0x34020e,0x35020d,0x35020c,0x36020c,0x36020b,0x36030a,0x37030a]
  | 7 => #[0x370309,0x380308,0x380307,0x390306,0x3a0406,0x3a0405,0x3b0404,0x3b0403,0x3c0403,0x3d0402,0x3d0401,0x3e0400,0x3f0400,0x3f0500,0x400500,0x240024410501,0x330033420502,0x360033420503,0x3f003e430503,0x4a0048440504,0x4f0048440605,0x5f0058460606,0x68005f470607,0x6c005f470608,0x740066480609,0x7c006c49060a,0x8600724a070b,0x8e00784b070c,0x91007d4c070c,0x95007d4c070d,0x9d00824d070e,0xa400874e070f,0xaa008c4f0710,0xb10090500711,0xb40090500811,0xbb0095510812,0xbe0099520812,0xc20099520813,0xc8009d530814,0xce00a1540815,0xd400a5550915,0xd800a5550916,0xdf00a9560917,0xe300a9560918,0xe500ad570918,0xe900ad570919,0xeb00b1580919,0xef00b1580a19,0xf300b1580a1a,0xf500b5590a1a,0xf900b5590a1b,0xff00b85a0a1c,0x10300b85a0a1d,0x10800b85a0b1d,0x10d00b85a0b1e,0x10e00bc5b0b1e,0x11100b85a0b1f,0x11600b85a0c1f,0x11500b5590c1f,0x11900b5590d1f,0x11800b1580d1f,0x11600ad570d1f,0x11400a9560d1f,0x10f00a9560d1e]
  | 8 => #[0x11300a9560e1e,0x11200a5550e1e,0x11000a1540e1e,0x109009d530e1d,0x1070099520e1d,0xff0095510e1c,0x1030095510f1c,0x1010091500f1c,0xfb0091500f1b,0xf900914f0f1b,0xf100914e0f1a,0xe900914d0f19,0xe700904c0f19,0xe400974c1018,0xe200964b1018,0xd900954a1017,0xd10093491016,0xcb0092491015,0xc80091481015,0xc2008f481014,0xbf008e471014,0xbb0090471113,0xb2008c461112,0xa80087451111,0x9e0081441110,0x98007e44110f,0x94007b43110f,0x8d007743110e,0x86007343110d,0x7b006b42110c,0x7d006d42120c,0x75006842120b,0x69005e41120a,0x610058411209,0x54004c401208,0x4b0045401207,0x42003e401206,0x3a0037401305,0x30002e401304,0x260025401303,0xe000c3f1303,0x3f1302,0x3f1301,0x61005a421408,0x680060421409,0x76006b43150a,0x7d007043150b,0x88007944150c,0x8f007e44150d,0x9a008645150e,0xa4008d46150f,0xab0091461510,0xb6009a471611,0xc000a0481612,0xc900a5491613,0xd300aa4a1614,0xdc00af4b1615,0xe500b34c1616,0xee00b74d1617,0xf800be4e1718,0x10300c2501719,0x10c00c451171a,0x11500c652171b,0x11f00c954171c]
  | 9 => #[0x12800ca55171d,0x12c00d056181d,0x13600d258181e,0x14000d25a181f,0x14600d95c191f,0x13f00d95c191e,0x14200de5c1a1e,0x13200dd5b1a1c,0xd200b84f1b11,0xbf00ab4d1b0f,0xa300974a1c0c,0x8f0086481c0a,0x4d004b431c04,0x3e1c01,0x3b1d05,0x391d08,0x2a0023381d0a,0x44003a371d0c,0x4a003f361d0d,0x59004c361d0e,0x660057361d0f,0x6c005c351d10,0x780066351d11,0x83006f351d12,0x8e0077351d13,0x99007f351d14,0xa30087351d15,0xad008e351d16,0xb60095351d17,0xc3009e361d18,0xcd00a4361d19,0xd900ac371d1a,0xdb00af371e1a,0xe400b5371e1b,0xe700b7381e1b,0xf000bc381e1c,0xf300be391e1c,0xfc00c3391e1d,0xff00c53a1e1d,0x10d00cd3c1e1e,0x10f00cf3d1e1e,0x12700dd441e1f,0x12900de451e1f,0x12300dd461e1e,0x12500de471e1e,0x11f00dc481e1d,0x12100de491e1d,0x11900db491e1c,0x11b00dc4a1e1c,0x11300d94a1e1b,0x10b00d64a1e1a,0x10d00d74b1e1a,0x10600d44b1e19,0xfe00d14b1e18,0xf700cd4b1e17,0xf100cb4c1e16,0xea00c74c1e15,0xe800c54b1e15,0xe100c14b1e14,0xd900bd4b1e13,0xd200b84b1e12,0xcb00b44b1e11,0xba00a84a1e0f,0xa9009b491e0d]
  | 10 => #[0xa20096491e0c,0x96008c481d0b,0x8f0087481d0a,0x85007d471d09,0x73006e461d07,0x3c1d02,0xb30081221b1e,0xc2008c231b1f,0xca0090261a1f,0xcd0093271a1f,0xc60090281a1e,0xca0093291a1e,0xc7008f29191e,0xc3008f2b191d,0xc1008e2d191c,0xba008b2e191b,0xbe008f2f191b,0xb400882f191a,0xb8008c30191a,0xb20089311919,0xb6008c321919,0xad0086331818,0xa80083341817,0xa20080351816,0x9d007e361815,0x98007b371814,0x930078381813,0x890071381812,0x8e0076391812,0x8800713a1711,0x7e006a3a1710,0x7a00683b170f,0x7600663c170e,0x6c005e3c170d,0x69005c3d170c,0x5f00543d170b,0x5c00533e170a,0x52004b3e1709,0x4500403f1607,0x3b00373f1606,0x100010401601,0x401600,0x3e1503,0x1c00193d1506,0x2e00283c1408,0x3c00343c1409,0x3f00363b140a,0x4f00423a140c,0x53004539140d,0x5e004e39140e,0x62005038140f,0x650050371310,0x690052361311,0x6e0055351312,0x730058341313,0x78005a331314,0x7d005d321315,0x780058311315,0x80005c311216,0x85005e301217,0x86005d2e1218,0x86005b2c1219,0x9100622c121a,0x8800592b111a]
  | 11 => #[0x8e005c2a111b,0x8f005b28111c,0x91005a26111d,0x97005d25111e,0x8d005424101e,0x89005023101e,0x8f005322101f,0x7f0045200f1f,0x330a0c,0x340a0b,0x370908,0x3b0804,0x490040430705,0x530048440606,0x660050450609,0x74005846060b,0x79005f47050c,0x7d005f47050d,0x81005f47050e,0x8d0066480510,0x910066480511,0x8b0066480411,0x8f0066480412,0x920066480413,0x960066480414,0x990066480415,0x9c0066480416,0x92005f470317,0x94005f470318,0x97005f470319,0x940058460319,0x830058460219,0x85005846021a,0x84005045021b,0x84004844021c,0x83003e43021d,0x63003e43011d,0x62003342011d,0x60000b40011e,0x5e000b3f011e,0x38001f,0x37001f,0x36001e,0x35001e,0x34001d,0x33001c,0x32001b,0x32001a,0x320019,0x310019,0x310018,0x310017,0x310016,0x310115,0x310114,0x320113,0x320112,0x320111,0x320211,0x330210,0x33020f,0x34020d,0x35020b,0x390406]
  | 12 => #[0x8000724a060a,0xa7008c4f070f,0xd200a1540915,0xdc00a5550917,0xfd00b5590a1c,0x10f00b5590b1f,0x11300b1580c1f,0x11200a5550d1f,0x10d00a5550d1e,0x10e009d530e1e,0x1050095510e1d,0xfd0090500e1c,0xff00914f0f1c,0xf700914e0f1b,0xef00914d0f1a,0xe500904b0f19,0xe000964a1018,0xd70094491017,0xd50093481017,0xce0092481016,0xc6008f471015,0xbd008c461014,0xb5008c451113,0xaf008a451112,0xa50084441111,0x9b007e431110,0x91007842110f,0x8a007442110e,0x82006f42110d,0x77006741110c,0x78006941120c,0x71006341120b,0x64005940120a,0x5c0053401209,0x3800333f1206,0x2d002a3f1305,0x20001e3f1304,0x3b0038411404,0x430040411405,0x590053421407,0x81007444150b,0x8c007d45150c,0x93008245150d,0x9d008946150e,0xa7009047150f,0xae0094471510,0xb9009c481611,0xc200a2491612,0xcc00a84a1613,0xd500ac4b1614,0xde00b14c1615,0xe700b54d1616,0xf000b84e1617,0xfb00bf4f1718,0x10500c3511719,0x10e00c552171a,0x11700c753171b,0x11900c854171b,0x12100c955171c,0x12900ca56171d,0x12e00d157181d,0x13800d259181e,0x14200d35b181f,0x13b00de5c1a1d]
  | 13 => #[0x11000d7561b18,0x10700d4551b17,0xed00c8521b14,0xdb00bd501b12,0xc900b24e1b10,0xb600a44c1b0e,0x99008e491c0b,0x84007d471c09,0x3a1d07,0x22001c391d09,0x3d0035381d0b,0x530047371d0d,0x600053371d0e,0x6c005d371d0f,0x720062361d10,0x7d006b361d11,0x880074361d12,0x93007c361d13,0x9d0083361d14,0xa7008b361d15,0xb40095371d16,0xbe009b371d17,0xc700a1371d18,0xd300aa381d19,0xdc00af381d1a,0xe100b4391e1a,0xea00ba391e1b,0xf600c13a1e1c,0xf900c33b1e1c,0x10100c73b1e1d,0x10400c93c1e1d,0x11200d13e1e1e,0x11400d33f1e1e,0x12b00e0461e1f,0x12d00e1471e1f,0x12700df481e1e,0x12800e0491e1e,0x12200df4a1e1d,0x11d00dd4b1e1c,0x11500da4b1e1b,0x11700dc4c1e1b,0x10f00d94c1e1a,0x10800d64c1e19,0x10200d44d1e18,0xfb00d04d1e17,0xf400cd4d1e16,0xec00c94d1e15,0xe300c34c1e14,0xdc00bf4c1e13,0xd500bb4c1e12,0xcd00b64c1e11,0xc400af4b1e10,0xbd00aa4b1e0f,0xb300a34a1e0e,0xac009e4a1e0d,0xa10095491d0c,0x370036421d02,0x9a0073241c1b,0x97006f241b1b,0xab007d231b1d,0xb70084231b1e,0xc6008f241b1f,0xd10096281a1f,0xcd00962a1a1e]
  | 14 => #[0xcd00942b191e,0xc700912c191d,0xca00942d191d,0xc400912e191c,0xc800942f191c,0xc2009230191b,0xbb008f31191a,0xb9008f331919,0xb10089341818,0xac0087351817,0xa60084361816,0xa10081371815,0x9c007f381814,0x97007c391813,0x93007a3a1812,0x8c00763b1711,0x83006f3b1710,0x7f006d3c170f,0x7b006b3d170e,0x7200643d170d,0x6f00623e170c,0x66005b3e170b,0x5a00523f1709,0x50004a3f1708,0x320030401604,0x270026401603,0x1c001c401602,0x3d1505,0x1d00183c1507,0x3000293b1409,0x4200383a140b,0x46003a39140c,0x4a003d38140d,0x57004738140e,0x5c004a37140f,0x5e004a361310,0x63004c351311,0x68004f341312,0x6d0052331313,0x730055321314,0x720053301315,0x7a0057301216,0x80005a2f1217,0x7b00552e1217,0x8000582d1218,0x8100572b1219,0x87005a2a121a,0x8300552a111a,0x89005829111b,0x84005428111b,0x8b005727111c,0x8c005725111d,0x93005a24111e,0x84004c22101e,0x8a005021101f,0x310a0e,0x320a0d,0x380907,0x3e0801,0x4e0042430706,0x580048440607,0x6b005045060a,0x78005846060c,0x75005846050c]
  | 15 => #[0x79005846050d,0x85005f47050f,0x8a005f470510,0x8e005f470511,0x88005f470411,0x8c005f470412,0x8f005f470413,0x93005f470414,0x96005f470415,0x960058460416,0x8f0058460317,0x920058460318,0x8f0050450318,0x920050450319,0x810050450219,0x81004844021a,0x80003e43021b,0x82003e43021c,0x80003342021c,0x7f002441021d,0x61002441011d,0x5f000b40011d,0x5b000b3e011e,0x59000b3d011e,0x36001f,0x35001f,0x34001e,0x33001e,0x33001d,0x32001d,0x31001c,0x31001b,0x30001a,0x300019,0x300018,0x300017,0x300016,0x300115,0x300114,0x310113,0x310112,0x310111,0x320210,0x32020f,0x33020e,0x34020c,0x35030a,0x370308,0x380306,0x3a0404,0x550050450605,0x700066480608,0x9900824d070d,0xed00ad570a19,0xf700b1580a1b,0xfc00b1580a1c,0x10100b5590a1d,0x10700b5590b1d,0x10b00b5590b1e,0x10e00b1580b1f,0x11100ad570c1f,0x11100a1540d1f,0x10a009d530d1e,0x10c0099520e1e]
  | 16 => #[0x10a0095510e1e,0x1030090500e1d,0x101008c4f0e1d,0xf900894e0e1c,0xfd00914e0f1c,0xfb00914d0f1c,0xf500914d0f1b,0xf300914c0f1b,0xed00914c0f1a,0xeb00904b0f1a,0xe300904a0f19,0xe0008f490f19,0xdd0095491018,0xdb0094481018,0xd20092471017,0xcc0091471016,0xc3008e461015,0xba008a451014,0xb2008a441113,0xac0087441112,0xa90085431112,0xa20082431111,0x98007b421110,0x8d007441110f,0x86007041110e,0x7e006c41110d,0x74006540120c,0x6c005f40120b,0x55004c3f1209,0x4b00443f1208,0x42003c3f1207,0x3c0039401605,0x460042401706,0x4d0049411706,0x550050411707,0x5e0057411708,0x66005e411709,0x73006942170a,0x7b006f42170b,0x86007943170c,0x8e007e43170d,0x9a008844180e,0xa1008d44180f,0xa5009045180f,0xac0095451810,0xb6009c461811,0xc000a3471812,0xca00a9481813,0xd100ac481814,0xd300ae491814,0xda00b2491815,0xdd00b44a1815,0xe800bc4b1916,0xef00be4b1917,0xf100c04c1917,0xf800c34c1918,0xfa00c44d1918,0x10100c74d1919,0x10300c84e1919,0x10500c94f1919,0x10c00cb4f191a,0x10e00cc50191a,0x11700cf51191b,0x12000d152191c]
  | 17 => #[0x12400d7531a1c,0x12b00d8531a1d,0x12d00d9541a1d,0x12f00da551a1d,0x13600db551a1e,0x13700db561a1e,0x13900dc571a1e,0x14200dd581a1f,0x14400de591a1f,0x14600e3591b1f,0x14800e45a1b1f,0x14900e45b1b1f,0x14200e35b1b1e,0x13d00e85b1c1d,0x13500e65a1c1c,0x12e00e55a1c1b,0x12c00e4591c1b,0x12500e2591c1a,0x11c00df581c19,0x11a00de571c19,0x11400dc571c18,0x10b00d9561c17,0x10200d5551c16,0xf900d1541c15,0xfb00d3541d15,0xf200ce531d14,0xe900c9521d13,0xe200c5521d12,0xe000c3511d12,0xd700be501d11,0xcd00b74f1d10,0xc400b14e1d0f,0xbb00aa4d1d0e,0xb100a24c1d0d,0xa7009b4b1d0c,0x9d00934a1d0b,0x93008a491d0a,0x890081481d09,0x7e0078471d08,0x6c0068461d06,0x540052441e04,0x460045431e03,0x3e003d421e03,0x2c002c411e02,0x240024411e01,0x401e00,0x3f1e00,0x3e1e00,0x3d1e01,0x3d1e02,0x3c1e03,0x3b1e04,0x3a1e05,0x3a1e06,0x391e06,0x391e07,0x381e08,0x40001381e09,0x190013371e0a,0x34002c371e0b,0x3b0032361e0c,0x430038351e0d,0x530047351e0e,0x610053351e0f]
  | 18 => #[0x680058341e10,0x740062341e11,0x80006c341e12,0x8b0075341e13,0x96007d341e14,0xa00085341e15,0xab008d341e16,0xb50094341e17,0xc0009d341f18,0xbe009b341e18,0xc800a1341e19,0xca00a4341f19,0xcb00a4351e19,0xd700ad351f1a,0xe300b5361f1b,0xec00ba361f1c,0xef00bd371f1c,0xf800c2371f1d,0xfb00c4381f1d,0x10700cb391f1e,0x10a00cd3a1f1e,0x10c00cf3b1f1e,0x11500d33b1f1f,0x11800d43c1f1f,0x11a00d63d1f1f,0x11d00d83e1f1f,0x11f00da3f1f1f,0x12200dc401f1f,0x12300dd411f1f,0x12500de421f1f,0x12700df431f1f,0x12100de441f1e,0x11d00dd461f1d,0x11f00de471f1d,0x94008a471e0b,0x8c0084471e0a,0x81007a461e09,0x7a0074461e08,0x6e006a451e07,0x670064451e06,0x62005e441e06,0x5b0058441e05,0x4d004b431e04,0x820060251b19,0x8b0066241b1a,0xac007a211a1e,0xb70081211a1f,0xc3008925191f,0xbc008626191e,0xbf008927191e,0xb000812c181b,0xb400852d181b,0xad00822e181a,0xa7007e2f1819,0xab0082301819,0x960077351715,0x8d0070351714,0x910074361714,0x87006d361713,0x82006a371712,0x6f005e3b160e,0x6500563b160d,0x5a004e3b160c,0x6100543c160c]
  | 19 => #[0x56004c3c160b,0x54004a3d160a,0x4900413d1609,0x4700403e1608,0x2f002c3f1505,0x2200203f1504,0x3f1401,0x3f1402,0xf000d3f1403,0x3e1404,0x1d001a3e1405,0x2d00293e1406,0x2d00283d1407,0x3900323d1308,0x45003d3d1309,0x47003d3c130a,0x4a003f3b130b,0x5500483b130c,0x5800493a130d,0x6300523a130e,0x67005439130f,0x690053381210,0x73005a381211,0x6d0055371211,0x710057361212,0x760059351213,0x800060351214,0x7b005b341214,0x80005e331215,0x81005c321116,0x86005e311117,0x8c0060301118,0x87005c2f1118,0x9100622f1119,0x8c005f2e1119,0x87005b2d1119,0x9200612d111a,0x8900582c101a,0x93005e2c101b,0x8e005b2b101b,0x94005d2a101c,0x8f005929101c,0x9a005f29101d,0x95005c28101d,0x8b0053270f1d,0x910055260f1e,0x8d0051250f1e,0x930054240f1f,0x88004a230e1f,0x830047220e1f,0x7e0043210e1f,0x76003c210d1f,0x700038200d1f,0x630030200d1e,0x690034210d1e,0x520024210c1d,0x5a0029220c1d,0x4a0020220c1c,0x520025230c1c,0x41001b230c1b,0x340012230b1b,0x29000c240b1a,0x1a0005250b19,0x2c000f260b19]
  | 20 => #[0x260b18,0x270a18,0x270a17,0x280a17,0x280a16,0x290a15,0x2a0a14,0x2b0a14,0x2b0a13,0x2c0912,0x2d0911,0x2e0911,0x2e0910,0x2f090f,0x30090f,0x30090e,0x31080d,0x32080c,0x33080b,0x34080a,0x35080a,0x360809,0x360708,0x370707,0x380706,0x390706,0x3a0705,0x3a0704,0x3b0703,0x3c0703,0x3d0702,0x3d0601,0x3e0600,0x3f0600,0x400600,0x240024410601,0x270025410602,0x370033420603,0x43003e430504,0x4e0048440505,0x520048440506,0x580050450506,0x5c0050450507,0x600050450508,0x670058460409,0x6a005846040a,0x6f005f47040a,0x72005f47040b,0x76005f47040c,0x7a006648040c,0x7e006648040d,0x81006648040e,0x85006648040f,0x82006c49030f,0x85006c490310,0x88006c490311,0x8a006c490312,0x81006c490213,0x83006c490214,0x84006c490215,0x85006c490216,0x87006c490217,0x88006c490218,0x660066480118]
  | 21 => #[0x660066480119,0x66005f47011a,0x66005f47011b,0x65005846011b,0x58005846001c,0x50005045001c,0x50005045001d,0x48004844001d,0x3e003e43001e,0x33003342001e,0x24002441001e,0x4a000939011e,0x45000838011e,0x40000737011e,0x3c000737011d,0x35000536011d,0x50000f35021d,0x4b000e35021c,0x44000c34021c,0x3d000b34021b,0x36000934021a,0x2b000633021a,0x1f0003330219,0x3d000e330319,0x33000b330318,0x130001320317,0x220006320416,0x320415,0x320414,0x330414,0x330413,0x330412,0x330411,0x330511,0x340510,0x34050f,0x34050e,0x35050d,0x35050c,0x36060c,0x36060b,0x36060a,0x37060a,0x370609,0x380608,0x380607,0x390606,0x3a0706,0x3b0704,0x3d0701,0x3e0700,0x400800,0x240024410801,0x330033420802,0x380035420803,0x40003e430803,0x4c0048440804,0x51004a440905,0x5c0052450906,0x620058460906,0x6b005f470907,0x70005f470908,0x790066480909,0x81006c49090a]
  | 22 => #[0x8b00724a0a0b,0x9400784b0a0c,0x97007d4c0a0c,0x9c007d4c0a0d,0xa300824d0a0e,0xab00874e0a0f,0xb2008c4f0a10,0xba0090500a11,0xbc0090500b11,0xc30095510b12,0xc60099520b12,0xcb0099520b13,0xd2009d530b14,0xd900a1540b15,0xde00a5550c15,0xe300a5550c16,0xe900a9560c17,0xee00a9560c18,0xf000ad570c18,0xf500ad570c19,0xf700b1580c19,0xfa00b1580d19,0xff00b1580d1a,0x10100b5590d1a,0x10600b5590d1b,0x10d00b85a0d1c,0x11100b85a0d1d,0x11600b85a0e1d,0x11b00b85a0e1e,0x11c00bc5b0e1e,0x12000b85a0e1f,0x12400b85a0f1f,0x12200b5590f1f,0x12400b158101f,0x12200ad57101f,0x12100a956101f,0x11b00a956101e,0x11900a555101e,0x11d00a555111e,0x11b00a154111e,0x11300a153111d,0x11100a152111d,0x10900a151111c,0x10700a150111c,0x10400a850121b,0x10200a74f121b,0xfa00a64e121a,0xf200a54d1219,0xef00a44c1219,0xe900a34c1218,0xe700a24b1218,0xde00a04a1217,0xe100a54a1317,0xd800a2491316,0xd100a0491315,0xcf009e481315,0xc8009c481314,0xc5009a471314,0xbf0098471313,0xb50093461312,0xac008d451311,0xa30089441410,0x9c008544140f,0x99008243140f]
  | 23 => #[0x92007e43140e,0x8a007943140d,0x7f007042140c,0x78006b42140b,0x6b006141140a,0x6c006241150a,0x64005c411509,0x56004f401508,0x4e0048401507,0x440040401506,0x3b0038401505,0x31002f401504,0x270026401503,0x63005c421708,0x6b0063421709,0x77006d43170a,0x7f007343170b,0x8a007c44170c,0x91008244170d,0x9d008b45180e,0xa8009346180f,0xaf0098461810,0xb9009f471811,0xc300a5481812,0xcc00ab491813,0xd600b04a1814,0xdf00b54b1815,0xea00bd4c1916,0xf300c24d1917,0xfc00c64e1918,0x10700ca501919,0x11000cd51191a,0x11900d052191b,0x12200d253191c,0x12600d8541a1c,0x13000da561a1d,0x13b00dd581a1e,0x14500de5a1a1f,0x14b00e45c1b1f,0x14400e45c1b1e,0x13600e75b1c1c,0xd400bb4f1d11,0xc100ae4d1d0f,0xa400984a1d0c,0x3e1e01,0x3b1e05,0x391e08,0x2c0025381e0a,0x45003c371e0c,0x4c0041361e0d,0x5b004e361e0e,0x680059361e0f,0x6e005e351e10,0x7a0068351e11,0x850071351e12,0x900079351e13,0x9a0081351e14,0xa50089351e15,0xaf0090351e16,0xb80097351e17,0xc700a3361f18,0xc500a1361e18,0xcf00a7361e19,0xd100a9361f19]
  | 24 => #[0xdd00b2371f1a,0xe600b7371f1b,0xe900ba381f1b,0xf200bf381f1c,0xf500c1391f1c,0xfe00c6391f1d,0x10100c83a1f1d,0x10f00d13c1f1e,0x11100d23d1f1e,0x12900e1441f1f,0x12b00e2451f1f,0x12300df451f1e,0x12500e0461f1e,0x12100e0481f1d,0x12300e1491f1d,0x97008d481e0b,0x900087481e0a,0x85007e471e09,0x73006e461e07,0xb0007d221a1e,0xc6008c26191f,0xca008f27191f,0xb700882e181b,0xbb008b2f181b,0xb100852f181a,0xb5008830181a,0xaf0085311819,0xb30089321819,0x9b007b361715,0x960078371714,0x910076381713,0x87006f381712,0x8c0073391712,0x7400643c160e,0x6b005c3c160d,0x67005b3d160c,0x5e00533d160b,0x5b00523e160a,0x5100493e1609,0x3a00363f1506,0x100010401501,0x401500,0x3e1403,0x1b00173d1406,0x2c00263c1308,0x3b00333c1309,0x3d00343b130a,0x4d00403a130c,0x51004239130d,0x5c004b39130e,0x60004e38130f,0x62004d371210,0x67004f361211,0x6b0052351212,0x700054341213,0x750057331214,0x7a0059321215,0x750054311215,0x7c0058311116,0x81005a301117,0x8200582e1118,0x8200572c1119,0x8400542b101a,0x8900572a101b]
  | 25 => #[0x8b005628101c,0x91005827101d,0x8c005526101d,0x86004f260f1d,0x88004e240f1e,0x83004a230f1e,0x33080c,0x34080b,0x370708,0x47003e430505,0x620050450409,0x6e005846040b,0x7a005f47040d,0x7d005f47040e,0x7f006648030f,0x820066480310,0x850066480311,0x870066480312,0x7e0066480213,0x800066480214,0x820066480215,0x830066480216,0x82005f470217,0x84005f470218,0x65005f470118,0x66005f470119,0x650058460119,0x65005846011a,0x65005045011b,0x48004844001c,0x3e003e43001d,0x33003342001d,0x40001e,0x3f001e,0x39000636011e,0x32000535011e,0x2c000435011d,0x22000234011d,0x4a000e34021d,0x3d000a33021c,0x2a000532021b,0x1d000332021a,0x320219,0x270006310319,0x130001310318,0x310317,0x310416,0x310415,0x310414,0x320413,0x320412,0x320411,0x320511,0x330510,0x33050f,0x34050d,0x35060c,0x35060b,0x8500724a090a,0xae008c4f0a0f,0xdc00a1540c15,0xe700a5550c17,0x10b00b5590d1c,0x11e00b5590e1f]
  | 26 => #[0x12000b1580f1f,0x11f00ad570f1f,0x11f00a555101f,0x11700a154101e,0x11900a153111e,0x10f00a151111d,0x10500a14f111c,0x10000a74e121b,0xf800a64d121a,0xed00a34b1219,0xe500a14a1218,0xdc009f491217,0xdc00a2481317,0xd500a1481316,0xcc009d471315,0xc30098461314,0xb90093451313,0xb20090451312,0xa9008a441311,0xa00086431410,0x95007f42140f,0x8e007a42140e,0x86007542140d,0x7b006c41140c,0x73006741140b,0x67005d40150a,0x5f0057401509,0x3b0039411604,0x440041411605,0x5b0056421707,0x83007744170b,0x8e008045170c,0x95008545170d,0xa1008e46180e,0xab009647180f,0xb2009a471810,0xbc00a1481811,0xc500a7491812,0xcf00ad4a1813,0xd800b24b1814,0xe100b74c1815,0xec00bf4d1916,0xf500c34e1917,0xfe00c74f1918,0x10900cc511919,0x11200cf52191a,0x11b00d153191b,0x11d00d254191b,0x12400d354191c,0x12500d455191c,0x12800d9551a1c,0x13200db571a1d,0x13d00dd591a1e,0x14700df5b1a1f,0x13f00e85c1c1d,0x11200db561c18,0x10900d7551c17,0xef00cc521d14,0xdd00c1501d12,0xcb00b54e1d10,0xb800a74c1d0e,0x9a008f491d0b,0x3a1e07,0x24001e391e09]
  | 27 => #[0x3f0037381e0b,0x540049371e0d,0x620055371e0e,0x6e005f371e0f,0x740063361e10,0x7f006d361e11,0x8a0076361e12,0x94007e361e13,0x9f0085361e14,0xa9008d361e15,0xb60097371e16,0xc0009e371e17,0xcb00a6371f18,0xc900a4371e18,0xd500ac381e19,0xd700af381f19,0xde00b2381e1a,0xe300b7391f1a,0xec00bc391f1b,0xf800c43a1f1c,0xfb00c63b1f1c,0x10400ca3b1f1d,0x10600cc3c1f1d,0x11400d43e1f1e,0x11700d63f1f1e,0x12d00e3461f1f,0x12f00e4471f1f,0x12700e2471f1e,0x12900e3481f1e,0x12400e24a1f1d,0xb40080231a1e,0xcd009228191f,0xca00922a191e,0xbf008e30181b,0xb9008b31181a,0xb7008c331819,0x9f007f371715,0x9a007c381714,0x95007a391713,0x9100783a1712,0x7a00693d160e,0x7100623d160d,0x6e00613e160c,0x6400593e160b,0x5900513f1609,0x4f00493f1608,0x1c001b401502,0x3d1405,0x1b00163c1407,0x2e00273b1309,0x4000353a130b,0x44003839130c,0x48003a38130d,0x55004438130e,0x59004737130f,0x5b0047361210,0x600049351211,0x65004c341212,0x6a004f331213,0x6f0052321214,0x6f004f301215,0x770053301116,0x7c00562f1117,0x7700512e1117]
  | 28 => #[0x7c00542d1118,0x7d00522b1119,0x7f00502a101a,0x85005329101b,0x7f004f28101b,0x86005227101c,0x87005125101d,0x81004b250f1d,0x7d0046220f1e,0x31090e,0x32080d,0x380707,0x3e0601,0x4b003e430506,0x560048440507,0x65005045040a,0x72005846040c,0x76005846040d,0x81005f47040f,0x7b005f47030f,0x7e005f470310,0x81005f470311,0x84005f470312,0x7b005f470213,0x7d005f470214,0x7f005f470215,0x7e0058460216,0x800058460217,0x820058460218,0x640050450118,0x640050450119,0x63004844011a,0x62003e43011b,0x3e003e43001c,0x33003342001c,0x24002441001d,0x40001d,0x3e001e,0x3d001e,0x2a000334011e,0x1e000233011e,0x12000033011d,0x32011d,0x3c000a32021d,0x29000531021c,0x1b000231021b,0x30021a,0x300219,0x140001300319,0x300318,0x300317,0x300416,0x300415,0x300414,0x310413,0x310412,0x310411,0x320510,0x32050f,0x33050e,0x34050c,0x34060c,0x35060a,0x370608]
  | 29 => #[0x380606,0x570050450905,0x740066480908,0x9f00824d0a0d,0xf800ad570d19,0x10400b1580d1b,0x10900b1580d1c,0x11000b5590d1d,0x11400b5590e1d,0x11900b5590e1e,0x11c00b1580e1f,0x11d00a9560f1f,0x11d00a154101f,0x116009d53101e,0x114009952101e,0x11700a152111e,0x11500a151111e,0x10d00a150111d,0x10b00a14f111d,0x10300a04e111c,0x10100a04d111c,0xfe00a64d121b,0xfc00a64c121b,0xf600a54c121a,0xf400a44b121a,0xeb00a24a1219,0xe900a1491219,0xe200a0491218,0xe0009f481218,0xd9009e481217,0xd900a1471317,0xd3009f471316,0xc9009b461315,0xc00096451314,0xb60091441313,0xaf008e441312,0xac008b431312,0xa50088431311,0x9d0084421410,0x92007c41140f,0x8a007741140e,0x83007241140d,0x77006840140c,0x6e006240140b,0x66005c40140a,0x5800503f1509,0x4e00483f1508,0x45003f3f1507,0x320031411403,0x52004d421406,0x66005f431408,0x6d0064431409,0x7a006f44150a,0x96008546150d,0xb10096481510,0xbc009f491611,0xc500a44a1612,0xce00aa4b1613,0xd700ae4c1614,0xe000b24d1615,0xe900b64e1616,0xf200b94f1617,0xfd00c0501718,0xff00c2511718]
  | 30 => #[0x10700c4521719,0x11000c653171a,0x11200c754171a,0x11a00c955171b,0x12300ca56171c,0x12b00cb57171d,0x12f00d158181d,0x13a00d25a181e,0x14400d35c181f,0x14800d95d191f,0x14100d95d191e,0xf600cc531b15,0xe400c3511b13,0xad009e4b1c0d,0x790073461c08,0x61005d441c06,0x3d1c03,0x3c1d04,0x3b1d06,0x1a00163a1d08,0x370030391d0a,0x4d0043381d0c,0x5a004f381d0d,0x670059381d0e,0x780067371d10,0x830070371d11,0x8d0078371d12,0x970080371d13,0xa10087371d14,0xaf0092381d15,0xb80098381d16,0xc1009e381d17,0xce00a7391d18,0xd700ac391d19,0xda00af3a1d19,0xe200b43a1d1a,0xe400b73a1e1a,0xf000be3b1e1b,0xfb00c53c1e1c,0xfe00c73d1e1c,0x10700cb3d1e1d,0x10900cd3e1e1d,0x11700d5401e1e,0x11900d6411e1e,0x12f00e2481e1f,0x13000e3491e1f,0x12a00e24a1e1e,0x12c00e34b1e1e,0x12400e04b1e1d,0x12600e14c1e1d,0x11f00df4c1e1c,0x12000e04d1e1c,0x11900dd4d1e1b,0x11100da4d1e1a,0x11300dc4e1e1a,0x10c00d94e1e19,0x10400d54e1e18,0xfd00d24e1e17,0xf600cf4e1e16,0xef00cb4e1e15,0xe500c54d1e14,0xde00c14d1e13,0xd700bd4d1e12,0xc600b24c1e10]
  | 31 => #[0xb600a64b1e0e,0xa500994a1e0c,0x530051441d04,0x92006e251c1a,0xa40078241b1c,0xaf0080241b1d,0xbb0088241b1e,0xc90091251b1f,0xcd0094261b1f,0xd40099291a1f,0xd7009b2a1a1f,0xd000982b1a1e,0xd4009b2c1a1e,0xd100972c191e,0xce00972e191d,0xd1009a2f191d,0xcb009730191c,0xce009a31191c,0xc5009431191b,0xc8009732191b,0xbf009232191a,0xc3009533191a,0xbd0092341919,0xc00095351919,0xb5008c351818,0xb9008f361818,0xb0008a361817,0xb3008d371817,0xae008b381816,0xa50085381815,0xa90089391815,0xa00083391814,0xa400863a1814,0x9c00803a1813,0x97007e3b1812,0x91007a3c1711,0x8800733c1710,0x8400723d170f,0x7800693e170d,0x6c00613f170b,0x63005a3f170a,0x4e0049401607,0x450041401606,0x3e1502,0x3d1504,0x3c1506,0x1d00173b1408,0x34002b3a140a,0x38002d39140b,0x3c003038140c,0x4f004037140e,0x54004336140f,0x570043351310,0x5c0046341311,0x610049331312,0x67004d321313,0x6d0050311314,0x6c004e2f1315,0x6f004d2e1216,0x7500512d1217,0x7b00542c1218,0x7c00532a1219,0x82005629121a,0x7e005129111a]
  | 32 => #[0x7f005027111b,0x86005326111c,0x87005324111d,0x8e005623111e,0x7e004821101e,0x85004c20101f,0x2d0b12,0x2f0a10,0x36090a,0x2d002a410703,0x3c0037420704,0x5c0048440608,0x610048440609,0x6f005045060b,0x74005045060c,0x7e005846050e,0x82005846050f,0x860058460510,0x8a0058460511,0x850058460411,0x880058460412,0x8c0058460413,0x8f0058460414,0x8c0050450414,0x900050450415,0x930050450416,0x8c0050450317,0x8a0048440317,0x8d0048440318,0x8d003e430319,0x7c003e430219,0x7c003342021a,0x7e003342021b,0x7c002441021b,0x7d002441021c,0x7b001640021c,0x7a00163f021d,0x5d000b3f011d,0x5a000b3e011d,0x55000b3c011e,0x52000a3b011e,0x34001f,0x33001f,0x32001e,0x31001e,0x31001d,0x30001d,0x30001c,0x2f001c,0x2f001b,0x2f001a,0x2f0019,0x2e0018,0x2f0018,0x2f0017,0x2f0016,0x2f0115,0x2f0114,0x300113,0x300112,0x300111,0x310211,0x310210,0x33020d]
  | 33 => #[0x33020c,0x34020b,0x360309,0x3c0402,0xd600a1540916,0xe700a9560919,0xf100ad570a1a,0xf600ad570a1b,0x10000b1580a1d,0x10500b1580b1d,0x10900b1580b1e,0x10c00ad570b1f,0x10f00a9560c1f,0x10e00a5550c1f,0x10f009d530d1f,0x10d0099520d1f,0x1080099520d1e,0x1080090500e1e,0xff00894e0e1d,0xfd00894d0e1d,0xf700894d0e1c,0xf900914c0f1c,0xf100904b0f1b,0xe900904a0f1a,0xde008e480f19,0xd80093471018,0xd00091461017,0xc7008e451016,0xc0008c451015,0xbd008a441015,0xb70088441014,0xb40086431014,0xaf0088431113,0xa60082421112,0x9f007f421111,0x9b007c411111,0x940079411110,0x89007140110f,0x82006d40110e,0x7a006840110d,0x73006340110c,0x6e005f3f120c,0x6600593f120b,0x5d00533f120a,0x330032411603,0x53004f421706,0x680061431708,0x700067431709,0x7c007244170a,0x98008846170d,0xb5009d481810,0xbe00a4491811,0xc800aa4a1812,0xd100af4b1813,0xdb00b44c1814,0xe400b94d1815,0xee00c14e1916,0xf700c54f1917,0x10000c8501918,0x10200ca511918,0x10b00cd521919,0x11400d053191a,0x11600d154191a,0x11f00d355191b]
  | 34 => #[0x12700d556191c,0x12900d9561a1c,0x13400dc581a1d,0x13e00de5a1a1e,0x14900df5c1a1f,0x14d00e55d1b1f,0x14600e45d1b1e,0xf800d1531d15,0xe600c7511d13,0xae009f4b1d0d,0x3d1e03,0x3c1e04,0x3b1e06,0x1d00183a1e08,0x390032391e0a,0x4e0045381e0c,0x5c0051381e0d,0x68005b381e0e,0x790069371e10,0x840072371e11,0x8f007a371e12,0x990082371e13,0xa30089371e14,0xb00094381e15,0xba009b381e16,0xc300a1381e17,0xd100ac391f18,0xd000aa391e18,0xd800af391e19,0xda00b2391f19,0xdc00b23a1e19,0xe600ba3a1f1a,0xf200c13b1f1b,0xfe00c83c1f1c,0x10000ca3d1f1c,0x10900ce3d1f1d,0x10b00d03e1f1d,0x11900d8401f1e,0x11b00d9411f1e,0x13100e6481f1f,0x13300e7491f1f,0x12b00e4491f1e,0x12c00e54a1f1e,0x12600e44b1f1d,0x12800e54c1f1d,0x9b0090491e0b,0x7e0078471e08,0x6c0068461e06,0x8f006a251b1a,0xb70084241a1e,0xd1009529191f,0xd400972a191f,0xc2009131181b,0xc6009432181b,0xbd008e32181a,0xc0009133181a,0xba008f341819,0xbe0092351819,0xa70086391715,0x9e0080391714,0xa200843a1714,0x9a007e3a1713,0x95007c3b1712,0x7600673e160d]
  | 35 => #[0x6b005f3f160b,0x6200583f160a,0x3e1402,0x3d1404,0x3c1406,0x1a00143b1308,0x3100283a130a,0x35002b39130b,0x3a002e38130c,0x4d003d37130e,0x52004036130f,0x540040351210,0x590043341211,0x5e0046331212,0x640049321213,0x69004c311214,0x69004a2f1215,0x6b00492e1116,0x71004c2d1117,0x77004f2c1118,0x78004e2a1119,0x79004c29101a,0x7a004b27101b,0x81004e26101c,0x82004d24101d,0x7c0047240f1d,0x780042210f1e,0x2d0912,0x2f0910,0x36080a,0x2c0029410603,0x3a0033420504,0x5a0048440508,0x5c0048440409,0x69005045040b,0x6d005045040c,0x79005846040e,0x7d005846040f,0x77005846030f,0x7a0058460310,0x7e0058460311,0x810058460312,0x780058460213,0x7a0058460214,0x770050450214,0x7a0050450215,0x7c0050450216,0x7e0050450217,0x7b0048440217,0x7d0048440218,0x620048440118,0x61003e430119,0x60003342011a,0x61003342011b,0x5f002441011b,0x24002441001c,0x40001c,0x3f001d,0x3e001d,0x3c001e,0x3b001e,0xa000032011e,0x31011e,0x31011d]
  | 36 => #[0x30011d,0x28000530021d,0x1a000230021c,0x2f021c,0x2f021b,0x2f021a,0x2f0219,0x2f0319,0x2e0318,0x2f0318,0x2f0317,0x2f0416,0x2f0415,0x2f0414,0x300413,0x300412,0x300411,0x310511,0x310510,0x33050d,0x33050c,0x34060b,0x360609,0x3c0702,0xe000a1540c16,0xf300a9560c19,0xfd00ad570d1a,0x10200ad570d1b,0x10e00b1580d1d,0x11200b1580e1d,0x11700b1580e1e,0x11a00ad570e1f,0x11b00a5550f1f,0x11b009d53101f,0x119009952101f,0x112009951101e,0x11300a150111e,0x10900a04e111d,0x10800a04d111d,0xff009f4c111c,0xfa00a54b121b,0xf100a34a121a,0xe600a0481219,0xde009e471218,0xd5009b461217,0xd7009f461317,0xce009c451316,0xc70099451315,0xc40097441315,0xbd0094441314,0xba0092431314,0xb3008f431313,0xa90089421312,0xa20085421311,0x9f0082411311,0x990081411410,0x8e007940140f,0x86007340140e,0x7e006e40140d,0x7100633f140c,0x68005c3f140b,0x6000563f140a,0x6100573f150a,0x5f0059431407]
  | 37 => #[0x720069441409,0x7e007345150a,0x85007845150b,0x90008046150c,0x9a008847150d,0xa0008c47150e,0xaa009348150f,0xb40099491510,0xbf00a14a1611,0xc800a74b1612,0xd100ac4c1613,0xda00b04d1614,0xe300b44e1615,0xe500b64f1615,0xec00b74f1616,0xf400bb501617,0x10100c3521718,0x10900c5531719,0x11400c855171a,0x11c00c956171b,0x12500ca57171c,0x12d00cb58171d,0x13100d159181d,0x13b00d25b181e,0x12000d9581a1a,0xff00d0541b16,0xcf00b54e1b11,0xbd00a94c1b0f,0xb300a24b1b0e,0xa00093491c0c,0x8b0082471c0a,0x6d0069451c07,0x540051431c05,0x3c1d05,0x32002c3a1d09,0x42003b3a1d0a,0x47003f391d0b,0x55004b391d0c,0x610056391d0d,0x720063381d0f,0x7d006c381d10,0x880075381d11,0x92007c381d12,0xa00088391d13,0xa9008f391d14,0xb30095391d15,0xbc009b391d16,0xc800a43a1d17,0xd100aa3a1d18,0xd400ad3b1d18,0xdd00b23b1d19,0xe000b43c1d19,0xe800b93c1d1a,0xea00bc3c1e1a,0xf600c33d1e1b,0x10100c93e1e1c,0x10c00cf3f1e1d,0x10f00d1401e1d,0x11b00d7421e1e,0x11d00d9431e1e,0x13200e44a1e1f,0x13400e54b1e1f,0x12e00e44c1e1e,0x13000e54d1e1e]
  | 38 => #[0x12800e34d1e1d,0x12a00e44e1e1d,0x12200e14e1e1c,0x11d00e04f1e1b,0x11500dd4f1e1a,0x10e00da4f1e19,0x10700d74f1e18,0xff00d44f1e17,0xf800d04f1e16,0xf100cd4f1e15,0xe800c74e1e14,0xe100c34e1e13,0xd900bf4e1e12,0xd000b84d1e11,0xbf00ad4c1e0f,0xaf00a14b1e0d,0x970072261c1a,0x9f0077251c1b,0x9c0073251b1b,0xa8007c251b1c,0xb30083251b1d,0xbe008b251b1e,0xc2008e261b1e,0xd00097271b1f,0xda009e2b1a1f,0xd7009e2d1a1e,0xda00a02e1a1e,0xd7009c2e191e,0xd4009c30191d,0xd2009c32191c,0xcc009a33191b,0xc6009834191a,0xca009a35191a,0xc40098361919,0xbc0093371818,0xb70090381817,0xbb0093391817,0xb2008e391816,0xad008c3a1815,0xa8008a3b1814,0xa400883c1813,0x9b00823c1812,0x95007e3d1711,0x91007c3e1710,0x8900763e170f,0x8500753f170e,0x7d006e3f170d,0x7500683f170c,0x69006040170a,0x610059401709,0x580052401708,0x3b1507,0x2000193a1409,0x25001d39140a,0x30002537140c,0x41003437140d,0x46003736140e,0x4c003b35140f,0x4f003c341310,0x55003f331311,0x5a0043321312,0x53003c311312,0x600047311313,0x66004a301314]
  | 39 => #[0x6000442f1314,0x6600482e1315,0x6900482d1216,0x6f004c2c1217,0x76004f2b1218,0x76004e291219,0x7d005228121a,0x73004827111a,0x7a004c26111b,0x81004f25111c,0x82004f23111d,0x89005222111e,0x2a0b15,0x2c0b13,0x2e0b11,0x2f0a11,0x310a0f,0x320a0e,0x340a0c,0x350a0b,0x370909,0x380908,0x3a0906,0xd000c400701,0x41003a420705,0x4d003e430606,0x52003f430607,0x66004844060a,0x6b004844060b,0x71005045050c,0x75005045050d,0x7a005045050e,0x7e005045050f,0x820050450510,0x870050450511,0x810050450411,0x850050450412,0x850048440413,0x890048440414,0x8d0048440415,0x900048440416,0x87003e430317,0x8a003e430318,0x870033420318,0x8a0033420319,0x770024410219,0x79002441021a,0x77001640021a,0x79001640021b,0x7600163f021b,0x7800163f021c,0x7500163e021c,0x7700163e021d,0x57000b3d011d,0x54000a3c011d,0x4e000a3a011e,0x32001f,0x31001f,0x30001e,0x2f001e,0x2f001d,0x2e001d,0x2e001c,0x2d001b]
  | 40 => #[0x2d001a,0x2d0019,0x2d0018,0x2d0017,0x2e0017,0x2e0016,0x2e0115,0x2e0114,0x2f0113,0x2f0112,0x300211,0x31020f,0x32020e,0x32020d,0x370307,0x390405,0x8a00784b070b,0xc50099520814,0xcc009d530815,0xda00a1540917,0xe100a5550918,0xeb00a9560a19,0xef00a9560a1a,0xfa00ad570a1c,0xfe00ad570a1d,0x10300ad570b1d,0x10700ad570b1e,0x10600a9560b1e,0x10a00a9560b1f,0x10c00a1540c1f,0x10b0095510d1f,0x1040090500d1e,0x106008c4f0e1e,0x10400894e0e1e,0xfb00894c0e1d,0xf300894b0e1c,0xf700914b0f1c,0xf500904a0f1c,0xef00904a0f1b,0xec0090490f1b,0xe4008f480f1a,0xdc008d470f19,0xd9008d460f19,0xd60092461018,0xd40091451018,0xcd008f451017,0xca008e441017,0xc4008c441016,0xbb0089431015,0xb10084421014,0xac0086421113,0xa20080411112,0x980079401111,0x910075401110,0x84006d3f110f,0x7d00683f110e,0x7500633f110d,0x6d005d3f110c,0x5f00533e120b,0x56004c3e120a,0x4d00443e1209,0x42003b3e1208,0x3700323e1207,0x2b00263e1206]
  | 41 => #[0x1c00193e1305,0x3e1304,0x3e1303,0x440041411705,0x61005b431707,0x74006c441709,0x80007645170a,0x87007b45170b,0x92008346170c,0x9c008b47170d,0xa4009147180e,0xae009948180f,0xb800a0491810,0xc100a64a1811,0xcb00ac4b1812,0xd400b14c1813,0xdd00b64d1814,0xe600bb4e1815,0xea00c04f1915,0xf100c24f1916,0xfa00c6501917,0x10500cb521918,0x10d00ce531919,0x11800d255191a,0x12300d8561a1b,0x12b00da571a1c,0x13600dc591a1d,0x14800ea5d1c1e,0x14600e95c1c1e,0x12300e1581c1a,0x11300de561d18,0x10a00da551d17,0x10100d6541d16,0xd200b94e1d11,0xbf00ac4c1d0f,0xb500a44b1d0e,0x550052431e05,0x3c1e05,0x33002d3a1e09,0x43003c3a1e0a,0x490040391e0b,0x56004c391e0c,0x58004e391f0c,0x640059391f0d,0x69005d381f0e,0x750067381f0f,0x800070381f10,0x8b0078381f11,0x950080381f12,0xa3008c391f13,0xac0093391f14,0xb6009a391f15,0xbf00a0391f16,0xcc00a93a1f17,0xd500af3a1f18,0xd800b23b1f18,0xe100b73b1f19,0xe400ba3c1f19,0xec00bf3c1f1a,0xf800c63d1f1b,0x10300cc3e1f1c,0x10e00d23f1f1d,0x11100d4401f1d,0x11d00db421f1e]
  | 42 => #[0x11f00dc431f1e,0x13400e84a1f1f,0x13600e94b1f1f,0x12e00e64b1f1e,0x13000e84c1f1e,0x13200e94d1f1e,0x12a00e64d1f1d,0x12c00e74e1f1d,0x12400e54e1f1c,0x11f00e34f1f1b,0x11700e04f1f1a,0x11000dd4f1f19,0x10800da4f1f18,0x10100d64f1f17,0xf900d34f1f16,0xf200cf4f1f15,0xe900c94e1f14,0xe200c54e1f13,0xdb00c14e1f12,0xd800bf4d1f12,0xd100ba4d1f11,0x94008b491e0a,0x890082481e09,0x370036421e02,0x3c1e02,0x3b1e03,0x3a1e04,0x70001301d0e,0x320025301d0f,0x2200172f1d0f,0x3100242e1d10,0x4800372e1d11,0x3e002e2d1d11,0x4900372c1d12,0x53003f2b1d13,0x63004d2b1d14,0x5c00472a1d14,0x66004e291d15,0xab007f251c1c,0xb60087251c1d,0xd4009a281b1f,0xd4009d2f1a1d,0x600058401609,0x570051401608,0x3b1407,0x44003436130e,0x49003835130f,0x5c00402f1214,0x6200442e1215,0x720049291119,0x79004d28111a,0x7d004923101d,0x370015240c1a,0x1f0008270b18,0x270b17,0xa0001280b17,0x2c0a13,0x2c0a12,0x2d0a12,0x31090f,0x32090e,0x32090d,0x33090c,0x34090c]
  | 43 => #[0x35090b,0x380808,0x380807,0x390806,0x3a0806,0x3a0805,0x3e0701,0x3b0035420604,0x400037420605,0x5f0048440509,0x63004844050a,0x68004844050b,0x71005045040d,0x75005045040e,0x79005045040f,0x7d0050450410,0x7d0048440313,0x800048440314,0x840048440315,0x870048440316,0x7a003e430218,0x780033420218,0x7a0033420219,0x5d000b40011b,0x5a000b3f011b,0x5c000b3f011c,0x59000b3e011c,0x3c001d,0x3a001e,0x30011e,0x2f011e,0x2f011d,0x2e021d,0x2e021c,0x2d021b,0x2d021a,0x2d031a,0x2d0319,0x2d0318,0x2d0317,0x2e0317,0x2e0416,0x2e0415,0x2e0414,0x2f0413,0x2f0412,0x300511,0x31050f,0x32050e,0x32050d,0x370607,0x390705,0x4d0048440904,0x8f00784b0a0b,0xcf0099520b14,0xd6009d530b15,0xe500a1540c17,0xec00a5550c18,0xf600a9560d19,0xfb00a9560d1a,0x10700ad570d1c,0x10c00ad570d1d,0x11000ad570e1d,0x11500ad570e1e]
  | 44 => #[0x11900a9560e1f,0x11900a1540f1f,0x117009d530f1f,0x118009951101f,0x110009950101e,0x10e00994f101e,0x11000a14e111e,0x10600a04c111d,0xfd009f4b111c,0xfb009e4a111c,0xf800a44a121b,0xf600a349121b,0xed00a248121a,0xe4009f471219,0xe2009e461219,0xdb009d461218,0xd9009b451218,0xd4009e451317,0xd2009c441317,0xcb009a441316,0xc10095431315,0xb80090421314,0xb0008d421313,0xa60086411312,0xa10085411411,0x9d0082401411,0x96007d401410,0x8900743f140f,0x81006f3f140e,0x7900693f140d,0x6200563e140b,0x59004f3e140a,0x5a00503e150a,0x5000483e1509,0x46003f3e1508,0x3a00353e1507,0x3e1603,0x401700,0x100010401701,0x1d001c401702,0x280027401703,0x330032411703,0x3c003a411704,0x7c007344180a,0x80007745180a,0x88007c45180b,0x92008546180c,0x9d008d47180d,0xcc00ae4b1912,0xd500b44c1913,0xdf00b94d1914,0xe800be4e1915,0x10d00d1521a19,0x10f00d2531a19,0x11800d5541a1a,0x11a00d6551a1a,0x12100d7551a1b,0x14100e35a1b1e,0x14f00ea5d1c1f,0x12e00e8591d1b,0x12700e6591d1a,0x12500e5581d1a,0x11e00e3581d19,0x11c00e2571d19]
  | 45 => #[0x1e001a3a1f08,0x34002f3a1f09,0x44003d3a1f0a,0x3a0033391f0a,0x4a0042391f0b,0xd4009a2d191e,0xc9009633181b,0xc4009434181a,0xc7009735181a,0xc20095361819,0xab00893a1715,0xa700873b1714,0xa200853c1713,0x9a00803c1712,0x7c006d3f160d,0x7300663f160c,0x68005f40160a,0x22001a39130a,0x2d002237130c,0x3f003137130d,0x51003c331211,0x57003f321212,0x4f0038311212,0x5d0043311213,0x630046301214,0x6500432d1116,0x6b00472c1117,0x71004a2b1118,0x6e004327101a,0x74004626101b,0x7b004a25101c,0x770043230f1d,0x2a0a15,0x2f0911,0x34080c,0x35080b,0x370809,0xc000c400601,0x3f0034420505,0x50003e430507,0x60004844040a,0x65004844040b,0x73005045030f,0x770050450310,0x7a0050450311,0x7d0050450312,0x740048440214,0x770048440215,0x790048440216,0x78003e430217,0x5e0033420118,0x5f0033420119,0x5d0024410119,0x5e002441011a,0x5c000b40011a,0x3f001c,0x3e001c,0x3d001d,0x30000434011f,0x27000333011f,0x1b000132011f,0x31011f,0x33000730021e,0x2800042f021e]
  | 46 => #[0x1900022f021d,0x2a00062e031c,0x2d031b,0x2d0419,0x2d0418,0x2d0417,0x2e0417,0x2e0514,0x2f0513,0x2f0512,0x310610,0x31060f,0x32060e,0x32060d,0x33060c,0x35070a,0x360709,0x390805,0x3c0802,0x3f0900,0x400900,0x240024410901,0x330033420902,0x380036420903,0x41003e430903,0x620059460a06,0x6c005f470a07,0x750066480a08,0x7a0066480a09,0x83006c490a0a,0x8700724a0a0a,0xa100824d0b0d,0xa500824d0b0e,0xad00874e0b0f,0xb5008c4f0b10,0xc60095510c12,0xcd0099520c13,0xd20099520c14,0xd4009d530c14,0xd9009d530c15,0xe800a1540d17,0xea00a5550d17,0xef00a5550d18,0x10600ad570e1b,0x10b00ad570e1c,0x11900ad570f1e,0x11700a9560f1e,0x11b00a151111f,0x11200a14f111e,0x10b00a74d121d,0x10900a74c121d,0x10000a64b121c,0xfe00a54a121c,0xf000a748131a,0xe700a4471319,0xe400a3461319,0xde00a1461318,0xdb00a0451318,0xc40099431415,0xbc0096431414,0xba0093421414,0xb20090421413,0xa80089411412,0x8300713f150e]
  | 47 => #[0x7b006b3f150d,0x7200653f150c,0x6300583e150b,0x1f001c3e1605,0x3e1604]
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
  k < 3013 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3008 : ∀ i : Fin 5, validPacked (3008+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3013) : validPacked i := by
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

def localPhase0 : Phase := ⟨0,16,168,24⟩
def refs0 : Array ℕ := #[0xd000c000c000b000a00090008000700060005000400040003000200010000,0x1a001900180017001600150015001400140013001200110010000f000e000e,0x280027002600260025002500240023002200210020001f001e001d001c001b,0x320032003100300030002f002f002f002e002e002d002d002c002b002a0029,0x36003600360035003400340034003400330033003300330033003300320032,0x3f003e003e003d003d003c003b003b003a003a003900380037003700370036,0x4a004a00490048004700470046004500450044004300420041004100400040,0x59005800570056005500540053005200510050004f004e004d004c004c004b,0x6700660066006500640063006200610060005f005e005d005c005b005a0059,0x71007100700070006f006e006e006d006d006c006b006b006a006900680068,0x7c007b007b007a007900790078007700760075007500740074007300730072,0x8500840084008300830082008200810080007f007f007e007e007d007d007d,0x8d008c008c008b008b008a008a008a00890089008800870087008700860085,0x9700960096009500950094009300930092009200910090008f008f008e008d,0xa200a100a0009f009e009e009d009c009c009b009b009a0099009900980098,0xb100b000af00ae00ad00ac00ab00aa00a900a800a700a600a500a400a400a3,0xbe00bd00bc00bb00ba00b900b8006200b700b600b5005e00b400b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0xd800d700d700d600d500d400d300d300d200d200d100d000cf00ce00cd00cc,0xde00de00dd00dc00dc00dc00db00db00da00da00da00da00da00d900d900d9,0xe600e500e400e300e200e200e100e100e000e000e000df00df00df00de00de,0xf200f100f000ef00ee00ed00ed00ec00eb00eb00ea00e900e800e700e700e6,0x10000ff00fe00fd00fc00fc00fb00fa00f900f800f800f700f600f500f400f3,0x10c010c010b010a010901090108010701060106010501040103010201020101,0x11801170117011601150114011301130112011101100110010f010e010d010c,0x124012401230122012101200120011f011e011d011c011c011b011a01190119,0x132013101300130012f012e012d012c012b012a012901280127012601260125,0x13b013b013a0139013901390138013801370137013601360135013401330133,0x14101400140013f013e013e013e013e013d013d013c013c013c013c013b013b,0x14d014c014b014a014901480147014701460146014501450144014301430142,0x15a015a01590158015701560155015401530152015201510150014f014e014e,0x16a0169016801670166016501640163016201610160015f015e015d015c015b,0x179017801770176017501740173017201710170016f016f016e016d016c016b,0x186018601850185018401830183018201810180017f017e017d017c017b017a,0x192019101900190018f018e018d018d018c018b018b018a0189018801880187,0x19c019b019b019a019a01990198019801970196019601950195019401940193,0x1a501a501a401a301a301a201a201a101a0019f019f019e019e019d019d019c,0x1af01ae01ae01ad01ad01ac01ac01ac01ab01aa01a901a901a801a701a701a6,0x1bc01bb01ba01b901b801b801b701b601b501b401b401b301b201b101b001b0,0x1cc01cb01ca01c901c801c701c601c501c401c301c201c101c001bf01be01bd,0x1da01d901d901d801d701d601d5017301d401d301d201d101d001cf01ce01cd,0x1e801e701e601e601e501e401e301e201e101e001df01df01de01dd01dc01db,0x1f401f301f301f301f201f201f101f001ef01ee01ed01ec01eb01ea01ea01e9,0x1fa01fa01f901f901f901f901f901f801f601f701f601f701f601f501f501f5,0x20302030203020202010201020001ff01fe01fd01fd01fd01fc01fc01fb01fb,0x210020f020f020e020d020c020b020b020a020a020902080207020602050204,0x21e021d021c021b021a02190218021702170216021602150214021302120211,0x22a022902280227022602250224022402230222022102200220021f]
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

def localPhase1 : Phase := ⟨16,16,168,24⟩
def refs1 : Array ℕ := #[0x22e022d000c022c022b00090008000800060005000400040003000200010000,0x2380238023700180236023502350234023402330232001202310230022f000e,0x240023f00270027023e023e023d023d023c00220022023b023b023a001d0239,0x33003300320243024300300030003002420242002e002e002d024102410240,0x36003600360246024502450245024502440244024402440244003300330033,0x3f003e003e003d003d003c003b003b003a003a003800380037003702470036,0x24a004a00490048024900470046024800450044004400420041004100400040,0x5900580057005600550054024c005200510051004f004e004d024b004c004b,0x67006602500065024f006300610061024e005f005e005d005c024d005a0059,0x25a025a02590259025802570257025602560255025402540253025200680251,0x265026402630263026202610260025f025e025e025e025d025d025c025c025b,0x87008700860085008500840084008302680267026700800080026602660266,0x26d026d026d026c026c026b026b008b026a0269026902690089008900880087,0x277027602760275027502740274027402730272027102710270026f026f026e,0xa20280027f009f027e027e009d027d027d027c027c027b027a027a02790278,0xb100b000af00ae00ad00ac00ab00aa00a800a8028400a6028300a402820281,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0xd800d700d600d600d500d400d300d300d200d200d100d000cf00ce00cd00cc,0xdf00df00de02870287028700dc00dc0286028602860286028600d800d800d8,0x28d00e600e6028c028b028a028a00e2028902880288028800e000e000e000df,0x29702960296029500ef0294029300ed029202910290028f028e028e00e8028d,0x2a2010002a102a0029f029f029e029d00fa029c029b029a029900f6029800f4,0x10c02a902a8010a010901090108010702a702a702a6010402a502a4010202a3,0x11802ae011702ad02ac011402ab01130112011102aa0110010f010e010d010c,0x2b902b802b702b702b602b502b502b402b402b302b202b202b102b002af02af,0x13402c10131013102c002c002bf02be02bd012b012a02bc012802bb02bb02ba,0x13c013c013b02c602c602c60139013902c502c402c4013702c302c202c20134,0x14101400140013f013e013e013e013e013d013d02c702c702c702c7013c013c,0x14d014c014b014a014901480147014701460146014501450144014301430142,0x2c8015a01590158015701560155015401530152015201510150014f014e014e,0x16a0169016801670166016502cb016301620161016002ca015e015d015c02c9,0x2cf0177017702ce0175017402cd017202cc0170016f016f016e016d016c016b,0x2d902d902d802d802d702d602d602d502d402d3017e017e02d202d102d0017a,0x2e302e202e202e202e102e102e002e002df02de02dd02dc02dc02db02db02da,0x19e019d019d019c019c019b019b019a02e702e602e60197019702e502e502e4,0x2ec02ec01a602eb02eb02ea02ea01a302e902e802e801a001a0019f019f019e,0x2f402f302f302f202f202f102f102f002ef02ef02ee02ee02ed02ed02ed02ec,0x1bb01bb02fd01b902fc02fc02fb02fa02f902f802f802f702f602f602f502f5,0x1cc01cb01ca01c901c801c701c601c502ff01c301c201c101c001be01be02fe,0x1da030001d901d801d701d601d5017301d401d301d201d101d001cf01ce01cd,0x30201e701e601e601e501e401e301e201e101e0030101df01de01dd01dc01db,0x1f403040304030401f201f201f001f001ef01ed01ed01ec01eb01ea030301e9,0x3060306030601fa01fa01fa01fa030501f601f601f601f601f601f501f501f5,0x30a02040204030903090202020203080307030701fe01fe01fd01fd01fd01fc,0x3130312031103100310030f030f020c030e030e030d030d030c030c030b030a,0x31e031d031c031b031a021a0319031803180317031703160315031503140314,0x22a022902280228032403230322022402230222032103200220031f]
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

def localPhase2 : Phase := ⟨32,16,168,24⟩
def refs2 : Array ℕ := #[0x328022d022d022c022b03270008000803260325000400040003000200010000,0x3320332033103310330032f032f032e032e032d032c0232032b032a0329022f,0x33b033a033a023f033903380337033703360336023c03350335033403340333,0x24400330033033e033e024302430243033d033d024202420242033c033c033b,0x36033f033f0246024502450245024502440244024402440244024402440244,0x3f0341003e0340003d003c003b003b003a003a003800380037024702470036,0x24a004a00490345024900470344024800450343004400420342004100400040,0x5900580057005600550054024c005200510051004f004e0347024b004c0346,0x34a025002500349024f034800610061024e005f005e005d005c024d005a0059,0x353035303520352035103500350034f034f034e0254034d034c034b02510251,0x35d035c035b035b035a035a0359035803570357035703560356035503550354,0x8900890088008700870087008600850360035f035f02680268035e035e035d,0x3650365026e0364036403630363026c0362036203610361026a026902690269,0x36d036c036c036b036b036a036a036a03690369036803670366036603660365,0x377028003760375027e03740373027d0372037103710370036f036f036e036e,0xb100b000af037800ad00ac00ab00aa00a800a8028400a6028300a402820281,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0x37b00d600d600d6037a037900d300d300d200d200d100d000cf00ce00cd00cc,0xe000e000e0037d037d037d02870287037c037c037c037c037c037b037b037b,0x3810381028d0380037f037f028b028b037e037e028902890289028802880288,0x38a038903890388038803870387029403860386038503850384038303830382,0x39402a203930392039103910390038f029d038e029c038d038c038c038b038b,0x10c02a902a8039a039903990398010702a702a702a60397039602a402a40395,0x39e02ae02ae039d02ac039c02ab02ab039b011102aa02aa010f010e010d010c,0x3a802b903a703a703a603a503a503a403a403a303a203a203a103a0039f039f,0x2c203b203b202c103b103b003af03ae03ad02bd02bd03ac02bc03ab03aa03a9,0x2c702c7013c03b603b603b602c602c603b502c502c502c403b403b303b302c2,0x14101400140013f013e013e013e013e013d013d02c702c702c702c702c702c7,0x14d014c014b014a014901480147014701460146014501450144014301430142,0x2c8015a03b803b7015701560155015401530152015201510150014f014e014e,0x16a016903ba01670166016502cb01630162016103b902ca015e015d015d02c9,0x2cf03bd03bd02ce017503bc02cd03bb02cc0170016f016f016e016d016c016b,0x3c803c803c703c703c603c503c503c403c303c203c103c102d203c003bf03be,0x3d303d203d203d103d003d003cf03cf03ce03cd03cd03cc03cb03ca03ca03c9,0x1a0019f019f019e019e019d019d019c03d703d603d602e702e703d503d503d4,0x3dd03dd03dc03db03db03da03da02eb03d903d803d802e902e902e802e801a0,0x3e403e303e303e203e203e103e103e103e003e003df03df03de03de03de03dd,0x3ed03ed02fd03ec02fc03eb03ea02fa03e903e803e803e703e603e603e503e5,0x1cc01cb01ca01c901c801c703f101c502ff03f001c203ef01c001be03ee02fe,0x1da030001d901d803f301d601d5017303f201d301d201d101d001cf01ce01cd,0x30201e701e601e601e501e401e301e201e101e0030101df01de03f401dc01db,0x3f80304030403f703f603f601f001f003f501ed01ed01eb01eb01ea030301e9,0x3fc03fc03fc030603060306030603fb03fa03fa03fa03fa03fa03f903f903f9,0x4010401030a040003ff03ff030903fe03fd03fd03fd0307030701fe01fe01fe,0x40f040e0312040d040c040b040a040a04090408040704060405040404030402,0x41a031d041904180417031a0416041504150414041304120411041104100410,0x22a0229022802280324032303220322041e041d041c03200320041b]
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

def localPhase3 : Phase := ⟨0,16,192,12⟩
def refs3 : Array ℕ := #[0x4260425042504240423042204210420041f039803990399039a02a802a9010c,0x433043204310430042f042e042e042d042d042c042b042a0429042804270427,0x4410440043f043f043e043e043d043c043b043a043904380437043604350434,0x44a044a04490448044804470447044704460446044504450444044304420442,0x44d044d044d044c044c044c044c044c044b044b044b044b044b044b044a044a,0x4560455045504540454045304520452045104510450044f044e044e044e044d,0x462046204610460045f045f045e045d045d045c045b045a0459045904580457,0x46e046d046c046b046a0469046800aa00a80467028404660465046404640463,0x47b047a047a04790478047704760475047404730472047204710470046f046e,0x485048504840484048304820482048104810480047f047f047e047d047c047c,0x49104900490048f048e048e048d0078048c048b048a04890488048704870486,0x49a049904990498049804970497049604950494049404930493049204920492,0x8d008c04a0008b008b049f049f049f049e049e049d049c049c049c049b049a,0x9700960096009500950094009300930092009200910090008f008f008e04a1,0xa100a100a0009f009e009e009d009c009c009b009b009a0099009900980098,0xb100b000af00ae00ad046904aa04a904a804a704a604a504a404a304a304a2,0xbe00bd00bc00bb00ba00b900b8006200b700b600b5005e00b400b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0xd800d700d700d600d500d504ac04ac04ab00d200d100d000cf00ce00cd00cc,0xde00de00dd00dd00dd00dd04ae04ae04ad00da00da00da00da00d900d900d9,0xe600e500e400e304b104b104b004b004af04af00e000df00df00df00de00de,0xf200f100f000ef00ee04b604b604b504b404b404b304b200e800e700e700e6,0x4bf04be04bd04bc00fc00fc00fb00fa00f904bb04bb04ba04b904b804b700f3,0x10d010d010e010f0110011004c504c401130113010504c304c204c104c104c0,0x4d004cf04cf04ce04cd04cc04cb04cb04ca04c904c804c804c704c6010d010d,0x4dc04dc04db04da04d904d804d804d704d604d504d404d404d304d204d104d1,0x4ea04e904e804e804e704e604e504e404e304e204e104e004df04de04de04dd,0x4f104f104f004f004f0013a04ef04ef04ee04ee04ed04ed04ed04ec04eb04eb,0x4f704f704f704f604f504f504f504f504f404f404f304f304f204f204f104f1,0x504050305020501050004ff04fe04fe04fd04fd04fc04fb04fa04f904f904f8,0x51105110510050f050e050d050c050b050a0509050905080507050605050505,0x5210520051f051e051d051c051b051a05190518051705160515051405130512,0x52f052e052d052c052b052a052905280527052601d105250524052305220521,0x53b053b053a053a053905380538053705370536053505340533053205310530,0x5460545054405440543054205410541054005400540053f053e053d053d053c,0x19c019b019b019a019a019901980198054a0549054905480548054705470546,0x54f054f054e054d054d054c054c054b01a0019f019f019e019e019d019d019c,0x55a055905590558055805570557055605550554055305530552055105510550,0x56705660565056405630563056205610560055f055f055e055d055c055b055b,0x16b05720571051e051d051c0570051a056f056e056d056c056b056a05690568,0x580057f057f057e057d057c057b057a0579057805770576057505740573016a,0x58e058d058c058c058b058a0589058805870586058505850584058305820581,0x59a05990599059905980598059705960595059405930592059105900590058f,0x5a005a0059f059f059f059f059f059e059c059d059c059d059c059b059b059b,0x5a805a805a805a705a605a505a405a405a305a205a205a205a105a105a005a0,0x5b505b405b305b205b105b005af05af05ae05ae05ad05ac05ab05aa05aa05a9,0x5c205c205c105c005bf05be05bd05bc05bc05bb05bb05ba05b905b805b705b6,0x10c010c010e010f011005cc05cb05ca05c905c905c805c705c605c505c405c3]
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

def localPhase4 : Phase := ⟨16,16,192,12⟩
def refs4 : Array ℕ := #[0x5d005cf042505ce05cd042204210421041f039803990399039a02a802a9010c,0x5da05da05d9043105d805d705d705d605d605d505d4042b05d305d205d10427,0x44305e205e105e105e005e005df05df05de043b043b05dd05dd05dc043605db,0x44b044b044a05e505e504480448044805e405e404460446044505e305e30443,0x44d044d044d05e705e705e705e705e705e605e605e605e605e6044b044b044b,0x456045504550454045404530452045204510451044f044f044e044e05e8044d,0x5eb04620461046005ea045f045e05e9045d045c045c045a0459045904580457,0x46e046d046c046b046a046904aa00aa00a800a8028404660465028204640463,0x47b047a05ef047905ee04770475047505ed047304720472047105ec046f046e,0x5f905f905f805f805f705f605f605f505f505f405f305f305f205f1047c05f0,0x605060406030603060206010600026005fe05ff05fe05fd05fc05fb05fb05fa,0x49c049c049b049a049a04990499049806080607060704950495060606060606,0x26d026d060d026c026c060c060c060b060a060906090609049e049e049d049c,0x277027602760275027502740274027402730272027102710270026f026f060e,0xa10280027f009f027e027e009d027d027d027c027c027b027a027a02790278,0xb100b000af00ae00ad046904aa04a904a704a7061204a5061104a30610060f,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0xd800d700d600d600d500d504ac04ac04ab00d200d100d000cf00ce00cd00cc,0xdf00df00de00de00de00de00dd00dd0613028602860286028600d800d800d8,0x28d00e600e6028c028c00e300e304b1061506140288028800e000e000e000df,0x29702960296029500ef061b061a04b60619061806170616028e028e00e8028d,0x62304bf06220621029f029f029e029d00fa0620061f061e061d04b9061c00f4,0x10d06290628010f0110011004c504c40627062702a604c30626062504c10624,0x4d0062e04cf062d062c04cc062b04cb04ca04c9062a04c804c704c6010d010d,0x6390638063706370636063506350634063406330632063206310630062f062f,0x641064004e904e9063f063f063e012d063d04e304e2063c04e0063b063b063a,0x4f204f204f104f104f1013b013a013a06450644064404ee04ee064306420641,0x4f704f704f704f604f504f504f504f504f404f404f404f4013d013d04f204f2,0x504050305020501050004ff04fe04fe04fd04fd04fc04fb04fa04f904f904f8,0x64605110510050f050e050d050c050b050a0509050905080507050605050505,0x5210520051f051e051d051c0570051a05190518051706480515051405130647,0x64b052d052d064a052b052a052805280649052601d105250524052305220521,0x65406540653065306520651065106500650064f064e0534064d064c05300530,0x65e065d065d065d065c065c065b065b065a065a065906580657065606560655,0x19e019d019d019c019c019b019b019a066106600660054a054a065f065f065e,0x665066506640663066306620662054d02e902e802e801a001a0019f019f019e,0x66e066d066d066c066c066b066b066a06690669066806680667066706670666,0x6780566067705640676067606750674067306720672067106700670066f066f,0x16b05720571051e051d051c0570051a0519056e056d056c056b056905690679,0x580067a057f057e057d057c057b057a0579057805770576057505740573016a,0x67c058d058c058c058b058a0589058805870586067b05850584058305820581,0x59a067e067e067e0598059805960596059505930593059205910590067d058f,0x6800680068005a005a005a005a0067f059c059c059c059c059c059b059b059b,0x68505a905a9068406840683068305a50682068205a305a305a205a206810680,0x68d068c068b068a068a0689068905b006880688068706870686068605ab0685,0x697069706960695069405bf069306920692069106910690068f068f068e068e,0x10c010c010e010f0110011004c504c4062705c905c805c7069a069905c40698]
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

def localPhase5 : Phase := ⟨32,16,192,12⟩
def refs5 : Array ℕ := #[0x69e05cf05cf05ce05cd069d04210421069c069b03990399039a02a802a9010c,0x6a806a806a706a706a606a506a506a406a406a306a205d406a106a0069f05d1,0x5e306b206b106b006af06ae06ad06ad06ac06ac05de06ab06ab06aa06aa06a9,0x5e6044b044b06b506b505e505e505e506b406b405e405e405e406b306b305e3,0x44d06b606b605e705e705e705e705e705e605e605e605e605e605e605e605e6,0x45606b8045506b7045404530452045204510451044f044f044e05e805e8044d,0x5eb0462046106bc05ea045f06bb05e9045d06ba045c045a06b9045904580457,0x46e046d046c046b046a046904aa00aa00a800a80284046602830282046406bd,0x6c005ef05ef06bf05ee06be0475047505ed047304720472047105ec046f046e,0x6c906c906c806c806c706c606c606c506c506c405f306c306c206c105f005f0,0x6d506d406d306d306d206d206d106d006ce06cf06ce06cd06cc06cb06cb06ca,0x49e049e049d049c049c049c049b049a06d806d706d70608060806d606d606d5,0x3650365060e0364036406dc06dc06db06da06da06d906d9060a060906090609,0x36d036c036c036b036b036a036a036a036903690368036703660366036606dd,0x280028003760375027e03740373027d0372037103710370036f036f036e036e,0xb100b000af037800ad046904aa04a904a704a7061204a5061104a30610060f,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0x37b00d600d600d6037a037a04ac04ac04ab00d200d100d000cf00ce00cd00cc,0xe000e000e000df00df00df00de00de06de037c037c037c037c037b037b037b,0x3810381028d038006e006e0028c028c06df06df028902890289028802880288,0x38a038903890388038806e306e3061b06e206e206e106e10384038303830382,0x6ea062306e906e8039103910390038f029d06e7062006e606e506e506e4038b,0x10d0629062806ee05cc05cc05cb04c40627062702a606ed06ec0625062506eb,0x6f2062e062e06f1062c06f0062b062b06ef04c9062a062a04c704c6010d010d,0x6fc063906fb06fb06fa06f906f906f806f806f706f606f606f506f406f306f3,0x64207050705064007040703070203af0701063d063d0700063c06ff06fe06fd,0x13d013d04f204f204f2013c013b013b07080645064506440644070707060642,0x4f704f704f704f604f504f504f504f504f404f404f404f4013d013d013d013d,0x504050305020501050004ff04fe04fe04fd04fd04fc04fb04fa04f904f904f8,0x6460511070a0709050e050d050c050b050a0509050905080507050605050505,0x5210520070c051e051d051c0570051a05190518070b06480515051405140647,0x64b070f070f064a052b070e0528070d0649052601d105250524052305220521,0x71907190718071807170716071607150715071407130712064d071107100710,0x72307220722072107200720071f071f071e071e071e071d071c071b071b071a,0x1a0019f019f019e019e019d019d019c07260725072506610661072407240723,0x72a072a07290728072807270727066303d903d803d802e902e902e802e801a0,0x733073207320731073107300730072f072e072e072d072d072c072c072c072b,0x73d073c0677073b0676073a0739067407380737073707360735073507340734,0x16b05720571051e051d051c051b051a05190740056d073f056b0569073e0679,0x580067a057f057e0742057c057b057a0741057805770576057505740573016a,0x67c058d058c058c058b058a0589058805870586067b05850584074305820581,0x747067e067e07460745074505960596074405930593059105910590067d058f,0x681068106810680068006800680074a07490749074907490749074807480748,0x751075106850750074f074e074d074d074c074c074c0682068205a3074b074b,0x75f075e075d075c075b075a0759075907580757075607550754075307530752,0x76a069707690768076706940766076507650764076307620761076107600760,0x10c010c010e010f0110011004c504c406270627076f076e076d0699076c076b]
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

def localPhase6 : Phase := ⟨48,16,168,24⟩
def refs6 : Array ℕ := #[0x3280774022d0773077203270771000803260325077000040003000200010000,0x77b077b077a077a077907780778077707770776032c032c032b077503290329,0x78507840784033a0783033907820781078007800336077f077e077d077d077c,0x2440244024407880788033e033e033e078707870787033d033d078607860785,0x33f033f033f02460245078a078a078a07890789078907890789078907890244,0x3f0341003e0340003d003c003b003b003a003a003800380037024702470036,0x24a004a078d03450249024903440248024803430044078c03420041078b0040,0x5900580057005600550055024c0052078f0051004f078e0347024b024b0346,0x34a0794079403490793034800610792024e0791005e0790005c024d005a0059,0x79d079d079c079c079b079a079a079907990798034d034d0797079607950795,0x7a807a707a607a607a507a507a407a307a207a107a107a007a0079f079f079e,0x26a026902690269008900890088008707ab07ab07aa0360036007a907a907a9,0x7b107b107b007af07af07ae07ae036407ad07ac07ac03620362036203610361,0x7ba07b907b907b807b807b707b707b707b607b507b407b407b307b307b207b1,0x37707c1037607c00374037407bf0372037207be07be07bd07bc07bc07bb07bb,0xb100b000af037800ad00ac07c200aa00a804670284046602830282028206bd,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0x7c507c407c407c4037a037907c307c300d200d100d100d000cf00ce00cd00cc,0x2890288028807c807c707c707c7037d07c607c607c607c607c607c507c507c5,0x7ce0382038207cd07cc07cb07cb037f07ca07c907c9037e037e037e02890289,0x7dc07db07da07d907d807d707d607d607d507d407d307d207d107d0038407cf,0x394039407e6039207e507e507e407e307e307e207e207e107e007df07de07dd,0x10c02a902a8039a039903990398041f07ea07ea07e90397039607e807e807e7,0x7f007ef07ef039d07ee039c07ed02ab039b07ec02aa02aa07eb010e010d010c,0x7f903a807f807f807f707f607f607f507f507f407f307f307f203a007f1039f,0x3b30801080103b2080003b107ff07fe07fd07fd03ad07fc07fc07fb03ab07fa,0x2c702c702c708050805080503b603b6080403b503b502c50803080208020802,0x14101400140013f013e013e013e013e013d013d02c702c702c702c702c702c7,0x14d014c014b014a014901480147014701460146014501450144014301430142,0x2c802c803b803b7015701570807015401530806015201510150014f014e014e,0x16a016903ba01670166016602cb01630162016203b902ca015e0808015d02c9,0x80d03bd03bd080c080b03bc02cd03bb02cc080a016f0809016e016d016c016b,0x81808180817081608150814081408130812081108100810080f03c003bf080e,0x82408230823082208210820081f081f081e081d081d081c081c081b081a0819,0x2e902e802e801a001a0019f019f019e08280827082703d703d7082608260825,0x82e082d082d082c082b082b082b03db082a0829082903d903d903d803d802e9,0x8370836083608350834083308330833083208320831083108300830082f082e,0x3ed0840083f03ec03eb03eb083e083d083c083b083b083a0839083908380838,0x1cc01cb01ca084301c801c703f101c502ff03f001c203ef084201be03ee0841,0x1da030001d901d803f301d601d5017303f201d301d201d101d001cf01ce01cd,0x30201e701e601e601e501e301e301e201e101e0030101df01de03f401dc01db,0x84803f703f703f703f608470846084603f501ed084501eb01eb030303030844,0x84d084c084c084c03fc03fc03fc084b084a084a084a084a084a084908490849,0x8520402040208510851040004000850084f084e084e084e03fd03fd03070307,0x85b085a085a0859085908580858040b08570857085608560855085508540853,0x86908680867086608650417086408630862086104140860085f085e085d085c,0x22a0229022802280324032303220322041e041d041c086b086b086a]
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

def localPhase7 : Phase := ⟨48,16,192,12⟩
def refs7 : Array ℕ := #[0x69e087005cf086f086e069d086d0421069c069b086c0399039a02a802a9010c,0x87708770876087608750874087408730873087206a206a206a10871069f069f,0x6b30881088006b1087f06af087e087d087c087c06ac087b087a087908790878,0x5e605e605e60884088406b506b506b508830883088306b406b40882088206b3,0x6b606b606b605e705e7088608860886088508850885088508850885088505e6,0x45606b8045506b7045404530452045204510451044f044f044e05e805e8044d,0x5eb0462088906bc05ea05ea06bb05e905e906ba045c088806b9045908870457,0x46e046d046c046b046a046a04aa00aa00a900a8028400a602830282028206bd,0x6c0088e088e06bf088d06be0475088c05ed088b0472088a047105ec046f046e,0x89708970896089608950894089408930893089206c306c308910890088f088f,0x8a308a208a108a108a008a0089f07a4089e089d089c089b089a089908990898,0x60a060906090609049e049e049d049c08a608a608a506d806d808a408a408a4,0x7b107b108ab07af07af08aa08aa08a908a808a708a706da06da06da06d906d9,0x7ba07b907b907b807b807b707b707b707b607b507b407b407b307b307b208ac,0x28007c1037607c00374037407bf0372037207be07be07bd07bc07bc07bb07bb,0xb100b000af037800ad0469046804a904a708af061208ae06110610061008ad,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0x7c507c407c407c4037a037a08b008b004ab00d100d100d000cf00ce00cd00cc,0x28902880288028800e000e000e000df08b107c607c607c607c607c507c507c5,0x7ce0382038207cd07cd0380038006e008b308b207c9037e037e037e02890289,0x7dc07db07da07d907d808b908b808b808b708b608b508b407d107d0038407cf,0x6ea06ea08bf06e807e507e507e407e307e308be08be08bd08bc08bb08ba07dd,0x10d0629062806ee05cc05cc05cb05ca05c905c907e906ed06ec08c108c108c0,0x8c708c608c606f108c506f008c4062b06ef08c3062a062a08c204c6010d010d,0x8d006fc08cf08cf08ce08cd08cd08cc08cc08cb08ca08ca08c906f408c806f3,0x70608d708d7070508d6070408d507ff08d408d4070108d308d308d206ff08d1,0x13d013d013d013d013d02c7013c013c08da070807080645064508d908d808d8,0x4f704f704f704f604f504f504f504f504f404f404f404f4013d013d013d013d,0x504050305020501050004ff04fe04fe04fd04fd04fc04fb04fa04f904f904f8,0x6460646070a0709050e050e08dc050b050a08db050905080507050605050505,0x5210520070c051e051d051d0570051a05190519070b0648051508dd05140647,0x8e2070f070f08e108e0070e0528070d064908df01d108de0524052305220521,0x8ed08ed08ec08eb08ea08e908e908e808e808e708e608e508e40711071008e3,0x8f908f808f808f708f608f508f408f408f308f308f308f208f108f008ef08ee,0x2e902e802e801a001a0019f019f019e08fc08fb08fb0726072608fa08fa08f9,0x90008ff08ff08fe08fd08fd08fd0728082a0829082903d903d903d803d802e9,0x90b090a090a0909090809070907090609050905090409040903090309020901,0x73d09140913073b073a073a091209110910090f090f090e090d090d090c090c,0x16b057205710917051d051c051b051a05190740056d073f09160569073e0915,0x580067a057f057e0742057c057b057a0741057805770576057505740573016a,0x67c058d058c058c058b05890589058805870586067b05850584074305820581,0x91c0746074607460745091b091a091a07440593091905910591067d067d0918,0x920074b074b074b068106810681091f091e091e091e091e091e091d091d091d,0x925075207520924092409230923074e0922092109210921074c074c09200920,0x92e092d092c092b092b092a092a075a09290929092809280927092707540926,0x93b076a093a093909380767093709360935093407640933093209310930092f,0x10c010c010e010f0110011004c504c406270627076f076e076d093e093d093c]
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

def localPhase8 : Phase := ⟨64,16,168,24⟩
def refs8 : Array ℕ := #[0x9420941077409400772093f0771077103260325077000040003000200010000,0x94d094c094b094b094a09490949094809480947094609460945094409430943,0x95509540954078409530783095207820951095107800950077f094f094f094e,0x789078907890788078807880788033e09570957078707870787095609560955,0x33f033f033f0246078a078a078a078a07890789078907890789078907890789,0x9590341034103400340003c003c003b0958003a003900380037024702470036,0x95d024a078d095c095b02490344095a024803430343078c03420342078b0040,0x5900580057005600550055024c0960078f0051095f078e0347095e024b0346,0x964079409630962079303480792079209610791005e0790005c024d005a0059,0x96d096d096c096c096b096a096a096909690968096709670797096609650965,0x978097709770977097609760975097409730972097209710970096f096f096e,0x362036203610361026a026902690269097b097b097a07ab07ab097909790978,0x98009800980097f097e097e07af07af097d097c097c097c07ad07ad07ac0362,0x988098709870986098609850985098509840984098309830982098209820981,0x5eb07c1098f07c0098e098e07bf098d098d07be098c098b098a098a09890989,0xb100b000af037800ad00ac07c200aa00a804670284046604650282046406bd,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b200b1,0xcb00cb00ca00c900c800c700c700c600c500c400c300c200c100c000bf00bf,0x9940993099309930992099107c3099000d100d100d100cf00cf00ce00cd00cc,0x37e037e02890997099707c807c807c809960995099509950995099409940994,0x99c07cf07cf099b099a099907cc07cc09980998099807ca07ca07c907c9037e,0x9a509a409a309a209a209a109a107d709a0099f099e099e099d099d07d1099c,0x9af09af09ae09ad09ac09ac09ab09aa09aa09a909a909a809a707e009a609a6,0x10c02a902a8039a039903990398041f07ea07ea07e909b209b109b009b007e7,0x7f009b507ef09b407ee09b307ed07ed039b07ec02aa02aa07eb010e010d010c,0x9c107f909c009bf09be09bd09bc09bb09bb09ba09b909b909b809b709b607f1,0x80209c909c9080109c8080009c709c609c509c507fd09c409c409c307fb09c2,0x2c702c702c70805080508050805080508040804080403b509cb09ca09ca0802,0x14101400140013f013e013e013e013e013d013d02c702c702c702c702c702c7,0x14d014c014b014a014901480147014701460146014501450144014301430142,0x9d202c803b809d109d00157080709cf09ce0806015209cd0150014f09cc014e,0x16a016903ba01670166016602cb016309d6016203b909d509d40808015d09d3,0x9dc09db09db080c080b09da09d903bb09d8080a016f0809016e09d7016c016b,0x9e709e709e609e609e509e409e409e309e209e109e009e009df09de09dd080e,0x9f409f309f309f209f109f009ef09ee09ed09ec09ec09eb09ea09e909e909e8,0x3d903d803d802e902e902e802e801a0054b09f709f70828082809f609f509f5,0x9fc09fc09fc09fb09fa09fa09fa082c09f909f809f8082a082a0829082903d9,0xa050a040a030a020a020a010a010a010a000a0009ff09ff09fe09fe09fe09fd,0x3ed08400a0d0a0c0a0b0a0b083e0a0a083c0a090a090a080a070a070a060a06,0x1cc01cb01ca084301c801c703f10a0f02ff03f00a0e03ef084203ee03ee0841,0xa10030001d901d803f301d601d5017303f201d301d201d101d001cf01ce01cd,0x3020a1201e60a1101e501e301e301e201e101e001df01df01de03f401dc01db,0xa180a170a170a170847084708460a160a15084508450a140a1403030a130844,0xa1d0a1d084d084d084d084d084c0a1c0a1b0a1b0a1a0a1a0a1a0a190a190a19,0xa22085308530a210a210a200a200a1f0a1e0a1e0a1e084f084f084e084e03fd,0xa2f0a2e0a2d0a2c0a2b0a2a0a290a290a280a280a270a260a250a240a230a22,0x8690a390a380a370a3608650a350a3408630a330a330a320a31085f0a300a30,0x22a02290a420a420a410a400a3f0a3f0a3e0a3d0a3c0a3b0a3b0a3a]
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

def localPhase9 : Phase := ⟨64,16,192,6⟩
def refs9 : Array ℕ := #[0xa470a4608700a45086e0a44086d086d0a43069b086c0399039a02a802a9010c,0xa520a510a500a500a4f0a4e0a4e0a4d0a4d0a4c0a4b0a4b0a4a0a490a480a48,0x8820a590a5908810a58087f0a57087e0a560a56087c0a55087b0a540a540a53,0x8850885088505e605e605e6088406b5003500350883088308830a5a0a5a0882,0x6b606b606b60a5c0a5b0a5b0a5b088608850885088508850885088508850885,0xa600a5f0a5f0a5e0a5e0453045304520a5d04510450044f044e05e805e8044d,0x37705eb08890a630a6205ea06bb0a6105e906ba06ba088806b906b908870458,0x46e046d046c046b046a046a04aa0a6404a804a704a604a5061100a4028206bd,0xa68088e0a670a66088d06be088c088c0a65088b0472088a047105ec046f046e,0xa730a730a720a720a710a700a700a6f0a6f0a6e0a6d0a6d0a6c0a6b0a6a0a69,0xa7d0a7c0a7c0a7c0a7b0a7b0a7a0a7a0a790a780a780a770a760a750a750a74,0x6da06da06d906d9060a0609060906090a800a800a7f08a608a60a7e0a7e0a7d,0xa860a860a860a850a840a840a830a830a820a810a810a8108a808a808a706da,0xa8e0a8d0a8d0a8c0a8c0a8b0a8b0a8b0a8a0a8a0a890a890a880a880a880a87,0x7c107c1098f07c0098e098e07bf0a940a940a930a920a910a900a900a8f0a8f,0x46e046d046c0a97046a0469046804a904a708af061208ae0a9606100a9508ad,0xbe00bd00bc00bb00ba00b900b800b800b70a9a0a9904720a980470046f046e,0xcb0aa50aa40aa30aa20aa10aa10aa00a9f0a9e0a9d0a9c0a9b00c000bf00bf,0xaa70aa60aa60aa60991099107c3099000d100d100d100cf00cf00ce00cd00cc,0xaa80aa809970997099707c807c807c809960995099509950995099409940aa7,0x99c0aa90aa9099a099a099907cc07cc09980998099807ca07ca07c907c9037e,0x9a509a409a309a209a209a109a107d709a0099f099e099e099d099d07d1099c,0x9af09af09ae09ad09ac09ac09ab09aa09aa09a909a909a809a707e009a609a6,0x10d02a902a8039a039903990398041f07ea07ea07e90aab0aaa09b009b007e7,0x7f009b507ef09b407ee0aac08c408c4039b07ec02aa02aa07eb010e010d010d,0xab008d00aaf09bf09be09bd09bc09bb09bb09ba0aae0aae0aad09b709b607f1,0x8d809c909c9080109c8080009c70ab20ab10ab107fd09c409c409c307fb09c2,0x2c702c702c702c702c702c702c702c708040804080403b503b50ab30ab308d8,0x1410141014104f604f504f5013e013e013d013d013d013d013d013d013d02c7,0x14d0ab70ab60ab505000148014701470ab40ab404fb04fb04fa014301430142,0xabf0abe0abd0abc0abb0157080709cf01540aba0ab90ab80507050609cc014e,0x16b05720ac6051e0166016602cb0ac50ac40ac30ac20ac109d40808015d0ac0,0xacb0aca0aca0ac908e009da09d909d90ac80ac7052508de052409d7016c016b,0xad20ad20ad10ad10ad009e409e409e309e30acf0ace0ace0acd0acc09dd09dd,0x8260ada0ada0ad90ad80ad709ef09ee09ed0ad60ad60ad50ad409e909e90ad3,0x3d903d803d802e902e902e802e801a001a10adc0adc08fc08fc0adb09f509f5,0xadf0adf0adf0ade0add0add0add08fe09f909f809f8082a082a0829082903d9,0xae90ae80ae70ae60ae60ae50ae50ae50ae40ae30ae20ae20ae10ae10ae10ae0,0x73d09140af10af00aef0aef09120aee09100aed0aed0aec0aeb0aeb0aea0aea,0x16a016905710917051d051c051b0af3051907400af2073f0916073e073e0915,0xaf5067a057f057e0742057c057b057a07410af405770576057505740573016a,0x67c0af7058c0af6058b05890589058805870586058505850584074305820581,0xafd0afc0afc0afc091b091b091a0afb0afa091909190af90af9067d0af80918,0xb010b010920092009200920074b0b00020002000aff0aff0aff0afe0afe0afe,0xb07092609260b060b060b050b050b040b030b030b030922092209210b020b01,0xb130b120b110b100b0f0b0e0b0d0b0d0b0c0b0c0b0b0b0a0b090b080b080b07,0x93b093b0b1d0b1c0b1b09380b1a0b190b180b170b170b160b1509320b140b14,0x10c010c010b010a0b2402aa01110112011301130b230b220b210b200b1f0b1e]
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

def localPhase10 : Phase := ⟨64,16,198,6⟩
def refs10 : Array ℕ := #[0xb2d0b2c0b2b0a45086e0a44086d086d0a430b2a0b290b280b270b260b25010c,0xa520b330b320b320b310b300b300a4d0a4d0a4c0a4b0a4b0a4a0b2f0b2e0b2e,0x8820a590a5908810a580b380b370b360b350b350b340a55087b0a540a540a53,0x8850885088505e605e605e605e6044b044c044c0b390b3908830a5a0a5a0882,0x6b606b606b60a5c0a5b0a5b0a5b0a5b0b3a0b3a0b3a0b3a0b3a088508850885,0xa600a5f0a5f0a5e0a5e0b3f0b3f0b3e0b3d0b3c0b3b044f044e05e805e8044d,0x28007c1098f0a630a6205ea06bb0a6105e906ba06ba088806b906b908870458,0x46e046d046c046b046a046a04aa0a6404a804a704a604a5061104a3061008ad,0xb440b430b420b410b4006be088c088c0a65088b0472088a047105ec046f046e,0xa730a730a720a720a710a700a700a6f0a6f0a6e0a6d0a6d0a6c0a6b0a6a0a6a,0xa7d0a7c0a7c0a7c0a7b0a7b0a7a0a7a0a790a780a780a770a760a750a750a74,0x6da06da06d906d9060a0609060906090a800a800a7f08a608a60a7e0a7e0a7d,0xa860a860a860a850a840a840a830a830a820a810a810a8108a808a808a706da,0xa8e0a8d0a8d0a8c0a8c0a8b0a8b0a8b0a8a0a8a0a890a890a880a880a880a87,0x7c107c1098f07c0098e098e07bf098d098d07be098c098b098a0a900a8f0a8f,0x46e046d046c0a97046a0469046804a904a708af061208ae0a9606100a9508ad,0xbe00bd00bc00bb00ba00b900b800b800b700b600b5005e028500b300b2046e,0xcb00cb00ca00c900c800c700c70aa00a9f0a9e0a9d0a9c0a9b00c000bf00bf,0x9940993099309930992099107c3099000d100d100d100cf00cf00ce00cd00cc,0x37e037e028902890289028807c807c809960995099509950995099409940994,0x99c07cf07cf099b099b0b4507cd07cc09980998099807ca07ca07c907c9037e,0x9a509a409a309a209a20b490b4908b90b480b470b46099e099d099d07d1099c,0xb4f0b4f0b4e09ad09ac09ac09ab09aa09aa0b4d0b4d0b4c0b4b08bc0b4a09a6,0x10d0629062806ee05cc05cc05cb041f07ea07ea07e90aab0aaa0b500b5008c0,0x8c70b5108c609b407ee0aac08c408c406ef08c3062a062a08c204c6010d010d,0xab008d00aaf0b580b570b560b550b540b5409ba0aae0aae0aad0b530b5208c8,0x8d80b5e0b5e08d70b5d08d60b5c0ab20ab10ab108d40b5b0b5b0b5a08d20b59,0x13d013d013d013d013d02c702c702c708da08da08da070807080b5f0ab308d8,0x4f704f704f704f604f504f504f504f504f404f404f404f4013d013d013d013d,0x504050305020501050004ff04fe04fe04fd04fd04fc04fb04fa04f904f904f8,0xb6206460abd0abc0abb050e08dc0b61050b08db05090ab8050705060b600505,0x5210520070c051e051d051d0570051a056f05190ac20ac10b6408dd05140b63,0xb690b680b6808e108e00b67070d070d0b6608df01d108de05240b6505220521,0xb6f0b6f0b6e0ad10ad00b6d0b6d0b6c0b6c0b6b0b6a0ace0acd0acc08e308e3,0x8fa0b780b780b770ad80ad70b760b750b740b730b730b720ad40b710b710b70,0x3d903d803d802e902e902e802e801a001a10adc0adc08fc08fc0adb0b790b79,0xb800b800b800b7f0b7e0b7e0add08fe0b7d0b7c0b7c0b7b0b7b0b7a082903d9,0xae90b860b850b840b840b830b830ae50ae40ae40b820b820b810b810b810ae0,0x73d0b8e0b8d0b8c0b8b0b8b0b8a0aee0aee0b890b890b880b870b870aea0aea,0x16a016901680b920166016501640b9105190518051706480b900b8f0b8f0915,0xaf50b9e0b9d0b9c0b9b0b9a0b99057a07410af40b980b970b960b950b940b93,0x67c0ba70ba60ba50ba40ba30ba3058805880ba20ba10ba10ba00b9f05820581,0xafe0bac0bac0bac0bab0bab091a0afb0afa0afa0afa0baa0baa0ba90ba80918,0x74c074c0682068209200920074b074b0bae0bae0bad0bad0bad0afe0afe0afe,0xbb20bb109260b060b060bb00bb009240baf0baf0baf0922092209210921074c,0xb130b120b110bb90bb80bb70bb60bb60bb50b0c0b0b0b0a0bb40bb30bb30bb2,0xbc10bc10bc00bbf0b1b09380b1a0b190b180bbe0bbe0bbd0bbc0bbb0bba0b14,0x10c010c010b010a0b240b240bc40bc30106010601050b220b210b200b200bc2]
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
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  by_cases hcut0 : φ ≤ ((48:ℝ)*(Real.pi/768))
  · have hL0 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨hφ.1,hcut0⟩
    by_cases hcut1 : γ ≤ ((192:ℝ)*(Real.pi/768))
    · have hL1 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut1⟩
      by_cases hcut2 : φ ≤ ((16:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((16:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase0.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase0,localGrid] using And.intro hL2 hL1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase0 localHeights0
          182741 checked0 mass0 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase1 localHeights1
            182741 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR3 hL1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase2 localHeights2
            182741 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hγ.2⟩
      by_cases hcut2 : φ ≤ ((16:ℝ)*(Real.pi/768))
      · have hL2 : φ ∈ Icc ((0:ℝ)*(Real.pi/768)) ((16:ℝ)*(Real.pi/768)) := ⟨hL0.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase3 localHeights3
          182741 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hL0.2⟩
        by_cases hcut3 : φ ≤ ((32:ℝ)*(Real.pi/768))
        · have hL3 : φ ∈ Icc ((16:ℝ)*(Real.pi/768)) ((32:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase4,localGrid] using And.intro hL3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase4 localHeights4
            182741 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : φ ∈ Icc ((32:ℝ)*(Real.pi/768)) ((48:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase5,localGrid] using And.intro hR3 hR1
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase5 localHeights5
            182741 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut0).le,hφ.2⟩
    by_cases hcut1 : φ ≤ ((64:ℝ)*(Real.pi/768))
    · have hL1 : φ ∈ Icc ((48:ℝ)*(Real.pi/768)) ((64:ℝ)*(Real.pi/768)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((192:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hL1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase6 localHeights6
          182741 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        have hb : localPhase7.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase7,localGrid] using And.intro hL1 hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase7 localHeights7
          182741 checked7 mass7 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : φ ∈ Icc ((64:ℝ)*(Real.pi/768)) ((80:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((192:ℝ)*(Real.pi/768))
      · have hL2 : γ ∈ Icc ((168:ℝ)*(Real.pi/768)) ((192:ℝ)*(Real.pi/768)) := ⟨hγ.1,hcut2⟩
        have hb : localPhase8.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase8,localGrid] using And.intro hR1 hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase8 localHeights8
          182741 checked8 mass8 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut2).le,hγ.2⟩
        by_cases hcut3 : γ ≤ ((198:ℝ)*(Real.pi/768))
        · have hL3 : γ ∈ Icc ((192:ℝ)*(Real.pi/768)) ((198:ℝ)*(Real.pi/768)) := ⟨hR2.1,hcut3⟩
          have hb : localPhase9.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase9,localGrid] using And.intro hR1 hL3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase9 localHeights9
            182741 checked9 mass9 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
        · have hR3 : γ ∈ Icc ((198:ℝ)*(Real.pi/768)) ((204:ℝ)*(Real.pi/768)) := ⟨(lt_of_not_ge hcut3).le,hR2.2⟩
          have hb : localPhase10.Contains (Real.pi/localGrid.count) φ γ := by
            simpa [Phase.Contains,localPhase10,localGrid] using And.intro hR1 hR3
          have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
            5 (by decide) localCaps (575/1000) (600/1000) (by norm_num) localPhase10 localHeights10
            182741 checked10 mass10 F hF hd hcenter hcap hlin hsmall φ γ hphase
            (by simpa using hlow) hb
          simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
