import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  | 0 => #[0x3f0000,0x400000,0x400001,0x400002,0x200020410003,0x200020410004,0x2d002d420005,0x2d002d420006,0x410037430107,0x440037430108,0x4c0040440109,0x4f004044010a,0x57004845010b,0x5a004845010c,0x5e004f46010c,0x60004f46010d,0x69004f46020d,0x70005547020e,0x73005547020f,0x77005b48020f,0x7a005b480210,0x800060490211,0x830060490212,0x8600654a0212,0x8900654a0213,0x9100654a0313,0x98006a4b0314,0x9e006f4c0315,0xa1006f4c0316,0xa300744d0316,0xa600744d0317,0xa900784e0317,0xac00784e0318,0xae007c4f0318,0xba007c4f0419,0xc0008150041a,0xc5008451041b,0xca008852041c,0xd2008852051c,0xd6008852051d,0xd8008c53051d,0xdb008c53051e,0xdd009054051e,0xe4009054061e,0xe8009054061f,0xef009054071f,0xed008c53071f,0xe9008c53071e,0xee008c53081e,0xed008852081e,0xe8008852081d,0xe6008451081d,0xe2008451081c,0xe0008150081c,0xe4008550091c,0xdd00854f091b,0xd800854f091a,0xd600854e091a,0xd100854e0919,0xcf00854d0919,0xca00854d0918,0xcb008f4c0a18,0xc5008e4c0a17,0xc3008e4b0a17]
  | 1 => #[0xbe008d4b0a16,0xb6008b4a0a15,0xae0088490a14,0xa80086490a13,0xa60084480a13,0xa00082480a12,0x9f0085470b12,0x9a0082470b11,0x91007d460b10,0x8b0079460b0f,0x880077450b0f,0x820073450b0e,0x7c006f450b0d,0x79006c440b0d,0x730068440b0c,0x74006a440c0c,0x6a0061430c0b,0x64005c430c0a,0x5d0057430c09,0x52004d420c08,0x4c0048420c07,0x3f003c410c06,0x380036410c05,0x310030410c04,0x280027400d04,0x1f001f400d03,0x160016400d02,0xc000c400d01,0x400d00,0x3f0d00,0x3f0d01,0x3f0d02,0x3e0e03,0x3e0e04,0x3e0e05,0x1a00183e0e06,0x2800253e0e07,0x3400303e0e08,0x3e00393e0e09,0x4700423e0e0a,0x52004b3e0f0b,0x5a00533e0f0c,0x62005a3e0f0d,0x6b00603e0f0e,0x7200673e0f0f,0x8000723f0f10,0x8700773f0f11,0x90007f3f1012,0x940084401012,0x9c0089401013,0xa3008e401014,0xac0095411015,0xb30099411016,0xbd00a0421017,0xc800a9431118,0xcf00ad431119,0xd100af441119,0xd800b344111a,0xda00b445111a,0xe100b845111b,0xe300b946111b,0xe900bc46111c,0xee00c247121c,0xf400c547121d]
  | 2 => #[0xf600c648121d,0xf800c849121d,0xff00ca49121e,0x10000cc4a121e,0x10900cf4b121f,0x10d00d54c131f,0x10f00d64d131f,0x11000d74e131f,0x11200d84f131f,0x11400dd4f141f,0x10e00db4f141e,0x10f00dc50141e,0x10900d950141d,0x10200d650141c,0x10400da50151c,0xfd00d750151b,0xf700d450151a,0xf500d24f151a,0xee00cf4f1519,0xe800cb4f1518,0xe100c74f1517,0xdf00c54e1517,0xd900c14e1516,0xda00c34e1616,0xd400bf4e1615,0xd200bd4d1615,0xcb00b94d1614,0xc200b24c1613,0xbc00ad4c1612,0xb300a64b1611,0xaa009f4a1610,0xa4009a4a160f,0x9b009249160e,0x95008e49170d,0x8b008548170c,0x82007d47170b,0x78007346170a,0x71006e461709,0x6d006a451709,0x670064451708,0x61005e451707,0x5c005a441707,0x560054441706,0x4a0048431705,0x3d003c421704,0x360035421703,0x2e002d411803,0x260026411802,0x200020411801,0x401800,0x3f1800,0x3e1800,0x3e1801,0x3d1802,0x3c1803,0x3c1804,0x3b1805,0x3a1806,0x391807,0x40003391908,0xa0007381909,0x10000b37190a,0x15000e37190b,0x19001236190c]
  | 3 => #[0x26002136190d,0x2e002835190e,0x40003935190f,0x46003e341910,0x55004c341911,0x620058341912,0x5b0051331912,0x68005c331913,0x750069331a14,0x800073331a15,0x8b007c331a16,0x950085331a17,0xa0008d331a18,0xa90095331a19,0xb3009d331a1a,0xbc00a4331a1b,0xc600ab331a1c,0xc900af341a1c,0xcb00b1341b1c,0xd400b8341b1d,0xd800bb351b1d,0xe100c2351b1e,0xe400c4361b1e,0xe700c7371b1e,0xf000cd371b1f,0xf300d0381b1f,0xf600d2391b1f,0xf800d53a1b1f,0xfb00d73b1b1f,0xfe00da3c1b1f,0x10000dd3c1c1f,0x10300df3d1c1f,0xfd00dc3e1c1e,0x10000de3f1c1e,0xf800d93f1c1d,0xfb00db401c1d,0xfd00dd411c1d,0xf500d8411c1c,0xf700d9421c1c,0xef00d4421c1b,0xe900d0431c1a,0xe100cb431c19,0xe300cc441c19,0xdc00c7441c18,0xd400c1441c17,0xd000bf451d16,0xc800b9451d15,0xc100b3451d14,0xb900ad451d13,0xb200a7451d12,0xaa00a0451d11,0xa3009a451d10,0x9c0094451d0f,0x94008d451d0e,0x8d0087451d0d,0x860081451d0c,0x7b0077441d0b,0x740070441d0a,0x6c0069441d09,0x61005e431d08,0x590058431d07,0x520051431d06,0x4d004b421d06,0x450044421d05]
  | 4 => #[0x3e003d421d04,0x2e002e411d03,0x270027411d02,0x200020411d01,0xe000e401d01,0x401d00,0x3f1d00,0x3e1d00,0x3e1d01,0x3d1d02,0x3c1d03,0x3c1d04,0x3b1d04,0x700053b1d05,0x11000c3a1d06,0x1600113a1e06,0x1e0016391e07,0x24001b391e08,0x24001b381e08,0x2a0020381e09,0x2f0024371e0a,0x340027361e0b,0x38002a361e0c,0x38002a351e0c,0x3c002d351e0d,0x3c002d341e0d,0x400030341e0e,0x430039341e0f,0x430032331e0f,0x46003f331e10,0x460035321e10,0x4e0046321e11,0x55004c311e12,0x630059311e13,0x5c0052301e13,0x6a005f301e14,0x6300582f1e14,0x7100652f1e15,0x78006b2e1e16,0x8400762e1e17,0x7f00702d1e17,0x8b007b2d1e18,0x8600762c1e18,0x9200812c1e19,0x9900862b1e1a,0xa0008c2a1e1b,0xab00952a1e1c,0xa70091291e1c,0xb2009b291e1d,0xb900a0281e1e,0xc400a9281e1f,0xc800ac291e1f,0xcc00af2a1e1f,0xc500aa2b1e1e,0xc800ae2c1e1e,0xc200a92d1e1d,0xc500ac2e1e1d,0xbb00a42e1e1c,0xbf00a82f1e1c,0xb900a3301e1b,0xb2009e311e1a,0xb600a2321e1a,0xac009a321e19,0xb0009e331e19]
  | 5 => #[0xa60095331e18,0xa90097341d18,0xa30093351d17,0x99008b351d16,0x9e008f361d16,0x940087361d15,0x99008b371d15,0x8f0083371d14,0x930087381d14,0x8a007f381d13,0x85007b391d12,0x8000773a1d11,0x77006f3a1d10,0x72006b3b1d0f,0x6800623b1d0e,0x65005f3c1d0d,0x5b00563c1d0c,0x62005d3d1d0c,0x5800543d1d0b,0x4d004a3d1d0a,0x4b00483e1d09,0x41003e3e1d08,0x3500333e1d07,0x3600343f1d06,0x2a00293f1d05,0x1c001c3f1d04,0x400043f1d03,0x3f1d02,0x3f1d01,0x3e1c03,0x3e1c04,0x1500143e1c05,0x2700263e1c06,0xf000e3d1c06,0x2600243d1c07,0x2600243c1c08,0x3600333c1c09,0x4300403c1c0a,0x3900353b1c0a,0x4600423b1c0b,0x4a00453a1c0c,0x5600503a1c0d,0x4e0048391c0d,0x5a0053391c0e,0x65005e391c0f,0x5e0057381c0f,0x690062381c10,0x63005b371c10,0x6e0065371c11,0x730069361c12,0x79006e351c13,0x830077351c14,0x7e0072341c14,0x89007c341c15,0x840077331c15,0x8d007e331b16,0x880079321b16,0x930082321b17,0x8e007e311b17,0x940082301b18,0x9a00872f1b19,0xa0008c2e1b1a,0xa700912d1b1b,0xa2008c2c1b1b]
  | 6 => #[0xad00952c1b1c,0xa900912b1b1c,0xb4009a2b1b1d,0xb000962a1b1d,0xac0092291b1d,0xb7009b291b1e,0xb30097281b1e,0xb00094281a1e,0xbb009d281a1f,0xae009128191e,0xa2008828191d,0xa7008c29191d,0x9c008329191c,0xa000882a191c,0x95007e2a191b,0x9900832b191b,0x8e00792b191a,0x82006f2b1919,0x8500712c1819,0x7900672c1818,0x7e006c2d1818,0x7200622d1817,0x6b005c2e1816,0x5e00502e1815,0x6500572f1815,0x56004a2f1814,0x5e0052301814,0x4f0044301813,0x48003e311812,0x410038321811,0x290022321710,0x1f001833170f,0x12000c34170e,0xe000935170d,0xa000635170c,0xa000636170c,0x5000336170b,0x37170a,0x381709,0x391708,0x391707,0x3a1706,0x3a1606,0x3b1605,0x3c1605,0x3c1604,0x3c1603,0x3d1602,0x3e1601,0x3e1600,0x3f1600,0x401600,0xd000d401601,0x180018401602,0x2d002d411603,0x2d002c411503,0x340033411504,0x3c003b411505,0x430042421505,0x4a0048421506,0x51004f421507,0x580055421508,0x60005c421509,0x6b006643150a]
  | 7 => #[0x72006d43150b,0x79007343150c,0x78007243140c,0x7f007843140d,0x86007e43140e,0x8e008343140f,0x950089431410,0x9c008f431411,0xa00092421412,0xa70097421413,0xae009c421414,0xad009a421314,0xb2009d411315,0xb900a2411316,0xc000a7411317,0xbe00a5401317,0xc500aa401318,0xc900ab3f1319,0xd000b03f131a,0xcd00ad3e131a,0xd200ae3e121b,0xcf00ac3d121b,0xd600b03d121c,0xd300ad3c121c,0xd700af3b121d,0xd400ac3a121d,0xdc00b13a121e,0xd900ae39121e,0xd600aa39111e,0xd300a738111e,0xd700a937111f,0xd400a636111f,0xd100a435111f,0xca009c34101f,0xc7009933101f,0xc3009732101f,0xb7008e31101e,0xb30089310f1e,0xb00086300f1e,0xa70080300f1d,0x9d007a300f1c,0x9900762f0f1c,0x8f00702f0f1b,0x8b006b2f0e1b,0x8100642f0e1a,0x77005c2f0e19,0x6c00532f0e18,0x60004a2f0e17,0x670050300e17,0x5a0046300e16,0x560041300d16,0x480036300d15,0x430032310d14,0x320023310d13,0x17000c310d12,0x2b001e320d12,0x20000320d11,0x320d10,0x330d10,0x330c0f,0x340c0e,0x350c0d,0x360c0c,0x360c0b]
  | 8 => #[0x370c0b,0x370c0a,0x380c09,0x390c08,0x390b07,0x3a0b07,0x3a0b06,0x3b0b05,0x3c0b04,0x3c0b03,0x3d0b03,0x3d0b02,0x3e0b01,0x3e0a01,0x3f0a00,0x400a00,0x200020410a01,0x240024410a02,0x330032420a03,0x380037420a04,0x40003e430a04,0x450042430a05,0x4f004b440906,0x54004f440907,0x5e0058450908,0x68005f460909,0x6d006346090a,0x71006647090a,0x76006947090b,0x7b006c47090c,0x7d006b48080c,0x82006d48080d,0x8a007149080e,0x8f007349080f,0x9200744a080f,0x9700754a0810,0x9c00764a0811,0xa300784b0812,0xa1006c4b0712,0xa6006c4b0713,0xa8006f4c0713,0xad006f4c0714,0xb2006f4c0715,0xb900744d0716,0xbd00744d0717,0xc200744d0718,0xbe00744d0618,0xc200744d0619,0xc700744d061a,0xc900784e061a,0xcb00744d061b,0xcd00784e061b,0xd000744d061c,0xc900744d051c,0xcd00744d051d,0xd100744d051e,0xcf006f4c051e,0xc6006f4c041e,0xc8006a4b041f,0xc600654a041f,0xb900654a031f,0xb7006049031f,0xb6005b48031f,0xb4005547031f]
  | 9 => #[0xb2004f46031f,0xaf004f46031e,0x9e004f46021e,0x9c004845021e,0x9a004044021e,0x97004044021d,0x95003743021d,0x90002d42021c,0x76002d42011c,0x72002041011b,0x6e001140011a,0x6b0011400119,0x6700113f0119,0x3f0018,0x3e0018,0x3e0017,0x3e0016,0x3d0016,0x3d0015,0x3d0014,0x3c0013,0x3c0012,0x3c0011,0x3c0010,0x3c000f,0x3c000e,0x3c000d,0x3c000c,0x3c000b,0x3c000a,0x3c0009,0x3c0008,0x3c0007,0x3d0006,0x3d0005,0x3d0004,0x3e0003,0x3e0002,0x3e0001,0x3f0300,0x400300,0xa0009400301,0x110010400302,0x260023410303,0x2b0026410304,0x38002f420305,0x3c0030420306,0x49003d430407,0x4e003e430408,0x570041440409,0x5c004144040a,0x60004845040a,0x65004845040b,0x69004845040c,0x6d004f46040c,0x71004f46040d,0x78005547050d,0x7c005547050e,0x81005547050f,0x84005b48050f,0x89005b480510,0x8c0060490510,0x900060490511,0x9700654a0512]
  | 10 => #[0x9c00654a0513,0xa2006a4b0613,0xa7006a4b0614,0xa9006f4c0614,0xae006f4c0615,0xb000744d0615,0xb500744d0616,0xbc00784e0617,0xc2007c4f0618,0xc7007c4f0718,0xcd0081500719,0xd4008451071a,0xda008852071b,0xdf008852071c,0xe0008c53071c,0xe5008c53081c,0xea008c53081d,0xec009054081d,0xf0009054081e,0xf2009355081e,0xf7009355091e,0xfb009355091f,0xfd009756091f,0x1010097560a1f,0x1000093550a1f,0xfb0093550a1e,0xf90091540a1e,0xfd009d540b1e,0xf8009d540b1d,0xf6009d530b1d,0xef009c520b1c,0xf200a7520c1c,0xeb00a6510c1b,0xe300a5500c1a,0xdc00a34f0c19,0xd400a14e0c18,0xcd009f4d0c17,0xcf00a54d0d17,0xc900a34d0d16,0xc700a24c0d16,0xc100a04c0d15,0xbf009e4b0d15,0xb9009b4b0d14,0xb700994a0d14,0xb100974a0d13,0xa80091490d12,0xa0008c480d11,0xa1008f480e11,0x990088470e10,0x930084470e0f,0x89007d460e0e,0x830079460e0d,0x800075450e0d,0x7a0071450e0c,0x700068440e0b,0x6a0063440e0a,0x60005b430f09,0x5a0056430f08,0x4e004b420f07,0x470045420f06,0x3a0038410f05,0x320031410f04,0x2b002b410f03,0x170016400f02]
  | 11 => #[0xd000d401001,0x401000,0x3f1000,0x3f1001,0x3f1002,0x3e1003,0x3e1004,0x3e1005,0x3e1105,0x1e001c3e1106,0x2c00293e1107,0x3700343e1108,0x41003d3e1109,0x4b00463e110a,0x54004e3e110b,0x5d00563e110c,0x65005d3e110d,0x66005f3e120d,0x6f00663e120e,0x77006c3e120f,0x8400783f1210,0x8c007e3f1211,0x9300843f1212,0x980088401212,0x9f008e401213,0xa60093401214,0xb0009a411215,0xc200a9421317,0xcc00b0431318,0xd300b4431319,0xd500b6441319,0xdc00ba44131a,0xde00bc45131a,0xe500c045131b,0xe700c345141b,0xe900c546141b,0xf000c946141c,0xf200ca47141c,0xf900ce47141d,0xfb00cf48141d,0xfc00d049141d,0x10300d449141e,0x10500d54a141e,0x10900da4b151e,0x11000dd4b151f,0x11200df4c151f,0x11300e04d151f,0x11500e14e151f,0x11900e64f161f,0x11a00e750161f,0x11300e450161e,0x10d00e150161d,0x10e00e251161d,0x10800df51161c,0x10900e351171c,0x10300df51171b,0x10100de50171b,0xfa00da50171a,0xf300d6501719,0xed00d2501718,0xeb00d04f1718,0xe400cc4f1717,0xde00c74f1716,0xdf00c94f1816]
  | 12 => #[0xd600c34e1815,0xcf00be4e1814,0xcd00bc4d1814,0xc700b74d1813,0xbe00b04c1812,0xb700ab4c1811,0xb500a94b1811,0xae00a44b1810,0xa5009c4a180f,0x9f00974a180e,0x9c009449180e,0x96008f49180d,0x8f008949180c,0x8d008748190c,0x86008148190b,0x83007e47190b,0x7c007847190a,0x72006f461909,0x680065451908,0x61005f451907,0x560054441906,0x50004f441905,0x4a0049431905,0x440043431904,0x360036421903,0x260026411902,0x200020411901,0x401900,0x3f1900,0x3f1a00,0x3e1a00,0x3e1a01,0x3d1a02,0x3c1a03,0x3c1a04,0x3b1a05,0x3a1a06,0x50003391a07,0xc0008391a08,0x12000c381a09,0x170010381a0a,0x170010371a0a,0x1c0014371a0b,0x22001d371a0c,0x200017361a0c,0x2b0026361b0d,0x3e0038361b0e,0x32002c351b0e,0x44003d351b0f,0x53004b351b10,0x590050341b11,0x65005c341b12,0x710066341b13,0x6b0060331b13,0x77006b331b14,0x820075331b15,0x970087331b17,0xa1008f331b18,0xab0097331b19,0xb5009f331b1a,0xb700a1331c1a,0xc000a9331c1b,0xcd00b4341c1c,0xd600bb341c1d]
  | 13 => #[0xda00be351c1d,0xe300c4351c1e,0xe600c7361c1e,0xe900ca371c1e,0xf200d0371c1f,0xf500d3381c1f,0xf700d5391c1f,0xfa00d83a1c1f,0xfd00da3b1c1f,0xff00dd3b1d1f,0x10200df3c1d1f,0x10400e23d1d1f,0xff00df3e1d1e,0x10200e13f1d1e,0xfa00db3f1d1d,0xfc00de401d1d,0xfe00e0411d1d,0xf600da411d1c,0xf800dc421d1c,0xf000d6421d1b,0xea00d2431d1a,0xe300cc431d19,0xe500ce441d19,0xdd00c9441d18,0xd500c3441d17,0xd700c5451d17,0x8e0088451e0d,0x860081451e0c,0x7c0077441e0b,0x740071441e0a,0x6d006a441e09,0x660063441e08,0x5a0058431e07,0x530051431e06,0x4d004c421e06,0x450044421e05,0x3e003d421e04,0x370037421e03,0x2f002e411e03,0x270027411e02,0x200020411e01,0xe000e401e01,0x401e00,0x3f1e00,0x3e1e00,0x3e1e01,0x3d1e02,0x3d1e03,0x200013c1e04,0x200013b1e04,0xd000a3b1e05,0xc600a9291d1f,0xc900ad2a1d1f,0xcd00b02b1d1f,0xc300a82b1d1e,0xc600ab2c1d1e,0xca00af2d1d1e,0xc000a62d1d1d,0xc300aa2e1d1d,0xbd00a52f1d1c,0xb700a1301d1b,0xbb00a4311d1b,0xb1009c311d1a,0xb500a0321d1a]
  | 14 => #[0xab0098321d19,0xaf009c331d19,0xa50093331d18,0x76006d3a1c10,0x71006a3b1c0f,0x6700613b1c0e,0x64005e3c1c0d,0x5a00553c1c0c,0x61005c3d1c0c,0x5700533d1c0b,0x4c00493d1c0a,0x4b00483e1c09,0x40003e3e1c08,0x3400323e1c07,0x3500343f1c06,0x2a00293f1c05,0x1c001b3f1c04,0x200013f1c03,0x3f1c02,0x3f1c01,0x3f1c00,0x3f1b02,0x3f1b03,0x1c001b3f1b04,0x1400133e1b05,0x2600253e1b06,0x3400323e1b07,0x2500233d1b07,0x3400323d1b08,0x40003d3d1b09,0x4c00483d1b0a,0x42003f3c1b0a,0x4e004a3c1b0b,0x51004c3b1b0c,0x5c00563b1b0d,0x6000593a1b0e,0x6a00633a1b0f,0x6e0066391b10,0x73006a381b11,0x7d0073381b12,0x76006c371a12,0x810075371a13,0x860079361a14,0x8b007d351a15,0x950085351a16,0x900081341a16,0x9a0089341a17,0x9b0089321a18,0xa1008d311a19,0xa70091301a1a,0xad00962f1a1b,0xa7008f2e191b,0xb100972e191c,0xad00942d191c,0xb7009c2d191d,0xb300982c191d,0xaf00942b191d,0xba009c2b191e,0xb600992a191e,0xbc009d29191f,0xb8009a28191f,0xb6009628181f,0xab008e28181e,0x9d008228171d]
  | 15 => #[0xa1008629171d,0x96007d29171c,0x9b00812a171c,0x9000782a171b,0x94007d2b171b,0x8900732b171a,0x7d00692b1719,0x82006e2c1719,0x7300612c1618,0x7900662d1618,0x6d005c2d1617,0x6600572e1616,0x58004a2e1615,0x6000512f1615,0x5100442f1614,0x59004c301614,0x4a003e301613,0x430038311612,0x3c0032321611,0x210019321510,0x15000e33150f,0x34150e,0x35150d,0x35150c,0x36150c,0x37150b,0x37150a,0x38150a,0x381509,0x391509,0x391508,0x3a1407,0x3a1406,0x3b1406,0x3b1405,0x3c1405,0x3c1404,0x3d1403,0x3d1402,0x3e1402,0x3e1401,0x3e1400,0x3f1400,0x401400,0x401300,0xd000d401301,0x260025411302,0x2c002c411303,0x3c003b421304,0x420041421305,0x490047421306,0x550053431307,0x5c0059431308,0x63005f431309,0x69006443120a,0x74006d44120b,0x7a007344120c,0x81007844120d,0x88007e44120e,0x8e008344120f,0x950089441210,0x9c008e441211,0xa30093441212,0xa10091441112]
  | 16 => #[0xa80095441113,0xaf009a441114,0xac0098431114,0xb3009c431115,0xba00a1431116,0xc100a5431117,0xbf00a3421117,0xc600a7421118,0xc300a4421018,0xca00a7421019,0xc800a6411019,0xcf00a941101a,0xd400ab40101b,0xd800ac3f101c,0xd200a53e0f1c,0xd900a83e0f1d,0xd600a63d0f1d,0xdd00a93d0f1e,0xda00a73c0f1e,0xd700a53b0f1e,0xdb00a63a0f1f,0xd700a03a0e1f,0xd4009e390e1f,0xd1009c380e1f,0xce0099370e1f,0xca0097360e1f,0xc60091360d1f,0xc3008e350d1f,0xbf008b340d1f,0xb70087340d1e,0xb40084330d1e,0xab0080330d1d,0xa30077320c1d,0x9b0072320c1c,0x8d0068310c1b,0x840062310c1a,0x7a005c310c19,0x760056310b19,0x6b004f310b18,0x610047310b17,0x55003e310b16,0x5c0044320b16,0x50003b320b15,0x4b0035320a15,0x3d002a320a14,0x2c001b320a13,0x260018330a12,0x330a11,0x340a10,0x340a0f,0x350a0e,0x35090e,0x35090d,0x36090d,0x36090c,0x36090b,0x37090b,0x37090a,0x380909,0x390908,0x390807,0x3a0807,0x3a0806,0x3b0805]
  | 17 => #[0x3c0804,0x3c0803,0x3d0803,0x3d0802,0x3e0801,0x3e0701,0x3f0700,0x400700,0x200020410701,0x230023410702,0x2e002d420702,0x320031420703,0x3e003c430704,0x430040430705,0x4d0047440606,0x56004e450607,0x5b0051450608,0x5f0055460608,0x640056460609,0x6d005b47060a,0x75005d48060b,0x79005e48060c,0x77005b48050c,0x7f006049050d,0x8600654a050e,0x8b00654a050f,0x92006a4b0510,0x96006a4b0511,0x9d006f4c0512,0x99006f4c0412,0x9d006f4c0413,0x9f00744d0413,0xa300744d0414,0xa700744d0415,0xa900784e0415,0xad00784e0416,0xb100784e0417,0xb1007c4f0319,0xb4007c4f031a,0xb7007c4f031b,0xb9007c4f031c,0xa8007c4f021c,0xaa007c4f021d,0xab007c4f021e,0x8400784e011e,0x8400784e011f,0x8400744d011f,0x83006f4c011f,0x6f006f4c001f,0x6a006a4b001f,0x6500654a001f,0x60006049001f,0x60006049001e,0x5b005b48001e,0x55005547001e,0x4f004f46001d,0x48004845001d,0x48004845001c,0x40004044001c,0x40004044001b,0x37003743001b,0x37003743001a,0x2d002d42001a,0x2d002d420019]
  | 18 => #[0x200020410019,0x200020410018,0x400018,0x400017,0x400016,0x3f0016,0x3f0015,0x3f0014,0x3e0014,0x3e0013,0x3e0012,0x3e0011,0x3d0010,0x3d000f,0x3d000e,0x3d000d,0x1f00083d010d,0x1400043d010c,0x3d010b,0x3d010a,0x3d0109,0x3d0108,0x3d0107,0x3d0206,0x3d0205,0x3e0204,0x3e0203,0x3e0202,0x3e0201,0x3f0201,0x3f0200,0x220021410302,0x34002e420304,0x430037430306,0x530041440408,0x69004f46040b,0x75005547040d,0x80005b48050e,0x87006049050f,0x9300654a0511,0x9a006a4b0512,0x9f006a4b0513,0xa5006f4c0613,0xac00744d0614,0xb700784e0616,0xbe007c4f0617,0xc90081500718,0xcf0084510719,0xd6008852071a,0xdc008c53071b,0xfe0091540a1f,0xfb009d530b1e,0xf4009d520b1d,0xed009c510b1c,0xef00a6500c1c,0xe900a5500c1b,0xe200a44f0c1a,0xda00a24e0c19,0xd800a24d0c19,0xd200a04d0c18,0xca009e4c0c17,0xcd00a44c0d17,0xc500a04b0d16,0xbd009c4a0d15]
  | 19 => #[0xb40098490d14,0xae0095490d13,0xac0092480d13,0xa6008f480d12,0x9d0089470d11,0x9f008c470e11,0x960086460e10,0x900081460e0f,0x86007a450e0e,0x76006d440e0c,0x6c0065430e0b,0x66005f430e0a,0x550051420f08,0x41003e410f06,0x20001f400f03,0x3f1003,0x1500143f1004,0x4b00473f1109,0x53004e3f110a,0x5c00553f110b,0x64005c3f110c,0x6c00633f110d,0x6d00653f120d,0x75006b3f120e,0x7a007140120e,0x82007740120f,0x89007d401210,0x900083401211,0x930085411211,0x9a008b411212,0xa20090411213,0xab0098421214,0xb2009d421215,0xb600a2431315,0xbe00a6431316,0xc700ad441317,0xd000b3451318,0xd700b8451319,0xd900b9461319,0xe000bd46131a,0xe200bf47131a,0xe900c347131b,0xed00c848141b,0xf400cc48141c,0xf600cd49141c,0xfe00d24a141d,0x10000d34b141d,0x10700d64b141e,0x10900d74c141e,0x10c00dd4d151e,0x11600e24f151f,0x11800e350151f,0x11c00e851161f,0x11500e551161e,0x11700e752161e,0x11000e452161d,0x10900e052161c,0x10b00e452171c,0xfc00db51171a,0xf500d7511719,0xe600ce501717,0xd800c54f1815,0xc000b24d1812,0x5d005b441907]
  | 20 => #[0x3b1a06,0x500033a1a07,0x12000c391a09,0x1c0016381a0b,0x380033371b0d,0x4d0046361b0f,0x600057351b11,0x6c0062351b12,0x77006c351b13,0x820075351b14,0x7d0070341b14,0x87007a341b15,0x920083341b16,0x9c008b341b17,0xa60093341b18,0xb3009f351b19,0xbc00a6351b1a,0xbe00a9351c1a,0xc700b0351c1b,0xcb00b3361c1b,0xd400ba361c1c,0xe000c4371c1d,0xec00cd381c1e,0xef00cf391c1e,0x10500e13e1c1f,0x10700e43e1d1f,0x10a00e63f1d1f,0x10c00e9401d1f,0x10400e3401d1e,0x10600e5411d1e,0x10800e6421d1e,0x10000e1421d1d,0x10200e3431d1d,0xfa00dd431d1c,0xfc00df441d1c,0xf400da441d1b,0xf600db451d1b,0xee00d6451d1a,0xe700d0451d19,0xe900d2461d19,0xe100cc461d18,0xd900c7461d17,0xd200c1461d16,0xcd00bd471d15,0xc500b7471d14,0xbe00b1471d13,0xb700ab471d12,0xaf00a5471d11,0xad00a3461d11,0xa6009d461d10,0x9e0096461d0f,0x970090461d0e,0x91008b461e0d,0x7f007b451e0b,0x780074451e0a,0x5f005d441e07,0x3c1e03,0xbd00a3291e1e,0xd100b32c1d1f,0xcd00b22e1d1e,0xd100b52f1d1e,0xc700ad2f1d1d,0xcb00b1301d1d,0xc100a9301d1c]
  | 21 => #[0xc400ac311d1c,0xbe00a8321d1b,0xc200ab331d1b,0xb800a4331d1a,0xbc00a7341d1a,0xb3009f341d19,0xb600a3351d19,0xad009b351d18,0xb1009f361d18,0xa70097361d17,0xab009b371d17,0xa20093371d16,0xa60097381d16,0x9d008f381d15,0xa10093391d15,0x98008c391d14,0x9300883a1d13,0x8a00803a1d12,0x8f00853b1d12,0x86007c3b1d11,0x7c00743b1d10,0x8000783c1c10,0x7700703c1c0f,0x74006d3d1c0e,0x6a00653d1c0d,0x6700623e1c0c,0x5e005a3e1c0b,0x5500513e1c0a,0x5300503f1c09,0x4900473f1c08,0x40003e3f1c07,0x240023401c03,0x190019401c02,0xe000e401c01,0x401c00,0x3e1b03,0x3e1b04,0xe000c3d1b06,0x2500233c1b08,0x3500323c1b09,0x3800343b1b0a,0x4500413b1b0b,0x4800443a1b0c,0x55004f3a1b0d,0x590052391b0e,0x64005d391b0f,0x5d0056381b0f,0x680060381b10,0x6d0064371b11,0x720068361b12,0x700066361a12,0x76006a351a13,0x800074351a14,0x7b006e341a14,0x860078341a15,0x860077321a16,0x910080321a17,0x8c007c311a17,0x970085311a18,0x920080301a18,0x9d0089301a19,0x9800852f1a19,0xa3008d2f1a1a,0x9e00892e1a1a]
  | 22 => #[0xa900922e1a1b,0xa5008e2d1a1b,0xa2008b2d191b,0xa900902c191c,0xa4008c2b191c,0xab00902a191d,0xb2009529191e,0x310029331510,0x2a002234150f,0x22001b35150e,0x19001436150d,0x10000b37150c,0x3a1508,0x180017401302,0x340033411304,0x3b003a411305,0x50004d421307,0x570054421308,0x5e005a421309,0x70006a43120b,0x77006f43120c,0x7e007543120d,0x84007b43120e,0x8b008043120f,0x920086431210,0x99008b431211,0x9d008e421212,0x9c008b421112,0xa30090421113,0xaa0095421114,0xae0098411115,0xb5009c411116,0xbc00a1411117,0xba009f401117,0xc100a3401118,0xbf00a0401018,0xc200a13f1019,0xc900a53f101a,0xc600a23e101a,0xcd00a63e101b,0xca00a33d101b,0xd100a73d101c,0xce00a53c101c,0xcb00a03c0f1c,0xcf00a13b0f1d,0xcc009f3a0f1d,0xd300a23a0f1e,0xd000a0390f1e,0xcd009d380f1e,0xd1009f370f1f,0xc70094350e1f,0xc30091340e1f,0xc0008f330e1f,0xbc0089330d1f,0xb80086320d1f,0xb00081320d1e,0xac007e310d1e,0xa30079310d1d,0x9f0076300d1d,0x9b0070300c1d,0x92006a300c1c,0x880064300c1b,0x8300602f0c1b,0x7900592f0c1a]
  | 23 => #[0x6e00512f0c19,0x700051300b19,0x650049300b18,0x590040300b17,0x4c0036300b16,0x480033310b15,0x42002d310a15,0x31001f310a14,0x18000b310a13,0xc0003320a12,0x320a11,0x330a10,0x340a0e,0x34090e,0x71005c47060b,0x83006049050e,0x8f00654a0510,0x96006a4b0412,0xa0006f4c0414,0xab00744d0416,0xae00744d0417,0xaf00784e0319,0xb200784e031a,0xb500784e031b,0xb800784e031c,0xa700784e021c,0xa700744d021d,0xa900744d021e,0x83006f4c011e,0x83006a4b011f,0x8300654a011f,0x5b005b48001f,0x55005547001f,0x4f004f46001e,0x48004845001e,0x40004044001e,0x40004044001d,0x37003743001d,0x2d002d42001c,0x20002041001b,0x40001a,0x400019,0x3f0019,0x3c010d,0x3c010c,0x3c010b,0x3c010a,0x3c0109,0x3c0108,0x3c0107,0x3d0204,0x3f0600,0x400600,0xb000b400601,0x130013400602,0x280027410603,0x2e002b410604,0x3b0038420605,0x42003d420706,0x4d0047430707,0x52004b430708,0x5c0052440709,0x62005544070a,0x6b005c45070b]
  | 24 => #[0x70005e45070c,0x74006146070c,0x79006346070d,0x7b006846080d,0x83006d47080e,0x89006f47080f,0x8c007148080f,0x910072480810,0x990075490811,0x9e0076490812,0xa100774a0812,0xa600774a0813,0xa800804a0913,0xb000824b0914,0xb800844c0915,0xbd00844c0916,0xbf00854d0916,0xc400854d0917,0xc700854e0917,0xcc00854e0918,0xcf00904e0a18,0xd100904f0a18,0xd600914f0a19,0xdd0091500a1a,0xe50091510a1b,0xec0091520a1c,0x10100a7540c1e,0x10600a7540c1f,0x10900b1540d1f,0x10800b1530d1f,0x10200b1530d1e,0x10100b1520d1e,0x10400b9520e1e,0xfe00b8520e1d,0xfc00b8510e1d,0xf600b7510e1c,0xf400b6500e1c,0xed00b44f0e1b,0xe700b34f0e1a,0xe700b84e0f1a,0xe100b64e0f19,0xdf00b44d0f19,0xd900b24d0f18,0xd700b04c0f18,0xd100ae4c0f17,0xcf00ac4b0f17,0xc900a94b0f16,0xc000a44a0f15,0xc200a84a1015,0xba00a2491014,0xb3009e491013,0xb1009c481013,0xab0098481012,0xa80096471012,0xa20091471011,0x99008a461010,0x92008646100f,0x8f008345100f,0x8a007f45110e,0x83007a45110d,0x80007744110d,0x79007244110c,0x6f006843110b,0x68006343110a]
  | 25 => #[0x61005d431109,0x560052421108,0x4f004c421107,0x420040411206,0x3b0039411205,0x330032411204,0x2a0029401204,0x210021401203,0x180017401202,0xd000d401201,0x401200,0x3f1200,0x3f1201,0x3f1301,0x3f1302,0x3e1303,0x3e1304,0x900083e1305,0x20001e3e1306,0x2e002b3e1307,0x3900363e1308,0x4300403e1309,0x4d00483e130a,0x5700523e140b,0x60005a3e140c,0x6900613e140d,0x7100693e140e,0x7900703e140f,0x87007c3f1410,0x8e00823f1411,0x9600883f1412,0x9a008c401412,0xa30094401513,0xab009a401514,0xb500a2411515,0xbc00a7411516,0xc600ae421517,0xcf00b5431518,0xd600ba431519,0xd800bc441519,0xda00bf441619,0xe100c344161a,0xe300c545161a,0xeb00ca45161b,0xed00cb46161b,0xf400cf46161c,0xf600d147161c,0xfd00d547161d,0xff00d648161d,0x10000d849161d,0x10800db49161e,0x10b00e04a171e,0x11400e54b171f,0x11600e64c171f,0x11700e84d171f,0x11900e94e171f,0x11b00ed4e181f,0x11d00ee4f181f,0x11600ea4f181e,0x11700ec50181e,0x11000e850181d,0x10900e450181c,0x10b00e750191c,0x10400e350191b]
  | 26 => #[0xfd00df50191a,0xfb00dd4f191a,0xf400d94f1919,0xed00d54f1918,0xe700d04f1917,0xe500ce4e1917,0xde00ca4e1916,0xd700c54e1915,0xd500c34d1915,0xce00be4d1914,0xc600b74c1913,0xc700b84c1a13,0xc000b34c1a12,0xb700ab4b1a11,0xae00a44a1a10,0xa7009e4a1a0f,0x9e0096491a0e,0x970090491a0d,0x8d0088481a0c,0x84007f471a0b,0x790075461a0a,0x73006f461a09,0x6f006c451a09,0x680066451a08,0x620060451a07,0x5e005b441b07,0x570055441b06,0x4b004a431b05,0x3d003d421b04,0x370036421b03,0x2e002e411b03,0x270026411b02,0x200020411b01,0x401b00,0x3f1b00,0x3e1b00,0x3e1b01,0x3d1b02,0x3c1b03,0x3c1b04,0x3b1b05,0x400033a1b06,0xc0008391b07,0x12000d391b08,0x180012381b09,0x1f0016381c09,0x24001a371c0a,0x28001e371c0b,0x2d0021361c0c,0x310028361c0d,0x34002f351c0e,0x46003f351c0f,0x4c0044341c10,0x5a0052341c11,0x67005d341c12,0x600057331c12,0x6d0062331c13,0x79006d331c14,0x8f0080331c16,0x990089331c17,0xa30091331c18,0xad009a331c19,0xcb00b3331d1c,0xcf00b6341d1c]
  | 27 => #[0xd800bd341d1d,0xdb00c0351d1d,0xe500c7351d1e,0xe800ca361d1e,0xeb00cc371d1e,0xf300d3371d1f,0xf600d5381d1f,0xf900d8391d1f,0xfc00da3a1d1f,0xf800dc411e1c,0xfa00de421e1c,0xf200d8421e1b,0xec00d4431e1a,0xe400ce431e19,0xe600d0441e19,0xde00ca441e18,0xd600c4441e17,0xd100c0451e16,0xc900ba451e15,0xc200b4451e14,0xba00ae451e13,0xb300a8451e12,0xab00a1451e11,0xa4009b451e10,0x9c0095451e0f,0x95008e451e0e,0x61005f431e08,0x8900792d1d18,0x8400742c1d18,0x90007e2c1d19,0x9700842b1d1a,0x9e00892a1d1b,0xa900932a1d1c,0xa5008f291d1c,0xb00098291d1d,0xb7009d281d1e,0xc200a6281d1f,0xbe00a42d1c1d,0xc100a72e1c1d,0xb7009f2e1c1c,0xbb00a32f1c1c,0xb5009e301c1b,0xaf009a311c1a,0xb3009e321c1a,0xa90096321c19,0xa70095341c18,0xa20091351c17,0x980089351c16,0x9c008d361c16,0x930085361c15,0x970089371c15,0x8d0081371c14,0x920086381c14,0x88007d381c13,0x84007a391c12,0x7e00753a1b11,0x74006c3a1b10,0x7000693b1b0f,0x6600603b1b0e,0x63005d3c1b0d,0x5900543c1b0c,0x60005b3d1b0c,0x5600523d1b0b,0x4a00473e1b09]
  | 28 => #[0x3f003d3e1b08,0x3500333f1b06,0x2900283f1b05,0x3f1b01,0x3f1a01,0x3f1a02,0x3f1a03,0x3e1a03,0x3e1a04,0x1300123e1a05,0x2600243e1a06,0xc000a3d1a06,0x2400223d1a07,0x2400223c1a08,0x3400313c1a09,0x41003e3c1a0a,0x3600333b1a0a,0x4400403b1a0b,0x43003f3b190b,0x4600413a190c,0x52004c3a190d,0x4a004439190d,0x56004f39190e,0x61005a39190f,0x5a005338190f,0x66005d381910,0x5f0056371910,0x6a0061371911,0x6f0064361912,0x740068351913,0x7f0072351914,0x79006c341914,0x840076341915,0x7f0071331915,0x89007a331916,0x840075321916,0x8d007c321817,0x880077311817,0x8e007b301818,0x94007f2f1819,0x9a00842e181a,0xa000882d181b,0x9c00842c181b,0xa6008d2c181c,0xa200892b181c,0xad00912b181d,0xa8008d2a181d,0xa6008a2a171d,0xac008e29171e,0xa8008b28171e,0xb3009328171f,0xb0008f28161f,0xa5008728161e,0x97007b28151d,0x9c007f29151d,0x90007629151c,0x95007a2a151c,0x8a00712a151b,0x8f00762b151b,0x83006d2b151a,0x7700632b1519,0x7a00652c1419,0x6e005a2c1418,0x7400602d1418]
  | 29 => #[0x6700552d1417,0x6100502e1416,0x5200442e1415,0x5a004b2f1415,0x4b003e2f1414,0x540046301414,0x440038301413,0x39002e311312,0x320028321311,0x16000e321310,0x33130f,0x34130e,0x35130d,0x35130c,0x36130c,0x36130b,0x37130a,0x37120a,0x381209,0x391208,0x391207,0x3a1206,0x3b1205,0x3c1205,0x3c1204,0x3c1203,0x3d1202,0x3e1201,0x3e1100,0x3f1100,0x401100,0xd000d401101,0x170017401102,0x2c002b411103,0x330032411104,0x3a0039411105,0x410040421105,0x480045421006,0x4e004b421007,0x550052421008,0x5c0058421009,0x67006243100a,0x6e006743100b,0x75006d43100c,0x7b007243100d,0x810076430f0e,0x88007b430f0f,0x8e0080430f10,0x950084430f11,0x990086420f12,0x9f008b420f13,0xa60090420f14,0xa4008c420e14,0xa8008e410e15,0xaf0092410e16,0xb60096410e17,0xb30094400e17,0xba0098400e18,0xbd00983f0e19,0xc200973f0d1a,0xbe00943e0d1a,0xc500973e0d1b,0xc100953d0d1b,0xc800983d0d1c]
  | 30 => #[0xc500953c0d1c,0xc900963b0d1d,0xc2008d3a0c1d,0xc900903a0c1e,0xc5008e390c1e,0xc2008c380c1e,0xc6008c370c1f,0xc2008a360c1f,0xbe0083360b1f,0xba0080350b1f,0xb7007e340b1f,0xb3007b330b1f,0xaa0071320a1f,0x9e006a310a1e,0x990067300a1e,0x910062300a1d,0x8b005b30091d,0x82005630091c,0x7d00522f091c,0x73004c2f091b,0x6900452f091a,0x5e003e2f0919,0x5700362f0819,0x4a002d2f0818,0x3c00232f0817,0x46002b300817,0x370020300816,0x230011300815,0x100004300715,0x310714,0x310713,0x310712,0x320712,0x320711,0x320710,0x330710,0x33070f,0x34070e,0x34060e,0x35060d,0x36060c,0x36060b,0x37060b,0x37060a,0x380609,0x390608,0x390507,0x3a0507,0x3a0506,0x3b0505,0x3c0504,0x3c0503,0x3d0503,0x3d0502,0x3e0501,0x3e0401,0x3f0400,0x400400,0x200020410401,0x220021410402,0x31002e420403,0x350031420404,0x3b0037430304,0x3f0037430305]
  | 31 => #[0x490040440306,0x4d0040440307,0x560048450308,0x5e004f460309,0x62004f46030a,0x66005547030a,0x6a005547030b,0x6e005547030c,0x6d005b48020c,0x70005b48020d,0x77006049020e,0x7a006049020f,0x7d00654a020f,0x8000654a0210,0x8300654a0211,0x89006a4b0212,0x7a006a4b0112,0x7b006a4b0113,0x7d006f4c0113,0x7e006f4c0114,0x7f006f4c0115,0x8100744d0116,0x8200744d0117,0x7400744d0017,0x7400744d0018,0x7400744d0019,0x7400744d001a,0x7800784e001a,0x7400744d001b,0x7800784e001b,0x7400744d001c,0x7400744d001d,0x7400744d001e,0x6f006f4c001e,0x4f004f46001f,0x7900223f0218,0x7400213e0218,0x7000213e0217,0x6b00213e0216,0x6500213d0216,0x6000203d0215,0x5b00203d0214,0x66002f3d0314,0x59002b3c0313,0x5300293c0312,0x4c00273c0311,0x4500253c0310,0x3d00223c030f,0x35001d3c030e,0x2b00183c030d,0x3300213c040d,0x28001a3c040c,0x1b00103c040b,0x3c040a,0x3c0409,0x3c0408,0x3c0407,0x3d0506,0x3d0505,0x3d0504,0x3e0503,0x3e0502,0x3f0500,0x3f0900]
  | 32 => #[0x400900,0xc000b400901,0x150014400902,0x2a0028410903,0x30002e410904,0x3d003b420905,0x440041420a06,0x50004b430a07,0x550050430a08,0x600059440a09,0x66005d440a0a,0x6f0065450a0b,0x750069450a0c,0x79006c460a0c,0x7e006f460a0d,0x800072460b0d,0x890079470b0e,0x8e007c470b0f,0x91007f480b0f,0x970082480b10,0x9f0087490b11,0xa50089490b12,0xa7008b4a0b12,0xad008e4a0b13,0xaf00924a0c13,0xb700974b0c14,0xbf009a4c0c15,0xc5009c4c0c16,0xc7009e4d0c16,0xcf00a04e0c17,0xd600a24f0c18,0xdf00ab4f0d19,0xe600ad500d1a,0xee00ae510d1b,0xf500b0520d1c,0xfb00b0520d1d,0x10000b9530e1d,0x10500ba530e1e,0x10700ba540e1e,0x10d00ba540e1f,0x11000c3540f1f,0x11200ca54101f,0x11100ca53101f,0x10b00c953101e,0x10900c852101e,0x10300c752101d,0x10100c651101d,0x10400cc51111d,0xfe00ca51111c,0xfc00c950111c,0xf400c54f111b,0xed00c34f111a,0xec00c24e111a,0xe500bf4e1119,0xe300bd4d1119,0xe500c14d1219,0xdf00be4d1218,0xdd00bc4c1218,0xd600b94c1217,0xd400b74b1217,0xce00b44b1216,0xc500ae4a1215,0xbd00a8491214,0xb600a3491213]
  | 33 => #[0xb400a1481213,0xad009d481212,0xac009c471312,0xa50097471311,0x9c0090461310,0x96008b46130f,0x93008845130f,0x8c008245130e,0x85007d45130d,0x82007a44130d,0x7b007444130c,0x71006b43130b,0x6a006543130a,0x630060431409,0x580055421408,0x51004e421407,0x430041411406,0x3c003a411405,0x340033411404,0x2b002a401404,0x220021401403,0x180018401402,0xd000d401401,0x401500,0x3f1500,0x3f1501,0x3f1502,0x3e1503,0x3e1504,0xd000c3e1505,0x2200203e1506,0x2f002d3e1507,0x3c00393e1608,0x4600433e1609,0x50004c3e160a,0x5900543e160b,0x62005c3e160c,0x6b00643e160d,0x73006c3e160e,0x7c00733e160f,0x89007f3f1610,0x9100853f1611,0x9a008d3f1712,0x9e0091401712,0xa60098401713,0xad009e401714,0xb700a6411715,0xbf00ab411716,0xc900b3421717,0xd200ba431718,0xda00bf431719,0xdc00c1441719,0xdd00c4441819,0xe500c944181a,0xe700ca45181a,0xee00cf45181b,0xf000d146181b,0xf700d646181c,0xf900d747181c,0x10100db47181d,0x10200dd48181d,0x10400de49181d,0x10b00e249181e,0x10d00e44a181e]
  | 34 => #[0x10f00e74a191e,0x11800ec4b191f,0x11a00ee4c191f,0x11b00ef4d191f,0x11d00f04e191f,0x11e00f14f191f,0x11700ee4f191e,0x11900f14f1a1e,0x11b00f2501a1e,0x11400ee501a1d,0x10c00ea501a1c,0x10500e6501a1b,0xfe00e1501a1a,0xfd00e04f1a1a,0xf600db4f1a19,0xf700de4f1b19,0xf000d94f1b18,0xe900d44f1b17,0xe700d24e1b17,0xe000cd4e1b16,0xd900c84e1b15,0xd700c64d1b15,0xd100c14d1b14,0xc800ba4c1b13,0xc100b44c1b12,0xb800ad4b1b11,0xae00a54a1b10,0xa8009f4a1b0f,0x9e0097491b0e,0x980091491b0d,0x8e0088481b0c,0x84007f471b0b,0x850080471c0b,0x7a0077461c0a,0x740071461c09,0x70006d451c09,0x690066451c08,0x620060451c07,0x5e005c441c07,0x570056441c06,0x4b004a431c05,0x3e003d421c04,0x370036421c03,0x2e002e411c03,0x270026411c02,0x200020411c01,0x3e1c00,0x3e1c01,0x3d1c02,0x3c1c03,0x3c1c04,0x100013b1c05,0xa00073a1c06,0x12000d391c07,0x1f0017391d08,0x25001b381d09,0x2a001f371d0a,0x2e0022371d0b,0x330026361d0c,0x36002a361d0d,0x3a0031351d0e,0x470041351d0f,0x4e0046341d10,0x5c0053341d11]
  | 35 => #[0x69005f341d12,0x620059331d12,0x6e0064331d13,0x7a006f331d14,0x850079331d15,0x900082331d16,0x9b008b331d17,0xe900cc361e1e,0xec00cf371e1e,0xf500d5371e1f,0xf800d8381e1f,0xfb00da391e1f,0xfe00dd3a1e1f,0x10100df3b1e1f,0x10300e23c1e1f,0x10600e43d1e1f,0x10100e13e1e1e,0x10300e33f1e1e,0xfb00de3f1e1d,0xfe00e0401e1d,0x10000e2411e1d,0x180012391d07,0x1f0017381d08,0x2e0022361d0b,0x330026351d0c,0x360028351d0d,0x360028341d0d,0x3a002b341d0e,0x3d0037341d0f,0x3d002e331d0f,0x45003d331d10,0x400033321d10,0x4c0044321d11,0x53004a311d12,0x610057311d13,0x5a0050301d13,0x68005d301d14,0x6100562f1d14,0x6f00632f1d15,0x7600682e1d16,0x8200732e1d17,0x7d006e2d1d17,0xae0095291c1d,0xb5009a281c1e,0xc000a3281c1f,0xc400a6291c1f,0xc700aa2a1c1f,0xc100a52b1c1e,0xc400a92c1c1e,0xc200a62c1b1e,0xbc00a12d1b1d,0xbf00a52e1b1d,0xb5009d2e1b1c,0xb900a02f1b1c,0xb3009c301b1b,0xad0098311b1a,0xb1009b321b1a,0xa70093321b19,0xa0008f351b17,0x960087351b16,0x9b008b361b16,0x910083361b15,0x960088371b15,0x8b007d371a14]
  | 36 => #[0x8f0082381a14,0x86007a381a13,0x810076391a12,0x7d00733a1a11,0x73006b3a1a10,0x6f00683b1a0f,0x65005f3b1a0e,0x62005c3c1a0d,0x5800533c1a0c,0x5f005a3d1a0c,0x5500513d1a0b,0x4b00473d1a0a,0x4900463e1a09,0x3e003b3e1908,0x3200303e1907,0x3400323f1906,0x2800273f1905,0x1b001a3f1904,0x3f1903,0x3f1902,0x3f1901,0x3e1803,0x3e1804,0x1100103e1805,0x2400233e1806,0x600043d1806,0x2200203d1807,0x22001f3c1808,0x32002f3c1809,0x3f003c3c180a,0x3400303b180a,0x42003d3b180b,0x4500403a180c,0x51004b3a180d,0x48004239180d,0x55004e39180e,0x60005839180f,0x57004f38170f,0x63005a381710,0x5c0053371710,0x67005d371711,0x6c0060361712,0x700064351713,0x7b006d351714,0x760068341714,0x800071341715,0x7b006c331715,0x860075331716,0x800070321716,0x8b0079321717,0x860074311717,0x840072311617,0x890076301618,0x8f007a2f1619,0x95007e2e161a,0x9b00822d161b,0x96007e2c161b,0xa100862c161c,0x9d00822b161c,0xa7008b2b161d,0xa300872a161d,0xa000832a151d,0xa7008729151e,0xa2008328151e]
  | 37 => #[0xad008b28151f,0xaa008728141f,0x9f007f28141e,0x9c007b28131e,0x90007328131d,0x95007729131d,0x8a006e29131c,0x8f00732a131c,0x84006a2a131b,0x86006b2b121b,0x7a00612b121a,0x6e00572b1219,0x74005d2c1219,0x6700532c1218,0x6e00592d1218,0x61004e2d1217,0x5a00492e1216,0x4b003c2e1215,0x5400442f1215,0x4000322f1114,0x4a003b301114,0x39002c301113,0x310026311112,0x2a001f321111,0x321110,0x33110f,0x34110e,0x34100e,0x35100d,0x35100c,0x36100c,0x36100b,0x37100a,0x381009,0x391008,0x391007,0x3a1006,0x3a0f06,0x3b0f05,0x3c0f05,0x3c0f04,0x3c0f03,0x3d0f02,0x3e0f01,0x3e0f00,0x3f0f00,0x400f00,0x400e00,0xc000c400e01,0x170016400e02,0x2b002a410e03,0x320031410e04,0x390037410e05,0x40003e420e05,0x470044420e06,0x4d004a420e07,0x540050420e08,0x5a0054420d09,0x65005e430d0a,0x6b0063430d0b,0x710068430d0c,0x78006d430d0d,0x7e0072430d0e,0x850076430d0f]
  | 38 => #[0x8b007b430d10,0x890078430c10,0x90007c430c11,0x93007d420c12,0x9a0081420c13,0xa00085420c14,0xa40086410c15,0xaa0089410c16,0xa80084410b16,0xae0087410b17,0xac0085400b17,0xb20088400b18,0xb500883f0b19,0xbb008a3f0b1a,0xb800883e0b1a,0xbb00833e0a1b,0xb700813d0a1b,0xbe00833d0a1c,0xba00813c0a1c,0xbd00813b0a1d,0xba007f3a0a1d,0xc100813a0a1e,0xbc00793a091e,0xb8007739091e,0xb5007538091e,0xb8007537091f,0xb4007336091f,0xae006936081f,0xab006735081f,0xa7006534081f,0xa3006333081f,0x97005632071f,0x8b005031071e,0x86004d30071e,0x7e004930071d,0x75003f30061d,0x6c003b30061c,0x6600372f061c,0x5c00312f061b,0x51002b2f061a,0x4500232f0619,0x3700172f0519,0x26000d2f0518,0x2f0517,0x21000b300517,0x300516,0x300515,0x300415,0x310414,0x310413,0x310412,0x320412,0x320411,0x320410,0x330410,0x33030f,0x34030e,0x35030d,0x36030c,0x36030b,0x37030b,0x37030a,0x380309,0x390308]
  | 39 => #[0x390207,0x3a0207,0x3a0206,0x3b0205,0x3c0204,0x3c0203,0x3d0203,0x3d0202,0x3e0101,0x3f0100,0x400100,0x200020410101,0x200020410102,0x2e002d420103,0x31002d420104,0x370037430004,0x370037430005,0x400040440006,0x400040440007,0x480048450008,0x4f004f460009,0x4f004f46000a,0x55005547000a,0x55005547000b,0x55005547000c,0x5b005b48000c,0x5b005b48000d,0x60006049000e,0x60006049000f,0x6500654a000f,0x6500654a0010,0x6500654a0011,0x6a006a4b0012,0x6a006a4b0013,0x6f006f4c0013,0x6f006f4c0014,0x6f006f4c0015,0x7400744d0016,0xa600654a021f,0xa5006049021f,0xa3005b48021f,0xa2005547021f,0xad004845031e,0xab004044031e,0xa7004044031d,0xa5003743031d,0x9f003242031c,0xaa004142041c,0xa3004141041b,0x9c004140041a,0x970041400419,0x9300413f0419,0x95004e3f0518,0x90004d3e0518,0x8b004d3e0517,0x85004c3e0516,0x80004a3d0516,0x7a00493d0515,0x7400473d0514,0x7900513d0614,0x6c004a3c0613,0x6500473c0612,0x5e00433c0611,0x57003f3c0610]
  | 40 => #[0x4f003a3c060f,0x4a003a3c070e,0x4100333c070d,0x37002c3c070c,0x2c00223c070b,0x1e00163c070a,0x3c0709,0x3c0708,0x3c0707,0x3d0806,0x3d0805,0x3d0804,0x3e0803,0x3e0802,0x3f0800,0x3f0c00,0x400c00,0xc000c400c01,0x160016400c02,0x2b002a410c03,0x3f003d420c05,0x450043420c06,0x52004e430d07,0x580054430d08,0x63005d440d09,0x690062440d0a,0x73006b450d0b,0x79006f450d0c,0x7c0072460d0c,0x820077460d0d,0x8b007e470d0e,0x960087480e0f,0x9b008b480e10,0xa40091490e11,0xaa0095490e12,0xad00974a0e12,0xb3009a4a0e13,0xbb009f4b0e14,0xc300a44c0e15,0xc500a84c0f15,0xcb00ab4c0f16,0xcd00ad4d0f16,0xd300af4d0f17,0xd500b14e0f17,0xdb00b34e0f18,0xdd00b54f0f18,0xe300b74f0f19,0xeb00ba500f1a,0xed00bf50101a,0xf500c251101b,0xfd00c552101c,0x10500c753101d,0x10d00cf53111e,0x10f00d054111e,0x11500d154111f,0x11800d754121f,0x11600d753121f,0x11000d553121e,0x11200da53131e,0x11000d952131e,0x10a00d752131d,0x10800d651131d,0x10200d351131c,0x10000d250131c]
  | 41 => #[0xf800ce4f131b,0xf100cb4f131a,0xf100cd4e141a,0xeb00ca4e1419,0xe900c84d1419,0xe200c54d1418,0xe000c34c1418,0xda00bf4c1417,0xd800bd4b1417,0xd100b94b1416,0xc800b34a1415,0xbf00ac491414,0xc100ae491514,0xba00aa491513,0xb800a7481513,0xb100a2481512,0xaf00a0471512,0xa8009b471511,0x9e0093461510,0x98008d46150f,0x95008b45150f,0x8e008545150e,0x87007f45150d,0x84007c44150d,0x7d007644150c,0x7e007744160c,0x73006e43160b,0x6c006743160a,0x650061431609,0x590056421608,0x52004f421607,0x440043411606,0x3c003b411605,0x350034411604,0x2c002b401604,0x220022401603,0xe000d401701,0x401700,0x3f1700,0x3f1701,0x3f1702,0x3e1703,0x3e1704,0x10000f3e1705,0x2300223e1706,0x31002f3e1707,0x3d003b3e1808,0x4800443e1809,0x52004e3e180a,0x5b00563e180b,0x64005f3e180c,0x6d00663e180d,0x75006e3e180e,0x7e00763e180f,0x8b00813f1810,0x9300883f1811,0x9b008f3f1812,0x9f0093401812,0xa8009b401913,0xb000a1401914,0xba00aa411915,0xc200af411916,0xcc00b7421917,0xd500bf431918]
  | 42 => #[0xdd00c4431919,0xdf00c6441919,0xe600cb44191a,0xe800cd45191a,0xf000d245191b,0xf200d446191b,0xfb00db461a1c,0xfd00dd471a1c,0x10400e1471a1d,0x10600e3481a1d,0x10800e4491a1d,0x10f00e9491a1e,0x11100ea4a1a1e,0x11a00ef4b1a1f,0x11b00f14c1a1f,0x11d00f24d1a1f,0x11f00f54d1b1f,0x12000f64e1b1f,0x12200f84f1b1f,0x11b00f44f1b1e,0x11c00f5501b1e,0x11500f1501b1d,0x10e00ed501b1c,0x10700e8501b1b,0x10800eb501c1b,0x10100e6501c1a,0xff00e44f1c1a,0xf800e04f1c19,0xf100db4f1c18,0xea00d64f1c17,0xe800d44e1c17,0xe100cf4e1c16,0xda00ca4e1c15,0xd800c84d1c15,0xd200c24d1c14,0xc800bb4c1c13,0xc200b64c1c12,0xb800ae4b1c11,0xaf00a64a1c10,0xa800a04a1c0f,0x9f0098491c0e,0x980092491c0d,0x8f0089481c0c,0x8f008a481d0c,0x850081471d0b,0x7b0077461d0a,0x740071461d09,0x70006d451d09,0x690067451d08,0x630061451d07,0x5e005c441d07,0x570056441d06,0x4b004a431d05,0x370036421d03,0x6a0061341e12,0x63005a331e12,0x700066331e13,0x7c0070331e14,0x87007a331e15,0x920084331e16,0x9c008d331e17,0xba00a6331e1a,0xc400ae331e1b,0xcd00b5331e1c]
  | 43 => #[0xd100b8341e1c,0xda00bf341e1d,0xdd00c2351e1d,0xe600c9351e1e,0x380029331c0f,0x43003b331c10,0x3b0031321c10,0x4a0042321c11,0x510048311c12,0x600055311c13,0x58004e301c13,0x66005b301c14,0x5f00542f1c14,0x6d00612f1c15,0x7400662e1c16,0x8000712e1c17,0x7b006c2d1c17,0x8700772d1c18,0x8200722c1c18,0x8e007c2c1c19,0x9500812b1c1a,0x9c00872a1c1b,0xa700902a1c1c,0xa3008c291c1c,0xbd00a0281b1f,0xc100a3291b1f,0xc500a72a1b1f,0xc300a42a1a1f,0xbc009f2b1a1e,0xc000a32c1a1e,0xb9009e2d1a1d,0xbd00a22e1a1d,0xb3009a2e1a1c,0xb7009e2f1a1c,0xb10099301a1b,0xab0095311a1a,0xad009732191a,0xa3008f321919,0xa70093331919,0x9e008b331918,0xa2008f341918,0x9d008b351917,0x930083351916,0x980087361916,0x8e007f361915,0x930084371915,0x89007c371914,0x8e0080381914,0x840078381913,0x800075391912,0x7c00723a1911,0x7200693a1910,0x7100683a1810,0x6d00653b180f,0x63005c3b180e,0x60005a3c180d,0x5600503c180c,0x5d00583d180c,0x53004f3d180b,0x4900453d180a,0x3200303e1807,0x3300313f1806,0x2800273f1805,0x1a00193f1704]
  | 44 => #[0x3f1703,0xe000d3e1605,0x2300213e1606,0x3d1606,0x20001e3d1607,0x1f001c3c1608,0x30002d3c1609,0x3d00393c160a,0x31002e3b160a,0x3f003b3b160b,0x42003d3a160c,0x4e00483a160d,0x45003f39160d,0x52004b39160e,0x5d005539160f,0x54004c38150f,0x5f0056381510,0x58004f371510,0x640059371511,0x68005c361512,0x6d0060351513,0x770069351514,0x720063341514,0x7c006c341515,0x770067331515,0x810070331516,0x7c006b321516,0x840071321417,0x7f006c311417,0x840070301418,0x8a00742f1419,0x9000772e141a,0x96007b2d141b,0x9100772c141b,0x9c007f2c141c,0x99007b2c131c,0x9400772b131c,0x9e007f2b131d,0x9a007b2a131d,0xa0007f29131e,0xa6008328131f,0xa3007f28121f,0x9f007a28111f,0x94007228111e,0x89006a28111d,0x8e006e29111d,0x7f006129101c,0x8400662a101c,0x79005d2a101b,0x7e00622b101b,0x7300592b101a,0x66004e2b1019,0x6c00552c1019,0x5b00452c0f18,0x62004c2d0f18,0x5500412d0f17,0x4f003c2e0f16,0x3e002e2e0f15,0x4800372f0f15,0x3700282f0f14,0x420032300f14,0x2f0022300f13,0x200015310e12,0x15000c320e11]
  | 45 => #[0x320e10,0x330e0f,0x340e0e,0x350e0d,0x350e0c,0x360e0c,0x360d0b,0x370d0a,0x380d09,0x390d08,0x390d07,0x3a0d06,0x3b0d05,0x3c0d05,0x3c0d04,0x3c0c03,0x3d0c02,0x3e0c01,0x3e0c00,0x2a0029410b03,0x31002f410b04,0x370035410b05,0x3f003c420b05,0x450042420b06,0x4b0047420b07,0x51004c420b08,0x580051420b09,0x610059430a0a,0x67005d430a0b,0x6d0062430a0c,0x730066430a0d,0x79006a430a0e,0x80006d430a0f,0x860071430a10,0x8c0074430a11,0x890070430911,0x8c0070420912,0x920073420913,0x980075420914,0x9c0075410915,0xa20078410916,0x9e0070410816,0xa40071410817,0xa20070400817,0xa80071400818,0xaa00713f0819,0xb000723f081a,0xac00703e081a,0xad00673e071b,0xa900663d071b,0xaf00673d071c,0xac00653c071c,0xae00653b071d,0xaa00633a071d,0xb000643a071e,0xaa00593a061e,0xa6005839061e,0xa2005638061e,0xa4005637061f,0xa0005436061f,0x98004836051f,0x94004635051f,0x8f004434051f,0x8b004233051f]
  | 46 => #[0x7b003332041f,0x6e002e31041e,0x68002b30041e,0x5f002830041d,0x4e001a30031d,0x44001630031c,0x3a00112f031c,0x2c000b2f031b,0x1700032f031a,0x2f0319,0x2f0219,0x2f0218,0x2f0217,0x300217,0x300216,0x300215,0x300115,0x310114,0x310113,0x310112,0x320112,0x320111,0x320110,0x330110,0x33000f,0x34000e,0x35000d,0x36000c,0x36000b,0x37000b,0x37000a,0x380009,0x390008,0x390007,0x3a0007,0x3a0006,0x3b0005,0x3c0004,0x3c0003,0x3d0003,0x3d0002,0x200020410001,0x200020410002,0x2d002d420003,0x2d002d420004,0x9b00744d0217,0x9d00744d0218,0x9f00744d0219,0xa200744d021a,0xa300784e021a,0xa400744d021b,0xb600744d031c,0xb900744d031d,0xbb00744d031e,0xba006f4c031e,0xcf00654a051f,0xce006049051f,0xcc005b48051f,0xca005547051f,0xd0005e46061f,0xcb005e46061e,0xc9005e45061e,0xc7005e44061e,0xc2005e44061d]
  | 47 => #[0xc0005e43061d,0xc6006b43071d,0xbe006b42071c,0xb7006a41071b,0xaf006940071a,0xa90068400719,0xa500673f0719,0xa4006f3f0818,0xa0006d3e0818,0x99006b3e0817,0x9300693e0816,0x8e00663d0816,0x8800633d0815,0x8100603d0814,0x8400663d0914,0x78005e3c0913,0x7100593c0912,0x6900543c0911,0x61004f3c0910,0x5900493c090f,0x5300463c0a0e,0x4a003f3c0a0d,0x4000373c0a0c,0x35002e3c0a0b,0x2900223c0a0a,0x1800133c0a09,0x3c0a08,0x3c0a07,0x3d0b06,0x3d0b05,0x3d0b04,0x3e0b03,0x3e0b02,0x3f0b00,0x3f0e00,0xd000c400f01,0x41003f420f05,0x530050430f07,0x64005f440f09,0x6b006644100a,0x76006f45100b,0x7c007445100c,0x7f007746100c,0x86007c46100d,0x8f008447100e,0x95008847100f,0x98008b48100f,0x9e008f481010,0xa80098491111,0xaf009d491112,0xb1009f4a1112,0xb700a34a1113,0xc000a94b1114,0xc800af4c1115,0xce00b24c1116,0xd100b44d1116,0xd700b74d1117,0xdb00bc4e1217,0xe100c04e1218,0xe300c14f1218,0xe900c44f1219,0xf100c950121a,0xf900cc51121b,0x10100d052121c]
  | 48 => #[0x10400d552131c,0x10c00d853131d,0x11400db54131e,0x11a00dd54131f,0x11c00e254141f,0x11b00e153141f,0x11d00e653151f,0x11600e453151e,0x11500e252151e,0x10e00e052151d,0x10c00df51151d,0x10600dc51151c,0x10600de50161c,0xfd00d94f161b,0xf700d54f161a,0xf500d44e161a,0xee00d04e1619,0xec00ce4d1619,0xe500ca4d1618,0xe300c84c1618,0xdd00c44c1617,0xdb00c24b1617,0xd400be4b1616,0xcb00b74a1615,0xcc00b94a1715,0xc300b2491714,0xbc00ad491713,0xba00ab481713,0xb300a6481712,0xb100a3471712,0xaa009e471711,0xa00096461710,0x99009046170f,0x97008d45170f,0x90008745170e,0x89008245170d,0x85007e44170d,0x7e007844170c,0x7f007944180c,0x74006f43180b,0x6d006943180a,0x660062431809,0x5a0057421808,0x520050421807,0x450043411806,0x3d003c411805,0x350034411804,0x2c002c401804,0x230022401803,0x190018401802,0xe000e401801,0x3e1903,0x3e1904,0x1200113e1905,0x2500233e1906,0x4800453e1909,0x52004e3e190a,0x5c00573e190b,0x6600613e1a0c,0x6f00693e1a0d,0x7700703e1a0e,0x8000783e1a0f,0x8d00843f1a10,0x95008b3f1a11]
  | 49 => #[0x9d00923f1a12,0xa20096401a12,0xa9009c401a13,0xb100a3401a14,0xbb00ab411a15,0xc300b1411a16,0xcd00b9421a17,0xce00bb421b17,0xd800c3431b18,0xe000c9431b19,0xe200ca441b19,0xe900d0441b1a,0xeb00d2451b1a,0xf300d7451b1b,0xf500d8461b1b,0xfc00de461b1c,0xfe00df471b1c,0x10600e4471b1d,0x10800e5481b1d,0x10900e7491b1d,0x11100eb491b1e,0x11200ed4a1b1e,0x11c00f34b1b1f,0x11d00f54b1c1f,0x11f00f74c1c1f,0x12100f84d1c1f,0x12200f94e1c1f,0x12400fb4f1c1f,0x11c00f64f1c1e,0x11e00f8501c1e,0x11700f4501c1d,0x10f00ef501c1c,0x11100f1501d1c,0x10a00ed501d1b,0x10300e8501d1a,0x10100e64f1d1a,0xfa00e24f1d19,0xf200dd4f1d18,0xeb00d74f1d17,0xe900d64e1d17,0xe200d04e1d16,0xdb00cb4e1d15,0xd900c94d1d15,0xd200c44d1d14,0xc900bc4c1d13,0xc200b74c1d12,0xb900af4b1d11,0xb000a74a1d10,0xa900a14a1d0f,0xa00099491d0e,0x990093491d0d,0x340027371e0b,0x3c002d361e0d,0x400032351e0e,0x490043351e0f,0x4f0048341e10,0x5d0055341e11,0x3b1c04,0x190012391c08,0x190012381c08,0x28001e361c0b,0x2d0021351c0c,0x310024351c0d,0x310024341c0d]
  | 50 => #[0x2e0021341b0e,0x390033341b0f,0x320026331b0f,0x410039331b10,0x35002e321b10,0x48003f321b11,0x4f0046311b12,0x5e0053311b13,0x56004c301b13,0x640059301b14,0x5d00522f1b14,0x6b005e2f1b15,0x7200642e1b16,0x7e006f2e1b17,0x7900692d1b17,0x8500742d1b18,0x80006f2c1b18,0x8c00792c1b19,0x93007f2b1b1a,0x9700812a1a1b,0xa2008b2a1a1c,0x9e0086291a1c,0xa90090291a1d,0xc000a12a191f,0xbd00a02c191e,0xb500992d181d,0xb9009c2e181d,0xaf00942e181c,0xb300982f181c,0xad009430181b,0xa7009031181a,0xab009432181a,0xa1008c321819,0xa60090331819,0x9c0088331818,0xa0008c341818,0x990086351717,0x8f007f351716,0x940083361716,0x8a007b361715,0x8f0080371715,0x860078371714,0x8b007c381714,0x810074381713,0x7d0071391712,0x79006e3a1711,0x6f00663a1710,0x6c00633b170f,0x6a00623b160f,0x6100593b160e,0x5e00573c160d,0x54004e3c160c,0x5b00553d160c,0x51004d3d160b,0x4700433d160a,0x30002e3e1607,0x3200303f1606,0x2700253f1605,0x1800183f1504,0x3f1503,0x3e1403,0x3e1404,0xb000a3e1405,0x21001f3e1406]
  | 51 => #[0x3d1406,0x1d001b3d1407,0x1c00193c1408,0x2d002a3c1409,0x3b00373c140a,0x2f002a3b140a,0x3d00383b140b,0x3f00393a140c,0x4a00433a130d,0x40003939130d,0x4d004539130e,0x58004f39130f,0x50004738130f,0x5c0052381310,0x54004a371310,0x600054371311,0x640057361312,0x68005b351313,0x730064351314,0x6d005e341314,0x750064341215,0x70005e331215,0x7a0067331216,0x750062321216,0x7f006b321217,0x7a0065311217,0x7f0069301218,0x84006d2f1219,0x8a00702e121a,0x8c00702d111b,0x87006b2c111b,0x9200732c111c,0x8d006f2b111c,0x9800772b111d,0x9300732a111d,0x99007629111e,0x95007129101e,0x90006d28101e,0x9b007528101f,0x97006f280f1f,0x8c0068280f1e,0x870062280e1e,0x7c005a280e1d,0x81005f290e1d,0x760056290e1c,0x7c005b2a0e1c,0x6b004d2a0d1b,0x7100522b0d1b,0x6500492b0d1a,0x58003e2b0d19,0x5f00452c0d19,0x51003a2c0d18,0x5900412d0d18,0x4b00362d0d17,0x3f002b2e0c16,0x2b001a2e0c15,0x3800262f0c15,0x2200142f0c14,0x320022300c14,0x17000b300c13,0x310c12,0x320c11,0x320b10,0x330b0f]
  | 52 => #[0x340b0e,0x350b0d,0x350b0c,0x360b0c,0x360b0b,0x370b0a,0x370a0a,0x380a09,0x390a08,0x390a07,0x3a0a06,0x3b0a05,0x3c0a05,0x3c0a04,0x3c0a03,0x3d0a02,0x3d0902,0x3e0901,0x3e0900,0x290028410803,0x2f002d410804,0x350033410805,0x3d003a420805,0x42003f420806,0x480043420807,0x4e0048420808,0x54004c420809,0x5d005143070a,0x63005543070b,0x68005843070c,0x6e005a43070d,0x73005d43070e,0x79005f43070f,0x7f0061430710,0x840063430711,0x81005a430611,0x83005a420612,0x89005b420613,0x8e005b420614,0x91005b410615,0x96005c410616,0x91004f410516,0x96004f410517,0x93004f400517,0x99004f400518,0x9a004f3f0519,0x9f004f3f051a,0x9b004e3e051a,0x9900413e041b,0x9500403d041b,0x9a00403d041c,0x96003f3c041c,0x97003f3b041d,0x8700303a031d,0x8c00303a031e,0x88002f39031e,0x84002e38031e,0x84002e37031f,0x80002c36031f,0x6e001d36021f,0x68001c35021f,0x63001a34021f,0x5d001833021f,0x30000632011f]
  | 53 => #[0x13000131011e,0x30011e,0x30011d,0x30001d,0x30001c,0x2f001c,0x2f001b,0x2f001a,0x2f0019,0x2f0018,0x2f0017,0x300017,0x300016,0x300015,0x310014,0x310013,0x310012,0x320012,0x320011,0x320010,0x330010,0x3a0037430204,0x3e0037430205,0x470040440206,0x4b0040440207,0x530048450208,0x5b004f460209,0x5f004f46020a,0x63005547020a,0x71005b48030c,0x75005b48030d,0x7c006049030e,0x80006049030f,0x8300654a030f,0x8700654a0310,0x8a00654a0311,0x91006a4b0312,0x9a006a4b0413,0xa4006f4c0415,0xb400744d0517,0xb900744d0518,0xbd00744d0519,0xc100744d051a,0xc300784e051a,0xc500744d051b,0xd400744d061d,0xd800744d061e,0xdf00744d071e,0xdd006f4c071e,0xe0006c4b071f,0xde006c4a071f,0xe400794a081f,0xe2007949081f,0xe0007948081f,0xde007947081f,0xe1008446091f,0xdc008446091e,0xda008445091e,0xd8008344091e,0xd2008344091d,0xd0008243091d,0xd4008c430a1d,0xcc008a420a1c,0xc40088410a1b]
  | 54 => #[0xbb0085400a1a,0xb50083400a19,0xb100813f0a19,0xae00853f0b18,0xaa00823e0b18,0xa4007f3e0b17,0x9d007c3e0b16,0x9900783d0b16,0x9100743d0b15,0x8a00703d0b14,0x8d00743d0c14,0x81006b3c0c13,0x7900663c0c12,0x7100603c0c11,0x69005a3c0c10,0x6000533c0c0f,0x58004c3c0c0e,0x4f00453c0c0d,0x5000473c0d0d,0x47003f3c0d0c,0x3c00353c0d0b,0x30002a3c0d0a,0x21001c3c0d09,0x3c0d08,0x3c0d07,0x3d0d06,0x3d0e05,0x3d0e04,0x3e0e02,0x3e0e01]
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
  k < 3486 ∧ s.x=t.x ∧ s.y=t.y ∧ s.prod=t.prod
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
theorem validCert_3456 : ∀ i : Fin 30, validPacked (3456+i.val) := by decide +kernel

set_option maxHeartbeats 0 in
theorem validCert (i : ℕ) (hi : i < 3486) : validPacked i := by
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
  have hh := validCert_3456 ⟨i-3456,by omega⟩
  convert hh using 1 <;> simp <;> omega

def localPhase0 : Phase := ⟨146,73,0,32⟩
def refs0 : Array ℕ := #[0xb000a00090009000800070007000600050005000400030002000200010000,0x190018001700160015001400140013001200110010000f000e000d000c000b,0x230023002300220022002100200020001f001e001d001c001b001b001a001a,0x2b002a002a0029002900290028002800280027002600250025002400240024,0x2d002d002d002d002d002d002d002c002c002c002c002c002c002c002c002c,0x360035003500340033003300320032003100310030002f002f002f002e002e,0x41004100400040003f003e003d003c003b003b003a00390039003800370037,0x4f004e004d004c004b004a0049004800470047004600450044004300420042,0x5b005a005a0059005800570056005500550054005300530052005100510050,0x6500640064006300620062006100600060005f005e005e005d005d005c005c,0x6f006e006e006d006d006c006b006b006a006a006900680068006700660066,0x78007800770076007600750075007500740074007300730072007200710070,0x83008200820081008000800080007f007e007d007d007c007b007b007a0079,0x87008700870087008600860086008600850085008500840084008400830083,0x8d008d008c008c008c008c008b008b008b008a008a008a0089008800880088,0x970096009500940093009300920092009200910090008f008f008f008e008d,0xa100a000a0009f009e009e009d009d009c009c009b009b009a009a00990098,0xae00ad00ac00ab00ab00aa00a900a800a700a600a500a400a300a300a200a2,0xb900b900b800b800b700b600b500b500b400b300b200b200b100b100b000af,0xc400c300c200c200c100c100c000bf00bf00be00bd00bd00bc00bc00bb00ba,0xcd00cc00cc00cb00cb00ca00ca00c900c900c800c800c700c700c600c500c4,0xd500d400d400d300d300d200d200d100d000cf00cf00cf00ce00ce00cd00cd,0xdc00db00db00da00da00da00d900d900d900d800d800d700d600d600d600d5,0xe300e300e300e200e100e100e000e000e000df00df00de00de00dd00dc00dc,0xec00ec00eb00eb00ea00e900e800e800e800e700e700e700e600e500e500e4,0xf400f400f300f300f200f200f100f100f000ef00ef00ee00ee00ed00ed00ec,0x10000ff00fe00fd00fc00fc00fb00fa00f900f900f800f800f700f600f600f5,0x10d010c010b010a010901090108010701060106010501040103010201010101,0x11c011b011a01190118011701160115011401140113011201110110010f010e,0x129012801270126012601250125012401230122012101200120011f011e011d,0x13001300130012f012e012e012d012d012d012c012c012c012b012b012a012a,0x132013201320132013201320132013201320131013101310131013101310130,0x137013601360136013501350135013401340134013301330133013301330132,0x1410140013f013e013d013c013c013b013b013b013a013a0139013801370137,0x14c014c014b014a014a01490149014801470146014501440143014201420141,0x1570157015601550155015401530153015201510150014f014f014e014d014d,0x15d015a015b015c015c0106010601060106015c015b015b015a015901590158,0x16b016a016901680167016701660165016401630162016201610160015f015e,0x17901780177017601750174017301720171017101700170016f016e016d016c,0x182018101800180017f017e017e017d017d017d017c017c017b017b017a017a,0x188018801880188018801880188018701870186018501850184018401830183,0x189018901890189018901880188018801880188018801880188018801880188,0x192019101900190018f018e018e018d018d018c018c018b018b018b018a0189,0x19d019c019c019b019b019a0199019801970196019601950195019401930192,0x1a801a701a601a601a501a501a401a301a201a101a001a0019f019f019e019d,0x1b501b401b301b301b201b201b101b001af01af01ae01ad01ac01ab01aa01a9,0x1c201c101c001c001bf01be01be01bd01bc01bc01bb01ba01b901b801b701b6,0x1cc01cc01cb01ca01c901c901c801c801c701c701c601c601c501c401c401c3,0x1d601d601d501d401d401d301d201d101d101d101d001d001cf01ce01cd01cd,0x1de01de01de01de01dd01dd01dc01db01da01da01d901d801d801d801d701d7,0x1e401e401e301e301e301e201e201e201e101e101e101e001e001e001df01df,0x1ec01ec01eb01ea01ea01e901e901e801e701e701e701e701e701e601e501e4,0x1f601f501f401f401f301f301f201f101f001f001ef01ee01ee01ed01ed01ed,0x20202020201020001ff01fe01fd01fd01fc01fc01fb01fa01f901f801f801f7,0x20f020f020e020e020d020c020b020a02090208020702070206020502040203,0x21c021b021a0219021802180217021602160215021402130212021102110210,0x22902290228022702260225022402240223022202210220021f021f021e021d,0x2330232023102300230022f022f022f022e022d022c022c022b022b022a022a,0x23a023a02390239023902380237023702360236023602360235023502350234,0x240023f023f023f023e023e023e023d023d023d023c023b023b023b023a023a,0x249024902490248024802470246024602450245024402440243024302420241,0x25302530252025202510250024f024f024e024d024d024c024b024a024a024a,0x25d025c025b025b025a025a0259025802580257025702560255025502540254,0x266026602650264026302630262026102610260025f025f025e025d]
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

def localPhase1 : Phase := ⟨146,36,32,32⟩
def refs1 : Array ℕ := #[0x272027102700270026f026e026e026d026c026c026b026a0269026902680267,0x2810280027f027f027e027d027c027b027a0279027802770276027502740273,0x28b028b028b028a028a02890289028802870287028602860285028402830282,0x294029302930293029202920291029102910290028f028e028d028c028c028c,0x298029802980298029702970297029602960296029602960295029502950295,0x29f029e029e029e029d029d029d029c029b029b029b029a0299029902980298,0x2a902a802a702a602a502a402a302a302a202a202a202a102a102a102a002a0,0x2b502b502b402b302b202b102b102b002af02ae02ad02ad02ac02ac02ab02aa,0x2c002bf02bf02be02bd02bd02bc02bb02bb02ba02b902b902b802b702b702b6,0x2cb02ca02ca02c902c802c702c602c502c502c402c302c302c202c202c102c1,0x2d602d502d502d402d402d302d202d202d102d002cf02ce02ce02cd02cc02cc,0x2de02de02dd02dc02dc02db02db02db01cd01cd01cc02da02d902d902d802d7,0x2ea02ea02e902e802e702e702e702e602e502e502e402e302e202e102e002df,0x2f002ef02ef02ef02ef02ee02ee02ee02ee02ed02ed02ed02ec02ec02eb02ea,0x2f602f502f402f402f402f302f202f202f202f202f202f202f102f002f002f0,0x2ff02fe02fd02fd02fc02fb02fa02fa02fa02f902f902f802f702f702f602f6,0x30b030a03090308030703070306030503040304030303030302030103000300,0x31803180317031603150314031303130312031103110310030f030e030d030c,0x3240324032303230322032103200320031f031e031d031c031b031b031a0319,0x332033103300330032f032e032d032c032b032a032903280327032703260325,0x33a033903390338033801770177033703370336033603350334033303330332,0x34103400340033f033f033e033e033e033e033d033d033d033c033b033a033a,0x348034703470346034603460345034503450344034403430342034203420341,0x34f034f034f034e034d034d034c034c034c034b034b034a034a034a03490348,0x358035803570357035603550354035403540353035303530352035103510350,0xf400f400f300f300f200f200f100f100f000ef00ef00ee00ee00ed00ed0359,0x36403630362036103600360035f035e035d035d035c035c035b035a035a00f5,0x37203710370036f036e036e036d036c036b036b036a03690368036703660365,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x129012801270126012601250125012401230122012101200120011f011e011d,0x13001300130012f012e012e012d012d012d012c012c012c012b012b012a012a,0x373013301330132013201320132013201320131013101310131013101310130,0x379037803770377037703760376037503740374037403740374037303730373,0x141038203810380037f037f037e037d037c037c037b037b037b037a037a0379,0x383014c014b014a014a01490149014801470146014501440144014201420141,0x38e038e038d038c038c038b038a038a03890388038703860386038503840384,0x39603960395039303930394039403940394039303920392039103900390038f,0x3a303a203a203a103a003a0039f039e039d039c039b039a0399039903980397,0x3ae03ad03ac03ab03ab03aa03aa03a903a803a703a603a603a503a503a403a4,0x3b603b503b503b403b303b203b203b103b103b103b003b003af03af00cb00cb,0x3bd03bc03bb03bb03bb03bb03bb03ba03ba03ba03b903b903b803b703b703b7,0x3be03be03be03be03be03bd03bd03bd03bd03bd03bd03bd03bd03bd03bd03bd,0x3c703c603c503c503c403c303c303c203c203c103c103c003c003c003bf03be,0x3d203d103d103d003d003cf03ce03cd03cc03cb03cb03ca03ca03c903c803c7,0x3df03de03dd03dc03db03da03d903d803d703d603d503d503d403d403d303d2,0x3ee03ed03ec03eb03ea03ea03e903e803e703e603e503e403e303e203e103e0,0x3f803f803f703f703f603f503f503f403f303f303f203f103f103f003ef03ef,0x4030403040204010400040003ff03fe03fd03fd03fc03fc03fb03fa03fa03f9,0x40d040d040c040c040c040b040b040a040a0409040804070406040504040404,0x41604150415041404130413041304120412041104100410040f040f040e040d,0x41d041d041c041b041b041b041a041904190418041804180417041704170416,0x4230423042204220422042104210421042004200420041f041f041e041e041d,0x42e042d042c042c042b042a0429042804270427042704260426042504250424,0x43a043a04390438043704360435043404330432043104300430042f042f042e,0x447044704460446044504440443044204410440043f043f043e043d043c043b,0x45404530453045204510450044f044e044e044d044c044c044b044a04490448,0x4600460045f045e045d045c045b045b045a0459045904580457045704560455,0x467046704660466046604650465046500210021001f04640463046304620461,0x46d046d046c046c046c046b046b046b046a046a046a046a0469046904690468,0x4730473047204720472047104710471047104700470046f046e046e046e046e,0x47c047c047b047a047a04790478047704770477047604760476047504750474,0x48804870486048604850484048304830482048104810480047f047e047e047d,0x4930492049104910490048f048e048d048d048c048c048b048a048a04890489,0x267049e049d049c049b049a0499049904980497049704960495049504940493]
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

def localPhase2 : Phase := ⟨182,37,32,32⟩
def refs2 : Array ℕ := #[0x273027104a204a2026f04a1026e026d04a0026c026b049f0269026902680267,0x4aa04a904a8027f04a7027d027d04a6027b04a5027804a40276027604a30273,0x4b0028b028b04af028a04ae04ae028804ad04ad04ac04ac0285028504ab0283,0x294029302930293029302920291029102910291028f028e028e04b1028c028c,0x298029802980298029802980298029502950295029502950295029502950295,0x4b604b504b504b504b404b404b4029d04b304b304b3029a029a029a04b204b2,0x4bf04bf04be04be04bd04bc04bb04bb04ba04b904b904b804b804b804b704b7,0x4c904c902b402b404c804c704c704c604c504c404c304c304c204c104c002ab,0x2c002bf02bf04ce02bd02bd02bc04cd04cd02ba04cc04cc02b804cb04cb04ca,0x2cb02ca02ca02c902c802c704d004cf04cf02c402c302c302c202c202c102c1,0x4dd04dc04db04da04da04d904d804d704d604d504d404d304d304d204d104d1,0x4e604e604e504e404e404e304e304e304e204e204e104e004df04df04de04dd,0x4f004f004ef04ee04ee04ed04ed02e804ec04ec04eb04ea04ea04e904e804e7,0x4f404f304f304f304f304f204f204f204f202ef02ef02ef02ee02ee04f104f0,0x4f904f804f704f704f704f704f604f604f604f504f504f504f404f404f404f4,0x2ff02fe04fc04fc02fb02fb02fa04fb04fb04fa04fa02f702f702f704f904f9,0x30b030a030903080307030703050305030404fe0303030303010301030004fd,0x3180318031703160316031404ff03130312031103110310030f030e030d030c,0x3240500032303230322032103200320031f031e031d031c031b031b031a0319,0x506033105050505032e032e0504032b032b0503032803280502050203260501,0x50f050e050e050d050d050c050c050b050b050a050905080508050705070506,0x5160515051505150515051405140514051405130512051205110510050f050f,0xdf00df00de00de00de03480348034803470347034705170517051705160516,0x520051f051f051f051e051d051d051c051c051b051a051a051a051905190518,0x529052905280528052705260525052505250524052305230522052205210520,0x5320532053105310530052f052e052e052d052c052c052b052b052a052a0529,0x36403630361036103600537035f035e0536053605350535035b053405340533,0x372037103700538036e036e036d036c036b036b036a03690368036703660365,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x129012801270126012601250125012401230122012101200120011f011e011d,0x13001300130012f012e012e012d012d012d012c012c012c012b012b012a012a,0x374013401340134013301330133013301330539053905390539053905390130,0x53d053c053b053b037803780378053a053a053a053a03750375037503750374,0x54805470546054505440543054305420541054105400540053f053e053e053d,0x555055405530552055105500550054f054f054e054d054c054b054a05490548,0x38e038e055e055d055d055c055b055b055a0559038805580558055705560556,0x56303960395039303930394039403940562056105600560055f03900390038f,0x56c056b056b056a056905690568039f05670566039b039b0565039903980564,0x578057700ca00c905760575057405730572057105700570056f056f056e056d,0x3b8058405830583058205810580057f057f057e057d057c057b057a05790578,0x3bd03bc03bc03bc03bc03bc03bc018905860586058605860585058503b803b8,0x3be03be03be03be03be03bd03bd03bd03bd03bd03bd03bd03bd03bd03bd03bd,0x3c703c603c503c503c403c303c303c203c203c103c103c003c003c003bf03be,0x3d203d103d103d003d003cf03ce03cd03cc03cb03cb03ca03ca03c903c803c7,0x3df058c03dd03dd03db03db03d9058b03d8058a058903d5058803d4058703d2,0x58d03ed03ec03eb03ea03ea03ea03e803e703e603e503e403e303e203e103e1,0x59405940593059303f603f5059205910590059003f203f1058f058e03ef03ef,0x59e059e059d059d059c059c059b059a05990599059805980597059605960595,0x5a905a905a805a705a705a605a505a405a405a405a305a205a105a0059f059f,0x4180418041805b105b005b005af05af05ae05ae05ad05ac05ac05ac05ab05aa,0x5b805b705b605b605b505b505b505b405b305b305b305b205b205b204190419,0x5bf05bf05bd05be05bd05bc05bc05bc05bb05bb05bb05ba05b905b805b805b8,0x5c905c805c705c705c605c505c405c405c305c305c305c205c205c105c105c0,0x43a043a04390438043704360434043405cd05cc043105cb05cb042f05ca05c9,0x447044704460446044504440443044204410440043f043f043e043d043c043b,0x5ce04530453045204510450044f044e044e044d044c044c044b044a04490448,0x5d205d2045e045e05d104a8045b045b05d00459045905cf0457045704560455,0x5d705d705d605d605d605d505d505d500200020001e05d405d305d304610461,0x46f046f05dc05dc05dc05db05db05db05da05da05da05da05d905d905d905d8,0x5e005e005e005e005df05df0473047304730473047205de05de05dd05dd05dd,0x5e705e705e705e605e605e605e505e505e405e405e305e205e205e205e105e1,0x25302530252025202510250024f024f024e024d024d05ea05e905e805e805e8,0x5ee05ed05ec05ec05eb025a0259025802580257025702560255025502540254,0x267049e049d049c049b049a05f205f204980497049705f105f005f005ef05ee]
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

def localPhase3 : Phase := ⟨146,73,64,32⟩
def refs3 : Array ℕ := #[0x5fe05fd05fc05fc05fb05fa05fa05f905f805f805f705f605f505f505f405f3,0x60c060b060a0609060806070607060606050604060306020601060005ff05fe,0x6170617061706160616061506140613061206110610060f060e060e060d060d,0x61a029b029b04b304b304b3029d029d029d04b4029e06190619061806180618,0x61c061c061c061c061c061b061b061b061b061b061b061b061b061b061b061b,0x62406240624062306220622062106210620061f061e061e061e061e061d061d,0x630062f062e062e062d062c062b062a06290629062806270627062606250625,0x63d063d063c063b063a06390638063706360636063506340633063206310631,0x649064806480647064606450644064306430642064106410640063f063f063e,0x654065306530652065106510650064f064f064e064d064c064b064b064a064a,0x65e065d065d065c065c065b065a065a06590659065806570657065606550655,0x66806670666066506650664066406640663066306620662066106610660065f,0x673067206720671067006700670066f066e066d066d066c066b066b066a0669,0x678067706770677067606760676067606750675067506740674067406730673,0x67d067d067c067c067c067c067b067b067b067a067a067a0679067906790679,0x6860686068506840683068306820682068206810680067f067f067f067e067d,0x69106900690068f068e068e068d068d068c068c068b068a0689068906880687,0x69e069d069c069b069b069a0699069806970696069506940693069306920692,0x6a906a906a806a806a706a606a506a506a406a306a206a206a106a106a0069f,0x6b506b406b306b306b206b206b106b006b006af06ae06ae06ad06ac06ab06aa,0x6bd06bc06bc06bb06bb06ba06ba0176017606b906b906b806b806b706b606b5,0x6c206c106c106c006c006bf06bf06bf06be05420542054205430543038106bd,0x34906c806c806c706c706c706c606c606c606c506c506c406c306c306c306c2,0x34f034f034f034e034d034d034c034c034c034b034b034a034a034a03490349,0x6d006d006cf06cf06ce06cd06cc06cc06cc06cb06cb06cb06ca06c906c90350,0x6d806d806d706d706d606d606d506d506d406d306d306d206d206d106d106d0,0x3640363036203610360036006da035e035d035d035c035c035b035a035a06d9,0x372037103700538036e036e036d036c036b036b036a03690368036703660366,0x11c011b011a01190118011701160115011401140113011201110110010f010f,0x6db012801270126012601250125012401230122012101200120011f011e011d,0x6e206e206e206e106e006e006df06df06df06de06de06de06dd06dd06dc06dc,0x6e406e406e406e406e406e406e406e406e406e306e306e306e306e306e306e2,0x6e50377037703770376037603760374037403740373037303730373037306e4,0x6ed06bc06bd06ec06eb06ea06ea06e906e906e906e806e806e706e606e506e5,0x6f806f806f706f606f606f506f506f406f306f206f106f006ef06ee06ee06ed,0x7010701039a0700070006ff039e039e06fe06fd06fc06fb06fb06fa06f906f9,0x7070706070507040704031d031d031d031d0703039503950396039703970702,0x716071507140713071207110710070f070e070d070c070c070b070a07090708,0x7240723072207210720071f071e071d071c071c071b071b071a071907180717,0x72d072c072b072b072a07290729072807280728072707270726072607250725,0x7320732073207320732073207320731073107310730073003c003c0072f072e,0x734073407340734073407330733073307330733073307330733073307330732,0x73d073c073b073b073a07390739073807380737073707360736073607350734,0x748074707470746074607450744074307420741074107400740073f073e073d,0x75407530752075207510750074f074e074d074c074b074b074a074a07490748,0x760075f075e075e075d075d075c075b075a075a075907580757075607550755,0x76b076b076a076a076907680768076707660766076507640763076207610761,0x775077507740773077207720771077107700770076f076f076e076d076d076c,0x77f077f077e077d077d077c077b077a077a077a077907790778077707760776,0x786078607860786078507850784078407830783078207810781078107800780,0x78d078d078c078c078c078b078b078b078a078a078a07890789078907880787,0x79407940793079307930792079207910790078f078f078f078f078e078d078d,0x79f079e079d079d079c079b079a079a07990799079807970797079607960795,0x7ac07ac07ab07aa07a907a807a707a707a607a507a407a307a207a107a107a0,0x7b907b907b807b807b707b607b507b407b307b207b107b107b007af07ae07ad,0x7c607c507c407c307c207c207c107c007c007bf07be07bd07bc07bb07bb07ba,0x7d307d307d207d107d007cf07ce07ce07cd07cc07cb07ca07c907c907c807c7,0x7dd07dc07db07da07da07d907d907d907d807d807d707d607d507d507d407d4,0x471047107e107e107e107e107e007e007df07df07df07df07de07de07de07de,0x7e205e005e005e005df05df05df047304730473047204720472047204710471,0x249024902490248024805e605e505e505e405e405e305e305e205e205e105e1,0x7ea07e907e807e807e707e607e507e507e407e307e3024c024b024a024a024a,0x7f507f407f307f307f207f107f007ef07ef07ee07ee07ed07ec07ec07eb07eb,0x5f307fe07b607b607fd07fc07fb07fb07fa07f907f907f807f707f707f607f5]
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

def localPhase4 : Phase := ⟨146,73,96,32⟩
def refs4 : Array ℕ := #[0x80a0809080808080807080608060805080408040803080208010801080007ff,0x818081708160815081408130813081208110810080f080e080d080c080b080a,0x82008200820081f081f081e02a302a3081d02a4081c081b081a081a08190819,0x826082608260825082508250824082408240823082208220822082108210821,0x829082808280828082808280828082808280828082808280828082708270827,0x831083108310830082f082e082d082d082c082c082b082b082b082b082a082a,0x83d083d083c083c083b083a0839083808370836083508340834083308320832,0x84a084a08490848084708460845084408430843084208410840083f083e083e,0x85608550855085408530852085108500850084f084e084e084d084c084c084b,0x860085f085f085e085d085d085c085b085b085a0859085908580858085703eb,0x86a086908690868086808670866086608650865086408630863086208610861,0x8740873087208710871087008700870086f086f086e086e086d086d086c086b,0x87f087e087e087d087c087c087c087b087a0879087908780877087708760875,0x88408840884088408830883088308830882088208820881088108810880087f,0x88a088a08890889088908890888088808880887088708860885088508850885,0x89308930892089108900890088f088e088e088d088c088b088b088b088a088a,0x89d089c089c089b089a089a0899089908980898089708970896089608950894,0x8ab08aa08a908a808a808a708a608a508a408a308a208a108a0089f089e089e,0x8b408b408b308b308b208b108b008b008af08ae039403940562056208ad08ac,0x8bf08be08bd08bd08bc08bc08bb08ba08ba08b908b808b808b708b708b608b5,0x3810382038208c608c608c508c508c408c408c308c308c208c208c108c008bf,0x6c206c106c106c006c006bf06bf06bf06be0542054205420543054303810381,0x8cd08cc08cc08cb08cb08cb08ca08ca08ca08c908c908c808c708c708c706c2,0x8d308d308d308d208d108d108d008d008d008cf08cf08ce08ce08ce08cd08cd,0x6d006d006cf06cf06ce06cd06cc06cc06cc06cb06cb06cb06ca06c906c908d4,0x6d806d806d706d706d606d606d506d506d406d306d306d206d206d106d106d0,0x3640363036203610360036006da035e035d035d035c035c035b035a035a06d9,0x10d037103700538036e036e036d036c036b036b036a03690368036703660366,0x8dd08dc08db08da08d908d808ba08d708b808b808b708d608b608d5010e010e,0x6db08e908e808e708e708e608e608e508e408e308e208e108e108e008df08de,0x8ea06e206e206e106e006e006df06df06df06de06de06de06dd06dd06dc06dc,0x8ec08ec08ec08ec08ec08ec08ec08ec08ec08eb08eb08eb08eb08eb08eb08ea,0x8f208f108f108f008ef08ef08ef08ee08ee08ee08ed08ed08ed08ed08ed08ec,0x50e0339033a08f908f808f708f708f608f608f608f508f508f408f308f208f2,0x904090409030902090209010901090008ff08fe08fd08fc08fb08fa08fa050e,0x90f090f090e090d090d090c090b090b090a0909090809070907090609050905,0x9150912091309140914031c031c031c031c0914091309130912091109110910,0x923092209210920091f091f091e091d091c091b091a091a0919091809170916,0x9310930092f092e092d092c092b092a09290929092809280927092609250924,0x93b093a09390939093809370937093609360936093509350934093409330932,0x941094009400940094009400940093f093f093f093e093e07360736093d093c,0x943094309430942094209410941094109410941094109410941094109410941,0x94c094b094a094a094909480948094709470946094609450945094509440943,0x9570956095609550955095409530952095109500950094f094f094e094d094c,0x96309620961096109600960095f095e095d095c095b095a0959095909580957,0x9710970096f096e096d096d096c096b096a096a096909680967096609650964,0x97c097c097b097b097a09790979097809770977097609750974097309720972,0x98609860985098509840984098309830982098209810980097f097e097e097d,0x99109910990098f098f098e098d098c098c098c098b098b098a098909880987,0x999099909990999099809980997099709960995099409930993099309920992,0x9a009a0099f099f099f099e099e099e099d099d099d099c099c099c099b099a,0x9a709a709a609a609a609a509a509a409a309a209a209a209a209a109a009a0,0x9b209b109b009b009af09ae09ad09ad09ac09ac09ab09aa09aa09a909a909a8,0x9be09be09bd09bc09bb09ba09b909b909b809b809b709b609b509b409b409b3,0x9ca09ca09c909c909c8049c09c709c609c509c409c309c309c209c109c009bf,0x9d709d609d509d409d309d309d209d109d109d009cf09ce09cd09cc09cc09cb,0x9e309e309e209e109e009e009df09df09de09dd09dc09db09da09da09d909d8,0x7dd07dc07db07da07da07d907d907d907d807d807d707d709e509e509e409e4,0x5dd05dd05dc05dc05dc07e107e007e007df07df07df07df07de07de07de07de,0x24009e909e909e909e809e809e809e709e709e709e605de05de05de05dd05dd,0x9f009f009f009ef09ef09ee09ed09ed09ec09ec09eb09eb09ea09ea02410241,0x9fb09fa09f909f909f809f709f609f609f509f409f409f309f209f109f109f1,0xa050a040a030a030a020a020a010a000a0009ff09ff09fe09fd09fd09fc09fc,0x7ff0a0e044404440a0d0a0c0a0b0a0b0a0a0a090a090a080a070a070a060a05]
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

def localPhase5 : Phase := ⟨146,73,128,32⟩
def refs5 : Array ℕ := #[0xa190a180a170a170a160a150a150a14005700570a130a120a110a110a100a0f,0xa240a240a230a220a210a200a200a1f02b10a1e0a1d0a1d0a1c0a1b0a1a0a19,0xa300a2f0a2f0a2e0a2e0a2d0a2c0a2c0a2b0a2a0a290a280a270a260a250a25,0xa350a350a350a340a34082b0a330a330a33082d0a320a320a320a310a310a31,0xa370a370a370a370a370a370a370a370a370a360a360a360a360a360a360a36,0xa3f0a3f0a3f0a3e0a3d0a3d0a3c0a3c0a3b0a3b0a3a0a390a390a390a380a38,0xa4a0a4a0a490a490a480a470a460a450a440a440a430a420a420a410a400a40,0xa590a580a570a560a550a540a530a520a510a510a500a4f0a4e0a4d0a4c0a4b,0xa6401b501b50a630a620a610a600a5f0a5f0a5e0a5d0a5d0a5c0a5b0a5b0a5a,0xa6e0a6d0a6d0a6c0a6b0a6b0a6a0a690a690a680a670a670a660a660a650a65,0xa780a770a770a760a760a750a740a740a730a730a720a710a710a700a6f0a6f,0xa810a810a800a7f0a7f0a7e0a7e0a7e0a7d0a7d0a7c0a7c0a7b0a7b0a7a0a79,0xa8c0a8b0a8b0a8a0a890a890a890a880a870a860a860a850a840a840a830a82,0xa910a910a910a910a900a900a900a8f0a8e0a8e0a8e0a8d0a8d0a8d0a8c0a8c,0xa960a960a950a950a950a950a940a940a940a930a930a930a920a920a920a92,0xa9f0a9f0a9e0a9d0a9c0a9c0a9b0a9b0a9b0a9a0a990a980a980a970a960a96,0xaa90aa80aa80aa70aa60aa60aa50aa50aa40aa40aa30aa30aa20aa20aa10aa0,0x1010ab501000ab40ab40ab30ab20ab10ab00aaf0aae0aad0aac0aac0aab0aaa,0x10e010e010d010d010b010a0109010901080107010601060105010501030102,0x8bf08be08bd08bd08bc08bc08bb08ba08ba08b908b808b808b708b708b608d5,0x13f014001400abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab608bf,0xac30ac20ac20ac10ac10ac00ac00ac00abf0abe0abe0abe0abd0abd013f013f,0x8cd08cc08cc08cb08cb08cb08ca08ca08ca08c908c908c808c708c708c70ac3,0x8d308d308d308d208d108d108d008d008d008cf08cf08ce08ce08ce08cd08cd,0x6d006d006cf06cf06ce06cd06cc06cc06cc06cb06cb06cb06ca06c906c908d4,0xf406d806d706d706d606d606d506d506d406d306d306d206d206d106d106d0,0x10000ff00fe00fd00fc00fc00fb00fa00f900f900f800f800f700f600f600f5,0x10d010c010b010a010901090108010701060106010501040103010201010101,0xac408dc08db08da08d908d808ba08d708b808b808b708d608b608d5010e010e,0xad10ad00acf0ace0ace0acd0acd0acc0acb0aca0ac90ac80ac80ac70ac60ac5,0x184018401840ad70ad60ad60ad50ad50ad50ad40ad40ad40ad30ad30ad20ad2,0xad80ad80ad80ad80ad80ad80ad80ad80ad80186018601860186018601860184,0xade0add0add0add0adc0adc0adc0adb0adb0ada0ad90ad90ad90ad90ad90ad8,0xae80ae70ae60ae50ae40ae30ae30ae20ae20ae20ae10ae10ae00adf0ade0ade,0xaf40af30af20af10af10af00af00aef0aee0aed0aec0aeb0aea0ae90ae90ae8,0xafd0afd0afc0a6e0a6e0a6f0afb0afb0afa0af90af80af70af70af60af50af5,0xa690b000a680a670a670a660a660a660a660a670a680a680b000aff0aff0afe,0xb0d0b0c0b0b0b0a0b090b090b080b070b060b050b040b040b030b020b010a6a,0xb1b0b1a0b190b180b170b160b150b140b130b130b120b120b110b100b0f0b0e,0xb250b240b230b220b210b200b200b1f0b1f0b1f0b1e0b1e0b1d0b1d0b1c0b1c,0xb290b290b290b290b290b280b280943094309430b270b27094509450b260b26,0xb2b0b2b0b2b0b2b0b2b0b2a0b2a0b290b290b290b290b290b290b290b290b29,0xb340b330b320b320b310b300b300b2f0b2f0b2e0b2e0b2d0b2d0b2d0b2c0b2b,0xb3f0b3e0b3e0b3d0b3d0b3c0b3b0b3a0b390b380b380b370b370b360b350b34,0xb4a0b490b480b480b470b470b460b450b440b430b420b420b410b410b400b3f,0xa120a110a100a100a0f0a0f0b520b510b500b500b4f0b4e0b4d0b4c0b4b0b4b,0xb5d0b5d0b5c0b5c0b5b0b5a0b5a0b590b580b580b570b560b550b540b530a13,0xb670b670b660b660b650b650b640b640b630b620b610b610b600b5f0b5f0b5e,0xb720b720b710b700b700b6f0b6e0b6d0b6d0b6d0b6c0b6c0b6b0b6a0b690b68,0xb7a0b7a0b7a0b7a0b790b790b780b780b770b760b750b740b740b740b730b73,0xb810b810b800b800b800b7f0b7f0b7f0b7e0b7e0b7e0b7d0b7d0b7d0b7c0b7b,0xb880b880b870b870b870b860b860b850b840b840b840b830b830b820b810b81,0xb930b920b910b910b900b8f0b8e0b8e0b8d0b8d0b8c0b8b0b8b0b8a0b8a0b89,0xb9f0b9f0b9e0b9d0b9c0b9b0b9a0b9a0b990b990b980b970b960b950b950b94,0x1000100000000026602660ba80ba70ba60ba50ba40ba40ba30ba20ba10ba0,0x9d709d609d509d409d309d309d209d109d109d009cf0bac0bab0baa0baa0ba9,0x7d307d307d207d107d009e009df09df09de09dd09dc09db09da09da09d909d8,0x5d70bb20bb10bb00bb00baf0baf0baf0bae0bae0bad07d607d507d507d407d4,0x23a023a0239023902390bb60bb50bb50bb40bb40bb40bb40bb30bb30bb30bb3,0xbbb0bba0bba0bba0bb90bb90bb90bb80bb80bb80bb7023b023b023b023a023a,0xbc30bc30bc30bc20bc20bc20bc10bc00bbf0bbf0bbe0bbe0bbd0bbd0bbc0bbc,0xbce0bcd0bcc0bcc0bcb0bca0bc90bc90bc80bc70bc70bc60bc50bc40bc40bc4,0xbd80bd70bd60bd60bd50bd50bd40bd30bd30bd20bd20bd10bd00bd00bcf0bcf,0xa0f0be1020c020c0be00bdf0bde0bde0bdd0bdc0bdc0bdb0bda0bda0bd90bd8]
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

def localPhase6 : Phase := ⟨146,73,160,32⟩
def refs6 : Array ℕ := #[0xbe70be602b902b90be502bb02bb0be402bd02bd02be02bf0be30970096f0be2,0xbf30bf30bf20bf10bf00bef0bef0bee0bed0bec0beb0beb0bea0be90be80be7,0xbfd0bfd0bfd0bfc0bfc0bfb0bfa0bfa0bf90bf80bf70bf60bf50bf50bf40bf4,0xc020c020c020a3a0a3a0a3a0c010c010c010a3c0c000bff0bff0bfe0bfe0bfe,0xc040c040c040c040c040c040c040c040c040c040c040c040c040c030c030c03,0xc0c008e008e0c0b0c0a0c0a0c090c090c080c080c070c070c070c070c060c05,0xc180c170c160c160c150c140c130c120c110c110c100c0f0c0f0c0e0c0d0c0d,0xc260c250c240c230c220c210c200c1f0c1e0c1e0c1d0c1c0c1b0c1a0c190c19,0xc320c310c310c300c2f0c2e0c2d0c2c0c2c0c2b0c2a0c2a0c290c280c280c27,0x90d090e090e0c360c350c350c340c330c33091309140914031c031c031b00b1,0xc400c3f0c3f0c3e0c3e0c3d0c3c0c3c0c3b0c3b0c3a0c390c390c380c370c37,0xc4a0c4a0c490c480c480c470c470c460c450c450c440c440c430c430c420c41,0xc550c540c540c530c520c520c520c510c500c4f0c4f0c4e0c4d0c4d0c4c0c4b,0xc5a0c5a0c5a0c5a0c590c590c590c590c580c580c580c570c570c560c550c55,0xc5f0c5f0c5e0c5e0c5e0c5e0c5d0c5d0c5d0c5c0c5c0c5c0c5b0c5b0c5b0c5b,0xc680c680c670c660c650c650c640c640c640c630c620c610c610c610c600c5f,0xc720c710c710c700c6f0c6f0c6e0c6e0c6d0c6d0c6c0c6c0c6b0c6b0c6a0c69,0x1010ab501000ab40ab40ab30ab20ab10ab00aaf0aae0aad0aac0aac0aab0aab,0x10f010f0372037203700538036e036e036d036c036b036b036a036a03680102,0xc780c770c760c760c750c750c74011601160c73011401140113011301110110,0x13f014001400abc0abc0abb0abb0aba0aba0ab90ab90ab80ab80ab70ab60c78,0xac30ac20ac20ac10ac10ac00ac00ac00abf0abe0abe0abe0abd0abd013f013f,0x8cd08cc08cc08cb08cb08cb08ca08ca08ca08c908c908c808c708c708c70ac3,0x34f08d308d308d208d108d108d008d008d008cf08cf08ce08ce08ce08cd08cd,0x358035803570357035603550354035403540353035303530352035103510350,0xf400f400f300f300f200f200f100f100f000ef00ef00ee00ee00ed00ed0358,0x8a900ff00fe00fd00fc00fc00fb00fa00f900f900f800f800f700f600f600f5,0x8b30c7908b208b108b008b008af08ae039403940562056108ad08ac08ab08ab,0xc820c810c800c7f0c7e0c7d06b00c7c06ae06ae06ad0c7b0c7a08b508b408b4,0xc8f0c8e0c8d0c8c0c8c0c8b0c8b0c8a0c890c880c870c860c860c850c840c83,0xc960c960c960c950c940c940c930c930c930c920c920c920c910c910c900c90,0x3bc03bc03bc03bc03bc01880188018801880187018701870187018701870c96,0xc990c980c980c9803b903b903b90c970c970c9703bb03bb03bb03bb03bb03bc,0xca30ca20ca10ca00c9f0c9e0c9e0c9d0c9d0c9d0c9c0c9c0c9b0c9a0c990c99,0xcae0cae0cad0cac0cac0cab0cab0caa0ca90ca80ca70ca60ca50ca40ca40ca3,0xcb80cb80cb70860086008610cb60cb60cb50cb40cb30cb20cb20cb10cb00caf,0xcbc0cbb085a0859085908580858085808580859085a085a0cbb0cba0cba0cb9,0xcca0cc90cc80cc70cc60cc60cc50cc40cc30cc20cc10cc10cc00cbf0cbe0cbd,0xcd80cd70cd60cd50cd40cd30cd20cd10cd00cd00ccf0ccf0cce0ccd0ccc0ccb,0xce10ce00cdf0cdf0cde0cdd0cdd0cdc0cdc0cdc0cdb0cdb0cda0cda0cd90cd9,0xce60ce60ce60ce60ce60ce60ce60ce50ce50ce50ce40ce30b2d0b2d0ce20ce2,0xce90ce90ce90ce80ce80ce70ce70ce70ce70ce70ce70ce70ce70ce70ce70ce6,0xcf20cf10cf00cf00cef0cee0cee0ced0ced0cec0cec0ceb0ceb0ceb0cea0ce9,0xcfd0cfc0cfc0cfb0cfb0cfa0cf90cf80cf70cf60cf60cf50cf50cf40cf30cf2,0xd090d080d070d070d060d050d040d030d020d010d000d000cff0cff0cfe0cfd,0x80208010800080007ff07ff0d120d110d100d0f0d0e0d0d0d0c0d0b0d0a0d0a,0xd1d0d1d0d1c0d1c0d1b0d1a0d1a0d190d180d180d170d160d150d140d130803,0xd270d270d260d260d250d250d240d240d230d220d210d210d200d1f0d1f0d1e,0xd320d320d310d300d300d2f0d2e0d2d0d2d0d2d0d2c0d2c0d2b0d2a0d290d28,0xd390d390d390d390d380d380d370d370d360d360d350d340d340d340d330d33,0xd400d400d3f0d3f0d3f0d3e0d3e0d3e0d3d0d3d0d3d0d3c0d3c0d3c0d3b0d3a,0xd470d470d460d460d460d450d450d440d430d430d430d420d420d410d400d40,0xd500d4f0d4e0d4e0d4d0d4d0d4c0d4c0d4b0d4b0d4a0d490d490d480d480d48,0xb9f0b9f0b9e0b9d0b9c0b9b0b9a0b9a0b990b990b980d540d530d520d520d51,0x9ca09ca09c909c909c802660ba80ba70ba60ba50ba40ba40ba30ba20ba10ba0,0x7c60d5c0d5b0d5a0d590d590d580d570d570d560d5509ce09cd09cc09cc09cb,0x5d205d2045e0d6505d10d640d630d630d620d610d600d5f0d5e0d5e0d5d07c7,0x2330d6c0d6b0d6a0d6a0d690d690d690d680d680d6705d405d305d30d660d66,0xd710d710d700d700d700d700d6f0d6e0d6d0d6d0d6d0d6d0234023402340234,0xd770d760d760d760d750d750d750d740d740d740d730d720d720d720d710d71,0xd7f0d7f0d7f0d7e0d7e0d7e0d7d0d7c0d7b0d7b0d7a0d7a0d790d790d780d78,0xd8a0d890d880d880d870d860d850d850d840d830d830d820d810d800d800d80,0xd950d940d930d930d920d910d900d8f0d8f0d8e0d8e0d8d0d8c0d8c0d8b0d8b,0xbe20be20d9d0d9d0d9c00600d9b0d9b0d9a0d990d990d980d970d970d960d95]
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

end
end EHP.Certificates.FineStrip
open EHP EHP.Certificates.FineStrip Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
      by_cases hcut2 : φ ≤ ((182:ℝ)*(Real.pi/1024))
      · have hL2 : φ ∈ Icc ((146:ℝ)*(Real.pi/1024)) ((182:ℝ)*(Real.pi/1024)) := ⟨hφ.1,hcut2⟩
        have hb : localPhase1.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase1,localGrid] using And.intro hL2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase1 localHeights1
          244989 checked1 mass1 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : φ ∈ Icc ((182:ℝ)*(Real.pi/1024)) ((219:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hφ.2⟩
        have hb : localPhase2.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase2,localGrid] using And.intro hR2 hR1
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase2 localHeights2
          244989 checked2 mass2 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
  · have hR0 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut0).le,hγ.2⟩
    by_cases hcut1 : γ ≤ ((128:ℝ)*(Real.pi/1024))
    · have hL1 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((128:ℝ)*(Real.pi/1024)) := ⟨hR0.1,hcut1⟩
      by_cases hcut2 : γ ≤ ((96:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((64:ℝ)*(Real.pi/1024)) ((96:ℝ)*(Real.pi/1024)) := ⟨hL1.1,hcut2⟩
        have hb : localPhase3.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase3,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase3 localHeights3
          244989 checked3 mass3 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((96:ℝ)*(Real.pi/1024)) ((128:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hL1.2⟩
        have hb : localPhase4.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase4,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase4 localHeights4
          244989 checked4 mass4 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
    · have hR1 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      by_cases hcut2 : γ ≤ ((160:ℝ)*(Real.pi/1024))
      · have hL2 : γ ∈ Icc ((128:ℝ)*(Real.pi/1024)) ((160:ℝ)*(Real.pi/1024)) := ⟨hR1.1,hcut2⟩
        have hb : localPhase5.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase5,localGrid] using And.intro hφ hL2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase5 localHeights5
          244989 checked5 mass5 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
      · have hR2 : γ ∈ Icc ((160:ℝ)*(Real.pi/1024)) ((192:ℝ)*(Real.pi/1024)) := ⟨(lt_of_not_ge hcut2).le,hR1.2⟩
        have hb : localPhase6.Contains (Real.pi/localGrid.count) φ γ := by
          simpa [Phase.Contains,localPhase6,localGrid] using And.intro hφ hR2
        have w := localWitness localGrid (by decide) (by decide) (by decide) (by decide) (by decide)
          6 (by decide) localCaps (470/1000) (500/1000) (by norm_num) localPhase6 localHeights6
          244989 checked6 mass6 F hF hd hcenter hcap hlin hsmall φ γ hphase
          (by simpa using hlow) hb
        simpa [localGrid,EHP.realHasseSlice,EHP.rotatedHasseSlice,EHP.imaginaryPart,hd] using w
