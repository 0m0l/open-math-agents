import OMAStatements.S_mo_354351

namespace OMA.S_mo_354351
open Matrix Finset

private lemma length_sq {d : ℕ} (x : Vec d) : length x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

private lemma gram_succ {d : ℕ} (x : ℕ → Vec d) (t : ℕ) :
    gram x (t+1)=gram x t+outer (x t) := by simp [gram,sum_range_succ,add_assoc]

private lemma gram_psd {d : ℕ} (x : ℕ → Vec d) (t : ℕ) : (gram x t-1).PosSemidef := by
  have unit (v : Vec d) : (outer v).PosSemidef := by
    simpa [outer] using posSemidef_vecMulVec_self_star v
  induction t with
  | zero => simpa [gram] using (Matrix.PosSemidef.zero : (0:Mat d).PosSemidef)
  | succ t ih =>
    rw [gram_succ,add_sub_right_comm]
    exact ih.add (unit _)

private lemma gram_pd {d : ℕ} (x : ℕ → Vec d) (t : ℕ) : (gram x t).PosDef := by
  simpa using Matrix.PosDef.posSemidef_add (gram_psd x t) (Matrix.PosDef.one (n:=Fin d) (R:=ℝ))

private lemma inv_step {d : ℕ} (A : Mat d) (v : Vec d) (hA : A.PosDef)
    (hI : (A-1).PosSemidef) (hv : v ⬝ᵥ v = 1) :
    length (A⁻¹ *ᵥ v)^2 ≤ 2*(A⁻¹.trace-(A+outer v)⁻¹.trace) := by
  let y := A⁻¹ *ᵥ v
  let q := v ⬝ᵥ y
  have hi := A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit)
  have hy : A *ᵥ y = v := by simp [y,mulVec_mulVec,hi]
  have ht : (A⁻¹)ᵀ=A⁻¹ := by simpa using hA.inv.1.eq
  have hvr : v ᵥ* A⁻¹ = y := by rw [← ht,vecMul_transpose]
  have hle : y ⬝ᵥ y ≤ q := by
    have h := hI.dotProduct_mulVec_nonneg y
    rw [Matrix.sub_mulVec,hy,Matrix.one_mulVec] at h
    simpa [q,dotProduct_sub,sub_nonneg,dotProduct_comm] using h
  have hnn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun j _ => mul_self_nonneg (y j)
  have hq0 : 0 ≤ q := hnn.trans hle
  have hc : q^2 ≤ (v ⬝ᵥ v)*(y ⬝ᵥ y) := by
    simpa [q,dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
  rw [hv,one_mul] at hc
  have hq1 : q ≤ 1 := by nlinarith
  have hpos : 0 < 1+q := by linarith
  have hB : (A+outer v)⁻¹=A⁻¹-(1+q)⁻¹ • outer y := by
    apply Matrix.inv_eq_right_inv
    have h1 : (A+outer v)*A⁻¹ = 1+vecMulVec v y := by
      rw [Matrix.add_mul,hi,outer,vecMulVec_mul,hvr]
    have h2 : (A+outer v)*outer y = (1+q) • vecMulVec v y := by
      rw [Matrix.add_mul,outer,outer,mul_vecMulVec,hy,vecMulVec_mul_vecMulVec]
      simp [q,vecMulVec_smul,add_smul]
    rw [Matrix.mul_sub,h1,Matrix.mul_smul,h2,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul,add_sub_cancel_right]
  rw [hB,trace_sub,trace_smul,outer,trace_vecMulVec,length_sq]
  change y ⬝ᵥ y ≤ 2*(A⁻¹.trace-(A⁻¹.trace-(1+q)⁻¹*(y ⬝ᵥ y)))
  have hm : (1+q)*(y ⬝ᵥ y) ≤ 2*(y ⬝ᵥ y) := by gcongr; linarith
  field_simp [hpos.ne']
  nlinarith

private lemma upper {d : ℕ} (x : ℕ → Vec d) (hx : ∀ i, length (x i)=1) (T : ℕ) :
    (cost x T)^2 ≤ 2*d*T := by
  let s := fun i => length ((gram x i)⁻¹ *ᵥ x i)
  have hs (t : ℕ) : (∑ i ∈ range t, s i ^2) ≤ 2*((d:ℝ)-((gram x t)⁻¹).trace) := by
    induction t with
    | zero => simp [gram]
    | succ t ih =>
      have hu : (x t) ⬝ᵥ (x t)=1 := by rw [← length_sq,hx]; norm_num
      have h := inv_step (gram x t) (x t) (gram_pd x t) (gram_psd x t) hu
      rw [← gram_succ] at h
      rw [sum_range_succ]
      dsimp [s] at *
      linarith
  have hc := sq_sum_le_card_mul_sum_sq (s:=range T) (f:=s)
  have ht := (gram_pd x T).inv.posSemidef.trace_nonneg
  have hsum : ∑ i ∈ range T, s i ^2 ≤ 2*d := by linarith [hs T]
  calc
    (cost x T)^2 ≤ T * (∑ i ∈ range T, s i^2) := by simpa [cost,s] using hc
    _ ≤ T*(2*d) := by gcongr
    _ = _ := by ring

private def alternating (a b : ℝ) (t : ℕ) : Vec 2 :=
  ![a, if t%2=0 then b else -b]

private lemma alternating_even (a b : ℝ) (i : ℕ) :
    alternating a b (2*i) = ![a,b] := by simp [alternating]
private lemma alternating_odd (a b : ℝ) (i : ℕ) :
    alternating a b (2*i+1) = ![a,-b] := by simp [alternating,Nat.add_mod]
private lemma alternating_unit (a b : ℝ) (hu : a^2+b^2=1) (t : ℕ) :
    length (alternating a b t)=1 := by
  by_cases h : t%2=0 <;> simp [length,alternating,h,dotProduct,Fin.sum_univ_two,← pow_two,hu]

private lemma alternating_gram (a b : ℝ) (i : ℕ) :
    gram (alternating a b) (2*i)=diagonal ![1+2*(i:ℝ)*a^2,1+2*(i:ℝ)*b^2] := by
  induction i with
  | zero =>
    ext u v
    fin_cases u <;> fin_cases v <;> simp [gram]
  | succ i ih =>
    rw [Nat.mul_succ,show 2*i+2=(2*i+1)+1 by omega,gram_succ,gram_succ,ih,
      alternating_even,alternating_odd]
    ext u v
    fin_cases u <;> fin_cases v <;> simp [outer] <;> ring

private lemma coord_le (x : Vec 2) : x 1 ≤ length x := by
  have h := length_sq x
  have h0 := Real.sqrt_nonneg (x ⬝ᵥ x)
  change 0 ≤ length x at h0
  simp [dotProduct,Fin.sum_univ_two] at h
  nlinarith [sq_nonneg (x 0)]

private lemma lower (m : ℕ) (hm : 0 < m) : ∃ x : ℕ → Vec 2,
    (∀ t, length (x t)=1) ∧ (m:ℝ)≤3*cost x (2*m^2) := by
  let b : ℝ := (m:ℝ)⁻¹
  let a : ℝ := Real.sqrt (1-b^2)
  let x := alternating a b
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := by dsimp [b]; positivity
  have hb1 : b ≤ 1 := (inv_le_one₀ (by positivity : (0:ℝ) < m)).2 hm'
  have hu : a^2+b^2=1 := by
    have h : 0 ≤ 1-b^2 := by nlinarith
    simp [a,Real.sq_sqrt h]
  refine ⟨x,alternating_unit a b hu,?_⟩
  have he (i : ℕ) (hi : i < m^2) :
      b/3 ≤ length ((gram x (2*i))⁻¹ *ᵥ x (2*i)) := by
    apply le_trans _ (coord_le _)
    let M := gram x (2*i)
    let y := M⁻¹ *ᵥ x (2*i)
    have hiM := M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp (gram_pd x (2*i)).isUnit)
    have heq : M *ᵥ y = x (2*i) := by simp only [y,mulVec_mulVec,hiM,one_mulVec]
    have hj := congrFun heq 1
    change ((gram (alternating a b) (2*i)) *ᵥ y) 1 = alternating a b (2*i) 1 at hj
    rw [alternating_gram,alternating_even,Matrix.mulVec_diagonal] at hj
    change (1+2*(i:ℝ)*b^2)*y 1=b at hj
    have hden : 0 < 1+2*(i:ℝ)*b^2 := by positivity
    change b/3 ≤ y 1
    rw [show y 1=b/(1+2*(i:ℝ)*b^2) from (eq_div_iff hden.ne').2 (by linarith)]
    apply (div_le_div_iff₀ (by norm_num) hden).2
    have him : (i:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hi.le
    have hprod : (m:ℝ)^2*b^2=1 := by dsimp [b]; field_simp
    have hshort : (i:ℝ)*b^2 ≤ 1 := by simpa only [hprod] using mul_le_mul_of_nonneg_right him (sq_nonneg b)
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hshort)]
  have hl (k : ℕ) (hk : k ≤ m^2) : (k:ℝ)*(b/3) ≤ cost x (2*k) := by
    induction k with
    | zero => simp [cost]
    | succ k ih =>
      have hprev := ih (by omega)
      have hnext := he k (by omega)
      have hnn := Real.sqrt_nonneg (((gram x (2*k+1))⁻¹ *ᵥ x (2*k+1)) ⬝ᵥ
        ((gram x (2*k+1))⁻¹ *ᵥ x (2*k+1)))
      change 0 ≤ length _ at hnn
      unfold cost at *
      rw [Nat.mul_succ,show 2*k+2=(2*k+1)+1 by omega,sum_range_succ,sum_range_succ]
      push_cast
      linarith
  have h := hl (m^2) le_rfl
  push_cast at h
  have hm2 : (m:ℝ)^2*b=m := by dsimp [b]; field_simp
  linarith

private lemma exceeds (C : ℝ) (T₀ : ℕ) : ∃ T : ℕ, T₀ ≤ T ∧
    ∃ x : ℕ → Vec 2, (∀ t, length (x t)=1) ∧ C*Real.log ((T:ℝ)+1)<cost x T := by
  obtain ⟨L,hL⟩ := exists_nat_gt (18*(|C|+1)+(T₀:ℝ))
  have hL1 : (1:ℝ)≤L := by linarith [abs_nonneg C,(Nat.cast_nonneg T₀ : (0:ℝ) ≤ T₀)]
  have hLnat : 1≤L := by exact_mod_cast hL1
  have hT0' : (T₀:ℝ) ≤ L := by linarith [abs_nonneg C]
  have hT0 : T₀ ≤ L := by exact_mod_cast hT0'
  obtain ⟨x,hx,hb⟩ := lower (L^2) (by positivity)
  refine ⟨2*(L^2)^2,by nlinarith [Nat.le_self_pow (n:=2) (by decide : 2≠0) L],x,hx,?_⟩
  push_cast at hb ⊢
  have hp : (0:ℝ) < L := by positivity
  have hlog : Real.log (2*((L:ℝ)^2)^2+1) ≤ 6*L := by
    have hpow : (1:ℝ) ≤ (L:ℝ)^4 := one_le_pow₀ hL1
    calc
      _ ≤ Real.log (3*(L:ℝ)^4) := by apply Real.log_le_log (by positivity); nlinarith
      _ = Real.log 3 + 4*Real.log (L:ℝ) := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
      _ ≤ 6*L := by linarith [Real.log_le_sub_one_of_pos hp,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hnn : 0 ≤ Real.log (2*((L:ℝ)^2)^2+1) := Real.log_nonneg (by nlinarith [sq_nonneg ((L:ℝ)^2)])
  have hmul : C*Real.log (2*((L:ℝ)^2)^2+1) ≤ |C| * (6*L) :=
    mul_le_mul (le_abs_self C) hlog hnn (abs_nonneg C)
  have hgap : 18 * |C| < L := by linarith [(Nat.cast_nonneg T₀ : (0:ℝ) ≤ T₀)]
  nlinarith [mul_lt_mul_of_pos_right hgap hp]

private lemma every_horizon (T : ℕ) (hT : 2 ≤ T) : ∃ x : ℕ → Vec 2,
    (∀ t, length (x t)=1) ∧ Real.sqrt T ≤ 9*cost x T := by
  let m := (T/2).sqrt
  have hm : 1 ≤ m := Nat.le_sqrt'.2 (by omega)
  have hlo : 2*m^2 ≤ T := by have := Nat.sqrt_le' (T/2); dsimp [m]; omega
  have hhi : T < 2*(m+1)^2 := by
    have h := Nat.lt_succ_sqrt' (T/2)
    change T/2 < (m+1)^2 at h
    omega
  have hsq : T ≤ (3*m)^2 := by nlinarith [Nat.mul_le_mul hm hm]
  obtain ⟨x,hx,h⟩ := lower m hm
  have hmono : cost x (2*m^2) ≤ cost x T := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hlo) (fun i _ _ => Real.sqrt_nonneg _)
  have hroot : Real.sqrt (T:ℝ) ≤ 3*(m:ℝ) := Real.sqrt_le_iff.mpr
    ⟨by positivity,by exact_mod_cast hsq⟩
  exact ⟨x,hx,by linarith⟩

end OMA.S_mo_354351
open OMA.S_mo_354351 in
theorem OMA.solution : type_of% @OMA.S_mo_354351.main := by
  exact ⟨upper,every_horizon,exceeds⟩
