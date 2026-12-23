import OMAStatements.S_mo_221284
import Mathlib

/-!
# The point in the Hermite remainder for the reciprocal square

Source: spray_user, https://mathoverflow.net/questions/221284.
The Hermite conditions put a double zero at each node in 1−X²p.
Its quotient by the monic nodal product has degree at most one.
Value and derivative at zero determine the quotient. In the asymptotic
statement the normalized point to the power 2n+2 lies between the scale
and (2n+1) times the square of the scale.
-/

namespace OMA.S_mo_221284
open Polynomial Finset
noncomputable section

private def nodal {n : ℕ} (t : Fin n → ℝ) (S : Finset (Fin n)) : ℝ[X] :=
  ∏ i ∈ S, (X-C (t i))^2

private lemma nodal_eval {n} (t : Fin n → ℝ) (S : Finset (Fin n)) (x : ℝ) :
    (nodal t S).eval x=∏ i ∈ S,(x-t i)^2 := by simp [nodal,eval_prod]

private lemma nodal_deriv {n} (t : Fin n → ℝ) (ht : ∀ i,0<t i) (S : Finset (Fin n)) :
    (nodal t S).derivative.eval 0 =
      (-2*∑ i ∈ S,(t i)⁻¹)*(nodal t S).eval 0 := by
  induction S using Finset.induction with
  | empty => simp [nodal]
  | insert i S hi ih =>
    have hi' : nodal t (insert i S)=(X-C (t i))^2*nodal t S := by simp [nodal,hi]
    rw [hi',Finset.sum_insert hi,derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,ih]
    simp only [derivative_pow,derivative_sub,derivative_X,derivative_C,sub_zero,Nat.reduceSub,
      pow_one,mul_one,eval_mul,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
    field_simp [(ht i).ne']
    ring

private lemma sq_factor (R : ℝ[X]) (u : ℝ) (h : R.eval u=0) (hd : R.derivative.eval u=0) :
    (X-C u)^2 ∣ R := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr h
  have hz : Q.eval u=0 := by
    simpa [hQ,derivative_mul] using hd
  obtain ⟨D,hD⟩ := dvd_iff_isRoot.mpr hz
  exact ⟨D,by rw [hQ,hD,pow_two,mul_assoc]⟩

lemma remainder_identity {n : ℕ} (t : Fin n → ℝ) (p : ℝ[X]) (hdist : Function.Injective t)
    (ht : ∀ i, 0<t i) (hp : Interpolates p t) (x : ℝ) :
    (1-x^2*p.eval x)*(∏ i,(t i)^2) =
      (1+2*x*∑ i,(t i)⁻¹)*(∏ i,(x-t i)^2) := by
  let R : ℝ[X] := 1-X^2*p
  let G := nodal t univ
  let D := ∏ i,(t i)^2
  let L := ∑ i,(t i)⁻¹
  have hD : 0<D := prod_pos fun i _ => sq_pos_of_pos (ht i)
  have hG0 : G.eval 0=D := by simp [G,nodal_eval,D]
  have hG' : G.derivative.eval 0 = (-2*L)*D := by simpa only [← hG0] using nodal_deriv t ht univ
  have hR0 : R.eval 0=1 := by simp [R]
  have hR' : R.derivative.eval 0=0 := by simp [R,derivative_mul]
  have hdiv : G ∣ R := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact (isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr (hdist.ne hij)).isUnit)).pow
    · intro i
      obtain ⟨hv,hd⟩ := hp.2 i
      apply sq_factor
      · simp [R,hv,(ht i).ne']
      · simp [R,derivative_mul,hv,hd]
        field_simp [(ht i).ne']
        ring
  obtain ⟨Q,hQ⟩ := hdiv
  have q0 : D*Q.eval 0=1 := by simpa only [hQ,eval_mul,hG0] using hR0
  have q1 : (-2*L)*D*Q.eval 0+D*Q.derivative.eval 0=0 := by
    simpa only [hQ,derivative_mul,eval_add,eval_mul,hG0,hG'] using hR'
  have hg : G≠0 := by intro e;rw [e,eval_zero] at hG0;linarith
  have hq : Q≠0 := by intro e;simp [e] at q0
  have hgdeg : G.natDegree=2*n := by
    change (∏ i, (X-C (t i))^2).natDegree=_
    rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C _).pow _)]
    simp [natDegree_pow,Nat.mul_comm]
  have hrdeg : R.natDegree ≤ 2*n+1 := by
    apply natDegree_sub_le _ _ |>.trans
    apply max_le (by simp)
    apply natDegree_mul_le.trans
    have := hp.1
    simp only [natDegree_X_pow];omega
  have hqdeg : Q.natDegree<2 := by rw [hQ,natDegree_mul hg hq,hgdeg] at hrdeg;omega
  have hlinear : Q.eval x=Q.eval 0+Q.derivative.eval 0*x := by
    rw [eval_eq_sum_range' hqdeg]
    simp [Finset.sum_range_succ, ← coeff_zero_eq_eval_zero,coeff_derivative]
  have he := congrArg (Polynomial.eval x) hQ
  change R.eval x=(G*Q).eval x at he
  rw [eval_mul,nodal_eval, hlinear] at he
  change (1-x^2*p.eval x)*D=(1+2*x*L)*_
  have hrx : R.eval x=1-x^2*p.eval x := by simp [R]
  rw [← hrx,he]
  have hqd : D*Q.derivative.eval 0=2*L := by
    linear_combination q1 + 2*L*q0
  linear_combination (∏ i,(x-t i)^2)*(q0+x*hqd)

end
end OMA.S_mo_221284

namespace OMA.S_mo_221284
open Finset Filter
noncomputable section

lemma point_pos {n} (t : Fin n → ℝ) (x : ℝ) (ht : ∀ i,0<t i) (hx : 0<x) :
    0<point t x := by
  have hsum : 0≤∑ i,(t i)⁻¹ := sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  have hprod : 0<∏ i,(t i)^2 := prod_pos fun i _ => sq_pos_of_pos (ht _)
  unfold point
  positivity

lemma point_power {n} (t : Fin n → ℝ) (x : ℝ) (ht : ∀ i,0<t i) (hx : 0<x) :
    (point t x)^(2*n+2) = ((2*n+1:ℕ):ℝ)*x^2*(∏ i,(t i)^2)/(1+2*x*∑ i,(t i)⁻¹) := by
  have hsum : 0≤∑ i,(t i)⁻¹ := sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  have hprod : 0<∏ i,(t i)^2 := prod_pos fun i _ => sq_pos_of_pos (ht _)
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

lemma point_scaled_power {n} (t : Fin n → ℝ) (x ε : ℝ) (ht : ∀ i,0<t i) (hx : 0<x) (hε : 0<ε) :
    (point t x/ε)^(2*n+2) =
      ((2*n+1:ℕ):ℝ)*(x/ε)^2*(∏ i,(t i/ε)^2)/(1+2*(x/ε)*∑ i,(t i/ε)⁻¹) := by
  rw [div_pow,point_power t x ht hx]
  have he : (∑ i,(t i/ε)⁻¹)=ε*(∑ i,(t i)⁻¹) := by simp [Finset.mul_sum,div_eq_mul_inv]
  have hp : (∏ i,(t i/ε)^2)=(∏ i,(t i)^2)/(ε^2)^n := by
    simp only [div_pow,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [he,hp,show 2*(x/ε)*(ε*∑ i,(t i)⁻¹)=2*x*∑ i,(t i)⁻¹ by field_simp]
  rw [pow_add,pow_mul]
  field_simp

private lemma sandwich {n} (T : Fin n → ℝ) (X : ℝ) (hT : ∀ i,1≤T i) (hX : 1≤X) :
    let D := ∏ i,(T i)^2
    let H := ((2*n+1:ℕ):ℝ)*X^2*D/(1+2*X*∑ i,(T i)⁻¹)
    X*D≤H ∧ H≤((2*n+1:ℕ):ℝ)*(X*D)^2 := by
  have hx : 0<X := lt_of_lt_of_le zero_lt_one hX
  let D := ∏ i,(T i)^2
  let L := ∑ i,(T i)⁻¹
  let C : ℝ := 2*n+1
  have hD : 1≤D := Finset.one_le_prod (fun i _ => one_le_pow₀ (hT i))
  have hL : 0≤L := sum_nonneg fun i _ => inv_nonneg.mpr (zero_le_one.trans (hT i))
  have hLn : L≤n := by
    calc _ ≤ ∑ _ : Fin n,(1:ℝ) := sum_le_sum fun i _ => inv_le_one_of_one_le₀ (hT i)
         _ = _ := by simp
  have hden : 0<1+2*X*L := by positivity
  have hC : 0≤C := by dsimp [C];positivity
  have hCn : ((2*n+1:ℕ):ℝ)=C := by push_cast; rfl
  change X*D ≤ _ ∧ _ ≤ _*(X*D)^2
  rw [hCn]
  constructor
  · apply (le_div_iff₀ hden).mpr
    have hu : 1+2*X*L≤C*X := by
      dsimp [C];nlinarith [mul_le_mul_of_nonneg_left hLn hx.le]
    nlinarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hx.le (zero_le_one.trans hD))]
  · apply (div_le_iff₀ hden).mpr
    have hD₂ : D≤D^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hD) (zero_le_one.trans hD)]
    calc C*X^2*D ≤ C*(X*D)^2 := by
           nlinarith only [mul_le_mul_of_nonneg_left hD₂ (mul_nonneg hC (sq_nonneg X))]
         _ ≤ _ := by
           apply le_mul_of_one_le_right (mul_nonneg hC (sq_nonneg _))
           nlinarith [mul_nonneg hx.le hL]

private lemma power_tendsto (f : ℕ → ℝ) (hf : ∀ i,0≤f i) (k : ℕ) (hk : k≠0) :
    Tendsto (fun i => f i^k) atTop atTop ↔ Tendsto f atTop atTop := by
  constructor
  · intro h
    have hp : 0<(k:ℝ)⁻¹ := by positivity
    simpa only [Function.comp_def,Real.pow_rpow_inv_natCast (hf _) hk] using (tendsto_rpow_atTop hp).comp h
  · intro h;exact (tendsto_pow_atTop hk).comp h

lemma scale_limit (n : ℕ) (ε x : ℕ → ℝ) (t : ℕ → Fin n → ℝ)
    (h : ∀ j, 0<ε j ∧ ε j≤x j ∧ x j≤1 ∧ ∀ i, ε j≤t j i ∧ t j i≤1) :
    Tendsto (fun j => point (t j) (x j)/ε j) atTop atTop ↔
       Tendsto (fun j => scale (ε j) (x j) (t j)) atTop atTop := by
  let f j := point (t j) (x j)/ε j
  let g j := scale (ε j) (x j) (t j)
  let C : ℝ := ((2*n+1:ℕ):ℝ)
  have hC : 0<C := by dsimp [C];positivity
  have hf j : 0≤f j := (div_pos (point_pos _ _ (fun i => (h j).1.trans_le ((h j).2.2.2 i).1)
    ((h j).1.trans_le (h j).2.1)) (h j).1).le
  have hg j : 0≤g j := mul_nonneg (div_nonneg ((h j).1.le.trans (h j).2.1) (h j).1.le)
    (prod_nonneg (fun i _ => sq_nonneg _))
  have hb j : g j≤(f j)^(2*n+2) ∧ (f j)^(2*n+2)≤C*(g j)^2 := by
    change scale _ _ _ ≤ (point _ _ / _)^_ ∧ (point _ _ / _)^_≤_
    rw [point_scaled_power _ _ _ (fun i => (h j).1.trans_le ((h j).2.2.2 i).1)
      ((h j).1.trans_le (h j).2.1) (h j).1]
    exact sandwich _ _ (fun i => (one_le_div (h j).1).mpr ((h j).2.2.2 i).1)
      ((one_le_div (h j).1).mpr (h j).2.1)
  change Tendsto f atTop atTop ↔ Tendsto g atTop atTop
  rw [← power_tendsto f hf (2*n+2) (by omega)]
  constructor
  · intro ht
    have hu := tendsto_atTop_mono (fun j => (hb j).2) ht
    apply (power_tendsto g hg 2 (by norm_num)).mp
    simpa [← mul_assoc,hC.ne'] using hu.const_mul_atTop' (inv_pos.mpr hC)
  · exact tendsto_atTop_mono (fun j => (hb j).1)
end
end OMA.S_mo_221284

namespace OMA.S_mo_221284
open Polynomial Finset Filter
noncomputable section
private lemma exact_point {n : ℕ} (t : Fin n → ℝ) (p : ℝ[X]) (x τ : ℝ)
    (hdist : Function.Injective t) (ht : ∀ i,0<t i) (hp : Interpolates p t)
    (hx : 0<x) (hnot : ∀ i,x≠t i) (hτ : 0<τ) : Remainder p t x τ ↔ τ=point t x := by
  let V := ∏ i,(x-t i)^2
  let D := ∏ i,(t i)^2
  let B := 1+2*x*∑ i,(t i)⁻¹
  let C : ℝ := ((2*n+1:ℕ):ℝ)
  let H := 1-x^2*p.eval x
  let T := τ^(2*n+2)
  have hV : V≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hnot i)))
  have hD : D≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i).ne')
  have hsum : 0≤∑ i,(t i)⁻¹ := sum_nonneg fun i _ => inv_nonneg.mpr (ht i).le
  have hB : B≠0 := by dsimp [B];positivity
  have hT : T≠0 := pow_ne_zero _ hτ.ne'
  have hH : H*D=B*V := remainder_identity t p hdist ht hp x
  have hrem : Remainder p t x τ ↔ H*T=C*x^2*V := by
    change 1 / x^2=p.eval x+C/T*V ↔ (1-x^2*p.eval x)*T=C*x^2*V
    field_simp [hx.ne',hT]
    constructor <;> intro h <;> linarith only [h]
  rw [hrem,← pow_left_inj₀ hτ.le (point_pos t x ht hx).le (show 2*n+2 ≠ 0 by omega),point_power t x ht hx]
  change H*T=C*x^2*V ↔ T=C*x^2*D/B
  rw [eq_div_iff hB]
  constructor
  · intro h
    apply mul_right_cancel₀ hV
    linear_combination D*h - T*hH
  · intro h
    apply mul_right_cancel₀ hD
    linear_combination V*h + T*hH

theorem solution : type_of% @OMA.S_mo_221284.main :=
  ⟨fun _ t p x τ => exact_point t p x τ, fun n ε x t _ h => scale_limit n ε x t h⟩
end
end OMA.S_mo_221284

theorem OMA.solution : type_of% @OMA.S_mo_221284.main := OMA.S_mo_221284.solution
