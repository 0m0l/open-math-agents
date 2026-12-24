import OMAStatements.S_mo_118128
import Mathlib
section PartR
namespace OMA.R_mo_118128_R1
open OMA.S_mo_118128 GenContFract
theorem inv_stream {x:ℝ} (hx:1 < x) (t:ℕ) :
    IntFractPair.stream x⁻¹ (t+1)= IntFractPair.stream x t:=by
  have hp:0 < x⁻¹:=inv_pos.mpr (by linarith)
  have hf:Int.fract x⁻¹= x⁻¹:=
    Int.fract_eq_self.mpr ⟨hp.le,inv_lt_one_of_one_lt₀ hx⟩
  induction t with
  | zero=> simp [IntFractPair.stream,IntFractPair.of,hf,hp.ne']
  | succ t ih =>
    exact congrArg (fun z:Option (IntFractPair ℝ)=> z.bind fun a =>
      if a.fr=0 then none else some (IntFractPair.of a.fr⁻¹)) ih
theorem inverse_period {x:ℝ} (hx:1 < x) (p:ℕ) :
    HasPeriod x⁻¹ p↔ HasPeriod x p:=by
  constructor
  · rintro ⟨base,step,hp,off,h⟩
    refine ⟨fun i=> base i+(step i:ℤ),step,hp,off+p-1,?_⟩
    intro b i
    have idx:off+p-1+ b*p+ i.val+1= off+(b+1)*p+ i.val:=by
      rw [Nat.add_mul]
      omega
    have hs:=inv_stream hx (off+p-1+ b*p+ i.val)
    rw [idx] at hs
    rw [← hs,h]
    push_cast
    congr 1
    ring
  · rintro ⟨base,step,hp,off,h⟩
    refine ⟨base,step,hp,off+1,?_⟩
    intro b i
    rw [show off+1+b*p+i.val=(off+b*p+i.val)+1 by omega,inv_stream hx,h]
theorem positive_exponents (hexp:ExponentialTransforms)
    (hnecessary:∀ r:ℚ,0 < r→(∃ p,HasPeriod (Real.exp (r:ℝ)) p) →
      ∃ k:ℤ,2 / r=(k:ℚ)) (r:ℚ) (hr:0 < r) :
    (∃ p,HasPeriod (Real.exp (r:ℝ)) p)↔ ∃ k:ℤ,2 / r=(k:ℚ):=by
  refine ⟨hnecessary r hr,?_⟩
  rintro ⟨k,hk⟩
  have hkpos:0 < k:=by
    exact_mod_cast (show (0:ℚ) < k by rw [← hk]; positivity)
  have hkn:(k.toNat:ℤ)= k:=Int.toNat_of_nonneg hkpos.le
  have hknq:(k.toNat:ℚ)=(k:ℚ):=by exact_mod_cast hkn
  have hn:0 < k.toNat:=by omega
  have hrt:(2:ℚ) / k.toNat= r:=by
    rw [hknq]
    apply (div_eq_iff (by exact_mod_cast hkpos.ne':(k:ℚ)≠0)).2
    simpa [mul_comm] using ((div_eq_iff hr.ne').1 hk)
  have hreal:(2:ℝ) / k.toNat=(r:ℝ):=by
    simpa using congrArg (fun z:ℚ=>(z:ℝ)) hrt
  obtain ⟨p,base,step,he,_⟩:=hexp k.toNat hn 1 0 0 1 (by decide)
  refine ⟨p,base,step,?_⟩
  simpa [mobiusTransform,hreal] using he
def H1:Prop:=ExponentialTransforms
def H2:Prop:=TangentTransforms
def H3:Prop:=∀ r:ℚ,0 < r→(∃ p,HasPeriod (Real.exp (r:ℝ)) p) →
  ∃ k:ℤ,2 / r=(k:ℚ)
def H4:Prop:=RationalMultiples
theorem main:H1→ H2→ H3→ H4→ type_of% @OMA.S_mo_118128.main:=by
  intro h1 h2 h3 h4
  refine ⟨h1,h2,?_,h4⟩
  intro r hr
  rcases hr.lt_or_gt with hneg | hpos
  · have hh:=positive_exponents h1 h3 (-r) (by linarith)
    have hgt:1 < Real.exp ((-r:ℚ):ℝ):=Real.one_lt_exp_iff.mpr (by exact_mod_cast neg_pos.mpr hneg)
    have hp (p:ℕ):HasPeriod (Real.exp (r:ℝ)) p↔ HasPeriod (Real.exp ((-r:ℚ):ℝ)) p:=by
      simpa [Real.exp_neg] using inverse_period hgt p
    have hi:(∃ k:ℤ,2 / (-r)=(k:ℚ))↔ ∃ k:ℤ,2 / r=(k:ℚ):=by
      constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨-k,?_⟩
      · simpa [div_neg] using congrArg Neg.neg hk
      · simpa [div_neg] using congrArg Neg.neg hk
    exact (exists_congr hp).trans (hh.trans hi)
  · exact positive_exponents h1 h3 r hpos
end OMA.R_mo_118128_R1
end PartR

section PartH1
namespace OMA.P_mo_118128_R1_H1
open OMA.S_mo_118128 GenContFract
def oddProd (k m:ℕ):ℕ:=
  ∏ j ∈ Finset.range m,(2* k+2* j+1)
lemma oddProd_succ (k m:ℕ) :
    oddProd k (m+1)= oddProd k m*(2* k+2* m+1):=by
  simp [oddProd,Finset.prod_range_succ]
lemma oddProd_succ' (k m:ℕ) :
    oddProd k (m+1)=(2* k+1)* oddProd (k+1) m:=by
  unfold oddProd
  rw [Finset.prod_range_succ']
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_comm (∏ j ∈ Finset.range m,_)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  ring
lemma oddProd_pos (k m:ℕ):0 < oddProd k m:=by
  unfold oddProd
  apply Finset.prod_pos
  intro j _
  omega
lemma oddProd_mono (k m:ℕ):oddProd k m ≤ oddProd (k+1) m:=by
  unfold oddProd
  apply Finset.prod_le_prod
  · intro j _; omega
  · intro j _; omega
lemma factorial_two_mul (m:ℕ) :
    m.factorial*2^ m* oddProd 0 m=(2* m).factorial:=by
  induction m with
  | zero=> simp [oddProd]
  | succ m ih =>
    rw [Nat.factorial_succ,pow_succ,oddProd_succ]
    have h2:(2*(m+1)).factorial=(2* m+2)*((2* m+1)*(2* m).factorial):=by
      rw [show 2*(m+1)=(2* m+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    rw [h2,← ih]
    ring
lemma factorial_two_mul_add_one (m:ℕ) :
    m.factorial*2^ m* oddProd 1 m=(2* m+1).factorial:=by
  induction m with
  | zero=> simp [oddProd]
  | succ m ih =>
    rw [Nat.factorial_succ,pow_succ,oddProd_succ]
    have h2:(2*(m+1)+1).factorial =
        (2* m+3)*((2* m+2)*(2* m+1).factorial):=by
      rw [show 2*(m+1)+1=(2* m+2)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    rw [h2,← ih]
    ring
noncomputable def lamTerm (x:ℝ) (k m:ℕ):ℝ:=
  (x^2 / 2)^ m / ((m.factorial:ℝ)*(oddProd k m:ℝ))
lemma lamTerm_nonneg (x:ℝ) (k m:ℕ):0 ≤ lamTerm x k m:=by
  unfold lamTerm
  have h1:0 ≤ (x^2 / 2)^ m:=by positivity
  have h2:(0:ℝ) < (m.factorial:ℝ)*(oddProd k m:ℝ):=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Nat.cast_pos.mpr (oddProd_pos k m))
  exact div_nonneg h1 h2.le
lemma lamTerm_le_exp (x:ℝ) (k m:ℕ) :
    lamTerm x k m ≤ (x^2 / 2)^ m / (m.factorial:ℝ):=by
  unfold lamTerm
  have h1:0 ≤ (x^2 / 2)^ m:=by positivity
  have hfac:(0:ℝ) < (m.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop:(1:ℝ) ≤ (oddProd k m:ℝ):=by exact_mod_cast oddProd_pos k m
  exact div_le_div_of_nonneg_left h1 hfac (le_mul_of_one_le_right hfac.le hop)
lemma summable_lamTerm (x:ℝ) (k:ℕ):Summable (lamTerm x k):=
  Summable.of_nonneg_of_le (lamTerm_nonneg x k) (lamTerm_le_exp x k)
    (Real.summable_pow_div_factorial (x^2 / 2))
noncomputable def lamG (x:ℝ) (k:ℕ):ℝ:=
  ∑' m:ℕ,lamTerm x k m
lemma one_le_lamG (x:ℝ) (k:ℕ):1 ≤ lamG x k:=by
  have h0:lamTerm x k 0=1:=by simp [lamTerm,oddProd]
  calc
    (1:ℝ)= lamTerm x k 0:=h0.symm
    _ ≤ ∑' m:ℕ,lamTerm x k m:=
      (summable_lamTerm x k).le_tsum 0 (fun m _=> lamTerm_nonneg x k m)
lemma lamG_pos (x:ℝ) (k:ℕ):0 < lamG x k:=by
  linarith [one_le_lamG x k]
lemma lamG_antitone_step (x:ℝ) (k:ℕ):lamG x (k+1) ≤ lamG x k:=by
  unfold lamG
  apply (summable_lamTerm x (k+1)).tsum_le_tsum _ (summable_lamTerm x k)
  intro m
  unfold lamTerm
  have h1:0 ≤ (x^2 / 2)^ m:=by positivity
  have hfac:(0:ℝ) < (m.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop:(0:ℝ) < (oddProd k m:ℝ):=Nat.cast_pos.mpr (oddProd_pos k m)
  have hle:(oddProd k m:ℝ) ≤ (oddProd (k+1) m:ℝ):=by
    exact_mod_cast oddProd_mono k m
  exact div_le_div_of_nonneg_left h1 (mul_pos hfac hop)
    (mul_le_mul_of_nonneg_left hle hfac.le)
lemma lamTerm_diff (x:ℝ) (k m:ℕ) :
    lamTerm x k (m+1) - lamTerm x (k+1) (m+1) =
      x^2 / (((2* k+1:ℕ):ℝ)*((2* k+3:ℕ):ℝ))* lamTerm x (k+2) m:=by
  unfold lamTerm
  have h1:(oddProd k (m+1):ℝ)=((2* k+1:ℕ):ℝ)*(oddProd (k+1) m:ℝ):=by
    exact_mod_cast oddProd_succ' k m
  have h2:(oddProd (k+1) (m+1):ℝ) =
      (oddProd (k+1) m:ℝ)*((2* k+2* m+3:ℕ):ℝ):=by
    have:=oddProd_succ (k+1) m
    have heq:2*(k+1)+2* m+1=2* k+2* m+3:=by omega
    rw [heq] at this
    exact_mod_cast this
  have h3:(oddProd (k+1) (m+1):ℝ) =
      ((2* k+3:ℕ):ℝ)*(oddProd (k+2) m:ℝ):=by
    have:=oddProd_succ' (k+1) m
    have heq:2*(k+1)+1=2* k+3:=by omega
    rw [heq] at this
    exact_mod_cast this
  have hfac:((m+1).factorial:ℝ)=((m+1:ℕ):ℝ)*(m.factorial:ℝ):=by
    exact_mod_cast Nat.factorial_succ m
  have h_op1:(oddProd (k+1) m:ℝ)≠0:=by exact_mod_cast (oddProd_pos (k+1) m).ne'
  have h_op2:(oddProd (k+2) m:ℝ)≠0:=by exact_mod_cast (oddProd_pos (k+2) m).ne'
  have h_facm:(m.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos m).ne'
  have h_m1:((m+1:ℕ):ℝ)≠0:=by positivity
  have h_2k1:((2* k+1:ℕ):ℝ)≠0:=by positivity
  have h_2k3:((2* k+3:ℕ):ℝ)≠0:=by positivity
  have h_2km3:((2* k+2* m+3:ℕ):ℝ)≠0:=by positivity
  have h_rel:(oddProd (k+1) m:ℝ)*(2*(k:ℝ)+2*(m:ℝ)+3) =
      (2*(k:ℝ)+3)*(oddProd (k+2) m:ℝ):=by
    have:=h2.symm.trans h3
    push_cast at this
    exact this
  rw [h1,h2,hfac,pow_succ]
  push_cast
  field_simp
  linear_combination -2* x^2*(x^2 / 2)^ m*((m:ℝ)+1)* h_rel
lemma lamG_recurrence (x:ℝ) (k:ℕ) :
    lamG x k - lamG x (k+1) =
      x^2 / (((2* k+1:ℕ):ℝ)*((2* k+3:ℕ):ℝ))* lamG x (k+2):=by
  unfold lamG
  rw [← (summable_lamTerm x k).tsum_sub (summable_lamTerm x (k+1))]
  have hsub:Summable (fun m=> lamTerm x k m - lamTerm x (k+1) m):=
    (summable_lamTerm x k).sub (summable_lamTerm x (k+1))
  rw [hsub.tsum_eq_zero_add]
  have h0:lamTerm x k 0 - lamTerm x (k+1) 0=0:=by simp [lamTerm,oddProd]
  rw [h0,zero_add]
  simp_rw [lamTerm_diff x k]
  rw [tsum_mul_left]
lemma hasSum_real_exp (x:ℝ) :
    HasSum (fun n:ℕ=> x^ n / (n.factorial:ℝ)) (Real.exp x):=by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℝ) x
lemma lamG_zero_eq_cosh (x:ℝ):lamG x 0= Real.cosh x:=by
  have hexp1:=hasSum_real_exp x
  have hexp2:=hasSum_real_exp (-x)
  have hsum:HasSum (fun n:ℕ=>(x^ n+(-x)^ n) / (2*(n.factorial:ℝ))) (Real.cosh x):=by
    rw [Real.cosh_eq]
    refine ((hexp1.add hexp2).div_const 2).congr_fun fun n=> ?_
    ring
  have hterm:∀ m:ℕ,lamTerm x 0 m= x^(2* m) / ((2* m).factorial:ℝ):=by
    intro m
    unfold lamTerm
    have hfac:((2* m).factorial:ℝ)=(m.factorial:ℝ)*2^ m*(oddProd 0 m:ℝ):=by
      exact_mod_cast (factorial_two_mul m).symm
    rw [hfac,div_pow,← pow_mul]
    ring
  have hbij:HasSum (fun m:ℕ=> lamTerm x 0 m) (Real.cosh x):=by
    refine (hasSum_iff_tendsto_nat_of_nonneg (lamTerm_nonneg x 0) _).mpr ?_
    have hsub:Filter.Tendsto (fun N:ℕ=> ∑ n ∈ Finset.range (2* N),
        (x^ n+(-x)^ n) / (2*(n.factorial:ℝ))) Filter.atTop (nhds (Real.cosh x)):=
      hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=> by omega⟩)
    refine hsub.congr fun N=> ?_
    induction N with
    | zero=> simp
    | succ N ih =>
      rw [Finset.sum_range_succ,← ih,show 2*(N+1)=(2* N+1)+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,hterm N]
      have hodd:x^(2* N+1)+(-x)^(2* N+1)=0:=by
        rw [Odd.neg_pow ⟨N,rfl⟩]; ring
      have heven:(-x)^(2* N)= x^(2* N):=Even.neg_pow ⟨N,by ring⟩ x
      rw [hodd,heven]
      ring
  exact hbij.tsum_eq
lemma mul_lamG_one_eq_sinh (x:ℝ):x* lamG x 1= Real.sinh x:=by
  have hexp1:=hasSum_real_exp x
  have hexp2:=hasSum_real_exp (-x)
  have hsum:HasSum (fun n:ℕ=>(x^ n - (-x)^ n) / (2*(n.factorial:ℝ))) (Real.sinh x):=by
    rw [Real.sinh_eq]
    refine ((hexp1.sub hexp2).div_const 2).congr_fun fun n=> ?_
    ring
  have hterm:∀ m:ℕ,x* lamTerm x 1 m= x^(2* m+1) / ((2* m+1).factorial:ℝ):=by
    intro m
    unfold lamTerm
    have hfac:((2* m+1).factorial:ℝ)=(m.factorial:ℝ)*2^ m*(oddProd 1 m:ℝ):=by
      exact_mod_cast (factorial_two_mul_add_one m).symm
    rw [hfac,div_pow,← pow_mul,pow_succ]
    ring
  have hsub:Filter.Tendsto (fun N:ℕ=> ∑ n ∈ Finset.range (2* N),
      (x^ n - (-x)^ n) / (2*(n.factorial:ℝ))) Filter.atTop (nhds (Real.sinh x)):=
    hsum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=> by omega⟩)
  have hmul:HasSum (fun m:ℕ=> x* lamTerm x 1 m) (x* lamG x 1):=
    (summable_lamTerm x 1).hasSum.mul_left x
  have heq:∀ N:ℕ,∑ m ∈ Finset.range N,x* lamTerm x 1 m =
      ∑ n ∈ Finset.range (2* N),(x^ n - (-x)^ n) / (2*(n.factorial:ℝ)):=by
    intro N
    induction N with
    | zero=> simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,show 2*(N+1)=(2* N+1)+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,hterm N]
      have hodd:(-x)^(2* N+1)= -(x^(2* N+1)):=Odd.neg_pow ⟨N,rfl⟩ x
      have heven:(-x)^(2* N)= x^(2* N):=Even.neg_pow ⟨N,by ring⟩ x
      rw [hodd,heven]
      ring
  exact tendsto_nhds_unique hmul.tendsto_sum_nat (hsub.congr fun N=>(heq N).symm)
noncomputable def lamT (n k:ℕ):ℝ:=
  (((2* k+1)* n:ℕ):ℝ)* lamG (1 / (n:ℝ)) k / lamG (1 / (n:ℝ)) (k+1)
lemma lamT_ge (n:ℕ) (hn:0 < n) (k:ℕ) :
    (((2* k+1)* n:ℕ):ℝ) ≤ lamT n k:=by
  unfold lamT
  have hg1:0 < lamG (1 / (n:ℝ)) (k+1):=lamG_pos _ _
  have hle:lamG (1 / (n:ℝ)) (k+1) ≤ lamG (1 / (n:ℝ)) k:=lamG_antitone_step _ _
  have hcoeff:(0:ℝ) ≤ (((2* k+1)* n:ℕ):ℝ):=by positivity
  rw [le_div_iff₀ hg1]
  exact mul_le_mul_of_nonneg_left hle hcoeff
lemma lamT_pos (n:ℕ) (hn:0 < n) (k:ℕ):0 < lamT n k:=by
  have h:=lamT_ge n hn k
  have hpos:(0:ℝ) < (((2* k+1)* n:ℕ):ℝ):=by positivity
  linarith
lemma lamT_rec (n:ℕ) (hn:0 < n) (k:ℕ) :
    lamT n k=(((2* k+1)* n:ℕ):ℝ)+1 / lamT n (k+1):=by
  unfold lamT
  have hn':(n:ℝ)≠0:=by positivity
  have hg1:lamG (1 / (n:ℝ)) (k+1)≠0:=(lamG_pos _ _).ne'
  have hg2:lamG (1 / (n:ℝ)) (k+2)≠0:=(lamG_pos _ _).ne'
  have h2k1:((2* k+1:ℕ):ℝ)≠0:=by positivity
  have h2k3:((2* k+3:ℕ):ℝ)≠0:=by positivity
  have hrec:=lamG_recurrence (1 / (n:ℝ)) k
  have hrec':(2*(k:ℝ)+1)*(2*(k:ℝ)+3)*(n:ℝ)^2 *
      (lamG (1 / (n:ℝ)) k - lamG (1 / (n:ℝ)) (k+1))= lamG (1 / (n:ℝ)) (k+2):=by
    push_cast at hrec
    field_simp at hrec
    linarith
  have heq:2*(k+1)+1=2* k+3:=by omega
  have heq2:k+1+1= k+2:=by omega
  rw [heq,heq2]
  push_cast
  field_simp
  linarith
lemma lamT_gt_one (n:ℕ) (hn:0 < n) (k:ℕ):1 < lamT n k:=by
  rw [lamT_rec n hn k]
  have h1:(1:ℝ) ≤ (((2* k+1)* n:ℕ):ℝ):=by
    exact_mod_cast Nat.mul_pos (by omega:0 < 2* k+1) hn
  have h2:0 < 1 / lamT n (k+1):=one_div_pos.mpr (lamT_pos n hn (k+1))
  linarith
lemma exp_eq_lamT_zero (n:ℕ) (hn:0 < n) :
    Real.exp (2 / (n:ℝ))=(lamT n 0+1) / (lamT n 0 - 1):=by
  have hn':(n:ℝ)≠0:=by positivity
  have h0:lamT n 0= Real.cosh (1 / (n:ℝ)) / Real.sinh (1 / (n:ℝ)):=by
    unfold lamT
    have hcosh:=lamG_zero_eq_cosh (1 / (n:ℝ))
    have hsinh:=mul_lamG_one_eq_sinh (1 / (n:ℝ))
    rw [hcosh]
    have hg1:lamG (1 / (n:ℝ)) 1=(n:ℝ)* Real.sinh (1 / (n:ℝ)):=by
      have:(1 / (n:ℝ))* lamG (1 / (n:ℝ)) 1= Real.sinh (1 / (n:ℝ)):=hsinh
      field_simp at this ⊢
      linarith
    rw [hg1]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    field_simp
  rw [h0,Real.cosh_eq,Real.sinh_eq]
  set e:ℝ:=Real.exp (1 / (n:ℝ))
  have he1:0 < e:=Real.exp_pos _
  have he2:Real.exp (-(1 / (n:ℝ)))= e⁻¹:=Real.exp_neg _
  have he3:Real.exp (2 / (n:ℝ))= e* e:=by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgt1:1 < e:=Real.one_lt_exp_iff.mpr (by positivity)
  have hne:e - e⁻¹≠0:=by
    have hinv:e⁻¹ < 1:=inv_lt_one_of_one_lt₀ hgt1
    linarith
  have hfrac:(e+ e⁻¹) / 2 / ((e - e⁻¹) / 2)=(e+ e⁻¹) / (e - e⁻¹):=by field_simp
  have h1:(e+ e⁻¹) / (e - e⁻¹)+1=2* e / (e - e⁻¹):=by
    rw [div_add_one hne]; ring
  have h2:(e+ e⁻¹) / (e - e⁻¹) - 1=2* e⁻¹ / (e - e⁻¹):=by
    rw [div_sub_one hne]; ring
  have hesq:e^2 - 1≠0:=by nlinarith
  rw [he2,he3,hfrac,h1,h2]
  field_simp
structure Mat2 where
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ
lemma Mat2.ext {M N:Mat2} (ha:M.a= N.a) (hb:M.b= N.b)
    (hc:M.c= N.c) (hd:M.d= N.d):M= N:=by
  cases M; cases N; simp_all
def Mat2.I:Mat2:=⟨1,0,0,1⟩
def Mat2.S (q:ℤ):Mat2:=⟨q,1,1,0⟩
def Mat2.mul (M N:Mat2):Mat2:=
  ⟨M.a* N.a+ M.b* N.c,M.a* N.b+ M.b* N.d,
   M.c* N.a+ M.d* N.c,M.c* N.b+ M.d* N.d⟩
def Mat2.det (M:Mat2):ℤ:=
  M.a* M.d - M.b* M.c
noncomputable def Mat2.act (M:Mat2) (y:ℝ):ℝ:=
  ((M.a:ℝ)* y+(M.b:ℝ)) / ((M.c:ℝ)* y+(M.d:ℝ))
lemma Mat2.mul_assoc (L M N:Mat2):(L.mul M).mul N= L.mul (M.mul N):=by
  cases L; cases M; cases N
  simp only [Mat2.mul,Mat2.mk.injEq]
  refine ⟨by ring,by ring,by ring,by ring⟩
lemma Mat2.I_mul (M:Mat2):Mat2.I.mul M= M:=by
  cases M; simp [Mat2.I,Mat2.mul]
lemma Mat2.det_mul (M N:Mat2):(M.mul N).det= M.det* N.det:=by
  cases M; cases N; simp only [Mat2.mul,Mat2.det]; ring
lemma Mat2.det_S (q:ℤ):(Mat2.S q).det= -1:=by
  simp [Mat2.S,Mat2.det]
lemma Mat2.det_I:Mat2.I.det=1:=by
  simp [Mat2.I,Mat2.det]
lemma Mat2.I_act (y:ℝ):Mat2.I.act y= y:=by
  simp [Mat2.I,Mat2.act]
lemma Mat2.S_act (q:ℤ) {y:ℝ} (hy:y≠0) :
    (Mat2.S q).act y=(q:ℝ)+1 / y:=by
  simp only [Mat2.S,Mat2.act,Int.cast_one,Int.cast_zero,one_mul,add_zero]
  field_simp
lemma Mat2.mul_act (M N:Mat2) {y:ℝ}
    (hN:(N.c:ℝ)* y+(N.d:ℝ)≠0) :
    (M.mul N).act y= M.act (N.act y):=by
  simp only [Mat2.mul,Mat2.act,Int.cast_add,Int.cast_mul]
  field_simp
  ring
def Mat2.listProd:List ℤ→ Mat2
  | []=> Mat2.I
  | q :: qs=>(Mat2.S q).mul (Mat2.listProd qs)
lemma Mat2.det_listProd (l:List ℤ) :
    (Mat2.listProd l).det=(-1:ℤ)^ l.length:=by
  induction l with
  | nil=> simp [Mat2.listProd,Mat2.det_I]
  | cons q qs ih =>
    simp only [Mat2.listProd,List.length_cons,Mat2.det_mul,Mat2.det_S,ih,pow_succ']
lemma stream_add_inv_zero (q:ℤ) {y:ℝ} (hy:1 < y) :
    IntFractPair.stream ((q:ℝ)+1 / y) 0= some ⟨q,1 / y⟩:=by
  have hy0:0 < y:=by linarith
  have h1:0 < 1 / y:=one_div_pos.mpr hy0
  have h2:1 / y < 1:=(div_lt_one hy0).mpr hy
  have hfl : ⌊(q:ℝ)+1 / y⌋ = q:=by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr:Int.fract ((q:ℝ)+1 / y)=1 / y:=by
    rw [Int.fract,hfl]
    ring
  rw [IntFractPair.stream,IntFractPair.of,hfl,hfr]
lemma stream_add_inv_succ (q:ℤ) {y:ℝ} (hy:1 < y) (t:ℕ) :
    IntFractPair.stream ((q:ℝ)+1 / y) (t+1)= IntFractPair.stream y t:=by
  have hy0:0 < y:=by linarith
  have h1:0 < 1 / y:=one_div_pos.mpr hy0
  have h2:1 / y < 1:=(div_lt_one hy0).mpr hy
  have hfl : ⌊(q:ℝ)+1 / y⌋ = q:=by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr:Int.fract ((q:ℝ)+1 / y)=1 / y:=by
    rw [Int.fract,hfl]
    ring
  induction t with
  | zero =>
    change (IntFractPair.stream ((q:ℝ)+1 / y) 0).bind
      (fun a=> if a.fr=0 then none else some (IntFractPair.of a.fr⁻¹)) =
      some (IntFractPair.of y)
    rw [stream_add_inv_zero q hy]
    simp [hy0.ne']
  | succ t ih =>
    exact congrArg (fun z:Option (IntFractPair ℝ)=> z.bind fun a =>
      if a.fr=0 then none else some (IntFractPair.of a.fr⁻¹)) ih
lemma listProd_nonneg_cd (l:List ℤ) (hl:∀ d ∈ l,1 ≤ d) :
    0 ≤ (Mat2.listProd l).a∧0 ≤ (Mat2.listProd l).b ∧
    0 ≤ (Mat2.listProd l).c∧0 ≤ (Mat2.listProd l).d ∧
    1 ≤ (Mat2.listProd l).a+(Mat2.listProd l).b ∧
    1 ≤ (Mat2.listProd l).c+(Mat2.listProd l).d ∧
    1 ≤ (Mat2.listProd l).b+(Mat2.listProd l).d:=by
  induction l with
  | nil=> simp [Mat2.listProd,Mat2.I]
  | cons q qs ih =>
    have hq:1 ≤ q:=hl q (List.mem_cons_self ..)
    have hqs:∀ d ∈ qs,1 ≤ d:=fun d hd=> hl d (List.mem_cons_of_mem q hd)
    obtain ⟨ha,hb,hc,hd,hab,hcd,hbd⟩:=ih hqs
    simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero]
    refine ⟨by nlinarith,by nlinarith,ha,hb,by nlinarith,hab,by nlinarith⟩
lemma listProd_act_gt_one (l:List ℤ) (hne:l≠[])
    (hl:∀ d ∈ l,1 ≤ d) {y:ℝ} (hy:1 < y) :
    1 < (Mat2.listProd l).act y:=by
  cases l with
  | nil=> contradiction
  | cons q qs =>
    have hq:1 ≤ q:=hl q (List.mem_cons_self ..)
    have hqs:∀ d ∈ qs,1 ≤ d:=fun d hd=> hl d (List.mem_cons_of_mem q hd)
    obtain ⟨ha,hb,hc,hd,hab,hcd,_⟩:=listProd_nonneg_cd qs hqs
    have hden:0 < ((Mat2.listProd qs).c:ℝ)* y+((Mat2.listProd qs).d:ℝ):=by
      have hc':(0:ℝ) ≤ (Mat2.listProd qs).c:=by exact_mod_cast hc
      have hd':(0:ℝ) ≤ (Mat2.listProd qs).d:=by exact_mod_cast hd
      have hcd':(1:ℝ) ≤ ((Mat2.listProd qs).c:ℝ)+((Mat2.listProd qs).d:ℝ):=by
        exact_mod_cast hcd
      nlinarith
    have hnum:0 < ((Mat2.listProd qs).a:ℝ)* y+((Mat2.listProd qs).b:ℝ):=by
      have ha':(0:ℝ) ≤ (Mat2.listProd qs).a:=by exact_mod_cast ha
      have hb':(0:ℝ) ≤ (Mat2.listProd qs).b:=by exact_mod_cast hb
      have hab':(1:ℝ) ≤ ((Mat2.listProd qs).a:ℝ)+((Mat2.listProd qs).b:ℝ):=by
        exact_mod_cast hab
      nlinarith
    have hy':0 < (Mat2.listProd qs).act y:=div_pos hnum hden
    rw [Mat2.listProd,Mat2.mul_act _ _ hden.ne',Mat2.S_act _ hy'.ne']
    have hq':(1:ℝ) ≤ (q:ℝ):=by exact_mod_cast hq
    have hinv:0 < 1 / (Mat2.listProd qs).act y:=one_div_pos.mpr hy'
    linarith
lemma stream_listProd_shift (l:List ℤ) (hl:∀ d ∈ l.tail,1 ≤ d)
    {y:ℝ} (hy:1 < y) (j:ℕ) :
    IntFractPair.stream ((Mat2.listProd l).act y) (l.length+ j)= IntFractPair.stream y j:=by
  induction l with
  | nil=> simp [Mat2.listProd,Mat2.I_act]
  | cons q qs ih =>
    have hqs_all:∀ d ∈ qs,1 ≤ d:=fun d hd=> hl d hd
    have hqs_tail:∀ d ∈ qs.tail,1 ≤ d:=fun d hd=> hqs_all d (List.mem_of_mem_tail hd)
    obtain ⟨_,_,hc,hd,_,hcd,_⟩:=listProd_nonneg_cd qs hqs_all
    have hden:0 < ((Mat2.listProd qs).c:ℝ)* y+((Mat2.listProd qs).d:ℝ):=by
      have hc':(0:ℝ) ≤ (Mat2.listProd qs).c:=by exact_mod_cast hc
      have hd':(0:ℝ) ≤ (Mat2.listProd qs).d:=by exact_mod_cast hd
      have hcd':(1:ℝ) ≤ ((Mat2.listProd qs).c:ℝ)+((Mat2.listProd qs).d:ℝ):=by
        exact_mod_cast hcd
      nlinarith
    have hy':1 < (Mat2.listProd qs).act y:=by
      cases qs with
      | nil=> simpa [Mat2.listProd,Mat2.I_act] using hy
      | cons q₁ qs'=> exact listProd_act_gt_one (q₁ :: qs') (List.cons_ne_nil _ _) hqs_all hy
    rw [Mat2.listProd,Mat2.mul_act _ _ hden.ne',Mat2.S_act _ (by linarith)]
    rw [List.length_cons,show qs.length+1+ j=(qs.length+ j)+1 by omega]
    rw [stream_add_inv_succ q hy' (qs.length+ j)]
    exact ih hqs_tail
lemma stream_listProd_digit (l:List ℤ) (hl:∀ d ∈ l.tail,1 ≤ d)
    {y:ℝ} (hy:1 < y) (i:ℕ) (hi:i < l.length) :
    (IntFractPair.stream ((Mat2.listProd l).act y) i).map (fun p=> p.b)= some l[i]:=by
  induction l generalizing i with
  | nil=> simp at hi
  | cons q qs ih =>
    have hqs_all:∀ d ∈ qs,1 ≤ d:=fun d hd=> hl d hd
    have hqs_tail:∀ d ∈ qs.tail,1 ≤ d:=fun d hd=> hqs_all d (List.mem_of_mem_tail hd)
    obtain ⟨_,_,hc,hd,_,hcd,_⟩:=listProd_nonneg_cd qs hqs_all
    have hden:0 < ((Mat2.listProd qs).c:ℝ)* y+((Mat2.listProd qs).d:ℝ):=by
      have hc':(0:ℝ) ≤ (Mat2.listProd qs).c:=by exact_mod_cast hc
      have hd':(0:ℝ) ≤ (Mat2.listProd qs).d:=by exact_mod_cast hd
      have hcd':(1:ℝ) ≤ ((Mat2.listProd qs).c:ℝ)+((Mat2.listProd qs).d:ℝ):=by
        exact_mod_cast hcd
      nlinarith
    have hy':1 < (Mat2.listProd qs).act y:=by
      cases qs with
      | nil=> simpa [Mat2.listProd,Mat2.I_act] using hy
      | cons q₁ qs'=> exact listProd_act_gt_one (q₁ :: qs') (List.cons_ne_nil _ _) hqs_all hy
    rw [Mat2.listProd,Mat2.mul_act _ _ hden.ne',Mat2.S_act _ (by linarith)]
    cases i with
    | zero =>
      rw [stream_add_inv_zero q hy']
      simp
    | succ i =>
      rw [stream_add_inv_succ q hy' i]
      exact ih hqs_tail i (by simpa using hi)
def euclidCF (P:ℤ) (Q:ℕ):List ℤ:=
  if _hQ:Q=0 then []
  else
    let q:ℤ:=P / (Q:ℤ)
    let r:ℕ:=(P%(Q:ℤ)).toNat
    if _hr:r=0 then [q]
    else q :: euclidCF (Q:ℤ) r
termination_by Q
decreasing_by
  have hQpos:(0:ℤ) < (Q:ℤ):=by omega
  have h1:0 ≤ P%(Q:ℤ):=Int.emod_nonneg P (by omega)
  have h2:P%(Q:ℤ) < (Q:ℤ):=Int.emod_lt_of_pos P hQpos
  omega
lemma euclidCF_ne_nil (P:ℤ) (Q:ℕ) (hQ:0 < Q):euclidCF P Q≠[]:=by
  rw [euclidCF]
  have hQ0:Q≠0:=by omega
  simp only [dif_neg hQ0]
  split_ifs <;> exact List.cons_ne_nil _ _
lemma euclidCF_spec :
    ∀ (Q:ℕ) (P:ℤ) (hQ:0 < Q),Int.gcd P (Q:ℤ)=1 →
      let ds:=euclidCF P Q
      ds.head? = some (P / (Q:ℤ)) ∧
      (∀ d ∈ ds.tail,1 ≤ d) ∧
      (1 < Q→2 ≤ ds.getLast (euclidCF_ne_nil P Q hQ)) ∧
      (Mat2.listProd ds).a= P ∧
      (Mat2.listProd ds).c=(Q:ℤ) ∧
      0 ≤ (Mat2.listProd ds).d ∧
      (Mat2.listProd ds).d < (Q:ℤ):=by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro P hQ hcop
    have hne_self:euclidCF P Q≠[]:=euclidCF_ne_nil P Q hQ
    have h_unfold:euclidCF P Q =
        if (P%(Q:ℤ)).toNat=0 then [P / (Q:ℤ)]
        else (P / (Q:ℤ)) :: euclidCF (Q:ℤ) (P%(Q:ℤ)).toNat:=by
      conv_lhs=> rw [euclidCF]
      have hQ0:Q≠0:=by omega
      simp only [dif_neg hQ0,dite_eq_ite]
    set q:ℤ:=P / (Q:ℤ)
    set r:ℕ:=(P%(Q:ℤ)).toNat
    have hmod_nn:0 ≤ P%(Q:ℤ):=Int.emod_nonneg P (by omega)
    have hmod_lt:P%(Q:ℤ) < (Q:ℤ):=Int.emod_lt_of_pos P (by omega)
    have hr_cast:(r:ℤ)= P%(Q:ℤ):=Int.toNat_of_nonneg hmod_nn
    have hdiv:P= q*(Q:ℤ)+(r:ℤ):=by
      have:=Int.emod_add_mul_ediv P (Q:ℤ)
      rw [← hr_cast] at this
      linarith
    by_cases hr:r=0
    · have hds:euclidCF P Q=[q]:=by rw [h_unfold]; simp [r,hr,q]
      have hQ1:Q=1:=by
        have hdvd:(Q:ℤ)∣ P:=by
          refine ⟨q,?_⟩
          rw [hdiv,hr]; simp; ring
        have h1:Q∣ Int.gcd P (Q:ℤ):=by
          rw [Int.gcd_def]
          exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvd) (dvd_refl Q)
        rw [hcop] at h1
        exact Nat.eq_one_of_dvd_one h1
      have hP:P= q:=by rw [hdiv,hr,hQ1]; simp
      refine ⟨by rw [hds]; rfl,by rw [hds]; simp,fun h=> by omega,?_,?_,?_,?_⟩
      · rw [hds]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul,hP]
      · rw [hds,hQ1]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
      · rw [hds]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
      · rw [hds]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]; omega
    · have hds:euclidCF P Q= q :: euclidCF (Q:ℤ) r:=by
        rw [h_unfold]; simp [r,hr,q]
      have hr_pos:0 < r:=by omega
      have hr_lt:r < Q:=by omega
      have hcop':Int.gcd (Q:ℤ) (r:ℤ)=1:=by
        apply Nat.eq_one_of_dvd_one
        rw [← hcop]
        have hdvdQ:(Int.gcd (Q:ℤ) (r:ℤ):ℤ)∣(Q:ℤ):=Int.gcd_dvd_left (Q:ℤ) (r:ℤ)
        have hdvdr:(Int.gcd (Q:ℤ) (r:ℤ):ℤ)∣(r:ℤ):=Int.gcd_dvd_right (Q:ℤ) (r:ℤ)
        have hdvdP:(Int.gcd (Q:ℤ) (r:ℤ):ℤ)∣ P:=by
          rw [hdiv]
          exact dvd_add (dvd_mul_of_dvd_right hdvdQ q) hdvdr
        rw [Int.gcd_def]
        exact Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hdvdP) (Int.natAbs_dvd_natAbs.mpr hdvdQ)
      obtain ⟨hhead,htail,hlast,ha,hc,hd0,hdlt⟩:=ih r hr_lt (Q:ℤ) hr_pos hcop'
      set tl:=euclidCF (Q:ℤ) r
      have hne_tl:tl≠[]:=euclidCF_ne_nil (Q:ℤ) r hr_pos
      have htl_pos:∀ d ∈ tl,1 ≤ d:=by
        cases htl:tl with
        | nil=> exact absurd htl hne_tl
        | cons d0 ds' =>
          intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · rw [htl] at hhead
            simp only [List.head?_cons,Option.some.injEq] at hhead
            rw [hhead]
            exact Int.le_ediv_of_mul_le (by omega) (by omega)
          · rw [htl] at htail
            exact htail d hd'
      have hlast_ge2:2 ≤ (euclidCF P Q).getLast hne_self:=by
        have hgl:(euclidCF P Q).getLast hne_self= tl.getLast hne_tl:=by
          simp only [hds,List.getLast_cons hne_tl]
        rw [hgl]
        by_cases hr1:r=1
        · have htl_eq:tl=[(Q:ℤ)]:=by
            dsimp [tl]; rw [hr1,euclidCF]; simp
          have hgl1:tl.getLast hne_tl=(Q:ℤ):=by
            simp only [htl_eq,List.getLast_singleton]
          rw [hgl1]; omega
        · exact hlast (by omega)
      refine ⟨by rw [hds]; rfl,by rw [hds]; exact htl_pos,fun _=> hlast_ge2,?_,?_,?_,?_⟩
      · rw [hds]; simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero,ha,hc]
        linarith
      · rw [hds]; simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero,ha]
      · rw [hds]; simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero]
        exact (listProd_nonneg_cd tl htl_pos).2.1
      · rw [hds]; simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero]
        by_cases hr1:r=1
        · have htl_eq:tl=[(Q:ℤ)]:=by dsimp [tl]; rw [hr1,euclidCF]; simp
          rw [htl_eq]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]; omega
        · have hdet:=Mat2.det_listProd tl
          have hdet_le : |(Mat2.listProd tl).det| = 1:=by
            rw [hdet]
            rcases Nat.even_or_odd tl.length with ⟨m,hm⟩ | ⟨m,hm⟩
            · rw [hm,show m+ m=2* m by omega,pow_mul]; norm_num
            · rw [hm,pow_succ,pow_mul]; norm_num
          rw [Mat2.det,ha,hc] at hdet_le
          have h1:(Mat2.listProd tl).b*(r:ℤ) ≤ (Q:ℤ)*(Mat2.listProd tl).d+1:=by
            have:=abs_le.mp hdet_le.le
            linarith
          have hd_le:(Mat2.listProd tl).d ≤ (r:ℤ) - 1:=by omega
          have hmul_lt:(Mat2.listProd tl).b*(r:ℤ) < (Q:ℤ)*(r:ℤ):=by nlinarith
          exact lt_of_mul_lt_mul_right hmul_lt (by omega)
def toggleLast:List ℤ→ List ℤ
  | []=>[]
  | [a]=>[a - 1,1]
  | x :: xs=> x :: toggleLast xs
lemma toggleLast_length (l:List ℤ) (hne:l≠[]) :
    (toggleLast l).length= l.length+1:=by
  induction l with
  | nil=> contradiction
  | cons x xs ih =>
    cases xs with
    | nil=> simp [toggleLast]
    | cons y ys =>
      have h:=ih (List.cons_ne_nil y ys)
      simp only [toggleLast,List.length_cons,h]
lemma toggleLast_mem_tail (l:List ℤ) (hne:l≠[])
    (htail:∀ d ∈ l.tail,1 ≤ d) (hlast:2 ≤ l.getLast hne∨ l.length=1) :
    ∀ d ∈ (toggleLast l).tail,1 ≤ d:=by
  induction l with
  | nil=> contradiction
  | cons x xs ih =>
    cases xs with
    | nil=> simp [toggleLast]
    | cons y ys =>
      have hlast':2 ≤ (y :: ys).getLast (List.cons_ne_nil _ _):=by
        rcases hlast with h | h
        · simpa [List.getLast_cons (List.cons_ne_nil y ys)] using h
        · simp at h
      cases ys with
      | nil =>
        simp only [toggleLast,List.tail_cons,List.mem_cons,List.not_mem_nil,or_false]
        intro d hd
        simp only [List.getLast_singleton] at hlast'
        rcases hd with rfl | rfl <;> omega
      | cons z zs =>
        have hy:1 ≤ y:=htail y (List.mem_cons_self ..)
        have htl:∀ d ∈ (y :: z :: zs).tail,1 ≤ d:=fun d hd=> htail d (List.mem_cons_of_mem y hd)
        have ih':=ih (List.cons_ne_nil _ _) htl (Or.inl hlast')
        intro d hd
        simp only [toggleLast,List.tail_cons] at hd ih'
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hy
        · exact ih' d hd'
lemma listProd_toggleLast (l:List ℤ) (hne:l≠[]) :
    (Mat2.listProd (toggleLast l)).a=(Mat2.listProd l).a ∧
    (Mat2.listProd (toggleLast l)).c=(Mat2.listProd l).c ∧
    (Mat2.listProd (toggleLast l)).b=(Mat2.listProd l).a - (Mat2.listProd l).b ∧
    (Mat2.listProd (toggleLast l)).d=(Mat2.listProd l).c - (Mat2.listProd l).d:=by
  induction l with
  | nil=> contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [toggleLast,Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
    | cons y ys =>
      obtain ⟨ha,hc,hb,hd⟩:=ih (List.cons_ne_nil y ys)
      have htl:toggleLast (x :: y :: ys)= x :: toggleLast (y :: ys):=rfl
      refine ⟨?_,?_,?_,?_⟩
      · rw [htl,Mat2.listProd,Mat2.listProd]
        simp only [Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero,ha,hc]
      · rw [htl,Mat2.listProd,Mat2.listProd]
        simp only [Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero,ha]
      · rw [htl,Mat2.listProd,Mat2.listProd]
        simp only [Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero,hb,hd]; ring
      · rw [htl,Mat2.listProd,Mat2.listProd]
        simp only [Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero,hb]
def parityCF (P:ℤ) (Q:ℕ) (wantOdd:Bool):List ℤ:=
  let ds:=euclidCF P Q
  if (ds.length%2 == 1) == wantOdd then ds else toggleLast ds
lemma parityCF_spec (P:ℤ) (Q:ℕ) (hQ:0 < Q) (hcop:Int.gcd P (Q:ℤ)=1)
    (wantOdd:Bool) :
    let ds:=parityCF P Q wantOdd
    ds≠[] ∧
    (∀ d ∈ ds.tail,1 ≤ d) ∧
    (Mat2.listProd ds).a= P ∧
    (Mat2.listProd ds).c=(Q:ℤ) ∧
    0 ≤ (Mat2.listProd ds).d ∧
    (Mat2.listProd ds).d ≤ (Q:ℤ) ∧
    (Mat2.listProd ds).det= if wantOdd then -1 else 1:=by
  have hne:=euclidCF_ne_nil P Q hQ
  obtain ⟨_,htail,hlast,ha,hc,hd0,hdlt⟩:=euclidCF_spec Q P hQ hcop
  dsimp only [parityCF]
  set ds:=euclidCF P Q
  have hdet_even_odd (l:List ℤ) :
      (-1:ℤ)^ l.length= if l.length%2=1 then -1 else 1:=by
    rcases Nat.even_or_odd l.length with ⟨m,hm⟩ | ⟨m,hm⟩
    · rw [hm,show m+ m=2* m by omega,pow_mul]; norm_num
    · rw [hm,pow_succ,pow_mul]; norm_num
  by_cases hp:(ds.length%2 == 1) == wantOdd
  · simp only [if_pos hp]
    refine ⟨hne,htail,ha,hc,hd0,hdlt.le,?_⟩
    rw [Mat2.det_listProd,hdet_even_odd]
    cases wantOdd <;> simp_all
  · simp only [if_neg hp]
    have hlen:=toggleLast_length ds hne
    have hne':toggleLast ds≠[]:=by
      intro h; rw [h] at hlen; simp at hlen
    have hlast_or:2 ≤ ds.getLast hne∨ ds.length=1:=by
      by_cases hQ1:Q=1
      · right
        have hds1:ds=[P]:=by dsimp [ds]; rw [hQ1,euclidCF]; simp
        rw [hds1]; rfl
      · left; exact hlast (by omega)
    obtain ⟨ha',hc',_,hd'⟩:=listProd_toggleLast ds hne
    refine ⟨hne',toggleLast_mem_tail ds hne htail hlast_or,
      by rw [ha',ha],by rw [hc',hc],
      by rw [hd',hc]; omega,by rw [hd',hc]; omega,?_⟩
    rw [Mat2.det_listProd,hdet_even_odd,hlen]
    cases wantOdd <;> simp_all <;> omega
def evenTail (Q₁ R₁:ℕ):List ℤ:=
  if R₁=0 then []
  else
    let tl:=euclidCF (Q₁:ℤ) R₁
    if tl.length%2=0 then tl else toggleLast tl
lemma evenTail_spec (Q₁ R₁:ℕ) (hQ₁:0 < Q₁) (hR₁:R₁ < Q₁)
    (hcop:Nat.Coprime R₁ Q₁) :
    let tl:=evenTail Q₁ R₁
    tl.length%2=0 ∧
    (∀ d ∈ tl,1 ≤ d) ∧
    (Mat2.listProd tl).a=(Q₁:ℤ) ∧
    (Mat2.listProd tl).c=(R₁:ℤ) ∧
    0 ≤ (Mat2.listProd tl).b ∧
    (Mat2.listProd tl).b < (Q₁:ℤ) ∧
    (Mat2.listProd tl).det=1:=by
  dsimp only [evenTail]
  by_cases hR0:R₁=0
  · subst hR0
    have hQ1:Q₁=1:=by simpa using hcop
    subst hQ1
    simp [Mat2.listProd,Mat2.I,Mat2.det]
  · simp only [if_neg hR0]
    have hRpos:0 < R₁:=by omega
    have hcop_int:Int.gcd (Q₁:ℤ) (R₁:ℤ)=1:=by
      rw [Int.gcd_def]
      simpa [Nat.gcd_comm] using hcop.gcd_eq_one
    have hne:=euclidCF_ne_nil (Q₁:ℤ) R₁ hRpos
    obtain ⟨hhead,htail,hlast,ha,hc,_,hdlt⟩:=euclidCF_spec R₁ (Q₁:ℤ) hRpos hcop_int
    set tl:=euclidCF (Q₁:ℤ) R₁
    have htl_pos:∀ d ∈ tl,1 ≤ d:=by
      cases htl:tl with
      | nil=> exact absurd htl hne
      | cons d0 ds' =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · rw [htl] at hhead
          simp only [List.head?_cons,Option.some.injEq] at hhead
          rw [hhead]
          exact Int.le_ediv_of_mul_le (by omega) (by omega)
        · rw [htl] at htail
          exact htail d hd'
    have hlast_ge2:2 ≤ tl.getLast hne:=by
      by_cases hR1:R₁=1
      · have htl_eq:tl=[(Q₁:ℤ)]:=by dsimp [tl]; rw [hR1,euclidCF]; simp
        have hgl1:tl.getLast hne=(Q₁:ℤ):=by simp only [htl_eq,List.getLast_singleton]
        rw [hgl1]; omega
      · exact hlast (by omega)
    have hb_pos:0 < (Mat2.listProd tl).b:=by
      cases htl:tl with
      | nil=> exact absurd htl hne
      | cons d0 ds' =>
        have hd0':1 ≤ d0:=htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
        have hds':∀ d ∈ ds',1 ≤ d:=fun d hd=> htl_pos d (by rw [htl]; exact List.mem_cons_of_mem _ hd)
        obtain ⟨_,hb',_,hd',_,_,hbd'⟩:=listProd_nonneg_cd ds' hds'
        simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero]
        nlinarith
    have hb_lt:(Mat2.listProd tl).b < (Q₁:ℤ):=by
      by_cases hR1:R₁=1
      · have htl_eq:tl=[(Q₁:ℤ)]:=by dsimp [tl]; rw [hR1,euclidCF]; simp
        rw [htl_eq]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]; omega
      · have hdet:=Mat2.det_listProd tl
        have hdet_abs : |(Mat2.listProd tl).det| = 1:=by
          rw [hdet]
          rcases Nat.even_or_odd tl.length with ⟨m,hm⟩ | ⟨m,hm⟩
          · rw [hm,show m+ m=2* m by omega,pow_mul]; norm_num
          · rw [hm,pow_succ,pow_mul]; norm_num
        rw [Mat2.det,ha,hc] at hdet_abs
        have h1:(Mat2.listProd tl).b*(R₁:ℤ) ≤ (Q₁:ℤ)*(Mat2.listProd tl).d+1:=by
          have:=abs_le.mp hdet_abs.le
          linarith
        have hd_le:(Mat2.listProd tl).d ≤ (R₁:ℤ) - 1:=by omega
        have hmul:(Mat2.listProd tl).b*(R₁:ℤ) < (Q₁:ℤ)*(R₁:ℤ):=by nlinarith
        exact lt_of_mul_lt_mul_right hmul (by omega)
    by_cases hev:tl.length%2=0
    · simp only [if_pos hev]
      refine ⟨hev,htl_pos,ha,hc,hb_pos.le,hb_lt,?_⟩
      rw [Mat2.det_listProd]
      obtain ⟨m,hm⟩:=Nat.dvd_of_mod_eq_zero hev
      rw [hm,pow_mul]; norm_num
    · simp only [if_neg hev]
      have hlen:=toggleLast_length tl hne
      have hev':(toggleLast tl).length%2=0:=by omega
      have hpos':∀ d ∈ toggleLast tl,1 ≤ d:=by
        cases htl:tl with
        | nil=> exact absurd htl hne
        | cons d0 ds' =>
          cases ds' with
          | nil =>
            simp only [toggleLast,List.mem_cons,List.not_mem_nil,or_false]
            intro d hd
            have h2:2 ≤ d0:=by
              have hgl1:tl.getLast hne= d0:=by simp only [htl,List.getLast_singleton]
              linarith
            rcases hd with rfl | rfl <;> omega
          | cons d1 ds'' =>
            have hd0':1 ≤ d0:=htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
            have htl':=toggleLast_mem_tail tl hne
              (fun d hd=> htl_pos d (List.mem_of_mem_tail hd)) (Or.inl hlast_ge2)
            rw [htl] at htl'
            intro d hd
            simp only [toggleLast] at hd htl'
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact hd0'
            · exact htl' d hd'
      obtain ⟨ha',hc',hb',_⟩:=listProd_toggleLast tl hne
      refine ⟨hev',hpos',by rw [ha',ha],by rw [hc',hc],
        by rw [hb',ha]; omega,by rw [hb',ha]; omega,?_⟩
      rw [Mat2.det_listProd]
      obtain ⟨m,hm⟩:=Nat.dvd_of_mod_eq_zero hev'
      rw [hm,pow_mul]; norm_num
def lamMat (M₀:Mat2) (n:ℕ):ℕ→ Mat2
  | 0=> M₀
  | k+1=>(lamMat M₀ n k).mul (Mat2.S (((2* k+1)* n:ℕ):ℤ))
lemma lamMat_det_abs (M₀:Mat2) (n k:ℕ) :
    (lamMat M₀ n k).det.natAbs= M₀.det.natAbs:=by
  induction k with
  | zero=> rfl
  | succ k ih =>
    simp only [lamMat,Mat2.det_mul,Mat2.det_S,mul_neg_one,Int.natAbs_neg,ih]
lemma lamMat_cd_step (M₀:Mat2) (n k:ℕ) :
    (lamMat M₀ n (k+1)).c=(((2* k+1)* n:ℕ):ℤ)*(lamMat M₀ n k).c+(lamMat M₀ n k).d ∧
    (lamMat M₀ n (k+1)).d=(lamMat M₀ n k).c:=by
  simp [lamMat,Mat2.mul,Mat2.S,mul_comm]
lemma lamMat_eventually_growing (M₀:Mat2) (n:ℕ) (hn:0 < n)
    (hdet:M₀.det≠0) :
    ∃ k₀:ℕ,∀ k,k₀ ≤ k →
      (lamMat M₀ n k).d.natAbs < (lamMat M₀ n k).c.natAbs:=by
  have persist:∀ k,1 ≤ k→(lamMat M₀ n k).d.natAbs < (lamMat M₀ n k).c.natAbs →
      ∀ j,k ≤ j→(lamMat M₀ n j).d.natAbs < (lamMat M₀ n j).c.natAbs:=by
    intro k hk hlt j hj
    obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction m with
    | zero=> simpa using hlt
    | succ m ih =>
      have h1:=ih (by omega)
      rw [← Nat.add_assoc]
      obtain ⟨hc,hd⟩:=lamMat_cd_step M₀ n (k+ m)
      have hcoeff:3 ≤ (2*(k+ m)+1)* n:=by nlinarith
      rw [hc,hd]
      have htri:(((2*(k+ m)+1)* n:ℕ):ℤ).natAbs*(lamMat M₀ n (k+ m)).c.natAbs ≤
          ((((2*(k+ m)+1)* n:ℕ):ℤ)*(lamMat M₀ n (k+ m)).c +
            (lamMat M₀ n (k+ m)).d).natAbs+(lamMat M₀ n (k+ m)).d.natAbs:=by
        have:=Int.natAbs_add_le
          ((((2*(k+ m)+1)* n:ℕ):ℤ)*(lamMat M₀ n (k+ m)).c+(lamMat M₀ n (k+ m)).d)
          (-(lamMat M₀ n (k+ m)).d)
        simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul] at this
        exact this
      simp only [Int.natAbs_natCast] at htri
      have h3c:3*(lamMat M₀ n (k+ m)).c.natAbs ≤
          ((2*(k+ m)+1)* n)*(lamMat M₀ n (k+ m)).c.natAbs:=
        Nat.mul_le_mul_right _ hcoeff
      omega
  suffices hfind:∀ B:ℕ,∀ k,1 ≤ k→(lamMat M₀ n k).d.natAbs ≤ B →
      ∃ j,1 ≤ j∧(lamMat M₀ n j).d.natAbs < (lamMat M₀ n j).c.natAbs by
    obtain ⟨j,hj1,hjlt⟩:=hfind (lamMat M₀ n 1).d.natAbs 1 le_rfl le_rfl
    exact ⟨j,persist j hj1 hjlt⟩
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro k hk hB
    by_cases hlt:(lamMat M₀ n k).d.natAbs < (lamMat M₀ n k).c.natAbs
    · exact ⟨k,hk,hlt⟩
    · by_cases hc0:(lamMat M₀ n k).c=0
      · have hd0:(lamMat M₀ n k).d≠0:=by
          intro hd0
          have hdk:(lamMat M₀ n k).det.natAbs= M₀.det.natAbs:=lamMat_det_abs M₀ n k
          have:(lamMat M₀ n k).det=0:=by simp [Mat2.det,hc0,hd0]
          rw [this] at hdk
          exact hdet (Int.natAbs_eq_zero.mp hdk.symm)
        obtain ⟨hc',hd'⟩:=lamMat_cd_step M₀ n k
        refine ⟨k+1,by omega,?_⟩
        rw [hc',hd',hc0]
        simp [Int.natAbs_pos.mpr hd0]
      · by_cases heq:(lamMat M₀ n k).d.natAbs=(lamMat M₀ n k).c.natAbs
        · obtain ⟨hc',hd'⟩:=lamMat_cd_step M₀ n k
          have hcoeff:3 ≤ (2* k+1)* n:=by nlinarith
          have hcpos:0 < (lamMat M₀ n k).c.natAbs:=Int.natAbs_pos.mpr hc0
          have htri:(((2* k+1)* n:ℕ):ℤ).natAbs*(lamMat M₀ n k).c.natAbs ≤
              ((((2* k+1)* n:ℕ):ℤ)*(lamMat M₀ n k).c +
                (lamMat M₀ n k).d).natAbs+(lamMat M₀ n k).d.natAbs:=by
            have:=Int.natAbs_add_le
              ((((2* k+1)* n:ℕ):ℤ)*(lamMat M₀ n k).c+(lamMat M₀ n k).d)
              (-(lamMat M₀ n k).d)
            simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul] at this
            exact this
          simp only [Int.natAbs_natCast] at htri
          refine ⟨k+1,by omega,?_⟩
          rw [hc',hd']
          nlinarith
        · have hstrict:(lamMat M₀ n k).c.natAbs < B:=by omega
          obtain ⟨_,hd'⟩:=lamMat_cd_step M₀ n k
          exact ih (lamMat M₀ n k).c.natAbs hstrict (k+1) (by omega) (by rw [hd'])
lemma lamMat_act_eq (M₀:Mat2) (n:ℕ) (hn:0 < n) :
    ∀ k,(lamMat M₀ n k).act (lamT n k)= M₀.act (lamT n 0):=by
  intro k
  induction k with
  | zero=> rfl
  | succ k ih =>
    rw [← ih,lamMat]
    have ht1:lamT n (k+1)≠0:=(lamT_pos n hn (k+1)).ne'
    have hS:(Mat2.S (((2* k+1)* n:ℕ):ℤ)).act (lamT n (k+1))= lamT n k:=by
      rw [Mat2.S_act _ ht1,lamT_rec n hn k]
      push_cast; rfl
    have hdenS:((Mat2.S (((2* k+1)* n:ℕ):ℤ)).c:ℝ)* lamT n (k+1) +
        ((Mat2.S (((2* k+1)* n:ℕ):ℤ)).d:ℝ)≠0:=by
      simpa [Mat2.S] using ht1
    rw [Mat2.mul_act _ _ hdenS,hS]
lemma initial_reduction (M₀:Mat2) (n:ℕ) (hn:0 < n) (hdet:M₀.det≠0) :
    let K:=M₀.det.natAbs
    ∃ (k₀:ℕ) (pref:List ℤ) (A D:ℕ) (B:ℤ),
      3* K+1 ≤ k₀ ∧
      (∀ d ∈ pref.tail,1 ≤ d) ∧
      0 < A∧0 < D∧ A* D= K ∧
      |B| ≤ 2*(K:ℤ) ∧
      M₀.act (lamT n 0) =
        (Mat2.listProd pref).act (((A:ℝ)* lamT n k₀+(B:ℝ)) / (D:ℝ)):=by
  intro K
  have hKpos:0 < K:=Int.natAbs_pos.mpr hdet
  obtain ⟨k₁,hk₁⟩:=lamMat_eventually_growing M₀ n hn hdet
  let k₀:=max k₁ (3* K+1)
  have hk₀_1:k₁ ≤ k₀:=le_max_left _ _
  have hk₀_2:3* K+1 ≤ k₀:=le_max_right _ _
  let Mk:=lamMat M₀ n k₀
  have hlt:Mk.d.natAbs < Mk.c.natAbs:=hk₁ k₀ hk₀_1
  have hc_ne:Mk.c≠0:=by
    intro h; rw [h] at hlt; simp at hlt
  let sgn:ℤ:=if 0 < Mk.c then 1 else -1
  let M:Mat2:=⟨sgn* Mk.a,sgn* Mk.b,sgn* Mk.c,sgn* Mk.d⟩
  have hMc_pos:0 < M.c:=by
    dsimp [M,sgn]; split_ifs <;> omega
  have hMd_lt:M.d.natAbs < M.c.natAbs:=by
    dsimp [M,sgn]; split_ifs <;> simpa [Int.natAbs_neg] using hlt
  have hMdet_abs:M.det.natAbs= K:=by
    have h1:M.det= Mk.det:=by
      dsimp [M,Mat2.det,sgn]; split_ifs <;> ring
    rw [h1]
    exact lamMat_det_abs M₀ n k₀
  have hM_act:M.act (lamT n k₀)= Mk.act (lamT n k₀):=by
    dsimp [M,Mat2.act,sgn]
    split_ifs
    · simp
    · simp only [Int.cast_neg,neg_mul,one_mul]
      rw [show -((Mk.a:ℝ)* lamT n k₀)+ -(Mk.b:ℝ) =
            -((Mk.a:ℝ)* lamT n k₀+(Mk.b:ℝ)) by ring,
          show -((Mk.c:ℝ)* lamT n k₀)+ -(Mk.d:ℝ) =
            -((Mk.c:ℝ)* lamT n k₀+(Mk.d:ℝ)) by ring,
          neg_div_neg_eq]
  let A:ℕ:=Int.gcd M.a M.c
  have hApos:0 < A:=by
    have:0 < M.c.natAbs:=Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.gcd_pos_of_pos_right _ this
  have hA_dvd_a:(A:ℤ)∣ M.a:=Int.gcd_dvd_left M.a M.c
  have hA_dvd_c:(A:ℤ)∣ M.c:=Int.gcd_dvd_right M.a M.c
  let P:ℤ:=M.a / (A:ℤ)
  let Q:ℕ:=M.c.natAbs / A
  have hQpos:0 < Q:=by
    have h1:A∣ M.c.natAbs:=Int.natAbs_dvd_natAbs.mpr hA_dvd_c
    have h2:0 < M.c.natAbs:=Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd h2 h1) hApos
  have hMa:M.a=(A:ℤ)* P:=(Int.mul_ediv_cancel' hA_dvd_a).symm
  have hMc:M.c=(A:ℤ)*(Q:ℤ):=by
    have h1:M.c=(M.c.natAbs:ℤ):=(Int.natAbs_of_nonneg hMc_pos.le).symm
    have h2:A* Q= M.c.natAbs:=Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr hA_dvd_c)
    rw [h1]; exact_mod_cast h2.symm
  have hcop:Int.gcd P (Q:ℤ)=1:=by
    have h1:Int.gcd M.a M.c= A* Int.gcd P (Q:ℤ):=by
      rw [hMa,hMc]
      simp [Int.gcd_def,Int.natAbs_mul,Nat.gcd_mul_left]
    have h2:A= A* Int.gcd P (Q:ℤ):=h1
    exact Nat.eq_of_mul_eq_mul_left hApos (by omega)
  have hA_dvd_K:A∣ K:=by
    rw [← hMdet_abs]
    have:(A:ℤ)∣ M.det:=by
      unfold Mat2.det
      exact dvd_sub (dvd_mul_of_dvd_left hA_dvd_a _) (dvd_mul_of_dvd_right hA_dvd_c _)
    exact Int.natAbs_dvd_natAbs.mpr this
  let D:ℕ:=K / A
  have hAD:A* D= K:=Nat.mul_div_cancel' hA_dvd_K
  have hDpos:0 < D:=by
    by_contra h; push Not at h
    have hD0:D=0:=Nat.eq_zero_of_le_zero h
    rw [hD0,mul_zero] at hAD; omega
  let wantOdd:Bool:=decide (M.det < 0)
  let pref:=parityCF P Q wantOdd
  obtain ⟨_,hpref_tail,hVa,hVc,hVd0,hVdle,hVdet⟩:=parityCF_spec P Q hQpos hcop wantOdd
  set V:=Mat2.listProd pref
  have hMdet_sign:M.det=(if wantOdd then -1 else 1)*(K:ℤ):=by
    dsimp [wantOdd]
    have hK_eq:(K:ℤ)= |M.det|:=by
      rw [← hMdet_abs]; exact Int.natCast_natAbs M.det
    rw [hK_eq]
    by_cases hneg:M.det < 0
    · simp [hneg,abs_of_neg hneg]
    · simp [hneg,abs_of_nonneg (not_lt.mp hneg)]
  have hQ_dvd:(Q:ℤ)∣ M.d - (D:ℤ)* V.d:=by
    have h1:(A:ℤ)*(P* M.d - (Q:ℤ)* M.b)= M.det:=by
      unfold Mat2.det; rw [hMa,hMc]; ring
    have h2:P* M.d - (Q:ℤ)* M.b=(if wantOdd then -1 else 1)*(D:ℤ):=by
      have hK':(K:ℤ)=(A:ℤ)*(D:ℤ):=by exact_mod_cast hAD.symm
      rw [hMdet_sign,hK'] at h1
      have hA0:(A:ℤ)≠0:=by omega
      exact mul_left_cancel₀ hA0 (by linear_combination h1)
    have h3:P* V.d - (Q:ℤ)* V.b=(if wantOdd then -1 else 1):=by
      rw [← hVdet,Mat2.det,hVa,hVc]; ring
    have h4:P*(M.d - (D:ℤ)* V.d)=(Q:ℤ)*(M.b - (D:ℤ)* V.b):=by
      linear_combination h2 - (D:ℤ)* h3
    have hQdvdP:(Q:ℤ)∣ P*(M.d - (D:ℤ)* V.d):=⟨M.b - (D:ℤ)* V.b,h4⟩
    have hcop_sym:IsCoprime (Q:ℤ) P:=by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm]; exact hcop
    exact hcop_sym.dvd_of_dvd_mul_left hQdvdP
  let B:ℤ:=(M.d - (D:ℤ)* V.d) / (Q:ℤ)
  have hB_eq:M.d= B*(Q:ℤ)+(D:ℤ)* V.d:=by
    have h1:(Q:ℤ)* B= M.d - (D:ℤ)* V.d:=Int.mul_ediv_cancel' hQ_dvd
    linarith
  have hMb_eq:M.b= B* P+(D:ℤ)* V.b:=by
    have h1:(A:ℤ)*(P* M.d - (Q:ℤ)* M.b)= M.det:=by
      unfold Mat2.det; rw [hMa,hMc]; ring
    have h2:P* M.d - (Q:ℤ)* M.b=(if wantOdd then -1 else 1)*(D:ℤ):=by
      have hK':(K:ℤ)=(A:ℤ)*(D:ℤ):=by exact_mod_cast hAD.symm
      rw [hMdet_sign,hK'] at h1
      exact mul_left_cancel₀ (by omega:(A:ℤ)≠0) (by linear_combination h1)
    have h3:P* V.d - (Q:ℤ)* V.b=(if wantOdd then -1 else 1):=by
      rw [← hVdet,Mat2.det,hVa,hVc]; ring
    have h4:(Q:ℤ)* M.b=(Q:ℤ)*(B* P+(D:ℤ)* V.b):=by
      linear_combination -h2+(D:ℤ)* h3+ P* hB_eq
    exact mul_left_cancel₀ (by omega:(Q:ℤ)≠0) h4
  have hMat_eq:M= V.mul ⟨(A:ℤ),B,0,(D:ℤ)⟩:=by
    apply Mat2.ext
    · simp only [Mat2.mul,mul_zero,add_zero,hVa]; linarith
    · simp only [Mat2.mul,hVa]; linarith
    · simp only [Mat2.mul,mul_zero,add_zero,hVc]; linarith
    · simp only [Mat2.mul,hVc]; linarith
  have hB_bound : |B| ≤ 2*(K:ℤ):=by
    have h1 : |B| * (Q:ℤ)= |B*(Q:ℤ)|:=by
      rw [abs_mul,abs_of_pos (by omega:(0:ℤ) < (Q:ℤ))]
    have h2 : |M.d| ≤ (A:ℤ)*(Q:ℤ):=by
      have h3:(M.d.natAbs:ℤ) ≤ (M.c.natAbs:ℤ):=by exact_mod_cast hMd_lt.le
      rw [Int.natCast_natAbs,Int.natCast_natAbs] at h3
      rw [hMc,abs_of_pos (by positivity:(0:ℤ) < (A:ℤ)*(Q:ℤ))] at h3
      exact h3
    have h3 : |(D:ℤ)* V.d| ≤ (D:ℤ)*(Q:ℤ):=by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hVdle (by omega)
    have h4 : |B*(Q:ℤ)| ≤ |M.d| + |(D:ℤ)* V.d|:=by
      have:B*(Q:ℤ)= M.d - (D:ℤ)* V.d:=by linarith
      rw [this]
      exact abs_sub M.d ((D:ℤ)* V.d)
    have h5 : |B| * (Q:ℤ) ≤ ((A:ℤ)+(D:ℤ))*(Q:ℤ):=by linarith
    have h6 : |B| ≤ (A:ℤ)+(D:ℤ):=le_of_mul_le_mul_right h5 (by omega)
    have hAK:A ≤ K:=Nat.le_of_dvd hKpos hA_dvd_K
    have hDK:D ≤ K:=Nat.div_le_self K A
    omega
  refine ⟨k₀,pref,A,D,B,hk₀_2,hpref_tail,hApos,hDpos,hAD,hB_bound,?_⟩
  rw [← lamMat_act_eq M₀ n hn k₀,← hM_act,hMat_eq]
  have hD_ne:((0:ℤ):ℝ)* lamT n k₀+((D:ℤ):ℝ)≠0:=by
    simp only [Int.cast_zero,zero_mul,zero_add]
    exact_mod_cast hDpos.ne'
  rw [Mat2.mul_act V ⟨(A:ℤ),B,0,(D:ℤ)⟩ hD_ne]
  congr 1
  simp [Mat2.act]
structure State (K:ℕ) where
  A:ℕ
  B:ℤ
  D:ℕ
  m:Fin K
  deriving DecidableEq
def nextDigitData (n K:ℕ) (A D:ℕ) (B:ℤ) (k:ℕ) :
    ℤ × List ℤ × ℕ × ℤ × ℕ:=
  let c:ℤ:=(((2* k+1)* n:ℕ):ℤ)
  let num:ℤ:=(A:ℤ)* c+ B
  let q:ℤ:=num / (D:ℤ)
  let r:ℕ:=(num%(D:ℤ)).toNat
  let g:ℕ:=Nat.gcd D r
  let Q₁:ℕ:=D / g
  let R₁:ℕ:=r / g
  let tl:List ℤ:=evenTail Q₁ R₁
  let Q'₁:ℤ:=(Mat2.listProd tl).b
  (q,tl,g,-((A:ℤ)* Q'₁),K / g)
lemma nextDigitData_step (n K:ℕ) (hn:0 < n) (hK:0 < K)
    (A D:ℕ) (B:ℤ) (k:ℕ)
    (hA:0 < A) (hD:0 < D) (hAD:A* D= K)
    (hk:3* K+1 ≤ k) :
    let res:=nextDigitData n K A D B k
    let q:=res.1
    let tl:=res.2.1
    let A':=res.2.2.1
    let B':=res.2.2.2.1
    let D':=res.2.2.2.2
    tl.length%2=0 ∧
    (∀ d ∈ tl,1 ≤ d) ∧
    0 < A'∧0 < D'∧ A'* D'= K ∧
    -(D':ℤ) < B'∧ B' ≤ 0 ∧
    1 < ((A':ℝ)* lamT n (k+1)+(B':ℝ)) / (D':ℝ) ∧
    ((A:ℝ)* lamT n k+(B:ℝ)) / (D:ℝ) =
      (Mat2.listProd (q :: tl)).act (((A':ℝ)* lamT n (k+1)+(B':ℝ)) / (D':ℝ)):=by
  dsimp only [nextDigitData]
  set c:ℤ:=(((2* k+1)* n:ℕ):ℤ)
  set num:ℤ:=(A:ℤ)* c+ B
  set q:ℤ:=num / (D:ℤ)
  set r:ℕ:=(num%(D:ℤ)).toNat
  set g:ℕ:=Nat.gcd D r
  set Q₁:ℕ:=D / g
  set R₁:ℕ:=r / g
  set tl:List ℤ:=evenTail Q₁ R₁
  set W:Mat2:=Mat2.listProd tl
  have hr_nn:0 ≤ num%(D:ℤ):=Int.emod_nonneg num (by omega)
  have hr_lt:num%(D:ℤ) < (D:ℤ):=Int.emod_lt_of_pos num (by omega)
  have hr_cast:(r:ℤ)= num%(D:ℤ):=Int.toNat_of_nonneg hr_nn
  have hnum_eq:num= q*(D:ℤ)+(r:ℤ):=by
    have:=Int.emod_add_mul_ediv num (D:ℤ)
    rw [← hr_cast] at this; linarith
  have hg_pos:0 < g:=Nat.gcd_pos_of_pos_left r hD
  have hg_dvd_D:g∣ D:=Nat.gcd_dvd_left D r
  have hg_dvd_r:g∣ r:=Nat.gcd_dvd_right D r
  have hg_dvd_K:g∣ K:=dvd_trans hg_dvd_D (by rw [← hAD]; exact dvd_mul_left D A)
  have hQ₁_pos:0 < Q₁:=Nat.div_pos (Nat.le_of_dvd hD hg_dvd_D) hg_pos
  have hgQ₁:g* Q₁= D:=Nat.mul_div_cancel' hg_dvd_D
  have hgR₁:g* R₁= r:=Nat.mul_div_cancel' hg_dvd_r
  have hR₁_lt:R₁ < Q₁:=by
    have:g* R₁ < g* Q₁:=by rw [hgR₁,hgQ₁]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop:Nat.Coprime R₁ Q₁:=(Nat.coprime_div_gcd_div_gcd hg_pos).symm
  obtain ⟨htl_even,htl_pos,hWa,hWc,hWb0,hWblt,hWdet⟩:=evenTail_spec Q₁ R₁ hQ₁_pos hR₁_lt hcop
  set D':ℕ:=K / g
  have hgD':g* D'= K:=Nat.mul_div_cancel' hg_dvd_K
  have hD'_pos:0 < D':=by
    by_contra h; push Not at h
    have hD'0:D'=0:=Nat.eq_zero_of_le_zero h
    rw [hD'0,mul_zero] at hgD'; omega
  have hD'_eq:D'= A* Q₁:=by
    have:g* D'= g*(A* Q₁):=by
      calc g* D'= K:=hgD'
        _= A* D:=hAD.symm
        _= A*(g* Q₁):=by rw [hgQ₁]
        _= g*(A* Q₁):=by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  set B':ℤ:=-((A:ℤ)* W.b)
  have hB'_le:B' ≤ 0:=by dsimp [B']; nlinarith
  have hB'_gt : -(D':ℤ) < B':=by
    dsimp [B']; rw [hD'_eq]; push_cast; nlinarith
  have ht_ge:(((2*(k+1)+1)* n:ℕ):ℝ) ≤ lamT n (k+1):=lamT_ge n hn (k+1)
  have hD'_le_K:D' ≤ K:=Nat.div_le_self K g
  have hy'_gt1:1 < ((g:ℝ)* lamT n (k+1)+(B':ℝ)) / (D':ℝ):=by
    rw [one_lt_div (by positivity:(0:ℝ) < (D':ℝ))]
    have hg1:(1:ℝ) ≤ (g:ℝ):=by exact_mod_cast hg_pos
    have hD'K:(D':ℝ) ≤ (K:ℝ):=by exact_mod_cast hD'_le_K
    have hB'gt' : -((D':ℝ)) < (B':ℝ):=by exact_mod_cast hB'_gt
    have ht_big:2*(K:ℝ) < lamT n (k+1):=by
      have:2* K < (2*(k+1)+1)* n:=by nlinarith
      have:(2*(K:ℝ)) < (((2*(k+1)+1)* n:ℕ):ℝ):=by exact_mod_cast this
      linarith
    nlinarith
  refine ⟨htl_even,htl_pos,hg_pos,hD'_pos,hgD',hB'_gt,hB'_le,hy'_gt1,?_⟩
  set V:Mat2:=Mat2.listProd (q :: tl)
  have hV_eq:V=(Mat2.S q).mul W:=rfl
  have hmat:V.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩=⟨num,(A:ℤ),(D:ℤ),0⟩:=by
    rw [hV_eq,Mat2.mul_assoc]
    have hWmul:W.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩ =
        ⟨(D:ℤ),0,(r:ℤ),(A:ℤ)⟩:=by
      apply Mat2.ext
      · simp only [Mat2.mul,mul_zero,add_zero]
        rw [hWa]; exact_mod_cast (mul_comm Q₁ g ▸ hgQ₁)
      · simp only [Mat2.mul,B']
        rw [hWa,hD'_eq]; push_cast; ring
      · simp only [Mat2.mul,mul_zero,add_zero]
        rw [hWc]; exact_mod_cast (mul_comm R₁ g ▸ hgR₁)
      · simp only [Mat2.mul,B']
        have hdet1:(Q₁:ℤ)* W.d - W.b*(R₁:ℤ)=1:=by
          rw [← hWa,← hWc]; exact hWdet
        rw [hWc,hD'_eq]; push_cast
        linear_combination (A:ℤ)* hdet1
    rw [hWmul]
    apply Mat2.ext
    · simp only [Mat2.S,Mat2.mul,one_mul]; linarith
    · simp [Mat2.S,Mat2.mul]
    · simp [Mat2.S,Mat2.mul]
    · simp [Mat2.S,Mat2.mul]
  have hden_U:((0:ℤ):ℝ)* lamT n (k+1)+((D':ℤ):ℝ)≠0:=by
    simp only [Int.cast_zero,zero_mul,zero_add]
    exact_mod_cast hD'_pos.ne'
  have hact1:(V.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩).act (lamT n (k+1)) =
      V.act (((g:ℝ)* lamT n (k+1)+(B':ℝ)) / (D':ℝ)):=by
    rw [Mat2.mul_act V _ hden_U]
    congr 1
    simp [Mat2.act]
  rw [← hact1,hmat]
  rw [lamT_rec n hn k]
  simp only [Mat2.act,Int.cast_zero,add_zero]
  have ht1:lamT n (k+1)≠0:=(lamT_pos n hn (k+1)).ne'
  have hD_ne:(D:ℝ)≠0:=by positivity
  have hnum':(num:ℝ)=(A:ℝ)*(((2* k+1)* n:ℕ):ℝ)+(B:ℝ):=by
    dsimp [num,c]; push_cast; ring
  rw [hnum']
  push_cast
  field_simp
  ring
lemma nextDigitData_mod_eq (n K:ℕ) (_hK:0 < K)
    (A D:ℕ) (B:ℤ) (k₁ k₂:ℕ) (_hD:0 < D) (hAD:A* D= K)
    (hmod:k₁% K= k₂% K) :
    (nextDigitData n K A D B k₁).2=(nextDigitData n K A D B k₂).2:=by
  dsimp only [nextDigitData]
  have hD_dvd_K:(D:ℤ)∣(K:ℤ):=by
    refine ⟨(A:ℤ),?_⟩
    exact_mod_cast (mul_comm A D ▸ hAD.symm)
  have hk_mod:((k₁:ℤ) - (k₂:ℤ))%(D:ℤ)=0:=by
    have hK_dvd:(K:ℤ)∣(k₁:ℤ) - (k₂:ℤ):=by
      rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]
      have:(k₁:ℤ)%(K:ℤ)=(k₂:ℤ)%(K:ℤ):=by exact_mod_cast hmod
      rw [this,sub_self,Int.zero_emod]
    exact Int.emod_eq_zero_of_dvd (dvd_trans hD_dvd_K hK_dvd)
  have hrem:((A:ℤ)*(((2* k₁+1)* n:ℕ):ℤ)+ B)%(D:ℤ) =
      ((A:ℤ)*(((2* k₂+1)* n:ℕ):ℤ)+ B)%(D:ℤ):=by
    have hdiff:((A:ℤ)*(((2* k₁+1)* n:ℕ):ℤ)+ B) -
        ((A:ℤ)*(((2* k₂+1)* n:ℕ):ℤ)+ B) =
        (A:ℤ)*(2*(n:ℤ))*((k₁:ℤ) - (k₂:ℤ)):=by push_cast; ring
    have hdvd:(D:ℤ)∣((A:ℤ)*(((2* k₁+1)* n:ℕ):ℤ)+ B) -
        ((A:ℤ)*(((2* k₂+1)* n:ℕ):ℤ)+ B):=by
      rw [hdiff]
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hk_mod) _
    exact Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd).symm
  simp only [hrem]
lemma nextDigitData_q_shift (n K:ℕ) (A D:ℕ) (B:ℤ) (k b T:ℕ)
    (hD:0 < D) (hDT:D∣ T) :
    (nextDigitData n K A D B (k+ b* T)).1 =
      (nextDigitData n K A D B k).1+(b:ℤ)*((2* n*(T / D)* A:ℕ):ℤ):=by
  dsimp only [nextDigitData]
  set qT:ℕ:=T / D
  have hT_eq:(T:ℤ)=(D:ℤ)*(qT:ℤ):=by
    exact_mod_cast (Nat.mul_div_cancel' hDT).symm
  have hnum:(A:ℤ)*(((2*(k+ b* T)+1)* n:ℕ):ℤ)+ B =
      ((A:ℤ)*(((2* k+1)* n:ℕ):ℤ)+ B) +
      (D:ℤ)*((b:ℤ)*((2* n* qT* A:ℕ):ℤ)):=by
    push_cast
    linear_combination 2*(A:ℤ)*(b:ℤ)*(n:ℤ)* hT_eq
  rw [hnum,Int.add_mul_ediv_left _ _ (by omega:(D:ℤ)≠0)]
def stateStep (n K:ℕ) (hK:0 < K) (s:State K):State K:=
  let res:=nextDigitData n K s.A s.D s.B s.m.val
  ⟨res.2.2.1,res.2.2.2.1,res.2.2.2.2,⟨(s.m.val+1)% K,Nat.mod_lt _ hK⟩⟩
lemma stateStep_eq_at_k (n K:ℕ) (hK:0 < K) (s:State K) (k:ℕ)
    (hD:0 < s.D) (hAD:s.A* s.D= K) (hm:s.m.val= k% K) :
    let res:=nextDigitData n K s.A s.D s.B k
    stateStep n K hK s=⟨res.2.2.1,res.2.2.2.1,res.2.2.2.2,⟨(k+1)% K,Nat.mod_lt _ hK⟩⟩:=by
  dsimp only [stateStep]
  have hmod:s.m.val% K= k% K:=by rw [hm,Nat.mod_mod]
  have h2:=nextDigitData_mod_eq n K hK s.A s.D s.B s.m.val k hD hAD hmod
  have hm1:(s.m.val+1)% K=(k+1)% K:=by
    rw [hm,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
  simp only [h2,hm1]
lemma orbit_eventually_periodic (n K:ℕ) (hn:0 < n) (hK:0 < K)
    (k₁:ℕ) (hk₁:3* K+1 ≤ k₁)
    (A₁ D₁:ℕ) (B₁:ℤ) (hA₁:0 < A₁) (hD₁:0 < D₁) (hAD₁:A₁* D₁= K)
    (hB₁_gt : -(D₁:ℤ) < B₁) (hB₁_le:B₁ ≤ 0) :
    let st:ℕ→ State K:=fun j=>(stateStep n K hK)^[j] ⟨A₁,B₁,D₁,⟨k₁% K,Nat.mod_lt _ hK⟩⟩
    (∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K) ∧
    ∃ J₀ T:ℕ,0 < T∧ K∣ T∧ ∀ j,st (J₀+ j+ T)= st (J₀+ j):=by
  intro st
  have hinv:∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K:=by
    intro j
    induction j with
    | zero=> exact ⟨hA₁,hD₁,hAD₁,hB₁_gt,hB₁_le,rfl⟩
    | succ j ih =>
      obtain ⟨hA,hD,hAD,_,_,hm⟩:=ih
      have hst_succ:st (j+1)= stateStep n K hK (st j):=
        Function.iterate_succ_apply' (stateStep n K hK) j _
      rw [hst_succ,stateStep_eq_at_k n K hK (st j) (k₁+ j) hD hAD hm]
      obtain ⟨_,_,hA',hD',hAD',hB'gt,hB'le,_,_⟩:=
        nextDigitData_step n K hn hK (st j).A (st j).D (st j).B (k₁+ j) hA hD hAD (by omega)
      exact ⟨hA',hD',hAD',hB'gt,hB'le,by rw [Nat.add_assoc]⟩
  refine ⟨hinv,?_⟩
  let enc:ℕ→ Fin (K+1) × Fin (K+1) × Fin (K+1) × Fin K:=fun j =>
    have hj:=hinv j
    have hAK:(st j).A ≤ K:=calc
      (st j).A ≤ (st j).A*(st j).D:=Nat.le_mul_of_pos_right _ hj.2.1
      _= K:=hj.2.2.1
    have hDK:(st j).D ≤ K:=calc
      (st j).D ≤ (st j).A*(st j).D:=Nat.le_mul_of_pos_left _ hj.1
      _= K:=hj.2.2.1
    have hBK:(-(st j).B).toNat ≤ K:=by omega
    (⟨(st j).A,by omega⟩,⟨(-(st j).B).toNat,by omega⟩,⟨(st j).D,by omega⟩,(st j).m)
  obtain ⟨j₁,j₂,hne,henc⟩:=Finite.exists_ne_map_eq_of_infinite enc
  wlog hlt:j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm henc.symm (by omega)
  have hst_eq:st j₁= st j₂:=by
    have h1:=congrArg Prod.fst henc
    have h2:=congrArg (fun p=> p.2.1) henc
    have h3:=congrArg (fun p=> p.2.2.1) henc
    have h4:(st j₁).m=(st j₂).m:=congrArg (fun p=> p.2.2.2) henc
    have hAeq:(st j₁).A=(st j₂).A:=congrArg Fin.val h1
    have hBeq_nat:(-(st j₁).B).toNat=(-(st j₂).B).toNat:=congrArg Fin.val h2
    have hBeq:(st j₁).B=(st j₂).B:=by
      have hb1:=(hinv j₁).2.2.2.2.1
      have hb2:=(hinv j₂).2.2.2.2.1
      omega
    have hDeq:(st j₁).D=(st j₂).D:=congrArg Fin.val h3
    cases hs1:st j₁; cases hs2:st j₂
    simp only [hs1,hs2] at hAeq hBeq hDeq h4
    subst hAeq hBeq hDeq h4
    rfl
  let T:=j₂ - j₁
  have hTpos:0 < T:=by omega
  have hKT:K∣ T:=by
    have hm1:=(hinv j₁).2.2.2.2.2
    have hm2:=(hinv j₂).2.2.2.2.2
    rw [hst_eq] at hm1
    have hmod:(k₁+ j₁)% K=(k₁+ j₂)% K:=by rw [← hm1,hm2]
    have hK_int:(K:ℤ)∣((k₁+ j₂:ℕ):ℤ) - ((k₁+ j₁:ℕ):ℤ):=by
      rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]
      have:((k₁+ j₁:ℕ):ℤ)%(K:ℤ)=((k₁+ j₂:ℕ):ℤ)%(K:ℤ):=by
        exact_mod_cast hmod
      rw [← this,sub_self,Int.zero_emod]
    have hsub:((k₁+ j₂:ℕ):ℤ) - ((k₁+ j₁:ℕ):ℤ)=(T:ℤ):=by
      dsimp [T]; omega
    rw [hsub] at hK_int
    exact_mod_cast hK_int
  refine ⟨j₁,T,hTpos,hKT,?_⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero,show j₁+ T= j₂ by omega]
    exact hst_eq.symm
  | succ t ih =>
    have h1:j₁+(t+1)+ T=(j₁+ t+ T)+1:=by omega
    have h2:j₁+(t+1)=(j₁+ t)+1:=by omega
    rw [h1,h2]
    change (stateStep n K hK)^[(j₁+ t+ T)+1] _=(stateStep n K hK)^[(j₁+ t)+1] _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (stateStep n K hK) ih
def blockSum (L:ℕ→ ℕ):ℕ→ ℕ
  | 0=>0
  | s+1=> blockSum L s+ L s
lemma blockSum_mono (L:ℕ→ ℕ) {a b:ℕ} (h:a ≤ b) :
    blockSum L a ≤ blockSum L b:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le h
  induction m with
  | zero=> simp
  | succ m ih =>
    rw [← Nat.add_assoc,blockSum]
    omega
lemma blockSum_strictMono (L:ℕ→ ℕ) (hL:∀ s,0 < L s) {a b:ℕ} (h:a < b) :
    blockSum L a < blockSum L b:=by
  have h1:blockSum L a < blockSum L (a+1):=by
    rw [blockSum]; have:=hL a; omega
  exact lt_of_lt_of_le h1 (blockSum_mono L h)
lemma exists_unique_block (L:ℕ→ ℕ) (_hL:∀ s,0 < L s) (T i:ℕ)
    (hi:i < blockSum L T) :
    ∃ s < T,blockSum L s ≤ i∧ i < blockSum L (s+1):=by
  induction T with
  | zero=> simp [blockSum] at hi
  | succ T ih =>
    by_cases h:i < blockSum L T
    · obtain ⟨s,hs,h1,h2⟩:=ih h
      exact ⟨s,by omega,h1,h2⟩
    · exact ⟨T,by omega,by omega,hi⟩
lemma block_index_unique (L:ℕ→ ℕ) (_hL:∀ s,0 < L s)
    {s₁ s₂ i:ℕ}
    (h1:blockSum L s₁ ≤ i) (h2:i < blockSum L (s₁+1))
    (h3:blockSum L s₂ ≤ i) (h4:i < blockSum L (s₂+1)) :
    s₁= s₂:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have:=blockSum_mono L (show s₁+1 ≤ s₂ by omega)
    omega
  · have:=blockSum_mono L (show s₂+1 ≤ s₁ by omega)
    omega
lemma exponential_transforms_proof:ExponentialTransforms:=by
  intro n hn a b c d hdet
  let M₀:Mat2:=⟨a+ b,a - b,c+ d,c - d⟩
  have hM₀_det:M₀.det≠0:=by
    have:M₀.det= -2*(a* d - b* c):=by dsimp [M₀,Mat2.det]; ring
    rw [this]; intro h; apply hdet; linarith
  have hx_eq:mobiusTransform a b c d (Real.exp (2 / (n:ℝ)))= M₀.act (lamT n 0):=by
    unfold mobiusTransform
    rw [exp_eq_lamT_zero n hn]
    have ht0:lamT n 0 - 1≠0:=by linarith [lamT_gt_one n hn 0]
    simp only [M₀,Mat2.act,Int.cast_add,Int.cast_sub]
    field_simp
    ring
  rw [hx_eq]
  let K:=M₀.det.natAbs
  have hK:0 < K:=Int.natAbs_pos.mpr hM₀_det
  obtain ⟨k₀,pref,A₀,D₀,B₀,hk₀,hpref_tail,hA₀,hD₀,hAD₀,hB₀,hinit⟩:=
    initial_reduction M₀ n hn hM₀_det
  let res0:=nextDigitData n K A₀ D₀ B₀ k₀
  let q₀:=res0.1
  let tl₀:=res0.2.1
  let A₁:=res0.2.2.1
  let B₁:=res0.2.2.2.1
  let D₁:=res0.2.2.2.2
  obtain ⟨_,htl₀_pos,hA₁,hD₁,hAD₁,hB₁_gt,hB₁_le,hy₁_gt1,hstep0⟩:=
    nextDigitData_step n K hn hK A₀ D₀ B₀ k₀ hA₀ hD₀ hAD₀ hk₀
  let k₁:=k₀+1
  let st:ℕ→ State K:=fun j =>
    (stateStep n K hK)^[j] ⟨A₁,B₁,D₁,⟨k₁% K,Nat.mod_lt _ hK⟩⟩
  obtain ⟨hinv,J₀,T,hTpos,hKT,hper⟩:=
    orbit_eventually_periodic n K hn hK k₁ (by omega) A₁ D₁ B₁ hA₁ hD₁ hAD₁ hB₁_gt hB₁_le
  let y:ℕ→ ℝ:=fun j =>
    (((st j).A:ℝ)* lamT n (k₁+ j)+((st j).B:ℝ)) / ((st j).D:ℝ)
  let qAt:ℕ→ ℤ:=fun j=>(nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).1
  let tlAt:ℕ→ List ℤ:=fun j=>(nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.1
  let lenAt:ℕ→ ℕ:=fun j=>1+(tlAt j).length
  have hstep_all:∀ j,
      (tlAt j).length%2=0 ∧
      (∀ d ∈ tlAt j,1 ≤ d) ∧
      1 < y (j+1) ∧
      y j=(Mat2.listProd (qAt j :: tlAt j)).act (y (j+1)):=by
    intro j
    obtain ⟨hA,hD,hAD,_,_,hm⟩:=hinv j
    obtain ⟨hev,hpos,_,_,_,_,_,hy_next,hact⟩:=
      nextDigitData_step n K hn hK (st j).A (st j).D (st j).B (k₁+ j) hA hD hAD (by omega)
    have hst_succ:st (j+1) =
        ⟨(nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1,
         (nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1,
         (nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2,
         ⟨(k₁+ j+1)% K,Nat.mod_lt _ hK⟩⟩:=by
      have h1:st (j+1)= stateStep n K hK (st j):=
        Function.iterate_succ_apply' (stateStep n K hK) j _
      rw [h1,stateStep_eq_at_k n K hK (st j) (k₁+ j) hD hAD hm]
    have hy_eq:y (j+1) =
        (((nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1:ℝ) *
          lamT n (k₁+ j+1) +
         ((nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1:ℝ)) /
        ((nextDigitData n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2:ℝ):=by
      dsimp only [y]
      rw [hst_succ,show k₁+(j+1)= k₁+ j+1 by omega]
    rw [hy_eq]
    exact ⟨hev,hpos,hy_next,hact⟩
  let pref0_len:ℕ:=pref.length+(1+ tl₀.length)
  have hstream_y0:∀ t,
      IntFractPair.stream (M₀.act (lamT n 0)) (pref0_len+ t)= IntFractPair.stream (y 0) t:=by
    intro t
    have hy0_gt1:1 < ((A₀:ℝ)* lamT n k₀+(B₀:ℝ)) / (D₀:ℝ):=by
      rw [hstep0]
      have hpos:∀ d ∈ (q₀ :: tl₀),1 ≤ d:=by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · dsimp [q₀,res0,nextDigitData]
          have hD₀K:D₀ ≤ K:=calc
            D₀ ≤ A₀* D₀:=Nat.le_mul_of_pos_left _ hA₀
            _= K:=hAD₀
          have hc0:6* K+3 ≤ (2* k₀+1)* n:=by
            have h2k:6* K+3 ≤ 2* k₀+1:=by omega
            calc 6* K+3 ≤ 2* k₀+1:=h2k
              _ ≤ (2* k₀+1)* n:=Nat.le_mul_of_pos_right _ hn
          have hB_ge : -(2*(K:ℤ)) ≤ B₀:=(abs_le.mp hB₀).1
          have h1:(D₀:ℤ) ≤ (A₀:ℤ)*(((2* k₀+1)* n:ℕ):ℤ)+ B₀:=by
            have hA1:(1:ℤ) ≤ (A₀:ℤ):=by exact_mod_cast hA₀
            have hc0':6*(K:ℤ)+3 ≤ (((2* k₀+1)* n:ℕ):ℤ):=by exact_mod_cast hc0
            have hD₀K':(D₀:ℤ) ≤ (K:ℤ):=by exact_mod_cast hD₀K
            nlinarith
          exact Int.le_ediv_of_mul_le (by omega) (by rw [one_mul]; exact h1)
        · exact htl₀_pos d hd'
      exact listProd_act_gt_one (q₀ :: tl₀) (List.cons_ne_nil _ _) hpos hy₁_gt1
    rw [hinit,show pref0_len+ t= pref.length+((q₀ :: tl₀).length+ t) by
      simp [pref0_len]; omega]
    rw [stream_listProd_shift pref hpref_tail hy0_gt1,hstep0]
    exact stream_listProd_shift (q₀ :: tl₀) htl₀_pos hy₁_gt1 t
  have hstream_yj:∀ j t,
      IntFractPair.stream (y 0) (blockSum lenAt j+ t)= IntFractPair.stream (y j) t:=by
    intro j
    induction j with
    | zero=> intro t; simp [blockSum]
    | succ j ih =>
      intro t
      rw [blockSum,Nat.add_assoc,ih]
      obtain ⟨_,hpos,hy_next,hact⟩:=hstep_all j
      rw [hact]
      have hlen_eq:lenAt j=(qAt j :: tlAt j).length:=by simp [lenAt]; omega
      rw [hlen_eq]
      exact stream_listProd_shift (qAt j :: tlAt j) hpos hy_next t
  have hst_per_mul:∀ b j,st (J₀+ b* T+ j)= st (J₀+ j):=by
    intro b
    induction b with
    | zero=> intro j; simp
    | succ b ih =>
      intro j
      have hper':st (J₀+(b* T+ j)+ T)= st (J₀+(b* T+ j)):=hper (b* T+ j)
      rw [show J₀+(b+1)* T+ j= J₀+(b* T+ j)+ T by ring,hper',
        show J₀+(b* T+ j)= J₀+ b* T+ j by omega,ih]
  have htl_per:∀ b j,tlAt (J₀+ b* T+ j)= tlAt (J₀+ j):=by
    intro b j
    dsimp only [tlAt]
    rw [hst_per_mul b j]
    have hj:=hinv (J₀+ j)
    have hmod:(k₁+(J₀+ b* T+ j))% K=(k₁+(J₀+ j))% K:=by
      obtain ⟨m,hm⟩:=hKT
      have h1:k₁+(J₀+ b* T+ j)=(k₁+(J₀+ j))+ K*(b* m):=by
        rw [hm]; ring
      rw [h1,Nat.add_mul_mod_self_left]
    have h2:=nextDigitData_mod_eq n K hK (st (J₀+ j)).A (st (J₀+ j)).D (st (J₀+ j)).B
      (k₁+(J₀+ b* T+ j)) (k₁+(J₀+ j)) hj.2.1 hj.2.2.1 hmod
    exact congrArg Prod.fst h2
  have hlen_per:∀ b j,lenAt (J₀+ b* T+ j)= lenAt (J₀+ j):=by
    intro b j
    dsimp only [lenAt]
    rw [htl_per b j]
  let stepVal:ℕ→ ℕ:=fun s =>
    2* n*(T / (st (J₀+ s)).D)*(st (J₀+ s)).A
  have hD_dvd_T_all:∀ s,(st (J₀+ s)).D∣ T:=by
    intro s
    have hs:=hinv (J₀+ s)
    have hDK:(st (J₀+ s)).D∣ K:=⟨(st (J₀+ s)).A,by rw [mul_comm]; exact hs.2.2.1.symm⟩
    exact dvd_trans hDK hKT
  have hstepVal_pos:∀ s,0 < stepVal s:=by
    intro s
    have hs:=hinv (J₀+ s)
    have hTD_pos:0 < T / (st (J₀+ s)).D:=
      Nat.div_pos (Nat.le_of_dvd hTpos (hD_dvd_T_all s)) hs.2.1
    dsimp only [stepVal]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) hTD_pos) hs.1
  have hq_per:∀ b s,qAt (J₀+ b* T+ s)= qAt (J₀+ s)+(b:ℤ)*(stepVal s:ℤ):=by
    intro b s
    dsimp only [qAt,stepVal]
    rw [hst_per_mul b s]
    have hs:=hinv (J₀+ s)
    rw [show k₁+(J₀+ b* T+ s)=(k₁+(J₀+ s))+ b* T by omega]
    exact nextDigitData_q_shift n K (st (J₀+ s)).A (st (J₀+ s)).D (st (J₀+ s)).B
      (k₁+(J₀+ s)) b T hs.2.1 (hD_dvd_T_all s)
  let L:ℕ→ ℕ:=fun s=> lenAt (J₀+ s)
  have hL_pos:∀ s,0 < L s:=fun s=> by dsimp [L,lenAt]; omega
  have hL_odd:∀ s,L s%2=1:=fun s=> by
    dsimp [L,lenAt]
    have:=(hstep_all (J₀+ s)).1
    omega
  let p:ℕ:=blockSum L T
  have hp_pos:0 < p:=by
    dsimp [p]
    have:=blockSum_strictMono L hL_pos hTpos
    simpa [blockSum] using this
  have hblockSum_cycle:∀ b s,
      blockSum lenAt (J₀+ b* T+ s)= blockSum lenAt J₀+ b* p+ blockSum L s:=by
    intro b
    induction b with
    | zero =>
      intro s
      simp only [Nat.zero_mul,Nat.add_zero]
      induction s with
      | zero=> simp [blockSum]
      | succ s ih =>
        rw [← Nat.add_assoc,blockSum,blockSum,ih]
        dsimp [L]; omega
    | succ b ih =>
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero,blockSum]
        rw [show J₀+(b+1)* T= J₀+ b* T+ T by ring,ih T]
        dsimp [p]; ring
      | succ s ihs =>
        rw [← Nat.add_assoc,blockSum,ihs,hlen_per (b+1) s]
        rw [blockSum]
        dsimp [L]; omega
  classical
  let sOf:Fin p→ ℕ:=fun i =>
    (exists_unique_block L hL_pos T i.val i.isLt).choose
  have hsOf_spec:∀ i:Fin p,
      sOf i < T∧ blockSum L (sOf i) ≤ i.val∧ i.val < blockSum L (sOf i+1):=
    fun i=>(exists_unique_block L hL_pos T i.val i.isLt).choose_spec
  have hsOf_eq:∀ (i:Fin p) (s:ℕ),
      blockSum L s ≤ i.val→ i.val < blockSum L (s+1)→ sOf i= s:=by
    intro i s h1 h2
    exact block_index_unique L hL_pos (hsOf_spec i).2.1 (hsOf_spec i).2.2 h1 h2
  let base:Fin p→ ℤ:=fun i =>
    let s:=sOf i
    let r:=i.val - blockSum L s
    if r=0 then qAt (J₀+ s)
    else (tlAt (J₀+ s)).getD (r - 1) 0
  let step:Fin p→ ℕ:=fun i =>
    let s:=sOf i
    if i.val= blockSum L s then stepVal s else 0
  have hstep_pos_iff:∀ i:Fin p,0 < step i↔ i.val= blockSum L (sOf i):=by
    intro i
    dsimp only [step]
    split_ifs with h
    · exact ⟨fun _=> h,fun _=> hstepVal_pos (sOf i)⟩
    · exact ⟨fun h0=> by omega,fun h'=> absurd h' h⟩
  refine ⟨p,base,step,?_,?_,?_,?_⟩
  ·
    refine ⟨hp_pos,pref0_len+ blockSum lenAt J₀,?_⟩
    intro b i
    set s:=sOf i with hs_def
    obtain ⟨hsT,hlo,hhi⟩:=hsOf_spec i
    rw [← hs_def] at hsT hlo hhi
    set r:=i.val - blockSum L s with hr_def
    have hhi':i.val < blockSum L s+ L s:=by simpa [blockSum] using hhi
    have hr_lt_L:r < L s:=by omega
    have hlen_cons:(qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)).length= L s:=by
      simp only [List.length_cons,L,lenAt]
      rw [htl_per b s]; omega
    have hr_lt:r < (qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)).length:=by
      rw [hlen_cons]; exact hr_lt_L
    have hidx:pref0_len+ blockSum lenAt J₀+ b* p+ i.val =
        pref0_len+(blockSum lenAt (J₀+ b* T+ s)+ r):=by
      rw [hblockSum_cycle b s]
      omega
    rw [hidx,hstream_y0,hstream_yj]
    obtain ⟨_,hpos,hy_next,hact⟩:=hstep_all (J₀+ b* T+ s)
    rw [hact,stream_listProd_digit (qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)) hpos hy_next r hr_lt]
    congr 1
    by_cases hr0:r=0
    · have hi_eq:i.val= blockSum L s:=by omega
      have hbase_i:base i= qAt (J₀+ s):=by
        dsimp only [base]; rw [← hs_def,← hr_def]; simp [hr0]
      have hstep_i:step i= stepVal s:=by
        dsimp only [step]; rw [← hs_def]; simp [hi_eq]
      rw [hbase_i,hstep_i]
      simp only [hr0,List.getElem_cons_zero]
      exact hq_per b s
    · have hi_ne:i.val≠ blockSum L s:=by omega
      obtain ⟨r',hr'⟩:∃ r',r= r'+1:=⟨r - 1,by omega⟩
      have hr'_lt:r' < (tlAt (J₀+ s)).length:=by
        dsimp only [L,lenAt] at hr_lt_L; omega
      have hbase_i:base i=(tlAt (J₀+ s)).getD r' 0:=by
        dsimp only [base]; rw [← hs_def,← hr_def]; simp [hr']
      have hstep_i:step i=0:=by
        dsimp only [step]; rw [← hs_def]; simp [hi_ne]
      rw [hbase_i,hstep_i]
      simp only [hr',List.getElem_cons_succ,Int.ofNat_zero,mul_zero,add_zero]
      have hget:(tlAt (J₀+ b* T+ s))[r']'(by rw [htl_per b s]; exact hr'_lt) =
          (tlAt (J₀+ s))[r']'hr'_lt:=by
        congr 1; exact htl_per b s
      rw [hget,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr'_lt]
      rfl
  ·
    refine ⟨⟨0,hp_pos⟩,?_⟩
    rw [hstep_pos_iff]
    have hs0:sOf ⟨0,hp_pos⟩=0:=hsOf_eq ⟨0,hp_pos⟩ 0 (by simp [blockSum]) (by
      simp only [blockSum,Nat.zero_add]; exact hL_pos 0)
    rw [hs0,blockSum]
  ·
    intro i len hlen_pos hstep_i hzeros hnext
    have hi_eq:i.val= blockSum L (sOf i):=(hstep_pos_iff i).mp hstep_i
    set s:=sOf i with hs_def
    have hsT:s < T:=(hsOf_spec i).1
    have hmid_zero:∀ t,1 ≤ t→ t < L s →
        step ⟨(i.val+ t)% p,Nat.mod_lt _ hp_pos⟩=0:=by
      intro t ht1 ht2
      have hlt_p:i.val+ t < p:=by
        have h1:blockSum L (s+1) ≤ blockSum L T:=blockSum_mono L (by omega)
        rw [blockSum] at h1
        dsimp [p]; omega
      have hmod:(i.val+ t)% p= i.val+ t:=Nat.mod_eq_of_lt hlt_p
      set j:Fin p:=⟨(i.val+ t)% p,Nat.mod_lt _ hp_pos⟩
      have hj_s:sOf j= s:=hsOf_eq j s (by dsimp [j]; rw [hmod]; omega)
        (by dsimp [j]; rw [hmod,blockSum]; omega)
      dsimp only [step]
      rw [hj_s]
      have hne:j.val≠ blockSum L s:=by dsimp [j]; rw [hmod]; omega
      simp [hne]
    have hend_pos:0 < step ⟨(i.val+ L s)% p,Nat.mod_lt _ hp_pos⟩:=by
      set j:Fin p:=⟨(i.val+ L s)% p,Nat.mod_lt _ hp_pos⟩
      rw [hstep_pos_iff]
      by_cases hs1:s+1 < T
      · have hlt_p:i.val+ L s < p:=by
          have:=blockSum_strictMono L hL_pos hs1
          dsimp [p]; rw [hi_eq,← blockSum]; exact this
        have hmod:j.val= blockSum L (s+1):=by
          dsimp [j]; rw [Nat.mod_eq_of_lt hlt_p,hi_eq,blockSum]
        have hj_s:sOf j= s+1:=hsOf_eq j (s+1) (by rw [hmod]) (by
          calc j.val= blockSum L (s+1):=hmod
            _ < blockSum L (s+1)+ L (s+1):=Nat.lt_add_of_pos_right (hL_pos (s+1))
            _= blockSum L (s+1+1):=rfl)
        rw [hj_s,hmod]
      · have hs_eq:s+1= T:=by omega
        have hsum_eq:i.val+ L s= p:=by
          dsimp [p]; rw [hi_eq,← blockSum]
          exact congrArg (blockSum L) hs_eq
        have hmod:j.val=0:=by dsimp [j]; rw [hsum_eq,Nat.mod_self]
        have hj_s:sOf j=0:=hsOf_eq j 0 (by rw [hmod,blockSum])
          (by rw [hmod,blockSum,blockSum,Nat.zero_add]; exact hL_pos 0)
        rw [hj_s,hmod,blockSum]
    have hlen_lt:len < L s:=by
      by_contra hge
      push Not at hge
      have hz:=hzeros ⟨(i.val+ L s)% p,Nat.mod_lt _ hp_pos⟩ ⟨L s,hL_pos s,hge,rfl⟩
      omega
    have hlen_ge:L s ≤ len+1:=by
      by_contra hlt
      push Not at hlt
      have hp':=hnext ⟨(i.val+ len+1)% p,Nat.mod_lt _ hp_pos⟩ rfl
      have hz:=hmid_zero (len+1) (by omega) hlt
      rw [← Nat.add_assoc] at hz
      omega
    have hlen_eq:len+1= L s:=by omega
    have hodd:=hL_odd s
    omega
  ·
    intro i j hi hj
    have hi_eq:=(hstep_pos_iff i).mp hi
    have hj_eq:=(hstep_pos_iff j).mp hj
    set s₁:=sOf i with hs1_def
    set s₂:=sOf j with hs2_def
    have hsi:step i= stepVal s₁:=by dsimp only [step]; rw [← hs1_def]; simp [hi_eq]
    have hsj:step j= stepVal s₂:=by dsimp only [step]; rw [← hs2_def]; simp [hj_eq]
    have h1:=hinv (J₀+ s₁)
    have h2:=hinv (J₀+ s₂)
    set A₁':=(st (J₀+ s₁)).A with hA1_def
    set D₁':=(st (J₀+ s₁)).D with hD1_def
    set A₂':=(st (J₀+ s₂)).A with hA2_def
    set D₂':=(st (J₀+ s₂)).D with hD2_def
    have hD1T:D₁'∣ T:=hD_dvd_T_all s₁
    have hD2T:D₂'∣ T:=hD_dvd_T_all s₂
    set q1:ℕ:=T / D₁'
    set q2:ℕ:=T / D₂'
    refine ⟨(A₁':ℚ) / (A₂':ℚ),?_⟩
    rw [hsi,hsj]
    have hstep1:stepVal s₁=2* n* q1* A₁':=rfl
    have hstep2:stepVal s₂=2* n* q2* A₂':=rfl
    rw [hstep1,hstep2]
    have hTD1:(q1:ℚ)*(D₁':ℚ)=(T:ℚ):=by
      exact_mod_cast Nat.div_mul_cancel hD1T
    have hTD2:(q2:ℚ)*(D₂':ℚ)=(T:ℚ):=by
      exact_mod_cast Nat.div_mul_cancel hD2T
    have hAD1':(A₁':ℚ)*(D₁':ℚ)=(K:ℚ):=by exact_mod_cast h1.2.2.1
    have hAD2':(A₂':ℚ)*(D₂':ℚ)=(K:ℚ):=by exact_mod_cast h2.2.2.1
    have hA2_ne:(A₂':ℚ)≠0:=by exact_mod_cast h2.1.ne'
    have hD1_ne:(D₁':ℚ)≠0:=by exact_mod_cast h1.2.1.ne'
    have hD2_ne:(D₂':ℚ)≠0:=by exact_mod_cast h2.2.1.ne'
    push_cast
    rw [div_pow]
    field_simp
    have hmul:(q1:ℚ)*(A₁':ℚ)*(A₂':ℚ)^2*((D₁':ℚ)*(D₂':ℚ)) =
        (A₁':ℚ)^2*(q2:ℚ)*(A₂':ℚ)*((D₁':ℚ)*(D₂':ℚ)):=by
      calc (q1:ℚ)*(A₁':ℚ)*(A₂':ℚ)^2*((D₁':ℚ)*(D₂':ℚ))
          = ((q1:ℚ)*(D₁':ℚ))*((A₂':ℚ)*(D₂':ℚ))*((A₁':ℚ)*(A₂':ℚ)):=by ring
        _=(T:ℚ)*(K:ℚ)*((A₁':ℚ)*(A₂':ℚ)):=by rw [hTD1,hAD2']
        _=((q2:ℚ)*(D₂':ℚ))*((A₁':ℚ)*(D₁':ℚ))*((A₁':ℚ)*(A₂':ℚ)):=by rw [hTD2,hAD1']
        _=(A₁':ℚ)^2*(q2:ℚ)*(A₂':ℚ)*((D₁':ℚ)*(D₂':ℚ)):=by ring
    have hD12_ne:(D₁':ℚ)*(D₂':ℚ)≠0:=mul_ne_zero hD1_ne hD2_ne
    have hcore:=mul_right_cancel₀ hD12_ne hmul
    have hcore':(q1:ℚ)*(A₁':ℚ)*(A₂':ℚ)=(A₁':ℚ)^2*(q2:ℚ):=
      mul_right_cancel₀ hA2_ne (by linear_combination hcore)
    linear_combination hcore'
end OMA.P_mo_118128_R1_H1
theorem OMA.Assembled_mo_118128.sol_H1:OMA.R_mo_118128_R1.H1:=
  OMA.P_mo_118128_R1_H1.exponential_transforms_proof
end PartH1

section PartH2
namespace OMA.P_mo_118128_R1_H1
open OMA.S_mo_118128 GenContFract
noncomputable def tanAbs (x:ℝ) (k m:ℕ):ℝ:=
  (x^2 / 2)^ m / ((m.factorial:ℝ)*(oddProd k m:ℝ))
noncomputable def tanTerm (x:ℝ) (k m:ℕ):ℝ:=
  (-1:ℝ)^ m* tanAbs x k m
lemma tanAbs_nonneg (x:ℝ) (k m:ℕ):0 ≤ tanAbs x k m:=by
  unfold tanAbs
  have h1:0 ≤ (x^2 / 2)^ m:=by positivity
  have h2:(0:ℝ) < (m.factorial:ℝ)*(oddProd k m:ℝ):=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (Nat.cast_pos.mpr (oddProd_pos k m))
  exact div_nonneg h1 h2.le
lemma tanAbs_le_exp (x:ℝ) (k m:ℕ) :
    tanAbs x k m ≤ (x^2 / 2)^ m / (m.factorial:ℝ):=by
  unfold tanAbs
  have h1:0 ≤ (x^2 / 2)^ m:=by positivity
  have hfac:(0:ℝ) < (m.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop:(1:ℝ) ≤ (oddProd k m:ℝ):=by exact_mod_cast oddProd_pos k m
  exact div_le_div_of_nonneg_left h1 hfac (le_mul_of_one_le_right hfac.le hop)
lemma summable_tanTerm (x:ℝ) (k:ℕ):Summable (tanTerm x k):=by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (x^2 / 2)) fun m=> ?_
  rw [tanTerm,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (tanAbs_nonneg x k m)]
  exact tanAbs_le_exp x k m
lemma tanAbs_step_le {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (k m:ℕ) :
    tanAbs x k (m+1) ≤ tanAbs x k m:=by
  unfold tanAbs
  have hfac:((m+1).factorial:ℝ)=((m+1:ℕ):ℝ)*(m.factorial:ℝ):=by
    exact_mod_cast Nat.factorial_succ m
  have hop:(oddProd k (m+1):ℝ)=(oddProd k m:ℝ)*((2* k+2* m+1:ℕ):ℝ):=by
    exact_mod_cast oddProd_succ k m
  have hpow:(x^2 / 2)^(m+1)=(x^2 / 2)^ m*(x^2 / 2):=pow_succ _ _
  have hfac':(0:ℝ) < (m.factorial:ℝ):=Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hop':(0:ℝ) < (oddProd k m:ℝ):=Nat.cast_pos.mpr (oddProd_pos k m)
  have hden_pos:(0:ℝ) < (m.factorial:ℝ)*(oddProd k m:ℝ):=mul_pos hfac' hop'
  have hcoeff_ge:(1:ℝ) ≤ ((m+1:ℕ):ℝ)*((2* k+2* m+1:ℕ):ℝ):=by
    have h1:(1:ℝ) ≤ ((m+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos m
    have h2:(1:ℝ) ≤ ((2* k+2* m+1:ℕ):ℝ):=by exact_mod_cast (by omega:1 ≤ 2* k+2* m+1)
    nlinarith
  have hx2:x^2 / 2 ≤ 1:=by nlinarith
  have hnum_nn:0 ≤ (x^2 / 2)^ m:=by positivity
  rw [hpow,hfac,hop]
  have hden2:(0:ℝ) < ((m+1:ℕ):ℝ)*(m.factorial:ℝ) *
      ((oddProd k m:ℝ)*((2* k+2* m+1:ℕ):ℝ)):=by positivity
  rw [div_le_div_iff₀ hden2 hden_pos]
  calc (x^2 / 2)^ m*(x^2 / 2)*((m.factorial:ℝ)*(oddProd k m:ℝ))
      ≤ (x^2 / 2)^ m*1*((m.factorial:ℝ)*(oddProd k m:ℝ)):=by
        apply mul_le_mul_of_nonneg_right _ hden_pos.le
        exact mul_le_mul_of_nonneg_left hx2 hnum_nn
    _ ≤ (x^2 / 2)^ m*(((m+1:ℕ):ℝ)*((2* k+2* m+1:ℕ):ℝ)) *
          ((m.factorial:ℝ)*(oddProd k m:ℝ)):=by
        apply mul_le_mul_of_nonneg_right _ hden_pos.le
        exact mul_le_mul_of_nonneg_left hcoeff_ge hnum_nn
    _=(x^2 / 2)^ m*(((m+1:ℕ):ℝ)*(m.factorial:ℝ) *
          ((oddProd k m:ℝ)*((2* k+2* m+1:ℕ):ℝ))):=by ring
noncomputable def tanG (x:ℝ) (k:ℕ):ℝ:=
  ∑' m:ℕ,tanTerm x k m
lemma tanG_ge_half {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (k:ℕ) :
    (1 / 2:ℝ) ≤ tanG x k:=by
  have hsum:=(summable_tanTerm x k).hasSum.tendsto_sum_nat
  have hsub:Filter.Tendsto (fun N:ℕ=> ∑ j ∈ Finset.range (2*(N+1)),tanTerm x k j)
      Filter.atTop (nhds (tanG x k)):=
    hsum.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=> by omega⟩)
  have hge:∀ N:ℕ,(1 / 2:ℝ) ≤ ∑ j ∈ Finset.range (2*(N+1)),tanTerm x k j:=by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_succ,zero_add,tanTerm,tanAbs,oddProd,
        Finset.range_zero,Finset.prod_empty,Nat.factorial_zero,Nat.factorial_one,
        pow_zero,pow_one,Nat.cast_one,mul_one,div_one,one_mul,neg_one_mul]
      have hop1:(1:ℝ) ≤ (∏ j ∈ Finset.range 1,(2* k+2* j+1):ℕ):=by
        simp
      have hx2:x^2 / 2 ≤ 1 / 2:=by nlinarith
      have hdiv:x^2 / 2 / ((∏ j ∈ Finset.range 1,(2* k+2* j+1):ℕ):ℝ) ≤ x^2 / 2:=
        div_le_self (by positivity) hop1
      linarith
    | succ N ih =>
      rw [show 2*(N+1+1)=(2*(N+1)+1)+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ]
      have hpair:0 ≤ tanTerm x k (2*(N+1))+ tanTerm x k (2*(N+1)+1):=by
        unfold tanTerm
        have hev:(-1:ℝ)^(2*(N+1))=1:=Even.neg_one_pow ⟨N+1,by ring⟩
        have hodd:(-1:ℝ)^(2*(N+1)+1)= -1:=Odd.neg_one_pow ⟨N+1,rfl⟩
        rw [hev,hodd,one_mul,neg_one_mul]
        linarith [tanAbs_step_le hx0 hx1 k (2*(N+1))]
      linarith
  exact ge_of_tendsto hsub (Filter.Eventually.of_forall hge)
lemma tanG_le_one {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (k:ℕ) :
    tanG x k ≤ 1:=by
  have hsum:=(summable_tanTerm x k).hasSum.tendsto_sum_nat
  have hsub:Filter.Tendsto (fun N:ℕ=> ∑ j ∈ Finset.range (2* N+1),tanTerm x k j)
      Filter.atTop (nhds (tanG x k)):=
    hsum.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=> by omega⟩)
  have hle:∀ N:ℕ,∑ j ∈ Finset.range (2* N+1),tanTerm x k j ≤ 1:=by
    intro N
    induction N with
    | zero =>
      simp [tanTerm,tanAbs,oddProd]
    | succ N ih =>
      rw [show 2*(N+1)+1=(2* N+1+1)+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ]
      have hpair:tanTerm x k (2* N+1)+ tanTerm x k (2* N+1+1) ≤ 0:=by
        unfold tanTerm
        have hodd:(-1:ℝ)^(2* N+1)= -1:=Odd.neg_one_pow ⟨N,rfl⟩
        have hev:(-1:ℝ)^(2* N+1+1)=1:=Even.neg_one_pow ⟨N+1,by omega⟩
        rw [hodd,hev,neg_one_mul,one_mul]
        linarith [tanAbs_step_le hx0 hx1 k (2* N+1)]
      linarith
  exact le_of_tendsto hsub (Filter.Eventually.of_forall hle)
lemma tanG_pos {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1) (k:ℕ):0 < tanG x k:=by
  linarith [tanG_ge_half hx0 hx1 k]
lemma tanTerm_diff (x:ℝ) (k m:ℕ) :
    tanTerm x k (m+1) - tanTerm x (k+1) (m+1) =
      -(x^2 / (((2* k+1:ℕ):ℝ)*((2* k+3:ℕ):ℝ)))* tanTerm x (k+2) m:=by
  unfold tanTerm tanAbs
  have h1:(oddProd k (m+1):ℝ)=((2* k+1:ℕ):ℝ)*(oddProd (k+1) m:ℝ):=by
    exact_mod_cast oddProd_succ' k m
  have h2:(oddProd (k+1) (m+1):ℝ) =
      (oddProd (k+1) m:ℝ)*((2* k+2* m+3:ℕ):ℝ):=by
    have:=oddProd_succ (k+1) m
    have heq:2*(k+1)+2* m+1=2* k+2* m+3:=by omega
    rw [heq] at this
    exact_mod_cast this
  have h3:(oddProd (k+1) (m+1):ℝ) =
      ((2* k+3:ℕ):ℝ)*(oddProd (k+2) m:ℝ):=by
    have:=oddProd_succ' (k+1) m
    have heq:2*(k+1)+1=2* k+3:=by omega
    rw [heq] at this
    exact_mod_cast this
  have hfac:((m+1).factorial:ℝ)=((m+1:ℕ):ℝ)*(m.factorial:ℝ):=by
    exact_mod_cast Nat.factorial_succ m
  have h_op1:(oddProd (k+1) m:ℝ)≠0:=by exact_mod_cast (oddProd_pos (k+1) m).ne'
  have h_op2:(oddProd (k+2) m:ℝ)≠0:=by exact_mod_cast (oddProd_pos (k+2) m).ne'
  have h_facm:(m.factorial:ℝ)≠0:=by exact_mod_cast (Nat.factorial_pos m).ne'
  have h_m1:((m+1:ℕ):ℝ)≠0:=by positivity
  have h_2k1:((2* k+1:ℕ):ℝ)≠0:=by positivity
  have h_2k3:((2* k+3:ℕ):ℝ)≠0:=by positivity
  have h_2km3:((2* k+2* m+3:ℕ):ℝ)≠0:=by positivity
  have h_rel:(oddProd (k+1) m:ℝ)*(2*(k:ℝ)+2*(m:ℝ)+3) =
      (2*(k:ℝ)+3)*(oddProd (k+2) m:ℝ):=by
    have:=h2.symm.trans h3
    push_cast at this
    exact this
  rw [h1,h2,hfac,pow_succ (-1:ℝ) m,pow_succ (x^2 / 2) m]
  push_cast
  field_simp
  linear_combination 2* x^2*(x^2 / 2)^ m*((m:ℝ)+1)* h_rel
lemma tanG_recurrence (x:ℝ) (k:ℕ) :
    tanG x k - tanG x (k+1) =
      -(x^2 / (((2* k+1:ℕ):ℝ)*((2* k+3:ℕ):ℝ)))* tanG x (k+2):=by
  unfold tanG
  rw [← (summable_tanTerm x k).tsum_sub (summable_tanTerm x (k+1))]
  have hsub:Summable (fun m=> tanTerm x k m - tanTerm x (k+1) m):=
    (summable_tanTerm x k).sub (summable_tanTerm x (k+1))
  rw [hsub.tsum_eq_zero_add]
  have h0:tanTerm x k 0 - tanTerm x (k+1) 0=0:=by simp [tanTerm,tanAbs,oddProd]
  rw [h0,zero_add]
  simp_rw [tanTerm_diff x k]
  rw [tsum_mul_left]
lemma hasSum_complex_exp_mul_I (x:ℝ) :
    HasSum (fun n:ℕ=>((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ))
      (Complex.exp ((x:ℂ)* Complex.I)):=by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp (𝔸:=ℂ) ((x:ℂ)* Complex.I)
lemma tanG_zero_eq_cos (x:ℝ):tanG x 0= Real.cos x:=by
  have hexp:=hasSum_complex_exp_mul_I x
  have hre:HasSum (fun n:ℕ=>(((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ)).re)
      (Real.cos x):=by
    have h1:=Complex.reCLM.hasSum hexp
    simpa [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using h1
  have hterm:∀ m:ℕ,tanTerm x 0 m=(-1:ℝ)^ m* x^(2* m) / ((2* m).factorial:ℝ):=by
    intro m
    unfold tanTerm tanAbs
    have hfac:((2* m).factorial:ℝ)=(m.factorial:ℝ)*2^ m*(oddProd 0 m:ℝ):=by
      exact_mod_cast (factorial_two_mul m).symm
    rw [hfac,div_pow,← pow_mul]
    ring
  have hsub:Filter.Tendsto (fun N:ℕ=> ∑ n ∈ Finset.range (2* N),
      (((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ)).re) Filter.atTop (nhds (Real.cos x)):=
    hre.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=> by omega⟩)
  have hsum:=(summable_tanTerm x 0).hasSum.tendsto_sum_nat
  have heq:∀ N:ℕ,∑ m ∈ Finset.range N,tanTerm x 0 m =
      ∑ n ∈ Finset.range (2* N),(((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ)).re:=by
    intro N
    induction N with
    | zero=> simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,show 2*(N+1)=(2* N+1)+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,hterm N]
      have hev:(((x:ℂ)* Complex.I)^(2* N) / (((2* N).factorial:ℕ):ℂ)).re =
          (-1:ℝ)^ N* x^(2* N) / ((2* N).factorial:ℝ):=by
        rw [mul_pow,pow_mul Complex.I 2 N,Complex.I_sq]
        have:((x:ℂ)^(2* N)*(-1:ℂ)^ N) / (((2* N).factorial:ℕ):ℂ) =
            (((-1:ℝ)^ N* x^(2* N) / ((2* N).factorial:ℝ):ℝ):ℂ):=by
          push_cast; ring
        rw [this,Complex.ofReal_re]
      have hodd:(((x:ℂ)* Complex.I)^(2* N+1) / (((2* N+1).factorial:ℕ):ℂ)).re=0:=by
        rw [mul_pow,pow_succ Complex.I (2* N),pow_mul Complex.I 2 N,Complex.I_sq]
        have:((x:ℂ)^(2* N+1)*((-1:ℂ)^ N* Complex.I)) /
            (((2* N+1).factorial:ℕ):ℂ) =
            ((((-1:ℝ)^ N* x^(2* N+1) / ((2* N+1).factorial:ℝ):ℝ):ℂ)* Complex.I):=by
          push_cast; ring
        rw [this,Complex.mul_I_re,Complex.ofReal_im,neg_zero]
      rw [hev,hodd,add_zero]
  exact tendsto_nhds_unique hsum (hsub.congr fun N=>(heq N).symm)
lemma mul_tanG_one_eq_sin (x:ℝ):x* tanG x 1= Real.sin x:=by
  have hexp:=hasSum_complex_exp_mul_I x
  have him:HasSum (fun n:ℕ=>(((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ)).im)
      (Real.sin x):=by
    have h1:=Complex.imCLM.hasSum hexp
    simpa [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using h1
  have hterm:∀ m:ℕ,x* tanTerm x 1 m =
      (-1:ℝ)^ m* x^(2* m+1) / ((2* m+1).factorial:ℝ):=by
    intro m
    unfold tanTerm tanAbs
    have hfac:((2* m+1).factorial:ℝ)=(m.factorial:ℝ)*2^ m*(oddProd 1 m:ℝ):=by
      exact_mod_cast (factorial_two_mul_add_one m).symm
    rw [hfac,div_pow,← pow_mul,pow_succ]
    ring
  have hsub:Filter.Tendsto (fun N:ℕ=> ∑ n ∈ Finset.range (2* N),
      (((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ)).im) Filter.atTop (nhds (Real.sin x)):=
    him.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun b=>⟨b,fun a ha=> by omega⟩)
  have hmul:HasSum (fun m:ℕ=> x* tanTerm x 1 m) (x* tanG x 1):=
    (summable_tanTerm x 1).hasSum.mul_left x
  have heq:∀ N:ℕ,∑ m ∈ Finset.range N,x* tanTerm x 1 m =
      ∑ n ∈ Finset.range (2* N),(((x:ℂ)* Complex.I)^ n / (n.factorial:ℂ)).im:=by
    intro N
    induction N with
    | zero=> simp
    | succ N ih =>
      rw [Finset.sum_range_succ,ih,show 2*(N+1)=(2* N+1)+1 by omega,
        Finset.sum_range_succ,Finset.sum_range_succ,hterm N]
      have hev:(((x:ℂ)* Complex.I)^(2* N) / (((2* N).factorial:ℕ):ℂ)).im=0:=by
        rw [mul_pow,pow_mul Complex.I 2 N,Complex.I_sq]
        have:((x:ℂ)^(2* N)*(-1:ℂ)^ N) / (((2* N).factorial:ℕ):ℂ) =
            (((-1:ℝ)^ N* x^(2* N) / ((2* N).factorial:ℝ):ℝ):ℂ):=by
          push_cast; ring
        rw [this,Complex.ofReal_im]
      have hodd:(((x:ℂ)* Complex.I)^(2* N+1) / (((2* N+1).factorial:ℕ):ℂ)).im =
          (-1:ℝ)^ N* x^(2* N+1) / ((2* N+1).factorial:ℝ):=by
        rw [mul_pow,pow_succ Complex.I (2* N),pow_mul Complex.I 2 N,Complex.I_sq]
        have:((x:ℂ)^(2* N+1)*((-1:ℂ)^ N* Complex.I)) /
            (((2* N+1).factorial:ℕ):ℂ) =
            ((((-1:ℝ)^ N* x^(2* N+1) / ((2* N+1).factorial:ℝ):ℝ):ℂ)* Complex.I):=by
          push_cast; ring
        rw [this,Complex.mul_I_im,Complex.ofReal_re]
      rw [hev,hodd,add_zero]
  exact tendsto_nhds_unique hmul.tendsto_sum_nat (hsub.congr fun N=>(heq N).symm)
noncomputable def tanT (n k:ℕ):ℝ:=
  (((2* k+1)* n:ℕ):ℝ)* tanG (1 / (n:ℝ)) k / tanG (1 / (n:ℝ)) (k+1)
lemma inv_nat_bounds {n:ℕ} (hn:0 < n) :
    (0:ℝ) ≤ 1 / (n:ℝ)∧1 / (n:ℝ) ≤ 1:=by
  refine ⟨by positivity,?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hn
lemma tanT_ge_half (n:ℕ) (hn:0 < n) (k:ℕ) :
    (((2* k+1)* n:ℕ):ℝ) / 2 ≤ tanT n k:=by
  unfold tanT
  obtain ⟨hx0,hx1⟩:=inv_nat_bounds hn
  have hg0:(1 / 2:ℝ) ≤ tanG (1 / (n:ℝ)) k:=tanG_ge_half hx0 hx1 k
  have hg1_pos:0 < tanG (1 / (n:ℝ)) (k+1):=tanG_pos hx0 hx1 (k+1)
  have hg1_le:tanG (1 / (n:ℝ)) (k+1) ≤ 1:=tanG_le_one hx0 hx1 (k+1)
  have hc:(0:ℝ) ≤ (((2* k+1)* n:ℕ):ℝ):=by positivity
  rw [div_le_div_iff₀ (by norm_num) hg1_pos]
  nlinarith
lemma tanT_pos (n:ℕ) (hn:0 < n) (k:ℕ):0 < tanT n k:=by
  have h:=tanT_ge_half n hn k
  have hpos:(0:ℝ) < (((2* k+1)* n:ℕ):ℝ) / 2:=by positivity
  linarith
lemma tanT_rec (n:ℕ) (hn:0 < n) (k:ℕ) :
    tanT n k=(((2* k+1)* n:ℕ):ℝ) - 1 / tanT n (k+1):=by
  unfold tanT
  obtain ⟨hx0,hx1⟩:=inv_nat_bounds hn
  have hn':(n:ℝ)≠0:=by positivity
  have hg1:tanG (1 / (n:ℝ)) (k+1)≠0:=(tanG_pos hx0 hx1 (k+1)).ne'
  have hg2:tanG (1 / (n:ℝ)) (k+2)≠0:=(tanG_pos hx0 hx1 (k+2)).ne'
  have h2k1:((2* k+1:ℕ):ℝ)≠0:=by positivity
  have h2k3:((2* k+3:ℕ):ℝ)≠0:=by positivity
  have hrec:=tanG_recurrence (1 / (n:ℝ)) k
  have hrec':(2*(k:ℝ)+1)*(2*(k:ℝ)+3)*(n:ℝ)^2 *
      (tanG (1 / (n:ℝ)) k - tanG (1 / (n:ℝ)) (k+1))= -tanG (1 / (n:ℝ)) (k+2):=by
    push_cast at hrec
    field_simp at hrec
    linarith
  have heq:2*(k+1)+1=2* k+3:=by omega
  have heq2:k+1+1= k+2:=by omega
  rw [heq,heq2]
  push_cast
  field_simp
  linarith
lemma tan_eq_inv_tanT_zero (n:ℕ) (hn:0 < n) :
    Real.tan (1 / (n:ℝ))=1 / tanT n 0:=by
  obtain ⟨hx0,hx1⟩:=inv_nat_bounds hn
  have hn':(n:ℝ)≠0:=by positivity
  have h0:tanT n 0= Real.cos (1 / (n:ℝ)) / Real.sin (1 / (n:ℝ)):=by
    unfold tanT
    have hcos:=tanG_zero_eq_cos (1 / (n:ℝ))
    have hsin:=mul_tanG_one_eq_sin (1 / (n:ℝ))
    rw [hcos]
    have hg1:tanG (1 / (n:ℝ)) 1=(n:ℝ)* Real.sin (1 / (n:ℝ)):=by
      have:(1 / (n:ℝ))* tanG (1 / (n:ℝ)) 1= Real.sin (1 / (n:ℝ)):=hsin
      field_simp at this ⊢
      linarith
    rw [hg1]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul]
    field_simp
  have hcos_pos:0 < Real.cos (1 / (n:ℝ)):=by
    rw [← tanG_zero_eq_cos]; exact tanG_pos hx0 hx1 0
  have hsin_pos:0 < Real.sin (1 / (n:ℝ)):=by
    rw [← mul_tanG_one_eq_sin]
    exact mul_pos (by positivity) (tanG_pos hx0 hx1 1)
  rw [Real.tan_eq_sin_div_cos,h0]
  field_simp
def Mat2.Sm (q:ℤ):Mat2:=⟨q,-1,1,0⟩
lemma Mat2.det_Sm (q:ℤ):(Mat2.Sm q).det=1:=by
  simp [Mat2.Sm,Mat2.det]
lemma Mat2.Sm_act (q:ℤ) {y:ℝ} (hy:y≠0) :
    (Mat2.Sm q).act y=(q:ℝ) - 1 / y:=by
  simp only [Mat2.Sm,Mat2.act,Int.cast_neg,Int.cast_one,Int.cast_zero,one_mul,add_zero]
  field_simp
  ring
termination_by Q
decreasing_by
  have hQpos:(0:ℤ) < (Q:ℤ):=by omega
  have h1:0 ≤ P%(Q:ℤ):=Int.emod_nonneg P (by omega)
  have h2:P%(Q:ℤ) < (Q:ℤ):=Int.emod_lt_of_pos P hQpos
  omega
def oddTailPos (Q₁ R₁:ℕ):List ℤ:=
  let tl:=euclidCF (Q₁:ℤ) R₁
  if tl.length%2=1 then tl else toggleLast tl
lemma oddTailPos_spec (Q₁ R₁:ℕ) (hRpos:0 < R₁) (hR₁:R₁ < Q₁)
    (hcop:Nat.Coprime R₁ Q₁) :
    let tl:=oddTailPos Q₁ R₁
    tl.length%2=1 ∧
    (∀ d ∈ tl,1 ≤ d) ∧
    (Mat2.listProd tl).a=(Q₁:ℤ) ∧
    (Mat2.listProd tl).c=(R₁:ℤ) ∧
    0 ≤ (Mat2.listProd tl).b ∧
    (Mat2.listProd tl).b ≤ (Q₁:ℤ) ∧
    (Mat2.listProd tl).det= -1:=by
  dsimp only [oddTailPos]
  have hcop_int:Int.gcd (Q₁:ℤ) (R₁:ℤ)=1:=by
    rw [Int.gcd_def]
    simpa [Nat.gcd_comm] using hcop.gcd_eq_one
  have hne:=euclidCF_ne_nil (Q₁:ℤ) R₁ hRpos
  obtain ⟨hhead,htail,hlast,ha,hc,_,hdlt⟩:=euclidCF_spec R₁ (Q₁:ℤ) hRpos hcop_int
  set tl:=euclidCF (Q₁:ℤ) R₁
  have htl_pos:∀ d ∈ tl,1 ≤ d:=by
    cases htl:tl with
    | nil=> exact absurd htl hne
    | cons d0 ds' =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · rw [htl] at hhead
        simp only [List.head?_cons,Option.some.injEq] at hhead
        rw [hhead]
        exact Int.le_ediv_of_mul_le (by omega) (by omega)
      · rw [htl] at htail
        exact htail d hd'
  have hlast_ge2:2 ≤ tl.getLast hne:=by
    by_cases hR1:R₁=1
    · have htl_eq:tl=[(Q₁:ℤ)]:=by dsimp [tl]; rw [hR1,euclidCF]; simp
      have hgl1:tl.getLast hne=(Q₁:ℤ):=by simp only [htl_eq,List.getLast_singleton]
      rw [hgl1]; omega
    · exact hlast (by omega)
  have hb_pos:0 < (Mat2.listProd tl).b:=by
    cases htl:tl with
    | nil=> exact absurd htl hne
    | cons d0 ds' =>
      have hd0':1 ≤ d0:=htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
      have hds':∀ d ∈ ds',1 ≤ d:=fun d hd=> htl_pos d (by rw [htl]; exact List.mem_cons_of_mem _ hd)
      obtain ⟨_,hb',_,hd',_,_,hbd'⟩:=listProd_nonneg_cd ds' hds'
      simp only [Mat2.listProd,Mat2.S,Mat2.mul,one_mul,zero_mul,add_zero]
      nlinarith
  have hb_lt:(Mat2.listProd tl).b < (Q₁:ℤ):=by
    by_cases hR1:R₁=1
    · have htl_eq:tl=[(Q₁:ℤ)]:=by dsimp [tl]; rw [hR1,euclidCF]; simp
      rw [htl_eq]; simp [Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]; omega
    · have hdet:=Mat2.det_listProd tl
      have hdet_abs : |(Mat2.listProd tl).det| = 1:=by
        rw [hdet]
        rcases Nat.even_or_odd tl.length with ⟨m,hm⟩ | ⟨m,hm⟩
        · rw [hm,show m+ m=2* m by omega,pow_mul]; norm_num
        · rw [hm,pow_succ,pow_mul]; norm_num
      rw [Mat2.det,ha,hc] at hdet_abs
      have h1:(Mat2.listProd tl).b*(R₁:ℤ) ≤ (Q₁:ℤ)*(Mat2.listProd tl).d+1:=by
        have:=abs_le.mp hdet_abs.le
        linarith
      have hd_le:(Mat2.listProd tl).d ≤ (R₁:ℤ) - 1:=by omega
      have hmul:(Mat2.listProd tl).b*(R₁:ℤ) < (Q₁:ℤ)*(R₁:ℤ):=by nlinarith
      exact lt_of_mul_lt_mul_right hmul (by omega)
  by_cases hodd:tl.length%2=1
  · simp only [if_pos hodd]
    refine ⟨hodd,htl_pos,ha,hc,hb_pos.le,hb_lt.le,?_⟩
    rw [Mat2.det_listProd]
    have hex:∃ m,tl.length=2* m+1:=⟨tl.length / 2,by omega⟩
    obtain ⟨m,hm⟩:=hex
    rw [hm,pow_succ,pow_mul]; norm_num
  · simp only [if_neg hodd]
    have hlen:=toggleLast_length tl hne
    have hodd':(toggleLast tl).length%2=1:=by omega
    have hpos':∀ d ∈ toggleLast tl,1 ≤ d:=by
      cases htl:tl with
      | nil=> exact absurd htl hne
      | cons d0 ds' =>
        cases ds' with
        | nil =>
          simp only [toggleLast,List.mem_cons,List.not_mem_nil,or_false]
          intro d hd
          have h2:2 ≤ d0:=by
            have hgl1:tl.getLast hne= d0:=by simp only [htl,List.getLast_singleton]
            linarith
          rcases hd with rfl | rfl <;> omega
        | cons d1 ds'' =>
          have hd0':1 ≤ d0:=htl_pos d0 (by rw [htl]; exact List.mem_cons_self ..)
          have htl':=toggleLast_mem_tail tl hne
            (fun d hd=> htl_pos d (List.mem_of_mem_tail hd)) (Or.inl hlast_ge2)
          rw [htl] at htl'
          intro d hd
          simp only [toggleLast] at hd htl'
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact hd0'
          · exact htl' d hd'
    obtain ⟨ha',hc',hb',_⟩:=listProd_toggleLast tl hne
    refine ⟨hodd',hpos',by rw [ha',ha],by rw [hc',hc],
      by rw [hb',ha]; omega,by rw [hb',ha]; omega,?_⟩
    rw [Mat2.det_listProd]
    have hex:∃ m,(toggleLast tl).length=2* m+1:=⟨(toggleLast tl).length / 2,by omega⟩
    obtain ⟨m,hm⟩:=hex
    rw [hm,pow_succ,pow_mul]; norm_num
def tanMat (M₀:Mat2) (n:ℕ):ℕ→ Mat2
  | 0=> M₀
  | k+1=>(tanMat M₀ n k).mul (Mat2.Sm (((2* k+1)* n:ℕ):ℤ))
lemma tanMat_det (M₀:Mat2) (n k:ℕ) :
    (tanMat M₀ n k).det= M₀.det:=by
  induction k with
  | zero=> rfl
  | succ k ih =>
    simp only [tanMat,Mat2.det_mul,Mat2.det_Sm,mul_one,ih]
lemma tanMat_cd_step (M₀:Mat2) (n k:ℕ) :
    (tanMat M₀ n (k+1)).c=(((2* k+1)* n:ℕ):ℤ)*(tanMat M₀ n k).c+(tanMat M₀ n k).d ∧
    (tanMat M₀ n (k+1)).d= -(tanMat M₀ n k).c:=by
  simp [tanMat,Mat2.mul,Mat2.Sm,mul_comm]
lemma tanMat_eventually_growing (M₀:Mat2) (n:ℕ) (hn:0 < n)
    (hdet:M₀.det≠0) :
    ∃ k₀:ℕ,1 ≤ k₀∧ ∀ k,k₀ ≤ k →
      (tanMat M₀ n k).d.natAbs < (tanMat M₀ n k).c.natAbs:=by
  have persist:∀ k,1 ≤ k→(tanMat M₀ n k).d.natAbs < (tanMat M₀ n k).c.natAbs →
      ∀ j,k ≤ j→(tanMat M₀ n j).d.natAbs < (tanMat M₀ n j).c.natAbs:=by
    intro k hk hlt j hj
    obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction m with
    | zero=> simpa using hlt
    | succ m ih =>
      have h1:=ih (by omega)
      rw [← Nat.add_assoc]
      obtain ⟨hc,hd⟩:=tanMat_cd_step M₀ n (k+ m)
      have hcoeff:3 ≤ (2*(k+ m)+1)* n:=by nlinarith
      rw [hc,hd,Int.natAbs_neg]
      have htri:(((2*(k+ m)+1)* n:ℕ):ℤ).natAbs*(tanMat M₀ n (k+ m)).c.natAbs ≤
          ((((2*(k+ m)+1)* n:ℕ):ℤ)*(tanMat M₀ n (k+ m)).c +
            (tanMat M₀ n (k+ m)).d).natAbs+(tanMat M₀ n (k+ m)).d.natAbs:=by
        have:=Int.natAbs_add_le
          ((((2*(k+ m)+1)* n:ℕ):ℤ)*(tanMat M₀ n (k+ m)).c+(tanMat M₀ n (k+ m)).d)
          (-(tanMat M₀ n (k+ m)).d)
        simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul] at this
        exact this
      simp only [Int.natAbs_natCast] at htri
      have h3c:3*(tanMat M₀ n (k+ m)).c.natAbs ≤
          ((2*(k+ m)+1)* n)*(tanMat M₀ n (k+ m)).c.natAbs:=
        Nat.mul_le_mul_right _ hcoeff
      omega
  suffices hfind:∀ B:ℕ,∀ k,1 ≤ k→(tanMat M₀ n k).d.natAbs ≤ B →
      ∃ j,1 ≤ j∧(tanMat M₀ n j).d.natAbs < (tanMat M₀ n j).c.natAbs by
    obtain ⟨j,hj1,hjlt⟩:=hfind (tanMat M₀ n 1).d.natAbs 1 le_rfl le_rfl
    exact ⟨j,hj1,persist j hj1 hjlt⟩
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro k hk hB
    by_cases hlt:(tanMat M₀ n k).d.natAbs < (tanMat M₀ n k).c.natAbs
    · exact ⟨k,hk,hlt⟩
    · by_cases hc0:(tanMat M₀ n k).c=0
      · have hd0:(tanMat M₀ n k).d≠0:=by
          intro hd0
          have hdk:(tanMat M₀ n k).det= M₀.det:=tanMat_det M₀ n k
          have:(tanMat M₀ n k).det=0:=by simp [Mat2.det,hc0,hd0]
          rw [this] at hdk
          exact hdet hdk.symm
        obtain ⟨hc',hd'⟩:=tanMat_cd_step M₀ n k
        refine ⟨k+1,by omega,?_⟩
        rw [hc',hd',hc0]
        simp [Int.natAbs_pos.mpr hd0]
      · by_cases heq:(tanMat M₀ n k).d.natAbs=(tanMat M₀ n k).c.natAbs
        · obtain ⟨hc',hd'⟩:=tanMat_cd_step M₀ n k
          have hcoeff:3 ≤ (2* k+1)* n:=by nlinarith
          have hcpos:0 < (tanMat M₀ n k).c.natAbs:=Int.natAbs_pos.mpr hc0
          have htri:(((2* k+1)* n:ℕ):ℤ).natAbs*(tanMat M₀ n k).c.natAbs ≤
              ((((2* k+1)* n:ℕ):ℤ)*(tanMat M₀ n k).c +
                (tanMat M₀ n k).d).natAbs+(tanMat M₀ n k).d.natAbs:=by
            have:=Int.natAbs_add_le
              ((((2* k+1)* n:ℕ):ℤ)*(tanMat M₀ n k).c+(tanMat M₀ n k).d)
              (-(tanMat M₀ n k).d)
            simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul] at this
            exact this
          simp only [Int.natAbs_natCast] at htri
          have h3c:3*(tanMat M₀ n k).c.natAbs ≤
              ((2* k+1)* n)*(tanMat M₀ n k).c.natAbs:=
            Nat.mul_le_mul_right _ hcoeff
          refine ⟨k+1,by omega,?_⟩
          rw [hc',hd',Int.natAbs_neg]
          omega
        · have hstrict:(tanMat M₀ n k).c.natAbs < B:=by omega
          obtain ⟨_,hd'⟩:=tanMat_cd_step M₀ n k
          exact ih (tanMat M₀ n k).c.natAbs hstrict (k+1) (by omega)
            (by rw [hd',Int.natAbs_neg])
lemma tanMat_act_eq (M₀:Mat2) (n:ℕ) (hn:0 < n) :
    ∀ k,(tanMat M₀ n k).act (tanT n k)= M₀.act (tanT n 0):=by
  intro k
  induction k with
  | zero=> rfl
  | succ k ih =>
    rw [← ih,tanMat]
    have ht1:tanT n (k+1)≠0:=(tanT_pos n hn (k+1)).ne'
    have hS:(Mat2.Sm (((2* k+1)* n:ℕ):ℤ)).act (tanT n (k+1))= tanT n k:=by
      rw [Mat2.Sm_act _ ht1,tanT_rec n hn k]
      push_cast; rfl
    have hdenS:((Mat2.Sm (((2* k+1)* n:ℕ):ℤ)).c:ℝ)* tanT n (k+1) +
        ((Mat2.Sm (((2* k+1)* n:ℕ):ℤ)).d:ℝ)≠0:=by
      simpa [Mat2.Sm] using ht1
    rw [Mat2.mul_act _ _ hdenS,hS]
lemma initial_reduction_pH2 (M₀:Mat2) (n:ℕ) (hn:0 < n) (hdet:M₀.det≠0) :
    let K:=M₀.det.natAbs
    ∃ (k₀:ℕ) (pref:List ℤ) (A D:ℕ) (B:ℤ),
      4* K+2 ≤ k₀ ∧
      (∀ d ∈ pref.tail,1 ≤ d) ∧
      0 < A∧0 < D∧ A* D= K ∧
      |B| ≤ 2*(K:ℤ) ∧
      M₀.act (tanT n 0) =
        (Mat2.listProd pref).act (((A:ℝ)* tanT n k₀+(B:ℝ)) / (D:ℝ)):=by
  intro K
  have hKpos:0 < K:=Int.natAbs_pos.mpr hdet
  obtain ⟨k₁,_,hk₁⟩:=tanMat_eventually_growing M₀ n hn hdet
  let k₀:=max k₁ (4* K+2)
  have hk₀_1:k₁ ≤ k₀:=le_max_left _ _
  have hk₀_2:4* K+2 ≤ k₀:=le_max_right _ _
  let Mk:=tanMat M₀ n k₀
  have hlt:Mk.d.natAbs < Mk.c.natAbs:=hk₁ k₀ hk₀_1
  have hc_ne:Mk.c≠0:=by
    intro h; rw [h] at hlt; simp at hlt
  let sgn:ℤ:=if 0 < Mk.c then 1 else -1
  let M:Mat2:=⟨sgn* Mk.a,sgn* Mk.b,sgn* Mk.c,sgn* Mk.d⟩
  have hMc_pos:0 < M.c:=by
    dsimp [M,sgn]; split_ifs <;> omega
  have hMd_lt:M.d.natAbs < M.c.natAbs:=by
    dsimp [M,sgn]; split_ifs <;> simpa [Int.natAbs_neg] using hlt
  have hMdet_abs:M.det.natAbs= K:=by
    have h1:M.det= Mk.det:=by
      dsimp [M,Mat2.det,sgn]; split_ifs <;> ring
    rw [h1,tanMat_det]
  have hM_act:M.act (tanT n k₀)= Mk.act (tanT n k₀):=by
    dsimp [M,Mat2.act,sgn]
    split_ifs
    · simp
    · simp only [Int.cast_neg,neg_mul,one_mul]
      rw [show -((Mk.a:ℝ)* tanT n k₀)+ -(Mk.b:ℝ) =
            -((Mk.a:ℝ)* tanT n k₀+(Mk.b:ℝ)) by ring,
          show -((Mk.c:ℝ)* tanT n k₀)+ -(Mk.d:ℝ) =
            -((Mk.c:ℝ)* tanT n k₀+(Mk.d:ℝ)) by ring,
          neg_div_neg_eq]
  let A:ℕ:=Int.gcd M.a M.c
  have hApos:0 < A:=by
    have:0 < M.c.natAbs:=Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.gcd_pos_of_pos_right _ this
  have hA_dvd_a:(A:ℤ)∣ M.a:=Int.gcd_dvd_left M.a M.c
  have hA_dvd_c:(A:ℤ)∣ M.c:=Int.gcd_dvd_right M.a M.c
  let P:ℤ:=M.a / (A:ℤ)
  let Q:ℕ:=M.c.natAbs / A
  have hQpos:0 < Q:=by
    have h1:A∣ M.c.natAbs:=Int.natAbs_dvd_natAbs.mpr hA_dvd_c
    have h2:0 < M.c.natAbs:=Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd h2 h1) hApos
  have hMa:M.a=(A:ℤ)* P:=(Int.mul_ediv_cancel' hA_dvd_a).symm
  have hMc:M.c=(A:ℤ)*(Q:ℤ):=by
    have h1:M.c=(M.c.natAbs:ℤ):=(Int.natAbs_of_nonneg hMc_pos.le).symm
    have h2:A* Q= M.c.natAbs:=Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr hA_dvd_c)
    rw [h1]; exact_mod_cast h2.symm
  have hcop:Int.gcd P (Q:ℤ)=1:=by
    have h1:Int.gcd M.a M.c= A* Int.gcd P (Q:ℤ):=by
      rw [hMa,hMc]
      simp [Int.gcd_def,Int.natAbs_mul,Nat.gcd_mul_left]
    have h2:A= A* Int.gcd P (Q:ℤ):=h1
    exact Nat.eq_of_mul_eq_mul_left hApos (by omega)
  have hA_dvd_K:A∣ K:=by
    rw [← hMdet_abs]
    have:(A:ℤ)∣ M.det:=by
      unfold Mat2.det
      exact dvd_sub (dvd_mul_of_dvd_left hA_dvd_a _) (dvd_mul_of_dvd_right hA_dvd_c _)
    exact Int.natAbs_dvd_natAbs.mpr this
  let D:ℕ:=K / A
  have hAD:A* D= K:=Nat.mul_div_cancel' hA_dvd_K
  have hDpos:0 < D:=by
    by_contra h; push Not at h
    have hD0:D=0:=Nat.eq_zero_of_le_zero h
    rw [hD0,mul_zero] at hAD; omega
  let wantOdd:Bool:=decide (M.det < 0)
  let pref:=parityCF P Q wantOdd
  obtain ⟨_,hpref_tail,hVa,hVc,hVd0,hVdle,hVdet⟩:=parityCF_spec P Q hQpos hcop wantOdd
  set V:=Mat2.listProd pref
  have hMdet_sign:M.det=(if wantOdd then -1 else 1)*(K:ℤ):=by
    dsimp [wantOdd]
    have hK_eq:(K:ℤ)= |M.det|:=by
      rw [← hMdet_abs]; exact Int.natCast_natAbs M.det
    rw [hK_eq]
    by_cases hneg:M.det < 0
    · simp [hneg,abs_of_neg hneg]
    · simp [hneg,abs_of_nonneg (not_lt.mp hneg)]
  have hQ_dvd:(Q:ℤ)∣ M.d - (D:ℤ)* V.d:=by
    have h1:(A:ℤ)*(P* M.d - (Q:ℤ)* M.b)= M.det:=by
      unfold Mat2.det; rw [hMa,hMc]; ring
    have h2:P* M.d - (Q:ℤ)* M.b=(if wantOdd then -1 else 1)*(D:ℤ):=by
      have hK':(K:ℤ)=(A:ℤ)*(D:ℤ):=by exact_mod_cast hAD.symm
      rw [hMdet_sign,hK'] at h1
      exact mul_left_cancel₀ (by omega:(A:ℤ)≠0) (by linear_combination h1)
    have h3:P* V.d - (Q:ℤ)* V.b=(if wantOdd then -1 else 1):=by
      rw [← hVdet,Mat2.det,hVa,hVc]; ring
    have h4:P*(M.d - (D:ℤ)* V.d)=(Q:ℤ)*(M.b - (D:ℤ)* V.b):=by
      linear_combination h2 - (D:ℤ)* h3
    have hQdvdP:(Q:ℤ)∣ P*(M.d - (D:ℤ)* V.d):=⟨M.b - (D:ℤ)* V.b,h4⟩
    have hcop_sym:IsCoprime (Q:ℤ) P:=by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm]; exact hcop
    exact hcop_sym.dvd_of_dvd_mul_left hQdvdP
  let B:ℤ:=(M.d - (D:ℤ)* V.d) / (Q:ℤ)
  have hB_eq:M.d= B*(Q:ℤ)+(D:ℤ)* V.d:=by
    have h1:(Q:ℤ)* B= M.d - (D:ℤ)* V.d:=Int.mul_ediv_cancel' hQ_dvd
    linarith
  have hMb_eq:M.b= B* P+(D:ℤ)* V.b:=by
    have h1:(A:ℤ)*(P* M.d - (Q:ℤ)* M.b)= M.det:=by
      unfold Mat2.det; rw [hMa,hMc]; ring
    have h2:P* M.d - (Q:ℤ)* M.b=(if wantOdd then -1 else 1)*(D:ℤ):=by
      have hK':(K:ℤ)=(A:ℤ)*(D:ℤ):=by exact_mod_cast hAD.symm
      rw [hMdet_sign,hK'] at h1
      exact mul_left_cancel₀ (by omega:(A:ℤ)≠0) (by linear_combination h1)
    have h3:P* V.d - (Q:ℤ)* V.b=(if wantOdd then -1 else 1):=by
      rw [← hVdet,Mat2.det,hVa,hVc]; ring
    have h4:(Q:ℤ)* M.b=(Q:ℤ)*(B* P+(D:ℤ)* V.b):=by
      linear_combination -h2+(D:ℤ)* h3+ P* hB_eq
    exact mul_left_cancel₀ (by omega:(Q:ℤ)≠0) h4
  have hMat_eq:M= V.mul ⟨(A:ℤ),B,0,(D:ℤ)⟩:=by
    apply Mat2.ext
    · simp only [Mat2.mul,mul_zero,add_zero,hVa]; linarith
    · simp only [Mat2.mul,hVa]; linarith
    · simp only [Mat2.mul,mul_zero,add_zero,hVc]; linarith
    · simp only [Mat2.mul,hVc]; linarith
  have hB_bound : |B| ≤ 2*(K:ℤ):=by
    have h1 : |B| * (Q:ℤ)= |B*(Q:ℤ)|:=by
      rw [abs_mul,abs_of_pos (by omega:(0:ℤ) < (Q:ℤ))]
    have h2 : |M.d| ≤ (A:ℤ)*(Q:ℤ):=by
      have h3:(M.d.natAbs:ℤ) ≤ (M.c.natAbs:ℤ):=by exact_mod_cast hMd_lt.le
      rw [Int.natCast_natAbs,Int.natCast_natAbs] at h3
      rw [hMc,abs_of_pos (by positivity:(0:ℤ) < (A:ℤ)*(Q:ℤ))] at h3
      exact h3
    have h3 : |(D:ℤ)* V.d| ≤ (D:ℤ)*(Q:ℤ):=by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hVdle (by omega)
    have h4 : |B*(Q:ℤ)| ≤ |M.d| + |(D:ℤ)* V.d|:=by
      have:B*(Q:ℤ)= M.d - (D:ℤ)* V.d:=by linarith
      rw [this]
      exact abs_sub M.d ((D:ℤ)* V.d)
    have h5 : |B| * (Q:ℤ) ≤ ((A:ℤ)+(D:ℤ))*(Q:ℤ):=by linarith
    have h6 : |B| ≤ (A:ℤ)+(D:ℤ):=le_of_mul_le_mul_right h5 (by omega)
    have hAK:A ≤ K:=Nat.le_of_dvd hKpos hA_dvd_K
    have hDK:D ≤ K:=Nat.div_le_self K A
    omega
  refine ⟨k₀,pref,A,D,B,hk₀_2,hpref_tail,hApos,hDpos,hAD,hB_bound,?_⟩
  rw [← tanMat_act_eq M₀ n hn k₀,← hM_act,hMat_eq]
  have hD_ne:((0:ℤ):ℝ)* tanT n k₀+((D:ℤ):ℝ)≠0:=by
    simp only [Int.cast_zero,zero_mul,zero_add]
    exact_mod_cast hDpos.ne'
  rw [Mat2.mul_act V ⟨(A:ℤ),B,0,(D:ℤ)⟩ hD_ne]
  congr 1
  simp [Mat2.act]
def nextDigitData_pH2 (n K:ℕ) (A D:ℕ) (B:ℤ) (k:ℕ) :
    ℤ × List ℤ × ℕ × ℤ × ℕ:=
  let c:ℤ:=(((2* k+1)* n:ℕ):ℤ)
  let num:ℤ:=(A:ℤ)* c+ B
  let q:ℤ:=num / (D:ℤ)
  let r:ℕ:=(num%(D:ℤ)).toNat
  let g:ℕ:=Nat.gcd D r
  let Q₁:ℕ:=D / g
  let R₁:ℕ:=r / g
  if R₁=0 then
    (q - 1,[1],g,-((A:ℤ)),K / g)
  else
    let tl:List ℤ:=oddTailPos Q₁ R₁
    let Q'₁:ℤ:=(Mat2.listProd tl).b
    (q,tl,g,-((A:ℤ)* Q'₁),K / g)
lemma nextDigitData_step_pH2 (n K:ℕ) (hn:0 < n) (hK:0 < K)
    (A D:ℕ) (B:ℤ) (k:ℕ)
    (_hA:0 < A) (hD:0 < D) (hAD:A* D= K)
    (hk:4* K+2 ≤ k) :
    let res:=nextDigitData_pH2 n K A D B k
    let d0:=res.1
    let tl:=res.2.1
    let A':=res.2.2.1
    let B':=res.2.2.2.1
    let D':=res.2.2.2.2
    tl.length%2=1 ∧
    (∀ d ∈ tl,1 ≤ d) ∧
    0 < A'∧0 < D'∧ A'* D'= K ∧
    -(D':ℤ) ≤ B'∧ B' ≤ 0 ∧
    1 < ((A':ℝ)* tanT n (k+1)+(B':ℝ)) / (D':ℝ) ∧
    ((A:ℝ)* tanT n k+(B:ℝ)) / (D:ℝ) =
      (Mat2.listProd (d0 :: tl)).act (((A':ℝ)* tanT n (k+1)+(B':ℝ)) / (D':ℝ)):=by
  dsimp only [nextDigitData_pH2]
  set c:ℤ:=(((2* k+1)* n:ℕ):ℤ)
  set num:ℤ:=(A:ℤ)* c+ B
  set q:ℤ:=num / (D:ℤ)
  set r:ℕ:=(num%(D:ℤ)).toNat
  set g:ℕ:=Nat.gcd D r
  set Q₁:ℕ:=D / g
  set R₁:ℕ:=r / g
  have hr_nn:0 ≤ num%(D:ℤ):=Int.emod_nonneg num (by omega)
  have hr_lt:num%(D:ℤ) < (D:ℤ):=Int.emod_lt_of_pos num (by omega)
  have hr_cast:(r:ℤ)= num%(D:ℤ):=Int.toNat_of_nonneg hr_nn
  have hnum_eq:num= q*(D:ℤ)+(r:ℤ):=by
    have:=Int.emod_add_mul_ediv num (D:ℤ)
    rw [← hr_cast] at this; linarith
  have hg_pos:0 < g:=Nat.gcd_pos_of_pos_left r hD
  have hg_dvd_D:g∣ D:=Nat.gcd_dvd_left D r
  have hg_dvd_r:g∣ r:=Nat.gcd_dvd_right D r
  have hg_dvd_K:g∣ K:=dvd_trans hg_dvd_D (by rw [← hAD]; exact dvd_mul_left D A)
  have hQ₁_pos:0 < Q₁:=Nat.div_pos (Nat.le_of_dvd hD hg_dvd_D) hg_pos
  have hgQ₁:g* Q₁= D:=Nat.mul_div_cancel' hg_dvd_D
  have hgR₁:g* R₁= r:=Nat.mul_div_cancel' hg_dvd_r
  have hR₁_lt:R₁ < Q₁:=by
    have:g* R₁ < g* Q₁:=by rw [hgR₁,hgQ₁]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop:Nat.Coprime R₁ Q₁:=(Nat.coprime_div_gcd_div_gcd hg_pos).symm
  set D':ℕ:=K / g
  have hgD':g* D'= K:=Nat.mul_div_cancel' hg_dvd_K
  have hD'_pos:0 < D':=by
    by_contra h; push Not at h
    have hD'0:D'=0:=Nat.eq_zero_of_le_zero h
    rw [hD'0,mul_zero] at hgD'; omega
  have hD'_eq:D'= A* Q₁:=by
    have:g* D'= g*(A* Q₁):=by
      calc g* D'= K:=hgD'
        _= A* D:=hAD.symm
        _= A*(g* Q₁):=by rw [hgQ₁]
        _= g*(A* Q₁):=by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  have hD'_le_K:D' ≤ K:=Nat.div_le_self K g
  have ht_big:2*(K:ℝ) < tanT n (k+1):=by
    have h1:=tanT_ge_half n hn (k+1)
    have h2:4* K < (2*(k+1)+1)* n:=by nlinarith
    have h2':4*(K:ℝ) < (((2*(k+1)+1)* n:ℕ):ℝ):=by exact_mod_cast h2
    linarith
  have ht1:tanT n (k+1)≠0:=(tanT_pos n hn (k+1)).ne'
  have hD_ne:(D:ℝ)≠0:=by positivity
  have hnum':(num:ℝ)=(A:ℝ)*(((2* k+1)* n:ℕ):ℝ)+(B:ℝ):=by
    dsimp [num,c]; push_cast; ring
  have hbase_act:((A:ℝ)* tanT n k+(B:ℝ)) / (D:ℝ) =
      (Mat2.mk num (-(A:ℤ)) (D:ℤ) 0).act (tanT n (k+1)):=by
    rw [tanT_rec n hn k]
    simp only [Mat2.act,Int.cast_neg,Int.cast_zero,add_zero]
    rw [hnum']
    push_cast
    field_simp
    ring
  by_cases hR0:R₁=0
  · simp only [if_pos hR0]
    have hQ1:Q₁=1:=by rw [hR0] at hcop; simpa using hcop
    have hr0:r=0:=by rw [← hgR₁,hR0,mul_zero]
    have hgD:g= D:=by rw [← hgQ₁,hQ1,mul_one]
    have hD'A:D'= A:=by rw [hD'_eq,hQ1,mul_one]
    have hB'_ge : -(D':ℤ) ≤ -(A:ℤ):=by rw [hD'A]
    have hB'_le : -(A:ℤ) ≤ 0:=by omega
    have hy'_gt1:1 < ((g:ℝ)* tanT n (k+1)+((-(A:ℤ):ℤ):ℝ)) / (D':ℝ):=by
      rw [one_lt_div (by positivity:(0:ℝ) < (D':ℝ))]
      have hg1:(1:ℝ) ≤ (g:ℝ):=by exact_mod_cast hg_pos
      have hD'K:(D':ℝ) ≤ (K:ℝ):=by exact_mod_cast hD'_le_K
      have hB'ge' : -(D':ℝ) ≤ ((-(A:ℤ):ℤ):ℝ):=by exact_mod_cast hB'_ge
      nlinarith
    refine ⟨by simp,by simp,hg_pos,hD'_pos,hgD',hB'_ge,hB'_le,hy'_gt1,?_⟩
    set V:Mat2:=Mat2.listProd [q - 1,1]
    have hmat:V.mul ⟨(g:ℤ),-(A:ℤ),0,(D':ℤ)⟩=⟨num,-(A:ℤ),(D:ℤ),0⟩:=by
      apply Mat2.ext
      · simp only [V,Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
        rw [hgD]; linarith [show num= q*(D:ℤ) by rw [hnum_eq,hr0]; simp]
      · simp only [V,Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
        rw [hD'A]; ring
      · simp only [V,Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
        rw [hgD]; ring
      · simp only [V,Mat2.listProd,Mat2.S,Mat2.I,Mat2.mul]
        rw [hD'A]; ring
    have hden_U:((0:ℤ):ℝ)* tanT n (k+1)+((D':ℤ):ℝ)≠0:=by
      simp only [Int.cast_zero,zero_mul,zero_add]
      exact_mod_cast hD'_pos.ne'
    have hact1:(V.mul ⟨(g:ℤ),-(A:ℤ),0,(D':ℤ)⟩).act (tanT n (k+1)) =
        V.act (((g:ℝ)* tanT n (k+1)+((-(A:ℤ):ℤ):ℝ)) / (D':ℝ)):=by
      rw [Mat2.mul_act V _ hden_U]
      congr 1
      simp [Mat2.act]
    rw [hbase_act,← hmat,hact1]
  · simp only [if_neg hR0]
    have hRpos:0 < R₁:=Nat.pos_of_ne_zero hR0
    set tl:List ℤ:=oddTailPos Q₁ R₁
    set W:Mat2:=Mat2.listProd tl
    obtain ⟨htl_odd,htl_pos,hWa,hWc,hWb0,hWble,hWdet⟩:=
      oddTailPos_spec Q₁ R₁ hRpos hR₁_lt hcop
    set B':ℤ:=-((A:ℤ)* W.b)
    have hB'_le:B' ≤ 0:=by dsimp [B']; nlinarith
    have hB'_ge : -(D':ℤ) ≤ B':=by
      dsimp [B']; rw [hD'_eq]; push_cast; nlinarith
    have hy'_gt1:1 < ((g:ℝ)* tanT n (k+1)+(B':ℝ)) / (D':ℝ):=by
      rw [one_lt_div (by positivity:(0:ℝ) < (D':ℝ))]
      have hg1:(1:ℝ) ≤ (g:ℝ):=by exact_mod_cast hg_pos
      have hD'K:(D':ℝ) ≤ (K:ℝ):=by exact_mod_cast hD'_le_K
      have hB'ge' : -(D':ℝ) ≤ (B':ℝ):=by exact_mod_cast hB'_ge
      nlinarith
    refine ⟨htl_odd,htl_pos,hg_pos,hD'_pos,hgD',hB'_ge,hB'_le,hy'_gt1,?_⟩
    set V:Mat2:=Mat2.listProd (q :: tl)
    have hV_eq:V=(Mat2.S q).mul W:=rfl
    have hmat:V.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩=⟨num,-(A:ℤ),(D:ℤ),0⟩:=by
      rw [hV_eq,Mat2.mul_assoc]
      have hWmul:W.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩ =
          ⟨(D:ℤ),0,(r:ℤ),-(A:ℤ)⟩:=by
        apply Mat2.ext
        · simp only [Mat2.mul,mul_zero,add_zero]
          rw [hWa]; exact_mod_cast (mul_comm Q₁ g ▸ hgQ₁)
        · simp only [Mat2.mul,B']
          rw [hWa,hD'_eq]; push_cast; ring
        · simp only [Mat2.mul,mul_zero,add_zero]
          rw [hWc]; exact_mod_cast (mul_comm R₁ g ▸ hgR₁)
        · simp only [Mat2.mul,B']
          have hdet1:(Q₁:ℤ)* W.d - W.b*(R₁:ℤ)= -1:=by
            rw [← hWa,← hWc]; exact hWdet
          rw [hWc,hD'_eq]; push_cast
          linear_combination (A:ℤ)* hdet1
      rw [hWmul]
      apply Mat2.ext
      · simp only [Mat2.S,Mat2.mul,one_mul]; linarith
      · simp [Mat2.S,Mat2.mul]
      · simp [Mat2.S,Mat2.mul]
      · simp [Mat2.S,Mat2.mul]
    have hden_U:((0:ℤ):ℝ)* tanT n (k+1)+((D':ℤ):ℝ)≠0:=by
      simp only [Int.cast_zero,zero_mul,zero_add]
      exact_mod_cast hD'_pos.ne'
    have hact1:(V.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩).act (tanT n (k+1)) =
        V.act (((g:ℝ)* tanT n (k+1)+(B':ℝ)) / (D':ℝ)):=by
      rw [Mat2.mul_act V _ hden_U]
      congr 1
      simp [Mat2.act]
    rw [hbase_act,← hmat,hact1]
lemma nextDigitData_mod_eq_pH2 (n K:ℕ) (_hK:0 < K)
    (A D:ℕ) (B:ℤ) (k₁ k₂:ℕ) (_hD:0 < D) (hAD:A* D= K)
    (hmod:k₁% K= k₂% K) :
    (nextDigitData_pH2 n K A D B k₁).2=(nextDigitData_pH2 n K A D B k₂).2:=by
  dsimp only [nextDigitData_pH2]
  have hD_dvd_K:(D:ℤ)∣(K:ℤ):=by
    refine ⟨(A:ℤ),?_⟩
    exact_mod_cast (mul_comm A D ▸ hAD.symm)
  have hk_mod:((k₁:ℤ) - (k₂:ℤ))%(D:ℤ)=0:=by
    have hK_dvd:(K:ℤ)∣(k₁:ℤ) - (k₂:ℤ):=by
      rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]
      have:(k₁:ℤ)%(K:ℤ)=(k₂:ℤ)%(K:ℤ):=by exact_mod_cast hmod
      rw [this,sub_self,Int.zero_emod]
    exact Int.emod_eq_zero_of_dvd (dvd_trans hD_dvd_K hK_dvd)
  have hrem:((A:ℤ)*(((2* k₁+1)* n:ℕ):ℤ)+ B)%(D:ℤ) =
      ((A:ℤ)*(((2* k₂+1)* n:ℕ):ℤ)+ B)%(D:ℤ):=by
    have hdiff:((A:ℤ)*(((2* k₁+1)* n:ℕ):ℤ)+ B) -
        ((A:ℤ)*(((2* k₂+1)* n:ℕ):ℤ)+ B) =
        (A:ℤ)*(2*(n:ℤ))*((k₁:ℤ) - (k₂:ℤ)):=by push_cast; ring
    have hdvd:(D:ℤ)∣((A:ℤ)*(((2* k₁+1)* n:ℕ):ℤ)+ B) -
        ((A:ℤ)*(((2* k₂+1)* n:ℕ):ℤ)+ B):=by
      rw [hdiff]
      exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero hk_mod) _
    exact Int.ModEq.eq (Int.modEq_iff_dvd.mpr hdvd).symm
  simp only [hrem]
  split_ifs <;> rfl
lemma nextDigitData_q_shift_pH2 (n K:ℕ) (A D:ℕ) (B:ℤ) (k b T:ℕ)
    (hD:0 < D) (hDT:D∣ T) :
    (nextDigitData_pH2 n K A D B (k+ b* T)).1 =
      (nextDigitData_pH2 n K A D B k).1+(b:ℤ)*((2* n*(T / D)* A:ℕ):ℤ):=by
  dsimp only [nextDigitData_pH2]
  set qT:ℕ:=T / D
  have hT_eq:(T:ℤ)=(D:ℤ)*(qT:ℤ):=by
    exact_mod_cast (Nat.mul_div_cancel' hDT).symm
  have hnum:(A:ℤ)*(((2*(k+ b* T)+1)* n:ℕ):ℤ)+ B =
      ((A:ℤ)*(((2* k+1)* n:ℕ):ℤ)+ B) +
      (D:ℤ)*((b:ℤ)*((2* n* qT* A:ℕ):ℤ)):=by
    push_cast
    linear_combination 2*(A:ℤ)*(b:ℤ)*(n:ℤ)* hT_eq
  have hmod:((A:ℤ)*(((2*(k+ b* T)+1)* n:ℕ):ℤ)+ B)%(D:ℤ) =
      ((A:ℤ)*(((2* k+1)* n:ℕ):ℤ)+ B)%(D:ℤ):=by
    rw [hnum,Int.add_mul_emod_self_left]
  have hdiv:((A:ℤ)*(((2*(k+ b* T)+1)* n:ℕ):ℤ)+ B) / (D:ℤ) =
      ((A:ℤ)*(((2* k+1)* n:ℕ):ℤ)+ B) / (D:ℤ) +
        (b:ℤ)*((2* n* qT* A:ℕ):ℤ):=by
    rw [hnum,Int.add_mul_ediv_left _ _ (by omega:(D:ℤ)≠0)]
  simp only [hmod]
  split_ifs
  · dsimp only
    rw [hdiv]; ring
  · exact hdiv
def stateStep_pH2 (n K:ℕ) (hK:0 < K) (s:State K):State K:=
  let res:=nextDigitData_pH2 n K s.A s.D s.B s.m.val
  ⟨res.2.2.1,res.2.2.2.1,res.2.2.2.2,⟨(s.m.val+1)% K,Nat.mod_lt _ hK⟩⟩
lemma stateStep_eq_at_k_pH2 (n K:ℕ) (hK:0 < K) (s:State K) (k:ℕ)
    (hD:0 < s.D) (hAD:s.A* s.D= K) (hm:s.m.val= k% K) :
    let res:=nextDigitData_pH2 n K s.A s.D s.B k
    stateStep_pH2 n K hK s=⟨res.2.2.1,res.2.2.2.1,res.2.2.2.2,⟨(k+1)% K,Nat.mod_lt _ hK⟩⟩:=by
  dsimp only [stateStep_pH2]
  have hmod:s.m.val% K= k% K:=by rw [hm,Nat.mod_mod]
  have h2:=nextDigitData_mod_eq_pH2 n K hK s.A s.D s.B s.m.val k hD hAD hmod
  have hm1:(s.m.val+1)% K=(k+1)% K:=by
    rw [hm,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
  simp only [h2,hm1]
lemma orbit_eventually_periodic_pH2 (n K:ℕ) (hn:0 < n) (hK:0 < K)
    (k₁:ℕ) (hk₁:4* K+2 ≤ k₁)
    (A₁ D₁:ℕ) (B₁:ℤ) (hA₁:0 < A₁) (hD₁:0 < D₁) (hAD₁:A₁* D₁= K)
    (hB₁_ge : -(D₁:ℤ) ≤ B₁) (hB₁_le:B₁ ≤ 0) :
    let st:ℕ→ State K:=fun j=>(stateStep_pH2 n K hK)^[j] ⟨A₁,B₁,D₁,⟨k₁% K,Nat.mod_lt _ hK⟩⟩
    (∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) ≤ (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K) ∧
    ∃ J₀ T:ℕ,0 < T∧ K∣ T∧ ∀ j,st (J₀+ j+ T)= st (J₀+ j):=by
  intro st
  have hinv:∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) ≤ (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K:=by
    intro j
    induction j with
    | zero=> exact ⟨hA₁,hD₁,hAD₁,hB₁_ge,hB₁_le,rfl⟩
    | succ j ih =>
      obtain ⟨hA,hD,hAD,_,_,hm⟩:=ih
      have hst_succ:st (j+1)= stateStep_pH2 n K hK (st j):=
        Function.iterate_succ_apply' (stateStep_pH2 n K hK) j _
      rw [hst_succ,stateStep_eq_at_k_pH2 n K hK (st j) (k₁+ j) hD hAD hm]
      obtain ⟨_,_,hA',hD',hAD',hB'ge,hB'le,_,_⟩:=
        nextDigitData_step_pH2 n K hn hK (st j).A (st j).D (st j).B (k₁+ j) hA hD hAD (by omega)
      exact ⟨hA',hD',hAD',hB'ge,hB'le,by rw [Nat.add_assoc]⟩
  refine ⟨hinv,?_⟩
  let enc:ℕ→ Fin (K+1) × Fin (K+1) × Fin (K+1) × Fin K:=fun j =>
    have hj:=hinv j
    have hAK:(st j).A ≤ K:=calc
      (st j).A ≤ (st j).A*(st j).D:=Nat.le_mul_of_pos_right _ hj.2.1
      _= K:=hj.2.2.1
    have hDK:(st j).D ≤ K:=calc
      (st j).D ≤ (st j).A*(st j).D:=Nat.le_mul_of_pos_left _ hj.1
      _= K:=hj.2.2.1
    have hBK:(-(st j).B).toNat ≤ K:=by omega
    (⟨(st j).A,by omega⟩,⟨(-(st j).B).toNat,by omega⟩,⟨(st j).D,by omega⟩,(st j).m)
  obtain ⟨j₁,j₂,hne,henc⟩:=Finite.exists_ne_map_eq_of_infinite enc
  wlog hlt:j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm henc.symm (by omega)
  have hst_eq:st j₁= st j₂:=by
    have h1:=congrArg Prod.fst henc
    have h2:=congrArg (fun p=> p.2.1) henc
    have h3:=congrArg (fun p=> p.2.2.1) henc
    have h4:(st j₁).m=(st j₂).m:=congrArg (fun p=> p.2.2.2) henc
    have hAeq:(st j₁).A=(st j₂).A:=congrArg Fin.val h1
    have hBeq_nat:(-(st j₁).B).toNat=(-(st j₂).B).toNat:=congrArg Fin.val h2
    have hBeq:(st j₁).B=(st j₂).B:=by
      have hb1:=(hinv j₁).2.2.2.2.1
      have hb2:=(hinv j₂).2.2.2.2.1
      omega
    have hDeq:(st j₁).D=(st j₂).D:=congrArg Fin.val h3
    cases hs1:st j₁; cases hs2:st j₂
    simp only [hs1,hs2] at hAeq hBeq hDeq h4
    subst hAeq hBeq hDeq h4
    rfl
  let T:=j₂ - j₁
  have hTpos:0 < T:=by omega
  have hKT:K∣ T:=by
    have hm1:=(hinv j₁).2.2.2.2.2
    have hm2:=(hinv j₂).2.2.2.2.2
    rw [hst_eq] at hm1
    have hmod:(k₁+ j₁)% K=(k₁+ j₂)% K:=by rw [← hm1,hm2]
    have hK_int:(K:ℤ)∣((k₁+ j₂:ℕ):ℤ) - ((k₁+ j₁:ℕ):ℤ):=by
      rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]
      have:((k₁+ j₁:ℕ):ℤ)%(K:ℤ)=((k₁+ j₂:ℕ):ℤ)%(K:ℤ):=by
        exact_mod_cast hmod
      rw [← this,sub_self,Int.zero_emod]
    have hsub:((k₁+ j₂:ℕ):ℤ) - ((k₁+ j₁:ℕ):ℤ)=(T:ℤ):=by
      dsimp [T]; omega
    rw [hsub] at hK_int
    exact_mod_cast hK_int
  refine ⟨j₁,T,hTpos,hKT,?_⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero,show j₁+ T= j₂ by omega]
    exact hst_eq.symm
  | succ t ih =>
    have h1:j₁+(t+1)+ T=(j₁+ t+ T)+1:=by omega
    have h2:j₁+(t+1)=(j₁+ t)+1:=by omega
    rw [h1,h2]
    change (stateStep_pH2 n K hK)^[(j₁+ t+ T)+1] _=(stateStep_pH2 n K hK)^[(j₁+ t)+1] _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (stateStep_pH2 n K hK) ih
lemma tangent_transforms_proof:TangentTransforms:=by
  intro n hn a b c d hdet
  let M₀:Mat2:=⟨b,a,d,c⟩
  have hM₀_det:M₀.det≠0:=by
    have:M₀.det= -(a* d - b* c):=by dsimp [M₀,Mat2.det]; ring
    rw [this]; intro h; apply hdet; linarith
  have hx_eq:mobiusTransform a b c d (Real.tan (1 / (n:ℝ)))= M₀.act (tanT n 0):=by
    unfold mobiusTransform
    rw [tan_eq_inv_tanT_zero n hn]
    have ht0:tanT n 0≠0:=(tanT_pos n hn 0).ne'
    simp only [M₀,Mat2.act]
    field_simp
    ring
  rw [hx_eq]
  let K:=M₀.det.natAbs
  have hK:0 < K:=Int.natAbs_pos.mpr hM₀_det
  obtain ⟨k₀,pref,A₀,D₀,B₀,hk₀,hpref_tail,hA₀,hD₀,hAD₀,hB₀,hinit⟩:=
    initial_reduction_pH2 M₀ n hn hM₀_det
  let res0:=nextDigitData_pH2 n K A₀ D₀ B₀ k₀
  let q₀:=res0.1
  let tl₀:=res0.2.1
  let A₁:=res0.2.2.1
  let B₁:=res0.2.2.2.1
  let D₁:=res0.2.2.2.2
  obtain ⟨_,htl₀_pos,hA₁,hD₁,hAD₁,hB₁_ge,hB₁_le,hy₁_gt1,hstep0⟩:=
    nextDigitData_step_pH2 n K hn hK A₀ D₀ B₀ k₀ hA₀ hD₀ hAD₀ hk₀
  let k₁:=k₀+1
  let st:ℕ→ State K:=fun j =>
    (stateStep_pH2 n K hK)^[j] ⟨A₁,B₁,D₁,⟨k₁% K,Nat.mod_lt _ hK⟩⟩
  obtain ⟨hinv,J₀,T,hTpos,hKT,hper⟩:=
    orbit_eventually_periodic_pH2 n K hn hK k₁ (by omega) A₁ D₁ B₁ hA₁ hD₁ hAD₁ hB₁_ge hB₁_le
  let y:ℕ→ ℝ:=fun j =>
    (((st j).A:ℝ)* tanT n (k₁+ j)+((st j).B:ℝ)) / ((st j).D:ℝ)
  let qAt:ℕ→ ℤ:=fun j=>(nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).1
  let tlAt:ℕ→ List ℤ:=fun j=>(nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.1
  let lenAt:ℕ→ ℕ:=fun j=>1+(tlAt j).length
  have hstep_all:∀ j,
      (tlAt j).length%2=1 ∧
      (∀ d ∈ tlAt j,1 ≤ d) ∧
      1 < y (j+1) ∧
      y j=(Mat2.listProd (qAt j :: tlAt j)).act (y (j+1)):=by
    intro j
    obtain ⟨hA,hD,hAD,_,_,hm⟩:=hinv j
    obtain ⟨hodd,hpos,_,_,_,_,_,hy_next,hact⟩:=
      nextDigitData_step_pH2 n K hn hK (st j).A (st j).D (st j).B (k₁+ j) hA hD hAD (by omega)
    have hst_succ:st (j+1) =
        ⟨(nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1,
         (nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1,
         (nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2,
         ⟨(k₁+ j+1)% K,Nat.mod_lt _ hK⟩⟩:=by
      have h1:st (j+1)= stateStep_pH2 n K hK (st j):=
        Function.iterate_succ_apply' (stateStep_pH2 n K hK) j _
      rw [h1,stateStep_eq_at_k_pH2 n K hK (st j) (k₁+ j) hD hAD hm]
    have hy_eq:y (j+1) =
        (((nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1:ℝ) *
          tanT n (k₁+ j+1) +
         ((nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1:ℝ)) /
        ((nextDigitData_pH2 n K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2:ℝ):=by
      dsimp only [y]
      rw [hst_succ,show k₁+(j+1)= k₁+ j+1 by omega]
    rw [hy_eq]
    exact ⟨hodd,hpos,hy_next,hact⟩
  let pref0_len:ℕ:=pref.length+(1+ tl₀.length)
  have hstream_y0:∀ t,
      IntFractPair.stream (M₀.act (tanT n 0)) (pref0_len+ t)= IntFractPair.stream (y 0) t:=by
    intro t
    have hy0_gt1:1 < ((A₀:ℝ)* tanT n k₀+(B₀:ℝ)) / (D₀:ℝ):=by
      rw [hstep0]
      have hpos:∀ d ∈ (q₀ :: tl₀),1 ≤ d:=by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · have hD₀K:D₀ ≤ K:=calc
            D₀ ≤ A₀* D₀:=Nat.le_mul_of_pos_left _ hA₀
            _= K:=hAD₀
          have hc0:8* K+5 ≤ (2* k₀+1)* n:=by
            have h2k:8* K+5 ≤ 2* k₀+1:=by omega
            calc 8* K+5 ≤ 2* k₀+1:=h2k
              _ ≤ (2* k₀+1)* n:=Nat.le_mul_of_pos_right _ hn
          have hB_ge : -(2*(K:ℤ)) ≤ B₀:=(abs_le.mp hB₀).1
          have h2D:2*(D₀:ℤ) ≤ (A₀:ℤ)*(((2* k₀+1)* n:ℕ):ℤ)+ B₀:=by
            have hA1:(1:ℤ) ≤ (A₀:ℤ):=by exact_mod_cast hA₀
            have hc0':8*(K:ℤ)+5 ≤ (((2* k₀+1)* n:ℕ):ℤ):=by exact_mod_cast hc0
            have hD₀K':(D₀:ℤ) ≤ (K:ℤ):=by exact_mod_cast hD₀K
            nlinarith
          have hq_ge2:2 ≤ ((A₀:ℤ)*(((2* k₀+1)* n:ℕ):ℤ)+ B₀) / (D₀:ℤ):=
            Int.le_ediv_of_mul_le (by omega) (by linarith)
          dsimp only [q₀,res0,nextDigitData_pH2]
          split_ifs
          · dsimp only; omega
          · dsimp only; omega
        · exact htl₀_pos d hd'
      exact listProd_act_gt_one (q₀ :: tl₀) (List.cons_ne_nil _ _) hpos hy₁_gt1
    rw [hinit,show pref0_len+ t= pref.length+((q₀ :: tl₀).length+ t) by
      simp [pref0_len]; omega]
    rw [stream_listProd_shift pref hpref_tail hy0_gt1,hstep0]
    exact stream_listProd_shift (q₀ :: tl₀) htl₀_pos hy₁_gt1 t
  have hstream_yj:∀ j t,
      IntFractPair.stream (y 0) (blockSum lenAt j+ t)= IntFractPair.stream (y j) t:=by
    intro j
    induction j with
    | zero=> intro t; simp [blockSum]
    | succ j ih =>
      intro t
      rw [blockSum,Nat.add_assoc,ih]
      obtain ⟨_,hpos,hy_next,hact⟩:=hstep_all j
      rw [hact]
      have hlen_eq:lenAt j=(qAt j :: tlAt j).length:=by simp [lenAt]; omega
      rw [hlen_eq]
      exact stream_listProd_shift (qAt j :: tlAt j) hpos hy_next t
  have hst_per_mul:∀ b j,st (J₀+ b* T+ j)= st (J₀+ j):=by
    intro b
    induction b with
    | zero=> intro j; simp
    | succ b ih =>
      intro j
      have hper':st (J₀+(b* T+ j)+ T)= st (J₀+(b* T+ j)):=hper (b* T+ j)
      rw [show J₀+(b+1)* T+ j= J₀+(b* T+ j)+ T by ring,hper',
        show J₀+(b* T+ j)= J₀+ b* T+ j by omega,ih]
  have htl_per:∀ b j,tlAt (J₀+ b* T+ j)= tlAt (J₀+ j):=by
    intro b j
    dsimp only [tlAt]
    rw [hst_per_mul b j]
    have hj:=hinv (J₀+ j)
    have hmod:(k₁+(J₀+ b* T+ j))% K=(k₁+(J₀+ j))% K:=by
      obtain ⟨m,hm⟩:=hKT
      have h1:k₁+(J₀+ b* T+ j)=(k₁+(J₀+ j))+ K*(b* m):=by
        rw [hm]; ring
      rw [h1,Nat.add_mul_mod_self_left]
    have h2:=nextDigitData_mod_eq_pH2 n K hK (st (J₀+ j)).A (st (J₀+ j)).D (st (J₀+ j)).B
      (k₁+(J₀+ b* T+ j)) (k₁+(J₀+ j)) hj.2.1 hj.2.2.1 hmod
    exact congrArg Prod.fst h2
  have hlen_per:∀ b j,lenAt (J₀+ b* T+ j)= lenAt (J₀+ j):=by
    intro b j
    dsimp only [lenAt]
    rw [htl_per b j]
  let stepVal:ℕ→ ℕ:=fun s =>
    2* n*(T / (st (J₀+ s)).D)*(st (J₀+ s)).A
  have hD_dvd_T_all:∀ s,(st (J₀+ s)).D∣ T:=by
    intro s
    have hs:=hinv (J₀+ s)
    have hDK:(st (J₀+ s)).D∣ K:=⟨(st (J₀+ s)).A,by rw [mul_comm]; exact hs.2.2.1.symm⟩
    exact dvd_trans hDK hKT
  have hstepVal_pos:∀ s,0 < stepVal s:=by
    intro s
    have hs:=hinv (J₀+ s)
    have hTD_pos:0 < T / (st (J₀+ s)).D:=
      Nat.div_pos (Nat.le_of_dvd hTpos (hD_dvd_T_all s)) hs.2.1
    dsimp only [stepVal]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hn) hTD_pos) hs.1
  have hq_per:∀ b s,qAt (J₀+ b* T+ s)= qAt (J₀+ s)+(b:ℤ)*(stepVal s:ℤ):=by
    intro b s
    dsimp only [qAt,stepVal]
    rw [hst_per_mul b s]
    have hs:=hinv (J₀+ s)
    rw [show k₁+(J₀+ b* T+ s)=(k₁+(J₀+ s))+ b* T by omega]
    exact nextDigitData_q_shift_pH2 n K (st (J₀+ s)).A (st (J₀+ s)).D (st (J₀+ s)).B
      (k₁+(J₀+ s)) b T hs.2.1 (hD_dvd_T_all s)
  let L:ℕ→ ℕ:=fun s=> lenAt (J₀+ s)
  have hL_pos:∀ s,0 < L s:=fun s=> by dsimp [L,lenAt]; omega
  have hL_even:∀ s,L s%2=0:=fun s=> by
    dsimp [L,lenAt]
    have:=(hstep_all (J₀+ s)).1
    omega
  let p:ℕ:=blockSum L T
  have hp_pos:0 < p:=by
    dsimp [p]
    have:=blockSum_strictMono L hL_pos hTpos
    simpa [blockSum] using this
  have hblockSum_cycle:∀ b s,
      blockSum lenAt (J₀+ b* T+ s)= blockSum lenAt J₀+ b* p+ blockSum L s:=by
    intro b
    induction b with
    | zero =>
      intro s
      simp only [Nat.zero_mul,Nat.add_zero]
      induction s with
      | zero=> simp [blockSum]
      | succ s ih =>
        rw [← Nat.add_assoc,blockSum,blockSum,ih]
        dsimp [L]; omega
    | succ b ih =>
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero,blockSum]
        rw [show J₀+(b+1)* T= J₀+ b* T+ T by ring,ih T]
        dsimp [p]; ring
      | succ s ihs =>
        rw [← Nat.add_assoc,blockSum,ihs,hlen_per (b+1) s]
        rw [blockSum]
        dsimp [L]; omega
  classical
  let sOf:Fin p→ ℕ:=fun i =>
    (exists_unique_block L hL_pos T i.val i.isLt).choose
  have hsOf_spec:∀ i:Fin p,
      sOf i < T∧ blockSum L (sOf i) ≤ i.val∧ i.val < blockSum L (sOf i+1):=
    fun i=>(exists_unique_block L hL_pos T i.val i.isLt).choose_spec
  have hsOf_eq:∀ (i:Fin p) (s:ℕ),
      blockSum L s ≤ i.val→ i.val < blockSum L (s+1)→ sOf i= s:=by
    intro i s h1 h2
    exact block_index_unique L hL_pos (hsOf_spec i).2.1 (hsOf_spec i).2.2 h1 h2
  let base:Fin p→ ℤ:=fun i =>
    let s:=sOf i
    let r:=i.val - blockSum L s
    if r=0 then qAt (J₀+ s)
    else (tlAt (J₀+ s)).getD (r - 1) 0
  let step:Fin p→ ℕ:=fun i =>
    let s:=sOf i
    if i.val= blockSum L s then stepVal s else 0
  have hstep_pos_iff:∀ i:Fin p,0 < step i↔ i.val= blockSum L (sOf i):=by
    intro i
    dsimp only [step]
    split_ifs with h
    · exact ⟨fun _=> h,fun _=> hstepVal_pos (sOf i)⟩
    · exact ⟨fun h0=> by omega,fun h'=> absurd h' h⟩
  refine ⟨p,base,step,?_,?_,?_⟩
  ·
    refine ⟨hp_pos,pref0_len+ blockSum lenAt J₀,?_⟩
    intro b i
    set s:=sOf i with hs_def
    obtain ⟨hsT,hlo,hhi⟩:=hsOf_spec i
    rw [← hs_def] at hsT hlo hhi
    set r:=i.val - blockSum L s with hr_def
    have hhi':i.val < blockSum L s+ L s:=by simpa [blockSum] using hhi
    have hr_lt_L:r < L s:=by omega
    have hlen_cons:(qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)).length= L s:=by
      simp only [List.length_cons,L,lenAt]
      rw [htl_per b s]; omega
    have hr_lt:r < (qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)).length:=by
      rw [hlen_cons]; exact hr_lt_L
    have hidx:pref0_len+ blockSum lenAt J₀+ b* p+ i.val =
        pref0_len+(blockSum lenAt (J₀+ b* T+ s)+ r):=by
      rw [hblockSum_cycle b s]
      omega
    rw [hidx,hstream_y0,hstream_yj]
    obtain ⟨_,hpos,hy_next,hact⟩:=hstep_all (J₀+ b* T+ s)
    rw [hact,stream_listProd_digit (qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)) hpos hy_next r hr_lt]
    congr 1
    by_cases hr0:r=0
    · have hi_eq:i.val= blockSum L s:=by omega
      have hbase_i:base i= qAt (J₀+ s):=by
        dsimp only [base]; rw [← hs_def,← hr_def]; simp [hr0]
      have hstep_i:step i= stepVal s:=by
        dsimp only [step]; rw [← hs_def]; simp [hi_eq]
      rw [hbase_i,hstep_i]
      simp only [hr0,List.getElem_cons_zero]
      exact hq_per b s
    · have hi_ne:i.val≠ blockSum L s:=by omega
      obtain ⟨r',hr'⟩:∃ r',r= r'+1:=⟨r - 1,by omega⟩
      have hr'_lt:r' < (tlAt (J₀+ s)).length:=by
        dsimp only [L,lenAt] at hr_lt_L; omega
      have hbase_i:base i=(tlAt (J₀+ s)).getD r' 0:=by
        dsimp only [base]; rw [← hs_def,← hr_def]; simp [hr']
      have hstep_i:step i=0:=by
        dsimp only [step]; rw [← hs_def]; simp [hi_ne]
      rw [hbase_i,hstep_i]
      simp only [hr',List.getElem_cons_succ,Int.ofNat_zero,mul_zero,add_zero]
      have hget:(tlAt (J₀+ b* T+ s))[r']'(by rw [htl_per b s]; exact hr'_lt) =
          (tlAt (J₀+ s))[r']'hr'_lt:=by
        congr 1; exact htl_per b s
      rw [hget,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr'_lt]
      rfl
  ·
    refine ⟨⟨0,hp_pos⟩,?_⟩
    rw [hstep_pos_iff]
    have hs0:sOf ⟨0,hp_pos⟩=0:=hsOf_eq ⟨0,hp_pos⟩ 0 (by simp [blockSum]) (by
      simp only [blockSum,Nat.zero_add]; exact hL_pos 0)
    rw [hs0,blockSum]
  ·
    intro i len hlen_pos hstep_i hzeros hnext
    have hi_eq:i.val= blockSum L (sOf i):=(hstep_pos_iff i).mp hstep_i
    set s:=sOf i with hs_def
    have hsT:s < T:=(hsOf_spec i).1
    have hmid_zero:∀ t,1 ≤ t→ t < L s →
        step ⟨(i.val+ t)% p,Nat.mod_lt _ hp_pos⟩=0:=by
      intro t ht1 ht2
      have hlt_p:i.val+ t < p:=by
        have h1:blockSum L (s+1) ≤ blockSum L T:=blockSum_mono L (by omega)
        rw [blockSum] at h1
        dsimp [p]; omega
      have hmod:(i.val+ t)% p= i.val+ t:=Nat.mod_eq_of_lt hlt_p
      set j:Fin p:=⟨(i.val+ t)% p,Nat.mod_lt _ hp_pos⟩
      have hj_s:sOf j= s:=hsOf_eq j s (by dsimp [j]; rw [hmod]; omega)
        (by dsimp [j]; rw [hmod,blockSum]; omega)
      dsimp only [step]
      rw [hj_s]
      have hne:j.val≠ blockSum L s:=by dsimp [j]; rw [hmod]; omega
      simp [hne]
    have hend_pos:0 < step ⟨(i.val+ L s)% p,Nat.mod_lt _ hp_pos⟩:=by
      set j:Fin p:=⟨(i.val+ L s)% p,Nat.mod_lt _ hp_pos⟩
      rw [hstep_pos_iff]
      by_cases hs1:s+1 < T
      · have hlt_p:i.val+ L s < p:=by
          have:=blockSum_strictMono L hL_pos hs1
          dsimp [p]; rw [hi_eq,← blockSum]; exact this
        have hmod:j.val= blockSum L (s+1):=by
          dsimp [j]; rw [Nat.mod_eq_of_lt hlt_p,hi_eq,blockSum]
        have hj_s:sOf j= s+1:=hsOf_eq j (s+1) (by rw [hmod]) (by
          calc j.val= blockSum L (s+1):=hmod
            _ < blockSum L (s+1)+ L (s+1):=Nat.lt_add_of_pos_right (hL_pos (s+1))
            _= blockSum L (s+1+1):=rfl)
        rw [hj_s,hmod]
      · have hs_eq:s+1= T:=by omega
        have hsum_eq:i.val+ L s= p:=by
          dsimp [p]; rw [hi_eq,← blockSum]
          exact congrArg (blockSum L) hs_eq
        have hmod:j.val=0:=by dsimp [j]; rw [hsum_eq,Nat.mod_self]
        have hj_s:sOf j=0:=hsOf_eq j 0 (by rw [hmod,blockSum])
          (by rw [hmod,blockSum,blockSum,Nat.zero_add]; exact hL_pos 0)
        rw [hj_s,hmod,blockSum]
    have hlen_lt:len < L s:=by
      by_contra hge
      push Not at hge
      have hz:=hzeros ⟨(i.val+ L s)% p,Nat.mod_lt _ hp_pos⟩ ⟨L s,hL_pos s,hge,rfl⟩
      omega
    have hlen_ge:L s ≤ len+1:=by
      by_contra hlt
      push Not at hlt
      have hp':=hnext ⟨(i.val+ len+1)% p,Nat.mod_lt _ hp_pos⟩ rfl
      have hz:=hmid_zero (len+1) (by omega) hlt
      rw [← Nat.add_assoc] at hz
      omega
    have hlen_eq:len+1= L s:=by omega
    have heven:=hL_even s
    omega
end OMA.P_mo_118128_R1_H1
theorem OMA.Assembled_mo_118128.sol_H2:OMA.R_mo_118128_R1.H2:=
  OMA.P_mo_118128_R1_H1.tangent_transforms_proof
end PartH2

section PartH3
namespace Mirror59
structure Prime (p:Nat):Prop where
  gt:1 < p
  euclid:∀ x y,p∣ x* y→ p∣ x∨ p∣ y
variable {p:Nat}
def fact:Nat→ Nat
  | 0=>1
  | n+1=> fact n*(n+1)
def J:Nat→ Nat
  | 0=>1
  | n+1=> J n*(2*n+1)
theorem noOne (h:Prime p):¬p∣1:=by
  intro q
  have:=Nat.le_of_dvd (by omega) q
  have:=h.gt
  omega
theorem splitPower (h:Prime p) (k:Nat) {x y:Nat} (d:p^k∣ x*y) :
    ∃ i j:Nat,i+j=k∧ p^i∣ x∧ p^j∣ y:=by
  have hp:=h.gt
  induction k generalizing x y with
  | zero=> exact ⟨0,0,rfl,by simp only [Nat.pow_zero,Nat.one_dvd],by simp only [Nat.pow_zero,Nat.one_dvd]⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ p] at d
    rcases h.euclid x y (Nat.dvd_trans (Nat.dvd_mul_right p _) d) with f|g
    · obtain ⟨u,rfl⟩:=f
      rw [Nat.mul_assoc] at d
      obtain ⟨i,j,eq,a,b⟩:=ih (Nat.dvd_of_mul_dvd_mul_left (by omega) d)
      exact ⟨i+1,j,by omega,by rw [Nat.pow_succ,Nat.mul_comm _ p];exact Nat.mul_dvd_mul (Nat.dvd_refl _) a,b⟩
    · obtain ⟨u,rfl⟩:=g
      rw [Nat.mul_left_comm] at d
      obtain ⟨i,j,eq,a,b⟩:=ih (Nat.dvd_of_mul_dvd_mul_left (by omega) d)
      exact ⟨i,j+1,by omega,a,by rw [Nat.pow_succ,Nat.mul_comm _ p];exact Nat.mul_dvd_mul (Nat.dvd_refl _) b⟩
theorem removeUnit (h:Prime p) {k x y:Nat} (a:¬p∣ y) (d:p^k∣ x*y) :
    p^k∣ x:=by
  obtain ⟨i,j,e,b,c⟩:=splitPower h k d
  have z:j=0:=by
    cases j with
    | zero=> rfl
    | succ j =>
      rw [Nat.pow_succ] at c
      exact (a (Nat.dvd_trans (Nat.dvd_mul_left p _) c)).elim
  rw [← e,z,Nat.add_zero]
  exact b
theorem powUnit (h:Prime p) {y:Nat} (a:¬p∣ y) (k:Nat):¬p∣ y^k:=by
  induction k with
  | zero=> exact noOne h
  | succ k ih =>
    rw [Nat.pow_succ]
    intro b
    exact (h.euclid _ _ b).elim ih a
theorem stripFact (h:Prime p) (n:Nat) :
    ∃ u,fact n= p^(n/p)* fact (n/p)* u∧ ¬p∣ u:=by
  have hp:=h.gt
  induction n with
  | zero =>
    refine ⟨1,?_,noOne h⟩
    simp only [fact,Nat.zero_div,Nat.pow_zero,Nat.mul_one]
  | succ n ih =>
    obtain ⟨u,e,g⟩:=ih
    by_cases d:p∣ n+1
    · refine ⟨u,?_,g⟩
      have z:=Nat.mul_div_cancel' d
      rw [Nat.succ_div_of_dvd d] at z
      rw [fact,e,Nat.succ_div_of_dvd d,Nat.pow_succ,fact,← z]
      ac_rfl
    · refine ⟨u*(n+1),?_,fun b=>(h.euclid _ _ b).elim g d⟩
      rw [fact,e,Nat.succ_div,if_neg d,Nat.add_zero,Nat.mul_assoc]
      rfl
theorem powBound (h:Prime p) {k n:Nat} (d:p^k∣ p^n):k ≤ n:=
  (Nat.pow_le_pow_iff_right h.gt).mp
    (Nat.le_of_dvd (Nat.pow_pos (by have:=h.gt;omega)) d)
theorem factBound (h:Prime p) (hp:3 ≤ p) (n:Nat) (hn:0 < n)
    {k:Nat} (d:p^k∣ fact n):2*k+1 ≤ n:=by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    obtain ⟨u,f,g⟩:=stripFact h n
    rw [f] at d
    obtain ⟨i,j,e,a,b⟩:=splitPower h k (removeUnit h g d)
    have z:=powBound h a
    have le:3*(n/p) ≤ n:=
      Nat.le_trans (Nat.mul_le_mul_right (n/p) hp) (Nat.mul_div_le n p)
    by_cases q:n/p=0
    · rw [q,fact] at b
      have w:=powBound h (n:=0) (by simpa only [Nat.pow_zero,Nat.dvd_one,Nat.pow_eq_one] using b)
      omega
    · have w:=ih (n/p) (by omega) (by omega) b
      omega
theorem splitEven (n:Nat):fact (2*n)= J n*2^n* fact n:=by
  induction n with
  | zero=> rfl
  | succ n ih =>
    rw [Nat.mul_succ,fact,fact,ih,J,Nat.pow_succ,fact,
      show 2*n+1+1=2*(n+1) by omega]
    ac_rfl
theorem peel (n:Nat):fact (2*n+1)= J (n+1)*2^n* fact n:=by
  rw [fact,splitEven,J]
  ac_rfl
theorem twoCop (h:Prime p) (hp:p=2) (n:Nat):¬p∣ J n:=by
  induction n with
  | zero=> exact noOne h
  | succ n ih =>
    rw [J]
    intro d
    rcases h.euclid _ _ d with g|g
    · exact ih g
    · subst p;omega
theorem noLargeJ (h:Prime p) (n:Nat) (hn:0 < n) {k:Nat}
    (d:p^k∣ J n):k < n:=by
  have q:=h.gt
  by_cases hp:p=2
  · have b:k=0:=by
      cases k with
      | zero=> rfl
      | succ k =>
        rw [Nat.pow_succ] at d
        exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)).elim
    omega
  cases n with
  | zero=> omega
  | succ n =>
    have e:p^k∣ fact (2*n+1):=by
      rw [peel]
      exact Nat.dvd_trans d (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
    have:=factBound h (by omega) _ (by omega) e
    omega
def last (n:Nat):Nat→ Nat
  | 0=>1
  | k+1=> last n k*(2*n-(2*k+1))
theorem splitJ (n k:Nat) (hk:k ≤ n):J n= J (n-k)*last n k:=by
  induction k with
  | zero=> simp only [Nat.sub_zero,last,Nat.mul_one]
  | succ k ih =>
    rw [ih (by omega),last,show n-k=n-(k+1)+1 by omega,J,
        show 2*(n-(k+1))+1=2*n-(2*k+1) by omega]
    ac_rfl
theorem belowPow (h:Prime p) {a x j:Nat} (x0:0 < x)
    (x1:x < p^(a+1)) (d:p^j∣ x):j ≤ a:=by
  have hx:=Nat.lt_of_le_of_lt (Nat.le_of_dvd x0 d) x1
  have:=(Nat.pow_lt_pow_iff_right h.gt).mp hx
  omega
theorem mirror (h:Prime p) (hp:3 ≤ p) {a n k i:Nat} (hn:n=p^a)
    (hk:k ≤ n) (d:p^i∣ last n k):p^i∣ J k:=by
  induction k generalizing i with
  | zero=> exact d
  | succ k ih =>
    rw [last] at d
    rw [J]
    obtain ⟨u,v,e,f,g⟩:=splitPower h i d
    have va:v ≤ a:=by
      apply belowPow h (by omega) _ g
      rw [Nat.pow_succ,← hn]
      have:=Nat.mul_le_mul_left n hp
      omega
    have q:p^v∣2*n:=
      Nat.dvd_trans (Nat.pow_dvd_pow p va) (by rw [← hn];exact Nat.dvd_mul_left _ _)
    have y:p^v∣2*k+1:=by
      simpa only [Nat.sub_sub_self (by omega:2*k+1 ≤ 2*n)] using Nat.dvd_sub q g
    rw [← e,Nat.pow_add]
    exact Nat.mul_dvd_mul (ih (by omega) f) y
def seg (n:Nat):Nat→ Nat
  | 0=>1
  | k+1=> seg n k*(n+(k+1))
theorem splitSeg (n k:Nat):fact (n+k)= fact n*seg n k:=by
  induction k with
  | zero=> simp only [Nat.add_zero,seg,Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ,fact,ih,seg,Nat.mul_assoc,Nat.add_assoc]
theorem mirrorSeg (h:Prime p) (hp:3 ≤ p) {a n k i:Nat} (hn:n=p^a)
    (hk:k ≤ n) (d:p^i∣ seg n k):p^i∣ fact k:=by
  induction k generalizing i with
  | zero=> exact d
  | succ k ih =>
    rw [seg] at d
    rw [fact]
    obtain ⟨u,v,e,f,g⟩:=splitPower h i d
    have va:v ≤ a:=by
      apply belowPow h (by omega) _ g
      rw [Nat.pow_succ,← hn]
      have:=Nat.mul_le_mul_left n hp
      omega
    have q:p^v∣ n:=hn ▸ Nat.pow_dvd_pow p va
    have y:p^v∣ k+1:=by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub g q
    rw [← e,Nat.pow_add]
    exact Nat.mul_dvd_mul (ih (by omega) f) y
theorem transferFact (h:Prime p) (hp:3 ≤ p) {a n k:Nat} (hn:n=p^a)
    (d:p^k∣ J n):p^k∣ fact n:=by
  induction k with
  | zero=> simp only [Nat.pow_zero,Nat.one_dvd]
  | succ k ih =>
    have u:=ih (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega:k ≤ k+1)) d)
    have w:p^(k+1+k)∣ fact (n+n):=by
      rw [← Nat.two_mul,splitEven,Nat.pow_add]
      exact Nat.mul_dvd_mul (Nat.dvd_trans d (Nat.dvd_mul_right _ _)) u
    rw [splitSeg] at w
    obtain ⟨i,j,e,f,g⟩:=splitPower h _ w
    have l:=mirrorSeg h hp hn (Nat.le_refl n) g
    by_cases b:k+1 ≤ i
    · exact Nat.dvd_trans (Nat.pow_dvd_pow p b) f
    · exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega:k+1 ≤ j)) l
theorem primePowerBound (h:Prime p) {a n k:Nat} (hn:n=p^a)
    (d:p^k∣ J n):2*k+1 ≤ n:=by
  have gt:=h.gt
  have pos:0 < n:=by rw [hn];exact Nat.pow_pos (by omega)
  by_cases hp:p=2
  · cases k with
    | zero=> omega
    | succ k =>
      rw [Nat.pow_succ] at d
      exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)).elim
  exact factBound h (by omega) n pos (transferFact h (by omega) hn d)
def light (p n:Nat):Prop:=∀ k,0 < k→ k ≤ n→ ∀ i,p^i∣ last n k→ i < k
theorem primeLight (h:Prime p) {a n:Nat} (hn:n=p^a):light p n:=by
  intro k h0 hk i d
  have gt:=h.gt
  by_cases hp:p=2
  · have u:p^i∣ J n:=by
      rw [splitJ n k hk]
      exact Nat.dvd_trans d (Nat.dvd_mul_left _ _)
    cases i with
    | zero=> omega
    | succ i =>
      rw [Nat.pow_succ] at u
      exact (twoCop h hp n (Nat.dvd_trans (Nat.dvd_mul_left _ _) u)).elim
  exact noLargeJ h k h0 (mirror h (by omega) hn hk d)
def lower (n a q:Nat) (c:Nat→ Nat):Nat→ Nat
  | 0=>0
  | j+1=> lower n a q c j+ J j* q^(n-j)*(c j* a^j)
def scaled (n a q:Nat) (c:Nat→ Nat):=J n*a^n+ lower n a q c n
theorem powSelf {q:Nat} (d:p∣ q) {i j:Nat} (h:i ≤ j):p^i∣ q^j:=by
  obtain ⟨u,rfl⟩:=d
  rw [Nat.mul_pow]
  exact Nat.dvd_trans (Nat.pow_dvd_pow p h) (Nat.dvd_mul_right _ _)
theorem drop (h:Prime p) {n a q k:Nat} (c:Nat→ Nat) (l:light p n)
    (pq:p∣ q) (d:p^k∣ J n) (j:Nat) (hj:j ≤ n) :
    p^(k+1)∣ lower n a q c j:=by
  induction j with
  | zero=> exact Nat.dvd_zero _
  | succ j ih =>
    rw [lower]
    apply Nat.dvd_add (ih (by omega))
    rw [splitJ n (n-j) (by omega),Nat.sub_sub_self (by omega:j ≤ n)] at d
    obtain ⟨u,v,e,f,g⟩:=splitPower h k d
    have lt:=l (n-j) (by omega) (by omega) v g
    rw [show k+1=u+(v+1) by omega,Nat.pow_add]
    exact Nat.dvd_trans (Nat.mul_dvd_mul f (powSelf pq (by omega:v+1 ≤ n-j))) (Nat.dvd_mul_right _ _)
theorem dominance (h:Prime p) {n a q k:Nat} (c:Nat→ Nat) (l:light p n)
    (pq:p∣ q) (pa:¬p∣ a) :
    p^k∣ scaled n a q c↔ p^k∣ J n:=by
  constructor
  · intro d
    induction k with
    | zero=> simp only [Nat.pow_zero,Nat.one_dvd]
    | succ k ih =>
      have z:=ih (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega:k ≤ k+1)) d)
      have u:=drop h (a:=a) c l pq z n (Nat.le_refl _)
      apply removeUnit h (powUnit h pa n)
      unfold scaled at d
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub d u
  · intro d
    have u:=drop h (a:=a) c l pq d n (Nat.le_refl _)
    exact Nat.dvd_add (Nat.dvd_trans d (Nat.dvd_mul_right _ _))
      (Nat.dvd_trans (Nat.pow_dvd_pow p (by omega:k ≤ k+1)) u)
theorem forceDenominator (h:Prime p) {n a q m D:Nat} (c:Nat→ Nat)
    (hn:n=p^m) (pq:p∣ q) (pa:¬p∣ a) (d:q^n∣ D* scaled n a q c) :
    p^((n+1)/2)∣ D:=by
  obtain ⟨i,j,e,f,g⟩:=splitPower h n
    (Nat.dvd_trans (powSelf pq (Nat.le_refl _)) d)
  have z:=primePowerBound h hn ((dominance h c (primeLight h hn) pq pa).mp g)
  exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega:(n+1)/2 ≤ i)) f
def choose:Nat→ Nat→ Nat
  | _,0=>1
  | 0,_+1=>0
  | x+1,k+1=> choose x k+ choose x (k+1)
theorem cBound {x k:Nat} (h:x < k):choose x k=0:=by
  induction x generalizing k with
  | zero=> cases k with
    | zero=> omega
    | succ k=> rfl
  | succ x ih =>
    cases k with
    | zero=> omega
    | succ k =>
      rw [choose,ih (by omega),ih (by omega)]
theorem cSelf (x:Nat):choose x x=1:=by
  induction x with
  | zero=> rfl
  | succ x ih=> rw [choose,cBound (by omega:x < x+1),ih]
theorem cMult (x k:Nat) :
    (k+1)*choose x (k+1)+k*choose x k= x*choose x k:=by
  induction x generalizing k with
  | zero =>
    cases k <;> simp only [Nat.zero_add,choose,Nat.mul_zero,Nat.mul_one,Nat.add_zero]
  | succ x ih =>
    cases k with
    | zero =>
      have a:=ih 0
      simp only [Nat.zero_add,Nat.one_mul,choose,Nat.mul_one,Nat.add_zero] at a ⊢
      omega
    | succ k =>
      have a:=ih (k+1)
      have b:=ih k
      rw [choose,choose,Nat.mul_add,Nat.mul_add,Nat.mul_add]
      rw [Nat.succ_mul (k+1) (choose x (k+1)),Nat.succ_mul k (choose x k),
        Nat.succ_mul x (choose x k),Nat.succ_mul x (choose x (k+1))]
      omega
def b (n j:Nat):Nat:=choose (n+j) (2*j)
def coef (n j:Nat):Nat:=J j* b n j
theorem bRec (n j:Nat) :
    (2*j+1)*b (n+2) (j+1)=(2*n+3)*b (n+1) j+(2*j+1)*b n (j+1):=by
  unfold b
  let x:=n+1+j
  rw [show n+2+(j+1)=x+1+1 by omega,show n+(j+1)=x by omega,
      show n+1+j=x by rfl,show 2*(j+1)=2*j+1+1 by omega,choose,choose,choose]
  have c:=cMult x (2*j)
  have t:2*n+3+2*j= x+x+1:=by omega
  have e:=congrArg (fun z=> z* choose x (2*j)) t
  rw [Nat.add_mul (2*n+3),Nat.succ_mul (x+x),Nat.add_mul x x] at e
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.succ_mul (2*j) (choose x (2*j))]
  omega
theorem coefRec (n j:Nat) :
    coef (n+2) (j+1)=(2*n+3)*coef (n+1) j+ coef n (j+1):=by
  unfold coef
  rw [J,Nat.mul_assoc,bRec,Nat.mul_add]
  ac_rfl
def pref (n a q:Nat):Nat→ Nat
  | 0=>0
  | k+1=> pref n a q k+ coef n k* a^k* q^(n-k)
theorem coefHigh {n k:Nat} (h:n < k):coef n k=0:=by
  unfold coef b
  rw [cBound (by omega:n+k < 2*k),Nat.mul_zero]
theorem coefTop (n:Nat):coef n n= J n:=by
  unfold coef b
  rw [← Nat.two_mul,cSelf,Nat.mul_one]
theorem const (n:Nat):coef n 0=1:=by simp only [coef,J,b,Nat.add_zero,Nat.mul_zero,choose,
    Nat.mul_one]
theorem prefStop (n a q k:Nat) (h:n < k) :
    pref n a q k= pref n a q (n+1):=by
  induction k with
  | zero=> omega
  | succ k ih =>
    by_cases e:k= n
    · rw [e]
    · rw [pref,coefHigh (by omega),Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
      exact ih (by omega)
theorem termRec (n a q k:Nat) :
    coef (n+2) (k+1)* a^(k+1)* q^(n+2-(k+1)) =
    (2*n+3)*a*(coef (n+1) k* a^k* q^(n+1-k)) +
       q^2*(coef n (k+1)* a^(k+1)* q^(n-(k+1))):=by
  rw [coefRec,Nat.add_mul,Nat.add_mul,
      show n+2-(k+1)=n+1-k by omega,Nat.pow_succ a k]
  rw [show (2*n+3)*coef (n+1) k*(a^k*a)* q^(n+1-k) =
      (2*n+3)*a*(coef (n+1) k* a^k* q^(n+1-k)) by ac_rfl]
  apply congrArg (Nat.add _)
  · by_cases h:n < k+1
    · rw [coefHigh h]
      simp only [Nat.zero_mul,Nat.mul_zero]
    · rw [show n+1-k=2+(n-(k+1)) by omega,Nat.pow_add]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
theorem pSucc (n a q k:Nat) :
    pref n a q (k+1)= pref n a q k+ coef n k* a^k* q^(n-k):=by rw [pref]
theorem prefRec (n a q k:Nat) :
    pref (n+2) a q (k+1) =
      (2*n+3)*a*pref (n+1) a q k+ q^2* pref n a q (k+1):=by
  induction k with
  | zero =>
    simp only [pref,const,Nat.pow_zero,Nat.sub_zero,Nat.zero_add,Nat.mul_zero,Nat.one_mul]
    rw [Nat.pow_add,Nat.mul_comm]
  | succ k ih =>
    rw [pref,ih,termRec,pSucc (n+1) a q k,pSucc n a q (k+1),
      Nat.mul_add ( (2*n+3)*a),Nat.mul_add (q^2)]
    ac_rfl
theorem prefLower (n a q k:Nat):pref n a q k= lower n a q (b n) k:=by
  induction k with
  | zero=> rfl
  | succ k ih =>
    rw [pref,lower,ih,coef]
    ac_rfl
theorem prefAll (n a q:Nat):pref n a q (n+1)= scaled n a q (b n):=by
  rw [pSucc,coefTop,Nat.sub_self,Nat.pow_zero,Nat.mul_one,prefLower,scaled,Nat.add_comm]
def advance (a q n:Nat) (row:Nat × Nat):Nat × Nat:=
  ((2*n+1)*a*row.1+q*row.2,q*row.1)
def row (a q:Nat):Nat→ Nat × Nat
  | 0=>(1,1)
  | n+1=> advance a q n (row a q n)
theorem rowRec (a q n:Nat) :
    (row a q (n+2)).1=(2*n+3)*a*(row a q (n+1)).1+ q^2*(row a q n).1:=by
  change (2*(n+1)+1)*a*(row a q (n+1)).1+ q*(q*(row a q n).1)= _
  rw [show 2*(n+1)+1=2*n+3 by omega,Nat.pow_succ,Nat.pow_one,Nat.mul_assoc q q]
theorem rowFormula (a q n:Nat):(row a q n).1= pref n a q (n+1):=by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero=> simp only [row,pref,const,Nat.pow_zero,Nat.mul_one,Nat.sub_self,Nat.zero_add]
    | succ n =>
      cases n with
      | zero =>
        rw [pSucc,coefTop,pSucc,const]
        simp only [row,advance,Nat.mul_zero,Nat.zero_add,Nat.one_mul,Nat.mul_one,pref,Nat.pow_zero,
            Nat.sub_zero,Nat.pow_one,Nat.add_comm,Nat.add_zero,J,Nat.sub_self]
      | succ n =>
        rw [rowRec,ih (n+1) (by omega),ih n (by omega),prefRec n a q (n+2),
          prefStop n a q (n+2+1) (by omega)]
theorem forceRow (h:Prime p) {n a q m D:Nat}
    (hn:n=p^m) (pq:p∣ q) (pa:¬p∣ a) (d:q^n∣ D*(row a q n).1) :
    p^((n+1)/2)∣ D:=by
  rw [rowFormula,prefAll] at d
  exact forceDenominator h (b n) hn pq pa d
theorem factor (q:Nat) (hq:1 < q):∃ p,Prime p∧ p∣ q:=by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h:∃ d,d∣ q∧1 < d∧ d < q
    · obtain ⟨d,dq,h1,h2⟩:=h
      obtain ⟨p,pr,pd⟩:=ih d h2 h1
      exact ⟨p,pr,Nat.dvd_trans pd dq⟩
    · refine ⟨q,⟨hq,?_⟩,Nat.dvd_refl _⟩
      intro x y d
      by_cases a:q∣ x
      · exact .inl a
      · have qx:=Nat.gcd_dvd_left q x
        have pos:=Nat.gcd_pos_of_pos_left x (by omega:0 < q)
        have le:=Nat.le_of_dvd (by omega) qx
        have lt:Nat.gcd q x < q:=by
          by_cases b:Nat.gcd q x= q
          · exact (a (b ▸ Nat.gcd_dvd_right q x)).elim
          omega
        have one:Nat.gcd q x=1:=by
          by_cases b:1 < Nat.gcd q x
          · exact (h ⟨_,qx,b,lt⟩).elim
          omega
        have e:=Nat.dvd_gcd (Nat.dvd_mul_right q y) d
        rw [Nat.gcd_mul_right,one,Nat.one_mul] at e
        exact .inr e
theorem rigidity {a q B:Nat} (hq:0 < q) (cop:Nat.Coprime a q)
    (bd:∀ n:Nat,∃ D:Nat,0 < D∧ D ≤ B∧ q^n∣ D*(row a q n).1) :
    q=1:=by
  by_cases u:1 < q
  · obtain ⟨p,h,d⟩:=factor q u
    have t:¬p∣ a:=by
      intro v
      have c:=Nat.dvd_gcd v d
      rw [cop.gcd_eq_one] at c
      exact noOne h c
    obtain ⟨D,pos,le,z⟩:=bd (p^(2*B))
    have m:=Nat.le_of_dvd pos (forceRow h (m:=2*B) rfl d t z)
    have g:2*B < p^(2*B):=Nat.lt_pow_self h.gt
    have w:(p^(2*B)+1)/2 < p^((p^(2*B)+1)/2):=Nat.lt_pow_self h.gt
    omega
  omega
end Mirror59
namespace Mirror59
variable {p n k i L:Nat}
theorem preciseFact (h:Prime p) (k:Nat)
    {v:Nat} (d:p^v∣ fact k):(p-1)*v ≤ k:=by
  induction k using Nat.strongRecOn generalizing v with
  | ind k ih =>
    by_cases u0:k=0
    · rw [u0,fact] at d
      have:=powBound h (n:=0) (by simpa only [Nat.pow_zero,Nat.dvd_one,Nat.pow_eq_one] using d)
      rw [show v=0 by omega,Nat.mul_zero]
      omega
    obtain ⟨u,f,g⟩:=stripFact h k
    rw [f] at d
    obtain ⟨i,j,e,a,b⟩:=splitPower h v (removeUnit h g d)
    have z:=powBound h a
    have l:=Nat.mul_div_le k p
    have y:=Nat.mul_le_mul_right (k/p) h.gt
    have w:=ih (k/p) (by omega) b
    rw [← e,Nat.mul_add]
    have c:=Nat.mul_le_mul_left (p-1) z
    rw [Nat.sub_mul p 1 (k/p),Nat.one_mul] at c
    omega
def clears (a q n D:Nat):Prop:=
  q^n∣ D*(row a q n).1∧ q^n∣ D*(row a q n).2
theorem back {a q D m:Nat} (hq:0 < q)
    (d:clears a q (m+1) D):clears a q m (D*q):=by
  obtain ⟨f,g⟩:=d
  change q^(m+1)∣ D*((2*m+1)*a*(row a q m).1+q*(row a q m).2) at f
  change q^(m+1)∣ D*(q*(row a q m).1) at g
  rw [Nat.pow_succ,Nat.mul_comm _ q,Nat.mul_left_comm] at g
  have y:=Nat.dvd_of_mul_dvd_mul_left hq g
  have x:=Nat.dvd_trans (Nat.pow_dvd_pow q (by omega:m ≤ m+1)) f
  rw [Nat.mul_add,Nat.mul_left_comm D] at x
  have z:=Nat.dvd_sub x (Nat.dvd_trans y (Nat.dvd_mul_left _ ((2*m+1)*a)))
  rw [Nat.add_sub_cancel_left,← Nat.mul_assoc] at z
  refine ⟨?_,z⟩
  rw [Nat.mul_comm D q,Nat.mul_assoc]
  exact Nat.dvd_trans y (Nat.dvd_mul_left _ _)
theorem lowFact (h:Prime p) (sm:n < p^L) :
    ∃ v:Nat,p^v∣ fact n∧ n ≤ (p-1)*(v+L):=by
  have hp:=h.gt
  induction L generalizing n with
  | zero =>
    rw [Nat.pow_zero] at sm
    exact ⟨0,by simp only [Nat.pow_zero,Nat.one_dvd],by omega⟩
  | succ L ih =>
    have g:n/p < p^L:=by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rwa [Nat.pow_succ] at sm
    obtain ⟨v,vp,vb⟩:=ih g
    obtain ⟨u,z,_⟩:=stripFact h n
    refine ⟨n/p+v,?_,?_⟩
    · rw [z,Nat.pow_add]
      exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.dvd_refl _) vp) (Nat.dvd_mul_right _ _)
    · have t:=Nat.mod_add_div n p
      have e:=Nat.mod_lt n (by omega:0 < p)
      rw [show n/p+v+(L+1)=n/p+(v+L)+1 by omega,Nat.mul_succ,Nat.mul_add,
          Nat.sub_mul p 1 (n/p),Nat.one_mul]
      omega
theorem lowJ (h:Prime p) (hp:3 ≤ p) (sm:2*n < p^L) :
    ∃ i:Nat,p^i∣ J n∧ n ≤ (p-1)*(i+L):=by
  obtain ⟨v,vp,vb⟩:=lowFact h sm
  rw [splitEven] at vp
  obtain ⟨u,k,e,f,g⟩:=splitPower h _ vp
  have t:=preciseFact h _ g
  have clear:¬p∣2:=fun x=> by have:=Nat.le_of_dvd (by omega) x;omega
  have d:=removeUnit h (powUnit h clear n) f
  rw [← e,show u+k+L=u+L+k by omega,Nat.mul_add] at vb
  exact ⟨u,d,by omega⟩
theorem lowTerm (h:Prime p) (hp:3 ≤ p) {q j:Nat}
    (sm:2*n < p^L) (pq:p∣ q) (kn:k ≤ n) (jk:j ≤ k) :
    p^(n/(p-1)-L)∣ J j* q^(n-j):=by
  obtain ⟨r,dx,ex⟩:=lowJ (n:=j) h hp (L:=L) (by omega)
  have z:n/(p-1) - L ≤ r+(n-j):=by
    have t:=Nat.mul_div_le n (p-1)
    have u:=Nat.mul_le_mul_right (n-j) (by omega:1 ≤ p-1)
    rw [Nat.one_mul] at u
    have b:(p-1)*(n/(p-1)) ≤ (p-1)*(r+L+(n-j)):=by
      rw [Nat.mul_add (p-1) (r+L)]
      omega
    have:=Nat.le_of_mul_le_mul_left b (by omega)
    omega
  apply Nat.dvd_trans (Nat.pow_dvd_pow p z)
  rw [Nat.pow_add]
  exact Nat.mul_dvd_mul dx (powSelf pq (Nat.le_refl _))
theorem lowPref (h:Prime p) (hp:3 ≤ p) {a q:Nat}
    (sm:2*n < p^L) (pq:p∣ q) (kn:k ≤ n+1) :
    p^(n/(p-1)-L)∣ pref n a q k:=by
  induction k with
  | zero=> exact Nat.dvd_zero _
  | succ k ih =>
    rw [pref]
    apply Nat.dvd_add (ih (by omega))
    rw [coef,show J k*b n k*a^k*q^(n-k)= J k*q^(n-k)*(b n k*a^k) by ac_rfl]
    exact Nat.dvd_trans (lowTerm h hp sm pq (k:=n) (Nat.le_refl _) (by omega)) (Nat.dvd_mul_right _ _)
theorem prevRate (hp:3 ≤ p) (n:Nat) :
    (n+1)/(p-1) ≤ n/(p-1)+1:=by
  have a:n+1 ≤ n+(p-1):=by omega
  have y:=Nat.div_le_div_right (c:=p-1) a
  rwa [Nat.add_div_right n (by omega:0 < p-1)] at y
theorem sharpUpper (h:Prime p) (hp:3 ≤ p) {a q:Nat}
    (sm:2*n < p^L) (pq:p∣ q) :
    p^(n/(p-1)-L)∣(row a q n).1∧ p^(n/(p-1)-L)∣(row a q n).2:=by
  constructor
  · rw [rowFormula]
    exact lowPref h hp sm pq (Nat.le_refl _)
  · cases n with
    | zero=> simp only [Nat.zero_div,Nat.zero_le,Nat.sub_eq_zero_of_le,Nat.pow_zero,Nat.one_dvd]
    | succ n =>
      change p^((n+1)/(p-1)-L)∣ q*(row a q n).1
      rw [rowFormula]
      have z:=lowPref (a:=a) h hp (n:=n) (L:=L) (by omega) pq (Nat.le_refl _)
      have y:=prevRate hp n
      apply Nat.dvd_trans (Nat.pow_dvd_pow p (by omega :
        (n+1)/(p-1)-L ≤ n/(p-1)-L+1))
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_dvd_mul pq z
end Mirror59
namespace Mirror59.Row
variable {p n k i L:Nat} (x y:Nat)
def coef (x y n k:Nat):=Mirror59.coef n k*(if n%2=k%2 then x else y)
theorem coefHigh {n k:Nat} (h:n < k):coef x y n k=0:=by
  rw [coef,Mirror59.coefHigh h,Nat.zero_mul]
theorem coefTop (n:Nat):coef x y n n= J n*x:=by
  simp only [coef,Mirror59.coefTop,↓reduceIte]
theorem const (n:Nat):coef x y n 0= if n%2=0 then x else y:=by
  simp only [coef,Mirror59.const,Nat.zero_mod,Nat.one_mul]
theorem coefRec (n k:Nat) :
    coef x y (n+2) (k+1)=(2*n+3)*coef x y (n+1) k+ coef x y n (k+1):=by
  unfold coef
  rw [Mirror59.coefRec,
    show (n+2)%2= n%2 by omega,
    show (if (n+1)%2=k%2 then x else y)=(if n%2=(k+1)%2 then x else y) by
      simp only [show (n+1)%2=k%2↔ n%2=(k+1)%2 by omega],
    Nat.add_mul,Nat.mul_assoc]
def pref (x y n a q:Nat):Nat→ Nat
  | 0=>0
  | k+1=> pref x y n a q k+ coef x y n k* a^k* q^(n-k)
theorem prefStop (n a q k:Nat) (h:n < k) :
    pref x y n a q k= pref x y n a q (n+1):=by
  induction k with
  | zero=> omega
  | succ k ih =>
    by_cases e:k= n
    · rw [e]
    · rw [pref,coefHigh x y (by omega),Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
      exact ih (by omega)
theorem termRec (n a q k:Nat) :
    coef x y (n+2) (k+1)* a^(k+1)* q^(n+2-(k+1)) =
    (2*n+3)*a*(coef x y (n+1) k* a^k* q^(n+1-k)) +
       q^2*(coef x y n (k+1)* a^(k+1)* q^(n-(k+1))):=by
  rw [coefRec,Nat.add_mul,Nat.add_mul,
      show n+2-(k+1)=n+1-k by omega,Nat.pow_succ a k]
  rw [show (2*n+3)*coef x y (n+1) k*(a^k*a)* q^(n+1-k) =
      (2*n+3)*a*(coef x y (n+1) k* a^k* q^(n+1-k)) by ac_rfl]
  apply congrArg (Nat.add _)
  · by_cases h:n < k+1
    · rw [coefHigh x y h]
      simp only [Nat.zero_mul,Nat.mul_zero]
    · rw [show n+1-k=2+(n-(k+1)) by omega,Nat.pow_add]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
theorem pSucc (n a q k:Nat) :
    pref x y n a q (k+1)= pref x y n a q k+ coef x y n k* a^k* q^(n-k):=by rw [pref]
theorem prefRec (n a q k:Nat) :
    pref x y (n+2) a q (k+1) =
      (2*n+3)*a*pref x y (n+1) a q k+ q^2* pref x y n a q (k+1):=by
  induction k with
  | zero =>
    simp only [pref,const,Nat.pow_zero,Nat.sub_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one]
    rw [Nat.pow_add,show (n+2)%2=n%2 by omega]
    ac_rfl
  | succ k ih =>
    rw [pref,ih,termRec,pSucc x y (n+1) a q k,pSucc x y n a q (k+1),
      Nat.mul_add ( (2*n+3)*a),Nat.mul_add (q^2)]
    ac_rfl
def row (x y a q:Nat):Nat→ Nat × Nat
  | 0=>(x,y)
  | n+1=> advance a q n (row x y a q n)
theorem rowRec (a q n:Nat) :
    (row x y a q (n+2)).1=(2*n+3)*a*(row x y a q (n+1)).1+ q^2*(row x y a q n).1:=by
  change (2*(n+1)+1)*a*(row x y a q (n+1)).1+ q*(q*(row x y a q n).1)= _
  rw [show 2*(n+1)+1=2*n+3 by omega,Nat.pow_succ,Nat.pow_one,Nat.mul_assoc q q]
theorem rowFormula (a q n:Nat):(row x y a q n).1= pref x y n a q (n+1):=by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero=> simp only [row,pref,const,Nat.zero_mod,↓reduceIte,Nat.pow_zero,Nat.mul_one,
        Nat.sub_self,Nat.zero_add]
    | succ n =>
      cases n with
      | zero =>
        rw [pSucc,coefTop,pSucc,const]
        simp only [row,advance,Nat.mul_comm,Nat.zero_mul,Nat.zero_add,Nat.mul_one,pref,Nat.mod_succ,
            Nat.succ_ne_self,↓reduceIte,Nat.pow_zero,Nat.sub_zero,Nat.pow_one,Nat.add_comm,
            Nat.add_zero,J,Nat.sub_self]
      | succ n =>
        rw [rowRec,ih (n+1) (by omega),ih n (by omega),prefRec x y n a q (n+2),
          prefStop x y n a q (n+2+1) (by omega)]
theorem lowPref (h:Prime p) (hp:3 ≤ p) {a q:Nat}
    (sm:2*n < p^L) (pq:p∣ q) (kn:k ≤ n+1) :
    p^(n/(p-1)-L)∣ pref x y n a q k:=by
  induction k with
  | zero=> exact Nat.dvd_zero _
  | succ k ih =>
    rw [pref]
    apply Nat.dvd_add (ih (by omega))
    rw [coef,Mirror59.coef,show J k*b n k*(if n%2=k%2 then x else y)*a^k*q^(n-k)= J k*q^(n-k)*(b n k*(if n%2=k%2 then x else y)*a^k) by ac_rfl]
    exact Nat.dvd_trans (lowTerm h hp sm pq (k:=n) (Nat.le_refl _) (by omega)) (Nat.dvd_mul_right _ _)
theorem sharpUpper (h:Prime p) (hp:3 ≤ p) {a q:Nat}
    (sm:2*n < p^L) (pq:p∣ q) :
    p^(n/(p-1)-L)∣(row x y a q n).1∧ p^(n/(p-1)-L)∣(row x y a q n).2:=by
  constructor
  · rw [rowFormula]
    exact lowPref x y h hp sm pq (Nat.le_refl _)
  · cases n with
    | zero=> simp only [Nat.zero_div,Nat.zero_le,Nat.sub_eq_zero_of_le,Nat.pow_zero,Nat.one_dvd]
    | succ n =>
      change p^((n+1)/(p-1)-L)∣ q*(row x y a q n).1
      rw [rowFormula]
      have z:=lowPref x y (a:=a) h hp (n:=n) (L:=L) (by omega) pq (Nat.le_refl _)
      have y:=prevRate hp n
      apply Nat.dvd_trans (Nat.pow_dvd_pow p (by omega :
        (n+1)/(p-1)-L ≤ n/(p-1)-L+1))
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_dvd_mul pq z
end Mirror59.Row
namespace Mirror59.Sample
def mults (m:Nat):Nat→ Nat
  | 0=>1
  | j+1=> mults m j* fact (m*(j+1))
def count (L m:Nat):=4*L+6*m+3
def cols (L:Nat):=4*(L+1)
theorem fpos (n:Nat):0 < fact n:=by
  induction n with
  | zero=> exact Nat.zero_lt_one
  | succ n ih=> rw [fact]; exact Nat.mul_pos ih (by omega)
theorem mpos (m n:Nat):0 < mults m n:=by
  induction n with
  | zero=> exact Nat.zero_lt_one
  | succ n ih=> rw [mults]; exact Nat.mul_pos ih (fpos _)
theorem fweak {n k:Nat} (h:n ≤ k):fact n ≤ fact k:=by
  induction k with
  | zero =>
    rw [show n=0 by omega] <;> exact Nat.le_refl _
  | succ k ih =>
    by_cases g:n=k+1
    · rw [g] <;> exact Nat.le_refl _
    rw [fact]
    exact Nat.le_trans (ih (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
theorem fpower (n t:Nat):n^t ≤ fact (n+t):=by
  induction t with
  | zero=> rw [Nat.pow_zero]; exact fpos _
  | succ t ih =>
    rw [Nat.pow_succ,Nat.add_succ,fact]
    exact Nat.mul_le_mul ih (by omega)
theorem fmajo (n:Nat):fact n ≤ 2^(n*n):=by
  induction n with
  | zero=> simp only [fact,Nat.mul_zero,Nat.pow_zero,Std.le_refl]
  | succ n ih =>
    have a:n+1 ≤ 2^n:=Nat.lt_two_pow_self
    rw [fact]
    apply Nat.le_trans (Nat.mul_le_mul ih a)
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by omega:0 < 2)
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
theorem mlarge {m:Nat} (hm:0 < m) (K t:Nat) :
    (K^(m*K))^t ≤ mults m (2*K+t):=by
  induction t with
  | zero=> rw [Nat.pow_zero];exact mpos _ _
  | succ t ih =>
    rw [Nat.pow_succ,Nat.add_succ,mults]
    apply Nat.mul_le_mul ih
    have g:K ≤ m*K:=Nat.le_mul_of_pos_left _ hm
    apply Nat.le_trans (Nat.pow_le_pow_left g (m*K))
    apply Nat.le_trans (fpower _ _)
    apply fweak
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_left_comm m 2]
    omega
theorem grid {m K:Nat} (hm:0 < m) (hk:0 < K) :
    4*m ≤ 4*m*K∧4*K ≤ 4*m*K∧0 < 4*m*K:=by
  have g:=Nat.le_mul_of_pos_right m hk
  have t:=Nat.le_mul_of_pos_left K hm
  rw [Nat.mul_assoc]
  omega
theorem entry {m K L A n j:Nat} (hm:0 < m) (hk:0 < K)
    (gridEq:L=4*m*K) (ha:0 < A)
    (hn:n ≤ count L m) (hj:j ≤ 4*K) :
    2^n* A^(n+j+1) ≤ (2*A)^(10*L):=by
  have:=grid hm hk
  unfold count at hn
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right ha (by omega))
theorem detUpper {L A:Nat} (hL:0 < L) (ha:0 < A) :
    fact (cols L)*((2*A)^(10*L))^(cols L) ≤ (2*A)^(144*(L*L)):=by
  have u:cols L ≤ 8*L:=by unfold cols;omega
  have g:2 ≤ 2*A:=by omega
  have f:=Nat.le_trans (fmajo (cols L)) (Nat.pow_le_pow_left g _)
  apply Nat.le_trans (Nat.mul_le_mul_right _ f)
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by omega)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul u u) (Nat.mul_le_mul_left (10*L) u))
  rw [show 8*L*(8*L)=64*(L*L) by
        rw [Nat.mul_mul_mul_comm],
      show 10*L*(8*L)=80*(L*L) by
        rw [Nat.mul_mul_mul_comm]]
  omega
theorem closeExponent {m K:Nat} (hm:0 < m) (hk:0 < K) :
    144*(4*m*K*(4*m*K)) < 2000*m*(m*K)*(2*K):=by
  have p:=Nat.mul_pos (Nat.mul_pos hm hm) (Nat.mul_pos hk hk)
  have q:144*(4*m*K*(4*m*K))=2304*(m*m*(K*K)):=by
    change _=(144*(4*4))*(m*m*(K*K))
    ac_rfl
  have u:2000*m*(m*K)*(2*K)=4000*(m*m*(K*K)):=by
    change _=(2000*2)*(m*m*(K*K))
    ac_rfl
  rw [q,u]
  omega
theorem finiteHeight {A m K:Nat} (ha:0 < A) (hm:0 < m)
    (kEq:K=(2*A)^(2000*m)) :
    let L:=4*m*K
    let D:=cols L
    let X:=(2*A)^(10*L)
    (∀ n j,n ≤ count L m→ j ≤ 4*K→2^n*A^(n+j+1) ≤ X) ∧
    fact D*X^D < mults m (4*K):=by
  have hk:0 < K:=by rw [kEq];exact Nat.pow_pos (by omega)
  dsimp only
  refine ⟨fun _ _ hn hj=> entry hm hk rfl ha hn hj,?_⟩
  have g:=grid hm hk
  apply Nat.lt_of_le_of_lt (detUpper g.2.2 ha)
  rw [show 4*K=2*K+2*K by omega]
  apply Nat.lt_of_lt_of_le _ (mlarge hm K (2*K))
  have y:(K^(m*K))^(2*K)=(2*A)^(2000*m*(m*K)*(2*K)):=by
    rw [Nat.pow_mul (2*A),Nat.pow_mul (2*A),← kEq]
  rw [y]
  exact (Nat.pow_lt_pow_iff_right (by omega:1 < 2*A)).mpr (closeExponent hm hk)
end Mirror59.Sample
namespace Mirror59.Symbol
variable {ι:Type} {r s d:Nat}
abbrev Seq:=Nat→ Int
abbrev Data (ι:Type):=Nat→ ι→ Int
inductive Lin (ι:Type) where
  | proj (i:ι)
  | plus (u v:Lin ι)
  | scale (c:Int) (u:Lin ι)
def Lin.val:Lin ι→(ι→ Int)→ Int
  | .proj i,x=> x i
  | .plus u v,x=> u.val x+ v.val x
  | .scale c u,x=> c*u.val x
def Lin.subst:Lin ι→(ι→ Lin ι)→ Lin ι
  | .proj i,t=> t i
  | .plus u v,t=> .plus (u.subst t) (v.subst t)
  | .scale c u,t=> .scale c (u.subst t)
theorem Lin.val_subst (u:Lin ι) (t:ι→ Lin ι) (x:ι→ Int) :
    (u.subst t).val x= u.val (fun i=>(t i).val x):=by
  induction u with
  | proj i=> rfl
  | plus u v a b=> simp only [subst,val,a,b]
  | scale c u a=> simp only [subst,val,a]
inductive Poly (ι:Type):Nat→ Type where
  | base (u:Lin ι):Poly ι 0
  | step {k:Nat} (p:Poly ι k) (u:Lin ι):Poly ι (k+1)
def Poly.val:{k:Nat}→ Poly ι k→ Nat→(ι→ Int)→ Int
  | _,.base u,_,x=> u.val x
  | _,.step p u,n,x=>(n:Int)* p.val n x+ u.val x
def Poly.top:{k:Nat}→ Poly ι k→ Lin ι
  | _,.base u=> u
  | _,.step p _=> p.top
inductive Low (X:Data ι) (r:Nat):Seq→ Prop where
  | zero:Low X r (fun _=>0)
  | gen (i:ι) {k:Nat} (hk:k < r) :
      Low X r (fun n=>(choose n k:Int)*X n i)
  | plus {f g:Seq}:Low X r f→ Low X r g→ Low X r (fun n=> f n+ g n)
  | scale (c:Int) {f:Seq}:Low X r f→ Low X r (fun n=> c*f n)
variable {X:Data ι} {f g:Seq}
theorem Low.change (a:Low X r f) (e:∀ n,f n= g n):Low X r g:=
  (funext e) ▸ a
theorem Low.raise (a:Low X r f) (h:r ≤ s):Low X s f:=by
  induction a with
  | zero=> exact .zero
  | gen i hk=> exact .gen i (by omega)
  | plus _ _ l m=> exact .plus l m
  | scale c _ l=> exact .scale c l
theorem Low.form (u:Lin ι) (h:r < s) :
    Low X s (fun n=>(choose n r:Int)*u.val (X n)):=by
  induction u with
  | proj i=> exact .gen i h
  | plus u v a b =>
    apply (Low.plus a b).change
    intro n
    rw [Lin.val,Int.mul_add]
  | scale c u a =>
    apply (Low.scale c a).change
    intro n
    rw [Lin.val,Int.mul_left_comm]
theorem chooseMul (n k:Nat) :
    (k+1:Int)* (choose n (k+1):Int)+ k*(choose n k:Int) =
      n*(choose n k:Int):=by
  have e:=congrArg (fun i:Nat=>(i:Int)) (cMult n k)
  simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] using e
theorem Low.time (a:Low X r f) (j:Nat) :
    Low X (r+1) (fun n=>((n+j:Nat):Int)*f n):=by
  induction a with
  | zero =>
    apply Low.zero.change
    intro n
    exact (Int.mul_zero _).symm
  | @gen i k hk =>
    have h₁:k+1 < r+1:=by omega
    have h₂:k < r+1:=by omega
    apply (Low.plus (Low.scale ((k:Int)+1) (Low.gen i h₁))
      (Low.scale ((k:Int)+j) (Low.gen i h₂))).change
    intro n
    have e:=congrArg (fun z:Int=> z* X n i) (chooseMul n k)
    rw [Int.natCast_add]
    grind only
  | plus _ _ l m =>
    apply (Low.plus l m).change
    intro n
    rw [Int.mul_add]
  | scale c _ l =>
    apply (Low.scale c l).change
    intro n
    rw [Int.mul_left_comm]
def mark (X:Data ι) (r:Nat) (u:Lin ι) (n:Nat):Int:=
  (fact r:Int)*((choose n r:Int)*u.val (X n))
def Lead (X:Data ι) (r:Nat) (f:Seq) (u:Lin ι):Prop:=
  Low X r (fun n=> f n - mark X r u n)
variable {u v:Lin ι}
theorem Lead.weaken (a:Lead X r f u):Low X (r+1) f:=by
  have b:Low X (r+1) (mark X r u):=
    .scale (fact r) (.form u (by omega))
  unfold Lead at a
  apply (Low.plus (a.raise (by omega:r ≤ r+1)) b).change
  intro n
  omega
theorem Lead.plus (a:Lead X r f u) (b:Lead X r g v) :
    Lead X r (fun n=> f n+ g n) (.plus u v):=by
  unfold Lead at *
  apply (Low.plus a b).change
  intro n
  simp only [mark,Lin.val,Int.mul_add]
  omega
theorem Lead.scale (a:Lead X r f u) (c:Int) :
    Lead X r (fun n=> c*f n) (.scale c u):=by
  unfold Lead at *
  apply (Low.scale c a).change
  intro n
  simp only [mark,Lin.val]
  grind only
theorem Lead.addLow (a:Lead X r f u) (b:Low X r g) :
    Lead X r (fun n=> f n+ g n) u:=by
  unfold Lead at *
  apply (Low.plus a b).change
  intro n
  grind only
theorem triangular (r j n:Nat) :
    ((n+j:Nat):Int)*(fact r:Int)*(choose n r:Int) =
      (fact (r+1):Int)*(choose n (r+1):Int) +
      ((r:Int)+j)*(fact r:Int)*(choose n r:Int):=by
  have e:=congrArg (fun z:Int=> z*(fact r:Int)) (chooseMul n r)
  rw [fact,Int.natCast_add,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  grind only
theorem Lead.time (a:Lead X r f u) (j:Nat) :
    Lead X (r+1) (fun n=>((n+j:Nat):Int)*f n) u:=by
  unfold Lead at *
  have b:Low X (r+1) (mark X r u):=
    .scale (fact r) (.form u (by omega))
  apply (Low.plus (a.time j) (Low.scale ((r:Int)+j) b)).change
  intro n
  have e:=congrArg (fun z:Int=> z*u.val (X n)) (triangular r j n)
  simp only [mark]
  grind only
theorem formLead (Y:Data ι) (V:ι→ Lin ι)
    (a:∀ i,Lead X r (fun n=> Y n i) (V i))
    (p:Lin ι):Lead X r (fun n=> p.val (Y n)) (p.subst V):=by
  induction p with
  | proj i=> exact a i
  | plus u v l m=> exact l.plus m
  | scale c u l=> exact l.scale c
theorem polyLead (Y:Data ι) (V:ι→ Lin ι)
    (a:∀ i,Lead X r (fun n=> Y n i) (V i))
    (p:Poly ι d) (j:Nat) :
    Lead X (r+d) (fun n=> p.val (n+j) (Y n)) (p.top.subst V):=by
  induction p with
  | base u=> exact formLead Y V a u
  | @step k p u ih =>
    have z:=(formLead Y V a u).weaken
    exact (ih.time j).addLow (z.raise (by omega))
def topPower (T:ι→ Poly ι d):Nat→ ι→ Lin ι
  | 0,i=> .proj i
  | j+1,i=>(T i).top.subst (topPower T j)
theorem shifted (T:ι→ Poly ι d)
    (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (j:Nat) (i:ι) :
    Lead X (d*j) (fun n=> X (n+j) i) (topPower T j i):=by
  induction j generalizing i with
  | zero =>
    unfold Lead
    apply Low.zero.change
    intro n
    simp only [Nat.add_zero,mark,Nat.mul_zero,fact,Int.cast_ofNat_Int,choose,topPower,Lin.val,
        Int.one_mul,Int.sub_self]
  | succ j ih =>
    have z:=polyLead (X:=X) (r:=d*j) (fun n=> X (n+j)) (topPower T j) ih (T i) j
    rw [Nat.mul_succ,topPower,show (fun n=> X (n+(j+1)) i) =
        (fun n=>(T i).val (n+j) (X (n+j))) from funext fun n=> h (n+j) i]
    exact z
inductive Other (X:Data ι) (r:Nat) (i:ι):Seq→ Prop where
  | low {f:Seq}:Low X r f→ Other X r i f
  | same (k:ι) (hk:k≠ i):Other X r i (fun n=>(choose n r:Int)*X n k)
  | plus {f g:Seq}:Other X r i f→ Other X r i g→ Other X r i (fun n=> f n+ g n)
  | scale (c:Int) {f:Seq}:Other X r i f→ Other X r i (fun n=> c*f n)
variable {i:ι}
theorem Other.change (a:Other X r i f) (e:∀ n,f n= g n):Other X r i g:=
  (funext e) ▸ a
variable [DecidableEq ι]
def unit (i k:ι):Int:=if k=i then 1 else 0
theorem otherTerms (u:Lin ι) (i:ι) :
    Other X r i (fun n=>(choose n r:Int)*(u.val (X n) - u.val (unit i)*X n i)):=by
  induction u with
  | proj k =>
    by_cases z:k=i
    · apply (Other.low Low.zero).change
      intro n
      simp only [Lin.val,z,unit,↓reduceIte,Int.one_mul,Int.sub_self,Int.mul_zero]
    · apply (Other.same k z).change
      intro n
      simp only [Lin.val,unit,z,↓reduceIte,Int.zero_mul,Int.sub_zero]
  | plus u v l m =>
    apply (Other.plus l m).change
    intro n
    simp only [Lin.val]
    grind only
  | scale c u l =>
    apply (Other.scale c l).change
    intro n
    simp only [Lin.val]
    grind only
theorem replacement (T:ι→ Poly ι d)
    (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (j:Nat) (i:ι) :
    Other X (d*j) i (fun n=> X (n+j) i -
      ((fact (d*j):Int)*(topPower T j i).val (unit i)) *
      ((choose n (d*j):Int)*X n i)):=by
  have z:=shifted T h j i
  have y:=otherTerms (X:=X) (r:=d*j) (topPower T j i) i
  apply (Other.plus (Other.low z) (Other.scale (fact (d*j)) y)).change
  intro n
  simp only [mark]
  grind only
end Mirror59.Symbol
namespace Mirror59.Symbol
open Mirror59.Sample
abbrev Family (ι:Type):=Nat→ ι→ Seq
abbrev Form (ι:Type):=Family ι→ Int
variable {ι:Type} [DecidableEq ι]
def raw (X:Data ι):Family ι:=
  fun k i n=>(choose n k:Int)* X n i
def put (C:Family ι) (k:Nat) (i:ι) (f:Seq):Family ι:=
  fun j u=> if j=k∧ u=i then f else C j u
theorem put_self (C:Family ι) (k:Nat) (i:ι) :
    put C k i (C k i)= C:=by
  funext j u
  unfold put
  by_cases h:j=k∧ u=i
  · rw [if_pos h,h.1,h.2]
  · rw [if_neg h]
structure Alternates (L:Nat) (F:Form ι):Prop where
  add:∀ (C:Family ι) k i f g,k ≤ L →
    F (put C k i (fun n=> f n+ g n))= F (put C k i f)+ F (put C k i g)
  scale:∀ (C:Family ι) k i (c:Int) f,k ≤ L →
    F (put C k i (fun n=> c*f n))= c*F (put C k i f)
  repeatCol:∀ (C:Family ι) k i b v,k ≤ L→ b ≤ L→(b≠ k∨ v≠ i) →
    F (put C k i (C b v))=0
variable {X:Data ι} {L r d:Nat} {F:Form ι} {C:Family ι}
variable {i:ι} {f:Seq}
theorem zeroAt (a:Alternates L F) (h:r ≤ L) (C:Family ι) (i:ι) :
    F (put C r i (fun _=>0))=0:=by
  have z:=a.scale C r i 0 (fun _=>0) h
  simpa only [Int.mul_zero,Int.zero_mul] using z
theorem vanishLow (a:Alternates L F) (h:r ≤ L)
    (orig:∀ k,k ≤ r→ ∀ v,C k v= raw X k v)
    (i:ι) (u:Low X r f):F (put C r i f)=0:=by
  induction u with
  | zero=> exact zeroAt a h C i
  | @gen k v hv =>
    have z:=a.repeatCol C r i v k h (by omega) (.inl (by omega))
    rwa [orig v (by omega) k] at z
  | plus _ _ l m=> rw [a.add _ _ _ _ _ h,l,m,Int.add_zero]
  | scale c _ l=> rw [a.scale _ _ _ _ _ h,l,Int.mul_zero]
theorem vanishOther (a:Alternates L F) (h:r ≤ L)
    (orig:∀ k,k ≤ r→ ∀ v,C k v= raw X k v)
    (u:Other X r i f):F (put C r i f)=0:=by
  induction u with
  | low l=> exact vanishLow a h orig i l
  | same k e =>
    have z:=a.repeatCol C r i r k h h (.inr e)
    rwa [orig r (Nat.le_refl _) k] at z
  | plus _ _ l m=> rw [a.add _ _ _ _ _ h,l,m,Int.add_zero]
  | scale c _ l=> rw [a.scale _ _ _ _ _ h,l,Int.mul_zero]
theorem scaleOne (a:Alternates L F) (T:ι→ Poly ι d)
    (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (j:Nat) (i:ι) (bound:d*j ≤ L)
    (orig:∀ k,k ≤ d*j→ ∀ v,C k v= raw X k v) :
    F (put C (d*j) i (fun n=> X (n+j) i)) =
      (fact (d*j):Int)*(topPower T j i).val (unit i)*F C:=by
  let c:Int:=(fact (d*j):Int)*(topPower T j i).val (unit i)
  let u:Seq:=fun n=> X (n+j) i-c*(raw X (d*j) i n)
  have z:F (put C (d*j) i u)=0:=vanishOther a bound orig (replacement T h j i)
  have e:(fun n=> X (n+j) i)=(fun n=> u n+ c*C (d*j) i n):=by
    funext n
    rw [orig _ (Nat.le_refl _) i]
    exact (Int.sub_add_cancel _ _).symm
  rw [e,a.add _ _ _ _ _ bound,z,Int.zero_add,a.scale _ _ _ _ _ bound,put_self]
def Altered (X:Data ι) (j:Nat) (C B:Family ι):Prop:=
  ∀ k v,B k v= C k v∨ ∃ t,t ≤ j∧ B k v=(fun n=> X (n+t) v)
theorem replaceDescending (a:Alternates L F) (T:ι→ Poly ι d) (hd:0 < d)
    (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (i:ι) (nz:∀ j,0 < j→(topPower T j i).val (unit i)≠0)
    (j:Nat) (bound:d*j ≤ L)
    (orig:∀ k,k ≤ d*j→ ∀ v,C k v= raw X k v) :
    ∃ B,Altered X j C B∧ mults d j*(F C).natAbs ≤ (F B).natAbs:=by
  induction j generalizing C with
  | zero =>
    refine ⟨C,fun _ _=> .inl rfl,?_⟩
    rw [mults,Nat.one_mul] <;> exact Nat.le_refl _
  | succ j ih =>
    let A:=put C (d*(j+1)) i (fun n=> X (n+(j+1)) i)
    have z:F A=(fact (d*(j+1)):Int)*(topPower T (j+1) i).val (unit i)*F C:=
      scaleOne a T h _ _ bound orig
    have bigger:d*j < d*(j+1):=by rw [Nat.mul_succ];omega
    have unchanged:∀ k,k ≤ d*j→ ∀ v,A k v= raw X k v:=by
      intro k hk v
      have ne:¬(k=d*(j+1)∧ v=i):=fun e=> by have:=e.1;omega
      exact (if_neg ne).trans (orig k (by omega) v)
    obtain ⟨B,alt,le⟩:=ih (by omega) unchanged
    refine ⟨B,?_,?_⟩
    · intro k v
      rcases alt k v with e|⟨t,ht,eq⟩
      · by_cases y:k=d*(j+1)∧ v=i
        · refine .inr ⟨j+1,Nat.le_refl _,?_⟩
          rw [e]
          unfold A put
          rw [if_pos y,y.2]
        · exact .inl (e.trans (if_neg y))
      · exact .inr ⟨t,by omega,eq⟩
    · rw [mults,Nat.mul_assoc]
      apply Nat.le_trans _ le
      apply Nat.mul_le_mul_left
      rw [z,Int.natAbs_mul,Int.natAbs_mul]
      have p:=Int.natAbs_pos.mpr (nz (j+1) (by omega))
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p)
theorem chooseBound (n k:Nat):choose n k ≤ 2^n:=by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero=> exact Nat.le_refl _
    | succ k=> exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero=> exact Nat.pow_pos (by omega)
    | succ k =>
      rw [choose,Nat.pow_succ]
      have a:=ih k
      have b:=ih (k+1)
      omega
omit [DecidableEq ι] in
theorem cellBound {A:Nat} (ha:0 < A)
    (growth:∀ n i,(X n i).natAbs ≤ A^(n+1))
    {B:Family ι} {J:Nat} (z:Altered X J (raw X) B)
    (k:Nat) (i:ι) (n:Nat) :
    (B k i n).natAbs ≤ 2^n*A^(n+J+1):=by
  rcases z k i with e|⟨t,ht,e⟩
  · rw [e,raw,Int.natAbs_mul]
    exact Nat.mul_le_mul (chooseBound _ _) (Nat.le_trans (growth _ _) (Nat.pow_le_pow_right ha (by omega)))
  · rw [e]
    exact Nat.le_trans (growth _ _) (Nat.le_trans (Nat.pow_le_pow_right ha (by omega:n+t+1 ≤ n+J+1))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))
def MinorBound (L d:Nat) (F:Form ι):Prop:=
  ∀ (B:Family ι) (H:Nat),
    (∀ k,k ≤ L→ ∀ i n,n ≤ count L d→(B k i n).natAbs ≤ H) →
    (F B).natAbs ≤ fact (cols L)*H^(cols L)
theorem vanish {A K:Nat} (ha:0 < A) (hd:0 < d)
    (eqK:K=(2*A)^(2000*d)) (eqL:L=4*d*K)
    (growth:∀ n i,(X n i).natAbs ≤ A^(n+1))
    (T:ι→ Poly ι d) (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (i:ι) (nz:∀ j,0 < j→(topPower T j i).val (unit i)≠0)
    (a:Alternates L F) (b:MinorBound L d F):F (raw X)=0:=by
  obtain ⟨bound,small⟩:=finiteHeight ha hd eqK
  have degrees:d*(4*K) ≤ L:=by
    rw [eqL,Nat.mul_left_comm d 4,Nat.mul_assoc] <;> exact Nat.le_refl _
  obtain ⟨C,alt,le⟩:=replaceDescending (C:=raw X) a T hd h i nz (4*K) degrees
    (fun _ _ _=> rfl)
  have upper:=b C ((2*A)^(10*L)) (by
    intro k _ u n hn
    apply Nat.le_trans (cellBound ha growth alt k u n)
    rw [eqL] at hn ⊢
    exact bound n (4*K) hn (Nat.le_refl _))
  by_cases p:F (raw X)=0
  · exact p
  have big:=Nat.le_mul_of_pos_right (mults d (4*K)) (Int.natAbs_pos.mpr p)
  have z:=Nat.le_trans big (Nat.le_trans le upper)
  rw [eqL] at z
  exact (Nat.not_lt_of_ge z small).elim
end Mirror59.Symbol
namespace Mirror59.Det
abbrev Col:=Nat→ Int
abbrev Row:=Col→ List Col→ Int
def lap:List Col→ Row→ Int
  | [],_=>0
  | a::xs,f=> f a xs - lap xs (fun b ys=> f b (a::ys))
def sgn:List Col→ Int
  | []=>1
  | _::xs=> -sgn xs
theorem split (f:Row) (a b:List Col) :
    lap (a++b) f =
      lap a (fun c l=> f c (l++b)) +
      sgn a* lap b (fun c l=> f c (a++l)):=by
  induction a generalizing f with
  | nil=> simp only [List.nil_append,lap,sgn,Int.one_mul,Int.zero_add]
  | cons x xs ih =>
    rw [List.cons_append,lap,ih,lap,sgn]
    simp only [List.cons_append,Int.neg_mul]
    omega
theorem lapAdd (f g h:Row) (e:∀ c l,f c l= g c l+ h c l) (a:List Col) :
    lap a f= lap a g+ lap a h:=by
  induction a generalizing f g h with
  | nil=> rfl
  | cons x xs ih =>
    rw [lap,lap,lap,e,ih _ _ _ (fun c l=> e c (x::l))]
    omega
theorem lapScale (f g:Row) (t:Int) (e:∀ c l,f c l= t*g c l) (a:List Col) :
    lap a f= t*lap a g:=by
  induction a generalizing f g with
  | nil=> simp only [lap,Int.mul_zero]
  | cons x xs ih =>
    rw [lap,lap,e,ih _ _ (fun c l=> e c (x::l)),Int.mul_sub]
theorem lapNeg (f g:Row) (e:∀ c l,f c l= -(g c l)) (a:List Col) :
    lap a f= -lap a g:=by
  simpa only [Int.reduceNeg,Int.neg_one_mul] using lapScale f g (-1) (by simpa only [Int.reduceNeg,Int.neg_one_mul] using e) a
def det:List Nat→ List Col→ Int
  | [],xs=> if xs.length=0 then 1 else 0
  | n::ns,xs=> lap xs (fun x ys=> x n* det ns ys)
theorem atSlot (n:Nat) (ns:List Nat) (a b:List Col) (x:Col) :
    det (n::ns) (a++x::b) =
      lap a (fun c l=> c n* det ns (l++x::b)) +
        sgn a*(x n* det ns (a++b) -
          lap b (fun c l=> c n* det ns (a++x::l))):=by
  rw [det,split,lap]
theorem atPair (n:Nat) (ns:List Nat) (a b:List Col) (x y:Col) :
    det (n::ns) (a++x::y::b) =
      lap a (fun c l=> c n* det ns (l++x::y::b)) +
        sgn a*(x n* det ns (a++y::b) -
          (y n* det ns (a++x::b) -
            lap b (fun c l=> c n* det ns (a++x::y::l)))):=by
  rw [atSlot,lap]
theorem detAdd (ns:List Nat) (a b:List Col) (x y:Col) :
    det ns (a++(fun n=> x n+y n)::b) =
    det ns (a++x::b)+ det ns (a++y::b):=by
  induction ns generalizing a b with
  | nil=> simp only [det,List.length_append,List.length_cons,Nat.add_eq_zero_iff,
      List.length_eq_zero_iff,Nat.succ_ne_self,and_false,↓reduceIte,Int.add_zero]
  | cons n ns ih =>
    let v:Col:=fun k=> x k+y k
    have e₁ :
        lap a (fun c l=> c n* det ns (l++v::b)) =
        lap a (fun c l=> c n* det ns (l++x::b)) +
        lap a (fun c l=> c n* det ns (l++y::b)):=by
      apply lapAdd
      intro c l
      rw [show det ns (l++v::b)= _ from ih l b,Int.mul_add]
    have e₂ :
        lap b (fun c l=> c n* det ns (a++v::l)) =
        lap b (fun c l=> c n* det ns (a++x::l)) +
        lap b (fun c l=> c n* det ns (a++y::l)):=by
      apply lapAdd
      intro c l
      rw [show det ns (a++v::l)= _ from ih a l,Int.mul_add]
    unfold v at *
    rw [atSlot,atSlot,atSlot,e₁,e₂,Int.add_mul]
    grind only
theorem detScale (ns:List Nat) (a b:List Col) (x:Col) (t:Int) :
    det ns (a++(fun n=> t*x n)::b) =
    t*det ns (a++x::b):=by
  induction ns generalizing a b with
  | nil=> simp only [det,List.length_append,List.length_cons,Nat.add_eq_zero_iff,
      List.length_eq_zero_iff,Nat.succ_ne_self,and_false,↓reduceIte,Int.mul_zero]
  | cons n ns ih =>
    let v:Col:=fun k=> t*x k
    have e₁ :
        lap a (fun c l=> c n* det ns (l++v::b)) =
        t*lap a (fun c l=> c n* det ns (l++x::b)):=by
      apply lapScale
      intro c l
      rw [show det ns (l++v::b)= _ from ih l b,Int.mul_left_comm]
    have e₂ :
        lap b (fun c l=> c n* det ns (a++v::l)) =
        t*lap b (fun c l=> c n* det ns (a++x::l)):=by
      apply lapScale
      intro c l
      rw [show det ns (a++v::l)= _ from ih a l,Int.mul_left_comm]
    unfold v at *
    rw [atSlot,atSlot,e₁,e₂]
    grind only
theorem detSwap (ns:List Nat) (a b:List Col) (x y:Col) :
    det ns (a++x::y::b)= -det ns (a++y::x::b):=by
  induction ns generalizing a b with
  | nil=> simp only [det,List.length_append,List.length_cons,Nat.add_eq_zero_iff,
      List.length_eq_zero_iff,Nat.succ_ne_self,and_false,and_self,↓reduceIte,Int.neg_zero]
  | cons n ns ih =>
    have e₁ :
        lap a (fun c l=> c n* det ns (l++x::y::b)) =
        -lap a (fun c l=> c n* det ns (l++y::x::b)):=by
      apply lapNeg
      intro c l
      rw [ih l b,Int.mul_neg]
    have e₂ :
        lap b (fun c l=> c n* det ns (a++x::y::l)) =
        -lap b (fun c l=> c n* det ns (a++y::x::l)):=by
      apply lapNeg
      intro c l
      rw [ih a l,Int.mul_neg]
    rw [atPair,atPair,e₁,e₂]
    grind only
theorem duplicate (ns:List Nat) (a b c:List Col) (x:Col) :
    det ns (a++x::(b++x::c))=0:=by
  induction b generalizing a with
  | nil =>
    have h:=detSwap ns a c x x
    rw [List.nil_append]
    omega
  | cons y b ih =>
    rw [List.cons_append,detSwap]
    have z:=ih (a++[y])
    simpa only [Int.neg_eq_zero,List.append_assoc,List.cons_append,List.nil_append] using z
theorem dupL (ns:List Nat) (a b:List Col) (x:Col) (h:x ∈ a) :
    det ns (a++x::b)=0:=by
  obtain ⟨j,k,rfl⟩:=List.append_of_mem h
  rw [List.append_assoc,List.cons_append]
  exact duplicate ns j k b x
theorem dupR (ns:List Nat) (a b:List Col) (x:Col) (h:x ∈ b) :
    det ns (a++x::b)=0:=by
  obtain ⟨j,k,rfl⟩:=List.append_of_mem h
  exact duplicate ns a j k x
theorem lapBound (B:Nat) (a:List Col) (f:Row)
    (h:∀ c ∈ a,∀ l:List Col,l ⊆ a→ l.length+1=a.length→(f c l).natAbs ≤ B) :
    (lap a f).natAbs ≤ a.length*B:=by
  induction a generalizing f with
  | nil=> exact Nat.zero_le _
  | cons x xs ih =>
    rw [lap,List.length_cons,Nat.succ_mul]
    have u:=h x (by simp only [List.mem_cons,true_or]) xs (fun _ b=> List.mem_cons_of_mem x b) rfl
    have v:=ih (fun b l=> f b (x::l)) (by
      intro c hc l hl el
      apply h c (List.mem_cons_of_mem x hc)
      · intro y hy
        rw [List.mem_cons] at hy ⊢
        exact hy.imp_right (fun b=> hl b)
      · rw [List.length_cons,List.length_cons,el])
    exact Nat.le_trans (Int.natAbs_sub_le _ _) (by omega)
theorem determinantBound (H:Nat) (ns:List Nat) (cs:List Col)
    (len:cs.length=ns.length)
    (h:∀ c ∈ cs,∀ n ∈ ns,(c n).natAbs ≤ H) :
    (det ns cs).natAbs ≤ fact ns.length* H^ns.length:=by
  induction ns generalizing cs with
  | nil =>
    cases cs with
    | nil=> exact Nat.le_refl _
    | cons x xs=> simp only [List.length_cons,List.length_nil,Nat.add_eq_zero_iff,
        List.length_eq_zero_iff,Nat.succ_ne_self,and_false] at len
  | cons n ns ih =>
    let t:=H*(fact ns.length*H^ns.length)
    rw [det]
    have z:(lap cs (fun x ys=> x n* det ns ys)).natAbs ≤ cs.length*t:=by
      apply lapBound
      intro x hx ys hy el
      have b:=h x hx n (by simp only [List.mem_cons,true_or])
      have e:=ih ys (by rw [len,List.length_cons] at el;omega) (by
        intro c hc i hi
        exact h c (hy hc) i (List.mem_cons_of_mem n hi))
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul b e
    apply Nat.le_trans z
    rw [len,List.length_cons,fact,Nat.pow_succ]
    unfold t
    exact Nat.le_of_eq (by ac_rfl)
end Mirror59.Det
namespace Mirror59.Symbol
open Mirror59.Det Mirror59.Sample
variable {ι:Type} [DecidableEq ι]
abbrev Axes (ι:Type):=List (Nat × ι)
def table (C:Family ι) (s:Axes ι):List Col:=
  s.map (fun u=> C u.1 u.2)
def minor (ns:List Nat) (s:Axes ι) (C:Family ι):Int:=det ns (table C s)
structure Grid (L:Nat) (s:Axes ι):Prop where
  nd:s.Nodup
  len:s.length= cols L
  mem:∀ k i,(k,i) ∈ s↔ k ≤ L
variable {L:Nat} {s:Axes ι} {ns:List Nat}
omit [DecidableEq ι] in
theorem notTwo (a b:Axes ι) (w:Nat × ι) (h:(a++w::b).Nodup) :
    w ∉ a∧ w ∉ b:=by
  obtain ⟨_,x,y⟩:=List.nodup_append.mp h
  exact ⟨fun d=> y w d w (by simp only [List.mem_cons,true_or]) rfl,(List.nodup_cons.mp x).1⟩
theorem skip (C:Family ι) (k:Nat) (i:ι) (f:Seq)
    (d:(k,i) ∉ s):table (put C k i f) s= table C s:=by
  apply List.map_congr_left
  intro v h
  exact if_neg (fun b=> d (by
    have e:v=(k,i):=Prod.ext b.1 b.2
    exact e ▸ h))
theorem putColumn (C:Family ι) (k:Nat) (i:ι)
    (a b:Axes ι) (nd:(a++(k,i)::b).Nodup)
    (f:Seq):table (put C k i f) (a++(k,i)::b)= table C a ++ f::table C b:=by
  obtain ⟨x,y⟩:=notTwo _ _ _ nd
  unfold table
  rw [List.map_append,List.map_cons]
  change table (put C k i f) a ++ (put C k i f k i)::table (put C k i f) b= _
  rw [skip C _ _ f x,skip C _ _ f y]
  simp only [table,put,and_self,↓reduceIte]
theorem alternatingMinor (g:Grid L s) (rows:List Nat) :
    Alternates L (minor rows s):=by
  constructor
  · intro C k i f h hk
    obtain ⟨a,b,rfl⟩:=List.append_of_mem ((g.mem k i).mpr hk)
    unfold minor
    rw [putColumn _ _ _ _ _ g.nd,putColumn _ _ _ _ _ g.nd,putColumn _ _ _ _ _ g.nd]
    exact detAdd _ _ _ _ _
  · intro C k i c f hk
    obtain ⟨a,b,rfl⟩:=List.append_of_mem ((g.mem k i).mpr hk)
    unfold minor
    rw [putColumn _ _ _ _ _ g.nd,putColumn _ _ _ _ _ g.nd]
    exact detScale _ _ _ _ _
  · intro C k i j v hk hj diff
    obtain ⟨a,b,rfl⟩:=List.append_of_mem ((g.mem k i).mpr hk)
    unfold minor
    rw [putColumn _ _ _ _ _ g.nd]
    have mem:=(g.mem j v).mpr hj
    rw [List.mem_append,List.mem_cons] at mem
    rcases mem with h|e|h
    · exact dupL _ _ _ _ (List.mem_map.mpr ⟨(j,v),h,rfl⟩)
    · cases e
      exact (diff.elim (fun x=> x rfl) (fun x=> x rfl)).elim
    · exact dupR _ _ _ _ (List.mem_map.mpr ⟨(j,v),h,rfl⟩)
omit [DecidableEq ι] in
theorem boundMinor {d:Nat} (g:Grid L s) (len:ns.length=cols L)
    (rows:∀ n ∈ ns,n ≤ count L d) :
    MinorBound L d (minor ns s):=by
  intro B H b
  rw [← len]
  apply determinantBound
  · rw [table,List.length_map,g.len,len]
  · intro c hc n hn
    obtain ⟨⟨k,i⟩,mem,rfl⟩:=List.mem_map.mp hc
    exact b k ((g.mem _ _).mp mem) i n (rows n hn)
theorem everyMinor {X:Data ι} {A K d:Nat} (ha:0 < A) (hd:0 < d)
    (eqK:K=(2*A)^(2000*d)) (eqL:L=4*d*K)
    (growth:∀ n i,(X n i).natAbs ≤ A^(n+1))
    (T:ι→ Poly ι d) (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (i:ι) (nz:∀ j,0 < j→(topPower T j i).val (unit i)≠0)
    (g:Grid L s) (len:ns.length= cols L)
    (rows:∀ n ∈ ns,n ≤ count L d) :
    det ns (table (raw X) s)=0:=
  vanish ha hd eqK eqL growth T h i nz (alternatingMinor g ns) (boundMinor g len rows)
end Mirror59.Symbol
namespace Mirror59.Symbol
open Mirror59.Det Mirror59.Sample
variable {ι:Type} {X:Data ι} {k N L:Nat} {i:ι}
def BinomialRelation (X:Data ι) (L N:Nat):Prop:=
  ∃ (k:Nat) (i:ι) (c:Int) (z:Seq),k ≤ L∧ c≠0∧ Other X k i z ∧
    ∀ n:Nat,n ≤ N→ c* raw X k i n= z n
def desc:Axes ι→ Prop
  | []=> True
  | (k,_)::t=>(∀ v ∈ t,v.1 ≤ k)∧ desc t
theorem linearLap (a:List Col) (coef:Col→ List Col→ Int)
    (h:∀ c ∈ a,Other X k i c) :
    Other X k i (fun n=> lap a (fun c t=> c n* coef c t)):=by
  induction a generalizing coef with
  | nil=> exact .low .zero
  | cons c a ih =>
    have x:=h c (by simp only [List.mem_cons,true_or])
    have y:=ih (fun d s=> coef d (c::s)) (fun d hd=> h d (List.mem_cons_of_mem _ hd))
    apply (Other.plus (Other.scale (coef c a) x) (Other.scale (-1) y)).change
    intro n
    rw [lap,Int.mul_comm (coef c a),Int.neg_one_mul,Int.sub_eq_add_neg]
theorem extract (s:Axes ι) (descend:desc s) (nd:s.Nodup)
    (size:∀ v ∈ s,v.1 ≤ L)
    (all:∀ ns:List Nat,ns.length= s.length→(∀ n ∈ ns,n ≤ N) →
      det ns (table (raw X) s)=0):BinomialRelation X L N:=by
  induction s with
  | nil =>
    have b:=all [] rfl (by simp only [List.not_mem_nil,false_implies,implies_true])
    have z:(1:Int)=0:=b
    omega
  | cons v tail ih =>
    obtain ⟨k,i⟩:=v
    obtain ⟨nx,ndt⟩:=List.nodup_cons.mp nd
    obtain ⟨le,dt⟩:=descend
    by_cases z:∃ ns:List Nat,ns.length=tail.length ∧
      (∀ n ∈ ns,n ≤ N)∧ det ns (table (raw X) tail)≠0
    · obtain ⟨ns,len,rows,nonzero⟩:=z
      let cs:=table (raw X) tail
      let u:=raw X k i
      let t:Seq:=fun n=> lap cs (fun c l=> c n* det ns (u::l))
      refine ⟨k,i,det ns cs,t,size (k,i) (by simp only [List.mem_cons,true_or]),nonzero,?_,?_⟩
      · apply linearLap cs (fun _ l=> det ns (u::l))
        intro c hc
        obtain ⟨⟨b,w⟩,hb,rfl⟩:=List.mem_map.mp hc
        have f:b ≤ k:=le (b,w) hb
        by_cases g:b= k
        · subst b
          have ne:w≠ i:=by intro e;subst w;exact nx hb
          exact .same w ne
        · exact .low (.gen w (by omega))
      · intro n hn
        have e:=all (n::ns) (by simp only [List.length_cons,len]) (by
          intro v hv
          rcases List.mem_cons.mp hv with j|j
          · exact j ▸ hn
          · exact rows v j)
        change u n* det ns cs - t n=0 at e
        rw [Int.mul_comm]
        exact Int.sub_eq_zero.mp e
    · apply ih dt ndt (fun j hj=> size j (List.mem_cons_of_mem _ hj))
      intro ns len rows
      by_cases f:det ns (table (raw X) tail)=0
      · exact f
      exact (z ⟨ns,len,rows,f⟩).elim
def grid4:Nat→ Axes (Fin 4)
  | 0=>[]
  | n+1=>(n,0)::(n,1)::(n,2)::(n,3)::grid4 n
theorem memGrid (n k:Nat) (i:Fin 4):(k,i) ∈ grid4 n↔ k < n:=by
  induction n with
  | zero=> simp only [grid4,List.not_mem_nil,Nat.not_lt_zero]
  | succ n ih =>
    simp only [grid4,List.mem_cons,Prod.mk.injEq,ih]
    omega
theorem ndGrid (n:Nat):(grid4 n).Nodup:=by
  induction n with
  | zero=> simp only [grid4,List.nodup_nil]
  | succ n ih =>
    simp only [grid4,Fin.isValue,List.nodup_cons,List.mem_cons,Prod.mk.injEq,Fin.zero_eq_one_iff,
        Nat.reduceEqDiff,and_false,Fin.reduceEq,memGrid,Nat.lt_irrefl,or_self,not_false_eq_true,ih,
        and_self]
theorem descGrid (n:Nat):desc (grid4 n):=by
  induction n with
  | zero=> exact True.intro
  | succ n ih =>
    have le (v:Nat × Fin 4) (hv:v ∈ grid4 n):v.1 ≤ n:=
      Nat.le_of_lt ((memGrid n _ _).mp hv)
    simp only [grid4,desc,List.forall_mem_cons,Nat.le_refl,true_and]
    exact ⟨le,le,le,le,ih⟩
theorem width (n:Nat):(grid4 n).length=4*n:=by
  induction n with
  | zero=> rfl
  | succ n ih =>
    simp only [grid4,List.length_cons,ih]
    omega
theorem concreteGrid (L:Nat):Grid L (grid4 (L+1)):=by
  exact ⟨ndGrid _,width _,fun k i=>(memGrid _ _ _).trans (by omega)⟩
theorem interpolate {X:Data (Fin 4)} {A d:Nat} (ha:0 < A) (hd:0 < d)
    (growth:∀ n i,(X n i).natAbs ≤ A^(n+1))
    (T:Fin 4→ Poly (Fin 4) d) (h:∀ n i,X (n+1) i=(T i).val n (X n))
    (i:Fin 4) (nz:∀ j,0 < j→(topPower T j i).val (unit i)≠0) :
    ∃ L,BinomialRelation X L (4*L+6*d+3):=by
  let K:=(2*A)^(2000*d)
  let L:=4*d*K
  have g:=concreteGrid L
  refine ⟨L,extract (grid4 (L+1)) (descGrid _) g.nd ?_ ?_⟩
  · intro v hv
    exact (g.mem _ _).mp hv
  · intro ns len rows
    exact everyMinor ha hd (K:=K) rfl rfl growth T h i nz g (len.trans g.len) rows
end Mirror59.Symbol
namespace Mirror59.Pencil
abbrev Seq:=Nat→ Int
inductive Deg:Seq→ Nat→ Int→ Prop
  | const (a:Int):Deg (fun _=> a) 0 a
  | step {f:Seq} {d:Nat} {a:Int} (b:Int) :
      Deg f d a→ Deg (fun n=> b+ n* f n) (d+1) a
namespace Deg
variable {f g:Seq} {d m:Nat} {a b:Int}
theorem atZero (hf:Deg f 0 a) (n:Nat):f n= a:=by
  cases hf
  rfl
theorem extend (hf:Deg f d a):Deg f (d+1) 0:=by
  induction hf with
  | const a =>
    have t:=step a (const 0)
    simpa only [Int.mul_zero,Int.add_zero] using t
  | step b _ ih=> exact step b ih
theorem add (hf:Deg f d a) (hg:Deg g d b) :
    Deg (fun n=> f n+ g n) d (a+b):=by
  induction hf generalizing g b with
  | const a =>
    cases hg
    exact const _
  | step c _ ih =>
    cases hg with
    | step e h =>
      apply Eq.mp _ (step (c+e) (ih h))
      congr 1
      funext n
      simp only [Int.mul_add]
      omega
theorem scale (c:Int) (hf:Deg f d a) :
    Deg (fun n=> c* f n) d (c*a):=by
  induction hf with
  | const a=> exact const _
  | step b _ ih =>
    apply Eq.mp _ (step (c*b) ih)
    congr 1
    funext n
    rw [Int.mul_add]
    ac_rfl
theorem shift (hf:Deg f d a):Deg (fun n=> f (n+1)) d a:=by
  induction hf with
  | const a=> exact const _
  | step b _ ih =>
    have aux:=(step b ih).add ih.extend
    simp only [Int.add_zero] at aux
    simpa only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_assoc] using aux
theorem mul (hf:Deg f d a) (hg:Deg g m b) :
    Deg (fun n=> f n* g n) (d+m) (a*b):=by
  induction hf with
  | const a =>
    rw [Nat.zero_add]
    exact hg.scale a
  | @step f d a c _ ih =>
    have force:∀ r,Deg (fun n=> c* g n) (r+m+1) 0:=by
      intro r
      induction r with
      | zero=> rw [Nat.zero_add]; exact (hg.scale c).extend
      | succ r h =>
        rw [Nat.succ_add]
        exact h.extend
    have aux:=(force d).add (step 0 ih)
    simp only [Int.zero_add] at aux
    rw [Nat.succ_add]
    simpa only [Int.add_mul,Int.mul_assoc] using aux
theorem sub (hf:Deg f d a) (hg:Deg g d b) :
    Deg (fun n=> f n - g n) d (a-b):=by
  simpa only [Int.sub_eq_add_neg,Int.neg_one_mul] using hf.add (hg.scale (-1))
theorem bounded (hf:Deg f d a) (hd:0 < d) (B:Nat)
    (ub:∀ n,(f n).natAbs ≤ B):a=0:=by
  suffices aux:∀ {g:Seq} {k:Nat} {u:Int},Deg g k u →
      ∀ N,(∀ n ≥ N,g n=0)→ u=0 by
    cases hf with
    | const=> omega
    | @step g k c e p =>
      apply aux p (B+e.natAbs+1)
      intro n hn
      have hb:=ub n
      change (e+(n:Int)*g n).natAbs ≤ B at hb
      apply Classical.byContradiction
      intro h
      have h1:=Int.natAbs_pos.mpr h
      have h2:=Nat.mul_le_mul_left n h1
      rw [Nat.mul_one] at h2
      have h3:((n:Int)*g n).natAbs= n*(g n).natAbs:=by
        rw [Int.natAbs_mul,Int.natAbs_natCast]
      omega
  intro g k u h
  induction h with
  | const a=> intro N hg;exact hg N (Nat.le_refl N)
  | @step g k c e p ih =>
    intro N hg
    apply ih (N+e.natAbs+1)
    intro n hn
    have hb:=hg n (by omega)
    change e+(n:Int)*g n=0 at hb
    apply Classical.byContradiction
    intro h
    have h1:=Int.natAbs_pos.mpr h
    have h2:=Nat.mul_le_mul_left n h1
    rw [Nat.mul_one] at h2
    have h3:((n:Int)*g n).natAbs= n*(g n).natAbs:=by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
    omega
theorem same (hf:Deg f d a) (hg:Deg g d b) (eq:∀ n,f n= g n):a=b:=by
  cases d with
  | zero=> exact ((hf.atZero 0).symm.trans (eq 0)).trans (hg.atZero 0)
  | succ d =>
    have h:=(hf.sub hg).bounded (by omega) 0 (fun n=> by rw [eq,Int.sub_self];exact Nat.le_refl 0)
    omega
end Deg
end Mirror59.Pencil
namespace Mirror59.Pencil
structure M where
  a:Int
  b:Int
  c:Int
  d:Int
def mul (X Y:M):M:=
  ⟨X.a*Y.a+ X.b*Y.c,X.a*Y.b+X.b*Y.d,X.c*Y.a+X.d*Y.c,X.c*Y.b+X.d*Y.d⟩
def scale (u:Int) (X:M):M:=⟨u*X.a,u*X.b,u*X.c,u*X.d⟩
def det (X:M):Int:=X.a*X.d-X.b*X.c
def tr (X:M):Int:=X.a+X.d
def diag (x y:Int):M:=⟨x,0,0,y⟩
def nz (X:M):Prop:=X.a≠0∨ X.b≠0∨ X.c≠0∨ X.d≠0
theorem ext {X Y:M} (a:X.a=Y.a) (b:X.b=Y.b) (c:X.c=Y.c) (d:X.d=Y.d) :
    X=Y:=by
  cases X;cases Y;simp_all only
theorem detMul (X Y:M):det (mul X Y)=det X* det Y:=by
  simp only [det,mul];grind only
theorem cancelScale {X Y:M} {u:Int} (hu:u≠0)
    (h:scale u X= scale u Y):X=Y:=by
  have ha:=congrArg M.a h
  have hb:=congrArg M.b h
  have hc:=congrArg M.c h
  have hd:=congrArg M.d h
  simp only [scale] at ha hb hc hd
  exact ext (Int.eq_of_mul_eq_mul_left hu ha) (Int.eq_of_mul_eq_mul_left hu hb)
    (Int.eq_of_mul_eq_mul_left hu hc) (Int.eq_of_mul_eq_mul_left hu hd)
structure Lead (B:Nat→ M) (d:Nat) (A:M):Prop where
  a:Deg (fun n=>(B n).a) d A.a
  b:Deg (fun n=>(B n).b) d A.b
  c:Deg (fun n=>(B n).c) d A.c
  dd:Deg (fun n=>(B n).d) d A.d
namespace Lead
variable {B P:Nat→ M} {d l:Nat} {A X:M}
theorem same (f:Lead B d A) (g:Lead P d X) (h:∀ n,B n=P n):A=X:=
  ext (f.a.same g.a (fun n=> congrArg M.a (h n))) (f.b.same g.b (fun n=> congrArg M.b (h n)))
    (f.c.same g.c (fun n=> congrArg M.c (h n))) (f.dd.same g.dd (fun n=> congrArg M.d (h n)))
theorem shift (f:Lead B d A):Lead (fun n=> B (n+1)) d A:=
  ⟨f.a.shift,f.b.shift,f.c.shift,f.dd.shift⟩
theorem prod (f:Lead B d A) (g:Lead P l X) :
    Lead (fun n=> mul (B n) (P n)) (d+l) (mul A X):=
  ⟨(f.a.mul g.a).add (f.b.mul g.c),(f.a.mul g.b).add (f.b.mul g.dd),
   (f.c.mul g.a).add (f.dd.mul g.c),(f.c.mul g.b).add (f.dd.mul g.dd)⟩
theorem scalar (u:Int) (f:Lead B d A) :
    Lead (fun n=> scale u (B n)) d (scale u A):=
  ⟨f.a.scale u,f.b.scale u,f.c.scale u,f.dd.scale u⟩
theorem degreeDet (f:Lead B d A):Deg (fun n=> det (B n)) (d+d) (det A):=
  (f.a.mul f.dd).sub (f.b.mul f.c)
theorem zeroTrace (f:Lead B d A) (t:∀ n,tr (B n)=0):tr A=0:=by
  have u:=f.a.add f.dd
  cases d with
  | zero=> exact (u.atZero 0).symm.trans (t 0)
  | succ d =>
    apply u.bounded (by omega) 0
    intro n
    change (tr (B n)).natAbs ≤ 0
    rw [t]; exact Nat.le_refl _
theorem atZero (f:Lead B 0 A) (n:Nat):B n=A:=
  ext (f.a.atZero n) (f.b.atZero n) (f.c.atZero n) (f.dd.atZero n)
end Lead
end Mirror59.Pencil
namespace Mirror59.Pencil
theorem topComparison {X:M} {u v t:Int}
    (un:u≠0) (vn:v≠0) (tn:t≠0) (xn:nz X) (zt:tr X=0)
    (H:scale v (mul (diag t 0) X)= scale u (mul X (diag t 0))) :
    u=v∧ ∃ x:Int,x≠0∧ X= diag x (-x):=by
  have ha:=congrArg M.a H
  have hb:=congrArg M.b H
  have hc:=congrArg M.c H
  simp only [scale,mul,diag,Int.mul_zero,Int.zero_mul,Int.add_zero] at ha hb hc
  have b0:X.b=0:=by
    apply Classical.byContradiction
    intro h
    exact Int.mul_ne_zero vn (Int.mul_ne_zero tn h) hb
  have c0:X.c=0:=by
    apply Classical.byContradiction
    intro h
    exact Int.mul_ne_zero un (Int.mul_ne_zero h tn) hc.symm
  have d0:X.d= -X.a:=by unfold tr at zt;omega
  have a0:X.a≠0:=by unfold nz at xn;omega
  rw [Int.mul_comm X.a t] at ha
  exact ⟨(Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero tn a0) ha).symm,X.a,a0,ext rfl b0 c0 d0⟩
theorem commuteDiag {A:M} {x:Int} (hx:x≠0)
    (h:mul A (diag x (-x))= mul (diag x (-x)) A) :
    A.b=0∧ A.c=0:=by
  have b:=congrArg M.b h
  have c:=congrArg M.c h
  simp only [mul,diag,Int.mul_zero,Int.zero_mul,Int.add_zero,Int.zero_add,
    Int.mul_neg,Int.neg_mul] at b c
  rw [Int.mul_comm x] at b c
  constructor
  · apply Classical.byContradiction
    intro a
    exact Int.mul_ne_zero a hx (by omega)
  · apply Classical.byContradiction
    intro a
    exact Int.mul_ne_zero a hx (by omega)
theorem noDiag {B P:Nat→ M} {d l:Nat} {X:M} {t b u v:Int}
    (hd:0 < d) (tn:t≠0) (bn:b≠0) (un:u≠0) (vn:v≠0)
    (f:Lead B d (diag t 0)) (g:Lead P l X) (xn:nz X)
    (db:∀ n,det (B n)= b) (tp:∀ n,tr (P n)=0)
    (e:∀ n,scale v (mul (B n) (P (n+1)))= scale u (mul (P n) (B n))) :
    False:=by
  have s:=(f.prod g.shift).scalar v
  have r:=(g.prod f).scalar u
  rw [Nat.add_comm l d] at r
  obtain ⟨uv,x,hx,rfl⟩:=topComparison un vn tn xn (g.zeroTrace tp) (s.same r e)
  subst u
  have cc (n:Nat):mul (B n) (P (n+1))= mul (P n) (B n):=cancelScale vn (e n)
  have de (n:Nat):det (P n)= det (P 0):=by
    induction n with
    | zero=> rfl
    | succ n ih =>
      have h:=congrArg det (cc n)
      rw [detMul,detMul,db,Int.mul_comm (det (P n))] at h
      exact (Int.eq_of_mul_eq_mul_left bn h).trans ih
  have zero:l=0:=by
    by_cases hl:l=0
    · exact hl
    have z:=g.degreeDet.bounded (by omega) (det (P 0)).natAbs (fun n=> by
      change (det (P n)).natAbs ≤ _
      rw [de] <;> exact Nat.le_refl _)
    simp only [det,diag,Int.zero_mul,Int.sub_zero] at z
    exact False.elim (Int.mul_ne_zero hx (by omega) z)
  subst l
  apply tn
  apply f.a.bounded hd b.natAbs
  intro n
  have h:=cc n
  rw [g.atZero,g.atZero] at h
  obtain ⟨bo,co⟩:=commuteDiag hx h
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr bn)
  have dd:=db n
  unfold det at dd
  rw [bo,Int.zero_mul,Int.sub_zero] at dd
  exact ⟨(B n).d.natAbs,by rw [← dd,Int.natAbs_mul]⟩
end Mirror59.Pencil
namespace Mirror59.Pencil
def adj (X:M):M:=⟨X.d,-X.b,-X.c,X.a⟩
def wrap (U X:M):M:=mul (mul (adj U) X) U
theorem detAdj (X:M):det (adj X)= det X:=by
  simp only [det,adj];grind only
theorem wrapDet (U X:M):det (wrap U X)= det U* det X* det U:=by
  rw [wrap,detMul,detMul,detAdj]
theorem wrapTr (U X:M):tr (wrap U X)= det U* tr X:=by
  simp only [wrap,adj,tr,det,mul];grind only
theorem mulAssoc (X Y Z:M):mul (mul X Y) Z= mul X (mul Y Z):=by
  apply ext <;> simp only [mul] <;> grind only
theorem mulAdj (U:M):mul U (adj U)= diag (det U) (det U):=by
  apply ext <;> simp only [mul,adj,diag,det] <;> grind only
theorem adjAdj (U:M):adj (adj U)= U:=by simp only [adj,Int.neg_neg]
theorem mulScale (u:Int) (X Y:M):mul X (scale u Y)= scale u (mul X Y):=by
  apply ext <;> simp only [mul,scale] <;> grind only
theorem scaleMul (u:Int) (X Y:M):mul (scale u X) Y= scale u (mul X Y):=by
  apply ext <;> simp only [mul,scale] <;> grind only
theorem mulByDiag (u:Int) (X:M):mul X (diag u u)= scale u X:=by
  apply ext <;> simp only [mul,diag,scale] <;> grind only
theorem diagByMul (u:Int) (X:M):mul (diag u u) X= scale u X:=by
  apply ext <;> simp only [mul,diag,scale] <;> grind only
theorem wrapScale (u:Int) (U X:M):wrap U (scale u X)= scale u (wrap U X):=by
  rw [wrap,mulScale,scaleMul,wrap]
theorem wrapMul (U X Y:M) :
    mul (wrap U X) (wrap U Y)= scale (det U) (wrap U (mul X Y)):=by
  simp only [wrap]
  rw [← mulAssoc,← mulAssoc,mulAssoc (mul (adj U) X) U (adj U),
    mulAdj,mulByDiag,scaleMul,scaleMul,mulAssoc (adj U) X Y]
theorem wrapAdj (U X:M) :
    wrap (adj U) (wrap U X)= scale (det U) (scale (det U) X):=by
  simp only [wrap,adjAdj]
  rw [← mulAssoc,← mulAssoc,mulAdj,diagByMul,mulAssoc,mulAdj,mulByDiag]
theorem wrapNZ (U X:M) (h:det U≠0) (n:nz X):nz (wrap U X):=by
  apply Classical.byContradiction
  intro ng
  have z:wrap U X= diag 0 0:=by
    unfold nz at ng
    apply ext <;> simp only [diag] <;> omega
  have hz:=wrapAdj U X
  rw [z] at hz
  have hh:wrap (adj U) (diag 0 0)= diag 0 0:=by simp only [wrap,mul,diag,Int.mul_zero,
      Int.add_zero,Int.zero_mul]
  rw [hh] at hz
  have g:scale (det U) (scale (det U) (diag 0 0))= scale (det U) (scale (det U) X):=by
    simpa only [scale,diag,Int.mul_zero] using hz
  have e:=cancelScale h (cancelScale h g)
  rw [← e] at n
  simp only [nz,diag,ne_eq,not_true_eq_false,or_self] at n
theorem Lead.wrapped {D:Nat→ M} {d:Nat} {A:M} (U:M) (f:Lead D d A) :
    Lead (fun n=> wrap U (D n)) d (wrap U A):=by
  have c (V:M):Lead (fun _=> V) 0 V:=
    ⟨Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
  have p:=((c (adj U)).prod f).prod (c U)
  rw [Nat.zero_add,Nat.add_zero] at p
  exact p
end Mirror59.Pencil
namespace Mirror59.Pencil
def basis (A:M):M:=⟨A.a,-A.b,A.c,A.a⟩
theorem detBasis (A:M) (h:det A=0) :
    det (basis A)= A.a* tr A:=by
  simp only [det,tr,basis] at *
  grind only
theorem exposes (A:M) (h:det A=0) :
    wrap (basis A) A= diag (det (basis A)* tr A) 0:=by
  unfold det at h
  apply ext <;> simp only [det,basis,wrap,adj,mul,tr,diag] <;> grind only
theorem noTransport {B P:Nat→ M} {d l:Nat} {X A:M} {b u v:Int}
    (hd:0 < d) (an:A.a≠0) (tn:tr A≠0) (bn:b≠0) (un:u≠0) (vn:v≠0)
    (f:Lead B d A) (g:Lead P l X) (xn:nz X)
    (db:∀ n,det (B n)= b) (tp:∀ n,tr (P n)=0)
    (e:∀ n,scale v (mul (B n) (P (n+1)))= scale u (mul (P n) (B n))) :
    False:=by
  have ad:=f.degreeDet.bounded (by omega) b.natAbs (fun n=> by
    change (det (B n)).natAbs ≤ _
    rw [db] <;> exact Nat.le_refl _)
  let U:=basis A
  have du:det U≠0:=by
    rw [show U=basis A from rfl,detBasis _ ad]
    exact Int.mul_ne_zero an tn
  have p:=f.wrapped (basis A)
  rw [exposes _ ad] at p
  refine noDiag hd (Int.mul_ne_zero du tn)
    (Int.mul_ne_zero (Int.mul_ne_zero du bn) du) un vn p (g.wrapped U) (wrapNZ U X du xn) ?_ ?_ ?_
  · intro n
    change det (wrap U (B n))= _
    rw [wrapDet,db]
  · intro n
    change tr (wrap U (P n))= _
    rw [wrapTr,tp,Int.mul_zero]
  · intro n
    change scale v (mul (wrap U (B n)) (wrap U (P (n+1)))) =
      scale u (mul (wrap U (P n)) (wrap U (B n)))
    rw [wrapMul,wrapMul,← wrapScale,← wrapScale,← wrapScale,← wrapScale]
    have eq (r s:Int) (W:M):scale r (scale s W)= scale s (scale r W):=by
      apply ext <;> simp only [scale] <;> ac_rfl
    rw [eq,eq u,e]
end Mirror59.Pencil
namespace Mirror59.Pencil
def neg (X:M):M:=⟨-X.a,-X.b,-X.c,-X.d⟩
def add (X Y:M):M:=⟨X.a+Y.a,X.b+Y.b,X.c+Y.c,X.d+Y.d⟩
def lin (a b:Int) (X Y:M):M:=add (scale a X) (scale b Y)
def leftU (X Y:M):M:=add (mul X (adj Y)) (neg (mul Y (adj X)))
def rightV (X Y:M):M:=add (mul (adj Y) X) (neg (mul (adj X) Y))
def indep (X Y:M):Prop:=
  X.a*Y.b≠ X.b*Y.a∨ X.a*Y.c≠ X.c*Y.a∨ X.a*Y.d≠ X.d*Y.a ∨
  X.b*Y.c≠ X.c*Y.b∨ X.b*Y.d≠ X.d*Y.b∨ X.c*Y.d≠ X.d*Y.c
theorem traceless (X Y:M):tr (leftU X Y)=0∧ tr (rightV X Y)=0:=by
  simp only [tr,leftU,rightV,add,neg,mul,adj]
  constructor <;> grind only
theorem detects {X Y:M} (h:indep X Y):nz (leftU X Y)∨ nz (rightV X Y):=by
  apply Classical.byContradiction
  intro e
  simp only [nz,leftU,rightV,add,neg,mul,adj] at e
  unfold indep at h
  grind only
theorem uAlternating (a b c d:Int) (X Y:M) :
    leftU (lin a b X Y) (lin c d X Y)= scale (a*d-b*c) (leftU X Y):=by
  apply ext <;> simp only [leftU,lin,scale,add,neg,mul,adj] <;> grind only
theorem vAlternating (a b c d:Int) (X Y:M) :
    rightV (lin a b X Y) (lin c d X Y)= scale (a*d-b*c) (rightV X Y):=by
  apply ext <;> simp only [rightV,lin,scale,add,neg,mul,adj] <;> grind only
theorem uLeft (B X Y:M) :
    mul (leftU (mul B X) (mul B Y)) B= scale (det B) (mul B (leftU X Y)):=by
  apply ext <;> simp only [leftU,det,scale,add,neg,mul,adj] <;> grind only
theorem uRight (C X Y:M) :
    leftU (mul X C) (mul Y C)= scale (det C) (leftU X Y):=by
  apply ext <;> simp only [leftU,det,scale,add,neg,mul,adj] <;> grind only
theorem vLeft (B X Y:M) :
    rightV (mul B X) (mul B Y)= scale (det B) (rightV X Y):=by
  apply ext <;> simp only [rightV,det,scale,add,neg,mul,adj] <;> grind only
theorem vRight (C X Y:M) :
    mul C (rightV (mul X C) (mul Y C))= scale (det C) (mul (rightV X Y) C):=by
  apply ext <;> simp only [rightV,det,scale,add,neg,mul,adj] <;> grind only
end Mirror59.Pencil
namespace Mirror59.Pencil
theorem scaleScale (a b:Int) (X:M) :
    scale a (scale b X)= scale (a*b) X:=by
  apply ext <;> simp only [scale,Int.mul_assoc]
theorem bothTransfers (B C X Y S T:M) (a b c d r:Int)
    (h:scale r (mul B S)= lin a b (mul X C) (mul Y C))
    (k:scale r (mul B T)= lin c d (mul X C) (mul Y C)) :
    scale ((r*r)*det B) (mul B (leftU S T)) =
      scale ((a*d-b*c)*det C) (mul (leftU X Y) B) ∧
    scale ((r*r)*det B) (mul C (rightV S T)) =
      scale ((a*d-b*c)*det C) (mul (rightV X Y) C):=by
  have lead:∀ X Y,lin r 0 X Y= scale r X:=by
    intro X Y
    simp only [lin,add,scale,Int.zero_mul,Int.add_zero]
  have tail:∀ X Y,lin 0 r X Y= scale r Y:=by
    intro X Y
    simp only [lin,add,scale,Int.zero_mul,Int.zero_add]
  have x:=uAlternating r 0 0 r (mul B S) (mul B T)
  have y:=vAlternating r 0 0 r (mul B S) (mul B T)
  rw [lead,tail,h,k,uAlternating,Int.zero_mul,Int.sub_zero] at x
  rw [lead,tail,h,k,vAlternating,Int.zero_mul,Int.sub_zero] at y
  constructor
  · have e:=congrArg (fun z=> mul z B) x.symm
    change mul (scale (r*r) (leftU (mul B S) (mul B T))) B =
      mul (scale (a*d-b*c) (leftU (mul X C) (mul Y C))) B at e
    rw [scaleMul,scaleMul,uLeft,uRight,scaleMul,scaleScale,scaleScale] at e
    exact e
  · have e:=congrArg (fun z=> mul C z) y.symm
    change mul C (scale (r*r) (rightV (mul B S) (mul B T))) =
      mul C (scale (a*d-b*c) (rightV (mul X C) (mul Y C))) at e
    rw [mulScale,mulScale,vLeft,mulScale,vRight,scaleScale,scaleScale] at e
    exact e
end Mirror59.Pencil
namespace Mirror59.Pencil
def nil (x y:Int):M:=⟨-(x*y),x*x,-(y*y),y*x⟩
theorem nilTrace (x y:Int):tr (nil x y)=0:=by
  simp only [nil,tr,Int.mul_comm y x];omega
theorem nilNZ (x y:Int) (h:x≠0∨ y≠0):nz (nil x y):=by
  unfold nz
  rcases h with h|h
  · exact Or.inr (Or.inl (Int.mul_ne_zero h h))
  · exact Or.inr (Or.inr (Or.inl (fun e=> Int.mul_ne_zero h h (by
      change -(y*y)=0 at e;omega))))
theorem nilScale (r x y:Int) :
    nil (r*x) (r*y)= scale (r*r) (nil x y):=by
  apply ext <;> simp only [nil,scale] <;> grind only
theorem nilTransfer (B:M) (x y:Int) :
    mul (nil (B.a*x+B.b*y) (B.c*x+B.d*y)) B= scale (det B) (mul B (nil x y)):=by
  apply ext <;> simp only [nil,scale,mul,det] <;> grind only
theorem nilCleared (B:M) (x y s t r k:Int)
    (h:r*(B.a*s+B.b*t)=k*x) (g:r*(B.c*s+B.d*t)=k*y) :
    scale ((r*r)*det B) (mul B (nil s t))= scale (k*k) (mul (nil x y) B):=by
  have w:=nilScale r (B.a*s+B.b*t) (B.c*s+B.d*t)
  rw [h,g,nilScale] at w
  have z:=congrArg (fun q=> mul q B) w.symm
  change mul (scale (r*r) (nil (B.a*s+B.b*t) (B.c*s+B.d*t))) B =
    mul (scale (k*k) (nil x y)) B at z
  rw [scaleMul,scaleMul,nilTransfer,scaleScale] at z
  exact z
end Mirror59.Pencil
namespace Mirror59.Pencil.Gauge
def digit (a q t:Nat):M:=⟨↑((2*t+1)*a),(q:Int),(q:Int),0⟩
def chain (a q t:Nat):Nat→ M
  | 0=> diag 1 1
  | k+1=> mul (chain a q t k) (digit a q (t+k))
theorem join (a q t n k:Nat) :
    chain a q t (n+k)= mul (chain a q t n) (chain a q (t+n) k):=by
  induction k with
  | zero =>
    rw [Nat.add_zero,chain,mulByDiag]
    simp only [scale,Int.one_mul]
  | succ k ih =>
    rw [Nat.add_succ,chain,ih,chain,mulAssoc,Nat.add_assoc]
theorem sums (a q n:Nat) :
    (chain a q 0 n).a+(chain a q 0 n).c=((row a q n).1:Int) ∧
    (chain a q 0 n).b+(chain a q 0 n).d=((row a q n).2:Int):=by
  induction n with
  | zero=> simp only [chain,diag,Int.add_zero,row,Int.cast_ofNat_Int,Int.zero_add,and_self]
  | succ n ih =>
    rw [chain,Nat.zero_add,row]
    simp only [mul,digit,advance,Int.natCast_add,Int.natCast_mul,Int.mul_zero,Int.add_zero]
    rw [← ih.1,← ih.2]
    constructor <;> grind only
def Exists (a q d:Nat):Prop:=
  ∃ X W:Nat→ M,det (X 0)≠0∧ ∀ n,
    mul (X n) (chain a q (d*n) d) =
      scale ((q:Int)^d) (mul (W n) (X (n+1)))
theorem block {a q d:Nat} {X W:Nat→ M}
    (e:∀ n,mul (X n) (chain a q (d*n) d) =
      scale ((q:Int)^d) (mul (W n) (X (n+1)))) (n:Nat) :
    ∃ Y,mul (X 0) (chain a q 0 (d*n)) =
      scale ((q:Int)^(d*n)) (mul Y (X n)):=by
  induction n with
  | zero =>
    refine ⟨diag 1 1,?_⟩
    rw [Nat.mul_zero,chain,mulByDiag,diagByMul,Int.pow_zero]
    simp only [scale,Int.one_mul]
  | succ n ih =>
    obtain ⟨Y,t⟩:=ih
    refine ⟨mul Y (W n),?_⟩
    rw [Nat.mul_succ,join,Nat.zero_add,← mulAssoc,t,scaleMul,mulAssoc,e,
      mulScale,← mulAssoc,Int.pow_add]
    apply ext <;> simp only [scale,Int.mul_assoc]
theorem prefixBlock {a q d:Nat} {X W:Nat→ M}
    (e:∀ n,mul (X n) (chain a q (d*n) d) =
      scale ((q:Int)^d) (mul (W n) (X (n+1)))) (n k:Nat) :
    ∃ Z,scale (det (X 0)) (chain a q 0 (d*n+k)) =
      scale ((q:Int)^(d*n)) Z:=by
  obtain ⟨Y,t⟩:=block e n
  refine ⟨mul (mul (adj (X 0)) (mul Y (X n))) (chain a q (d*n) k),?_⟩
  have h:=congrArg (fun A=> mul (adj (X 0)) A) t
  change mul (adj (X 0)) (mul (X 0) (chain a q 0 (d*n))) =
    mul (adj (X 0)) (scale ((q:Int)^(d*n)) (mul Y (X n))) at h
  have back:=mulAdj (adj (X 0))
  rw [adjAdj,detAdj] at back
  rw [← mulAssoc,back,diagByMul,mulScale] at h
  rw [join,Nat.zero_add,← scaleMul,h,scaleMul]
theorem bounded {a q d:Nat} (hq:0 < q) (hd:0 < d) (g:Exists a q d) :
    ∃ D:Nat,0 < D∧ ∀ n,q^n∣ D*(row a q n).1:=by
  obtain ⟨X,W,h,e⟩:=g
  refine ⟨q^d*(det (X 0)).natAbs,Nat.mul_pos (Nat.pow_pos hq) (Int.natAbs_pos.mpr h),?_⟩
  intro n
  let j:=n/d
  let k:=n%d
  have h0:d*j+k=n:=by
    rw [Nat.add_comm];exact Nat.mod_add_div _ _
  have hk:k < d:=Nat.mod_lt _ hd
  obtain ⟨Z,z⟩:=prefixBlock e j k
  rw [h0] at z
  have t:=congrArg (fun A=> A.a+A.c) z
  simp only [scale] at t
  rw [← Int.mul_add,← Int.mul_add,(sums a q n).1] at t
  have r:=congrArg Int.natAbs t
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← Int.natCast_pow,Int.natAbs_natCast] at r
  apply Nat.dvd_trans (Nat.pow_dvd_pow q (show n ≤ d+d*j by omega))
  refine ⟨(Z.a+Z.c).natAbs,?_⟩
  rw [Nat.mul_assoc,r,Nat.pow_add,Nat.mul_assoc]
end Mirror59.Pencil.Gauge
namespace Mirror59.Pencil
def Poly (f:Seq):=∃ d a,Deg f d a
def Exact (f:Seq) (d:Nat):=∃ a,a≠0∧ Deg f d a
def NZ (f:Seq):=∃ n,f n≠0
variable {f g w:Seq} {d k:Nat}
theorem Deg.poly {a:Int} (p:Deg f d a):Poly f:=⟨d,a,p⟩
theorem Exact.poly (p:Exact f d):Poly f:=by
  obtain ⟨_,_,p⟩:=p
  exact p.poly
theorem Deg.lower (p:Deg f (d+1) 0):∃ a,Deg f d a:=by
  induction d generalizing f with
  | zero =>
    cases p with
    | step a h =>
      cases h
      simp only [Int.mul_zero,Int.add_zero]
      exact ⟨a,.const _⟩
  | succ d ih =>
    cases p with
    | step a h =>
      obtain ⟨b,g⟩:=ih h
      exact ⟨b,.step a g⟩
theorem Deg.exactOrZero {a:Int} (p:Deg f d a) :
    (∀ n,f n=0)∨(∃ k ≤ d,Exact f k):=by
  induction d generalizing f a with
  | zero =>
    by_cases hn:a=0
    · exact Or.inl (fun n=>(p.atZero n).trans hn)
    · exact Or.inr ⟨0,Nat.le_refl _,a,hn,p⟩
  | succ d ih =>
    by_cases hn:a=0
    · subst a
      obtain ⟨b,g⟩:=p.lower
      rcases ih g with h|⟨v,t,s⟩
      · exact Or.inl h
      · exact Or.inr ⟨v,by omega,s⟩
    · exact Or.inr ⟨_,Nat.le_refl _,a,hn,p⟩
theorem Deg.zeroCoeff {a:Int} (p:Deg f d a) (h:∀ n,f n=0):a=0:=by
  cases d with
  | zero=> exact ((p.atZero 0).symm.trans (h 0))
  | succ d=> exact p.bounded (by omega) 0 (fun n=> by rw [h];exact Nat.le_refl _)
theorem Exact.nz (h:Exact f d):NZ f:=by
  obtain ⟨a,na,p⟩:=h
  apply Classical.byContradiction
  intro q
  exact na (p.zeroCoeff (fun n=> Classical.byContradiction (fun x=> q ⟨n,x⟩)))
theorem Exact.shift (h:Exact f d):Exact (fun n=> f (n+1)) d:=by
  obtain ⟨a,t,p⟩:=h
  exact ⟨a,t,p.shift⟩
theorem Exact.mul (h:Exact f d) (e:Exact g k):Exact (fun n=> f n*g n) (d+k):=by
  obtain ⟨a,s,p⟩:=h
  obtain ⟨b,t,q⟩:=e
  exact ⟨a*b,Int.mul_ne_zero s t,p.mul q⟩
theorem Exact.unique (h:Exact f d) (e:Exact f k):d=k:=by
  have t:∀ {m r:Nat},Exact f m→ Exact f r→ m ≤ r:=by
    intro m r hp hq
    obtain ⟨a,s,p⟩:=hp
    obtain ⟨b,_,q⟩:=hq
    apply Classical.byContradiction
    intro le
    have u:Deg f m 0:=by
      have y:∀ i,r < i→ Deg f i 0:=by
        intro i
        induction i with
        | zero=> omega
        | succ i ih =>
          intro l
          by_cases eq:r=i
          · subst i;exact q.extend
          · exact (ih (by omega)).extend
      exact y m (by omega)
    exact s (p.same u (fun _=> rfl))
  exact Nat.le_antisymm (t h e) (t e h)
namespace Poly
theorem const (a:Int):Poly (fun _=> a):=(Deg.const _).poly
theorem shift (h:Poly f):Poly (fun n=> f (n+1)):=by
  obtain ⟨_,_,p⟩:=h
  exact p.shift.poly
theorem liftDeg (h:Poly f) (e:Poly g) :
    ∃ d a b,Deg f d a∧ Deg g d b:=by
  obtain ⟨d,a,p⟩:=h
  obtain ⟨k,b,q⟩:=e
  have u:∀ {v:Seq} {j:Nat} {x:Int},Deg v j x→ ∀ i,∃ t,Deg v (j+i) t:=by
    intro v j x r i
    induction i with
    | zero=> exact ⟨_,r⟩
    | succ i ih =>
      obtain ⟨t,l⟩:=ih
      exact ⟨_,l.extend⟩
  obtain ⟨x,xx⟩:=u p k
  obtain ⟨y,yy⟩:=u q d
  rw [Nat.add_comm k d] at yy
  exact ⟨_,_,_,xx,yy⟩
theorem add (h:Poly f) (e:Poly g):Poly (fun n=> f n+g n):=by
  obtain ⟨_,_,_,p,q⟩:=h.liftDeg e
  exact (p.add q).poly
theorem sub (h:Poly f) (e:Poly g):Poly (fun n=> f n-g n):=by
  obtain ⟨_,_,_,p,q⟩:=h.liftDeg e
  exact (p.sub q).poly
theorem mul (h:Poly f) (e:Poly g):Poly (fun n=> f n*g n):=by
  obtain ⟨_,_,p⟩:=h
  obtain ⟨_,_,q⟩:=e
  exact (p.mul q).poly
theorem exactOfNZ (h:Poly f) (nz:NZ f):∃ d,Exact f d:=by
  obtain ⟨_,_,p⟩:=h
  rcases p.exactOrZero with s|⟨k,_,t⟩
  · obtain ⟨n,u⟩:=nz
    exact False.elim (u (s n))
  · exact ⟨_,t⟩
theorem cancel0 (a:Poly f) (h:NZ f) (b:Poly g) (q:∀ n,f n*g n=0) :
    ∀ n,g n=0:=by
  intro i
  apply Classical.byContradiction
  intro z
  obtain ⟨d,u⟩:=a.exactOfNZ h
  obtain ⟨k,v⟩:=b.exactOfNZ ⟨i,z⟩
  obtain ⟨j,e⟩:=(u.mul v).nz
  exact e (q j)
theorem cancel (a:Poly f) (h:NZ f) (b:Poly g) (c:Poly w)
    (q:∀ n,f n*g n=f n*w n):∀ n,g n=w n:=by
  have z:=a.cancel0 h (b.sub c) (fun n=> by rw [Int.mul_sub,q,Int.sub_self])
  intro n
  have t:=z n
  change g n - w n=0 at t
  omega
theorem unit (a:Poly f) (b:Poly g) {c:Int} (nc:c≠0) (e:∀ n,f n*g n=c) :
    ∃ u:Int,u≠0∧ ∀ n,f n= u:=by
  have z:f 0≠0:=fun h=> nc (by rw [← e 0,h,Int.zero_mul])
  have t:g 0≠0:=fun h=> nc (by rw [← e 0,h,Int.mul_zero])
  obtain ⟨d,s⟩:=a.exactOfNZ ⟨0,z⟩
  obtain ⟨k,r⟩:=b.exactOfNZ ⟨0,t⟩
  have q:Exact (fun n=> f n*g n) 0:=by
    rw [funext e]
    exact ⟨c,nc,.const _⟩
  have u:=(s.mul r).unique q
  rw [show d=0 by omega] at s
  obtain ⟨x,y,p⟩:=s
  exact ⟨x,y,p.atZero⟩
end Poly
theorem NZ.mul (a:NZ f) (b:NZ g) (u:Poly f) (v:Poly g) :
    NZ (fun n=> f n*g n):=by
  obtain ⟨_,h⟩:=u.exactOfNZ a
  obtain ⟨_,e⟩:=v.exactOfNZ b
  exact (h.mul e).nz
theorem NZ.shift (a:NZ f) (u:Poly f):NZ (fun n=> f (n+1)):=by
  obtain ⟨_,h⟩:=u.exactOfNZ a
  exact h.shift.nz
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {f g:Seq} {d k:Nat} {a:Int}
def Remainder (f:Seq) (k:Nat):Prop:=
  (∀ n,f n=0)∨ ∃ i < k,Exact f i
theorem monomial (a:Int) (m:Nat) :
    Deg (fun n=>(n:Int)^m*a) m a:=by
  induction m with
  | zero =>
    simp only [Int.pow_zero,Int.one_mul]
    exact .const _
  | succ m ih =>
    have t:=Deg.step 0 ih
    simp only [Int.zero_add] at t
    simpa only [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm] using t
theorem atMostRem (p:Deg f d a) (h:d < k):Remainder f k:=by
  rcases p.exactOrZero with u|⟨j,v,r⟩
  · exact Or.inl u
  · exact Or.inr ⟨j,by omega,r⟩
theorem divide (h:Exact g k) (p:Poly f) :
    ∃ (m:Int) (Q:Seq),m≠0∧ Poly Q ∧
      Remainder (fun n=> m* f n - Q n* g n) k:=by
  obtain ⟨b,bn,t⟩:=h
  obtain ⟨d,a,v⟩:=p
  induction d generalizing f a with
  | zero =>
    by_cases z:k=0
    · subst k
      refine ⟨b,fun _=> a,bn,Poly.const _,Or.inl ?_⟩
      intro n
      change b*f n-a*g n=0
      rw [v.atZero,t.atZero,Int.mul_comm b a,Int.sub_self]
    · refine ⟨1,fun _=>0,by decide,Poly.const 0,?_⟩
      simpa only [Int.one_mul,Int.zero_mul,Int.sub_zero] using
        (atMostRem (k:=k) v (by omega))
  | succ d ih =>
    by_cases small:d+1 < k
    · refine ⟨1,fun _=>0,by decide,Poly.const 0,?_⟩
      simpa only [Int.one_mul,Int.zero_mul,Int.sub_zero] using atMostRem v small
    let W:Seq:=fun n=>(n:Int)^(d+1-k)*a
    have w:Deg W (d+1-k) a:=monomial _ _
    have z:=w.mul t
    rw [show d+1-k+k=d+1 by omega] at z
    have u:=(v.scale b).sub z
    rw [Int.mul_comm b a,Int.sub_self] at u
    obtain ⟨c,r⟩:=u.lower
    obtain ⟨m,Q,mn,qP,rem⟩:=ih c r
    refine ⟨m*b,fun n=> m*W n+Q n,Int.mul_ne_zero mn bn,
      ((Poly.const m).mul w.poly).add qP,?_⟩
    have eq:(fun n=> m*b*f n - (m*W n+Q n)*g n) =
        (fun n=> m*(b*f n-W n*g n) - Q n*g n):=by
      funext n
      rw [Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_assoc]
      rw [Int.sub_sub]
    rw [eq]
    exact rem
theorem least {p:Nat→ Prop} (e:∃ n,p n) :
    ∃ n,p n∧ ∀ i < n,¬ p i:=by
  obtain ⟨m,t⟩:=e
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h:∃ i < m,p i
    · obtain ⟨i,a,b⟩:=h
      exact ih i a b
    · exact ⟨m,t,fun i a b=> h ⟨i,a,b⟩⟩
end Mirror59.Pencil
namespace Mirror59.Pencil
abbrev MS:=Nat→ M
structure MP (X:MS):Prop where
  a:Poly (fun n=>(X n).a)
  b:Poly (fun n=>(X n).b)
  c:Poly (fun n=>(X n).c)
  d:Poly (fun n=>(X n).d)
def dot (U V:M):Int:=U.a*V.a+U.b*V.b+U.c*V.c+U.d*V.d
def minus (U V:M):M:=⟨U.a-V.a,U.b-V.b,U.c-V.c,U.d-V.d⟩
theorem dotScale (u:Int) (A B:M):dot A (scale u B)= u*dot A B:=by
  simp only [dot,scale]
  grind only
variable {X Y Z:MS} {h g:Seq}
namespace MP
theorem const (Q:M):MP (fun _=> Q):=
  ⟨Poly.const _,Poly.const _,Poly.const _,Poly.const _⟩
theorem shift (x:MP X):MP (fun n=> X (n+1)):=
  ⟨x.a.shift,x.b.shift,x.c.shift,x.d.shift⟩
theorem sub (x:MP X) (y:MP Y):MP (fun n=> minus (X n) (Y n)):=
  ⟨x.a.sub y.a,x.b.sub y.b,x.c.sub y.c,x.d.sub y.d⟩
theorem scalar (x:MP X) (f:Poly h):MP (fun n=> scale (h n) (X n)):=
  ⟨f.mul x.a,f.mul x.b,f.mul x.c,f.mul x.d⟩
theorem pairing (x:MP X) (y:MP Y):Poly (fun n=> dot (X n) (Y n)):=
  (((x.a.mul y.a).add (x.b.mul y.b)).add (x.c.mul y.c)).add (x.d.mul y.d)
theorem prod (x:MP X) (y:MP Y):MP (fun n=> mul (X n) (Y n)):=
  ⟨(x.a.mul y.a).add (x.b.mul y.c),(x.a.mul y.b).add (x.b.mul y.d),
   (x.c.mul y.a).add (x.d.mul y.c),(x.c.mul y.b).add (x.d.mul y.d)⟩
theorem adjugate (x:MP X):MP (fun n=> adj (X n)):=by
  refine ⟨x.d,?_,?_,x.a⟩
  · simpa only [Int.neg_one_mul,adj] using (Poly.const (-1)).mul x.b
  · simpa only [Int.neg_one_mul,adj] using (Poly.const (-1)).mul x.c
theorem trace (x:MP X):Poly (fun n=> tr (X n)):=x.a.add x.d
theorem cancel (ph:Poly h) (nh:NZ h) (x:MP X) (y:MP Y)
    (e:∀ n,scale (h n) (X n)= scale (h n) (Y n)):∀ n,X n=Y n:=by
  intro n
  exact ext (ph.cancel nh x.a y.a (fun i=> congrArg M.a (e i)) n)
    (ph.cancel nh x.b y.b (fun i=> congrArg M.b (e i)) n)
    (ph.cancel nh x.c y.c (fun i=> congrArg M.c (e i)) n)
    (ph.cancel nh x.d y.d (fun i=> congrArg M.d (e i)) n)
end MP
theorem Lead.mp {d:Nat} {A:M} (p:Lead X d A):MP X:=
  ⟨p.a.poly,p.b.poly,p.c.poly,p.dd.poly⟩
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {X:MS} {f:Seq}
theorem liftBound {d k:Nat} {a:Int} (t:Deg f d a) (h:d ≤ k):∃ v,Deg f k v:=by
  induction k with
  | zero =>
    rw [show d=0 by omega] at t
    exact ⟨_,t⟩
  | succ k ih =>
    by_cases ds:d=k+1
    · subst d;exact ⟨_,t⟩
    obtain ⟨_,p⟩:=ih (by omega)
    exact ⟨_,p.extend⟩
theorem Lead.drop {d:Nat} {A:M} (t:Lead X (d+1) A) (h:¬nz A) :
    ∃ L,Lead X d L:=by
  unfold nz at h
  have a:=t.a
  have b:=t.b
  have c:=t.c
  have e:=t.dd
  rw [show A.a=0 by omega] at a
  rw [show A.b=0 by omega] at b
  rw [show A.c=0 by omega] at c
  rw [show A.d=0 by omega] at e
  obtain ⟨v,av⟩:=a.lower
  obtain ⟨w,bw⟩:=b.lower
  obtain ⟨u,cu⟩:=c.lower
  obtain ⟨z,dz⟩:=e.lower
  exact ⟨⟨v,w,u,z⟩,av,bw,cu,dz⟩
theorem MP.hasLead (p:MP X) (nzx:∃ n,nz (X n)) :
    ∃ d A,Lead X d A∧ nz A:=by
  obtain ⟨da,a,aa⟩:=p.a
  obtain ⟨db,b,bb⟩:=p.b
  obtain ⟨dc,c,cc⟩:=p.c
  obtain ⟨dd,d,ee⟩:=p.d
  let k:=da+db+dc+dd
  obtain ⟨v,av⟩:=liftBound (k:=k) aa (by omega)
  obtain ⟨w,bw⟩:=liftBound (k:=k) bb (by omega)
  obtain ⟨u,cu⟩:=liftBound (k:=k) cc (by omega)
  obtain ⟨z,dz⟩:=liftBound (k:=k) ee (by omega)
  suffices aux:∀ j L,Lead X j L→ ∃ d A,Lead X d A∧ nz A from
    aux k ⟨v,w,u,z⟩ ⟨av,bw,cu,dz⟩
  intro j
  induction j with
  | zero =>
    intro L q
    obtain ⟨n,t⟩:=nzx
    rw [q.atZero] at t
    exact ⟨_,_,q,t⟩
  | succ j ih =>
    intro L q
    by_cases r:nz L
    · exact ⟨_,_,q,r⟩
    obtain ⟨R,bR⟩:=q.drop r
    exact ih R bR
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {X:MS} {f g:Seq} {d:Nat}
def Span (X:MS) (f:Seq):Prop:=∃ U:MS,MP U∧ ∀ n,dot (U n) (X n)=f n
theorem Span.polynomial (v:Span X f) (p:MP X):Poly f:=by
  obtain ⟨U,m,h⟩:=v
  rw [← funext h]
  exact m.pairing p
theorem generators (X:MS) :
    Span X (fun n=>(X n).a)∧ Span X (fun n=>(X n).b) ∧
    Span X (fun n=>(X n).c)∧ Span X (fun n=>(X n).d):=by
  refine ⟨⟨_,MP.const ⟨1,0,0,0⟩,?_⟩,⟨_,MP.const ⟨0,1,0,0⟩,?_⟩,
    ⟨_,MP.const ⟨0,0,1,0⟩,?_⟩,⟨_,MP.const ⟨0,0,0,1⟩,?_⟩⟩ <;> intro n <;> simp only [dot,Int.one_mul,
        Int.zero_mul,Int.add_zero,Int.zero_add]
theorem Span.subtract (v:Span X f) (w:Span X g) (m:Int)
    {Q:Seq} (u:Poly Q):Span X (fun n=> m*f n-Q n*g n):=by
  obtain ⟨A,s,a⟩:=v
  obtain ⟨B,t,b⟩:=w
  refine ⟨_,(s.scalar (Poly.const m)).sub (t.scalar u),?_⟩
  intro n
  change dot (minus (scale m (A n)) (scale (Q n) (B n))) (X n)= m*f n-Q n*g n
  rw [← a,← b]
  simp only [dot,minus,scale]
  grind only
theorem minimal (p:MP X) (nzx:∃ n,nz (X n)) :
    ∃ d f,Span X f∧ Exact f d∧ ∀ i < d,¬∃ g,Span X g∧ Exact g i:=by
  have e:∃ i g,Span X g∧ Exact g i:=by
    have t:∀ {g},Span X g→ NZ g→ ∃ i g,Span X g∧ Exact g i:=by
      intro g s n
      obtain ⟨i,h⟩:=(s.polynomial p).exactOfNZ n
      exact ⟨i,g,s,h⟩
    obtain ⟨a,b,c,d⟩:=generators X
    obtain ⟨n,h⟩:=nzx
    rcases h with h|h|h|h
    · exact t a ⟨n,h⟩
    · exact t b ⟨n,h⟩
    · exact t c ⟨n,h⟩
    · exact t d ⟨n,h⟩
  obtain ⟨i,⟨g,v,q⟩,r⟩:=least e
  exact ⟨i,g,v,q,r⟩
theorem principal (p:MP X) (v:Span X f) (h:Exact f d)
    (small:∀ i < d,¬∃ g,Span X g∧ Exact g i) (u:Span X g) :
    ∃ (m:Int) (Q:Seq),m≠0∧ Poly Q∧ ∀ n,m*g n=Q n*f n:=by
  obtain ⟨m,Q,nz,t,r⟩:=divide h (u.polynomial p)
  rcases r with z|⟨i,j,e⟩
  · refine ⟨m,Q,nz,t,?_⟩
    intro n
    have a:=z n
    change m*g n-Q n*f n=0 at a
    omega
  · exact False.elim (small i j ⟨_,u.subtract v m t,e⟩)
end Mirror59.Pencil
namespace Mirror59.Pencil
def Primitive (X:MS) (k:Int):Prop:=
  k≠0∧ ∃ U:MS,MP U∧ ∀ n,dot (U n) (X n)=k
variable {X:MS}
theorem Primitive.someNZ {k:Int} (p:Primitive X k):∃ n,nz (X n):=by
  obtain ⟨a,U,_,t⟩:=p
  refine ⟨0,?_⟩
  apply Classical.byContradiction
  intro h
  have z:X 0= diag 0 0:=by
    unfold nz at h
    apply ext <;> simp only [diag] <;> omega
  apply a
  rw [← t 0,z]
  simp only [dot,diag,Int.mul_zero,Int.add_zero]
theorem primitive (p:MP X) (nzx:∃ n,nz (X n)) :
    ∃ (Y:MS) (f:Seq) (k:Int),MP Y∧ Poly f∧ NZ f∧ Primitive Y k ∧
       ∀ n,scale (f n) (Y n)=scale k (X n):=by
  obtain ⟨d,f,s,h,t⟩:=minimal p nzx
  obtain ⟨ea,eb,ec,ed⟩:=generators X
  obtain ⟨a,A,na,pA,x⟩:=principal p s h t ea
  obtain ⟨b,B,nb,pB,y⟩:=principal p s h t eb
  obtain ⟨c,C,nc,pC,z⟩:=principal p s h t ec
  obtain ⟨e,E,ne,pE,w⟩:=principal p s h t ed
  let k:=a*b*c*e
  have kn:k≠0:=Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero na nb) nc) ne
  let Y:MS:=fun n=>⟨b*c*e*A n,a*c*e*B n,a*b*e*C n,a*b*c*E n⟩
  have py:MP Y:=⟨(Poly.const _).mul pA,(Poly.const _).mul pB,
    (Poly.const _).mul pC,(Poly.const _).mul pE⟩
  have eq (n:Nat):scale (f n) (Y n)=scale k (X n):=by
    apply ext <;> simp only [Y,k,scale]
    · have g:=x n;grind only
    · have g:=y n;grind only
    · have g:=z n;grind only
    · have g:=w n;grind only
  obtain ⟨U,pu,u⟩:=s
  refine ⟨Y,f,k,py,h.poly,h.nz,⟨kn,U,pu,?_⟩,eq⟩
  apply h.poly.cancel h.nz (pu.pairing py) (Poly.const k)
  intro n
  change f n*dot (U n) (Y n)=f n*k
  rw [← dotScale,eq,dotScale,u,Int.mul_comm]
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {B C X Y:MS} {g f h:Seq} {k b c:Int}
theorem adjMul (B:M):mul (adj B) B=diag (det B) (det B):=by
  have z:=mulAdj (adj B)
  rw [adjAdj,detAdj] at z
  exact z
theorem prodRight (C X:M) :
    mul (mul X C) (adj C)= scale (det C) X:=by
  rw [mulAssoc,mulAdj,mulByDiag]
theorem prodLeft (B X:M) :
    mul (adj B) (mul B X)= scale (det B) X:=by
  rw [← mulAssoc,adjMul,diagByMul]
theorem fixedRatio (p:MP B) (q:MP C) (m:MP X) (e:Primitive X k)
    (bn:b≠0) (cn:c≠0) (db:∀ n,det (B n)= b) (dc:∀ n,det (C n)= c)
    (pg:Poly g) (ng:NZ g)
    (r:∀ n,scale (g n) (mul (B n) (X (n+1)))= scale (f n) (mul (X n) (C n))) :
    ∃ u v:Int,u≠0∧ v≠0 ∧
       ∀ n,scale v (mul (B n) (X (n+1)))= scale u (mul (X n) (C n)):=by
  obtain ⟨kn,U,pu,t⟩:=e
  let y:Seq:=fun n=> dot (U n) (mul (mul (B n) (X (n+1))) (adj (C n)))
  let z:Seq:=fun n=> dot (U (n+1)) (mul (adj (B n)) (mul (X n) (C n)))
  have yp:Poly y:=pu.pairing ((p.prod m.shift).prod q.adjugate)
  have zp:Poly z:=pu.shift.pairing (p.adjugate.prod (m.prod q))
  have ey (n:Nat):g n* y n= f n*(c*k):=by
    have e:=congrArg (fun A=> dot (U n) (mul A (adj (C n)))) (r n)
    simp only [scaleMul,prodRight,dotScale,dc,t] at e
    exact e
  have ez (n:Nat):g n*(b*k)= f n* z n:=by
    have e:=congrArg (fun A=> dot (U (n+1)) (mul (adj (B n)) A)) (r n)
    simp only [mulScale,prodLeft,dotScale,db,t] at e
    exact e
  have yz:∀ n,y n*z n= b*k*(c*k):=by
    apply pg.cancel ng (yp.mul zp) (Poly.const (b*k*(c*k)))
    intro n
    change g n*(y n*z n)= g n*(b*k*(c*k))
    rw [← Int.mul_assoc,ey,Int.mul_assoc,Int.mul_comm (c*k),← Int.mul_assoc,
      ← ez,Int.mul_assoc]
  obtain ⟨u,un,uy⟩:=yp.unit zp (Int.mul_ne_zero (Int.mul_ne_zero bn kn)
    (Int.mul_ne_zero cn kn)) yz
  refine ⟨u,c*k,un,Int.mul_ne_zero cn kn,?_⟩
  apply MP.cancel pg ng ((p.prod m.shift).scalar (Poly.const (c*k))) ((m.prod q).scalar (Poly.const u))
  intro n
  change scale (g n) (scale (c*k) (mul (B n) (X (n+1)))) =
    scale (g n) (scale u (mul (X n) (C n)))
  rw [scaleScale,scaleScale,← uy n,ey,Int.mul_comm (g n),Int.mul_comm (f n),
    ← scaleScale (c*k) (g n),← scaleScale (c*k) (f n),r]
theorem passPrimitive (e:∀ n,scale (h n) (Y n)= scale k (X n))
    (r:∀ n,scale (g n) (mul (B n) (X (n+1)))= scale (f n) (mul (X n) (C n)))
    (n:Nat) :
    scale (g n*h (n+1)) (mul (B n) (Y (n+1))) =
      scale (f n*h n) (mul (Y n) (C n)):=by
  rw [← scaleScale,← scaleScale,← mulScale,← scaleMul _ (Y n),e,e,
     mulScale,scaleMul,scaleScale,scaleScale,Int.mul_comm (g n),Int.mul_comm (f n),
     ← scaleScale,← scaleScale,r]
end Mirror59.Pencil
namespace Mirror59.Pencil
def Block (B:MS) (b:Int):Prop:=
    b≠0∧(∀ n,det (B n)= b)∧ ∃ d A,0 < d∧ Lead B d A∧ A.a≠0∧ tr A≠0
variable {B C X Y:MS} {g f:Seq} {b c:Int}
theorem Block.mp (b:Block B b):MP B:=by
  obtain ⟨_,_,_,_,_,p,_,_⟩:=b
  exact p.mp
theorem noProjective (p:Block B b) (m:MP X) (w:∃ n,nz (X n))
    (t:∀ n,tr (X n)=0) (pg:Poly g) (ng:NZ g)
    (r:∀ n,scale (g n) (mul (B n) (X (n+1)))= scale (f n) (mul (X n) (B n))) :
    False:=by
  obtain ⟨Y,h,k,q,ph,nh,e,z⟩:=primitive m w
  have ty:∀ n,tr (Y n)=0:=by
    apply ph.cancel0 nh q.trace
    intro n
    have a:=congrArg tr (z n)
    change h n*tr (Y n)=0
    have ts (i:Int) (M:M):tr (scale i M)= i*tr M:=by simp only [tr,scale,Int.mul_add]
    rw [ts,ts,t,Int.mul_zero] at a
    exact a
  obtain ⟨bn,db,d,A,hd,l,an,tn⟩:=p
  obtain ⟨u,v,un,vn,law⟩:=fixedRatio (f:=fun n=> f n*h n) l.mp l.mp q e bn bn db db
    (pg.mul ph.shift) (ng.mul (nh.shift ph) pg ph.shift) (passPrimitive z r)
  obtain ⟨_,L,gL,nzL⟩:=q.hasLead e.someNZ
  exact noTransport hd an tn bn un vn l gL nzL db ty law
theorem leftPoly (x:MP X) (y:MP Y):MP (fun n=> leftU (X n) (Y n)):=by
  simpa only [leftU,add,neg,minus,Int.sub_eq_add_neg] using
    (x.prod y.adjugate).sub (y.prod x.adjugate)
theorem rightPoly (x:MP X) (y:MP Y):MP (fun n=> rightV (X n) (Y n)):=by
  simpa only [rightV,add,neg,minus,Int.sub_eq_add_neg] using
    (y.adjugate.prod x).sub (x.adjugate.prod y)
theorem noPencil (p:Block B b) (q:Block C c) (x:MP X) (y:MP Y)
    (i:∃ n,indep (X n) (Y n)) (pg:Poly g) (ng:NZ g)
    (u v w t:Seq)
    (r:∀ n,scale (g n) (mul (B n) (X (n+1))) =
        lin (u n) (v n) (mul (X n) (C n)) (mul (Y n) (C n)))
    (s:∀ n,scale (g n) (mul (B n) (Y (n+1))) =
        lin (w n) (t n) (mul (X n) (C n)) (mul (Y n) (C n))) :
    False:=by
  obtain ⟨n,h⟩:=i
  have a (j:Nat):=bothTransfers _ _ _ _ _ _ _ _ _ _ _ (r j) (s j)
  let G:Seq:=fun j=>(g j*g j)*b
  let F:Seq:=fun j=>(u j*t j-v j*w j)*det (C j)
  have hG:Poly G:=(pg.mul pg).mul (Poly.const _)
  have nG:NZ G:=by
    obtain ⟨k,l⟩:=ng
    exact ⟨k,Int.mul_ne_zero (Int.mul_ne_zero l l) p.1⟩
  rcases detects h with e|e
  · apply noProjective (f:=F) p (leftPoly x y) ⟨n,e⟩ (fun j=>(traceless _ _).1) hG nG
    intro j
    have z:=(a j).1
    rw [p.2.1] at z
    exact z
  · apply noProjective (f:=F) q (rightPoly x y) ⟨n,e⟩ (fun j=>(traceless _ _).2) hG nG
    intro j
    have z:=(a j).2
    rw [p.2.1] at z
    exact z
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {X B C:MS} {b c u v:Int} {x y g f:Seq}
theorem noColumn (p:Block B b) (px:Poly x) (py:Poly y)
    (w:∃ n,x n≠0∨ y n≠0) (pg:Poly g) (ng:NZ g)
    (r:∀ n,g n*((B n).a*x (n+1)+(B n).b*y (n+1))=f n*x n)
    (s:∀ n,g n*((B n).c*x (n+1)+(B n).d*y (n+1))=f n*y n) :
    False:=by
  have poly:MP (fun n=> nil (x n) (y n)):=by
    refine ⟨?_,px.mul px,?_,py.mul px⟩
    · simpa only [nil,Int.neg_one_mul] using (Poly.const (-1)).mul (px.mul py)
    · simpa only [nil,Int.neg_one_mul] using (Poly.const (-1)).mul (py.mul py)
  obtain ⟨i,t⟩:=w
  obtain ⟨k,l⟩:=ng
  apply noProjective (f:=fun n=> f n*f n) p poly ⟨i,nilNZ _ _ t⟩ (fun n=> nilTrace _ _)
    ((pg.mul pg).mul (Poly.const b)) ⟨k,Int.mul_ne_zero (Int.mul_ne_zero l l) p.1⟩
  intro n
  have z:=nilCleared _ _ _ _ _ _ _ (r n) (s n)
  rw [p.2.1] at z
  exact z
theorem columnConflict (p:Block B b) (px:Poly x) (py:Poly y)
    (w:∃ n,x n≠0∨ y n≠0) (vn:v≠0)
    (e:∀ n,(v*((B n).a*x (n+1)+(B n).b*y (n+1)))*y n =
        (v*((B n).c*x (n+1)+(B n).d*y (n+1)))*x n):False:=by
  obtain ⟨i,t⟩:=w
  rcases t with h|h
  · apply noColumn (f:=fun n=> v*((B n).a*x (n+1)+(B n).b*y (n+1))) p px py
      ⟨i,Or.inl h⟩ ((Poly.const v).mul px) ⟨i,Int.mul_ne_zero vn h⟩
    · intro n;ac_rfl
    · intro n
      rw [e]
      ac_rfl
  · apply noColumn (f:=fun n=> v*((B n).c*x (n+1)+(B n).d*y (n+1))) p px py
      ⟨i,Or.inr h⟩ ((Poly.const v).mul py) ⟨i,Int.mul_ne_zero vn h⟩
    · intro n
      rw [← e]
      ac_rfl
    · intro n;ac_rfl
theorem rankOneConflict (p:Block B b) (x:MP X) (w:∃ n,nz (X n)) (vn:v≠0)
    (e:∀ n,scale v (mul (B n) (X (n+1)))= scale u (mul (X n) (C n)))
    (z:∀ n,det (X n)=0):False:=by
  obtain ⟨i,h⟩:=w
  by_cases g:(X i).a≠0∨(X i).c≠0
  · apply columnConflict p x.a x.c ⟨i,g⟩ vn
    intro n
    have a:=congrArg M.a (e n)
    have c:=congrArg M.c (e n)
    have d:=z n
    simp only [det,scale,mul] at a c d
    rw [a,c]
    grind only
  · have g':(X i).b≠0∨(X i).d≠0:=by unfold nz at h;omega
    apply columnConflict p x.b x.d ⟨i,g'⟩ vn
    intro n
    have a:=congrArg M.b (e n)
    have c:=congrArg M.d (e n)
    have d:=z n
    simp only [det,scale,mul] at a c d
    rw [a,c]
    grind only
theorem scaleDet (t:Int) (A:M):det (scale t A)= t*t*det A:=by
  simp only [scale,det]
  grind only
theorem lineDet (p:Block B b) (dc:∀ n,det (C n)=c)
    (x:MP X) (w:∃ n,nz (X n)) (vn:v≠0)
    (e:∀ n,scale v (mul (B n) (X (n+1)))= scale u (mul (X n) (C n))) :
    det (X 0)≠0∧ v*v*b=u*u*c:=by
  have h:NZ (fun n=> det (X n)):=by
    apply Classical.byContradiction
    intro t
    exact rankOneConflict p x w vn e (fun n=> Classical.byContradiction (fun a=> t ⟨n,a⟩))
  have R (n:Nat):v*v*b*det (X (n+1))= u*u*c*det (X n):=by
    have a:=congrArg det (e n)
    rw [scaleDet,scaleDet,detMul,detMul,p.2.1,dc,Int.mul_comm (det (X n)) c,
      ← Int.mul_assoc,← Int.mul_assoc] at a
    exact a
  have D:Poly (fun n=> det (X n)):=(x.a.mul x.d).sub (x.b.mul x.c)
  obtain ⟨_,a,ha,z⟩:=D.exactOfNZ h
  have S:=(z.shift.scale (v*v*b)).same (z.scale (u*u*c)) R
  have L:=Int.eq_of_mul_eq_mul_right ha S
  have bn:=Int.mul_ne_zero (Int.mul_ne_zero vn vn) p.1
  have d0 (n:Nat):det (X n)= det (X 0):=by
    induction n with
    | zero=> rfl
    | succ n ih =>
      have q:=R n
      rw [← L] at q
      exact (Int.eq_of_mul_eq_mul_left bn q).trans ih
  obtain ⟨j,y⟩:=h
  exact ⟨fun eq=> y ((d0 j).trans eq),L⟩
end Mirror59.Pencil
namespace Mirror59.Pencil.Gauge
def unitTerm (a d:Nat):=((2*d*a:Nat):Int)
theorem leadDigit (a q d t:Nat) :
    Lead (fun n=> digit a q (d*n+t)) 1 (diag (unitTerm a d) 0):=by
  constructor
  · have e:(fun n=>(digit a q (d*n+t)).a) =
        (fun n:Nat=>((2*t+1)*a:Nat)+(n:Int)* unitTerm a d):=by
      funext n
      simp only [digit,unitTerm,Int.natCast_add,Int.natCast_mul]
      grind only
    rw [e];exact .step _ (.const _)
  · exact (Deg.const (q:Int)).extend
  · exact (Deg.const (q:Int)).extend
  · exact (Deg.const 0).extend
theorem leadChain (a q d k:Nat) :
    Lead (fun n=> chain a q (d*n) (k+1)) (k+1) (diag ((unitTerm a d)^(k+1)) 0):=by
  induction k with
  | zero =>
    simp only [chain,Nat.add_zero,Nat.zero_add,diagByMul,Int.pow_one]
    have z (X:M):scale 1 X=X:=by simp only [scale,Int.one_mul]
    simp only [z]
    simpa only [Nat.add_zero] using leadDigit a q d 0
  | succ k ih =>
    have j:=ih.prod (leadDigit a q d (k+1))
    have e (u v:Int):mul (diag u 0) (diag v 0)= diag (u*v) 0:=by simp only [mul,diag,Int.mul_zero,
        Int.add_zero,Int.zero_mul]
    rw [e] at j
    rw [Int.pow_succ]
    exact j
def detStep (q:Nat):Int:=-((q:Int)*(q:Int))
theorem detChain (a q t k:Nat):det (chain a q t k)=(detStep q)^k:=by
  induction k with
  | zero=> simp only [det,chain,diag,Int.mul_one,Int.mul_zero,Int.sub_zero,Int.pow_zero]
  | succ k ih =>
    rw [chain,detMul,ih,Int.pow_succ]
    simp only [digit,det,detStep,Int.mul_zero,Int.zero_sub]
def atBlock (a q d:Nat):MS:=fun n=> chain a q (d*n) d
theorem lambertBlock {a q d:Nat} (ha:0<a) (hq:0<q) (hd:0<d) :
    Block (atBlock a q d) ((detStep q)^d):=by
  have ua:unitTerm a d≠0:=by
    unfold unitTerm
    have h:=Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hd) ha
    omega
  have z:detStep q≠0:=by
    have u:(q:Int)≠0:=by omega
    have t:=Int.mul_ne_zero u u
    unfold detStep
    omega
  refine ⟨Int.pow_ne_zero z,fun n=> detChain _ _ _ _,d,
    diag ((unitTerm a d)^d) 0,hd,?_,Int.pow_ne_zero ua,?_⟩
  · cases d with
    | zero=> omega
    | succ d=> exact leadChain _ _ _ _
  · simp only [tr,diag,Int.add_zero]
    exact Int.pow_ne_zero ua
theorem changeScale {u v b:Int} {q d:Nat}
    (hb:b.natAbs=1) (e:v*v*b=u*u*(detStep q)^d) :
    v=u*(q:Int)^d∨ v= -(u*(q:Int)^d):=by
  have j:=congrArg Int.natAbs e
  rw [Int.natAbs_mul,hb,Nat.mul_one,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_pow] at j
  have h:(detStep q).natAbs=q*q:=by
    rw [detStep,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
  rw [h,Nat.mul_pow] at j
  apply Int.natAbs_eq_natAbs_iff.mp
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  apply (Nat.pow_left_inj (n:=2) (by decide)).mp
  rw [Nat.pow_two,Nat.pow_two,j]
  ac_rfl
end Mirror59.Pencil.Gauge
namespace Mirror59.Pencil
def Line (B C:MS):Prop:=
  ∃ X:MS,MP X∧(∃ n,nz (X n))∧ ∃ g f:Seq,Poly g∧ NZ g ∧
    ∀ n,scale (g n) (mul (B n) (X (n+1)))= scale (f n) (mul (X n) (C n))
def Plane (B C:MS):Prop:=
  ∃ X Y:MS,MP X∧ MP Y∧(∃ n,indep (X n) (Y n)) ∧
    ∃ g u v w t:Seq,Poly g∧ NZ g ∧
    (∀ n,scale (g n) (mul (B n) (X (n+1))) =
      lin (u n) (v n) (mul (X n) (C n)) (mul (Y n) (C n))) ∧
    (∀ n,scale (g n) (mul (B n) (Y (n+1))) =
      lin (w n) (t n) (mul (X n) (C n)) (mul (Y n) (C n)))
namespace Gauge
variable {a q d:Nat} {B:MS} {b:Int}
theorem lineGauge (ha:0 < a) (hq:0 < q) (hd:0 < d)
    (p:Block B b) (hb:b.natAbs=1) (h:Line B (atBlock a q d)) :
    Exists a q d:=by
  let C:=atBlock a q d
  have s:Block C ((detStep q)^d):=lambertBlock ha hq hd
  obtain ⟨X,x,w,g,f,pg,ng,e⟩:=h
  obtain ⟨Y,j,k,y,pj,nj,t,l⟩:=primitive x w
  obtain ⟨u,v,un,vn,r⟩:=fixedRatio (f:=fun n=> f n*j n) p.mp s.mp y t
    p.1 s.1 p.2.1 s.2.1 (pg.mul pj.shift) (ng.mul (nj.shift pj) pg pj.shift)
    (passPrimitive l e)
  obtain ⟨dy,eq⟩:=lineDet p s.2.1 y t.someNZ vn r
  rcases changeScale hb eq with z|z
  · refine ⟨Y,B,dy,?_⟩
    intro n
    apply cancelScale un
    rw [scaleScale,← z]
    exact (r n).symm
  · refine ⟨Y,fun n=> scale (-1) (B n),dy,?_⟩
    intro n
    apply cancelScale un
    change scale u (mul (Y n) (C n)) =
      scale u (scale ((q:Int)^d) (mul (scale (-1) (B n)) (Y (n+1))))
    rw [scaleMul,scaleScale,scaleScale,Int.mul_neg_one,← z]
    exact (r n).symm
theorem bridge (ha:0 < a) (hq:0 < q) (hd:0 < d)
    (p:Block B b) (hb:b.natAbs=1)
    (h:Line B (atBlock a q d)∨ Plane B (atBlock a q d)) :
    ∃ D:Nat,0 < D∧ ∀ n,q^n∣ D*(row a q n).1:=by
  rcases h with l|⟨X,Y,x,y,i,g,u,v,w,t,j,k,r,s⟩
  · exact bounded hq hd (lineGauge ha hq hd p hb l)
  · exact False.elim (noPencil p (lambertBlock ha hq hd) x y i j k u v w t r s)
end Gauge
end Mirror59.Pencil
namespace Mirror59.Pencil
def polar (A V:M):Int:=A.a*V.d-A.b*V.c-A.c*V.b+A.d*V.a
theorem polarScale (u:Int) (A V:M) :
    polar (scale u A) V=u*polar A V:=by simp only [polar,scale];grind only
theorem polarRight (u:Int) (A V:M) :
    polar A (scale u V)=u*polar A V:=by simp only [polar,scale];grind only
theorem polarLin (u v:Int) (A B V:M) :
    polar (lin u v A B) V=u*polar A V+v*polar B V:=by
  simp only [polar,lin,scale,add];grind only
theorem polarSub (A B V:M) :
    polar (minus A B) V=polar A V-polar B V:=by
  simp only [polar,minus];grind only
theorem polarTransfer (B C X V:M) :
    polar (mul (mul B X) (adj C)) V=polar X (mul (mul (adj B) V) C):=by
  simp only [polar,adj,mul]
  grind only
inductive Coord where
  | a | b | c | d
def get:Coord→ M→ Int
  | .a,X=> X.a
  | .b,X=> X.b
  | .c,X=> X.c
  | .d,X=> X.d
theorem coordNZ {X:M} (h:nz X):∃ i,get i X≠0:=by
  rcases h with h|h|h|h
  · exact ⟨.a,h⟩
  · exact ⟨.b,h⟩
  · exact ⟨.c,h⟩
  · exact ⟨.d,h⟩
theorem coordPoly {X:MS} (p:MP X) (i:Coord):Poly (fun n=> get i (X n)):=by
  cases i
  · exact p.a
  · exact p.b
  · exact p.c
  · exact p.d
theorem align {X Y:M} (h:¬indep X Y) (i:Coord) :
    scale (get i X) Y=scale (get i Y) X:=by
  have e:X.a*Y.b=X.b*Y.a∧ X.a*Y.c=X.c*Y.a∧ X.a*Y.d=X.d*Y.a ∧
      X.b*Y.c=X.c*Y.b∧ X.b*Y.d=X.d*Y.b∧ X.c*Y.d=X.d*Y.c:=by
    unfold indep at h
    omega
  cases i <;> apply ext <;> simp only [scale,get] <;>
    first | exact Int.mul_comm _ _ | (rw [Int.mul_comm Y.a];omega) | (rw [Int.mul_comm Y.b];omega) |
      (rw [Int.mul_comm Y.c];omega) | (rw [Int.mul_comm Y.d];omega)
inductive Pair where
  | ab | ac | ad | bc | bd | cd
def fst:Pair→ Coord
  | .ab | .ac | .ad=> .a
  | .bc | .bd=> .b
  | .cd=> .c
def snd:Pair→ Coord
  | .ab=> .b
  | .ac | .bc=> .c
  | .ad | .bd | .cd=> .d
def pivot (i:Pair) (A B:M):=
  get (fst i) A* get (snd i) B - get (snd i) A* get (fst i) B
theorem pivotNZ {X Y:M} (h:indep X Y):∃ i,pivot i X Y≠0:=by
  rcases h with h|h|h|h|h|h
  · exact ⟨.ab,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.ac,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.ad,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.bc,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.bd,by simp only [pivot,get,fst,snd];omega⟩
  · exact ⟨.cd,by simp only [pivot,get,fst,snd];omega⟩
theorem pivotPoly {X Y:MS} (p:MP X) (q:MP Y) (i:Pair) :
    Poly (fun n=> pivot i (X n) (Y n)):=
  ((coordPoly p _).mul (coordPoly q _)).sub ((coordPoly p _).mul (coordPoly q _))
def tri (i:Pair) (j:Coord) (A B C:M):Int:=
  pivot i A B* get j C - pivot i A C* get j B+ pivot i B C* get j A
def cross (A B C:M):M:=
  ⟨tri .ab .c A B C,tri .ab .d A B C,-(tri .ac .d A B C),-(tri .bc .d A B C)⟩
def contraction (i:Pair) (A B C:M):M:=
  minus (scale (pivot i A B) C) (lin (-(pivot i B C)) (pivot i A C) A B)
def support:Pair→ M→ M
  | .ab,X=>⟨0,0,X.a,X.b⟩
  | .ac,X=>⟨0,-X.a,0,-X.c⟩
  | .ad,X=>⟨0,-X.b,X.c,0⟩
  | .bc,X=>⟨X.a,0,0,-X.d⟩
  | .bd,X=>⟨X.b,0,X.d,0⟩
  | .cd,X=>⟨-X.c,-X.d,0,0⟩
theorem support_ab (A B C:M) :
    contraction .ab A B C= support .ab (cross A B C):=by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only
theorem support_ac (A B C:M) :
    contraction .ac A B C= support .ac (cross A B C):=by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only
theorem support_ad (A B C:M) :
    contraction .ad A B C= support .ad (cross A B C):=by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only
theorem support_bc (A B C:M) :
    contraction .bc A B C= support .bc (cross A B C):=by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only
theorem support_bd (A B C:M) :
    contraction .bd A B C= support .bd (cross A B C):=by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only
theorem support_cd (A B C:M) :
    contraction .cd A B C= support .cd (cross A B C):=by
  apply ext <;> simp only [contraction,support,cross,tri,pivot,lin,add,scale,
    get,fst,snd,minus] <;> grind only
theorem expand (i:Pair) (A B C:M) :
    contraction i A B C= support i (cross A B C):=by
  cases i
  · exact support_ab _ _ _
  · exact support_ac _ _ _
  · exact support_ad _ _ _
  · exact support_bc _ _ _
  · exact support_bd _ _ _
  · exact support_cd _ _ _
theorem annihilateB (A B C:M):polar B (cross A B C)=0:=by
  simp only [polar,cross,tri,pivot,fst,snd,get]
  grind only
theorem annihilateC (A B C:M):polar C (cross A B C)=0:=by
  simp only [polar,cross,tri,pivot,fst,snd,get]
  grind only
end Mirror59.Pencil
namespace Mirror59.Pencil
theorem crossParallel {A B C V:M}
    (a:polar A V=0) (b:polar B V=0) (c:polar C V=0) :
    ¬ indep V (cross A B C):=by
  have v (i:Pair):polar (support i (cross A B C)) V=0:=by
    rw [← expand,contraction,polarSub,polarScale,polarLin,c,b,a]
    simp only [Int.mul_zero,Int.add_zero,Int.sub_self]
  generalize cross A B C= X at v ⊢
  have m:=v .ab
  have n:=v .ac
  have o:=v .ad
  have p:=v .bc
  have q:=v .bd
  have r:=v .cd
  simp only [support,polar] at m n o p q r
  unfold indep
  grind only
theorem commonKernel {A B C D V:M} (nzv:nz V)
    (a:polar A V=0) (b:polar B V=0) (c:polar C V=0) (d:polar D V=0) :
    polar D (cross A B C)=0:=by
  obtain ⟨i,t⟩:=coordNZ nzv
  have e:=congrArg (polar D) (align (crossParallel a b c) i)
  rw [polarRight,polarRight,d,Int.mul_zero] at e
  exact Int.eq_of_mul_eq_mul_left t (e.trans (Int.mul_zero _).symm)
theorem singularRelation (i:Pair) {A B C:M} (z:¬nz (cross A B C)) :
    scale (pivot i A B) C= lin (-(pivot i B C)) (pivot i A C) A B:=by
  have w:cross A B C= diag 0 0:=by
    unfold nz at z
    apply ext <;> simp only [diag] <;> omega
  have h:=expand i A B C
  rw [w] at h
  have d:support i (diag 0 0)= diag 0 0:=by
    cases i <;> simp only [support,diag,Int.neg_zero]
  rw [d] at h
  have zz:∀ X Y,minus X Y= diag 0 0→ X=Y:=by
    intro X Y r
    have a:=congrArg M.a r
    have b:=congrArg M.b r
    have c:=congrArg M.c r
    have t:=congrArg M.d r
    simp only [minus,diag] at a b c t
    apply ext <;> omega
  exact zz _ _ h
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {f g:Seq} {k d e r:Nat} {X Y Z B C:MS}
def Cap (f:Seq) (d:Nat):=∃ a,Deg f d a
def Bound (X:MS) (d:Nat):=∃ A,Lead X d A
theorem Cap.add (p:Cap f d) (q:Cap g d):Cap (fun n=> f n+g n) d:=by
  obtain ⟨_,s⟩:=p
  obtain ⟨_,t⟩:=q
  exact ⟨_,s.add t⟩
theorem Cap.sub (p:Cap f d) (q:Cap g d):Cap (fun n=> f n-g n) d:=by
  obtain ⟨_,s⟩:=p
  obtain ⟨_,t⟩:=q
  exact ⟨_,s.sub t⟩
theorem Cap.mul (p:Cap f d) (q:Cap g e):Cap (fun n=> f n*g n) (d+e):=by
  obtain ⟨_,s⟩:=p
  obtain ⟨_,t⟩:=q
  exact ⟨_,s.mul t⟩
theorem Cap.neg (p:Cap f d):Cap (fun n=> -f n) d:=by
  obtain ⟨a,s⟩:=p
  exact ⟨(-1)*a,by simpa only [Int.neg_one_mul] using s.scale (-1)⟩
theorem Cap.grow (p:Cap f d) (h:d≤e):Cap f e:=by
  obtain ⟨_,s⟩:=p
  exact liftBound s h
theorem Cap.initial (p:Cap f d) (h:∀ n ≤ d,f n=0) :
    ∀ n,f n=0:=by
  induction d generalizing f with
  | zero =>
    obtain ⟨v,s⟩:=p
    intro n
    exact (s.atZero n).trans ((s.atZero 0).symm.trans (h 0 (Nat.le_refl _)))
  | succ d ih =>
    obtain ⟨a,t⟩:=p
    cases t with
    | @step f d a v s =>
      have z:=h 0 (by omega)
      simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at z
      subst v
      have w:∀ n,f (n+1)=0:=by
        apply ih (f:=fun n=> f (n+1)) ⟨_,s.shift⟩
        intro n hn
        have u:=h (n+1) (by omega)
        change 0+((n+1:Nat):Int)*f (n+1)=0 at u
        rw [Int.zero_add] at u
        apply Int.eq_of_mul_eq_mul_left (show ((n+1:Nat):Int)≠0 by omega)
        rw [u,Int.mul_zero]
      intro n
      cases n with
      | zero=> simp only [Int.cast_ofNat_Int,Int.zero_mul,Int.add_zero]
      | succ n=> simp only [Int.natCast_add,Int.cast_ofNat_Int,w,Int.mul_zero,Int.add_zero]
theorem boundOfCols (a:Cap (fun n=>(X n).a) d) (b:Cap (fun n=>(X n).b) d)
    (c:Cap (fun n=>(X n).c) d) (e:Cap (fun n=>(X n).d) d):Bound X d:=by
  obtain ⟨v,h⟩:=a
  obtain ⟨w,g⟩:=b
  obtain ⟨y,j⟩:=c
  obtain ⟨z,l⟩:=e
  exact ⟨⟨v,w,y,z⟩,h,g,j,l⟩
theorem Bound.get (p:Bound X d) (i:Coord):Cap (fun n=> get i (X n)) d:=by
  obtain ⟨_,f⟩:=p
  cases i
  · exact ⟨_,f.a⟩
  · exact ⟨_,f.b⟩
  · exact ⟨_,f.c⟩
  · exact ⟨_,f.dd⟩
theorem Bound.mp (p:Bound X d):MP X:=by
  obtain ⟨_,f⟩:=p
  exact f.mp
theorem Bound.grow (p:Bound X d) (h:d ≤ e):Bound X e:=
  boundOfCols ((p.get .a).grow h) ((p.get .b).grow h) ((p.get .c).grow h) ((p.get .d).grow h)
theorem Bound.prod (p:Bound X d) (q:Bound Y e) :
    Bound (fun n=> mul (X n) (Y n)) (d+e):=by
  obtain ⟨_,s⟩:=p
  obtain ⟨_,t⟩:=q
  exact ⟨_,s.prod t⟩
theorem Bound.shift (p:Bound X d):Bound (fun n=> X (n+1)) d:=by
  obtain ⟨_,s⟩:=p
  exact ⟨_,s.shift⟩
theorem Bound.adjugate (p:Bound X d):Bound (fun n=> adj (X n)) d:=
  boundOfCols (p.get .d) (p.get .b).neg (p.get .c).neg (p.get .a)
theorem capPivot (i:Pair) (p:Bound X d) (q:Bound Y e) :
    Cap (fun n=> pivot i (X n) (Y n)) (d+e):=
  ((p.get (fst i)).mul (q.get (snd i))).sub ((p.get (snd i)).mul (q.get (fst i)))
theorem capTri (i:Pair) (j:Coord) (p:Bound X d) (q:Bound Y e) (u:Bound Z k) :
    Cap (fun n=> tri i j (X n) (Y n) (Z n)) (d+e+k):=
  (((capPivot i p q).mul (u.get j)).sub
    (((capPivot i p u).mul (q.get j)).grow (by omega))).add
    (((capPivot i q u).mul (p.get j)).grow (by omega))
def wedge (X Y Z:MS):MS:=fun n=> cross (X n) (Y n) (Z n)
theorem boundWedge (p:Bound X d) (q:Bound Y e) (u:Bound Z k) :
    Bound (wedge X Y Z) (d+e+k):=
  boundOfCols (capTri .ab .c p q u) (capTri .ab .d p q u)
    (capTri .ac .d p q u).neg (capTri .bc .d p q u).neg
theorem capPolar (p:Bound X d) (q:Bound Y e) :
    Cap (fun n=> polar (X n) (Y n)) (d+e):=
  ((((p.get .a).mul (q.get .d)).sub ((p.get .b).mul (q.get .c))).sub
    ((p.get .c).mul (q.get .b))).add ((p.get .d).mul (q.get .a))
def roll (B C X:MS):MS:=fun n=> mul (mul (B n) (X (n+1))) (adj (C n))
theorem boundRoll (p:Bound B d) (q:Bound C d) (x:Bound X k) :
    Bound (roll B C X) (k+2*d):=
  ((p.prod x.shift).prod q.adjugate).grow (by omega)
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {B C X:MS} {b c:Int}
theorem mulLin (u v:Int) (X Y Z:M) :
    mul (lin u v X Y) Z= lin u v (mul X Z) (mul Y Z):=by
  apply ext <;> simp only [lin,add,scale,mul] <;> grind only
theorem unroll (c:Int) (dc:∀ n,det (C n)=c) (B X:MS) (n:Nat) :
    mul (roll B C X n) (C n)= scale c (mul (B n) (X (n+1))):=by
  rw [roll,mulAssoc,adjMul,dc,mulByDiag]
theorem lineOne (q:Block C c) (x:MP X) (w:∃ n,nz (X n))
    (r:¬∃ n,indep (X n) (roll B C X n)):Line B C:=by
  obtain ⟨n,t⟩:=w
  obtain ⟨i,e⟩:=coordNZ t
  let Y:=roll B C X
  refine ⟨X,x,⟨n,t⟩,fun j=> get i (X j)*c,fun j=> get i (Y j),
    (coordPoly x i).mul (Poly.const c),⟨n,Int.mul_ne_zero e q.1⟩,?_⟩
  intro j
  have a:=align (X:=X j) (Y:=Y j) (fun g=> r ⟨j,g⟩) i
  have z:=congrArg (fun U=> mul U (C j)) a
  change mul (scale (get i (X j)) (roll B C X j)) (C j) =
    mul (scale (get i (Y j)) (X j)) (C j) at z
  rw [scaleMul,scaleMul,unroll _ q.2.1,scaleScale] at z
  exact z
theorem rollMP (b:MP B) (c:MP C) (x:MP X):MP (roll B C X):=
  (b.prod x.shift).prod c.adjugate
theorem planeTwo (p:Block B b) (q:Block C c) (x:MP X)
    (r:∃ n,indep (X n) (roll B C X n))
    (z:¬∃ n,nz (wedge X (roll B C X) (roll B C (roll B C X)) n)):Plane B C:=by
  let Y:=roll B C X
  let Z:=roll B C Y
  have y:MP Y:=rollMP p.mp q.mp x
  obtain ⟨n,a⟩:=r
  obtain ⟨i,t⟩:=pivotNZ a
  let f:Seq:=fun j=> pivot i (X j) (Y j)
  refine ⟨X,Y,x,y,⟨n,a⟩,fun j=> f j*c,fun _=>0,f,fun j=> -(pivot i (Y j) (Z j)),
    fun j=> pivot i (X j) (Z j),(pivotPoly x y i).mul (Poly.const c),
    ⟨n,Int.mul_ne_zero t q.1⟩,?_,?_⟩
  · intro j
    change scale (f j*c) (mul (B j) (X (j+1))) =
      lin 0 (f j) (mul (X j) (C j)) (mul (roll B C X j) (C j))
    rw [unroll _ q.2.1,← scaleScale]
    simp only [scale,lin,add,Int.zero_mul,Int.zero_add]
  · intro j
    have a:=singularRelation i (A:=X j) (B:=Y j) (C:=Z j) (fun h=> z ⟨j,h⟩)
    have g:=congrArg (fun U=> mul U (C j)) a
    change mul (scale (f j) (roll B C Y j)) (C j) =
      mul (lin (-(pivot i (Y j) (Z j))) (pivot i (X j) (Z j)) (X j) (Y j)) (C j) at g
    rw [scaleMul,unroll _ q.2.1,scaleScale,mulLin] at g
    exact g
def pull (B C X:MS):MS:=fun n=> mul (mul (adj (B n)) (X n)) (C n)
theorem pullNZ (p:Block B b) (q:Block C c) {n:Nat} (w:nz (X n)) :
    nz (pull B C X n):=by
  apply Classical.byContradiction
  intro h
  have z:pull B C X n= diag 0 0:=by
    unfold nz at h
    apply ext <;> simp only [diag] <;> omega
  have t:=congrArg (fun U=> mul (B n) (mul U (adj (C n)))) z
  change mul (B n) (mul (mul (mul (adj (B n)) (X n)) (C n)) (adj (C n))) =
    mul (B n) (mul (diag 0 0) (adj (C n))) at t
  rw [prodRight,mulScale,← mulAssoc,mulAdj,diagByMul,p.2.1,q.2.1] at t
  have g:scale c (scale b (X n))= scale c (scale b (diag 0 0)):=by
    simpa only [diag,mul,scale,Int.zero_mul,Int.mul_zero,Int.add_zero] using t
  have u:=cancelScale p.1 (cancelScale q.1 g)
  rw [u] at w
  simp only [nz,diag,ne_eq,not_true_eq_false,or_self] at w
theorem lineThree (p:Block B b) (q:Block C c)
    (v:MP (wedge X (roll B C X) (roll B C (roll B C X))))
    (r:∃ n,nz (wedge X (roll B C X) (roll B C (roll B C X)) n))
    (z:∀ n,polar (roll B C (roll B C (roll B C X)) n)
        (wedge X (roll B C X) (roll B C (roll B C X)) n)=0):Line B C:=by
  let Y:=roll B C X
  let Z:=roll B C Y
  let U:=wedge X Y Z
  let V:=pull B C U
  have y:MP V:=(p.mp.adjugate.prod v).prod q.mp
  obtain ⟨n,u⟩:=r
  obtain ⟨i,t⟩:=coordNZ (pullNZ (X:=U) p q u)
  refine ⟨U,v,⟨n,u⟩,fun j=> get i (V j),fun j=> get i (U (j+1))*b,
    coordPoly y _,⟨n,t⟩,?_⟩
  intro j
  have a:polar (X (j+1)) (V j)=0:=
    (polarTransfer (B j) (C j) (X (j+1)) (U j)).symm.trans
      (annihilateB (X j) (Y j) (Z j))
  have e:polar (Y (j+1)) (V j)=0:=
    (polarTransfer (B j) (C j) (Y (j+1)) (U j)).symm.trans
      (annihilateC (X j) (Y j) (Z j))
  have g:polar (Z (j+1)) (V j)=0:=
    (polarTransfer (B j) (C j) (Z (j+1)) (U j)).symm.trans (z j)
  have h:=align (crossParallel a e g) i
  have d:=congrArg (fun W=> mul (B j) W) h
  change mul (B j) (scale (get i (V j)) (U (j+1))) =
    mul (B j) (scale (get i (U (j+1))) (mul (mul (adj (B j)) (U j)) (C j))) at d
  rw [mulScale,mulScale,← mulAssoc,← mulAssoc,mulAdj,diagByMul,scaleMul,p.2.1,scaleScale] at d
  exact d
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {B C X T:MS} {b c:Int} {d k N:Nat}
def Vanishes (T X:MS) (N:Nat):Prop:=∀ n ≤ N,polar (X n) (T n)=0
def Transit (B C T:MS):Prop:=∀ n,mul (B n) (T (n+1))= mul (T n) (C n)
theorem Vanishes.next (r:Transit B C T) (e:Vanishes T X (N+1)) :
    Vanishes T (roll B C X) N:=by
  intro n hn
  rw [roll,polarTransfer,mulAssoc,← r n,prodLeft,polarRight,e (n+1) (by omega),Int.mul_zero]
theorem extractSpace (p:Block B b) (q:Block C c) (bb:Bound B d) (bc:Bound C d)
    (t:∀ n,nz (T n)) (r:Transit B C T)
    (x:Bound X k) (w:∃ n,nz (X n)) (u:Vanishes T X (4*k+6*(2*d)+3)) :
    Line B C∨ Plane B C:=by
  let Y:=roll B C X
  let Z:=roll B C Y
  let W:=roll B C Z
  let U:=wedge X Y Z
  have y:Bound Y (k+2*d):=boundRoll bb bc x
  have z:Bound Z (k+2*d+2*d):=boundRoll bb bc y
  have rW:=boundRoll bb bc z
  have s:=boundWedge x y z
  have v:Cap (fun n=> polar (W n) (U n)) (4*k+6*(2*d)):=
    (capPolar rW s).grow (by omega)
  have l:Vanishes T Y (4*k+6*(2*d)+2):=Vanishes.next r u
  have m:Vanishes T Z (4*k+6*(2*d)+1):=Vanishes.next r l
  have o:Vanishes T W (4*k+6*(2*d)):=Vanishes.next r m
  have all:∀ n,polar (W n) (U n)=0:=by
    apply v.initial
    intro n hn
    exact commonKernel (t n) (u n (by omega)) (l n (by omega)) (m n (by omega)) (o n hn)
  by_cases j:∃ n,nz (U n)
  · exact Or.inl (lineThree p q s.mp j all)
  by_cases h:∃ n,indep (X n) (Y n)
  · exact Or.inr (planeTwo p q x.mp h j)
  exact Or.inl (lineOne q x.mp w h)
end Mirror59.Pencil
namespace Mirror59.Pencil
abbrev Axis:=Fin 4
def value (X:M) (i:Axis):Int:=
  if i=0 then X.a else if i=1 then X.b else if i=2 then X.c else X.d
def vector (T:MS):Symbol.Data Axis:=fun n=> value (T n)
def elem (i:Axis):M:=
  ⟨Symbol.unit i 0,Symbol.unit i 1,Symbol.unit i 2,Symbol.unit i 3⟩
def dual (i:Axis):M:=
  ⟨Symbol.unit i 3,-Symbol.unit i 2,-Symbol.unit i 1,Symbol.unit i 0⟩
theorem axisCases (i:Axis):i=0∨ i=1∨ i=2∨ i=3:=
  (by decide:∀ i:Fin 4,i=0∨ i=1∨ i=2∨ i=3) i
theorem valueElem (i j:Axis):value (elem i) j= Symbol.unit i j:=by
  rcases axisCases j with rfl|rfl|rfl|rfl <;> simp only [value,Fin.isValue,↓reduceIte,elem,
      Fin.one_eq_zero_iff,Nat.reduceEqDiff,Fin.reduceEq]
theorem polarDual (i:Axis) (X:M):polar (dual i) X= value X i:=by
  rcases axisCases i with rfl|rfl|rfl|rfl <;> simp only [polar,dual,Symbol.unit,Fin.isValue,
      Fin.reduceEq,↓reduceIte,Int.neg_zero,Fin.one_eq_zero_iff,Nat.reduceEqDiff,Int.zero_mul,
      Int.sub_self,Int.one_mul,Int.zero_add,value,Int.reduceNeg,Fin.zero_eq_one_iff,Int.neg_one_mul,
      Int.sub_neg,Int.add_zero,Int.sub_zero]
def falling (k n:Nat):Int:=(fact k:Int)*(choose n k:Int)
theorem fallingStep (k n:Nat) :
    falling (k+1) n= falling k n*((n:Int)-k):=by
  have j:((k:Int)+1)*(choose n (k+1):Int) =
      (choose n k:Int)*((n:Int)-k):=by
    rw [Int.mul_comm (choose n k:Int),Int.sub_mul]
    have t:=Symbol.chooseMul n k
    omega
  simp only [falling,fact,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  rw [Int.mul_assoc,j,Int.mul_assoc]
theorem fallingDeg (k:Nat):Deg (falling k) k 1:=by
  induction k with
  | zero =>
    have e:falling 0= fun _=>1:=by funext n;simp only [falling,fact,Int.cast_ofNat_Int,choose,
        Int.mul_one]
    rw [e]
    exact .const _
  | succ k ih =>
    have u:Deg (fun n=>(n:Int) - k) 1 1:=by
      have x:=Deg.step (-(k:Int)) (Deg.const 1)
      simpa only [Int.mul_one,Int.sub_eq_add_neg,Int.add_comm] using x
    have g:=ih.mul u
    rw [Int.mul_one] at g
    rw [funext (fallingStep k)]
    exact g
variable {Y X T:MS} {k j r:Nat} {A R:M} {i:Axis} {f g:Seq}
theorem Lead.sub (h:Lead X k A) (q:Lead Y k R) :
    Lead (fun n=> minus (X n) (Y n)) k (minus A R):=
  ⟨h.a.sub q.a,h.b.sub q.b,h.c.sub q.c,h.dd.sub q.dd⟩
theorem scaling (a:Int) (f:Seq) (h:Deg f k a) (Z:M) :
    Lead (fun n=> scale (f n) Z) k (scale a Z):=by
  have l (b:Int):Deg (fun n=> f n*b) k (a*b):=h.mul (Deg.const b)
  exact ⟨l _,l _,l _,l _⟩
theorem zeroLead (k:Nat):Lead (fun _=> diag 0 0) k (diag 0 0):=by
  have z:Deg (fun _=>0) k 0:=by
    induction k with
    | zero=> exact .const _
    | succ k ih=> exact ih.extend
  exact ⟨z,z,z,z⟩
def liftCol (j:Nat) (i:Axis):MS:=fun n=> scale (falling j n) (dual i)
theorem liftTop (j:Nat) (i:Axis):Lead (liftCol j i) j (dual i):=by
  have t:=scaling 1 (falling j) (fallingDeg j) (dual i)
  have e:scale 1 (dual i)= dual i:=by simp only [scale,Int.one_mul]
  rw [e] at t
  exact t
theorem liftLow (h:j < k) (i:Axis):Lead (liftCol j i) k (diag 0 0):=by
  have t:=fallingDeg j
  have u:Deg (falling j) k 0:=by
    cases k with
    | zero=> omega
    | succ k =>
      obtain ⟨_,p⟩:=liftBound t (show j≤k by omega)
      exact p.extend
  have v:=scaling 0 (falling j) u (dual i)
  have z:scale 0 (dual i)= diag 0 0:=by simp only [scale,Int.zero_mul,diag]
  rw [z] at v
  exact v
theorem liftEval (T:MS) (j:Nat) (i:Axis) (n:Nat) :
    polar (liftCol j i n) (T n) =
      (fact j:Int)*((choose n j:Int)*vector T n i):=by
  rw [liftCol,polarScale,polarDual,falling,Int.mul_assoc]
  rfl
def Representation (T:MS) (k:Nat) (i:Axis) (f:Seq):Prop:=
  ∃ (X:MS) (A:M),Lead X k A∧ polar A (elem i)=0 ∧
    ∀ n,polar (X n) (T n)=(fact k:Int)*f n
theorem Representation.scaleBy (s:Int) (a:Representation T k i f) :
    Representation T k i (fun n=> s*f n):=by
  obtain ⟨X,A,p,u,v⟩:=a
  refine ⟨_,_,p.scalar s,?_,?_⟩
  · rw [polarScale,u,Int.mul_zero]
  · intro n
    change polar (scale s (X n)) (T n)=(fact k:Int)*(s*f n)
    rw [polarScale,v];ac_rfl
theorem Representation.plus (a:Representation T k i f) (b:Representation T k i g) :
    Representation T k i (fun n=> f n+g n):=by
  obtain ⟨X,A,p,u,v⟩:=a
  obtain ⟨Y,R,q,w,z⟩:=b
  refine ⟨_,_,p.sub (q.scalar (-1)),?_,?_⟩
  · rw [polarSub,polarScale,u,w,Int.mul_zero,Int.sub_self]
  · intro n
    change polar (minus (X n) (scale (-1) (Y n))) (T n)= _
    rw [polarSub,polarScale,v,z,Int.neg_one_mul,Int.mul_add];omega
theorem repLow (a:Symbol.Low (vector T) k f):Representation T k i f:=by
  induction a with
  | zero =>
    refine ⟨_,_,zeroLead k,?_,?_⟩
    · simp only [polar,diag,Int.zero_mul,Int.sub_self,Int.add_zero]
    · intro n;simp only [polar,diag,Int.zero_mul,Int.sub_self,Int.add_zero,Int.mul_zero]
  | @gen v j lt =>
    let s:=(seg j (k-j):Int)
    have o:(fact k:Int)=(fact j:Int)*s:=by
      have d:=splitSeg j (k-j)
      rw [show j+(k-j)=k by omega] at d
      rw [d,Int.natCast_mul]
    refine ⟨_,_,(liftLow lt v).scalar s,?_,?_⟩
    · simp only [polar,scale,diag,Int.mul_zero,Int.zero_mul,Int.sub_self,Int.add_zero]
    · intro n
      change polar (scale s (liftCol j v n)) (T n)=(fact k:Int)*((choose n j:Int)*vector T n v)
      rw [polarScale,liftEval,o]
      ac_rfl
  | plus _ _ h g=> exact h.plus g
  | scale c _ h=> exact h.scaleBy c
theorem repOther (a:Symbol.Other (vector T) k i f):Representation T k i f:=by
  induction a with
  | low h=> exact repLow h
  | same j ne =>
    refine ⟨_,_,liftTop k j,?_,liftEval T k j⟩
    rw [polarDual,valueElem]
    exact if_neg ne
  | plus _ _ h g=> exact h.plus g
  | scale c _ h=> exact h.scaleBy c
theorem Lead.nonzero (p:Lead X k A) (ne:polar A (elem i)≠0) :
    ∃ n,nz (X n):=by
  apply Classical.byContradiction
  intro zero
  have h (n:Nat):X n= diag 0 0:=by
    have t:¬ nz (X n):=fun g=> zero ⟨n,g⟩
    unfold nz at t
    apply ext <;> simp only [diag] <;> omega
  have e:=p.same (zeroLead k) h
  rw [e] at ne
  simp only [polar,diag,Int.zero_mul,Int.sub_self,Int.add_zero,ne_eq,not_true_eq_false] at ne
theorem binomialToPolynomial {L N:Nat} (a:Symbol.BinomialRelation (vector T) L N) :
    ∃ X:MS,Bound X L∧(∃ n,nz (X n))∧ Vanishes T X N:=by
  obtain ⟨k,i,c,z,kl,nc,oth,e⟩:=a
  obtain ⟨Y,A,q,u,v⟩:=repOther oth
  have l:=((liftTop k i).scalar c).sub q
  have m:polar (minus (scale c (dual i)) A) (elem i)≠0:=by
    rw [polarSub,polarScale,polarDual,valueElem,u]
    simpa only [Symbol.unit,↓reduceIte,Int.mul_one,Int.sub_zero,ne_eq] using nc
  refine ⟨_,Bound.grow ⟨_,l⟩ kl,l.nonzero m,?_⟩
  intro n hn
  change polar (minus (scale c (liftCol k i n)) (Y n)) (T n)=0
  rw [polarSub,polarScale,liftEval,v,← e n hn,Symbol.raw]
  rw [Int.mul_left_comm c (fact k:Int),Int.sub_self]
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {a q d L:Nat} {B T:MS} {b:Int}
theorem lambertBound (a q d:Nat) (hd:0<d) :
    Bound (Gauge.atBlock a q d) d:=by
  cases d with
  | zero=> omega
  | succ d=> exact ⟨_,Gauge.leadChain a q _ d⟩
theorem finiteBridge
    (ha:0<a) (hq:0<q) (hd:0<d) (pb:Block B b) (hb:b.natAbs=1)
    (bb:Bound B d) (nzT:∀ n,nz (T n)) (move:Transit B (Gauge.atBlock a q d) T)
    (rel:Symbol.BinomialRelation (vector T) L (4*L+6*(2*d)+3)) :
    ∃ D:Nat,0 < D∧ ∀ n,q^n∣ D*(row a q n).1:=by
  obtain ⟨X,x,w,u⟩:=binomialToPolynomial rel
  have space:=extractSpace pb (Gauge.lambertBlock ha hq hd) bb
    (lambertBound a q d hd) nzT move x w u
  exact Gauge.bridge ha hq hd pb hb space
theorem integralOfComparison {A:Nat}
    (ha:0<a) (hq:0<q) (hd:0<d) (cop:Nat.Coprime a q)
    (pb:Block B b) (hb:b.natAbs=1) (bb:Bound B d) (nzT:∀ n,nz (T n))
    (move:Transit B (Gauge.atBlock a q d) T)
    (hA:0<A) (growth:∀ n i,(vector T n i).natAbs ≤ A^(n+1))
    (U:Axis→ Symbol.Poly Axis (2*d))
    (recurrence:∀ n i,vector T (n+1) i=(U i).val n (vector T n))
    (i:Axis) (leading:∀ j,0 < j →
      (Symbol.topPower U j i).val (Symbol.unit i)≠0) :
    q=1:=by
  obtain ⟨L,obs⟩:=Symbol.interpolate hA (show 0 < 2*d by omega) growth U recurrence i leading
  obtain ⟨D,pos,bd⟩:=finiteBridge ha hq hd pb hb bb nzT move obs
  exact rigidity (B:=D) hq cop (fun n=>⟨D,pos,Nat.le_refl _,bd n⟩)
end Mirror59.Pencil
namespace Mirror59.Pencil
abbrev Horner:=Symbol.Poly Axis
variable {k d:Nat} {f:Seq} {a:Int}
theorem termForm (h:Deg f k a) (j:Axis) :
    ∃ P:Horner k,(∀ n x,P.val n x= f n*x j)∧(∀ x,P.top.val x= a*x j):=by
  induction h with
  | const b=> exact ⟨.base (.scale b (.proj j)),fun _ _=> rfl,fun _=> rfl⟩
  | step b _ ih =>
    obtain ⟨P,p,q⟩:=ih
    refine ⟨.step P (.scale b (.proj j)),?_,q⟩
    intro n x
    simp only [Symbol.Poly.val,Symbol.Lin.val,p,Int.add_mul,Int.mul_assoc]
    rw [Int.add_comm]
theorem sumForm (P Q:Horner k) :
    ∃ R:Horner k,(∀ n x,R.val n x=P.val n x+ Q.val n x) ∧
      (∀ x,R.top.val x=P.top.val x+ Q.top.val x):=by
  induction P with
  | base u =>
    cases Q with
    | base v=> exact ⟨.base (.plus u v),fun _ _=> rfl,fun _=> rfl⟩
  | step P u ih =>
    cases Q with
    | step Q v =>
      obtain ⟨R,w,t⟩:=ih Q
      refine ⟨.step R (.plus u v),?_,t⟩
      intro n x
      simp only [Symbol.Poly.val,Symbol.Lin.val,w,Int.mul_add]
      omega
def act (b:Int) (D C X:M):M:=scale b (mul (mul D X) C)
theorem actComponents (b:Int) (D C X:M) (i:Axis) :
    value (act b D C (elem 0)) i* value X 0 +
    value (act b D C (elem 1)) i* value X 1 +
    value (act b D C (elem 2)) i* value X 2 +
    value (act b D C (elem 3)) i* value X 3 =
    value (act b D C X) i:=by
  rcases axisCases i with rfl|rfl|rfl|rfl <;>
    simp only [value,Fin.isValue,↓reduceIte,act,scale,mul,elem,Symbol.unit,Fin.one_eq_zero_iff,
        Nat.reduceEqDiff,Fin.reduceEq,Int.mul_one,Int.mul_zero,Int.add_zero,Int.zero_mul,
        Fin.zero_eq_one_iff,Int.zero_add] <;> grind only
theorem Lead.coord {X:MS} {A:M} (p:Lead X d A) (i:Axis) :
    Deg (fun n=> value (X n) i) d (value A i):=by
  rcases axisCases i with rfl|rfl|rfl|rfl
  · exact p.a
  · exact p.b
  · exact p.c
  · exact p.dd
theorem hornerWitness {B C:MS} {D F:M} (b:Int)
    (p:Lead B d D) (q:Lead C d F) :
    ∃ U:Axis→ Horner (2*d),
      (∀ i n X,(U i).val n (value X)= value (act b (B n) (C n) X) i) ∧
      (∀ i X,(U i).top.val (value X)= value (act b D F X) i):=by
  have witness (i j:Axis) :
      ∃ P:Horner (2*d),
        (∀ n x,P.val n x= value (act b (B n) (C n) (elem j)) i*x j) ∧
        (∀ x,P.top.val x= value (act b D F (elem j)) i*x j):=by
    have c:Lead (fun _=> elem j) 0 (elem j):=
      ⟨Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
    have u:=((p.prod c).prod q).scalar b
    rw [Nat.add_zero,show d+d=2*d by omega] at u
    exact termForm (u.coord i) j
  have row (i:Axis) :
      ∃ P:Horner (2*d),
        (∀ n X,P.val n (value X)= value (act b (B n) (C n) X) i) ∧
        (∀ X,P.top.val (value X)= value (act b D F X) i):=by
    obtain ⟨a0,h0,g0⟩:=witness i 0
    obtain ⟨a1,h1,g1⟩:=witness i 1
    obtain ⟨a2,h2,g2⟩:=witness i 2
    obtain ⟨a3,h3,g3⟩:=witness i 3
    obtain ⟨A,u,v⟩:=sumForm a0 a1
    obtain ⟨E,w,t⟩:=sumForm A a2
    obtain ⟨R,z,o⟩:=sumForm E a3
    refine ⟨R,?_,?_⟩
    · intro n X
      rw [z,w,u,h0,h1,h2,h3,actComponents]
    · intro X
      rw [o,t,v,g0,g1,g2,g3,actComponents]
  exact ⟨fun i=> Classical.choose (row i),
    fun i=>(Classical.choose_spec (row i)).1,fun i=>(Classical.choose_spec (row i)).2⟩
end Mirror59.Pencil
namespace Mirror59.Pencil
variable {a q d:Nat} {b w:Int} {B C T:MS} {A:M}
theorem Lead.adjugate (p:Lead B d A):Lead (fun n=> adj (B n)) d (adj A):=by
  refine ⟨p.dd,?_,?_,p.a⟩
  · simpa only [Int.neg_one_mul,adj] using p.b.scale (-1)
  · simpa only [Int.neg_one_mul,adj] using p.c.scale (-1)
theorem actScaled (c b:Int) (D F X:M) :
    act b D F (scale c X)= scale c (act b D F X):=by
  rw [act,act,mulScale,scaleMul,scaleScale,scaleScale,Int.mul_comm b c]
theorem actTwice (ad:det A=0) (X:M) :
    act b (adj A) (diag w 0) (act b (adj A) (diag w 0) X) =
    scale (b*tr A*w) (act b (adj A) (diag w 0) X):=by
  have left:mul (adj A) (adj A)= scale (tr A) (adj A):=by
    unfold det at ad
    apply ext <;> simp only [mul,adj,scale,tr] <;> grind only
  have right:mul (diag w 0) (diag w 0)= scale w (diag w 0):=by simp only [mul,diag,Int.mul_zero,
      Int.add_zero,Int.zero_mul,scale]
  rw [act,act,mulScale,scaleMul,← mulAssoc (adj A) (mul (adj A) X),← mulAssoc,left,
    scaleMul,scaleMul,scaleMul,mulAssoc _ (diag w 0) (diag w 0),right,mulScale]
  simp only [scaleScale,Int.mul_left_comm,Int.mul_comm]
theorem repeatTop {U:Axis→ Horner d}
    (h:∀ i X,(U i).top.val (value X)= value (act b (adj A) (diag w 0) X) i)
    (ad:det A=0) (an:A.a≠0) (tn:tr A≠0) (bn:b≠0) (wn:w≠0) :
    ∀ j,0 < j→(Symbol.topPower U j 2).val (Symbol.unit 2)≠0:=by
  let m:=b*tr A*w
  let Y:=act b (adj A) (diag w 0) (elem 2)
  have p (j:Nat) (i:Axis) :
      (Symbol.topPower U (j+1) i).val (Symbol.unit 2)= value (scale (m^j) Y) i:=by
    induction j generalizing i with
    | zero =>
      rw [Symbol.topPower,Symbol.Lin.val_subst,Int.pow_zero]
      have v:scale 1 Y= Y:=by simp only [scale,Int.one_mul]
      change (U i).top.val (Symbol.unit 2)= _
      rw [v,← funext (valueElem 2)]
      exact h i _
    | succ j ih =>
      rw [Symbol.topPower,Symbol.Lin.val_subst,funext ih]
      change (U i).top.val (value _)= _
      rw [h,actScaled]
      unfold Y
      rw [actTwice ad,scaleScale,Int.pow_succ]
  have mn:m≠0:=Int.mul_ne_zero (Int.mul_ne_zero bn tn) wn
  intro j hj
  cases j with
  | zero=> omega
  | succ j =>
    rw [p]
    have eq:value (scale (m^j) Y) 2= m^j*(b*(A.a* w)):=by
      simp only [value,Fin.isValue,Fin.reduceEq,↓reduceIte,scale,act,mul,adj,elem,Symbol.unit,
          Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero,diag,Y]
    rw [eq]
    exact Int.mul_ne_zero (Int.pow_ne_zero mn) (Int.mul_ne_zero bn (Int.mul_ne_zero an wn))
theorem transitPower (hb:b.natAbs=1) (db:∀ n,det (B n)=b)
    (move:Transit B C T) (n:Nat) :
    T (n+1)= act b (adj (B n)) (C n) (T n):=by
  have unit:b*b=1:=by
    rcases (show b=1∨ b= -1 by omega) with rfl|rfl <;> decide
  rw [act,mulAssoc,←move n,prodLeft,db,scaleScale,unit]
  simp only [scale,Int.one_mul]
theorem transitNZ {c:Int} (cc:Block C c) (move:Transit B C T) (seed:det (T 0)≠0)
    (n:Nat):nz (T n):=by
  have inv (k:Nat):det (T k)≠0:=by
    induction k with
    | zero=> exact seed
    | succ k ih =>
      have e:=congrArg det (move k)
      rw [detMul,detMul,cc.2.1 k] at e
      intro h
      rw [h,Int.mul_zero] at e
      exact Int.mul_ne_zero ih cc.1 e.symm
  have h:=inv n
  unfold det at h
  unfold nz
  grind only
theorem integralOfTransport {K:Nat}
    (ha:0<a) (hq:0<q) (hd:0<d) (cop:Nat.Coprime a q)
    (pb:Lead B d A) (an:A.a≠0) (tn:tr A≠0)
    (hb:b.natAbs=1) (db:∀n,det (B n)=b)
    (seed:det (T 0)≠0) (move:Transit B (Gauge.atBlock a q d) T)
    (hK:0<K) (growth:∀ n i,(vector T n i).natAbs ≤ K^(n+1)) :
    q=1:=by
  have ad:det A=0:=pb.degreeDet.bounded (by omega) b.natAbs (fun n=> by
    change (det (B n)).natAbs ≤ _
    rw [db] <;> exact Nat.le_refl _)
  have bn:b≠0:=by omega
  have block:Block B b:=⟨bn,db,d,A,hd,pb,an,tn⟩
  have nzT:=transitNZ (Gauge.lambertBlock ha hq hd) move seed
  let w:=(Gauge.unitTerm a d)^d
  have wn:w≠0:=by
    apply Int.pow_ne_zero
    unfold Gauge.unitTerm
    have pos:=Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hd) ha
    omega
  have lead:Lead (Gauge.atBlock a q d) d (diag w 0):=by
    cases d with
    | zero=> omega
    | succ d=> exact Gauge.leadChain _ _ _ _
  obtain ⟨U,e,h⟩:=hornerWitness b pb.adjugate lead
  refine integralOfComparison ha hq hd cop block hb ⟨_,pb⟩ nzT move hK growth U ?_ 2
    (repeatTop h ad an tn bn wn)
  intro n i
  unfold vector
  rw [e,←transitPower hb db move n]
end Mirror59.Pencil
namespace Mirror59.Pencil.CF
abbrev Letter:=Nat × Nat
abbrev Word:=List Letter
def moving (l:Letter):=if l.2=0 then 0 else 1
def cap (l:Letter):=l.1+2+l.2
def digit (l:Letter) (n:Nat):=l.1+1+n*l.2
def step (l:Letter) (n:Nat):M:=⟨↑(digit l n),1,1,0⟩
def degree:Word→ Nat
  | []=>0
  | l::p=> moving l+ degree p
def norm:Word→ Nat
  | []=>1
  | l::p=> cap l* norm p
def block:Word→ MS
  | [],_=> diag 1 1
  | l::p,n=> mul (step l n) (block p n)
def Bright (A:M):=0<A.a∧0≤A.b∧0≤A.c∧0≤A.d
theorem brightMul {A B:M} (h:Bright A) (k:Bright B):Bright (mul A B):=by
  rcases h with ⟨ha,hb,hc,hd⟩
  rcases k with ⟨ka,kb,kc,kd⟩
  refine ⟨?_,?_,?_,?_⟩
  · exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos ha ka) (Int.mul_nonneg hb kc)
  · exact Int.add_nonneg (Int.mul_nonneg (Int.le_of_lt ha) kb) (Int.mul_nonneg hb kd)
  · exact Int.add_nonneg (Int.mul_nonneg hc (Int.le_of_lt ka)) (Int.mul_nonneg hd kc)
  · exact Int.add_nonneg (Int.mul_nonneg hc kb) (Int.mul_nonneg hd kd)
theorem stepLead (l:Letter):∃ A,Bright A∧ Lead (step l) (moving l) A:=by
  by_cases h:l.2=0
  · have e:step l= fun _:Nat=>(⟨↑(l.1+1),1,1,0⟩:M):=by
      funext n
      simp only [step,digit,h,Nat.mul_zero,Nat.add_zero,Int.natCast_add,Int.cast_ofNat_Int]
    rw [e,moving,if_pos h]
    exact ⟨_,by simp only [Bright,Int.natCast_add,Int.cast_ofNat_Int,Int.succ_ofNat_pos,
        Int.zero_le_ofNat,Std.le_refl,and_self],Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
  · rw [moving,if_neg h]
    refine ⟨diag l.2 0,by simp only [Bright,diag,Int.natCast_pos,Std.le_refl,and_self,and_true];omega,?_,(Deg.const _).extend,
      (Deg.const _).extend,(Deg.const _).extend⟩
    have e:(fun n=>(step l n).a) =
        fun n:Nat=>((l.1+1:Nat):Int)+(n:Int)*l.2:=by
      funext n
      simp only [step,digit,Int.natCast_add,Int.cast_ofNat_Int,Int.natCast_mul]
    rw [e];exact .step _ (.const _)
theorem blockLead (p:Word):∃ A,Bright A∧ Lead (block p) (degree p) A:=by
  induction p with
  | nil=> exact ⟨diag 1 1,by simp only [Bright,diag,Int.reduceLT,Std.le_refl,Int.zero_le_ofNat,
      and_self],Deg.const _,Deg.const _,Deg.const _,Deg.const _⟩
  | cons l p ih =>
    obtain ⟨A,x,f⟩:=stepLead l
    obtain ⟨B,y,g⟩:=ih
    exact ⟨_,brightMul x y,f.prod g⟩
theorem blockDet (p:Word):∃ b:Int,b.natAbs=1∧ ∀ n,det (block p n)=b:=by
  induction p with
  | nil=> exact ⟨1,rfl,fun n=> by simp only [det,block,diag,Int.mul_one,Int.mul_zero,Int.sub_zero]⟩
  | cons l p ih =>
    obtain ⟨b,h,j⟩:=ih
    refine ⟨-b,by omega,fun n=> ?_⟩
    rw [block,detMul,j]
    simp only [det,step,Int.mul_zero,Int.mul_one,Int.zero_sub,Int.reduceNeg,Int.neg_one_mul]
theorem digitBounds (l:Letter) (n:Nat) :
    (n+1)^(moving l) ≤ digit l n∧ digit l n+1 ≤ cap l*(n+1)^(moving l):=by
  by_cases h:l.2=0
  · simp only [moving,h,↓reduceIte,Nat.pow_zero,digit,Nat.mul_zero,Nat.add_zero,Nat.le_add_left,
      cap,Nat.mul_one,Std.le_refl,and_self]
  · have k:=Nat.mul_le_mul_left n (show 1≤l.2 by omega)
    have b:=Nat.mul_le_mul_left n (show l.2≤cap l by unfold cap;omega)
    simp only [moving,if_neg h,Nat.pow_one,digit,Nat.mul_add,Nat.mul_one,Nat.mul_comm (cap l) n]
    unfold cap at *
    omega
def Ordered (A:M):=0<A.c∧0≤A.d∧ A.d≤A.c
theorem stepBounds {A:M} (h:Ordered A) (l:Letter) (n:Nat) :
    Ordered (mul A (step l n))∧ A.c.natAbs*(n+1)^moving l ≤ (mul A (step l n)).c.natAbs ∧
    (mul A (step l n)).c.natAbs ≤ A.c.natAbs*(cap l*(n+1)^moving l):=by
  obtain ⟨lo,hi⟩:=digitBounds l n
  rcases h with ⟨hc,hd,dc⟩
  have h1:1 ≤ digit l n:=by unfold digit;omega
  have sl:=Int.mul_le_mul_of_nonneg_left
    (show (1:Int)≤(digit l n:Int) by omega) (Int.le_of_lt hc)
  have u:=Nat.mul_le_mul_left A.c.natAbs lo
  have v:=Nat.mul_le_mul_left A.c.natAbs hi
  rw [Nat.mul_add,Nat.mul_one] at v
  have eq:=Int.natAbs_mul A.c (digit l n:Int)
  simp only [Int.natAbs_natCast] at eq
  simp only [Ordered,mul,step,Int.mul_one,Int.mul_zero,Int.add_zero] at *
  omega
theorem blockBounds {A:M} (h:Ordered A) (p:Word) (n:Nat) :
    Ordered (mul A (block p n))∧ A.c.natAbs*(n+1)^degree p ≤ (mul A (block p n)).c.natAbs ∧
    (mul A (block p n)).c.natAbs ≤ A.c.natAbs*(norm p*(n+1)^degree p):=by
  induction p generalizing A with
  | nil =>
    have e:mul A (diag 1 1)= A:=by simp only [mul,diag,Int.mul_one,Int.mul_zero,Int.add_zero,
        Int.zero_add]
    simpa only [block,e,degree,Nat.pow_zero,Nat.mul_one,Std.le_refl,norm,and_self,and_true] using h
  | cons l p ih =>
    rw [block,←mulAssoc,degree,norm,Nat.pow_add]
    obtain ⟨f,g,k⟩:=stepBounds h l n
    obtain ⟨s,t,u⟩:=ih f
    refine ⟨s,?_,?_⟩
    · rw [←Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ g) t
    · refine Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_right _ k) ?_)
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm])
end Mirror59.Pencil.CF
namespace Mirror59.Pencil.CF
structure Prefix (p:Word) (W:MS):Prop where
  start:Ordered (W 0)
  unit:(det (W 0)).natAbs=1
  advance:∀ n,W (n+1)= mul (W n) (block p n)
variable {d k:Nat} {p:Word} {W:MS}
theorem group (hd:0<d) (hk:k≤d) (n:Nat) :
    (n+1)^k ≤ seg (d*n) k∧ seg (d*n) k ≤ (d*(n+1))^k:=by
  induction k with
  | zero=> simp only [Nat.pow_zero,seg,Std.le_refl,and_self]
  | succ k ih =>
    obtain ⟨x,y⟩:=ih (by omega)
    rw [seg,Nat.pow_succ,Nat.pow_succ]
    have b:=Nat.mul_le_mul_right n hd
    have c:1*n ≤ d*n:=b
    rw [Nat.one_mul] at c
    exact ⟨Nat.mul_le_mul x (by omega),Nat.mul_le_mul y (by rw [Nat.mul_succ];omega)⟩
theorem Prefix.range (h:Prefix p W) (hp:0<degree p) (n:Nat) :
    Ordered (W n)∧ fact (degree p*n) ≤ (W n).c.natAbs*((degree p)^degree p)^n ∧
    (W n).c.natAbs ≤ (W 0).c.natAbs*(norm p)^n* fact (degree p*n):=by
  induction n with
  | zero =>
    have first:=h.start
    have one:=first.1
    simp only [Nat.mul_zero,fact,Nat.pow_zero,Nat.mul_one]
    exact ⟨first,by omega,Nat.le_refl _⟩
  | succ n ih =>
    obtain ⟨o,lo,hi⟩:=ih
    obtain ⟨s,u,v⟩:=blockBounds o p n
    obtain ⟨j,k⟩:=group hp (Nat.le_refl _) n
    rw [Nat.mul_pow] at k
    rw [h.advance,Nat.mul_succ,splitSeg,Nat.pow_succ _ n,Nat.pow_succ (norm p) n]
    refine ⟨s,?_,?_⟩
    · refine Nat.le_trans (Nat.mul_le_mul lo k) ?_
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ u)
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    · refine Nat.le_trans v (Nat.le_trans (Nat.mul_le_mul hi (Nat.mul_le_mul_left _ j)) ?_)
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
theorem Prefix.unimodular (h:Prefix p W) (n:Nat):(det (W n)).natAbs=1:=by
  obtain ⟨b,u,e⟩:=blockDet p
  induction n with
  | zero=> exact h.unit
  | succ n ih=> rw [h.advance,detMul,e,Int.natAbs_mul,u,ih]
def H:M:=⟨1,1,1,-1⟩
def pad (a q m:Nat):M:=mul H (Gauge.chain a q 0 m)
def comp (X Y:M):M:=scale (det X) (mul (adj X) Y)
def matchAt (W:MS) (a q d:Nat):MS:=
  fun n=> comp (W n) (pad a q (d*n))
theorem compRight (X Y:M) (u:(det X).natAbs=1):mul X (comp X Y)= Y:=by
  have unit:det X* det X=1:=by
    rcases (show det X=1∨ det X= -1 by omega) with e|e <;> rw [e] <;> decide
  rw [comp,mulScale,←mulAssoc,mulAdj,diagByMul,scaleScale,unit]
  simp only [scale,Int.one_mul]
theorem Prefix.transfer (h:Prefix p W) (a q:Nat) :
    Transit (block p) (Gauge.atBlock a q (degree p)) (matchAt W a q (degree p)):=by
  intro n
  have x:∀ k,mul (W k) (matchAt W a q (degree p) k)= pad a q (degree p*k):=
    fun k=> compRight _ _ (h.unimodular k)
  have y:mul (W n) (mul (block p n) (matchAt W a q (degree p) (n+1))) =
      mul (W n) (mul (matchAt W a q (degree p) n) (Gauge.atBlock a q (degree p) n)):=by
    rw [←mulAssoc,←h.advance,x,←mulAssoc,x]
    unfold pad Gauge.atBlock
    rw [Nat.mul_succ,Gauge.join,Nat.zero_add,mulAssoc]
  have g:=congrArg (mul (adj (W n))) y
  rw [prodLeft,prodLeft] at g
  have un:=h.unimodular n
  exact cancelScale (by omega) g
theorem Prefix.seed (h:Prefix p W) (a q d:Nat):det (matchAt W a q d 0)≠0:=by
  have e:=congrArg det (compRight (W 0) (pad a q (d*0)) h.unit)
  rw [detMul,Nat.mul_zero] at e
  have f:det (pad a q 0)= -2:=rfl
  intro z
  unfold matchAt at z
  rw [Nat.mul_zero] at z
  rw [f,z,Int.mul_zero] at e
  contradiction
end Mirror59.Pencil.CF
namespace Mirror59.Pencil.CF
variable {a q d K n v:Nat} {u:Int}
def Close (X:M) (u:Int) (v R F:Nat):Prop:=
    (X.a*v-X.c*u).natAbs*F ≤ R*v∧(X.b*v-X.d*u).natAbs*F ≤ R*v
theorem determinantError {P Q U V:Int} {F N L D E J:Nat}
    (hv:0<v) (hF:0<F) (hN:0<N)
    (hL:F≤N*L) (hJ:N≤J*F) (hQ:Q.natAbs ≤ N) (hV:V.natAbs ≤ D*F)
    (first:(P*v-Q*u).natAbs*N ≤ 2*v) (second:(U*v-V*u).natAbs*F ≤ E*v) :
    (P*V-Q*U).natAbs ≤ 2*D*L+E*J:=by
  have x:(P*v-Q*u).natAbs*V.natAbs ≤ (2*D*L)*v:=by
    apply Nat.le_of_mul_le_mul_right _ hN
    rw [Nat.mul_right_comm]
    refine Nat.le_trans (Nat.mul_le_mul first hV)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hL)) ?_)
    exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
  have y:(U*v-V*u).natAbs*Q.natAbs ≤ (E*J)*v:=by
    apply Nat.le_of_mul_le_mul_right _ hF
    rw [Nat.mul_right_comm]
    refine Nat.le_trans (Nat.mul_le_mul second (Nat.le_trans hQ hJ)) ?_
    exact Nat.le_of_eq (by simp only [Nat.mul_comm,Nat.mul_left_comm])
  apply Nat.le_of_mul_le_mul_right _ hv
  rw [Nat.add_mul]
  have e:(P*V-Q*U)*(v:Int)=(P*v-Q*u)*V - (U*v-V*u)*Q:=by grind only
  have h:=Int.natAbs_sub_le ((P*v-Q*u)*V) ((U*v-V*u)*Q)
  rw [←e,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul] at h
  exact Nat.le_trans h (Nat.add_le_add x y)
theorem padBound (a q m:Nat) :
    (pad a q m).c.natAbs ≤ (2*a+q)^m* fact m ∧
    (pad a q m).d.natAbs ≤ (2*a+q)^m* fact m:=by
  induction m with
  | zero=> exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ m ih =>
    have e:pad a q (m+1)=mul (pad a q m) (Gauge.digit a q m):=by
      rw [pad,pad,Gauge.chain,mulAssoc,Nat.zero_add]
    rw [e,Nat.pow_succ,fact,Nat.mul_mul_mul_comm]
    have lb:(2*m+1)*a+q ≤ (2*a+q)*(m+1):=by
      rw [Nat.mul_add,Nat.add_mul _ _ m,Nat.mul_one,Nat.add_mul,Nat.one_mul,
        Nat.mul_assoc 2 m,Nat.mul_assoc 2 a,Nat.mul_comm m a]
      omega
    let X:=pad a q m
    let T:=(2*a+q)^m* fact m
    constructor
    · change (X.c*(((2*m+1)*a:Nat):Int)+X.d*(q:Int)).natAbs ≤ _
      have s:=Int.natAbs_add_le (X.c*(((2*m+1)*a:Nat):Int)) (X.d*(q:Int))
      rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at s
      apply Nat.le_trans s
      apply Nat.le_trans _ (Nat.mul_le_mul_left T lb)
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ ih.1) (Nat.mul_le_mul_right _ ih.2)
    · change (X.c*(q:Int)+X.d*0).natAbs ≤ _
      rw [Int.mul_zero,Int.add_zero,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.mul_le_mul ih.1 (by omega)
theorem crossed {X Y:M} {F L D E J:Nat}
    (o:Ordered X) (h:(det X).natAbs=1) (hv:0<v) (hF:0<F)
    (hL:F≤X.c.natAbs*L) (hJ:X.c.natAbs≤J*F)
    (hc:Y.c.natAbs≤D*F) (hd:Y.d.natAbs≤D*F)
    (first:Close X u v 2 X.c.natAbs) (second:Close Y u v E F) (i:Axis) :
    (value (comp X Y) i).natAbs ≤ 2*D*L+E*J:=by
  rcases o with ⟨xc,xd,xd'⟩
  have p:0 < X.c.natAbs:=by omega
  have j:X.d.natAbs ≤ X.c.natAbs:=by omega
  have l:=Nat.le_refl X.c.natAbs
  have inv (p q:Int):(p-q).natAbs=(q-p).natAbs:=by omega
  rcases axisCases i with rfl|rfl|rfl|rfl <;>
    simp only [value,Fin.isValue,↓reduceIte,comp,scale,mul,adj,Int.natAbs_mul,h,Nat.one_mul,
        ge_iff_le,Fin.one_eq_zero_iff,Nat.reduceEqDiff,Fin.reduceEq]
  · rw [Int.neg_mul,←Int.sub_eq_add_neg,inv]
    exact determinantError hv hF p hL hJ j hc first.2 second.1
  · rw [Int.neg_mul,←Int.sub_eq_add_neg,inv]
    exact determinantError hv hF p hL hJ j hd first.2 second.2
  · rw [Int.neg_mul,Int.add_comm,←Int.sub_eq_add_neg]
    exact determinantError hv hF p hL hJ l hc first.1 second.1
  · rw [Int.neg_mul,Int.add_comm,←Int.sub_eq_add_neg]
    exact determinantError hv hF p hL hJ l hd first.1 second.2
end Mirror59.Pencil.CF
namespace Mirror59.Pencil.CF
variable {a q d K:Nat} {W:MS} {p:Word}
def Approx (a q d K:Nat) (W:MS):Prop:=
   ∀ n,∃ u:Int,∃ v:Nat,0<v∧ Close (W n) u v 2 (W n).c.natAbs ∧
     Close (pad a q (d*n)) u v (K^(d*n+1)) (fact (d*n))
theorem posFact (n:Nat):0<fact n:=by
  induction n with
  | zero=> exact Nat.zero_lt_one
  | succ n ih=> exact Nat.mul_pos ih (Nat.succ_pos _)
theorem combineRates (S D J K d n:Nat) (M:Nat)
    (x:D^d* d^d ≤ M) (y:K^d* S ≤ M) (z:2+ K*J ≤ M) :
    2*D^(d*n)*(d^d)^n+ K^(d*n+1)*(J*S^n) ≤ M^(n+1):=by
  have u:=Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left x n)
  have v:=Nat.mul_le_mul_left (K*J) (Nat.pow_le_pow_left y n)
  rw [Nat.mul_pow] at u v
  rw [Nat.pow_mul D,Nat.pow_succ K,Nat.pow_mul K,Nat.pow_succ M]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ z)
  rw [Nat.mul_comm _ (2+_),Nat.add_mul]
  exact Nat.le_trans (Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]))
    (Nat.add_le_add u v)
theorem growth (hp:0<degree p) (h:Prefix p W) (f:Approx a q (degree p) K W) :
    ∃ R:Nat,0<R∧ ∀ n i,(vector (matchAt W a q (degree p)) n i).natAbs ≤ R^(n+1):=by
  let d:=degree p
  let R:=(2*a+q)^d* d^d+ K^d* norm p+(2+ K*(W 0).c.natAbs)
  refine ⟨R,by unfold R;omega,?_⟩
  intro n i
  obtain ⟨l,u,v⟩:=h.range hp n
  obtain ⟨b,t,x,y,z⟩:=f n
  obtain ⟨j,k⟩:=padBound a q (degree p*n)
  have s:=crossed l (h.unimodular n) x (posFact _) u v j k y z i
  apply Nat.le_trans s
  exact combineRates (norm p) (2*a+q) (W 0).c.natAbs K d n R (by unfold R;omega)
    (by unfold R;omega) (by unfold R;omega)
theorem integralOfRegular (ha:0<a) (hq:0<q) (cop:Nat.Coprime a q)
    (hp:0<degree p) (h:Prefix p W) (f:Approx a q (degree p) K W) :
    q=1:=by
  obtain ⟨A,b,g⟩:=blockLead p
  obtain ⟨e,u,m⟩:=blockDet p
  obtain ⟨R,r,j⟩:=growth hp h f
  have an:A.a≠0:=Int.ne_of_gt b.1
  have tn:tr A≠0:=Int.ne_of_gt (Int.add_pos_of_pos_of_nonneg b.1 b.2.2.2)
  exact integralOfTransport ha hq hp cop g an tn u m (h.seed a q (degree p))
    (h.transfer a q) r j
end Mirror59.Pencil.CF
namespace Mirror59.Pencil.Taylor
def num (a b:Nat):Nat→ Nat
  | 0=>1
  | n+1=> a*(n+1)*num a b n+ b^(n+1)
def den (a n:Nat):=a^n* fact n
theorem denStep (a n:Nat):den a (n+1)=a*(n+1)*den a n:=by
  simp only [den,Nat.pow_succ,fact,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
theorem posDen {a:Nat} (ha:0<a) (n:Nat):0<den a n:=
  Nat.mul_pos (Nat.pow_pos ha) (CF.posFact n)
theorem numInc {a:Nat} (ha:0<a) (b:Nat) {m n:Nat} (h:m≤n) :
    num a b m ≤ num a b n:=by
  induction n with
  | zero=> rw [show m=0 by omega] <;> exact Nat.le_refl _
  | succ n ih =>
    by_cases e:m=n+1
    · rw [e] <;> exact Nat.le_refl _
    rw [num]
    exact Nat.le_trans (ih (by omega)) (Nat.le_trans
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha (by omega))) (Nat.le_add_right _ _))
def ceiling (a b:Nat):=num a b (2*b)+ b^(2*b)
theorem numBound {a:Nat} (ha:0<a) (b n:Nat):num a b n ≤ ceiling a b* den a n:=by
  have atStart:ceiling a b ≤ ceiling a b* den a (2*b):=
    Nat.le_mul_of_pos_right _ (posDen ha _)
  by_cases hn:n ≤ 2*b
  · apply Nat.le_trans (numInc ha b hn)
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (posDen ha _))
    exact Nat.le_add_right _ _
  have claim (j:Nat) :
      num a b (2*b+j)+ b^(2*b+j) ≤ ceiling a b* den a (2*b+j):=by
    induction j with
    | zero=> exact atStart
    | succ j ih =>
      rw [Nat.add_succ,num,denStep,Nat.pow_succ]
      have u:2*b ≤ a*(2*b+j+1):=Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ ha)
      have s:=Nat.mul_le_mul_left (b^(2*b+j)) u
      rw [Nat.mul_left_comm,Nat.two_mul,Nat.mul_comm _ (a*_)] at s
      rw [Nat.mul_left_comm (ceiling a b)]
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ ih)
      rw [Nat.mul_add (a*_),Nat.add_assoc]
      exact Nat.add_le_add_left s _
  have l:=claim (n-2*b)
  rw [Nat.add_sub_of_le (by omega)] at l
  exact Nat.le_trans (Nat.le_add_right _ _) l
theorem segStep (n m:Nat):(n+1)*seg (n+1) m=(n+m+1)*seg n m:=by
  induction m with
  | zero=> simp only [seg,Nat.mul_one,Nat.add_zero]
  | succ m ih =>
    rw [seg,←Nat.mul_assoc,ih,seg,show n+1+(m+1)=n+(m+1)+1 by omega]
    simp only [Nat.add_assoc,Nat.mul_comm,Nat.mul_left_comm]
theorem segMono {n k:Nat} (h:n≤k) (m:Nat):seg n m ≤ seg k m:=by
  induction m with
  | zero=> exact Nat.le_refl _
  | succ m ih =>
    rw [seg,seg]
    exact Nat.mul_le_mul ih (by omega)
theorem segJoin (n m k:Nat):seg n (m+k)= seg n m* seg (n+m) k:=by
  induction k with
  | zero=> simp only [Nat.add_zero,seg,Nat.mul_one]
  | succ k ih =>
    rw [Nat.add_succ,seg,ih,seg,Nat.add_assoc,Nat.mul_assoc,Nat.add_assoc]
def coeff (m n:Nat):=if n≤2*m then 0 else seg (n-(2*m+1)) m
theorem coeffBound (m k:Nat):fact m* coeff m (2*m+k) ≤ seg k (2*m):=by
  unfold coeff
  split
  · simp only [Nat.mul_zero,Nat.zero_le]
  · rw [Nat.mul_comm,show 2*m=m+m by omega,segJoin]
    have z:=splitSeg 0 m
    rw [Nat.zero_add,fact,Nat.one_mul] at z
    rw [z]
    exact Nat.mul_le_mul (segMono (by omega) m) (segMono (Nat.zero_le _) m)
def remSum (a b m:Nat):Nat→ Nat
  | 0=>0
  | n+1=> a*(n+1)*remSum a b m n+ coeff m (n+1)*b^(n+1)
theorem remZero (a b m n:Nat) (h:n ≤ 2*m):remSum a b m n=0:=by
  induction n with
  | zero=> rfl
  | succ n ih=> simp only [remSum,ih (by omega),Nat.mul_zero,coeff,h,↓reduceIte,Nat.zero_mul,
      Nat.add_zero]
theorem remBound (a b m k:Nat) :
    fact m* remSum a b m (2*m+k) ≤ b^(2*m)* seg k (2*m)* num a b k:=by
  induction k with
  | zero =>
    rw [Nat.add_zero,remZero _ _ _ _ (Nat.le_refl _),Nat.mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    rw [Nat.add_succ,remSum,num,Nat.mul_add (fact m),Nat.mul_add (_* seg _ _)]
    apply Nat.add_le_add
    · rw [Nat.mul_left_comm]
      refine Nat.le_trans (Nat.mul_le_mul_left _ ih) ?_
      have h:=segStep k (2*m)
      rw [Nat.add_comm k (2*m)] at h
      exact Nat.le_of_eq (by
        calc
          _= a* b^(2*m)*((2*m+k+1)*seg k (2*m))* num a b k:=by
            simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _= _:=by rw [←h];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    · rw [←Nat.mul_assoc,Nat.add_assoc (2*m) k,Nat.pow_add]
      refine Nat.le_trans (Nat.mul_le_mul_right _ (coeffBound m (k+1))) ?_
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm])
theorem uniform {a:Nat} (ha:0<a) (b m n:Nat) :
    fact m* remSum a b m n ≤ b^(2*m)* ceiling a b* den a n:=by
  by_cases h:n≤2*m
  · simp only [remZero _ _ _ _ h,Nat.mul_zero,Nat.zero_le]
  let k:=n-2*m
  have e:n=2*m+k:=by unfold k;omega
  rw [e]
  have w:=Nat.le_trans (remBound a b m k) (Nat.mul_le_mul_left _ (numBound ha b k))
  refine Nat.le_trans w ?_
  have t:=Nat.pow_le_pow_right ha (show k≤2*m+k by omega)
  unfold den
  rw [Nat.add_comm (2*m) k,splitSeg]
  rw [Nat.add_comm (2*m) k] at t
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t)))
    (Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]))
end Mirror59.Pencil.Taylor
namespace Mirror59.Pencil.Taylor
theorem coeffStep (m n:Nat) :
    coeff (m+2) (n+2)+(4*m+6)*coeff (m+1) (n+2)=(n+1)*(n+2)*coeff m n:=by
  by_cases h:n≤2*m
  · have h1:n+2 ≤ 2*(m+1):=by omega
    have h2:n+2 ≤ 2*(m+2):=by omega
    simp only [coeff,h2,↓reduceIte,h1,Nat.mul_zero,Nat.add_zero,h]
  let k:=n-(2*m+1)
  have e:n=2*m+1+k:=by unfold k;omega
  have e0:coeff m n=seg k m:=by rw [coeff,if_neg h]
  have e1:coeff (m+1) (n+2)=seg k (m+1):=by
    rw [coeff,if_neg (by omega),show n+2-(2*(m+1)+1)=k by omega]
  have e2:coeff (m+2) (n+2)= k*(k-1)*seg k m:=by
    by_cases hk:k ≤ 1
    · rw [coeff,if_pos (by omega),show k-1=0 by omega,Nat.mul_zero,Nat.zero_mul]
    · rw [coeff,if_neg (by omega),show n+2-(2*(m+2)+1)=k-2 by omega,
        Nat.add_comm m 2,segJoin,show k-2+2=k by omega]
      rw [seg,seg,seg,Nat.one_mul,show k-2+1=k-1 by omega,show k-2+2=k by omega,Nat.mul_comm k]
  rw [e0,e1,e2,seg]
  have j:k*(k-1)+(4*m+6)*(k+(m+1))=(n+1)*(n+2):=by
    rw [e]
    cases k <;> simp only [Nat.zero_mul,Nat.add_sub_cancel] <;> grind only
  rw [←j];grind only
theorem combine (p r x y u v t:Nat) :
    p*x+ u*t+ r*(p*y+v*t)= p*(x+r*y)+(u+r*v)*t:=by grind only
theorem unroll (a b m n:Nat) :
    remSum a b m (n+1)= a*(n+1)*remSum a b m n+ coeff m (n+1)*b^(n+1):=rfl
theorem remStep (a b m n:Nat) :
    remSum a b (m+2) (n+2)+(4*m+6)*remSum a b (m+1) (n+2) =
    b^2*(n+1)*(n+2)*remSum a b m n:=by
  induction n with
  | zero =>
    rw [remZero a b (m+2) _ (by omega),remZero a b (m+1) _ (by omega),remSum]
    simp only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.mul_one]
  | succ n ih =>
    rw [Nat.succ_add,unroll a b (m+2) (n+2),unroll a b (m+1) (n+2),combine,ih]
    rw [show n+2+1=n+1+2 by omega,coeffStep,unroll a b m n,Nat.pow_add b (n+1)]
    rw [Nat.mul_add (b^2*(n+1+1)*_),show (n+2).succ=n+1+2 by rfl,show n+1+1=n+2 by rfl]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
theorem segTop (n k:Nat):seg n k ≤ (n+k)^k:=by
  induction k with
  | zero=> simp only [seg,Nat.add_zero,Nat.pow_zero,Std.le_refl]
  | succ k ih =>
    rw [seg,Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) _)) (Nat.le_refl _)
theorem coeffSmall (m n:Nat):coeff m n ≤ (2^m)^n:=by
  unfold coeff
  split
  · exact Nat.zero_le _
  · apply Nat.le_trans (segTop _ _)
    rw [←Nat.pow_mul,Nat.mul_comm m n,Nat.pow_mul]
    apply Nat.pow_le_pow_left
    have z:n < 2^n:=Nat.lt_two_pow_self
    omega
end Mirror59.Pencil.Taylor
namespace Mirror59.Pencil.Taylor
def Small (f:Seq):=∃ A:Nat,∀ n,2≤n→(f n).natAbs ≤ A^n
theorem natBase {x n:Nat} (hn:0<n):x≤x^n:=by
  by_cases e:x=0
  · rw [e];exact Nat.zero_le _
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<x by omega) hn
theorem addEstimate {a b n:Nat} (hn:0<n) :
    a^n+b^n ≤ (2*(a+b))^n:=by
  have u:=Nat.pow_le_pow_left (Nat.le_add_right a b) n
  have v:=Nat.pow_le_pow_left (Nat.le_add_left b a) n
  rw [Nat.mul_pow]
  refine Nat.le_trans (Nat.add_le_add u v) ?_
  rw [←Nat.two_mul]
  exact Nat.mul_le_mul_right _ (natBase hn)
variable {f g:Seq}
theorem Small.plus (s:Small f) (t:Small g):Small (fun n=> f n+ g n):=by
  obtain ⟨A,u⟩:=s
  obtain ⟨B,v⟩:=t
  refine ⟨2*(A+B),fun n h=> ?_⟩
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.le_trans
    (Nat.add_le_add (u n h) (v n h)) (addEstimate (by omega)))
theorem Small.times (s:Small f) (c:Int):Small (fun n=> c* f n):=by
  obtain ⟨A,u⟩:=s
  refine ⟨c.natAbs*A,fun n h=> ?_⟩
  change (c* f n).natAbs ≤ _
  rw [Nat.mul_pow,Int.natAbs_mul]
  exact Nat.mul_le_mul (natBase (by omega)) (u n h)
def correction (a b m n:Nat):=
  a*n*(coeff m (n-1)*b^(n-1))+ coeff m n* b^n
theorem twoStep (a b m n:Nat) :
    remSum a b m (n+2)= a^2*(n+1)*(n+2)*remSum a b m n+ correction a b m (n+2):=by
  unfold correction
  rw [remSum,remSum,show n+2-1=n+1 by omega,show n+1+1=n+2 by rfl]
  grind only
theorem tailSmall (a b m:Nat):Small (fun n=>(correction a b m n:Int)):=by
  let D:=2^m*(b+1)
  refine ⟨2*(a*2*D+D),fun n h=> ?_⟩
  have v (j:Nat) (hj:j≤n):coeff m j* b^j ≤ D^n:=by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (show 0<D by
      exact Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) hj)
    unfold D
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul (coeffSmall _ _) (Nat.pow_le_pow_left (by omega) _)
  change ((correction a b m n:Nat):Int).natAbs ≤ _
  rw [Int.natAbs_natCast,correction]
  refine Nat.le_trans ?_ (addEstimate (by omega))
  rw [Nat.mul_pow,Nat.mul_pow a]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (natBase (by omega))
    (Nat.le_of_lt Nat.lt_two_pow_self)) (v _ (by omega))) (v _ (by omega))
def F (a q m n:Nat):=
  (CF.pad a q m).c* num a (2*q) n - (CF.pad a q m).a* den a n
def G (a q m n:Nat):=
  (2:Int)^m* F a q m n
def beta (a q m n:Nat):=(-(a:Int))^m* remSum a (2*q) m n
def remainder (a q m n:Nat):=G a q m n - beta a q m n
theorem padStep (a q m:Nat) :
    CF.pad a q (m+1)= mul (CF.pad a q m) (Gauge.digit a q m):=by
  rw [CF.pad,CF.pad,Gauge.chain,mulAssoc,Nat.zero_add]
theorem linearG (a q m n:Nat) :
    G a q (m+2) n=(4*(m:Int)+6)*a* G a q (m+1) n+(2*(q:Int))^2* G a q m n:=by
  unfold G F
  rw [padStep a q (m+1),padStep a q m,Int.pow_succ,Int.pow_succ]
  simp only [mul,Gauge.digit,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
  grind only
theorem linearBeta (a q m n:Nat) :
    beta a q (m+2) (n+2)=(4*(m:Int)+6)*a* beta a q (m+1) (n+2)
      + (2*(q:Int))^2*(beta a q m (n+2) - (-(a:Int))^m*correction a (2*q) m (n+2)):=by
  have h:=congrArg Int.ofNat (remStep a (2*q) m n)
  have j:=congrArg Int.ofNat (twoStep a (2*q) m n)
  simp only [Int.ofNat_eq_natCast,Int.natCast_mul,Int.natCast_add,Int.natCast_one,
    Int.natCast_pow] at h j
  unfold beta
  rw [Int.pow_succ,Int.pow_succ]
  grind only
theorem remainderStep (a q m n:Nat) (hn:2≤n) :
    remainder a q (m+2) n=(4*(m:Int)+6)*a* remainder a q (m+1) n
      + (2*(q:Int))^2* remainder a q m n +
      (2*(q:Int))^2*(-(a:Int))^m* correction a (2*q) m n:=by
  obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le hn
  rw [h,Nat.add_comm 2 k]
  unfold remainder
  rw [linearG,linearBeta];grind only
end Mirror59.Pencil.Taylor
namespace Mirror59.Pencil.Taylor
theorem startRemainder (a q n:Nat):remainder a q 0 n=0:=by
  have eq:num a (2*q) n= den a n+ remSum a (2*q) 0 n:=by
    induction n with
    | zero=> simp only [num,den,Nat.pow_zero,fact,Nat.mul_one,remSum,Nat.add_zero]
    | succ n ih =>
      rw [num,ih,denStep,remSum,Nat.mul_add (a*_)]
      simp only [Nat.add_assoc,coeff,Nat.mul_zero,Nat.le_zero_eq,Nat.add_eq_zero_iff,Nat.succ_ne_self,
          and_false,↓reduceIte,seg,Nat.one_mul]
  have h:CF.pad a q 0= CF.H:=by simp only [CF.pad,mul,Gauge.chain,diag,Int.mul_one,Int.mul_zero,
      Int.add_zero,Int.zero_add]
  simp only [remainder,G,Int.pow_zero,F,h,CF.H,Int.reduceNeg,eq,Int.natCast_add,Int.one_mul,beta]
  omega
theorem coeffOne (k:Nat):coeff 1 (k+2)= k:=by
  cases k with
  | zero=> rfl
  | succ k =>
    rw [coeff,if_neg (by omega),show k+1+2-(2*1+1)=k by omega]
    simp only [seg,Nat.zero_add,Nat.one_mul]
theorem secondRemainder (a q n:Nat) (hn:0<n) :
    remainder a q 1 n= -(2*(q:Int))^(n+1):=by
  have h:CF.pad a q 1=⟨(a:Int)+q,q,(a:Int)-q,q⟩:=by
    simp only [CF.pad,mul,CF.H,Int.reduceNeg,Gauge.chain,diag,Gauge.digit,Nat.add_zero,
        Nat.mul_zero,Nat.zero_add,Nat.one_mul,Int.one_mul,Int.zero_mul,Int.add_zero,Int.mul_zero,
        Int.zero_add,Int.neg_one_mul,Int.sub_eq_add_neg]
  cases n with
  | zero=> omega
  | succ n =>
    unfold remainder G F beta
    simp only [h,Int.pow_one]
    induction n with
    | zero =>
      rw [num,num,denStep,remZero _ _ _ _ (by omega)]
      have d:den a 0=1:=by simp only [den,Nat.pow_zero,fact,Nat.mul_one]
      rw [d]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_zero,Int.natCast_one]
      grind only
    | succ n ih =>
      rw [num,denStep,remSum,coeffOne]
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
        Int.natCast_pow]
      rw [Int.pow_succ _ (n+1+1)]
      have t:=ih (by omega)
      grind only
theorem smallRemainder (a q m:Nat):Small (remainder a q m):=by
  induction m using Nat.strongRecOn with
  | ind m ih =>
  match m with
  | 0=> exact ⟨0,fun n _=> by rw [startRemainder];exact Nat.zero_le _⟩
  | 1 =>
    refine ⟨(2*q)*(2*q),fun n h=> ?_⟩
    rw [secondRemainder _ _ _ (by omega),Int.natAbs_neg,Int.natAbs_pow,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.pow_succ,Nat.mul_pow (2*q) (2*q)]
    exact Nat.mul_le_mul (Nat.le_refl _) (natBase (x:=2*q) (n:=n) (by omega))
  | m+2 =>
    have s:=ih m (by omega)
    have t:=ih (m+1) (by omega)
    have k:=((t.times ((4*(m:Int)+6)*a)).plus (s.times ((2*(q:Int))^2))).plus
      ((tailSmall a (2*q) m).times ((2*(q:Int))^2*(-(a:Int))^m))
    obtain ⟨D,r⟩:=k
    refine ⟨D,fun n hn=> ?_⟩
    rw [remainderStep _ _ _ _ hn]
    exact r n hn
end Mirror59.Pencil.Taylor
namespace Mirror59.Pencil.Taylor
theorem factorialWins (A T:Nat) :
    ∃ N:Nat,2≤N∧ ∀ n,N≤n→ A^n*T ≤ fact n:=by
  let B:=A*T+1
  have p:0<B:=by unfold B;omega
  have q:0<B^2:=Nat.pow_pos p
  let N:=B^2+ B^2
  have h:2 ≤ N:=by unfold N;omega
  have s:B^N ≤ fact N:=by
    have f:=Sample.fpower (B^2) (B^2)
    rw [←Nat.pow_mul,Nat.two_mul] at f
    exact f
  have d (k:Nat):B^(N+k) ≤ fact (N+k):=by
    induction k with
    | zero=> exact s
    | succ k ih =>
      rw [Nat.add_succ,Nat.pow_succ,fact]
      have z:B ≤ B^2:=natBase (by decide)
      exact Nat.mul_le_mul ih (by unfold N;omega)
  refine ⟨N,h,fun n hn=> ?_⟩
  have v:=d (n-N)
  rw [Nat.add_sub_of_le hn] at v
  refine Nat.le_trans ?_ v
  refine Nat.le_trans ?_ (Nat.pow_le_pow_left (show A*T ≤ B by unfold B;omega) n)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (natBase (by omega))
theorem betaEstimate {a:Nat} (ha:0<a) (q m n:Nat) :
    (beta a q m n).natAbs* fact m ≤
      ((a*(2*q)^2)^m* ceiling a (2*q))*den a n:=by
  rw [beta,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast,
    Int.natAbs_natCast,Nat.mul_pow,←Nat.pow_mul]
  have u:=Nat.mul_le_mul_left (a^m) (uniform ha (2*q) m n)
  rw [Nat.mul_assoc,Nat.mul_comm _ (fact m)]
  simpa only [Nat.mul_assoc] using u
def rate (a q:Nat):=a*(2*q)^2+ceiling a (2*q)+2
theorem ratePos (a q:Nat):0<rate a q:=by unfold rate;omega
theorem firstBound {a:Nat} (ha:0<a) (q m:Nat) :
    ∃ N,∀ n,N ≤ n →
      (F a q m n).natAbs*fact m ≤ rate a q ^(m+1)*den a n:=by
  obtain ⟨A,u⟩:=smallRemainder a q m
  obtain ⟨N,t,b⟩:=factorialWins A (fact m)
  refine ⟨N,fun n hn=> ?_⟩
  have small:=Nat.le_trans (Nat.mul_le_mul_right (fact m) (u n (by omega))) (b n hn)
  have sm:(remainder a q m n).natAbs* fact m ≤ den a n:=
    Nat.le_trans small (Nat.le_mul_of_pos_left _ (Nat.pow_pos ha))
  have lower:(F a q m n).natAbs ≤ (G a q m n).natAbs:=by
    rw [G,Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have eq:G a q m n= remainder a q m n+ beta a q m n:=by
    rw [remainder,Int.sub_add_cancel]
  refine Nat.le_trans (Nat.mul_le_mul_right _ lower) ?_
  rw [eq]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)) ?_
  rw [Nat.add_mul]
  refine Nat.le_trans (Nat.add_le_add sm (betaEstimate ha q m n)) ?_
  have e (x y:Nat):x+ y*x=(1+y)*x:=by rw [Nat.add_mul,Nat.one_mul]
  rw [e,Nat.pow_succ (rate a q) m]
  apply Nat.mul_le_mul_right
  have x:=Nat.pow_le_pow_left (show a*(2*q)^2 ≤ rate a q by unfold rate;omega) m
  have y:=Nat.mul_le_mul_right (ceiling a (2*q)) x
  have z:0 < rate a q^ m:=Nat.pow_pos (ratePos _ _)
  have r:ceiling a (2*q)+1 ≤ rate a q:=by unfold rate;omega
  have s:=Nat.mul_le_mul_left (rate a q^ m) r
  rw [Nat.mul_add,Nat.mul_one] at s
  omega
end Mirror59.Pencil.Taylor
namespace Mirror59.Pencil.Taylor
def capacity (a q:Nat):=2*(q+1)*rate a q
theorem dominated (a q:Nat):rate a q ≤ capacity a q:=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
theorem rateSecond (a q m:Nat) :
    q*(m+1)*rate a q^(m+1) ≤ capacity a q^(m+1+1):=by
  have t:m+1≤2^(m+1):=Nat.le_trans (show m+1≤2^m from Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have h:q ≤ (q+1)^(m+1):=Nat.le_trans (Nat.le_succ q) (natBase (by omega))
  have pos:=Nat.lt_of_lt_of_le (ratePos a q) (dominated a q)
  apply Nat.le_trans _ (Nat.pow_le_pow_right pos (Nat.le_succ (m+1)))
  rw [capacity,Nat.mul_pow,Nat.mul_pow 2,Nat.mul_comm q]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul t h)
theorem secondError (a q m n:Nat) :
    ((CF.pad a q (m+1)).b*(den a n:Int) -
      (CF.pad a q (m+1)).d*(num a (2*q) n:Int)).natAbs =
    q*(F a q m n).natAbs:=by
  have e:((CF.pad a q (m+1)).b*(den a n:Int) -
      (CF.pad a q (m+1)).d*(num a (2*q) n:Int))= -(q:Int)* F a q m n:=by
    rw [padStep,F]
    simp only [mul,Gauge.digit]
    grind only
  rw [e,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
theorem secondBound {a:Nat} (ha:0<a) (q m:Nat) :
    ∃ N,∀ n,N ≤ n →
      ((CF.pad a q m).b*(den a n:Int) -
        (CF.pad a q m).d*(num a (2*q) n:Int)).natAbs*fact m ≤ capacity a q ^(m+1)*den a n:=by
  cases m with
  | zero =>
    refine ⟨0,fun n _=> ?_⟩
    have g:CF.pad a q 0= CF.H:=by simp only [CF.pad,mul,Gauge.chain,diag,Int.mul_one,
        Int.mul_zero,Int.add_zero,Int.zero_add]
    rw [g,fact,Nat.mul_one,Nat.pow_one]
    have s:=numBound ha (2*q) n
    have d:1+ceiling a (2*q) ≤ rate a q:=by unfold rate;omega
    have e:=Nat.mul_le_mul_right (den a n) (Nat.le_trans d (dominated a q))
    rw [Nat.add_mul,Nat.one_mul] at e
    simp only [CF.H,Int.one_mul,Int.neg_one_mul]
    omega
  | succ m =>
    obtain ⟨N,u⟩:=firstBound ha q m
    refine ⟨N,fun n hn=> ?_⟩
    rw [secondError,fact]
    have e:=Nat.mul_le_mul_left (q*(m+1)) (u n hn)
    rw [←Nat.mul_assoc (q*(m+1)) (rate a q^(m+1))] at e
    exact Nat.le_trans (Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]))
      (Nat.le_trans e (Nat.mul_le_mul_right _ (rateSecond a q m)))
theorem pade {a:Nat} (ha:0<a) (q m:Nat) :
    ∃ N,∀ n,N≤n→ CF.Close (CF.pad a q m) (num a (2*q) n) (den a n)
      (capacity a q^(m+1)) (fact m):=by
  obtain ⟨J,u⟩:=firstBound ha q m
  obtain ⟨K,v⟩:=secondBound ha q m
  refine ⟨J+K,fun n h=>⟨?_,v n (by omega)⟩⟩
  have e (x y:Int):(x-y).natAbs=(y-x).natAbs:=by omega
  rw [e]
  exact Nat.le_trans (u n (by omega)) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (dominated a q) _))
def Tracks (a q:Nat) (W:MS):Prop:=
  ∀ k N,∃ n,N≤n∧ CF.Close (W k) (num a (2*q) n) (den a n) 2 (W k).c.natAbs
theorem integralOfTracks {a q:Nat} {p:CF.Word} {W:MS}
    (ha:0<a) (hq:0<q) (cop:Nat.Coprime a q)
    (hp:0<CF.degree p) (h:CF.Prefix p W) (w:Tracks a q W) :
    q=1:=by
  refine CF.integralOfRegular (K:=capacity a q) ha hq cop hp h ?_
  intro k
  obtain ⟨N,g⟩:=pade ha q (CF.degree p*k)
  obtain ⟨n,f,t⟩:=w k N
  exact ⟨_,_,posDen ha n,t,g n f⟩
end Mirror59.Pencil.Taylor
namespace Mirror59.Pencil.Hermite
open Taylor
def diff (x:Int) (f:Seq):Seq:=fun k=> f (k+1)-x*f k
def rep (x:Int):Nat→ Seq→ Seq
  | 0,f=> f
  | n+1,f=> diff x (rep x n f)
theorem swap (x y:Int) (f:Seq):diff x (diff y f)= diff y (diff x f):=by
  funext k
  simp only [diff];grind only
theorem swapRep (x y:Int) (n:Nat) (f:Seq) :
    rep x n (diff y f)= diff y (rep x n f):=by
  induction n with
  | zero=> rfl
  | succ n ih=> rw [rep,rep,ih,swap]
theorem commute (x y:Int) (m n:Nat) (f:Seq) :
    rep x m (rep y n f)= rep y n (rep x m f):=by
  induction n with
  | zero=> rfl
  | succ n ih=> rw [rep,rep,swapRep,ih]
theorem repLinear (x v w:Int) (m:Nat) (f g:Seq) :
    rep x m (fun i=> v*f i - w*g i)= fun i=> v*rep x m f i - w*rep x m g i:=by
  induction m with
  | zero=> rfl
  | succ m ih =>
    simp only [rep,ih]
    funext k
    simp only [diff]
    grind only
theorem repDiv {d:Int} {f:Seq} (x:Int) (m:Nat) (h:∀ k,d∣ f k) :
    ∀ k,d∣ rep x m f k:=by
  induction m with
  | zero=> exact h
  | succ m ih =>
    intro k
    exact Int.dvd_sub (ih _) (Int.dvd_mul_of_dvd_right (ih _))
def moment (a j:Nat):Seq:=fun k=>(num a j k:Int)
def R (a j r:Nat):=rep j r (moment a j)
theorem raw (a j k:Nat):moment a j (k+1) =
    (a:Int)*(k+1)*moment a j k+(j:Int)^(k+1):=by
  simp only [moment,num,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_one]
theorem Rstep (a j r k:Nat) :
    R a j (r+1) k= R a j r (k+1) - j* R a j r k:=rfl
theorem discrete (a j r:Nat) :
    R a j (r+1) 0=(a:Int)*(r+1)*R a j r 0 ∧
    ∀ k:Nat,R a j (r+1) (k+1) =
      (a:Int)*(r+1)*R a j r (k+1)+ a*(k+1)*R a j (r+1) k:=by
  induction r with
  | zero =>
    have base (k:Nat):R a j 0 k= moment a j k:=rfl
    constructor
    · rw [Rstep,base,base,raw]
      have x:moment a j 0=1:=rfl
      simp only [Int.cast_ofNat_Int,Int.zero_add,Int.mul_one,x,Nat.zero_add,Int.pow_one,
          Int.add_sub_cancel]
    · intro k
      rw [Rstep,Rstep,base,base,base,raw]
      have e:=raw a j k
      rw [Int.pow_succ (j:Int) (k+1)]
      simp only [Int.natCast_add,Int.natCast_zero,Int.natCast_one]
      grind only
  | succ r ih =>
    constructor
    · have h:=ih.1
      have s:=ih.2 0
      have j0:=Rstep a j r 0
      rw [Rstep]
      simp only [Int.natCast_add,Int.natCast_zero,Int.natCast_one] at *
      grind only
    · intro k
      have x:=ih.2 k
      have y:=ih.2 (k+1)
      have t:=Rstep a j r (k+1)
      rw [Rstep,Rstep a j (r+1) k]
      simp only [Int.natCast_add,Int.natCast_one] at *
      grind only
theorem divMoment (a j r:Nat):∀ k,(fact r:Int)∣ R a j r k:=by
  induction r with
  | zero=> intro n; simp only [fact,Int.cast_ofNat_Int,Int.one_dvd]
  | succ r ih =>
    have part (k:Nat):(fact (r+1):Int)∣(a:Int)*(r+1)*R a j r k:=by
      obtain ⟨u,t⟩:=ih k
      refine ⟨(a:Int)*u,?_⟩
      rw [t,fact,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
      grind only
    intro k
    induction k with
    | zero=> rw [(discrete a j r).1]; exact part _
    | succ k h =>
      rw [(discrete a j r).2]
      exact Int.dvd_add (part _) (Int.dvd_mul_of_dvd_right h)
end Mirror59.Pencil.Hermite
namespace Mirror59.Pencil.Hermite
open Taylor
def applyAt (b n:Nat) (f:Seq):=
  rep ((2*b:Nat):Int) (n+1) (rep b (n+1) (rep 0 n f)) 0
def weight (a b n j:Nat):=applyAt b n (moment a j)
def marker (a b n:Nat):=
  (-((2*b:Nat):Int))^(n+1)*(-(b:Int))^(n+1)*(a:Int)^n
theorem weightOne (a b n:Nat):(fact (n+1):Int)∣ weight a b n b:=by
  unfold weight applyAt
  rw [commute (b:Int) 0]
  exact repDiv _ _ (repDiv _ _ (divMoment a b (n+1))) 0
theorem weightTwo (a b n:Nat):(fact (n+1):Int)∣ weight a b n (2*b):=by
  unfold weight applyAt
  rw [commute _ (b:Int),commute _ 0]
  exact repDiv _ _ (repDiv _ _ (divMoment a (2*b) (n+1))) 0
theorem repZero (n:Nat) (f:Seq) (k:Nat):rep 0 n f k=f (k+n):=by
  induction n generalizing k with
  | zero=> rfl
  | succ n ih =>
    rw [rep,diff,Int.zero_mul,Int.sub_zero,ih,show k+1+n=k+(n+1) by omega]
theorem atZero (a n:Nat):moment a 0 n=den a n:=by
  induction n with
  | zero=> simp only [moment,num,Int.cast_ofNat_Int,den,Nat.pow_zero,fact,Nat.mul_one]
  | succ n ih =>
    rw [raw,ih,denStep,Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_one]
    simp only [Int.cast_ofNat_Int,Int.pow_succ,Int.mul_zero,Int.add_zero]
theorem shiftResidue {z:Int} {f:Seq} (h:∀ k,z∣ f (k+1)) (x:Int) (m:Nat) :
    (∀ k,z∣ rep x m f (k+1))∧ z∣ rep x m f 0 - (-x)^m*f 0:=by
  induction m with
  | zero =>
    refine ⟨h,?_⟩
    simp only [rep,Int.pow_zero,Int.one_mul,Int.sub_self,Int.dvd_zero]
  | succ m ih =>
    constructor
    · intro k
      exact Int.dvd_sub (ih.1 (k+1)) (Int.dvd_mul_of_dvd_right (ih.1 _))
    have j:rep x (m+1) f 0 - (-x)^(m+1)*f 0 =
        rep x m f 1 - x*(rep x m f 0 - (-x)^m*f 0):=by
      rw [rep,diff,Int.pow_succ]
      grind only
    rw [j]
    exact Int.dvd_sub (ih.1 0) (Int.dvd_mul_of_dvd_right ih.2)
theorem residue (a b n:Nat) :
    (fact (n+1):Int)∣ weight a b n 0 - fact n* marker a b n:=by
  let f:=rep 0 n (moment a 0)
  have hi (k:Nat):(fact (n+1):Int)∣ f (k+1):=by
    unfold f
    rw [repZero,atZero,show k+1+n=n+1+k by omega,den,splitSeg (n+1) k,Int.natCast_mul,Int.natCast_mul]
    exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_right _ _)
  have f0:f 0=(a:Int)^n*(fact n:Int):=by
    unfold f
    rw [repZero,Nat.zero_add,atZero,den,Int.natCast_mul,Int.natCast_pow]
  obtain ⟨v,g⟩:=shiftResidue hi b (n+1)
  have e:=(shiftResidue v ((2*b:Nat):Int) (n+1)).2
  let t:=(-((2*b:Nat):Int))^(n+1)
  rw [f0] at g
  have u:(fact (n+1):Int)∣ t*(rep b (n+1) f 0 - (-(b:Int))^(n+1)*((a:Int)^n*fact n)):=
    Int.dvd_mul_of_dvd_right g
  have j:=Int.dvd_add e u
  change (fact (n+1):Int)∣ weight a b n 0 - t*rep b (n+1) f 0 +
    t*(rep b (n+1) f 0 - (-(b:Int))^(n+1)*((a:Int)^n*fact n)) at j
  have eq (s y A B c:Int):s - t*y+ t*(y - A*(B*c))= s - c*(t*A*B):=by grind only
  rw [eq] at j
  exact j
def combo (a b n:Nat) (A B C:Int):=
    A*weight a b n 0+ B*weight a b n b+ C*weight a b n (2*b)
theorem congruence (a b n:Nat) (A B C:Int) :
    (fact (n+1):Int)∣ combo a b n A B C - (fact n:Int)*(A*marker a b n):=by
  have e:combo a b n A B C - (fact n:Int)*(A*marker a b n) =
      A*(weight a b n 0 - (fact n:Int)*marker a b n) +
      B*weight a b n b+ C*weight a b n (2*b):=by unfold combo;grind only
  rw [e]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_mul_of_dvd_right (residue a b n))
    (Int.dvd_mul_of_dvd_right (weightOne a b n))) (Int.dvd_mul_of_dvd_right (weightTwo a b n))
end Mirror59.Pencil.Hermite
namespace Mirror59.Pencil.Hermite
def base (a b:Nat) (A:Int):=A.natAbs*((2*b)*b*a)
theorem avoid {a b n:Nat} {A:Int} (hn:0<n) (p:base a b A∣ n) :
    ¬ ((n+1:Nat):Int)∣ A* marker a b n:=by
  have c:Nat.Coprime (base a b A) (n+1):=by
    obtain ⟨k,e⟩:=p
    unfold Nat.Coprime
    rw [e,Nat.add_comm,Nat.gcd_add_mul_left_right]
    simp only [Nat.gcd_one_right]
  unfold base at c
  have ac:=c.coprime_mul_right
  have x:=c.coprime_mul_left
  have u:=x.coprime_mul_right.coprime_mul_right
  have v:=x.coprime_mul_right.coprime_mul_left
  have w:=x.coprime_mul_left
  have e:=ac.mul_left (((u.pow_left (n+1)).mul_left (v.pow_left (n+1))).mul_left (w.pow_left n))
  intro h
  have hd:=Int.ofNat_dvd_left.mp h
  simp only [marker,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast] at hd
  have z:=e.symm.eq_one_of_dvd hd
  omega
theorem nonzero {a b n:Nat} {A:Int} (hn:0<n) (p:base a b A∣ n) (B C:Int) :
    combo a b n A B C≠0:=by
  intro h
  obtain ⟨u,v⟩:=congruence a b n A B C
  rw [h,Int.zero_sub,fact,Int.natCast_mul] at v
  have z:(fact n:Int)≠0:=by
    have f:=CF.posFact n
    omega
  apply avoid hn p
  refine ⟨-u,Int.eq_of_mul_eq_mul_left z ?_⟩
  rw [Int.mul_assoc _ _ u] at v
  rw [Int.mul_neg,Int.mul_neg,←v,Int.neg_neg]
theorem lower {a b n:Nat} {A:Int} (hn:0<n) (p:base a b A∣ n) (B C:Int) :
    fact n ≤ (combo a b n A B C).natAbs:=by
  have h:=congruence a b n A B C
  have d:(fact n:Int)∣(fact (n+1):Int):=by
    rw [fact,Int.natCast_mul]
    exact Int.dvd_mul_right _ _
  have e:=Int.dvd_trans d h
  have t:=Int.dvd_add e (Int.dvd_mul_right (fact n:Int) (A*marker a b n))
  rw [Int.sub_add_cancel] at t
  have nz:=nonzero hn p B C
  exact Nat.le_of_dvd (by omega) (Int.ofNat_dvd_left.mp t)
end Mirror59.Pencil.Hermite
namespace Mirror59.Pencil.Hermite
open Taylor
def tail (a j n k:Nat):=moment a j n*(den a k:Int) - (den a n:Int)* moment a j k
theorem update (a j n k:Nat) :
    tail a j (n+1) k=(a:Int)*(n+1)*tail a j n k+(j:Int)^(n+1)*(den a k:Int):=by
  rw [tail,raw,denStep,Int.natCast_mul,Int.natCast_mul,Int.natCast_add,Int.natCast_one,tail]
  grind only
theorem paired (a j k i:Nat) :
    (tail a j (k+i) k).natAbs ≤ j^k* a^k* seg i k* num a j i:=by
  induction i with
  | zero =>
    have h:tail a j k k=0:=by unfold tail; rw [Int.mul_comm,Int.sub_self]
    rw [Nat.add_zero,h];exact Nat.zero_le _
  | succ i ih =>
    rw [Nat.add_succ,update,num]
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    simp only [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow]
    rw [←Int.natCast_one,←Int.natCast_add,Int.natAbs_natCast,
        Nat.mul_add (_* seg _ _)]
    apply Nat.add_le_add
    · refine Nat.le_trans (Nat.mul_le_mul_left _ ih) ?_
      have l:=segStep i k
      rw [Nat.add_comm i k] at l
      exact Nat.le_of_eq (by
        calc
          _= a* j^k* a^k*((k+i+1)*seg i k)* num a j i:=by
            simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _= _:=by rw [←l];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
    · have h:fact k ≤ seg (i+1) k:=by
        have z:=splitSeg 0 k
        rw [Nat.zero_add,fact,Nat.one_mul] at z
        rw [z];exact segMono (Nat.zero_le _) _
      rw [den,Nat.add_assoc k i,Nat.pow_add]
      refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) ?_
      exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
theorem boundTail {a:Nat} (ha:0<a) (j n k:Nat) (h:k≤n) :
    (tail a j n k).natAbs ≤ j^k*(ceiling a j* den a n):=by
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  refine Nat.le_trans (paired a j k i) (Nat.le_trans
    (Nat.mul_le_mul_left _ (numBound ha j i)) ?_)
  have e:den a (k+i)=a^k* seg i k* den a i:=by
    unfold den
    rw [Nat.pow_add,Nat.add_comm k i,splitSeg]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [e]
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
end Mirror59.Pencil.Hermite
namespace Mirror59.Pencil.Hermite
open Taylor
theorem repBound {D j M B:Nat} {f:Seq} {x:Int}
    (hx:j+x.natAbs ≤ M) (h:∀ k,k≤D→(f k).natAbs ≤ j^k*B)
    (m k:Nat) (hk:k+m ≤ D) :
    (rep x m f k).natAbs ≤ j^k*(M^m*B):=by
  induction m generalizing k with
  | zero =>
    rw [rep,Nat.pow_zero,Nat.one_mul]
    exact h _ hk
  | succ m ih =>
    rw [rep,diff]
    refine Nat.le_trans (Int.natAbs_sub_le _ _) ?_
    rw [Int.natAbs_mul]
    refine Nat.le_trans (Nat.add_le_add (ih (k+1) (by omega))
      (Nat.mul_le_mul_left _ (ih k (by omega)))) ?_
    rw [Nat.pow_succ,Nat.pow_succ]
    have e (X Y:Nat) :
        X*j*Y+ x.natAbs*(X*Y)= X*((j+x.natAbs)*Y):=by grind only
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hx)) ?_
    exact Nat.le_of_eq (by simp only [Nat.mul_left_comm,Nat.mul_comm])
theorem linear (a b n j N:Nat) :
    applyAt b n (tail a j N) =
      moment a j N* weight a b n 0 - (den a N:Int)*weight a b n j:=by
  have e:tail a j N= fun k=> moment a j N* moment a 0 k - (den a N:Int)*moment a j k:=by
    funext k
    rw [tail,atZero]
  unfold weight applyAt
  rw [e,repLinear,repLinear,repLinear]
theorem evaluationBound {a j:Nat} (ha:0<a) (b n N:Nat)
    (hj:j≤2*b) (hn:3*n+2≤N) :
    (moment a j N* weight a b n 0 - (den a N:Int)*weight a b n j).natAbs ≤
    (4*b)^(3*n+2)*(ceiling a j* den a N):=by
  let B:=ceiling a j* den a N
  have t:=boundTail ha j N
  have x (k:Nat) (hk:k≤2*n+2) :
      (rep 0 n (tail a j N) k).natAbs ≤ j^k*((4*b)^n*B):=
    repBound (by omega) t _ _ (by omega)
  have y (k:Nat) (hk:k≤n+1) :
      (rep (b:Int) (n+1) (rep 0 n (tail a j N)) k).natAbs ≤ j^k*((4*b)^(n+1)*((4*b)^n*B)):=
    repBound (by omega) x _ _ (by omega)
  have z:=repBound (x:=((2*b:Nat):Int)) (M:=4*b) (by omega) y (n+1) 0 (by omega)
  rw [←linear]
  unfold applyAt
  rw [Nat.pow_zero,Nat.one_mul,←Nat.mul_assoc,←Nat.mul_assoc,←Nat.pow_add,
    ←Nat.pow_add,show n+1+(n+1)+n=3*n+2 by omega] at z
  exact z
end Mirror59.Pencil.Hermite
namespace Mirror59.Pencil.Hermite
open Taylor
def relation (a b:Nat) (A B C:Int) (N:Nat):=
  A*(den a N:Int)+ B*moment a b N+ C*moment a (2*b) N
def cost (a b:Nat) (B C:Int):=
  B.natAbs* ceiling a b+ C.natAbs* ceiling a (2*b)
theorem combineEstimate {a:Nat} (ha:0<a) (b n N:Nat) (hn:3*n+2 ≤ N)
    (A B C:Int) :
    (relation a b A B C N* weight a b n 0 - (den a N:Int)*combo a b n A B C).natAbs ≤
      (4*b)^(3*n+2)*cost a b B C*den a N:=by
  have e:relation a b A B C N* weight a b n 0 - (den a N:Int)*combo a b n A B C =
      B*(moment a b N* weight a b n 0 - (den a N:Int)*weight a b n b) +
      C*(moment a (2*b) N* weight a b n 0 - (den a N:Int)*weight a b n (2*b)):=by
    unfold relation combo
    grind only
  rw [e]
  refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
  rw [Int.natAbs_mul,Int.natAbs_mul]
  refine Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (evaluationBound (j:=b) ha b n N (by omega) hn))
    (Nat.mul_le_mul_left _ (evaluationBound (j:=2*b) ha b n N (by omega) hn))) ?_
  rw [cost,Nat.mul_add ((4*b)^_),Nat.add_mul]
  exact Nat.le_of_eq (by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm])
theorem chooseIndex {a b:Nat} (ha:0<a) (hb:0<b)
    {A:Int} (hA:A≠0) (B C:Int) :
    ∃ n:Nat,(4*b)^(3*n+2)*cost a b B C < (combo a b n A B C).natAbs:=by
  let r:=(4*b)^3
  let s:=(4*b)^2*cost a b B C
  obtain ⟨k,hk,f⟩:=factorialWins r (s+1)
  have u:0 < base a b A:=Nat.mul_pos (by omega)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hb) hb) ha)
  let n:=base a b A* k
  have le:k≤n:=Nat.le_mul_of_pos_left _ u
  have j:=f n le
  have p:0<r^n:=Nat.pow_pos (Nat.pow_pos (Nat.mul_pos (by decide) hb))
  refine ⟨n,Nat.lt_of_lt_of_le ?_ (lower (by omega) (Nat.dvd_mul_right _ _) B C)⟩
  apply Nat.lt_of_lt_of_le _ j
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self s) p
theorem separated {a b:Nat} (ha:0<a) (hb:0<b)
    {A:Int} (hA:A≠0) (B C:Int) :
    ∃ D M:Nat,∀ N,M≤N →
      den a N ≤ (relation a b A B C N).natAbs* D:=by
  obtain ⟨n,g⟩:=chooseIndex ha hb hA B C
  refine ⟨(weight a b n 0).natAbs,3*n+2,fun N hn=> ?_⟩
  have u:=combineEstimate ha b n N hn A B C
  have v:=Int.natAbs_sub_le (relation a b A B C N* weight a b n 0)
    (relation a b A B C N* weight a b n 0 - (den a N:Int)*combo a b n A B C)
  have e (x y:Int):x - (x-y)= y:=by omega
  rw [e,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Nat.mul_comm (den a N)] at v
  have y:=Nat.mul_le_mul_right (den a N) g
  rw [Nat.succ_mul] at y
  omega
end Mirror59.Pencil.Hermite
namespace AffineGeometry59
abbrev Vec:=Int × Int
abbrev Tab:=Vec × Vec
def advance (Y:Tab) (d:Int):Tab:=((Y.1.1*d+Y.2.1,Y.1.2*d+Y.2.2),Y.1)
def frame (g:Nat→ Int):Nat→ Tab
  | 0=>((1,0),(0,1))
  | n+1=> advance (frame g n) (g n)
def det (Y:Tab):Int:=Y.1.1* Y.2.2 - Y.2.1* Y.1.2
variable {g:Nat→ Int}
theorem unimodular (g:Nat→ Int) (n:Nat):(det (frame g n)).natAbs=1:=by
  induction n with
  | zero=> rfl
  | succ n h =>
    have e:det (frame g (n+1))= - det (frame g n):=by
      simp only [frame,advance,det]; grind only
    rw [e,Int.natAbs_neg,h]
theorem ordered (hg:∀ i,1 ≤ g i) (n:Nat):let Y:=frame g (n+1)
    1 ≤ Y.1.1∧1 ≤ Y.2.1∧1 ≤ Y.1.2∧0 ≤ Y.2.2∧ Y.2.2 ≤ Y.1.2:=by
  induction n with
  | zero=> simp only [frame,advance,Int.one_mul,Int.add_zero,Int.zero_mul,Int.zero_add,hg,
      Std.le_refl,Int.zero_le_ofNat,and_self]
  | succ n h =>
    have xp:=Int.mul_le_mul_of_nonneg_left (hg (n+1)) (Int.le_trans (by decide:(0:Int)≤1) h.1)
    have xq:=Int.mul_le_mul_of_nonneg_left (hg (n+1)) (Int.le_trans (by decide:(0:Int)≤1) h.2.2.1)
    rw [Int.mul_one] at xp xq
    dsimp only [frame,advance] at h xp xq ⊢
    omega
theorem qbound (hg:∀ i,1 ≤ g i) (n:Nat) :
    (n:Int)+1 ≤ (frame g (n+2)).1.2:=by
  induction n with
  | zero=> exact (ordered hg 1).2.2.1
  | succ n ih =>
    have h:=(ordered hg n).2.2.1
    have k:1 ≤ (frame g (n+2)).1.2:=(ordered hg (n+1)).2.2.1
    have e:=Int.mul_le_mul_of_nonneg_left (hg (n+2)) (Int.le_trans (by decide:(0:Int)≤1) k)
    rw [Int.mul_one] at e
    rw [frame];dsimp only [advance]
    have h':1 ≤ (frame g (n+2)).2.2:=h
    omega
theorem pgrows (hg:∀ i,1 ≤ g i) (n p:Nat) (hn:0<n) (hp:0<p) :
    (frame g n).1.1 < (frame g (n+p)).1.1:=by
  induction p with
  | zero=> omega
  | succ p ih =>
    have h:=ordered hg (n+p-1)
    rw [Nat.sub_add_cancel (by omega:1 ≤ n+p)] at h
    have e:=Int.mul_le_mul_of_nonneg_left (hg (n+p)) (Int.le_trans (by decide:(0:Int)≤1) h.1)
    rw [Int.mul_one] at e
    rw [Nat.add_succ,frame]
    change _ < (frame g (n+p)).1.1* g (n+p)+(frame g (n+p)).2.1
    by_cases z:p=0
    · subst p;simp only [Nat.add_zero] at h e ⊢;omega
    · have m:=ih (by omega);omega
theorem pdet (hg:∀ i,1 ≤ g i) (n p:Nat) (hn:0<n) (hp:0<p) :
    let Y:=frame g (n+p); let X:=frame g n
    Y.1.1* X.2.1 - Y.2.1* X.1.1≠0:=by
  let Y:=frame g (n+p)
  let X:=frame g n
  have xn:=ordered hg (n-1)
  rw [Nat.sub_add_cancel hn] at xn
  have pos:1 ≤ X.1.1:=xn.1
  have strict:X.1.1 < Y.1.1:=pgrows hg n p hn hp
  dsimp only
  intro h
  change Y.1.1* X.2.1 - Y.2.1* X.1.1=0 at h
  have d:Y.1.1∣ X.1.1* det Y:=by
    refine ⟨X.1.1* Y.2.2 - X.2.1* Y.1.2,?_⟩
    unfold det;grind only
  have t:=Int.natAbs_dvd_natAbs.mpr d
  have u:(det Y).natAbs=1:=unimodular g (n+p)
  rw [Int.natAbs_mul,u,Nat.mul_one] at t
  have k:=Nat.le_of_dvd (by omega) t
  omega
end AffineGeometry59
namespace AffineGeometry59
variable {g:Nat→ Int}
def letter (k:Nat) (Y:Tab) (t:Nat × Nat):Tab:=
  advance Y ((t.1+1+k*t.2:Nat):Int)
theorem foldExact (n p k:Nat) (t:Fin p→ Nat × Nat)
    (h:∀ i:Fin p,g (n+i.val)=(((t i).1+1+k*(t i).2:Nat):Int)) :
    frame g (n+p)=(List.ofFn t).foldl (letter k) (frame g n):=by
  induction p generalizing n with
  | zero=> rfl
  | succ p ih =>
    have hs:∀ i:Fin p,g (n+1+i.val) =
        (((t i.succ).1+1+k*(t i.succ).2:Nat):Int):=by
      intro i
      rw [show n+1+i.val=n+i.succ.val by rw [Fin.val_succ]; omega]
      exact h i.succ
    rw [List.ofFn_succ,List.foldl_cons,
      show n+(p+1)= n+1+p by omega,ih (n+1) (fun i=> t i.succ) hs]
    have h0:g n=(((t 0).1+1+k*(t 0).2:Nat):Int):=h 0
    rw [frame,h0];rfl
theorem digits (hg:∀ i,1≤g i) {p off:Nat} (hp:0<p)
    (base:Fin p→ Int) (step:Fin p→ Nat)
    (h:∀ k:Nat,∀ i:Fin p,g (off+k*p+i.val)= base i+(k:Int)*step i) :
    (∀ n,off ≤ n→ g (n+p)= g n) ∨
    ∃ word:List (Nat × Nat),
      (∃ t ∈ word,0 < t.2) ∧
      ∀ k:Nat,frame g (off+2*p+(k+1)*p) =
        word.foldl (letter k) (frame g (off+2*p+k*p)):=by
  by_cases act:∃ i,0<step i
  · right
    let t:Fin p→ Nat × Nat:=fun i=>((base i+2*step i-1).toNat,step i)
    refine ⟨List.ofFn t,?_,?_⟩
    · obtain ⟨i,e⟩:=act
      exact ⟨t i,List.mem_ofFn.mpr ⟨i,rfl⟩,e⟩
    intro k
    rw [Nat.succ_mul k p,←Nat.add_assoc]
    apply foldExact
    intro i
    have a:=hg (off+2*p+i.val)
    rw [h] at a
    have pos:0 ≤ base i+2*step i - 1:=by omega
    rw [show off+2*p+k*p+i.val= off+(2+k)*p+ i.val by rw [Nat.add_mul]; omega,h]
    simp only [t,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg pos]
    grind only
  · left
    intro n hn
    let i:Fin p:=⟨(n-off)%p,Nat.mod_lt _ hp⟩
    let k:=(n-off)/p
    have d:k*p+i.val= n-off:=Nat.div_add_mod' _ _
    have z:step i=0:=by
      have b:¬0 < step i:=fun f=> act ⟨i,f⟩
      omega
    have a:=h k i
    have b:=h (k+1) i
    rw [show off+k*p+i.val= n by omega,z,Int.natCast_zero,Int.mul_zero] at a
    rw [Nat.succ_mul,show off+(k*p+p)+i.val=n+p by omega,z,Int.natCast_zero,Int.mul_zero] at b
    exact b.trans a.symm
end AffineGeometry59
namespace AffineGeometry59
variable {R:Type} [Lean.Grind.CommRing R]
abbrev zz (R:Type) [Lean.Grind.CommRing R] (a:Int):=@Int.cast R Lean.Grind.Ring.intCast a
def err (x:R) (v:Vec):R:=zz R v.1 - x* zz R v.2
theorem advanceError (x:R) (Y:Tab) (d:Int) :
    err x (advance Y d).1= zz R d* err x Y.1+ err x Y.2:=by
  simp only [advance,err,zz,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
  grind only
theorem forward (x:R) (g:Nat→Int) (f:Nat→R)
    (init:zz R (g 0)+ f 0= x)
    (later:∀ n,(zz R (g (n+1))+ f (n+1))* f n=1)
    (n:Nat) :
    err x (frame g (n+1)).1= -(f n* err x (frame g (n+1)).2):=by
  induction n with
  | zero =>
    rw [frame,advanceError]
    change zz R (g 0)* err x (1,0)+ err x (0,1)= -(f 0* err x (1,0))
    simp only [err,zz,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero]
    grind only
  | succ n ih =>
    rw [frame,advanceError]
    change _= -(f (n+1)* err x (frame g (n+1)).1)
    rw [ih]
    have u:=later n
    grind only
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
def box (t:R):Prop:=-1 ≤ t∧ t ≤ 1
theorem contract (z a b:R) (ha:0 ≤ a) (h:a ≤ b) (hx:box (z*b)) :
    box (z*a):=by
  unfold box at *
  have u:=Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  rcases Std.le_total (a:=(0:R)) (b:=z) with s|s
  · have v:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h s
    have w:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ha s
    grind only
  · have m:0 ≤ -z:=by grind only
    have v:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left h m
    have w:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left ha m
    grind only
theorem unitProduct (z w:R) (hz:box z) (hw:box w):box (z*w):=by
  rcases Std.le_total (a:=(0:R)) (b:=w) with h|h
  · apply contract z w 1 h hw.2
    rw [Lean.Grind.Semiring.mul_one]
    exact hz
  · have n:box (z* -w):=by
      apply contract z (-w) 1 (by grind only) (by have:=hw.1;grind only)
      rw [Lean.Grind.Semiring.mul_one]
      exact hz
    unfold box at n ⊢
    grind only
theorem through (x:R) (Y:Tab) (f:R) (hf:0 < f) (hf':f < 1)
    (h:err x Y.1= -(f* err x Y.2))
    (ha:1 ≤ Y.1.2) (hb:0 ≤ Y.2.2) (u:(det Y).natAbs=1) :
    box (err x Y.1* zz R Y.1.2)∧ box (err x Y.2* zz R Y.1.2):=by
  have e:err x Y.2*(zz R Y.1.2+ f* zz R Y.2.2)= -(zz R (det Y)):=by
    simp only [err,det,zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul] at h ⊢
    grind only
  have z:=Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  have s:box (err x Y.2* zz R Y.1.2):=by
    have l:0 ≤ zz R Y.1.2:=Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    have r:0 ≤ zz R Y.2.2:=Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ hb
    have p:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left r (Std.le_of_lt hf)
    apply contract _ _ (zz R Y.1.2+ f* zz R Y.2.2) l (by grind only)
    rw [e];unfold box
    have k:det Y=1∨ det Y= -1:=by omega
    rcases k with k|k <;> rw [k] <;> simp only [zz,Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_neg] <;> grind only
  refine ⟨?_,s⟩
  have t:=unitProduct (-f) _ (by unfold box;grind only) s
  rw [h]
  rw [show -(f* err x Y.2)* zz R Y.1.2= -f*(err x Y.2* zz R Y.1.2) by grind only]
  exact t
def Short (x:R) (g:Nat→Int):Prop:=∀ n,0<n →
    box (err x (frame g n).1* zz R (frame g n).1.2) ∧
    box (err x (frame g n).2* zz R (frame g n).1.2)
theorem pointwise (x:R) (g:Nat→Int) (f:Nat→R)
    (hg:∀ i,1 ≤ g i)
    (hf:∀ n,0 < f n∧ f n < 1)
    (init:zz R (g 0)+ f 0= x)
    (later:∀ n,(zz R (g (n+1))+ f (n+1))* f n=1) :
    Short x g:=by
  intro n hn
  cases n with
  | zero=> exact (Nat.not_lt_zero _ hn).elim
  | succ n =>
    have h:=ordered hg n
    exact through _ _ _ (hf n).1 (hf n).2 (forward x g f init later n)
      h.2.2.1 h.2.2.2.1 (unimodular _ _)
end AffineGeometry59
namespace AffineGeometry59
variable {R:Type} [Lean.Grind.CommRing R]
def chord (x:R) (Y X:Tab):R:=err x Y.1* err x X.2 - err x Y.2* err x X.1
theorem flip (x:R) (Y X:Tab) (d:Int) :
    chord x (advance Y d) (advance X d)= -chord x Y X:=by
  unfold chord
  rw [advanceError,advanceError]
  change _* err x X.1 - err x Y.1* _= _
  grind only
theorem slides (x:R) (g:Nat→Int) (n p:Nat)
    (s:∀ i,n ≤ i→ g (i+p)= g i) (k:Nat) :
    let z:=chord x (frame g (n+p)) (frame g n)
    let w:=chord x (frame g (n+k+p)) (frame g (n+k))
    w= z∨ w= -z:=by
  induction k with
  | zero=> exact Or.inl rfl
  | succ k ih =>
    dsimp only at ih ⊢
    rw [show n+(k+1)+ p= n+k+p+1 by omega,Nat.add_succ n k,
        frame,frame,s (n+k) (by omega),flip]
    rcases ih with e|e
    · exact Or.inr (congrArg Neg.neg e)
    · rw [e,Lean.Grind.AddCommGroup.neg_neg];exact Or.inl rfl
theorem poly (x:R) (Y X:Tab) (e:chord x Y X=0)
    (h:Y.1.1* X.2.1 - Y.2.1* X.1.1≠0) :
    ∃ A B C:Int,A≠0∧ zz R A+ zz R B*x+ zz R C*(x*x)=0:=by
  refine ⟨_,Y.2.1*X.1.2+Y.2.2*X.1.1-(Y.1.1*X.2.2+Y.1.2*X.2.1),
      Y.1.2*X.2.2-Y.2.2*X.1.2,h,?_⟩
  simp only [chord,err,zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_add,
      Lean.Grind.Ring.intCast_mul] at e ⊢
  grind only
variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
variable {x:R} {g:Nat→Int}
theorem qone (hg:∀ i,1 ≤ g i) {n:Nat} (hn:0<n) :
    1 ≤ zz R (frame g n).1.2:=by
  have h:=(ordered hg (n-1)).2.2.1
  rw [Nat.sub_add_cancel hn] at h
  have t:0 ≤ zz R ((frame g n).1.2 - 1):=
    Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  simp only [zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_one] at t
  grind only
theorem onescale {q z:R} (hq:1 ≤ q) (h:box (z*q)):box z:=by
  have v:=contract z 1 q (Std.le_of_lt Lean.Grind.OrderedRing.zero_lt_one) hq h
  rw [Lean.Grind.Semiring.mul_one] at v
  exact v
theorem smallChord (hg:∀ i,1 ≤ g i) (errBound:Short x g)
    (n p:Nat) (hn:0<n) :
    let z:=chord x (frame g (n+p)) (frame g n)
    let q:=zz R (frame g n).1.2;
    -2 ≤ z*q∧ z*q ≤ 2:=by
  have q:=qone (R:=R) hg (show 0<n+p by omega)
  have u:=errBound (n+p) (by omega)
  have v:=errBound n hn
  have a:=unitProduct _ _ (onescale q u.1) v.2
  have b:=unitProduct _ _ (onescale q u.2) v.1
  dsimp only [chord]
  unfold box at a b
  grind only
def Large (R:Type) [Lean.Grind.CommRing R] [LT R]:Prop:=
  ∀ t:R,0<t→ ∃ k:Nat,2 < t*zz R (k:Int)
theorem driven (h:Large R) (f:Nat→R)
    (a:∀ k:Nat,zz R (k:Int) ≤ f k) {t:R} (b:∀ k,t*f k ≤ 2):t ≤ 0:=by
  by_cases p:0<t
  · obtain ⟨k,w⟩:=h t p
    have u:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (a k) (Std.le_of_lt p)
    have d:=b k
    grind only
  · grind only
theorem periodic (h:Large R) (hg:∀ i,1 ≤ g i) (errBound:Short x g)
    (off p:Nat) (hp:0<p) (s:∀ i,off ≤ i→ g (i+p)= g i) :
    ∃ A B C:Int,A≠0∧ zz R A+ zz R B*x+ zz R C*(x*x)=0:=by
  let n:=off+2
  have hn:0 < n:=by unfold n; omega
  let z:=chord x (frame g (n+p)) (frame g n)
  let f:=fun k:Nat=> zz R (frame g (n+k)).1.2
  have a:∀ k:Nat,zz R (k:Int) ≤ f k:=by
    intro k
    have d:=qbound hg (off+k)
    rw [show off+k+2=n+k by unfold n;omega] at d
    have l:0 ≤ zz R ((frame g (n+k)).1.2 - k):=
      Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
    simp only [zz,Lean.Grind.Ring.intCast_sub] at l
    unfold f;grind only
  have u:∀ k,-2 ≤ z*f k∧ z*f k ≤ 2:=by
    intro k
    have e:=smallChord hg errBound (n+k) p (by omega)
    dsimp only at e
    have w:=slides x g n p (fun i hi=> s i (by unfold n at hi;omega)) k
    rcases w with w|w
    · rw [w] at e;exact e
    · rw [w] at e
      unfold z f;grind only
  have up:=driven h f a (t:=z) (fun k=>(u k).2)
  have lo:=driven h f a (t:=-z) (fun k=> by have b:=(u k).1;grind only)
  have e:z=0:=by grind only
  exact poly _ _ _ e (pdet hg n p hn hp)
end AffineGeometry59
namespace AffineGeometry59
variable {R:Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
def Tiny (R:Type) [Lean.Grind.CommRing R] [LT R]:Prop:=
  ∀ d:R,0<d→ ∃ u:R,0<u∧ u*d=1
theorem slack (t d q b:R) (hd:0 ≤ d) (hq:d ≤ q) (e:b*(q*q)=1)
    (l : -b ≤ t) (r:t ≤ b):box (t*(d*q)):=by
  have z:0 ≤ q:=Std.le_trans hd hq
  have u:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hd z
  have v:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right hq z
  have w:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right z z
  have w':0 ≤ q*q:=by grind only
  apply contract _ _ _ (by grind only) v
  have a:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right l w'
  have c:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right r w'
  unfold box;grind only
theorem project (u v:Nat) (hv:0 < v) (y:R)
    (eq:y* zz R v= zz R u) (T:Vec) (q:Int)
    (l : -2 ≤ err y T* zz R q) (r:err y T* zz R q ≤ 2) :
    (T.1*v - T.2*u).natAbs* q.natAbs ≤ 2*v:=by
  let m:=(T.1*v - T.2*u)* q
  have e:zz R m= err y T* zz R q* zz R v:=by
    simp only [m,err,zz,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul]
    grind only
  have w:0 ≤ zz R v:=Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have a:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right l w
  have b:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right r w
  have lo : -(2*(v:Int)) ≤ m:=by
    apply Lean.Grind.OrderedRing.le_of_intCast_le_intCast (R:=R)
    change zz R (-(2*(v:Int))) ≤ zz R m
    rw [e];simp only [zz,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_mul]
    grind only
  have hi:m ≤ 2*(v:Int):=by
    apply Lean.Grind.OrderedRing.le_of_intCast_le_intCast (R:=R)
    change zz R m ≤ zz R (2*(v:Int))
    rw [e];simp only [zz,Lean.Grind.Ring.intCast_mul]
    grind only
  rw [←Int.natAbs_mul]
  change m.natAbs ≤ _
  omega
theorem robust (x:R) (T:Vec) (q:Int) (hd:0 ≤ T.2) (hq:T.2 ≤ q)
    (hx:box (err x T* zz R q)) (b:R) (e:b*(zz R q*zz R q)=1)
    (u v:Nat) (hv:0<v) (y:R) (eq:y* zz R v= zz R u)
    (l : -b ≤ y-x) (r:y-x ≤ b) :
    (T.1*v - T.2*u).natAbs* q.natAbs ≤ 2*v:=by
  have d:0 ≤ zz R T.2:=Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ hd
  have z:0 ≤ zz R (q-T.2):=Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have m:zz R T.2 ≤ zz R q:=by
    simp only [zz,Lean.Grind.Ring.intCast_sub] at z;grind only
  have a:=slack _ _ _ _ d m e l r
  unfold box at a hx
  unfold err at hx
  apply project u v hv y eq T q <;> unfold err <;> grind only
end AffineGeometry59
namespace AffineGeometry59
variable {R:Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
def Window (x:R) (Y:Tab):Prop:=
  ∃ b:R,0<b∧ ∀ u v:Nat,0<v→ ∀ y:R,y* zz R v= zz R u →
    -b ≤ y-x→ y-x ≤ b →
      (Y.1.1*v - Y.1.2*u).natAbs* Y.1.2.natAbs ≤ 2*v ∧
      (Y.2.1*v - Y.2.2*u).natAbs* Y.1.2.natAbs ≤ 2*v
theorem neighborhood {x:R} {g:Nat→Int} (t:Tiny R) (hg:∀ i,1≤g i)
    (errBound:Short x g) (n:Nat) (hn:0<n):Window x (frame g n):=by
  have q:=qone (R:=R) hg hn
  have h:0 < zz R (frame g n).1.2:=Std.lt_of_lt_of_le Lean.Grind.OrderedRing.zero_lt_one q
  have h':=Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h h
  rw [Lean.Grind.Semiring.mul_zero] at h'
  obtain ⟨b,bp,e⟩:=t _ h'
  have s:=(ordered hg (n-1)).2.2
  rw [Nat.sub_add_cancel hn] at s
  obtain ⟨r,w⟩:=errBound n hn
  refine ⟨b,bp,?_⟩
  intro u v hv y eq l a
  exact ⟨robust _ _ _ (by omega) (Std.le_refl _) r _ e _ _ hv _ eq l a,
    robust _ _ _ s.2.1 s.2.2 w _ e _ _ hv _ eq l a⟩
theorem regular (large:Large R) (tiny:Tiny R) (x:R) (g:Nat→Int) (f:Nat→R)
    (hg:∀ i,1 ≤ g i) (hf:∀ n,0 < f n∧ f n < 1)
    (init:zz R (g 0)+ f 0= x)
    (later:∀ n,(zz R (g (n+1))+ f (n+1))* f n=1)
    (p off:Nat) (hp:0<p) (base:Fin p→ Int) (step:Fin p→ Nat)
    (h:∀ k:Nat,∀ i:Fin p,g (off+k*p+i.val)= base i+(k:Int)*step i) :
    (∃ A B C:Int,A≠0∧ zz R A+ zz R B*x+ zz R C*(x*x)=0) ∨
    ∃ (word:List (Nat × Nat)) (W:Nat→ Tab),
      let X:=W 0
      (∃ t ∈ word,0<t.2)∧0 < X.1.2∧0 ≤ X.2.2∧ X.2.2 ≤ X.1.2 ∧
      (det X).natAbs=1 ∧
      (∀ k:Nat,W (k+1)= word.foldl (letter k) (W k)) ∧
      (∀ k:Nat,Window x (W k)):=by
  have errBound:=pointwise x g f hg hf init later
  rcases digits hg hp base step h with s|⟨word,u,a⟩
  · exact Or.inl (periodic large hg errBound off p hp s)
  right
  let m:=off+2*p+0*p
  have hm:0 < m:=by unfold m;omega
  have q:=(ordered hg (m-1)).2.2
  rw [Nat.sub_add_cancel hm] at q
  refine ⟨word,fun k=> frame g (off+2*p+k*p),u,?_,q.2.1,q.2.2,
    unimodular _ _,a,?_⟩
  · change 0 < (frame g m).1.2
    exact Int.lt_of_lt_of_le (by decide:(0:Int)<1) q.1
  · intro k
    exact neighborhood tiny hg errBound _ (by omega)
end AffineGeometry59
namespace AffineGeometry59
theorem allSome {S:Type} (a:Nat→Option S)
    (stops:∀ i,a i= none→ a (i+1)= none)
    (g:S→Int) {p off:Nat} (hp:0 < p)
    (base:Fin p→Int) (step:Fin p→Nat)
    (h:∀ k:Nat,∀ i:Fin p,(a (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)) (n:Nat) :
    ∃ v,a n= some v:=by
  cases eq:a n with
  | some v=> exact ⟨v,rfl⟩
  | none =>
    have hk:∀ k:Nat,a (n+k)= none:=by
      intro k
      induction k with
      | zero=> exact eq
      | succ k ih=> exact stops _ ih
    have l:n ≤ off+n*p:=by
      have t:=Nat.mul_le_mul_left n hp
      omega
    have f:a (off+n*p)= none:=by
      have e:=hk (off+n*p-n)
      rwa [Nat.add_sub_of_le l] at e
    have j:=h n ⟨0,hp⟩
    dsimp only [Nat.add_zero] at j
    rw [f] at j
    contradiction
variable {R:Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem streamGeometry (large:Large R) (tiny:Tiny R) (x:R) {S:Type}
    (a:Nat→Option S) (g:S→Int) (f:S→R)
    (stops:∀ i,a i= none→ a (i+1)= none)
    (head:∀ u,a 0= some u→1 ≤ g u∧ zz R (g u)+ f u= x)
    (parts:∀ n u,a n= some u→0 ≤ f u∧ f u < 1)
    (succ:∀ n u v,a n= some u→ a (n+1)= some v →
        f u≠0∧1 ≤ g v∧(zz R (g v)+ f v)*f u=1)
    (p off:Nat) (hp:0 < p) (base:Fin p→Int) (step:Fin p→Nat)
    (h:∀ k:Nat,∀ i:Fin p,(a (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)) :
    (∃ A B C:Int,A≠0∧ zz R A+ zz R B*x+ zz R C*(x*x)=0) ∨
    ∃ (word:List (Nat × Nat)) (W:Nat→ Tab),
      let X:=W 0
      (∃ t ∈ word,0<t.2)∧0 < X.1.2∧0 ≤ X.2.2∧ X.2.2 ≤ X.1.2 ∧
      (det X).natAbs=1 ∧
      (∀ k:Nat,W (k+1)= word.foldl (letter k) (W k)) ∧
      (∀ k:Nat,Window x (W k)):=by
  have s:=allSome a stops g hp base step h
  let r:=fun n=> Classical.choose (s n)
  have t:∀ n,a n= some (r n):=fun n=> Classical.choose_spec (s n)
  have u:=head _ (t 0)
  have d:=fun n=> succ _ _ _ (t n) (t (n+1))
  refine regular large tiny x (fun n=> g (r n)) (fun n=> f (r n))
     ?_ ?_ u.2 (fun n=>(d n).2.2) p off hp base step ?_
  · intro i
    cases i with
    | zero=> exact u.1
    | succ i=> exact (d i).2.1
  · intro n
    have b:=parts n _ (t n)
    have e:=(d n).1
    exact ⟨by grind only,b.2⟩
  · intro k i
    have e:=h k i
    rw [t] at e
    exact Option.some.inj e
end AffineGeometry59
namespace AffineGeometry59
variable {R:Type} [Lean.Grind.CommRing R]
  [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem monoInt {a b:Int} (h:a ≤ b):zz R a ≤ zz R b:=by
  have t:0 ≤ zz R (b-a):=
    Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  simp only [zz,Lean.Grind.Ring.intCast_sub] at t;grind only
theorem oneThird (t:Tiny R) (j:Int):∃ b:R,0<b ∧
    ∀ u:R,-b ≤ u→ u ≤ b→ box (3*u*zz R j):=by
  let l:=zz R (j.natAbs:Int)
  have pos:0 ≤ l:=Lean.Grind.OrderedRing.nonneg_intCast_of_nonneg _ (by omega)
  have p:=Lean.Grind.OrderedRing.zero_lt_one (R:=R)
  have h:0 < 3*l+1:=by grind only
  obtain ⟨b,bp,be⟩:=t _ h
  refine ⟨b,bp,?_⟩
  intro u un up
  have x:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right un (Std.le_of_lt h)
  have y:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right up (Std.le_of_lt h)
  have e:box (u*(3*l)):=
    contract u (3*l) (3*l+1) (by grind only) (by grind only) (by unfold box;grind only)
  have f:(j.natAbs:Int)= j∨(j.natAbs:Int)= -j:=by omega
  unfold box at e ⊢
  unfold l at e
  rcases f with f|f
  · rw [f] at e;grind only
  · rw [f] at e
    simp only [zz,Lean.Grind.Ring.intCast_neg] at e
    grind only
theorem between (N:Nat) (hN:0<N) (j:Int) (D:Nat)
    (h:N ≤ j.natAbs* D) (z:R) (e:z* zz R N= zz R j* zz R D)
    (bounds : -2 ≤ 3*z∧3*z ≤ 2):False:=by
  have pos:0 < zz R N:=Lean.Grind.OrderedRing.pos_intCast_of_pos _ (by omega)
  have a:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right bounds.1 (Std.le_of_lt pos)
  have b:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right bounds.2 (Std.le_of_lt pos)
  rw [←Int.natAbs_natCast D,←Int.natAbs_mul] at h
  have k:(N:Int) ≤ j*D∨(N:Int) ≤ -(j*D):=by omega
  rcases k with k|k
  · have m:=monoInt (R:=R) k
    simp only [zz,Lean.Grind.Ring.intCast_mul] at m
    grind only
  · have m:=monoInt (R:=R) k
    simp only [zz,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_mul] at m
    grind only
theorem forbidden {N:Nat} (hN:0<N) (A B C:Int) (D:Nat)
    (x y z:R) (u v:Int)
    (eq:zz R A+ zz R B*x+ zz R C*(x*x)=0)
    (e:y* zz R N= zz R u) (f:z* zz R N= zz R v)
    (b:box (3*(y-x)*zz R (B*D))) (c:box (3*(z-x*x)*zz R (C*D)))
    (h:N ≤ (A*N+B*u+C*v).natAbs* D):False:=by
  apply between N hN _ D h ((zz R A+ zz R B*y+ zz R C*z)*zz R D)
  · simp only [zz,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
    grind only
  · clear h e f hN u v N
    have iden:3*((zz R A+ zz R B*y+ zz R C*z)* zz R D)
        = 3*(y-x)*zz R (B*D)+3*(z-x*x)*zz R (C*D):=by
      simp only [zz,Lean.Grind.Ring.intCast_mul]
      grind only
    rw [iden]
    unfold box at b c
    grind only
end AffineGeometry59
namespace AffineGeometry59
open Mirror59.Pencil Mirror59.Pencil.Taylor Mirror59.Pencil.Hermite
variable {R:Type} [Lean.Grind.CommRing R] [LE R] [LT R]
def Sections (a j:Nat) (x:R):Prop:=
  ∀ ε:R,0 < ε→ ∃ M:Nat,∀ n,M ≤ n→ ∃ y:R,
    y* zz R (den a n:Int)= zz R (num a j n:Int)∧ -ε ≤ y - x∧ y - x ≤ ε
variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem notQuadratic (tiny:Tiny R) {a j:Nat} (ha:0 < a) (hj:0 < j)
    {x:R} (s:Sections a j x) (t:Sections a (2*j) (x*x))
    {A B C:Int} (hA:A≠0)
    (eq:zz R A+ zz R B*x+ zz R C*(x*x)=0):False:=by
  obtain ⟨D,K,h⟩:=separated ha hj hA B C
  obtain ⟨b,bp,be⟩:=oneThird tiny (B*D)
  obtain ⟨c,cp,ce⟩:=oneThird tiny (C*D)
  obtain ⟨M,bu⟩:=s b bp
  obtain ⟨L,cu⟩:=t c cp
  let n:=K+M+L
  obtain ⟨y,e,yl,yr⟩:=bu n (by unfold n;omega)
  obtain ⟨z,f,zl,zr⟩:=cu n (by unfold n;omega)
  exact forbidden (posDen ha n) A B C D x y z _ _ eq e f
      (be _ yl yr) (ce _ zl zr) (h n (by unfold n;omega))
end AffineGeometry59
namespace Mirror59.Pencil.CF
abbrev Both:=(Int × Int) × (Int × Int)
def unpack (X:Both):M:=⟨X.1.1,X.2.1,X.1.2,X.2.2⟩
def appendLetter (n:Nat) (Y:Both) (t:Letter):Both:=
  let d:Int:=((t.1+1+n*t.2:Nat):Int)
  ((Y.1.1*d+ Y.2.1,Y.1.2*d+ Y.2.2),Y.1)
theorem foldBlock (p:Word) (k:Nat) (X:Both) :
    unpack (p.foldl (appendLetter k) X)= mul (unpack X) (block p k):=by
  induction p generalizing X with
  | nil=> simp only [List.foldl_nil,mul,block,diag,Int.mul_one,Int.mul_zero,Int.add_zero,
      Int.zero_add]
  | cons t p ih =>
    rw [List.foldl_cons,ih,block,←mulAssoc]
    have e:unpack (appendLetter k X t)= mul (unpack X) (step t k):=by
      simp only [unpack,appendLetter,Int.natCast_add,Int.cast_ofNat_Int,Int.natCast_mul,mul,step,
          digit,Int.mul_one,Int.mul_zero,Int.add_zero]
    rw [e]
theorem positiveDegree (p:Word) (g:∃ t ∈ p,0<t.2):0<degree p:=by
  induction p with
  | nil=> simp only [List.not_mem_nil,false_and,exists_const] at g
  | cons t p ih =>
    obtain ⟨s,hs,h⟩:=g
    rw [degree]
    rcases List.mem_cons.mp hs with rfl | w
    · unfold moving
      split <;> omega
    · exact Nat.add_pos_right _ (ih ⟨s,w,h⟩)
end Mirror59.Pencil.CF
namespace AffineGeometry59
open Mirror59.Pencil Mirror59.Pencil.CF
variable {R:Type} [Lean.Grind.CommRing R] [LE R] [LT R]
theorem affineTracks {a q:Nat} (ha:0<a) (hq:0<q) (cop:Nat.Coprime a q)
    (p:Word) (W:Nat→Tab) {x:R} (s:Sections a (2*q) x)
    (g:∃ t ∈ p,0 < t.2)
    (c:0 < (W 0).1.2) (d:0 ≤ (W 0).2.2) (dc:(W 0).2.2 ≤ (W 0).1.2)
    (unit:(det (W 0)).natAbs=1)
    (move:∀ k,W (k+1)= p.foldl (letter k) (W k))
    (track:∀ k,Window x (W k)):q=1:=by
  let T:=fun k=> unpack (W k)
  have base:Prefix p T:=by
    refine ⟨⟨c,d,dc⟩,unit,?_⟩
    intro k
    unfold T
    rw [move k]
    exact foldBlock p k (W k)
  refine Taylor.integralOfTracks ha hq cop (positiveDegree p g) base ?_
  intro k N
  obtain ⟨ε,he,hw⟩:=track k
  obtain ⟨M,m⟩:=s ε he
  obtain ⟨y,e,l,r⟩:=m (M+N) (by omega)
  exact ⟨M+N,by omega,hw _ _ (Taylor.posDen ha _) y e l r⟩
variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem necessity (large:Large R) (tiny:Tiny R)
    {a q:Nat} (ha:0<a) (hq:0<q) (cop:Nat.Coprime a q)
    (x:R) (s:Sections a (2*q) x) (t:Sections a (2*(2*q)) (x*x))
    {S:Type} (seq:Nat→Option S) (g:S→Int) (f:S→R)
    (stops:∀ i,seq i= none→ seq (i+1)= none)
    (head:∀ u,seq 0= some u→1 ≤ g u∧ zz R (g u)+ f u= x)
    (parts:∀ n u,seq n= some u→0 ≤ f u∧ f u < 1)
    (succ:∀ n u v,seq n= some u→ seq (n+1)= some v →
        f u≠0∧1 ≤ g v∧(zz R (g v)+ f v)*f u=1)
    (p off:Nat) (hp:0 < p) (base:Fin p→Int) (step:Fin p→Nat)
    (h:∀ k:Nat,∀ i:Fin p,(seq (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)):q=1:=by
  rcases streamGeometry large tiny x seq g f stops head parts succ p off hp base step h with
    ⟨A,B,C,hA,e⟩ | ⟨w,W,u,c,d,dc,unit,move,win⟩
  · exact (notQuadratic tiny ha (Nat.mul_pos (by decide) hq) s t hA e).elim
  · exact affineTracks ha hq cop w W s u c d dc unit move win
end AffineGeometry59
namespace AffineGeometry59
open Mirror59 Mirror59.Pencil.Taylor
variable {R:Type} [Lean.Grind.CommRing R]
theorem zzNatMul (R:Type) [Lean.Grind.CommRing R] (u v:Nat) :
    zz R ((u* v:Nat):Int)= zz R (u:Int)* zz R (v:Int):=by
  simp only [zz,Int.natCast_mul,Lean.Grind.Ring.intCast_mul]
theorem zzNatPow (R:Type) [Lean.Grind.CommRing R] (u n:Nat) :
    zz R ((u^ n:Nat):Int)= zz R (u:Int)^ n:=by
  simp only [zz,Int.natCast_pow,Lean.Grind.Ring.intCast_pow]
theorem termScale (a j n:Nat) (r z:R) (e:r* zz R a= zz R j)
    (h:z* zz R (fact n)= r^n) :
    z* zz R (den a n)= zz R ((j^n:Nat):Int):=by
  rw [den,zzNatMul,zzNatPow,zzNatPow,←e,Lean.Grind.CommSemiring.mul_pow,←h]
  grind only
theorem numeratorIdentity (a j:Nat) (r:R) (e:r* zz R a= zz R j)
    (w:Nat→R) (init:w 0=1)
    (h:∀ n:Nat,(w (n+1) - w n)* zz R (fact (n+1))= r^(n+1))
    (n:Nat):w n* zz R (den a n)= zz R (num a j n):=by
  induction n with
  | zero =>
    have t:den a 0=1:=by simp only [den,Nat.pow_zero,fact,Nat.mul_one]
    rw [init,t,num,Lean.Grind.Semiring.one_mul]
  | succ n ih =>
    have u:=termScale a j (n+1) r _ e (h n)
    rw [denStep,zzNatMul] at u
    rw [num,denStep,zzNatMul,Int.natCast_add]
    simp only [zz,Lean.Grind.Ring.intCast_add,Int.natCast_mul,Lean.Grind.Ring.intCast_mul] at u ⊢
    grind only
variable [LE R] [LT R]
theorem fromPartialSums (a j:Nat) (r x:R) (e:r* zz R a= zz R j)
    (w:Nat→R) (init:w 0=1)
    (h:∀ n:Nat,(w (n+1) - w n)* zz R (fact (n+1))= r^(n+1))
    (converges:∀ ε:R,0 < ε→ ∃ M:Nat,∀ n,M ≤ n →
      -ε ≤ w n - x∧ w n - x ≤ ε):Sections a j x:=by
  intro ε he
  obtain ⟨M,t⟩:=converges ε he
  exact ⟨M,fun n hn=>⟨w n,numeratorIdentity _ _ _ e w init h n,t n hn⟩⟩
end AffineGeometry59
namespace AffineGeometry59
variable {R S:Type} [Lean.Grind.CommRing R] [LE R] [LT R]
   [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
theorem inverseLarge (u v:R) (hu:0<u) (lt:u<1) (inv:v*u=1):1<v:=by
  rcases Std.le_total (a:=v) (b:=1) with e|e
  · have d:=Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right e (Std.le_of_lt hu)
    grind only
  · by_cases h:v=1
    · rw [h,Lean.Grind.Semiring.one_mul] at inv;grind only
    · grind only
variable [DecidableEq R]
theorem throughPieces
    (large:Large R) (inverse:R→R) (inv:∀ t:R,0<t→0 < inverse t∧ inverse t* t=1)
    {a q:Nat} (ha:0<a) (hq:0<q) (cop:Nat.Coprime a q)
    (x:R) (hx:1 < x) (s:Sections a (2*q) x) (t:Sections a (2*(2*q)) (x*x))
    (cut:R→S) (g:S→Int) (f:S→R)
    (head:∀ y,1 < y→1 ≤ g (cut y))
    (parts:∀ y,0 ≤ f (cut y)∧ f (cut y) < 1)
    (total:∀ y,zz R (g (cut y))+ f (cut y)= y)
    (seq:Nat→Option S) (init:seq 0= some (cut x))
    (next:∀ n,seq (n+1)=(seq n).bind
      (fun u=> if f u=0 then none else some (cut (inverse (f u)))))
    (p off:Nat) (hp:0 < p) (base:Fin p→Int) (step:Fin p→Nat)
    (h:∀ k:Nat,∀ i:Fin p,(seq (off+k*p+i.val)).map g =
          some (base i+(k:Int)*step i)):q=1:=by
  have all:∀ n u,seq n= some u→0 ≤ f u∧ f u < 1:=by
    intro n u e
    cases n with
    | zero =>
      have v:=Option.some.inj (e.symm.trans init)
      rw [v];exact parts _
    | succ n =>
      rw [next] at e
      cases d:seq n with
      | none=> rw [d] at e;contradiction
      | some v =>
        rw [d] at e
        change (if f v=0 then none else some (cut (inverse (f v))))= some u at e
        split at e
        · contradiction
        · have t:=Option.some.inj e
          rw [←t];exact parts _
  have tiny:Tiny R:=fun d hd=>⟨inverse d,inv d hd⟩
  refine necessity large tiny ha hq cop x s t seq g f ?_ ?_ all ?_ p off hp base step h
  · intro n e
    rw [next,e];rfl
  · intro u e
    rw [Option.some.inj (e.symm.trans init)]
    exact ⟨head _ hx,total _⟩
  · intro n u v e j
    rw [next,e] at j
    change (if f u=0 then none else some (cut (inverse (f u))))= some v at j
    by_cases z:f u=0
    · rw [if_pos z] at j;contradiction
    rw [if_neg z] at j
    have b:=all _ _ e
    have pos:0 < f u:=by grind only
    have id:=(inv _ pos).2
    have lt:=inverseLarge _ _ pos b.2 id
    rw [←Option.some.inj j,total]
    exact ⟨z,head _ lt,id⟩
end AffineGeometry59
namespace AffineGeometry59
theorem arithmeticInput (r:Rat) (hr:0<r) :
    let s:=2/r
    0 < s.num.natAbs∧ r*(s.num.natAbs:Rat)=((2*s.den:Nat):Rat):=by
  let s:=2/r
  have rs:s*r=2:=Rat.div_mul_cancel (Rat.ne_of_lt hr).symm
  have pos:0 < s:=(Rat.mul_pos_iff_of_pos_right hr).mp (by rw [rs];decide)
  have nn:0 ≤ s.num:=Rat.num_nonneg.mpr (Rat.lt_iff_le_and_ne.mp pos).1
  have nz:s.num≠0:=fun z=> Rat.ne_of_lt pos (Rat.num_eq_zero.mp z).symm
  have d:(s.num:Rat) / s.den= s:=(Rat.mkRat_eq_div _ _).symm.trans (Rat.mkRat_self _)
  have m:s* s.den=(s.num:Rat):=by
    refine (congrArg (fun z:Rat=> z*s.den) d.symm).trans ?_
    exact Rat.div_mul_cancel (Rat.ne_of_lt (Rat.natCast_pos.mpr s.den_pos)).symm
  refine ⟨Int.natAbs_pos.mpr nz,?_⟩
  change r*(s.num.natAbs:Rat)=((2*s.den:Nat):Rat)
  rw [←Rat.intCast_natCast,Int.natAbs_of_nonneg nn,←m,←Rat.mul_assoc,Rat.mul_comm r s,rs,
    Rat.natCast_mul]
  rfl
variable {R S:Type} [Lean.Grind.CommRing R] [LE R] [LT R]
def Ordinary (u x:R):Prop:=
  ∃ w:Nat→R,w 0=1 ∧
    (∀ n:Nat,(w (n+1) - w n)* zz R (Mirror59.fact (n+1))= u^(n+1)) ∧
    ∀ ε:R,0 < ε→ ∃ M:Nat,∀ n,M ≤ n→ -ε ≤ w n - x∧ w n - x ≤ ε
variable [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
   [DecidableEq R]
theorem rationalNecessity
    (large:Large R) (inverse:R→R) (inv:∀ t:R,0<t→0 < inverse t∧ inverse t* t=1)
    (incl:Rat→R)
    (incNat:∀ n:Nat,incl (n:Rat)= zz R n)
    (incMul:∀ u v:Rat,incl (u*v)= incl u* incl v)
    (incPos:∀ r:Rat,0<r→0 < incl r)
    (E:R→R) (gt:∀ y,0<y→1 < E y)
    (twice:∀ y,E (y+y)= E y* E y) (sum:∀ y,Ordinary y (E y))
    (cut:R→S) (g:S→Int) (f:S→R)
    (head:∀ y,1 < y→1 ≤ g (cut y))
    (parts:∀ y,0 ≤ f (cut y)∧ f (cut y) < 1)
    (total:∀ y,zz R (g (cut y))+ f (cut y)= y)
    (seq:R→Nat→Option S) (init:∀ x,seq x 0= some (cut x))
    (next:∀ x n,seq x (n+1)=(seq x n).bind
      (fun u=> if f u=0 then none else some (cut (inverse (f u))))) :
    ∀ r:Rat,0<r→(∃ p:Nat,∃ base:Fin p→Int,∃ step:Fin p→Nat,
      0<p∧ ∃ off:Nat,∀ k:Nat,∀ i:Fin p,
        (seq (E (incl r)) (off+k*p+i.val)).map g= some (base i+(k:Int)*step i)) →
        ∃ k:Int,2/r=(k:Rat):=by
  intro r hr pat
  obtain ⟨p,b,z,hp,off,h⟩:=pat
  let s:=2/r
  let a:=s.num.natAbs
  let q:=s.den
  obtain ⟨ha,m⟩:=arithmeticInput r hr
  have v:incl r* zz R a= zz R ((2*q:Nat):Int):=by
    change r*(a:Rat)=((2*q:Nat):Rat) at m
    have b:=congrArg incl m
    rw [incMul,incNat,incNat] at b
    exact b
  have d:(incl r+ incl r)* zz R a= zz R ((2*(2*q):Nat):Int):=by
    rw [zzNatMul]
    have tt:zz R (2:Nat)=2:=by
      change zz R (2:Int)=2
      exact Lean.Grind.Ring.intCast_ofNat 2
    rw [tt,←v]
    grind only
  obtain ⟨w,w0,wf,wc⟩:=sum (incl r)
  obtain ⟨u,u0,uf,uc⟩:=sum (incl r+ incl r)
  rw [twice] at uc
  have one:s.den=1:=
    throughPieces large inverse inv ha s.den_pos s.reduced _ (gt _ (incPos r hr))
      (fromPartialSums a (2*q) _ _ v w w0 wf wc)
      (fromPartialSums a (2*(2*q)) _ _ d u u0 uf uc)
      cut g f head parts total _ (init _) (next _) p off hp b z h
  refine ⟨s.num,?_⟩
  change s=(s.num:Rat)
  exact Rat.ext (Rat.num_intCast s.num).symm (one.trans (Rat.den_intCast s.num).symm)
end AffineGeometry59
namespace Row59MathlibAdapter
open Filter GenContFract
open scoped Topology
theorem zzReal (z:ℤ):AffineGeometry59.zz ℝ z=(z:ℝ):=
  rfl
theorem factEq (n:ℕ):Mirror59.fact n= Nat.factorial n:=by
  induction n with
  | zero=> rfl
  | succ n ih=> simp [Mirror59.fact,Nat.factorial_succ,ih,Nat.mul_comm]
theorem realLarge:AffineGeometry59.Large ℝ:=by
  intro t ht
  obtain ⟨k,hk⟩:=exists_nat_gt ((2:ℝ)/t)
  refine ⟨k,?_⟩
  rw [zzReal,Int.cast_natCast,mul_comm t]
  exact (div_lt_iff₀ ht).mp hk
theorem expOrdinary (y:ℝ) :
    AffineGeometry59.Ordinary y (Real.exp y):=by
  let u (i:ℕ):ℝ:=y^i / (Nat.factorial i:ℝ)
  let w (n:ℕ):ℝ:=(Finset.range (n+1)).sum u
  have hs:HasSum u (Real.exp y):=by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hlimit:Tendsto w atTop (𝓝 (Real.exp y)):=
    hs.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  refine ⟨w,?_,?_,?_⟩
  · simp [w,u]
  · intro n
    have he:w (n+1)= w n+ u (n+1):=Finset.sum_range_succ u (n+1)
    rw [he,add_sub_cancel_left,zzReal,Int.cast_natCast,factEq]
    exact div_mul_cancel₀ _ (by positivity)
  · intro ε hε
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hlimit ε hε
    refine ⟨N,fun n hn=> ?_⟩
    have h : |w n - Real.exp y| < ε:=by
      simpa only [Real.dist_eq] using hN n hn
    exact ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩
theorem exactH3:OMA.R_mo_118128_R1.H3:=by
  intro r hr hasPeriod
  simp only [OMA.S_mo_118128.HasPeriod,OMA.S_mo_118128.Expands] at hasPeriod
  obtain ⟨p,base,step,hp,off,hdigits⟩:=hasPeriod
  refine AffineGeometry59.rationalNecessity
    (R:=ℝ) (S:=IntFractPair ℝ)
    realLarge (fun t=> t⁻¹) (fun t ht=>⟨inv_pos.mpr ht,inv_mul_cancel₀ ht.ne'⟩)
    (fun u:ℚ=>(u:ℝ))
    (fun n=> by rw [zzReal,Int.cast_natCast,Rat.cast_natCast])
    (fun u v=> Rat.cast_mul u v)
    (fun u hu=>(Rat.cast_pos (K:=ℝ)).mpr hu)
    Real.exp (fun y hy=> Real.one_lt_exp_iff.mpr hy)
    (fun y=> Real.exp_add y y) expOrdinary
    IntFractPair.of IntFractPair.b IntFractPair.fr
    ?_ ?_ ?_ IntFractPair.stream (fun _=> rfl) (fun _ _=> rfl) r hr
    ⟨p,base,step,hp,off,hdigits⟩
  · intro y hy
    change (1:ℤ) ≤ Int.floor y
    exact Int.le_floor.mpr (by simpa only [Int.cast_one] using hy.le)
  · intro y
    exact ⟨Int.fract_nonneg y,Int.fract_lt_one y⟩
  · intro y
    change AffineGeometry59.zz ℝ (Int.floor y)+ Int.fract y= y
    rw [zzReal]
    exact Int.floor_add_fract y
end Row59MathlibAdapter
theorem OMA.Assembled_mo_118128.sol_H3:OMA.R_mo_118128_R1.H3:=Row59MathlibAdapter.exactH3
end PartH3

section PartH4
namespace OMA.P_mo_118128_R1_H1
open OMA.S_mo_118128 GenContFract
noncomputable def lamT_pH4 (k:ℕ):ℝ:=
  ((4* k+2:ℕ):ℝ)* lamG (1 / 2) k / lamG (1 / 2) (k+1)
lemma lamT_ge_pH4 (k:ℕ):((4* k+2:ℕ):ℝ) ≤ lamT_pH4 k:=by
  unfold lamT_pH4
  have hg1:0 < lamG (1 / 2) (k+1):=lamG_pos _ _
  have hle:lamG (1 / 2) (k+1) ≤ lamG (1 / 2) k:=lamG_antitone_step _ _
  have hcoeff:(0:ℝ) ≤ ((4* k+2:ℕ):ℝ):=by positivity
  rw [le_div_iff₀ hg1]
  exact mul_le_mul_of_nonneg_left hle hcoeff
lemma lamT_pos_pH4 (k:ℕ):0 < lamT_pH4 k:=by
  have h:=lamT_ge_pH4 k
  have hpos:(0:ℝ) < ((4* k+2:ℕ):ℝ):=by positivity
  linarith
lemma lamT_rec_pH4 (k:ℕ):lamT_pH4 k=((4* k+2:ℕ):ℝ)+1 / lamT_pH4 (k+1):=by
  unfold lamT_pH4
  have hg1:lamG (1 / 2) (k+1)≠0:=(lamG_pos _ _).ne'
  have hg2:lamG (1 / 2) (k+2)≠0:=(lamG_pos _ _).ne'
  have h2k1:((2* k+1:ℕ):ℝ)≠0:=by positivity
  have h2k3:((2* k+3:ℕ):ℝ)≠0:=by positivity
  have hrec:=lamG_recurrence (1 / 2) k
  have hrec':(2*(k:ℝ)+1)*(2*(k:ℝ)+3)*4 *
      (lamG (1 / 2) k - lamG (1 / 2) (k+1))= lamG (1 / 2) (k+2):=by
    push_cast at hrec
    field_simp at hrec
    linarith
  have heq:4*(k+1)+2=4* k+6:=by omega
  have heq2:k+1+1= k+2:=by omega
  rw [heq,heq2]
  push_cast
  field_simp
  linarith
lemma exp_one_eq_lamT_zero :
    Real.exp 1=(lamT_pH4 0+1) / (lamT_pH4 0 - 1):=by
  have h0:lamT_pH4 0= Real.cosh (1 / 2) / Real.sinh (1 / 2):=by
    unfold lamT_pH4
    have hcosh:=lamG_zero_eq_cosh (1 / 2)
    have hsinh:=mul_lamG_one_eq_sinh (1 / 2)
    rw [hcosh]
    have hg1:lamG (1 / 2) 1=2* Real.sinh (1 / 2):=by linarith
    rw [hg1]
    norm_num
    ring
  rw [h0,Real.cosh_eq,Real.sinh_eq]
  set e:ℝ:=Real.exp (1 / 2)
  have he1:0 < e:=Real.exp_pos _
  have he2:Real.exp (-(1 / 2))= e⁻¹:=Real.exp_neg _
  have he3:Real.exp 1= e* e:=by
    rw [← Real.exp_add]; congr 1; norm_num
  have hgt1:1 < e:=Real.one_lt_exp_iff.mpr (by norm_num)
  have hne:e - e⁻¹≠0:=by
    have hinv:e⁻¹ < 1:=inv_lt_one_of_one_lt₀ hgt1
    linarith
  have hfrac:(e+ e⁻¹) / 2 / ((e - e⁻¹) / 2)=(e+ e⁻¹) / (e - e⁻¹):=by field_simp
  have h1:(e+ e⁻¹) / (e - e⁻¹)+1=2* e / (e - e⁻¹):=by
    rw [div_add_one hne]; ring
  have h2:(e+ e⁻¹) / (e - e⁻¹) - 1=2* e⁻¹ / (e - e⁻¹):=by
    rw [div_sub_one hne]; ring
  have hesq:e^2 - 1≠0:=by nlinarith
  rw [he2,he3,hfrac,h1,h2]
  field_simp
def Mat2.J:Mat2:=⟨0,1,1,0⟩
def Mat2.E:Mat2:=⟨1,0,0,-1⟩
def Mat2.smul (s:ℤ) (M:Mat2):Mat2:=
  ⟨s* M.a,s* M.b,s* M.c,s* M.d⟩
def Mat2.pow (M:Mat2):ℕ→ Mat2
  | 0=> Mat2.I
  | k+1=>(M.pow k).mul M
def Mat2.adj (M:Mat2):Mat2:=
  ⟨M.d,-M.b,-M.c,M.a⟩
lemma Mat2.mul_I (M:Mat2):M.mul Mat2.I= M:=by
  cases M; simp [Mat2.I,Mat2.mul]
lemma Mat2.det_smul (s:ℤ) (M:Mat2):(M.smul s).det= s^2* M.det:=by
  cases M; simp only [Mat2.smul,Mat2.det]; ring
lemma Mat2.det_E:Mat2.E.det= -1:=by simp [Mat2.E,Mat2.det]
lemma Mat2.det_adj (M:Mat2):M.adj.det= M.det:=by
  cases M; simp only [Mat2.adj,Mat2.det]; ring
lemma Mat2.adj_mul (M:Mat2):M.adj.mul M= Mat2.I.smul M.det:=by
  cases M
  apply Mat2.ext <;> simp only [Mat2.adj,Mat2.mul,Mat2.I,Mat2.smul,Mat2.det] <;> ring
lemma Mat2.smul_mul (s:ℤ) (M N:Mat2):(M.smul s).mul N=(M.mul N).smul s:=by
  cases M; cases N
  apply Mat2.ext <;> simp only [Mat2.smul,Mat2.mul] <;> ring
lemma Mat2.smul_smul (s t:ℤ) (M:Mat2):(M.smul t).smul s= M.smul (s* t):=by
  cases M
  apply Mat2.ext <;> simp only [Mat2.smul] <;> ring
lemma Mat2.one_smul (M:Mat2):M.smul 1= M:=by
  cases M; simp [Mat2.smul]
lemma Mat2.J_mul_J:Mat2.J.mul Mat2.J= Mat2.I:=by
  simp [Mat2.J,Mat2.I,Mat2.mul]
lemma Mat2.S_J_S_neg (a:ℤ) :
    ((Mat2.S a).mul Mat2.J).mul (Mat2.S (-a))= Mat2.J:=by
  apply Mat2.ext <;> simp only [Mat2.S,Mat2.J,Mat2.mul] <;> ring
def Mat2.ModEq (m:ℕ) (M N:Mat2):Prop:=
  M.a ≡ N.a [ZMOD (m:ℤ)]∧ M.b ≡ N.b [ZMOD (m:ℤ)] ∧
  M.c ≡ N.c [ZMOD (m:ℤ)]∧ M.d ≡ N.d [ZMOD (m:ℤ)]
lemma Mat2.ModEq.refl (m:ℕ) (M:Mat2):Mat2.ModEq m M M:=
  ⟨Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
lemma Mat2.ModEq.symm {m:ℕ} {M N:Mat2} (h:Mat2.ModEq m M N):Mat2.ModEq m N M:=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩
lemma Mat2.ModEq.trans {m:ℕ} {L M N:Mat2}
    (h1:Mat2.ModEq m L M) (h2:Mat2.ModEq m M N):Mat2.ModEq m L N:=
  ⟨h1.1.trans h2.1,h1.2.1.trans h2.2.1,h1.2.2.1.trans h2.2.2.1,h1.2.2.2.trans h2.2.2.2⟩
lemma Mat2.ModEq.mul {m:ℕ} {M₁ M₂ N₁ N₂:Mat2}
    (h1:Mat2.ModEq m M₁ M₂) (h2:Mat2.ModEq m N₁ N₂) :
    Mat2.ModEq m (M₁.mul N₁) (M₂.mul N₂):=
  ⟨(h1.1.mul h2.1).add (h1.2.1.mul h2.2.2.1),
   (h1.1.mul h2.2.1).add (h1.2.1.mul h2.2.2.2),
   (h1.2.2.1.mul h2.1).add (h1.2.2.2.mul h2.2.2.1),
   (h1.2.2.1.mul h2.2.1).add (h1.2.2.2.mul h2.2.2.2)⟩
lemma Mat2.ModEq.of_dvd {m₁ m₂:ℕ} (hdvd:m₁∣ m₂) {M N:Mat2}
    (h:Mat2.ModEq m₂ M N):Mat2.ModEq m₁ M N:=
  have hd:(m₁:ℤ)∣(m₂:ℤ):=by exact_mod_cast hdvd
  ⟨h.1.of_dvd hd,h.2.1.of_dvd hd,h.2.2.1.of_dvd hd,h.2.2.2.of_dvd hd⟩
lemma Mat2.ModEq.pow {m:ℕ} {M N:Mat2} (h:Mat2.ModEq m M N) (k:ℕ) :
    Mat2.ModEq m (M.pow k) (N.pow k):=by
  induction k with
  | zero=> exact Mat2.ModEq.refl m Mat2.I
  | succ k ih=> exact ih.mul h
lemma Mat2.I_pow (k:ℕ):Mat2.I.pow k= Mat2.I:=by
  induction k with
  | zero=> rfl
  | succ k ih=> simp [Mat2.pow,ih,Mat2.mul_I]
lemma Mat2.pow_add (M:Mat2) (a b:ℕ) :
    M.pow (a+ b)=(M.pow a).mul (M.pow b):=by
  induction b with
  | zero=> simp [Mat2.pow,Mat2.mul_I]
  | succ b ih =>
    rw [← Nat.add_assoc,Mat2.pow,ih,Mat2.pow,Mat2.mul_assoc]
lemma Mat2.pow_mul (M:Mat2) (a b:ℕ) :
    M.pow (a* b)=(M.pow a).pow b:=by
  induction b with
  | zero=> simp [Mat2.pow]
  | succ b ih =>
    rw [Nat.mul_succ,Mat2.pow_add,ih,Mat2.pow]
lemma Mat2.J_pow (k:ℕ) :
    Mat2.J.pow k= if k%2=0 then Mat2.I else Mat2.J:=by
  induction k with
  | zero=> simp [Mat2.pow]
  | succ k ih =>
    rw [Mat2.pow,ih]
    split_ifs with h1 h2 h3
    · omega
    · simp [Mat2.I_mul]
    · simp [Mat2.J_mul_J]
    · omega
termination_by Q
decreasing_by
  have hQpos:(0:ℤ) < (Q:ℤ):=by omega
  have h1:0 ≤ P%(Q:ℤ):=Int.emod_nonneg P (by omega)
  have h2:P%(Q:ℤ) < (Q:ℤ):=Int.emod_lt_of_pos P hQpos
  omega
lemma euclidCF_le :
    ∀ (Q:ℕ) (P:ℕ),0 < Q→ Q ≤ P→ ∀ d ∈ euclidCF (P:ℤ) Q,d ≤ (P:ℤ):=by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro P hQ hQP d hd
    have h_unfold:euclidCF (P:ℤ) Q =
        if ((P:ℤ)%(Q:ℤ)).toNat=0 then [(P:ℤ) / (Q:ℤ)]
        else ((P:ℤ) / (Q:ℤ)) :: euclidCF (Q:ℤ) ((P:ℤ)%(Q:ℤ)).toNat:=by
      conv_lhs=> rw [euclidCF]
      have hQ0:Q≠0:=by omega
      simp only [dif_neg hQ0,dite_eq_ite]
    rw [h_unfold] at hd
    have hq_le:(P:ℤ) / (Q:ℤ) ≤ (P:ℤ):=
      Int.ediv_le_self (Q:ℤ) (by omega)
    split_ifs at hd with hr
    · simp only [List.mem_singleton] at hd
      omega
    · rcases List.mem_cons.mp hd with rfl | hd'
      · exact hq_le
      · set r:ℕ:=((P:ℤ)%(Q:ℤ)).toNat
        have hr_lt:r < Q:=by
          have h1:0 ≤ (P:ℤ)%(Q:ℤ):=Int.emod_nonneg _ (by omega)
          have h2:(P:ℤ)%(Q:ℤ) < (Q:ℤ):=Int.emod_lt_of_pos _ (by omega)
          omega
        have hr_pos:0 < r:=Nat.pos_of_ne_zero hr
        have hrec:=ih r hr_lt Q hr_pos hr_lt.le d hd'
        omega
lemma toggleLast_le (l:List ℤ) (B:ℤ) (hB:1 ≤ B) (hl:∀ d ∈ l,d ≤ B) :
    ∀ d ∈ toggleLast l,d ≤ B:=by
  induction l with
  | nil=> simp [toggleLast]
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro d hd
      simp only [toggleLast,List.mem_cons,List.not_mem_nil,or_false] at hd
      have hx:x ≤ B:=hl x (List.mem_cons_self ..)
      rcases hd with rfl | rfl <;> omega
    | cons y ys =>
      have htl:toggleLast (x :: y :: ys)= x :: toggleLast (y :: ys):=rfl
      intro d hd
      rw [htl] at hd
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hl d (List.mem_cons_self ..)
      · exact ih (fun z hz=> hl z (List.mem_cons_of_mem x hz)) d hd'
lemma evenTail_one (Q₁:ℕ) (_hQ:2 ≤ Q₁) :
    evenTail Q₁ 1=[(Q₁:ℤ) - 1,1]:=by
  unfold evenTail
  simp only [show (1:ℕ)≠0 by decide,↓reduceIte]
  have he:euclidCF (Q₁:ℤ) 1=[(Q₁:ℤ)]:=by rw [euclidCF]; simp
  rw [he]
  simp [toggleLast]
lemma evenTail_le (Q₁ R₁:ℕ) (hQ₁:0 < Q₁) (hR₁:R₁ < Q₁) :
    ∀ d ∈ evenTail Q₁ R₁,d ≤ (Q₁:ℤ) - 1:=by
  unfold evenTail
  by_cases hR0:R₁=0
  · simp [hR0]
  · simp only [if_neg hR0]
    by_cases hR1:R₁=1
    · subst hR1
      have he:euclidCF (Q₁:ℤ) 1=[(Q₁:ℤ)]:=by rw [euclidCF]; simp
      rw [he]
      simp only [List.length_singleton,show (1:ℕ)%2≠0 by decide,↓reduceIte,toggleLast,
        List.mem_cons,List.not_mem_nil,or_false]
      intro d hd; rcases hd with rfl | rfl <;> omega
    · have hR2:2 ≤ R₁:=by omega
      have hQ3:3 ≤ Q₁:=by omega
      have hbase:∀ d ∈ euclidCF (Q₁:ℤ) R₁,d ≤ (Q₁:ℤ) - 1:=by
        have h_unfold:euclidCF (Q₁:ℤ) R₁ =
            if ((Q₁:ℤ)%(R₁:ℤ)).toNat=0 then [(Q₁:ℤ) / (R₁:ℤ)]
            else ((Q₁:ℤ) / (R₁:ℤ)) :: euclidCF (R₁:ℤ) ((Q₁:ℤ)%(R₁:ℤ)).toNat:=by
          conv_lhs=> rw [euclidCF]
          have hRne:R₁≠0:=by omega
          simp only [dif_neg hRne,dite_eq_ite]
        intro d hd
        rw [h_unfold] at hd
        have hq_le:(Q₁:ℤ) / (R₁:ℤ) ≤ (Q₁:ℤ) - 1:=by
          have hmul:((Q₁:ℤ) / (R₁:ℤ))*(R₁:ℤ) ≤ (Q₁:ℤ):=
            Int.ediv_mul_le _ (by omega)
          have hq_nn:0 ≤ (Q₁:ℤ) / (R₁:ℤ):=Int.ediv_nonneg (by omega) (by omega)
          nlinarith
        split_ifs at hd with hr
        · simp only [List.mem_singleton] at hd; omega
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact hq_le
          · set r':ℕ:=((Q₁:ℤ)%(R₁:ℤ)).toNat
            have hr'_pos:0 < r':=Nat.pos_of_ne_zero hr
            have hr'_lt:r' < R₁:=by
              have h1:0 ≤ (Q₁:ℤ)%(R₁:ℤ):=Int.emod_nonneg _ (by omega)
              have h2:(Q₁:ℤ)%(R₁:ℤ) < (R₁:ℤ):=Int.emod_lt_of_pos _ (by omega)
              omega
            have hle:=euclidCF_le r' R₁ hr'_pos hr'_lt.le d hd'
            omega
      split_ifs
      · exact hbase
      · exact toggleLast_le _ _ (by omega) hbase
lemma expands_digit_at {x:ℝ} {p:ℕ} {base:Fin p→ ℤ} {step:Fin p→ ℕ}
    (hex:Expands x p base step) :
    ∃ off:ℕ,∀ t,off ≤ t →
      (IntFractPair.stream x t).map (fun pair=> pair.b) =
        some (base ⟨(t - off)% p,Nat.mod_lt _ hex.1⟩ +
          (((t - off) / p:ℕ):ℤ)*(step ⟨(t - off)% p,Nat.mod_lt _ hex.1⟩:ℤ)):=by
  obtain ⟨hp,off,h⟩:=hex
  refine ⟨off,fun t ht=> ?_⟩
  have hidx:off+(t - off) / p* p+(t - off)% p= t:=by
    have hdm:=Nat.div_add_mod (t - off) p
    rw [Nat.mul_comm] at hdm
    omega
  have:=h ((t - off) / p) ⟨(t - off)% p,Nat.mod_lt _ hp⟩
  rwa [hidx] at this
lemma hasPeriod_gcd {x:ℝ} {p₁ p₂:ℕ}
    (h1:HasPeriod x p₁) (h2:HasPeriod x p₂) :
    HasPeriod x (Nat.gcd p₁ p₂):=by
  obtain ⟨base₁,step₁,hex₁⟩:=h1
  obtain ⟨base₂,step₂,hex₂⟩:=h2
  have hp₁:0 < p₁:=hex₁.1
  have hp₂:0 < p₂:=hex₂.1
  obtain ⟨off₁,hd₁⟩:=expands_digit_at hex₁
  obtain ⟨off₂,hd₂⟩:=expands_digit_at hex₂
  let N:=max off₁ off₂
  let a:ℕ→ ℤ:=fun t=>((IntFractPair.stream x t).map (fun pair=> pair.b)).getD 0
  have ha_some:∀ t,N ≤ t→(IntFractPair.stream x t).map (fun pair=> pair.b)= some (a t):=by
    intro t ht
    have h:=hd₁ t (le_trans (le_max_left _ _) ht)
    dsimp only [a]; rw [h]; rfl
  let s₁:ℕ→ ℤ:=fun t=> a (t+ p₁) - a t
  let s₂:ℕ→ ℤ:=fun t=> a (t+ p₂) - a t
  have hs₁_eq:∀ t,N ≤ t→ s₁ t=(step₁ ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩:ℤ):=by
    intro t ht
    have h1a:=hd₁ t (le_trans (le_max_left _ _) ht)
    have h1b:=hd₁ (t+ p₁) (by omega)
    have hta:a t= base₁ ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩ +
        (((t - off₁) / p₁:ℕ):ℤ)*(step₁ ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩:ℤ):=by
      dsimp only [a]; rw [h1a]; rfl
    have hsub:t+ p₁ - off₁=(t - off₁)+ p₁:=by omega
    have hmod:(t+ p₁ - off₁)% p₁=(t - off₁)% p₁:=by rw [hsub,Nat.add_mod_right]
    have hdiv:(t+ p₁ - off₁) / p₁=(t - off₁) / p₁+1:=by
      rw [hsub,Nat.add_div_right _ hp₁]
    have htb:a (t+ p₁)= base₁ ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩ +
        ((((t - off₁) / p₁+1:ℕ):ℤ))*(step₁ ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩:ℤ):=by
      dsimp only [a]; rw [h1b]
      simp only [Option.getD_some,hdiv]
      have hfin:(⟨(t+ p₁ - off₁)% p₁,Nat.mod_lt _ hp₁⟩:Fin p₁) =
          ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩:=Fin.ext hmod
      rw [hfin]
    dsimp only [s₁]; rw [hta,htb]; push_cast; ring
  have hs₂_eq:∀ t,N ≤ t→ s₂ t=(step₂ ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩:ℤ):=by
    intro t ht
    have h2a:=hd₂ t (le_trans (le_max_right _ _) ht)
    have h2b:=hd₂ (t+ p₂) (by omega)
    have hta:a t= base₂ ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩ +
        (((t - off₂) / p₂:ℕ):ℤ)*(step₂ ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩:ℤ):=by
      dsimp only [a]; rw [h2a]; rfl
    have hsub:t+ p₂ - off₂=(t - off₂)+ p₂:=by omega
    have hmod:(t+ p₂ - off₂)% p₂=(t - off₂)% p₂:=by rw [hsub,Nat.add_mod_right]
    have hdiv:(t+ p₂ - off₂) / p₂=(t - off₂) / p₂+1:=by
      rw [hsub,Nat.add_div_right _ hp₂]
    have htb:a (t+ p₂)= base₂ ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩ +
        ((((t - off₂) / p₂+1:ℕ):ℤ))*(step₂ ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩:ℤ):=by
      dsimp only [a]; rw [h2b]
      simp only [Option.getD_some,hdiv]
      have hfin:(⟨(t+ p₂ - off₂)% p₂,Nat.mod_lt _ hp₂⟩:Fin p₂) =
          ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩:=Fin.ext hmod
      rw [hfin]
    dsimp only [s₂]; rw [hta,htb]; push_cast; ring
  have hs₁_per1:∀ t,N ≤ t→ s₁ (t+ p₁)= s₁ t:=by
    intro t ht
    rw [hs₁_eq (t+ p₁) (by omega),hs₁_eq t ht]
    have hfin:(⟨(t+ p₁ - off₁)% p₁,Nat.mod_lt _ hp₁⟩:Fin p₁) =
        ⟨(t - off₁)% p₁,Nat.mod_lt _ hp₁⟩:=
      Fin.ext (by dsimp only; rw [show t+ p₁ - off₁=(t - off₁)+ p₁ by omega,Nat.add_mod_right])
    rw [hfin]
  have hs₂_per2:∀ t,N ≤ t→ s₂ (t+ p₂)= s₂ t:=by
    intro t ht
    rw [hs₂_eq (t+ p₂) (by omega),hs₂_eq t ht]
    have hfin:(⟨(t+ p₂ - off₂)% p₂,Nat.mod_lt _ hp₂⟩:Fin p₂) =
        ⟨(t - off₂)% p₂,Nat.mod_lt _ hp₂⟩:=
      Fin.ext (by dsimp only; rw [show t+ p₂ - off₂=(t - off₂)+ p₂ by omega,Nat.add_mod_right])
    rw [hfin]
  have ha_mul1:∀ t,N ≤ t→ ∀ m,a (t+ m* p₁)= a t+(m:ℤ)* s₁ t:=by
    intro t ht m
    induction m with
    | zero=> simp
    | succ m ih =>
      rw [show t+(m+1)* p₁=(t+ m* p₁)+ p₁ by ring]
      have hstep:a ((t+ m* p₁)+ p₁) - a (t+ m* p₁)= s₁ (t+ m* p₁):=rfl
      have hs:s₁ (t+ m* p₁)= s₁ t:=by
        clear hstep ih
        induction m with
        | zero=> simp
        | succ m ihm =>
          rw [show t+(m+1)* p₁=(t+ m* p₁)+ p₁ by ring,hs₁_per1 _ (by omega),ihm]
      rw [hs] at hstep
      push_cast; linarith
  have ha_mul2:∀ t,N ≤ t→ ∀ m,a (t+ m* p₂)= a t+(m:ℤ)* s₂ t:=by
    intro t ht m
    induction m with
    | zero=> simp
    | succ m ih =>
      rw [show t+(m+1)* p₂=(t+ m* p₂)+ p₂ by ring]
      have hstep:a ((t+ m* p₂)+ p₂) - a (t+ m* p₂)= s₂ (t+ m* p₂):=rfl
      have hs:s₂ (t+ m* p₂)= s₂ t:=by
        clear hstep ih
        induction m with
        | zero=> simp
        | succ m ihm =>
          rw [show t+(m+1)* p₂=(t+ m* p₂)+ p₂ by ring,hs₂_per2 _ (by omega),ihm]
      rw [hs] at hstep
      push_cast; linarith
  have hratio:∀ t,N ≤ t→(p₂:ℤ)* s₁ t=(p₁:ℤ)* s₂ t:=by
    intro t ht
    have h1:=ha_mul1 t ht p₂
    have h2:=ha_mul2 t ht p₁
    rw [mul_comm p₂ p₁] at h1
    linarith
  have hs₁_per2:∀ t,N ≤ t→ s₁ (t+ p₂)= s₁ t:=by
    intro t ht
    have hbd:∃ B:ℤ,∀ m,|s₂ (t+ m* p₁)| ≤ B:=by
      refine ⟨(Finset.univ.sup step₂:ℕ),fun m=> ?_⟩
      rw [hs₂_eq _ (by omega),abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Finset.le_sup (f:=step₂) (Finset.mem_univ _)
    obtain ⟨B,hB⟩:=hbd
    by_contra hne
    let m:ℕ:=(|a (t+ p₂) - a t| + B).toNat+1
    have h1:=ha_mul1 (t+ p₂) (by omega) m
    have h2:=ha_mul1 t ht m
    have h3:a (t+ m* p₁+ p₂) - a (t+ m* p₁)= s₂ (t+ m* p₁):=rfl
    have heq:(m:ℤ)*(s₁ (t+ p₂) - s₁ t)= s₂ (t+ m* p₁) - (a (t+ p₂) - a t):=by
      rw [show t+ p₂+ m* p₁= t+ m* p₁+ p₂ by omega] at h1
      linarith
    have habs1 : |(m:ℤ)*(s₁ (t+ p₂) - s₁ t)| ≥ (m:ℤ):=by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg m)]
      have hge1:1 ≤ |s₁ (t+ p₂) - s₁ t|:=by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      nlinarith
    have habs2 : |s₂ (t+ m* p₁) - (a (t+ p₂) - a t)| ≤ B+ |a (t+ p₂) - a t|:=by
      have:=abs_sub (s₂ (t+ m* p₁)) (a (t+ p₂) - a t)
      have:=hB m
      linarith
    rw [heq] at habs1
    have hnn_m:0 ≤ |a (t+ p₂) - a t| + B:=by
      have h0:0 ≤ |a (t+ p₂) - a t|:=abs_nonneg _
      have hB0:0 ≤ B:=le_trans (abs_nonneg _) (hB 0)
      linarith
    have hm_val:(m:ℤ)= |a (t+ p₂) - a t| + B+1:=by
      dsimp [m]; rw [Int.toNat_of_nonneg hnn_m]
    linarith
  have hs₂_per1:∀ t,N ≤ t→ s₂ (t+ p₁)= s₂ t:=by
    intro t ht
    have h1:=hratio (t+ p₁) (by omega)
    have h2:=hratio t ht
    rw [hs₁_per1 t ht] at h1
    exact mul_left_cancel₀ (by omega:(p₁:ℤ)≠0) (by linarith)
  let g:=Nat.gcd p₁ p₂
  have hg_pos:0 < g:=Nat.gcd_pos_of_pos_left p₂ hp₁
  have hbez:∃ u v:ℕ,u* p₁= v* p₂+ g:=by
    have hgcd:=Nat.gcd_eq_gcd_ab p₁ p₂
    set A:=Nat.gcdA p₁ p₂
    set B:=Nat.gcdB p₁ p₂
    let k:ℕ:=(max (-A) B).toNat+1
    let u:ℕ:=(A+(k:ℤ)*(p₂:ℤ)).toNat
    let v:ℕ:=((k:ℤ)*(p₁:ℤ) - B).toNat
    have hu_nn:0 ≤ A+(k:ℤ)*(p₂:ℤ):=by
      have:(k:ℤ) ≥ -A:=by dsimp [k]; omega
      nlinarith
    have hv_nn:0 ≤ (k:ℤ)*(p₁:ℤ) - B:=by
      have:(k:ℤ) ≥ B:=by dsimp [k]; omega
      nlinarith
    refine ⟨u,v,?_⟩
    have hu_cast:(u:ℤ)= A+(k:ℤ)*(p₂:ℤ):=Int.toNat_of_nonneg hu_nn
    have hv_cast:(v:ℤ)=(k:ℤ)*(p₁:ℤ) - B:=Int.toNat_of_nonneg hv_nn
    have heq:(u:ℤ)*(p₁:ℤ)=(v:ℤ)*(p₂:ℤ)+(g:ℤ):=by
      rw [hu_cast,hv_cast]
      dsimp only [g]
      linear_combination -hgcd
    exact_mod_cast heq
  obtain ⟨u,v,huv⟩:=hbez
  have per_g:∀ (f:ℕ→ ℤ),
      (∀ t,N ≤ t→ f (t+ p₁)= f t)→(∀ t,N ≤ t→ f (t+ p₂)= f t) →
      ∀ t,N ≤ t→ f (t+ g)= f t:=by
    intro f hf1 hf2 t ht
    have hm1:∀ t,N ≤ t→ ∀ m,f (t+ m* p₁)= f t:=by
      intro t ht m
      induction m with
      | zero=> simp
      | succ m ih=> rw [show t+(m+1)* p₁=(t+ m* p₁)+ p₁ by ring,hf1 _ (by omega),ih]
    have hm2:∀ t,N ≤ t→ ∀ m,f (t+ m* p₂)= f t:=by
      intro t ht m
      induction m with
      | zero=> simp
      | succ m ih=> rw [show t+(m+1)* p₂=(t+ m* p₂)+ p₂ by ring,hf2 _ (by omega),ih]
    have h1:=hm1 t ht u
    have h2:=hm2 (t+ g) (by omega) v
    rw [show t+ g+ v* p₂= t+ u* p₁ by omega] at h2
    rw [← h2,h1]
  have hs₁_perg:=per_g s₁ hs₁_per1 hs₁_per2
  have hs₂_perg:=per_g s₂ hs₂_per1 hs₂_per2
  let sg:ℕ→ ℤ:=fun t=>(u:ℤ)* s₁ t - (v:ℤ)* s₂ t
  have hdiff_g:∀ t,N ≤ t→ a (t+ g) - a t= sg t:=by
    intro t ht
    have h1:=ha_mul1 t ht u
    have h2:=ha_mul2 (t+ g) (by omega) v
    rw [show t+ g+ v* p₂= t+ u* p₁ by omega] at h2
    rw [hs₂_perg t ht] at h2
    dsimp only [sg]; linarith
  have hsg_nn:∀ t,N ≤ t→0 ≤ sg t:=by
    intro t ht
    have h1:(p₂:ℤ)* sg t=(g:ℤ)* s₂ t:=by
      dsimp only [sg]
      have hrat:=hratio t ht
      have huv':(u:ℤ)*(p₁:ℤ)=(v:ℤ)*(p₂:ℤ)+(g:ℤ):=by exact_mod_cast huv
      calc (p₂:ℤ)*((u:ℤ)* s₁ t - (v:ℤ)* s₂ t)
          = (u:ℤ)*((p₂:ℤ)* s₁ t) - (v:ℤ)*(p₂:ℤ)* s₂ t:=by ring
        _=(u:ℤ)*((p₁:ℤ)* s₂ t) - (v:ℤ)*(p₂:ℤ)* s₂ t:=by rw [hrat]
        _=((u:ℤ)*(p₁:ℤ) - (v:ℤ)*(p₂:ℤ))* s₂ t:=by ring
        _=(g:ℤ)* s₂ t:=by rw [huv']; ring
    have hs2_nn:0 ≤ s₂ t:=by rw [hs₂_eq t ht]; exact Nat.cast_nonneg _
    have hmul_nn:0 ≤ (p₂:ℤ)* sg t:=by rw [h1]; positivity
    exact nonneg_of_mul_nonneg_right hmul_nn (by omega)
  have hsg_per:∀ t,N ≤ t→ sg (t+ g)= sg t:=by
    intro t ht
    dsimp only [sg]
    rw [hs₁_perg t ht,hs₂_perg t ht]
  let baseG:Fin g→ ℤ:=fun i=> a (N+ i.val)
  let stepG:Fin g→ ℕ:=fun i=>(sg (N+ i.val)).toNat
  refine ⟨baseG,stepG,hg_pos,N,fun b i=> ?_⟩
  rw [ha_some _ (by omega)]
  congr 1
  induction b with
  | zero=> simp [baseG]
  | succ b ih =>
    rw [show N+(b+1)* g+ i.val=(N+ b* g+ i.val)+ g by ring]
    have hstep:=hdiff_g (N+ b* g+ i.val) (by omega)
    have hsg_b:sg (N+ b* g+ i.val)= sg (N+ i.val):=by
      clear hstep ih
      induction b with
      | zero=> simp
      | succ b ihb =>
        rw [show N+(b+1)* g+ i.val=(N+ b* g+ i.val)+ g by ring,
          hsg_per _ (by omega),ihb]
    have hcast:(stepG i:ℤ)= sg (N+ i.val):=
      Int.toNat_of_nonneg (hsg_nn (N+ i.val) (by omega))
    rw [hsg_b,← hcast] at hstep
    push_cast; linarith
lemma minimal_period_dvd {x:ℝ} {p:ℕ}
    (hp:HasPeriod x p) (hmin:∀ q,HasPeriod x q→ p ≤ q) :
    ∀ q,HasPeriod x q→ p∣ q:=by
  intro q hq
  have hg:=hasPeriod_gcd hp hq
  have hle1:p ≤ Nat.gcd p q:=hmin _ hg
  have hp_pos:0 < p:=hp.choose_spec.choose_spec.1
  have hle2:Nat.gcd p q ≤ p:=Nat.gcd_le_left q hp_pos
  have heq:Nat.gcd p q= p:=le_antisymm hle2 hle1
  rw [← heq]
  exact Nat.gcd_dvd_right p q
lemma constSet_subset {x:ℝ} {p₁ p₂:ℕ}
    {base₁:Fin p₁→ ℤ} {step₁:Fin p₁→ ℕ}
    {base₂:Fin p₂→ ℤ} {step₂:Fin p₂→ ℕ}
    (h1:Expands x p₁ base₁ step₁) (h2:Expands x p₂ base₂ step₂) :
    {z:ℤ | ∃ i,step₁ i=0∧ z= base₁ i} ⊆ {z:ℤ | ∃ j,step₂ j=0∧ z= base₂ j}:=by
  obtain ⟨hp₁,off₁,hd₁⟩:=h1
  obtain ⟨hp₂,off₂,hd₂⟩:=h2
  rintro z ⟨i,hsi,rfl⟩
  let b₀:=off₂+1
  let t₀:=off₁+ b₀* p₁+ i.val
  have ht₀:off₂ ≤ t₀:=by
    have:b₀ ≤ b₀* p₁:=Nat.le_mul_of_pos_right _ hp₁
    dsimp only [t₀]; omega
  let b₂:=(t₀ - off₂) / p₂
  let j:Fin p₂:=⟨(t₀ - off₂)% p₂,Nat.mod_lt _ hp₂⟩
  have hidx0:off₂+ b₂* p₂+ j.val= t₀:=by
    have hdm:=Nat.div_add_mod (t₀ - off₂) p₂
    rw [Nat.mul_comm] at hdm
    dsimp only [b₂,j]; omega
  have h0:base₁ i= base₂ j+(b₂:ℤ)*(step₂ j:ℤ):=by
    have ha:=hd₁ b₀ i
    have hb:=hd₂ b₂ j
    rw [hidx0] at hb
    rw [ha] at hb
    simp only [hsi,Int.ofNat_zero,mul_zero,add_zero,Option.some.injEq] at hb
    exact hb
  have h1':base₁ i= base₂ j+((b₂+ p₁:ℕ):ℤ)*(step₂ j:ℤ):=by
    have ha:=hd₁ (b₀+ p₂) i
    have hb:=hd₂ (b₂+ p₁) j
    have hidx1:off₂+(b₂+ p₁)* p₂+ j.val= off₁+(b₀+ p₂)* p₁+ i.val:=by
      dsimp [t₀] at hidx0; linarith
    rw [hidx1,ha] at hb
    simp only [hsi,Int.ofNat_zero,mul_zero,add_zero,Option.some.injEq] at hb
    exact hb
  have hsj:step₂ j=0:=by
    have:(p₁:ℤ)*(step₂ j:ℤ)=0:=by push_cast at h1'; linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · exact_mod_cast h
  refine ⟨j,hsj,?_⟩
  rw [hsj] at h0
  simpa using h0
lemma constSet_eq {x:ℝ} {p₁ p₂:ℕ}
    {base₁:Fin p₁→ ℤ} {step₁:Fin p₁→ ℕ}
    {base₂:Fin p₂→ ℤ} {step₂:Fin p₂→ ℕ}
    (h1:Expands x p₁ base₁ step₁) (h2:Expands x p₂ base₂ step₂) :
    {z:ℤ | ∃ i,step₁ i=0∧ z= base₁ i}= {z:ℤ | ∃ j,step₂ j=0∧ z= base₂ j}:=
  Set.Subset.antisymm (constSet_subset h1 h2) (constSet_subset h2 h1)
def lamMat_pH4 (M₀:Mat2):ℕ→ Mat2
  | 0=> M₀
  | k+1=>(lamMat_pH4 M₀ k).mul (Mat2.S ((4* k+2:ℕ):ℤ))
def lamStepProd (a:ℕ):ℕ→ Mat2
  | 0=> Mat2.I
  | len+1=>(lamStepProd a len).mul (Mat2.S ((4*(a+ len)+2:ℕ):ℤ))
lemma lamStepProd_add (a m₁ m₂:ℕ) :
    lamStepProd a (m₁+ m₂)=(lamStepProd a m₁).mul (lamStepProd (a+ m₁) m₂):=by
  induction m₂ with
  | zero=> simp [lamStepProd,Mat2.mul_I]
  | succ m₂ ih =>
    rw [← Nat.add_assoc,lamStepProd,ih,lamStepProd,Mat2.mul_assoc,Nat.add_assoc]
lemma lamMat_eq_mul_stepProd (M₀:Mat2) (k:ℕ) :
    lamMat_pH4 M₀ k= M₀.mul (lamStepProd 0 k):=by
  induction k with
  | zero=> simp [lamMat_pH4,lamStepProd,Mat2.mul_I]
  | succ k ih =>
    simp only [lamMat_pH4,ih,lamStepProd,Nat.zero_add,Mat2.mul_assoc]
lemma lamMat_det_abs_pH4 (M₀:Mat2) (k:ℕ) :
    (lamMat_pH4 M₀ k).det.natAbs= M₀.det.natAbs:=by
  induction k with
  | zero=> rfl
  | succ k ih =>
    simp only [lamMat_pH4,Mat2.det_mul,Mat2.det_S,mul_neg_one,Int.natAbs_neg,ih]
lemma lamMat_cd_step_pH4 (M₀:Mat2) (k:ℕ) :
    (lamMat_pH4 M₀ (k+1)).c=((4* k+2:ℕ):ℤ)*(lamMat_pH4 M₀ k).c+(lamMat_pH4 M₀ k).d ∧
    (lamMat_pH4 M₀ (k+1)).d=(lamMat_pH4 M₀ k).c:=by
  simp [lamMat_pH4,Mat2.mul,Mat2.S,mul_comm]
lemma lamMat_eventually_growing_pH4 (M₀:Mat2) (hdet:M₀.det≠0) :
    ∃ k₀:ℕ,∀ k,k₀ ≤ k →
      (lamMat_pH4 M₀ k).d.natAbs < (lamMat_pH4 M₀ k).c.natAbs:=by
  have persist:∀ k,1 ≤ k→(lamMat_pH4 M₀ k).d.natAbs < (lamMat_pH4 M₀ k).c.natAbs →
      ∀ j,k ≤ j→(lamMat_pH4 M₀ j).d.natAbs < (lamMat_pH4 M₀ j).c.natAbs:=by
    intro k hk hlt j hj
    obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction m with
    | zero=> simpa using hlt
    | succ m ih =>
      have h1:=ih (by omega)
      rw [← Nat.add_assoc]
      obtain ⟨hc,hd⟩:=lamMat_cd_step_pH4 M₀ (k+ m)
      have hcoeff:6 ≤ 4*(k+ m)+2:=by omega
      rw [hc,hd]
      have htri:((4*(k+ m)+2:ℕ):ℤ).natAbs*(lamMat_pH4 M₀ (k+ m)).c.natAbs ≤
          (((4*(k+ m)+2:ℕ):ℤ)*(lamMat_pH4 M₀ (k+ m)).c +
            (lamMat_pH4 M₀ (k+ m)).d).natAbs+(lamMat_pH4 M₀ (k+ m)).d.natAbs:=by
        have:=Int.natAbs_add_le
          (((4*(k+ m)+2:ℕ):ℤ)*(lamMat_pH4 M₀ (k+ m)).c+(lamMat_pH4 M₀ (k+ m)).d)
          (-(lamMat_pH4 M₀ (k+ m)).d)
        simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul] at this
        exact this
      simp only [Int.natAbs_natCast] at htri
      have h3c:6*(lamMat_pH4 M₀ (k+ m)).c.natAbs ≤
          (4*(k+ m)+2)*(lamMat_pH4 M₀ (k+ m)).c.natAbs:=
        Nat.mul_le_mul_right _ hcoeff
      omega
  suffices hfind:∀ B:ℕ,∀ k,1 ≤ k→(lamMat_pH4 M₀ k).d.natAbs ≤ B →
      ∃ j,1 ≤ j∧(lamMat_pH4 M₀ j).d.natAbs < (lamMat_pH4 M₀ j).c.natAbs by
    obtain ⟨j,hj1,hjlt⟩:=hfind (lamMat_pH4 M₀ 1).d.natAbs 1 le_rfl le_rfl
    exact ⟨j,persist j hj1 hjlt⟩
  intro B
  induction B using Nat.strong_induction_on with
  | h B ih =>
    intro k hk hB
    by_cases hlt:(lamMat_pH4 M₀ k).d.natAbs < (lamMat_pH4 M₀ k).c.natAbs
    · exact ⟨k,hk,hlt⟩
    · by_cases hc0:(lamMat_pH4 M₀ k).c=0
      · have hd0:(lamMat_pH4 M₀ k).d≠0:=by
          intro hd0
          have hdk:(lamMat_pH4 M₀ k).det.natAbs= M₀.det.natAbs:=lamMat_det_abs_pH4 M₀ k
          have:(lamMat_pH4 M₀ k).det=0:=by simp [Mat2.det,hc0,hd0]
          rw [this] at hdk
          exact hdet (Int.natAbs_eq_zero.mp hdk.symm)
        obtain ⟨hc',hd'⟩:=lamMat_cd_step_pH4 M₀ k
        refine ⟨k+1,by omega,?_⟩
        rw [hc',hd',hc0]
        simp [Int.natAbs_pos.mpr hd0]
      · by_cases heq:(lamMat_pH4 M₀ k).d.natAbs=(lamMat_pH4 M₀ k).c.natAbs
        · obtain ⟨hc',hd'⟩:=lamMat_cd_step_pH4 M₀ k
          have hcoeff:6 ≤ 4* k+2:=by omega
          have hcpos:0 < (lamMat_pH4 M₀ k).c.natAbs:=Int.natAbs_pos.mpr hc0
          have htri:((4* k+2:ℕ):ℤ).natAbs*(lamMat_pH4 M₀ k).c.natAbs ≤
              (((4* k+2:ℕ):ℤ)*(lamMat_pH4 M₀ k).c+(lamMat_pH4 M₀ k).d).natAbs +
              (lamMat_pH4 M₀ k).d.natAbs:=by
            have:=Int.natAbs_add_le
              (((4* k+2:ℕ):ℤ)*(lamMat_pH4 M₀ k).c+(lamMat_pH4 M₀ k).d)
              (-(lamMat_pH4 M₀ k).d)
            simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_mul] at this
            exact this
          simp only [Int.natAbs_natCast] at htri
          have h3c:6*(lamMat_pH4 M₀ k).c.natAbs ≤ (4* k+2)*(lamMat_pH4 M₀ k).c.natAbs:=
            Nat.mul_le_mul_right _ hcoeff
          refine ⟨k+1,by omega,?_⟩
          rw [hc',hd']
          omega
        · have hstrict:(lamMat_pH4 M₀ k).c.natAbs < B:=by omega
          obtain ⟨_,hd'⟩:=lamMat_cd_step_pH4 M₀ k
          exact ih (lamMat_pH4 M₀ k).c.natAbs hstrict (k+1) (by omega) (by rw [hd'])
lemma lamMat_act_eq_pH4 (M₀:Mat2) :
    ∀ k,(lamMat_pH4 M₀ k).act (lamT_pH4 k)= M₀.act (lamT_pH4 0):=by
  intro k
  induction k with
  | zero=> rfl
  | succ k ih =>
    rw [← ih,lamMat_pH4]
    have ht1:lamT_pH4 (k+1)≠0:=(lamT_pos_pH4 (k+1)).ne'
    have hS:(Mat2.S ((4* k+2:ℕ):ℤ)).act (lamT_pH4 (k+1))= lamT_pH4 k:=by
      rw [Mat2.S_act _ ht1,lamT_rec_pH4 k]; push_cast; rfl
    have hdenS:((Mat2.S ((4* k+2:ℕ):ℤ)).c:ℝ)* lamT_pH4 (k+1) +
        ((Mat2.S ((4* k+2:ℕ):ℤ)).d:ℝ)≠0:=by
      simpa [Mat2.S] using ht1
    rw [Mat2.mul_act _ _ hdenS,hS]
lemma initial_reduction_pH4 (M₀:Mat2) (hdet:M₀.det≠0) :
    let K:=M₀.det.natAbs
    ∃ (k₀:ℕ) (pref:List ℤ) (U₀:Mat2) (A D:ℕ) (B:ℤ),
      3* K+1 ≤ k₀ ∧
      (∀ d ∈ pref.tail,1 ≤ d) ∧
      U₀.det.natAbs=1 ∧
      lamMat_pH4 M₀ k₀= U₀.mul ⟨(A:ℤ),B,0,(D:ℤ)⟩ ∧
      0 < A∧0 < D∧ A* D= K ∧
      |B| ≤ 2*(K:ℤ) ∧
      M₀.act (lamT_pH4 0) =
        (Mat2.listProd pref).act (((A:ℝ)* lamT_pH4 k₀+(B:ℝ)) / (D:ℝ)):=by
  intro K
  have hKpos:0 < K:=Int.natAbs_pos.mpr hdet
  obtain ⟨k₁,hk₁⟩:=lamMat_eventually_growing_pH4 M₀ hdet
  let k₀:=max k₁ (3* K+1)
  have hk₀_1:k₁ ≤ k₀:=le_max_left _ _
  have hk₀_2:3* K+1 ≤ k₀:=le_max_right _ _
  let Mk:=lamMat_pH4 M₀ k₀
  have hlt:Mk.d.natAbs < Mk.c.natAbs:=hk₁ k₀ hk₀_1
  have hc_ne:Mk.c≠0:=by
    intro h; rw [h] at hlt; simp at hlt
  let sgn:ℤ:=if 0 < Mk.c then 1 else -1
  have hsgn_sq:sgn* sgn=1:=by dsimp [sgn]; split_ifs <;> norm_num
  let M:Mat2:=Mk.smul sgn
  have hMc_pos:0 < M.c:=by
    dsimp [M,Mat2.smul,sgn]; split_ifs <;> omega
  have hMd_lt:M.d.natAbs < M.c.natAbs:=by
    dsimp [M,Mat2.smul,sgn]; split_ifs <;> simpa [Int.natAbs_neg] using hlt
  have hMdet_abs:M.det.natAbs= K:=by
    have h1:M.det= Mk.det:=by
      dsimp [M]; rw [Mat2.det_smul,show sgn^2= sgn* sgn by ring,hsgn_sq,one_mul]
    rw [h1]; exact lamMat_det_abs_pH4 M₀ k₀
  have hM_act:M.act (lamT_pH4 k₀)= Mk.act (lamT_pH4 k₀):=by
    dsimp [M,Mat2.smul,Mat2.act,sgn]
    split_ifs
    · simp
    · simp only [Int.cast_neg,neg_mul,one_mul]
      rw [show -((Mk.a:ℝ)* lamT_pH4 k₀)+ -(Mk.b:ℝ) =
            -((Mk.a:ℝ)* lamT_pH4 k₀+(Mk.b:ℝ)) by ring,
          show -((Mk.c:ℝ)* lamT_pH4 k₀)+ -(Mk.d:ℝ) =
            -((Mk.c:ℝ)* lamT_pH4 k₀+(Mk.d:ℝ)) by ring,
          neg_div_neg_eq]
  let A:ℕ:=Int.gcd M.a M.c
  have hApos:0 < A:=by
    have:0 < M.c.natAbs:=Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.gcd_pos_of_pos_right _ this
  have hA_dvd_a:(A:ℤ)∣ M.a:=Int.gcd_dvd_left M.a M.c
  have hA_dvd_c:(A:ℤ)∣ M.c:=Int.gcd_dvd_right M.a M.c
  let P:ℤ:=M.a / (A:ℤ)
  let Q:ℕ:=M.c.natAbs / A
  have hQpos:0 < Q:=by
    have h1:A∣ M.c.natAbs:=Int.natAbs_dvd_natAbs.mpr hA_dvd_c
    have h2:0 < M.c.natAbs:=Int.natAbs_pos.mpr hMc_pos.ne'
    exact Nat.div_pos (Nat.le_of_dvd h2 h1) hApos
  have hMa:M.a=(A:ℤ)* P:=(Int.mul_ediv_cancel' hA_dvd_a).symm
  have hMc:M.c=(A:ℤ)*(Q:ℤ):=by
    have h1:M.c=(M.c.natAbs:ℤ):=(Int.natAbs_of_nonneg hMc_pos.le).symm
    have h2:A* Q= M.c.natAbs:=Nat.mul_div_cancel' (Int.natAbs_dvd_natAbs.mpr hA_dvd_c)
    rw [h1]; exact_mod_cast h2.symm
  have hcop:Int.gcd P (Q:ℤ)=1:=by
    have h1:Int.gcd M.a M.c= A* Int.gcd P (Q:ℤ):=by
      rw [hMa,hMc]; simp [Int.gcd_def,Int.natAbs_mul,Nat.gcd_mul_left]
    exact Nat.eq_of_mul_eq_mul_left hApos (by omega)
  have hA_dvd_K:A∣ K:=by
    rw [← hMdet_abs]
    have:(A:ℤ)∣ M.det:=by
      unfold Mat2.det
      exact dvd_sub (dvd_mul_of_dvd_left hA_dvd_a _) (dvd_mul_of_dvd_right hA_dvd_c _)
    exact Int.natAbs_dvd_natAbs.mpr this
  let D:ℕ:=K / A
  have hAD:A* D= K:=Nat.mul_div_cancel' hA_dvd_K
  have hDpos:0 < D:=by
    by_contra h; push Not at h
    have hD0:D=0:=Nat.eq_zero_of_le_zero h
    rw [hD0,mul_zero] at hAD; omega
  let wantOdd:Bool:=decide (M.det < 0)
  let pref:=parityCF P Q wantOdd
  obtain ⟨_,hpref_tail,hVa,hVc,hVd0,hVdle,hVdet⟩:=parityCF_spec P Q hQpos hcop wantOdd
  set V:=Mat2.listProd pref
  have hMdet_sign:M.det=(if wantOdd then -1 else 1)*(K:ℤ):=by
    dsimp [wantOdd]
    have hK_eq:(K:ℤ)= |M.det|:=by rw [← hMdet_abs]; exact Int.natCast_natAbs M.det
    rw [hK_eq]
    by_cases hneg:M.det < 0
    · simp [hneg,abs_of_neg hneg]
    · simp [hneg,abs_of_nonneg (not_lt.mp hneg)]
  have hQ_dvd:(Q:ℤ)∣ M.d - (D:ℤ)* V.d:=by
    have h1:(A:ℤ)*(P* M.d - (Q:ℤ)* M.b)= M.det:=by
      unfold Mat2.det; rw [hMa,hMc]; ring
    have h2:P* M.d - (Q:ℤ)* M.b=(if wantOdd then -1 else 1)*(D:ℤ):=by
      have hK':(K:ℤ)=(A:ℤ)*(D:ℤ):=by exact_mod_cast hAD.symm
      rw [hMdet_sign,hK'] at h1
      exact mul_left_cancel₀ (by omega:(A:ℤ)≠0) (by linear_combination h1)
    have h3:P* V.d - (Q:ℤ)* V.b=(if wantOdd then -1 else 1):=by
      rw [← hVdet,Mat2.det,hVa,hVc]; ring
    have h4:P*(M.d - (D:ℤ)* V.d)=(Q:ℤ)*(M.b - (D:ℤ)* V.b):=by
      linear_combination h2 - (D:ℤ)* h3
    have hQdvdP:(Q:ℤ)∣ P*(M.d - (D:ℤ)* V.d):=⟨M.b - (D:ℤ)* V.b,h4⟩
    have hcop_sym:IsCoprime (Q:ℤ) P:=by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_comm]; exact hcop
    exact hcop_sym.dvd_of_dvd_mul_left hQdvdP
  let B:ℤ:=(M.d - (D:ℤ)* V.d) / (Q:ℤ)
  have hB_eq:M.d= B*(Q:ℤ)+(D:ℤ)* V.d:=by
    have h1:(Q:ℤ)* B= M.d - (D:ℤ)* V.d:=Int.mul_ediv_cancel' hQ_dvd
    linarith
  have hMb_eq:M.b= B* P+(D:ℤ)* V.b:=by
    have h1:(A:ℤ)*(P* M.d - (Q:ℤ)* M.b)= M.det:=by
      unfold Mat2.det; rw [hMa,hMc]; ring
    have h2:P* M.d - (Q:ℤ)* M.b=(if wantOdd then -1 else 1)*(D:ℤ):=by
      have hK':(K:ℤ)=(A:ℤ)*(D:ℤ):=by exact_mod_cast hAD.symm
      rw [hMdet_sign,hK'] at h1
      exact mul_left_cancel₀ (by omega:(A:ℤ)≠0) (by linear_combination h1)
    have h3:P* V.d - (Q:ℤ)* V.b=(if wantOdd then -1 else 1):=by
      rw [← hVdet,Mat2.det,hVa,hVc]; ring
    have h4:(Q:ℤ)* M.b=(Q:ℤ)*(B* P+(D:ℤ)* V.b):=by
      linear_combination -h2+(D:ℤ)* h3+ P* hB_eq
    exact mul_left_cancel₀ (by omega:(Q:ℤ)≠0) h4
  have hMat_eq:M= V.mul ⟨(A:ℤ),B,0,(D:ℤ)⟩:=by
    apply Mat2.ext
    · simp only [Mat2.mul,mul_zero,add_zero,hVa]; linarith
    · simp only [Mat2.mul,hVa]; linarith
    · simp only [Mat2.mul,mul_zero,add_zero,hVc]; linarith
    · simp only [Mat2.mul,hVc]; linarith
  have hMk_eq:Mk=(V.smul sgn).mul ⟨(A:ℤ),B,0,(D:ℤ)⟩:=by
    rw [Mat2.smul_mul,← hMat_eq]
    dsimp [M]; rw [Mat2.smul_smul,hsgn_sq,Mat2.one_smul]
  have hU₀_det:(V.smul sgn).det.natAbs=1:=by
    rw [Mat2.det_smul,show sgn^2= sgn* sgn by ring,hsgn_sq,one_mul,hVdet]
    cases wantOdd <;> decide
  have hB_bound : |B| ≤ 2*(K:ℤ):=by
    have h1 : |B| * (Q:ℤ)= |B*(Q:ℤ)|:=by
      rw [abs_mul,abs_of_pos (by omega:(0:ℤ) < (Q:ℤ))]
    have h2 : |M.d| ≤ (A:ℤ)*(Q:ℤ):=by
      have h3:(M.d.natAbs:ℤ) ≤ (M.c.natAbs:ℤ):=by exact_mod_cast hMd_lt.le
      rw [Int.natCast_natAbs,Int.natCast_natAbs] at h3
      rw [hMc,abs_of_pos (by positivity:(0:ℤ) < (A:ℤ)*(Q:ℤ))] at h3
      exact h3
    have h3 : |(D:ℤ)* V.d| ≤ (D:ℤ)*(Q:ℤ):=by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hVdle (by omega)
    have h4 : |B*(Q:ℤ)| ≤ |M.d| + |(D:ℤ)* V.d|:=by
      have:B*(Q:ℤ)= M.d - (D:ℤ)* V.d:=by linarith
      rw [this]; exact abs_sub M.d ((D:ℤ)* V.d)
    have h5 : |B| * (Q:ℤ) ≤ ((A:ℤ)+(D:ℤ))*(Q:ℤ):=by linarith
    have h6 : |B| ≤ (A:ℤ)+(D:ℤ):=le_of_mul_le_mul_right h5 (by omega)
    have hAK:A ≤ K:=Nat.le_of_dvd hKpos hA_dvd_K
    have hDK:D ≤ K:=Nat.div_le_self K A
    omega
  refine ⟨k₀,pref,V.smul sgn,A,D,B,hk₀_2,hpref_tail,hU₀_det,hMk_eq,hApos,hDpos,hAD,hB_bound,?_⟩
  rw [← lamMat_act_eq_pH4 M₀ k₀,← hM_act,hMat_eq]
  have hD_ne:((0:ℤ):ℝ)* lamT_pH4 k₀+((D:ℤ):ℝ)≠0:=by
    simp only [Int.cast_zero,zero_mul,zero_add]
    exact_mod_cast hDpos.ne'
  rw [Mat2.mul_act V ⟨(A:ℤ),B,0,(D:ℤ)⟩ hD_ne]
  congr 1; simp [Mat2.act]
def nextDigitData_pH4 (K:ℕ) (A D:ℕ) (B:ℤ) (k:ℕ) :
    ℤ × List ℤ × ℕ × ℤ × ℕ:=
  let c:ℤ:=((4* k+2:ℕ):ℤ)
  let num:ℤ:=(A:ℤ)* c+ B
  let q:ℤ:=num / (D:ℤ)
  let r:ℕ:=(num%(D:ℤ)).toNat
  let g:ℕ:=Nat.gcd D r
  let Q₁:ℕ:=D / g
  let R₁:ℕ:=r / g
  let tl:List ℤ:=evenTail Q₁ R₁
  let Q'₁:ℤ:=(Mat2.listProd tl).b
  (q,tl,g,-((A:ℤ)* Q'₁),K / g)
lemma nextDigitData_step_pH4 (K:ℕ) (hK:0 < K)
    (A D:ℕ) (B:ℤ) (k:ℕ)
    (hA:0 < A) (hD:0 < D) (hAD:A* D= K)
    (hk:3* K+1 ≤ k) :
    let res:=nextDigitData_pH4 K A D B k
    let q:=res.1
    let tl:=res.2.1
    let A':=res.2.2.1
    let B':=res.2.2.2.1
    let D':=res.2.2.2.2
    tl.length%2=0 ∧
    (∀ d ∈ tl,1 ≤ d) ∧
    (∀ d ∈ tl,d ≤ (K:ℤ) - 1) ∧
    0 < A'∧0 < D'∧ A'* D'= K ∧
    -(D':ℤ) < B'∧ B' ≤ 0 ∧
    1 < ((A':ℝ)* lamT_pH4 (k+1)+(B':ℝ)) / (D':ℝ) ∧
    (Mat2.listProd (q :: tl)).mul ⟨(A':ℤ),B',0,(D':ℤ)⟩ =
      (Mat2.mk (A:ℤ) B 0 (D:ℤ)).mul (Mat2.S ((4* k+2:ℕ):ℤ)) ∧
    ((A:ℝ)* lamT_pH4 k+(B:ℝ)) / (D:ℝ) =
      (Mat2.listProd (q :: tl)).act (((A':ℝ)* lamT_pH4 (k+1)+(B':ℝ)) / (D':ℝ)):=by
  dsimp only [nextDigitData_pH4]
  set c:ℤ:=((4* k+2:ℕ):ℤ)
  set num:ℤ:=(A:ℤ)* c+ B
  set q:ℤ:=num / (D:ℤ)
  set r:ℕ:=(num%(D:ℤ)).toNat
  set g:ℕ:=Nat.gcd D r
  set Q₁:ℕ:=D / g
  set R₁:ℕ:=r / g
  set tl:List ℤ:=evenTail Q₁ R₁
  set W:Mat2:=Mat2.listProd tl
  have hr_nn:0 ≤ num%(D:ℤ):=Int.emod_nonneg num (by omega)
  have hr_lt:num%(D:ℤ) < (D:ℤ):=Int.emod_lt_of_pos num (by omega)
  have hr_cast:(r:ℤ)= num%(D:ℤ):=Int.toNat_of_nonneg hr_nn
  have hnum_eq:num= q*(D:ℤ)+(r:ℤ):=by
    have:=Int.emod_add_mul_ediv num (D:ℤ)
    rw [← hr_cast] at this; linarith
  have hg_pos:0 < g:=Nat.gcd_pos_of_pos_left r hD
  have hg_dvd_D:g∣ D:=Nat.gcd_dvd_left D r
  have hg_dvd_r:g∣ r:=Nat.gcd_dvd_right D r
  have hg_dvd_K:g∣ K:=dvd_trans hg_dvd_D (by rw [← hAD]; exact dvd_mul_left D A)
  have hQ₁_pos:0 < Q₁:=Nat.div_pos (Nat.le_of_dvd hD hg_dvd_D) hg_pos
  have hgQ₁:g* Q₁= D:=Nat.mul_div_cancel' hg_dvd_D
  have hgR₁:g* R₁= r:=Nat.mul_div_cancel' hg_dvd_r
  have hR₁_lt:R₁ < Q₁:=by
    have:g* R₁ < g* Q₁:=by rw [hgR₁,hgQ₁]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hcop:Nat.Coprime R₁ Q₁:=(Nat.coprime_div_gcd_div_gcd hg_pos).symm
  obtain ⟨htl_even,htl_pos,hWa,hWc,hWb0,hWblt,hWdet⟩:=evenTail_spec Q₁ R₁ hQ₁_pos hR₁_lt hcop
  have hQ₁_le_K:Q₁ ≤ K:=calc
    Q₁ ≤ D:=Nat.div_le_self D g
    _ ≤ A* D:=Nat.le_mul_of_pos_left _ hA
    _= K:=hAD
  have htl_le:∀ d ∈ tl,d ≤ (K:ℤ) - 1:=by
    intro d hd
    have:=evenTail_le Q₁ R₁ hQ₁_pos hR₁_lt d hd
    omega
  set D':ℕ:=K / g
  have hgD':g* D'= K:=Nat.mul_div_cancel' hg_dvd_K
  have hD'_pos:0 < D':=by
    by_contra h; push Not at h
    have hD'0:D'=0:=Nat.eq_zero_of_le_zero h
    rw [hD'0,mul_zero] at hgD'; omega
  have hD'_eq:D'= A* Q₁:=by
    have:g* D'= g*(A* Q₁):=by
      calc g* D'= K:=hgD'
        _= A* D:=hAD.symm
        _= A*(g* Q₁):=by rw [hgQ₁]
        _= g*(A* Q₁):=by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos this
  set B':ℤ:=-((A:ℤ)* W.b)
  have hB'_le:B' ≤ 0:=by dsimp [B']; nlinarith
  have hB'_gt : -(D':ℤ) < B':=by
    dsimp [B']; rw [hD'_eq]; push_cast; nlinarith
  have ht_ge:((4*(k+1)+2:ℕ):ℝ) ≤ lamT_pH4 (k+1):=lamT_ge_pH4 (k+1)
  have hD'_le_K:D' ≤ K:=Nat.div_le_self K g
  have hy'_gt1:1 < ((g:ℝ)* lamT_pH4 (k+1)+(B':ℝ)) / (D':ℝ):=by
    rw [one_lt_div (by positivity:(0:ℝ) < (D':ℝ))]
    have hg1:(1:ℝ) ≤ (g:ℝ):=by exact_mod_cast hg_pos
    have hD'K:(D':ℝ) ≤ (K:ℝ):=by exact_mod_cast hD'_le_K
    have hB'gt' : -((D':ℝ)) < (B':ℝ):=by exact_mod_cast hB'_gt
    have ht_big:2*(K:ℝ) < lamT_pH4 (k+1):=by
      have:2* K < 4*(k+1)+2:=by omega
      have:(2*(K:ℝ)) < ((4*(k+1)+2:ℕ):ℝ):=by exact_mod_cast this
      linarith
    nlinarith
  set V:Mat2:=Mat2.listProd (q :: tl)
  have hV_eq:V=(Mat2.S q).mul W:=rfl
  have hmat_rhs:(Mat2.mk (A:ℤ) B 0 (D:ℤ)).mul (Mat2.S c)=⟨num,(A:ℤ),(D:ℤ),0⟩:=by
    apply Mat2.ext <;> simp [Mat2.mul,Mat2.S,num]
  have hmat:V.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩=⟨num,(A:ℤ),(D:ℤ),0⟩:=by
    rw [hV_eq,Mat2.mul_assoc]
    have hWmul:W.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩=⟨(D:ℤ),0,(r:ℤ),(A:ℤ)⟩:=by
      apply Mat2.ext
      · simp only [Mat2.mul,mul_zero,add_zero]
        rw [hWa]; exact_mod_cast (mul_comm Q₁ g ▸ hgQ₁)
      · simp only [Mat2.mul,B']
        rw [hWa,hD'_eq]; push_cast; ring
      · simp only [Mat2.mul,mul_zero,add_zero]
        rw [hWc]; exact_mod_cast (mul_comm R₁ g ▸ hgR₁)
      · simp only [Mat2.mul,B']
        have hdet1:(Q₁:ℤ)* W.d - W.b*(R₁:ℤ)=1:=by
          rw [← hWa,← hWc]; exact hWdet
        rw [hWc,hD'_eq]; push_cast
        linear_combination (A:ℤ)* hdet1
    rw [hWmul]
    apply Mat2.ext
    · simp only [Mat2.S,Mat2.mul,one_mul]; linarith
    · simp [Mat2.S,Mat2.mul]
    · simp [Mat2.S,Mat2.mul]
    · simp [Mat2.S,Mat2.mul]
  refine ⟨htl_even,htl_pos,htl_le,hg_pos,hD'_pos,hgD',hB'_gt,hB'_le,hy'_gt1,
    hmat.trans hmat_rhs.symm,?_⟩
  have hden_U:((0:ℤ):ℝ)* lamT_pH4 (k+1)+((D':ℤ):ℝ)≠0:=by
    simp only [Int.cast_zero,zero_mul,zero_add]
    exact_mod_cast hD'_pos.ne'
  have hact1:(V.mul ⟨(g:ℤ),B',0,(D':ℤ)⟩).act (lamT_pH4 (k+1)) =
      V.act (((g:ℝ)* lamT_pH4 (k+1)+(B':ℝ)) / (D':ℝ)):=by
    rw [Mat2.mul_act V _ hden_U]
    congr 1; simp [Mat2.act]
  rw [← hact1,hmat,lamT_rec_pH4 k]
  simp only [Mat2.act,Int.cast_zero,add_zero]
  have ht1:lamT_pH4 (k+1)≠0:=(lamT_pos_pH4 (k+1)).ne'
  have hD_ne:(D:ℝ)≠0:=by positivity
  have hnum':(num:ℝ)=(A:ℝ)*((4* k+2:ℕ):ℝ)+(B:ℝ):=by
    dsimp [num,c]; push_cast; ring
  rw [hnum']; push_cast; field_simp; ring
lemma nextDigitData_mod_eq_pH4 (K:ℕ) (A D:ℕ) (B:ℤ) (k₁ k₂:ℕ)
    (_hAD:A* D= K) (hmod:(4* k₁+2:ℤ) ≡ (4* k₂+2:ℤ) [ZMOD (D:ℤ)]) :
    (nextDigitData_pH4 K A D B k₁).2=(nextDigitData_pH4 K A D B k₂).2:=by
  dsimp only [nextDigitData_pH4]
  have hrem:((A:ℤ)*((4* k₁+2:ℕ):ℤ)+ B)%(D:ℤ) =
      ((A:ℤ)*((4* k₂+2:ℕ):ℤ)+ B)%(D:ℤ):=by
    have h1:(A:ℤ)*((4* k₁+2:ℕ):ℤ)+ B ≡
        (A:ℤ)*((4* k₂+2:ℕ):ℤ)+ B [ZMOD (D:ℤ)]:=by
      have hcast:((4* k₁+2:ℕ):ℤ) ≡ ((4* k₂+2:ℕ):ℤ) [ZMOD (D:ℤ)]:=by
        simpa using hmod
      exact (Int.ModEq.refl (A:ℤ)).mul hcast |>.add (Int.ModEq.refl B)
    exact h1
  simp only [hrem]
lemma nextDigitData_mod_K (K:ℕ) (A D:ℕ) (B:ℤ) (k₁ k₂:ℕ)
    (hAD:A* D= K) (hmod:k₁% K= k₂% K) :
    (nextDigitData_pH4 K A D B k₁).2=(nextDigitData_pH4 K A D B k₂).2:=by
  apply nextDigitData_mod_eq_pH4 K A D B k₁ k₂ hAD
  have hD_dvd_K:(D:ℤ)∣(K:ℤ):=⟨(A:ℤ),by exact_mod_cast (mul_comm A D ▸ hAD.symm)⟩
  have hK_mod:(k₁:ℤ) ≡ (k₂:ℤ) [ZMOD (K:ℤ)]:=by
    show (k₁:ℤ)%(K:ℤ)=(k₂:ℤ)%(K:ℤ)
    exact_mod_cast hmod
  have hD_mod:(k₁:ℤ) ≡ (k₂:ℤ) [ZMOD (D:ℤ)]:=hK_mod.of_dvd hD_dvd_K
  exact ((Int.ModEq.refl 4).mul hD_mod).add (Int.ModEq.refl 2)
lemma nextDigitData_q_shift_pH4 (K:ℕ) (A D:ℕ) (B:ℤ) (k b T:ℕ)
    (hD:0 < D) (hDT:D∣4* A* T) :
    (nextDigitData_pH4 K A D B (k+ b* T)).1 =
      (nextDigitData_pH4 K A D B k).1+(b:ℤ)*((4* A* T / D:ℕ):ℤ):=by
  dsimp only [nextDigitData_pH4]
  set qT:ℕ:=4* A* T / D
  have hT_eq:(4* A* T:ℤ)=(D:ℤ)*(qT:ℤ):=by
    exact_mod_cast (Nat.mul_div_cancel' hDT).symm
  have hnum:(A:ℤ)*((4*(k+ b* T)+2:ℕ):ℤ)+ B =
      ((A:ℤ)*((4* k+2:ℕ):ℤ)+ B)+(D:ℤ)*((b:ℤ)*(qT:ℤ)):=by
    push_cast at hT_eq ⊢
    linear_combination (b:ℤ)* hT_eq
  rw [hnum,Int.add_mul_ediv_left _ _ (by omega:(D:ℤ)≠0)]
def stateStep_pH4 (K:ℕ) (hK:0 < K) (s:State K):State K:=
  let res:=nextDigitData_pH4 K s.A s.D s.B s.m.val
  ⟨res.2.2.1,res.2.2.2.1,res.2.2.2.2,⟨(s.m.val+1)% K,Nat.mod_lt _ hK⟩⟩
lemma stateStep_eq_at_k_pH4 (K:ℕ) (hK:0 < K) (s:State K) (k:ℕ)
    (hAD:s.A* s.D= K) (hm:s.m.val= k% K) :
    let res:=nextDigitData_pH4 K s.A s.D s.B k
    stateStep_pH4 K hK s=⟨res.2.2.1,res.2.2.2.1,res.2.2.2.2,⟨(k+1)% K,Nat.mod_lt _ hK⟩⟩:=by
  dsimp only [stateStep_pH4]
  have hmod:s.m.val% K= k% K:=by rw [hm,Nat.mod_mod]
  have h2:=nextDigitData_mod_K K s.A s.D s.B s.m.val k hAD hmod
  have hm1:(s.m.val+1)% K=(k+1)% K:=by
    rw [hm,Nat.add_mod,Nat.mod_mod,← Nat.add_mod]
  simp only [h2,hm1]
lemma orbit_eventually_periodic_pH4 (K:ℕ) (hK:0 < K)
    (k₁:ℕ) (hk₁:3* K+1 ≤ k₁)
    (A₁ D₁:ℕ) (B₁:ℤ) (hA₁:0 < A₁) (hD₁:0 < D₁) (hAD₁:A₁* D₁= K)
    (hB₁_gt : -(D₁:ℤ) < B₁) (hB₁_le:B₁ ≤ 0) :
    let st:ℕ→ State K:=fun j=>(stateStep_pH4 K hK)^[j] ⟨A₁,B₁,D₁,⟨k₁% K,Nat.mod_lt _ hK⟩⟩
    (∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K) ∧
    ∃ J₀ T:ℕ,0 < T∧ K∣ T∧ ∀ j,st (J₀+ j+ T)= st (J₀+ j):=by
  intro st
  have hinv:∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K:=by
    intro j
    induction j with
    | zero=> exact ⟨hA₁,hD₁,hAD₁,hB₁_gt,hB₁_le,rfl⟩
    | succ j ih =>
      obtain ⟨hA,hD,hAD,_,_,hm⟩:=ih
      have hst_succ:st (j+1)= stateStep_pH4 K hK (st j):=
        Function.iterate_succ_apply' (stateStep_pH4 K hK) j _
      rw [hst_succ,stateStep_eq_at_k_pH4 K hK (st j) (k₁+ j) hAD hm]
      obtain ⟨_,_,_,hA',hD',hAD',hB'gt,hB'le,_,_,_⟩:=
        nextDigitData_step_pH4 K hK (st j).A (st j).D (st j).B (k₁+ j) hA hD hAD (by omega)
      exact ⟨hA',hD',hAD',hB'gt,hB'le,by rw [Nat.add_assoc]⟩
  refine ⟨hinv,?_⟩
  let enc:ℕ→ Fin (K+1) × Fin (K+1) × Fin (K+1) × Fin K:=fun j =>
    have hj:=hinv j
    have hAK:(st j).A ≤ K:=calc
      (st j).A ≤ (st j).A*(st j).D:=Nat.le_mul_of_pos_right _ hj.2.1
      _= K:=hj.2.2.1
    have hDK:(st j).D ≤ K:=calc
      (st j).D ≤ (st j).A*(st j).D:=Nat.le_mul_of_pos_left _ hj.1
      _= K:=hj.2.2.1
    have hBK:(-(st j).B).toNat ≤ K:=by omega
    (⟨(st j).A,by omega⟩,⟨(-(st j).B).toNat,by omega⟩,⟨(st j).D,by omega⟩,(st j).m)
  obtain ⟨j₁,j₂,hne,henc⟩:=Finite.exists_ne_map_eq_of_infinite enc
  wlog hlt:j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm henc.symm (by omega)
  have hst_eq:st j₁= st j₂:=by
    have h1:=congrArg Prod.fst henc
    have h2:=congrArg (fun p=> p.2.1) henc
    have h3:=congrArg (fun p=> p.2.2.1) henc
    have h4:(st j₁).m=(st j₂).m:=congrArg (fun p=> p.2.2.2) henc
    have hAeq:(st j₁).A=(st j₂).A:=congrArg Fin.val h1
    have hBeq_nat:(-(st j₁).B).toNat=(-(st j₂).B).toNat:=congrArg Fin.val h2
    have hBeq:(st j₁).B=(st j₂).B:=by
      have hb1:=(hinv j₁).2.2.2.2.1
      have hb2:=(hinv j₂).2.2.2.2.1
      omega
    have hDeq:(st j₁).D=(st j₂).D:=congrArg Fin.val h3
    cases hs1:st j₁; cases hs2:st j₂
    simp only [hs1,hs2] at hAeq hBeq hDeq h4
    subst hAeq hBeq hDeq h4
    rfl
  let T:=j₂ - j₁
  have hTpos:0 < T:=by omega
  have hKT:K∣ T:=by
    have hm1:=(hinv j₁).2.2.2.2.2
    have hm2:=(hinv j₂).2.2.2.2.2
    rw [hst_eq] at hm1
    have hmod:(k₁+ j₁)% K=(k₁+ j₂)% K:=by rw [← hm1,hm2]
    have hK_int:(K:ℤ)∣((k₁+ j₂:ℕ):ℤ) - ((k₁+ j₁:ℕ):ℤ):=by
      rw [Int.dvd_iff_emod_eq_zero,Int.sub_emod]
      have:((k₁+ j₁:ℕ):ℤ)%(K:ℤ)=((k₁+ j₂:ℕ):ℤ)%(K:ℤ):=by
        exact_mod_cast hmod
      rw [← this,sub_self,Int.zero_emod]
    have hsub:((k₁+ j₂:ℕ):ℤ) - ((k₁+ j₁:ℕ):ℤ)=(T:ℤ):=by dsimp [T]; omega
    rw [hsub] at hK_int
    exact_mod_cast hK_int
  refine ⟨j₁,T,hTpos,hKT,?_⟩
  intro j
  induction j with
  | zero =>
    simp only [Nat.add_zero,show j₁+ T= j₂ by omega]
    exact hst_eq.symm
  | succ t ih =>
    have h1:j₁+(t+1)+ T=(j₁+ t+ T)+1:=by omega
    have h2:j₁+(t+1)=(j₁+ t)+1:=by omega
    rw [h1,h2]
    change (stateStep_pH4 K hK)^[(j₁+ t+ T)+1] _=(stateStep_pH4 K hK)^[(j₁+ t)+1] _
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (stateStep_pH4 K hK) ih
lemma palindrome_block_mod (d:ℕ) :
    Mat2.ModEq (2*(2* d+1)) (lamStepProd 0 (2* d+1)) Mat2.J:=by
  let m:=2* d+1
  suffices hmid:∀ r ≤ d,Mat2.ModEq (2* m) (lamStepProd (d - r) (2* r+1)) Mat2.J by
    simpa [m] using hmid d le_rfl
  intro r hr
  induction r with
  | zero =>
    simp only [Nat.sub_zero,lamStepProd,Mat2.I_mul]
    refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
    show ((4* d+2:ℕ):ℤ) ≡ 0 [ZMOD ((2* m:ℕ):ℤ)]
    rw [Int.modEq_zero_iff_dvd]
    refine ⟨1,?_⟩
    dsimp [m]; omega
  | succ r ih =>
    have hsplit:lamStepProd (d - (r+1)) (2*(r+1)+1) =
        ((Mat2.S ((4*(d - (r+1))+2:ℕ):ℤ)).mul (lamStepProd (d - r) (2* r+1))).mul
          (Mat2.S ((4*(d+ r+1)+2:ℕ):ℤ)):=by
      have h1:lamStepProd (d - (r+1)) (1+(2* r+1)) =
          (lamStepProd (d - (r+1)) 1).mul (lamStepProd (d - (r+1)+1) (2* r+1)):=
        lamStepProd_add (d - (r+1)) 1 (2* r+1)
      have h2:lamStepProd (d - (r+1)) (2*(r+1)+1) =
          (lamStepProd (d - (r+1)) (1+(2* r+1))).mul
            (Mat2.S ((4*(d - (r+1)+(1+(2* r+1)))+2:ℕ):ℤ)):=by
        rw [show 2*(r+1)+1=(1+(2* r+1))+1 by omega,lamStepProd]
      rw [h2,h1]
      have ha1:d - (r+1)+1= d - r:=by omega
      have ha2:d - (r+1)+(1+(2* r+1))= d+ r+1:=by omega
      rw [ha1,ha2]
      simp only [lamStepProd,Nat.add_zero,Mat2.I_mul]
    rw [hsplit]
    have hS_neg:Mat2.ModEq (2* m) (Mat2.S ((4*(d+ r+1)+2:ℕ):ℤ))
        (Mat2.S (-((4*(d - (r+1))+2:ℕ):ℤ))):=by
      refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-2,?_⟩
      dsimp only [Mat2.S,m]; omega
    have hcomb:=((Mat2.ModEq.refl (2* m) (Mat2.S ((4*(d - (r+1))+2:ℕ):ℤ))).mul
      (ih (by omega))).mul hS_neg
    rw [Mat2.S_J_S_neg] at hcomb
    exact hcomb
lemma lamStepProd_shift_mod (m:ℕ) (a len:ℕ) :
    Mat2.ModEq (2* m) (lamStepProd (a+ m) len) (lamStepProd a len):=by
  induction len with
  | zero=> exact Mat2.ModEq.refl _ _
  | succ len ih =>
    simp only [lamStepProd]
    apply ih.mul
    refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-2,?_⟩
    dsimp only [Mat2.S]; omega
lemma lamStepProd_mul_odd_mod (d t:ℕ) :
    Mat2.ModEq (2*(2* d+1)) (lamStepProd 0 (t*(2* d+1))) (Mat2.J.pow t):=by
  let m:=2* d+1
  induction t with
  | zero =>
    simp only [Nat.zero_mul,lamStepProd,Mat2.pow]
    exact Mat2.ModEq.refl _ _
  | succ t ih =>
    rw [show (t+1)*(2* d+1)= t*(2* d+1)+(2* d+1) by ring,
      lamStepProd_add,Nat.zero_add,Mat2.pow]
    have hblock:Mat2.ModEq (2* m) (lamStepProd (t* m) m) (lamStepProd 0 m):=by
      clear ih
      induction t with
      | zero =>
        simp only [Nat.zero_mul]
        exact Mat2.ModEq.refl _ _
      | succ t iht =>
        rw [show (t+1)* m= t* m+ m by ring]
        exact (lamStepProd_shift_mod m (t* m) m).trans iht
    exact ih.mul (hblock.trans (palindrome_block_mod d))
lemma sq_mod_pow_two {r:ℕ} (hr:1 ≤ r) {X:Mat2}
    (hX:Mat2.ModEq (2^ r) X Mat2.I) :
    Mat2.ModEq (2^(r+1)) (X.mul X) Mat2.I:=by
  obtain ⟨ya,hya⟩:=Int.modEq_iff_dvd.mp hX.1.symm
  obtain ⟨yb,hyb⟩:=Int.modEq_iff_dvd.mp hX.2.1.symm
  obtain ⟨yc,hyc⟩:=Int.modEq_iff_dvd.mp hX.2.2.1.symm
  obtain ⟨yd,hyd⟩:=Int.modEq_iff_dvd.mp hX.2.2.2.symm
  simp only [Mat2.I] at hya hyb hyc hyd
  push_cast at hya hyb hyc hyd
  have ha:X.a=1+(2^ r:ℤ)* ya:=by linarith
  have hb:X.b=(2^ r:ℤ)* yb:=by linarith
  have hc:X.c=(2^ r:ℤ)* yc:=by linarith
  have hd:X.d=1+(2^ r:ℤ)* yd:=by linarith
  have h2r:((2^(r+1):ℕ):ℤ)∣((2^ r:ℤ)*(2^ r:ℤ)):=by
    refine ⟨(2^(r - 1):ℤ),?_⟩
    push_cast
    rw [← pow_add,← pow_add]
    congr 1; omega
  have h2r_2:((2^(r+1):ℕ):ℤ)=2*(2^ r:ℤ):=by
    push_cast; rw [pow_succ]; ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul,Mat2.I,ha,hb,hc]
    have hdiff:(1:ℤ) - ((1+2^ r* ya)*(1+2^ r* ya)+2^ r* yb*(2^ r* yc)) =
        -(2*(2^ r:ℤ))* ya - (2^ r:ℤ)*(2^ r:ℤ)*(ya* ya+ yb* yc):=by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul,Mat2.I,ha,hb,hd]
    have hdiff:(0:ℤ) - ((1+2^ r* ya)*(2^ r* yb)+2^ r* yb*(1+2^ r* yd)) =
        -(2*(2^ r:ℤ))* yb - (2^ r:ℤ)*(2^ r:ℤ)*(ya* yb+ yb* yd):=by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul,Mat2.I,ha,hc,hd]
    have hdiff:(0:ℤ) - (2^ r* yc*(1+2^ r* ya)+(1+2^ r* yd)*(2^ r* yc)) =
        -(2*(2^ r:ℤ))* yc - (2^ r:ℤ)*(2^ r:ℤ)*(yc* ya+ yd* yc):=by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
  · rw [Int.modEq_iff_dvd]; simp only [Mat2.mul,Mat2.I,hb,hc,hd]
    have hdiff:(1:ℤ) - (2^ r* yc*(2^ r* yb)+(1+2^ r* yd)*(1+2^ r* yd)) =
        -(2*(2^ r:ℤ))* yd - (2^ r:ℤ)*(2^ r:ℤ)*(yc* yb+ yd* yd):=by ring
    rw [hdiff]
    exact dvd_sub (by rw [h2r_2]; exact dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_refl _)) _)
      (dvd_mul_of_dvd_left h2r _)
lemma pow_two_pow_mod (X:Mat2) (hX:Mat2.ModEq 2 X Mat2.I) :
    ∀ h:ℕ,1 ≤ h→ Mat2.ModEq (2^ h) (X.pow (2^(h - 1))) Mat2.I:=by
  intro h hh
  obtain ⟨r,rfl⟩:∃ r,h= r+1:=⟨h - 1,by omega⟩
  induction r with
  | zero =>
    simpa [Mat2.pow,Mat2.I_mul] using hX
  | succ r ih =>
    have h1:=ih (by omega)
    have hpow:X.pow (2^(r+1))=(X.pow (2^ r)).mul (X.pow (2^ r)):=by
      rw [pow_succ,mul_two,Mat2.pow_add]
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rw [hpow]
    exact sq_mod_pow_two (by omega) h1
lemma lamStepProd_mod_two (a len:ℕ) :
    Mat2.ModEq 2 (lamStepProd a len) (Mat2.J.pow len):=by
  induction len with
  | zero=> exact Mat2.ModEq.refl _ _
  | succ len ih =>
    simp only [lamStepProd,Mat2.pow]
    apply ih.mul
    refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2*(a+ len:ℤ)+1),?_⟩
    simp [Mat2.S,Mat2.J]; omega
lemma lamStepProd_pow2_period (h:ℕ) (hh:1 ≤ h) (t:ℕ) :
    Mat2.ModEq (2^ h) (lamStepProd 0 (t*(2^(2* h - 1)))) Mat2.I:=by
  let Q:=2^ h
  let B:=lamStepProd 0 Q
  have hQ_even:Q%2=0:=by
    dsimp [Q]; obtain ⟨r,rfl⟩:∃ r,h= r+1:=⟨h - 1,by omega⟩
    rw [pow_succ]; omega
  have hB2:Mat2.ModEq 2 B Mat2.I:=by
    have h1:=lamStepProd_mod_two 0 Q
    rw [Mat2.J_pow,if_pos hQ_even] at h1
    exact h1
  have hB_pow:Mat2.ModEq Q (B.pow (2^(h - 1))) Mat2.I:=
    pow_two_pow_mod B hB2 h hh
  have hstep_Q:∀ m,Mat2.ModEq Q (lamStepProd 0 (m* Q)) (B.pow m):=by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_mul,lamStepProd,Mat2.pow]
      exact Mat2.ModEq.refl _ _
    | succ m ihm =>
      rw [show (m+1)* Q= m* Q+ Q by ring,lamStepProd_add,Nat.zero_add,Mat2.pow]
      have hsh:Mat2.ModEq Q (lamStepProd (m* Q) Q) B:=by
        have h1:Mat2.ModEq (2* Q) (lamStepProd (m* Q) Q) (lamStepProd 0 Q):=by
          clear ihm
          induction m with
          | zero =>
            simp only [Nat.zero_mul]
            exact Mat2.ModEq.refl _ _
          | succ m ihm' =>
            rw [show (m+1)* Q= m* Q+ Q by ring]
            exact (lamStepProd_shift_mod Q (m* Q) Q).trans ihm'
        exact h1.of_dvd (dvd_mul_left Q 2)
      exact ihm.mul hsh
  have hexp:t*2^(2* h - 1)=(t*2^(h - 1))* Q:=by
    dsimp [Q]
    rw [mul_assoc,← pow_add]
    congr 2; omega
  rw [hexp]
  have h1:=hstep_Q (t*2^(h - 1))
  have h2:Mat2.ModEq Q (B.pow (t*2^(h - 1))) Mat2.I:=by
    have h2':=hB_pow.pow t
    rw [Mat2.I_pow,← Mat2.pow_mul,mul_comm (2^(h - 1)) t] at h2'
    exact h2'
  exact h1.trans h2
lemma exists_col_congr_step (u v:ℕ) (hu:0 < u) (hv:0 < v)
    (hcop:u.Coprime v) (kmin:ℕ) :
    let M₀:Mat2:=⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩
    let K:=2* u* v
    ∃ k,kmin ≤ k ∧
      (lamMat_pH4 M₀ (k+1)).a ≡ (lamMat_pH4 M₀ (k+1)).b [ZMOD (K:ℤ)] ∧
      (lamMat_pH4 M₀ (k+1)).c ≡ (lamMat_pH4 M₀ (k+1)).d [ZMOD (K:ℤ)]:=by
  intro M₀ K
  let hu2:=padicValNat 2 (2* u)
  let hv2:=padicValNat 2 (2* v)
  let uOdd:=(2* u) / 2^ hu2
  let vOdd:=(2* v) / 2^ hv2
  have h2u_pos:0 < 2* u:=by omega
  have h2v_pos:0 < 2* v:=by omega
  have h2u_eq:2^ hu2* uOdd=2* u:=Nat.mul_div_cancel' pow_padicValNat_dvd
  have h2v_eq:2^ hv2* vOdd=2* v:=Nat.mul_div_cancel' pow_padicValNat_dvd
  have hu2_ge1:1 ≤ hu2:=by
    have:2∣2* u:=dvd_mul_right 2 u
    have h:=padicValNat_dvd_iff_le h2u_pos.ne' (p:=2) (n:=1)
    simpa using h.mp this
  have hv2_ge1:1 ≤ hv2:=by
    have:2∣2* v:=dvd_mul_right 2 v
    have h:=padicValNat_dvd_iff_le h2v_pos.ne' (p:=2) (n:=1)
    simpa using h.mp this
  have huOdd_odd:uOdd%2=1:=by
    have hnd:¬ 2∣ uOdd:=by
      have hfree:=Nat.not_dvd_ordCompl (by decide:Nat.Prime 2) h2u_pos.ne'
      change ¬ 2∣(2* u) / 2^(2* u).factorization 2 at hfree
      rwa [Nat.factorization_def _ (by decide:Nat.Prime 2)] at hfree
    omega
  have hvOdd_odd:vOdd%2=1:=by
    have hnd:¬ 2∣ vOdd:=by
      have hfree:=Nat.not_dvd_ordCompl (by decide:Nat.Prime 2) h2v_pos.ne'
      change ¬ 2∣(2* v) / 2^(2* v).factorization 2 at hfree
      rwa [Nat.factorization_def _ (by decide:Nat.Prime 2)] at hfree
    omega
  have huOdd_pos:0 < uOdd:=Nat.pos_of_ne_zero (fun h=> by rw [h] at huOdd_odd; simp at huOdd_odd)
  have hvOdd_pos:0 < vOdd:=Nat.pos_of_ne_zero (fun h=> by rw [h] at hvOdd_odd; simp at hvOdd_odd)
  have huv_odd_cop:uOdd.Coprime vOdd:=by
    have hu_dvd:uOdd∣ u:=by
      have h1:uOdd∣2* u:=⟨2^ hu2,by rw [mul_comm uOdd]; exact h2u_eq.symm⟩
      exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).dvd_of_dvd_mul_left h1
    have hv_dvd:vOdd∣ v:=by
      have h1:vOdd∣2* v:=⟨2^ hv2,by rw [mul_comm vOdd]; exact h2v_eq.symm⟩
      exact (Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).dvd_of_dvd_mul_left h1
    exact hcop.coprime_dvd_left hu_dvd |>.coprime_dvd_right hv_dvd
  have hmax_one:hu2=1∨ hv2=1:=by
    by_contra h
    push Not at h
    have h2u4:4∣2* u:=by
      have hle:2 ≤ hu2:=by omega
      exact dvd_trans (pow_dvd_pow 2 hle) pow_padicValNat_dvd
    have h2v4:4∣2* v:=by
      have hle:2 ≤ hv2:=by omega
      exact dvd_trans (pow_dvd_pow 2 hle) pow_padicValNat_dvd
    have hdu:2∣ u:=by omega
    have hdv:2∣ v:=by omega
    have h2g:2∣ Nat.gcd u v:=Nat.dvd_gcd hdu hdv
    rw [hcop.gcd_eq_one] at h2g; omega
  let h:=max hu2 hv2
  have hh_ge1:1 ≤ h:=le_trans hu2_ge1 (le_max_left _ _)
  let P2:=2^(2* h - 1)
  have hP2_pos:0 < P2:=by positivity
  have hcop_P2_u:P2.Coprime uOdd:=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have hcop_P2_v:P2.Coprime vOdd:=
    Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  have hcop_uv_P2:(uOdd* vOdd).Coprime P2:=(hcop_P2_u.symm).mul_left hcop_P2_v.symm
  let r1:=(Nat.chineseRemainder huv_odd_cop 0 (vOdd - 1)).val
  have hr1_u:r1 ≡ 0 [MOD uOdd]:=(Nat.chineseRemainder huv_odd_cop 0 (vOdd - 1)).property.1
  have hr1_v:r1 ≡ vOdd - 1 [MOD vOdd]:=(Nat.chineseRemainder huv_odd_cop 0 (vOdd - 1)).property.2
  let targ2:=if 2 ≤ hv2 then P2 - 1 else 0
  let r2:=(Nat.chineseRemainder hcop_uv_P2 r1 targ2).val
  have hr2_uv:r2 ≡ r1 [MOD (uOdd* vOdd)]:=(Nat.chineseRemainder hcop_uv_P2 r1 targ2).property.1
  have hr2_P2:r2 ≡ targ2 [MOD P2]:=(Nat.chineseRemainder hcop_uv_P2 r1 targ2).property.2
  let M_all:=uOdd* vOdd* P2
  have hM_all_pos:0 < M_all:=Nat.mul_pos (Nat.mul_pos huOdd_pos hvOdd_pos) hP2_pos
  let k:=r2+(kmin+1)* M_all
  have hk_ge:kmin ≤ k:=by
    have:kmin+1 ≤ (kmin+1)* M_all:=Nat.le_mul_of_pos_right _ hM_all_pos
    dsimp [k]; omega
  have hu_dvd_k:uOdd∣ k:=by
    have h1:k ≡ r2 [MOD uOdd]:=by
      dsimp [k,M_all]
      rw [show (kmin+1)*(uOdd* vOdd* P2)= uOdd*((kmin+1)* vOdd* P2) by ring]
      have h0:=(Nat.ModEq.refl r2).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right uOdd ((kmin+1)* vOdd* P2)))
      rwa [Nat.add_zero] at h0
    have h2:r2 ≡ r1 [MOD uOdd]:=hr2_uv.of_dvd (dvd_mul_right uOdd vOdd)
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans (h2.trans hr1_u))
  have hv_dvd_k1:vOdd∣ k+1:=by
    have h1:k ≡ r2 [MOD vOdd]:=by
      dsimp [k,M_all]
      rw [show (kmin+1)*(uOdd* vOdd* P2)= vOdd*((kmin+1)* uOdd* P2) by ring]
      have h0:=(Nat.ModEq.refl r2).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right vOdd ((kmin+1)* uOdd* P2)))
      rwa [Nat.add_zero] at h0
    have h2:r2 ≡ r1 [MOD vOdd]:=hr2_uv.of_dvd (dvd_mul_left vOdd uOdd)
    have h3:k+1 ≡ vOdd [MOD vOdd]:=by
      have:=(h1.trans (h2.trans hr1_v)).add_right 1
      rwa [Nat.sub_add_cancel hvOdd_pos] at this
    exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hP2_k:k ≡ targ2 [MOD P2]:=by
    have h1:k ≡ r2 [MOD P2]:=by
      dsimp [k,M_all]
      rw [show (kmin+1)*(uOdd* vOdd* P2)= P2*((kmin+1)* uOdd* vOdd) by ring]
      have h0:=(Nat.ModEq.refl r2).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right P2 ((kmin+1)* uOdd* vOdd)))
      rwa [Nat.add_zero] at h0
    exact h1.trans hr2_P2
  set P:=lamStepProd 0 (k+1)
  have hM_eq:lamMat_pH4 M₀ (k+1)= M₀.mul P:=lamMat_eq_mul_stepProd M₀ (k+1)
  have hP_mod2:Mat2.ModEq 2 P (Mat2.J.pow (k+1)):=lamStepProd_mod_two 0 (k+1)
  have hrow1_mod2:P.a+ P.c ≡ P.b+ P.d [ZMOD 2]:=by
    rw [Mat2.J_pow] at hP_mod2
    split_ifs at hP_mod2
    · exact (hP_mod2.1.add hP_mod2.2.2.1).trans
        (by simp [Mat2.I]; exact (hP_mod2.2.1.add hP_mod2.2.2.2).symm)
    · exact (hP_mod2.1.add hP_mod2.2.2.1).trans
        (by simp [Mat2.J]; exact (hP_mod2.2.1.add hP_mod2.2.2.2).symm)
  have hrow2_mod2:P.a - P.c ≡ P.b - P.d [ZMOD 2]:=by
    rw [Mat2.J_pow] at hP_mod2
    split_ifs at hP_mod2
    · have h1:=hP_mod2.1.sub hP_mod2.2.2.1
      have h2:=hP_mod2.2.1.sub hP_mod2.2.2.2
      simp only [Mat2.I] at h1 h2
      exact h1.trans ((show (1:ℤ) - 0 ≡ 0 - 1 [ZMOD 2] by decide).trans h2.symm)
    · have h1:=hP_mod2.1.sub hP_mod2.2.2.1
      have h2:=hP_mod2.2.1.sub hP_mod2.2.2.2
      simp only [Mat2.J] at h1 h2
      exact h1.trans ((show (0:ℤ) - 1 ≡ 1 - 0 [ZMOD 2] by decide).trans h2.symm)
  have hrow1_vOdd:P.a+ P.c ≡ P.b+ P.d [ZMOD (vOdd:ℤ)]:=by
    obtain ⟨tv,htv⟩:=hv_dvd_k1
    obtain ⟨dv,hdv⟩:∃ dv,vOdd=2* dv+1:=⟨vOdd / 2,by omega⟩
    have hP_v:Mat2.ModEq vOdd P (Mat2.J.pow tv):=by
      have h1:Mat2.ModEq (2* vOdd) P (Mat2.J.pow tv):=by
        dsimp only [P]; rw [htv,mul_comm vOdd tv,hdv]
        exact lamStepProd_mul_odd_mod dv tv
      exact h1.of_dvd (dvd_mul_left vOdd 2)
    rw [Mat2.J_pow] at hP_v
    split_ifs at hP_v
    · exact (hP_v.1.add hP_v.2.2.1).trans
        (by simp [Mat2.I]; exact (hP_v.2.1.add hP_v.2.2.2).symm)
    · exact (hP_v.1.add hP_v.2.2.1).trans
        (by simp [Mat2.J]; exact (hP_v.2.1.add hP_v.2.2.2).symm)
  have hrow2_uOdd:P.a - P.c ≡ P.b - P.d [ZMOD (uOdd:ℤ)]:=by
    obtain ⟨tu,htu⟩:=hu_dvd_k
    obtain ⟨du,hdu⟩:∃ du,uOdd=2* du+1:=⟨uOdd / 2,by omega⟩
    have hP0:Mat2.ModEq uOdd (lamStepProd 0 k) (Mat2.J.pow tu):=by
      have h1:Mat2.ModEq (2* uOdd) (lamStepProd 0 k) (Mat2.J.pow tu):=by
        rw [htu,mul_comm uOdd tu,hdu]
        exact lamStepProd_mul_odd_mod du tu
      exact h1.of_dvd (dvd_mul_left uOdd 2)
    have hSk:Mat2.ModEq uOdd (Mat2.S ((4* k+2:ℕ):ℤ)) (Mat2.S 2):=by
      refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨-(4*(tu:ℤ)),?_⟩
      have:(k:ℤ)=(uOdd:ℤ)*(tu:ℤ):=by exact_mod_cast htu
      dsimp only [Mat2.S]; push_cast; linarith
    have hP_u:Mat2.ModEq uOdd P ((Mat2.J.pow tu).mul (Mat2.S 2)):=by
      dsimp only [P]; rw [lamStepProd,Nat.zero_add]; exact hP0.mul hSk
    rw [Mat2.J_pow] at hP_u
    split_ifs at hP_u
    · have h1:=hP_u.1.sub hP_u.2.2.1
      have h2:=hP_u.2.1.sub hP_u.2.2.2
      simp only [Mat2.I,Mat2.S,Mat2.mul] at h1 h2
      exact h1.trans ((by norm_num:(1:ℤ)*2+0*1 - (0*2+1*1)=1*1+0*0 - (0*1+1*0)) ▸ h2.symm)
    · have h1:=hP_u.1.sub hP_u.2.2.1
      have h2:=hP_u.2.1.sub hP_u.2.2.2
      simp only [Mat2.J,Mat2.S,Mat2.mul] at h1 h2
      exact h1.trans ((by norm_num:(0:ℤ)*2+1*1 - (1*2+0*1)=0*1+1*0 - (1*1+0*0)) ▸ h2.symm)
  have hrow1_2v:P.a+ P.c ≡ P.b+ P.d [ZMOD ((2^ hv2:ℕ):ℤ)]:=by
    by_cases hv_big:2 ≤ hv2
    · have hh_eq:h= hv2:=by
        rcases hmax_one with h1 | h1 <;> dsimp [h] <;> omega
      have hP2_dvd_k1:P2∣ k+1:=by
        have htarg:targ2= P2 - 1:=if_pos hv_big
        rw [htarg] at hP2_k
        have h3:=hP2_k.add_right 1
        rw [Nat.sub_add_cancel hP2_pos] at h3
        exact Nat.modEq_zero_iff_dvd.mp (h3.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
      obtain ⟨t2,ht2⟩:=hP2_dvd_k1
      have hP_I:Mat2.ModEq (2^ hv2) P Mat2.I:=by
        dsimp only [P]; rw [ht2,mul_comm P2 t2,← hh_eq]
        exact lamStepProd_pow2_period h hh_ge1 t2
      exact (hP_I.1.add hP_I.2.2.1).trans
        (by simp [Mat2.I]; exact (hP_I.2.1.add hP_I.2.2.2).symm)
    · have hv1:hv2=1:=by omega
      simpa [hv1] using hrow1_mod2
  have hrow2_2u:P.a - P.c ≡ P.b - P.d [ZMOD ((2^ hu2:ℕ):ℤ)]:=by
    by_cases hu_big:2 ≤ hu2
    · have hv_not:¬ 2 ≤ hv2:=by rcases hmax_one with h1 | h1 <;> omega
      have hh_eq:h= hu2:=by dsimp [h]; omega
      have hP2_dvd_k:P2∣ k:=by
        have htarg:targ2=0:=if_neg hv_not
        rw [htarg] at hP2_k
        exact Nat.modEq_zero_iff_dvd.mp hP2_k
      have ⟨t2,ht2⟩:=hP2_dvd_k
      have hP0_I:Mat2.ModEq (2^ hu2) (lamStepProd 0 k) Mat2.I:=by
        rw [ht2,mul_comm P2 t2,← hh_eq]
        exact lamStepProd_pow2_period h hh_ge1 t2
      have h2h_dvd_P2:2^ hu2∣ P2:=by
        dsimp [P2]; rw [hh_eq]; exact pow_dvd_pow 2 (by omega)
      have hSk:Mat2.ModEq (2^ hu2) (Mat2.S ((4* k+2:ℕ):ℤ)) (Mat2.S 2):=by
        refine ⟨?_,Int.ModEq.refl _,Int.ModEq.refl _,Int.ModEq.refl _⟩
        rw [Int.modEq_iff_dvd]
        have h1:(2^ hu2:ℕ)∣ k:=dvd_trans h2h_dvd_P2 hP2_dvd_k
        obtain ⟨q2,hq2⟩:=h1
        refine ⟨-(4*(q2:ℤ)),?_⟩
        have:(k:ℤ)=((2^ hu2:ℕ):ℤ)*(q2:ℤ):=by exact_mod_cast hq2
        dsimp only [Mat2.S]; push_cast; linarith
      have hP_S2:Mat2.ModEq (2^ hu2) P (Mat2.I.mul (Mat2.S 2)):=by
        dsimp only [P]; rw [lamStepProd,Nat.zero_add]; exact hP0_I.mul hSk
      have h1:=hP_S2.1.sub hP_S2.2.2.1
      have h2:=hP_S2.2.1.sub hP_S2.2.2.2
      simp only [Mat2.I,Mat2.S,Mat2.mul] at h1 h2
      exact h1.trans ((by norm_num:(1:ℤ)*2+0*1 - (0*2+1*1)=1*1+0*0 - (0*1+1*0)) ▸ h2.symm)
    · have hu1:hu2=1:=by omega
      simpa [hu1] using hrow2_mod2
  have hrow1_2v_full:P.a+ P.c ≡ P.b+ P.d [ZMOD ((2* v:ℕ):ℤ)]:=by
    rw [← h2v_eq,Nat.cast_mul]
    have hcop_v:IsCoprime ((2^ hv2:ℕ):ℤ) (vOdd:ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
      simpa using (Nat.Coprime.pow_left hv2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).gcd_eq_one
    rw [Int.modEq_iff_dvd] at hrow1_2v hrow1_vOdd ⊢
    exact hcop_v.mul_dvd hrow1_2v hrow1_vOdd
  have hrow2_2u_full:P.a - P.c ≡ P.b - P.d [ZMOD ((2* u:ℕ):ℤ)]:=by
    rw [← h2u_eq,Nat.cast_mul]
    have hcop_u:IsCoprime ((2^ hu2:ℕ):ℤ) (uOdd:ℤ):=by
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_def]
      simpa using (Nat.Coprime.pow_left hu2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))).gcd_eq_one
    rw [Int.modEq_iff_dvd] at hrow2_2u hrow2_uOdd ⊢
    exact hcop_u.mul_dvd hrow2_2u hrow2_uOdd
  refine ⟨k,hk_ge,?_,?_⟩
  · rw [hM_eq]
    simp only [M₀,Mat2.mul]
    rw [Int.modEq_iff_dvd] at hrow1_2v_full ⊢
    obtain ⟨w,hw⟩:=hrow1_2v_full
    refine ⟨w,?_⟩
    dsimp [K]; push_cast at hw ⊢
    linear_combination (u:ℤ)* hw
  · rw [hM_eq]
    simp only [M₀,Mat2.mul]
    rw [Int.modEq_iff_dvd] at hrow2_2u_full ⊢
    obtain ⟨w,hw⟩:=hrow2_2u_full
    refine ⟨w,?_⟩
    dsimp [K]; push_cast at hw ⊢
    linear_combination (v:ℤ)* hw
lemma hermite_unique_mod {K A₁ D₁ A₂ D₂:ℕ} {B₁ B₂:ℤ} {W:Mat2}
    (_hK:0 < K) (hA₁:0 < A₁) (_hD₁:0 < D₁) (hAD₁:A₁* D₁= K)
    (hB₁_gt : -(D₁:ℤ) < B₁) (hB₁_le:B₁ ≤ 0)
    (hA₂:0 < A₂) (hD₂:0 < D₂) (hAD₂:A₂* D₂= K)
    (hB₂_gt : -(D₂:ℤ) < B₂) (hB₂_le:B₂ ≤ 0)
    (hWdet:W.det.natAbs=1)
    (hmod:Mat2.ModEq K ⟨(A₂:ℤ),B₂,0,(D₂:ℤ)⟩ (W.mul ⟨(A₁:ℤ),B₁,0,(D₁:ℤ)⟩)) :
    A₁= A₂∧ D₁= D₂∧ B₁= B₂:=by
  have hA1_dvd_K:(A₁:ℤ)∣(K:ℤ):=⟨(D₁:ℤ),by exact_mod_cast hAD₁.symm⟩
  have hA2_dvd_K:(A₂:ℤ)∣(K:ℤ):=⟨(D₂:ℤ),by exact_mod_cast hAD₂.symm⟩
  have hA1_dvd_A2:A₁∣ A₂:=by
    have h1:=Int.modEq_iff_dvd.mp hmod.1
    simp only [Mat2.mul,mul_zero,add_zero] at h1
    have h2:(A₁:ℤ)∣ W.a*(A₁:ℤ) - (A₂:ℤ):=dvd_trans hA1_dvd_K h1
    have h3:(A₁:ℤ)∣(A₂:ℤ):=by
      have:=dvd_sub (dvd_mul_left (A₁:ℤ) W.a) h2
      simpa using this
    exact_mod_cast h3
  have hA2_dvd_A1:A₂∣ A₁:=by
    have hinv:=(Mat2.ModEq.refl K W.adj).mul hmod
    rw [← Mat2.mul_assoc,Mat2.adj_mul,Mat2.smul_mul,Mat2.I_mul] at hinv
    have h1:=Int.modEq_iff_dvd.mp hinv.1
    simp only [Mat2.mul,Mat2.smul,mul_zero,add_zero] at h1
    have h2:(A₂:ℤ)∣ W.det*(A₁:ℤ) - W.adj.a*(A₂:ℤ):=dvd_trans hA2_dvd_K h1
    have h3:(A₂:ℤ)∣ W.det*(A₁:ℤ):=by
      have:=dvd_add h2 (dvd_mul_left (A₂:ℤ) W.adj.a)
      simpa using this
    have hdet_unit:W.det=1∨ W.det= -1:=by omega
    have h4:(A₂:ℤ)∣(A₁:ℤ):=by
      rcases hdet_unit with h | h
      · simpa [h] using h3
      · rw [h,neg_one_mul] at h3; exact dvd_neg.mp h3
    exact_mod_cast h4
  have hAeq:A₁= A₂:=Nat.dvd_antisymm hA1_dvd_A2 hA2_dvd_A1
  subst hAeq
  have hDeq:D₁= D₂:=Nat.eq_of_mul_eq_mul_left hA₁ (hAD₁.trans hAD₂.symm)
  subst hDeq
  have hWa1:W.a ≡ 1 [ZMOD (D₁:ℤ)]:=by
    have h1:=Int.modEq_iff_dvd.mp hmod.1
    simp only [Mat2.mul,mul_zero,add_zero] at h1
    obtain ⟨t,ht⟩:=h1
    rw [Int.modEq_iff_dvd]
    refine ⟨-t,?_⟩
    have hK':(K:ℤ)=(A₁:ℤ)*(D₁:ℤ):=by exact_mod_cast hAD₁.symm
    rw [hK'] at ht
    exact mul_left_cancel₀ (by omega:(A₁:ℤ)≠0) (by linarith)
  have hD1_dvd_K:(D₁:ℤ)∣(K:ℤ):=⟨(A₁:ℤ),by exact_mod_cast (mul_comm A₁ D₁ ▸ hAD₁.symm)⟩
  have hBmod:B₂ ≡ B₁ [ZMOD (D₁:ℤ)]:=by
    have h1:B₂ ≡ W.a* B₁+ W.b*(D₁:ℤ) [ZMOD (D₁:ℤ)]:=hmod.2.1.of_dvd hD1_dvd_K
    have h2:W.a* B₁+ W.b*(D₁:ℤ) ≡ 1* B₁+0 [ZMOD (D₁:ℤ)]:=
      (hWa1.mul (Int.ModEq.refl B₁)).add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (D₁:ℤ) W.b))
    simpa using h1.trans h2
  have hBeq:B₁= B₂:=by
    obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hBmod
    have ht0:t=0:=by nlinarith
    rw [ht0,mul_zero] at ht
    linarith
  exact ⟨rfl,rfl,hBeq⟩
lemma mod4_alternating_row (u v:ℕ) (hodd:Odd (u+ v)) (k:ℕ) :
    let M₀:Mat2:=⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩
    let M:=lamMat_pH4 M₀ k
    let flip:ℕ:=if u%2=1 then 0 else 1
    let sign:ℤ:=if (k+ flip)%2=0 then 1 else -1
    (M.a ≡ sign* M.b [ZMOD 4]∧ M.c ≡ sign* M.d [ZMOD 4]) ∧
    (M.a%2=1∨ M.c%2=1):=by
  intro M₀ M flip sign
  suffices hall:∀ j:ℕ,
      let Mj:=lamMat_pH4 M₀ j
      let sgn:ℤ:=if (j+ flip)%2=0 then 1 else -1
      (Mj.a ≡ sgn* Mj.b [ZMOD 4]∧ Mj.c ≡ sgn* Mj.d [ZMOD 4]) ∧
      (Mj.a%2=1∨ Mj.c%2=1) by
    exact hall k
  intro j
  induction j with
  | zero =>
    dsimp only [lamMat_pH4,M₀,flip]
    rcases Nat.even_or_odd u with ⟨u',hu'⟩ | ⟨u',hu'⟩
    · have hv_odd:v%2=1:=by rcases hodd with ⟨m,hm⟩; omega
      have hu_even:u%2=0:=by omega
      simp only [show ¬ u%2=1 by omega,↓reduceIte,Nat.zero_add,
        show (1:ℕ)%2≠0 by decide,neg_one_mul,neg_neg]
      refine ⟨⟨?_,Int.ModEq.refl _⟩,Or.inr (by omega)⟩
      rw [Int.modEq_iff_dvd]; refine ⟨-(u':ℤ),?_⟩; omega
    · have hv_even:v%2=0:=by rcases hodd with ⟨m,hm⟩; omega
      have hu_odd:u%2=1:=by omega
      obtain ⟨v',hv'⟩:∃ v',v=2* v':=⟨v / 2,by omega⟩
      simp only [hu_odd,↓reduceIte,Nat.add_zero,Nat.zero_mod,one_mul]
      refine ⟨⟨Int.ModEq.refl _,?_⟩,Or.inl (by omega)⟩
      rw [Int.modEq_iff_dvd]; refine ⟨-(v':ℤ),?_⟩; omega
  | succ j ih =>
    obtain ⟨⟨ha,hc⟩,hodd_ac⟩:=ih
    set Mj:=lamMat_pH4 M₀ j
    have hstep_a:(lamMat_pH4 M₀ (j+1)).a=((4* j+2:ℕ):ℤ)* Mj.a+ Mj.b:=by
      simp [lamMat_pH4,Mat2.mul,Mat2.S,mul_comm,Mj]
    have hstep_b:(lamMat_pH4 M₀ (j+1)).b= Mj.a:=by simp [lamMat_pH4,Mat2.mul,Mat2.S,Mj]
    have hstep_c:(lamMat_pH4 M₀ (j+1)).c=((4* j+2:ℕ):ℤ)* Mj.c+ Mj.d:=by
      simp [lamMat_pH4,Mat2.mul,Mat2.S,mul_comm,Mj]
    have hstep_d:(lamMat_pH4 M₀ (j+1)).d= Mj.c:=by simp [lamMat_pH4,Mat2.mul,Mat2.S,Mj]
    have hpar_flip:((j+1+ flip)%2=0)↔((j+ flip)%2≠0):=by omega
    have hodd_step:(lamMat_pH4 M₀ (j+1)).a%2=1∨(lamMat_pH4 M₀ (j+1)).c%2=1:=by
      rw [hstep_a,hstep_c]
      rcases hodd_ac with h1 | h1
      · left
        have hb1:Mj.b%2=1:=by
          have:=ha.of_dvd (by decide:(2:ℤ)∣4)
          split_ifs at this <;> simp only [Int.ModEq] at this <;> omega
        have hev:((4* j+2:ℕ):ℤ)* Mj.a=2*((2*(j:ℤ)+1)* Mj.a):=by
          push_cast; ring
        rw [hev]; omega
      · right
        have hd1:Mj.d%2=1:=by
          have:=hc.of_dvd (by decide:(2:ℤ)∣4)
          split_ifs at this <;> simp only [Int.ModEq] at this <;> omega
        have hev:((4* j+2:ℕ):ℤ)* Mj.c=2*((2*(j:ℤ)+1)* Mj.c):=by
          push_cast; ring
        rw [hev]; omega
    refine ⟨⟨?_,?_⟩,hodd_step⟩
    · rw [hstep_a,hstep_b]
      by_cases hp:(j+ flip)%2=0
      · simp only [hp,↓reduceIte,one_mul] at ha
        simp only [show ¬ (j+1+ flip)%2=0 by omega,↓reduceIte,neg_one_mul]
        obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp ha
        rw [Int.modEq_iff_dvd]
        refine ⟨-t - (j:ℤ)* Mj.a - Mj.a,?_⟩; push_cast; linarith
      · simp only [hp,↓reduceIte,neg_one_mul] at ha
        simp only [show (j+1+ flip)%2=0 by omega,↓reduceIte,one_mul]
        obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp ha
        rw [Int.modEq_iff_dvd]
        refine ⟨t - (j:ℤ)* Mj.a,?_⟩; push_cast; linarith
    · rw [hstep_c,hstep_d]
      by_cases hp:(j+ flip)%2=0
      · simp only [hp,↓reduceIte,one_mul] at hc
        simp only [show ¬ (j+1+ flip)%2=0 by omega,↓reduceIte,neg_one_mul]
        obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hc
        rw [Int.modEq_iff_dvd]
        refine ⟨-t - (j:ℤ)* Mj.c - Mj.c,?_⟩; push_cast; linarith
      · simp only [hp,↓reduceIte,neg_one_mul] at hc
        simp only [show (j+1+ flip)%2=0 by omega,↓reduceIte,one_mul]
        obtain ⟨t,ht⟩:=Int.modEq_iff_dvd.mp hc
        rw [Int.modEq_iff_dvd]
        refine ⟨t - (j:ℤ)* Mj.c,?_⟩; push_cast; linarith
lemma state_mod4_invariant
    {u v K k₁:ℕ} {st:ℕ→ State K}
    (huv_odd:Odd (u+ v))
    (hmat_factor:∀ j,∃ U:Mat2,U.det.natAbs=1 ∧
      lamMat_pH4 ⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩ (k₁+ j) =
        U.mul ⟨((st j).A:ℤ),(st j).B,0,((st j).D:ℤ)⟩)
    (j:ℕ) :
    let flip:ℕ:=if u%2=1 then 0 else 1
    (st j).A%2=1∧4∣(st j).D ∧
    ((st j).B ≡ (if (k₁+ j+ flip)%2=0 then ((st j).A:ℤ) else -((st j).A:ℤ)) [ZMOD 4]):=by
  intro flip
  let M₀:Mat2:=⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩
  obtain ⟨U,hUdet,hUeq⟩:=hmat_factor j
  obtain ⟨⟨hMa,hMc⟩,hModd⟩:=mod4_alternating_row u v huv_odd (k₁+ j)
  set sgn:ℤ:=if (k₁+ j+ flip)%2=0 then 1 else -1
  have hU_unit:U.det=1∨ U.det= -1:=by omega
  let Uinv:=U.adj.smul U.det
  have hUinv_mul:Uinv.mul U= Mat2.I:=by
    dsimp [Uinv]; rw [Mat2.smul_mul,Mat2.adj_mul,Mat2.smul_smul]
    have hsq:U.det* U.det=1:=by rcases hU_unit with h | h <;> simp [h]
    rw [hsq,Mat2.one_smul]
  have hT_eq:(Mat2.mk ((st j).A:ℤ) (st j).B 0 ((st j).D:ℤ)) =
      Uinv.mul (lamMat_pH4 M₀ (k₁+ j)):=by
    rw [hUeq,← Mat2.mul_assoc,hUinv_mul,Mat2.I_mul]
  have hAB:((st j).A:ℤ) ≡ sgn*(st j).B [ZMOD 4]:=by
    have ha_eq:((st j).A:ℤ)= Uinv.a*(lamMat_pH4 M₀ (k₁+ j)).a+ Uinv.b*(lamMat_pH4 M₀ (k₁+ j)).c:=by
      simpa [Mat2.mul] using congrArg Mat2.a hT_eq
    have hb_eq:(st j).B= Uinv.a*(lamMat_pH4 M₀ (k₁+ j)).b+ Uinv.b*(lamMat_pH4 M₀ (k₁+ j)).d:=by
      simpa [Mat2.mul] using congrArg Mat2.b hT_eq
    rw [ha_eq,hb_eq]
    have h1:=((Int.ModEq.refl Uinv.a).mul hMa).add ((Int.ModEq.refl Uinv.b).mul hMc)
    have h2:Uinv.a*(sgn*(lamMat_pH4 M₀ (k₁+ j)).b)+ Uinv.b*(sgn*(lamMat_pH4 M₀ (k₁+ j)).d) =
        sgn*(Uinv.a*(lamMat_pH4 M₀ (k₁+ j)).b+ Uinv.b*(lamMat_pH4 M₀ (k₁+ j)).d):=by ring
    rwa [h2] at h1
  have h0D:(0:ℤ) ≡ sgn*((st j).D:ℤ) [ZMOD 4]:=by
    have hc_eq:(0:ℤ)= Uinv.c*(lamMat_pH4 M₀ (k₁+ j)).a+ Uinv.d*(lamMat_pH4 M₀ (k₁+ j)).c:=by
      simpa [Mat2.mul] using congrArg Mat2.c hT_eq
    have hd_eq:((st j).D:ℤ)= Uinv.c*(lamMat_pH4 M₀ (k₁+ j)).b+ Uinv.d*(lamMat_pH4 M₀ (k₁+ j)).d:=by
      simpa [Mat2.mul] using congrArg Mat2.d hT_eq
    rw [hc_eq,hd_eq]
    have h1:=((Int.ModEq.refl Uinv.c).mul hMa).add ((Int.ModEq.refl Uinv.d).mul hMc)
    have h2:Uinv.c*(sgn*(lamMat_pH4 M₀ (k₁+ j)).b)+ Uinv.d*(sgn*(lamMat_pH4 M₀ (k₁+ j)).d) =
        sgn*(Uinv.c*(lamMat_pH4 M₀ (k₁+ j)).b+ Uinv.d*(lamMat_pH4 M₀ (k₁+ j)).d):=by ring
    rwa [h2] at h1
  have hA_odd:(st j).A%2=1:=by
    have h1:(lamMat_pH4 M₀ (k₁+ j)).a= U.a*((st j).A:ℤ):=by
      rw [hUeq]; simp [Mat2.mul]
    have h2:(lamMat_pH4 M₀ (k₁+ j)).c= U.c*((st j).A:ℤ):=by
      rw [hUeq]; simp [Mat2.mul]
    by_contra hA_ne
    have hA_ev:((st j).A:ℤ)%2=0:=by omega
    rcases hModd with ha1 | hc1
    · rw [h1,Int.mul_emod,hA_ev,mul_zero,Int.zero_emod] at ha1; omega
    · rw [h2,Int.mul_emod,hA_ev,mul_zero,Int.zero_emod] at hc1; omega
  have h4D:4∣(st j).D:=by
    have h1:=Int.modEq_zero_iff_dvd.mp h0D.symm
    have hsgn_u:sgn=1∨ sgn= -1:=by dsimp [sgn]; split_ifs <;> simp
    have h2:(4:ℤ)∣((st j).D:ℤ):=by
      rcases hsgn_u with h | h
      · simpa [h] using h1
      · rw [h,neg_one_mul] at h1; exact dvd_neg.mp h1
    exact_mod_cast h2
  have hBA:(st j).B ≡ (if (k₁+ j+ flip)%2=0 then ((st j).A:ℤ) else -((st j).A:ℤ)) [ZMOD 4]:=by
    have hsgn_sq:sgn* sgn=1:=by dsimp [sgn]; split_ifs <;> norm_num
    have h1:=(Int.ModEq.refl sgn).mul hAB.symm
    rw [← mul_assoc,hsgn_sq,one_mul] at h1
    dsimp only [sgn] at h1
    split_ifs at h1 ⊢
    · simpa using h1
    · simpa using h1
  exact ⟨hA_odd,h4D,hBA⟩
lemma qAt_asymp_bound {K k₁:ℕ} {st:ℕ→ State K}
    (hinv:∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K)
    (r:ℕ) :
    let qAt_r:=(nextDigitData_pH4 K (st r).A (st r).D (st r).B (k₁+ r)).1
    |((K:ℤ)* qAt_r) - 4*((st r).A:ℤ)^2*((k₁+ r:ℕ):ℤ)| ≤ 3*(K:ℤ)^2:=by
  intro qAt_r
  have hr:=hinv r
  set Ar:=(st r).A
  set Dr:=(st r).D
  set Br:=(st r).B
  have hAD:(Ar:ℤ)*(Dr:ℤ)=(K:ℤ):=by exact_mod_cast hr.2.2.1
  have hArK:(Ar:ℤ) ≤ (K:ℤ):=by
    have:Ar ≤ K:=calc Ar ≤ Ar* Dr:=Nat.le_mul_of_pos_right _ hr.2.1
      _= K:=hr.2.2.1
    exact_mod_cast this
  have hDrK:(Dr:ℤ) ≤ (K:ℤ):=by
    have:Dr ≤ K:=calc Dr ≤ Ar* Dr:=Nat.le_mul_of_pos_left _ hr.1
      _= K:=hr.2.2.1
    exact_mod_cast this
  have hrem_nn:0 ≤ ((Ar:ℤ)*((4*(k₁+ r)+2:ℕ):ℤ)+ Br)%(Dr:ℤ):=
    Int.emod_nonneg _ (by have:=hr.2.1; omega)
  have hrem_lt:((Ar:ℤ)*((4*(k₁+ r)+2:ℕ):ℤ)+ Br)%(Dr:ℤ) < (Dr:ℤ):=
    Int.emod_lt_of_pos _ (by have:=hr.2.1; omega)
  have hdiv_eq:(Dr:ℤ)* qAt_r +
      ((Ar:ℤ)*((4*(k₁+ r)+2:ℕ):ℤ)+ Br)%(Dr:ℤ) =
      (Ar:ℤ)*((4*(k₁+ r)+2:ℕ):ℤ)+ Br:=by
    dsimp only [qAt_r,nextDigitData_pH4]
    have:=Int.emod_add_mul_ediv ((Ar:ℤ)*((4*(k₁+ r)+2:ℕ):ℤ)+ Br) (Dr:ℤ)
    linarith
  have h4kr:((4*(k₁+ r)+2:ℕ):ℤ)=4*((k₁+ r:ℕ):ℤ)+2:=by push_cast; ring
  have hmulA:(K:ℤ)* qAt_r - 4*(Ar:ℤ)^2*((k₁+ r:ℕ):ℤ) =
      2*(Ar:ℤ)^2+(Ar:ℤ)* Br -
      (Ar:ℤ)*(((Ar:ℤ)*((4*(k₁+ r)+2:ℕ):ℤ)+ Br)%(Dr:ℤ)):=by
    linear_combination (Ar:ℤ)* hdiv_eq - qAt_r* hAD+(Ar:ℤ)^2* h4kr
  rw [hmulA,abs_le]
  have hBr_ge : -(K:ℤ) ≤ Br:=by have:=hr.2.2.2.1; omega
  have hBr_le:Br ≤ 0:=hr.2.2.2.2.1
  constructor <;> nlinarith
lemma pos_shift_p_lemma
    {p off J₀ M_off:ℕ} {pos:ℕ→ ℕ} {step:Fin p→ ℕ}
    (hp_pos:0 < p) (hoff_M:off ≤ M_off)
    (hpos_strict:∀ {a b},a < b→ pos a < pos b)
    (hstep_pos_iff_pos:∀ t,M_off ≤ t →
      (0 < step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩↔ ∃ j,J₀ ≤ j∧ pos j= t))
    {j:ℕ} (hj:J₀ ≤ j) (hposj_ge:M_off ≤ pos j) :
    let T_grow:=(Finset.univ.filter (fun i:Fin p=>0 < step i)).card
    pos (j+ T_grow)= pos j+ p:=by
  intro T_grow
  let G:Finset (Fin p):=Finset.univ.filter (fun i:Fin p=>0 < step i)
  have hgrow_j:0 < step ⟨(pos j - off)% p,Nat.mod_lt _ hp_pos⟩:=
    (hstep_pos_iff_pos (pos j) hposj_ge).mpr ⟨j,hj,rfl⟩
  have hgrow_jp:0 < step ⟨(pos j+ p - off)% p,Nat.mod_lt _ hp_pos⟩:=by
    have hmod:(pos j+ p - off)% p=(pos j - off)% p:=by
      rw [show pos j+ p - off=(pos j - off)+ p by omega,Nat.add_mod_right]
    simpa [hmod] using hgrow_j
  obtain ⟨j',_,hj'_eq⟩:=(hstep_pos_iff_pos (pos j+ p) (by omega)).mp hgrow_jp
  have hj_lt_j':j < j':=by
    by_contra h; push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · omega
    · have:=hpos_strict hlt; omega
  let S_int:Finset ℕ:=
    (Finset.Ico (pos j) (pos j+ p)).filter (fun t=>0 < step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩)
  have hcard1:S_int.card= T_grow:=by
    dsimp only [T_grow]
    apply Finset.card_bij (fun t _=>(⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:Fin p))
    · intro t ht
      simp only [S_int,Finset.mem_filter] at ht
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ht.2
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [S_int,Finset.mem_filter,Finset.mem_Ico] at ht₁ ht₂
      have hmod:(t₁ - off)% p=(t₂ - off)% p:=congrArg Fin.val heq
      have hdvd:(p:ℤ)∣((t₁ - off:ℕ):ℤ) - ((t₂ - off:ℕ):ℤ):=
        Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm)
      obtain ⟨c,hc⟩:=hdvd
      have hbd1:((t₁ - off:ℕ):ℤ) - ((t₂ - off:ℕ):ℤ) < (p:ℤ):=by omega
      have hbd2 : -((p:ℤ)) < ((t₁ - off:ℕ):ℤ) - ((t₂ - off:ℕ):ℤ):=by omega
      have hp_z:(0:ℤ) < (p:ℤ):=by exact_mod_cast hp_pos
      have hc0:c=0:=by nlinarith only [hc,hbd1,hbd2,hp_z]
      rw [hc0,mul_zero] at hc
      omega
    · intro i hi
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      let r:=(i.val+ p - (pos j - off)% p)% p
      let t:=pos j+ r
      have hr_lt:r < p:=Nat.mod_lt _ hp_pos
      have hmod_t:(t - off)% p= i.val:=by
        have h1:t - off=(pos j - off)+ r:=by dsimp [t]; omega
        rw [h1,Nat.add_mod]
        have h2:((pos j - off)% p+ r% p)% p= i.val% p:=by
          dsimp [r]
          rw [Nat.mod_mod,Nat.add_mod_mod]
          have hsum:(pos j - off)% p+(i.val+ p - (pos j - off)% p)= i.val+ p:=by
            have:=Nat.mod_lt (pos j - off) hp_pos; omega
          rw [hsum,Nat.add_mod_right]
        rw [h2,Nat.mod_eq_of_lt i.isLt]
      refine ⟨t,?_,Fin.ext hmod_t⟩
      simp only [S_int,Finset.mem_filter,Finset.mem_Ico]
      refine ⟨⟨by dsimp [t]; omega,by dsimp [t]; omega⟩,?_⟩
      have hfin:(⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:Fin p)= i:=Fin.ext hmod_t
      rwa [hfin]
  have hcard2:S_int.card= j' - j:=by
    rw [← Nat.card_Ico j j']
    symm
    apply Finset.card_bij (fun m _=> pos m)
    · intro m hm
      simp only [Finset.mem_Ico] at hm
      simp only [S_int,Finset.mem_filter,Finset.mem_Ico]
      have hlo:pos j ≤ pos m:=by
        rcases eq_or_lt_of_le hm.1 with rfl | hlt
        · exact le_rfl
        · exact (hpos_strict hlt).le
      have hhi:pos m < pos j+ p:=by rw [← hj'_eq]; exact hpos_strict hm.2
      refine ⟨⟨hlo,hhi⟩,(hstep_pos_iff_pos (pos m) (le_trans hposj_ge hlo)).mpr ⟨m,by omega,rfl⟩⟩
    · intro m₁ _ m₂ _ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hpos_strict hlt).ne heq
      · exact (hpos_strict hgt).ne heq.symm
    · intro t ht
      simp only [S_int,Finset.mem_filter,Finset.mem_Ico] at ht
      obtain ⟨m,_,hmt⟩:=(hstep_pos_iff_pos t (le_trans hposj_ge ht.1.1)).mp ht.2
      refine ⟨m,?_,hmt⟩
      simp only [Finset.mem_Ico]
      constructor
      · by_contra hlt; push Not at hlt
        have:=hpos_strict hlt; omega
      · by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt
        · omega
        · have:=hpos_strict hlt; omega
  have hj'_val:j'= j+ T_grow:=by omega
  rwa [← hj'_val]
lemma parity_eq_of_eq_tail_and_A
    {u v K k₁ j₁ j₂:ℕ} {st:ℕ→ State K}
    (huv_odd:Odd (u+ v))
    (hinv:∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K)
    (hmat_factor:∀ j,∃ U:Mat2,U.det.natAbs=1 ∧
      lamMat_pH4 ⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩ (k₁+ j) =
        U.mul ⟨((st j).A:ℤ),(st j).B,0,((st j).D:ℤ)⟩)
    (hA_eq:(st j₁).A=(st j₂).A)
    (hD_eq:(st j₁).D=(st j₂).D)
    (htl_eq:(nextDigitData_pH4 K (st j₁).A (st j₁).D (st j₁).B (k₁+ j₁)).2.1 =
      (nextDigitData_pH4 K (st j₂).A (st j₂).D (st j₂).B (k₁+ j₂)).2.1) :
    let flip:ℕ:=if u%2=1 then 0 else 1
    (k₁+ j₁+ flip)%2=(k₁+ j₂+ flip)%2:=by
  intro flip
  let tlAt:ℕ→ List ℤ:=fun j=>(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.1
  have hr_eq :
      (((st j₁).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ)+(st j₁).B)%((st j₁).D:ℤ) =
      (((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ)+(st j₂).B)%((st j₂).D:ℤ):=by
    have hQR:∀ j,
        let r:=((((st j).A:ℤ)*((4*(k₁+ j)+2:ℕ):ℤ)+(st j).B)%((st j).D:ℤ)).toNat
        let g:=Nat.gcd (st j).D r
        (Mat2.listProd (tlAt j)).a=(((st j).D / g:ℕ):ℤ) ∧
        (Mat2.listProd (tlAt j)).c=((r / g:ℕ):ℤ) ∧
        g*((st j).D / g)=(st j).D∧ g*(r / g)= r:=by
      intro j
      have hj:=hinv j
      set r:=((((st j).A:ℤ)*((4*(k₁+ j)+2:ℕ):ℤ)+(st j).B)%((st j).D:ℤ)).toNat
      set g:=Nat.gcd (st j).D r
      have hg_pos:0 < g:=Nat.gcd_pos_of_pos_left r hj.2.1
      have hgD:g*((st j).D / g)=(st j).D:=Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hgr:g*(r / g)= r:=Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      have hr_lt:r < (st j).D:=by
        have h1:0 ≤ (((st j).A:ℤ)*((4*(k₁+ j)+2:ℕ):ℤ)+(st j).B)%((st j).D:ℤ):=
          Int.emod_nonneg _ (by have:=hj.2.1; omega)
        have h2:(((st j).A:ℤ)*((4*(k₁+ j)+2:ℕ):ℤ)+(st j).B)%((st j).D:ℤ) < ((st j).D:ℤ):=
          Int.emod_lt_of_pos _ (by have:=hj.2.1; omega)
        have hr_cast:(r:ℤ)=(((st j).A:ℤ)*((4*(k₁+ j)+2:ℕ):ℤ)+(st j).B)%((st j).D:ℤ):=
          Int.toNat_of_nonneg h1
        omega
      have hQ_pos:0 < (st j).D / g:=Nat.div_pos (Nat.le_of_dvd hj.2.1 (Nat.gcd_dvd_left _ _)) hg_pos
      have hR_lt:r / g < (st j).D / g:=
        Nat.lt_of_mul_lt_mul_left (by rw [hgr,hgD]; exact hr_lt)
      have hcop_g:Nat.Coprime (r / g) ((st j).D / g):=(Nat.coprime_div_gcd_div_gcd hg_pos).symm
      have hspec:=evenTail_spec ((st j).D / g) (r / g) hQ_pos hR_lt hcop_g
      dsimp only [tlAt,nextDigitData_pH4]
      exact ⟨hspec.2.2.1,hspec.2.2.2.1,hgD,hgr⟩
    set r₁:=((((st j₁).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ)+(st j₁).B)%((st j₁).D:ℤ)).toNat
    set r₂:=((((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ)+(st j₂).B)%((st j₂).D:ℤ)).toNat
    set g₁:=Nat.gcd (st j₁).D r₁
    set g₂:=Nat.gcd (st j₂).D r₂
    obtain ⟨ha1,hc1,hgD1,hgr1⟩:=hQR j₁
    obtain ⟨ha2,hc2,hgD2,hgr2⟩:=hQR j₂
    change g₁*((st j₁).D / g₁)=(st j₁).D at hgD1
    change g₂*((st j₂).D / g₂)=(st j₂).D at hgD2
    change g₁*(r₁ / g₁)= r₁ at hgr1
    change g₂*(r₂ / g₂)= r₂ at hgr2
    have htl_eq':tlAt j₁= tlAt j₂:=htl_eq
    rw [htl_eq'] at ha1 hc1
    have hQ_eq:(st j₁).D / g₁=(st j₂).D / g₂:=by exact_mod_cast ha1.symm.trans ha2
    have hR_eq:r₁ / g₁= r₂ / g₂:=by exact_mod_cast hc1.symm.trans hc2
    have hQ2_pos:0 < (st j₂).D / g₂:=by
      have hg2:0 < g₂:=Nat.gcd_pos_of_pos_left r₂ (hinv j₂).2.1
      exact Nat.div_pos (Nat.le_of_dvd (hinv j₂).2.1 (Nat.gcd_dvd_left _ _)) hg2
    have hg_eq:g₁= g₂:=by
      apply Nat.eq_of_mul_eq_mul_right hQ2_pos
      calc g₁*((st j₂).D / g₂)= g₁*((st j₁).D / g₁):=by rw [← hQ_eq]
        _=(st j₁).D:=hgD1
        _=(st j₂).D:=hD_eq
        _= g₂*((st j₂).D / g₂):=hgD2.symm
    have hr_nat:r₁= r₂:=by rw [← hgr1,← hgr2,hR_eq,hg_eq]
    have hnn1:0 ≤ (((st j₁).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ)+(st j₁).B)%((st j₁).D:ℤ):=
      Int.emod_nonneg _ (by have:=(hinv j₁).2.1; omega)
    have hnn2:0 ≤ (((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ)+(st j₂).B)%((st j₂).D:ℤ):=
      Int.emod_nonneg _ (by have:=(hinv j₂).2.1; omega)
    have hcast:=congrArg (Nat.cast (R:=ℤ)) hr_nat
    dsimp only [r₁,r₂] at hcast
    rwa [Int.toNat_of_nonneg hnn1,Int.toNat_of_nonneg hnn2] at hcast
  obtain ⟨hA1_odd,h4D1,hB1_mod4⟩:=state_mod4_invariant huv_odd hmat_factor j₁
  obtain ⟨_,h4D2,hB2_mod4⟩:=state_mod4_invariant huv_odd hmat_factor j₂
  have hB_eq_mod4:(st j₁).B ≡ (st j₂).B [ZMOD 4]:=by
    have h1:(((st j₁).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ)+(st j₁).B) ≡
        (((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ)+(st j₂).B) [ZMOD 4]:=by
      have hm1:(((st j₁).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ)+(st j₁).B)%((st j₁).D:ℤ) ≡
          (((st j₁).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ)+(st j₁).B) [ZMOD 4]:=
        (Int.mod_modEq _ _).of_dvd (by exact_mod_cast h4D1)
      have hm2:(((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ)+(st j₂).B)%((st j₂).D:ℤ) ≡
          (((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ)+(st j₂).B) [ZMOD 4]:=
        (Int.mod_modEq _ _).of_dvd (by exact_mod_cast h4D2)
      exact hm1.symm.trans (hr_eq ▸ hm2)
    rw [hA_eq] at h1
    have hsub:=h1.sub (show ((st j₂).A:ℤ)*((4*(k₁+ j₁)+2:ℕ):ℤ) ≡
        ((st j₂).A:ℤ)*((4*(k₁+ j₂)+2:ℕ):ℤ) [ZMOD 4] by
      rw [Int.modEq_iff_dvd]
      refine ⟨((st j₂).A:ℤ)*((j₂:ℤ) - (j₁:ℤ)),?_⟩; push_cast; ring)
    simpa using hsub
  have h3:=hB1_mod4.symm.trans (hB_eq_mod4.trans hB2_mod4)
  change (if (k₁+ j₁+ flip)%2=0 then ((st j₁).A:ℤ) else -((st j₁).A:ℤ)) ≡
      (if (k₁+ j₂+ flip)%2=0 then ((st j₂).A:ℤ) else -((st j₂).A:ℤ)) [ZMOD 4] at h3
  rw [hA_eq] at h3 hA1_odd
  by_cases hp1:(k₁+ j₁+ flip)%2=0 <;> by_cases hp2:(k₁+ j₂+ flip)%2=0
  · omega
  · simp only [hp1,hp2,↓reduceIte] at h3
    rw [Int.modEq_iff_dvd] at h3
    obtain ⟨w,hw⟩:=h3
    omega
  · simp only [hp1,hp2,↓reduceIte] at h3
    rw [Int.modEq_iff_dvd] at h3
    obtain ⟨w,hw⟩:=h3
    omega
  · omega
lemma odd_sum_implies_even_period
    {u v K k₁ pref0_len J₀ p₀ p:ℕ} {x:ℝ}
    {st:ℕ→ State K}
    {base₀:Fin p₀→ ℤ} {step₀:Fin p₀→ ℕ}
    {base:Fin p→ ℤ} {step:Fin p→ ℕ}
    (huv_odd:Odd (u+ v))
    (_hK_pos:0 < K) (hp₀_pos:0 < p₀)
    (hinv:∀ j,0 < (st j).A∧0 < (st j).D∧(st j).A*(st j).D= K ∧
      -((st j).D:ℤ) < (st j).B∧(st j).B ≤ 0∧(st j).m.val=(k₁+ j)% K)
    (hmat_factor:∀ j,∃ U:Mat2,U.det.natAbs=1 ∧
      lamMat_pH4 ⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩ (k₁+ j) =
        U.mul ⟨((st j).A:ℤ),(st j).B,0,((st j).D:ℤ)⟩)
    (htl_even:∀ j,(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.1.length%2=0)
    (hdig_of_pos:∀ j,
      ((IntFractPair.stream x (pref0_len+ blockSum (fun r=>1+(nextDigitData_pH4 K (st r).A (st r).D (st r).B (k₁+ r)).2.1.length) j)).map (fun pair=> pair.b)).getD 0 =
        (nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).1)
    (hdig_of_tail:∀ j r (hr:r < (nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.1.length),
      ((IntFractPair.stream x (pref0_len+ blockSum (fun s=>1+(nextDigitData_pH4 K (st s).A (st s).D (st s).B (k₁+ s)).2.1.length) j+1+ r)).map (fun pair=> pair.b)).getD 0 =
        (nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.1[r]'hr)
    (hex₀_eq:∀ (b:ℕ) (i:Fin p₀),
      (IntFractPair.stream x (pref0_len+ blockSum (fun s=>1+(nextDigitData_pH4 K (st s).A (st s).D (st s).B (k₁+ s)).2.1.length) J₀+ b* p₀+ i.val)).map (fun pair=> pair.b) =
        some (base₀ i+(b:ℤ)*(step₀ i:ℤ)))
    (hstep₀_pos_iff:∀ t,pref0_len+ blockSum (fun s=>1+(nextDigitData_pH4 K (st s).A (st s).D (st s).B (k₁+ s)).2.1.length) J₀ ≤ t →
      (0 < step₀ ⟨(t - (pref0_len+ blockSum (fun s=>1+(nextDigitData_pH4 K (st s).A (st s).D (st s).B (k₁+ s)).2.1.length) J₀))% p₀,Nat.mod_lt _ hp₀_pos⟩ ↔
        ∃ j,J₀ ≤ j∧ pref0_len+ blockSum (fun s=>1+(nextDigitData_pH4 K (st s).A (st s).D (st s).B (k₁+ s)).2.1.length) j= t))
    (hex:Expands x p base step) :
    Even p:=by
  let qAt:ℕ→ ℤ:=fun j=>(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).1
  let tlAt:ℕ→ List ℤ:=fun j=>(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.1
  let lenAt:ℕ→ ℕ:=fun j=>1+(tlAt j).length
  obtain ⟨hp_pos,off,hdig⟩:=hex
  let pos:ℕ→ ℕ:=fun j=> pref0_len+ blockSum lenAt j
  have hlen_pos_all:∀ j,0 < lenAt j:=fun j=> by dsimp [lenAt]; omega
  have hlen_odd_all:∀ j,lenAt j%2=1:=fun j=> by
    dsimp [lenAt,tlAt]; have:=htl_even j; omega
  have hpos_step:∀ j,pos (j+1)= pos j+ lenAt j:=fun j=> by
    dsimp [pos]; rw [blockSum]; omega
  have hpos_strict:∀ {a b},a < b→ pos a < pos b:=fun h=> by
    dsimp [pos]; have:=blockSum_strictMono lenAt hlen_pos_all h; omega
  let M_off:=max off (pos J₀)
  let dig:ℕ→ ℤ:=fun t=>((IntFractPair.stream x t).map (fun pair=> pair.b)).getD 0
  have hdig_exp:∀ t,off ≤ t →
      dig t= base ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩ +
        (((t - off) / p:ℕ):ℤ)*(step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:ℤ):=by
    intro t ht
    have hidx:off+(t - off) / p* p+(t - off)% p= t:=by
      have hdm:=Nat.div_add_mod (t - off) p
      rw [Nat.mul_comm] at hdm; omega
    have h:=hdig ((t - off) / p) ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩
    rw [hidx] at h
    dsimp only [dig]; rw [h]; rfl
  have hstep_pos_iff_pos:∀ t,M_off ≤ t →
      (0 < step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩↔ ∃ j,J₀ ≤ j∧ pos j= t):=by
    intro t ht
    have ht_off:off ≤ t:=le_trans (le_max_left _ _) ht
    have ht_pos:pos J₀ ≤ t:=le_trans (le_max_right _ _) ht
    have hdiff_p:dig (t+ p* p₀) - dig t =
        (p₀:ℤ)*(step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:ℤ):=by
      rw [hdig_exp (t+ p* p₀) (by omega),hdig_exp t ht_off]
      have hsub:t+ p* p₀ - off=(t - off)+ p₀* p:=by rw [mul_comm p p₀]; omega
      have hmod:(t+ p* p₀ - off)% p=(t - off)% p:=by
        rw [hsub,Nat.add_mul_mod_self_right]
      have hdiv:(t+ p* p₀ - off) / p=(t - off) / p+ p₀:=by
        rw [hsub,Nat.add_mul_div_right _ _ hp_pos]
      have hfin:(⟨(t+ p* p₀ - off)% p,Nat.mod_lt _ hp_pos⟩:Fin p) =
          ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:=Fin.ext hmod
      rw [hfin,hdiv]; push_cast; ring
    have hdiff_p0:dig (t+ p* p₀) - dig t =
        (p:ℤ)*(step₀ ⟨(t - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩:ℤ):=by
      have hdig0:∀ w,pos J₀ ≤ w →
          dig w= base₀ ⟨(w - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩ +
            (((w - pos J₀) / p₀:ℕ):ℤ)*(step₀ ⟨(w - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩:ℤ):=by
        intro w hw
        have hidx:pos J₀+(w - pos J₀) / p₀* p₀+(w - pos J₀)% p₀= w:=by
          have hdm:=Nat.div_add_mod (w - pos J₀) p₀
          rw [Nat.mul_comm] at hdm; omega
        have h:=hex₀_eq ((w - pos J₀) / p₀) ⟨(w - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩
        change (IntFractPair.stream x (pos J₀+(w - pos J₀) / p₀* p₀+(w - pos J₀)% p₀)).map _= _ at h
        rw [hidx] at h
        dsimp only [dig]; rw [h]; rfl
      rw [hdig0 (t+ p* p₀) (by omega),hdig0 t ht_pos]
      have hsub:t+ p* p₀ - pos J₀=(t - pos J₀)+ p* p₀:=by omega
      have hmod:(t+ p* p₀ - pos J₀)% p₀=(t - pos J₀)% p₀:=by
        rw [hsub,Nat.add_mul_mod_self_right]
      have hdiv:(t+ p* p₀ - pos J₀) / p₀=(t - pos J₀) / p₀+ p:=by
        rw [hsub,Nat.add_mul_div_right _ _ hp₀_pos]
      have hfin:(⟨(t+ p* p₀ - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩:Fin p₀) =
          ⟨(t - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩:=Fin.ext hmod
      rw [hfin,hdiv]; push_cast; ring
    have hstep_iff:0 < step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩ ↔
        0 < step₀ ⟨(t - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩:=by
      have heq:(p₀:ℤ)*(step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:ℤ) =
          (p:ℤ)*(step₀ ⟨(t - pos J₀)% p₀,Nat.mod_lt _ hp₀_pos⟩:ℤ):=by
        linarith [hdiff_p,hdiff_p0]
      constructor <;> intro h <;> nlinarith
    rw [hstep_iff]
    exact hstep₀_pos_iff t ht_pos
  let j₀:=J₀+ M_off
  have hj₀_ge:J₀ ≤ j₀:=by dsimp [j₀]; omega
  have hpos_j₀_ge:M_off ≤ pos j₀:=by
    have hgrow:∀ m,m ≤ blockSum lenAt m:=by
      intro m
      induction m with
      | zero=> simp [blockSum]
      | succ m ih=> rw [blockSum]; have:=hlen_pos_all m; omega
    have:=hgrow j₀
    dsimp only [pos]; omega
  let G:Finset (Fin p):=Finset.univ.filter (fun i:Fin p=>0 < step i)
  let T_grow:ℕ:=G.card
  have hpos_shift_p:∀ j,j₀ ≤ j→ pos (j+ T_grow)= pos j+ p:=by
    intro j hj
    have hposj_ge:M_off ≤ pos j:=le_trans hpos_j₀_ge (by
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact (hpos_strict hlt).le)
    exact pos_shift_p_lemma hp_pos (le_max_left _ _) hpos_strict hstep_pos_iff_pos (by omega) hposj_ge
  have hT_grow_pos:0 < T_grow:=by
    have:=hpos_shift_p j₀ le_rfl
    by_contra h0
    have hT0:T_grow=0:=by omega
    rw [hT0,Nat.add_zero] at this
    omega
  have hp_mod_Tgrow:p%2= T_grow%2:=by
    have hpar:∀ r,(pos (j₀+ r) - pos j₀)%2= r%2:=by
      intro r
      induction r with
      | zero=> simp
      | succ r ih =>
        rw [← Nat.add_assoc,hpos_step]
        have hle:pos j₀ ≤ pos (j₀+ r):=by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · simp
          · exact (hpos_strict (by omega)).le
        have ho:=hlen_odd_all (j₀+ r)
        omega
    have h1:=hpar T_grow
    rw [hpos_shift_p j₀ le_rfl,Nat.add_sub_cancel_left] at h1
    exact h1
  have hpos_b:∀ b,pos (j₀+ b* T_grow)= pos j₀+ b* p:=by
    intro b
    induction b with
    | zero=> simp
    | succ b ih =>
      rw [show j₀+(b+1)* T_grow=(j₀+ b* T_grow)+ T_grow by ring,
        hpos_shift_p _ (by omega),ih]
      ring
  have hq_asymp:∀ r,|((K:ℤ)* qAt r) - 4*((st r).A:ℤ)^2*((k₁+ r:ℕ):ℤ)| ≤
      3*(K:ℤ)^2:=fun r=> qAt_asymp_bound hinv r
  set i₀:Fin p:=⟨(pos j₀ - off)% p,Nat.mod_lt _ hp_pos⟩
  set b₀:ℕ:=(pos j₀ - off) / p
  have hq_lin:∀ b,qAt (j₀+ b* T_grow)= base i₀+((b₀+ b:ℕ):ℤ)*(step i₀:ℤ):=by
    intro b
    have hdp:dig (pos (j₀+ b* T_grow))= qAt (j₀+ b* T_grow):=hdig_of_pos (j₀+ b* T_grow)
    rw [← hdp,hpos_b b,hdig_exp (pos j₀+ b* p) (by
      have:off ≤ pos j₀:=le_trans (le_max_left _ _) hpos_j₀_ge; omega)]
    have hoff_le:off ≤ pos j₀:=le_trans (le_max_left _ _) hpos_j₀_ge
    have hsub:pos j₀+ b* p - off=(pos j₀ - off)+ b* p:=by omega
    have hmod:(pos j₀+ b* p - off)% p=(pos j₀ - off)% p:=by
      rw [hsub,Nat.add_mul_mod_self_right]
    have hdiv:(pos j₀+ b* p - off) / p= b₀+ b:=by
      rw [hsub,Nat.add_mul_div_right _ _ hp_pos]
    have hfin:(⟨(pos j₀+ b* p - off)% p,Nat.mod_lt _ hp_pos⟩:Fin p)= i₀:=Fin.ext hmod
    rw [hfin,hdiv]
  let B_val:ℤ:=3*(K:ℤ)^2+(K:ℤ)* |base i₀+(b₀:ℤ)*(step i₀:ℤ)| +
    4*(K:ℤ)^2*((k₁+ j₀:ℕ):ℤ)
  have hB_val_nn:0 ≤ B_val:=by dsimp [B_val]; positivity
  let B_big:ℕ:=B_val.toNat+1
  have hA_fixed:∀ b,B_big ≤ b →
      4*((st (j₀+ b* T_grow)).A:ℤ)^2*(T_grow:ℤ)=(K:ℤ)*(step i₀:ℤ):=by
    intro b hb
    have hasymp:=hq_asymp (j₀+ b* T_grow)
    rw [hq_lin b] at hasymp
    set Ar:=((st (j₀+ b* T_grow)).A:ℤ)
    have hArK:Ar ≤ (K:ℤ):=by
      have hr:=hinv (j₀+ b* T_grow)
      have:(st (j₀+ b* T_grow)).A ≤ K:=calc
        (st (j₀+ b* T_grow)).A ≤ (st (j₀+ b* T_grow)).A*(st (j₀+ b* T_grow)).D:=
          Nat.le_mul_of_pos_right _ hr.2.1
        _= K:=hr.2.2.1
      dsimp only [Ar]; exact_mod_cast this
    have hAr0:0 ≤ Ar:=Nat.cast_nonneg _
    have hsplit:(K:ℤ)*(base i₀+((b₀+ b:ℕ):ℤ)*(step i₀:ℤ)) -
        4* Ar^2*((k₁+(j₀+ b* T_grow):ℕ):ℤ) =
        (b:ℤ)*((K:ℤ)*(step i₀:ℤ) - 4* Ar^2*(T_grow:ℤ)) +
        ((K:ℤ)*(base i₀+(b₀:ℤ)*(step i₀:ℤ)) - 4* Ar^2*((k₁+ j₀:ℕ):ℤ)):=by
      push_cast; ring
    rw [hsplit] at hasymp
    by_contra hne
    have hge1:1 ≤ |(K:ℤ)*(step i₀:ℤ) - 4* Ar^2*(T_grow:ℤ)|:=by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr (Ne.symm hne)) with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have h1:(b:ℤ) ≤ |(b:ℤ)*((K:ℤ)*(step i₀:ℤ) - 4* Ar^2*(T_grow:ℤ))|:=by
      have hb0:(0:ℤ) ≤ (b:ℤ):=Nat.cast_nonneg b
      rw [abs_mul,abs_of_nonneg hb0]; nlinarith only [hge1,hb0]
    have h2 : |(K:ℤ)*(base i₀+(b₀:ℤ)*(step i₀:ℤ)) -
        4* Ar^2*((k₁+ j₀:ℕ):ℤ)| ≤
        (K:ℤ)* |base i₀+(b₀:ℤ)*(step i₀:ℤ)| +
        4*(K:ℤ)^2*((k₁+ j₀:ℕ):ℤ):=by
      have htri:=abs_sub ((K:ℤ)*(base i₀+(b₀:ℤ)*(step i₀:ℤ)))
        (4* Ar^2*((k₁+ j₀:ℕ):ℤ))
      have habsK : |(K:ℤ)*(base i₀+(b₀:ℤ)*(step i₀:ℤ))| =
          (K:ℤ)* |base i₀+(b₀:ℤ)*(step i₀:ℤ)|:=by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg K)]
      have habs4 : |4* Ar^2*((k₁+ j₀:ℕ):ℤ)| = 4* Ar^2*((k₁+ j₀:ℕ):ℤ):=
        abs_of_nonneg (by positivity)
      rw [habsK,habs4] at htri
      have hsq:Ar^2 ≤ (K:ℤ)^2:=by nlinarith only [hAr0,hArK]
      have hkj0:(0:ℤ) ≤ ((k₁+ j₀:ℕ):ℤ):=Nat.cast_nonneg _
      have h4le:4* Ar^2*((k₁+ j₀:ℕ):ℤ) ≤ 4*(K:ℤ)^2*((k₁+ j₀:ℕ):ℤ):=by
        nlinarith only [hsq,hkj0]
      linarith only [htri,h4le]
    have htri2:=abs_sub_abs_le_abs_add
      ((b:ℤ)*((K:ℤ)*(step i₀:ℤ) - 4* Ar^2*(T_grow:ℤ)))
      ((K:ℤ)*(base i₀+(b₀:ℤ)*(step i₀:ℤ)) - 4* Ar^2*((k₁+ j₀:ℕ):ℤ))
    have hbb:(B_big:ℤ) ≤ (b:ℤ):=by exact_mod_cast hb
    have hBbig_eq:(B_big:ℤ)= B_val+1:=by
      dsimp [B_big]; rw [Int.toNat_of_nonneg hB_val_nn]
    dsimp only [B_val] at hBbig_eq
    linarith only [hasymp,h1,h2,htri2,hbb,hBbig_eq]
  set j₁:=j₀+ B_big* T_grow
  set j₂:=j₀+(B_big+1)* T_grow
  have hj₂_eq:j₂= j₁+ T_grow:=by dsimp [j₁,j₂]; ring
  have hA_eq:(st j₁).A=(st j₂).A:=by
    have h1:=hA_fixed B_big le_rfl
    have h2:=hA_fixed (B_big+1) (by omega)
    have hsq:((st j₁).A:ℤ)^2=((st j₂).A:ℤ)^2:=by
      have hT':(4:ℤ)*(T_grow:ℤ)≠0:=by positivity
      exact mul_left_cancel₀ hT' (by linarith)
    have hsq_nat:(st j₁).A*(st j₁).A=(st j₂).A*(st j₂).A:=by
      have:((st j₁).A:ℤ)*((st j₁).A:ℤ)=((st j₂).A:ℤ)*((st j₂).A:ℤ):=by
        linarith [sq ((st j₁).A:ℤ),sq ((st j₂).A:ℤ)]
      exact_mod_cast this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith only [hsq_nat,hlt]
    · nlinarith only [hsq_nat,hgt]
  have hD_eq:(st j₁).D=(st j₂).D:=by
    have h1:=(hinv j₁).2.2.1
    have h2:=(hinv j₂).2.2.1
    rw [hA_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left (hinv j₂).1 (h1.trans h2.symm)
  have hpos_j₂:pos j₂= pos j₁+ p:=by
    rw [hj₂_eq]; exact hpos_shift_p j₁ (by dsimp [j₁]; omega)
  have hpos_j₂_succ:pos (j₂+1)= pos (j₁+1)+ p:=by
    rw [hj₂_eq,show j₁+ T_grow+1=(j₁+1)+ T_grow by omega]
    exact hpos_shift_p (j₁+1) (by dsimp [j₁]; omega)
  have hlen_eq:lenAt j₁= lenAt j₂:=by
    have h1:=hpos_step j₁
    have h2:=hpos_step j₂
    omega
  have htl_len_eq:(tlAt j₁).length=(tlAt j₂).length:=by
    dsimp [lenAt] at hlen_eq; omega
  have htl_eq:tlAt j₁= tlAt j₂:=by
    apply List.ext_getElem htl_len_eq
    intro r hr1 hr2
    rw [← hdig_of_tail j₁ r hr1,← hdig_of_tail j₂ r hr2]
    have hposj₁_ge:M_off ≤ pos j₁:=le_trans hpos_j₀_ge (by
      rcases Nat.eq_zero_or_pos (B_big* T_grow) with h0 | hpos
      · dsimp [j₁]; rw [h0,Nat.add_zero]
      · exact (hpos_strict (by dsimp [j₁]; omega)).le)
    let t:=pos j₁+1+ r
    have ht_ge:M_off ≤ t:=by dsimp [t]; omega
    have ht_off:off ≤ t:=le_trans (le_max_left _ _) ht_ge
    have hnot_grow:step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩=0:=by
      by_contra hne0
      have hpos_step':0 < step ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:=Nat.pos_of_ne_zero hne0
      obtain ⟨m,_,hmt⟩:=(hstep_pos_iff_pos t ht_ge).mp hpos_step'
      have hlt1:pos j₁ < pos m:=by rw [hmt]; dsimp [t]; omega
      have hlt2:pos m < pos (j₁+1):=by
        rw [hmt,hpos_step]; dsimp [t,lenAt]; omega
      have hm1:j₁ < m:=by
        by_contra h; push Not at h
        rcases eq_or_lt_of_le h with rfl | hgt
        · omega
        · have:=hpos_strict hgt; omega
      have hm2:m < j₁+1:=by
        by_contra h; push Not at h
        rcases eq_or_lt_of_le h with rfl | hgt
        · omega
        · have:=hpos_strict hgt; omega
      omega
    have htp:pos j₂+1+ r= t+ p:=by rw [hpos_j₂]; dsimp [t]; omega
    change dig (pos j₁+1+ r)= dig (pos j₂+1+ r)
    rw [htp,hdig_exp (t+ p) (by omega),hdig_exp t ht_off]
    have hsub:t+ p - off=(t - off)+ p:=by omega
    have hmod:(t+ p - off)% p=(t - off)% p:=by rw [hsub,Nat.add_mod_right]
    have hfin:(⟨(t+ p - off)% p,Nat.mod_lt _ hp_pos⟩:Fin p) =
        ⟨(t - off)% p,Nat.mod_lt _ hp_pos⟩:=Fin.ext hmod
    rw [hfin,hnot_grow]
    simp
  have hpar_j:=parity_eq_of_eq_tail_and_A huv_odd hinv hmat_factor hA_eq hD_eq htl_eq
  dsimp only at hpar_j
  have hT_even:T_grow%2=0:=by rw [hj₂_eq] at hpar_j; omega
  have hp_even:p%2=0:=by omega
  exact Nat.even_iff.mpr hp_even
lemma rational_multiples_proof:RationalMultiples:=by
  intro u v hu hv hcop
  let x:ℝ:=((u:ℝ) / (v:ℝ))* Real.exp 1
  let M₀:Mat2:=⟨(u:ℤ),(u:ℤ),(v:ℤ),-(v:ℤ)⟩
  have hM₀_det:M₀.det= -(2*(u:ℤ)*(v:ℤ)):=by dsimp [M₀,Mat2.det]; ring
  have hM₀_det_ne:M₀.det≠0:=by
    rw [hM₀_det]; have:(0:ℤ) < (u:ℤ)*(v:ℤ):=by positivity
    linarith
  have hK_eq:M₀.det.natAbs=2* u* v:=by
    rw [hM₀_det,Int.natAbs_neg]
    have:(2*(u:ℤ)*(v:ℤ))=((2* u* v:ℕ):ℤ):=by push_cast; ring
    rw [this,Int.natAbs_natCast]
  have hx_eq:x= M₀.act (lamT_pH4 0):=by
    dsimp only [x,M₀,Mat2.act]
    rw [exp_one_eq_lamT_zero]
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  let K:ℕ:=M₀.det.natAbs
  have hK_val:K=2* u* v:=hK_eq
  have hK_pos:0 < K:=by rw [hK_val]; positivity
  obtain ⟨k₀,pref,U₀,A₀,D₀,B₀,hk₀,hpref_tail,hU₀_det,hMk₀_eq,hA₀,hD₀,hAD₀,hB₀,hinit⟩:=
    initial_reduction_pH4 M₀ hM₀_det_ne
  let res0:=nextDigitData_pH4 K A₀ D₀ B₀ k₀
  let q₀:=res0.1
  let tl₀:=res0.2.1
  let A₁:=res0.2.2.1
  let B₁:=res0.2.2.2.1
  let D₁:=res0.2.2.2.2
  obtain ⟨_,htl₀_pos,_,hA₁,hD₁,hAD₁,hB₁_gt,hB₁_le,hy₁_gt1,hmat0,hstep0⟩:=
    nextDigitData_step_pH4 K hK_pos A₀ D₀ B₀ k₀ hA₀ hD₀ hAD₀ hk₀
  let k₁:=k₀+1
  let U₁:Mat2:=U₀.mul (Mat2.listProd (q₀ :: tl₀))
  have hU₁_det:U₁.det.natAbs=1:=by
    dsimp [U₁]
    rw [Mat2.det_mul,Int.natAbs_mul,hU₀_det,one_mul,Mat2.det_listProd]
    rcases Nat.even_or_odd (q₀ :: tl₀).length with ⟨m,hm⟩ | ⟨m,hm⟩
    · rw [hm,show m+ m=2* m by omega,pow_mul]; norm_num
    · rw [hm,pow_succ,pow_mul]; norm_num
  have hMk₁_eq:lamMat_pH4 M₀ k₁= U₁.mul ⟨(A₁:ℤ),B₁,0,(D₁:ℤ)⟩:=by
    dsimp [k₁,U₁]
    rw [lamMat_pH4,hMk₀_eq,Mat2.mul_assoc,← hmat0,Mat2.mul_assoc]
  let st:ℕ→ State K:=fun j =>
    (stateStep_pH4 K hK_pos)^[j] ⟨A₁,B₁,D₁,⟨k₁% K,Nat.mod_lt _ hK_pos⟩⟩
  obtain ⟨hinv,J₀,T,hTpos,hKT,hper⟩:=
    orbit_eventually_periodic_pH4 K hK_pos k₁ (by omega) A₁ D₁ B₁ hA₁ hD₁ hAD₁ hB₁_gt hB₁_le
  let y:ℕ→ ℝ:=fun j =>
    (((st j).A:ℝ)* lamT_pH4 (k₁+ j)+((st j).B:ℝ)) / ((st j).D:ℝ)
  let qAt:ℕ→ ℤ:=fun j=>(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).1
  let tlAt:ℕ→ List ℤ:=fun j=>(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.1
  let lenAt:ℕ→ ℕ:=fun j=>1+(tlAt j).length
  have hstep_all:∀ j,
      (tlAt j).length%2=0 ∧
      (∀ d ∈ tlAt j,1 ≤ d) ∧
      (∀ d ∈ tlAt j,d ≤ (K:ℤ) - 1) ∧
      1 < y (j+1) ∧
      (Mat2.listProd (qAt j :: tlAt j)).mul
        ⟨((st (j+1)).A:ℤ),(st (j+1)).B,0,((st (j+1)).D:ℤ)⟩ =
        (Mat2.mk ((st j).A:ℤ) (st j).B 0 ((st j).D:ℤ)).mul
          (Mat2.S ((4*(k₁+ j)+2:ℕ):ℤ)) ∧
      y j=(Mat2.listProd (qAt j :: tlAt j)).act (y (j+1)):=by
    intro j
    obtain ⟨hA,hD,hAD,_,_,hm⟩:=hinv j
    obtain ⟨hev,hpos,hle,_,_,_,_,_,hy_next,hmatj,hact⟩:=
      nextDigitData_step_pH4 K hK_pos (st j).A (st j).D (st j).B (k₁+ j) hA hD hAD (by omega)
    have hst_succ:st (j+1) =
        ⟨(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1,
         (nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1,
         (nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2,
         ⟨(k₁+ j+1)% K,Nat.mod_lt _ hK_pos⟩⟩:=by
      have h1:st (j+1)= stateStep_pH4 K hK_pos (st j):=
        Function.iterate_succ_apply' (stateStep_pH4 K hK_pos) j _
      rw [h1,stateStep_eq_at_k_pH4 K hK_pos (st j) (k₁+ j) hAD hm]
    have hy_eq:y (j+1) =
        (((nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1:ℝ) *
          lamT_pH4 (k₁+ j+1) +
         ((nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1:ℝ)) /
        ((nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2:ℝ):=by
      dsimp only [y]; rw [hst_succ,show k₁+(j+1)= k₁+ j+1 by omega]
    have hA_eq:(st (j+1)).A=(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.1:=by
      rw [hst_succ]
    have hB_eq:(st (j+1)).B=(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.1:=by
      rw [hst_succ]
    have hD_eq:(st (j+1)).D=(nextDigitData_pH4 K (st j).A (st j).D (st j).B (k₁+ j)).2.2.2.2:=by
      rw [hst_succ]
    rw [hy_eq,hA_eq,hB_eq,hD_eq]
    exact ⟨hev,hpos,hle,hy_next,hmatj,hact⟩
  have hmat_factor:∀ j,∃ U:Mat2,U.det.natAbs=1 ∧
      lamMat_pH4 M₀ (k₁+ j)= U.mul ⟨((st j).A:ℤ),(st j).B,0,((st j).D:ℤ)⟩:=by
    intro j
    induction j with
    | zero =>
      exact ⟨U₁,hU₁_det,by simpa [st] using hMk₁_eq⟩
    | succ j ih =>
      obtain ⟨U,hUdet,hUeq⟩:=ih
      obtain ⟨_,_,_,_,hmatj,_⟩:=hstep_all j
      let V:=Mat2.listProd (qAt j :: tlAt j)
      refine ⟨U.mul V,?_,?_⟩
      · rw [Mat2.det_mul,Int.natAbs_mul,hUdet,one_mul,Mat2.det_listProd]
        rcases Nat.even_or_odd (qAt j :: tlAt j).length with ⟨m,hm⟩ | ⟨m,hm⟩
        · rw [hm,show m+ m=2* m by omega,pow_mul]; norm_num
        · rw [hm,pow_succ,pow_mul]; norm_num
      · rw [← Nat.add_assoc,lamMat_pH4,hUeq,Mat2.mul_assoc,← hmatj,Mat2.mul_assoc]
  let pref0_len:ℕ:=pref.length+(1+ tl₀.length)
  have hstream_y0:∀ t,
      IntFractPair.stream x (pref0_len+ t)= IntFractPair.stream (y 0) t:=by
    intro t
    have hy0_gt1:1 < ((A₀:ℝ)* lamT_pH4 k₀+(B₀:ℝ)) / (D₀:ℝ):=by
      rw [hstep0]
      have hpos:∀ d ∈ (q₀ :: tl₀),1 ≤ d:=by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · dsimp [q₀,res0,nextDigitData_pH4]
          have hD₀K:D₀ ≤ K:=calc
            D₀ ≤ A₀* D₀:=Nat.le_mul_of_pos_left _ hA₀
            _= K:=hAD₀
          have hc0:12* K+6 ≤ 4* k₀+2:=by omega
          have hB_ge : -(2*(K:ℤ)) ≤ B₀:=(abs_le.mp hB₀).1
          have h1:(D₀:ℤ) ≤ (A₀:ℤ)*((4* k₀+2:ℕ):ℤ)+ B₀:=by
            have hA1:(1:ℤ) ≤ (A₀:ℤ):=by exact_mod_cast hA₀
            have hc0':12*(K:ℤ)+6 ≤ ((4* k₀+2:ℕ):ℤ):=by exact_mod_cast hc0
            have hD₀K':(D₀:ℤ) ≤ (K:ℤ):=by exact_mod_cast hD₀K
            nlinarith
          exact Int.le_ediv_of_mul_le (by omega) (by rw [one_mul]; exact h1)
        · exact htl₀_pos d hd'
      exact listProd_act_gt_one (q₀ :: tl₀) (List.cons_ne_nil _ _) hpos hy₁_gt1
    rw [hx_eq,hinit,show pref0_len+ t= pref.length+((q₀ :: tl₀).length+ t) by
      simp [pref0_len]; omega]
    rw [stream_listProd_shift pref hpref_tail hy0_gt1,hstep0]
    exact stream_listProd_shift (q₀ :: tl₀) htl₀_pos hy₁_gt1 t
  have hstream_yj:∀ j t,
      IntFractPair.stream (y 0) (blockSum lenAt j+ t)= IntFractPair.stream (y j) t:=by
    intro j
    induction j with
    | zero=> intro t; simp [blockSum]
    | succ j ih =>
      intro t
      rw [blockSum,Nat.add_assoc,ih]
      obtain ⟨_,hpos,_,hy_next,_,hact⟩:=hstep_all j
      rw [hact]
      have hlen_eq:lenAt j=(qAt j :: tlAt j).length:=by simp [lenAt]; omega
      rw [hlen_eq]
      exact stream_listProd_shift (qAt j :: tlAt j) hpos hy_next t
  have hst_per_mul:∀ b j,st (J₀+ b* T+ j)= st (J₀+ j):=by
    intro b
    induction b with
    | zero=> intro j; simp
    | succ b ih =>
      intro j
      have hper':st (J₀+(b* T+ j)+ T)= st (J₀+(b* T+ j)):=hper (b* T+ j)
      rw [show J₀+(b+1)* T+ j= J₀+(b* T+ j)+ T by ring,hper',
        show J₀+(b* T+ j)= J₀+ b* T+ j by omega,ih]
  have htl_per:∀ b j,tlAt (J₀+ b* T+ j)= tlAt (J₀+ j):=by
    intro b j
    dsimp only [tlAt]
    rw [hst_per_mul b j]
    have hj:=hinv (J₀+ j)
    have hmod:(k₁+(J₀+ b* T+ j))% K=(k₁+(J₀+ j))% K:=by
      obtain ⟨m,hm⟩:=hKT
      rw [show k₁+(J₀+ b* T+ j)=(k₁+(J₀+ j))+ K*(b* m) by rw [hm]; ring,
        Nat.add_mul_mod_self_left]
    have h2:=nextDigitData_mod_K K (st (J₀+ j)).A (st (J₀+ j)).D (st (J₀+ j)).B
      (k₁+(J₀+ b* T+ j)) (k₁+(J₀+ j)) hj.2.2.1 hmod
    exact congrArg Prod.fst h2
  have hlen_per:∀ b j,lenAt (J₀+ b* T+ j)= lenAt (J₀+ j):=by
    intro b j; dsimp only [lenAt]; rw [htl_per b j]
  have hD_dvd_T_all:∀ s,(st (J₀+ s)).D∣ T:=by
    intro s
    have hs:=hinv (J₀+ s)
    exact dvd_trans ⟨(st (J₀+ s)).A,by rw [mul_comm]; exact hs.2.2.1.symm⟩ hKT
  let stepVal:ℕ→ ℕ:=fun s=>4*(st (J₀+ s)).A* T / (st (J₀+ s)).D
  have hstepVal_pos:∀ s,0 < stepVal s:=by
    intro s
    have hs:=hinv (J₀+ s)
    have hD_dvd:(st (J₀+ s)).D∣4*(st (J₀+ s)).A* T:=
      dvd_mul_of_dvd_right (hD_dvd_T_all s) _
    dsimp only [stepVal]
    exact Nat.div_pos (Nat.le_of_dvd (by have:=hs.1; positivity) hD_dvd) hs.2.1
  have hq_per:∀ b s,qAt (J₀+ b* T+ s)= qAt (J₀+ s)+(b:ℤ)*(stepVal s:ℤ):=by
    intro b s
    dsimp only [qAt,stepVal]
    rw [hst_per_mul b s]
    have hs:=hinv (J₀+ s)
    rw [show k₁+(J₀+ b* T+ s)=(k₁+(J₀+ s))+ b* T by omega]
    exact nextDigitData_q_shift_pH4 K (st (J₀+ s)).A (st (J₀+ s)).D (st (J₀+ s)).B
      (k₁+(J₀+ s)) b T hs.2.1 (dvd_mul_of_dvd_right (hD_dvd_T_all s) _)
  let L:ℕ→ ℕ:=fun s=> lenAt (J₀+ s)
  have hL_pos:∀ s,0 < L s:=fun s=> by dsimp [L,lenAt]; omega
  let p₀:ℕ:=blockSum L T
  have hp₀_pos:0 < p₀:=by
    dsimp [p₀]; simpa [blockSum] using blockSum_strictMono L hL_pos hTpos
  have hblockSum_cycle:∀ b s,
      blockSum lenAt (J₀+ b* T+ s)= blockSum lenAt J₀+ b* p₀+ blockSum L s:=by
    intro b
    induction b with
    | zero =>
      intro s
      simp only [Nat.zero_mul,Nat.add_zero]
      induction s with
      | zero=> simp [blockSum]
      | succ s ih=> rw [← Nat.add_assoc,blockSum,blockSum,ih]; dsimp [L]; omega
    | succ b ih =>
      intro s
      induction s with
      | zero =>
        simp only [Nat.add_zero,blockSum]
        rw [show J₀+(b+1)* T= J₀+ b* T+ T by ring,ih T]
        dsimp [p₀]; ring
      | succ s ihs =>
        rw [← Nat.add_assoc,blockSum,ihs,hlen_per (b+1) s,blockSum]
        dsimp [L]; omega
  classical
  let sOf:Fin p₀→ ℕ:=fun i=>(exists_unique_block L hL_pos T i.val i.isLt).choose
  have hsOf_spec:∀ i:Fin p₀,
      sOf i < T∧ blockSum L (sOf i) ≤ i.val∧ i.val < blockSum L (sOf i+1):=
    fun i=>(exists_unique_block L hL_pos T i.val i.isLt).choose_spec
  have hsOf_eq:∀ (i:Fin p₀) (s:ℕ),
      blockSum L s ≤ i.val→ i.val < blockSum L (s+1)→ sOf i= s:=
    fun i s h1 h2=> block_index_unique L hL_pos (hsOf_spec i).2.1 (hsOf_spec i).2.2 h1 h2
  let base₀:Fin p₀→ ℤ:=fun i =>
    let s:=sOf i
    let r:=i.val - blockSum L s
    if r=0 then qAt (J₀+ s) else (tlAt (J₀+ s)).getD (r - 1) 0
  let step₀:Fin p₀→ ℕ:=fun i =>
    let s:=sOf i
    if i.val= blockSum L s then stepVal s else 0
  have hex₀_eq:∀ (b:ℕ) (i:Fin p₀),
      (IntFractPair.stream x (pref0_len+ blockSum lenAt J₀+ b* p₀+ i.val)).map (fun pair=> pair.b) =
        some (base₀ i+(b:ℤ)*(step₀ i:ℤ)):=by
    intro b i
    set s:=sOf i with hs_def
    obtain ⟨hsT,hlo,hhi⟩:=hsOf_spec i
    rw [← hs_def] at hsT hlo hhi
    set r:=i.val - blockSum L s with hr_def
    have hhi':i.val < blockSum L s+ L s:=by simpa [blockSum] using hhi
    have hr_lt_L:r < L s:=by omega
    have hlen_cons:(qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)).length= L s:=by
      simp only [List.length_cons,L,lenAt]; rw [htl_per b s]; omega
    have hr_lt:r < (qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)).length:=by
      rw [hlen_cons]; exact hr_lt_L
    have hidx:pref0_len+ blockSum lenAt J₀+ b* p₀+ i.val =
        pref0_len+(blockSum lenAt (J₀+ b* T+ s)+ r):=by
      rw [hblockSum_cycle b s]; omega
    rw [hidx,hstream_y0,hstream_yj]
    obtain ⟨_,hpos,_,hy_next,_,hact⟩:=hstep_all (J₀+ b* T+ s)
    rw [hact,stream_listProd_digit (qAt (J₀+ b* T+ s) :: tlAt (J₀+ b* T+ s)) hpos hy_next r hr_lt]
    congr 1
    by_cases hr0:r=0
    · have hi_eq:i.val= blockSum L s:=by omega
      have hbase_i:base₀ i= qAt (J₀+ s):=by
        dsimp only [base₀]; rw [← hs_def,← hr_def]; simp [hr0]
      have hstep_i:step₀ i= stepVal s:=by
        dsimp only [step₀]; rw [← hs_def]; simp [hi_eq]
      rw [hbase_i,hstep_i]
      simp only [hr0,List.getElem_cons_zero]
      exact hq_per b s
    · have hi_ne:i.val≠ blockSum L s:=by omega
      obtain ⟨r',hr'⟩:∃ r',r= r'+1:=⟨r - 1,by omega⟩
      have hr'_lt:r' < (tlAt (J₀+ s)).length:=by dsimp only [L,lenAt] at hr_lt_L; omega
      have hbase_i:base₀ i=(tlAt (J₀+ s)).getD r' 0:=by
        dsimp only [base₀]; rw [← hs_def,← hr_def]; simp [hr']
      have hstep_i:step₀ i=0:=by
        dsimp only [step₀]; rw [← hs_def]; simp [hi_ne]
      rw [hbase_i,hstep_i]
      simp only [hr',List.getElem_cons_succ,Int.ofNat_zero,mul_zero,add_zero]
      have hget:(tlAt (J₀+ b* T+ s))[r']'(by rw [htl_per b s]; exact hr'_lt) =
          (tlAt (J₀+ s))[r']'hr'_lt:=by congr 1; exact htl_per b s
      rw [hget,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr'_lt]; rfl
  have hex₀:Expands x p₀ base₀ step₀:=⟨hp₀_pos,pref0_len+ blockSum lenAt J₀,hex₀_eq⟩
  have hK_ge2:2 ≤ K:=by rw [hK_val]; nlinarith
  have hgreatest₀:IsGreatest {z:ℤ | ∃ i,step₀ i=0∧ z= base₀ i} (2*(u:ℤ)*(v:ℤ) - 1):=by
    have htarget_eq:2*(u:ℤ)*(v:ℤ) - 1=(K:ℤ) - 1:=by
      rw [hK_val]; push_cast; ring
    rw [htarget_eq]
    constructor
    ·
      obtain ⟨k,hk_ge,hcol1,hcol2⟩:=exists_col_congr_step u v hu hv hcop (k₁+ J₀)
      set j:=k - k₁
      have hkj:k₁+ j= k:=by omega
      have hj_ge:J₀ ≤ j:=by omega
      obtain ⟨Uj,hUj_det,hUjeq⟩:=hmat_factor j
      have hMk1:lamMat_pH4 M₀ (k+1) =
          Uj.mul ⟨((st j).A:ℤ)*((4* k+2:ℕ):ℤ)+(st j).B,((st j).A:ℤ),
                  ((st j).D:ℤ),0⟩:=by
        rw [← hkj,lamMat_pH4,hUjeq,Mat2.mul_assoc,hkj]
        congr 1; apply Mat2.ext <;> simp [Mat2.mul,Mat2.S]
      have hAj1:(st j).A=1:=by
        obtain ⟨x1,hx1⟩:=Int.modEq_iff_dvd.mp hcol1
        obtain ⟨x2,hx2⟩:=Int.modEq_iff_dvd.mp hcol2
        set M1:=lamMat_pH4 M₀ (k+1)
        have hM1_det:M1.det.natAbs= K:=lamMat_det_abs_pH4 M₀ (k+1)
        have hK_eq_mul:M1.b*(-(M1.c - M1.d))+ M1.d*(M1.a - M1.b)= M1.det:=by
          unfold Mat2.det; ring
        have hcop_bd:Int.gcd M1.b M1.d=1:=by
          apply Nat.eq_one_of_dvd_one
          have hgb:(Int.gcd M1.b M1.d:ℤ)∣ M1.b:=Int.gcd_dvd_left M1.b M1.d
          have hgd:(Int.gcd M1.b M1.d:ℤ)∣ M1.d:=Int.gcd_dvd_right M1.b M1.d
          have h1:(K:ℤ)*(M1.b* x2 - M1.d* x1)= M1.det:=by
            have hba:M1.a - M1.b= -((2* u* v:ℕ):ℤ)* x1:=by linarith
            have hdc:M1.c - M1.d= -((2* u* v:ℕ):ℤ)* x2:=by linarith
            rw [← hK_val] at hba hdc
            linear_combination hK_eq_mul - M1.d* hba+ M1.b* hdc
          have hunit:(M1.b* x2 - M1.d* x1).natAbs=1:=by
            have h2:=congrArg Int.natAbs h1
            rw [Int.natAbs_mul,Int.natAbs_natCast,hM1_det] at h2
            exact Nat.eq_of_mul_eq_mul_left hK_pos (by omega)
          have hdvd_u:(Int.gcd M1.b M1.d:ℤ)∣ M1.b* x2 - M1.d* x1:=
            dvd_sub (dvd_mul_of_dvd_left hgb x2) (dvd_mul_of_dvd_left hgd x1)
          have:=Int.natAbs_dvd_natAbs.mpr hdvd_u
          rwa [Int.natAbs_natCast,hunit] at this
        have hM1b:M1.b= Uj.a*((st j).A:ℤ):=by
          rw [hMk1]; simp [Mat2.mul]
        have hM1d:M1.d= Uj.c*((st j).A:ℤ):=by
          rw [hMk1]; simp [Mat2.mul]
        have hA_dvd_g:(st j).A∣ Int.gcd M1.b M1.d:=by
          rw [Int.gcd_def]
          apply Nat.dvd_gcd
          · rw [hM1b,Int.natAbs_mul,Int.natAbs_natCast]; exact dvd_mul_left _ _
          · rw [hM1d,Int.natAbs_mul,Int.natAbs_natCast]; exact dvd_mul_left _ _
        rw [hcop_bd] at hA_dvd_g
        exact Nat.eq_one_of_dvd_one hA_dvd_g
      have hDjK:(st j).D= K:=by
        have:=(hinv j).2.2.1; rw [hAj1,one_mul] at this; exact this
      have hrem1:((st j).A:ℤ)*((4* k+2:ℕ):ℤ)+(st j).B ≡ 1 [ZMOD (K:ℤ)]:=by
        have hdet_u:Uj.det=1∨ Uj.det= -1:=by omega
        set Nmat:Mat2:=⟨((st j).A:ℤ)*((4* k+2:ℕ):ℤ)+(st j).B,((st j).A:ℤ),
                            ((st j).D:ℤ),0⟩
        have hprod:Uj.adj.mul (lamMat_pH4 M₀ (k+1))= Nmat.smul Uj.det:=by
          rw [hMk1,← Mat2.mul_assoc,Mat2.adj_mul,Mat2.smul_mul,Mat2.I_mul]
        have htop:(Uj.adj.mul (lamMat_pH4 M₀ (k+1))).a ≡ (Uj.adj.mul (lamMat_pH4 M₀ (k+1))).b [ZMOD (K:ℤ)]:=by
          simp only [Mat2.mul]
          rw [← hK_val] at hcol1 hcol2
          exact ((Int.ModEq.refl Uj.adj.a).mul hcol1).add ((Int.ModEq.refl Uj.adj.b).mul hcol2)
        rw [hprod] at htop
        simp only [Nmat,Mat2.smul,hAj1,Nat.cast_one] at htop
        rcases hdet_u with h | h
        · simpa [h,hAj1] using htop
        · rw [h,neg_one_mul,neg_one_mul] at htop
          simpa [hAj1] using htop.neg
      have htl_eq:tlAt j=[(K:ℤ) - 1,1]:=by
        dsimp only [tlAt,nextDigitData_pH4]
        rw [hkj,hDjK]
        have hmodK:(((st j).A:ℤ)*((4* k+2:ℕ):ℤ)+(st j).B)%(K:ℤ)=1:=by
          have h1:(((st j).A:ℤ)*((4* k+2:ℕ):ℤ)+(st j).B)%(K:ℤ)=(1:ℤ)%(K:ℤ):=hrem1
          rw [h1,Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmodK]
        simp only [Int.toNat_one,Nat.gcd_one_right,Nat.div_one]
        exact evenTail_one K hK_ge2
      set s:=(j - J₀)% T
      set b:=(j - J₀) / T
      have hj_split:j= J₀+ b* T+ s:=by
        have hdm:=Nat.div_add_mod (j - J₀) T
        rw [Nat.mul_comm] at hdm
        dsimp only [s,b]; omega
      have hs_lt:s < T:=Nat.mod_lt _ hTpos
      have htl_s:tlAt (J₀+ s)=[(K:ℤ) - 1,1]:=by
        rw [← htl_per b s,← hj_split,htl_eq]
      have hLs:L s=3:=by dsimp [L,lenAt]; rw [htl_s]; rfl
      have hidx_lt:blockSum L s+1 < p₀:=by
        have h1:blockSum L (s+1) ≤ blockSum L T:=blockSum_mono L (by omega)
        rw [blockSum] at h1; dsimp [p₀]; omega
      let i:Fin p₀:=⟨blockSum L s+1,hidx_lt⟩
      have hi_s:sOf i= s:=hsOf_eq i s (by dsimp [i]; omega) (by dsimp [i]; rw [blockSum]; omega)
      refine ⟨i,?_,?_⟩
      · dsimp only [step₀]; rw [hi_s]; simp [i]
      · dsimp only [base₀]; rw [hi_s]
        simp only [i,show blockSum L s+1 - blockSum L s=1 by omega,
          show (1:ℕ)≠0 by decide,↓reduceIte,Nat.sub_self,htl_s,List.getD_cons_zero]
    ·
      rintro z ⟨i,hsi,rfl⟩
      set s:=sOf i with hs_def
      have hi_ne:i.val≠ blockSum L s:=by
        intro heq
        have h1:step₀ i= stepVal s:=by dsimp only [step₀]; rw [← hs_def]; simp [heq]
        have:=hstepVal_pos s
        omega
      obtain ⟨_,hlo,hhi⟩:=hsOf_spec i
      rw [← hs_def] at hlo hhi
      have hhi':i.val < blockSum L s+ L s:=by simpa [blockSum] using hhi
      set r:=i.val - blockSum L s with hr_def
      have hr_ne:r≠0:=by omega
      have hL_eq:L s=1+(tlAt (J₀+ s)).length:=rfl
      have hr1_lt:r - 1 < (tlAt (J₀+ s)).length:=by omega
      have hbase_i:base₀ i=(tlAt (J₀+ s)).getD (r - 1) 0:=by
        dsimp only [base₀]; rw [← hs_def,← hr_def]; simp [hr_ne]
      rw [hbase_i,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr1_lt]
      simp only [Option.getD_some]
      exact (hstep_all (J₀+ s)).2.2.1 _ (List.getElem_mem hr1_lt)
  have hex_per:∃ q,HasPeriod x q:=⟨p₀,base₀,step₀,hex₀⟩
  let p:=Nat.find hex_per
  have hp_has:HasPeriod x p:=Nat.find_spec hex_per
  have hp_min:∀ q,HasPeriod x q→ p ≤ q:=fun q hq=> Nat.find_min' hex_per hq
  obtain ⟨base,step,hex⟩:=hp_has
  refine ⟨p,base,step,hex,hp_min,?_,?_⟩
  ·
    constructor
    ·
      intro hp_even
      by_contra hnot_odd
      have hu_odd:u%2=1:=by
        rcases Nat.even_or_odd u with ⟨u',hu'⟩ | ⟨u',hu'⟩
        · rcases Nat.even_or_odd v with ⟨v',hv'⟩ | ⟨v',hv'⟩
          · have h2:2∣ Nat.gcd u v:=Nat.dvd_gcd ⟨u',by omega⟩ ⟨v',by omega⟩
            rw [hcop.gcd_eq_one] at h2; omega
          · exact absurd ⟨u'+ v',by omega⟩ hnot_odd
        · omega
      have hv_odd:v%2=1:=by
        rcases Nat.even_or_odd v with ⟨v',hv'⟩ | ⟨v',hv'⟩
        · exact absurd ⟨u / 2+ v',by omega⟩ hnot_odd
        · omega
      let m:=u* v
      have hm_odd:m%2=1:=by dsimp [m]; rw [Nat.mul_mod,hu_odd,hv_odd]
      have hm_pos:0 < m:=Nat.mul_pos hu hv
      have hK_2m:K=2* m:=by rw [hK_val]; dsimp [m]; ring
      have hM_shift:∀ k,Mat2.ModEq K (lamMat_pH4 M₀ (k+ m)) (Mat2.E.mul (lamMat_pH4 M₀ k)):=by
        intro k
        rw [lamMat_eq_mul_stepProd,lamMat_eq_mul_stepProd,show k+ m= m+ k by omega,
          lamStepProd_add,Nat.zero_add,← Mat2.mul_assoc]
        obtain ⟨dm,hdm⟩:∃ dm,m=2* dm+1:=⟨m / 2,by omega⟩
        have hpal:Mat2.ModEq K (lamStepProd 0 m) Mat2.J:=by
          rw [hK_2m,hdm]; exact palindrome_block_mod dm
        have hsh:Mat2.ModEq K (lamStepProd m k) (lamStepProd 0 k):=by
          rw [hK_2m]; simpa [Nat.zero_add] using lamStepProd_shift_mod m 0 k
        have hM0J:M₀.mul Mat2.J= Mat2.E.mul M₀:=by
          apply Mat2.ext <;> simp [M₀,Mat2.J,Mat2.E,Mat2.mul]
        have h1:Mat2.ModEq K ((M₀.mul (lamStepProd 0 m)).mul (lamStepProd m k))
            ((M₀.mul Mat2.J).mul (lamStepProd 0 k)):=
          ((Mat2.ModEq.refl K M₀).mul hpal).mul hsh
        rw [hM0J,Mat2.mul_assoc Mat2.E] at h1
        exact h1
      have hst_m:∀ j,(st (j+ m)).A=(st j).A∧(st (j+ m)).D=(st j).D ∧
          (st (j+ m)).B=(st j).B:=by
        intro j
        obtain ⟨U1,hU1d,hU1e⟩:=hmat_factor j
        obtain ⟨U2,hU2d,hU2e⟩:=hmat_factor (j+ m)
        have h1:=hM_shift (k₁+ j)
        rw [show k₁+ j+ m= k₁+(j+ m) by omega,hU2e,hU1e] at h1
        have hU2_unit:U2.det=1∨ U2.det= -1:=by omega
        have hU2inv:((U2.adj.smul U2.det).mul U2)= Mat2.I:=by
          rw [Mat2.smul_mul,Mat2.adj_mul,Mat2.smul_smul]
          have hsq:U2.det* U2.det=1:=by rcases hU2_unit with h | h <;> simp [h]
          rw [hsq,Mat2.one_smul]
        let W:=((U2.adj.smul U2.det).mul Mat2.E).mul U1
        have hWdet:W.det.natAbs=1:=by
          dsimp [W]
          rw [Mat2.det_mul,Mat2.det_mul,Mat2.det_smul,Mat2.det_adj,Mat2.det_E,
            Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,hU1d]
          have:U2.det.natAbs=1:=hU2d
          rcases hU2_unit with h | h <;> simp [h]
        have h2:=(Mat2.ModEq.refl K (U2.adj.smul U2.det)).mul h1
        rw [← Mat2.mul_assoc,hU2inv,Mat2.I_mul,← Mat2.mul_assoc,← Mat2.mul_assoc] at h2
        have hinv1:=hinv j
        have hinv2:=hinv (j+ m)
        have ⟨ha,hd,hb⟩:=hermite_unique_mod hK_pos hinv1.1 hinv1.2.1 hinv1.2.2.1
          hinv1.2.2.2.1 hinv1.2.2.2.2.1 hinv2.1 hinv2.2.1 hinv2.2.2.1
          hinv2.2.2.2.1 hinv2.2.2.2.2.1 hWdet h2
        exact ⟨ha.symm,hd.symm,hb.symm⟩
      have hst_bm:∀ b j,(st (b* m+ j)).A=(st j).A∧(st (b* m+ j)).D=(st j).D ∧
          (st (b* m+ j)).B=(st j).B:=by
        intro b
        induction b with
        | zero=> intro j; simp
        | succ b ih =>
          intro j
          rw [show (b+1)* m+ j=(b* m+ j)+ m by ring]
          obtain ⟨ha1,hd1,hb1⟩:=hst_m (b* m+ j)
          obtain ⟨ha2,hd2,hb2⟩:=ih j
          exact ⟨ha1.trans ha2,hd1.trans hd2,hb1.trans hb2⟩
      have htl_bm:∀ b j,tlAt (b* m+ j)= tlAt j:=by
        intro b j
        obtain ⟨ha,hd,hb⟩:=hst_bm b j
        dsimp only [tlAt]
        rw [ha,hd,hb]
        have hj:=hinv j
        have hmod4:((4*(k₁+(b* m+ j))+2:ℕ):ℤ) ≡
            ((4*(k₁+ j)+2:ℕ):ℤ) [ZMOD ((st j).D:ℤ)]:=by
          have hDK:((st j).D:ℤ)∣(K:ℤ):=
            ⟨((st j).A:ℤ),by exact_mod_cast (mul_comm (st j).A (st j).D ▸ hj.2.2.1.symm)⟩
          rw [Int.modEq_iff_dvd]
          refine dvd_trans hDK ⟨-(2*(b:ℤ)),?_⟩
          rw [hK_2m]; push_cast; ring
        have h2:=nextDigitData_mod_eq_pH4 K (st j).A (st j).D (st j).B
          (k₁+(b* m+ j)) (k₁+ j) hj.2.2.1 (by simpa using hmod4)
        exact congrArg Prod.fst h2
      have hlen_bm:∀ b j,lenAt (b* m+ j)= lenAt j:=by
        intro b j; dsimp only [lenAt]; rw [htl_bm b j]
      have hq_bm:∀ b s,qAt (b* m+ s)= qAt s+(b:ℤ)*((2*(st s).A*(st s).A:ℕ):ℤ):=by
        intro b s
        obtain ⟨ha,hd,hb⟩:=hst_bm b s
        dsimp only [qAt]; rw [ha,hd,hb]
        have hs:=hinv s
        have hD_dvd:(st s).D∣4*(st s).A* m:=by
          refine ⟨2*(st s).A*(st s).A,?_⟩
          have h1:(st s).A*(st s).D=2* m:=hs.2.2.1.trans hK_2m
          linarith [congrArg (fun z=>2*(st s).A* z) h1]
        have hdiv_eq:4*(st s).A* m / (st s).D=2*(st s).A*(st s).A:=by
          apply Nat.div_eq_of_eq_mul_left hs.2.1
          have h1:(st s).A*(st s).D=2* m:=hs.2.2.1.trans hK_2m
          linarith [congrArg (fun z=>2*(st s).A* z) h1]
        rw [show k₁+(b* m+ s)=(k₁+ s)+ b* m by omega]
        have:=nextDigitData_q_shift_pH4 K (st s).A (st s).D (st s).B (k₁+ s) b m hs.2.1 hD_dvd
        rwa [hdiv_eq] at this
      have hlen_pos_all:∀ s,0 < lenAt s:=fun s=> by dsimp [lenAt]; omega
      have hlen_odd_all:∀ s,lenAt s%2=1:=fun s=> by
        dsimp [lenAt]; have:=(hstep_all s).1; omega
      let p_odd:=blockSum lenAt m
      have hp_odd_pos:0 < p_odd:=by
        dsimp [p_odd]; simpa [blockSum] using blockSum_strictMono lenAt hlen_pos_all hm_pos
      have hp_odd_parity:p_odd%2=1:=by
        have hpar:∀ r,blockSum lenAt r%2= r%2:=by
          intro r
          induction r with
          | zero=> simp [blockSum]
          | succ r ih=> rw [blockSum]; have:=hlen_odd_all r; omega
        dsimp [p_odd]; rw [hpar m,hm_odd]
      have hblock_bm:∀ b s,blockSum lenAt (b* m+ s)= b* p_odd+ blockSum lenAt s:=by
        intro b
        induction b with
        | zero=> intro s; simp
        | succ b ih =>
          intro s
          induction s with
          | zero =>
            simp only [Nat.add_zero,blockSum]
            rw [show (b+1)* m= b* m+ m by ring,ih m]
            dsimp [p_odd]; ring
          | succ s ihs =>
            rw [← Nat.add_assoc,blockSum,ihs,hlen_bm (b+1) s,blockSum]; omega
      let sM:Fin p_odd→ ℕ:=fun i=>(exists_unique_block lenAt hlen_pos_all m i.val i.isLt).choose
      have hsM_spec:∀ i:Fin p_odd,
          sM i < m∧ blockSum lenAt (sM i) ≤ i.val∧ i.val < blockSum lenAt (sM i+1):=
        fun i=>(exists_unique_block lenAt hlen_pos_all m i.val i.isLt).choose_spec
      let baseM:Fin p_odd→ ℤ:=fun i =>
        let s:=sM i
        let r:=i.val - blockSum lenAt s
        if r=0 then qAt s else (tlAt s).getD (r - 1) 0
      let stepM:Fin p_odd→ ℕ:=fun i =>
        let s:=sM i
        if i.val= blockSum lenAt s then 2*(st s).A*(st s).A else 0
      have hHas_odd:HasPeriod x p_odd:=by
        refine ⟨baseM,stepM,hp_odd_pos,pref0_len,?_⟩
        intro b i
        set s:=sM i with hs_def
        obtain ⟨hs_lt,hlo,hhi⟩:=hsM_spec i
        rw [← hs_def] at hs_lt hlo hhi
        set r:=i.val - blockSum lenAt s with hr_def
        have hhi':i.val < blockSum lenAt s+ lenAt s:=by simpa [blockSum] using hhi
        have hr_lt_L:r < lenAt s:=by omega
        have hlen_cons:(qAt (b* m+ s) :: tlAt (b* m+ s)).length= lenAt s:=by
          simp only [List.length_cons,lenAt]; rw [htl_bm b s]; omega
        have hr_lt:r < (qAt (b* m+ s) :: tlAt (b* m+ s)).length:=by
          rw [hlen_cons]; exact hr_lt_L
        have hidx:pref0_len+ b* p_odd+ i.val= pref0_len+(blockSum lenAt (b* m+ s)+ r):=by
          rw [hblock_bm b s]; omega
        rw [hidx,hstream_y0,hstream_yj]
        obtain ⟨_,hpos,_,hy_next,_,hact⟩:=hstep_all (b* m+ s)
        rw [hact,stream_listProd_digit (qAt (b* m+ s) :: tlAt (b* m+ s)) hpos hy_next r hr_lt]
        congr 1
        by_cases hr0:r=0
        · have hi_eq:i.val= blockSum lenAt s:=by omega
          have hbase_i:baseM i= qAt s:=by dsimp only [baseM]; rw [← hs_def,← hr_def]; simp [hr0]
          have hstep_i:stepM i=2*(st s).A*(st s).A:=by
            dsimp only [stepM]; rw [← hs_def]; simp [hi_eq]
          rw [hbase_i,hstep_i]
          simp only [hr0,List.getElem_cons_zero]
          exact hq_bm b s
        · have hi_ne:i.val≠ blockSum lenAt s:=by omega
          obtain ⟨r',hr'⟩:∃ r',r= r'+1:=⟨r - 1,by omega⟩
          have hr'_lt:r' < (tlAt s).length:=by dsimp only [lenAt] at hr_lt_L; omega
          have hbase_i:baseM i=(tlAt s).getD r' 0:=by
            dsimp only [baseM]; rw [← hs_def,← hr_def]; simp [hr']
          have hstep_i:stepM i=0:=by dsimp only [stepM]; rw [← hs_def]; simp [hi_ne]
          rw [hbase_i,hstep_i]
          simp only [hr',List.getElem_cons_succ,Int.ofNat_zero,mul_zero,add_zero]
          have hget:(tlAt (b* m+ s))[r']'(by rw [htl_bm b s]; exact hr'_lt) =
              (tlAt s)[r']'hr'_lt:=by congr 1; exact htl_bm b s
          rw [hget,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr'_lt]; rfl
      have hp_dvd:p∣ p_odd:=minimal_period_dvd ⟨base,step,hex⟩ hp_min p_odd hHas_odd
      obtain ⟨r,hr⟩:=hp_even
      obtain ⟨q',hq'⟩:=hp_dvd
      have h2_odd:2∣ p_odd:=⟨r* q',by rw [hq',hr]; ring⟩
      omega
    ·
      intro huv_odd
      have hdig_of_pos:∀ j,
          ((IntFractPair.stream x (pref0_len+ blockSum lenAt j)).map (fun pair=> pair.b)).getD 0= qAt j:=by
        intro j
        rw [show pref0_len+ blockSum lenAt j= pref0_len+(blockSum lenAt j+0) by omega,
          hstream_y0,hstream_yj]
        obtain ⟨_,hpos,_,hy_next,_,hact⟩:=hstep_all j
        rw [hact,stream_listProd_digit (qAt j :: tlAt j) hpos hy_next 0 (by simp)]
        rfl
      have hdig_of_tail:∀ j r (hr:r < (tlAt j).length),
          ((IntFractPair.stream x (pref0_len+ blockSum lenAt j+1+ r)).map (fun pair=> pair.b)).getD 0 =
            (tlAt j)[r]'hr:=by
        intro j r hr
        rw [show pref0_len+ blockSum lenAt j+1+ r= pref0_len+(blockSum lenAt j+(r+1)) by omega,
          hstream_y0,hstream_yj]
        obtain ⟨_,hpos,_,hy_next,_,hact⟩:=hstep_all j
        rw [hact,stream_listProd_digit (qAt j :: tlAt j) hpos hy_next (r+1) (by simp; omega)]
        rfl
      have hstep₀_pos_iff:∀ t,pref0_len+ blockSum lenAt J₀ ≤ t →
          (0 < step₀ ⟨(t - (pref0_len+ blockSum lenAt J₀))% p₀,Nat.mod_lt _ hp₀_pos⟩ ↔
            ∃ j,J₀ ≤ j∧ pref0_len+ blockSum lenAt j= t):=by
        intro t ht
        set posJ0:=pref0_len+ blockSum lenAt J₀
        set b':=(t - posJ0) / p₀
        set i':Fin p₀:=⟨(t - posJ0)% p₀,Nat.mod_lt _ hp₀_pos⟩
        have ht_eq:t= posJ0+ b'* p₀+ i'.val:=by
          have hdm:=Nat.div_add_mod (t - posJ0) p₀
          rw [Nat.mul_comm] at hdm; dsimp only [b',i']; omega
        constructor
        · intro hs0
          have hi_eq:i'.val= blockSum L (sOf i'):=by
            dsimp only [step₀] at hs0
            split_ifs at hs0 with h
            · exact h
            · omega
          refine ⟨J₀+ b'* T+ sOf i',by omega,?_⟩
          rw [hblockSum_cycle b' (sOf i'),← hi_eq]
          dsimp only [posJ0] at ht_eq; omega
        · rintro ⟨j,hj,hjt⟩
          set s:=(j - J₀)% T
          set b'':=(j - J₀) / T
          have hj_split:j= J₀+ b''* T+ s:=by
            have hdm:=Nat.div_add_mod (j - J₀) T
            rw [Nat.mul_comm] at hdm; dsimp only [s,b'']; omega
          have hs_lt:s < T:=Nat.mod_lt _ hTpos
          have hpos_j:pref0_len+ blockSum lenAt j= posJ0+ b''* p₀+ blockSum L s:=by
            rw [hj_split,hblockSum_cycle b'' s]; dsimp only [posJ0]; omega
          have hbs_lt:blockSum L s < p₀:=blockSum_strictMono L hL_pos hs_lt
          have hi'_val:i'.val= blockSum L s:=by
            dsimp only [i']; rw [← hjt,hpos_j]
            rw [show posJ0+ b''* p₀+ blockSum L s - posJ0= blockSum L s+ b''* p₀ by omega,
              Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hbs_lt]
          have hsOf_i':sOf i'= s:=hsOf_eq i' s (by omega) (by rw [hi'_val,blockSum]; have:=hL_pos s; omega)
          dsimp only [step₀]
          rw [hsOf_i',if_pos hi'_val]
          exact hstepVal_pos s
      exact odd_sum_implies_even_period huv_odd hK_pos hp₀_pos hinv hmat_factor
        (fun j=>(hstep_all j).1) hdig_of_pos hdig_of_tail hex₀_eq hstep₀_pos_iff hex
  ·
    rw [constSet_eq hex hex₀]
    exact hgreatest₀
end OMA.P_mo_118128_R1_H1
theorem OMA.Assembled_mo_118128.sol_H4:OMA.R_mo_118128_R1.H4:=
  OMA.P_mo_118128_R1_H1.rational_multiples_proof
end PartH4
theorem OMA.solution:type_of% @OMA.S_mo_118128.main:=
  OMA.R_mo_118128_R1.main OMA.Assembled_mo_118128.sol_H1 OMA.Assembled_mo_118128.sol_H2 OMA.Assembled_mo_118128.sol_H3 OMA.Assembled_mo_118128.sol_H4

