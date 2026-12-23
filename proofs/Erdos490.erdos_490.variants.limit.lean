import FormalConjectures.ErdosProblems.«490»
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff

/-! Proof of the limit variant of Erdos Problem 490. -/

namespace Erdos490Proof

/-- Two finite sets of natural numbers are product-injective if distinct pairs have distinct
products. -/
def IsProdInj (A B : Finset ℕ) : Prop :=
  ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Admissible product-injective pair of subsets of `{1, ..., N}`. -/
def IsAdm (N : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧ IsProdInj A B

/-- Extremal product `M(N)` cast to `R`, matching the `sSup` in `erdos_490.variants.limit`. -/
noncomputable def maxProd (N : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
    (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
    x = A.card * B.card}

/-- Normalized extremal product density `g(N) = M(N) * log N / N ^ 2`. -/
noncomputable def normProd (N : ℕ) : ℝ :=
  maxProd N * Real.log N / (N : ℝ) ^ 2

/-- Finite set of prime numbers at most `W`. -/
noncomputable def primesLe (W : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor W + 1)).filter Nat.Prime

open scoped Classical in
/-- Finite set of prime numbers in the half-open interval `(Y, W]`. -/
noncomputable def primesIoc (Y W : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor W + 1)).filter (fun p => Nat.Prime p ∧ Y < (p : ℝ))

/-- Mertens Euler product `P_W = prod_{p <= W} (1 - 1 / p)`. -/
noncomputable def mertensProd (W : ℝ) : ℝ :=
  ∏ p ∈ primesLe W, (1 - 1 / (p : ℝ))

open scoped Classical in
/-- Finite set of `W`-smooth positive integers at most `x`. -/
noncomputable def smoothLe (W x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor x)).filter (fun n => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ W)

/-- Finite set of positive integers at most `X` all of whose prime factors lie in `Q`. -/
noncomputable def semigroupLe (Q : Finset ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor X)).filter (fun n => n.primeFactors ⊆ Q)

/-- Counting function `Phi_Q(X)` of `Q`-generated positive integers in `[1, X]`. -/
noncomputable def semigroupCount (Q : Finset ℕ) (X : ℝ) : ℝ :=
  ((semigroupLe Q X).card : ℝ)

/-- Inverse Euler product `E(Q) = prod_{p in Q} (1 - 1 / p)^(-1)`. -/
noncomputable def eulerFactor (Q : Finset ℕ) : ℝ :=
  ∏ p ∈ Q, (1 - 1 / (p : ℝ))⁻¹

/-- Predicate asserting that `n` is a positive integer whose prime factors all lie in `Q`. -/
def IsInSemigroup (Q : Finset ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n.primeFactors ⊆ Q

/-- Prime separation above `W`: no prime `p > W` divides elements of both `A` and `B`. -/
def IsPrimeSep (W : ℝ) (A B : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → W < (p : ℝ) → (∃ a ∈ A, p ∣ a) → ∀ b ∈ B, ¬ p ∣ b

open scoped Classical in
/-- The `W`-smooth part `s_W(n)` of a natural number `n`. -/
noncomputable def smoothPart (W : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ W), p ^ n.factorization p

/-- Quantitative `(Y, K)`-separation of an admissible pair at scale `N`. -/
def IsSepYK (Y : ℝ) (K N : ℕ) (A B : Finset ℕ) : Prop :=
  IsAdm N A B ∧ IsPrimeSep Y A B ∧
    (∀ a ∈ A, smoothPart Y a ≤ K) ∧ (∀ b ∈ B, smoothPart Y b ≤ K)

/-- Telescoping Abel weight `w_m^{(K)}` on `{1, ..., K}`. -/
noncomputable def abelWeight (K m : ℕ) : ℝ :=
  if m < K then 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) else if m = K then 1 / (K : ℝ) else 0

/-- Admissible `(Y, K)`-smooth profile family `(U, V)` indexed by `{1, ..., K}`. -/
def IsSmoothProfile (Y : ℝ) (K : ℕ) (U V : ℕ → Finset ℕ) : Prop :=
  (∀ m ∈ Finset.Icc 1 K, U m ⊆ smoothLe Y m) ∧
    (∀ l ∈ Finset.Icc 1 K, V l ⊆ smoothLe Y l) ∧
    (∀ m ∈ Finset.Icc 1 K, ∀ l ∈ Finset.Icc 1 K, IsProdInj (U m) (V l))

/-- Finite smooth variational constant `L_*(Y, K)`. -/
noncomputable def smoothVarK (Y : ℝ) (K : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ U V : ℕ → Finset ℕ, IsSmoothProfile Y K U V ∧
    x = mertensProd Y * (∑ m ∈ Finset.Icc 1 K, abelWeight K m * (U m).card) *
      (∑ l ∈ Finset.Icc 1 K, abelWeight K l * (V l).card)}

/-- Global smooth variational constant `L_* = sup_{Y >= 2, K >= 1} L_*(Y, K)`. -/
noncomputable def smoothVar : ℝ :=
  sSup {x : ℝ | ∃ Y : ℝ, 2 ≤ Y ∧ ∃ K : ℕ, 1 ≤ K ∧ x = smoothVarK Y K}

/-- First Chebyshev prime-counting function `theta(x) = sum_{p <= x} log p`. -/
noncomputable def chebyshevTheta (x : ℝ) : ℝ :=
  ∑ p ∈ primesLe x, Real.log (p : ℝ)

open scoped Classical in
/-- Left-continuous step function on `(z 0, z H]` equal to `val i` on `(z i, z (i + 1)]`. -/
noncomputable def stepFun (H : ℕ) (z val : ℕ → ℝ) (v : ℝ) : ℝ :=
  ∑ i ∈ Finset.range H, if z i < v ∧ v ≤ z (i + 1) then val i else 0

open scoped Classical in
/-- Finite-stage Volterra iterate on `(delta, 1]`. -/
noncomputable def volterraStage : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, _, _ => 0
  | k + 1, δ, ψ, v =>
      if δ < v ∧ v ≤ 1 then
        (ψ v + if v ≤ 2 * δ then 0 else
          ∫ u in Set.Ioc δ (v - δ), ψ u * volterraStage k δ ψ (v - u)) / v
      else 0

/-- Continuous step-Volterra kernel `H_v(psi)` on `(delta, 1]`, vanishing outside `(delta, 1]`. -/
noncomputable def stepVolterra (δ : ℝ) (ψ : ℝ → ℝ) (v : ℝ) : ℝ :=
  volterraStage (Nat.ceil (1 / δ)) δ ψ v

section
private lemma kL {a b c : ℝ} (h : b ≤ c) (d : 0 ≤ a) : a*b≤a*c:=mul_le_mul_of_nonneg_left h d
private lemma kR {a b c : ℝ} (h : b ≤ c) (d : 0 ≤ a) : b*a≤ c*a:=mul_le_mul_of_nonneg_right h d
private lemma kD {a b c : ℝ} (h : a ≤ b) (d : 0 ≤ c) : a/c≤b/c:=div_le_div_of_nonneg_right h d
private lemma qA {ι} {s : Finset ι} {f g : ι → ℝ} (a : ∀ i ∈ s, 0 ≤ f i) (b : ∀ i ∈ s, f i ≤ g i) :
 ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
 induction s using Finset.cons_induction with | empty => simp | cons _ _ _ r =>
  simp only [Finset.prod_cons, Finset.forall_mem_cons] at *; exact mul_le_mul b.1 (r a.2 b.2)
   (Finset.prod_nonneg a.2) (a.1.trans b.1)
private lemma qD {ι} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
 simpa using qA (s := s) (fun _ _ => zero_le_one) h
private lemma qE {ι} {s : Finset ι} {f : ι → ℝ} (a : ∀ i ∈ s, 0 ≤ f i) (b : ∀ i ∈ s, f i ≤ 1) :
 ∏ i ∈ s, f i ≤ 1 := by simpa using qA a b
private lemma qF {ι} {s : Finset ι} {f g : ι → ℝ} (a : ∀ i ∈ s, 0 < f i) (b : ∀ i ∈ s, f i < g i)
 (c : s.Nonempty) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
 induction s using Finset.cons_induction with | empty => cases c.ne_empty rfl | cons _ t _ r =>
  simp only [Finset.prod_cons, Finset.forall_mem_cons] at *; rcases t.eq_empty_or_nonempty with
   rfl | e; · simpa using b.1
  nlinarith [r a.2 b.2 e, Finset.prod_pos a.2, a.1]
end
section
open Real Set Filter MeasureTheory DirichletCharacter Chebyshev
open scoped ArithmeticFunction.vonMangoldt
open intervalIntegral (integral_of_le integral_congr integral_eq_sub_of_hasDerivAt)
open ArithmeticFunction (LSeriesSummable_vonMangoldt LSeries_vonMangoldt_eq_deriv_riemannZeta_div
 vonMangoldt_nonneg)
open Finset (sum_congr sum_filter sum_insert sum_singleton sum_sdiff_eq_sub sum_sdiff sum_const
 sum_sub_distrib sum_neg_distrib sum_nonneg sum_le_sum sum_subset sum_range_sub sum_range_sub'
 sum_Ico_eq_sum_range mul_sum prod_pos mem_filter filter_subset_filter
 range_mono)
open Complex (norm_real norm_cpow_eq_rpow_re_of_pos norm_natCast_cpow_of_pos continuous_ofReal
 cpow_add cpow_sub cpow_neg cpow_one one_cpow inv_cpow mul_cpow_ofReal_nonneg arg_ofReal_of_nonneg
 ofReal_natCast ofReal_sub ofReal_one ofReal_inv ofReal_mul ofReal_cpow ofReal_div ofReal_re
 ofReal_neg ofReal_sum ofReal_ne_zero continuous_re abs_re_le_norm abs_im_le_norm
 norm_le_abs_re_add_abs_im norm_deriv_le_of_forall_mem_sphere_norm_le
 integral_boundary_rect_eq_zero_of_differentiableOn mem_reProdIm normSq_eq_norm_sq normSq_apply
 re_add_im re_tsum reCLM I_ne_zero I_mul_I norm_I neg_re add_re sub_im one_im)
private lemma bY : 2/3<log 2∧log 2<7/10∧1<log 3∧4/3<log (9/2):=
 ⟨by linarith[log_two_gt_d9],by linarith[log_two_lt_d9],
  (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith[exp_one_lt_d9]),
  (lt_log_iff_exp_lt (by norm_num)).mpr (lt_of_not_ge fun q=>(pow_le_pow_left₀ (by norm_num) q
   3).not_gt (by rw[←exp_nat_mul];exact((show exp (3*(4/3:ℝ))=exp 1^4 by
    rw[←exp_nat_mul];norm_num)▸pow_lt_pow_left₀ (by linarith[exp_one_lt_d9]:exp 1<3)
    (exp_nonneg 1) (by norm_num)).trans (by norm_num)))⟩
private lemma fx (k : ℕ) {a v : ℝ} (ha : 0 < a) (hv : 0 ≤ v) : v^k*exp (-a*v)≤(k/a)^k:=by
 rcases eq_or_ne k 0 with rfl | hk;· simp[exp_le_one_iff];nlinarith
 have : (0:ℝ)<k:=mod_cast Nat.pos_of_ne_zero hk;have : 0≤a*v/k:=by positivity
 rw[show -a*v=k * -(a*v/k) by field_simp,exp_nat_mul,←mul_pow]
 exact pow_le_pow_left₀ (by positivity) ((kL ((exp_neg _).trans_le
  (inv_anti₀ (by linarith) (add_one_le_exp _))) hv).trans
  (by rw[←div_eq_mul_inv,div_le_div_iff₀ (by linarith) ha];field_simp;nlinarith)) k
private lemma cX (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : log x^k≤(k:ℝ)^k*x:=by
 have p:=zero_lt_one.trans_le hx
 simpa[exp_neg,exp_log p,←div_eq_mul_inv,div_le_iff₀ p] using fx k one_pos (log_nonneg hx)
private noncomputable def aj (a b : ℝ) : ℂ:=a+b * .I
private lemma cL (a : ℝ) : Continuous (aj a):=by unfold aj;fun_prop
private lemma cc (a b : ℝ) : (aj a b).re=a∧(aj a b).im=b:=by simp[aj]
private lemma dJ {a b t : ℝ} (h : a + b ≠ 0) : aj a t+b≠0:=
 fun e=>h (by simpa[aj] using congrArg Complex.re e)
private noncomputable def cC : ℂ→ℂ:=LFunctionTrivChar₁ 1
private lemma co : Differentiable ℂ cC:= @differentiable_LFunctionTrivChar₁ 1 _
private lemma du {s : ℂ} (h : s ≠ 1) : cC s=(s-1)*riemannZeta s:=by
 simp[cC,LFunctionTrivChar₁,Function.update_of_ne h,LFunction_modOne_eq]
private lemma cP {s : ℂ} (h : 1 ≤ s.re) : riemannZeta s≠0∧cC s≠0:=by
 have z:=riemannZeta_ne_zero_of_one_le_re h
 refine⟨z, ?_⟩;rcases eq_or_ne s 1 with rfl | n;· simp[cC]
 simp[du n,z,sub_ne_zero.mpr n]
private lemma dt {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
 logDeriv cC s=(s-1)⁻¹+logDeriv riemannZeta s:=by
 have d:=deriv_LFunctionTrivChar₁_apply_of_ne_one (n:=1) hs
 simp only[LFunctionTrivChar,LFunction_modOne_eq] at d
 rw[logDeriv_apply,logDeriv_apply,show deriv cC s=_ from d,du hs]
 have := sub_ne_zero.mpr hs;field_simp;ring
open Classical in
private lemma fA (N : ℕ) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
 ∃w:ℂ, ‖w‖ ≤ (N:ℝ)^(-s.re)/s.re∧riemannZeta s =
 (∑n∈Finset.Icc 1 N,(n:ℂ)^(-s))+(N:ℂ)^(1-s)/(s-1)-s*w:=by
 let g:ℂ→ℝ→ℂ:=fun z u=>Complex.ofReal (Int.fract u)*(u:ℂ)^(-(z+1))
 have ae:∀ {z:ℂ} {a:ℝ},0<a→∀ᵐ u ∂volume.restrict (Ioi a), ‖g z u‖ ≤ u^(-(z.re+1)) :=
  fun {z a} ap=>(ae_restrict_mem measurableSet_Ioi).mono fun u (hu:a<u)=>by
   rw[norm_mul,Complex.norm_real,norm_of_nonneg (Int.fract_nonneg u),
    Complex.norm_cpow_eq_rpow_re_of_pos (ap.trans hu),show (-(z+1)).re = -(z.re+1) by simp]
   exact mul_le_of_le_one_left (rpow_nonneg (ap.trans hu).le _) (Int.fract_lt_one u).le
 have ig:∀ {z:ℂ} {a:ℝ},0<z.re→0<a→IntegrableOn (g z) (Ioi a):=fun {_ a} zr ap =>
  (integrableOn_Ioi_rpow_of_lt (by linarith) ap).mono' ((Complex.continuous_ofReal.measurable.comp
   measurable_fract).aestronglyMeasurable.mul (ContinuousOn.aestronglyMeasurable
   (fun _ (hu:a<_)=>(Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (.inl (by simp[ap.trans hu]))).continuousWithinAt) measurableSet_Ioi)) (ae ap)
 have ca:∀ {x z:ℂ},x≠0→ x*x^(-(z+1))=x^(-z):=fun {x z} xn=>by
  simpa[show (1:ℂ) + -(z+1) = -z by ring] using (Complex.cpow_add 1 (-(z+1)) xn).symm
 have nz:=sub_ne_zero.mpr h1;have ns:=sub_ne_zero.mpr h1.symm
 have s0:s≠0:=fun e=>by simp[e] at hs
 have em:∀M:ℕ,1≤M→ riemannZeta s=(∑n∈Finset.Icc 1 M,(n:ℂ)^(-s)) +
   (M:ℂ)^(1-s)/(s-1)-s*∫u in Ioi (M:ℝ),g s u:=Nat.le_induction (by
  let f:ℝ→ℂ:=(Ioi 1).indicator (Complex.ofReal ∘ Int.fract)
  have fb:∀u, ‖f u‖ ≤ 1:=fun u=>by
   by_cases m:u∈Ioi (1:ℝ) <;>
    simp[f,m,abs_of_nonneg (Int.fract_nonneg u),(Int.fract_lt_one u).le]
  have mf:∀z,mellin f (-z)=∫u in Ioi 1,g z u:=fun z=>by
   rw[mellin];simp_rw[smul_eq_mul,show ∀u:ℝ,(u:ℂ)^(-z-1)*f u =
    (Ioi 1).indicator (fun v:ℝ=>(v:ℂ)^(-z-1)*Complex.ofReal (Int.fract v)) u
    from fun u=>by
     by_cases m:u∈Ioi (1:ℝ) <;> simp[f,m]]
   rw[setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]
   exact setIntegral_congr_fun measurableSet_Ioi fun _ _=>by
    dsimp[g];rw[mul_comm];congr 2;ring
  have Uo:IsOpen {z:ℂ | 0<z.re}:=isOpen_lt continuous_const Complex.continuous_re
  have eq:=((co.differentiableOn.analyticOnNhd Uo).eqOn_of_preconnected_of_eventuallyEq
   (DifferentiableOn.analyticOnNhd (fun z (hz:0<z.re)=>(differentiableAt_id.sub
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
    ((mellin_differentiableAt_of_isBigO_rpow (a:=0) (b := -z.re-1) (fun x _ =>
     ⟨_,nhdsWithin_le_nhds (Metric.ball_mem_nhds x one_pos),(integrableOn_const (C:=1)
      measure_ball_lt_top.ne).mono' ((Complex.continuous_ofReal.measurable.comp
      measurable_fract).indicator measurableSet_Ioi).aestronglyMeasurable (.of_forall fb)⟩)
     (.of_bound 1 (.of_forall fun u=>by simpa using fb u)) (by simp[hz]) (.of_bound 0
      (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun u m=>by
       change ‖f u‖ ≤ _;simp[f,not_lt.mpr m.2.le])) (by simp)).comp z
     differentiableAt_id.neg))).differentiableWithinAt) Uo)
   (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2:ℂ)∈_) (mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re))
    fun z (hz:1<z.re)=>by
     have z1:z≠1:=fun e=>by simp[e] at hz
     have hL:=LSeries_eq_mul_integral' 1 zero_le_one hz
      (.of_bound 1 (.of_forall fun _=>by simp))
     rw[LSeries_one_eq_riemannZeta hz,setIntegral_congr_fun measurableSet_Ioi
      fun u (hu:1<u) =>
      show _=Complex.ofReal u^(-z)-g z u by
       simp only[Pi.one_apply,Finset.sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
        mul_one,sub_mul,ca (Complex.ofReal_ne_zero.mpr (by linarith)),show ((⌊u⌋₊ : ℕ):ℂ) =
        u-Int.fract u by exact_mod_cast (by rw[Int.fract,←Int.cast_natCast,
         Int.natCast_floor_eq_floor (by linarith)];ring : (⌊u⌋₊ : ℝ)=_)];rfl,
      integral_sub (integrableOn_Ioi_cpow_of_lt (by simp;linarith) one_pos)
       (ig (by linarith) one_pos),integral_Ioi_cpow_of_lt (by simp;linarith) one_pos,
      Complex.ofReal_one,Complex.one_cpow,show -z+1=1-z by ring,←mf z] at hL
     change cC z=z-z*(z-1)*mellin f (-z);rw[du z1,hL]
     have := sub_ne_zero.mpr z1;have := sub_ne_zero.mpr z1.symm;field_simp;ring)) hs
  change cC s=s-s*(s-1)*mellin f (-s) at eq;rw[du h1,mf s] at eq
  simp only[Finset.Icc_self,Finset.sum_singleton,Nat.cast_one,Complex.one_cpow]
  exact mul_left_cancel₀ nz (by field_simp;linear_combination eq)) fun M hM ih=>by
  have mp:(0:ℝ)<M:=mod_cast hM;have m1:(M:ℝ)≤(M+1:ℕ):=mod_cast M.le_succ
  have n0:(0:ℝ)∉uIcc (M:ℝ) (M+1:ℕ):=fun h=>by linarith[(uIcc_of_le m1▸h).1]
  have ci:∀r:ℂ,IntervalIntegrable (fun u:ℝ=>(u:ℂ)^r) volume M (M+1:ℕ):=fun _ =>
   ContinuousOn.intervalIntegrable fun _ hu=>(Complex.continuous_ofReal.continuousAt.cpow
    continuousAt_const (.inl (by simp[mp.trans_le (uIcc_of_le m1▸hu).1]))).continuousWithinAt
  have cm:∀ {k:ℕ},0<k→(k:ℂ)^(1-s)=k*(k:ℂ)^(-s):=fun hk=>by
   simpa[sub_eq_add_neg] using Complex.cpow_add 1 (-s) (Nat.cast_ne_zero.mpr hk.ne')
  rw[ih,←Ioc_union_Ioi_eq_Ioi m1,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    ((ig hs mp).mono_set Ioc_subset_Ioi_self) (ig hs (by positivity)),integral_Ioc_eq_integral_Ioo,
   setIntegral_congr_fun measurableSet_Ioo fun u hu=>(by
    simp only[g,Int.fract,Int.floor_eq_iff.mpr ⟨by exact_mod_cast hu.1.le,
     by exact_mod_cast hu.2⟩,Int.cast_natCast,Complex.ofReal_sub,Complex.ofReal_natCast,
     sub_mul,ca (Complex.ofReal_ne_zero.mpr (mp.trans hu.1).ne')] :
    _=Complex.ofReal u^(-s)-M*Complex.ofReal u^(-(s+1))),
   ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le m1,
   intervalIntegral.integral_sub (ci _) ((ci _).const_mul _),
   intervalIntegral.integral_const_mul,
   integral_cpow (.inr ⟨fun e=>h1 (by linear_combination -e),n0⟩),
   integral_cpow (.inr ⟨fun e=>s0 (by linear_combination -e),n0⟩),
   show -s+1=1-s by ring,show -(s+1)+1 = -s by ring,
   show Finset.Icc 1 (M+1)=insert (M+1) (Finset.Icc 1 M) by ext;simp;omega,
   Finset.sum_insert (by simp),Complex.ofReal_natCast,Complex.ofReal_natCast,cm hM,
   cm M.succ_pos]
  push_cast;field_simp;ring
 have Np:(0:ℝ)<N:=mod_cast hN
 exact⟨_,((norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt (by linarith) Np)
  (ae Np)).trans_eq (integral_Ioi_rpow_of_lt (by linarith) Np)).trans_eq
  (by rw[show -(s.re+1)+1 = -s.re by ring];ring),em N hN⟩
private lemma fw : (∀ {s:ℂ},3/2 ≤ |s.im| → 1-(log (|s.im| + 3))⁻¹≤ s.re→ s.re≤2 →
 ‖riemannZeta s‖ ≤ 56*log (|s.im| + 3)) ∧
 (∀ {z:ℂ},2 ≤ |z.im| → 1-(2*log (|z.im| + 3))⁻¹≤z.re→ z.re≤3/2 →
 ‖deriv riemannZeta z‖ ≤ 300*log (|z.im| + 3)^2) ∧ (∀ {e t:ℝ},0<e→ e≤1/2→2 ≤ |t| →
 1≤3024*log (|t| + 3)/e^3 * ‖riemannZeta (aj (1+e) t)‖ ^ 4):=by
 have b2 {s:ℂ} (ht:3/2 ≤ |s.im|) (hr:1-(log (|s.im| + 3))⁻¹≤ s.re) (h2:s.re≤2) :
   ‖riemannZeta s‖ ≤ 56*log (|s.im| + 3):=by
  set L:=log (|s.im| + 3)
  have hL:4/3<L:=bY.2.2.2.trans_le (log_le_log (by norm_num) (by linarith))
  have sr:1/4≤ s.re:=by
   linarith[(inv_le_iff_one_le_mul₀' (by linarith)).mpr (by linarith : 1≤L*(3/4))]
  set N := ⌊|s.im|⌋₊;have N1:1≤N:=(Nat.one_le_floor_iff _).mpr (by linarith)
  have n1:(1:ℝ)≤N:=mod_cast N1
  have nb:(N:ℝ) ≤ |s.im| ∧ |s.im| < N+1:=⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one
   _⟩
  have rp {x:ℝ} (x1:1≤x) (xN:x≤N):x^(1-s.re)≤3 :=
   (rpow_def_of_pos (by linarith) _).trans_le ((exp_le_exp.mpr ((kL
    (by linarith : 1-s.re≤L⁻¹) (log_nonneg x1)).trans ((mul_inv_le_iff₀ (by linarith)).mpr
    (by linarith[log_le_log (by linarith) (by linarith : x ≤ |s.im| + 3)]:log x≤1*L)))).trans
    (by linarith[exp_one_lt_d9]))
  have rs {x:ℝ} (x1:1≤x) (xN:x≤N):x^(-s.re)≤3*x⁻¹:=by
   rw[show -s.re=1-s.re-1 by ring,rpow_sub_one (by linarith),div_eq_mul_inv]
   exact kR (rp x1 xN) (by positivity)
  obtain⟨w,hw,he⟩:=fA N N1 (by linarith) fun e=>by simp[e] at ht;linarith
  have hm:∀k:ℕ,1≤k→(∑n∈Finset.Icc 1 k,(n:ℝ)⁻¹)≤1+log k:=Nat.le_induction
   (by simp) fun k hk ih=>by
    have : (0:ℝ)<k:=mod_cast hk
    have q:=log_le_sub_one_of_pos (by positivity : (0:ℝ)<k/(k+1))
    rw[show Finset.Icc 1 (k+1)=insert (k+1) (Finset.Icc 1 k) by ext;simp;omega,
     sum_insert (by simp),Nat.cast_succ]
    rw[log_div (by positivity) (by positivity),div_sub_one (by positivity)] at q
    linarith[show ((k:ℝ)-(k+1))/(k+1) = -((k:ℝ)+1)⁻¹ by ring]
  have t1 : ‖∑n∈Finset.Icc 1 N,(n:ℂ)^(-s)‖ ≤ 6*L:=(norm_sum_le ..).trans
   (((sum_le_sum fun n m=>by
    obtain⟨a,b⟩:=Finset.mem_Icc.mp m;rw[norm_natCast_cpow_of_pos a,neg_re]
    exact rs (mod_cast a) (mod_cast b)).trans_eq (mul_sum ..).symm).trans
    (by linarith[hm N N1,log_le_log (by linarith) (by linarith : (N:ℝ) ≤ |s.im| + 3)]))
  have t2 : ‖(N:ℂ)^(1-s)/(s-1)‖ ≤ 2:=by
   rw[norm_div,norm_natCast_cpow_of_pos N1,show (1-s).re=1-s.re by simp]
   exact(div_le_div₀ zero_le_three (rp n1 le_rfl) (by norm_num)
    (ht.trans (by simpa using abs_im_le_norm (s-1)))).trans_eq (by norm_num)
  have t3 : ‖s*w‖ ≤ 48:=norm_mul s w▸(mul_le_mul ((norm_le_abs_re_add_abs_im s).trans
   (by rw[abs_of_pos (by linarith)];linarith : _≤4*(N:ℝ))) (hw.trans
   ((div_le_div₀ (by positivity) (rs n1 le_rfl) (by norm_num) sr).trans_eq
    (by ring : _=12*(N:ℝ)⁻¹))) (by positivity) (by positivity)).trans_eq
   (by field_simp[show (N:ℝ)≠0 by linarith];norm_num)
  exact he▸((norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans (by linarith)
 refine⟨b2,fun {z} ht hr h2 => ?_,fun {e t} e0 e1 ht => ?_⟩
 · set L:=log (|z.im| + 3)
   have hL:1<L:=bY.2.2.1.trans (log_lt_log (by norm_num) (by linarith))
   have r0:0<(4*L)⁻¹:=by positivity
   have r4:(4*L)⁻¹<1/4:=by rw[one_div];exact inv_strictAnti₀ (by norm_num) (by linarith)
   refine(norm_deriv_le_of_forall_mem_sphere_norm_le r0 (DifferentiableOn.diffContOnCl
    fun u m=>(differentiableAt_riemannZeta fun q=>by
     have := (abs_im_le_norm (u-z)).trans
      (mem_closedBall_iff_norm.mp (closure_ball z r0.ne'▸m))
     simp only[q,sub_im,one_im,zero_sub,abs_neg] at this
     linarith).differentiableWithinAt) (C:=75*L)
    fun u m => ?_).trans_eq (by field_simp;ring)
   have nm:=mem_sphere_iff_norm.mp m
   have ui : |u.im-z.im| ≤ (4*L)⁻¹:=(abs_im_le_norm (u-z)).trans_eq nm
   have ur : -(4*L)⁻¹≤u.re-z.re∧u.re-z.re≤(4*L)⁻¹ :=
    abs_le.mp ((abs_re_le_norm (u-z)).trans_eq nm)
   have Lu:log (|u.im| + 3)≤4/3*L:=(log_le_log (by positivity)
    (by linarith[abs_sub_abs_le_abs_sub u.im z.im] : |u.im| + 3≤4/3*(|z.im| + 3))).trans
    (by rw[log_mul (by norm_num) (by linarith)]
        linarith[log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)])
   exact(b2 (by linarith[abs_sub_abs_le_abs_sub z.im u.im,abs_sub_comm u.im z.im])
    (by linarith[ur.1,inv_anti₀ (log_pos (by linarith[abs_nonneg u.im])) Lu,
     show (2*L)⁻¹+(4*L)⁻¹=(4/3*L)⁻¹ by field_simp;ring])
    (by linarith[ur.2])).trans (by linarith)
 · obtain⟨w,hw,he⟩:=fA 1 le_rfl (s:=(1+e:ℝ)) (by simp;linarith)
    (mod_cast (by linarith : 1+e≠1))
   simp only[Finset.Icc_self,sum_singleton,Nat.cast_one,one_cpow,one_rpow,
    ofReal_re,one_div] at hw he
   have z0 : ‖riemannZeta (1+e:ℝ)‖ ≤ 3/e:=he▸((norm_sub_le ..).trans
    (add_le_add (norm_add_le ..) le_rfl)).trans (by
    simp only[norm_one,norm_inv,show ((1+e:ℝ):ℂ)-1=e by push_cast;ring,norm_mul,
     norm_real,norm_of_nonneg e0.le,norm_of_nonneg (by linarith : 0≤1+e)]
    rw[le_div_iff₀ e0];nlinarith[inv_mul_cancel₀ e0.ne',
     (kL hw (by linarith)).trans_eq (mul_inv_cancel₀ (by linarith : 1+e ≠
      0))])
   have pr:=norm_LFunction_product_ge_one (1:DirichletCharacter ℂ 1) e0 t
   simp only[one_pow,LFunctionTrivChar,LFunction_modOne_eq,norm_mul,norm_pow] at pr
   rw[show (1:ℂ)+e + .I*t=aj (1+e) t by simp[aj,mul_comm],
    show (1:ℂ)+e+2 * .I*t=aj (1+e) (2*t) by simp[aj];ring,
    show (1:ℂ)+e=(1+e:ℝ) by simp] at pr
   obtain⟨r2,i2⟩:=cc (1+e) (2*t);have a2 : |2*t| = 2 * |t| := by simp[abs_mul]
   exact pr.trans ((mul_le_mul (kR (pow_le_pow_left₀ (by positivity) z0 3)
    (by positivity)) ((b2 (by rw[i2];linarith) (by
     rw[r2,i2];linarith[inv_nonneg.mpr (log_nonneg (by linarith : 1 ≤ |2*t| + 3))])
     (by rw[r2];linarith)).trans (by
     have q:=log_le_log (by positivity) (by linarith : |2*t| + 3≤2*(|t| + 3))
     rw[i2];rw[log_mul two_ne_zero (by linarith)] at q
     linarith[bY.2.1,bY.2.2.1.trans (log_lt_log (by norm_num) (by linarith : 3 < |t| + 3))] :
      _≤112*log (|t| + 3))) (by positivity) (by positivity)).trans_eq (by ring))
private lemma ej {s : ℂ} (hs : 1 < s.re) :
 ‖logDeriv riemannZeta s‖ ≤ -(logDeriv riemannZeta s.re).re:=by
 have sm:=LSeriesSummable_vonMangoldt (s:=s.re) (by simpa using hs)
 have sn:=(LSeriesSummable_vonMangoldt hs).norm
 have t {z:ℂ} (h:1<z.re) : -logDeriv riemannZeta z=LSeries (fun n=>(Λ n:ℂ)) z:=by
  rw[logDeriv_apply,←neg_div,←LSeries_vonMangoldt_eq_deriv_riemannZeta_div h]
 rw[←norm_neg,t hs,←neg_re,t (by simpa using hs)]
 refine(norm_tsum_le_tsum_norm sn).trans (re_tsum sm▸sn.tsum_le_tsum (fun n => ?_)
  (reCLM.summable sm))
 rcases eq_or_ne n 0 with rfl | hn;· simp
 simp only[LSeries.term_of_ne_zero hn,norm_div,norm_real,norm_of_nonneg
  vonMangoldt_nonneg,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
 rw[←ofReal_natCast,←ofReal_cpow n.cast_nonneg,←ofReal_div,
  ofReal_re]
private lemma fv : ∃A:ℝ,1≤A∧∀u:ℝ,1<u→ u≤2 → -(logDeriv riemannZeta u).re≤(u-1)⁻¹+A:=by
 obtain⟨B,hB⟩:=((isCompact_Icc (a:=(1:ℝ)) (b:=2)).image
  continuous_ofReal).exists_bound_of_continuousOn (f:=logDeriv cC) fun _ ⟨_,x,e⟩ =>
   (co.deriv.continuous.continuousAt.div co.continuous.continuousAt
    (e▸(cP (by simp[x.1])).2)).continuousWithinAt
 refine⟨max 1 B,le_max_left ..,fun u h1 h2 => ?_⟩
 have b:=(neg_le_abs _).trans ((abs_re_le_norm _).trans (hB u ⟨u,⟨h1.le,h2⟩,rfl⟩))
 rw[dt (mod_cast h1.ne') (cP (by simp[h1.le])).1,add_re,←ofReal_one,
  ←ofReal_sub,←ofReal_inv,ofReal_re] at b
 linarith[le_max_right 1 B]
private lemma fV : ∃c D:ℝ,0< c∧c<1/100∧1≤D ∧ ∀T:ℝ,2≤T→∀s∈Icc (1-c/log (T+3)^9) 2 ×ℂ Icc (-T) T,
 cC s≠0 ∧ ‖logDeriv cC s‖ ≤ D*log (T+3)^9:=by
 obtain⟨C,hC,hp⟩:=fv;let K:ℝ:=16*3024*600^4
 have K1:1000<K:=by dsimp[K];norm_num
 have c1:K⁻¹<1/100:=one_div (100:ℝ)▸inv_strictAnti₀ (by norm_num) (by linarith : 100 <
  K)
 have hi (s:ℂ) (ht:2 ≤ |s.im|) (hr:1-K⁻¹/log (|s.im| + 3)^9≤ s.re) (h2:s.re≤2) :
   cC s≠0 ∧ ‖logDeriv cC s‖ ≤ (1+K+C)*log (|s.im| + 3)^9:=by
  set t:=s.im;set L:=log (|t| + 3)
  have hL:1<L:=bY.2.2.1.trans (log_lt_log (by norm_num) (by linarith))
  have L9:1≤L^9:=one_le_pow₀ hL.le
  let e:=K⁻¹/L^9;have e0:0<e:=by positivity
  have ec:e<1/100:=(div_le_self (by positivity) L9).trans_lt c1
  have s1:s≠1:=fun q=>by subst q;simp[t] at ht;linarith
  suffices h:riemannZeta s≠0 ∧ ‖logDeriv riemannZeta s‖ ≤ (K+C)*L^9 from
   ⟨by simp[du s1,h.1,sub_ne_zero.mpr s1],(dt s1 h.1▸norm_add_le ..).trans (by
     have : ‖(s-1)⁻¹‖ ≤ 1:=norm_inv (s-1)▸inv_le_one_of_one_le₀
      ((by linarith : 1 ≤ |t|).trans (by simpa[t] using abs_im_le_norm (s-1)))
     nlinarith)⟩
  by_cases gt:1+e< s.re
  · exact⟨(cP (by linarith)).1,((ej (by linarith)).trans (hp s.re (by linarith) h2)).trans
     ((add_le_add (inv_anti₀ e0 (by linarith)) le_rfl).trans
      (by rw[show e⁻¹=K*L^9 by dsimp[e];field_simp];nlinarith))⟩
  have el:e≤(2*L)⁻¹:=(div_le_div₀ (by positivity) (inv_anti₀ two_pos (by linarith))
   (by linarith) (le_self_pow₀ hL.le (by norm_num))).trans_eq (by field_simp)
  have db {x:ℝ} (_:s.re≤x) (_:x≤1+e) : ‖deriv riemannZeta (aj x t)‖ ≤ 300*L^2:=by
   simpa[aj,L] using fw.2.1 (z:=aj x t) (by simp[aj,t,ht])
    (by rw[(cc x t).1,(cc x t).2]
        change 1-(2*L)⁻¹≤x;linarith[show 1-e≤ s.re from hr])
    (by simp[aj];linarith)
  have mv:=(convex_Icc s.re (1+e)).norm_image_sub_le_of_norm_hasDerivWithin_le
   (f:=fun x=>riemannZeta (aj x t)) (fun x _=>(((differentiableAt_riemannZeta fun q=>by
    simp[show t=0 by simpa[aj] using congrArg Complex.im q] at ht;linarith).hasDerivAt.comp
    x ((hasDerivAt_id x).ofReal_comp.add_const _)).congr_deriv (by simp[aj])).hasDerivWithinAt)
   (fun _ m=>db m.1 m.2) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have se:aj s.re t=s:=re_add_im s
  rw[se,norm_eq_abs,abs_of_nonneg (by linarith)] at mv
  have wl:1200*L^2*e ≤ ‖riemannZeta (aj (1+e) t)‖ := le_of_not_gt fun g =>
   (pow_lt_pow_left₀ g (norm_nonneg _) (by norm_num : 4≠0)).not_ge
    ((mul_one ((1200*L^2*e)^4)).symm.trans_le ((kL
     (fw.2.2 e0 (by linarith) ht) (by positivity)).trans_eq (by
      rw[←mul_assoc,show (1200*L^2*e)^4*(3024*L/e^3)=1 by
       dsimp[e,K];have := (zero_lt_one.trans hL).ne';field_simp;norm_num,one_mul])))
  have sl:600*L^2*e ≤ ‖riemannZeta s‖ := by
   nlinarith[show 1-e≤ s.re from hr,sq_nonneg L,sub_add_cancel (riemannZeta (aj (1+e) t))
    (riemannZeta s)▸norm_add_le (riemannZeta (aj (1+e) t)-riemannZeta s) (riemannZeta s)]
  exact⟨norm_pos_iff.mp ((by positivity : 0<600*L^2*e).trans_le sl),by
   rw[logDeriv_apply,norm_div]
   exact((div_le_div₀ (by positivity) (se▸db le_rfl (by linarith)) (by positivity) sl).trans_eq
    (show _=K/2*L^9 by
     dsimp[e];have := (zero_lt_one.trans hL).ne';field_simp;norm_num)).trans (by nlinarith)⟩
 obtain⟨d,d0,hd⟩:=(isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open
  (isClosed_singleton.isOpen_compl.preimage co.continuous)
  fun _ (hs:_∈Icc (1:ℝ) 2 ×ℂ Icc (-2) 2)=>(cP hs.1.1).2
 let R:=Icc (1-d/2) 2 ×ℂ Icc (-2) 2
 have bx s (hs:s∈R):cC s≠0:=hd (Metric.mem_thickening_iff.mpr
  ⟨aj (max 1 s.re) s.im,⟨⟨by simp[aj],by simp[aj,hs.1.2]⟩,by simpa[aj] using hs.2⟩,by
   rw[dist_eq_norm,show s-aj _ s.im = ↑(s.re-max 1 s.re) by apply Complex.ext <;> simp[aj],
    norm_real,norm_eq_abs]
   cases max_cases 1 s.re <;> rw[abs_of_nonpos (by linarith)] <;> linarith[hs.1.1]⟩)
 obtain⟨B,hB⟩:=(isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
  (f:=logDeriv cC) (s:=R) fun s hs =>
   (co.deriv.continuous.continuousAt.div co.continuous.continuousAt (bx s
    hs)).continuousWithinAt
 let c:=min K⁻¹ (d/2*log 3^9)
 refine⟨c,max 1 (max (1+K+C) B),lt_min (by positivity) (by positivity),
  (min_le_left ..).trans_lt c1,le_max_left ..,fun T hT s hs => ?_⟩
 have lT:=bY.2.2.1.trans (log_lt_log (by norm_num) (by linarith : 3<T+3))
 have ls:=log_pos (by linarith[abs_nonneg s.im]:1 < |s.im| + 3);have si:=abs_le.mpr hs.2
 by_cases g2:2 ≤ |s.im|
 · have : c/log (T+3)^9≤K⁻¹/log (|s.im| + 3)^9:=div_le_div₀ (by positivity)
    (min_le_left ..) (pow_pos ls 9) (pow_le_pow_left₀ ls.le
     (log_le_log (by positivity) (by linarith)) 9)
   exact(hi s g2 (by linarith[hs.1.1]) hs.1.2).imp_right fun q =>
    q.trans (mul_le_mul ((le_max_left ..).trans (le_max_right ..)) (pow_le_pow_left₀ ls.le
     (log_le_log (by positivity) (by linarith)) 9) (by positivity) (by positivity))
 · have : c/log (T+3)^9≤d/2 :=
    (div_le_iff₀ (by positivity)).mpr ((min_le_right ..).trans (kL
     (pow_le_pow_left₀ (log_nonneg (by norm_num)) (log_le_log (by norm_num) (by linarith)) 9)
     (by positivity)))
   have m:s∈R:=⟨⟨by linarith[hs.1.1],hs.1.2⟩,abs_le.mp (le_of_not_ge g2)⟩
   exact⟨bx s m,(hB s m).trans (((le_max_right ..).trans (le_max_right ..)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ lT.le)))⟩
private lemma cK {a : ℝ} (ha : 0 < a) : Integrable (fun t:ℝ=>(a^2+t^2)⁻¹)∧∫t:ℝ,(a^2+t^2)⁻¹=π/a:=by
 simp_rw[show ∀t:ℝ,(a^2+t^2)⁻¹=(a^2)⁻¹*(1+(t/a)^2)⁻¹ from fun _=>by
  field_simp]
 rw[integral_const_mul,Measure.integral_comp_div (fun t=>(1+t^2)⁻¹) a,
  integral_univ_inv_one_add_sq]
 exact⟨(integrable_inv_one_add_sq.comp_div ha.ne').const_mul _,by
  simp only[abs_of_pos ha,smul_eq_mul];field_simp⟩
private lemma fy {u t a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ |u|) (h2 : a ≤ |u + 1|) :
 a^2+t^2 ≤ ‖aj u t*(aj u t+1)‖:=by
 have ns {x} (_:a ≤ |x|):a^2+t^2 ≤ ‖aj x t‖ ^ 2:=by
  rw[←normSq_eq_norm_sq,normSq_apply,(cc x t).1,(cc x t).2];nlinarith[sq_abs x]
 rw[norm_mul,show aj u t+1=aj (u+1) t by simp[aj];ring]
 nlinarith[mul_le_mul (ns h1) (ns h2) (by positivity) (sq_nonneg ‖aj u t‖),
  mul_nonneg (norm_nonneg (aj u t)) (norm_nonneg (aj (u+1) t))]
private noncomputable def cQ (x : ℝ) (s : ℂ) : ℂ:=(x:ℂ)^(s+1)/(s*(s+1))
private lemma dH {x c a : ℝ} (hx : 0 < x) (ha : 0 < a) (ac : a ≤ c) :
 Continuous (fun t=>(aj c t*(aj c t+1))⁻¹)∧Continuous (fun t=>cQ x (aj c t)) ∧
 (∀t, ‖(aj c t*(aj c t+1))⁻¹‖ ≤ (a^2+t^2)⁻¹) ∧ (∀t, ‖cQ x (aj c t)‖ ≤ x^(c+1)*(a^2+t^2)⁻¹):=by
 have ci:Continuous fun t=>(aj c t*(aj c t+1))⁻¹ :=
  ((cL c).mul ((cL c).add continuous_const)).inv₀ fun _ =>
   mul_ne_zero (by simpa using dJ (b:=0) (by linarith)) (dJ (by linarith))
 have bi t : ‖(aj c t*(aj c t+1))⁻¹‖ ≤ (a^2+t^2)⁻¹:=(norm_inv _).trans_le
  (inv_anti₀ (by positivity) (fy ha.le (by linarith[le_abs_self c])
   (by linarith[le_abs_self (c+1)])))
 exact⟨ci,(((cL c).add continuous_const).const_cpow (.inl (by simp[hx.ne']))).mul ci,bi,
  fun t=>by simp only[cQ,div_eq_mul_inv,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,
               show (aj c t+1).re=c+1 by simp[aj]];gcongr;exact bi t⟩
private lemma ez {y c : ℝ} (hy : 0 < y) (hc : 0 < c) :
 Integrable (fun t:ℝ=>(y:ℂ)^aj c t/(aj c t*(aj c t+1))) ∧
 ∫t:ℝ,(y:ℂ)^aj c t/(aj c t*(aj c t+1))=2*π*max (0:ℝ) (1-y⁻¹):=by
 obtain⟨ci,_,bi,_⟩:=dH one_pos hc le_rfl
 refine⟨((cK hc).1.const_mul (y^c)).mono' (((cL c).const_cpow (.inl (by simp[hy.ne']))).mul
  ci).aestronglyMeasurable (.of_forall fun t=>by
   rw[div_eq_mul_inv,norm_mul,norm_cpow_eq_rpow_re_of_pos hy,(cc c t).1]
   gcongr;exact bi t), ?_⟩
 let f (u:ℝ):ℂ := ↑(max 0 (1-u))
 have hm {s:ℂ} (hs:0< s.re):HasMellin f s (s*(s+1))⁻¹:=by
  have d0:=hasMellin_one_Ioc hs;have d1:=hasMellin_cpow_Ioc 1 (s:=s) (by simp;linarith)
  have d:=hasMellin_sub d0.1 d1.1
  have fg {u} (hu:0<u):(Ioc (0:ℝ) 1).indicator (fun _=>(1:ℂ)) u -
    (Ioc (0:ℝ) 1).indicator (fun v:ℝ=>(v:ℂ)^(1:ℂ)) u=f u:=by
   by_cases h:u≤1
   · simp[f,indicator_of_mem (mem_Ioc.mpr ⟨hu,h⟩),max_eq_right (sub_nonneg.mpr h)]
   · simp[f,indicator_of_notMem fun m:u∈Ioc 0 1=>h m.2,sub_nonpos.mpr (le_of_not_ge h)]
  have : s≠0:=fun q=>by simp[q] at hs
  have : s+1≠0:=fun q=>by have := congrArg Complex.re q;simp at this;linarith
  exact⟨d.1.congr ((ae_restrict_mem measurableSet_Ioi).mono fun _ u=>by dsimp;rw[fg u]),
   (setIntegral_congr_fun measurableSet_Ioi fun _ u=>by dsimp;rw[fg u]).symm.trans
    (d.2.trans (by rw[d0.2,d1.2];field_simp;ring))⟩
 have mf t:mellin f (aj c t)=(aj c t*(aj c t+1))⁻¹:=(hm (by simp[aj,hc])).2
 have iv:(2*(π:ℂ))⁻¹*∫t,((y⁻¹:ℝ):ℂ)^(-aj c t)*mellin f (aj c t)=f y⁻¹:=by
  simpa[mellinInv,aj] using mellinInv_mellin_eq c f (inv_pos.mpr hy) (hm (by simpa using hc)).1
   (((cK hc).1.mono' ci.aestronglyMeasurable (.of_forall bi)).congr (.of_forall fun t=>(mf
    t).symm))
   (by unfold f;fun_prop)
 have p0:2*(π:ℂ)≠0:=mod_cast (mul_pos two_pos pi_pos).ne'
 simpa[f,←iv,←mul_assoc,mul_inv_cancel₀ p0] using congrArg (2*(π:ℂ) * ·)
  (integral_congr_ae (.of_forall fun t=>by dsimp only;rw[div_eq_mul_inv,mf t,
   inv_cpow _ _ (arg_ofReal_of_nonneg hy.le▸pi_pos.ne),cpow_neg,
    inv_inv]) :
   (∫t,(y:ℂ)^aj c t/(aj c t*(aj c t+1)))=_)
private noncomputable def cf (x : ℝ) : ℝ:=∑n∈Finset.Icc 1 ⌊x⌋₊,Λ n*(x-n)
private lemma dT {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
 (b-a)*psi a≤ cf b-cf a∧cf b-cf a≤(b-a)*psi b:=by
 have hs:=Finset.Icc_subset_Icc_right (a:=1) (Nat.floor_mono ab)
 have hp y:psi y=∑n∈Finset.Icc 1 ⌊y⌋₊,Λ n:=psi_eq_sum_Icc _ ▸
  (sum_subset (Finset.Icc_subset_Icc_left zero_le_one) fun n m h =>
   by simp[show n=0 by rw[Finset.mem_Icc] at m h;omega]).symm
 rw[cf,cf,←sum_sdiff hs,add_comm (∑_∈_ \ _,_),add_sub_right_comm,
  ←sum_sub_distrib,show ∑n∈Finset.Icc 1 ⌊a⌋₊,_=(b-a)*psi a by
   rw[hp,mul_sum];exact sum_congr rfl fun _ _=>by ring]
 refine⟨le_add_of_nonneg_right (sum_nonneg fun n m=>mul_nonneg
  vonMangoldt_nonneg (by linarith[Nat.floor_le (ha.trans ab),
   (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_sdiff.mp m).1).2:(n:ℝ) ≤ ⌊b⌋₊)])),
  (add_le_add_right (sum_le_sum fun n m => ?_) _).trans_eq
   (by rw[hp,hp,mul_sum,mul_sum,add_comm,sum_sdiff hs])⟩
 obtain⟨h1,h2⟩:=Finset.mem_sdiff.mp m;rw[mul_comm (b-a)]
 have an:(⌊a⌋₊ : ℝ)+1≤n:=mod_cast lt_of_not_ge fun q=>h2 (Finset.mem_Icc.mpr
  ⟨(Finset.mem_Icc.mp h1).1,q⟩)
 exact kL (by linarith[Nat.lt_floor_add_one a]) vonMangoldt_nonneg
private lemma fW {x c : ℝ} (hx : 1 < x) (hc : 1 < c) : ((2*π*(cf x-(x-1)^2/2):ℝ):ℂ) =
 ∫t:ℝ, -logDeriv cC (aj c t)*cQ x (aj c t):=by
 have xp:=zero_lt_one.trans hx;have c0:=zero_lt_one.trans hc
 obtain⟨_,ch,_,bh⟩:=dH xp c0 le_rfl;let vf (n:ℕ):ℂ:=Λ n
 let tm (n:ℕ) (t:ℝ):ℂ:=LSeries.term vf (aj c t) n*cQ x (aj c t)
 have tn n:Integrable (tm n)∧∫t,tm n t =
   if n∈Finset.Icc 1 ⌊x⌋₊ then ↑(2*π*(Λ n*(x-n))) else 0:=by
  rcases eq_or_ne n 0 with rfl | hn;· simp[tm]
  have np:(0:ℝ)<n:=mod_cast Nat.pos_of_ne_zero hn;obtain⟨qi,qv⟩:=ez (div_pos xp np)
   c0
  rw[show tm n=fun t => ↑(Λ n*x)*(((x/n:ℝ):ℂ)^aj c t/(aj c t*(aj c t+1)))
   from
   funext fun t=>by
    simp only[tm,vf,cQ,LSeries.term_of_ne_zero hn,show ((x/n:ℝ):ℂ)^aj c t =
     (x:ℂ)^aj c t*((n:ℂ)^aj c t)⁻¹ by rw[div_eq_mul_inv,ofReal_mul,
      mul_cpow_ofReal_nonneg xp.le (by positivity),ofReal_inv,inv_cpow _ _
       (arg_ofReal_of_nonneg np.le▸pi_pos.ne),ofReal_natCast],
     cpow_add _ _ (ofReal_ne_zero.mpr xp.ne'),cpow_one,
     ofReal_mul];ring]
  refine⟨qi.const_mul _, ?_⟩;rw[integral_const_mul,qv,inv_div]
  by_cases h:n ≤ ⌊x⌋₊
  · rw[if_pos (Finset.mem_Icc.mpr ⟨by omega,h⟩),max_eq_right (sub_nonneg.mpr
     ((div_le_one xp).mpr ((Nat.le_floor_iff xp.le).mp h)))];push_cast;field_simp[xp.ne']
  · simp[Finset.mem_Icc,h,max_eq_left (sub_nonpos.mpr ((one_le_div xp).mpr (Nat.lt_of_floor_lt
   (not_le.mp h)).le))]
 have si:Summable fun n=>∫t, ‖tm n t‖ :=
  ((LSeriesSummable_vonMangoldt (s:=c) (by simpa using hc)).norm.mul_right
   (x^(c+1)*(π/c))).of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _) fun n
    => by
   rcases eq_or_ne n 0 with rfl | hn;· simp[tm]
   refine(integral_mono (tn n).1.norm ((cK c0).1.const_mul _) fun t => ?_).trans_eq
    (by rw[integral_const_mul,(cK c0).2,mul_assoc])
   simpa[tm,vf,aj,LSeries.term_of_ne_zero hn,
    norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),mul_assoc] using
    kL (bh t) (norm_nonneg (LSeries.term vf c n))
 have z1 t:aj c t≠1:=fun e=>hc.ne' (by simpa[aj] using congrArg Complex.re e)
 have zn t:=cP (s:=aj c t) (by simp[aj,hc.le])
 obtain⟨i2,e2⟩:Integrable (fun t=>(aj c t-1)⁻¹*cQ x (aj c t)) ∧
   ∫t,(aj c t-1)⁻¹*cQ x (aj c t)=2*π*((x-1)^2/2):=by
  have xn:(x:ℂ)≠0:=mod_cast xp.ne';obtain⟨j1,v1⟩:=ez xp (sub_pos.mpr hc);obtain⟨j2,v2⟩:=ez xp c0
  rw[show (fun t=>(aj c t-1)⁻¹*cQ x (aj c t))=fun t =>
    (x:ℂ)^2/2*((x:ℂ)^aj (c-1) t/(aj (c-1) t*(aj (c-1) t+1))) -
    (x:ℂ)/2*((x:ℂ)^aj c t/(aj c t*(aj c t+1))) from funext fun t=>by
   dsimp[cQ];rw[show aj (c-1) t=aj c t-1 by simp[aj];ring,sub_add_cancel,
    cpow_add _ _ xn,cpow_sub _ _ xn,cpow_one]
   have := sub_ne_zero.mpr (z1 t)
   have : aj c t≠0:=by simpa using dJ (a:=c) (b:=0) (by linarith)
   have : aj c t+1≠0:=dJ (by linarith);field_simp;ring]
  exact⟨(j1.const_mul _).sub (j2.const_mul _),by
   rw[integral_sub (j1.const_mul _) (j2.const_mul _),integral_const_mul,integral_const_mul,
    v1,v2,max_eq_right (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le))];push_cast;field_simp⟩
 have i1:Integrable fun t => -logDeriv riemannZeta (aj c t)*cQ x (aj c t) :=
  ((cK c0).1.const_mul (-(logDeriv riemannZeta c).re*x^(c+1))).mono'
   (((continuous_iff_continuousAt.mpr fun t =>
    (((co.deriv.continuous.continuousAt.div co.continuous.continuousAt (zn t).2).comp
     (cL c).continuousAt).sub (((cL c).sub continuous_const).continuousAt.inv₀
     (sub_ne_zero.mpr (z1 t)))).congr (.of_forall fun u=>by
     dsimp;rw[←logDeriv_apply,dt (z1 u) (zn u).1,add_sub_cancel_left])).neg.mul
     ch).aestronglyMeasurable) (.of_forall fun t=>by
    have ld : ‖logDeriv riemannZeta (aj c t)‖ ≤ -(logDeriv riemannZeta c).re:=by
     simpa[aj] using ej (s:=aj c t) (by simp[aj,hc])
    rw[norm_mul,norm_neg,mul_assoc]
    exact mul_le_mul ld (bh t) (norm_nonneg _) ((norm_nonneg _).trans ld))
 rw[mul_sub,ofReal_sub,show ((2*π*cf x:ℝ):ℂ) =
   ∫t, -logDeriv riemannZeta (aj c t)*cQ x (aj c t) by
  rw[cf,mul_sum,ofReal_sum,sum_congr rfl fun n m=>(if_pos
   m).symm.trans (tn n).2.symm,
   ←(tsum_eq_sum fun n m=>(tn n).2.trans (if_neg m):(∑' n,_)=_),
   integral_tsum_of_summable_integral_norm (fun n=>(tn n).1) si]
  exact integral_congr_ae (.of_forall fun _=>by dsimp only;rw[logDeriv_apply,←neg_div,
   ←LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simp[aj,hc]),LSeries,
   ←tsum_mul_right])];push_cast at e2 ⊢;rw[←e2,←integral_sub i1 i2]
 exact integral_congr_ae (.of_forall fun t=>by dsimp only;rw[dt (z1 t) (zn t).1];ring)
private lemma fX : ∃E:ℝ,1≤E∧∀x:ℝ,exp 2048≤x → |cf x-x^2/2| ≤ E*x^2/log x^8:=by
 obtain⟨a,D,ha0,ha1,hD,hr⟩:=fV;obtain⟨C,hC,hp⟩:=fv
 let B:=(99/(a/512))^99;let W:=6*(2+C)+10240*D
 refine⟨8^8+W*B,by
  dsimp[W];linarith[mul_nonneg (by linarith : 0≤6*(2+C)+10240*D)
   (show 0≤B by positivity)],
  fun x hx => ?_⟩
 have x1:1<x:=(one_lt_exp_iff.mpr (by norm_num)).trans_le hx;have xp:0<x:=by linarith
 have hL:2048≤log x:=log_exp 2048▸log_le_log (exp_pos _) hx;have lp:0<log x:=by
  linarith
 let v:=log x^(11:ℝ)⁻¹;have vp:0<v:=by positivity
 have v11:v^11=log x:=by rw[←rpow_natCast,←rpow_mul lp.le];norm_num
 have hv:2≤v:=le_of_not_gt fun g =>
  (pow_lt_pow_left₀ g vp.le (by norm_num : 11≠0)).not_ge (by rw[v11];norm_num;linarith)
 let T:=exp v;have hT:4≤T:=by
  nlinarith[add_one_le_exp (1:ℝ),exp_le_exp.mpr hv,show exp 1^2=exp 2 by
   rw[←exp_nat_mul];norm_num]
 set M:=log (T+3);have Mb:v≤M∧M≤2*v :=
  ⟨log_exp v▸log_le_log (exp_pos v) (by linarith),(log_le_log (by positivity)
   (by linarith : T+3≤2*T)).trans (by
    rw[log_mul two_ne_zero (exp_pos v).ne',log_exp];linarith[bY.2.1])⟩
 let c:=1+(log x)⁻¹;set u:=1-a/M^9;let Z:=B/log x^8
 have cb:1< c∧c≤2:=⟨by linarith[inv_pos.mpr lp],
  by linarith[inv_le_one_of_one_le₀ (by linarith : 1≤log x)]⟩
 have ub:1/2<u∧u<1 :=
  ⟨by linarith[(div_le_self ha0.le (one_le_pow₀ (n:=9) (by linarith : 1≤M))).trans_lt ha1],
   by linarith[div_pos ha0 (pow_pos (by linarith : 0<M) 9)]⟩
 have zr:=hr T (by linarith)
 have de {w:ℝ} (hw:a/512≤w):v^11*exp (-w*v)≤Z :=
  (kL ((exp_le_exp.mpr (by nlinarith : -w*v ≤ -(a/512)*v)).trans
   ((le_div_iff₀ (pow_pos vp 99)).mpr (mul_comm (v^99) _▸fx 99 (by positivity) vp.le)))
   (by positivity)).trans_eq (by rw[show v^99=v^11*(v^11)^8 by ring,v11,
    mul_div_assoc',
    mul_div_mul_left _ _ lp.ne',Nat.cast_ofNat])
 have xc:x^(c+1)≤3*x^2:=by
  rw[show c+1=2+(log x)⁻¹ by ring,rpow_add xp,rpow_two,rpow_def_of_pos xp,
   mul_inv_cancel₀ lp.ne'];nlinarith[exp_one_lt_d9,sq_nonneg x]
 let F (s:ℂ):ℂ := -logDeriv cC s*cQ x s
 have h0:=integral_boundary_rect_eq_zero_of_differentiableOn F (aj u (-T)) (aj c T)
  fun s hs=>by
   rw[mem_reProdIm,(cc u (-T)).1,(cc c T).1,(cc u (-T)).2,(cc c T).2,
    uIcc_of_le (by linarith),uIcc_of_le (by linarith)] at hs
   exact(((co.deriv.differentiableAt.div co.differentiableAt
    (zr s ⟨⟨hs.1.1,hs.1.2.trans cb.2⟩,hs.2⟩).1).neg).mul
    (((differentiableAt_id.add_const 1).const_cpow (.inl (by simp[xp.ne']))).div
     (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero
     (by rintro rfl;simp at hs;linarith) fun e=>by
      have := congrArg Complex.re e;simp at this;linarith[hs.1.1]))).differentiableWithinAt
 have lc t : ‖logDeriv cC (aj c t)‖ ≤ (2+C)*log x:=by
  have ce:c-1=(log x)⁻¹:=add_sub_cancel_left ..
  rw[dt (fun e=>cb.1.ne' (by simpa[aj] using congrArg Complex.re e))
   (cP (by simp[aj,cb.1.le])).1]
  have b1:=(norm_inv (aj c t-1)).trans_le ((inv_anti₀ (inv_pos.mpr lp)
   (by simpa[aj,ce,abs_of_pos (inv_pos.mpr lp)] using
    abs_re_le_norm (aj c t-1))).trans_eq (inv_inv _))
  have b2:=(ej (s:=aj c t) (by simp[aj,cb.1])).trans
   (by simpa[aj,ce] using hp c cb.1 cb.2)
  exact(norm_add_le ..).trans (by nlinarith)
 let K:=3*(2+C)*x^2*log x;obtain⟨_,ch,_,bh⟩:=dH xp (c:=c) (by linarith)
  le_rfl
 have Fi:Integrable fun t=>F (aj c t):=((cK (by linarith : 0< c)).1.const_mul K).mono'
  (((co.deriv.continuous.comp (cL c)).div (co.continuous.comp (cL c)) fun _ =>
   (cP (by simp[aj,cb.1.le])).2).neg.mul ch).aestronglyMeasurable (.of_forall fun t=>by
   simp only[F,norm_mul,norm_neg]
   exact(mul_le_mul (lc t) ((bh t).trans (kR xc (by positivity)))
    (by positivity) (by positivity)).trans_eq (by dsimp[K];ring))
 have fn {p q:ℝ} (_:p≤ c) (n:q≠0) : ‖cQ x (aj p q)‖ ≤ 3*x^2/q^2:=by
  rw[cQ,norm_div,norm_cpow_eq_rpow_re_of_pos xp,show (aj p q+1).re=p+1 by simp
   [aj]]
  exact div_le_div₀ (by positivity) ((rpow_le_rpow_of_exponent_le x1.le (by linarith)).trans xc)
   (sq_pos_of_ne_zero n) (by simpa using fy le_rfl (abs_nonneg _) (abs_nonneg _))
 have tl (q:ℝ) (hq : |q| = 1) : ‖∫t in Ioi T,F (aj c (q*t))‖ ≤ 3*(2+C)*x^2*Z :=
  (((norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
   (by linarith)).const_mul K) ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht:T<t)=>by
    simp only[F,norm_mul,norm_neg]
    refine(mul_le_mul (lc _) (fn le_rfl (mul_ne_zero (fun e=>by simp[e] at hq) (by linarith)))
     (by positivity) (by positivity)).trans_eq ?_
    rw[mul_pow,←sq_abs q,hq,one_pow,show (-2:ℝ)=(-2:ℤ) by norm_num,rpow_intCast];simp
    ring)).trans_eq (integral_const_mul K _)).trans_eq
   (by rw[integral_Ioi_rpow_of_lt (by norm_num) (by linarith),show (-2:ℝ)+1 = -1 by ring,
    rpow_neg_one];dsimp[K];rw[←v11];ring : _=3*(2+C)*x^2*(v^11*T⁻¹))).trans
   (kL (by simpa[T,←exp_neg] using de (w:=1) (by linarith)) (by
    positivity))
 have m9:M^9≤512*v^9:=(pow_le_pow_left₀ (by linarith) Mb.2 9).trans_eq (by ring)
 have db {p q:ℝ} (_:u≤p) (_:p≤ c) (hq : |q| ≤ T) :
   ‖logDeriv cC (aj p q)‖ ≤ 512*D*v^11 :=
  (zr _ ⟨⟨by simp[aj];linarith,by simp[aj];linarith⟩,
   by simpa[aj] using abs_le.mp hq⟩).2.trans
   (by nlinarith[pow_le_pow_right₀ (by linarith : 1≤v) (by omega : 9≤11)])
 have hz (b:ℝ) (hb : |b| = T) : ‖.I*∫p in u..c,F (aj p b)‖ ≤ 3072*D*x^2*Z:=by
  rw[norm_mul,norm_I,one_mul]
  refine((intervalIntegral.norm_integral_le_of_norm_le_const fun p m=>by
   rw[uIoc_of_le (by linarith)] at m;simp only[F,norm_mul,norm_neg]
   have bn:b≠0:=fun e=>by simp[e] at hb;linarith
   exact(mul_le_mul (db m.1.le m.2 hb.le) (by simpa[←sq_abs b,hb] using fn m.2 bn)
    (by positivity) (by positivity)).trans_eq
    (by ring : _=1536*D*x^2*v^11/T^2)).trans
   (by rw[abs_of_pos (by linarith)];exact(kL (by linarith : c-u≤2)
        (by positivity)).trans_eq (by ring : _=3072*D*x^2*(v^11*(T^2)⁻¹)))).trans
   (kL (show v^11*(T^2)⁻¹≤Z by
    simpa[T,←exp_nat_mul,←exp_neg,neg_mul] using de (w:=2) (by linarith)) (by positivity))
 have xu:x^(u+1)≤x^2*exp (-(a/512)*v):=by
  rw[show u+1=2 + -(a/M^9) by dsimp[u];ring,rpow_add xp,rpow_two,rpow_def_of_pos xp]
  refine kL (exp_le_exp.mpr ?_) (sq_nonneg x)
  rw[mul_neg,neg_mul,neg_le_neg_iff,mul_div_assoc',←v11,
   show a/512*v=v^9*v*a/(512*v^9) by field_simp]
  exact div_le_div₀ (by positivity) (kR (by
   rw[show v^11=v^9*v^2 by ring];nlinarith[pow_pos vp 9]) ha0.le)
   (pow_pos (by linarith) 9) m9
 have gi:=(cK (by norm_num : (0:ℝ)<1/2)).1.const_mul
  (512*D*x^2*v^11*exp (-(a/512)*v))
 have vt : ‖∫t in -T..T,F (aj u t)‖ ≤ 4096*D*x^2*Z:=by
  rw[integral_of_le (by linarith)]
  exact((((norm_integral_le_of_norm_le gi.integrableOn ((ae_restrict_mem measurableSet_Ioc).mono
   fun t ht=>by
    simp only[F,norm_mul,norm_neg]
    exact(mul_le_mul (db le_rfl (by linarith) (abs_le.mpr ⟨ht.1.le,ht.2⟩))
     (((dH xp (by norm_num) ub.1.le).2.2.2 t).trans (kR xu (by
      positivity)))
     (by positivity) (by positivity)).trans_eq (by ring))).trans
   (setIntegral_le_integral gi (.of_forall fun _=>by positivity))).trans_eq
   (by rw[integral_const_mul,(cK (by norm_num)).2];ring :
    _=1024*π*D*x^2*(v^11*exp (-(a/512)*v)))).trans
   (kL (de le_rfl) (by positivity))).trans
   (by nlinarith[pi_le_four,show 0≤D*x^2*Z by positivity])
 rw[(cc u (-T)).1,(cc c T).1,(cc u (-T)).2,(cc c T).2] at h0
 have id0:=congrArg (‖·‖) (fW x1 cb.1)
 rw[norm_real,norm_eq_abs,abs_mul,abs_of_pos (mul_pos two_pos pi_pos),
  ←setIntegral_univ (f:=fun t=>F (aj c t)),←Iic_union_Ioi (a:=T),
  setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi Fi.integrableOn Fi.integrableOn,
  ←Iic_union_Ioc_eq_Iic (by linarith : -T≤T),
  setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc Fi.integrableOn Fi.integrableOn,
  ←integral_of_le (by linarith),show ∫t in -T..T,F (aj c t) =
   (∫t in -T..T,F (aj u t)) + .I*(∫p in u..c,F (aj p (-T))) - .I*∫p in u..c,F (aj p T)
    by
   simp only[aj,smul_eq_mul,ofReal_neg,neg_mul] at h0 ⊢
   exact mul_left_cancel₀ I_ne_zero
    (by rw[mul_sub,mul_add,←mul_assoc,←mul_assoc,I_mul_I];linear_combination h0)]
  at id0
 have t0 : ‖∫t in Iic (-T),F (aj c t)‖ ≤ 3*(2+C)*x^2*Z:=by
  have e:=integral_comp_neg_Iic (-T) fun t=>F (aj c (-t))
  simp only[neg_neg] at e;rw[e];simpa using tl (-1) (by norm_num)
 have Tp:=abs_of_pos (by linarith : 0<T);let R:=W*B*x^2/log x^8
 have nm:=id0.trans_le (((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add t0
  (((norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans (add_le_add (add_le_add vt
   (hz (-T) (by simp[Tp]))) (hz T Tp))))) (by simpa using tl 1 abs_one))).trans_eq
  (by dsimp[Z,R,W];ring : _=R))
 rw[show cf x-x^2/2=cf x-(x-1)^2/2-(x-1/2) by ring]
 exact(abs_sub ..).trans ((add_le_add (by nlinarith[two_le_pi,abs_nonneg (cf x-(x-1)^2 /
  2)] :
  _≤R) ((abs_of_pos (by linarith)).trans_le ((le_div_iff₀ (pow_pos lp 8)).mpr
  (by have := cX 8 x1.le;push_cast at this;nlinarith[pow_pos lp 8]) :
   _≤8^8*x^2/log x^8))).trans_eq (by dsimp[R];ring))
private lemma dG : chebyshevTheta=theta:=funext fun _=>sum_congr (by
 ext;simp only[primesLe,mem_filter,Finset.mem_range,Finset.mem_Ioc,Nat.lt_succ_iff]
 exact⟨fun ⟨a,b⟩=>⟨⟨b.pos,a⟩,b⟩,fun ⟨a,b⟩=>⟨a.2,b⟩⟩) fun _ _=>rfl
private lemma ek (x : ℝ) : 0≤ chebyshevTheta x:=dG▸theta_nonneg x
private lemma en : Monotone chebyshevTheta:=dG▸theta_mono
private lemma eo {x : ℝ} (hx : 0 ≤ x) : chebyshevTheta x≤3/2*x:=
 (dG▸theta_le_log4_mul_x hx).trans (kR
  (by rw[show (4:ℝ)=2*2 by norm_num,log_mul two_ne_zero two_ne_zero];linarith[bY.2.1])
  hx)
private lemma b5 : ∃C:ℝ,1≤C∧∀x:ℝ,2≤x → |chebyshevTheta x-x| ≤ C*x/log x^4:=by
 obtain⟨E,hE,hp⟩:=fX;let C:ℝ:=max (2049^4) (2*10^5+(1+2048*E))
 refine⟨C,(by norm_num : (1:ℝ)≤2049^4).trans (le_max_left ..),fun x hx => ?_⟩
 have xp:0<x:=by linarith
 set L:=log x;have lp:=log_pos (by linarith : 1<x)
 by_cases lg:2*exp 2048≤x
 · have e1:1<exp 2048:=one_lt_exp_iff.mpr (by norm_num)
   have L9:=log_exp 2048▸log_lt_log (by linarith) (by linarith : exp 2048<x)
   let h:=x/L^4;have h0:0<h:=by positivity
   let K:=1024*E*x/L^4
   have hx2:h<x/2:=div_lt_div_of_pos_left xp two_pos
    (by linarith[pow_lt_pow_left₀ (by linarith : (2:ℝ)<L) zero_le_two (by norm_num : 4≠0)])
   have er {y} (hy:exp 2048≤y) (ly:L/2≤log y) (yx:y≤2*x) :
     |cf y-y^2/2| ≤ h*K:=(hp _ hy).trans ((div_le_div₀ (by positivity)
      ((kL (by nlinarith[exp_pos 2048]:y^2≤4*x^2)
       (by linarith)).trans_eq (by ring : _=4*E*x^2)) (by positivity)
      (pow_le_pow_left₀ (by linarith) ly 8)).trans_eq (by dsimp[h,K];ring))
   have b0:=abs_le.mp (er (y:=x) (by linarith) (by linarith) (by linarith))
   have b1:=abs_le.mp (er (y:=x+h) (by linarith)
    ((by linarith : L/2≤L).trans (log_le_log xp (by linarith))) (by linarith))
   have b2:=abs_le.mp (er (y:=x-h) (by linarith) (by
    have q:=log_le_log (by linarith) (by linarith : x/2≤x-h)
    rw[log_div xp.ne' two_ne_zero] at q;linarith[bY.2.1]) (by linarith))
   have d1:=add_sub_cancel_left x h▸(dT xp.le (by linarith : x≤x+h)).1
   have d2:=sub_sub_cancel x h▸(dT (by linarith) (by linarith : x-h≤x)).2
   have pb : |psi x-x| ≤ (1+2048*E)*x/L^4 :=
    (by dsimp[h,K];ring : (1+2048*E)*x/L^4=h+2*K)▸abs_le.mpr
     ⟨by have : h*(x-h/2-2*K)=x^2/2-(x-h)^2/2-2*(h*K):=by ring
         nlinarith,
      by have : h*(x+h/2+2*K)=(x+h)^2/2-x^2/2+2*(h*K):=by ring
         nlinarith⟩
   have h1:=cX 5 (one_le_sqrt.mpr (by linarith : 1≤x))
   rw[log_sqrt xp.le,div_pow,div_le_iff₀ (by positivity)] at h1;norm_num at h1
   rw[show chebyshevTheta x-x = -(psi x-theta x)+(psi x-x)
    by rw[dG];ring]
   exact(abs_add_le ..).trans ((add_le_add ((abs_neg _).trans_le
    ((abs_psi_sub_theta_le_sqrt_mul_log (by linarith)).trans (show _ ≤
     2*10^5*x/L^4 from (le_div_iff₀ (by positivity)).mpr (by
      nlinarith[kL h1 (sqrt_nonneg x),mul_self_sqrt xp.le])))) pb).trans
    (by rw[←add_div,←add_mul];exact kD
         (kR (le_max_right ..) xp.le) (by positivity)))
 · exact(abs_le.mpr ⟨by linarith[ek x],by linarith[eo xp.le]⟩:_≤x).trans
    ((le_div_iff₀ (by positivity)).mpr (mul_comm x C▸kL
     ((pow_le_pow_left₀ lp.le ((log_le_log xp (le_of_not_ge lg)).trans
      (by rw[log_mul two_ne_zero (by positivity),log_exp];linarith[bY.2.1])) 4).trans
      (le_max_left ..)) xp.le))
private lemma eC {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
 primesLe a⊆primesLe b∧primesIoc a b=primesLe b \ primesLe a:=
 ⟨filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono ab))),by
  ext;simp only[primesIoc,primesLe,Finset.mem_sdiff,mem_filter,Finset.mem_range,
   Nat.lt_succ_iff,
   Nat.le_floor_iff (ha.trans ab),Nat.le_floor_iff ha]
  exact⟨fun ⟨u,q,l⟩=>⟨⟨u,q⟩,fun h=>l.not_ge h.1⟩,
   fun ⟨⟨u,q⟩,h⟩=>⟨u,q,lt_of_not_ge (h ⟨·,q⟩)⟩⟩⟩
open Classical in
private lemma eE {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (g g' : ℝ → ℝ)
 (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hc : ContinuousOn g' (Icc a b)) :
 ∑p∈primesIoc a b,log p*g p=chebyshevTheta b*g b-chebyshevTheta a*g a -
 ∫t in a..b,chebyshevTheta t*g' t:=by
 let c (k:ℕ):ℝ:=if k.Prime then log k else 0
 have cs (x:ℝ):∑k∈Finset.Icc 0 ⌊x⌋₊,c k=chebyshevTheta x:=by
  simp only[c,chebyshevTheta,primesLe,←sum_filter]
  exact sum_congr (by ext;simp) fun _ _=>rfl
 have de:EqOn (deriv g) g' (Icc a b):=fun t m=>(hd t m).deriv
 have h:=sum_mul_eq_sub_sub_integral_mul c ha ab (fun t m=>(hd t m).differentiableAt)
  (hc.integrableOn_Icc.congr_fun de.symm measurableSet_Icc)
 rw[show ∑k∈Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,g k*c k=∑p∈primesIoc a b,log p*g p by
   simp only[c,mul_ite,mul_zero,←sum_filter]
   exact sum_congr (by ext;simp[primesIoc,Nat.floor_lt ha,and_comm,and_left_comm])
    fun _ _=>mul_comm ..,cs,cs,(setIntegral_congr_fun measurableSet_Ioc fun _ m=>by
   rw[de ⟨m.1.le,m.2⟩,cs,mul_comm]).trans (integral_of_le ab).symm] at h
 linarith
private lemma ey (a b : ℕ) {c d : ℝ} (hc : 1 < c) :
 ContinuousOn (fun t:ℝ=>(t^a*log t^b)⁻¹) (Icc c d):=fun _ m =>
 have p:=hc.trans_le m.1;have q:=zero_lt_one.trans p
 (((continuousAt_id.pow a).mul ((continuousAt_log q.ne').pow b)).inv₀
  (mul_ne_zero (pow_ne_zero a q.ne') (pow_ne_zero b (log_pos p).ne'))).continuousWithinAt
private lemma fB (k : ℕ) {t : ℝ} (ht : 1 < t) : HasDerivAt (fun u:ℝ=>(u*log u^(k+1))⁻¹)
 (-((log t+(k+1:ℕ))/(t^2*log t^(k+2)))) t:=by
 have tp:=zero_lt_one.trans ht;have lp:=(log_pos ht).ne'
 exact(((hasDerivAt_id t).mul ((hasDerivAt_log tp.ne').pow _)).fun_inv
  (mul_ne_zero tp.ne' (pow_ne_zero _ lp))).congr_deriv (by
   simp only[Pi.mul_apply,id,Pi.pow_apply,Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
   field_simp)
private lemma ew (k : ℕ) {a : ℝ} (ha : 1 < a) : IntegrableOn (fun t=>(t*log t^(k+2))⁻¹) (Ioi a) ∧
 ∫t in Ioi a,(t*log t^(k+2))⁻¹=((k+1:ℕ)*log a^(k+1))⁻¹:=by
 have kp:(0:ℝ)<(k+1:ℕ):=by positivity
 have hd t (ht:t∈Ici a):HasDerivAt (fun u => -((k+1:ℕ)*log u^(k+1))⁻¹)
   (t*log t^(k+2))⁻¹ t:=by
  have tp:=zero_lt_one.trans (ha.trans_le ht);have lp:=(log_pos (ha.trans_le ht)).ne'
  exact((((hasDerivAt_log tp.ne').pow (k+1)).const_mul _).fun_inv
   (mul_ne_zero kp.ne' (pow_ne_zero _ lp))).neg.congr_deriv (by
    simp only[Pi.pow_apply,Nat.add_sub_cancel,pow_succ];field_simp)
 have tl:Tendsto (fun u => -((k+1:ℕ)*log u^(k+1))⁻¹) atTop (nhds 0):=by
  simpa using (tendsto_inv_atTop_zero.comp (((tendsto_pow_atTop k.succ_ne_zero).comp
   tendsto_log_atTop).const_mul_atTop kp)).neg
 have hi:=integrableOn_Ioi_deriv_of_nonneg' hd (fun _ (ht:a<_) =>
  inv_nonneg.mpr (mul_nonneg (by linarith) (pow_nonneg (log_pos (ha.trans ht)).le _))) tl
 exact⟨hi,by simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd hi tl⟩
private lemma fz (k : ℕ) {a b C : ℝ} (ha : 1 < a) (ab : a ≤ b) (hC : 0 ≤ C) {f : ℝ → ℝ}
 (hm : Measurable f) (hb : ∀ t ∈ Ioc a b, |f t| ≤ C * (t * log t ^ (k + 2))⁻¹) :
 IntervalIntegrable f volume a b ∧ |∫t in a..b,f t| ≤ C/((k+1:ℕ)*log a^(k+1)):=by
 obtain⟨di,dv⟩:=ew k ha
 have ae:∀ᵐ t ∂volume.restrict (Ioc a b), ‖f t‖ ≤ C*(t*log t^(k+2))⁻¹ :=
  (ae_restrict_mem measurableSet_Ioc).mono fun t m=>(norm_eq_abs _).trans_le (hb t m)
 refine⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ab).mpr
  (((di.mono_set Ioc_subset_Ioi_self).const_mul C).mono' hm.aestronglyMeasurable ae), ?_⟩
 rw[integral_of_le ab,←norm_eq_abs,div_eq_mul_inv]
 exact((norm_integral_le_of_norm_le ((di.mono_set Ioc_subset_Ioi_self).const_mul C) ae).trans_eq
  (integral_const_mul C _)).trans (kL (dv▸setIntegral_mono_set di
   ((ae_restrict_mem measurableSet_Ioi).mono fun _ (ht:a<_) =>
    inv_nonneg.mpr (mul_nonneg (by linarith) (pow_nonneg (log_pos (ha.trans ht)).le _)))
     (.of_forall fun _ q=>Ioc_subset_Ioi_self q))
     hC)
private lemma fY : ∃a:ℝ,∀x:ℝ,2≤x → |a - ∑p∈primesLe x,(-log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹)| ≤ 512/log x^4:=by
 let cp (p:ℕ):ℝ:=if p.Prime then -log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹ else 0
 have c0 p:0≤ cp p:=by
  dsimp[cp];split_ifs with h;· linarith[log_le_sub_one_of_pos (sub_pos.mpr
   (inv_lt_one_of_one_lt₀ (mod_cast h.one_lt:(1:ℝ)<p)))]
  · rfl
 have tb k {m:ℕ} (_:1≤ m):cp (k+(m+1))≤(k+m:ℝ)⁻¹-(k+1+m:ℝ)⁻¹:=by
  have : (0:ℝ)<k+m:=by positivity
  dsimp[cp];split_ifs
  · have q:=log_le_sub_one_of_pos (by positivity : (0:ℝ)<(k+1+m)/(k+m))
    rw[div_sub_one this.ne',←inv_div,log_inv,show ((k:ℝ)+m)/(k+1+m) =
     1-((k:ℝ)+(m+1:ℕ))⁻¹ by push_cast;field_simp;ring] at q
    rw[show ((k:ℝ)+1+m-(k+m))/(k+m)=((k:ℝ)+m)⁻¹ by ring] at q
    push_cast at q ⊢;rw[show (k:ℝ)+(m+1)=k+1+m by ring] at q ⊢;linarith
  · exact sub_nonneg.mpr (inv_anti₀ this (by linarith))
 have tl {m:ℕ} (_:1≤ m):HasSum (fun k:ℕ=>(k+m:ℝ)⁻¹-(k+1+m:ℝ)⁻¹) (m:ℝ)⁻¹ :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun _=>sub_nonneg.mpr (inv_anti₀ (by positivity)
   (by linarith))) _).mpr (by
   have e n:∑k∈Finset.range n,((k+m:ℝ)⁻¹-(k+1+m:ℝ)⁻¹)=(m:ℝ)⁻¹-(n+m:ℝ)⁻¹
    := by simpa[sub_eq_add_neg,add_comm,add_left_comm] using
     sum_range_sub (fun k:ℕ => -((k:ℝ)+m)⁻¹) n
   simp_rw[e];simpa using tendsto_const_nhds.sub
    (tendsto_inv_atTop_zero.comp
     (tendsto_atTop_add_const_right _ (m:ℝ) tendsto_natCast_atTop_atTop)))
 have cs:Summable cp:=(summable_nat_add_iff 2).mp
  (.of_nonneg_of_le (fun _=>c0 _) (fun k=>tb k le_rfl) (tl le_rfl).summable)
 refine⟨∑' p,cp p,fun x hx => ?_⟩;set M := ⌊x⌋₊;have m1:1≤M:=one_le_two.trans
  (Nat.le_floor hx);have x1:1≤x:=by linarith
 rw[primesLe,sum_filter,show ∑p∈Finset.range (M+1),cp p =
  ∑' p,cp p - ∑' k,cp (k+(M+1)) by linarith[cs.sum_add_tsum_nat_add (M+1)],
  sub_sub_cancel,abs_of_nonneg (tsum_nonneg fun _=>c0 _)]
 exact(((((summable_nat_add_iff _).mpr cs).tsum_le_tsum (fun k=>tb k m1)
  (tl m1).summable).trans_eq (tl m1).tsum_eq).trans (show (M:ℝ)⁻¹≤2/x by
   rw[inv_le_iff_one_le_mul₀' (by positivity),mul_div_assoc',one_le_div (by linarith)]
   linarith[Nat.lt_floor_add_one x,(mod_cast Nat.le_floor hx:(2:ℝ)≤M)])).trans
  ((div_le_div_iff₀ (by linarith) (pow_pos (log_pos (by linarith)) 4)).mpr
   (by have := cX 4 x1;norm_num at this;linarith))
private lemma bT (h_lb : ∀ x : ℝ, 2 ≤ x → (mertensProd x)⁻¹ ≤ 65 * log x) :
 ∃mc Cm C0:ℝ,1/65≤ mc∧1≤Cm ∧ (∀x:ℝ,2≤x→∃q, |q| ≤ Cm/log x^4∧mertensProd x=mc/log x*(1+q)) ∧
 (∀x:ℝ,2≤x → |(∑p∈primesLe x,(1:ℝ)/p)-log (log x)-C0| ≤ Cm/log x^4):=by
 obtain⟨P,P1,hP⟩:=b5;let r t:=chebyshevTheta t-t;let g t:=(t*log t)⁻¹
 let g' t := -((log t+1)/(t^2*log t^2));let K t:=r t*(log t+1)/(t^2*log t ^
  2)
 have cg {x}:ContinuousOn g' (Icc 2 x):=(((continuousOn_log.mono fun _ m =>
  (zero_lt_two.trans_le m.1).ne').add continuousOn_const).mul (ey 2 2 one_lt_two)).neg
 have kb {t} (ht:2≤t) : |K t| ≤ 3*P*(t*log t^5)⁻¹:=by
  have lp:=log_pos (by linarith : 1<t);have : 0<t:=by linarith
  dsimp[K];rw[abs_div,abs_mul,abs_of_pos (by positivity : 0<t^2*log t^2),
   abs_of_pos (by linarith : 0<log t+1)]
  exact(kD (mul_le_mul (hP t ht)
   (by linarith[bY.1.trans_le (log_le_log two_pos ht)]:log t+1≤3*log t)
   (by linarith) (by positivity)) (by positivity)).trans_eq (by field_simp)
 have ki:IntegrableOn K (Ioi 2):=((ew 3 one_lt_two).1.const_mul (3*P)).mono'
  (((en.measurable.sub measurable_id).mul (by fun_prop)).div (by fun_prop)).aestronglyMeasurable
  ((ae_restrict_mem measurableSet_Ioi).mono fun _ (h:2<_)=>kb h.le)
 let C0:=1/2-log (log 2)-r 2/(2*log 2)+∫t in Ioi 2,K t
 have sp x (hx:2≤x) : |(∑p∈primesLe x,(1:ℝ)/p)-log (log x)-C0| ≤
   3*P/log x^4:=by
  have lp:=log_pos (by linarith : 1<x);have lx:=bY.1.trans_le (log_le_log two_pos hx)
  have ab:=eE zero_le_two hx g g' (fun _ m=>by simpa[g,g'] using fB 0 (by linarith[m.1]))
   cg
  have hs:∑p∈primesLe x,(1:ℝ)/p=1/2+∑p∈primesIoc 2 x,log p*g p:=by
   rw[←sum_sdiff (eC zero_le_two hx).1,←(eC zero_le_two hx).2,
    show primesLe 2={2} by
    ext;simp only[primesLe,mem_filter,Finset.mem_range,Finset.mem_singleton,
     Nat.floor_ofNat];exact⟨fun ⟨_,h⟩ =>
     le_antisymm (by omega) h.two_le,fun e=>e.symm▸⟨by omega,Nat.prime_two⟩⟩,
    sum_singleton,Nat.cast_two,add_comm]
   exact congrArg (_ + ·) (sum_congr rfl fun p m=>by
    have := (log_pos (mod_cast (mem_filter.mp m).2.1.one_lt:(1:ℝ)<p)).ne'
    dsimp[g];field_simp)
  have i2:IntervalIntegrable (fun t => -(t*g' t)) volume 2 x :=
   ContinuousOn.intervalIntegrable (by rw[uIcc_of_le hx];exact(continuousOn_id.mul cg).neg)
  have mn:=integral_eq_sub_of_hasDerivAt (f:=fun t=>log (log t)-(log t)⁻¹) (fun t m=>by
    have tp:0<t:=by linarith[(uIcc_of_le hx▸m).1]
    have lt:=log_pos (by linarith[(uIcc_of_le hx▸m).1]:1<t)
    exact(((hasDerivAt_log lt.ne').comp t (hasDerivAt_log tp.ne')).sub
     ((hasDerivAt_log tp.ne').fun_inv lt.ne')).congr_deriv (by dsimp[g'];field_simp;ring)) i2
  obtain⟨di,dv⟩:=ew 3 (by linarith : 1<x)
  have tl : |∫t in Ioi x,K t| ≤ 3/4*(P/log x^4):=norm_eq_abs _ ▸
   ((norm_integral_le_of_norm_le (di.const_mul (3*P)) ((ae_restrict_mem measurableSet_Ioi).mono
    fun _ (h:x<_)=>(norm_eq_abs _).trans_le (kb (hx.trans h.le)))).trans_eq
    (integral_const_mul ..)).trans_eq (by rw[dv];push_cast;ring)
  have rx : |r x/(x*log x)| ≤ 2*(P/log x^4):=by
   have : 0<x*log x:=mul_pos (by linarith) lp;rw[abs_div,abs_of_pos this]
   exact((kD (hP x hx) this.le).trans_eq (by field_simp :
    _=(log x)⁻¹*(P/log x^4))).trans (kR
    ((inv_le_iff_one_le_mul₀' lp).mpr (by linarith)) (by positivity))
  have id1 {y:ℝ} (_:2≤y):chebyshevTheta y*g y=(log y)⁻¹+r y/(y*log y):=by
   have := (log_pos (by linarith : 1<y)).ne';have : y≠0:=by linarith
   dsimp[g,r];field_simp;ring
  rw[show (∑p∈primesLe x,(1:ℝ)/p)-log (log x)-C0=r x/(x*log x) - ∫t in Ioi x,K
   t by
   rw[hs,ab,show ∫t in (2:ℝ)..x,chebyshevTheta t*g' t = -(∫t in (2:ℝ)..x,K t) -
    ∫t in (2:ℝ)..x, -(t*g' t) from intervalIntegral.integral_neg (f:=K) ▸
     (integral_congr fun t m=>by
      have m1:=(uIcc_of_le hx▸m).1;have := log_pos (by linarith : 1<t)
      dsimp[g',K,r];field_simp[show t≠0 by linarith];ring).trans
     (intervalIntegral.integral_sub ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
      (ki.mono_set Ioc_subset_Ioi_self)).neg i2),mn,id1 hx,id1 le_rfl]
   dsimp[C0];rw[←Ioc_union_Ioi_eq_Ioi hx,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (ki.mono_set Ioc_subset_Ioi_self) (ki.mono_set (Ioi_subset_Ioi hx)),
    ←integral_of_le hx];ring]
  rw[show 3*P/log x^4=3*(P/log x^4) by ring]
  exact(abs_sub ..).trans (by linarith[show 0≤P/log x^4 by positivity])
 obtain⟨a,ct⟩:=fY;let S:=C0+a;let mc:=exp (-S);let C1:=3*P+512
 let B:=C1/log 2^4;let Cm:=max 1 (max C1 (2*exp B*C1))
 have pf {x p} (m:p∈primesLe x):0<1-(1:ℝ)/p:=sub_pos.mpr
  ((one_div (p:ℝ)).symm▸inv_lt_one_of_one_lt₀ (mod_cast (mem_filter.mp m).2.one_lt))
 have Pp x:0< mertensProd x:=prod_pos fun _=>pf
 have pa x (hx:2≤x):∃q, |q| ≤ Cm/log x^4∧mertensProd x=mc/log x*(1+q):=by
  let q := -log (mertensProd x)-log (log x)-S
  have hq : |q| ≤ C1/log x^4:=(show q=(∑p∈primesLe x,(1:ℝ)/p-log (log x)-C0) -
    (a - ∑p∈primesLe x,(-log (1-(p:ℝ)⁻¹)-(p:ℝ)⁻¹)) by
   dsimp[q,S];rw[mertensProd,log_prod fun _ m=>(pf m).ne',←sum_neg_distrib,
    sum_sub_distrib]
   simp only[one_div];ring)▸(abs_sub ..).trans ((add_le_add (sp x hx) (ct x hx)).trans_eq (by
    ring))
  refine⟨exp (-q)-1,((show |exp (-q)-1| ≤ 2*exp B * |q| by
   have := one_le_exp (by positivity : 0≤B)
   by_cases h1 : |q| ≤ 1
   · exact(abs_exp_sub_one_le (by simpa)).trans (by rw[abs_neg];nlinarith[abs_nonneg q])
   have : exp (-q)≤exp B:=exp_le_exp.mpr ((neg_le_abs q).trans (hq.trans
    (div_le_div_of_nonneg_left (by positivity) (pow_pos (log_pos one_lt_two) 4)
     (pow_le_pow_left₀ (log_nonneg one_lt_two.le) (log_le_log two_pos hx) 4))))
   nlinarith[abs_sub (exp (-q)) 1,abs_of_pos (exp_pos (-q)),abs_one (α:=ℝ)]).trans
   (kL hq (by positivity))).trans (mul_div_assoc _ C1 _ ▸
    kD
    ((le_max_right ..).trans (le_max_right ..)) (by positivity)),
   by rw[add_sub_cancel,←exp_log (Pp x),show log (mertensProd x) = -S + -log (log x) + -q by
       dsimp[q];ring,exp_add,exp_add,exp_neg (log _),exp_log (log_pos (by linarith))];ring⟩
 exact⟨mc,Cm,C0,ge_of_tendsto (f:=fun x=>mertensProd x*log x)
  (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun x hx
   => by
   obtain⟨q,hq,e⟩:=pa x hx;rw[norm_eq_abs,norm_eq_abs,abs_abs,e,mul_right_comm,
    div_mul_cancel₀ _ (log_pos (by linarith)).ne',show mc*(1+q)-mc=mc*q by ring,
    abs_mul,abs_of_pos (exp_pos _)];exact(mul_div_assoc mc Cm _).symm ▸
     kL hq (exp_pos _).le)
   (by simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop
    (by norm_num : 4≠0)).comp tendsto_log_atTop)).const_mul (mc*Cm))))
  ((eventually_ge_atTop 2).mono fun x hx=>by
   have := h_lb x hx;rw[←one_div,div_le_iff₀ (Pp x)] at this;linarith),
  le_max_left ..,pa,fun x hx=>(sp x hx).trans (kD
   ((by linarith : 3*P≤C1).trans ((le_max_left ..).trans (le_max_right ..))) (by positivity))⟩
private lemma aY {Cm C0 : ℝ}
 (h : ∀ x : ℝ, 2 ≤ x → |(∑ p ∈ primesLe x, (1 : ℝ) / p) - log (log x) - C0| ≤ Cm / log x ^ 4)
 {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
 |(∑p∈primesIoc a b,(1:ℝ)/p)-log (log b/log a)| ≤ 2*Cm/log a^4:=by
 have la:=log_pos (by linarith : 1<a);have lb:=log_pos (by linarith : 1<b)
 have : 0≤Cm:=by linarith[(le_div_iff₀ (pow_pos la 4)).mp ((abs_nonneg _).trans (h a ha))]
 obtain⟨ps,ic⟩:=eC (by linarith) hab.le
 rw[ic,sum_sdiff_eq_sub ps,log_div lb.ne' la.ne',show ∑p∈primesLe b,(1:ℝ)/p -
  ∑p∈primesLe a,(1:ℝ)/p-(log (log b)-log (log a)) =
  (∑p∈primesLe b,(1:ℝ)/p-log (log b)-C0) -
  (∑p∈primesLe a,(1:ℝ)/p-log (log a)-C0) by ring]
 exact(abs_sub ..).trans ((add_le_add ((h b (by linarith)).trans (div_le_div_of_nonneg_left this
  (by positivity) (pow_le_pow_left₀ la.le (log_le_log (by linarith) hab.le) 4)))
  (h a ha)).trans_eq (by ring))
private lemma bz {Cp : ℝ} (h : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ Cp * x / log x ^ 4)
 {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) : |(∑p∈primesIoc a b,log p/p)-log (b/a)| ≤ 4*Cp/log a^3:=by
 have la:=log_pos (by linarith : 1<a);have l2:=bY.1.trans_le (log_le_log two_pos ha)
 have ap:0<a:=by linarith
 let r t:=chebyshevTheta t-t
 have cp:0≤Cp:=nonneg_of_mul_nonneg_left
  (by linarith[(le_div_iff₀ (pow_pos la 4)).mp ((abs_nonneg _).trans (h a ha))]) ap
 have c2:ContinuousOn (fun t => -(t^2)⁻¹) (Icc a b) :=
  (by simpa using ey 2 0 (d:=b) (by linarith):ContinuousOn _ _).neg
 have ab:=eE ap.le hab.le (·⁻¹) _ (fun _ m=>hasDerivAt_inv (by linarith[m.1])) c2
 have ii:IntervalIntegrable (fun t=>t * -(t^2)⁻¹) volume a b :=
  ContinuousOn.intervalIntegrable (by rw[uIcc_of_le hab.le];exact continuousOn_id.mul c2)
 obtain⟨ri,ib⟩:=fz 2 (f:=fun t=>r t/t^2) (by linarith) hab.le cp
  ((en.measurable.sub measurable_id).div (by fun_prop)) fun t m=>by
   have tp:=ap.trans m.1;rw[abs_div,abs_of_pos (sq_pos_of_pos tp)]
   exact(kD (h t (by linarith[m.1])) (sq_nonneg t)).trans_eq
    (by have := tp.ne';field_simp)
 have ed {y} (hy:a≤y) : |r y/y| ≤ 3/2*(Cp/log a^3):=by
  have yp:=ap.trans_le hy;rw[abs_div,abs_of_pos yp]
  exact(((kD (h _ (by linarith)) yp.le).trans_eq (by field_simp)).trans
   (div_le_div_of_nonneg_left cp (by positivity) (pow_le_pow_left₀ la.le (log_le_log ap hy)
    4))).trans (by rw[pow_succ,div_mul_eq_div_div,div_eq_mul_inv,mul_comm]
                   exact kR ((inv_le_iff_one_le_mul₀' la).mpr (by linarith)) (by positivity))
 have ec {y:ℝ} (yp:0<y):chebyshevTheta y/y=1+r y/y:=by
  dsimp[r];field_simp[yp.ne'];ring
 rw[show (∑p∈primesIoc a b,log p/p)-log (b/a) =
   r b/b-r a/a+∫t in a..b,r t/t^2 by
  simp_rw[←div_eq_mul_inv] at ab
  rw[ab,show (∫t in a..b,chebyshevTheta t * -(t^2)⁻¹) = -(∫t in a..b,r t/t^2) +
    ∫t in a..b,t * -(t^2)⁻¹ from
    intervalIntegral.integral_neg (f:=fun t=>r t/t^2) ▸
    (integral_congr fun _ _=>by dsimp[r];ring).trans
    (intervalIntegral.integral_add ri.neg ii),
   integral_eq_sub_of_hasDerivAt (f:=fun t => -log t) (fun t m=>by
    have : t≠0:=by linarith[(uIcc_of_le hab.le▸m).1]
    exact(hasDerivAt_log this).neg.congr_deriv (by field_simp)) ii,
   log_div (by linarith) ap.ne',ec (by linarith),ec ap];ring]
 push_cast at ib
 exact((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)).trans (by
  have e1:Cp/(3*log a^3)=Cp/log a^3/3:=by ring
  have e2:4*Cp/log a^3=4*(Cp/log a^3):=by ring
  linarith[ed hab.le,ed le_rfl,show 0≤Cp/log a^3 by positivity])
private lemma bo {Y W : ℝ} (hY : 3 ≤ Y) (hW : Y < W) :
 (∑p∈primesIoc Y W,1/((p:ℝ)*log p^3))≤5/log Y^3:=by
 have lY:=bY.2.2.1.trans_le (log_le_log (by norm_num) hY)
 have lW:=lY.trans (log_lt_log (by linarith) hW);let g (t:ℝ):=(t*log t^4)⁻¹
 let g' (t:ℝ) := -((log t+4)/(t^2*log t^5))
 have ab:=eE (by linarith) hW.le g g' (fun _ m=>by simpa[g,g'] using fB 3 (by linarith
  [m.1]))
  (((continuousOn_log.mono fun _ m=>ne_of_gt (by linarith[m.1])).add continuousOn_const).mul
   (ey 2 5 (by linarith))).neg
 rw[sum_congr rfl fun p (m:p∈primesIoc Y W)=>show log p*g p=1/(p*log p^3) by
  have := (log_pos (mod_cast (mem_filter.mp m).2.1.one_lt:(1:ℝ)<p)).ne'
  dsimp[g];field_simp] at ab
 have : 0<W:=by linarith
 have h1:chebyshevTheta W*g W≤3/2/log Y^3 :=
  ((kR (eo this.le) (by dsimp[g];positivity)).trans_eq
   (by dsimp[g];field_simp : _=3/2/log W^4)).trans (div_le_div_of_nonneg_left (by
    norm_num)
   (by positivity) (by
    rw[pow_succ];exact(pow_le_pow_left₀ (by linarith) (log_le_log (by linarith) hW.le) 3).trans
     (le_mul_of_one_le_right (by positivity) lW.le)))
 obtain⟨_,h2⟩:=fz 2 (f:=fun t=>chebyshevTheta t*g' t) (by linarith) hW.le (C:=8) (by
  norm_num)
  (en.measurable.mul (by fun_prop)) fun t m=>by
   have tp:0<t:=by linarith[m.1]
   have lt:=lY.trans (log_lt_log (by linarith) m.1)
   dsimp[g'];rw[mul_neg,abs_neg,abs_of_nonneg (mul_nonneg (ek t) (by positivity))]
   exact(mul_le_mul (eo tp.le) (kD (by linarith : log t+4≤5*log t)
    (by positivity)) (by positivity) (by positivity)).trans
    (by rw[show 3/2*t*(5*log t/(t^2*log t^5))=15/2*(t*log t^4)⁻¹ by
     field_simp;ring];gcongr;norm_num)
 push_cast at h2;rw[div_mul_eq_div_div,div_right_comm] at h2
 have : 0≤(log Y^3)⁻¹:=by positivity
 simp only[div_eq_mul_inv _ (log Y^3)] at h1 h2 ⊢
 linarith[mul_nonneg (ek Y) (show 0≤g Y by dsimp[g];positivity),(neg_le_abs _).trans h2]
end
section
open Finset Real
private lemma d6 (n : ℕ) : (27/10:ℝ)^n≤exp n∧exp n≤(68/25)^n:=by
 have a:=sum_le_exp_of_nonneg zero_le_one 5
 have b:=exp_bound (by norm_num : |(1:ℝ)| ≤ 1) (n:=7) (by omega)
 norm_num[sum_range_succ,Nat.factorial] at a b;rw[←mul_one (n:ℝ),exp_nat_mul]
 exact⟨pow_le_pow_left₀ (by norm_num) (by linarith) n,pow_le_pow_left₀ (by positivity) (by
  linarith[abs_le.1 b]) n⟩
private lemma ds : exp 1≤68/25:=by simpa using (d6 1).2
private lemma eg : log 2<7/10:=by
 have := log_lt_log (by norm_num) ((by norm_num : (2:ℝ)^10<(27/10)^7).trans_le (d6
  7).1);rw[log_pow,log_exp] at this;norm_num at this;linarith
private lemma dq : (9:ℝ)<log 10000∧log 10000<10:=⟨(lt_log_iff_exp_lt (by norm_num)).2
 ((d6 9).2.trans_lt (by norm_num)),(log_lt_iff_lt_exp (by norm_num)).2 ((by norm_num :
 (10000:ℝ)<(27/10)^10).trans_le (d6 10).1)⟩
private lemma dZ {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) : x≤y^(1/3:ℝ)↔x^3≤y:=⟨fun h =>
 (pow_le_pow_left₀ a h 3).trans_eq (by rw[←rpow_mul_natCast b];norm_num),fun h=>(by
 rw[←rpow_natCast_mul a];norm_num : (x^3)^(1/3:ℝ)=x)▸rpow_le_rpow (by positivity) h
 (by norm_num)⟩
private lemma f5 {u : ℝ} (h : 9 ≤ u) : 2*u<(u/3).exp:=by
 have a:=sum_le_exp_of_nonneg (by linarith : 0≤u/3) 6;have g:3≤u/3:=by linarith
 norm_num[sum_range_succ,Nat.factorial] at a;have p:=pow_le_pow_left₀ (by norm_num) g 3
 nlinarith[pow_le_pow_left₀ (by norm_num) g 4,mul_nonneg (sub_nonneg.2 p) (sq_nonneg (u/3))]
private lemma cw {α : Type*} {s t : Finset α} {f : α → ℝ} (h : s ⊆ t) (g : ∀ x ∈ t, 0 ≤ f x) : (∑
 x∈s,f x)≤∑x∈t,f x:=sum_le_sum_of_subset_of_nonneg h fun x m _=>g x m
private lemma aU {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a*c≤b*c:=
 kR h p
private lemma bL {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : c*a≤ c*b:=
 kL h p
private lemma d4 {X : ℝ} (h : 0 ≤ X) {C : Finset ℕ} (c : C ⊆ Icc 1 ⌊X⌋₊) : (C.card:ℝ)≤X
 :=(Nat.cast_le.2 ((card_le_card c).trans (by simp))).trans (Nat.floor_le h)
private lemma e6 {X : ℝ} (h : 0 ≤ X) {c d : ℕ} (a : c ∈ Icc 1 ⌊X⌋₊) (b : d ∣ c) : c/d∈Icc 1
 ⌊X/d⌋₊:=let ⟨u,v⟩:=mem_Icc.1 a;let p:=Nat.pos_of_dvd_of_pos b u;mem_Icc.2 ⟨Nat.div_pos
 (Nat.le_of_dvd u b) p,Nat.le_floor ((le_div_iff₀ (mod_cast p)).2 ((mod_cast (Nat.div_mul_cancel
 b).trans_le v:(c/d:ℕ)*(d:ℝ) ≤ ⌊X⌋₊).trans (Nat.floor_le h)))⟩
private lemma fq {d : ℕ} {S T : Finset ℕ} (h : ∀ n ∈ S, d ∣ n ∧ n / d ∈ T) : S.card≤T.card:=
 Finset.card_le_card_of_injOn (· / d) (fun n m=>(h n m).2) fun _ p _ q e=>by
  rw[←Nat.div_mul_cancel (h _ p).1,←Nat.div_mul_cancel (h _ q).1];exact congrArg (· * d) e
private lemma f9 (N : ℕ) : Set.Finite {x:ℝ | ∃A B:Finset ℕ,A⊆Icc 1 N∧B⊆Icc 1 N ∧
 IsProdInj A B∧x=A.card*B.card}:=(((Icc 1 N).powerset ×ˢ (Icc 1
 N).powerset).finite_toSet.image fun z=>(z.1.card:ℝ)*z.2.card).subset
 fun _ ⟨A,B,a,b,_,x⟩=>⟨(A,B),mem_coe.2 (mem_product.2 ⟨mem_powerset.2 a,mem_powerset.2
 b⟩),x.symm⟩
private lemma b7 (N : ℕ) : ∃A B:Finset ℕ,IsAdm N A B∧maxProd N=(A.card:ℝ)*(B.card:ℝ):=
 let ⟨_,_,a,b,i,x⟩:=(f9 N).isCompact.sSup_mem ⟨0,∅,∅,by simp[IsProdInj]⟩
 ⟨_,_,⟨a,b,i⟩,x⟩
private lemma aV {N : ℕ} {A B : Finset ℕ} (h : IsAdm N A B) : (A.card:ℝ)*(B.card:ℝ)≤ maxProd N:=
 le_csSup (f9 N).bddAbove ⟨A,B,h.1,h.2.1,h.2.2,rfl⟩
private lemma bg {W : ℝ} {p : ℕ} : p∈primesLe W↔p.Prime∧(p:ℝ)≤W:=by
 simp only[primesLe,mem_filter,Finset.mem_range_succ_iff,and_comm]
 exact and_congr_right fun q=>Nat.le_floor_iff' q.ne_zero
private lemma dS {x : ℝ} (a : 2 ≤ x) (b : x < 3) : primesLe x={2}:=Finset.ext fun p=>by
 simp only[bg,mem_singleton];exact⟨fun ⟨q,l⟩=>by
  have : p<3:=mod_cast l.trans_lt b;have := q.two_le;omega,fun e=>e▸⟨Nat.prime_two,a⟩⟩
private lemma b4 {Y W : ℝ} {p : ℕ} : p∈primesIoc Y W↔p.Prime∧Y<p∧(p:ℝ)≤W:=by
 simp only[primesIoc,mem_filter,Finset.mem_range_succ_iff]
 exact⟨fun ⟨l,q,g⟩=>⟨q,g,(Nat.le_floor_iff' q.ne_zero).1 l⟩,fun ⟨q,g,l⟩=>⟨Nat.le_floor
  l,q,g⟩⟩
private lemma dm {p : ℕ} (h : p.Prime) : (0:ℝ)<1-1/p:=sub_pos.2 ((div_lt_one (mod_cast
 h.pos)).2 (mod_cast h.one_lt))
private lemma fh (s t : Finset ℕ) (p : ℕ → ℕ → Prop) [∀ a b, Decidable (p a b)] (f : ℕ → ℝ) :
 (∑a∈s,((t.filter (p a)).card:ℝ)*f a)=∑b∈t,∑a∈s with p a b,f a:=by
 simp_rw[card_filter,Nat.cast_sum,sum_mul,Nat.cast_ite,ite_mul,sum_filter]
 simp only[Nat.cast_one,one_mul,Nat.cast_zero,zero_mul];exact sum_comm
open Finset ArithmeticFunction in
private lemma f6 {m : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 m) : (∑n∈S,Real.log n)=∑d∈Ioc 0 m,
 {n∈S | d ∣ n}.card*vonMangoldt d:=by
 rw[fh];refine sum_congr rfl fun n s => ?_;have ⟨a,b⟩:=mem_Icc.1 (h s)
 rw[←vonMangoldt_sum];refine sum_congr (ext fun _ => ?_) fun _ _=>rfl
 simp only[Nat.mem_divisors,mem_filter,mem_Ioc];exact⟨fun ⟨v,_⟩=>⟨⟨Nat.pos_of_dvd_of_pos v
  a,(Nat.le_of_dvd a v).trans b⟩,v⟩,fun ⟨_,v⟩=>⟨v,by omega⟩⟩
private lemma aI {x : ℝ} (hx : 1 ≤ x) : chebyshevTheta x≤2*log 2*x:=by
 rw[chebyshevTheta,primesLe,←Nat.primesLE_eq_filter_range,←
  Chebyshev.theta_eq_sum_primesLE_log,←Chebyshev.theta_eq_theta_coe_floor]
 exact(Chebyshev.theta_le_log4_mul_x (by linarith)).trans_eq (by
  rw[show (4:ℝ)=2^2 by norm_num,log_pow];ring)
private lemma aL {x : ℝ} (hx : 2 ≤ x) : (∑p∈primesLe x,log (p:ℝ)/(p:ℝ))<log x+7/5:=by
 set n := ⌊x⌋₊;have : 2≤n:=Nat.le_floor hx
 rw[show primesLe x=primesLe n by simp[primesLe,n]];let P:=primesLe n
 have a:(n:ℝ)*∑p∈P,log p/p≤(∑p∈P, ↑(n/p)*log p)+chebyshevTheta n:=by
  rw[mul_sum,chebyshevTheta,←sum_add_distrib];refine sum_le_sum fun p h => ?_
  have q:=(bg.1 h).1;rw[←add_one_mul,mul_div_left_comm,mul_comm]
  refine aU ((div_le_iff₀ (mod_cast q.pos)).2 ?_) (log_natCast_nonneg p)
  exact_mod_cast (by linarith[Nat.lt_div_mul_add (a:=n) q.pos]:n≤(n/p+1)*p)
 have b:_≤n*log n:=((sum_congr rfl fun p h=>show
  (n/p:ℕ)*log p=({k∈Ioc 0 n | p ∣ k}.card:ℝ)*ArithmeticFunction.vonMangoldt p by
   rw[Nat.Ioc_filter_dvd_card_eq_div,ArithmeticFunction.vonMangoldt_apply_prime (bg.1 h).1]
  ).trans_le ((cw (s:=P) (t:=Ioc 0 n) (fun _ h=>mem_Ioc.2 ⟨(bg.1 h).1.pos,
   mod_cast (bg.1 h).2⟩) fun _ _=>mul_nonneg (by positivity)
   ArithmeticFunction.vonMangoldt_nonneg).trans_eq
  (f6 fun _ m=>mem_Icc.2 (mem_Ioc.1 m)).symm)).trans ((sum_le_sum (g:=fun _=>Real.log n)
  fun _ h=>log_le_log (mod_cast (mem_Ioc.1 h).1) (mod_cast (mem_Ioc.1 h).2)).trans_eq (by simp))
 have o:(0:ℝ)<n:=by positivity
 nlinarith[aI (x:=n) (mod_cast (by omega)),eg,
  log_le_log o (Nat.floor_le (by linarith))]
private lemma dC (x : ℝ) : 0< mertensProd x:=prod_pos fun _ h=>dm (bg.1 h).1
private lemma aA {x : ℝ} (_hx : 2 ≤ x) : 0< mertensProd x:=dC x
private lemma aB {x : ℝ} (hx : 2 ≤ x) : (mertensProd x)⁻¹≤65*log x:=by
 rw[mertensProd,←prod_inv_distrib];rcases lt_or_ge x 3 with h | h
 · have a:=(lt_log_iff_exp_lt (by norm_num)).2 (ds.trans_lt (by norm_num : _<(2:ℝ)^2))
   rw[dS hx h];rw[log_pow] at a;norm_num at *;linarith[log_le_log zero_lt_two hx]
 set n := ⌊x⌋₊;have hn:3≤n:=Nat.le_floor h;let P (k:ℕ):=primesIoc 2 k
 let S (k:ℕ):=∑p∈P k,log p/p
 let f (k:ℕ):=(∑p∈P k,((p:ℝ)-1)⁻¹)+(k:ℝ)⁻¹-(S k-7/5)/log k-(log k).log
 have l1 {k:ℕ} (m:3≤k):1<log k:=(lt_log_iff_exp_lt (by positivity)).2
  (ds.trans_lt (by linarith[show (3:ℝ)≤k from mod_cast m]))
 have hS {k:ℕ} (m:3≤k):S k-7/5≤log k:=sub_le_iff_le_add.2 ((cw (fun _ i =>
  let q:=b4.1 i;bg.2 ⟨q.1,q.2.2⟩) fun _ _=>by positivity).trans
  (aL (mod_cast (by omega))).le)
 have u:∀k≥3,f k≤2:=Nat.le_induction (by
  have l3:=l1 (k:=3) le_rfl;push_cast at l3
  dsimp only[f,S];rw[show P 3={3} from ext fun _=>by
   simp only[P,b4,mem_singleton];exact⟨fun ⟨_,_,_⟩=>by norm_cast at *;omega,by
    rintro rfl;exact⟨Nat.prime_three,by norm_num⟩⟩];simp only[sum_singleton];push_cast
  rw[sub_div,div_right_comm,div_self (by linarith),one_div,div_eq_mul_inv]
  linarith[log_pos l3,inv_lt_one_of_one_lt₀ l3]) (fun k hk ih=>(le_of_sub_nonpos (by
  have p:=zero_lt_one.trans (l1 hk)
  have q:log k<log ↑(k+1):=log_lt_log (by positivity) (mod_cast k.lt_succ_self)
  have r:=p.trans q;have c:=log_le_sub_one_of_pos (div_pos p r);rw[log_div p.ne' r.ne'] at c
  set v:=S k-7/5;have m:=aU (hS hk) (sub_nonneg.2 (inv_anti₀ p q.le))
  rw[mul_sub (log _),mul_inv_cancel₀ p.ne',←div_eq_mul_inv] at m
  have t:v/log k-v/log ↑(k+1)=v*((log k)⁻¹-(log ↑(k+1))⁻¹):=by ring
  dsimp only[f,v] at t ⊢;simp only[S] at t ⊢
  rw[show P (k+1)=if (k+1).Prime then insert (k+1) (P k) else P k by
   simp only[P,primesIoc,Nat.floor_natCast,range_add_one,filter_insert]
   simp[show (2:ℝ)<k+1 from mod_cast (by omega : 2<k+1)]];split_ifs
  · have ni:k+1∉P k:=fun i=>not_le.2 (mod_cast k.lt_succ_self) (b4.1 i).2.2
    rw[sum_insert ni,sum_insert ni]
    rw[add_sub_assoc (_/_),add_div,div_right_comm (log _),div_self r.ne',one_div]
    linarith[show ((↑(k+1):ℝ)-1)⁻¹=(k:ℝ)⁻¹ by push_cast;ring]
  · linarith[inv_anti₀ (by positivity) (mod_cast k.le_succ:(k:ℝ) ≤ ↑(k+1))])).trans ih)
 have un:=u n hn;rw[show primesLe x=insert 2 (P n) from ext fun _=>by
  simp only[primesLe,P,primesIoc,mem_insert,Nat.floor_natCast,mem_filter,mem_range,
   Nat.ofNat_lt_cast];exact⟨fun ⟨r,q⟩=>(eq_or_lt_of_le q.two_le).imp Eq.symm (⟨r,q, ·⟩),by
   rintro (rfl | ⟨r,q,_⟩);exacts [⟨by omega,Nat.prime_two⟩,⟨r,q⟩]⟩,
  prod_insert (s:=P n) fun i=>(b4.1 i).2.1.false]
 have lx:0<x.log:=log_pos (by linarith);have ln:=zero_lt_one.trans (l1 hn)
 have pr:=((qA (s:=P n) (fun _ m=>inv_nonneg.2 (dm (b4.1 m).1).le) fun p m=>by
  have : (0:ℝ)<p-1:=by linarith[(b4.1 m).2.1]
  exact(by rw[one_sub_div (by linarith),inv_div];field_simp;ring :
   (1-1/(p:ℝ))⁻¹=((p:ℝ)-1)⁻¹+1)▸add_one_le_exp _
  ).trans_eq (exp_sum _ _).symm).trans (exp_le_exp.2 (show _≤x.log.log+3 by
   dsimp only[f] at un;linarith[(div_le_one ln).2 (hS hn),show 0≤(n:ℝ)⁻¹ by positivity,
    log_le_log ln (log_le_log (by positivity) (Nat.floor_le (by linarith):(n:ℝ)≤x))]))
 rw[exp_add,exp_log lx] at pr;have := (d6 3).2;norm_num at *;nlinarith
private lemma cJ {W x : ℝ} {n : ℕ} : n∈smoothLe W x↔(1≤n∧n ≤ ⌊x⌋₊)∧∀p∈n.primeFactors,
 (p:ℝ)≤W:=by simp[smoothLe]
private lemma e8 {Y x y : ℝ} (h : x ≤ y) : smoothLe Y x⊆smoothLe Y y:=fun _ a =>
 let ⟨⟨u,v⟩,w⟩:=cJ.1 a;cJ.2 ⟨⟨u,v.trans (Nat.floor_mono h)⟩,w⟩
private lemma bH {Q : Finset ℕ} {X : ℝ} {n : ℕ} : n∈semigroupLe Q X↔(1≤n∧n ≤ ⌊X⌋₊) ∧
 n.primeFactors⊆Q:=by simp[semigroupLe]
private lemma cI {W x : ℝ} : smoothLe W x⊆semigroupLe (primesLe W) x:=fun _ m =>
 let u:=cJ.1 m;bH.2 ⟨u.1,fun _ p=>bg.2 ⟨(Nat.mem_primeFactors.1 p).1,u.2 _ p⟩⟩
private lemma ft {q : ℝ} (a : 0 ≤ q) (b : q < 1) {n : ℕ} : (∑k∈range n,q^k)≤(1 - q)⁻¹:=by
 rw[geom_sum_eq b.ne,←neg_div_neg_eq,neg_sub,neg_sub,div_eq_mul_inv]
 exact mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (sub_le_self 1 (pow_nonneg a n))
private lemma fk {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {f : ℕ → ℝ} (f1 : f 1 = 1) (f0 : ∀ n, 0 ≤
 f n) (fm : ∀ a b, f (a * b) = f a * f b) (fp : ∀ p ∈ Q, f p < 1) (X : ℝ) : (∑n∈semigroupLe Q X,
 f n)≤∏p∈Q,(1-f p)⁻¹:=by
 induction Q using Finset.induction_on with
 | empty =>
  exact(cw (t:={1}) (fun _ h=>mem_singleton.2 ((Nat.primeFactors_eq_empty.1 (subset_empty.1
   (bH.1 h).2)).resolve_left (Nat.pos_iff_ne_zero.1 (bH.1 h).1.1))) fun _ _=>f0 _).trans
   (by simp[f1])
 | @insert p Q hp ih =>
  have pw k:f (p^k)=f p^k:=by
   induction k with | zero=>exact f1 | succ _ i=>simp[pow_succ,fm,i]
  simp only[mem_insert,forall_eq_or_imp] at hQ fp;rw[prod_insert hp,mul_comm]
  refine(((cw (t:=(semigroupLe Q X ×ˢ range (⌊X⌋₊ + 1)).image fun z=>z.1*p^z.2) (fun n h
   => ?_) fun _ _=>f0 _).trans (sum_image_le_of_nonneg fun _ _=>f0 _)).trans_eq (by
   simp only[sum_product,fm,pw,←mul_sum,←sum_mul])).trans (mul_le_mul (ih hQ.2 fp.2)
   (ft (n := ⌊X⌋₊ + 1) (f0 p) fp.1)
   (sum_nonneg fun _ _=>pow_nonneg (f0 p) _) (prod_nonneg fun q m=>inv_nonneg.2 (by
    linarith[fp.2 q m])))
  have ⟨⟨a,b⟩,c⟩:=bH.1 h;have d:=Nat.ordProj_dvd n p;have v:=Nat.div_dvd_of_dvd d
  have o:n≠0:=by omega
  exact mem_image.2 ⟨(_,_),mem_product.2 ⟨bH.2 ⟨⟨Nat.ordCompl_pos p
   o,(Nat.le_of_dvd a v).trans b⟩,fun _ m=>(mem_insert.1 (c (Nat.primeFactors_mono v o
   m))).resolve_left fun r=>Nat.not_dvd_ordCompl hQ.1 o (r▸(Nat.mem_primeFactors.1 m).2.1)⟩,
   mem_range.2 (Nat.lt_succ_of_le ((Nat.lt_pow_self hQ.1.one_lt).le.trans ((Nat.le_of_dvd a d).trans
   b)))⟩,Nat.div_mul_cancel d⟩
private lemma fd {Q : Finset ℕ} (h : ∀ p ∈ Q, p.Prime) (X : ℝ) : (∑n∈semigroupLe Q X,(n :
 ℝ)⁻¹)≤eulerFactor Q:=by
 simpa only[eulerFactor,one_div] using fk h (by simp) (fun _=>by positivity) (fun _ _=>by
  push_cast;exact mul_inv ..) (fun _ m=>inv_lt_one_of_one_lt₀ (mod_cast (h _ m).one_lt)) X
open Classical in
private lemma fS {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {X : ℝ} (hX : 2 ≤ X) : semigroupCount Q X
 ≤ 7*eulerFactor Q*X/X.log:=by
 let S:=semigroupLe Q X;have o:0<X:=by linarith
 rw[le_div_iff₀ (log_pos (by linarith)),semigroupCount]
 have a:S.card*X.log≤(∑n∈S,X/n)+∑n∈S,log n:=by
  rw[←nsmul_eq_mul,←sum_const,←sum_add_distrib];refine sum_le_sum fun n h => ?_
  have p:(0:ℝ)<n:=mod_cast (bH.1 h).1.1
  linarith[log_div o.ne' p.ne',log_le_sub_one_of_pos (div_pos o p)]
 have b:(∑n∈S,log n)≤∑m∈S,27/5*(X/m):=by
  let g:=ArithmeticFunction.vonMangoldt
  have g0 {k}:0≤g k:=ArithmeticFunction.vonMangoldt_nonneg
  rw[f6 (show S⊆_ from filter_subset _ _)]
  refine(((sum_le_sum (g:=fun d=>((S.filter fun m:ℕ=>d ≤ ⌊X/m⌋₊).card:ℝ)*g d)
   fun d _=>aU (mod_cast fq fun _ m =>
    let ⟨s,u⟩:=mem_filter.1 m;let ⟨w,f⟩:=bH.1 s;let v:=Nat.div_dvd_of_dvd u;
    ⟨u,mem_filter.2 ⟨bH.2 ⟨⟨Nat.pos_of_dvd_of_pos v w.1,(Nat.le_of_dvd w.1 v).trans w.2⟩,
    (Nat.primeFactors_mono v (by omega)).trans f⟩,
     by simpa only[Nat.div_div_self u (by omega)] using (mem_Icc.1 (e6 o.le (mem_Icc.2 w)
      v)).2⟩⟩) g0).trans_eq
   (fh _ S (fun d m=>d ≤ ⌊X/m⌋₊) g)).trans (sum_le_sum fun _ _=>cw (fun _ h=>mem_Ioc.2
   ⟨(mem_Ioc.1 (mem_filter.1 h).1).1,(mem_filter.1 h).2⟩) fun _ _=>g0)).trans (sum_le_sum fun _
   _=>(Chebyshev.psi_le_const_mul_self (by positivity)).trans (aU (by
    rw[show (4:ℝ)=2^2 by norm_num,log_pow];linarith[eg]) (by positivity)))
 simp only[div_eq_mul_inv,←mul_sum,←mul_assoc] at a b
 linarith[bL (fd hQ X) o.le,show 0≤X*∑m∈S,(m:ℝ)⁻¹ by positivity]
open Classical in
private noncomputable def dw (W : ℝ) (N : ℕ) (C : Finset ℕ) : Finset ℕ:={q∈primesIoc W N | ∃c
 ∈ C,q ∣ c}
open Classical in
private noncomputable def cD (X : ℝ) (C : Finset ℕ) : Finset ℕ:={i∈Icc 1 ⌊X⌋₊ | ∃c ∈
 C,i ∣ c}
open Classical in
private lemma eb {N : ℕ} {C : Finset ℕ} (h : C ⊆ Icc 1 N) : (C.card:ℝ)≤(cD N C).card:=
 mod_cast card_le_card fun x m=>mem_filter.2 ⟨by simpa using h m,x,m,dvd_rfl⟩
open Classical in
private lemma e7 {N : ℕ} (hN : 2 ≤ N) {W X Z : ℝ} (w : W ≤ N) (x : 2 ≤ X) (z : 2 ≤ Z) {A B :
 Finset ℕ} (a : IsAdm N A B) (s : IsPrimeSep W A B) : ((cD X A).card:ℝ)*(cD Z B).card≤3185
 * (mertensProd W)⁻¹*X*Z*log N/(X.log*Z.log):=by
 let Q:=dw W N;let v:=(mertensProd W)⁻¹;have ev:eulerFactor (primesLe W)=v:=by
  rw[eulerFactor,prod_inv_distrib,←mertensProd]
 have dj C:Disjoint (primesLe W) (Q C):=disjoint_left.2 fun _ i j =>
  (b4.1 (mem_filter.1 j).1).2.1.not_ge (bg.1 i).2
 have cs {R:ℝ} {C} (r:2≤R) (c:C⊆Icc 1 N):((cD R C).card:ℝ)≤7*v *
  eulerFactor (Q C)*R/R.log:=((Nat.cast_le.2 (card_le_card (fun _ m =>
  let ⟨u,b,j,k⟩:=mem_filter.1 m;bH.2 ⟨mem_Icc.1 u,
  fun p h=>let ⟨q,e,_⟩:=Nat.mem_primeFactors.1 h;let t:=e.trans k;if g:(p:ℝ)≤W
   then mem_union_left _ (bg.2 ⟨q,g⟩) else mem_union_right _ (mem_filter.2 ⟨b4.2 ⟨q,
   not_le.1 g,mod_cast let z:=mem_Icc.1 (c j);(Nat.le_of_dvd z.1 t).trans z.2⟩,b,j,
   t⟩)⟩:cD R C⊆semigroupLe (primesLe W∪Q C) R))).trans
   (fS (fun _ h=>(mem_union.1 h).elim (fun k=>(bg.1 k).1) fun k =>
   (b4.1 (mem_filter.1 k).1).1) r)).trans_eq (by
   simp only[eulerFactor,Q,dw] at dj ev ⊢;rw[prod_union (dj C),ev];ring)
 have sb:primesLe W∪(Q A∪Q B)⊆primesLe N:=fun _ h=>(mem_union.1 h).elim
  (fun m=>bg.2 ⟨(bg.1 m).1,(bg.1 m).2.trans w⟩) fun m =>
   let r:=b4.1 (union_subset (filter_subset _ _) (filter_subset _ _) m);bg.2 ⟨r.1,r.2.2⟩
 have eu:v*(eulerFactor (Q A)*eulerFactor (Q B))≤_:=((show _ =
  ∏p∈primesLe W∪(Q A∪Q B),(1-1/(p:ℝ))⁻¹ by
   simp only[eulerFactor] at ev ⊢;rw[←ev,←prod_union (show Disjoint (Q A) (Q B) from
    disjoint_left.2 fun q i j=>let ⟨m,e⟩:=mem_filter.1 i;let ⟨_,c,k,d⟩:=mem_filter.1 j;
    s q (b4.1 m).1 (b4.1 m).2.1 e c k d),←prod_union (disjoint_union_right.2
    ⟨dj A,dj B⟩)]).trans_le (show _≤∏p∈primesLe N,(1-1/(p:ℝ))⁻¹ by
   rw[←prod_sdiff sb];exact le_mul_of_one_le_left (prod_nonneg fun _ i=>inv_nonneg.2
    (dm (bg.1 (sb i)).1).le) (qD fun _ i=>(one_le_inv₀ (dm (bg.1
    (mem_sdiff.1 i).1).1)).2 (sub_le_self 1 (by positivity))))).trans
  (by simpa only[mertensProd,prod_inv_distrib] using aB (x:=N) (mod_cast hN))
 have := dC W;have := log_pos (by linarith : 1<X);have := log_pos (by linarith : 1<Z)
 have : 0<eulerFactor (Q A):=prod_pos fun _ h=>inv_pos.2 (dm (b4.1 (mem_filter.1 h).1).1)
 exact(((mul_le_mul (cs x a.1) (cs z a.2.1) (by positivity) (by positivity)).trans_eq (by
  ring)).trans (bL eu (by positivity : 0≤49*v*X*Z/(X.log*Z.log)))).trans_eq (by ring)
open Classical in
private lemma dE (Y : ℝ) {N c : ℕ} (h : c ∈ Icc 1 N) : smoothPart Y c ∣ c∧(∀x:ℝ,(smoothPart
 Y c:ℝ)≤x→ smoothPart Y c∈smoothLe Y x)∧∀q∈(c/smoothPart Y c).primeFactors,q ∈
 primesIoc Y N∧q ∣ c:=by
 have ⟨a,b⟩:=mem_Icc.1 h;let g p:=p^c.factorization p
 have f {S} (u:S⊆c.primeFactors):(∏p∈S,g p).primeFactors⊆S:=fun _ m=>by
  have ⟨q,v,_⟩:=Nat.mem_primeFactors.1 m;have ⟨_,k,w⟩:=q.prime.exists_mem_finset_dvd v
  exact((Nat.mem_primeFactors.1 (u k)).1.dvd_iff_eq q.ne_one).1 (q.dvd_of_dvd_pow w)▸k
 have e:smoothPart Y c*∏p∈c.primeFactors.filter (fun p:ℕ=>¬(p:ℝ)≤Y),g p=c :=
  (prod_filter_mul_prod_filter_not c.primeFactors (fun p:ℕ=>(p:ℝ)≤Y) _).trans
  (Nat.prod_factorization_pow_eq_self (by omega))
 have d:smoothPart Y c ∣ c:=⟨_,e.symm⟩;have o:=Nat.pos_of_dvd_of_pos d a
 refine⟨d,fun _ x=>cJ.2 ⟨⟨o,Nat.le_floor x⟩,fun _ m=>(mem_filter.1 (f (filter_subset _ _)
  m)).2⟩,fun _ m => ?_⟩
 rw[Nat.eq_of_mul_eq_mul_left o ((Nat.mul_div_cancel' d).trans e.symm)] at m
 have ⟨i,j⟩:=mem_filter.1 (f (filter_subset _ _) m);have ⟨q,v,_⟩:=Nat.mem_primeFactors.1 i
 exact⟨b4.2 ⟨q,not_le.1 j,mod_cast (Nat.le_of_dvd a v).trans b⟩,v⟩
private lemma dF {N : ℕ} {A B C D : Finset ℕ} (u : C ⊆ A) (v : D ⊆ B) (a : IsAdm N A B) : IsAdm N
 C D:=⟨u.trans a.1,v.trans a.2.1,fun _ p _ q _ r _ s=>a.2.2 _ (u p) _ (v q) _ (u r) _ (v s)⟩
open Classical in
private lemma f7 {N : ℕ} {A B : Finset ℕ} (ad : IsAdm N A B) {G : ℝ} (hG : 0 < G) : ({z∈A ×ˢ B |
 G<(z.1.gcd z.2:ℝ)}.card:ℝ)≤(cD (N/G) A).card*(cD (N/G) B).card:=by
 let S:=cD (N/G);have w {C} {c g} (h:C⊆Icc 1 N) (i:c∈C) (d:g ∣ c) (_:G<g) :
  c/g∈S C:=mem_filter.2 ⟨Icc_subset_Icc_right (Nat.floor_mono (by gcongr))
  (e6 N.cast_nonneg (by simpa using h i) d),_,i,Nat.div_dvd_of_dvd d⟩
 refine mod_cast card_product (S A) (S B)▸card_le_card_of_injOn
  (fun z:ℕ×ℕ=>(z.1/z.1.gcd z.2,z.2/z.1.gcd z.2)) (fun _ m =>
   let ⟨q,g⟩:=mem_filter.1 m;let ⟨a,b⟩:=mem_product.1 q;
   mem_product.2 ⟨w ad.1 a (Nat.gcd_dvd_left ..) g,w ad.2.1 b (Nat.gcd_dvd_right
  ..) g⟩) fun ⟨a,b⟩ m ⟨c,d⟩ n e => ?_
 have ⟨p,q⟩:=mem_product.1 (mem_filter.1 m).1;have ⟨r,s⟩:=mem_product.1 (mem_filter.1 n).1
 have i:=(Prod.mk.inj e).1▸Nat.div_mul_cancel (a.gcd_dvd_left b)
 have j:=(Prod.mk.inj e).2▸Nat.div_mul_cancel (a.gcd_dvd_right b)
 exact let ⟨x,y⟩:=ad.2.2 a p d s c r b q (by
  nlinarith[Nat.div_mul_cancel (c.gcd_dvd_left d),Nat.div_mul_cancel (c.gcd_dvd_right d)])
  Prod.ext x y.symm
open Classical in
private lemma fR {N : ℕ} {A B : Finset ℕ} (ad : IsAdm N A B) {P W : ℝ} (hP : 1 ≤ P) : (∑p ∈
 primesIoc P W,({a∈A | p ∣ a}.card:ℝ)*{b∈B | p ∣ b}.card)≤∑k∈Icc 1 N,({z∈A ×ˢ B | P
 ^ k<(z.1.gcd z.2:ℝ)}.card:ℝ):=by
 norm_cast;simp_rw[show ∀p,{a∈A | p ∣ a}.card*{b∈B | p ∣ b}.card=∑z∈A ×ˢ B,
  ite (p ∣ z.1.gcd z.2) 1 0 from fun _=>by
   rw[←card_product,←card_filter];congr 1;ext ⟨_,_⟩
   simp[Nat.dvd_gcd_iff,and_and_and_comm],sum_comm (s:=primesIoc P W),
  card_filter,sum_comm (s:=Icc 1 N),←card_filter];refine sum_le_sum fun ⟨a,b⟩ z => ?_
 have ⟨u,v⟩:=mem_Icc.1 (ad.1 (mem_product.1 z).1);set J:={p∈primesIoc P W | p ∣ a.gcd b}
 have g:=a.gcd_dvd_left b;have o:=Nat.pos_of_dvd_of_pos g u
 rw[show J.card=(Icc 1 J.card).card by simp];refine card_le_card fun k h => ?_
 have ⟨i,j⟩:=mem_Icc.1 h;have q {p} (m:p∈J):=b4.1 (mem_filter.1 m).1
 exact mem_filter.2 ⟨mem_Icc.2 ⟨i,j.trans ((card_le_card fun _ m=>mem_Icc.2 ⟨(q m).1.pos,
  (Nat.le_of_dvd o (mem_filter.1 m).2).trans ((Nat.le_of_dvd u g).trans v)⟩).trans (by simp))⟩,
  ((pow_le_pow_right₀ hP j).trans_lt (prod_const P (s:=J)▸qF
  (fun _ _=>by linarith) (fun _ m=>(q m).2.1) (card_pos.1 (i.trans j)))).trans_le (by
   rw[←Nat.cast_prod];exact mod_cast Nat.le_of_dvd o (prod_primes_dvd _ (fun _ m =>
    (q m).1.prime) fun _ m=>(mem_filter.1 m).2))⟩
private lemma fo {Q : ℝ} (h : 2 ≤ Q) (N : ℕ) : (∑k∈Icc 1 N,Q⁻¹^k)≤2/Q:=by
 have := inv_anti₀ zero_lt_two h
 rw[←Ico_add_one_right_eq_Icc,←sum_Ico_add' _ 0 N 1,Nat.Ico_zero_eq_range]
 simp_rw[pow_succ,←sum_mul,div_eq_mul_inv];gcongr
 exact(ft (by positivity) (by linarith)).trans (by simpa using inv_anti₀ (by norm_num) (by
  linarith : (2:ℝ)⁻¹≤1-Q⁻¹))
private lemma dx {N : ℕ} (h : ⌈exp 11000⌉₊ ≤ N) : 11000≤log N∧16≤N∧(log N)^7≤ sqrt N:=
 by
 have e:exp 11000≤N:=(Nat.le_ceil _).trans (mod_cast h)
 have o:(16:ℝ)<N:=((add_one_le_exp 11000).trans_lt' (by norm_num)).trans_le e
 have u:=(le_log_iff_exp_le (by linarith)).2 e
 let q:=(N:ℝ)^(1/16:ℝ);have : (16:ℝ)^7≤q:=by
  dsimp only[q];rw[rpow_def_of_pos (by linarith)]
  exact((by norm_num : (16:ℝ)^7≤(27/10)^20).trans
   (d6 20).1).trans (exp_le_exp.2 (by linarith))
 exact⟨u,mod_cast o.le,((pow_le_pow_left₀ (by positivity) (log_le_rpow_div N.cast_nonneg
  (by norm_num : (0:ℝ)<1/16)) 7).trans (show _≤q*q^7 by
   rw[div_eq_inv_mul,mul_pow,show (1/16:ℝ)⁻¹=16 by norm_num];gcongr)).trans_eq (by
  rw[←rpow_mul_natCast N.cast_nonneg,←rpow_add (by linarith),sqrt_eq_rpow];norm_num)⟩
open Classical in
private lemma fT {N : ℕ} (hN : ⌈exp 11000⌉₊ ≤ N) {W P : ℝ} (hW : 3 ≤ W) (Wu : W ≤ (log N) ^ 3 ∨ W
 = N) (hP : 2 ≤ P) (PW : P ≤ W) {A B : Finset ℕ} (ad : IsAdm N A B) (hs : IsPrimeSep W A B) : (∑p ∈
 primesIoc P W,({a∈A | p ∣ a}.card:ℝ)*{b∈B | p ∣ b}.card)≤1657000*W.log*N^2 / log N/P^2:=by
 have ⟨u,_,u7⟩:=dx hN;set L:=log (N:ℝ);have o:(0:ℝ)<N:=by positivity
 have lW:1≤W.log:=(le_log_iff_exp_le (by linarith)).2 (ds.trans (by linarith))
 set K:=W.log*N^2/L;have wN:W≤N:=Wu.elim (fun _=>by
  nlinarith[sq_sqrt o.le,(pow_le_pow_right₀ (by linarith) (by omega):L^3≤L^7).trans u7])
  le_of_eq
 refine((fR ad (by linarith)).trans ((sum_le_sum (g:=fun k=>828100*K*(P^2)⁻¹^k+K /
  P^2*P⁻¹^k) fun k _ => ?_).trans_eq (by rw[sum_add_distrib,←mul_sum,←mul_sum]))).trans
  ?_
 · set G:=P^k;by_cases p:G≤ sqrt N
   · set X:=(N:ℝ)/G;have m:sqrt N≤X:=(le_div_iff₀ (by positivity)).2 (by
      nlinarith[sq_sqrt o.le,sqrt_nonneg N])
     have := (log_sqrt o.le).symm.trans_le (log_le_log (by positivity) m)
     have := aB (by linarith : 2≤W);have : 0<X.log:=by linarith
     have x2:=(le_sqrt_of_sq_le (show (2:ℝ)^2≤N by norm_num;omega)).trans m
     exact le_add_of_le_of_nonneg (((f7 ad (by positivity)).trans (e7 (by omega) wN x2 x2
      ad hs)).trans ((by gcongr : _≤3185*(65*W.log)*X*X*L/(L/2*(L/2))).trans_eq
      (by simp only[K,X,G,inv_pow,←pow_mul,mul_comm 2 k];field_simp;ring))) (by positivity)
   · have ob:=(f7 ad (G:=G) (by positivity)).trans ((mul_le_mul (d4 (by positivity)
     (filter_subset _ _)) (d4 (by positivity) (filter_subset _ _)) (by positivity) (by
     positivity)).trans_eq (by ring : _=(N:ℝ)^2/G^2));rcases Wu with wu | rfl
     · have : P^2*L≤G:=(by nlinarith[pow_le_pow_left₀ (by linarith) (PW.trans wu) 2]
       : _≤L^7).trans (u7.trans (not_le.1 p).le)
       exact le_add_of_nonneg_of_le (by positivity) ((ob.trans (by
        rw[sq G];gcongr : _≤(N :
        ℝ)^2/(P^2*L*G))).trans ((le_mul_of_one_le_left (by positivity) lW).trans_eq
        (by simp only[K,G,inv_pow];ring)))
     · rw[show K=N^2 from mul_div_cancel_left₀ _ (by linarith)]
       refine le_add_of_le_of_nonneg (ob.trans ?_) (by positivity)
       rw[div_eq_mul_inv,show (G^2)⁻¹=(P^2)⁻¹^k by
        simp only[G,inv_pow,←pow_mul,mul_comm]]
       linarith[show 0≤(N:ℝ)^2*(P^2)⁻¹^k by positivity]
 · have : 0≤K/P^2:=by positivity
   have := (fo hP N).trans (div_le_one_of_le₀ hP (by linarith))
   rw[show 1657000*W.log*(N:ℝ)^2/L/P^2=1657000*(K/P^2) by ring]
   nlinarith[bL (fo (Q:=P^2) (by nlinarith) N) (by positivity : 0≤828100*K),
    show 828100*K*(2/P^2)=1656200*(K/P^2) by ring]
private noncomputable def bA (N : ℕ) (A B : Finset ℕ) : ℝ:=(A.card:ℝ)*B.card*log N /
 N^2
open Classical in
private lemma f8 {Y : ℝ} (hY : 10000 ≤ Y) {N : ℕ} (hN : max ⌈exp 11000⌉₊ ⌈exp (Y ^ (1 / 3 : ℝ))⌉₊
 ≤ N) {A B : Finset ℕ} (ad : IsAdm N A B) : ∃H I,H⊆A∧I⊆B∧IsPrimeSep Y H I∧(bA N A
 B).sqrt-(bA N H I).sqrt≤24000/(Y^(1/3:ℝ)*Y.log.sqrt):=by
 have n1:=(le_max_left ..).trans hN;have ⟨hu,_,_⟩:=dx n1
 have lY:0<Y.log:=log_pos (by linarith);have o:(0:ℝ)<N:=by positivity
 let d (C:Finset ℕ) p:={c∈C | p ∣ c}.card
 have pl {p} {C D:Finset ℕ} (h:(d C p:ℝ)*D.card≤d D p*C.card):∃E⊆C,(∀a∈E,¬p ∣
  a)∧((C.card:ℝ)*D.card).sqrt-((E.card:ℝ)*D.card).sqrt≤((d C p:ℝ)*d D p).sqrt :=
  ⟨{c∈C | ¬p ∣ c},filter_subset _ _,fun _ m=>(mem_filter.1 m).2,by
   set x:=(d C p:ℝ);set a:=(C.card:ℝ);set b:=(D.card:ℝ)
   set c:=({c∈C | ¬p ∣ c}.card:ℝ);have e:x+c=a:=by
    dsimp only[x,c,a];exact_mod_cast card_filter_add_card_filter_not (s:=C) (p ∣ ·)
   set q:=(a*b).sqrt;set r:=(c*b).sqrt;by_cases q0:0<q
   · have : x*b≤(x*d D p).sqrt*q:=le_of_sq_le_sq (by
      dsimp only[q];rw[←sqrt_mul (by positivity),sq_sqrt (by positivity)]
      nlinarith[bL h (by positivity : 0≤x*b)]) (by positivity)
     exact le_of_mul_le_mul_right (by
      linarith[mul_nonneg (sub_nonneg.2 (sqrt_le_sqrt (aU (by
       linarith[show 0≤x by positivity]) (by positivity)):r≤q)) (sqrt_nonneg _:0≤ r),
       show (q-r)*q+(q-r)*r=x*b by
        dsimp only[q,r];rw[sub_mul,sub_mul,←sq,←sq,sq_sqrt (by positivity),
         sq_sqrt (by positivity),←e];ring]) q0
   · linarith[sqrt_nonneg (a*b),sqrt_nonneg (x*d D p),sqrt_nonneg (c*b)]⟩
 have st (J C D:Finset ℕ):∃E F,E⊆C∧F⊆D∧(∀p∈J,∀a∈E,p ∣ a→∀b∈F,¬p ∣ b)
  ∧ ((C.card:ℝ)*D.card).sqrt-((E.card:ℝ)*F.card).sqrt≤∑p∈J,((d C p:ℝ)*d D
  p).sqrt:=by
  induction J using Finset.induction_on with
  | empty=>exact⟨C,D,le_rfl,le_rfl,by simp,by simp⟩
  | @insert p _ hp ih =>
   have ⟨E,F,u,v,sp,bd⟩:=ih;rw[sum_insert hp]
   have f {X Z} (w:X⊆Z):(d X p:ℝ)≤d Z p:=mod_cast card_le_card (filter_subset_filter _
    w);have := sqrt_le_sqrt (mul_le_mul (f u) (f v) (by positivity) (by positivity))
   rcases le_total ((d E p:ℝ)*F.card) (d F p*E.card) with c | c
   · have ⟨G,g,m,l⟩:=pl c;exact⟨G,F,g.trans u,v,(forall_mem_insert ..).2
     ⟨fun _ i x _ _ _=>m _ i x,fun q i _ j=>sp q i _ (g j)⟩,by linarith⟩
   · have ⟨G,g,m,l⟩:=pl c
     rw[mul_comm (F.card:ℝ),mul_comm (G.card:ℝ),mul_comm (d F p:ℝ)] at l
     exact⟨E,G,u,g.trans v,(forall_mem_insert ..).2 ⟨fun _ _ _=>m,fun q i a j x _ k =>
      sp q i a j x _ (g k)⟩,by linarith⟩
 set y:=Y^(1/3:ℝ);let r (u:ℝ):=(u*Y.log.sqrt)⁻¹
 have y3:y^3=Y:=by rw[←rpow_mul_natCast (by linarith : 0≤Y)];norm_num
 have l0:0<log (N:ℝ):=by linarith
 let sN:=(log (N:ℝ)).sqrt/N;have s0:0< sN:=by positivity
 have sr {u:ℝ} (_:0<u):(u/(u^3*Y.log)).sqrt=r u:=(sqrt_eq_iff_eq_sq (by
  positivity) (by positivity)).2 (by simp only[r,inv_pow,mul_pow,sq_sqrt lY.le];field_simp)
 have w8 {W:ℝ} (w:0<W) (h:9≤W.log):8*W.log^3<W:=by
  have p:=pow_lt_pow_left₀ (f5 h) (by linarith) (by omega : 3≠0);rw[mul_pow,←exp_nat_mul]
   at p;push_cast at p;rw[mul_div_cancel₀ _ (by norm_num),exp_log w] at p;linarith
 have ch k:∀ {W:ℝ}, ⌊W⌋₊ = k→Y<W→W≤(log N)^3∨W=N→∀ {C E},IsAdm N C E →
  IsPrimeSep W C E→∃H I,H⊆C∧I⊆E∧IsPrimeSep Y H I∧(bA N C E).sqrt-(bA N H
  I).sqrt≤8000*if W.log^3≤Y then r y else 3*r y-r W.log:=by
  induction k using Nat.strong_induction_on with | h k ih => ?_
  rintro W rfl yW Wu C E a s;have lW:=dq.1.trans (log_lt_log (by norm_num) (by linarith))
  set U:=W.log^3;set M:=max Y U;have := w8 (by linarith) lW.le
  have : Y≤M:=le_max_left Y U
  have dy j:∀ {P}, ⌊W/P⌋₊ = j→M≤P→(∑p∈primesIoc P W,((d C p:ℝ)*d E p).sqrt)*sN ≤
   8000*(W.log/(P*Y.log)).sqrt:=by
   induction j using Nat.strong_induction_on with | h j ij => ?_
   rintro P rfl hP;rcases le_or_gt W P with w | w
   · rw[sum_eq_zero fun _ m=>((b4.1 m).2.1.not_ge ((b4.1 m).2.2.trans w)).elim,zero_mul]
     positivity
   set q:=W.log/(P*Y.log);let b (p:ℕ):=(p:ℝ)≤2*P;set I:=(primesIoc P W).filter b
   rw[←sum_filter_add_sum_filter_not (primesIoc P W) b,add_mul];have : 0<W.log:=by linarith
   have : 0<P:=by linarith
   have hc:(I.card:ℝ)≤3*P/Y.log:=(le_div_iff₀ lY).2 (by
    have := (card_nsmul_le_sum I (fun p:ℕ=>log p) Y.log fun _ h=>log_le_log (by linarith) (by
     linarith[(b4.1 (mem_filter.1 h).1).2.1])).trans (cw (fun _ h =>
     bg.2 ⟨(b4.1 (mem_filter.1 h).1).1,(mem_filter.1 h).2⟩) fun _ _=>log_natCast_nonneg _)
    rw[nsmul_eq_mul,←chebyshevTheta] at this
    nlinarith[aI (by linarith : 1≤2*P),eg])
   have cs:=sum_mul_sq_le_sq_mul_sq I (fun _=>1) fun p=>((d C p:ℝ)*d E p).sqrt
   simp only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
   rw[sum_congr rfl fun _ _=>sq_sqrt (by positivity)] at cs
   have sb:(∑p∈I,(d C p:ℝ)*d E p)≤_:=(cw (filter_subset _ _) fun _ _ =>
    by positivity).trans (fT n1 (by linarith) Wu (by linarith) w.le a s)
   have lo:=le_of_sq_le_sq ((((mul_pow _ sN 2).trans_le (aU (cs.trans (mul_le_mul hc sb
    (sum_nonneg fun _ _=>by positivity) (by positivity))) (sq_nonneg sN))).trans_eq (by
    dsimp only[sN,q];rw[div_pow,sq_sqrt l0.le];field_simp;ring : _=4971000*q)).trans
    (by rw[mul_pow,sq_sqrt (by positivity)];gcongr;norm_num : _≤(2285*q.sqrt)^2))
    (by positivity)
   exact(add_le_add lo (((aU (cw (fun _ h=>let ⟨i,m⟩:=mem_filter.1 h;
    let z:=b4.1 i;b4.2 ⟨z.1,not_le.1 m,z.2.2⟩) fun _ _=>by positivity) s0.le).trans
    (ij _ ((Nat.floor_lt (div_nonneg (by linarith) (by linarith))).2 (by
     rw[div_mul_eq_div_div_swap];linarith[Nat.lt_floor_add_one (W/P),show (1:ℝ) ≤ ⌊W/P⌋₊
      from mod_cast (Nat.one_le_floor_iff _).2 ((one_le_div (by linarith)).2 w.le)])) rfl
    (by linarith))).trans_eq (by
    rw[show W.log/(2*P*Y.log)=2⁻¹*q by ring,sqrt_mul (by norm_num),sqrt_inv]))).trans
    (by linarith[sqrt_nonneg q,aU (inv_le_of_inv_le₀ (by norm_num)
     (le_sqrt_of_sq_le (by norm_num)):(sqrt 2)⁻¹≤5/7) (sqrt_nonneg q)])
  have ⟨F,G,f,g,sp,df⟩:=st (primesIoc M W) C E
  have s1:IsPrimeSep M F G:=fun p q m ⟨c,i,x⟩ b j=>if w:W<p then s p q w ⟨c,f i,x⟩ b
   (g j) else sp p (b4.2 ⟨q,m,not_lt.1 w⟩) c i x b j
  have sg H I:(bA N H I).sqrt=((H.card:ℝ)*I.card).sqrt*sN:=by
   rw[bA,sqrt_div (by positivity),sqrt_mul (by positivity),sqrt_sq o.le,mul_div_assoc]
  have b1:=(aU df s0.le).trans (dy _ rfl le_rfl);dsimp only[M] at b1;rw[sub_mul,←sg,←sg] at b1
  split_ifs with c
  · have := (dZ (by linarith) (by linarith)).2 c;rw[max_eq_left c] at b1
    exact⟨F,G,f,g,max_eq_left c▸s1,b1.trans (by
     rw[←sr (by positivity : 0<y),y3];gcongr)⟩
  · have e:=not_le.1 c;rw[max_eq_right e.le,sr (by linarith)] at b1
    have ⟨H,I,p,q,s2,b2⟩:=ih _ (Nat.lt_of_succ_le (Nat.le_floor (by
     push_cast;linarith[Nat.floor_le (by positivity : 0≤U)]))) rfl e
     (Or.inl (by rcases Wu with _ | rfl <;> linarith)) (dF f g a) (max_eq_right e.le▸s1)
    have := log_pos (by linarith : 1<U);have : r W.log≤ r y:=by
     dsimp only[r];gcongr;exact le_of_pow_le_pow_left₀ (by omega) (by linarith) (y3▸e.le)
    have : 2*U.log<W.log:=by
     simpa[U,log_pow,exp_log (by linarith : 0<W.log)] using f5 (dq.1.trans
      (log_lt_log (by norm_num) (by linarith : 10000<U))).le
    have : 2*r W.log≤ r U.log:=(by simp only[r];field_simp : _=r (W.log/2)).trans_le
     (by dsimp only[r];gcongr;linarith)
    exact⟨H,I,p.trans f,q.trans g,s2,by split_ifs at b2 <;> linarith⟩
 have yN:=(y3▸pow_le_pow_left₀ (by positivity) ((le_log_iff_exp_le o).2 ((Nat.le_ceil
  _).trans (mod_cast (le_max_right ..).trans hN))) 3).trans_lt (by
   linarith[w8 o (by linarith),pow_nonneg l0.le 3]:_<(N:ℝ))
 have ⟨C,E,p,q,s,b2⟩:=ch _ rfl yN (Or.inr rfl) ad fun _ _ g ⟨_,i,x⟩ _ _ _ =>
  let z:=mem_Icc.1 (ad.1 i);g.not_ge (mod_cast (Nat.le_of_dvd z.1 x).trans z.2)
 exact⟨C,E,p,q,s,b2.trans (by
  rw[div_eq_mul_inv]
  split_ifs <;> linarith[show 0≤ r y by positivity,show 0≤ r (log N) by positivity])⟩
end
/-- Uniform Szemeredi upper bound `M(N) <= 11000000 * N ^ 2 / log N` for all `N >= 2`. -/
theorem szemeredi_upper_bound (N : ℕ) (hN : 2 ≤ N) :
    maxProd N ≤ 11000000 * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by
 have ⟨A,B,ad,mx⟩:=b7 N;have n2:(2:ℝ)≤N:=mod_cast hN
 have l:=Real.log_pos (by linarith : (1:ℝ)<N);have o:(0:ℝ)<N:=by linarith
 suffices g:bA N A B≤11000000 by
  rw[mx,le_div_iff₀ l];linarith[(div_le_iff₀ (by positivity)).1 g]
 by_cases h : ⌈Real.exp 11000⌉₊ ≤ N
 · have ⟨C,D,u,v,s,t⟩:=f8 le_rfl (max_le h ((Nat.ceil_mono
   (Real.exp_le_exp.2 ((Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)).trans (by
   norm_num)))).trans h)) ad;have a:=dF u v ad
   have : 24000/((10000:ℝ)^(1/3:ℝ)*(Real.log 10000).sqrt)≤373:=(div_le_iff₀ (by
    positivity)).2 (by
     nlinarith[mul_le_mul ((dZ (by norm_num) (by norm_num)).2 (by norm_num) :
      (43/2:ℝ)≤10000^(1/3:ℝ)) (Real.le_sqrt_of_sq_le (by linarith[dq.1]):3 ≤
      (Real.log 10000).sqrt) (by norm_num) (by positivity)])
   have b:=(mul_le_mul (eb a.1) (eb a.2.1) (by positivity) (by positivity)).trans (e7 hN (by
    linarith[Real.add_one_le_exp 11000,(Nat.le_ceil _).trans (mod_cast h:_≤(N:ℝ))]) n2 n2 a
    s);have := (aB (x:=10000) (by norm_num)).trans
    (by linarith[dq.2]:_≤(650:ℝ))
   have g:bA N C D≤1439^2:=(div_le_iff₀ (by positivity)).2
    (((aU b l.le).trans_eq (by field_simp : _=3185*(mertensProd 10000)⁻¹
     * N^2)).trans (by nlinarith[sq_nonneg (N:ℝ)]))
   exact(Real.sqrt_le_iff.1 (by linarith[Real.sqrt_le_iff.2 ⟨by norm_num,g⟩] :
    _≤(1812:ℝ))).2.trans (by norm_num)
 · exact(div_le_iff₀ (by positivity)).2 ((mul_le_mul (sq (N:ℝ)▸mul_le_mul (d4 o.le (by
   simpa using ad.1)) (d4 o.le (by simpa using ad.2.1)) (by positivity) o.le)
   ((Real.log_le_iff_le_exp o).2 (not_le.1 fun e=>h (Nat.ceil_le.2 e)).le) l.le (sq_nonneg
   _)).trans (by nlinarith[sq_nonneg (N:ℝ)]))
section
open Finset Real
private lemma ao {N : ℕ} (hN : 2 ≤ N) : 0≤normProd N∧normProd N≤11000000:=by
 have l:=log_pos (mod_cast hN:(1:ℝ)<N)
 exact⟨div_nonneg (mul_nonneg (by simpa using aV (A:=∅) (B:=∅) (by
  simp[IsAdm,IsProdInj])) l.le) (sq_nonneg _),(div_le_iff₀ (by positivity)).2 ((le_div_iff₀ l).1
  (szemeredi_upper_bound N hN))⟩
end
open Filter in
/-- Asymptotic upper bound for Erdos Problem 490, proved as an immediate corollary of
`szemeredi_upper_bound`. -/
theorem erdos_490_upper_bound : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 N → B ⊆ Finset.Icc 1 N →
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) →
        (A.card * B.card : ℝ) ≤ C * N ^ 2 / Real.log N :=
 ⟨11000000,eventually_atTop.2 ⟨2,fun N h _ _ a b i=>(aV ⟨a,b,i⟩).trans
  (szemeredi_upper_bound N h)⟩⟩
/-- Quantitative uniform prime separation above `Y >= 10000` with negligible loss in normalized
product density. -/
theorem uniform_prime_separation {Y : ℝ} (hY : 10000 ≤ Y) {N : ℕ}
    (hN : max (Nat.ceil (Real.exp 11000)) (Nat.ceil (Real.exp (Y ^ ((1 : ℝ) / 3)))) ≤ N)
    {A B : Finset ℕ} (hAB : IsAdm N A B) :
    ∃ A' B' : Finset ℕ, A' ⊆ A ∧ B' ⊆ B ∧ IsAdm N A' B' ∧ IsPrimeSep Y A' B' ∧
      ((A.card : ℝ) * (B.card : ℝ) - (A'.card : ℝ) * (B'.card : ℝ)) *
        Real.log (N : ℝ) / (N : ℝ) ^ 2 ≤
        220000000 / (Y ^ ((1 : ℝ) / 3) * Real.sqrt (Real.log Y)) := by
 have ⟨C,D,p,q,hs,bd⟩:=f8 hY hN hAB;have ad:=dF p q hAB
 have := (dx ((le_max_left ..).trans hN)).2.1;have := Real.log_pos (by linarith : 1<Y)
 have u {E F} (h:IsAdm N E F):(bA N E F).sqrt≤3320:=Real.sqrt_le_iff.2
  ⟨by norm_num,((kD (aU (aV h)
   (Real.log_natCast_nonneg N)) (sq_nonneg _)).trans
   (ao (by omega)).2).trans (by norm_num)⟩
 set a:=(bA N A B).sqrt;set b:=(bA N C D).sqrt;refine⟨C,D,p,q,ad,hs, ?_⟩
 rw[show ((A.card:ℝ)*B.card-C.card*D.card)*Real.log N/N^2=(a-b)*(a+b) by
   dsimp only[a,b,bA];rw[mul_comm (√_-_),←sq_sub_sq,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)];ring]
 exact((mul_le_mul bd (by linarith[u hAB,u ad]:a+b≤6640) (by positivity) (by
  positivity)).trans_eq (div_mul_eq_mul_div ..)).trans (by gcongr;norm_num)
section
open Finset Real
open Classical in
private lemma fU {Y z : ℝ} (y1 : 10000 ≤ Y) (y2 : (440000000 / z) ^ 3 ≤ Y) (hz : 0 < z) : ∃K M :
 ℕ,1≤K∧∀N≥M,∀A B,IsAdm N A B→∃E F,E⊆A∧F⊆B∧IsSepYK Y K N E F∧((A.card:ℝ) *
 B.card-E.card*F.card)*log N/N^2≤z:=by
 have qp p (h:p∈primesLe Y):(sqrt p)⁻¹<1:=inv_lt_one_of_one_lt₀ ((lt_sqrt
  zero_le_one).2 (mod_cast (bg.1 h).1.one_lt))
 set c:=∏p∈primesLe Y,(1-(sqrt p)⁻¹)⁻¹ with hc
 set d:=6370*(mertensProd Y)⁻¹ with hd;have := dC Y
 have c0:0< c:=prod_pos fun _ h=>inv_pos.2 (sub_pos.2 (qp _ h))
 have lY:1<Y.log:=by linarith[dq.1,log_le_log (by norm_num) y1]
 have l1:=(div_le_iff₀ (by positivity)).2 ((by field_simp;norm_num : (220000000:ℝ)=z/2 *
  (440000000/z*1)).trans_le (bL (mul_le_mul ((dZ (by positivity) (by linarith)).2 y2)
  (one_le_sqrt.2 lY.le) zero_le_one (by positivity)) (by positivity)))
 set K := ⌈(4*(d*c)/z)^2⌉₊ + 1;let pY a:=smoothPart Y a≤K
 set w:=32*c/z;refine⟨K,max (max ⌈exp 11000⌉₊ ⌈exp (Y^(1/3:ℝ))⌉₊) ⌈w^8⌉₊,by
  omega,fun N hN A B h => ?_⟩
 have n1:=(le_max_left ..).trans hN;have hL:=(le_max_right ..).trans hN
 have ⟨C,D,p0,q0,cd,hs,b1⟩:=uniform_prime_separation y1 n1 h
 have ⟨lu,_,u7⟩:=dx ((le_max_left ..).trans n1);have o:(0:ℝ)<N:=by positivity
 have : Y≤(log N)^3:=(by rw[←rpow_mul_natCast (by linarith : 0≤Y)];norm_num :
  (Y^(1/3:ℝ))^3=Y)▸pow_le_pow_left₀ (by positivity) ((le_log_iff_exp_le o).2
  ((Nat.le_ceil _).trans (mod_cast (le_max_right ..).trans n1))) 3
 set L:=log (N:ℝ);set M:=sqrt N;set R:=M.sqrt.sqrt;have l0:0<L:=by linarith
 have YN:Y≤N:=by
  nlinarith[sq_sqrt o.le,(pow_le_pow_right₀ (by linarith) (by omega):L^3≤L^7).trans u7]
 have r2:R^2=M.sqrt:=sq_sqrt (by positivity);have lr:L≤8*R:=by
  dsimp only[L]
  rw[show (N:ℝ)=((R^2)^2)^2 by rw[r2,sq_sqrt (by positivity),sq_sqrt o.le]]
  simp only[log_pow,Nat.cast_ofNat];linarith[log_le_sub_one_of_pos (by positivity : 0<R)]
 have rL:=(div_le_iff₀ hz).1 (le_sqrt_of_sq_le (le_sqrt_of_sq_le
  (le_sqrt_of_sq_le ((by ring : ((w^2)^2)^2=w^8).trans_le
   ((Nat.le_ceil _).trans (mod_cast hL))))):w≤R)
 have rK:=(div_le_iff₀ hz).1 (le_sqrt_of_sq_le ((Nat.le_ceil _).trans
  (mod_cast (K-1).le_succ:_≤(K:ℝ))))
 have one {E F} (ef:IsAdm N E F) (sp:IsPrimeSep Y E F):bA N {a∈E | ¬pY a} F≤z/4:=by
  refine((show _≤∑s∈{s∈smoothLe Y N | K< s},bA N {a∈E | s ∣ a} F by
   simp only[bA,←sum_div,←sum_mul];gcongr;norm_cast;exact(card_le_card fun a m =>
    let ⟨i,j⟩:=mem_filter.1 m;let ⟨v,pm,_⟩:=dE Y (ef.1 i)
    let ⟨p,q⟩:=mem_Icc.1 (ef.1 i);mem_biUnion.2 ⟨_,mem_filter.2
     ⟨pm _ (mod_cast (Nat.le_of_dvd p v).trans q),not_le.1 j⟩,
    mem_filter.2 ⟨i,v⟩⟩).trans card_biUnion_le
   ).trans (((sum_le_sum fun s m => ?_).trans_eq (mul_sum ..).symm).trans (bL (c:=z/(4*c))
    ((cw (fun _ m=>cI (mem_filter.1 m).1) fun _ _=>by positivity).trans (fk (fun _ q =>
    (bg.1 q).1) (by simp) (fun _=>by positivity) (fun _ _=>by
     rw[Nat.cast_mul,sqrt_mul (by positivity),mul_inv]) qp N)) (by positivity)))).trans_eq
    (by rw[←hc];field_simp)
  have ⟨sm,ks⟩:=mem_filter.1 m;have s0:(0:ℝ)< s:=mod_cast (cJ.1 sm).1.1
  have dv:({a∈E | s ∣ a}.card:ℝ)≤(cD (N/s) E).card:=mod_cast fq fun a h =>
   let ⟨i,v⟩:=mem_filter.1 h;⟨v,mem_filter.2 ⟨e6 o.le (by simpa using ef.1 i) v,a,i,
   Nat.div_dvd_of_dvd v⟩⟩
  have sl {u:ℝ} (i:bA N {a∈E | s ∣ a} F≤u/s) (j:u*(4*c)≤z*sqrt s):bA N
   {a∈E | s ∣ a} F≤z/(4*c)*(sqrt s)⁻¹:=i.trans ((div_le_iff₀ s0).2 (by
    field_simp;linarith[aU j (sqrt_nonneg s),congrArg (z * ·) (mul_self_sqrt s0.le)]))
  by_cases h:(s:ℝ)≤M
  · have ns:=(le_div_iff₀ s0).2 ((bL h (sqrt_nonneg N)).trans_eq (mul_self_sqrt o.le))
    have := (log_sqrt o.le).symm.trans_le (log_le_log (by positivity) ns)
    have : 0<((N:ℝ)/s).log:=by linarith
    have b:=((mul_le_mul dv (eb ef.2.1) (by positivity) (by positivity)).trans (e7 (by omega)
     YN ((le_sqrt_of_sq_le (by linarith)).trans ns) (by linarith) ef sp)).trans (by
     gcongr : _≤3185*(mertensProd Y)⁻¹*(N/s)*N*L/(L/2*L))
    exact sl (u:=d) ((div_le_iff₀ (by positivity)).2 ((aU b l0.le).trans_eq (by
     rw[hd];field_simp;ring))) (by
      linarith[aU (sqrt_le_sqrt (mod_cast ks.le:(K:ℝ)≤ s)) hz.le])
  · exact sl (u:=L) ((kD (aU (mul_le_mul (dv.trans (d4
    (by positivity) (filter_subset _ _))) (d4 o.le (by simpa using ef.2.1)) (by positivity)
    (by positivity)) l0.le) (sq_nonneg _)).trans_eq (by field_simp)) (by
     nlinarith[r2.trans_le (sqrt_le_sqrt (not_le.1 h).le)])
 have u:=filter_subset pY C;have v:=filter_subset pY D
 let n (F:Finset ℕ):=({x∈F | ¬pY x}.card:ℝ)
 have e (F:Finset ℕ):({x∈F | pY x}.card:ℝ)+n F=F.card :=
  by dsimp only[n];exact_mod_cast card_filter_add_card_filter_not (s:=F) pY
 have b2:=(show bA N C D-bA N (C.filter pY) (D.filter pY)≤_+_ by
  dsimp only[bA];rw[←sub_div,←sub_mul,←add_div,←add_mul];gcongr
  nlinarith[e C,e D,show 0≤n C by positivity,show 0≤n D by positivity]).trans
  (add_le_add (one cd hs) (one ⟨cd.2.1,cd.1,fun _ a _ b _ i _ j h=>(cd.2.2 _ b _ a _ j _ i
   (by rw[mul_comm,h,mul_comm])).symm⟩ fun p q g ⟨b,i,x⟩ a j y=>hs p q g ⟨a,j,y⟩ b i x))
 exact⟨_,_,u.trans p0,v.trans q0,⟨dF u v cd,fun p q g ⟨a,i,x⟩ b j=>hs p q g ⟨a,u i,x⟩
  b (v j),fun _ i=>(mem_filter.1 i).2,fun _ i=>(mem_filter.1 i).2⟩,by
  rw[sub_mul,sub_div] at b1 ⊢;unfold bA at b2;linarith⟩
end
/-- Uniform reduction of any admissible pair to a `(Y, K_0)`-separated subpair with normalized
product loss at most `eta`. -/
theorem uniform_sepYK_reduction {η : ℝ} (hη : 0 < η) :
    ∃ Y₀ : ℝ, 10000 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∃ K₀ N₀ : ℕ, 1 ≤ K₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ A B : Finset ℕ, IsAdm N A B → ∃ A' B' : Finset ℕ, A' ⊆ A ∧ B' ⊆ B ∧ IsSepYK Y K₀ N A' B' ∧
            ((A.card : ℝ) * (B.card : ℝ) - (A'.card : ℝ) * (B'.card : ℝ)) *
              Real.log (N : ℝ) / (N : ℝ) ^ 2 ≤ η :=
 ⟨max 10000 ((440000000/η)^3),le_max_left ..,fun _ h=>fU ((le_max_left ..).trans h)
  ((le_max_right ..).trans h) hη⟩
section
open Finset Real
private noncomputable def bf (K : ℕ) (U : ℕ → Finset ℕ) : ℝ:=∑m∈Icc 1 K,abelWeight K
 m*(U m).card
private lemma dD {K m : ℕ} (h : m ∈ Icc 1 K) : 0≤abelWeight K m:=by
 simp only[abelWeight,one_div];split_ifs;exacts [sub_nonneg.2 (inv_anti₀
  (mod_cast (mem_Icc.1 h).1) (by linarith)),by positivity,le_rfl]
private lemma ea {K j : ℕ} (h : j ∈ Icc 1 K) : (∑m∈Icc j K,abelWeight K m)=(j:ℝ)⁻¹:=by
 have b:=(mem_Icc.1 h).2;rw[←sum_Ico_add_eq_sum_Icc b,sum_congr rfl fun m c=>show
  abelWeight K m = -(↑(m+1):ℝ)⁻¹ - -(m:ℝ)⁻¹ by simp[abelWeight,(mem_Ico.1 c).2];ring,
  sum_Ico_sub (fun m:ℕ => -(m:ℝ)⁻¹) b];simp[abelWeight]
private lemma fu {w f : ℕ → ℝ} (hf : f 0 = 0) (K : ℕ) : (∑m∈Icc 1 K,w m*f m)=∑j∈Icc 1
 K,(∑m∈Icc j K,w m)*(f j-f (j-1)):=by
 have t m:f m=∑j∈Icc 1 m,(f j-f (j-1)):=by
  induction m with | zero=>simp[hf] | succ k i=>rw[sum_Icc_succ_top k.succ_pos,←i];simp
 rw[sum_congr rfl fun m h=>show w m*f m=∑j∈Icc 1 K,if j≤ m then w m*(f j-f (j-1))
  else 0 by
  rw[t m,mul_sum,←sum_filter];have := mem_Icc.1 h;congr 1;ext;simp;omega,sum_comm]
 exact sum_congr rfl fun _ h=>by
  rw[sum_mul,←sum_filter];have := mem_Icc.1 h;congr 1;ext;simp;omega
private lemma e5 (f : ℕ → ℝ) (h : f 0 = 0) (K : ℕ) : (∑m∈Icc 1 K,(f m-f (m-1))/m) =
 ∑m∈Icc 1 K,abelWeight K m*f m:=by
 rw[fu h K];exact sum_congr rfl fun _ m=>by rw[ea m,div_eq_inv_mul]
private lemma f3 {K : ℕ} {U V : ℕ → Finset ℕ} (u : U 0 = ∅) (v : V 0 = ∅) (C D : ℝ) : C/D *
 (bf K U*bf K V)=∑m∈Icc 1 K,∑l∈Icc 1 K,C/(m*l*D)*(((U m).card-(U (m -
 1)).card)*((V l).card-(V (l-1)).card)):=by
 simp_rw[bf,←e5 (fun m=>(U m).card) (by simp[u]) K,
  ←e5 (fun m=>(V m).card) (by simp[v]) K,sum_mul_sum,mul_sum]
 exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring
private lemma f4 {Y : ℝ} {K : ℕ} : bf K (smoothLe Y ·)=∑s∈smoothLe Y K,(s:ℝ)⁻¹:=by
 rw[bf,←e5 _ (by simp[smoothLe]) K,smoothLe,Nat.floor_natCast,sum_filter]
 refine sum_congr rfl fun m h => ?_;have := (mem_Icc.1 h).1
 simp only[smoothLe,Nat.floor_natCast];rw[show Icc 1 m=insert m (Icc 1 (m-1)) by
  ext;simp;omega,filter_insert];split_ifs <;> simp[show ¬m≤ m-1 by omega,div_eq_inv_mul]
private lemma dz {Y : ℝ} {K : ℕ} {U V : ℕ → Finset ℕ} (h : IsSmoothProfile Y K U V) : mertensProd
 Y*bf K U*bf K V≤ smoothVarK Y K:=by
 refine le_csSup ⟨(mertensProd Y)⁻¹, ?_⟩ ⟨U,V,h,rfl⟩
 rintro _ ⟨A,B,⟨a,b,_⟩,rfl⟩;have o:=dC Y
 have d {F} (f:∀m∈Icc 1 K,F m⊆smoothLe Y m):bf K F≤(mertensProd Y)⁻¹ :=
  ((sum_le_sum fun m l=>bL (mod_cast card_le_card (f m l))
  (dD l)).trans_eq f4).trans ((cw cI fun _ _=>by positivity).trans (by
   simpa[eulerFactor,mertensProd,prod_inv_distrib] using fd (fun _ q=>(bg.1 q).1) K))
 exact(mul_assoc (mertensProd Y) .. ▸ bL (mul_le_mul (d a) (d b)
  (sum_nonneg fun _ l=>mul_nonneg (dD l) (by positivity)) (by positivity)) o.le).trans_eq
  (by rw[←mul_assoc,mul_inv_cancel₀ o.ne',one_mul])
private lemma aZ {Y : ℝ} (_hY : 2 ≤ Y) {K : ℕ} (_hK : 1 ≤ K) : 0≤ smoothVarK Y K:=by
 simpa[bf] using dz (U:=fun _=>∅) (V:=fun _=>∅) (by simp[IsSmoothProfile,IsProdInj])
private def b9 (U : ℕ → Finset ℕ) : ℕ→Finset ℕ
 | 0=>∅
 | k+1=>if (b9 U k).card≤(U (k+1)).card then U (k+1) else b9 U k
private lemma cx {Y : ℝ} {K : ℕ} {U : ℕ → Finset ℕ} (h : ∀ m ∈ Icc 1 K, U m ⊆ smoothLe Y m) {m :
 ℕ} (hm : m ∈ Icc 1 K) : b9 U m⊆smoothLe Y m∧(U m).card≤(b9 U m).card∧((b9 U (m -
 1)).card:ℝ)≤(b9 U m).card∧∃i∈Icc 1 K,b9 U m=U i:=by
 have ex k (hk:1≤k):∃i∈Icc 1 k,b9 U k=U i:=by
  induction k with
  | zero=>omega
  | succ k ih =>
   rw[b9];split_ifs with c
   · exact⟨k+1,mem_Icc.2 ⟨k.succ_pos,le_rfl⟩,rfl⟩
   · rcases k with _ | k;· simp[b9] at c
     exact let ⟨i,l,e⟩:=ih k.succ_pos;⟨i,Icc_subset_Icc_right (by omega) l,e⟩
 have ⟨a,b⟩:=mem_Icc.1 hm;have ⟨i,l,e⟩:=ex m a;have ⟨p,q⟩:=mem_Icc.1 l
 have j:=mem_Icc.2 ⟨p,q.trans b⟩;rcases m with _ | k;· omega
 refine⟨e▸(h i j).trans (e8 (mod_cast q)), ?_,mod_cast ?_,i,j,e⟩ <;>
  (simp only[b9,Nat.add_sub_cancel];split_ifs <;> omega)
private noncomputable def cO (Q : Finset ℕ) (K N m : ℕ) : Finset ℕ:={r∈semigroupLe Q N | min K
 (N/r)=m}
private lemma fr (Q : Finset ℕ) (K N : ℕ) (f : ℕ → ℝ) (hf : f 0 = 0) : (∑m∈Icc 1 K,((cO Q K
 N m).card:ℝ)*f m)=∑j∈Icc 1 K,semigroupCount Q ((N:ℝ)/j)*(f j-f (j-1)):=by
 rw[fu hf K];refine sum_congr rfl fun j h=>congrArg (· * _) ?_
 have ⟨a,b⟩:=mem_Icc.1 h;rw[←Nat.cast_sum,←card_biUnion fun _ _ _ _ e=>disjoint_left.2 fun
  _ u v=>e ((mem_filter.1 u).2.symm.trans (mem_filter.1 v).2),semigroupCount];congr 2;ext r
 simp only[mem_biUnion,cO,bH,mem_filter,mem_Icc,Nat.floor_natCast];by_cases o:1≤ r
 · rw[Nat.le_floor_iff (by positivity),le_div_iff₀ (mod_cast a),←Nat.cast_mul,Nat.cast_le,
   mul_comm,←Nat.le_div_iff_mul_le o]
   exact⟨fun ⟨_,⟨c,_⟩,⟨_,d⟩,e⟩=>⟨⟨o,c.trans (e▸Nat.min_le_right ..)⟩,d⟩,fun ⟨⟨_,c⟩,d⟩
    => ⟨_,⟨le_min b c,Nat.min_le_left ..⟩,⟨⟨o,(Nat.le_mul_of_pos_left r a).trans
    ((Nat.le_div_iff_mul_le o).1 c)⟩,d⟩,rfl⟩⟩
 · simp[o]
open Classical in
private lemma fi {Y : ℝ} {K N : ℕ} (hK : 1 ≤ K) {A Q : Finset ℕ} (hA : A ⊆ Icc 1 N) (sm : ∀ a ∈ A,
 smoothPart Y a ≤ K) (rg : ∀ a ∈ A, (a / smoothPart Y a).primeFactors ⊆ Q) : ∃U:ℕ→Finset ℕ,U 0
 = ∅ ∧ (∀m∈Icc 1 K,U m⊆smoothLe Y m∧((U (m-1)).card:ℝ)≤(U m).card∧∃r>0,∀s∈U
 m,s*r∈A)∧(A.card:ℝ)≤∑m∈Icc 1 K,semigroupCount Q ((N:ℝ)/m)*((U m).card-(U (m - 1)).card):=by
 let F r:={s∈smoothLe Y (min K (N/r):ℕ) | s*r∈A}
 have ex (m:ℕ):∃S,S⊆smoothLe Y m∧(∀r∈cO Q K N m,(F r).card≤S.card)∧∃r>0,
  ∀s∈S,s*r∈A:=(cO Q K N m).eq_empty_or_nonempty.elim (fun e =>
  ⟨∅,by simp,by simp[e],1,by simp⟩) fun n =>
  let ⟨r,h,x⟩:=exists_max_image _ (fun r=>(F r).card) n;let ⟨u,e⟩:=mem_filter.1 h;
  ⟨F r,fun _ i=>e▸(mem_filter.1 i).1,x,r,(bH.1 u).1.1,fun _ i=>(mem_filter.1 i).2⟩
 choose T t1 t2 t3 using ex
 have hU {m}:=cx (fun k (_:k∈Icc 1 K)=>t1 k) (m:=m)
 refine⟨b9 T,rfl,fun m h=>let ⟨s,_,d,i,_,e⟩:=hU h;⟨s,d,e▸t3 i⟩,
  fr Q K N (fun m=>(b9 T m).card) (by simp[b9])▸mod_cast (card_le_card
  (t:=(Icc 1 K).biUnion fun m=>(cO Q K N m).biUnion fun r=>(F r).image (· * r)) fun a i
   => ?_).trans (card_biUnion_le.trans (sum_le_sum fun m h =>
  card_biUnion_le.trans ((sum_le_sum fun r x=>card_image_le.trans ((t2 m r x).trans (hU
  h).2.1)).trans (by simp))))⟩
 have ⟨u,v⟩:=mem_Icc.1 (hA i);have ⟨d,pm,_⟩:=dE Y (hA i);have e:=Nat.mul_div_cancel' d
 have p:=Nat.pos_of_dvd_of_pos d u;have o:=Nat.div_pos (Nat.le_of_dvd u d) p
 have k:=(Nat.le_div_iff_mul_le o).2 (e.trans_le v)
 exact mem_biUnion.2 ⟨_,mem_Icc.2 ⟨le_min hK (p.trans_le k),Nat.min_le_left ..⟩,mem_biUnion.2 ⟨_,
  mem_filter.2 ⟨bH.2 ⟨⟨o,by simpa using (Nat.le_of_dvd u (Nat.div_dvd_of_dvd d)).trans v⟩,rg a
  i⟩,rfl⟩,mem_image.2 ⟨_,mem_filter.2 ⟨pm _ (mod_cast le_min (sm a i) k),e.symm▸i⟩,e⟩⟩⟩
open Classical in
private lemma cy {Y : ℝ} (hY : 2 ≤ Y) {K N : ℕ} (hK : 1 ≤ K) (_hN : K ≤ N)
 {A B : Finset ℕ} (hsep : IsSepYK Y K N A B) :
 ∃PA PB:Finset ℕ,Disjoint PA PB∧PA∪PB=primesIoc Y (N:ℝ)∧∀ μ:ℝ,0≤μ → (∀m∈Icc 1 K,∀l∈Icc 1 K,
 semigroupCount PA ((N:ℝ)/(m:ℝ))*semigroupCount PB ((N:ℝ)/(l:ℝ)) ≤
 μ*mertensProd Y*(N:ℝ)^2/((m:ℝ)*(l:ℝ)*log (N:ℝ))) →
 (A.card:ℝ)*(B.card:ℝ)*log (N:ℝ)/(N:ℝ)^2≤μ*smoothVarK Y K:=by
 let R:={p∈primesIoc Y N | ¬∃a∈A,p ∣ a}
 refine⟨dw Y N A,R,disjoint_filter_filter_not ..,
  filter_union_filter_not_eq ..,fun μ hμ bd => ?_⟩
 rcases lt_or_ge N 2 with _ | h2
 · interval_cases N <;> simpa using mul_nonneg hμ (aZ hY hK)
 have l:=log_pos (mod_cast h2:(1:ℝ)<N)
 have o:(0:ℝ)<N:=by positivity
 have ⟨⟨a1,b1,ij⟩,sp,sa,sb⟩:=hsep
 have ⟨U,u0,hU,aC⟩:=fi (Q:=dw Y N A) hK a1 sa fun a m _ p =>
  let r:=(dE Y (a1 m)).2.2 _ p;mem_filter.2 ⟨r.1,a,m,r.2⟩
 have ⟨V,v0,hV,bC⟩:=fi (Q:=R) hK b1 sb fun b m p h =>
  let ⟨i,d⟩:=(dE Y (b1 m)).2.2 _ h;
  mem_filter.2 ⟨i,fun x=>sp p (b4.1 i).1 (b4.1 i).2.1 x b m d⟩
 have hm:=((mul_le_mul aC bC (by positivity) (sum_nonneg fun m h=>mul_nonneg (Nat.cast_nonneg _)
  (sub_nonneg.2 (hU m h).2.1))).trans_eq (sum_mul_sum ..)).trans ((sum_le_sum fun m i =>
  sum_le_sum fun j k=>by
   rw[mul_mul_mul_comm];exact aU (bd m i j k) (mul_nonneg
    (sub_nonneg.2 (hU m i).2.1) (sub_nonneg.2 (hV j k).2.1))).trans_eq
  (f3 u0 v0 (μ*mertensProd Y*N^2) (log N)).symm)
 rw[div_le_iff₀ (sq_pos_of_pos o)];refine((aU hm l.le).trans_eq (by
  field_simp : _=μ*N^2*(mertensProd Y*bf K U*bf K V))).trans
  ((bL (dz ⟨fun m h=>(hU m h).1,fun j h=>(hV j h).1,fun m i j k =>
  let ⟨r,p,u⟩:=(hU m i).2.2;let ⟨q,t,v⟩:=(hV j k).2.2;fun _ a _ b _ c _ d e =>
  (ij _ (u _ a) _ (v _ b) _ (u _ c) _ (v _ d) (by linear_combination r*q*e)).imp
  (Nat.eq_of_mul_eq_mul_right p) (Nat.eq_of_mul_eq_mul_right t)⟩) (by positivity)).trans_eq
  (by ring))
private lemma e9 {a b c d : ℕ} (o : 0 < a) (u : ∀ p : ℕ, p.Prime → p ∣ a → ¬p ∣ d) (v : ∀ p : ℕ,
 p.Prime → p ∣ b → ¬p ∣ c) (e : a * c = b * d) : a=b∧c=d:=
 have cp {x y:ℕ} (h:∀p,p.Prime→ p ∣ x→¬p ∣ y):x.Coprime y:=Decidable.byContradiction
  fun g=>let ⟨p,q,i,j⟩:=Nat.Prime.not_coprime_iff_dvd.1 g;h p q i j
 have s:=Nat.dvd_antisymm ((cp u).dvd_of_dvd_mul_right ⟨c,e.symm⟩) ((cp v).dvd_of_dvd_mul_right
  ⟨d,e⟩)
 ⟨s,Nat.eq_of_mul_eq_mul_left o (s▸e)⟩
private lemma bV {Q : Finset ℕ} {X : ℝ} {r p : ℕ} (h : r ∈ semigroupLe Q X) (q : p.Prime) (d : p
 ∣ r) : p∈Q:=(bH.1 h).2 (Nat.mem_primeFactors.2 ⟨q,d,by have := (bH.1 h).1.1;omega⟩)
private lemma fe {Y : ℝ} {K N : ℕ} {Q : Finset ℕ} (hQ : Q ⊆ primesIoc Y N) {U : ℕ → Finset ℕ} (hU
 : ∀ m ∈ Icc 1 K, U m ⊆ smoothLe Y m) : ∃A⊆Icc 1 N,(∀a∈A,∃s r,r∈semigroupLe Q N∧min K
 (N/r)∈Icc 1 K∧s∈b9 U (min K (N/r))∧a=s*r)∧(A.card:ℝ)=∑m∈Icc 1 K,
 semigroupCount Q ((N:ℝ)/m)*((b9 U m).card-(b9 U (m-1)).card):=by
 let S:=(Icc 1 K).sigma fun m=>cO Q K N m ×ˢ b9 U m
 let g r:=min K (N/r)
 have dc a (h:a∈S.image fun x=>x.2.2*x.2.1):∃s r,r∈semigroupLe Q N ∧
  g r∈Icc 1 K∧s∈b9 U (g r)∧a=s*r:=by
  obtain⟨⟨m,r,s⟩,i,rfl⟩:=mem_image.1 h;have ⟨j,k⟩:=mem_sigma.1 i
  dsimp only at k;have ⟨u,v⟩:=mem_product.1 k;have ⟨p,e⟩:=mem_filter.1 u;dsimp only at e
  dsimp only[g];exact⟨s,r,p,e.symm▸j,e.symm▸v,rfl⟩
 refine⟨_,fun _ h => ?_,dc, ?_⟩
 · obtain⟨s,r,g,j,v,rfl⟩:=dc _ h;have o:=(bH.1 g).1.1
   have ⟨a,b⟩:=(cJ.1 ((cx hU j).1 v)).1;rw[Nat.floor_natCast] at b
   exact mem_Icc.2 ⟨Nat.mul_pos a o,(Nat.mul_le_mul_right r b).trans ((Nat.le_div_iff_mul_le o).1
    (Nat.min_le_right ..))⟩
 · rw[←fr Q K N _ (by simp[b9])];norm_cast
   refine(card_image_of_injOn fun ⟨_,_,_⟩ i ⟨_,_,_⟩ j e => ?_).trans (by simp[S,card_sigma])
   have ⟨ai,ak⟩:=mem_sigma.1 i;have ⟨bj,bk⟩:=mem_sigma.1 j
   have ⟨ar,as⟩:=mem_product.1 ak;have ⟨bq,bt⟩:=mem_product.1 bk
   have f {m a b} (j:m∈Icc 1 K) (u:a∈b9 U m) (v:b∈semigroupLe Q N) p (q:p.Prime)
    (x:p ∣ b) (y:p ∣ a) :=
    (b4.1 (hQ (bV v q x))).2.1.not_ge (bg.1 (bV (cI ((cx hU j).1 u)) q y)).2
   let w:=(mem_filter.1 ar).1;obtain⟨rfl,rfl⟩:=e9 (bH.1 w).1.1 (f bj bt w)
    (f ai as (mem_filter.1 bq).1) (by linarith);simp_all [cO]
private lemma bW {Y : ℝ} (hY : 2 ≤ Y) {K N' : ℕ} (_hK : 1 ≤ K) (_hN' : K ≤ N')
 (hN2 : 2 ≤ N') {PA PB : Finset ℕ} (hdisj : Disjoint PA PB)
 (hPA : PA ⊆ primesIoc Y (N' : ℝ)) (hPB : PB ⊆ primesIoc Y (N' : ℝ)) {ν : ℝ} (hν : 0 ≤ ν)
 (hbd : ∀ m ∈ Icc 1 K, ∀ l ∈ Icc 1 K,
 ν * mertensProd Y * (N' : ℝ) ^ 2 / ((m : ℝ) * (l : ℝ) * log (N' : ℝ)) ≤
 semigroupCount PA ((N' : ℝ) / (m : ℝ)) * semigroupCount PB ((N' : ℝ) / (l : ℝ))) :
 ν*smoothVarK Y K≤normProd N':=by
 rcases eq_or_lt_of_le hν with rfl | vp;· simpa using (ao hN2).1
 have l:=log_pos (mod_cast hN2:(1:ℝ)<N');have := aA hY
 have o:(0:ℝ)<N':=by positivity
 rw[←le_div_iff₀' vp]
 refine csSup_le ⟨0,fun _=>∅,fun _=>∅,by simp[IsSmoothProfile,IsProdInj]⟩ ?_
 rintro _ ⟨U,V,⟨hU,hV,hi⟩,rfl⟩
 have ⟨A,aN,aM,aC⟩:=fe hPA hU;have ⟨B,bN,bM,bC⟩:=fe hPB hV
 have dp {m j r q s t} (a:r∈semigroupLe PA N') (b:q∈semigroupLe PB N') (c:m∈Icc 1 K)
  (d:s∈b9 U m) (e:j∈Icc 1 K) (f:t∈b9 V j) p (g:p.Prime) (x:p ∣ r*q)
  (y:p ∣ s*t):=(b4.1 ((g.dvd_mul.1 x).elim (hPA <| bV a g ·)
  (hPB <| bV b g ·))).2.1.not_ge (bg.1 ((g.dvd_mul.1 y).elim (bV (cI ((cx hU c).1 d))
  g) (bV (cI ((cx hV e).1 f)) g))).2
 have adm:IsAdm N' A B:=⟨aN,bN,fun _ a1 _ b1 _ a2 _ b2 e=>by
  rcases aM _ a1,bM _ b1,aM _ a2,bM _ b2 with
   ⟨⟨s1,r1,f1,i1,u1,rfl⟩,⟨t1,q1,g1,k1,v1,rfl⟩,⟨s2,r2,f2,i2,u2,rfl⟩,
    ⟨t2,q2,g2,k2,v2,rfl⟩⟩
  have ⟨e1,e2⟩:=e9 (Nat.mul_pos (bH.1 f1).1.1 (bH.1 g1).1.1) (dp f1 g1 i2 u2 k2 v2) (dp
   f2 g2 i1 u1 k1 v1) (by linarith)
  let t:=disjoint_left.1 hdisj;obtain⟨rfl,rfl⟩:=e9 (bH.1 f1).1.1 (fun _ p x y =>
   t (bV f1 p x) (bV g2 p y)) (fun _ p x y=>t (bV f2 p x) (bV g1 p y)) e1
  let ⟨i,x,u⟩:=(cx hU i1).2.2.2;let ⟨j,y,v⟩:=(cx hV k1).2.2.2
  exact(hi i x j y _ (u▸u1) _ (v▸v1) _ (u▸u2) _ (v▸v2) e2).imp (congrArg (· * r1))
   (congrArg (· * q1))⟩
 have w0 F:0≤bf K F:=sum_nonneg fun _ h=>mul_nonneg (dD h) (by positivity)
 have wm {F} (f:∀m∈Icc 1 K,F m⊆smoothLe Y m):bf K F≤bf K (b9 F):=sum_le_sum
  fun _ h=>bL (mod_cast (cx f h).2.1) (dD h)
 have lo:_≤(A.card:ℝ)*B.card:=((bL (mul_le_mul (wm hU) (wm hV)
  (w0 V) (w0 _)) (by positivity)).trans_eq (f3 rfl rfl (ν*mertensProd Y*N'^2)
  (log N'))).trans (by
   rw[aC,bC,sum_mul_sum];refine sum_le_sum fun m i=>sum_le_sum fun j k => ?_
   rw[mul_mul_mul_comm];exact aU (hbd m i j k) (mul_nonneg (sub_nonneg.2 (cx hU i).2.2.1)
    (sub_nonneg.2 (cx hV k).2.2.1)))
 rw[le_div_iff₀' vp,normProd,le_div_iff₀ (sq_pos_of_pos o)]
 exact(by
  simp only[bf];field_simp : _=ν*mertensProd Y*N'^2/log N'*(bf K U*bf
  K V)*log N').le.trans (aU (lo.trans (aV adm)) l.le)
end
/-- Monotonicity of the finite smooth variational constant `L_*(Y, K)` in the truncation `K`. -/
theorem smoothVarK_mono_K {Y : ℝ} (_hY : 2 ≤ Y) {K K' : ℕ} (hK : 1 ≤ K) (hle : K ≤ K') :
    smoothVarK Y K ≤ smoothVarK Y K' := by
 refine csSup_le ⟨0,fun _=>∅,fun _=>∅,by simp[IsSmoothProfile,IsProdInj]⟩ ?_
 rintro _ ⟨U,V,⟨hU,hV,hi⟩,rfl⟩;let I := @Finset.Icc ℕ _ _;let J := @Finset.Ico ℕ _ _
 have mi {m} (h:m∈I 1 K'):min m K∈I 1 K:=by simp_all [I]
 have hs F:bf K' (fun m=>F (min m K))=bf K F:=by
  rw[bf,bf,←Finset.sum_Ico_add_eq_sum_Icc hK,show Finset.Icc 1 K'=J 1 K∪I K K' by
   ext;simp[I,J];omega,Finset.sum_union (by simp[I,J,Finset.disjoint_left];omega)]
  refine congrArg₂ _ (Finset.sum_congr rfl fun _ h => ?_) ((Finset.sum_congr rfl fun _ h=>by
   rw[min_eq_right (Finset.mem_Icc.1 h).1]).trans (by
    rw[←Finset.sum_mul,ea (by simp[hK,hle])];simp[abelWeight]))
  have b:=(Finset.mem_Ico.1 h).2;simp[abelWeight,b,b.trans_le hle,b.le]
 have h:=dz ⟨fun _ a=>(hU _ (mi a)).trans (e8 (mod_cast min_le_left ..)),
  fun _ a=>(hV _ (mi a)).trans (e8 (mod_cast min_le_left ..)),
  fun _ a _ b=>hi _ (mi a) _ (mi b)⟩
 rwa[hs,hs] at h
section
open Finset MeasureTheory Real
open Filter
private lemma g5 {W : ℝ} (h : 0 ≤ W) {p : ℕ} : p∈primesLe W↔p.Prime∧(p:ℝ)≤W:=by
 simp[primesLe,Nat.le_floor_iff h,and_comm]
private lemma g6 {Y W : ℝ} (h : 0 ≤ W) {p : ℕ} : p∈primesIoc Y W↔p.Prime∧Y<p∧(p:ℝ)≤W:=by
 simp only[primesIoc,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h]
 exact and_rotate
private lemma g7 {Q : Finset ℕ} {X : ℝ} (h : 0 ≤ X) {n : ℕ} :
 n∈semigroupLe Q X↔IsInSemigroup Q n∧(n:ℝ)≤X:=by
 simp[semigroupLe,IsInSemigroup,Nat.one_le_iff_ne_zero,Nat.pos_iff_ne_zero,Nat.le_floor_iff h,
  and_right_comm]
private lemma g8 : ∀{Q n d},IsInSemigroup Q n→d∣n→IsInSemigroup Q d:=fun h v=>⟨
 Nat.pos_of_dvd_of_pos v h.1,(Nat.primeFactors_mono v h.1.ne').trans h.2⟩
private lemma g9 : ∀{a b c:ℝ},a≤b→0≤ c→c*a≤ c*b:=kL
private lemma gd : ∀{a b c:ℝ},a≤b→0≤ c→a*c≤b*c:=kR
private lemma gg : ∀{α}{s t:Finset α}{f:α→ℝ},s⊆t→(∀x∈t,0≤f x)→∑x∈s,f x≤∑x∈t,f x:=fun h
 g=>sum_le_sum_of_subset_of_nonneg h fun x m _=>g x m
private lemma gj : ∀{f g:ℝ→ℝ},(∀x,HasDerivAt f (g x) x)→∃t,0≤t∧t≤1∧f 1-f 0=g t:=fun{f g} d=>by
 obtain⟨t,h,e⟩:=exists_hasDerivAt_eq_slope f g zero_lt_one (fun x _=>(d
  x).continuousAt.continuousWithinAt) fun x _=>d x
 exact⟨t,h.1.le,h.2.le,by simpa using e.symm⟩
private lemma gl : (8:ℝ)/3<exp 1∧exp 1<11/4:=by
 have a:=sum_le_exp_of_nonneg zero_le_one 5;have b:=exp_bound (x:=1) (by norm_num) (n:=4) (by omega)
 norm_num[sum_range_succ,Nat.factorial]at a b;exact⟨by linarith,by linarith[abs_le.mp b]⟩
private lemma gr : (2:ℝ)/3<log 2∧log 2<7/10:=by
 have b:=sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤7/10) 4;norm_num[sum_range_succ,Nat.factorial]at b
 refine⟨(lt_log_iff_exp_lt two_pos).mpr ?_,(log_lt_iff_lt_exp two_pos).mpr (by linarith)⟩
 exact lt_of_pow_lt_pow_left₀ 3 two_pos.le (by
  rw[←exp_nat_mul,show (3:ℕ)*((2:ℝ)/3)=1+1 by norm_num,exp_add];nlinarith[gl.2,exp_pos 1])
private lemma gv {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : t.exp≤1+t+t^2:=by
 have h:=exp_bound (x:=t) (by rw[abs_of_nonneg h0];linarith) (n:=2) (by omega)
 norm_num[sum_range_succ,Nat.factorial,abs_of_nonneg h0]at h;nlinarith[abs_le.mp h]
private lemma gw {u : ℝ} (h : 0 < u) : u.log≤u/exp 1:=by
 linarith[log_div h.ne' (exp_pos 1).ne',log_exp 1,log_le_sub_one_of_pos (div_pos h (exp_pos 1))]
private lemma gx : log 4<7/5:=by
 rw[show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith[gr.2]
open Nat in
private lemma gy : ∀{x},2≤x→∑p∈primesLe x,(p:ℝ).log/p<x.log+7/5:=fun{x} c=>by
 set n:=⌊x⌋₊;set P:=primesLe x;have q {p}(h:p∈P):=(mem_filter.mp h).2
 have u:(0:ℝ)<n:=mod_cast floor_pos.mpr (by linarith)
 have f:∑p∈P,↑(n/p)*(p:ℝ).log≤n*(n:ℝ).log:=by
  simpa[log_prod fun _ h=>pow_ne_zero _ (cast_ne_zero.mpr (q h).ne_zero),Real.log_pow]using
   log_le_log (mod_cast prod_pos fun _ h=>Nat.pow_pos (q h).pos:(0:ℝ)<↑(∏p∈P,p^(n/p))) (mod_cast (
   le_of_dvd n.factorial_pos (prod_dvd_of_isRelPrime (fun _ a _ b e=>coprime_iff_isRelPrime.mp (((
   coprime_primes (q a) (q b)).mpr e).pow _ _)) fun p h=>((q h).pow_dvd_iff_le_factorization
   n.factorial_ne_zero).mpr (by
     rw[factorization_factorial (q h) (lt_succ_of_lt (lt_succ_self _))]
     simpa using single_le_sum (f:=(n/p^·)) (fun _ _=>zero_le _) (mem_Ico.mpr ⟨le_rfl,
      one_lt_succ_succ _⟩)))).trans n.factorial_le_pow:_≤↑(n^n))
 nlinarith[gx,log_le_log u (floor_le (by linarith)),f,(by
   rw[mul_sum,←sum_add_distrib];exact sum_le_sum fun p h=>by
    rw[←mul_div_assoc,mul_div_right_comm];nlinarith[log_nonneg (one_le_cast.mpr (q h).one_le),((
     div_le_iff₀ (mod_cast (q h).pos)).mpr (by
      rw[_root_.add_one_mul];exact_mod_cast (lt_div_mul_add (q h).pos).le):(n:ℝ)/p≤↑(n/p)+1)]:
   (n:ℝ)*∑p∈P,(p:ℝ).log/p≤(∑p∈P,↑(n/p)*(p:ℝ).log)+∑p∈P,(p:ℝ).log),
  (show∑p∈P,(p:ℝ).log=Chebyshev.theta n by
   rw[Chebyshev.theta,floor_natCast];congr 1;ext p
   by_cases h:p.Prime<;>simp[P,primesLe,n,h,Nat.Prime.pos]).trans_le
  (Chebyshev.theta_le_log4_mul_x u.le)]
private lemma gA {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1 / 2) : 1/(1-(-d).exp)≤2/d ∧
 ∀a b:ℕ,∑n∈Icc a b,(-(n:ℝ)*d).exp≤(-(a:ℝ)*d).exp*(2/d):=by
 have u:1/(1-(-d).exp)≤2/d:=by
  simpa using one_div_le_one_div_of_le (half_pos h0) (by
   nlinarith[add_one_le_exp d,exp_pos (-d),show (-d).exp*d.exp=1 by simp[←exp_add]])
 refine⟨u,fun a b=>?_⟩;have:(-d).exp<1:=by simpa using h0
 rw[←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
 simp_rw[show∀i:ℕ,-(↑(a+i):ℝ)*d=-a*d+
  i * -d by intro;push_cast;ring,exp_add,←mul_sum,exp_nat_mul]
 rw[geom_sum_eq (by linarith),←neg_div_neg_eq,neg_sub,neg_sub]
 exact g9 ((kD (sub_le_self 1 (by positivity)) (by linarith)).trans u) (
  exp_nonneg _)
open Set in
private lemma gB {f : ℝ → ℝ} {a b c : ℝ} (hm : Measurable f)
 (h : ∀ u ∈ Set.Ioc a b, ‖f u‖ ≤ c) : IntegrableOn f (Set.Ioc a b):=
 (integrableOn_const (hs:=measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable (
  ae_restrict_of_forall_mem measurableSet_Ioc h)
open Set in
private lemma gC {f : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b)
 (hi : IntegrableOn f (Set.Ioc a b)) (h : ∀ u ∈ Set.Ioc a b, f u ≤ c) :
 ∫u in Set.Ioc a b,f u≤(b-a)*c:=
 (setIntegral_mono_on hi (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) measurableSet_Ioc
  h).trans_eq (by rw[setIntegral_const,Real.volume_real_Ioc_of_le ab,smul_eq_mul])
open intervalIntegral in
private lemma gD {f : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d) {a b : ℕ} (ab : a ≤ b) (hi : ∀ j ∈ Icc (a + 1) b,
 IntegrableOn f (Set.Ioc (((j - 1 : ℕ) : ℝ) * d) (j * d))) : ∫u in Set.Ioc ((a:ℝ)*d) (b*d),f u =
 ∑j∈Icc (a+1) b,∫u in Set.Ioc (((j-1:ℕ):ℝ)*d) (j*d),f u:=by
 have l {x y:ℕ}(h:x≤y):(x:ℝ)*d≤y*d:=by gcongr
 have t:=sum_integral_adjacent_intervals (a:=fun i=>(↑(a+i):ℝ)*d) (n:=b-a) fun i _=>(
  intervalIntegrable_iff_integrableOn_Ioc_of_le (l (by omega))).mpr (by
   simpa[add_assoc]using(hi (a+i+1) (by simp;omega)))
 rw[add_zero,Nat.add_sub_of_le ab,integral_of_le (l ab)]at t
 rw[←t,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_add_right]
 exact sum_congr rfl fun _ _=>by
  rw[add_right_comm,Nat.add_sub_cancel,←add_assoc,integral_of_le (l (by omega))]
private lemma gE (a : ℝ) : IntegrableOn (fun t:ℝ=>(-t).exp) (Set.Ioi a) ∧
 ∫t in Set.Ioi a,(-t).exp=(-a).exp:=by
 simpa using And.intro (integrableOn_exp_mul_Ioi neg_one_lt_zero a) (integral_exp_mul_Ioi
  neg_one_lt_zero a)
open Set in
private lemma gF {g : ℝ → ℝ} {a B : ℝ} (hm : Measurable g) (h : ∀ t, a < t → 0 ≤ g t ∧ g t ≤ B) :
 IntegrableOn (fun t=>(-t).exp*g t) (Set.Ioi a) ∧ ∫t in Set.Ioi a,(-t).exp*g t≤(-a).exp*B:=by
 have e:=gE a;have q:=e.1.mul_const B;have l t m:=g9 (h t m).2 (exp_nonneg (-t))
 have i:=q.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t m=>(norm_of_nonneg
  (mul_nonneg (exp_nonneg _) (h t m).1)).trans_le (l t m))
 exact⟨i,(setIntegral_mono_on i q measurableSet_Ioi l).trans_eq (by rw[integral_mul_const,e.2])⟩
open Nat in
open Classical in
private lemma gG : ∀{Q X},0≤X→∀g:ℕ→ℕ→ℝ,(∀a b,0≤g a b)→∑n∈semigroupLe Q X,∑d∈n.divisors,g (n/d) d≤
 ∑m∈semigroupLe Q X,∑d∈semigroupLe Q (X/m),g m d:=fun{Q X} c g h=>by
 have D {y:Σ_:ℕ,ℕ}{s}(m:y∈Finset.sigma s divisors):=dvd_of_mem_divisors (mem_sigma.mp m).2
 simp_rw[sum_sigma'];rw[←sum_image (f:=fun x:Σ_:ℕ,ℕ=>g x.1 x.2) (g:=fun x:Σ_:ℕ,ℕ=>⟨x.1/x.2,x.2⟩)
  fun⟨_,_⟩ a ⟨_,_⟩ b e=>by
   have⟨u,v⟩:=Sigma.mk.inj e;dsimp at u v;subst v;congr 1
   exact(Nat.div_mul_cancel (D a)).symm.trans (u▸Nat.div_mul_cancel (D b))]
 refine gg (fun _ m=>?_) fun _ _=>h _ _
 obtain⟨⟨n,d⟩,r,rfl⟩:=mem_image.mp m;have⟨s,x⟩:=(g7 c).mp (mem_sigma.mp r).1
 have a:=g8 s (div_dvd_of_dvd (D r));have b:=g8 s (D r)
 have e:(↑(n/d):ℝ)*d≤X:=mod_cast Nat.div_mul_cancel (D r)▸x
 exact mem_sigma.mpr ⟨(g7 c).mpr ⟨a,(le_mul_of_one_le_right (cast_nonneg _) (mod_cast
  b.1)).trans e⟩,(g7 (by positivity)).mpr ⟨b,(le_div_iff₀' (mod_cast a.1)).mpr e⟩⟩
open ArithmeticFunction Nat in
open Classical in
private lemma gH : ∀{Q},(∀p∈Q,p.Prime)→∀{y},0≤y→∀{g:ℕ→ℝ},(∀d,0≤g d)→∑d∈semigroupLe Q y,
 vonMangoldt d*g d≤∑p∈Q,(p:ℝ).log*∑v∈Icc 1 (Nat.log p ⌊y⌋₊),g (p^v):=fun{Q} o {y} d {_} f=>by
 have g {i b}(h:i∈Icc 1 b):i≠0:=pos_iff_ne_zero.mp (mem_Icc.mp h).1
 rw[←sum_subset (filter_subset IsPrimePow _) fun _ a b=>mul_eq_zero_of_left (
  vonMangoldt_eq_zero_iff.mpr fun c=>b (mem_filter.mpr ⟨a,c⟩)) _]
 refine(gg (t:=Q.biUnion fun p=>(Icc 1 (Nat.log p ⌊y⌋₊)).image (p^·)) (fun _ m=>by
  obtain⟨s,p,v,r,u,rfl⟩:=mem_filter.mp m;have q:=r.nat_prime;have k:=(g7 d).mp s
  exact mem_biUnion.mpr ⟨p,k.1.2 (mem_primeFactors.mpr ⟨q,dvd_pow_self p u.ne',pow_ne_zero v
   q.ne_zero⟩),mem_image.mpr ⟨v,mem_Icc.mpr ⟨u,le_log_of_pow_le q.one_lt (le_floor k.2)⟩,rfl⟩⟩) fun
   _ _=>mul_nonneg vonMangoldt_nonneg (f _)).trans_eq ?_
 rw[sum_biUnion fun p a q b e=>disjoint_left.mpr fun _ x z=>e (by
  obtain⟨_,u,rfl⟩:=mem_image.mp x;obtain⟨_,v,w⟩:=mem_image.mp z
  rw[←(o p a).pow_minFac (g u),←w,(o q b).pow_minFac (g v)])]
 exact sum_congr rfl fun p h=>by
  rw[sum_image fun _ _ _ _ e=>Nat.pow_right_injective (o p h).two_le e,mul_sum]
  exact sum_congr rfl fun _ m=>by rw[vonMangoldt_apply_pow (g m),vonMangoldt_apply_prime (o p h)]
open Nat in
open Classical in
private lemma gI : ∀{Q},(∀p∈Q,p.Prime)→∀{z:ℝ},z<0→Summable (fun a:{n//IsInSemigroup Q n}=>(a.1:
 ℝ)^z)∧(∑'a:{n//IsInSemigroup Q n},(a.1:ℝ)^z)=∏p∈Q,(1-(p:ℝ)^z)⁻¹:=fun{Q} o {z} b=>by
 let T S:={k//IsInSemigroup S k};induction Q using Finset.induction_on with
 | empty=>
  suffices h:HasSum (fun a:T ∅=>(a.1:ℝ)^z) 1 from⟨h.summable,h.tsum_eq.trans prod_empty.symm⟩
  simpa using hasSum_single (f:=fun a:T ∅=>(a.1:ℝ)^z) ⟨1,one_pos,by simp⟩ fun⟨n,p,m⟩ e=>(
   notMem_empty _ (m (mem_primeFactors.mpr ⟨minFac_prime fun r=>e (Subtype.ext r),n.minFac_dvd,
   p.ne'⟩))).elim
 | @insert p Q n i=>
  have q:=o p (mem_insert_self p Q);obtain⟨A,B⟩:=i fun _ h=>o _ (mem_insert_of_mem h)
  let e:T Q×ℕ≃T (insert p Q):=⟨fun⟨⟨a,u,v⟩,k⟩=>⟨a*p^k,Nat.mul_pos u (Nat.pow_pos q.pos),fun _ r=>by
    have⟨t,d,_⟩:=mem_primeFactors.mp r;exact(t.dvd_mul.mp d).elim (fun c=>mem_insert_of_mem (v (
     mem_primeFactors.mpr ⟨t,c,u.ne'⟩))) fun c=>by
     simp[(prime_dvd_prime_iff_eq t q).mp (t.dvd_of_dvd_pow c)]⟩,
   fun m=>⟨⟨_,let d:=g8 m.2 (div_dvd_of_dvd (ordProj_dvd m.1 p));⟨d.1,fun _ r=>(mem_insert.mp (
    d.2 r)).resolve_left fun c=>not_dvd_ordCompl q m.2.1.ne' (c▸(mem_primeFactors.mp r).2.1)⟩⟩,
    m.1.factorization p⟩,
   fun⟨⟨a,u,v⟩,k⟩=>by
    have:(a*p^k).factorization p=k:=by
     simp[Nat.factorization_mul u.ne' (pow_ne_zero _ q.ne_zero),q.factorization_pow,
      factorization_eq_zero_of_not_dvd fun d=>n (v (mem_primeFactors.mpr ⟨q,d,u.ne'⟩))]
    ext<;>simp[this,Nat.mul_div_cancel _ (pow_pos q.pos _)],
   fun _=>Subtype.ext (Nat.div_mul_cancel (ordProj_dvd _ _))⟩
  have r:(p:ℝ)^z<1:=rpow_lt_one_of_one_lt_of_neg (mod_cast q.one_lt) b
  have g:=summable_geometric_of_lt_one (by positivity) r
  have f:∀x,((e x).1:ℝ)^z=x.1.1^z*(p^z)^x.2:=fun⟨⟨a,_,_⟩,k⟩=>by
   change(↑(a*p^k):ℝ)^z=_;push_cast;rw[mul_rpow (by positivity) (by positivity),←rpow_natCast (p:
    ℝ),←rpow_mul p.cast_nonneg,mul_comm _ z,rpow_mul p.cast_nonneg,rpow_natCast]
  have S:=A.mul_of_nonneg g (fun _=>by positivity) fun _=>by positivity
  refine⟨e.summable_iff.mp (S.congr fun x=>(f x).symm),?_⟩
  rw[←e.tsum_eq,tsum_congr f,S.tsum_prod' fun a=>g.mul_left ((a.1:ℝ)^z)];simp_rw[tsum_mul_left]
  rw[tsum_mul_right,B,tsum_geometric_of_lt_one (by positivity) r,prod_insert n,mul_comm]
private lemma gJ {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) : 0<eulerFactor Q:=
 prod_pos fun _ h=>inv_pos.mpr (sub_pos.mpr ((div_lt_one (mod_cast (hQ _ h).pos)).mpr (
  mod_cast (hQ _ h).one_lt)))
private lemma gK {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) :
 Summable fun a:{n:ℕ // IsInSemigroup Q n}=>1/(a.1:ℝ):=by
 simpa[Real.rpow_neg_one]using(gI hQ neg_one_lt_zero).1
private lemma gM {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) :
 (∑' a:{n:ℕ // IsInSemigroup Q n},1/(a.1:ℝ))=eulerFactor Q:=by
 simpa[eulerFactor,Real.rpow_neg_one]using(gI hQ neg_one_lt_zero).2
open Set in
open Classical in
private lemma gN {W R : ℝ} (hW : 11 ≤ W) (_hR : 0 < R)
 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p ∧ (11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ W) :
 (∑' a:{n:ℕ // IsInSemigroup Q n∧W^R<(n:ℝ)},1/(a.1:ℝ)) ≤ exp (4-R)*eulerFactor Q:=by
 have l:2<W.log:=(lt_log_iff_exp_lt (by linarith)).mpr
  (by rw[←one_add_one_eq_two,exp_add];nlinarith[gl.2,exp_pos 1])
 set e:=W.log⁻¹;have q p h:=(hQ p h).1;have v:0<W:=by linarith
 have d:e<1:=inv_lt_one_of_one_lt₀ (by linarith);obtain⟨A,B⟩:=gI q (sub_neg.mpr d)
 let S:Set {n//IsInSemigroup Q n}:={a|W^R<a.1}
 have w a:S.indicator (fun a=>1/(a.1:ℝ)) a≤(-R).exp*a.1^(e-1):=by
  rw[indicator_apply];split_ifs with h;swap;· positivity
  rw[one_div,exp_neg,rpow_sub_one (mod_cast a.2.1.ne'),div_eq_mul_inv,←mul_assoc,inv_mul_eq_div]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div (exp_pos R)).mpr ((by
   rw[rpow_def_of_pos (by positivity),log_rpow v,mul_inv_cancel_right₀ (by linarith)]:
   R.exp=(W^R)^e).trans_le (rpow_le_rpow (by positivity) h.le (by positivity))))
 refine(Equiv.tsum_eq (⟨fun a=>⟨a.1.1,a.1.2,a.2⟩,fun b=>⟨⟨b.1,b.2.1⟩,b.2.2⟩,fun _=>rfl,fun _=>rfl⟩:
  S≃{n//IsInSemigroup Q n∧W^R<n}) fun b=>1/(b.1:ℝ)).symm.trans_le ((tsum_subtype S fun a=>1/(a.1:
  ℝ)).trans_le (((Summable.of_nonneg_of_le (fun _=>indicator_nonneg (fun _ _=>by positivity) _) w (
  A.mul_left _)).tsum_le_tsum w (A.mul_left _)).trans ?_))
 rw[tsum_mul_left,B,sub_eq_neg_add 4,exp_add,mul_assoc]
 refine g9 ((qA (fun p h=>inv_nonneg.mpr (sub_nonneg.mpr (
  rpow_le_one_of_one_le_of_nonpos (by linarith[(hQ p h).2.1]) (by linarith)))) fun(p:ℕ) m=>show _≤(
  7/3*e*(log p/p)).exp*(1-1/(p:ℝ))⁻¹ by
   obtain⟨_,f,u⟩:=hQ p m;set t:=e*log p;have o:(0:ℝ)<p:=by linarith
   have k:0≤t:=by positivity
   have z:t≤1:=(inv_mul_le_one₀ (by linarith)).mpr (log_le_log o u)
   have c:=convexOn_exp.2 (x:=0) trivial (y:=1) trivial (sub_nonneg.mpr z) k (sub_add_cancel 1 t)
   simp only[smul_eq_mul,mul_zero,exp_zero,mul_one,zero_add]at c
   have:t.exp≤1+7/4*t:=by nlinarith[gl.2]
   have:(p:ℝ)-1≠0:=by linarith
   have:(p:ℝ)-t.exp≠0:=by linarith
   rw[rpow_sub o,rpow_one,rpow_def_of_pos o,mul_comm (log p),←div_le_iff₀ (inv_pos.mpr
    (by rw[sub_pos,div_lt_one o];linarith)),show (1-t.exp/p)⁻¹/(1-1/(p:ℝ))⁻¹=
    (t.exp-1)/(p-t.exp)+1 by field_simp;ring]
   exact(add_one_le_exp _).trans (exp_le_exp.mpr (by
    rw[mul_assoc,←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by linarith) o]
    nlinarith))).trans ?_) (exp_nonneg _)
 rw[prod_mul_distrib,←exp_sum,←mul_sum];exact gd (exp_le_exp.mpr ((g9 ((gg (fun p h=>(
  g5 v.le).mpr ⟨q p h,(hQ p h).2.2⟩) fun p h=>div_nonneg (log_nonneg (mod_cast (mem_filter.mp
  h).2.one_le)) p.cast_nonneg).trans (gy (by linarith)).le) (by positivity)).trans (by
   dsimp[e];rw[mul_comm (7/3),mul_assoc,inv_mul_le_iff₀ (by linarith)];linarith)))
  (gJ q).le
open Classical in
private lemma kc {W R : ℝ} (hW : 11 ≤ W) (hR : 0 < R)
 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p ∧ (11 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ W) :
 (1-exp (4-R))*eulerFactor Q≤∑a∈semigroupLe Q (W^R),1/(a:ℝ):=by
 have q p h:=(hQ p h).1;let P:Set {n//IsInSemigroup Q n}:={a|a.1≤W^R}
 have m {n}:=g7 (Q:=Q) (n:=n) (by positivity:0≤W^R)
 let u:P≃semigroupLe Q (W^R):=⟨fun a=>⟨a.1.1,m.mpr ⟨a.1.2,a.2⟩⟩,fun b=>⟨⟨b.1,(m.mp b.2).1⟩,(m.mp
  b.2).2⟩,fun _=>rfl,fun _=>rfl⟩
 let v:(Pᶜ:Set _)≃{n//IsInSemigroup Q n∧W^R<n}:=⟨fun a=>⟨a.1.1,a.1.2,lt_of_not_ge a.2⟩,fun b=>⟨⟨b.1,
  b.2.1⟩,not_le.mpr b.2.2⟩,fun _=>rfl,fun _=>rfl⟩
 have c:(∑'a:P,1/(a.1.1:ℝ))=_:=(u.tsum_eq fun b=>1/(b.1:ℝ)).trans (Finset.tsum_subtype _ fun n:ℕ=>1/
  (n:ℝ))
 have d:(∑'a:(Pᶜ:Set _),1/(a.1.1:ℝ))≤_:=(v.tsum_eq _).trans_le (gN hW hR
  hQ)
 linarith[gM q▸(gK q).tsum_subtype_add_tsum_subtype_compl
  (s:=P)]
private lemma gO {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (X : ℝ) :
 ∑n∈semigroupLe Q X,1/(n:ℝ)≤eulerFactor Q:=
 if h:0≤X then gM hQ▸(semigroupLe Q X).tsum_subtype (fun n:ℕ=>1/(n:ℝ))▸(
  hasSum_fintype _).summable.tsum_le_tsum_of_inj (fun a=>⟨a.1,((g7 h).mp a.2).1⟩) (fun _ _
  e=>Subtype.ext (Subtype.mk.inj e)) (fun _ _=>by positivity) (fun _=>le_rfl) (
  gK hQ)
 else by
  simpa[show semigroupLe Q X=∅ by
   ext;simp[semigroupLe,Nat.floor_of_nonpos (le_of_not_ge h)]]using(gJ hQ).le
open Nat in
open Classical in
private lemma gP {W R : ℝ} (hW : 11 ≤ W) (hR : 0 < R) {Q : Finset ℕ}
 (hQ : ∀ p ∈ Q, p.Prime ∧ (11 : ℝ) ≤ p ∧ (p : ℝ) ≤ W) {S : Finset ℕ}
 (hS : ∀ n ∈ S, IsInSemigroup Q n ∧ W ^ R < n) : ∑n∈S,1/(n:ℝ)≤(4-R).exp*eulerFactor Q:=by
 set B:ℝ:=max (W^R) (S.sup id:ℕ);have b:0≤B:=le_max_of_le_left (by positivity)
 let L:=semigroupLe Q (W^R);let U:=semigroupLe Q B;let f (n:ℕ):=1/(n:ℝ)
 linarith[sum_sdiff (f:=f) (s₁:=L) (s₂:=U) (filter_subset_filter _ (Icc_subset_Icc_right
   (floor_mono (le_max_left _ _)))),gg (s:=S) (t:=U\L) (f:=f)
  (fun n h=>mem_sdiff.mpr ⟨(g7 b).mpr ⟨(hS n h).1,(cast_le.mpr (le_sup (f:=id) h)).trans (
   le_max_right _ _)⟩,fun m=>not_lt_of_ge ((g7 (by positivity)).mp m).2 (hS n h).2⟩)
  fun _ _=>by positivity,gO (fun p h=>(hQ p h).1) B,
  kc hW hR hQ]
open ArithmeticFunction Nat in
private lemma gQ {W X : ℝ} (hW : 11 ≤ W) (hX : W ^ 4 ≤ X)
 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ (11 : ℝ) ≤ p ∧ (p : ℝ) ≤ W) : semigroupCount Q X ≤
 (3*X/W+6*(6-X.log/W.log).exp/X.log*X)*eulerFactor Q:=by
 have q p h:=(hQ p h).1;set E:=eulerFactor Q;have w:0<W:=by linarith
 have:1<X:=by nlinarith[show (11:ℝ)^4≤W^4 by gcongr]
 have x:0<X:=by linarith
 have l:0<X.log:=log_pos this;have v:0<W.log:=log_pos (by linarith);set u:=X.log/W.log
 have:4≤u:=(le_div_iff₀ v).mpr (by simpa[Real.log_pow]using log_le_log (by positivity) hX)
 have f {A:Finset ℕ}{z}(o:0≤z) (h:∀n∈A,0<n∧(n:ℝ)≤z):(A.card:ℝ)≤z:=(cast_le.mpr (card_le_card (t:=Icc
  1 ⌊z⌋₊) fun n m=>mem_Icc.mpr ⟨(h n m).1,le_floor (h n m).2⟩)).trans (by simp[floor_le o])
 set S:=semigroupLe Q X;let r (n:ℕ):=(n:ℝ)≤X.sqrt;let H:=S.filter fun n=>¬r n
 let P y:=∑d∈semigroupLe Q y,vonMangoldt d;let t (m:ℕ):=(m:ℝ)≤X/W^2
 have M:X.log/2*H.card≤∑m∈S,P (X/m):=((by simp[log_sqrt x.le,mul_comm]:_=∑_∈H,X.sqrt.log).trans_le (
  (sum_le_sum fun _ h=>log_le_log (sqrt_pos.mpr x) (le_of_not_ge (mem_filter.mp h).2)).trans (gg
  (filter_subset _ _) fun _ h=>log_nonneg (mod_cast ((g7 x.le).mp h).1.1))) ).trans (by
    simp_rw[←vonMangoldt_sum];exact gG x.le (fun _=>vonMangoldt) fun _ _=>vonMangoldt_nonneg)
 rw[←sum_filter_add_sum_filter_not S t]at M
 exact((by simpa[semigroupCount,H]using(sum_filter_add_sum_filter_not S r fun _=>(1:ℝ)).symm:
  semigroupCount Q X=_+H.card).trans_le (add_le_add (((f X.sqrt_nonneg fun _ h=>⟨((g7 x.le).mp (
  mem_filter.mp h).1).1.1,(mem_filter.mp h).2⟩ ).trans ((le_div_iff₀ w).mpr (by
  nlinarith[mul_self_sqrt x.le,X.sqrt_nonneg,(le_sqrt w.le x.le).mpr (by
   nlinarith[sq_nonneg (W^2-1)]:W^2≤X)]):X.sqrt≤X/W)).trans (le_mul_of_one_le_right (by positivity)
    (qD fun p h=>(one_le_inv₀ (by
    have:=(hQ p h).2.1;rw[sub_pos,div_lt_one (by linarith)];linarith)).mpr
    (sub_le_self 1 (by positivity)))):_≤X/W*E)
  (le_of_mul_le_mul_left ((M.trans (add_le_add (((sum_le_sum fun(m:ℕ) h=>show _≤X*X.log/W*(1/m)by
    have⟨s,c⟩:=mem_filter.mp h;have⟨⟨k,_⟩,z⟩:=(g7 x.le).mp s
    refine((by simpa using gH q (by positivity:0≤X/m) fun _=>zero_le_one:
     P (X/m)≤∑p∈Q,(p:ℝ).log*Nat.log p ⌊X/m⌋₊).trans
     ((sum_le_sum fun p j=>show _≤X.log by
      rw[mul_comm,←Real.log_pow];exact log_le_log
       (by have:=(q p j).pos;positivity) (((mod_cast pow_log_le_self p (floor_pos.mpr
        ((one_le_div (mod_cast k)).mpr z)).ne':(p:ℝ)^_≤⌊X/m⌋₊).trans
        (floor_le (by positivity))).trans
       (div_le_self x.le (mod_cast k)))).trans_eq (by simp:_=Q.card*X.log))).trans ?_
    rw[show X*X.log/W*(1/m)=X/(m*W)*X.log by ring]
    exact gd ((f w.le fun p j=>⟨(q p j).pos,(hQ p j).2.2⟩).trans ((le_div_iff₀ (mul_pos (mod_cast
     k) w)).mpr (by nlinarith[(le_div_iff₀ (sq_pos_of_pos w)).mp c]))) l.le
    ).trans (gg (filter_subset _ _) fun _ _=>by positivity)).trans
    (by rw[←mul_sum];exact g9 (gO q X) (by positivity):_≤X*X.log/W*E))
   (((sum_le_sum fun(m:ℕ) h=>show _≤3*X*(1/m)by
    have⟨⟨k,_⟩,z⟩:=(g7 x.le).mp (mem_filter.mp h).1;set y:=X/m
    have g:1≤y:=(one_le_div (mod_cast k)).mpr z;have o:0<y:=by linarith
    have s:=g9 (gw (sqrt_pos.mpr o)) y.sqrt_nonneg
    rw[log_sqrt o.le,←mul_div_assoc,←mul_div_assoc,mul_self_sqrt o.le,le_div_iff₀ (exp_pos 1)]at s
    exact((gg (t:=Ioc 0 ⌊y⌋₊) (fun _ d=>mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp d).1)) fun _
     _=>vonMangoldt_nonneg).trans (by
     nlinarith[Chebyshev.psi_le g,gl.1,gx,mul_nonneg y.sqrt_nonneg (log_nonneg g)]:
      Chebyshev.psi y≤3*y)).trans_eq (by ring)).trans ((mul_sum _ _ _).symm.trans_le (g9 (
      gP hW (by linarith) hQ fun _ h=>⟨((g7 x.le).mp (mem_filter.mp h).1).1,(by
      rw[rpow_sub w,rpow_two,rpow_def_of_pos w,mul_div_cancel₀ _ v.ne',exp_log x]:W^(u-2)=
       _).trans_lt (lt_of_not_ge (mem_filter.mp h).2)⟩) (by positivity)))).trans_eq (by
       rw[show (4:ℝ)-(u-2)=6-u by ring]))
   )).trans_eq (show _=X.log/2*((2*X/W+6*(6-u).exp/X.log*X)*E)by
    field_simp;ring)) (half_pos l)))).trans_eq (by ring)
private def gR : Fin 4→List ℕ
 | 0=>[1,3,8,9,24,27,32,81,96,108,128,324,384,432,512,1296,1458,1536,1728,2048]
 | 1=>[1,3,8,9,24,27,64,72,81,192,216,243,256,648,729,768,864,1024]
 | 2=>[1,3,8,9,24,27,64,72,81,192,216,243,512,576,648,729] | 3=>[1,3,4,12,16,48,54,64]
private def gS : List (ℕ×Fin 4):=[(2048,0),(1728,0),(1024,1),(864,1),(729,2),(512,0),(432,0),(
 256,1),(243,1),(128,0),(108,0),(81,1),(64,3),(32,0),(27,0),(16,3),(9,0),(4,3),(3,0),(1,0)]
private def gT (l : ℕ) : List (ℕ×Fin 4)→Fin 4 | []=>0 | a::s=>if a.1≤l then a.2 else gT l s
private def gU : List (ℕ×Fin 4)→Prop
 | []=>True
 | a::s=>s.length<((gR a.2).filter (·≤a.1)).length∧gU s
private def gV (m : ℕ) : Finset ℕ:=if m≤1 then{1}else if m≤8 then{1,2}else{4,6,9}
private def gW l:=((gR (gT l gS)).filter (·≤l)).toFinset
open Nat in
private lemma gX : ∀K,IsSmoothProfile 3 K gV gW:=fun _=>by
 have s {x m:ℕ}(l:x≤ m)(d:x∣6^11):x∈smoothLe 3 m:=mem_filter.mpr ⟨mem_Icc.mpr ⟨pos_of_dvd_of_pos d (
  by omega),le_floor (mod_cast l)⟩,fun r h=>by
   have⟨q,v,_⟩:=mem_primeFactors.mp h;have c:=q.dvd_of_dvd_pow (v.trans d)
   have:=le_of_dvd (by omega) c;have:=q.two_le;have:=q.eq_two_or_odd;rw[dvd_iff_mod_eq_zero]at c
   rcases(by omega:r≤3∨r=5)with g|rfl;exacts[mod_cast g,by omega]⟩
 have o t:∀x∈gR t,x∣6^11∧2*x∉gR t∧(x%2=0→x/2*3∉gR t)∧(x%4=0→x/4*9∉gR t):=by
  fin_cases t<;>norm_num[gR]
 have w {l x}(h:x∈gW l):x∈gR (gT l gS)∧x≤l:=by simpa[gW]using h
 have z {m x}(h:x∈gV m):(m≤8∧(x=1∨x=2)∨9≤ m∧(x=4∨x=6∨x=9))∧
  0<x∧(1≤ m→x≤ m):=by dsimp[gV]at h;split_ifs at h<;>simp at h<;>omega
 refine⟨fun m h x u=>by have l:=(z u).2.2 (mem_Icc.mp h).1;rcases(z u).1 with
   ⟨_,rfl|rfl⟩|⟨_,rfl|rfl|rfl⟩<;>exact s l (by omega),fun _ _ x v=>s (w v).2 (o _ x (w v).1).1,
  fun _ _ _ _ u a v j U A V J e=>?_⟩
 by_cases h:u=U;· exact⟨h,mul_left_cancel₀ (z a).2.1.ne' (h▸e)⟩
 let R x y:=y=2*x∨2*y=3*x∨4*y=9*x
 have f {t x y}(p:x∈gR t) (q:y∈gR t) (g:R x y):False:=by
  have k:=(o t x p).2;rcases g with rfl|_|_;exacts[k.1 q,k.2.1 (by omega) (by
   rwa[show x/2*3=y by omega]),k.2.2 (by omega) (by rwa[show x/4*9=y by omega])]
 exact((show R v V∨R V v by dsimp[R];rcases(z a).1,(z A).1 with
  ⟨⟨_,rfl|rfl⟩|⟨_,rfl|rfl|rfl⟩,⟨_,rfl|rfl⟩|⟨_,rfl|rfl|rfl⟩⟩<;>
  omega).elim (f (w j).1 (w J).1) (f (w J).1 (w j).1)).elim
private lemma gY : ∀{K m},m∈Icc 1 K→0≤abelWeight K m∧abelWeight K m≤1/m:=fun{_ m} h=>by
 have⟨a,_⟩:=mem_Icc.mp h;have:(1:ℝ)≤ m:=mod_cast a;rw[abelWeight];split_ifs
 exacts[⟨sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)),sub_le_self _ (by
  positivity)⟩,⟨by positivity,by simp[*]⟩,by omega]
private lemma gZ : ∀{α K}(r:α→ℕ) (f:ℕ→ℕ) (s:List α),(∀x∈s,1≤ r x∧r x≤K)→(∀m∈Icc 1 K,(s.filter (r
 ·≤ m)).length≤f m)→(s.map fun x=>1/(r x:ℝ)).sum≤∑m∈Icc 1 K,abelWeight K m*f m:=fun{_ K} r _ s p
 c=>by
 refine le_of_eq_of_le ?_ (sum_le_sum fun m h=>g9 (Nat.cast_le.mpr (c m h)) (gY h).1)
 clear c;let g m:ℝ:=if m≤K then 1/m else 0;induction s with
 | nil=>simp
 | cons a s b=>
  simp only[List.mem_cons,forall_eq_or_imp]at p;set y:=r a
  have:1/(y:ℝ)=∑m∈(Icc 1 K).filter (y≤·),abelWeight K m:=by
   rw[show (Icc 1 K).filter (y≤·)=Ico y (K+1)by ext;simp;omega,sum_Ico_eq_sum_range,
    sum_congr rfl fun i m=>show _=g (y+i)-g (y+(i+1))by
     simp at m;dsimp[abelWeight,g];split_ifs<;>simp_all [←add_assoc]<;>omega,
    sum_range_sub' fun i=>g (y+i)];simp[g,p.1.2,show y+(K+1-y)=K+1 by omega]
  rw[List.map_cons,List.sum_cons,b p.2,this,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun m _=>by
   by_cases h:y≤ m<;>simp[h,y];ring
open Nat in
private lemma h4 : ∀K r q,9≤K→(∀a∈gS.drop r,1≤a.1∧a.1≤K)→q≤1/3*(29/18)*((gS.drop r).map fun
 a=>1/(a.1:ℝ)).sum→q≤ smoothVarK 3 K:=fun K r _ _ b f=>by
 have M:mertensProd 3=1/3:=by
  rw[mertensProd,show primesLe 3={2,3}by
   ext;simp only[primesLe,floor_ofNat,mem_filter,mem_range,mem_insert,mem_singleton]
   exact⟨fun h=>by have:=h.2.two_le;omega,
    by rintro(rfl|rfl);exacts[⟨by omega,prime_two⟩,⟨by omega,prime_three⟩]⟩]
  norm_num
 let g (W:ℕ→Finset ℕ):=∑m∈Icc 1 K,abelWeight K m*(W m).card
 have B W (h:∀m∈Icc 1 K,W m⊆smoothLe 3 m):0≤g W∧g W≤K:=⟨sum_nonneg fun _ m=>mul_nonneg (gY m).1 (
  cast_nonneg _),(sum_le_sum fun m x=>(gd (gY x).2 (cast_nonneg _)).trans (by
    rw[one_div_mul_eq_div,div_le_one (mod_cast (mem_Icc.mp x).1)];norm_cast
    exact((card_le_card (h m x)).trans (card_filter_le _ _)).trans (by simp))).trans (by simp)⟩
 refine f.trans (le_trans ?_ (le_csSup ⟨(K:ℝ)^2,fun _ ⟨_,_,⟨u,v,_⟩,e⟩=>by
  rw[e,M];nlinarith[B _ u,B _ v]⟩ ⟨gV,gW,gX K,rfl⟩))
 have U:=gZ (K:=K) id (fun m=>(gV m).card) [1,2,9] (by simp;omega) fun m h=>by
  have:=(mem_Icc.mp h).1;dsimp[gV];split_ifs;exacts[by simp[show m=1 by omega],
   by simp[this,show 2≤ m∧¬9≤ m by omega],by simp[this,show 2≤ m∧9≤ m by omega]]
 have V l s:gU s→(s.filter (·.1≤l)).length≤((gR (gT l s)).filter (·≤l)).toFinset.card:=by
  induction s with
  | nil=>simp
  | cons a _ i=>
   rcases a with⟨j,c⟩;rintro⟨p,q⟩;dsimp[gT];split_ifs with g
   · exact(List.length_filter_le _ _).trans (Nat.le_trans p ((List.toFinset_card_of_nodup
      ((by fin_cases c<;>norm_num[gR]:(gR c).Nodup).filter _)).symm.trans_le
      (card_le_card fun _ x=>by
       simp only[List.mem_toFinset,List.mem_filter,decide_eq_true_eq]at x ⊢
       exact⟨x.1,x.2.trans g⟩)))
   · rw[List.filter_cons_of_neg (by simpa using g)];exact i q
 norm_num at U;rw[M];exact mul_le_mul (by linarith) (gZ Prod.fst (fun l=>(gW l).card) _ b fun
  l _=>((gS.drop_sublist r).filter _).length_le.trans
   (V l gS (by norm_num[gS,gU,gR]))) (
  List.sum_nonneg (List.forall_mem_map.mpr fun _ _=>by positivity)) (by linarith)
end

/-- Explicit `{2, 3}`-smooth staircase lower bound `L_*(3, 256) >= 3388505 / 3359232`. -/
theorem smoothVarK_lower_bound_256 : (3388505 : ℝ) / 3359232 ≤ smoothVarK 3 256 :=
 h4 256 7 _ (by omega) (by norm_num[gS]) (by norm_num[gS])

/-- Explicit `{2, 3}`-smooth staircase lower bound `L_*(3, 2048) >= 81706891 / 80621568`. -/
theorem smoothVarK_lower_bound_2048 : (81706891 : ℝ) / 80621568 ≤ smoothVarK 3 2048 :=
 h4 2048 0 _ (by omega) (by norm_num[gS]) (by norm_num[gS])

section
open Finset MeasureTheory Real
open Filter
private noncomputable def h5 (M G : ℕ) (f : ℕ → ℝ) : ℕ→ℝ
 | 0=>1
 | k+1=>(∑j∈(Icc (max 1 M) (min (k+1) G)).attach, f j.1*h5 M G f (k+1-j.1))/((k+1:ℕ):ℝ)
 termination_by k=>k decreasing_by have:=(mem_Icc.mp j.2).1;omega
private lemma h7 (M G : ℕ) (f : ℕ → ℝ) : h5 M G f 0=1:=by rw[h5]
private lemma h8 {M : ℕ} (G : ℕ) (hM : 1 ≤ M) (f : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
 (k:ℝ)*h5 M G f k=∑j∈Icc M (min k G),f j*h5 M G f (k-j):=by
 rcases k with _|m;· omega
 rw[h5,mul_div_cancel₀ _ (by positivity),max_eq_right hM]
 exact Finset.sum_attach _ fun j=>f j*h5 M G f (_-j)
private lemma hO {M G : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) {k : ℕ} (h1 : 1 ≤ k) (h2 : k < M) :
 h5 M G f k=0:=by
 simpa[Finset.Icc_eq_empty (by omega:¬M≤ min k G),show k≠0 by omega]using h8 G hM f h1
private noncomputable def hZ (w : ℕ → ℝ) : ℕ→ℝ
 | 0=>1
 | k+1=>(∑j∈range (k+1),↑(j+1)*w (j+1)*hZ w (k-j))/↑(k+1) termination_by k=>k decreasing_by omega
private lemma j3 : ∀w (k:ℕ),(k:ℝ)*hZ w k=∑j∈range (k+1),j*w j*hZ w (k-j):=fun _ k=>by
 rcases k with _|k;· simp
 rw[hZ,mul_div_cancel₀ _ (by positivity)];conv_rhs=>rw[Finset.sum_range_succ']
 simp
private lemma j4 : ∀{w},(∀j,0≤w j)→∀k,0≤hZ w k:=fun h k=>by
 induction k using Nat.strong_induction_on with|h k a=>
 rcases k with _|k;· simp[hZ]
 rw[hZ];exact div_nonneg (sum_nonneg fun _ _=>mul_nonneg (mul_nonneg (by positivity) (h _))
  (a _ (by omega))) (by positivity)
private noncomputable def j5 M G (f : ℕ → ℝ) (j : ℕ):=if M≤j∧j≤G then f j/j else 0
private lemma j6 : ∀{M G f},(∀j∈Icc M G,0≤f j)→∀j,0≤j5 M G f j:=fun h j=>by
 dsimp[j5];split_ifs with g
 exacts[div_nonneg (h j (mem_Icc.mpr g)) j.cast_nonneg,le_rfl]
open Nat in
private lemma j7 : ∀{M G},1≤M→∀f k,h5 M G f k=hZ (j5 M G f) k:=fun{M G} a f k=>by
 induction k using Nat.strong_induction_on with|h k b=>
 rcases k with _|m;· simp[h7,hZ]
 refine mul_left_cancel₀ (by positivity:(↑(m+1):ℝ)≠0) ?_
 rw[h8 G a f m.succ_pos,j3];simp_rw[j5,mul_ite,ite_mul,mul_zero,zero_mul,←sum_filter,show
  (range (m+2)).filter (fun j=>M≤j∧j≤G)=Icc M (min (m+1) G)by
   ext;simp;omega]
 exact sum_congr rfl fun _ h=>by
  simp at h;rw[mul_div_cancel₀ _ (cast_ne_zero.mpr (by omega)),b _ (by omega)]
private lemma j8 {M G : ℕ} (hM : 1 ≤ M) {f : ℕ → ℝ} (hf : ∀ j ∈ Icc M G, 0 ≤ f j) :
 ∀k,0≤h5 M G f k:=fun k=>j7 hM f k▸j4 (j6 hf) k
private noncomputable def j9 (n : ℕ) : ℝ:=
 ∑j∈Icc 1 n,1/(j:ℝ)
private lemma ja (n : ℕ) (hn : 1 ≤ n) : ((n+1:ℕ):ℝ).log≤j9 n∧j9 n≤1+(n:ℝ).log:=by
 induction n,hn using Nat.le_induction with
 | base=>simpa[j9]using gr.2.le.trans (by norm_num)
 | succ m a b=>
  set t:ℝ:=↑(m+1);have o:0<t:=by positivity
  have d (x:ℝ) (p:0<x):x.log-t.log≤(x-t)/t:=(log_div p.ne' o.ne'▸log_le_sub_one_of_pos (div_pos p
   o)).trans_eq (div_sub_one o.ne')
  rw[j9,sum_Icc_succ_top m.succ_pos,←j9];exact⟨by
   linarith[b.1,(d ↑(m+2) (by positivity)).trans_eq (by push_cast[t];ring:_=1/t)],by
   linarith[b.2,(d m (mod_cast a)).trans_eq (by push_cast[t];ring:_=-(1/t))]⟩
open Nat in
private lemma jc : ∀u v:ℕ→ℝ,v 0=0→∀x k,HasDerivAt (fun t=>hZ (fun j=>u j+t*v j) k) (∑i∈range (
 k+1),v i*hZ (fun j=>u j+x*v j) (k-i)) x:=fun u v z x k=>by
 let c t:=hZ fun j=>u j+t*v j
 induction k using Nat.strong_induction_on with|h k a=>
 rcases k with _|m;· simpa[hZ,z]using hasDerivAt_const x (1:ℝ)
 simp_rw[hZ,div_eq_inv_mul];refine((HasDerivAt.fun_sum fun j _=>((((hasDerivAt_id' x).mul_const (v
  (j+1))).const_add (u (j+1))).const_mul ↑(j+1)).mul (a (m-j) (by omega))).const_mul (↑(m+1):
  ℝ)⁻¹).congr_deriv ?_
 rw[inv_mul_eq_div,div_eq_iff (by positivity),mul_comm _ (↑(m+1):ℝ)]
 simp_rw[one_mul,sum_add_distrib,mul_sum];let g i:=v i*(↑(m+1-i)*c x (m+1-i))
 rw[sum_comm' (t':=range (m+2)) (s':=fun i=>range (m+1-i)) fun _ _=>by simp;omega]
 refine(congrArg (_+·) (sum_congr rfl (g:=g) fun i _=>?_)).trans ?_
 · dsimp only[g];rw[j3,sum_range_succ',cast_zero,zero_mul,zero_mul,add_zero,mul_sum]
   exact sum_congr rfl fun j _=>by rw[show m-j-i=m+1-i-(j+1)by omega];ring
 rw[sum_range_succ' g];conv_rhs=>rw[sum_range_succ']
 simp only[g,z,zero_mul,mul_zero,add_zero,c];rw[←sum_add_distrib]
 exact sum_congr rfl fun _ h=>by
  rw[succ_sub_succ,cast_sub (Nat.lt_succ_iff.mp (mem_range.mp h))];push_cast;ring
private lemma jd : ∀a b,b 0=0→∀k,hZ (fun j=>a j+b j) k=∑m∈range (k+1),hZ a m*hZ b (k-m):=
 fun a b z k=>by
 set I:=range (k+1);let u t:=hZ fun j=>a j+t*b j
 let v t:=hZ fun j=>b j+t * -b j;let F t:=∑m∈I,u t m*v t (k-m)
 obtain⟨_,_,_,h⟩:=gj (f:=F) (g:=fun _=>0) fun t=>(HasDerivAt.fun_sum (u:=I) fun m _=>(jc a b z
  t m).mul (jc b _ (by simp[z]) t (k-m))).congr_deriv (by
   rw[sum_add_distrib];simp_rw[sum_mul,mul_sum,neg_mul,mul_neg,sum_neg_distrib]
   exact add_neg_eq_zero.mpr (((sum_comm' (t':=I) (s':=fun i=>Ico i (k+1)) fun _ _=>by
    simp[I];omega).trans (sum_congr rfl fun i _=>(sum_Ico_eq_sum_range _ _ _).trans
    (sum_congr rfl fun j _=>by
     rw[add_tsub_cancel_left,show k-(i+j)=k-j-i by omega];ring))).trans
    (sum_comm' (t':=I) (s':=fun i=>range (k+1-i)) fun _ _=>by simp[I];omega).symm))
 exact sub_eq_zero.mp (by
  rwa[show F 1=hZ (fun j=>a j+b j) k from(sum_eq_single k (fun m r _=>
  mul_eq_zero_of_right _ (by
   rcases e:k-m with _|_;exacts[absurd e (by
   have:=mem_range.mp r;omega),by simp[v,hZ]])) (by simp[I])).trans
  (by simp[u,v,hZ]),show F 0=∑m∈I,hZ a m*hZ b (k-m)by simp[F,u,v]]at h)
private lemma je : ∀{w},w 0=0→(∀j,0≤w j)→∀G,∑k∈range (G+1),hZ w k≤(∑j∈range (G+1),w j).exp:=
 fun{w} z v G=>by
 set I:=range (G+1);set S:=∑j∈I,w j;let c t:=hZ fun j=>t*w j
 let F t:=∑k∈I,c t k;let D t:=∑k∈I,∑i∈range (k+1),w i*c t (k-i)
 obtain⟨t,o,_,h⟩:=gj (f:=fun x=>(-x*S).exp*F x) (g:=fun t=>(-t*S).exp*(-1*S)*F t+(-t*S).exp*D t)
  fun t=>((hasDerivAt_id' t).neg.mul_const S).exp.mul (.fun_sum (u:=I) fun k _=>by
  simpa[c]using jc 0 w z t k)
 have u:D t≤S*F t:=by
  dsimp only[D];rw[sum_comm' (t':=I) (s':=fun i=>Ico i (G+1)) fun _ _=>by
   simp[I];omega,sum_mul]
  exact sum_le_sum fun i _=>by
   rw[sum_Ico_eq_sum_range,←mul_sum];simp_rw[add_tsub_cancel_left]
   exact g9 (gg (range_mono (by omega)) fun _ _=>j4 (fun j=>mul_nonneg o (v j)) _) (v i)
 rw[show F 0=1 from(sum_eq_single 0 (fun k _ e=>by cases k<;>simp_all [c,hZ])
  (by simp[I])).trans (by simp[c,hZ])]at h
 simp only[neg_zero,zero_mul,exp_zero,one_mul,neg_one_mul,exp_neg]at h
 simpa[F,c]using(inv_mul_le_one₀ (exp_pos S)).mp (by
  linarith[mul_nonpos_of_nonneg_of_nonpos (exp_nonneg (-t*S)) (sub_nonpos.mpr u),h.trans (by
   ring:_=(-t*S).exp*(D t-S*F t))]:S.exp⁻¹*F 1≤1)
private lemma jf {M G : ℕ} (hM : 1 ≤ M) {f : ℕ → ℝ} (hf : ∀ j ∈ Icc M G, 0 ≤ f j) :
 ∑k∈Icc 1 G,h5 M G f k≤(∑j∈Icc M G,f j/j).exp-1:=by
 have h:=je (if_neg (by omega):j5 M G f 0=0) (j6 hf) G
 simp only[j5,←sum_filter]at h;rw[show (range (G+1)).filter (fun j=>M≤j∧j≤G)=Icc M G by
  ext;simp,sum_congr rfl fun _ _=>(j7 hM f _).symm,sum_range_eq_add_Ico _
  (by omega:0<G+1),Ico_add_one_right_eq_Icc,h7]at h;linarith
open Nat in
private lemma jg {M G : ℕ} (hM : 2 ≤ M) {f : ℕ → ℝ}
 (hf : ∀ j ∈ Icc M G, 0 ≤ f j ∧ f j ≤ 1) {k : ℕ} (hk : 1 ≤ k) : h5 M G f k≤exp 1/(M-1:ℕ):=by
 set B:=exp 1/↑(M-1);have p:(0:ℝ)<↑(M-1):=mod_cast (by omega:0<M-1)
 have:1≤M*B:=by nlinarith[mul_div_cancel₀ (exp 1) p.ne',gl.1,(mod_cast M.sub_le 1:(↑(M-1):ℝ)≤M)]
 have c:=j8 (by omega) fun j h=>(hf j h).1
 induction k using Nat.strong_induction_on with|h n a=>
 rcases lt_or_ge n M with l|g;· rw[hO (by omega) _ hk l];positivity
 refine le_of_mul_le_mul_left ((h8 G (by omega) _ hk).trans_le ?_) (by positivity)
 refine(((sum_le_sum fun j h=>mul_le_of_le_one_left (c _) (hf j (Icc_subset_Icc_right (min_le_right
  _ _) h)).2).trans (gg (Icc_subset_Icc_right (min_le_left _ _)) fun _ _=>c _)).trans ?_).trans (
  by
   rw[cast_sub g];nlinarith[show 0<B by positivity]:1+↑(n-M)*B≤_)
 rw[show Icc M n=insert n (Icc M (n-1))by ext;simp;omega,sum_insert (by simp;omega),
  tsub_self,h7];exact add_le_add_right ((sum_le_sum fun j h=>a (n-j)
  (by simp at h;omega) (by simp at h;omega)).trans_eq
  (by simp[show n-1+1-M=n-M by omega])) 1
private noncomputable def jh (d : ℝ) (Q : Finset ℕ) (j : ℕ) : ℝ:=
 1/d*∑p∈Q,∑v∈(Icc 1 ⌊j*d/log 2⌋₊).filter (fun v=>(((j-1:ℕ):ℝ)*d).exp<(p^v:ℕ)∧((p^v:ℕ):
  ℝ)≤(j*d).exp),(p:ℝ).log/(p^v:ℕ)
private noncomputable def ji (d : ℝ) (M m : ℕ) : ℝ:=
 (-(m:ℝ)*d).exp*∏t∈Icc 1 m,(1+1/((t:ℝ)*M))
open ArithmeticFunction Nat in
private lemma jj {d : ℝ} (hd : 0 < d) {M G : ℕ} (hM : 2 ≤ M) (_hMG : M ≤ G) {Q : Finset ℕ}
 (hQ : ∀ p ∈ Q, p.Prime ∧ (M * d).exp < p) {v0 : ℝ} (hv : 0 ≤ v0) {f : ℕ → ℝ}
 (hf : ∀ j ∈ Icc M G, 0 ≤ f j)
 (ha : ∀ i ∈ Icc M (G - 1), jh d Q (i + 1) ≤ (1 + v0) * f i) {k : ℕ} (hk : k ≤ G) :
 (-(k:ℝ)*d).exp*semigroupCount Q (k*d).exp ≤ (((M+1:ℕ):ℝ)/M*d.exp*(1+v0))^(G/M) *
 ∑m∈range (k+1),ji d M m*h5 M G f (k-m):=by
 set c:ℝ:=↑(M+1)/M;set L:=c*d.exp*(1+v0);have O {x}:=exp_nonneg x
 let E (x:ℕ):=((x:ℝ)*d).exp;have q p h:=(hQ p h).1;have P:0≤ c:=by positivity
 have Y:c=1+1/M:=by push_cast[c];rw[add_div,div_self (by positivity)]
 have N:1≤L:=by
  dsimp[L];nlinarith[show 1≤ c by rw[Y];exact le_add_of_nonneg_right (by positivity),
   one_le_exp hd.le,mul_nonneg P d.exp_nonneg]
 let a (j:ℕ):ℝ:=c/j;let u:=j5 M G f;have V:=j6 hf;have X j:0≤a j:=by positivity
 let b j:=E j*L*u j;have Z j:0≤b j:=mul_nonneg (by positivity) (V j)
 have I:b 0=0:=by simp[b,u,j5]
 let R:=hZ fun j=>a j+b j;have w:=j4 fun j=>add_nonneg (X j) (Z j)
 have D x y (h:y≤x):E x=E (x-y)*E y:=by
  dsimp[E];rw[←exp_add,cast_sub h];congr 1;ring
 have A (g:ℕ→ℝ) n:∑j∈range (n+1),j*a j*g (n-j)=c*∑r∈range n,g r:=by
  rw[sum_range_succ',cast_zero,zero_mul,zero_mul,add_zero,mul_sum,←sum_range_reflect]
  exact sum_congr rfl fun j h=>by
   simp at h;dsimp[a];rw[mul_div_cancel₀ _
   (cast_ne_zero.mpr (by omega)),show n-(n-1-j+1)=j by omega]
 have U m:hZ a m=∏t∈Icc 1 m,(1+1/((t:ℝ)*M)):=by
  induction m with
  | zero=>simp[hZ]
  | succ m g=>
   refine mul_left_cancel₀ (by positivity:(↑(m+1):ℝ)≠0) ?_
   rw[j3,A,sum_range_succ,mul_add,←A,←j3,g,prod_Icc_succ_top m.succ_pos,Y]
   push_cast;field_simp;ring
 have B n (k:n≤G):semigroupCount Q (E n)≤R n:=by
  induction n using Nat.strong_induction_on with|h n ih=>
  rcases lt_or_ge M n with h|h;swap
  · have l:=single_le_sum (f:=fun m=>hZ a m*hZ b (n-m))
     (fun _ _=>mul_nonneg (j4 X _) (j4 Z _)) (self_mem_range_succ n)
    exact((show semigroupCount Q (E n)≤1 by
     rw[semigroupCount];exact_mod_cast (card_le_card (t:={1}) fun x m=>mem_singleton.mpr (by
      have⟨⟨p,s⟩,y⟩:=(g7 O).mp m;by_contra e
      linarith[(hQ _ (s (mem_primeFactors.mpr ⟨minFac_prime e,x.minFac_dvd,p.ne'⟩))).2,((mod_cast
       le_of_dvd p x.minFac_dvd:(x.minFac:ℝ)≤x).trans y).trans (exp_le_exp.mpr (gd (cast_le.mpr
       h) hd.le))])).trans (by simp)).trans
     ((qD fun _ _=>le_add_of_nonneg_right (by positivity)).trans_eq (U n).symm)).trans
     (by simpa[hZ,R,←jd a b I n]using l)
  have T {y}(o:0≤y) r:let f r:=((range (r+1)).filter fun m:ℕ=>y≤ m*d).card;r*d≤y+d*f r:=by
   intro f;induction r with
   | zero=>rw[cast_zero,zero_mul];positivity
   | succ r _=>
    have:0≤d*f r:=by positivity
    dsimp only[f]at this ⊢;rw[range_add_one,filter_insert];split_ifs with g
    · rw[card_insert_of_notMem (by simp)];push_cast;linarith
    · push_cast at g ⊢;linarith
  set S:=semigroupLe Q (E n);set H:=Icc M (n-1)
  have K:↑(n-1)*d*S.card≤(∑x∈S,(x:ℝ).log)+d*∑r∈range n,R r:=by
   refine((by simp[mul_comm]:_=∑_∈S,↑(n-1)*d).trans_le (sum_le_sum fun x m=>T (log_nonneg (
    one_le_cast.mpr ((g7 O).mp m).1.1)) (n-1))).trans ?_
   simp_rw[←sum_boole];rw[sum_add_distrib,←mul_sum,Nat.sub_add_cancel (by omega),sum_comm]
   gcongr with r m;rw[sum_boole];exact(cast_le.mpr (card_le_card fun _ x=>by
    have s:=((g7 O).mp (mem_filter.mp x).1).1;exact(g7 O).mpr ⟨s,(log_le_iff_le_exp (
     mod_cast s.1)).mp (mem_filter.mp x).2⟩)).trans
    (ih r (mem_range.mp m) (by simp at m;omega))
  let W i:=E (i+1)*R (n-i);have F i:0≤W i:=mul_nonneg O (w _)
  have J:∑x∈S,(x:ℝ).log≤d*∑i∈H,W i*jh d Q (i+1):=(((by
   simp_rw[←vonMangoldt_sum,←sum_divisorsAntidiagonal fun x _=>vonMangoldt x,
    sum_divisorsAntidiagonal' fun x _=>vonMangoldt x];exact(gG (O:0≤E n) (fun x _=>vonMangoldt x)
    fun _ _=>vonMangoldt_nonneg).trans_eq (sum_congr rfl fun _ _=>by
    rw[sum_const,nsmul_eq_mul,mul_comm]):∑x∈S,(x:ℝ).log≤_).trans
   (gH q (O:0≤E n) fun _=>cast_nonneg _)).trans (sum_le_sum fun p m=>g9
   ((sum_le_sum fun v y=>by
   have⟨c,j⟩:=mem_Icc.mp y;set z:ℝ:=↑(p^v);set t:=z.log/d
   have o:0<z:=cast_pos.mpr (pow_pos (q p m).pos _)
   have l (x:ℕ):(x:ℝ)<t↔E x<z:=(lt_div_iff₀ hd).trans (lt_log_iff_exp_lt o)
   have r (x:ℕ):t≤x↔z≤E x:=(div_le_iff₀ hd).trans (log_le_iff_le_exp o)
   have:M<⌈t⌉₊:=lt_ceil.mpr ((l M).mpr ((hQ p m).2.trans_le (cast_le.mpr (Nat.le_self_pow (by
    omega:v≠0) p))))
   have:⌈t⌉₊≤n:=ceil_le.mpr ((r n).mpr ((cast_le.mpr ((Nat.pow_le_pow_right (q p m).pos j).trans (
    pow_log_le_self p (floor_pos.mpr (one_le_exp (by positivity))).ne'))).trans (floor_le O)))
   set i:=⌈t⌉₊-1;have s:E i<z:=(l i).mp (lt_of_not_ge fun g=>by
    have:=ceil_le.mpr g;omega)
   have e:z≤E (i+1):=(r _).mp (by rw[Nat.sub_add_cancel (by omega)];exact le_ceil t)
   refine le_trans ?_ (single_le_sum (f:=fun s=>if v∈(Icc 1 ⌊↑(s+1)*d/Real.log 2⌋₊).filter
    (fun v:ℕ=>E s<(p^v:ℕ)∧((p^v:ℕ):ℝ)≤E (s+1))then W s*z⁻¹ else 0)
    (fun s _=>by have:=F s;split_ifs<;>positivity) (by simp[H];omega:i∈H))
   rw[if_pos (mem_filter.mpr ⟨mem_Icc.mpr ⟨c,le_floor ((le_div_iff₀ (log_pos one_lt_two)).mpr (by
    simpa[E,Real.log_pow]using(log_le_log (by positivity) ((cast_le.mpr (Nat.pow_le_pow_left (q p
     m).two_le v)).trans e))))⟩,s,e⟩),←div_eq_mul_inv,le_div_iff₀ o]
   exact(gd ((cast_le.mpr (card_le_card (filter_subset_filter _ (Icc_subset_Icc_right
    (floor_mono ((div_le_iff₀ o).mpr ((D n i (by omega)).trans_le (g9 s.le O)))))))).trans
    (ih (n-i) (by omega) (by omega))) o.le).trans (by rw[mul_comm];exact gd e (w _))).trans
   (sum_comm.trans_le (sum_le_sum fun i _=>(sum_filter _ _).symm.trans_le ((mul_sum _ _
    _).symm.trans_le (g9 (gg (fun _ g=>(mem_filter.mp g).2) fun _ _=>by positivity) (F i))))))
   (log_nonneg (mod_cast (q p m).one_le)))).trans_eq (by
   simp_rw[jh,mul_sum];rw[sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>sum_congr
    rfl fun _ _=>by
     rw[mul_left_comm d,←mul_assoc d,mul_one_div_cancel hd.ne',div_eq_mul_inv];ring)
  refine le_of_mul_le_mul_left ((le_of_mul_le_mul_right (by
   have:(n:ℝ)≤ c*↑(n-1):=by
    rw[Y,cast_sub (by omega:1≤n)]
    nlinarith[mul_one_div_cancel (by positivity:(M:ℝ)≠0),(mod_cast h:(M:ℝ)+1≤n)]
   nlinarith[gd this (cast_nonneg S.card)]:(n:ℝ)*S.card*d≤(c*(∑r∈range n,R r)+c*∑i∈H,W i*jh d
    Q (i+1))*d)
   hd).trans ?_) (cast_pos.mpr (by omega))
  rw[j3,mul_sum H];simp_rw[mul_add,add_mul];rw[sum_add_distrib,A R n]
  exact add_le_add_right ((sum_le_sum fun j m=>by
   have⟨p,_⟩:=mem_Icc.mp m;have g:M≤j∧j≤G:=⟨p,by omega⟩
   refine(g9 (g9 (ha j (mem_Icc.mpr ⟨p,by omega⟩)) (F j)) P).trans_eq (show _=(j:ℝ)*b j*R (n-
    j)by
     simp only[b,u,j5,if_pos g,W,L]
     rw[D (j+1) j (by omega),add_tsub_cancel_left,show E 1=d.exp by simp[E],
      mul_left_comm (j:ℝ),mul_div_cancel₀ _ (cast_ne_zero.mpr (by omega))];ring)).trans
   (gg (fun _ m=>mem_range.mpr (by simp[H]at m;omega))
    fun _ _=>mul_nonneg (mul_nonneg (cast_nonneg _) (Z _)) (w _))) _
 have C n:hZ b n≤E n*L^(n/M)*hZ u n:=by
  induction n using Nat.strong_induction_on with|h n o=>
  rcases n with _|t;· simp[E,hZ]
  refine le_of_mul_le_mul_left ?_ (cast_pos.mpr t.succ_pos)
  rw[j3,mul_left_comm,j3,mul_sum];refine sum_le_sum fun j h=>?_
  by_cases g:M≤j∧j≤G;swap;· simp[b,u,j5,g]
  have:L^((t+1-j)/M)*L≤L^((t+1)/M):=by
   rw[←pow_succ,←add_div_right _ (by omega:0<M)]
   exact pow_le_pow_right₀ N (Nat.div_le_div_right (by simp at h;omega))
  exact(g9 (o _ (by omega)) (mul_nonneg j.cast_nonneg (Z j))).trans (by
   dsimp[b];rw[D (t+1) j (Nat.lt_succ_iff.mp (mem_range.mp h))]
   exact((gd this (by have:=V j;have:=j4 V (t+1-j);positivity:
    0≤E (t+1-j)*E j*j*u j*hZ u (t+1-j))).trans_eq' (by ring)).trans_eq (by ring))
 refine(g9 ((B k hk).trans_eq (jd a b I k)) O).trans ?_
 rw[mul_sum,mul_sum];exact sum_le_sum fun m h=>(g9 (g9 ((C (k-m)).trans (gd (g9 (
  pow_le_pow_right₀ N (Nat.div_le_div_right (by omega:k-m≤G))) O) (j4 V _))) (j4 X m))
  O).trans_eq (by
  rw[U m,ji,j7 (by omega) f (k-m),show (-(m:ℝ)*d).exp=(-(k:ℝ)*d).exp*E (k-m)by
   dsimp[E];rw[←exp_add,cast_sub (Nat.lt_succ_iff.mp (mem_range.mp h))];congr 1;ring]
  dsimp only[u];ring)
open Nat in
private lemma jk {M0 J L0 L : ℕ} (_hM0 : 1 ≤ M0) (hMJ : M0 < J) (hL0 : 2 ≤ L0) (_hL : 1 ≤ L)
 {f fb : ℕ → ℝ} (hf : ∀ j ∈ Icc (M0 * L0 + 1) (J * L0), 0 ≤ f j ∧ f j ≤ 1)
 (hfb : ∀ h < J - M0, ∀ j ∈ Icc ((M0 + h) * L0 + 1) ((M0 + h + 1) * L0),
 fb j = (∑ i ∈ Icc ((M0 + h) * L0 + 1) ((M0 + h + 1) * L0), f i / i) /
 ∑ i ∈ Icc ((M0 + h) * L0 + 1) ((M0 + h + 1) * L0), 1 / (i : ℝ))
 {k : ℕ} (hkl : L ≤ k) (hkh : k ≤ J * L0) : let M:=M0*L0;let G:=J*L0
    |1/(L:ℝ)*(∑l∈range L,h5 (M+1) G f (k-l)) -
      1/L*∑l∈range L,h5 (M+1) G fb (k-l)| ≤
      2*L0*(j9 G-j9 M).exp/(L*(M+1:ℕ)):=by
 intro M G;have:=hkh;set K:=M+1;set B:=J-M0;set S:=j9 G-j9 M
 let A h:=(M0+h)*L0+1;let I h:=Icc (A h) ((M0+h+1)*L0);have o:0<L0:=by omega
 have s {h}(l:h<B):I h⊆Icc K G:=fun _ m=>by
  simp only[I,A,mem_Icc]at m ⊢;exact⟨by dsimp[K,M];nlinarith,
   m.2.trans (Nat.mul_le_mul_right L0 (by omega))⟩
 have p {h}(l:h<B):0<∑i∈I h,1/(i:ℝ):=sum_pos (fun _ x=>by
  have:=(mem_Icc.mp (s l x)).1;exact one_div_pos.mpr (mod_cast (by omega:0<_)))
  ⟨_,mem_Icc.mpr ⟨le_rfl,by dsimp[A];nlinarith⟩⟩
 have v {j}(h:j∈Icc K G):(j-1)/L0-M0<B∧j∈I ((j-1)/L0-M0):=by
  have⟨_,_⟩:=mem_Icc.mp h;have d:=(le_div_iff_mul_le o).mpr (by omega:M≤j-1)
  exact⟨by have:=(div_lt_iff_lt_mul o).mpr (by omega:j-1<G);omega,mem_Icc.mpr (by
   have:=div_add_mod' (j-1) L0;have:=mod_lt (j-1) o
   simp only[A,Nat.add_sub_of_le d,Nat.add_one_mul];omega)⟩
 have b j (h:j∈Icc K G):0≤fb j∧fb j≤1:=by
  have⟨l,m⟩:=v h;rw[hfb _ l j m];exact⟨div_nonneg (sum_nonneg fun i x=>div_nonneg (hf i (s l x)).1
   i.cast_nonneg) (p l).le,(div_le_one (p l)).mpr (sum_le_sum fun i x=>kD (
   hf i (s l x)).2 i.cast_nonneg)⟩
 let u:=j5 K G fb;let w:=j5 K G fun j=>f j-fb j;let P n:=∑j∈range n,w j
 have z {t}(h:∀j∈t,¬(K≤j∧j≤G)):∑j∈t,w j=0:=sum_eq_zero fun _ m=>if_neg (h _ m)
 have Z d (h:d≤B):P (A d)=0:=by induction d with
 | zero=>exact z fun _ m=>by simp[A]at m;omega
 | succ d a=>
  set r:=(∑i∈I d,f i/i)/∑i∈I d,1/(i:ℝ);have l:d<B:=by omega
  rw[←a l.le,←sub_eq_zero,←sum_Ico_eq_sub w (by dsimp[A];nlinarith),
   show Ico (A d) (A (d+1))=I d by
    ext;simp only[I,A,mem_Ico,mem_Icc,←add_assoc,Nat.lt_succ_iff],
    sum_congr (rfl:I d=I d) fun j x=>(by
     dsimp[w,j5];rw[if_pos (mem_Icc.mp (s l x)),show fb j=r from hfb d l j x];ring:
     w j=f j/j-r*(1/j)),
    sum_sub_distrib,←mul_sum,div_mul_cancel₀ _ (p l).ne',sub_self]
 have Q n : |P n| ≤L0/K:=by
  by_cases a:n≤K
  · rw[show P n=0 from z fun _ m=>by have:=mem_range.mp m;omega,abs_zero];positivity
  by_cases g:G<n
  · rw[←sub_zero (P n),←(by simpa[A,B,G,Nat.add_sub_of_le hMJ.le]using Z B le_rfl:
     P (G+1)=0),←sum_Ico_eq_sub w g,z fun _ m=>by have:=mem_Ico.mp m;omega,abs_zero]
    positivity
  have⟨l,m⟩:=v (j:=n) (by simp;omega);have:=mem_Icc.mp m
  rw[←sub_zero (P n),←Z _ l.le,←sum_Ico_eq_sub w (by omega)]
  refine(((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _=>show _≤1/(K:ℝ)by
   dsimp[w,j5];split_ifs with y;swap;· simp
   have q:=mem_Icc.mpr y;have:=hf j q;have:=b j q;rw[abs_div,abs_cast]
   exact div_le_div₀ zero_le_one (abs_le.mpr ⟨by linarith,by linarith⟩) (by positivity) (mod_cast
    y.1))).trans_eq
   (by rw[sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div])).trans
   (by gcongr;exact_mod_cast (by dsimp[A]at this ⊢;rw[Nat.add_one_mul]at this;omega))
 obtain⟨x,_,_,e⟩:=gj fun t=> .fun_sum (u:=range L) fun l _=>jc u w (if_neg (by omega)) t (k-l)
 have V j:0≤u j+x*w j∧u j+x*w j≤j5 K G (fun _=>1) j:=by
  dsimp[u,w,j5];split_ifs with h;swap;· simp
  have m:=mem_Icc.mpr h;have:=hf j m;have:=b j m;rw[←mul_div_assoc,←add_div]
  exact⟨div_nonneg (by nlinarith) j.cast_nonneg,kD (by nlinarith)
   j.cast_nonneg⟩
 have N:=j4 fun j=>(V j).1;set R:=range (k+1)
 simp only[one_mul,zero_mul,add_zero]at e
 rw[←mul_sub,abs_mul,abs_of_nonneg (by positivity),one_div_mul_eq_div,show 2*(L0:ℝ)*S.exp/(L*K)=
  S.exp*(L0/K+L0/K)/L by ring]
 have c:1≤K:=M.succ_pos
 simp_rw[fun l=>(j7 c f l).trans (congrArg (hZ · l) (funext fun j=>
  show j5 K G f j=u j+w j by dsimp[u,w,j5];split_ifs<;>ring)),j7 c fb]
 rw[e,sum_congr rfl fun l _=>(sum_range_reflect _ _).symm.trans (sum_congr rfl fun _ h=>by
   rw[Nat.add_sub_cancel,Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp h)),mul_comm]),
  sum_comm' (t':=R) (s':=fun m=>range (min L (k-m+1))) fun _ _=>by simp[R];omega]
 rw[sum_congr rfl fun m _=>by
  rw[←mul_sum,←sum_range_reflect,
   sum_congr rfl fun j h=>congrArg w (by simp at h;omega:_=k-m+1-L+j),
   show min L (k-m+1)=k-m+1-(k-m+1-L)by omega,←sum_Ico_eq_sum_range,
   sum_Ico_eq_sub w (sub_le _ _)]]
 gcongr
 exact(((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _=>by
  rw[abs_mul,abs_of_nonneg (N m)]
  exact g9 ((abs_sub _ _).trans (add_le_add (Q _) (Q _))) (N m))).trans_eq (sum_mul _ _
   _).symm).trans (gd ((je (by simp[u,w,j5]) (fun j=>(V j).1) k).trans (exp_le_exp.mpr (((
   sum_le_sum (s:=R) fun j _=>(V j).2).trans_eq (sum_filter _ _).symm).trans ((gg (t:=Icc K G) (
   fun _ h=>mem_Icc.mpr (mem_filter.mp h).2) fun _ _=>by positivity).trans_eq (by
   simp only[S,K,M,G,j9,←Ico_add_one_right_eq_Icc,←sum_Ico_consecutive _ (by omega:1≤M0*L0+1) (
    add_le_add_left (Nat.mul_le_mul_right L0 hMJ.le) 1),add_sub_cancel_left]))))) (by positivity))
private noncomputable def jn (M J : ℕ):=stepFun (J-M) fun i=>((M+i:ℕ):ℝ)/J
private noncomputable def jo (M J : ℕ) (V : ℕ → ℝ):=stepVolterra ((M:ℝ)/J) (jn M J V)
private lemma jq {f : ℝ → ℝ} {c a b : ℝ} (m : Measurable f) (h : ∀ u, 0 ≤ f u ∧ f u ≤ c) :
 IntegrableOn f (Set.Ioc a b):=gB m fun u _=>(norm_of_nonneg (h u).1).trans_le (h u).2
private lemma jr (d : ℝ) (f : ℝ → ℝ) :
 ∀k m:ℕ,k≤ m→∀v≤(k+1:ℝ)*d,volterraStage m d f v=volterraStage k d f v
 | 0,0,_,_,_=>rfl
 | 0,_+1,_,_,h=>if_neg fun _=>by norm_num at h;linarith | _+1,0,_,_,_=>by omega
 | k+1,m+1,_,_,h=>by
  simp only[volterraStage];split_ifs <;> first | rfl | congr 2
  exact setIntegral_congr_fun measurableSet_Ioc fun u s =>
   congrArg (f u * ·) (jr d f k m (by omega) _ (by push_cast at h;linarith[s.1]))
private noncomputable def jt (δ : ℝ) (ψ : ℝ → ℝ) (v : ℝ) : ℝ:=
 if v≤2*δ then 0 else ∫u in Set.Ioc δ (v-δ),ψ u*stepVolterra δ ψ (v-u)
private lemma ke {δ : ℝ} (hδ : 0 < δ) (ψ : ℝ → ℝ) {v : ℝ} (hv1 : δ < v) (hv2 : v ≤ 1) :
 v*stepVolterra δ ψ v=ψ v +
 if v≤2*δ then 0 else ∫u in Set.Ioc δ (v-δ),ψ u*stepVolterra δ ψ (v-u):=by
 rw[stepVolterra];set c := ⌈1/δ⌉₊;have h:v≤((c-1:ℕ)+1:ℝ)*δ:=by
  rw[←Nat.cast_add_one,Nat.sub_add_cancel (Nat.ceil_pos.mpr (by positivity))]
  linarith[(div_le_iff₀ hδ).mp (Nat.le_ceil (1/δ))]
 rw[jr δ ψ _ c (by omega) v h,←jr δ ψ _ (c+1) (by omega) v h,volterraStage,
  if_pos ⟨hv1,hv2⟩,mul_div_cancel₀ _ (by linarith)];rfl
private lemma kf {δ : ℝ} (hδ : 0 < δ) {ψ : ℝ → ℝ}
 (hψ : ∀ u, δ < u → u ≤ 1 → 0 ≤ ψ u ∧ ψ u ≤ 1) (v : ℝ) : (v≤δ∨1<v→ stepVolterra δ ψ v=0) ∧
 0≤ stepVolterra δ ψ v∧stepVolterra δ ψ v≤1/δ:=by
 refine⟨fun h=>by rw[stepVolterra];cases ⌈1/δ⌉₊ with
  | zero=>rfl | succ=>exact if_neg fun _=>by rcases h with _ | _ <;> linarith,
  (?_:∀k u,0≤volterraStage k δ ψ u∧volterraStage k δ ψ u≤1/δ) _ v⟩
 intro k;induction k with | zero=>simp[volterraStage,hδ.le] | succ k ih =>
  intro u;rw[volterraStage];exact if h:δ<u∧u≤1 then by
   have := hψ u h.1 h.2;let q {I:ℝ} (_:0≤I) (_:I*δ≤u-δ) :
    0≤(ψ u+I)/u∧(ψ u+I)/u≤1/δ :=
    ⟨div_nonneg (by linarith) (by linarith),(div_le_div_iff₀ (by linarith) hδ).mpr (by nlinarith)⟩
   rw[if_pos h];split_ifs;· exact q le_rfl (by linarith)
   refine q (setIntegral_nonneg measurableSet_Ioc fun _ m =>
    mul_nonneg (hψ _ m.1 (by linarith[m.2])).1 (ih _).1) ?_
   by_cases i:IntegrableOn (fun t=>ψ t*volterraStage k δ ψ (u-t)) (Set.Ioc δ (u-δ))
   · exact(kR (gC (by linarith) i fun _ m=>(mul_le_of_le_one_left
      (ih _).1 (hψ _ m.1 (by linarith[m.2])).2).trans (ih _).2) hδ.le).trans
      (by rw[mul_assoc,one_div_mul_cancel hδ.ne'];linarith)
   · rw[integral_undef i];linarith
  else by simp[h,hδ.le]
open intervalIntegral in
private lemma kj {δ lam : ℝ} (hδ : 0 < δ) (hlam : 1 ≤ lam)
 (ψ ψ_hat : ℝ → ℝ) (hhat : ∀ w, lam * δ < w → w ≤ 1 → ψ_hat w = ψ (w / lam)) :
 ∀w≤1,stepVolterra (lam*δ) ψ_hat w=lam⁻¹*stepVolterra δ ψ (w/lam):=by
 have p:0<lam:=by linarith
 have st (k:ℕ) {u} (w:u≤1) :
   volterraStage k (lam*δ) ψ_hat u=lam⁻¹*volterraStage k δ ψ (u/lam):=by
  induction k generalizing u with | zero=>simp[volterraStage] | succ k ih =>
   have c:u/lam≤2*δ↔u≤2*(lam*δ):=by rw[div_le_iff₀' p,mul_left_comm]
   rw[volterraStage,volterraStage];exact if h:lam*δ<u∧u≤1 then by
    rw[if_pos h,if_pos (show δ<_∧_ from ⟨(lt_div_iff₀' p).mpr h.1,(div_le_one p).mpr
     (w.trans hlam)⟩),hhat u h.1 h.2,inv_mul_eq_div,div_div,div_mul_cancel₀ _ p.ne']
    congr 2;simp only[c];split_ifs with g;· rfl
    have l:δ≤u/lam-δ:=by linarith[mt c.mp g]
    rw[←integral_of_le (by linarith),←integral_of_le l,show u-lam*δ=lam*(u/lam-δ)
     by rw[mul_sub,mul_div_cancel₀ _ p.ne'],←smul_integral_comp_mul_left,smul_eq_mul,
     integral_congr_ae (.of_forall fun s m =>
      show _=lam⁻¹*(ψ s*volterraStage k δ ψ (u/lam-s)) by
      rw[Set.uIoc_of_le l] at m;rw[hhat _ (by nlinarith[m.1]) (by
       nlinarith[m.2,mul_div_cancel₀ u p.ne']),ih (by nlinarith[m.1]),sub_div,
       mul_div_cancel_left₀ _ p.ne',mul_left_comm]),intervalIntegral.integral_const_mul,
     mul_inv_cancel_left₀ p.ne']
   else by rw[if_neg h,if_neg fun q=>h ⟨(lt_div_iff₀' p).mp q.1,w⟩,mul_zero]
 intro w hw;rw[stepVolterra,st _ hw,stepVolterra,jr δ ψ _ _ (Nat.ceil_mono
  (one_div_le_one_div_of_le hδ (le_mul_of_one_le_left hδ.le hlam))) _ ((div_le_iff₀' p).mpr
  (by linarith[mul_pos p hδ,(div_le_iff₀ (mul_pos p hδ)).mp (Nat.le_ceil (1/(lam*δ))),
   mul_left_comm lam (⌈1/(lam*δ)⌉₊ + 1:ℝ) δ]))]
private lemma ju {H : ℕ} {z : ℕ → ℝ} (hz : StrictMonoOn z (Set.Iic H)) (val : ℕ → ℝ) {i : ℕ}
 (hi : i < H) {v : ℝ} (v1 : z i < v) (v2 : v ≤ z (i + 1)) : stepFun H z val v=val i:=
 (sum_eq_single i (fun _ j n=>if_neg fun _=>(lt_or_gt_of_ne n).elim
  (fun c=>by linarith[hz.monotoneOn (by omega : _≤H) hi.le c])
  fun c=>by linarith[hz.monotoneOn (by omega : _≤H) (mem_range.mp j).le c])
  fun h=>(h (mem_range.mpr hi)).elim).trans (if_pos ⟨v1,v2⟩)
private lemma jv {H : ℕ} {z : ℕ → ℝ} {v : ℝ} (v0 : z 0 < v) (vH : v ≤ z H) :
 ∃i<H,z i<v∧v≤z (i+1):=by
 induction H with | zero=>linarith | succ k ih=>exact if h:v≤z k then
  let ⟨i,a,b⟩:=ih h;⟨i,by omega,b⟩ else ⟨k,k.lt_succ_self,lt_of_not_ge h,vH⟩
private lemma jw {H : ℕ} {z : ℕ → ℝ} (hz : StrictMonoOn z (Set.Iic H)) {val : ℕ → ℝ}
 (hv : ∀ i ∈ range H, 0 ≤ val i ∧ val i ≤ 1) (v : ℝ) : 0≤ stepFun H z val v∧stepFun H z val v≤1:=
 if h:z 0<v∧v≤z H then let ⟨i,l,a,b⟩:=jv h.1 h.2
  ju hz val l a b▸hv i (mem_range.mpr l)
 else by rw[stepFun,sum_eq_zero fun i r=>if_neg fun g=>h (by
  have l:=mem_range.mp r;exact⟨(hz.monotoneOn H.zero_le l.le i.zero_le).trans_lt g.1,
   g.2.trans (hz.monotoneOn (by omega : _≤H) (by omega : H≤H) l.succ_le)⟩)];norm_num
private lemma jx (H : ℕ) (z val : ℕ → ℝ) : Measurable (stepFun H z val):=
 measurable_sum _ fun _ _ => .ite measurableSet_Ioc measurable_const measurable_const
private lemma kk (δ : ℝ) (H : ℕ) (z val : ℕ → ℝ) : Measurable (stepVolterra δ (stepFun H z val)):=by
 set f:=stepFun H z val;have := jx H z val
 refine(?_:∀k,Measurable (volterraStage k δ f)) _;intro k;induction k with
 | zero=>exact measurable_const | succ k ih =>
  refine .ite measurableSet_Ioc ((this.add (.ite measurableSet_Iic measurable_const ?_)).div
   measurable_id) measurable_const
  have m:Measurable fun x:ℝ×ℝ =>
    if x.2∈Set.Ioc δ (x.1-δ) then f x.2*volterraStage k δ f (x.1-x.2) else 0 :=
   .ite ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd
    (measurable_fst.sub measurable_const))) (by fun_prop) measurable_const
  simpa only[←integral_indicator measurableSet_Ioc,Set.indicator] using
   (m.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable
open intervalIntegral in
private lemma km {δ : ℝ} (hδ : 0 < δ) {H : ℕ} {z val : ℕ → ℝ}
 (hz0 : z 0 = δ) (hzH : z H = 1) (hz : StrictMonoOn z (Set.Iic H))
 (hval : ∀ i ∈ range H, 0 ≤ val i ∧ val i ≤ 1) {v w : ℝ} (_hv : δ < v) (hvw : v ≤ w) (hw : w ≤ 1) :
 |jt δ (stepFun H z val) w-jt δ (stepFun H z val) v| ≤ ((H:ℝ)+2)/δ*(w-v):=by
 set f:=stepFun H z val;set g:=stepVolterra δ f;have p:=jw hz hval
 have b:=kf hδ fun t _ _=>p t
 have gq {a c}:IntegrableOn g (Set.Ioc a c):=jq (kk ..) fun u =>
  (b u).2
 let I x y:=∫t in x..y,g t
 let ad a c e:I a c+I c e=I a e:=integral_add_adjacent_intervals ⟨gq,gq⟩ ⟨gq,gq⟩
 let fe {y} (_:y≤1):jt δ f y=∑i∈range H,val i*I (y-z (i+1))
   (y-z i):=by
  have q {a c}:IntegrableOn (fun u=>f u*g (y-u)) (Set.Ioc a c):=jq ((jx ..).mul
   ((kk ..).comp (by fun_prop))) fun u=>⟨mul_nonneg (p u).1 (b _).2.1,
    (mul_le_of_le_one_left (b _).2.1 (p u).2).trans (b _).2.2⟩
  rw[show jt δ f y=∫u in z 0..z H,f u*g (y-u) by
   rw[jt,hz0,hzH,integral_of_le (by linarith),eq_comm]
   refine(setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (s:=Set.Ioc δ (y-δ))
    nullMeasurableSet_Ioc (fun _ s=>⟨s.1,by linarith[s.2]⟩) (.of_forall fun _ s =>
     mul_eq_zero_of_right _ ((b _).1 (.inl (by linarith[not_le.mp fun c=>s.2 ⟨s.1.1,c⟩]))))
    ).trans ?_
   split_ifs with c;exacts [setIntegral_eq_zero_of_forall_eq_zero fun _ s =>
    False.elim (by linarith[s.1,s.2]),rfl],←sum_integral_adjacent_intervals fun _ _=>⟨q,q⟩]
  refine sum_congr rfl fun i l => ?_;have r:=mem_range.mp l;dsimp[I]
  rw[←integral_comp_sub_left g y,←intervalIntegral.integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ s=>by
   rw[Set.uIoc_of_le (hz (by omega : i≤H) (by omega : _≤H) i.lt_succ_self).le] at s
   exact congrArg (· * _) (ju hz val r s.1 s.2))
 let d i:=I (v-z i) (w-z i);have ib i:0≤d i∧d i≤(w-v)/δ:=by
  rw[show d i=_ from integral_of_le (by linarith)];exact⟨setIntegral_nonneg measurableSet_Ioc
   fun _ _=>(b _).2.1,(gC (by linarith) gq fun _ _=>(b _).2.2).trans_eq (by ring)⟩
 rw[fe hw,fe (hvw.trans hw),←sum_sub_distrib,div_mul_eq_mul_div];grw [abs_sum_le_sum_abs,
  sum_le_sum fun i l=>show _≤(w-v)/δ by
   rw[←mul_sub,abs_mul,abs_of_nonneg (hval i l).1,show _-_=d i-d (i+1) by
    linarith[ad (v-z (i+1)) (w-z (i+1)) (w-z i),ad (v-z (i+1)) (v-z i) (w-z i)]]
   exact(mul_le_of_le_one_left (abs_nonneg _) (hval i l).2).trans (abs_le.mpr
    ⟨by linarith[(ib i).1,(ib (i+1)).2],by linarith[(ib i).2,(ib (i+1)).1]⟩)]
 rw[sum_const,card_range,nsmul_eq_mul,←mul_div_assoc];gcongr;linarith
private lemma jy {f : ℝ → ℝ} {d : ℝ} (p : 0 ≤ d) {a b : ℕ}
 (i : IntegrableOn f (Set.Ioc (a * d) (b * d))) {u : ℕ → ℝ}
 (h : ∀ j ∈ Icc (a + 1) b, ∀ t ∈ Set.Ioc (((j - 1 : ℕ) : ℝ) * d) (j * d), u j ≤ f t) :
 d*∑j∈Icc (a+1) b,u j≤∫t in Set.Ioc ((a:ℝ)*d) (b*d),f t:=by
 let l {x y:ℕ} (_:x≤y):(x:ℝ)*d≤y*d:=by gcongr
 exact if w:a≤b then by
  have q {j} (m:j∈Icc (a+1) b):IntegrableOn (fun t => -f t)
    (Set.Ioc ((j-1:ℕ)*d) (j*d)) :=
   i.neg.mono_set (Set.Ioc_subset_Ioc (l (by have := (mem_Icc.mp m).1;omega)) (l (mem_Icc.mp m).2))
  rw[←neg_le_neg_iff,←integral_neg,gD p w fun _ m=>q m,mul_sum,←sum_neg_distrib]
  exact sum_le_sum fun j m=>(gC (l (by omega)) (q m) fun t s=>neg_le_neg (h j m t s)
   ).trans_eq (by rw[Nat.cast_sub (by have := (mem_Icc.mp m).1;omega)];push_cast;ring)
 else by rw[Set.Ioc_eq_empty (not_lt.mpr (l (by omega))),Icc_eq_empty (by omega)];simp
private lemma kn {δ : ℝ} (hδ : 0 < δ) {H : ℕ} {z val : ℕ → ℝ}
 (hz0 : z 0 = δ) (hzH : z H = 1) (hz : StrictMonoOn z (Set.Iic H))
 (hval : ∀ i ∈ range H, 0 ≤ val i ∧ val i ≤ 1)
 {i : ℕ} (hi : i < H) {v w : ℝ} (hvi : z i < v) (hvw : v ≤ w) (hwi : w ≤ z (i + 1)) :
 |stepVolterra δ (stepFun H z val) w-stepVolterra δ (stepFun H z val) v| ≤ ((H:ℝ)+3)/δ^2*(w-v):=by
 set f:=stepFun H z val;set g:=stepVolterra δ f
 have z0:δ≤z i:=hz0▸hz.monotoneOn H.zero_le hi.le i.zero_le
 have z1:z (i+1)≤1:=hzH▸hz.monotoneOn (by omega : _≤H) (by omega : H≤H) hi.succ_le
 have b:=(kf hδ (fun u _ _=>jw hz hval u) v).2
 let eq {x} (a:z i<x) (c:x≤z (i+1)):x*g x=val i+jt δ f x :=
  (ke hδ f (z0.trans_lt a) (c.trans z1)).trans (congrArg (· + _)
   (ju hz val hi a c))
 rw[show ((H:ℝ)+3)/δ^2*(w-v)=((H+2)/δ*(w-v)+(w-v)*(1/δ))/δ by ring,
  le_div_iff₀' hδ]
 refine(kR (by linarith : δ≤w) (abs_nonneg _)).trans
  ((abs_of_pos (by linarith : 0<w)▸(abs_mul w (g w-g v)).symm).trans_le ?_)
 rw[show w*(g w-g v)=jt δ f w-jt δ f v-(w-v)*g v by
  linarith[eq (hvi.trans_le hvw) hwi,eq hvi (hvw.trans hwi)]]
 exact(abs_sub ..).trans (add_le_add (km hδ hz0 hzH hz hval (z0.trans_lt hvi)
  hvw (hwi.trans z1)) ((abs_of_nonneg (mul_nonneg (by linarith) b.1)).trans_le
   (by gcongr;exact b.2)))
private lemma jz {d : ℝ} (p : 0 < d) {H : ℕ} {z V : ℕ → ℝ} (z0 : z 0 = d) (zH : z H = 1)
 (hz : StrictMonoOn z (Set.Iic H)) (hv : ∀ i ∈ range H, 0 ≤ V i ∧ V i ≤ 1) :
 (∀u≤d,stepVolterra d (stepFun H z V) u=0) ∧
 ∀ {i},i<H→ ContinuousOn (stepVolterra d (stepFun H z V)) (Set.Ioc (z i) (z (i+1))):=
 ⟨fun u h=>(kf p (fun t _ _=>jw hz hv t) u).1 (.inl h),fun l =>
  (LipschitzOnWith.of_dist_le_mul (K:=⟨(H+3)/d^2,by positivity⟩) fun x a y b=>by
   let q {v w}:=kn p z0 zH hz hv l (v:=v) (w:=w)
   change |_-_| ≤ ((H:ℝ)+3)/d^2 * |x-y|;rcases le_total x y with h | h
   · rw[abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr h)];exact q a.1 h b.2
   · rw[abs_of_nonneg (sub_nonneg.mpr h)];exact q b.1 h a.2).continuousOn⟩
private lemma ko {δ : ℝ} (hδ : 0 < δ) {H : ℕ} {z val : ℕ → ℝ}
 (hz0 : z 0 = δ) (hzH : z H = 1) (hz : StrictMonoOn z (Set.Iic H))
 (hval : ∀ i ∈ range H, 0 ≤ val i ∧ val i ≤ 1) {v : ℝ} (hv : v ≤ 1) :
 ContinuousWithinAt (stepVolterra δ (stepFun H z val)) (Set.Iic v) v:=by
 obtain⟨b,c⟩:=jz hδ hz0 hzH hz hval;by_cases d:v≤δ
 · exact continuousWithinAt_const.congr (fun _ h=>b _ (h.trans d)) (b _ d)
 obtain⟨_,l,p,q⟩:=jv (hz0▸lt_of_not_ge d) (hzH▸hv)
 exact(c l v ⟨p,q⟩).mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsLE p)
  (Set.Ioc_subset_Ioc_right q))
private lemma jB {M0 J : ℕ} (_hM0 : 1 ≤ M0) (hMJ : M0 < J) : let z:ℕ→ℝ:=fun i=>((M0+i:ℕ):ℝ)/J
    z 0=(M0:ℝ)/J∧z (J-M0)=1∧StrictMonoOn z (Set.Iic (J-M0)) :=
 have p:(0:ℝ)<J:=mod_cast (by omega : 0<J)
 ⟨by simp,by dsimp;rw[Nat.add_sub_of_le hMJ.le,div_self p.ne'],
  fun _ _ _ _ h=>div_lt_div_of_pos_right (mod_cast Nat.add_lt_add_left h M0) p⟩
private lemma jC {L m N : ℕ} (p : 0 < L) (w : N ≤ m + 1) :
 ((range N).filter (L ∣ m - ·)).card≤N/L+1:=by
 set a:=(m+L-N)/L;refine(card_le_card (t:=(range (N/L+1)).image fun r =>
  m-L*(a+r)) fun n h => ?_).trans (card_image_le.trans (by simp))
 obtain⟨u,q,e⟩:=mem_filter.mp h;have := mem_range.mp u
 have l:a≤q:=Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr
  (by rw[Nat.succ_mul,Nat.mul_comm q];omega))
 refine mem_image.mpr ⟨q-a,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a:=L) ?_),
  by rw[Nat.add_sub_of_le l,←e];omega⟩
 have h1:m+L-N<L*(a+1):=Nat.lt_mul_div_succ _ p;have := Nat.lt_mul_div_succ N p
 rw[mul_add,mul_one] at h1;rw[Nat.mul_sub];omega
private lemma jD {K G m : ℕ} (f : ℕ → ℝ) (a : K < m) (b : m ≤ G) : (m:ℝ)*h5 (K+1) G f m =
 f m+∑j∈(Icc (K+1) m).erase m,f j*h5 (K+1) G f (m-j):=by
 rw[h8 G K.succ_pos f (by omega),min_eq_left b,←add_sum_erase _ _ (mem_Icc.mpr ⟨a,le_rfl⟩),
  Nat.sub_self,h7,mul_one]
private lemma jE {M J L s : ℕ} (h : 1 ≤ M) (p : 1 ≤ L) (a : M * L ≤ s) (b : s < J * L) :
 let z i:=((M+i:ℕ):ℝ)/J;let G:ℝ:=(J*L:ℕ);let i:=s/L-M
  i<J-M∧z i≤ s/G∧(¬L ∣ s→ z i< s/G)∧(s+1:ℕ)/G≤z (i+1) ∧
   ∀(V:ℕ→ℝ) {t},t∈Set.Ioc ((s:ℝ)*G⁻¹) ((s+1:ℕ)*G⁻¹) →
    jn M J V t=jn M J V ((s+1:ℕ)/G):=by
 intro z G i;have q:=(Nat.le_div_iff_mul_le p).mpr a;have d:=(Nat.div_lt_iff_lt_mul p).mpr b
 have : 0<J:=(by omega);have Jp:(0:ℝ)<J:=(by positivity)
 have Gp:0<G:=(by positivity);have il:i<J-M:=by omega
 have m:=(jB h (q.trans_lt d)).2.2
 have l:z i≤ s/G:=(div_le_div_iff₀ Jp Gp).mpr (by
  dsimp[G];norm_cast;rw[Nat.add_sub_of_le q];nlinarith[s.div_mul_le_self L])
 have r:(s+1:ℕ)/G≤z (i+1):=(div_le_div_iff₀ Gp Jp).mpr (by
  dsimp[G];norm_cast;rw[show M+(i+1)=s/L+1 by omega]
  nlinarith[Nat.lt_mul_div_succ s p])
 exact⟨il,l,fun n=>(div_lt_div_iff₀ Jp Gp).mpr (by
  dsimp[G];norm_cast;rw[Nat.add_sub_of_le q]
  nlinarith[(s.div_mul_le_self L).lt_of_ne fun c=>n ⟨_,mul_comm L _▸c.symm⟩]),r,
  fun V {t} c=>(ju m V il (l.trans_lt (by rw[div_eq_mul_inv];exact c.1))
   ((show t≤_/G by rw[div_eq_mul_inv];exact c.2).trans r)).trans
   (ju m V il (l.trans_lt (by gcongr;exact_mod_cast s.lt_succ_self)) r).symm⟩
private lemma jF {M J : ℕ} (a : 1 ≤ M) (b : M < J) {V : ℕ → ℝ}
 (h : ∀ i ∈ range (J - M), 0 ≤ V i ∧ V i ≤ 1) : 0<(M:ℝ)/J ∧ (∀v,0≤jn M J V v∧jn M J V v≤1)∧∀v,
 (v≤(M:ℝ)/J∨1<v→ jo M J V v=0)∧0≤jo M J V v ∧ jo M J V v≤1/((M:ℝ)/J):=
 have p:0<(M:ℝ)/J:=by have : 0<J:=(by omega);positivity
 have q:=jw (jB a b).2.2 h;⟨p,q,kf p fun t _ _=>q t⟩
private lemma jG {M J L s : ℕ} (a : 1 ≤ M) (b : M < J) (p : 1 ≤ L) (hi : (M : ℝ) / J ≤ 1 / 2)
 {V : ℕ → ℝ} (hv : ∀ i ∈ range (J - M), 0 ≤ V i ∧ V i ≤ 1) (s1 : M * L ≤ s) (s2 : s < J * L)
 {u v : ℝ} (su : s / ((J * L : ℕ) : ℝ) ≤ u) (uv : u ≤ v) (vh : v ≤ (s + 1 : ℕ) / (J * L : ℕ)) :
 |jo M J V v-jo M J V u| ≤ if L ∣ s∧u=s/(J*L:ℕ) then (J:ℝ)/M else 3*((J:ℝ)/M)^2/L:=by
 split_ifs with c
 · have g:=(jF a b hv).2.2;rw[←one_div_div]
   exact abs_le.mpr ⟨by linarith[(g v).2.1,(g u).2.2],by linarith[(g v).2.2,(g u).2.1]⟩
 obtain⟨z0,zH,hz⟩:=jB a b;obtain⟨i,l,lt,q, -⟩:=jE a p s1 s2
 have : 0<J:=(by omega);have Jp:(0:ℝ)<J:=by positivity
 refine(kn (by positivity) z0 zH hz hv i (if d:L ∣ s then l.trans_lt
  (su.lt_of_ne fun e=>c ⟨d,e.symm⟩) else (lt d).trans_le su) uv (vh.trans q)).trans ?_
 have : 0≤v-u:=sub_nonneg.mpr uv
 grw [show ((J-M:ℕ):ℝ)+3≤3*J by linarith[(div_le_iff₀ Jp).mp hi,
  (Nat.one_le_cast.mpr a:(1:ℝ)≤M),(mod_cast J.sub_le M:((J-M:ℕ):ℝ)≤J)],
  show v-u≤((J*L:ℕ):ℝ)⁻¹ by rw[Nat.cast_add_one,add_div,one_div] at vh;linarith]
 have : (0:ℝ)<L:=(by positivity);exact le_of_eq (by push_cast;field_simp)
private lemma jI {M J L n : ℕ} (hM : 1 ≤ M) (hJ : M < J) (hL : 2 ≤ L) (hi : (M : ℝ) / J ≤ 1 / 2)
 {V : ℕ → ℝ} (hv : ∀ i ∈ range (J - M), 0 ≤ V i ∧ V i ≤ 1) (n1 : M * L < n) (n2 : n ≤ J * L) :
 let G:=J*L;let r:=(J:ℝ)/M
  |(G:ℝ)*h5 (M*L+1) G (fun j=>jn M J V (j/G)) n-jo M J V (n/G)| ≤
   16*r^2*r ^ ⌊r⌋₊ / L:=by
 intro G r;obtain⟨dp,fb,gb⟩:=jF hM hJ hv;set K:=M*L;set f:=jn M J V
 set g:=jo M J V;set q:=r^2/L;set h:=(G:ℝ)⁻¹
 set c:=h5 (K+1) G fun j=>f (j/G);have : 0<M:=hM;have : 0<L:=by omega
 have : 0<J:=(by omega);have Gp:(0:ℝ)<G:=by positivity
 have r2:2≤ r:=by simpa[r] using inv_anti₀ dp hi
 have dG:(M:ℝ)/J=K/G:=by push_cast[K,G];field_simp
 have Kp:0<K:=Nat.mul_pos hM (by omega)
 have mz : |(G:ℝ)*c K-g (K/G)| = 0:=by rw[show c K=0 from hO K.succ_pos _
  Kp K.lt_succ_self,show g _=0 from (gb _).1 (.inl dG.symm.le),mul_zero,sub_zero,abs_zero]
 have P (l:ℕ):∀ {m},K≤ m→ m≤G→ m≤(l+1)*K →
   |(G:ℝ)*c m-g (m/G)| ≤ 16*(r^l-1)*q:=by
  induction l with
  | zero=>intro m _ _ _;rw[show m=K by omega,mz];norm_num
  | succ l ih =>
   intro m m1 m2 mk;rcases eq_or_lt_of_le m1 with rfl | m1
   · rw[mz];exact mul_nonneg (by linarith[one_le_pow₀ (n:=l+1) (by linarith : 1≤ r)])
      (by positivity)
   set B:=16*(r^l-1);set S:=Icc (K+1) (m-K)
   have v1:(M:ℝ)/J< m/G:=dG▸by gcongr
   suffices |(m:ℝ)*c m-m/G*g (m/G)| ≤ (B+4)*q from ((le_div_iff₀' dp).mpr
    ((kR v1.le (abs_nonneg _)).trans (by
     rw[←show (m:ℝ)/G*(G*c m-g (m/G))=m*c m-m/G*g (m/G) by field_simp,
      abs_mul,abs_of_pos (dp.trans v1)] at this;exact this))).trans
    ((show ((B+4)*q)/((M:ℝ)/J)=16*(r^(l+1)-1)*q-(12*r-16)*q by
     rw[div_div_eq_mul_div,mul_div_assoc,pow_succ'];dsimp only[B,r];ring) ▸
     sub_le_self _ (mul_nonneg (by linarith only[r2]) (by positivity)))
   let e j:=(B+3)*q+if L ∣ m-j then r else 0
   rw[jD _ m1 m2,←sum_subset (s₁:=S) (fun _ _=>by simp_all [S];omega) fun _ _ _ =>
    mul_eq_zero_of_right _ (hO K.succ_pos _ (by simp_all [S];omega) (by simp_all [S];omega)),
    show (m:ℝ)/G*g (m/G)=_ from ke dp f v1
     ((div_le_one Gp).mpr (mod_cast m2)),add_sub_add_left_eq_sub,
    show (if (m:ℝ)/G≤2*((M:ℝ)/J) then 0 else _)=∫u in Set.Ioc ((K:ℝ)*h)
     ((m-K:ℕ)*h),f u*g (m/G-u) by
     simp only[h,←div_eq_mul_inv,Nat.cast_sub m1.le,sub_div,←dG];split_ifs with w
     exacts [(setIntegral_eq_zero_of_forall_eq_zero fun _ s=>by
      rw[two_mul] at w;exact((s.1.trans_le s.2).not_ge (sub_le_iff_le_add.mpr w)).elim).symm,
      rfl]]
   have Fi:IntegrableOn (fun u=>f u*g (m/G-u)) (Set.Ioc ((K:ℝ)*h) ((m-K:ℕ)*h))
    := jq ((jx ..).mul ((kk ..).comp (by fun_prop))) fun u =>
     ⟨mul_nonneg (fb u).1 (gb _).2.1,(mul_le_of_le_one_left (gb _).2.1 (fb u).2).trans (gb _).2.2⟩
   let bd {j} (hj:j∈S) {t} (ht:t∈Set.Ioc (((j-1:ℕ):ℝ)*h) (j*h)) :
     |(G:ℝ)*(f (j/G)*c (m-j))-f t*g (m/G-t)| ≤ e j:=by
    obtain⟨_,_⟩:=mem_Icc.mp hj;set s:=m-j;let z (a b:ℕ) (w:m=a+b) :
     (m:ℝ)/G-b*h=a/G:=by simp only[w,div_eq_mul_inv,h];push_cast;ring
    have fe:=(jE hM (by omega) (s:=j-1) (by omega)
     (show _<G by omega)).2.2.2.2 V (t:=t)
    rw[Nat.sub_add_cancel (by omega)] at fe;rw[show f t=f (j/G) from fe ht,mul_left_comm,
     ←mul_sub,abs_mul,abs_of_nonneg (fb _).1];grw [(fb _).2,abs_sub_le _ (g (s/G)) _,
     ih (m:=s) (by omega) (by omega) (by rw[Nat.succ_mul] at mk;omega)]
    have ml:=jG hM hJ (by omega) hi hv (s:=s) (by omega) (by omega) le_rfl
     (z s j (by omega)▸sub_le_sub_left ht.2 _) (z (s+1) (j-1) (by omega) ▸
      sub_le_sub_left ht.1.le _)
    simp only[one_mul,and_true] at ml ⊢;rw[abs_sub_comm];grw [ml];dsimp only[e]
    rw[add_mul];split_ifs;exacts [add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl,
     by rw[mul_div_assoc,add_zero]]
   have u1:=jy (f:=fun u => -(f u*g (m/G-u))) (by positivity) Fi.neg
    (u:=fun j => -(G*(f (j/G)*c (m-j))+e j)) fun _ a _ b =>
    neg_le_neg (by linarith[(abs_le.mp (bd a b)).1])
   have u2:=jy (by positivity) Fi (u:=fun j=>G*(f (j/G)*c (m-j))-e j)
    fun _ a _ b=>by linarith[(abs_le.mp (bd a b)).2]
   simp only[integral_neg,sum_neg_distrib,mul_neg,neg_le_neg_iff] at u1
   simp only[h,sum_add_distrib,sum_sub_distrib,mul_add,mul_sub,←mul_sum,
    inv_mul_cancel_left₀ Gp.ne'] at u1 u2
   refine(abs_sub_le_iff.mpr ⟨by rwa[sub_le_iff_le_add',←sub_le_iff_le_add],
    sub_le_iff_le_add'.mpr u1⟩).trans ?_
   have : 0≤B+3:=by linarith[one_le_pow₀ (n:=l) (by linarith only[r2]:1≤ r)]
   simp only[e,sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul]
   grw [show (S.card:ℝ)≤G by exact_mod_cast (by rw[Nat.card_Icc];omega : S.card≤G),
    show ((S.filter _).card:ℝ)≤2*J by exact_mod_cast (card_le_card fun _ x=>by
     obtain⟨a,b⟩:=mem_filter.mp x;exact mem_filter.mpr ⟨mem_range.mpr
      (by have := (mem_Icc.mp a).2;omega),b⟩).trans ((jC (by omega) m.le_succ).trans
      (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by dsimp[G] at m2;nlinarith))))]
   rw[show h*((G:ℝ)*((B+3)*q)+2*J*r)=(B+3)*q+2*r/L by
    push_cast[h,G];field_simp,show (B+4)*q=(B+3)*q+q by ring];gcongr
   exact kD (by nlinarith[r2]) (by positivity)
 have nl:(n:ℝ)<((⌊r⌋₊ + 1)*K:ℕ):=by
  push_cast;nlinarith[Nat.lt_floor_add_one r,(mod_cast n2:(n:ℝ)≤G),
   show (G:ℝ)=r*K by push_cast[G,K,r];field_simp,(mod_cast Kp:(0:ℝ)<K)]
 grw [P ⌊r⌋₊ n1.le n2 (by exact_mod_cast nl.le)]
 exact(le_of_eq (show _=16*r^2*r ^ ⌊r⌋₊ / L-16*q by dsimp[q];ring)).trans
  (sub_le_self _ (by positivity))
private lemma jJ {M0 J : ℕ} (hM0 : 1 ≤ M0) (hMJ : M0 < J) (dhi : (M0 : ℝ) / J ≤ 1 / 2)
 {val : ℕ → ℝ} (hv : ∀ i ∈ range (J - M0), 0 ≤ val i ∧ val i ≤ 1) :
 let d:=(M0:ℝ)/J;let f:=stepFun (J-M0) (fun i=>((M0+i:ℕ):ℝ)/J) val
    ∀v,d<v→ v≤1→ stepVolterra d f v≤v⁻¹*(∫u in Set.Ioc d 1,f u/u).exp:=by
 intro d f v v1 v2;obtain⟨p,fb, -⟩:=jF hM0 hMJ hv;let R:=(J:ℝ)/M0
 refine le_of_forall_pos_lt_add fun ε e0 => ?_
 obtain⟨L,h⟩:=exists_nat_gt (max 2 ((16*R^2*R ^ ⌊R⌋₊ + 3*R^2)/ε))
 obtain⟨la,lb⟩:=max_lt_iff.mp h;have l2:2≤L:=mod_cast la.le;set G:=J*L
 have : 0<L:=(by omega);have : 0<J:=(by omega);have Gp:(0:ℝ)<G:=by positivity
 have e1:((M0*L:ℕ):ℝ)*(G:ℝ)⁻¹=d:=by push_cast[G,d];field_simp
 set n := ⌈v*G⌉₊;have n1:=Nat.lt_ceil.mpr ((div_lt_iff₀ Gp).mp (by rwa[div_eq_mul_inv,e1]))
 have n2:=Nat.ceil_le.mpr (mul_le_of_le_one_left Gp.le v2)
 have nv:((n-1:ℕ):ℝ)/G<v:=(div_lt_iff₀ Gp).mpr (Nat.lt_ceil.mp (by omega))
 have q:=jy (d:=(G:ℝ)⁻¹) (by positivity) (a:=M0*L) (b:=G)
  (u:=fun j=>G*(f (j/G)/j)) (by
   rw[e1,mul_inv_cancel₀ Gp.ne'];exact gB ((jx ..).div measurable_id) fun u m =>
    (norm_of_nonneg (div_nonneg (fb u).1 (p.trans m.1).le)).trans_le
     (div_le_div₀ zero_le_one (fb u).2 p m.1.le)) fun j m t s=>by
  obtain⟨_,_⟩:=mem_Icc.mp m;have fe:=(jE hM0 (by omega) (s:=j-1) (by omega)
   (show _<G by omega)).2.2.2.2 val (t:=t);rw[Nat.sub_add_cancel (by omega)] at fe
  rw[←show f t=f (j/G) from fe s,mul_div_assoc',mul_comm (G:ℝ),←div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (fb t).1 (lt_of_le_of_lt (by positivity) s.1)
   (by rw[div_eq_mul_inv];exact s.2)
 rw[e1,mul_inv_cancel₀ Gp.ne',←mul_sum,inv_mul_cancel_left₀ Gp.ne'] at q
 set c:=h5 (M0*L+1) G fun j=>f (j/G)
 have cn:=j8 (G:=G) (f:=fun j=>f (j/G)) (M0*L).succ_pos fun _ _=>(fb _).1
 have ub:(G:ℝ)*c n≤v⁻¹*(∫u in Set.Ioc d 1,f u/u).exp :=
  (le_inv_mul_iff₀ (p.trans v1)).mpr (by
   rw[←mul_assoc];refine(kR (Nat.le_ceil _) (cn n)).trans ?_
   rw[jD _ n1 n2];grw [show f _≤1 from (fb _).2,sum_le_sum fun _ _ =>
    mul_le_of_le_one_left (cn _) (show f _≤1 from (fb _).2),←sum_image (f:=c) (g:=(n - ·))
     fun _ _ _ _ _=>by simp_all;omega,sum_le_sum_of_subset_of_nonneg (t:=Icc 1 G) (fun _ x =>
     by obtain⟨_,m,rfl⟩:=mem_image.mp x;obtain⟨_,m⟩:=mem_erase.mp m;rw[mem_Icc] at m
        exact mem_Icc.mpr ⟨by omega,(Nat.sub_le ..).trans n2⟩)
     fun _ _ _=>cn _,jf (f:=fun j=>f (j/G)) (M0*L).succ_pos fun _ _=>(fb _).1,q]
   exact(add_sub_cancel ..).le)
 have ml:=jG hM0 hMJ (by omega) dhi hv (s:=n-1) (by omega) (by omega) nv.le
  ((le_div_iff₀ Gp).mpr (Nat.le_ceil _)) (by rw[Nat.sub_add_cancel (by omega)])
 rw[if_neg fun x=>nv.ne' x.2] at ml
 have m1:_≤ stepVolterra d f (n/G)-stepVolterra d f v:=(abs_le.mp ml).1
 have sd:_≤(G:ℝ)*c n-stepVolterra d f (n/G) :=
  (abs_le.mp (jI hM0 hMJ l2 dhi hv n1 n2)).1
 linarith[add_div (16*R^2*R ^ ⌊R⌋₊) (3*R^2) (L:ℝ),
  (div_lt_iff₀' (by positivity : (0:ℝ)<L)).mpr ((div_lt_iff₀ e0).mp lb)]
private lemma jK {x y : ℝ} (x0 : 0 < x) (xy : x ≤ y) {Q : Finset ℕ} (pm : ∀ p ∈ Q, p.Prime) :
 (∑p∈Q,∑_∈(Icc 1 ⌊y.log/log 2⌋₊).filter (fun v:ℕ=>x<(p^v:ℕ) ∧
 ((p^v:ℕ):ℝ)≤y),(p:ℝ).log)≤Chebyshev.psi y-Chebyshev.psi x:=by
 have y0:=x0.trans_le xy
 simp_rw[sum_filter,Chebyshev.psi_eq_sum_theta' y0.le le_rfl,
  Chebyshev.psi_eq_sum_theta' x0.le (Nat.floor_mono (kD
   (log_le_log x0 xy) (log_nonneg one_le_two))),←sum_sub_distrib,Chebyshev.theta,one_div]
 rw[sum_comm];refine sum_le_sum fun v l => ?_
 have vp:(0:ℝ)<v:=mod_cast (mem_Icc.mp l).1
 rw[←sum_filter,←sum_sdiff_eq_sub (filter_subset_filter _ (Ioc_subset_Ioc_right
  (Nat.floor_mono (rpow_le_rpow x0.le xy (inv_nonneg.mpr vp.le)))))]
 refine sum_le_sum_of_subset_of_nonneg (fun p m => ?_)
  fun _ m _=>log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp (Finset.mem_sdiff.mp m).1).2.one_le)
 obtain⟨q,a,b⟩:=mem_filter.mp m;rw[Nat.cast_pow,←rpow_natCast] at a b
 exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(pm p q).pos,Nat.le_floor
  ((le_rpow_inv_iff_of_pos p.cast_nonneg y0.le vp).mpr b)⟩,pm p q⟩,fun g =>
  ((rpow_inv_lt_iff_of_pos x0.le p.cast_nonneg vp).mpr a).not_ge
   ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp g).1).2)⟩
open Classical in
private lemma jL {Cp d0 Y : ℝ} (hCp : 1 ≤ Cp)
 (hpnt : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ Cp * x / x.log ^ 4)
 (hd0 : 0 < d0) (hd01 : d0 ≤ 1) {N G M : ℕ} (hN : 16 ≤ N) (hMG : M + 1 < G)
 (hd1 : (N : ℝ).log / G ≤ 1 / 4) (hdlo : ((N : ℝ).log)⁻¹ ^ 2 ≤ (N : ℝ).log / G)
 (hdhi : (N : ℝ).log / G ≤ 2 * ((N : ℝ).log)⁻¹ ^ 2)
 (hW : max Y 11 < (((M + 1 : ℕ) : ℝ) * ((N : ℝ).log / G)).exp)
 (hlW : d0 / 2 * (N : ℝ).log ≤ ((M + 1 : ℕ) : ℝ) * ((N : ℝ).log / G))
 (hNd : (N : ℝ).log ^ 6 * (N : ℝ) ^ (-(d0 / 4)) ≤ Cp / (16 * d0 ^ 4))
 {PA PB : Finset ℕ} (hdj : Disjoint PA PB) (hun : PA ∪ PB = primesIoc Y N) :
 let u:=(N:ℝ).log;let d:=u/G;let W:=(((M+1:ℕ):ℝ)*d).exp
    ∀i∈Icc (M+1) (G-1),
      jh d (PA.filter fun p:ℕ=>W<p) (i+1) +
        jh d (PB.filter fun p:ℕ=>W<p) (i+1) ≤
        1+100*Cp/(d0^4*u^2):=by
 intro u d W i hi;rw[mem_Icc] at hi;have : 0<N:=(by omega);have : 0<G:=by omega
 have Np:(0:ℝ)<N:=(by positivity);have G0:(0:ℝ)<G:=by positivity
 have u1:1≤u:=(le_log_iff_exp_le Np).mpr
  (gl.2.le.trans ((by norm_num : (11:ℝ)/4≤16).trans (mod_cast hN)))
 have up:0<u:=(by positivity);have dp:=div_pos up G0;set w:=d0/2*u
 have : 0<w:=(by positivity);set x:=((i:ℝ)*d).exp;set y:=((i+1:ℕ)*d).exp
 have il:w≤ i*d:=hlW.trans (by gcongr;exact_mod_cast hi.1)
 have : 11≤x:=(le_max_right ..).trans (hW.le.trans (exp_le_exp.mpr
  (by gcongr;exact_mod_cast hi.1)))
 have x0:0<x:=by linarith
 have yx:y=x*d.exp:=by push_cast[y];rw[add_mul,one_mul,exp_add]
 have y1:x≤y:=yx▸le_mul_of_one_le_right x0.le (one_le_exp dp.le)
 set Q:=(primesIoc Y N).filter fun p:ℕ=>W<p
 let pm {p} (h:p∈Q):=((g6 N.cast_nonneg).mp (mem_filter.mp h).1).1
 simp only[jh,one_div,Nat.add_sub_cancel,←mul_add,←sum_union
  (hdj.mono (filter_subset ..) (filter_subset ..)),←filter_union,hun]
 grw [sum_le_sum fun p q=>sum_le_sum fun _ m=>div_le_div_of_nonneg_left
  (log_nonneg (Nat.one_le_cast.mpr (pm q).one_le)) x0 (mem_filter.mp m).2.1.le]
 simp_rw[←sum_div];grw [show ∑p∈Q,_≤Chebyshev.psi y-Chebyshev.psi x by
  simpa only[y,log_exp] using jK x0 y1 fun _ q=>pm q]
 simp_rw[chebyshevTheta,primesLe,Nat.range_succ_eq_Icc_zero,←Chebyshev.theta_eq_sum_Icc]
  at hpnt;have lx:w≤x.log:=by rwa[log_exp]
 have ye:y≤x*(1+d+d^2):=yx▸by grw [gv dp.le (by linarith)]
 have p1:=(abs_le.mp (hpnt x (by linarith))).1;grw [←lx] at p1
 have p2:=(sub_le_iff_le_add'.mp (abs_le.mp (hpnt y (by linarith))).2).trans (add_le_add ye
  (by grw [←lx.trans (log_le_log x0 y1),show y≤2*x by
   have : d+d^2≤1:=by nlinarith only[dp,hd1]
   nlinarith only[ye,x0,this]]))
 have p3:=sub_le_iff_le_add'.mp (Chebyshev.psi_sub_theta_le (by linarith : 1≤y))
 grw [show y.log≤u by
  rw[log_exp,mul_div_left_comm]
  exact mul_le_of_le_one_right up.le ((div_le_one G0).mpr (mod_cast (by omega : _≤G)))] at p3
 grw [show Chebyshev.psi y-Chebyshev.psi x≤x*(d+d^2)+3*Cp*x/w^4 +
  2*y.sqrt*u from (sub_le_sub (p3.trans (add_le_add p2 le_rfl)) ((show x-Cp*x/w^4≤_
   by rw[sub_eq_neg_add];exact le_sub_iff_add_le.mp p1).trans (Chebyshev.theta_le_psi x))
   ).trans_eq (by ring)]
 simp only[add_div,mul_add,mul_right_comm _ _ u,mul_div_assoc (2*u),
  mul_div_cancel_left₀ _ x0.ne',
  show d⁻¹*(d+d^2)=1+d by rw[mul_add,sq,←mul_assoc,inv_mul_cancel₀ dp.ne',one_mul]]
 set E:=Cp/(d0^4*u^2)
 grw [show d≤_ from hdhi,
  show d⁻¹≤u^2 by simpa only[inv_pow,inv_inv] using inv_anti₀ (by positivity) hdlo,
  show y.sqrt/x≤2*(N:ℝ)^(-(d0/4)) by
   rw[sqrt_eq_rpow,←exp_mul,←exp_sub,show 2*(N:ℝ)^(-(d0/4)) =
    ((2:ℝ).log+u * -(d0/4)).exp by rw[exp_add,exp_log two_pos,←rpow_def_of_pos Np]]
   exact exp_le_exp.mpr ((le_of_eq (show _=d/2-i*d/2 by push_cast;ring)).trans
    ((sub_le_sub ((half_le_self dp.le).trans (hd1.trans (gr.1.le.trans' (by norm_num))))
     (kD il zero_le_two)).trans_eq (by ring))),
  show u⁻¹^2≤E by
   rw[inv_pow,←one_div];exact div_le_div₀ (by positivity) hCp (by positivity)
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hd0.le hd01))]
 rw[show u^2*(3*Cp*x/w^4/x)=48*E by dsimp[w,E];field_simp;ring,
  show u^2*(2*u*(2*(N:ℝ)^(-(d0/4))))=4*(u^5*N^(-(d0/4)))/u^2 by
   field_simp;ring]
 grw [pow_le_pow_right₀ u1 (by omega : 5≤6),hNd]
 rw[show 4*(Cp/(16*d0^4))/u^2=E/4 by dsimp[E];field_simp;ring,
  mul_div_assoc 100];refine(le_of_eq (show _=1+201/4*E by ring)).trans ?_
 have : 0≤E:=(by positivity);gcongr;norm_num
open Classical in
private lemma jM {M0 J : ℕ} (hM0 : 1 ≤ M0) (hMJ : M0 < J)
 {val : ℕ → ℝ} (hv : ∀ i ∈ range (J - M0), 0 ≤ val i ∧ val i ≤ 1)
 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (d0 u : ℝ) : let d:ℝ:=(M0:ℝ)/J
    let f:=stepFun (J-M0) (fun i=>((M0+i:ℕ):ℝ)/J) val
    let Hf:ℝ→ℝ:=fun v=>if 1-2*d0.sqrt≤v∧v≤1 then stepVolterra d f v else 0
    let Jf:ℝ→ℝ:=fun b=>(eulerFactor Q)⁻¹*∑' a:{n:ℕ // IsInSemigroup Q n},
      1/(a.1:ℝ)*∫t in Set.Ioi (0:ℝ),(-t).exp*Hf (1-((a.1:ℝ).log+b+t)/u)
    (∀b (S:Finset ℕ),(∀n∈S,IsInSemigroup Q n) →
      ∑a∈S,1/(a:ℝ) *
        (∫t in Set.Ioi (0:ℝ),(-t).exp*Hf (1-((a:ℝ).log+b+t)/u)) ≤
        eulerFactor Q*Jf b) ∧
    (∀B,0≤B→(∀v,1-2*d0.sqrt≤v→ v≤1→ stepVolterra d f v≤B) →
      ∀b,Jf b≤B) ∧
    ∀b,0≤Jf b∧Jf b≤1/d:=by
 intro d f Hf Jf;obtain⟨dp, -,gb⟩:=jF hM0 hMJ hv;have ep:=gJ hQ
 have si:=gK hQ
 have h0 v:0≤Hf v:=by dsimp[Hf];split_ifs;exacts [(gb v).2.1,le_rfl]
 let ts {k:ℕ→ℝ} {B} (q:∀n,0≤k n∧k n≤B) :=
  have m (a:{n // IsInSemigroup Q n}):1/(a.1:ℝ)*k a.1≤1/a.1*B:=by
   gcongr;exact(q _).2
  have s:=(si.mul_right B).of_nonneg_of_le (fun a=>mul_nonneg (by positivity) (q _).1) m
  (⟨s,by grw [s.tsum_le_tsum m (si.mul_right B)];rw[tsum_mul_right,gM hQ,
   inv_mul_cancel_left₀ ep.ne']⟩:Summable _∧(eulerFactor Q)⁻¹*∑' a,_≤B)
 let I b (n:ℕ):=∫s in Set.Ioi (0:ℝ),(-s).exp*Hf (1-((n:ℝ).log+b+s)/u)
 let kb {B} (z:0≤B) (h:∀v,1-2*d0.sqrt≤v→ v≤1→ stepVolterra d f v≤B) b (n:ℕ) :
   0≤I b n∧I b n≤B :=
  ⟨setIntegral_nonneg measurableSet_Ioi fun _ _=>mul_nonneg (exp_nonneg _) (h0 _),
   (gF (a:=0) ((Measurable.ite measurableSet_Icc (kk ..)
    measurable_const).comp (f:=fun s=>1-((n:ℝ).log+b+s)/u) (by fun_prop)) fun _ _ =>
    ⟨h0 _,by dsimp[Hf];split_ifs with c;exacts [h _ c.1 c.2,z]⟩).2.trans_eq (by simp)⟩
 have p:=kb (B:=1/d) (by positivity) fun _ _ _=>(gb _).2.2
 exact⟨fun b S s=>by
  simpa only[Jf,I,sum_subtype_of_mem (fun a:ℕ=>1/(a:ℝ)*I b a) s,
   mul_inv_cancel_left₀ ep.ne'] using (ts (p b)).1.sum_le_tsum (S.subtype _) fun a _ =>
   mul_nonneg (by positivity) (p b a.1).1,fun _ z h b=>(ts (kb z h b)).2,fun b=>⟨mul_nonneg
   (by positivity) (tsum_nonneg fun a=>mul_nonneg (by positivity) (p b a.1).1),(ts (p b)).2⟩⟩
open Classical in
private lemma jN (Q : Finset ℕ) (W Y : ℝ) (hY : 0 < Y) :
 semigroupCount Q Y/Y=∑a∈semigroupLe (Q.filter fun p:ℕ=>(p:ℝ)≤W) Y,
 1/(a:ℝ)*(semigroupCount (Q.filter fun p:ℕ=>W<p) (Y/a)/(Y/a)):=by
 let ms {S X x} (h:x∈semigroupLe S X) (p:0≤X:=by positivity):=(g7 p).mp h
 set A:=Q.filter fun p:ℕ=>(p:ℝ)≤W;set B:=Q.filter fun p:ℕ=>W<p
 rw[sum_congr rfl fun a h=>by rw[one_div_mul_eq_div,div_div,div_mul_cancel₀ _
  (Nat.cast_ne_zero.mpr (ms h).1.1.ne')],←sum_div];simp only[semigroupCount,←Nat.cast_sum,
  ←card_sigma];congr 2;symm;refine card_nbij (fun x=>x.1*x.2) (fun ⟨a,b⟩ h => ?_)
  (fun ⟨a,b⟩ x ⟨c,d⟩ y e => ?_) fun n h => ?_
 · obtain⟨ha,hb⟩:=mem_sigma.mp h;obtain⟨pa,_⟩:=ms ha;obtain⟨pb,r⟩:=ms hb
   exact(g7 hY.le).mpr ⟨⟨Nat.mul_pos pa.1 pb.1,Nat.primeFactors_mul pa.1.ne' pb.1.ne' ▸
    union_subset (pa.2.trans (filter_subset ..)) (pb.2.trans (filter_subset ..))⟩,
    mod_cast (le_div_iff₀' (mod_cast pa.1)).mp r⟩
 · let dv {u v w z:ℕ} (p:u∈semigroupLe A Y) (q:z∈semigroupLe B (Y/w))
     (r:u*v=w*z) :=
    have up:=(ms p hY.le).1;have zp:=(ms q (by positivity)).1
    ((Nat.disjoint_primeFactors up.1.ne' zp.1.ne').mp ((disjoint_filter.mpr fun _ _ =>
     not_lt_of_ge).mono up.2 zp.2)).dvd_of_dvd_mul_right ⟨v,r.symm⟩
   obtain⟨ha,hb⟩:=mem_sigma.mp x;obtain⟨hc,hd⟩:=mem_sigma.mp y
   obtain rfl:=Nat.dvd_antisymm (dv ha hd e) (dv hc hb e.symm)
   exact Sigma.ext rfl (heq_of_eq (mul_left_cancel₀ (ms ha).1.1.ne' e))
 · obtain⟨⟨n0,sb⟩,r⟩:=ms h;let f q:=(n.factorization.filter q).prod (· ^ ·)
   let g q (d:f q ∣ n):IsInSemigroup (Q.filter q) (f q):=⟨Nat.pos_of_dvd_of_pos d n0,by
    rw[←Nat.support_factorization,Nat.factorization_prod_pow_eq_self_of_le_factorization fun _ =>
     by rw[Finsupp.filter_apply];split_ifs;exacts [le_rfl,Nat.zero_le _],
     Finsupp.support_filter];exact filter_subset_filter q sb⟩
   have e:f (fun p=>(p:ℝ)≤W)*f (fun p=>W<p)=n:=by
    rw[←Nat.prod_factorization_pow_eq_self n0.ne',Finsupp.prod,
     ← @prod_filter_mul_prod_filter_not _ _ _ _ (fun p:ℕ=>(p:ℝ)≤W) (Classical.decPred _) _]
    simp only[f,Finsupp.prod_filter_index];exact congrArg (_ * ·) (prod_congr (by ext;simp)
     fun _ _=>rfl)
   have ga:=g _ ⟨_,e.symm⟩;have gb:=g _ ⟨_,Nat.mul_comm _ _▸e.symm⟩
   have er:(f (fun p=>(p:ℝ)≤W):ℝ)*f (fun p=>W<p)≤Y:=mod_cast e.symm▸r
   exact⟨⟨_,_⟩,mem_sigma.mpr ⟨(g7 hY.le).mpr ⟨ga,(le_mul_of_one_le_right (by positivity)
    (Nat.one_le_cast.mpr gb.1)).trans er⟩,(g7 (by positivity)).mpr ⟨gb,
    (le_div_iff₀' (mod_cast ga.1)).mpr er⟩⟩,e⟩
private lemma jO {M0 J L0 : ℕ} (_hM0 : 1 ≤ M0) (hL0 : 1 ≤ L0) {th val : ℕ → ℝ}
 (hth : ∀ j ∈ Icc (M0 * L0 + 1) (J * L0), 0 ≤ th j ∧ th j ≤ 1) (hvd : ∀ i < J - M0, val i =
 (∑ j ∈ Icc ((M0 + i) * L0 + 1) ((M0 + i + 1) * L0), th j / j) /
 ∑ j ∈ Icc ((M0 + i) * L0 + 1) ((M0 + i + 1) * L0), 1 / (j : ℝ)) :
 ∀i∈range (J-M0),0≤val i∧val i≤1:=fun i hi=>by
 rw[mem_range] at hi;rw[hvd i hi];set S:=Icc ((M0+i)*L0+1) ((M0+i+1)*L0)
 let b {j} (h:j∈S):=hth j (mem_Icc.mpr ⟨by
  linarith[(mem_Icc.mp h).1,Nat.mul_le_mul_right L0 (M0.le_add_right i)],
  (mem_Icc.mp h).2.trans (by gcongr;omega)⟩)
 have p:0<∑j∈S,1/(j:ℝ):=sum_pos (fun _ h=>one_div_pos.mpr (mod_cast
  (by have := (mem_Icc.mp h).1;omega : 0<_))) ⟨_,mem_Icc.mpr ⟨le_rfl,
   by rw[add_one_mul];omega⟩⟩
 exact⟨div_nonneg (sum_nonneg fun _ h=>div_nonneg (b h).1 (by positivity)) p.le,
  (div_le_one p).mpr (sum_le_sum fun _ h=>by grw [(b h).2])⟩
private lemma jP {e1 d0 u : ℝ} {L0 J M0 K k : ℕ} {val : ℕ → ℝ}
 (he1 : 0 < e1) (hM0 : 1 ≤ M0) (hMJ : M0 < J) (hL0 : 2 ≤ L0) (hu : 0 < u)
 (dhi : (M0 : ℝ) / J ≤ 1 / 2) (di : (J : ℝ) / M0 ≤ 2 / d0) (hlp : 12 / (d0 ^ 2 * L0) ≤ e1 / 8)
 (hjm : 2 * ((K : ℝ) / L0 + 1) * (2 / d0) * (u / (J * L0 : ℕ)) ≤ e1 / 4)
 (hKL : K + (M0 * L0 + 1) < k) (hk : k ≤ J * L0)
 (hv : ∀ i ∈ range (J - M0), 0 ≤ val i ∧ val i ≤ 1) : let G:=J*L0;let dN:=u/G
    let g:=stepVolterra ((M0:ℝ)/J) (stepFun (J-M0) (fun i=>((M0+i:ℕ):ℝ)/J) val)
    dN*(∑n∈range K,(-(n:ℝ)*dN).exp*(g (((k-n:ℕ):ℝ)/G)+e1/4)) ≤
      dN.exp*((∫t in Set.Ioi (0:ℝ),(-t).exp*g ((k*dN-t)/u))+3/4*e1):=by
 intro G dN g;obtain⟨_, -,gb⟩:=jF hM0 hMJ hv;set M:=M0*L0;set R:=(J:ℝ)/M0
 have : 0<L0:=(by omega);have : 0<J:=(by omega);have : 0<M0:=by omega
 have : 0<2/d0:=lt_of_lt_of_le (by positivity) di
 have G0:(0:ℝ)<G:=(by positivity);have dNp:=div_pos hu G0
 let a (n:ℕ):=(n:ℝ)*dN;let r n:=g (((k-n:ℕ):ℝ)/G)
 let D n:=if L0 ∣ k-1-n then 2/d0 else 0;let U n:=(-a n).exp*(r n+e1/4)-D n
 have ei:=(gE 0).1.mul_const (e1/2)
 have fi:IntegrableOn (fun t=>(-t).exp*g ((k*dN-t)/u)) (Set.Ioi 0) :=
  (gF (a:=0) ((kk ..).comp
   (f:=fun t=>(k*dN-t)/u) (by fun_prop)) fun _ _=>(gb _).2).1
 let H t:=(-t).exp*g ((k*dN-t)/u)+(-t).exp*(e1/2)
 have hi:IntegrableOn H (Set.Ioi 0):=fi.add ei
 have hc:IntegrableOn (fun t=>dN.exp*H t) (Set.Ioi 0):=hi.const_mul dN.exp
 have q:=jy dNp.le (a:=0) (b:=K)
  (hc.mono_set fun _ m=>lt_of_le_of_lt (by positivity) m.1)
  (u:=fun j=>U (j-1)) fun j m t s=>by
  obtain⟨_,_⟩:=mem_Icc.mp m;set n:=j-1
  have eb:(-a n).exp≤dN.exp*(-t).exp:=by
   rw[←exp_add,show -a n=dN + -(j*dN) by
    rw[show j=n+1 by omega];dsimp[a];push_cast;ring];gcongr;exact s.2
  dsimp only[U,H,D];rw[←mul_add,←mul_assoc];split_ifs with dv
  · rw[mul_add,add_sub_right_comm];refine(add_le_of_nonpos_left (sub_nonpos.mpr
     ((mul_le_of_le_one_left (gb _).2.1 (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
      ((gb _).2.2.trans ((one_div_div ..).trans_le di))))).trans (mul_le_mul eb
      ((le_add_of_nonneg_left (gb _).2.1).trans' (by linarith only[he1]))
      (by positivity) (by positivity))
  have ye:(k*dN-t)/u=(k-t/dN)/G:=by dsimp[dN];field_simp
  have ml:=jG hM0 hMJ (one_le_two.trans hL0) dhi hv (s:=k-1-n) (show M≤_ by omega)
   (show _<G by omega) (u:=(k*dN-t)/u) (v:=((k-n:ℕ):ℝ)/G) (by
    rw[ye,show (k:ℝ)=(k-1-n:ℕ)+j from mod_cast (by omega : k=_)]
    exact kD (le_sub_iff_add_le.mpr
     (add_le_add_right ((div_le_iff₀ dNp).mpr s.2) _)) G0.le)
   (by rw[ye,Nat.cast_sub (by omega)];gcongr;exact((lt_div_iff₀ dNp).mpr s.1).le)
   (by gcongr;exact_mod_cast (by omega : k-n≤k-1-n+1))
  rw[if_neg fun c=>dv c.1] at ml;rw[sub_zero];refine mul_le_mul eb ((add_le_add
   ((sub_le_iff_le_add'.mp (abs_le.mp ml).2).trans (add_le_add le_rfl
    (show 3*R^2/L0≤e1/8 by
     grw [di];exact(le_of_eq (by field_simp;ring)).trans hlp))) le_rfl).trans ?_)
   (add_nonneg (gb _).2.1 (by positivity)) (by positivity)
  rw[add_assoc];exact add_le_add le_rfl (by linarith only[he1])
 rw[←Ico_add_one_right_eq_Icc,←sum_Ico_add' fun j=>U (j-1),Nat.Ico_zero_eq_range] at q
 simp only[Nat.add_sub_cancel,U,sum_sub_distrib,mul_sub,integral_const_mul] at q
 grw [setIntegral_mono_set hi (.of_forall fun _=>add_nonneg (mul_nonneg (exp_nonneg _)
  (gb _).2.1) (by positivity)) (.of_forall fun _ m=>lt_of_le_of_lt (by positivity) m.1)] at q
 rw[integral_add fi ei,integral_mul_const,(gE 0).2,neg_zero,exp_zero,one_mul] at q
 suffices dN*∑n∈range K,D n≤dN.exp*(e1/4) by
  have q1:dN*∑n∈range K,(-(n:ℝ)*dN).exp*(g (((k-n:ℕ):ℝ)/G)+e1/4) ≤
    dN.exp*((∫t in Set.Ioi 0,(-t).exp*g ((k*dN-t)/u))+e1/2) +
    dN*∑n∈range K,D n:=by simpa only[a,neg_mul,r,sub_le_iff_le_add] using q
  exact q1.trans ((add_le_add le_rfl this).trans_eq (by ring))
 simp only[D,←sum_filter,sum_const,nsmul_eq_mul,mul_comm dN]
 grw [jC (by omega) (by omega),show ((K/L0+1:ℕ):ℝ)≤2*((K:ℝ)/L0+1)
  by rw[Nat.cast_add_one,two_mul,add_add_add_comm];exact add_le_add (Nat.cast_div_le.trans
   (le_add_of_nonneg_right (by positivity))) (by norm_num),hjm]
 exact le_mul_of_one_le_left (by positivity) (one_le_exp dNp.le)
private lemma jQ {e1 d0 u : ℝ} {L0 J M0 Q0 L k : ℕ}
 (he1 : 0 < e1) (hd0 : 0 < d0) (hL0 : 4 ≤ L0) (hM0 : 4 ≤ M0) (hMJ : M0 < J)
 (hL : 1 ≤ L) (hu : 0 < u) (dlo : d0 / 2 ≤ (M0 : ℝ) / J) (dhi : (M0 : ℝ) / J ≤ 1 / 2)
 (hLd : (L : ℝ) * (u / (J * L0 : ℕ)) ≤ e1) (hfp : 24 * (L0 : ℝ) / (d0 ^ 2 * L) ≤ e1 / 8)
 (hdc : 64 / d0 ^ 2 * (2 / d0) ^ ⌊2 / d0⌋₊ / L0 ≤ e1 / 8) (hlp : 12 / (d0 ^ 2 * L0) ≤ e1 / 8)
 (hjm : 2 * (((Q0 * L : ℕ) : ℝ) / L0 + 1) * (2 / d0) * (u / (J * L0 : ℕ)) ≤ e1 / 4)
 (hQL : Q0 * L + (M0 * L0 + 1) < k) (hk : k ≤ J * L0) {wt th val : ℕ → ℝ}
 (hwt : ∀ n ≤ J * L0, wt n ≤ (1 + e1) * (-(n : ℝ) * (u / (J * L0 : ℕ))).exp)
 (hth : ∀ j ∈ Icc (M0 * L0 + 1) (J * L0), 0 ≤ th j ∧ th j ≤ 1) (hvd : ∀ i < J - M0, val i =
 (∑ j ∈ Icc ((M0 + i) * L0 + 1) ((M0 + i + 1) * L0), th j / j) /
 ∑ j ∈ Icc ((M0 + i) * L0 + 1) ((M0 + i + 1) * L0), 1 / (j : ℝ)) :
 let G:=J*L0;let d0N:ℝ:=(M0:ℝ)/J;let dN:=u/G
    let f:=stepFun (J-M0) (fun i=>((M0+i:ℕ):ℝ)/J) val
    ∑n∈range (Q0*L),wt n*h5 (M0*L0+1) G th (k-n) ≤
      (1+e1)*(e1+dN).exp/u *
        ((∫t in Set.Ioi (0:ℝ),(-t).exp*stepVolterra d0N f ((k*dN-t)/u)) +
          3/4*e1):=by
 intro G d0N dN f;have hv:=jO (by omega) (by omega) hth hvd;set M:=M0*L0
 obtain⟨_, -,gb⟩:=jF (by omega) hMJ hv;set g:=stepVolterra d0N f;set R:=(J:ℝ)/M0
 have : 0<M0:=(by omega);have : 0<L0:=(by omega);have : 0<J:=by omega
 have Lp:(0:ℝ)<L:=mod_cast hL;have G0:(0:ℝ)<G:=by positivity
 have dNp:=div_pos hu G0;have di:R≤2/d0:=by simpa[R] using inv_anti₀ (half_pos hd0) dlo
 let r n:=g (((k-n:ℕ):ℝ)/G);let a (n:ℕ):=(n:ℝ)*dN
 have fe:G*(2*L0*(j9 G-j9 M).exp/(M+1:ℕ))≤L*(e1/8):=by
  have gm:(G:ℝ)/M=R:=by push_cast[G,M,R];field_simp
  have Mp:(0:ℝ)<M:=by positivity
  grw [show j9 G-j9 M≤1+R.log by
   rw[←gm,log_div G0.ne' Mp.ne'];linarith[(ja G (Nat.cast_pos.mp G0)).2,
    (ja M (Nat.cast_pos.mp Mp)).1,log_le_log Mp (Nat.cast_le.mpr M.le_succ)],
   ←Nat.cast_le.mpr M.le_succ,exp_add,gl.2.le]
  rw[exp_log (by positivity),mul_comm (G:ℝ),div_mul_eq_mul_div,mul_div_assoc,gm]
  refine(mul_le_mul (kL (kL di (by norm_num))
   (by positivity)) di (by positivity) (by positivity)).trans ?_
  have e:2*(L0:ℝ)*(11/4*(2/d0))*(2/d0)=22*L0/d0^2:=by field_simp;ring
  exact e.le.trans ((show 22*(L0:ℝ)/d0^2≤24*L0/d0^2 by gcongr;norm_num).trans
   ((div_le_iff₀' Lp).mp ((div_div (24*(L0:ℝ)) (d0^2) L).trans_le hfp)))
 have sd:16*R^2*R ^ ⌊R⌋₊ / L0≤e1/8:=by
  grw [show R ^ ⌊R⌋₊ ≤ (2/d0) ^ ⌊2/d0⌋₊ from (pow_le_pow_left₀ (by positivity) di _).trans
   (pow_le_pow_right₀ ((one_le_div hd0).mpr (by linarith[dlo.trans dhi])) (Nat.floor_mono di)),
   di];exact(le_of_eq (by ring)).trans hdc
 trans (1+e1)*e1.exp/G*∑n∈range (Q0*L),(-a n).exp*(r n+e1/4)
 · have bj (h:ℕ→ℝ) Q:∑n∈range (Q*L),h n=∑q∈range Q,∑l∈range L,
    h (q*L+l):=by induction Q with
    | zero=>simp | succ _ i=>rw[add_mul,one_mul,sum_range_add,i,sum_range_succ]
   rw[bj,bj,mul_sum];refine sum_le_sum fun q hq => ?_
   have : (q+1)*L≤_:=Nat.mul_le_mul_right L (mem_range.mp hq);rw[add_mul,one_mul] at this
   have fp:=(abs_le.mp (jk (by omega) hMJ (by omega) hL hth (fb:=fun j=>f (j/G))
    (fun h l j m=>by obtain⟨_,_⟩:=mem_Icc.mp m;exact(ju (jB (by omega) hMJ).2.2
     val l ((div_lt_div_iff₀ (by positivity) G0).mpr (by dsimp[G];norm_cast;nlinarith))
     ((div_le_div_iff₀ G0 (by positivity)).mpr (by
      dsimp[G];norm_cast;rw[←add_assoc];nlinarith))).trans (hvd h l))
    (k:=k-q*L) (by omega) (by omega))).2
   rw[←mul_sub,one_div_mul_eq_div,div_mul_eq_div_div_swap,div_le_div_iff_of_pos_right Lp] at fp
   have fb:=(kL fp G0.le).trans fe;rw[mul_sub,sub_le_iff_le_add'] at fb
   grw [sum_le_sum fun l m=>show _≤(1+e1)*(-a (q*L)).exp *
     h5 (M+1) G th (k-q*L-l) by
     have := mem_range.mp m;rw[Nat.sub_sub];exact kR ((hwt _ (by
      omega)).trans (by simp only[a,neg_mul];gcongr;omega)) (j8 M.succ_pos
      (fun _ h=>(hth _ h).1) _),←mul_sum,
    show ∑l∈range L,h5 (M+1) G th (k-q*L-l) ≤
     (∑l∈range L,(r (q*L+l)+e1/4))/G from (le_div_iff₀' G0).mpr (by
      have d1:=sum_le_sum fun l (m:l∈range L) =>
       show (G:ℝ)*h5 (M+1) G (fun j=>f (j/G)) (k-q*L-l)≤ r (q*L+l)+e1/8
       by
        have := mem_range.mp m;dsimp only[r];rw[Nat.sub_sub]
        exact(sub_le_iff_le_add'.mp (abs_le.mp (jI (by omega) hMJ (by omega) dhi hv
         (show M<_ by omega) (show _≤G by omega))).2).trans (add_le_add le_rfl sd)
      rw[←mul_sum] at d1;refine(fb.trans (add_le_add d1 le_rfl)).trans_eq ?_
      simp only[sum_add_distrib,sum_const,card_range,nsmul_eq_mul];ring)]
   set S1:=∑l∈range L,(r (q*L+l)+e1/4);set S2:=∑l∈range L,(-a (q*L+l)).exp*(r (q*L+l)+e1/4)
   rw[show (1+e1)*(-a (q*L)).exp*(S1/G)=(1+e1)/G*((-a (q*L)).exp*S1) by
    field_simp,show (1+e1)*e1.exp/G*S2=(1+e1)/G*(e1.exp*S2) by field_simp]
   refine kL ?_ (by positivity);dsimp only[S1,S2]
   simp_rw[mul_sum];refine sum_le_sum fun l m => ?_
   rw[←mul_assoc,←exp_add];exact kR (exp_le_exp.mpr (by
    push_cast[a];nlinarith only[dNp,hLd,(mod_cast (mem_range.mp m).le:(l:ℝ)≤L)]))
    (add_nonneg (gb _).2.1 (by positivity))
 rw[show (1+e1)*(e1+dN).exp/u=(1+e1)*e1.exp/G*(dN.exp/dN) by
  rw[exp_add];dsimp[dN];field_simp,mul_assoc];gcongr
 rw[div_mul_eq_mul_div,le_div_iff₀' dNp]
 simpa only[a,neg_mul] using jP he1 (by omega) hMJ (by omega) hu dhi di hlp hjm hQL hk hv
private noncomputable def jR M L (t : ℕ → ℝ) i:=
 let S:=Icc ((M+i)*L+1) ((M+i+1)*L);(∑j∈S,t j/j)/∑j∈S,1/(j:ℝ)
private lemma jT (c a : ℝ) (p : 0 < a := by norm_num) : ∀ᶠ n:ℕ in atTop,c≤(n:ℝ).log^a:=
 ((tendsto_rpow_atTop p).comp (tendsto_log_atTop.comp
  (tendsto_natCast_atTop_iff.2 tendsto_id))).eventually_ge_atTop c
private lemma jU (c a r : ℝ) (p : 0 < a := by norm_num) (s : 0 < r := by positivity) :
  ∀ᶠ n:ℕ in atTop,c/(n:ℝ).log^a≤ r:=(jT (1 ⊔ c/r) a p).mono fun _ q =>
 (div_le_iff₀ (by linarith[le_sup_left.trans q])).2 ((div_le_iff₀' s).1 (le_sup_right.trans q))
private lemma jV (k a r : ℝ) (p : 0 < a := by positivity) (s : 0 < r := by positivity) :
  ∀ᶠ n:ℕ in atTop,(n:ℝ).log^k*(n:ℝ)^(-a)≤ r:=(((isLittleO_log_rpow_rpow_atTop k
 p).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_iff.2 tendsto_id)).eventually
 (eventually_le_nhds s)).mono fun _=>by simp[rpow_neg,div_eq_mul_inv]
private lemma jW (Y : ℝ) {d : ℝ} (p : 0 < d) (m : d < 1 / 10000) : ∀ᶠ N:ℕ in atTop,
 let u:=(N:ℝ).log;let L := ⌊u^(1/8:ℝ)⌋₊;let J := ⌊u^(23/8:ℝ)⌋₊;let M := ⌊d*J⌋₊
  let K:=M*L;let h:=u/(J*L:ℕ);let W:=((K+1:ℕ)*h).exp;16≤N∧4≤L∧4≤M ∧
  M<J∧u⁻¹^2≤h∧h≤2*u⁻¹^2∧d/2≤M/J∧(M:ℝ)/J≤d∧Y ⊔ 11<W ∧
  (N:ℝ)^(d/2)≤W∧W≤N∧4/5*u^(1/8:ℝ)≤L∧d/4*u^3≤K ∧
  K*h=(M:ℝ)/J*u:=by
 filter_upwards [eventually_ge_atTop 16,jT 5 (1/8),jT (10/d) (23/8),
  jT (2*(Y ⊔ 11+1)/d) 1] with N n q j y
 intro u L J M K h W;set a:=u^(1/8:ℝ);set b:=u^(23/8:ℝ);set G:=J*L
 have dj:=(div_le_iff₀' p).1 j
 have f:4≤L:=Nat.le_floor (by linarith only[q]:(4:ℝ)≤a)
 have e:(1:ℝ)<N:=by norm_cast;omega
 have o:0<u:=log_pos e;have bj:=Nat.lt_floor_add_one b
 have d8:8≤d*J:=by nlinarith only[p,m,dj,bj]
 have l:4/5*a≤L:=by linarith only[q,Nat.lt_floor_add_one a]
 have c:(0:ℝ)<J:=by nlinarith only[p,d8]
 have s:M<J:=Nat.cast_lt.1
  ((Nat.floor_le (by positivity)).trans_lt (by nlinarith only[m,c]))
 have r:b*a=u^3:=by rw[←rpow_add o];norm_num
 have k:u^3/2≤G:=by
  push_cast[G];grw [←show 4/5*b≤J by nlinarith only[p,m,dj,bj],←l]
  nlinarith only[r,pow_pos o 3]
 have g:(0:ℝ)<G:=lt_of_lt_of_le (by positivity) k
 have v:d/2≤M/J:=(le_div_iff₀ c).2 (by linarith only[d8,Nat.lt_floor_add_one (d*J)])
 have w:(K:ℝ)=M/J*G:=by push_cast[K,G];field_simp
 have x:(K:ℝ)*h=M/J*u:=by rw[w,mul_assoc,mul_div_cancel₀ _ g.ne']
 have ku:d/2*u≤(K+1:ℕ)*h:=by grw [←Nat.cast_le.2 K.le_succ];rw[x];gcongr
 have gu:(G:ℝ)≤u^3:=r▸by push_cast[G];gcongr <;> exact Nat.floor_le (by positivity)
 have kg:((K+1:ℕ):ℝ)≤G:=mod_cast
  (by have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt s);rw[Nat.succ_mul] at this;omega)
 refine⟨n,f,Nat.le_floor (by linarith only[d8]:(4:ℝ)≤_),s,
  by rw[inv_pow,←one_div,div_le_div_iff₀ (by positivity) g];linarith only[gu],
  by rw[inv_pow,←div_eq_mul_inv,div_le_div_iff₀ g (by positivity)];linarith only[k],v,
  (div_le_iff₀ c).2 (Nat.floor_le (by positivity)), ?_,
  by rwa[rpow_def_of_pos (zero_lt_one.trans e),exp_le_exp,mul_comm],
  by rw[←exp_log (zero_lt_one.trans e),exp_le_exp,mul_div_assoc',div_le_iff₀ g]
     nlinarith only[o,kg],l,
  by rw[w];grw [←v,←k];linarith only[p,pow_pos o 3],x⟩
 rw[rpow_one,div_le_iff₀ p] at y;linarith only[y,ku,add_one_le_exp ((K+1:ℕ)*h)]
open Set in
private lemma jX {g : ℝ → ℝ} {a u b s B e : ℝ} (m : Measurable g) (G : ∀ y, 0 ≤ g y ∧ g y ≤ B)
 (p : 0 < u) (t : 0 ≤ s) (r : 0 ≤ b) (L : b ≤ 5 / 4 * s * u) (A : u ≤ a + b)
 (X : (a + b - u) * B ≤ e / 8) (D : (-(s / 2 * u)).exp * B ≤ e / 8) :
 (∫z in Ioi 0,(-z).exp*g ((a-z)/u)) ≤
 (∫z in Ioi 0,(-z).exp*(Icc (1-2*s) 1).indicator g (1-(b+z)/u))+e/4:=by
 set x:=a+b-u;let T:=s/2*u;let f z:=(-z).exp*g ((a-z)/u)
 let d z:=1-(b+z)/u;let q z:=(-z).exp*g (d z);let K:=Icc (1-2*s) 1
 have o:0≤x:=by linarith
 have I {y:ℝ}:MeasurableSet (Ioi y):=measurableSet_Ioi
 have P {c:ℝ→ℝ} {y} (n:0≤y) (w:IntegrableOn c (Ioi 0)) :
  ∫z in Ioi 0,c z=(∫z in Ioc 0 y,c z)+∫z in Ioi y,c z:=by
  rw[←Ioc_union_Ioi_eq_Ioi n];exact setIntegral_union Ioc_disjoint_Ioi_same I
   (w.mono_set Ioc_subset_Ioi_self) (w.mono_set (Ioi_subset_Ioi n))
 have O {c} (w:Measurable c) (h:∀z,0≤ c z∧c z≤B):=(gF (a:=0) w fun z _=>h z).1
 have w:Measurable d:=by fun_prop
 have i:IntegrableOn f _:=O (m.comp (by fun_prop)) fun _=>G _
 have j:IntegrableOn q _:=O (m.comp w) fun _=>G _
 have l:IntegrableOn (fun z=>_*K.indicator g (d z)) _ :=
  O ((m.indicator (s:=K) measurableSet_Icc).comp w) fun z=>by
   by_cases h:d z∈K <;> simp[h,G,(G 0).1.trans (G 0).2]
 rw[P o i,show ∫z in Ioi x,f z=(-x).exp*∫z in Ioi 0,q z by
  simp_rw[←integral_indicator I];rw[←integral_add_right_eq_self _ x,←integral_const_mul]
  congr 1 with z;simp only[indicator,Set.mem_Ioi,lt_add_iff_pos_left];split_ifs
  · simp only[f,q,d];rw[show a-(z+x)=u-(b+z) by linarith,sub_div,div_self p.ne',
     neg_add,exp_add];ring
  · exact(mul_zero _).symm]
 grw [(gC o (i.mono_set Ioc_subset_Ioi_self) fun _ c=>(mul_le_of_le_one_left (G _).1
    (by simpa using c.1.le)).trans (G _).2).trans (by rwa[sub_zero]:_≤e/8),
  mul_le_of_le_one_left (setIntegral_nonneg I fun _ _=>mul_nonneg (exp_nonneg _) (G _).1)
   (by simpa using o)]
 rw[P (by positivity : 0≤T) j,setIntegral_congr_fun measurableSet_Ioc fun z ⟨c,k⟩ =>
  show q z=(-z).exp*K.indicator g (d z) by
   dsimp only[q];rw[indicator_of_mem (Set.mem_Icc.2 ⟨by
    rw[le_sub_comm,div_le_iff₀ p];nlinarith only[L,show z≤ s/2*u from k,t,p],
    sub_le_self _ (by positivity)⟩)]]
 grw [setIntegral_mono_set l (.of_forall fun _=>mul_nonneg (exp_nonneg _)
    (indicator_nonneg (fun _ _=>(G _).1) _)) (.of_forall fun _=>(·.1)),
  (setIntegral_mono_on (j.mono_set (Ioi_subset_Ioi (by positivity))) ((gE T).1.mul_const B) I
   fun _ _=>kL (G _).2 (exp_nonneg _)).trans
   (by rwa[integral_mul_const,(gE T).2]:_≤e/8)]
 exact le_of_eq (by ring)
private lemma jY {e h v : ℝ} {M G : ℕ} {V : Finset ℕ} {t : ℕ → ℝ} (p : 0 < e) (q : 0 < h)
 (r : h ≤ 1 / 2) (m : 0 < M) (B : M + 1 ≤ G) (u : 0 ≤ v) (T : ∀ j, 0 ≤ t j ∧ t j ≤ 1)
 (H : ∀ j ∈ Icc (M + 1) (G - 1), jh h V (j + 1) ≤ (1 + v) * t j)
 (l : (G / (M + 1) : ℕ) * (1 / (M + 1 : ℕ) + h + v) ⊔ j9 G / (M + 1 : ℕ) ≤ (1 + e).log) :
 let E (n:ℕ):=(-(n:ℝ)*h).exp;let W:=((M+1:ℕ)*h).exp
  let C k n:=ji h (M+1) n*h5 (M+1) G t (k-n)
  (∀y∈V,y.Prime∧W<y)→(∀n≤G,ji h (M+1) n≤(1+e)*E n) ∧
   (∀X,1≤X→X.log≤G*h→ let k := ⌈X.log/h⌉₊;k≤G∧k*h≤X.log+h ∧
    semigroupCount V X/X≤h.exp*((1+e)*∑n∈range (k+1),C k n)) ∧
   ∀a k,a≤k→ k≤G→M+1≤k→∑n∈Icc a k,C k n≤(1+e)*(W⁻¹+6*E a/(M*h)) :=
 by
 intro E W C P;have ⟨l,w⟩:=sup_le_iff.1 l;have z:0<1+e:=by positivity
 have f n (y:n≤G):ji h (M+1) n≤(1+e)*E n:=by
  rw[ji,mul_comm,←exp_log z];gcongr;refine(qA (fun _ _=>by positivity)
   fun _ _=>(add_comm (1:ℝ) _).trans_le (add_one_le_exp _)).trans ?_
  rw[←exp_sum,exp_le_exp];simp_rw[←div_div,←sum_div];rw[j9] at w
  grw [Icc_subset_Icc_right y];exact w
 have o:∀n,0≤h5 (M+1) G t n:=j8 (by omega) fun j _=>(T j).1
 refine⟨f,fun X a d => ?_,fun a k b y c => ?_⟩
 · intro k;have x:0<X:=by linarith
   have c:(k:ℝ)*h≤X.log+h:=by
    simpa[add_mul,q.ne'] using kR
     (Nat.ceil_lt_add_one (div_nonneg (log_nonneg a) q.le)).le q.le
   have y:=Nat.ceil_le.2 ((div_le_iff₀ q).2 d);refine⟨y,c, ?_⟩;rw[div_eq_mul_inv]
   refine(mul_le_mul (show _≤(semigroupCount V (k*h).exp:ℝ) by
     simp only[semigroupCount];exact_mod_cast card_le_card fun _ s=>by
      have ⟨a,b⟩:=(g7 x.le).1 s;exact(g7 (exp_nonneg _)).2
       ⟨a,b.trans ((exp_log x).symm.trans_le (exp_le_exp.2 ((div_le_iff₀ q).1 (Nat.le_ceil _))))⟩)
    (show _≤h.exp*E k by rw[←exp_log x,←exp_neg,←exp_add,exp_le_exp];linarith only[c])
    (inv_nonneg.2 x.le) (Nat.cast_nonneg _)).trans ?_
   rw[mul_left_comm,mul_comm _ (E k)]
   refine kL ((jj q (by omega) B P u (fun n _=>(T n).1) H y).trans
    (kR ?_ (sum_nonneg fun _ _=>mul_nonneg (by rw[ji];positivity)
     (o _)))) (exp_nonneg _)
   rw[←exp_log z,Nat.cast_succ (M+1),add_div,div_self (by positivity),
    add_comm (1:ℝ),add_comm 1 v]
   exact(pow_le_pow_left₀ (by positivity) (mul_le_mul (kR
    (add_one_le_exp _) (exp_nonneg _)) (add_one_le_exp v) (by positivity) (by positivity)) _).trans
    (by rwa[←exp_add,←exp_add,←exp_nat_mul,exp_le_exp])
 · rw[←add_sum_erase _ _ (mem_Icc.2 ⟨b,le_rfl⟩),mul_add];dsimp only[C]
   rw[Nat.sub_self,h7,mul_one];refine add_le_add
    (by grw [f k y];dsimp only[E];grw [←Nat.cast_le.2 c];rw[←exp_neg,neg_mul])
    ((?_:_≤(1+e)*(exp 1/M)*∑n∈Icc a k,E n).trans (by
     grw [(gA q r).2 a k,show exp 1≤3 by linarith[gl.2]]
     exact le_of_eq (by simp only[E,div_eq_mul_inv,mul_inv_rev];ring)))
   rw[mul_sum];refine(sum_le_sum fun n s => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _=>by positivity)
   have ⟨_,s⟩:=mem_erase.1 s;have := (mem_Icc.1 s).2;have := o (k-n)
   grw [f n (by omega),jg (by omega) (fun n _=>T n) (by omega : 1≤k-n)]
   rw[Nat.add_sub_cancel];exact le_of_eq (by ring)
private lemma jZ {W Y u d e : ℝ} {U V S : Finset ℕ} (w : 11 ≤ W) (y : 0 < Y) (o : 0 < u)
 (z : 0 < e) (p : 0 < d) (m : d < 1 / 8) (a : W.log ≤ 2 * d * Y.log) (b : 3 / 4 * u ≤ Y.log)
 (i : W⁻¹ ≤ e / (8 * u)) (r : 6 * (6 - 1 / (2 * d)).exp ≤ e)
 (Q : ∀ q ∈ U, q.Prime ∧ (11 : ℝ) ≤ q ∧ (q : ℝ) ≤ W) (H : ∀ q ∈ V, W < q)
 (s : S ⊆ semigroupLe U Y) (g : ∀ x ∈ S, Y / W < x) :
 ∑x∈S,1/(x:ℝ)*(semigroupCount V (Y/x)/(Y/x))≤eulerFactor U/u*(2*e):=by
 have k:0<W:=by linarith
 refine(?_:_≤(semigroupCount U Y:ℝ)/Y).trans ((div_le_iff₀ y).2 ?_)
 · rw[semigroupCount];grw [←Nat.cast_le.2 (card_le_card s)]
   rw[div_eq_mul_inv,←nsmul_eq_mul,←sum_const];gcongr with x t
   have c:(0:ℝ)<x:=mod_cast ((g7 y.le).1 (s t)).1.1
   grw [show (semigroupCount V _:ℝ)≤1 by
    rw[semigroupCount];exact_mod_cast (card_le_card (t:={1}) fun n q=>by
     have ⟨⟨f,l⟩,v⟩:=(g7 (div_pos y c).le).1 q;rw[mem_singleton];by_contra h
     have ⟨j,A,B⟩:=Nat.exists_prime_and_dvd h
     nlinarith only[c,k,show (j:ℝ)≤n from mod_cast Nat.le_of_dvd f B,
      (div_lt_iff₀ k).1 (g x t),H j (l (Nat.mem_primeFactors.2 ⟨A,B,f.ne'⟩)),
      (le_div_iff₀ c).1 v]).trans
     (card_singleton 1).le]
   exact le_of_eq (by field_simp)
 · have E:=gJ fun q t=>(Q q t).1;have := E.le;have : 0<Y.log:=by linarith
   grw [gQ w (by rw[←exp_log y,←exp_log k,←exp_nat_mul];gcongr;push_cast;nlinarith) Q,
    ←show 1/(2*d)≤Y.log/W.log from (div_le_div_iff₀ (by positivity)
     (log_pos (by linarith))).2 (by nlinarith),r,←b];rw[div_eq_mul_inv (3*Y)];grw [i]
   rw[show (_+_)*_=41/24*(Y*(eulerFactor U/u)*e) by field_simp;ring]
   nlinarith[mul_pos y (div_pos E o)]
private lemma k3 {e d c b : ℝ} (l : 0 < e) (v : 0 < d) (T : d < 1 / 10000) (hc : 0 ≤ c)
 (hb : 0 ≤ b) : ∀ᶠ N:ℕ in atTop, let u:=(N:ℝ).log;let A := ⌊u^(1/8:ℝ)⌋₊;let J := ⌊u^(23/8:ℝ)⌋₊
  let G:=J*A;let K := ⌊d*J⌋₊ * A+1;let h:=u/G;let L := ⌊e/h⌋₊
  let Q := ⌈192/(d*e^2)⌉₊;h≤e*d/32∧((Q*L+K:ℕ):ℝ)<98/100*G ∧
  (G/K:ℕ)*(1/(K:ℝ)+h+c/u^2) ⊔ j9 G/K≤(1+e).log ∧
  24*(A:ℝ)/(d^2*L)≤e/8∧(-(Q*L:ℕ)*h).exp≤d*e/96∧b/A≤e/8:=by
 set Q := ⌈192/(d*e^2)⌉₊
 filter_upwards [jW 11 v T,jU ((16+2*c)/d) 2 (1+e).log (s:=log_pos (by linarith)),
  jT (4/d ⊔ 4*(e*Q+1)) 1,jU 2 2 (e*d/32),
  jU (96/(d^2*e)) (15/8) (e/8),jU (5/4*b) (1/8) (e/8)] with
  N ⟨_,L4,_,MJ,h0,h1,dl,dh,_,_,_,Ll,Ml,Md⟩ qm q1 qh qf q8
 dsimp only;set u:=(N:ℝ).log;set o:=u^(1/8:ℝ);set A := ⌊o⌋₊
 set J := ⌊u^(23/8:ℝ)⌋₊;set M := ⌊d*J⌋₊ * A;set K:=M+1;set G:=J*A
 set h:=u/G;set L := ⌊e/h⌋₊;simp only[rpow_one,rpow_ofNat,sup_le_iff] at qm q1 qh
 have dq:=(div_le_iff₀ v).1 q1.1;have F:0<u:=lt_of_lt_of_le (by positivity) q1.1
 have u2:2≤u:=by nlinarith only[dq,F,T]
 have G1:=Nat.mul_pos (Nat.zero_lt_of_lt MJ) (Nat.zero_lt_of_lt L4)
 have G0:(0:ℝ)<G:=mod_cast G1;have : 0<o:=by positivity
 have f:0<h:=div_pos F G0;have Gd:G*h=u:=mul_div_cancel₀ _ G0.ne'
 have h2:h≤2/u^2:=by rwa[inv_pow,←div_eq_mul_inv] at h1
 have h3:=h2.trans qh;have K1:=Ml.trans (Nat.cast_le.2 M.le_succ)
 have eL:e/2≤L*h:=by
  linarith[(div_lt_iff₀ f).1 (Nat.lt_floor_add_one (e/h)),
   show h≤e/32 by nlinarith only[h3,T,l]]
 refine⟨h3,by
  rw[Nat.cast_add,Nat.cast_mul,Nat.cast_succ]
  have a:(Q:ℝ)*L≤e*Q*u^2:=by
   grw [Nat.floor_le (by positivity),←h0];simp only[inv_pow,div_inv_eq_mul]
   exact le_of_eq (by ring)
  have u4:4≤u^2:=by nlinarith only[u2]
  have b:4*(e*Q*u^2)+16≤2*G:=((by linarith only[u4] :
   _≤4*(e*Q+1)*u^2).trans (kR q1.2 (sq_nonneg u))).trans
   ((div_le_div_iff₀ G0 (sq_pos_of_pos F)).1 h2)
  have g1:=(le_of_mul_le_mul_right (by rw[Md,mul_assoc,Gd];gcongr : (M:ℝ)*h≤d*G*h)
   f).trans (kR T.le G0.le)
  linarith only[a,b,g1,G0],
  sup_le (by
   have dM:d*u≤2*(K*h):=by
    linarith[show d/2*u≤K*h by grw [←Nat.cast_le.2 M.le_succ];rw[Md];gcongr]
   have g2:((G/K:ℕ):ℝ)≤2/d:=Nat.cast_div_le.trans ((div_le_div_iff₀ (by positivity)
    v).2 (le_of_mul_le_mul_right (by rw[mul_right_comm,Gd,mul_comm u,mul_assoc];exact dM) f))
   have k2:u^2≤K:=le_of_mul_le_mul_left ((kR dq (sq_nonneg u)).trans
    ((by ring : u*d*u^2=4*(d/4*u^3)).trans_le
     (kL K1 (by norm_num)))) (by norm_num)
   refine(?_:_≤2/d*(1/u^2+2/u^2+c/u^2)).trans (qm.trans' ?_)
   · gcongr
   · rw[←add_div,←add_div,←mul_div_assoc,div_mul_eq_mul_div];gcongr;linarith only) (by
   grw [show j9 G≤4*u by
    linarith only[u2,log_le_sub_one_of_pos F,(ja G G1).2,show (G:ℝ).log≤3*u.log by
     simpa using log_le_log G0 (show (G:ℝ)≤u^3 by
      rwa[inv_pow,le_div_iff₀ G0,inv_mul_le_iff₀ (by positivity),←pow_succ] at h0)],←K1,
    ←qm]
   rw[show 4*u/(d/4*u^3)=16/d/u^2 by field_simp;ring];gcongr
   linarith only[hc]),
  by
   have := rpow_pos_of_pos F (15/8);have p:=eL;grw [h2] at p
   grw [Nat.floor_le (by positivity),←show e*u^2/4≤L by
    rw[mul_div_assoc',le_div_iff₀' (by positivity)] at p;linarith,←qf]
   rw[show u^2=o*u^(15/8:ℝ) by rw[←rpow_add F];norm_num]
   exact le_of_eq (by field_simp;ring),by
  rw[neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  grw [←(add_one_le_exp _).trans' (le_add_of_nonneg_right one_pos.le)]
  rw[Nat.cast_mul,mul_assoc];grw [←Nat.le_ceil _,←eL];exact le_of_eq (by field_simp;ring),
  by grw [←Ll,←q8];exact le_of_eq (by field_simp)⟩
private lemma k4 {e d u h Y R W B : ℝ} {U V S : Finset ℕ} (l : 0 < e) (H : e < 1 / 10000)
 (v : 0 < d) (T : d < 1 / 10000) (F : 0 < u) (C : 0 < Y) (r : 0 < R) (wg : 11 ≤ W)
 (R1 : 30 * (4 - R).exp / d ≤ e) (Wi : W⁻¹ ≤ e / (8 * u)) (dM : d / 2 * u ≤ B)
 (de : h.exp * (1 + e) ≤ 3 / 2) (Qp : ∀ p ∈ U, p.Prime ∧ (11 : ℝ) ≤ p ∧ (p : ℝ) ≤ W)
 (hs : ∀ a ∈ S, a ∈ semigroupLe U Y ∧ W ^ R < a ∧ a ≤ Y / W)
 (hv : ∀ a : ℕ, 0 < a → W ≤ Y / a → semigroupCount V (Y / a) / (Y / a) ≤
 h.exp * ((1 + e) * ((1 + e) * (W⁻¹ + 6 / B)))) :
 ∑a∈S,1/(a:ℝ)*(semigroupCount V (Y/a)/(Y/a))≤eulerFactor U/u*e:=by
 have := (gJ fun p s=>(Qp p s).1).le
 refine((sum_le_sum fun a s=>kL (?_:_≤30/(d*u))
  (by positivity)).trans_eq (sum_mul ..).symm).trans
  ((kR (gP wg r Qp fun a s =>
   ⟨((g7 C.le).1 (hs a s).1).1,(hs a s).2.1⟩) (by positivity)).trans
   ((by simp only[div_eq_mul_inv,mul_inv_rev];ring :
    _=eulerFactor U/u*(30*(4-R).exp/d)).trans_le
    (kL R1 (by positivity))))
 have ⟨p,_,q⟩:=hs a s;have O:=((g7 C.le).1 p).1.1;have wp:0<W:=by linarith
 have t0:W⁻¹+6/B≤13/(d*u):=(add_le_add Wi
  (div_le_div_of_nonneg_left (by norm_num) (by positivity) dM)).trans
  ((show e/(8*u)+6/(d/2*u)=(e*d/8+12)/(d*u) by
   conv_lhs=>enter [1,1];rw[←mul_one e,←div_self v.ne']
   simp only[div_eq_mul_inv,mul_inv_rev];ring).trans_le (by gcongr;nlinarith only[H,T,v]))
 refine((hv a O ((le_div_iff₀ (mod_cast O)).2 (by linarith[(le_div_iff₀ wp).1 q]))).trans
  (kL (kL
   (kL t0 (by positivity)) (by positivity)) (exp_nonneg _))).trans ?_
 rw[←mul_assoc,←mul_assoc]
 refine(kR (kR de (by positivity))
  (by positivity)).trans ?_
 rw[←mul_div_assoc];gcongr;linarith only[H]
private lemma k5 {e d c : ℝ} (K : ℕ) (l : 0 < e) (H : e < 1 / 10000) (v : 0 < d)
 (T : d < 1 / 10000) (R1 : 30 * (4 - d ^ (-(1 / 2 : ℝ))).exp / d ≤ e)
 (R2 : 6 * (6 - 1 / (2 * d)).exp ≤ e) (hc : 0 ≤ c) : ∀ᶠ N:ℕ in atTop,
 let u:=(N:ℝ).log;let A := ⌊u^(1/8:ℝ)⌋₊;let J := ⌊u^(23/8:ℝ)⌋₊;let B := ⌊d*J⌋₊
  let h:=u/(J*A:ℕ);let W:=((B*A+1:ℕ)*h).exp
  ∀(P:Finset ℕ) t w (I:ℝ) (m:ℕ),
   let U:=P.filter fun p:ℕ=>p≤W;let r:ℝ:=B/J;let z i:ℝ:=(B+i:ℕ)/J
   let g:=stepVolterra r (stepFun (J-B) z w)
   let g1 (a:ℕ):=∫s in Set.Ioi 0,(-s).exp *
    (Set.Icc (1-2*d.sqrt) 1).indicator g (1-((a:ℝ).log+(m:ℝ).log+s)/u)
   (∀p∈P,p.Prime∧(11:ℝ)≤p)→(∀j,0≤t j∧t j≤1) →
   (∀i<J-B,w i=jR B A t i)→ m∈Icc 1 K →
   (∀i∈Icc (B*A+1) (J*A-1),jh h (P.filter fun p:ℕ=>W<p) (i+1) ≤
    (1+c/u^2)*t i)→(∀S:Finset ℕ,(∀a∈S,IsInSemigroup U a) →
    (∑a∈S,1/(a:ℝ)*g1 a)≤eulerFactor U*I) →
   semigroupCount P (N/m)/(N/m)≤eulerFactor U/u*((1+5*e)*I+5*e):=by
 set Q := ⌈192/(d*e^2)⌉₊;set R:=d^(-(1/2:ℝ))
 let D:=64/d^2*(2/d) ^ ⌊2/d⌋₊ ⊔ 12/d^2 ⊔ 4/d*Q*e
 have sd:d.sqrt<1/100:=by rw[sqrt_lt' (by norm_num)];linarith
 filter_upwards [jW 11 v T,k3 l v T hc (by positivity : 0≤D),
  jT (2 ⊔ 4*(K:ℝ).log ⊔ 4*(R+(K:ℝ).log)/d.sqrt) 1,
  jV 1 (d/2) (e/8),jV 0 (d.sqrt/2) (e*d/16)] with
  N ⟨_,L4,M4,MJ,_,_,dl,dh,Wg,WN,_,_,_,Md⟩ ⟨h3,QG,cl,qf,qt,q8⟩ q1 N2 Ns
 set u:=(N:ℝ).log;set A := ⌊u^(1/8:ℝ)⌋₊;set J := ⌊u^(23/8:ℝ)⌋₊;set B := ⌊d*J⌋₊
 set G:=J*A;set M:=B*A;set h:=u/G;set L := ⌊e/h⌋₊;set W:=((M+1:ℕ)*h).exp
 intro _ _ _ _ _ _ P t w I m U r z g g1 hP ht hw hm ha jl
 simp only[rpow_one,rpow_zero,one_mul,sup_le_iff,max_self] at q1 Wg N2 Ns
 have rp:0< r:=by linarith
 have Np:(0:ℝ)<N:=by norm_cast;omega
 have u2:2≤u:=q1.1.1;have F:0<u:=by linarith
 have G0:(0:ℝ)<G:=mod_cast Nat.mul_pos (Nat.zero_lt_of_lt MJ) (Nat.zero_lt_of_lt L4)
 have f:0<h:=div_pos F G0;have Gd:G*h=u:=mul_div_cancel₀ _ G0.ne'
 have dM:d/2*u≤M*h:=Md▸by gcongr
 have Wi:W⁻¹≤e/(8*u):=by
  grw [←WN];rw[←rpow_neg Np.le,le_div_iff₀' (by positivity)];linarith only[N2]
 have Ld:(L:ℝ)*h≤e:=(le_div_iff₀ f).1 (Nat.floor_le (by positivity))
 have e1:h≤e/32:=by nlinarith only[h3,T,l]
 have e2:(e+2*h).exp≤1+2*e:=(gv (by linarith) (by linarith)).trans
  (by nlinarith only[l,H,f,e1])
 have de:h.exp*(1+e)≤3/2:=by
  nlinarith only[e2,exp_le_exp.2 (by linarith : h≤e+2*h),l,H]
 have Kl:R*W.log+(K:ℝ).log≤5/4*d.sqrt*u:=by
  rw[log_exp,Nat.cast_succ,add_mul,Md,one_mul,mul_add,←mul_assoc];grw [dh,
   show h≤1 by linarith only[e1,H]];rw[mul_one,show R*d=d.sqrt by
   rw[sqrt_eq_rpow,←rpow_add_one v.ne'];norm_num]
  linarith only[(div_le_iff₀ (sqrt_pos.2 v)).1 q1.2]
 have bd {x} (q:x≤e*d/16):x*(1/r)≤e/8 :=
  mul_one_div x r▸(div_le_iff₀ rp).2 (by nlinarith only[q,dl,l])
 have b8 {x} (s:x≤D):x/A≤e/8:=(kD s A.cast_nonneg).trans q8
 have ⟨m1,mK⟩:=mem_Icc.1 hm;have mp:(0:ℝ)< m:=mod_cast m1
 have B1:=Nat.zero_lt_of_lt M4;have A1:=Nat.zero_lt_of_lt L4
 have gb y:0≤g y∧g y≤1/r:=(kf rp (fun x _ _ =>
  jw (jB B1 MJ).2.2 (jO B1 A1 (fun j _=>ht j) hw) x) y).2
 have ⟨W1,M1,T1⟩:=jY l f (by linarith) (Nat.mul_pos B1 A1)
  ((Nat.add_le_add_left A1 M).trans (by rw[←Nat.succ_mul];exact Nat.mul_le_mul_right A MJ))
  (by positivity) ht ha cl fun q s=>let ⟨a,b⟩:=mem_filter.1 s;⟨(hP q a).1,b⟩
 set Y:ℝ:=N/m;have C:0<Y:=div_pos Np mp
 have Qp p (s:p∈U):_∧_∧_:=let ⟨a,b⟩:=mem_filter.1 s;⟨(hP p a).1,(hP p a).2,b⟩
 have qp p s:=(Qp p s).1;have := (gJ qp).le;let E:=eulerFactor U/u
 have aN {a:ℕ} (O:0<a):(Y/a).log≤G*h:=Gd.symm▸log_le_log (div_pos C (mod_cast O))
  (by rw[div_div,←Nat.cast_mul];exact div_le_self Np.le (mod_cast Nat.mul_pos m1 O))
 rw[jN P W Y C,←sum_filter_add_sum_filter_not _ fun a:ℕ=>a≤W^R,
  show E*_=E*((1+5*e)*I+2*e)+(E*e+E*(2*e)) by ring]
 have ht1 (a:ℕ) (s:a∈(semigroupLe U Y).filter fun a:ℕ=>a≤W^R) :
   (semigroupCount (P.filter fun p:ℕ=>W<p) (Y/a):ℝ)/(Y/a) ≤
    (1+5*e)/u*g1 a+2*e/u:=by
   have O:=((g7 C.le).1 (mem_filter.1 s).1).1.1;set X:=Y/a
   have Z:(0:ℝ)<a:=mod_cast O;set b:=(a:ℝ).log+(m:ℝ).log
   have y:0≤b:=add_nonneg (log_nonneg (mod_cast O)) (log_nonneg (mod_cast m1))
   have i:b≤5/4*d.sqrt*u:=by
    linarith[log_le_log mp (Nat.cast_le.2 mK),Kl,
     (log_le_log Z (mem_filter.1 s).2).trans_eq (log_rpow (exp_pos _) R)]
   have xl:X.log=u-b:=by rw[log_div C.ne' Z.ne',log_div Np.ne' mp.ne',sub_sub,add_comm]
   have E:=(log_nonneg_iff (div_pos C Z)).1 (by nlinarith only[xl,i,sd,F])
   set k := ⌈X.log/h⌉₊;have ⟨n,x,q⟩:=M1 X E (aN O)
   have t:=Nat.cast_lt.1 ((QG.trans_le ((le_div_iff₀ f).2
    (by rw[mul_assoc,Gd];nlinarith only[xl,i,sd,F]))).trans_le (Nat.le_ceil (X.log/h)))
   have : 0≤g1 a:=setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (exp_nonneg _) (Set.indicator_nonneg (fun _ _=>(gb _).1) _)
   have jm:2*(((Q*L:ℕ):ℝ)/A+1)*(2/d)*h≤e/4:=by
    rw[show _*h=4/d*Q*(L*h)/A+4/d*h by push_cast;ring]
    grw [Ld,b8 le_sup_right,h3]
    rw[show 4/d*(e*d/32)=d/d*(e/8) by ring,div_self v.ne',one_mul]
    linarith only[l]
   have ig:=jX (a:=k*h) (kk r _ z w) gb F d.sqrt_nonneg y i
    (by linarith only[xl,(div_le_iff₀ f).1 (Nat.le_ceil (X.log/h))])
    (bd (by linarith only[x,xl,h3,mul_pos l v]))
    (bd (by rwa[rpow_def_of_pos Np,mul_neg,mul_comm] at Ns))
   have r1:∑n∈range (Q*L),_≤(1+e)*(e+h).exp/u*(g1 a+e) :=
    (jQ l v L4 M4 MJ (Nat.le_floor (by simpa using (one_le_div f).2 (by linarith only[e1,l])))
     F dl (by linarith only[dh,T]) Ld qf (b8 (le_sup_left.trans le_sup_left))
     (by rw[←div_div];exact b8 (le_sup_right.trans le_sup_left)) jm t n W1 (fun j _=>ht j)
     hw).trans (kL (by linarith only[ig])
      (div_nonneg (mul_nonneg (by linarith only[l]) (exp_nonneg _)) F.le))
   have r2:=(T1 (Q*L) k (by linarith only[t]) n ((Nat.le_add_left _ _).trans t.le)).trans
    (kL ((add_le_add Wi ((kD
     (kL qt (by norm_num)) (by positivity)).trans
     (div_le_div_of_nonneg_left (by positivity) (by positivity) dM))).trans_eq
     (show _=e/(4*u) by
      rw[show 6*(d*e/96)/(d/2*u)=d/d*(e/(8*u)) by
       simp only[div_eq_mul_inv,mul_inv_rev];ring,div_self v.ne',one_mul]
      simp only[div_mul_eq_div_div];ring)) (by positivity))
   rw[show Icc (Q*L) k=Ico (Q*L) (k+1) by ext;simp only[mem_Icc,mem_Ico];omega] at r2
   have r3:=(sum_range_add_sum_Ico _ (by linarith only[t]:Q*L≤k+1)).symm.trans_le
    (add_le_add r1 r2)
   refine(q.trans (kL (kL r3 (by positivity))
    (exp_nonneg _))).trans ?_
   let c:=(1+e)^2*(e+2*h).exp
   have c5:c≤1+5*e:=(mul_le_mul (by nlinarith only[l,H]:_≤1+5/2*e) e2
    (exp_nonneg _) (by linarith only[l])).trans (by nlinarith only[l,H])
   rw[show h.exp*_=c/u*g1 a+(c*e+h.exp*(1+e)*((1+e)*e/4))/u by
    simp only[c,two_mul,exp_add,div_mul_eq_div_div];ring]
   refine add_le_add (by gcongr) ((kD (add_le_add
    (kR c5 l.le) (kR de (by positivity)))
    F.le).trans (by gcongr;nlinarith only[l,H]))
 refine add_le_add ((sum_le_sum fun a s =>
  kL (ht1 a s) (one_div_nonneg.2 a.cast_nonneg)).trans ?_) ?_
 · simp_rw[mul_add,sum_add_distrib,←sum_mul,mul_left_comm (1/(_:ℝ)),←mul_sum]
   exact(add_le_add (kL
    (jl _ fun a s=>((g7 C.le).1 (mem_filter.1 s).1).1) (by positivity))
    (kR ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
     by positivity).trans (gO qp Y)) (by positivity))).trans_eq (by ring)
 · rw[←sum_filter_add_sum_filter_not _ fun a:ℕ=>a≤Y/W];refine add_le_add ?_ ?_
   · refine k4 l H v T F C (by positivity) Wg.le R1 Wi dM de Qp (fun _ s =>
      let ⟨p,q⟩:=mem_filter.1 s;let ⟨p,s⟩:=mem_filter.1 p;⟨p,not_le.1 (s:¬_),q⟩)
      fun a O b => ?_
     have ⟨k,_,q⟩:=M1 _ (by linarith) (aN O)
     refine q.trans (kL (kL ?_ (by positivity))
      (exp_nonneg _))
     rw[show range (⌈(Y/a).log/h⌉₊ + 1)=Icc 0 ⌈(Y/a).log/h⌉₊ by
      ext;simp only[mem_range,mem_Icc,Nat.zero_le,true_and,Nat.lt_succ_iff]]
     simpa only[Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one] using T1 0 _
      (Nat.zero_le _) k ((Nat.cast_le (α:=ℝ)).1 (((le_div_iff₀ f).2
       (by simpa only[log_exp] using log_le_log (exp_pos _) b)).trans (Nat.le_ceil _)))
   · have b:3/4*u≤Y.log:=by
      rw[log_div Np.ne' mp.ne'];linarith only[q1.1.2,log_le_log mp (Nat.cast_le.2 mK)]
     exact jZ Wg.le C F l v (by linarith only[T]) (by
      rw[log_exp,Nat.cast_succ,add_mul,Md,one_mul];grw [dh]
      nlinarith only[h3,H,v,u2,b]) b Wi R2 Qp
      (fun _ q=>(mem_filter.1 q).2) ((filter_subset _ _).trans (filter_subset _ _))
      fun _ q=>not_le.1 (mem_filter.1 q).2
private lemma k6 {h v : ℝ} {M J L : ℕ} {A B : Finset ℕ} (o : 0 < h) (u : 0 < v) (a : 0 < M)
 (b : 0 < L) (c : ∀ p ∈ A, p.Prime) (d : ∀ p ∈ B, p.Prime) : let I:=Icc (M*L+1) (J*L-1)
  (∀i∈I,jh h A (i+1)+jh h B (i+1)≤v)→∃f:ℕ→ℝ,
   let w:=jR M L f;(∀i∈range (J-M),0≤w i∧w i≤1)∧(∀j,0≤f j∧f j≤1) ∧
   (∀i∈I,jh h A (i+1)≤v*f i)∧(∀i∈I,jh h B (i+1)≤v*(1-f i)) ∧
   ∀i<J-M,1-w i=jR M L (1-f ·) i:=by
 intro I q;let f i:=if i∈I then v⁻¹*jh h A (i+1) else 0
 have k j:0≤f j∧f j≤1:=by
  have l {S} (p:∀x∈S,x.Prime):0≤jh h S (j+1):=mul_nonneg (by positivity)
   (sum_nonneg fun x m=>sum_nonneg fun _ _=>div_nonneg (log_nonneg (mod_cast (p x m).pos))
    (by positivity))
  dsimp only[f];split_ifs with m;exacts [⟨by have := l c;positivity,
   (inv_mul_le_one₀ u).2 (by linarith[q j m,l d])⟩,⟨le_rfl,one_pos.le⟩]
 exact⟨f,jO a b (fun j _=>k j) fun _ _=>rfl,k,fun i m=>by simp[f,m,u.ne'],
  fun i m=>by simp[f,m,mul_sub,u.ne'];linarith[q i m],fun _ _=>by
   simp only[jR,sub_div,sum_sub_distrib];rw[div_self (sum_pos (fun _ m=>one_div_pos.2
    (Nat.cast_pos.2 (by have := (mem_Icc.1 m).1;omega)))
    (nonempty_Icc.2 (by rw[Nat.succ_mul];omega))).ne']⟩
private lemma k7 {m_c C_m e Y u W : ℝ} {B A J : ℕ} {E F : Finset ℕ} (o : 0 < m_c)
 (p : 0 < e) (eh : e < 1 / 10000) (y1 : 11 ≤ Y) (u0 : 0 < u) (b0 : 0 < B) (g : B < J)
 (W1 : Y ≤ W) (W2 : W ≤ u.exp) (t0 : W.log = B / J * u * (1 + 1 / (B * A : ℕ)))
 (em : 1 / ((B * A : ℕ) : ℝ) ≤ e / 3) (ec : C_m / W.log ^ 4 ≤ e / 3)
 (hm : ∀ x, 2 ≤ x → ∃ t, |t| ≤ C_m / x.log ^ 4 ∧ mertensProd x = m_c / x.log * (1 + t))
 (dj : Disjoint E F) (hu : E ∪ F = primesIoc Y u.exp) :
 0< mertensProd Y∧eulerFactor (E.filter fun p:ℕ=>p≤W) *
 eulerFactor (F.filter fun p:ℕ=>p≤W)/(mertensProd Y*u)≤(1+e)*m_c⁻¹*(B/J):=by
 have f1 {q:ℕ} (s:q.Prime):0<1-1/(q:ℝ):=by
  simpa using inv_lt_one_of_one_lt₀ (mod_cast s.one_lt:(1:ℝ)<q)
 have Y0:0≤Y:=by linarith
 have mp:0< mertensProd Y:=prod_pos fun _ m=>f1 ((g5 Y0).1 m).1
 refine⟨mp,(div_le_iff₀ (by positivity)).2 ?_⟩
 set U:=E.filter fun q:ℕ=>(q:ℝ)≤W;set V:=F.filter fun q:ℕ=>(q:ℝ)≤W
 have T:0≤W:=by linarith
 have i:mertensProd W*(eulerFactor U*eulerFactor V)=mertensProd Y:=by
  simp_rw[eulerFactor,mertensProd]
  rw[←prod_union (dj.mono (filter_subset _ _) (filter_subset _ _)),←filter_union,hu,
   show (primesIoc Y u.exp).filter (fun q:ℕ=>(q:ℝ)≤W)=primesLe W \ primesLe Y by
    ext q;rw[mem_filter,Finset.mem_sdiff,g6 (exp_nonneg u),g5 T,g5 Y0]
    exact⟨fun ⟨⟨p,a,_⟩,b⟩=>⟨⟨p,b⟩,fun ⟨_,c⟩=>c.not_gt a⟩,
     fun ⟨⟨p,b⟩,c⟩=>⟨⟨p,not_le.1 fun s=>c ⟨p,s⟩,b.trans W2⟩,b⟩⟩,
   ←prod_sdiff (s₁:=primesLe Y) (fun _=>by
    simp +contextual [g5 Y0,g5 T,fun a:_≤Y=>a.trans W1]),
   mul_right_comm,←prod_mul_distrib,prod_eq_one fun _ s =>
    mul_inv_cancel₀ (f1 ((g5 T).1 (sdiff_subset s)).1).ne',one_mul]
 have ⟨t,x,y⟩:=hm W (by linarith);have s:=(abs_le.1 (x.trans ec)).1
 have := log_pos (by linarith : 1<W);have : 0<1+t:=by linarith
 have : (0:ℝ)<B:=mod_cast b0;have : (0:ℝ)<J:=mod_cast Nat.zero_lt_of_lt g
 refine le_of_mul_le_mul_left ?_ (show 0< mertensProd W by rw[y];positivity)
 rw[i,y,t0,
  show _*(_*_)=mertensProd Y*((1+e)*(1+t)/(1+1/(B*A:ℕ))) by field_simp]
 exact le_mul_of_one_le_right mp.le
  ((one_le_div (by positivity)).2 (by nlinarith only[s,em,p,eh]))
private lemma k8 {B J : ℕ} {C d X Z : ℝ} {w : ℕ → ℝ} (j : 1 ≤ B) (g : B < J) (P : 0 ≤ C)
 (S : C ≤ 65) (L : d < 1 / 10000) (rhi : (B : ℝ) / J ≤ 1 / 2) (Z0 : 0 ≤ Z)
 (I : ∀ i ∈ range (J - B), 0 ≤ w i ∧ w i ≤ 1) (a2 : ∀ K, 0 ≤ K → (∀ v, 1 - 2 * d.sqrt ≤ v → v ≤ 1 →
 stepVolterra ((B : ℝ) / J) (stepFun (J - B) (fun i => (B + i : ℕ) / J) w) v ≤ K) → X ≤ K)
 (b2 : ∀ K, 0 ≤ K → (∀ v, 1 - 2 * d.sqrt ≤ v → v ≤ 1 →
 stepVolterra ((B : ℝ) / J) (stepFun (J - B) (fun i => (B + i : ℕ) / J) (1 - w ·)) v ≤ K) →
 Z ≤ K) : C*(B/J)*X*Z≤130:=by
 set r:ℝ:=B/J;let z i:ℝ:=(B+i:ℕ)/J
 have R:0< r:=div_pos (mod_cast j) (mod_cast Nat.zero_lt_of_lt g)
 have sd:d.sqrt<1/100:=by rw[sqrt_lt' (by norm_num)];linarith
 let c:=1-2*d.sqrt;have e:=(jB j g).2.2;have : 0< c:=by linarith
 have vB i m:0≤(1-w ·) i∧(1-w ·) i≤1 :=
  ⟨by linarith[(I i m).2],by linarith[(I i m).1]⟩
 have k {f} q:IntegrableOn (fun t=>stepFun (J-B) z f t/t) (Set.Ioc r 1) :=
  gB (a:=r) (b:=1) (c:=1/r) ((jx _ z f).div measurable_id') fun t m=>by
   have s:=jw (val:=f) e q t;refine(norm_of_nonneg
    (div_nonneg s.1 (by linarith[m.1]))).trans_le ?_;gcongr;exacts [s.2,m.1.le]
 have l {f} q v (o:c≤v) m:_≤ c⁻¹*_ :=
  (jJ j g rhi (val:=f) q v (by linarith) m).trans (by gcongr)
 rw[mul_assoc];refine(kL (mul_le_mul
  (a2 (c⁻¹*exp _) (by positivity) (l I)) (b2 (c⁻¹*exp _) (by positivity) (l vB))
  Z0 (by positivity)) (by positivity)).trans ?_
 rw[mul_mul_mul_comm c⁻¹,←sq,inv_pow,←exp_add,←integral_add (k I) (k vB),
  setIntegral_congr_fun measurableSet_Ioc fun t m=>show _/t+_/t=t⁻¹ by
   have ⟨i,a,p,q⟩:=jv (H:=J-B) (z:=z) (v:=t) (by
    simpa only[z,r,add_zero,Nat.cast_add,Nat.cast_zero] using m.1) (by
    simpa only[z,Nat.add_sub_of_le g.le,div_self (by norm_cast;omega : (J:ℝ)≠0)] using m.2)
   rw[ju e w a p q,ju e _ a p q,←add_div,add_sub_cancel,one_div],
  ←intervalIntegral.integral_of_le (by linarith : r≤1),
  integral_inv_of_pos R one_pos,exp_log (by positivity),
  show C*r*_=C/c^2 by field_simp,div_le_iff₀ (by positivity)]
 nlinarith only[S,sd,d.sqrt_nonneg,P]
private lemma kq {C_pnt m_c C_m : ℝ} (hCp : 1 ≤ C_pnt)
 (hpnt : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C_pnt * x / (log x) ^ 4)
 (hm_lo : 1 / 65 ≤ m_c) (hCm : 1 ≤ C_m) (hmert : ∀ x : ℝ, 2 ≤ x → ∃ η : ℝ, |η| ≤ C_m / (log x) ^ 4 ∧
 mertensProd x = m_c / log x * (1 + η)) {ε₁ δ₀ Y : ℝ} (hε₁ : 0 < ε₁) (hε₁_hi : ε₁ < 1 / 10000)
 (hδ₀ : 0 < δ₀) (hδ₀_hi : δ₀ < min (1 / 10000) (ε₁ ^ 2))
 (hR₁ : 30 * exp (4 - δ₀ ^ (-(1 / 2 : ℝ))) / δ₀ ≤ ε₁) (hR₂ : 6 * exp (6 - 1 / (2 * δ₀)) ≤ ε₁)
 (hY : 11 ≤ Y) {K : ℕ} (_ : 1 ≤ K) : ∃N_up:ℕ,max K 16≤N_up∧∀N:ℕ,N_up≤N →
 let L₀:ℕ:=Nat.floor ((log (N:ℝ))^((1:ℝ)/8))
      let J:ℕ:=Nat.floor ((log (N:ℝ))^((23:ℝ)/8))
      let G:ℕ:=J*L₀
      let M₀:ℕ:=Nat.floor (δ₀*(J:ℝ))
      let M:ℕ:=M₀*L₀
      let δ₀N:ℝ:=(M₀:ℝ)/(J:ℝ)
      let δN:ℝ:=log (N:ℝ)/(G:ℝ)
      let W:ℝ:=exp (((M+1:ℕ):ℝ)*δN)
      4≤L₀∧4≤M₀∧M₀<J ∧
      (log (N:ℝ))⁻¹^2≤δN∧δN≤2*(log (N:ℝ))⁻¹^2 ∧
      δ₀/2≤δ₀N∧δ₀N≤δ₀∧max Y 11<W∧(N:ℝ)^(δ₀/2)≤W∧W≤(N:ℝ) ∧
      ∀PA PB:Finset ℕ,Disjoint PA PB→PA∪PB=primesIoc Y (N:ℝ) →
        let PA_lo:Finset ℕ:=PA.filter (fun p=>(p:ℝ)≤W)
        let PB_lo:Finset ℕ:=PB.filter (fun p=>(p:ℝ)≤W)
        ∃val:ℕ→ℝ,(∀i∈range (J-M₀),0≤val i∧val i≤1) ∧
          let z:ℕ→ℝ:=fun i=>((M₀+i:ℕ):ℝ)/(J:ℝ)
          let ϑ : ℝ→ℝ:=stepFun (J-M₀) z val
          let ψB:ℝ→ℝ:=stepFun (J-M₀) z (fun i=>1-val i)
          let Hflat:(ℝ→ℝ)→ℝ→ℝ:=fun ψ v =>
            if 1-2*sqrt δ₀≤v∧v≤1 then stepVolterra δ₀N ψ v else 0
          let JA:ℝ→ℝ:=fun β=>(eulerFactor PA_lo)⁻¹ *
            ∑' a:{n:ℕ // IsInSemigroup PA_lo n},(1/(a.1:ℝ)) *
              ∫t in Set.Ioi (0:ℝ),exp (-t) *
                Hflat ϑ (1-(log (a.1:ℝ)+β+t)/log (N:ℝ))
          let JB:ℝ→ℝ:=fun β=>(eulerFactor PB_lo)⁻¹ *
            ∑' b:{n:ℕ // IsInSemigroup PB_lo n},(1/(b.1:ℝ)) *
              ∫t in Set.Ioi (0:ℝ),exp (-t) *
                Hflat ψB (1-(log (b.1:ℝ)+β+t)/log (N:ℝ))
          (∀ β β':ℝ,0≤JA β∧JA β≤1/δ₀N∧0≤JB β'∧JB β'≤1/δ₀N ∧
            m_c⁻¹*δ₀N*JA β*JB β'≤130) ∧
          (∀m∈Icc 1 K,∀l∈Icc 1 K,
            semigroupCount PA ((N:ℝ)/(m:ℝ)) *
              semigroupCount PB ((N:ℝ)/(l:ℝ))*log (N:ℝ) /
              (mertensProd Y*((N:ℝ)/(m:ℝ))*((N:ℝ)/(l:ℝ))) ≤
            m_c⁻¹*δ₀N*JA (log (m:ℝ))*JB (log (l:ℝ))+2500*ε₁):=by
 refine(eventually_atTop.1 (Eventually.and ?_ (eventually_ge_atTop (K ⊔ 16)))).imp
  fun n q=>⟨(q n le_rfl).2,fun N m=>(q N m).1⟩
 set e:=ε₁;set d:=δ₀;have L:=(lt_min_iff.1 hδ₀_hi).1
 set C:=m_c⁻¹;have P:0≤C:=inv_nonneg.2 (by linarith)
 have S:C≤65:=(inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
 let c:=100*C_pnt/d^4;filter_upwards [jW Y hδ₀ L,
  k5 (c:=c) K hε₁ hε₁_hi hδ₀ L hR₁ hR₂ (by positivity),
  jU 2 2 (1/4),jU (4/d) 3 (e/3),jU (C_m/(d/2)^4) 4 (e/3),
  jV 6 (d/4) (C_pnt/(16*d^4))] with
  N ⟨N9,L4,M4,g,h0,h1,dl,dh,Wg,Wp,WN,_,Ml,_⟩ h3 qh qM qC Nd
 intro A J G B M r h W;set u:=(N:ℝ).log;have R:0< r:=by linarith
 have O:(0:ℝ)<N:=by norm_cast;omega
 have u0:0<u:=log_pos (by norm_cast;omega)
 have l0:d/2*u≤(M+1:ℕ)*h:=by
  rwa[Real.rpow_def_of_pos O,exp_le_exp,mul_comm] at Wp
 refine⟨L4,M4,g,h0,h1,dl,dh,Wg,Wp,WN,fun E F dj hu => ?_⟩;intro U V
 have j:=Nat.one_le_of_lt M4;have L1:=Nat.one_le_of_lt L4
 have pr p (m:p∈E∪F):p.Prime∧(11:ℝ)≤p :=
  let ⟨q,_,_⟩:=(g6 O.le).1 (hu▸m);⟨q,by linarith⟩
 have pA p m:=pr p (Finset.mem_union_left _ m);have pB p m:=pr p (Finset.mem_union_right _ m)
 have f {S:Finset ℕ} {P} [DecidablePred P] (k:∀p∈S,p.Prime∧(11:ℝ)≤p) p
  (m:p∈S.filter P):=(k p (mem_filter.1 m).1).1
 have ⟨x,I,Ab,aA,aB,wB⟩:=k6 (M:=B) (J:=J) (L:=A) (lt_of_lt_of_le (by positivity) h0)
  (v:=1+c/u^2) (by positivity) j L1 (f (P:=fun p:ℕ=>W<p) pA)
  (f (P:=fun p:ℕ=>W<p) pB) (by
   rw[div_div];exact jL hCp hpnt hδ₀ (by linarith) N9
    ((Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by norm_num) L4) M).trans_le
     (by rw[←Nat.succ_mul];exact Nat.mul_le_mul_right A g))
    (h1.trans (by simpa[inv_pow,div_eq_mul_inv] using qh)) h0 h1 Wg l0 (by simpa using Nd) dj hu)
 refine⟨_,I, ?_⟩;intro z g1 g2 H D Q
 have c1 {x:ℝ} (q:0≤x∧x≤1):0≤1-x∧1-x≤1:=⟨by linarith,by linarith⟩
 have vB i m:=c1 (I i m)
 have ⟨a1,a2,a3⟩:=jM (Q:=U) j g I (f pA) d u
 have ⟨b1,b2,b3⟩:=jM (Q:=V) j g vB (f pB) d u
 have jb b b':C*r*D b*Q b'≤130:=k8 j g P S L (by linarith) (b3 b').1 I
  (fun K hK h=>a2 K hK h b) fun K hK h=>b2 K hK h b'
 refine⟨fun b b'=>⟨(a3 b).1,(a3 b).2,(b3 b').1,(b3 b').2,jb b b'⟩,fun m hm l hl => ?_⟩
 have ⟨mp,Ep⟩:=k7 (A:=A) (by linarith) hε₁ hε₁_hi hY u0 j g ((le_max_left _ _).trans Wg.le)
  ((exp_log O).symm▸WN) (by
   have : (0:ℝ)<A:=mod_cast L1;have : (0:ℝ)<B:=mod_cast j
   have : (0:ℝ)<J:=mod_cast Nat.zero_lt_of_lt g
   rw[log_exp];push_cast[M,G,r,h];field_simp;ring)
  (by rw[Real.rpow_ofNat] at qM;grw [←Ml,←qM];exact le_of_eq (by field_simp))
  (by rw[log_exp];grw [←l0];simpa[mul_pow,div_mul_eq_div_div] using qC)
  hmert dj ((exp_log O).symm▸hu)
 let X:=D (m:ℝ).log;let Z:=Q (l:ℝ).log;let o:=1+5*e
 have X0:0≤X:=(a3 _).1;have Z0:0≤Z:=(b3 _).1
 have oX:0≤o*X+5*e:=add_nonneg (mul_nonneg (by linarith only[hε₁]) X0)
  (by linarith only[hε₁])
 have oZ:0≤o*Z+5*e:=add_nonneg (mul_nonneg (by linarith only[hε₁]) Z0)
  (by linarith only[hε₁])
 have hA:=h3 E x _ X m pA Ab (fun _ _=>rfl) hm aA
  fun S hS=>by simp_rw[Set.indicator,Set.mem_Icc];exact a1 _ S hS
 have hB:=h3 F _ _ Z l pB (fun i=>c1 (Ab i)) wB hl aB
  fun S hS=>by simp_rw[Set.indicator,Set.mem_Icc];exact b1 _ S hS
 have eq1:eulerFactor U/u*(o*X+5*e)*(eulerFactor V/u*(o*Z+5*e)) *
   (u/mertensProd Y)=eulerFactor U*eulerFactor V/(mertensProd Y*u) *
   ((o*X+5*e)*(o*Z+5*e)):=by
  have h0:=u0.ne';have h1:=mp.ne';field_simp
 rw[show _/_=semigroupCount E (N/m)/(N/m)*(semigroupCount F (N/l)/(N/l)) *
  (u/mertensProd Y) by simp only[div_eq_mul_inv,mul_inv_rev];ring]
 refine((kR (mul_le_mul hA hB
  (div_nonneg (Nat.cast_nonneg _) (div_nonneg O.le (Nat.cast_nonneg _)))
  (mul_nonneg (div_nonneg (gJ (Q:=U) (f pA)).le u0.le) oX))
  (div_nonneg u0.le mp.le)).trans_eq eq1).trans ((kR Ep
  (mul_nonneg oX oZ)).trans ?_)
 let q:=1+e;have b:q*o≤1+7*e:=by nlinarith only[hε₁,hε₁_hi]
 have x1:r*X≤1:=(le_div_iff₀' R).1 (a3 _).2;have z1:r*Z≤1:=(le_div_iff₀' R).1 (b3 _).2
 have xz:C*r*(X+Z)≤130:=by
  rw[mul_assoc,mul_add];nlinarith only[S,P,x1,z1,mul_nonneg R.le X0,mul_nonneg R.le Z0]
 have cr:C*r≤1:=by nlinarith only[S,R,dh,L,P]
 rw[show q*C*r*_=q*o^2*(C*r*X*Z)+5*e*(q*o)*(C*r*(X+Z)) +
  25*e^2*q*(C*r) by ring]
 refine(add_le_add (add_le_add
  (kR (by nlinarith only[b,hε₁,hε₁_hi]:_≤1+13*e) (by positivity))
  (mul_le_mul (kL b (by positivity)) xz (by positivity) (by positivity)))
  (mul_le_mul (kL (by linarith only[hε₁_hi]:q≤2) (by positivity)) cr
   (by positivity)
   (by positivity))).trans ?_
 nlinarith only[jb (m:ℝ).log (l:ℝ).log,hε₁,hε₁_hi]
end
section
open Filter
private noncomputable def av (f : ℝ → ℝ) (ω : ℝ) : ℂ:=
 ∫x:ℝ,(f x:ℂ)*Complex.exp (Complex.I*(ω:ℂ)*(x:ℂ))
open Classical in
private noncomputable def a8 (a x : ℝ) : ℝ:=
 if a<x∧x≤Real.exp 1*a then 1/x else 0
private lemma aR : (2:ℝ)<Real.exp 1:=by
 linarith[Real.add_one_lt_exp (one_ne_zero:(1:ℝ)≠0)]
private lemma bR : Real.exp 1<3:=by
 have:=Real.exp_bound (x:=1) (by norm_num) (n:=4) (by omega)
 norm_num[Finset.sum_range_succ,Nat.factorial,abs_le] at this;linarith
private lemma bP {α : Type} (f : α → ℝ) (hf : Summable fun a => |f a|) :
 |∑' a,f a| ≤ ∑' a, |f a|:=by simpa using norm_tsum_le_tsum_norm (f:=f) (by simpa using hf)
private lemma aa {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) :
 0<eulerFactor Q:=Finset.prod_pos fun _ m=>by
 simpa using inv_lt_one_of_one_lt₀ (mod_cast (hQ _ m).one_lt:(1:ℝ)<_)
section
open Finset MeasureTheory Real FourierTransform
open Complex (I ofReal_mul ofReal_add ofReal_sum ofReal_re ofReal_inj ofReal_zero ofReal_exp conj_I
  conj_ofReal exp_conj continuous_ofReal)
open Set (Icc Iic Ioc Ioi Icc_subset_Iic_self Ioc_subset_Icc_self uIcc_of_le indicator
  indicator_of_mem indicator_of_notMem indicator_nonneg indicator_mul_left)
private lemma v6 (x : ℝ) : x+1≤exp x:=add_one_le_exp x
private lemma v4 {a : ℝ} : MeasurableSet (Ioi a):=measurableSet_Ioi
private lemma v7 {x y : ℝ} (h : x ≤ y) : exp x≤exp y:=exp_le_exp.mpr h
private lemma u9 (x : ℝ) : 0 ≤ |x|:=abs_nonneg x
private lemma u7 : exp 1<3:=bR
private lemma v9 {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : c*a≤ c*b:=kL h p
private lemma v8 {a b c : ℝ} (h : a ≤ b) (p : 0 ≤ c) : a*c≤b*c:=kR h p
private noncomputable def z9 :ℝ→ℝ:=indicator (Ioi 0) fun x=>exp (-x)
private lemma x1 (w x : ℝ) :‖(Complex.exp (I*((w:ℝ):ℂ)*((x:ℝ):ℂ)))‖=1:=by simp[mul_assoc,
 ←ofReal_mul]
private lemma z4 (w x y : ℝ) :(Complex.exp (I*((w:ℝ):ℂ)*(((x+y):ℝ):ℂ)))=(Complex.exp
 (I*((w:ℝ):ℂ)*((x:ℝ):ℂ)))*(Complex.exp (I*((w:ℝ):ℂ)*((y:ℝ):ℂ))):=by
 rw[ofReal_add,mul_add,Complex.exp_add]
private lemma z0 (w x : ℝ) :star ((Complex.exp (I*((w:ℝ):ℂ)*((x:ℝ):ℂ))))=(Complex.exp
 (I*(((-w):ℝ):ℂ)*((x:ℝ):ℂ))):=by simp[←exp_conj]
private lemma v2 {A B : Finset ℕ} (h : A ⊆ B) :(∑p_∈A,(p_:ℝ)⁻¹)≤(∑p_∈B,(p_:ℝ)⁻¹):=
 sum_le_sum_of_subset_of_nonneg h fun _ _ _=>by positivity
private lemma v1 {t : ℝ} (h : 0 ≤ t) (u : t ≤ 1 / 2) :exp t≤1+2*t:=by
 have p:=exp_pos t;nlinarith[inv_mul_cancel₀ p.ne',v8 (exp_neg t▸v6 (-t)) p.le]
private lemma x5 (w x : ℝ) :‖(Complex.exp (I*((w:ℝ):ℂ)*((x:ℝ):ℂ)))-1‖≤ |w| * |x|:=by
 have h:=Complex.norm_exp_I_mul_ofReal_sub_one (w*x)
 rw[norm_eq_abs,abs_mul,abs_of_pos zero_lt_two] at h
 simpa[mul_assoc,←ofReal_mul,abs_div,abs_mul,mul_div_cancel₀] using
  h.trans_le (v9 abs_sin_le_abs zero_le_two)
private lemma y6 {f : ℝ → ℝ} (h : Integrable f) (w : ℝ) :
 Integrable fun x=>(f x:ℂ)*(Complex.exp (I*((w:ℝ):ℂ)*((x:ℝ):ℂ))):=h.norm.mono' (h.ofReal.1.mul
 (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun _=>by simp[x1])
private lemma z7 {f : ℝ → ℝ} (h : ∀ᵐ x, ContinuousAt f x) (d : ℝ) :
 ∀ᵐ x,ContinuousAt (f <| · - d) x:=
 ((measurePreserving_sub_right volume d).quasiMeasurePreserving.ae h).mono fun _ u =>
  ContinuousAt.comp u (by fun_prop)
private lemma y2 (f : ℝ → ℝ) (d w : ℝ) : av (f <| · - d) w=(Complex.exp
 (I*((w:ℝ):ℂ)*((d:ℝ):ℂ)))*av f w:=by
 rw[av,av,←integral_const_mul,←integral_add_right_eq_self _ d]
 simp_rw[add_sub_cancel_right,z4,mul_comm _ ((Complex.exp (I*((w:ℝ):ℂ)*((d:ℝ):ℂ)))),mul_left_comm]
private lemma x0 {α : Type} {f g : α → ℝ} (h : Summable g) (b : ∀ a, |f a| ≤ g a) :
 Summable f∧ |∑' a,f a| ≤∑' a,g a:=have a:=h.of_nonneg_of_le (fun _=>u9 _) b
 ⟨a.of_abs,(bP _ a).trans (a.tsum_le_tsum b h)⟩
private lemma z5 {h f : ℝ → ℝ} (i : Integrable h) (p : (Measurable f ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1)) (c
 : ℝ) : Integrable (fun x=>h x*f (c+x))∧ |∫x,h x*f (c+x)| ≤∫x,|h x|:=
 have m:=ae_of_all _ fun x=>show ‖h x*f (c+x)‖≤ |h x| by
  simpa[abs_mul,abs_of_nonneg (p.2 _).1] using mul_le_of_le_one_right (u9 _) (p.2 _).2
 ⟨i.abs.mono' (i.1.mul (p.1.comp (measurable_const_add c)).aestronglyMeasurable) m,
  norm_eq_abs _▸norm_integral_le_of_norm_le i.abs m⟩
private lemma x2 {p : ℕ} {y x : ℝ} (h : 0 ≤ x) :p∈primesIoc y x↔p.Prime∧y<p∧p≤x:=by
 simp only[primesIoc,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h,and_comm,
  and_left_comm]
private lemma y9 {p r : ℕ} (h : p ∈ primesIoc (exp r) (exp (r + 1))) :
 p.Prime∧(r:ℝ)≤log p∧log p≤ r+1:=let ⟨q,l,u⟩:=(x2 (by positivity)).mp h
 ⟨q,(le_log_iff_exp_le (mod_cast q.pos)).mpr l.le,(log_le_iff_le_exp (mod_cast q.pos)).mpr u⟩
private lemma x4 {a b : ℝ} (u : 0 ≤ a) (v : a ≤ b) (f : ℕ → ℝ) :
 ∑p∈primesIoc a b,f p=(∑p∈primesLe b,f p)-∑p∈primesLe a,f p:=by
 have m {p x} (h:0≤x):p∈primesLe x↔p.Prime∧p≤x:=by
  simp[primesLe,Nat.le_floor_iff h,and_comm]
 rw[←sum_sdiff_eq_sub fun _ q=>(m (u.trans v)).mpr (((m u).mp q).imp_right (·.trans v))]
 congr 1;ext;simp only[Finset.mem_sdiff,x2 (u.trans v),m (u.trans v),m u,not_and,not_le]
 exact⟨fun⟨a,b,c⟩=>⟨⟨a,c⟩,fun _=>b⟩,fun⟨⟨a,c⟩,h⟩=>⟨a,h a,c⟩⟩
private lemma y7 {a b : ℕ} (n : a ≠ b) :
 Disjoint (primesIoc (exp a) (exp (a+1))) (primesIoc (exp b) (exp (b+1))):=
 disjoint_left.mpr fun _ u v=>n <| by
  obtain⟨_,l,q⟩:=(x2 (by positivity)).mp u;obtain⟨_,r,s⟩:=(x2 (by positivity)).mp v
  have:=exp_lt_exp.mp (l.trans_le s);have:=exp_lt_exp.mp (r.trans_le q);norm_cast at *;omega
private lemma bE {a : ℝ} (ha : 0 < a) : (∀x:ℝ,0≤a8 a x∧a8 a x≤1/a) ∧ (∀x:ℝ,x<0→ a8 a x=0) ∧
 (∀x:ℝ,Real.exp 1*a<x→ a8 a x=0) ∧ (∀ᵐ x:ℝ,ContinuousAt (a8 a) x) ∧
 MeasureTheory.Integrable (a8 a) ∧ (∫x:ℝ,a8 a x=1) ∧ (∫x in Set.Ioi (0:ℝ),x*a8 a x≤2*a) ∧
 (∀ ω:ℝ, ‖av (a8 a) ω-1‖ ≤ 2*a * |ω|) ∧ (∀ ω:ℝ,ω≠0 → ‖av (a8 a) ω‖ ≤ 2/(a * |ω|)) ∧
 (∀h:ℝ,(1/2:ℝ)*(∫x:ℝ, |a8 a (x-h)-a8 a x|)≤2 * |h| / a):=by
 set g:=a8 a;set b:=exp 1*a;have l:a<b:=lt_mul_of_one_lt_left ha (by simp)
 have p x (m:x∈Icc a b):x≠0:=(ha.trans_le m.1).ne'
 have e:g=indicator (Ioc a b) (·⁻¹):=funext fun _=>by simp[g,b,a8,indicator]
 have c x:0≤g x∧g x≤1/a:=by
  simp only[g,a8,one_div];split_ifs with h
  exacts[⟨by have:=ha.trans h.1;positivity,inv_anti₀ ha h.1.le⟩,⟨le_rfl,by positivity⟩]
 have i:Integrable g:=e▸((continuousOn_inv₀.mono p).integrableOn_Icc.mono_set
  Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
 have o:∫x,g x=1:=by rw[e,integral_indicator measurableSet_Ioc,
  ←intervalIntegral.integral_of_le l.le,integral_inv_of_pos ha (ha.trans l),
  mul_div_cancel_right₀ _ ha.ne',log_exp]
 have f:(fun x=>x*g x)=indicator (Ioc a b) 1:=funext fun _=>by
  simp only[e,indicator];split_ifs with h<;>[exact mul_inv_cancel₀ (ha.trans h.1).ne';simp]
 have j:Integrable fun x=>x*g x :=
  f▸(integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
 have r:∫x,x*g x≤2*a:=by
  simp[f,b,volume_real_Ioc_of_le l.le];nlinarith[u7]
 refine⟨c,fun _ _=>if_neg fun _=>by linarith,fun _ _=>if_neg fun _=>by linarith,
  e▸Eventually.mono (compl_mem_ae_iff.mpr ((Set.toFinite {a,b}).measure_zero _)) fun _ h =>
   (continuousOn_inv₀.mono fun _ m=>p _ (Ioc_subset_Icc_self (interior_subset m))
    ).continuousAt_indicator (frontier_Ioc l▸h),i,o,(setIntegral_le_integral j (ae_of_all _
   fun x=>f▸indicator_nonneg (fun _ _=>zero_le_one) x)).trans r,
  fun w =>?_,fun w hw =>?_,fun t =>?_⟩
 · rw[av,←Complex.ofReal_one,←o,show(↑(∫x,g x):ℂ)=_ from integral_ofReal.symm,
    ←integral_sub (y6 i w) i.ofReal]
   refine(norm_integral_le_of_norm_le (j.const_mul |w|) (ae_of_all _ fun x =>?_)).trans
    (by rw[integral_const_mul];nlinarith[u9 w])
   change ‖(g x:ℂ)*(Complex.exp (I*((w:ℝ):ℂ)*((x:ℝ):ℂ)))-g x‖≤_;rw[←mul_sub_one];rcases le_or_gt x
     0 with h | h
   · simp[g,a8,show ¬a<x by linarith]
   simpa[abs_of_nonneg (c x).1,abs_of_pos h,mul_comm,mul_left_comm,mul_assoc] using
    v9 (x5 w x) (c x).1
 · rw[←uIcc_of_le l.le] at p;have d x m:=hasDerivAt_inv (p x m)
   have k:ContinuousOn (fun x=>(x^2)⁻¹) (Set.uIcc a b) :=
    (continuousOn_pow 2).inv₀ fun _ m=>pow_ne_zero 2 (p _ m)
   rw[div_mul_eq_div_div,le_div_iff₀' (abs_pos.mpr hw),show |w| *‖av g w‖ =
     ‖I*w*av g w‖ by simp,show I*w*av g w=∫x in a..b,
     ((x⁻¹:ℝ):ℂ)*((Complex.exp (I*((w:ℝ):ℂ)*((x:ℝ):ℂ)))*(I*w)) by
      simp only[av,←integral_const_mul,intervalIntegral.integral_of_le l.le,e,
       ←integral_indicator measurableSet_Ioc,indicator]
      exact congr_arg _ (funext fun _=>by split_ifs<;>[ring1;simp]),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun _ m=>(d _ m).ofReal_comp) (fun _ _=>by
     simpa[mul_assoc] using(Complex.ofRealCLM.hasDerivAt.const_mul (I*w)).cexp)
     (continuous_ofReal.comp_continuousOn k.neg).intervalIntegrable
     ((by fun_prop:Continuous _).intervalIntegrable ..)]
   refine((norm_sub_le ..).trans (add_le_add ((norm_sub_le ..).trans_eq (by
    simp[←mul_assoc,x1,abs_of_pos ha,abs_of_pos (ha.trans l)]:_=b⁻¹+a⁻¹))
    ((intervalIntegral.norm_integral_le_integral_norm l.le).trans_eq (by
     simpa[←mul_assoc,x1] using intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=-(·⁻¹))
      (fun x m=>by simpa only[Pi.inv_apply,neg_neg] using(d x m).neg) k.intervalIntegrable :
     _=-b⁻¹+a⁻¹)))).trans_eq (by ring1)
 · wlog ht:0≤t generalizing t
   · rw[←integral_add_right_eq_self _ t];simpa[abs_sub_comm] using this (-t) (by linarith)
   have s:=i.comp_sub_right t;have d:=s.sub i
   have k:Integrable (indicator (Ioc a (a+t)) fun _=>2/a) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
   refine(v9 ((integral_mono d.abs (k.add d) fun x =>?_).trans_eq
    (by simpa[integral_sub s i,integral_sub_right_eq_self,
     volume_real_Ioc_of_le (by linarith:a≤a+t)] using integral_add k d)) (by norm_num)).trans
    (by rw[abs_of_nonneg ht];field_simp;linarith)
   simp only[Pi.add_apply,Pi.sub_apply];by_cases m:x∈Ioc a (a+t)
   · rw[indicator_of_mem m,abs_le]
     exact⟨by linarith[(c x).2,(c (x-t)).1,div_eq_mul_inv 2 a,one_div a],
      by linarith[div_pos zero_lt_two ha]⟩
   rw[indicator_of_notMem m,zero_add];refine(abs_of_nonneg (sub_nonneg.mpr ?_)).le;by_cases
    q:a<x∧x≤b
   · have y:a<x-t∧x-t≤b:=⟨by linarith[not_and.mp m q.1],by linarith⟩
     simpa[g,a8,q,y,b] using inv_anti₀ (ha.trans y.1) (by linarith)
   · simpa[g,a8,q,b] using(c (x-t)).1
private def y8 (K : ℝ) (g : ℝ → ℝ) :Prop:=
 Integrable g∧(∫x,g x=1)∧(∀ᵐ x,ContinuousAt g x)∧(∀x<0,g x=0) ∧
 (∀x,0≤g x∧g x≤K*min 1 (exp (3*K-x))) ∧
 ∀w,‖av g w-1‖≤2*K* |w| ∧ |w| *‖av g w‖≤2*K
private lemma y0 {K : ℝ} (hK : 1 ≤ K) :y8 K z9:=by
 have f w:av z9 w=(1-I*w)⁻¹:=by
  rw[av,inv_eq_one_div,←neg_div_neg_eq,show -(1:ℂ)=-Complex.exp (-(1-I*w)*(0:ℝ))
    by simp,←integral_exp_mul_complex_Ioi (by simp) 0,←integral_indicator v4]
  congr 1;ext;simp only[z9,indicator]
  split_ifs<;>[exact(by rw[ofReal_exp,←Complex.exp_add];congr 1;push_cast;ring1);simp]
 exact⟨(integrableOn_exp_neg_Ioi 0).integrable_indicator v4,
  by simpa[z9,integral_indicator v4] using integral_exp_neg_Ioi 0,
  Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton 0)) fun _ h =>
   (by fun_prop:Continuous fun x=>exp (-x)).continuousOn.continuousAt_indicator
    (frontier_Ioi (a:=(0:ℝ))▸h),fun _ h=>indicator_of_notMem h.not_gt _,fun _=>by
   simp only[z9,indicator,Set.mem_Ioi];split_ifs with h
   exacts[⟨by positivity,(le_min (by simp[h.le]) (by gcongr;linarith)).trans
    (le_mul_of_one_le_left (by positivity) hK)⟩,⟨le_rfl,by positivity⟩],fun w=>by
   have n:1≤‖1-I*w‖:=by simpa using Complex.re_le_norm (1-I*w)
   rw[f];exact⟨(show _≤ |w| by
     rw[inv_eq_one_div,div_sub_one fun e=>by norm_num[e] at n]
     simpa using div_le_self (u9 w) n).trans (by nlinarith[u9 w]),
    norm_inv (1-I*w)▸(mul_inv_le_one_of_le₀
     (by simpa using Complex.abs_im_le_norm (1-I*w)) (by positivity)).trans (by linarith)⟩⟩
open Classical in
private def y3 (K : ℝ) (m k : ℕ) (h : ℝ → ℝ) :Prop:=
 Integrable h∧(∫x,|h x| ≤2)∧(∀ᵐ x,ContinuousAt h x) ∧
 (∀x,|h x| ≤2*K*min 1 (exp (4*K+k-x)))∧(∀x < -K,h x=0)∧∀w,‖av h w‖ ≤
  5*K*min |w| |w|⁻¹*exp (-k*if |w| ≤(m:ℝ)^2 then min 1 (w^2)/10^8 else 0)
private lemma y4 {K : ℝ} (hK : 1 ≤ K) {m : ℕ} (hm : 10 ^ 46 * K ≤ m) {h : ℝ → ℝ}
 (Q : y3 K m m h) :∫x,|h x| ≤10^8*K*(m:ℝ)^(-(4:ℝ)⁻¹):=by
 obtain⟨c,_,U,E,P,T⟩:=Q;have:0<K:=by linarith
 have m0:(10^46:ℝ)≤ m:=by nlinarith
 set q:=(m:ℝ)^(4:ℝ)⁻¹;set b:ℝ:=m/10^8;set M:ℝ:=m^2
 have A:1≤q:=one_le_rpow (by linarith) (by norm_num);have Z:0<q:=by linarith
 have i:q^4=m:=by rw[←rpow_natCast,←rpow_mul (by positivity)];norm_num
 have r:0<b:=by positivity
 have N:0<M:=by positivity
 have H x: |h x| ≤2*K:=(E x).trans (mul_le_of_le_one_right (by positivity) (min_le_left ..))
 let D w:=25*K^2*(b⁻¹*exp (-b*w^2)+2/M^2*(1+(w/M)^2)⁻¹)
 have X w:‖av h w‖^2≤D w:=(pow_le_pow_left₀ (norm_nonneg _) (T w) 2).trans <| by
  rw[mul_pow,mul_pow,mul_pow,show(5:ℝ)^2=25 by norm_num,←exp_nat_mul,mul_assoc]
  refine v9 ?_ (by positivity);rcases le_or_gt |w| 1 with l | l
  · set u:=b*w^2;refine le_add_of_le_of_nonneg ((v8 (pow_le_pow_left₀
     (by positivity) (min_le_left ..) 2) (by positivity)).trans ?_) (by positivity)
    rw[sq_abs,if_pos (l.trans (by nlinarith)),min_eq_right (by nlinarith[sq_abs w,u9 w]),
     show(2:ℕ)*(-(m:ℝ)*(w^2/10^8))=-u+-u by push_cast[u,b];ring1,exp_add,
     neg_mul,←mul_le_mul_iff_right₀ r,mul_inv_cancel_left₀ r.ne',←mul_assoc b,←mul_assoc u]
    exact mul_le_of_le_one_left (exp_pos (-u)).le
     (exp_neg u▸mul_inv_le_one_of_le₀ (by linarith[v6 u]:u≤_) (exp_pos u).le)
  · have O:1≤w^2:=by nlinarith[sq_abs w]
    refine le_add_of_nonneg_of_le (by positivity) ((v8
     (pow_le_pow_left₀ (by positivity) (min_le_right ..) 2) (by positivity)).trans ?_)
    rw[inv_pow,sq_abs,←neg_neg ((2:ℕ)*_:ℝ),exp_neg,←mul_inv,inv_eq_one_div,
     show 2/M^2*(1+(w/M)^2)⁻¹=2/(M^2+w^2) by rw[div_pow];field_simp,
     div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    split_ifs with v
    · set z:=2*b;have a:=pow_div_factorial_le_exp z (by positivity) 5
      rw[show z^5=(m:ℝ)^4*m/(5*10^7)^5 by simp only[z,b];ring1] at a
      rw[min_eq_left O,show -((2:ℕ)*(-(m:ℝ)*(1/10^8)))=z by push_cast[z,b];ring1]
      norm_num[Nat.factorial] at a;rw[show M^2=(m:ℝ)^4 by ring1]
      have:(m:ℝ)^4≤exp z:=by nlinarith[pow_pos (by linarith:(0:ℝ)< m) 4]
      nlinarith[v6 z,show 0≤z by positivity]
    · simp;nlinarith[sq_abs w,not_le.mp v]
 have n (f:ℝ→ℂ) t:fourier f t=∫x,f x*(Complex.exp (I*(((-2*π*t):ℝ):ℂ)*((x:ℝ):ℂ))):=by
  simp[fourier_real_eq_integral_exp_smul,mul_comm,mul_left_comm]
 let F:=fourier fun x=>(h x:ℂ);have d:=c.abs.const_mul (2*K)
 have y t:‖F t‖^2≤D (-2*π*t):=by simpa only[F,n,av] using X _
 have C:=(integrable_exp_neg_mul_sq r).const_mul b⁻¹
 have B:=(integrable_inv_one_add_sq.comp_div N.ne').const_mul (2/M^2)
 have g:=((C.add B).const_mul (25*K^2)).comp_mul_left' (by positivity : -2*π≠0)
 have o:=g.mono' ((VectorFourier.fourierIntegral_continuous continuous_fourierChar
  (innerSL ℝ).continuous₂ c.ofReal).norm.pow 2).aestronglyMeasurable
  (ae_of_all _ fun t=>(norm_of_nonneg (sq_nonneg _)).trans_le (y t))
 have p:Integrable (Function.uncurry fun z x=>(h (x+z):ℂ)*h x):=((integrable_prod_iff
  (f:=fun q:ℝ×ℝ=>(h (q.1+q.2):ℂ)*h q.1) ((c.ofReal.1.comp_quasiMeasurePreserving
   (quasiMeasurePreserving_add ..)).mul (c.ofReal.1.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst))).mpr ⟨ae_of_all _ fun x =>
   (c.comp_add_left x).ofReal.mul_const (h x:ℂ),by
    simpa[integral_mul_const,integral_add_left_eq_self (|h ·|)] using c.abs.const_mul _⟩).swap
 have e:fourier (fun z=>∫x,(h (x+z):ℂ)*h x)=fun t=>((‖F t‖^2:ℝ):ℂ) :=
  funext fun t=>by
   let k (x:ℝ):=Complex.exp (I*((-2*π*t:ℝ):ℂ)*x);rw[n];simp_rw[mul_comm _ ((Complex.exp
     (I*((_:ℝ):ℂ)*((_:ℝ):ℂ)))),←integral_const_mul]
   have Y:Continuous fun q:ℝ×ℝ=>k q.1:=by fun_prop
   rw[integral_integral_swap (p.norm.mono' (by exact Y.aestronglyMeasurable.mul p.1)
    (ae_of_all _ fun _=>by simp only[Function.uncurry,norm_mul,x1,one_mul,le_refl]))]
   simp_rw[show ∀x z,(Complex.exp (I*(((-2*π*t):ℝ):ℂ)*((z:ℝ):ℂ)))*((h (x+z):ℂ)*h x) =
     star (h x*k x)*(h (x+z)*k (x+z)) from fun x z=>by
     rw[star_mul,z0,RCLike.star_def,conj_ofReal,mul_comm _ (k (x+z)),mul_mul_mul_comm,
      mul_comm (h x:ℂ)];congr 1;simp only[k,←Complex.exp_add];congr 1;push_cast;ring1,
    RCLike.star_def,integral_const_mul,integral_add_left_eq_self fun z=>(h z:ℂ)*k z,
    integral_mul_const,integral_conj,F,n]
   rw[mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
 have S:∫x,h x^2≤13*10^12*K^2/q^6:=(show ∫x,h x^2=∫t,‖F t‖^2 by
   have j:=p.integral_prod_left.fourierInv_fourier_eq (e▸o.ofReal)
    (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun w =>
     (c.comp_add_right w).ofReal.1.mul c.ofReal.1) (.of_forall fun _=>ae_of_all _
     fun _=>by simpa using v8 (H _) (u9 _)) d (U.mono fun x u =>
     ((continuous_ofReal.continuousAt.comp ((add_zero x▸u:ContinuousAt h _).comp
      (by fun_prop))).mul continuousAt_const).tendsto))
   simp only[Real.fourierInv_eq',Function.uncurry,inner_zero_right,mul_zero,ofReal_zero,
    zero_mul,Complex.exp_zero,one_smul,add_zero] at j
   rw[e] at j;simp_rw[←ofReal_mul,←sq] at j
   exact ofReal_inj.mp ((integral_ofReal.symm.trans j.symm).trans integral_ofReal)).trans_le
  ((integral_mono o g y).trans <| by
   change ∫x,D (-2*π*x)≤_;rw[Measure.integral_comp_mul_left D (-2*π)];dsimp only[D]
   rw[integral_const_mul,integral_add C B,integral_const_mul,integral_const_mul,
    integral_gaussian,Measure.integral_comp_div fun x=>(1+x^2)⁻¹,integral_univ_inv_one_add_sq]
   simp only[neg_mul,abs_inv,abs_neg,abs_of_pos two_pi_pos,abs_of_pos N,smul_eq_mul]
   have W:b⁻¹*√(π/b)≤2*10^12/q^6:=by
    rw[show 2*10^12/q^6=b⁻¹*(2*10^4/q^2) by simp[b,←i];field_simp]
    gcongr;exact sqrt_le_iff.mpr ⟨by positivity,by
     rw[show(2*10^4/q^2)^2=4/b by simp[b,←i];field_simp;norm_num];gcongr;exact pi_le_four⟩
   have V:2/M^2*(M*π)≤8/q^6:=(show _≤8/M by
     rw[show 2/M^2*(M*π)=2*π/M by field_simp];gcongr;linarith[pi_le_four]).trans
    (by gcongr;simp only[M,←i,←pow_mul];exact pow_le_pow_right₀ A (by omega))
   refine((v9 (v9 (add_le_add W V) (by positivity))
    (by positivity)).trans (v8 (inv_anti₀ zero_lt_four
     (by linarith[two_le_pi])) (by positivity))).trans ?_
   rw[←add_div];field_simp;nlinarith[sq_nonneg K])
 set R:ℝ:=3*m;set t:=10^7*K/q^5
 have G:Integrable fun x=>h x^2:=d.mono' (c.1.pow 2) (ae_of_all _ fun x=>by
  simpa[sq] using v8 (H x) (u9 (h x)))
 rw[←integral_add_compl (s:=Ioi R) v4 c.abs,Set.compl_Ioi,
  setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
   (Icc_subset_Iic_self (a:=-R) (b:=R)) (ae_of_all _ fun x ⟨u,v⟩ =>
    by simp[P x (by linarith[show ¬-R≤x from fun l=>v ⟨l,u⟩])])]
 have L:IntegrableOn (fun _:ℝ=>t) (Icc (-R) R):=integrableOn_const (by simp)
 have J:=G.integrableOn (s:=Icc (-R) R) |>.const_mul (4*t)⁻¹
 refine(add_le_add ((setIntegral_mono_on c.abs.integrableOn ((integrableOn_exp_neg_Ioi
  R).const_mul (2*K*exp (2*m))) v4 fun x v=>(E x).trans (by
   rw[mul_assoc (2*K),←exp_add];gcongr;exact(min_le_right ..).trans (by gcongr;linarith[v.out]))
   ).trans (show _≤2*K*q⁻¹ by
    rw[integral_const_mul,integral_exp_neg_Ioi,mul_assoc,←exp_add,show 2*(m:ℝ)+-R=-m
     by linarith,exp_neg];gcongr
    linarith[v6 (m:ℝ),i▸le_self_pow₀ A (by omega:4≠0)]))
  ((setIntegral_mono_on c.abs.integrableOn (L.add J) measurableSet_Icc fun x _=>by
    have p:0<4*t:=by positivity
    refine le_of_mul_le_mul_left ?_ p;rw[Pi.add_apply,mul_add,mul_inv_cancel_left₀ p.ne']
    nlinarith[sq_nonneg (|h x| -2*t),sq_abs (h x)]).trans (show _≤(R - -R)*t +
     (4*t)⁻¹*(13*10^12*K^2/q^6) by
    have:=integral_add L J;dsimp only[Pi.add_def] at this ⊢
    rw[this,setIntegral_const,smul_eq_mul,
     volume_real_Icc_of_le (by linarith),integral_const_mul];gcongr
    exact(setIntegral_le_integral G (ae_of_all _ fun _=>sq_nonneg _)).trans S))).trans ?_
 rw[rpow_neg (by positivity)];change _≤10^8*K*q⁻¹;simp only[R,t,←i];field_simp;linarith
private lemma v3 {S : Finset ℕ} (a : {n:ℕ // IsInSemigroup S n}) :∏p∈S,p^a.1.factorization p=a.1:=
 (prod_subset a.2.2 fun _ _ h=>by
  simp[Finsupp.notMem_support_iff.mp (Nat.support_factorization a.1▸h)]).symm.trans
  (Nat.support_factorization a.1▸Nat.prod_factorization_pow_eq_self a.2.1.ne')
open Classical in
private noncomputable def x3 {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
 (d : Disjoint A B) :{n:ℕ // IsInSemigroup A n}×{n:ℕ // IsInSemigroup B n} ≃ {n:ℕ //
 IsInSemigroup (A∪B) n}:=
 let g {S} (h:∀p∈S,p.Prime) (n:ℕ):{n:ℕ // IsInSemigroup S n}:=⟨∏p∈S,p^n.factorization p,
  prod_pos fun p m=>pow_pos (h p m).pos _,fun p m=>by_contra fun z=>by
   simp+contextual[←Nat.support_factorization,Nat.factorization_prod fun q u =>
    (pow_pos (h q u).pos _).ne',Finsupp.finsetSum_apply,fun q u=>(h q u).factorization,
    Finsupp.single_apply,z] at m⟩
 have y {S T} h (e:Disjoint S T) (a:{n:ℕ // IsInSemigroup S n}) (b:{n:ℕ // IsInSemigroup T n}):g h
   (a.1*b.1)=a:=Subtype.ext <|
  (prod_congr rfl fun p m=>by rw[Nat.factorization_mul a.2.1.ne' b.2.1.ne',Finsupp.add_apply,
   Finsupp.notMem_support_iff.mp fun u=>disjoint_left.mp e m
    (b.2.2 (Nat.support_factorization _▸u)),add_zero]).trans (v3 a)
 ⟨fun x=>⟨x.1.1*x.2.1,mul_pos x.1.2.1 x.2.2.1,fun _ m=>mem_union.mpr
   ((mem_union.mp (Nat.primeFactors_mul x.1.2.1.ne' x.2.2.1.ne'▸m)).imp (x.1.2.2 ·) (x.2.2.2 ·))⟩,
  fun c=>(g hA c.1,g hB c.1),fun⟨a,b⟩ =>
   Prod.ext (y hA d a b) (show g hB (a.1*b.1)=b from mul_comm a.1 b.1▸y hB d.symm b a),
  fun c=>Subtype.ext <| (prod_union d).symm.trans (v3 c)⟩
private lemma ah {Q : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) :
 Summable (fun a:{n:ℕ // IsInSemigroup Q n}=>(1/(a.1:ℝ))) ∧
 (∑' a:{n:ℕ // IsInSemigroup Q n},(1/(a.1:ℝ)))=eulerFactor Q:=by
 classical
 simp_rw[one_div];induction Q using Finset.induction_on with
 | empty =>
   let o:{n:ℕ // IsInSemigroup ∅ n}:=⟨1,by simp[IsInSemigroup]⟩
   have u (a:{n:ℕ // IsInSemigroup ∅ n}):a≠o→False:=fun h=>h (Subtype.ext (by simpa using(v3
     a).symm))
   exact⟨summable_of_ne_finset_zero (s:={o}) fun a h=>(u a (by simpa using h)).elim,
    (tsum_eq_single o fun a h=>(u a h).elim).trans (by simp[o,eulerFactor])⟩
 | insert p Q hp ih =>
   have q:=hQ p (mem_insert_self ..);have s r (m:r∈Q):=hQ r (mem_insert_of_mem m)
   obtain⟨u,v⟩:=ih s;have l:(p:ℝ)⁻¹<1:=inv_lt_one_of_one_lt₀ (mod_cast q.one_lt)
   let e:=(Equiv.prodCongr ⟨fun n=>⟨p^n,pow_pos q.pos _,fun _ m=>by
     simp[←Nat.support_factorization,q.factorization_pow,Finsupp.single_apply] at m
     simp[m.1.symm]⟩,fun a:{n:ℕ // IsInSemigroup {p} n}=>a.1.factorization p,fun _ =>
     by simp[q.factorization_pow],fun a=>Subtype.ext (by simpa using v3 a)⟩ (.refl _)).trans
    (x3 (by simpa) s (by simpa))
   have g:=(summable_geometric_of_lt_one (by positivity) l).mul_of_nonneg u
    (fun _=>by positivity) fun _=>by positivity
   rw[eulerFactor,prod_insert hp,←union_singleton,union_comm,←e.summable_iff,←e.tsum_eq]
   simp_rw[Function.comp_def,show ∀x,((e x).1:ℝ)⁻¹=(p:ℝ)⁻¹^x.1*(x.2.1:ℝ)⁻¹ from
    fun _=>by change((p^_*_:ℕ):ℝ)⁻¹=_;simp[mul_comm]]
   exact⟨g,g.tsum_prod.trans (by
    simpa[tsum_mul_left,tsum_mul_right,←inv_pow,tsum_geometric_of_lt_one (by positivity) l,
     eulerFactor,one_div] using Or.inl v)⟩
private lemma u8 {Q : Finset ℕ} (h : ∀ p ∈ Q, p.Prime) :
 Summable (fun a:{n:ℕ // IsInSemigroup Q n}=>(1:ℝ)/a.1)∧∑' a:{n:ℕ // IsInSemigroup Q n},
 (1:ℝ)/a.1=eulerFactor Q:=
 ah h
open Classical in
private lemma aH {Q₁ Q₂ : Finset ℕ} (hQ₁ : ∀ p ∈ Q₁, Nat.Prime p) (hQ₂ : ∀ p ∈ Q₂, Nat.Prime p)
 (hdisj : Disjoint Q₁ Q₂) {Φ : ℕ → ℝ} {B : ℝ} (_hB : 0 ≤ B) (hΦ : ∀ n : ℕ, |Φ n| ≤ B) :
 (eulerFactor (Q₁∪Q₂))⁻¹ * (∑' a:{n:ℕ // IsInSemigroup (Q₁∪Q₂) n},(1/(a.1:ℝ))*Φ a.1) =
 (eulerFactor Q₁)⁻¹*∑' a₁:{n:ℕ // IsInSemigroup Q₁ n},(1/(a₁.1:ℝ)) * ((eulerFactor Q₂)⁻¹ *
 ∑' a₂:{n:ℕ // IsInSemigroup Q₂ n},(1/(a₂.1:ℝ))*Φ (a₁.1*a₂.1)):=by
 let e:=x3 hQ₁ hQ₂ hdisj;have d x:(e x).1=x.1.1*x.2.1:=rfl
 rw[show eulerFactor (Q₁∪Q₂)=eulerFactor Q₁*eulerFactor Q₂ from prod_union hdisj,mul_inv,
  ←e.tsum_eq,(x0 (((u8 hQ₁).1.mul_of_nonneg (u8 hQ₂).1
   (fun _=>by positivity) fun _=>by positivity).mul_right B) fun _=>by
   simp only[d,one_div,Nat.cast_mul,mul_inv,abs_mul,abs_inv,Nat.abs_cast,mul_assoc]
   gcongr;exact hΦ _).1.tsum_prod]
 simp_rw[d,one_div,Nat.cast_mul,mul_inv,mul_assoc,←tsum_mul_left,mul_left_comm (eulerFactor Q₂)⁻¹]
private noncomputable def x9 (S : Finset ℕ) (f : ℝ → ℝ) (y : ℝ) :ℝ:=
 (eulerFactor S)⁻¹*∑' a:{n:ℕ // IsInSemigroup S n},(a.1:ℝ)⁻¹*f (y+log a.1)
private lemma x8 {S : Finset ℕ} (h : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {K : ℝ} (b : ∀ x, |f x| ≤ K)
 (y : ℝ) :Summable (fun a:{n:ℕ // IsInSemigroup S n}=>(a.1:ℝ)⁻¹*f (y+log a.1))∧ |x9 S f y| ≤K:=by
 obtain⟨s,q⟩:=u8 h;have e:=aa h
 obtain⟨u,v⟩:=x0 (s.mul_right K) fun a:{n:ℕ // IsInSemigroup S n}=>show |(a.1:ℝ)⁻¹*_| ≤_ by
  simpa only[one_div,abs_mul,abs_inv,Nat.abs_cast] using v9 (b (y+log a.1)) (by positivity)
 exact⟨u,by rw[x9,abs_mul,abs_of_pos (inv_pos.mpr e)];exact(v9 v
  (by positivity)).trans_eq (by rw[tsum_mul_right,q,inv_mul_cancel_left₀ e.ne'])⟩
private lemma z1 {A B : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) (hB : ∀ p ∈ B, p.Prime)
 (d : Disjoint A B) {f : ℝ → ℝ} (b : ∀ x, |f x| ≤ 2) (y : ℝ) : x9 (A∪B) f y=x9 A (x9 B f) y:=by
 simpa only[x9,one_div] using(aH hA hB d zero_le_two
  (Φ:=fun n=>f (y+log n)) fun _=>b _).trans (congr_arg _ (tsum_congr fun a =>
   congr_arg _ (congr_arg _ (tsum_congr fun c=>by
    rw[one_div,Nat.cast_mul,log_mul (mod_cast a.2.1.ne') (mod_cast c.2.1.ne'),add_assoc]))))
private lemma z8 {C : ℝ} (S : 1 ≤ C)
 (F : ∀ x, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x / log x ^ 4) {r : ℕ} (O : 200 * C ≤ r)
 {Q : Finset ℕ} (f : Q ⊆ primesIoc (exp r) (exp (r + 1))) (i : (16 * (r : ℝ))⁻¹ ≤ ∑ p_ ∈ Q,
 (p_ : ℝ)⁻¹) {w : ℝ} (A : |w| ≤ (r : ℝ) ^ 2 / 500) :
 ‖∑p∈Q,(((p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹):ℝ):ℂ)*(Complex.exp (I*((w:ℝ):ℂ)*(((log p):ℝ):ℂ)))‖≤exp (-min 1
 (w^2)/10^8):=by
 have o:(0:ℝ)< r:=by linarith
 have d:0<(∑p_∈Q,(p_:ℝ)⁻¹):=lt_of_lt_of_le (by positivity) i
 have W:∑p∈Q,((p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹))=1:=by rw[←sum_div,div_self d.ne']
 wlog X:0<w generalizing w
 · rcases eq_or_lt_of_le (not_lt.mp X) with rfl | l
   · simp only[ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,mul_one,←ofReal_sum,W];simp
   rw[←RCLike.norm_conj];simp_rw[map_sum,map_mul,conj_ofReal,←RCLike.star_def,z0]
   simpa only[neg_sq] using this (by simpa) (neg_pos.mpr l)
 set z:=∑p∈Q,(((p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹):ℝ):ℂ)*(Complex.exp (I*((w:ℝ):ℂ)*(((log p):ℝ):ℂ)));set
   t:=z.arg;set g:=min 1 w/1000
 set e:=2*g/w;have n:0<e:=by positivity
 have E:((r:ℝ)^2)⁻¹≤e∧e≤1/500:=(show e=(500*max 1 w)⁻¹ by
   rcases le_total 1 w with l | l<;>simp[e,g,l]<;>field_simp<;>norm_num) ▸
  ⟨inv_anti₀ (by positivity) ((mul_max_of_nonneg 1 w (by norm_num)).trans_le
    (max_le (by nlinarith) (by linarith[abs_le.mp A]))),
   one_div (500:ℝ)▸inv_anti₀ (by norm_num) (by linarith[le_max_left 1 w])⟩
 have T {u} (l:(r:ℝ)/2≤u): |chebyshevTheta (exp u)-exp u| ≤e/4*exp u :=
  (F _ (by linarith[aR,v6 u])).trans <| by
   rw[log_exp,mul_div_right_comm];gcongr ?_*_;rw[div_le_iff₀ (pow_pos (by linarith) 4)]
   nlinarith[v9 ((show((r:ℝ)/2)^4=r^2*r^2/16 by ring1) ▸
    pow_le_pow_left₀ (by positivity) l 4) n.le,(inv_le_iff_one_le_mul₀' (by positivity)).mp E.1]
 let H v:=Q.filter fun p:ℕ=>v≤log p∧log p≤v+e
 have B v:(∑p_∈(H v),(p_:ℝ)⁻¹)≤4*e/r:=by
  rcases(H v).eq_empty_or_nonempty with h | ⟨_,q⟩;· simp only[h,sum_empty];positivity
  obtain⟨y,_,N⟩:=mem_filter.mp q;have:=(y9 (f y)).2.1
  rw[le_div_iff₀' o];refine le_of_mul_le_mul_right ?_ (exp_pos v)
  have L:r*exp v*(∑p_∈(H v),(p_:ℝ)⁻¹)≤ chebyshevTheta (exp (v+e))-chebyshevTheta (exp (v-e)) :=
   by rw[mul_sum,chebyshevTheta,chebyshevTheta,←x4 (by positivity) (v7 (by linarith))]
      refine(sum_le_sum fun p m =>?_).trans (sum_le_sum_of_subset_of_nonneg (fun p m =>?_)
       fun _ m _=>log_nonneg (mod_cast ((x2 (by positivity)).mp m).1.one_le)) <;>
       (obtain⟨M,l,u⟩:=mem_filter.mp m;obtain⟨q,R,_⟩:=y9 (f M);have Y:(0:ℝ)<p:=mod_cast q.pos)
      · exact(mul_assoc (r:ℝ) _ _▸mul_le_of_le_one_right o.le
         (mul_inv_le_one_of_le₀ ((le_log_iff_exp_le Y).mp l) Y.le)).trans R
      · exact(x2 (by positivity)).mpr ⟨q,(lt_log_iff_exp_lt Y).mp (by linarith),
         (log_le_iff_le_exp Y).mp u⟩
  have J:=(abs_le.mp (T (by linarith:_≤v+e))).2;have p:=(exp_pos v).le
  have G:=(abs_le.mp (T (by linarith:_≤v-e))).1;simp only[sub_eq_add_neg,exp_add] at L J G
  nlinarith[E.2,v9 (v1 n.le (by linarith)) p,v9 (v6 (-e)) p,
   v9 (exp_le_one_iff.mpr (by linarith : -e≤0)) p]
 let c x:=(w*x-t)/(2*π)+2⁻¹;let P (p:ℕ):= |w*log p-t-2*π * ⌊c (log p)⌋| <g
 have D:∑p∈Q.filter P,((p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹))≤1/2:=by
  let K:=Ico ⌊c r⌋ (⌊c r⌋+↑(⌊w/4⌋₊ + 2))
  rw[←sum_div,div_le_iff₀ d,←sum_fiberwise_of_maps_to (s:=Q.filter P) (t:=K)
   (g:=fun p=>⌊c (log p)⌋) (fun p m=>by
    obtain⟨_,l,u⟩:=y9 (f (mem_filter.mp m).1);refine mem_Ico.mpr
     ⟨Int.floor_mono (by simp only[c];gcongr),by
      exact_mod_cast show(⌊c (log p)⌋:ℝ)<⌊c r⌋+(⌊w/4⌋₊ + 2:ℕ) by
       push_cast;linarith[Int.floor_le (c (log p)),Int.lt_floor_add_one (c r),
        Nat.lt_floor_add_one (w/4),(show c (log p)-c r=w*(log p-r)/(2*π) by
         simp only[c,div_eq_mul_inv];ring1)▸div_le_div₀ X.le (by nlinarith) zero_lt_four
         (by linarith[two_le_pi])]⟩)
   fun p:ℕ=>(p:ℝ)⁻¹]
  refine(sum_le_card_nsmul K _ (4*e/r) fun j _=>(v2 fun p m=>by
   obtain⟨M,rfl⟩:=mem_filter.mp m;obtain⟨q,_,_⟩:=(mem_filter.mp M).imp_right abs_lt.mp
   exact mem_filter.mpr ⟨q,(div_le_iff₀ X).mpr (by linarith),by
    rw[←add_div,le_div_iff₀ X];linarith[div_mul_cancel₀ (2*g) X.ne']⟩).trans
   (B ((t+2*π*j-g)/w))).trans ?_
  rw[Int.card_Ico,add_sub_cancel_left,Int.toNat_natCast,nsmul_eq_mul,←mul_div_assoc,
   div_le_iff₀ o];push_cast;nlinarith[E.2,Nat.floor_le (by positivity:0≤w/4),
   div_mul_cancel₀ (2*g) X.ne',show g≤1/1000 by simp only[g];linarith[min_le_left 1 w],
   (inv_le_iff_one_le_mul₀' (by positivity)).mp i]
 rw[show ‖z‖=∑p∈Q,((p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹))*cos (w*log p-t) by
  simpa only[t,z,sum_mul,mul_assoc,←Complex.exp_add,add_neg_cancel,Complex.exp_zero,
   mul_one,ofReal_re,Complex.re_sum,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re,
   show ∀x a:ℝ,I*(w*x)+-(↑a*I)=↑(w*x-a)*I by intros;push_cast;ring1] using
   congr_arg (fun u=>(u*Complex.exp (-(t*I))).re) z.norm_mul_exp_arg_mul_I,
  ←sum_filter_add_sum_filter_not Q P]
 refine(add_le_add (sum_le_sum fun p (_:p∈Q.filter P)=>mul_le_of_le_one_right
   (by positivity:0≤((p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹))) (cos_le_one _))
  ((sum_le_sum fun p (m:p∈Q.filter (¬P ·))=>v9 (show cos (w*log p-t)≤1-g^2/8 by
    set k:=c (log p);set u:=w*log p-t-2*π * ⌊k⌋
    have b: |u| ≤ π:=by
     rw[show u=2*π*(k-2⁻¹-⌊k⌋) by
      simp[u,k,c,mul_sub,mul_div_cancel₀ _ two_pi_pos.ne'],abs_mul,
      abs_of_pos two_pi_pos]
     nlinarith[pi_pos,abs_le.mpr (⟨by linarith[Int.floor_le k],
      by linarith[Int.lt_floor_add_one k]⟩ : -(2:ℝ)⁻¹≤k-2⁻¹-⌊k⌋∧_)]
    rw[show cos _=cos u by simpa[u,mul_comm] using(cos_sub_int_mul_two_pi _ ⌊k⌋).symm]
    have:g*π ≤ |u| *4:=mul_le_mul (not_lt.mp (mem_filter.mp m).2) pi_le_four pi_pos.le
     (by positivity)
    linarith[cos_le_one_sub_mul_cos_sq b,(div_le_div_iff₀ (by norm_num) (by positivity)).mpr
     (by nlinarith[sq_abs u,show 0≤g*π by positivity]:g^2*π^2≤2*u^2*8),
     div_mul_eq_mul_div (2:ℝ) (π^2) (u^2)]) (by positivity:0≤((p:ℝ)⁻¹/(∑p_∈Q,
       (p_:ℝ)⁻¹)))).trans_eq
   (sum_mul ..).symm)).trans ?_
 have:min 1 (w^2)/10^6≤g^2:=by
  rcases le_total 1 w with h | h<;>simp[g,h] <;> nlinarith[min_le_left 1 (w^2),min_le_right 1 (w^2)]
 nlinarith[D,(sum_filter_add_sum_filter_not Q P (fun p:ℕ=>(p:ℝ)⁻¹/(∑p_∈Q,(p_:ℝ)⁻¹))).trans W,v6
   (-min 1 (w^2)/10^8)]
open Classical in
private lemma z6 {C : ℝ} (hC : 1 ≤ C)
 (hp : ∀ x, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x / log x ^ 4) {K : ℝ} (hK : 1 ≤ K) {m : ℕ}
 (hm : 10 ^ 46 * K ≤ m) {F : ℝ → ℝ} (X : (Measurable F ∧ ∀ x, 0 ≤ F x ∧ F x ≤ 1)) (O : ℕ →
 Finset ℕ) (R : Finset ℕ)
 (Y : ∀ r ∈ R, O r ⊆ primesIoc (exp r) (exp (r + 1)) ∧ (16 * (r : ℝ))⁻¹ ≤ (∑ p_ ∈ O r, (p_ : ℝ)⁻¹) ∧
 (∑ p_ ∈ O r, (p_ : ℝ)⁻¹) ≤ 1 / 2 ∧ 200 * C + 25 * m ≤ r) {h : ℝ → ℝ} (j : y3 K m 0 h) (c : ℝ) :
 |x9 (R.biUnion O) (fun y=>∫x,h x*F (y+x)) c| ≤
 10^8*K*(m:ℝ)^(-(4:ℝ)⁻¹)+2*exp ((m:ℝ)-4⁻¹*∑r∈R,(∑p_∈(O r),(p_:ℝ)⁻¹)):=by
 set B:=10^8*K*(m:ℝ)^(-(4:ℝ)⁻¹);let J (g:ℝ→ℝ) y:=∫x,g x*F (y+x)
 let A r (g:ℝ→ℝ) x:=∑p∈O r,((p:ℝ)⁻¹/(∑p_∈(O r),(p_:ℝ)⁻¹))*g (x-(log p-r));have:0<K:=by linarith
 have pr {U} (u:U⊆R) p (v:p∈U.biUnion O) :=let ⟨_,t,q⟩:=mem_biUnion.mp v;(y9 ((Y _ (u t)).1 q)).1
 have st {k r g} (mr:r∈R):y3 K m k g→y3 K m (k+1) (A r g) :=
  fun⟨L,h1,ha,ht,hn,hf⟩=>by
   set S:=O r;obtain⟨D,W,_,rl⟩:=Y r mr;have o:0<(∑p_∈S,(p_:ℝ)⁻¹):=lt_of_lt_of_le (inv_pos.mpr (by
    linarith)) W
   have ws:∑p∈S,((p:ℝ)⁻¹/(∑p_∈S,(p_:ℝ)⁻¹))=1:=by rw[←sum_div,div_self o.ne']
   have ab x: |A r g x| ≤A r (|g ·|) x:=(abs_sum_le_sum_abs ..).trans_eq
    (sum_congr rfl fun _ _=>by rw[abs_mul,abs_of_nonneg (by positivity)])
   have Z {f} (q:Integrable f):Integrable (A r f) :=
    integrable_finsetSum _ fun _ _=>(q.comp_sub_right _).const_mul _
   refine⟨Z L,(integral_mono (Z L).abs (Z L.abs) ab).trans (by
     simpa[A,S,integral_finsetSum _ fun _ _=>(L.abs.comp_sub_right _).const_mul _,
      integral_const_mul,integral_sub_right_eq_self (|g ·|),←sum_mul,ws] using h1),
    ((ae_ball_iff S.countable_toSet).mpr fun _ _=>z7 ha _).mono fun _ u =>
     tendsto_finsetSum _ fun p v=>continuousAt_const.mul (u p v),fun x=>(ab x).trans
     ((sum_le_sum fun _ v=>v9 ((ht _).trans (show _≤2*K*min 1 (exp (4*K+↑(k+1)-x)) by
       gcongr _*min 1 (exp ?_);push_cast;linarith[(y9 (D v)).2.2]))
      (by positivity)).trans_eq (by rw[←sum_mul,ws,one_mul])),
    fun _ l=>sum_eq_zero fun _ v =>
     mul_eq_zero_of_right _ (hn _ (by linarith[(y9 (D v)).2.1])),fun w =>?_⟩
   rw[show av (A r g) w=(Complex.exp (I*((w:ℝ):ℂ)*(((-r):ℝ):ℂ)))*(∑p∈S,(((p:ℝ)⁻¹/(∑p_∈S,
     (p_:ℝ)⁻¹):ℝ):ℂ)*(Complex.exp (I*((w:ℝ):ℂ)*(((log p):ℝ):ℂ))))*av g w by
    simp only[av,A,S,ofReal_sum,sum_mul,ofReal_mul,mul_assoc]
    rw[integral_finsetSum _ fun _ _=>by
     simpa[mul_assoc] using(y6 (L.comp_sub_right _) w).const_mul _,mul_sum]
    refine sum_congr rfl fun p _ =>?_
    rw[integral_const_mul,show ∫x,_=(Complex.exp (I*((w:ℝ):ℂ)*(((log p-r):ℝ):ℂ)))*av g w by
     simpa only[av,mul_assoc] using y2 g (log p-r) w,sub_eq_add_neg,z4,av]
    simp only[mul_assoc,mul_comm,mul_left_comm],norm_mul,norm_mul,x1,one_mul,mul_comm]
   by_cases l: |w| ≤ m^2
   · exact(mul_le_mul (hf w) (z8 hC hp (by linarith) D W (l.trans (by nlinarith)))
      (by positivity) (by positivity)).trans_eq
      (by simp only[if_pos l,mul_assoc,←exp_add,Nat.cast_add_one];congr 4;ring1)
   · refine(mul_le_of_le_one_right (by positivity) ((norm_sum_le ..).trans_eq ?_)).trans
      (by simpa[l] using hf w)
     simp only[x1,norm_mul,Complex.norm_real,norm_eq_abs,mul_one]
     rwa[sum_congr rfl fun _ _=>abs_of_nonneg (by positivity)]
 suffices ∀U⊆R,∀k≤ m,∀g,y3 K m k g→∀y,|x9 (U.biUnion O) (J g) y| ≤
   B+2*exp ((m:ℝ)-k-4⁻¹*∑r∈U,(∑p_∈(O r),(p_:ℝ)⁻¹)) by
  simpa using this R Subset.rfl 0 (by omega) h j c
 intro U;induction U using Finset.induction_on with
 | empty =>
   intro _ k G _ g y;simpa using((x8 (by simp) (fun z=>(z5 g.1 X z).2) y).2.trans
    g.2.1).trans (by linarith[show 0≤B by positivity,
     one_le_exp_iff.mpr (sub_nonneg.mpr (mod_cast G:(k:ℝ)≤ m))])
 | insert r T hr ih =>
   intro N k G g j y;rcases eq_or_lt_of_le G with rfl | kl
   · exact(x8 (pr N) (fun z=>(z5 j.1 X z).2.trans (y4 hK hm j)) y).2.trans
      (le_add_of_nonneg_right (by positivity))
   set S:=O r;obtain⟨D,W,su,rl⟩:=Y r (N (mem_insert_self ..))
   have o:0<(∑p_∈S,(p_:ℝ)⁻¹):=lt_of_lt_of_le (inv_pos.mpr (by linarith)) W
   have s:=(subset_insert ..).trans N;have d p (v:p∈S):=(y9 (D v)).1
   have f:=aa d;set e:=(eulerFactor S)⁻¹
   have el:1/2≤e:=(by linarith:1/2≤1-(∑p_∈S,(p_:ℝ)⁻¹)).trans (by
    simp only[e,eulerFactor,one_div,←prod_inv_distrib,inv_inv];clear*-
    induction S using Finset.induction_on with | empty=>simp | insert a U u i =>
     rw[prod_insert u,sum_insert u];nlinarith[a.cast_inv_le_one (α:=ℝ),
      show 0≤(a:ℝ)⁻¹ by positivity,show 0≤∑p∈U,(p:ℝ)⁻¹ by positivity])
   have hb z:=(z5 j.1 X z).2.trans j.2.1
   rw[biUnion_insert,z1 d (pr s) (disjoint_left.mpr fun _ a b=>let ⟨w,t,u⟩:=mem_biUnion.mp b
    disjoint_left.mp (y7 fun z:r=w=>hr (z▸t)) (D a) ((Y _ (s t)).1 u)) hb]
   set E:=2*exp ((m:ℝ)-k-4⁻¹*∑t∈T,(∑p_∈(O t),(p_:ℝ)⁻¹));let V:=x9 (T.biUnion O)
   obtain⟨H,Q⟩:=u8 d;simp only[one_div] at H Q
   let P:=S.subtype (IsInSemigroup S);set u:=∑' x:{x // x∉P},(x.1.1:ℝ)⁻¹
   have M p (v:p∈S):IsInSemigroup S p:=⟨(d p v).pos,by simp[(d p v).primeFactors,v]⟩
   have qc:=congr_arg (e * ·) (H.sum_add_tsum_subtype_compl P)
   rw[mul_add,Q,inv_mul_cancel₀ f.ne',sum_subtype_of_mem (fun n:ℕ=>(n:ℝ)⁻¹) M] at qc
   rw[x9,←(x8 d (ih s k G g j) y).1.sum_add_tsum_subtype_compl P,mul_add,
    sum_subtype_of_mem (fun n:ℕ=>(n:ℝ)⁻¹*V (J g) (y+log n)) M,sum_insert hr]
   refine((abs_add_le ..).trans (add_le_add (b:=e*(∑p_∈S,(p_:ℝ)⁻¹)*(B+E/2)) (d:=e*u*(B+E))
    (by rw[show e*∑p∈S,(p:ℝ)⁻¹*V (J g) (y+log p)=e*(∑p_∈S,(p_:ℝ)⁻¹)*V (J (A r g)) (y+r) by
         rw[mul_assoc];congr 1;simp_rw[V,x9,mul_left_comm _ (eulerFactor _)⁻¹,←mul_sum]
         congr 1;simp_rw[←tsum_mul_left];rw[←Summable.tsum_finsetSum fun p:ℕ=>fun _ =>
          (x8 (pr s) hb (y+log p)).1.mul_left (p:ℝ)⁻¹];refine tsum_congr fun b =>?_
         simp_rw[←mul_left_comm (b.1:ℝ)⁻¹];rw[←mul_sum];congr 1;simp_rw[J,A,sum_mul,mul_assoc]
         rw[integral_finsetSum _ fun _ _=>(z5 (j.1.comp_sub_right _) X _).1.const_mul _,
          ←sum_mul,mul_sum];refine sum_congr rfl fun p _ =>?_
         rw[integral_const_mul,←mul_assoc ((∑p_∈S,(p_:ℝ)⁻¹)),mul_div_cancel₀ _ o.ne',
          ←integral_sub_right_eq_self _ (log p-r)];congr 2;ext;congr 2;ring1,
         abs_mul,abs_of_pos (by positivity)]
        refine v9 ((ih s _ kl _ (st (N (mem_insert_self ..)) j) _).trans ?_) (by positivity)
        set z:=4⁻¹*∑t∈T,(∑p_∈(O t),(p_:ℝ)⁻¹)
        rw[Nat.cast_add_one,show(m:ℝ)-(k+1)-z=-1+(m-k-z) by ring1,exp_add,
         exp_neg,←mul_left_comm,div_eq_inv_mul];gcongr;exact aR.le)
    (by rw[abs_mul,abs_of_pos (inv_pos.mpr f),mul_assoc]
        exact v9 ((x0 ((H.subtype _).mul_right (B+E)) fun _=>by
         simpa[abs_mul] using v9 (ih s k G g j _)
          (by positivity)).2.trans_eq (tsum_mul_right ..)) (by positivity)))).trans
    ((by nlinarith[show 0≤B by positivity,show 0≤E by positivity,v8 el o.le,v6 (-(4⁻¹*(∑p_∈S,
      (p_:ℝ)⁻¹))),
          show 0≤u from tsum_nonneg fun _=>by positivity]:_≤B+exp (-(4⁻¹*(∑p_∈S,(p_:ℝ)⁻¹)))*E
    ).trans_eq (by simp only[E,S,←mul_left_comm,←exp_add];congr 3;ring1))
private lemma y5 {K d : ℝ} (t : 1 ≤ K) (s : |d| ≤ K - 1) {g : ℝ → ℝ} (v : y8 K g) (m : ℕ) :
 y3 K m 0 fun x=>g (x-d)-z9 x:=by
 obtain⟨i,k,y,u,e,j⟩:=v;obtain⟨b,C,B,A,o,n⟩:=y0 t
 set h:=fun x=>g (x-d)-z9 x;have:=abs_le.mp s;have a:=i.comp_sub_right d
 have f x: |h x| ≤g (x-d)+z9 x:=by
  simpa[abs_of_nonneg (e _).1,abs_of_nonneg (o _).1] using abs_sub (g (x-d)) (z9 x)
 refine⟨a.sub b,(integral_mono (a.sub b).abs (a.add b) f).trans_eq
   (by simpa[integral_sub_right_eq_self,k,C,one_add_one_eq_two] using integral_add a b),
  (z7 y d).mp (B.mono fun _ p q=>q.sub p),fun x=>(f x).trans (by
   simp only[two_mul,add_mul,Nat.cast_zero,add_zero]
   exact add_le_add ((e _).2.trans (by gcongr _*min 1 (exp ?_);linarith))
    ((o x).2.trans (by gcongr _*min 1 (exp ?_);linarith))),
  fun x c=>by simp[h,u (x-d) (by linarith),A x (by linarith)],fun w =>?_⟩
 have l:av h w=(Complex.exp (I*((w:ℝ):ℂ)*((d:ℝ):ℂ)))*av g w-av z9 w:=by
  simpa[av,h,sub_mul,integral_sub (y6 a w) (y6 b w)] using y2 g d w
 have r:‖av h w‖≤5*K* |w| :=by
  have:=(norm_add₃_le:‖((Complex.exp (I*((w:ℝ):ℂ)*((d:ℝ):ℂ)))-1)*av g w+(av g w-1)+(1-av
    z9 w)‖≤_)
  rw[show _+_+_=av h w by rw[l];ring1,norm_sub_rev 1,norm_mul] at this
  nlinarith[norm_nonneg ((Complex.exp (I*((w:ℝ):ℂ)*((d:ℝ):ℂ)))-1),show ‖av g w‖≤1
    from(norm_integral_le_of_norm_le i
   (ae_of_all _ fun x=>by simp[x1,abs_of_nonneg (e x).1])).trans_eq k,x5 w d,u9 w,
   (j w).1,(n w).1]
 simpa only[Nat.cast_zero,neg_zero,zero_mul,exp_zero,mul_one,le_min_iff,
  mul_min_of_nonneg _ _ (by positivity:0≤5*K)] using⟨r,by
  rcases eq_or_ne w 0 with rfl | z;· simpa using r
  rw[←div_eq_mul_inv,le_div_iff₀' (abs_pos.mpr z),l]
  nlinarith[(norm_sub_le ((Complex.exp (I*((w:ℝ):ℂ)*((d:ℝ):ℂ)))*av g w) (av z9 w)).trans_eq
   (by rw[norm_mul,x1,one_mul]),u9 w,(j w).2,(n w).2]⟩
private lemma x7 {C M C0 Y δ K : ℝ} (D : 1 ≤ C) (U : 1 ≤ M)
 (hp : ∀ x, 2 ≤ x → |chebyshevTheta x - x| ≤ C * x / log x ^ 4)
 (hm : ∀ x, 2 ≤ x → |(∑ p_ ∈ primesLe x, (p_ : ℝ)⁻¹) - log (log x) - C0| ≤ M / log x ^ 4)
 (hY : 11 ≤ Y) (hδ : 0 < δ) (e : 1 ≤ K) :∃Z:ℕ,16≤Z∧∀N≥Z,∀W,
 (N:ℝ)^(δ/2)≤W→W≤N→∀Q⊆primesIoc Y W,2⁻¹*(∑p_∈(primesIoc Y W),(p_:ℝ)⁻¹)≤(∑p_∈Q,(p_:ℝ)⁻¹) →
 ∀g d,|d| ≤K-1→y8 K g→∀F,(Measurable F∧∀x,0≤F x∧F x≤1)→ |x9 Q (fun c=>∫u,g u*F (c+u+d)) 0 -
 x9 Q (fun c=>∫u,z9 u*F (c+u)) 0| ≤ 8000000000*K^((3:ℝ)/2)*log (log (N:ℝ))^(-(4:ℝ)⁻¹):=by
 classical
 obtain⟨Z,hN⟩:=eventually_atTop.mp <| (eventually_ge_atTop 16).and <| (tendsto_log_atTop.comp
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop
   (10^48*(K+C+M+δ⁻¹+ |log (δ/4)| +log Y))
 refine⟨Z,(hN Z le_rfl).1,fun N n0 W w1 w2 Q hQ hd g d hv gk F f =>?_⟩
 obtain⟨_,B⟩:=hN N n0;set L:=log (N:ℝ);set l:=log L;change _≤l at B
 set u:=exp (l/16);set m:=⌊l/64⌋₊;set a:=⌈u⌉₊;set b:=⌊log W⌋₊;have N1:(1:ℝ)<N:=by norm_cast;omega
 have h:1<log Y:=(lt_log_iff_exp_lt (by linarith)).mpr (by linarith[u7])
 have V:=inv_pos.mpr hδ;have X:=u9 (log (δ/4));have Lp:=log_pos N1
 have u1:=v6 (l/16);have cu:=Nat.le_ceil u
 have Wp:1<W:=(one_lt_rpow N1 (by positivity)).trans_le w1
 have au:(a:ℝ)≤2*u:=by linarith[Nat.ceil_lt_add_one (by positivity:0≤u)]
 have:8*u≤δ*L:=by
  rw[←div_le_iff₀' hδ,div_eq_inv_mul,show L=exp (15/16*l+l/16) from
   (exp_log Lp).symm.trans (congr_arg exp (by ring1)),exp_add]
  nlinarith[v6 (15/16*l),exp_pos (l/16)]
 have bl:δ/4*L≤b:=by linarith[Nat.lt_floor_add_one (log W),(mul_comm L (δ/2) ▸
  (log_rpow (by linarith) (δ/2)).symm).trans_le (log_le_log (by positivity) w1)]
 have eW:exp b≤W:=(v7 (Nat.floor_le (log_pos Wp).le)).trans_eq
  (exp_log (by linarith));set A:=Ico a b;set J:=primesIoc (exp a) (exp b)
 let I (r:ℕ):=primesIoc (exp r) (exp (r+1));let O r:=(I r).filter (· ∈ Q)
 have S {x y} (hx:2≤x) (hy:x≤y) :
     |(∑p_∈(primesIoc x y),(p_:ℝ)⁻¹)-(log (log y)-log (log x))| ≤2*(M/log x^4):=by
  have:=log_pos (by linarith:1<x);rw[x4 (by linarith) hy,abs_le];constructor <;>
   linarith[abs_le.mp (hm _ hx),abs_le.mp (hm _ (hx.trans hy)),show M/log y^4≤M/log x^4 by gcongr]
 have cv:J=A.biUnion I:=ext fun p=>by
  simp only[J,A,I,mem_biUnion,mem_Ico,x2 (exp_pos _).le];refine⟨fun⟨q,c,z⟩ =>?_,
   fun⟨_,⟨c,z⟩,q,s,t⟩=>⟨q,(v7 (mod_cast c)).trans_lt s,t.trans (v7 (mod_cast z))⟩⟩
  have o:(0:ℝ)<p:=mod_cast q.pos;set k:=⌈log p⌉₊;have:=Nat.lt_ceil.mpr ((lt_log_iff_exp_lt o).mpr c)
  have:=Nat.ceil_le.mpr ((log_le_iff_le_exp o).mpr z);exact⟨k-1,by omega,q,
   (lt_log_iff_exp_lt o).mp (Nat.lt_ceil.mp (by omega)),(log_le_iff_le_exp o).mp
    (by simpa[Nat.cast_sub (by omega:1≤k)] using Nat.le_ceil (log p))⟩
 have ub {r} (H:r∈A):(r:ℝ)⁻¹/4≤(∑p_∈(I r),(p_:ℝ)⁻¹)∧(∑p_∈(I r),(p_:ℝ)⁻¹)≤1/2:=by
  have r0:16*M≤ r:=by linarith[cu,(mod_cast (mem_Ico.mp H).1:(a:ℝ)≤ r)]
  have G:(0:ℝ)< r:=by linarith
  obtain⟨s,t⟩:=abs_le.mp (S (by linarith[v6 (r:ℝ)]) (v7 (by linarith:(r:ℝ)≤ r+1)))
  rw[log_exp,log_exp,←log_div (by positivity) G.ne',add_div,div_self G.ne',one_div] at s t
  have:M/r^4≤(r:ℝ)⁻¹/16:=(div_le_iff₀ (by positivity)).mpr
   (by rw[show(r:ℝ)⁻¹/16*r^4=r*r^2/16 by field_simp];nlinarith)
  have e0:=v1 (t:=(r:ℝ)⁻¹/2) (by positivity)
   (by linarith[inv_le_one_of_one_le₀ (by linarith:(1:ℝ)≤ r)])
  exact⟨by linarith[show _≤(∑p_∈(I r),(p_:ℝ)⁻¹)-_ from s,inv_pos.mpr G,(le_log_iff_exp_le
   (by positivity)).mpr (by linarith:exp ((r:ℝ)⁻¹/2)≤1+(r:ℝ)⁻¹)],
   by linarith[show (∑p_∈(I r),(p_:ℝ)⁻¹)-_≤_ from t,log_le_sub_one_of_pos (by
     positivity:0<1+(r:ℝ)⁻¹),
    inv_anti₀ zero_lt_four (by linarith:(4:ℝ)≤ r)]⟩
 have e1:exp (a:ℝ)≤exp b:=v7 (by linarith)
 have Y1:Y≤exp a:=exp_log (by linarith:0<Y)▸by gcongr;linarith
 have qs:(∑p_∈Q,(p_:ℝ)⁻¹)-∑r∈A,(∑p_∈(O r),(p_:ℝ)⁻¹)≤(∑p_∈(primesIoc Y W),(p_:ℝ)⁻¹)-(∑p_∈J,
   (p_:ℝ)⁻¹):=by
  rw[←sum_biUnion fun _ _ _ _ n=>(y7 n).mono (filter_subset ..)
   (filter_subset ..),show A.biUnion O=Q∩J by
   ext;simp only[cv,O,mem_biUnion,mem_inter,mem_filter]
   exact⟨fun⟨r,a,b,c⟩=>⟨c,r,a,b⟩,fun⟨c,r,a,b⟩=>⟨r,a,b,c⟩⟩,←sum_sdiff_eq_sub
   inter_subset_left,sdiff_inter_self_left,←sum_sdiff_eq_sub fun _ z=>(x2 (by positivity)).mp
   z|>fun⟨q,c,v⟩=>(x2 (by linarith)).mpr ⟨q,Y1.trans_lt c,v.trans eW⟩]
  exact v2 (sdiff_subset_sdiff hQ Subset.rfl)
 let P (r:ℕ):=(16*(r:ℝ))⁻¹≤(∑p_∈(O r),(p_:ℝ)⁻¹);set R:=A.filter P
 set E:=∑r∈R,(∑p_∈(O r),(p_:ℝ)⁻¹);set sB:=∑r∈A.filter (¬P ·),(∑p_∈(O r),(p_:ℝ)⁻¹)
 have bad:4*sB≤(∑p_∈J,(p_:ℝ)⁻¹):=by
  rw[mul_sum,cv,sum_biUnion fun _ _ _ _=>y7];exact(sum_le_sum fun r z=>show _ ≤
   (∑p_∈(I r),(p_:ℝ)⁻¹) by linarith[mul_inv (16:ℝ) r▸not_le.mp (mem_filter.mp z).2,
    (ub (mem_filter.mp z).1).1,div_eq_inv_mul (r:ℝ)⁻¹ 16,div_eq_inv_mul (r:ℝ)⁻¹ 4]).trans
   (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _=>by positivity)
 have cb {x} (c:1≤log x):M/log x^4≤M:=div_le_self (by linarith) (one_le_pow₀ c)
 have:l/6≤E:=by
  have j0:=(abs_le.mp (S (by linarith) e1)).1;simp only[log_exp] at j0
  linarith only[D,U,e,B,h,V,X,hd,qs,bad,j0,
   (abs_le.mp (S (by linarith) ((Y1.trans e1).trans eW))).2,cb h.le,
   show M/(a:ℝ)^4≤M by simpa using cb (x:=exp a) (by rw[log_exp];linarith),
   show E+sB=∑r∈A,(∑p_∈(O r),(p_:ℝ)⁻¹) from sum_filter_add_sum_filter_not ..,
   neg_abs_le (log (δ/4)),log_pos h,(log_le_iff_le_exp (by positivity)).mpr
    (au.trans (by rw[exp_add];nlinarith only[aR,exp_pos (l/16)]) :
     (a:ℝ)≤exp (l/16+1)),
   (log_mul (by positivity) Lp.ne').symm.trans_le (log_le_log (by positivity) bl),
   log_le_log (log_pos Wp) (log_le_log (by linarith) w2)]
 have T:=y5 e hv gk m;have gs:=gk.1.comp_sub_right d;have ei:=(y0 e).1
 have mu:(m:ℝ)≤l/64:=Nat.floor_le (by linarith)
 have ml:l/81≤ m:=by linarith[Nat.lt_floor_add_one (l/64)]
 have ul:=pow_div_factorial_le_exp (l/16) (by linarith) 2;norm_num[Nat.factorial] at ul
 have j p (q:p∈Q):=((x2 (by linarith)).mp (hQ q)).1
 have us:R.biUnion O⊆Q:=biUnion_subset.mpr fun _ _ _ q=>(mem_filter.mp q).2
 have sp p (q:p∈Q \ R.biUnion O):=j p (sdiff_subset q)
 rw[show _-_=x9 Q (fun c=>∫x,(g (x-d)-z9 x)*F (c+x)) 0 by
   have t c:∫x,g (x-d)*F (c+x)=∫u,g u*F (c+u+d):=by
    simpa[add_assoc] using(integral_add_right_eq_self (fun x=>g (x-d)*F (c+x)) d).symm
   simp_rw[sub_mul,integral_sub (z5 gs f _).1 (z5 ei f _).1,x9,←t,mul_sub]
   rw[←mul_sub];exact congr_arg _ ((x8 j (fun c=>(z5 gs f c).2) 0).1.tsum_sub
    (x8 j (fun c=>(z5 ei f c).2) 0).1).symm,←sdiff_union_of_subset us,
  z1 sp (fun _ q=>j _ (us q)) sdiff_disjoint fun _=>(z5 T.1 f _).2.trans T.2.1]
 refine(x8 sp (fun _=>(z6 D hp e (by linarith) f O R (fun r H =>
  let ⟨i,p⟩:=mem_filter.mp H;⟨filter_subset ..,p,(v2 (filter_subset ..)).trans (ub i).2,
   by nlinarith only[D,U,e,B,h,V,X,mu,ul,cu,
       (mod_cast (mem_Ico.mp i).1:(a:ℝ)≤ r)]⟩) T _).trans ?_) 0).2
 set v:=l^(-(4:ℝ)⁻¹);set w:=(m:ℝ)^(-(4:ℝ)⁻¹);have lp:0<l:=by linarith only[D,U,e,B,h,V,X]
 have mp:(0:ℝ)< m:=by linarith only[lp,ml]
 have vp:0≤v:=by positivity
 have:w≤3*v:=(rpow_le_rpow_of_nonpos (by positivity) ml (by norm_num)).trans_eq
  (by rw[div_eq_inv_mul,mul_rpow (by norm_num) lp.le,show(81⁻¹:ℝ)=3^(-4:ℝ) by norm_num,
       ←rpow_mul zero_le_three];norm_num;rw[one_div])
 have:exp ((m:ℝ)-4⁻¹*E)≤w:=(v7 (by linarith:_≤-(m:ℝ))).trans
  (by rw[exp_neg,show w=((m:ℝ)^(4:ℝ)⁻¹)⁻¹ from rpow_neg mp.le _];gcongr
      exact(rpow_le_self_of_one_le (by linarith) (by norm_num)).trans (by linarith[v6 (m:ℝ)]))
 linarith[show K*w≤K*(3*v) by gcongr,le_mul_of_one_le_left vp e,v8
   (rpow_one K▸rpow_le_rpow_of_exponent_le e (by norm_num:(1:ℝ)≤3/2)) vp]
private lemma bG {C_pnt C_m C_m0 : ℝ} (hCp : 1 ≤ C_pnt) (hCm : 1 ≤ C_m)
 (hpnt : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C_pnt * x / (Real.log x) ^ 4)
 (hmert_sum : ∀ x : ℝ, 2 ≤ x →
 |(∑ p ∈ primesLe x, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - C_m0| ≤ C_m / (Real.log x) ^ 4)
 {Y δ₀ B₀ : ℝ} (hY : 11 ≤ Y) (hδ₀ : 0 < δ₀) (hB₀ : 0 ≤ B₀) :
 ∃N_tv:ℕ,16≤N_tv∧∀N:ℕ,N_tv≤N→∀W:ℝ,(N:ℝ)^(δ₀/2)≤W→W≤(N:ℝ) →
 ∀Q:Finset ℕ,Q⊆primesIoc Y W→(1/2:ℝ)*(∑p∈primesIoc Y W,(1/(p:ℝ))) ≤ ∑p∈Q,(1/(p:ℝ)) →
 ∀ Δ:ℝ, |Δ| ≤ B₀→∀F:ℝ→ℝ,Measurable F→(∀x:ℝ,0≤F x∧F x≤1) →
 |(eulerFactor Q)⁻¹*(∑' b:{n:ℕ // IsInSemigroup Q n},(1/(b.1:ℝ)) *
 ∫u in Set.Ioi (0:ℝ),Real.exp (-u)*F (Real.log (b.1:ℝ)+u+Δ)) -
 (eulerFactor Q)⁻¹*(∑' b:{n:ℕ // IsInSemigroup Q n},(1/(b.1:ℝ)) *
 ∫u in Set.Ioi (0:ℝ),Real.exp (-u)*F (Real.log (b.1:ℝ)+u))| ≤ (8000000000:ℝ)*(1+B₀)^((3:ℝ)/2) *
 (Real.log (Real.log (N:ℝ)))^(-(1/4:ℝ)):=by
 simp only[one_div] at hmert_sum ⊢
 obtain⟨M,s,h⟩:=x7 hCp hCm hpnt hmert_sum hY hδ₀ (K:=1+B₀) (by linarith)
 exact⟨M,s,fun _ n _ u v _ q r _ t _ m b=>by
  simpa[x9,z9,←integral_indicator v4,indicator_mul_left] using
   h _ n _ u v _ q r _ _ (by linarith) (y0 (by linarith)) _ ⟨m,b⟩⟩
private lemma bv {C_pnt C_m C_m0 : ℝ} (hCp : 1 ≤ C_pnt) (hCm : 1 ≤ C_m)
 (hpnt : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C_pnt * x / (Real.log x) ^ 4)
 (hmert_sum : ∀ x : ℝ, 2 ≤ x →
 |(∑ p ∈ primesLe x, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log x) - C_m0| ≤ C_m / (Real.log x) ^ 4)
 {Y δ₀ B₀ a_min a_max : ℝ} (hY : 11 ≤ Y) (hδ₀ : 0 < δ₀) (hB₀ : 0 ≤ B₀)
 (hamin : 0 < a_min) (hamax : a_min ≤ a_max) :
 ∃N_tv:ℕ,16≤N_tv∧∀N:ℕ,N_tv≤N→∀W:ℝ,(N:ℝ)^(δ₀/2)≤W→W≤(N:ℝ) →
 ∀Q:Finset ℕ,Q⊆primesIoc Y W→(1/2:ℝ)*(∑p∈primesIoc Y W,(1/(p:ℝ))) ≤ ∑p∈Q,(1/(p:ℝ)) →
 ∀ Δ a:ℝ, |Δ| ≤ B₀→ a_min≤a→ a≤a_max → ∀F:ℝ→ℝ,Measurable F→(∀x:ℝ,0≤F x∧F x≤1) →
 |(eulerFactor Q)⁻¹*(∑' b:{n:ℕ // IsInSemigroup Q n},(1/(b.1:ℝ)) *
 ∫u:ℝ,a8 a u*F (Real.log (b.1:ℝ)+u+Δ)) -
 (eulerFactor Q)⁻¹*(∑' b:{n:ℕ // IsInSemigroup Q n},(1/(b.1:ℝ)) *
 ∫u in Set.Ioi (0:ℝ),Real.exp (-u)*F (Real.log (b.1:ℝ)+u))| ≤
 (8000000000:ℝ)*(1+B₀+a_max+a_min⁻¹)^((3:ℝ)/2) * (Real.log (Real.log (N:ℝ)))^(-(1/4:ℝ)):=by
 simp only[one_div] at hmert_sum ⊢;set K:=1+B₀+a_max+a_min⁻¹
 have:=inv_pos.mpr hamin;have:=hamin.trans_le hamax
 obtain⟨M,s,h⟩:=x7 hCp hCm hpnt hmert_sum hY hδ₀ (K:=K) (by linarith)
 refine⟨M,s,fun _ n _ u v _ q r _ a t a1 a2 _ m b =>?_⟩
 obtain⟨gb,gn,gh,gc,gi,g1,_,f1,f2,_⟩:=bE (hamin.trans_le a1);have:=inv_anti₀ hamin a1
 simpa[x9,z9,←integral_indicator v4,indicator_mul_left] using
  h _ n _ u v _ q r _ _ (by linarith) ⟨gi,g1,gc,gn,fun x=>⟨(gb x).1,by
   rcases le_or_gt x (3*K) with l | l
   · simpa[min_eq_left (one_le_exp_iff.mpr (by linarith:0≤3*K-x))] using
      (one_div a▸(gb x).2).trans (by linarith)
   · rw[gh x (by nlinarith[u7])];positivity⟩,fun w =>
   ⟨(f1 w).trans (by nlinarith[u9 w]),by
    rcases eq_or_ne w 0 with rfl | z;· simp;linarith
    linarith[(le_div_iff₀' (abs_pos.mpr z)).mp (div_mul_eq_div_div 2 a |w| ▸f2 w z),
     div_eq_mul_inv 2 a]⟩⟩ _ ⟨m,b⟩
end
end
section
open BoundedContinuousFunction Filter MeasureTheory Real Set
private noncomputable def a5 (U : Set ℝ) : ℕ→(ℝ→ℝ)→ℝ
 | 0,F=>F 0
 | r+1,F=>∫u in U,1/u*a5 U r fun x=>F (u+x)
private noncomputable def a9 (U : Set ℝ):=∫u in U,1/u
private noncomputable def a3 (U : Set ℝ) (F : ℝ → ℝ):=
 exp (-a9 U)*∑' r:ℕ,(↑r.factorial)⁻¹*a5 U r F
private def a4 (U : Set ℝ):=MeasurableSet U∧∃ τ,0<τ∧U⊆Ioc τ 1
private lemma a6 {a b} (ha : 0 < a) (hb : b ≤ 1) : a4 (Ioc a b):=
 ⟨measurableSet_Ioc,a,ha,Ioc_subset_Ioc_right hb⟩
private lemma aE {U₁ U₂} (h₁ : a4 U₁) (h₂ : a4 U₂) :
 a4 (U₁∪U₂):=let ⟨m,_,p,s⟩:=h₁;let ⟨n,_,q,t⟩:=h₂;⟨m.union n,_,lt_min p q,
 union_subset (s.trans <| Ioc_subset_Ioc_left <| min_le_left ..)
  (t.trans <| Ioc_subset_Ioc_left <| min_le_right ..)⟩
private lemma bI {U} (h : a4 U) {u} (m : u ∈ U) : 0<u∧0≤1/u:=
 let ⟨_,_,p,s⟩:=h;⟨p.trans (s m).1,one_div_nonneg.2 (p.trans (s m).1).le⟩
private lemma b6 {F : ℝ → ℝ} (h : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (x) : |F x| ≤ 1:=
 (abs_of_nonneg (h x).1).symm▸(h x).2
private lemma dd (x : ℝ) : ∑' r:ℕ,x^r/r.factorial=exp x:=by
 rw[exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
private lemma af {U} (hU : a4 U) : IntegrableOn (1 / ·) U∧0≤a9 U:=let ⟨m,a,p,s⟩:=hU
 ⟨((integrableOn_const (C:=a⁻¹) measure_Ioc_lt_top.ne).mono_set s).mono' (by fun_prop)
  ((ae_restrict_mem m).mono fun _ k=>by
   simpa[abs_of_pos (p.trans (s k).1)] using inv_anti₀ p (s k).1.le),
  setIntegral_nonneg m fun _ k=>by have := p.trans (s k).1;positivity⟩
private lemma cz {U g B} (h : a4 U) (m : Measurable g) (b : ∀ u ∈ U, |g u| ≤ B) :
 IntegrableOn (fun u=>1/u*g u) U ∧ |∫u in U,1/u*g u| ≤ a9 U*B:=
 have q u (k:u∈U) : ‖1/u*g u‖ ≤ 1/u*B:=by
  simpa[abs_mul,abs_of_pos (bI h k).1] using
   kL (b u k) (inv_nonneg.2 (bI h k).1.le)
 have v:=(af h).1.mul_const B
 have j:=v.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_mem h.1).mono q)
 ⟨j,abs_integral_le_integral_abs.trans ((setIntegral_mono_on j.norm v h.1 q).trans_eq
  (integral_mul_const ..))⟩
private lemma aS {a b} (ha : 0 < a) (hab : a ≤ b) : a9 (Ioc a b)=log (b/a):=by
 simp[a9,←intervalIntegral.integral_of_le hab,integral_inv_of_pos ha (ha.trans_le hab)]
private def cH:=ℝ
private instance g4 : TopologicalSpace cH:= ⊥
private instance g3 : DiscreteTopology cH:=⟨rfl⟩
private noncomputable def az : Submodule ℝ (cH →ᵇ ℝ):=
 ⟨⟨⟨{f | Measurable fun x:ℝ=>f x}, .add⟩,measurable_const⟩,fun _ _=>(·.const_mul _)⟩
private instance fZ : CompleteSpace az:=IsClosed.completeSpace_coe (hs :=
 IsSeqClosed.isClosed fun g _ m t=>measurable_of_tendsto_metrizable (f:=fun n (x:ℝ)=>g n x)
  m (tendsto_pi_nhds.2 fun x=>((evalCLM (α:=cH) ℝ x).continuous.tendsto _).comp t))
private noncomputable instance kQ : NormedAddCommGroup az:=az.normedAddCommGroup
private noncomputable instance kM : NormedSpace ℝ az:=SubmoduleClass.toNormedSpace az
private lemma kP (u v : az) : u-v+v=u:=Subtype.ext <| BoundedContinuousFunction.ext fun x:ℝ=>
 show u.1 x-v.1 x+v.1 x=u.1 x from sub_add_cancel ..
private noncomputable def aO {F : ℝ → ℝ} {B} (m : Measurable F) (b : ∀ x, |F x| ≤ B) : az:=
 ⟨ofNormedAddCommGroupDiscrete F B b,m⟩
private noncomputable def cq (c : ℝ) : az:=aO measurable_const fun _=>le_refl |c|
private noncomputable def d9 (p : ℝ → Prop) [DecidablePred p] (m : MeasurableSet {x | p x}) :
 az:=aO (B:=1) (F:=fun x=>if p x then 1 else 0)
 (.ite m measurable_const measurable_const) fun _=>by split_ifs <;> norm_num
private lemma bU (f : az) {U} (h : a4 U) (x) : IntegrableOn (fun u =>
 1/u*f.1 (x+u)) U ∧ |∫u in U,1/u*f.1 (x+u)| ≤ a9 U * ‖f‖:=
 cz h (f.2.comp (by fun_prop)) fun _ _=>f.1.norm_coe_le_norm _
private noncomputable def aG {U} (h : a4 U) : az →L[ℝ] az:=
 LinearMap.mkContinuous ⟨⟨fun f=>aO ((measurable_const.div measurable_snd |>.mul
  (f.2.comp measurable_add)).stronglyMeasurable.integral_prod_right'.measurable)
  (bU f h · |>.2),fun f g=>Subtype.ext <| BoundedContinuousFunction.ext fun x:ℝ=>
   by dsimp only[aO];change (∫u in U,1/u*(f.1 (x+u)+g.1 (x+u)))=(∫u in U,_)+∫u in U,_
      exact(setIntegral_congr_fun h.1 fun _ _=>mul_add ..).trans
       (integral_add (bU f h x).1 (bU g h x).1)⟩,fun c f =>
  Subtype.ext <| BoundedContinuousFunction.ext fun x:ℝ=>
   show (∫u in U,1/u*(c*f.1 (x+u)))=c*∫u in U,1/u*f.1 (x+u) from
    (setIntegral_congr_fun h.1 fun _ _=>mul_left_comm _ c _).trans
     (integral_const_mul c _)⟩ (a9 U) fun f =>
  (norm_le (mul_nonneg (af h).2 (norm_nonneg f))).2 (bU f h · |>.2)
private lemma cR {U} (h : a4 U) (r : ℕ) (f : az) (x : ℝ) : ((aG h^r) f).1 x=a5 U r (f.1 <| x + ·) ∧
 ((∀y:ℝ,0≤y→0≤f.1 y)→0≤x→0≤((aG h^r) f).1 x):=
 r.rec (fun x=>⟨by simp[a5],(· x)⟩) (fun r i x=>by
  rw[pow_succ',ContinuousLinearMap.mul_def]
  exact⟨by change(∫u in U,1/u*((aG h^r) f).1 _)=_;simp_rw[(i _).1,a5,
   add_assoc],fun p q=>setIntegral_nonneg h.1 fun _ m =>
   mul_nonneg (bI h m).2 ((i _).2 p (add_nonneg q (bI h m).1.le))⟩) x
private noncomputable def ay {U} (h : a4 U) (d : ℕ) : az →L[ℝ] az:=
 exp (-a9 U) • ∑' r,((r+d).factorial:ℝ)⁻¹ • aG h^r
private lemma ck {U} (h : a4 U) (d) (u : az) (x : ℝ) :
 (ay h d u).1 x=exp (-a9 U)*∑' r,((r+d).factorial:ℝ)⁻¹*((aG h^r) u).1 x ∧
 Summable fun r=>((r+d).factorial:ℝ)⁻¹*((aG h^r) u).1 x:=
 let e:=((evalCLM (α:=cH) ℝ x).comp az.subtypeL).comp (.apply ℝ az u)
 have t:=(NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (aG h)).of_norm_bounded
  (f:=fun r=>((r+d).factorial:ℝ)⁻¹ • aG h^r) fun r=>by
   simpa[norm_smul] using kR (inv_anti₀ (by positivity)
    (Nat.cast_le.2 (Nat.factorial_le (r.le_add_right d)))) (norm_nonneg _)
 ⟨congrArg (_ * ·) ((e.map_tsum t).trans (tsum_congr fun _=>map_smul e ..)),
  (e.summable t).congr fun _=>map_smul e ..⟩
private lemma dK {U} (h : a4 U) (g : az) (x : ℝ) : (ay h 0 g).1 x-exp (-a9
 U)*g.1 x=(ay h 1 (aG h g)).1 x:=by
 rw[(ck h 0 g x).1,(ck h 0 g x).2.tsum_eq_zero_add,(ck h 1 _ x).1];simp[pow_succ,mul_add]
private lemma cr {U} (h : a4 U) (f : az) (x : ℝ) : a3 U (f.1 <| x + ·)=(ay h 0 f).1 x ∧
 Summable fun r:ℕ=>(↑r.factorial)⁻¹*a5 U r (f.1 <| x + ·):=
 ⟨by simp_rw[a3,(ck h 0 f x).1,←(cR h _ f x).1,add_zero],
  by simpa only[←(cR h _ f x).1,add_zero] using (ck h 0 f x).2⟩
private lemma bD {U} (h : a4 U) (f : az) : a3 U f.1=(ay h 0 f).1 (0:ℝ):=by simpa using (cr h f 0).1
private lemma cS {U} (h : a4 U) (f g : az) : a3 U f.1-a3 U g.1 = a3 U (f-g).1:=by
 have e:ay h 0 f=ay h 0 (f-g)+ay h 0 g:=by rw[←map_add,kP]
 rw[bD h f,bD h g,bD h (f-g),e];exact add_sub_cancel_right ..
private lemma cU {U} (h : a4 U) (d) (u : az) (q : ∀ y : ℝ, 0 ≤ y → 0 ≤ u.1 y) {x : ℝ}
 (o : 0 ≤ x) : 0≤(ay h d u).1 x:=(ck h d u x).1.symm▸mul_nonneg (exp_nonneg _)
 (tsum_nonneg fun r=>mul_nonneg (by positivity) ((cR h r u x).2 q o))
private lemma d7 {U} (h : a4 U) (d) (f g : az) (l : ∀ y : ℝ, 0 ≤ y → |f.1 y| ≤ g.1 y)
 {x : ℝ} (o : 0 ≤ x) : |(ay h d f).1 x| ≤ (ay h d g).1 x:=by
 have a:=cU h d (g-f) (fun _ y=>sub_nonneg.2 (abs_le.1 (l _ y)).2) o
 have b:=cU h d (g+f) (fun _ y=>neg_le_iff_add_nonneg'.1 (abs_le.1 (l _ y)).1) o
 have e:ay h d g=ay h d (g-f)+ay h d f:=by rw[←map_add,kP]
 rw[map_add] at b;exact abs_le.2 ⟨neg_le_iff_add_nonneg'.2 b,by rw[e];exact le_add_of_nonneg_left a⟩
private lemma aW {U} (hU : a4 U) (r : ℕ) {F} (hF : Measurable F) {B}
 (hB : 0 ≤ B) (hFb : ∀ x, |F x| ≤ B) : Measurable (fun x=>a5 U r (F <| x + ·)) ∧
 ∀x, |a5 U r (F <| x + ·)| ≤ B*a9 U^r:=let _:=hB
 r.rec (by simpa[a5] using ⟨hF,hFb⟩) fun _ i=>by
  simp_rw[a5,←add_assoc];exact⟨((measurable_const.div measurable_snd).mul
   (i.1.comp measurable_add)).stronglyMeasurable.integral_prod_right'.measurable,fun _ =>
   (cz hU (i.1.comp (by fun_prop)) fun _ _=>i.2 _).2.trans_eq (by rw[pow_succ];ring)⟩
private lemma aF {U} (hU : a4 U) (r : ℕ) : (∀c,a5 U r (fun _=>c)=c*a9 U^r) ∧
 (∀ {F},(∀x,0≤F x)→0≤a5 U r F) ∧
 (∀ {F G B},Measurable F→Measurable G→0≤B→(∀x, |F x| ≤ B)→(∀x, |G x| ≤ B) →
 a5 U r (fun x=>F x+G x)=a5 U r F+a5 U r G) ∧ (∀c F,a5 U r (fun x=>c*F x)=c*a5 U r F):=
 ⟨fun c=>r.rec (by simp[a5]) fun _ i=>by
   simp only[a5,i,integral_mul_const,pow_succ];rw[←a9];ring,
  (by induction r with
   | zero=>exact(· 0)
   | succ _ i =>
    exact fun h=>setIntegral_nonneg hU.1 fun _ m =>
     mul_nonneg (bI hU m).2 (i fun _=>h _)),
  fun m n _ f g=>by
   have q:=congrArg (fun q:az=>q.1 (0:ℝ)) (map_add (aG hU^r) (aO m f)
    (aO n g))
   change _=((aG hU^r) _).1 (0:ℝ)+((aG hU^r) _).1 (0:ℝ) at q
   simp_rw[(cR hU r _ 0).1,zero_add] at q;exact q,
 r.rec (fun _ _=>rfl) fun _ i _ _=>by simp_rw[a5,i,mul_left_comm,integral_const_mul]⟩
private lemma br {U} (hU : a4 U) {F} (hF : Measurable F) {B} (hB : 0 ≤ B)
 (hFb : ∀ x, |F x| ≤ B) : Summable fun r=>(↑r.factorial)⁻¹*a5 U r F:=by
 let _:=hB;have q:=(cr hU (aO hF hFb) 0).2;simp_rw[zero_add] at q;exact q
private lemma aT {U} (hU : a4 U) (c) : a3 U (fun _=>c)=c:=by
 simp_rw[a3,(aF hU _).1,mul_left_comm _ c,tsum_mul_left,←div_eq_inv_mul,
  dd,mul_left_comm,←exp_add,neg_add_cancel,exp_zero,mul_one]
private lemma b8 {U} (hU : a4 U) {F G B} (hFm : Measurable F) (hGm : Measurable G)
 (hB : 0 ≤ B) (hFb : ∀ x, |F x| ≤ B) (hGb : ∀ x, |G x| ≤ B) : a3 U (fun x=>F x+G x) =
 a3 U F+a3 U G:=by
 let _:=hB;exact(bD hU (aO hFm hFb+aO hGm hGb)).trans ((congrArg
  (fun q:az=>q.1 (0:ℝ)) (map_add ..)).trans
  (congrArg₂ _ (bD hU _).symm (bD hU _).symm))
private lemma aq {U} (hU : a4 U) (c F) : a3 U (fun x=>c*F x)=c * a3 U F:=by
 simp_rw[a3,(aF hU _).2.2.2,mul_left_comm _ c,tsum_mul_left,mul_left_comm]
private lemma aw {U} (hU : a4 U) {F} (hF : ∀ x, 0 ≤ F x) : 0≤a3 U F:=
 mul_nonneg (exp_nonneg _) (tsum_nonneg fun r =>
  mul_nonneg (by positivity) ((aF hU r).2.1 hF))
private lemma aK {U} (hU : a4 U) {F G B} (hFm : Measurable F)
 (hGm : Measurable G) (hB : 0 ≤ B) (hFb : ∀ x, |F x| ≤ B) (hGb : ∀ x, |G x| ≤ B)
 (hle : ∀ x, F x ≤ G x) : a3 U F≤a3 U G:=let _:=hB;sub_nonneg.1
 ((cS hU (aO hGm hGb) (aO hFm hFb)).symm▸(bD hU _).symm ▸
  cU hU 0 _ (fun x _=>sub_nonneg.2 (hle x)) le_rfl)
private lemma cW {U} (h : a4 U) (c) (x : ℝ) : (ay h 0 (cq c)).1 x=c:=
 (cr h (cq c) x).1.symm.trans (aT h c)
private lemma cV {U} (h : a4 U) (f : az) {C} (l : ∀ x : ℝ, 0 ≤ x → |f.1 x| ≤ C) :
 |a3 U f.1| ≤ C:=(bD h f▸d7 h 0 f (cq C) l le_rfl).trans_eq (cW h C 0)
private lemma aD {U} (hU : a4 U) {F} (hFm : Measurable F)
 (hFb : ∀ x, 0 ≤ F x ∧ F x ≤ 1) : a3 U F≤1:=
 le_of_abs_le (cV hU (aO hFm (b6 hFb)) fun _ _=>b6 hFb _)
private lemma ax {U} (hU : a4 U) {F B} (hFm : Measurable F) (hB : 0 ≤ B)
 (hFb : ∀ x, |F x| ≤ B) : Measurable (fun x=>a3 U (F <| x + ·)) ∧
 ∀x, |a3 U (F <| x + ·)| ≤ B:=let _:=hB;let f:=aO hFm hFb
 ⟨by have m:Measurable fun x:ℝ=>(ay hU 0 f).1 x:=(ay hU 0 f).2
     simp_rw[←(cr hU f _).1] at m;exact m,
  fun _=>cV hU (aO (by fun_prop) fun _=>hFb _) fun _ _=>hFb _⟩
private lemma dM {U} (m : MeasurableSet U) {a} (h : 0 < a) (g : ℝ → ℝ) : (∫u in U,1/u*g (a
 * u))=∫t in (a⁻¹ * ·) ⁻¹' U,1/t*g t:=by
 have e:=Measure.integral_comp_mul_left ((a⁻¹ * ·) ⁻¹' U |>.indicator fun t=>1/t*g t) a
 rw[abs_inv,abs_of_pos h,smul_eq_mul] at e
 rw[←integral_indicator (m.preimage (by fun_prop)),←mul_inv_cancel_left₀ h.ne' (∫_,_),←e,
  ←integral_const_mul,←integral_indicator m];congr 1;ext u
 by_cases k:u∈U <;> simp[Set.indicator,k,h.ne',mul_left_comm a,←mul_assoc]
private lemma c9 {U} (hU : a4 U) {lam} (hlam : 0 < lam) (hsub1 : ∀ u ∈ U, lam
 * u ≤ 1) {F} : a4 ((lam * ·) '' U)∧a3 ((lam * ·) '' U) F=a3 U (F <| lam * ·):=by
 have p:(lam * ·) '' U=(lam⁻¹ * ·) ⁻¹' U:=ext fun v=>⟨by rintro⟨_,m,rfl⟩;simpa
  [hlam.ne'],(⟨_, ·,mul_inv_cancel_left₀ hlam.ne' v⟩)⟩
 have c (g:ℝ→ℝ):(∫v in (lam * ·) '' U,1/v*g v)=∫u in U,1/u*g (lam*u):=by
  rw[dM hU.1 hlam,p]
 have i (r:ℕ) G:a5 ((lam * ·) '' U) r G=a5 U r (G <| lam * ·):=r.rec
  (fun _=>by simp[a5]) (fun _ i _=>by simp_rw[a5,c,i,mul_add]) G
 exact⟨let ⟨m,_,q,s⟩:=hU;⟨p▸m.preimage (by fun_prop),_,mul_pos hlam q,by
  rintro _ ⟨u,k,rfl⟩;exact⟨mul_lt_mul_of_pos_left (s k).1 hlam,hsub1 u k⟩⟩,by
  simp_rw[a3,i,show a9 _=a9 U by simpa[a9] using c fun _=>1]⟩
private lemma a7 {U₁ U₂} (h₁ : a4 U₁) (h₂ : a4 U₂) (hd :
 Disjoint U₁ U₂) {F B} (hFm : Measurable F) (hB : 0 ≤ B) (hFb : ∀ x, |F x| ≤ B) : a3 (U₁∪U₂)
 F=a3 U₁ fun x=>a3 U₂ (F <| x + ·):=by
 let _:=hB;let f:=aO hFm hFb
 have p {U} (h:a4 U):ay h 0=exp (-a9 U) • NormedSpace.exp (aG h):=by
  simp[ay,NormedSpace.exp_eq_tsum ℝ]
 have r (z:az →L[ℝ] az) :=
  (NormedSpace.expSeries_radius_eq_top ℝ (az →L[ℝ] az)).symm▸edist_lt_top z 0
 have i:=(af h₁).1;have j:=(af h₂).1
 have c:Commute (aG h₁) (aG h₂):=ContinuousLinearMap.ext fun g=>Subtype.ext <|
  ext fun x:ℝ=>by
   change(∫u in U₁,1/u*∫v in U₂,1/v*g.1 (x+u+v))=_
   simp_rw[←integral_const_mul,←mul_assoc]
   exact(integral_integral_swap ((i.mul_prod j).mul_bdd (g.2.comp
    (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _=>g.1.norm_coe_le_norm _))).trans
    (setIntegral_congr_fun h₂.1 fun _ _=>(setIntegral_congr_fun h₁.1 fun _ _=>by
     dsimp;rw[mul_comm (1/_),mul_assoc,add_right_comm x]).trans (integral_const_mul ..))
 let h:=aE h₁ h₂;have q:ay h 0=ay h₁ 0*ay h₂ 0:=by
  simp_rw[p,a9];rw[show aG h=aG h₁+aG h₂ from ContinuousLinearMap.ext fun g
   => Subtype.ext <| ext fun x:ℝ=>setIntegral_union hd h₂.1 (bU g h₁ x).1 (bU g h₂ x).1,
   NormedSpace.exp_add_of_commute_of_mem_ball c (r _) (r _),setIntegral_union hd h₂.1 i j,neg_add,
   exp_add];ext1;simp[smul_smul,mul_comm]
 exact(bD h f).trans <| (congrArg (fun L=>(L f).1 (0:ℝ)) q).trans <|
  (bD h₁ _).symm.trans <| congrArg _ <| funext fun x=>(cr h₂ f x).1.symm
private lemma eY {x y b} (u : 0 < x) (v : 0 < y) (p : x ≤ b) (q : y ≤ b) (o : b ≤ 1) {F} (m :
 Measurable F) (h : ∀ z, 0 ≤ F z ∧ F z ≤ 1) : |a3 (Ioc x b) F-a3 (Ioc y b) F| ≤ |x - y| / y:=by
 wlog d:x≤y generalizing x y
 · rw[abs_sub_comm];exact(abs_sub_comm y x▸this v u q p (le_of_not_ge d)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) v (le_of_not_ge d))
 have V:=a6 u (q.trans o);have W:=a6 v o;let f:=aO m (b6 h)
 set E:=exp (-a9 (Ioc x y));have e:E≤1:=by simp[E,(af V).2]
 have l (g:az) (r:∀w:ℝ,0≤g.1 w) {z:ℝ} (t:0≤z):E*g.1 z≤(ay V 0 g).1 z :=
  sub_nonneg.1 ((dK V g z).symm▸cU V 1 _ (fun _ _=>setIntegral_nonneg V.1 fun _ k =>
   mul_nonneg (bI V k).2 (r _)) t)
 rw[←Ioc_union_Ioc_eq_Ioc d q,union_comm,a7 W V
  (Ioc_disjoint_Ioc_of_le le_rfl).symm m one_pos.le (b6 h),abs_sub_comm x y,
  abs_of_nonneg (sub_nonneg.2 d),←one_sub_div v.ne',abs_sub_comm]
 change |a3 _ f.1-a3 _ fun z=>a3 _ (f.1 <| z + ·)| ≤ _
 simp_rw[(cr V f _).1];rw[abs_sub_comm];change |a3 _ (ay V 0 f).1-_| ≤ _;rw[cS W _ f]
 refine(cV W _ (C:=1-E) fun z t=>show |(ay V 0 f).1 z-F z| ≤ _ from
  abs_le.2 ⟨?_, ?_⟩).trans_eq (by simp[E,aS u d,←log_inv,exp_log (div_pos u v)])
 · have a:E*F z≤_:=l f (fun w=>(h w).1) t;nlinarith only[a,(h z).2,e]
 · have c:=l (cq 1-f) (fun w=>sub_nonneg.2 (h w).2) t
   have d1:(ay V 0 (cq 1)).1 z=(ay V 0 (cq 1-f)).1 z+(ay V 0 f).1 z:=congrArg
    (fun w:az=>w.1 z) (show ay V 0 (cq 1)=ay V 0 (cq 1-f)+ay V 0 f by rw[←map_add,kP])
   rw[cW] at d1;change E*(1-F z)≤_ at c;nlinarith only[c,d1,(h z).1,e]
private lemma aX {U} (hU : a4 U) {g : ℕ → ℝ → ℝ} {F B} (hB : 0 ≤ B) (hgm :
 ∀ n, Measurable (g n)) (hFm : Measurable F) (hgb : ∀ n x, |g n x| ≤ B) (hFb : ∀ x, |F x| ≤ B) (S :
 Finset ℝ) (hS : ∀ s ∈ S, 0 < s) (hgt : ∀ x, x ∉ S → Tendsto (g · x) atTop (nhds (F x))) : Tendsto
 (a3 U <| g ·) atTop (nhds (a3 U F)):=by
 have d n r:=aW hU r (hgm n) hB (hgb n)
 have i (r:ℕ) x (o:r=0→ x∉S):Tendsto (fun n=>a5 U r (g n <| x + ·)) atTop
  (nhds (a5 U r (F <| x + ·))):=r.rec (fun x o=>by simpa[a5] using hgt x (o rfl))
  (fun r k x _=>by
   simp_rw[a5,←add_assoc];exact tendsto_integral_of_dominated_convergence _
    (fun n=>(cz hU ((d n r).1.comp (by fun_prop)) fun _ _=>(d n r).2 _).1.1)
    ((af hU).1.mul_const _) (fun n=>(ae_restrict_mem hU.1).mono fun _ m=>by
     simpa[abs_mul,abs_of_pos (bI hU m).1] using
      kL ((d n r).2 _) (bI hU m).2)
    (ae_restrict_of_ae (Eventually.mono (compl_mem_ae_iff.2 ((S.finite_toSet.preimage
     (add_right_injective x).injOn).measure_zero _)) fun _ m=>(k _ fun _=>m).const_mul _))) x o
 have c {H} (m:Measurable H) (b:∀x, |H x| ≤ B) :
  ∑' r,(↑r.factorial)⁻¹*a5 U r H=∫r,(↑r.factorial)⁻¹*a5 U r H ∂.count :=
  by simp[integral_countable (integrable_count_iff.2 (br hU m hB b).norm)]
 simp_rw[a3,c hFm hFb,fun n=>c (hgm n) (hgb n)]
 exact(tendsto_integral_of_dominated_convergence _ (fun _ => .of_discrete) (integrable_count_iff.2
  ((summable_pow_div_factorial (a9 U)).mul_left B).norm) (fun n=>ae_of_all _ fun r=>by
   simpa[abs_mul,div_eq_inv_mul,mul_left_comm] using kL ((d n r).2 0)
    (inv_nonneg.2 r.factorial.cast_nonneg)) (ae_of_all _ fun r=>by
   simpa using (i r 0 fun _=>(hS 0 · |>.false)).const_mul _)).const_mul _
private lemma cM {τ u₀ R₂} (hτ : 0 < τ) (hτu : τ < u₀) (hu₀ : u₀ < 1) (hR₂ : 0 < R₂) :
 a3 (Ioc τ u₀) (fun x=>if R₂*u₀<x then 1 else 0)≤exp (2-R₂):=by
 let _:=hR₂;have w:=hτ.trans hτu;have V:=a6 hτ hu₀.le
 let f:=d9 (R₂*u₀ < ·) measurableSet_Ioi;let g u:=exp (u/u₀)/u
 have q:IntegrableOn g (Ioc τ u₀):=(ContinuousOn.integrableOn_compact isCompact_Icc fun _ m =>
  by have := (hτ.trans_le m.1).ne';fun_prop).mono_set Ioc_subset_Icc_self
 set E:=∫u in Ioc τ u₀,g u;have i (r:ℕ) (x:ℝ) :
  ((aG V^r) f).1 x≤exp (x/u₀-R₂)*E^r:=r.rec (fun x=>by
   change ite .. ≤ _;rw[pow_zero,mul_one];split_ifs with h
   exacts [one_le_exp (by rw[sub_nonneg,le_div_iff₀ w];exact h.le),by positivity])
  (fun r k x=>by
   rw[pow_succ',ContinuousLinearMap.mul_def];exact(setIntegral_mono_on (bU _ V x).1
    ((q.const_mul _).mul_const _) V.1 fun u m=>(kL (k (x+u))
     (bI V m).2).trans_eq (show _=exp (x/u₀-R₂)*g u*E^r by
      simp only[g,add_div,add_sub_right_comm,exp_add];ring)).trans_eq
    (by rw[integral_mul_const,integral_const_mul,pow_succ',mul_assoc])) x
 change a3 _ f.1≤_;rw[bD V f,(ck V 0 f 0).1]
 refine(kL ((ck V 0 f 0).2.tsum_le_tsum (fun r=>by
  simpa[div_eq_inv_mul,mul_left_comm] using kL (i r 0)
   (inv_nonneg.2 r.factorial.cast_nonneg)) ((summable_pow_div_factorial E).mul_left (exp (-R₂))))
  (exp_nonneg _)).trans ?_
 rw[tsum_mul_left,dd,←mul_assoc,←exp_add,←exp_add];apply exp_le_exp.2
 suffices E≤a9 _+2 by linarith only[this]
 have c:IntegrableOn (fun _=>2/u₀) (Ioc τ u₀):=integrableOn_const measure_Ioc_lt_top.ne
 refine(setIntegral_mono_on q ((af V).1.add c) V.1 fun u m=>by
  have p:=hτ.trans m.1;have : exp (u/u₀)≤1+u/u₀*2 :=
   (exp_bound' (div_pos p w).le ((div_le_one w).2 m.2) one_pos).trans_eq (by norm_num)
  dsimp;rw[div_le_iff₀ p,add_mul,one_div_mul_cancel p.ne']
  linarith[div_mul_comm (2:ℝ) u₀ u]).trans ?_
 change(∫u in _,1/u+2/u₀)≤_;rw[integral_add (af V).1 c,←a9,
  setIntegral_const,smul_eq_mul,volume_real_Ioc_of_le hτu.le,←mul_div_assoc]
 linarith only[(div_le_iff₀ w).2 (by linarith : (u₀-τ)*2≤2*u₀)]
private lemma cl {f} (hfm : Measurable f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x h) : |(∫t
 in Ioi 0,exp (-t)*f (x+h+t)) - ∫t in Ioi 0,exp (-t)*f (x+t)| ≤ |h|:=by
 wlog d:0≤h generalizing x h;· simpa[abs_sub_comm] using this (x+h) (-h) (by linarith)
 let g z t:=exp (-t)*f (z+t);have e:=integrableOn_exp_neg_Ioi 0
 have i z:IntegrableOn (g z) (Ioi 0):=e.mul_bdd (hfm.comp (by fun_prop)).aestronglyMeasurable
  (ae_of_all _ fun _=>b6 hfb _)
 have u:∫t in Ioi 0,g (x+h) t≤1:=(setIntegral_mono (i _) e fun _ =>
  mul_le_of_le_one_right (exp_nonneg _) (hfb _).2).trans_eq integral_exp_neg_Ioi_zero
 have j:IntegrableOn _ (Ioc 0 h):=(i x).mono_set Ioc_subset_Ioi_self
 have v:∫t in Ioc 0 h,g x t≤h:=(setIntegral_mono_on j (integrableOn_const
  measure_Ioc_lt_top.ne) measurableSet_Ioc fun _ m=>mul_le_one₀ (by simp[m.1.le]) (hfb _).1
  (hfb _).2).trans_eq (by simp[volume_real_Ioc_of_le d])
 have n z s (m:MeasurableSet s):0≤∫t in s,g z t :=
  setIntegral_nonneg m fun _ _=>mul_nonneg (exp_nonneg _) (hfb _).1
 change |(∫t in _,g _ t) - ∫t in _,g x t| ≤ _;nth_rw 2 [←Ioc_union_Ioi_eq_Ioi d]
 rw[setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi j ((i x).mono_set (Ioi_subset_Ioi
  d)),show (∫t in Ioi h,g x t)=exp (-h)*∫t in Ioi 0,g (x+h) t by
   rw[←integral_indicator measurableSet_Ioi,←integral_add_right_eq_self _ h,
    ←integral_indicator measurableSet_Ioi,←integral_const_mul];congr 1;ext
   simp only[Set.indicator,mem_Ioi,lt_add_iff_pos_left,g,neg_add,exp_add]
   split_ifs <;> [rw[add_assoc x,add_comm _ h,←add_assoc,mul_left_comm,mul_assoc];simp],
  abs_of_nonneg d]
 exact abs_le.2 ⟨by
  nlinarith only[v,n (x+h) (Ioi 0) measurableSet_Ioi,exp_le_one_iff.2 (neg_nonpos.2 d)],by
  nlinarith only[u,n (x+h) (Ioi 0) measurableSet_Ioi,n x (Ioc 0 h) measurableSet_Ioc,d,
   add_one_le_exp (-h)]⟩
private def dg (K) (G : ℝ → ℝ):=
 Measurable G∧(∀x,0≤G x∧G x≤1)∧∀x h, |G (x+h)-G x| ≤ K * |h|
private lemma aP {u₀ L_log} (_hu₀ : 0 < u₀) (hL : 0 < L_log) (g : ℝ → ℝ) : (∫u
 in Ioc (exp (-1)*u₀) u₀,1/u*g (u*L_log))=∫t,a8 (exp (-1)*u₀*L_log) t*g t :=by
 simp_rw[mul_comm _ L_log,dM measurableSet_Ioc hL,preimage_const_mul_Ioc₀ _ _ (inv_pos.2 hL),
  div_inv_eq_mul,←integral_indicator measurableSet_Ioc,a8,Set.indicator,mul_comm L_log,
  ←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul];congr 1;ext;split_ifs <;> simp_all
private lemma d8 (d : ℕ) {u} (o : 0 < u) (l : u ≤ 1) : a4 (Ioc (exp (-↑(d+1))*u) (exp (-↑d)*u)):=
 a6 (by positivity) ((mul_le_of_le_one_left o.le (by simp)).trans l)
open Finset in
private lemma dP (D : ℕ) {u c} {x : ℝ} (w : 0 < u) (z : u ≤ 1)
 (h : a4 (Ioc (exp (-↑D) * u) u)) (f k : az) (o : 0 ≤ x)
 (a : let p (n : ℕ) := exp (-↑n) * u; ∀ d < D, ∀ v ≥ 0,
  |∫ r in Ioc (p (d + 1)) (p d), 1 / r * f.1 (v + r)| ≤
   c + ∫ r in Ioc (p (d + 1)) (p d), 1 / r * k.1 (v + r)) :
 |(ay h 0 f).1 x-exp (-↑D)*f.1 x| ≤
  (1-exp (-↑D))*c+((ay h 0 k).1 x-exp (-↑D)*k.1 x):=by
 let p (n:ℕ):=exp (-↑n)*u;have q n:p n≤u:=mul_le_of_le_one_left w.le (by simp)
 have l:a9 (Ioc (p D) u)=D:=by rw[aS (by positivity) (q D),
  show u/p D=exp D by simp[p,exp_neg,div_eq_mul_inv,w.ne',mul_comm],log_exp]
 have e g:(ay h 0 g).1 x-exp (-↑D)*g.1 x=(ay h 1 (aG h g)).1 x:=by
  have := dK h g x;rwa[l] at this
 have s (g:az) (v:ℝ) (n:ℕ):(∫r in Ioc (p n) u,1/r*g.1 (v+r)) =
  ∑d∈range n,∫r in Ioc (p (d+1)) (p d),1/r*g.1 (v+r):=n.rec (by simp[p])
  fun n i=>by
   have m:p (n+1)≤p n:=by dsimp[p];gcongr;exact n.le_succ
   rw[←Ioc_union_Ioc_eq_Ioc m (q n),sum_range_succ,←i]
   exact(setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (bU g (d8 n w z) v).1 (bU g (a6 (by positivity) z) v).1).trans
    (add_comm ..)
 rw[e f,e k,show (1-_)*c=(ay h 1 (aG h (cq c))).1 x by
  rw[←e,cW];change _=c-_*c;ring]
 refine(d7 h 1 _ (aG h (cq c)+aG h k) (fun v y => ?_) o).trans_eq
  (by rw[map_add];rfl)
 change |∫r in Ioc (p D) u,1/r*f.1 (v+r)| ≤
  (∫r in _,1/r*c)+∫r in Ioc (p D) u,1/r*k.1 (v+r)
 rw[integral_mul_const,←a9,l,s f,s k,show ↑D*c=∑_∈range D,c by simp,
  ←sum_add_distrib]
 exact(abs_sum_le_sum_abs ..).trans (sum_le_sum fun d t=>a d (mem_range.1 t) v y)
private lemma dO (D : ℕ) {u c} (o : 0 < u) (l : u ≤ 1) (f : az) (q : 0 ≤ c) (a : ∀ d < D, ∀ v
 ≥ 0, |∫ r in Ioc (exp (-↑(d + 1)) * u) (exp (-↑d) * u), 1 / r * f.1 (v + r)| ≤ c) : |a3 (Ioc
 (exp (-↑D)*u) u) f.1-exp (-↑D)*f.1 (0:ℝ)| ≤ c:=by
 have p:=dP D o l (a6 (by positivity) l) f 0 le_rfl fun d w v y=>by
  change _≤ c+∫r in _,_*0;simpa using a d w v y
 rw[←bD _ f,map_zero] at p
 exact p.trans (by change _+(0-_*0)≤ c;nlinarith[exp_pos (-↑D)])
private lemma c7 (D : ℕ) {u₀ L_log} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1) (hL : 0 < L_log)
 {f} (hfm : Measurable f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x h) : let I:=Ioc (exp (-↑D)*u₀) u₀
 |(a3 I (fun v=>f (x+h+v*L_log))-exp (-↑D)*f (x+h)) -
  (a3 I (fun v=>f (x+v*L_log))-exp (-↑D)*f x)| ≤
  2/(exp (-↑D)*u₀*L_log) * |h| := by
 intro I;let g y:=f y-2⁻¹;have b y : |g y| ≤ 2⁻¹:=abs_le.2 ⟨by
  dsimp[g];linarith[(hfb y).1],by dsimp[g];linarith[(hfb y).2]⟩
 let u z:=aO (F:=fun v=>f (z+v*L_log)) (by fun_prop) fun _=>b6 hfb _
 rw[sub_sub_sub_comm,←mul_sub];change |(a3 I (u _).1-a3 I (u x).1)-_| ≤ _
 rw[cS (a6 (by positivity) hu₁),show f (x+h)-f x=(u (x+h)-u x).1 (0:ℝ)
  by change _=f _-f _;simp]
 refine dO D hu₀ hu₁ _ (by positivity) fun d w v _ => ?_
 have e:exp (-↑(d+1))*u₀=exp (-1)*(exp (-↑d)*u₀):=by
  rw[Nat.cast_succ,neg_add,add_comm,exp_add,mul_assoc]
 set a:=exp (-↑(d+1))*u₀*L_log;set z:=x+v*L_log
 obtain⟨j,_,_,_,_,t⟩:=(bE (a:=a) (by positivity)).2.2.2.2
 have k s:Integrable fun y=>a8 a y*g (s+y):=j.mul_bdd
  ((hfm.sub measurable_const).comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _=>b _)
 change |∫r in _,1/r*(f (x+h+(v+r)*L_log)-f (x+(v+r)*L_log))| ≤ _
 simp_rw[show ∀p q,f p-f q=g p-g q by intros;simp[g],e,add_mul,←add_assoc,
  add_right_comm x h (v*L_log)]
 rw[aP (g:=fun y=>g (z+h+y)-g (z+y)) (by positivity) hL,←e]
 simp_rw[mul_sub];rw[integral_sub (k _) (k z),show (∫y,_*g (z+h+y))=_ by
  simpa[←add_assoc,add_right_comm z _ h] using integral_add_right_eq_self
   (fun y=>a8 a (y-h)*g (z+y)) h,←integral_sub (by
  simpa[add_sub_left_comm] using (k (z+h)).comp_sub_right h) (k z),←norm_eq_abs]
 refine((norm_integral_le_of_norm_le (((j.comp_sub_right h).sub j).norm.mul_const _)
  (ae_of_all _ fun _=>by
   simpa[←sub_mul,abs_mul] using kL (b _) (abs_nonneg _))).trans_eq
  (integral_mul_const ..)).trans ?_
 simpa[div_mul_eq_mul_div,mul_comm _ (2:ℝ)⁻¹] using
  (t h).trans (by dsimp[a];gcongr;exact_mod_cast w.succ_le)
open Classical in
private lemma bX (D : ℕ) {u₀ η} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1) (hη : 0 ≤ η) (T :
 Finset ℝ) : a3 (Ioc (exp (-↑D)*u₀) u₀) (fun v=>if ∃t∈T, |v-t| ≤ η then 1 else 0) ≤
 exp (-↑D)+2 * ↑T.card*η/(exp (-↑D)*u₀):=by
 let E v:=⋃s∈T,Metric.closedBall (s-v) η
 have e v r:(∃s∈T, |v+r-s| ≤ η)↔r∈E v:=by
  simp[E,Metric.mem_closedBall,dist_eq,add_comm v]
 have m v:MeasurableSet (E v):=T.measurableSet_biUnion fun _ _=>measurableSet_closedBall
 let f:=d9 (∃t∈T, |· - t| ≤ η) (by convert m 0;ext;simpa using e 0 _)
 have b (v:ℝ):0≤f.1 v∧f.1 v≤1:=by change _≤ ite .. ∧ ite .. ≤ _;split_ifs <;> simp
 refine(sub_le_iff_le_add'.1 <| le_of_abs_le <| dO D hu₀ hu₁ f (by positivity) fun d w v _ =>
  ?_).trans (add_le_add (mul_le_of_le_one_right (exp_nonneg _) (b 0).2) le_rfl)
 have V:=d8 d hu₀ hu₁
 refine(abs_of_nonneg (setIntegral_nonneg V.1 fun r k=>mul_nonneg (bI V k).2
  (b _).1)).symm▸(setIntegral_mono_on (bU f V v).1 ((integrableOn_const
  (C:=(exp (-↑D)*u₀)⁻¹) measure_Ioc_lt_top.ne).indicator (m v)) V.1 fun r k => ?_).trans ?_
 · change 1/r*ite .. ≤ _;split_ifs with q
   · simpa[Set.indicator_of_mem ((e v r).1 q)] using inv_anti₀ (by positivity)
      ((kR (exp_le_exp.2 <| neg_le_neg <| Nat.cast_le.2 w.succ_le)
       hu₀.le).trans k.1.le)
   · simpa using Set.indicator_nonneg (fun _ _=>by positivity) r
 · rw[setIntegral_indicator (m v),setIntegral_const,smul_eq_mul,←div_eq_mul_inv];gcongr
   exact(measureReal_mono inter_subset_right (T.finite_toSet.isCompact_biUnion fun _ _ =>
    isCompact_closedBall _ _).measure_lt_top.ne).trans ((measureReal_biUnion_finset_le T _).trans_eq
     (by simp[volume_real_closedBall hη];ring))
private lemma cj (D : ℕ) {τ u₀ R ε_tv} (hτ : 0 < τ) (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1) (hτD
 : τ ≤ exp (-↑D) * u₀) (_hR : 0 ≤ R) (hε : 0 ≤ ε_tv) {M} (hMm : Measurable M) (hMb : ∀ v, |M v| ≤ 1)
 (havg : ∀ d < D, ∀ v, 0 ≤ v → v ≤ R → |∫ u in Ioc (exp (-↑(d + 1)) * u₀) (exp (-↑d) * u₀), 1 / u *
 M (u + v)| ≤ ε_tv) : |a3 (Ioc τ u₀) M| ≤ exp (-↑D)+a3 (Ioc τ u₀) (fun v=>if R<v
 then 1 else 0)+(1-exp (-↑D))*ε_tv:=by
 let E:=exp (-↑D);have e:=exp_pos (-↑D);have u:E*u₀≤u₀ :=
  mul_le_of_le_one_left hu₀.le (by simp[E]);let f:=aO hMm hMb
 let k:=d9 (R < ·) measurableSet_Ioi
 have b (v:ℝ):0≤k.1 v:=by change 0≤ ite ..;split_ifs <;> simp
 have I:=a6 (mul_pos e hu₀) hu₁;have J:=a6 hτ (u.trans hu₁)
 have s (g:az):a3 (Ioc τ u₀) g.1=(ay J 0 (ay I 0 g)).1 (0:ℝ):=by
  rw[←Ioc_union_Ioc_eq_Ioc hτD u,a7 J I (Ioc_disjoint_Ioc_of_le le_rfl) g.2
   (norm_nonneg g) g.1.norm_coe_le_norm];simp_rw[(cr I g _).1];exact bD J _
 change |a3 _ f.1| ≤ _+a3 _ k.1+_;rw[s f,s k]
 refine(d7 J 0 _ (ay I 0 k+cq (E+(1-E)*ε_tv)) (fun x o => ?_) le_rfl).trans_eq
  (by rw[map_add];change _+(ay J 0 _).1 _=_;rw[cW];ring)
 have q:=dP D hu₀ hu₁ I (c:=ε_tv) f k o fun d w v y=>by
   have V:=d8 d hu₀ hu₁
   by_cases h:v≤R
   · exact(show |∫r in _,1/r*M (v+r)| ≤ _ by simpa[add_comm v] using havg d w v y h).trans
      (le_add_of_nonneg_right (setIntegral_nonneg V.1 fun _ m=>mul_nonneg (bI V m).2 (b _)))
   · exact((cz V (hMm.comp (by fun_prop)) fun _ _=>hMb _).2.trans_eq ((mul_one _).trans
      (setIntegral_congr_fun V.1 fun r m=>by
       change 1/r=1/r*if R<v+r then 1 else 0
       rw[if_pos (by linarith[(bI V m).1]),mul_one]))).trans (le_add_of_nonneg_left hε)
 have t:=abs_sub_abs_le_abs_sub ((ay I 0 f).1 x) (E*f.1 x);rw[abs_mul,abs_of_pos e] at t
 have z : |f.1 x| ≤ 1:=hMb x;change _≤(ay I 0 k).1 x+(exp (-↑D)+_)
 linarith only[t,q,mul_nonneg e.le (b x),mul_le_of_le_one_right e.le z]
end
section
open Filter Finset MeasureTheory Real
private noncomputable def bJ (Q) (f : ℕ → ℝ):=
 (eulerFactor Q)⁻¹*∑' a:{n // IsInSemigroup Q n},1 / ↑a.1*f a.1
private lemma cT {Q B} (h : ∀ p ∈ Q, p.Prime) (f : ℕ → ℝ) (b : ∀ n, |f n| ≤ B) :
 Summable fun a:{n // IsInSemigroup Q n}=>1/(a.1:ℝ)*f a.1:=
 ((ah h).1.mul_right B).of_norm_bounded fun _=>by
  simpa[abs_mul] using kL (b _) (by positivity)
private def bZ (Q U L K e):=a4 U∧(∀q∈Q,q.Prime) ∧
 ∀G,dg K G → |bJ Q (fun k=>G (log k/L))-a3 U G| ≤ e
private lemma da {L K e} (h : 0 ≤ e) : bZ ∅ ∅ L K e:=⟨⟨.empty,1,one_pos,by simp⟩,
 by simp,fun _ _=>by
  rw[bJ,tsum_eq_single ⟨1,one_pos,by simp⟩ fun ⟨_,p,s⟩ k=>by
   cases(Nat.primeFactors_eq_empty.1 (subset_empty.1 s)).resolve_left p.ne';exact(k rfl).elim,
   a3,tsum_eq_single 0 fun r _=>by cases r <;> simp_all [a5]]
  simp[eulerFactor,a9,a5,h]⟩
private lemma dk {Q R U V L K a b} (c : Disjoint U V) (d : Disjoint Q R) (u : bZ Q U L K a)
 (v : bZ R V L K b) : bZ (Q∪R) (U∪V) L K (a+b):=⟨aE u.1 v.1,
 forall_mem_union.2 ⟨u.2.1,v.2.1⟩,fun G ⟨m,q,k⟩=>by
  let f x:=a3 V (G <| x + ·);let r (n:ℕ):=log n/L;have o:=b6 q
  have g:dg K f:=⟨(ax v.1 m one_pos.le o).1,fun _ =>
   ⟨aw v.1 fun _=>(q _).1,aD v.1 (by fun_prop) fun _=>q _⟩,
   fun x t=>(cS v.1 (aO (F:=(G <| x+t + ·)) (by fun_prop) fun _=>o _)
    (aO (F:=(G <| x + ·)) (by fun_prop) fun _=>o _)).symm▸cV v.1 _ fun w _ =>
     by change |G _-G _| ≤ _;simpa only[add_right_comm x t] using k (x+w) t⟩
  obtain⟨s,e⟩:=ah u.2.1;have p:=aa u.2.1
  have l x : |bJ R (fun n=>G (x+r n))-f x| ≤ b:=v.2.2 _ ⟨by fun_prop,fun _=>q _,
   fun y w=>by simpa[add_assoc] using k (x+y) w⟩
  have i:=cT u.2.1 (fun n=>bJ R fun y=>G (r n+r y)) (B:=b+1) fun n=>by
   linarith only[l (r n),b6 g.2.1 (r n),
    abs_sub_abs_le_abs_sub (bJ R fun y=>G (r n+r y)) (f (r n))]
  have j:=cT u.2.1 (f ∘ r) fun _=>b6 g.2.1 _;have w:=(i.sub j).norm
  have z (x:{n // IsInSemigroup Q n}) (y:{n // IsInSemigroup R n}) :
   r (x.1*y.1)=r x.1+r y.1:=by
   simp[r,log_mul (Nat.cast_ne_zero.2 x.2.1.ne') (Nat.cast_ne_zero.2 y.2.1.ne'),add_div]
  rw[a7 u.1 v.1 c m one_pos.le o,add_comm]
  refine(abs_sub_le _ (bJ Q (f ∘ r)) _).trans (add_le_add ?_ (u.2.2 _ g))
  rw[bJ,aH (Φ:=fun n=>G (r n)) u.2.1 v.2.1 d one_pos.le
   fun _=>o _,bJ,←mul_sub];simp_rw[z];dsimp only[bJ] at i
  rw[←i.tsum_sub j,abs_mul,abs_of_pos (inv_pos.2 p),inv_mul_le_iff₀ p,←e,←tsum_mul_right]
  exact(bP _ w).trans (w.tsum_le_tsum (fun _=>by
   simpa[←mul_sub,abs_mul] using kL (l _) (by positivity))
   (s.mul_right b))⟩
private lemma dR {q} {a b L K : ℝ} (u : Nat.Prime q) (y : 0 < b) (z : b ≤ 1) (e : a = b * (1 - 1
 / ↑q)) (o : 0 ≤ K) : (0<a∧a≤b)∧bZ {q} (Set.Ioc a b) L K ((q:ℝ)⁻¹^2+K*(q:ℝ)⁻¹ *
 max |a-log q/L| |b-log q/L|):=by
 set t:=(q:ℝ)⁻¹;have n:0≤t:=by positivity
 have s:t<1:=inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.one_lt);have r:=sub_pos.2 s
 rw[one_div] at e;have h:0<a:=e▸mul_pos y r;have c:a≤b:=by nlinarith only[e,y,n]
 have v:=a6 h z;refine⟨⟨h,c⟩,v,by simp[u],fun F ⟨m,f,w⟩ => ?_⟩
 set p:=log q/L;set l:=a9 (Set.Ioc a b)
 have x:exp (-l)=1-t:=by dsimp[l];rw[aS h c,←log_inv,inv_div,
  exp_log (div_pos h y),e,mul_div_cancel_left₀ _ y.ne']
 have k:(1-t)*exp l=1:=by rw[←x,←exp_add,neg_add_cancel,exp_zero]
 have d {g j:ℕ→ℝ} (i:Summable j) (b:∀n,0≤g n∧g n≤j n) :
  g 0+g 1≤∑' n,g n∧(∑' n,g n)-(g 0+g 1)≤(∑' n,j n)-(j 0+j 1):=by
  have q:=i.of_nonneg_of_le (fun n=>(b n).1) fun n=>(b n).2
  simpa[←q.sum_add_tsum_nat_add 2,←i.sum_add_tsum_nat_add 2,sum_range_succ,add_assoc] using
   ⟨tsum_nonneg fun _=>(b _).1,((summable_nat_add_iff 2).2 q).tsum_le_tsum (fun _=>(b _).2)
    ((summable_nat_add_iff 2).2 i)⟩
 have i:=d (g:=fun n=>t^n*F (n*p)) (summable_geometric_of_lt_one n s)
  fun _=>⟨mul_nonneg (by positivity) (f _).1,mul_le_of_le_one_right (by positivity) (f _).2⟩
 have j:=d (g:=fun n=>a5 (Set.Ioc a b) n F/n.factorial)
  (summable_pow_div_factorial l) fun n =>
   ⟨div_nonneg ((aF v n).2.1 fun _=>(f _).1) (by positivity),by
    gcongr;simpa using le_of_abs_le ((aW v n m one_pos.le (b6 f)).2 0)⟩
 norm_num[tsum_geometric_of_lt_one n s,dd,a5] at i j
 refine(sub_add_cancel (_-_) ((1-t)*(l*F p - ∫g in Set.Ioc a b,1/g*F g)) ▸
  abs_add_le ..).trans (add_le_add ?_ ?_)
 · rw[bJ,←(Equiv.mk (fun n=>(⟨q^n,pow_pos u.pos n,by
    cases n <;> simp[Nat.primeFactors_pow_succ,u]⟩:{n // _}))
    (·.1.primeFactorsList.length) (fun _=>by simp[u.primeFactorsList_pow]) fun g=>Subtype.ext
     (Nat.eq_prime_pow_of_unique_prime_dvd g.2.1.ne' fun b d=>mem_singleton.1
      (g.2.2 (Nat.mem_primeFactors.2 ⟨b,d,g.2.1.ne'⟩))).symm).tsum_eq _,a3,x]
   simp only[Equiv.coe_fn_mk,eulerFactor,prod_singleton,one_div,inv_inv,Nat.cast_pow,log_pow,
    ←inv_pow,mul_div_assoc];simp_rw[←div_eq_inv_mul (a5 ..)]
   change |(1-t)*(∑' n:ℕ,t^n*F (n*p))-_-_| ≤ _;rw[abs_le]
   constructor <;> nlinarith only[i.1,i.2,j.1,j.2,r,k,mul_inv_cancel₀ r.ne',(f p).1,
    (f p).2,mul_nonneg r.le (show 0≤l-t by linarith only[x,add_one_le_exp (-l)])]
 · set M:=max |a-p| |b-p|;rw[abs_mul,abs_of_pos r,show l*F p-_ =
    ∫g in Set.Ioc a b,1/g*(F p-F g) by simp_rw[mul_sub];rw[integral_sub
     ((af v).1.mul_const _) (cz v m fun _ _=>b6 f _).1,integral_mul_const,
     ←a9]]
   have g:=(cz v (B:=K*M) (by fun_prop) fun g q=>(show |F p-F g| ≤ _ by
    simpa[abs_sub_comm] using w p (g-p)).trans (kL (abs_le.2
     ⟨by linarith[q.1,neg_le_abs (a-p),le_max_left |a-p| |b-p|],
      by linarith[q.2,le_abs_self (b-p),le_max_right |a-p| |b-p|]⟩) o)).2
   nlinarith only[g,r,kR (show (1-t)*l≤t by
    nlinarith only[k,r,add_one_le_exp l]) (mul_nonneg o (by positivity : 0≤M))]
open Classical in
private lemma aQ (S) (p : ℕ → ℕ) (u : ℕ → ℝ) (sel) (hp : ∀ s < S, (p s).Prime)
 (hinj : ∀ s₁ < S, ∀ s₂ < S, p s₁ = p s₂ → s₁ = s₂) (hu_pos : ∀ s ≤ S, 0 < u s)
 (hu_le1 : ∀ s ≤ S, u s ≤ 1) (hu_rec : ∀ s < S, u s = u (s + 1) * (1 - 1 / ↑(p s)))
 {L_log : ℝ} (hL : 0 < L_log) {Φ : ℝ → ℝ} (hΦm : Measurable Φ) (hΦb : ∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1)
 {L_lip} (hLip_nn : 0 ≤ L_lip) (hLip : ∀ x h, |Φ (x + h) - Φ x| ≤ L_lip * |h|) :
 let idx:=(range S).filter sel;let Q:=idx.image p
 let U:=⋃s∈idx,Set.Ioc (u s) (u (s+1))
 a4 U ∧ |(eulerFactor Q)⁻¹*(∑' a:{n // IsInSemigroup Q n},1 / ↑a.1*Φ (log a.1)) -
  a3 U (Φ <| · * L_log)| ≤ (∑s∈idx,1/(p s:ℝ)^2)+L_lip *
  ∑s∈idx,1 / ↑(p s)*max |u s*L_log-log (p s)| |u (s+1)*L_log-log (p s)| := by
 set K:=L_lip*L_log;have d s (h:s<S):=dR (L:=L_log) (hp s h) (hu_pos _ h)
  (hu_le1 _ h) (hu_rec s h) (by positivity : 0≤K)
 have m {i j} (h:i≤j) (l:j≤S):u i≤u j:=by
  induction h with | refl=>rfl | @step k _ r=>exact(r (by omega)).trans (d k (by omega)).1.2
 have f (n:ℕ) (y:n≤S):let I:=(range n).filter sel
  bZ (I.image p) (⋃s∈I,Set.Ioc (u s) (u (s+1))) L_log K (∑s∈I,((p s:ℝ)⁻¹^2 +
   K*(p s:ℝ)⁻¹*max |u s-log (p s)/L_log| |u (s+1)-log (p s)/L_log|)) :=
  n.rec (fun _=>by simpa using da le_rfl) (fun n i y=>by
   dsimp only;rw[range_add_one,filter_insert];split_ifs
   · have o {s} (h:s∈(range n).filter sel):=mem_range.1 (mem_filter.1 h).1
     have j:n∉(range n).filter sel:=fun h=>(o h).ne rfl
     rw[image_insert,←singleton_union,sum_insert j,
      set_biUnion_insert (t:=fun s=>Set.Ioc (u s) (u (s+1)))]
     exact dk (Set.disjoint_iUnion₂_right.2 fun _ k=>(Set.Ioc_disjoint_Ioc_of_le
      (m (o k).succ_le (by omega))).symm) (disjoint_singleton_left.2 fun h =>
      let ⟨_,k,r⟩:=mem_image.1 h;j (hinj _ ((o k).trans y) _ y r▸k)) (d n y).2 (i (by omega))
   · exact i (by omega)) y
 obtain⟨v,_,a⟩:=f S le_rfl;refine⟨v, ?_⟩
 have c s x : |x*L_log-log (p s)| = L_log * |x-log (p s)/L_log| := by
  nth_rw 2 [←abs_of_pos hL];rw[←abs_mul,mul_sub,mul_comm L_log,mul_div_cancel₀ _ hL.ne']
 simpa only[bJ,div_mul_cancel₀ _ hL.ne',sum_add_distrib,mul_sum,c,←mul_max_of_nonneg _ _
  hL.le,K,one_div,inv_pow,mul_assoc,mul_left_comm L_log] using
  a (Φ <| · * L_log) ⟨by fun_prop,fun _=>hΦb _,fun x h=>by
   simpa[K,add_mul,abs_mul,abs_of_pos hL,mul_assoc,mul_comm |h|] using
    hLip (x*L_log) (h*L_log)⟩
private lemma dQ {x y} (o : 0 ≤ y) {r} : r∈primesIoc x y↔r.Prime∧x< r∧r≤y:=by
 simp only[primesIoc,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff o,and_comm,
  and_left_comm]
private lemma eZ {m C a b K e} (hm : 0 < m) (hM : ∀ x, 2 ≤ x → ∃ d, |d| ≤ C / log x ^ 4 ∧
 mertensProd x = m / log x * (1 + d)) (hI : ∀ {x y}, 2 ≤ x → x < y → |(∑ q ∈ primesIoc x y, 1 / (q :
 ℝ)) - log (log y / log x)| ≤ 2 * C / log x ^ 4) (ha : 0 < a) (ab : a < b) (b1 : b < 1) (hK : 0 ≤ K)
 (he : 0 < e) : ∀ᶠ n:ℕ in atTop,bZ (primesIoc (↑n^a) (↑n^b)) (Set.Ioc a b) (log n) K e:=
 by
 classical
 set z:=min (a/8) (a*e/(4+4*K));set D:=1+2*(|C| / z);have g:z≤a/8 :=
  min_le_left ..;have o:0<z:=by positivity
 refine((eventually_gt_atTop 1).and (((tendsto_rpow_atTop ha).comp
  tendsto_natCast_atTop_atTop).eventually_ge_atTop (2+z⁻¹+exp D))).mono fun n ⟨j,k⟩ => ?_
 have i:(1:ℝ)<n:=Nat.one_lt_cast.2 j;have p:=zero_lt_one.trans i;have L:=log_pos i
 set X:=(n:ℝ)^a;set Y:=(n:ℝ)^b;let u Q:=b*(eulerFactor Q)⁻¹;change _≤X at k
 have w:2≤X:=by linarith[inv_pos.2 o,exp_pos D]
 have c:C≤2 * |C| := by linarith[le_abs_self C,abs_nonneg C]
 have Z {t y} (d:X≤y) (h:t≤2 * |C|):t/log y^4≤z:=by
  have l:=(le_log_iff_exp_le (by linarith)).2 (show exp D≤y by linarith[inv_pos.2 o])
  dsimp[D] at l;have r:1≤log y:=by linarith[div_nonneg (abs_nonneg C) o.le]
  exact(div_le_iff₀ (by positivity)).2 (h.trans <| ((div_le_iff₀' o).1 (by
   linarith[mul_div_assoc 2 |C| z])).trans <|
   kL (le_self_pow₀ r (by simp)) o.le)
 have M {x} (d:X≤x) (y:x≤Y) : |u (primesIoc x Y)-log x/log n| ≤ 3*z:=by
  have l:=log_pos (by linarith : 1<x);obtain⟨v,q,s⟩:=hM x (w.trans d)
  obtain⟨t,r,f⟩:=hM Y (w.trans (d.trans y))
  have E:u (primesIoc x Y)*mertensProd x=b*mertensProd Y:=by
   rw[mul_assoc,eq_comm,mertensProd,mertensProd,←prod_filter_mul_prod_filter_not (primesLe Y)
    (x < ·),eulerFactor,←prod_inv_distrib];simp_rw[inv_inv];congr 1
   exact congrArg₂ _ (prod_congr (by ext;simp[primesLe,primesIoc,and_assoc]) fun _ _=>rfl)
    (prod_congr (by ext;simp only[primesLe,mem_filter,mem_range,Nat.lt_succ_iff,not_lt,
     Nat.le_floor_iff (by linarith : 0≤x),Nat.le_floor_iff (by positivity : 0≤Y)];exact
     ⟨fun ⟨⟨_,h⟩,l⟩=>⟨l,h⟩,fun ⟨l,h⟩=>⟨⟨l.trans y,h⟩,l⟩⟩) fun _ _=>rfl)
  set R:=log x/log n;have U:u (primesIoc x Y)*(1+v)=R*(1+t):=by
   rw[s,f,log_rpow p] at E;dsimp[R];field_simp[(ha.trans ab).ne',hm.ne',l.ne',L.ne'] at *
   linarith
  have V:=abs_le.1 (q.trans (Z d c));have W:=abs_le.1 (r.trans (Z (d.trans y) c))
  have B:R≤1:=(div_le_one L).2 ((log_le_log (by linarith) y).trans
   (by rw[log_rpow p];nlinarith))
  exact abs_le.2 ⟨by nlinarith only[U,V.1,V.2,W.1,div_pos l L,B,g,ab,b1,o],
   by nlinarith only[U,V.1,W.2,div_pos l L,B,g,ab,b1,o]⟩
 have F Q:(∃x≥X,Q=primesIoc x Y)→0<u Q∧u Q≤b ∧
  bZ Q (Set.Ioc (u Q) b) (log n) K ((1+4*K)*z*∑q∈Q,(q:ℝ)⁻¹):=by
  induction Q using induction_on_min with
  | empty=>exact fun _=>by simpa[u,eulerFactor,ha.trans ab] using da le_rfl
  | insert q R h I =>
   rintro⟨x,d,E⟩;have P {t r} := @dQ t Y (by positivity) r
   obtain⟨r,l,y⟩:=P.1 (E▸mem_insert_self q R);have N:q∉R:=(h q · |>.false)
   have S:R=primesIoc q Y:=ext fun _=>by
    rw[P];exact⟨fun m=>let ⟨t,_,s⟩:=P.1 (E▸mem_insert_of_mem m)
     ⟨t,Nat.cast_lt.2 (h _ m),s⟩,fun ⟨t,f,s⟩ =>
     (mem_insert.1 (E.symm▸P.2 ⟨t,l.trans f,s⟩)).resolve_left (Nat.cast_lt.1 f).ne'⟩
   obtain⟨v,B,A⟩:=I ⟨q,d.trans l.le,S⟩
   have U:u (insert q R)=u R*(1-1/q):=by
    simp only[u,eulerFactor,prod_insert N,mul_inv,inv_inv];ring
   obtain⟨⟨f,t⟩,O⟩:=dR (L:=log n) r v (B.trans b1.le) U hK
   have s:=dk (Set.Ioc_disjoint_Ioc_of_le le_rfl) (disjoint_singleton_left.2 N) O A
   rw[singleton_union,Set.Ioc_union_Ioc_eq_Ioc t B] at s
   have H:=S▸M (d.trans l.le) y;have c:0≤(q:ℝ)⁻¹:=by positivity
   have Q:(q:ℝ)⁻¹≤z:=inv_le_of_inv_le₀ o (by linarith[exp_pos D])
   have J:max |u (insert q R)-log q/log n| |u R-log q/log n| ≤ 4*z:=max_le (by
    rw[U,mul_one_sub,one_div,sub_right_comm];refine(abs_sub ..).trans ?_
    rw[abs_of_nonneg (mul_nonneg v.le c)]
    linarith only[H,(mul_le_of_le_one_left c (B.trans b1.le)).trans Q]) (by linarith only[H,o])
   exact⟨f,t.trans B,s.1,s.2.1,fun G m=>(s.2.2 G m).trans <| by
    rw[sum_insert N,mul_add];exact add_le_add (by
     rw[sq];nlinarith only[kR Q c,
      kL J (mul_nonneg hK c)]) le_rfl⟩
 obtain⟨f,B,_,Q,A⟩:=F _ ⟨X,le_rfl,rfl⟩;have y:=rpow_lt_rpow_of_exponent_lt i ab
 have V:=(hI w y).trans (Z le_rfl (by linarith[le_abs_self C]))
 rw[log_rpow p,log_rpow p,mul_div_mul_right _ _ L.ne'] at V;simp_rw[one_div] at V
 exact⟨a6 ha b1.le,Q,fun G m=>((abs_sub_le ..).trans (add_le_add
  ((A G m).trans (kL ((show ∑q∈primesIoc X Y,(q:ℝ)⁻¹≤b/a by
   linarith only[le_of_abs_le V,
   log_le_sub_one_of_pos (div_pos (ha.trans ab) ha),g,ab,b1]).trans ((kD
   b1.le ha.le).trans_eq (one_div a))) (by positivity))) ((eY f ha B ab.le b1.le m.1 m.2.1).trans
   (kD (by simpa[X,log_rpow p,L.ne'] using M le_rfl y.le)
    ha.le)))).trans <| by
  rw[←div_eq_mul_inv,←add_div,div_le_iff₀ ha]
  linarith only[(le_div_iff₀ (by positivity)).1 (min_le_right _ _:z≤a*e/_)]⟩
open Classical in
private lemma c6 {m_c C_m} (hm_pos : 0 < m_c)
 (hmert : ∀ x, 2 ≤ x → ∃ η, |η| ≤ C_m / log x ^ 4 ∧ mertensProd x = m_c / log x * (1 + η))
 (hinv : ∀ {a b}, 2 ≤ a → a < b →
 |(∑ p ∈ primesIoc a b, 1 / (p : ℝ)) - log (log b / log a)| ≤ 2 * C_m / log a ^ 4)
 (T₀) (c d : ℕ → ℝ) (hcd : ∀ t < T₀, 0 < c t ∧ c t < d t ∧ d t < 1)
 (hord : ∀ t₁ < T₀, ∀ t₂ < T₀, t₁ < t₂ → d t₁ ≤ c t₂) {B η₀ ε : ℝ} (hB : 0 < B) (hη₀ : 0 < η₀)
 (hε : 0 < ε) {g_fn : ℝ → ℝ} {H_pm} (hH_m : Measurable H_pm) (hg_bd : ∀ x, 0 ≤ g_fn x ∧ g_fn x ≤ B)
 (hH_bd : ∀ x, 0 ≤ H_pm x ∧ H_pm x ≤ B) (hH_van : ∀ y, 1 ≤ y → H_pm y = 0)
 (h0 : H_pm 0 ≤ g_fn 0) (hcell : ∀ p ∈ Icc 1 ⌈4 / η₀⌉₊,
 ∀ x ∈ Set.Ioo (↑(p - 1) * (η₀ / 4)) (↑p * (η₀ / 4)),
 ∀ y ∈ Set.Ioo (↑(p - 1) * (η₀ / 4)) (↑p * (η₀ / 4)), H_pm y ≤ g_fn x) :
 let U:=⋃t∈range T₀,Set.Ioc (c t) (d t)
 let QN:=fun N':ℕ=>(range T₀).biUnion fun t=>primesIoc (↑N'^c t) (↑N'^d t)
 ∀ᶠ N' in atTop,a3 U H_pm-ε≤(eulerFactor (QN N'))⁻¹ *
  ∑' n:{m // IsInSemigroup (QN N') m},1 / ↑n.1*g_fn (log n.1/log N'):=by
 intro U Q;let g x:=g_fn x/B;let H x:=H_pm x/B;let P := ⌈4/η₀⌉₊;let s:=η₀/4
 have q {w:ℝ→ℝ} (h:∀x,0≤w x∧w x≤B) x:0≤w x/B∧w x/B≤1 :=
  ⟨div_nonneg (h x).1 hB.le,(div_le_one hB).2 (h x).2⟩
 have G:=q hg_bd;have b:=q hH_bd;have o:0< s:=by positivity
 let I (p:ℕ):=Set.Ioo (↑(p-1)*s) (p*s);have N:=nonempty_range_add_one (n:=P)
 let u (k p:ℕ) x:=if p=0 then H 0-k*x else
  min (sInf (g '' I p)) (k*min (x - ↑(p-1)*s) (p*s-x))
 let F k x:=min 1 (max 0 ((range (P+1)).sup' N (u k · x)))
 have f k x:0≤F k x∧F k x≤1:=⟨by simp[F],min_le_left ..⟩
 have L (k:ℕ):dg k (F k):=by
  have w (p:Bool) (y z:ℝ):LipschitzWith k fun x=>z+k*bif p then x-y else y-x :=
   .of_dist_le_mul fun _ _=>by
    cases p <;> [simp[dist_eq,←mul_sub,abs_sub_comm];simp[dist_eq,←mul_sub]]
  have l:LipschitzWith k (F k):=(show _=F k from funext fun x=>congrArg (min 1 ∘ max 0) <|
   apply_sup'_eq_sup'_comp (f:=u k) N (· x) fun _ _=>rfl)▸((sup'_induction
    (p:=(LipschitzWith k ·)) N (u k) (fun _ a _ e=>by simpa[Pi.sup_def] using a.max e)
    fun _ _=>by
     dsimp only[u];split_ifs
     · simpa[sub_eq_add_neg] using w false 0 (H 0)
     · simpa[mul_min_of_nonneg _ _ k.cast_nonneg] using
        ((w true _ 0).min (w false _ 0)).const_min _).const_max 0).const_min 1
  exact⟨l.continuous.measurable,f k,fun x h=>by simpa[dist_eq] using l.dist_le_mul (x+h) x⟩
 have A T (h:T≤T₀) {K e} (y:0≤K) (z:0<e):∀ᶠ n:ℕ in atTop,
  bZ ((range T).biUnion fun t=>primesIoc (↑n^c t) (n^d t))
   (⋃t∈range T,Set.Ioc (c t) (d t)) (log n) K e:=by
  induction T generalizing e with
  | zero=>exact .of_forall fun _=>by simpa using da z.le
  | succ T i =>
   obtain⟨p,q,r⟩:=hcd T h;have m {t} (w:t∈range T) :=
    let j:=mem_range.1 w;hord t (j.trans h) T h j
   refine((eventually_gt_atTop 1).and <| (eZ hm_pos hmert hinv p q r y (half_pos z)).and
    (i (by omega) (half_pos z))).mono fun n ⟨j,v,w⟩ => ?_
   simpa only[range_add_one,set_biUnion_insert,biUnion_insert,add_halves] using dk
    (Set.disjoint_iUnion₂_right.2 fun _ t=>(Set.Ioc_disjoint_Ioc_of_le (m t)).symm)
    ((disjoint_biUnion_right ..).2 fun _ t=>disjoint_right.2 fun _ l a =>
     (mem_filter.1 a).2.2.not_ge (((dQ (by positivity)).1 l).2.2.trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast j.le) (m t)))) v w
 obtain⟨_,V, -⟩:=(A T₀ le_rfl one_pos.le one_pos).exists;have M:Measurable H:=by fun_prop
 have e:=half_pos (div_pos hε hB)
 have D k:=b6 fun y=>⟨le_min (b y).1 (f k y).1,min_le_of_left_le (b y).2⟩
 obtain⟨k,C,K⟩:=((eventually_ge_atTop ((range T₀).sup fun t => ⌈1/c t⌉₊)).and
  ((aX V one_pos.le (fun k=>M.min (L k).1) M D (b6 b)
   ((Icc 1 P).image fun p:ℕ=>p*s) (fun _ h=>by
    rcases mem_image.1 h with ⟨_,w,rfl⟩;exact mul_pos (Nat.cast_pos.2 (mem_Icc.1 w).1) o)
   fun x h=>by
    have z {a} (p:0<a) q (l:q≤P) (j:∀ {k:ℕ},H x≤k*a→H x≤u k q x) :=
     tendsto_atTop_of_eventually_const (i₀ := ⌈1/a⌉₊) fun k w =>
      min_eq_left (b:=F k x) (le_min (b x).2 (le_max_of_le_right ((j <| (b x).2.trans <|
       (div_le_iff₀ p).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 w))).trans
       (le_sup' (u k · x) (mem_range_succ_iff.2 l)))))
    rcases lt_trichotomy x 0 with l | rfl | l
    · exact z (neg_pos.2 l) 0 P.zero_le fun j=>by dsimp[u];linarith[(b 0).1]
    · exact z one_pos 0 P.zero_le fun _=>by simp[u]
    by_cases q:P*s≤x
    · have := (div_le_iff₀' hη₀).1 (Nat.le_ceil (4/η₀))
      exact tendsto_const_nhds.congr fun k=>(min_eq_left <| by
       simpa[H,hH_van x (by dsimp[P,s] at q;linarith)] using (f k x).1).symm
    set r := ⌊x/s⌋₊;have p:=(Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ o).2 (not_le.1 q))
    have m:x∈I (r+1):=⟨Nat.add_sub_cancel r 1▸((le_div_iff₀ o).1
     (Nat.floor_le (by positivity))).lt_of_ne fun y=>if a:r=0 then by
       linarith[show ↑r*s=0 by simp[a]]
      else h (y▸mem_image_of_mem _ (mem_Icc.2 ⟨by omega,p.le⟩)),
     (div_lt_iff₀ o).1 (by simpa using Nat.lt_floor_add_one (x/s))⟩
    exact z (lt_min (sub_pos.2 m.1) (sub_pos.2 m.2)) (r+1) p fun j=>by
     simpa[u] using ⟨le_csInf ((Set.nonempty_of_mem m).image g) fun _ ⟨y,w,a⟩=>a ▸
      kD (hcell _ (mem_Icc.2 ⟨r.succ_pos,p⟩) y w x m) hB.le,
      by simpa using j⟩
   ).eventually (lt_mem_nhds (sub_lt_self _ e)))).exists
 refine((eventually_gt_atTop 1).and (A T₀ le_rfl k.cast_nonneg e)).mono fun n ⟨j,_,p,w⟩ => ?_
 let R (m:ℕ):=log m/log n
 rw[←div_le_div_iff_of_pos_right hB,sub_div,div_eq_inv_mul _ B,←aq V]
 simp_rw[←div_eq_inv_mul _ B,mul_div_assoc,←tsum_div_const,mul_div_assoc]
 refine(show a3 U H-_≤bJ (Q n) fun m=>F k (R m) by
  linarith only[K.le.trans (aK V (M.min (L k).1) (L k).1 one_pos.le (D k) (b6 (f k))
   fun _=>min_le_right ..),neg_le_of_abs_le (w _ (L k)),add_halves (ε/B)]).trans
  (kL ((cT p (F k ∘ R) fun _=>b6 (f k) _).tsum_le_tsum (fun a =>
   kL (min_le_of_right_le <| max_le (G _).1 <| sup'_le _ _ fun q _ => ?_)
    (by positivity)) (cT p (g ∘ R) fun _=>b6 G _)) (inv_nonneg.2 (aa p).le))
 dsimp only[u];split_ifs
 · rcases eq_or_ne a.1 1 with h | h;· simpa[R,h] using kD h0 hB.le
   obtain⟨t,r,l⟩:=mem_biUnion.1 (a.2.2 (Nat.mem_primeFactors.2
    ⟨Nat.minFac_prime h,a.1.minFac_dvd,a.2.1.ne'⟩))
   linarith only[(b 0).2,(G (R a.1)).1,((div_le_iff₀ (hcd t (mem_range.1 r)).1).1
    ((Nat.le_ceil _).trans (Nat.cast_le.2 ((le_sup (f:=(⌈1/c ·⌉₊)) r).trans C)))).trans
    (kL ((le_div_iff₀ (log_pos (Nat.one_lt_cast.2 j))).2 ((log_rpow
     (by positivity) _).symm.trans_le (log_le_log (by positivity) ((mem_filter.1 l).2.2.le.trans
      (Nat.cast_le.2 (Nat.minFac_le a.2.1)))))) k.cast_nonneg)]
 · exact if m:R a.1∈I q then min_le_of_left_le (csInf_le ⟨0,by rintro _ ⟨_, -,rfl⟩;exact
     (G _).1⟩ ⟨_,m,rfl⟩) else min_le_of_right_le ((mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg
    (by simp only[I,Set.mem_Ioo,not_and_or,not_lt] at m;rcases m with l | l <;>
     simp[l])).trans (G _).1)
end
section
open Finset Filter MeasureTheory
private noncomputable def aJ (δ : ℝ) (ψ : ℝ → ℝ) (σ w : ℝ) : ℝ:=
 sInf ((fun ξ=>stepVolterra δ ψ (w-ξ)) '' Set.Icc 0 σ)
section
open Real intervalIntegral
private lemma cG {a b : ℝ} {p} : p∈primesIoc a b↔p.Prime∧a<p∧(p:ℝ)≤b:=by
 simp only[primesIoc,mem_filter,mem_range,Nat.lt_succ_iff]
 exact⟨fun ⟨h,q,l⟩=>⟨q,l,(Nat.le_floor_iff' q.ne_zero).mp h⟩,
  fun ⟨q,l,r⟩=>⟨Nat.le_floor r,q,l⟩⟩
private lemma eS {H : ℕ} {z : ℕ → ℝ} (f : ∀ i < H, z i < z (i + 1)) (v : ℕ → ℝ) {i u}
 (k : i < H) (o : z i < u ∧ u ≤ z (i + 1)) : stepFun H z v u=v i:=by
 have d {a b} (h:a≤b) (g:b≤H):z a≤z b:=by
  induction h with | refl=>rfl | @step _ _ r=>exact(r (by omega)).trans (f _ (by omega)).le
 rw[stepFun,sum_eq_single i (fun _ j n=>if_neg fun m=>n.lt_or_gt.elim
  (fun g=>(m.2.trans (d g k.le)).not_gt o.1)
  fun g=>(o.2.trans (d g (mem_range.mp j).le)).not_gt m.1) (by simp[k]),if_pos o]
private lemma eV {Q : Finset ℕ} (f : ∀ p ∈ Q, p.Prime) {y : ℝ} (h : 0 < y) :
 ∑p∈Q,log p*semigroupCount Q (y/p)≤log y*semigroupCount Q y:=by
 refine((sum_le_sum fun p k=>let q:=f p k;kL (Nat.cast_le.mpr
   (card_le_card_of_injOn (t:=(semigroupLe Q y).filter (p ∣ ·)) (p * ·) (fun m o=>by
    simp only[semigroupLe,mem_coe,mem_filter,mem_Icc] at o ⊢
    exact⟨⟨⟨mul_pos q.pos o.1.1,Nat.le_floor (by
     push_cast;exact(le_div_iff₀' (mod_cast q.pos)).mp
      ((Nat.le_floor_iff' (by omega)).mp o.1.2))⟩,
     (Nat.primeFactors_mul q.ne_zero (Nat.ne_of_gt o.1.1)).symm ▸
      union_subset (by simp[q.primeFactors,k]) o.2⟩,dvd_mul_right ..⟩)
   fun _ _ _ _=>mul_left_cancel₀ q.ne_zero)) (log_nonneg (mod_cast q.pos))).trans_eq (by
   simp only[card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum,
    mul_boole];exact sum_comm)).trans
  ((sum_le_sum fun r o=>show _≤log y from ?_).trans_eq (by simp[semigroupCount,mul_comm]))
 obtain⟨⟨u,v⟩,g⟩:=(mem_filter.mp o).imp_left mem_Icc.mp
 rw[←sum_filter,(ext fun p=>⟨fun m=>let ⟨a,d⟩:=mem_filter.mp m
   Nat.mem_primeFactors.mpr ⟨f p a,d,by omega⟩,fun m =>
   mem_filter.mpr ⟨g m,(Nat.mem_primeFactors.mp m).2.1⟩⟩:Q.filter (· ∣ r)=r.primeFactors),
  ←log_prod fun _ m=>mod_cast (f _ (g m)).ne_zero,←Nat.cast_prod]
 exact log_le_log (mod_cast prod_pos fun _ m=>(f _ (g m)).pos)
  ((Nat.floor_le h.le).trans' (mod_cast (Nat.le_of_dvd u r.prod_primeFactors_dvd).trans v))
open Classical in
private lemma eX {δ t h : ℝ} (a : 0 < t) (b : t ≤ h / 8) {M H : ℕ} (d : 1 ≤ H) (y : ℕ → ℝ) :
 (((range M).filter fun s:ℕ=>¬∀j<2*H,h ≤ |δ+s*t-y j|).card:ℝ)*t+t ≤ 5*H*h:=by
 let q := ⌊2*h/t⌋₊ + 2;have f x:=(div_lt_iff₀ a).mp (Nat.lt_floor_add_one (x/t))
 let S j:=(range M).filter fun s:ℕ => |δ+s*t-y j| < h
 refine(add_le_add_left (kR (Nat.cast_le.mpr ((card_le_card
  (t:=(range (2*H)).biUnion S) fun s m=>by
   simp only[S,mem_filter,mem_biUnion,mem_range] at m ⊢
   exact not_not.mp fun o=>m.2 fun j k=>not_lt.mp fun r=>o ⟨j,k,m.1,r⟩).trans
  (card_biUnion_le_card_mul _ S q fun j _=>let p := ⌊(y j-δ-h)/t⌋₊
   (card_le_card (t:=Ico p (p+q)) fun _ m=>have := abs_lt.mp (mem_filter.mp m).2
    mem_Ico.mpr ⟨Nat.floor_le_of_le ((div_le_iff₀ a).mpr (by linarith)),Nat.cast_lt.mp
     (lt_of_mul_lt_mul_right (by push_cast[q];linarith[f (y j-δ-h),f (2*h)]) a.le)⟩
    ).trans (by simp)))) a.le) t).trans ?_
 push_cast[card_range,mul_assoc]
 linarith[b,le_mul_of_one_le_left (by linarith : 0≤h) (mod_cast d:(1:ℝ)≤H),
  kL (by
   push_cast[q]
   linarith[(le_div_iff₀ a).mp (Nat.floor_le (div_nonneg (by linarith : 0≤2*h) a.le))] :
   (q:ℝ)*t≤9/4*h) H.cast_nonneg]
private lemma eT {X h δ u v J : ℝ} (p : 0 < X) (o : 0 < h) (d : 0 < δ) (l : h ≤ δ)
 (r : δ ≤ 1) (b : 4 * δ ≤ log X * h ^ 2) (a : -(log X)⁻¹ ≤ log X * u) (e : h / 2 ≤ v)
 (i : 0 ≤ J) (j : J ≤ 1) : J-h/δ≤J*(1-(log X)⁻¹)*(X^u-X^(-v)):=by
 set L:=log X with k;have : 0<L:=by nlinarith
 let y:=(h*L)⁻¹;have : L⁻¹≤y:=inv_anti₀ (by positivity) (by nlinarith)
 have : 1-y≤X^u:=by rw[rpow_def_of_pos p,←k];linarith[add_one_le_exp (L*u)]
 have : X^(-v)≤2*y:=by
  rw[rpow_def_of_pos p,←k,mul_neg,exp_neg,←div_eq_mul_inv,←inv_div]
  exact inv_anti₀ (by positivity) (by nlinarith[add_one_le_exp (L*v)])
 have : 4*y≤h/δ:=by rw[←div_eq_mul_inv,div_le_div_iff₀ (by positivity) d];nlinarith
 nlinarith[div_nonneg o.le d.le,(by nlinarith[sq_nonneg y,(div_le_one d).mpr l] :
  1-h/δ≤(1-L⁻¹)*(X^u-X^(-v)))]
open Classical in
private lemma bO {C_pnt : ℝ} (hCp : 1 ≤ C_pnt)
 (hpnt : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ C_pnt * x / (log x) ^ 4)
 (hlogp : ∀ {a b : ℝ}, 2 ≤ a → a < b →
 |(∑ p ∈ primesIoc a b, log (p : ℝ) / (p : ℝ)) - log (b / a)| ≤ 4 * C_pnt / (log a) ^ 3)
 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) {H : ℕ} (hH : 1 ≤ H)
 {z val : ℕ → ℝ} (hz0 : z 0 = δ) (hzH : z H = 1) (hz_lt : ∀ i < H, z i < z (i + 1))
 (hval : ∀ i < H, 0 ≤ val i ∧ val i ≤ 1) (hV_all : ∀ vfn : ℕ → ℝ, (∀ i < H, 0 ≤ vfn i ∧ vfn i ≤ 1) →
 (∀ v, δ < v → v ≤ 1 → stepVolterra δ (stepFun H z vfn) v =
 (stepFun H z vfn v + if v ≤ 2 * δ then 0 else ∫ u in Set.Ioc δ (v - δ),
 stepFun H z vfn u * stepVolterra δ (stepFun H z vfn) (v - u)) / v) ∧
 (∀ v, (0 ≤ stepVolterra δ (stepFun H z vfn) v ∧ stepVolterra δ (stepFun H z vfn) v ≤ 1 / δ) ∧
 ((v ≤ δ ∨ 1 < v) → stepVolterra δ (stepFun H z vfn) v = 0)) ∧
 Measurable (stepVolterra δ (stepFun H z vfn)) ∧ (∀ v w, δ < v → v < w → w ≤ 1 →
 |(if w ≤ 2 * δ then (0 : ℝ) else ∫ u in Set.Ioc δ (w - δ),
 stepFun H z vfn u * stepVolterra δ (stepFun H z vfn) (w - u)) -
 (if v ≤ 2 * δ then (0 : ℝ) else ∫ u in Set.Ioc δ (v - δ),
 stepFun H z vfn u * stepVolterra δ (stepFun H z vfn) (v - u))| ≤ ((H : ℝ) + 2) / δ * (w - v)) ∧
 (∀ i < H, ∀ v w, z i < v → v ≤ w → w ≤ z (i + 1) →
 |stepVolterra δ (stepFun H z vfn) w - stepVolterra δ (stepFun H z vfn) v| ≤
 ((H : ℝ) + 3) / δ ^ 2 * (w - v))) {ε₁ η₁ : ℝ} (hε₁ : 0 < ε₁) (hη₁ : 0 < η₁) :
 ∃(σ₀:ℝ) (PA3 PB3:ℕ→Finset ℕ),0<σ₀∧σ₀≤η₁ ∧ ∀ᶠ N':ℕ in atTop,Disjoint (PA3 N') (PB3 N') ∧
 PA3 N'∪PB3 N'=primesIoc ((N':ℝ)^δ) (N':ℝ) ∧ (∀w∈Set.Icc (0:ℝ) 1,aJ δ (stepFun H z val) σ₀ w-ε₁ ≤
 log (N':ℝ)/(N':ℝ)^w*semigroupCount (PA3 N') ((N':ℝ)^w)) ∧
 (∀w∈Set.Icc (0:ℝ) 1,aJ δ (stepFun H z (fun i=>1-val i)) σ₀ w-ε₁ ≤
 log (N':ℝ)/(N':ℝ)^w*semigroupCount (PB3 N') ((N':ℝ)^w)):=by
 have _:=hpnt 2;let sf:=stepFun H z;let sc:=semigroupCount
 have ix {u} (o:δ<u∧u≤1):∃i<H,z i<u∧u≤z (i+1):=by
  suffices ∀n,u≤z n→∃i<n,z i<u∧u≤z (i+1) from this H (hzH.symm▸o.2)
  exact Nat.rec (by simp[hz0,o.1.not_ge]) fun k r m=>if p:u≤z k
   then (r p).imp fun _ q=>⟨Nat.lt_succ_of_lt q.1,q.2⟩ else ⟨k,k.lt_succ_self,not_le.mp p,m⟩
 let pv:=eS hz_lt;have pb {v} (o:∀i<H,0≤v i∧v i≤1) u:0≤ sf v u∧sf v u≤1 :=
  if r:∃i<H,z i<u∧u≤z (i+1) then let ⟨_,i,m⟩:=r;by simp[sf,pv v i m,o _ i]
  else by simp[sf,stepFun,sum_eq_zero fun _ i=>if_neg (r ⟨_,mem_range.mp i, ·⟩)]
 have lp {p:ℕ} (q:p.Prime):0≤log p:=log_nonneg (mod_cast q.pos)
 let K:=2*(H+3:ℝ)/δ^2;let A:=(6*H+5:ℝ)/δ+2*K;let R := ⌈1/δ⌉₊
 let c:ℕ→ℝ:=Nat.rec 0 fun _ r=>(r+A)/δ
 have cn m:0≤ c m:=Nat.rec le_rfl (fun _ _=>div_nonneg (by positivity) hδ0.le) m
 have := cn R;let h:=min (min η₁ (δ/4)) (ε₁/(c R+1));have hh:0<h:=by positivity
 have d:h≤δ/4:=min_le_of_left_le (min_le_right ..)
 have he:c R*h≤ε₁:=by linarith[(le_div_iff₀ (by positivity)).mp (min_le_right .. : h≤_)]
 let α (N:ℕ) x:=δ+x*(log (N:ℝ)^2)⁻¹
 let I (N:ℕ) l r:=primesIoc ((N:ℝ)^α N l) ((N:ℝ)^α N r)
 let Y (d:Bool) N (s:ℕ):=let u:=sf val (α N (s+1:ℕ))
  I N (s+if d then 0 else u) (s+if d then u else 1)
 let O (N:ℕ):=primesIoc ((N:ℝ)^δ) N;let D N:=(O N).filter (∃s, · ∈ Y true N s)
 let U (b:Bool) N:=if b then D N else O N \ D N
 refine⟨h,D,U false,hh,min_le_of_left_le (min_le_left ..), ?_⟩;clear_value h
 let E:=Set.Icc 0 h;let vf (b:Bool) i:=if b then val i else 1-val i
 have il {q:ℝ→ℝ} (o:∀x,0≤q x) {w y} (m:y∈E):=csInf_le
  ⟨0,Set.forall_mem_image.mpr fun _ _=>o _⟩ (Set.mem_image_of_mem (fun x=>q (w-x)) m)
 have li {q:ℝ→ℝ} {r} (o:∀y∈E,r≤q y):=le_csInf ((Set.nonempty_Icc.mpr hh.le).image q)
  (Set.forall_mem_image.mpr o)
 have go b (k:ℕ):∀ᶠ N:ℕ in atTop,∀w,0≤w→ w≤1→ w≤k*δ →
   aJ δ (sf (vf b)) h w-c k*h≤log N/(N:ℝ)^w*sc (U b N) ((N:ℝ)^w):=by
  have hv i (o:i<H):0≤vf b i∧vf b i≤1:=by cases b <;> simp[vf,hval i o]
  obtain⟨ve,vb,vm,vc,vl⟩:=hV_all _ hv;let P:=sf (vf b);let V:=stepVolterra δ P
  have bp:=pb hv;have p0 x:=(bp x).1;have v0 x:=(vb x).1.1
  have fg (d:Bool) u:0≤(if d then 0 else sf val u)∧(if d then sf val u else 1)≤1 :=
   by cases d <;> simp[pb hval u]
  have bw {N:ℕ} {w} m (o:1≤N) (d:w≤δ+h) :
    aJ δ P h w-c m*h≤log N/(N:ℝ)^w*sc (U b N) ((N:ℝ)^w) :=
   ((sub_le_self _ (mul_nonneg (cn m) hh.le)).trans ((il v0 ⟨hh.le,le_rfl⟩).trans_eq
    ((vb _).2 (.inl (by linarith))))).trans
    (mul_nonneg (div_nonneg (log_nonneg (mod_cast o)) (by positivity)) (Nat.cast_nonneg _))
  induction k with
  | zero=>exact(eventually_ge_atTop 1).mono fun _ o _ _ _ m=>bw 0 o (by simp at m;linarith)
  | succ k ih =>
   let C:=c k;have cs:C+A=c (k+1)*δ:=(div_mul_cancel₀ _ hδ0.ne').symm
   refine((eventually_gt_atTop 1).and (((tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop
     (max (16/h^2) (4*C_pnt/(δ^3*h)))).and ih)).mono fun N ⟨hN,hB,hi⟩ w w0 w1 wk => ?_
   by_cases wl:w≤k*δ∨w≤δ+h
   · exact wl.elim (fun o=>(sub_le_sub_left (by gcongr;nlinarith only[cs,cn (k+1),hδ1,
      (by positivity : 0<A)]) _).trans (hi w w0 w1 o)) (bw (k+1) hN.le)
   have wd:=not_le.mp (not_or.mp wl).2;have wp:0<w:=by linarith only[wd,hδ0,hh]
   have N1:(1:ℝ)<N:=mod_cast hN;let X:ℝ:=N;have Z:=one_pos.trans N1
   dsimp at hB;set L:=log X with hL;have R:0<L:=log_pos N1
   have W:=rpow_pos_of_pos Z w;let Q:=U b N;let S:=sc Q
   rw[max_le_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)] at hB
   have Lh:16≤L*h:=by nlinarith only[hB.1,mul_pos R hh,d,hδ1]
   have dL:1≤L*δ:=by nlinarith only[Lh,d,R]
   let t:=(L^2)⁻¹;have tp:0<t:=by positivity
   have tl:t*L=L⁻¹:=by dsimp[t];field_simp
   let a (s:ℕ):=δ+s*t;have a0 s:δ≤a s:=le_add_of_nonneg_right (by positivity)
   have a1 s:a (s+1)=a s+t:=by dsimp[a];push_cast;ring
   have ap s:δ<a (s+1):=lt_add_of_pos_right _ (by positivity)
   have ag {s r} (o:s≤ r):a s≤a r:=by dsimp[a];gcongr
   have t8:t≤h/8:=(inv_le_iff_one_le_mul₀' (by positivity)).mpr
    (by nlinarith only[Lh,d,hδ1,R])
   have rp {x y} (o:x≤y):=rpow_le_rpow_of_exponent_le N1.le o
   have fl x (o:δ≤x):x-t<a ⌊(x-δ)/t⌋₊ ∧ a ⌊(x-δ)/t⌋₊ ≤ x :=
    ⟨by linarith[(div_lt_iff₀ tp).mp (Nat.lt_floor_add_one ((x-δ)/t))],
     by linarith[(le_div_iff₀ tp).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr o) tp.le))]⟩
   have dj {d q s r p} (o:(d,s)≠(q,r)):p∈Y d N s→ p∈Y q N r→False:=by
    have m {u v y z} (o:v≤y) (x:p∈I N u v) (y:p∈I N y z):=((cG.mp x).2.2.trans
     (rp (by dsimp[α];gcongr))).not_gt (cG.mp y).2.1
    have f {d q s r} (l:s< r) (x:p∈Y d N s) (y:p∈Y q N r):=by
     refine m ?_ x y
     linarith[(fg d (a (s+1))).2,(fg q (a (r+1))).1,(mod_cast l:(s:ℝ)+1≤ r)]
    rcases lt_trichotomy s r with l | rfl | l
    · exact f l
    · cases d <;> cases q <;> intro x y;exacts [o rfl,m le_rfl y x,m le_rfl x y,o rfl]
    · exact fun x y=>f l y x
   let B:=Y b N;have bi {s p} (m:p∈B s):p.Prime∧X^a s<p∧(p:ℝ)≤X^a (s+1) :=
    let ⟨q,l,r⟩:=cG.mp m;let ⟨l0,r1⟩:=fg b (a (s+1))
    ⟨q,(rp (by dsimp[a,α];rw[←hL];gcongr;linarith)).trans_lt l,
     r.trans (rp (by dsimp[a,α];rw[←hL];nth_rw 2 [Nat.cast_succ];gcongr))⟩
   let T (q:ℕ):=log q*S (X^w/q);let rs s:=t*(h/δ)+(∑q∈B s,T q)/X^w
   have nn s:0≤ rs s:=add_nonneg (by positivity) (div_nonneg
    (sum_nonneg fun _ m=>mul_nonneg (lp (bi m).1) (Nat.cast_nonneg _)) W.le)
   have bl {s r} (hs:a (s+1)≤1) (hc:0≤ r) (cb:r/L≤1/δ)
     (hq:∀q∈B s,r*X^w/L/q≤S (X^w/q)):P (a (s+1))*t*r≤ rs s:=by
    let v:=sf val (a (s+1));let u:=if b then 0 else v;let y:=if b then v else 1
    have f:(y-u)*L⁻¹-h*t≤∑p∈B s,log p/p:=if o:u<y then by
     let x q:=α N (s+q);have : 0≤u:=(fg b _).1
     have d0:δ≤x u:=le_add_of_nonneg_right (by positivity)
     have q:=(abs_le.mp (hlogp (a:=X^x u) (b:=X^x y) (by
      rw[rpow_def_of_pos Z,←hL];nlinarith only[add_one_le_exp (L*x u),d0,dL,R])
      (rpow_lt_rpow_of_exponent_lt N1 (by dsimp[x,α];gcongr)))).1
     rw[log_div (by positivity) (by positivity),log_rpow Z,log_rpow Z,←hL,
      (by dsimp[x,α,t];rw[←hL];ring : x y*L-x u*L=(y-u)*(t*L)),tl] at q
     linarith[((div_le_iff₀ (by positivity)).mpr (hB.2.trans_eq
      (by rw[mul_pow];dsimp[t];field_simp)):4*C_pnt/(δ*L)^3≤h*t),
      (by gcongr : 4*C_pnt/(x u*L)^3≤4*C_pnt/(δ*L)^3)]
    else (sum_nonneg fun _ m=>div_nonneg (lp (bi m).1) (by positivity)).trans'
     (by nlinarith only[not_lt.mp o,inv_nonneg.mpr R.le,mul_pos hh tp])
    rw[show P (a (s+1))=y-u from let ⟨_,i,m⟩:=ix ⟨ap s,hs⟩;by
     cases b <;> simp[u,y,v,P,sf,vf,pv _ i m]]
    suffices((y-u)*t-h*t/L)*r≤(∑q∈B s,T q)/X^w by
     rw[sub_mul,(by ring : h*t/L*r=h*t*(r/L))] at this
     linarith[kL cb (mul_pos hh tp).le,
      (by ring : h*t*(1/δ)=t*(h/δ))]
    rw[le_div_iff₀ W]
    refine((kR f (by positivity : 0≤ r*X^w/L)).trans_eq'
     (by rw[←tl];field_simp;rfl)).trans ((sum_mul ..).trans_le (sum_le_sum fun q m =>
     (kL (hq q m) (lp (bi m).1)).trans_eq' (by ring)))
   set J:=sInf ((fun y=>P (w-y)) '' E);have J0:0≤J:=li fun _ _=>p0 _
   have qs:=fl (w-h) (le_sub_iff_add_le.mpr wd.le);have qn:=fl w (by linarith only[wd,hh])
   set j := ⌊(w-h-δ)/t⌋₊;set n := ⌊(w-δ)/t⌋₊;set M := ⌊(w-δ-δ)/t⌋₊
   let l:=j+1;have Mu:M≤l:=(Nat.floor_mono (by gcongr;linarith only[d,hδ0])).trans j.le_succ
   clear_value j n;have sn:l≤n:=Nat.cast_le.mp
    (le_of_mul_le_mul_right (show (l:ℝ)*t≤n*t by
     dsimp[a] at qs qn;push_cast[l];linarith only[qs.2,qn.1,t8,hh]) tp)
   have g1:J-h/δ≤∑s∈Ico l n,rs s:=by
    have e0:=(le_div_iff₀ (exp_pos L⁻¹)).mp
     (by rw[one_div,←exp_neg];linarith[add_one_le_exp (-L⁻¹)]:1-L⁻¹≤1/_)
    let r j:=X^(a j-w)
    have sm:=sum_le_sum (s:=Ico l n) fun s m=>show J*(1-L⁻¹)*(r (s+1)-r s)≤_ by
     have y:a (s+1)≤w:=(ag (s:=s+1) (mem_Ico.mp m).2).trans qn.2
     have i:J≤P (a (s+1)):=sub_sub_cancel w (a (s+1)) ▸
      il p0 (w:=w) ⟨sub_nonneg.mpr y,by linarith only[ag (mem_Ico.mp m).1,a1 j,a1 s,qs.1,tp]⟩
     refine le_trans ?_ (bl (y.trans w1) (r:=L*r s) (by positivity) (by
      rw[mul_div_cancel_left₀ _ R.ne'];exact(rpow_zero X▸rp (x:=a s-w)
       (by linarith[a1 s])).trans ((one_le_div hδ0).mpr (by linarith only[hδ1]))) fun q mq => ?_)
     · have p:0≤ r s:=by positivity
       dsimp[r];nth_rw 1 [a1];rw[add_sub_right_comm,rpow_add Z,rpow_def_of_pos Z t,←hL,
        mul_comm L t,←mul_assoc _ L,mul_assoc (P _),tl];nlinarith only[e0,mul_nonneg J0 p,
        kR i (by positivity : 0≤L⁻¹*r s)]
     obtain⟨pr,ql,qr⟩:=bi mq;have p:(0:ℝ)<q:=mod_cast pr.pos;dsimp[r]
     rw[mul_assoc,mul_div_cancel_left₀ _ R.ne',rpow_sub Z,div_mul_cancel₀ _ W.ne']
     exact((div_le_one p).mpr ql.le).trans (Nat.one_le_cast.mpr (card_pos.mpr
      ⟨1,by simpa[semigroupLe] using (one_le_div p).mpr (qr.trans (rp y))⟩))
    rw[←mul_sum,sum_Ico_eq_sub _ sn,sum_range_sub r,sum_range_sub r,
     sub_sub_sub_cancel_right] at sm;dsimp[r] at sm;rw[←neg_sub w (a l)] at sm
    exact(eT Z hh hδ0 (by linarith) (by linarith) (by linarith)
     (by rw[←hL,←tl];nlinarith only[qn.1,R]) (by linarith[qs.2,a1 j,t8]) J0
     ((il p0 ⟨le_rfl,hh.le⟩).trans (bp _).2)).trans sm
   let F x:=if x≤2*δ then 0 else ∫u in Set.Ioc δ (x-δ),P u*V (x-u)
   have g2:F w-(C+5*H/δ+2*K)*h≤∑s∈range M,rs s:=by
    have := cn k;let x:=(C+2*K)*h;have p:0≤x:=by positivity
    by_cases o:w≤2*δ
    · simpa[F,o] using (neg_nonpos.mpr (by positivity)).trans (sum_nonneg fun _ _=>nn _)
    have q:_<a M∧a M≤_:=fl (w-δ) (by linarith only[o]);clear_value M;dsimp[F];rw[if_neg o]
    let y j:=(if j<H then z j else w-z (j-H))-h
    let gp (s:ℕ):=∀j<2*H,h ≤ |a s-y j|;have f:=eX (δ:=δ) (M:=M) tp t8 hH y
    let G u:=P u*V (w-u);have I s:a s≤a (s+1):=by linarith only[a1 s,tp]
    have E u:=(mul_le_of_le_one_left (v0 (w-u)) (bp u).2).trans (vb _).1.2
    have g {x y}:IntegrableOn G (Set.Ioc x y) :=
     (integrableOn_const measure_Ioc_lt_top.ne).mono' ((measurable_sum _ fun _ _ =>
      measurable_const.piecewise measurableSet_Ioc measurable_const).mul
      (vm.comp (measurable_id.const_sub _))).aestronglyMeasurable
      (.of_forall fun u=>(norm_of_nonneg (mul_nonneg (p0 u) (v0 _))).trans_le (E u))
    have D {x y r} (o:x≤y) (hc:∀u∈Set.Ioc x y,G u≤ r):(∫u in x..y,G u) ≤
      (y-x)*r:=by simpa[integral_of_le o,volume_real_Ioc_of_le o] using
     setIntegral_mono_on g (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc hc
    have k:=sum_le_sum (s:=range M) fun s hs=>show (∫u in a s..a (s+1),G u) ≤
      t*x+(if ¬gp s then t/δ else 0)+rs s by
     by_cases o:gp s
     · rw[if_neg (not_not.mpr o),add_zero]
       have sw:a (s+1)≤w-δ:=(ag (s:=s+1) (mem_range.mp hs)).trans q.2
       let v:=w-a s;obtain⟨i,e,l0,l2⟩:=ix ⟨ap s,by linarith only[sw,w1,hδ0]⟩
       obtain⟨j,jH,j0,j2⟩:=ix (u:=v) ⟨by linarith only[sw,a1 s,tp],by linarith only[w1,a0 s,hδ0]⟩
       have l1:z i≤a s:=not_lt.mp fun u=>(o i (by omega)).not_gt (by
        dsimp[y];rw[if_pos e,abs_lt];constructor <;> linarith only[u,l0,a1 s,t8,hh])
       have : z j+2*h≤v:=not_lt.mp fun u=>(o (H+j) (by omega)).not_gt (by
        dsimp[y];rw[if_neg (by omega),add_tsub_cancel_left,abs_lt]
        constructor <;> linarith only[u,j0,hh])
       let m:=max 0 (V v-(C+K)*h)
       have lv x (l:v-2*h<x) (r:x≤v) : |V v-V x| ≤ K*h:=(vl j jH _ _
        (by linarith only[this,l]) r j2).trans
        ((show _≤_*(2*h) by gcongr;linarith only[l]).trans_eq (by ring))
       refine((D (I s) (r:=vf b i*m+x) fun u o => ?_).trans_eq
        (by rw[a1];ring : _=t*x+vf b i*t*m)).trans (add_le_add_right ?_ (t*x))
       · dsimp[G,P,sf];rw[pv (vf b) e ⟨l1.trans_lt o.1,o.2.trans l2⟩]
         nlinarith only[hv i e,p,le_max_right 0 (V v-(C+K)*h),
          (abs_le.mp (lv (w-u) (by linarith[o.2,a1 s]) (by linarith[o.1]))).1]
       rw[←pv (vf b) e ⟨l0,l2⟩];refine bl (by linarith only[sw,w1,hδ0]) (le_max_left ..)
        ((div_le_self
        (le_max_left ..) (by nlinarith only[dL,hδ1,R])).trans (max_le (by positivity)
         ((sub_le_self _ (by positivity)).trans (vb _).1.2))) fun q hq => ?_
       obtain⟨pr,ql,qr⟩:=bi hq;let u:=log q/L;have q0:(0:ℝ)<q:=mod_cast pr.pos
       have r:X^u=q:=by rw[rpow_def_of_pos Z,←hL,mul_div_cancel₀ _ R.ne',exp_log q0]
       rw[←r,rpow_lt_rpow_left_iff N1] at ql;rw[←r,rpow_le_rpow_left_iff N1] at qr
       have o:=hi (w-u) (by linarith) (by linarith[a0 s]) (by push_cast at wk;linarith[a0 s])
       rw[rpow_sub Z,r,div_div_eq_mul_div,div_mul_eq_mul_div] at o
       have : V v-K*h≤aJ δ P h (w-u):=li fun x m=>by
        linarith[(abs_le.mp (lv (w-u-x) (by linarith[m.2,a1 s]) (by linarith[m.1]))).2]
       rw[div_div,div_le_iff₀' (by positivity),←le_div_iff₀ W]
       exact max_le (div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) W.le)
        (o.trans' (by linarith))
     · rw[if_pos o];linarith[(D (I s) fun _ _=>E _).trans_eq
        (by rw[a1,add_sub_cancel_left,mul_one_div]),nn s,mul_nonneg tp.le p]
    rw[sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_filter,
     sum_const,nsmul_eq_mul,←mul_assoc] at k
    rw[←integral_of_le (by linarith only[o])];nth_rw 1 [(by simp[a]:δ=a 0)]
    rw[←integral_add_adjacent_intervals (b:=a M) ⟨g,g⟩ ⟨g,g⟩,
     ←sum_integral_adjacent_intervals fun _ _=>⟨g,g⟩]
    rw[←div_le_div_iff_of_pos_right hδ0,add_div,mul_div_assoc,mul_div_right_comm] at f
    linarith[k,f,mul_le_of_le_one_left p (by linarith only[q.2,w1,hδ0]:(M:ℝ)*t≤1),(D q.2 fun _ _ =>
     E _).trans (by rw[mul_one_div];gcongr;linarith only[q.1]:_≤t/δ)]
   have qp {p} (m:p∈Q):p.Prime :=
    (cG.mp (by cases b;exacts [sdiff_subset m,filter_subset _ _ m])).1
   have f:(∑s∈range n,∑q∈B s,T q)≤w*L*S (X^w):=by
    rw[←sum_biUnion fun _ _ _ _ o=>disjoint_left.mpr fun _=>dj (by simp[o])]
    refine(sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun s hs p mp => ?_)
     fun _ m _=>mul_nonneg (lp (qp m)) (Nat.cast_nonneg _)).trans
     ((eV (fun _=>qp) W).trans_eq (by rw[log_rpow Z]))
    obtain⟨pr,ql,qr⟩:=bi mp;have o:p∈O N:=cG.mpr ⟨pr,(rp (a0 s)).trans_lt ql,
     qr.trans ((rp (by linarith only[ag (s:=s+1) (mem_range.mp hs),
      qn.2,w1])).trans_eq (rpow_one X))⟩
    cases b;exacts [by simpa[Q,U,D,o] using fun _=>dj (by simp) mp,
     mem_filter.mpr ⟨o,s,mp⟩]
   have z:w*aJ δ P h w-(H+2)/δ*h-h/δ-F w≤J:=li fun y ⟨o1,o2⟩=>by
    have wy:δ<w-y:=lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (add_le_add_right o2 δ) wd)
    have : F (w-y)≤F w+(H+2)/δ*h:=sub_le_iff_le_add'.mp (o1.eq_or_lt.elim
     (fun e=>by rw[←e,sub_zero,sub_self];positivity) fun oy=>(neg_sub (F w) _▸neg_le.mp
      (abs_le.mp (vc _ _ wy (sub_lt_self w oy) w1)).1).trans (by rw[sub_sub_cancel];gcongr))
    have v:=(eq_div_iff (hδ0.trans wy).ne').mp (ve _ wy ((sub_le_self w o1).trans w1))
    rw[mul_sub,mul_comm _ w,mul_comm _ y] at v;iterate 3 rw[sub_le_iff_le_add]
    exact(((kL (il v0 ⟨o1,o2⟩) wp.le).trans_eq
     (eq_add_of_sub_eq v)).trans (add_le_add (add_le_add_right this (P (w-y)))
     ((mul_le_mul o2 (vb _).1.2 (v0 _) hh.le).trans_eq (mul_one_div h δ)))).trans_eq (by ring)
   have sm:=(add_le_add g1 g2).trans ((sum_union (disjoint_left.mpr fun _ x y =>
     (mem_range.mp y).not_ge (Mu.trans (mem_Ico.mp x).1))).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg (union_subset (fun _ m=>mem_range.mpr (mem_Ico.mp m).2)
     (range_mono (Mu.trans sn))) fun _ _ _=>nn _))
   rw[sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_assoc,←sum_div] at sm
   rw[←div_le_div_iff_of_pos_right W,mul_assoc,mul_div_assoc,mul_div_right_comm L] at f
   have e1:=mul_le_of_le_one_left (div_nonneg hh.le hδ0.le)
     (by linarith only[qn.2,w1,hδ0] : (n:ℝ)*t≤1)
   have e2:3*(h/δ)+(C+5*H/δ+2*K)*h+(H+2)/δ*h=(C+A)*h:=by ring
   have e3:(C+A)*h≤w*(c (k+1)*h) :=
    by nlinarith only[cs,mul_nonneg (cn (k+1)) hh.le,wd,hh]
   rw[←mul_le_mul_iff_of_pos_left wp,mul_sub];linarith only[sm,f,z,e1,e2,e3]
 have q b:=(go b R).mono fun _ p w (m:w∈Set.Icc 0 1)=>(sub_le_sub_left he _).trans
  (p w m.1 m.2 (m.2.trans ((div_le_iff₀ hδ0).mp (Nat.le_ceil _))))
 exact((q true).and (q false)).mono fun _ o =>
  ⟨disjoint_sdiff,union_sdiff_of_subset (filter_subset _ _),o⟩
end
end
section
open Finset Real MeasureTheory
private noncomputable def bB (Q : Finset ℕ) (g : ℕ → ℝ) : ℝ:=
 (eulerFactor Q)⁻¹*∑' a:{n // IsInSemigroup Q n},1/(a.1:ℝ)*g a.1
private lemma fQ {Q : Finset ℕ} {X : ℝ} {f : ℕ → ℝ}
 (hv : ∀ a : {n // IsInSemigroup Q n}, X < a.1 → f a.1 = 0) :
 (∑' a:{n // IsInSemigroup Q n},f a.1)=∑n∈semigroupLe Q X,f n:=by
 classical
 rw[←tsum_subtype_eq_of_support_subset (f:=fun a:{n // IsInSemigroup Q n}=>f a.1)
  (s:={a | a.1∈semigroupLe Q X}) fun a h =>
  mem_filter.mpr ⟨mem_Icc.mpr ⟨a.2.1,Nat.le_floor (le_of_not_gt fun g=>h (hv a g))⟩,a.2.2⟩,
  ←Finset.tsum_subtype]
 exact Equiv.tsum_eq
  ⟨fun x:{a:{n // IsInSemigroup Q n} // a.1∈semigroupLe Q X}=>⟨x.1.1,x.2⟩,
   fun y:{n // n∈semigroupLe Q X}=>⟨⟨y.1,
  (mem_Icc.mp (mem_filter.mp y.2).1).1,(mem_filter.mp y.2).2⟩,y.2⟩,fun _=>rfl,fun _=>rfl⟩
  fun y:{n // n∈semigroupLe Q X}=>f y.1
private lemma cY {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q) {g : ℕ → ℝ}
 (hg : ∀ n, 0 ≤ g n ∧ g n ≤ 1) : (Summable fun b:{n // IsInSemigroup Q n} =>
 1/(b.1:ℝ)*g b.1)∧0≤bB Q g∧bB Q g≤1:=by
 obtain⟨s0,t0⟩:=ah hQ;have e0:=inv_nonneg.mpr (aa hQ).le
 have p (b:{n // IsInSemigroup Q n}):0≤1/(b.1:ℝ):=by positivity
 have hs:=s0.of_nonneg_of_le (fun b=>mul_nonneg (p b) (hg b).1)
  fun b=>mul_le_of_le_one_right (p b) (hg b).2
 exact⟨hs,mul_nonneg e0 (tsum_nonneg fun b=>mul_nonneg (by positivity) (hg b).1),
  (kL (hs.tsum_le_tsum (fun b=>mul_le_of_le_one_right (p b) (hg b).2)
   s0) e0).trans_eq (t0.symm▸inv_mul_cancel₀ (aa hQ).ne')⟩
private lemma eR {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q) {G : ℕ → ℝ → ℝ}
 (hm : ∀ n, Measurable (G n)) (hb : ∀ n y, 0 ≤ G n y ∧ G n y ≤ 1) :
 Measurable fun y=>bB Q (G · y):=by
 classical
 refine(measurable_of_tendsto_metrizable (f:=fun k y =>
  ∑n∈range k,if IsInSemigroup Q n then 1/(n:ℝ)*G n y else 0)
  (fun _=>Finset.measurable_sum _ fun n _=>by split_ifs <;> [exact(hm n).const_mul _;
   exact measurable_const]) (tendsto_pi_nhds.mpr fun y => ?_)).const_mul _
 have h:=((summable_subtype_iff_indicator (s:={n | IsInSemigroup Q n}) (f:=fun n:ℕ =>
  1/(n:ℝ)*G n y)).mp (cY hQ (hb · y)).1).hasSum.tendsto_sum_nat
 rwa[←tsum_subtype {n | IsInSemigroup Q n} fun n:ℕ=>1/(n:ℝ)*G n y] at h
private lemma eO {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
 Measurable (fun x=>∫t in Set.Ioi (0:ℝ),exp (-t)*f (x+t))∧∀x,
 0≤(∫t in Set.Ioi (0:ℝ),exp (-t)*f (x+t)) ∧ (∫t in Set.Ioi (0:ℝ),exp (-t)*f (x+t))≤1:=by
 have e0:=integrableOn_exp_neg_Ioi 0
 exact⟨((measurable_snd.neg.exp.mul (hm.comp measurable_add):Measurable (Function.uncurry
   fun x t=>exp (-t)*f (x+t))).stronglyMeasurable.integral_prod_right').measurable,
  fun _=>⟨setIntegral_nonneg measurableSet_Ioi fun _ _=>mul_nonneg (exp_pos _).le (hb _).1,
   (setIntegral_mono_on (e0.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall
    fun _=>(Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hb _).1)).trans_le
     (mul_le_of_le_one_right (exp_pos _).le (hb _).2))) e0 measurableSet_Ioi fun _ _ =>
    mul_le_of_le_one_right (exp_pos _).le (hb _).2).trans_eq (by simp[integral_exp_neg_Ioi 0])⟩⟩
private lemma dX {U : Set ℝ} (hU : a4 U) {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
 (hm : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Measurable fun x=>a3 U fun w=>f (x+w*L):=
 (show (fun x=>a3 U fun w=>f ((x/L+w)*L))=_ from funext fun _=>congrArg _
  (funext fun _=>congrArg f (by rw[add_mul,div_mul_cancel₀ _ hL.ne']))) ▸
  (ax hU (F:=fun w=>f (w*L)) (hm.comp (by fun_prop)) zero_le_one
   fun _=>(abs_of_nonneg (hb _).1).trans_le (hb _).2).1.comp (by fun_prop)
private lemma eP {U : Set ℝ} (hU : a4 U) {F G : ℝ → ℝ} {B c : ℝ} (hB : 0 ≤ B)
 (hc : 0 ≤ c) (Fm : Measurable F) (Gm : Measurable G) (Fb : ∀ x, 0 ≤ F x ∧ F x ≤ B)
 (Gb : ∀ x, 0 ≤ G x ∧ G x ≤ B) (h : ∀ x, F x ≤ G x + c) : a3 U F≤a3 U G+c:=
 (aK hU Fm (Gm.add measurable_const) (add_nonneg hB hc)
  (fun x=>(abs_of_nonneg (Fb x).1).trans_le (by linarith[(Fb x).2]))
  (fun x=>(abs_of_nonneg (add_nonneg (Gb x).1 hc)).trans_le (add_le_add_left (Gb x).2 c))
  h).trans_eq ((b8 hU Gm measurable_const (le_max_of_le_left hB)
   (fun x=>(abs_of_nonneg (Gb x).1).trans_le ((Gb x).2.trans (le_max_left ..)))
   (fun _=>(abs_of_nonneg hc).trans_le (le_max_right ..))).trans (by rw[aT hU]))
private lemma eQ {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
 {U : Set ℝ} (hU : a4 U) {G : α → ℝ → ℝ} (hm : Measurable (Function.uncurry G))
 (hb : ∀ a y, 0 ≤ G a y ∧ G a y ≤ 1) : a3 U (fun y=>∫a,G a y ∂μ)=∫a,a3 U (G a) ∂μ:=by
 have iv:=af hU;rcases hU with ⟨Um,_,hc,hs⟩
 have up {u} (h:u∈U):0≤1/u:=one_div_nonneg.mpr (hc.trans (hs h).1).le
 have it r:(Measurable fun p:α×ℝ=>a5 U r fun y=>G p.1 (p.2+y)) ∧
   (∀a x,0≤a5 U r (fun y=>G a (x+y)) ∧
    a5 U r (fun y=>G a (x+y))≤a9 U^r) ∧
   ∀x,a5 U r (fun y=>∫a,G a (x+y) ∂μ) =
    ∫a,a5 U r (fun y=>G a (x+y)) ∂μ:=by
  induction r with
  | zero=>exact⟨(show Function.uncurry G=fun p:α×ℝ=>G p.1 (p.2+0) from
     funext fun _=>by simp[Function.uncurry])▸hm,
     fun a x=>by simpa[a5] using hb a x,fun _=>rfl⟩
  | succ r ih =>
    have nb a x {u} (hu:u∈U) : ‖1/u*a5 U r (fun y=>G a (x+u+y))‖ ≤
      1/u*a9 U^r:=(Real.norm_of_nonneg (mul_nonneg (up hu) (ih.2.1 a
     (x+u)).1)).trans_le (kL (ih.2.1 a (x+u)).2 (up hu))
    have im:Measurable (Function.uncurry fun (p:α×ℝ) u =>
      1/u*a5 U r fun y=>G p.1 (p.2+u+y)):=(measurable_one.div
     measurable_snd).mul (ih.1.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add
     measurable_snd)))
    simp only[a5,←add_assoc]
    exact⟨im.stronglyMeasurable.integral_prod_right'.measurable,
     fun a x=>⟨setIntegral_nonneg Um fun u hu=>mul_nonneg (up hu) (ih.2.1 a (x+u)).1,
      (setIntegral_mono_on ((iv.1.mul_const _).mono' ((measurable_one.div measurable_id).mul
       (ih.1.comp (measurable_const.prodMk (measurable_id.const_add x)))).aestronglyMeasurable
       (ae_restrict_of_forall_mem Um fun _=>nb a x)) (iv.1.mul_const _) Um fun u hu =>
       kL (ih.2.1 a (x+u)).2 (up hu)).trans_eq
       (by rw[integral_mul_const,show (∫u in U,1/u)=a9 U from rfl,←pow_succ'])⟩,
     fun x=>by
      rw[setIntegral_congr_fun Um fun u _=>by rw[ih.2.2 (x+u),←integral_const_mul]]
      exact integral_integral_swap ((iv.1.mul_prod (integrable_const _)).mono'
       ((measurable_one.div measurable_fst).mul (ih.1.comp (measurable_snd.prodMk
        (measurable_fst.const_add x))):Measurable fun p:ℝ×α=>_).aestronglyMeasurable
       (by rw[←Measure.restrict_univ (μ:=μ),Measure.prod_restrict]
           exact ae_restrict_of_forall_mem (Um.prod .univ) fun p h=>nb p.2 x h.1))⟩
 unfold a3;rw[integral_const_mul];congr 1
 simp_rw[show ∀r,(r.factorial:ℝ)⁻¹*a5 U r (fun y=>∫a,G a y ∂μ) =
  ∫a,(r.factorial:ℝ)⁻¹*a5 U r (G a) ∂μ from fun r=>by
  rw[integral_const_mul];congr 1;simpa using (it r).2.2 0]
 refine(integral_tsum (fun r=>(by simpa[Function.comp_def] using ((it r).1.comp
  (measurable_id.prodMk (measurable_const (a:=(0:ℝ))))).const_mul (r.factorial:ℝ)⁻¹ :
  Measurable _).aestronglyMeasurable) (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun r =>
  (lintegral_mono fun a=>by
   have b:=(it r).2.1 a 0;simp only[zero_add] at b
   exact(ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal ((Real.norm_of_nonneg
    (mul_nonneg (by positivity) b.1)).trans_le (div_eq_inv_mul (a9 U^r) _ ▸
     kL b.2 (by positivity))))).trans_eq (lintegral_const _)) ?_).ne).symm
 rw[ENNReal.tsum_mul_right,←ENNReal.ofReal_tsum_of_nonneg (fun _=>div_nonneg
  (pow_nonneg iv.2 _) (Nat.cast_nonneg _)) (Real.summable_pow_div_factorial _)]
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ .univ)
private lemma fE {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q) :
 ∃(μ:Measure {n // IsInSemigroup Q n}),IsFiniteMeasure μ ∧
 ∀g:{n // IsInSemigroup Q n}→ℝ,(∀b,0≤g b∧g b≤1) → (∫b,g b ∂μ)=∑' b,1/(b.1:ℝ)*g b:=by
 obtain⟨s0,_⟩:=ah hQ
 let w (b:{n // IsInSemigroup Q n}):=ENNReal.ofReal (1/(b.1:ℝ))
 have lw:(∫⁻ b,w b ∂Measure.count) < ⊤ := by
  simp only[lintegral_count,w,←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) s0]
  exact ENNReal.ofReal_lt_top
 refine⟨Measure.count.withDensity w,⟨by simpa[withDensity_apply] using lw⟩,fun g hg => ?_⟩
 rw[integral_withDensity_eq_integral_toReal_smul (measurable_of_countable w)
  (.of_forall fun _=>ENNReal.ofReal_lt_top),MeasureTheory.integral_countable
  ((integrable_toReal_of_lintegral_ne_top (measurable_of_countable w).aemeasurable lw.ne).mono'
   (measurable_of_countable _).aestronglyMeasurable (.of_forall fun b=>by
    simp only[w,smul_eq_mul,ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤1/b.1)]
    exact(Real.norm_of_nonneg (mul_nonneg (by positivity) (hg b).1)).trans_le
     (mul_le_of_le_one_right (by positivity) (hg b).2)))]
 exact tsum_congr fun _=>by simp[w]
private lemma fM {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q) {U : Set ℝ} (hU : a4 U)
 {G : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (G n)) (hb : ∀ n u, 0 ≤ G n u ∧ G n u ≤ 1) :
 (∫u in U,1/u*bB Q (G · u))=bB Q fun n=>∫u in U,1/u*G n u:=by
 obtain⟨s0,_⟩:=ah hQ;have iv:=af hU
 rcases hU with ⟨Um,_,hc,hs⟩
 simp only[bB,mul_left_comm (1/_) (eulerFactor Q)⁻¹,integral_const_mul];congr 1
 rw[setIntegral_congr_fun Um fun _ _=>tsum_mul_left.symm,integral_tsum (f:=fun (b :
   {n // IsInSemigroup Q n}) u=>1/u*(1/(b.1:ℝ)*G b u))
  (fun b=>((measurable_one.div measurable_id).mul ((hm b).const_mul _)).aestronglyMeasurable)
  (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun b=>(setLIntegral_mono' Um fun u hu=>by
   have p:=one_div_nonneg.mpr (hc.trans (hs hu).1).le
   exact(ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal ((Real.norm_of_nonneg
    (mul_nonneg p (mul_nonneg (by positivity) (hb _ _).1))).trans_le (kL
    (mul_le_of_le_one_right (by positivity : (0:ℝ)≤1/b.1) (hb _ _).2) p)))).trans_eq (by
    rw[←ofReal_integral_eq_lintegral_ofReal (iv.1.mul_const _) (ae_restrict_of_forall_mem Um
     fun _ h=>mul_nonneg (one_div_nonneg.mpr (hc.trans (hs h).1).le) (by positivity)),
     integral_mul_const];rfl)) ((ENNReal.ofReal_tsum_of_nonneg (fun _=>mul_nonneg iv.2
   (by positivity)) (s0.mul_left _)).symm▸ENNReal.ofReal_lt_top)).ne]
 exact tsum_congr fun b=>by simp_rw[mul_left_comm (1/_) (1/(b.1:ℝ)),integral_const_mul]
private lemma eI {U : Set ℝ} (hU : a4 U) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, Nat.Prime q)
 {G : ℕ → ℝ → ℝ} (hm : ∀ n, Measurable (G n)) (hb : ∀ n y, 0 ≤ G n y ∧ G n y ≤ 1) :
 a3 U (fun y=>bB Q (G · y))=bB Q fun n=>a3 U (G n):=by
 obtain⟨μ,_,eq⟩:=fE hQ
 simp only[bB];rw[aq hU,←eq _ fun b=>⟨aw hU fun _ =>
  (hb b _).1,aD hU (hm b) (hb b)⟩,←eQ μ hU (G:=fun b=>G b)
  (measurable_from_prod_countable_right fun b=>hm b) fun b=>hb b]
 exact congrArg _ (congrArg _ (funext fun y=>(eq _ (hb · y)).symm))
private lemma fH {U : Set ℝ} (hU : a4 U) {L S0 c er : ℝ} (hL : 0 < L) (hS : 0 < S0)
 (he : exp (-S0) ≤ er) {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
 (hc : c ≤ a3 U fun w => ∫ t in Set.Ioi (0 : ℝ), exp (-t) * f (w * L + t)) :
 ∃s∈Set.Icc 0 S0,c-er≤a3 U fun w=>f (w*L+s):=by
 by_contra hn;have e0:=integrableOn_exp_neg_Ioi 0
 let μ:=(volume.restrict (Set.Ioi (0:ℝ))).withDensity fun t => .ofReal (exp (-t))
 have : IsFiniteMeasure μ:=⟨by
  rw[withDensity_apply _ .univ,Measure.restrict_univ,
  ←ofReal_integral_eq_lintegral_ofReal e0 (.of_forall fun _=>(exp_pos _).le)]
  exact ENNReal.ofReal_lt_top⟩
 have eq (g:ℝ→ℝ):(∫t,g t ∂μ)=∫t in Set.Ioi (0:ℝ),exp (-t)*g t:=by
  rw[integral_withDensity_eq_integral_toReal_smul ((by fun_prop : Measurable fun t:ℝ =>
   exp (-t)).ennreal_ofReal) (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _=>by
   simp[ENNReal.toReal_ofReal (exp_pos (-t)).le]
 let g s:=a3 U fun w=>f (w*L+s)
 have gb s:0≤g s∧g s≤1 :=
  ⟨aw hU fun _=>(hb _).1,aD hU (hm.comp (by fun_prop)) fun _=>hb _⟩
 have ig:IntegrableOn (fun s=>exp (-s)*g s) (Set.Ioi 0):=e0.mono'
  (measurable_id.neg.exp.mul ((show (fun s=>a3 U fun w=>f (s+w*L))=g from
   funext fun s=>by dsimp only[g];simp_rw[add_comm s]) ▸
   dX hU hL hm hb)).aestronglyMeasurable
  (.of_forall fun s=>(Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (gb s).1)).trans_le
   (mul_le_of_le_one_right (exp_pos _).le (gb s).2))
 have sp {h:ℝ→ℝ} (hi:IntegrableOn h (Set.Ioi 0)) :
   (∫s in Set.Ioi 0,h s)=(∫s in Set.Ioc 0 S0,h s)+∫s in Set.Ioi S0,h s :=
  Set.Ioc_union_Ioi_eq_Ioi hS.le▸setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl)
   measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self) (hi.mono_set (Set.Ioi_subset_Ioi hS.le))
 have e1:=sp e0;simp only[integral_exp_neg_Ioi,neg_zero,exp_zero] at e1
 have sw:c≤(∫s in Set.Ioc 0 S0,exp (-s)*g s)+∫s in Set.Ioi S0,exp (-s)*g s :=
  sp ig▸hc.trans_eq (by
   simpa only[eq] using eQ μ hU (G:=fun t w=>f (w*L+t)) (hm.comp (by fun_prop))
    fun _ _=>hb _)
 have c0:0< c-er:=lt_of_not_ge fun h=>hn ⟨0,⟨le_rfl,hS.le⟩,h.trans (gb 0).1⟩
 nlinarith[mul_pos (exp_pos (-S0)) c0,(setIntegral_mono_on (ig.mono_set Set.Ioc_subset_Ioi_self)
  ((e0.mono_set Set.Ioc_subset_Ioi_self).mul_const _) measurableSet_Ioc fun s m =>
   kL (le_of_not_gt fun h=>hn ⟨s,⟨m.1.le,m.2⟩,h.le⟩)
   (exp_pos _).le).trans_eq ((integral_mul_const _ _).trans (by rw[show ∫s in Set.Ioc 0 S0,
    exp (-s)=1-exp (-S0) by linarith])),(setIntegral_mono_on (ig.mono_set (Set.Ioi_subset_Ioi
   hS.le)) (integrableOn_exp_neg_Ioi S0) measurableSet_Ioi fun s _=>mul_le_of_le_one_right
   (exp_pos _).le (gb s).2).trans_eq (integral_exp_neg_Ioi S0)]
open Classical in
open Classical in
private lemma fK (S : ℕ) (p : ℕ → ℕ) (u : ℕ → ℝ) (sl : ℕ → Prop)
 (hp : ∀ s < S, Nat.Prime (p s)) (hi : ∀ a < S, ∀ b < S, p a = p b → a = b)
 (up : ∀ s ≤ S, 0 < u s) (u1 : ∀ s ≤ S, u s ≤ 1)
 (ur : ∀ s < S, u s = u (s + 1) * (1 - 1 / (p s : ℝ))) (D : ℕ) {ta L : ℝ} (ht : 0 < ta)
 (htD : ta ≤ exp (-(D : ℝ)) * u 0) (hL : 0 < L) {f : ℝ → ℝ} (hm : Measurable f)
 (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
 a4 (Set.Ioc ta (u 0)∪⋃s∈(range S).filter sl,Set.Ioc (u s) (u (s+1))) ∧
 bB (((range S).filter sl).image p) (fun n=>a3 (Set.Ioc ta (u 0)) fun v => f (log n+v*L)) -
 a3 (Set.Ioc ta (u 0)∪⋃s∈(range S).filter sl,Set.Ioc (u s) (u (s+1))) (fun w=>f (w*L)) ≤
 exp (-(D:ℝ))+(∑s∈(range S).filter sl,1/(p s:ℝ)^2) +
 2/(exp (-(D:ℝ))*u 0*L)*∑s∈(range S).filter sl,1/(p s:ℝ) *
 max |u s*L-log (p s)| |u (s+1)*L-log (p s)|:=by
 set ix:=(range S).filter sl;set U:=⋃s∈ix,Set.Ioc (u s) (u (s+1));set Q:=ix.image p
 set ed:=exp (-(D:ℝ));set ID:=Set.Ioc (ed*u 0) (u 0);set Ie:=Set.Ioc ta (ed*u 0)
 set It:=Set.Ioc ta (u 0);have u0:=up 0 S.zero_le;have u01:=u1 0 S.zero_le
 have eD1:ed≤1:=exp_le_one_iff.mpr (by simp);have uD:=mul_le_of_le_one_left u0.le eD1
 have um k:k≤S→ u 0≤u k:=by
  induction k with | zero=>exact fun _=>le_rfl | succ s ih =>
   exact fun h=>(ih (Nat.le_of_succ_le h)).trans ((ur s h).symm▸mul_le_of_le_one_right
    (up _ h).le (sub_le_self 1 (by positivity)))
 have hID:a4 ID:=a6 (by positivity) u01
 have hIe:=a6 ht (uD.trans u01)
 have hIt:=a6 ht u01;have eu:It=Ie∪ID:=(Set.Ioc_union_Ioc_eq_Ioc htD uD).symm
 have dI:Disjoint Ie ID:=Set.Ioc_disjoint_Ioc_of_le le_rfl
 have hU:a4 U:=⟨ix.measurableSet_biUnion fun _ _=>measurableSet_Ioc,u 0,u0,
  fun _ w=>let ⟨s,m,a,b⟩:=Set.mem_iUnion₂.mp w;let r:=mem_range.mp (mem_filter.mp m).1
   ⟨(um s r.le).trans_lt a,b.trans (u1 _ r)⟩⟩
 have dU:Disjoint It U:=Set.disjoint_left.mpr fun _ a b =>
  let ⟨s,m,c,_⟩:=Set.mem_iUnion₂.mp b
  (a.2.trans (um s (mem_range.mp (mem_filter.mp m).1).le)).not_gt c
 have Qp q (hq:q∈Q):Nat.Prime q :=
  let ⟨s,m,e⟩:=mem_image.mp hq;e▸hp s (mem_range.mp (mem_filter.mp m).1)
 have mL:Measurable (· * L):=measurable_id.mul_const L
 have ma {g:ℝ→ℝ} (hg:Measurable g) c:Measurable fun x=>g (c+x*L) :=
  hg.comp (measurable_const.add mL)
 have gm:=dX hID hL hm hb;have fa x : |f x| ≤ 1:=(abs_of_nonneg (hb x).1).trans_le (hb x).2
 have gb x:0≤a3 ID (fun v=>f (x+v*L))∧a3 ID (fun v=>f (x+v*L))≤1 :=
  ⟨aw hID fun v=>(hb (x+v*L)).1,aD hID (ma hm x) fun _=>hb _⟩
 set E:=ed+(∑s∈ix,1/(p s:ℝ)^2)+2/(ed*u 0*L)*∑s∈ix,1/(p s:ℝ) *
  max |u s*L-log (p s)| |u (s+1)*L-log (p s)|
 have fL:Measurable fun w=>f (w*L):=hm.comp mL
 have d2:Disjoint ID U:=dU.mono_left (Set.Ioc_subset_Ioc_left htD)
 have sh:=ax hU fL zero_le_one fun _=>fa _
 refine⟨aE hIt hU,sub_le_iff_le_add.mpr ?_⟩
 have lhs:bB Q (fun n=>a3 It fun v=>f (log n+v*L)) =
   a3 Ie fun y=>bB Q fun n=>a3 ID fun v=>f (log n+y*L+v*L) :=
  (congrArg (bB Q) (funext fun n=>by
   rw[eu,a7 hIe hID dI (F:=fun v=>f (log n+v*L))
    (ma hm _) zero_le_one fun _=>fa _]
   exact congrArg _ (funext fun _=>congrArg _ (funext fun _ =>
    congrArg f (by rw[add_mul,←add_assoc]))))).trans (eI hIe Qp
   (G:=fun n y=>a3 ID fun v=>f (log n+y*L+v*L))
   (fun _=>ma gm _) fun _ _=>gb _).symm
 have rhs:a3 (It∪U) (fun w=>f (w*L)) =
   a3 Ie fun y=>a3 U fun w=>a3 ID fun v=>f ((y+w)*L+v*L):=by
  rw[a7 hIt hU dU fL zero_le_one fun _=>fa _,
   (Set.Ioc_union_Ioc_eq_Ioc htD uD).symm,
   a7 hIe hID dI sh.1 zero_le_one sh.2]
  refine congrArg _ (funext fun y => ?_)
  have gL:Measurable fun w=>f ((y+w)*L):=fL.comp (measurable_const.add measurable_id)
  have e1:=a7 hID hU d2 gL zero_le_one fun _=>fa _
  have e2:=a7 hU hID d2.symm gL zero_le_one fun _=>fa _
  simp_rw[←add_assoc] at e1 e2;rw[←e1,Set.union_comm,e2]
  exact congrArg _ (funext fun _=>congrArg _ (funext fun _=>congrArg f (by ring)))
 change bB Q _≤E+a3 (It∪U) _;rw[lhs,rhs]
 have gsh:=ax hU (gm.comp mL) zero_le_one fun _ =>
  (abs_of_nonneg (gb _).1).trans_le (gb _).2
 refine(eP hIe zero_le_one (by positivity : 0≤E) (eR Qp (fun _=>ma gm _) fun _ _=>gb _)
  gsh.1 (fun _=>(cY Qp fun _=>gb _).2) (fun _=>⟨aw hU fun _=>(gb _).1,
   aD hU ((gm.comp mL).comp (measurable_const.add measurable_id)) fun _=>gb _⟩)
  fun y => ?_).trans_eq (add_comm _ E)
 let g x:=f (x+y*L);have gm':Measurable g:=hm.comp (measurable_id.add_const _)
 let Ph x:=a3 ID (fun v=>g (x+v*L))-ed*g x
 have Pm:Measurable Ph:=(dX hID hL gm' fun _=>hb _).sub (gm'.const_mul _)
 have Pb x:0≤Ph x∧Ph x≤1:=⟨sub_nonneg.mpr (by
   unfold a3;rw[aS (by positivity) uD,←log_inv,inv_div,
    exp_log (div_pos (by positivity) u0),mul_div_cancel_right₀ _ u0.ne']
   refine kL ?_ (by positivity)
   simpa[a5] using (br hID (ma gm' x) zero_le_one fun _ =>
    fa _).sum_le_tsum ({0}:Finset ℕ) fun r _=>mul_nonneg (by positivity)
    ((aF hID r).2.1 fun _=>(hb _).1)),
  (sub_le_self _ (mul_nonneg (exp_pos _).le (hb _).1)).trans
   (aD hID (ma gm' x) fun _=>hb _)⟩
 have cp':bB Q (fun n=>Ph (log n))-a3 U (fun w=>Ph (w*L))≤E-ed:=by
  have q:=(abs_le.mp (aQ S p u sl hp hi up u1 ur hL Pm Pb (by positivity)
   (c7 D u0 u01 hL gm' fun _=>hb _)).2).2
  unfold bB;dsimp only[Q,ix,U,E,ed];linarith only[q]
 obtain⟨s1,_⟩:=cY Qp fun n=>Pb (log n);obtain⟨s2,_,b2⟩:=cY Qp fun n=>hb (log n +
  y*L)
 have pe x:a3 ID (fun v=>f (x+y*L+v*L))=Ph x+ed*g x:=by
  simp only[Ph,g,sub_add_cancel,add_right_comm _ (y*L)]
 have pw w:a3 ID (fun v=>f ((y+w)*L+v*L))=Ph (w*L)+ed*g (w*L):=by
  simp_rw[show ∀v,(y+w)*L+v*L=w*L+y*L+v*L from fun _=>by ring];exact pe _
 dsimp only[Function.comp]
 rw[show bB Q (fun n=>a3 ID fun v=>f (log n+y*L+v*L)) =
   bB Q (fun n=>Ph (log n)+ed*g (log n)) from congrArg _ (funext fun _=>pe _),
  show a3 U (fun w=>a3 ID fun v=>f ((y+w)*L+v*L)) =
   a3 U (fun w=>Ph (w*L)+ed*g (w*L)) from congrArg _ (funext pw)]
 rw[show bB Q (fun n=>Ph (log n)+ed*g (log n)) =
   bB Q (fun n=>Ph (log n))+ed*bB Q (fun n=>g (log n)) by
   unfold bB;simp_rw[mul_add,mul_left_comm _ ed]
   rw[s1.tsum_add (s2.mul_left ed),tsum_mul_left];ring,
  b8 hU (F:=fun w=>Ph (w*L)) (G:=fun w=>ed*g (w*L)) (Pm.comp mL)
   ((gm'.comp mL).const_mul ed) zero_le_one
   (fun _=>(abs_of_nonneg (Pb _).1).trans_le (Pb _).2) (fun _=>(abs_of_nonneg (mul_nonneg
    (exp_pos _).le (hb _).1)).trans_le (mul_le_one₀ eD1 (hb _).1 (hb _).2)),aq hU]
 linarith[cp',mul_le_of_le_one_right (exp_pos (-(D:ℝ))).le
  (by linarith[b2,aw hU fun w=>(hb (w*L+y*L)).1] :
   bB Q (fun n=>g (log n))-a3 U (fun w=>g (w*L))≤1)]
private lemma eG {Cm Y W d0 L : ℝ} (hC : 1 ≤ Cm) (hY : 200000 ≤ Y) (hYW : Y < W)
 (hd0 : 0 < d0) (hdh : d0 < 1 / 10000) (hL : 0 < L) : (∑n∈primesIoc Y W,1/(n:ℝ)^2)≤2/Y ∧
 2*(∑r∈primesIoc Y W,log r/(r:ℝ)^2) + 4*Cm*(∑r∈primesIoc Y W,1/((r:ℝ)*log r^3)) +
 (4*Cm/log W^4+8/(log W*L^2))*(∑r∈primesIoc Y W,log r/(r:ℝ)) ≤
 (20*Cm+2560)/log Y^3+8*Cm/log W^3+8/(d0*L^2):=by
 let a := ⌊Y⌋₊;have ha:1≤a:=(Nat.one_le_floor_iff Y).mpr (by linarith)
 refine⟨(((sum_le_sum_of_subset_of_nonneg (t:=(Ico a ⌊W⌋₊).image (· + 1)) (fun n hn=>by
  obtain⟨r,_,g⟩:=mem_filter.mp hn;have := (Nat.floor_lt (by linarith)).mpr g
  exact mem_image.mpr ⟨n-1,mem_Ico.mpr ⟨by omega,by have := mem_range.mp r;omega⟩,by omega⟩)
  fun _ _ _=>by positivity).trans_eq (sum_image fun _ _ _ _=>Nat.succ.inj)).trans
  ((sum_le_sum fun j hj=>show 1/((j+1:ℕ):ℝ)^2 ≤ -(1/(j+1:ℕ)) - -(1/(j:ℝ)) by
   have jp:(0:ℝ)<j:=mod_cast ha.trans (mem_Ico.mp hj).1;push_cast
   rw[neg_sub_neg,div_sub_div _ _ jp.ne' (by positivity),div_le_div_iff₀ (by positivity)
    (by positivity)];nlinarith).trans (by
    rw[sum_Ico_sub (fun k:ℕ => -(1/(k:ℝ))) (Nat.floor_mono hYW.le),neg_sub_neg]
    exact sub_le_self _ (by positivity)))).trans ((one_div_le_one_div_of_le (by linarith)
  (by linarith[Nat.lt_floor_add_one Y]:Y/2≤a)).trans_eq (by ring)), ?_⟩
 have c3:=bo (by linarith) hYW
 have lW:2≤log W:=log_exp 2▸log_le_log (exp_pos 2)
  (by rw[show (2:ℝ)=1+1 by norm_num,exp_add];nlinarith[exp_one_lt_d9,exp_pos 1])
 have LP:(∑r∈primesIoc Y W,log r/(r:ℝ))≤2*log W:=(sum_le_sum_of_subset_of_nonneg
  (fun _ (h:_∈primesIoc Y W)=>mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩)
  fun _ h _=>div_nonneg (log_nonneg (mod_cast (mem_filter.mp h).2.pos)) (Nat.cast_nonneg _)).trans
  ((aL (by linarith)).le.trans (by linarith))
 have b1:(∑r∈primesIoc Y W,log r/(r:ℝ)^2)≤256*(5/log Y^3) :=
  ((sum_le_sum fun r (h:r∈primesIoc Y W)=>show log r/(r:ℝ)^2 ≤
    256*(1/((r:ℝ)*log r^3)) by
   have rp:(1:ℝ)< r:=mod_cast (mem_filter.mp h).2.1.one_lt;have := log_pos rp
   rw[div_le_iff₀ (by positivity),mul_one_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
   have q:=cX 4 rp.le;norm_num at q;nlinarith).trans_eq (mul_sum ..).symm).trans
   (kL c3 (by norm_num))
 have b3:=(kR LP (by positivity :
  0≤4*Cm/log W^4+8/(log W*L^2))).trans_eq
  (by have : log W≠0:=by linarith
      rw[mul_add,pow_succ _ 3];exact congrArg₂ _ (by field_simp;ring) (by field_simp;ring) :
   _=8*Cm/log W^3+16/L^2)
 linarith[kL c3 (by linarith : 0≤4*Cm),
  (by rw[←div_div,div_le_div_iff_of_pos_right (sq_pos_of_pos hL),le_div_iff₀ hd0];linarith :
   16/L^2≤8/(d0*L^2)),show 2*(256*(5/log Y^3))+4*Cm*(5/log Y^3) =
   (20*Cm+2560)/log Y^3 by ring]
private lemma fD {mc Cm Y W d0 dN dl L : ℝ} (mp : 0 < mc) (hC : 1 ≤ Cm)
 (hm : ∀ x : ℝ, 2 ≤ x → ∃ et, |et| ≤ Cm / log x ^ 4 ∧ mertensProd x = mc / log x * (1 + et))
 (hY : 200000 ≤ Y) (hYW : Y < W) (hd0 : 0 < d0) (hdh : d0 < 1 / 10000) (hnl : d0 / 2 ≤ dN)
 (hdp : 0 < dl) (hL : 0 < L) (hds : dl ≤ 2 * L⁻¹ ^ 2) (hWe : dN * L = log W - dl)
 (c1 : Cm / log Y ^ 4 ≤ 1 / 8) (c2 : Cm / log W ^ 4 ≤ 1 / 8) (c3 : dl / log W ≤ 1 / 8)
 (c4 : 8 * Cm / log W ^ 3 + 8 / (d0 * L ^ 2) ≤ (20 * Cm + 2560) / log Y ^ 3) :
 ∃(S:ℕ) (p:ℕ→ℕ) (u:ℕ→ℝ),(range S).image p=primesIoc Y W ∧ (∀s<S,Nat.Prime (p s)∧Y<p s∧(p s:ℝ)≤W) ∧
 (∀a<S,∀b<S,a<b→ p a<p b)∧u S=dN ∧ (∀s<S,u s=u (s+1)*(1-1/(p s:ℝ)))∧(∀s≤S,0<u s∧u s≤dN) ∧
 1/2*log Y≤u 0*L∧u 0*L≤2*log Y∧(∑s∈range S,1/(p s:ℝ)^2)≤2/Y ∧
 (∑s∈range S,1/(p s:ℝ)*max |u s*L-log (p s)| |u (s+1)*L-log (p s)|) ≤ 2*(20*Cm+2560)/log Y^3:=by
 set P:=primesIoc Y W;let S:=P.card;let io:=P.orderIsoOfFin rfl
 let p s:=if h:s<S then (io ⟨s,h⟩).1 else 0
 have pm s (h:s<S):p s∈P:=by simp only[p,dif_pos h];exact(io ⟨s,h⟩).2
 have pp s (h:s<S):Nat.Prime (p s)∧Y<p s∧(p s:ℝ)≤W :=
  let ⟨r,a,b⟩:=mem_filter.mp (pm s h)
  ⟨a,b,(Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp r))).trans (Nat.floor_le (by linarith))⟩
 have pl a (ha:a<S) b (hb:b<S) (h:a<b):p a<p b:=by
  simp only[p,dif_pos ha,dif_pos hb];exact io.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr h)
 have pi a (ha:a<S) b (hb:b<S) (e:p a=p b):a=b :=
  (lt_trichotomy a b).elim (fun h=>((pl a ha b hb h).ne e).elim)
   (·.elim id fun h=>((pl b hb a ha h).ne' e).elim)
 have pim:(range S).image p=P:=ext fun r=>⟨fun h =>
  let ⟨s,m,e⟩:=mem_image.mp h;e▸pm s (mem_range.mp m),fun hr =>
  let j:=io.symm ⟨r,hr⟩;mem_image.mpr ⟨j,mem_range.mpr j.2,
   (dif_pos j.2).trans (congrArg Subtype.val (io.apply_symm_apply _))⟩⟩
 let u s:=dN*∏j∈Ico s S,(1-1/(p j:ℝ))
 have fc j (h:j<S):0<1-1/(p j:ℝ)∧1-1/(p j:ℝ)≤1 :=
  have : (2:ℝ)≤p j:=mod_cast (pp j h).1.two_le
  ⟨sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith)),sub_le_self 1 (by positivity)⟩
 have ur s (h:s<S):u s=u (s+1)*(1-1/(p s:ℝ)):=by
  dsimp only[u];rw[←insert_Ico_add_one_left_eq_Ico h,prod_insert (by simp)];ring
 have ub s (_:s≤S):0<u s∧u s≤dN :=
  ⟨mul_pos (by linarith) (prod_pos fun j h=>(fc j (mem_Ico.mp h).2).1),
   mul_le_of_le_one_right (by linarith) (qE (fun j h=>(fc j (mem_Ico.mp h).2).1.le)
    fun j h=>(fc j (mem_Ico.mp h).2).2)⟩
 let q s:ℝ:=if s=0 then Y else p (s-1)
 have qb s (_:s≤S):Y≤q s∧q s≤W:=by
  cases s with | zero=>exact⟨le_rfl,hYW.le⟩
               | succ s=>exact⟨(pp s (by omega)).2.1.le,(pp s (by omega)).2.2⟩
 have mr s (hs:s≤S):mertensProd W=mertensProd (q s)*∏j∈Ico s S,(1-1/(p j:ℝ)) :=
  by
   have q0:0≤q s:=by linarith[(qb s hs).1]
   unfold mertensProd;rw[mul_comm,←prod_sdiff (show primesLe (q s)⊆primesLe W from
    filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono (qb s hs).2)))),
    show primesLe W \ primesLe (q s) =
    (Ico s S).image p from ext fun r=>by
     simp only[mem_sdiff,primesLe,mem_filter,mem_range,Nat.lt_succ_iff,mem_image,
      mem_Ico,Nat.le_floor_iff (q0.trans (qb s hs).2),Nat.le_floor_iff q0]
     refine⟨fun ⟨⟨rW,pr⟩,nr⟩ => ?_,fun ⟨j,⟨js,jS⟩,e⟩=>e▸⟨⟨(pp j jS).2.2,(pp j jS).1⟩,
      fun ⟨le,_⟩=>le.not_gt (by
        rcases s with _ | s;· exact(pp j jS).2.1
        exact Nat.cast_lt.mpr (pl s (by omega) j jS (by omega)))⟩⟩
     have gt:q s< r:=lt_of_not_ge (nr ⟨·,pr⟩)
     have rm:r∈image p (range S):=pim▸mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor rW)),pr,(qb s hs).1.trans_lt gt⟩
     rcases mem_image.mp rm with ⟨j,hj,rfl⟩
     refine⟨j,⟨?_,mem_range.mp hj⟩,rfl⟩;cases s with | zero=>omega | succ s =>
      exact le_of_not_gt fun h=>gt.not_ge (Nat.cast_le.mpr ((eq_or_lt_of_le (by omega :
       j≤ s)).elim (congrArg p · |>.le) fun l=>(pl j (mem_range.mp hj) s (by omega) l).le)),
    prod_image fun a ha b hb=>pi a (mem_Ico.mp ha).2 b (mem_Ico.mp hb).2]
 have lY:=log_pos (by linarith : 1<Y);have lW:=log_pos (by linarith : 1<W)
 obtain⟨eW,heW,mW⟩:=hm W (by linarith);set d:=dl/log W;have d0':0≤d:=by positivity
 have ue s (hs:s≤S):1/2*log (q s)≤u s*L∧u s*L≤2*log (q s) ∧
   |u s*L-log (q s)| ≤ 4*Cm/log (q s)^3+4*(Cm/log W^4)*log (q s) +
    4*d*log (q s):=by
  have lq:=log_pos (by linarith[(qb s hs).1]:1<q s)
  obtain⟨es,hes,ms⟩:=hm (q s) (by linarith[(qb s hs).1])
  have es1:=hes.trans ((by gcongr;exact(qb s hs).1:_≤Cm/log Y^4).trans c1)
  have s1:0<1+es:=by linarith[abs_le.mp es1]
  have mq:0< mertensProd (q s):=ms▸mul_pos (div_pos mp lq) s1
  rw[show u s*L=log (q s)*((1-d)*(1+eW)/(1+es)) by
   dsimp only[u,d];rw[mul_right_comm,hWe,show (∏j∈Ico s S,_)=mertensProd W /
    mertensProd (q s) by rw[mr s hs,mul_div_cancel_left₀ _ mq.ne'],mW,ms];field_simp]
  have dv : |(1-d)*(1+eW)/(1+es)-1| ≤ (|eW| + |es| + d*(9/8))/(7/8):=by
   rw[div_sub_one s1.ne',abs_div,abs_of_pos s1,show (1-d)*(1+eW)-(1+es) =
    eW-es-d*(1+eW) by ring]
   have := abs_le.mp (heW.trans c2)
   exact div_le_div₀ (by positivity) ((abs_sub ..).trans (add_le_add (abs_sub ..)
    (by rw[abs_mul,abs_of_nonneg d0',abs_of_pos (by linarith)];nlinarith)))
    (by norm_num) (by linarith[abs_le.mp es1])
  have hh:=abs_le.mp (dv.trans (show _≤1/2 by linarith[heW.trans c2,es1,c3]))
  refine⟨by nlinarith,by nlinarith, ?_⟩;rw[←mul_sub_one,abs_mul,abs_of_pos lq]
  exact(kL (dv.trans (by linarith[abs_nonneg es,abs_nonneg eW] :
   _≤4*(Cm/log (q s)^4+Cm/log W^4+d))) lq.le).trans_eq (by field_simp)
 have re (g:ℕ→ℝ):(∑s∈range S,g (p s))=∑r∈P,g r:=by
  rw[←sum_image fun a ha b hb=>pi a (mem_range.mp ha) b (mem_range.mp hb),pim]
 obtain⟨sqP,tl⟩:=eG hC hY hYW hd0 hdh hL
 refine⟨S,p,u,pim,pp,pl,by simp[u],ur,ub,by simpa[q] using (ue 0 S.zero_le).1,
  by simpa[q] using (ue 0 S.zero_le).2.1,(re _).trans_le sqP, ?_⟩
 have hs:=sum_le_sum (s:=range S) fun s hs=>show 1/(p s:ℝ) *
   max |u s*L-log (p s)| |u (s+1)*L-log (p s)| ≤ 2*(log (p s)/(p s:ℝ)^2) +
   4*Cm*(1/((p s:ℝ)*log (p s)^3))+(4*Cm/log W^4+8/(log W*L^2)) *
    (log (p s)/p s) by
  have sS:=mem_range.mp hs;have p0:(0:ℝ)<p s:=by linarith[(pp s sS).2.1]
  have lp:=log_pos (by linarith[(pp s sS).2.1]:(1:ℝ)<p s)
  have e1:=ue (s+1) sS;simp only[q,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at e1
  have st : |u s*L-u (s+1)*L| ≤ 2*log (p s)/p s:=by
   rw[ur s sS,show u (s+1)*(1-1/(p s:ℝ))*L-u (s+1)*L = -(u (s+1)*L/p s)
    by ring,abs_neg,abs_of_pos (by have := (ub _ sS).1;positivity)]
   exact kD e1.2.1 p0.le
  have e1':=e1.2.2.trans (add_le_add le_rfl ((kR
   (kL (kD hds lW.le) (by norm_num)) lp.le).trans_eq
   (by field_simp;ring : _=8*log (p s)/(log W*L^2))))
  exact(kL (max_le ((abs_sub_le _ (u (s+1)*L) _).trans
   (add_le_add st e1')) (le_add_of_nonneg_of_le (by positivity) e1')) (by positivity)).trans_eq
   (by simp only[mul_add,div_eq_mul_inv,mul_inv,sq];ring)
 simp only[sum_add_distrib,←mul_sum,re (fun r=>log r/(r:ℝ)^2),
  re (fun r=>1/((r:ℝ)*log r^3)),re (fun r=>log r/r)] at hs
 linarith[tl,mul_div_assoc 2 (20*Cm+2560) (log Y^3)]
open Classical in
private lemma fG {d0 dN e1 Y W L b0 : ℝ} {D M0 J S : ℕ} {p : ℕ → ℕ} {u vl : ℕ → ℝ}
 {AL BL : Finset ℕ} (hd0 : 0 < d0) (hdh : d0 < 1 / 10000) (he1 : 0 < e1) (hnl : d0 / 2 ≤ dN)
 (hnh : dN ≤ d0) (hnd : dN = (M0 : ℝ) / J) (hMJ : M0 < J) (hL : 0 < L) (hb0 : 0 ≤ b0)
 (hD1 : 1 ≤ D) (eD : exp (-(D : ℝ)) ≤ d0 * e1 / 4) (hY2 : 2 / Y ≤ d0 * e1 / 4) (yc : ℝ)
 (c1 : yc ≤ d0 * e1 / 4) (c2 : 4 * yc / (exp (-(D : ℝ)) * log Y) ≤ d0 * e1 / 4)
 (hss : (b0 + D) / L ≤ min (1 / 4) e1) (pim : (range S).image p = primesIoc Y W)
 (pp : ∀ s < S, Nat.Prime (p s) ∧ Y < p s ∧ (p s : ℝ) ≤ W)
 (pl : ∀ a < S, ∀ b < S, a < b → p a < p b)
 (ur : ∀ s < S, u s = u (s + 1) * (1 - 1 / (p s : ℝ))) (ub : ∀ s ≤ S, 0 < u s ∧ u s ≤ dN)
 (u0l : 1 / 2 * log Y ≤ u 0 * L) (u0h : u 0 * L ≤ 2 * log Y)
 (hsq : (∑ s ∈ range S, 1 / (p s : ℝ) ^ 2) ≤ 2 / Y)
 (hcs : (∑ s ∈ range S, 1 / (p s : ℝ) * max |u s * L - log (p s)| |u (s + 1) * L - log (p s)|) ≤
 yc) (hAs : AL ⊆ primesIoc Y W) (hBs : BL ⊆ primesIoc Y W)
 (tvB : ∀ Dl a, |Dl| ≤ 2 * (2 + (D : ℝ)) * log Y + D → 1 / 2 * exp (-(D : ℝ)) * log Y ≤ a →
 a ≤ 2 * log Y → ∀ F : ℝ → ℝ, Measurable F → (∀ x, 0 ≤ F x ∧ F x ≤ 1) →
 |bB BL (fun n => ∫ t, a8 a t * F (log n + t + Dl)) -
 bB BL (fun n => ∫ t in Set.Ioi (0 : ℝ), exp (-t) * F (log n + t))| ≤ d0 * e1 / 2)
 (hvl : ∀ i < J - M0, 0 ≤ vl i ∧ vl i ≤ 1) {Hf : (ℝ → ℝ) → ℝ → ℝ}
 (Hm : ∀ ps, Measurable (stepVolterra dN ps) → Measurable (Hf ps))
 (Hb : ∀ ps v, 0 ≤ stepVolterra dN ps v → stepVolterra dN ps v ≤ 1 / dN →
 0 ≤ Hf ps v ∧ Hf ps v ≤ stepVolterra dN ps v) (V0 : ∀ vf, (∀ i < J - M0, 0 ≤ vf i ∧ vf i ≤ 1) →
 Measurable (stepVolterra dN (stepFun (J - M0) (fun i => ((M0 + i : ℕ) : ℝ) / J) vf)) ∧
 ∀ v, 0 ≤ stepVolterra dN (stepFun (J - M0) (fun i => ((M0 + i : ℕ) : ℝ) / J) vf) v ∧
 stepVolterra dN (stepFun (J - M0) (fun i => ((M0 + i : ℕ) : ℝ) / J) vf) v ≤ 1 / dN)
 (Vd : ∀ (ps ph : ℝ → ℝ) lm v, 1 ≤ lm → lm * dN < 1 → lm * v ≤ 1 →
 (∀ w, lm * dN < w → w ≤ 1 → ph w = ps (w / lm)) →
 stepVolterra (lm * dN) ph (lm * v) = lm⁻¹ * stepVolterra dN ps v) : let z0 (i:ℕ):ℝ:=(M0+i:ℕ)/J
  let JA:=bB AL fun n =>
   ∫t in Set.Ioi (0:ℝ),exp (-t)*Hf (stepFun (J-M0) z0 vl) (1-(log n+b0+t)/L)
  let JB:=bB BL fun n =>
   ∫t in Set.Ioi (0:ℝ),exp (-t)*Hf (stepFun (J-M0) z0 (1-vl ·)) (1-(log n+b0+t)/L)
  ∃(lm:ℝ) (H:ℕ) (zh:ℕ→ℝ),1≤lm∧lm≤4/3∧1-e1≤lm⁻¹∧1≤H∧H≤J-M0 ∧
   zh 0=lm*dN∧zh H=1∧(∀i<H,zh i<zh (i+1)) ∧
   ((∀v,0≤ stepVolterra (lm*dN) (stepFun H zh vl) v ∧
      stepVolterra (lm*dN) (stepFun H zh vl) v≤1/(lm*dN)) →
    Measurable (stepVolterra (lm*dN) (stepFun H zh vl)) →
    (∀v,0≤ stepVolterra (lm*dN) (stepFun H zh (1-vl ·)) v ∧
      stepVolterra (lm*dN) (stepFun H zh (1-vl ·)) v≤1/(lm*dN)) →
    Measurable (stepVolterra (lm*dN) (stepFun H zh (1-vl ·))) →
    lm⁻¹*(JA-2*e1)≤a3 (⋃s∈(range S).filter (p · ∈ AL),Set.Ioc (lm*u s)
      (lm*u (s+1))) (fun w=>stepVolterra (lm*dN) (stepFun H zh vl) (1-w)) ∧
    ∀th,0<th→ th≤exp (-(D:ℝ))*(lm*u 0)→ lm⁻¹*(JB-4*e1) ≤
     a3 (Set.Ioc th (lm*u 0)∪⋃s∈(range S).filter (p · ∈ BL),Set.Ioc (lm*u s)
       (lm*u (s+1))) fun w=>stepVolterra (lm*dN) (stepFun H zh (1-vl ·)) (1-w)):=by
 intro z0 JA JB;set R2:ℝ:=2+D;have dn:0<dN:=by linarith
 have de:d0*e1≤2*(dN*e1):=by linarith[kR hnl he1.le]
 have pi a (ha:a<S) b (hb:b<S) (e:p a=p b):a=b :=
  (lt_trichotomy a b).elim (fun h=>((pl a ha b hb h).ne e).elim)
   (·.elim id fun h=>((pl b hb a ha h).ne' e).elim)
 have up s (h:s≤S):=(ub s h).1;have u1 s (h:s≤S):u s≤1:=(ub s h).2.trans (by
  linarith)
 have im {Q} (hQ:Q⊆primesIoc Y W):((range S).filter (p · ∈ Q)).image p=Q:=ext fun r =>
  ⟨fun h=>let ⟨_,s,e⟩:=mem_image.mp h;e▸(mem_filter.mp s).2,fun hr =>
   let ⟨s,m,e⟩:=mem_image.mp (pim.symm▸hQ hr)
   mem_image.mpr ⟨s,mem_filter.mpr ⟨m,by rwa[e]⟩,e⟩⟩
 let mkF (vf:ℕ→ℝ) x:=dN*Hf (stepFun (J-M0) z0 vf) (1-(x+b0)/L)
 have ff vf (hv:∀i<J-M0,0≤vf i∧vf i≤1):Measurable (mkF vf) ∧
   (∀x,0≤ mkF vf x∧mkF vf x≤1)∧∀Q,dN*bB Q (fun n=>∫t in Set.Ioi (0:ℝ),
    exp (-t)*Hf (stepFun (J-M0) z0 vf) (1-(log n+b0+t)/L)) =
    bB Q fun n=>∫t in Set.Ioi (0:ℝ),exp (-t)*mkF vf (log n+t) :=
  ⟨((Hm _ (V0 vf hv).1).comp (by fun_prop)).const_mul dN,fun x =>
   let v:=(V0 vf hv).2 (1-(x+b0)/L);let h:=Hb _ _ v.1 v.2
   ⟨mul_nonneg dn.le h.1,(kL (h.2.trans v.2) dn.le).trans_eq
    (mul_one_div_cancel dn.ne')⟩,fun Q=>by
   simp only[bB,mkF];rw[←mul_assoc,mul_comm dN,mul_assoc,←tsum_mul_left]
   refine congrArg _ (tsum_congr fun _ => ?_)
   rw[←mul_assoc,mul_comm dN,mul_assoc,←integral_const_mul]
   exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _=>by
    rw[mul_left_comm dN,add_right_comm _ b0])⟩
 have vb i (h:i<J-M0):0≤1-vl i∧1-vl i≤1 :=
  ⟨sub_nonneg.mpr (hvl i h).2,sub_le_self 1 (hvl i h).1⟩
 obtain⟨fAm,fAb,JAe⟩:=ff vl hvl;obtain⟨fBm,fBb,JBe⟩:=ff (1-vl ·) vb;obtain⟨PAm,PAb⟩:=eO fAm fAb
 obtain⟨hUA,cA⟩:=aQ S p u (p · ∈ AL) (fun s h=>(pp s h).1) pi up u1 ur
  hL PAm PAb zero_le_one fun x h=>by simpa using cl fAm fAb x h
 have eA d:(@filter _ (p · ∈ AL) d (range S)).image p=AL:=by convert im hAs
 have r Q (h:Q=AL):(eulerFactor Q)⁻¹*∑' a:{n // IsInSemigroup Q n},
   1/(a.1:ℝ)*(∫t in Set.Ioi 0,exp (-t)*mkF vl (log a.1+t))=dN*JA:=by
  subst h;exact(JAe Q).symm
 have fc (Q:Finset ℕ) (d:DecidablePred (p · ∈ Q)) :
   @filter _ (p · ∈ Q) d (range S)=(range S).filter (p · ∈ Q):=by ext;simp
 have cA2:=(abs_le.mp cA).2;rw[one_mul,r _ (eA _)] at cA2
 have sb1 (Q:Finset ℕ) (d:DecidablePred (p · ∈ Q)) :
   (∑s ∈ @filter _ (p · ∈ Q) d (range S),1/(p s:ℝ)^2)≤d0*e1/4:=by
  rw[fc Q d];exact(sum_le_sum_of_subset_of_nonneg (filter_subset ..)
   fun _ _ _=>by positivity).trans (hsq.trans hY2)
 have sb2 (Q:Finset ℕ) (d:DecidablePred (p · ∈ Q)) :
   (∑s ∈ @filter _ (p · ∈ Q) d (range S),1/(p s:ℝ) *
    max |u s*L-log (p s)| |u (s+1)*L-log (p s)|)≤yc:=by
  rw[fc Q d];exact(sum_le_sum_of_subset_of_nonneg (filter_subset ..)
   fun _ _ _=>by positivity).trans hcs
 obtain⟨ss,hss',hAs'⟩:=fH (c:=dN*(JA-e1)) (er:=dN*e1) hUA hL (mod_cast hD1)
  (eD.trans (by linarith[mul_pos hd0 he1])) fAm fAb
  (by rw[mul_sub]
      linarith only[cA2,sb1 AL (Classical.decPred _),(sb2 AL (Classical.decPred _)).trans c1,
       de])
 have Bp r (h:r∈BL):Nat.Prime r:=(mem_filter.mp (hBs h)).2.1
 have Ba ta (ht:0<ta) (htD:ta≤exp (-(D:ℝ))*u 0) :
   a4 (Set.Ioc ta (u 0)∪⋃s∈(range S).filter (p · ∈ BL),Set.Ioc (u s) (u (s+1))) ∧
   dN*(JB-4*e1)≤a3 (Set.Ioc ta (u 0)∪⋃s∈(range S).filter (p · ∈ BL),
    Set.Ioc (u s) (u (s+1))) fun w=>mkF (1-vl ·) (w*L+ss):=by
  let fs x:=mkF (1-vl ·) (x+ss);have fsm:Measurable fs:=fBm.comp (by fun_prop)
  obtain⟨hIU,cB⟩:=fK S p u (p · ∈ BL) (fun s h=>(pp s h).1) pi up u1 ur D ht htD hL fsm
   fun _=>fBb _
  have eB d:(@filter _ (p · ∈ BL) d (range S)).image p=BL:=by convert im hBs
  rw[eB _] at cB
  have u0:=up 0 S.zero_le;have u01:=u1 0 S.zero_le;have lY:0<log Y:=by
   linarith[mul_pos u0 hL]
  have b3:=((kL (sb2 BL (Classical.decPred _)) (by positivity)).trans
  (kR
   (div_le_div_of_nonneg_left zero_le_two (by positivity) (mul_assoc (exp (-(D:ℝ))) (u 0) L ▸
    kL u0l (exp_pos _).le)) ((by positivity : (0:ℝ)≤∑s∈range S,
     1/(p s:ℝ)*max |u s*L-log (p s)| |u (s+1)*L-log (p s)|).trans hcs))).trans
   ((by field_simp;ring : _=4*yc/(exp (-(D:ℝ))*log Y)).trans_le c2)
  have JBb:0≤dN*JB∧dN*JB≤1:=(JBe BL).symm▸(cY Bp fun _=>(eO fBm fBb).2 _).2
  let qB v:=bB BL fun n=>fs (log n+v*L)
  have qBm:Measurable qB:=eR Bp (fun _=>fsm.comp (by fun_prop)) fun _ _=>fBb _
  have qBb v:0≤qB v∧qB v≤1:=(cY Bp fun _=>fBb _).2
  have tv:=cj D ht u0 u01 htD (M:=fun v=>qB v-dN*JB) (R:=R2*u 0)
   (ε_tv:=d0*e1/2) (by positivity) (by positivity) (qBm.sub measurable_const)
   (fun v=>abs_le.mpr ⟨by linarith[(qBb v).1],by linarith[(qBb v).2]⟩) fun d hd v v0 vR=>by
    set ud:=exp (-(d:ℝ))*u 0;let Id:=Set.Ioc (exp (-1)*ud) ud
    have eu:0<exp (-1)*ud:=by positivity
    have e1':exp (-((d+1:ℕ):ℝ))*u 0=exp (-1)*ud:=by
     simp only[ud,←mul_assoc,←exp_add];congr 2;push_cast;ring
    have hId:=a6 eu ((mul_le_of_le_one_left u0.le (exp_le_one_iff.mpr
     (neg_nonpos.mpr d.cast_nonneg))).trans u01)
    have iv:=(af hId).1
    rw[e1',setIntegral_congr_fun measurableSet_Ioc fun _ _=>mul_sub ..,
     integral_sub (f:=fun r=>1/r*qB (r+v)) (g:=fun r=>1/r*(dN*JB))
      (iv.mono' ((measurable_one.div measurable_id).mul (qBm.comp
      (measurable_id.add_const v))).aestronglyMeasurable (ae_restrict_of_forall_mem
      measurableSet_Ioc fun r m=>(Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.mpr
      (eu.trans m.1).le) (qBb _).1)).trans_le (mul_le_of_le_one_right (one_div_nonneg.mpr
       (eu.trans m.1).le) (qBb _).2))) (iv.mul_const _),integral_mul_const,show (∫r in Id,
      1/r)=1 by change a9 Id=1;rw[aS eu (mul_le_of_le_one_left
      (by positivity) (exp_le_one_iff.mpr (by norm_num))),div_mul_eq_div_div_swap,
      div_self (by positivity : ud≠0),one_div,←exp_neg,neg_neg,log_exp],one_mul,fM Bp hId
      (G:=fun n r=>fs (log n+(r+v)*L)) (fun _=>fsm.comp (by fun_prop))
      fun _ _=>fBb _,JBe BL,congrArg (bB BL) (funext fun n =>
      (setIntegral_congr_fun measurableSet_Ioc fun r _ =>
       congrArg (1/r*mkF (1-vl ·) ·) (by ring)).trans
      (aP (by positivity) hL (g:=fun y =>
       mkF (1-vl ·) (log n+y+(v*L+ss)))))]
    exact tvB (v*L+ss) (exp (-1)*ud*L) ((abs_of_nonneg
     (add_nonneg (mul_nonneg v0 hL.le) hss'.1)).trans_le (by
     linarith[hss'.2,(kR vR hL.le).trans (mul_assoc R2 (u 0) L ▸
      kL u0h (by positivity))]))
     (by rw[←e1',mul_assoc,mul_left_comm (1/2:ℝ),mul_assoc (exp _)]
         exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hd))) u0l (by positivity)
          (exp_pos _).le) (by rw[←e1',mul_assoc];exact(mul_le_of_le_one_left
       (by positivity) (exp_le_one_iff.mpr
       (neg_nonpos.mpr (Nat.cast_nonneg _)))).trans u0h) _ fBm fBb
  have hIt:=a6 ht u01
  have tl:=(cM ht (htD.trans_lt (mul_lt_of_lt_one_left u0 (exp_lt_one_iff.mpr
   (neg_lt_zero.mpr (mod_cast hD1))))) ((ub 0 S.zero_le).2.trans_lt (by linarith))
   (by dsimp[R2];linarith : 0<R2)).trans (by simpa[R2] using eD)
  simp_rw[sub_eq_add_neg (qB _)] at tv
  rw[b8 hIt qBm measurable_const zero_le_one (fun v=>(abs_of_nonneg
   (qBb v).1).trans_le (qBb v).2) (fun _=>(abs_neg _).trans_le ((abs_of_nonneg JBb.1).trans_le
   JBb.2)),aT hIt,eI hIt Bp (G:=fun n v=>fs (log n+v*L))
    (fun _=>fsm.comp (by fun_prop)) fun _ _=>fBb _] at tv
  have h01:=mul_le_of_le_one_left (div_nonneg (mul_nonneg hd0.le he1.le) zero_le_two)
   (sub_le_self 1 (exp_pos (-(D:ℝ))).le)
  have c1':=cB.trans (add_le_add (add_le_add le_rfl (sb1 BL (Classical.decPred _))) b3)
  have c2':bB BL (fun n=>a3 (Set.Ioc ta (u 0)) fun v=>fs (log n+v*L)) -
    a3 (Set.Ioc ta (u 0)∪⋃s∈(range S).filter (p · ∈ BL),Set.Ioc (u s) (u (s+1)))
     (fun w=>mkF (1-vl ·) (w*L+ss))≤exp (-(D:ℝ))+d0*e1/4+d0*e1/4:=by
   have eU:(⋃s ∈ @filter _ (p · ∈ BL) (Classical.decPred _) (range S),Set.Ioc (u s)
    (u (s+1)))=⋃s∈(range S).filter (p · ∈ BL),Set.Ioc (u s) (u (s+1)):=by ext;simp
   dsimp only[fs] at c1';rwa[eU] at c1'
  exact⟨by convert hIU using 2;ext;simp,by
   rw[mul_sub];linarith only[c2',tl,eD,de,(abs_le.mp tv).1,h01,mul_pos dn he1]⟩
 set sh:=(b0+ss)/L;have shl:sh≤(b0+D)/L:=kD (add_le_add le_rfl hss'.2) hL.le
 have : 0≤ sh∧sh≤1/4:=⟨by linarith[hss'.1,div_nonneg (add_nonneg hb0 hss'.1) hL.le],
  shl.trans (hss.trans (min_le_left ..))⟩
 let lm:=(1-sh)⁻¹;have l1:1≤lm:=(one_le_inv₀ (by linarith)).mpr (by linarith)
 have l43:lm≤4/3:=(inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
 have lp:0<lm:=by linarith
 have Jp:(0:ℝ)<J:=mod_cast hMJ.bot_lt
 have d1:lm*dN<1:=by nlinarith
 set K := ⌈(J:ℝ)/lm⌉₊;let H:=K-M0;let zh i:=if i<H then lm*z0 i else 1
 have MK:M0<K:=Nat.cast_lt.mp (((lt_div_iff₀ lp).mpr (by
  rw[show (M0:ℝ)*lm=lm*dN*J by rw[hnd];field_simp];nlinarith)).trans_le
  (Nat.le_ceil _))
 have KJ:K≤J:=Nat.ceil_le.mpr (div_le_self Jp.le l1)
 have sd vf w (_:lm*dN<w) (w1:w≤1):stepFun H zh vf w=stepFun (J-M0) z0 vf (w/lm)
  := by
  unfold stepFun;rw[show J-M0=H+(J-M0-H) by omega,sum_range_add,add_eq_left.mpr
   (sum_eq_zero fun x _=>if_neg fun h=>((kD w1 lp.le).trans
    ((div_le_div_iff₀ lp Jp).mpr (by linarith[(div_le_iff₀ lp).mp ((Nat.le_ceil _).trans
     (mod_cast (by omega):(K:ℝ)≤(M0+(H+x):ℕ)))]))).not_gt h.1)]
  refine sum_congr rfl fun i hi=>if_congr ?_ rfl rfl
  rw[lt_div_iff₀ lp,div_le_iff₀ lp,mul_comm (z0 i),mul_comm (z0 (i+1))]
  simp only[zh,if_pos (mem_range.mp hi)];split_ifs with g;· rfl
  exact⟨fun h=>⟨h.1,h.2.trans (by
   have hi':=mem_range.mp hi;dsimp only[z0]
   rw[show M0+(i+1)=K by omega,←mul_div_assoc]
   exact(one_le_div Jp).mpr (by linarith[(div_le_iff₀ lp).mp (Nat.le_ceil ((J:ℝ)/lm))]))⟩,
   fun h=>⟨h.1,w1⟩⟩
 have io a b:(lm * ·) '' Set.Ioc a b=Set.Ioc (lm*a) (lm*b):=Set.ext fun y =>
  ⟨fun ⟨_,⟨a,b⟩,e⟩=>⟨e▸mul_lt_mul_of_pos_left a lp,e▸kL b lp.le⟩,
   fun ⟨a,b⟩=>⟨y/lm,⟨(lt_div_iff₀ lp).mpr (by linarith),(div_le_iff₀ lp).mpr (by linarith)⟩,
    mul_div_cancel₀ _ lp.ne'⟩⟩
 have cd {U0} (hU:a4 U0) (s1:∀y∈U0,lm*y≤1) vf
   (hv:∀i<J-M0,0≤vf i∧vf i≤1) (Vb:∀v,0≤ stepVolterra (lm*dN) (stepFun H zh
    vf) v∧stepVolterra (lm*dN) (stepFun H zh vf) v≤1/(lm*dN))
   (Vm:Measurable (stepVolterra (lm*dN) (stepFun H zh vf))) :
   lm⁻¹*(dN⁻¹*a3 U0 fun w=>mkF vf (w*L+ss)) ≤
   a3 ((lm * ·) '' U0) fun w=>stepVolterra (lm*dN) (stepFun H zh vf) (1-w):=by
  let H0:=Hf (stepFun (J-M0) z0 vf)
  have H0b v:0≤H0 v∧H0 v≤1/dN :=
   let q:=(V0 vf hv).2 v;⟨(Hb _ v q.1 q.2).1,(Hb _ v q.1 q.2).2.trans q.2⟩
  let F1 w:=if 0≤w then lm⁻¹*H0 (1-(w*L+ss+b0)/L) else 0
  have it r x (hx:0≤x):a5 U0 r (fun w=>lm⁻¹*H0 (1-((x+w)*L+ss+b0)/L)) =
    a5 U0 r (fun w=>F1 (x+w)):=by
   induction r generalizing x with | zero=>simp[a5,F1,hx] | succ r ih =>
    rcases hU with ⟨Um,_,a,hs⟩;exact setIntegral_congr_fun Um fun u m=>congrArg (1/u * ·)
     (by simp_rw[←add_assoc x u];exact ih _ (add_nonneg hx (a.trans (hs m).1).le))
  rw[(c9 hU lp s1).2]
  dsimp only[mkF];rw[aq hU,inv_mul_cancel_left₀ dn.ne',
   ←aq hU,show a3 U0 _=a3 U0 F1 from congrArg (_ * ·)
    (tsum_congr fun r=>congrArg (_ * ·) (by simpa using it r 0 le_rfl))]
  refine aK hU (.ite measurableSet_Ici (((Hm _ (V0 vf hv).1).comp
   (f:=fun w=>1-(w*L+ss+b0)/L) (by fun_prop)).const_mul lm⁻¹) measurable_const)
   (Vm.comp (by fun_prop)) (by positivity)
   (fun w=>by
    dsimp only[F1];split_ifs;swap;· rw[abs_zero];positivity
    exact(abs_of_nonneg (mul_nonneg (by positivity) (H0b _).1)).trans_le
     ((kL (H0b _).2 (by positivity)).trans_eq
    (by rw[one_div,one_div,mul_inv_rev,mul_comm])))
   (fun _=>(abs_of_nonneg (Vb _).1).trans_le (Vb _).2) fun w=>by
    dsimp only[F1];split_ifs with hw;swap;· exact(Vb _).1
    have q:=(V0 vf hv).2 (1-(w*L+ss+b0)/L)
    have lv:lm*(1-(w*L+ss+b0)/L)=1-lm*w:=by
     rw[show 1-(w*L+ss+b0)/L=1-sh-w by
      dsimp[sh];rw[add_assoc,add_div,mul_div_cancel_right₀ w hL.ne',add_comm ss];ring,
      mul_sub,inv_mul_cancel₀ (by linarith)]
    rw[←lv,Vd _ _ lm _ l1 d1 (by linarith[lv,mul_nonneg lp.le hw])
     (sd vf)];gcongr;exact(Hb _ _ q.1 q.2).2
 have su (Q:Finset ℕ) d y (hy:y∈⋃s ∈ @filter _ (p · ∈ Q) d (range S),
   Set.Ioc (u s) (u (s+1))):lm*y≤1:=let ⟨_,m,_,b⟩:=Set.mem_iUnion₂.mp hy
  (kL (b.trans (ub _ (mem_range.mp ((@mem_filter _ _ d _ _).mp m).1)).2)
   lp.le).trans
   d1.le
 refine⟨lm,H,zh,l1,l43,by rw[inv_inv];linarith[shl.trans (hss.trans (min_le_right ..))],
  by omega,by omega,by simp[zh,show 0<H by omega,z0,hnd.symm],by simp[zh],fun i hi=>by
   simp only[zh,if_pos hi];split_ifs
   · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (mod_cast (by omega)) Jp) lp
   · dsimp only[z0];rw[mul_div_assoc',div_lt_one Jp];linarith[(lt_div_iff₀ lp).mp
      ((show M0+i=K-1 by omega)▸Nat.lt_ceil.mp (by omega):((M0+i:ℕ):ℝ)<J/lm)],
  fun Ab Am Bb Bm=>⟨?_,fun th hth htD => ?_⟩⟩
 · have q:=(kL ((le_inv_mul_iff₀ dn).mpr
     (by linarith : dN*(JA-2*e1)≤_))
    (inv_nonneg.mpr lp.le)).trans (cd hUA (su AL _) vl hvl Ab Am)
   rw[Set.image_iUnion₂,Set.iUnion₂_congr fun _ _=>io ..] at q;convert q using 2;· rfl
   ext;simp
 · obtain⟨hIU,Bs⟩:=Ba (th/lm) (div_pos hth lp) ((div_le_iff₀ lp).mpr (by linarith))
   have q:=(kL ((le_inv_mul_iff₀ dn).mpr Bs)
    (inv_nonneg.mpr lp.le)).trans (cd hIU (fun _ h=>h.elim (fun r=>(kL
     (r.2.trans (ub 0 S.zero_le).2) lp.le).trans d1.le) (su BL _ _)) _ vb Bb Bm)
   rw[Set.image_union,io,mul_div_cancel₀ th lp.ne',Set.image_iUnion₂,
    Set.iUnion₂_congr fun _ _=>io ..] at q;convert q using 3
end
section
open Finset Real MeasureTheory
open Classical in
private def kr (d : ℝ) (H : ℕ) (z vl : ℕ → ℝ) : Prop:=
 let g:=stepFun H z vl;let V:=stepVolterra d g
 (∀v,d<v→ v≤1→V v=(g v+if v≤2*d then 0 else
  ∫u in Set.Ioc d (v-d),g u*V (v-u))/v) ∧
 (∀v,(0≤V v∧V v≤1/d)∧(v≤d∨1<v→V v=0))∧Measurable V ∧
 (∀v w,d<v→ v<w→ w≤1 →
  |(if w≤2*d then (0:ℝ) else ∫u in Set.Ioc d (w-d),g u*V (w-u)) -
   (if v≤2*d then (0:ℝ) else ∫u in Set.Ioc d (v-d),g u*V (v-u))| ≤
   (H+2)/d*(w-v)) ∧
 (∀i<H,∀v w,z i<v→ v≤w→ w≤z (i+1) → |V w-V v| ≤ (H+3)/d^2*(w-v)) ∧
 ∀v,v≤1→∀e>0,∃r>0,∀u∈Set.Icc (v-r) v, |V u-V v| < e
private def cZ (d : ℝ) (H : ℕ) (z : ℕ → ℝ) (V : ℝ → ℝ) : Prop:=
 (∀u,(0≤V u∧V u≤1/d)∧(u≤d∨1<u→V u=0))∧Measurable V ∧
 (∀i<H,∀v w,z i<v→ v≤w→ w≤z (i+1) → |V w-V v| ≤ (H+3)/d^2*(w-v)) ∧
 ∀v,v≤1→∀e>0,∃r>0,∀u∈Set.Icc (v-r) v, |V u-V v| < e
private lemma bF {a b : ℝ} (h : 0 ≤ b) {p : ℕ} : p∈primesIoc a b↔Nat.Prime p∧a<p∧(p:ℝ)≤b:=by
 simp only[primesIoc,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h];exact and_rotate
private lemma dV {a b c : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) (bc : b ≤ c) :
 primesIoc a b∪primesIoc b c=primesIoc a c:=ext fun r=>by
 simp only[mem_union,bF (ha.trans ab),bF ((ha.trans ab).trans bc)]
 exact⟨(·.elim (fun ⟨p,x,y⟩=>⟨p,x,y.trans bc⟩) fun ⟨p,x,y⟩=>⟨p,ab.trans_lt x,y⟩),
  fun ⟨p,x,y⟩=>(le_or_gt (r:ℝ) b).imp (⟨p,x, ·⟩) (⟨p, ·,y⟩)⟩
private lemma eK {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
 primesLe a⊆primesLe b∧primesLe b \ primesLe a=primesIoc a b:=
 ⟨filter_subset_filter _ (range_mono (Nat.succ_le_succ (Nat.floor_mono ab))),ext fun _=>by
  simp only[mem_sdiff,primesLe,bF (ha.trans ab),mem_filter,mem_range,Nat.lt_succ_iff,
   Nat.le_floor_iff ha,Nat.le_floor_iff (ha.trans ab)]
  exact⟨fun ⟨⟨x,q⟩,y⟩=>⟨q,lt_of_not_ge (y ⟨·,q⟩),x⟩,
   fun ⟨q,y,x⟩=>⟨⟨x,q⟩,fun h=>y.not_ge h.1⟩⟩⟩
private lemma dW (c : ℝ) {k : ℕ} (hk : k ≠ 0) {e : ℝ} (he : 0 < e) :
 ∀ᶠ N:ℕ in Filter.atTop,c/log (N:ℝ)^k≤e:=
 (((by simpa using tendsto_const_nhds.mul (((Filter.tendsto_pow_atTop hk).comp
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop) :
  Filter.Tendsto (fun N:ℕ=>c*(log (N:ℝ)^k)⁻¹) .atTop (nhds 0)).eventually
  (Iio_mem_nhds he)).mono fun _ (h:_<_)=>by simpa[div_eq_mul_inv] using h.le)
private lemma dY : Filter.IsCoboundedUnder (· ≥ ·) .atTop normProd:=
 (show Filter.IsBoundedUnder (· ≤ ·) .atTop normProd from ⟨11000000,Filter.eventually_map.mpr
  ((Filter.eventually_ge_atTop 2).mono fun _ h=>(ao h).2)⟩).isCobounded_ge
private noncomputable def be (V : ℝ → ℝ) (n w : ℝ) : ℝ:=
 if w≤1 then sInf (V '' Set.Icc (w-n) (min 1 (w+n))) else 0
private lemma cF {V : ℝ → ℝ} {d n : ℝ} {H : ℕ} {z : ℕ → ℝ} (hd : 0 < d) (hn : 0 < n)
 (hV : cZ d H z V) : Measurable (be V n)∧(∀w,0≤be V n w∧be V n w≤V w∧be V n w≤1/d) ∧
 ∀w,w≤d∨1<w→ be V n w=0:=by
 rcases hV with ⟨Vb,Vm,_,Vc⟩
 have bb w:BddBelow (V '' Set.Icc (w-n) (min 1 (w+n))) :=
  ⟨0,fun _ ⟨_,_,e⟩=>e▸(Vb _).1.1⟩
 have nn w:0≤ sInf (V '' Set.Icc (w-n) (min 1 (w+n))) :=
  Real.sInf_nonneg fun _ ⟨_,_,e⟩=>e▸(Vb _).1.1
 let Q:={q : ℚ // 0≤(q:ℝ)∧(q:ℝ)≤1};have : Nonempty Q:=⟨⟨0,by simp⟩⟩
 refine⟨(show (fun w=>if w≤1 then ⨅ q:Q,V ((1-q.1)*(w-n)+q.1*min 1 (w+n))
    else 0)=be V n from funext fun w=>by
   unfold be;split_ifs with hw;swap;· rfl
   set a:=w-n;set b:=min 1 (w+n)
   have ba:0<b-a:=sub_pos.mpr (lt_min (by linarith) (by linarith))
   have bQ:BddBelow (Set.range fun q:Q=>V ((1-q.1)*a+q.1*b)) :=
    ⟨0,fun _ ⟨_,e⟩=>e▸(Vb _).1.1⟩
   refine le_antisymm (le_csInf ⟨_,a,⟨le_rfl,by linarith⟩,rfl⟩ fun _ ⟨u,hu,e⟩=>e ▸ ?_)
    (le_ciInf fun q=>csInf_le (bb w) ⟨_,⟨by nlinarith[q.2],by nlinarith[q.2]⟩,rfl⟩)
   rcases eq_or_lt_of_le hu.1 with rfl | au;· exact(ciInf_le bQ ⟨0,by simp⟩).trans_eq (by simp)
   refine le_of_forall_pos_le_add fun e he => ?_
   obtain⟨r,hr,lc⟩:=Vc u (hu.2.trans (min_le_left ..)) e he
   obtain⟨q,q1,q2⟩:=exists_rat_btwn (max_lt (div_pos (sub_pos.mpr au) ba)
    (div_lt_div_of_pos_right (by linarith) ba):max 0 ((u-r-a)/(b-a))<(u-a)/(b-a))
   exact(ciInf_le bQ ⟨q,(le_max_left ..).trans q1.le,q2.le.trans ((div_le_one ba).mpr
    (by linarith[hu.2]))⟩).trans (by linarith[(abs_lt.mp (lc ((1-q)*a+q*b)
     ⟨by linarith[(div_lt_iff₀ ba).mp ((le_max_right ..).trans_lt q1)],
      by linarith[(lt_div_iff₀ ba).mp q2]⟩)).2]))▸Measurable.ite measurableSet_Iic
   (.iInf fun _=>Vm.comp (by fun_prop)) measurable_const,
  fun w=>by
   unfold be;split_ifs with hw;swap;· exact⟨le_rfl,(Vb w).1.1,by positivity⟩
   have h:=csInf_le (bb w) ⟨w,⟨by linarith,le_min hw (by linarith)⟩,rfl⟩
   exact⟨nn w,h,h.trans (Vb w).1.2⟩,
  fun w=>(·.elim (fun h=>by
   unfold be;split_ifs;swap;· rfl
   exact le_antisymm ((csInf_le (bb w) ⟨w-n,⟨le_rfl,le_min (by linarith) (by linarith)⟩,
    rfl⟩).trans_eq ((Vb _).2 (.inl (by linarith)))) (nn w)) fun h=>if_neg h.not_ge)⟩
open Classical in
private lemma eL {Q1 Q2 S1 : Finset ℕ} (hd : Disjoint Q1 Q2) {X : ℝ} (hX : 0 ≤ X)
 (hS : S1 ⊆ semigroupLe Q1 X) : (∑a∈S1,semigroupCount Q2 (X/a))≤ semigroupCount (Q1∪Q2) X:=by
 have m0 {Q Y a} (h:a∈semigroupLe Q Y):0<a∧a ≤ ⌊Y⌋₊ ∧ a.primeFactors⊆Q :=
  let ⟨i,f⟩:=mem_filter.mp h;⟨(mem_Icc.mp i).1,(mem_Icc.mp i).2,f⟩
 have cp {a b:ℕ} (ha:0<a) (hb:0<b) (pa:a.primeFactors⊆Q1) (pb:b.primeFactors⊆Q2) :
   a.Coprime b:=Nat.coprime_of_dvd fun _ q c d=>disjoint_left.mp hd
    (pa (Nat.mem_primeFactors.mpr ⟨q,c,ha.ne'⟩)) (pb (Nat.mem_primeFactors.mpr ⟨q,d,hb.ne'⟩))
 unfold semigroupCount;rw[←Nat.cast_sum];refine Nat.cast_le.mpr ?_
 refine((sum_congr rfl fun _ h=>(card_image_of_injective _
   (mul_right_injective₀ (m0 (hS h)).1.ne')).symm).trans (card_biUnion fun _ h1 _ h2 ne =>
   disjoint_left.mpr fun _ n1 n2=>by
    rcases mem_image.mp n1 with ⟨b1,w1,rfl⟩;rcases mem_image.mp n2 with ⟨b2,w2,e⟩
    obtain⟨p1,_,f1⟩:=m0 (hS h1);obtain⟨p2,_,f2⟩:=m0 (hS h2)
    exact ne (Nat.dvd_antisymm ((cp p1 (m0 w2).1 f1 (m0 w2).2.2).dvd_of_dvd_mul_right ⟨b1,e⟩)
     ((cp p2 (m0 w1).1 f2 (m0 w1).2.2).dvd_of_dvd_mul_right ⟨b2,e.symm⟩))).symm).trans_le
  (card_le_card fun _ hn=>by
  rcases mem_biUnion.mp hn with ⟨a,ha,na⟩;rcases mem_image.mp na with ⟨b,hb,rfl⟩
  obtain⟨a0,_,pa⟩:=m0 (hS ha);obtain⟨b0,bx,pb⟩:=m0 hb
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos a0 b0,Nat.le_floor (by
   rw[Nat.cast_mul,mul_comm]
   exact(le_div_iff₀ (mod_cast a0:(0:ℝ)<a)).mp ((Nat.cast_le.mpr bx).trans
    (Nat.floor_le (by positivity))))⟩,Nat.primeFactors_mul a0.ne' b0.ne' ▸
   union_subset (pa.trans subset_union_left) (pb.trans subset_union_right)⟩)
private lemma fN {e1 d0 dh u0 R1 A0 B0 : ℝ} {D H : ℕ} {zh : ℕ → ℝ} {UA UB0 : Set ℝ}
 {VA VB : ℝ → ℝ} (he1 : 0 < e1) (hd0 : 0 < d0) (hdh : 0 < dh) (hdl : d0 / 2 ≤ dh)
 (hu0 : 0 < u0) (hu1 : u0 ≤ 1) (hR1 : 1 ≤ R1) (hH : 1 ≤ H) (eD : exp (-(D : ℝ)) ≤ d0 * e1 / 4)
 (z0 : zh 0 = dh) (zH : zh H = 1) (zl : ∀ i < H, zh i < zh (i + 1)) (hUA : a4 UA)
 (hUB0 : a4 UB0) (usb : ∀ x ∈ UB0, u0 < x) (hVA : cZ dh H zh VA) (hVB : cZ dh H zh VB)
 (hA : A0 ≤ a3 UA fun w => VA (1 - w))
 (hB : ∀ t, 0 < t → t ≤ exp (-(D : ℝ)) * u0 → B0 ≤ a3 (Set.Ioc t u0 ∪ UB0) fun w => VB (1 - w)) :
 ∃t,0<t∧t≤exp (-(D:ℝ))*u0∧2*R1*t<dh/4 ∧ A0-e1≤a3 UA (fun y=>be VA (2*R1*t) (1-y)) ∧
 B0-2*e1≤a3 (Set.Ioc t u0∪UB0) fun y=>be VB (2*R1*t) (1-y):=by
 classical
 set B:=1/dh;have Bp:0<B:=by positivity
 let Dp:=(range H).image zh;set LL:=((H:ℝ)+3)/dh^2;have Lp:0<LL:=by positivity
 have zm i j (ij:i≤j) (jH:j≤H):zh i≤zh j:=by
  induction ij with | refl=>rfl | @step m _ ih=>exact(ih (by omega)).trans (zl m jH).le
 have lip {V n w} (hV:cZ dh H zh V) (hn:0<n) (hf:∀d∈Dp,n < |w-d|) :
   V w≤be V n w+LL*n:=by
  by_cases hw:w≤dh∨1<w
  · exact(hV.1 w).2 hw▸add_nonneg ((cF hdh hn hV).2.1 w).1 (by positivity)
  rcases hV with ⟨Vb,_,Vl,_⟩
  have w1:w≤1:=le_of_not_gt (hw ∘ .inr);let Si:=(range H).filter (zh · < w)
  have ne:Si.Nonempty:=⟨0,mem_filter.mpr ⟨mem_range.mpr hH,z0▸lt_of_not_ge (hw ∘ .inl)⟩⟩
  obtain⟨ir,zi⟩:=mem_filter.mp (Si.max'_mem ne);have iH:=mem_range.mp ir;set i:=Si.max' ne
  have wi:w≤zh (i+1):=if h:i+1<H then le_of_not_gt fun g =>
   (Si.le_max' _ (mem_filter.mpr ⟨mem_range.mpr h,g⟩)).not_gt i.lt_succ_self
   else by rwa[show i+1=H by omega,zH]
  have fj j (h:j<H):n < |w-zh j| := hf _ (mem_image_of_mem _ (mem_range.mpr h))
  have lo:zh i<w-n:=by linarith[abs_of_pos (sub_pos.mpr zi)▸fj i iH]
  have hi:min 1 (w+n)≤zh (i+1):=if h:i+1<H then (min_le_right ..).trans
   (by linarith[abs_of_nonpos (sub_nonpos.mpr wi)▸fj _ h])
   else zH.symm▸(show i+1=H by omega)▸min_le_left ..
  rw[be,if_pos w1,←sub_le_iff_le_add]
  refine le_csInf ⟨_,w,⟨by linarith,le_min w1 (by linarith)⟩,rfl⟩ fun _ ⟨u,hu,e⟩=>e ▸ ?_
  have hl : |V w-V u| ≤ LL * |w-u| := (le_total u w).elim
   (fun h=>by rw[abs_of_nonneg (sub_nonneg.mpr h)];exact Vl i iH u w (lo.trans_le hu.1) h wi)
   fun h=>by
    rw[abs_sub_comm,abs_sub_comm w u,abs_of_nonneg (sub_nonneg.mpr h)]
    exact Vl i iH w u zi h (hu.2.trans hi)
  linarith[(abs_le.mp hl).2,kL (abs_le.mpr
   ⟨by linarith[hu.2.trans (min_le_right ..)],by linarith[hu.1]⟩ : |w-u| ≤ n) Lp.le]
 let ns (k:ℕ):=dh/4*((k:ℝ)+2)⁻¹;have np k:0<ns k:=by positivity
 have nt:Filter.Tendsto ns .atTop (nhds 0):=by
  simpa[ns] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
   (tendsto_const_nhds (x:=(2:ℝ))))).const_mul (dh/4)
 have pA k:=cF hdh (np k) hVA
 rcases Filter.eventually_atTop.mp ((aX hUA (g:=fun k y=>be VA (ns k)
  (1-y)) (F:=fun y=>VA (1-y)) Bp.le (fun k=>(pA k).1.comp (by fun_prop))
  (hVA.2.1.comp (by fun_prop)) (fun k _=>(abs_of_nonneg ((pA k).2.1 _).1).trans_le
   ((pA k).2.1 _).2.2) (fun _=>(abs_of_nonneg (hVA.1 _).1.1).trans_le (hVA.1 _).1.2)
  (Dp.image (1 - ·)) (fun _ hs=>by
   rcases mem_image.mp hs with ⟨_,d,rfl⟩;rcases mem_image.mp d with ⟨i,m,rfl⟩
   linarith[zH▸(zl i (mem_range.mp m)).trans_le (zm _ H (mem_range.mp m) le_rfl)])
  fun y hy=>Metric.tendsto_nhds.mpr fun e he=>by
   rcases eq_or_ne y 0 with rfl | _
   · obtain⟨r,hr,lc⟩:=hVA.2.2.2 1 le_rfl (e/2) (half_pos he)
     exact(nt.eventually (gt_mem_nhds hr)).mono fun k hk=>Real.dist_eq _ _▸abs_lt.mpr
      ⟨by change -e<be VA (ns k) (1-0)-VA (1-0);rw[sub_zero,be,if_pos le_rfl]
          linarith[show VA 1-e/2≤ sInf (VA '' Set.Icc (1-ns k) (min 1 (1+ns k))) from
           le_csInf ⟨_,1,⟨by linarith[np k],le_min le_rfl (by linarith[np k])⟩,rfl⟩
            fun _ ⟨u,hu,q⟩=>q▸by linarith[(abs_lt.mp (lc u ⟨by linarith[hu.1],
             hu.2.trans (min_le_left ..)⟩)).1]],
       by linarith[((pA k).2.1 (1-0)).2.1]⟩
   · exact((Dp.eventually_all.mpr fun d hd=>nt.eventually (gt_mem_nhds (abs_pos.mpr
      fun h:1-y-d=0=>hy (mem_image.mpr ⟨d,hd,by linarith⟩)))).and
      (nt.eventually (gt_mem_nhds (div_pos (half_pos he) Lp)))).mono fun k ⟨h1,h2⟩ =>
      Real.dist_eq _ _▸abs_lt.mpr ⟨by linarith[lip hVA (np k) h1,(lt_div_iff₀ Lp).mp h2],
       by linarith[((pA k).2.1 (1-y)).2.1]⟩).eventually (lt_mem_nhds (sub_lt_self _ he1)))
  with ⟨kA,hkA⟩
 set uD:=exp (-(D:ℝ))*u0;have uDp:0<uD:=by positivity
 set m0:=min (min (ns kA) (dh/8)) (min (e1/LL) (d0*e1*uD/(8*H)))
 set t:=min uD (m0/(2*R1));have t0:0<t:=by have := np kA;positivity
 have tD:t≤uD:=min_le_left ..;set n0:=2*R1*t;have hn0:0<n0:=by positivity
 have nm:n0≤ m0:=(le_div_iff₀' (by positivity)).mp (min_le_right ..)
 have m1:=nm.trans (min_le_left ..);have m2:=nm.trans (min_le_right ..)
 obtain⟨hAm,hAb,_⟩:=cF hdh hn0 hVA;obtain⟨hBm,hBb,_⟩:=cF hdh hn0 hVB
 refine⟨t,t0,tD,by linarith[m1.trans (min_le_right ..)],
  (by linarith[hkA kA le_rfl]:_≤a3 UA fun y=>be VA (ns kA) (1-y)).trans
   (aK hUA ((pA kA).1.comp (by fun_prop)) (hAm.comp (by fun_prop)) Bp.le
   (fun _=>(abs_of_nonneg ((pA kA).2.1 _).1).trans_le ((pA kA).2.1 _).2.2)
   (fun _=>(abs_of_nonneg (hAb _).1).trans_le (hAb _).2.2) fun y=>by
   have := m1.trans (min_le_left ..);unfold be;split_ifs with hw;swap;· rfl
   exact csInf_le_csInf ⟨0,fun _ ⟨_,_,e⟩=>e▸(hVA.1 _).1.1⟩ ⟨_,1-y,⟨by linarith,
    le_min hw (by linarith)⟩,rfl⟩ (Set.image_mono (Set.Icc_subset_Icc (by linarith)
    (min_le_min_left 1 (by linarith))))), ?_⟩
 let bd (y:ℝ):ℝ:=if ∃d∈Dp, |1-y-d| ≤ n0 then 1 else 0
 have bm:Measurable bd := .ite ((show {y | ∃d∈Dp, |1-y-d| ≤ n0} =
   ⋃d∈Dp,Set.Icc (1-d-n0) (1-d+n0) from Set.ext fun _=>by
   change(∃d∈Dp,_)↔_;simp only[Set.mem_iUnion,Set.mem_Icc,abs_le]
   exact⟨fun ⟨d,m,a,b⟩=>⟨d,m,by linarith,by linarith⟩,
    fun ⟨d,m,a,b⟩=>⟨d,m,by linarith,by linarith⟩⟩) ▸
  Dp.measurableSet_biUnion fun _ _=>measurableSet_Icc) measurable_const measurable_const
 have bb y:0≤bd y∧bd y≤1 ∧ |bd y| ≤ 1:=by dsimp[bd];split_ifs <;> norm_num
 set UB:=Set.Ioc t u0∪UB0;have hUB:=aE (a6 t0 hu1) hUB0
 have d1:uD≤u0:=mul_le_of_le_one_left hu0.le (exp_le_one_iff.mpr (by simp))
 have hID:=a6 uDp hu1;have hRs:=aE (a6 t0
  (d1.trans hu1)) hUB0
 have sb:a3 UB bd≤d0*e1/2:=by
  rw[show UB=(Set.Ioc t uD∪UB0)∪Set.Ioc uD u0 by
    rw[Set.union_right_comm,Set.Ioc_union_Ioc_eq_Ioc tD d1],
   a7 hRs hID (Set.disjoint_left.mpr fun _ w i =>
    w.elim (·.2.not_gt i.1) fun h=>i.2.not_gt (usb _ h)) bm zero_le_one fun y=>(bb y).2.2]
  have sh:=ax hID bm zero_le_one fun y=>(bb y).2.2
  refine(aK hRs sh.1 measurable_const (B:=1+d0*e1/2) (by positivity)
   (fun z=>(abs_of_nonneg (aw hID fun _=>(bb _).1)).trans_le
    (((le_abs_self _).trans (sh.2 z)).trans (by linarith[mul_pos hd0 he1])))
   (fun _=>(abs_of_nonneg (by positivity)).trans_le (by linarith[mul_pos hd0 he1]))
   fun z => ?_).trans_eq (aT hRs _)
  refine(congrArg (a3 _) (funext fun v=>if_congr ⟨fun ⟨d,m,h⟩=>⟨1-d-z,
   mem_image_of_mem _ m,by rwa[show v-(1-d-z) = -(1-(z+v)-d) by ring,abs_neg]⟩,
   fun ⟨_,x,h⟩=>let ⟨d,m,e⟩:=mem_image.mp x;⟨d,m,by rwa[show 1-(z+v)-d =
    -(v-(1-d-z)) by ring,abs_neg,e]⟩⟩ rfl rfl)).trans_le
   ((bX D hu0 hu1 hn0.le (Dp.image (1 - · - z))).trans ?_)
  have ch:((Dp.image (1 - · - z)).card:ℝ)≤H :=
   mod_cast card_image_le.trans (card_image_le.trans (card_range H).le)
  linarith[eD,(div_le_iff₀ uDp).mpr (show 2*(H:ℝ)*n0≤d0*e1/4*uD by
   linarith[(le_div_iff₀' (by positivity : (0:ℝ)<8*H)).mp (m2.trans (min_le_right ..))]),
   (by gcongr : 2*((Dp.image (1 - · - z)).card:ℝ)*n0/uD≤2*H*n0/uD)]
 have hm:=eP hUB (F:=fun y=>VB (1-y)) (G:=fun y=>be VB n0 (1-y)+B*bd y)
  (B:=2*B) (by positivity) (show 0≤LL*n0 by positivity) (hVB.2.1.comp (by fun_prop))
  ((hBm.comp (by fun_prop)).add (bm.const_mul B))
  (fun _=>⟨(hVB.1 _).1.1,(hVB.1 _).1.2.trans (by linarith)⟩)
  (fun y=>⟨by have := (hBb (1-y)).1;have := (bb y).1;positivity,
   by linarith[(hBb (1-y)).2.2,mul_le_of_le_one_right Bp.le (bb y).2.1]⟩) fun y=>by
   by_cases h:∃d∈Dp, |1-y-d| ≤ n0
   · simp only[bd,if_pos h,mul_one];linarith[(hVB.1 (1-y)).1.2,(hBb (1-y)).1,
      mul_pos Lp hn0]
   · simp only[bd,if_neg h,mul_zero,add_zero]
     exact lip hVB hn0 fun d m=>lt_of_not_ge fun g=>h ⟨d,m,g⟩
 rw[b8 hUB (F:=fun y=>be VB n0 (1-y)) (G:=fun y=>B*bd y)
  (hBm.comp (by fun_prop)) (bm.const_mul B) Bp.le
  (fun _=>(abs_of_nonneg (hBb _).1).trans_le (hBb _).2.2) (fun y=>(abs_of_nonneg
   (mul_nonneg Bp.le (bb y).1)).trans_le (mul_le_of_le_one_right Bp.le (bb y).2.1)),
  aq hUB] at hm
 linarith[hB t t0 tD,(le_div_iff₀' Lp).mp (m2.trans (min_le_left ..)),
  (kL sb Bp.le).trans (by rw[one_div_mul_eq_div,div_le_iff₀ hdh];nlinarith:B*(d0*e1/2)≤e1)]
open Classical in
private lemma eF {dh s0 n0 e1 : ℝ} {N : ℕ} (hd : 0 < dh) (he : 0 < e1) (hN : (1 : ℝ) < N)
 {Q2 Q3 : Finset ℕ} {ps gf : ℝ → ℝ} {I0 : ℝ} (hQ : ∀ r ∈ Q2, Nat.Prime r) (dj : Disjoint Q2 Q3)
 (gb : ∀ x, 0 ≤ gf x ∧ gf x ≤ 1 / dh)
 (gz : ∀ x x1, 0 ≤ x1 → x1 + s0 ≤ 3 * n0 / 4 → (1 - x - x1 < 0 → gf x = 0) ∧
 (0 ≤ 1 - x - x1 → gf x ≤ aJ dh ps s0 (1 - x - x1)))
 (z3 : ∀ w ∈ Set.Icc (0 : ℝ) 1, aJ dh ps s0 w - e1 ≤
 log N / (N : ℝ) ^ w * semigroupCount Q3 ((N : ℝ) ^ w))
 (cp : I0 + e1 ≤ bB Q2 fun a => gf (log a / log N)) {k : ℕ} (hk : 1 ≤ k)
 (kx : log k / log N + s0 ≤ 3 * n0 / 4) :
 eulerFactor Q2*I0*((N:ℝ)/(k*log N))≤ semigroupCount (Q2∪Q3) ((N:ℝ)/k):=by
 have Np:=zero_lt_one.trans hN;have lN:=log_pos hN;have kp:(0:ℝ)<k:=mod_cast hk
 set X:=(N:ℝ)/k;have Xp:=div_pos Np kp;set x1:=log k/log N
 have x0:0≤x1:=div_nonneg (log_nonneg (mod_cast hk)) lN.le
 obtain⟨s2,Ee⟩:=ah hQ;let mx (a:ℕ):=max 0 (gf (log a/log N)-e1)
 have sb {f:ℕ→ℝ} (hf:∀n,0≤f n∧f n≤1/dh) :
   Summable fun a:{n // IsInSemigroup Q2 n}=>1/(a.1:ℝ)*f a.1 :=
  (s2.mul_right (1/dh)).of_nonneg_of_le (fun a=>mul_nonneg (by positivity) (hf a).1)
   fun a=>kL (hf a).2 (by positivity)
 have sg:=sb fun n=>gb (log n/log N)
 have sm:=sb (f:=mx) fun n=>⟨le_max_left ..,max_le (by positivity)
  (by linarith[(gb (log n/log N)).2])⟩
 have lt:=(sg.sub (s2.mul_right e1)).tsum_le_tsum (fun a=>mul_sub (1/(a.1:ℝ)) _ _ ▸
  kL (le_max_right ..) (by positivity)) sm
 rw[sg.tsum_sub (s2.mul_right e1),tsum_mul_right,Ee,fQ (f:=fun n=>1/(n:ℝ)*mx n)
  fun b hb=>by
   have h:=(div_lt_div_iff_of_pos_right lN).mpr (log_div Np.ne' kp.ne'▸log_lt_log Xp hb)
   rw[sub_div,div_self lN.ne'] at h;simp[mx,(gz _ x1 x0 kx).1 (by linarith),he.le]] at lt
 refine((by dsimp[X];ring : _=X/log N*(eulerFactor Q2*I0)).trans_le
  ((kL (by linarith[(le_inv_mul_iff₀ (aa hQ)).mp cp])
   (by positivity)).trans ?_)).trans (by exact_mod_cast eL dj Xp.le Subset.rfl)
 rw[mul_sum];refine sum_le_sum fun a ha => ?_
 obtain⟨a1,a2⟩:=mem_Icc.mp (mem_filter.mp ha).1;have ap:(0:ℝ)<a:=mod_cast a1;set w:=1-log a/log N-x1
 have Nw:(N:ℝ)^w=X/a:=by
  rw[rpow_sub Np,rpow_sub Np,rpow_one,rpow_def_of_pos Np,mul_div_cancel₀ _ lN.ne',exp_log ap,
   rpow_def_of_pos Np,mul_div_cancel₀ _ lN.ne',exp_log kp,div_right_comm]
 have w0:0≤w:=by
  have := (div_le_div_iff_of_pos_right lN).mpr (log_div Np.ne' kp.ne'▸log_le_log ap
   ((Nat.cast_le.mpr a2).trans (Nat.floor_le Xp.le)))
  rw[sub_div,div_self lN.ne'] at this;linarith
 exact(by ring : _=X/a/log N*mx a).trans_le ((kL (max_le
  (mul_nonneg (div_nonneg lN.le (by positivity)) (Nat.cast_nonneg _))
  (Nw▸(sub_le_sub_right ((gz _ x1 x0 kx).2 w0) e1).trans (z3 w ⟨w0,
   by linarith[div_nonneg (log_nonneg (mod_cast a1:(1:ℝ)≤a)) lN.le]⟩)))
  (by positivity)).trans_eq
  (by rw[←mul_assoc,div_mul_div_comm,mul_comm (X/a),div_self (by positivity),one_mul]
      unfold semigroupCount;dsimp only[X]))
open Classical in
private lemma fI {Y X th dh W mc Cm e1 : ℝ} {S : ℕ} {uh : ℕ → ℝ} {AL BL A3 B3 : Finset ℕ}
 {p : ℕ → ℕ} (hX : 1 < X) (hY : 2 ≤ Y) (YN : Y < X ^ th) (tu : th < uh 0) (d1 : dh ≤ 1)
 (ul : ∀ s < S, uh s < uh (s + 1)) (uS : uh S = dh) (ub : ∀ s ≤ S, 0 < uh s ∧ uh s ≤ dh)
 (pim : (range S).image p = primesIoc Y W) (Pd : Disjoint AL BL) (Pu : AL ∪ BL = primesIoc Y W)
 (d3 : Disjoint A3 B3) (u3 : A3 ∪ B3 = primesIoc (X ^ dh) X) (mp : 0 < mc)
 (eh : e1 < 1 / 10000) (MN : Cm / (dh * log X) ^ 4 ≤ e1)
 (hm : ∀ x : ℝ, 2 ≤ x → ∃ et, |et| ≤ Cm / log x ^ 4 ∧ mertensProd x = mc / log x * (1 + et)) :
 let A1:=primesIoc Y (X^th)
  let A2:=((range S).filter (p · ∈ AL)).biUnion fun s=>primesIoc (X^uh s) (X^uh (s+1))
  let B2:=primesIoc (X^th) (X^uh 0) ∪
   ((range S).filter (p · ∈ BL)).biUnion fun s=>primesIoc (X^uh s) (X^uh (s+1))
  (∀r∈A2,Nat.Prime r)∧(∀r∈B2,Nat.Prime r)∧Disjoint A1 (A2∪A3)∧Disjoint A2 A3 ∧
  Disjoint B2 B3∧Disjoint (A1∪A2∪A3) (B2∪B3)∧A1∪A2∪A3⊆primesIoc Y X ∧
  B2∪B3⊆primesIoc Y X ∧
  (1-e1)*mertensProd Y*mc⁻¹*dh*log X ≤
   eulerFactor A1*eulerFactor A2*eulerFactor B2:=by
 intro A1 A2 B2;have Xp:=zero_lt_one.trans hX;have rp t:=rpow_nonneg Xp.le t
 have rm {a b:ℝ} (h:a≤b):X^a≤X^b:=rpow_le_rpow_of_exponent_le hX.le h
 have um a b (ab:a≤b) (bS:b≤S):uh a≤uh b:=by
  induction ab with | refl=>rfl | @step m _ ih=>exact(ih (by omega)).trans (ul m bS).le
 have u0d:=(ub 0 S.zero_le).2;have td:=rm (tu.le.trans u0d)
 have bi {Q r} (hQ:Q⊆range S) (hr:r∈Q.biUnion fun s=>primesIoc (X^uh s)
   (X^uh (s+1))):Nat.Prime r∧X^uh 0< r∧(r:ℝ)≤X^dh:=by
  rcases mem_biUnion.mp hr with ⟨s,m,rs⟩;have sS:=mem_range.mp (hQ m)
  obtain⟨q,a,b⟩:=(bF (rp _)).mp rs
  exact⟨q,(rm (um 0 s s.zero_le sS.le)).trans_lt a,b.trans (rm (ub _ sS).2)⟩
 have r1 r (h:r∈A1):=(bF (rp _)).mp h;have r2A r (h:r∈A2):=bi (filter_subset ..) h
 have r2B r (h:r∈B2):Nat.Prime r∧X^th< r∧(r:ℝ)≤X^dh:=(mem_union.mp h).elim
  (fun g=>let ⟨q,a,b⟩:=(bF (rp _)).mp g;⟨q,a,b.trans (rm u0d)⟩) fun g =>
  let ⟨q,a,b⟩:=bi (filter_subset ..) g;⟨q,(rpow_lt_rpow_of_exponent_lt hX tu).trans a,b⟩
 have r3 r (h:r∈A3∪B3):=(bF Xp.le).mp (u3▸h)
 have dj {U V:Finset ℕ} x (a:∀r∈U,(r:ℝ)≤x) (b:∀r∈V,x< r):Disjoint U V :=
  disjoint_left.mpr fun r u v=>(a r u).not_gt (b r v)
 have x1:=dj (X^uh 0) (fun r h=>(r1 r h).2.2.trans (rm tu.le)) fun r h=>(r2A r h).2.1
 have x2:=dj (X^th) (fun r h=>(r1 r h).2.2) fun r h=>(r2B r h).2.1
 have x3:Disjoint A2 B2:=disjoint_left.mpr fun r a b=>(mem_union.mp b).elim
  (fun g=>((bF (rp _)).mp g).2.2.not_gt (r2A r a).2.1) fun b'=>by
   rcases mem_biUnion.mp a with ⟨i,hi,ra⟩;obtain⟨_,a1,a2⟩:=(bF (rp _)).mp ra
   rcases mem_biUnion.mp b' with ⟨j,hj,rb⟩;obtain⟨_,b1,b2⟩:=(bF (rp _)).mp rb
   rcases lt_trichotomy i j with h | rfl | h
   · exact(a2.trans (rm (um _ _ h (mem_range.mp (mem_filter.mp hj).1).le))).not_gt b1
   · exact disjoint_left.mp Pd (mem_filter.mp hi).2 (mem_filter.mp hj).2
   · exact(b2.trans (rm (um _ _ h (mem_range.mp (mem_filter.mp hi).1).le))).not_gt a1
 have bu k (hk:k≤S):(range k).biUnion (fun s=>primesIoc (X^uh s) (X^uh (s+1))) =
   primesIoc (X^uh 0) (X^uh k):=by
  induction k with | zero=>ext;simp[bF (rp _)] | succ k ih =>
   rw[range_add_one,biUnion_insert,union_comm,ih (by omega),
    dV (rp _) (rm (um 0 k k.zero_le (by omega))) (rm (ul k hk).le)]
 have un:A1∪A2∪B2=primesIoc Y (X^dh):=by
  rw[show A1∪A2∪B2=(A1∪primesIoc (X^th) (X^uh 0)) ∪
    ((range S).filter (p · ∈ AL)∪(range S).filter (p · ∈ BL)).biUnion
     fun s=>primesIoc (X^uh s) (X^uh (s+1)) by
    ext;simp only[A2,B2,mem_union,mem_biUnion,or_and_right,exists_or,or_assoc,
     or_left_comm],←filter_or,filter_true_of_mem fun s m=>mem_union.mp (Pu▸pim ▸
    mem_image_of_mem p m),bu S le_rfl,uS,dV (by linarith) YN.le (rm tu.le),
   dV (by linarith) (YN.le.trans (rm tu.le)) (rm u0d)]
 have d23 {U:Finset ℕ} (h:∀r∈U,(r:ℝ)≤X^dh):Disjoint U (A3∪B3) :=
  dj (X^dh) h fun r m=>(r3 r m).2.1
 have d13:=d23 (U:=A1) fun r h=>(r1 r h).2.2.trans td
 have dA3:=d23 (U:=A2) fun r h=>(r2A r h).2.2;have dB3:=d23 (U:=B2) fun r h =>
  (r2B r h).2.2
 have s2:A1∪A2∪B2⊆primesIoc Y X:=fun _ h=>let ⟨q,a,b⟩:=(bF (rp _)).mp (un▸h)
  (bF Xp.le).mpr ⟨q,a,b.trans ((rm d1).trans_eq (rpow_one X))⟩
 have s3:A3∪B3⊆primesIoc Y X:=fun _ h=>let ⟨q,a,b⟩:=r3 _ h
  (bF Xp.le).mpr ⟨q,(YN.trans_le td).trans a,b⟩
 refine⟨fun r h=>(r2A r h).1,fun r h=>(r2B r h).1,
  disjoint_union_right.mpr ⟨x1,d13.mono_right subset_union_left⟩,
  dA3.mono_right subset_union_left,dB3.mono_right subset_union_right,
  disjoint_union_right.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨x2,x3⟩,
   (dB3.mono_right subset_union_left).symm⟩,disjoint_union_left.mpr ⟨disjoint_union_left.mpr
   ⟨d13.mono_right subset_union_right,dA3.mono_right subset_union_right⟩,d3⟩⟩,
  union_subset (subset_union_left.trans s2) (subset_union_left.trans s3),
  union_subset (subset_union_right.trans s2) (subset_union_right.trans s3), ?_⟩
 set Z:=X^dh;have YZ:Y≤Z:=YN.le.trans td;have lr:log Z=dh*log X:=log_rpow Xp dh
 have lZ:=log_pos (by linarith : 1<Z);have mY:=aA hY
 obtain⟨ps1,ps2⟩:=eK (by linarith) YZ;obtain⟨et,het,me⟩:=hm Z (hY.trans YZ)
 have ee:=abs_le.mp (het.trans (lr.symm▸MN));have p1:0<1+et:=by linarith
 unfold eulerFactor;rw[←prod_union x1,←prod_union (disjoint_union_left.mpr ⟨x2,x3⟩),un,
  prod_inv_distrib,←ps2,show (∏r∈primesLe Z \ primesLe Y,_)⁻¹ =
   (1+et)⁻¹*(mertensProd Y*mc⁻¹*(dh*log X)) by
   have : mertensProd Z=(∏r∈primesLe Z \ primesLe Y,_)*mertensProd Y :=
    (prod_sdiff ps1).symm
   rw[←mul_div_cancel_right₀ (∏r∈_ \ _,_) mY.ne',←this,me,←lr];field_simp]
 exact(kR ((le_inv_comm₀ (by linarith) p1).mpr (inv_eq_one_div (1-e1) ▸
  (le_div_iff₀ (by linarith)).mpr (by nlinarith[sq_nonneg e1])))
  (mul_nonneg (by positivity) (lr▸lZ.le))).trans_eq' (by ring)
private lemma eM {S : ℕ} {uh : ℕ → ℝ} {dh : ℝ} (ix : Finset ℕ) (sb : ix ⊆ range S) (d1 : dh < 1)
 (ul : ∀ s < S, uh s < uh (s + 1)) (ub : ∀ s ≤ S, 0 < uh s ∧ uh s ≤ dh)
 (um : ∀ i j, i ≤ j → j ≤ S → uh i ≤ uh j) :
 ∃(T:ℕ) (c d:ℕ→ℝ),(∀t<T,uh 0≤ c t∧0< c t∧c t<d t∧d t<1) ∧
 (∀a<T,∀b<T,a<b→ d a≤ c b) ∧ ∀P:ℝ→ℝ→Prop,(∃t<T,P (c t) (d t))↔∃s∈ix,P (uh s) (uh (s+1)):=by
 let io:=ix.orderIsoOfFin rfl
 exact⟨ix.card,fun t=>if h:t< ix.card then uh (io ⟨t,h⟩) else 0,
  fun t=>if h:t< ix.card then uh (io ⟨t,h⟩+1) else 0,fun t ht=>by
   have s:=mem_range.mp (sb (io ⟨t,ht⟩).2);simp only[dif_pos ht]
   exact⟨um 0 _ (Nat.zero_le _) s.le,(ub _ s.le).1,ul _ s,(ub _ s).2.trans_lt d1⟩,
  fun a ha b hb h=>by
   simp only[dif_pos ha,dif_pos hb]
   exact um _ _ (io.strictMono h:(io ⟨a,ha⟩).1<_) (mem_range.mp (sb (io ⟨b,hb⟩).2)).le,
  fun P=>⟨fun ⟨t,h,w⟩=>⟨_,(io ⟨t,h⟩).2,by simpa only[dif_pos h] using w⟩,
   fun ⟨s,h,w⟩=>let k:=io.symm ⟨s,h⟩;⟨k,k.2,by
    simpa only[dif_pos k.2,show (io k).1=s from congrArg Subtype.val (io.apply_symm_apply _)]
     using w⟩⟩⟩
private lemma eJ {mc Cm C0 dh n0 s0 e1 : ℝ} {H : ℕ} {zh : ℕ → ℝ} (mp : 0 < mc)
 (mrt : ∀ x : ℝ, 2 ≤ x → ∃ et, |et| ≤ Cm / log x ^ 4 ∧ mertensProd x = mc / log x * (1 + et))
 (hms : ∀ x : ℝ, 2 ≤ x → |(∑ p ∈ primesLe x, (1 : ℝ) / p) - log (log x) - C0| ≤ Cm / log x ^ 4)
 (dp : 0 < dh) (hn0 : 0 < n0) (hs0 : 0 < s0) (he1 : 0 < e1) {ps : ℝ → ℝ} (T : ℕ) (c d : ℕ → ℝ)
 (hV : cZ dh H zh (stepVolterra dh ps)) (hcd : ∀ t < T, 0 < c t ∧ c t < d t ∧ d t < 1)
 (ho : ∀ a < T, ∀ b < T, a < b → d a ≤ c b) :
  let g x:=sInf ((fun r=>stepVolterra dh ps (1-x-r)) '' Set.Icc 0 (3*n0/4))
  (∀x,0≤g x∧g x≤1/dh) ∧
  (∀x x1,0≤x1→ x1+s0≤3*n0/4→(1-x-x1<0→ g x=0) ∧
   (0≤1-x-x1→ g x≤aJ dh ps s0 (1-x-x1))) ∧
  ∀ᶠ N:ℕ in Filter.atTop,a3 (⋃t∈range T,Set.Ioc (c t) (d t))
    (fun y=>be (stepVolterra dh ps) n0 (1-y))-e1 ≤
   bB ((range T).biUnion fun t=>primesIoc ((N:ℝ)^c t) ((N:ℝ)^d t))
    fun n=>g (log n/log N):=by
 intro g;obtain⟨hm,hb,hv⟩:=cF dp hn0 hV;have Vb:=hV.1
 have ne:=Set.nonempty_Icc.mpr (by positivity : (0:ℝ)≤3*n0/4)
 have bb x:BddBelow ((fun r=>stepVolterra dh ps (1-x-r)) '' Set.Icc 0 (3*n0/4)) :=
  ⟨0,fun _ ⟨_,_,e⟩=>e▸(Vb _).1.1⟩
 have bd x:0≤g x∧g x≤1/dh:=⟨le_csInf (ne.image _) fun _ ⟨_,_,e⟩=>e▸(Vb _).1.1,
  (csInf_le (bb x) ⟨0,⟨le_rfl,by positivity⟩,rfl⟩).trans (Vb _).1.2⟩
 have sl x w (_:0≤x) (h:∀r∈Set.Icc (0:ℝ) (3*n0/4), |1-x-r-w| ≤ n0) :
   be (stepVolterra dh ps) n0 w≤g x:=le_csInf (ne.image _) fun _ ⟨r,hr,e⟩=>e▸by
  unfold be;split_ifs;swap;· exact(Vb _).1.1
  exact csInf_le ⟨0,fun _ ⟨_,_,q⟩=>q▸(Vb _).1.1⟩ ⟨1-x-r,
   ⟨by linarith[(abs_le.mp (h r hr)).1],le_min (by linarith[hr.1])
    (by linarith[(abs_le.mp (h r hr)).2])⟩,rfl⟩
 exact⟨bd,fun x x1 x0 kx=>⟨fun lt=>le_antisymm ((csInf_le (bb x) ⟨x1,⟨x0,by linarith⟩,
   rfl⟩).trans_eq ((Vb _).2 (.inl (by linarith)))) (bd x).1,fun _=>le_csInf
   ((Set.nonempty_Icc.mpr hs0.le).image _) fun _ ⟨r,hr,e⟩=>e▸csInf_le (bb x)
   ⟨x1+r,⟨by linarith[hr.1],by linarith[hr.2]⟩,congrArg _ (by ring)⟩⟩,
  c6 mp mrt (fun {_ _}=>aY hms) T c d hcd ho (by positivity)
   hn0 he1 (hm.comp (by fun_prop)) bd (fun _=>⟨(hb _).1,(hb _).2.2⟩)
   (fun _ h=>hv _ (.inl (by linarith)))
   (by simpa using sl 0 1 le_rfl fun _ h=>abs_le.mpr ⟨by linarith[h.2],by linarith[h.1]⟩)
   fun q hq x hx y hy=>sl x (1-y) (lt_of_le_of_lt (by positivity) hx.1).le fun _ h =>
    have : ((q:ℝ)-(q-1:ℕ))*(n0/4)=n0/4:=by
     rw[Nat.cast_sub (mem_Icc.mp hq).1,Nat.cast_one];ring
    abs_le.mpr ⟨by linarith[hx.2,hy.1,h.2],by linarith[hx.1,hy.2,h.1]⟩⟩
private lemma fJ {mc dN lm JA JB ka e1 : ℝ} (ml : 1 / 65 ≤ mc) (dn : 0 < dN) (he1 : 0 < e1)
 (eh : e1 < 1 / 10000) (l1 : 1 ≤ lm) (l43 : lm ≤ 4 / 3) (li : 1 - e1 ≤ lm⁻¹)
 (JAb : 0 ≤ JA ∧ JA ≤ 1 / dN) (JBb : 0 ≤ JB ∧ JB ≤ 1 / dN) (kd : ka = mc⁻¹ * dN * JA * JB)
 (kl : 5000 * e1 < ka) (kh : ka ≤ 130) : let IA':=lm⁻¹*(JA-2*e1)-3*e1;let IB':=lm⁻¹*(JB-4*e1)-4*e1
  ka-5000*e1≤(1-e1)^2*mc⁻¹*(lm*dN)*IA'*IB'∧0<IA'∧0<IB':=by
 intro IA' IB';have mp:0< mc:=by linarith only[ml]
 have l0:0<lm:=zero_lt_one.trans_le l1;have li1:lm⁻¹≤1:=inv_le_one_of_one_le₀ l1
 have li3:(3/4:ℝ)≤lm⁻¹:=by rw[le_inv_comm₀ (by norm_num) l0];linarith only[l43]
 have p6 {J} (h:J≤1/dN):mc⁻¹*(dN*J)≤65 :=
  (mul_le_of_le_one_right (by positivity) ((kL h dn.le).trans_eq
   (mul_one_div_cancel dn.ne'))).trans ((inv_le_iff_one_le_mul₀ mp).mpr (by linarith only[ml]))
 have pA:=p6 JAb.2;have pB:=p6 JBb.2
 have a0:0≤ mc⁻¹*(dN*JA):=by have := JAb.1;positivity
 have b0:0≤ mc⁻¹*(dN*JB):=by have := JBb.1;positivity
 have ip {a b} (h0:0≤a) (h6:mc⁻¹*(dN*b)≤65) (e:ka=mc⁻¹*(dN*b)*a) :
   76*e1<a:=lt_of_not_ge fun h=>kl.not_ge (by rw[e];nlinarith only[h0,h6,h,he1])
 refine⟨?_,by have := ip JAb.1 pB (by rw[kd];ring);dsimp[IA'];nlinarith only[li1,li3,he1,
  this],by have := ip JBb.1 pA (by rw[kd];ring);dsimp[IB'];nlinarith only[li1,li3,he1,
  this]⟩
 have k0:0≤ka:=by rw[kd,mul_assoc mc⁻¹ dN];exact mul_nonneg a0 JBb.1
 suffices h:ka-1040*e1≤ mc⁻¹*(lm*dN)*IA'*IB' by
  nlinarith only[k0,kh,he1,eh,sq_nonneg e1,kL h (sq_nonneg (1-e1))]
 rw[show mc⁻¹*(lm*dN)*IA'*IB'=lm⁻¹*ka-((4*lm⁻¹+4)*(mc⁻¹*(dN*JA)) +
   (2*lm⁻¹+3)*(mc⁻¹*(dN*JB)))*e1+mc⁻¹*dN*(12*lm+20+8*lm⁻¹)*e1^2 by
  dsimp[IA',IB'];rw[kd];field_simp;ring]
 linarith[show 0≤ mc⁻¹*dN*(12*lm+20+8*lm⁻¹)*e1^2 by positivity,
  kR (by nlinarith only[li1,a0,b0,pA,pB] :
   (4*lm⁻¹+4)*(mc⁻¹*(dN*JA))+(2*lm⁻¹+3)*(mc⁻¹*(dN*JB))≤845) he1.le,
  kR li k0,kR kh he1.le]
open Classical in
private lemma fF {Cp mc Cm C0 : ℝ} (hCp : 1 ≤ Cp) (ml : 1 / 65 ≤ mc)
 (pnt : ∀ x : ℝ, 2 ≤ x → |chebyshevTheta x - x| ≤ Cp * x / log x ^ 4)
 (mrt : ∀ x : ℝ, 2 ≤ x → ∃ et, |et| ≤ Cm / log x ^ 4 ∧ mertensProd x = mc / log x * (1 + et))
 (hms : ∀ x : ℝ, 2 ≤ x → |(∑ p ∈ primesLe x, (1 : ℝ) / p) - log (log x) - C0| ≤ Cm / log x ^ 4)
 {e1 d0 dN Y W lm JA JB ka : ℝ} {K D S H : ℕ} {p : ℕ → ℕ} {u zh vl : ℕ → ℝ}
 {AL BL : Finset ℕ} (he1 : 0 < e1) (eh : e1 < 1 / 10000) (hd0 : 0 < d0) (hdh : d0 < 1 / 10000)
 (hnl : d0 / 2 ≤ dN) (hnh : dN ≤ d0) (hY : 200000 ≤ Y) (hK : 1 ≤ K) (hD1 : 1 ≤ D)
 (eD : exp (-(D : ℝ)) ≤ d0 * e1 / 4) (l1 : 1 ≤ lm) (l43 : lm ≤ 4 / 3) (li : 1 - e1 ≤ lm⁻¹)
 (hH : 1 ≤ H) (z0 : zh 0 = lm * dN) (zH : zh H = 1) (zl : ∀ i < H, zh i < zh (i + 1))
 (hvl : ∀ i < H, 0 ≤ vl i ∧ vl i ≤ 1) (JAb : 0 ≤ JA ∧ JA ≤ 1 / dN) (JBb : 0 ≤ JB ∧ JB ≤ 1 / dN)
 (kd : ka = mc⁻¹ * dN * JA * JB) (kl : 5000 * e1 < ka) (kh : ka ≤ 130)
 (pim : (range S).image p = primesIoc Y W)
 (pp : ∀ s < S, Nat.Prime (p s) ∧ Y < p s ∧ (p s : ℝ) ≤ W) (uS : u S = dN)
 (ur : ∀ s < S, u s = u (s + 1) * (1 - 1 / (p s : ℝ))) (ub0 : ∀ s ≤ S, 0 < u s ∧ u s ≤ dN)
 (Pd : Disjoint AL BL) (Pu : AL ∪ BL = primesIoc Y W)
 (Va : ∀ vf, (∀ i < H, 0 ≤ vf i ∧ vf i ≤ 1) → kr (lm * dN) H zh vf)
 (hIA : lm⁻¹ * (JA - 2 * e1) ≤ a3 (⋃ s ∈ (range S).filter (p · ∈ AL), Set.Ioc (lm * u s)
 (lm * u (s + 1))) fun w => stepVolterra (lm * dN) (stepFun H zh vl) (1 - w))
 (hIB : ∀ t, 0 < t → t ≤ exp (-(D : ℝ)) * (lm * u 0) → lm⁻¹ * (JB - 4 * e1) ≤
 a3 (Set.Ioc t (lm * u 0) ∪ ⋃ s ∈ (range S).filter (p · ∈ BL), Set.Ioc (lm * u s)
 (lm * u (s + 1))) fun w => stepVolterra (lm * dN) (stepFun H zh (1 - vl ·)) (1 - w)) :
 (ka-5000*e1)*smoothVarK Y K≤Filter.liminf normProd .atTop:=by
 set dh:=lm*dN;have dn:0<dN:=by linarith
 have l0:0<lm:=by linarith
 have dp:=mul_pos l0 dn;have mp:0< mc:=by linarith
 set R1:ℝ:=4+D;have dl:d0/2≤dh:=hnl.trans (le_mul_of_one_le_left dn.le l1)
 have d5:dh<1/5000:=by dsimp only[dh];nlinarith
 have vb {vf} (h:∀i<H,0≤vf i∧vf i≤1):cZ dh H zh (stepVolterra dh (stepFun H zh vf))
  := let q:=Va _ h;⟨q.2.1,q.2.2.1,q.2.2.2.2⟩
 have vA:=vb hvl;have vB:=vb (vf:=(1-vl ·)) fun i h =>
  ⟨sub_nonneg.mpr (hvl i h).2,sub_le_self 1 (hvl i h).1⟩
 let uh:=(lm*u ·)
 have ul s (h:s<S):uh s<uh (s+1):=mul_lt_mul_of_pos_left ((ur s h).symm ▸
  mul_lt_of_lt_one_right (ub0 _ h).1 (sub_lt_self 1 (one_div_pos.mpr (mod_cast (pp s h).1.pos)))) l0
 have um i j (ij:i≤j) (jS:j≤S):uh i≤uh j:=by
  induction ij with | refl=>rfl | @step m _ ih=>exact(ih (by omega)).trans (ul m jS).le
 have ub s (h:s≤S):0<uh s∧uh s≤dh :=
  ⟨mul_pos l0 (ub0 s h).1,kL (ub0 s h).2 l0.le⟩
 have u0:=(ub 0 S.zero_le).1;have d1:dh<1:=by linarith
 let iA:=(range S).filter (p · ∈ AL);let iB:=(range S).filter (p · ∈ BL)
 have ci ix (hs:ix⊆range S):a4 (⋃s∈ix,Set.Ioc (uh s) (uh (s+1))) :=
  ⟨ix.measurableSet_biUnion fun _ _=>measurableSet_Ioc,uh 0,u0,fun _ x =>
   let ⟨s,h,a,b⟩:=Set.mem_iUnion₂.mp x;let s':=mem_range.mp (hs h)
   ⟨(um 0 s s.zero_le s'.le).trans_lt a,b.trans ((ub _ s').2.trans d1.le)⟩⟩
 obtain⟨th,t0,tD,nd,Ah,Bh⟩:=fN he1 hd0 dp dl u0 ((ub 0 S.zero_le).2.trans d1.le)
  (show 1≤R1 by linarith[D.cast_nonneg (α:=ℝ)]) hH eD z0 zH zl (ci iA (filter_subset ..))
  (ci iB (filter_subset ..)) (fun _ x=>let ⟨s,h,a,_⟩:=Set.mem_iUnion₂.mp x
   (um 0 s s.zero_le (mem_range.mp (mem_filter.mp h).1).le).trans_lt a) vA vB hIA hIB
 set n0:=2*R1*th;have hn0:0<n0:=by positivity
 obtain⟨s0,A3,B3,hs0,hs8,ev3⟩:=bO hCp pnt
  (fun {_ _}=>bz pnt) dp (by linarith) hH z0 zH zl hvl
  (fun vf hv=>let h:=Va vf hv;⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩) he1
  (by positivity : 0<n0/8)
 change s0≤n0/8 at hs8
 have tu:th<uh 0:=tD.trans_lt (mul_lt_of_lt_one_left u0 (exp_lt_one_iff.mpr
  (neg_lt_zero.mpr (mod_cast hD1))))
 obtain⟨TA,cA,dA,cdA,oA,eA⟩:=eM iA (filter_subset ..) d1 ul ub um
 obtain⟨TB,c0,d0',cd0,o0,e0⟩:=eM iB (filter_subset ..) d1 ul ub um
 let cB t:=if t=0 then th else c0 (t-1);let dB t:=if t=0 then uh 0 else d0' (t-1)
 obtain⟨gAb,gAz,evA⟩:=eJ mp mrt hms dp hn0 hs0 he1 TA cA dA vA (fun t h=>(cdA t h).2) oA
 obtain⟨gBb,gBz,evB⟩:=eJ mp mrt hms dp hn0 hs0 he1 (TB+1) cB dB vB
  (fun t h=>by cases t;exacts [⟨t0,tu,(ub 0 S.zero_le).2.trans_lt d1⟩,(cd0 _ (by omega)).2])
  fun a _ b hb h=>by cases b with | zero=>omega | succ b =>
   cases a;exacts [(cd0 b (by omega)).1,o0 _ (by omega) _ (by omega) (by omega)]
 set IA':=lm⁻¹*(JA-2*e1)-3*e1;set IB':=lm⁻¹*(JB-4*e1)-4*e1
 obtain⟨nu,IAp,IBp⟩:=fJ ml dn he1 eh l1 l43 li JAb JBb kd kl kh
 have Y2:2≤Y:=by linarith only[hY]
 refine Filter.le_liminf_of_le dY (((Filter.eventually_ge_atTop (max K 16)).and
  ((((tendsto_rpow_atTop t0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop Y).and
  (((dW (log K) one_ne_zero (by positivity : 0<n0/8)).and
   (dW (Cm/dh^4) (by norm_num : 4≠0) he1)).and (ev3.and (evA.and evB))))).mono
  fun N ⟨NK,(YN:Y<(N:ℝ)^th),⟨KN,MN⟩,⟨d3,u3,z3A,z3B⟩,cpA,cpB⟩ => ?_)
 rw[pow_one] at KN;rw[div_div,←mul_pow] at MN
 have sB (P:ℝ→ℝ→Prop):(∃t<TB+1,P (cB t) (dB t)) ↔
   P th (uh 0)∨∃s∈iB,P (uh s) (uh (s+1)) :=
  ⟨fun ⟨t,_,g⟩=>by cases t;exacts [.inl g, .inr ((e0 P).mp ⟨_,by omega,g⟩)],
   (·.elim (⟨0,by omega, ·⟩) fun h=>let ⟨t,_,g⟩:=(e0 P).mpr h;⟨t+1,by omega,g⟩)⟩
 rw[show (⋃t∈range TA,Set.Ioc (cA t) (dA t))=⋃s∈iA,Set.Ioc (uh s) (uh (s+1)) from
   Set.ext fun x=>by
    simp only[Set.mem_iUnion,mem_range,exists_prop];exact eA fun a b=>x∈Set.Ioc a b,
  show (range TA).biUnion (fun t=>primesIoc ((N:ℝ)^cA t) ((N:ℝ)^dA t)) =
    iA.biUnion (fun s=>primesIoc ((N:ℝ)^uh s) ((N:ℝ)^uh (s+1))) from
   ext fun r=>by simpa using eA fun a b=>r∈primesIoc ((N:ℝ)^a) ((N:ℝ)^b)] at cpA
 rw[show (⋃t∈range (TB+1),Set.Ioc (cB t) (dB t)) =
    Set.Ioc th (uh 0)∪⋃s∈iB,Set.Ioc (uh s) (uh (s+1)) from
   Set.ext fun x=>by
     simp only[Set.mem_union,Set.mem_iUnion,mem_range,exists_prop]
     exact sB fun a b=>x∈Set.Ioc a b,
  show (range (TB+1)).biUnion (fun t=>primesIoc ((N:ℝ)^cB t) ((N:ℝ)^dB t)) =
    primesIoc ((N:ℝ)^th) ((N:ℝ)^uh 0) ∪
     iB.biUnion (fun s=>primesIoc ((N:ℝ)^uh s) ((N:ℝ)^uh (s+1))) from
   ext fun r=>by
     simp only[mem_union,mem_biUnion,mem_range]
     exact sB fun a b=>r∈primesIoc ((N:ℝ)^a) ((N:ℝ)^b)] at cpB
 have N1:(1:ℝ)<N:=mod_cast (by have := le_max_right K 16;omega : 1<N)
 have Np:=zero_lt_one.trans N1;have lN:=log_pos N1
 obtain⟨p2A,p2B,d1A,y2,y3,dAB,sA,sB',eu⟩:=fI N1 Y2 YN tu d1.le ul
  (by dsimp only[uh];rw[uS])
  ub pim Pd Pu d3 u3 mp eh MN mrt
 have := aa p2A;have := aa p2B
 refine bW Y2 hK ((le_max_left ..).trans NK) (by have := le_max_right K 16;omega)
  dAB sA sB' (by linarith only[kl]) fun m hm l hl => ?_
 have mp':(0:ℝ)< m:=mod_cast (mem_Icc.mp hm).1;have lp':(0:ℝ)<l:=mod_cast (mem_Icc.mp hl).1
 have lK {k} (hk:k∈Icc 1 K):log k/log N≤n0/8 :=
  (kD (log_le_log (mod_cast (mem_Icc.mp hk).1)
   (mod_cast (mem_Icc.mp hk).2)) lN.le).trans KN
 have tR:th*R1=n0/2:=by dsimp only[n0];ring
 have Wm:((N:ℝ)^th)^R1≤N/m:=by
  rw[←rpow_mul Np.le,le_div_iff₀ mp',rpow_def_of_pos Np,←exp_log Np,←exp_log mp',
   ←exp_add,log_exp]
  have n1:n0≤1:=by linarith only[nd,d1]
  exact exp_le_exp.mpr (by nlinarith only[lN,tR,n1,(div_le_iff₀ lN).mp (lK hm)])
 set A1:=primesIoc Y ((N:ℝ)^th);set A2:=iA.biUnion fun s=>primesIoc ((N:ℝ)^uh s)
  ((N:ℝ)^uh (s+1))
 have A1l:(1-e1)*eulerFactor A1≤∑a∈semigroupLe A1 (((N:ℝ)^th)^R1),1/(a:ℝ) :=
  (kR (sub_le_sub_left ((show exp (4-R1)=exp (-(D:ℝ)) by
   congr 1;ring).trans_le (eD.trans (by nlinarith only[hdh,he1]))) 1) (aa
   fun _ h=>(mem_filter.mp h).2.1).le).trans (kc
   ((by linarith only[hY]:(11:ℝ)≤Y).trans YN.le) (by dsimp[R1];positivity) fun _ h =>
    let ⟨q,a,b⟩:=(bF (rpow_nonneg Np.le th)).mp h;⟨q,(by linarith only[hY]:(11:ℝ)≤Y).trans a.le,b⟩)
 set cN:=eulerFactor A2*IA'*((N:ℝ)/(m*log N));set S1:=semigroupLe A1 (((N:ℝ)^th)^R1)
 have c1b:(∑a∈S1,semigroupCount (A2∪A3 N) ((N:ℝ)/m/a)) ≤
   semigroupCount (A1∪A2∪A3 N) ((N:ℝ)/m) :=
  (eL d1A (X:=(N:ℝ)/m) (by positivity) fun _ h=>let ⟨i,f⟩:=mem_filter.mp h
   mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp i).1,(mem_Icc.mp i).2.trans (Nat.floor_mono Wm)⟩,
    f⟩).trans_eq (congrArg (semigroupCount · _) (union_assoc ..).symm)
 have c1s:(∑a∈S1,(1:ℝ)/a)*cN ≤
   ∑a∈S1,semigroupCount (A2∪A3 N) ((N:ℝ)/m/a):=by
  rw[sum_mul];refine sum_le_sum fun a ha => ?_
  obtain⟨a1,a2⟩:=mem_Icc.mp (mem_filter.mp ha).1;have ap:(0:ℝ)<a:=mod_cast a1
  have e0:(1:ℝ)/a*cN=eulerFactor A2*IA'*(N/((m*a:ℕ)*log N)):=by
   dsimp only[cN];rw[Nat.cast_mul,one_div,div_eq_mul_inv (N:ℝ),div_eq_mul_inv (N:ℝ),
    mul_inv,mul_inv];ring
  refine(e0.trans_le (eF dp he1 N1 p2A y2 gAb gAz z3A (by linarith only[cpA,Ah])
   (Nat.mul_pos (mem_Icc.mp hm).1 a1) ?_)).trans_eq (by rw[Nat.cast_mul,←div_div])
  have al:(a:ℝ)≤(N:ℝ)^(th*R1) :=
   ((Nat.cast_le.mpr a2).trans (Nat.floor_le (by positivity))).trans_eq (rpow_mul Np.le th R1).symm
  rw[tR] at al;rw[Nat.cast_mul,log_mul mp'.ne' ap.ne',add_div]
  linarith only[lK hm,hs8,
   (div_le_iff₀ lN).mpr ((log_le_log ap al).trans_eq (log_rpow Np _):log a≤n0/2*log N)]
 have c1:(1-e1)*eulerFactor A1*eulerFactor A2*IA'*(N/(m*log N)) ≤
   semigroupCount (A1∪A2∪A3 N) ((N:ℝ)/m) :=
  ((by dsimp only[cN];ring : _=(1-e1)*eulerFactor A1*cN).trans_le
   ((kR A1l (by positivity)).trans c1s)).trans c1b
 have c2:=eF (I0:=IB') dp he1 N1 p2B y3 gBb gBz z3B (by linarith only[cpB,Bh])
  (mem_Icc.mp hl).1 (by linarith only[lK hl,hs8,hn0])
 have mY:=(aA Y2).le;have : 0≤1-e1:=by linarith only[eh]
 set qN:=(N:ℝ)/(m*log N)*((N:ℝ)/(l*log N))
 have ef:(1-e1)^2*mc⁻¹*dh*IA'*IB'*mertensProd Y*N^2/(m*l*log N) =
   (1-e1)*mertensProd Y*mc⁻¹*dh*log N*((1-e1)*IA'*IB'*qN):=by
  simp only[qN,div_eq_mul_inv,mul_inv]
  linear_combination ((1-e1)^2*mc⁻¹*dh*IA'*IB'*mertensProd Y*N^2*(m:ℝ)⁻¹ *
   (l:ℝ)⁻¹*(log N)⁻¹)*(mul_inv_cancel₀ lN.ne').symm
 exact(by gcongr : _≤(1-e1)^2*mc⁻¹*dh*IA'*IB'*mertensProd Y*N^2 /
  (m*l*log N)).trans ((ef.trans_le ((kR eu (by positivity)).trans_eq
  (by dsimp only[qN];ring))).trans (mul_le_mul c1 c2 (by positivity) (Nat.cast_nonneg _)))
end
section
open MeasureTheory Finset Real
open Classical in
private lemma eN {A B : Finset ℕ} {Y W X : ℝ} (y0 : 0 ≤ Y) (yw : Y ≤ W) (wx : W ≤ X)
 (hu : A ∪ B = primesIoc Y X) :
 A.filter (fun r:ℕ=>(r:ℝ)≤W)∪B.filter (fun r:ℕ=>(r:ℝ)≤W)=primesIoc Y W:=by
 rw[←filter_union,hu];ext;simp only[mem_filter,bF (y0.trans yw),bF ((y0.trans yw).trans wx)]
 exact⟨fun ⟨⟨a,b,_⟩,c⟩=>⟨a,b,c⟩,fun ⟨a,b,c⟩=>⟨⟨a,b,c.trans wx⟩,c⟩⟩
private lemma fC {Cm d0 L W r5 C9 : ℝ} (hC : 1 ≤ Cm) (hd0 : 0 < d0) (lN : 1 ≤ L)
 (lW : d0 / 2 * L ≤ log W) {dl : ℝ} (hd : dl ≤ 2 * L⁻¹ ^ 2) (hr : 0 < r5)
 (c8 : 8 * max (Cm / (d0 / 2) ^ 4) (4 / d0) ≤ C9)
 (c5 : 2 * max (8 * Cm / (d0 / 2) ^ 3) (8 / d0) / r5 ≤ C9) (h9 : C9 ≤ L) :
 Cm/log W^4≤1/8∧dl/log W≤1/8∧8*Cm/log W^3+8/(d0*L^2)≤ r5:=by
 have lp:=zero_lt_one.trans_le lN;have dp:=mul_pos (half_pos hd0) lp
 have z {A b:ℝ} {k:ℕ} (hk:k≠0) (hb:0<b) (h:A/b≤L):A/L^k≤b :=
  (div_le_iff₀ (pow_pos lp k)).mpr (((div_le_iff₀' hb).mp h).trans (kL
   (le_self_pow₀ lN hk) hb.le))
 have p8 {x} (hx:x≤ max (Cm/(d0/2)^4) (4/d0)):x/(1/8)≤L:=by
  linarith[c8.trans h9]
 have q {x} (hx:x≤ max (8*Cm/(d0/2)^3) (8/d0)):x/(r5/2)≤L :=
  ((div_div_eq_mul_div x r5 2).trans_le (kD (by linarith) hr.le)).trans
   (c5.trans h9)
 exact⟨(by gcongr : _≤Cm/(d0/2*L)^4).trans (by
   rw[mul_pow,←div_div];exact z (by norm_num) (by norm_num) (p8 (le_max_left ..))),
  (div_le_div₀ (by positivity) hd dp lW).trans (by
   rw[show 2*L⁻¹^2/(d0/2*L)=4/d0/L^3 by field_simp;norm_num]
   exact z (by norm_num) (by norm_num) (p8 (le_max_right ..))),
  (add_le_add ((by gcongr : _≤8*Cm/(d0/2*L)^3).trans (by
   rw[mul_pow,←div_div];exact z (by norm_num) (half_pos hr) (q (le_max_left ..))))
   (div_div 8 d0 (L^2)▸z two_ne_zero (half_pos hr) (q (le_max_right ..)))).trans_eq
   (add_halves r5)⟩
private lemma fO {e1 : ℝ} (he : 0 < e1) : ∃d0:ℝ,0<d0∧d0< min (1/10000) (e1^2) ∧
 30*exp (4-d0^(-(1/2:ℝ)))/d0≤e1∧6*exp (6-1/(2*d0))≤e1:=by
 let s:=max (1/e1+101) (180*exp 6/e1)
 have s4:101< s:=(lt_add_of_pos_left 101 (by positivity)).trans_le (le_max_left ..)
 have sp:0< s:=by linarith only[s4]
 have sg:180*exp 6≤ s*e1:=(div_le_iff₀ he).mp (le_max_right ..)
 refine⟨1/s^2,by positivity,lt_min (one_div_lt_one_div_of_lt (by norm_num)
  (by nlinarith only[s4])) (by
   rw[one_div,←inv_pow];exact pow_lt_pow_left₀ ((inv_lt_comm₀ he sp).mp
    (by rw[inv_eq_one_div];linarith only[le_max_left (1/e1+101) (180*exp 6/e1)]))
    (by positivity) two_ne_zero), ?_, ?_⟩
 · have h:=sum_le_exp_of_nonneg sp.le 4
   simp only[sum_range_succ,sum_range_zero,Nat.factorial,Nat.succ_eq_add_one,Nat.reduceAdd,
    Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one,pow_zero,pow_one,div_one,zero_add] at h
   rw[show (1/s^2)^(-(1/2:ℝ))=s by
     rw[one_div,inv_rpow (sq_nonneg s),←rpow_neg (sq_nonneg s),neg_neg,←rpow_natCast,
      ←rpow_mul sp.le];norm_num,div_div_eq_mul_div,div_one,exp_sub,←mul_div_assoc,
    div_mul_eq_mul_div,div_le_iff₀ (exp_pos s)]
   nlinarith[exp_pos 4,exp_le_exp.mpr (by norm_num : (4:ℝ)≤6),sq_nonneg s]
 · rw[show 1/(2*(1/s^2))=s^2/2 by field_simp,exp_sub,mul_div_assoc',
    div_le_iff₀ (exp_pos _)]
   nlinarith[add_one_le_exp (s^2/2),exp_pos 6,
    kR (by nlinarith only[s4]:s≤ s^2/2) he.le]
open Classical in
private lemma kt {ep : ℝ} (ep0 : 0 < ep) (ep1 : ep < 1 / 2) :
 ∃Y1:ℝ,11≤Y1∧∀Y,Y1≤Y→∀K:ℕ,1≤K→∃N2:ℕ,K≤N2∧∀N:ℕ,N2≤N →
 ∀PA PB:Finset ℕ,Disjoint PA PB→PA∪PB=primesIoc Y N→∃ka,0≤ka∧ka≤130 ∧
 (∀m∈Icc 1 K,∀l∈Icc 1 K,semigroupCount PA ((N:ℝ)/m) *
 semigroupCount PB ((N:ℝ)/l)≤(ka+ep)*mertensProd Y*(N:ℝ)^2/(m*l*log N)) ∧
 (ka-ep)*smoothVarK Y K≤Filter.liminf normProd .atTop:=by
 obtain⟨Cp,hCp,pnt⟩:=b5;obtain⟨mc,Cm,C0,ml,hCm,mrt,hms⟩:=bT fun _=>aB
 have mp:0< mc:=by linarith only[ml]
 have Vd {d:ℝ} (hd:0<d) (ps ph:ℝ→ℝ) lm v (hl:1≤lm) (_:lm*d<1) (hv:lm*v≤1)
   (hh:∀w,lm*d<w→ w≤1→ph w=ps (w/lm)) := by
  simpa[mul_div_cancel_left₀ v (zero_lt_one.trans_le hl).ne'] using
   kj hd hl ps ph hh (lm*v) hv
 have Vp {d:ℝ} (hd:0<d) (_:d<1) {H:ℕ} (_:1≤H) {z vl:ℕ→ℝ} (z0:z 0=d) (zH:z H=1)
   (zl:∀i<H,z i<z (i+1)) (hv:∀i<H,0≤vl i∧vl i≤1) : kr d H z vl := by
  have sm:StrictMonoOn z (Set.Iic H):=fun a ha b hb h=>by
   have le:∀k,a+k≤H→k≠0→z a<z (a+k):=fun k=>Nat.rec (fun _ c=>(c rfl).elim)
    (fun n ih h1 _=>by rcases eq_or_ne n 0 with rfl|n0;· simpa using zl a (by omega)
                       exact(ih (by omega) n0).trans (zl _ (by omega))) k
   simpa[Nat.add_sub_of_le h.le] using le (b-a) (by have:=hb.out;omega) (by omega)
  have vr:∀i∈range H,0≤vl i∧vl i≤1:=fun i m=>hv i (mem_range.mp m)
  have bd:=kf hd fun u _ _=>jw sm vr u
  refine⟨fun v h1 h2=>eq_div_iff (hd.trans h1).ne'|>.mpr ((mul_comm _ _).trans
    (ke hd _ h1 h2)),fun v=>⟨(bd v).2,(bd v).1⟩,
   kk d H z vl,
   fun v w h1 h2 h3=>km hd z0 zH sm vr h1 h2.le h3,
   fun i hi v w h1 h2 h3=>kn hd z0 zH sm vr hi h1 h2 h3,
   fun v hv e he=>by
    obtain⟨r,rp,hr⟩:=Metric.continuousWithinAt_iff.mp (ko hd z0 zH sm vr hv) e he
    refine⟨r/2,half_pos rp,fun u (h:u∈Set.Icc (v-r/2) v) => ?_⟩
    have q:dist u v< r:=by rw[Real.dist_eq,abs_lt];exact⟨by linarith[h.1],by linarith[h.2]⟩
    simpa only[Real.dist_eq] using hr h.2 q⟩
 let e1:=ep/5000;have ee:ep=5000*e1:=by ring
 have he1:0<e1:=by positivity
 have eh:e1<1/10000:=by linarith
 obtain⟨d0,hd0,dl0,r1',r2'⟩:=fO he1;have hdh:d0<1/10000:=dl0.trans_le (min_le_left ..)
 set de:=d0*e1;have dep:0<de:=by positivity
 let D:=max 1 ⌈log (4/de)⌉₊;have D1:1≤D:=le_max_left ..;set ed:=exp (-(D:ℝ))
 have eD:ed≤de/4:=by
  dsimp only[ed];rw[exp_neg,inv_le_comm₀ (exp_pos _) (by positivity),inv_div,
   ←exp_log (by positivity : 0<4/de)]
  exact exp_le_exp.mpr ((Nat.le_ceil _).trans (mod_cast le_max_right ..))
 set Cc:=20*Cm+2560;let M:=max (8*Cm) (32*Cc/(ed*de))
 refine⟨max 200000 (exp M),(by norm_num : (11:ℝ)≤200000).trans (le_max_left ..),
  fun Y hYY K hK => ?_⟩
 have Y200:=(le_max_left ..).trans hYY;have Y11:11≤Y:=by linarith only[Y200]
 have lY:=log_pos (by linarith only[Y200]:1<Y)
 have Ml:M≤log Y:=by
  have q:=log_le_log (exp_pos M) ((le_max_right ..).trans hYY);rwa[log_exp] at q
 have pk k (hk:k≠0):M≤log Y^k:=Ml.trans
  (le_self_pow₀ (by linarith only[hCm,Ml,le_max_left (8*Cm) (32*Cc/(ed*de))]) hk)
 have ed1:ed≤1:=exp_le_one_iff.mpr (by simp)
 have m2:8*Cc/de≤M:=((div_le_div_of_nonneg_left (by positivity) (by positivity)
  (mul_le_of_le_one_left dep.le ed1)).trans (by gcongr;norm_num)).trans (le_max_right ..)
 have Y2:2/Y≤de/4:=(div_le_div_iff₀ (by linarith only[Y200]) (by norm_num)).mpr (by
  have lYY:log Y≤Y:=by
   linarith only[add_one_le_exp (log Y),exp_log (by linarith only[Y200]:0<Y)]
  have c8:8≤8*Cc:=by dsimp only[Cc];linarith only[hCm]
  linarith only[c8,(div_le_iff₀ dep).mp (m2.trans (Ml.trans lYY))])
 have Yc:Cm/log Y^4≤1/8:=(div_le_iff₀ (by positivity)).mpr
  (by linarith only[(le_max_left ..).trans (pk 4 (by norm_num))])
 have yc1:2*Cc/log Y^3≤de/4:=(div_le_iff₀ (by positivity)).mpr
  (by linarith only[(div_le_iff₀ dep).mp (m2.trans (pk 3 (by norm_num)))])
 have yc2:4*(2*Cc/log Y^3)/(ed*log Y)≤de/4:=by
  rw[mul_div_assoc',div_div,mul_left_comm (log Y^3),←pow_succ,div_le_iff₀ (by positivity)]
  linarith only[(div_le_iff₀ (mul_pos (exp_pos _) dep)).mp
   ((le_max_right ..).trans (pk 4 (by norm_num)))]
 set B0:=2*(2+(D:ℝ))*log Y+D+log K;set am:=1/2*ed*log Y;set aM:=2*log Y
 have hB0:0≤B0:=add_nonneg (by positivity) (log_nonneg (mod_cast hK))
 obtain⟨Nu,Nul,hNu⟩:=kq hCp pnt ml hCm mrt he1 eh hd0 dl0 r1' r2' Y11 hK
 obtain⟨Nt1,_,tv1⟩:=bG hCp hCm pnt hms Y11 hd0 hB0
 obtain⟨Nt2,_,tv2⟩:=bv hCp hCm pnt hms Y11 hd0 hB0
  (show 0<am by positivity)
  (show am≤aM by
   have : ed≤1:=exp_le_one_iff.mpr (by linarith[D.cast_nonneg (α:=ℝ)])
   dsimp only[am,aM];nlinarith)
 set Ct:=(8000000000:ℝ)*(1+B0+aM+am⁻¹)^((3:ℝ)/2);set r5:=Cc/log Y^3
 set C9:=max ((log K+D)/min (1/4) e1)
  (max (8*max (Cm/(d0/2)^4) (4/d0)) (2*max (8*Cm/(d0/2)^3) (8/d0)/r5))
 have t1:Filter.Tendsto (fun N:ℕ=>Ct*log (log (N:ℝ))^(-(1/4:ℝ))) .atTop (nhds 0) :=
  by simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
 rcases Filter.eventually_atTop.mp ((t1.eventually (Iio_mem_nhds (half_pos dep))).and
  (dW C9 one_ne_zero one_pos)) with ⟨Ne,hNe⟩
 refine⟨max (max Nu Ne) (max Nt1 Nt2),((le_max_left K 16).trans Nul).trans ((le_max_left ..).trans
  (le_max_left ..)),fun N hN A0 B9 dj0 un0 => ?_⟩
 have Nu':=((le_max_left ..).trans (le_max_left ..)).trans hN
 obtain⟨ct,hC9⟩:=hNe N (((le_max_right ..).trans (le_max_left ..)).trans hN);rw[pow_one] at hC9
 have N16:16≤N:=((le_max_right K 16).trans Nul).trans Nu'
 rcases hNu N Nu' with ⟨hL0,_,hMJ,hdl,hdh',h0l,h0h,YWm,Wl,Wh,hup⟩
 let J := ⌊log (N:ℝ)^((23:ℝ)/8)⌋₊;let L0 := ⌊log (N:ℝ)^((1:ℝ)/8)⌋₊
 let M0 := ⌊d0*J⌋₊;set dN:=(M0:ℝ)/J;set dl:=log (N:ℝ)/(J*L0:ℕ)
 let W:=exp ((M0*L0+1:ℕ)*dl);have YW:=(le_max_left Y 11).trans_lt YWm
 have Np:(0:ℝ)<N:=mod_cast (by omega : 0<N)
 have lN1:1≤log (N:ℝ):=by
  have n6:(16:ℝ)≤N:=mod_cast N16
  have q:=log_le_log (exp_pos 1) (by linarith[exp_one_lt_d9]:exp 1≤(N:ℝ))
  rwa[log_exp] at q
 have lN:=zero_lt_one.trans_le lN1;have dn:0<dN:=by linarith
 have C9L:=(div_le_one lN).mp hC9
 have wl PA PB (dj:Disjoint PA PB) (un:PA∪PB=primesIoc Y N)
   (hv:1/2*(∑r∈primesIoc Y W,1/(r:ℝ)) ≤
    ∑r∈PB.filter (fun r:ℕ=>(r:ℝ)≤W),1/(r:ℝ)) :
   ∃ka,0≤ka∧ka≤130∧(∀m∈Icc 1 K,∀l∈Icc 1 K,semigroupCount PA ((N:ℝ)/m) *
    semigroupCount PB ((N:ℝ)/l)≤(ka+ep)*mertensProd Y*(N:ℝ)^2/(m*l*log N)) ∧
    (ka-ep)*smoothVarK Y K≤Filter.liminf normProd .atTop:=by
  obtain⟨vl,hvl,Jb,Pu⟩:=hup PA PB dj un
  have ls {Q} (hQ:Q⊆primesIoc Y N):Q.filter (fun r:ℕ=>(r:ℝ)≤W)⊆primesIoc Y W :=
   fun _ hr=>let ⟨rQ,rW⟩:=mem_filter.mp hr;let h:=mem_filter.mp (hQ rQ)
    (bF (by linarith)).mpr ⟨h.2.1,h.2.2,rW⟩
  set BL:=PB.filter fun r:ℕ=>(r:ℝ)≤W;have Bs:=ls (subset_union_right.trans_eq un)
  let z0 (i:ℕ):ℝ:=(M0+i:ℕ)/J
  let Hf (ps:ℝ→ℝ) v:=if 1-2*sqrt d0≤v∧v≤1 then stepVolterra dN ps v else 0
  let JA b:=bB (PA.filter fun r:ℕ=>(r:ℝ)≤W) fun a =>
   ∫t in Set.Ioi (0:ℝ),exp (-t)*Hf (stepFun (J-M0) z0 vl) (1-(log a+b+t)/log N)
  let JB b:=bB BL fun a=>∫t in Set.Ioi (0:ℝ),exp (-t)*Hf (stepFun (J-M0) z0 (1-vl ·))
   (1-(log a+b+t)/log N)
  obtain⟨ms,ms0,mx⟩:=exists_max_image (Icc 1 K) (fun m:ℕ=>JA (log m)*JB (log m))
   (nonempty_Icc.mpr hK)
  set b0:=log (ms:ℝ);set ka:=mc⁻¹*dN*JA b0*JB b0;have bd:=Jb b0 b0
  have J0:(0:ℝ)<J:=mod_cast hMJ.bot_lt
  have V0 vf (h:∀i<J-M0,0≤vf i∧vf i≤1) :
    Measurable (stepVolterra dN (stepFun (J-M0) z0 vf)) ∧
    ∀v,0≤ stepVolterra dN (stepFun (J-M0) z0 vf) v ∧
     stepVolterra dN (stepFun (J-M0) z0 vf) v≤1/dN :=
   let q:=Vp dn (by linarith) (Nat.sub_pos_of_lt hMJ)
    (by change((M0+0:ℕ):ℝ)/J=dN;rw[add_zero])
    (by change((M0+(J-M0):ℕ):ℝ)/J=1;rw[Nat.add_sub_of_le hMJ.le,div_self J0.ne'])
    (fun i _=>div_lt_div_of_pos_right (mod_cast (M0+i).lt_succ_self) J0) h
   ⟨q.2.2.1,fun v=>(q.2.1 v).1⟩
  have Hm ps (h:Measurable (stepVolterra dN ps)):Measurable (Hf ps) :=
   .ite measurableSet_Icc h measurable_const
  refine⟨ka,mul_nonneg (mul_nonneg (by positivity) bd.1) bd.2.2.1,bd.2.2.2.2,
   fun m hm l hl => ?_, ?_⟩
  · have vB:=V0 (1-vl ·) fun i h =>
     ⟨sub_nonneg.mpr (hvl i (mem_range.mpr h)).2,sub_le_self 1 (hvl i (mem_range.mpr h)).1⟩
    obtain⟨m1,mK⟩:=mem_Icc.mp hm;obtain⟨l1,lK⟩:=mem_Icc.mp hl
    have mp':(0:ℝ)< m:=mod_cast m1;have lp':(0:ℝ)<l:=mod_cast l1
    let F x:=dN*Hf (stepFun (J-M0) z0 (1-vl ·)) (1-(x+log m)/log N)
    have Jl:JB (log l)≤JB (log m)+e1:=by
     have rwJ y:dN*JB (log m+y) =
       bB BL fun b=>∫t in Set.Ioi (0:ℝ),exp (-t)*F (log b+t+y):=by
      dsimp only[JB,bB,F];rw[←mul_assoc,mul_comm dN,mul_assoc,←tsum_mul_left]
      exact congrArg _ (tsum_congr fun _=>by
       rw[←mul_assoc,mul_comm dN,mul_assoc,←integral_const_mul]
       exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _=>by
        simp only[mul_left_comm dN];congr 4;ring))
     have bK:log (K:ℝ)≤B0:=le_add_of_nonneg_left (by positivity)
     have tb:=(abs_le.mp (tv1 N (((le_max_left ..).trans (le_max_right ..)).trans hN) W Wl Wh BL
      Bs hv (log l-log m) (abs_le.mpr ⟨by
        linarith only[log_nonneg (Nat.one_le_cast.mpr l1),
         log_le_log mp' (Nat.cast_le.mpr mK),bK],
        by linarith only[log_nonneg (Nat.one_le_cast.mpr m1),
            log_le_log lp' (Nat.cast_le.mpr lK),bK]⟩) F
      (((Hm _ vB.1).comp (by fun_prop)).const_mul dN) fun _=>by
       dsimp only[F,Hf];split_ifs;swap;· rw[mul_zero];exact⟨le_rfl,zero_le_one⟩
       exact⟨mul_nonneg dn.le (vB.2 _).1,
        (kL (vB.2 _).2 dn.le).trans_eq (mul_one_div_cancel dn.ne')⟩)).2.trans
      ((kR (kL (rpow_le_rpow (by positivity)
       (by linarith only[show 0≤aM+am⁻¹ by positivity]) (by norm_num)) (by norm_num))
       (rpow_nonneg (log_nonneg lN1) _)).trans ct.le)
     have r0:=rwJ 0;rw[add_zero] at r0;conv at r0=>rhs;arg 2;ext;arg 2;ext;rw[add_zero]
     have rl:=rwJ (log l-log m);rw[add_sub_cancel] at rl
     unfold bB at r0 rl;rw[←rl,←r0] at tb
     exact le_of_mul_le_mul_left (by rw[mul_add];dsimp[de] at tb
                                     linarith only[tb,kR h0l he1.le]) dn
    have mY:=aA (by linarith only[Y200]:2≤Y)
    obtain⟨j0,j1,_⟩:=Jb (log m) 0;change 0≤JA (log m) at j0
    have mn0:=mul_nonneg (inv_nonneg.mpr mp.le) dn.le
    have a0:=kL Jl (mul_nonneg mn0 j0);rw[mul_add] at a0
    have a1:mc⁻¹*dN*JA (log m)*e1≤65*e1:=kR
     ((show mc⁻¹*dN*JA (log m)≤ mc⁻¹ by
       rw[mul_assoc];exact mul_le_of_le_one_right (inv_nonneg.mpr mp.le)
        ((kL j1 dn.le).trans_eq (mul_one_div_cancel dn.ne'))).trans
      ((inv_le_iff_one_le_mul₀ mp).mpr (by linarith only[ml]))) he1.le
    have pu:_≤ mc⁻¹*dN*JA (log m)*JB (log l)+2500*e1:=Pu m hm l hl
    exact((le_div_iff₀ lN).mpr (((div_le_iff₀ (by positivity)).mp (pu.trans
     (by dsimp only[ka];rw[ee];have:=kL (mx m hm) mn0
         linarith only[a0,a1,this,he1]:_≤ka+ep))).trans_eq (by ring))).trans_eq (div_div ..)
  · by_cases ks:ka≤ep
    · exact(mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ks) (aZ
       (by linarith only[Y200]) hK)).trans (Filter.le_liminf_of_le dY
       ((Filter.eventually_ge_atTop 2).mono fun _ h=>(ao h).1))
    have Wl':=log_le_log (by positivity) Wl;rw[log_rpow Np] at Wl'
    obtain⟨Wc,Wd,Wk⟩:=fC hCm hd0 lN1 Wl'
     hdh' (by positivity) ((le_max_left ..).trans (le_max_right ..))
     ((le_max_right ..).trans (le_max_right ..)) C9L
    obtain⟨S,p,u,pi,pp,pl,uS,ur,ub,u0l,u0h,sq,cs⟩:=fD mp hCm mrt Y200 YW hd0 hdh
     h0l ((sq_pos_of_pos (inv_pos.mpr lN)).trans_le hdl) lN hdh' (by
      dsimp only[dN,W,dl];rw[log_exp,Nat.cast_add_one,add_one_mul,add_sub_cancel_right,
       Nat.cast_mul,Nat.cast_mul,mul_div_assoc',mul_right_comm,
       mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (by omega)),←mul_div_right_comm]) Yc Wc Wd Wk
    obtain⟨ms1,msK⟩:=mem_Icc.mp ms0
    have bs:(b0+D)/log N≤ min (1/4) e1:=by
     have c1:log K+D≤ min (1/4) e1*log N :=
      (div_le_iff₀' (lt_min (by norm_num) he1)).mp ((le_max_left ..).trans C9L)
     exact(div_le_iff₀ lN).mpr (by
      linarith only[c1,log_le_log (mod_cast ms1:(0:ℝ)< ms) (Nat.cast_le.mpr msK)])
    have tvB Dl a (hD : |Dl| ≤ 2*(2+(D:ℝ))*log Y+D) (a1:am≤a) (a2:a≤aM)
      (F:ℝ→ℝ) (Fm:Measurable F) (Fb:∀x,0≤F x∧F x≤1) :=
     (tv2 N (((le_max_right ..).trans (le_max_right ..)).trans hN) W Wl Wh BL Bs hv Dl a
      (show |Dl| ≤ B0 from hD.trans (le_add_of_nonneg_right (log_nonneg (mod_cast hK))))
      a1 a2 F Fm Fb).trans ct.le
    obtain⟨lm,H,zh,l1,l43,li,H1,Hl,z0e,zHe,zl,hdl'⟩:=fG (Hf:=Hf)
     (AL:=PA.filter fun r:ℕ=>(r:ℝ)≤W) (BL:=BL) (vl:=vl) hd0 hdh he1 h0l h0h rfl hMJ
     lN (log_nonneg (Nat.one_le_cast.mpr ms1)) D1 eD Y2 (2*Cc/log Y^3) yc1 yc2 bs pi pp pl ur
     ub u0l u0h sq cs (ls (subset_union_left.trans_eq un)) Bs tvB
     (fun i h=>hvl i (mem_range.mpr h)) Hm
     (fun _ _ v0 _=>by dsimp only[Hf];split_ifs;exacts [⟨v0,le_rfl⟩,⟨le_rfl,v0⟩]) V0 (Vd dn)
    have vH i (h:i<H):=hvl i (mem_range.mpr (h.trans_le Hl))
    have VH vf (h:∀i<H,0≤vf i∧vf i≤1):kr (lm*dN) H zh vf :=
     Vp (mul_pos (zero_lt_one.trans_le l1) dn) (by nlinarith only[l43,dn,h0h,hdh])
      H1 z0e zHe zl h
    have pA:=VH vl vH;have pB:=VH (1-vl ·) fun i h =>
     ⟨sub_nonneg.mpr (vH i h).2,sub_le_self 1 (vH i h).1⟩
    obtain⟨IA,IB⟩:=hdl' (fun v=>(pA.2.1 v).1) pA.2.2.1 (fun v=>(pB.2.1 v).1) pB.2.2.1
    have kgt:5000*e1<ka:=by linarith only[ee,lt_of_not_ge ks]
    have pu:=eN (by linarith only[Y200]) YW.le Wh un
    rw[ee]
    exact fF (e1:=e1) (d0:=d0) (dN:=dN) (Y:=Y) (W:=W) (lm:=lm) (JA:=JA b0)
     (JB:=JB b0) (ka:=ka) (K:=K) (D:=D) (S:=S) (H:=H) (p:=p) (u:=u) (zh:=zh)
     (vl:=vl) (AL:=PA.filter fun r:ℕ=>(r:ℝ)≤W) (BL:=BL) hCp ml pnt mrt hms he1 eh
     hd0 hdh h0l h0h Y200 hK D1 eD l1 l43 li H1 z0e zHe zl vH ⟨bd.1,bd.2.1⟩
     ⟨bd.2.2.1,bd.2.2.2.1⟩ rfl kgt bd.2.2.2.2 pi pp uS ur ub
     (dj.mono (filter_subset ..) (filter_subset ..)) pu VH IA IB
 by_cases hh:1/2*(∑r∈primesIoc Y W,1/(r:ℝ)) ≤
   ∑r∈B9.filter (fun r:ℕ=>(r:ℝ)≤W),1/(r:ℝ)
 · exact wl A0 B9 dj0 un0 hh
 have un1:=un0;rw[union_comm] at un1
 have hb:1/2*(∑r∈primesIoc Y W,1/(r:ℝ)) ≤
   ∑r∈A0.filter (fun r:ℕ=>(r:ℝ)≤W),1/(r:ℝ):=by
  have su:=sum_union (f:=fun r:ℕ=>1/(r:ℝ))
   (dj0.mono (filter_subset (fun r:ℕ=>(r:ℝ)≤W) A0)
    (filter_subset (fun r:ℕ=>(r:ℝ)≤W) B9))
  rw[eN (by linarith only[Y11]) YW.le Wh un0] at su;linarith only[hh,su]
 obtain⟨ka,a,b,c,d⟩:=wl B9 A0 dj0.symm un1 hb
 exact⟨ka,a,b,fun m hm l hl=>by
  rw[mul_comm];exact(c l hl m hm).trans_eq (by rw[mul_comm (l:ℝ)]),d⟩
open Classical in
private lemma fP (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) : ∀ {X:ℝ},0≤X →
 |(((Icc 1 ⌊X⌋₊).filter (·.Coprime (∏p∈S,p))).card:ℝ) - (∏p∈S,(1-1/(p:ℝ)))*X| ≤ 2^S.card:=by
 induction S using Finset.induction_on with
 | empty=>
   intro X hX
   rw[filter_true_of_mem fun _ _=>by simp,prod_empty,one_mul,card_empty,pow_zero,
    Nat.card_Icc,Nat.add_sub_cancel]
   exact abs_le.mpr ⟨by linarith[Nat.lt_floor_add_one X],by linarith[Nat.floor_le hX]⟩
 | @insert p S hp ih =>
  intro X hX;have pr:=hS p (mem_insert_self p S);have pp:(0:ℝ)<p:=mod_cast pr.pos
  have hs q (h:q∈S):=hS q (mem_insert_of_mem h);set Q:=∏q∈S,q
  let R (Z:ℝ):=(Icc 1 ⌊Z⌋₊).filter (·.Coprime Q);set P:=∏q∈S,(1-1/(q:ℝ))
  have sb:(R (X/p)).image (p * ·)⊆R X:=fun _ h=>by
   rcases mem_image.mp h with ⟨k,hk,rfl⟩;obtain⟨i,c⟩:=mem_filter.mp hk
   exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos pr.pos (mem_Icc.mp i).1,Nat.le_floor (by
    exact_mod_cast (le_div_iff₀' pp).mp ((Nat.cast_le.mpr (mem_Icc.mp i).2).trans
     (Nat.floor_le (by positivity))))⟩,(pr.coprime_iff_not_dvd.mpr fun d =>
    let ⟨q,m,e⟩:=pr.prime.exists_mem_finset_dvd d
    hp ((Nat.prime_dvd_prime_iff_eq pr (hs q m)).mp e▸m)).mul_left c⟩
  rw[prod_insert hp,prod_insert hp,card_insert_of_notMem hp,pow_succ,show
    (Icc 1 ⌊X⌋₊).filter (·.Coprime (p*Q))=R X \ (R (X/p)).image (p * ·) from ext fun n=>by
   simp only[R,mem_sdiff,mem_filter,mem_Icc,mem_image,Nat.coprime_mul_iff_right,
    Nat.coprime_comm (n:=n) (m:=p),pr.coprime_iff_not_dvd]
   exact⟨fun ⟨i,np,c⟩=>⟨⟨i,c⟩,fun ⟨_,_,e⟩=>np ⟨_,e.symm⟩⟩,
    fun ⟨⟨i,c⟩,h⟩=>⟨i,fun ⟨k,e⟩=>h ⟨k,⟨⟨Nat.pos_of_ne_zero fun z=>by
     simp[z] at e;omega,Nat.le_floor ((le_div_iff₀' pp).mpr ((show (p:ℝ)*k ≤ ⌊X⌋₊ from
      mod_cast e▸i.2).trans (Nat.floor_le hX)))⟩,(Nat.coprime_mul_iff_left.mp (e▸c)).2⟩,
     e.symm⟩,c⟩⟩,card_sdiff_of_subset sb,Nat.cast_sub (card_le_card sb),
   card_image_of_injective _ (mul_right_injective₀ pr.ne_zero),
   show (((R X).card:ℝ)-((R (X/p)).card:ℝ))-(1-1/(p:ℝ))*P*X =
    (((R X).card:ℝ)-P*X)-(((R (X/p)).card:ℝ)-P*(X/p)) by ring]
  exact(abs_sub ..).trans (by linarith[ih hs hX,ih hs (div_nonneg hX pp.le)])
private lemma eH {Y t : ℝ} {K : ℕ} (hY : 2 ≤ Y) (hK : 1 ≤ K) (t0 : 0 < t) (t1 : t < 1 / 4) :
 (1-t)*(1+log (1-t)-t)*smoothVarK Y K≤Filter.liminf normProd .atTop:=by
 classical
 obtain⟨Cp,_,pnt⟩:=b5
 obtain⟨_,Cm,_,_,_,_,hms⟩:=bT fun _=>aB
 set E:ℝ:=2^(primesLe Y).card;have PY:=aA hY;set s:=1-t
 have s0:0< s:=by linarith
 have nu:0≤ s*(1+log s-t):=mul_nonneg s0.le (by
  have q:=log_le_sub_one_of_pos (inv_pos.mpr s0);rw[log_inv] at q
  linarith only[t0,t1,q,(inv_le_iff_one_le_mul₀' s0).mpr (by linarith : 1≤ s*(4/3))])
 set M:=2/t*max (2*Cp*K/s^4) (max (3*E*K/(mertensProd Y*s)) (2*Cm/s^4))
 refine Filter.le_liminf_of_le dY (((Filter.eventually_ge_atTop (max K 16)).and
  ((((tendsto_rpow_atTop s0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop Y).and
  ((((tendsto_rpow_atTop t0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2*K/t)).and
  ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (max 1 M))))).mono
  fun N ⟨NK,(h1:Y<(N:ℝ)^s),(h2:_<(N:ℝ)^t),(h3:_<log (N:ℝ))⟩ => ?_)
 have N1:(1:ℝ)<N:=mod_cast (by have := le_max_right K 16;omega : 1<N)
 have Np:=zero_lt_one.trans N1;have l1:=(le_max_left ..).trans h3.le;have lN:=log_pos N1
 have z1 {a} {k:ℕ} (hk:k≠0) (ha:2/t*a≤M):a/log N^k≤t/2 :=
  (div_le_iff₀ (pow_pos lN k)).mpr ((show a≤t/2*log N by
   have q:=ha.trans ((le_max_right ..).trans h3.le)
   rw[div_mul_eq_mul_div,div_le_iff₀ t0] at q;linarith).trans
   (kL (le_self_pow₀ l1 hk) (by positivity)))
 set A:=(N:ℝ)^s;have a2:2≤A:=hY.trans h1.le
 have AN:A<N:=by simpa using rpow_lt_rpow_of_exponent_lt N1 (by linarith : s<1)
 have sp:(N:ℝ)=A*(N:ℝ)^t:=by rw[←rpow_add Np];simp[s]
 have gt {k} (hk:k∈Icc 1 K):2*(k:ℝ)/t<(N:ℝ)^t∧A<N/k :=
  have c:2*(k:ℝ)/t<N^t:=(kD
   (kL (mod_cast (mem_Icc.mp hk).2) zero_le_two) t0.le).trans_lt h2
  ⟨c,(lt_div_iff₀ (mod_cast (mem_Icc.mp hk).1)).mpr (sp▸mul_lt_mul_of_pos_left
   (((le_div_iff₀ t0).mpr (by nlinarith[k.cast_nonneg (α:=ℝ)])).trans_lt c) (by positivity))⟩
 have pi {a b p} (hb:0≤b):=bF (a:=a) (b:=b) (p:=p) hb
 refine bW hY hK ((le_max_left ..).trans NK) (by have := le_max_right K 16;omega)
  (disjoint_left.mpr fun _ a b=>((pi (by positivity)).mp a).2.2.not_gt ((pi Np.le).mp b).2.1)
  (fun _ h=>let ⟨p,a,b⟩:=(pi (by positivity)).mp h;(pi Np.le).mpr ⟨p,a,b.trans AN.le⟩)
  (fun _ h=>let ⟨p,a,b⟩:=(pi Np.le).mp h;(pi Np.le).mpr ⟨p,h1.trans a,b⟩) nu
  fun m hm l hl => ?_
 have mp:(0:ℝ)< m:=mod_cast (mem_Icc.mp hm).1;have lp:(0:ℝ)<l:=mod_cast (mem_Icc.mp hl).1
 have mK:(m:ℝ)≤K:=mod_cast (mem_Icc.mp hm).2;have lK:(l:ℝ)≤K:=mod_cast (mem_Icc.mp hl).2
 have Bl:s*N/(l*log N)≤ semigroupCount (primesIoc A N) ((N:ℝ)/l):=by
  set X:=(N:ℝ)/l;obtain⟨c0,lt⟩:=gt hl;have XN:X≤N:=div_le_self Np.le (mod_cast (mem_Icc.mp hl).1)
  obtain⟨s1,s2⟩:=eK (by positivity) lt.le;set PI:=primesIoc A X
  have th:chebyshevTheta X-chebyshevTheta A≤PI.card*log N:=by
   unfold chebyshevTheta;rw[←sum_sdiff s1,s2,add_sub_cancel_right]
   exact(sum_le_sum fun _ h=>log_le_log (mod_cast (mem_filter.mp h).2.1.pos)
    (((pi (by positivity)).mp h).2.2.trans XN)).trans_eq ((sum_const _).trans (nsmul_eq_mul ..))
  have ll:s*log N≤log X:=log_rpow Np s▸log_le_log (by positivity) lt.le
  have e4:2*(Cp*N/(s*log N)^4)≤t/2*X:=by
   rw[show 2*(Cp*N/(s*log N)^4)=2*Cp*l/s^4/log N^4*X by
    dsimp[X];rw[mul_pow];field_simp]
   exact kR ((by gcongr : _≤2*Cp*K/s^4/_).trans
    (z1 (by norm_num) (kL (le_max_left ..) (by positivity)))) (by positivity)
  have u1:A≤t/2*X:=by
   rw[mul_div_assoc',le_div_iff₀ lp,sp];nlinarith[(div_le_iff₀ t0).mp c0.le,rpow_pos_of_pos Np s]
  exact((div_le_iff₀ (mul_pos lp lN)).mpr (by
   have q:=kR (show s*X≤PI.card*log N by
    linarith[(abs_le.mp (pnt X (a2.trans lt.le))).1,(abs_le.mp (pnt A a2)).2,
     (by gcongr : Cp*X/log X^4≤Cp*N/(s*log N)^4),
     (by rw[log_rpow Np];gcongr : Cp*A/log A^4≤Cp*N/(s*log N)^4)]) lp.le
   rw[mul_assoc,div_mul_cancel₀ _ lp.ne'] at q;linarith):_≤(PI.card:ℝ)).trans
   (Nat.cast_le.mpr (card_le_card fun _ (h:_∈PI)=>let ⟨q,a,b⟩:=(pi (by positivity)).mp h
    mem_filter.mpr ⟨mem_Icc.mpr ⟨q.pos,Nat.le_floor b⟩,
     q.primeFactors▸singleton_subset_iff.mpr ((pi Np.le).mpr ⟨q,a,b.trans XN⟩)⟩))
 have Al:(1+log s-t)*mertensProd Y*(N/m) ≤
   semigroupCount (primesIoc Y A) ((N:ℝ)/m):=by
  set X:=(N:ℝ)/m;have lt:=(gt hm).2;have Xp:0<X:=by positivity
  set Ph:=primesIoc A X;have XN:X≤N:=div_le_self Np.le (mod_cast (mem_Icc.mp hm).1)
  set Q:=∏p∈primesLe Y,p;let R (Z:ℝ):=(Icc 1 ⌊Z⌋₊).filter (·.Coprime Q)
  have cp {Z} (h:0≤Z) : |((R Z).card:ℝ)-mertensProd Y*Z| ≤ E :=
   fP (primesLe Y) (fun _ m=>(mem_filter.mp m).2) h
  have cd:((R X).card:ℝ)≤ semigroupCount (primesIoc Y A) X+∑p∈Ph,((R (X/p)).card:ℝ)
   := by
   have cv:=(card_le_card (s:=R X \ semigroupLe (primesIoc Y A) X)
    (t:=Ph.biUnion fun p=>(R (X/p)).image (p * ·)) fun n hn=>by
    obtain⟨nR,nP⟩:=mem_sdiff.mp hn;obtain⟨nI,nc⟩:=mem_filter.mp nR
    have ⟨p,pf,pA⟩:∃p∈n.primeFactors,p∉primesIoc Y A:=by
     by_contra h;exact nP (mem_filter.mpr ⟨nI,fun p m=>by_contra fun g=>h ⟨p,m,g⟩⟩)
    rcases Nat.mem_primeFactors.mp pf with ⟨pr,⟨q,rfl⟩,n0⟩
    have qp:0<q:=Nat.pos_of_ne_zero fun h=>by simp[h] at n0
    have pq:=(mod_cast (mem_Icc.mp nI).2:(p:ℝ)*q ≤ ⌊X⌋₊).trans (Nat.floor_le Xp.le)
    exact mem_biUnion.mpr ⟨p,(pi Xp.le).mpr ⟨pr,lt_of_not_ge fun h=>pA ((pi (by linarith)).mpr
     ⟨pr,lt_of_not_ge fun g=>pr.ne_one (Nat.dvd_one.mp (nc.gcd_eq_one▸Nat.dvd_gcd
      (dvd_mul_right p q) (dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
       (Nat.le_floor g)),pr⟩)))),h⟩),(le_mul_of_one_le_right (by positivity)
     (mod_cast qp)).trans pq⟩,mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨qp,Nat.le_floor
     ((le_div_iff₀' (mod_cast pr.pos)).mpr pq)⟩,(Nat.coprime_mul_iff_left.mp nc).2⟩,rfl⟩⟩).trans
    (card_biUnion_le.trans (sum_le_sum fun _ _=>card_image_le))
   have := card_sdiff_add_card_inter (R X) (semigroupLe (primesIoc Y A) X)
   have := card_le_card (inter_subset_right (s₁:=R X) (s₂:=semigroupLe (primesIoc Y A) X))
   unfold semigroupCount;exact_mod_cast (by omega : (R X).card≤_+_)
  have hs:(∑p∈Ph,((R (X/p)).card:ℝ))≤ mertensProd Y*X*(∑p∈Ph,(1:ℝ)/p) +
    E*Ph.card:=(sum_le_sum (s:=Ph) (g:=fun p:ℕ=>mertensProd Y*X*(1/p)+E)
   fun p _=>by
   have q:=(abs_le.mp (cp (by positivity : 0≤X/p))).2
   rw[←mul_div_assoc,div_eq_mul_one_div (_*_),sub_le_iff_le_add,add_comm] at q
   exact q).trans_eq
   (by rw[sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_comm _ E])
  have ih:(∑p∈Ph,(1:ℝ)/p) ≤ -log s+t/2:=by
   have hi:=(abs_le.mp (aY hms a2 lt)).2;rw[log_rpow Np] at hi
   have h0:=log_le_log (div_pos (log_pos (by linarith : 1<X)) (mul_pos s0 lN))
    (kD (log_le_log Xp XN) (mul_pos s0 lN).le)
   rw[mul_comm s,div_mul_eq_div_div (log N),div_self lN.ne',one_div,log_inv] at h0
   have q:=z1 (by norm_num : 4≠0) (kL
    ((le_max_right ..).trans (le_max_right ..)) (by positivity))
   rw[mul_comm (log N)] at h0;rw[div_div,←mul_pow] at q;linarith only[hi,h0,q]
  have pc:(Ph.card:ℝ)*(s*log N)≤2*N :=
   (((sum_const _).trans (nsmul_eq_mul ..)).symm.trans_le ((sum_le_sum fun p h=>log_rpow Np s ▸
    log_le_log (by positivity) (mem_filter.mp h).2.2.le).trans (sum_le_sum_of_subset_of_nonneg
    (fun _ h=>mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
     (((pi Xp.le).mp h).2.2.trans XN))),(mem_filter.mp h).2.1⟩) fun _ h _ =>
    log_nonneg (mod_cast (mem_filter.mp h).2.pos)))).trans
   ((aI N1.le).trans (by nlinarith[bY.2.1]))
  have q1:3*E*m/(mertensProd Y*s)/log N≤t/2 :=
   (kD (kD (by gcongr : _≤3*E*K)
    (by positivity))
    lN.le).trans (by simpa only[pow_one] using z1 one_ne_zero (kL
     ((le_max_left ..).trans (le_max_right ..)) (by positivity)))
  have q2:E*(3*N/(s*log N)) =
    mertensProd Y*X*(3*E*m/(mertensProd Y*s)/log N):=by
   dsimp only[X];simp only[div_eq_mul_inv,mul_inv]
   linear_combination (3*E*N*s⁻¹*(log N)⁻¹*m*(m:ℝ)⁻¹)*(mul_inv_cancel₀ PY.ne').symm
    + (3*E*N*s⁻¹*(log N)⁻¹)*(mul_inv_cancel₀ mp.ne').symm
  have Qe:E*(1+Ph.card)≤ mertensProd Y*X*(t/2) :=
   ((kL ((le_div_iff₀ (mul_pos s0 lN)).mpr
    (by nlinarith only[pc,s0,t0,lN,log_le_sub_one_of_pos Np]))
    (by positivity)).trans_eq q2).trans
    (kL q1 (by positivity))
  have e0:(1+log s-t)*mertensProd Y*X=mertensProd Y*X -
   mertensProd Y*X*(-log s+t/2)-mertensProd Y*X*(t/2):=by ring
  linarith only[cd,hs,Qe,e0,(abs_le.mp (cp Xp.le)).1,
   kL ih (mul_nonneg PY.le Xp.le)]
 have e1:s*(1+log s-t)*mertensProd Y*(N:ℝ)^2/(m*l*log N) =
   (1+log s-t)*mertensProd Y*(N/m)*(s*N/(l*log N)):=by
  simp only[div_eq_mul_inv,mul_inv];ring
 exact e1.trans_le
  (mul_le_mul Al Bl (by positivity) (Nat.cast_nonneg _))
open Filter in
private lemma kv : (∀Y,2≤Y→∀K,1≤K→ smoothVarK Y K≤liminf normProd atTop) ∧
 smoothVar≤liminf normProd atTop∧liminf normProd atTop≤11000000:=by
 have YK Y (hY:2≤Y) K (hK:1≤K):smoothVarK Y K≤liminf normProd atTop:=by
  have h1:Tendsto (fun n:ℕ=>1-((n:ℝ)+5)⁻¹) atTop (nhds 1):=by
   simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(5:ℝ)))))
  have hl:Tendsto (fun n:ℕ=>log (1-((n:ℝ)+5)⁻¹)) atTop (nhds 0):=by
   simpa[Function.comp_def] using (continuousAt_log (one_ne_zero:(1:ℝ)≠0)).tendsto.comp h1
  exact le_of_tendsto (by simpa using (h1.mul (h1.add hl)).mul_const (smoothVarK Y K))
   (.of_forall fun n=>by
   simpa[sub_eq_add_neg,add_right_comm] using eH hY hK (by positivity)
    ((inv_lt_comm₀ (by positivity) (by norm_num)).mpr (by linarith[n.cast_nonneg (α:=ℝ)])))
 exact⟨YK,csSup_le ⟨_,2,le_rfl,1,le_rfl,rfl⟩ fun _ ⟨Y,hY,K,hK,e⟩=>e▸YK Y hY K hK,
  liminf_le_of_frequently_le ((eventually_ge_atTop 2).mono fun _ h =>
   (ao h).2).frequently ⟨0,eventually_map.mpr ((eventually_ge_atTop 2).mono
    fun _ h=>(ao h).1)⟩⟩
open Filter in
private lemma kw : Tendsto normProd atTop (nhds (liminf normProd atTop)):=
 Metric.tendsto_atTop.mpr fun d hd=>by
  obtain⟨YK,_,Lh⟩:=kv;set et:=min (1/4) (d/3);set e:=et/22000000
  obtain⟨Y0,hY0,sY⟩:=uniform_sepYK_reduction (by positivity : 0<et)
  obtain⟨Y1,_,tY⟩:=kt (ep:=e) (by positivity)
   (by dsimp[e];linarith[min_le_left (1/4) (d/3)])
  have Y2:2≤ max Y0 Y1:=by linarith[le_max_left Y0 Y1]
  obtain⟨K,N0,hK,sN⟩:=sY _ (le_max_left ..);obtain⟨N2,KN,tN⟩:=tY _ (le_max_right ..) K hK
  rcases eventually_atTop.mp (eventually_lt_of_lt_liminf (sub_lt_self _ hd) ⟨0,eventually_map.mpr
   ((eventually_ge_atTop 2).mono fun _ h=>(ao h).1)⟩) with ⟨Nl,hNl⟩
  refine⟨max (max N0 N2) Nl,fun N hN => ?_⟩
  have h2:=((le_max_right ..).trans (le_max_left ..)).trans hN
  obtain⟨A,B,AB,mx⟩:=b7 N
  obtain⟨A',B',_,_,sp,dr⟩:=sN N (((le_max_left ..).trans (le_max_left ..)).trans hN) A B AB
  obtain⟨PA,PB,dj,un,up⟩:=cy Y2 hK (KN.trans h2) sp
  obtain⟨ka,k0,_,h1,h2'⟩:=tN N h2 PA PB dj un
  exact Real.dist_eq _ _▸abs_lt.mpr ⟨by linarith[hNl N ((le_max_right ..).trans hN)],
   by linarith[show normProd N-A'.card*B'.card*log N/N^2≤et by
       rw[normProd,mx];simpa[sub_mul,sub_div] using dr,up (ka+e) (by positivity) h1,
      min_le_right (1/4) (d/3),(kL ((YK _ Y2 K hK).trans Lh)
       (by positivity : 0≤2*e)).trans_eq (by dsimp[e];ring : _=et)]⟩
end
open Filter in
/-- The variational supremum `smoothVar` is a lower bound for the limit inferior of the
normalized optimal product-set size `normProd N` as `N` tends to infinity. -/
theorem smoothVar_le_liminf : smoothVar ≤ liminf normProd atTop :=
  kv.2.1

open Filter in
/-- Resolution of the limit variant of Erdos Problem 490: the normalized maximum product
`|A| * |B| * log N / N ^ 2` over subsets `A, B` of `{1, ..., N}` with all pairwise products
`a * b` distinct converges to a finite real limit `L` as `N` tends to infinity. -/
theorem erdos_490.variants.limit : ∃ L : ℝ, Tendsto (fun N : ℕ =>
    (sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
      x = A.card * B.card}) * Real.log N / N ^ 2) atTop (nhds L) :=
  ⟨liminf normProd atTop, kw⟩

open Filter in
/-- Explicit quantitative bounds on the Erdos 490 limit constant `L`: `normProd N` tends to `L`,
with `81706891 / 80621568 <= L`, `smoothVar <= L`, and `L <= 11000000`. -/
theorem erdos_490_limit_bounds :
    ∃ L : ℝ, Tendsto normProd atTop (nhds L) ∧
      (81706891 : ℝ) / 80621568 ≤ L ∧ smoothVar ≤ L ∧ L ≤ 11000000 :=
  ⟨liminf normProd atTop, kw, smoothVarK_lower_bound_2048.trans
    (kv.1 3 (by norm_num) 2048 (by norm_num)),
    kv.2.1, kv.2.2⟩

end Erdos490Proof

theorem OMA.solution : type_of% @Erdos490.erdos_490.variants.limit :=
  Erdos490Proof.erdos_490.variants.limit
