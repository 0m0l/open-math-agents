import OMAStatements.S_wpc_zeta_5_irrational
import Mathlib

/-
Based on Aabir Fauzan, ζ(5) is irrational, https://doi.org/10.5281/zenodo.22826419.
Adapted from Jihyeon Kim's formalization
https://github.com/simnalamburt/zeta5/tree/c7e0195a38cd095906792ea503ee826fd347eb5c
Combined modules, changed notation and formatting, adapted to the pinned Mathlib,
and replaced the external prime number theorem dependency.

MIT License

Copyright (c) 2026 Jihyeon Kim

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/

-- Defs
section
open Polynomial
namespace Zeta5
def K (n:ℕ):ℕ:=40*n
def N (n:ℕ):ℕ:=3*n
def dim (n:ℕ):ℕ:=37*n
def alpha:ℚ:=3/40
def lambda:ℚ:=37/40
def bigH:ℚ:=1+2*alpha
theorem N_eq_alpha_mul_K (n:ℕ):(N n:ℚ)=alpha*K n:=by
 simp only [N,K,alpha]; push_cast; ring
theorem dim_eq_lambda_mul_K (n:ℕ):(dim n:ℚ)=lambda*K n:=by
 simp only [dim,K,lambda]; push_cast; ring
theorem bigH_eq:bigH=23/20:=by norm_num [bigH,alpha]
noncomputable def poleDen (S:Finset ℕ):ℚ[X] := ∏ j∈S,(X+C ((j:ℚ)^2))
noncomputable def D (m:ℕ):ℚ[X]:=poleDen (Finset.Icc 1 m)
def H5 (j:ℕ):ℚ := ∑ v∈Finset.Icc 1 j,1/(v:ℚ)^5
theorem H5_succ (j:ℕ):H5 (j+1)=H5 j+((j+1:ℚ))⁻¹^5:=by
 rw [H5,H5,Finset.sum_Icc_succ_top (by omega)]
 push_cast
 rw [one_div,inv_pow]
def muMon (e:ℕ):ℚ :=
 (-1)^e*_root_.bernoulli (2*e+2)*((2*e+3)*(2*e+4)*(2*e+5))/24
noncomputable def mu:ℚ[X] →ₗ[ℚ] ℚ:=Polynomial.lsum fun e => muMon e • LinearMap.id
noncomputable def muPole (j:ℕ):ℚ[X] :=
 C ((j:ℚ)^4)*(X - C (H5 j)) - C (1/4)+C (1/(2*(j:ℚ)))
noncomputable def residue (A:ℚ[X]) (S:Finset ℕ) (j:ℕ):ℚ :=
 A.eval (-(j:ℚ)^2)/(derivative (poleDen S)).eval (-(j:ℚ)^2)
noncomputable def muX (A:ℚ[X]) (S:Finset ℕ):ℚ[X] :=
 C (mu (A /ₘ poleDen S)) + ∑ j∈S,C (residue A S j)*muPole j
noncomputable def G (n:ℕ):Matrix (Fin (dim n)) (Fin (dim n)) ℚ[X] :=
 Matrix.of fun i j => muX (D (N n)^6*X^((i:ℕ)+j)) (Finset.Icc 1 (K n))
noncomputable def Δ (n:ℕ):ℚ[X]:=(G n).det
def S (n:ℕ):ℚ :=
 ((K n).factorial:ℚ)^(2*dim n)*4^(dim n - 1) /
  (((N n).factorial:ℚ)^(12*dim n) *
   ∏ i∈Finset.Icc 1 (dim n - 1),((2*i).factorial:ℚ)^2)
noncomputable def F (n:ℕ):ℚ[X]:=C (S n)*Δ n
namespace Inner
variable (p n M:ℕ)
def classes:Finset ℕ:=Finset.Icc 1 ((p - 1)/2)
def ell (A a:ℕ):ℕ :=
 ((Finset.Icc 1 A).filter fun j => j ≡ a [MOD p] ∨ j+a ≡ 0 [MOD p]).card
def L0:ℤ:=4*M+10
def b (a:ℕ):ℤ:=3*ell p (N n) a
def rhs:ℤ:=dim n - L0 M+3*((N n:ℤ) - (N n/p:ℕ))
def T:ℤ:=rhs p n M/((p - 1)/2:ℕ)
def E:ℤ:=rhs p n M % ((p - 1)/2:ℕ)
def rank (a:ℕ):ℕ :=
 ((classes p).filter fun c =>
  ell p (K n) a < ell p (K n) c ∨ (ell p (K n) c=ell p (K n) a∧c < a)).card
def eps (a:ℕ):ℤ:=if (rank p n a:ℤ) < E p n M then 1 else 0
def L (a:ℕ):ℤ:=T p n M - b p n a+eps p n M a
def Z (a:ℕ):ℤ:=T p n M+eps p n M a
def w (a i:ℕ):ℚ:=i+b p n a - (ell p (K n) a+4:ℚ)/2
def w2 (a i:ℕ):ℤ:=2*i+2*b p n a - ell p (K n) a - 4
def zeroCap2:ℤ :=
 if hc:(classes p).Nonempty then
  (classes p).inf' hc fun c => 2*Z p n M c - ell p (K n) c - 4
 else 0
def w0 (i:ℕ):ℚ :=
 min (2*i+6*(N n/p:ℕ) - (K n/p:ℕ)+1/2:ℚ) ((zeroCap2 p n M:ℚ)/2)
def w02 (i:ℕ):ℤ :=
 min (4*i+12*(N n/p:ℕ) - 2*(K n/p:ℕ)+1:ℤ) (zeroCap2 p n M)
def gammaIn:ℤ :=
 (∑ a∈classes p, ∑ i∈Finset.range (L p n M a).toNat,w2 p n a i) +
  ∑ i∈Finset.range (L0 M).toNat,w02 p n M i
theorem w2_eq (a i:ℕ):(w2 p n a i:ℚ)=2*w p n a i:=by
 simp only [w2,w]; push_cast; ring
theorem w02_eq (i:ℕ):(w02 p n M i:ℚ)=2*w0 p n M i:=by
 simp only [w02,w0,Int.cast_min,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
  Int.cast_ofNat,Int.cast_one]
 rw [mul_min_of_nonneg _ _ (by norm_num:(0:ℚ)≤2)]
 congr 1 <;> ring
theorem gammaIn_eq:(gammaIn p n M:ℚ) =
  2*((∑ a∈classes p, ∑ i∈Finset.range (L p n M a).toNat,w p n a i) +
   ∑ i∈Finset.range (L0 M).toNat,w0 p n M i):=by
 simp only [gammaIn,mul_add,Finset.mul_sum]
 push_cast
 simp only [w2_eq,w02_eq]
theorem zeroCap2_eq (hc:(classes p).Nonempty) :
  (zeroCap2 p n M:ℚ)/2 =
   (classes p).inf' hc fun c => (Z p n M c:ℚ) - (ell p (K n) c+4:ℚ)/2:=by
 simp only [zeroCap2,hc, ↓reduceDIte]
 rw [Finset.apply_inf'_eq_inf'_comp hc (fun x:ℤ => (x:ℚ)/2)]
 ·congr 1
  ext c
  simp only [Function.comp_apply]
  push_cast
  ring
 ·intro x y
  rw [Int.cast_min,min_div_div_right (by norm_num:(0:ℚ)≤2)]
end Inner
namespace Outer
variable (p n:ℕ)
def v:ℤ:=(K n % p:ℕ)
def u:ℤ:=max 0 ((N n:ℤ)+v p n - p+1)
def t:ℤ:=min (N n:ℤ) (v p n)+u p n
def r:ℤ:=max 0 ((K n:ℤ)+4*N n - 2*p+2)
def gammaOut:ℤ :=
 if K n < p then 0
 else if K n<2*p then
  -7*((K n:ℤ) - p)+6*t p n - 1 - min (r p n) ((p:ℤ) - 1 - N n+u p n)
 else
  -7*((K n:ℤ) - p)+3+12*N n+5*t p n - min (r p n) ((p:ℤ)+u p n)
end Outer
noncomputable def Lexp (p n M:ℕ):ℤ :=
 if p*M ≤ K n then
  -6*(dim n:ℤ)*Nat.log p (5*K n) - dim n*padicValNat p 24
 else if 3*p ≤ K n then padicValRat p (S n)+Inner.gammaIn p n M
 else padicValRat p (S n)+Outer.gammaOut p n
noncomputable def normFactor (n M:ℕ):ℚ :=
 ∏ p∈(Finset.range (2*dim n+1)).filter Nat.Prime,(p:ℚ)^(-Lexp p n M)
noncomputable def Q (n M:ℕ):ℚ[X]:=C (normFactor n M)*F n
theorem poleDen_monic (S:Finset ℕ):(poleDen S).Monic :=
 monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
theorem natDegree_poleDen (S:Finset ℕ):(poleDen S).natDegree=S.card:=by
 rw [poleDen,natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
 simp only [natDegree_X_add_C,Finset.sum_const,smul_eq_mul,mul_one]
theorem D_monic (m:ℕ):(D m).Monic:=poleDen_monic _
theorem natDegree_D (m:ℕ):(D m).natDegree=m:=by
 simp [D,natDegree_poleDen]
theorem mu_apply (P:ℚ[X]):mu P=P.sum fun e c => muMon e*c:=by
 simp [mu,lsum_apply]
theorem mu_monomial (e:ℕ) (c:ℚ):mu (monomial e c)=muMon e*c:=by
 simp [mu_apply]
theorem S_pos (n:ℕ):0 < S n:=by
 unfold S
 positivity
theorem normFactor_pos (n M:ℕ):0 < normFactor n M:=by
 unfold normFactor
 refine Finset.prod_pos fun p hp => zpow_pos ?_ _
 exact_mod_cast (Finset.mem_filter.1 hp).2.pos
end Zeta5
end

-- Degree
section
open Polynomial Matrix
namespace Zeta5
theorem muPole_eq (j:ℕ) :
  muPole j=C ((j:ℚ)^4)*X+C (-(j:ℚ)^4*H5 j - 1/4+1/(2*j)):=by
 simp only [muPole,map_add,map_sub,map_mul,map_neg]
 ring
theorem natDegree_muPole_le (j:ℕ):(muPole j).natDegree≤1:=by
 rw [muPole_eq]
 compute_degree
theorem natDegree_muX_le (A:ℚ[X]) (S:Finset ℕ):(muX A S).natDegree≤1:=by
 rw [muX]
 refine natDegree_add_le_of_degree_le (by simp) ?_
 refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
 exact natDegree_C_mul_le _ _ |>.trans (natDegree_muPole_le j)
theorem coeff_muPole_one (j:ℕ):(muPole j).coeff 1=(j:ℚ)^4:=by
 rw [muPole_eq,coeff_add,coeff_C_mul_X,coeff_C]
 simp
theorem coeff_muX_one (A:ℚ[X]) (S:Finset ℕ) :
  (muX A S).coeff 1 = ∑ j∈S,residue A S j*(j:ℚ)^4:=by
 simp [muX,finsetSum_coeff,coeff_muPole_one]
noncomputable def Gconst (n:ℕ):Matrix (Fin (dim n)) (Fin (dim n)) ℚ :=
 (G n).map fun p => p.coeff 0
noncomputable def Glin (n:ℕ):Matrix (Fin (dim n)) (Fin (dim n)) ℚ :=
 (G n).map fun p => p.coeff 1
theorem G_eq (n:ℕ):G n=(X:ℚ[X]) • (Glin n).map C+(Gconst n).map C:=by
 ext i j:1
 simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Glin,Gconst,G,of_apply,
  smul_eq_mul]
 conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (natDegree_muX_le _ _)]
 ring
theorem natDegree_Δ_le (n:ℕ):(Δ n).natDegree ≤ dim n:=by
 rw [Δ,G_eq]
 simpa using natDegree_det_X_add_C_le (Glin n) (Gconst n)
theorem coeff_Δ_dim (n:ℕ):(Δ n).coeff (dim n)=(Glin n).det:=by
 rw [Δ,G_eq]
 simpa using coeff_det_X_add_C_card (Glin n) (Gconst n)
def pole (n:ℕ) (k:Fin (dim n)):ℕ:=N n+1+k
def node (n:ℕ) (k:Fin (dim n)):ℚ := -((pole n k:ℕ):ℚ)^2
noncomputable def weight (n:ℕ) (k:Fin (dim n)):ℚ :=
 residue (D (N n)^6) (Finset.Icc 1 (K n)) (pole n k)*((pole n k:ℕ):ℚ)^4
theorem residue_mul_X_pow (A:ℚ[X]) (S:Finset ℕ) (j s:ℕ) :
  residue (A*X^s) S j=residue A S j*(-(j:ℚ)^2)^s:=by
 simp only [residue,eval_mul,eval_pow,eval_X]
 ring
theorem eval_D_eq_zero {m j:ℕ} (hj:j∈Finset.Icc 1 m):(D m).eval (-(j:ℚ)^2)=0:=by
 rw [D,poleDen,eval_prod]
 exact Finset.prod_eq_zero hj (by simp)
theorem eval_D_ne_zero {m j:ℕ} (hj:m < j):(D m).eval (-(j:ℚ)^2)≠0:=by
 rw [D,poleDen,eval_prod,Finset.prod_ne_zero_iff]
 intro i hi
 have hi':i < j:=(Finset.mem_Icc.1 hi).2.trans_lt hj
 have:(i:ℚ)^2<(j:ℚ)^2:=by
  have:(i:ℚ) < j:=by exact_mod_cast hi'
  nlinarith [(Nat.cast_nonneg i:(0:ℚ) ≤ i)]
 simp only [eval_add,eval_X,eval_C]
 linarith
theorem Glin_apply (n:ℕ) (i j:Fin (dim n)) :
  Glin n i j = ∑ k:Fin (dim n),node n k^(i:ℕ)*weight n k*node n k^(j:ℕ):=by
 rw [Glin,map_apply,G,of_apply,coeff_muX_one]
 have hsub:Finset.Icc (N n+1) (K n) ⊆ Finset.Icc 1 (K n) :=
  Finset.Icc_subset_Icc (by omega) le_rfl
 rw [← Finset.sum_subset hsub fun k hk hk' => ?_]
 ·have hlen:K n+1 - (N n+1)=dim n:=by simp only [K,N,dim]; omega
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,hlen,
   ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [weight,node,pole,residue_mul_X_pow]
  push_cast
  ring
 ·have:k ≤ N n:=by
   simp only [Finset.mem_Icc,not_and,not_le] at hk hk'
   omega
  have h0:=eval_D_eq_zero (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1,this⟩)
  simp [residue,h0]
theorem Glin_eq (n:ℕ) :
  Glin n=(vandermonde (node n))ᵀ*diagonal (weight n)*vandermonde (node n):=by
 ext i j
 rw [Glin_apply,mul_apply]
 refine Finset.sum_congr rfl fun k _ => ?_
 simp [mul_diagonal,vandermonde_apply]
theorem det_Glin (n:ℕ) :
  (Glin n).det=(vandermonde (node n)).det^2 * ∏ k,weight n k:=by
 rw [Glin_eq,det_mul,det_mul,det_transpose,det_diagonal]
 ring
theorem node_injective (n:ℕ):Function.Injective (node n):=by
 intro k l h
 simp only [node,pole,neg_inj] at h
 have h':((N n+1+k:ℕ):ℚ)=(N n+1+l:ℕ) :=
  (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1 h
 exact Fin.ext (by exact_mod_cast (Nat.add_left_cancel (Nat.cast_injective h')))
theorem eval_derivative_D_ne_zero {m j:ℕ} (hj:j∈Finset.Icc 1 m) :
  (derivative (D m)).eval (-(j:ℚ)^2)≠0:=by
 have hsep:(D m).Separable:=by
  have:D m = ∏ i∈Finset.Icc 1 m,(X - C (-(i:ℚ)^2)):=by
   simp [D,poleDen,sub_eq_add_neg]
  rw [this,separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  have:(x:ℚ)^2=(y:ℚ)^2:=neg_inj.1 hxy
  exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg x) (Nat.cast_nonneg y)).1 this
 exact hsep.eval₂_derivative_ne_zero (RingHom.id ℚ) (x := -(j:ℚ)^2) (eval_D_eq_zero hj)
theorem weight_ne_zero (n:ℕ) (k:Fin (dim n)):weight n k≠0:=by
 have hk:=k.isLt
 have hpole:pole n k∈Finset.Icc 1 (K n):=by
  simp only [pole,Finset.mem_Icc,K,N,dim] at hk ⊢
  omega
 have hN:N n < pole n k:=by simp [pole]; omega
 simp only [weight,residue,eval_pow]
 refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (eval_D_ne_zero hN)) ?_) ?_
 ·exact eval_derivative_D_ne_zero (by simpa [D] using hpole)
 ·have:=(Finset.mem_Icc.1 hpole).1
  exact pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
theorem det_Glin_ne_zero (n:ℕ):(Glin n).det≠0:=by
 rw [det_Glin]
 refine mul_ne_zero (pow_ne_zero _ (det_vandermonde_ne_zero_iff.2 (node_injective n))) ?_
 exact Finset.prod_ne_zero_iff.2 fun k _ => weight_ne_zero n k
theorem natDegree_Δ (n:ℕ):(Δ n).natDegree=dim n :=
 natDegree_eq_of_le_of_coeff_ne_zero (natDegree_Δ_le n)
  (by rw [coeff_Δ_dim]; exact det_Glin_ne_zero n)
theorem natDegree_F (n:ℕ):(F n).natDegree=dim n:=by
 rw [F,natDegree_C_mul (S_pos n).ne',natDegree_Δ]
theorem natDegree_Q (n M:ℕ):(Q n M).natDegree=dim n:=by
 rw [Q,natDegree_C_mul (normFactor_pos n M).ne',natDegree_F]
end Zeta5
end

-- PoleIntegrals
section
open Real MeasureTheory Set Filter Topology
namespace Zeta5
noncomputable def r5 (a y:ℝ):ℝ :=
 (y^5 - 10*a^2*y^3+5*a^4*y)/(y^2+a^2)^5
theorem tendsto_pow_div_sq_add_sq_pow (a:ℝ) {m p:ℕ} (h:m<2*p) :
  Tendsto (fun y:ℝ => y^m/(y^2+a^2)^p) atTop (𝓝 0):=by
 refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
 filter_upwards [eventually_ge_atTop 1] with y hy
 have hy0:0 < y:=by linarith
 rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
 calc
  y^m ≤ y^(2*p - 1):=pow_le_pow_right₀ hy (by omega)
  _=y⁻¹*(y^2)^p:=by
    rw [← pow_mul,eq_inv_mul_iff_mul_eq₀ hy0.ne',← pow_succ']
    congr 1
    omega
  _ ≤ y⁻¹*(y^2+a^2)^p:=by gcongr; nlinarith [sq_nonneg a]
theorem integrableOn_inv_sq_add_sq {a:ℝ} (ha:a≠0) :
  IntegrableOn (fun y:ℝ => 1/(y^2+a^2)) (Ioi 0):=by
 have h:=(integrable_inv_one_add_sq.comp_div ha).const_mul (a^2)⁻¹
 refine (h.congr (Eventually.of_forall fun y => ?_)).integrableOn
 have:y^2+a^2≠0:=by positivity
 field_simp
 ring
theorem integrableOn_of_le_inv_sq_add_sq {f:ℝ → ℝ} {a C:ℝ} (ha:a≠0)
  (hf:ContinuousOn f (Ioi 0)) (hb : ∀ y∈Ioi (0:ℝ), |f y| ≤ C/(y^2+a^2)) :
  IntegrableOn f (Ioi 0):=by
 refine Integrable.mono' ((integrableOn_inv_sq_add_sq ha).const_mul C)
  (hf.aestronglyMeasurable measurableSet_Ioi) ?_
 refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y hy => ?_)
 rw [Real.norm_eq_abs,mul_one_div]
 exact hb y hy
theorem abs_r5_le {a y:ℝ} (hy:0 ≤ y) : |r5 a y| ≤ 5*y/(y^2+a^2)^3:=by
 rcases eq_or_lt_of_le hy with rfl | hy'
 ·simp [r5]
 have hd:0 < y^2+a^2:=by positivity
 rw [r5,abs_div,abs_of_pos (by positivity:0<(y^2+a^2)^5),
  div_le_div_iff₀ (by positivity) (by positivity)]
 have hnum : |y^5 - 10*a^2*y^3+5*a^4*y| ≤ 5*y*(y^2+a^2)^2:=by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (y^2),sq_nonneg (a^2),mul_nonneg hy (sq_nonneg a),
   mul_nonneg hy (sq_nonneg (a^2)),mul_nonneg hy (sq_nonneg y),
   mul_nonneg (mul_nonneg hy (sq_nonneg a)) (sq_nonneg y)]
 calc
  |y^5 - 10*a^2*y^3+5*a^4*y| * (y^2+a^2)^3
   ≤ 5*y*(y^2+a^2)^2*(y^2+a^2)^3:=by gcongr
  _=5*y*(y^2+a^2)^5:=by ring
theorem continuousOn_r5 {a:ℝ} (ha:a≠0):Continuous (r5 a):=by
 unfold r5
 exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity
noncomputable def R4 (a y:ℝ):ℝ :=
 -(y^4 - 6*a^2*y^2+a^4)/(4*(y^2+a^2)^4)
theorem hasDerivAt_R4 {a:ℝ} (ha:a≠0) (y:ℝ):HasDerivAt (R4 a) (r5 a y) y:=by
 have hd:y^2+a^2≠0:=by positivity
 have h1:=(((hasDerivAt_pow 4 y).sub ((hasDerivAt_pow 2 y).const_mul (6*a^2))).add_const
  (a^4)).neg
 have h2:=(((hasDerivAt_pow 2 y).add_const (a^2)).pow 4).const_mul 4
 convert h1.div h2 (mul_ne_zero four_ne_zero (pow_ne_zero _ hd)) using 1
 ·rfl
 ·rfl
 ·ext x
  simp [R4]
 ·simp only [r5,Pi.neg_apply,Pi.sub_apply,Pi.pow_apply]
  norm_num
  field_simp
  ring
theorem tendsto_R4 (a:ℝ):Tendsto (R4 a) atTop (𝓝 0):=by
 have h4:=tendsto_pow_div_sq_add_sq_pow a (m:=4) (p:=4) (by norm_num)
 have h2:=tendsto_pow_div_sq_add_sq_pow a (m:=2) (p:=4) (by norm_num)
 have h0:=tendsto_pow_div_sq_add_sq_pow a (m:=0) (p:=4) (by norm_num)
 have:=((h4.sub (h2.const_mul (6*a^2))).add (h0.const_mul (a^4))).neg.div_const 4
 simp only [mul_zero,sub_zero,add_zero,neg_zero,zero_div] at this
 refine this.congr fun y => ?_
 have hd:0 < y^2+a^2 ∨ y^2+a^2=0:=by
  rcases eq_or_lt_of_le (by positivity:0 ≤ y^2+a^2) with h | h
  ·exact Or.inr h.symm
  ·exact Or.inl h
 rcases hd with hd | hd
 ·simp only [R4]
  field_simp
 ·simp [R4,hd]
theorem integrableOn_r5 {a:ℝ} (ha:0 < a):IntegrableOn (r5 a) (Ioi 0):=by
 refine integrableOn_of_le_inv_sq_add_sq (C:=5/(2*a^3)) ha.ne'
  (continuousOn_r5 ha.ne').continuousOn fun y hy => ?_
 have hy:0 < y:=hy
 refine (abs_r5_le hy.le).trans ?_
 have hd:0 < y^2+a^2:=by positivity
 rw [div_le_div_iff₀ (by positivity) hd]
 have h2a:2*a*y ≤ y^2+a^2:=by nlinarith [sq_nonneg (y - a)]
 have ha2:a^2 ≤ y^2+a^2:=by nlinarith [sq_nonneg y]
 calc
  5*y*(y^2+a^2)=5*(2*a*y)*(y^2+a^2)/(2*a):=by
    field_simp
  _≤5*(y^2+a^2)*(y^2+a^2)/(2*a):=by gcongr
  _=5/(2*a^3)*(a^2*(y^2+a^2)^2):=by field_simp
  _≤5/(2*a^3)*((y^2+a^2)*(y^2+a^2)^2):=by gcongr
  _=5/(2*a^3)*(y^2+a^2)^3:=by ring
theorem integral_r5 {a:ℝ} (ha:0 < a) : ∫ y in Ioi 0,r5 a y=1/(4*a^4):=by
 rw [integral_Ioi_of_hasDerivAt_of_tendsto (f:=R4 a)
  (hasDerivAt_R4 ha.ne' 0).continuousAt.continuousWithinAt
  (fun y _ => hasDerivAt_R4 ha.ne' y) (integrableOn_r5 ha) (tendsto_R4 a)]
 simp only [R4]
 field_simp
 ring
noncomputable def q5 (a y:ℝ):ℝ :=
 (y^4 - 10*a^2*y^2+5*a^4)/(y^2+a^2)^5
theorem r5_eq_mul_q5 (a y:ℝ):r5 a y=y*q5 a y:=by
 simp only [r5,q5]
 ring
theorem tendsto_arctan_div (a:ℝ) (ha:0 < a) :
  Tendsto (fun y:ℝ => arctan (y/a)) atTop (𝓝 (π/2)) :=
 (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const ha)
theorem hasDerivAt_arctan_div {a:ℝ} (ha:a≠0) (y:ℝ) :
  HasDerivAt (fun y:ℝ => arctan (y/a)) (a/(y^2+a^2)) y:=by
 have:=((hasDerivAt_id y).div_const a).arctan
 convert this using 1
 ·simp only [id]
 ·have:y^2+a^2≠0:=by positivity
  simp only [id]
  field_simp
  ring
noncomputable def F1 (a y:ℝ):ℝ :=
 y*(12*a^6+14*a^4*y^2+11*a^2*y^4+3*y^6) /
  (3*a^4*(y^2+a^2)^4)+arctan (y/a)/a^5
theorem hasDerivAt_F1 {a:ℝ} (ha:a≠0) (y:ℝ):HasDerivAt (F1 a) (q5 a y) y:=by
 have hd:y^2+a^2≠0:=by positivity
 have h1:=(hasDerivAt_id y).mul ((((((hasDerivAt_pow 2 y).const_mul (14*a^4)).const_add
  (12*a^6)).add ((hasDerivAt_pow 4 y).const_mul (11*a^2))).add
  ((hasDerivAt_pow 6 y).const_mul 3)))
 have h2:=(((hasDerivAt_pow 2 y).add_const (a^2)).pow 4).const_mul (3*a^4)
 have h3:=(hasDerivAt_arctan_div ha y).div_const (a^5)
 convert (h1.div h2 (mul_ne_zero (by positivity) (pow_ne_zero _ hd))).add h3 using 1
 ·rfl
 ·rfl
 ·ext x
  simp [F1]
 ·simp only [q5,Pi.add_apply,Pi.pow_apply,id]
  norm_num
  field_simp
  ring
theorem tendsto_F1 {a:ℝ} (ha:0 < a):Tendsto (F1 a) atTop (𝓝 (π/(2*a^5))):=by
 have t1:=tendsto_pow_div_sq_add_sq_pow a (m:=1) (p:=4) (by norm_num)
 have t3:=tendsto_pow_div_sq_add_sq_pow a (m:=3) (p:=4) (by norm_num)
 have t5:=tendsto_pow_div_sq_add_sq_pow a (m:=5) (p:=4) (by norm_num)
 have t7:=tendsto_pow_div_sq_add_sq_pow a (m:=7) (p:=4) (by norm_num)
 have:=((((t1.const_mul (12*a^6)).add (t3.const_mul (14*a^4))).add
  (t5.const_mul (11*a^2))).add (t7.const_mul 3)).div_const (3*a^4) |>.add
  ((tendsto_arctan_div a ha).div_const (a^5))
 simp only [mul_zero,add_zero,zero_div,zero_add] at this
 convert this using 2 with y
 ·simp only [F1]
  have:y^2+a^2≠0:=by positivity
  field_simp
 ·field_simp
theorem integrableOn_q5 {a:ℝ} (ha:0 < a):IntegrableOn (q5 a) (Ioi 0):=by
 have hcont:Continuous (q5 a):=by
  unfold q5
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity
 refine integrableOn_of_le_inv_sq_add_sq (C:=5/a^4) ha.ne' hcont.continuousOn
  fun y hy => ?_
 have hy:0 < y:=hy
 have hd:0 < y^2+a^2:=by positivity
 have ha2:a^2 ≤ y^2+a^2:=by nlinarith [sq_nonneg y]
 rw [q5,abs_div,abs_of_pos (pow_pos hd 5),div_le_div_iff₀ (pow_pos hd 5) hd]
 have hnum : |y^4 - 10*a^2*y^2+5*a^4| ≤ 5*(y^2+a^2)^2:=by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y^2),sq_nonneg (a^2),sq_nonneg (a*y)]
 calc
  |y^4 - 10*a^2*y^2+5*a^4| * (y^2+a^2)
   ≤ 5*(y^2+a^2)^2*(y^2+a^2):=by gcongr
  _=5/a^4*((a^2)^2*(y^2+a^2)^3):=by field_simp
  _≤5/a^4*((y^2+a^2)^2*(y^2+a^2)^3):=by gcongr
  _=5/a^4*(y^2+a^2)^5:=by ring
theorem integral_q5 {a:ℝ} (ha:0 < a) : ∫ y in Ioi 0,q5 a y=π/(2*a^5):=by
 rw [integral_Ioi_of_hasDerivAt_of_tendsto (f:=F1 a)
  (hasDerivAt_F1 ha.ne' 0).continuousAt.continuousWithinAt
  (fun y _ => hasDerivAt_F1 ha.ne' y) (integrableOn_q5 ha) (tendsto_F1 ha)]
 simp [F1]
noncomputable def yk5 (a k y:ℝ):ℝ:=y/(y^2+k^2)*r5 a y
noncomputable def NK (a k y:ℝ):ℝ :=
 12*a^8*(a^2+k^2)+a^2*(14*a^6+73*a^4*k^2 - 20*a^2*k^4 +
  5*k^6)*y^2+(11*a^6+61*a^4*k^2+a^2*k^4 - k^6)*y^4 +
  3*(a^4+6*a^2*k^2+k^4)*y^6
noncomputable def FK (a k y:ℝ):ℝ :=
 y*NK a k y/(3*(a^2 - k^2)^4*(y^2+a^2)^4) +
  a*(a^4+10*a^2*k^2+5*k^4)/(a^2 - k^2)^5*arctan (y/a) -
  k*(5*a^4+10*a^2*k^2+k^4)/(a^2 - k^2)^5*arctan (y/k)
theorem hasDerivAt_FK {a k:ℝ} (ha:a≠0) (hk:k≠0) (hak:a^2 - k^2≠0) (y:ℝ) :
  HasDerivAt (FK a k) (yk5 a k y) y:=by
 have hd:y^2+a^2≠0:=by positivity
 have hdk:y^2+k^2≠0:=by positivity
 have h1:=(hasDerivAt_id y).mul (((((hasDerivAt_pow 2 y).const_mul
  (a^2*(14*a^6+73*a^4*k^2 - 20*a^2*k^4+5*k^6))).const_add
  (12*a^8*(a^2+k^2))).add ((hasDerivAt_pow 4 y).const_mul
  (11*a^6+61*a^4*k^2+a^2*k^4 - k^6))).add
  ((hasDerivAt_pow 6 y).const_mul (3*(a^4+6*a^2*k^2+k^4))))
 have h2:=(((hasDerivAt_pow 2 y).add_const (a^2)).pow 4).const_mul (3*(a^2 - k^2)^4)
 have h3:=(hasDerivAt_arctan_div ha y).const_mul
  (a*(a^4+10*a^2*k^2+5*k^4)/(a^2 - k^2)^5)
 have h4:=(hasDerivAt_arctan_div hk y).const_mul
  (k*(5*a^4+10*a^2*k^2+k^4)/(a^2 - k^2)^5)
 convert ((h1.div h2 (mul_ne_zero (by positivity) (pow_ne_zero _ hd))).add h3).sub h4 using 1
 ·rfl
 ·rfl
 ·ext x
  simp [FK,NK]
 ·simp only [yk5,r5,Pi.add_apply,Pi.pow_apply,id]
  norm_num
  field_simp
  ring
theorem tendsto_FK {a k:ℝ} (ha:0 < a) (hk:0 < k) (hak:a^2 - k^2≠0) :
  Tendsto (FK a k) atTop (𝓝 (π/(2*(a+k)^5))):=by
 have t1:=tendsto_pow_div_sq_add_sq_pow a (m:=1) (p:=4) (by norm_num)
 have t3:=tendsto_pow_div_sq_add_sq_pow a (m:=3) (p:=4) (by norm_num)
 have t5:=tendsto_pow_div_sq_add_sq_pow a (m:=5) (p:=4) (by norm_num)
 have t7:=tendsto_pow_div_sq_add_sq_pow a (m:=7) (p:=4) (by norm_num)
 have:=(((((t1.const_mul (12*a^8*(a^2+k^2))).add (t3.const_mul
  (a^2*(14*a^6+73*a^4*k^2 - 20*a^2*k^4+5*k^6)))).add
  (t5.const_mul (11*a^6+61*a^4*k^2+a^2*k^4 - k^6))).add
  (t7.const_mul (3*(a^4+6*a^2*k^2+k^4)))).div_const
  (3*(a^2 - k^2)^4) |>.add ((tendsto_arctan_div a ha).const_mul
   (a*(a^4+10*a^2*k^2+5*k^4)/(a^2 - k^2)^5))).sub
  ((tendsto_arctan_div k hk).const_mul
   (k*(5*a^4+10*a^2*k^2+k^4)/(a^2 - k^2)^5))
 simp only [mul_zero,add_zero,zero_div,zero_add] at this
 convert this using 2 with y
 ·simp only [FK,NK]
  have:y^2+a^2≠0:=by positivity
  field_simp
 ·have hak':a+k≠0:=by positivity
  have hamk:a - k≠0:=fun h => hak (by
   have:a=k:=by linarith
   rw [this]; ring)
  rw [show a^2 - k^2=(a - k)*(a+k) by ring]
  field_simp
  ring
theorem abs_yk5_le {a k y:ℝ} (ha:0 < a) (hy:0 ≤ y) :
  |yk5 a k y| ≤ 5/a^4/(y^2+a^2):=by
 have hd:0 < y^2+a^2:=by positivity
 have hdk:0 ≤ y^2+k^2:=by positivity
 have ha2:a^2 ≤ y^2+a^2:=by nlinarith [sq_nonneg y]
 rw [yk5,abs_mul,abs_div,abs_of_nonneg hy,abs_of_nonneg hdk]
 rcases eq_or_lt_of_le hdk with h0 | hpos
 ·rw [← h0,div_zero,zero_mul]; positivity
 calc
  y/(y^2+k^2) * |r5 a y| ≤ y/(y^2+k^2)*(5*y/(y^2+a^2)^3):=by
    gcongr; exact abs_r5_le hy
  _=5*(y^2/(y^2+k^2))/(y^2+a^2)^3:=by ring
  _≤5*1/(y^2+a^2)^3:=by
    gcongr
    rw [div_le_one hpos]
    nlinarith [sq_nonneg k]
  _≤5/a^4/(y^2+a^2):=by
    rw [div_div,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    have:(a^2)^2≤(y^2+a^2)^2:=by gcongr
    nlinarith
theorem integrableOn_yk5 {a k:ℝ} (ha:0 < a):IntegrableOn (yk5 a k) (Ioi 0):=by
 have hcont:ContinuousOn (yk5 a k) (Ioi 0):=by
  intro y hy
  have hy:0 < y:=hy
  unfold yk5
  exact ((continuousAt_id.div (by fun_prop) (by positivity)).mul
   ((continuousOn_r5 ha.ne').continuousAt)).continuousWithinAt
 exact integrableOn_of_le_inv_sq_add_sq (C:=5/a^4) ha.ne' hcont fun y hy =>
  (abs_yk5_le ha (le_of_lt hy)).trans_eq (by ring)
noncomputable def FA (a y:ℝ):ℝ :=
 y*(-15*a^8+730*a^6*y^2+32*a^4*y^4+70*a^2*y^6+15*y^8) /
  (480*a^4*(y^2+a^2)^5)+arctan (y/a)/(32*a^5)
theorem hasDerivAt_FA {a:ℝ} (ha:a≠0) (y:ℝ):HasDerivAt (FA a) (yk5 a a y) y:=by
 have hd:y^2+a^2≠0:=by positivity
 have h1:=(hasDerivAt_id y).mul (((((((hasDerivAt_pow 2 y).const_mul (730*a^6)).const_add
  (-15*a^8)).add ((hasDerivAt_pow 4 y).const_mul (32*a^4))).add
  ((hasDerivAt_pow 6 y).const_mul (70*a^2))).add ((hasDerivAt_pow 8 y).const_mul 15)))
 have h2:=(((hasDerivAt_pow 2 y).add_const (a^2)).pow 5).const_mul (480*a^4)
 have h3:=(hasDerivAt_arctan_div ha y).div_const (32*a^5)
 convert (h1.div h2 (mul_ne_zero (by positivity) (pow_ne_zero _ hd))).add h3 using 1
 ·rfl
 ·rfl
 ·ext x
  simp [FA]
 ·simp only [yk5,r5,Pi.add_apply,Pi.pow_apply,id]
  norm_num
  field_simp
  ring
theorem tendsto_FA {a:ℝ} (ha:0 < a) :
  Tendsto (FA a) atTop (𝓝 (π/(2*(a+a)^5))):=by
 have t1:=tendsto_pow_div_sq_add_sq_pow a (m:=1) (p:=5) (by norm_num)
 have t3:=tendsto_pow_div_sq_add_sq_pow a (m:=3) (p:=5) (by norm_num)
 have t5:=tendsto_pow_div_sq_add_sq_pow a (m:=5) (p:=5) (by norm_num)
 have t7:=tendsto_pow_div_sq_add_sq_pow a (m:=7) (p:=5) (by norm_num)
 have t9:=tendsto_pow_div_sq_add_sq_pow a (m:=9) (p:=5) (by norm_num)
 have:=(((((t1.const_mul (-15*a^8)).add (t3.const_mul (730*a^6))).add
  (t5.const_mul (32*a^4))).add (t7.const_mul (70*a^2))).add
  (t9.const_mul 15)).div_const (480*a^4) |>.add
  ((tendsto_arctan_div a ha).div_const (32*a^5))
 simp only [mul_zero,add_zero,zero_div,zero_add] at this
 convert this using 2 with y
 ·simp only [FA]
  have:y^2+a^2≠0:=by positivity
  field_simp
 ·field_simp
  ring
theorem integral_yk5 {a k:ℝ} (ha:0 < a) (hk:0 < k) :
  ∫ y in Ioi 0,yk5 a k y=π/(2*(a+k)^5):=by
 by_cases hak:a^2 - k^2=0
 ·have:k=a:=by nlinarith
  subst this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (f:=FA k)
   (hasDerivAt_FA hk.ne' 0).continuousAt.continuousWithinAt
   (fun y _ => hasDerivAt_FA hk.ne' y) (integrableOn_yk5 hk) (tendsto_FA hk)]
  simp [FA]
 ·rw [integral_Ioi_of_hasDerivAt_of_tendsto (f:=FK a k)
   (hasDerivAt_FK ha.ne' hk.ne' hak 0).continuousAt.continuousWithinAt
   (fun y _ => hasDerivAt_FK ha.ne' hk.ne' hak y) (integrableOn_yk5 ha)
   (tendsto_FK ha hk hak)]
  simp [FK]
end Zeta5
end

-- Weight
section
open Real MeasureTheory Set
namespace Zeta5
noncomputable def wTerm (ℓ:ℕ) (y:ℝ):ℝ :=
 (2*π*(ℓ+1))^4/12*(y^5*exp (-((2*π*(ℓ+1))*y)))
noncomputable def wt (y:ℝ):ℝ := ∑' ℓ:ℕ,wTerm ℓ y
theorem integrableOn_pow_mul_exp (m:ℕ) {c:ℝ} (hc:0 < c) :
  IntegrableOn (fun y:ℝ => y^m*exp (-(c*y))) (Ioi 0):=by
 have:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=m) (p:=1) (b:=c)
  (by linarith [(m.cast_nonneg:(0:ℝ) ≤ m)]) one_pos hc
 refine this.congr_fun (fun y hy => ?_) measurableSet_Ioi
 simp [rpow_natCast]
theorem integral_pow_mul_exp (m:ℕ) {c:ℝ} (hc:0 < c) :
  ∫ y in Ioi 0,y^m*exp (-(c*y))=m.factorial/c^(m+1):=by
 have:=integral_rpow_mul_exp_neg_mul_Ioi (a:=(m:ℝ)+1) (r:=c) (by positivity) hc
 rw [Gamma_nat_eq_factorial,show ((m:ℝ)+1)=((m+1:ℕ):ℝ) by push_cast; ring,
  rpow_natCast,one_div_pow] at this
 rw [div_eq_mul_one_div,mul_comm,← this]
 refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
 rw [show ((m+1:ℕ):ℝ) - 1=(m:ℝ) by push_cast; ring,rpow_natCast]
theorem integral_pow_mul_wTerm (e ℓ:ℕ) :
  ∫ y in Ioi 0,y^(2*e)*wTerm ℓ y =
   (2*e+5).factorial/(12*(2*π)^(2*e+2))*(1/((ℓ:ℝ)+1)^(2*e+2)):=by
 have hc:0<2*π*((ℓ:ℝ)+1):=by positivity
 have h:=integral_pow_mul_exp (2*e+5) hc
 simp only [wTerm]
 have:(fun y:ℝ => y^(2*e)*((2*π*(ℓ+1))^4/12 *
   (y^5*exp (-((2*π*(ℓ+1))*y))))) =
   fun y => (2*π*(ℓ+1))^4/12*(y^(2*e+5)*exp (-((2*π*(ℓ+1))*y))):=by
  ext y; ring
 rw [this,integral_const_mul,h,show 2*e+5+1=4+(2*e+2) by ring,pow_add,
  mul_pow (2*π),mul_pow 2 π]
 field_simp
 rw [← mul_pow]
theorem integrableOn_pow_mul_wTerm (e ℓ:ℕ) :
  IntegrableOn (fun y => y^(2*e)*wTerm ℓ y) (Ioi 0):=by
 have hc:0<2*π*((ℓ:ℝ)+1):=by positivity
 refine IntegrableOn.congr_fun ((integrableOn_pow_mul_exp (2*e+5) hc).const_mul
  ((2*π*(ℓ+1))^4/12)) (fun y _ => ?_) measurableSet_Ioi
 simp only [wTerm]
 ring
theorem wTerm_nonneg (ℓ:ℕ) {y:ℝ} (hy:0 ≤ y):0 ≤ wTerm ℓ y:=by
 unfold wTerm
 positivity
theorem hasSum_zeta_even (e:ℕ) :
  HasSum (fun ℓ:ℕ => 1/((ℓ:ℝ)+1)^(2*e+2))
   ((-1:ℝ)^e*2^(2*e+1)*π^(2*e+2)*_root_.bernoulli (2*e+2) /
    (2*e+2).factorial):=by
 have h:=hasSum_zeta_nat (k:=e+1) (by omega)
 rw [show 2*(e+1)=2*e+2 by ring,show 2*e+2 - 1=2*e+1 by omega,
  ← hasSum_nat_add_iff' 1] at h
 simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,Nat.cast_add,Nat.cast_one,
  zero_pow (by omega:2*e+2≠0),div_zero,sub_zero] at h
 convert h using 3
 ·rfl
 ·ring
noncomputable def momentValue (e:ℕ):ℝ :=
 (2*e+5).factorial/(12*(2*π)^(2*e+2)) *
  ((-1:ℝ)^e*2^(2*e+1)*π^(2*e+2)*_root_.bernoulli (2*e+2) /
   (2*e+2).factorial)
theorem hasSum_integral_pow_mul_wTerm (e:ℕ) :
  HasSum (fun ℓ:ℕ => ∫ y in Ioi 0,y^(2*e)*wTerm ℓ y) (momentValue e):=by
 simp only [integral_pow_mul_wTerm,momentValue]
 exact (hasSum_zeta_even e).mul_left _
theorem momentValue_pos (e:ℕ):0 < momentValue e:=by
 have h:=hasSum_zeta_even e
 have hv:0<(-1:ℝ)^e*2^(2*e+1)*π^(2*e+2)*_root_.bernoulli (2*e+2) /
   (2*e+2).factorial:=by
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos (fun ℓ => by positivity) 0 (by positivity)
 exact mul_pos (by positivity) hv
theorem integral_pow_mul_wt_eq_momentValue (e:ℕ) :
  ∫ y in Ioi 0,y^(2*e)*wt y=momentValue e:=by
 have hint:=hasSum_integral_of_summable_integral_norm
  (F:=fun ℓ y => y^(2*e)*wTerm ℓ y) (μ:=volume.restrict (Ioi 0))
  (fun ℓ => integrableOn_pow_mul_wTerm e ℓ) ?_
 ·simp only [wt,← tsum_mul_left]
  exact hint.unique (hasSum_integral_pow_mul_wTerm e)
 ·refine (hasSum_integral_pow_mul_wTerm e).summable.congr fun ℓ => ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  simp only [Real.norm_eq_abs]
  exact (abs_of_nonneg (mul_nonneg (pow_nonneg (le_of_lt hy) _)
   (wTerm_nonneg ℓ (le_of_lt hy)))).symm
theorem integrableOn_pow_mul_wt (e:ℕ):IntegrableOn (fun y => y^(2*e)*wt y) (Ioi 0) :=
 Integrable.of_integral_ne_zero (by
  rw [integral_pow_mul_wt_eq_momentValue]; exact (momentValue_pos e).ne')
theorem integral_pow_mul_wt (e:ℕ) : ∫ y in Ioi 0,y^(2*e)*wt y=muMon e:=by
 rw [integral_pow_mul_wt_eq_momentValue,momentValue,muMon]
 have hf:((2*e+5).factorial:ℝ) =
   (2*e+2).factorial*((2*e+3)*(2*e+4)*(2*e+5)):=by
  rw [show 2*e+5=(2*e+2)+1+1+1 by ring,Nat.factorial_succ,Nat.factorial_succ,
   Nat.factorial_succ]
  push_cast
  ring
 rw [hf,mul_pow,pow_succ 2 (2*e+1)]
 push_cast
 field_simp
 ring
theorem integrableOn_wt:IntegrableOn wt (Ioi 0):=by
 simpa using integrableOn_pow_mul_wt 0
theorem summable_wTerm {y:ℝ} (hy:0 < y):Summable fun ℓ => wTerm ℓ y:=by
 have hq1 : ‖exp (-(2*π*y))‖ < 1:=by
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]
  have:=pi_pos
  nlinarith
 have hs:Summable fun n:ℕ => ((n+1:ℕ):ℝ)^4*exp (-(2*π*y))^(n+1) :=
  (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 4 hq1)
 refine (hs.mul_left ((2*π)^4/12*y^5)).congr fun ℓ => ?_
 have he:exp (-((2*π*((ℓ:ℝ)+1))*y))=exp (-(2*π*y))^(ℓ+1):=by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring
 rw [wTerm,he]
 push_cast
 ring
theorem wt_pos {y:ℝ} (hy:0 < y):0 < wt y :=
 (summable_wTerm hy).tsum_pos (fun ℓ => wTerm_nonneg ℓ hy.le) 0 (by unfold wTerm; positivity)
end Zeta5
end

-- Hermite
section
open Real MeasureTheory Set Filter Topology Polynomial
namespace Zeta5
theorem aeval_muPole (x:ℝ) (j:ℕ) :
  aeval x (muPole j)=(j:ℝ)^4*(x - H5 j) - 1/4+1/(2*j):=by
 simp [muPole]
noncomputable def gD (a:ℝ):ℕ → ℝ → ℝ
 | 0,y => y^5/(y^2+a^2)
 | 1,y => y^4*(5*a^2+3*y^2)/(y^2+a^2)^2
 | 2,y => 2*y^3*(10*a^4+9*a^2*y^2+3*y^4)/(y^2+a^2)^3
 | 3,y => 6*y^2*(10*a^6+5*a^4*y^2+4*a^2*y^4+y^6) /
   (y^2+a^2)^4
 | _,y => 24*a^4*r5 a y
theorem hasDerivAt_gD {a:ℝ} (ha:a≠0) {m:ℕ} (hm:m<4) (y:ℝ) :
  HasDerivAt (gD a m) (gD a (m+1) y) y:=by
 have hd:y^2+a^2≠0:=by positivity
 have hq:=(hasDerivAt_pow 2 y).add_const (a^2)
 interval_cases m
 ·convert (hasDerivAt_pow 5 y).div hq hd using 1
  all_goals try with_reducible_and_instances rfl
  ·ext x; simp [gD]
  ·simp only [gD]; norm_num; field_simp; ring
 ·convert ((hasDerivAt_pow 4 y).mul (((hasDerivAt_pow 2 y).const_mul 3).const_add
   (5*a^2))).div (hq.pow 2) (pow_ne_zero _ hd) using 1
  all_goals try with_reducible_and_instances rfl
  ·ext x; simp [gD]
  ·simp only [gD]; norm_num; field_simp; ring
 ·convert (((hasDerivAt_pow 3 y).const_mul 2).mul (((((hasDerivAt_pow 2 y).const_mul
   (9*a^2)).const_add (10*a^4)).add ((hasDerivAt_pow 4 y).const_mul 3)))).div
   (hq.pow 3) (pow_ne_zero _ hd) using 1
  all_goals try with_reducible_and_instances rfl
  ·ext x; simp [gD]
  ·simp only [gD]; norm_num; field_simp; ring
 ·convert (((hasDerivAt_pow 2 y).const_mul 6).mul (((((hasDerivAt_pow 2 y).const_mul
   (5*a^4)).const_add (10*a^6)).add ((hasDerivAt_pow 4 y).const_mul (4*a^2))).add
   (hasDerivAt_pow 6 y))).div (hq.pow 4) (pow_ne_zero _ hd) using 1
  all_goals try with_reducible_and_instances rfl
  ·ext x; simp [gD]
  ·simp only [gD,r5]; norm_num; field_simp; ring
theorem gD_zero {a:ℝ} {m:ℕ} (hm:m<4):gD a m 0=0:=by
 interval_cases m <;> simp [gD]
theorem continuous_gD {a:ℝ} (ha:a≠0) (m:ℕ):Continuous (gD a m):=by
 have hd : ∀ y:ℝ,y^2+a^2≠0:=fun y => by positivity
 match m with
 | 0 => exact Continuous.div (by fun_prop) (by fun_prop) hd
 | 1 => exact Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hd y)
 | 2 => exact Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hd y)
 | 3 => exact Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero _ (hd y)
 | _+4 => exact (continuousOn_r5 ha).const_mul _
theorem abs_gD_le {a:ℝ} (ha:0 < a) {m:ℕ} (hm:m≤4) {y:ℝ} (hy:0 ≤ y) :
  |gD a m y| ≤ (60+120/a^2)*(1+y)^3:=by
 have hd:0 < y^2+a^2:=by positivity
 have hB:(60:ℝ)≤60+120/a^2:=le_add_of_nonneg_right (by positivity)
 have h1:(1:ℝ)≤(1+y)^3:=one_le_pow₀ (by linarith)
 have hy3:y^3≤(1+y)^3:=pow_le_pow_left₀ hy (by linarith) 3
 have hy2:y^2≤(1+y)^3:=by nlinarith [sq_nonneg y]
 have hy1:y≤(1+y)^3:=by nlinarith [sq_nonneg y]
 interval_cases m
 ·rw [gD,abs_of_nonneg (by positivity),div_le_iff₀ hd]
  have:y^5 ≤ y^3*(y^2+a^2):=by nlinarith [pow_nonneg hy 3,sq_nonneg a]
  nlinarith [pow_nonneg hy 3,
   mul_le_mul_of_nonneg_right hB (by positivity:(0:ℝ)≤(1+y)^3)]
 ·rw [gD,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have:y^4*(5*a^2+3*y^2)≤5*y^2*(y^2+a^2)^2:=by
   nlinarith [pow_nonneg hy 2,sq_nonneg a,sq_nonneg (y*a),pow_nonneg hy 4]
  calc
   y^4*(5*a^2+3*y^2)≤5*y^2*(y^2+a^2)^2:=this
   _≤(60+120/a^2)*(1+y)^3*(y^2+a^2)^2:=by gcongr; nlinarith
 ·rw [gD,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have:2*y^3*(10*a^4+9*a^2*y^2+3*y^4) ≤
    20*y*(y^2+a^2)^3:=by
   have e:20*y*(y^2+a^2)^3 - 2*y^3*(10*a^4+9*a^2*y^2 +
     3*y^4) =
     2*y*(7*y^6+21*a^2*y^4+20*a^4*y^2+10*a^6):=by
    ring
   have:0≤2*y*(7*y^6+21*a^2*y^4+20*a^4*y^2+10*a^6):=by
    positivity
   linarith
  calc
   2*y^3*(10*a^4+9*a^2*y^2+3*y^4)≤20*y*(y^2+a^2)^3 :=
     this
   _≤(60+120/a^2)*(1+y)^3*(y^2+a^2)^3:=by gcongr; nlinarith
 ·rw [gD,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  have:6*y^2*(10*a^6+5*a^4*y^2+4*a^2*y^4+y^6) ≤
    60*(y^2+a^2)^4:=by
   nlinarith [pow_nonneg hy 2,sq_nonneg a,pow_nonneg (sq_nonneg a) 2,
    pow_nonneg (sq_nonneg a) 3,pow_nonneg (sq_nonneg a) 4,pow_nonneg hy 4,pow_nonneg hy 6,
    pow_nonneg hy 8,mul_nonneg (pow_nonneg hy 2) (pow_nonneg (sq_nonneg a) 3),
    mul_nonneg (pow_nonneg hy 4) (pow_nonneg (sq_nonneg a) 2),
    mul_nonneg (pow_nonneg hy 6) (sq_nonneg a)]
  calc
   6*y^2*(10*a^6+5*a^4*y^2+4*a^2*y^4+y^6) ≤
    60*(y^2+a^2)^4:=this
   _≤(60+120/a^2)*(1+y)^3*(y^2+a^2)^4:=by gcongr; nlinarith
 ·simp only [gD]
  rw [abs_mul,abs_of_pos (by positivity)]
  have hr:=abs_r5_le (a:=a) hy
  have ha6:(a^2)^3≤(y^2+a^2)^3:=by gcongr; nlinarith [sq_nonneg y]
  calc
   24*a^4 * |r5 a y| ≤ 24*a^4*(5*y/(y^2+a^2)^3):=by gcongr
   _≤24*a^4*(5*y/(a^2)^3):=by gcongr
   _=120/a^2*y:=by field_simp; ring
   _≤(60+120/a^2)*(1+y)^3:=by
     have:120/a^2≤60+120/a^2:=le_add_of_nonneg_left (by norm_num)
     calc
      120/a^2*y≤(60+120/a^2)*y:=by gcongr
      _≤(60+120/a^2)*(1+y)^3:=by gcongr
theorem tendsto_pow_mul_exp_neg_mul (n:ℕ) {c:ℝ} (hc:0 < c) :
  Tendsto (fun y:ℝ => y^n*exp (-(c*y))) atTop (𝓝 0):=by
 have:=((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
  (tendsto_id.const_mul_atTop hc)).const_mul (c^n)⁻¹
 simp only [mul_zero] at this
 refine this.congr fun y => ?_
 simp only [Function.comp_apply,id]
 field_simp
 ring
theorem integrableOn_one_add_pow_mul_exp {c:ℝ} (hc:0 < c) :
  IntegrableOn (fun y:ℝ => (1+y)^3*exp (-(c*y))) (Ioi 0):=by
 have h:=(((integrableOn_pow_mul_exp 0 hc).add ((integrableOn_pow_mul_exp 1 hc).const_mul 3)).add
  ((integrableOn_pow_mul_exp 2 hc).const_mul 3)).add (integrableOn_pow_mul_exp 3 hc)
 refine h.congr_fun (fun y _ => ?_) measurableSet_Ioi
 simp only [Pi.add_apply]
 ring
theorem tendsto_one_add_pow_mul_exp {c:ℝ} (hc:0 < c) :
  Tendsto (fun y:ℝ => (1+y)^3*exp (-(c*y))) atTop (𝓝 0):=by
 have:=(((tendsto_pow_mul_exp_neg_mul 0 hc).add ((tendsto_pow_mul_exp_neg_mul 1 hc).const_mul
  3)).add ((tendsto_pow_mul_exp_neg_mul 2 hc).const_mul 3)).add (tendsto_pow_mul_exp_neg_mul 3 hc)
 simp only [mul_zero,add_zero] at this
 exact this.congr fun y => by ring
theorem integrableOn_exp_mul_gD {a c:ℝ} (ha:0 < a) (hc:0 < c) {m:ℕ} (hm:m≤4) :
  IntegrableOn (fun y => exp (-(c*y))*gD a m y) (Ioi 0):=by
 refine Integrable.mono' ((integrableOn_one_add_pow_mul_exp hc).const_mul (60+120/a^2))
  ((Continuous.continuousOn (by have:=continuous_gD ha.ne' m; fun_prop)).aestronglyMeasurable
   measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall
   fun y hy => ?_))
 rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
 calc
  exp (-(c*y)) * |gD a m y| ≤ exp (-(c*y))*((60+120/a^2)*(1+y)^3):=by
    gcongr; exact abs_gD_le ha hm (le_of_lt hy)
  _=(60+120/a^2)*((1+y)^3*exp (-(c*y))):=by ring
theorem tendsto_exp_mul_gD {a c:ℝ} (ha:0 < a) (hc:0 < c) {m:ℕ} (hm:m≤4) :
  Tendsto (fun y => exp (-(c*y))*gD a m y) atTop (𝓝 0):=by
 have hlim:=(tendsto_one_add_pow_mul_exp hc).const_mul (60+120/a^2)
 rw [mul_zero] at hlim
 refine squeeze_zero_norm' ?_ hlim
 filter_upwards [eventually_ge_atTop 0] with y hy
 rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
 calc
  exp (-(c*y)) * |gD a m y| ≤ exp (-(c*y))*((60+120/a^2)*(1+y)^3):=by
    gcongr; exact abs_gD_le ha hm hy
  _=(60+120/a^2)*((1+y)^3*exp (-(c*y))):=by ring
theorem integral_exp_mul_eq {c:ℝ} {h h':ℝ → ℝ} (hd : ∀ y,HasDerivAt h (h' y) y) (h0:h 0=0)
  (hi:IntegrableOn (fun y => exp (-(c*y))*h y) (Ioi 0))
  (hi':IntegrableOn (fun y => exp (-(c*y))*h' y) (Ioi 0))
  (hlim:Tendsto (fun y => exp (-(c*y))*h y) atTop (𝓝 0)) :
  c * ∫ y in Ioi 0,exp (-(c*y))*h y = ∫ y in Ioi 0,exp (-(c*y))*h' y:=by
 have hΦ : ∀ y,HasDerivAt (fun y => -(exp (-(c*y))*h y))
   (c*(exp (-(c*y))*h y) - exp (-(c*y))*h' y) y:=by
  intro y
  have he:HasDerivAt (fun y => exp (-(c*y))) (exp (-(c*y))*(-(c*1))) y :=
   ((hasDerivAt_id y).const_mul c).neg.exp
  convert (he.mul (hd y)).neg using 1
  all_goals try with_reducible_and_instances rfl
  ring
 have:=integral_Ioi_of_hasDerivAt_of_tendsto (hΦ 0).continuousAt.continuousWithinAt
  (fun y _ => hΦ y) ((hi.const_mul c).sub hi') (by simpa using hlim.neg)
 rw [integral_sub (hi.const_mul c) hi',integral_const_mul] at this
 simp only [mul_zero,neg_zero,exp_zero,h0,mul_zero,neg_zero,sub_zero] at this
 linarith
theorem integral_exp_mul_gD_zero {a c:ℝ} (ha:0 < a) (hc:0 < c) :
  c^4 * ∫ y in Ioi 0,exp (-(c*y))*gD a 0 y =
   24*a^4 * ∫ y in Ioi 0,exp (-(c*y))*r5 a y:=by
 have step : ∀ m<4,c * ∫ y in Ioi 0,exp (-(c*y))*gD a m y =
   ∫ y in Ioi 0,exp (-(c*y))*gD a (m+1) y:=fun m hm =>
  integral_exp_mul_eq (hasDerivAt_gD ha.ne' hm) (gD_zero hm)
   (integrableOn_exp_mul_gD ha hc (by omega)) (integrableOn_exp_mul_gD ha hc (by omega))
   (tendsto_exp_mul_gD ha hc (by omega))
 have h4 : ∫ y in Ioi 0,exp (-(c*y))*gD a 4 y =
   24*a^4 * ∫ y in Ioi 0,exp (-(c*y))*r5 a y:=by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [gD]
  ring
 rw [← h4,← step 3 (by norm_num),← step 2 (by norm_num),← step 1 (by norm_num),
  ← step 0 (by norm_num)]
 ring
noncomputable def fq (y:ℝ):ℝ := ∑' ℓ:ℕ,exp (-((2*π*(ℓ+1))*y))
theorem cL_pos (ℓ:ℕ):0<2*π*((ℓ:ℝ)+1):=by positivity
theorem wTerm_div_eq (a:ℝ) (ℓ:ℕ) (y:ℝ) :
  wTerm ℓ y/(y^2+a^2) =
   (2*π*(ℓ+1))^4/12*(exp (-((2*π*(ℓ+1))*y))*gD a 0 y):=by
 simp only [wTerm,gD]
 ring
theorem integral_wTerm_div {a:ℝ} (ha:0 < a) (ℓ:ℕ) :
  ∫ y in Ioi 0,wTerm ℓ y/(y^2+a^2) =
   2*a^4 * ∫ y in Ioi 0,exp (-((2*π*(ℓ+1))*y))*r5 a y:=by
 simp only [wTerm_div_eq]
 rw [integral_const_mul,div_mul_eq_mul_div,integral_exp_mul_gD_zero ha (cL_pos ℓ)]
 ring
theorem integrableOn_wTerm_div {a:ℝ} (ha:0 < a) (ℓ:ℕ) :
  IntegrableOn (fun y => wTerm ℓ y/(y^2+a^2)) (Ioi 0):=by
 simp only [wTerm_div_eq]
 exact (integrableOn_exp_mul_gD ha (cL_pos ℓ) (by norm_num)).const_mul _
theorem integrableOn_exp_mul_r5 {a c:ℝ} (ha:0 < a) (hc:0 < c) :
  IntegrableOn (fun y => exp (-(c*y))*r5 a y) (Ioi 0):=by
 refine IntegrableOn.congr_fun ((integrableOn_exp_mul_gD ha hc (m:=4) le_rfl).const_mul
  (24*a^4)⁻¹) (fun y _ => ?_) measurableSet_Ioi
 simp only [gD]
 field_simp
theorem integral_abs_exp_mul_r5_le {a c:ℝ} (ha:0 < a) (hc:0 < c) :
  ∫ y in Ioi 0, ‖exp (-(c*y))*r5 a y‖ ≤ 5/a^6*(1/c^2):=by
 have hi:IntegrableOn (fun y:ℝ => 5/a^6*(y^1*exp (-(c*y)))) (Ioi 0) :=
  (integrableOn_pow_mul_exp 1 hc).const_mul _
 calc
  ∫ y in Ioi 0, ‖exp (-(c*y))*r5 a y‖
   ≤ ∫ y in Ioi 0,5/a^6*(y^1*exp (-(c*y))):=by
    refine setIntegral_mono_on (integrableOn_exp_mul_r5 ha hc).norm hi measurableSet_Ioi
     fun y hy => ?_
    have hy:0 < y:=hy
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
    have ha6:(a^2)^3≤(y^2+a^2)^3:=by gcongr; nlinarith [sq_nonneg y]
    calc
     exp (-(c*y)) * |r5 a y| ≤ exp (-(c*y))*(5*y/(y^2+a^2)^3):=by
       gcongr; exact abs_r5_le hy.le
     _ ≤ exp (-(c*y))*(5*y/(a^2)^3):=by gcongr
     _=5/a^6*(y^1*exp (-(c*y))):=by ring
  _=5/a^6*(1/c^2):=by
    rw [integral_const_mul,integral_pow_mul_exp 1 hc]
    norm_num
theorem hasSum_integral_exp_mul_r5 {a:ℝ} (ha:0 < a) :
  HasSum (fun ℓ:ℕ => ∫ y in Ioi 0,exp (-((2*π*(ℓ+1))*y))*r5 a y)
   (∫ y in Ioi 0,fq y*r5 a y):=by
 have h:=hasSum_integral_of_summable_integral_norm
  (F:=fun (ℓ:ℕ) y => exp (-((2*π*((ℓ:ℝ)+1))*y))*r5 a y)
  (μ:=volume.restrict (Ioi 0))
  (fun ℓ => integrableOn_exp_mul_r5 ha (cL_pos ℓ)) ?_
 ·simpa only [fq,tsum_mul_right] using h
 ·have hs:Summable fun ℓ:ℕ => 5/a^6*(1/(2*π*((ℓ:ℝ)+1))^2):=by
   refine Summable.mul_left _ ?_
   have:=(summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num:1<2))
   refine (this.mul_left (1/(2*π)^2)).congr fun ℓ => ?_
   push_cast
   field_simp
  refine Summable.of_nonneg_of_le (fun ℓ => integral_nonneg fun y => norm_nonneg _)
   (fun ℓ => ?_) hs
  simpa only [one_div] using integral_abs_exp_mul_r5_le ha (cL_pos ℓ)
theorem integral_wt_div_eq {a:ℝ} (ha:0 < a) :
  ∫ y in Ioi 0,wt y/(y^2+a^2)=2*a^4 * ∫ y in Ioi 0,fq y*r5 a y:=by
 have hS:Summable fun ℓ:ℕ => ∫ y in Ioi 0, ‖wTerm ℓ y/(y^2+a^2)‖ := by
  refine Summable.of_nonneg_of_le (fun ℓ => integral_nonneg fun y => norm_nonneg _)
   (fun ℓ => ?_) ((hasSum_integral_pow_mul_wTerm 0).summable.mul_left (1/a^2))
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_wTerm_div ha ℓ).norm
   ((integrableOn_pow_mul_wTerm 0 ℓ).const_mul _) measurableSet_Ioi fun y hy => ?_
  have hy:0 < y:=hy
  have hw:=wTerm_nonneg ℓ hy.le
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_zero,one_mul,
   div_le_iff₀ (by positivity)]
  calc
   wTerm ℓ y=1/a^2*wTerm ℓ y*a^2:=by field_simp
   _≤1/a^2*wTerm ℓ y*(y^2+a^2):=by gcongr; nlinarith [sq_nonneg y]
 have h:=hasSum_integral_of_summable_integral_norm
  (F:=fun ℓ y => wTerm ℓ y/(y^2+a^2)) (μ:=volume.restrict (Ioi 0))
  (fun ℓ => integrableOn_wTerm_div ha ℓ) hS
 have h' : ∫ y in Ioi 0,wt y/(y^2+a^2) =
   ∑' ℓ:ℕ, ∫ y in Ioi 0,wTerm ℓ y/(y^2+a^2):=by
  rw [h.tsum_eq]
  simp only [wt,tsum_div_const]
 rw [h']
 simp only [integral_wTerm_div ha]
 rw [tsum_mul_left,(hasSum_integral_exp_mul_r5 ha).tsum_eq]
theorem exp_neg_two_pi_lt_one {y:ℝ} (hy:0 < y):exp (-(2*π*y))<1:=by
 rw [exp_lt_one_iff]
 have:=pi_pos
 nlinarith
theorem fq_eq {y:ℝ} (hy:0 < y) :
  fq y=exp (-(2*π*y))/(1 - exp (-(2*π*y))):=by
 have hq:=exp_neg_two_pi_lt_one hy
 have hg:=tsum_geometric_of_lt_one (exp_pos (-(2*π*y))).le hq
 rw [fq,div_eq_mul_inv,← hg,← tsum_mul_left]
 congr 1
 ext ℓ
 rw [← pow_succ',← Real.exp_nat_mul]
 congr 1
 push_cast
 ring
theorem mem_integerComplement_mul_I {y:ℝ} (hy:y≠0) :
  (y:ℂ)*Complex.I∈Complex.integerComplement:=by
 rintro ⟨n,hn⟩
 have:=congr_arg Complex.im hn
 simp at this
 exact hy this.symm
theorem cotTerm_mul_I {y:ℝ} (hy:0 < y) (n:ℕ) :
  cotTerm ((y:ℂ)*Complex.I) n =
   ((-(2*y/(y^2+((n:ℝ)+1)^2)):ℝ):ℂ)*Complex.I:=by
 have hm:(0:ℝ)<(n:ℝ)+1:=by positivity
 have h1:(y:ℂ)*Complex.I - ((n:ℂ)+1)≠0:=by
  intro h
  have:=congr_arg Complex.im h
  exact hy.ne' (by simpa using this)
 have h2:(y:ℂ)*Complex.I+((n:ℂ)+1)≠0:=by
  intro h
  have:=congr_arg Complex.im h
  exact hy.ne' (by simpa using this)
 have h3:((y^2+((n:ℝ)+1)^2:ℝ):ℂ)≠0:=by
  exact_mod_cast (by positivity:y^2+((n:ℝ)+1)^2≠0)
 simp only [cotTerm]
 push_cast at h3 ⊢
 field_simp
 linear_combination (2*(y:ℂ)^3*Complex.I)*Complex.I_sq
theorem cot_pi_mul_I {y:ℝ} (hy:0 < y) :
  (π:ℂ)*Complex.cot (π*((y:ℂ)*Complex.I)) - 1/((y:ℂ)*Complex.I) =
   -Complex.I*((π*(1+exp (-(2*π*y)))/(1 - exp (-(2*π*y))) - 1/y:ℝ):ℂ):=by
 have hq:=exp_neg_two_pi_lt_one hy
 have hq':(1:ℂ) - ((exp (-(2*π*y)):ℝ):ℂ)≠0:=by
  exact_mod_cast (sub_pos.2 hq).ne'
 have hexp:Complex.exp (2*π*Complex.I*((y:ℂ)*Complex.I)) =
   ((exp (-(2*π*y)):ℝ):ℂ):=by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring
 rw [Complex.cot_pi_eq_exp_ratio,hexp]
 have hy':(y:ℂ)≠0:=by exact_mod_cast hy.ne'
 push_cast
 field_simp
 ring_nf
 rw [Complex.I_sq]
 ring
theorem hasSum_div_sq_add_sq {y:ℝ} (hy:0 < y) :
  HasSum (fun n:ℕ => y/(y^2+((n:ℝ)+1)^2)) (π*fq y+π/2 - 1/(2*y)):=by
 have hx:=mem_integerComplement_mul_I hy.ne'
 have h:=(summable_cotTerm hx).hasSum
 have ht : ∑' n,cotTerm ((y:ℂ)*Complex.I) n =
   (π:ℂ)*Complex.cot (π*((y:ℂ)*Complex.I)) - 1/((y:ℂ)*Complex.I) :=
  (cot_series_rep' hx).symm
 rw [ht,cot_pi_mul_I hy] at h
 simp_rw [cotTerm_mul_I hy] at h
 have h2:=h.div_const Complex.I
 simp only [mul_div_assoc,div_self Complex.I_ne_zero,mul_one,neg_mul] at h2
 rw [neg_div,mul_div_cancel_left₀ _ Complex.I_ne_zero,← Complex.ofReal_neg,
  Complex.hasSum_ofReal] at h2
 have h3:=h2.div_const (-2)
 have hq:=exp_neg_two_pi_lt_one hy
 have hq':1 - exp (-(2*π*y))≠0:=(sub_pos.2 hq).ne'
 convert h3 using 1
 all_goals try with_reducible_and_instances rfl
 ·ext n
  field_simp
 ·rw [fq_eq hy]
  generalize exp (-(2*π*y))=q at hq' ⊢
  field_simp
  ring
theorem integrableOn_mul_abs_r5 {a:ℝ} (ha:0 < a) :
  IntegrableOn (fun y => y * |r5 a y|) (Ioi 0):=by
 refine integrableOn_of_le_inv_sq_add_sq (C:=5/a^2) ha.ne'
  (by have:=continuousOn_r5 ha.ne'; fun_prop) fun y hy => ?_
 have hy:0 < y:=hy
 have hd:0 < y^2+a^2:=by positivity
 rw [abs_of_nonneg (by positivity)]
 calc
  y * |r5 a y| ≤ y*(5*y/(y^2+a^2)^3):=by gcongr; exact abs_r5_le hy.le
  _=5*y^2/(y^2+a^2)^3:=by ring
  _≤5*(y^2+a^2)/(y^2+a^2)^3:=by gcongr; nlinarith [sq_nonneg a]
  _=5/((y^2+a^2)*(y^2+a^2)):=by field_simp
  _≤5/(a^2*(y^2+a^2)):=by gcongr; nlinarith [sq_nonneg y]
  _=5/a^2/(y^2+a^2):=by rw [div_div]
theorem hasSum_integral_yk5 {a:ℝ} (ha:0 < a) :
  HasSum (fun n:ℕ => ∫ y in Ioi 0,yk5 a ((n:ℝ)+1) y)
   (∫ y in Ioi 0, ∑' n:ℕ,yk5 a ((n:ℝ)+1) y):=by
 refine hasSum_integral_of_summable_integral_norm (fun n => integrableOn_yk5 ha) ?_
 have hs:Summable fun n:ℕ => 1/((n:ℝ)+1)^2 * ∫ y in Ioi 0,y * |r5 a y| :=
  ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num:1<2))).mul_right
   _ |>.congr fun n => by push_cast; ring
 refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _)
  (fun n => ?_) hs
 rw [← integral_const_mul]
 refine setIntegral_mono_on (integrableOn_yk5 ha).norm ((integrableOn_mul_abs_r5 ha).const_mul _)
  measurableSet_Ioi fun y hy => ?_
 have hy:0 < y:=hy
 have hk:(0:ℝ)<(n:ℝ)+1:=by positivity
 rw [Real.norm_eq_abs,yk5,abs_mul,
  abs_of_nonneg (by positivity:0 ≤ y/(y^2+((n:ℝ)+1)^2))]
 calc
  y/(y^2+((n:ℝ)+1)^2) * |r5 a y| ≤ y/((n:ℝ)+1)^2 * |r5 a y| := by
    gcongr; nlinarith [sq_nonneg y]
  _=1/((n:ℝ)+1)^2*(y * |r5 a y|):=by ring
theorem fq_mul_r5 {a y:ℝ} (hy:0 < y) :
  fq y*r5 a y=1/π * ∑' n:ℕ,yk5 a ((n:ℝ)+1) y - 1/2*r5 a y +
   1/(2*π)*q5 a y:=by
 have h:=(hasSum_div_sq_add_sq hy).tsum_eq
 have hfq:fq y=(∑' n:ℕ,y/(y^2+((n:ℝ)+1)^2) - π/2+1/(2*y))/π:=by
  rw [h]; field_simp; ring
 simp only [yk5]
 rw [tsum_mul_right,hfq,r5_eq_mul_q5]
 field_simp
theorem integral_fq_mul_r5 {a:ℝ} (ha:0 < a) :
  ∫ y in Ioi 0,fq y*r5 a y =
   -(1/(8*a^4))+1/(4*a^5)+1/2 * ∑' n:ℕ,1/(a+n+1)^5:=by
 have hvals : ∀ n:ℕ, ∫ y in Ioi 0,yk5 a ((n:ℝ)+1) y=π/2*(1/(a+n+1)^5):=by
  intro n
  rw [integral_yk5 ha (by positivity)]
  field_simp
  ring
 have hS:HasSum (fun n:ℕ => π/2*(1/(a+n+1)^5))
   (∫ y in Ioi 0, ∑' n:ℕ,yk5 a ((n:ℝ)+1) y):=by
  simpa only [hvals] using hasSum_integral_yk5 ha
 have hpos:0 < ∫ y in Ioi 0, ∑' n:ℕ,yk5 a ((n:ℝ)+1) y:=by
  rw [← hS.tsum_eq]
  exact hS.summable.tsum_pos (fun n => by positivity) 0 (by positivity)
 have hint:IntegrableOn (fun y => ∑' n:ℕ,yk5 a ((n:ℝ)+1) y) (Ioi 0) :=
  Integrable.of_integral_ne_zero hpos.ne'
 have h1:IntegrableOn (fun x => 1/π * ∑' n:ℕ,yk5 a ((n:ℝ)+1) x - 1/2*r5 a x)
   (Ioi 0):=(hint.const_mul _).sub ((integrableOn_r5 ha).const_mul _)
 have h2:IntegrableOn (fun x => 1/(2*π)*q5 a x) (Ioi 0) :=
  (integrableOn_q5 ha).const_mul _
 have h3:IntegrableOn (fun x => 1/π * ∑' n:ℕ,yk5 a ((n:ℝ)+1) x) (Ioi 0) :=
  hint.const_mul _
 have h4:IntegrableOn (fun x => 1/2*r5 a x) (Ioi 0):=(integrableOn_r5 ha).const_mul _
 rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy => fq_mul_r5 (a:=a) hy),
  integral_add h1 h2,integral_sub h3 h4,integral_const_mul,
  integral_const_mul,integral_const_mul,integral_r5 ha,integral_q5 ha,← hS.tsum_eq,
  tsum_mul_left]
 have:=pi_pos
 field_simp
 ring
theorem integral_wt_div_sq_add_sq_real {a:ℝ} (ha:0 < a) :
  ∫ y in Ioi 0,wt y/(y^2+a^2) =
   a^4 * ∑' n:ℕ,1/(a+n+1)^5 - 1/4+1/(2*a):=by
 rw [integral_wt_div_eq ha,integral_fq_mul_r5 ha]
 field_simp
 ring
theorem riemannZeta_five_re:(riemannZeta 5).re = ∑' n:ℕ,1/(n:ℝ)^5:=by
 have h:=zeta_nat_eq_tsum_of_gt_one (k:=5) (by norm_num)
 push_cast at h
 have:(∑' n:ℕ,1/(n:ℂ)^5)=((∑' n:ℕ,1/(n:ℝ)^5:ℝ):ℂ):=by
  rw [Complex.ofReal_tsum]
  push_cast
  rfl
 rw [h,this,Complex.ofReal_re]
theorem summable_one_div_pow_five:Summable fun n:ℕ => 1/(n:ℝ)^5 :=
 Real.summable_one_div_nat_pow.2 (by norm_num)
theorem tsum_shift_eq (j:ℕ) :
  ∑' n:ℕ,1/((j:ℝ)+n+1)^5=(riemannZeta 5).re - H5 j:=by
 induction j with
 | zero =>
  rw [riemannZeta_five_re,summable_one_div_pow_five.tsum_eq_zero_add]
  simp [H5]
 | succ j ih =>
  have hs:Summable fun n:ℕ => 1/((j:ℝ)+n+1)^5:=by
   refine (summable_nat_add_iff (j+1)).2 summable_one_div_pow_five |>.congr fun n => ?_
   push_cast
   ring_nf
  have e : ∑' n:ℕ,1/((j:ℝ)+1+n+1)^5 =
    ∑' n:ℕ,1/((j:ℝ)+((n:ℝ)+1)+1)^5:=by
   congr 1
   ext n
   ring_nf
  rw [H5_succ,Rat.cast_add,← sub_sub,← ih,hs.tsum_eq_zero_add]
  push_cast
  rw [e,inv_pow]
  ring
theorem integral_wt_div_sq_add_sq {j:ℕ} (hj:1 ≤ j) :
  ∫ y in Ioi 0,wt y/(y^2+(j:ℝ)^2)=aeval (riemannZeta 5).re (muPole j):=by
 rw [integral_wt_div_sq_add_sq_real (by exact_mod_cast hj:(0:ℝ) < j),tsum_shift_eq,
  aeval_muPole]
end Zeta5
end

-- PoleDen
section
open Polynomial
namespace Zeta5
theorem poleDen_eq_mul_erase {S:Finset ℕ} {j:ℕ} (hj:j∈S) :
  poleDen S=(X+C ((j:ℚ)^2))*poleDen (S.erase j):=by
 simp only [poleDen]
 exact (Finset.mul_prod_erase S (fun j:ℕ => X+C ((j:ℚ)^2)) hj).symm
theorem eval_poleDen_eq_zero {S:Finset ℕ} {j:ℕ} (hj:j∈S) :
  (poleDen S).eval (-(j:ℚ)^2)=0:=by
 rw [poleDen_eq_mul_erase hj]
 simp
theorem eval_poleDen_erase_of_ne {S:Finset ℕ} {i j:ℕ} (hj:j∈S) (hij:i≠j) :
  (poleDen (S.erase i)).eval (-(j:ℚ)^2)=0 :=
 eval_poleDen_eq_zero (Finset.mem_erase.2 ⟨hij.symm,hj⟩)
theorem sq_injective_nat:Function.Injective fun j:ℕ => -(j:ℚ)^2:=by
 intro i j h
 have:(i:ℚ)^2=(j:ℚ)^2:=neg_inj.1 h
 exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg i) (Nat.cast_nonneg j)).1 this
theorem eval_poleDen_erase_ne_zero (S:Finset ℕ) (j:ℕ) :
  (poleDen (S.erase j)).eval (-(j:ℚ)^2)≠0:=by
 rw [poleDen,eval_prod,Finset.prod_ne_zero_iff]
 intro k hk h
 simp only [eval_add,eval_X,eval_C] at h
 exact (Finset.mem_erase.1 hk).1 (sq_injective_nat (by simp only; linarith))
theorem eval_derivative_poleDen {S:Finset ℕ} {j:ℕ} (hj:j∈S) :
  (derivative (poleDen S)).eval (-(j:ℚ)^2)=(poleDen (S.erase j)).eval (-(j:ℚ)^2):=by
 rw [poleDen_eq_mul_erase hj,derivative_mul,derivative_add,derivative_X,derivative_C]
 simp
theorem modByMonic_poleDen (A:ℚ[X]) (S:Finset ℕ) :
  A %ₘ poleDen S = ∑ j∈S,C (residue A S j)*poleDen (S.erase j):=by
 have hcard:(S.image fun j:ℕ => -(j:ℚ)^2).card=S.card :=
  Finset.card_image_of_injective _ sq_injective_nat
 refine eq_of_degrees_lt_of_eval_finset_eq (s:=S.image fun j:ℕ => -(j:ℚ)^2)
  ?_ ?_ ?_
 ·rw [hcard]
  refine (degree_modByMonic_lt A (poleDen_monic S)).trans_le ?_
  rw [degree_eq_natDegree (poleDen_monic S).ne_zero,natDegree_poleDen]
 ·rw [hcard,← mem_degreeLT]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [mem_degreeLT]
  rw [← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans_lt ?_
  rw [degree_eq_natDegree (poleDen_monic _).ne_zero,natDegree_poleDen,
   Finset.card_erase_of_mem hj]
  have:=Finset.card_pos.2 ⟨j,hj⟩
  exact_mod_cast Nat.sub_lt this one_pos
 ·intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hx
  have h:=congr_arg (eval (-(j:ℚ)^2)) (modByMonic_add_div A (poleDen S))
  rw [eval_add,eval_mul,eval_poleDen_eq_zero hj,zero_mul,add_zero] at h
  rw [h,eval_finsetSum,Finset.sum_eq_single j]
  ·rw [eval_mul,eval_C,residue,eval_derivative_poleDen hj,
    div_mul_cancel₀ _ (eval_poleDen_erase_ne_zero S j)]
  ·intro i _ hij
   rw [eval_mul,eval_poleDen_erase_of_ne hj hij,mul_zero]
  ·intro h'; exact absurd hj h'
end Zeta5
end

-- Gram
section
open Real MeasureTheory Set Polynomial Matrix
namespace Zeta5
theorem aeval_poleDen_pos (S:Finset ℕ) {t:ℝ} (ht:0 < t):0 < aeval t (poleDen S):=by
 rw [poleDen,map_prod]
 exact Finset.prod_pos fun j _ => by simp only [map_add,aeval_X,aeval_C]; positivity
theorem aeval_div_poleDen (A:ℚ[X]) (S:Finset ℕ) {t:ℝ} (ht:0 < t) :
  aeval t A/aeval t (poleDen S) =
   aeval t (A /ₘ poleDen S) + ∑ j∈S,(residue A S j:ℝ)/(t+(j:ℝ)^2):=by
 have hden:=(aeval_poleDen_pos S ht).ne'
 have hA:=congr_arg (aeval t) (modByMonic_add_div A (poleDen S))
 rw [modByMonic_poleDen,map_add,map_mul,map_sum] at hA
 rw [← hA,add_div,add_comm,mul_div_cancel_left₀ _ hden,Finset.sum_div]
 congr 1
 refine Finset.sum_congr rfl fun j hj => ?_
 have hprod:aeval t (poleDen S)=(t+(j:ℝ)^2)*aeval t (poleDen (S.erase j)):=by
  rw [poleDen_eq_mul_erase hj,map_mul]
  simp
 have hne:aeval t (poleDen (S.erase j))≠0:=(aeval_poleDen_pos _ ht).ne'
 have hne':t+(j:ℝ)^2≠0:=by positivity
 rw [hprod,map_mul,aeval_C]
 field_simp
 simp
theorem integrableOn_wt_div {j:ℕ} (hj:1 ≤ j) :
  IntegrableOn (fun y => wt y/(y^2+(j:ℝ)^2)) (Ioi 0):=by
 have hj':(1:ℝ)≤(j:ℝ)^2:=by exact_mod_cast Nat.one_le_pow _ _ hj
 refine IntegrableOn.congr_fun (integrableOn_wt.bdd_mul (c:=1)
  (f:=fun y:ℝ => 1/(y^2+(j:ℝ)^2))
  (Continuous.aestronglyMeasurable (by fun_prop (disch:=intro y; positivity))) ?_)
  (fun y _ => by ring) measurableSet_Ioi
 refine Filter.Eventually.of_forall fun y => ?_
 rw [Real.norm_eq_abs,abs_of_pos (by positivity),div_le_one (by positivity)]
 nlinarith [sq_nonneg y]
theorem integrableOn_pow_mul_wt' (e:ℕ):IntegrableOn (fun y => (y^2)^e*wt y) (Ioi 0):=by
 simpa [← pow_mul] using integrableOn_pow_mul_wt e
theorem integrableOn_aeval_sq_mul_wt (q:ℚ[X]) :
  IntegrableOn (fun y => aeval (y^2) q*wt y) (Ioi 0):=by
 simp_rw [aeval_eq_sum_range,Finset.sum_mul]
 refine integrable_finsetSum _ fun e _ => ?_
 simp_rw [Algebra.smul_def,mul_assoc]
 exact (integrableOn_pow_mul_wt' e).const_mul _
theorem integral_aeval_sq_mul_wt (q:ℚ[X]) : ∫ y in Ioi 0,aeval (y^2) q*wt y=mu q:=by
 simp_rw [aeval_eq_sum_range,Finset.sum_mul]
 rw [integral_finsetSum _ fun e _ => ?_]
 ·rw [mu_apply,sum_over_range _ (fun e => by simp)]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  simp_rw [Algebra.smul_def,mul_assoc,← pow_mul]
  rw [integral_const_mul,integral_pow_mul_wt,eq_ratCast,mul_comm]
 ·simp_rw [Algebra.smul_def,mul_assoc]
  exact (integrableOn_pow_mul_wt' e).const_mul _
theorem integrableOn_aeval_div_poleDen_mul_wt (A:ℚ[X]) {S:Finset ℕ} (hS : ∀ j∈S,1 ≤ j) :
  IntegrableOn (fun y => aeval (y^2) A/aeval (y^2) (poleDen S)*wt y) (Ioi 0):=by
 have hint:IntegrableOn (fun y:ℝ => aeval (y^2) (A /ₘ poleDen S)*wt y +
   ∑ j∈S,(residue A S j:ℝ)*(wt y/(y^2+(j:ℝ)^2))) (Ioi 0) :=
  (integrableOn_aeval_sq_mul_wt _).add
   (integrable_finsetSum _ fun j hj => (integrableOn_wt_div (hS j hj)).const_mul _)
 refine hint.congr_fun (fun y hy => ?_) measurableSet_Ioi
 dsimp only
 rw [aeval_div_poleDen A S (pow_pos hy 2),add_mul,Finset.sum_mul]
 congr 1
 refine Finset.sum_congr rfl fun j _ => ?_
 ring
theorem aeval_muX_eq_integral (A:ℚ[X]) {S:Finset ℕ} (hS : ∀ j∈S,1 ≤ j) :
  aeval (riemannZeta 5).re (muX A S) =
   ∫ y in Ioi 0,aeval (y^2) A/aeval (y^2) (poleDen S)*wt y:=by
 have hcongr : ∫ y in Ioi 0,aeval (y^2) A/aeval (y^2) (poleDen S)*wt y =
   ∫ y in Ioi 0,(aeval (y^2) (A /ₘ poleDen S)*wt y +
    ∑ j∈S,(residue A S j:ℝ)*(wt y/(y^2+(j:ℝ)^2))):=by
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [aeval_div_poleDen A S (pow_pos hy 2),add_mul,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
 rw [hcongr,integral_add (integrableOn_aeval_sq_mul_wt _)
  (integrable_finsetSum _ fun j hj => (integrableOn_wt_div (hS j hj)).const_mul _),
  integral_finsetSum _ fun j hj => (integrableOn_wt_div (hS j hj)).const_mul _,
  integral_aeval_sq_mul_wt,muX,map_add,map_sum,aeval_C]
 congr 1
 refine Finset.sum_congr rfl fun j hj => ?_
 rw [integral_const_mul,integral_wt_div_sq_add_sq (hS j hj),map_mul,aeval_C,eq_ratCast]
noncomputable def gramWeight (n:ℕ) (y:ℝ):ℝ :=
 aeval (y^2) (D (N n))^6/aeval (y^2) (D (K n))*wt y
theorem gramWeight_pos (n:ℕ) {y:ℝ} (hy:0 < y):0 < gramWeight n y:=by
 have h1:=aeval_poleDen_pos (Finset.Icc 1 (N n)) (pow_pos hy 2)
 have h2:=aeval_poleDen_pos (Finset.Icc 1 (K n)) (pow_pos hy 2)
 have h3:=wt_pos hy
 simp only [gramWeight,D]
 positivity
theorem mem_Icc_one_le {m j:ℕ} (hj:j∈Finset.Icc 1 m):1 ≤ j:=(Finset.mem_Icc.1 hj).1
theorem gram_integrand_eq (n i j:ℕ) (y:ℝ) :
  aeval (y^2) (D (N n)^6*X^(i+j))/aeval (y^2) (poleDen (Finset.Icc 1 (K n))) *
   wt y=y^(2*i)*y^(2*j)*gramWeight n y:=by
 simp only [gramWeight,D,map_mul,map_pow,aeval_X]
 rw [← pow_mul,mul_add,pow_add]
 ring
theorem integrableOn_gram (n i j:ℕ) :
  IntegrableOn (fun y => y^(2*i)*y^(2*j)*gramWeight n y) (Ioi 0) :=
 (integrableOn_aeval_div_poleDen_mul_wt (D (N n)^6*X^(i+j))
  (S:=Finset.Icc 1 (K n)) fun _ => mem_Icc_one_le).congr_fun
  (fun y _ => gram_integrand_eq n i j y) measurableSet_Ioi
theorem aeval_G (n:ℕ) (i j:Fin (dim n)) :
  aeval (riemannZeta 5).re (G n i j) =
   ∫ y in Ioi 0,y^(2*(i:ℕ))*y^(2*(j:ℕ))*gramWeight n y:=by
 rw [G,of_apply,aeval_muX_eq_integral _ fun _ => mem_Icc_one_le]
 exact setIntegral_congr_fun measurableSet_Ioi fun y _ => gram_integrand_eq n i j y
theorem sum_mul_pow_ne_zero {m:ℕ} {v:Fin m → ℝ} (hv:v≠0) :
  (∑ i,C (v i)*X^(2*(i:ℕ)):ℝ[X])≠0:=by
 obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
 intro h0
 have:=congr_arg (fun p:ℝ[X] => p.coeff (2*(i:ℕ))) h0
 simp only [finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at this
 rw [Finset.sum_eq_single i (fun j _ hji => by simp [Fin.val_inj,hji.symm]) (by simp)] at this
 exact hi (by simpa using this)
theorem posDef_G (n:ℕ):((G n).map (aeval (riemannZeta 5).re)).PosDef:=by
 rw [posDef_iff_dotProduct_mulVec]
 refine ⟨?_,fun v hv => ?_⟩
 ·ext i j
  simp only [conjTranspose_apply,map_apply,star_trivial,G,of_apply,add_comm (i:ℕ)]
 set P:ℝ → ℝ:=fun y => ∑ i,v i*y^(2*(i:ℕ)) with hP
 have hint : ∀ i j:Fin (dim n),IntegrableOn
   (fun y => v i*(y^(2*(i:ℕ))*y^(2*(j:ℕ))*gramWeight n y*v j)) (Ioi 0) :=
  fun i j => ((integrableOn_gram n i j).mul_const _).const_mul _
 have hpt : ∀ y, ∑ i:Fin (dim n), ∑ j:Fin (dim n),
   v i*(y^(2*(i:ℕ))*y^(2*(j:ℕ))*gramWeight n y*v j) =
   P y^2*gramWeight n y:=by
  intro y
  rw [hP,sq,Finset.sum_mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
 have hPint:IntegrableOn (fun y => P y^2*gramWeight n y) (Ioi 0) :=
  IntegrableOn.congr_fun
   (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
    hint i j) (fun y _ => hpt y) measurableSet_Ioi
 have hform:star v ⬝ᵥ ((G n).map (aeval (riemannZeta 5).re) *ᵥ v) =
   ∫ y in Ioi 0,P y^2*gramWeight n y:=by
  calc
   star v ⬝ᵥ ((G n).map (aeval (riemannZeta 5).re) *ᵥ v)
    = ∑ i:Fin (dim n), ∑ j:Fin (dim n), ∫ y in Ioi 0,
      v i*(y^(2*(i:ℕ))*y^(2*(j:ℕ))*gramWeight n y*v j):=by
     simp only [dotProduct,mulVec,map_apply,aeval_G,Pi.star_apply,star_trivial,
      Finset.mul_sum,integral_const_mul,integral_mul_const]
   _ = ∫ y in Ioi 0, ∑ i:Fin (dim n), ∑ j:Fin (dim n),
      v i*(y^(2*(i:ℕ))*y^(2*(j:ℕ))*gramWeight n y*v j):=by
     rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
     refine Finset.sum_congr rfl fun i _ => ?_
     rw [integral_finsetSum _ fun j _ => hint i j]
   _ = ∫ y in Ioi 0,P y^2*gramWeight n y :=
     setIntegral_congr_fun measurableSet_Ioi fun y _ => hpt y
 rw [hform]
 refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hPint).2 ?_
 ·exact ae_restrict_of_forall_mem measurableSet_Ioi fun y hy =>
   mul_nonneg (sq_nonneg _) (gramWeight_pos n hy).le
 have hZ:=finite_setOf_isRoot (sum_mul_pow_ne_zero hv)
 have hsub:Ioi 0 \ {x | IsRoot (∑ i,C (v i)*X^(2*(i:ℕ)):ℝ[X]) x} ⊆
   Function.support (fun y => P y^2*gramWeight n y)∩Ioi 0:=by
  intro y ⟨hy,hroot⟩
  refine ⟨?_,hy⟩
  have hPy:P y≠0:=by
   intro h
   apply hroot
   simp only [Set.mem_setOf_eq,IsRoot,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
   exact h
  exact mul_ne_zero (pow_ne_zero _ hPy) (gramWeight_pos n hy).ne'
 refine lt_of_lt_of_le ?_ (measure_mono hsub)
 rw [measure_sdiff_null (hZ.measure_zero _),volume_Ioi]
 exact ENNReal.zero_lt_top
theorem aeval_Δ_pos (n:ℕ):0 < aeval (riemannZeta 5).re (Δ n):=by
 rw [Δ,AlgHom.map_det]
 exact (posDef_G n).det_pos
theorem aeval_Q_pos (n M:ℕ):0 < aeval (riemannZeta 5).re (Q n M):=by
 rw [Q,F,map_mul,map_mul,aeval_C,aeval_C,eq_ratCast,eq_ratCast]
 have h1:(0:ℝ) < normFactor n M:=by exact_mod_cast normFactor_pos n M
 have h2:(0:ℝ) < S n:=by exact_mod_cast S_pos n
 exact mul_pos h1 (mul_pos h2 (aeval_Δ_pos n))
end Zeta5
end

-- PBound
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
def VGe (p:ℕ) (w:ℤ) (q:ℚ):Prop:=padicNorm p q≤(p:ℚ)^(-w)
theorem one_lt_p:(1:ℚ) < p:=by exact_mod_cast hp.out.one_lt
theorem p_pos:(0:ℚ) < p:=by exact_mod_cast hp.out.pos
theorem VGe_zero (w:ℤ):VGe p w 0:=by
 simp only [VGe,padicNorm.zero]; exact (zpow_pos p_pos _).le
theorem VGe.mono {w w':ℤ} {q:ℚ} (h:VGe p w q) (hw:w' ≤ w):VGe p w' q :=
 h.trans (zpow_le_zpow_right₀ one_lt_p.le (by omega))
theorem VGe.add {w:ℤ} {a b:ℚ} (ha:VGe p w a) (hb:VGe p w b):VGe p w (a+b) :=
 padicNorm.nonarchimedean.trans (max_le ha hb)
omit hp in
theorem VGe.neg {w:ℤ} {a:ℚ} (ha:VGe p w a):VGe p w (-a):=by
 rwa [VGe,padicNorm.neg]
theorem VGe.sub {w:ℤ} {a b:ℚ} (ha:VGe p w a) (hb:VGe p w b):VGe p w (a - b):=by
 rw [sub_eq_add_neg]; exact ha.add hb.neg
theorem VGe.mul {w w':ℤ} {a b:ℚ} (ha:VGe p w a) (hb:VGe p w' b) :
  VGe p (w+w') (a*b):=by
 rw [VGe,padicNorm.mul,neg_add,zpow_add₀ p_pos.ne']
 exact mul_le_mul ha hb (padicNorm.nonneg _) (zpow_pos p_pos _).le
theorem VGe_sum {ι:Type*} (s:Finset ι) {w:ℤ} {f:ι → ℚ} (h : ∀ i∈s,VGe p w (f i)) :
  VGe p w (∑ i∈s,f i) :=
 padicNorm.sum_le' h (zpow_pos p_pos _).le
theorem VGe_prod {ι:Type*} (s:Finset ι) {w:ι → ℤ} {f:ι → ℚ}
  (h : ∀ i∈s,VGe p (w i) (f i)):VGe p (∑ i∈s,w i) (∏ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [VGe]
 | insert i s hi ih =>
  rw [sum_insert hi,prod_insert hi]
  exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
theorem VGe_intCast (z:ℤ):VGe p 0 z:=by
 rw [VGe,neg_zero,zpow_zero]; exact padicNorm.of_int z
theorem VGe_natCast (n:ℕ):VGe p 0 n:=by
 have:=VGe_intCast (p:=p) n; simpa using this
theorem VGe_one:VGe p 0 1:=by simpa using VGe_natCast (p:=p) 1
theorem VGe.pow {w:ℤ} {a:ℚ} (ha:VGe p w a) (k:ℕ):VGe p (k*w) (a^k):=by
 induction k with
 | zero => simpa using VGe_one (p:=p)
 | succ k ih => rw [pow_succ]; exact (ih.mul ha).mono (by push_cast; ring_nf; rfl)
theorem VGe_iff {w:ℤ} {q:ℚ} (hq:q≠0):VGe p w q↔w ≤ padicValRat p q:=by
 rw [VGe,padicNorm.eq_zpow_of_nonzero hq,zpow_le_zpow_iff_right₀ one_lt_p]
 omega
theorem VGe_p_pow (k:ℤ):VGe p k ((p:ℚ)^k):=by
 rw [VGe_iff (zpow_ne_zero _ p_pos.ne'),padicValRat.zpow,padicValRat.self hp.out.one_lt]
 simp
theorem VGe_of_padicValRat {w:ℤ} {q:ℚ} (h:q≠0 → w ≤ padicValRat p q):VGe p w q:=by
 by_cases hq:q=0
 ·rw [hq]; exact VGe_zero w
 ·exact (VGe_iff hq).2 (h hq)
def PolyVGe (p:ℕ) (w:ℤ) (P:ℚ[X]):Prop := ∀ i,VGe p w (P.coeff i)
theorem PolyVGe.mono {w w':ℤ} {P:ℚ[X]} (h:PolyVGe p w P) (hw:w' ≤ w) :
  PolyVGe p w' P:=fun i => (h i).mono hw
theorem PolyVGe_zero (w:ℤ):PolyVGe p w (0:ℚ[X]):=fun i => by simpa using VGe_zero w
theorem PolyVGe_C {w:ℤ} {a:ℚ} (h:VGe p w a):PolyVGe p w (C a):=by
 intro i
 rw [coeff_C]
 split_ifs
 ·exact h
 ·exact VGe_zero w
theorem PolyVGe_X:PolyVGe p 0 (X:ℚ[X]):=by
 intro i
 rw [coeff_X]
 split_ifs
 ·exact VGe_one
 ·exact VGe_zero 0
theorem PolyVGe.add {w:ℤ} {P Q:ℚ[X]} (hP:PolyVGe p w P) (hQ:PolyVGe p w Q) :
  PolyVGe p w (P+Q):=fun i => by rw [coeff_add]; exact (hP i).add (hQ i)
omit hp in
theorem PolyVGe.neg {w:ℤ} {P:ℚ[X]} (hP:PolyVGe p w P):PolyVGe p w (-P) :=
 fun i => by rw [coeff_neg]; exact (hP i).neg
theorem PolyVGe.sub {w:ℤ} {P Q:ℚ[X]} (hP:PolyVGe p w P) (hQ:PolyVGe p w Q) :
  PolyVGe p w (P - Q):=fun i => by rw [coeff_sub]; exact (hP i).sub (hQ i)
theorem PolyVGe.mul {w w':ℤ} {P Q:ℚ[X]} (hP:PolyVGe p w P) (hQ:PolyVGe p w' Q) :
  PolyVGe p (w+w') (P*Q):=fun i => by
 rw [coeff_mul]
 exact VGe_sum _ fun x _ => (hP x.1).mul (hQ x.2)
theorem PolyVGe.C_mul {w w':ℤ} {a:ℚ} {P:ℚ[X]} (ha:VGe p w a) (hP:PolyVGe p w' P) :
  PolyVGe p (w+w') (C a*P):=(PolyVGe_C ha).mul hP
theorem PolyVGe_sum {ι:Type*} (s:Finset ι) {w:ℤ} {f:ι → ℚ[X]}
  (h : ∀ i∈s,PolyVGe p w (f i)):PolyVGe p w (∑ i∈s,f i):=fun k => by
 rw [finsetSum_coeff]; exact VGe_sum s fun i hi => h i hi k
theorem PolyVGe_prod {ι:Type*} (s:Finset ι) {w:ι → ℤ} {f:ι → ℚ[X]}
  (h : ∀ i∈s,PolyVGe p (w i) (f i)):PolyVGe p (∑ i∈s,w i) (∏ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
  simp only [sum_empty,prod_empty]
  exact PolyVGe_C VGe_one
 | insert i s hi ih =>
  rw [sum_insert hi,prod_insert hi]
  exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
theorem PolyVGe_det {n:ℕ} (M:Matrix (Fin n) (Fin n) ℚ[X]) (w:Fin n → ℤ)
  (e:Fin n → Fin n → ℤ) (he : ∀ i j,w i+w j≤2*e i j)
  (hM : ∀ i j,PolyVGe p (e i j) (M i j)):PolyVGe p (∑ i,w i) M.det:=by
 rw [Matrix.det_apply]
 refine PolyVGe_sum _ fun σ _ => ?_
 have hprod:=PolyVGe_prod (p:=p) univ (w:=fun i => e (σ i) i) (f:=fun i => M (σ i) i)
  fun i _ => hM (σ i) i
 have hsum : ∑ i,w i ≤ ∑ i,e (σ i) i:=by
  have h2 : ∑ i,(w (σ i)+w i) ≤ ∑ i,2*e (σ i) i:=sum_le_sum fun i _ => he (σ i) i
  rw [sum_add_distrib,Equiv.sum_comp σ w,← mul_sum] at h2
  omega
 intro k
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
 ·rw [h,one_smul]; exact (hprod k).mono hsum
 ·rw [h,Units.neg_smul,one_smul,coeff_neg]; exact ((hprod k).mono hsum).neg
theorem den_eq_one_of_forall_prime {q:ℚ} (h : ∀ p:ℕ,p.Prime → VGe p 0 q):q.den=1:=by
 by_contra hden
 obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd hden
 have:Fact p.Prime := ⟨hp'⟩
 have hq:q≠0:=fun h0 => hden (by simp [h0])
 have h1:=(VGe_iff hq).1 (h p hp')
 have hnum : ¬(p:ℤ) ∣ q.num:=by
  intro hdvd
  have h2:p ∣ q.num.natAbs:=Int.natCast_dvd.1 hdvd
  have:=Nat.dvd_gcd h2 hpd
  rw [q.reduced] at this
  exact hp'.one_lt.ne' (Nat.dvd_one.1 this)
 have h3:padicValInt p q.num=0:=padicValInt.eq_zero_of_not_dvd hnum
 have h4:1 ≤ padicValNat p q.den:=one_le_padicValNat_of_dvd q.den_ne_zero hpd
 rw [padicValRat_def,h3] at h1
 omega
theorem exists_intPoly_of_forall_prime {P:ℚ[X]} (h : ∀ p:ℕ,p.Prime → PolyVGe p 0 P) :
  ∃ q:ℤ[X],q.map (Int.castRingHom ℚ)=P:=by
 refine ⟨∑ i∈P.support,monomial i (P.coeff i).num, ?_⟩
 have hden : ∀ i,(P.coeff i).den=1:=fun i => den_eq_one_of_forall_prime fun p hp' => by
  have:Fact p.Prime := ⟨hp'⟩
  exact h p hp' i
 ext i
 simp only [Polynomial.map_sum,map_monomial,eq_intCast,finsetSum_coeff,coeff_monomial]
 by_cases hi:i∈P.support
 ·rw [sum_eq_single i (fun j _ hji => by simp [hji]) (fun h' => absurd hi h')]
  simp only [ite_true]
  exact_mod_cast Rat.coe_int_num_of_den_eq_one (hden i)
 ·rw [sum_eq_zero fun j hj => by
   have:j≠i:=fun e => hi (e ▸ hj)
   simp [this]]
  rw [notMem_support_iff.1 hi]
end Zeta5
end

-- Compat
section
open Polynomial
namespace Polynomial
variable {R:Type*} [CommRing R]
theorem add_divByMonic (p₁ p₂ q:R[X]):(p₁+p₂) /ₘ q=p₁ /ₘ q+p₂ /ₘ q:=by
 by_cases hq:q.Monic
 ·nontriviality R
  exact (div_modByMonic_unique (p₁ /ₘ q+p₂ /ₘ q) (p₁ %ₘ q+p₂ %ₘ q) hq
   ⟨by rw [mul_add,add_add_add_comm,modByMonic_add_div,modByMonic_add_div],
    (degree_add_le _ _).trans_lt
     (max_lt (degree_modByMonic_lt _ hq) (degree_modByMonic_lt _ hq))⟩).1
 ·simp [divByMonic_eq_of_not_monic _ hq]
theorem smul_divByMonic (c:R) (p q:R[X]):(c • p) /ₘ q=c • (p /ₘ q):=by
 by_cases hq:q.Monic
 ·nontriviality R
  refine (div_modByMonic_unique (c • (p /ₘ q)) (c • (p %ₘ q)) hq
   ⟨?_,(degree_smul_le _ _).trans_lt (degree_modByMonic_lt _ hq)⟩).1
  rw [mul_smul_comm,← smul_add,modByMonic_add_div]
 ·simp [divByMonic_eq_of_not_monic _ hq]
end Polynomial
end

-- Tau
section
open Polynomial Finset
namespace Zeta5
noncomputable def Lber:ℚ[X] →ₗ[ℚ] ℚ:=Polynomial.lsum fun n => _root_.bernoulli n • LinearMap.id
theorem Lber_apply (P:ℚ[X]):Lber P=P.sum fun n c => _root_.bernoulli n*c:=by
 simp [Lber]
theorem Lber_monomial (n:ℕ) (c:ℚ):Lber (monomial n c)=_root_.bernoulli n*c:=by
 simp [Lber_apply]
theorem Lber_X_pow (n:ℕ):Lber (X^n)=_root_.bernoulli n:=by
 rw [← monomial_one_right_eq_X_pow,Lber_monomial,mul_one]
theorem Lber_C_mul (c:ℚ) (P:ℚ[X]):Lber (C c*P)=c*Lber P:=by
 rw [← smul_eq_C_mul,map_smul,smul_eq_mul]
theorem Lber_X_add_one_pow (n:ℕ) :
  Lber ((X+1)^n) = ∑ k∈range (n+1),(n.choose k:ℚ)*_root_.bernoulli k:=by
 rw [add_pow,map_sum]
 refine sum_congr rfl fun k _ => ?_
 rw [one_pow,mul_one,← C_eq_natCast,mul_comm,Lber_C_mul,Lber_X_pow]
theorem Lber_delta (F:ℚ[X]):Lber (F.comp (X+1) - F)=(derivative F).eval 0:=by
 induction F using Polynomial.induction_on' with
 | add P Q hP hQ =>
  simp only [add_comp,map_sub,map_add,eval_add] at *
  linarith
 | monomial n c =>
  rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,← mul_sub,Lber_C_mul,
   derivative_C_mul_X_pow,eval_mul,eval_C,eval_pow,eval_X,map_sub,Lber_X_add_one_pow,
   Lber_X_pow,sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,add_sub_cancel_right,
   _root_.sum_bernoulli]
  rcases n with _ | _ | n
  ·simp
  ·simp
  ·simp
theorem exists_antidiff (Q:ℚ[X]) : ∃ F:ℚ[X],F.comp (X+1) - F=Q:=by
 induction Q using Polynomial.induction_on' with
 | add P Q hP hQ =>
  obtain ⟨F,hF⟩ := hP
  obtain ⟨G,hG⟩ := hQ
  exact ⟨F+G,by rw [add_comp,← hF,← hG]; ring⟩
 | monomial n c =>
  refine ⟨C (c/(n+1))*Polynomial.bernoulli (n+1), ?_⟩
  rw [mul_comp,C_comp,add_comm X 1,Polynomial.bernoulli_comp_one_add_X,← mul_sub,
   add_sub_cancel_left,← C_mul_X_pow_eq_monomial,add_tsub_cancel_right,nsmul_eq_mul,
   ← mul_assoc,← C_eq_natCast,← C_mul]
  congr 2
  push_cast
  field_simp
theorem Lber_mul_sum (p:ℕ) (Q:ℚ[X]) :
  ∑ a∈range p,Lber (Q.comp (C (a:ℚ)+C (p:ℚ)*X))=p*Lber Q:=by
 obtain ⟨F,rfl⟩ := exists_antidiff Q
 have hshift : ∀ a:ℕ,(F.comp (X+1) - F).comp (C (a:ℚ)+C (p:ℚ)*X) =
   F.comp (C ((a+1:ℕ):ℚ)+C (p:ℚ)*X) - F.comp (C (a:ℚ)+C (p:ℚ)*X):=by
  intro a
  have hq:(X+1:ℚ[X]).comp (C (a:ℚ)+C (p:ℚ)*X) =
    C ((a+1:ℕ):ℚ)+C (p:ℚ)*X:=by
   simp only [add_comp,X_comp,one_comp]
   push_cast
   rw [C_add,C_1]; ring
  rw [sub_comp,comp_assoc,hq]
 simp_rw [hshift]
 rw [← map_sum,sum_range_sub (fun a:ℕ => F.comp (C (a:ℚ)+C (p:ℚ)*X))]
 set G:=F.comp (C (p:ℚ)*X) with hG
 have h1:F.comp (C ((p:ℕ):ℚ)+C (p:ℚ)*X)=G.comp (X+1):=by
  rw [hG,comp_assoc]
  congr 1
  simp only [mul_comp,C_comp,X_comp]
  ring
 have h2:F.comp (C ((0:ℕ):ℚ)+C (p:ℚ)*X)=G:=by
  rw [hG]; simp
 rw [h1,h2,Lber_delta,Lber_delta,hG,derivative_comp]
 simp
noncomputable def taup:ℚ[X] →ₗ[ℚ] ℚ :=
 (24:ℚ)⁻¹ • (Lber ∘ₗ (derivative ∘ₗ derivative ∘ₗ derivative))
theorem taup_apply (P:ℚ[X]):taup P=Lber (derivative (derivative (derivative P)))/24:=by
 simp [taup,div_eq_inv_mul]
theorem derivative_comp_X_add_one (F:ℚ[X]) :
  derivative (F.comp (X+1))=(derivative F).comp (X+1):=by
 rw [derivative_comp]; simp
theorem taup_delta (F:ℚ[X]):taup (F.comp (X+1) - F)=F.coeff 4:=by
 rw [taup_apply]
 simp only [map_sub,derivative_comp_X_add_one]
 rw [← map_sub,Lber_delta,← coeff_zero_eq_eval_zero]
 have:=coeff_iterate_derivative (k:=4) F 0
 rw [show derivative^[4] F=derivative (derivative (derivative (derivative F))) from rfl,
  zero_add,Nat.descFactorial_self,nsmul_eq_mul] at this
 rw [this]
 norm_num [Nat.factorial]
theorem taup_comp_X_add_one (F:ℚ[X]):taup (F.comp (X+1))=taup F+F.coeff 4:=by
 rw [← taup_delta,map_sub]; ring
theorem taup_mul_sum (p:ℕ) (P:ℚ[X]) :
  ∑ a∈range p,taup (P.comp (C (a:ℚ)+C (p:ℚ)*X))=(p:ℚ)^4*taup P:=by
 have hd : ∀ (a:ℕ) (Q:ℚ[X]),derivative (Q.comp (C (a:ℚ)+C (p:ℚ)*X)) =
   C (p:ℚ)*(derivative Q).comp (C (a:ℚ)+C (p:ℚ)*X):=by
  intro a Q; rw [derivative_comp]; simp
 have hd3 : ∀ (a:ℕ) (Q:ℚ[X]),
   derivative (derivative (derivative (Q.comp (C (a:ℚ)+C (p:ℚ)*X)))) =
   C ((p:ℚ)^3)*(derivative (derivative (derivative Q))).comp
    (C (a:ℚ)+C (p:ℚ)*X):=by
  intro a Q
  rw [hd,derivative_C_mul,hd,derivative_C_mul,derivative_C_mul,hd,← mul_assoc,
   ← mul_assoc,← C_mul,← C_mul]
  ring_nf
 simp_rw [taup_apply,hd3,Lber_C_mul]
 rw [← sum_div,← mul_sum,Lber_mul_sum]
 ring
noncomputable def kappa (d:ℕ):ℚ:=taup (X^d)
theorem kappa_eq (d:ℕ) :
  kappa d=(d.descFactorial 3:ℚ)*_root_.bernoulli (d - 3)/24:=by
 rw [kappa,taup_apply]
 have:=iterate_derivative_X_pow_eq_C_mul (R:=ℚ) d 3
 rw [show derivative (derivative (derivative (X^d)))=derivative^[3] (X^d:ℚ[X]) from rfl,
  this,Lber_C_mul,Lber_X_pow]
theorem taup_eq_sum (P:ℚ[X]):taup P=P.sum fun d c => c*kappa d:=by
 conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
 rw [map_sum,sum_def]
 refine sum_congr rfl fun d _ => ?_
 rw [← smul_eq_C_mul,map_smul,smul_eq_mul,kappa]
def dd (r:ℤ):ℕ:=if 0 ≤ r then r.toNat else (-r - 1).toNat
theorem dd_of_nonneg {r:ℤ} (h:0 ≤ r):(dd r:ℤ)=r:=by
 simp [dd,h]
theorem dd_of_neg {r:ℤ} (h:r<0):(dd r:ℤ) = -r - 1:=by
 simp only [dd,not_le.2 h,ite_false]
 exact Int.toNat_of_nonneg (by omega)
theorem H5_dd_add_one (r:ℤ):H5 (dd (r+1)) - H5 (dd r)=((r:ℚ)+1)⁻¹^5:=by
 rcases lt_trichotomy r (-1) with h | rfl | h
 ·have e1:=dd_of_neg (show r+1<0 by omega)
  have e2:=dd_of_neg (show r<0 by omega)
  have h2:dd r=dd (r+1)+1:=by omega
  rw [h2,H5_succ]
  have:((dd (r+1):ℚ)+1) = -((r:ℚ)+1):=by
   have:((dd (r+1):ℤ):ℚ)=((-(r+1) - 1:ℤ):ℚ):=by rw [e1]
   push_cast at this
   linarith
  rw [this,inv_neg,neg_pow]
  norm_num
 ·simp [dd]
 ·have e1:=dd_of_nonneg (show 0 ≤ r+1 by omega)
  have e2:=dd_of_nonneg (show 0 ≤ r by omega)
  have h1:dd (r+1)=dd r+1:=by omega
  rw [h1,H5_succ,add_sub_cancel_left]
  have:((dd r:ℤ):ℚ)=(r:ℚ):=by rw [e2]
  push_cast at this
  rw [this]
noncomputable def poleProd (R:Finset ℤ):ℚ[X] := ∏ r∈R,(X - C (r:ℚ))
theorem poleProd_monic (R:Finset ℤ):(poleProd R).Monic :=
 monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
theorem natDegree_poleProd (R:Finset ℤ):(poleProd R).natDegree=R.card:=by
 rw [poleProd,natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
 simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
theorem poleProd_eq_mul_erase {R:Finset ℤ} {r:ℤ} (hr:r∈R) :
  poleProd R=(X - C (r:ℚ))*poleProd (R.erase r) :=
 (Finset.mul_prod_erase R (fun r:ℤ => X - C (r:ℚ)) hr).symm
theorem eval_poleProd_of_mem {R:Finset ℤ} {r:ℤ} (hr:r∈R) :
  (poleProd R).eval (r:ℚ)=0:=by
 rw [poleProd_eq_mul_erase hr]; simp
theorem eval_poleProd_erase_ne_zero (R:Finset ℤ) (r:ℤ) :
  (poleProd (R.erase r)).eval (r:ℚ)≠0:=by
 rw [poleProd,eval_prod,prod_ne_zero_iff]
 intro s hs h
 simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at h
 exact (mem_erase.1 hs).1 (by exact_mod_cast h.symm)
theorem eval_derivative_poleProd {R:Finset ℤ} {r:ℤ} (hr:r∈R) :
  (derivative (poleProd R)).eval (r:ℚ)=(poleProd (R.erase r)).eval (r:ℚ):=by
 rw [poleProd_eq_mul_erase hr,derivative_mul]; simp
noncomputable def resid (R:Finset ℤ) (N:ℚ[X]) (r:ℤ):ℚ :=
 N.eval (r:ℚ)/(derivative (poleProd R)).eval (r:ℚ)
theorem resid_add (R:Finset ℤ) (N M:ℚ[X]) (r:ℤ) :
  resid R (N+M) r=resid R N r+resid R M r:=by
 simp [resid,add_div]
theorem resid_smul (R:Finset ℤ) (c:ℚ) (N:ℚ[X]) (r:ℤ) :
  resid R (c • N) r=c*resid R N r:=by
 simp [resid,mul_div_assoc]
theorem modByMonic_poleProd (N:ℚ[X]) (R:Finset ℤ) :
  N %ₘ poleProd R = ∑ r∈R,C (resid R N r)*poleProd (R.erase r):=by
 have hinj:Function.Injective fun r:ℤ => (r:ℚ):=Int.cast_injective
 have hcard:(R.image fun r:ℤ => (r:ℚ)).card=R.card:=card_image_of_injective _ hinj
 refine eq_of_degrees_lt_of_eval_finset_eq (s:=R.image fun r:ℤ => (r:ℚ)) ?_ ?_ ?_
 ·rw [hcard]
  refine (degree_modByMonic_lt N (poleProd_monic R)).trans_le ?_
  rw [degree_eq_natDegree (poleProd_monic R).ne_zero,natDegree_poleProd]
 ·rw [hcard,← mem_degreeLT]
  refine Submodule.sum_mem _ fun r hr => ?_
  rw [mem_degreeLT,← smul_eq_C_mul]
  refine (degree_smul_le _ _).trans_lt ?_
  rw [degree_eq_natDegree (poleProd_monic _).ne_zero,natDegree_poleProd,
   card_erase_of_mem hr]
  have:=card_pos.2 ⟨r,hr⟩
  exact_mod_cast Nat.sub_lt this one_pos
 ·intro x hx
  obtain ⟨r,hr,rfl⟩ := mem_image.1 hx
  have h:=congr_arg (eval (r:ℚ)) (modByMonic_add_div N (poleProd R))
  rw [eval_add,eval_mul,eval_poleProd_of_mem hr,zero_mul,add_zero] at h
  rw [h,eval_finsetSum,sum_eq_single r]
  ·rw [eval_mul,eval_C,resid,eval_derivative_poleProd hr,
    div_mul_cancel₀ _ (eval_poleProd_erase_ne_zero R r)]
  ·intro s hs hsr
   rw [eval_mul,eval_poleProd_of_mem (mem_erase.2 ⟨hsr.symm,hr⟩),mul_zero]
  ·intro h'; exact absurd hr h'
noncomputable def tauConst (R:Finset ℤ) (N:ℚ[X]):ℚ :=
 taup (N /ₘ poleProd R) + ∑ r∈R,resid R N r*H5 (dd r)
noncomputable def tauRes (R:Finset ℤ) (N:ℚ[X]):ℚ := ∑ r∈R,resid R N r
noncomputable def tauR (R:Finset ℤ) (N:ℚ[X]):ℚ[X]:=C (tauConst R N) - C (tauRes R N)*X
theorem tauConst_add (R:Finset ℤ) (N M:ℚ[X]) :
  tauConst R (N+M)=tauConst R N+tauConst R M:=by
 simp only [tauConst,add_divByMonic,map_add,resid_add,add_mul,sum_add_distrib]
 ring
theorem tauConst_smul (R:Finset ℤ) (c:ℚ) (N:ℚ[X]) :
  tauConst R (c • N)=c*tauConst R N:=by
 simp only [tauConst,smul_divByMonic,map_smul,smul_eq_mul,resid_smul,mul_add,mul_sum,
  mul_assoc]
theorem tauRes_add (R:Finset ℤ) (N M:ℚ[X]) :
  tauRes R (N+M)=tauRes R N+tauRes R M:=by
 simp only [tauRes,resid_add,sum_add_distrib]
theorem tauRes_smul (R:Finset ℤ) (c:ℚ) (N:ℚ[X]) :
  tauRes R (c • N)=c*tauRes R N:=by
 simp only [tauRes,resid_smul,mul_sum]
theorem tauR_add (R:Finset ℤ) (N M:ℚ[X]):tauR R (N+M)=tauR R N+tauR R M:=by
 simp only [tauR,tauConst_add,tauRes_add,C_add]; ring
theorem tauR_smul (R:Finset ℤ) (c:ℚ) (N:ℚ[X]):tauR R (c • N)=C c*tauR R N:=by
 simp only [tauR,tauConst_smul,tauRes_smul,C_mul]; ring
theorem tauR_C_mul (R:Finset ℤ) (c:ℚ) (N:ℚ[X]):tauR R (C c*N)=C c*tauR R N:=by
 rw [← smul_eq_C_mul,tauR_smul]
theorem tauR_sum {ι:Type*} (s:Finset ι) (R:Finset ℤ) (N:ι → ℚ[X]) :
  tauR R (∑ i∈s,N i) = ∑ i∈s,tauR R (N i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [tauR,tauConst,tauRes,resid]
 | insert i s hi ih => rw [sum_insert hi,sum_insert hi,tauR_add,ih]
theorem tauR_poleProd_mul (R:Finset ℤ) (P:ℚ[X]):tauR R (poleProd R*P)=C (taup P):=by
 have hres : ∀ r∈R,resid R (poleProd R*P) r=0:=fun r hr => by
  rw [resid,eval_mul,eval_poleProd_of_mem hr,zero_mul,zero_div]
 simp only [tauR,tauConst,tauRes,mul_divByMonic_cancel_left P (poleProd_monic R)]
 rw [sum_eq_zero fun r hr => by rw [hres r hr,zero_mul],sum_eq_zero hres]
 simp
theorem tauR_basis {R:Finset ℤ} {r:ℤ} (hr:r∈R) :
  tauR R (poleProd (R.erase r))=C (H5 (dd r)) - X:=by
 have hdiv:poleProd (R.erase r) /ₘ poleProd R=0:=by
  rw [divByMonic_eq_zero_iff (poleProd_monic R),degree_eq_natDegree (poleProd_monic _).ne_zero,
   degree_eq_natDegree (poleProd_monic _).ne_zero,natDegree_poleProd,natDegree_poleProd,
   card_erase_of_mem hr]
  have:=card_pos.2 ⟨r,hr⟩
  exact_mod_cast Nat.sub_lt this one_pos
 have hres : ∀ s∈R,resid R (poleProd (R.erase r)) s=if s=r then 1 else 0:=by
  intro s hs
  split_ifs with h
  ·subst h
   rw [resid,eval_derivative_poleProd hs,div_self (eval_poleProd_erase_ne_zero R s)]
  ·rw [resid,eval_poleProd_of_mem (mem_erase.2 ⟨h,hs⟩),zero_div]
 simp only [tauR,tauConst,tauRes,hdiv,map_zero,zero_add]
 rw [sum_eq_single r (fun s hs hsr => by simp [hres s hs,hsr]) (fun h => absurd hr h),
  sum_eq_single r (fun s hs hsr => by simp [hres s hs,hsr]) (fun h => absurd hr h),
  hres r hr]
 simp
def poleSet (S:Finset ℕ):Finset ℤ :=
 S.image (fun j:ℕ => (j:ℤ)) ∪ S.image (fun j:ℕ => -(j:ℤ))
noncomputable def pull (S:Finset ℕ) (A:ℚ[X]):ℚ[X] :=
 C ((-1:ℚ)^S.card)*X^5*A.comp (-X^2)
theorem pull_add (S:Finset ℕ) (A B:ℚ[X]):pull S (A+B)=pull S A+pull S B:=by
 simp only [pull,add_comp]; ring
theorem pull_smul (S:Finset ℕ) (c:ℚ) (A:ℚ[X]):pull S (c • A)=c • pull S A:=by
 simp only [pull,smul_eq_C_mul,mul_comp,C_comp]; ring
theorem pull_sum {ι:Type*} (s:Finset ι) (S:Finset ℕ) (A:ι → ℚ[X]) :
  pull S (∑ i∈s,A i) = ∑ i∈s,pull S (A i):=by
 simp only [pull,Polynomial.sum_comp,mul_sum]
theorem poleProd_poleSet (S:Finset ℕ) (hS:0 ∉ S) :
  poleProd (poleSet S) = ∏ j∈S,((X - C (j:ℚ))*(X+C (j:ℚ))):=by
 have hdisj:Disjoint (S.image fun j:ℕ => (j:ℤ)) (S.image fun j:ℕ => -(j:ℤ)):=by
  rw [disjoint_left]
  intro r hr hr'
  obtain ⟨i,hi,rfl⟩ := mem_image.1 hr
  obtain ⟨j,hj,hij⟩ := mem_image.1 hr'
  have:(i:ℤ)=0:=by omega
  exact hS (by rwa [show i=0 by exact_mod_cast this] at hi)
 rw [poleProd,poleSet,prod_union hdisj,prod_image fun a _ b _ h => by exact_mod_cast h,
  prod_image fun a _ b _ h => by simpa using h,prod_mul_distrib]
 congr 1
 refine prod_congr rfl fun j _ => ?_
 push_cast
 rw [C_neg,sub_neg_eq_add]
theorem poleDen_comp_neg_sq (S:Finset ℕ) (hS:0 ∉ S) :
  (poleDen S).comp (-X^2)=C ((-1:ℚ)^S.card)*poleProd (poleSet S):=by
 rw [poleProd_poleSet S hS,poleDen,Polynomial.prod_comp,← prod_const,map_prod,
  ← prod_mul_distrib]
 refine prod_congr rfl fun j _ => ?_
 rw [add_comp,X_comp,C_comp]
 simp only [map_pow,map_neg,map_one]
 ring
theorem mu_eq_taup (Q:ℚ[X]):mu Q=taup (X^5*Q.comp (-X^2)):=by
 induction Q using Polynomial.induction_on' with
 | add P Q hP hQ => rw [map_add,hP,hQ,add_comp,mul_add,map_add]
 | monomial e c =>
  rw [mu_monomial,← C_mul_X_pow_eq_monomial,mul_comp,C_comp,X_pow_comp,neg_pow,
   ← pow_mul,show X^5*(C c*((-1)^e*X^(2*e))) =
    C (c*(-1)^e)*X^(2*e+5) by rw [C_mul,C_pow,C_neg,C_1]; ring,
   ← smul_eq_C_mul,map_smul,← kappa,kappa_eq,muMon,smul_eq_mul]
  have:(2*e+5).descFactorial 3=(2*e+3)*(2*e+4)*(2*e+5):=by
   simp [Nat.descFactorial_succ]; ring
  rw [this,show 2*e+5 - 3=2*e+2 by omega]
  push_cast
  ring
theorem muX_add (A B:ℚ[X]) (S:Finset ℕ):muX (A+B) S=muX A S+muX B S:=by
 simp only [muX,add_divByMonic,map_add,residue,eval_add,add_div,add_mul,
  sum_add_distrib]
 ring
theorem muX_smul (c:ℚ) (A:ℚ[X]) (S:Finset ℕ):muX (c • A) S=C c*muX A S:=by
 simp only [muX,smul_divByMonic,map_smul,smul_eq_mul,C_mul,residue,eval_smul,
  mul_div_assoc,mul_add,mul_sum,mul_assoc]
theorem muX_eq (A:ℚ[X]) (S:Finset ℕ) :
  muX A S=C (mu (A /ₘ poleDen S)) + ∑ j∈S,C (residue A S j)*muPole j:=rfl
theorem dd_natCast (j:ℕ):dd (j:ℤ)=j:=by simp [dd]
theorem dd_neg_natCast {j:ℕ} (hj:1 ≤ j):dd (-(j:ℤ))=j - 1:=by
 have:=dd_of_neg (show -(j:ℤ)<0 by omega)
 omega
theorem poleSet_erase {S:Finset ℕ} {j:ℕ} (hj:j∈S) (hS:0 ∉ S) :
  poleProd (poleSet S) =
   (X - C (j:ℚ))*(X+C (j:ℚ))*poleProd (poleSet (S.erase j)):=by
 rw [poleProd_poleSet S hS,poleProd_poleSet _ (fun h => hS (mem_of_mem_erase h)),
  ← mul_prod_erase S _ hj]
theorem tauR_pull_poleDen_mul (S:Finset ℕ) (hS:0 ∉ S) (Q:ℚ[X]) :
  tauR (poleSet S) (pull S (poleDen S*Q))=C (mu Q):=by
 have:pull S (poleDen S*Q)=poleProd (poleSet S)*(X^5*Q.comp (-X^2)):=by
  rw [pull,mul_comp,poleDen_comp_neg_sq S hS]
  have h1:C ((-1:ℚ)^S.card)*C ((-1:ℚ)^S.card)=1:=by
   rw [← C_mul,← mul_pow,neg_one_mul,neg_neg,one_pow,C_1]
  linear_combination (X^5*poleProd (poleSet S)*Q.comp (-X^2))*h1
 rw [this,tauR_poleProd_mul,mu_eq_taup]
theorem tauR_pull_poleDen_erase {S:Finset ℕ} (hS:0 ∉ S) {j:ℕ} (hj:j∈S) :
  tauR (poleSet S) (pull S (poleDen (S.erase j)))=muPole j:=by
 have hj1:1 ≤ j:=Nat.one_le_iff_ne_zero.2 fun h => hS (h ▸ hj)
 have hS':0 ∉ S.erase j:=fun h => hS (mem_of_mem_erase h)
 set Pp:=poleProd (poleSet (S.erase j))
 have hmem:(j:ℤ)∈poleSet S:=mem_union_left _ (mem_image_of_mem _ hj)
 have hmem' : -(j:ℤ)∈poleSet S:=mem_union_right _ (mem_image_of_mem _ hj)
 have hP:=poleSet_erase hj hS
 have e1:poleProd ((poleSet S).erase (j:ℤ))=(X+C (j:ℚ))*Pp:=by
  have h:=poleProd_eq_mul_erase hmem
  rw [hP] at h
  have hne:(X - C (j:ℚ))≠0:=X_sub_C_ne_zero _
  push_cast at h
  exact (mul_left_cancel₀ hne (by rw [← h]; ring)).symm
 have e2:poleProd ((poleSet S).erase (-(j:ℤ)))=(X - C (j:ℚ))*Pp:=by
  have h:=poleProd_eq_mul_erase hmem'
  rw [hP] at h
  have hne:(X+C (j:ℚ))≠0:=by
   rw [← sub_neg_eq_add,← C_neg]; exact X_sub_C_ne_zero _
  push_cast at h
  rw [C_neg,sub_neg_eq_add] at h
  exact (mul_left_cancel₀ hne (by rw [← h]; ring)).symm
 have hpull:pull S (poleDen (S.erase j)) =
   poleProd (poleSet S)*(-X^3 - C ((j:ℚ)^2)*X) +
   C (-(j:ℚ)^4/2)*(poleProd ((poleSet S).erase (j:ℤ)) +
    poleProd ((poleSet S).erase (-(j:ℤ)))):=by
  rw [pull,poleDen_comp_neg_sq _ hS',e1,e2,hP,card_erase_of_mem hj]
  have hc:((-1:ℚ)^S.card)*(-1)^(S.card - 1) = -1:=by
   rw [← pow_add]
   have:S.card - 1+1=S.card:=Nat.sub_add_cancel (card_pos.2 ⟨j,hj⟩)
   rw [show S.card+(S.card - 1)=2*(S.card - 1)+1 by omega,pow_succ,pow_mul]
   norm_num
  have hc':C ((-1:ℚ)^S.card)*C ((-1)^(S.card - 1)) = -1:=by
   rw [← C_mul,hc,C_neg,C_1]
  have h2:2*C (-(j:ℚ)^4/2) = -(C (j:ℚ))^4:=by
   rw [← C_pow,← C_neg,show (2:ℚ[X])=C 2 from rfl,← C_mul]
   congr 1; ring
  have hj2:C ((j:ℚ)^2)=C (j:ℚ)^2:=C_pow
  rw [hj2]
  linear_combination (X^5*Pp)*hc' - (X*Pp)*h2
 rw [hpull,tauR_add,tauR_poleProd_mul,tauR_C_mul,tauR_add,tauR_basis hmem,
  tauR_basis hmem',dd_natCast,dd_neg_natCast hj1]
 have k3:taup (X^3)=1/4:=by
  have:=kappa_eq 3
  rw [kappa] at this
  rw [this]; norm_num [Nat.descFactorial]
 have k1:taup X=0:=by
  have:=kappa_eq 1
  rw [kappa,pow_one] at this
  rw [this]; simp [Nat.descFactorial]
 have hk:taup (-X^3 - C ((j:ℚ)^2)*X) = -1/4:=by
  rw [map_sub,map_neg,← smul_eq_C_mul,map_smul,k3,k1]; ring
 have hH:H5 j=H5 (j - 1)+((j:ℚ))⁻¹^5:=by
  have:=H5_succ (j - 1)
  rwa [Nat.sub_add_cancel hj1,show ((j - 1:ℕ):ℚ)+1=j by
   rw [Nat.cast_sub hj1]; ring] at this
 have hj0:(j:ℚ)≠0:=by exact_mod_cast (show j≠0 by omega)
 rw [hk,muPole,hH]
 ext n
 simp only [coeff_add,coeff_sub,coeff_C,coeff_C_mul,coeff_X]
 rcases n with _ | _ | n
 ·simp only [ite_true,ite_false,one_ne_zero]
  field_simp
  ring
 ·simp
  ring
 ·simp
theorem muX_eq_tauR (A:ℚ[X]) (S:Finset ℕ) (hS:0 ∉ S) :
  muX A S=tauR (poleSet S) (pull S A):=by
 have hA:=modByMonic_add_div A (poleDen S)
 rw [modByMonic_poleDen] at hA
 conv_rhs => rw [← hA]
 rw [pull_add,tauR_add,tauR_pull_poleDen_mul S hS,pull_sum,tauR_sum,muX_eq,add_comm]
 congr 1
 refine sum_congr rfl fun j hj => ?_
 rw [show C (residue A S j)*poleDen (S.erase j)=residue A S j • poleDen (S.erase j) from
  (smul_eq_C_mul _).symm,pull_smul,tauR_smul,tauR_pull_poleDen_erase hS hj]
end Zeta5
end

-- GramBasis
section
open Polynomial Finset
namespace Zeta5
noncomputable def gram (W:ℚ[X]) (S:Finset ℕ) {m:ℕ} (b:Fin m → ℚ[X]) :
  Matrix (Fin m) (Fin m) ℚ[X] :=
 Matrix.of fun i j => muX (W*b i*b j) S
theorem G_eq_gram (n:ℕ):G n=gram (D (N n)^6) (Icc 1 (K n)) fun i => X^(i:ℕ):=by
 ext i j:1
 simp [G,gram,pow_add,mul_assoc]
theorem muX_C_mul (c:ℚ) (A:ℚ[X]) (S:Finset ℕ):muX (C c*A) S=C c*muX A S:=by
 rw [← smul_eq_C_mul,muX_smul]
theorem muX_zero (S:Finset ℕ):muX 0 S=0:=by
 simpa using muX_C_mul 0 0 S
theorem muX_sum {ι:Type*} (s:Finset ι) (A:ι → ℚ[X]) (S:Finset ℕ) :
  muX (∑ i∈s,A i) S = ∑ i∈s,muX (A i) S:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [muX_zero]
 | insert i s hi ih => rw [sum_insert hi,sum_insert hi,muX_add,ih]
noncomputable def coeffMat {m:ℕ} (b:Fin m → ℚ[X]):Matrix (Fin m) (Fin m) ℚ :=
 Matrix.of fun i k => (b i).coeff k
theorem eq_sum_coeff {m:ℕ} (b:Fin m → ℚ[X]) (hb : ∀ i,(b i).natDegree < m) (i:Fin m) :
  b i = ∑ k:Fin m,C ((b i).coeff k)*X^(k:ℕ):=by
 rw [Fin.sum_univ_eq_sum_range (fun k => C ((b i).coeff k)*X^k)]
 conv_lhs => rw [(b i).as_sum_range' m (hb i)]
 simp [C_mul_X_pow_eq_monomial]
theorem gram_change {m:ℕ} (W:ℚ[X]) (S:Finset ℕ) (b:Fin m → ℚ[X])
  (hb : ∀ i,(b i).natDegree < m) :
  gram W S b=(coeffMat b).map C*gram W S (fun k => X^(k:ℕ)) *
   ((coeffMat b).map C).transpose:=by
 ext i j:1
 simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply,gram,Matrix.of_apply,
  coeffMat]
 have e:W*b i*b j = ∑ l:Fin m, ∑ k:Fin m,C ((b i).coeff k)*(C ((b j).coeff l) *
   (W*X^(k:ℕ)*X^(l:ℕ))):=by
  conv_lhs => rw [eq_sum_coeff b hb i,eq_sum_coeff b hb j]
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring
 rw [e,muX_sum]
 refine sum_congr rfl fun l _ => ?_
 rw [muX_sum,sum_mul]
 refine sum_congr rfl fun k _ => ?_
 rw [muX_C_mul,muX_C_mul]
 ring
theorem det_gram_change {m:ℕ} (W:ℚ[X]) (S:Finset ℕ) (b:Fin m → ℚ[X])
  (hb : ∀ i,(b i).natDegree < m) :
  (gram W S b).det=C ((coeffMat b).det^2)*(gram W S fun k:Fin m => X^(k:ℕ)).det:=by
 rw [gram_change W S b hb,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
  ← RingHom.mapMatrix_apply,← RingHom.map_det]
 simp only [map_pow]
 ring
theorem det_coeffMat_of_triangular {m:ℕ} (b:Fin m → ℚ[X])
  (hb : ∀ i,(b i).natDegree ≤ i):(coeffMat b).det = ∏ i:Fin m,(b i).coeff i:=by
 rw [Matrix.det_of_isLowerTriangular]
 ·rfl
 ·intro i j hij
  exact coeff_eq_zero_of_natDegree_lt ((hb i).trans_lt hij)
variable {p:ℕ} [Fact p.Prime]
theorem PolyVGe_Δ_of_gram {n:ℕ} (b:Fin (dim n) → ℚ[X]) (hb : ∀ i,(b i).natDegree < dim n)
  (h0:(coeffMat b).det≠0) (hB:VGe p 0 ((coeffMat b).det⁻¹)) {γ:ℤ}
  (h:PolyVGe p γ (gram (D (N n)^6) (Icc 1 (K n)) b).det):PolyVGe p γ (Δ n):=by
 have hdet:=det_gram_change (D (N n)^6) (Icc 1 (K n)) b hb
 rw [← G_eq_gram,← Δ] at hdet
 have:Δ n=C (((coeffMat b).det^2)⁻¹)*(gram (D (N n)^6) (Icc 1 (K n)) b).det:=by
  rw [hdet,← mul_assoc,← C_mul,inv_mul_cancel₀ (pow_ne_zero 2 h0),C_1,one_mul]
 rw [this]
 have:=(PolyVGe_C (p:=p) (hB.mul hB)).mul h
 simpa [inv_pow,sq] using this
end Zeta5
end

-- Count
section
open Finset
namespace Zeta5
noncomputable def mcnt (a b:ℤ) (q:ℕ):ℕ := #{x∈Ioc a b | (q:ℤ) ∣ x}
theorem mcnt_eq (a b:ℤ) {q:ℕ} (hq:0 < q) :
  (mcnt a b q:ℤ)=max (⌊(b:ℚ)/q⌋ - ⌊(a:ℚ)/q⌋) 0:=by
 rw [mcnt,Int.Ioc_filter_dvd_card a b (by exact_mod_cast hq)]
 push_cast; rfl
theorem mcnt_ge (a:ℤ) (L:ℕ) {q:ℕ} (hq:0 < q):L/q ≤ mcnt a (a+L) q:=by
 have h:=mcnt_eq a (a+L) hq
 have hq':(0:ℚ) < q:=by exact_mod_cast hq
 set F1 := ⌊((a+L:ℤ):ℚ)/q⌋
 set F0 := ⌊(a:ℚ)/q⌋
 have h1:((a+L:ℤ):ℚ)/q < F1+1:=Int.lt_floor_add_one _
 have h2:(F0:ℚ) ≤ a/q:=Int.floor_le _
 have h3:((L/q:ℕ):ℚ)≤(L:ℚ)/q:=Nat.cast_div_le
 have h4:((L/q:ℕ):ℚ) < F1 - F0+1:=by
  push_cast at h1
  have:(L:ℚ)/q=((a:ℚ)+L)/q - a/q:=by rw [← sub_div]; ring_nf
  linarith
 have h5:((L/q:ℕ):ℤ) ≤ F1 - F0:=by
  have:((L/q:ℕ):ℤ) < F1 - F0+1:=by
   have h4':(((L/q:ℕ):ℤ):ℚ)<((F1 - F0+1:ℤ):ℚ):=by push_cast; exact h4
   exact_mod_cast h4'
  omega
 have:((L/q:ℕ):ℤ)≤(mcnt a (a+L) q:ℤ):=by rw [h]; exact le_max_of_le_left h5
 exact_mod_cast this
theorem mcnt_le (a:ℤ) (L:ℕ) {q:ℕ} (hq:0 < q):mcnt a (a+L) q≤(L+q - 1)/q:=by
 have h:=mcnt_eq a (a+L) hq
 have hq':(0:ℚ) < q:=by exact_mod_cast hq
 set F1 := ⌊((a+L:ℤ):ℚ)/q⌋
 set F0 := ⌊(a:ℚ)/q⌋
 have h1:(F1:ℚ)≤((a+L:ℤ):ℚ)/q:=Int.floor_le _
 have h2:(a:ℚ)/q < F0+1:=Int.lt_floor_add_one _
 have h3:((F1 - F0 - 1:ℤ):ℚ)*q < L:=by
  push_cast at h1 ⊢
  have e1:(F1:ℚ)*q ≤ a+L:=by rwa [le_div_iff₀ hq'] at h1
  have e2:(a:ℚ)<(F0+1)*q:=by rwa [div_lt_iff₀ hq'] at h2
  nlinarith
 have h4:(F1 - F0 - 1)*(q:ℤ) < L:=by exact_mod_cast h3
 have h5:F1 - F0≤((L+q - 1)/q:ℕ):=by
  have hq1:(1:ℤ) ≤ q:=by exact_mod_cast hq
  have key:(F1 - F0 - 1)*(q:ℤ)≤(L:ℤ) - 1:=by omega
  have:((L+q - 1:ℕ):ℤ)=(L:ℤ) - 1+q:=by omega
  have hdiv:((L+q - 1)/q:ℕ)=((L+q - 1:ℕ):ℤ)/q:=by push_cast; rfl
  rw [hdiv,this]
  rw [Int.le_ediv_iff_mul_le (by omega)]
  nlinarith
 have:(mcnt a (a+L) q:ℤ)≤((L+q - 1)/q:ℕ):=by
  rw [h]; exact max_le h5 (by positivity)
 exact_mod_cast this
theorem mcnt_add {a b c:ℤ} (hab:a ≤ b) (hbc:b ≤ c) (q:ℕ) :
  mcnt a c q=mcnt a b q+mcnt b c q:=by
 rw [mcnt,mcnt,mcnt,← Ioc_union_Ioc_eq_Ioc hab hbc,filter_union,
  card_union_of_disjoint (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl))]
end Zeta5
end

-- Binom
section
open Polynomial Finset
namespace Zeta5
noncomputable def binomP (k:ℕ):ℚ[X]:=C ((k.factorial:ℚ)⁻¹)*descPochhammer ℚ k
theorem binomP_eval_nat (k n:ℕ):(binomP k).eval (n:ℚ)=n.choose k:=by
 rw [binomP,eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
  Nat.descFactorial_eq_factorial_mul_choose]
 push_cast
 field_simp
theorem binomP_eval_int (k:ℕ) (y:ℤ):(binomP k).eval (y:ℚ)=Ring.choose y k:=by
 have h1:=Ring.descPochhammer_eq_factorial_smul_choose (R:=ℤ) y k
 rw [← eval_eq_smeval,nsmul_eq_mul] at h1
 rw [binomP,eval_mul,eval_C,← descPochhammer_eval_cast,h1]
 push_cast
 field_simp
theorem natDegree_binomP (k:ℕ):(binomP k).natDegree=k:=by
 rw [binomP,natDegree_C_mul (by positivity),descPochhammer_natDegree]
theorem binomP_succ (k:ℕ) :
  binomP (k+1)=binomP k*(X - C (k:ℚ))*C (((k:ℚ)+1)⁻¹):=by
 rw [binomP,binomP,descPochhammer_succ_right,Nat.factorial_succ,← C_eq_natCast]
 push_cast
 rw [mul_inv,C_mul]
 ring
noncomputable def fdiff (F:ℚ[X]) (j:ℕ):ℚ:=(fwdDiff 1)^[j] (fun n:ℕ => F.eval (n:ℚ)) 0
theorem fdiff_eq_sum (F:ℚ[X]) (j:ℕ) :
  fdiff F j = ∑ k∈range (j+1),((-1:ℤ)^(j - k)*j.choose k:ℤ)*F.eval (k:ℚ):=by
 rw [fdiff,fwdDiff_iter_eq_sum_shift]
 refine sum_congr rfl fun k _ => ?_
 simp [zsmul_eq_mul]
theorem newton (F:ℚ[X]) {D:ℕ} (hD:F.natDegree < D) :
  F = ∑ j∈range D,C (fdiff F j)*binomP j:=by
 have hinj:Function.Injective fun n:ℕ => (n:ℚ):=Nat.cast_injective
 have hcard:((range D).image fun n:ℕ => (n:ℚ)).card=D:=by
  rw [card_image_of_injective _ hinj,card_range]
 refine eq_of_degrees_lt_of_eval_finset_eq ((range D).image fun n:ℕ => (n:ℚ)) ?_ ?_ ?_
 ·rw [hcard]; exact (degree_le_natDegree).trans_lt (by exact_mod_cast hD)
 ·rw [hcard]
  refine (degree_sum_le _ _).trans_lt
   ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j hj => ?_)
  refine degree_le_natDegree.trans_lt ?_
  have:=(natDegree_C_mul_le (fdiff F j) (binomP j)).trans_eq (natDegree_binomP j)
  exact_mod_cast this.trans_lt (mem_range.1 hj)
 ·intro x hx
  obtain ⟨n,hn,rfl⟩ := mem_image.1 hx
  rw [eval_finsetSum]
  have hn':=mem_range.1 hn
  have h:=shift_eq_sum_fwdDiff_iter (h:=(1:ℕ)) (fun m:ℕ => F.eval (m:ℚ)) n 0
  simp only [zero_add,smul_eq_mul,mul_one] at h
  rw [h,← sum_range_add_sum_Ico _ (show n+1 ≤ D by omega)]
  rw [sum_eq_zero (s:=Ico (n+1) D) fun j hj => by
   rw [eval_mul,eval_C,binomP_eval_nat,Nat.choose_eq_zero_of_lt (by
    simp only [mem_Ico] at hj; omega)]
   simp,add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_C,binomP_eval_nat,fdiff,nsmul_eq_mul,mul_comm]
variable {p:ℕ} [hp:Fact p.Prime]
def CoeffBnd (p:ℕ) (A:ℤ) (ℓ:ℕ) (P:ℚ[X]):Prop := ∀ r:ℕ,VGe p (-A - r*ℓ) (P.coeff r)
theorem CoeffBnd.mul {A B:ℤ} {ℓ:ℕ} {P Q:ℚ[X]} (hP:CoeffBnd p A ℓ P)
  (hQ:CoeffBnd p B ℓ Q) :
  CoeffBnd p (A+B) ℓ (P*Q):=fun r => by
 rw [coeff_mul]
 refine VGe_sum _ fun x hx => ?_
 have:=(hP x.1).mul (hQ x.2)
 have hr:x.1+x.2=r:=mem_antidiagonal.1 hx
 refine this.mono (le_of_eq ?_)
 rw [← hr]; push_cast; ring
theorem CoeffBnd_prod {ι:Type*} (s:Finset ι) {ℓ:ℕ} {f:ι → ℚ[X]}
  (h : ∀ i∈s,CoeffBnd p 0 ℓ (f i)):CoeffBnd p 0 ℓ (∏ i∈s,f i):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
  intro r
  rw [prod_empty,coeff_one]
  split_ifs with h
  ·subst h; simpa using VGe_one (p:=p)
  ·exact VGe_zero _
 | insert i s hi ih =>
  rw [prod_insert hi]
  have:=(h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
  simpa using this
theorem VGe_inv_nat {i:ℕ} (hi:i≠0) {ℓ:ℕ} (hℓ:i < p^(ℓ+1)) :
  VGe p (-ℓ) ((i:ℚ)⁻¹):=by
 refine VGe_of_padicValRat fun _ => ?_
 rw [padicValRat.inv,padicValRat.of_nat,neg_le_neg_iff,Nat.cast_le]
 have h1:=padicValNat_dvd_iff_le (p:=p) hi (n:=padicValNat p i) |>.2 le_rfl
 have h2:p^padicValNat p i ≤ i:=Nat.le_of_dvd (Nat.pos_of_ne_zero hi) h1
 by_contra hcon
 have:p^(ℓ+1) ≤ p^padicValNat p i:=Nat.pow_le_pow_right hp.out.pos (by omega)
 omega
theorem CoeffBnd_linear {a b:ℚ} {ℓ:ℕ} (ha:VGe p (-ℓ) a) (hb:VGe p 0 b) :
  CoeffBnd p 0 ℓ (C a*X+C b):=by
 intro r
 rcases r with _ | _ | r
 ·simpa using hb
 ·simpa using ha
 ·simp only [coeff_add,coeff_C_mul,coeff_X,coeff_C]
  simpa using VGe_zero (p:=p) _
theorem binomP_eq_prod {j:ℕ} (hj:1 ≤ j) :
  binomP j=C ((j:ℚ)⁻¹)*X * ∏ i∈Finset.Icc 1 (j - 1),(C ((i:ℚ)⁻¹)*X - 1):=by
 induction j,hj using Nat.le_induction with
 | base => simp [binomP,descPochhammer_one]
 | succ j hj ih =>
  rw [binomP_succ,ih,show j+1 - 1=(j - 1)+1 by omega,
   prod_Icc_succ_top (by omega),show j - 1+1=j by omega]
  have hj0:(j:ℚ)≠0:=by exact_mod_cast (show j≠0 by omega)
  have key:C ((j:ℚ)⁻¹)*(X - C (j:ℚ))=C ((j:ℚ)⁻¹)*X - 1:=by
   rw [mul_sub,← C_mul,inv_mul_cancel₀ hj0,C_1]
  set P := ∏ i∈Finset.Icc 1 (j - 1),(C ((i:ℚ)⁻¹)*X - 1)
  have e2:C ((((j+1:ℕ):ℚ))⁻¹)=C (((j:ℚ)+1)⁻¹):=by push_cast; rfl
  rw [e2]
  linear_combination (X*P*C (((j:ℚ)+1)⁻¹))*key
theorem CoeffBnd_binomP (j:ℕ):CoeffBnd p 0 (Nat.log p j) (binomP j):=by
 rcases Nat.eq_zero_or_pos j with rfl | hj
 ·intro r
  simp only [binomP,Nat.factorial_zero,Nat.cast_one,inv_one,C_1,descPochhammer_zero,
   one_mul,coeff_one]
  split_ifs with h
  ·subst h; simpa using VGe_one (p:=p)
  ·exact VGe_zero _
 have hlt : ∀ i ≤ j,i≠0 → i < p^(Nat.log p j+1):=fun i hi _ =>
  lt_of_le_of_lt hi (Nat.lt_pow_succ_log_self hp.out.one_lt j)
 rw [binomP_eq_prod hj]
 have h1:CoeffBnd p 0 (Nat.log p j) (C ((j:ℚ)⁻¹)*X):=by
  have:=CoeffBnd_linear (p:=p) (a:=(j:ℚ)⁻¹) (b:=0) (ℓ:=Nat.log p j)
   (VGe_inv_nat (by omega) (hlt j le_rfl (by omega))) (VGe_zero 0)
  simpa using this
 have h2:CoeffBnd p 0 (Nat.log p j)
   (∏ i∈Finset.Icc 1 (j - 1),(C ((i:ℚ)⁻¹)*X - 1)):=by
  refine CoeffBnd_prod _ fun i hi => ?_
  have hi':=Finset.mem_Icc.1 hi
  have:=CoeffBnd_linear (p:=p) (a:=(i:ℚ)⁻¹) (b := -1) (ℓ:=Nat.log p j)
   (VGe_inv_nat (by omega) (hlt i (by omega) (by omega))) (by simpa using VGe_one.neg)
  simpa [sub_eq_add_neg] using this
 simpa using h1.mul h2
noncomputable def antidiff (Q:ℚ[X]):ℚ[X] :=
 ∑ n∈range (Q.natDegree+1),C (Q.coeff n/(n+1))*Polynomial.bernoulli (n+1)
theorem antidiff_spec (Q:ℚ[X]):(antidiff Q).comp (X+1) - antidiff Q=Q:=by
 conv_rhs => rw [Q.as_sum_range_C_mul_X_pow]
 rw [antidiff,Polynomial.sum_comp,← sum_sub_distrib]
 refine sum_congr rfl fun n _ => ?_
 rw [mul_comp,C_comp,add_comm X 1,Polynomial.bernoulli_comp_one_add_X,← mul_sub,
  add_sub_cancel_left,add_tsub_cancel_right,nsmul_eq_mul,← mul_assoc,← C_eq_natCast,
  ← C_mul]
 congr 1
 push_cast
 field_simp
theorem natDegree_antidiff_le (Q:ℚ[X]):(antidiff Q).natDegree ≤ Q.natDegree+1:=by
 refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
 refine (natDegree_C_mul_le _ _).trans ?_
 have:(Polynomial.bernoulli (n+1)).natDegree ≤ n+1:=by
  rw [Polynomial.bernoulli]
  exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (by omega)
 exact this.trans (by have:=mem_range.1 hn; omega)
theorem taup_VGe_of_values (Q:ℚ[X]) {D:ℕ} (hD:Q.natDegree < D) {A:ℤ}
  (hv : ∀ n:ℕ,n < D → VGe p (-A) (Q.eval (n:ℚ))) :
  VGe p (-A - 4*Nat.log p D) (taup Q):=by
 set F:=antidiff Q - C ((antidiff Q).eval 0) with hF
 have hΔ:F.comp (X+1) - F=Q:=by
  have:=antidiff_spec Q
  rw [hF,sub_comp,C_comp]; linear_combination this
 have hdeg:F.natDegree < D+1:=by
  have:=natDegree_antidiff_le Q
  have h2:F.natDegree≤(antidiff Q).natDegree:=by
   rw [hF]; exact (natDegree_sub_le _ _).trans (by simp)
  omega
 have hval : ∀ n:ℕ,F.eval (n:ℚ) = ∑ i∈range n,Q.eval (i:ℚ):=by
  intro n
  induction n with
  | zero => simp [hF]
  | succ n ih =>
   rw [sum_range_succ,← ih,← hΔ]
   simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one]
   push_cast; ring
 have hFv : ∀ n:ℕ,n ≤ D → VGe p (-A) (F.eval (n:ℚ)):=fun n hn => by
  rw [hval]; exact VGe_sum _ fun i hi => hv i (by have:=mem_range.1 hi; omega)
 have hc:F.coeff 4 = ∑ j∈range (D+1),fdiff F j*(binomP j).coeff 4:=by
  conv_lhs => rw [newton F hdeg]
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
 rw [← hΔ,taup_delta,hc]
 refine VGe_sum _ fun j hj => ?_
 have hjD:j ≤ D:=by have:=mem_range.1 hj; omega
 have h1:VGe p (-A) (fdiff F j):=by
  rw [fdiff_eq_sum]
  refine VGe_sum _ fun k hk => ?_
  have:=(VGe_intCast (p:=p) ((-1:ℤ)^(j - k)*j.choose k)).mul
   (hFv k (by have:=mem_range.1 hk; omega))
  simpa using this
 have h2:=CoeffBnd_binomP (p:=p) j 4
 have hlog:Nat.log p j ≤ Nat.log p D:=Nat.log_mono_right hjD
 refine (h1.mul h2).mono ?_
 push_cast
 omega
end Zeta5
end

-- LocalTau
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
def Zp (p:ℕ) [Fact p.Prime]:Subring ℚ where
 carrier:={x | VGe p 0 x}
 mul_mem' ha hb:=by simpa using VGe.mul ha hb
 one_mem':=VGe_one
 add_mem':=VGe.add
 zero_mem':=VGe_zero 0
 neg_mem':=VGe.neg
theorem coeffs_subset_Zp {P:ℚ[X]} (h:PolyVGe p 0 P):(↑P.coeffs:Set ℚ) ⊆ Zp p:=by
 intro x hx
 obtain ⟨n, -,rfl⟩ := mem_coeffs_iff.1 hx
 exact h n
theorem VGe_eval_sub {P:ℚ[X]} (hP:PolyVGe p 0 P) {a b:ℚ} (ha:VGe p 0 a) (hb:VGe p 0 b)
  {w:ℤ} (hab:VGe p w (a - b)):VGe p w (P.eval a - P.eval b):=by
 set P':=P.toSubring (Zp p) (coeffs_subset_Zp hP)
 obtain ⟨c,hc⟩ := sub_dvd_eval_sub (⟨a,ha⟩ : Zp p) ⟨b,hb⟩ P'
 have hev : ∀ x:Zp p,P.eval (x:ℚ)=((P'.eval x:Zp p):ℚ):=fun x => by
  conv_lhs => rw [← map_toSubring P (Zp p) (coeffs_subset_Zp hP)]
  exact eval_map_apply (f:=(Zp p).subtype) x
 have:P.eval a - P.eval b=(a - b)*c:=by
  have h:=congrArg Subtype.val hc
  rw [hev ⟨a,ha⟩,hev ⟨b,hb⟩]
  simpa using h
 rw [this]
 simpa using hab.mul c.2
theorem VGe_inv_int {z:ℤ} (hz : ¬(p:ℤ) ∣ z):VGe p 0 ((z:ℚ)⁻¹):=by
 refine VGe_of_padicValRat fun _ => ?_
 rw [padicValRat.inv,padicValRat.of_int,padicValInt.eq_zero_of_not_dvd hz]
 simp
theorem PolyVGe_intCast_poly (P:ℤ[X]):PolyVGe p 0 (P.map (Int.castRingHom ℚ)):=fun i => by
 rw [coeff_map]; exact VGe_intCast _
theorem PolyVGe_poleProd (R:Finset ℤ):PolyVGe p 0 (poleProd R):=by
 refine (PolyVGe_prod R fun r _ => PolyVGe_X.sub (PolyVGe_C (VGe_intCast r))).mono ?_
 simp
theorem PolyVGe_divByMonic {N M:ℚ[X]} (hN:PolyVGe p 0 N) (hM:PolyVGe p 0 M) (hm:M.Monic) :
  PolyVGe p 0 (N /ₘ M):=by
 set N':=N.toSubring (Zp p) (coeffs_subset_Zp hN)
 set M':=M.toSubring (Zp p) (coeffs_subset_Zp hM)
 have hm':M'.Monic:=(monic_toSubring _ _ _).2 hm
 have:N /ₘ M=(N' /ₘ M').map (Zp p).subtype:=by
  rw [map_divByMonic _ hm',map_toSubring,map_toSubring]
 intro i
 rw [this,coeff_map]
 exact ((N' /ₘ M').coeff i).2
theorem PolyVGe_tauR {R:Finset ℤ} {N:ℚ[X]} {w:ℤ} (h1:VGe p w (tauConst R N))
  (h2:VGe p w (tauRes R N)):PolyVGe p w (tauR R N) :=
 (PolyVGe_C h1).sub ((PolyVGe_C h2).mul PolyVGe_X |>.mono (by simp))
theorem taup_C (c:ℚ):taup (C c)=0:=by
 simp [taup_apply]
theorem VGe_eval {P:ℚ[X]} (hP:PolyVGe p 0 P) {a:ℚ} (ha:VGe p 0 a) :
  VGe p 0 (P.eval a):=by
 rw [eval_eq_sum_range]
 refine VGe_sum _ fun i _ => ?_
 simpa using (hP i).mul (ha.pow i)
theorem VGe_of_dvd_int {z:ℤ} (h:(p:ℤ) ∣ z):VGe p 1 (z:ℚ):=by
 obtain ⟨c,rfl⟩ := h
 push_cast
 simpa using (VGe_p_pow (p:=p) 1).mul (VGe_intCast (p:=p) c)
theorem VGe_inv_of_not_sq_dvd {z:ℤ} (_hz:z≠0) (h : ¬(p:ℤ)^2 ∣ z) :
  VGe p (-1) ((z:ℚ)⁻¹):=by
 refine VGe_of_padicValRat fun _ => ?_
 rw [padicValRat.inv,padicValRat.of_int]
 have : ¬ 2 ≤ padicValInt p z:=fun h2 => h ((padicValInt_dvd_iff 2 z).2 (Or.inr h2))
 omega
theorem eq_of_dvd_of_natAbs_lt {d:ℤ} (h:(p:ℤ) ∣ d) (hd:d.natAbs<2*p) (h0:d≠0) :
  d=p ∨ d = -p:=by
 obtain ⟨c,rfl⟩ := h
 have hp0:(0:ℤ) < p:=by exact_mod_cast hp.out.pos
 have hc0:c≠0:=by rintro rfl; simp at h0
 have hd' : |(p:ℤ)*c| < 2*p:=by
  rw [Int.abs_eq_natAbs]; exact_mod_cast hd
 rw [abs_mul,abs_of_pos hp0] at hd'
 have : |c| < 2:=by nlinarith
 rcases abs_lt.1 this with ⟨h1,h2⟩
 have:c=1 ∨ c = -1:=by omega
 rcases this with rfl | rfl <;> simp
theorem VGe_resid_isolated {R:Finset ℤ} {N:ℚ[X]} (hN:PolyVGe p 0 N) {r:ℤ} (hr:r∈R)
  (hiso : ∀ s∈R,s≠r → ¬(p:ℤ) ∣ (r - s)):VGe p 0 (resid R N r):=by
 rw [resid,eval_derivative_poleProd hr,poleProd,eval_prod,div_eq_mul_inv,← prod_inv_distrib]
 have h:=VGe_prod (p:=p) (R.erase r) (w:=fun _ => 0)
  (f:=fun s => (eval (r:ℚ) (X - C (s:ℚ)))⁻¹) fun s hs => by
   simp only [eval_sub,eval_X,eval_C]
   have:=VGe_inv_int (p:=p) (hiso s (mem_of_mem_erase hs) (ne_of_mem_erase hs))
   push_cast at this
   exact this
 simp only [sum_const_zero] at h
 simpa using (VGe_eval hN (VGe_intCast r)).mul h
theorem VGe_resid_pair {R:Finset ℤ} {N:ℚ[X]} (hN:PolyVGe p 0 N) {r r':ℤ} (hr:r∈R)
  (hr':r'∈R) (hne:r≠r') (hdvd:(p:ℤ) ∣ (r - r')) (hsq : ¬(p:ℤ)^2 ∣ (r - r'))
  (hiso : ∀ s∈R,s≠r → s≠r' → ¬(p:ℤ) ∣ (r - s)) {φ φ':ℚ} (hφ:VGe p 0 φ)
  (hφ':VGe p 0 φ') (hφφ:VGe p 1 (φ - φ')) :
  VGe p 0 (resid R N r*φ+resid R N r'*φ'):=by
 set R'':=(R.erase r).erase r'
 have hr'e:r'∈R.erase r:=mem_erase.2 ⟨hne.symm,hr'⟩
 have hre:r∈R.erase r':=mem_erase.2 ⟨hne,hr⟩
 have e1:(derivative (poleProd R)).eval (r:ℚ) =
   ((r:ℚ) - r')*(poleProd R'').eval (r:ℚ):=by
  rw [eval_derivative_poleProd hr,poleProd_eq_mul_erase hr'e,eval_mul]; simp [R'']
 have e2:(derivative (poleProd R)).eval (r':ℚ) =
   ((r':ℚ) - r)*(poleProd R'').eval (r':ℚ):=by
  rw [eval_derivative_poleProd hr',poleProd_eq_mul_erase hre,eval_mul,erase_right_comm]
  simp [R'']
 set V:=poleProd R''
 have hunit : ∀ y:ℤ,(∀ s∈R'', ¬(p:ℤ) ∣ (y - s)) → VGe p 0 ((V.eval (y:ℚ))⁻¹):=by
  intro y hy
  rw [show V=poleProd R'' from rfl,poleProd,eval_prod,← prod_inv_distrib]
  have h:=VGe_prod (p:=p) R'' (w:=fun _ => 0)
   (f:=fun s => (eval (y:ℚ) (X - C (s:ℚ)))⁻¹) fun s hs => by
    simp only [eval_sub,eval_X,eval_C]
    have:=VGe_inv_int (p:=p) (hy s hs)
    push_cast at this
    exact this
  simpa using h
 have hiso' : ∀ s∈R'', ¬(p:ℤ) ∣ (r - s):=fun s hs => by
  simp only [R'',mem_erase] at hs
  exact hiso s hs.2.2 hs.2.1 hs.1
 have hiso'' : ∀ s∈R'', ¬(p:ℤ) ∣ (r' - s):=fun s hs h => hiso' s hs (by
  have:r - s=(r - r')+(r' - s):=by ring
  rw [this]; exact dvd_add hdvd h)
 have hV:V.eval (r:ℚ)≠0:=by
  intro h0; have:=hunit r hiso'; rw [h0,inv_zero] at this
  rw [show V=poleProd R'' from rfl,poleProd,eval_prod] at h0
  obtain ⟨s,hs,hs0⟩ := prod_eq_zero_iff.1 h0
  simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at hs0
  exact hiso' s hs (by rw [show r=s by exact_mod_cast hs0]; simp)
 have hV':V.eval (r':ℚ)≠0:=by
  intro h0
  rw [show V=poleProd R'' from rfl,poleProd,eval_prod] at h0
  obtain ⟨s,hs,hs0⟩ := prod_eq_zero_iff.1 h0
  simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at hs0
  exact hiso'' s hs (by rw [show r'=s by exact_mod_cast hs0]; simp)
 have hd:((r:ℚ) - r')≠0:=by
  rw [sub_ne_zero]; exact_mod_cast hne
 have hd':((r':ℚ) - r)≠0:=by
  rw [sub_ne_zero]; exact_mod_cast hne.symm
 have key:resid R N r*φ+resid R N r'*φ' =
   ((N.eval (r:ℚ)*φ)*V.eval (r':ℚ) - (N.eval (r':ℚ)*φ')*V.eval (r:ℚ)) *
    ((V.eval (r:ℚ))⁻¹*(V.eval (r':ℚ))⁻¹)*(((r - r':ℤ):ℚ))⁻¹:=by
  rw [resid,resid,e1,e2]
  push_cast
  field_simp
  ring
 rw [key]
 have hNr:=VGe_eval hN (VGe_intCast (p:=p) r)
 have hNr':=VGe_eval hN (VGe_intCast (p:=p) r')
 have hrr:VGe p 1 ((r:ℚ) - r'):=by
  have:=VGe_of_dvd_int (p:=p) hdvd; push_cast at this; exact this
 have hNd:VGe p 1 (N.eval (r:ℚ) - N.eval (r':ℚ)) :=
  VGe_eval_sub hN (VGe_intCast r) (VGe_intCast r') hrr
 have hVd:VGe p 1 (V.eval (r':ℚ) - V.eval (r:ℚ)):=by
  have:=VGe_eval_sub (PolyVGe_poleProd (p:=p) R'') (VGe_intCast r') (VGe_intCast r)
   (by have:=hrr.neg; rwa [neg_sub] at this)
  exact this
 have hVr:=VGe_eval (PolyVGe_poleProd (p:=p) R'') (VGe_intCast (p:=p) r)
 have hnum:VGe p 1 ((N.eval (r:ℚ)*φ)*V.eval (r':ℚ) -
   (N.eval (r':ℚ)*φ')*V.eval (r:ℚ)):=by
  have e:(N.eval (r:ℚ)*φ)*V.eval (r':ℚ) - (N.eval (r':ℚ)*φ')*V.eval (r:ℚ) =
    N.eval (r:ℚ)*φ*(V.eval (r':ℚ) - V.eval (r:ℚ)) +
     V.eval (r:ℚ) *
      (N.eval (r:ℚ)*(φ - φ')+φ'*(N.eval (r:ℚ) - N.eval (r':ℚ))):=by
   ring
  rw [e]
  refine VGe.add ?_ ?_
  ·simpa using (hNr.mul hφ).mul hVd
  ·simpa using hVr.mul ((hNr.mul hφφ).add (by simpa using hφ'.mul hNd))
 have:=(hnum.mul ((hunit r hiso').mul (hunit r' hiso''))).mul
  (VGe_inv_of_not_sq_dvd (p:=p) (sub_ne_zero.2 hne) hsq)
 simpa using this
theorem VGe_one_div_prime {q:ℕ} (hq:q.Prime):VGe p (-1) ((1:ℚ)/q):=by
 by_cases hqp:q=p
 ·subst hqp; simpa using VGe_p_pow (p:=q) (-1)
 ·refine (VGe_of_padicValRat fun _ => ?_).mono (by norm_num:(-1:ℤ)≤0)
  have:Fact q.Prime := ⟨hq⟩
  rw [one_div,padicValRat.inv,padicValRat.of_nat,padicValNat_primes (Ne.symm hqp)]
  simp
theorem VGe_one_div_prime_ne {q:ℕ} (hq:q.Prime) (hqp:q≠p):VGe p 0 ((1:ℚ)/q):=by
 refine VGe_of_padicValRat fun _ => ?_
 have:Fact q.Prime := ⟨hq⟩
 rw [one_div,padicValRat.inv,padicValRat.of_nat,padicValNat_primes (Ne.symm hqp)]
 simp
theorem bernoulli_even_eq (k:ℕ) : ∃ z:ℤ,_root_.bernoulli (2*k)=z -
  ∑ q∈range (2*k+2) with q.Prime∧(q - 1) ∣ 2*k,(1:ℚ)/q:=by
 obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
 exact ⟨z,by rw [hz]; ring⟩
theorem VGe_bernoulli_even (k:ℕ):VGe p (-1) (_root_.bernoulli (2*k)):=by
 obtain ⟨z,hz⟩ := bernoulli_even_eq k
 rw [hz]
 exact ((VGe_intCast z).mono (by norm_num)).sub
  (VGe_sum _ fun q hq => VGe_one_div_prime (mem_filter.1 hq).2.1)
theorem VGe_bernoulli_even_of_not_dvd {k:ℕ} (h : ¬(p - 1) ∣ 2*k) :
  VGe p 0 (_root_.bernoulli (2*k)):=by
 obtain ⟨z,hz⟩ := bernoulli_even_eq k
 rw [hz]
 refine (VGe_intCast z).sub (VGe_sum _ fun q hq => ?_)
 have hq':=(mem_filter.1 hq).2
 exact VGe_one_div_prime_ne hq'.1 fun hqp => h (hqp ▸ hq'.2)
theorem VGe_half (hp2:p≠2):VGe p 0 ((1:ℚ)/2):=by
 have:=VGe_inv_int (p:=p) (z:=2) (by
  intro h
  have:=Int.le_of_dvd (by norm_num) h
  have h2:=hp.out.two_le
  have:p=2:=by omega
  exact hp2 this)
 simpa using this
theorem VGe_bernoulli (hp2:p≠2) (n:ℕ):VGe p (-1) (_root_.bernoulli n):=by
 rcases Nat.even_or_odd n with ⟨k,rfl⟩ | hodd
 ·rw [← two_mul]; exact VGe_bernoulli_even k
 ·rcases Nat.lt_or_ge 1 n with h1 | h1
  ·rw [bernoulli_eq_zero_of_odd hodd h1]; exact VGe_zero _
  ·obtain rfl:n=1:=by obtain ⟨k,rfl⟩ := hodd; omega
   rw [_root_.bernoulli_one,neg_div]
   exact (VGe_half hp2).neg.mono (by norm_num)
theorem VGe_bernoulli_of_not_dvd (hp2:p≠2) {n:ℕ} (h : ¬(p - 1) ∣ n) :
  VGe p 0 (_root_.bernoulli n):=by
 rcases Nat.even_or_odd n with ⟨k,rfl⟩ | hodd
 ·rw [← two_mul] at h ⊢; exact VGe_bernoulli_even_of_not_dvd h
 ·rcases Nat.lt_or_ge 1 n with h1 | h1
  ·rw [bernoulli_eq_zero_of_odd hodd h1]; exact VGe_zero _
  ·obtain rfl:n=1:=by obtain ⟨k,rfl⟩ := hodd; omega
   rw [_root_.bernoulli_one,neg_div]
   exact (VGe_half hp2).neg
theorem VGe_inv_24 (hp5:5 ≤ p):VGe p 0 ((24:ℚ)⁻¹):=by
 have:=VGe_inv_int (p:=p) (z:=24) (by
  intro h
  have h':p ∣ 2^3*3:=by exact_mod_cast h
  rcases (Nat.Prime.dvd_mul hp.out).1 h' with h | h
  ·have:=Nat.le_of_dvd (by norm_num) (hp.out.dvd_of_dvd_pow h)
   omega
  ·have:=Nat.le_of_dvd (by norm_num) h
   omega)
 simpa using this
theorem descFactorial_three (d:ℕ):d.descFactorial 3=(d - 2)*((d - 1)*d):=by
 simp [Nat.descFactorial_succ]
theorem VGe_kappa_neg (hp5:5 ≤ p) (d:ℕ):VGe p (-1) (kappa d):=by
 rw [kappa_eq,mul_div_assoc,div_eq_mul_inv]
 have:=((VGe_natCast (p:=p) (d.descFactorial 3)).mul
  ((VGe_bernoulli (p:=p) (by omega) (d - 3)).mul (VGe_inv_24 hp5)))
 simpa [mul_assoc] using this
theorem VGe_kappa (hp5:5 ≤ p) {d:ℕ} (hd:d+2≤4*p):VGe p 0 (kappa d):=by
 rw [kappa_eq,mul_div_assoc,div_eq_mul_inv]
 have h24:=VGe_inv_24 hp5
 by_cases hdvd:(p - 1) ∣ (d - 3)
 ·rcases Nat.lt_or_ge d 3 with hd3 | hd3
  ·have:d.descFactorial 3=0:=Nat.descFactorial_eq_zero_iff_lt.2 hd3
   rw [this]; simp [VGe_zero]
  obtain ⟨m,hm⟩ := hdvd
  have hm4:m<4:=by
   by_contra h
   have:(p - 1)*4≤(p - 1)*m:=Nat.mul_le_mul_left _ (by omega)
   omega
  have hp1:1 ≤ p - 1:=by omega
  interval_cases m
  ·have:d=3:=by omega
   subst this
   have:=(VGe_natCast (p:=p) (Nat.descFactorial 3 3)).mul
    ((VGe_one (p:=p)).mul h24)
   simpa using this
  all_goals
   have hpd:p ∣ d.descFactorial 3:=by
    rw [descFactorial_three]
    first
    | exact Dvd.dvd.mul_right (show p ∣ d - 2 from ⟨1,by rw [mul_one] at hm ⊢; omega⟩) _
    | exact Dvd.dvd.mul_left (Dvd.dvd.mul_right
      (show p ∣ d - 1 from ⟨2,by omega⟩) _) _
    | exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (show p ∣ d from ⟨3,by omega⟩) _) _
   obtain ⟨c,hc⟩ := hpd
   have h1:VGe p 1 ((d.descFactorial 3:ℕ):ℚ):=by
    rw [hc]; push_cast
    simpa using (VGe_p_pow (p:=p) 1).mul (VGe_natCast (p:=p) c)
   have:=h1.mul ((VGe_bernoulli (p:=p) (by omega) (d - 3)).mul h24)
   simpa [mul_assoc] using this
 ·have:=(VGe_natCast (p:=p) (d.descFactorial 3)).mul
   ((VGe_bernoulli_of_not_dvd (p:=p) (by omega) hdvd).mul h24)
  simpa [mul_assoc] using this
theorem VGe_taup {Q:ℚ[X]} {w:ℤ} (hQ:PolyVGe p w Q) (hp5:5 ≤ p)
  (hdeg:Q.natDegree+2≤4*p):VGe p w (taup Q):=by
 rw [taup_eq_sum,Polynomial.sum]
 refine VGe_sum _ fun d hd => ?_
 have:d ≤ Q.natDegree:=le_natDegree_of_mem_supp d hd
 simpa using (hQ d).mul (VGe_kappa hp5 (by omega))
theorem VGe_taup_neg {Q:ℚ[X]} {w:ℤ} (hQ:PolyVGe p w Q) (hp5:5 ≤ p) :
  VGe p (w - 1) (taup Q):=by
 rw [taup_eq_sum,Polynomial.sum]
 refine VGe_sum _ fun d _ => ?_
 simpa [sub_eq_add_neg] using (hQ d).mul (VGe_kappa_neg hp5 d)
theorem VGe_inv_nat_pow_of_lt {v:ℕ} (hv0:v≠0) (hv:v < p):VGe p 0 (1/(v:ℚ)^5):=by
 have hnd : ¬(p:ℤ) ∣ (v:ℤ):=by
  intro h
  have:=Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) (by exact_mod_cast h)
  omega
 have:=(VGe_inv_int (p:=p) hnd).pow 5
 simpa [one_div,inv_pow] using this
theorem VGe_H5_of_lt {m:ℕ} (hm:m < p):VGe p 0 (H5 m) :=
 VGe_sum _ fun v hv => VGe_inv_nat_pow_of_lt (by have:=(mem_Icc.1 hv).1; omega)
  (by have:=(mem_Icc.1 hv).2; omega)
theorem VGe_inv_pow_add_reflect {v:ℕ} (hv0:0 < v) (hv:v < p) :
  VGe p 1 (1/(v:ℚ)^5+1/((p - v:ℕ):ℚ)^5):=by
 have hpv:0 < p - v:=by omega
 have hdvd:(p:ℤ) ∣ ((p - v:ℕ):ℤ)^5+(v:ℤ)^5:=by
  have:=sub_dvd_pow_sub_pow ((p - v:ℕ):ℤ) (-(v:ℤ)) 5
  rw [show ((p - v:ℕ):ℤ) - -(v:ℤ)=p by push_cast [Nat.cast_sub hv.le]; ring] at this
  simpa [Odd.neg_pow (by decide:Odd 5)] using this
 obtain ⟨c,hc⟩ := hdvd
 have e:1/(v:ℚ)^5+1/((p - v:ℕ):ℚ)^5 =
   (p:ℚ)*c*(((v:ℤ):ℚ)⁻¹^5*(((p - v:ℕ):ℤ):ℚ)⁻¹^5):=by
  have hc':(((p - v:ℕ):ℤ):ℚ)^5+((v:ℤ):ℚ)^5=(p:ℚ)*c:=by
   exact_mod_cast hc
  have hv':(v:ℚ)≠0:=by exact_mod_cast hv0.ne'
  have hpv':((p - v:ℕ):ℚ)≠0:=by exact_mod_cast hpv.ne'
  push_cast at hc' ⊢
  rw [← hc']
  field_simp
 have hu1:=VGe_inv_int (p:=p) (z:=v) (by
  intro h; have:=Nat.le_of_dvd hv0 (by exact_mod_cast h); omega)
 have hu2:=VGe_inv_int (p:=p) (z:=(p - v:ℕ)) (by
  intro h; have:=Nat.le_of_dvd hpv (by exact_mod_cast h); omega)
 rw [e]
 have:=((VGe_p_pow (p:=p) 1).mul (VGe_intCast (p:=p) c)).mul ((hu1.pow 5).mul (hu2.pow 5))
 simpa using this
theorem VGe_H5_pred (hp2:p≠2):VGe p 1 (H5 (p - 1)):=by
 have hrefl : ∑ v∈Icc 1 (p - 1),1/((p - v:ℕ):ℚ)^5=H5 (p - 1):=by
  refine sum_nbij' (fun v => p - v) (fun v => p - v) ?_ ?_ ?_ ?_ ?_
  ·intro v hv; simp only [mem_Icc] at hv ⊢; omega
  ·intro v hv; simp only [mem_Icc] at hv ⊢; omega
  ·intro v hv; simp only [mem_Icc] at hv; omega
  ·intro v hv; simp only [mem_Icc] at hv; omega
  ·intro v _; rfl
 have h2:2*H5 (p - 1) =
   ∑ v∈Icc 1 (p - 1),(1/(v:ℚ)^5+1/((p - v:ℕ):ℚ)^5):=by
  rw [sum_add_distrib,hrefl,H5]; ring
 have hp1:=hp.out.two_le
 have hs:VGe p 1 (2*H5 (p - 1)):=by
  rw [h2]
  exact VGe_sum _ fun v hv => VGe_inv_pow_add_reflect (by have:=(mem_Icc.1 hv).1; omega)
   (by have:=(mem_Icc.1 hv).2; omega)
 have:=(VGe_half (p:=p) hp2).mul hs
 simpa [← mul_assoc] using this
theorem VGe_H5_reflect (hp2:p≠2) {m:ℕ} (hm:m < p) :
  VGe p 1 (H5 m - H5 (p - 1 - m)):=by
 have key : ∀ m,m < p → H5 m - H5 (p - 1 - m) =
   ∑ v∈Icc 1 m,(1/(v:ℚ)^5+1/((p - v:ℕ):ℚ)^5) - H5 (p - 1):=by
  intro m
  induction m with
  | zero => intro _; simp [H5]
  | succ m ih =>
   intro hm
   have h1:=H5_succ m
   have h2:=H5_succ (p - 1 - (m+1))
   rw [show p - 1 - (m+1)+1=p - 1 - m by omega] at h2
   rw [sum_Icc_succ_top (by omega),← sub_add_eq_add_sub,← ih (by omega),h1,h2]
   have:((p - 1 - (m+1):ℕ):ℚ)+1=((p - (m+1):ℕ):ℚ):=by
    rw [show p - (m+1)=(p - 1 - (m+1))+1 by omega]; push_cast; ring
   rw [this]
   push_cast
   simp only [one_div,inv_pow]
   ring
 rw [key m hm]
 exact (VGe_sum _ fun v hv => VGe_inv_pow_add_reflect (by have:=(mem_Icc.1 hv).1; omega)
  (by have:=(mem_Icc.1 hv).2; omega)).sub (VGe_H5_pred hp2)
theorem VGe_resid_sum_small {R:Finset ℤ} (hR : ∀ r∈R,r.natAbs < p) {N:ℚ[X]}
  (hN:PolyVGe p 0 N) (φ:ℤ → ℚ) (hφ : ∀ r∈R,VGe p 0 (φ r))
  (hφc : ∀ r∈R,r - p∈R → VGe p 1 (φ r - φ (r - p))) :
  VGe p 0 (∑ r∈R,resid R N r*φ r):=by
 classical
 have hp0:(0:ℤ) < p:=by exact_mod_cast hp.out.pos
 have hpart : ∀ r∈R, ∀ s∈R,s≠r → (p:ℤ) ∣ (r - s) → s=r - p ∨ s=r+p:=by
  intro r hr s hs hsr h
  have:=eq_of_dvd_of_natAbs_lt (p:=p) h
   (by have:=hR r hr; have:=hR s hs; omega) (sub_ne_zero.2 (Ne.symm hsr))
  omega
 rw [← sum_filter_add_sum_filter_not R (fun r:ℤ => r - (p:ℤ)∈R),
  ← sum_filter_add_sum_filter_not (R.filter fun r:ℤ => r - (p:ℤ) ∉ R)
   (fun r:ℤ => r+(p:ℤ)∈R)]
 set P:=R.filter fun r:ℤ => r - (p:ℤ)∈R
 have hP' : ∑ r∈(R.filter fun r:ℤ => r - (p:ℤ) ∉ R).filter (fun r:ℤ => r+(p:ℤ)∈R),
   resid R N r*φ r = ∑ r∈P,resid R N (r - p)*φ (r - p):=by
  refine sum_nbij' (fun r => r+p) (fun r => r - p) ?_ ?_ ?_ ?_ ?_
  ·intro r hr
   simp only [P,mem_filter] at hr ⊢
   refine ⟨hr.2,by simpa using hr.1.1⟩
  ·intro r hr
   simp only [P,mem_filter] at hr ⊢
   refine ⟨⟨hr.2,fun h => ?_⟩,by simpa using hr.1⟩
   have h1:=hR _ hr.2; have h2:=hR _ h; have h3:=hR _ hr.1
   omega
  ·intro r _; simp
  ·intro r _; simp
  ·intro r _; simp
 rw [hP',← add_assoc,← sum_add_distrib]
 refine VGe.add (VGe_sum _ fun r hr => ?_) (VGe_sum _ fun r hr => ?_)
 ·
  simp only [P,mem_filter] at hr
  have hrp:r - p≠r:=by omega
  refine VGe_resid_pair hN hr.1 hr.2 (Ne.symm hrp) ⟨1,by ring⟩ ?_ ?_ (hφ r hr.1)
   (hφ _ hr.2) (hφc r hr.1 hr.2)
  ·rw [show r - (r - p)=(p:ℤ) by ring]
   intro h
   have:=Int.le_of_dvd hp0 h
   have h2:=hp.out.two_le
   nlinarith
  ·intro s hs hsr hsr' h
   rcases hpart r hr.1 s hs hsr h with h' | h'
   ·exact hsr' h'
   ·have h1:=hR _ hr.2; have h2:=hR _ (h' ▸ hs); omega
 ·
  simp only [mem_filter] at hr
  refine (VGe_resid_isolated hN hr.1.1 fun s hs hsr h => ?_).mul (hφ r hr.1.1)
  rcases hpart r hr.1.1 s hs hsr h with h' | h'
  ·exact hr.1.2 (h' ▸ hs)
  ·exact hr.2 (h' ▸ hs)
theorem PolyVGe_tauR_small (hp5:5 ≤ p) {R:Finset ℤ} (hR : ∀ r∈R,r.natAbs < p) {N:ℚ[X]}
  (hN:PolyVGe p 0 N) (hdeg:(N /ₘ poleProd R).natDegree+2≤4*p) :
  PolyVGe p 0 (tauR R N):=by
 have hp2:p≠2:=by omega
 refine PolyVGe_tauR (VGe.add ?_ ?_) ?_
 ·exact VGe_taup (PolyVGe_divByMonic hN (PolyVGe_poleProd R) (poleProd_monic R)) hp5 hdeg
 ·refine VGe_resid_sum_small hR hN (fun r => H5 (dd r)) (fun r hr => VGe_H5_of_lt ?_) ?_
  ·have:=hR r hr
   rcases le_or_gt 0 r with h | h
   ·have:=dd_of_nonneg h; omega
   ·have:=dd_of_neg h; omega
  ·intro r hr hrp
   have h1:=hR r hr; have h2:=hR _ hrp
   have hr0:0 < r:=by omega
   have e1:dd r=r.toNat:=by have:=dd_of_nonneg hr0.le; omega
   have e2:dd (r - p)=p - 1 - r.toNat:=by
    have:=dd_of_neg (show r - p<0 by omega); omega
   rw [e1,e2]
   exact VGe_H5_reflect hp2 (by omega)
 ·have:=VGe_resid_sum_small hR hN (fun _ => 1) (fun _ _ => VGe_one) (fun _ _ _ => by
   simpa using VGe_zero 1)
  simpa [tauRes] using this
end Zeta5
end

-- SmallPrimes
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
theorem padicValInt_eq_card {n:ℤ} (hn:n≠0) {B:ℕ} (hB:n.natAbs < p^B) :
  (padicValInt p n:ℤ) = #{j∈Ico 1 B | (p:ℤ)^j ∣ n}:=by
 have hn':=Int.natAbs_ne_zero.2 hn
 have:=Nat.emultiplicity_eq_card_pow_dvd hp.out.ne_one (Nat.pos_of_ne_zero hn')
  (Nat.log_lt_of_lt_pow hn' hB)
 rw [← padicValNat_eq_emultiplicity hn',Nat.cast_inj] at this
 simp only [padicValInt,this,← Int.natCast_pow,Int.natCast_dvd]
theorem padicValRat_prod {ι:Type*} (s:Finset ι) (f:ι → ℚ) (hf : ∀ i∈s,f i≠0) :
  padicValRat p (∏ i∈s,f i) = ∑ i∈s,padicValRat p (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert a s ha ih =>
  rw [prod_insert ha,sum_insert ha,padicValRat.mul (hf a (mem_insert_self a s))
   (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
   ih fun i hi => hf i (mem_insert_of_mem hi)]
theorem padicValRat_prod_int {ι:Type*} (s:Finset ι) (f:ι → ℤ) (hf : ∀ i∈s,f i≠0)
  {B:ℕ} (hB : ∀ i∈s,(f i).natAbs < p^B) :
  padicValRat p (∏ i∈s,(f i:ℚ)) = ∑ j∈Ico 1 B,(#{i∈s | (p:ℤ)^j ∣ f i}:ℤ):=by
 rw [padicValRat_prod _ _ fun i hi => by exact_mod_cast hf i hi]
 simp only [padicValRat.of_int]
 rw [sum_congr rfl fun i hi => padicValInt_eq_card (hf i hi) (hB i hi)]
 simp only [card_filter,Nat.cast_sum]
 rw [sum_comm]
theorem padicValRat_prod_Ioc {a b:ℤ} (h0:(0:ℤ) ∉ Ioc a b) {B:ℕ}
  (hB : ∀ i∈Ioc a b,i.natAbs < p^B) :
  padicValRat p (∏ i∈Ioc a b,(i:ℚ)) = ∑ j∈Ico 1 B,(mcnt a b (p^j):ℤ):=by
 have:=padicValRat_prod_int (p:=p) _ id (fun i hi h => h0 (h ▸ hi)) hB
 simpa [mcnt] using this
theorem padicValRat_factorial (n:ℕ) {B:ℕ} (hB:Nat.log p n < B) :
  padicValRat p (n.factorial:ℚ) = ∑ j∈Ico 1 B,((n/p^j:ℕ):ℤ):=by
 rw [padicValRat.of_nat,padicValNat_factorial hB]
 push_cast; rfl
theorem card_pow_le {n B:ℕ} (hn:n≠0) (hB:Nat.log p n < B) :
  #{j∈Ico 1 B | p^j ≤ n}=Nat.log p n:=by
 have:{j∈Ico 1 B | p^j ≤ n}=Icc 1 (Nat.log p n):=by
  ext j
  simp only [mem_filter,mem_Ico,mem_Icc,← Nat.le_log_iff_pow_le hp.out.one_lt hn]
  omega
 rw [this,Nat.card_Icc]; omega
theorem sum_ge_of_levels {n B:ℕ} (hn:n≠0) (hB:Nat.log p n < B) (e:ℤ) (c:ℕ → ℤ)
  (hc : ∀ j∈Ico 1 B,(if p^j ≤ n then -e else 0) ≤ c j) :
  -e*Nat.log p n ≤ ∑ j∈Ico 1 B,c j:=by
 have h:=sum_le_sum hc
 rw [sum_ite,sum_const_zero,add_zero,sum_const,card_pow_le hn hB,nsmul_eq_mul] at h
 linarith
theorem prod_Ioc_sub (y a b:ℤ) :
  ∏ s∈Ioc a b,((y:ℚ) - s) = ∏ i∈Ioc (y - b - 1) (y - a - 1),(i:ℚ):=by
 refine prod_nbij' (fun s => y - s) (fun i => y - i) ?_ ?_ ?_ ?_ ?_
 ·intro s hs; simp only [mem_Ioc] at hs ⊢; omega
 ·intro s hs; simp only [mem_Ioc] at hs ⊢; omega
 ·intro s _; simp
 ·intro s _; simp
 ·intro s _; push_cast; ring
theorem VGe_H5 {m K:ℕ} (hm:m ≤ K):VGe p (-5*Nat.log p K) (H5 m):=by
 refine VGe_sum _ fun v hv => ?_
 have hv':=mem_Icc.1 hv
 have h:=VGe_inv_nat (p:=p) (i:=v) (by omega)
  (lt_of_le_of_lt (hv'.2.trans hm) (Nat.lt_pow_succ_log_self hp.out.one_lt K))
 have:=VGe_prod (p:=p) (range 5) (w:=fun _ => -(Nat.log p K:ℤ))
  (f:=fun _ => (v:ℚ)⁻¹) fun _ _ => h
 simp only [prod_const,card_range,sum_const,smul_neg,nsmul_eq_mul] at this
 rw [one_div,← inv_pow]
 refine this.mono ?_
 push_cast; omega
theorem add_pred_div_le (K q:ℕ) (hq:0 < q):(K+q - 1)/q ≤ K/q+1:=by
 calc
  (K+q - 1)/q≤(K+q)/q:=Nat.div_le_div_right (by omega)
  _=K/q+1:=Nat.add_div_right K hq
theorem two_mul_div_le (K q:ℕ) (hq:0 < q):2*K/q≤2*(K/q)+1:=by
 have h1:=Nat.lt_div_mul_add (a:=K) hq
 refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hq).2 ?_)
 nlinarith
theorem VGe_Qval (K m:ℕ) (y:ℤ) :
  VGe p (-2*Nat.log p (2*K+1+m))
   ((K.factorial:ℚ)^2/(2*K+1+m).factorial *
    ((y:ℚ) * ∏ s∈Ioc (K:ℤ) (K+m),((y:ℚ) - s))):=by
 set k:=2*K+1+m with hk
 rw [prod_Ioc_sub]
 set a:=y - (K+m) - 1
 set b:=y - K - 1
 by_cases hz:(y:ℚ) * ∏ i∈Ioc a b,(i:ℚ)=0
 ·rw [hz,mul_zero]; exact VGe_zero _
 have hy:y≠0:=fun h => hz (by rw [h]; simp)
 have h0:(0:ℤ) ∉ Ioc a b:=fun h =>
  hz (mul_eq_zero_of_right _ (prod_eq_zero h (by simp)))
 have h0':(0:ℤ) ∉ Ioc (y - 1) y:=by simp only [mem_Ioc]; omega
 refine VGe_of_padicValRat fun _ => ?_
 set B:=y.natAbs+k+1
 have hpB:B < p^B:=Nat.lt_pow_self hp.out.one_lt
 have hBi : ∀ i∈Ioc a b,i.natAbs < p^B:=fun i hi => by
  have:=mem_Ioc.1 hi; omega
 have hBy : ∀ i∈Ioc (y - 1) y,i.natAbs < p^B:=fun i hi => by
  have:=mem_Ioc.1 hi; omega
 have hlogK:Nat.log p K < B:=(Nat.log_le_self p K).trans_lt (by omega)
 have hlogk:Nat.log p k < B:=(Nat.log_le_self p k).trans_lt (by omega)
 have hyprod:(y:ℚ) = ∏ i∈Ioc (y - 1) y,(i:ℚ):=by
  rw [show Ioc (y - 1) y={y} by ext i; simp only [mem_Ioc,mem_singleton]; omega]; simp
 have hKf:(K.factorial:ℚ)≠0:=by positivity
 have hkf:(k.factorial:ℚ)≠0:=by positivity
 have hprod : ∏ i∈Ioc a b,(i:ℚ)≠0:=right_ne_zero_of_mul hz
 rw [padicValRat.mul (div_ne_zero (pow_ne_zero 2 hKf) hkf) hz,padicValRat.div
  (pow_ne_zero 2 hKf) hkf,padicValRat.pow _,padicValRat.mul (by exact_mod_cast hy) hprod,
  hyprod,padicValRat_factorial K hlogK,padicValRat_factorial k hlogk,
  padicValRat_prod_Ioc h0' hBy,padicValRat_prod_Ioc h0 hBi]
 have key : ∑ j∈Ico 1 B,(2*((K/p^j:ℕ):ℤ) - ((k/p^j:ℕ):ℤ) +
   (mcnt (y - 1) y (p^j)+mcnt a b (p^j):ℤ)) =
   (2:ℕ) * ∑ j∈Ico 1 B,((K/p^j:ℕ):ℤ) - ∑ j∈Ico 1 B,((k/p^j:ℕ):ℤ) +
    (∑ j∈Ico 1 B,(mcnt (y - 1) y (p^j):ℤ) + ∑ j∈Ico 1 B,(mcnt a b (p^j):ℤ)):=by
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,mul_sum]; push_cast; rfl
 rw [← key]
 refine sum_ge_of_levels (by omega) hlogk 2 _ fun j _ => ?_
 have hq:0 < p^j:=pow_pos hp.out.pos j
 split_ifs with hjk
 ·
  have hw:=mcnt_ge a k hq
  rw [show a+(k:ℤ)=y+K by omega] at hw
  have e1:=mcnt_add (show a ≤ b by omega) (show b ≤ y+K by omega) (p^j)
  have e2:=mcnt_add (show b ≤ y - 1 by omega) (show y - 1 ≤ y+K by omega) (p^j)
  have e3:=mcnt_add (show y - 1 ≤ y by omega) (show y ≤ y+K by omega) (p^j)
  have u1:=mcnt_le b K hq
  rw [show b+(K:ℤ)=y - 1 by omega] at u1
  have u2:=mcnt_le y K hq
  have v:=add_pred_div_le K (p^j) hq
  generalize K/p^j=u at *
  generalize k/p^j=w at *
  generalize (K+p^j - 1)/p^j=z at *
  omega
 ·have:k/p^j=0:=Nat.div_eq_of_lt (by omega)
  rw [this]
  generalize K/p^j=u at *
  omega
noncomputable def RK (K:ℕ):Finset ℤ:=(Icc (-(K:ℤ)) K).erase 0
theorem poleSet_Icc (K:ℕ):poleSet (Icc 1 K)=RK K:=by
 ext r
 simp only [poleSet,RK,mem_union,mem_image,mem_Icc,mem_erase]
 constructor
 ·rintro (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> omega
 ·intro h
  rcases le_or_gt 0 r with hr | hr
  ·exact Or.inl ⟨r.toNat,by omega,by omega⟩
  ·exact Or.inr ⟨(-r).toNat,by omega,by omega⟩
theorem VGe_resid_factor {K:ℕ} {r:ℤ} (hr:r∈RK K) :
  VGe p (-Nat.log p (2*K)) ((K.factorial:ℚ)^2 / ∏ s∈(RK K).erase r,((r:ℚ) - s)):=by
 have hr':=mem_erase.1 hr
 have hr0:r≠0:=hr'.1
 have hrI:=mem_Icc.1 hr'.2
 have hK:1 ≤ K:=by omega
 have hmul:(r:ℚ) * ∏ s∈(RK K).erase r,((r:ℚ) - s) =
   ∏ i∈(Ioc (r - K - 1) (r+K)).erase 0,(i:ℚ):=by
  have h0mem:(0:ℤ)∈(Icc (-(K:ℤ)) K).erase r:=mem_erase.2 ⟨hr0.symm,by simp⟩
  have:=mul_prod_erase _ (fun s:ℤ => (r:ℚ) - s) h0mem
  simp only [Int.cast_zero,sub_zero] at this
  rw [RK,erase_right_comm,this]
  refine prod_nbij' (fun s => r - s) (fun i => r - i) ?_ ?_ ?_ ?_ ?_
  ·intro s hs; simp only [mem_erase,mem_Icc,mem_Ioc] at hs ⊢; omega
  ·intro s hs; simp only [mem_erase,mem_Icc,mem_Ioc] at hs ⊢; omega
  ·intro s _; simp
  ·intro s _; simp
  ·intro s _; push_cast; ring
 have hne : ∏ i∈(Ioc (r - K - 1) (r+K)).erase 0,(i:ℚ)≠0 :=
  prod_ne_zero_iff.2 fun i hi => by exact_mod_cast (mem_erase.1 hi).1
 have hrq:(r:ℚ)≠0:=by exact_mod_cast hr0
 have hKf:(K.factorial:ℚ)≠0:=by positivity
 have heq:(K.factorial:ℚ)^2 / ∏ s∈(RK K).erase r,((r:ℚ) - s) =
   (r:ℚ)*(K.factorial:ℚ)^2 / ∏ i∈(Ioc (r - K - 1) (r+K)).erase 0,(i:ℚ):=by
  rw [← hmul,mul_div_mul_left _ _ hrq]
 rw [heq]
 refine VGe_of_padicValRat fun _ => ?_
 set B:=2*K+r.natAbs+1
 have hpB:B < p^B:=Nat.lt_pow_self hp.out.one_lt
 have hlogK:Nat.log p K < B:=(Nat.log_le_self p K).trans_lt (by omega)
 have hlog2K:Nat.log p (2*K) < B:=(Nat.log_le_self p _).trans_lt (by omega)
 have hBi : ∀ i∈(Ioc (r - K - 1) (r+K)).erase 0,i.natAbs < p^B:=fun i hi => by
  have:=mem_Ioc.1 (mem_of_mem_erase hi); omega
 rw [padicValRat.div (mul_ne_zero hrq (pow_ne_zero 2 hKf)) hne,
  padicValRat.mul hrq (pow_ne_zero 2 hKf),padicValRat.pow _,
  padicValRat_factorial K hlogK]
 have hP:=padicValRat_prod_int (p:=p) _ id (fun i hi => (mem_erase.1 hi).1) hBi
 simp only [id] at hP
 rw [hP]
 have hr_nonneg:(0:ℤ) ≤ padicValRat p (r:ℚ):=by
  rw [padicValRat.of_int]; exact Nat.cast_nonneg _
 have hcnt : ∀ j∈Ico 1 B,(#{i∈(Ioc (r - K - 1) (r+K)).erase 0 | (p:ℤ)^j ∣ i}:ℤ)
   ≤ 2*((K/p^j:ℕ):ℤ)+(if p^j≤2*K then 1 else 0):=by
  intro j _
  have hq:0 < p^j:=pow_pos hp.out.pos j
  rw [filter_erase,card_erase_of_mem (mem_filter.2 ⟨by simp only [mem_Ioc]; omega,by simp⟩)]
  have hc:=mcnt_le (r - K - 1) (2*K+1) hq
  rw [show r - K - 1+((2*K+1:ℕ):ℤ)=r+K by push_cast; ring,
   show 2*K+1+p^j - 1=2*K+p^j by omega,Nat.add_div_right _ hq] at hc
  have hc' : #{i∈Ioc (r - K - 1) (r+K) | (p:ℤ)^j ∣ i} =
    mcnt (r - K - 1) (r+K) (p^j):=by
   simp [mcnt]
  have hpos:1 ≤ mcnt (r - K - 1) (r+K) (p^j):=by
   rw [← hc']; exact card_pos.2 ⟨0,mem_filter.2 ⟨by simp only [mem_Ioc]; omega,by simp⟩⟩
  rw [hc',Nat.cast_sub hpos]
  split_ifs with hj
  ·have:=two_mul_div_le K (p^j) hq
   generalize K/p^j=u at *
   generalize 2*K/p^j=w at *
   omega
  ·have:2*K/p^j=0:=Nat.div_eq_of_lt (by omega)
   generalize K/p^j=u at *
   omega
 have hsum:=sum_le_sum hcnt
 rw [sum_add_distrib,← mul_sum,sum_ite,sum_const_zero,add_zero,sum_const,
  card_pow_le (by omega) hlog2K] at hsum
 simp only [nsmul_eq_mul,mul_one] at hsum
 push_cast at hsum ⊢
 linarith
theorem card_RK (K:ℕ):(RK K).card=2*K:=by
 rw [RK,card_erase_of_mem (by simp),Int.card_Icc]; omega
theorem descPochhammer_comp_add (K:ℚ) (k:ℕ) :
  (descPochhammer ℚ k).comp (X+C K) = ∏ j∈range k,(X - C ((j:ℚ) - K)):=by
 induction k with
 | zero => simp
 | succ k ih =>
  rw [descPochhammer_succ_right,mul_comp,ih,prod_range_succ,sub_comp,X_comp,
   ← C_eq_natCast,C_comp,C_sub]
  ring
theorem binomP_comp_eq (K m:ℕ) :
  C ((K.factorial:ℚ)^2)*(binomP (2*K+1+m)).comp (X+C (K:ℚ)) =
   poleProd (RK K)*(C ((K.factorial:ℚ)^2/(2*K+1+m).factorial) *
    poleProd (insert 0 (Ioc (K:ℤ) (K+m)))):=by
 set k:=2*K+1+m
 have himg:(range k).image (fun j:ℕ => (j:ℤ) - K) =
   RK K ∪ insert 0 (Ioc (K:ℤ) (K+m)):=by
  ext r
  simp only [mem_image,mem_range,RK,mem_union,mem_erase,mem_Icc,mem_insert,mem_Ioc]
  constructor
  ·rintro ⟨j,hj,rfl⟩; omega
  ·intro h; exact ⟨(r+K).toNat,by omega,by omega⟩
 have hdisj:Disjoint (RK K) (insert 0 (Ioc (K:ℤ) (K+m))):=by
  rw [disjoint_left]
  intro r hr hr'
  simp only [RK,mem_erase,mem_Icc,mem_insert,mem_Ioc] at hr hr'
  omega
 have hprod:poleProd (RK K)*poleProd (insert 0 (Ioc (K:ℤ) (K+m))) =
   (descPochhammer ℚ k).comp (X+C (K:ℚ)):=by
  rw [descPochhammer_comp_add,poleProd,poleProd,← prod_union hdisj,← himg,
   prod_image fun a _ b _ h => by simpa using h]
  push_cast; rfl
 rw [binomP,mul_comp,C_comp,← hprod,div_eq_mul_inv,C_mul]
 ring
theorem eval_Qk (K m:ℕ) (y:ℚ) :
  (C ((K.factorial:ℚ)^2/(2*K+1+m).factorial) *
    poleProd (insert 0 (Ioc (K:ℤ) (K+m)))).eval y =
   (K.factorial:ℚ)^2/(2*K+1+m).factorial *
    (y * ∏ s∈Ioc (K:ℤ) (K+m),(y - s)):=by
 rw [eval_mul,eval_C,poleProd,prod_insert (by simp),eval_mul,eval_prod]
 simp
theorem natDegree_Qk (K m:ℕ) :
  (C ((K.factorial:ℚ)^2/(2*K+1+m).factorial) *
    poleProd (insert 0 (Ioc (K:ℤ) (K+m)))).natDegree ≤ m+1:=by
 refine (natDegree_C_mul_le _ _).trans ?_
 rw [natDegree_poleProd,card_insert_of_notMem (by simp),Int.card_Ioc]
 omega
theorem dd_le_of_mem_RK {K:ℕ} {r:ℤ} (hr:r∈RK K):dd r ≤ K:=by
 simp only [RK,mem_erase,mem_Icc] at hr
 rcases le_or_gt 0 r with h | h
 ·have:=dd_of_nonneg h; omega
 ·have:=dd_of_neg h; omega
theorem lemma33_binom {K:ℕ} (hK:1 ≤ K) {k:ℕ} (hk:k<5*K) :
  PolyVGe p (-6*Nat.log p (5*K))
   (tauR (RK K) (C ((K.factorial:ℚ)^2)*(binomP k).comp (X+C (K:ℚ)))):=by
 set N:=C ((K.factorial:ℚ)^2)*(binomP k).comp (X+C (K:ℚ))
 have hlog1:Nat.log p (2*K) ≤ Nat.log p (5*K):=Nat.log_mono_right (by omega)
 have hlog2:Nat.log p K ≤ Nat.log p (5*K):=Nat.log_mono_right (by omega)
 have hres : ∀ r∈RK K,VGe p (-Nat.log p (2*K)) (resid (RK K) N r):=by
  intro r hr
  have heval:N.eval (r:ℚ)=(K.factorial:ℚ)^2*(Ring.choose (r+K) k:ℤ):=by
   rw [eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,
    show (r:ℚ)+K=((r+K:ℤ):ℚ) by push_cast; ring,binomP_eval_int]
  rw [resid,heval,eval_derivative_poleProd hr,poleProd,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  have h:=(VGe_intCast (p:=p) (Ring.choose (r+K) k)).mul (VGe_resid_factor (p:=p) hr)
  rw [zero_add] at h
  convert h using 1
  ring
 refine PolyVGe_tauR ?_ ?_
 ·refine VGe.add ?_ (VGe_sum _ fun r hr => ?_)
  ·rcases Nat.lt_or_ge (2*K) k with hk2 | hk2
   ·obtain ⟨m,rfl⟩ : ∃ m,k=2*K+1+m := ⟨k - (2*K+1),by omega⟩
    rw [show N=_ from binomP_comp_eq K m,
     mul_divByMonic_cancel_left _ (poleProd_monic _)]
    have h:=taup_VGe_of_values (p:=p) (D:=5*K) _
     ((natDegree_Qk K m).trans_lt (by omega)) (A:=2*Nat.log p (2*K+1+m))
     fun n _ => by
      rw [eval_Qk]
      have:=VGe_Qval (p:=p) K m n
      simp only [Int.cast_natCast] at this
      refine this.mono (by omega)
    refine h.mono ?_
    have:Nat.log p (2*K+1+m) ≤ Nat.log p (5*K):=Nat.log_mono_right (by omega)
    omega
   ·have hdeg:(N /ₘ poleProd (RK K)).natDegree=0:=by
     rw [natDegree_divByMonic _ (poleProd_monic _),natDegree_poleProd,card_RK]
     have:N.natDegree ≤ k:=by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
      rw [natDegree_binomP]
      have:(X+C (K:ℚ)).natDegree≤1:=by
       rw [natDegree_X_add_C]
      nlinarith
     omega
    rw [eq_C_of_natDegree_eq_zero hdeg,taup_C]
    exact VGe_zero _
  ·refine ((hres r hr).mul (VGe_H5 (p:=p) (dd_le_of_mem_RK hr))).mono ?_
   omega
 ·exact VGe_sum _ fun r hr => (hres r hr).mono (by omega)
theorem lemma33 {K:ℕ} (hK:1 ≤ K) (A:ℚ[X]) (hA:A.natDegree<5*K)
  (hval : ∀ y:ℤ,VGe p 0 (A.eval (y:ℚ))) :
  PolyVGe p (-6*Nat.log p (5*K)) (tauR (RK K) (C ((K.factorial:ℚ)^2)*A)):=by
 set A':=A.comp (X - C (K:ℚ))
 have hA':A'.natDegree<5*K:=by
  refine (natDegree_comp_le).trans_lt ?_
  rw [natDegree_X_sub_C,mul_one]; exact hA
 have hA'':A=A'.comp (X+C (K:ℚ)):=by
  rw [comp_assoc]; simp
 have hnewton:=newton A' hA'
 rw [hA'',hnewton,Polynomial.sum_comp,mul_sum,tauR_sum]
 refine PolyVGe_sum _ fun k hk => ?_
 rw [mul_comp,C_comp,mul_left_comm,tauR_C_mul]
 refine (PolyVGe.C_mul (w:=0) ?_ (lemma33_binom hK (mem_range.1 hk))).mono (by simp)
 rw [fdiff_eq_sum]
 refine VGe_sum _ fun i _ => ?_
 have:=(VGe_intCast (p:=p) ((-1:ℤ)^(k - i)*k.choose i)).mul
  (hval ((i:ℤ) - K))
 simp only [A',eval_comp,eval_sub,eval_X,eval_C]
 push_cast at this ⊢
 simpa using this
end Zeta5
end

-- BigPrimes
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [Fact p.Prime]
theorem PolyVGe.pow {w:ℤ} {P:ℚ[X]} (hP:PolyVGe p w P) (k:ℕ) :
  PolyVGe p (k*w) (P^k):=by
 induction k with
 | zero =>
  simpa using PolyVGe_C (p:=p) (VGe_one (p:=p))
 | succ k ih => rw [pow_succ]; exact (ih.mul hP).mono (by push_cast; ring_nf; rfl)
theorem PolyVGe_comp {A B:ℚ[X]} (hA:PolyVGe p 0 A) (hB:PolyVGe p 0 B) :
  PolyVGe p 0 (A.comp B):=by
 rw [comp_eq_sum_left,Polynomial.sum]
 refine PolyVGe_sum _ fun e _ => ?_
 simpa using PolyVGe.C_mul (hA e) (hB.pow e)
theorem PolyVGe_D (m:ℕ):PolyVGe p 0 (D m):=by
 have:=PolyVGe_prod (p:=p) (Icc 1 m) (w:=fun _ => 0)
  (f:=fun j:ℕ => X+C ((j:ℚ)^2)) fun j _ =>
   PolyVGe_X.add (PolyVGe_C (by
    have:=VGe_natCast (p:=p) (j^2); push_cast at this; exact this))
 simpa [D,poleDen] using this
theorem PolyVGe_pull (S:Finset ℕ) {A:ℚ[X]} (hA:PolyVGe p 0 A):PolyVGe p 0 (pull S A):=by
 rw [pull]
 have h1:PolyVGe p 0 (C ((-1:ℚ)^S.card)):=PolyVGe_C (by
  simpa using VGe_intCast (p:=p) ((-1)^S.card))
 have h2:=(PolyVGe_X (p:=p)).pow 5
 have h3:=PolyVGe_comp hA ((PolyVGe_X (p:=p)).pow 2).neg
 simpa using (h1.mul h2).mul h3
theorem big_bound' {n:ℕ} (hp:K n < p):PolyVGe p 0 (Δ n):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·have:dim 0=0:=rfl
  rw [Δ]
  have h0:(G 0).det=1:=by
   rw [Matrix.det_eq_one_of_card_eq_zero]; simp [this]
  rw [h0]
  simpa using PolyVGe_C (p:=p) VGe_one
 have hp5:5 ≤ p:=by simp only [K] at hp; omega
 have hG : ∀ i j:Fin (dim n),PolyVGe p 0 (G n i j):=by
  intro i j
  simp only [G,Matrix.of_apply]
  rw [muX_eq_tauR _ _ (by simp),poleSet_Icc]
  have hN:PolyVGe p 0 (D (N n)^6*X^((i:ℕ)+j)):=by
   simpa using ((PolyVGe_D (p:=p) (N n)).pow 6).mul ((PolyVGe_X (p:=p)).pow _)
  refine PolyVGe_tauR_small hp5 (fun r hr => ?_) (PolyVGe_pull _ hN) ?_
  ·simp only [RK,mem_erase,mem_Icc] at hr; omega
  ·rw [natDegree_divByMonic _ (poleProd_monic _),natDegree_poleProd,card_RK]
   have hA:(D (N n)^6*X^((i:ℕ)+j)).natDegree≤6*N n+(i+j):=by
    refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_X_pow_le _))
    refine natDegree_pow_le.trans ?_
    rw [natDegree_D]
   have hpull:(pull (Icc 1 (K n)) (D (N n)^6*X^((i:ℕ)+j))).natDegree ≤
     5+2*(6*N n+(i+j)):=by
    rw [pull]
    refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans ?_) ?_)
    ·simp
    ·refine natDegree_comp_le.trans ?_
     have:(-X^2:ℚ[X]).natDegree=2:=by simp
     rw [this]; nlinarith
   have hi:=i.2; have hj:=j.2
   simp only [dim,N,K] at hpull hi hj hp ⊢
   omega
 have:=PolyVGe_det (G n) (fun _ => 0) (fun _ _ => 0) (fun _ _ => by simp) hG
 simpa [Δ] using this
end Zeta5
end

-- SqClass
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
def kap (c:ℕ):ℕ:=if c=0 then 2 else 1
theorem prime_dvd_sq_sub_sq_iff {x y:ℤ} :
  (p:ℤ) ∣ x^2 - y^2↔(p:ℤ) ∣ x - y ∨ (p:ℤ) ∣ x+y:=by
 rw [sq_sub_sq,mul_comm]
 exact (Nat.prime_iff_prime_int.mp hp.out).dvd_mul
theorem sq_class_unique {c c':ℕ} (hc:c≤(p - 1)/2) (hc':c'≤(p - 1)/2)
  (h:(p:ℤ) ∣ (c:ℤ)^2 - (c':ℤ)^2):c=c':=by
 have hp1:=hp.out.two_le
 rcases prime_dvd_sq_sub_sq_iff.1 h with h | h
 ·obtain ⟨k,hk⟩ := h
  have:k=0:=by
   by_contra hk0
   have:(p:ℤ) ≤ |(p:ℤ)*k| := by
    rw [abs_mul,abs_of_pos (by omega:(0:ℤ) < p)]
    exact le_mul_of_one_le_right (by omega) (Int.one_le_abs hk0)
   rw [← hk] at this
   have:=abs_sub_lt_iff.2 ⟨(by omega:(c:ℤ) - c' < p),(by omega:(c':ℤ) - c < p)⟩
   omega
  subst this; simp at hk; omega
 ·obtain ⟨k,hk⟩ := h
  have:k=0:=by
   by_contra hk0
   have h1:(c:ℤ)+c' < p:=by omega
   have h2:(0:ℤ) ≤ c+c':=by omega
   rcases lt_or_gt_of_ne hk0 with hk' | hk'
   ·nlinarith
   ·nlinarith
  subst this; simp at hk; omega
theorem two_mul_sub_one_div_two (hp2:p≠2):2*((p - 1)/2)=p - 1:=by
 have:=hp.out.mod_two_eq_one_iff_ne_two.2 hp2; omega
theorem exists_sq_class (hp2:p≠2) (y:ℤ) :
  ∃ c:ℕ,c≤(p - 1)/2∧(p:ℤ) ∣ y^2 - (c:ℤ)^2:=by
 have hp0:(0:ℤ) < p:=by exact_mod_cast hp.out.pos
 have hodd:p % 2=1:=by
  rcases hp.out.eq_two_or_odd with h | h
  ·exact absurd h hp2
  ·exact h
 set r:=y % p
 have hr0:0 ≤ r:=Int.emod_nonneg _ hp0.ne'
 have hrp:r < p:=Int.emod_lt_of_pos _ hp0
 have hyr:(p:ℤ) ∣ y - r:=Int.dvd_self_sub_emod
 rcases le_or_gt r ((p - 1)/2:ℕ) with h | h
 ·refine ⟨r.toNat,by omega,prime_dvd_sq_sub_sq_iff.2 (Or.inl ?_)⟩
  rwa [Int.toNat_of_nonneg hr0]
 ·refine ⟨(p - r).toNat,by omega,prime_dvd_sq_sub_sq_iff.2 (Or.inr ?_)⟩
  rw [Int.toNat_of_nonneg (by omega)]
  have:y+(p - r)=(y - r)+p:=by ring
  rw [this]
  exact dvd_add hyr (dvd_refl _)
theorem ell_mem_iff (a j:ℕ) :
  (j ≡ a [MOD p] ∨ j+a ≡ 0 [MOD p])↔(p:ℤ) ∣ (j:ℤ)^2 - (a:ℤ)^2:=by
 rw [prime_dvd_sq_sub_sq_iff,Nat.modEq_iff_dvd,Nat.modEq_zero_iff_dvd,← dvd_neg,neg_sub]
 constructor
 ·rintro (h | h)
  ·exact Or.inl h
  ·exact Or.inr (by exact_mod_cast h)
 ·rintro (h | h)
  ·exact Or.inl h
  ·exact Or.inr (by exact_mod_cast h)
theorem ell_eq (A c:ℕ) :
  Inner.ell p A c = #((Icc 1 A).filter fun j:ℕ => (p:ℤ) ∣ (j:ℤ)^2 - (c:ℤ)^2):=by
 unfold Inner.ell
 exact congrArg Finset.card (filter_congr fun j _ => ell_mem_iff (p:=p) c j)
omit hp in
theorem dvd_sq_sub_of_class {y:ℤ} {c:ℕ} (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) (x:ℤ) :
  (p:ℤ) ∣ x^2 - (c:ℤ)^2↔(p:ℤ) ∣ x^2 - y^2:=by
 constructor
 ·intro h; have:=dvd_sub h hc; rwa [show x^2 - (c:ℤ)^2 - (y^2 - (c:ℤ)^2) =
   x^2 - y^2 by ring] at this
 ·intro h; have:=dvd_add h hc; rwa [show x^2 - y^2+(y^2 - (c:ℤ)^2) =
   x^2 - (c:ℤ)^2 by ring] at this
theorem dvd_of_class_zero {y:ℤ} (hc:(p:ℤ) ∣ y^2 - ((0:ℕ):ℤ)^2):(p:ℤ) ∣ y:=by
 have:(p:ℤ) ∣ y^2:=by simpa using hc
 exact (Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow this
theorem VGe_sq_sub_sq {y:ℤ} {c:ℕ} (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) {x:ℤ}
  (hx:(p:ℤ) ∣ x^2 - (c:ℤ)^2):VGe p (kap c) (((x^2 - y^2:ℤ)):ℚ):=by
 unfold kap
 split_ifs with h0
 ·subst h0
  have hy:=dvd_of_class_zero hc
  have hx':=dvd_of_class_zero hx
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨b,rfl⟩ := hx'
  have:(((p:ℤ)*b)^2 - ((p:ℤ)*a)^2:ℤ)=(p:ℤ)^2*(b^2 - a^2):=by ring
  rw [this]
  have:=(VGe_p_pow (p:=p) 2).mul (VGe_intCast (p:=p) (b^2 - a^2))
  push_cast at this ⊢
  simpa [zpow_ofNat] using this
 ·exact VGe_of_dvd_int ((dvd_sq_sub_of_class hc x).1 hx)
theorem card_RK_dvd (hp2:p≠2) {K:ℕ} {y:ℤ} {c:ℕ} (hcm:c≤(p - 1)/2)
  (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) :
  #{s∈RK K | (p:ℤ) ∣ y - s}=kap c*Inner.ell p K c:=by
 classical
 have hsplit:{s∈RK K | (p:ℤ) ∣ y - s} =
   ((Icc 1 K).filter (fun j:ℕ => (p:ℤ) ∣ y - (j:ℤ))).image (fun j:ℕ => (j:ℤ)) ∪
    ((Icc 1 K).filter (fun j:ℕ => (p:ℤ) ∣ y+(j:ℤ))).image (fun j:ℕ => -(j:ℤ)):=by
  ext s
  simp only [mem_filter,RK,mem_erase,mem_Icc,mem_union,mem_image]
  constructor
  ·rintro ⟨⟨hs0,hs1,hs2⟩,hd⟩
   rcases le_or_gt 0 s with h | h
   ·exact Or.inl ⟨s.toNat, ⟨⟨by omega,by omega⟩,by rwa [Int.toNat_of_nonneg h]⟩,
     Int.toNat_of_nonneg h⟩
   ·exact Or.inr ⟨(-s).toNat, ⟨⟨by omega,by omega⟩,by
     rwa [Int.toNat_of_nonneg (by omega),show y + -s=y - s by ring]⟩,by omega⟩
  ·rintro (⟨j, ⟨⟨h1,h2⟩,hd⟩,rfl⟩ | ⟨j, ⟨⟨h1,h2⟩,hd⟩,rfl⟩)
   ·exact ⟨⟨by omega,by omega,by omega⟩,hd⟩
   ·exact ⟨⟨by omega,by omega,by omega⟩,by rwa [show y - -(j:ℤ)=y+j by ring]⟩
 have hdisj:Disjoint
   (((Icc 1 K).filter (fun j:ℕ => (p:ℤ) ∣ y - (j:ℤ))).image (fun j:ℕ => (j:ℤ)))
   (((Icc 1 K).filter (fun j:ℕ => (p:ℤ) ∣ y+(j:ℤ))).image (fun j:ℕ => -(j:ℤ))):=by
  rw [disjoint_left]
  intro s h1 h2
  simp only [mem_image,mem_filter,mem_Icc] at h1 h2
  obtain ⟨i, ⟨⟨hi,_⟩,_⟩,rfl⟩ := h1
  obtain ⟨j, ⟨⟨hj,_⟩,_⟩,hij⟩ := h2
  omega
 rw [hsplit,card_union_of_disjoint hdisj,card_image_of_injective _ Nat.cast_injective,
  card_image_of_injective _ (fun a b h => by simpa using h),ell_eq]
 unfold kap
 split_ifs with h0
 ·subst h0
  have hy:=dvd_of_class_zero hc
  have e1 : ∀ j:ℕ,(p:ℤ) ∣ y - j↔(p:ℤ) ∣ (j:ℤ)^2 - ((0:ℕ):ℤ)^2:=by
   intro j
   rw [show (j:ℤ)^2 - ((0:ℕ):ℤ)^2=j*j by push_cast; ring]
   constructor
   ·intro h; exact Dvd.dvd.mul_right (by simpa using dvd_sub hy h) _
   ·intro h
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.1 h with h | h <;>
     exact dvd_sub hy h
  have e2 : ∀ j:ℕ,(p:ℤ) ∣ y+j↔(p:ℤ) ∣ (j:ℤ)^2 - ((0:ℕ):ℤ)^2:=by
   intro j
   rw [← e1]
   constructor
   ·intro h; have:=dvd_sub (dvd_mul_of_dvd_right hy 2) h
    rw [show 2*y - (y+j)=y - j by ring] at this; exact this
   ·intro h; have:=dvd_sub (dvd_mul_of_dvd_right hy 2) h
    rw [show 2*y - (y - j)=y+j by ring] at this; exact this
  rw [filter_congr fun j _ => e1 j,filter_congr fun j _ => e2 j]
  ring
 ·have hdisj':Disjoint ((Icc 1 K).filter (fun j:ℕ => (p:ℤ) ∣ y - (j:ℤ)))
    ((Icc 1 K).filter (fun j:ℕ => (p:ℤ) ∣ y+(j:ℤ))):=by
   rw [disjoint_filter]
   intro j _ h1 h2
   have h2y:(p:ℤ) ∣ 2*y:=by have:=dvd_add h1 h2; rwa [show y - j+(y+j)=2*y by
    ring] at this
   have hy:(p:ℤ) ∣ y:=by
    rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_mul.1 h2y with h | h
    ·have:=Int.le_of_dvd (by norm_num) h
     have:=hp.out.two_le
     have:p=2:=by omega
     exact absurd this hp2
    ·exact h
   have hc2:(p:ℤ) ∣ (c:ℤ)^2:=by
    have:=dvd_sub (dvd_pow hy (by norm_num:2≠0)) hc
    rwa [show y^2 - (y^2 - (c:ℤ)^2)=(c:ℤ)^2 by ring] at this
   have hc0:=(Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow hc2
   have:=Int.le_of_dvd (by omega) hc0
   omega
  rw [one_mul,← card_union_of_disjoint hdisj',← filter_or]
  congr 1
  refine filter_congr fun j _ => ?_
  rw [dvd_sq_sub_of_class hc,prime_dvd_sq_sub_sq_iff,← dvd_neg,neg_sub]
  constructor
  ·rintro (h | h)
   ·exact Or.inl h
   ·exact Or.inr (by rwa [add_comm])
  ·rintro (h | h)
   ·exact Or.inl h
   ·exact Or.inr (by rwa [add_comm])
end Zeta5
end

-- InnerCount
section
open Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
omit hp in
theorem ell_eq_zero_class (A:ℕ):Inner.ell p A 0=A/p:=by
 rw [Inner.ell,← Nat.Ioc_filter_dvd_card_eq_div]
 congr 1
 ext j
 simp only [mem_filter,mem_Icc,mem_Ioc,add_zero,Nat.modEq_zero_iff_dvd,or_self]
 omega
omit hp in
theorem ell_le_filter_add (A a:ℕ) :
  Inner.ell p A a ≤ #{j∈Icc 1 A | j % p=a % p} + #{j∈Icc 1 A | (j+a) % p=0}:=by
 rw [Inner.ell,filter_or]
 exact card_union_le _ _
theorem card_mod_eq_mul_le {A a:ℕ} (hap:a < p) :
  #{j∈Icc 1 A | j % p=a % p}*p+a ≤ A+p:=by
 have hp0:=hp.out.pos
 rw [Nat.mod_eq_of_lt hap]
 by_cases hA:a ≤ A
 ·have hle : #{j∈Icc 1 A | j % p=a} ≤ #(range ((A - a)/p+1)):=by
   refine card_le_card_of_injOn (fun j => j/p) (fun j hj => ?_) (fun i hi j hj h => ?_)
   ·simp only [mem_coe,mem_filter,mem_Icc] at hj
    simp only [mem_coe,mem_range]
    have:=Nat.div_add_mod j p
    rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le hp0]
    rw [hj.2] at this
    have:=Nat.mul_comm p (j/p)
    omega
   ·simp only [mem_coe,mem_filter,mem_Icc] at hi hj
    have h1:=Nat.div_add_mod i p
    have h2:=Nat.div_add_mod j p
    simp only at h
    rw [hi.2] at h1; rw [hj.2] at h2
    rw [← h1,← h2,h]
  rw [card_range] at hle
  have:=Nat.div_mul_le_self (A - a) p
  have:=Nat.mul_le_mul_right p hle
  rw [add_mul,one_mul] at this
  omega
 ·have : #{j∈Icc 1 A | j % p=a}=0:=by
   rw [card_eq_zero,filter_eq_empty_iff]
   intro j hj h
   have:=Nat.mod_le j p
   simp only [mem_Icc] at hj
   omega
  rw [this]; omega
theorem card_add_mod_mul_le {A a:ℕ} :
  #{j∈Icc 1 A | (j+a) % p=0}*p ≤ A+a:=by
 have hp0:=hp.out.pos
 have hle : #{j∈Icc 1 A | (j+a) % p=0} ≤ #(range ((A+a)/p)):=by
  refine card_le_card_of_injOn (fun j => (j+a)/p - 1) (fun j hj => ?_) (fun i hi j hj h => ?_)
  ·simp only [mem_coe,mem_filter,mem_Icc] at hj
   simp only [mem_coe,mem_range]
   have h1:1≤(j+a)/p:=by
    rw [Nat.le_div_iff_mul_le hp0,one_mul]
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hj.2)
   have h2:(j+a)/p≤(A+a)/p:=Nat.div_le_div_right (by omega)
   omega
  ·simp only [mem_coe,mem_filter,mem_Icc] at hi hj
   have h1:=Nat.div_add_mod (i+a) p
   have h2:=Nat.div_add_mod (j+a) p
   rw [hi.2] at h1; rw [hj.2] at h2
   have hi1:1≤(i+a)/p:=by
    rw [Nat.le_div_iff_mul_le hp0,one_mul]
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hi.2)
   have hj1:1≤(j+a)/p:=by
    rw [Nat.le_div_iff_mul_le hp0,one_mul]
    exact Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hj.2)
   simp only at h
   have:(i+a)/p=(j+a)/p:=by omega
   have:i+a=j+a:=by rw [← h1,← h2,this]
   omega
 rw [card_range] at hle
 have:=Nat.div_mul_le_self (A+a) p
 have:=Nat.mul_le_mul_right p hle
 omega
theorem ell_mul_le {A a:ℕ} (hap:a < p):Inner.ell p A a*p≤2*A+p:=by
 have h:=ell_le_filter_add (p:=p) A a
 have h1:=card_mod_eq_mul_le (p:=p) (A:=A) hap
 have h2:=card_add_mod_mul_le (p:=p) (A:=A) (a:=a)
 nlinarith
theorem two_mul_div_le_ell {A a:ℕ} (ha:1 ≤ a) (ham:a≤(p - 1)/2) :
  2*(A/p) ≤ Inner.ell p A a:=by
 have hp0:=hp.out.pos
 have hp3:3 ≤ p:=by have:=hp.out.two_le; omega
 set m:=A/p
 have hmA:m*p ≤ A:=Nat.div_mul_le_self A p
 set f:ℕ ⊕ ℕ → ℕ:=fun x => Sum.elim (fun k => a+k*p) (fun k => (k+1)*p - a) x
 have himg:((range m).disjSum (range m)).image f ⊆
   {j∈Icc 1 A | j ≡ a [MOD p] ∨ j+a ≡ 0 [MOD p]}:=by
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.1 hj
  rcases x with k | k
  ·simp only [inl_mem_disjSum,mem_range] at hx
   simp only [f,Sum.elim_inl,mem_filter,mem_Icc]
   refine ⟨⟨by omega, ?_⟩,Or.inl ?_⟩
   ·have:(k+1)*p ≤ m*p:=Nat.mul_le_mul_right _ hx
    rw [add_mul,one_mul] at this
    omega
   ·simp [Nat.ModEq,Nat.add_mul_mod_self_right]
  ·simp only [inr_mem_disjSum,mem_range] at hx
   simp only [f,Sum.elim_inr,mem_filter,mem_Icc]
   have h1:(k+1)*p ≤ m*p:=Nat.mul_le_mul_right _ hx
   have h2:p≤(k+1)*p:=Nat.le_mul_of_pos_left _ (by omega)
   refine ⟨⟨by omega,by omega⟩,Or.inr ?_⟩
   rw [Nat.sub_add_cancel (by omega),Nat.modEq_zero_iff_dvd]
   exact Dvd.intro_left _ rfl
 have hinj:Set.InjOn f ((range m).disjSum (range m):Set (ℕ ⊕ ℕ)):=by
  intro x hx y hy h
  rcases x with k | k <;> rcases y with l | l <;> simp only [f,Sum.elim_inl,Sum.elim_inr] at h
  ·have:k*p=l*p:=by omega
   simp [Nat.eq_of_mul_eq_mul_right hp0 this]
  ·
   exfalso
   have h1:p≤(l+1)*p:=Nat.le_mul_of_pos_left _ (by omega)
   have:(a+k*p+a) % p=0:=by
    rw [h,Nat.sub_add_cancel (by omega)]; simp
   rw [show a+k*p+a=2*a+k*p by ring,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)] at this
   omega
  ·exfalso
   have h1:p≤(k+1)*p:=Nat.le_mul_of_pos_left _ (by omega)
   have:(a+l*p+a) % p=0:=by
    rw [← h,Nat.sub_add_cancel (by omega)]; simp
   rw [show a+l*p+a=2*a+l*p by ring,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)] at this
   omega
  ·have h1:p≤(k+1)*p:=Nat.le_mul_of_pos_left _ (by omega)
   have h2:p≤(l+1)*p:=Nat.le_mul_of_pos_left _ (by omega)
   have:(k+1)*p=(l+1)*p:=by omega
   have:=Nat.eq_of_mul_eq_mul_right hp0 this
   simp; omega
 have:=card_le_card himg
 rw [card_image_of_injOn hinj,card_disjSum,card_range] at this
 rw [Inner.ell]; omega
namespace Inner
section Rank
variable {n:ℕ}
def Prec (ℓ:ℕ → ℕ) (c a:ℕ):Prop:=ℓ a < ℓ c ∨ (ℓ c=ℓ a∧c < a)
omit hp in
theorem rank_lt_rank {c a:ℕ} (hc:c∈classes p) (h:Prec (ell p (K n)) c a) :
  rank p n c < rank p n a:=by
 unfold rank Prec at *
 refine card_lt_card ⟨fun x hx => ?_,fun hsub => ?_⟩
 ·simp only [mem_filter] at hx ⊢
  exact ⟨hx.1,by omega⟩
 ·have:=hsub (mem_filter.2 ⟨hc,h⟩)
  simp only [mem_filter] at this
  omega
omit hp in
theorem rank_injOn:Set.InjOn (rank p n) (classes p):=by
 intro a ha c hc h
 by_contra hne
 have:Prec (ell p (K n)) c a ∨ Prec (ell p (K n)) a c:=by unfold Prec; omega
 rcases this with h' | h'
 ·exact absurd h.symm (rank_lt_rank hc h').ne
 ·exact absurd h (rank_lt_rank ha h').ne
omit hp in
theorem rank_lt_card {a:ℕ} (ha:a∈classes p):rank p n a < #(classes p):=by
 refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
 have:=h ha
 simp only [mem_filter] at this
 omega
omit hp in
theorem image_rank:(classes p).image (rank p n)=range #(classes p):=by
 refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
 ·obtain ⟨a,ha,rfl⟩ := mem_image.1 hk
  exact mem_range.2 (rank_lt_card ha)
 ·rw [card_range,card_image_of_injOn rank_injOn]
omit hp in
theorem card_rank_lt {E:ℕ} (hE:E ≤ #(classes p)) :
  #{a∈classes p | rank p n a < E}=E:=by
 have : #{a∈classes p | rank p n a < E} = #(((classes p).image (rank p n)).filter (· < E)):=by
  rw [filter_image,card_image_of_injOn (rank_injOn.mono (filter_subset _ _))]
 rw [this,image_rank]
 have:(range #(classes p)).filter (· < E)=range E:=by
  ext k; simp only [mem_filter,mem_range]; omega
 rw [this,card_range]
end Rank
end Inner
theorem card_classes_of_mem (hp2:p≠2) (j:ℕ) :
  #{a∈Inner.classes p | j ≡ a [MOD p] ∨ j+a ≡ 0 [MOD p]}=if p ∣ j then 0 else 1:=by
 simp_rw [ell_mem_iff (p:=p)]
 split_ifs with hdvd
 ·rw [card_eq_zero,filter_eq_empty_iff]
  intro a ha h
  have ha':=mem_Icc.1 ha
  have hj2:(p:ℤ) ∣ (j:ℤ)^2:=dvd_pow (by exact_mod_cast hdvd) (by norm_num)
  have:(p:ℤ) ∣ (a:ℤ)^2:=by
   have:=dvd_sub hj2 h; rwa [sub_sub_cancel] at this
  have:=(Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow this
  have:=Int.le_of_dvd (by omega) this
  omega
 ·obtain ⟨c,hcm,hc⟩ := exists_sq_class hp2 (j:ℤ)
  have hc0:c≠0:=by
   rintro rfl
   exact hdvd (by exact_mod_cast dvd_of_class_zero hc)
  rw [card_eq_one]
  refine ⟨c,eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_Icc.2 ⟨by omega,hcm⟩,hc⟩, ?_⟩⟩
  intro a ha
  have ha':=mem_filter.1 ha
  have hmem:=mem_Icc.1 ha'.1
  refine sq_class_unique hmem.2 hcm ?_
  have:=dvd_sub hc ha'.2
  rwa [show (j:ℤ)^2 - (c:ℤ)^2 - ((j:ℤ)^2 - (a:ℤ)^2)=(a:ℤ)^2 - (c:ℤ)^2 by
   ring] at this
theorem sum_ell_classes (hp2:p≠2) (A:ℕ) :
  ∑ a∈Inner.classes p,Inner.ell p A a=A - A/p:=by
 simp only [Inner.ell,card_eq_sum_ones,sum_filter]
 rw [sum_comm]
 have : ∀ j∈Icc 1 A,(∑ a∈Inner.classes p,
   if j ≡ a [MOD p] ∨ j+a ≡ 0 [MOD p] then 1 else 0)=if p ∣ j then 0 else 1:=by
  intro j hj
  rw [← sum_filter,← card_eq_sum_ones,card_classes_of_mem hp2 j]
 rw [sum_congr rfl this,sum_ite,sum_const_zero,zero_add,sum_const,smul_eq_mul,mul_one,
  filter_not,card_sdiff_of_subset (filter_subset _ _),Nat.card_Icc]
 have:=Nat.Ioc_filter_dvd_card_eq_div A p
 have e:Icc 1 A=Ioc 0 A:=by ext; simp; omega
 rw [e,this]
 omega
end Zeta5
end

-- ValueTau
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
theorem VGe_coeff4_binomP_comp {j D:ℕ} (hj:j ≤ D) (y:ℤ) :
  VGe p (-4*Nat.log p D) (((binomP j).comp (X+C (y:ℚ))).coeff 4):=by
 set P:=(binomP j).comp (X+C (y:ℚ))
 have hP:P.natDegree < D+1:=by
  refine (natDegree_comp_le).trans_lt ?_
  rw [natDegree_binomP,natDegree_X_add_C,mul_one]; omega
 rw [newton P hP,finsetSum_coeff]
 refine VGe_sum _ fun k hk => ?_
 rw [coeff_C_mul]
 have hk':k ≤ D:=by have:=mem_range.1 hk; omega
 have h1:VGe p 0 (fdiff P k):=by
  rw [fdiff_eq_sum]
  refine VGe_sum _ fun i _ => ?_
  have hv:P.eval (i:ℚ)=((Ring.choose ((i:ℤ)+y) j:ℤ):ℚ):=by
   rw [eval_comp,eval_add,eval_X,eval_C,show (i:ℚ)+y=(((i:ℤ)+y:ℤ):ℚ) by
    push_cast; ring,binomP_eval_int]
  rw [hv]
  simpa using VGe_intCast (p:=p) ((-1:ℤ)^(k - i)*k.choose i*Ring.choose ((i:ℤ)+y) j)
 have h2:=CoeffBnd_binomP (p:=p) k 4
 have hlog:Nat.log p k ≤ Nat.log p D:=Nat.log_mono_right hk'
 refine (h1.mul h2).mono ?_
 push_cast
 omega
theorem taup_VGe_of_values_shift (Q:ℚ[X]) {D:ℕ} (hD:Q.natDegree < D) (a:ℤ) {A:ℤ}
  (hv : ∀ n:ℕ,n < D → VGe p (-A) (Q.eval ((a+n:ℤ):ℚ))) :
  VGe p (-A - 4*Nat.log p D) (taup Q):=by
 set Q':=Q.comp (X+C (a:ℚ))
 have hQ':Q'.natDegree < D:=by
  refine (natDegree_comp_le).trans_lt ?_
  rw [natDegree_X_add_C,mul_one]; exact hD
 set F:=antidiff Q' - C ((antidiff Q').eval 0) with hF
 have hΔ:F.comp (X+1) - F=Q':=by
  have:=antidiff_spec Q'
  rw [hF,sub_comp,C_comp]; linear_combination this
 have hdeg:F.natDegree < D+1:=by
  have:=natDegree_antidiff_le Q'
  have h2:F.natDegree≤(antidiff Q').natDegree:=by
   rw [hF]; exact (natDegree_sub_le _ _).trans (by simp)
  omega
 have hval : ∀ n:ℕ,F.eval (n:ℚ) = ∑ i∈range n,Q'.eval (i:ℚ):=by
  intro n
  induction n with
  | zero => simp [hF]
  | succ n ih =>
   rw [sum_range_succ,← ih,← hΔ]
   simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one]
   push_cast; ring
 have hFv : ∀ n:ℕ,n ≤ D → VGe p (-A) (F.eval (n:ℚ)):=fun n hn => by
  rw [hval]
  refine VGe_sum _ fun i hi => ?_
  have:=hv i (by have:=mem_range.1 hi; omega)
  simp only [Q',eval_comp,eval_add,eval_X,eval_C]
  push_cast at this
  rwa [add_comm]
 set G:=F.comp (X+C (-(a:ℚ)))
 have hG:G.comp (X+1) - G=Q:=by
  have e1:G.comp (X+1)=(F.comp (X+1)).comp (X+C (-(a:ℚ))):=by
   simp only [G,comp_assoc,add_comp,X_comp,C_comp,one_comp]; ring_nf
  rw [e1,← sub_comp,hΔ]
  simp only [Q',comp_assoc,add_comp,X_comp,C_comp]
  rw [show X+C (-(a:ℚ))+C (a:ℚ)=X by rw [C_neg]; ring,comp_X]
 have hc:G.coeff 4 =
   ∑ j∈range (D+1),fdiff F j*((binomP j).comp (X+C ((-a:ℤ):ℚ))).coeff 4:=by
  conv_lhs => rw [show G=F.comp (X+C (-(a:ℚ))) from rfl,newton F hdeg]
  rw [Polynomial.sum_comp,finsetSum_coeff]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comp,C_comp,coeff_C_mul]
  push_cast; rfl
 rw [← hG,taup_delta,hc]
 refine VGe_sum _ fun j hj => ?_
 have hjD:j ≤ D:=by have:=mem_range.1 hj; omega
 have h1:VGe p (-A) (fdiff F j):=by
  rw [fdiff_eq_sum]
  refine VGe_sum _ fun k hk => ?_
  have:=(VGe_intCast (p:=p) ((-1:ℤ)^(j - k)*j.choose k)).mul
   (hFv k (by have:=mem_range.1 hk; omega))
  simpa using this
 have h2:=VGe_coeff4_binomP_comp (p:=p) hjD (-a)
 refine (h1.mul h2).mono ?_
 omega
theorem eval_divByMonic_poleProd {R:Finset ℤ} (N:ℚ[X]) {y:ℚ}
  (hy:(poleProd R).eval y≠0) :
  (N /ₘ poleProd R).eval y =
   N.eval y/(poleProd R).eval y - ∑ r∈R,resid R N r*(y - r)⁻¹:=by
 have h:=congrArg (eval y) (modByMonic_add_div N (poleProd R))
 rw [modByMonic_poleProd,eval_add,eval_finsetSum,eval_mul] at h
 have hrr : ∀ r∈R,(poleProd (R.erase r)).eval y=(poleProd R).eval y*(y - r)⁻¹:=by
  intro r hr
  have hyr:y - r≠0:=by
   intro h0
   rw [poleProd_eq_mul_erase hr,eval_mul] at hy
   simp [h0] at hy
  rw [poleProd_eq_mul_erase hr,eval_mul]
  simp only [eval_sub,eval_X,eval_C]
  field_simp
 have e : ∑ r∈R,resid R N r*(y - r)⁻¹ =
   (∑ r∈R,(C (resid R N r)*poleProd (R.erase r)).eval y)/(poleProd R).eval y:=by
  rw [sum_div]
  refine sum_congr rfl fun r hr => ?_
  rw [eval_mul,eval_C,hrr r hr]; field_simp
 rw [e,← h]
 field_simp
 ring
theorem PolyVGe_tauR_of_values {R:Finset ℤ} {N:ℚ[X]} {E:ℤ} {a:ℤ} {D:ℕ}
  (hD:(N /ₘ poleProd R).natDegree < D) (hlog:Nat.log p D≤1)
  (hres : ∀ r∈R,VGe p (E+5) (resid R N r))
  (hwin : ∀ n:ℕ,n < D → (poleProd R).eval ((a+n:ℤ):ℚ)≠0 ∧
   VGe p (E+4) (N.eval ((a+n:ℤ):ℚ)/(poleProd R).eval ((a+n:ℤ):ℚ)))
  (hsep : ∀ n:ℕ,n < D → ∀ r∈R,VGe p (-1) ((((a+n:ℤ):ℚ) - r)⁻¹))
  (hH : ∀ r∈R,VGe p (-5) (H5 (dd r))) :
  PolyVGe p E (tauR R N):=by
 refine PolyVGe_tauR (VGe.add ?_ (VGe_sum _ fun r hr => ?_)) ?_
 ·have h:=taup_VGe_of_values_shift (p:=p) _ hD a (A := -(E+4)) fun n hn => by
   rw [eval_divByMonic_poleProd N (hwin n hn).1,neg_neg]
   refine (hwin n hn).2.sub (VGe_sum _ fun r hr => ?_)
   exact ((hres r hr).mul (hsep n hn r hr)).mono (by omega)
  refine h.mono ?_
  omega
 ·simpa using (hres r hr).mul (hH r hr)
 ·exact VGe_sum _ fun r hr => (hres r hr).mono (by omega)
end Zeta5
end

-- InnerEntry
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
noncomputable def EpolyZ (p:ℕ) (e:ℕ → ℕ):ℤ[X] :=
 ∏ c∈range ((p - 1)/2+1),(X+C ((c:ℤ)^2))^e c
noncomputable def Epoly (p:ℕ) (e:ℕ → ℕ):ℚ[X]:=(EpolyZ p e).map (Int.castRingHom ℚ)
omit hp in
theorem Epoly_eq (e:ℕ → ℕ) :
  Epoly p e = ∏ c∈range ((p - 1)/2+1),(X+C ((c:ℚ)^2))^e c:=by
 simp [Epoly,EpolyZ,Polynomial.map_prod]
omit hp in
theorem natDegree_Epoly_le (e:ℕ → ℕ) :
  (Epoly p e).natDegree ≤ ∑ c∈range ((p - 1)/2+1),e c:=by
 rw [Epoly_eq]
 refine (natDegree_prod_le _ _).trans (sum_le_sum fun c _ => ?_)
 refine natDegree_pow_le.trans ?_
 rw [natDegree_X_add_C,mul_one]
theorem VGe_eval_D {N:ℕ} {y:ℤ} {c:ℕ} (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) :
  VGe p (kap c*Inner.ell p N c) ((D N).eval (-(y:ℚ)^2)):=by
 rw [D,poleDen,eval_prod,ell_eq]
 have h:=VGe_prod (p:=p) (Icc 1 N)
  (w:=fun j:ℕ => if (p:ℤ) ∣ (j:ℤ)^2 - (c:ℤ)^2 then (kap c:ℤ) else 0)
  (f:=fun j:ℕ => ((((j:ℤ)^2 - y^2:ℤ)):ℚ)) fun j _ => by
   split_ifs with hj
   ·exact VGe_sq_sub_sq hc hj
   ·exact VGe_intCast _
 rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul] at h
 convert h using 1
 ·ring
 ·refine prod_congr rfl fun j _ => ?_
  simp only [eval_add,eval_X,eval_C]; push_cast; ring
theorem VGe_eval_Epoly {y:ℤ} {c:ℕ} (hcm:c≤(p - 1)/2)
  (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) (e:ℕ → ℕ) :
  VGe p (kap c*e c) ((Epoly p e).eval (-(y:ℚ)^2)):=by
 rw [Epoly_eq,eval_prod]
 have h:=VGe_prod (p:=p) (range ((p - 1)/2+1))
  (w:=fun c' => if c'=c then ((kap c*e c:ℕ):ℤ) else 0)
  (f:=fun c' => ((((c':ℤ)^2 - y^2:ℤ)):ℚ)^e c') fun c' hc' => by
   split_ifs with hcc
   ·subst hcc
    have:=(VGe_sq_sub_sq (p:=p) hc (x:=(c':ℤ)) (by simp)).pow (e c')
    push_cast at this ⊢
    simpa [mul_comm] using this
   ·have:=VGe_intCast (p:=p) (((c':ℤ)^2 - y^2)^e c')
    push_cast at this ⊢
    exact this
 rw [sum_ite_eq' _ c] at h
 simp only [mem_range,show c<(p - 1)/2+1 by omega, ↓reduceIte] at h
 convert h using 1
 ·push_cast; ring
 ·refine prod_congr rfl fun c' _ => ?_
  simp only [eval_pow,eval_add,eval_X,eval_C]; push_cast; ring
theorem VGe_pow_five {y:ℤ} {c:ℕ} (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) :
  VGe p (if c=0 then 5 else 0) ((y:ℚ)^5):=by
 split_ifs with h0
 ·subst h0
  have:=(VGe_of_dvd_int (dvd_of_class_zero hc)).pow 5
  simpa using this
 ·have:=VGe_intCast (p:=p) (y^5)
  push_cast at this; exact this
theorem VGe_inv_prod_sub (T:Finset ℤ) (y:ℤ)
  (hsep : ∀ s∈T,y≠s ∧ ¬(p:ℤ)^2 ∣ y - s) :
  VGe p (-(#{s∈T | (p:ℤ) ∣ y - s}:ℤ)) ((∏ s∈T,((y:ℚ) - s))⁻¹):=by
 rw [← prod_inv_distrib]
 have h:=VGe_prod (p:=p) T
  (w:=fun s => if (p:ℤ) ∣ y - s then (-1:ℤ) else 0)
  (f:=fun s => ((y:ℚ) - s)⁻¹) fun s hs => by
   split_ifs with hd
   ·have:=VGe_inv_of_not_sq_dvd (p:=p) (sub_ne_zero.2 (hsep s hs).1) (hsep s hs).2
    push_cast at this; exact this
   ·have:=VGe_inv_int (p:=p) hd
    push_cast at this; exact this
 rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul] at h
 refine h.mono (by ring_nf; rfl)
def Ecl (p Nn Kn:ℕ) (e e':ℕ → ℕ) (c:ℕ):ℤ :=
 (if c=0 then 5 else 0) +
  kap c*((e c+e' c:ℕ)+6*(Inner.ell p Nn c:ℤ) - Inner.ell p Kn c)
theorem eval_pull_entry (Nn Kn:ℕ) (U U':ℚ[X]) (y:ℤ) :
  (pull (Icc 1 Kn) (D Nn^6*U*U')).eval (y:ℚ) =
   (-1)^(Icc 1 Kn).card*(y:ℚ)^5*((D Nn).eval (-(y:ℚ)^2)^6 *
    U.eval (-(y:ℚ)^2)*U'.eval (-(y:ℚ)^2)):=by
 simp [pull,eval_comp]
theorem VGe_eval_pull_entry {Nn Kn:ℕ} (e e':ℕ → ℕ) {y:ℤ} {c:ℕ}
  (hcm:c≤(p - 1)/2) (hc:(p:ℤ) ∣ y^2 - (c:ℤ)^2) :
  VGe p (Ecl p Nn Kn e e' c+kap c*Inner.ell p Kn c)
   ((pull (Icc 1 Kn) (D Nn^6*Epoly p e*Epoly p e')).eval (y:ℚ)):=by
 rw [eval_pull_entry]
 have h1:VGe p 0 ((-1:ℚ)^(Icc 1 Kn).card):=by
  simpa using VGe_intCast (p:=p) ((-1)^(Icc 1 Kn).card)
 have h:=(h1.mul (VGe_pow_five hc)).mul
  ((((VGe_eval_D (N:=Nn) hc).pow 6).mul (VGe_eval_Epoly hcm hc e)).mul
   (VGe_eval_Epoly hcm hc e'))
 refine h.mono (le_of_eq ?_)
 simp only [Ecl]
 push_cast
 ring
variable (p) in
def Close (Kn D:ℕ):Prop:=2*Kn+D < p^2
theorem PolyVGe_entry (hp2:p≠2) {Nn Kn:ℕ} (e e':ℕ → ℕ) {Dw:ℕ}
  (hdeg:(pull (Icc 1 Kn) (D Nn^6*Epoly p e*Epoly p e')).natDegree < Dw+2*Kn)
  (hDw:1 ≤ Dw) (hclose:Close p Kn Dw) {E:ℤ}
  (hE : ∀ c≤(p - 1)/2,E+4 ≤ Ecl p Nn Kn e e' c) :
  PolyVGe p E (muX (D Nn^6*Epoly p e*Epoly p e') (Icc 1 Kn)):=by
 unfold Close at hclose
 rw [muX_eq_tauR _ _ (by simp),poleSet_Icc]
 set Nm:=pull (Icc 1 Kn) (D Nn^6*Epoly p e*Epoly p e')
 have hp0:(0:ℤ) < p:=by exact_mod_cast hp.out.pos
 have hsq : ∀ z:ℤ,z≠0 → z.natAbs < p^2 → ¬(p:ℤ)^2 ∣ z:=by
  intro z hz hlt h
  have:=Int.natAbs_le_of_dvd_ne_zero h hz
  rw [Int.natAbs_pow,Int.natAbs_natCast] at this
  omega
 refine PolyVGe_tauR_of_values (a:=(Kn:ℤ)+1) (D:=Dw) ?_ ?_ ?_ ?_ ?_ ?_
 ·rw [natDegree_divByMonic _ (poleProd_monic _),natDegree_poleProd,card_RK]; omega
 ·have hlt:Dw < p^2:=by omega
  exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) hlt)
 ·
  intro r hr
  obtain ⟨c,hcm,hc⟩ := exists_sq_class hp2 r
  have hRK:=mem_erase.1 hr
  have hrI:=mem_Icc.1 hRK.2
  rw [resid,eval_derivative_poleProd hr,poleProd,eval_prod,div_eq_mul_inv]
  have hden:=VGe_inv_prod_sub (p:=p) ((RK Kn).erase r) r fun s hs => by
   have hs':=mem_erase.1 hs
   have hsI:=mem_Icc.1 (mem_erase.1 hs'.2).2
   exact ⟨Ne.symm hs'.1,hsq _ (sub_ne_zero.2 (Ne.symm hs'.1)) (by omega)⟩
  have hcard : #{s∈(RK Kn).erase r | (p:ℤ) ∣ r - s}=kap c*Inner.ell p Kn c - 1:=by
   rw [filter_erase,card_erase_of_mem (mem_filter.2 ⟨hr,by simp⟩),card_RK_dvd hp2 hcm hc]
  have hpos:1 ≤ kap c*Inner.ell p Kn c:=by
   rw [← card_RK_dvd hp2 hcm hc]; exact card_pos.2 ⟨r,mem_filter.2 ⟨hr,by simp⟩⟩
  rw [hcard] at hden
  have h:=(VGe_eval_pull_entry (p:=p) (Nn:=Nn) (Kn:=Kn) e e' hcm hc).mul hden
  simp only [eval_sub,eval_X,eval_C]
  refine h.mono ?_
  have:=hE c hcm
  push_cast [Nat.cast_sub hpos]
  omega
 ·
  intro t ht
  obtain ⟨c,hcm,hc⟩ := exists_sq_class hp2 ((Kn:ℤ)+1+t)
  have hnot : ∀ s∈RK Kn,((Kn:ℤ)+1+t)≠s:=fun s hs h => by
   have:=mem_Icc.1 (mem_erase.1 hs).2; omega
  have hPi:(poleProd (RK Kn)).eval (((Kn:ℤ)+1+t:ℤ):ℚ) =
    ∏ s∈RK Kn,((((Kn:ℤ)+1+t:ℤ):ℚ) - s):=by
   rw [poleProd,eval_prod]; simp
  refine ⟨?_, ?_⟩
  ·rw [hPi,prod_ne_zero_iff]
   intro s hs h
   rw [sub_eq_zero] at h
   exact hnot s hs (by exact_mod_cast h)
  ·have hden:=VGe_inv_prod_sub (p:=p) (RK Kn) ((Kn:ℤ)+1+t) fun s hs => by
    have hsI:=mem_Icc.1 (mem_erase.1 hs).2
    exact ⟨hnot s hs,hsq _ (sub_ne_zero.2 (hnot s hs)) (by omega)⟩
   rw [card_RK_dvd hp2 hcm hc] at hden
   rw [hPi,div_eq_mul_inv]
   have h:=(VGe_eval_pull_entry (p:=p) (Nn:=Nn) (Kn:=Kn) e e' hcm hc).mul hden
   refine h.mono ?_
   have:=hE c hcm
   push_cast
   omega
 ·intro t ht r hr
  have hrI:=mem_Icc.1 (mem_erase.1 hr).2
  have hne:((Kn:ℤ)+1+t) - r≠0:=by omega
  have:=VGe_inv_of_not_sq_dvd (p:=p) hne (hsq _ hne (by omega))
  push_cast at this ⊢
  exact this
 ·intro r hr
  have hrI:=mem_Icc.1 (mem_erase.1 hr).2
  have hdd:dd r ≤ Kn:=dd_le_of_mem_RK hr
  refine VGe_sum _ fun v hv => ?_
  have hv':=mem_Icc.1 hv
  have hnd : ¬(p:ℤ)^2 ∣ (v:ℤ):=hsq _ (by omega) (by simp; omega)
  have:=(VGe_inv_of_not_sq_dvd (p:=p) (by omega:(v:ℤ)≠0) hnd).pow 5
  push_cast at this
  rw [one_div,← inv_pow]
  exact this.mono (by norm_num)
end Zeta5
end

-- Unimodular
section
open Polynomial Finset
namespace Zeta5
section CRT
variable {F:Type*} [Field F] {ι:Type*} [Fintype ι] [DecidableEq ι]
noncomputable def crtRow (ρ:ι → F) (L:ι → ℕ) (a:ι) (i:ℕ):F[X] :=
 (∏ c∈univ.erase a,(X - C (ρ c))^L c)*(X - C (ρ a))^i
theorem crtRow_linearIndependent (ρ:ι → F) (hρ:Function.Injective ρ) (L:ι → ℕ) :
  LinearIndependent F (fun x:Σ a,Fin (L a) => crtRow ρ L x.1 x.2):=by
 rw [Fintype.linearIndependent_iff]
 intro g hg ⟨a,i⟩
 rw [Fintype.sum_sigma] at hg
 set U := ∏ c∈univ.erase a,(X - C (ρ c))^L c
 set S := ∑ j:Fin (L a),g ⟨a,j⟩ • (X - C (ρ a))^(j:ℕ)
 have hQ : ∀ b,b≠a → ∀ j:Fin (L b),(X - C (ρ a))^L a ∣ crtRow ρ L b j:=by
  intro b hb j
  exact Dvd.dvd.mul_right (dvd_prod_of_mem _ (mem_erase.2 ⟨Ne.symm hb,mem_univ a⟩)) _
 have hsplit:=hg
 rw [← add_sum_erase _ _ (mem_univ a)] at hsplit
 have hdvd:(X - C (ρ a))^L a ∣ U*S:=by
  have e:U*S = ∑ j:Fin (L a),g ⟨a,j⟩ • crtRow ρ L a j:=by
   simp only [S,crtRow,mul_sum,smul_eq_C_mul,U]; refine sum_congr rfl fun j _ => ?_; ring
  rw [e,eq_neg_of_add_eq_zero_left hsplit,dvd_neg]
  refine dvd_sum fun b hb => dvd_sum fun j _ => ?_
  rw [smul_eq_C_mul]
  exact Dvd.dvd.mul_left (hQ b (ne_of_mem_erase hb) j) _
 have hcop:IsCoprime ((X - C (ρ a))^L a) U:=by
  refine IsCoprime.prod_right fun c hc => IsCoprime.pow ?_
  exact isCoprime_X_sub_C_of_isUnit_sub
   (sub_ne_zero.2 (hρ.ne (ne_of_mem_erase hc).symm)).isUnit
 have hS:S=0:=by
  have h:=hcop.dvd_of_dvd_mul_left hdvd
  by_contra hS0
  have hdeg:S.natDegree < L a:=by
   refine (natDegree_sum_le_of_forall_le _ _ (n:=L a - 1) fun j _ => ?_).trans_lt ?_
   ·refine (natDegree_smul_le _ _).trans ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    have:=j.2; omega
   ·have:0 < L a:=Fin.pos i
    omega
  have:=eq_zero_of_dvd_of_natDegree_lt h (by
   rw [natDegree_pow,natDegree_X_sub_C,mul_one]; exact hdeg)
  exact hS0 this
 have hc:S.comp (X+C (ρ a)) = ∑ j:Fin (L a),g ⟨a,j⟩ • X^(j:ℕ):=by
  simp only [S,Polynomial.sum_comp,smul_comp,pow_comp,sub_comp,X_comp,C_comp,
   add_sub_cancel_right]
 have hcomp:=congrArg (fun P => (P.comp (X+C (ρ a))).coeff i) hS
 simp only [hc,zero_comp,coeff_zero,finsetSum_coeff,coeff_smul,coeff_X_pow,
  smul_eq_mul] at hcomp
 rw [sum_eq_single i (fun j _ hj => by simp [Fin.val_ne_of_ne (Ne.symm hj)])
  (fun h => absurd (mem_univ i) h)] at hcomp
 simpa using hcomp
omit [Fintype ι] [DecidableEq ι] in
theorem det_coeff_ne_zero {H:ℕ} (b:Fin H → F[X]) (hb : ∀ k,(b k).natDegree < H)
  (hind:LinearIndependent F b) :
  (Matrix.of fun k l:Fin H => (b k).coeff l).det≠0:=by
 have hmem : ∀ k,b k∈degreeLT F H:=fun k => by
  rw [mem_degreeLT]
  exact (degree_le_natDegree).trans_lt (by exact_mod_cast hb k)
 set b':Fin H → degreeLT F H:=fun k => ⟨b k,hmem k⟩
 have h1:LinearIndependent F b':=by
  refine LinearIndependent.of_comp (degreeLT F H).subtype ?_
  have:(degreeLT F H).subtype ∘ b'=b:=rfl
  rw [this]; exact hind
 have h2:=h1.map' (degreeLTEquiv F H).toLinearMap (degreeLTEquiv F H).ker
 have h3:LinearIndependent F (Matrix.of fun k l:Fin H => (b k).coeff l).row:=by
  convert h2 using 1
  all_goals try with_reducible_and_instances rfl
  ext k l
  rfl
 rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det] at h3
 exact h3.ne_zero
end CRT
variable {p:ℕ} [hp:Fact p.Prime]
theorem rho_inj :
  Function.Injective fun c:Fin ((p - 1)/2+1) => -(((c:ℕ):ZMod p)^2):=by
 intro c c' h
 simp only [neg_inj] at h
 have h':(((c:ℕ):ℤ)^2 - ((c':ℕ):ℤ)^2:ℤ)=(0:ZMod p):=by
  push_cast; rw [h,sub_self]
 rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
 exact Fin.ext (sq_class_unique (Nat.lt_succ_iff.1 c.2) (Nat.lt_succ_iff.1 c'.2) h')
theorem unimodular_of_independent {H:ℕ} (b:Fin H → ℤ[X]) (hb : ∀ k,(b k).natDegree < H)
  (hind:LinearIndependent (ZMod p) fun k => (b k).map (Int.castRingHom (ZMod p))) :
  (coeffMat fun k => (b k).map (Int.castRingHom ℚ)).det≠0 ∧
   VGe p 0 ((coeffMat fun k => (b k).map (Int.castRingHom ℚ)).det⁻¹):=by
 set A:Matrix (Fin H) (Fin H) ℤ:=Matrix.of fun k l => (b k).coeff l
 have hA:coeffMat (fun k => (b k).map (Int.castRingHom ℚ))=A.map (Int.castRingHom ℚ):=by
  ext k l; simp [coeffMat,A]
 have hdet:(coeffMat fun k => (b k).map (Int.castRingHom ℚ)).det=(A.det:ℚ):=by
  rw [hA,← RingHom.mapMatrix_apply,← RingHom.map_det]; simp
 have hmod:((A.det:ℤ):ZMod p)≠0:=by
  have e:((A.det:ℤ):ZMod p) =
    (Matrix.of fun k l:Fin H => ((b k).map (Int.castRingHom (ZMod p))).coeff l).det:=by
   rw [show ((A.det:ℤ):ZMod p)=Int.castRingHom (ZMod p) A.det from rfl,RingHom.map_det]
   congr 1; ext k l; simp [A]
  rw [e]
  exact det_coeff_ne_zero _ (fun k => (natDegree_map_le).trans_lt (hb k)) hind
 have hnd : ¬(p:ℤ) ∣ A.det:=by
  rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] at hmod
 rw [hdet]
 refine ⟨?_,VGe_inv_int hnd⟩
 intro h0
 apply hnd
 rw [show A.det=0 by exact_mod_cast h0]
 exact dvd_zero _
end Zeta5
end

-- InnerRange
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
namespace Inner
section Hyp
variable {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n < p*M) (hp2:3*p ≤ K n)
include hM hK hp1 hp2
theorem hyp_n:1 ≤ n:=by
 simp only [K] at hK; nlinarith
theorem hyp_pM:200*M < p:=by
 by_contra h
 have:p*M≤200*M*M:=Nat.mul_le_mul_right _ (by omega)
 nlinarith
theorem hyp_Mn:M ≤ n:=by
 simp only [K] at hK; nlinarith
theorem hyp_p5:5 ≤ p:=by
 have:=hyp_pM hM hK hp1 hp2; omega
theorem hyp_p2:p≠2:=by
 have:=hyp_pM hM hK hp1 hp2; omega
theorem hyp_m:1≤(p - 1)/2:=by
 have:=hyp_p5 hM hK hp1 hp2; omega
theorem hyp_sq:200*K n < p^2:=by
 have h1:=hyp_pM hM hK hp1 hp2
 have:200*(p*M) ≤ p*p:=by nlinarith
 nlinarith
theorem hyp_mN:N n/p ≤ n:=by
 have:=hyp_p5 hM hK hp1 hp2
 exact (Nat.div_le_div_left (by omega:5 ≤ p) (by omega)).trans (by simp only [N]; omega)
theorem hyp_mK:K n/p < M:=by
 rw [Nat.div_lt_iff_lt_mul (by have:=hyp_p5 hM hK hp1 hp2; omega)]; linarith
end Hyp
section Alloc
abbrev mm (p:ℕ):ℕ:=(p - 1)/2
theorem rhs_eq (n M:ℕ):rhs p n M=mm p*T p n M+E p n M:=by
 rw [T,E]; exact (Int.mul_ediv_add_emod _ _).symm
variable {n M:ℕ}
variable (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n < p*M) (hp2:3*p ≤ K n)
include hM hK hp1 hp2
theorem mm_pos:(0:ℤ) < mm p:=by
 have:=hyp_m hM hK hp1 hp2
 simp only [mm]
 omega
theorem E_nonneg:0 ≤ E p n M:=Int.emod_nonneg _ (mm_pos hM hK hp1 hp2).ne'
theorem E_lt:E p n M < mm p:=Int.emod_lt_of_pos _ (mm_pos hM hK hp1 hp2)
theorem rhs_bound:2*rhs p n M=92*n - 8*M - 20 - 6*(N n/p:ℕ):=by
 simp only [rhs,dim,L0,N]; push_cast; ring
theorem b_le_T {a:ℕ} (ha:a∈classes p):b p n a ≤ T p n M:=by
 have ha':=mem_Icc.1 ha
 have hell:=ell_mul_le (p:=p) (A:=N n) (a:=a) (by omega)
 have htwo:=two_mul_sub_one_div_two (hyp_p2 hM hK hp1 hp2)
 have hmN:=hyp_mN hM hK hp1 hp2
 have hMn:=hyp_Mn hM hK hp1 hp2
 have hn:=hyp_n hM hK hp1 hp2
 have hp5:=hyp_p5 hM hK hp1 hp2
 have hr:=rhs_eq (p:=p) n M
 have hE:=E_lt hM hK hp1 hp2
 have h2r:=rhs_bound hM hK hp1 hp2
 have e1:2*((mm p:ℕ):ℤ)+1=p:=by
  have:2*mm p+1=p:=by simp only [mm]; omega
  exact_mod_cast this
 have hell':((ell p (N n) a:ℕ):ℤ)*p≤2*(3*n:ℤ)+p:=by
  have:((ell p (N n) a*p:ℕ):ℤ)≤((2*N n+p:ℕ):ℤ):=by exact_mod_cast hell
  have hN:((N n:ℕ):ℤ)=3*n:=by simp [N]
  push_cast at this; linarith
 have hlZ0:(0:ℤ)≤((ell p (N n) a:ℕ):ℤ):=by positivity
 have hmN':((N n/p:ℕ):ℤ) ≤ n:=by exact_mod_cast hmN
 have hp2':(3*p:ℤ)≤40*n:=by have:=hp2; simp only [K] at this; exact_mod_cast this
 simp only [b]
 generalize ((mm p:ℕ):ℤ)=mZ at *
 generalize ((ell p (N n) a:ℕ):ℤ)=lZ at *
 generalize T p n M=T0 at *
 generalize ((N n/p:ℕ):ℤ)=mN at *
 by_contra hlt
 simp only [not_le] at hlt
 have hmZ0:0 ≤ mZ:=by omega
 have s1:mZ*T0 ≤ mZ*(3*lZ - 1):=mul_le_mul_of_nonneg_left (by omega) hmZ0
 have s3:(2*mZ)*lZ ≤ lZ*p:=by rw [← e1]; nlinarith
 nlinarith
theorem L_nonneg {a:ℕ} (ha:a∈classes p):0 ≤ L p n M a:=by
 have:=b_le_T hM hK hp1 hp2 ha
 simp only [L,eps]; split_ifs <;> omega
theorem T_le:T p n M≤7*M+22:=by
 have htwo:=two_mul_sub_one_div_two (hyp_p2 hM hK hp1 hp2)
 have hMn:=hyp_Mn hM hK hp1 hp2
 have hr:=rhs_eq (p:=p) n M
 have hE:=E_nonneg hM hK hp1 hp2
 have h2r:=rhs_bound hM hK hp1 hp2
 have hmN:(0:ℤ)≤(N n/p:ℕ):=by positivity
 by_contra hlt
 simp only [not_le] at hlt
 have h1:(mm p:ℤ)*(7*M+23) ≤ rhs p n M:=by
  rw [hr]; nlinarith [mm_pos hM hK hp1 hp2]
 have h2:((p:ℤ) - 1)*(7*M+23)≤2*rhs p n M:=by
  have:((p:ℤ) - 1)=2*(mm p:ℤ):=by
   have:((p - 1:ℕ):ℤ)=(p:ℤ) - 1:=by
    have:=hyp_p5 hM hK hp1 hp2; push_cast [Nat.cast_sub (by omega:1 ≤ p)]; ring
   rw [← this,← htwo]; push_cast; ring
  rw [this]; nlinarith
 have hpK:(K n:ℤ) < p*M:=by exact_mod_cast hp1
 simp only [K] at hpK
 push_cast at hpK
 nlinarith
theorem mK_le:2*T p n M+2*(K n/p:ℕ)≤16*M+45:=by
 have h1:=T_le hM hK hp1 hp2
 have h2:=hyp_mK hM hK hp1 hp2
 have:((K n/p:ℕ):ℤ) ≤ M - 1:=by omega
 omega
theorem sum_eps : ∑ a∈classes p,eps p n M a=E p n M:=by
 have hE0:=E_nonneg hM hK hp1 hp2
 have hEm:=E_lt hM hK hp1 hp2
 simp only [eps,sum_boole]
 have hcard : #(classes p)=mm p:=by simp [classes]
 have:{a∈classes p | (rank p n a:ℤ) < E p n M} =
   {a∈classes p | rank p n a<(E p n M).toNat}:=by
  refine filter_congr fun a _ => ?_
  omega
 rw [this,card_rank_lt (by omega)]
 omega
theorem sum_L:L0 M + ∑ a∈classes p,L p n M a=dim n:=by
 have hsum:=sum_ell_classes (p:=p) (hyp_p2 hM hK hp1 hp2) (N n)
 have hcard : #(classes p)=mm p:=by simp [classes]
 simp only [L,b,sum_add_distrib,sum_sub_distrib,sum_const,hcard,nsmul_eq_mul]
 rw [sum_eps hM hK hp1 hp2,← mul_sum]
 have : ∑ a∈classes p,(ell p (N n) a:ℤ)=(N n:ℤ) - (N n/p:ℕ):=by
  rw [← Nat.cast_sum,hsum,Nat.cast_sub (Nat.div_le_self _ _)]
 rw [this]
 have hr:=rhs_eq (p:=p) n M
 simp only [rhs] at hr
 linarith
theorem ell_le_of_eps {a c:ℕ} (_ha:a∈classes p) (hc:c∈classes p)
  (hea:eps p n M a=1) (hec:eps p n M c=0):ell p (K n) c ≤ ell p (K n) a:=by
 by_contra h
 simp only [not_le] at h
 have hlt:rank p n c < rank p n a:=rank_lt_rank hc (Or.inl h)
 simp only [eps] at hea hec
 split_ifs at hea hec with h1 h2
 all_goals omega
theorem ell_le_add_two {a c:ℕ} (ha:a∈classes p) (hc:c∈classes p) :
  ell p (K n) c ≤ ell p (K n) a+2:=by
 have ha':=mem_Icc.1 ha
 have hc':=mem_Icc.1 hc
 have hp5:=hyp_p5 hM hK hp1 hp2
 have h1:=ell_mul_le (p:=p) (A:=K n) (a:=c) (by omega)
 have h2:=two_mul_div_le_ell (p:=p) (A:=K n) ha'.1 ha'.2
 have h3:K n<(K n/p+1)*p:=by
  have:=Nat.lt_div_mul_add (a:=K n) (show 0 < p by omega)
  linarith
 have:ell p (K n) c<2*(K n/p)+3:=by
  by_contra h
  simp only [not_lt] at h
  have:=Nat.mul_le_mul_right p h
  nlinarith
 omega
end Alloc
section Basis
def Lr (p n M c:ℕ):ℕ:=if c=0 then (L0 M).toNat else (L p n M c).toNat
def ex (p n M c i:ℕ):ℕ → ℕ:=fun c' => if c'=c then i else Lr p n M c'
def wt (p n M c i:ℕ):ℤ:=if c=0 then w02 p n M i else w2 p n c i
def halfE (p Nn Kn:ℕ) (e:ℕ → ℕ) (c:ℕ):ℤ :=
 (if c=0 then 1 else -4)+2*kap c*e c+6*kap c*(ell p Nn c:ℤ) -
  kap c*(ell p Kn c:ℤ)
omit hp in
theorem sum_range_shift (f:ℕ → ℤ) (m:ℕ) :
  ∑ c∈range m,f (c+1) = ∑ a∈Icc 1 m,f a:=by
 refine sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
 ·intro c hc; simp only [mem_range,mem_Icc] at hc ⊢; omega
 ·intro a ha; simp only [mem_range,mem_Icc] at ha ⊢; omega
 ·intro c _; simp
 ·intro a ha; simp only [mem_Icc] at ha; omega
 ·intro c _; rfl
omit hp in
theorem two_Ecl (Nn Kn:ℕ) (e e':ℕ → ℕ) (c:ℕ) :
  2*(Ecl p Nn Kn e e' c - 4)=halfE p Nn Kn e c+halfE p Nn Kn e' c:=by
 simp only [Ecl,halfE]
 split_ifs <;> push_cast <;> ring
variable {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n < p*M) (hp2:3*p ≤ K n)
include hM hK hp1 hp2
theorem Lr_eq {a:ℕ} (ha:a∈classes p):(Lr p n M a:ℤ)=L p n M a:=by
 have ha':=mem_Icc.1 ha
 simp only [Lr,show a≠0 by omega, ↓reduceIte]
 exact Int.toNat_of_nonneg (L_nonneg hM hK hp1 hp2 ha)
theorem Lr_zero:(Lr p n M 0:ℤ)=4*M+10:=by
 simp only [Lr, ↓reduceIte,L0]; omega
theorem sum_Lr : ∑ c∈range (mm p+1),Lr p n M c=dim n:=by
 have h:=sum_L hM hK hp1 hp2
 have e1 : ∑ c∈range (mm p+1),(Lr p n M c:ℤ)=L0 M + ∑ a∈classes p,L p n M a:=by
  rw [sum_range_succ',add_comm,sum_range_shift (fun c => (Lr p n M c:ℤ)) (mm p)]
  rw [Lr_zero hM hK hp1 hp2,L0]
  congr 1
  exact sum_congr rfl fun a ha => Lr_eq hM hK hp1 hp2 ha
 have:((∑ c∈range (mm p+1),Lr p n M c:ℕ):ℤ)=dim n:=by
  push_cast; rw [e1,h]
 exact_mod_cast this
theorem sum_ex {a i:ℕ} (ha:a ≤ mm p) :
  ∑ c∈range (mm p+1),ex p n M a i c+Lr p n M a=dim n+i:=by
 have hmem:a∈range (mm p+1):=mem_range.2 (by omega)
 rw [← add_sum_erase _ _ hmem,← sum_Lr hM hK hp1 hp2,← add_sum_erase _ _ hmem]
 have : ∑ c∈(range (mm p+1)).erase a,ex p n M a i c =
   ∑ c∈(range (mm p+1)).erase a,Lr p n M c :=
  sum_congr rfl fun c hc => by simp [ex,ne_of_mem_erase hc]
 rw [this]
 simp [ex]
 ring
theorem wt_le_halfE {a i c:ℕ} (ham:a ≤ mm p) (hi:i < Lr p n M a) (hcm:c ≤ mm p) :
  wt p n M a i ≤ halfE p (N n) (K n) (ex p n M a i) c:=by
 have hTK:=mK_le hM hK hp1 hp2
 have hN0:=ell_eq_zero_class (p:=p) (N n)
 have hK0:=ell_eq_zero_class (p:=p) (K n)
 have hcl : ∀ c,1 ≤ c → c ≤ mm p → c∈classes p:=fun c h1 h2 => mem_Icc.2 ⟨h1,h2⟩
 have hLZ : ∀ c,1 ≤ c → c ≤ mm p →
   2*(Lr p n M c:ℤ)+6*(ell p (N n) c:ℤ)=2*Z p n M c:=by
  intro c h1 h2
  rw [Lr_eq hM hK hp1 hp2 (hcl c h1 h2)]
  simp only [L,Z,b]; ring
 have heps : ∀ c,eps p n M c=0 ∨ eps p n M c=1:=fun c => by
  simp only [eps]; split_ifs <;> simp
 rcases Nat.eq_zero_or_pos a with rfl | ha0
 ·
  simp only [wt, ↓reduceIte]
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  ·simp only [halfE,ex,kap, ↓reduceIte,hN0,hK0,w02]
   push_cast
   exact (min_le_left _ _).trans (le_of_eq (by ring))
  ·have hc:=hcl c hc0 hcm
   have hcap:zeroCap2 p n M≤2*Z p n M c - ell p (K n) c - 4:=by
    simp only [zeroCap2,show (classes p).Nonempty from ⟨c,hc⟩, ↓reduceDIte]
    exact inf'_le _ hc
   have:=hLZ c hc0 hcm
   simp only [halfE,ex,kap,show c≠0 by omega, ↓reduceIte,w02]
   push_cast
   refine (min_le_right _ _).trans (hcap.trans (le_of_eq ?_))
   linarith
 ·have ha:=hcl a ha0 ham
  have hia:(i:ℤ)+1 ≤ L p n M a:=by
   have:=Lr_eq hM hK hp1 hp2 ha; omega
  simp only [wt,show a≠0 by omega, ↓reduceIte,w2,b]
  have hLa:L p n M a=T p n M - 3*ell p (N n) a+eps p n M a:=by
   simp only [L,b]
  by_cases hca:c=a
  ·subst hca
   simp only [halfE,ex,kap,show c≠0 by omega, ↓reduceIte]
   push_cast; linarith
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  ·simp only [halfE,ex,kap, ↓reduceIte,hN0,hK0,show (0:ℕ)≠a by omega]
   have:=Lr_zero hM hK hp1 hp2 (n:=n)
   have hea:=heps a
   have hl:(0:ℤ) ≤ ell p (K n) a:=by positivity
   have hmN:(0:ℤ)≤((N n/p:ℕ):ℤ):=by positivity
   generalize N n/p=mN at *
   generalize K n/p=mK at *
   push_cast
   rcases hea with h | h <;> rw [h] at hLa <;> nlinarith
  ·have hc:=hcl c hc0 hcm
   have hZ:=hLZ c hc0 hcm
   simp only [halfE,ex,kap,show c≠0 by omega,hca, ↓reduceIte]
   push_cast
   have hZc:Z p n M c=T p n M+eps p n M c:=rfl
   rcases heps a with h1 | h1 <;> rcases heps c with h2 | h2
   ·have:=ell_le_add_two hM hK hp1 hp2 ha hc; rw [h1] at hLa; rw [h2] at hZc; push_cast at *
    linarith
   ·have:=ell_le_add_two hM hK hp1 hp2 ha hc; rw [h1] at hLa; rw [h2] at hZc; push_cast at *
    linarith
   ·have:=ell_le_of_eps hM hK hp1 hp2 ha hc h1 h2; rw [h1] at hLa; rw [h2] at hZc
    push_cast at *
    linarith
   ·have:=ell_le_add_two hM hK hp1 hp2 ha hc; rw [h1] at hLa; rw [h2] at hZc; push_cast at *
    linarith
end Basis
section Final
omit hp in
theorem natDegree_pull_le (S:Finset ℕ) (A:ℚ[X]) :
  (pull S A).natDegree≤5+2*A.natDegree:=by
 rw [pull]
 refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans ?_) ?_)
 ·simp
 ·refine natDegree_comp_le.trans ?_
  have:(-X^2:ℚ[X]).natDegree=2:=by simp
  rw [this,mul_comm]
abbrev Row (p n M:ℕ):=Σ c:Fin (mm p+1),Fin (Lr p n M c)
variable {n M:ℕ}
def rowEquiv (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n):Row p n M ≃ Fin (dim n) :=
 finSigmaFinEquiv.trans (finCongr h)
noncomputable def basZ (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n) (k:Fin (dim n)):ℤ[X] :=
 EpolyZ p (ex p n M ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2)
noncomputable def bas (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n) (k:Fin (dim n)):ℚ[X] :=
 (basZ h k).map (Int.castRingHom ℚ)
variable (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n < p*M) (hp2:3*p ≤ K n)
include hM hK hp1 hp2
theorem sum_Lr_fin : ∑ c:Fin (mm p+1),Lr p n M c=dim n:=by
 rw [Fin.sum_univ_eq_sum_range (fun c => Lr p n M c)]
 exact sum_Lr hM hK hp1 hp2
theorem natDegree_Epoly_ex {c i:ℕ} (hc:c ≤ mm p) (hi:i < Lr p n M c) :
  (Epoly p (ex p n M c i)).natDegree < dim n:=by
 have h1:=natDegree_Epoly_le (p:=p) (ex p n M c i)
 have h2 : ∑ c'∈range ((p - 1)/2+1),ex p n M c i c'+Lr p n M c=dim n+i :=
  sum_ex hM hK hp1 hp2 (a:=c) (i:=i) hc
 omega
theorem basZ_natDegree (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n) (k:Fin (dim n)) :
  (basZ (p:=p) (M:=M) h k).natDegree < dim n:=by
 have hk:=natDegree_Epoly_ex hM hK hp1 hp2 (Nat.lt_succ_iff.1 ((rowEquiv h).symm k).1.2)
  ((rowEquiv h).symm k).2.2
 rw [Epoly,natDegree_map_eq_of_injective (RingHom.injective_int _)] at hk
 exact hk
theorem EpolyZ_ex_map (c:Fin (mm p+1)) (i:ℕ) :
  (EpolyZ p (ex p n M c i)).map (Int.castRingHom (ZMod p)) =
   crtRow (fun c:Fin (mm p+1) => -(((c:ℕ):ZMod p)^2)) (fun c => Lr p n M c) c i:=by
 rw [EpolyZ,Polynomial.map_prod,crtRow,Finset.prod_range,← mul_prod_erase _ _ (mem_univ c),
  mul_comm]
 congr 1
 ·refine prod_congr rfl fun c' hc' => ?_
  have hne:(c':ℕ)≠c:=fun h' => ne_of_mem_erase hc' (Fin.ext h')
  simp [ex,hne,sub_eq_add_neg]
 ·simp [ex,sub_eq_add_neg]
theorem basZ_map (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n) (k:Fin (dim n)) :
  (basZ (p:=p) (M:=M) h k).map (Int.castRingHom (ZMod p)) =
   crtRow (fun c:Fin (mm p+1) => -(((c:ℕ):ZMod p)^2)) (fun c => Lr p n M c)
    ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2 :=
 EpolyZ_ex_map hM hK hp1 hp2 _ _
theorem basZ_independent (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n) :
  LinearIndependent (ZMod p) fun k =>
   (basZ (p:=p) (M:=M) h k).map (Int.castRingHom (ZMod p)):=by
 simp_rw [basZ_map hM hK hp1 hp2 h]
 exact (crtRow_linearIndependent _ rho_inj _).comp _
  (rowEquiv h).symm.injective
theorem sum_wt (h : ∑ c:Fin (mm p+1),Lr p n M c=dim n) :
  ∑ k:Fin (dim n),wt p n M ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2 =
   gammaIn p n M:=by
 rw [Equiv.sum_comp (rowEquiv h).symm (fun x:Row p n M => wt p n M x.1 x.2),
  Fintype.sum_sigma]
 rw [Fin.sum_univ_eq_sum_range (fun c => ∑ i:Fin (Lr p n M c),wt p n M c i) (mm p+1)]
 rw [sum_congr rfl fun c _ => Fin.sum_univ_eq_sum_range (fun i => wt p n M c i) (Lr p n M c)]
 rw [sum_range_succ',sum_range_shift (fun c => ∑ i∈range (Lr p n M c),wt p n M c i),
  gammaIn]
 congr 1
 refine sum_congr rfl fun a ha => ?_
 have:a≠0:=by have:=(mem_Icc.1 ha).1; omega
 simp [Lr,wt,this]
theorem entry_bound_inner {c1 i1 c2 i2:ℕ} (hc1:c1 ≤ mm p) (hi1:i1 < Lr p n M c1)
  (hc2:c2 ≤ mm p) (hi2:i2 < Lr p n M c2) :
  PolyVGe p ((wt p n M c1 i1+wt p n M c2 i2+1)/2)
   (muX (D (N n)^6*Epoly p (ex p n M c1 i1)*Epoly p (ex p n M c2 i2)) (Icc 1 (K n))):=by
 have hp2':=hyp_p2 hM hK hp1 hp2
 have hn:=hyp_n hM hK hp1 hp2
 have hsq:=hyp_sq hM hK hp1 hp2
 refine PolyVGe_entry hp2' _ _ (Dw:=104*n+2) ?_ (by omega) ?_ fun c hc => ?_
 ·have h1:=natDegree_Epoly_ex hM hK hp1 hp2 hc1 hi1
  have h2:=natDegree_Epoly_ex hM hK hp1 hp2 hc2 hi2
  have h3a:=natDegree_mul_le (p:=D (N n)^6*Epoly p (ex p n M c1 i1))
   (q:=Epoly p (ex p n M c2 i2))
  have h3b:=natDegree_mul_le (p:=D (N n)^6) (q:=Epoly p (ex p n M c1 i1))
  have h3c:(D (N n)^6).natDegree≤6*N n:=natDegree_pow_le.trans (by rw [natDegree_D])
  have h4:=natDegree_pull_le (Icc 1 (K n))
   (D (N n)^6*Epoly p (ex p n M c1 i1)*Epoly p (ex p n M c2 i2))
  generalize (Epoly p (ex p n M c1 i1)).natDegree=d1 at *
  generalize (Epoly p (ex p n M c2 i2)).natDegree=d2 at *
  generalize (D (N n)^6*Epoly p (ex p n M c1 i1)*Epoly p (ex p n M c2 i2)).natDegree =
   d3 at *
  generalize (D (N n)^6*Epoly p (ex p n M c1 i1)).natDegree=d4 at *
  generalize (D (N n)^6).natDegree=d5 at *
  simp only [dim,N,K] at h1 h2 h3c h4 ⊢
  omega
 ·unfold Close
  simp only [K] at hsq ⊢
  omega
 ·have h1:=wt_le_halfE hM hK hp1 hp2 hc1 hi1 hc
  have h2:=wt_le_halfE hM hK hp1 hp2 hc2 hi2 hc
  have h3:=two_Ecl (p:=p) (N n) (K n) (ex p n M c1 i1) (ex p n M c2 i2) c
  omega
theorem inner_bound':PolyVGe p (gammaIn p n M) (Δ n):=by
 have hsum:=sum_Lr_fin hM hK hp1 hp2
 obtain ⟨h0,hB⟩ := unimodular_of_independent (p:=p) (basZ hsum)
  (basZ_natDegree hM hK hp1 hp2 hsum) (basZ_independent hM hK hp1 hp2 hsum)
 refine PolyVGe_Δ_of_gram (bas hsum) (fun k => ?_) h0 hB ?_
 ·rw [bas,natDegree_map_eq_of_injective (RingHom.injective_int _)]
  exact basZ_natDegree hM hK hp1 hp2 hsum k
 have hdet:=PolyVGe_det (p:=p) (gram (D (N n)^6) (Icc 1 (K n)) (bas hsum))
  (fun k => wt p n M ((rowEquiv hsum).symm k).1 ((rowEquiv hsum).symm k).2)
  (fun k l => (wt p n M ((rowEquiv hsum).symm k).1 ((rowEquiv hsum).symm k).2 +
   wt p n M ((rowEquiv hsum).symm l).1 ((rowEquiv hsum).symm l).2+1)/2)
  (fun k l => by omega) fun k l =>
   entry_bound_inner hM hK hp1 hp2 (Nat.lt_succ_iff.1 ((rowEquiv hsum).symm k).1.2)
    ((rowEquiv hsum).symm k).2.2 (Nat.lt_succ_iff.1 ((rowEquiv hsum).symm l).1.2)
    ((rowEquiv hsum).symm l).2.2
 rwa [sum_wt hM hK hp1 hp2 hsum] at hdet
end Final
end Inner
end Zeta5
end

-- DetBound
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
theorem PolyVGe_det_rc {ι:Type*} [Fintype ι] [DecidableEq ι] (M:Matrix ι ι ℚ[X])
  (ρ κ:ι → ℤ) (e:ι → ι → ℤ) (he : ∀ i j,ρ i+κ j≤2*e i j)
  (hM : ∀ i j,PolyVGe p (e i j) (M i j)) {W:ℤ} (hW:2*W ≤ ∑ i,ρ i + ∑ i,κ i+1) :
  PolyVGe p W M.det:=by
 rw [Matrix.det_apply]
 refine PolyVGe_sum _ fun σ _ => ?_
 have hprod:=PolyVGe_prod (p:=p) univ (w:=fun i => e (σ i) i) (f:=fun i => M (σ i) i)
  fun i _ => hM (σ i) i
 have hsum:W ≤ ∑ i,e (σ i) i:=by
  have h2 : ∑ i,(ρ (σ i)+κ i) ≤ ∑ i,2*e (σ i) i:=sum_le_sum fun i _ => he (σ i) i
  rw [sum_add_distrib,Equiv.sum_comp σ ρ,← mul_sum] at h2
  omega
 intro k
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
 ·rw [h,one_smul]; exact (hprod k).mono hsum
 ·rw [h,Units.neg_smul,one_smul,coeff_neg]; exact ((hprod k).mono hsum).neg
theorem PolyVGe_C_inv_p:PolyVGe p (-1) (C ((p:ℚ)⁻¹)) :=
 PolyVGe_C (by simpa using VGe_p_pow (p:=p) (-1))
theorem PolyVGe_ULU {h r:ℕ} (U:Matrix (Fin h) (Fin r) ℚ) (L:Matrix (Fin r) (Fin r) ℚ[X])
  (hU : ∀ i s,VGe p 0 (U i s)) (hL : ∀ s s',PolyVGe p 0 (L s s')) (i j:Fin h) :
  PolyVGe p 0 ((U.map C*L*(U.map C).transpose) i j):=by
 simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply]
 refine PolyVGe_sum _ fun s' _ => ?_
 have h1:PolyVGe p 0 (∑ s,C (U i s)*L s s') :=
  PolyVGe_sum _ fun s _ => ((PolyVGe_C (hU i s)).mul (hL s s')).mono (by simp)
 exact (h1.mul (PolyVGe_C (hU j s'))).mono (by simp)
theorem lemma42 {h r:ℕ} (A:Matrix (Fin h) (Fin h) ℚ[X]) (U:Matrix (Fin h) (Fin r) ℚ)
  (L:Matrix (Fin r) (Fin r) ℚ[X]) (ω:Fin h → ℤ) (hω : ∀ i,ω i≤0)
  (hA : ∀ i j,PolyVGe p ((ω i+ω j+1)/2) (A i j))
  (hU : ∀ i s,VGe p 0 (U i s)) (hL : ∀ s s',PolyVGe p 0 (L s s')) :
  PolyVGe p (∑ i,ω i - min (r:ℤ) (#{i | ω i=0}:ℕ))
   (A+C ((p:ℚ)⁻¹) • (U.map C*L*(U.map C).transpose)).det:=by
 set z := #{i | ω i=0}
 rcases le_or_gt (z:ℤ) r with hzr | hzr
 ·
  rw [min_eq_right hzr]
  set ω':Fin h → ℤ:=fun i => if ω i=0 then -1 else ω i
  have hω' : ∀ i,ω' i ≤ -1:=fun i => by
   simp only [ω']; split_ifs with h0
   ·exact le_refl _
   ·have:=hω i; omega
  have hsum : ∑ i,ω' i = ∑ i,ω i - z:=by
   have : ∀ i,ω' i=ω i - if ω i=0 then 1 else 0:=fun i => by
    simp only [ω']; split_ifs with h0 <;> simp [h0]
   simp only [this,sum_sub_distrib,sum_boole,z]
  rw [← hsum]
  refine PolyVGe_det _ ω' (fun i j => (ω' i+ω' j+1)/2) (fun i j => by omega) fun i j => ?_
  have h1:=(hA i j).mono (show (ω' i+ω' j+1)/2≤(ω i+ω j+1)/2 by
   have:ω' i ≤ ω i:=by simp only [ω']; split_ifs <;> omega
   have:ω' j ≤ ω j:=by simp only [ω']; split_ifs <;> omega
   omega)
  have h2:=(PolyVGe_C_inv_p (p:=p)).mul (PolyVGe_ULU U L hU hL i j)
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine h1.add (h2.mono ?_)
  have:=hω' i; have:=hω' j; omega
 ·
  rw [min_eq_left hzr.le]
  have hblock:(A+C ((p:ℚ)⁻¹) • (U.map C*L*(U.map C).transpose)).det =
    (Matrix.fromBlocks A (-U.map C) (C ((p:ℚ)⁻¹) • (L*(U.map C).transpose)) 1).det:=by
   rw [Matrix.det_fromBlocks_one₂₂]
   congr 1
   rw [Matrix.neg_mul,sub_neg_eq_add,Matrix.mul_smul,Matrix.mul_assoc]
  rw [hblock]
  refine PolyVGe_det_rc _ (Sum.elim ω fun _ => -2) (Sum.elim ω fun _ => 0)
   (fun a b => match a,b with
    | .inl i, .inl j => (ω i+ω j+1)/2
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => -1
    | .inr _, .inr _ => 0) ?_ ?_ ?_
  ·rintro (i | s) (j | s')
   ·simp only [Sum.elim_inl]; omega
   ·simp only [Sum.elim_inl,Sum.elim_inr]; have:=hω i; omega
   ·simp only [Sum.elim_inl,Sum.elim_inr]; have:=hω j; omega
   ·simp only [Sum.elim_inr]; omega
  ·rintro (i | s) (j | s')
   ·exact hA i j
   ·simp only [Matrix.fromBlocks_apply₁₂,Matrix.neg_apply,Matrix.map_apply]
    exact (PolyVGe_C (hU i s')).neg
   ·simp only [Matrix.fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul]
    have:PolyVGe p 0 ((L*(U.map C).transpose) s j):=by
     simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply]
     exact PolyVGe_sum _ fun s'' _ => ((hL s s'').mul (PolyVGe_C (hU j s''))).mono (by simp)
    exact ((PolyVGe_C_inv_p (p:=p)).mul this).mono (by simp)
   ·simp only [Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
    split_ifs
    ·exact PolyVGe_C VGe_one |>.mono le_rfl |> fun h => by simpa using h
    ·exact PolyVGe_zero _
  ·simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
   omega
end Zeta5
end

-- OuterClass
section
open Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
namespace Outer
def J (p Nn Kn c:ℕ):Finset ℕ :=
 (Ioc Nn Kn).filter fun j:ℕ => (p:ℤ) ∣ (j:ℤ)^2 - (c:ℤ)^2
omit hp in
theorem mem_J {Nn Kn c j:ℕ} :
  j∈J p Nn Kn c↔(Nn < j∧j ≤ Kn)∧(p:ℤ) ∣ (j:ℤ)^2 - (c:ℤ)^2:=by
 simp [J]
theorem card_class_eq_one (hp2:p≠2) (y:ℤ) :
  #((range ((p - 1)/2+1)).filter fun c:ℕ => (p:ℤ) ∣ y^2 - (c:ℤ)^2)=1:=by
 obtain ⟨c,hcm,hc⟩ := exists_sq_class hp2 y
 rw [card_eq_one]
 refine ⟨c,eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega),hc⟩, ?_⟩⟩
 intro c' hc'
 have hc'':=mem_filter.1 hc'
 refine sq_class_unique (by have:=mem_range.1 hc''.1; omega) hcm ?_
 have:=dvd_sub hc hc''.2
 rwa [show y^2 - (c:ℤ)^2 - (y^2 - (c':ℤ)^2)=(c':ℤ)^2 - (c:ℤ)^2 by ring]
  at this
theorem J_disjoint {Nn Kn c c':ℕ} (hc:c≤(p - 1)/2) (hc':c'≤(p - 1)/2) (hne:c≠c') :
  Disjoint (J p Nn Kn c) (J p Nn Kn c'):=by
 rw [disjoint_left]
 intro j h1 h2
 have h1:=(mem_J.1 h1).2
 have h2:=(mem_J.1 h2).2
 apply hne
 refine sq_class_unique hc hc' ?_
 have:=dvd_sub h2 h1
 rwa [show (j:ℤ)^2 - (c':ℤ)^2 - ((j:ℤ)^2 - (c:ℤ)^2)=(c:ℤ)^2 - (c':ℤ)^2 by
  ring] at this
theorem sum_card_J (hp2:p≠2) (Nn Kn:ℕ) :
  ∑ c∈range ((p - 1)/2+1), #(J p Nn Kn c)=Kn - Nn:=by
 simp only [J,card_eq_sum_ones,sum_filter]
 rw [sum_comm]
 have : ∀ j∈Ioc Nn Kn,(∑ c∈range ((p - 1)/2+1),
   if (p:ℤ) ∣ (j:ℤ)^2 - (c:ℤ)^2 then 1 else 0)=1:=by
  intro j _
  rw [← sum_filter,← card_eq_sum_ones,card_class_eq_one hp2]
 rw [sum_congr rfl this,sum_const,smul_eq_mul,mul_one,Nat.card_Ioc]
theorem sdiff_J (hp2:p≠2) {Nn Kn c:ℕ} (hc:c≤(p - 1)/2) :
  Ioc Nn Kn \ J p Nn Kn c=((range ((p - 1)/2+1)).erase c).biUnion (J p Nn Kn):=by
 ext j
 simp only [mem_sdiff,mem_Ioc,mem_biUnion,mem_erase,mem_range,mem_J]
 constructor
 ·rintro ⟨hj,hnot⟩
  obtain ⟨c',hc'm,hc'⟩ := exists_sq_class hp2 (j:ℤ)
  refine ⟨c', ⟨fun h => hnot ⟨hj,h ▸ hc'⟩,by omega⟩,hj,hc'⟩
 ·rintro ⟨c', ⟨hne,hc'm⟩,hj,hc'⟩
  refine ⟨hj,fun ⟨_,h⟩ => hne (sq_class_unique (by omega) hc ?_)⟩
  have:=dvd_sub h hc'
  rwa [show (j:ℤ)^2 - (c:ℤ)^2 - ((j:ℤ)^2 - (c':ℤ)^2)=(c':ℤ)^2 - (c:ℤ)^2
   by ring] at this
theorem ell_eq_add_card_J {Nn Kn c:ℕ} (hNK:Nn ≤ Kn) :
  Inner.ell p Kn c=Inner.ell p Nn c + #(J p Nn Kn c):=by
 rw [ell_eq,ell_eq,J,← card_union_of_disjoint]
 ·congr 1
  rw [← filter_union]
  congr 1
  ext j; simp only [mem_union,mem_Icc,mem_Ioc]; omega
 ·exact disjoint_filter_filter (by
   rw [disjoint_left]; intro j h1 h2; simp only [mem_Icc,mem_Ioc] at h1 h2; omega)
theorem card_Icc_modEq {A a:ℕ} (ha:0 < a) (hap:a < p) :
  #{j∈Icc 1 A | j ≡ a [MOD p]}=A/p+if a ≤ A % p then 1 else 0:=by
 have hp0:=hp.out.pos
 have e1:{j∈Icc 1 A | j ≡ a [MOD p]}={j∈range (A+1) | j ≡ a [MOD p]}:=by
  ext j
  simp only [mem_filter,mem_Icc,mem_range]
  constructor
  ·rintro ⟨⟨_,h⟩,hm⟩; exact ⟨by omega,hm⟩
  ·rintro ⟨h,hm⟩
   refine ⟨⟨?_,by omega⟩,hm⟩
   by_contra h0
   have:j=0:=by omega
   subst this
   have:=hm.symm
   rw [Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hap] at this
   omega
 rw [e1,← Nat.count_eq_card_filter_range,Nat.count_modEq_card _ hp0,Nat.mod_eq_of_lt hap]
 have hdm:=Nat.mod_add_div A p
 have hlt:=Nat.mod_lt A hp0
 by_cases hA:A % p+1 < p
 ·have h1:(A+1)/p=A/p∧(A+1) % p=A % p+1 :=
   (Nat.div_mod_unique hp0).2 ⟨by linarith,hA⟩
  rw [h1.1,h1.2]
  congr 1
  split_ifs <;> omega
 ·have h1:(A+1)/p=A/p+1∧(A+1) % p=0 :=
   (Nat.div_mod_unique hp0).2 ⟨by rw [mul_add,mul_one]; omega,hp0⟩
  rw [h1.1,h1.2]
  have:a ≤ A % p:=by omega
  simp [this]
theorem ell_exact (hp2:p≠2) {A c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  Inner.ell p A c=2*(A/p)+(if c ≤ A % p then 1 else 0) +
   (if p - c ≤ A % p then 1 else 0):=by
 have hp3:3 ≤ p:=by have:=hp.out.two_le; omega
 have hodd:p % 2=1:=by
  rcases hp.out.eq_two_or_odd with h | h
  ·exact absurd h hp2
  ·exact h
 have hsplit:Inner.ell p A c =
   #{j∈Icc 1 A | j ≡ c [MOD p]} + #{j∈Icc 1 A | j ≡ p - c [MOD p]}:=by
  rw [Inner.ell,← card_union_of_disjoint,← filter_or]
  ·congr 1
   refine filter_congr fun j _ => ?_
   have:j+c ≡ 0 [MOD p]↔j ≡ p - c [MOD p]:=by
    constructor
    ·intro h
     have:=Nat.ModEq.add_right (p - c) h
     rwa [add_assoc,Nat.add_sub_cancel' (by omega),zero_add,
      Nat.ModEq,Nat.add_mod_right] at this
    ·intro h
     have:=Nat.ModEq.add_right c h
     rw [Nat.sub_add_cancel (by omega)] at this
     exact this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)
   rw [this]
  ·refine disjoint_filter_filter' _ _ ?_
   intro q h1 h2 j hj
   have hq1:=h1 j hj
   have hq2:=h2 j hj
   have:=hq1.symm.trans hq2
   rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
   omega
 rw [hsplit,card_Icc_modEq (by omega) (by omega),card_Icc_modEq (by omega) (by omega)]
 ring
end Outer
end Zeta5
end

-- OuterEntry
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
noncomputable def tauLow (p:ℕ) (Q:ℚ[X]):ℚ := ∑ d∈range (4*p - 1),Q.coeff d*kappa d
noncomputable def tauHigh (p:ℕ) (Q:ℚ[X]):ℚ:=p*(taup Q - tauLow p Q)
omit hp in
theorem tauLow_add (Q Q':ℚ[X]):tauLow p (Q+Q')=tauLow p Q+tauLow p Q':=by
 simp only [tauLow,coeff_add,add_mul,sum_add_distrib]
omit hp in
theorem tauLow_C_mul (c:ℚ) (Q:ℚ[X]):tauLow p (C c*Q)=c*tauLow p Q:=by
 simp only [tauLow,coeff_C_mul,mul_sum,mul_assoc]
omit hp in
theorem tauHigh_add (Q Q':ℚ[X]):tauHigh p (Q+Q')=tauHigh p Q+tauHigh p Q':=by
 simp only [tauHigh,map_add,tauLow_add]; ring
omit hp in
theorem tauHigh_C_mul (c:ℚ) (Q:ℚ[X]):tauHigh p (C c*Q)=c*tauHigh p Q:=by
 have:taup (C c*Q)=c*taup Q:=by rw [← smul_eq_C_mul,map_smul,smul_eq_mul]
 rw [tauHigh,tauHigh,tauLow_C_mul,this]; ring
theorem VGe_tauLow (hp5:5 ≤ p) {Q:ℚ[X]} (hQ:PolyVGe p 0 Q):VGe p 0 (tauLow p Q) :=
 VGe_sum _ fun d hd => by
  have:=mem_range.1 hd
  simpa using (hQ d).mul (VGe_kappa hp5 (by omega))
theorem VGe_tauHigh (hp5:5 ≤ p) {Q:ℚ[X]} (hQ:PolyVGe p 0 Q):VGe p 0 (tauHigh p Q):=by
 have h1:=VGe_taup_neg hQ hp5
 have h2:=(VGe_tauLow hp5 hQ).mono (show (0 - 1:ℤ)≤0 by norm_num)
 have:=(VGe_natCast (p:=p) 1).mul ((VGe_p_pow (p:=p) 1).mul (h1.sub h2))
 simpa [tauHigh] using this
omit hp in
theorem tauHigh_eq_zero {Q:ℚ[X]} (hdeg:Q.natDegree+2≤4*p):tauHigh p Q=0:=by
 rw [tauHigh,taup_eq_sum,Polynomial.sum_over_range' _ (by simp) (4*p - 1) (by omega)]
 simp [tauLow]
noncomputable def tauRL (p:ℕ) (R:Finset ℤ) (N:ℚ[X]):ℚ[X] :=
 C (tauLow p (N /ₘ poleProd R) + ∑ r∈R,resid R N r*H5 (dd r)) - C (tauRes R N)*X
theorem tauR_eq_tauRL (R:Finset ℤ) (N:ℚ[X]) :
  tauR R N=tauRL p R N+C ((p:ℚ)⁻¹*tauHigh p (N /ₘ poleProd R)):=by
 have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.out.ne_zero
 simp only [tauR,tauRL,tauConst,tauHigh]
 rw [← mul_assoc,inv_mul_cancel₀ hp0,one_mul,C_add,C_add,C_sub]
 ring
theorem VGe_H5_dd_RK {Kn:ℕ} (hK2:Kn < p^2) {r:ℤ} (hr:r∈RK Kn) :
  VGe p (-5) (H5 (dd r)):=by
 have hdd:dd r ≤ Kn:=dd_le_of_mem_RK hr
 refine VGe_sum _ fun v hv => ?_
 have hv':=mem_Icc.1 hv
 have hnd : ¬(p:ℤ)^2 ∣ (v:ℤ):=by
  intro h
  have:=Int.natAbs_le_of_dvd_ne_zero h (by omega)
  rw [Int.natAbs_pow,Int.natAbs_natCast] at this
  simp at this; omega
 have:=(VGe_inv_of_not_sq_dvd (p:=p) (by omega:(v:ℤ)≠0) hnd).pow 5
 push_cast at this
 rw [one_div,← inv_pow]
 exact this.mono (by norm_num)
theorem PolyVGe_tauRL_perpole (hp5:5 ≤ p) {R:Finset ℤ} {N:ℚ[X]} (hN:PolyVGe p 0 N)
  {E:ℤ} (hE:E≤0) (hres : ∀ r∈R,VGe p (E+5) (resid R N r))
  (hH : ∀ r∈R,VGe p (-5) (H5 (dd r))):PolyVGe p E (tauRL p R N):=by
 refine PolyVGe_tauR' (VGe.add ((VGe_tauLow hp5 (PolyVGe_divByMonic hN (PolyVGe_poleProd R)
  (poleProd_monic R))).mono hE) (VGe_sum _ fun r hr => ?_)) ?_
 ·simpa using (hres r hr).mul (hH r hr)
 ·exact VGe_sum _ fun r hr => (hres r hr).mono (by omega)
where
 PolyVGe_tauR' {c d:ℚ} {w:ℤ} (h1:VGe p w c) (h2:VGe p w d) :
   PolyVGe p w (C c - C d*X) :=
  (PolyVGe_C h1).sub ((PolyVGe_C h2).mul PolyVGe_X |>.mono (by simp))
omit hp in
theorem poleProd_dvd_of_roots {T:Finset ℤ} {N:ℚ[X]} (hN : ∀ r∈T,N.eval (r:ℚ)=0) :
  poleProd T ∣ N:=by
 refine Finset.prod_dvd_of_coprime ?_ fun r hr => dvd_iff_isRoot.2 (hN r hr)
 exact ((pairwise_coprime_X_sub_C (s:=fun r:ℤ => (r:ℚ)) Int.cast_injective).set_pairwise
  (T:Set ℤ))
omit hp in
theorem resid_sum_roots {R T:Finset ℤ} (hT:T ⊆ R) {N:ℚ[X]}
  (hN : ∀ r∈T,N.eval (r:ℚ)=0) (φ:ℤ → ℚ) :
  ∑ r∈R,resid R N r*φ r = ∑ r∈R \ T,resid (R \ T) (N /ₘ poleProd T) r*φ r:=by
 have hdvd:=poleProd_dvd_of_roots hN
 set N':=N /ₘ poleProd T
 have hNeq:N=poleProd T*N':=by
  have h:=modByMonic_add_div N (poleProd T)
  rw [(modByMonic_eq_zero_iff_dvd (poleProd_monic T)).2 hdvd,zero_add] at h
  exact h.symm
 rw [← sum_sdiff hT,sum_eq_zero (s:=T) fun r hr => by rw [resid,hN r hr,zero_div,zero_mul],
  add_zero]
 refine sum_congr rfl fun r hr => ?_
 have hr':=mem_sdiff.1 hr
 have hRr:R.erase r=T ∪ (R \ T).erase r:=by
  ext s
  simp only [mem_erase,mem_union,mem_sdiff]
  constructor
  ·rintro ⟨hs,hsR⟩
   by_cases hsT:s∈T
   ·exact Or.inl hsT
   ·exact Or.inr ⟨hs,hsR,hsT⟩
  ·rintro (hs | ⟨hs,hsR,_⟩)
   ·exact ⟨fun h => hr'.2 (h ▸ hs),hT hs⟩
   ·exact ⟨hs,hsR⟩
 have hdisj:Disjoint T ((R \ T).erase r):=by
  rw [disjoint_left]; intro s hs hs'
  exact (mem_sdiff.1 (mem_of_mem_erase hs')).2 hs
 have hPT:(poleProd T).eval (r:ℚ)≠0:=by
  rw [poleProd,eval_prod,prod_ne_zero_iff]
  intro s hs h
  simp only [eval_sub,eval_X,eval_C,sub_eq_zero] at h
  exact hr'.2 (by rw [show r=s by exact_mod_cast h]; exact hs)
 rw [resid,resid,eval_derivative_poleProd hr'.1,eval_derivative_poleProd hr,hRr,poleProd,
  prod_union hdisj,← poleProd,← poleProd,eval_mul,hNeq,eval_mul,
  mul_div_mul_left _ _ hPT]
theorem PolyVGe_tauRL_small (hp5:5 ≤ p) {R:Finset ℤ} {N:ℚ[X]} (hN:PolyVGe p 0 N)
  (hsmall : ∀ r∈R,N.eval (r:ℚ)≠0 → r.natAbs < p):PolyVGe p 0 (tauRL p R N):=by
 have hp2:p≠2:=by omega
 set T:=R.filter fun r:ℤ => N.eval (r:ℚ)=0
 have hT:T ⊆ R:=filter_subset _ _
 have hTN : ∀ r∈T,N.eval (r:ℚ)=0:=fun r hr => (mem_filter.1 hr).2
 have hN':PolyVGe p 0 (N /ₘ poleProd T) :=
  PolyVGe_divByMonic hN (PolyVGe_poleProd T) (poleProd_monic T)
 have hsm : ∀ r∈R \ T,r.natAbs < p:=fun r hr => by
  have:=mem_sdiff.1 hr
  exact hsmall r this.1 fun h => this.2 (mem_filter.2 ⟨this.1,h⟩)
 have hφ : ∀ r∈R \ T,VGe p 0 (H5 (dd r)):=fun r hr => by
  have:=hsm r hr
  refine VGe_H5_of_lt ?_
  rcases le_or_gt 0 r with h | h
  ·have:=dd_of_nonneg h; omega
  ·have:=dd_of_neg h; omega
 have hφc : ∀ r∈R \ T,r - p∈R \ T → VGe p 1 (H5 (dd r) - H5 (dd (r - p))):=by
  intro r hr hrp
  have h1:=hsm r hr; have h2:=hsm _ hrp
  have hr0:0 < r:=by omega
  have e1:dd r=r.toNat:=by have:=dd_of_nonneg hr0.le; omega
  have e2:dd (r - p)=p - 1 - r.toNat:=by
   have:=dd_of_neg (show r - p<0 by omega); omega
  rw [e1,e2]
  exact VGe_H5_reflect hp2 (by omega)
 refine PolyVGe_tauRL_perpole.PolyVGe_tauR' (VGe.add ?_ ?_) ?_
 ·exact VGe_tauLow hp5 (PolyVGe_divByMonic hN (PolyVGe_poleProd R) (poleProd_monic R))
 ·rw [resid_sum_roots hT hTN]
  exact VGe_resid_sum_small hsm hN' _ hφ hφc
 ·have:=VGe_resid_sum_small (p:=p) hsm hN' (fun _ => 1) (fun _ _ => VGe_one)
   (fun _ _ _ => by simpa using VGe_zero 1)
  rw [← resid_sum_roots hT hTN] at this
  simpa [tauRes] using this
end Zeta5
end

-- OuterRange
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
namespace Outer
section Hyp
variable {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n<3*p) (hp2:p ≤ K n)
include hM hK hp1 hp2
theorem hyp_n:8000 ≤ n:=by simp only [K] at hK; nlinarith
theorem hyp_p13:13*n < p:=by simp only [K] at hp1; omega
theorem hyp_p5:5 ≤ p:=by have:=hyp_n hM hK hp1 hp2; have:=hyp_p13 hM hK hp1 hp2; omega
theorem hyp_p2:p≠2:=by have:=hyp_p5 hM hK hp1 hp2; omega
theorem hyp_N_lt:2*N n < p:=by
 have:=hyp_p13 hM hK hp1 hp2; simp only [N]; omega
theorem hyp_N_le_m:N n≤(p - 1)/2:=by
 have:=hyp_N_lt hM hK hp1 hp2; omega
theorem hyp_5N:5*N n+2≤2*p:=by
 have:=hyp_p13 hM hK hp1 hp2; simp only [N]; omega
theorem hyp_sq:2*K n < p^2:=by
 have h1:=hyp_p13 hM hK hp1 hp2
 have h2:=hyp_n hM hK hp1 hp2
 simp only [K]
 nlinarith
theorem hyp_mK:1 ≤ K n/p∧K n/p≤2:=by
 have hp0:0 < p:=by have:=hyp_p5 hM hK hp1 hp2; omega
 constructor
 ·exact (Nat.le_div_iff_mul_le hp0).2 (by omega)
 ·exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hp0).2 (by omega))
theorem hyp_ellN0:Inner.ell p (N n) 0=0:=by
 rw [ell_eq_zero_class,Nat.div_eq_of_lt (by have:=hyp_N_lt hM hK hp1 hp2; omega)]
theorem hyp_ellN {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  Inner.ell p (N n) c=if c ≤ N n then 1 else 0:=by
 have hN:=hyp_N_lt hM hK hp1 hp2
 have hp0:0 < p:=by omega
 rw [ell_exact (hyp_p2 hM hK hp1 hp2) hc hcm,Nat.div_eq_of_lt (by omega),
  Nat.mod_eq_of_lt (by omega)]
 have : ¬ p - c ≤ N n:=by omega
 simp [this]
end Hyp
section Basis
variable (p n:ℕ)
def Lr (c:ℕ):ℕ := #(J p (N n) (K n) c)
def Hi (c:ℕ):Finset ℕ:=(J p (N n) (K n) c).filter fun j => p < j
def el (c:ℕ):ℕ := #(Hi p n c)
noncomputable def Pc (c:ℕ):ℤ[X] :=
 ∏ j∈Ioc (N n) (K n) \ J p (N n) (K n) c,(X+C ((j:ℤ)^2))
noncomputable def Ec (c:ℕ):ℤ[X] := ∏ j∈Hi p n c,(X+C ((j:ℤ)^2))
noncomputable def qc (c i:ℕ):ℤ[X] :=
 if c≠0∧el p n c ≤ i then Ec p n c*(X+C ((c:ℤ)^2))^(i - el p n c)
 else (X+C ((c:ℤ)^2))^i
noncomputable def rowZ (c i:ℕ):ℤ[X]:=Pc p n c*qc p n c i
variable {p n}
theorem natDegree_Pc (c:ℕ):(Pc p n c).natDegree=(K n - N n) - Lr p n c:=by
 rw [Pc,natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
 simp only [natDegree_X_add_C,sum_const,smul_eq_mul,mul_one]
 rw [card_sdiff_of_subset (show J p (N n) (K n) c ⊆ Ioc (N n) (K n) from filter_subset _ _),
  Nat.card_Ioc,Lr]
theorem Pc_monic (c:ℕ):(Pc p n c).Monic:=monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
theorem Ec_monic (c:ℕ):(Ec p n c).Monic:=monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
theorem natDegree_Ec (c:ℕ):(Ec p n c).natDegree=el p n c:=by
 rw [Ec,natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
 simp only [natDegree_X_add_C,sum_const,smul_eq_mul,mul_one,el]
theorem qc_monic (c i:ℕ):(qc p n c i).Monic:=by
 unfold qc
 split_ifs
 ·exact (Ec_monic c).mul ((monic_X_add_C _).pow _)
 ·exact (monic_X_add_C _).pow _
theorem natDegree_qc (c i:ℕ):(qc p n c i).natDegree=i:=by
 unfold qc
 split_ifs with h
 ·rw [(Ec_monic c).natDegree_mul ((monic_X_add_C _).pow _),natDegree_Ec,natDegree_pow,
   natDegree_X_add_C]
  omega
 ·rw [natDegree_pow,natDegree_X_add_C,mul_one]
theorem natDegree_rowZ (c i:ℕ) :
  (rowZ p n c i).natDegree=(K n - N n) - Lr p n c+i:=by
 rw [rowZ,(Pc_monic c).natDegree_mul (qc_monic c i),natDegree_Pc,natDegree_qc]
end Basis
section Reduce
variable {n:ℕ}
theorem sum_Lr (hp2:p≠2) : ∑ c∈range ((p - 1)/2+1),Lr p n c=K n - N n :=
 sum_card_J hp2 _ _
theorem sq_zmod_of_mem_J {Nn Kn c j:ℕ} (hj:j∈J p Nn Kn c) :
  (((j:ℤ)^2:ℤ):ZMod p)=(((c:ℤ)^2:ℤ):ZMod p):=by
 rw [ZMod.intCast_eq_intCast_iff_dvd_sub,← dvd_neg,neg_sub]
 exact (mem_J.1 hj).2
theorem map_prod_J {Nn Kn c:ℕ} (T:Finset ℕ) (hT:T ⊆ J p Nn Kn c) :
  (∏ j∈T,(X+C ((j:ℤ)^2))).map (Int.castRingHom (ZMod p)) =
   (X+C (((c:ℤ)^2:ℤ):ZMod p)) ^ #T:=by
 rw [Polynomial.map_prod,← prod_const]
 refine prod_congr rfl fun j hj => ?_
 rw [Polynomial.map_add,map_X,map_C,eq_intCast,sq_zmod_of_mem_J (hT hj)]
theorem map_Pc (hp2:p≠2) {c:ℕ} (hc:c≤(p - 1)/2) :
  (Pc p n c).map (Int.castRingHom (ZMod p)) =
   ∏ c'∈(range ((p - 1)/2+1)).erase c,
    (X+C (((c':ℤ)^2:ℤ):ZMod p))^Lr p n c':=by
 rw [Pc,sdiff_J hp2 hc,prod_biUnion]
 ·rw [Polynomial.map_prod]
  refine prod_congr rfl fun c' _ => ?_
  exact map_prod_J (c:=c') _ subset_rfl
 ·intro c1 h1 c2 h2 hne
  exact J_disjoint (by have:=mem_range.1 (mem_of_mem_erase h1); omega)
   (by have:=mem_range.1 (mem_of_mem_erase h2); omega) hne
theorem map_qc (c i:ℕ) :
  (qc p n c i).map (Int.castRingHom (ZMod p))=(X+C (((c:ℤ)^2:ℤ):ZMod p))^i:=by
 unfold qc
 split_ifs with h
 ·rw [Polynomial.map_mul,Ec,map_prod_J (c:=c) (Hi p n c) (filter_subset _ _),
   Polynomial.map_pow,Polynomial.map_add,map_X,map_C,eq_intCast,← pow_add]
  congr 1
  rw [show #(Hi p n c)=el p n c from rfl]
  omega
 ·simp [Polynomial.map_pow]
theorem map_rowZ (hp2:p≠2) (c:Fin ((p - 1)/2+1)) (i:ℕ) :
  (rowZ p n c i).map (Int.castRingHom (ZMod p)) =
   crtRow (fun c:Fin ((p - 1)/2+1) => -(((c:ℕ):ZMod p)^2))
    (fun c => Lr p n c) c i:=by
 have hc:(c:ℕ)≤(p - 1)/2:=Nat.lt_succ_iff.1 c.2
 rw [rowZ,Polynomial.map_mul,map_Pc hp2 hc,map_qc,crtRow]
 congr 1
 ·have e1:=mul_prod_erase (range ((p - 1)/2+1))
   (fun c':ℕ => (X+C (((c':ℤ)^2:ℤ):ZMod p))^Lr p n c') (mem_range.2 c.2)
  have e2:=mul_prod_erase (univ:Finset (Fin ((p - 1)/2+1)))
   (fun c':Fin ((p - 1)/2+1) => (X - C (-(((c':ℕ):ZMod p)^2)))^Lr p n c')
   (mem_univ c)
  have e3 : ∏ c'∈range ((p - 1)/2+1),(X+C (((c':ℤ)^2:ℤ):ZMod p))^Lr p n c' =
    ∏ c':Fin ((p - 1)/2+1),(X - C (-(((c':ℕ):ZMod p)^2)))^Lr p n c':=by
   rw [prod_range]
   refine prod_congr rfl fun c' _ => ?_
   simp [sub_eq_add_neg]
  rw [← e1,← e2] at e3
  have hne:(X+C (((((c:ℕ):ℤ)^2:ℤ)):ZMod p))^Lr p n c≠0 :=
   pow_ne_zero _ (X_add_C_ne_zero _)
  refine mul_left_cancel₀ hne (e3.trans ?_)
  congr 1
  simp [sub_eq_add_neg]
 ·simp [sub_eq_add_neg]
end Reduce
section Entries
def wt (p n c i:ℕ):ℤ :=
 if c=0 then min 0 (4*i - 2*(K n/p:ℕ)+1)
 else if i < el p n c then
  min 0 (2*i+6*(Inner.ell p (N n) c:ℤ) - Inner.ell p (K n) c - 4)
 else 0
theorem wt_nonpos (p n c i:ℕ):wt p n c i≤0:=by
 unfold wt; split_ifs <;> omega
noncomputable def rowQ (p n c i:ℕ):ℚ[X]:=(rowZ p n c i).map (Int.castRingHom ℚ)
noncomputable def numer (p n c1 i1 c2 i2:ℕ):ℚ[X] :=
 pull (Icc 1 (K n)) (D (N n)^6*rowQ p n c1 i1*rowQ p n c2 i2)
variable {n:ℕ}
omit hp in
theorem eval_prod_vanish (T:Finset ℕ) {r:ℤ} (hr:r.natAbs∈T) :
  ((∏ j∈T,(X+C ((j:ℤ)^2))).map (Int.castRingHom ℚ)).eval (-(r:ℚ)^2)=0:=by
 rw [Polynomial.map_prod,eval_prod]
 refine prod_eq_zero hr ?_
 rw [Polynomial.map_add,map_X,map_C,eval_add,eval_X,eval_C,eq_intCast]
 push_cast
 rw [sq_abs]
 ring
omit hp in
theorem eval_D_vanish {Nn:ℕ} {r:ℤ} (h1:1 ≤ r.natAbs) (h2:r.natAbs ≤ Nn) :
  (D Nn).eval (-(r:ℚ)^2)=0:=by
 rw [D,poleDen,eval_prod]
 refine prod_eq_zero (mem_Icc.2 ⟨h1,h2⟩) ?_
 simp only [eval_add,eval_X,eval_C]
 rw [Nat.cast_natAbs,Int.cast_abs,sq_abs]
 ring
theorem eval_numer (c1 i1 c2 i2:ℕ) (r:ℤ) :
  (numer p n c1 i1 c2 i2).eval (r:ℚ)=(-1)^(Icc 1 (K n)).card*(r:ℚ)^5 *
   ((D (N n)).eval (-(r:ℚ)^2)^6*(rowQ p n c1 i1).eval (-(r:ℚ)^2) *
    (rowQ p n c2 i2).eval (-(r:ℚ)^2)) :=
 eval_pull_entry _ _ _ _ r
theorem rowQ_eval_zero {c i:ℕ} {r:ℤ} (hj:r.natAbs∈Ioc (N n) (K n))
  (hjn:r.natAbs ∉ J p (N n) (K n) c):(rowQ p n c i).eval (-(r:ℚ)^2)=0:=by
 rw [rowQ,rowZ,Polynomial.map_mul,eval_mul,Pc,eval_prod_vanish _ (mem_sdiff.2 ⟨hj,hjn⟩),
  zero_mul]
theorem numer_eval_zero {c1 i1 c2 i2:ℕ} {r:ℤ} (hr:r∈RK (K n))
  (h : ¬(r.natAbs∈J p (N n) (K n) c1∧r.natAbs∈J p (N n) (K n) c2)) :
  (numer p n c1 i1 c2 i2).eval (r:ℚ)=0:=by
 have hrI:=mem_Icc.1 (mem_erase.1 hr).2
 have hr0:=(mem_erase.1 hr).1
 rw [eval_numer]
 by_cases hjN:r.natAbs ≤ N n
 ·rw [eval_D_vanish (by omega) hjN]; simp
 ·have hj:r.natAbs∈Ioc (N n) (K n):=mem_Ioc.2 ⟨by omega,by omega⟩
  by_cases h1:r.natAbs∈J p (N n) (K n) c1
  ·rw [rowQ_eval_zero hj fun h2 => h ⟨h1,h2⟩]; simp
  ·rw [rowQ_eval_zero hj h1]; simp
theorem PolyVGe_rowQ (c i:ℕ):PolyVGe p 0 (rowQ p n c i):=PolyVGe_intCast_poly _
theorem PolyVGe_numer (c1 i1 c2 i2:ℕ):PolyVGe p 0 (numer p n c1 i1 c2 i2):=by
 refine PolyVGe_pull _ ?_
 simpa using (((PolyVGe_D (p:=p) (N n)).pow 6).mul (PolyVGe_rowQ c1 i1)).mul (PolyVGe_rowQ c2 i2)
theorem p_not_mem_J {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2):p ∉ J p (N n) (K n) c:=by
 intro h
 have h1:=(mem_J.1 h).2
 have h2:(p:ℤ) ∣ (c:ℤ)^2:=by
  have:=dvd_sub (dvd_pow_self (p:ℤ) (by norm_num:2≠0)) h1
  rwa [sub_sub_cancel] at this
 have h3:=(Nat.prime_iff_prime_int.mp hp.out).dvd_of_dvd_pow h2
 have:=Int.le_of_dvd (by omega) h3
 omega
theorem rowQ_eval_zero_Hi {c i:ℕ} (hc:c≠0) (hi:el p n c ≤ i) {r:ℤ}
  (hr:r.natAbs∈Hi p n c):(rowQ p n c i).eval (-(r:ℚ)^2)=0:=by
 rw [rowQ,rowZ,qc,if_pos ⟨hc,hi⟩,Polynomial.map_mul,
  Polynomial.map_mul,eval_mul,eval_mul,
  Ec,eval_prod_vanish _ hr]
 simp
theorem VGe_rowQ_class {c i:ℕ} (hq : ¬(c≠0∧el p n c ≤ i)) {r:ℤ}
  (hc:(p:ℤ) ∣ r^2 - (c:ℤ)^2) :
  VGe p (kap c*i) ((rowQ p n c i).eval (-(r:ℚ)^2)):=by
 rw [rowQ,rowZ,qc,if_neg hq,Polynomial.map_mul,eval_mul]
 have h1:VGe p 0 (((Pc p n c).map (Int.castRingHom ℚ)).eval (-(r:ℚ)^2)) :=
  VGe_eval (PolyVGe_intCast_poly _) (by
   have:=VGe_intCast (p:=p) (-r^2); push_cast at this; exact this)
 have h2:(((X+C ((c:ℤ)^2))^i).map (Int.castRingHom ℚ)).eval (-(r:ℚ)^2) =
   (((((c:ℤ)^2 - r^2:ℤ)):ℚ))^i:=by
  rw [Polynomial.map_pow,Polynomial.map_add,map_X,map_C,eval_pow,eval_add,eval_X,eval_C,
   eq_intCast]
  push_cast; ring
 rw [h2]
 have h3:=(VGe_sq_sub_sq (p:=p) hc (x:=(c:ℤ)) (by simp)).pow i
 simpa [mul_comm] using h1.mul h3
variable {M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n<3*p) (hp2:p ≤ K n)
include hM hK hp1 hp2
theorem VGe_resid_class {U U':ℚ[X]} {r:ℤ} (hr:r∈RK (K n)) {c:ℕ} (hcm:c≤(p - 1)/2)
  (hc:(p:ℤ) ∣ r^2 - (c:ℤ)^2) {a b:ℕ}
  (hU:VGe p (kap c*a) (U.eval (-(r:ℚ)^2)))
  (hU':VGe p (kap c*b) (U'.eval (-(r:ℚ)^2))) :
  VGe p (Ecl p (N n) (K n) (fun _ => a) (fun _ => b) c+1)
   (resid (RK (K n)) (pull (Icc 1 (K n)) (D (N n)^6*U*U')) r):=by
 have hp2':=hyp_p2 hM hK hp1 hp2
 have hsq:=hyp_sq hM hK hp1 hp2
 have hsqd : ∀ z:ℤ,z≠0 → z.natAbs < p^2 → ¬(p:ℤ)^2 ∣ z:=by
  intro z hz hlt h
  have:=Int.natAbs_le_of_dvd_ne_zero h hz
  rw [Int.natAbs_pow,Int.natAbs_natCast] at this
  omega
 have hrI:=mem_Icc.1 (mem_erase.1 hr).2
 rw [resid,eval_derivative_poleProd hr,poleProd,eval_prod,div_eq_mul_inv]
 have hden:=VGe_inv_prod_sub (p:=p) ((RK (K n)).erase r) r fun s hs => by
  have hs':=mem_erase.1 hs
  have hsI:=mem_Icc.1 (mem_erase.1 hs'.2).2
  exact ⟨Ne.symm hs'.1,hsqd _ (sub_ne_zero.2 (Ne.symm hs'.1)) (by omega)⟩
 have hcard : #{s∈(RK (K n)).erase r | (p:ℤ) ∣ r - s}=kap c*Inner.ell p (K n) c - 1:=by
  rw [filter_erase,card_erase_of_mem (mem_filter.2 ⟨hr,by simp⟩),card_RK_dvd hp2' hcm hc]
 have hpos:1 ≤ kap c*Inner.ell p (K n) c:=by
  rw [← card_RK_dvd hp2' hcm hc]; exact card_pos.2 ⟨r,mem_filter.2 ⟨hr,by simp⟩⟩
 rw [hcard] at hden
 rw [eval_pull_entry]
 have h1:VGe p 0 ((-1:ℚ)^(Icc 1 (K n)).card):=by
  simpa using VGe_intCast (p:=p) ((-1)^(Icc 1 (K n)).card)
 have h:=((h1.mul (VGe_pow_five hc)).mul
  ((((VGe_eval_D (N:=N n) hc).pow 6).mul hU).mul hU')).mul hden
 simp only [eval_sub,eval_X,eval_C]
 refine h.mono (le_of_eq ?_)
 simp only [Ecl]
 push_cast [Nat.cast_sub hpos]
 ring
theorem entry_bound {c1 c2 i1 i2:ℕ} (hc1:c1≤(p - 1)/2) (hc2:c2≤(p - 1)/2) :
  PolyVGe p ((wt p n c1 i1+wt p n c2 i2+1)/2)
   (tauRL p (RK (K n)) (numer p n c1 i1 c2 i2)):=by
 have hp5:=hyp_p5 hM hK hp1 hp2
 have hp2':=hyp_p2 hM hK hp1 hp2
 have hsq:=hyp_sq hM hK hp1 hp2
 have hH : ∀ r∈RK (K n),VGe p (-5) (H5 (dd r)):=fun r hr => VGe_H5_dd_RK (by omega) hr
 have hw1:=wt_nonpos p n c1 i1
 have hw2:=wt_nonpos p n c2 i2
 by_cases hcc:c1=c2
 ·subst hcc
  by_cases hsm:c1≠0∧(el p n c1 ≤ i1 ∨ el p n c1 ≤ i2)
  ·
   refine (PolyVGe_tauRL_small hp5 (PolyVGe_numer c1 i1 c1 i2) fun r hr hne => ?_).mono
    (by omega)
   by_contra hge
   simp only [not_lt] at hge
   have hJ:r.natAbs∈J p (N n) (K n) c1:=by
    by_contra hJ; exact hne (numer_eval_zero hr fun h => hJ h.1)
   have hpr:r.natAbs≠p:=fun h => p_not_mem_J (Nat.one_le_iff_ne_zero.2 hsm.1) hc1
    (h ▸ hJ)
   have hHi:r.natAbs∈Hi p n c1:=mem_filter.2 ⟨hJ,by omega⟩
   apply hne
   rw [eval_numer]
   rcases hsm.2 with h | h
   ·rw [rowQ_eval_zero_Hi hsm.1 h hHi]; simp
   ·rw [rowQ_eval_zero_Hi hsm.1 h hHi]; simp
  ·
   have hq1 : ¬(c1≠0∧el p n c1 ≤ i1):=fun h => hsm ⟨h.1,Or.inl h.2⟩
   have hq2 : ¬(c1≠0∧el p n c1 ≤ i2):=fun h => hsm ⟨h.1,Or.inr h.2⟩
   refine PolyVGe_tauRL_perpole hp5 (PolyVGe_numer c1 i1 c1 i2) (by omega) (fun r hr => ?_) hH
   obtain ⟨c',hc'm,hc'⟩ := exists_sq_class hp2' r
   by_cases hcc':c'=c1
   ·rw [hcc'] at hc'
    have h:=VGe_resid_class hM hK hp1 hp2 hr hc1 hc' (VGe_rowQ_class hq1 hc')
     (VGe_rowQ_class hq2 hc')
    refine h.mono ?_
    have hN0:=hyp_ellN0 hM hK hp1 hp2
    have hK0:=ell_eq_zero_class (p:=p) (K n)
    simp only [Ecl,wt] at hw1 hw2 ⊢
    by_cases h0:c1=0
    ·subst h0
     simp only [↓reduceIte,kap,hN0,hK0] at hw1 hw2 ⊢
     push_cast
     omega
    ·have hi1:i1 < el p n c1:=by by_contra h; exact hq1 ⟨h0,by omega⟩
     have hi2:i2 < el p n c1:=by by_contra h; exact hq2 ⟨h0,by omega⟩
     simp only [h0,hi1,hi2, ↓reduceIte,kap] at hw1 hw2 ⊢
     push_cast
     omega
   ·have:resid (RK (K n)) (numer p n c1 i1 c1 i2) r=0:=by
     rw [resid,numer_eval_zero hr,zero_div]
     rintro ⟨h1,_⟩
     exact hcc' (sq_class_unique hc'm hc1 (by
      have:=dvd_sub hc' (mem_J.1 h1).2
      rw [Int.natCast_natAbs,sq_abs] at this
      rwa [show r^2 - (c':ℤ)^2 - (r^2 - (c1:ℤ)^2)=(c1:ℤ)^2 - (c':ℤ)^2 by
       ring,← dvd_neg,neg_sub] at this))
    rw [this]; exact VGe_zero _
 ·
  refine (PolyVGe_tauRL_small hp5 (PolyVGe_numer c1 i1 c2 i2) fun r hr hne => ?_).mono
   (by omega)
  exfalso
  apply hne
  refine numer_eval_zero hr fun ⟨h1,h2⟩ => ?_
  exact disjoint_left.1 (J_disjoint hc1 hc2 hcc) h1 h2
end Entries
section Correction
noncomputable def bil (ψ:ℚ[X] → ℚ[X]) (W:ℚ[X]) {m:ℕ} (b:Fin m → ℚ[X]) :
  Matrix (Fin m) (Fin m) ℚ[X] :=
 Matrix.of fun k l => ψ (W*b k*b l)
omit hp in
theorem bil_change (ψ:ℚ[X] → ℚ[X]) (hadd : ∀ A B,ψ (A+B)=ψ A+ψ B)
  (hC : ∀ c A,ψ (C c*A)=C c*ψ A) (W:ℚ[X]) {m:ℕ} (b:Fin m → ℚ[X])
  (hb : ∀ i,(b i).natDegree < m) :
  bil ψ W b=(coeffMat b).map C*bil ψ W (fun k => X^(k:ℕ)) *
   ((coeffMat b).map C).transpose:=by
 have h0:ψ 0=0:=by simpa using hC 0 0
 have hsum : ∀ {ι:Type} (s:Finset ι) (A:ι → ℚ[X]),ψ (∑ i∈s,A i) = ∑ i∈s,ψ (A i):=by
  intro ι s A
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,hadd,ih]
 ext i j:1
 simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply,bil,Matrix.of_apply,
  coeffMat]
 have e:W*b i*b j = ∑ l:Fin m, ∑ k:Fin m,C ((b i).coeff k)*(C ((b j).coeff l) *
   (W*X^(k:ℕ)*X^(l:ℕ))):=by
  conv_lhs => rw [eq_sum_coeff b hb i,eq_sum_coeff b hb j]
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  ring
 rw [e,hsum]
 refine sum_congr rfl fun l _ => ?_
 rw [hsum,sum_mul]
 refine sum_congr rfl fun k _ => ?_
 rw [hC,hC]
 ring
omit hp in
theorem mul_support {m r:ℕ} (B:Matrix (Fin m) (Fin m) ℚ) (L:Matrix (Fin m) (Fin m) ℚ[X])
  (e:Fin r ↪ Fin m) (hL : ∀ k l,L k l≠0 → k∈Set.range e∧l∈Set.range e) :
  B.map C*L*(B.map C).transpose =
   (B.submatrix id e).map C*L.submatrix e e*((B.submatrix id e).map C).transpose:=by
 have hsum : ∀ (f:Fin m → ℚ[X]),(∀ k,k ∉ Set.range e → f k=0) →
   ∑ k,f k = ∑ s,f (e s):=by
  intro f hf
  rw [← sum_map univ e f]
  refine (sum_subset (subset_univ _) fun k _ hk => hf k fun ⟨s,hs⟩ => hk ?_).symm
  exact mem_map.2 ⟨s,mem_univ _,hs⟩
 ext i j:1
 simp only [Matrix.mul_apply,Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
  id]
 rw [hsum (fun l => (∑ k,C (B i k)*L k l)*C (B j l)) fun l hl => ?_]
 ·refine sum_congr rfl fun s' _ => ?_
  congr 1
  exact hsum (fun k => C (B i k)*L k (e s')) fun k hk => by
   have:L k (e s')=0:=by
    by_contra h0; exact hk (hL _ _ h0).1
   simp [this]
 ·have : ∀ k,L k l=0:=fun k => by
   by_contra h0; exact hl (hL _ _ h0).2
  simp [this]
end Correction
section Sums
omit hp in
theorem class_sum (ℓ δ:ℕ) (hℓ1:2 ≤ ℓ) (hℓ2:ℓ≤6) (hδ:δ≤1) :
  ∑ i∈range (ℓ - δ),(if i < ℓ - 2 then min 0 (2*(i:ℤ)+6*δ - ℓ - 4) else 0) =
   if δ=0 then -7*((ℓ:ℤ) - 2)
   else if ℓ≤4 then -((ℓ:ℤ) - 2) else -2*((ℓ:ℤ) - 3):=by
 interval_cases ℓ <;> interval_cases δ <;> simp [sum_range_succ]
omit hp in
theorem class_zeros (ℓ δ:ℕ) (hℓ1:2 ≤ ℓ) (hℓ2:ℓ≤6) (hδ:δ≤1) :
  #((range (ℓ - δ)).filter fun i =>
   (if i < ℓ - 2 then min 0 (2*(i:ℤ)+6*δ - ℓ - 4) else 0)=0) =
   2 - δ+δ*((ℓ - 2)/2):=by
 interval_cases ℓ <;> interval_cases δ <;> decide
omit hp in
theorem zero_class_sum (mK:ℕ) (h1:1 ≤ mK) (h2:mK≤2) :
  ∑ i∈range mK,min 0 (4*(i:ℤ) - 2*mK+1)=if mK=1 then -1 else -3:=by
 interval_cases mK <;> simp [sum_range_succ]
omit hp in
theorem zero_class_zeros (mK:ℕ) (h1:1 ≤ mK) (h2:mK≤2) :
  #((range mK).filter fun i:ℕ => min 0 (4*(i:ℤ) - 2*mK+1)=0)=mK - 1:=by
 interval_cases mK <;> decide
end Sums
section Counting
theorem card_min {Nn v m:ℕ} (hN:Nn ≤ m) :
  #((Icc 1 m).filter fun c => c ≤ Nn∧c ≤ v)=min Nn v:=by
 have:(Icc 1 m).filter (fun c => c ≤ Nn∧c ≤ v)=Icc 1 (min Nn v):=by
  ext c; simp only [mem_filter,mem_Icc]; omega
 rw [this,Nat.card_Icc]; omega
theorem card_u {Nn v m:ℕ} (hN:Nn ≤ m) (hvp:v < p) :
  #((Icc 1 m).filter fun c => c ≤ Nn∧p - c ≤ v)=Nn+1 - (p - v):=by
 have:(Icc 1 m).filter (fun c => c ≤ Nn∧p - c ≤ v)=Icc (p - v) Nn:=by
  ext c; simp only [mem_filter,mem_Icc]; omega
 rw [this,Nat.card_Icc]
end Counting
section Sizes
variable {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n<3*p) (hp2:p ≤ K n)
include hM hK hp1 hp2
theorem Lr_eq {c:ℕ} :
  (Lr p n c:ℤ)=Inner.ell p (K n) c - Inner.ell p (N n) c:=by
 have:=ell_eq_add_card_J (p:=p) (c:=c) (show N n ≤ K n by simp only [N,K]; omega)
 simp only [Lr]; omega
theorem Lr_zero:Lr p n 0=K n/p:=by
 have h:=Lr_eq hM hK hp1 hp2 (c:=0)
 rw [hyp_ellN0 hM hK hp1 hp2,ell_eq_zero_class] at h
 omega
theorem ell_p {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2):Inner.ell p p c=2:=by
 have hp0:0 < p:=by have:=hyp_p5 hM hK hp1 hp2; omega
 rw [ell_exact (hyp_p2 hM hK hp1 hp2) hc hcm,Nat.div_self hp0,Nat.mod_self]
 have : ¬ p - c≤0:=by omega
 simp [this,show ¬ c≤0 by omega]
theorem el_eq {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  (el p n c:ℤ)=Inner.ell p (K n) c - 2:=by
 have hN:=hyp_N_lt hM hK hp1 hp2
 have hHi:Hi p n c=J p p (K n) c:=by
  ext j; simp only [Hi,mem_filter,mem_J]; omega
 have:=ell_eq_add_card_J (p:=p) (Nn:=p) (Kn:=K n) (c:=c) hp2
 rw [ell_p hM hK hp1 hp2 hc hcm,← hHi] at this
 simp only [el]; omega
theorem ell_K {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  Inner.ell p (K n) c=2*(K n/p)+(if c ≤ K n % p then 1 else 0) +
   (if p - c ≤ K n % p then 1 else 0) :=
 ell_exact (hyp_p2 hM hK hp1 hp2) hc hcm
theorem class_T {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  ∑ i∈range (Lr p n c),wt p n c i =
   if Inner.ell p (N n) c=0 then -7*((Inner.ell p (K n) c:ℤ) - 2)
   else if Inner.ell p (K n) c≤4 then -((Inner.ell p (K n) c:ℤ) - 2)
   else -2*((Inner.ell p (K n) c:ℤ) - 3):=by
 have hL:=Lr_eq hM hK hp1 hp2 (c:=c)
 have he:=el_eq hM hK hp1 hp2 hc hcm
 have hδ:=hyp_ellN hM hK hp1 hp2 hc hcm
 have hℓ:=ell_K hM hK hp1 hp2 hc hcm
 have hmK:=hyp_mK hM hK hp1 hp2
 have hℓ1:2 ≤ Inner.ell p (K n) c:=by rw [hℓ]; omega
 have hℓ2:Inner.ell p (K n) c≤6:=by rw [hℓ]; split_ifs <;> omega
 have hδ1:Inner.ell p (N n) c≤1:=by rw [hδ]; split_ifs <;> omega
 have:=class_sum _ _ hℓ1 hℓ2 hδ1
 rw [show Lr p n c=Inner.ell p (K n) c - Inner.ell p (N n) c by omega,← this]
 refine sum_congr rfl fun i _ => ?_
 simp only [wt,show c≠0 by omega, ↓reduceIte,show el p n c=Inner.ell p (K n) c - 2 by omega]
theorem class_Z {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  #((range (Lr p n c)).filter fun i => wt p n c i=0) =
   2 - Inner.ell p (N n) c+Inner.ell p (N n) c*((Inner.ell p (K n) c - 2)/2):=by
 have hL:=Lr_eq hM hK hp1 hp2 (c:=c)
 have he:=el_eq hM hK hp1 hp2 hc hcm
 have hδ:=hyp_ellN hM hK hp1 hp2 hc hcm
 have hℓ:=ell_K hM hK hp1 hp2 hc hcm
 have hmK:=hyp_mK hM hK hp1 hp2
 have hℓ1:2 ≤ Inner.ell p (K n) c:=by rw [hℓ]; omega
 have hℓ2:Inner.ell p (K n) c≤6:=by rw [hℓ]; split_ifs <;> omega
 have hδ1:Inner.ell p (N n) c≤1:=by rw [hδ]; split_ifs <;> omega
 have:=class_zeros _ _ hℓ1 hℓ2 hδ1
 rw [show Lr p n c=Inner.ell p (K n) c - Inner.ell p (N n) c by omega,← this]
 congr 1
 refine filter_congr fun i _ => ?_
 simp only [wt,show c≠0 by omega, ↓reduceIte,show el p n c=Inner.ell p (K n) c - 2 by omega]
theorem zero_T : ∑ i∈range (Lr p n 0),wt p n 0 i=if K n/p=1 then -1 else -3:=by
 have hmK:=hyp_mK hM hK hp1 hp2
 rw [Lr_zero hM hK hp1 hp2,← zero_class_sum _ hmK.1 hmK.2]
 simp [wt]
theorem zero_Z : #((range (Lr p n 0)).filter fun i => wt p n 0 i=0)=K n/p - 1:=by
 have hmK:=hyp_mK hM hK hp1 hp2
 rw [Lr_zero hM hK hp1 hp2,← zero_class_zeros _ hmK.1 hmK.2]
 simp [wt]
end Sizes
section Final
omit hp in
theorem sum_rows {β:Type*} [AddCommMonoid β] {k H:ℕ} {L:ℕ → ℕ}
  (h : ∑ c:Fin (k+1),L c=H) (f:ℕ → ℕ → β) :
  ∑ j:Fin H,f ((finSigmaFinEquiv.trans (finCongr h)).symm j).1
    ((finSigmaFinEquiv.trans (finCongr h)).symm j).2 =
   ∑ c∈range (k+1), ∑ i∈range (L c),f c i:=by
 rw [Equiv.sum_comp (finSigmaFinEquiv.trans (finCongr h)).symm
  (fun x:(Σ c:Fin (k+1),Fin (L c)) => f x.1 x.2),Fintype.sum_sigma,
  Fin.sum_univ_eq_sum_range (fun c => ∑ i:Fin (L c),f c i) (k+1)]
 exact sum_congr rfl fun c _ => Fin.sum_univ_eq_sum_range (fun i => f c i) (L c)
abbrev Row (p n:ℕ):=Σ c:Fin ((p - 1)/2+1),Fin (Lr p n c)
variable {n:ℕ}
def rowEquiv (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n):Row p n ≃ Fin (dim n) :=
 finSigmaFinEquiv.trans (finCongr h)
noncomputable def basZ (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) (k:Fin (dim n)) :
  ℤ[X] :=
 rowZ p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2
noncomputable def psiH (p n:ℕ) (A:ℚ[X]):ℚ[X] :=
 C (tauHigh p ((pull (Icc 1 (K n)) A) /ₘ poleProd (RK (K n))))
omit hp in
theorem psiH_add (A B:ℚ[X]):psiH p n (A+B)=psiH p n A+psiH p n B:=by
 simp only [psiH,pull_add,add_divByMonic,tauHigh_add,C_add]
omit hp in
theorem psiH_C_mul (c:ℚ) (A:ℚ[X]):psiH p n (C c*A)=C c*psiH p n A:=by
 have:pull (Icc 1 (K n)) (C c*A)=C c*pull (Icc 1 (K n)) A:=by
  rw [← smul_eq_C_mul,pull_smul,smul_eq_C_mul]
 simp only [psiH,this]
 rw [← smul_eq_C_mul,smul_divByMonic,smul_eq_C_mul,tauHigh_C_mul,C_mul]
variable {M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n<3*p) (hp2:p ≤ K n)
include hM hK hp1 hp2
theorem sum_Lr_fin : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n:=by
 rw [Fin.sum_univ_eq_sum_range (fun c => Lr p n c),sum_Lr (hyp_p2 hM hK hp1 hp2)]
 simp only [K,N,dim]; omega
theorem basZ_natDegree (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) (k:Fin (dim n)) :
  (basZ h k).natDegree < dim n:=by
 have hL:Lr p n ((rowEquiv h).symm k).1 ≤ K n - N n:=by
  have:=sum_Lr (n:=n) (hyp_p2 hM hK hp1 hp2)
  rw [← this]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 ((rowEquiv h).symm k).1.2)
 rw [basZ,natDegree_rowZ]
 have:=((rowEquiv h).symm k).2.2
 simp only [dim,K,N] at hL this ⊢
 omega
theorem basZ_independent (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) :
  LinearIndependent (ZMod p) fun k => (basZ h k).map (Int.castRingHom (ZMod p)):=by
 simp_rw [basZ,map_rowZ (hyp_p2 hM hK hp1 hp2)]
 exact (crtRow_linearIndependent _ rho_inj _).comp _ (rowEquiv h).symm.injective
theorem rN_le:(Outer.r p n).toNat ≤ dim n:=by
 have:=hyp_5N hM hK hp1 hp2
 simp only [Outer.r,dim,K,N] at this ⊢
 omega
theorem psiH_mono_eq_zero {k l:ℕ} (hk:k < dim n) (hl:l < dim n)
  (hkl:k < dim n - (Outer.r p n).toNat ∨ l < dim n - (Outer.r p n).toNat) :
  psiH p n (D (N n)^6*X^k*X^l)=0:=by
 have h5:=hyp_5N hM hK hp1 hp2
 rw [psiH,tauHigh_eq_zero,C_0]
 rw [natDegree_divByMonic _ (poleProd_monic _),natDegree_poleProd,card_RK]
 have h1:=Inner.natDegree_pull_le (Icc 1 (K n)) (D (N n)^6*X^k*X^l)
 have h2:(D (N n)^6*X^k*X^l).natDegree≤6*N n+k+l:=by
  refine natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add
   (natDegree_pow_le.trans (by rw [natDegree_D])) (natDegree_X_pow_le _)))
   (natDegree_X_pow_le _))
 simp only [Outer.r,dim,K,N] at h1 h2 h5 hk hl hkl ⊢
 omega
end Final
section Assembly
variable {n:ℕ}
noncomputable def basQ (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) (k:Fin (dim n)) :
  ℚ[X] :=
 (basZ h k).map (Int.castRingHom ℚ)
noncomputable def Amat (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) :
  Matrix (Fin (dim n)) (Fin (dim n)) ℚ[X] :=
 Matrix.of fun k l => tauRL p (RK (K n)) (numer p n ((rowEquiv h).symm k).1
  ((rowEquiv h).symm k).2 ((rowEquiv h).symm l).1 ((rowEquiv h).symm l).2)
def emb {r H:ℕ} (hr:r ≤ H):Fin r ↪ Fin H :=
 ⟨fun s => ⟨H - r+s,by have:=s.2; omega⟩,fun s s' h => by
  simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩
theorem gram_eq (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) :
  gram (D (N n)^6) (Icc 1 (K n)) (basQ h) =
   Amat h+C ((p:ℚ)⁻¹) • bil (psiH p n) (D (N n)^6) (basQ h):=by
 ext k l:1
 simp only [gram,bil,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Amat,
  psiH,numer,rowQ,basQ,basZ]
 rw [muX_eq_tauR _ _ (by simp),poleSet_Icc,tauR_eq_tauRL (p:=p),C_mul]
variable {M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n<3*p) (hp2:p ≤ K n)
include hM hK hp1 hp2
theorem basQ_natDegree (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) (k:Fin (dim n)) :
  (basQ h k).natDegree < dim n:=by
 rw [basQ,natDegree_map_eq_of_injective (RingHom.injective_int _)]
 exact basZ_natDegree hM hK hp1 hp2 h k
theorem bil_factor (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) :
  bil (psiH p n) (D (N n)^6) (basQ h) =
   ((coeffMat (basQ h)).submatrix id (emb (rN_le hM hK hp1 hp2))).map C *
    (bil (psiH p n) (D (N n)^6) fun k:Fin (dim n) => X^(k:ℕ)).submatrix
     (emb (rN_le hM hK hp1 hp2)) (emb (rN_le hM hK hp1 hp2)) *
    (((coeffMat (basQ h)).submatrix id (emb (rN_le hM hK hp1 hp2))).map C).transpose:=by
 rw [← mul_support _ _ _ fun k l hkl => ?_]
 ·exact bil_change _ psiH_add psiH_C_mul _ _ (basQ_natDegree hM hK hp1 hp2 h)
 ·have hrN:=rN_le hM hK hp1 hp2
  by_contra hne
  simp only [Set.mem_range,not_and_or,not_exists] at hne
  apply hkl
  simp only [bil,Matrix.of_apply]
  refine psiH_mono_eq_zero hM hK hp1 hp2 k.2 l.2 ?_
  rcases hne with h' | h'
  ·left; by_contra hk
   exact h' ⟨(k:ℕ) - (dim n - (Outer.r p n).toNat),by omega⟩
    (Fin.ext (show dim n - (Outer.r p n).toNat+((k:ℕ) - (dim n - (Outer.r p n).toNat)) =
     (k:ℕ) by omega))
  ·right; by_contra hl
   exact h' ⟨(l:ℕ) - (dim n - (Outer.r p n).toNat),by omega⟩
    (Fin.ext (show dim n - (Outer.r p n).toNat+((l:ℕ) - (dim n - (Outer.r p n).toNat)) =
     (l:ℕ) by omega))
theorem PolyVGe_bil_mono (k l:Fin (dim n)) :
  PolyVGe p 0 (bil (psiH p n) (D (N n)^6) (fun k:Fin (dim n) => X^(k:ℕ)) k l):=by
 have hp5:=hyp_p5 hM hK hp1 hp2
 simp only [bil,Matrix.of_apply,psiH]
 refine PolyVGe_C (VGe_tauHigh hp5 (PolyVGe_divByMonic (PolyVGe_pull _ ?_)
  (PolyVGe_poleProd _) (poleProd_monic _)))
 have:=((PolyVGe_D (p:=p) (N n)).pow 6).mul (((PolyVGe_X (p:=p)).pow (k:ℕ)).mul
  ((PolyVGe_X (p:=p)).pow (l:ℕ)))
 simp only [mul_zero,add_zero] at this
 rwa [← mul_assoc] at this
theorem VGe_coeff_basQ (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) (k:Fin (dim n))
  (i:ℕ):VGe p 0 ((basQ h k).coeff i):=by
 rw [basQ,coeff_map,eq_intCast]
 exact VGe_intCast _
theorem det_bound (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) :
  PolyVGe p (∑ k,wt p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2 -
    min ((Outer.r p n).toNat:ℤ)
     (#{k | wt p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2=0}:ℕ))
   (gram (D (N n)^6) (Icc 1 (K n)) (basQ h)).det:=by
 have hp5:=hyp_p5 hM hK hp1 hp2
 rw [gram_eq,bil_factor hM hK hp1 hp2]
 refine lemma42 _ _ _ _ (fun k => wt_nonpos _ _ _ _) (fun k l => ?_) (fun k s => ?_)
  (fun s s' => ?_)
 ·exact entry_bound hM hK hp1 hp2 (Nat.lt_succ_iff.1 ((rowEquiv h).symm k).1.2)
   (Nat.lt_succ_iff.1 ((rowEquiv h).symm l).1.2)
 ·exact VGe_coeff_basQ hM hK hp1 hp2 h k _
 ·exact PolyVGe_bil_mono hM hK hp1 hp2 _ _
theorem class_facts {c:ℕ} (hc:1 ≤ c) (hcm:c≤(p - 1)/2) :
  (∑ i∈range (Lr p n c),wt p n c i =
   -7*(Inner.ell p (K n) c:ℤ)+14 +
    (if K n/p=1 then 6 else 5)*((if c ≤ N n then 1 else 0)*(Inner.ell p (K n) c:ℤ)) +
     (if K n/p=1 then -12 else -8)*(if c ≤ N n then 1 else 0)) ∧
  ((#((range (Lr p n c)).filter fun i => wt p n c i=0):ℕ):ℤ) ≤
   2+((K n/p:ℕ) - 2:ℤ)*(if c ≤ N n then 1 else 0) +
    (if c ≤ N n then 1 else 0)*(if p - c ≤ K n % p then 1 else 0):=by
 have hT:=class_T hM hK hp1 hp2 hc hcm
 have hZ:=class_Z hM hK hp1 hp2 hc hcm
 have hδ:=hyp_ellN hM hK hp1 hp2 hc hcm
 have hℓ:=ell_K hM hK hp1 hp2 hc hcm
 have hmK:=hyp_mK hM hK hp1 hp2
 rw [hT,hZ,hδ,hℓ]
 have hmK':K n/p=1 ∨ K n/p=2:=by omega
 constructor
 ·rcases hmK' with h | h <;> rw [h] <;> split_ifs <;> push_cast <;> omega
 ·rcases hmK' with h | h <;> rw [h] <;> split_ifs <;> push_cast
theorem gamma_le (h : ∑ c:Fin ((p - 1)/2+1),Lr p n c=dim n) :
  gammaOut p n ≤ ∑ k,wt p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2 -
   min ((Outer.r p n).toNat:ℤ)
    (#{k | wt p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2=0}:ℕ):=by
 have hp2':=hyp_p2 hM hK hp1 hp2
 have hmK:=hyp_mK hM hK hp1 hp2
 have htwo:=two_mul_sub_one_div_two (hyp_p2 hM hK hp1 hp2)
 have hNm:=hyp_N_le_m hM hK hp1 hp2
 have hNp:=hyp_N_lt hM hK hp1 hp2
 have hp0:0 < p:=by have:=hyp_p5 hM hK hp1 hp2; omega
 have hvp:K n % p < p:=Nat.mod_lt _ hp0
 have hKv:K n=p*(K n/p)+K n % p:=(Nat.div_add_mod _ _).symm
 set S:=Icc 1 ((p - 1)/2)
 have hcard : #S=(p - 1)/2:=by simp [S]
 have hS : ∑ k,wt p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2 =
   ∑ i∈range (Lr p n 0),wt p n 0 i + ∑ c∈S, ∑ i∈range (Lr p n c),wt p n c i:=by
  rw [rowEquiv,sum_rows h (wt p n),sum_range_succ',add_comm]
  congr 1
  exact Inner.sum_range_shift (fun c => ∑ i∈range (Lr p n c),wt p n c i) _
 have hZ:((#{k | wt p n ((rowEquiv h).symm k).1 ((rowEquiv h).symm k).2=0}:ℕ):ℤ) =
   ((#((range (Lr p n 0)).filter fun i => wt p n 0 i=0):ℕ):ℤ) +
    ∑ c∈S,((#((range (Lr p n c)).filter fun i => wt p n c i=0):ℕ):ℤ):=by
  have e:=sum_rows (β:=ℤ) h fun c i => if wt p n c i=0 then 1 else 0
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  simp only [Nat.cast_one]
  rw [← rowEquiv] at e
  rw [e,sum_range_succ',add_comm]
  congr 1
  ·simp [sum_boole]
  ·rw [← Inner.sum_range_shift (fun c => ((#((range (Lr p n c)).filter
    fun i => wt p n c i=0):ℕ):ℤ)) _]
   refine sum_congr rfl fun c _ => ?_
   simp [sum_boole]
 have hcls:=fun c (hc:c∈S) =>
  class_facts hM hK hp1 hp2 (mem_Icc.1 hc).1 (mem_Icc.1 hc).2
 have hsumℓ:=sum_ell_classes (p:=p) hp2' (K n)
 have hsumδ:=sum_ell_classes (p:=p) hp2' (N n)
 rw [Nat.div_eq_of_lt (by omega:N n < p),Nat.sub_zero] at hsumδ
 have hδeq : ∀ c∈S,Inner.ell p (N n) c=if c ≤ N n then 1 else 0 :=
  fun c hc => hyp_ellN hM hK hp1 hp2 (mem_Icc.1 hc).1 (mem_Icc.1 hc).2
 have hℓeq : ∀ c∈S,Inner.ell p (K n) c=2*(K n/p) +
   (if c ≤ K n % p then 1 else 0)+(if p - c ≤ K n % p then 1 else 0) :=
  fun c hc => ell_K hM hK hp1 hp2 (mem_Icc.1 hc).1 (mem_Icc.1 hc).2
 have hA1 : ∑ c∈S,(Inner.ell p (K n) c:ℤ)=K n - (K n/p:ℕ):=by
  rw [← Nat.cast_sum,show S=Inner.classes p from rfl,hsumℓ,
   Nat.cast_sub (Nat.div_le_self _ _)]
 have hA2 : ∑ c∈S,(if c ≤ N n then 1 else 0:ℤ)=N n:=by
  calc
   ∑ c∈S,(if c ≤ N n then 1 else 0:ℤ)
    = ∑ c∈Inner.classes p,(Inner.ell p (N n) c:ℤ) :=
     sum_congr rfl fun c hc => by rw [hδeq c hc]; split_ifs <;> simp
   _=N n:=by exact_mod_cast hsumδ
 have hA4 : ∑ c∈S,((if c ≤ N n then 1 else 0:ℤ) *
   (if p - c ≤ K n % p then 1 else 0))=((N n+1 - (p - K n % p):ℕ):ℤ):=by
  rw [← card_u hNm hvp,card_eq_sum_ones,Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h1:c ≤ N n <;> by_cases h2:p - c ≤ K n % p <;> simp [h1,h2]
 have hA5 : ∑ c∈S,((if c ≤ N n then 1 else 0:ℤ) *
   (if c ≤ K n % p then 1 else 0))=(min (N n) (K n % p):ℕ):=by
  rw [← card_min hNm,card_eq_sum_ones,Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun c _ => ?_
  by_cases h1:c ≤ N n <;> by_cases h2:c ≤ K n % p <;> simp [h1,h2]
 have hA3 : ∑ c∈S,((if c ≤ N n then 1 else 0:ℤ)*(Inner.ell p (K n) c:ℤ)) =
   2*(K n/p:ℕ)*N n+(min (N n) (K n % p):ℕ) +
    ((N n+1 - (p - K n % p):ℕ):ℤ):=by
  rw [← hA4,← hA5,← hA2,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  rw [hℓeq c hc]; push_cast; ring
 have hT : ∑ c∈S, ∑ i∈range (Lr p n c),wt p n c i =
   -7*(K n - (K n/p:ℕ):ℤ)+14*((p - 1)/2:ℕ) +
    (if K n/p=1 then 6 else 5)*(2*(K n/p:ℕ)*N n+(min (N n) (K n % p):ℕ) +
     ((N n+1 - (p - K n % p):ℕ):ℤ))+(if K n/p=1 then -12 else -8)*N n:=by
  rw [sum_congr rfl fun c hc => (hcls c hc).1,sum_add_distrib,sum_add_distrib,
   sum_add_distrib,sum_const,hcard,nsmul_eq_mul,← mul_sum,← mul_sum,← mul_sum,hA1,hA3,
   hA2]
  push_cast; ring
 have hZc : ∑ c∈S,((#((range (Lr p n c)).filter fun i => wt p n c i=0):ℕ):ℤ) ≤
   2*((p - 1)/2:ℕ)+(((K n/p:ℕ):ℤ) - 2)*N n +
    ((N n+1 - (p - K n % p):ℕ):ℤ):=by
  refine (sum_le_sum fun c hc => (hcls c hc).2).trans (le_of_eq ?_)
  rw [sum_add_distrib,sum_add_distrib,sum_const,hcard,nsmul_eq_mul,← mul_sum,hA2,hA4]
  push_cast; ring
 have hZ0:=zero_Z hM hK hp1 hp2 (n:=n)
 have hT0:=zero_T hM hK hp1 hp2 (n:=n)
 rw [hS,hZ,hT0,hT]
 simp only [gammaOut,show ¬ K n < p by omega, ↓reduceIte,Outer.t,Outer.u,Outer.v,Outer.r]
 rcases (show K n/p=1 ∨ K n/p=2 by omega) with hm | hm
 ·rw [hm] at hKv hZ0 hZc ⊢
  have hK2:K n<2*p:=by omega
  simp only [hK2, ↓reduceIte] at ⊢
  push_cast at hZ0 hZc ⊢
  clear hS hZ hcls hδeq hℓeq hA1 hA2 hA3 hA4 hA5 hT hsumℓ hsumδ
  omega
 ·rw [hm] at hKv hZ0 hZc ⊢
  have hK2 : ¬ K n<2*p:=by omega
  simp only [hK2,show (2:ℕ)≠1 by omega, ↓reduceIte] at ⊢
  push_cast at hZ0 hZc ⊢
  clear hS hZ hcls hδeq hℓeq hA1 hA2 hA3 hA4 hA5 hT hsumℓ hsumδ
  omega
theorem outer_bound':PolyVGe p (gammaOut p n) (Δ n):=by
 have hsum:=sum_Lr_fin hM hK hp1 hp2
 obtain ⟨h0,hB⟩ := unimodular_of_independent (p:=p) (basZ hsum)
  (basZ_natDegree hM hK hp1 hp2 hsum) (basZ_independent hM hK hp1 hp2 hsum)
 exact PolyVGe_Δ_of_gram (basQ hsum) (basQ_natDegree hM hK hp1 hp2 hsum) h0 hB
  ((det_bound hM hK hp1 hp2 hsum).mono (gamma_le hM hK hp1 hp2 hsum))
end Assembly
end Outer
end Zeta5
end

-- SmallPrimeBound
section
open Polynomial Finset
namespace Zeta5
theorem prod_range_eq_prod_Ioc (a:ℤ) (n:ℕ) :
  ∏ j∈range n,(((a+n:ℤ):ℚ) - j) = ∏ k∈Ioc a (a+n),(k:ℚ):=by
 refine prod_nbij' (fun j => a+n - j) (fun k => (a+n - k).toNat) ?_ ?_ ?_ ?_ ?_
 ·intro j hj; simp only [mem_range,mem_Ioc] at hj ⊢; omega
 ·intro k hk; simp only [mem_range,mem_Ioc] at hk ⊢; omega
 ·intro j hj; simp only [mem_range] at hj; omega
 ·intro k hk; simp only [mem_Ioc] at hk; omega
 ·intro j _; push_cast; ring
theorem prod_Ioc_eq_factorial_mul (a:ℤ) (n:ℕ) :
  ∏ k∈Ioc a (a+n),(k:ℚ)=n.factorial*(Ring.choose (a+n) n:ℤ):=by
 rw [← binomP_eval_int,binomP,eval_mul,eval_C,descPochhammer_eval_eq_prod_range,
  prod_range_eq_prod_Ioc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
variable {p:ℕ} [Fact p.Prime]
theorem VGe_prod_Ioc_div (a:ℤ) (n:ℕ) :
  VGe p 0 ((∏ k∈Ioc a (a+n),(k:ℚ))/n.factorial):=by
 rw [prod_Ioc_eq_factorial_mul,mul_div_cancel_left₀ _ (by positivity)]
 exact VGe_intCast _
theorem VGe_D_div (N:ℕ) (y:ℤ) :
  VGe p 0 ((D N).eval (-(y:ℚ)^2)/(N.factorial:ℚ)^2):=by
 have h1 : ∏ j∈Icc 1 N,((j:ℚ)+y) = ∏ k∈Ioc y (y+N),(k:ℚ):=by
  refine prod_nbij' (fun j => y+j) (fun k => (k - y).toNat) ?_ ?_ ?_ ?_ ?_
  ·intro j hj; simp only [mem_Icc,mem_Ioc] at hj ⊢; omega
  ·intro k hk; simp only [mem_Icc,mem_Ioc] at hk ⊢; omega
  ·intro j _; simp
  ·intro k hk; simp only [mem_Ioc] at hk; omega
  ·intro j _; push_cast; ring
 have h2 : ∏ j∈Icc 1 N,((j:ℚ) - y) = ∏ k∈Ioc (-y) (-y+N),(k:ℚ):=by
  refine prod_nbij' (fun j => j - y) (fun k => (k+y).toNat) ?_ ?_ ?_ ?_ ?_
  ·intro j hj; simp only [mem_Icc,mem_Ioc] at hj ⊢; omega
  ·intro k hk; simp only [mem_Icc,mem_Ioc] at hk ⊢; omega
  ·intro j _; simp
  ·intro k hk; simp only [mem_Ioc] at hk; omega
  ·intro j _; push_cast; ring
 have:(D N).eval (-(y:ℚ)^2)/(N.factorial:ℚ)^2 =
   ((∏ k∈Ioc (-y) (-y+N),(k:ℚ))/N.factorial) *
    ((∏ k∈Ioc y (y+N),(k:ℚ))/N.factorial):=by
  rw [← h1,← h2,D,poleDen,eval_prod,div_mul_div_comm,← sq,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp only [eval_add,eval_X,eval_C]
  ring
 rw [this]
 simpa using (VGe_prod_Ioc_div (p:=p) (-y) N).mul (VGe_prod_Ioc_div (p:=p) y N)
noncomputable def qb (i:ℕ):ℚ[X] :=
 if i=0 then 1 else C ((-1)^i*2/((2*i).factorial:ℚ))*X*D (i - 1)
theorem natDegree_qb (i:ℕ):(qb i).natDegree ≤ i:=by
 unfold qb
 split_ifs with hi
 ·simp
 ·refine (natDegree_mul_le).trans ?_
  rw [natDegree_D]
  have:(C ((-1:ℚ)^i*2/((2*i).factorial:ℚ))*X).natDegree≤1 :=
   (natDegree_C_mul_le _ _).trans natDegree_X_le
  omega
theorem coeff_qb (i:ℕ) :
  (qb i).coeff i=if i=0 then 1 else (-1)^i*2/((2*i).factorial:ℚ):=by
 unfold qb
 split_ifs with hi
 ·subst hi; simp
 ·obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i - 1,by omega⟩
  rw [mul_assoc,coeff_C_mul,coeff_X_mul,Nat.add_sub_cancel]
  have h:=(D_monic j).coeff_natDegree
  rw [natDegree_D] at h
  rw [h,mul_one]
theorem prod_centered (y:ℤ) (i:ℕ) :
  ∏ k∈Ioc (y - i - 1) (y+i),(k:ℚ)=y * ∏ j∈Icc 1 i,((y:ℚ)^2 - (j:ℚ)^2):=by
 induction i with
 | zero =>
  have:Ioc (y - (0:ℕ) - 1) (y+(0:ℕ))={y}:=by
   ext k; simp only [mem_Ioc,mem_singleton]; push_cast; omega
  rw [this]; simp
 | succ i ih =>
  have hs:Ioc (y - (i+1:ℕ) - 1) (y+(i+1:ℕ)) =
    insert (y - i - 1) (insert (y+i+1) (Ioc (y - i - 1) (y+i))):=by
   ext k; simp only [mem_Ioc,mem_insert]; push_cast; omega
  rw [hs,prod_insert (by simp only [mem_insert,mem_Ioc]; omega),
   prod_insert (by simp only [mem_Ioc]; omega),ih,prod_Icc_succ_top (by omega)]
  push_cast
  ring
theorem VGe_qb (i:ℕ) (y:ℤ):VGe p 0 ((qb i).eval (-(y:ℚ)^2)):=by
 rcases i with _ | i
 ·simpa [qb] using VGe_one (p:=p)
 have hD:(D i).eval (-(y:ℚ)^2)=(-1)^i * ∏ j∈Icc 1 i,((y:ℚ)^2 - (j:ℚ)^2):=by
  rw [D,poleDen,eval_prod,show ((-1:ℚ)^i)=(-1) ^ #(Icc 1 i) by simp,← prod_neg]
  refine prod_congr rfl fun j _ => ?_
  simp only [eval_add,eval_X,eval_C]
  ring
 have e1 : ∏ k∈Ioc (y - i - 1) (y - i - 1+(2*(i+1):ℕ)),(k:ℚ) =
   ((y:ℚ)+i+1) * ∏ k∈Ioc (y - i - 1) (y+i),(k:ℚ):=by
  rw [show y - i - 1+((2*(i+1):ℕ):ℤ)=y+i+1 by push_cast; ring,
   show Ioc (y - i - 1) (y+i+1)=insert (y+i+1) (Ioc (y - i - 1) (y+i)) by
    ext k; simp only [mem_Ioc,mem_insert]; omega,
   prod_insert (by simp only [mem_Ioc]; omega)]
  push_cast; ring
 have e2 : ∏ k∈Ioc (y - i - 2) (y - i - 2+(2*(i+1):ℕ)),(k:ℚ) =
   ((y:ℚ) - i - 1) * ∏ k∈Ioc (y - i - 1) (y+i),(k:ℚ):=by
  rw [show y - i - 2+((2*(i+1):ℕ):ℤ)=y+i by push_cast; ring,
   show Ioc (y - i - 2) (y+i)=insert (y - i - 1) (Ioc (y - i - 1) (y+i)) by
    ext k; simp only [mem_Ioc,mem_insert]; omega,
   prod_insert (by simp only [mem_Ioc]; omega)]
  push_cast; ring
 have hc:=prod_centered y i
 have:(qb (i+1)).eval (-(y:ℚ)^2) =
   (∏ k∈Ioc (y - i - 1) (y - i - 1+(2*(i+1):ℕ)),(k:ℚ)) /
     ((2*(i+1)).factorial:ℚ) +
    (∏ k∈Ioc (y - i - 2) (y - i - 2+(2*(i+1):ℕ)),(k:ℚ)) /
     ((2*(i+1)).factorial:ℚ):=by
  have hq:qb (i+1)=C ((-1)^(i+1)*2/((2*(i+1)).factorial:ℚ))*X*D i:=by
   simp [qb]
  rw [e1,e2,← add_div,← add_mul,hq,eval_mul,eval_mul,eval_C,eval_X,hD]
  rw [hc]
  have hsq:((-1:ℚ)^(i+1))*(-1)*(-1)^i=1:=by
   rw [← pow_succ,← pow_add,show i+1+1+i=2*(i+1) by ring,pow_mul]; norm_num
  field_simp
  linear_combination (2*(y:ℚ)^2 * ∏ j∈Icc 1 i,((y:ℚ)^2 - (j:ℚ)^2))*hsq
 rw [this]
 exact (VGe_prod_Ioc_div _ _).add (VGe_prod_Ioc_div _ _)
noncomputable def qbasis (n:ℕ):Fin (dim n) → ℚ[X]:=fun i => qb i
noncomputable def cK (n:ℕ):ℚ:=((K n).factorial:ℚ)^2/((N n).factorial:ℚ)^12
theorem prod_range_eq_prod_Icc (f:ℕ → ℚ) (hf:f 0=1) (h:ℕ) :
  ∏ i∈range h,f i = ∏ i∈Icc 1 (h - 1),f i:=by
 induction h with
 | zero => simp
 | succ h ih =>
  rw [prod_range_succ,ih]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  ·simp [hf]
  ·rw [show h+1 - 1=(h - 1)+1 by omega,prod_Icc_succ_top (by omega),
    Nat.sub_add_cancel hh]
theorem det_qbasis (n:ℕ):(coeffMat (qbasis n)).det^2*cK n^dim n=S n:=by
 rw [det_coeffMat_of_triangular (qbasis n) fun i => natDegree_qb i,← prod_pow]
 simp only [qbasis,coeff_qb]
 rw [Fin.prod_univ_eq_prod_range (fun i => (if i=0 then (1:ℚ) else
   (-1)^i*2/((2*i).factorial:ℚ))^2) (dim n),
  prod_range_eq_prod_Icc _ (by simp)]
 have : ∀ i∈Icc 1 (dim n - 1),(if i=0 then (1:ℚ) else
   (-1)^i*2/((2*i).factorial:ℚ))^2=4/((2*i).factorial:ℚ)^2:=by
  intro i hi
  have hi0:i≠0:=by have:=(mem_Icc.1 hi).1; omega
  simp only [hi0, ↓reduceIte]
  rw [div_pow,mul_pow,← pow_mul,
   mul_comm i 2,pow_mul]
  norm_num
 rw [prod_congr rfl this,prod_div_distrib,prod_const,Nat.card_Icc,S,cK,div_pow,← pow_mul,
  ← pow_mul]
 push_cast
 field_simp
theorem natDegree_qbasis_lt (n:ℕ) (i:Fin (dim n)):(qbasis n i).natDegree < dim n :=
 (natDegree_qb i).trans_lt i.2
theorem F_eq_det (n:ℕ) :
  F n=(gram (C (cK n)*D (N n)^6) (Icc 1 (K n)) (qbasis n)).det:=by
 have h1:gram (C (cK n)*D (N n)^6) (Icc 1 (K n)) (qbasis n) =
   C (cK n) • gram (D (N n)^6) (Icc 1 (K n)) (qbasis n):=by
  ext i j:1
  simp only [gram,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,muX_C_mul]
 rw [h1,Matrix.det_smul,det_gram_change _ _ _ (natDegree_qbasis_lt n),← G_eq_gram,← Δ,F,
  Fintype.card_fin,← det_qbasis]
 simp only [map_mul,map_pow]
 ring
variable {p:ℕ} [Fact p.Prime]
theorem pull_C_mul (S:Finset ℕ) (c:ℚ) (A:ℚ[X]):pull S (C c*A)=C c*pull S A:=by
 rw [← smul_eq_C_mul,pull_smul,smul_eq_C_mul]
theorem entry_bound {n:ℕ} (i j:Fin (dim n)) :
  PolyVGe p (-6*Nat.log p (5*K n))
   (gram (C (cK n)*D (N n)^6) (Icc 1 (K n)) (qbasis n) i j):=by
 have hn:1 ≤ n:=by have:=i.2; simp only [dim] at this; omega
 have hK:1 ≤ K n:=by simp only [K]; omega
 set B:=C (((N n).factorial:ℚ)^12)⁻¹*D (N n)^6*qb i*qb j
 have hA:C (cK n)*D (N n)^6*qbasis n i*qbasis n j =
   C (((K n).factorial:ℚ)^2)*B:=by
  simp only [B,qbasis,cK,div_eq_mul_inv,C_mul]; ring
 simp only [gram,Matrix.of_apply]
 rw [hA,muX_eq_tauR _ _ (by simp),pull_C_mul,poleSet_Icc]
 refine lemma33 hK _ ?_ fun y => ?_
 ·
  have h1:(C (((N n).factorial:ℚ)^12)⁻¹*D (N n)^6).natDegree≤6*N n :=
   (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by rw [natDegree_D]))
  have h2:=(natDegree_mul_le (p:=C (((N n).factorial:ℚ)^12)⁻¹*D (N n)^6)
   (q:=qb i)).trans (add_le_add h1 (natDegree_qb i))
  have hB:B.natDegree≤6*N n+i+j :=
   (natDegree_mul_le (q:=qb j)).trans (add_le_add h2 (natDegree_qb j))
  have hcomp:(B.comp (-X^2)).natDegree≤2*(6*N n+i+j):=by
   refine natDegree_comp_le.trans ?_
   have:(-X^2:ℚ[X]).natDegree=2:=by simp
   rw [this]; nlinarith
  have hpull:(pull (Icc 1 (K n)) B).natDegree≤5+2*(6*N n+i+j):=by
   rw [pull]
   refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) hcomp)
   simp
  have hi:=i.2
  have hj:=j.2
  simp only [dim,N,K] at hpull hi hj ⊢
  omega
 ·have hv:(pull (Icc 1 (K n)) B).eval (y:ℚ) =
    (((-1:ℤ) ^ #(Icc 1 (K n))*y^5:ℤ):ℚ) *
     (((D (N n)).eval (-(y:ℚ)^2)/((N n).factorial:ℚ)^2)^6 *
      ((qb i).eval (-(y:ℚ)^2)*(qb j).eval (-(y:ℚ)^2))):=by
   simp only [pull,B,eval_mul,eval_C,eval_pow,eval_X,eval_comp,eval_neg]
   push_cast
   field_simp
  rw [hv]
  have:=(VGe_intCast (p:=p) ((-1:ℤ) ^ #(Icc 1 (K n))*y^5)).mul
   (((VGe_D_div (p:=p) (N n) y).pow 6).mul ((VGe_qb (p:=p) i y).mul (VGe_qb (p:=p) j y)))
  simpa using this
theorem smallPrime_bound' (n:ℕ) :
  PolyVGe p (-6*dim n*Nat.log p (5*K n) - dim n*padicValNat p 24) (F n):=by
 rw [F_eq_det]
 have h:=PolyVGe_det (p:=p) (gram (C (cK n)*D (N n)^6) (Icc 1 (K n)) (qbasis n))
  (fun _ => -6*Nat.log p (5*K n)) (fun _ _ => -6*Nat.log p (5*K n))
  (fun _ _ => by ring_nf; rfl)
  fun i j => entry_bound i j
 refine h.mono ?_
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have:(0:ℤ) ≤ dim n*padicValNat p 24:=by positivity
 linarith
end Zeta5
end

-- LocalBounds
section
namespace Zeta5
theorem smallPrime_bound (p n:ℕ) [Fact p.Prime] :
  PolyVGe p (-6*dim n*Nat.log p (5*K n) - dim n*padicValNat p 24) (F n) :=
 smallPrime_bound' n
theorem inner_bound {p n M:ℕ} [Fact p.Prime] (hM:40 ≤ M) (hK:200*M^2 ≤ K n)
  (hp1:K n < p*M) (hp2:3*p ≤ K n):PolyVGe p (Inner.gammaIn p n M) (Δ n) :=
 Inner.inner_bound' hM hK hp1 hp2
theorem outer_bound {p n M:ℕ} [Fact p.Prime] (hM:40 ≤ M) (hK:200*M^2 ≤ K n)
  (hp1:K n<3*p) (hp2:p ≤ K n):PolyVGe p (Outer.gammaOut p n) (Δ n) :=
 Outer.outer_bound' hM hK hp1 hp2
theorem big_bound {p n:ℕ} [Fact p.Prime] (hp:K n < p):PolyVGe p 0 (Δ n) :=
 big_bound' hp
end Zeta5
end

-- Integrality
section
open Polynomial Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
theorem VGe_prime_zpow_of_ne {q:ℕ} (hq:q.Prime) (hpq:q≠p) (k:ℤ) :
  VGe p 0 ((q:ℚ)^k):=by
 refine VGe_of_padicValRat fun _ => ?_
 have:Fact q.Prime := ⟨hq⟩
 rw [padicValRat.zpow,padicValRat.of_nat,padicValNat_primes hpq.symm]
 simp
theorem VGe_normFactor (n M:ℕ) :
  VGe p (if p≤2*dim n then -Lexp p n M else 0) (normFactor n M):=by
 set s:=(Finset.range (2*dim n+1)).filter Nat.Prime
 have h:=VGe_prod (p:=p) s (w:=fun q => if q=p then -Lexp p n M else 0)
  (f:=fun q => (q:ℚ)^(-Lexp q n M)) fun q hq => by
   split_ifs with hqp
   ·subst hqp; exact VGe_p_pow _
   ·exact VGe_prime_zpow_of_ne (mem_filter.1 hq).2 hqp _
 rw [sum_ite_eq' s p] at h
 have hmem:p∈s↔p≤2*dim n:=by
  simp only [s,mem_filter,mem_range,hp.out,and_true]; omega
 simp only [hmem] at h
 exact h
theorem VGe_div_nat {a b:ℕ} (hb : ¬p ∣ b):VGe p 0 ((a:ℚ)/b):=by
 rw [VGe,padicNorm.div,(padicNorm.nat_eq_one_iff b).2 hb,div_one,neg_zero,zpow_zero]
 exact padicNorm.of_nat a
theorem VGe_S_of_lt {n:ℕ} (hp2:2*dim n < p):VGe p 0 (S n):=by
 have hfac : ∀ m:ℕ,m < p → ¬p ∣ m.factorial:=fun m hm h =>
  absurd ((Nat.Prime.dvd_factorial hp.out).1 h) (not_le.2 hm)
 have hden : ¬p ∣ (N n).factorial^(12*dim n) *
   ∏ i∈Finset.Icc 1 (dim n - 1),(2*i).factorial^2:=by
  intro h
  rcases (Nat.Prime.dvd_mul hp.out).1 h with h | h
  ·exact hfac _ (by simp only [N,dim] at hp2 ⊢; omega) (Nat.Prime.dvd_of_dvd_pow hp.out h)
  ·obtain ⟨i,hi,hdvd⟩ := (Prime.dvd_finsetProd_iff hp.out.prime _).1 h
   have:=(Finset.mem_Icc.1 hi).2
   exact hfac _ (by omega) (Nat.Prime.dvd_of_dvd_pow hp.out hdvd)
 have hS:S n=(((K n).factorial^(2*dim n)*4^(dim n - 1):ℕ):ℚ) /
   (((N n).factorial^(12*dim n) * ∏ i∈Finset.Icc 1 (dim n - 1),
    (2*i).factorial^2:ℕ):ℚ):=by
  rw [S]; push_cast; rfl
 rw [hS]
 exact VGe_div_nat hden
theorem VGe_S (n:ℕ):VGe p (padicValRat p (S n)) (S n) :=
 (VGe_iff (S_pos n).ne').2 le_rfl
theorem QKM_integral {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) :
  ∃ q:ℤ[X],q.map (Int.castRingHom ℚ)=Q n M:=by
 refine exists_intPoly_of_forall_prime fun p hp' => ?_
 have:Fact p.Prime := ⟨hp'⟩
 have hm:=VGe_normFactor (p:=p) n M
 have hF:PolyVGe p (if p≤2*dim n then Lexp p n M else 0) (F n):=by
  split_ifs with hp2
  ·unfold Lexp
   split_ifs with h1 h2
   ·exact smallPrime_bound p n
   ·rw [F]; exact (PolyVGe_C (VGe_S n)).mul (inner_bound hM hK (by omega) h2)
   ·rw [F]
    refine (PolyVGe_C (VGe_S n)).mul ?_
    by_cases hpK:p ≤ K n
    ·exact outer_bound hM hK (by omega) hpK
    ·have:Outer.gammaOut p n=0:=by simp [Outer.gammaOut,not_le.1 hpK]
     rw [this]; exact big_bound (not_le.1 hpK)
  ·rw [F]
   have:=(PolyVGe_C (VGe_S_of_lt (p:=p) (not_le.1 hp2))).mul
    (big_bound (p:=p) (n:=n) (by simp only [K,dim] at hp2 ⊢; omega))
   simpa using this
 have:=(PolyVGe_C hm).mul hF
 rw [Q]
 convert this using 1
 split_ifs <;> simp
end Zeta5
end

-- AffineEx
section
namespace Zeta5
inductive Ex:Type
 | var:Ex
 | cst:ℚ → Ex
 | add:Ex → Ex → Ex
 | sub:Ex → Ex → Ex
 | mul:Ex → Ex → Ex
 | floor:Ex → Ex
 | min:Ex → Ex → Ex
 | max:Ex → Ex → Ex
 | ite:Ex → Ex → Ex → Ex → Ex
namespace Ex
instance:Add Ex := ⟨add⟩
instance:Sub Ex := ⟨sub⟩
instance:Mul Ex := ⟨mul⟩
def eval (x:ℚ):Ex → ℚ
 | var => x
 | cst c => c
 | add a b => a.eval x+b.eval x
 | sub a b => a.eval x - b.eval x
 | mul a b => a.eval x*b.eval x
 | floor a => ⌊a.eval x⌋
 | min a b => Min.min (a.eval x) (b.eval x)
 | max a b => Max.max (a.eval x) (b.eval x)
 | ite a b t e => if a.eval x < b.eval x then t.eval x else e.eval x
@[simp] theorem eval_var (x:ℚ):var.eval x=x:=rfl
@[simp] theorem eval_cst (x c:ℚ):(cst c).eval x=c:=rfl
@[simp] theorem eval_add (x:ℚ) (a b:Ex):(a+b).eval x=a.eval x+b.eval x:=rfl
@[simp] theorem eval_sub (x:ℚ) (a b:Ex):(a - b).eval x=a.eval x - b.eval x:=rfl
@[simp] theorem eval_mul (x:ℚ) (a b:Ex):(a*b).eval x=a.eval x*b.eval x:=rfl
@[simp] theorem eval_floor (x:ℚ) (a:Ex):(floor a).eval x = ⌊a.eval x⌋ := rfl
@[simp] theorem eval_ite (x:ℚ) (a b t e:Ex) :
  (ite a b t e).eval x=if a.eval x < b.eval x then t.eval x else e.eval x:=rfl
def at' (f:ℚ × ℚ) (y:ℚ):ℚ:=f.1*y+f.2
def aff (l r:ℚ):Ex → Option (ℚ × ℚ)
 | var => some (1,0)
 | cst c => some (0,c)
 | add a b => do
  let f ← a.aff l r
  let g ← b.aff l r
  pure (f.1+g.1,f.2+g.2)
 | sub a b => do
  let f ← a.aff l r
  let g ← b.aff l r
  pure (f.1 - g.1,f.2 - g.2)
 | mul a b => do
  let f ← a.aff l r
  let g ← b.aff l r
  if f.1=0 then pure (f.2*g.1,f.2*g.2)
  else if g.1=0 then pure (f.1*g.2,f.2*g.2)
  else none
 | floor a => do
  let f ← a.aff l r
  let lo:=Min.min (at' f l) (at' f r)
  if Max.max (at' f l) (at' f r) ≤ ⌊lo⌋ + 1 then pure (0, ⌊lo⌋) else none
 | min a b => do
  let f ← a.aff l r
  let g ← b.aff l r
  if at' f l ≤ at' g l∧at' f r ≤ at' g r then pure f
  else if at' g l ≤ at' f l∧at' g r ≤ at' f r then pure g
  else none
 | max a b => do
  let f ← a.aff l r
  let g ← b.aff l r
  if at' f l ≤ at' g l∧at' f r ≤ at' g r then pure g
  else if at' g l ≤ at' f l∧at' g r ≤ at' f r then pure f
  else none
 | ite a b t e => do
  let f ← a.aff l r
  let g ← b.aff l r
  if at' g l ≤ at' f l∧at' g r ≤ at' f r then e.aff l r
  else if at' f l ≤ at' g l∧at' f r ≤ at' g r then t.aff l r
  else none
theorem at'_sub (f g:ℚ × ℚ) (y:ℚ):at' (f.1 - g.1,f.2 - g.2) y=at' f y - at' g y:=by
 simp only [at']; ring
section Sound
variable {l r x:ℚ} (hl:l < x) (hr:x < r)
include hl hr
theorem at'_nonpos {f:ℚ × ℚ} (h1:at' f l≤0) (h2:at' f r≤0):at' f x≤0:=by
 have e:at' f x*(r - l)=at' f l*(r - x)+at' f r*(x - l):=by
  simp only [at']; ring
 have:at' f x*(r - l)≤0:=by
  rw [e]; nlinarith
 by_contra h
 have h:=lt_of_not_ge h
 nlinarith
theorem at'_neg {f:ℚ × ℚ} (h1:at' f l≤0) (h2:at' f r≤0)
  (h3 : ¬(0 ≤ at' f l∧0 ≤ at' f r)):at' f x<0:=by
 have e:at' f x*(r - l)=at' f l*(r - x)+at' f r*(x - l):=by
  simp only [at']; ring
 have:at' f x*(r - l)<0:=by
  rw [e]
  rcases not_and_or.1 h3 with h | h
  ·have h:=lt_of_not_ge h; nlinarith
  ·have h:=lt_of_not_ge h; nlinarith
 by_contra h
 have h:=le_of_not_gt h
 nlinarith
theorem le_of_ends {f g:ℚ × ℚ} (h1:at' f l ≤ at' g l) (h2:at' f r ≤ at' g r) :
  at' f x ≤ at' g x:=by
 have:=at'_nonpos hl hr (f:=(f.1 - g.1,f.2 - g.2)) (by rw [at'_sub]; linarith)
  (by rw [at'_sub]; linarith)
 rw [at'_sub] at this
 linarith
theorem lt_of_ends {f g:ℚ × ℚ} (h1:at' f l ≤ at' g l) (h2:at' f r ≤ at' g r)
  (h3 : ¬(at' g l ≤ at' f l∧at' g r ≤ at' f r)):at' f x < at' g x:=by
 have:=at'_neg hl hr (f:=(f.1 - g.1,f.2 - g.2)) (by rw [at'_sub]; linarith)
  (by rw [at'_sub]; linarith)
  (by rw [at'_sub,at'_sub]; intro h; exact h3 ⟨by linarith,by linarith⟩)
 rw [at'_sub] at this
 linarith
theorem floor_at' {f:ℚ × ℚ}
  (h:Max.max (at' f l) (at' f r) ≤ ⌊Min.min (at' f l) (at' f r)⌋ + 1) :
  ⌊at' f x⌋ = ⌊Min.min (at' f l) (at' f r)⌋ := by
 set lo:=Min.min (at' f l) (at' f r)
 have hlo:lo ≤ at' f x:=by
  rcases min_choice (at' f l) (at' f r) with h' | h'
  ·have:=le_of_ends hl hr (f:=(0,lo)) (g:=f) (by simp [at',lo]) (by simp [at',lo])
   simpa [at'] using this
  ·have:=le_of_ends hl hr (f:=(0,lo)) (g:=f) (by simp [at',lo]) (by simp [at',lo])
   simpa [at'] using this
 rw [Int.floor_eq_iff]
 refine ⟨(Int.floor_le lo).trans hlo, ?_⟩
 by_cases hA:f.1=0
 ·have:at' f x=lo:=by
   simp only [lo,at',hA,zero_mul,zero_add,min_self]
  rw [this]
  exact Int.lt_floor_add_one lo
 ·have hx:at' f x < Max.max (at' f l) (at' f r):=by
   rcases lt_or_gt_of_ne hA with hA | hA
   ·have:at' f x < at' f l:=by simp only [at']; nlinarith
    exact lt_of_lt_of_le this (le_max_left _ _)
   ·have:at' f x < at' f r:=by simp only [at']; nlinarith
    exact lt_of_lt_of_le this (le_max_right _ _)
  linarith
theorem aff_sound : ∀ (e:Ex) (f:ℚ × ℚ),e.aff l r=some f → e.eval x=at' f x
 | var,f,h => by
  simp only [aff,Option.some.injEq] at h
  subst h; simp [at']
 | cst c,f,h => by
  simp only [aff,Option.some.injEq] at h
  subst h; simp [at',eval]
 | add a b,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
   Option.some.injEq] at h
  obtain ⟨fa,ha,fb,hb,rfl⟩ := h
  simp only [eval,aff_sound a fa ha,aff_sound b fb hb,at']
  ring
 | sub a b,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
   Option.some.injEq] at h
  obtain ⟨fa,ha,fb,hb,rfl⟩ := h
  simp only [eval,aff_sound a fa ha,aff_sound b fb hb,at']
  ring
 | mul a b,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨fa,ha,fb,hb,h⟩ := h
  simp only [eval,aff_sound a fa ha,aff_sound b fb hb]
  split_ifs at h with h1 h2
  ·simp only [Option.some.injEq] at h; subst h
   simp only [at',h1]; ring
  ·simp only [Option.some.injEq] at h; subst h
   simp only [at',h2]; ring
 | floor a,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨fa,ha,h⟩ := h
  split_ifs at h with h1
  simp only [Option.some.injEq] at h; subst h
  rw [eval,aff_sound a fa ha,floor_at' hl hr h1]
  simp only [at',zero_mul,zero_add]
 | min a b,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨fa,ha,fb,hb,h⟩ := h
  simp only [eval,aff_sound a fa ha,aff_sound b fb hb]
  split_ifs at h with h1 h2
  ·simp only [Option.some.injEq] at h; subst h
   exact min_eq_left (le_of_ends hl hr h1.1 h1.2)
  ·simp only [Option.some.injEq] at h; subst h
   exact min_eq_right (le_of_ends hl hr h2.1 h2.2)
 | max a b,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨fa,ha,fb,hb,h⟩ := h
  simp only [eval,aff_sound a fa ha,aff_sound b fb hb]
  split_ifs at h with h1 h2
  ·simp only [Option.some.injEq] at h; subst h
   exact max_eq_right (le_of_ends hl hr h1.1 h1.2)
  ·simp only [Option.some.injEq] at h; subst h
   exact max_eq_left (le_of_ends hl hr h2.1 h2.2)
 | ite a b t e,f,h => by
  simp only [aff,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨fa,ha,fb,hb,h⟩ := h
  simp only [eval,aff_sound a fa ha,aff_sound b fb hb]
  split_ifs at h with h1 h2
  ·rw [if_neg (not_lt.2 (le_of_ends hl hr h1.1 h1.2))]
   exact aff_sound e f h
  ·rw [if_pos (lt_of_ends hl hr h2.1 h2.2 h1)]
   exact aff_sound t f h
end Sound
def run (e:Ex):ℚ → List ℚ → Option (List (ℚ × ℚ × (ℚ × ℚ)))
 | _,[] => some []
 | l,r :: bs =>
  if l < r then do
   let f ← e.aff l r
   let ps ← run e r bs
   pure ((l,r,f) :: ps)
  else none
def pieceInt (l r:ℚ) (f:ℚ × ℚ):ℚ:=f.1*(1/l - 1/r)+f.2/2*(1/l^2 - 1/r^2)
def runInt (e:Ex) (l:ℚ) (bs:List ℚ):Option ℚ :=
 (run e l bs).map fun ps => (ps.map fun q => pieceInt q.1 q.2.1 q.2.2).sum
def intLe (e:Ex) (l:ℚ) (bs:List ℚ) (V:ℚ):Bool :=
 match runInt e l bs with
 | some v => decide (v ≤ V)
 | none => false
end Ex
end Zeta5
end

-- RFun
section
namespace Zeta5
open Ex
namespace RFun
abbrev x:Ex:=var
abbrev c (q:ℚ):Ex:=cst q
def fr (e:Ex):Ex:=e - floor e
def d0 (e:Ex):Ex:=min (fr e) (c 1 - fr e)
def pos (e:Ex):Ex:=max e (c 0)
def eJ:Ex :=
 floor (c (37/20)*x)*(c (37/40)*x) -
  floor (c (37/20)*x)*(floor (c (37/20)*x)+c 1)*c (1/4)
def eN:Ex:=c (37/20)*x*floor x - c (111/10)*x*floor (c (3/40)*x) - c 2*eJ
def eG1:Ex :=
 c 7*(x - c 1) - c 6*(min (c (3/40)*x) (x - c 1)+pos (c (43/40)*x - c 2)) +
  pos (c (13/10)*x - c 2)
def eG2:Ex :=
 c 7*(x - c 1) - c (9/10)*x -
   c 5*(min (c (3/40)*x) (x - c 2)+pos (c (43/40)*x - c 3)) +
  min (pos (c (13/10)*x - c 2)) (c 1+pos (c (43/40)*x - c 3))
def eMu:Ex :=
 c 2*floor (c (23/10)*x) - floor (c 2*x) - c 5 +
  ite (fr (c 2*x)) (fr (c (23/10)*x)) (c 1) (c 0)
def eD:Ex:=c 12*floor (c (3/40)*x) - c 2*floor x - eMu
def eSK:Ex:=c 2*floor (c 2*fr x) - c 1
def eSN:Ex:=c 2*floor (c 2*fr (c (3/40)*x)) - c 1
def sq4 (e:Ex):Ex:=floor (e*e*c (1/4))
def eI:Ex :=
 sq4 eD*min (d0 x) (d0 (c (3/40)*x)) +
  sq4 (eD - eSK)*(d0 (c (3/40)*x) - min (d0 x) (d0 (c (3/40)*x))) +
  sq4 (eD+c 6*eSN)*(d0 x - min (d0 x) (d0 (c (3/40)*x))) +
  sq4 (eD+c 6*eSN - eSK)*(c (1/2) - max (d0 x) (d0 (c (3/40)*x)))
def eGam:Ex:=eMu*c (37/40)*x - eI
end RFun
open RFun in
def eR:Ex:=ite x (c 1) (c 0) (ite x (c 2) eG1 (ite x (c 3) eG2 (c 0 - eGam))) - eN
def Rx (y:ℚ):ℚ:=eR.eval y
namespace RFun
variable (y:ℚ)
@[simp] theorem d0_eval (e:Ex) :
  (d0 e).eval y=min (e.eval y - ⌊e.eval y⌋) (1 - (e.eval y - ⌊e.eval y⌋)):=rfl
@[simp] theorem sq4_eval (e:Ex):(sq4 e).eval y = ⌊e.eval y*e.eval y*(1/4)⌋ := rfl
theorem eMu_eval:eMu.eval y=2 * ⌊23/10*y⌋ - ⌊2*y⌋ - 5 +
  if 2*y - ⌊2*y⌋ < 23/10*y - ⌊23/10*y⌋ then 1 else 0:=rfl
theorem eD_eval:eD.eval y=12 * ⌊3/40*y⌋ - 2 * ⌊y⌋ - eMu.eval y:=rfl
theorem eSK_eval:eSK.eval y=2 * ⌊2*(y - ⌊y⌋)⌋ - 1:=rfl
theorem eSN_eval:eSN.eval y=2 * ⌊2*(3/40*y - ⌊3/40*y⌋)⌋ - 1:=rfl
theorem eI_eval:eI.eval y =
  (sq4 eD).eval y*min ((d0 x).eval y) ((d0 (c (3/40)*x)).eval y) +
   (sq4 (eD - eSK)).eval y *
    ((d0 (c (3/40)*x)).eval y - min ((d0 x).eval y) ((d0 (c (3/40)*x)).eval y)) +
   (sq4 (eD+c 6*eSN)).eval y *
    ((d0 x).eval y - min ((d0 x).eval y) ((d0 (c (3/40)*x)).eval y)) +
   (sq4 (eD+c 6*eSN - eSK)).eval y *
    (1/2 - max ((d0 x).eval y) ((d0 (c (3/40)*x)).eval y)):=rfl
theorem eGam_eval:eGam.eval y=eMu.eval y*(37/40)*y - eI.eval y:=rfl
theorem eG1_eval:eG1.eval y=7*(y - 1) -
  6*(Min.min (3/40*y) (y - 1)+Max.max (43/40*y - 2) 0) +
  Max.max (13/10*y - 2) 0:=rfl
theorem eG2_eval:eG2.eval y=7*(y - 1) - 9/10*y -
  5*(Min.min (3/40*y) (y - 2)+Max.max (43/40*y - 3) 0) +
  Min.min (Max.max (13/10*y - 2) 0) (1+Max.max (43/40*y - 3) 0):=rfl
theorem eR_eval_of_lt_one (hy:y<1):eR.eval y = -eN.eval y:=by
 simp only [eR,Ex.eval_sub,Ex.eval_ite,Ex.eval_var,Ex.eval_cst]
 erw [if_pos hy]
 ring
theorem eR_eval_of_lt_two (hy1:1 ≤ y) (hy:y<2):eR.eval y=eG1.eval y - eN.eval y:=by
 simp only [eR,Ex.eval_sub,Ex.eval_ite,Ex.eval_var,Ex.eval_cst]
 erw [if_neg (by linarith),if_pos hy]
theorem eR_eval_of_lt_three (hy1:2 ≤ y) (hy:y<3) :
  eR.eval y=eG2.eval y - eN.eval y:=by
 simp only [eR,Ex.eval_sub,Ex.eval_ite,Ex.eval_var,Ex.eval_cst]
 erw [if_neg (by linarith),if_neg (by linarith),if_pos hy]
theorem eR_eval_of_three_le (hy:3 ≤ y):eR.eval y = -eGam.eval y - eN.eval y:=by
 simp only [eR,Ex.eval_sub,Ex.eval_ite,Ex.eval_var,Ex.eval_cst]
 erw [if_neg (by linarith),if_neg (by linarith),if_neg (by linarith)]
 ring
end RFun
end Zeta5
end

-- ValS
section
open Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
theorem padicValRat_factorial_of_lt {m:ℕ} (hm:m < p^2) :
  padicValRat p (m.factorial:ℚ)=(m/p:ℕ):=by
 rcases Nat.eq_zero_or_pos m with rfl | hm0
 ·simp
 rw [padicValRat_factorial m (B:=2) (Nat.log_lt_of_lt_pow hm0.ne' hm)]
 simp
omit hp in
theorem sum_div_le (hp3:3 ≤ p) (h:ℕ) :
  (∑ i∈range h,((2*i/p:ℕ):ℚ)) ≤
   ((2*h/p:ℕ):ℚ)*h - p*((2*h/p:ℕ)*((2*h/p:ℕ)+1))/4:=by
 induction h with
 | zero => simp
 | succ h ih =>
  rw [sum_range_succ]
  set m:=2*h/p
  set m':=2*(h+1)/p
  have hp0:0 < p:=by omega
  have e1:p*m+2*h % p=2*h:=Nat.div_add_mod _ _
  have e2:p*m'+2*(h+1) % p=2*(h+1):=Nat.div_add_mod _ _
  have r1:=Nat.mod_lt (2*h) hp0
  have r2:=Nat.mod_lt (2*(h+1)) hp0
  have hmm:m ≤ m':=Nat.div_le_div_right (by omega)
  have hm1:m' ≤ m+1:=by
   by_contra hc
   have h3:p*m+p*2 ≤ p*m':=by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
   omega
  have hpm:(p:ℚ)*m'≤2*(h+1):=by
   have:p*m'≤2*(h+1):=by omega
   exact_mod_cast this
  rcases Nat.eq_or_lt_of_le hm1 with h1 | h1
  ·have:(m':ℚ)=m+1:=by exact_mod_cast h1
   rw [this] at hpm ⊢
   push_cast
   nlinarith
  ·have:m'=m:=by omega
   rw [this]
   push_cast
   nlinarith
theorem padicValRat_S {n:ℕ} (hp2:p≠2) (hsq:2*dim n < p^2) :
  padicValRat p (S n)=2*dim n*(K n/p:ℕ) - 12*dim n*(N n/p:ℕ) -
   2 * ∑ i∈Icc 1 (dim n - 1),((2*i/p:ℕ):ℤ):=by
 have hK:K n < p^2:=by simp only [K,dim] at hsq ⊢; omega
 have hN:N n < p^2:=by simp only [N,dim] at hsq ⊢; omega
 have hf : ∀ m:ℕ,(m.factorial:ℚ)≠0:=fun m => by positivity
 have h4:padicValRat p (4:ℚ)=0:=by
  rw [show (4:ℚ)=((4:ℕ):ℚ) by norm_num,padicValRat.of_nat]
  have : ¬p ∣ 4:=by
   intro h
   have h':p ∣ 2^2:=by norm_num; exact h
   exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (hp.out.dvd_of_dvd_pow h'))
  simp [padicValNat.eq_zero_of_not_dvd this]
 unfold S
 rw [padicValRat.div (by positivity) (by positivity),padicValRat.mul (by positivity)
  (by positivity),padicValRat.mul (by positivity) (by positivity),padicValRat.pow,
  padicValRat.pow,padicValRat.pow,h4,
  padicValRat_prod _ _ fun i _ => by positivity,padicValRat_factorial_of_lt hK,
  padicValRat_factorial_of_lt hN]
 rw [mul_sum]
 have : ∀ i∈Icc 1 (dim n - 1),padicValRat p (((2*i).factorial:ℚ)^2) =
   2*((2*i/p:ℕ):ℤ):=by
  intro i hi
  have:=(mem_Icc.1 hi).2
  rw [padicValRat.pow,padicValRat_factorial_of_lt (by omega)]
  push_cast; ring
 rw [sum_congr rfl this]
 push_cast
 ring
theorem p_mul_N_le {n:ℕ} (hp2:p≠2) (hsq:2*dim n < p^2) :
  (p:ℚ)*RFun.eN.eval ((K n:ℚ)/p) ≤ padicValRat p (S n):=by
 have hp3:3 ≤ p:=by have:=hp.out.two_le; omega
 have hp0:(0:ℚ) < p:=by exact_mod_cast hp.out.pos
 rw [padicValRat_S hp2 hsq]
 have e1:(37/20:ℚ)*((K n:ℚ)/p)=((2*dim n:ℕ):ℚ)/p:=by
  simp only [K,dim]; push_cast; ring
 have e2:(3/40:ℚ)*((K n:ℚ)/p)=((N n:ℕ):ℚ)/p:=by
  simp only [K,N]; push_cast; ring
 simp only [RFun.eN,RFun.eJ,RFun.c,RFun.x,Ex.eval_sub,Ex.eval_mul,Ex.eval_cst,
  Ex.eval_var,Ex.eval_floor,Ex.eval_add,e1,e2,Rat.floor_natCast_div_natCast,
  ← Int.natCast_div,Int.cast_sub,
  Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_sum]
 have hsum:=sum_div_le hp3 (dim n)
 have hrange : ∑ i∈range (dim n),((2*i/p:ℕ):ℚ) =
   ∑ i∈Icc 1 (dim n - 1),((2*i/p:ℕ):ℚ):=by
  rcases Nat.eq_zero_or_pos (dim n) with h0 | h0
  ·rw [h0]; simp
  ·rw [sum_range_eq_add_Ico _ h0]
   have:Icc 1 (dim n - 1)=Ico 1 (dim n):=by ext; simp; omega
   simp [this]
 rw [hrange] at hsum
 have hp':(p:ℚ)≠0:=hp0.ne'
 set kk:ℚ:=((K n/p:ℕ):ℚ)
 set kN:ℚ:=((N n/p:ℕ):ℚ)
 set m:ℚ:=((2*dim n/p:ℕ):ℚ)
 set sm := ∑ i∈Icc 1 (dim n - 1),((2*i/p:ℕ):ℚ)
 have hK40:(K n:ℚ)=40*n:=by simp [K]
 have hd:(dim n:ℚ)=37*n:=by simp [dim]
 have key:(p:ℚ)*((2*(dim n:ℚ))/p*kk - 111/10*((K n:ℚ)/p)*kN -
   2*(m*(37/40*((K n:ℚ)/p)) - m*(m+1)*(1/4))) =
   2*dim n*kk - 12*dim n*kN - 2*(m*dim n - p*(m*(m+1))/4):=by
  rw [hK40,hd]; field_simp; ring
 have e3:((2*dim n:ℕ):ℚ)=2*(dim n:ℚ):=by push_cast; ring
 rw [e3]
 linarith [key]
end Zeta5
end

-- InnerBound
section
open Finset
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
omit hp in
theorem ell_succ (A a:ℕ):Inner.ell p (A+1) a =
  Inner.ell p A a+if A+1 ≡ a [MOD p] ∨ A+1+a ≡ 0 [MOD p] then 1 else 0:=by
 simp only [Inner.ell,card_filter]
 rw [sum_Icc_succ_top (by omega)]
theorem ell_formula (hp2:p≠2) {a:ℕ} (ha1:1 ≤ a) (ham:a≤(p - 1)/2) (A:ℕ) :
  Inner.ell p A a=2*(A/p)+(if a ≤ A % p then 1 else 0) +
   (if p ≤ A % p+a then 1 else 0):=by
 have hp3:3 ≤ p:=by have:=hp.out.two_le; have:=hp2; omega
 have hp0:0 < p:=by omega
 have hap:a < p:=by omega
 induction A with
 | zero =>
  simp only [Inner.ell,Nat.zero_div,Nat.zero_mod,zero_add]
  simp [show ¬a≤0 by omega]
  exact hap
 | succ A ih =>
  rw [ell_succ,ih]
  have e:=Nat.div_add_mod A p
  have r:=Nat.mod_lt A hp0
  rcases (show A % p+1=p ∨ A % p+1 < p by omega) with h | h
  ·have hq:(A+1)/p=A/p+1∧(A+1) % p=0 :=
    (Nat.div_mod_unique hp0).2 ⟨by rw [Nat.mul_add]; omega,hp0⟩
   have c1 : ¬(A+1 ≡ a [MOD p]):=by
    unfold Nat.ModEq; rw [hq.2,Nat.mod_eq_of_lt hap]; omega
   have c2 : ¬(A+1+a ≡ 0 [MOD p]):=by
    unfold Nat.ModEq
    rw [Nat.add_mod,hq.2,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hap,Nat.zero_mod]
    omega
   rw [if_neg (not_or.2 ⟨c1,c2⟩),hq.1,hq.2]
   split_ifs <;> omega
  ·have hq:(A+1)/p=A/p∧(A+1) % p=A % p+1 :=
    (Nat.div_mod_unique hp0).2 ⟨by omega,h⟩
   have c1:(A+1 ≡ a [MOD p])↔A % p+1=a:=by
    unfold Nat.ModEq; rw [hq.2,Nat.mod_eq_of_lt hap]
   have c2:(A+1+a ≡ 0 [MOD p])↔A % p+1+a=p:=by
    unfold Nat.ModEq
    rw [Nat.add_mod,hq.2,Nat.mod_eq_of_lt hap,Nat.zero_mod]
    constructor
    ·intro h'
     exact Nat.eq_of_dvd_of_lt_two_mul (by omega) (Nat.dvd_of_mod_eq_zero h') (by omega)
    ·intro h'; rw [h',Nat.mod_self]
   rw [hq.1,hq.2]
   simp only [c1,c2]
   split_ifs <;> omega
def tt (p A:ℕ):ℕ:=if 2*(A % p) < p then A % p else p - A % p - 1
def ss (p A:ℕ):ℤ:=if 2*(A % p) < p then -1 else 1
theorem ell_eq_tt (hp2:p≠2) {a:ℕ} (ha1:1 ≤ a) (ham:a≤(p - 1)/2) (A:ℕ) :
  (Inner.ell p A a:ℤ)=2*(A/p:ℕ)+1+ss p A*(if tt p A < a then 1 else 0):=by
 rw [ell_formula hp2 ha1 ham A]
 have hodd:p % 2=1:=(hp.out.eq_two_or_odd).resolve_left hp2
 simp only [tt,ss]
 split_ifs <;> push_cast <;> omega
theorem tt_le (hp2:p≠2) (A:ℕ):tt p A≤(p - 1)/2:=by
 have hodd:p % 2=1:=(hp.out.eq_two_or_odd).resolve_left hp2
 have:=Nat.mod_lt A hp.out.pos
 simp only [tt]
 split_ifs <;> omega
theorem sum_range_two_mul_add (L:ℕ) (c:ℤ) :
  ∑ i∈range L,(2*(i:ℤ)+c)=L*(L - 1+c):=by
 induction L with
 | zero => simp
 | succ L ih => rw [sum_range_succ,ih]; push_cast; ring
theorem mul_add_add_sq_div_four_nonneg (L e:ℤ):0 ≤ L*(L+e)+e^2/4:=by
 obtain ⟨t,rfl | rfl⟩ := Int.even_or_odd' e
 ·have:(2*t)^2/4=t^2:=by
   rw [show (2*t)^2=4*t^2 by ring]; omega
  rw [this]; nlinarith [sq_nonneg (L+t)]
 ·have:(2*t+1)^2/4=t^2+t:=by
   rw [show (2*t+1)^2=4*(t^2+t)+1 by ring]; omega
  rw [this]
  rcases le_or_gt 0 (L+t) with h | h
  ·nlinarith
  ·nlinarith
theorem card_Icc_filter_lt {m t:ℕ} (_ht:t ≤ m) : #{a∈Icc 1 m | t < a}=m - t:=by
 have:{a∈Icc 1 m | t < a}=Ioc t m:=by ext; simp; omega
 rw [this,Nat.card_Ioc]
theorem sum_two_thresholds {m t₁ t₂:ℕ} (h₁:t₁ ≤ m) (h₂:t₂ ≤ m) (G:ℤ → ℤ → ℤ) :
  ∑ a∈Icc 1 m,G (if t₁ < a then 1 else 0) (if t₂ < a then 1 else 0) =
   G 0 0*min t₁ t₂+G 1 0*(t₂ - min t₁ t₂:ℤ)+G 0 1*(t₁ - min t₁ t₂:ℤ) +
    G 1 1*(m - max t₁ t₂:ℤ):=by
 have hpt : ∀ a∈Icc 1 m,G (if t₁ < a then 1 else 0) (if t₂ < a then 1 else 0) =
   G 0 0+(G 1 0 - G 0 0)*(if t₁ < a then 1 else 0) +
    (G 0 1 - G 0 0)*(if t₂ < a then 1 else 0) +
    (G 1 1 - G 1 0 - G 0 1+G 0 0)*(if max t₁ t₂ < a then 1 else 0):=by
  intro a _
  by_cases ha:t₁ < a <;> by_cases hb:t₂ < a <;>
   simp only [ha,hb,if_true,if_false,max_lt_iff,and_true,and_false] <;> ring
 rw [sum_congr rfl hpt]
 simp only [sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,sum_boole]
 have hm:max t₁ t₂ ≤ m:=max_le h₁ h₂
 rw [card_Icc_filter_lt h₁,card_Icc_filter_lt h₂,card_Icc_filter_lt hm]
 push_cast [Nat.cast_sub h₁,Nat.cast_sub h₂,Nat.cast_sub hm]
 simp only [nsmul_eq_mul]
 rcases le_total t₁ t₂ with h | h
 ·have h':(t₁:ℤ) ≤ t₂:=by exact_mod_cast h
  rw [min_eq_left h',max_eq_right h']; ring
 ·have h':(t₂:ℤ) ≤ t₁:=by exact_mod_cast h
  rw [min_eq_right h',max_eq_left h']; ring
theorem thresholds_le_integral {G00 G10 G01 G11:ℚ} (h00:0 ≤ G00) (h10:0 ≤ G10)
  (h01:0 ≤ G01) (h11:0 ≤ G11) {m tK tN:ℕ} {P dK dN:ℚ} (hP:0 < P)
  (hm:2*(m:ℚ)+1=P) (hK1:(tK:ℚ) ≤ P*dK) (hK2:P*dK ≤ tK+1)
  (hN1:(tN:ℚ) ≤ P*dN) (hN2:P*dN ≤ tN+1) :
  G00*min (tK:ℚ) tN+G10*(tN - min (tK:ℚ) tN)+G01*(tK - min (tK:ℚ) tN) +
    G11*(m - max (tK:ℚ) tN) ≤
   P*(G00*min dK dN+G10*(dN - min dK dN)+G01*(dK - min dK dN) +
    G11*(1/2 - max dK dN))+G10+G01+G11:=by
 have emn:P*min dK dN=min (P*dK) (P*dN):=mul_min_of_nonneg _ _ hP.le
 have emx:P*max dK dN=max (P*dK) (P*dN):=mul_max_of_nonneg _ _ hP.le
 have A1:min (tK:ℚ) tN ≤ P*min dK dN:=emn ▸ min_le_min hK1 hN1
 have A2:P*min dK dN ≤ min (tK:ℚ) tN+1:=by
  rw [emn,← min_add_add_right]; exact min_le_min hK2 hN2
 have A3:P*max dK dN ≤ max (tK:ℚ) tN+1:=by
  rw [emx,← max_add_add_right]; exact max_le_max hK2 hN2
 have hs1:min dK dN+max dK dN=dK+dN:=min_add_max dK dN
 have hs2:min (tK:ℚ) tN+max (tK:ℚ) tN=tK+tN:=min_add_max _ _
 have B1:0≤(P*dN - tN) - (P*min dK dN - min (tK:ℚ) tN)+1:=by linarith
 have B2:0≤(P*dK - tK) - (P*min dK dN - min (tK:ℚ) tN)+1:=by linarith
 have B3:0 ≤ P/2 - m - (P*max dK dN - max (tK:ℚ) tN)+1:=by linarith
 nlinarith [mul_nonneg h00 (sub_nonneg.2 A1),mul_nonneg h10 B1,mul_nonneg h01 B2,
  mul_nonneg h11 B3]
omit hp in
theorem floor_div_natCast (A q:ℕ) : ⌊(A:ℚ)/q⌋ = ((A/q:ℕ):ℤ):=by
 rw [Rat.floor_natCast_div_natCast,Int.natCast_div]
theorem fract_div_prime (A:ℕ) :
  (A:ℚ)/p - ⌊(A:ℚ)/p⌋ = ((A % p:ℕ):ℚ)/p:=by
 have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.out.ne_zero
 rw [floor_div_natCast,Int.cast_natCast]
 have:=Nat.div_add_mod A p
 rw [eq_div_iff hp0,sub_mul,div_mul_cancel₀ _ hp0]
 have h':((p*(A/p)+A % p:ℕ):ℚ)=A:=by rw [this]
 push_cast at h'
 linarith
theorem sigma_eval (A:ℕ) :
  (2:ℚ) * ⌊2*(((A % p:ℕ):ℚ)/p)⌋ - 1=ss p A:=by
 have hp0:(0:ℚ) < p:=by exact_mod_cast hp.out.pos
 have hr:=Nat.mod_lt A hp.out.pos
 simp only [ss]
 split_ifs with h
 ·have : ⌊2*(((A % p:ℕ):ℚ)/p)⌋ = 0:=by
   rw [Int.floor_eq_iff]
   constructor
   ·push_cast; positivity
   ·rw [mul_div_assoc',div_lt_iff₀ hp0]; push_cast
    exact_mod_cast (by omega:2*(A % p)<1*p)
  rw [this]; norm_num
 ·have : ⌊2*(((A % p:ℕ):ℚ)/p)⌋ = 1:=by
   rw [Int.floor_eq_iff]
   constructor
   ·rw [mul_div_assoc',le_div_iff₀ hp0]; push_cast
    exact_mod_cast (by omega:1*p≤2*(A % p))
   ·rw [mul_div_assoc',div_lt_iff₀ hp0]; push_cast
    exact_mod_cast (by omega:2*(A % p)<(1+1)*p)
  rw [this]; norm_num
theorem tt_le_p_mul_d0 (hp2:p≠2) (A:ℕ) :
  (tt p A:ℚ) ≤ p*min (((A % p:ℕ):ℚ)/p) (1 - ((A % p:ℕ):ℚ)/p) ∧
   p*min (((A % p:ℕ):ℚ)/p) (1 - ((A % p:ℕ):ℚ)/p) ≤ tt p A+1:=by
 have hp0:(0:ℚ) < p:=by exact_mod_cast hp.out.pos
 have hodd:p % 2=1:=(hp.out.eq_two_or_odd).resolve_left hp2
 have hr:=Nat.mod_lt A hp.out.pos
 rw [mul_min_of_nonneg _ _ hp0.le,mul_div_cancel₀ _ hp0.ne',mul_sub,mul_one,
  mul_div_cancel₀ _ hp0.ne']
 simp only [tt]
 split_ifs with h
 ·have:((A % p:ℕ):ℚ) ≤ p - (A % p:ℕ):=by
   have:2*(A % p) ≤ p:=by omega
   have:(2:ℚ)*(A % p:ℕ) ≤ p:=by exact_mod_cast this
   linarith
  rw [min_eq_left this]
  constructor <;> linarith
 ·have:(p:ℚ) - (A % p:ℕ)≤(A % p:ℕ):=by
   have:p≤2*(A % p):=by omega
   have:(p:ℚ)≤2*(A % p:ℕ):=by exact_mod_cast this
   linarith
  rw [min_eq_right this,Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  constructor <;> linarith
omit hp in
theorem floor_sq_div_four (E:ℤ) : ⌊(E:ℚ)*E*(1/4)⌋ = E^2/4:=by
 rw [show (E:ℚ)*E*(1/4)=((E^2:ℤ):ℚ)/((4:ℕ):ℚ) by push_cast; ring,
  Rat.floor_intCast_div_natCast]
 rfl
namespace Inner
section Main
variable {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) (hp1:K n < p*M) (hp2:3*p ≤ K n)
include hM hK hp1 hp2
theorem sum_w2 {a:ℕ} (ha:a∈classes p) :
  ∑ i∈range (L p n M a).toNat,w2 p n a i =
   L p n M a*(L p n M a+2*b p n a - ell p (K n) a - 5):=by
 have hL:=L_nonneg hM hK hp1 hp2 ha
 have : ∀ i∈range (L p n M a).toNat,
   w2 p n a i=2*(i:ℤ)+(2*b p n a - ell p (K n) a - 4):=by
  intro i _; simp only [w2]; ring
 rw [sum_congr rfl this,sum_range_two_mul_add,Int.toNat_of_nonneg hL]
 ring
theorem zero_class_ge :
  -((4*M+10)*(2*M+5):ℤ) ≤ ∑ i∈range (L0 M).toNat,w02 p n M i:=by
 have hmK:=hyp_mK hM hK hp1 hp2
 have hp2':=hyp_p2 hM hK hp1 hp2
 have hcap : -(2*M+5:ℤ) ≤ zeroCap2 p n M:=by
  unfold zeroCap2
  split_ifs with hc
  ·refine le_inf' hc _ fun c hc' => ?_
   have hT:=b_le_T hM hK hp1 hp2 hc'
   have hb:0 ≤ b p n c:=by simp only [b]; positivity
   have hc'':=mem_Icc.1 hc'
   have hell:=ell_formula hp2' hc''.1 hc''.2 (K n)
   have hell':ell p (K n) c≤2*(K n/p)+2:=by rw [hell]; split_ifs <;> omega
   have hell'':(ell p (K n) c:ℤ)≤2*M:=by
    have:ell p (K n) c≤2*M:=by omega
    exact_mod_cast this
   simp only [Z,eps]
   have:(1:ℤ) ≤ M:=by exact_mod_cast (by omega:1 ≤ M)
   split_ifs <;> omega
  ·omega
 have hw : ∀ i∈range (L0 M).toNat, -(2*M+5:ℤ) ≤ w02 p n M i:=by
  intro i _
  simp only [w02]
  refine le_min ?_ hcap
  have:((K n/p:ℕ):ℤ) ≤ M - 1:=by omega
  have:(0:ℤ)≤(N n/p:ℕ):=by positivity
  have:(0:ℤ)≤(i:ℤ):=by positivity
  omega
 have hL0:(L0 M).toNat=4*M+10:=by simp only [L0]; omega
 have:=sum_le_sum hw
 rw [sum_const,card_range,hL0,nsmul_eq_mul] at this
 rw [hL0]
 push_cast at this
 linarith
theorem gammaClasses_ge (μ:ℤ) :
  μ*(dim n - L0 M) - ∑ a∈classes p,(2*b p n a - ell p (K n) a - 5 - μ)^2/4 ≤
   ∑ a∈classes p, ∑ i∈range (L p n M a).toNat,w2 p n a i:=by
 rw [sum_congr rfl fun a ha => sum_w2 hM hK hp1 hp2 ha]
 have hsum:=sum_L hM hK hp1 hp2
 have h1 : ∀ a∈classes p,μ*L p n M a - (2*b p n a - ell p (K n) a - 5 - μ)^2/4 ≤
   L p n M a*(L p n M a+2*b p n a - ell p (K n) a - 5):=by
  intro a _
  have:=mul_add_add_sq_div_four_nonneg (L p n M a) (2*b p n a - ell p (K n) a - 5 - μ)
  nlinarith
 have h2:=sum_le_sum h1
 rw [sum_sub_distrib,← mul_sum] at h2
 have : ∑ a∈classes p,L p n M a=dim n - L0 M:=by linarith
 rw [this] at h2
 exact h2
theorem sum_sq_eq (μ:ℤ) :
  ∑ a∈classes p,(2*b p n a - ell p (K n) a - 5 - μ)^2/4 =
   ∑ a∈Icc 1 ((p - 1)/2),(fun u v:ℤ =>
    (12*(N n/p:ℕ) - 2*(K n/p:ℕ) - μ+6*ss p (N n)*v - ss p (K n)*u)^2/4)
    (if tt p (K n) < a then 1 else 0) (if tt p (N n) < a then 1 else 0):=by
 have hp2':=hyp_p2 hM hK hp1 hp2
 refine sum_congr rfl fun a ha => ?_
 have ha':=mem_Icc.1 ha
 simp only [b]
 rw [ell_eq_tt hp2' ha'.1 ha'.2 (K n),ell_eq_tt hp2' ha'.1 ha'.2 (N n)]
 congr 2
 ring
omit hp hM hK hp1 hp2 in
theorem inner_const_le {M:ℚ} (hM:40 ≤ M) :
  (4*M+10)*(2*M+5)+3*M*(4*M+10)+3*(12*M+7)^2 ≤
   1000*(M+1)^2:=by
 nlinarith
omit hp hM hK hp1 hp2 in
theorem ss_cases (A:ℕ):ss p A = -1 ∨ ss p A=1:=by
 unfold ss; split_ifs <;> simp
theorem neg_Lexp_le :
  -(Lexp p n M:ℚ) ≤ p*Rx ((K n:ℚ)/p)+1000*((M:ℚ)+1)^2:=by
 have hp2':=hyp_p2 hM hK hp1 hp2
 have hsq:2*dim n < p^2:=by
  have:=hyp_sq hM hK hp1 hp2; simp only [K,dim] at this ⊢; omega
 have hp0:(0:ℚ) < p:=by exact_mod_cast hp.out.pos
 have hmK:=hyp_mK hM hK hp1 hp2
 have hx3:3≤(K n:ℚ)/p:=by
  rw [le_div_iff₀ hp0]; exact_mod_cast (by omega:3*p ≤ K n)
 have hxM:(K n:ℚ)/p < M:=by
  rw [div_lt_iff₀ hp0]; exact_mod_cast (by rw [mul_comm]; exact hp1:K n < M*p)
 have hLexp:Lexp p n M=padicValRat p (S n)+gammaIn p n M:=by
  simp only [Lexp,if_neg (not_le.2 hp1),if_pos hp2]
 have hS:=p_mul_N_le (n:=n) hp2' hsq
 set x:ℚ:=(K n:ℚ)/p with hx
 set δ:ℤ:=if 2*x - ⌊2*x⌋ < 23/10*x - ⌊23/10*x⌋ then 1 else 0 with hδ
 set μZ:ℤ:=2 * ⌊23/10*x⌋ - ⌊2*x⌋ - 5+δ with hμZ
 have hμ:RFun.eMu.eval x=μZ:=by
  rw [RFun.eMu_eval,hμZ,hδ]; push_cast; split_ifs <;> simp
 have hδ01:(0:ℚ) ≤ δ∧(δ:ℚ)≤1:=by rw [hδ]; split_ifs <;> norm_num
 have hμ0:0 ≤ μZ:=by
  have h1:=Int.lt_floor_add_one (23/10*x)
  have h2:=Int.floor_le (2*x)
  have:(-1:ℚ) < μZ:=by rw [hμZ]; push_cast; linarith
  have:(-1:ℤ) < μZ:=by exact_mod_cast this
  omega
 have hμM:μZ≤3*M:=by
  have h1:=Int.floor_le (23/10*x)
  have h2:=Int.lt_floor_add_one (2*x)
  have:(μZ:ℚ)<3*M:=by rw [hμZ]; push_cast; linarith
  have:μZ<3*M:=by exact_mod_cast this
  omega
 have hαx:3/40*x=((N n:ℕ):ℚ)/p:=by
  rw [hx]; simp only [K,N]; push_cast; ring
 set D:ℤ:=12*(N n/p:ℕ) - 2*(K n/p:ℕ) - μZ with hDdef
 have hD:RFun.eD.eval x=D:=by
  rw [RFun.eD_eval,hαx,floor_div_natCast,hx,floor_div_natCast,← hx,hμ,hDdef]
  push_cast; ring
 have hSK:RFun.eSK.eval x=ss p (K n):=by
  rw [RFun.eSK_eval,hx,fract_div_prime,sigma_eval]
 have hSN:RFun.eSN.eval x=ss p (N n):=by
  rw [RFun.eSN_eval,hαx,fract_div_prime,sigma_eval]
 have hdK:(RFun.d0 RFun.x).eval x =
   min (((K n % p:ℕ):ℚ)/p) (1 - ((K n % p:ℕ):ℚ)/p):=by
  simp only [RFun.d0_eval,RFun.x,Ex.eval_var]
  rw [hx,fract_div_prime]
 have hdN:(RFun.d0 (RFun.c (3/40)*RFun.x)).eval x =
   min (((N n % p:ℕ):ℚ)/p) (1 - ((N n % p:ℕ):ℚ)/p):=by
  simp only [RFun.d0_eval,RFun.c,RFun.x,Ex.eval_mul,Ex.eval_cst,Ex.eval_var]
  rw [hαx,fract_div_prime]
 have h00:(RFun.sq4 RFun.eD).eval x=((D^2/4:ℤ):ℚ):=by
  rw [RFun.sq4_eval,hD,floor_sq_div_four]
 have h10:(RFun.sq4 (RFun.eD - RFun.eSK)).eval x=(((D - ss p (K n))^2/4:ℤ):ℚ):=by
  rw [RFun.sq4_eval,Ex.eval_sub,hD,hSK,← Int.cast_sub,floor_sq_div_four]
 have h01:(RFun.sq4 (RFun.eD+RFun.c 6*RFun.eSN)).eval x =
   (((D+6*ss p (N n))^2/4:ℤ):ℚ):=by
  rw [RFun.sq4_eval,Ex.eval_add,Ex.eval_mul,hD,hSN,RFun.c,Ex.eval_cst,
   show (D:ℚ)+6*(ss p (N n):ℚ)=((D+6*ss p (N n):ℤ):ℚ) by push_cast; ring,
   floor_sq_div_four]
 have h11:(RFun.sq4 (RFun.eD+RFun.c 6*RFun.eSN - RFun.eSK)).eval x =
   (((D+6*ss p (N n) - ss p (K n))^2/4:ℤ):ℚ):=by
  rw [RFun.sq4_eval,Ex.eval_sub,Ex.eval_add,Ex.eval_mul,hD,hSN,hSK,RFun.c,Ex.eval_cst,
   show (D:ℚ)+6*(ss p (N n):ℚ) - ss p (K n) =
    ((D+6*ss p (N n) - ss p (K n):ℤ):ℚ) by push_cast; ring,
   floor_sq_div_four]
 have hγc:=gammaClasses_ge hM hK hp1 hp2 μZ
 have hsum:=(sum_sq_eq hM hK hp1 hp2 μZ).trans (sum_two_thresholds (tt_le hp2' (K n))
  (tt_le hp2' (N n)) (fun u v:ℤ => (12*((N n/p:ℕ):ℤ) - 2*((K n/p:ℕ):ℤ) - μZ +
   6*ss p (N n)*v - ss p (K n)*u)^2/4))
 rw [hsum] at hγc
 simp only [mul_zero,add_zero,sub_zero,mul_one] at hγc
 rw [← hDdef] at hγc
 have hγ0:=zero_class_ge hM hK hp1 hp2
 have hγ:gammaIn p n M=(∑ a∈classes p, ∑ i∈range (L p n M a).toNat,w2 p n a i) +
   ∑ i∈range (L0 M).toNat,w02 p n M i:=rfl
 have htK:=tt_le_p_mul_d0 hp2' (K n)
 have htN:=tt_le_p_mul_d0 hp2' (N n)
 have hm:2*(((p - 1)/2:ℕ):ℚ)+1=p:=by
  have:=two_mul_sub_one_div_two (hyp_p2 hM hK hp1 hp2)
  have h5:=hyp_p5 hM hK hp1 hp2
  have:2*((p - 1)/2)+1=p:=by omega
  exact_mod_cast this
 have hG : ∀ e:ℤ,0 ≤ e^2/4:=fun e => Int.ediv_nonneg (sq_nonneg e) (by norm_num)
 have hth:=thresholds_le_integral (G00:=((D^2/4:ℤ):ℚ))
  (G10:=(((D - ss p (K n))^2/4:ℤ):ℚ)) (G01:=(((D+6*ss p (N n))^2/4:ℤ):ℚ))
  (G11:=(((D+6*ss p (N n) - ss p (K n))^2/4:ℤ):ℚ)) (by exact_mod_cast hG _)
  (by exact_mod_cast hG _) (by exact_mod_cast hG _) (by exact_mod_cast hG _) hp0 hm
  htK.1 htK.2 htN.1 htN.2
 have hkN:N n/p ≤ K n/p:=Nat.div_le_div_right (by simp only [N,K]; omega)
 have hDlo : -(5*M:ℤ) ≤ D:=by
  rw [hDdef]
  have:((K n/p:ℕ):ℤ) ≤ M - 1:=by omega
  have:(0:ℤ)≤(N n/p:ℕ):=by positivity
  omega
 have hDhi:D≤12*M:=by
  rw [hDdef]
  have:((N n/p:ℕ):ℤ)≤(K n/p:ℕ):=by exact_mod_cast hkN
  have:((K n/p:ℕ):ℤ) ≤ M - 1:=by omega
  omega
 have hbound : ∀ e:ℤ, -(5*M+7:ℤ) ≤ e → e≤12*M+7 →
   e^2/4≤(12*M+7)^2:=by
  intro e h1 h2
  exact (Int.ediv_le_self _ (sq_nonneg e)).trans (sq_le_sq' (by omega) h2)
 have hsK:=ss_cases (p:=p) (K n)
 have hsN:=ss_cases (p:=p) (N n)
 have b10:(D - ss p (K n))^2/4≤(12*M+7)^2:=hbound _ (by omega) (by omega)
 have b01:(D+6*ss p (N n))^2/4≤(12*M+7)^2:=hbound _ (by omega) (by omega)
 have b11:(D+6*ss p (N n) - ss p (K n))^2/4≤(12*M+7)^2 :=
  hbound _ (by omega) (by omega)
 have hμL:μZ*L0 M≤3*M*(4*M+10):=by
  simp only [L0]; exact mul_le_mul_of_nonneg_right hμM (by positivity)
 generalize (p - 1)/2=m at hγc hth
 rw [hLexp,Rx,RFun.eR_eval_of_three_le _ hx3,RFun.eGam_eval,RFun.eI_eval,hμ,hdK,hdN,
  h00,h10,h01,h11]
 have hμh:(p:ℚ)*((μZ:ℚ)*(37/40)*x)=μZ*dim n:=by
  rw [hx]; simp only [K,dim]; push_cast; field_simp
 have hγc':((μZ*(dim n - L0 M) - ((D^2/4)*min (tt p (K n):ℤ) (tt p (N n)) +
   ((D - ss p (K n))^2/4)*((tt p (N n):ℤ) - min (tt p (K n):ℤ) (tt p (N n))) +
   ((D+6*ss p (N n))^2/4)*((tt p (K n):ℤ) - min (tt p (K n):ℤ) (tt p (N n))) +
   ((D+6*ss p (N n) - ss p (K n))^2/4)*((m:ℤ) -
    max (tt p (K n):ℤ) (tt p (N n)))):ℤ):ℚ) ≤
   ((∑ a∈classes p, ∑ i∈range (L p n M a).toNat,w2 p n a i:ℤ):ℚ):=by
  exact_mod_cast hγc
 have hγ0':(-((4*M+10)*(2*M+5):ℤ):ℚ) ≤
   ((∑ i∈range (L0 M).toNat,w02 p n M i:ℤ):ℚ):=by exact_mod_cast hγ0
 have hγ':((gammaIn p n M:ℤ):ℚ) =
   ((∑ a∈classes p, ∑ i∈range (L p n M a).toNat,w2 p n a i:ℤ):ℚ) +
   ((∑ i∈range (L0 M).toNat,w02 p n M i:ℤ):ℚ):=by rw [hγ]; push_cast; ring
 have b10':(((D - ss p (K n))^2/4:ℤ):ℚ)≤(12*M+7)^2:=by exact_mod_cast b10
 have b01':(((D+6*ss p (N n))^2/4:ℤ):ℚ)≤(12*M+7)^2:=by exact_mod_cast b01
 have b11':(((D+6*ss p (N n) - ss p (K n))^2/4:ℤ):ℚ)≤(12*M+7)^2:=by
  exact_mod_cast b11
 have hμL':(μZ:ℚ)*(L0 M:ℤ)≤3*M*(4*M+10):=by exact_mod_cast hμL
 have hL0:((L0 M:ℤ):ℚ)=4*M+10:=by simp [L0]
 push_cast at hγc' hγ0' hγ' hth hμL' ⊢
 rw [hL0] at hγc' hμL'
 have hC:=inner_const_le (M:=(M:ℚ)) (by exact_mod_cast hM)
 linarith only [hS,hγc',hγ0',hγ',hth,hμh,b10',b01',b11',hμL',hC]
end Main
end Inner
end Zeta5
end

-- OuterBound
section
namespace Zeta5
variable {p:ℕ} [hp:Fact p.Prime]
namespace Outer
theorem neg_Lexp_le {n M:ℕ} (hn:1 ≤ n) (hM:3 ≤ M) (hp3:K n<3*p) :
  -(Lexp p n M:ℚ) ≤ p*Rx ((K n:ℚ)/p)+3:=by
 have hpM : ¬p*M ≤ K n:=by intro h; nlinarith
 have hLexp:Lexp p n M=padicValRat p (S n)+gammaOut p n:=by
  simp only [Lexp,if_neg hpM,if_neg (not_le.2 hp3)]
 have hKn:K n=40*n:=rfl
 have hp2:p≠2:=by rintro rfl; omega
 have hsq:2*dim n < p^2:=by simp only [dim]; nlinarith
 have hS:=p_mul_N_le (n:=n) hp2 hsq
 have hp0:(0:ℚ) < p:=by exact_mod_cast hp.out.pos
 have hpx:(p:ℚ)*((K n:ℚ)/p)=K n:=by field_simp
 have hN:(N n:ℚ)=3/40*K n:=by simp only [N,K]; push_cast; ring
 rw [hLexp,Rx]
 push_cast
 rcases lt_or_ge (K n) p with h1 | h1
 ·have hx:(K n:ℚ)/p<1:=by rw [div_lt_one hp0]; exact_mod_cast h1
  rw [RFun.eR_eval_of_lt_one _ hx]
  have:gammaOut p n=0:=by simp only [gammaOut,if_pos h1]
  rw [this]
  push_cast
  linarith
 rcases lt_or_ge (K n) (2*p) with h2 | h2
 ·have hx1:1≤(K n:ℚ)/p:=by rw [one_le_div hp0]; exact_mod_cast h1
  have hx2:(K n:ℚ)/p<2:=by rw [div_lt_iff₀ hp0]; exact_mod_cast h2
  rw [RFun.eR_eval_of_lt_two _ hx1 hx2,RFun.eG1_eval]
  have hv:v p n=K n - p:=by
   simp only [v]
   rw [Nat.mod_eq_sub_mod h1,Nat.mod_eq_of_lt (by omega)]
   push_cast [h1]; ring
  have ht:min (N n:ℤ) (K n - p)+max 0 ((N n:ℤ)+K n - 2*p) ≤ t p n:=by
   simp only [t,u,hv]
   have:max 0 ((N n:ℤ)+K n - 2*p) ≤ max 0 ((N n:ℤ)+(K n - p) - p+1) :=
    max_le_max le_rfl (by omega)
   linarith
  have hr:r p n ≤ max 0 ((K n:ℤ)+4*N n - 2*p)+2:=by
   simp only [r]
   rcases le_total 0 ((K n:ℤ)+4*N n - 2*p+2) with h | h
   ·rw [max_eq_right h]; have:=le_max_right 0 ((K n:ℤ)+4*N n - 2*p); omega
   ·rw [max_eq_left h]; have:=le_max_left 0 ((K n:ℤ)+4*N n - 2*p); omega
  have hγ : -(gammaOut p n:ℤ)≤7*((K n:ℤ) - p) - 6*t p n+1+r p n:=by
   simp only [gammaOut,if_neg (not_lt.2 h1),if_pos h2]
   have:=min_le_left (r p n) ((p:ℤ) - 1 - N n+u p n)
   linarith
  have ht':(min (N n:ℚ) (K n - p)+max 0 ((N n:ℚ)+K n - 2*p):ℚ) ≤ t p n:=by
   exact_mod_cast ht
  have hr':(r p n:ℚ) ≤ max 0 ((K n:ℚ)+4*N n - 2*p)+2:=by exact_mod_cast hr
  have hγ' : -(gammaOut p n:ℚ)≤7*((K n:ℚ) - p) - 6*t p n+1+r p n:=by
   exact_mod_cast hγ
  have e1:(p:ℚ)*min (3/40*((K n:ℚ)/p)) ((K n:ℚ)/p - 1) =
    min (N n:ℚ) (K n - p):=by
   rw [mul_min_of_nonneg _ _ hp0.le]
   congr 1
   ·rw [hN]; linear_combination (3/40:ℚ)*hpx
   ·linear_combination hpx
  have e2:(p:ℚ)*max (43/40*((K n:ℚ)/p) - 2) 0 =
    max 0 ((N n:ℚ)+K n - 2*p):=by
   rw [mul_max_of_nonneg _ _ hp0.le,mul_zero,max_comm]
   congr 1
   rw [hN]; linear_combination (43/40:ℚ)*hpx
  have e3:(p:ℚ)*max (13/10*((K n:ℚ)/p) - 2) 0 =
    max 0 ((K n:ℚ)+4*N n - 2*p):=by
   rw [mul_max_of_nonneg _ _ hp0.le,mul_zero,max_comm]
   congr 1
   rw [hN]; linear_combination (13/10:ℚ)*hpx
  have e4:(p:ℚ)*(7*((K n:ℚ)/p - 1))=7*((K n:ℚ) - p):=by
   linear_combination 7*hpx
  linarith [e1,e2,e3,e4]
 ·have hx1:2≤(K n:ℚ)/p:=by rw [le_div_iff₀ hp0]; exact_mod_cast (by omega:2*p ≤ K n)
  have hx2:(K n:ℚ)/p<3:=by rw [div_lt_iff₀ hp0]; exact_mod_cast hp3
  rw [RFun.eR_eval_of_lt_three _ hx1 hx2,RFun.eG2_eval]
  have hv:v p n=K n - 2*p:=by
   simp only [v]
   rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
   have:2*p ≤ K n:=h2
   push_cast [show p ≤ K n - p by omega,h1]; ring
  have ht:min (N n:ℤ) (K n - 2*p)+max 0 ((N n:ℤ)+K n - 3*p) ≤ t p n:=by
   simp only [t,u,hv]
   have:max 0 ((N n:ℤ)+K n - 3*p) ≤ max 0 ((N n:ℤ)+(K n - 2*p) - p+1) :=
    max_le_max le_rfl (by omega)
   linarith
  have hmr:min (r p n) (p+u p n) ≤
    min (max 0 ((K n:ℤ)+4*N n - 2*p)) (p+max 0 ((N n:ℤ)+K n - 3*p))+2:=by
   simp only [r,u,hv]
   rw [← min_add_add_right]
   refine min_le_min ?_ ?_
   ·rcases le_total 0 ((K n:ℤ)+4*N n - 2*p+2) with h | h
    ·rw [max_eq_right h]; have:=le_max_right 0 ((K n:ℤ)+4*N n - 2*p); omega
    ·rw [max_eq_left h]; have:=le_max_left 0 ((K n:ℤ)+4*N n - 2*p); omega
   ·have:max 0 ((N n:ℤ)+(K n - 2*p) - p+1) ≤
      max 0 ((N n:ℤ)+K n - 3*p)+1:=by
     rcases le_total 0 ((N n:ℤ)+(K n - 2*p) - p+1) with h | h
     ·rw [max_eq_right h]; have:=le_max_right 0 ((N n:ℤ)+K n - 3*p); omega
     ·rw [max_eq_left h]; have:=le_max_left 0 ((N n:ℤ)+K n - 3*p); omega
    omega
  have hγ : -(gammaOut p n:ℤ)=7*((K n:ℤ) - p) - 3 - 12*N n - 5*t p n +
    min (r p n) (p+u p n):=by
   simp only [gammaOut,if_neg (not_lt.2 h1),if_neg (not_lt.2 h2)]
   ring
  have ht':(min (N n:ℚ) (K n - 2*p)+max 0 ((N n:ℚ)+K n - 3*p):ℚ) ≤ t p n:=by
   exact_mod_cast ht
  have hmr':(min (r p n) (p+u p n):ℚ) ≤
    min (max 0 ((K n:ℚ)+4*N n - 2*p)) (p+max 0 ((N n:ℚ)+K n - 3*p))+2:=by
   exact_mod_cast hmr
  have hγ' : -(gammaOut p n:ℚ)=7*((K n:ℚ) - p) - 3 - 12*N n - 5*t p n +
    min (r p n:ℚ) (p+u p n):=by exact_mod_cast hγ
  have e1:(p:ℚ)*min (3/40*((K n:ℚ)/p)) ((K n:ℚ)/p - 2) =
    min (N n:ℚ) (K n - 2*p):=by
   rw [mul_min_of_nonneg _ _ hp0.le]
   congr 1
   ·rw [hN]; linear_combination (3/40:ℚ)*hpx
   ·linear_combination hpx
  have e2:(p:ℚ)*max (43/40*((K n:ℚ)/p) - 3) 0 =
    max 0 ((N n:ℚ)+K n - 3*p):=by
   rw [mul_max_of_nonneg _ _ hp0.le,mul_zero,max_comm]
   congr 1
   rw [hN]; linear_combination (43/40:ℚ)*hpx
  have e3:(p:ℚ)*min (max (13/10*((K n:ℚ)/p) - 2) 0)
    (1+max (43/40*((K n:ℚ)/p) - 3) 0) =
    min (max 0 ((K n:ℚ)+4*N n - 2*p)) (p+max 0 ((N n:ℚ)+K n - 3*p)):=by
   rw [mul_min_of_nonneg _ _ hp0.le,mul_add,mul_one,e2,mul_max_of_nonneg _ _ hp0.le,
    mul_zero,max_comm]
   congr 2
   rw [hN]; linear_combination (13/10:ℚ)*hpx
  have e4:(p:ℚ)*(7*((K n:ℚ)/p - 1) - 9/10*((K n:ℚ)/p)) =
    7*((K n:ℚ) - p) - 12*N n:=by
   rw [hN]; linear_combination (61/10:ℚ)*hpx
  linarith [e1,e2,e3,e4]
end Outer
end Zeta5
end

-- Constants
section
namespace Zeta5
def Ubar:ℚ := -2733991/2000000
def Astar:ℚ:=9928298118277006344769/7535670527041937280000
def AM (M:ℕ):ℚ:=Astar+7*lambda/M - (2923/240 - 1/4)/M^2+32/M^3
theorem AM_200:AM 200=127125602969131786927559/94195881588024216000000:=by
 norm_num [AM,Astar,lambda]
theorem margin_72 :
  -1600*(AM 200+Ubar) - 139/5=3089837638249482469/58872425992515135000:=by
 norm_num [AM_200,Ubar]
theorem margin_72_pos:139/5 < -1600*(AM 200+Ubar):=by
 have:=margin_72
 linarith [show (0:ℚ)<3089837638249482469/58872425992515135000 by norm_num]
end Zeta5
end

-- RData
section
namespace Zeta5
def toQ (l:List (ℕ × ℕ)):List ℚ:=l.map fun p => (p.1:ℚ)/p.2
def rChunk0:List (ℕ × ℕ):=[
 (10,13),(20,23),(40,43),(1,1),(40,37),(30,23),
 (60,43),(3,2),(20,13),(60,37),(40,23),(80,43),
 (2,1),(80,37),(50,23),(30,13),(100,43),(5,2),
 (60,23),(100,37),(120,43),(3,1),(70,23),(40,13),
 (120,37),(140,43),(10,3),(80,23),(7,2),(160,43),
 (140,37),(50,13),(90,23),(4,1),(180,43),(160,37),
 (100,23),(9,2),(60,13),(200,43),(110,23),(180,37),
 (5,1),(220,43),(120,23),(70,13),(200,37),(11,2),
 (240,43),(130,23),(220,37),(6,1),(260,43),(140,23),
 (80,13),(240,37),(13,2),(280,43),(150,23),(20,3),
 (90,13),(160,23),(300,43),(7,1),(260,37),(170,23),
 (320,43),(15,2),(280,37),(100,13),(180,23),(340,43),
 (8,1),(300,37),(190,23),(360,43),(110,13),(17,2),
 (320,37),(200,23),(380,43),(9,1),(210,23),(340,37),
 (120,13),(400,43),(19,2),(220,23),(360,37),(420,43),
 (10,1),(440,43),(380,37),(240,23),(21,2),(460,43),
 (140,13),(400,37),(250,23),(11,1),(480,43),(260,23),
 (420,37),(23,2),(150,13),(500,43),(270,23),(440,37),
 (12,1),(520,43),(280,23),(160,13),(460,37),(25,2),
 (540,43),(290,23),(480,37),(13,1),(560,43),(300,23),
 (170,13),(40,3),(310,23),(580,43),(27,2),(500,37),
 (180,13),(320,23),(600,43),(14,1),(520,37),(330,23),
 (620,43),(29,2),(540,37),(190,13),(340,23),(640,43),
 (15,1),(560,37),(350,23),(660,43),(200,13),(31,2),
 (360,23),(580,37),(680,43),(16,1),(370,23),(210,13),
 (600,37),(700,43),(33,2),(380,23),(50,3),(720,43),
 (620,37),(220,13),(390,23),(17,1),(740,43),(640,37),
 (400,23),(35,2),(760,43),(230,13),(410,23),(660,37),
 (18,1),(780,43),(420,23),(680,37),(240,13),(37,2),
 (800,43),(430,23),(700,37),(19,1),(820,43),(440,23),
 (250,13),(720,37),(39,2),(840,43),(450,23),(20,1),
 (470,23),(880,43),(41,2),(760,37)]
def rStart0:ℚ:=20/37
def rBound0:ℚ:=1371469260225467/1000000000000000
def rChunk1:List (ℕ × ℕ):=[
 (270,13),(480,23),(900,43),(21,1),(780,37),(490,23),
 (920,43),(43,2),(280,13),(800,37),(500,23),(940,43),
 (22,1),(820,37),(510,23),(290,13),(960,43),(45,2),
 (520,23),(840,37),(980,43),(23,1),(530,23),(300,13),
 (860,37),(1000,43),(70,3),(540,23),(47,2),(1020,43),
 (880,37),(310,13),(550,23),(24,1),(1040,43),(900,37),
 (560,23),(49,2),(320,13),(1060,43),(570,23),(920,37),
 (25,1),(1080,43),(580,23),(330,13),(940,37),(51,2),
 (1100,43),(590,23),(960,37),(26,1),(1120,43),(600,23),
 (340,13),(980,37),(53,2),(1140,43),(610,23),(80,3),
 (350,13),(620,23),(1160,43),(27,1),(1000,37),(630,23),
 (1180,43),(55,2),(1020,37),(360,13),(640,23),(1200,43),
 (28,1),(1040,37),(650,23),(1220,43),(370,13),(57,2),
 (1060,37),(660,23),(1240,43),(29,1),(670,23),(1080,37),
 (380,13),(1260,43),(59,2),(680,23),(1100,37),(1280,43),
 (30,1),(1300,43),(1120,37),(700,23),(61,2),(1320,43),
 (400,13),(1140,37),(710,23),(31,1),(1340,43),(720,23),
 (1160,37),(63,2),(410,13),(1360,43),(730,23),(1180,37),
 (32,1),(1380,43),(740,23),(420,13),(1200,37),(65,2),
 (1400,43),(750,23),(1220,37),(33,1),(1420,43),(760,23),
 (430,13),(100,3),(770,23),(1440,43),(67,2),(1240,37),
 (440,13),(780,23),(1460,43),(34,1),(1260,37),(790,23),
 (1480,43),(69,2),(1280,37),(450,13),(800,23),(1500,43),
 (35,1),(1300,37),(810,23),(1520,43),(460,13),(71,2),
 (820,23),(1320,37),(1540,43),(36,1),(830,23),(470,13),
 (1340,37),(1560,43),(73,2),(840,23),(110,3),(1580,43),
 (1360,37),(480,13),(850,23),(37,1),(1600,43),(1380,37),
 (860,23),(75,2),(1620,43),(490,13),(870,23),(1400,37),
 (38,1),(1640,43),(880,23),(1420,37),(500,13),(77,2),
 (1660,43),(890,23),(1440,37),(39,1),(1680,43),(900,23),
 (510,13),(1460,37),(79,2),(1700,43),(910,23),(40,1),
 (930,23),(1740,43),(81,2),(1500,37)]
def rStart1:ℚ:=760/37
def rBound1:ℚ := -20670512973377/500000000000000
def rChunk2:List (ℕ × ℕ):=[
 (530,13),(940,23),(1760,43),(41,1),(1520,37),(950,23),
 (1780,43),(83,2),(540,13),(1540,37),(960,23),(1800,43),
 (42,1),(1560,37),(970,23),(550,13),(1820,43),(85,2),
 (980,23),(1580,37),(1840,43),(43,1),(990,23),(560,13),
 (1600,37),(1860,43),(130,3),(1000,23),(87,2),(1880,43),
 (1620,37),(570,13),(1010,23),(44,1),(1900,43),(1640,37),
 (1020,23),(89,2),(580,13),(1920,43),(1030,23),(1660,37),
 (45,1),(1940,43),(1040,23),(590,13),(1680,37),(91,2),
 (1960,43),(1050,23),(1700,37),(46,1),(1980,43),(1060,23),
 (600,13),(1720,37),(93,2),(2000,43),(1070,23),(140,3),
 (610,13),(1080,23),(2020,43),(47,1),(1740,37),(1090,23),
 (2040,43),(95,2),(1760,37),(620,13),(1100,23),(2060,43),
 (48,1),(1780,37),(1110,23),(2080,43),(630,13),(97,2),
 (1800,37),(1120,23),(2100,43),(49,1),(1130,23),(1820,37),
 (640,13),(2120,43),(99,2),(1140,23),(1840,37),(2140,43),
 (50,1),(2160,43),(1860,37),(1160,23),(101,2),(2180,43),
 (660,13),(1880,37),(1170,23),(51,1),(2200,43),(1180,23),
 (1900,37),(103,2),(670,13),(2220,43),(1190,23),(1920,37),
 (52,1),(2240,43),(1200,23),(680,13),(1940,37),(105,2),
 (2260,43),(1210,23),(1960,37),(53,1),(2280,43),(1220,23),
 (690,13),(160,3),(1230,23),(2300,43),(107,2),(1980,37),
 (700,13),(1240,23),(2320,43),(54,1),(2000,37),(1250,23),
 (2340,43),(109,2),(2020,37),(710,13),(1260,23),(2360,43),
 (55,1),(2040,37),(1270,23),(2380,43),(720,13),(111,2),
 (1280,23),(2060,37),(2400,43),(56,1),(1290,23),(730,13),
 (2080,37),(2420,43),(113,2),(1300,23),(170,3),(2440,43),
 (2100,37),(740,13),(1310,23),(57,1),(2460,43),(2120,37),
 (1320,23),(115,2),(2480,43),(750,13),(1330,23),(2140,37),
 (58,1),(2500,43),(1340,23),(2160,37),(760,13),(117,2),
 (2520,43),(1350,23),(2180,37),(59,1),(2540,43),(1360,23),
 (770,13),(2200,37),(119,2),(2560,43),(1370,23),(60,1),
 (1390,23),(2600,43),(121,2),(2240,37)]
def rStart2:ℚ:=1500/37
def rBound2:ℚ:=28022378671/200000000000000
def rChunk3:List (ℕ × ℕ):=[
 (790,13),(1400,23),(2620,43),(61,1),(2260,37),(1410,23),
 (2640,43),(123,2),(800,13),(2280,37),(1420,23),(2660,43),
 (62,1),(2300,37),(1430,23),(810,13),(2680,43),(125,2),
 (1440,23),(2320,37),(2700,43),(63,1),(1450,23),(820,13),
 (2340,37),(2720,43),(190,3),(1460,23),(127,2),(2740,43),
 (2360,37),(830,13),(1470,23),(64,1),(2760,43),(2380,37),
 (1480,23),(129,2),(840,13),(2780,43),(1490,23),(2400,37),
 (65,1),(2800,43),(1500,23),(850,13),(2420,37),(131,2),
 (2820,43),(1510,23),(2440,37),(66,1),(2840,43),(1520,23),
 (860,13),(2460,37),(133,2),(2860,43),(1530,23),(200,3),
 (870,13),(1540,23),(2880,43),(67,1),(2480,37),(1550,23),
 (2900,43),(135,2),(2500,37),(880,13),(1560,23),(2920,43),
 (68,1),(2520,37),(1570,23),(2940,43),(890,13),(137,2),
 (2540,37),(1580,23),(2960,43),(69,1),(1590,23),(2560,37),
 (900,13),(2980,43),(139,2),(1600,23),(2580,37),(3000,43),
 (70,1),(3020,43),(2600,37),(1620,23),(141,2),(3040,43),
 (920,13),(2620,37),(1630,23),(71,1),(3060,43),(1640,23),
 (2640,37),(143,2),(930,13),(3080,43),(1650,23),(2660,37),
 (72,1),(3100,43),(1660,23),(940,13),(2680,37),(145,2),
 (3120,43),(1670,23),(2700,37),(73,1),(3140,43),(1680,23),
 (950,13),(220,3),(1690,23),(3160,43),(147,2),(2720,37),
 (960,13),(1700,23),(3180,43),(74,1),(2740,37),(1710,23),
 (3200,43),(149,2),(2760,37),(970,13),(1720,23),(3220,43),
 (75,1),(2780,37),(1730,23),(3240,43),(980,13),(151,2),
 (1740,23),(2800,37),(3260,43),(76,1),(1750,23),(990,13),
 (2820,37),(3280,43),(153,2),(1760,23),(230,3),(3300,43),
 (2840,37),(1000,13),(1770,23),(77,1),(3320,43),(2860,37),
 (1780,23),(155,2),(3340,43),(1010,13),(1790,23),(2880,37),
 (78,1),(3360,43),(1800,23),(2900,37),(1020,13),(157,2),
 (3380,43),(1810,23),(2920,37),(79,1),(3400,43),(1820,23),
 (1030,13),(2940,37),(159,2),(3420,43),(1830,23),(80,1),
 (1850,23),(3460,43),(161,2),(2980,37)]
def rStart3:ℚ:=2240/37
def rBound3:ℚ := -3438855752471/500000000000000
def rChunk4:List (ℕ × ℕ):=[
 (1050,13),(1860,23),(3480,43),(81,1),(3000,37),(1870,23),
 (3500,43),(163,2),(1060,13),(3020,37),(1880,23),(3520,43),
 (82,1),(3040,37),(1890,23),(1070,13),(3540,43),(165,2),
 (1900,23),(3060,37),(3560,43),(83,1),(1910,23),(1080,13),
 (3080,37),(3580,43),(250,3),(1920,23),(167,2),(3600,43),
 (3100,37),(1090,13),(1930,23),(84,1),(3620,43),(3120,37),
 (1940,23),(169,2),(1100,13),(3640,43),(1950,23),(3140,37),
 (85,1),(3660,43),(1960,23),(1110,13),(3160,37),(171,2),
 (3680,43),(1970,23),(3180,37),(86,1),(3700,43),(1980,23),
 (1120,13),(3200,37),(173,2),(3720,43),(1990,23),(260,3),
 (1130,13),(2000,23),(3740,43),(87,1),(3220,37),(2010,23),
 (3760,43),(175,2),(3240,37),(1140,13),(2020,23),(3780,43),
 (88,1),(3260,37),(2030,23),(3800,43),(1150,13),(177,2),
 (3280,37),(2040,23),(3820,43),(89,1),(2050,23),(3300,37),
 (1160,13),(3840,43),(179,2),(2060,23),(3320,37),(3860,43),
 (90,1),(3880,43),(3340,37),(2080,23),(181,2),(3900,43),
 (1180,13),(3360,37),(2090,23),(91,1),(3920,43),(2100,23),
 (3380,37),(183,2),(1190,13),(3940,43),(2110,23),(3400,37),
 (92,1),(3960,43),(2120,23),(1200,13),(3420,37),(185,2),
 (3980,43),(2130,23),(3440,37),(93,1),(4000,43),(2140,23),
 (1210,13),(280,3),(2150,23),(4020,43),(187,2),(3460,37),
 (1220,13),(2160,23),(4040,43),(94,1),(3480,37),(2170,23),
 (4060,43),(189,2),(3500,37),(1230,13),(2180,23),(4080,43),
 (95,1),(3520,37),(2190,23),(4100,43),(1240,13),(191,2),
 (2200,23),(3540,37),(4120,43),(96,1),(2210,23),(1250,13),
 (3560,37),(4140,43),(193,2),(2220,23),(290,3),(4160,43),
 (3580,37),(1260,13),(2230,23),(97,1),(4180,43),(3600,37),
 (2240,23),(195,2),(4200,43),(1270,13),(2250,23),(3620,37),
 (98,1),(4220,43),(2260,23),(3640,37),(1280,13),(197,2),
 (4240,43),(2270,23),(3660,37),(99,1),(4260,43),(2280,23),
 (1290,13),(3680,37),(199,2),(4280,43),(2290,23),(100,1),
 (2310,23),(4320,43),(201,2),(3720,37)]
def rStart4:ℚ:=2980/37
def rBound4:ℚ := -180579137583/1000000000000000
def rChunk5:List (ℕ × ℕ):=[
 (1310,13),(2320,23),(4340,43),(101,1),(3740,37),(2330,23),
 (4360,43),(203,2),(1320,13),(3760,37),(2340,23),(4380,43),
 (102,1),(3780,37),(2350,23),(1330,13),(4400,43),(205,2),
 (2360,23),(3800,37),(4420,43),(103,1),(2370,23),(1340,13),
 (3820,37),(4440,43),(310,3),(2380,23),(207,2),(4460,43),
 (3840,37),(1350,13),(2390,23),(104,1),(4480,43),(3860,37),
 (2400,23),(209,2),(1360,13),(4500,43),(2410,23),(3880,37),
 (105,1),(4520,43),(2420,23),(1370,13),(3900,37),(211,2),
 (4540,43),(2430,23),(3920,37),(106,1),(4560,43),(2440,23),
 (1380,13),(3940,37),(213,2),(4580,43),(2450,23),(320,3),
 (1390,13),(2460,23),(4600,43),(107,1),(3960,37),(2470,23),
 (4620,43),(215,2),(3980,37),(1400,13),(2480,23),(4640,43),
 (108,1),(4000,37),(2490,23),(4660,43),(1410,13),(217,2),
 (4020,37),(2500,23),(4680,43),(109,1),(2510,23),(4040,37),
 (1420,13),(4700,43),(219,2),(2520,23),(4060,37),(4720,43),
 (110,1),(4740,43),(4080,37),(2540,23),(221,2),(4760,43),
 (1440,13),(4100,37),(2550,23),(111,1),(4780,43),(2560,23),
 (4120,37),(223,2),(1450,13),(4800,43),(2570,23),(4140,37),
 (112,1),(4820,43),(2580,23),(1460,13),(4160,37),(225,2),
 (4840,43),(2590,23),(4180,37),(113,1),(4860,43),(2600,23),
 (1470,13),(340,3),(2610,23),(4880,43),(227,2),(4200,37),
 (1480,13),(2620,23),(4900,43),(114,1),(4220,37),(2630,23),
 (4920,43),(229,2),(4240,37),(1490,13),(2640,23),(4940,43),
 (115,1),(4260,37),(2650,23),(4960,43),(1500,13),(231,2),
 (2660,23),(4280,37),(4980,43),(116,1),(2670,23),(1510,13),
 (4300,37),(5000,43),(233,2),(2680,23),(350,3),(5020,43),
 (4320,37),(1520,13),(2690,23),(117,1),(5040,43),(4340,37),
 (2700,23),(235,2),(5060,43),(1530,13),(2710,23),(4360,37),
 (118,1),(5080,43),(2720,23),(4380,37),(1540,13),(237,2),
 (5100,43),(2730,23),(4400,37),(119,1),(5120,43),(2740,23),
 (1550,13),(4420,37),(239,2),(5140,43),(2750,23),(120,1),
 (2770,23),(5180,43),(241,2),(4460,37)]
def rStart5:ℚ:=3720/37
def rBound5:ℚ := -2771328943279/1000000000000000
def rChunk6:List (ℕ × ℕ):=[
 (1570,13),(2780,23),(5200,43),(121,1),(4480,37),(2790,23),
 (5220,43),(243,2),(1580,13),(4500,37),(2800,23),(5240,43),
 (122,1),(4520,37),(2810,23),(1590,13),(5260,43),(245,2),
 (2820,23),(4540,37),(5280,43),(123,1),(2830,23),(1600,13),
 (4560,37),(5300,43),(370,3),(2840,23),(247,2),(5320,43),
 (4580,37),(1610,13),(2850,23),(124,1),(5340,43),(4600,37),
 (2860,23),(249,2),(1620,13),(5360,43),(2870,23),(4620,37),
 (125,1),(5380,43),(2880,23),(1630,13),(4640,37),(251,2),
 (5400,43),(2890,23),(4660,37),(126,1),(5420,43),(2900,23),
 (1640,13),(4680,37),(253,2),(5440,43),(2910,23),(380,3),
 (1650,13),(2920,23),(5460,43),(127,1),(4700,37),(2930,23),
 (5480,43),(255,2),(4720,37),(1660,13),(2940,23),(5500,43),
 (128,1),(4740,37),(2950,23),(5520,43),(1670,13),(257,2),
 (4760,37),(2960,23),(5540,43),(129,1),(2970,23),(4780,37),
 (1680,13),(5560,43),(259,2),(2980,23),(4800,37),(5580,43),
 (130,1),(5600,43),(4820,37),(3000,23),(261,2),(5620,43),
 (1700,13),(4840,37),(3010,23),(131,1),(5640,43),(3020,23),
 (4860,37),(263,2),(1710,13),(5660,43),(3030,23),(4880,37),
 (132,1),(5680,43),(3040,23),(1720,13),(4900,37),(265,2),
 (5700,43),(3050,23),(4920,37),(133,1),(5720,43),(3060,23),
 (1730,13),(400,3),(3070,23),(5740,43),(267,2),(4940,37),
 (1740,13),(3080,23),(5760,43),(134,1),(4960,37),(3090,23),
 (5780,43),(269,2),(4980,37),(1750,13),(3100,23),(5800,43),
 (135,1),(5000,37),(3110,23),(5820,43),(1760,13),(271,2),
 (3120,23),(5020,37),(5840,43),(136,1),(3130,23),(1770,13),
 (5040,37),(5860,43),(273,2),(3140,23),(410,3),(5880,43),
 (5060,37),(1780,13),(3150,23),(137,1),(5900,43),(5080,37),
 (3160,23),(275,2),(5920,43),(1790,13),(3170,23),(5100,37),
 (138,1),(5940,43),(3180,23),(5120,37),(1800,13),(277,2),
 (5960,43),(3190,23),(5140,37),(139,1),(5980,43),(3200,23),
 (1810,13),(5160,37),(279,2),(6000,43),(3210,23),(140,1),
 (3230,23),(6040,43),(281,2),(5200,37)]
def rStart6:ℚ:=4460/37
def rBound6:ℚ := -119005555849/1000000000000000
def rChunk7:List (ℕ × ℕ):=[
 (1830,13),(3240,23),(6060,43),(141,1),(5220,37),(3250,23),
 (6080,43),(283,2),(1840,13),(5240,37),(3260,23),(6100,43),
 (142,1),(5260,37),(3270,23),(1850,13),(6120,43),(285,2),
 (3280,23),(5280,37),(6140,43),(143,1),(3290,23),(1860,13),
 (5300,37),(6160,43),(430,3),(3300,23),(287,2),(6180,43),
 (5320,37),(1870,13),(3310,23),(144,1),(6200,43),(5340,37),
 (3320,23),(289,2),(1880,13),(6220,43),(3330,23),(5360,37),
 (145,1),(6240,43),(3340,23),(1890,13),(5380,37),(291,2),
 (6260,43),(3350,23),(5400,37),(146,1),(6280,43),(3360,23),
 (1900,13),(5420,37),(293,2),(6300,43),(3370,23),(440,3),
 (1910,13),(3380,23),(6320,43),(147,1),(5440,37),(3390,23),
 (6340,43),(295,2),(5460,37),(1920,13),(3400,23),(6360,43),
 (148,1),(5480,37),(3410,23),(6380,43),(1930,13),(297,2),
 (5500,37),(3420,23),(6400,43),(149,1),(3430,23),(5520,37),
 (1940,13),(6420,43),(299,2),(3440,23),(5540,37),(6440,43),
 (150,1),(6460,43),(5560,37),(3460,23),(301,2),(6480,43),
 (1960,13),(5580,37),(3470,23),(151,1),(6500,43),(3480,23),
 (5600,37),(303,2),(1970,13),(6520,43),(3490,23),(5620,37),
 (152,1),(6540,43),(3500,23),(1980,13),(5640,37),(305,2),
 (6560,43),(3510,23),(5660,37),(153,1),(6580,43),(3520,23),
 (1990,13),(460,3),(3530,23),(6600,43),(307,2),(5680,37),
 (2000,13),(3540,23),(6620,43),(154,1),(5700,37),(3550,23),
 (6640,43),(309,2),(5720,37),(2010,13),(3560,23),(6660,43),
 (155,1),(5740,37),(3570,23),(6680,43),(2020,13),(311,2),
 (3580,23),(5760,37),(6700,43),(156,1),(3590,23),(2030,13),
 (5780,37),(6720,43),(313,2),(3600,23),(470,3),(6740,43),
 (5800,37),(2040,13),(3610,23),(157,1),(6760,43),(5820,37),
 (3620,23),(315,2),(6780,43),(2050,13),(3630,23),(5840,37),
 (158,1),(6800,43),(3640,23),(5860,37),(2060,13),(317,2),
 (6820,43),(3650,23),(5880,37),(159,1),(6840,43),(3660,23),
 (2070,13),(5900,37),(319,2),(6860,43),(3670,23),(160,1),
 (3690,23),(6900,43),(321,2),(5940,37)]
def rStart7:ℚ:=5200/37
def rBound7:ℚ := -372918097037/250000000000000
def rChunk8:List (ℕ × ℕ):=[
 (2090,13),(3700,23),(6920,43),(161,1),(5960,37),(3710,23),
 (6940,43),(323,2),(2100,13),(5980,37),(3720,23),(6960,43),
 (162,1),(6000,37),(3730,23),(2110,13),(6980,43),(325,2),
 (3740,23),(6020,37),(7000,43),(163,1),(3750,23),(2120,13),
 (6040,37),(7020,43),(490,3),(3760,23),(327,2),(7040,43),
 (6060,37),(2130,13),(3770,23),(164,1),(7060,43),(6080,37),
 (3780,23),(329,2),(2140,13),(7080,43),(3790,23),(6100,37),
 (165,1),(7100,43),(3800,23),(2150,13),(6120,37),(331,2),
 (7120,43),(3810,23),(6140,37),(166,1),(7140,43),(3820,23),
 (2160,13),(6160,37),(333,2),(7160,43),(3830,23),(500,3),
 (2170,13),(3840,23),(7180,43),(167,1),(6180,37),(3850,23),
 (7200,43),(335,2),(6200,37),(2180,13),(3860,23),(7220,43),
 (168,1),(6220,37),(3870,23),(7240,43),(2190,13),(337,2),
 (6240,37),(3880,23),(7260,43),(169,1),(3890,23),(6260,37),
 (2200,13),(7280,43),(339,2),(3900,23),(6280,37),(7300,43),
 (170,1),(7320,43),(6300,37),(3920,23),(341,2),(7340,43),
 (2220,13),(6320,37),(3930,23),(171,1),(7360,43),(3940,23),
 (6340,37),(343,2),(2230,13),(7380,43),(3950,23),(6360,37),
 (172,1),(7400,43),(3960,23),(2240,13),(6380,37),(345,2),
 (7420,43),(3970,23),(6400,37),(173,1),(7440,43),(3980,23),
 (2250,13),(520,3),(3990,23),(7460,43),(347,2),(6420,37),
 (2260,13),(4000,23),(7480,43),(174,1),(6440,37),(4010,23),
 (7500,43),(349,2),(6460,37),(2270,13),(4020,23),(7520,43),
 (175,1),(6480,37),(4030,23),(7540,43),(2280,13),(351,2),
 (4040,23),(6500,37),(7560,43),(176,1),(4050,23),(2290,13),
 (6520,37),(7580,43),(353,2),(4060,23),(530,3),(7600,43),
 (6540,37),(2300,13),(4070,23),(177,1),(7620,43),(6560,37),
 (4080,23),(355,2),(7640,43),(2310,13),(4090,23),(6580,37),
 (178,1),(7660,43),(4100,23),(6600,37),(2320,13),(357,2),
 (7680,43),(4110,23),(6620,37),(179,1),(7700,43),(4120,23),
 (2330,13),(6640,37),(359,2),(7720,43),(4130,23),(180,1),
 (4150,23),(7760,43),(361,2),(6680,37)]
def rStart8:ℚ:=5940/37
def rBound8:ℚ := -78645696603/1000000000000000
def rChunk9:List (ℕ × ℕ):=[
 (2350,13),(4160,23),(7780,43),(181,1),(6700,37),(4170,23),
 (7800,43),(363,2),(2360,13),(6720,37),(4180,23),(7820,43),
 (182,1),(6740,37),(4190,23),(2370,13),(7840,43),(365,2),
 (4200,23),(6760,37),(7860,43),(183,1),(4210,23),(2380,13),
 (6780,37),(7880,43),(550,3),(4220,23),(367,2),(7900,43),
 (6800,37),(2390,13),(4230,23),(184,1),(7920,43),(6820,37),
 (4240,23),(369,2),(2400,13),(7940,43),(4250,23),(6840,37),
 (185,1),(7960,43),(4260,23),(2410,13),(6860,37),(371,2),
 (7980,43),(4270,23),(6880,37),(186,1),(8000,43),(4280,23),
 (2420,13),(6900,37),(373,2),(8020,43),(4290,23),(560,3),
 (2430,13),(4300,23),(8040,43),(187,1),(6920,37),(4310,23),
 (8060,43),(375,2),(6940,37),(2440,13),(4320,23),(8080,43),
 (188,1),(6960,37),(4330,23),(8100,43),(2450,13),(377,2),
 (6980,37),(4340,23),(8120,43),(189,1),(4350,23),(7000,37),
 (2460,13),(8140,43),(379,2),(4360,23),(7020,37),(8160,43),
 (190,1),(8180,43),(7040,37),(4380,23),(381,2),(8200,43),
 (2480,13),(7060,37),(4390,23),(191,1),(8220,43),(4400,23),
 (7080,37),(383,2),(2490,13),(8240,43),(4410,23),(7100,37),
 (192,1),(8260,43),(4420,23),(2500,13),(7120,37),(385,2),
 (8280,43),(4430,23),(7140,37),(193,1),(8300,43),(4440,23),
 (2510,13),(580,3),(4450,23),(8320,43),(387,2),(7160,37),
 (2520,13),(4460,23),(8340,43),(194,1),(7180,37),(4470,23),
 (8360,43),(389,2),(7200,37),(2530,13),(4480,23),(8380,43),
 (195,1),(7220,37),(4490,23),(8400,43),(2540,13),(391,2),
 (4500,23),(7240,37),(8420,43),(196,1),(4510,23),(2550,13),
 (7260,37),(8440,43),(393,2),(4520,23),(590,3),(8460,43),
 (7280,37),(2560,13),(4530,23),(197,1),(8480,43),(7300,37),
 (4540,23),(395,2),(8500,43),(2570,13),(4550,23),(7320,37),
 (198,1),(8520,43),(4560,23),(7340,37),(2580,13),(397,2),
 (8540,43),(4570,23),(7360,37),(199,1),(8560,43),(4580,23),
 (2590,13),(7380,37),(399,2),(8580,43),(4590,23),(200,1)]
def rStart9:ℚ:=6680/37
def rBound9:ℚ := -984638098627/1000000000000000
end Zeta5
end

-- PrimeAsymp
section
open Filter Asymptotics Finset Real Chebyshev
open scoped Topology
namespace Zeta5
noncomputable def splog (x:ℝ):ℝ := ∑ p∈Ioc 0 ⌊x⌋₊ with p.Prime,(p:ℝ)*log p
def Ps (n:ℕ):Finset ℕ:=(range (2*dim n+1)).filter Nat.Prime
noncomputable def psum (n:ℕ) (a b:ℚ) (g:ℕ → ℝ):ℝ :=
 ∑ p∈Ps n,if a≤(K n:ℚ)/p∧(K n:ℚ)/p < b then g p else 0
theorem psum_add {a b c:ℚ} (hab:a ≤ b) (hbc:b ≤ c) (n:ℕ) (g:ℕ → ℝ) :
  psum n a c g=psum n a b g+psum n b c g:=by
 rw [psum,psum,psum,← sum_add_distrib]
 refine sum_congr rfl fun p _ => ?_
 set y:=(K n:ℚ)/p
 by_cases h:y < b
 ·have e1:(a ≤ y∧y < c)↔(a ≤ y∧y < b) :=
   ⟨fun h' => ⟨h'.1,h⟩,fun h' => ⟨h'.1,h.trans_le hbc⟩⟩
  have e2 : ¬(b ≤ y∧y < c):=fun h' => absurd h'.1 (not_le.2 h)
  simp only [e1,e2,if_false,add_zero]
 ·have hb:=le_of_not_gt h
  have e1:(a ≤ y∧y < c)↔(b ≤ y∧y < c) :=
   ⟨fun h' => ⟨hb,h'.2⟩,fun h' => ⟨hab.trans hb,h'.2⟩⟩
  have e2 : ¬(a ≤ y∧y < b):=fun h' => h h'.2
  simp only [e1,e2,if_false,zero_add]
theorem psum_self (n:ℕ) (a:ℚ) (g:ℕ → ℝ):psum n a a g=0:=by
 refine sum_eq_zero fun p _ => if_neg fun h => ?_
 exact absurd (h.1.trans_lt h.2) (lt_irrefl a)
theorem K_real (n:ℕ):(K n:ℝ)=40*n:=by simp [K]
theorem tendsto_K:Tendsto (fun n => (K n:ℝ)) atTop atTop:=by
 simp only [K_real]
 exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
theorem mem_Ps {n p:ℕ}:p∈Ps n↔p<2*dim n+1∧p.Prime:=by
 simp [Ps]
theorem sum_primes_le_eq {n:ℕ} {y:ℝ} (hy0:0 ≤ y) (hy:y≤2*dim n) (g:ℕ → ℝ) :
  ∑ p∈Ioc 0 ⌊y⌋₊ with p.Prime,g p = ∑ p∈Ps n,if (p:ℝ) ≤ y then g p else 0:=by
 rw [← sum_filter]
 congr 1
 ext p
 simp only [mem_filter,mem_Ioc,mem_Ps]
 constructor
 ·rintro ⟨⟨_,hp⟩,hpr⟩
  have h1:(p:ℝ) ≤ y:=(Nat.le_floor_iff hy0).1 hp
  have h2:(p:ℝ)<2*dim n+1:=by linarith
  exact ⟨⟨by exact_mod_cast h2,hpr⟩,h1⟩
 ·rintro ⟨⟨_,hpr⟩,hp⟩
  exact ⟨⟨hpr.pos,(Nat.le_floor_iff hy0).2 hp⟩,hpr⟩
theorem le_div_iff_real {k p:ℕ} (hp:0 < p) {l:ℚ} (hl:0 < l) :
  l≤(k:ℚ)/p↔(p:ℝ)≤(k:ℝ)/l:=by
 have hp':(0:ℚ) < p:=by exact_mod_cast hp
 have hl':(0:ℝ) < l:=by exact_mod_cast hl
 rw [le_div_iff₀ hp',le_div_iff₀ hl',← Rat.cast_le (K:=ℝ)]
 push_cast
 rw [mul_comm]
theorem div_lt_iff_real {k p:ℕ} (hp:0 < p) {r:ℚ} (hr:0 < r) :
  (k:ℚ)/p < r ↔ ¬ (p:ℝ)≤(k:ℝ)/r:=by
 have hp':(0:ℚ) < p:=by exact_mod_cast hp
 have hr':(0:ℝ) < r:=by exact_mod_cast hr
 rw [not_le,div_lt_iff₀ hp',div_lt_iff₀ hr',← Rat.cast_lt (K:=ℝ)]
 push_cast
 rw [mul_comm]
theorem psum_eq_sub {n:ℕ} {l r:ℚ} (hl:0 < l) (hlr:l < r) (g:ℕ → ℝ) :
  psum n l r g=(∑ p∈Ps n,if (p:ℝ)≤(K n:ℝ)/l then g p else 0) -
   ∑ p∈Ps n,if (p:ℝ)≤(K n:ℝ)/r then g p else 0:=by
 rw [psum,← sum_sub_distrib]
 refine sum_congr rfl fun p hp => ?_
 have hp0:=(mem_Ps.1 hp).2.pos
 have hr:0 < r:=hl.trans hlr
 simp only [le_div_iff_real hp0 hl,div_lt_iff_real hp0 hr]
 have hK:(K n:ℝ)/r≤(K n:ℝ)/l:=by
  have:(l:ℝ) ≤ r:=by exact_mod_cast hlr.le
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hl) this
 by_cases h1:(p:ℝ)≤(K n:ℝ)/r
 ·rw [if_neg (fun h => h.2 h1),if_pos (h1.trans hK),if_pos h1,sub_self]
 ·rw [if_neg h1,sub_zero]
  by_cases h2:(p:ℝ)≤(K n:ℝ)/l
  ·rw [if_pos ⟨h2,h1⟩,if_pos h2]
  ·rw [if_neg (fun h => h2 h.1),if_neg h2]
theorem K_div_le {n:ℕ} {l:ℚ} (hl:20/37 ≤ l):(K n:ℝ)/l≤2*dim n:=by
 have hl':(20/37:ℝ) ≤ l:=by
  have:=(Rat.cast_le (K:=ℝ)).2 hl
  norm_num at this
  exact this
 have hl0:(0:ℝ) < l:=by linarith
 rw [div_le_iff₀ hl0,K_real]
 simp only [dim]
 push_cast
 have:(0:ℝ) ≤ n:=Nat.cast_nonneg n
 nlinarith
end Zeta5
end

-- RIntegral
section
open Filter Finset Real
open scoped Topology
namespace Zeta5
namespace Ex
theorem run_nil (e:Ex) (l:ℚ):e.run l []=some []:=by
 simp only [run]
theorem run_cons_eq_some {e:Ex} {l r:ℚ} {bs:List ℚ} {ps:List (ℚ × ℚ × (ℚ × ℚ))} :
  e.run l (r :: bs)=some ps ↔ ∃ f ps',l < r∧e.aff l r=some f∧e.run r bs=some ps' ∧
   ps=(l,r,f) :: ps':=by
 simp only [run]
 split_ifs with h
 ·simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  ·rintro ⟨f,hf,ps',hps',rfl⟩
   exact ⟨f,ps',h,hf,hps',rfl⟩
  ·rintro ⟨f,ps', -,hf,hps',rfl⟩
   exact ⟨f,hf,ps',hps',rfl⟩
 ·simp only [false_iff,not_exists,not_and]
  intro f ps' h'
  exact absurd h' h
theorem run_append (e:Ex) :
  ∀ (l:ℚ) (bs₁ bs₂:List ℚ) (ps₁ ps₂:List (ℚ × ℚ × (ℚ × ℚ))),e.run l bs₁=some ps₁ →
   e.run (bs₁.getLastD l) bs₂=some ps₂ → e.run l (bs₁ ++ bs₂)=some (ps₁ ++ ps₂):=by
 intro l bs₁
 induction bs₁ generalizing l with
 | nil =>
  intro bs₂ ps₁ ps₂ h1 h2
  rw [run_nil,Option.some.injEq] at h1
  subst h1
  simpa using h2
 | cons r bs ih =>
  intro bs₂ ps₁ ps₂ h1 h2
  obtain ⟨f,ps',hlr,hf,hps',rfl⟩ := run_cons_eq_some.1 h1
  rw [List.getLastD_cons] at h2
  rw [List.cons_append,List.cons_append]
  exact run_cons_eq_some.2 ⟨f,ps' ++ ps₂,hlr,hf,ih r bs₂ ps' ps₂ hps' h2,rfl⟩
theorem le_getLastD_of_run (e:Ex) :
  ∀ (l:ℚ) (bs:List ℚ) (ps:List (ℚ × ℚ × (ℚ × ℚ))),e.run l bs=some ps →
   l ≤ bs.getLastD l:=by
 intro l bs
 induction bs generalizing l with
 | nil => intro _ _; exact le_refl l
 | cons r bs ih =>
  intro ps h
  obtain ⟨f,ps',hlr, -,hps', -⟩ := run_cons_eq_some.1 h
  rw [List.getLastD_cons]
  exact hlr.le.trans (ih r ps' hps')
theorem exists_of_intLe {e:Ex} {l:ℚ} {bs:List ℚ} {V:ℚ} (h:e.intLe l bs V=true) :
  ∃ ps,e.run l bs=some ps∧(ps.map fun q => pieceInt q.1 q.2.1 q.2.2).sum ≤ V:=by
 unfold intLe runInt at h
 cases hr:e.run l bs with
 | none => simp [hr] at h
 | some ps =>
  simp only [hr,Option.map_some,decide_eq_true_eq] at h
  exact ⟨ps,rfl,h⟩
end Ex
end Zeta5
end

-- RCheck
section
namespace Zeta5
namespace Ex
def chunksOK (e:Ex):ℚ → List (List ℚ × ℚ) → Bool
 | _,[] => true
 | l,(c,V) :: cs => e.intLe l c V && chunksOK e (c.getLastD l) cs
theorem run_of_chunksOK (e:Ex) : ∀ (l:ℚ) (cs:List (List ℚ × ℚ)),e.chunksOK l cs=true →
  ∃ ps,e.run l (cs.map Prod.fst).flatten=some ps ∧
   (ps.map fun q => pieceInt q.1 q.2.1 q.2.2).sum≤(cs.map Prod.snd).sum:=by
 intro l cs
 induction cs generalizing l with
 | nil => intro _; exact ⟨[],run_nil e l,by simp⟩
 | cons cV cs ih =>
  obtain ⟨c,V⟩ := cV
  intro h
  simp only [chunksOK,Bool.and_eq_true] at h
  obtain ⟨ps₁,h1,hs1⟩ := exists_of_intLe h.1
  obtain ⟨ps₂,h2,hs2⟩ := ih _ h.2
  refine ⟨ps₁ ++ ps₂, ?_, ?_⟩
  ·simp only [List.map_cons,List.flatten_cons]
   exact run_append e l c _ ps₁ ps₂ h1 h2
  ·simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
   linarith
end Ex
theorem rChunk0_ok:eR.intLe rStart0 (toQ rChunk0) rBound0=true:=by decide +kernel
theorem rChunk1_ok:eR.intLe rStart1 (toQ rChunk1) rBound1=true:=by decide +kernel
theorem rChunk2_ok:eR.intLe rStart2 (toQ rChunk2) rBound2=true:=by decide +kernel
theorem rChunk3_ok:eR.intLe rStart3 (toQ rChunk3) rBound3=true:=by decide +kernel
theorem rChunk4_ok:eR.intLe rStart4 (toQ rChunk4) rBound4=true:=by decide +kernel
theorem rChunk5_ok:eR.intLe rStart5 (toQ rChunk5) rBound5=true:=by decide +kernel
theorem rChunk6_ok:eR.intLe rStart6 (toQ rChunk6) rBound6=true:=by decide +kernel
theorem rChunk7_ok:eR.intLe rStart7 (toQ rChunk7) rBound7=true:=by decide +kernel
theorem rChunk8_ok:eR.intLe rStart8 (toQ rChunk8) rBound8=true:=by decide +kernel
theorem rChunk9_ok:eR.intLe rStart9 (toQ rChunk9) rBound9=true:=by decide +kernel
theorem rChunk0_last:(toQ rChunk0).getLastD rStart0=rStart1:=by decide +kernel
theorem rChunk1_last:(toQ rChunk1).getLastD rStart1=rStart2:=by decide +kernel
theorem rChunk2_last:(toQ rChunk2).getLastD rStart2=rStart3:=by decide +kernel
theorem rChunk3_last:(toQ rChunk3).getLastD rStart3=rStart4:=by decide +kernel
theorem rChunk4_last:(toQ rChunk4).getLastD rStart4=rStart5:=by decide +kernel
theorem rChunk5_last:(toQ rChunk5).getLastD rStart5=rStart6:=by decide +kernel
theorem rChunk6_last:(toQ rChunk6).getLastD rStart6=rStart7:=by decide +kernel
theorem rChunk7_last:(toQ rChunk7).getLastD rStart7=rStart8:=by decide +kernel
theorem rChunk8_last:(toQ rChunk8).getLastD rStart8=rStart9:=by decide +kernel
def rChunks:List (List ℚ × ℚ) :=
 [(toQ rChunk0,rBound0),(toQ rChunk1,rBound1),(toQ rChunk2,rBound2),(toQ rChunk3,rBound3),
  (toQ rChunk4,rBound4),(toQ rChunk5,rBound5),(toQ rChunk6,rBound6),(toQ rChunk7,rBound7),
  (toQ rChunk8,rBound8),(toQ rChunk9,rBound9)]
theorem rStart0_eq:rStart0=20/37:=rfl
theorem rChunks_ok:eR.chunksOK (20/37) rChunks=true:=by
 rw [← rStart0_eq]
 simp only [rChunks,Ex.chunksOK,rChunk0_ok,rChunk1_ok,rChunk2_ok,rChunk3_ok,rChunk4_ok,
  rChunk5_ok,rChunk6_ok,rChunk7_ok,rChunk8_ok,rChunk9_ok,rChunk0_last,rChunk1_last,
  rChunk2_last,rChunk3_last,rChunk4_last,rChunk5_last,rChunk6_last,rChunk7_last,
  rChunk8_last,Bool.and_true]
def rPoints:List ℚ:=(rChunks.map Prod.fst).flatten
theorem rPoints_last:rPoints.getLastD (20/37)=200:=by decide +kernel
theorem rBounds_sum:(rChunks.map Prod.snd).sum+6*lambda/200 ≤ AM 200:=by
 norm_num [rChunks,rBound0,rBound1,rBound2,rBound3,rBound4,rBound5,rBound6,rBound7,
  rBound8,rBound9,AM_200,lambda]
end Zeta5
end

-- PrimeSum
section
open Filter Finset Real Chebyshev
open scoped Topology
namespace Zeta5
theorem log_normFactor (n M:ℕ) :
  Real.log (normFactor n M) = ∑ p∈Ps n,(-(Lexp p n M:ℝ))*Real.log p:=by
 unfold normFactor
 rw [Rat.cast_prod,Real.log_prod]
 ·refine sum_congr rfl fun p _ => ?_
  rw [Rat.cast_zpow,Rat.cast_natCast,Real.log_zpow]
  push_cast; ring
 ·intro p hp
  have:(p:ℝ)≠0:=by exact_mod_cast (mem_filter.1 hp).2.ne_zero
  rw [Rat.cast_zpow,Rat.cast_natCast]
  exact zpow_ne_zero _ this
theorem neg_Lexp_small {n M p:ℕ} (hp:p*M ≤ K n) :
  -(Lexp p n M:ℝ)=6*dim n*Nat.log p (5*K n)+dim n*padicValNat p 24:=by
 simp only [Lexp,if_pos hp,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
  Int.cast_ofNat]
 ring
theorem sum_natLog_mul_log_le {y N:ℕ} (hyN:y ≤ N) :
  ∑ p∈Nat.primesLE y,(Nat.log p N:ℝ)*Real.log p ≤ θ y+ψ N - θ N:=by
 have hsub:Nat.primesLE y ⊆ Nat.primesLE N:=fun p hp => by
  rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hyN,hp.2⟩
 rw [psi_eq_sum_mul_log_prime,theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,
  ← sum_sdiff hsub,← sum_sdiff hsub (f:=fun p:ℕ => Real.log (p:ℝ))]
 have : ∑ p∈Nat.primesLE N \ Nat.primesLE y,Real.log p ≤
   ∑ p∈Nat.primesLE N \ Nat.primesLE y,(Nat.log p N:ℝ)*Real.log p:=by
  refine sum_le_sum fun p hp => ?_
  have hp':=Nat.mem_primesLE.1 (mem_sdiff.1 hp).1
  have h1:1 ≤ Nat.log p N:=Nat.le_log_of_pow_le hp'.2.one_lt (by simpa using hp'.1)
  have h2:0 ≤ Real.log p:=Real.log_nonneg (by exact_mod_cast hp'.2.one_lt.le)
  have:(1:ℝ) ≤ Nat.log p N:=by exact_mod_cast h1
  nlinarith
 linarith
theorem padicValNat_24_log_le {p:ℕ} (hp:p.Prime) :
  (padicValNat p 24:ℝ)*Real.log p ≤ if p≤24 then Real.log 24 else 0:=by
 haveI:=Fact.mk hp
 split_ifs with h
 ·have hdvd:p^padicValNat p 24 ∣ 24:=pow_padicValNat_dvd
  have hle:p^padicValNat p 24≤24:=Nat.le_of_dvd (by norm_num) hdvd
  rw [← Real.log_pow]
  exact Real.log_le_log (by have:=hp.pos; positivity) (by exact_mod_cast hle)
 ·have : ¬p ∣ 24:=fun hd => h (Nat.le_of_dvd (by norm_num) hd)
  simp [padicValNat.eq_zero_of_not_dvd this]
theorem small_primes_le (n:ℕ) :
  ∑ p∈Ps n,(if p*200 ≤ K n then -(Lexp p n 200:ℝ)*Real.log p else 0) ≤
   6*dim n*(θ ((K n:ℝ)/200)+ψ (5*K n) - θ (5*K n)) +
    dim n*(25*Real.log 24):=by
 have hset:(Ps n).filter (fun p => p*200 ≤ K n)=Nat.primesLE (K n/200):=by
  ext p
  simp only [mem_filter,mem_Ps,Nat.mem_primesLE]
  rw [Nat.le_div_iff_mul_le (by norm_num:0<200)]
  constructor
  ·rintro ⟨⟨_,hp⟩,h⟩; exact ⟨h,hp⟩
  ·rintro ⟨h,hp⟩; refine ⟨⟨?_,hp⟩,h⟩; simp only [K,dim] at h ⊢; omega
 rw [← sum_filter,hset]
 have hterm : ∀ p∈Nat.primesLE (K n/200), -(Lexp p n 200:ℝ)*Real.log p ≤
   6*dim n*((Nat.log p (5*K n):ℝ)*Real.log p) +
    dim n*(if p≤24 then Real.log 24 else 0):=by
  intro p hp
  have hp':=Nat.mem_primesLE.1 hp
  rw [neg_Lexp_small ((Nat.le_div_iff_mul_le (by norm_num)).1 hp'.1)]
  have:=padicValNat_24_log_le hp'.2
  have hd:(0:ℝ) ≤ dim n:=by positivity
  nlinarith [mul_le_mul_of_nonneg_left this hd]
 refine (sum_le_sum hterm).trans ?_
 rw [sum_add_distrib,← mul_sum,← mul_sum]
 have h1:=sum_natLog_mul_log_le (y:=K n/200) (N:=5*K n) (by omega)
 have hθ:θ ((K n:ℝ)/200)=θ ((K n/200:ℕ):ℝ):=by
  rw [theta_eq_theta_coe_floor,
   show ((K n:ℝ)/200)=((K n:ℕ):ℝ)/((200:ℕ):ℝ) by norm_num,
   Nat.floor_div_eq_div]
 have h2 : ∑ p∈Nat.primesLE (K n/200),(if p≤24 then Real.log 24 else 0) ≤
   25*Real.log 24:=by
  rw [← sum_filter]
  have hc : #((Nat.primesLE (K n/200)).filter (· ≤ 24))≤25:=by
   calc
    #((Nat.primesLE (K n/200)).filter (· ≤ 24)) ≤ #(range 25) :=
      card_le_card fun p hp => by simp only [mem_filter] at hp; simp; omega
    _=25:=card_range 25
  rw [sum_const,nsmul_eq_mul]
  have:(0:ℝ) ≤ Real.log 24:=Real.log_nonneg (by norm_num)
  have:(#((Nat.primesLE (K n/200)).filter (· ≤ 24)):ℝ)≤25:=by exact_mod_cast hc
  nlinarith
 have hd:(0:ℝ) ≤ dim n:=by positivity
 push_cast at h1
 rw [hθ]
 nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity:(0:ℝ)≤6*dim n),
  mul_le_mul_of_nonneg_left h2 hd]
theorem neg_Lexp_le_large {n p:ℕ} (hp:p.Prime) (hK:200*200^2 ≤ K n)
  (hp1:K n < p*200) :
  -(Lexp p n 200:ℚ) ≤ p*Rx ((K n:ℚ)/p)+1000*201^2:=by
 haveI:=Fact.mk hp
 by_cases h3:3*p ≤ K n
 ·have:=Inner.neg_Lexp_le (M:=200) (by norm_num) hK hp1 h3
  push_cast at this
  linarith
 ·have hn:1 ≤ n:=by simp only [K] at hK; omega
  have:=Outer.neg_Lexp_le (M:=200) hn (by norm_num) (not_le.1 h3)
  linarith
theorem large_primes_le (n:ℕ) (hK:200*200^2 ≤ K n) :
  ∑ p∈Ps n,(if p*200 ≤ K n then 0 else -(Lexp p n 200:ℝ)*Real.log p) ≤
   psum n (20/37) 200 (fun p => p*(Rx ((K n:ℚ)/p):ℝ)*Real.log p) +
    1000*201^2*θ (37/20*K n):=by
 have hθ:θ (37/20*K n) = ∑ p∈Ps n,Real.log p:=by
  have h2h:(37/20:ℝ)*K n=2*dim n:=by simp only [K,dim]; push_cast; ring
  rw [Chebyshev.theta,h2h,sum_primes_le_eq (by positivity) le_rfl]
  refine sum_congr rfl fun p hp => ?_
  rw [if_pos]
  have:=(mem_Ps.1 hp).1
  exact_mod_cast (by omega:p≤2*dim n)
 rw [hθ,psum,mul_sum,← sum_add_distrib]
 refine sum_le_sum fun p hp => ?_
 have hp':=mem_Ps.1 hp
 have hp0:0 < p:=hp'.2.pos
 have hlog:0 ≤ Real.log p:=Real.log_nonneg (by exact_mod_cast hp'.2.one_lt.le)
 have hp0':(0:ℚ) < p:=by exact_mod_cast hp0
 by_cases h1:p*200 ≤ K n
 ·have hc : ¬(20/37≤(K n:ℚ)/p∧(K n:ℚ)/p<200):=by
   rintro ⟨-,h⟩
   rw [div_lt_iff₀ hp0'] at h
   have:(K n:ℚ)<200*p:=h
   have:K n<200*p:=by exact_mod_cast this
   omega
  rw [if_pos h1,if_neg hc]
  linarith [mul_nonneg (by norm_num:(0:ℝ)≤1000*201^2) hlog]
 ·have hc:20/37≤(K n:ℚ)/p∧(K n:ℚ)/p<200:=by
   constructor
   ·rw [le_div_iff₀ hp0']
    have:p≤2*dim n:=by omega
    have:(p:ℚ)≤2*dim n:=by exact_mod_cast this
    have e:(2*dim n:ℚ)=37/20*K n:=by simp only [K,dim]; push_cast; ring
    linarith
   ·rw [div_lt_iff₀ hp0']
    exact_mod_cast (by omega:K n<200*p)
  rw [if_neg h1,if_pos hc]
  have hb:=neg_Lexp_le_large hp'.2 hK (not_le.1 h1)
  have hb' : -(Lexp p n 200:ℝ) ≤ p*(Rx ((K n:ℚ)/p):ℝ)+1000*201^2:=by
   exact_mod_cast hb
  nlinarith [mul_le_mul_of_nonneg_right hb' hlog]
end Zeta5
end

-- Andreief
section
open MeasureTheory Matrix Equiv
namespace Zeta5
variable {α:Type*} [MeasurableSpace α] {μ:Measure α} [SigmaFinite μ] {n:ℕ}
def vdet (φ:Fin n → α → ℝ) (y:Fin n → α):ℝ:=(Matrix.of fun i k => φ i (y k)).det
omit [MeasurableSpace α] in
theorem vdet_sq_mul_prod (φ:Fin n → α → ℝ) (ρ:α → ℝ) (y:Fin n → α) :
  vdet φ y^2 * ∏ k,ρ (y k) =
   ∑ σ:Perm (Fin n), ∑ τ:Perm (Fin n),((Perm.sign σ:ℤ)*(Perm.sign τ:ℤ):ℝ) *
    ∏ i,(φ (σ i) (y i)*φ (τ i) (y i)*ρ (y i)):=by
 simp only [vdet,det_apply',of_apply]
 rw [sq,Finset.sum_mul_sum,Finset.sum_mul]
 refine Finset.sum_congr rfl fun σ _ => ?_
 rw [Finset.sum_mul]
 refine Finset.sum_congr rfl fun τ _ => ?_
 rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
 ring
theorem andreief (φ:Fin n → α → ℝ) (ρ:α → ℝ)
  (hint : ∀ i j,Integrable (fun y => φ i y*φ j y*ρ y) μ) :
  (Matrix.of fun i j => ∫ y,φ i y*φ j y*ρ y ∂μ).det*n.factorial =
   ∫ y,vdet φ y^2 * ∏ k,ρ (y k) ∂(Measure.pi fun _ => μ):=by
 set A:=Matrix.of fun i j => ∫ y,φ i y*φ j y*ρ y ∂μ with hA
 simp_rw [vdet_sq_mul_prod]
 have hprod : ∀ σ τ:Perm (Fin n),Integrable
   (fun y:Fin n → α => ∏ i,(φ (σ i) (y i)*φ (τ i) (y i)*ρ (y i)))
   (Measure.pi fun _ => μ):=fun σ τ =>
  Integrable.fintype_prod (f:=fun i y => φ (σ i) y*φ (τ i) y*ρ y) fun i => hint _ _
 rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
  (hprod σ τ).const_mul _]
 have hterm : ∀ σ τ:Perm (Fin n), ∫ y,((Perm.sign σ:ℤ)*(Perm.sign τ:ℤ):ℝ) *
   ∏ i,(φ (σ i) (y i)*φ (τ i) (y i)*ρ (y i)) ∂(Measure.pi fun _ => μ) =
   ((Perm.sign σ:ℤ)*(Perm.sign τ:ℤ):ℝ) *
    ∏ i, ∫ y,φ (σ i) y*φ (τ i) y*ρ y ∂μ:=by
  intro σ τ
  rw [integral_const_mul,
   integral_fintype_prod_eq_prod (fun i z => φ (σ i) z*φ (τ i) z*ρ z)]
 simp_rw [integral_finsetSum _ fun τ _ => (hprod _ τ).const_mul _,hterm]
 have hτ : ∀ τ:Perm (Fin n), ∑ σ:Perm (Fin n),((Perm.sign σ:ℤ):ℝ) *
   ∏ i, ∫ y,φ (σ i) y*φ (τ i) y*ρ y ∂μ=(Perm.sign τ:ℤ)*A.det:=by
  intro τ
  rw [← det_permute' τ A,det_apply']
  rfl
 rw [Finset.sum_comm]
 have hsq : ∀ τ:Perm (Fin n),((Perm.sign τ:ℤ):ℝ)*((Perm.sign τ:ℤ):ℝ)=1:=by
  intro τ
  rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]
 have hsum : ∀ τ:Perm (Fin n), ∑ σ:Perm (Fin n),
   ((Perm.sign σ:ℤ)*(Perm.sign τ:ℤ):ℝ) *
    ∏ i, ∫ y,φ (σ i) y*φ (τ i) y*ρ y ∂μ=A.det:=by
  intro τ
  calc
   ∑ σ:Perm (Fin n),((Perm.sign σ:ℤ)*(Perm.sign τ:ℤ):ℝ) *
     ∏ i, ∫ y,φ (σ i) y*φ (τ i) y*ρ y ∂μ
    = ((Perm.sign τ:ℤ):ℝ) * ∑ σ:Perm (Fin n),((Perm.sign σ:ℤ):ℝ) *
      ∏ i, ∫ y,φ (σ i) y*φ (τ i) y*ρ y ∂μ:=by
     rw [Finset.mul_sum]
     refine Finset.sum_congr rfl fun σ _ => ?_
     ring
   _=A.det:=by rw [hτ,← mul_assoc,hsq,one_mul]
 simp_rw [hsum]
 rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
  mul_comm]
end Zeta5
end

-- Enclose
section
open Real
namespace Zeta5.Enclose
def rdown (p:ℕ) (q:ℚ):ℚ:=(⌊q*2^p⌋ : ℚ)/2^p
def rup (p:ℕ) (q:ℚ):ℚ := -rdown p (-q)
theorem rdown_le (p:ℕ) (q:ℚ):rdown p q ≤ q:=by
 unfold rdown
 rw [div_le_iff₀ (by positivity)]
 exact Int.floor_le _
theorem le_rup (p:ℕ) (q:ℚ):q ≤ rup p q:=by
 unfold rup; linarith [rdown_le p (-q)]
theorem rdown_nonneg (p:ℕ) {q:ℚ} (hq:0 ≤ q):0 ≤ rdown p q:=by
 unfold rdown
 have:(0:ℤ) ≤ ⌊q*2^p⌋ := Int.floor_nonneg.2 (by positivity)
 have:(0:ℚ) ≤ ⌊q*2^p⌋ := by exact_mod_cast this
 positivity
theorem cast_rdown_le (p:ℕ) (q:ℚ):(rdown p q:ℝ) ≤ q:=by exact_mod_cast rdown_le p q
theorem le_cast_rup (p:ℕ) (q:ℚ):(q:ℝ) ≤ rup p q:=by exact_mod_cast le_rup p q
def atanhSum (z:ℚ):ℕ → ℚ
 | 0 => 0
 | n+1 => atanhSum z n+2*z^(2*n+1)/(2*n+1)
def atanhTail (z:ℚ) (n:ℕ):ℚ:=2*z^(2*n+1)/((2*n+1)*(1 - z^2))
theorem atanhSum_cast (z:ℚ) (n:ℕ) :
  (atanhSum z n:ℝ) = ∑ k∈Finset.range n,2*(1/(2*k+1))*(z:ℝ)^(2*k+1):=by
 induction n with
 | zero => simp [atanhSum]
 | succ n ih =>
  rw [atanhSum,Finset.sum_range_succ,← ih]
  push_cast
  ring
theorem atanhSum_mono {a b:ℚ} (ha:0 ≤ a) (hab:a ≤ b) (n:ℕ) :
  atanhSum a n ≤ atanhSum b n:=by
 induction n with
 | zero => simp [atanhSum]
 | succ n ih =>
  rw [atanhSum,atanhSum]
  have:a^(2*n+1) ≤ b^(2*n+1):=pow_le_pow_left₀ ha hab _
  have h2:(0:ℚ)<2*n+1:=by positivity
  have:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num:(0:ℚ)≤2))
   h2.le
  linarith
theorem atanhTail_mono {a b:ℚ} (ha:0 ≤ a) (hab:a ≤ b) (hb:b<1) (n:ℕ) :
  atanhTail a n ≤ atanhTail b n:=by
 unfold atanhTail
 have h1:a^(2*n+1) ≤ b^(2*n+1):=pow_le_pow_left₀ ha hab _
 have h2:0<1 - b^2:=by nlinarith
 have h3:1 - b^2≤1 - a^2:=by nlinarith
 have h4:(0:ℚ)<2*n+1:=by positivity
 have hb0:0 ≤ b:=ha.trans hab
 have h6:0<1 - a^2:=by linarith
 rw [div_le_div_iff₀ (mul_pos h4 h6) (mul_pos h4 h2)]
 have h5:0 ≤ a^(2*n+1):=by positivity
 have h7:0 ≤ b^(2*n+1):=by positivity
 calc
  2*a^(2*n+1)*((2*n+1)*(1 - b^2))
   ≤ 2*b^(2*n+1)*((2*n+1)*(1 - b^2)):=by gcongr
  _≤2*b^(2*n+1)*((2*n+1)*(1 - a^2)):=by gcongr
theorem atanhSum_le {z:ℚ} (hz0:0 ≤ z) (hz1:z<1) (n:ℕ) :
  (atanhSum z n:ℝ) ≤ log ((1+z)/(1 - z)):=by
 have hz0':(0:ℝ) ≤ z:=by exact_mod_cast hz0
 have hz1':(z:ℝ)<1:=by exact_mod_cast hz1
 rw [atanhSum_cast,log_div (by linarith) (by linarith)]
 exact sum_le_hasSum _ (fun k _ => by positivity)
  (hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg hz0']))
theorem le_atanhSum_add {z:ℚ} (hz0:0 ≤ z) (hz1:z<1) (n:ℕ) :
  log ((1+z)/(1 - z))≤(atanhSum z n:ℝ)+atanhTail z n:=by
 have hz0':(0:ℝ) ≤ z:=by exact_mod_cast hz0
 have hz1':(z:ℝ)<1:=by exact_mod_cast hz1
 rw [log_div (by linarith) (by linarith)]
 have h:=hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg hz0'] : |(z:ℝ)| < 1)
 have htail:=(hasSum_nat_add_iff' n).2 h
 have hz2:(z:ℝ)^2<1:=by nlinarith
 have hgeom:HasSum (fun k:ℕ => 2*(z:ℝ)^(2*n+1)/(2*n+1)*((z:ℝ)^2)^k)
   (2*(z:ℝ)^(2*n+1)/(2*n+1)*(1 - (z:ℝ)^2)⁻¹) :=
  (hasSum_geometric_of_lt_one (by positivity) hz2).mul_left _
 have hle:=hasSum_le (fun k => ?_) htail hgeom
 ·rw [atanhSum_cast,atanhTail]
  push_cast
  have:2*(z:ℝ)^(2*n+1)/(2*n+1)*(1 - (z:ℝ)^2)⁻¹ =
    2*(z:ℝ)^(2*n+1)/((2*n+1)*(1 - (z:ℝ)^2)):=by
   field_simp
  linarith
 ·have hk:(1:ℝ)/(2*((k+n:ℕ):ℝ)+1)≤1/(2*n+1) :=
   one_div_le_one_div_of_le (by positivity)
    (by push_cast; linarith [(k.cast_nonneg:(0:ℝ) ≤ k)])
  have hp:(z:ℝ)^(2*(k+n)+1)=(z:ℝ)^(2*n+1)*((z:ℝ)^2)^k:=by
   rw [← pow_mul,← pow_add]; ring_nf
  calc
   2*(1/(2*((k+n:ℕ):ℝ)+1))*(z:ℝ)^(2*(k+n)+1)
    ≤ 2*(1/(2*n+1))*(z:ℝ)^(2*(k+n)+1):=by gcongr
   _=2*(z:ℝ)^(2*n+1)/(2*n+1)*((z:ℝ)^2)^k:=by rw [hp]; ring
theorem one_add_div_one_sub {y:ℚ} (hy:1 ≤ y) :
  (1+((y - 1)/(y+1):ℚ))/(1 - (y - 1)/(y+1))=y:=by
 have:y+1≠0:=by linarith
 field_simp
 ring
def logGeLo (n p:ℕ) (y:ℚ):ℚ:=atanhSum (rdown p ((y - 1)/(y+1))) n
def logGeHi (n p:ℕ) (y:ℚ):ℚ :=
 let z:=rup p ((y - 1)/(y+1))
 if z<1 then atanhSum z n+atanhTail z n else y - 1
theorem logGeLo_le (n p:ℕ) {y:ℚ} (hy:1 ≤ y):(logGeLo n p y:ℝ) ≤ log y:=by
 set z:=(y - 1)/(y+1) with hz
 have hz0:0 ≤ z:=div_nonneg (by linarith) (by linarith)
 have hz1:z<1:=by rw [hz,div_lt_one (by linarith)]; linarith
 have h:=atanhSum_le (rdown_nonneg p hz0) ((rdown_le p z).trans_lt hz1) n
 have hmono:log ((1+(rdown p z:ℝ))/(1 - rdown p z)) ≤ log ((1+(z:ℝ))/(1 - z)):=by
  have h1:(rdown p z:ℝ) ≤ z:=cast_rdown_le p z
  have h0:(0:ℝ) ≤ rdown p z:=by exact_mod_cast rdown_nonneg p hz0
  have hz1':(z:ℝ)<1:=by exact_mod_cast hz1
  refine log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith
 have hy':((1+(z:ℝ))/(1 - z))=y:=by exact_mod_cast one_add_div_one_sub hy
 rw [hy'] at hmono
 exact h.trans hmono
theorem le_logGeHi (n p:ℕ) {y:ℚ} (hy:1 ≤ y):log y≤(logGeHi n p y:ℝ):=by
 set z:=(y - 1)/(y+1) with hz
 have hz0:0 ≤ z:=div_nonneg (by linarith) (by linarith)
 have hz1:z<1:=by rw [hz,div_lt_one (by linarith)]; linarith
 unfold logGeHi
 dsimp only
 split_ifs with h
 ·have hzz:=le_rup p z
  have h1:=le_atanhSum_add hz0 hz1 n
  have hy':((1+(z:ℝ))/(1 - z))=y:=by exact_mod_cast one_add_div_one_sub hy
  rw [hy'] at h1
  have h2:=atanhSum_mono hz0 hzz n
  have h3:=atanhTail_mono hz0 hzz h n
  have:(atanhSum z n:ℝ)+atanhTail z n ≤ atanhSum (rup p z) n+atanhTail (rup p z) n:=by
   exact_mod_cast add_le_add h2 h3
  push_cast
  linarith
 ·push_cast
  exact (log_le_sub_one_of_pos (by exact_mod_cast (by linarith:(0:ℚ) < y)))
def findExp:ℕ → ℚ → ℤ → ℤ
 | 0,_,e => e
 | n+1,y,e => if y<1 then findExp n (2*y) (e - 1) else
   if 2 ≤ y then findExp n (y/2) (e+1) else e
def log2Lo:ℚ:=6931471805599453094/10^19
def log2Hi:ℚ:=6931471805599453095/10^19
theorem log2Lo_le:(log2Lo:ℝ) ≤ log 2:=by
 have h:=logGeLo_le 20 80 (y:=2) (by norm_num)
 have:log2Lo ≤ logGeLo 20 80 2:=by decide +kernel
 have:(log2Lo:ℝ) ≤ logGeLo 20 80 2:=by exact_mod_cast this
 push_cast at h
 linarith
theorem le_log2Hi:log 2≤(log2Hi:ℝ):=by
 have h:=le_logGeHi 20 80 (y:=2) (by norm_num)
 have:logGeHi 20 80 2 ≤ log2Hi:=by decide +kernel
 have:(logGeHi 20 80 2:ℝ) ≤ log2Hi:=by exact_mod_cast this
 push_cast at h
 linarith
def logPosLo (n p:ℕ) (y:ℚ):ℚ:=if 1 ≤ y then logGeLo n p y else -logGeHi n p y⁻¹
def logPosHi (n p:ℕ) (y:ℚ):ℚ:=if 1 ≤ y then logGeHi n p y else -logGeLo n p y⁻¹
theorem logPosLo_le (n p:ℕ) {y:ℚ} (hy:0 < y):(logPosLo n p y:ℝ) ≤ log y:=by
 unfold logPosLo
 split_ifs with h
 ·exact logGeLo_le n p h
 ·have h1:1 ≤ y⁻¹:=(one_le_inv₀ hy).2 (by linarith [not_le.1 h])
  have:=le_logGeHi n p h1
  push_cast at this ⊢
  rw [log_inv] at this
  linarith
theorem le_logPosHi (n p:ℕ) {y:ℚ} (hy:0 < y):log y≤(logPosHi n p y:ℝ):=by
 unfold logPosHi
 split_ifs with h
 ·exact le_logGeHi n p h
 ·have h1:1 ≤ y⁻¹:=(one_le_inv₀ hy).2 (by linarith [not_le.1 h])
  have:=logGeLo_le n p h1
  push_cast at this ⊢
  rw [log_inv] at this
  linarith
def logLo (n p:ℕ) (x:ℚ):ℚ :=
 let e:=findExp 400 x 0
 rdown p (e*(if 0 ≤ e then log2Lo else log2Hi)+logPosLo n p (x/2^e))
def logHi (n p:ℕ) (x:ℚ):ℚ :=
 let e:=findExp 400 x 0
 rup p (e*(if 0 ≤ e then log2Hi else log2Lo)+logPosHi n p (x/2^e))
theorem log_eq_exp_add {x:ℝ} (hx:0 < x) (e:ℤ) :
  log x=e*log 2+log (x/2^e):=by
 rw [log_div hx.ne' (by positivity),Real.log_zpow]
 ring
theorem logLo_le (n p:ℕ) {x:ℚ} (hx:0 < x):(logLo n p x:ℝ) ≤ log x:=by
 unfold logLo
 set e:=findExp 400 x 0
 have hy:0 < x/2^e:=by positivity
 have h1:=logPosLo_le n p hy
 have h2:(e:ℝ)*((if 0 ≤ e then log2Lo else log2Hi:ℚ):ℝ) ≤ e*log 2:=by
  split_ifs with he
  ·exact mul_le_mul_of_nonneg_left log2Lo_le (by exact_mod_cast he)
  ·exact mul_le_mul_of_nonpos_left le_log2Hi (by exact_mod_cast (not_le.1 he).le)
 refine (cast_rdown_le _ _).trans ?_
 rw [log_eq_exp_add (by exact_mod_cast hx) e]
 push_cast at h1 h2 ⊢
 linarith
theorem le_logHi (n p:ℕ) {x:ℚ} (hx:0 < x):log x≤(logHi n p x:ℝ):=by
 unfold logHi
 set e:=findExp 400 x 0
 have hy:0 < x/2^e:=by positivity
 have h1:=le_logPosHi n p hy
 have h2:e*log 2≤(e:ℝ)*((if 0 ≤ e then log2Hi else log2Lo:ℚ):ℝ):=by
  split_ifs with he
  ·exact mul_le_mul_of_nonneg_left le_log2Hi (by exact_mod_cast he)
  ·exact mul_le_mul_of_nonpos_left log2Lo_le (by exact_mod_cast (not_le.1 he).le)
 refine le_trans ?_ (le_cast_rup _ _)
 rw [log_eq_exp_add (by exact_mod_cast hx) e]
 push_cast at h1 h2 ⊢
 linarith
def piLo:ℚ:=314159265358979323846/10^20
def piHi:ℚ:=314159265358979323847/10^20
theorem piLo_le:(piLo:ℝ) ≤ π:=by
 have:=pi_gt_d20
 unfold piLo
 push_cast
 norm_num at this ⊢
 linarith
theorem le_piHi:π≤(piHi:ℝ):=by
 have:=pi_lt_d20
 unfold piHi
 push_cast
 norm_num at this ⊢
 linarith
def atanSum (x:ℚ):ℕ → ℚ
 | 0 => 0
 | m+1 => atanSum x m+(-1)^m*x^(2*m+1)/(2*m+1)
theorem atanSum_cast (x:ℚ) (m:ℕ) :
  (atanSum x m:ℝ) =
   ∑ i∈Finset.range m,(-1)^i*((x:ℝ)^(2*i+1)/((2*i+1:ℕ):ℝ)):=by
 induction m with
 | zero => simp [atanSum]
 | succ m ih =>
  rw [atanSum,Finset.sum_range_succ,← ih]
  push_cast
  ring
theorem tendsto_atanSum {x:ℚ} (hx0:0 ≤ x) (hx1:x<1) :
  Filter.Tendsto (fun m => ∑ i∈Finset.range m,
   (-1)^i*((x:ℝ)^(2*i+1)/((2*i+1:ℕ):ℝ))) Filter.atTop
   (nhds (arctan x)):=by
 have hx : ‖(x:ℝ)‖ < 1:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (by exact_mod_cast hx0)]; exact_mod_cast hx1
 have:=(Real.hasSum_arctan hx).tendsto_sum_nat
 simpa only [mul_div_assoc] using this
theorem antitone_atanTerm {x:ℚ} (hx0:0 ≤ x) (hx1:x<1) :
  Antitone fun i:ℕ => (x:ℝ)^(2*i+1)/((2*i+1:ℕ):ℝ):=by
 have h0:(0:ℝ) ≤ x:=by exact_mod_cast hx0
 have h1:(x:ℝ)≤1:=by exact_mod_cast hx1.le
 refine antitone_nat_of_succ_le fun i => ?_
 have hp:(x:ℝ)^(2*(i+1)+1)≤(x:ℝ)^(2*i+1) :=
  pow_le_pow_of_le_one h0 h1 (by omega)
 have hd:((2*i+1:ℕ):ℝ)≤((2*(i+1)+1:ℕ):ℝ):=by
  exact_mod_cast (by omega:2*i+1≤2*(i+1)+1)
 exact div_le_div₀ (by positivity) hp (by positivity) hd
theorem atanSum_even_le {x:ℚ} (hx0:0 ≤ x) (hx1:x<1) (m:ℕ) :
  (atanSum x (2*m):ℝ) ≤ arctan x:=by
 rw [atanSum_cast]
 exact Antitone.alternating_series_le_tendsto (tendsto_atanSum hx0 hx1)
  (antitone_atanTerm hx0 hx1) m
theorem le_atanSum_odd {x:ℚ} (hx0:0 ≤ x) (hx1:x<1) (m:ℕ) :
  arctan x≤(atanSum x (2*m+1):ℝ):=by
 rw [atanSum_cast]
 exact Antitone.tendsto_le_alternating_series (tendsto_atanSum hx0 hx1)
  (antitone_atanTerm hx0 hx1) m
def atan0Lo (p m:ℕ) (x:ℚ):ℚ :=
 if rdown p x<1 then atanSum (rdown p x) (2*m) else 0
def atan0Hi (p m:ℕ) (x:ℚ):ℚ :=
 if rup p x<1 then atanSum (rup p x) (2*m+1) else piHi/2
theorem atan0Lo_le (p m:ℕ) {x:ℚ} (hx:0 ≤ x):(atan0Lo p m x:ℝ) ≤ arctan x:=by
 unfold atan0Lo
 split_ifs with h
 ·refine (atanSum_even_le (rdown_nonneg p hx) h m).trans ?_
  exact arctan_strictMono.monotone (cast_rdown_le p x)
 ·push_cast
  exact arctan_nonneg.2 (by exact_mod_cast hx)
theorem le_atan0Hi (p m:ℕ) {x:ℚ} (hx:0 ≤ x):arctan x≤(atan0Hi p m x:ℝ):=by
 unfold atan0Hi
 split_ifs with h
 ·exact (arctan_strictMono.monotone (le_cast_rup p x)).trans
   (le_atanSum_odd (hx.trans (le_rup p x)) h m)
 ·push_cast
  have:=le_piHi
  linarith [arctan_lt_pi_div_two (x:ℝ)]
theorem arctan_add_arctan_div {x:ℝ} (hx0:0 ≤ x) :
  arctan x+arctan ((1 - x)/(1+x))=π/4:=by
 have h1:0<1+x:=by linarith
 rw [arctan_add (by rw [mul_div_assoc',div_lt_one h1]; nlinarith),← arctan_one]
 congr 1
 have e1:x+(1 - x)/(1+x)=(1+x^2)/(1+x):=by field_simp; ring
 have e2:1 - x*((1 - x)/(1+x))=(1+x^2)/(1+x):=by field_simp; ring
 rw [e1,e2,div_self (by positivity)]
def atanMidLo (p m:ℕ) (x:ℚ):ℚ :=
 if 1/2 < x then piLo/4 - atan0Hi p m ((1 - x)/(1+x)) else atan0Lo p m x
def atanMidHi (p m:ℕ) (x:ℚ):ℚ :=
 if 1/2 < x then piHi/4 - atan0Lo p m ((1 - x)/(1+x)) else atan0Hi p m x
theorem atanMidLo_le (p m:ℕ) {x:ℚ} (hx0:0 ≤ x) (hx1:x≤1) :
  (atanMidLo p m x:ℝ) ≤ arctan x:=by
 unfold atanMidLo
 split_ifs with h
 ·have hw:0≤(1 - x)/(1+x):=div_nonneg (by linarith) (by linarith)
  have h1:=le_atan0Hi p m hw
  have h2:=arctan_add_arctan_div (x:=(x:ℝ)) (by exact_mod_cast hx0)
  have:=piLo_le
  push_cast at h1 ⊢
  linarith
 ·exact atan0Lo_le p m hx0
theorem le_atanMidHi (p m:ℕ) {x:ℚ} (hx0:0 ≤ x) (hx1:x≤1) :
  arctan x≤(atanMidHi p m x:ℝ):=by
 unfold atanMidHi
 split_ifs with h
 ·have hw:0≤(1 - x)/(1+x):=div_nonneg (by linarith) (by linarith)
  have h1:=atan0Lo_le p m hw
  have h2:=arctan_add_arctan_div (x:=(x:ℝ)) (by exact_mod_cast hx0)
  have:=le_piHi
  push_cast at h1 ⊢
  linarith
 ·exact le_atan0Hi p m hx0
def atanLo (p m:ℕ) (x:ℚ):ℚ :=
 if 1 < x then piLo/2 - atanMidHi p m x⁻¹ else atanMidLo p m x
def atanHi (p m:ℕ) (x:ℚ):ℚ :=
 if 1 < x then piHi/2 - atanMidLo p m x⁻¹ else atanMidHi p m x
theorem atanLo_le (p m:ℕ) {x:ℚ} (hx:0 ≤ x):(atanLo p m x:ℝ) ≤ arctan x:=by
 unfold atanLo
 split_ifs with h
 ·have hx':(0:ℝ) < x:=by exact_mod_cast (zero_lt_one.trans h)
  have h1:=le_atanMidHi p m (inv_nonneg.2 hx) (inv_le_one_of_one_le₀ h.le)
  have h2:=arctan_inv_of_pos hx'
  have:=piLo_le
  push_cast at h1 ⊢
  linarith
 ·exact atanMidLo_le p m hx (not_lt.1 h)
theorem le_atanHi (p m:ℕ) {x:ℚ} (hx:0 ≤ x):arctan x≤(atanHi p m x:ℝ):=by
 unfold atanHi
 split_ifs with h
 ·have hx':(0:ℝ) < x:=by exact_mod_cast (zero_lt_one.trans h)
  have h1:=atanMidLo_le p m (inv_nonneg.2 hx) (inv_le_one_of_one_le₀ h.le)
  have h2:=arctan_inv_of_pos hx'
  have:=le_piHi
  push_cast at h1 ⊢
  linarith
 ·exact le_atanMidHi p m hx (not_lt.1 h)
def sqrtNewton (p:ℕ) (x:ℚ):ℕ → ℚ → ℚ
 | 0,s => s
 | k+1,s => sqrtNewton p x k (rup p ((s+x/s)/2))
def sqrtHi (p:ℕ) (x:ℚ):ℚ :=
 let s:=sqrtNewton p x 10 (2^(findExp 400 x 0/2+1))
 if 0 ≤ s∧x ≤ s*s then s else x+1
def sqrtLo (p:ℕ) (x:ℚ):ℚ :=
 let s:=rdown p (x/sqrtHi p x)
 if 0 ≤ s∧s*s ≤ x then s else 0
theorem le_sqrtHi (p:ℕ) {x:ℚ} (hx:0 ≤ x) : √(x:ℝ)≤(sqrtHi p x:ℝ):=by
 unfold sqrtHi
 dsimp only
 split_ifs with h
 ·rw [sqrt_le_left (by exact_mod_cast h.1)]
  exact_mod_cast (by nlinarith [h.2]:x ≤ _^2)
 ·rw [sqrt_le_left (by push_cast; positivity)]
  push_cast
  nlinarith [(by exact_mod_cast hx:(0:ℝ) ≤ x)]
theorem sqrtLo_le (p:ℕ) {x:ℚ} (hx:0 ≤ x):(sqrtLo p x:ℝ) ≤ √(x:ℝ):=by
 unfold sqrtLo
 dsimp only
 split_ifs with h
 ·rw [le_sqrt (by exact_mod_cast h.1) (by exact_mod_cast hx)]
  exact_mod_cast (by nlinarith [h.2]:_^2 ≤ x)
 ·push_cast
  exact sqrt_nonneg _
theorem sqrtLo_nonneg (p:ℕ) (x:ℚ):0 ≤ sqrtLo p x:=by
 unfold sqrtLo
 dsimp only
 split_ifs with h
 ·exact h.1
 ·exact le_rfl
end Zeta5.Enclose
end

-- PotentialData
section
namespace Zeta5
def table2Raw:List (ℕ × ℕ):=[
 (0,1),(7174131,200000000000),(21522393,400000000000),(7174131,100000000000),(14825913,200000000000),(78667711,1000000000000),(85815639,1000000000000),(19269871,200000000000),(55761057,500000000000),(33336783,250000000000),(82548843,500000000000),(53051547,250000000000),(496117379,2000000000000),(283911191,1000000000000),(170058951,500000000000),(396324613,1000000000000),(974522519,2000000000000),(289098953,500000000000),(729961631,1000000000000),(1611686987,2000000000000),(220431339,250000000000),(4047462733,4000000000000),(2284012021,2000000000000),(5088585351,4000000000000),(280457333,200000000000),(6519108259,4000000000000),(3714534929,2000000000000),(8339031457,4000000000000),(289031033,125000000000),(124379927,40000000000),(7016246261,2000000000000),(1953374043,500000000000),(59205077,10000000000),(59205079,10000000000),(8992695531,1000000000000),(19572466643,2000000000000),(40732008867,4000000000000),(1322471389,125000000000),(4549323561,400000000000),(12166846693,1000000000000),(3068199571,200000000000),(255845148549,16000000000000),(133117165709,8000000000000),(108571569141,6400000000000),(276623514287,16000000000000),(563636211443,32000000000000),(71753174289,4000000000000),(584414577181,32000000000000),(11896075201,640000000000),(605192942919,32000000000000),(153895531447,8000000000000),(318180245763,16000000000000),(41071178579,2000000000000),(34934779437,1600000000000),(92531540027,4000000000000),(6432545181,250000000000),(213931144553,8000000000000),(435951987867,16000000000000),(111010421657,4000000000000),(452131385389,16000000000000),(912352469539,32000000000000),(9204421683,320000000000),(928531867061,32000000000000),(468310782911,16000000000000),(944711264583,32000000000000),(59550060209,2000000000000),(192178132421,6400000000000),(484490180433,16000000000000),(977070059627,32000000000000),(246289939597,8000000000000),(100133915591,3200000000000),(127189819179,4000000000000),(516848975477,16000000000000),(262469337119,8000000000000),(6763975897,200000000000),(278648734641,8000000000000),(143369216701,4000000000000),(75729457731,2000000000000),(20954789123,500000000000),(694494763253,16000000000000),(1412931037823,32000000000000),(71843627457,1600000000000),(2897686609597,64000000000000),(1460814060457,32000000000000),(2945569632231,64000000000000),(742377785887,16000000000000),(598690530973,12800000000000),(1508697083091,32000000000000),(3041335677499,64000000000000),(191579824301,4000000000000),(3089218700133,64000000000000),(62263204229,1280000000000),(3137101722767,64000000000000),(790260808521,16000000000000),(3184984745401,64000000000000),(1604463128359,32000000000000),(646573553607,12800000000000),(407101159919,8000000000000),(1652346150993,32000000000000),(167628766231,3200000000000),(1700229173627,32000000000000),(107760667809,2000000000000),(886026853789,16000000000000),(454984182553,8000000000000),(47892569387,800000000000),(502867205187,8000000000000),(65851089563,1000000000000),(2140864814337,32000000000000),(1087247381329,16000000000000),(2208124710979,32000000000000),(4449879370279,64000000000000),(22417546593,320000000000),(4517139266921,64000000000000),(2275384607621,32000000000000),(4584399163563,64000000000000),(1154507277971,16000000000000),(930331812041,12800000000000),(2342644504263,32000000000000),(9404207965373,128000000000000),(4718918956847,64000000000000),(1894293572403,25600000000000),(297034306573,4000000000000),(9538727758657,128000000000000),(4786178853489,64000000000000),(9605987655299,128000000000000),(481980880181,6400000000000),(9673247551941,128000000000000),(4853438750131,64000000000000),(1221767174613,16000000000000),(4920698646773,64000000000000),(2477164297547,32000000000000),(997591708683,12800000000000),(627698561467,8000000000000),(5055218440057,64000000000000),(2544424194189,32000000000000),(5122478336699,64000000000000),(257805414251,3200000000000),(2611684090831,32000000000000),(165332127447,2000000000000),(2678943987473,32000000000000),(1356286967897,16000000000000),(694958458109,8000000000000),(1423546864539,16000000000000),(72858840643,800000000000),(762218354751,8000000000000),(24870259471,250000000000),(1614118950931,16000000000000),(818270647859,8000000000000),(331792728101,3200000000000),(3340349625797,32000000000000),(420346496323,4000000000000),(3385194315371,32000000000000),(1703808330079,16000000000000),(686007800989,6400000000000),(863115337433,8000000000000),(6927345044251,64000000000000),(3474883694519,32000000000000),(278887589353,2560000000000),(1748653019653,16000000000000),(7017034423399,64000000000000),(3519728384093,32000000000000),(7061879112973,64000000000000),(44276884111,400000000000),(7106723802547,64000000000000),(3564573073667,32000000000000),(7151568492121,64000000000000),(1793497709227,16000000000000),(1439282636339,12800000000000),(3609417763241,32000000000000),(7241257871269,64000000000000),(907960027007,8000000000000),(7286102560843,64000000000000),(730852490563,6400000000000),(7330947250417,64000000000000),(1838342398801,16000000000000),(3699107142389,32000000000000),(465191185897,4000000000000),(3743951831963,32000000000000),(15065496707,128000000000),(3788796521537,32000000000000),(952804716581,8000000000000),(3833641211111,32000000000000),(1928031777949,16000000000000),(121903382671,1000000000000),(1972876467523,16000000000000),(199529881231,1600000000000),(2017721157097,16000000000000),(510035875471,4000000000000),(1042494095729,8000000000000),(266229110129,2000000000000),(110976113009,800000000000),(72162863729,500000000000),(4675203313927,32000000000000),(2365991674599,16000000000000),(4788763384469,32000000000000),(9634306804209,64000000000000),(242277170987,1600000000000),(9747866874751,64000000000000),(4902323455011,32000000000000),(9861426945293,64000000000000),(2479551745141,16000000000000),(19893193996399,128000000000000),(1994997403167,12800000000000),(20006754066941,128000000000000),(5015883525553,32000000000000),(20120314137483,128000000000000),(10088547086377,64000000000000),(809354968321,5120000000000),(634082945103,4000000000000),(20347434278567,128000000000000),(10202107156919,64000000000000),(20460994349109,128000000000000),(1025888719219,6400000000000),(20574554419651,128000000000000),(10315667227461,64000000000000),(20688114490193,128000000000000),(2593111815683,16000000000000),(4160334912147,25600000000000),(10429227298003,64000000000000),(20915234631277,128000000000000),(5243003666637,32000000000000),(21028794701819,128000000000000),(2108557473709,12800000000000),(21142354772361,128000000000000),(1324945925477,8000000000000),(10656347439087,64000000000000),(5356563737179,32000000000000),(10769907509629,64000000000000),(108266875449,640000000000),(10883467580171,64000000000000),(5470123807721,32000000000000),(10997027650713,64000000000000),(345431490187,2000000000000),(5583683878263,32000000000000),(2820231956767,16000000000000),(1139448789761,6400000000000),(1438505996019,8000000000000),(2933792027309,16000000000000),(149528603129,800000000000),(3047352097851,16000000000000),(1552066066561,8000000000000),(201105762729,1000000000000),(3251812320751,16000000000000),(1642966218919,8000000000000),(132802102197,640000000000),(6674225226937,32000000000000),(838543168003,4000000000000),(6742465461111,32000000000000),(3388292789099,16000000000000),(1362141139057,6400000000000),(1711206453093,8000000000000),(13723771741831,64000000000000),(6878945929459,32000000000000),(2758402395201,12800000000000),(3456533023273,16000000000000),(13860252210179,64000000000000),(6947186163633,32000000000000),(13928492444353,64000000000000),(87266328509,400000000000),(13996732678527,64000000000000),(7015426397807,32000000000000),(14064972912701,64000000000000),(3524773257447,16000000000000),(4522628207,20480000000),(7083666631981,32000000000000),(14201453381049,64000000000000),(1779446687267,8000000000000),(14269693615223,64000000000000),(1430381373231,6400000000000),(14337933849397,64000000000000),(3593013491621,16000000000000),(14406174083571,64000000000000),(7220147100329,32000000000000),(2894882863549,12800000000000),(906783402177,4000000000000),(14542654551919,64000000000000),(7288387334503,32000000000000),(732250745159,3200000000000),(7356627568677,32000000000000),(1847686921441,8000000000000),(7424867802851,32000000000000),(3729493959969,16000000000000),(299724321481,1280000000000),(29403234977,125000000000),(7561348271199,32000000000000),(3797734194143,16000000000000),(383185431123,1600000000000),(3865974428317,16000000000000),(975023636351,4000000000000),(3934214662491,16000000000000),(1984167389789,8000000000000),(504571876719,2000000000000),(2052407623963,8000000000000),(41730554821,160000000000),(269345996903,1000000000000),(8696815458149,32000000000000),(4387279507701,16000000000000),(1770460514531,6400000000000),(17782348702563,64000000000000),(2232511532477,8000000000000),(17937835817069,64000000000000),(9007789687161,32000000000000),(723732917263,2560000000000),(4542766622207,16000000000000),(36419876534909,128000000000000),(18248810046081,64000000000000),(7315072729883,25600000000000),(9163276801667,32000000000000),(36730850763921,128000000000000),(18404297160587,64000000000000),(36886337878427,128000000000000),(231025508973,800000000000),(37041824992933,128000000000000),(18559784275093,64000000000000),(37197312107439,128000000000000),(9318763916173,32000000000000),(7470559844389,25600000000000),(18715271389599,64000000000000),(37508286336451,128000000000000),(4698253736713,16000000000000),(37663773450957,128000000000000),(3774151700821,12800000000000),(37819260565463,128000000000000),(9474251030679,32000000000000),(37974747679969,128000000000000),(19026245618611,64000000000000),(1525209391779,5120000000000),(2387998646983,8000000000000),(38285721908981,128000000000000),(19181732733117,64000000000000),(38441209023487,128000000000000),(1925947629037,6400000000000),(19337219847623,64000000000000),(4853740851219,16000000000000),(19492706962129,64000000000000),(9785225259691,32000000000000),(3929638815327,12800000000000),(616435551059,2000000000000),(19803681191141,64000000000000),(9940712374197,32000000000000),(200369118629,640000000000),(10096199488703,32000000000000),(2543485761489,8000000000000),(10251686603209,32000000000000),(5164715080231,16000000000000),(1310614659371,4000000000000),(5320202194737,16000000000000),(539794575199,1600000000000),(5475689309243,16000000000000),(86772388539,250000000000),(11190582883251,32000000000000),(1127430003351,3200000000000),(11358017183769,32000000000000),(22799751517797,64000000000000),(2860433583507,8000000000000),(4593437163663,12800000000000),(11525451484287,32000000000000),(23134620118833,64000000000000),(5804584317273,16000000000000),(46520391688443,128000000000000),(23302054419351,64000000000000),(46687825988961,128000000000000),(2338577156961,6400000000000),(46855260289479,128000000000000),(23469488719869,64000000000000),(47022694589997,128000000000000),(1472075366883,4000000000000),(9438025778103,25600000000000),(23636923020387,64000000000000),(47357563191033,128000000000000),(11860320085323,32000000000000),(47524997491551,128000000000000),(4760871464181,12800000000000),(47692431792069,128000000000000),(5972018617791,16000000000000),(47859866092587,128000000000000),(23971791621423,64000000000000),(9605460078621,25600000000000),(12027754385841,32000000000000),(48194734693623,128000000000000),(24139225921941,64000000000000),(48362168994141,128000000000000),(121114715361,320000000000),(48529603294659,128000000000000),(24306660222459,64000000000000),(48697037595177,128000000000000),(12195188686359,32000000000000),(9772894379139,25600000000000),(24474094522977,64000000000000),(6139452918309,16000000000000),(4928305764699,12800000000000),(12362622986877,32000000000000),(24808963124013,64000000000000),(777896258571,2000000000000),(24976397424531,64000000000000),(2506011457479,6400000000000),(25143831725049,64000000000000),(6306887218827,16000000000000),(12697491587913,32000000000000),(3195302184543,8000000000000),(12864925888431,32000000000000),(1294864303869,3200000000000),(13032360188949,32000000000000),(1639509667401,4000000000000),(6641755819863,16000000000000),(3362736485061,8000000000000),(6809190120381,16000000000000),(86161340883,200000000000),(54181913021,125000000000),(436103903921,1000000000000),(219376251837,500000000000),(880153607101,2000000000000),(441401103427,1000000000000),(885450806607,2000000000000),(22202485159,50000000000),(890748006113,2000000000000),(446698302933,1000000000000),(896045205619,2000000000000),(1794739010991,4000000000000),(224673451343,500000000000),(1800036210497,4000000000000),(7210739241,16000000000),(1805333410003,4000000000000),(451995502439,1000000000000),(1810630609509,4000000000000),(906639604631,2000000000000),(363185561803,800000000000),(28415256387,62500000000),(1821225008521,4000000000000),(911936804137,2000000000000),(1826522208027,4000000000000),(91458540389,200000000000),(1831819407533,4000000000000),(917234003643,2000000000000),(1837116607039,4000000000000),(229970650849,500000000000),(368482761309,800000000000),(922531203149,2000000000000),(1847711006051,4000000000000),(462589901451,1000000000000),(1853008205557,4000000000000),(185565680531,400000000000),(1858305405063,4000000000000),(116309625301,250000000000),(1863602604569,4000000000000),(933125602161,2000000000000),(467887100957,1000000000000),(938422801667,2000000000000),(47053570071,100000000000),(943720001173,2000000000000),(473184300463,1000000000000),(949017200679,2000000000000),(59479112527,125000000000),(190862880037,400000000000),(478481499969,1000000000000),(959611599691,2000000000000),(240565049861,500000000000),(19351147979,40000000000),(121606824807,250000000000),(489075898981,1000000000000),(245862249367,500000000000),(494373098487,1000000000000),(1553192807,3125000000),(499670297993,1000000000000),(504967497499,1000000000000),(102052939401,200000000000),(515561896511,1000000000000),(16577867570387,32000000000000),(8328877226211,16000000000000),(16737641334457,32000000000000),(33555169550949,64000000000000),(4204382054123,8000000000000),(33714943315019,64000000000000),(16897415098527,32000000000000),(33874717079089,64000000000000),(8488650990281,16000000000000),(34034490843159,64000000000000),(17057188862597,32000000000000),(34194264607229,64000000000000),(68468416096493,128000000000000),(2142134468079,4000000000000),(68628189860563,128000000000000),(34354038371299,64000000000000),(68787963624633,128000000000000),(17216962626667,32000000000000),(68947737388703,128000000000000),(34513812135369,64000000000000),(69107511152773,128000000000000),(8648424754351,16000000000000),(69267284916843,128000000000000),(34673585899439,64000000000000),(69427058680913,128000000000000),(17376736390737,32000000000000),(69586832444983,128000000000000),(34833359663509,64000000000000),(69746606209053,128000000000000),(4364155818193,8000000000000),(69906379973123,128000000000000),(34993133427579,64000000000000),(70066153737193,128000000000000),(17536510154807,32000000000000),(35152907191649,64000000000000),(8808198518421,16000000000000),(35312680955719,64000000000000),(17696283918877,32000000000000),(35472454719789,64000000000000),(1111010675057,2000000000000),(35632228483859,64000000000000),(17856057682947,32000000000000),(35792002247929,64000000000000),(8967972282491,16000000000000),(35951776011999,64000000000000),(18015831447017,32000000000000),(36111549776069,64000000000000),(4523929582263,8000000000000),(18175605211087,32000000000000),(9127746046561,16000000000000),(18335378975157,32000000000000),(2301908232149,4000000000000),(18495152739227,32000000000000),(9287519810631,16000000000000),(4683703346333,8000000000000),(9447293574701,16000000000000),(297724389273,500000000000),(19123153518409,32000000000000),(9595973061673,16000000000000),(19260738728283,32000000000000),(38590270061503,64000000000000),(966476566661,1600000000000),(38727855271377,64000000000000),(19398323938157,32000000000000),(38865440481251,64000000000000),(9733558271547,16000000000000),(312024205529,512000000000),(19535909148031,32000000000000),(39140610900999,64000000000000),(2450587719121,4000000000000),(39278196110873,64000000000000),(3934698871581,6400000000000),(39415781320747,64000000000000),(9871143481421,16000000000000),(39553366530621,64000000000000),(19811079567779,32000000000000),(7938190348099,12800000000000),(4969968043179,8000000000000),(39828536950369,64000000000000),(19948664777653,32000000000000),(39966122160243,64000000000000),(2001745738259,3200000000000),(40103707370117,64000000000000),(20086249987527,32000000000000),(40241292579991,64000000000000),(1259690162029,2000000000000),(8075775557973,12800000000000),(20223835197401,32000000000000),(40516462999739,64000000000000),(10146313901169,16000000000000),(40654048209613,64000000000000),(814456816291,1280000000000),(40791633419487,64000000000000),(5107553253053,8000000000000),(20499005617149,32000000000000),(10283899111043,16000000000000),(20636590827023,32000000000000),(517634585799,800000000000),(20774176036897,32000000000000),(10421484320917,16000000000000),(20911761246771,32000000000000),(5245138462927,8000000000000),(10559069530791,16000000000000),(664241383483,1000000000000),(4261528693017,6400000000000),(10679781329357,16000000000000),(21411481852343,32000000000000),(5365850261493,8000000000000),(21515320239601,32000000000000),(43082559672831,64000000000000),(2156723943323,3200000000000),(43186398060089,64000000000000),(21619158626859,32000000000000),(43290236447347,64000000000000),(2708884727561,4000000000000),(8678814966921,12800000000000),(21722997014117,32000000000000),(43497913221863,64000000000000),(10887458103873,16000000000000),(43601751609121,64000000000000),(174614683211,256000000000),(43705589996379,64000000000000),(5469688648751,8000000000000),(43809428383637,64000000000000),(21930673788633,32000000000000),(8782653354179,12800000000000),(10991296491131,16000000000000),(44017105158153,64000000000000),(22034512175891,32000000000000),(44120943545411,64000000000000),(276080392119,400000000000),(44224781932669,64000000000000),(22138350563149,32000000000000),(44328620319927,64000000000000),(11095134878389,16000000000000),(8886491741437,12800000000000),(22242188950407,32000000000000),(5573527036009,8000000000000),(4469205467533,6400000000000),(11198973265647,16000000000000),(22449865724923,32000000000000),(2812723114819,4000000000000),(22553704112181,32000000000000),(2260562330581,3200000000000),(22657542499439,32000000000000),(5677365423267,8000000000000),(22761380886697,32000000000000),(11406650040163,16000000000000),(89520072139,125000000000),(11489045952349,16000000000000),(4601713724651,6400000000000),(5759761335453,8000000000000),(23069522060369,32000000000000),(11549999389463,16000000000000),(23130475497483,32000000000000),(579023805401,800000000000),(23191428934597,32000000000000),(11610952826577,16000000000000),(23252382371711,32000000000000),(5820714772567,8000000000000),(932533432353,1280000000000),(11671906263691,16000000000000),(23374289245939,32000000000000),(1462797872781,2000000000000),(23435242683053,32000000000000),(2346571940161,3200000000000),(23496196120167,32000000000000),(5881668209681,8000000000000),(23557149557281,32000000000000),(11793813137919,16000000000000),(4723620598879,6400000000000),(2956072464119,4000000000000),(23679056431509,32000000000000),(11854766575033,16000000000000),(23740009868623,32000000000000),(1188524329359,1600000000000),(23800963305737,32000000000000),(11915720012147,16000000000000),(746637295669,1000000000000),(765809953469387,1024000000000000),(383531658086859,512000000000000),(768316678878049,1024000000000000),(38478502079119,51200000000000),(770823404286711,1024000000000000),(386038383495521,512000000000000),(773330129695373,1024000000000000),(96822936549963,128000000000000),(155167371020807,204800000000000),(388545108904183,512000000000000),(194899235804257,256000000000000),(78210366862569,102400000000000),(49038149627147,64000000000000),(393558559721507,512000000000000),(197405961212919,256000000000000),(396065285130169,512000000000000),(794637295669,1024000000000),(398572010538831,512000000000000),(199912686621581,256000000000000),(25145756165739,32000000000000),(202419412030243,256000000000000),(101836387367287,128000000000000),(40985227487781,51200000000000),(51544875035809,64000000000000),(104343112775949,128000000000000),(2639911887007,3200000000000),(106849838184611,128000000000000),(54051600444471,64000000000000),(27652481574401,32000000000000),(56558325853133,64000000000000),(7226461069683,8000000000000),(30159206983063,32000000000000),(15706284843697,16000000000000),(4239911887007,4000000000000),(18213010252359,16000000000000),(1946637295669,1600000000000),(2746637295669,2000000000000),(6746637295669,4000000000000),
 (2,1)]
def table2Points:List ℚ:=table2Raw.map fun p => (p.1:ℚ)/p.2
end Zeta5
end

-- Arcsine
section
open Real MeasureTheory Set Filter
namespace Zeta5
theorem abs_sub_re_eq {z w w':ℂ} (hz : ‖z‖ = 1) {c:ℝ} (hsum:w+w'=2*c)
  (hprod:w*w'=1) : |c - z.re| = ‖z - w‖ * ‖z - w'‖ / 2:=by
 have hnormSq:z*(starRingEnd ℂ) z=1:=by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; simp
 have key:(z - w)*(z - w')=z*((2*(z.re - c):ℝ):ℂ):=by
  have hre:((z.re:ℝ):ℂ)=(z+(starRingEnd ℂ) z)/2:=by
   rw [Complex.add_conj]; push_cast; ring
  push_cast
  rw [hre]
  linear_combination (-z)*hsum+hprod - hnormSq
 have:=congr_arg (‖·‖) key
 simp only [norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs] at this
 rw [this,abs_two,abs_sub_comm]
 ring
noncomputable def jouk (c:ℝ):ℂ × ℂ :=
 if |c| ≤ 1 then (c + √(1 - c^2)*Complex.I,c - √(1 - c^2)*Complex.I)
 else (c + √(c^2 - 1),c - √(c^2 - 1))
theorem jouk_sum (c:ℝ):(jouk c).1+(jouk c).2=2*c:=by
 unfold jouk; split_ifs <;> ring
theorem jouk_prod (c:ℝ):(jouk c).1*(jouk c).2=1:=by
 unfold jouk
 split_ifs with h
 ·have h1:(0:ℝ)≤1 - c^2:=by nlinarith [abs_le.1 h,sq_abs c]
  have hs:((√(1 - c^2):ℝ):ℂ)^2=1 - c^2:=by
   rw [← Complex.ofReal_pow,sq_sqrt h1]; push_cast; ring
  linear_combination hs - ((√(1 - c^2):ℝ):ℂ)^2*Complex.I_sq
 ·have h1:(0:ℝ) ≤ c^2 - 1:=by
   simp only [not_le] at h; nlinarith [sq_abs c,abs_nonneg c]
  have hs:((√(c^2 - 1):ℝ):ℂ)^2=c^2 - 1:=by
   rw [← Complex.ofReal_pow,sq_sqrt h1]; push_cast; ring
  linear_combination (-1:ℂ)*hs
theorem posLog_jouk (c:ℝ) :
  log⁺ ‖(jouk c).1‖ + log⁺ ‖(jouk c).2‖ = log (max 1 (|c| + √(c^2 - 1))):=by
 unfold jouk
 split_ifs with h
 ·have h1:(0:ℝ)≤1 - c^2:=by nlinarith [abs_le.1 h,sq_abs c]
  have hn : ∀ s:ℝ,s^2=1 - c^2 → ‖(c:ℂ)+s*Complex.I‖ = 1:=by
   intro s hs
   rw [Complex.norm_def,Complex.normSq_add_mul_I,show c^2+s^2=1 by linarith,sqrt_one]
  have e1:=hn (√(1 - c^2)) (sq_sqrt h1)
  have e2 : ‖(c:ℂ) - √(1 - c^2)*Complex.I‖ = 1:=by
   have:=hn (-√(1 - c^2)) (by rw [neg_sq,sq_sqrt h1])
   rwa [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at this
  rw [e1,e2,posLog_one,add_zero,sqrt_eq_zero'.2 (by linarith),add_zero,
   max_eq_left (by linarith [abs_le.1 h] : |c| ≤ 1),Real.log_one]
 ·simp only [not_le] at h
  have h1:0 ≤ c^2 - 1:=by nlinarith [sq_abs c,abs_nonneg c]
  set s := √(c^2 - 1) with hs
  have hs0:0 ≤ s:=sqrt_nonneg _
  have hss:s^2=c^2 - 1:=sq_sqrt h1
  have hs_lt:s < |c| := by
   by_contra hcon
   simp only [not_lt] at hcon
   nlinarith [sq_abs c,abs_nonneg c,mul_le_mul hcon hcon (abs_nonneg c) hs0]
  rw [show ((c:ℂ)+s)=((c+s:ℝ):ℂ) by push_cast; ring,
   show ((c:ℂ) - s)=((c - s:ℝ):ℂ) by push_cast; ring,Complex.norm_real,
   Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
   max_eq_right (by linarith:1 ≤ |c| + s)]
  rcases le_or_gt 0 c with hc | hc
  ·rw [abs_of_nonneg hc] at h hs_lt ⊢
   have hprod:(c+s)*(c - s)=1:=by nlinarith
   have h2 : |c - s| ≤ 1:=by
    rw [abs_of_pos (by linarith)]
    nlinarith
   rw [(posLog_eq_zero_iff |c - s|).2 (by rwa [abs_abs]),add_zero,
    posLog_eq_log (by rw [abs_abs,abs_of_pos (by linarith)]; linarith),log_abs]
  ·rw [abs_of_neg hc] at h hs_lt ⊢
   have h2 : |c+s| ≤ 1:=by
    rw [abs_of_neg (by linarith)]
    nlinarith
   rw [(posLog_eq_zero_iff |c+s|).2 (by rwa [abs_abs]),zero_add,
    posLog_eq_log (by rw [abs_abs,abs_of_neg (by linarith)]; linarith),
    abs_of_neg (by linarith:c - s<0)]
   congr 1
   ring
theorem log_abs_sub_mul_re_eventuallyEq (a:ℝ) {R:ℝ} (hR:0 < R) :
  (fun z:ℂ => log |a - R*z.re|) =ᶠ[codiscreteWithin (Metric.sphere 0 |1|)]
   fun z => log R+log ‖z - (jouk (a/R)).1‖ + log ‖z - (jouk (a/R)).2‖ - log 2:=by
 filter_upwards [self_mem_codiscreteWithin _,
  compl_finite_mem_codiscreteWithin (s:=Metric.sphere (0:ℂ) |1|)
   (Set.toFinite {(jouk (a/R)).1,(jouk (a/R)).2})] with z hz hzw
 simp only [abs_one,mem_sphere_iff_norm,sub_zero] at hz
 simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hzw
 have h1 : ‖z - (jouk (a/R)).1‖ ≠ 0:=norm_ne_zero_iff.2 (sub_ne_zero.2 hzw.1)
 have h2 : ‖z - (jouk (a/R)).2‖ ≠ 0:=norm_ne_zero_iff.2 (sub_ne_zero.2 hzw.2)
 have e : |a - R*z.re| = R*(‖z - (jouk (a/R)).1‖ * ‖z - (jouk (a/R)).2‖ / 2):=by
  rw [← abs_sub_re_eq hz (jouk_sum _) (jouk_prod _),← abs_of_pos hR,← abs_mul,
   abs_of_pos hR]
  congr 1
  field_simp
 rw [e,log_mul hR.ne' (by positivity),log_div (by positivity) two_ne_zero,log_mul h1 h2]
 ring
theorem circleIntegrable_log_abs_sub_mul_re (a:ℝ) {R:ℝ} (hR:0 < R) :
  CircleIntegrable (fun z:ℂ => log |a - R*z.re|) 0 1:=by
 refine (circleIntegrable_congr_codiscreteWithin (log_abs_sub_mul_re_eventuallyEq a hR)).2 ?_
 exact (((circleIntegrable_const _ _ _).add (circleIntegrable_log_norm_sub_const 1)).add
  (circleIntegrable_log_norm_sub_const 1)).sub (circleIntegrable_const _ _ _)
theorem circleAverage_log_abs_sub_mul_re (a:ℝ) {R:ℝ} (hR:0 < R) :
  circleAverage (fun z:ℂ => log |a - R*z.re|) 0 1 =
   log (R/2)+log (max 1 (|a/R| + √((a/R)^2 - 1))):=by
 set w:=(jouk (a/R)).1 with hw
 set w':=(jouk (a/R)).2 with hw'
 have i0:CircleIntegrable (fun _:ℂ => log R) 0 1:=circleIntegrable_const _ _ _
 have i1:CircleIntegrable (fun z:ℂ => log ‖z - w‖) 0 1:=circleIntegrable_log_norm_sub_const 1
 have i2:CircleIntegrable (fun z:ℂ => log ‖z - w'‖) 0 1 :=
  circleIntegrable_log_norm_sub_const 1
 have i01:CircleIntegrable (fun z:ℂ => log R+log ‖z - w‖) 0 1:=i0.add i1
 have i012:CircleIntegrable (fun z:ℂ => log R+log ‖z - w‖ + log ‖z - w'‖) 0 1 :=
  i01.add i2
 rw [circleAverage_congr_codiscreteWithin (log_abs_sub_mul_re_eventuallyEq a hR) one_ne_zero,
  circleAverage_fun_sub i012 (circleIntegrable_const _ _ _),circleAverage_fun_add i01 i2,
  circleAverage_fun_add i0 i1,circleAverage_const,circleAverage_const,
  circleAverage_log_norm_sub_const_eq_posLog,circleAverage_log_norm_sub_const_eq_posLog,
  add_assoc,hw,hw',posLog_jouk,log_div hR.ne' two_ne_zero]
 ring
noncomputable def arcsine (m R:ℝ):Measure ℝ :=
 ENNReal.ofReal (2*π)⁻¹ • (volume.restrict (Ioc 0 (2*π))).map fun θ => m+R*Real.cos θ
theorem integral_arcsine (m R:ℝ) {f:ℝ → ℝ} (hf:Measurable f) :
  ∫ u,f u ∂arcsine m R=circleAverage (fun z => f (m+R*z.re)) 0 1:=by
 rw [arcsine,integral_smul_measure,integral_map (by fun_prop) hf.aestronglyMeasurable,
  circleAverage_def,intervalIntegral.integral_of_le (by linarith [pi_pos]),
  ENNReal.toReal_ofReal (by have:=pi_pos; positivity)]
 congr 1
 refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
 simp [circleMap]
theorem integrable_arcsine_iff (m R:ℝ) {f:ℝ → ℝ} (hf:Measurable f) :
  Integrable f (arcsine m R)↔CircleIntegrable (fun z => f (m+R*z.re)) 0 1:=by
 rw [arcsine,integrable_smul_measure (by simpa using pi_pos) ENNReal.ofReal_ne_top,
  integrable_map_measure hf.aestronglyMeasurable (by fun_prop),CircleIntegrable,
  intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
 refine integrableOn_congr_fun (fun θ _ => ?_) measurableSet_Ioc
 simp [circleMap]
instance (m R:ℝ):IsProbabilityMeasure (arcsine m R):=by
 constructor
 rw [arcsine,Measure.smul_apply,Measure.map_apply (by fun_prop) MeasurableSet.univ,
  preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,
  sub_zero,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),
  inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]
theorem ae_arcsine_mem (m R:ℝ) : ∀ᵐ u ∂arcsine m R,u∈Icc (m - |R|) (m + |R|):=by
 refine Measure.ae_smul_measure ?_ _
 rw [ae_map_iff (p:=fun x => x∈Icc (m - |R|) (m + |R|)) (by fun_prop) measurableSet_Icc]
 refine ae_of_all _ fun θ => ?_
 have h1:=abs_le.1 (abs_cos_le_one θ)
 have h2:=neg_abs_le R
 have h3:=le_abs_self R
 constructor <;> nlinarith [abs_nonneg R]
theorem arcsine_singleton (m:ℝ) {R:ℝ} (hR:R≠0) (t:ℝ):arcsine m R {t}=0:=by
 rw [arcsine,Measure.smul_apply,Measure.map_apply (by fun_prop) (measurableSet_singleton t),
  smul_eq_mul,mul_eq_zero]
 refine Or.inr (nonpos_iff_eq_zero.1 ((Measure.restrict_le_self _).trans (le_of_eq ?_)))
 set c:=(t - m)/R with hcdef
 have hsub:(fun θ => m+R*Real.cos θ) ⁻¹' {t} ⊆
   (range fun k:ℤ => 2*k*π+arccos c) ∪ range fun k:ℤ => 2*k*π - arccos c:=by
  intro θ hθ
  simp only [mem_preimage,mem_singleton_iff] at hθ
  have hc:Real.cos θ=c:=by rw [hcdef,← hθ]; field_simp; ring
  have:=(Real.cos_eq_cos_iff).1 (show Real.cos (arccos c)=Real.cos θ by
   rw [cos_arccos (by rw [← hc]; exact neg_one_le_cos θ) (by rw [← hc]; exact cos_le_one θ),
    hc])
  obtain ⟨k,hk | hk⟩ := this
  ·exact Or.inl ⟨k,hk.symm⟩
  ·exact Or.inr ⟨k,hk.symm⟩
 exact measure_mono_null hsub (((countable_range _).union (countable_range _)).measure_zero _)
noncomputable def arcsinePot (m R t:ℝ):ℝ :=
 log (R/2)+log (max 1 (|(t - m)/R| + √(((t - m)/R)^2 - 1)))
theorem integral_log_arcsine (m:ℝ) {R:ℝ} (hR:0 < R) (t:ℝ) :
  ∫ u,log |t - u| ∂arcsine m R=arcsinePot m R t:=by
 rw [integral_arcsine m R (by fun_prop),arcsinePot,
  ← circleAverage_log_abs_sub_mul_re (t - m) hR]
 congr 1
 funext z
 congr 2
 ring
theorem integrable_log_arcsine (m:ℝ) {R:ℝ} (hR:0 < R) (t:ℝ) :
  Integrable (fun u => log |t - u|) (arcsine m R):=by
 rw [integrable_arcsine_iff m R (by fun_prop)]
 have:(fun z:ℂ => log |t - (m+R*z.re)|)=fun z => log |(t - m) - R*z.re| := by
  funext z; congr 2; ring
 rw [this]
 exact circleIntegrable_log_abs_sub_mul_re (t - m) hR
theorem arcsinePot_of_mem (m:ℝ) {R:ℝ} (hR:0 < R) {t:ℝ} (ht:t∈Icc (m - R) (m+R)) :
  arcsinePot m R t=log (R/2):=by
 have h : |(t - m)/R| ≤ 1:=by
  rw [abs_div,abs_of_pos hR,div_le_one hR,abs_le]
  constructor <;> linarith [ht.1,ht.2]
 have h2:((t - m)/R)^2 - 1≤0:=by
  nlinarith [sq_abs ((t - m)/R),abs_nonneg ((t - m)/R)]
 rw [arcsinePot,sqrt_eq_zero'.2 h2,add_zero,max_eq_left h,Real.log_one,add_zero]
theorem continuous_arcsinePot (m R:ℝ):Continuous (arcsinePot m R):=by
 unfold arcsinePot
 refine continuous_const.add (Continuous.log (by fun_prop) fun t => ?_)
 exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
end Zeta5
end

-- Frullani
section
open Real MeasureTheory Set
namespace Zeta5
theorem integral_frullani_exp {a b:ℝ} (ha:0 < a) (hab:a ≤ b) :
  ∫ s in Ioi 0,s⁻¹*(exp (-(a*s)) - exp (-(b*s)))=log (b/a):=by
 have hin : ∀ s∈Ioi (0:ℝ),
   s⁻¹*(exp (-(a*s)) - exp (-(b*s))) = ∫ t in Ioc a b,exp (-(t*s)):=by
  intro s hs
  have hs0:(s:ℝ)≠0:=(mem_Ioi.1 hs).ne'
  rw [← intervalIntegral.integral_of_le hab]
  have e:(∫ t in a..b,exp (-(t*s))) = ∫ t in a..b,exp (-s*t):=by
   congr 1; ext t; ring_nf
  rw [e,intervalIntegral.integral_comp_mul_left (fun x => exp x) (neg_ne_zero.2 hs0),
   integral_exp]
  simp only [smul_eq_mul]
  field_simp
  ring_nf
 rw [setIntegral_congr_fun measurableSet_Ioi hin]
 have hint:Integrable (Function.uncurry fun (s t:ℝ) => exp (-(t*s)))
   ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc a b))):=by
  refine ((exp_neg_integrableOn_Ioi 0 ha).mul_prod
   (integrable_const (1:ℝ):Integrable (fun _:ℝ => (1:ℝ))
    (volume.restrict (Ioc a b)))).mono' ?_ ?_
  ·exact (by fun_prop:Continuous (Function.uncurry fun (s t:ℝ) => exp (-(t*s))))
    |>.aestronglyMeasurable
  ·have h1 : ∀ᵐ z ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc a b))),
     z.1∈Ioi (0:ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
   have h2 : ∀ᵐ z ∂((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc a b))),
     z.2∈Ioc a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
   filter_upwards [h1,h2] with z hz1 hz2
   simp only [Function.uncurry,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_one]
   exact exp_le_exp.2 (by nlinarith [mem_Ioi.1 hz1,(mem_Ioc.1 hz2).1])
 rw [integral_integral_swap hint]
 have hout : ∀ t∈Ioc a b, ∫ s in Ioi 0,exp (-(t*s))=t⁻¹:=by
  intro t ht
  have ht0:0 < t:=ha.trans (mem_Ioc.1 ht).1
  have:=integral_exp_mul_Ioi (a := -t) (by linarith) 0
  simp only [mul_zero,exp_zero] at this
  rw [show (fun s => exp (-(t*s)))=fun s => exp (-t*s) by ext s; ring_nf,this]
  field_simp
 rw [setIntegral_congr_fun measurableSet_Ioc hout,← intervalIntegral.integral_of_le hab,
  integral_inv_of_pos ha (ha.trans_le hab)]
end Zeta5
end

-- LogEnergy
section
open Real MeasureTheory Set Filter
namespace Zeta5
theorem gauss_mul_gauss (s x y w:ℝ) :
  exp (-(2*s)*(x - w)^2)*exp (-(2*s)*(y - w)^2) =
   exp (-s*(x - y)^2)*exp (-(4*s)*(w - (x+y)/2)^2):=by
 rw [← exp_add,← exp_add]
 congr 1
 ring
theorem integrable_gauss {b:ℝ} (hb:0 < b) (c:ℝ) :
  Integrable fun w => exp (-b*(c - w)^2) :=
 (integrable_exp_neg_mul_sq hb).comp_sub_left c
theorem integral_gauss {b:ℝ} (c:ℝ) : ∫ w,exp (-b*(c - w)^2) = √(π/b):=by
 have:=integral_sub_left_eq_self (μ:=volume) (fun w => exp (-b*w^2)) c
 rw [this,integral_gaussian]
theorem integral_gauss_mul_gauss {s:ℝ} (x y:ℝ) :
  ∫ w,exp (-(2*s)*(x - w)^2)*exp (-(2*s)*(y - w)^2) =
   √(π/(4*s))*exp (-s*(x - y)^2):=by
 simp_rw [gauss_mul_gauss]
 have:=integral_sub_right_eq_self (μ:=volume) (fun w => exp (-(4*s)*w^2)) ((x+y)/2)
 rw [integral_const_mul,this,integral_gaussian,mul_comm]
variable {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
noncomputable def gaussConv (s:ℝ) (μ:Measure ℝ) (w:ℝ):ℝ :=
 ∫ x,exp (-(2*s)*(x - w)^2) ∂μ
theorem integrable_gauss_prod {s:ℝ} (hs:0 < s) :
  Integrable (fun p:ℝ × ℝ => exp (-(2*s)*(p.1 - p.2)^2)) (μ.prod volume):=by
 rw [integrable_prod_iff (by fun_prop)]
 refine ⟨ae_of_all _ fun x => integrable_gauss (by positivity) x, ?_⟩
 simp_rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),integral_gauss]
 exact integrable_const _
theorem integrable_gaussConv {s:ℝ} (hs:0 < s):Integrable (gaussConv s μ) :=
 (integrable_gauss_prod hs).integral_prod_right
theorem gaussConv_nonneg (s:ℝ) (μ:Measure ℝ) (w:ℝ):0 ≤ gaussConv s μ w :=
 integral_nonneg fun _ => (exp_pos _).le
theorem gaussConv_le (s:ℝ) (hs:0 ≤ s) (w:ℝ):gaussConv s μ w ≤ μ.real univ:=by
 have:gaussConv s μ w ≤ ∫ _,(1:ℝ) ∂μ :=
  integral_mono (integrable_const _ |>.mono' (by fun_prop) (ae_of_all _ fun x => by
   rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
   nlinarith [sq_nonneg (x - w)])) (integrable_const _) fun x => by
    rw [exp_le_one_iff]; nlinarith [sq_nonneg (x - w)]
 simpa using this
theorem integrable_gaussConv_mul {s:ℝ} (hs:0 < s) :
  Integrable fun w => gaussConv s μ w*gaussConv s ν w :=
 (integrable_gaussConv hs).mul_bdd (integrable_gaussConv hs).aestronglyMeasurable
  (ae_of_all _ fun w => by
   rw [Real.norm_eq_abs,abs_of_nonneg (gaussConv_nonneg _ _ _)]
   exact gaussConv_le s hs.le w)
noncomputable def gaussEnergy (s:ℝ) (μ ν:Measure ℝ):ℝ :=
 ∫ p,exp (-s*(p.1 - p.2)^2) ∂(μ.prod ν)
theorem gaussEnergy_eq {s:ℝ} (hs:0 < s) :
  √(π/(4*s))*gaussEnergy s μ ν = ∫ w,gaussConv s μ w*gaussConv s ν w:=by
 have hint:Integrable (Function.uncurry fun (p:ℝ × ℝ) (w:ℝ) =>
   exp (-(2*s)*(p.1 - w)^2)*exp (-(2*s)*(p.2 - w)^2))
   ((μ.prod ν).prod volume):=by
  rw [integrable_prod_iff (by fun_prop)]
  refine ⟨ae_of_all _ fun p => ?_, ?_⟩
  ·exact (integrable_gauss (by positivity) p.1).mul_bdd (by fun_prop)
    (ae_of_all _ fun w => by
     rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
     nlinarith [sq_nonneg (p.2 - w)])
  ·simp_rw [Function.uncurry_apply_pair,Real.norm_eq_abs,
    abs_of_pos (mul_pos (exp_pos _) (exp_pos _)),integral_gauss_mul_gauss]
   exact (integrable_const √(π/(4*s))).mono' (by fun_prop) (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [exp_le_one_iff]; nlinarith [sq_nonneg (p.1 - p.2)])
 rw [gaussEnergy,← integral_const_mul]
 simp_rw [← integral_gauss_mul_gauss (s:=s)]
 rw [integral_integral_swap hint]
 refine integral_congr_ae (ae_of_all _ fun w => ?_)
 exact integral_prod_mul (fun x => exp (-(2*s)*(x - w)^2))
  (fun y => exp (-(2*s)*(y - w)^2))
theorem gaussEnergy_nonneg {μ₁ μ₂:Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {s:ℝ}
  (hs:0 < s) :
  0 ≤ gaussEnergy s μ₁ μ₁ - gaussEnergy s μ₁ μ₂ - gaussEnergy s μ₂ μ₁ +
   gaussEnergy s μ₂ μ₂:=by
 have hc:0 < √(π/(4*s)):=by positivity
 have e11:=gaussEnergy_eq (μ:=μ₁) (ν:=μ₁) hs
 have e12:=gaussEnergy_eq (μ:=μ₁) (ν:=μ₂) hs
 have e21:=gaussEnergy_eq (μ:=μ₂) (ν:=μ₁) hs
 have e22:=gaussEnergy_eq (μ:=μ₂) (ν:=μ₂) hs
 have hI:0 ≤ ∫ w,(gaussConv s μ₁ w*gaussConv s μ₁ w - gaussConv s μ₁ w*gaussConv s μ₂ w -
   gaussConv s μ₂ w*gaussConv s μ₁ w+gaussConv s μ₂ w*gaussConv s μ₂ w) :=
  integral_nonneg fun w => by
   simp only [Pi.zero_apply]
   nlinarith [sq_nonneg (gaussConv s μ₁ w - gaussConv s μ₂ w)]
 rw [integral_add ?_ (integrable_gaussConv_mul hs),integral_sub ?_ (integrable_gaussConv_mul hs),
  integral_sub (integrable_gaussConv_mul hs) (integrable_gaussConv_mul hs)] at hI
 rotate_left
 ·exact (integrable_gaussConv_mul hs).sub (integrable_gaussConv_mul hs)
 ·exact ((integrable_gaussConv_mul hs).sub (integrable_gaussConv_mul hs)).sub
   (integrable_gaussConv_mul hs)
 refine nonneg_of_mul_nonneg_right ?_ hc
 linarith
noncomputable def frullani (δ r s:ℝ):ℝ :=
 s⁻¹*(exp (-(δ^2*s)) - exp (-((r^2+δ^2)*s)))
theorem frullani_eq (δ r s:ℝ) :
  frullani δ r s=s⁻¹*exp (-(δ^2*s))*(1 - exp (-s*r^2)):=by
 have:exp (-((r^2+δ^2)*s))=exp (-(δ^2*s))*exp (-s*r^2):=by
  rw [← exp_add]; congr 1; ring
 rw [frullani,this]
 ring
theorem frullani_nonneg (δ r:ℝ) {s:ℝ} (hs:0 < s):0 ≤ frullani δ r s:=by
 rw [frullani_eq]
 refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
 rw [exp_le_one_iff]
 nlinarith [sq_nonneg r]
theorem frullani_le (δ r:ℝ) {s:ℝ} (hs:0 < s) :
  frullani δ r s ≤ r^2*exp (-(δ^2*s)):=by
 rw [frullani_eq]
 have h1:1 - exp (-s*r^2) ≤ s*r^2:=by linarith [add_one_le_exp (-s*r^2)]
 calc
  s⁻¹*exp (-(δ^2*s))*(1 - exp (-s*r^2))
   ≤ s⁻¹*exp (-(δ^2*s))*(s*r^2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  _=r^2*exp (-(δ^2*s)):=by field_simp
theorem log_eq_frullani {δ:ℝ} (hδ:0 < δ) (r:ℝ) :
  log (r^2+δ^2)=log (δ^2) + ∫ s in Ioi 0,frullani δ r s:=by
 have h:=integral_frullani_exp (a:=δ^2) (b:=r^2+δ^2) (pow_pos hδ 2)
  (by nlinarith [sq_nonneg r])
 rw [show (∫ s in Ioi 0,frullani δ r s)=log ((r^2+δ^2)/δ^2) by rw [← h]; rfl,
  log_div (by positivity) (by positivity)]
 ring
noncomputable def logEnergy (δ:ℝ) (μ ν:Measure ℝ):ℝ :=
 ∫ p,log ((p.1 - p.2)^2+δ^2) ∂(μ.prod ν)
omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem ae_sq_sub_le {T:ℝ} (hμ : ∀ᵐ x ∂μ, |x| ≤ T) (hν : ∀ᵐ y ∂ν, |y| ≤ T) :
  ∀ᵐ p ∂(μ.prod ν),(p.1 - p.2)^2≤4*T^2:=by
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
  Measure.quasiMeasurePreserving_snd.ae hν] with p h1 h2
 have:=abs_sub p.1 p.2
 have h0:0 ≤ |p.1 - p.2| := abs_nonneg _
 nlinarith [sq_abs (p.1 - p.2)]
theorem integrable_frullani_prod {δ T:ℝ} (hδ:0 < δ) (hμ : ∀ᵐ x ∂μ, |x| ≤ T)
  (hν : ∀ᵐ y ∂ν, |y| ≤ T) :
  Integrable (Function.uncurry fun (p:ℝ × ℝ) (s:ℝ) => frullani δ (p.1 - p.2) s)
   ((μ.prod ν).prod (volume.restrict (Ioi 0))):=by
 refine ((integrable_const (4*T^2)).mul_prod
  (exp_neg_integrableOn_Ioi 0 (pow_pos hδ 2))).mono' ?_ ?_
 ·exact (by unfold frullani; fun_prop:Measurable (Function.uncurry fun (p:ℝ × ℝ) (s:ℝ) =>
   frullani δ (p.1 - p.2) s)).aestronglyMeasurable
 ·filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sq_sub_le hμ hν),
   Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => hs))] with q h1 h2
  simp only [Function.uncurry,Real.norm_eq_abs] at h1 h2 ⊢
  rw [abs_of_nonneg (frullani_nonneg δ _ h2)]
  calc
   frullani δ (q.1.1 - q.1.2) q.2≤(q.1.1 - q.1.2)^2*exp (-(δ^2*q.2)) :=
     frullani_le δ _ h2
   _≤4*T^2*exp (-δ^2*q.2):=by
     rw [neg_mul]; exact mul_le_mul_of_nonneg_right h1 (exp_pos _).le
theorem integral_frullani_prod {δ s:ℝ} (hs:0 ≤ s) :
  ∫ p,frullani δ (p.1 - p.2) s ∂(μ.prod ν) =
   s⁻¹*exp (-(δ^2*s))*(μ.real univ*ν.real univ - gaussEnergy s μ ν):=by
 have hg:Integrable (fun p:ℝ × ℝ => exp (-s*(p.1 - p.2)^2)) (μ.prod ν) :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun p => by
   rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
   nlinarith [sq_nonneg (p.1 - p.2)])
 simp_rw [frullani_eq]
 rw [integral_const_mul,integral_sub (integrable_const _) hg,integral_const,gaussEnergy,
  smul_eq_mul,mul_one,← univ_prod_univ,measureReal_prod_prod]
theorem logEnergy_eq {δ T:ℝ} (hδ:0 < δ) (hμ : ∀ᵐ x ∂μ, |x| ≤ T) (hν : ∀ᵐ y ∂ν, |y| ≤ T) :
  logEnergy δ μ ν=log (δ^2)*(μ.real univ*ν.real univ) +
   ∫ s in Ioi 0, ∫ p,frullani δ (p.1 - p.2) s ∂(μ.prod ν):=by
 have hint:=integrable_frullani_prod hδ hμ hν
 have hint':Integrable (fun p:ℝ × ℝ => ∫ s in Ioi 0,frullani δ (p.1 - p.2) s) (μ.prod ν) :=
  hint.integral_prod_left
 rw [← integral_integral_swap hint,logEnergy]
 simp_rw [log_eq_frullani hδ]
 rw [integral_add (integrable_const _) hint',integral_const,smul_eq_mul,← univ_prod_univ,
  measureReal_prod_prod,mul_comm]
theorem logEnergy_nonpos {μ₁ μ₂:Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {δ T:ℝ}
  (hδ:0 < δ) (h₁ : ∀ᵐ x ∂μ₁, |x| ≤ T) (h₂ : ∀ᵐ x ∂μ₂, |x| ≤ T)
  (hmass:μ₁.real univ=μ₂.real univ) :
  logEnergy δ μ₁ μ₁ - logEnergy δ μ₁ μ₂ - logEnergy δ μ₂ μ₁+logEnergy δ μ₂ μ₂≤0:=by
 rw [logEnergy_eq hδ h₁ h₁,logEnergy_eq hδ h₁ h₂,logEnergy_eq hδ h₂ h₁,logEnergy_eq hδ h₂ h₂]
 have i11:=(integrable_frullani_prod hδ h₁ h₁).integral_prod_right
 have i12:=(integrable_frullani_prod hδ h₁ h₂).integral_prod_right
 have i21:=(integrable_frullani_prod hδ h₂ h₁).integral_prod_right
 have i22:=(integrable_frullani_prod hδ h₂ h₂).integral_prod_right
 simp only [Function.uncurry_apply_pair] at i11 i12 i21 i22
 have key : ∫ s in Ioi 0,((∫ p,frullani δ (p.1 - p.2) s ∂(μ₁.prod μ₁)) -
   (∫ p,frullani δ (p.1 - p.2) s ∂(μ₁.prod μ₂)) -
   (∫ p,frullani δ (p.1 - p.2) s ∂(μ₂.prod μ₁)) +
   ∫ p,frullani δ (p.1 - p.2) s ∂(μ₂.prod μ₂))≤0:=by
  refine setIntegral_nonpos measurableSet_Ioi fun s hs => ?_
  rw [integral_frullani_prod hs.le,integral_frullani_prod hs.le,integral_frullani_prod hs.le,
   integral_frullani_prod hs.le,hmass]
  have hc:0 ≤ s⁻¹*exp (-(δ^2*s)):=by have:(0:ℝ) < s:=hs; positivity
  nlinarith [mul_nonneg hc (gaussEnergy_nonneg (μ₁:=μ₁) (μ₂:=μ₂) hs)]
 rw [integral_add ?_ i22,integral_sub ?_ i21,integral_sub i11 i12] at key
 ·rw [hmass]; linarith
 ·exact i11.sub i12
 ·exact (i11.sub i12).sub i21
theorem integrable_logKernel {δ T:ℝ} (hδ:0 < δ) (hμ : ∀ᵐ x ∂μ, |x| ≤ T)
  (hν : ∀ᵐ y ∂ν, |y| ≤ T) :
  Integrable (fun p:ℝ × ℝ => log ((p.1 - p.2)^2+δ^2)) (μ.prod ν):=by
 refine (integrable_const (|log (δ^2)| + |log (4*T^2+δ^2)|)).mono'
  (Continuous.log (by fun_prop) fun p => by positivity).aestronglyMeasurable ?_
 filter_upwards [ae_sq_sub_le hμ hν] with p hp
 have h1:log (δ^2) ≤ log ((p.1 - p.2)^2+δ^2) :=
  log_le_log (by positivity) (by nlinarith [sq_nonneg (p.1 - p.2)])
 have h2:log ((p.1 - p.2)^2+δ^2) ≤ log (4*T^2+δ^2) :=
  log_le_log (by positivity) (by linarith)
 rw [Real.norm_eq_abs,abs_le]
 constructor <;> linarith [neg_abs_le (log (δ^2)),le_abs_self (log (4*T^2+δ^2)),
  abs_nonneg (log (δ^2)),abs_nonneg (log (4*T^2+δ^2))]
theorem logEnergy_eq_iter {δ T:ℝ} (hδ:0 < δ) (hμ : ∀ᵐ x ∂μ, |x| ≤ T)
  (hν : ∀ᵐ y ∂ν, |y| ≤ T) :
  logEnergy δ μ ν = ∫ x, ∫ y,log ((x - y)^2+δ^2) ∂ν ∂μ :=
 integral_prod _ (integrable_logKernel hδ hμ hν)
theorem integrable_logKernel_iter {δ T:ℝ} (hδ:0 < δ) (hμ : ∀ᵐ x ∂μ, |x| ≤ T)
  (hν : ∀ᵐ y ∂ν, |y| ≤ T):Integrable (fun x => ∫ y,log ((x - y)^2+δ^2) ∂ν) μ :=
 (integrable_logKernel hδ hμ hν).integral_prod_left
omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem logEnergy_comm [SFinite μ] [SFinite ν] (δ:ℝ):logEnergy δ μ ν=logEnergy δ ν μ:=by
 unfold logEnergy
 rw [← integral_prod_swap]
 congr 1
 funext p
 simp only [Prod.fst_swap,Prod.snd_swap]
 ring_nf
end Zeta5
end

-- Regularize
section
open Real MeasureTheory Set Filter Topology
namespace Zeta5
theorem two_mul_log_abs (x:ℝ):2*log |x| = log (x^2):=by
 rw [← sq_abs x,Real.log_pow]; push_cast; ring
theorem log_sq_add_sub_le {x δ:ℝ} (hx:1 ≤ |x|) :
  log (x^2+δ^2) - 2*log |x| ≤ δ^2:=by
 have hx2:1 ≤ x^2:=by nlinarith [sq_abs x]
 rw [two_mul_log_abs,← log_div (by positivity) (by positivity)]
 refine (log_le_sub_one_of_pos (by positivity)).trans ?_
 rw [div_sub_one (by positivity),add_sub_cancel_left,div_le_iff₀ (by positivity)]
 nlinarith [sq_nonneg δ]
variable {μ:Measure ℝ} [IsFiniteMeasure μ]
theorem integrable_log_sq_add {T:ℝ} (hsupp : ∀ᵐ u ∂μ, |u| ≤ T) (t:ℝ) {δ:ℝ} (hδ:0 < δ) :
  Integrable (fun u => log ((t - u)^2+δ^2)) μ:=by
 refine (integrable_const (|log (δ^2)| + |log ((|t| + T)^2+δ^2)|)).mono'
  (measurable_log.comp (by fun_prop:Measurable fun u:ℝ =>
   (t - u)^2+δ^2)).aestronglyMeasurable ?_
 filter_upwards [hsupp] with u hu
 have h1:log (δ^2) ≤ log ((t - u)^2+δ^2) :=
  log_le_log (by positivity) (by nlinarith [sq_nonneg (t - u)])
 have h2:log ((t - u)^2+δ^2) ≤ log ((|t| + T)^2+δ^2):=by
  refine log_le_log (by positivity) ?_
  have : |t - u| ≤ |t| + T:=(abs_sub _ _).trans (by linarith)
  nlinarith [sq_abs (t - u),abs_nonneg (t - u)]
 rw [Real.norm_eq_abs,abs_le]
 constructor <;> linarith [neg_abs_le (log (δ^2)),le_abs_self (log ((|t| + T)^2+δ^2)),
  abs_nonneg (log (δ^2)),abs_nonneg (log ((|t| + T)^2+δ^2))]
theorem exists_regularize {T:ℝ} (hsupp : ∀ᵐ u ∂μ, |u| ≤ T) (hatom : ∀ t,μ {t}=0)
  (hint : ∀ t,Integrable (fun u => log |t - u|) μ)
  (hcont:Continuous fun t => ∫ u,log |t - u| ∂μ) {ε:ℝ} (hε:0 < ε) :
  ∃ δ,0 < δ ∧ ∀ t, ∫ u,log ((t - u)^2+δ^2) ∂μ≤2 * ∫ u,log |t - u| ∂μ+ε:=by
 set δn:ℕ → ℝ:=fun n => 1/((n:ℝ)+1) with hδn
 have hδpos : ∀ n,0 < δn n:=fun n => by positivity
 have hδle : ∀ n,δn n≤1:=fun n => by
  rw [hδn,div_le_one (by positivity)]; linarith [n.cast_nonneg (α:=ℝ)]
 have hδanti:Antitone δn:=fun n m hnm => by
  simp only [hδn]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
 have hδlim:Tendsto δn atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 set F:ℕ → ℝ → ℝ:=fun n t => ∫ u,log ((t - u)^2+δn n^2) ∂μ with hF
 set f:ℝ → ℝ:=fun t => 2 * ∫ u,log |t - u| ∂μ with hf
 set K:=Icc (-(T+1)) (T+1) with hK
 have hF_cont : ∀ n,ContinuousOn (F n) K:=by
  intro n
  set B := |log (δn n^2)| + |log ((2*T+1)^2+δn n^2)|
  refine continuousOn_of_dominated (bound:=fun _ => B) (fun t _ => (measurable_log.comp
   (by fun_prop:Measurable fun u:ℝ => (t - u)^2+δn n^2)).aestronglyMeasurable)
   (fun t ht => ?_) (integrable_const _) (ae_of_all _ fun u => ?_)
  ·filter_upwards [hsupp] with u hu
   have h1:log (δn n^2) ≤ log ((t - u)^2+δn n^2) :=
    log_le_log (by have:=hδpos n; positivity) (by nlinarith [sq_nonneg (t - u)])
   have h2:log ((t - u)^2+δn n^2) ≤ log ((2*T+1)^2+δn n^2):=by
    refine log_le_log (by have:=hδpos n; positivity) ?_
    have : |t - u| ≤ 2*T+1 :=
     (abs_sub _ _).trans (by linarith [abs_le.2 ⟨ht.1,ht.2⟩])
    nlinarith [sq_abs (t - u),abs_nonneg (t - u)]
   rw [Real.norm_eq_abs,abs_le]
   constructor <;> linarith [neg_abs_le (log (δn n^2)),
    le_abs_self (log ((2*T+1)^2+δn n^2)),abs_nonneg (log (δn n^2)),
    abs_nonneg (log ((2*T+1)^2+δn n^2))]
  ·exact (Continuous.log (by fun_prop) fun t => by
    have:=hδpos n; positivity).continuousOn
 have hF_anti : ∀ t∈K,Antitone fun n => F n t:=by
  intro t _ n m hnm
  refine integral_mono (integrable_log_sq_add hsupp t (hδpos m))
   (integrable_log_sq_add hsupp t (hδpos n)) fun u => ?_
  refine log_le_log (by have:=hδpos m; positivity) ?_
  have:=hδanti hnm
  have:=hδpos m
  nlinarith
 have h_tendsto : ∀ t,Tendsto (fun n => F n t) atTop (𝓝 (f t)):=by
  intro t
  set C:=log ((|t| + T)^2+1)
  have hlim:f t = ∫ u,2*log |t - u| ∂μ:=by rw [hf,integral_const_mul]
  rw [hlim]
  refine tendsto_integral_of_dominated_convergence (fun u => 2*abs (log |t - u|) + |C|)
   (fun n => (measurable_log.comp (by fun_prop:Measurable fun u:ℝ =>
    (t - u)^2+δn n^2)).aestronglyMeasurable)
   (((hint t).norm.const_mul 2).add (integrable_const _))
   (fun n => ?_) ?_
  ·filter_upwards [hsupp,measure_eq_zero_iff_ae_notMem.1 (hatom t)] with u hu hut
   have hne:t - u≠0:=sub_ne_zero.2 fun h => hut (h ▸ rfl)
   have h1:2*log |t - u| ≤ log ((t - u)^2+δn n^2):=by
    rw [two_mul_log_abs]
    exact log_le_log (by positivity) (by nlinarith [sq_nonneg (δn n)])
   have h2:log ((t - u)^2+δn n^2) ≤ C:=by
    refine log_le_log (by positivity) ?_
    have : |t - u| ≤ |t| + T:=(abs_sub _ _).trans (by linarith)
    have:=hδle n
    have:=hδpos n
    nlinarith [sq_abs (t - u),abs_nonneg (t - u)]
   rw [Real.norm_eq_abs,abs_le]
   constructor <;> nlinarith [abs_nonneg (log |t - u|),neg_abs_le (log |t - u|),
    le_abs_self C,abs_nonneg C]
  ·filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hatom t)] with u hut
   have hne:t - u≠0:=sub_ne_zero.2 fun h => hut (h ▸ rfl)
   rw [two_mul_log_abs]
   have hpos:0<(t - u)^2+0^2:=by positivity
   have:=((continuousAt_log hpos.ne').tendsto.comp
    ((continuous_const.add (continuous_pow 2)).tendsto 0 |>.comp hδlim))
   have h0:(t - u)^2+(0:ℝ)^2=(t - u)^2:=by ring
   rw [h0] at this
   exact this
 have hunif:=Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc hF_cont hF_anti
  ((continuous_const.mul hcont).continuousOn) fun t _ => h_tendsto t
 have hsmall:Tendsto (fun n => δn n^2*μ.real univ) atTop (𝓝 0):=by
  simpa using (hδlim.pow 2).mul_const (μ.real univ)
 obtain ⟨n,hn1,hn2⟩ := ((Metric.tendstoUniformlyOn_iff.1 hunif ε hε).and
  (hsmall.eventually (gt_mem_nhds hε))).exists
 refine ⟨δn n,hδpos n,fun t => ?_⟩
 by_cases htK:t∈K
 ·have:=hn1 t htK
  rw [Real.dist_eq,abs_lt] at this
  simp only [hF,Pi.mul_apply] at this
  linarith
 ·have ht:T+1 < |t| := by
   simp only [hK,mem_Icc,not_and_or,not_le] at htK
   rcases htK with h | h
   ·exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
   ·exact h.trans_le (le_abs_self t)
  have hle : ∫ u,log ((t - u)^2+δn n^2) ∂μ - ∫ u,2*log |t - u| ∂μ ≤
    δn n^2*μ.real univ:=by
   rw [← integral_sub (integrable_log_sq_add hsupp t (hδpos n)) ((hint t).const_mul 2)]
   calc
    ∫ u,(log ((t - u)^2+δn n^2) - 2*log |t - u|) ∂μ
     ≤ ∫ _,δn n^2 ∂μ:=by
      refine integral_mono_ae ((integrable_log_sq_add hsupp t (hδpos n)).sub
       ((hint t).const_mul 2)) (integrable_const _) ?_
      filter_upwards [hsupp] with u hu
      exact log_sq_add_sub_le (by
       have:=abs_sub_abs_le_abs_sub t u
       linarith)
    _=δn n^2*μ.real univ:=by rw [integral_const,smul_eq_mul,mul_comm]
  rw [integral_const_mul] at hle
  linarith
end Zeta5
end

-- Rho
section
open Real MeasureTheory Set Filter
namespace Zeta5
def tabA:Fin 16 → ℕ := ![3906748086,2312248264,1402286665,881725356,578197906,396324613,
 283911191,212206188,165097686,133347132,111522114,96349355,85815639,78667711,74129565,
 71741310]
def tabB:Fin 16 → ℕ := ![8992695531,15340997855,25730180724,41909578246,65851089563,
 99481037884,144325727458,201105762729,269345996903,347089554156,430806704415,
 515561896511,595448778546,664241383483,716160577112,746637295669]
def tabC:Fin 16 → ℕ := ![10515596180,29471737793,42934365099,58204231966,69037621310,
 78873099189,84856120711,88396082127,88303382125,85472321255,78899184238,70353471918,
 58838976615,44421321106,30462865791,5959622577]
theorem tab_nested : ∀ j k:Fin 16,j ≤ k → tabA k ≤ tabA j∧tabB j ≤ tabB k:=by decide
theorem tabA_lt_tabB : ∀ j:Fin 16,tabA j < tabB j:=by decide
theorem tabB_le : ∀ j:Fin 16,tabB j≤2*10^12:=by decide
theorem tabC_pos : ∀ j:Fin 16,0 < tabC j:=by decide
theorem sum_tabC : ∑ j,tabC j=925000000000:=by decide
noncomputable def ctr (j:Fin 16):ℝ:=((tabA j:ℝ)+tabB j)/2/10^12
noncomputable def rad (j:Fin 16):ℝ:=((tabB j:ℝ) - tabA j)/2/10^12
noncomputable def wgt (j:Fin 16):ℝ:=(tabC j:ℝ)/10^12
theorem rad_pos (j:Fin 16):0 < rad j:=by
 have:(tabA j:ℝ) < tabB j:=by exact_mod_cast tabA_lt_tabB j
 unfold rad; apply div_pos (div_pos (by linarith) two_pos); positivity
theorem wgt_pos (j:Fin 16):0 < wgt j:=by
 have:(0:ℝ) < tabC j:=by exact_mod_cast tabC_pos j
 unfold wgt; positivity
theorem sum_wgt : ∑ j,wgt j=37/40:=by
 have:(∑ j,(tabC j:ℝ))=925000000000:=by exact_mod_cast sum_tabC
 simp only [wgt,← Finset.sum_div,this]
 norm_num
theorem Icc_ctr_rad (j:Fin 16) :
  Icc (ctr j - rad j) (ctr j+rad j) =
   Icc ((tabA j:ℝ)/10^12) ((tabB j:ℝ)/10^12):=by
 congr 1 <;> · unfold ctr rad; ring
theorem Icc_ctr_rad_subset {j k:Fin 16} (hjk:j ≤ k) :
  Icc (ctr j - rad j) (ctr j+rad j) ⊆ Icc (ctr k - rad k) (ctr k+rad k):=by
 rw [Icc_ctr_rad,Icc_ctr_rad]
 obtain ⟨h1,h2⟩ := tab_nested j k hjk
 have h1':(tabA k:ℝ) ≤ tabA j:=by exact_mod_cast h1
 have h2':(tabB j:ℝ) ≤ tabB k:=by exact_mod_cast h2
 exact Icc_subset_Icc (by gcongr) (by gcongr)
theorem Icc_ctr_rad_subset_Icc (j:Fin 16):Icc (ctr j - rad j) (ctr j+rad j) ⊆ Icc 0 2:=by
 rw [Icc_ctr_rad]
 have h:(tabB j:ℝ)≤2*10^12:=by exact_mod_cast tabB_le j
 refine Icc_subset_Icc (by positivity) ?_
 rw [div_le_iff₀ (by positivity)]
 linarith
noncomputable def omega (j:Fin 16):Measure ℝ:=arcsine (ctr j) (rad j)
instance (j:Fin 16):IsProbabilityMeasure (omega j):=by unfold omega; infer_instance
noncomputable def rho:Measure ℝ := ∑ j,ENNReal.ofReal (wgt j) • omega j
theorem ae_omega (j:Fin 16) : ∀ᵐ u ∂omega j,u∈Icc (ctr j - rad j) (ctr j+rad j):=by
 have:=ae_arcsine_mem (ctr j) (rad j)
 rwa [abs_of_pos (rad_pos j)] at this
theorem ae_omega_abs (j:Fin 16) : ∀ᵐ u ∂omega j, |u| ≤ 2:=by
 filter_upwards [ae_omega j] with u hu
 have:=Icc_ctr_rad_subset_Icc j hu
 rw [abs_le]; constructor <;> linarith [this.1,this.2]
theorem ae_rho_of {p:ℝ → Prop} (h : ∀ j, ∀ᵐ u ∂omega j,p u) : ∀ᵐ u ∂rho,p u:=by
 rw [ae_iff,rho,Measure.coe_finsetSum,Finset.sum_apply]
 exact Finset.sum_eq_zero fun j _ => by rw [Measure.smul_apply,ae_iff.1 (h j),smul_zero]
theorem ae_rho : ∀ᵐ u ∂rho,u∈Icc (0:ℝ) 2 :=
 ae_rho_of fun j => (ae_omega j).mono fun _ hu => Icc_ctr_rad_subset_Icc j hu
theorem ae_rho_abs : ∀ᵐ u ∂rho, |u| ≤ 2:=ae_rho_of ae_omega_abs
theorem rho_singleton (t:ℝ):rho {t}=0:=by
 rw [rho,Measure.coe_finsetSum,Finset.sum_apply]
 exact Finset.sum_eq_zero fun j _ => by
  rw [Measure.smul_apply,omega,arcsine_singleton _ (rad_pos j).ne',smul_zero]
theorem rho_univ:rho univ=ENNReal.ofReal (37/40):=by
 rw [rho,Measure.coe_finsetSum,Finset.sum_apply]
 simp only [Measure.smul_apply,omega,measure_univ,smul_eq_mul,mul_one]
 rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => (wgt_pos j).le,sum_wgt]
instance:IsFiniteMeasure rho := ⟨by rw [rho_univ]; exact ENNReal.ofReal_lt_top⟩
theorem rho_real_univ:rho.real univ=37/40:=by
 rw [measureReal_def,rho_univ,ENNReal.toReal_ofReal (by norm_num)]
theorem integrable_rho_of {f:ℝ → ℝ} (hf : ∀ j,Integrable f (omega j)):Integrable f rho :=
 (integrable_finsetSum_measure).2 fun j _ => (hf j).smul_measure ENNReal.ofReal_ne_top
theorem integral_rho {f:ℝ → ℝ} (hf : ∀ j,Integrable f (omega j)) :
  ∫ u,f u ∂rho = ∑ j,wgt j * ∫ u,f u ∂omega j:=by
 rw [rho,integral_finsetSum_measure fun j _ => (hf j).smul_measure ENNReal.ofReal_ne_top]
 refine Finset.sum_congr rfl fun j _ => ?_
 rw [integral_smul_measure,ENNReal.toReal_ofReal (wgt_pos j).le,smul_eq_mul]
noncomputable def Urho (t:ℝ):ℝ := ∑ j,wgt j*arcsinePot (ctr j) (rad j) t
theorem integrable_log_rho (t:ℝ):Integrable (fun u => log |t - u|) rho :=
 integrable_rho_of fun j => integrable_log_arcsine _ (rad_pos j) t
theorem integral_log_rho (t:ℝ) : ∫ u,log |t - u| ∂rho=Urho t:=by
 rw [integral_rho fun j => integrable_log_arcsine _ (rad_pos j) t]
 exact Finset.sum_congr rfl fun j _ => by rw [omega,integral_log_arcsine _ (rad_pos j)]
theorem continuous_Urho:Continuous Urho :=
 continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_arcsinePot _ _)
theorem exists_regularize_rho {ε:ℝ} (hε:0 < ε) :
  ∃ δ,0 < δ ∧ ∀ t, ∫ u,log ((t - u)^2+δ^2) ∂rho≤2*Urho t+ε:=by
 obtain ⟨δ,hδ,h⟩ := exists_regularize ae_rho_abs rho_singleton integrable_log_rho
  (by simp_rw [integral_log_rho]; exact continuous_Urho) hε
 exact ⟨δ,hδ,fun t => by rw [← integral_log_rho]; exact h t⟩
noncomputable def Irho:ℝ := ∑ j, ∑ k,wgt j*wgt k*log (rad (max j k)/2)
theorem logEnergy_arcsine_ge {μ:Measure ℝ} [IsProbabilityMeasure μ] {m R δ:ℝ} (hR:0 < R)
  (hδ:0 < δ) (hμ : ∀ᵐ x ∂μ,x∈Icc (m - R) (m+R)) :
  2*log (R/2) ≤ logEnergy δ μ (arcsine m R):=by
 have hμT : ∀ᵐ x ∂μ, |x| ≤ |m| + R:=hμ.mono fun x hx => by
  rw [abs_le]; constructor <;> linarith [hx.1,hx.2,neg_abs_le m,le_abs_self m]
 have hνT : ∀ᵐ y ∂arcsine m R, |y| ≤ |m| + R:=(ae_arcsine_mem m R).mono fun y hy => by
  rw [abs_of_pos hR] at hy
  rw [abs_le]; constructor <;> linarith [hy.1,hy.2,neg_abs_le m,le_abs_self m]
 rw [logEnergy_eq_iter hδ hμT hνT]
 calc
  2*log (R/2) = ∫ _,2*log (R/2) ∂μ:=by simp
  _ ≤ _:=by
   refine integral_mono_ae (integrable_const _) (integrable_logKernel_iter hδ hμT hνT) ?_
   filter_upwards [hμ] with x hx
   rw [← arcsinePot_of_mem m hR hx,← integral_log_arcsine m hR x,← integral_const_mul]
   refine integral_mono_ae ((integrable_log_arcsine m hR x).const_mul 2)
    (integrable_log_sq_add hνT x hδ) ?_
   filter_upwards [measure_eq_zero_iff_ae_notMem.1 (arcsine_singleton m hR.ne' x)] with y hy
   have hne:x - y≠0:=sub_ne_zero.2 fun h => hy (h ▸ rfl)
   rw [two_mul_log_abs]
   exact log_le_log (by positivity) (by nlinarith [sq_nonneg δ])
theorem logEnergy_omega_ge {δ:ℝ} (hδ:0 < δ) (j k:Fin 16) :
  2*log (rad (max j k)/2) ≤ logEnergy δ (omega j) (omega k):=by
 rcases le_total j k with h | h
 ·rw [max_eq_right h,omega,omega]
  exact logEnergy_arcsine_ge (rad_pos k) hδ ((ae_omega j).mono fun _ hx =>
   Icc_ctr_rad_subset h hx)
 ·rw [max_eq_left h,logEnergy_comm,omega,omega]
  exact logEnergy_arcsine_ge (rad_pos j) hδ ((ae_omega k).mono fun _ hx =>
   Icc_ctr_rad_subset h hx)
theorem logEnergy_rho_eq {δ:ℝ} (hδ:0 < δ) :
  logEnergy δ rho rho = ∑ j, ∑ k,wgt j*wgt k*logEnergy δ (omega j) (omega k):=by
 rw [logEnergy_eq_iter hδ ae_rho_abs ae_rho_abs,
  integral_rho fun j => integrable_logKernel_iter hδ (ae_omega_abs j) ae_rho_abs]
 refine Finset.sum_congr rfl fun j _ => ?_
 have hinner : ∀ x, ∫ y,log ((x - y)^2+δ^2) ∂rho =
   ∑ k,wgt k * ∫ y,log ((x - y)^2+δ^2) ∂omega k:=fun x =>
  integral_rho fun k => integrable_log_sq_add (ae_omega_abs k) x hδ
 simp_rw [hinner]
 rw [integral_finsetSum _ fun k _ =>
  (integrable_logKernel_iter hδ (ae_omega_abs j) (ae_omega_abs k)).const_mul _,
  Finset.mul_sum]
 refine Finset.sum_congr rfl fun k _ => ?_
 rw [integral_const_mul,logEnergy_eq_iter hδ (ae_omega_abs j) (ae_omega_abs k)]
 ring
theorem two_Irho_le_logEnergy {δ:ℝ} (hδ:0 < δ):2*Irho ≤ logEnergy δ rho rho:=by
 rw [logEnergy_rho_eq hδ,Irho,Finset.mul_sum]
 refine Finset.sum_le_sum fun j _ => ?_
 rw [Finset.mul_sum]
 refine Finset.sum_le_sum fun k _ => ?_
 have:=logEnergy_omega_ge hδ j k
 have hjk:0 ≤ wgt j*wgt k:=(mul_pos (wgt_pos j) (wgt_pos k)).le
 nlinarith
end Zeta5
end

-- Field
section
open Real MeasureTheory Set intervalIntegral
namespace Zeta5
noncomputable def Jlog (t c:ℝ):ℝ := ∫ u in (0:ℝ)..c,Real.log (t+u^2)
noncomputable def Vfield (t:ℝ):ℝ:=2*π * √t+Jlog t 1 - 6*Jlog t alpha
theorem continuous_log_add_sq {t:ℝ} (ht:0 < t) (K:ℝ) :
  Continuous fun v:ℝ => Real.log (t+(v/K)^2) :=
 Continuous.log (by fun_prop) fun v => by positivity
theorem monotoneOn_log_add_sq {t K:ℝ} (ht:0 < t) (hK:0 < K) :
  MonotoneOn (fun v:ℝ => Real.log (t+(v/K)^2)) (Ici 0):=by
 intro a ha b hb hab
 refine Real.log_le_log (by positivity) ?_
 have:a/K ≤ b/K:=div_le_div_of_nonneg_right hab hK.le
 have ha':0 ≤ a/K:=div_nonneg ha hK.le
 nlinarith
theorem integral_log_add_sq_eq {t K:ℝ} (hK:0 < K) (m:ℝ) :
  ∫ v in (0:ℝ)..m,Real.log (t+(v/K)^2)=K*Jlog t (m/K):=by
 rw [Jlog,intervalIntegral.integral_comp_div (fun u => Real.log (t+u^2)) hK.ne',
  zero_div,smul_eq_mul]
theorem sum_log_ge {t K:ℝ} (ht:0 < t) (hK:0 < K) (m:ℕ) :
  K*Jlog t (m/K) ≤ ∑ j∈Finset.Icc 1 m,Real.log (t+(j/K)^2):=by
 have h:=MonotoneOn.integral_le_sum (x₀:=0) (a:=m)
  ((monotoneOn_log_add_sq ht hK).mono (Icc_subset_Ici_self))
 rw [zero_add,integral_log_add_sq_eq hK] at h
 refine h.trans_eq ?_
 rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,add_tsub_cancel_right]
 simp only [zero_add,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]
theorem sum_log_le {t K:ℝ} (ht:0 < t) (hK:1 ≤ K) (m:ℕ) :
  ∑ j∈Finset.Icc 1 m,Real.log (t+(j/K)^2) ≤
   K*Jlog t (m/K)+Real.log (t+((m+1)/K)^2)+2*Real.log K+2:=by
 have hK0:0 < K:=by linarith
 set g:=fun v:ℝ => Real.log (t+(v/K)^2) with hg
 have hmono:=monotoneOn_log_add_sq ht hK0
 have hint : ∀ a b:ℝ,IntervalIntegrable g volume a b:=fun a b =>
  (continuous_log_add_sq ht K).intervalIntegrable a b
 have h1:=MonotoneOn.sum_le_integral (x₀:=1) (a:=m) (hmono.mono (by
  intro x hx; exact le_trans zero_le_one hx.1))
 have hsum : ∑ j∈Finset.Icc 1 m,g j = ∑ i∈Finset.range m,g (1+i):=by
  rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,add_tsub_cancel_right]
  simp only [Nat.cast_add,Nat.cast_one]
 have hsplit : ∫ v in (1:ℝ)..1+m,g v =
   (∫ v in (0:ℝ)..m,g v)+(∫ v in (m:ℝ)..m+1,g v) - ∫ v in (0:ℝ)..1,g v:=by
  have e1:=integral_add_adjacent_intervals (hint 0 m) (hint m (m+1))
  have e2:=integral_add_adjacent_intervals (hint 0 1) (hint 1 (m+1))
  rw [add_comm (1:ℝ) m]
  linarith
 have htop : ∫ v in (m:ℝ)..m+1,g v ≤ g (m+1):=by
  have:=intervalIntegral.integral_mono_on (by linarith) (hint m (m+1))
   (intervalIntegrable_const (c:=g (m+1))) fun v hv =>
    hmono (le_trans (Nat.cast_nonneg m) hv.1) (by positivity:(0:ℝ) ≤ m+1) hv.2
  simpa using this
 have hbot : -2*Real.log K - 2 ≤ ∫ v in (0:ℝ)..1,g v:=by
  have hlow : ∫ v in (0:ℝ)..1,(2*Real.log v - 2*Real.log K) ≤ ∫ v in (0:ℝ)..1,g v:=by
   refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((intervalIntegral.intervalIntegrable_log').const_mul 2 |>.sub intervalIntegrable_const)
    (hint 0 1) fun v hv => ?_
   rw [hg]
   calc
    2*Real.log v - 2*Real.log K=Real.log ((v/K)^2):=by
      rw [Real.log_pow,Real.log_div hv.1.ne' hK0.ne']; push_cast; ring
    _ ≤ Real.log (t+(v/K)^2) :=
      Real.log_le_log (by have:=hv.1; positivity) (by linarith)
  have hval : ∫ v in (0:ℝ)..1,(2*Real.log v - 2*Real.log K) = -2 - 2*Real.log K:=by
   rw [intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_log').const_mul 2)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,integral_log,
    intervalIntegral.integral_const]
   simp
  linarith
 rw [hsum]
 have:=h1.trans_eq hsplit
 rw [integral_log_add_sq_eq hK0] at this
 simp only [hg] at this htop hbot ⊢
 linarith
theorem wt_le {y:ℝ} (hy:0 < y):wt y≤32*π^4*(1+y)^5*exp (-(2*π*y)):=by
 set q:=exp (-(2*π*y)) with hq
 have hq0:0 < q:=exp_pos _
 have hq1:q<1:=by
  rw [hq,exp_lt_one_iff]; have:=pi_pos; nlinarith
 have hgeo:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) 4
  (by rw [Real.norm_eq_abs,abs_of_pos hq0]; exact hq1)
 have hterm : ∀ ℓ:ℕ,wTerm ℓ y≤2*(2*π)^4*y^5*q *
   (((ℓ+4).choose 4:ℕ)*q^ℓ):=by
  intro ℓ
  have he:exp (-((2*π*((ℓ:ℝ)+1))*y))=q*q^ℓ:=by
   rw [hq,← Real.exp_nat_mul,← Real.exp_add]; congr 1; ring
  rw [wTerm,he]
  have:((ℓ:ℝ)+1)^4≤24*((ℓ+4).choose 4:ℕ):=by
   have:=Nat.pow_le_choose (α:=ℝ) 4 (ℓ+4)
   rw [show ℓ+4+1 - 4=ℓ+1 by omega,div_le_iff₀ (by positivity)] at this
   push_cast [Nat.factorial] at this
   linarith
  have hp:0≤(2*π)^4/12*y^5*q*q^ℓ:=by positivity
  calc
   (2*π*((ℓ:ℝ)+1))^4/12*(y^5*(q*q^ℓ))
    = (2*π)^4/12*y^5*q*q^ℓ*((ℓ:ℝ)+1)^4:=by ring
   _≤(2*π)^4/12*y^5*q*q^ℓ*(24*((ℓ+4).choose 4:ℕ)):=by gcongr
   _=_:=by ring
 have hsum:wt y≤2*(2*π)^4*y^5*q*(1/(1 - q)^(4+1)):=by
  rw [wt,← (hgeo.mul_left (2*(2*π)^4*y^5*q)).tsum_eq]
  exact (summable_wTerm hy).tsum_le_tsum hterm (hgeo.summable.mul_left _)
 have hx:0<2*π*y:=by positivity
 have h1q:2*π*y/(1+2*π*y)≤1 - q:=by
  have h:=Real.add_one_le_exp (2*π*y)
  have:q≤1/(1+2*π*y):=by
   rw [hq,Real.exp_neg,← one_div]
   exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have:1/(1+2*π*y)=1 - 2*π*y/(1+2*π*y):=by field_simp; ring
  linarith
 have hyq:y/(1 - q)≤(1+2*π*y)/(2*π):=by
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  have:=mul_le_mul_of_nonneg_left h1q (by positivity:(0:ℝ)≤(1+2*π*y)*y)
  have e:(1+2*π*y)*y*(2*π*y/(1+2*π*y))=2*π*y*y:=by
   field_simp
  nlinarith
 have hpi:(1:ℝ)≤2*π:=by nlinarith [Real.two_le_pi]
 have hlin:1+2*π*y≤2*π*(1+y):=by nlinarith
 calc
  wt y≤2*(2*π)^4*y^5*q*(1/(1 - q)^(4+1)):=hsum
  _=2*(2*π)^4*q*(y/(1 - q))^5:=by
    rw [div_pow,mul_one_div]
    ring
  _≤2*(2*π)^4*q*((1+2*π*y)/(2*π))^5:=by
    gcongr
  _≤2*(2*π)^4*q*(2*π*(1+y)/(2*π))^5:=by gcongr
  _=32*π^4*(1+y)^5*q:=by
    have:(2*π)≠0:=by positivity
    field_simp
    ring
end Zeta5
end

-- VClosed
section
open Real Set
namespace Zeta5
theorem alpha_real:(alpha:ℝ)=3/40:=by rw [alpha]; push_cast; ring
theorem lambda_real:(lambda:ℝ)=37/40:=by rw [lambda]; push_cast; ring
noncomputable def Phi (s:ℝ):ℝ :=
 -3*π*s+log (1+s^2) - 6*(3/40)*log (s^2+(3/40)^2) -
  2*s*arctan s+12*s*arctan (s/(3/40)) - 2+12*(3/40)
noncomputable def Pd (s:ℝ):ℝ := -3*π/2 - arctan s+6*arctan (s/(3/40))
theorem hasDerivAt_Jprim {s:ℝ} (hs:0 < s) (u:ℝ) :
  HasDerivAt (fun u => u*log (s^2+u^2) - 2*u+2*s*arctan (u/s))
   (log (s^2+u^2)) u:=by
 have hpos:0 < s^2+u^2:=by positivity
 have h1:HasDerivAt (fun u => s^2+u^2) (2*u) u:=by
  simpa using ((hasDerivAt_id u).pow 2).const_add (s^2)
 have h2:=((hasDerivAt_id u).mul (h1.log hpos.ne'))
 have h3:=((hasDerivAt_id u).div_const s).arctan.const_mul (2*s)
 convert (h2.sub ((hasDerivAt_id u).const_mul 2)).add h3 using 1
 all_goals try with_reducible_and_instances rfl
 ·funext u; simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,id]
 ·simp only [id]
  field_simp
  ring
theorem Jlog_sq_eq {s:ℝ} (hs:0 < s) (c:ℝ) :
  Jlog (s^2) c=c*log (s^2+c^2) - 2*c+2*s*arctan (c/s):=by
 unfold Jlog
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_Jprim hs u)
  ((Continuous.log (by fun_prop) fun u => by positivity).intervalIntegrable _ _)]
 simp
theorem Vfield_sq {s:ℝ} (hs:0 < s):Vfield (s^2)=Phi s:=by
 rw [Vfield,Jlog_sq_eq hs,Jlog_sq_eq hs,sqrt_sq hs.le,alpha_real]
 have h1:arctan (1/s)=π/2 - arctan s:=by rw [one_div,arctan_inv_of_pos hs]
 have h2:arctan (3/40/s)=π/2 - arctan (s/(3/40)):=by
  rw [← arctan_inv_of_pos (by positivity),inv_div]
 rw [h1,h2,Phi]
 ring_nf
theorem Vfield_eq {t:ℝ} (ht:0 < t):Vfield t=Phi √t:=by
 rw [← Vfield_sq (sqrt_pos.2 ht),sq_sqrt ht.le]
theorem hasDerivAt_Phi (s:ℝ):HasDerivAt Phi (2*Pd s) s:=by
 have ha:(0:ℝ)<3/40:=by norm_num
 have hp1:0<1+s^2:=by positivity
 have hp2:0 < s^2+(3/40:ℝ)^2:=by positivity
 have e1:HasDerivAt (fun s => 1+s^2) (2*s) s:=by
  simpa using ((hasDerivAt_id s).pow 2).const_add 1
 have e2:HasDerivAt (fun s => s^2+(3/40:ℝ)^2) (2*s) s:=by
  simpa using ((hasDerivAt_id s).pow 2).add_const ((3/40:ℝ)^2)
 have h:=(((((((hasDerivAt_id s).const_mul (-3*π)).add (e1.log hp1.ne')).sub
  ((e2.log hp2.ne').const_mul (6*(3/40)))).sub
  (((hasDerivAt_id s).const_mul 2).mul (hasDerivAt_id s).arctan)).add
  (((hasDerivAt_id s).const_mul 12).mul ((hasDerivAt_id s).div_const (3/40)).arctan)).sub_const
  2).add_const (12*(3/40))
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 ·funext s
  simp only [Phi,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,id]
 ·simp only [Pd,id]
  field_simp
  ring
theorem hasDerivAt_Pd (s:ℝ) :
  HasDerivAt Pd (-(1/(1+s^2))+6*(1/(1+(s/(3/40))^2)*(1/(3/40)))) s:=by
 have h:=((hasDerivAt_const s (-3*π/2)).sub (hasDerivAt_id s).arctan).add
  (((hasDerivAt_id s).div_const (3/40)).arctan.const_mul 6)
 convert h using 1
 all_goals try with_reducible_and_instances rfl
 ·funext s; simp only [Pd,Pi.add_apply,Pi.sub_apply,id]
 ·simp only [id]; ring
theorem continuous_Pd:Continuous Pd :=
 continuous_iff_continuousAt.2 fun s => (hasDerivAt_Pd s).continuousAt
theorem continuous_Phi:Continuous Phi :=
 continuous_iff_continuousAt.2 fun s => (hasDerivAt_Phi s).continuousAt
theorem monotoneOn_Pd:MonotoneOn Pd (Icc 0 (1/2)):=by
 refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) continuous_Pd.continuousOn
  (fun s _ => (hasDerivAt_Pd s).hasDerivWithinAt) fun s hs => ?_
 rw [interior_Icc] at hs
 have h1:0<1+s^2:=by positivity
 have h2:0<1+(s/(3/40))^2:=by positivity
 rw [div_pow,show (s^2/(3/40)^2:ℝ)=s^2*(1600/9) by ring]
 rw [show 1+s^2*(1600/9:ℝ)=(9+1600*s^2)/9 by ring]
 have h3:0<9+1600*s^2:=by positivity
 rw [neg_add_eq_sub,sub_nonneg,div_div_eq_mul_div,one_mul,div_le_iff₀ h1]
 rw [show (6*(9/(9+1600*s^2)*(1/(3/40)))*(1+s^2):ℝ) =
  720*(1+s^2)/(9+1600*s^2) by field_simp; ring]
 rw [le_div_iff₀ h3]
 nlinarith [hs.1,hs.2]
theorem Pd_nonneg_of_half_le {s:ℝ} (hs:1/2 ≤ s):0 ≤ Pd s:=by
 have hsqrt3 : √3 ≤ s/(3/40):=by
  have : √3≤2:=by rw [sqrt_le_left (by norm_num)]; norm_num
  rw [le_div_iff₀ (by norm_num)]
  nlinarith
 have h1:π/3 ≤ arctan (s/(3/40)):=by
  have:=arctan_strictMono.monotone hsqrt3
  rwa [← tan_pi_div_three,arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])] at this
 have h2:=arctan_lt_pi_div_two s
 unfold Pd
 linarith
theorem antitoneOn_Phi {s₀:ℝ} (hs₀:s₀≤1/2) (hP:Pd s₀≤0) :
  AntitoneOn Phi (Icc 0 s₀):=by
 refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) continuous_Phi.continuousOn
  (fun s _ => (hasDerivAt_Phi s).hasDerivWithinAt) fun s hs => ?_
 rw [interior_Icc] at hs
 have:=monotoneOn_Pd ⟨hs.1.le,by linarith [hs.2]⟩ ⟨hs.1.le.trans hs.2.le,hs₀⟩ hs.2.le
 linarith
theorem monotoneOn_Phi {s₀:ℝ} (hs₀0:0 ≤ s₀) (hs₀:s₀≤1/2) (hP:0 ≤ Pd s₀) :
  MonotoneOn Phi (Ici s₀):=by
 refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) continuous_Phi.continuousOn
  (fun s _ => (hasDerivAt_Phi s).hasDerivWithinAt) fun s hs => ?_
 rw [interior_Ici] at hs
 rcases le_total s (1/2) with h | h
 ·have:=monotoneOn_Pd ⟨hs₀0,hs₀⟩ ⟨hs₀0.trans hs.le,h⟩ hs.le
  linarith
 ·linarith [Pd_nonneg_of_half_le h]
theorem Vfield_antitone {q t t':ℝ} (hq : √q≤1/2) (hP:Pd √q≤0) (ht:0 < t)
  (htt':t ≤ t') (ht':t' ≤ q):Vfield t' ≤ Vfield t:=by
 rw [Vfield_eq ht,Vfield_eq (ht.trans_le htt')]
 exact antitoneOn_Phi hq hP ⟨sqrt_nonneg _,sqrt_le_sqrt (htt'.trans ht')⟩
  ⟨sqrt_nonneg _,sqrt_le_sqrt ht'⟩ (sqrt_le_sqrt htt')
theorem Vfield_monotone {q t t':ℝ} (hq : √q≤1/2) (hP:0 ≤ Pd √q) (hq0:0 < q)
  (ht:q ≤ t) (htt':t ≤ t'):Vfield t ≤ Vfield t':=by
 rw [Vfield_eq (hq0.trans_le ht),Vfield_eq (hq0.trans_le (ht.trans htt'))]
 exact monotoneOn_Phi (sqrt_nonneg _) hq hP (sqrt_le_sqrt ht) (sqrt_le_sqrt (ht.trans htt'))
  (sqrt_le_sqrt htt')
end Zeta5
end

-- Potential
section
open Real Set
namespace Zeta5
open Enclose
def M0:ℚ := -1329/200
theorem M0_real:(M0:ℝ) = -1329/200:=by rw [M0]; push_cast; ring
abbrev prec:ℕ:=40
abbrev nLog:ℕ:=10
abbrev mAtan:ℕ:=16
def ctrQ (j:Fin 16):ℚ:=((tabA j:ℚ)+tabB j)/2/10^12
def radQ (j:Fin 16):ℚ:=((tabB j:ℚ) - tabA j)/2/10^12
def wgtQ (j:Fin 16):ℚ:=(tabC j:ℚ)/10^12
theorem ctrQ_cast (j:Fin 16):(ctrQ j:ℝ)=ctr j:=by unfold ctrQ ctr; push_cast; ring
theorem radQ_cast (j:Fin 16):(radQ j:ℝ)=rad j:=by unfold radQ rad; push_cast; ring
theorem wgtQ_cast (j:Fin 16):(wgtQ j:ℝ)=wgt j:=by unfold wgtQ wgt; push_cast; ring
theorem radQ_pos (j:Fin 16):0 < radQ j:=by
 have:=rad_pos j
 rw [← radQ_cast] at this
 exact_mod_cast this
theorem arcsinePot_eq (m:ℝ) {R:ℝ} (hR:0 < R) (t:ℝ) :
  arcsinePot m R t=log (R/2)+log (max 1 (|t - m| / R + √((|t - m| / R)^2 - 1))):=by
 rw [arcsinePot,abs_div,abs_of_pos hR,div_pow,div_pow,sq_abs]
theorem arcsinePot_mono (m:ℝ) {R:ℝ} (hR:0 < R) {t t':ℝ} (h : |t - m| ≤ |t' - m|) :
  arcsinePot m R t ≤ arcsinePot m R t':=by
 rw [arcsinePot_eq m hR,arcsinePot_eq m hR]
 have h1 : |t - m| / R ≤ |t' - m| / R:=div_le_div_of_nonneg_right h hR.le
 have h2:(|t - m| / R)^2≤(|t' - m| / R)^2:=pow_le_pow_left₀ (by positivity) h1 2
 have h3 : √((|t - m| / R)^2 - 1) ≤ √((|t' - m| / R)^2 - 1):=sqrt_le_sqrt (by linarith)
 have h4:=max_le_max (le_refl (1:ℝ)) (add_le_add h1 h3)
 have h5:=log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h4
 linarith
theorem arcsinePot_le_max (m:ℝ) {R:ℝ} (hR:0 < R) {l r t:ℝ} (hlt:l ≤ t) (htr:t ≤ r) :
  arcsinePot m R t ≤ max (arcsinePot m R l) (arcsinePot m R r):=by
 rcases le_total m t with h | h
 ·refine (arcsinePot_mono m hR ?_).trans (le_max_right _ _)
  rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
  linarith
 ·refine (arcsinePot_mono m hR ?_).trans (le_max_left _ _)
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  linarith
def logRadHi (j:Fin 16):ℚ:=logHi nLog prec (radQ j/2)
def potHi (j:Fin 16) (t:ℚ):ℚ :=
 logRadHi j+if |(t - ctrQ j)/radQ j| ≤ 1 then 0 else
  logHi nLog prec (|(t - ctrQ j)/radQ j| + sqrtHi prec (((t - ctrQ j)/radQ j)^2 - 1))
theorem arcsinePot_le_potHi (j:Fin 16) (t:ℚ) :
  arcsinePot (ctr j) (rad j) t ≤ potHi j t:=by
 have hRQ:=radQ_pos j
 rw [arcsinePot,← ctrQ_cast,← radQ_cast]
 unfold potHi
 set c:ℚ:=(t - ctrQ j)/radQ j with hc
 have hc':((t:ℝ) - ctrQ j)/radQ j=(c:ℝ):=by rw [hc]; push_cast; ring
 rw [hc']
 have hlog:log ((radQ j:ℝ)/2) ≤ logRadHi j:=by
  have:=le_logHi nLog prec (x:=radQ j/2) (by positivity)
  push_cast at this
  exact this
 split_ifs with h
 ·have h1 : |(c:ℝ)| ≤ 1:=by exact_mod_cast h
  have h2:(c:ℝ)^2 - 1≤0:=by nlinarith [sq_abs (c:ℝ),abs_nonneg (c:ℝ)]
  rw [sqrt_eq_zero'.2 h2,add_zero,max_eq_left h1,Real.log_one]
  push_cast
  linarith
 ·have h1:1 < |(c:ℝ)| := by exact_mod_cast not_le.1 h
  have hc2:0 ≤ c^2 - 1:=by
   have:1 < |c| := not_le.1 h
   nlinarith [sq_abs c,abs_nonneg c]
  have hs:=le_sqrtHi prec hc2
  push_cast at hs
  have hs0:0 ≤ √((c:ℝ)^2 - 1):=sqrt_nonneg _
  rw [max_eq_right (by linarith)]
  have hpos:0 < |c| + sqrtHi prec (c^2 - 1):=by
   have:(0:ℝ) < |(c:ℝ)| + sqrtHi prec (c^2 - 1):=by linarith
   exact_mod_cast this
  have h2:=le_logHi nLog prec hpos
  have h3:log (|(c:ℝ)| + √((c:ℝ)^2 - 1)) ≤ log (|(c:ℝ)| + sqrtHi prec (c^2 - 1)) :=
   log_le_log (by linarith) (by linarith)
  push_cast at h2 ⊢
  linarith
def UHi (l r:ℚ):ℚ := ∑ j,wgtQ j*max (potHi j l) (potHi j r)
theorem Urho_le_UHi {l r:ℚ} {t:ℝ} (hlt:(l:ℝ) ≤ t) (htr:t ≤ r):Urho t ≤ UHi l r:=by
 unfold Urho UHi
 push_cast
 refine Finset.sum_le_sum fun j _ => ?_
 rw [wgtQ_cast]
 refine mul_le_mul_of_nonneg_left ?_ (wgt_pos j).le
 exact (arcsinePot_le_max _ (rad_pos j) hlt htr).trans
  (max_le_max (arcsinePot_le_potHi j l) (arcsinePot_le_potHi j r))
def VLoRange (a b:ℚ):ℚ :=
 -3*piHi*sqrtHi prec b+logLo nLog prec (1+a) -
  6*(3/40)*logHi nLog prec (b+(3/40)^2) -
  2*sqrtHi prec b*atanHi prec mAtan (sqrtHi prec b) +
  12*sqrtLo prec a*atanLo prec mAtan (sqrtLo prec a/(3/40)) - 2+12*(3/40)
theorem VLoRange_le {a b:ℚ} (ha:0 < a) {t:ℝ} (hat:(a:ℝ) ≤ t) (htb:t ≤ b) :
  (VLoRange a b:ℝ) ≤ Vfield t:=by
 have ha':(0:ℝ) < a:=by exact_mod_cast ha
 have ht:0 < t:=ha'.trans_le hat
 have hb:(0:ℚ) ≤ b:=by exact_mod_cast (ht.le.trans htb)
 rw [Vfield_eq ht,Phi]
 set s := √t with hs
 have hs0:0 ≤ s:=sqrt_nonneg t
 have hss:s^2=t:=sq_sqrt ht.le
 set sl:ℚ:=sqrtLo prec a
 set sh:ℚ:=sqrtHi prec b
 have hsl:(sl:ℝ) ≤ s:=(sqrtLo_le prec ha.le).trans (sqrt_le_sqrt hat)
 have hsh:s ≤ sh:=(sqrt_le_sqrt htb).trans (le_sqrtHi prec hb)
 have hsl0:(0:ℝ) ≤ sl:=by exact_mod_cast sqrtLo_nonneg prec a
 have hsh0:(0:ℝ) ≤ sh:=hs0.trans hsh
 have p1:π*s ≤ piHi*sh:=mul_le_mul le_piHi hsh hs0 (by linarith [le_piHi,pi_pos])
 have p2:(logLo nLog prec (1+a):ℝ) ≤ log (1+s^2):=by
  have:=logLo_le nLog prec (x:=1+a) (by linarith)
  push_cast at this
  rw [hss]
  exact this.trans (log_le_log (by linarith) (by linarith))
 have p3:log (s^2+(3/40)^2)≤(logHi nLog prec (b+(3/40)^2):ℝ):=by
  have:=le_logHi nLog prec (x:=b+(3/40)^2) (by positivity)
  push_cast at this
  rw [hss]
  exact (log_le_log (by positivity) (by linarith)).trans this
 have p4:s*arctan s ≤ sh*(atanHi prec mAtan sh:ℝ):=by
  have h1:=(arctan_strictMono.monotone hsh).trans (le_atanHi prec mAtan (x:=sh) (by
   exact_mod_cast hsh0))
  exact mul_le_mul hsh h1 (arctan_nonneg.2 hs0) hsh0
 have p5:(sl:ℝ)*(atanLo prec mAtan (sl/(3/40)):ℝ) ≤ s*arctan (s/(3/40)):=by
  have h1:(atanLo prec mAtan (sl/(3/40)):ℝ) ≤ arctan (s/(3/40)):=by
   have:=atanLo_le prec mAtan (x:=sl/(3/40)) (by
    have:(0:ℚ) ≤ sl:=sqrtLo_nonneg prec a
    positivity)
   push_cast at this
   exact this.trans (arctan_strictMono.monotone (by gcongr))
  have h2:0 ≤ arctan (s/(3/40)):=arctan_nonneg.2 (by positivity)
  calc
   (sl:ℝ)*(atanLo prec mAtan (sl/(3/40)):ℝ) ≤ sl*arctan (s/(3/40)) :=
     mul_le_mul_of_nonneg_left h1 hsl0
   _ ≤ s*arctan (s/(3/40)):=mul_le_mul_of_nonneg_right hsl h2
 unfold VLoRange
 push_cast
 linarith
def qm:ℚ:=59205077/10^10
def qp:ℚ:=59205079/10^10
def PdHiQ (q:ℚ):ℚ :=
 -3*piLo/2 - atanLo prec mAtan (sqrtLo prec q) +
  6*atanHi prec mAtan (sqrtHi prec q/(3/40))
def PdLoQ (q:ℚ):ℚ :=
 -3*piHi/2 - atanHi prec mAtan (sqrtHi prec q) +
  6*atanLo prec mAtan (sqrtLo prec q/(3/40))
theorem Pd_le_PdHiQ {q:ℚ} (hq:0 ≤ q):Pd √(q:ℝ) ≤ PdHiQ q:=by
 have hsl:(sqrtLo prec q:ℝ) ≤ √(q:ℝ):=sqrtLo_le prec hq
 have hsh : √(q:ℝ) ≤ sqrtHi prec q:=le_sqrtHi prec hq
 have hsl0:=sqrtLo_nonneg prec q
 have hsh0:(0:ℚ) ≤ sqrtHi prec q:=by exact_mod_cast (sqrt_nonneg _).trans hsh
 have h1:=atanLo_le prec mAtan hsl0
 have h2:=le_atanHi prec mAtan (x:=sqrtHi prec q/(3/40)) (by positivity)
 have h3:=arctan_strictMono.monotone hsl
 have h4:arctan (√(q:ℝ)/(3/40)) ≤ arctan ((sqrtHi prec q:ℝ)/(3/40)) :=
  arctan_strictMono.monotone (by gcongr)
 have:=piLo_le
 unfold Pd PdHiQ
 push_cast at h2 ⊢
 linarith
theorem PdLoQ_le_Pd {q:ℚ} (hq:0 ≤ q):(PdLoQ q:ℝ) ≤ Pd √(q:ℝ):=by
 have hsl:(sqrtLo prec q:ℝ) ≤ √(q:ℝ):=sqrtLo_le prec hq
 have hsh : √(q:ℝ) ≤ sqrtHi prec q:=le_sqrtHi prec hq
 have hsl0:=sqrtLo_nonneg prec q
 have hsh0:(0:ℚ) ≤ sqrtHi prec q:=by exact_mod_cast (sqrt_nonneg _).trans hsh
 have h1:=le_atanHi prec mAtan hsh0
 have h2:=atanLo_le prec mAtan (x:=sqrtLo prec q/(3/40)) (by positivity)
 have h3:=arctan_strictMono.monotone hsh
 have h4:arctan ((sqrtLo prec q:ℝ)/(3/40)) ≤ arctan (√(q:ℝ)/(3/40)) :=
  arctan_strictMono.monotone (by gcongr)
 have:=le_piHi
 unfold Pd PdLoQ
 push_cast at h2 ⊢
 linarith
theorem Pd_qm_nonpos:Pd √(qm:ℝ)≤0:=by
 have h:PdHiQ qm≤0:=by decide +kernel
 exact (Pd_le_PdHiQ (by norm_num [qm])).trans (by exact_mod_cast h)
theorem Pd_qp_nonneg:0 ≤ Pd √(qp:ℝ):=by
 have h:0 ≤ PdLoQ qp:=by decide +kernel
 exact le_trans (by exact_mod_cast h) (PdLoQ_le_Pd (by norm_num [qp]))
theorem sqrt_qm_le : √(qm:ℝ)≤1/2:=by
 rw [sqrt_le_left (by norm_num)]; norm_num [qm]
theorem sqrt_qp_le : √(qp:ℝ)≤1/2:=by
 rw [sqrt_le_left (by norm_num)]; norm_num [qp]
def VLo (l r:ℚ):ℚ :=
 if r ≤ qm then VLoRange r r else if qp ≤ l then VLoRange l l else VLoRange qm qp
theorem VLo_le {l r:ℚ} {t:ℝ} (ht0:0 < t) (hlt:(l:ℝ) ≤ t) (htr:t ≤ r) :
  (VLo l r:ℝ) ≤ Vfield t:=by
 have hqm:(0:ℚ) < qm:=by norm_num [qm]
 have hqp:(0:ℚ) < qp:=by norm_num [qp]
 have hqmp:(qm:ℝ) ≤ qp:=by norm_num [qm,qp]
 unfold VLo
 split_ifs with h1 h2
 ·have hr:(0:ℚ) < r:=by exact_mod_cast ht0.trans_le htr
  exact (VLoRange_le hr le_rfl le_rfl).trans
   (Vfield_antitone sqrt_qm_le Pd_qm_nonpos ht0 htr (by exact_mod_cast h1))
 ·have hl:(0:ℚ) < l:=hqp.trans_le h2
  exact (VLoRange_le hl le_rfl le_rfl).trans
   (Vfield_monotone sqrt_qp_le Pd_qp_nonneg (by exact_mod_cast hqp) (by exact_mod_cast h2) hlt)
 ·rcases le_total t qm with h | h
  ·exact (VLoRange_le hqm le_rfl hqmp).trans
    (Vfield_antitone sqrt_qm_le Pd_qm_nonpos ht0 h le_rfl)
  ·rcases le_total t qp with h' | h'
   ·exact VLoRange_le hqm h h'
   ·exact (VLoRange_le hqm hqmp le_rfl).trans
     (Vfield_monotone sqrt_qp_le Pd_qp_nonneg (by exact_mod_cast hqp) le_rfl h')
def checkIv (l r:ℚ):Bool:=decide (l ≤ r) && decide (2*UHi l r - VLo l r ≤ M0)
theorem checkIv_sound {l r:ℚ} (h:checkIv l r=true) {t:ℝ} (ht0:0 < t)
  (hlt:(l:ℝ) ≤ t) (htr:t ≤ r):2*Urho t - Vfield t ≤ M0:=by
 unfold checkIv at h
 simp only [Bool.and_eq_true,decide_eq_true_eq] at h
 have h1:=Urho_le_UHi hlt htr
 have h2:=VLo_le ht0 hlt htr
 have h3:((2*UHi l r - VLo l r:ℚ):ℝ) ≤ M0:=by exact_mod_cast h.2
 push_cast at h3
 linarith
def checkChain:ℚ → List ℚ → Bool
 | _,[] => true
 | a,b :: rest => checkIv a b && checkChain b rest
def chainLast:ℚ → List ℚ → ℚ
 | a,[] => a
 | _,b :: rest => chainLast b rest
theorem checkChain_sound : ∀ (rest:List ℚ) (a:ℚ),checkChain a rest=true →
  ∀ t:ℝ,(a:ℝ) < t → t ≤ chainLast a rest → 0 < t → 2*Urho t - Vfield t ≤ M0
 | [],a,_,t,h1,h2,_ => absurd (h1.trans_le h2) (lt_irrefl _)
 | b :: rest,a,h,t,h1,h2,h0 => by
  simp only [checkChain,Bool.and_eq_true] at h
  by_cases htb:t ≤ b
  ·exact checkIv_sound h.1 h0 h1.le htb
  ·exact checkChain_sound rest b h.2 t (not_le.1 htb) h2 h0
def chunkStart (k:ℕ):ℚ:=table2Points.getD (76*k) 0
def chunkPts (k:ℕ):List ℚ:=(table2Points.drop (76*k+1)).take 76
theorem chunkStart_zero:chunkStart 0=0:=by decide +kernel
theorem chunkStart_nine:chunkStart 9=2:=by decide +kernel
theorem chainLast_chunk : ∀ k<9,chainLast (chunkStart k) (chunkPts k)=chunkStart (k+1):=by
 decide +kernel
theorem chunk_ok_0:checkChain (chunkStart 0) (chunkPts 0)=true:=by decide +kernel
theorem chunk_ok_1:checkChain (chunkStart 1) (chunkPts 1)=true:=by decide +kernel
theorem chunk_ok_2:checkChain (chunkStart 2) (chunkPts 2)=true:=by decide +kernel
theorem chunk_ok_3:checkChain (chunkStart 3) (chunkPts 3)=true:=by decide +kernel
theorem chunk_ok_4:checkChain (chunkStart 4) (chunkPts 4)=true:=by decide +kernel
theorem chunk_ok_5:checkChain (chunkStart 5) (chunkPts 5)=true:=by decide +kernel
theorem chunk_ok_6:checkChain (chunkStart 6) (chunkPts 6)=true:=by decide +kernel
theorem chunk_ok_7:checkChain (chunkStart 7) (chunkPts 7)=true:=by decide +kernel
theorem chunk_ok_8:checkChain (chunkStart 8) (chunkPts 8)=true:=by decide +kernel
theorem chunk_ok : ∀ k<9,checkChain (chunkStart k) (chunkPts k)=true:=by
 intro k hk
 interval_cases k
 exacts [chunk_ok_0,chunk_ok_1,chunk_ok_2,chunk_ok_3,chunk_ok_4,chunk_ok_5,chunk_ok_6,
  chunk_ok_7,chunk_ok_8]
theorem exists_chunk (s:ℕ → ℝ) : ∀ m:ℕ, ∀ t:ℝ,s 0 < t → t ≤ s m →
  ∃ k < m,s k < t∧t ≤ s (k+1)
 | 0,t,h1,h2 => absurd (h1.trans_le h2) (lt_irrefl _)
 | m+1,t,h1,h2 => by
  by_cases h:t ≤ s m
  ·obtain ⟨k,hk,hk'⟩ := exists_chunk s m t h1 h
   exact ⟨k,by omega,hk'⟩
  ·exact ⟨m,by omega,not_le.1 h,h2⟩
theorem potential_le_M0 {t:ℝ} (ht:0 < t) (ht2:t≤2):2*Urho t - Vfield t ≤ M0:=by
 obtain ⟨k,hk,h1,h2⟩ := exists_chunk (fun k => (chunkStart k:ℝ)) 9 t
  (by rw [chunkStart_zero]; exact_mod_cast ht) (by rw [chunkStart_nine]; exact_mod_cast ht2)
 refine checkChain_sound _ _ (chunk_ok k hk) t h1 ?_ ht
 rw [chainLast_chunk k hk]
 exact h2
end Zeta5
end

-- Energy
section
open Real MeasureTheory Set Filter
namespace Zeta5
theorem Urho_le_log {t:ℝ} (ht:2 ≤ t):Urho t≤37/40*log t:=by
 rw [← integral_log_rho]
 calc
  ∫ u,log |t - u| ∂rho ≤ ∫ _,log t ∂rho:=by
    refine integral_mono_ae (integrable_log_rho t) (integrable_const _) ?_
    filter_upwards [ae_rho] with u hu
    rcases eq_or_ne (t - u) 0 with h | h
    ·rw [h,abs_zero,log_zero]; exact log_nonneg (by linarith)
    ·exact log_le_log (abs_pos.2 h)
      (by rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1])
  _=37/40*log t:=by rw [integral_const,smul_eq_mul,rho_real_univ]
theorem log_le_Jlog_one {t:ℝ} (ht:0 < t):log t ≤ Jlog t 1:=by
 have hcont:Continuous fun u:ℝ => log (t+u^2) :=
  Continuous.log (by fun_prop) fun u => by positivity
 have h:=intervalIntegral.integral_mono_on (μ:=volume) zero_le_one intervalIntegrable_const
  (hcont.intervalIntegrable 0 1)
  (fun u _ => log_le_log ht (by nlinarith [sq_nonneg u]) :
   ∀ u∈Icc (0:ℝ) 1,log t ≤ log (t+u^2))
 unfold Jlog
 simpa using h
theorem Jlog_alpha_le {t:ℝ} (ht:0 < t) :
  Jlog t alpha ≤ alpha*log t+alpha^3/(3*t):=by
 have ha:(0:ℝ) ≤ alpha:=by rw [alpha_real]; norm_num
 have hcont:Continuous fun u:ℝ => log (t+u^2) :=
  Continuous.log (by fun_prop) fun u => by positivity
 have h:=intervalIntegral.integral_mono_on (μ:=volume) ha (hcont.intervalIntegrable _ _)
  ((continuous_const.add ((continuous_pow 2).div_const t)).intervalIntegrable 0 (alpha:ℝ))
  (fun u _ => by
   have:log (t+u^2) - log t ≤ u^2/t:=by
    rw [← log_div (by positivity) ht.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
   linarith :
   ∀ u∈Icc (0:ℝ) alpha,log (t+u^2) ≤ log t+u^2/t)
 simp only [Pi.add_apply] at h
 rw [intervalIntegral.integral_add intervalIntegrable_const
  (((continuous_pow 2).div_const t).intervalIntegrable _ _),intervalIntegral.integral_const,
  intervalIntegral.integral_div,integral_pow] at h
 simp only [sub_zero,smul_eq_mul] at h
 unfold Jlog
 convert h using 1
 ring
theorem field_bound_large {t Kr:ℝ} (ht:2 ≤ t) (hK:2 ≤ Kr) :
  2*Urho t - Vfield t + √t/Kr ≤ M0:=by
 have ht0:0 < t:=by linarith
 have hU:=Urho_le_log ht
 have h1:=log_le_Jlog_one ht0
 have h2:=Jlog_alpha_le ht0
 rw [alpha_real] at h2
 set s := √t with hs
 have hs0:0 ≤ s:=sqrt_nonneg t
 have hss:s^2=t:=sq_sqrt ht0.le
 have hs1:1.41 ≤ s:=by nlinarith
 have hlog:log t≤2*(s - 1):=by
  rw [← hss,Real.log_pow]
  have:=log_le_sub_one_of_pos (by linarith:0 < s)
  push_cast
  linarith
 have hsK:s/Kr ≤ s/2:=div_le_div_of_nonneg_left hs0 two_pos hK
 have hpi:3.14*s ≤ π*s:=mul_le_mul_of_nonneg_right pi_gt_d2.le hs0
 have hα:(3/40:ℝ)^3/(3*t)≤(3/40)^3/6 :=
  div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
 have hlog0:0 ≤ log t:=log_nonneg (by linarith)
 rw [Vfield,M0_real,alpha_real]
 nlinarith
theorem two_Urho_le {t Kr:ℝ} (ht:0 < t) (hK:2 ≤ Kr) :
  2*Urho t ≤ Vfield t - √t/Kr+M0 + √2/Kr:=by
 have hK0:0 < Kr:=by linarith
 rcases le_total t 2 with h | h
 ·have:=potential_le_M0 ht h
  have : √t/Kr ≤ √2/Kr:=div_le_div_of_nonneg_right (sqrt_le_sqrt h) hK0.le
  linarith
 ·have:=field_bound_large h hK
  have:0 ≤ √2/Kr:=by positivity
  linarith
noncomputable def cnt {h:ℕ} (Kr:ℝ) (t:Fin h → ℝ):Measure ℝ :=
 ENNReal.ofReal Kr⁻¹ • ∑ i,Measure.dirac (t i)
section cnt
variable {h:ℕ} {Kr:ℝ} {t:Fin h → ℝ}
theorem cnt_univ (hK:0 < Kr):cnt Kr t univ=ENNReal.ofReal (h/Kr):=by
 rw [cnt,Measure.smul_apply,Measure.coe_finsetSum,Finset.sum_apply]
 simp only [measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
  mul_one,smul_eq_mul]
 rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),div_eq_mul_inv,mul_comm]
instance:IsFiniteMeasure (cnt Kr t):=by
 constructor
 rw [cnt,Measure.smul_apply,Measure.coe_finsetSum,Finset.sum_apply]
 simp only [measure_univ,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
  mul_one,smul_eq_mul]
 exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _)
theorem cnt_real_univ (hK:0 < Kr):(cnt Kr t).real univ=h/Kr:=by
 rw [measureReal_def,cnt_univ hK,ENNReal.toReal_ofReal (by positivity)]
theorem integral_cnt (hK:0 < Kr) (f:ℝ → ℝ) : ∫ x,f x ∂cnt Kr t=Kr⁻¹ * ∑ i,f (t i):=by
 rw [cnt,integral_smul_measure,integral_finsetSum_measure fun i _ =>
  integrable_dirac enorm_lt_top,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
 simp only [integral_dirac]
theorem ae_cnt : ∀ᵐ x ∂cnt Kr t, |x| ≤ ∑ i, |t i| + 2:=by
 refine Measure.ae_smul_measure ?_ _
 rw [ae_iff,Measure.coe_finsetSum,Finset.sum_apply]
 refine Finset.sum_eq_zero fun i _ => ?_
 have hs:MeasurableSet {a:ℝ | ¬|a| ≤ ∑ i, |t i| + 2} :=
  (measurableSet_le continuous_abs.measurable measurable_const).compl
 rw [Measure.dirac_apply' _ hs,indicator_of_notMem]
 simp only [Set.mem_setOf_eq,not_not]
 have:=Finset.single_le_sum (f:=fun i => |t i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
 linarith
end cnt
theorem sum_sum_symm {h:ℕ} (f:Fin h → Fin h → ℝ) (hf : ∀ i j,f i j=f j i) :
  ∑ i, ∑ j,f i j = ∑ i,f i i+2 * ∑ i, ∑ j∈Finset.Ioi i,f i j:=by
 have hsplit : ∀ i, ∑ j,f i j = ∑ j,(if j < i then f i j else 0)+f i i +
   ∑ j∈Finset.Ioi i,f i j:=by
  intro i
  have hIoi : ∑ j∈Finset.Ioi i,f i j = ∑ j,if i < j then f i j else 0:=by
   rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hdiag : ∑ j,(if j=i then f i j else 0)=f i i:=by simp
  rw [hIoi,← hdiag,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy j i with hji | rfl | hij
  ·simp [hji,hji.ne,not_lt.2 hji.le]
  ·simp
  ·simp [hij,hij.ne',not_lt.2 hij.le]
 have hlow : ∑ i, ∑ j,(if j < i then f i j else 0) = ∑ i, ∑ j∈Finset.Ioi i,f i j:=by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext i; simp) fun i _ => hf i j
 simp_rw [hsplit,Finset.sum_add_distrib,hlow]
 ring
theorem energy_bound {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop, ∀ t:Fin (dim n) → ℝ,(∀ i,0 < t i) → Function.Injective t →
   2 * ∑ i, ∑ j∈Finset.Ioi i,Real.log |t j - t i| - K n * ∑ i,Vfield (t i) +
    ∑ i, √(t i)≤((lambda:ℝ)*M0 - Irho+ε)*(K n:ℝ)^2:=by
 obtain ⟨δ,hδ,hreg⟩ := exists_regularize_rho (half_pos hε)
 set C := √2 + |log δ| with hC
 have hC0:0 ≤ C:=by positivity
 filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop ⌈C/ε⌉₊] with n hn hnC t htpos htinj
 set Kr:ℝ:=(K n:ℝ) with hKr
 have hKn:Kr=40*n:=by rw [hKr]; simp [K]
 have hn1:(1:ℝ) ≤ n:=by exact_mod_cast hn
 have hK2:2 ≤ Kr:=by rw [hKn]; linarith
 have hK0:0 < Kr:=by linarith
 have hh:(dim n:ℝ)=37/40*Kr:=by rw [hKn]; simp [dim]; ring
 have h1 : ∀ᵐ x ∂cnt Kr t, |x| ≤ ∑ i, |t i| + 2:=ae_cnt
 have h2 : ∀ᵐ x ∂rho, |x| ≤ ∑ i, |t i| + 2:=ae_rho_abs.mono fun x hx => by
  have:0 ≤ ∑ i, |t i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  linarith
 have hmass:(cnt Kr t).real univ=rho.real univ:=by
  rw [cnt_real_univ hK0,rho_real_univ,hh]; field_simp
 have key:=logEnergy_nonpos hδ h1 h2 hmass
 set A := ∑ i, ∑ j,log ((t i - t j)^2+δ^2) with hA
 set B := ∑ i, ∫ u,log ((t i - u)^2+δ^2) ∂rho with hB
 have e11:logEnergy δ (cnt Kr t) (cnt Kr t)=Kr⁻¹*(Kr⁻¹*A):=by
  rw [logEnergy_eq_iter hδ h1 h1,integral_cnt hK0]
  simp_rw [integral_cnt hK0]
  rw [← Finset.mul_sum]
 have e12:logEnergy δ (cnt Kr t) rho=Kr⁻¹*B:=by
  rw [logEnergy_eq_iter hδ h1 h2,integral_cnt hK0]
 have e21:logEnergy δ rho (cnt Kr t)=logEnergy δ (cnt Kr t) rho:=logEnergy_comm δ
 have e22:=two_Irho_le_logEnergy hδ
 rw [e21,e11,e12] at key
 set S := ∑ i, ∑ j∈Finset.Ioi i,log |t j - t i| with hS
 have b11:dim n*log (δ^2)+4*S ≤ A:=by
  rw [hA,sum_sum_symm _ fun i j => by ring_nf]
  simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,
   Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : ∀ i, ∀ j∈Finset.Ioi i,2*log |t j - t i| ≤ log ((t i - t j)^2+δ^2):=by
   intro i j hj
   have hne:t j - t i≠0:=sub_ne_zero.2 fun e => (Finset.mem_Ioi.1 hj).ne' (htinj e)
   rw [two_mul_log_abs]
   exact log_le_log (by positivity) (by nlinarith [sq_nonneg δ])
  have:=Finset.sum_le_sum fun i (_:i∈Finset.univ) => Finset.sum_le_sum (this i)
  simp only [← Finset.mul_sum] at this
  rw [hS]
  linarith
 have b12:B ≤ ∑ i,(2*Urho (t i))+dim n*(ε/2):=by
  have:=Finset.sum_le_sum fun i (_:i∈Finset.univ) => hreg (t i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   nsmul_eq_mul] at this
  exact this
 have b7 : ∑ i,(2*Urho (t i)) ≤
   ∑ i,Vfield (t i) - Kr⁻¹ * ∑ i, √(t i)+dim n*M0+dim n * √2*Kr⁻¹:=by
  have:=Finset.sum_le_sum fun i (_:i∈Finset.univ) => two_Urho_le (htpos i) hK2
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,← Finset.sum_mul] at this
  linarith
 have hlow:dim n * √2 - dim n*log δ ≤ ε/2*Kr^2:=by
  have hCK:2*C ≤ ε*Kr:=by
   have:C/ε ≤ n:=(Nat.le_ceil _).trans (by exact_mod_cast hnC)
   rw [div_le_iff₀ hε] at this
   rw [hKn]; nlinarith
  have:dim n * √2 - dim n*log δ ≤ dim n*C:=by
   rw [hC]; nlinarith [neg_abs_le (log δ),(Nat.cast_nonneg (dim n):(0:ℝ) ≤ dim n)]
  rw [hh] at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left hCK hK0.le]
 have hlogδ:log (δ^2)=2*log δ:=by rw [Real.log_pow]; push_cast; ring
 rw [hlogδ] at b11
 have key':=mul_le_mul_of_nonneg_left key (sq_nonneg Kr)
 rw [mul_zero] at key'
 have e1:Kr^2*(Kr⁻¹*(Kr⁻¹*A) - Kr⁻¹*B - Kr⁻¹*B+logEnergy δ rho rho) =
   A - 2*Kr*B+Kr^2*logEnergy δ rho rho:=by
  field_simp
  ring
 rw [e1] at key'
 have hb7K:=mul_le_mul_of_nonneg_left b7 hK0.le
 have e2:Kr*(∑ i,Vfield (t i) - Kr⁻¹ * ∑ i, √(t i)+dim n*M0+dim n * √2*Kr⁻¹) =
   Kr * ∑ i,Vfield (t i) - ∑ i, √(t i)+dim n*Kr*M0+dim n * √2:=by
  field_simp
 rw [e2] at hb7K
 have hKb12:=mul_le_mul_of_nonneg_left b12 hK0.le
 have hKe22:=mul_le_mul_of_nonneg_left e22 (sq_nonneg Kr)
 have hεK:0 ≤ ε*Kr^2:=by positivity
 rw [lambda_real,M0_real]
 rw [M0_real,hh] at hb7K
 rw [hh] at b11 hKb12 hlow
 linarith
end Zeta5
end

-- LogDelta
section
open Real MeasureTheory Set Polynomial Matrix Filter
namespace Zeta5
def evenPow (n:ℕ) (i:Fin (dim n)) (y:ℝ):ℝ:=y^(2*(i:ℕ))
theorem vdet_evenPow (n:ℕ) (y:Fin (dim n) → ℝ) :
  vdet (evenPow n) y = ∏ i, ∏ j∈Finset.Ioi i,(y j^2 - y i^2):=by
 rw [vdet,← det_vandermonde,← det_transpose]
 congr 1
 ext i k
 simp [evenPow,vandermonde_apply,pow_mul]
theorem aeval_D_sq (m:ℕ) (y:ℝ) :
  aeval (y^2) (D m) = ∏ j∈Finset.Icc 1 m,(y^2+(j:ℝ)^2):=by
 simp [D,poleDen,map_prod]
theorem log_aeval_D_sq {m:ℕ} {K y:ℝ} (hK:0 < K) (hy:0 < y) :
  Real.log (aeval (y^2) (D m)) =
   2*m*Real.log K + ∑ j∈Finset.Icc 1 m,Real.log ((y/K)^2+(j/K)^2):=by
 rw [aeval_D_sq,Real.log_prod (fun j _ => by positivity)]
 have : ∀ j∈Finset.Icc 1 m,Real.log (y^2+(j:ℝ)^2) =
   2*Real.log K+Real.log ((y/K)^2+(j/K)^2):=by
  intro j _
  rw [show y^2+(j:ℝ)^2=K^2*((y/K)^2+(j/K)^2) by field_simp,
   Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring
 rw [Finset.sum_congr rfl this,Finset.sum_add_distrib,Finset.sum_const,Nat.card_Icc]
 simp only [add_tsub_cancel_right,nsmul_eq_mul]
 ring
noncomputable def C1:ℝ:=12+Real.log (32*π^4)
theorem log_gramWeight_le {n:ℕ} (hn:1 ≤ n) {y:ℝ} (hy:0 < y) :
  Real.log (gramWeight n y)≤(12*N n - 2*K n)*Real.log (K n) -
   K n*Vfield ((y/K n)^2)+17*Real.log (1+y)+12*Real.log (K n)+C1:=by
 set Kr:ℝ:=(K n:ℝ) with hKr
 have hK1:(40:ℝ) ≤ Kr:=by
  rw [hKr]; simp only [K]; push_cast
  have:(1:ℝ) ≤ n:=by exact_mod_cast hn
  linarith
 have hK0:0 < Kr:=by linarith
 set t:=(y/Kr)^2 with ht
 have ht0:0 < t:=by positivity
 have hDN:=aeval_poleDen_pos (Finset.Icc 1 (N n)) (pow_pos hy 2)
 have hDK:=aeval_poleDen_pos (Finset.Icc 1 (K n)) (pow_pos hy 2)
 have hw:=wt_pos hy
 rw [gramWeight,Real.log_mul (by simp only [D]; positivity) hw.ne',
  Real.log_div (by simp only [D]; positivity) (by simp only [D]; positivity),Real.log_pow,
  log_aeval_D_sq hK0 hy,log_aeval_D_sq hK0 hy]
 have hsN:=sum_log_le (t:=t) (K:=Kr) ht0 (by linarith) (N n)
 have hsK:=sum_log_ge (t:=t) (K:=Kr) ht0 hK0 (K n)
 have hNK:(N n:ℝ)/Kr=alpha:=by
  rw [hKr]; simp only [N,K,alpha]; push_cast
  have:(n:ℝ)≠0:=by
   have:(1:ℝ) ≤ n:=by exact_mod_cast hn
   positivity
  field_simp
 have hKK:((K n:ℕ):ℝ)/Kr=1:=div_self hK0.ne'
 rw [hNK] at hsN
 rw [hKK] at hsK
 have hwl:Real.log (wt y) ≤ Real.log (32*π^4)+5*Real.log (1+y) - 2*π*y:=by
  have:=Real.log_le_log hw (wt_le hy)
  rw [Real.log_mul (by positivity) (exp_pos _).ne',Real.log_mul (by positivity)
   (by positivity),Real.log_exp,Real.log_pow] at this
  push_cast at this
  linarith
 have hN1:((N n:ℝ)+1)/Kr≤1:=by
  rw [div_le_one hK0,hKr]; simp only [N,K]; push_cast
  have:(1:ℝ) ≤ n:=by exact_mod_cast hn
  linarith
 have htle:t+(((N n:ℝ)+1)/Kr)^2≤(1+y)^2:=by
  have h1:t ≤ y^2:=by
   rw [ht,div_pow]
   exact div_le_self (sq_nonneg y) (by nlinarith)
  have h2:(((N n:ℝ)+1)/Kr)^2≤1:=by
   have:0≤((N n:ℝ)+1)/Kr:=by positivity
   nlinarith
  nlinarith
 have hlog1:Real.log (t+(((N n:ℝ)+1)/Kr)^2)≤2*Real.log (1+y):=by
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,← Real.log_pow]
  exact Real.log_le_log (by positivity) htle
 have hsqrt : √t=y/Kr:=by rw [ht,Real.sqrt_sq (by positivity)]
 have hV:Kr*Vfield t=2*π*y+Kr*Jlog t 1 - 6*(Kr*Jlog t alpha):=by
  rw [Vfield,hsqrt]; field_simp
 rw [hV,C1]
 push_cast at hsN ⊢
 nlinarith
theorem card_pairs_le (h:ℕ):(∑ i:Fin h,(Finset.Ioi i).card)*2 ≤ h*h:=by
 have : ∑ i:Fin h,(Finset.Ioi i).card = ∑ i∈Finset.range h,i:=by
  simp only [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => h - 1 - i),Finset.sum_range_reflect (fun i => i)]
 rw [this,Finset.sum_range_id_mul_two]
 exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
theorem sq_sub_sq_ne_zero {a b:ℝ} (ha:0 < a) (hb:0 < b) (hab:a≠b):a^2 - b^2≠0 :=
 sub_ne_zero.2 fun h => hab ((sq_eq_sq₀ ha.le hb.le).1 h)
theorem log_vdet_evenPow {n:ℕ} {Kr:ℝ} (hK:0 < Kr) {y:Fin (dim n) → ℝ}
  (hy : ∀ k,0 < y k) (hinj:Function.Injective y) :
  Real.log (vdet (evenPow n) y)=2*Real.log Kr * ∑ i:Fin (dim n),((Finset.Ioi i).card:ℝ) +
   ∑ i, ∑ j∈Finset.Ioi i,Real.log |(y j/Kr)^2 - (y i/Kr)^2| := by
 have hne : ∀ i:Fin (dim n), ∀ j∈Finset.Ioi i,y j^2 - y i^2≠0:=fun i j hj =>
  sq_sub_sq_ne_zero (hy j) (hy i) fun h => (Finset.mem_Ioi.1 hj).ne' (hinj h)
 rw [vdet_evenPow,Real.log_prod fun i _ => Finset.prod_ne_zero_iff.2 (hne i),Finset.mul_sum,
  ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [Real.log_prod (hne i),Finset.card_eq_sum_ones,Nat.cast_sum,Finset.mul_sum,
  ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun j hj => ?_
 have hd:(y j/Kr)^2 - (y i/Kr)^2≠0:=by
  intro h
  apply hne i j hj
  rw [show y j^2 - y i^2=Kr^2*((y j/Kr)^2 - (y i/Kr)^2) by field_simp,h,
   mul_zero]
 rw [show y j^2 - y i^2=Kr^2*((y j/Kr)^2 - (y i/Kr)^2) by field_simp,
  Real.log_mul (by positivity) hd,Real.log_pow,Real.log_abs]
 push_cast
 ring
theorem one_add_pow_le {y:ℝ} (hy:0 ≤ y):(1+y)^17≤2^17*(1+y^17):=by
 have h17:=pow_nonneg hy 17
 rcases le_total y 1 with h | h
 ·calc
   (1+y)^17≤2^17:=pow_le_pow_left₀ (by linarith) (by linarith) 17
   _≤2^17*(1+y^17):=by nlinarith
 ·calc
   (1+y)^17≤(2*y)^17:=pow_le_pow_left₀ (by linarith) (by linarith) 17
   _=2^17*y^17:=mul_pow _ _ _
   _≤2^17*(1+y^17):=by nlinarith
noncomputable def psi (n:ℕ):ℝ → ℝ :=
 (Ioi 0).indicator fun y =>
  2^17*(y^0*exp (-((K n:ℝ)⁻¹*y))+y^17*exp (-((K n:ℝ)⁻¹*y)))
theorem K_pos {n:ℕ} (hn:1 ≤ n):(0:ℝ) < K n:=by
 simp only [K]; push_cast
 have:(1:ℝ) ≤ n:=by exact_mod_cast hn
 linarith
theorem psi_pos {n:ℕ} {y:ℝ} (hy:0 < y):0 < psi n y:=by
 rw [psi,indicator_of_mem (mem_Ioi.2 hy)]
 exact mul_pos (by norm_num) (add_pos (by rw [pow_zero,one_mul]; exact exp_pos _)
  (mul_pos (pow_pos hy 17) (exp_pos _)))
theorem psi_nonneg (n:ℕ) (y:ℝ):0 ≤ psi n y:=by
 by_cases hy:0 < y
 ·exact (psi_pos hy).le
 ·rw [psi,indicator_of_notMem (by simpa using hy)]
theorem integrable_psi {n:ℕ} (hn:1 ≤ n):Integrable (psi n):=by
 have hc:0<(K n:ℝ)⁻¹:=inv_pos.2 (K_pos hn)
 rw [psi,integrable_indicator_iff measurableSet_Ioi]
 exact ((integrableOn_pow_mul_exp 0 hc).add (integrableOn_pow_mul_exp 17 hc)).const_mul _
theorem integral_psi {n:ℕ} (hn:1 ≤ n) :
  ∫ y,psi n y=2^17*(K n+(17).factorial*(K n:ℝ)^18):=by
 have hc:0<(K n:ℝ)⁻¹:=inv_pos.2 (K_pos hn)
 rw [psi,integral_indicator measurableSet_Ioi,integral_const_mul,
  integral_add (integrableOn_pow_mul_exp 0 hc) (integrableOn_pow_mul_exp 17 hc),
  integral_pow_mul_exp 0 hc,integral_pow_mul_exp 17 hc]
 simp
theorem log_le_log_psi (n:ℕ) {y:ℝ} (hy:0 < y) :
  17*Real.log (1+y) - y/K n ≤ Real.log (psi n y):=by
 have h1y:0<1+y:=by linarith
 have hle:(1+y)^17*exp (-((K n:ℝ)⁻¹*y)) ≤ psi n y:=by
  rw [psi,indicator_of_mem (mem_Ioi.2 hy)]
  calc
   (1+y)^17*exp (-((K n:ℝ)⁻¹*y))
    ≤ 2^17*(1+y^17)*exp (-((K n:ℝ)⁻¹*y)) :=
     mul_le_mul_of_nonneg_right (one_add_pow_le hy.le) (exp_pos _).le
   _=_:=by ring
 have:=Real.log_le_log (mul_pos (pow_pos h1y 17) (exp_pos _)) hle
 rw [Real.log_mul (pow_pos h1y 17).ne' (exp_pos _).ne',Real.log_pow,Real.log_exp] at this
 rw [div_eq_inv_mul]
 push_cast at this
 linarith
noncomputable def Bexp (n:ℕ) (E:ℝ):ℝ :=
 2*dim n*((dim n:ℝ)+6*N n - K n)*Real.log (K n)+12*dim n*Real.log (K n) +
  dim n*C1+E*(K n:ℝ)^2
def EnergyLe (n:ℕ) (E:ℝ):Prop :=
 ∀ t:Fin (dim n) → ℝ,(∀ i,0 < t i) → Function.Injective t →
  2 * ∑ i, ∑ j∈Finset.Ioi i,Real.log |t j - t i| - K n * ∑ i,Vfield (t i) +
   ∑ i, √(t i) ≤ E*(K n:ℝ)^2
theorem integrand_le {n:ℕ} (hn:1 ≤ n) {E:ℝ} (hE:EnergyLe n E) (y:Fin (dim n) → ℝ) :
  vdet (evenPow n) y^2 * ∏ k,(Ioi 0).indicator (gramWeight n) (y k) ≤
   exp (Bexp n E) * ∏ k,psi n (y k):=by
 have hR:0 ≤ exp (Bexp n E) * ∏ k,psi n (y k) :=
  mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun k _ => psi_nonneg n _)
 by_cases hpos : ∀ k,0 < y k
 swap
 ·simp only [not_forall,not_lt] at hpos
  obtain ⟨k,hk⟩ := hpos
  have h0:(Ioi 0).indicator (gramWeight n) (y k)=0 :=
   indicator_of_notMem (by simpa using hk) _
  rw [Finset.prod_eq_zero (Finset.mem_univ k) h0,mul_zero]
  exact hR
 by_cases hinj:Function.Injective y
 swap
 ·simp only [Function.Injective,not_forall] at hinj
  obtain ⟨a,b,hab,hne⟩ := hinj
  rw [vdet,det_zero_of_column_eq hne fun i => by simp [hab]]
  simpa using hR
 set Kr:ℝ:=(K n:ℝ) with hKr
 have hK0:0 < Kr:=K_pos hn
 have hK1:1 ≤ Kr:=by
  rw [hKr]; simp only [K]; push_cast
  have:(1:ℝ) ≤ n:=by exact_mod_cast hn
  linarith
 have hlogK:=Real.log_nonneg hK1
 rw [Finset.prod_congr rfl fun k _ => indicator_of_mem (mem_Ioi.2 (hpos k)) _]
 have hgw : ∀ k,0 < gramWeight n (y k):=fun k => gramWeight_pos n (hpos k)
 have hpsi : ∀ k,0 < psi n (y k):=fun k => psi_pos (hpos k)
 have hvdet:vdet (evenPow n) y≠0:=by
  rw [vdet_evenPow]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
   sq_sub_sq_ne_zero (hpos j) (hpos i) fun h => (Finset.mem_Ioi.1 hj).ne' (hinj h)
 rw [← Real.log_le_log_iff (mul_pos (pow_pos (abs_pos.2 hvdet) 2 |>.trans_eq (sq_abs _))
   (Finset.prod_pos fun k _ => hgw k))
   (mul_pos (exp_pos _) (Finset.prod_pos fun k _ => hpsi k)),
  Real.log_mul (pow_ne_zero 2 hvdet) (Finset.prod_ne_zero_iff.2 fun k _ => (hgw k).ne'),
  Real.log_mul (exp_pos _).ne' (Finset.prod_ne_zero_iff.2 fun k _ => (hpsi k).ne'),
  Real.log_exp,Real.log_pow,Real.log_prod fun k _ => (hgw k).ne',
  Real.log_prod fun k _ => (hpsi k).ne',log_vdet_evenPow hK0 hpos hinj]
 set t:Fin (dim n) → ℝ:=fun k => (y k/Kr)^2 with ht
 have htpos : ∀ k,0 < t k:=fun k => by have:=hpos k; positivity
 have htinj:Function.Injective t:=fun a b h => by
  have:=(sq_eq_sq₀ (div_pos (hpos a) hK0).le (div_pos (hpos b) hK0).le).1 h
  exact hinj ((div_left_inj' hK0.ne').1 this)
 have hen:=hE t htpos htinj
 have hsqrt : ∑ k, √(t k) = ∑ k,y k/Kr :=
  Finset.sum_congr rfl fun k _ => Real.sqrt_sq (div_pos (hpos k) hK0).le
 rw [hsqrt] at hen
 have hsgw : ∑ k,Real.log (gramWeight n (y k)) ≤
   dim n*((12*N n - 2*Kr)*Real.log Kr+12*Real.log Kr+C1) -
    Kr * ∑ k,Vfield (t k)+17 * ∑ k,Real.log (1+y k):=by
  calc
   ∑ k,Real.log (gramWeight n (y k))
    ≤ ∑ k,((12*N n - 2*Kr)*Real.log Kr - Kr*Vfield (t k) +
      17*Real.log (1+y k)+12*Real.log Kr+C1) :=
     Finset.sum_le_sum fun k _ => log_gramWeight_le hn (hpos k)
   _=_:=by
     simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
     ring
 have hspsi:17 * ∑ k,Real.log (1+y k) - ∑ k,y k/Kr ≤ ∑ k,Real.log (psi n (y k)):=by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun k _ => log_le_log_psi n (hpos k)
 have hP:(∑ i:Fin (dim n),((Finset.Ioi i).card:ℝ))*2≤(dim n:ℝ)*dim n:=by
  exact_mod_cast card_pairs_le (dim n)
 have hP':=mul_le_mul_of_nonneg_right hP hlogK
 rw [Bexp]
 push_cast
 nlinarith
theorem integral_gram_eq (n:ℕ) (i j:Fin (dim n)) :
  ∫ y,evenPow n i y*evenPow n j y*(Ioi 0).indicator (gramWeight n) y =
   aeval (riemannZeta 5).re (G n i j):=by
 rw [aeval_G,← integral_indicator measurableSet_Ioi]
 congr 1
 funext y
 by_cases hy:y∈Ioi 0 <;> simp [evenPow,hy]
theorem integrable_gram (n:ℕ) (i j:Fin (dim n)) :
  Integrable fun y => evenPow n i y*evenPow n j y*(Ioi 0).indicator (gramWeight n) y:=by
 have:=(integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_gram n i j)
 refine this.congr (ae_of_all _ fun y => ?_)
 by_cases hy:y∈Ioi 0 <;> simp [evenPow,hy]
theorem log_Δ_le_Bexp {n:ℕ} (hn:1 ≤ n) {E:ℝ} (hE:EnergyLe n E) :
  Real.log (aeval (riemannZeta 5).re (Δ n)) ≤
   Bexp n E+dim n*Real.log (2^17*(K n+(17).factorial*(K n:ℝ)^18)):=by
 have hA:=andreief (μ:=volume) (evenPow n) ((Ioi 0).indicator (gramWeight n))
  (integrable_gram n)
 have hG:(Matrix.of fun i j => ∫ y,evenPow n i y*evenPow n j y *
   (Ioi 0).indicator (gramWeight n) y).det=aeval (riemannZeta 5).re (Δ n):=by
  rw [Δ,AlgHom.map_det]
  congr 1
  ext i j
  rw [of_apply,integral_gram_eq,AlgHom.mapMatrix_apply,map_apply]
 rw [hG] at hA
 have hmono : ∫ y,vdet (evenPow n) y^2 * ∏ k,(Ioi 0).indicator (gramWeight n) (y k)
   ∂(Measure.pi fun _ => volume) ≤
    ∫ y,exp (Bexp n E) * ∏ k,psi n (y k) ∂(Measure.pi fun _ => volume) :=
  integral_mono_of_nonneg
   (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun k _ =>
    indicator_nonneg (fun z hz => (gramWeight_pos n hz).le) _))
   ((Integrable.fintype_prod (f:=fun _ => psi n) fun _ => integrable_psi hn).const_mul _)
   (ae_of_all _ (integrand_le hn hE))
 rw [integral_const_mul,integral_fintype_prod_eq_prod (fun _ => psi n),Finset.prod_const,
  Finset.card_univ,Fintype.card_fin,integral_psi hn,← hA] at hmono
 have hΔ:=aeval_Δ_pos n
 have hfac:(1:ℝ)≤(dim n).factorial:=Nat.one_le_cast.2 (Nat.factorial_pos _)
 have hK0:=K_pos hn
 have hle:aeval (riemannZeta 5).re (Δ n) ≤
   exp (Bexp n E)*(2^17*(K n+(17).factorial*(K n:ℝ)^18))^dim n:=by
  nlinarith
 calc
  Real.log (aeval (riemannZeta 5).re (Δ n))
   ≤ Real.log (exp (Bexp n E)*(2^17*(K n+(17).factorial*(K n:ℝ)^18))^dim n) :=
    Real.log_le_log hΔ hle
  _=_:=by
    rw [Real.log_mul (exp_pos _).ne' (by positivity),Real.log_exp,Real.log_pow]
end Zeta5
end

-- LogS
section
open Real
namespace Zeta5
theorem log_factorial_le {n:ℕ} (hn:1 ≤ n) :
  Real.log n.factorial ≤ n*Real.log n - n+Real.log n/2+1:=by
 obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n - 1,by omega⟩
 have h:=Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
 simp only [Function.comp_apply,Nat.succ_eq_add_one,zero_add,Stirling.stirlingSeq_one] at h
 rw [Stirling.log_stirlingSeq_formula,Real.log_div (exp_pos 1).ne' (by positivity),
  Real.log_exp,Real.log_sqrt (by norm_num)] at h
 set x:ℝ:=((m+1:ℕ):ℝ) with hx
 have hx0:0 < x:=by rw [hx]; positivity
 rw [Real.log_div hx0.ne' (exp_pos 1).ne',Real.log_exp,Real.log_mul two_ne_zero hx0.ne'] at h
 linarith
theorem log_factorial_ge (n:ℕ):n*Real.log n - n ≤ Real.log n.factorial:=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp
 have h:=Stirling.le_log_factorial_stirling hn.ne'
 have h1:0 ≤ Real.log n:=Real.log_nonneg (by exact_mod_cast hn)
 have h2:0 ≤ Real.log (2*π):=Real.log_nonneg (by nlinarith [Real.two_le_pi])
 linarith
noncomputable def Gprim (x:ℝ):ℝ:=x^2*Real.log (2*x) - 3/2*x^2
theorem Gprim_sub_le {i:ℝ} (hi:2 ≤ i) :
  Gprim i - Gprim (i - 1)≤2*i*Real.log (2*i) - 2*i:=by
 have hi1:0 < i - 1:=by linarith
 have hlog:Real.log (2*(i - 1))=Real.log (2*i) - Real.log (i/(i - 1)):=by
  rw [Real.log_div (by linarith) hi1.ne',Real.log_mul two_ne_zero (by linarith:i≠0),
   Real.log_mul two_ne_zero hi1.ne']
  ring
 have hu:Real.log (i/(i - 1))≤1/(i - 1):=by
  have:=Real.log_le_sub_one_of_pos (show 0 < i/(i - 1) by positivity)
  have e:i/(i - 1) - 1=1/(i - 1):=by field_simp; ring
  linarith
 have hu0:0 ≤ Real.log (i/(i - 1)) :=
  Real.log_nonneg (by rw [le_div_iff₀ hi1]; linarith)
 have h2:1/2 ≤ Real.log (2*i):=by
  have:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2*i by linarith)
  have:(2*i)⁻¹≤1/4:=by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith
 simp only [Gprim]
 rw [hlog]
 have hsq:(i - 1)^2*Real.log (i/(i - 1))≤(i - 1)^2*(1/(i - 1)) :=
  mul_le_mul_of_nonneg_left hu (sq_nonneg _)
 have e:(i - 1)^2*(1/(i - 1))=i - 1:=by field_simp
 nlinarith
theorem Gprim_le_sum {m:ℕ} (hm:1 ≤ m) :
  Gprim m ≤ ∑ i∈Finset.Icc 1 m,(2*(i:ℝ)*Real.log (2*i) - 2*i):=by
 induction m,hm using Nat.le_induction with
 | base =>
  simp only [Finset.Icc_self,Finset.sum_singleton,Gprim,Nat.cast_one]
  have:=Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2*1 by norm_num)
  norm_num at this ⊢
  linarith
 | succ m hm ih =>
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hm':(1:ℝ) ≤ m:=by exact_mod_cast hm
  have:=Gprim_sub_le (i:=(m:ℝ)+1) (by linarith)
  push_cast at this ⊢
  simp only [add_sub_cancel_right] at this
  linarith
noncomputable def Cstar:ℝ :=
 -2*lambda+12*alpha*lambda*(1 - Real.log alpha)+3*lambda^2 -
  2*lambda^2*Real.log (2*lambda)
theorem log_S_eq (n:ℕ) :
  Real.log (S n)=2*dim n*Real.log (K n).factorial+(dim n - 1:ℕ)*Real.log 4 -
   12*dim n*Real.log (N n).factorial -
    2 * ∑ i∈Finset.Icc 1 (dim n - 1),Real.log (2*i).factorial:=by
 have hf : ∀ m:ℕ,(m.factorial:ℝ)≠0:=fun m => by positivity
 simp only [S]
 push_cast
 rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
  Real.log_mul (by positivity) (by positivity),Real.log_prod (fun i _ => by positivity)]
 simp only [Real.log_pow]
 rw [Finset.mul_sum]
 push_cast
 ring_nf
theorem log_S_le {n:ℕ} (hn:1 ≤ n) :
  Real.log (S n)≤(2*lambda - 12*alpha*lambda - 2*lambda^2:ℝ)*(K n:ℝ)^2 *
   Real.log (K n)+Cstar*(K n:ℝ)^2+5*K n*Real.log (K n)+10*K n:=by
 have hn':(1:ℝ) ≤ n:=by exact_mod_cast hn
 have hK:=log_factorial_le (n:=K n) (by simp only [K]; omega)
 have hN:=log_factorial_ge (N n)
 have hh:2 ≤ dim n:=by simp only [dim]; omega
 have hsum:Gprim (dim n:ℝ) - (2*(dim n:ℝ)*Real.log (2*dim n) - 2*dim n) ≤
   ∑ i∈Finset.Icc 1 (dim n - 1),Real.log (2*i).factorial:=by
  have h1:=Gprim_sub_le (i:=(dim n:ℝ)) (by exact_mod_cast hh)
  have h2:=Gprim_le_sum (m:=dim n - 1) (by omega)
  have h3 : ∑ i∈Finset.Icc 1 (dim n - 1),(2*(i:ℝ)*Real.log (2*i) - 2*i) ≤
    ∑ i∈Finset.Icc 1 (dim n - 1),Real.log (2*i).factorial:=by
   refine Finset.sum_le_sum fun i _ => ?_
   have:=log_factorial_ge (2*i)
   push_cast at this
   linarith
  have e:((dim n - 1:ℕ):ℝ)=dim n - 1:=by rw [Nat.cast_sub (by omega)]; simp
  rw [e] at h2
  linarith
 rw [log_S_eq]
 set L:=Real.log (K n) with hL
 have hKr:(K n:ℝ)=40*n:=by simp [K]
 have hNr:(N n:ℝ)=alpha*K n:=by rw [hKr]; simp [N,alpha]; ring
 have hhr:(dim n:ℝ)=lambda*K n:=by rw [hKr]; simp [dim,lambda]; ring
 have hK0:(0:ℝ) < K n:=by rw [hKr]; positivity
 have hlogN:Real.log (N n)=Real.log alpha+L:=by
  rw [hNr,Real.log_mul (by norm_num [alpha]) hK0.ne']
 have hlog2h:Real.log (2*dim n)=Real.log (2*lambda)+L:=by
  rw [hhr,← mul_assoc,Real.log_mul (by norm_num [lambda]) hK0.ne']
 have hL0:0 ≤ L:=Real.log_nonneg (by rw [hKr]; linarith)
 have hlog4:Real.log 4≤4:=by
  have:=Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num); linarith
 have hlog4':0 ≤ Real.log 4:=Real.log_nonneg (by norm_num)
 have hlam:Real.log (2*lambda)≤1:=by
  have:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2*lambda by norm_num [lambda])
  norm_num [lambda] at this ⊢; linarith
 have hlam0:0 ≤ Real.log (2*lambda):=Real.log_nonneg (by norm_num [lambda])
 have hcast:((dim n - 1:ℕ):ℝ)=dim n - 1:=by rw [Nat.cast_sub (by omega)]; simp
 rw [hcast]
 rw [hlogN] at hN
 rw [hlog2h] at hsum
 simp only [Gprim] at hsum
 rw [hlog2h] at hsum
 have hbound:2*(dim n:ℝ)*Real.log (K n).factorial+(dim n - 1)*Real.log 4 -
   12*dim n*Real.log (N n).factorial -
    2 * ∑ i∈Finset.Icc 1 (dim n - 1),Real.log (2*i).factorial ≤
   2*dim n*(K n*L - K n+L/2+1)+(dim n - 1)*Real.log 4 -
    12*dim n*(N n*(Real.log alpha+L) - N n) -
    2*((dim n:ℝ)^2*(Real.log (2*lambda)+L) - 3/2*(dim n:ℝ)^2 -
     (2*dim n*(Real.log (2*lambda)+L) - 2*dim n)):=by
  have hd:(0:ℝ) ≤ dim n:=by positivity
  have:=mul_le_mul_of_nonneg_left hK (by positivity:(0:ℝ)≤2*dim n)
  have:=mul_le_mul_of_nonneg_left hN (by positivity:(0:ℝ)≤12*dim n)
  linarith
 refine hbound.trans ?_
 rw [hNr,hhr]
 simp only [Cstar]
 have hl:(lambda:ℝ)=37/40:=by norm_num [lambda]
 have ha:(alpha:ℝ)=3/40:=by norm_num [alpha]
 set c2:=Real.log (2*(lambda:ℝ))
 set ca:=Real.log (alpha:ℝ)
 rw [hl,ha]
 have hKL:=mul_nonneg hK0.le hL0
 have hK4:(K n:ℝ)*Real.log 4≤4*K n:=by nlinarith
 have hKc:(K n:ℝ)*c2 ≤ K n:=by nlinarith
 have hKc0:0≤(K n:ℝ)*c2:=mul_nonneg hK0.le hlam0
 nlinarith
end Zeta5
end

-- RealBound
section
open Polynomial Filter
namespace Zeta5
def IrhoLo:ℚ := ∑ j, ∑ k,wgtQ j*wgtQ k*Enclose.logLo 14 60 (radQ (max j k)/2)
theorem IrhoLo_le:(IrhoLo:ℝ) ≤ Irho:=by
 unfold IrhoLo Irho
 push_cast
 refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
 rw [wgtQ_cast,wgtQ_cast]
 refine mul_le_mul_of_nonneg_left ?_ (mul_pos (wgt_pos j) (wgt_pos k)).le
 have:=Enclose.logLo_le 14 60 (x:=radQ (max j k)/2)
  (by have:=radQ_pos (max j k); positivity)
 push_cast at this
 rwa [radQ_cast] at this
def CstarHi:ℚ :=
 -2*lambda+12*alpha*lambda*(1 - Enclose.logLo 14 60 alpha)+3*lambda^2 -
  2*lambda^2*Enclose.logLo 14 60 (2*lambda)
theorem Cstar_le:Cstar ≤ CstarHi:=by
 have h1:=Enclose.logLo_le 14 60 (x:=alpha) (by norm_num [alpha])
 have h2:=Enclose.logLo_le 14 60 (x:=2*lambda) (by norm_num [lambda])
 have hα:(0:ℝ)≤12*alpha*lambda:=by rw [alpha_real,lambda_real]; norm_num
 have hl:(0:ℝ)≤2*lambda^2:=by positivity
 have e1:=mul_le_mul_of_nonneg_left h1 hα
 have e2:=mul_le_mul_of_nonneg_left h2 hl
 unfold Cstar CstarHi
 push_cast at e2 ⊢
 linarith
theorem energy_const_le:(lambda:ℝ)*M0 - Irho+Cstar ≤ Ubar:=by
 have h:lambda*M0 - IrhoLo+CstarHi ≤ Ubar:=by decide +kernel
 have h':((lambda*M0 - IrhoLo+CstarHi:ℚ):ℝ) ≤ Ubar:=by exact_mod_cast h
 push_cast at h'
 linarith [IrhoLo_le,Cstar_le]
theorem eventually_lin_log_le (a b:ℝ) {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,a*K n*Real.log (K n)+b*K n ≤ ε*(K n:ℝ)^2:=by
 have hK:Tendsto (fun n:ℕ => (K n:ℝ)) atTop atTop:=by
  simp only [K,Nat.cast_mul,Nat.cast_ofNat]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
 have hlog:=hK.eventually ((Real.isLittleO_log_id_atTop.bound
  (show 0 < ε/(2*(|a| + 1)) by positivity)))
 have hlin:=hK.eventually_ge_atTop (2*(|b| + 1)/ε)
 filter_upwards [hlog,hlin,hK.eventually_ge_atTop 1] with n hl hb h1
 simp only [Real.norm_eq_abs,id] at hl
 have hK0:(0:ℝ) < K n:=by linarith
 rw [abs_of_pos hK0] at hl
 have hl':Real.log (K n) ≤ ε/(2*(|a| + 1))*K n:=(le_abs_self _).trans hl
 have hL0:0 ≤ Real.log (K n):=Real.log_nonneg h1
 have h1':a*K n*Real.log (K n) ≤ ε/2*(K n:ℝ)^2:=by
  calc
   a*K n*Real.log (K n) ≤ |a| * K n*Real.log (K n):=by
     gcongr; exact le_abs_self a
   _≤(|a| + 1)*K n*(ε/(2*(|a| + 1))*K n):=by gcongr; linarith
   _=ε/2*(K n:ℝ)^2:=by field_simp
 have h2':b*K n ≤ ε/2*(K n:ℝ)^2:=by
  have e : |b| + 1=ε/2*(2*(|b| + 1)/ε):=by field_simp
  have hb' : |b| + 1 ≤ ε/2*K n:=by
   rw [e]; exact mul_le_mul_of_nonneg_left hb (by positivity)
  calc
   b*K n≤(|b| + 1)*K n:=by nlinarith [le_abs_self b]
   _ ≤ ε/2*K n*K n:=mul_le_mul_of_nonneg_right hb' hK0.le
   _=ε/2*(K n:ℝ)^2:=by ring
 linarith
theorem logS_le {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,Real.log (S n) ≤
   (2*lambda - 12*alpha*lambda - 2*lambda^2:ℝ)*(K n:ℝ)^2*Real.log (K n) +
    (Cstar+ε)*(K n:ℝ)^2:=by
 filter_upwards [eventually_lin_log_le 5 10 hε,eventually_ge_atTop 1] with n h hn
 have:=log_S_le hn
 linarith
theorem logΔ_le {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,Real.log (aeval (riemannZeta 5).re (Δ n)) ≤
   (2*lambda*(lambda+6*alpha - 1):ℝ)*(K n:ℝ)^2*Real.log (K n) +
    ((lambda:ℝ)*M0 - Irho+ε)*(K n:ℝ)^2:=by
 set C2:ℝ:=Real.log (2^17*(1+(17).factorial)) with hC2
 have hC1:0 ≤ C1:=by
  have h2:(2:ℝ)^4 ≤ Real.pi^4:=pow_le_pow_left₀ (by norm_num) Real.two_le_pi 4
  have:=Real.log_nonneg (show (1:ℝ)≤32*Real.pi^4 by linarith)
  rw [C1]; linarith
 have hC2':0 ≤ C2:=Real.log_nonneg (by
  have:(0:ℝ)≤(17).factorial:=by positivity
  nlinarith)
 filter_upwards [energy_bound (half_pos hε),eventually_lin_log_le 30 (C1+C2) (half_pos hε),
  eventually_ge_atTop 1] with n hE hlin hn
 have hΔ:=log_Δ_le_Bexp hn (E:=(lambda:ℝ)*M0 - Irho+ε/2) hE
 have hK0:=K_pos hn
 have hK1:(1:ℝ) ≤ K n:=by
  simp only [K]; push_cast
  have:(1:ℝ) ≤ n:=by exact_mod_cast hn
  linarith
 have hL:=Real.log_nonneg hK1
 have hlog2:Real.log (2^17*(K n+(17).factorial*(K n:ℝ)^18)) ≤
   C2+18*Real.log (K n):=by
  have hle:2^17*(K n+(17).factorial*(K n:ℝ)^18) ≤
    2^17*(1+(17).factorial)*(K n:ℝ)^18:=by
   have:(K n:ℝ)≤(K n:ℝ)^18:=le_self_pow₀ hK1 (by norm_num)
   nlinarith
  calc
   _ ≤ Real.log (2^17*(1+(17).factorial)*(K n:ℝ)^18) :=
     Real.log_le_log (by positivity) hle
   _=C2+18*Real.log (K n):=by
     rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
     push_cast
     ring
 have hh:(dim n:ℝ)=37/40*K n:=by simp only [dim,K]; push_cast; ring
 have hN:(N n:ℝ)=3/40*K n:=by simp only [N,K]; push_cast; ring
 rw [Bexp,hh,hN] at hΔ
 have h37:=mul_le_mul_of_nonneg_left hlog2 (show (0:ℝ)≤37/40*K n by positivity)
 have hlam:(lambda:ℝ)=37/40:=by rw [lambda]; push_cast; ring
 have halp:(alpha:ℝ)=3/40:=by rw [alpha]; push_cast; ring
 rw [hlam,halp]
 rw [hlam] at hΔ
 nlinarith [mul_nonneg hK0.le hL,mul_nonneg (add_nonneg hC1 hC2') hK0.le]
theorem realBound {ε:ℝ} (hε:0 < ε) :
  ∀ᶠ n:ℕ in atTop,
   Real.log (aeval (riemannZeta 5).re (F n))≤((Ubar:ℝ)+ε)*(K n:ℝ)^2:=by
 filter_upwards [logS_le (half_pos hε),logΔ_le (half_pos hε)] with n hS hΔ
 have hSpos:(0:ℝ) < S n:=by exact_mod_cast S_pos n
 have hΔpos:=aeval_Δ_pos n
 rw [F,map_mul,aeval_C,eq_ratCast,Real.log_mul hSpos.ne' hΔpos.ne']
 have hc:=energy_const_le
 have hK2:(0:ℝ)≤(K n:ℝ)^2:=by positivity
 have hcancel:(2*lambda - 12*alpha*lambda - 2*lambda^2:ℝ) +
   2*lambda*(lambda+6*alpha - 1)=0:=by ring
 have:=mul_le_mul_of_nonneg_right hc hK2
 nlinarith [mul_nonneg hK2 (le_refl (0:ℝ))]
end Zeta5
end

-- Theorem21
section
open Polynomial Filter
namespace Zeta5
theorem QKM_mem_int {n M:ℕ} (hM:40 ≤ M) (hK:200*M^2 ≤ K n) :
  ∃ q:ℤ[X],q.map (Int.castRingHom ℚ)=Q n M :=
 QKM_integral hM hK
theorem QKM_natDegree (n M:ℕ):(Q n M).natDegree=dim n :=
 natDegree_Q n M
theorem QKM_pos (n M:ℕ):0 < aeval (riemannZeta 5).re (Q n M) :=
 aeval_Q_pos n M
end Zeta5
end


-- The PNT is unnecessary here. For Q_n one only needs the growth bound
-- infinitely often. Use logarithmic means,the factorial identity for
-- von Mangoldt,and summation by parts in n at the cutoff p ≤ a*n.
section
open Real Chebyshev Filter Finset Asymptotics
open scoped Topology ArithmeticFunction.vonMangoldt
namespace Zeta5
theorem rlog:Tendsto (fun n:ℕ => log n) atTop atTop :=
 Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
theorem iocr (f:ℕ → ℝ) (n:ℕ) :
  ∑ k∈Ioc 0 n,f k = ∑ k∈range n,f (k+1):=by
 rw [show Ioc 0 n=Ico 1 (n+1) by ext; simp; omega,sum_Ico_eq_sum_range]
 simp [add_comm]
def Mean (w:ℕ → ℝ) (b:ℝ) :=
 Tendsto (fun n:ℕ => (∑ i∈Ioc 0 n,w i)/log n) atTop (𝓝 b)
theorem mean_one {w:ℕ → ℝ} {C D:ℝ}
  (h : ∀ n:ℕ,1 ≤ n → log n - C ≤ ∑ i∈Ioc 0 n,w i ∧
   ∑ i∈Ioc 0 n,w i ≤ log n+D):Mean w 1:=by
 have hl:=(tendsto_const_nhds (x:=(1:ℝ))).sub (rlog.const_div_atTop C)
 have hu:=(tendsto_const_nhds (x:=(1:ℝ))).add (rlog.const_div_atTop D)
 rw [sub_zero] at hl
 rw [add_zero] at hu
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
 ·filter_upwards [eventually_ge_atTop 2] with n hn
  have hp:=Real.log_pos (show (1:ℝ) < n by exact_mod_cast show 1 < n by omega)
  rw [← div_self hp.ne',← sub_div]
  exact div_le_div_of_nonneg_right (h n (by omega)).1 hp.le
 ·filter_upwards [eventually_ge_atTop 2] with n hn
  have hp:=Real.log_pos (show (1:ℝ) < n by exact_mod_cast show 1 < n by omega)
  rw [← div_self hp.ne',← add_div]
  exact div_le_div_of_nonneg_right (h n (by omega)).2 hp.le
theorem mean_harm:Mean (fun n => (n:ℝ)⁻¹) 1:=by
 apply mean_one (C:=0) (D:=1)
 intro n hn
 have he:(harmonic n:ℝ) = ∑ i∈Ioc 0 n,(i:ℝ)⁻¹:=by
  rw [harmonic_eq_sum_Icc,show Icc 1 n=Ioc 0 n by ext; simp; omega]
  push_cast; rfl
 rw [← he,sub_zero,add_comm (log _)]
 exact ⟨(Real.log_le_log (by positivity) (by linarith:(n:ℝ) ≤ n+1)).trans
  (by simpa using log_add_one_le_harmonic n),harmonic_le_one_add_log _⟩
open ArithmeticFunction in
theorem mean_L:Mean (fun n => ArithmeticFunction.vonMangoldt n/n) 1:=by
 apply mean_one (C:=1) (D:=Real.log 4+4)
 intro n hn
 have hn':(1:ℝ) ≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have he : ∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d*(⌊(n:ℝ)/d⌋₊:ℝ)=Real.log n.factorial:=by
  simp_rw [Nat.floor_div_natCast,Nat.floor_natCast]
  rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
  change (∑ d∈Ioc 0 n,Real.log d)=_
  rw [iocr,← Real.log_prod (fun d _ => by positivity)]
  norm_cast
  rw [Finset.prod_range_add_one_eq_factorial]
 have eh:(n:ℝ) * ∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d/d = ∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d*((n:ℝ)/d):=by
  rw [mul_sum]; ring_nf
 constructor
 ·apply le_of_mul_le_mul_left _ hn0
  rw [eh]
  apply le_trans (b:=Real.log n.factorial)
  ·have hs:=Stirling.le_log_factorial_stirling (n:=n) (by omega)
   have hπ:=Real.log_nonneg (show 1≤2*π by linarith [Real.pi_gt_three])
   linarith [Real.log_nonneg hn']
  rw [← he]
  exact sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
 ·apply le_of_mul_le_mul_left _ hn0
  rw [eh]
  calc
   _ ≤ ∑ d∈Ioc 0 n,ArithmeticFunction.vonMangoldt d*((⌊(n:ℝ)/d⌋₊:ℝ)+1) :=
    sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (by positivity)
   _=Real.log n.factorial+ψ n:=by
    simp_rw [mul_add,mul_one]
    rw [sum_add_distrib,he,Chebyshev.psi,Nat.floor_natCast]
   _ ≤ _:=by
    have hu:=Real.log_le_log (by positivity) (show (n.factorial:ℝ)≤(n:ℝ)^n by
     exact_mod_cast Nat.factorial_le_pow n)
    rw [Real.log_pow] at hu
    linarith [psi_le_const_mul_self hn0.le]
noncomputable def pw (n:ℕ):ℝ:=if n.Prime then log n/n else 0
theorem pw0 (n:ℕ):0 ≤ pw n:=by
 unfold pw
 split_ifs with h
 ·exact div_nonneg (Real.log_nonneg (by exact_mod_cast h.one_le)) (by positivity)
 exact le_rfl
theorem mean_p:Mean pw 1:=by
 have hs:=ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)
 have hr : ∀ n,ArithmeticFunction.vonMangoldt.residueClass (0:ZMod 1) n=Λ n:=by
  intro n
  exact Set.indicator_of_mem (show n∈{i:ℕ | (i:ZMod 1)=0} from Subsingleton.elim _ _) _
 simp_rw [hr] at hs
 have ht:=((hs.comp_injective (Nat.succ_injective)).hasSum.tendsto_sum_nat).div_atTop rlog
 have hm:=mean_L
 unfold Mean at *
 have h:=hm.sub ht
 rw [sub_zero] at h
 refine h.congr fun n => ?_
 rw [iocr,iocr,← sub_div,← sum_sub_distrib]
 congr 1
 apply sum_congr rfl
 intro d _
 simp [pw,Nat.succ_eq_add_one]
 split_ifs with hd
 ·simp [ArithmeticFunction.vonMangoldt_apply_prime hd]
 simp
theorem Mean.mul {w f:ℕ → ℝ} {b:ℝ}
  (hw:Mean w 1) (h0 : ∀ n,0 ≤ w n) (hf:Tendsto f atTop (𝓝 b)) :
  Mean (fun n => w n*f n) b:=by
 unfold Mean at *
 simp_rw [iocr] at hw ⊢
 have ht:Tendsto (fun n => ∑ k∈range n,w (k+1)) atTop atTop:=by
  apply tendsto_atTop_mono' atTop _ (hw.pos_mul_atTop one_pos rlog)
  filter_upwards [rlog.eventually (eventually_gt_atTop 0)] with n hn
  simp [div_mul_cancel₀ _ hn.ne']
 have hr:=(tendsto_sub_nhds_zero_iff.2 hf).comp (tendsto_add_atTop_nat 1)
 have hs:=(((isLittleO_one_iff ℝ).2 hr).mul_isBigO
  (isBigO_refl (fun n => w (n+1)) atTop))
 simp only [one_mul] at hs
 have ht':=((hs.sum_range (fun n => h0 _) ht).tendsto_div_nhds_zero.mul hw).add (hw.mul_const b)
 rw [zero_mul,one_mul,zero_add] at ht'
 refine ht'.congr' ?_
 filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
 simp only [Function.comp_apply,div_mul_div_cancel₀ hn.ne',← mul_div_right_comm,← add_div,
  sum_mul,← sum_add_distrib]
 congr 1
 exact sum_congr rfl fun i _ => by ring
def Avg (f:ℕ → ℝ) (L:ℝ):=Mean (fun n => (n:ℝ)⁻¹*f n) L
variable {f g:ℕ → ℝ} {L M:ℝ}
theorem avg_lift (hf:Tendsto f atTop (𝓝 L)):Avg f L :=
 mean_harm.mul (fun n => by positivity) hf
theorem Avg.add (hf:Avg f L) (hg:Avg g M):Avg (fun n => f n+g n) (L+M):=by
 unfold Avg Mean at *
 simp_rw [mul_add,sum_add_distrib,add_div]
 exact hf.add hg
theorem Avg.sub (hf:Avg f L) (hg:Avg g M):Avg (fun n => f n - g n) (L-M):=by
 unfold Avg Mean at *
 simp_rw [mul_sub,sum_sub_distrib,sub_div]
 exact hf.sub hg
theorem Avg.const_mul (a:ℝ) (hf:Avg f L):Avg (fun n => a*f n) (a*L):=by
 unfold Avg Mean at *
 refine (hf.const_mul a).congr fun n => ?_
 rw [← mul_div_assoc,mul_sum]
 congr 1
 exact sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem Avg.congr (hf:Avg f L) (h : ∀ n,f n=g n):Avg g L:=funext h ▸ hf
theorem Avg.freq (hf:Avg f L) (hL:L < M) : ∃ᶠ n in atTop,f n < M:=by
 by_contra h
 have he : ∀ᶠ n in atTop,M ≤ f n:=by simpa [not_frequently] using h
 have hm:Tendsto (fun n => min (f n) M) atTop (𝓝 M) :=
  tendsto_const_nhds.congr' (he.mono fun n hn => (min_eq_right hn).symm)
 have hm':=avg_lift hm
 unfold Avg Mean at hf hm'
 apply (not_le_of_gt hL)
 refine le_of_tendsto_of_tendsto' hm' hf fun n => ?_
 rcases Nat.eq_zero_or_pos n with h|h
 ·simp [h]
 apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast h))
 exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
theorem smallTail {u:ℕ → ℝ} {C:ℝ} (hu: ∀ n,0 ≤ u n∧u n ≤ C) :
  Tendsto (fun n:ℕ => u n/log n) atTop (𝓝 0):=by
 apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rlog.const_div_atTop C)
 ·filter_upwards [rlog.eventually (eventually_ge_atTop 0)] with n hn
  exact div_nonneg (hu n).1 hn
 ·filter_upwards [rlog.eventually (eventually_ge_atTop 0)] with n hn
  exact div_le_div_of_nonneg_right (hu n).2 hn
noncomputable def PJ (j:ℕ) (x:ℝ) := ∑ p∈Ioc 0 ⌊x⌋₊,pw p*(p:ℝ)^j
theorem pjone (x:ℝ):PJ 1 x=θ x:=by
 rw [PJ,Chebyshev.theta,sum_filter]
 refine sum_congr rfl fun p hp => ?_
 have h:(p:ℝ)≠0:=Nat.cast_ne_zero.mpr (mem_Ioc.mp hp).1.ne'
 simp only [pw,pow_one]
 split <;> simp [h]
theorem pjtwo (x:ℝ):PJ 2 x=splog x:=by
 rw [PJ,splog,sum_filter]
 refine sum_congr rfl fun p hp => ?_
 have h:(p:ℝ)≠0:=Nat.cast_ne_zero.mpr (mem_Ioc.mp hp).1.ne'
 simp only [pw]
 split <;> field_simp; simp
theorem pjBound (j:ℕ) (hj: 0 < j) {x:ℝ} (hx:0 ≤ x) :
  0 ≤ PJ j x∧PJ j x ≤ log 4*x^j:=by
 constructor
 ·exact sum_nonneg fun i _ => mul_nonneg (pw0 _) (by positivity)
 obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
 calc
  _ ≤ PJ 1 x*x^k:=by
   rw [PJ,PJ,sum_mul]
   refine sum_le_sum fun p hp => ?_
   rw [pow_succ',pow_one,← mul_assoc]
   exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((Nat.cast_le.mpr (mem_Ioc.mp hp).2).trans (Nat.floor_le hx)) k)
    (mul_nonneg (pw0 _) (by positivity))
  _ ≤ _:=by
   rw [pjone,pow_succ',← mul_assoc]
   exact mul_le_mul_of_nonneg_right (theta_le_log4_mul_x hx) (by positivity)
theorem telesc (j:ℕ) {a:ℝ} (ha:0 < a) (N:ℕ) :
  (∑ n∈Ioc 0 N,PJ j (a*n)*(((n:ℝ)^j)⁻¹ - (((n:ℝ)+1)^j)⁻¹)) =
   (∑ p∈Ioc 0 ⌊a*N⌋₊,pw p*((p:ℝ) / ⌈(p:ℝ)/a⌉₊)^j) -
    PJ j (a*N)/((N:ℝ)+1)^j:=by
 have he : ∀ n∈Ioc 0 N,PJ j (a*n) =
   ∑ p∈Ioc 0 ⌊a*N⌋₊,if ⌈(p:ℝ)/a⌉₊ ≤ n then pw p*(p:ℝ)^j else 0:=by
  intro n hn
  rw [← sum_filter,PJ]
  congr 1
  ext p
  have hh:=Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hn).2) ha.le)
  simp only [mem_Ioc,mem_filter,Nat.ceil_le,div_le_iff₀ ha,mul_comm (n:ℝ) a,
   ← Nat.le_floor_iff (by positivity:(0:ℝ) ≤ a*n)]
  omega
 rw [sum_congr rfl (fun (n:ℕ) hn => congrArg (fun z:ℝ => z*(((n:ℝ)^j)⁻¹ - (((n:ℝ)+1)^j)⁻¹)) (he n hn))]
 simp_rw [sum_mul,ite_mul,zero_mul]
 rw [sum_comm,PJ,sum_div,← sum_sub_distrib]
 refine sum_congr rfl fun p hp => ?_
 obtain ⟨hp0,hpN⟩ := mem_Ioc.mp hp
 set m := ⌈(p:ℝ)/a⌉₊
 have hm:0 < m:=Nat.ceil_pos.mpr (by positivity)
 have hN:m ≤ N:=by
  rw [Nat.ceil_le,div_le_iff₀ ha,mul_comm]
  exact (Nat.le_floor_iff (by positivity)).mp hpN
 rw [← sum_filter,show {n∈Ioc 0 N | m ≤ n}=Icc m N by ext; simp; omega,← mul_sum]
 have ht:=sum_Icc_sub hN (fun i:ℕ => -((i:ℝ)^j)⁻¹)
 simp only [Nat.cast_add,Nat.cast_one,neg_sub_neg] at ht
 rw [ht,div_pow,div_eq_mul_inv,div_eq_mul_inv]
 ring
theorem ceil_rat {a:ℝ} (ha:0 < a) :
  Tendsto (fun p:ℕ => (p:ℝ) / ⌈(p:ℝ)/a⌉₊) atTop (𝓝 a):=by
 have he:Tendsto (fun p:ℕ => (⌈(p:ℝ)/a⌉₊:ℝ)/p) atTop (𝓝 (a⁻¹)):=by
  have h:=(tendsto_const_nhds (x:=a⁻¹)).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  ·filter_upwards [eventually_gt_atTop 0] with p hp
   rw [le_div_iff₀ (by positivity),mul_comm,← div_eq_mul_inv]
   exact Nat.le_ceil _
  ·filter_upwards [eventually_gt_atTop 0] with p hp
   rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity),mul_comm,← div_eq_mul_inv]
   exact (Nat.ceil_lt_add_one (by positivity)).le
 simpa [inv_div] using he.inv₀ (by positivity)
theorem Mean.scale {w:ℕ → ℝ} {b a:ℝ} (hw:Mean w b) (ha:0 < a) :
  Tendsto (fun n:ℕ => (∑ d∈Ioc 0 ⌊a*n⌋₊,w d)/log n) atTop (𝓝 b):=by
 have ht:Tendsto (fun p:ℕ => a*(p:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.const_mul_atTop ha
 have hf:=tendsto_nat_floor_atTop.comp ht
 have hc:Tendsto (fun n:ℕ => (⌊a*n⌋₊:ℝ)/n) atTop (𝓝 a):=by
  have h:=(tendsto_nat_floor_div_atTop.comp ht).mul_const a
  rw [one_mul] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  field_simp
 have hl:=(((hc.log ha.ne').div_atTop rlog).add (tendsto_const_nhds (x:=(1:ℝ))))
 unfold Mean at hw
 have h:=(hw.comp hf).mul hl
 rw [zero_add,mul_one] at h
 refine h.congr' ?_
 filter_upwards [(rlog.comp hf).eventually (eventually_gt_atTop 0),rlog.eventually (eventually_gt_atTop 0),
  hf.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with n hn hm hi hj
 simp only [Function.comp_apply] at *
 rw [Real.log_div (by positivity) (by positivity)]
 field_simp
 ring
theorem mean_delta (j:ℕ) (hj:0 < j) {a:ℝ} (ha:0 < a) :
  Mean (fun n => PJ j (a*n)*(((n:ℝ)^j)⁻¹-(((n:ℝ)+1)^j)⁻¹)) (a^j):=by
 have ht:=(mean_p.mul pw0 ((ceil_rat ha).pow j)).scale ha
 have hb : ∀ n:ℕ,0 ≤ PJ j (a*n)/((n:ℝ)+1)^j ∧
   PJ j (a*n)/((n:ℝ)+1)^j ≤ log 4*a^j:=by
  intro n
  have hp:=pjBound j hj (by positivity:0 ≤ a*n)
  refine ⟨div_nonneg hp.1 (by positivity),(div_le_iff₀ (by positivity)).2 (hp.2.trans ?_)⟩
  rw [mul_pow,← mul_assoc]
  have hl:=Real.log_nonneg (show (1:ℝ)≤4 by norm_num)
  gcongr; linarith
 have h:=ht.sub (smallTail hb)
 rw [sub_zero] at h
 exact h.congr fun n => by rw [telesc j ha,sub_div]
theorem bound_mul_zero {u v:ℕ → ℝ} {C:ℝ} (hu: ∀ n,0 ≤ u n∧u n ≤ C)
  (hv:Tendsto v atTop (𝓝 0)):Tendsto (fun n => u n*v n) atTop (𝓝 0):=by
 have h:=hv.abs.const_mul C
 simp only [abs_zero,mul_zero] at h
 apply squeeze_zero_norm' _ h
 exact Eventually.of_forall fun i => by
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hu i).1]
  exact mul_le_mul_of_nonneg_right (hu i).2 (abs_nonneg _)
theorem pjAvg (j:ℕ) (hj:0 < j) {a:ℝ} (ha:0 < a)
  (hd:Tendsto (fun n:ℕ => (n:ℝ)*(1-((n:ℝ)/(n+1))^j)) atTop (𝓝 (j:ℝ))) :
  Avg (fun n => PJ j (a*n)/(n:ℝ)^j) (a^j/j):=by
 let u (n:ℕ):=PJ j (a*n)/(n:ℝ)^j
 let v (n:ℕ):=(n:ℝ)*(1-((n:ℝ)/(n+1))^j)
 have hu : ∀ n,0 ≤ u n∧u n ≤ log 4*a^j:=by
  intro n
  have hp:=pjBound j hj (by positivity:0 ≤ a*n)
  refine ⟨div_nonneg hp.1 (by positivity),?_⟩
  rcases Nat.eq_zero_or_pos n with h|h
  ·simp [u,h,zero_pow hj.ne']; positivity
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_assoc,← mul_pow]
  exact hp.2
 have he:Avg (fun n => u n*v n) (a^j):=by
  unfold Avg Mean
  refine (mean_delta j hj ha).congr fun N => ?_
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have:0 < n:=(mem_Ioc.mp hn).1
  dsimp [u,v]
  rw [div_pow]
  field_simp
 have herr:=avg_lift (bound_mul_zero hu (tendsto_sub_nhds_zero_iff.2 hd))
 have hm:=(he.sub herr).const_mul (j:ℝ)⁻¹
 rw [sub_zero,inv_mul_eq_div] at hm
 refine hm.congr fun n => ?_
 change (j:ℝ)⁻¹*(u n*v n-u n*(v n-j))=u n
 field_simp; ring
theorem avgPJ (j:ℕ) (hj:0 < j) {c:ℝ} (hc:0 < c)
  (hd:Tendsto (fun n:ℕ => (n:ℝ)*(1-((n:ℝ)/(n+1))^j)) atTop (𝓝 (j:ℝ))) :
  Avg (fun n => PJ j (c*K n)/(K n:ℝ)^j) (c^j/j):=by
 have h:=(pjAvg j hj (show 0 < c*40 by positivity) hd).const_mul ((40:ℝ)^j)⁻¹
 rw [mul_pow,mul_comm (c^j),← mul_div_assoc,inv_mul_cancel_left₀ (by positivity)] at h
 refine h.congr fun n => ?_
 rw [K_real,mul_assoc,mul_pow,div_mul_eq_div_div,inv_mul_eq_div]
 ring
theorem tendsto_theta_K {c:ℝ} (hc:0 < c) :
  Avg (fun n => θ (c*K n)/K n) c:=by
 have h:Tendsto (fun n:ℕ => (n:ℝ)*(1-((n:ℝ)/(n+1))^1)) atTop (𝓝 ((1:ℕ):ℝ)):=by
  norm_num
  have hh:=(tendsto_const_nhds (x:=(1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hh
  refine hh.congr fun n => ?_
  field_simp; ring
 simpa only [pjone,pow_one,Nat.cast_one,div_one] using avgPJ 1 one_pos hc h
theorem tendsto_splog_K {c:ℝ} (hc:0 < c) :
  Avg (fun n => splog (c*K n)/(K n:ℝ)^2) (c^2/2):=by
 have ht:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
 have h:Tendsto (fun n:ℕ => (n:ℝ)*(1-((n:ℝ)/(n+1))^2)) atTop (𝓝 ((2:ℕ):ℝ)):=by
  have hh:=((tendsto_const_nhds (x:=(2:ℝ))).sub (ht.const_mul 3)).add (ht.pow 2)
  norm_num at hh ⊢
  refine hh.congr fun n => ?_
  field_simp; ring
 simpa only [pjtwo,Nat.cast_ofNat] using avgPJ 2 (by decide) hc h
theorem tendsto_psi_K {c:ℝ} (hc:0 < c):Avg (fun n => ψ (c*K n)/K n) c:=by
 obtain ⟨C,hC⟩ := psi_sub_theta_le_mul_sqrt
 have ht:=(tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_K)).const_mul (C*√c)
 rw [mul_zero] at ht
 have he:Tendsto (fun n => (ψ (c*K n) - θ (c*K n))/K n) atTop (𝓝 0):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  ·exact Eventually.of_forall fun n => div_nonneg (sub_nonneg.mpr (theta_le_psi _)) (by positivity)
  filter_upwards [tendsto_K.eventually (eventually_gt_atTop 0)] with n hn
  apply (div_le_div_of_nonneg_right (hC (c*K n)) hn.le).trans
  rw [Real.sqrt_mul hc.le]
  simp only [Function.comp_apply]
  rw [← div_eq_mul_inv,← mul_assoc]
  field_simp
  rw [Real.sq_sqrt hn.le]
 have hh:=(avg_lift he).add (tendsto_theta_K hc)
 rw [zero_add] at hh
 exact hh.congr fun n => by rw [sub_div,sub_add_cancel]
theorem avgthetaSq {c:ℝ} (hc:0 < c) :
  Avg (fun n => θ (c*K n)/K n*(K n:ℝ)⁻¹) 0:=by
 apply avg_lift
 refine bound_mul_zero (C:=log 4*c) ?_ (tendsto_inv_atTop_zero.comp tendsto_K)
 intro n
 constructor
 ·exact div_nonneg (Chebyshev.theta_nonneg _) (by positivity)
 rcases Nat.eq_zero_or_pos (K n) with h|h
 ·simp [h]; positivity
 rw [div_le_iff₀ (by positivity),mul_assoc]
 exact theta_le_log4_mul_x (by positivity)
theorem tendsto_psum_affine {l r:ℚ} (hl:20/37 ≤ l) (hlr:l < r) (A B:ℝ) :
  Avg (fun n => psum n l r (fun p => (A*K n+B*p)*log p)/(K n:ℝ)^2)
   (A*(1/l - 1/r)+B/2*(1/l^2 - 1/r^2)):=by
 have hl0:0 < l:=lt_of_lt_of_le (by norm_num) hl
 have hr0:0 < r:=hl0.trans hlr
 have hl0':(0:ℝ) < l:=by exact_mod_cast hl0
 have hr0':(0:ℝ) < r:=by exact_mod_cast hr0
 have hsum : ∀ n:ℕ, ∀ y:ℝ,0 ≤ y → y≤2*dim n →
   (∑ p∈Ps n,if (p:ℝ) ≤ y then (A*K n+B*p)*log p else 0) =
    A*K n*θ y+B*splog y:=by
  intro n y hy0 hy
  rw [Chebyshev.theta,splog,sum_primes_le_eq hy0 hy,sum_primes_le_eq hy0 hy,mul_sum,
   mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs <;> ring
 have hform : ∀ n:ℕ,psum n l r (fun p => (A*K n+B*p)*log p)/(K n:ℝ)^2 =
   A*(θ ((1/l)*K n)/K n - θ ((1/r)*K n)/K n) +
    B*(splog ((1/l)*K n)/(K n:ℝ)^2 - splog ((1/r)*K n)/(K n:ℝ)^2):=by
  intro n
  have e1:(1/(l:ℝ))*K n=K n/l:=by ring
  have e2:(1/(r:ℝ))*K n=K n/r:=by ring
  rw [psum_eq_sub hl0 hlr,hsum n _ (by positivity) (K_div_le hl),
   hsum n _ (by positivity) (K_div_le (hl.trans hlr.le)),e1,e2]
  rcases Nat.eq_zero_or_pos n with h | h
  ·subst h; simp [K]
  ·have:(K n:ℝ)≠0:=by rw [K_real]; positivity
   field_simp
   ring
 have t1:=tendsto_theta_K (c:=1/(l:ℝ)) (by positivity)
 have t2:=tendsto_theta_K (c:=1/(r:ℝ)) (by positivity)
 have t3:=tendsto_splog_K (c:=1/(l:ℝ)) (by positivity)
 have t4:=tendsto_splog_K (c:=1/(r:ℝ)) (by positivity)
 have key:=((t1.sub t2).const_mul A).add ((t3.sub t4).const_mul B)
 have e:A*(1/(l:ℝ) - 1/r)+B/2*(1/(l:ℝ)^2 - 1/(r:ℝ)^2) =
   A*(1/l - 1/r)+B*((1/(l:ℝ))^2/2 - (1/(r:ℝ))^2/2):=by ring
 rw [e]
 exact key.congr fun n => (hform n).symm
theorem natCast_eq_of_div_eq {k p:ℕ} {l:ℚ} (hl:0 < l) (h:(k:ℚ)/p=l) :
  (p:ℚ)=(k:ℚ)/l:=by
 have hk:(k:ℚ)≠0:=by
  intro h'; rw [h',zero_div] at h; exact hl.ne' h.symm
 have hp:(p:ℚ)≠0:=by
  intro h'; rw [h',div_zero] at h; exact hl.ne' h.symm
 rw [← h]; field_simp
theorem tendsto_point {l:ℚ} (hl:0 < l) (c:ℝ) :
  Tendsto (fun n => (∑ p∈Ps n,if (K n:ℚ)/p=l then c*p*log p else 0) /
   (K n:ℝ)^2) atTop (𝓝 0):=by
 have hl':(0:ℝ) < l:=by exact_mod_cast hl
 set t:ℕ → ℝ:=fun n => c*((K n:ℝ)/l)*log ((K n:ℝ)/l)
 have hsum : ∀ n,(∑ p∈Ps n,if (K n:ℚ)/p=l then c*p*log p else 0) =
   #((Ps n).filter fun p:ℕ => (K n:ℚ)/p=l)*t n:=by
  intro n
  rw [← sum_filter,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp,hpl⟩ := mem_filter.1 hp
  have:(p:ℝ)=(K n:ℝ)/l:=by
   have h1:(p:ℚ)=(K n:ℚ)/l:=natCast_eq_of_div_eq hl hpl
   have:=congrArg (fun q:ℚ => (q:ℝ)) h1
   push_cast at this
   exact this
  simp only [t,this]
 have hcard : ∀ n, #((Ps n).filter fun p:ℕ => (K n:ℚ)/p=l)≤1:=by
  intro n
  refine card_le_one.2 fun p hp q hq => ?_
  obtain ⟨hp,hpl⟩ := mem_filter.1 hp
  obtain ⟨hq,hql⟩ := mem_filter.1 hq
  exact_mod_cast (natCast_eq_of_div_eq hl hpl).trans (natCast_eq_of_div_eq hl hql).symm
 have hlog:Tendsto (fun x:ℝ => log x/x) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero
 have ht:Tendsto (fun n => t n/(K n:ℝ)^2) atTop (𝓝 0):=by
  have h1:=(hlog.comp ((tendsto_K).atTop_div_const hl')).const_mul (c/(l:ℝ)^2)
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have:(K n:ℝ)≠0:=by rw [K_real]; positivity
  simp only [t,Function.comp_apply]
  field_simp
 refine squeeze_zero_norm' ?_ (by simpa using ht.norm)
 filter_upwards with n
 rw [hsum,Real.norm_eq_abs,abs_div,abs_mul,
  abs_of_nonneg (by positivity:(0:ℝ)≤(K n:ℝ)^2)]
 have h1 : |(#((Ps n).filter fun p:ℕ => (K n:ℚ)/p=l):ℝ)| ≤ 1:=by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast hcard n
 gcongr
 calc
  |(#((Ps n).filter fun p:ℕ => (K n:ℚ)/p=l):ℝ)| * |t n| ≤ 1 * |t n| := by gcongr
  _ = |t n| := one_mul _
theorem tendsto_psum_run (e:Ex) {l:ℚ} (hl:20/37 ≤ l) {bs:List ℚ}
  {ps:List (ℚ × ℚ × (ℚ × ℚ))} (h:e.run l bs=some ps) :
  Avg (fun n => psum n l (bs.getLastD l)
    (fun p => p*(e.eval ((K n:ℚ)/p):ℝ)*log p)/(K n:ℝ)^2)
   (((ps.map fun q => Ex.pieceInt q.1 q.2.1 q.2.2).sum:ℚ):ℝ):=by
 induction bs generalizing l ps with
 | nil =>
  rw [Ex.run_nil,Option.some.injEq] at h
  subst h
  simp [psum_self,Avg,Mean]
 | cons r bs ih =>
  obtain ⟨f,ps',hlr,hf,hps',rfl⟩ := Ex.run_cons_eq_some.1 h
  have hl0:0 < l:=lt_of_lt_of_le (by norm_num) hl
  have hr:20/37 ≤ r:=hl.trans hlr.le
  have hlast:r ≤ bs.getLastD r:=Ex.le_getLastD_of_run e r bs ps' hps'
  rw [List.getLastD_cons]
  set c:ℝ:=((e.eval l - Ex.at' f l:ℚ):ℝ)
  have hpiece : ∀ n,psum n l r (fun p => p*(e.eval ((K n:ℚ)/p):ℝ)*log p) =
    psum n l r (fun p => ((f.1:ℝ)*K n+(f.2:ℝ)*p)*log p) +
     ∑ p∈Ps n,if (K n:ℚ)/p=l then c*p*log p else 0:=by
   intro n
   rw [psum,psum,← sum_add_distrib]
   refine sum_congr rfl fun p hp => ?_
   have hp0:(0:ℝ) < p:=by exact_mod_cast (mem_Ps.1 hp).2.pos
   by_cases h1:l≤(K n:ℚ)/p∧(K n:ℚ)/p < r
   ·rw [if_pos h1,if_pos h1]
    rcases eq_or_lt_of_le h1.1 with h2 | h2
    ·rw [if_pos h2.symm,← h2]
     have hK:(K n:ℝ)=(l:ℝ)*p:=by
      have hpq:(p:ℚ)≠0:=Nat.cast_ne_zero.2 (mem_Ps.1 hp).2.ne_zero
      have:(K n:ℚ)=l*p:=by rw [h2]; field_simp
      exact_mod_cast this
     simp only [c,Ex.at']
     push_cast
     rw [hK]
     ring
    ·rw [if_neg h2.ne',add_zero,Ex.aff_sound h2 h1.2 e f hf]
     simp only [Ex.at']
     push_cast
     field_simp
   ·rw [if_neg h1,if_neg h1,zero_add,if_neg]
    intro h2
    exact h1 ⟨h2.symm.le,h2 ▸ hlr⟩
  have e1 : ∀ n,psum n l (bs.getLastD r)
    (fun p => p*(e.eval ((K n:ℚ)/p):ℝ)*log p)/(K n:ℝ)^2 =
    psum n l r (fun p => ((f.1:ℝ)*K n+(f.2:ℝ)*p)*log p)/(K n:ℝ)^2 +
     (∑ p∈Ps n,if (K n:ℚ)/p=l then c*p*log p else 0)/(K n:ℝ)^2 +
     psum n r (bs.getLastD r) (fun p => p*(e.eval ((K n:ℚ)/p):ℝ)*log p) /
      (K n:ℝ)^2:=by
   intro n
   rw [psum_add hlr.le hlast,hpiece]
   ring
  have key:=((tendsto_psum_affine hl hlr (f.1:ℝ) (f.2:ℝ)).add
   (avg_lift (tendsto_point hl0 c))).add (ih hr hps')
  refine Avg.congr ?_ (fun n => (e1 n).symm)
  convert key using 1
  simp only [List.map_cons,List.sum_cons,Rat.cast_add,Ex.pieceInt]
  push_cast
  ring
end Zeta5
end
section
open Filter Finset Real Chebyshev
open scoped Topology
namespace Zeta5
theorem normFactor_growth {ε:ℝ} (hε:0 < ε) :
  ∃ᶠ n:ℕ in atTop,Real.log (normFactor n 200)≤((AM 200:ℝ)+ε)*(K n:ℝ)^2:=by
 obtain ⟨ps,hrun,hps⟩ := Ex.run_of_chunksOK eR _ _ rChunks_ok
 set V:ℚ:=(ps.map fun q => Ex.pieceInt q.1 q.2.1 q.2.2).sum
 have hV:(V:ℝ)+6*(37/40)/200 ≤ AM 200:=by
  have:=rBounds_sum
  have h:V+6*lambda/200 ≤ AM 200:=by linarith
  have h':((V+6*lambda/200:ℚ):ℝ)≤(AM 200:ℚ):=by exact_mod_cast h
  simpa [lambda] using h'
 have hR:=tendsto_psum_run eR le_rfl hrun
 rw [show (rChunks.map Prod.fst).flatten.getLastD (20/37)=200 from rPoints_last] at hR
 have hdim : ∀ n,(dim n:ℝ)=37/40*K n:=fun n => by simp only [K,dim]; push_cast; ring
 have hKinv:Tendsto (fun n => (K n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_K
 have T1:=(((tendsto_theta_K (c:=1/200) (by norm_num)).add
  ((tendsto_psi_K (c:=5) (by norm_num)).sub (tendsto_theta_K (c:=5) (by norm_num)))).const_mul
   (6*(37/40:ℝ)))
 have T3:=avg_lift (hKinv.const_mul (37/40*(25*Real.log 24)))
 have T5:=(avgthetaSq (c:=37/20) (by norm_num)).const_mul
  (1000*201^2:ℝ)
 have hsum:=((T1.add T3).add hR).add T5
 simp only [mul_zero,add_zero,sub_self] at hsum
 have hlim:6*(37/40)*(1/200:ℝ)+(V:ℝ) < AM 200+ε:=by linarith
 refine ((hsum.freq hlim).and_eventually (eventually_ge_atTop 200000)).mono ?_
 rintro n ⟨hn,hn0⟩
 have hK:200*200^2 ≤ K n:=by simp only [K]; omega
 have hK0:(0:ℝ) < K n:=by simp only [K]; push_cast; positivity
 rw [log_normFactor]
 have hsplit : ∑ p∈Ps n, -(Lexp p n 200:ℝ)*Real.log p =
   ∑ p∈Ps n,(if p*200 ≤ K n then -(Lexp p n 200:ℝ)*Real.log p else 0) +
    ∑ p∈Ps n,(if p*200 ≤ K n then 0 else -(Lexp p n 200:ℝ)*Real.log p):=by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => by split_ifs <;> ring
 rw [hsplit]
 have hs:=small_primes_le n
 have hl:=large_primes_le n hK
 have e1:θ ((K n:ℝ)/200)=θ (1/200*K n):=by ring_nf
 rw [e1,hdim n] at hs
 have key : ∑ p∈Ps n,(if p*200 ≤ K n then -(Lexp p n 200:ℝ)*Real.log p else 0) +
   ∑ p∈Ps n,(if p*200 ≤ K n then 0 else -(Lexp p n 200:ℝ)*Real.log p) ≤
   (6*(37/40)*(θ (1/200*K n)/K n+(ψ (5*K n)/K n - θ (5*K n)/K n)) +
    37/40*(25*Real.log 24)*(K n:ℝ)⁻¹ +
    psum n (20/37) 200 (fun p => p*(eR.eval ((K n:ℚ)/p):ℝ)*Real.log p) /
     (K n:ℝ)^2 +
    1000*201^2*(θ (37/20*K n)/K n*(K n:ℝ)⁻¹))*(K n:ℝ)^2:=by
  have e2:(6*(37/40)*(θ (1/200*K n)/K n+(ψ (5*K n)/K n - θ (5*K n)/K n)) +
    37/40*(25*Real.log 24)*(K n:ℝ)⁻¹ +
    psum n (20/37) 200 (fun p => p*(eR.eval ((K n:ℚ)/p):ℝ)*Real.log p) /
     (K n:ℝ)^2 +
    1000*201^2*(θ (37/20*K n)/K n*(K n:ℝ)⁻¹))*(K n:ℝ)^2 =
    6*(37/40*K n)*(θ (1/200*K n)+ψ (5*K n) - θ (5*K n)) +
     37/40*K n*(25*Real.log 24) +
     psum n (20/37) 200 (fun p => p*(eR.eval ((K n:ℚ)/p):ℝ)*Real.log p) +
     1000*201^2*θ (37/20*K n):=by
   field_simp
   ring
  rw [e2]
  simp only [Rx] at hl
  linarith
 refine key.trans (mul_le_mul_of_nonneg_right hn.le (by positivity))
end Zeta5
end
section
open Polynomial Filter
namespace Zeta5
theorem QKM_decay :
  ∃ᶠ n:ℕ in atTop,
   aeval (riemannZeta 5).re (Q n 200) < Real.exp (-(139/5:ℝ)*(n:ℝ)^2):=by
 set δ:ℝ := -1600*((AM 200:ℝ)+Ubar) - 139/5 with hδ
 have hδpos:0 < δ:=by
  have h:((139/5:ℚ):ℝ)<((-1600*(AM 200+Ubar):ℚ):ℝ) :=
   Rat.cast_lt.2 margin_72_pos
  push_cast at h
  linarith
 have hε:0 < δ/6400:=by positivity
 refine ((normFactor_growth hε).and_eventually ((realBound hε).and (eventually_ge_atTop 1))).mono ?_
 rintro n ⟨hm,hF,hn⟩
 have hmpos:(0:ℝ) < normFactor n 200:=by exact_mod_cast normFactor_pos n 200
 have hQ:aeval (riemannZeta 5).re (Q n 200) =
   normFactor n 200*aeval (riemannZeta 5).re (F n):=by
  rw [Q,map_mul,aeval_C,eq_ratCast]
 have hFpos:0 < aeval (riemannZeta 5).re (F n):=by
  have h:=aeval_Q_pos n 200
  rw [hQ] at h
  exact pos_of_mul_pos_right h hmpos.le
 rw [← Real.exp_log (QKM_pos n 200),Real.exp_lt_exp,hQ,
  Real.log_mul hmpos.ne' hFpos.ne']
 have hK:(K n:ℝ)=40*n:=by simp [K]
 rw [hK] at hm hF
 have hn1:(1:ℝ) ≤ n:=by exact_mod_cast hn
 have hU:(Ubar:ℝ) = -((139/5+δ)/1600) - AM 200:=by rw [hδ]; ring
 rw [hU] at hF
 have key:((AM 200:ℝ)+δ/6400)*(40*n)^2 +
   (-((139/5+δ)/1600) - AM 200+δ/6400)*(40*n)^2 =
   -(139/5)*(n:ℝ)^2 - δ/2*(n:ℝ)^2:=by ring
 have hpos:0 < δ/2*(n:ℝ)^2:=by positivity
 linarith
end Zeta5
end
section
open Polynomial Filter
namespace Zeta5
theorem irrational_of_smallIntPolys (x:ℝ)
  (h : ∃ᶠ n:ℕ in atTop, ∃ Q:ℤ[X],Q.natDegree≤37*n ∧
   0 < aeval x Q∧aeval x Q < Real.exp (-(139/5:ℝ)*(n:ℝ)^2)) :
  Irrational x:=by
 rintro ⟨q,rfl⟩
 obtain ⟨n,hn,Q,hQdeg,hQpos,hQlt⟩ := ((eventually_ge_atTop (2*q.den)).and_frequently h).exists
 have hdpos:(0:ℝ) < q.den:=by exact_mod_cast q.den_pos
 have hd1:(1:ℝ) ≤ q.den:=by exact_mod_cast q.den_pos
 set m:ℤ:=(Q.scaleRoots (q.den:ℤ)).eval q.num with hm
 have key:(m:ℝ)=(q.den:ℝ)^Q.natDegree*aeval (q:ℝ) Q:=by
  have h1:(q.num:ℝ)=(q.den:ℝ)*(q:ℝ):=by
   rw [Rat.cast_def]; field_simp
  have h2:=scaleRoots_eval₂_mul (p:=Q) (Int.castRingHom ℝ) (q:ℝ) (q.den:ℤ)
  have h3:=eval₂_at_apply (p:=Q.scaleRoots (q.den:ℤ)) (Int.castRingHom ℝ) q.num
  simp only [eq_intCast,Int.cast_natCast] at h2 h3
  rw [hm,aeval_def,algebraMap_int_eq,← h3,h1,h2]
 have hm_one:(1:ℝ) ≤ m:=by
  have h0:(0:ℝ) < m:=by rw [key]; exact mul_pos (pow_pos hdpos _) hQpos
  have h0':(0:ℤ) < m:=by exact_mod_cast h0
  have h1':(1:ℤ) ≤ m:=by omega
  exact_mod_cast h1'
 have hpow:(q.den:ℝ)^Q.natDegree ≤ Real.exp (37*n*((q.den:ℝ) - 1)):=by
  calc
   (q.den:ℝ)^Q.natDegree≤(q.den:ℝ)^(37*n):=pow_le_pow_right₀ hd1 hQdeg
   _≤(Real.exp ((q.den:ℝ) - 1))^(37*n):=by
     apply pow_le_pow_left₀ hdpos.le
     linarith [Real.add_one_le_exp ((q.den:ℝ) - 1)]
   _=Real.exp (37*n*((q.den:ℝ) - 1)):=by
     rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
 have hlt:Real.exp (37*n*((q.den:ℝ) - 1)) *
   Real.exp (-(139/5:ℝ)*(n:ℝ)^2)<1:=by
  rw [← Real.exp_add,Real.exp_lt_one_iff]
  have h2d:2*(q.den:ℝ) ≤ n:=by exact_mod_cast hn
  have hn0:(0:ℝ) < n:=by linarith
  nlinarith [mul_le_mul_of_nonneg_left h2d hn0.le]
 have:(1:ℝ)<1:=by
  calc
   (1:ℝ) ≤ m:=hm_one
   _=(q.den:ℝ)^Q.natDegree*aeval (q:ℝ) Q:=key
   _ ≤ Real.exp (37*n*((q.den:ℝ) - 1))*aeval (q:ℝ) Q :=
     mul_le_mul_of_nonneg_right hpow hQpos.le
   _ < Real.exp (37*n*((q.den:ℝ) - 1))*Real.exp (-(139/5:ℝ)*(n:ℝ)^2) :=
     mul_lt_mul_of_pos_left hQlt (Real.exp_pos _)
   _<1:=hlt
 exact lt_irrefl _ this
theorem exists_smallIntPolys_zeta5 :
  ∃ᶠ n:ℕ in atTop, ∃ Q:ℤ[X],Q.natDegree≤37*n ∧
   0 < aeval (riemannZeta 5).re Q ∧
    aeval (riemannZeta 5).re Q < Real.exp (-(139/5:ℝ)*(n:ℝ)^2):=by
 refine (QKM_decay.and_eventually (eventually_ge_atTop 200000)).mono ?_
 rintro n ⟨hdecay,hn⟩
 obtain ⟨q,hq⟩ := QKM_mem_int (n:=n) (M:=200) (by norm_num) (by simp only [K]; omega)
 have hval:aeval (riemannZeta 5).re q=aeval (riemannZeta 5).re (Q n 200):=by
  rw [← hq,← algebraMap_int_eq,aeval_map_algebraMap]
 refine ⟨q, ?_,hval ▸ QKM_pos n 200,hval ▸ hdecay⟩
 have hdeg:=QKM_natDegree n 200
 rw [← hq,natDegree_map_eq_of_injective (RingHom.injective_int _)] at hdeg
 simp [hdeg,dim]
end Zeta5
theorem irrational_zeta_five:Irrational (riemannZeta 5).re :=
 Zeta5.irrational_of_smallIntPolys _ Zeta5.exists_smallIntPolys_zeta5
end
theorem OMA.solution:type_of% @OMA.S_wpc_zeta_5_irrational.main:=by
 have h:=irrational_zeta_five
 rw [Zeta5.riemannZeta_five_re,Zeta5.summable_one_div_pow_five.tsum_eq_zero_add] at h
 simpa using h
