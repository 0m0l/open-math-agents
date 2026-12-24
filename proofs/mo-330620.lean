import OMAStatements.S_mo_330620
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
-- The exponential tilt approach is
-- suggested by Veronica Phan in https://mathoverflow.net/a/515713 .
-- The preliminary Gaussian polynomial lemmas and arithmetic reductions use
-- @mwiederrecht's reduction mo-330620.R1 via the LeftToSolve wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-330620.R1.lean
noncomputable section
open OMA.S_mo_330620 renaming gaussianBinomial→gb
private lemma mulL {a b c:ℝ} (h:a≤b) (hc:0≤c):c*a≤c*b:=
 mul_le_mul_of_nonneg_left h hc
private lemma mulR {a b c:ℝ} (h:a≤b) (hc:0≤c):a*c≤b*c:=
 mul_le_mul_of_nonneg_right h hc
namespace QDom
open OMA.S_mo_330620
def H1:Prop:=
 ∀(a b j k:ℕ),1≤a→2*a≤b→2≤j→j≤3→
   j<k→k<2*j→Nat.Coprime j k→
   let shift:=a*(b-a)*j*(k-j)*k/2
   ∀i:ℕ,shift< i→2*i≤j*k^2*a*(b-a)→
     (Polynomial.X^shift*gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i
lemma coeff_X_pow_mul_eq (p:Polynomial ℕ) (s i:ℕ):
   (Polynomial.X^s*p).coeff i=if s≤ i then p.coeff (i-s) else 0:=by
 rw[Polynomial.coeff_mul]
 by_cases h:s≤ i
 · rw[if_pos h,Finset.sum_eq_single (s,i-s)]
   · simp[Polynomial.coeff_X_pow]
   · intro x hx hne
     by_cases hxs:x.1=s
     · exfalso
       apply hne
       have hsum:x.1+x.2=i:=Finset.mem_antidiagonal.mp hx
       ext
       · exact hxs
       · omega
     · simp[Polynomial.coeff_X_pow,hxs]
   · intro hmem
     exfalso
     apply hmem
     rw[Finset.mem_antidiagonal]
     omega
 · rw[if_neg h,Finset.sum_eq_zero]
   intro x hx
   have hsum:x.1+x.2=i:=Finset.mem_antidiagonal.mp hx
   have hne:x.1≠s:=by omega
   simp[Polynomial.coeff_X_pow,hne]
lemma coeff_le_add {p₁ q₁ p₂ q₂:Polynomial ℕ}
   (h₁:∀i,p₁.coeff i≤q₁.coeff i) (h₂:∀i,p₂.coeff i≤q₂.coeff i):
   ∀i,(p₁+p₂).coeff i≤(q₁+q₂).coeff i:=by
 intro i
 simp only[Polynomial.coeff_add]
 exact Nat.add_le_add (h₁ i) (h₂ i)
lemma coeff_le_mul {p₁ q₁ p₂ q₂:Polynomial ℕ}
   (h₁:∀i,p₁.coeff i≤q₁.coeff i) (h₂:∀i,p₂.coeff i≤q₂.coeff i):
   ∀i,(p₁*p₂).coeff i≤(q₁*q₂).coeff i:=by
 intro i
 simp only[Polynomial.coeff_mul]
 exact Finset.sum_le_sum fun x _=>Nat.mul_le_mul (h₁ x.1) (h₂ x.2)
lemma coeff_le_pow {p q:Polynomial ℕ} (h:∀i,p.coeff i≤q.coeff i) (m:ℕ):
   ∀i,(p^m).coeff i≤(q^m).coeff i:=by
 induction m with
 | zero=> intro i; simp
 | succ m ih=>
   intro i
   rw[pow_succ,pow_succ]
   exact coeff_le_mul ih h i
lemma gb_zero_right (n:ℕ):gb n 0=1:=by
 cases n<;>rfl
lemma gb_gt (n r:ℕ) (h:n<r):gb n r=0:=by
 induction n generalizing r with
 | zero=>
   cases r with
   | zero=>omega
   | succ r=>rfl
 | succ n ih=>
   cases r with
   | zero=>omega
   | succ r=>
     simp only[gb]
     rw[ih r (by omega),ih (r+1) (by omega)]
     simp
lemma gb_self (n:ℕ):gb n n=1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   simp only[gb]
   rw[ih,gb_gt n (n+1) (by omega)]
   simp
lemma gb_succ_succ_dual (n r:ℕ) (hr:r≤n):
   gb (n+1) (r+1)=
     Polynomial.X^(n-r)*gb n r+gb n (r+1):=by
 induction n generalizing r with
 | zero=>
   have hr0:r=0:=by omega
   subst hr0
   simp[gb]
 | succ n ih=>
   cases r with
   | zero=>
     have h1:gb (n+2) 1=
         gb (n+1) 0+Polynomial.X^1*gb (n+1) 1:=rfl
     have h2:gb (n+1) 1=
         Polynomial.X^n*gb n 0+gb n 1:=ih 0 (Nat.zero_le n)
     have h3:gb (n+1) 1=
         gb n 0+Polynomial.X^1*gb n 1:=rfl
     conv_lhs=>rw[h1,h2]
     conv_rhs=>rw[h3]
     simp only[gb_zero_right,Nat.sub_zero]
     ring
   | succ r=>
     by_cases htop:r+1=n+1
     · have hrn:r=n:=by omega
       subst r
       rw[gb_self,gb_self,gb_gt (n+1) (n+2) (by omega)]
       simp
     · have hrle:r+1≤n:=by omega
       have hdef:gb (n+2) (r+2)=
           gb (n+1) (r+1)+
             Polynomial.X^(r+2)*gb (n+1) (r+2):=rfl
       have hd1:gb (n+1) (r+1)=
           Polynomial.X^(n-r)*gb n r+gb n (r+1):=
         ih r (by omega)
       have hd2:gb (n+1) (r+2)=
           Polynomial.X^(n-(r+1))*gb n (r+1)+
             gb n (r+2):=
         ih (r+1) hrle
       have hdef1:gb (n+1) (r+1)=
           gb n r+Polynomial.X^(r+1)*gb n (r+1):=rfl
       have hdef2:gb (n+1) (r+2)=
           gb n (r+1)+Polynomial.X^(r+2)*gb n (r+2):=rfl
       have hsub:n+1-(r+1)=n-r:=by omega
       have hexp1:(r+2)+(n-(r+1))=n+1:=by omega
       have hexp2:(n-r)+(r+1)=n+1:=by omega
       rw[hdef,hsub]
       conv_lhs=>rw[hd1,hd2]
       conv_rhs=>rw[hdef1,hdef2]
       simp only[mul_add,←mul_assoc,←pow_add,hexp1,hexp2]
       ring
lemma gb_symm (n r:ℕ) (hr:r≤n):
   gb n (n-r)=gb n r:=by
 induction n generalizing r with
 | zero=>
   have hr0:r=0:=by omega
   subst hr0
   rfl
 | succ n ih=>
   by_cases hr0:r=0
   · subst hr0; simp[gb_zero_right,gb_self]
   · by_cases hrtop:r=n+1
     · subst hrtop; simp[gb_zero_right,gb_self]
     · obtain ⟨r',rfl⟩:=Nat.exists_eq_succ_of_ne_zero hr0
       have hr'lt:r'<n:=by omega
       have hk:n+1-(r'+1)=(n-r'-1)+1:=by omega
       rw[hk,gb_succ_succ_dual n (n-r'-1) (by omega)]
       have h1:n-(n-r'-1)=r'+1:=by omega
       have h2:n-r'-1=n-(r'+1):=by omega
       have h3:n-(r'+1)+1=n-r':=by omega
       rw[h1,h2,h3,ih (r'+1) (by omega),ih r' (by omega)]
       simp only[gb,add_comm]
lemma gb_coeff_eq_zero_of_gt (n r i:ℕ) (hr:r≤n) (hi:r*(n-r)< i):
   (gb n r).coeff i=0:=by
 induction n generalizing r i with
 | zero=>
   have hr0:r=0:=by omega
   subst hr0
   have hi0:i≠0:=by omega
   simp[gb,Polynomial.coeff_one,hi0]
 | succ n ih=>
   cases r with
   | zero=>
     have hi0:i≠0:=by omega
     simp[gb_zero_right,Polynomial.coeff_one,hi0]
   | succ r=>
     by_cases htop:r=n
     · subst htop
       rw[gb_self]
       have hi0:i≠0:=by omega
       simp[Polynomial.coeff_one,hi0]
     · have hrlt:r<n:=by omega
       simp only[gb,Polynomial.coeff_add,coeff_X_pow_mul_eq]
       have hdeg1:r*(n-r)< i:=by
         have:r*(n-r)≤(r+1)*(n+1-(r+1)):=by
           have hsub:n+1-(r+1)=n-r:=by omega
           rw[hsub]
           exact Nat.mul_le_mul_right _ (Nat.le_succ r)
         omega
       rw[ih r i (by omega) hdeg1,zero_add]
       split_ifs with hle
       · apply ih (r+1) (i-(r+1)) (by omega)
         have hsub1:n+1-(r+1)=n-r:=by omega
         rw[hsub1] at hi
         have hsub2:(r+1)*(n-(r+1))+(r+1)=(r+1)*(n-r):=by
           have hnr:n-r=(n-(r+1))+1:=by omega
           rw[hnr,mul_add,mul_one]
         omega
       · rfl
lemma gb_coeff_pos (n r i:ℕ) (hr:r≤n) (hi:i≤r*(n-r)):
   0<(gb n r).coeff i:=by
 induction n generalizing r i with
 | zero=>
   have hr0:r=0:=by omega
   subst hr0
   have hi0:i=0:=by omega
   subst hi0
   simp[gb]
 | succ n ih=>
   cases r with
   | zero=>
     have hi0:i=0:=by omega
     subst hi0
     simp[gb_zero_right]
   | succ r=>
     by_cases htop:r=n
     · subst r
       simp only[Nat.sub_self,mul_zero] at hi
       have hi0:i=0:=by omega
       subst hi0
       simp[gb_self]
     · have hrlt:r<n:=by omega
       simp only[gb,Polynomial.coeff_add,coeff_X_pow_mul_eq]
       by_cases h1:i≤r*(n-r)
       · exact Nat.add_pos_left (ih r i (by omega) h1) _
       · have hge:r+1≤ i:=by
           have:r≤r*(n-r):=Nat.le_mul_of_pos_right r (by omega)
           omega
         rw[if_pos hge]
         apply Nat.add_pos_right
         apply ih (r+1) (i-(r+1)) (by omega)
         have hsub1:n+1-(r+1)=n-r:=by omega
         rw[hsub1] at hi
         have hsub2:(r+1)*(n-(r+1))+(r+1)=(r+1)*(n-r):=by
           have hnr:n-r=(n-(r+1))+1:=by omega
           rw[hnr,mul_add,mul_one]
         omega
lemma gb_palindromic (n r i:ℕ) (hr:r≤n) (hi:i≤r*(n-r)):
   (gb n r).coeff (r*(n-r)-i)=(gb n r).coeff i:=by
 induction n generalizing r i with
 | zero=>
   have hr0:r=0:=by omega
   subst hr0
   have hi0:i=0:=by omega
   subst hi0
   rfl
 | succ n ih=>
   cases r with
   | zero=>
     have hi0:i=0:=by omega
     subst hi0
     simp
   | succ r=>
     by_cases htop:r=n
     · subst r
       simp only[Nat.sub_self,mul_zero] at hi
       have hi0:i=0:=by omega
       subst hi0
       simp
     · have hrlt:r<n:=by omega
       have hsub:n+1-(r+1)=n-r:=by omega
       rw[hsub] at hi ⊢
       conv_lhs=>rw[gb_succ_succ_dual n r (by omega)]
       conv_rhs=>simp only[gb]
       simp only[Polynomial.coeff_add,coeff_X_pow_mul_eq]
       have hD1:(r+1)*(n-r)=r*(n-r)+(n-r):=by ring
       have hD2:(r+1)*(n-r)=(r+1)*(n-(r+1))+(r+1):=by
         have hnr:n-r=(n-(r+1))+1:=by omega
         rw[hnr,mul_add,mul_one]
       have ht1:
           (if n-r≤(r+1)*(n-r)-i then
             (gb n r).coeff ((r+1)*(n-r)-i-(n-r))
           else 0)=(gb n r).coeff i:=by
         by_cases h1:i≤r*(n-r)
         · have hle:n-r≤(r+1)*(n-r)-i:=by omega
           have hidx:(r+1)*(n-r)-i-(n-r)=r*(n-r)-i:=by omega
           rw[if_pos hle,hidx,ih r i (by omega) h1]
         · have hlt:¬ (n-r≤(r+1)*(n-r)-i):=by omega
           rw[if_neg hlt,gb_coeff_eq_zero_of_gt n r i (by omega) (by omega)]
       have ht2:
           (gb n (r+1)).coeff ((r+1)*(n-r)-i)=
             if r+1≤ i then (gb n (r+1)).coeff (i-(r+1)) else 0:=by
         by_cases h2:r+1≤ i
         · rw[if_pos h2]
           have hidx:(r+1)*(n-r)-i=
               (r+1)*(n-(r+1))-(i-(r+1)):=by omega
           rw[hidx,ih (r+1) (i-(r+1)) (by omega) (by omega)]
         · rw[if_neg h2]
           exact gb_coeff_eq_zero_of_gt n (r+1) ((r+1)*(n-r)-i) (by omega) (by omega)
       rw[ht1,ht2]
lemma mul_coeff_eq_zero_of_gt {p q:Polynomial ℕ} {d₁ d₂:ℕ}
   (hp:∀i,d₁< i→p.coeff i=0) (hq:∀i,d₂< i→q.coeff i=0):
   ∀i,d₁+d₂< i→(p*q).coeff i=0:=by
 intro i hi
 rw[Polynomial.coeff_mul]
 apply Finset.sum_eq_zero
 intro x hx
 have hsum:x.1+x.2=i:=Finset.mem_antidiagonal.mp hx
 by_cases h1:d₁<x.1
 · rw[hp x.1 h1,zero_mul]
 · rw[hq x.2 (by omega),mul_zero]
lemma pow_coeff_eq_zero_of_gt {p:Polynomial ℕ} {d:ℕ}
   (hp:∀i,d< i→p.coeff i=0) (m:ℕ):
   ∀i,m*d< i→(p^m).coeff i=0:=by
 induction m with
 | zero=>
   intro i hi
   have hi0:i≠0:=by omega
   simp[Polynomial.coeff_one,hi0]
 | succ m ih=>
   intro i hi
   rw[pow_succ]
   apply mul_coeff_eq_zero_of_gt ih hp
   have:(m+1)*d=m*d+d:=by ring
   omega
lemma pow_coeff_pos {p:Polynomial ℕ} {d:ℕ}
   (hp:∀i,i≤d→0<p.coeff i) (m:ℕ):
   ∀i,i≤m*d→0<(p^m).coeff i:=by
 induction m with
 | zero=>
   intro i hi
   have hi0:i=0:=by omega
   subst hi0
   simp
 | succ m ih=>
   intro i hi
   rw[pow_succ,Polynomial.coeff_mul]
   have hmul:(m+1)*d=m*d+d:=by ring
   set b:=min i d with hb_def
   have hb1:b≤ i:=min_le_left i d
   have hb2:b≤d:=min_le_right i d
   have ha:i-b≤m*d:=by
     by_cases hid:i≤d
     · have:b=i:=min_eq_left hid
       omega
     · have:b=d:=min_eq_right (le_of_not_ge hid)
       omega
   have hmem:(i-b,b)∈Finset.antidiagonal i:=by
     rw[Finset.mem_antidiagonal]; omega
   have hterm:0<(p^m).coeff (i-b)*p.coeff b:=
     Nat.mul_pos (ih (i-b) ha) (hp b hb2)
   exact lt_of_lt_of_le hterm
     (Finset.single_le_sum (f:=fun x:ℕ × ℕ=>(p^m).coeff x.1*p.coeff x.2)
       (fun _ _=>Nat.zero_le _) hmem)
lemma gb_vandermonde_le (n₁ n₂ r₁ r₂:ℕ) (hr₁:r₁≤n₁):
   ∀i,(Polynomial.X^(r₂*(n₁-r₁))*gb n₁ r₁*
       gb n₂ r₂).coeff i≤
     (gb (n₁+n₂) (r₁+r₂)).coeff i:=by
 induction n₁ generalizing r₁ with
 | zero=>
   have hr0:r₁=0:=by omega
   subst hr0
   intro i
   simp[gb]
 | succ n₁ ih=>
   cases r₁ with
   | zero=>
     cases r₂ with
     | zero=>
       intro i
       simp[gb_zero_right]
     | succ r₂=>
       intro i
       have hstep:gb (n₁+1+n₂) (r₂+1)=
           gb (n₁+n₂) r₂+
             Polynomial.X^(r₂+1)*gb (n₁+n₂) (r₂+1):=by
         have heq:n₁+1+n₂=(n₁+n₂)+1:=by omega
         rw[heq]; rfl
       rw[Nat.zero_add,hstep,Polynomial.coeff_add]
       refine le_trans ?_ (Nat.le_add_left _ _)
       have hpoly:
           Polynomial.X^((r₂+1)*(n₁+1-0))*gb (n₁+1) 0*
               gb n₂ (r₂+1)=
             Polynomial.X^(r₂+1)*
               (Polynomial.X^((r₂+1)*(n₁-0))*gb n₁ 0*
                 gb n₂ (r₂+1)):=by
         simp only[gb_zero_right,Nat.sub_zero,mul_one]
         have hexp:(r₂+1)*(n₁+1)=(r₂+1)+(r₂+1)*n₁:=by ring
         rw[hexp,pow_add,mul_assoc]
       rw[hpoly]
       have hih:=ih 0 (Nat.zero_le n₁)
       rw[Nat.zero_add] at hih
       exact coeff_le_mul (p₁:=Polynomial.X^(r₂+1)) (fun _=>le_rfl) hih i
   | succ r₁=>
     intro i
     have hsum_n:n₁+1+n₂=(n₁+n₂)+1:=by omega
     have hsum_r:r₁+1+r₂=(r₁+r₂)+1:=by omega
     rw[hsum_n,hsum_r]
     have hsplit:
         Polynomial.X^(r₂*(n₁+1-(r₁+1)))*
             gb (n₁+1) (r₁+1)*gb n₂ r₂=
           Polynomial.X^(r₂*(n₁-r₁))*gb n₁ r₁*gb n₂ r₂+
             Polynomial.X^(r₂*(n₁-r₁))*
               (Polynomial.X^(r₁+1)*gb n₁ (r₁+1))*
               gb n₂ r₂:=by
       have hsub:n₁+1-(r₁+1)=n₁-r₁:=by omega
       rw[hsub]
       simp only[gb]
       ring
     rw[hsplit]
     simp only[gb]
     apply coeff_le_add (ih r₁ (by omega))
     by_cases htop:r₁=n₁
     · subst r₁
       intro j
       rw[gb_gt n₁ (n₁+1) (by omega)]
       simp
     · have hr1le:r₁+1≤n₁:=by omega
       intro j
       have hrearr:
           Polynomial.X^(r₂*(n₁-r₁))*
               (Polynomial.X^(r₁+1)*gb n₁ (r₁+1))*
               gb n₂ r₂=
             Polynomial.X^(r₁+r₂+1)*
               (Polynomial.X^(r₂*(n₁-(r₁+1)))*gb n₁ (r₁+1)*
                 gb n₂ r₂):=by
         have hexp:r₂*(n₁-r₁)+(r₁+1)=(r₁+r₂+1)+r₂*(n₁-(r₁+1)):=by
           have hnr:n₁-r₁=(n₁-(r₁+1))+1:=by omega
           rw[hnr]; ring
         calc
           Polynomial.X^(r₂*(n₁-r₁))*
               (Polynomial.X^(r₁+1)*gb n₁ (r₁+1))*
               gb n₂ r₂
               =Polynomial.X^(r₂*(n₁-r₁)+(r₁+1))*
                   gb n₁ (r₁+1)*gb n₂ r₂:=by
                 rw[pow_add]; ring
           _=Polynomial.X^((r₁+r₂+1)+r₂*(n₁-(r₁+1)))*
                   gb n₁ (r₁+1)*gb n₂ r₂:=by
                 rw[hexp]
           _=Polynomial.X^(r₁+r₂+1)*
                 (Polynomial.X^(r₂*(n₁-(r₁+1)))*gb n₁ (r₁+1)*
                   gb n₂ r₂):=by
                 rw[pow_add]; ring
       rw[hrearr]
       have hidx:r₁+1+r₂=r₁+r₂+1:=by omega
       have hih:=ih (r₁+1) hr1le
       rw[hidx] at hih
       exact coeff_le_mul (fun _=>le_rfl) hih j
lemma even_mul_sub_mul (j k:ℕ) (hjk:j≤k):2 ∣ j*(k-j)*k:=by
 by_cases hj:Even j
 · rcases hj with ⟨t,rfl⟩
   exact ⟨t*(k-(t+t))*k,by ring⟩
 · by_cases hk:Even k
   · rcases hk with ⟨t,rfl⟩
     exact ⟨j*(t+t-j)*t,by ring⟩
   · have hsub:Even (k-j):=by
       rw[Nat.even_iff] at hj hk ⊢
       omega
     rcases hsub with ⟨t,ht⟩
     refine ⟨j*t*k,?_⟩
     rw[ht]; ring
lemma step_add_j {a b j k:ℕ} (hab:a≤b) (hjk:j≤k)
   (h:∀i,
     (Polynomial.X^(a*(b-a)*j*(k-j)*k/2)*
         gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i):
   ∀i,
     (Polynomial.X^(a*(b-a)*j*(k+j-j)*(k+j)/2)*
         gb (j*b) (j*a)^(k+j)).coeff i≤
       (gb ((k+j)*b) ((k+j)*a)^j).coeff i:=by
 have hvand:∀i,
     (Polynomial.X^(a*(b-a)*j*k)*
         gb (k*b) (k*a)*gb (j*b) (j*a)).coeff i≤
       (gb ((k+j)*b) ((k+j)*a)).coeff i:=by
   have hka:k*a≤k*b:=Nat.mul_le_mul_left k hab
   have h0:=gb_vandermonde_le (k*b) (j*b) (k*a) (j*a) hka
   have hexp:j*a*(k*b-k*a)=a*(b-a)*j*k:=by
     rw[←Nat.mul_sub_left_distrib]; ring
   have hb:k*b+j*b=(k+j)*b:=by ring
   have ha:k*a+j*a=(k+j)*a:=by ring
   simpa only[hexp,hb,ha] using h0
 have hvpow:∀i,
     ((Polynomial.X^(a*(b-a)*j*k)*
         gb (k*b) (k*a)*gb (j*b) (j*a))^j).coeff i≤
       (gb ((k+j)*b) ((k+j)*a)^j).coeff i:=
   coeff_le_pow hvand j
 have hshift:
     a*(b-a)*j*k*j+a*(b-a)*j*(k-j)*k/2=
       a*(b-a)*j*(k+j-j)*(k+j)/2:=by
   have hd1:2 ∣ j*(k-j)*k:=even_mul_sub_mul j k hjk
   have hd2:2 ∣ a*(b-a)*j*(k-j)*k:=by
     rcases hd1 with ⟨t,ht⟩
     exact ⟨a*(b-a)*t,by calc
       a*(b-a)*j*(k-j)*k=a*(b-a)*(j*(k-j)*k):=by ring
       _=a*(b-a)*(2*t):=by rw[ht]
       _=2*(a*(b-a)*t):=by ring⟩
   have hd3:2 ∣ a*(b-a)*j*(k+j-j)*(k+j):=by
     have hd1':2 ∣ j*(k+j-j)*(k+j):=even_mul_sub_mul j (k+j) (by omega)
     rcases hd1' with ⟨t,ht⟩
     exact ⟨a*(b-a)*t,by calc
       a*(b-a)*j*(k+j-j)*(k+j)=
           a*(b-a)*(j*(k+j-j)*(k+j)):=by ring
       _=a*(b-a)*(2*t):=by rw[ht]
       _=2*(a*(b-a)*t):=by ring⟩
   have hkj:k+j-j=k:=by omega
   have heq2:2*(a*(b-a)*j*k*j)+a*(b-a)*j*(k-j)*k=
       a*(b-a)*j*(k+j-j)*(k+j):=by
     rw[hkj]
     have hk_eq:k=(k-j)+j:=by omega
     calc
       2*(a*(b-a)*j*k*j)+a*(b-a)*j*(k-j)*k
           =a*(b-a)*j*k*((k-j)+j+j):=by ring
       _=a*(b-a)*j*k*(k+j):=by rw[←hk_eq]
   omega
 intro i
 refine le_trans ?_ (hvpow i)
 have h1:
     (Polynomial.X^(a*(b-a)*j*k)*
         gb (k*b) (k*a)*gb (j*b) (j*a))^j=
       Polynomial.X^(a*(b-a)*j*k*j)*
         gb (k*b) (k*a)^j*gb (j*b) (j*a)^j:=by
   rw[mul_pow,mul_pow,←pow_mul]
 have h2:
     Polynomial.X^(a*(b-a)*j*(k+j-j)*(k+j)/2)*
         gb (j*b) (j*a)^(k+j)=
       Polynomial.X^(a*(b-a)*j*k*j)*
         (Polynomial.X^(a*(b-a)*j*(k-j)*k/2)*
           gb (j*b) (j*a)^k)*
         gb (j*b) (j*a)^j:=by
   rw[←hshift,pow_add,pow_add]
   ring
 rw[h1,h2]
 exact coeff_le_mul (coeff_le_mul (fun _=>le_rfl) h) (fun _=>le_rfl) i
lemma step_add_mul_j {a b j k:ℕ} (hab:a≤b) (hjk:j≤k) (q:ℕ)
   (h:∀i,
     (Polynomial.X^(a*(b-a)*j*(k-j)*k/2)*
         gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i):
   ∀i,
     (Polynomial.X^(a*(b-a)*j*(k+q*j-j)*(k+q*j)/2)*
         gb (j*b) (j*a)^(k+q*j)).coeff i≤
       (gb ((k+q*j)*b) ((k+q*j)*a)^j).coeff i:=by
 induction q with
 | zero=>simpa using h
 | succ q ih=>
   have h1:k+(q+1)*j=(k+q*j)+j:=by ring
   rw[h1]
   exact step_add_j hab (by omega) ih
lemma case_eq {a b j:ℕ}:
   ∀i,
     (Polynomial.X^(a*(b-a)*j*(j-j)*j/2)*
         gb (j*b) (j*a)^j).coeff i≤
       (gb (j*b) (j*a)^j).coeff i:=by
 intro i
 simp
lemma case_dvd {a b j k:ℕ} (hab:a≤b) (hjk:j≤k) (hdvd:j ∣ k):
   ∀i,
     (Polynomial.X^(a*(b-a)*j*(k-j)*k/2)*
         gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i:=by
 rcases hdvd with ⟨m,rfl⟩
 cases m with
 | zero=>
   have hj0:j=0:=by omega
   subst hj0
   intro i; simp[gb_zero_right]
 | succ m=>
   have h1:j*(m+1)=j+m*j:=by ring
   rw[h1]
   exact step_add_mul_j hab le_rfl m case_eq
lemma case_a_zero (b j k:ℕ):
   ∀i,
     (Polynomial.X^(0*(b-0)*j*(k-j)*k/2)*
         gb (j*b) (j*0)^k).coeff i≤
       (gb (k*b) (k*0)^j).coeff i:=by
 intro i
 simp[gb_zero_right]
lemma case_a_eq_b (b j k:ℕ):
   ∀i,
     (Polynomial.X^(b*(b-b)*j*(k-j)*k/2)*
         gb (j*b) (j*b)^k).coeff i≤
       (gb (k*b) (k*b)^j).coeff i:=by
 intro i
 simp[gb_self]
lemma case_j_zero (a b k:ℕ):
   ∀i,
     (Polynomial.X^(a*(b-a)*0*(k-0)*k/2)*
         gb (0*b) (0*a)^k).coeff i≤
       (gb (k*b) (k*a)^0).coeff i:=by
 intro i
 simp[gb_zero_right]
lemma symm_a_sub {a b j k:ℕ} (hab:a≤b)
   (h:∀i,
     (Polynomial.X^((b-a)*(b-(b-a))*j*(k-j)*k/2)*
         gb (j*b) (j*(b-a))^k).coeff i≤
       (gb (k*b) (k*(b-a))^j).coeff i):
   ∀i,
     (Polynomial.X^(a*(b-a)*j*(k-j)*k/2)*
         gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i:=by
 have h1:(b-a)*(b-(b-a))=a*(b-a):=by
   have:b-(b-a)=a:=Nat.sub_sub_self hab
   rw[this,mul_comm]
 have h2:gb (j*b) (j*(b-a))=gb (j*b) (j*a):=by
   rw[Nat.mul_sub_left_distrib]
   exact gb_symm (j*b) (j*a) (Nat.mul_le_mul_left j hab)
 have h3:gb (k*b) (k*(b-a))=gb (k*b) (k*a):=by
   rw[Nat.mul_sub_left_distrib]
   exact gb_symm (k*b) (k*a) (Nat.mul_le_mul_left k hab)
 simpa only[h1,h2,h3] using h
lemma gcd_scale {a b j k g j' k':ℕ} (hjk':j'≤k')
   (hj:j=g*j') (hk:k=g*k')
   (h:∀i,
     (Polynomial.X^((g*a)*(g*b-g*a)*j'*(k'-j')*k'/2)*
         gb (j'*(g*b)) (j'*(g*a))^k').coeff i≤
       (gb (k'*(g*b)) (k'*(g*a))^j').coeff i):
   ∀i,
     (Polynomial.X^(a*(b-a)*j*(k-j)*k/2)*
         gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i:=by
 subst hj; subst hk
 have hpow:=coeff_le_pow h g
 have hjb:j'*(g*b)=g*j'*b:=by ring
 have hja:j'*(g*a)=g*j'*a:=by ring
 have hkb:k'*(g*b)=g*k'*b:=by ring
 have hka:k'*(g*a)=g*k'*a:=by ring
 have hshift:
     (g*a)*(g*b-g*a)*j'*(k'-j')*k'/2*g=
       a*(b-a)*(g*j')*(g*k'-g*j')*(g*k')/2:=by
   have hd:2 ∣ j'*(k'-j')*k':=even_mul_sub_mul j' k' hjk'
   rcases hd with ⟨t,ht⟩
   have hsub1:g*b-g*a=g*(b-a):=(Nat.mul_sub_left_distrib g b a).symm
   have hsub2:g*k'-g*j'=g*(k'-j'):=(Nat.mul_sub_left_distrib g k' j').symm
   rw[hsub1,hsub2]
   have hlhs:(g*a)*(g*(b-a))*j'*(k'-j')*k'=
       2*(g^2*a*(b-a)*t):=by
     calc
       (g*a)*(g*(b-a))*j'*(k'-j')*k'
           =g^2*a*(b-a)*(j'*(k'-j')*k'):=by ring
       _=g^2*a*(b-a)*(2*t):=by rw[ht]
       _=2*(g^2*a*(b-a)*t):=by ring
   have hrhs:a*(b-a)*(g*j')*(g*(k'-j'))*(g*k')=
       2*(g^3*a*(b-a)*t):=by
     calc
       a*(b-a)*(g*j')*(g*(k'-j'))*(g*k')
           =g^3*a*(b-a)*(j'*(k'-j')*k'):=by ring
       _=g^3*a*(b-a)*(2*t):=by rw[ht]
       _=2*(g^3*a*(b-a)*t):=by ring
   rw[hlhs,hrhs,Nat.mul_div_right _ (by decide),Nat.mul_div_right _ (by decide)]
   ring
 intro i
 have hi:=hpow i
 rw[mul_pow,←pow_mul,←pow_mul,←pow_mul,hjb,hja,hkb,hka,hshift] at hi
 have hkg:k'*g=g*k':=mul_comm k' g
 have hjg:j'*g=g*j':=mul_comm j' g
 simpa only[hkg,hjg] using hi
lemma mul_palindromic {p q:Polynomial ℕ} {d₁ d₂:ℕ}
   (hp0:∀i,d₁< i→p.coeff i=0)
   (hq0:∀i,d₂< i→q.coeff i=0)
   (hp:∀i,i≤d₁→p.coeff (d₁-i)=p.coeff i)
   (hq:∀i,i≤d₂→q.coeff (d₂-i)=q.coeff i):
   ∀i,i≤d₁+d₂→(p*q).coeff (d₁+d₂-i)=(p*q).coeff i:=by
 intro i hi
 have hsum_eq:∀k,
     (p*q).coeff k=
       ∑a∈Finset.range (d₁+1),
         if a≤k∧k-a≤d₂ then p.coeff a*q.coeff (k-a) else 0:=by
   intro k
   rw[Polynomial.coeff_mul]
   have hleft:
       ∑x∈Finset.antidiagonal k,p.coeff x.1*q.coeff x.2=
         ∑x∈(Finset.antidiagonal k).filter (fun x=>x.1≤d₁∧x.2≤d₂),
           p.coeff x.1*q.coeff x.2:=by
     symm
     apply Finset.sum_subset (Finset.filter_subset _ _)
     intro x hx hnot
     simp only[Finset.mem_filter,hx,true_and,not_and_or,not_le] at hnot
     rcases hnot with h1 | h2
     · rw[hp0 x.1 h1,zero_mul]
     · rw[hq0 x.2 h2,mul_zero]
   rw[hleft,←Finset.sum_filter (p:=fun a=>a≤k∧k-a≤d₂)]
   refine Finset.sum_nbij' (fun x=>x.1) (fun a=>(a,k-a)) ?_ ?_ ?_ ?_ ?_
   · intro x hx
     simp only[Finset.mem_filter,Finset.mem_antidiagonal] at hx
     simp only[Finset.mem_filter,Finset.mem_range]
     omega
   · intro a ha
     simp only[Finset.mem_filter,Finset.mem_range] at ha
     simp only[Finset.mem_filter,Finset.mem_antidiagonal]
     omega
   · intro x hx
     simp only[Finset.mem_filter,Finset.mem_antidiagonal] at hx
     ext
     · rfl
     · dsimp; omega
   · intro a _
     rfl
   · intro x hx
     simp only[Finset.mem_filter,Finset.mem_antidiagonal] at hx
     have hx2:x.2=k-x.1:=by omega
     rw[hx2]
 rw[hsum_eq (d₁+d₂-i),hsum_eq i,←Finset.sum_range_reflect]
 apply Finset.sum_congr rfl
 intro a ha
 simp only[Nat.add_sub_cancel]
 have had₁:a≤d₁:=Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
 have hcond:(d₁-a≤d₁+d₂-i∧d₁+d₂-i-(d₁-a)≤d₂)↔
     (a≤ i∧i-a≤d₂):=by omega
 by_cases h:a≤ i∧i-a≤d₂
 · rw[if_pos (hcond.mpr h),if_pos h]
   have hidx:d₁+d₂-i-(d₁-a)=d₂-(i-a):=by omega
   rw[hidx,hp a had₁,hq (i-a) h.2]
 · rw[if_neg (mt hcond.mp h),if_neg h]
lemma pow_palindromic {p:Polynomial ℕ} {d:ℕ}
   (hp0:∀i,d< i→p.coeff i=0)
   (hp:∀i,i≤d→p.coeff (d-i)=p.coeff i) (m:ℕ):
   ∀i,i≤m*d→(p^m).coeff (m*d-i)=(p^m).coeff i:=by
 induction m with
 | zero=>
   intro i hi
   have hi0:i=0:=by omega
   subst hi0
   simp
 | succ m ih=>
   intro i hi
   have hm:(m+1)*d=m*d+d:=by ring
   rw[hm] at hi
   rw[pow_succ,hm]
   exact mul_palindromic (pow_coeff_eq_zero_of_gt hp0 m) hp0 ih hp i hi
lemma reduce_half_and_endpoints {a b j k:ℕ} (hab:a≤b) (hjk:j≤k)
   (hmid:
     let shift:=a*(b-a)*j*(k-j)*k/2
     ∀i:ℕ,shift< i→2*i≤j*k^2*a*(b-a)→
       (Polynomial.X^shift*gb (j*b) (j*a)^k).coeff i≤
         (gb (k*b) (k*a)^j).coeff i):
   let shift:=a*(b-a)*j*(k-j)*k/2
   ∀i:ℕ,
     (Polynomial.X^shift*gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i:=by
 dsimp only at hmid ⊢
 set shift:=a*(b-a)*j*(k-j)*k/2 with hshift_def
 set dL:=k*(j*a*(j*b-j*a)) with hdL_def
 set dR:=j*(k*a*(k*b-k*a)) with hdR_def
 have hdL_eq:dL=k*j^2*a*(b-a):=by
   rw[hdL_def,←Nat.mul_sub_left_distrib]; ring
 have hdR_eq:dR=j*k^2*a*(b-a):=by
   rw[hdR_def,←Nat.mul_sub_left_distrib]; ring
 have hcenter:2*shift+dL=dR:=by
   have hd:2 ∣ j*(k-j)*k:=even_mul_sub_mul j k hjk
   rcases hd with ⟨t,ht⟩
   have hmul:a*(b-a)*j*(k-j)*k=2*(a*(b-a)*t):=by
     calc
       a*(b-a)*j*(k-j)*k=a*(b-a)*(j*(k-j)*k):=by ring
       _=a*(b-a)*(2*t):=by rw[ht]
       _=2*(a*(b-a)*t):=by ring
   have hs2:2*shift=a*(b-a)*j*(k-j)*k:=by
     rw[hshift_def,hmul,Nat.mul_div_right _ (by decide)]
   rw[hs2,hdL_eq,hdR_eq]
   have hk_eq:k=(k-j)+j:=by omega
   calc
     a*(b-a)*j*(k-j)*k+k*j^2*a*(b-a)
         =a*(b-a)*j*k*((k-j)+j):=by ring
     _=a*(b-a)*j*k*k:=by rw[←hk_eq]
     _=j*k^2*a*(b-a):=by ring
 have hja:j*a≤j*b:=Nat.mul_le_mul_left j hab
 have hka:k*a≤k*b:=Nat.mul_le_mul_left k hab
 have hL0:∀m,dL<m→(gb (j*b) (j*a)^k).coeff m=0:=
   pow_coeff_eq_zero_of_gt (fun m hm=>gb_coeff_eq_zero_of_gt (j*b) (j*a) m hja hm) k
 have hLpal:∀m,m≤dL→
     (gb (j*b) (j*a)^k).coeff (dL-m)=
       (gb (j*b) (j*a)^k).coeff m:=
   pow_palindromic (fun m hm=>gb_coeff_eq_zero_of_gt (j*b) (j*a) m hja hm)
     (fun m hm=>gb_palindromic (j*b) (j*a) m hja hm) k
 have hRpal:∀m,m≤dR→
     (gb (k*b) (k*a)^j).coeff (dR-m)=
       (gb (k*b) (k*a)^j).coeff m:=
   pow_palindromic (fun m hm=>gb_coeff_eq_zero_of_gt (k*b) (k*a) m hka hm)
     (fun m hm=>gb_palindromic (k*b) (k*a) m hka hm) j
 have hRpos:∀m,m≤dR→0<(gb (k*b) (k*a)^j).coeff m:=
   pow_coeff_pos (fun m hm=>gb_coeff_pos (k*b) (k*a) m hka hm) j
 have hLcoeff0:(gb (j*b) (j*a)^k).coeff 0=1:=by
   have hgb0:(gb (j*b) (j*a)).coeff 0=1:=by
     have:∀n r,r≤n→(gb n r).coeff 0=1:=by
       intro n
       induction n with
       | zero=>
         intro r hr
         have hr0:r=0:=by omega
         subst hr0
         simp[gb]
       | succ n ih=>
         intro r hr
         cases r with
         | zero=>simp[gb_zero_right]
         | succ r=>
           simp only[gb,Polynomial.coeff_add,coeff_X_pow_mul_eq]
           rw[if_neg (by omega),add_zero]
           exact ih r (by omega)
     exact this (j*b) (j*a) hja
   have hpow0:∀(p:Polynomial ℕ) (m:ℕ),(p^m).coeff 0=p.coeff 0^m:=by
     intro p m
     induction m with
     | zero=>simp
     | succ m ih=>
       rw[pow_succ,pow_succ,Polynomial.coeff_mul,Finset.sum_eq_single (0,0)]
       · rw[ih]
       · intro x hx hne
         exfalso; apply hne
         have hsum:x.1+x.2=0:=Finset.mem_antidiagonal.mp hx
         ext<;>omega
       · intro hmem; exfalso; apply hmem; simp
   rw[hpow0,hgb0,one_pow]
 intro i
 rw[coeff_X_pow_mul_eq]
 by_cases hlt:i<shift
 · rw[if_neg (by omega)]; exact Nat.zero_le _
 · rw[if_pos (by omega)]
   by_cases hgt:shift+dL< i
   · rw[hL0 (i-shift) (by omega)]; exact Nat.zero_le _
   · by_cases heqL:i=shift
     · subst heqL
       rw[Nat.sub_self,hLcoeff0]
       exact hRpos shift (by omega)
     · by_cases heqR:i=shift+dL
       · subst heqR
         have hsub:shift+dL-shift=dL:=by omega
         rw[hsub,←Nat.sub_zero dL,hLpal 0 (Nat.zero_le _),hLcoeff0]
         exact hRpos (shift+dL) (by omega)
       · by_cases hhalf:2*i≤dR
         · have h1:=hmid i (by omega) (by rw[←hdR_eq]; exact hhalf)
           rw[coeff_X_pow_mul_eq,if_pos (by omega)] at h1
           exact h1
         · set i':=dR-i with hi'_def
           have hi'lt:shift< i':=by omega
           have hi'half:2*i'≤j*k^2*a*(b-a):=by
             rw[←hdR_eq]; omega
           have h1:=hmid i' hi'lt hi'half
           rw[coeff_X_pow_mul_eq,if_pos (by omega)] at h1
           have hR_eq:(gb (k*b) (k*a)^j).coeff i'=
               (gb (k*b) (k*a)^j).coeff i:=
             hRpal i (by omega)
           have hL_eq:(gb (j*b) (j*a)^k).coeff (i'-shift)=
               (gb (j*b) (j*a)^k).coeff (i-shift):=by
             have hidx:i'-shift=dL-(i-shift):=by omega
             rw[hidx]
             exact hLpal (i-shift) (by omega)
           rw[hR_eq,hL_eq] at h1
           exact h1
lemma moment_at_one (p:ℕ→ℕ) (D i:ℕ) (hi:2*i≤D)
   (hsym:∀u≤D,p (D-u)=p u):
   0≤∑u∈Finset.range (D+1),((u:ℝ)-i)*(p u:ℝ):=by
 let f (u:ℕ):ℝ:=((u:ℝ)-i)*(p u:ℝ)
 have hpair:0≤(∑u∈Finset.range (D+1),f u)+
     ∑u∈Finset.range (D+1),f (D+1-1-u):=by
   rw[←Finset.sum_add_distrib]
   apply Finset.sum_nonneg
   intro u hu
   have hu':u≤D:=Nat.le_of_lt_succ (Finset.mem_range.mp hu)
   have hreal:2*(i:ℝ)≤D:=by exact_mod_cast hi
   dsimp only[f]
   rw[show D+1-1=D by omega,hsym u hu',Nat.cast_sub hu']
   rw[show ((u:ℝ)-i)*(p u:ℝ)+(D-(u:ℝ)-i)*(p u:ℝ)=
     ((D:ℝ)-2*i)*(p u:ℝ) by ring]
   exact mul_nonneg (sub_nonneg.mpr hreal) (Nat.cast_nonneg _)
 rw[Finset.sum_range_reflect] at hpair
 change 0≤∑u∈Finset.range (D+1),f u
 linarith
lemma exists_saddle (p:ℕ→ℕ) (D i:ℕ) (h0:0<p 0)
   (hsym:∀u≤D,p (D-u)=p u) (hpos:0< i) (hi:2*i≤D):
   ∃q:ℝ,0<q∧q≤1∧
     ∑u∈Finset.range (D+1),((u:ℝ)-i)*(p u:ℝ)*q^u=0:=by
 let M (q:ℝ):=∑u∈Finset.range (D+1),((u:ℝ)-i)*(p u:ℝ)*q^u
 have hcont:Continuous M:=
   continuous_finsetSum _ fun u _=>continuous_const.mul (continuous_pow u)
 have hzero:M 0<0:=by
   unfold M
   rw[Finset.sum_eq_single 0]
   · simp only[Nat.cast_zero,zero_sub,pow_zero,mul_one]
     exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by exact_mod_cast hpos))
       (by exact_mod_cast h0)
   · intro u _ hu
     rw[zero_pow hu,mul_zero]
   · intro hu
     exact False.elim (hu (Finset.mem_range.mpr (Nat.succ_pos D)))
 have hone:0≤M 1:=by
   simpa only[M,one_pow,mul_one] using moment_at_one p D i hi hsym
 obtain ⟨q,hq,hm⟩:=intermediate_value_Icc (show (0:ℝ)≤1 by exact zero_le_one)
   hcont.continuousOn (show (0:ℝ)∈Set.Icc (M 0) (M 1) from ⟨hzero.le,hone⟩)
 refine ⟨q,lt_of_le_of_ne hq.1 ?_,hq.2,hm⟩
 intro h
 exact hzero.ne (h.symm ▸ hm:M 0=0)
lemma transfer_at_saddle (p r:ℕ→ℕ) (D i:ℕ) (B:ℝ→ℝ)
   (h0:0<p 0) (hsym:∀u≤D,p (D-u)=p u)
   (hpos:0< i) (hi:2*i≤D)
   (hz:∀q:ℝ,0<q→q≤1→
     B q*(∑u∈Finset.range (D+1),(r u:ℝ)*q^u)≤
       ∑u∈Finset.range (D+1),(p u:ℝ)*q^u)
   (hatom:∀q:ℝ,0<q→q≤1→
     (∑u∈Finset.range (D+1),((u:ℝ)-i)*(p u:ℝ)*q^u)=0→
     (r i:ℝ)*(∑u∈Finset.range (D+1),(p u:ℝ)*q^u)≤
     B q*(p i:ℝ)*(∑u∈Finset.range (D+1),(r u:ℝ)*q^u)):
   r i≤p i:=by
 obtain ⟨q,hq,hq',hm⟩:=exists_saddle p D i h0 hsym hpos hi
 have hzpos:0<∑u∈Finset.range (D+1),(p u:ℝ)*q^u:=by
   refine Finset.sum_pos' (fun u _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.le _))
     ⟨0,Finset.mem_range.mpr (Nat.succ_pos D),?_⟩
   rw[pow_zero,mul_one]
   exact_mod_cast h0
 have hc:(r i:ℝ)≤(p i:ℝ):=by
   apply le_of_mul_le_mul_right _ hzpos
   have ha:=hatom q hq hq' hm
   rw[mul_comm (B q),mul_assoc] at ha
   exact ha.trans (mulL (hz q hq hq') (Nat.cast_nonneg _))
 exact_mod_cast hc
end QDom
open QDom
section
namespace GW
open Polynomial OMA.S_mo_330620
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-330620.R1.lean#L64-L189 (via LTS Wiki)
-- @mwiederrecht, coefficient comparisons and the dual Pascal recurrence.








abbrev Pol:=Polynomial ℕ
def Le (p q:Pol):Prop:=∀i,p.coeff i≤q.coeff i
instance coeffOrder:LE Pol:=⟨Le⟩
lemma reflP (p:Pol):p≤p:=fun _=>le_rfl
lemma transP {p q r:Pol} (h:p≤q) (g:q≤r):p≤r:=
 fun i=>le_trans (h i) (g i)
lemma addP {a b c d:Pol} (h:a≤b) (g:c≤d):a+c≤b+d:=coeff_le_add h g
lemma mulP {a b c d:Pol} (h:a≤b) (g:c≤d):a*c≤b*d:=coeff_le_mul h g
lemma moreP (a b:Pol):a≤a+b:=by
 intro i
 rw[coeff_add]
 omega
def E:ℕ→ℤ→Pol
 | 0,i=> if i=0 then 1 else 0
 | n+1,i=>E n i+X^n*E n (i-1)
lemma E_zero (n:ℕ) (i:ℤ) (h:i<0∨(n:ℤ)< i):E n i=0:=by
 induction n generalizing i with
 | zero=>simp[E,show i≠0 by omega]
 | succ n ih=>
   rw[E,ih i (by omega),ih (i-1) (by omega)]
   simp
def tri (a:ℕ):=a*(a-1)/2
lemma tri_step (a:ℕ):tri (a+1)=tri a+a:=by
 unfold tri
 rw[show (a+1)*(a+1-1)=a*(a-1)+2*a by
   cases a with
   | zero=>rfl
   | succ t=>simp only[Nat.add_sub_cancel]; ring]
 omega
lemma E_eq (n i:ℕ):E n i=X^(tri i)*gb n i:=by
 induction n generalizing i with
 | zero=>
   cases i with
   | zero=>simp[E,tri,gb]
   | succ i=>simp[E,gb]; omega
 | succ n ih=>
   cases i with
   | zero=>
     rw[E,E_zero n ((↑(0:ℕ):ℤ)-1) (by omega),ih,gb_zero_right,gb_zero_right]
     simp
   | succ r=>
     by_cases hr:r≤n
     · rw[E,show ((r+1:ℕ):ℤ)-1=r by omega,ih,ih,gb_succ_succ_dual n r hr,
         tri_step,add_comm]
       rw[mul_add]
       have he:X^n*(X^(tri r)*gb n r)=
           X^(tri r+r)*(X^(n-r)*gb n r):=by
         rw[←mul_assoc,←pow_add,←mul_assoc,←pow_add,
           show n+tri r=tri r+r+(n-r) by omega]
       rw[he]
     · rw[E_zero (n+1) (↑(r+1:ℕ)) (by omega),gb_gt (n+1) (r+1) (by omega),mul_zero]
lemma E_minor (n:ℕ) (x r s:ℤ) (hr:0≤r) (hs:0≤s):
   E n x*E n (x+r+s)≤E n (x+r)*E n (x+s):=by
 induction n generalizing x r s with
 | zero=>
   by_cases hx:x=0
   · by_cases hy:x+r+s=0
     · have h1:r=0:=by omega
       have h2:s=0:=by omega
       subst r; subst s
       simp only[add_zero]
       exact reflP _
     · intro i; simp[E,hy]
   · intro i; simp[E,hx]
 | succ n ih=>
   by_cases hr0:r=0
   · subst r; simp only[add_zero]; exact reflP _
   by_cases hs0:s=0
   · subst s; simp only[add_zero]; rw[mul_comm]; exact reflP _
   have a:=ih x r s hr hs
   have b:=ih (x-1) r (s+1) hr (by omega)
   have c:=ih x r (s-1) hr (by omega)
   have d:=ih (x-1) r s hr hs
   rw[show x-1+r+(s+1)=x+r+s by omega,show x-1+r=x+r-1 by omega,
       show x-1+(s+1)=x+s by omega] at b
   rw[show x+r+(s-1)=x+r+s-1 by omega,show x+(s-1)=x+s-1 by omega] at c
   rw[show x-1+r+s=x+r+s-1 by omega,show x-1+r=x+r-1 by omega,
       show x-1+s=x+s-1 by omega] at d
   have z:=addP (addP a (mulP (reflP (X^n)) b))
     (addP (mulP (reflP (X^n)) c) (mulP (reflP (X^n*X^n)) d))
   simp only[E]
   convert z using 1<;>ring
lemma E_split (m n:ℕ) (r:ℤ):
   E (m+n) r=∑i∈Finset.range (n+1),
     X^(m*i)*E n i*E m (r-i):=by
 induction n generalizing r with
 | zero=>simp[E]
 | succ n ih=>
   rw[←Nat.add_assoc,E,ih,ih,Finset.mul_sum]
   conv_rhs=>
     arg 2
     ext i
     rw[E,mul_add,add_mul]
   rw[Finset.sum_add_distrib]
   congr 1
   · rw[Finset.sum_range_succ _ (n+1),E_zero n (↑(n+1:ℕ)) (by omega)]
     simp
   · rw[Finset.sum_range_succ' _ (n+1)]
     rw[E_zero n ((↑(0:ℕ):ℤ)-1) (by omega)]
     simp only[mul_zero,zero_mul,add_zero]
     apply Finset.sum_congr rfl
     intro i _
     rw[show ((i+1:ℕ):ℤ)-1=i by omega,show r-↑(i+1:ℕ)=r-1-i by omega]
     simp only[←mul_assoc,←pow_add,show m+n+m*i=m*(i+1)+n by ring]
end GW
end
section
namespace GW
open Polynomial OMA.S_mo_330620
lemma sumP {α:Type} (S:Finset α) (f g:α→Pol)
   (h:∀x∈S,f x≤g x):(∑x∈S,f x)≤∑x∈S,g x:=by
 classical
 induction S using Finset.induction_on with
 | empty=>exact reflP _
 | @insert a s ha ih=>
   rw[Finset.sum_insert ha,Finset.sum_insert ha]
   exact addP (h a (by simp)) (ih fun x hx=>h x (by simp[hx]))
def K (a b i j:ℕ):Pol:=X^(b*j)*E b (↑a+↑i-↑j)
lemma K_minor (a b i j l r:ℕ) (hi:i≤j) (hl:l≤r):
   K a b i r*K a b j l≤K a b i l*K a b j r:=by
 have t:=E_minor b ((a:ℤ)+i-r) ((r:ℤ)-l) ((j:ℤ)-i) (by omega) (by omega)
 rw[show (a:ℤ)+i-r+(r-l)+(j-i)=a+j-l by omega,
     show (a:ℤ)+i-r+(r-l)=a+i-l by omega,
     show (a:ℤ)+i-r+(j-i)=a+j-r by omega] at t
 unfold K
 convert mulP (reflP ((X:Pol)^(b*r)*X^(b*l))) t using 1<;>ring
def oneReturn (a b i:ℕ):=K a b i (3*a)
def twoReturn (a b i:ℕ):Pol:=
 ∑j∈Finset.range (3*b+1),K a b i j*oneReturn a b j
def threeReturn (a b i:ℕ):Pol:=
 ∑j∈Finset.range (3*b+1),K a b i j*twoReturn a b j
lemma one_eq (a b i:ℕ):
   oneReturn a b i=X^(b*(3*a))*E b ((i:ℤ)-↑(2*a:ℕ)):=by
 unfold oneReturn K
 rw[show (a:ℤ)+i-↑(3*a:ℕ)=(i:ℤ)-↑(2*a:ℕ) by omega]
lemma shiftSum (b a i n d e:ℕ) (hd:n+d≤3*b):
   (∑j∈Finset.range (3*b+1),K a b i j*(X^e*E n ((j:ℤ)-d)))=
     X^(b*d+e)*E (b+n) ((a:ℤ)+i-d):=by
 rw[E_split,Finset.mul_sum]
 symm
 refine Finset.sum_of_injOn (fun j:ℕ=>j+d)
   (by intro i _ j _ h; dsimp at h; omega)
   (by intro j hj; simp only[Finset.mem_coe,Finset.mem_range] at hj ⊢; omega) ?_ ?_
 · intro j hj hj'
   have hzero:E n ((j:ℤ)-d)=0:=by
     apply E_zero
     by_contra bad
     apply hj'
     refine ⟨j-d,?_,?_⟩
     · simp only[Finset.mem_coe,Finset.mem_range]; omega
     · dsimp; omega
   rw[hzero,mul_zero,mul_zero]
 · intro j _
   unfold K
   rw[show ((j+d:ℕ):ℤ)-d=(j:ℤ) by omega,
       show (a:ℤ)+i-↑(j+d:ℕ)=a+i-d-j by omega,Nat.mul_add,pow_add,pow_add]
   ring
lemma two_eq (a b i:ℕ) (hab:a≤b):
   twoReturn a b i=X^(5*a*b)*E (2*b) ((i:ℤ)-a):=by
 unfold twoReturn
 simp_rw [one_eq]
 rw[shiftSum b a i b (2*a) (b*(3*a)) (by omega),show b+b=2*b by omega,
     show (a:ℤ)+i-↑(2*a:ℕ)=i-(a:ℤ) by omega,show b*(2*a)+b*(3*a)=5*a*b by ring]
lemma three_eq (a b i:ℕ) (hab:a≤b):
   threeReturn a b i=X^(6*a*b)*E (3*b) i:=by
 unfold threeReturn
 simp_rw [fun j=>two_eq a b j hab]
 rw[shiftSum b a i (2*b) a (5*a*b) (by omega),show b+2*b=3*b by omega,
     show (a:ℤ)+i-a=i by omega,show b*a+5*a*b=6*a*b by ring]
end GW
end
section
namespace GW.Splice
open Polynomial Finset
abbrev Mat:=ℕ→ℕ→Pol
def Minor (M:Mat):Prop:=
 ∀i j l r:ℕ,i≤j→l≤r→M i r*M j l≤M i l*M j r
def link (A:Mat) (S:Finset ℕ) (B:Mat):Mat:=
 fun i j=>∑k∈S,A i k*B k j
def Side (o:ℕ) (P:Finset ℕ):Prop:=
 (∀i∈P,o≤ i)∨(∀i∈P,i≤o)
lemma link_assoc (A B C:Mat) (S T:Finset ℕ):
   link (link A S B) T C=link A S (link B T C):=by
 funext i j
 unfold link
 simp only[sum_mul,mul_sum,mul_assoc]
 exact sum_comm
lemma align {a b c d:Pol} (h:b≤a) (g:d≤c):
   a*d+b*c≤a*c+b*d:=by
 intro n
 simp only[coeff_add,coeff_mul,←sum_add_distrib]
 apply sum_le_sum
 intro x _
 obtain ⟨e,he⟩:=Nat.exists_eq_add_of_le (h x.1)
 obtain ⟨f,hf⟩:=Nat.exists_eq_add_of_le (g x.2)
 rw[he,hf]
 exact Nat.le.intro (k:=e*f) (by ring)
lemma paired (A B:Mat) (hA:Minor A) (hB:Minor B)
   (i j l r u v:ℕ) (hi:i≤j) (hl:l≤r) (hu:u≤v):
   A i u*B u r*(A j v*B v l)+A i v*B v r*(A j u*B u l)≤
   A i u*B u l*(A j v*B v r)+A i v*B v l*(A j u*B u r):=by
 convert align (hA i j u v hi hu) (hB u v l r hu hl) using 1<;>ring
lemma dblsum (S:Finset ℕ) (f g:ℕ→Pol):
   let w:=(∑i∈S,f i)*(∑j∈S,g j)
   w+w=∑i∈S,∑j∈S,(f i*g j+f j*g i):=by
 dsimp only
 simp only[sum_add_distrib]
 rw[sum_comm (s:=S) (t:=S) (f:=fun i j=>f j*g i)]
 simp only[←mul_sum,←sum_mul]
lemma Minor.linked {A B:Mat} (hA:Minor A) (S:Finset ℕ) (hB:Minor B):
   Minor (link A S B):=by
 intro i j l r hi hl
 have hd:link A S B i r*link A S B j l+link A S B i r*link A S B j l≤
     link A S B i l*link A S B j r+link A S B i l*link A S B j r:=by
   unfold link
   rw[dblsum S (fun u=>A i u*B u r) (fun v=>A j v*B v l),
     dblsum S (fun u=>A i u*B u l) (fun v=>A j v*B v r)]
   apply sumP
   intro u _
   apply sumP
   intro v _
   rcases le_total u v with h|h
   · exact paired A B hA hB i j l r u v hi hl h
   · rw[add_comm,add_comm (A i u*B u l*(A j v*B v r))]
     exact paired A B hA hB i j l r v u hi hl h
 intro n
 have hn:=hd n
 rw[coeff_add,coeff_add] at hn
 omega
lemma cross (L A B R M:Mat) (S T:Finset ℕ) (o:ℕ) (p:Pol)
   (h:∀i∈S,∀j∈T,A i o*B o j≤p*M i j):
   link L S A o o*link B T R o o≤p*link L S (link M T R) o o:=by
 unfold link
 rw[sum_mul,mul_sum]
 apply sumP
 intro i hi
 rw[mul_sum,mul_sum,mul_sum]
 apply sumP
 intro j hj
 convert mulP (reflP (L o i*R j o)) (h i hi j hj) using 1<;>ring
lemma glue (L M R:Mat) (S:Finset ℕ) (o:ℕ) (hM:Minor M) (hS:Side o S):
   link L S M o o*link M S R o o≤M o o*link L S (link M S R) o o:=by
 apply cross
 intro i hi j hj
 rcases hS with h|h
 · rw[mul_comm (M i o)]
   exact hM o i o j (h i hi) (h j hj)
 · rw[mul_comm (M o o)]
   exact hM i o j o (h i hi) (h j hj)
end GW.Splice
end
section
namespace GW.Splice
open Polynomial Finset
def Across (o:ℕ) (P N:Finset ℕ):Prop:=
 ((∀i∈P,o≤ i)∧(∀j∈N,j≤o))∨((∀i∈P,i≤o)∧(∀j∈N,o≤j))
lemma Across.rev {o:ℕ} {P N:Finset ℕ} (h:Across o P N):Across o N P:=
 h.elim (fun h=>Or.inr h.symm) (fun h=>Or.inl h.symm)
lemma Across.side {o:ℕ} {P N:Finset ℕ} (h:Across o P N):Side o P:=
 h.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
def one (M:Mat) (o:ℕ) (A:Finset ℕ):Pol:=link M A M o o
def two (M:Mat) (o:ℕ) (A B:Finset ℕ):Pol:=link M A (link M B M) o o
def three (M:Mat) (o:ℕ) (A B C:Finset ℕ):Pol:=
 link M A (link M B (link M C M)) o o
def four (M:Mat) (o:ℕ) (A B C D:Finset ℕ):Pol:=
 link M A (link M B (link M C (link M D M))) o o
variable {M:Mat} {o:ℕ} {P N:Finset ℕ}
lemma join12 (hM:Minor M) (hP:Side o P) (T:Finset ℕ):
   one M o P*two M o P T≤M o o*three M o P P T:=
 glue M M (link M T M) P o hM hP
lemma join21 (hM:Minor M) (hP:Side o P) (S:Finset ℕ):
   two M o S P*one M o P≤M o o*three M o S P P:=by
 have h:=glue (link M S M) M M P o hM hP
 simp only[link_assoc] at h
 exact h
lemma join22 (hM:Minor M) (hP:Side o P) (S T:Finset ℕ):
   two M o S P*two M o P T≤M o o*four M o S P P T:=by
 have h:=glue (link M S M) M (link M T M) P o hM hP
 simp only[link_assoc] at h
 exact h
lemma join31 (hM:Minor M) (hP:Side o P) (S T:Finset ℕ):
   three M o S T P*one M o P≤M o o*four M o S T P P:=by
 have h:=glue (link M S (link M T M)) M M P o hM hP
 simp only[link_assoc] at h
 exact h
lemma middle (hM:Minor M) (hP:Side o P) (T:Finset ℕ):
   two M o P T*two M o T P≤one M o T*three M o P T P:=by
 have h:=glue M (link M T M) M P o (hM.linked T hM) hP
 simp only[link_assoc] at h
 exact h
lemma cut_tail (hM:Minor M) (h:Across o P N):
   two M o P N^2≤one M o N*three M o P P N:=by
 have h':∀i∈P,∀j∈P,link M N M i o*M o j≤link M N M o o*M i j:=by
   intro i hi j hj
   unfold link
   rw[sum_mul,sum_mul]
   apply sumP
   intro n hn
   have t:M i n*M o j≤M o n*M i j:=by
     rcases h with ⟨hP,hN⟩ | ⟨hP,hN⟩
     · rw[mul_comm (M i n)]
       exact hM o i n j (hP i hi) ((hN n hn).trans (hP j hj))
     · rw[mul_comm (M o n)]
       exact hM i o j n (hP i hi) ((hP j hj).trans (hN n hn))
   convert mulP (reflP (M n o)) t using 1<;>ring
 rw[sq]
 exact cross M (link M N M) M (link M N M) M P P o _ h'
lemma cut_head (hM:Minor M) (h:Across o P N):
   two M o N P^2≤one M o N*three M o N P P:=by
 have h':∀i∈P,∀j∈P,M i o*link M N M o j≤link M N M o o*M i j:=by
   intro i hi j hj
   unfold link
   rw[mul_sum,sum_mul]
   apply sumP
   intro n hn
   have t:M i o*M n j≤M n o*M i j:=by
     rcases h with ⟨hP,hN⟩ | ⟨hP,hN⟩
     · rw[mul_comm (M i o)]
       exact hM n i o j ((hN n hn).trans (hP i hi)) (hP j hj)
     · rw[mul_comm (M n o)]
       exact hM i n j o ((hP i hi).trans (hN n hn)) (hP j hj)
   convert mulP (reflP (M o n)) t using 1<;>ring
 have hh:=cross (link M N M) M (link M N M) M M P P o _ h'
 simp only[link_assoc] at hh
 rw[sq]
 exact hh
lemma cut_four (hM:Minor M) (h:Across o P N):
   two M o P N^2≤M o o*four M o P P N N:=by
 refine transP (cut_tail hM h) ?_
 rw[mul_comm (one M o N)]
 exact join31 hM h.rev.side P P
end GW.Splice
end
section
namespace GW.Splice
open Finset
def Split (S P N:Finset ℕ):Prop:=
 ∀f:ℕ→Pol,∑i∈S,f i=(∑i∈P,f i)+(∑i∈N,f i)
lemma split_sides (o:ℕ) (S:Finset ℕ):
   ∃P N,Split S P N∧Across o P N:=by
 refine ⟨S.filter (o<·),S.filter (fun i=>¬ o< i),?_,Or.inl ⟨?_,?_⟩⟩
 · intro f
   exact (sum_filter_add_sum_filter_not S (o<·) f).symm
 · intro i hi
   exact (mem_filter.mp hi).2.le
 · intro i hi
   exact le_of_not_gt (mem_filter.mp hi).2
lemma split_link {S P N:Finset ℕ} (h:Split S P N) (A B:Mat):
   link A S B=link A P B+link A N B:=by
 funext i j
 exact h (fun t=>A i t*B t j)
lemma add_link (A:Mat) (S:Finset ℕ) (B C:Mat):
   link A S (B+C)=link A S B+link A S C:=by
 funext i j
 simp only[link,Pi.add_apply,mul_add,sum_add_distrib]
variable {M:Mat} {o:ℕ} {S P N:Finset ℕ}
lemma split_one (hs:Split S P N):
   one M o S=one M o P+one M o N:=hs _
lemma split_two (hs:Split S P N):
   two M o S S=two M o P P+two M o N N+(two M o P N+two M o N P):=by
 simp only[two,split_link hs,add_link,Pi.add_apply]
 ring
lemma split_three (hs:Split S P N):
   three M o S S S=(three M o P P P+three M o N N N)+
     ((three M o P P N+three M o N P P)+(three M o P N N+three M o N N P)+
       three M o P N P+three M o N P N):=by
 simp only[three,split_link hs,add_link,Pi.add_apply]
 ring
lemma mixed_sum (hM:Minor M) (hP:Side o P) (N:Finset ℕ):
   one M o P*(two M o P N+two M o N P)≤
     M o o*(three M o P P N+three M o N P P):=by
 rw[mul_add,mul_add,mul_comm (one M o P) (two M o N P)]
 exact addP (join12 hM hP N) (join21 hM hP N)
lemma mixed_square (hM:Minor M) (h:Across o P N):
   (two M o P N+two M o N P)^2≤
     one M o N*(three M o P P N+three M o N P P)+
     one M o N*three M o P N P+one M o P*three M o N P N:=by
 have h1:=addP (cut_tail hM h) (cut_head hM h)
 have h2:=addP (middle hM h.side N) (middle hM h.rev.side P)
 convert addP h1 h2 using 1<;>ring
lemma four_bound (hM:Minor M) (hs:Split S P N) (h:Across o P N):
   let a:=two M o P P
   let b:=two M o N N
   let w:=two M o P N+two M o N P
   a^2+b^2+(a+b)*w+w^2≤M o o*four M o S S S S:=by
 have hp:=h.side
 have hn:=h.rev.side
 have t1:=addP (join22 hM hp P P) (join22 hM hn N N)
 have t2:=addP (join22 hM hp P N) (join22 hM hp N P)
 have t3:=addP (join22 hM hn P N) (join22 hM hn N P)
 have t4:=addP (join22 hM hn P P) (join22 hM hp N N)
 have t5:=addP (cut_four hM h) (cut_four hM h.rev)
 have all:=addP (addP t1 (addP t2 t3)) (addP t4 t5)
 let spare:=four M o P P N P+four M o P N P P+four M o P N P N+
   four M o N N P N+four M o N P N N+four M o N P N P
 refine transP ?_ (transP all (transP (moreP _ (M o o*spare)) ?_))
 · apply le_of_same
   ring
 · apply le_of_same
   simp only[spare,four,split_link hs,add_link,Pi.add_apply]
   ring
 where
   le_of_same {x y:Pol} (he:x=y):x≤y:=he ▸ reflP _
end GW.Splice
end
section
namespace GW.Renewal
open Polynomial
abbrev Row:=Polynomial Pol
structure Law (B:ℕ→Pol) (T:ℕ→Row):Prop where
 init:T 0=1
 step:∀m:ℕ,T (m+1)=
   ∑d∈Finset.range (m+1),monomial d (B d)*T (m-d)
end GW.Renewal
end
section
namespace GW.Renewal
open Polynomial
def marked (K:ℕ→ℕ→Pol) (S:Finset ℕ) (o:ℕ):ℕ→ℕ→Row
 | 0,x=> if x=o then 1 else 0
 | n+1,x=>
     monomial 0 (K x o)*marked K S o n o+
       ∑i∈S,monomial 1 (K x i)*marked K S o n i
def «first» (K:ℕ→ℕ→Pol) (S:Finset ℕ) (o:ℕ):ℕ→ℕ→Pol
 | 0,x=>K x o
 | d+1,x=>∑i∈S,K x i*«first» K S o d i
lemma marked_expansion (K:ℕ→ℕ→Pol) (S:Finset ℕ) (o:ℕ) (ho:o ∉ S)
   (m x:ℕ):
   marked K S o (m+1) x=∑d∈Finset.range (m+1),
     monomial d («first» K S o d x)*marked K S o (m-d) o:=by
 induction m generalizing x with
 | zero=>
   have hz:(∑i∈S,monomial 1 (K x i)*marked K S o 0 i)=0:=by
     apply Finset.sum_eq_zero
     intro i hi
     have hio:i≠o:=by
       intro e
       subst i
       exact ho hi
     rw[marked,if_neg hio,mul_zero]
   rw[marked,hz]
   simp[«first»,marked]
 | succ m ih=>
   rw[marked]
   conv_rhs=>rw[Finset.sum_range_succ' _ (m+1),add_comm]
   rw[Nat.sub_zero,«first»]
   apply congrArg (fun p:Row=>monomial 0 (K x o)*marked K S o (m+1) o+p)
   simp only[ih,Finset.mul_sum]
   rw[Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro d _
   rw[show m+1-(d+1)=m-d by omega,«first»,map_sum,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   rw[←mul_assoc,monomial_mul_monomial,Nat.add_comm 1 d]
end GW.Renewal
end
section
namespace GW.Splice
open Polynomial Finset GW.Renewal
def loop (M:Mat) (S:Finset ℕ) (o n:ℕ):Pol:=(marked M S o n o).eval 1
variable {M:Mat} {S:Finset ℕ} {o:ℕ}
lemma loop_zero:loop M S o 0=1:=by simp[loop,marked]
lemma loop_step (ho:o ∉ S) (n:ℕ):loop M S o (n+1)=
   ∑d∈range (n+1),«first» M S o d o*loop M S o (n-d):=by
 unfold loop
 rw[marked_expansion M S o ho n o,eval_finsetSum]
 simp only[eval_mul,eval_monomial,one_pow,mul_one]
lemma first_zero:«first» M S o 0 o=M o o:=rfl
lemma first_one:«first» M S o 1 o=one M o S:=rfl
lemma first_two:«first» M S o 2 o=two M o S S:=rfl
lemma first_three:«first» M S o 3 o=three M o S S S:=rfl
lemma first_four:«first» M S o 4 o=four M o S S S S:=rfl
lemma loop_one (ho:o ∉ S):loop M S o 1=M o o:=by
 rw[loop_step ho 0]
 simp[loop_zero,first_zero]
lemma loop_two (ho:o ∉ S):loop M S o 2=M o o^2+one M o S:=by
 rw[loop_step ho 1]
 norm_num[sum_range_succ,loop_one ho,loop_zero,first_zero,first_one]<;>ring
lemma loop_three (ho:o ∉ S):
   loop M S o 3=M o o^3+2*M o o*one M o S+two M o S S:=by
 rw[loop_step ho 2]
 norm_num[sum_range_succ,loop_two ho,loop_one ho,loop_zero,first_zero,
   first_one,first_two]<;>ring
lemma loop_four (ho:o ∉ S):
   loop M S o 4=M o o^4+3*M o o^2*one M o S+(one M o S)^2+
     2*M o o*two M o S S+three M o S S S:=by
 rw[loop_step ho 3]
 norm_num[sum_range_succ,loop_three ho,loop_two ho,loop_one ho,loop_zero,
   first_zero,first_one,first_two,first_three]<;>ring
lemma loop_five (ho:o ∉ S):
   loop M S o 5=M o o^5+4*M o o^3*one M o S+3*M o o*(one M o S)^2+
     (3*M o o^2+2*one M o S)*two M o S S+2*M o o*three M o S S S+four M o S S S S:=by
 rw[loop_step ho 4]
 norm_num[sum_range_succ,loop_four ho,loop_three ho,loop_two ho,loop_one ho,loop_zero,
   first_zero,first_one,first_two,first_three,first_four]<;>ring
end GW.Splice
end
section
namespace GW.ThreeReview
private lemma excess (p q e:Pol) (hq:p+e=q):p≤q:=by
 rw[←hq]
 exact moreP p e
lemma gain34 (h s t u:Pol)
   (h₂:s*t^2≤s^2*u+2*h*t*u)
   (h₃:2*s*t^3≤2*h*s*u^2+3*s^2*t*u+3*h*t^2*u)
   (h₄:t^4≤3*s^2*u^2+6*h*t*u^2):
   (h^3+2*h*s+t)^4≤(h^4+3*h^2*s+s^2+2*h*t+u)^3:=by
 have paid:=addP (reflP ((h^4+3*h^2*s+s^2+2*h*t)^3))
   (addP (addP (mulP (reflP (12*h^2*s)) h₂) (mulP (reflP (4*h)) h₃)) h₄)
 refine transP (excess _ _
   (h^10*s+6*h^8*s^2+13*h^6*s^3+14*h^4*s^4+9*h^2*s^5+s^6+
    (2*h^9+12*h^7*s+18*h^5*s^2+4*h^3*s^3+6*h*s^4)*t+
    (6*h^6+12*h^4*s)*t^2+4*h^3*t^3) ?_) (transP paid (excess _ _
   ((3*h^8+18*h^6*s+33*h^4*s^2+6*h^2*s^3+3*s^4+
      (12*h^5+12*h^3*s)*t)*u+(3*h^4+h^2*s)*u^2+u^3) ?_))
 · ring
 · ring
private lemma groupedThree (a b w:Pol):
   (a+b+w)^3≤3*(a+b+w)*(a^2+b^2+(a+b)*w+w^2):=by
 refine excess _ _ (2*(a^3+b^3)+3*(a^2+b^2)*w+3*(a+b)*w^2+2*w^3) ?_
 ring
private lemma groupedFive (a b w:Pol):
   (a+b+w)^5≤5*(a+b+w)*(a^2+b^2+(a+b)*w+w^2)^2:=by
 refine excess _ _ (4*(a^5+b^5)+10*(a^4+b^4)*w+
   5*(3*(a^3+b^3)+a^2*b+a*b^2)*w^2+
   (5*(a+b)^2+10*(a^2+b^2))*w^3+10*(a+b)*w^4+4*w^5) ?_
 ring
private lemma gain35Core (h s t v:Pol)
   (h₃:t^3≤3*t*(h*v))
   (h₅:t^5≤5*t*(h*v)^2):
   (h^3+2*h*s+t)^5≤(h^5+4*h^3*s+3*h*s^2+(3*h^2+2*s)*t+v)^3:=by
 have paid:=addP (reflP ((h^5+4*h^3*s+3*h*s^2+(3*h^2+2*s)*t)^3))
   (addP (addP (mulP (reflP (4*h^2*s^2)) h₃)
     (mulP (reflP (5*(h^3+2*h*s)*t)) h₃)) h₅)
 refine transP (excess _ _
   (2*h^13*s+17*h^11*s^2+56*h^9*s^3+91*h^7*s^4+
    76*h^5*s^5+27*h^3*s^6+
    (4*h^12+38*h^10*s+126*h^8*s^2+188*h^6*s^3+
      145*h^4*s^4+54*h^2*s^5)*t+
    (17*h^9+84*h^7*s+117*h^5*s^2+76*h^3*s^3+36*h*s^4)*t^2+
    (17*h^6+14*h^4*s+8*s^3)*t^3) ?_) (transP paid (excess _ _
   ((3*(h^5+4*h^3*s+3*h*s^2)^2+
     (18*h^7+84*h^5*s+90*h^3*s^2+36*h*s^3)*t+
     (12*h^4+6*h^2*s+12*s^2)*t^2)*v+
    (3*(h^5+4*h^3*s+3*h*s^2)+(4*h^2+6*s)*t)*v^2+v^3) ?_))
 · ring
 · ring
lemma gain35 (h s a b w u v:Pol)
   (hr:a^2+b^2+(a+b)*w+w^2≤h*v):
   (h^3+2*h*s+(a+b+w))^5≤
     (h^5+4*h^3*s+3*h*s^2+(3*h^2+2*s)*(a+b+w)+2*h*u+v)^3:=by
 have h₃:=transP (groupedThree a b w) (mulP (reflP (3*(a+b+w))) hr)
 have hr₂:(a^2+b^2+(a+b)*w+w^2)^2≤(h*v)^2:=coeff_le_pow hr 2
 have h₅:=transP (groupedFive a b w) (mulP (reflP (5*(a+b+w))) hr₂)
 refine transP (gain35Core h s (a+b+w) v h₃ h₅) ?_
 apply coeff_le_pow
 refine excess _ _ (2*h*u) ?_
 ring
end GW.ThreeReview
end
section
namespace GW.ThreeReview
private lemma scale34 (m:Pol) {a b:Pol} (hab:a≤b):
   m*a≤m*b:=mulP (reflP m) hab
private lemma charge34 {a b c d:Pol} (hab:a≤b) (e:Pol)
   (hc:a=c) (hd:b+e=d):c≤d:=by
 rw[←hc,←hd]
 exact transP hab (moreP b e)
private lemma oneCube34 {h p a P:Pol}
   (ha:p*a≤h*P) (ha2:a^2≤p*P):a^3≤h*P^2:=by
 rw[show a^3=a*a^2 by ring]
 refine transP (scale34 a ha2) ?_
 refine charge34 (scale34 P ha) 0 ?_ ?_<;>ring
private lemma sideSquare34 {h p r a b P Q:Pol}
   (ha:p*a≤h*P) (hb:r*b≤h*Q)
   (hsq:a^2+b^2≤(p+r)*(P+Q)):
   (p+r)*(a+b)^2≤(p+r)^2*(P+Q)+2*h*(a+b)*(P+Q):=by
 have paid:=addP (scale34 (p+r) hsq)
   (addP (scale34 (2*b) ha) (scale34 (2*a) hb))
 refine charge34 paid (2*h*(a*P+b*Q)) ?_ ?_<;>ring
private lemma mixedCube34 {h p a P:Pol} (r b:Pol)
   (ha:p*a≤h*P) (ha2:a^2≤p*P):
   2*(p+r)*a^2*b≤(p+r)^2*b*P+h*a*b*P:=by
 have paid:=addP (scale34 (a*b) ha) (scale34 ((p+2*r)*b) ha2)
 refine charge34 paid (r^2*b*P) ?_ ?_<;>ring
private lemma sideCube34 {h p r a b P Q:Pol}
   (ha:p*a≤h*P) (hb:r*b≤h*Q)
   (ha2:a^2≤p*P) (hb2:b^2≤r*Q)
   (hc:a^3+b^3≤h*(P+Q)^2):
   2*(p+r)*(a+b)^3≤2*h*(p+r)*(P+Q)^2+
     3*(p+r)^2*(a+b)*(P+Q)+3*h*(a+b)^2*(P+Q):=by
 have paid:=addP (scale34 (2*(p+r)) hc)
   (scale34 3 (addP (mixedCube34 r b ha ha2) (mixedCube34 p a hb hb2)))
 refine charge34 paid
   (3*(p+r)^2*(a*P+b*Q)+3*h*(a^2+a*b+b^2)*(P+Q)) ?_ ?_<;>ring
private lemma sideFourth34 {h s a b U:Pol}
   (hsq:a^2+b^2≤s*U) (hc:a^3+b^3≤h*U^2):
   (a+b)^4≤3*s^2*U^2+4*h*(a+b)*U^2:=by
 have paid:=addP (scale34 3 (mulP hsq hsq)) (scale34 (4*(a+b)) hc)
 refine transP (moreP ((a+b)^4) (6*(a^4+b^4))) ?_
 refine charge34 paid 0 ?_ ?_<;>ring
private lemma mixedFourth34 {h p r a b w P Q X Y Z W:Pol}
   (ha:p*a≤h*P) (hb:r*b≤h*Q)
   (hpw:p*w≤h*X) (hrw:r*w≤h*Y)
   (ha2:a^2≤p*P) (hb2:b^2≤r*Q)
   (hw:w^2≤r*X+r*Z+p*W):
   a^2*b*w+a*b^2*w+a*b*w^2≤h*(a+b)*(P+Q)*(X+Y+Z+W):=by
 have firstStep:=addP (addP (scale34 (b*w) ha2) (scale34 (a*w) hb2))
   (scale34 (a*b) hw)
 have secondStep:=addP (addP (scale34 (b*P) hpw) (scale34 (a*Q) hrw))
   (addP (scale34 (a*(X+Z)) hb) (scale34 (b*W) ha))
 refine transP (charge34 firstStep 0 ?_ ?_) (charge34 secondStep
   (h*((a*P+b*Q)*(X+Y+Z+W)+b*P*(Y+Z)+a*Q*W)) rfl ?_)<;>ring
private lemma square34 {h s x w U V:Pol}
   (hsx:s*x^2≤s^2*U+2*h*x*U) (hsw:s*w≤h*V):
   s*(x+w)^2≤s^2*(U+V)+2*h*(x+w)*(U+V):=by
 refine charge34 (addP hsx (scale34 (2*x+w) hsw))
   (s^2*V+2*h*w*U+h*w*V) ?_ ?_<;>ring
private lemma cube34 {h s x w U V:Pol}
   (hsx:s*x^2≤s^2*U+2*h*x*U) (hsw:s*w≤h*V)
   (hw2:w^2≤s*V)
   (hc:2*s*x^3≤2*h*s*U^2+3*s^2*x*U+3*h*x^2*U):
   2*s*(x+w)^3≤2*h*s*(U+V)^2+3*s^2*(x+w)*(U+V)+
     3*h*(x+w)^2*(U+V):=by
 have paid:=addP (addP hc (scale34 (3*w) hsx))
   (addP (scale34 (3*x^2+3*x*w) hsw) (scale34 (3*s*x+2*s*w) hw2))
 refine charge34 paid
   (2*h*s*(2*U*V+V^2)+s^2*w*V+3*h*(w^2*U+(x*w+w^2)*V)) ?_ ?_<;>ring
private lemma fourth34 {h s a b w U V:Pol}
   (hsq:a^2+b^2≤s*U) (hc:a^3+b^3≤h*U^2)
   (hsw:s*w≤h*V) (hw2:w^2≤s*V)
   (hm:a^2*b*w+a*b^2*w+a*b*w^2≤h*(a+b)*U*V):
   (a+b+w)^4≤3*s^2*(U+V)^2+6*h*(a+b+w)*(U+V)^2:=by
 have left:=addP (sideFourth34 hsq hc) (scale34 (4*w) hc)
 have middle:=addP (scale34 6 (mulP hsq hw2)) (scale34 12 hm)
 have last:(a+b)*w^3≤h*(a+b)*V^2:=by
   have h₁:=scale34 ((a+b)*w) hw2
   have h₂:=scale34 ((a+b)*V) hsw
   refine transP (charge34 h₁ 0 ?_ ?_) (charge34 h₂ 0 rfl ?_)<;>ring
 have paid:=addP (addP left middle) (addP (scale34 4 last) (mulP hw2 hw2))
 refine charge34 paid
   (2*s^2*V^2+2*h*(a+b+w)*U^2+12*h*w*U*V+2*h*(a+b+3*w)*V^2)
   ?_ ?_<;>ring
lemma grouped34 (h p r a b w P Q X Y Z W:Pol)
   (ha:p*a≤h*P) (hb:r*b≤h*Q)
   (hpw:p*w≤h*X) (hrw:r*w≤h*Y)
   (ha2:a^2≤p*P) (hb2:b^2≤r*Q)
   (hw:w^2≤r*X+r*Z+p*W):
   let s:=p+r
   let t:=a+b+w
   let u:=(P+Q)+(X+Y+Z+W)
   (h^3+2*h*s+t)^4≤(h^4+3*h^2*s+s^2+2*h*t+u)^3:=by
 have hsq:a^2+b^2≤(p+r)*(P+Q):=by
   refine charge34 (addP ha2 hb2) (p*Q+r*P) rfl ?_
   ring
 have hc:a^3+b^3≤h*(P+Q)^2:=by
   refine charge34 (addP (oneCube34 ha ha2) (oneCube34 hb hb2)) (2*h*P*Q) rfl ?_
   ring
 have hsw:(p+r)*w≤h*(X+Y+Z+W):=by
   refine charge34 (addP hpw hrw) (h*(Z+W)) ?_ ?_<;>ring
 have hw2:w^2≤(p+r)*(X+Y+Z+W):=by
   refine charge34 hw (p*(X+Y+Z)+r*(Y+W)) rfl ?_
   ring
 have hsx:=sideSquare34 ha hb hsq
 have h₃:=sideCube34 ha hb ha2 hb2 hc
 have hm:=mixedFourth34 ha hb hpw hrw ha2 hb2 hw
 exact gain34 h (p+r) (a+b+w) ((P+Q)+(X+Y+Z+W))
   (square34 hsx hsw) (cube34 hsx hsw hw2 h₃) (fourth34 hsq hc hsw hw2 hm)
end GW.ThreeReview
end
section
namespace GW.Splice
open GW.ThreeReview
variable {M:Mat} {o:ℕ} {S:Finset ℕ}
lemma loop34 (hM:Minor M) (ho:o ∉ S):
   (loop M S o 3)^4≤(loop M S o 4)^3:=by
 obtain ⟨P,N,hs,h⟩:=split_sides o S
 have hp:=h.side
 have hn:=h.rev.side
 have h1:two M o P P^2≤one M o P*three M o P P P:=by
   rw[sq]; exact middle hM hp P
 have h2:two M o N N^2≤one M o N*three M o N N N:=by
   rw[sq]; exact middle hM hn N
 have hr:one M o N*(two M o P N+two M o N P)≤
     M o o*(three M o P N N+three M o N N P):=by
   rw[add_comm (two M o P N),add_comm (three M o P N N)]
   exact mixed_sum hM hn P
 rw[loop_three ho,loop_four ho,split_one hs,split_two hs,split_three hs]
 exact grouped34 (M o o) (one M o P) (one M o N) (two M o P P) (two M o N N)
   (two M o P N+two M o N P) (three M o P P P) (three M o N N N)
   (three M o P P N+three M o N P P) (three M o P N N+three M o N N P)
   (three M o P N P) (three M o N P N) (join12 hM hp P) (join12 hM hn N)
   (mixed_sum hM hp N) hr h1 h2 (mixed_square hM h)
lemma loop35 (hM:Minor M) (ho:o ∉ S):
   (loop M S o 3)^5≤(loop M S o 5)^3:=by
 obtain ⟨P,N,hs,h⟩:=split_sides o S
 rw[loop_three ho,loop_five ho,split_two hs]
 exact gain35 (M o o) (one M o S) (two M o P P) (two M o N N)
   (two M o P N+two M o N P) (three M o S S S) (four M o S S S S) (four_bound hM hs h)
end GW.Splice
end
section
namespace GW
open Polynomial OMA.S_mo_330620
lemma gain (h p n t:Pol) (hp:p^2+n^2≤h*t):
   (h^2+(p+n))^3≤(h^3+2*h*(p+n)+t)^2:=by
 let s:=p+n
 have aux:s^3≤4*s*(p^2+n^2):=by
   convert moreP (s^3) (3*p^3+p^2*n+p*n^2+3*n^3) using 1
   dsimp [s]; ring
 have win:=transP aux (mulP (reflP (4*s)) hp)
 let c:=h^6+3*h^4*s+3*h^2*s^2
 have both:=addP (reflP c) win
 have result:=transP both (moreP _ (h^4*s+h^2*s^2+2*h^3*t+t^2))
 convert result using 1<;>dsimp [c,s]<;>ring
def singles (K':ℕ→ℕ→Pol) (o:ℕ) (S:Finset ℕ):Pol:=
 ∑x∈S,K' o x*K' x o
def doubles (K':ℕ→ℕ→Pol) (o:ℕ) (S T:Finset ℕ):Pol:=
 ∑x∈S,∑y∈T,K' o x*(K' x y*K' y o)
lemma glue (K':ℕ→ℕ→Pol) (o:ℕ) (S:Finset ℕ)
   (side:∀x∈S,∀y∈S,K' x o*K' o y≤K' x y*K' o o):
   singles K' o S^2≤K' o o*doubles K' o S S:=by
 unfold singles doubles
 rw[sq,Finset.sum_mul,Finset.mul_sum]
 apply sumP
 intro x hx
 rw[Finset.mul_sum,Finset.mul_sum]
 apply sumP
 intro y hy
 convert mulP (reflP (K' o x*K' y o)) (side x hx y hy) using 1<;>ring
lemma same_side (a b o:ℕ) (S:Finset ℕ):
   (singles (K a b) o (S.filter (·<o)))^2+
   (singles (K a b) o (S.filter (fun x=>¬ x<o)))^2≤
     K a b o o*doubles (K a b) o S S:=by
 let P:=S.filter (·<o)
 let M:=S.filter (fun x=>¬ x<o)
 let D:=doubles (K a b) o
 have hP:=glue (K a b) o P (by
   intro x hx y hy
   have h1:x<o:=(Finset.mem_filter.mp hx).2
   have h2:y<o:=(Finset.mem_filter.mp hy).2
   exact K_minor a b x o y o h1.le h2.le)
 have hM:=glue (K a b) o M (by
   intro x hx y hy
   have h1:¬ x<o:=(Finset.mem_filter.mp hx).2
   have h2:¬ y<o:=(Finset.mem_filter.mp hy).2
   rw[mul_comm,mul_comm (K a b x y)]
   exact K_minor a b o x o y (by omega) (by omega))
 have splitL (T:Finset ℕ):D P T+D M T=D S T:=by
   exact Finset.sum_filter_add_sum_filter_not S (·<o) _
 have splitR (T:Finset ℕ):D T P+D T M=D T S:=by
   unfold D doubles
   rw[←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro x _
   exact Finset.sum_filter_add_sum_filter_not S (·<o) _
 refine transP (addP hP hM) ?_
 rw[←mul_add]
 apply mulP (reflP _)
 change D P P+D M M≤D S S
 rw[←splitL S,←splitR P,←splitR M]
 convert moreP (D P P+D M M) (D P M+D M P) using 1
 ring
lemma paths32 (a b:ℕ) (ha:a≤b):
   twoReturn a b (3*a)^3≤threeReturn a b (3*a)^2:=by
 let o:=3*a
 let R:=Finset.range (3*b+1)
 let S:=R.erase o
 let h:=K a b o o
 let f:=singles (K a b) o
 let t:=doubles (K a b) o S S
 have ho:o∈R:=by simp only[R,o,Finset.mem_range]; omega
 have g:=gain h _ _ t (same_side a b o S)
 rw[show singles (K a b) o (S.filter (·<o))+
     singles (K a b) o (S.filter (fun x=>¬x<o))=f S from
     Finset.sum_filter_add_sum_filter_not S (·<o) _] at g
 have two:twoReturn a b o=h^2+f S:=by
   unfold twoReturn oneReturn
   rw[←Finset.add_sum_erase R _ ho]
   rw[sq]; rfl
 have three:threeReturn a b o=h^3+2*h*f S+t:=by
   unfold threeReturn
   rw[←Finset.add_sum_erase R _ ho,two]
   have rest:(∑i∈S,K a b o i*twoReturn a b i)=h*f S+t:=by
     unfold f t singles doubles
     rw[Finset.mul_sum,←Finset.sum_add_distrib]
     apply Finset.sum_congr rfl
     intro i _
     unfold twoReturn oneReturn
     rw[←Finset.add_sum_erase R _ ho,mul_add,Finset.mul_sum]
     dsimp [S,h]
     ring
   rw[rest]
   unfold h
   ring
 change (twoReturn a b o)^3≤(threeReturn a b o)^2
 rw[two,three]
 exact g
lemma ratio32 (a b:ℕ) (ha:a≤b):
   X^(a*(b-a)*2*(3-2)*3/2)*gb (2*b) (2*a)^3≤
     gb (3*b) (3*a)^2:=by
 have h:=paths32 a b ha
 rw[two_eq _ _ _ ha,three_eq _ _ _ ha,show (↑(3*a:ℕ):ℤ)-a=↑(2*a:ℕ) by omega,
     E_eq,E_eq,←mul_assoc,←mul_assoc,←pow_add,←pow_add,
     mul_pow,mul_pow,←pow_mul,←pow_mul] at h
 let e:=(6*a*b+tri (3*a))*2
 let r:=a*(b-a)*2*(3-2)*3/2
 have he:(5*a*b+tri (2*a))*3=e+r:=by
   obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le ha
   unfold e r
   rw[hc,Nat.add_sub_cancel_left]
   have ht (m:ℕ):2*tri m+m=m*m:=by
     induction m with
     | zero=>rfl
     | succ m ih=>rw[tri_step]; nlinarith
   have hr:a*c*2*(3-2)*3/2=a*c*3:=by
     rw[show a*c*2*(3-2)*3=a*c*3*2 by ring]
     omega
   rw[hr]
   nlinarith[ht (2*a),ht (3*a)]
 rw[he,pow_add,mul_assoc] at h
 intro i
 have h':=h (e+i)
 rw[coeff_X_pow_mul_eq _ e (e+i),coeff_X_pow_mul_eq _ e (e+i)] at h'
 simpa only[if_pos (Nat.le_add_right e i),Nat.add_sub_cancel_left] using h'
end GW
end
section
namespace GW
open Polynomial OMA.S_mo_330620
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-330620.R1.lean#L405-L719 (via LTS Wiki)
-- @mwiederrecht, Vandermonde bound, shifts and GCD scaling.








lemma small (a b j k:ℕ) (ha:a≤b) (hj:j≤k) (hsmall:j≤2):
   X^(a*(b-a)*j*(k-j)*k/2)*gb (j*b) (j*a)^k≤
     gb (k*b) (k*a)^j:=by
 by_cases hd:j ∣ k
 · exact case_dvd ha hj hd
 by_cases h:j=0
 · subst j; exact case_j_zero a b k
 have ht:j=2:=by
   by_contra he
   have:j=1:=by omega
   exact hd (this.symm ▸ one_dvd k)
 subst j
 let q:=(k-3)/2
 have hk:k=3+q*2:=by
   have hn:k%2≠0:=fun he=>hd (Nat.dvd_of_mod_eq_zero he)
   unfold q
   omega
 rw[hk]
 exact step_add_mul_j ha (by decide:2≤3) q (ratio32 a b ha)
end GW
end
section
namespace GW.Renewal
open Polynomial OMA.S_mo_330620
def plain (a b L:ℕ):ℕ→ℕ→Pol
 | 0,x=> if x=L*a then 1 else 0
 | n+1,x=>∑i∈Finset.range (L*b+1),K a b x i*plain a b L n i
def plainShift (a b L n:ℕ):ℕ:=
 a*b*(n*(L-n)+tri (n+1))
def plainExp (a b L n:ℕ):ℕ:=plainShift a b L n+tri (n*a)
lemma plainShift_succ (a b L n:ℕ) (hn:n+1≤L):
   plainShift a b L (n+1)=b*((L-n)*a)+plainShift a b L n:=by
 unfold plainShift
 rw[tri_step (n+1),show L-n=L-(n+1)+1 by omega]
 ring
lemma shiftSum_bound (b a x n d e B:ℕ) (hd:n+d≤B):
   (∑i∈Finset.range (B+1),K a b x i*(X^e*E n ((i:ℤ)-d)))=
     X^(b*d+e)*E (b+n) ((a:ℤ)+x-d):=by
 rw[E_split,Finset.mul_sum]
 symm
 refine Finset.sum_of_injOn (fun i:ℕ=> i+d)
   (by intro i _ j _ h; dsimp at h; omega)
   (by intro i hi; simp only[Finset.mem_coe,Finset.mem_range] at hi ⊢; omega) ?_ ?_
 · intro i _ hi
   have hzero:E n ((i:ℤ)-d)=0:=by
     apply E_zero
     by_contra bad
     apply hi
     refine ⟨i-d,?_,?_⟩
     · simp only[Finset.mem_coe,Finset.mem_range]; omega
     · dsimp; omega
   rw[hzero,mul_zero,mul_zero]
 · intro i _
   unfold K
   rw[show ((i+d:ℕ):ℤ)-d=(i:ℤ) by omega,
       show (a:ℤ)+x-↑(i+d:ℕ)=a+x-d-i by omega,
       Nat.mul_add,pow_add,pow_add]
   ring
lemma plain_shift (a b L n:ℕ) (hab:a≤b) (hn:n≤L):
   ∀x:ℕ,plain a b L n x=
     X^(plainShift a b L n)*E (n*b) ((x:ℤ)-↑((L-n)*a:ℕ)):=by
 induction n with
 | zero=>
   intro x
   have hz:plainShift a b L 0=0:=by simp[plainShift,tri]
   rw[plain,hz,pow_zero,one_mul,zero_mul,E,Nat.sub_zero]
   by_cases hx:x=L*a
   · rw[if_pos hx,if_pos (by omega)]
   · rw[if_neg hx,if_neg (by omega)]
 | succ n ih=>
   intro x
   have hn':n≤L:=by omega
   have hfit:n*b+(L-n)*a≤L*b:=by
     calc
       _≤n*b+(L-n)*b:=Nat.add_le_add_left (Nat.mul_le_mul_left _ hab) _
       _=L*b:=by rw[←Nat.add_mul,Nat.add_sub_of_le hn']
   have hstep:(a:ℤ)+x-↑((L-n)*a:ℕ)=
       (x:ℤ)-↑((L-(n+1))*a:ℕ):=by
     have he:(L-n)*a=(L-(n+1))*a+a:=by
       rw[show L-n=L-(n+1)+1 by omega,Nat.add_mul,one_mul]
     rw[he]
     omega
   rw[plain]
   simp_rw [ih hn']
   rw[shiftSum_bound b a x (n*b) ((L-n)*a) (plainShift a b L n) (L*b) hfit,
       plainShift_succ a b L n hn,show b+n*b=(n+1)*b by ring,hstep]
lemma plain_eq (a b L n:ℕ) (hab:a≤b) (hn:n≤L):
   plain a b L n (L*a)=
     X^(plainExp a b L n)*gb (n*b) (n*a):=by
 have he:L*a=(L-n)*a+n*a:=by
   rw[←Nat.add_mul,Nat.sub_add_cancel hn]
 have hidx:((L*a:ℕ):ℤ)-↑((L-n)*a:ℕ)=↑(n*a:ℕ):=by
   rw[he]
   omega
 unfold plainExp
 rw[plain_shift a b L n hab hn,hidx,E_eq,←mul_assoc,←pow_add]
private lemma twice_tri_add (n:ℕ):2*tri n+n=n*n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   calc
     _=(2*tri n+n)+(2*n+1):=by rw[tri_step]; ring
     _=_:=by rw[ih]; ring
lemma plainExp_double (a b L n:ℕ) (hab:a≤b) (hn:n≤L):
   2*plainExp a b L n+n*a+n*n*a*(b-a)=
     n*a*b*(2*L+1):=by
 unfold plainExp plainShift
 rw[tri_step]
 calc
   _=a*b*(2*n*(L-n)+(2*tri n+n)+n)+
       (2*tri (n*a)+n*a)+n*n*a*(b-a):=by ring
   _=a*b*(2*n*(L-n)+n*n+n)+
       n*n*a*((b-a)+a):=by
         rw[twice_tri_add n,twice_tri_add (n*a)]
         ring
   _=n*a*b*(2*((L-n)+n)+1):=by rw[Nat.sub_add_cancel hab]; ring
   _=_:=by rw[Nat.sub_add_cancel hn]
lemma plainExp_compare (a b L j k:ℕ) (hab:a≤b) (hjk:j≤k) (hk:k≤L):
   k*plainExp a b L j=
     j*plainExp a b L k+a*(b-a)*j*(k-j)*k/2:=by
 have hdeg:a*(b-a)*j*(k-j)*k+k*(j*j*a*(b-a))=
     j*(k*k*a*(b-a)):=by
   calc
     _=a*(b-a)*j*((k-j)+j)*k:=by ring
     _=_:=by rw[Nat.sub_add_cancel hjk]; ring
 have hsum:
     2*(k*plainExp a b L j)+(k*(j*a)+k*(j*j*a*(b-a)))=
     2*(j*plainExp a b L k)+a*(b-a)*j*(k-j)*k+
       (k*(j*a)+k*(j*j*a*(b-a))):=by
   calc
     _=k*(2*plainExp a b L j+j*a+j*j*a*(b-a)):=by ring
     _=j*(2*plainExp a b L k+k*a+k*k*a*(b-a)):=by
       rw[plainExp_double a b L j hab (le_trans hjk hk),plainExp_double a b L k hab hk]
       ring
     _=2*(j*plainExp a b L k)+k*(j*a)+j*(k*k*a*(b-a)):=by ring
     _=_:=by rw[←hdeg]; ring
 omega
end GW.Renewal
end
section
namespace GW.Splice
open Polynomial Finset OMA.S_mo_330620 GW.Renewal
lemma unmarked (a b L n x:ℕ) (hab:a≤b):
   (marked (K a b) ((range (L*b+1)).erase (L*a)) (L*a) n x).eval 1=
     plain a b L n x:=by
 induction n generalizing x with
 | zero=>
   simp only[marked,plain]
   split<;>simp
 | succ n ih=>
   have ho:L*a∈range (L*b+1):=
     mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left L hab))
   rw[marked,plain,eval_add,eval_finsetSum]
   simp only[eval_mul,eval_monomial,one_pow,mul_one,ih]
   exact add_sum_erase _ (fun i=>K a b x i*plain a b L n i) ho
lemma gaussian_loop (a b L n:ℕ) (hab:a≤b) (hn:n≤L):
   loop (K a b) ((range (L*b+1)).erase (L*a)) (L*a) n=
     X^(plainExp a b L n)*gb (n*b) (n*a):=
 (unmarked a b L n (L*a) hab).trans (plain_eq a b L n hab hn)
lemma ratio3 (a b k:ℕ) (ha:a≤b) (hk:k=4∨k=5):
   X^(a*(b-a)*3*(k-3)*k/2)*gb (3*b) (3*a)^k≤
     gb (k*b) (k*a)^3:=by
 have hjk:3≤k:=by omega
 have hm:Minor (K a b):=K_minor a b
 have both:(loop (K a b) ((range (k*b+1)).erase (k*a)) (k*a) 3)^k≤
     (loop (K a b) ((range (k*b+1)).erase (k*a)) (k*a) k)^3:=by
   rcases hk with h|h
   · subst k
     exact loop34 hm (by simp)
   · subst k
     exact loop35 hm (by simp)
 rw[gaussian_loop a b k 3 ha hjk,gaussian_loop a b k k ha le_rfl,mul_pow,mul_pow,
     ←pow_mul,←pow_mul,Nat.mul_comm (plainExp a b k 3) k,
     Nat.mul_comm (plainExp a b k k) 3,
     plainExp_compare a b k 3 k ha hjk le_rfl,pow_add,mul_assoc] at both
 intro i
 simpa only[Polynomial.coeff_X_pow_mul] using both (i+3*plainExp a b k k)
end GW.Splice
namespace GW
open Polynomial OMA.S_mo_330620
lemma small3 (a b j k:ℕ) (ha:a≤b) (hj:j≤k) (hsmall:j≤3):
   X^(a*(b-a)*j*(k-j)*k/2)*gb (j*b) (j*a)^k≤
     gb (k*b) (k*a)^j:=by
 by_cases h:j≤2
 · exact small a b j k ha hj h
 have he:j=3:=by omega
 subst j
 by_cases hd:3 ∣ k
 · exact case_dvd ha hj hd
 let q:=(k-3)/3
 have hk:k=4+q*3∨k=5+q*3:=by
   have hn:k%3≠0:=fun he=>hd (Nat.dvd_of_mod_eq_zero he)
   unfold q
   omega
 rcases hk with h4|h5
 · rw[h4]
   exact step_add_mul_j ha (by decide:3≤4) q (Splice.ratio3 a b _ ha (Or.inl rfl))
 · rw[h5]
   exact step_add_mul_j ha (by decide:3≤5) q (Splice.ratio3 a b _ ha (Or.inr rfl))
end GW
namespace QDom
open OMA.S_mo_330620
lemma proof_H1:H1:=by
 intro a b j k _ hab _ hj hjk _ _
 exact fun i _ _=>GW.small3 a b j k (by omega) hjk.le hj i
end QDom
end
namespace GW.Tiny
open Polynomial OMA.S_mo_330620
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-330620.R1.lean (via LTS Wiki)
-- @mwiederrecht, the three boundary lemmas.


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93337b18b296fa929f9ce81158710484545591f0/proofs/mo-330620.R1.H2.lean
-- @apullin, exact evaluation in a power-of-two radix and guard-bit comparison.
private def chunkPow (x n:ℕ):ℕ:=(x^32)^(n/32)*x^(n % 32)
private lemma chunkPow_eq (x n:ℕ):chunkPow x n=x^n:=by
 rw[chunkPow,←pow_mul,←pow_add,Nat.div_add_mod]
private def qProd (q w:ℕ):ℕ→ℕ
 | 0=>1
 | r+1=>qProd q w r*(q^(w+r+1)-1)
private def evalGaussian (q w r:ℕ):ℕ:=qProd q w r/qProd q 0 r
private def guardMask (bits d:ℕ):=
 let q:=2^(bits+1)
 2^bits*((chunkPow q d-1)/(q-1))
private def guardCheck (bits d x y:ℕ):Bool:=
 let q:=2^(bits+1)
 let mask:=guardMask bits d
 let upper:=chunkPow q d
 decide (((y % upper+mask-x % upper) &&& mask)=mask)
private def laneBits (a j k:ℕ):=8*(a*j*k)
private def smallCheck (a j k c:ℕ):Bool:=
 let bits:=laneBits a j k
 let q:=2^(bits+1)
 let s:=a*c*j*(k-j)*k/2
 guardCheck bits (j*k^2*a*c/2+1)
   (chunkPow q s*evalGaussian q (j*c) (j*a)^k)
   (evalGaussian q (k*c) (k*a)^j)
private noncomputable def pack (q:ℕ) (p:Polynomial ℕ):ℕ:=
 p.sum fun i v=>v*q^i
private lemma pack_monomial (q i v:ℕ):pack q (monomial i v)=v*q^i:=by
 unfold pack
 rw[sum_monomial_index _ _ (by simp)]
private lemma pack_X (q i:ℕ):pack q (X^i)=q^i:=by
 rw[X_pow_eq_monomial,pack_monomial,one_mul]
private lemma pack_add (q:ℕ) (p r:Polynomial ℕ):pack q (p+r)=pack q p+pack q r:=by
 unfold pack
 apply sum_add_index<;>simp[add_mul]
private lemma pack_mul (q:ℕ) (p r:Polynomial ℕ):pack q (p*r)=pack q p*pack q r:=by
 induction p using Polynomial.induction_on' with
 | add p p' h₁ h₂=>simp only[add_mul,pack_add,h₁,h₂]
 | monomial i a=>
   induction r using Polynomial.induction_on' with
   | add p p' h₁ h₂=>simp only[mul_add,pack_add,h₁,h₂]
   | monomial j b=>rw[monomial_mul_monomial,pack_monomial,pack_monomial,pack_monomial,pow_add]; ring
private lemma pack_zero (q:ℕ):pack q 0=0:=by simp[pack]
private lemma pack_one (q:ℕ):pack q 1=1:=by simpa only[pow_zero] using pack_X q 0
private lemma pack_pow (q:ℕ) (p:Polynomial ℕ) (n:ℕ):pack q (p^n)=pack q p^n:=by
 induction n with
 | zero=>simp[pack_one]
 | succ n ih=>rw[pow_succ,pack_mul,ih,pow_succ]
private lemma qProd_first (q w r:ℕ):qProd q w (r+1)=(q^(w+1)-1)*qProd q (w+1) r:=by
 induction r with
 | zero=>simp[qProd]
 | succ r ih=>
   rw[qProd,ih,qProd,mul_assoc,show w+(r+1)+1=w+1+r+1 by omega]
private lemma qProd_pos (q w r:ℕ) (hq:1<q):0<qProd q w r:=by
 induction r with
 | zero=>simp[qProd]
 | succ r ih=>
   rw[qProd]
   exact Nat.mul_pos ih (by have h:=Nat.one_lt_pow (show w+r+1≠0 by omega) hq; omega)
private lemma packGaussianProd (q w r:ℕ) (hq:1<q):
   pack q (gb (w+r) r)*qProd q 0 r=qProd q w r:=by
 induction w generalizing r with
 | zero=>simp[gb_self,pack_one]
 | succ w ihw=>
   induction r with
   | zero=>simp[gb_zero_right,pack_one,qProd]
   | succ r ihr=>
     have heq:gb (w+1+(r+1)) (r+1)=
         gb (w+1+r) r+X^(r+1)*gb (w+(r+1)) (r+1):=by
       rw[show w+1+(r+1)=w+1+r+1 by omega,gb]
       rw[show w+1+r=w+(r+1) by omega]
     rw[heq,pack_add,pack_mul,pack_X,add_mul,mul_assoc (q^(r+1)),ihw]
     have h₁:pack q (gb (w+1+r) r)*qProd q 0 (r+1)=
         qProd q (w+1) r*(q^(r+1)-1):=by
       rw[qProd,zero_add,←mul_assoc,ihr]
     rw[h₁,qProd_first q w r]
     change _=qProd q (w+1) r*(q^(w+1+r+1)-1)
     have hq1:=Nat.one_le_pow (r+1) q (by omega)
     have hq2:=Nat.one_le_pow (w+1) q (by omega)
     have hs:(q^(r+1)-1)+q^(r+1)*(q^(w+1)-1)=q^(w+1+r+1)-1:=by
       have he:q^(r+1)*(q^(w+1)-1)+q^(r+1)=q^(w+1+r+1):=by
         calc
           _=q^(r+1)*((q^(w+1)-1)+1):=by rw[Nat.mul_add,mul_one]
           _=_:=by
             rw[Nat.sub_add_cancel hq2,←pow_add]
             congr 1
             omega
       omega
     calc
       _=qProd q (w+1) r*((q^(r+1)-1)+q^(r+1)*(q^(w+1)-1)):=by ring
       _=_:=by rw[hs]
private lemma pack_gaussian (q w r:ℕ) (hq:1<q):
   pack q (gb (w+r) r)=evalGaussian q w r:=by
 rw[evalGaussian,←packGaussianProd q w r hq,Nat.mul_div_cancel _ (qProd_pos q 0 r hq)]
private lemma pack_at_one (n r:ℕ):pack 1 (gb n r)=n.choose r:=by
 induction n generalizing r with
 | zero=>cases r<;>simp[gb,pack_zero,pack_one]
 | succ n ih=>
   cases r with
   | zero=>simp[gb_zero_right,pack_one]
   | succ r=>rw[gb,pack_add,pack_mul,pack_X,one_pow,one_mul,ih,ih,Nat.choose_succ_succ]
private lemma choose_le_power (n r:ℕ):n.choose r≤n^r:=by
 induction n generalizing r with
 | zero=>cases r<;>simp
 | succ n ih=>
   cases r with
   | zero=>simp
   | succ r=>
     rw[Nat.choose_succ_succ]
     calc
       _≤n^r+n^(r+1):=Nat.add_le_add (ih _) (ih _)
       _=(n+1)*n^r:=by rw[pow_succ,add_mul]; ring
       _≤(n+1)*(n+1)^r:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
       _=_:=(pow_succ' _ _).symm
private lemma coeff_le_pack_one (p:Polynomial ℕ) (i:ℕ):p.coeff i≤pack 1 p:=by
 by_cases h:p.coeff i=0
 · simp[h]
 unfold pack
 rw[sum_def]
 simp only[one_pow,mul_one]
 exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (mem_support_iff.mpr h)
private lemma pack_range (q:ℕ) (p:Polynomial ℕ) (N:ℕ) (h:∀j∈p.support,j<N):
   pack q p=∑j∈Finset.range N,p.coeff j*q^j:=by
 unfold pack
 rw[sum_def]
 apply Finset.sum_subset (fun j hj=>Finset.mem_range.mpr (h _ hj))
 intro j _ hj
 have he:p.coeff j=0:=by by_contra hn; exact hj (mem_support_iff.mpr hn)
 simp[he]
private lemma digits_of_range (q N:ℕ) (f:ℕ→ℕ) (hq:0<q) (hf:∀i<N,f i<q)
   (i:ℕ) (hi:i<N):((∑j∈Finset.range N,f j*q^j)/q^i) % q=f i:=by
 induction N generalizing f i with
 | zero=>omega
 | succ N ih=>
   have he:(∑j∈Finset.range (N+1),f j*q^j)=f 0+q*(∑j∈Finset.range N,f (j+1)*q^j):=by
     rw[Finset.sum_range_succ',Finset.mul_sum,pow_zero,mul_one,add_comm]
     congr 1
     apply Finset.sum_congr rfl
     intro j _
     rw[pow_succ]; ring
   rw[he]
   cases i with
   | zero=>rw[pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf _ hi)]
   | succ i=>
     rw[pow_succ' q i,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (hf 0 (by omega)),zero_add]
     exact ih (fun j=>f (j+1)) (fun j hj=>hf _ (by omega)) i (by omega)
private def encode (q d:ℕ) (f:ℕ→ℕ):ℕ:=∑j∈Finset.range d,f j*q^j
private lemma encode_lt (q d:ℕ) (f:ℕ→ℕ) (hf:∀i<d,f i<q):encode q d f<q^d:=by
 induction d with
 | zero=>simp[encode]
 | succ d ih=>
   have h:=ih (fun i hi=>hf _ (by omega))
   unfold encode at h ⊢
   rw[Finset.sum_range_succ,pow_succ]
   calc
     _<q^d+f d*q^d:=Nat.add_lt_add_right h _
     _=(f d+1)*q^d:=by ring
     _≤_:=by rw[mul_comm (q^d) q]; exact Nat.mul_le_mul_right _ (hf d (by omega))
private lemma pack_mod (q d:ℕ) (p:Polynomial ℕ) (h:∀i<d,p.coeff i<q):
   pack q p % q^d=encode q d p.coeff:=by
 let N:=max (p.support.sup id+1) d
 have hN (j:ℕ) (hj:j∈p.support):j<N:=by
   have h₁:j≤p.support.sup id:=Finset.le_sup (f:=id) hj
   exact (Nat.lt_succ_of_le h₁).trans_le (le_max_left _ _)
 have hNd:d≤N:=le_max_right _ _
 obtain ⟨r,hr⟩:=Nat.exists_eq_add_of_le hNd
 rw[pack_range q p N hN,hr,Finset.sum_range_add]
 have he:(∑i∈Finset.range r,p.coeff (d+i)*q^(d+i))=
     q^d*(∑i∈Finset.range r,p.coeff (d+i)*q^i):=by
   rw[Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw[pow_add]; ring
 rw[he,Nat.add_mul_mod_self_left]
 exact Nat.mod_eq_of_lt (encode_lt q d p.coeff h)
private lemma geom_exact (q d:ℕ) (hq:1<q):
   (∑j∈Finset.range d,q^j)=(q^d-1)/(q-1):=by
 have he:(∑j∈Finset.range d,q^j)*(q-1)+1=q^d:=by
   induction d with
   | zero=>simp
   | succ d ih=>
     rw[Finset.sum_range_succ,Nat.add_mul,pow_succ]
     calc
       _=((∑j∈Finset.range d,q^j)*(q-1)+1)+q^d*(q-1):=by ring
       _=q^d*(q-1+1):=by rw[ih,Nat.mul_add,mul_one]; ring
       _=_:=by rw[Nat.sub_add_cancel (by omega:1≤q)]
 rw[←he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]
private lemma encode_mask (bits d:ℕ):
   encode (2^(bits+1)) d (fun _=>2^bits)=guardMask bits d:=by
 simp only[encode,guardMask,chunkPow_eq]
 rw[←Finset.mul_sum,geom_exact]
 exact Nat.one_lt_pow (by omega) (by decide)
private lemma topBit_iff (bits x:ℕ) (h:x<2^(bits+1)):
   x.testBit bits=true↔2^bits≤x:=by
 have hp:0<(2:ℕ)^bits:=by positivity
 have hl:x/2^bits<2:=(Nat.div_lt_iff_lt_mul hp).mpr (by rw[←pow_succ' 2 bits]; exact h)
 rw[Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,Nat.mod_eq_of_lt hl]
 have he:x/2^bits=1↔1≤x/2^bits:=by omega
 rw[he,Nat.le_div_iff_mul_le hp,one_mul]
private lemma bit_at_digit (bits z i:ℕ):
   ((z/(2^(bits+1))^i) % (2^(bits+1))).testBit bits=z.testBit ((bits+1)*i+bits):=by
 rw[Nat.testBit_mod_two_pow,←pow_mul,Nat.testBit_div_two_pow]
 simp[Nat.add_comm]
private lemma mask_coeff_le (bits d:ℕ) (p r:Polynomial ℕ) (hp:∀i,p.coeff i<2^bits)
   (hr:∀i,r.coeff i<2^bits) (h:guardCheck bits d (pack (2^(bits+1)) p) (pack (2^(bits+1)) r)=true)
   (i:ℕ) (hi:i<d):p.coeff i≤r.coeff i:=by
 let K:ℕ:=2^bits
 let q:ℕ:=2^(bits+1)
 let g:=guardMask bits d
 let z:=pack q r % q^d+g-pack q p % q^d
 let f (j:ℕ):=r.coeff j+K-p.coeff j
 have hq:0<q:=by dsimp [q]; positivity
 have hqy:q=K+K:=by dsimp [q,K]; rw[pow_succ]; ring
 have hz:z=encode q d f:=by
   dsimp only[z]
   rw[pack_mod _ _ _ (fun j _=>(hr j).trans (by omega)),pack_mod _ _ _ (fun j _=>(hp j).trans (by omega))]
   have he:encode q d p.coeff+encode q d f=encode q d r.coeff+g:=by
     have hg:g=encode q d (fun _=>K):=(encode_mask bits d).symm
     rw[hg]
     unfold encode
     simp only[←Finset.sum_add_distrib,←Nat.add_mul]
     apply Finset.sum_congr rfl
     intro j _
     exact congrArg (·*q^j) (Nat.add_sub_of_le ((hp j).le.trans (Nat.le_add_left _ _)))
   omega
 have hm:(z &&& g)=g:=by
   have h':=of_decide_eq_true h
   simpa only[chunkPow_eq] using h'
 have hb:=congrArg (fun x:ℕ=>x.testBit ((bits+1)*i+bits)) hm
 rw[Nat.testBit_and,←bit_at_digit bits z i,←bit_at_digit bits g i] at hb
 have hzg:(z/q^i) % q=f i:=by
   rw[hz]
   exact digits_of_range q d f hq (fun j _=>by
     have hh:r.coeff j<K:=hr j
     dsimp [f]
     omega) i hi
 have hgg:(g/q^i) % q=K:=by
   change (guardMask bits d/q^i) % q=K
   rw[←encode_mask bits d]
   exact digits_of_range q d (fun _=>K) hq (fun _ _=>by omega) i hi
 change ((z/q^i % q).testBit bits && (g/q^i % q).testBit bits)=(g/q^i % q).testBit bits at hb
 rw[hzg,hgg,(topBit_iff bits K (by change K<q; omega)).mpr le_rfl] at hb
 have hf:f i<q:=by
   have hh:r.coeff i<K:=hr i
   dsimp [f]
   omega
 have hfi:K≤f i:=(topBit_iff bits (f i) hf).mp (by simpa using hb)
 dsimp [f] at hfi
 have hp':p.coeff i<K:=hp i
 omega
private lemma small_apply (a j k c i:ℕ) (ha:0<a) (hj:0<j) (hjk:j≤k)
   (hkb:k*(c+a)<256) (h:smallCheck a j k c=true) (hi:2*i≤j*k^2*a*c):
   (X^(a*c*j*(k-j)*k/2)*gb (j*(c+a)) (j*a)^k).coeff i≤
     (gb (k*(c+a)) (k*a)^j).coeff i:=by
 let s:=a*c*j*(k-j)*k/2
 let M:=a*j*k
 let bits:=laneBits a j k
 let q:=2^(bits+1)
 let p:=X^s*gb (j*(c+a)) (j*a)^k
 let r:=gb (k*(c+a)) (k*a)^j
 have hm:0<M:=by dsimp [M]; exact Nat.mul_pos (Nat.mul_pos ha hj) (by omega)
 have hq:1<q:=Nat.one_lt_pow (by omega) (by decide)
 have hbase:(2:ℕ)^bits=256^M:=by dsimp [bits,laneBits]; rw[pow_mul]; rfl
 have pack_lt (x y:ℕ) (hxy:x≤k) (hM:x*a*y=M):
     pack 1 (gb (x*(c+a)) (x*a)^y)<2^bits:=by
   rw[pack_pow,pack_at_one,hbase]
   calc
     _≤((x*(c+a))^(x*a))^y:=Nat.pow_le_pow_left (choose_le_power _ _) _
     _=(x*(c+a))^M:=by rw[←pow_mul,hM]
     _<_:=Nat.pow_lt_pow_left ((Nat.mul_le_mul_right _ hxy).trans_lt hkb) hm.ne'
 have hp (n:ℕ):p.coeff n<2^bits:=by
   apply (coeff_le_pack_one p n).trans_lt
   dsimp [p]
   rw[pack_mul,pack_X,one_pow,one_mul]
   exact pack_lt j k hjk (by dsimp [M]; ring)
 have hr (n:ℕ):r.coeff n<2^bits:=
   (coeff_le_pack_one r n).trans_lt (pack_lt k j le_rfl (by dsimp [M]; ring))
 have hL:pack q p=q^s*evalGaussian q (j*c) (j*a)^k:=by
   dsimp [p]
   rw[pack_mul,pack_X,pack_pow,Nat.mul_add,pack_gaussian _ _ _ hq]
 have hR:pack q r=evalGaussian q (k*c) (k*a)^j:=by
   dsimp [r]
   rw[pack_pow,Nat.mul_add,pack_gaussian _ _ _ hq]
 have he:i<j*k^2*a*c/2+1:=by omega
 apply mask_coeff_le bits _ p r hp hr _ i he
 change guardCheck bits _ (pack q p) (pack q r)=true
 rw[hL,hR]
 simpa only[smallCheck,chunkPow_eq] using h
private lemma five_widths (a j k c:ℕ) (h₁:1≤c) (h₂:c<6)
   (e₁:smallCheck a j k 1=true) (e₂:smallCheck a j k 2=true)
   (e₃:smallCheck a j k 3=true) (e₄:smallCheck a j k 4=true)
   (e₅:smallCheck a j k 5=true):smallCheck a j k c=true:=by
 rcases (show c=1∨c=2∨c=3∨c=4∨c=5 by omega) with e|e|e|e|e
 · exact e.symm ▸ e₁
 · exact e.symm ▸ e₂
 · exact e.symm ▸ e₃
 · exact e.symm ▸ e₄
 · exact e.symm ▸ e₅
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma first_four (c:ℕ) (h₁:1≤c) (h₂:c<6):
   smallCheck 1 4 5 c=true∧smallCheck 1 4 7 c=true:=by
 constructor<;>apply five_widths _ _ _ _ h₁ h₂<;>decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma first_five (c:ℕ) (h₁:1≤c) (h₂:c<6):
   smallCheck 1 5 6 c=true∧smallCheck 1 5 7 c=true∧
   smallCheck 1 5 8 c=true∧smallCheck 1 5 9 c=true:=by
 refine ⟨?_,?_,?_,?_⟩<;>apply five_widths _ _ _ _ h₁ h₂<;>decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma first_six (c:ℕ) (h₁:1≤c) (h₂:c<6):
   smallCheck 1 6 7 c=true:=by
 apply five_widths _ _ _ _ h₁ h₂<;>decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private lemma second_four (c:ℕ) (h₁:2≤c) (h₂:c<12):
   smallCheck 2 4 5 c=true:=by
 rcases (show c=2∨c=3∨c=4∨c=5∨c=6∨c=7∨
               c=8∨c=9∨c=10∨c=11 by omega) with e|e|e|e|e|e|e|e|e|e<;>
   subst c<;>decide +kernel
private lemma classification (a j k c:ℕ) (ha:1≤a) (hj:4≤j)
   (hjk:j<k) (hk:k<2*j) (hco:Nat.Coprime j k)
   (hJ:a*j*k<56) (hc:a≤c) (hc':c<6*a):
   smallCheck a j k c=true:=by
 have hu:j≤6:=by
   by_contra hn
   have hb:=Nat.mul_le_mul (Nat.mul_le_mul ha (show 7≤j by omega)) (show 8≤k by omega)
   omega
 have hv:a≤2:=by
   by_contra hn
   have hb:=Nat.mul_le_mul (Nat.mul_le_mul (show 3≤a by omega) hj) (show 5≤k by omega)
   omega
 rcases (show a=1∨a=2 by omega) with e|e<;>subst a
 · rcases (show j=4∨j=5∨j=6 by omega) with e|e|e<;>subst j
   · have h:=first_four c hc hc'
     rcases (show k=5∨k=6∨k=7 by omega) with e|e|e<;>subst k
     · exact h.1
     · exact False.elim ((by decide:¬ Nat.Coprime 4 6) hco)
     · exact h.2
   · have h:=first_five c hc hc'
     rcases (show k=6∨k=7∨k=8∨k=9 by omega) with e|e|e|e<;>subst k
     · exact h.1
     · exact h.2.1
     · exact h.2.2.1
     · exact h.2.2.2
   · rcases (show k=7∨k=8∨k=9 by omega) with e|e|e<;>subst k
     · exact first_six c hc hc'
     · exact False.elim ((by decide:¬ Nat.Coprime 6 8) hco)
     · exact False.elim ((by decide:¬ Nat.Coprime 6 9) hco)
 · have hj4:j=4:=by
     by_contra hn
     have hb:=Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show 5≤j by omega)) (show 6≤k by omega)
     omega
   subst j
   rcases (show k=5∨k=6 by omega) with e|e<;>subst k
   · exact second_four c hc hc'
   · exact False.elim ((by decide:¬ Nat.Coprime 4 6) hco)
lemma forty_five (a b j k i:ℕ) (ha:1≤a) (hab:2*a≤b)
   (hj:4≤j) (hjk:j<k) (hk:k<2*j) (hco:Nat.Coprime j k)
   (hJ:a*j*k<56) (hc:b-a<6*a) (hi:2*i≤j*k^2*a*(b-a)):
   (X^(a*(b-a)*j*(k-j)*k/2)*gb (j*b) (j*a)^k).coeff i≤
     (gb (k*b) (k*a)^j).coeff i:=by
 have hu:a≤2:=by
   by_contra hn
   have hb:=Nat.mul_le_mul (Nat.mul_le_mul (show 3≤a by omega) hj) (show 5≤k by omega)
   omega
 have hv:j≤6:=by
   by_contra hn
   have hb:=Nat.mul_le_mul (Nat.mul_le_mul ha (show 7≤j by omega)) (show 8≤k by omega)
   omega
 have hm:k*(b-a+a)<256:=by
   have hb:=Nat.mul_le_mul (show k≤11 by omega) (show b-a+a≤13 by omega)
   omega
 have h:=small_apply a j k (b-a) i ha (by omega) hjk.le hm
   (classification a j k (b-a) ha hj hjk hk hco hJ (by omega) hc) hi
 rwa[Nat.sub_add_cancel (show a≤b by omega)] at h
end GW.Tiny
section
namespace GW.Tilt
open Real Polynomial Finset OMA.S_mo_330620
def point (q:ℝ):Pol→+*ℝ:=eval₂RingHom (Nat.castRingHom ℝ) q
def grid (q:ℝ) (m n:ℕ):ℝ:=point q (gb (m+n) m)
def qi (q:ℝ) (n:ℕ):ℝ:=∑i∈range n,q^i
def fac (q:ℝ):ℕ→ℝ
 | 0=>1
 | n+1=>fac q n*qi q (n+1)
lemma fac_step (q:ℝ) (m:ℕ):fac q (m+1)=fac q m*qi q (m+1):=rfl
lemma point_X (q:ℝ):point q X=q:=eval₂_X _ _
lemma qi_add (q:ℝ) (m n:ℕ):
   qi q (m+n)=qi q m+q^m*qi q n:=by
 unfold qi
 rw[sum_range_add,Finset.mul_sum]
 simp only[pow_add]
lemma qi_succ (q:ℝ) (n:ℕ):qi q (n+1)=qi q n+q^n:=by
 exact sum_range_succ _ n
lemma qi_one (n:ℕ):qi 1 n=n:=by simp[qi]
lemma qi_pos {q:ℝ} (hq:0<q) (n:ℕ):0<qi q (n+1):=by
 rw[qi_succ]
 exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _=>by positivity)
   (by positivity)
lemma fac_pos {q:ℝ} (hq:0<q) (n:ℕ):0<fac q n:=by
 induction n with
 | zero=>simp[fac]
 | succ n ih=>rw[fac]; exact mul_pos ih (qi_pos hq n)
lemma grid_step (q:ℝ) (m n:ℕ):
   grid q (m+1) (n+1)=grid q m (n+1)+q^(m+1)*grid q (m+1) n:=by
 unfold grid
 rw[show m+1+(n+1)=m+(n+1)+1 by omega,
   show m+1+n=m+(n+1) by omega,gb,map_add,map_mul,map_pow,point_X]
lemma grid_fac (q:ℝ) (m n:ℕ):
   grid q m n*fac q m*fac q n=fac q (m+n):=by
 induction m generalizing n with
 | zero=>simp[grid,gb_zero_right,fac]
 | succ m ih=>
   induction n with
   | zero=>simp[grid,gb_self,fac]
   | succ n hin=>
     rw[grid_step]
     calc
       _=grid q m (n+1)*fac q m*fac q (n+1)*qi q (m+1)+
           grid q (m+1) n*fac q (m+1)*fac q n*(q^(m+1)*qi q (n+1)):=by
             rw[fac_step q m,fac_step q n]
             ring
       _=fac q (m+1+n)*qi q (m+1+(n+1)):=by
             rw[ih,hin,show m+(n+1)=m+1+n by omega,qi_add q (m+1) (n+1)]
             ring
       _=_:=by rw[show m+1+(n+1)=m+1+n+1 by omega,fac_step q (m+1+n)]
lemma grid_pos {q:ℝ} (hq:0<q) (m n:ℕ):0<grid q m n:=by
 have hp:=fac_pos hq (m+n)
 rw[←grid_fac q m n] at hp
 exact pos_of_mul_pos_left (pos_of_mul_pos_left hp (fac_pos hq n).le) (fac_pos hq m).le
lemma fac_log_add {q:ℝ} (hq:0<q) (n m:ℕ):
   log (fac q (n+m))=log (fac q n)+
     ∑i∈range m,log (qi q (n+i+1)):=by
 induction m with
 | zero=>simp
 | succ m ih=>
   rw[←Nat.add_assoc,fac_step q (n+m),log_mul (fac_pos hq _).ne' (qi_pos hq _).ne',
     ih,sum_range_succ,add_assoc]
lemma grid_log {q:ℝ} (hq:0<q) (m n:ℕ):
   log (grid q m n)=∑i∈range m,(log (qi q (n+i+1))-log (qi q (i+1))):=by
 have he:=congrArg log (grid_fac q m n)
 rw[log_mul (mul_pos (grid_pos hq m n) (fac_pos hq m)).ne' (fac_pos hq n).ne',
     log_mul (grid_pos hq m n).ne' (fac_pos hq m).ne',Nat.add_comm m n,fac_log_add hq n m] at he
 have h0:=fac_log_add hq 0 m
 simp only[fac,log_one,zero_add] at h0
 rw[sum_sub_distrib,←h0]
 linarith only[he]
lemma qi_diff (q:ℝ) (n:ℕ):qi q n*(1-q)=1-q^n:=by
 induction n with
 | zero=>simp[qi]
 | succ n ih=>
   rw[qi_succ,add_mul,ih,pow_succ]
   ring
end GW.Tilt
end
section
namespace GW.Tilt
open Real Set Finset
def node (m i:ℕ):ℝ:=((i:ℝ)+1)/m
def total (f:ℝ→ℝ) (m:ℕ):ℝ:=∑i∈range m,f (node m i)
lemma node_pos (m i:ℕ) (hm:0<m):0<node m i:=by
 unfold node
 positivity
lemma step_convex (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ioi 0) f)
   (m i:ℕ) (hm:0<m) (hi:i<m):
   (m:ℝ)*f (node m i)≤
     ((m:ℝ)-1)*f (node (m+1) i)+
       ((↑(i+1):ℝ)*f (node (m+1) (i+1))-(i:ℝ)*f (node (m+1) i)):=by
 have hp:0<(m:ℝ):=by exact_mod_cast hm
 have hil:(i:ℝ)+1≤m:=by exact_mod_cast (show i+1≤m from hi)
 have ha:0≤1-node m i:=sub_nonneg.mpr ((div_le_one hp).mpr hil)
 have hb:=(node_pos m i hm).le
 have hc:=hf.2 (node_pos (m+1) i (by omega)) (node_pos (m+1) (i+1) (by omega))
   ha hb (by ring)
 simp only[smul_eq_mul] at hc
 have he:(1-node m i)*node (m+1) i+node m i*node (m+1) (i+1)=node m i:=by
   unfold node
   push_cast
   field_simp
   ring
 rw[he] at hc
 refine (mulL hc hp.le).trans (le_of_eq ?_)
 rw[mul_add,←mul_assoc,←mul_assoc,mul_sub,mul_one,
   show (m:ℝ)*node m i=(i:ℝ)+1 by unfold node; field_simp,Nat.cast_succ i]
 ring
lemma step_total (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ioi 0) f)
   (hd:AntitoneOn f (Ioi 0)) (m:ℕ) (hm:0<m):
   (↑(m+1):ℝ)*total f m≤(m:ℝ)*total f (m+1):=by
 let v (i:ℕ):=f (node (m+1) i)
 have hi:(m:ℝ)*total f m≤
     ((m:ℝ)-1)*(∑i∈range m,v i)+(m:ℝ)*v m:=by
   unfold total
   rw[Finset.mul_sum,Finset.mul_sum]
   have he:=Finset.sum_range_sub (fun i:ℕ=>(i:ℝ)*v i) m
   simp only[Nat.cast_zero,zero_mul,sub_zero] at he
   rw[←he,←sum_add_distrib]
   exact sum_le_sum fun i h=>step_convex f hf m i hm (mem_range.mp h)
 have hj:(↑(m+1):ℝ)*v m≤total f (m+1):=by
   have h:∑_i∈range (m+1),v m≤total f (m+1):=by
     refine sum_le_sum fun i h=>?_
     apply hd (node_pos _ _ (by omega)) (node_pos _ _ (by omega))
     unfold node
     apply div_le_div_of_nonneg_right _ (by positivity)
     exact add_le_add_left (show (i:ℝ)≤m by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp h)) _
   rwa[sum_const,card_range,nsmul_eq_mul] at h
 have ht:total f (m+1)=(∑i∈range m,v i)+v m:=sum_range_succ v m
 rw[ht,Nat.cast_succ] at hj ⊢
 apply (mul_le_mul_iff_right₀ (show 0<(m:ℝ) by exact_mod_cast hm)).mp
 linarith only[mulL hi (show 0≤(m:ℝ)+1 by positivity),hj]
lemma total_mono (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ioi 0) f)
   (hd:AntitoneOn f (Ioi 0)) (j k:ℕ) (hj:0<j) (hjk:j≤k):
   (k:ℝ)*total f j≤(j:ℝ)*total f k:=by
 induction k,hjk using Nat.le_induction with
 | base=>exact le_rfl
 | succ k hk ih=>
   have hp:0<k:=hj.trans_le hk
   have hh:=step_total f hf hd k hp
   apply (mul_le_mul_iff_right₀ (show (0:ℝ)<k by exact_mod_cast hp)).mp
   linarith only[mulL ih (show 0≤(↑(k+1):ℝ) by positivity),
     mulL hh (show 0≤(j:ℝ) by positivity)]
def width (a c x:ℝ):ℝ:=log (c+x+a)-log (c+x)
def dwidth (a c x:ℝ):ℝ:=-(a/((c+x+a)*(c+x)))
lemma width_deriv (a c:ℝ) (ha:0≤a) (hc:0≤c)
   (x:ℝ) (hx:0<x):HasDerivAt (width a c) (dwidth a c x) x:=by
 have h:=(hasDerivAt_id' x).const_add c
 have h1:0<c+x:=by positivity
 have h2:0<c+x+a:=by positivity
 have hd:=((h.add_const a).log h2.ne').sub (h.log h1.ne')
 convert! hd using 1
 unfold dwidth
 field_simp
 ring
lemma width_antitone (a c:ℝ) (ha:0≤a) (hc:0≤c):
   AntitoneOn (width a c) (Ioi 0):=by
 refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=dwidth a c) (convex_Ioi _)
   (fun x hx=>(width_deriv a c ha hc x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(width_deriv a c ha hc x (interior_subset hx)).hasDerivWithinAt) ?_
 intro x hx
 have hp:0<x:=interior_subset hx
 unfold dwidth
 exact neg_nonpos.mpr (by positivity)
lemma width_convex (a c:ℝ) (ha:0≤a) (hc:0≤c):
   ConvexOn ℝ (Ioi 0) (width a c):=by
 have dh:=width_deriv a c ha hc
 apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
 · exact fun x hx=>(dh x hx).continuousAt.continuousWithinAt
 · exact fun x hx=>(dh x (interior_subset hx)).differentiableAt.differentiableWithinAt
 · intro x hx y hy hxy
   have hp:0<x:=interior_subset hx
   have hq:=hp.trans_le hxy
   rw[(dh x hp).deriv,(dh y hq).deriv]
   unfold dwidth
   exact neg_le_neg (div_le_div_of_nonneg_left ha (by positivity) (by gcongr))
end GW.Tilt
end
section
namespace GW.Tilt
open Real Finset
lemma grid_log_fac (m n:ℕ):
   log (grid 1 m n)=log (fac 1 (m+n))-log (fac 1 m)-log (fac 1 n):=by
 have hp:(0:ℝ)<1:=one_pos
 rw[←grid_fac,log_mul (mul_pos (grid_pos hp m n) (fac_pos hp m)).ne' (fac_pos hp n).ne',
   log_mul (grid_pos hp m n).ne' (fac_pos hp m).ne']
 ring
lemma arithmetic_node (a c m i:ℕ) (hm:0<m):
   log (qi 1 (m*a+m*c+i+1))-log (qi 1 (m*c+i+1))=
     width a c (node m i):=by
 have hmp:0<(m:ℝ):=by exact_mod_cast hm
 have hy:0<(c:ℝ)+node m i:=add_pos_of_nonneg_of_pos (Nat.cast_nonneg c) (node_pos m i hm)
 have hx:0<(c:ℝ)+node m i+a:=by positivity
 have he:(↑(m*a+m*c+i+1):ℝ)=m*((c:ℝ)+node m i+a):=by
   unfold node
   push_cast
   field_simp
   ring
 have hf:(↑(m*c+i+1):ℝ)=m*((c:ℝ)+node m i):=by
   unfold node
   push_cast
   field_simp
   ring
 rw[qi_one,qi_one,he,hf,log_mul hmp.ne' hx.ne',log_mul hmp.ne' hy.ne']
 unfold width
 ring
lemma grid_step_log (a c m:ℕ) (hm:0<m):
   log (grid 1 (m*a) (m*(c+1)))-log (grid 1 (m*a) (m*c))=
     total (width a c) m:=by
 have hp:(0:ℝ)<1:=one_pos
 rw[grid_log_fac,grid_log_fac,Nat.mul_succ,←Nat.add_assoc,
   fac_log_add hp (m*a+m*c) m,fac_log_add hp (m*c) m]
 calc
   _=∑i∈range m,(log (qi 1 (m*a+m*c+i+1))-log (qi 1 (m*c+i+1))):=by
     rw[sum_sub_distrib]
     ring
   _=_:=sum_congr rfl fun i _=>arithmetic_node a c m i hm
lemma square_to_width (a c j k:ℕ) (hac:a≤c) (hj:0<j) (hjk:j≤k):
   (j:ℝ)*log (grid 1 (k*a) (k*a))-(k:ℝ)*log (grid 1 (j*a) (j*a))≤
     (j:ℝ)*log (grid 1 (k*a) (k*c))-(k:ℝ)*log (grid 1 (j*a) (j*c)):=by
 induction c,hac using Nat.le_induction with
 | base=>exact le_rfl
 | succ c hac ih=>
   have h:=total_mono (width a c) (width_convex a c (by positivity) (by positivity))
     (width_antitone a c (by positivity) (by positivity)) j k hj hjk
   rw[←grid_step_log a c j hj,←grid_step_log a c k (hj.trans_le hjk)] at h
   linarith only[h,ih]
end GW.Tilt
end
section
namespace GW.Tilt
open Real
def central (n:ℕ):ℝ:=log (grid 1 n n)-(n:ℝ)*log 4
lemma fac_one_succ (n:ℕ):
   log (fac 1 (n+1))=log (fac 1 n)+log ((n:ℝ)+1):=by
 rw[fac_step,qi_one,Nat.cast_succ,log_mul (fac_pos one_pos n).ne' (by positivity)]
lemma central_step (n:ℕ):
   central (n+1)+log (2*(n:ℝ)+2)=central n+log (2*(n:ℝ)+1):=by
 have hp:0<(n:ℝ)+1:=by positivity
 have h2:(0:ℝ)<2:=by norm_num
 have h4:log 4=log 2+log 2:=by rw[←log_mul h2.ne' h2.ne']; norm_num
 have hd:log (2*(n:ℝ)+2)=log 2+log ((n:ℝ)+1):=by
   rw[←log_mul h2.ne' hp.ne',show (2:ℝ)*n+2=2*((n:ℝ)+1) by ring]
 unfold central
 rw[grid_log_fac,grid_log_fac,show n+1+(n+1)=n+n+1+1 by omega,
   fac_one_succ (n+n+1),fac_one_succ (n+n),fac_one_succ n]
 push_cast
 rw[show (n:ℝ)+n+1+1=2*n+2 by ring,show (n:ℝ)+n+1=2*n+1 by ring]
 linarith only[hd,h4]
lemma central_upper (n:ℕ):
   2*central n+log (3*(n:ℝ)+1)≤0:=by
 induction n with
 | zero=>simp[central,grid,OMA.S_mo_330620.gaussianBinomial]
 | succ n ih=>
   have h:(3*(n:ℝ)+4)*(2*n+1)^2≤(3*(n:ℝ)+1)*(2*n+2)^2:=by
     linarith only[Nat.cast_nonneg (α:=ℝ) n]
   have hl:=log_le_log (by positivity) h
   rw[log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
     log_pow,log_pow,Nat.cast_ofNat] at hl
   rw[Nat.cast_succ,show 3*((n:ℝ)+1)+1=3*n+4 by ring]
   linarith only[ih,hl,central_step n]
lemma central_lower_step (n:ℕ) (hn:0<n):
   2*central n+log n≤2*central (n+1)+log (↑(n+1):ℝ):=by
 have hp:0<(n:ℝ):=by exact_mod_cast hn
 have h:(n:ℝ)*(2*n+2)^2≤((n:ℝ)+1)*(2*n+1)^2:=by linarith only[hp]
 have hl:=log_le_log (by positivity) h
 rw[log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
   log_pow,log_pow,Nat.cast_ofNat] at hl
 rw[Nat.cast_succ]
 linarith only[hl,central_step n]
lemma central_lower (m n:ℕ) (hm:0<m) (hmn:m≤n):
   2*central m+log m≤2*central n+log n:=by
 induction n,hmn using Nat.le_induction with
 | base=>exact le_rfl
 | succ n hn ih=>exact ih.trans (central_lower_step n (hm.trans_le hn))
lemma central_pair (a j k:ℕ) (ha:0<a) (hj:0<j) (hjk:j≤k):
   ((k:ℝ)-j)*log (↑(j*a):ℝ)≤
     2*((j:ℝ)*log (grid 1 (k*a) (k*a))-(k:ℝ)*log (grid 1 (j*a) (j*a))):=by
 have hk:=hj.trans_le hjk
 have hp:0<(j:ℝ):=by exact_mod_cast hj
 have hq:0<(k:ℝ):=by exact_mod_cast hk
 have hd:0≤(k:ℝ)-j:=sub_nonneg.mpr (by exact_mod_cast hjk)
 have hu:2*central (j*a)+1+log (↑(j*a):ℝ)≤0:=by
   have h3:1≤log 3:=by
     rw[←exp_le_exp,exp_log (by norm_num)]
     exact exp_one_lt_three.le
   have hc:=log_le_log (show 0<3*(↑(j*a):ℝ) by positivity)
     (le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num))
   rw[log_mul (by norm_num) (by positivity)] at hc
   linarith only[central_upper (j*a),h3,hc]
 have hl:=central_lower (j*a) (k*a) (by positivity) (Nat.mul_le_mul_right a hjk)
 have hb:(j:ℝ)*(log (↑(k*a):ℝ)-log (↑(j*a):ℝ))≤(k:ℝ)-j:=by
   have he:=log_le_sub_one_of_pos (div_pos hq hp)
   rw[log_div hq.ne' hp.ne'] at he
   rw[Nat.cast_mul,Nat.cast_mul,log_mul hq.ne' (by positivity),log_mul hp.ne' (by positivity)]
   have hh:=mulL he hp.le
   rw[mul_sub _ ((k:ℝ)/j),mul_div_cancel₀ _ hp.ne'] at hh
   linarith only[hh]
 have hh:((k:ℝ)-j)*log (↑(j*a):ℝ)≤
     2*((j:ℝ)*central (k*a)-(k:ℝ)*central (j*a)):=by
   linarith only[hb,mulL hu hd,mulL hl hp.le]
 unfold central at hh
 simp only[Nat.cast_mul] at hh ⊢
 linarith only[hh]
lemma untilted_lower (a c j k:ℕ) (ha:0<a) (hac:a≤c) (hj:0<j) (hjk:j≤k):
   ((k:ℝ)-j)*log (↑(j*a):ℝ)≤
     2*((j:ℝ)*log (grid 1 (k*a) (k*c))-(k:ℝ)*log (grid 1 (j*a) (j*c))):=
 (central_pair a j k ha hj hjk).trans
   (mulL (square_to_width a c j k hac hj hjk) (by norm_num))
end GW.Tilt
end
section
namespace GW.Tilt
open Real
def ratio0 (a c j k:ℕ):ℝ:=
 (j:ℝ)*log (grid 1 (k*a) (k*c))-(k:ℝ)*log (grid 1 (j*a) (j*c))
def beta0 (a j k:ℕ):ℕ:=
 if a=1∧j=6∧k=11 then 1300 else 49
def floor0 (a j k:ℕ):ℝ:=
 (beta0 a j k:ℝ)*k/(20*j)
lemma floor0_pos (a j k:ℕ) (hj:0<j) (hk:0<k):0<floor0 a j k:=by
 unfold floor0 beta0
 split_ifs<;>positivity
lemma ratio0_width (a b c j k:ℕ) (hb:0<b) (hbc:b≤c) (hj:0<j) (hjk:j≤k):
   ratio0 a b j k≤ratio0 a c j k:=by
 unfold ratio0
 induction c,hbc using Nat.le_induction with
 | base=>exact le_rfl
 | succ c hbc ih=>
   have hc:0<c:=hb.trans_le hbc
   have h:=total_mono (width a c) (width_convex a c (by positivity) (by positivity))
     (width_antitone a c (by positivity) (by positivity)) j k hj hjk
   rw[←grid_step_log a c j hj,←grid_step_log a c k (hj.trans_le hjk)] at h
   linarith only[h,ih]
lemma fac_one_eq (n:ℕ):fac 1 n=(n.factorial:ℝ):=by
 induction n with
 | zero=>simp[fac]
 | succ n ih=>rw[fac_step,qi_one,ih,Nat.factorial_succ,Nat.cast_mul,mul_comm]
def number (m n:ℕ):=(m+n).factorial/(m.factorial*n.factorial)
lemma grid_number (m n:ℕ):grid 1 m n=(number m n:ℝ):=by
 have h:=grid_fac 1 m n
 unfold number
 rw[←Nat.add_choose]
 apply mul_right_cancel₀ (fac_pos one_pos m).ne'
 apply mul_right_cancel₀ (fac_pos one_pos n).ne'
 rw[h,fac_one_eq,fac_one_eq,fac_one_eq]
 exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial m n).symm
lemma seed (a b c j k:ℕ) (hb:0<b) (hbc:b≤c) (hj:0<j) (hjk:j≤k)
   (ht:beta0 a j k*k*(number (j*a) (j*b))^k≤20*j*(number (k*a) (k*b))^j):
   log (floor0 a j k)≤ratio0 a c j k:=by
 have hp:=floor0_pos a j k hj (hj.trans_le hjk)
 have hl:=grid_pos (show (0:ℝ)<1 by norm_num) (k*a) (k*b)
 have hr:=grid_pos (show (0:ℝ)<1 by norm_num) (j*a) (j*b)
 have h:floor0 a j k*(grid 1 (j*a) (j*b))^k≤(grid 1 (k*a) (k*b))^j:=by
   unfold floor0
   rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (20*(j:ℝ)),
     grid_number,grid_number]
   exact_mod_cast ht
 have hh:=log_le_log (by positivity) h
 rw[log_mul hp.ne' (by positivity),log_pow,log_pow] at hh
 exact (le_sub_iff_add_le.mpr hh).trans (ratio0_width a b c j k hb hbc hj hjk)
lemma floor0_large (a c j k:ℕ) (ha:0<a) (hac:a≤c)
   (hj:4≤j) (hjk:j<k) (hk:k<2*j)
   (hreg:¬ (a=1∧j=6∧k=11))
   (hx:(k=j+1∧(10≤j*a∨8≤j))∨(j+2≤k∧5≤j*a)):
   log (floor0 a j k)≤ratio0 a c j k:=by
 have hp:0<j:=by omega
 have hq:=floor0_pos a j k hp (hp.trans hjk)
 have hβ:floor0 a j k=49*(k:ℝ)/(20*j):=by simp[floor0,beta0,hreg]
 have hj':(4:ℝ)≤j:=by exact_mod_cast hj
 have hh:((k:ℝ)-j)*log (↑(j*a):ℝ)≤2*ratio0 a c j k:=
   untilted_lower a c j k ha hac hp hjk.le
 suffices 2*log (floor0 a j k)≤((k:ℝ)-j)*log (↑(j*a):ℝ) by linarith only[this,hh]
 rcases hx with ⟨e,h⟩|⟨e,h⟩
 · have he:(k:ℝ)-j=1:=by subst k; push_cast; ring
   rw[he,one_mul,←Nat.cast_ofNat (R:=ℝ) (n:=2),←log_pow]
   apply log_le_log (by positivity)
   rcases h with h|h
   · have hc:floor0 a j k≤31/10:=by
       rw[hβ,div_le_iff₀ (by positivity)]
       linarith only[hj',he]
     refine (pow_le_pow_left₀ hq.le hc 2).trans ?_
     have ha':(10:ℝ)≤↑(j*a):=by exact_mod_cast h
     linarith
   · have ha':(8:ℝ)≤j:=by exact_mod_cast h
     have hc:floor0 a j k≤14/5:=by
       rw[hβ,div_le_iff₀ (by positivity)]
       linarith only[ha',he]
     refine (pow_le_pow_left₀ hq.le hc 2).trans ?_
     have hu:(8:ℝ)≤↑(j*a):=by exact_mod_cast h.trans (Nat.le_mul_of_pos_right j ha)
     linarith
 · have he:(j:ℝ)+2≤k:=by exact_mod_cast e
   have hh':(k:ℝ)<2*j:=by exact_mod_cast hk
   have ha':(5:ℝ)≤↑(j*a):=by exact_mod_cast h
   have hl:floor0 a j k≤↑(j*a):=by
     refine le_trans ?_ ha'
     rw[hβ,div_le_iff₀ (by positivity)]
     linarith only[hh',hj']
   exact (mulL (log_le_log hq hl) (by norm_num:(0:ℝ)≤2)).trans
     (mulR (by linarith only[he]) (log_nonneg (by linarith only[ha'])))
lemma floor0_bound (a c j k:ℕ) (ha:0<a) (hac:a≤c)
   (hj:4≤j) (hjk:j<k) (hk:k<2*j) (hsize:56≤a*j*k∨6*a≤c):
   log (floor0 a j k)≤ratio0 a c j k:=by
 by_cases hs:a=1∧j=6∧k=11
 · rcases hs with ⟨rfl,rfl,rfl⟩
   exact seed 1 1 c 6 11 (by decide) hac (by decide) (by decide) (by decide +kernel)
 by_cases h:(k=j+1∧(10≤j*a∨8≤j))∨(j+2≤k∧5≤j*a)
 · exact floor0_large a c j k ha hac hj hjk hk hs h
 have hjA:=Nat.le_mul_of_pos_right j ha
 have haA:=Nat.mul_le_mul_right a hj
 have hv:a=1∨a=2:=by omega
 rcases hv with e|e<;>subst a
 · rcases (show j=4∨j=5∨j=6∨j=7 by omega) with e|e|e|e<;>subst j
   · rcases (show k=5∨k=6∨k=7 by omega) with e|e|e<;>subst k
     · exact seed 1 6 c 4 5 (by decide) (by omega) (by decide) (by decide) (by decide +kernel)
     · exact seed 1 1 c 4 6 (by decide) hac (by decide) (by decide) (by decide +kernel)
     · exact seed 1 1 c 4 7 (by decide) hac (by decide) (by decide) (by decide +kernel)
   · have e:k=6:=by omega
     subst k
     exact seed 1 6 c 5 6 (by decide) (by omega) (by decide) (by decide) (by decide +kernel)
   · have e:k=7:=by omega
     subst k
     exact seed 1 6 c 6 7 (by decide) (by omega) (by decide) (by decide) (by decide +kernel)
   · have e:k=8:=by omega
     subst k
     exact seed 1 1 c 7 8 (by decide) hac (by decide) (by decide) (by decide +kernel)
 · have he:j=4:=by omega
   subst j
   have e:k=5:=by omega
   subst k
   exact seed 2 12 c 4 5 (by decide) (by omega) (by decide) (by decide) (by decide +kernel)
end GW.Tilt
end
section
namespace GW.Tilt
open Real Set
def shape (x:ℝ):ℝ:=log (sinh x)-log x
def slopeF (x:ℝ):ℝ:=cosh x/sinh x-1/x
lemma monoFrom {D:Set ℝ} (hc:Convex ℝ D) {f f':ℝ→ℝ}
   (hd:∀x∈D,HasDerivAt f (f' x) x)
   (hn:∀x∈D,0≤f' x):MonotoneOn f D:=
 monotoneOn_of_hasDerivWithinAt_nonneg hc
   (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(hd x (interior_subset hx)).hasDerivWithinAt)
   (fun x hx=>hn x (interior_subset hx))
lemma dsinh (x:ℝ):HasDerivAt sinh (cosh x) x:=by
 have hn:HasDerivAt (fun t=>exp (-t)) (exp (-x)*-1) x:=
   (hasDerivAt_id' x).neg.exp
 rw[show sinh=(fun t:ℝ=>(exp t-exp (-t))/2) from funext sinh_eq,cosh_eq]
 convert! ((hasDerivAt_exp x).sub hn).div_const 2 using 1
 ring
lemma dcosh (x:ℝ):HasDerivAt cosh (sinh x) x:=by
 have hn:HasDerivAt (fun t=>exp (-t)) (exp (-x)*-1) x:=
   (hasDerivAt_id' x).neg.exp
 rw[show cosh=(fun t:ℝ=>(exp t+exp (-t))/2) from funext cosh_eq,sinh_eq]
 convert! ((hasDerivAt_exp x).add hn).div_const 2 using 1
 ring
lemma sinhAbove (x:ℝ) (hx:0≤x):x≤sinh x:=by
 have hm:Monotone (fun t:ℝ=>sinh t-t):=by
   apply monotone_of_hasDerivAt_nonneg (f':=fun t=>cosh t-1)
   · exact fun t=>(dsinh t).sub (hasDerivAt_id' t)
   · intro t
     simp only[Pi.zero_apply,cosh_eq]
     linarith[add_one_le_exp t,add_one_le_exp (-t)]
 have hh:=hm hx
 simp only[sinh_zero] at hh
 linarith
lemma slopeF_nonneg (x:ℝ) (hx:0<x):0≤slopeF x:=by
 have hm:MonotoneOn (fun t:ℝ=>t*cosh t-sinh t) (Ici 0):=by
   apply monoFrom (f':=fun t=>t*sinh t) (convex_Ici _)
   · intro t _
     have h:=((hasDerivAt_id' t).mul (dcosh t)).sub (dsinh t)
     convert! h using 1
     ring
   · intro t ht
     exact mul_nonneg ht (le_trans ht (sinhAbove t ht))
 have ha:=hm (show (0:ℝ)∈Ici 0 by simp) (show x∈Ici 0 from hx.le) hx.le
 have hb:0<sinh x:=lt_of_lt_of_le hx (sinhAbove x hx.le)
 unfold slopeF
 rw[sub_nonneg,div_le_div_iff₀ hx hb]
 simp only[zero_mul,sinh_zero] at ha
 linarith
lemma shape_deriv (x:ℝ) (hx:0<x):HasDerivAt shape (slopeF x) x:=by
 simpa only[shape,slopeF,one_div] using!
   (((dsinh x).log (lt_of_lt_of_le hx (sinhAbove x hx.le)).ne').sub (hasDerivAt_log hx.ne'))
lemma slopeF_deriv (x:ℝ) (hx:0<x):
   HasDerivAt slopeF (1/x^2-1/sinh x^2) x:=by
 have hs:sinh x≠0:=(lt_of_lt_of_le hx (sinhAbove x hx.le)).ne'
 have h:=((dcosh x).div (dsinh x) hs).sub
   ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hx.ne')
 convert! h using 1
 rw[show cosh x*cosh x=sinh x^2+1 by rw[←pow_two,cosh_sq]]
 ring
lemma slopeF_mono:MonotoneOn slopeF (Ioi 0):=by
 refine monoFrom (f':=fun t=>1/t^2-1/sinh t^2)
   (convex_Ioi _) slopeF_deriv ?_
 intro x hx
 exact sub_nonneg.mpr (one_div_le_one_div_of_le (by
   have:0<x:=hx
   positivity) (pow_le_pow_left₀ (le_of_lt hx) (sinhAbove x (le_of_lt hx)) 2))
lemma shape_mono:MonotoneOn shape (Ioi 0):=
 monoFrom (convex_Ioi _) shape_deriv slopeF_nonneg
lemma shape_convex:ConvexOn ℝ (Ioi 0) shape:=by
 apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
 · exact fun x hx=>(shape_deriv x hx).continuousAt.continuousWithinAt
 · exact fun x hx=>(shape_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
 · intro x hx y hy hxy
   rw[(shape_deriv x (interior_subset hx)).deriv,(shape_deriv y (interior_subset hy)).deriv]
   exact slopeF_mono (interior_subset hx) (interior_subset hy) hxy
lemma increment_mono (a:ℝ) (ha:0≤a):
   MonotoneOn (fun x=>shape (x+a)-shape x) (Ioi 0):=by
 apply monoFrom (f':=fun x=>slopeF (x+a)-slopeF x) (convex_Ioi _)
 · intro x hx
   have hp:0<x+a:=add_pos_of_pos_of_nonneg hx ha
   have h:=(shape_deriv (x+a) hp).comp x ((hasDerivAt_id' x).add_const a)
   simpa only[Function.comp_def,mul_one] using! h.sub (shape_deriv x hx)
 · intro x hx
   exact sub_nonneg.mpr (slopeF_mono hx (add_pos_of_pos_of_nonneg hx ha) (le_add_of_nonneg_right ha))
lemma secant_five (x k y:ℝ) (hx:0<x) (hk:5≤k) (hy:0<y)
   (hgap:k*y≤(k-1)*x):
   5*(shape x-shape (4/5*x))≤k*(shape x-shape y):=by
 have kp:0<k:=by linarith
 have a:0≤5/k:=by positivity
 have b:0≤(k-5)/k:=div_nonneg (by linarith) kp.le
 have h:=shape_convex.2 (show 4/5*x∈Ioi (0:ℝ) from by
     apply mem_Ioi.mpr; positivity) (show x∈Ioi (0:ℝ) from hx)
     a b (by field_simp; ring)
 simp only[smul_eq_mul] at h
 have hle:y≤5/k*(4/5*x)+(k-5)/k*x:=by
   apply (mul_le_mul_iff_right₀ kp).mp
   refine hgap.trans (le_of_eq ?_)
   field_simp
   ring
 have hh:=(shape_mono hy (lt_of_lt_of_le hy hle) hle).trans h
 have hz:=mulL hh kp.le
 rw[show k*(5/k*shape (4/5*x)+(k-5)/k*shape x)=
     5*shape (4/5*x)+(k-5)*shape x by field_simp] at hz
 linarith
lemma fifth_mono:
   MonotoneOn (fun x=>shape x-shape (4/5*x)) (Ioi 0):=by
 apply monoFrom (f':=fun x=>slopeF x-slopeF (4/5*x)*(4/5)) (convex_Ioi _)
 · intro x hx
   have hp:0<x:=hx
   have ht:0<(4:ℝ)/5*x:=by positivity
   have h:=(shape_deriv (4/5*x) ht).comp x ((hasDerivAt_id' x).const_mul (4/5))
   simpa only[Function.comp_def,mul_one] using! (shape_deriv x hp).sub h
 · intro x hx
   have hp:0<x:=hx
   have ht:0<(4:ℝ)/5*x:=by positivity
   have h:=slopeF_mono ht hx (by linarith)
   have h':=slopeF_nonneg _ ht
   linarith
end GW.Tilt
end
section
namespace GW.Tilt
open Real
lemma log_upper_test (c w:ℝ) (hc:0<c) (hw:0≤w)
   (h:c≤(w/32+1)^32):log c≤w:=by
 rw[←exp_le_exp,exp_log hc]
 refine h.trans ?_
 have hh:=pow_le_pow_left₀ (show 0≤w/32+1 by positivity)
   (add_one_le_exp (w/32)) 32
 rwa[←exp_nat_mul,show ((32:ℕ):ℝ)*(w/32)=w by norm_num; ring] at hh
lemma sample_lower (x c w r:ℝ) (hc:1<c) (hw:0≤w)
   (hx:5*w≤x) (hr:0<r) (h:c≤(w/32+1)^32)
   (hcalc:5*r*(c^4-(c^4)⁻¹)≤4*(c^5-(c^5)⁻¹)):
   log r≤shape x-shape (4/5*x):=by
 have cp:0<c:=by linarith
 have hl:0<log c:=log_pos hc
 have ht:5*log c≤x:=by linarith[log_upper_test c w cp hw h]
 refine le_trans ?_ (fifth_mono (show 0<5*log c by positivity)
   (lt_of_lt_of_le (by positivity) ht) ht)
 change log r≤shape (5*log c)-shape (4/5*(5*log c))
 rw[show 4/5*(5*log c)=4*log c by ring]
 have he (i:ℕ):exp ((i:ℝ)*log c)=c^i:=by
   rw[exp_nat_mul,exp_log cp]
 have hf:exp (5*log c)=c^5:=by simpa using he 5
 have hg:exp (4*log c)=c^4:=by simpa using he 4
 have hp4:0<4*log c:=by positivity
 have hp5:0<5*log c:=by positivity
 have hs4:0<sinh (4*log c):=hp4.trans_le (sinhAbove _ hp4.le)
 have hs5:0<sinh (5*log c):=hp5.trans_le (sinhAbove _ hp5.le)
 have hs:5*r*sinh (4*log c)≤4*sinh (5*log c):=by
   rw[sinh_eq,sinh_eq,exp_neg,exp_neg,hg,hf]
   linarith
 unfold shape
 rw[←exp_le_exp,exp_log hr,exp_sub,exp_sub,exp_sub,exp_log hs5,
   exp_log hp5,exp_log hs4,exp_log hp4]
 rw[le_div_iff₀ (div_pos hs4 hp4),←mul_div_assoc,
     div_le_div_iff₀ hp4 hp5]
 nlinarith only[mulR hs hl.le]
lemma sample_three (x:ℝ) (hx:3≤4*x):
   log (103/100)≤shape x-shape (4/5*x):=
 sample_lower x (29/25) (3/20) _ (by norm_num) (by norm_num) (by linarith)
   (by norm_num) (by norm_num) (by norm_num)
lemma sample_five (x:ℝ) (hx:5≤4*x):
   log (13/12)≤shape x-shape (4/5*x):=
 sample_lower x (32/25) (1/4) _ (by norm_num) (by norm_num) (by linarith)
   (by norm_num) (by norm_num) (by norm_num)
lemma sample_seven (x:ℝ) (hx:7≤4*x):
   log (7/6)≤shape x-shape (4/5*x):=
 sample_lower x (283/200) (7/20) _ (by norm_num) (by norm_num) (by linarith)
   (by norm_num) (by norm_num) (by norm_num)
end GW.Tilt
end
section
namespace GW.Tilt
open Real Finset
def corr (u y:ℝ) (m:ℕ):ℝ:=
 ∑i∈range m,(shape (((i:ℝ)+1)*u+y)-shape (((i:ℝ)+1)*u))
lemma tilt_diff (x:ℝ):
   1-exp (-2*x)=2*sinh x*exp (-x):=by
 rw[sinh_eq,show -2*x=-x+-x by ring,exp_add,exp_neg]
 field_simp
lemma tilt_log (x:ℝ) (hx:0<x):
   log (1-exp (-2*x))=log 2+log (sinh x)-x:=by
 have hp:=hx.trans_le (sinhAbove _ hx.le)
 rw[tilt_diff,log_mul (by positivity) (exp_pos _).ne',
   log_mul (by norm_num) hp.ne',log_exp]
 ring
lemma qi_tilt (u:ℝ) (hu:0<u) (n:ℕ) (hn:0<n):
   log (qi (exp (-2*u)) n)=
     log (n:ℝ)+shape ((n:ℝ)*u)-shape u-((n:ℝ)-1)*u:=by
 have nr:0<(n:ℝ):=by exact_mod_cast hn
 have hq:0<qi (exp (-2*u)) n:=by
   cases n with
   | zero=>omega
   | succ n=>exact qi_pos (exp_pos _) n
 have hd:0<1-exp (-2*u):=by
   rw[sub_pos,exp_lt_one_iff]
   linarith
 have hl:=congrArg log (qi_diff (exp (-2*u)) n)
 rw[log_mul hq.ne' hd.ne',tilt_log u hu,←exp_nat_mul,
     show (n:ℝ)*(-2*u)=-2*((n:ℝ)*u) by ring,tilt_log _ (mul_pos nr hu)] at hl
 unfold shape
 rw[log_mul nr.ne' hu.ne']
 linarith only[hl]
lemma grid_log_tilt (u:ℝ) (hu:0<u) (m n:ℕ):
   log (grid (exp (-2*u)) m n)=
     log (grid 1 m n)+corr u ((n:ℝ)*u) m-(m:ℝ)*n*u:=by
 rw[grid_log (exp_pos _),grid_log (show (0:ℝ)<1 by norm_num)]
 unfold corr
 rw[←sum_add_distrib,
     show (m:ℝ)*n*u=∑_i∈range m,(n:ℝ)*u by
       rw[sum_const,card_range,nsmul_eq_mul,mul_assoc],
     ←sum_sub_distrib]
 refine sum_congr rfl fun i _=>?_
 rw[qi_tilt u hu _ (by omega),qi_tilt u hu _ (by omega),qi_one,qi_one]
 push_cast
 rw[show ((n:ℝ)+i+1)*u=((i:ℝ)+1)*u+n*u by ring]
 ring
lemma mean_prefix (f:ℕ→ℝ) (hf:Monotone f) (a b:ℕ) (hab:a≤b):
   (b:ℝ)*(∑i∈range a,f i)≤(a:ℝ)*(∑i∈range b,f i):=by
 induction b,hab using Nat.le_induction with
 | base=>exact le_rfl
 | succ b hab ih=>
   have hh:(∑i∈range a,f i)≤(a:ℝ)*f b:=by
     calc
       _≤∑_i∈range a,f b:=sum_le_sum fun i hi=>
             hf ((mem_range.mp hi).le.trans hab)
       _=_:=by rw[sum_const,card_range,nsmul_eq_mul]
   rw[Nat.cast_succ,sum_range_succ]
   linarith only[ih,hh]
lemma corr_prefix (u y:ℝ) (hu:0<u) (hy:0≤y)
   (a b:ℕ) (hab:a≤b):
   (b:ℝ)*corr u y a≤(a:ℝ)*corr u y b:=by
 apply mean_prefix _ _ a b hab
 intro i j hij
 have h:(i:ℝ)≤j:=by exact_mod_cast hij
 exact increment_mono y hy (show 0<((i:ℝ)+1)*u by positivity)
   (show 0<((j:ℝ)+1)*u by positivity)
   (mulR (add_le_add_left h 1) hu.le)
lemma corr_shift (u x y:ℝ) (hu:0<u) (hy:0<y) (hyx:y≤x) (m:ℕ):
   (m:ℝ)*(shape x-shape y)≤corr u x m-corr u y m:=by
 unfold corr
 rw[←sum_sub_distrib,
   show (m:ℝ)*(shape x-shape y)=∑_i∈range m,(shape x-shape y) by
     rw[sum_const,card_range,nsmul_eq_mul]]
 refine sum_le_sum fun i _=>?_
 have h:=increment_mono (((i:ℝ)+1)*u) (by positivity) hy (hy.trans_le hyx) hyx
 change shape (y+((i:ℝ)+1)*u)-shape y≤shape (x+((i:ℝ)+1)*u)-shape x at h
 rw[add_comm y,add_comm x] at h
 linarith only[h]
end GW.Tilt
end
section
namespace GW.Tilt
open Real
def base (a c j k:ℕ):ℝ:=
 (j:ℝ)*log (grid 1 (k*a) (k*c))-(k:ℝ)*log (grid 1 (j*a) (j*c))
def score (q:ℝ) (a c j k s:ℕ):ℝ:=
 (j:ℝ)*log (grid q (k*a) (k*c))-(k:ℝ)*log (grid q (j*a) (j*c))-(s:ℝ)*log q
lemma score_one (a c j k s:ℕ):score 1 a c j k s=base a c j k:=by
 simp[score,base]
lemma score_gain (u:ℝ) (hu:0<u) (a c j k s:ℕ) (hjk:j≤k)
   (hs:2*s=a*c*j*(k-j)*k):
   score (exp (-2*u)) a c j k s=base a c j k+
     ((j:ℝ)*corr u (↑(k*c)*u) (k*a)-(k:ℝ)*corr u (↑(j*c)*u) (j*a)):=by
 have hr:=congrArg (fun n:ℕ=>(n:ℝ)) hs
 simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hjk] at hr
 unfold score base
 rw[grid_log_tilt u hu,grid_log_tilt u hu,log_exp]
 push_cast
 linarith only[congrArg (fun w:ℝ=>w*u) hr]
lemma scale_prefix (u x:ℝ) (hu:0<u) (hx:0<x)
   (a j k:ℕ) (ha:0<a) (hjk:j≤k):
   (k:ℝ)*corr u x (j*a)≤(j:ℝ)*corr u x (k*a):=by
 have h:=corr_prefix u x hu hx.le (j*a) (k*a) (Nat.mul_le_mul_right a hjk)
 simp only[Nat.cast_mul] at h
 apply (mul_le_mul_iff_right₀ (show (0:ℝ)<a by exact_mod_cast ha)).mp
 linarith only[h]
lemma gain_secant (u:ℝ) (hu:0<u) (a c j k s:ℕ)
   (ha:0<a) (hc:0<c) (hj:4≤j) (hjk:j<k)
   (hs:2*s=a*c*j*(k-j)*k):
   base a c j k+5*↑(j*a)*(shape (↑(k*c)*u)-shape (4/5*(↑(k*c)*u)))≤
     score (exp (-2*u)) a c j k s:=by
 have hjp:0<j:=by omega
 have hk:5≤(k:ℝ):=by exact_mod_cast (show 5≤k by omega)
 have hkp:0<k:=by omega
 have hx:0<(↑(k*c):ℝ)*u:=by positivity
 have hy:0<(↑(j*c):ℝ)*u:=by positivity
 have hle:(↑(j*c):ℝ)*u≤↑(k*c)*u:=by
   apply mulR _ hu.le
   exact_mod_cast Nat.mul_le_mul_right c hjk.le
 have hgap:(k:ℝ)*(↑(j*c)*u)≤((k:ℝ)-1)*(↑(k*c)*u):=by
   have h:(j:ℝ)+1≤k:=by exact_mod_cast (show j+1≤k from hjk)
   push_cast
   linarith only[mulR h (show 0≤(k:ℝ)*c*u by positivity)]
 have h1:=mulL (secant_five _ _ _ hx hk hy hgap)
   (show 0≤(↑(j*a):ℝ) by positivity)
 have h2:=mulL (corr_shift u _ _ hu hy hle (j*a))
   (show 0≤(k:ℝ) by positivity)
 have h3:=scale_prefix u _ hu hx a j k ha hjk.le
 rw[score_gain u hu _ _ _ _ _ hjk.le hs]
 linarith only[h1,h2,h3]
end GW.Tilt
end
section
namespace GW.Tilt
open Real
def stepGain (T:ℝ):ℝ:=
 if 2*T<3 then 1
 else if 2*T<5 then 103/100
 else if 2*T<7 then 13/12
 else 7/6
def allowance (a j k:ℕ) (T:ℝ):ℝ:=
 floor0 a j k*(stepGain T)^(5*(j*a))
lemma stepGain_pos (T:ℝ):0<stepGain T:=by
 unfold stepGain
 split_ifs<;>norm_num
lemma allowed_pos (a j k:ℕ) (T:ℝ) (hj:0<j) (hk:0<k):
   0<allowance a j k T:=
 mul_pos (floor0_pos a j k hj hk) (pow_pos (stepGain_pos _) _)
lemma step_log (x:ℝ) (hx:0<x):
   log (stepGain (2*x))≤shape x-shape (4/5*x):=by
 unfold stepGain
 rw[show 2*(2*x)=4*x by ring]
 split_ifs with h₁ h₂ h₃
 · rw[log_one]
   exact sub_nonneg.mpr (shape_mono (show 0<4/5*x by positivity) hx (by linarith))
 · exact sample_three x (le_of_not_gt h₁)
 · exact sample_five x (le_of_not_gt h₂)
 · exact sample_seven x (le_of_not_gt h₃)
lemma score_all (a c j k s:ℕ) (ha:0<a) (hac:a≤c)
   (hj:4≤j) (hjk:j<k) (hkj:k<2*j) (hA:56≤a*j*k∨6*a≤c)
   (hs:2*s=a*c*j*(k-j)*k) (q:ℝ) (hq:0<q) (hq1:q≤1):
   log (allowance a j k (-log q*k*c))≤score q a c j k s:=by
 have hp:0<j:=by omega
 have hc:=ha.trans_le hac
 have hk:0<k:=by omega
 have hb:log (floor0 a j k)≤base a c j k:=floor0_bound a c j k ha hac hj hjk hkj hA
 rcases hq1.eq_or_lt with heq|hlt
 · subst q
   rw[score_one]
   simpa only[allowance,stepGain,log_one,neg_zero,zero_mul,mul_zero,
     if_pos (show (0:ℝ)<3 by norm_num),one_pow,mul_one] using hb
 · let u:=-log q/2
   have hu:0<u:=div_pos (neg_pos.mpr (log_neg hq hlt)) (by norm_num)
   have ht:-log q*k*c=2*(↑(k*c)*u):=by unfold u; push_cast; ring
   have hg:=gain_secant u hu a c j k s ha hc hj hjk hs
   rw[show -2*u=log q by unfold u; ring,exp_log hq] at hg
   rw[ht,allowance,log_mul (floor0_pos a j k hp hk).ne' (pow_pos (stepGain_pos _) _).ne',
     log_pow,Nat.cast_mul 5 (j*a),Nat.cast_ofNat]
   exact (add_le_add hb (mulL
     (step_log _ (show (0:ℝ)<↑(k*c)*u by positivity)) (by positivity))).trans hg
lemma product_all (a c j k s:ℕ) (ha:0<a) (hac:a≤c)
   (hj:4≤j) (hjk:j<k) (hkj:k<2*j) (hA:56≤a*j*k∨6*a≤c)
   (hs:2*s=a*c*j*(k-j)*k) (q:ℝ) (hq:0<q) (hq1:q≤1):
   allowance a j k (-log q*k*c)*(q^s*grid q (j*a) (j*c)^k)≤
     grid q (k*a) (k*c)^j:=by
 have hp:0<j:=by omega
 have hf:=allowed_pos a j k (-log q*k*c) hp (hp.trans hjk)
 have hl:=grid_pos hq (k*a) (k*c)
 have hr:=grid_pos hq (j*a) (j*c)
 have hs':=score_all a c j k s ha hac hj hjk hkj hA hs q hq hq1
 unfold score at hs'
 rw[←log_le_log_iff (by positivity) (by positivity),log_mul hf.ne' (by positivity),
   log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
 linarith only[hs']
end GW.Tilt
end
section
namespace GW.Tilt
open Polynomial OMA.S_mo_330620
lemma grid_degree (m n:ℕ):
   (gb (m+n) m).natDegree≤m*n:=by
 induction m generalizing n with
 | zero=>simp[gb_zero_right]
 | succ m ih=>
   induction n with
   | zero=>simp[gb_self]
   | succ n hin=>
     rw[show m+1+(n+1)=m+(n+1)+1 by omega,gb]
     apply natDegree_add_le_of_degree_le
     · exact (ih (n+1)).trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
     · rw[show m+(n+1)=m+1+n by omega]
       exact (natDegree_mul_le_of_le (natDegree_X_pow_le (m+1)) hin).trans (le_of_eq (by ring))
lemma eval_range (D:ℕ) (p:Pol) (h:p.natDegree≤D) (q:ℝ):
   (∑i∈Finset.range (D+1),(p.coeff i:ℝ)*q^i)=point q p:=
 (eval₂_eq_sum_range' (Nat.castRingHom ℝ) (Nat.lt_succ_of_le h) q).symm
lemma double_shift (a c j k:ℕ) (hjk:j≤k):
   2*(a*c*j*(k-j)*k/2)=a*c*j*(k-j)*k:=by
 apply Nat.mul_div_cancel'
 rcases (Nat.even_or_odd j) with ⟨t,he⟩|hj
 · rw[he]
   exact ⟨a*c*t*(k-(t+t))*k,by ring⟩
 rcases (Nat.even_or_odd k) with ⟨t,he⟩|hk
 · rw[he]
   exact ⟨a*c*j*(t+t-j)*t,by ring⟩
 have hsub:Even (k-j):=by
   rcases hj with ⟨u,hu⟩
   rcases hk with ⟨v,hv⟩
   rw[Nat.even_iff]
   omega
 rcases hsub with ⟨t,he⟩
 rw[he]
 exact ⟨a*c*j*t*k,by ring⟩
lemma sum_all (a c j k s:ℕ) (ha:0<a) (hac:a≤c)
   (hj:4≤j) (hjk:j<k) (hkj:k<2*j) (hA:56≤a*j*k∨6*a≤c)
   (hs:2*s=a*c*j*(k-j)*k) (q:ℝ) (hq:0<q) (hq1:q≤1):
   let D:=j*k^2*a*c
   let L:=gb (k*a+k*c) (k*a)^j
   let R:=Polynomial.X^s*gb (j*a+j*c) (j*a)^k
   allowance a j k (-Real.log q*k*c)*
     (∑u∈Finset.range (D+1),(R.coeff u:ℝ)*q^u)≤
       ∑u∈Finset.range (D+1),(L.coeff u:ℝ)*q^u:=by
 have hl:(gb (k*a+k*c) (k*a)^j).natDegree≤j*k^2*a*c:=
   (natDegree_pow_le_of_le j (grid_degree (k*a) (k*c))).trans (le_of_eq (by ring))
 have hd:2*s+k*(j*a*(j*c))=j*k^2*a*c:=by
   rw[hs]
   calc
     _=a*c*j*((k-j)+j)*k:=by ring
     _=_:=by rw[Nat.sub_add_cancel hjk.le]; ring
 have hr:(X^s*gb (j*a+j*c) (j*a)^k).natDegree≤j*k^2*a*c:=
   (natDegree_mul_le_of_le (natDegree_X_pow_le s)
     (natDegree_pow_le_of_le k (grid_degree (j*a) (j*c)))).trans (by omega)
 dsimp only
 rw[eval_range _ _ hr,eval_range _ _ hl,map_mul,map_pow,point_X,map_pow,map_pow]
 exact product_all a c j k s ha hac hj hjk hkj hA hs q hq hq1
end GW.Tilt
namespace QDom
open OMA.S_mo_330620
def Hglobal:Prop:=
 ∀(a b j k:ℕ),1≤a→2*a≤b→4≤j→j<k→k<2*j→
   Nat.Coprime j k→(56≤a*j*k∨6*a≤b-a)→
   let shift:=a*(b-a)*j*(k-j)*k/2
   let D:=j*k^2*a*(b-a)
   let L:=gb (k*b) (k*a)^j
   let R:=Polynomial.X^shift*gb (j*b) (j*a)^k
   ∀q:ℝ,0<q→q≤1→
   let T:=-Real.log q*(k:ℝ)*((b-a:ℕ):ℝ)
   let B:ℝ:=GW.Tilt.allowance a j k T
   B*(∑u∈Finset.range (D+1),(R.coeff u:ℝ)*q^u)≤
     ∑u∈Finset.range (D+1),(L.coeff u:ℝ)*q^u
lemma proof_Hglobal:Hglobal:=by
 intro a b j k ha hab hj hjk hkj _ hA
 dsimp only
 intro q hq hq1
 have h (m:ℕ):m*b=m*a+m*(b-a):=by
   rw[←Nat.mul_add,Nat.add_sub_of_le (show a≤b by omega)]
 rw[h k,h j]
 exact GW.Tilt.sum_all a (b-a) j k _ ha (by omega) hj hjk hkj hA
   (GW.Tilt.double_shift _ _ _ _ hjk.le) q hq hq1
end QDom
end
namespace QDom
open OMA.S_mo_330620
def Hlocal:Prop:=
 ∀(a b j k:ℕ),1≤a→2*a≤b→4≤j→j<k→k<2*j→
   Nat.Coprime j k→(56≤a*j*k∨6*a≤b-a)→
   let shift:=a*(b-a)*j*(k-j)*k/2
   let D:=j*k^2*a*(b-a)
   let L:=gb (k*b) (k*a)^j
   let R:=Polynomial.X^shift*gb (j*b) (j*a)^k
   ∀i:ℕ,shift< i→2*i≤D→
   ∀q:ℝ,0<q→q≤1→
   (∑u∈Finset.range (D+1),((u:ℝ)-i)*(L.coeff u:ℝ)*q^u)=0→
   let T:=-Real.log q*(k:ℝ)*((b-a:ℕ):ℝ)
   let B:ℝ:=GW.Tilt.allowance a j k T
   (R.coeff i:ℝ)*(∑u∈Finset.range (D+1),(L.coeff u:ℝ)*q^u)≤
     B*(L.coeff i:ℝ)*(∑u∈Finset.range (D+1),(R.coeff u:ℝ)*q^u)
lemma reduced_coprime_strip (h4:Hlocal)
   {a b j k:ℕ} (ha:1≤a) (hab:2*a≤b)
   (hj:2≤j) (hjk:j<k) (hk2j:k<2*j) (hcop:Nat.Coprime j k):
   let shift:=a*(b-a)*j*(k-j)*k/2
   ∀i:ℕ,
     (Polynomial.X^shift*gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i:=by
 apply reduce_half_and_endpoints (by omega) (by omega)
 by_cases hj3:j≤3
 · exact proof_H1 a b j k ha hab hj hj3 hjk hk2j hcop
 have hj4:4≤j:=by omega
 by_cases hlarge:56≤a*j*k∨6*a≤b-a
 case neg=>
   dsimp only
   intro i _ hi
   exact GW.Tiny.forty_five a b j k i ha hab hj4 hjk hk2j hcop (by omega) (by omega) hi
 dsimp only
 intro i hi hi'
 have hka:k*a≤k*b:=Nat.mul_le_mul_left k (by omega)
 have hd:j*(k*a*(k*b-k*a))=j*k^2*a*(b-a):=by
   rw[←Nat.mul_sub_left_distrib]
   ring
 let shift:=a*(b-a)*j*(k-j)*k/2
 let D:=j*k^2*a*(b-a)
 let L:=gb (k*b) (k*a)^j
 let R:=Polynomial.X^shift*gb (j*b) (j*a)^k
 let B (q:ℝ):ℝ:=
   let T:=-Real.log q*(k:ℝ)*((b-a:ℕ):ℝ)
   GW.Tilt.allowance a j k T
 have hpal:∀u≤D,L.coeff (D-u)=L.coeff u:=by
   unfold D L
   rw[←hd]
   exact pow_palindromic (fun u hu=>gb_coeff_eq_zero_of_gt (k*b) (k*a) u hka hu)
     (fun u hu=>gb_palindromic (k*b) (k*a) u hka hu) j
 have h0:0<L.coeff 0:=
   pow_coeff_pos (fun u hu=>gb_coeff_pos (k*b) (k*a) u hka hu) j 0 (Nat.zero_le _)
 exact transfer_at_saddle L.coeff R.coeff D i B h0 hpal (Nat.lt_of_le_of_lt
   (Nat.zero_le _) hi) hi' (proof_Hglobal a b j k ha hab hj4 hjk hk2j hcop hlarge)
   (h4 a b j k ha hab hj4 hjk hk2j hcop hlarge i hi hi')
lemma reduced_coprime (h4:Hlocal)
   {a b j k:ℕ} (ha:1≤a) (hab:2*a≤b)
   (hj:1≤j) (hjk:j≤k) (hcop:Nat.Coprime j k):
   let shift:=a*(b-a)*j*(k-j)*k/2
   ∀i:ℕ,
     (Polynomial.X^shift*gb (j*b) (j*a)^k).coeff i≤
       (gb (k*b) (k*a)^j).coeff i:=by
 by_cases hdvd:j ∣ k
 · exact case_dvd (by omega) hjk hdvd
 · have hj2:2≤j:=by
     by_contra hlt
     have hj1:j=1:=by omega
     subst hj1
     exact hdvd (one_dvd k)
   set r:=k % j with hr_def
   have hr_pos:0<r:=Nat.pos_of_ne_zero fun h=>hdvd (Nat.dvd_of_mod_eq_zero h)
   have hr_lt:r<j:=Nat.mod_lt k (by omega)
   set q:=k/j with hq_def
   have hq_pos:1≤q:=Nat.div_pos hjk (by omega)
   have hk_eq:k=(j+r)+(q-1)*j:=by
     have hdiv:=Nat.div_add_mod k j
     have hq1:q=(q-1)+1:=by omega
     calc
       k=j*q+r:=hdiv.symm
       _=j*((q-1)+1)+r:=by rw[←hq1]
       _=(j+r)+(q-1)*j:=by ring
   have hcop_r:Nat.Coprime j (j+r):=by
     have h1:Nat.Coprime j r:=by
       rw[hr_def,Nat.Coprime,Nat.gcd_comm,←Nat.gcd_rec]
       exact hcop
     exact Nat.coprime_self_add_right.mpr h1
   have hbase:=reduced_coprime_strip h4 ha hab hj2 (by omega) (by omega) hcop_r
   have hstep:=step_add_mul_j (by omega) (le_of_lt (show j<j+r by omega)) (q-1) hbase
   simpa only[←hk_eq] using hstep
lemma complete_of_local:Hlocal→
   ∀(a b j k:ℕ),a≤b→j≤k→
     let shift:=a*(b-a)*j*(k-j)*k/2
     ∀i:ℕ,
       (Polynomial.X^shift*gb (j*b) (j*a)^k).coeff i≤
         (gb (k*b) (k*a)^j).coeff i:=by
 intro h4 a b j k hab hjk
 by_cases ha0:a=0
 · subst ha0; exact case_a_zero b j k
 · by_cases hab_eq:a=b
   · subst a; exact case_a_eq_b b j k
   · by_cases hj0:j=0
     · subst hj0; exact case_j_zero a b k
     · set g:=Nat.gcd j k with hg_def
       have hg_pos:0<g:=Nat.gcd_pos_of_pos_left k (by omega)
       set j':=j/g with hj'_def
       set k':=k/g with hk'_def
       have hj_eq:j=g*j':=(Nat.mul_div_cancel' (Nat.gcd_dvd_left j k)).symm
       have hk_eq:k=g*k':=(Nat.mul_div_cancel' (Nat.gcd_dvd_right j k)).symm
       have hj'_pos:1≤j':=Nat.pos_of_mul_pos_left (show 0<g*j' by omega)
       have hjk':j'≤k':=Nat.le_of_mul_le_mul_left (show g*j'≤g*k' by omega) hg_pos
       have hcop':Nat.Coprime j' k':=Nat.coprime_div_gcd_div_gcd hg_pos
       apply gcd_scale hjk' hj_eq hk_eq
       have hga_pos:1≤g*a:=Nat.mul_pos hg_pos (by omega)
       have hga_lt:g*a<g*b:=Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
       by_cases hhalf:2*(g*a)≤g*b
       · exact reduced_coprime h4 hga_pos hhalf hj'_pos hjk' hcop'
       · apply symm_a_sub (le_of_lt hga_lt)
         exact reduced_coprime h4 (by omega) (by omega) hj'_pos hjk' hcop'
end QDom
section
namespace GW.Slice
open Polynomial OMA.S_mo_330620
def weight (s:Finset ℕ):ℕ:=∑i∈s,i
def level (n a w:ℕ):Finset (Finset ℕ):=
 ((Finset.range n).powersetCard a).filter (fun s=>weight s=w)
lemma mem_level {n a w:ℕ} {s:Finset ℕ}:
   s∈level n a w↔s ⊆ Finset.range n∧s.card=a∧weight s=w:=by
 simp only[level,Finset.mem_filter,Finset.mem_powersetCard,and_assoc]
abbrev Space:=Finset ℕ→ℚ
def On (f:Space) (n a w:ℕ):Prop:=∀s,s ∉ level n a w→f s=0
def slide (i j:ℕ) (f:Space) (s:Finset ℕ):ℚ:=
 if i∈s∧j ∉ s then f (insert j (s.erase i)) else 0
def scale (n i:ℕ):ℚ:=((i:ℚ)+1)*((n:ℚ)-1-i)
def up (n:ℕ) (f:Space):Space:=fun s=>
 ∑i∈Finset.range (n-1),slide (i+1) i f s
def down (n:ℕ) (f:Space):Space:=fun s=>
 ∑i∈Finset.range (n-1),scale n i*slide i (i+1) f s
end GW.Slice
end
section
namespace GW.Slice
open Polynomial OMA.S_mo_330620
private lemma weight_sum (n a:ℕ):
   (∑s∈(Finset.range n).powersetCard a,(X:Pol)^weight s)=E n a:=by
 induction n generalizing a with
 | zero=>
   cases a with
   | zero=>simp[weight,E]
   | succ a=>
     have hem:(Finset.range 0).powersetCard (a+1)=∅:=
       Finset.powersetCard_eq_empty.mpr (by simp)
     rw[hem,Finset.sum_empty,E_zero 0 (↑(a+1:ℕ)) (by omega)]
 | succ n ih=>
   cases a with
   | zero=>
     rw[E_eq,gb_zero_right]
     simp[weight,tri]
   | succ a=>
     have hn:n ∉ Finset.range n:=by simp
     have hout (b:ℕ) (s:Finset ℕ) (hs:s∈(Finset.range n).powersetCard b):
         n ∉ s:=fun h=>hn ((Finset.mem_powersetCard.mp hs).1 h)
     have hd:Disjoint ((Finset.range n).powersetCard (a+1))
         (((Finset.range n).powersetCard a).image (insert n)):=by
       refine Finset.disjoint_left.mpr ?_
       intro s hs hi
       obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hi
       exact hout (a+1) _ hs (Finset.mem_insert_self _ _)
     have hinj:Set.InjOn (fun s:Finset ℕ=> insert n s)
         (↑((Finset.range n).powersetCard a):Set (Finset ℕ)):=by
       intro s hs t ht h
       change insert n s=insert n t at h
       apply Finset.ext
       intro i
       by_cases hi:i=n
       · subst i
         simp[hout a s hs,hout a t ht]
       · have he:i∈insert n s↔i∈insert n t:=by rw[h]
         simpa [hi] using he
     rw[Finset.range_add_one,Finset.powersetCard_succ_insert hn a,
       Finset.sum_union hd,Finset.sum_image hinj,E,
       show ((a+1:ℕ):ℤ)-1=a by omega,
       ←ih (a+1),←ih a,Finset.mul_sum]
     congr 1
     apply Finset.sum_congr rfl
     intro s hs
     unfold weight
     rw[Finset.sum_insert (hout a s hs),pow_add]
lemma level_card (n a w:ℕ):(level n a w).card=(E n a).coeff w:=by
 rw[level,Finset.card_filter,←weight_sum,finsetSum_coeff]
 simp only[coeff_X_pow,eq_comm]
lemma gb_level (n a t:ℕ):
   (gb n a).coeff t=(level n a (tri a+t)).card:=by
 rw[level_card,E_eq,coeff_X_pow_mul_eq,if_pos (show tri a≤tri a+t by omega),
   show tri a+t-tri a=t by omega]
end GW.Slice
end
section
namespace GW.Slice
private def occupied (s:Finset ℕ) (i:ℕ):ℚ:=
 if i∈s then 1 else 0
private lemma slideRound (i j:ℕ) (hij:i≠j) (f:Space) (s:Finset ℕ):
   slide i j (slide j i f) s=if i∈s∧j ∉ s then f s else 0:=by
 by_cases h:i∈s∧j ∉ s
 · have hj:j ∉ s.erase i:=fun hj'=>h.2 (Finset.mem_of_mem_erase hj')
   have h':j∈insert j (s.erase i)∧i ∉ insert j (s.erase i):=by
     simp[Finset.mem_insert,hij]
   simp only[slide,if_pos h,if_pos h',Finset.erase_insert hj,Finset.insert_erase h.1]
 · simp only[slide,if_neg h]
private lemma slideAt (i:ℕ) (f:Space) (s:Finset ℕ):
   slide i (i+1) (slide (i+1) i f) s-slide (i+1) i (slide i (i+1) f) s=
     (occupied s i-occupied s (i+1))*f s:=by
 have h:i≠i+1:=Nat.ne_of_lt (Nat.lt_succ_self i)
 rw[slideRound i (i+1) h,slideRound (i+1) i h.symm]
 by_cases hi:i∈s<;>by_cases hj:i+1∈s<;>simp[occupied,hi,hj]
private lemma slideApart (i j:ℕ) (hij:i≠j) (f:Space) (s:Finset ℕ):
   slide i (i+1) (slide (j+1) j f) s=slide (j+1) j (slide i (i+1) f) s:=by
 by_cases hsrc:i=j+1
 · subst i
   have h₁:j+1 ∉ insert (j+1+1) (s.erase (j+1)):=by
     simp[Finset.mem_insert]
   have h₂:j+1 ∉ insert j (s.erase (j+1)):=by simp[Finset.mem_insert]
   simp[slide,h₁,h₂]
 by_cases htgt:i+1=j
 · subst j
   simp[slide]
 have hsucc:i+1≠j+1:=fun h=>hij (Nat.succ.inj h)
 have hleft:
     (j+1∈insert (i+1) (s.erase i)∧j ∉ insert (i+1) (s.erase i))↔
     (j+1∈s∧j ∉ s):=by
   simp[Finset.mem_insert,Finset.mem_erase,Ne.symm hsrc,Ne.symm htgt,hij.symm]
 have hright:
     (i∈insert j (s.erase (j+1))∧i+1 ∉ insert j (s.erase (j+1)))↔
     (i∈s∧i+1 ∉ s):=by
   simp[Finset.mem_insert,Finset.mem_erase,hij,hsrc,htgt]
 have heq:insert j ((insert (i+1) (s.erase i)).erase (j+1))=
     insert (i+1) ((insert j (s.erase (j+1))).erase i):=by
   rw[Finset.erase_insert_of_ne hsucc,Finset.erase_insert_of_ne hij.symm,
     Finset.erase_right_comm,Finset.insert_comm]
 simp only[slide,hleft,hright,heq]
 split_ifs<;>rfl
private lemma expandDownUp (n:ℕ) (f:Space) (s:Finset ℕ):
   down n (up n f) s=
     ∑i∈Finset.range (n-1),∑j∈Finset.range (n-1),
       scale n i*slide i (i+1) (slide (j+1) j f) s:=by
 unfold down
 refine Finset.sum_congr rfl ?_
 intro i _
 rw[←Finset.mul_sum]
 by_cases h:i∈s∧i+1 ∉ s
 · simp only[slide,up,if_pos h]
 · simp only[slide,if_neg h,Finset.sum_const_zero]
private lemma expandUpDown (n:ℕ) (f:Space) (s:Finset ℕ):
   up n (down n f) s=
     ∑i∈Finset.range (n-1),∑j∈Finset.range (n-1),
       scale n i*slide (j+1) j (slide i (i+1) f) s:=by
 unfold up
 rw[Finset.sum_comm]
 refine Finset.sum_congr rfl ?_
 intro j _
 by_cases h:j+1∈s∧j ∉ s
 · simp only[slide,down,if_pos h]
 · simp only[slide,if_neg h,mul_zero,Finset.sum_const_zero]
private def boundary (n:ℕ) (s:Finset ℕ) (i:ℕ):ℚ:=
 (i:ℚ)*((n:ℚ)-i)*occupied s i
private lemma edgeDifference (n:ℕ) (s:Finset ℕ) (i:ℕ):
   scale n i*(occupied s i-occupied s (i+1))=
     ((n:ℚ)-1-2*i)*occupied s i+
       (boundary n s i-boundary n s (i+1)):=by
 unfold boundary scale
 rw[Nat.cast_add,Nat.cast_one]
 ring
private lemma sumEdges (n:ℕ) (s:Finset ℕ) (hs:s ⊆ Finset.range n):
   (∑i∈Finset.range (n-1),scale n i*(occupied s i-occupied s (i+1)))=
     (s.card:ℚ)*((n:ℚ)-1)-2*(weight s:ℚ):=by
 have hext:
     (∑i∈Finset.range (n-1),scale n i*(occupied s i-occupied s (i+1)))=
     ∑i∈Finset.range n,scale n i*(occupied s i-occupied s (i+1)):=by
   cases n with
   | zero=>rfl
   | succ m=>
     have hz:scale (m+1) m=0:=by simp[scale]
     rw[show m+1-1=m by omega,Finset.sum_range_succ,hz,zero_mul,add_zero]
 rw[hext]
 simp only[edgeDifference]
 rw[Finset.sum_add_distrib,Finset.sum_range_sub']
 have hb:boundary n s 0-boundary n s n=0:=by simp[boundary]
 rw[hb,add_zero]
 calc
   _=∑i∈s,((n:ℚ)-1-2*i)*occupied s i:=by
     symm
     refine Finset.sum_subset hs ?_
     intro i _ hi
     simp[occupied,hi]
   _=∑i∈s,((n:ℚ)-1-2*i):=by
     refine Finset.sum_congr rfl ?_
     intro i hi
     simp[occupied,hi]
   _=_:=by
     rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum]
     simp only[weight,Nat.cast_sum]
lemma diagonal (n:ℕ) (f:Space) (s:Finset ℕ) (hs:s ⊆ Finset.range n):
   down n (up n f) s-up n (down n f) s=
     ((s.card:ℚ)*((n:ℚ)-1)-2*(weight s:ℚ))*f s:=by
 rw[expandDownUp,expandUpDown,←Finset.sum_sub_distrib]
 calc
   _=∑i∈Finset.range (n-1),
         scale n i*(occupied s i-occupied s (i+1))*f s:=by
     refine Finset.sum_congr rfl ?_
     intro i hi
     rw[←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i hi]
     · rw[←mul_sub,slideAt,mul_assoc]
     · intro j _ hji
       rw[slideApart i j hji.symm,sub_self]
   _=_:=by rw[←Finset.sum_mul,sumEdges n s hs]
end GW.Slice
end
section
namespace GW.Slice
private lemma slide_source {s:Finset ℕ} {i j n a w:ℕ}
   (hi:i<n) (hs:i∈s∧j ∉ s)
   (ht:insert j (s.erase i)∈level n a w):
   s ⊆ Finset.range n∧s.card=a∧weight s+j=w+i:=by
 obtain ⟨hsub,hcard,hwt⟩:=mem_level.mp ht
 have hj:j ∉ s.erase i:=fun h=>hs.2 (Finset.mem_erase.mp h).2
 rw[Finset.card_insert_of_notMem hj,Finset.card_erase_add_one hs.1] at hcard
 refine ⟨?_,hcard,?_⟩
 · intro x hx
   by_cases hxi:x=i
   · subst x
     exact Finset.mem_range.mpr hi
   · exact hsub (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hxi,hx⟩)))
 · have hw:weight s=i+weight (s.erase i):=by
     calc
       weight s=weight (insert i (s.erase i)):=by rw[Finset.insert_erase hs.1]
       _=i+weight (s.erase i):=by
         unfold weight
         rw[Finset.sum_insert (Finset.notMem_erase i s)]
   unfold weight at hwt
   rw[Finset.sum_insert hj] at hwt
   unfold weight at hw ⊢
   omega
lemma on_up {f:Space} {n a w:ℕ} (hf:On f n a w):
   On (up n f) n a (w+1):=by
 intro s hs
 unfold up
 apply Finset.sum_eq_zero
 intro i hi
 have hir:=Finset.mem_range.mp hi
 by_cases h:i+1∈s∧i ∉ s
 · rw[slide,if_pos h]
   apply hf
   intro ht
   obtain ⟨hsub,hcard,hwt⟩:=slide_source (by omega:i+1<n) h ht
   exact hs (mem_level.mpr ⟨hsub,hcard,by omega⟩)
 · rw[slide,if_neg h]
private lemma down_vanishes {f:Space} {n a w:ℕ} (hf:On f n a w)
   (s:Finset ℕ)
   (hs:s ⊆ Finset.range n→s.card=a→weight s+1=w→False):
   down n f s=0:=by
 unfold down
 apply Finset.sum_eq_zero
 intro i hi
 have hir:=Finset.mem_range.mp hi
 suffices hz:slide i (i+1) f s=0 by rw[hz,mul_zero]
 by_cases h:i∈s∧i+1 ∉ s
 · rw[slide,if_pos h]
   apply hf
   intro ht
   obtain ⟨hsub,hcard,hwt⟩:=slide_source (by omega:i<n) h ht
   exact hs hsub hcard (by omega)
 · rw[slide,if_neg h]
lemma on_down {f:Space} {n a w:ℕ} (hf:On f n a (w+1)):
   On (down n f) n a w:=by
 intro s hs
 apply down_vanishes hf s
 intro hsub hcard hwt
 exact hs (mem_level.mpr ⟨hsub,hcard,by omega⟩)
lemma down_zero_weight {f:Space} {n a:ℕ} (hf:On f n a 0):
   down n f=0:=by
 funext s
 exact down_vanishes hf s (fun _ _ hwt=>Nat.succ_ne_zero _ hwt)
private lemma slide_add (i j:ℕ) (f g:Space) (s:Finset ℕ):
   slide i j (f+g) s=slide i j f s+slide i j g s:=by
 by_cases h:i∈s∧j ∉ s<;>simp[slide,h]
private lemma slide_smul (i j:ℕ) (c:ℚ) (f:Space) (s:Finset ℕ):
   slide i j (c • f) s=c*slide i j f s:=by
 by_cases h:i∈s∧j ∉ s<;>simp[slide,h,smul_eq_mul]
lemma down_smul (n:ℕ) (c:ℚ) (f:Space):down n (c • f)=c • down n f:=by
 funext s
 simp only[down,Pi.smul_apply,smul_eq_mul,slide_smul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i _
 exact mul_left_comm _ _ _
lemma up_add (n:ℕ) (f g:Space):up n (f+g)=up n f+up n g:=by
 funext s
 simp only[up,Pi.add_apply,slide_add,Finset.sum_add_distrib]
lemma up_smul (n:ℕ) (c:ℚ) (f:Space):up n (c • f)=c • up n f:=by
 funext s
 simp only[up,Pi.smul_apply,smul_eq_mul,slide_smul,Finset.mul_sum]
end GW.Slice
end
section
namespace GW.Slice
open Polynomial OMA.S_mo_330620
def gap (n a w:ℕ):ℚ:=(a:ℚ)*((n:ℚ)-1)-2*(w:ℚ)
lemma down_zero (n:ℕ):down n 0=0:=by
 simpa using down_smul n 0 0
lemma up_zero (n:ℕ):up n 0=0:=by
 simpa using up_smul n 0 0
lemma lower_support {f:Space} {n a w:ℕ} (hf:On f n a w):
   On (up n (down n f)) n a w:=by
 cases w with
 | zero=>
   rw[down_zero_weight hf,up_zero]
   intro s _
   rfl
 | succ w=>exact on_up (on_down hf)
lemma lower_eigen {f:Space} {n a w:ℕ} {c:ℚ} (hf:On f n a w)
   (he:down n (up n f)=c • f):
   up n (down n f)=(c-gap n a w) • f:=by
 funext s
 by_cases hs:s∈level n a w
 · obtain ⟨h₀,h₁,h₂⟩:=mem_level.mp hs
   have hd:=diagonal n f s h₀
   rw[h₁,h₂,he] at hd
   simp only[Pi.smul_apply,smul_eq_mul] at hd ⊢
   unfold gap
   linarith
 · rw[lower_support hf s hs,Pi.smul_apply,hf s hs,smul_zero]
lemma no_eigen {n a w:ℕ} {f:Space} {c:ℚ} (hf:On f n a w)
   (hp:0<gap n a w) (hc:c≤0) (he:down n (up n f)=c • f):
   f=0:=by
 induction w generalizing f c with
 | zero=>
   have hu:=lower_eigen hf he
   rw[down_zero_weight hf,up_zero] at hu
   funext s
   have h:=congrFun hu s
   simp only[Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
   exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
 | succ w ih=>
   have hu:=lower_eigen hf he
   have hdn:down n (up n (down n f))=(c-gap n a (w+1)) • down n f:=by
     rw[hu,down_smul]
   have hp':0<gap n a w:=by
     unfold gap at hp ⊢
     push_cast at hp
     linarith
   have hz:=ih (on_down hf) hp' (by linarith:c-gap n a (w+1)≤0) hdn
   rw[hz,up_zero] at hu
   funext s
   have h:=congrFun hu s
   simp only[Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at h ⊢
   exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
lemma raise_inj {f:Space} {n a w:ℕ} (hf:On f n a w)
   (hp:0<gap n a w) (hu:up n f=0):f=0:=
 no_eigen (c:=0) hf hp le_rfl (by rw[hu,down_zero,zero_smul])
abbrev Coords (n a w:ℕ):=↥(level n a w)→ℚ
def extend (n a w:ℕ) (f:Coords n a w):Space:=fun s=>
 if hs:s∈level n a w then f ⟨s,hs⟩ else 0
lemma extend_on (n a w:ℕ) (f:Coords n a w):On (extend n a w f) n a w:=by
 intro s hs
 simp[extend,hs]
def raiseMap (n a w:ℕ):Coords n a w→ₗ[ℚ] Coords n a (w+1) where
 toFun f s:=up n (extend n a w f) s.val
 map_add':=by
   intro f g
   have h:extend n a w (f+g)=extend n a w f+extend n a w g:=by
     funext s
     by_cases hs:s∈level n a w<;>simp[extend,hs]
   funext s
   rw[h,up_add]
   rfl
 map_smul':=by
   intro c f
   have h:extend n a w (c • f)=c • extend n a w f:=by
     funext s
     by_cases hs:s∈level n a w<;>simp[extend,hs]
   funext s
   rw[h,up_smul]
   rfl
lemma raiseMap_injective (n a w:ℕ) (hp:0<gap n a w):
   Function.Injective (raiseMap n a w):=by
 suffices hker:∀f,raiseMap n a w f=0→f=0 by
   intro f g h
   exact sub_eq_zero.mp (hker (f-g) (by rw[map_sub,h,sub_self]))
 intro f hf
 have h:up n (extend n a w f)=0:=by
   funext s
   by_cases hs:s∈level n a (w+1)
   · exact congrFun hf ⟨s,hs⟩
   · exact on_up (extend_on n a w f) s hs
 have hz:=raise_inj (extend_on n a w f) hp h
 funext s
 simpa [extend,s.property] using congrFun hz s.val
lemma level_grows (n a w:ℕ) (hp:0<gap n a w):
   (level n a w).card≤(level n a (w+1)).card:=by
 have h:=LinearMap.finrank_le_finrank_of_injective (raiseMap_injective n a w hp)
 simpa [Coords,Module.finrank_pi] using h
lemma unimodal (n a t:ℕ) (ha:a≤n) (ht:2*t<a*(n-a)):
   (gb n a).coeff t≤(gb n a).coeff (t+1):=by
 rw[gb_level,gb_level,←Nat.add_assoc]
 apply level_grows
 have tri_eq (u:ℕ):2*tri u+u=u*u:=by
   induction u with
   | zero=>rfl
   | succ u ih=>rw[tri_step]; nlinarith
 have eq:a*(n-a)+a*a=a*n:=by
   rw[←Nat.mul_add,Nat.sub_add_cancel ha]
 have hgap:2*(tri a+t)+a<a*n:=by
   nlinarith[tri_eq a]
 have hgapQ:2*((tri a:ℚ)+t)+a<(a:ℚ)*n:=by exact_mod_cast hgap
 unfold gap
 push_cast
 linarith
end GW.Slice
end
section
namespace GW.Slice
open Polynomial OMA.S_mo_330620
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/mo-330620.R1.lean#L213-L795 (via LTS Wiki)
-- @mwiederrecht, coefficient support and symmetry lemmas.




end GW.Slice
end
section
namespace GW.Slice
open Polynomial
structure Shape (p:Pol) (d:ℕ):Prop where
 outside:∀i,d< i→p.coeff i=0
 symmetric:∀i,i≤d→p.coeff (d-i)=p.coeff i
 rising:∀i,2*i<d→p.coeff i≤p.coeff (i+1)
def zc (p:Pol) (x:ℤ):ℤ:=
 if 0≤x then ↑(p.coeff x.toNat) else 0
lemma zc_nat (p:Pol) (x:ℕ):zc p x=p.coeff x:=by
 simp[zc]
lemma zc_neg (p:Pol) (x:ℤ) (h:x<0):zc p x=0:=by
 simp[zc,not_le.mpr h]
variable {d e:ℕ} {p q:Pol}
lemma Shape.mirror (hp:Shape p d) (x:ℤ):zc p ((d:ℤ)-x)=zc p x:=by
 by_cases h:x<0
 · rw[zc_neg p x h,zc,if_pos (by omega),hp.outside _ (by omega),Int.ofNat_zero]
 by_cases h':(d:ℤ)<x
 · rw[zc_neg _ _ (by omega),zc,if_pos (by omega),hp.outside _ (by omega),Int.ofNat_zero]
 rw[zc,zc,if_pos (by omega),if_pos (by omega),
     show ((d:ℤ)-x).toNat=d-x.toNat by omega,hp.symmetric _ (by omega)]
lemma Shape.closer (hp:Shape p d) (x y:ℤ) (h:x≤y) (h':x+y≤d):
   zc p x≤zc p y:=by
 by_cases hx:x<0
 · rw[zc_neg _ _ hx,zc]
   split<;>omega
 have rise (a b:ℕ) (hab:a≤b) (hb:2*b≤d):p.coeff a≤p.coeff b:=by
   induction b with
   | zero=>
     have ha:a=0:=by omega
     rw[ha]
   | succ b ih=>
     by_cases he:a=b+1
     · rw[he]
     · exact le_trans (ih (by omega) (by omega)) (hp.rising b (by omega))
 by_cases hy:2*y≤d
 · have hh:=rise x.toNat y.toNat (by omega) (by omega)
   rw[zc,zc,if_pos (by omega),if_pos (by omega)]
   exact_mod_cast hh
 · rw[←hp.mirror y]
   have hh:=rise x.toNat ((d:ℤ)-y).toNat (by omega) (by omega)
   rw[zc,zc,if_pos (by omega),if_pos (by omega)]
   exact_mod_cast hh
lemma Shape.conv (hp:Shape p d) (q:Pol) (n:ℕ):
   ((p*q).coeff n:ℤ)=∑i∈Finset.range (d+1),zc p i*zc q ((n:ℤ)-i):=by
 rw[coeff_mul,Nat.cast_sum]
 let r:=(Finset.range (d+1)).filter (·≤n)
 have hsub:(∑i∈r,zc p i*zc q ((n:ℤ)-i))=
     ∑i∈Finset.range (d+1),zc p i*zc q ((n:ℤ)-i):=by
   apply Finset.sum_subset (Finset.filter_subset _ _)
   intro i hi hh
   have h:¬ i≤n:=fun h=>hh (Finset.mem_filter.mpr ⟨hi,h⟩)
   rw[zc_neg q _ (by omega),mul_zero]
 rw[←hsub]
 let s:=(Finset.antidiagonal n).filter (fun t=>t.1≤d)
 have hs:(∑t∈s,(↑(p.coeff t.1*q.coeff t.2):ℤ))=
     ∑t∈Finset.antidiagonal n,(↑(p.coeff t.1*q.coeff t.2):ℤ):=by
   apply Finset.sum_subset (Finset.filter_subset _ _)
   intro t ht hh
   have h:¬ t.1≤d:=fun h=>hh (Finset.mem_filter.mpr ⟨ht,h⟩)
   rw[hp.outside t.1 (by omega),zero_mul,Int.ofNat_zero]
 rw[←hs]
 refine Finset.sum_nbij' (fun t=>t.1) (fun i=>(i,n-i)) ?_ ?_ ?_ ?_ ?_
 · intro t ht
   simp only[r,s,Finset.mem_filter,Finset.mem_range,Finset.mem_antidiagonal] at ht ⊢
   omega
 · intro i hi
   simp only[r,s,Finset.mem_filter,Finset.mem_range,Finset.mem_antidiagonal] at hi ⊢
   omega
 · intro t ht
   simp only[s,Finset.mem_filter,Finset.mem_antidiagonal] at ht
   ext
   · rfl
   · dsimp; omega
 · intro i _
   rfl
 · intro t ht
   simp only[s,Finset.mem_filter,Finset.mem_antidiagonal] at ht
   rw[show (n:ℤ)-t.1=t.2 by omega,zc_nat,zc_nat,Nat.cast_mul]
end GW.Slice
end
section
namespace GW.Slice
open Polynomial OMA.S_mo_330620
variable {d e:ℕ} {p q:Pol}
def edgeTerm (p q:Pol) (t i:ℕ):ℤ:=
 (zc p i-zc p ((i:ℤ)-1))*zc q ((t:ℤ)+1-i)
lemma Shape.jump (hp:Shape p d) (q:Pol) (t:ℕ):
   ((p*q).coeff (t+1):ℤ)-((p*q).coeff t:ℤ)=
     ∑i∈Finset.range (d+1+1),edgeTerm p q t i:=by
 simp only[edgeTerm,sub_mul,Finset.sum_sub_distrib]
 congr 1
 · rw[hp.conv q,Finset.sum_range_succ _ (d+1),zc_nat p (d+1),
       hp.outside (d+1) (by omega),Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,
       Nat.cast_one]
 · rw[hp.conv q,Finset.sum_range_succ' _ (d+1),zc_neg p ((↑(0:ℕ):ℤ)-1) (by norm_num),
       zero_mul,add_zero]
   apply Finset.sum_congr rfl
   intro i _
   rw[show (↑(i+1:ℕ):ℤ)-1=i by omega,
       show (t:ℤ)+1-↑(i+1:ℕ)=(t:ℤ)-i by omega]
lemma Shape.edgePair (hp:Shape p d) (hq:Shape q e)
   {t i:ℕ} (ht:2*t<d+e) (hi:i≤d+1):
   0≤edgeTerm p q t i+edgeTerm p q t (d+1-i):=by
 let a:=(i:ℤ)
 let x:=(t:ℤ)+1-a
 let y:=(t:ℤ)-d+a
 have hA:(↑(d+1-i:ℕ):ℤ)=(d:ℤ)-(a-1):=by unfold a; omega
 have hB:(↑(d+1-i:ℕ):ℤ)-1=(d:ℤ)-a:=by omega
 have hY:(t:ℤ)+1-↑(d+1-i:ℕ)=y:=by unfold y; omega
 have eq:edgeTerm p q t i+edgeTerm p q t (d+1-i)=
     (zc p a-zc p (a-1))*(zc q x-zc q y):=by
   unfold edgeTerm
   rw[hB,hY,hA,hp.mirror (a-1),hp.mirror a]
   dsimp [x,a]
   ring
 rw[eq]
 have hsum:x+y≤(e:ℤ):=by unfold x y; omega
 by_cases h:2*a≤(d:ℤ)+1
 · exact mul_nonneg (sub_nonneg.mpr (hp.closer (a-1) a (by omega) (by omega)))
     (sub_nonneg.mpr (hq.closer y x (by unfold x y; omega) (by omega)))
 · have h₁:zc p a≤zc p (a-1):=by
     rw[←hp.mirror a,←hp.mirror (a-1)]
     apply hp.closer<;>omega
   exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁)
     (sub_nonpos.mpr (hq.closer x y (by unfold x y; omega) hsum))
lemma Shape.mul (hp:Shape p d) (hq:Shape q e):
   Shape (p*q) (d+e) where
 outside:=mul_coeff_eq_zero_of_gt hp.outside hq.outside
 symmetric:=mul_palindromic hp.outside hq.outside hp.symmetric hq.symmetric
 rising:=by
   intro t ht
   have hsum:
       0≤∑i∈Finset.range (d+1+1),
         (edgeTerm p q t i+edgeTerm p q t (d+1-i)):=by
     apply Finset.sum_nonneg
     intro i hi
     exact hp.edgePair hq ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
   have href:(∑i∈Finset.range (d+1+1),edgeTerm p q t (d+1-i))=
       ∑i∈Finset.range (d+1+1),edgeTerm p q t i:=by
     simpa only[Nat.add_sub_cancel] using
       (Finset.sum_range_reflect (edgeTerm p q t) (d+1+1))
   rw[Finset.sum_add_distrib,href,←hp.jump q t] at hsum
   omega
lemma Shape.pow (hp:Shape p d) (m:ℕ):Shape (p^m) (m*d):=by
 induction m with
 | zero=>
   rw[pow_zero,zero_mul]
   constructor
   · intro i hi
     simp[coeff_one,show i≠0 by omega]
   · intro i hi
     simp only[show i=0 by omega,Nat.sub_zero]
   · intro i hi
     omega
 | succ m ih=>
   rw[pow_succ,Nat.succ_mul]
   exact ih.mul hp
lemma gaussian_shape (n a:ℕ) (ha:a≤n):
   Shape (gb n a) (a*(n-a)):=
 ⟨fun i=>gb_coeff_eq_zero_of_gt n a i ha,
   fun i=>gb_palindromic n a i ha,fun t=>unimodal n a t ha⟩
lemma gaussian_pow_unimodal (n a m t:ℕ) (ha:a≤n)
   (ht:2*t<m*(a*(n-a))):
   (gb n a^m).coeff t≤(gb n a^m).coeff (t+1):=
 ((gaussian_shape n a ha).pow m).rising t ht
end GW.Slice
end
section
namespace GW.Row
open Polynomial Real Finset OMA.S_mo_330620 GW.Tilt
def box (m n:ℕ):Pol:=gb (m+n) m
lemma box_eval (m n:ℕ) (q:ℝ):point q (box m n)=grid q m n:=rfl
lemma box_degree (m n:ℕ):(box m n).natDegree≤m*n:=by
 unfold box
 induction m generalizing n with
 | zero=>simp[gb_zero_right]
 | succ m ih=>
   induction n with
   | zero=>simp[gb_self]
   | succ n hin=>
     rw[show m+1+(n+1)=m+(n+1)+1 by omega,gb]
     apply natDegree_add_le_of_degree_le
     · exact (ih (n+1)).trans (Nat.mul_le_mul_right _ (Nat.le_succ m))
     · rw[show m+(n+1)=m+1+n by omega]
       exact (natDegree_mul_le_of_le (natDegree_X_pow_le (m+1)) hin).trans (le_of_eq (by ring))
lemma power_degree (m n p:ℕ):((box m n)^p).natDegree≤p*(m*n):=
 natDegree_pow_le_of_le p (box_degree m n)
lemma sum_fraction {K:Type} [Field K] (n:ℕ) (a:ℕ→K) (v:K):
   (∑i∈range n,a i)/v=∑i∈range n,a i/v:=by
 simp only[div_eq_mul_inv,Finset.sum_mul]
def prob (P:Pol) (q:ℝ) (i:ℕ):ℝ:=(P.coeff i:ℝ)*q^i/point q P
lemma prob_nonneg (m n:ℕ) {q:ℝ} (hq:0<q) (i:ℕ):
   0≤prob (box m n) q i:=by
 unfold prob
 rw[box_eval]
 exact div_nonneg (by positivity) (grid_pos hq _ _).le
lemma prob_sum (P:Pol) (D:ℕ) (hD:P.natDegree≤D) (q:ℝ) (hq:0<point q P):
   ∑i∈range (D+1),prob P q i=1:=by
 have ht:(∑i∈range (D+1),(P.coeff i:ℝ)*q^i)=point q P:=
   (eval₂_eq_sum_range' (Nat.castRingHom ℝ) (Nat.lt_succ_of_le hD) q).symm
 unfold prob
 rw[←sum_fraction,ht,div_self hq.ne']
def mean (m n:ℕ) (q:ℝ):ℝ:=
 ∑i∈range (m*n+1),prob (box m n) q i*i
def variance (m n:ℕ) (q:ℝ):ℝ:=
 ∑i∈range (m*n+1),prob (box m n) q i*((i:ℝ)-mean m n q)^2
def lengthScale (m n p:ℕ) (q:ℝ):ℝ:=√((p:ℝ)*variance m n q)
lemma mean_centered (m n:ℕ) {q:ℝ} (hq:0<q) (r:ℝ):
   ∑i∈range (m*n+1),prob (box m n) q i*(((i:ℝ)-mean m n q)/r)=0:=by
 have ht:=prob_sum (box m n) _ (box_degree _ _) q (grid_pos hq _ _)
 simp only[←mul_div_assoc,mul_sub]
 rw[←sum_fraction,sum_sub_distrib,←Finset.sum_mul,ht,one_mul]
 exact div_eq_zero_iff.mpr (Or.inl (sub_self _))
lemma variance_scaled (m n p:ℕ) (q:ℝ) {r:ℝ} (hr:0<r)
   (hv:r^2=p*variance m n q):
   ∑i∈range (m*n+1),prob (box m n) q i*(((i:ℝ)-mean m n q)/r)^2=1/(p:ℝ):=by
 simp only[div_pow,←mul_div_assoc]
 rw[←sum_fraction]
 change variance m n q/r^2=_
 have hne:(p:ℝ)*variance m n q≠0:=hv ▸ (pow_ne_zero _ hr.ne')
 apply (div_eq_div_iff (pow_ne_zero 2 hr.ne') (mul_ne_zero_iff.mp hne).1).mpr
 rw[hv,one_mul,mul_comm]
end GW.Row
end
section
namespace GW.Row
open Polynomial Finset GW.Tilt
lemma right_window (m n p s D i:ℕ) (hs:s≤ i) (hi:2*i≤D)
   (hD:2*s+p*(m*n)=D):
   ∀u:ℕ,i≤u→2*u≤D→
     (X^s*(box m n)^p).coeff i≤(X^s*(box m n)^p).coeff u:=by
 intro u hiu
 induction u,hiu using Nat.le_induction with
 | base=> intro _; exact le_rfl
 | succ u hiu ih=>
   intro hu
   refine (ih (by omega)).trans ?_
   have hsu:=hs.trans hiu
   rw[QDom.coeff_X_pow_mul_eq,QDom.coeff_X_pow_mul_eq,
     if_pos hsu,if_pos (hsu.trans (Nat.le_succ u)),
     show u+1-s=u-s+1 by omega]
   unfold box
   apply GW.Slice.gaussian_pow_unimodal (m+n) m p (u-s) (by omega)
   rw[show m+n-m=n by omega]
   omega
lemma right_degree (m n p s D:ℕ) (hD:2*s+p*(m*n)=D):
   (X^s*(box m n)^p).natDegree≤D:=
 (natDegree_mul_le_of_le (natDegree_X_pow_le s) (power_degree m n p)).trans (by omega)
lemma right_point (m n p s:ℕ) (q:ℝ):
   point q (X^s*(box m n)^p)=q^s*(grid q m n)^p:=by
 rw[map_mul,map_pow,point_X,map_pow,box_eval]
lemma right_point_pos (m n p s:ℕ) {q:ℝ} (hq:0<q):
   0<point q (X^s*(box m n)^p):=by
 rw[right_point]
 exact mul_pos (pow_pos hq s) (pow_pos (grid_pos hq m n) p)
lemma finite_point (P:Pol) (D:ℕ) (hD:P.natDegree≤D) (q:ℝ):
   (∑u∈range (D+1),(P.coeff u:ℝ)*q^u)=point q P:=
 (eval₂_eq_sum_range' (Nat.castRingHom ℝ) (Nat.lt_succ_of_le hD) q).symm
lemma right_finite (m n p s D:ℕ) (hD:2*s+p*(m*n)=D) (q:ℝ):
   (∑u∈range (D+1),((X^s*(box m n)^p).coeff u:ℝ)*q^u)=
     point q (X^s*(box m n)^p):=
 finite_point _ D (right_degree m n p s D hD) q
lemma prob_unshift (P:Pol) {s i:ℕ} (hs:s≤ i) {q:ℝ} (hq:0<q):
   prob (X^s*P) q i=prob P q (i-s):=by
 have he:q^i=q^s*q^(i-s):=by rw[←pow_add,Nat.add_sub_of_le hs]
 unfold prob
 rw[QDom.coeff_X_pow_mul_eq,if_pos hs,map_mul,map_pow,point_X,he,
   mul_left_comm _ (q^s),mul_div_mul_left _ _ (pow_ne_zero _ hq.ne')]
lemma point_comparison {L R:Pol} {q B:ℝ} {i:ℕ} (hq:0<q)
   (hl:0<point q L) (hr:0<point q R)
   (hm:prob R q i≤B*prob L q i):
   (R.coeff i:ℝ)*point q L≤B*(L.coeff i:ℝ)*point q R:=by
 unfold prob at hm
 rw[←mul_div_assoc,div_le_div_iff₀ hr hl] at hm
 apply le_of_mul_le_mul_right _ (pow_pos hq i)
 calc
   _=((R.coeff i:ℝ)*q^i)*point q L:=by ring
   _≤(B*((L.coeff i:ℝ)*q^i))*point q R:=hm
   _=_:=by ring
lemma right_transfer (L:Pol) (m n p s D i:ℕ) {q B:ℝ}
   (hs:s≤ i) (hD:2*s+p*(m*n)=D) (hL:L.natDegree≤D)
   (hq:0<q) (hl:0<point q L)
   (hm:prob ((box m n)^p) q (i-s)≤B*prob L q i):
   ((X^s*(box m n)^p).coeff i:ℝ)*
       (∑u∈range (D+1),(L.coeff u:ℝ)*q^u)≤
     B*(L.coeff i:ℝ)*
       (∑u∈range (D+1),((X^s*(box m n)^p).coeff u:ℝ)*q^u):=by
 rw[finite_point L D hL q,right_finite m n p s D hD q]
 apply point_comparison hq hl (right_point_pos m n p s hq)
 rw[prob_unshift _ hs hq]
 exact hm
end GW.Row
end
section
namespace GW.Cycle
open Finset
variable {K:Type*} [Field K] [CharZero K]
def series (w:ℕ→K) (n:ℕ):K:=
 if n=0 then 1 else
   (∑i:Fin n,w (n-i.val)*series w i.val)/(n:K)
termination_by n
decreasing_by exact i.isLt
lemma series_zero (w:ℕ→K):series w 0=1:=by
 rw[series,if_pos rfl]
lemma recursion (w:ℕ→K) (n:ℕ):
   (n:K)*series w n=∑i∈range n,w (n-i)*series w i:=by
 by_cases hn:n=0
 · subst n; simp
 have hp:(n:K)≠0:=Nat.cast_ne_zero.mpr hn
 rw[series,if_neg hn,mul_div_cancel₀ _ hp]
 exact Fin.sum_univ_eq_sum_range (fun i=>w (n-i)*series w i) n
def scale (q:K) (w:ℕ→K) (d:ℕ):=q^d*w d
def strip (y:K) (w:ℕ→K) (d:ℕ):=w d-y^d
lemma series_scale (q:K) (w:ℕ→K) (n:ℕ):
   series (scale q w) n=q^n*series w n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   by_cases hn:n=0
   · subst n; rw[series_zero,series_zero,pow_zero,one_mul]
   apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=K) |>.mpr hn)
   rw[recursion,mul_left_comm,recursion,Finset.mul_sum]
   apply sum_congr rfl
   intro i hi
   have hi':=mem_range.mp hi
   rw[ih i hi',scale,mul_mul_mul_comm,←pow_add,Nat.sub_add_cancel hi'.le]
lemma conv_strip (w f:ℕ→K) (y:K) (n:ℕ)
   (ih:∀i<n,series (strip y w) (i+1)=series w (i+1)-y*series w i):
   (∑i∈range (n+1),f (n+1-i)*series (strip y w) i)=
     (∑i∈range (n+1),f (n+1-i)*series w i) -
       y*(∑i∈range n,f (n-i)*series w i):=by
 rw[sum_range_succ',sum_range_succ' (fun i=>f (n+1-i)*series w i),series_zero,
   series_zero,add_sub_right_comm,Finset.mul_sum,←sum_sub_distrib]
 congr 1
 apply sum_congr rfl
 intro i hi
 rw[ih i (mem_range.mp hi),Nat.succ_sub_succ_eq_sub]
 ring
lemma conv_geom (w:ℕ→K) (y:K) (n:ℕ)
   (ih:∀i<n,series (strip y w) (i+1)=series w (i+1)-y*series w i):
   (∑i∈range (n+1),y^(n+1-i)*series (strip y w) i)=y*series w n:=by
 rw[conv_strip w (fun d=>y^d) y n ih,sum_range_succ]
 have h:(∑i∈range n,y^(n+1-i)*series w i)=
     y*(∑i∈range n,y^(n-i)*series w i):=by
   rw[Finset.mul_sum]
   apply sum_congr rfl
   intro i hi
   have hi':=mem_range.mp hi
   rw[show n+1-i=n-i+1 by omega,pow_succ',mul_assoc]
 rw[h,show n+1-n=1 by omega,pow_one]
 ring
lemma series_strip (w:ℕ→K) (y:K) (n:ℕ):
   series (strip y w) (n+1)=series w (n+1)-y*series w n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   have hp:(↑(n+1):K)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
   apply mul_left_cancel₀ hp
   rw[recursion]
   simp only[strip,sub_mul,sum_sub_distrib]
   rw[conv_strip w w y n ih,conv_geom w y n ih,←recursion,←recursion,Nat.cast_add,
     Nat.cast_one]
   ring
lemma series_one (w:ℕ→K) (h:∀d,0<d→w d=1) (n:ℕ):
   series w n=1:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   by_cases hn:n=0
   · rw[hn,series_zero]
   have hp:(n:K)≠0:=Nat.cast_ne_zero.mpr hn
   apply mul_left_cancel₀ hp
   rw[recursion]
   calc
     _=∑_i∈range n,(1:K):=by
       apply sum_congr rfl
       intro i hi
       have hi':=mem_range.mp hi
       rw[h _ (by omega),ih i hi',one_mul]
     _=_:=by simp
def geom (q:K) (N d:ℕ):K:=∑i∈range (N+1),(q^d)^i
lemma geom_down (q:K) (N:ℕ):
   strip 1 (geom q (N+1))=scale q (geom q N):=by
 funext d
 unfold strip geom scale
 rw[sum_range_succ',one_pow,pow_zero,add_sub_cancel_right,Finset.mul_sum]
 exact sum_congr rfl fun i _=>pow_succ' (q^d) i
lemma series_geom_step (q:K) (m n:ℕ):
   series (geom q (n+1)) (m+1)=
     series (geom q (n+1)) m+q^(m+1)*series (geom q n) (m+1):=by
 have h:=series_strip (geom q (n+1)) 1 m
 rw[geom_down,series_scale,one_mul] at h
 linear_combination -h
lemma series_geom_zero (q:K) (m:ℕ):series (geom q 0) m=1:=
 series_one _ (fun d _=>by simp[geom]) _
end GW.Cycle
end
section
namespace GW.Cycle
open Finset
lemma series_nonneg {w:ℕ→ℝ} (h:∀d,0<d→0≤w d) (n:ℕ):
   0≤series w n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   by_cases hn:n=0
   · rw[hn,series_zero]; exact zero_le_one
   have hn':0<n:=Nat.pos_of_ne_zero hn
   apply nonneg_of_mul_nonneg_right _ (show 0<(n:ℝ) by positivity)
   rw[recursion]
   apply sum_nonneg
   intro i hi
   have hi':=mem_range.mp hi
   exact mul_nonneg (h _ (by omega)) (ih i hi')
lemma series_mono {w u:ℕ→ℝ}
   (hw:∀d,0<d→0≤w d) (h:∀d,0<d→w d≤u d)
   (n:ℕ):series w n≤series u n:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   by_cases hn:n=0
   · rw[hn,series_zero,series_zero]
   have hn':0<n:=Nat.pos_of_ne_zero hn
   apply (mul_le_mul_iff_right₀ (show 0<(n:ℝ) by positivity)).mp
   rw[recursion,recursion]
   apply sum_le_sum
   intro i hi
   have hi':=mem_range.mp hi
   have hd:0<n-i:=by omega
   exact mul_le_mul (h _ hd) (ih _ hi') (series_nonneg hw _) ((hw _ hd).trans (h _ hd))
lemma first_diff (w:ℕ→ℝ) (C:ℝ)
   (h:∀d,0<d→1≤w d) (hb:∀d,0<d→w d≤C) (m:ℕ):
   (↑(m+1):ℝ)*series w (m+1)≤((m:ℝ)+C)*series w m:=by
 have hpos (d:ℕ) (hd:0<d):0≤strip 1 w d:=by
   rw[strip,one_pow]; exact sub_nonneg.mpr (h d hd)
 have hs:∑i∈range (m+1),series (strip 1 w) i=series w m:=by
   simpa only[one_pow,one_mul] using conv_geom w 1 m (fun i _=>series_strip w 1 i)
 have hf:=conv_strip w w 1 m (fun i _=>series_strip w 1 i)
 rw[←recursion,←recursion,one_mul] at hf
 have hc:(∑i∈range (m+1),w (m+1-i)*series (strip 1 w) i)≤C*series w m:=by
   rw[←hs,Finset.mul_sum]
   apply sum_le_sum
   intro i hi
   have hi':=mem_range.mp hi
   exact mulR (hb _ (by omega)) (series_nonneg hpos i)
 linarith only[hf,hc]
def mark (q:ℝ) (N:ℕ) (v:ℝ) (d:ℕ):ℝ:=
 if d=1 then v*geom q N 1 else geom q N d
lemma mark_one (q:ℝ) (N:ℕ):mark q N 1=geom q N:=by
 funext d
 by_cases hd:d=1<;>simp[mark,hd]
lemma geom_ge_one {q:ℝ} (hq:0≤q) (N d:ℕ):1≤geom q N d:=by
 unfold geom
 rw[sum_range_succ',pow_zero]
 exact le_add_of_nonneg_left (sum_nonneg fun i _=>by positivity)
lemma mark_ge_one {q:ℝ} {N:ℕ} {v:ℝ}
   (hq:0≤q) (hv:1≤v*geom q N 1) (d:ℕ) (_hd:0<d):1≤mark q N v d:=by
 unfold mark
 split_ifs
 · exact hv
 · exact geom_ge_one hq _ _
lemma mark_small {q:ℝ} {N:ℕ} {v:ℝ} (hq:0≤q) (hv:v≤1) (d:ℕ):
   mark q N v d≤geom q N d:=by
 by_cases hd:d=1
 · subst d
   simpa only[mark,if_true,one_mul] using
     mulR hv (zero_le_one.trans (geom_ge_one hq N 1))
 · simp[mark,hd]
lemma geom_eq (q:ℝ) (N d:ℕ):
   (1-q^d)*geom q N d=1-(q^(N+1))^d:=by
 have h:=sum_range_succ (fun i=>(q^d)^i) (N+1)
 rw[sum_range_succ' _ (N+1),pow_zero] at h
 have hm:∑i∈range (N+1),(q^d)^(i+1)=q^d*geom q N d:=by
   unfold geom
   rw[Finset.mul_sum]
   exact sum_congr rfl fun i _=>pow_succ' (q^d) i
 rw[hm] at h
 change q^d*geom q N d+1=geom q N d+(q^d)^(N+1) at h
 rw[←pow_mul,Nat.mul_comm,pow_mul]
 linarith only[h]
lemma strip_mark {q:ℝ} {N:ℕ} {v:ℝ}
   (hq:0≤q) (hq':q≤1) (hv:v≤1) (d:ℕ):
   strip 1 (mark q N v) d≤strip (q^(N+1)) (scale q (mark q N v)) d:=by
 have h:=mulL (mark_small (N:=N) hq hv d)
   (sub_nonneg.mpr (pow_le_one₀ hq hq' (n:=d)))
 rw[geom_eq] at h
 rw[strip,strip,scale,one_pow]
 linarith only[h]
lemma ratio_mul (q v:ℝ) (N m:ℕ) (hq:0≤q) (hq':q≤1)
   (hv:1≤v*geom q N 1) (hv':v≤1):
   (1-q^(m+1))*series (mark q N v) (m+1)≤
     (1-q^(N+(m+1)))*series (mark q N v) m:=by
 have hpos (d:ℕ) (hd:0<d):0≤strip 1 (mark q N v) d:=by
   rw[strip,one_pow]; exact sub_nonneg.mpr (mark_ge_one hq hv d hd)
 have h:=series_mono hpos (fun d _=>strip_mark hq hq' hv' d) (m+1)
 rw[series_strip,series_strip,series_scale,series_scale,one_mul] at h
 rw[show N+(m+1)=N+1+m by omega,pow_add q (N+1) m]
 linarith only[h]
def fraction (q:ℝ) (N m:ℕ):ℝ:=
 if q=1 then (m:ℝ)/(N+m:ℕ) else (1-q^m)/(1-q^(N+m))
lemma ratio_fraction (q v:ℝ) (N m:ℕ) (hq:0≤q) (hq':q≤1)
   (hv:1≤v*geom q N 1) (hv':v≤1):
   fraction q N (m+1)*series (mark q N v) (m+1)≤series (mark q N v) m:=by
 unfold fraction
 split_ifs with he
 · subst q
   have hb (d:ℕ) (_:0<d):mark 1 N v d≤(N:ℝ)+1:=by
     exact (mark_small (by norm_num) hv' d).trans (by simp[geom])
   have h:=first_diff _ _ (mark_ge_one hq hv) hb m
   rw[div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
   push_cast at h ⊢
   linarith only[h]
 · have hn:0<1-q^(N+(m+1)):=sub_pos.mpr
     (pow_lt_one₀ hq (lt_of_le_of_ne hq' he) (by omega))
   rw[div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm _ (1-q^(N+(m+1)))]
   exact ratio_mul q v N m hq hq' hv hv'
end GW.Cycle
end
section
namespace GW.Cycle
open Finset
inductive PosPoly:(ℝ→ℝ)→Prop
 | term (c:ℝ) (n:ℕ) (hc:0≤c):PosPoly (fun x=>c*x^n)
 | add {f g:ℝ→ℝ} (hf:PosPoly f) (hg:PosPoly g):PosPoly (fun x=>f x+g x)
lemma PosPoly.const (c:ℝ) (h:0≤c):PosPoly (fun _=>c):=by
 simpa using PosPoly.term c 0 h
lemma PosPoly.term_mul (c:ℝ) (n:ℕ) (hc:0≤c) {g:ℝ→ℝ} (hg:PosPoly g):
   PosPoly (fun x=>c*x^n*g x):=by
 induction hg with
 | term d m hd=>
   simp_rw [mul_mul_mul_comm c _ d,←pow_add]
   exact PosPoly.term (c*d) _ (mul_nonneg hc hd)
 | add _ _ ih ik=>
   simp_rw [mul_add]
   exact ih.add ik
lemma PosPoly.mul {f g:ℝ→ℝ} (hf:PosPoly f) (hg:PosPoly g):
   PosPoly (fun x=>f x*g x):=by
 induction hf with
 | term c n hc=>exact PosPoly.term_mul c n hc hg
 | add _ _ ih ik=>
   simp_rw [add_mul]
   exact ih.add ik
lemma PosPoly.pow {f:ℝ→ℝ} (hf:PosPoly f) (p:ℕ):
   PosPoly (fun x=>(f x)^p):=by
 induction p with
 | zero=>simp only[pow_zero]; exact PosPoly.const 1 zero_le_one
 | succ p ih=>simp_rw [pow_succ]; exact ih.mul hf
lemma PosPoly.sum {α:Type*} (s:Finset α) (f:α→ℝ→ℝ)
   (h:∀i∈s,PosPoly (f i)):PosPoly (fun x=>∑i∈s,f i x):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp only[sum_empty]; exact PosPoly.const 0 le_rfl
 | @insert i s hi ih=>
   simp only[sum_insert hi]
   exact (h i (mem_insert_self _ _)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))
lemma PosPoly.split {f:ℝ→ℝ} (hf:PosPoly f) (u v w:ℝ)
   (hu:0≤u) (huv:u≤v) (hw:0≤w) (hw':w≤1):
   w*v^2*f u≤w*u^2*f v+v^2*f (w*u):=by
 have hv:=hu.trans huv
 induction hf with
 | term c n hc=>
   cases n with
   | zero=>
     simp only[pow_zero,mul_one]
     apply le_add_of_nonneg_of_le (by positivity)
     rw[mul_assoc]
     exact mul_le_of_le_one_left (by positivity) hw'
   | succ n=>
     cases n with
     | zero=>
       apply le_add_of_nonneg_of_le (by positivity)
       exact le_of_eq (by ring)
     | succ n=>
       apply le_add_of_le_of_nonneg _ (by positivity)
       calc
         _=w*c*(v^2*u^2)*u^n:=by ring
         _≤w*c*(v^2*u^2)*v^n:=by gcongr
         _=_:=by ring
 | add hf hg ih ik=>linarith only[ih,ik]
def tag (w:ℕ→ℝ) (x:ℝ) (d:ℕ):=if d=1 then x*w d else w d
lemma tag_poly (w:ℕ→ℝ) (hw:∀d,0<d→0≤w d) (d:ℕ) (hd:0<d):
   PosPoly (fun x=>tag w x d):=by
 by_cases he:d=1
 · simp only[tag,if_pos he,mul_comm _ (w d)]
   simpa only[pow_one] using PosPoly.term (w d) 1 (hw d hd)
 · simp only[tag,if_neg he]; exact PosPoly.const _ (hw d hd)
lemma series_poly (w:ℕ→ℝ) (hw:∀d,0<d→0≤w d) (n:ℕ):
   PosPoly (fun x=>series (tag w x) n):=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   by_cases hn:n=0
   · subst n
     simp only[series_zero]
     exact PosPoly.const 1 zero_le_one
   have he:(fun x=>series (tag w x) n)=
       fun x=>(n:ℝ)⁻¹*(∑i∈range n,tag w x (n-i)*series (tag w x) i):=by
     funext x
     rw[←recursion,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hn)]
   rw[he]
   apply (PosPoly.const _ (by positivity)).mul
   apply PosPoly.sum (range n) (fun i x=>tag w x (n-i)*series (tag w x) i)
   intro i hi
   have hi':=mem_range.mp hi
   exact (tag_poly w hw _ (by omega)).mul (ih i hi')
lemma series_split (a:ℕ→ℝ) (ha:∀d,0<d→0≤a d) (m p:ℕ)
   (u v w:ℝ) (hu:0≤u) (huv:u≤v) (hw:0<w) (hw':w≤1) (hv:0<v):
   series (tag a u) m^p≤
     (u/v)^2*series (tag a v) m^p+(1/w)*series (tag a (w*u)) m^p:=by
 have h:=((series_poly a ha m).pow p).split u v w hu huv hw.le hw'
 apply (mul_le_mul_iff_right₀ (show 0<w*v^2 by positivity)).mp
 exact le_trans h (le_of_eq (by field_simp))
end GW.Cycle
end
section
namespace GW.Cycle
open Finset
lemma power_average (m p:ℕ) (hp:2≤p) (b u:ℕ→ℝ)
   (hb:∀i∈range m,0≤b i) (hb':∑i∈range m,b i=1)
   (hu:∀i∈range m,0≤u i) (hu':∀i∈range m,u i≤1):
   (∑i∈range m,b i*u i)^p≤∑i∈range m,b i*(u i)^2:=by
 let x:=∑i∈range m,b i*u i
 have hx:0≤x:=sum_nonneg fun i hi=>mul_nonneg (hb i hi) (hu i hi)
 have hx':x≤1:=calc
   _≤∑i∈range m,b i:=sum_le_sum fun i hi=>
     mul_le_of_le_one_right (hb i hi) (hu' i hi)
   _=1:=hb'
 refine (pow_le_pow_of_le_one hx hx' hp).trans ?_
 have h:0≤∑i∈range m,b i*(u i-x)^2:=
   sum_nonneg fun i hi=>mul_nonneg (hb i hi) (sq_nonneg _)
 have he:(∑i∈range m,b i*(u i-x)^2)=
     (∑i∈range m,b i*u i^2)-2*x*x+x^2:=by
   calc
     _=(∑i∈range m,b i*u i^2) -
         2*x*(∑i∈range m,b i*u i)+x^2*(∑i∈range m,b i):=by
       rw[Finset.mul_sum (range m) (fun i=>b i*u i) (2*x),
           Finset.mul_sum (range m) b (x^2),←sum_sub_distrib,←sum_add_distrib]
       apply sum_congr rfl
       intro i _
       ring
     _=_:=by rw[hb',mul_one]
 rw[he] at h
 linarith only[h]
lemma series_ge_one {w:ℕ→ℝ} (hw:∀d,0<d→1≤w d) (m:ℕ):
   1≤series w m:=by
 have h:=series_mono (w:=fun _=>(1:ℝ)) (fun _ _=>zero_le_one) hw m
 rwa[series_one _ (fun _ _=>rfl)] at h
lemma mixture (w:ℕ→ℝ) (m p:ℕ) (hm:0<m) (hp:2≤p)
   (hw:∀d,0<d→1≤w d):
   ∃b:ℕ→ℝ,(∀i∈range m,0≤b i)∧(∑i∈range m,b i=1)∧
   ∀u:ℕ→ℝ,(∀d,0<d→0≤u d)→(∀d,0<d→u d≤1)→
     series (fun d=>w d*u d) m^p≤
       series w m^p*∑i∈range m,b i*(u (m-i))^2:=by
 let b:=fun i=>w (m-i)*series w i/((m:ℝ)*series w m)
 have hw' (d:ℕ) (hd:0<d):0≤w d:=zero_le_one.trans (hw d hd)
 have hs (i:ℕ):0≤series w i:=series_nonneg hw' i
 have hS:0<series w m:=zero_lt_one.trans_le (series_ge_one hw m)
 have hm':0<(m:ℝ):=by positivity
 have hb (i:ℕ) (hi:i∈range m):0≤b i:=
   div_nonneg (mul_nonneg (hw' _ (Nat.sub_pos_of_lt (mem_range.mp hi))) (hs i))
     (mul_nonneg hm'.le hS.le)
 have hb':∑i∈range m,b i=1:=by
   unfold b
   rw[←Finset.sum_div,←recursion,div_self (mul_pos hm' hS).ne']
 refine ⟨b,hb,hb',?_⟩
 intro u hu hu'
 have hwu (d:ℕ) (hd:0<d):0≤w d*u d:=mul_nonneg (hw' d hd) (hu d hd)
 have hwu' (d:ℕ) (hd:0<d):w d*u d≤w d:=
   mul_le_of_le_one_right (hw' d hd) (hu' d hd)
 have h:series (fun d=>w d*u d) m≤
     series w m*∑i∈range m,b i*u (m-i):=by
   apply (mul_le_mul_iff_right₀ hm').mp
   rw[recursion,←mul_assoc,Finset.mul_sum]
   apply sum_le_sum
   intro i hi
   have hd:=Nat.sub_pos_of_lt (mem_range.mp hi)
   calc
     _≤w (m-i)*u (m-i)*series w i:=
       mulL (series_mono hwu hwu' i) (hwu _ hd)
     _=_:=by
       unfold b
       rw[←mul_assoc,mul_div_cancel₀ _ (mul_pos hm' hS).ne']
       ring
 refine (pow_le_pow_left₀ (series_nonneg hwu m) h p).trans ?_
 rw[mul_pow]
 exact mulL
   (power_average m p hp b (fun i=>u (m-i)) hb hb'
     (fun i hi=>hu _ (Nat.sub_pos_of_lt (mem_range.mp hi)))
     (fun i hi=>hu' _ (Nat.sub_pos_of_lt (mem_range.mp hi)))) (by positivity)
end GW.Cycle
end
section
namespace GW.Cycle
open Finset Real Set
def stepD (q:ℝ) (N d:ℕ):ℝ:=if d=1 then geom q N 1 else 0
lemma mark_deriv (q v:ℝ) (N d:ℕ):
   HasDerivAt (fun x=>mark q N x d) (stepD q N d) v:=by
 by_cases h:d=1
 · simpa [mark,stepD,h] using (hasDerivAt_id' v).mul_const (geom q N 1)
 · simpa [mark,stepD,h] using hasDerivAt_const v (geom q N d)
def seriesD (q:ℝ) (N:ℕ) (x:ℝ):ℕ→ℝ
 | 0=>0
 | n+1=>geom q N 1*series (mark q N x) n
lemma seriesD_sum (q v:ℝ) (N m:ℕ):
   (∑i∈range (m+1),(stepD q N (m+1-i)*series (mark q N v) i+
     mark q N v (m+1-i)*seriesD q N v i))=
     (↑(m+1):ℝ)*seriesD q N v (m+1):=by
 have h₁:(∑i∈range (m+1),stepD q N (m+1-i)*series (mark q N v) i)=
     geom q N 1*series (mark q N v) m:=by
   rw[sum_eq_single m]
   · simp[stepD]
   · intro i hi hne
     have hi':=mem_range.mp hi
     rw[stepD,if_neg (by omega),zero_mul]
   · intro hm
     exact False.elim (hm (mem_range.mpr (Nat.lt_succ_self m)))
 have h₂:(∑i∈range (m+1),mark q N v (m+1-i)*seriesD q N v i)=
     geom q N 1*((m:ℝ)*series (mark q N v) m):=by
   rw[sum_range_succ',seriesD,mul_zero,add_zero,recursion,Finset.mul_sum]
   apply sum_congr rfl
   intro i _
   rw[seriesD,Nat.succ_sub_succ_eq_sub,mul_left_comm]
 rw[sum_add_distrib,h₁,h₂,seriesD,Nat.cast_add,Nat.cast_one]
 ring
lemma series_deriv (q v:ℝ) (N n:ℕ):
   HasDerivAt (fun x=>series (mark q N x) n) (seriesD q N v n) v:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   cases n with
   | zero=>simpa only[series_zero,seriesD] using hasDerivAt_const v (1:ℝ)
   | succ m=>
     have hp:(↑(m+1):ℝ)≠0:=by positivity
     have h:=HasDerivAt.fun_sum (u:=range (m+1))
       (fun i hi=>(mark_deriv q v N (m+1-i)).mul (ih i (mem_range.mp hi)))
     rw[seriesD_sum] at h
     have hd:=h.div_const (↑(m+1):ℝ)
     rw[mul_div_cancel_left₀ _ hp] at hd
     have he:(fun x=>series (mark q N x) (m+1))=
         fun x=>(∑i∈range (m+1),mark q N x (m+1-i)*series (mark q N x) i)/
           (↑(m+1):ℝ):=by
       funext x
       rw[←recursion,mul_div_cancel_left₀ _ hp]
     rw[he]
     exact hd
lemma exp_comparison (f f':ℝ→ℝ) (v c:ℝ) (hv:v≤1)
   (hd:∀x∈Icc v 1,HasDerivAt f (f' x) x) (hc:∀x∈Icc v 1,c*f x≤f' x):
   f v≤f 1*exp (-(1-v)*c):=by
 let g:=fun x=>f x*exp (-(x-v)*c)
 let g':=fun x=>(f' x-c*f x)*exp (-(x-v)*c)
 have hg (x:ℝ) (hx:x∈Icc v 1):HasDerivAt g (g' x) x:=by
   have he:=(((hasDerivAt_id' x).sub_const v).neg.mul_const c).exp
   unfold g g'
   rw[show (f' x-c*f x)*exp (-(x-v)*c)=
     f' x*exp (-(x-v)*c)+f x*(exp (-(x-v)*c)*(-1*c)) by ring]
   exact (hd x hx).mul he
 have hm:MonotoneOn g (Icc v 1):=
   monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc v 1)
     (fun x hx=>(hg x hx).continuousAt.continuousWithinAt)
     (fun x hx=>(hg x (interior_subset hx)).hasDerivWithinAt)
     (fun x hx=>mul_nonneg (sub_nonneg.mpr (hc x (interior_subset hx))) (exp_pos _).le)
 simpa [g] using hm (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
def intensity (q:ℝ) (N m:ℕ):ℝ:=geom q N 1*fraction q N m
lemma marked_bound (q v:ℝ) (N m:ℕ) (hq:0≤q) (hq':q≤1)
   (hv:1≤v*geom q N 1) (hv':v≤1) (hm:0<m):
   series (mark q N v) m≤series (geom q N) m*exp (-(1-v)*intensity q N m):=by
 cases m with
 | zero=>omega
 | succ m=>
   rw[←mark_one q N]
   apply exp_comparison (fun x=>series (mark q N x) (m+1)) (fun x=>seriesD q N x (m+1))
     v _ hv' (fun x _=>series_deriv q x N (m+1))
   intro x hx
   have hs:=zero_le_one.trans (geom_ge_one hq N 1)
   have hx':=hv.trans (mulR hx.1 hs)
   rw[intensity,mul_assoc,seriesD]
   exact mulL (ratio_fraction q x N m hq hq' hx' hx.2) hs
lemma marked_power (q v:ℝ) (N m p:ℕ) (hq:0≤q) (hq':q≤1)
   (hv:1≤v*geom q N 1) (hv':v≤1) (hm:0<m):
   series (mark q N v) m^p≤series (geom q N) m^p*
     exp (-(1-v)*((p:ℝ)*intensity q N m)):=by
 have h:=series_nonneg (fun d hd=>zero_le_one.trans (mark_ge_one hq hv d hd)) m
 have hb:=pow_le_pow_left₀ h (marked_bound q v N m hq hq' hv hv' hm) p
 rw[mul_pow,←exp_nat_mul,mul_left_comm (p:ℝ)] at hb
 exact hb
end GW.Cycle
end
section
namespace GW.Cycle
open Finset Real
def active (q:ℝ) (N:ℕ) (u:ℕ→ℝ) (d:ℕ):ℝ:=geom q N d*u d
def major (q:ℝ) (N m:ℕ) (u:ℕ→ℝ):ℝ:=
 series (active q N u) m/series (geom q N) m
def decay (q:ℝ) (N m p:ℕ) (v:ℝ):ℝ:=
 exp (-(1-v)*((p:ℝ)*intensity q N m))
def rest (q:ℝ) (N:ℕ) (u:ℕ→ℝ) (d:ℕ):ℝ:=
 if d=1 then geom q N 1 else active q N u d
lemma row_pos {q:ℝ} (hq:0≤q) (N m:ℕ):0<series (geom q N) m:=
 zero_lt_one.trans_le (series_ge_one (fun d _=>geom_ge_one hq N d) m)
lemma active_nonneg {q:ℝ} {u:ℕ→ℝ} (hq:0≤q) (hu:∀d,0<d→0≤u d)
   (N d:ℕ) (hd:0<d):0≤active q N u d:=
 mul_nonneg (zero_le_one.trans (geom_ge_one hq _ _)) (hu d hd)
lemma rest_nonneg {q:ℝ} {u:ℕ→ℝ} (hq:0≤q) (hu:∀d,0<d→0≤u d)
   (N d:ℕ) (hd:0<d):0≤rest q N u d:=by
 unfold rest
 split_ifs
 · exact zero_le_one.trans (geom_ge_one hq _ _)
 · exact active_nonneg hq hu _ _ hd
lemma tag_rest (q w:ℝ) (N:ℕ) (u:ℕ→ℝ):
   tag (rest q N u) (w*u 1)=fun d=>mark q N w d*u d:=by
 funext d
 by_cases hd:d=1
 · subst d; simp only[tag,rest,mark,if_true]; ring
 · simp[tag,rest,active,mark,hd]
lemma tag_normal (q:ℝ) (N:ℕ) (u:ℕ→ℝ):
   tag (rest q N u) (u 1)=active q N u:=by
 have h:=tag_rest q 1 N u
 rw[one_mul,mark_one] at h
 exact h
lemma power_control (q v:ℝ) (N m p:ℕ) (u:ℕ→ℝ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hv:1≤v*geom q N 1) (hv':v≤1)
   (hu:∀d,0<d→0≤u d) (hu':∀d,0<d→u d≤1) (huv:u 1≤v):
   series (active q N u) m^p≤series (geom q N) m^p*decay q N m p v:=by
 have h (d:ℕ) (hd:0<d):active q N u d≤mark q N v d:=by
   by_cases he:d=1
   · subst d
     rw[active,mark,if_pos rfl,mul_comm v]
     exact mulL huv (zero_le_one.trans (geom_ge_one hq _ _))
   · rw[active,mark,if_neg he]
     exact mul_le_of_le_one_right (zero_le_one.trans (geom_ge_one hq _ _)) (hu' d hd)
 exact (pow_le_pow_left₀ (series_nonneg (active_nonneg hq hu N) _)
   (series_mono (active_nonneg hq hu N) h m) p).trans (marked_power q v N m p hq hq' hv hv' hm)
lemma major_bound (q v:ℝ) (N m p:ℕ) (u:ℕ→ℝ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hv:1≤v*geom q N 1) (hv':v≤1)
   (hu:∀d,0<d→0≤u d) (hu':∀d,0<d→u d≤1) (huv:u 1≤v):
   major q N m u^p≤decay q N m p v:=by
 unfold major
 rw[div_pow,div_le_iff₀ (pow_pos (row_pos hq N m) p),mul_comm]
 exact power_control q v N m p u hq hq' hm hv hv' hu hu' huv
lemma rare_arc (q v w:ℝ) (N m p:ℕ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hp:2≤p)
   (hv0:0<v) (hv:1≤v*geom q N 1) (hv':v≤1)
   (hw0:0<w) (hw:1≤w*geom q N 1) (hw':w≤1):
   ∃b:ℕ→ℝ,(∀i∈range m,0≤b i)∧(∑i∈range m,b i=1)∧
   ∀u:ℕ→ℝ,(∀d,0<d→0≤u d)→(∀d,0<d→u d≤1)→u 1≤v→
     major q N m u^p≤
       (u 1/v)^2*decay q N m p v+
       (1/w)*decay q N m p w*∑i∈range m,b i*(u (m-i))^2:=by
 obtain ⟨b,hb,hb',havg⟩:=mixture _ m p hm hp (mark_ge_one hq hw)
 refine ⟨b,hb,hb',?_⟩
 intro u hu hu' huv
 have h₁:=series_split _ (rest_nonneg hq hu N) m p (u 1) v w (hu 1 one_pos) huv hw0 hw' hv0
 rw[tag_normal,tag_rest] at h₁
 have h₂:series (tag (rest q N u) v) m^p≤series (geom q N) m^p*decay q N m p v:=by
   let u':=fun d=> if d=1 then v else u d
   have he:tag (rest q N u) v=active q N u':=by
     funext d
     by_cases he:d=1
     · subst d; simp[tag,active,rest,u',mul_comm]
     · simp[tag,active,rest,u',he]
   rw[he]
   apply power_control q v N m p u' hq hq' hm hv hv'
   · intro d hd; dsimp [u']; split_ifs; exact hv0.le; exact hu d hd
   · intro d hd; dsimp [u']; split_ifs; exact hv'; exact hu' d hd
   · simp[u']
 have h₃:=(havg u hu hu').trans
   (mulR (marked_power q w N m p hq hq' hw hw' hm)
     (sum_nonneg fun i hi=>mul_nonneg (hb i hi) (sq_nonneg (u (m-i)))))
 unfold major
 rw[div_pow,div_le_iff₀ (pow_pos (row_pos hq N m) p)]
 refine h₁.trans ((add_le_add (mulL h₂ (sq_nonneg _))
   (mulL h₃ (one_div_nonneg.mpr hw0.le))).trans ?_)
 unfold decay
 exact le_of_eq (by ring)
end GW.Cycle
end
section
namespace GW.Cycle
open Finset Real
def rot (x:ℝ):ℂ:=Complex.exp (x*Complex.I)
def spin (q x:ℝ):ℂ:=q*rot x
def atom (q:ℝ) (N:ℕ) (θ:ℝ) (d:ℕ):ℝ:=
 ‖geom (spin q θ) N d‖/geom q N d
def wave (q:ℝ) (N m:ℕ) (θ:ℝ):ℂ:=
 series (geom (spin q θ) N) m/Complex.ofReal (series (geom q N) m)
lemma norm_rot (x:ℝ):‖rot x‖=1:=Complex.norm_exp_ofReal_mul_I x
lemma norm_spin {q:ℝ} (hq:0≤q) (x:ℝ):‖spin q x‖=q:=by
 rw[spin,norm_mul,norm_rot,Complex.norm_of_nonneg hq,mul_one]
lemma norm_series (w:ℕ→ℂ) (m:ℕ):
   ‖series w m‖≤series (fun d=>‖w d‖) m:=by
 induction m using Nat.strong_induction_on with
 | h m ih=>
   by_cases hm:m=0
   · subst m; rw[series_zero,series_zero,norm_one]
   have hm':0<m:=Nat.pos_of_ne_zero hm
   apply (mul_le_mul_iff_right₀ (show 0<(m:ℝ) by positivity)).mp
   rw[recursion,←Complex.norm_natCast,←norm_mul,recursion]
   exact (norm_sum_le _ _).trans (sum_le_sum (fun i hi=>by
     rw[norm_mul]
     exact mulL (ih i (mem_range.mp hi)) (norm_nonneg _)))
lemma atom_nonneg {q:ℝ} (hq:0≤q) (N:ℕ) (θ:ℝ) (d:ℕ):0≤atom q N θ d:=
 div_nonneg (norm_nonneg _) (zero_le_one.trans (geom_ge_one hq _ _))
lemma atom_one {q:ℝ} (hq:0≤q) (N:ℕ) (θ:ℝ) (d:ℕ):atom q N θ d≤1:=by
 rw[atom,div_le_iff₀ (zero_lt_one.trans_le (geom_ge_one hq N d)),one_mul,geom,geom]
 refine (norm_sum_le _ _).trans (sum_le_sum ?_)
 intro i _
 rw[norm_pow,norm_pow,norm_spin hq]
lemma norm_wave_le {q:ℝ} (hq:0≤q) (N m:ℕ) (θ:ℝ):
   ‖wave q N m θ‖≤major q N m (atom q N θ):=by
 have he:active q N (atom q N θ)=fun d=>‖geom (spin q θ) N d‖:=by
   funext d
   rw[active,atom,mul_div_cancel₀ _ (zero_lt_one.trans_le (geom_ge_one hq N d)).ne']
 rw[wave,norm_div,Complex.norm_of_nonneg (row_pos hq N m).le,major,he]
 exact div_le_div_of_nonneg_right (norm_series _ _) (row_pos hq N m).le
lemma wave_decay (q v:ℝ) (N m p:ℕ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hv:1≤v*geom q N 1) (hv':v≤1)
   (θ:ℝ) (hθ:atom q N θ 1≤v):‖wave q N m θ‖^p≤decay q N m p v:=
 (pow_le_pow_left₀ (norm_nonneg _) (norm_wave_le hq N m θ) p).trans
   (major_bound q v N m p _ hq hq' hm hv hv'
     (fun d _=>atom_nonneg hq N θ d) (fun d _=>atom_one hq N θ d) hθ)
lemma wave_rare (q v w:ℝ) (N m p:ℕ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hp:2≤p)
   (hv0:0<v) (hv:1≤v*geom q N 1) (hv':v≤1)
   (hw0:0<w) (hw:1≤w*geom q N 1) (hw':w≤1):
   ∃b:ℕ→ℝ,(∀i∈range m,0≤b i)∧(∑i∈range m,b i=1)∧
   ∀θ:ℝ,atom q N θ 1≤v→
     ‖wave q N m θ‖^p≤
       (atom q N θ 1/v)^2*decay q N m p v+
       (1/w)*decay q N m p w*∑i∈range m,b i*(atom q N θ (m-i))^2:=by
 obtain ⟨b,hb,hb',h⟩:=rare_arc q v w N m p hq hq' hm hp hv0 hv hv' hw0 hw hw'
 exact ⟨b,hb,hb',fun θ hθ=>(pow_le_pow_left₀ (norm_nonneg _) (norm_wave_le hq N m θ) p).trans
   (h _ (fun d _=>atom_nonneg hq N θ d) (fun d _=>atom_one hq N θ d) hθ)⟩
end GW.Cycle
end
section
namespace GW.Trig
open Real Set Finset
lemma dcos (x:ℝ):HasDerivAt Real.cos (-Real.sin x) x:=by
 have h:=((hasDerivAt_id' (x:ℂ)).mul_const Complex.I).cexp.real_of_complex
 simpa only[Complex.exp_ofReal_mul_I_re,one_mul,Complex.mul_I_re,
   Complex.exp_ofReal_mul_I_im] using h
lemma dsin (x:ℝ):HasDerivAt Real.sin (Real.cos x) x:=by
 have h:=(((hasDerivAt_id' (x:ℂ)).mul_const Complex.I).cexp.mul_const
   (-Complex.I)).real_of_complex
 simpa only[Complex.exp_ofReal_mul_I_re,one_mul,mul_neg,Complex.neg_re,
   Complex.mul_I_re,Complex.mul_I_im,neg_neg,Complex.exp_ofReal_mul_I_im] using h
lemma from_zero (f f':ℝ→ℝ) (h0:0≤f 0)
   (hd:∀x,HasDerivAt f (f' x) x) (hn:∀x,0≤x→0≤f' x)
   (x:ℝ) (hx:0≤x):0≤f x:=by
 have h:MonotoneOn f (Ici 0):=
   monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
     (fun y _=>(hd y).continuousAt.continuousWithinAt)
     (fun y _=>(hd y).hasDerivWithinAt)
     (fun y hy=>hn y (interior_subset hy))
 exact h0.trans (h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)
def mon (r:ℕ) (x:ℝ):ℝ:=x^r/r.factorial
lemma dmon (r:ℕ) (x:ℝ):HasDerivAt (mon (r+1)) (mon r x) x:=by
 have hr:=Nat.factorial_pos r
 unfold mon
 convert! (hasDerivAt_pow (r+1) x).div_const (↑(r+1).factorial:ℝ) using 1
 rw[Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
 field_simp
def cosine (n:ℕ) (x:ℝ):ℝ:=∑i∈range (n+1),(-1:ℝ)^i*mon (2*i) x
def sine (n:ℕ) (x:ℝ):ℝ:=∑i∈range (n+1),(-1:ℝ)^i*mon (2*i+1) x
lemma dsine (n:ℕ) (x:ℝ):HasDerivAt (sine n) (cosine n x) x:=by
 exact HasDerivAt.fun_sum (u:=range (n+1))
   (fun i _=>(dmon (2*i) x).const_mul ((-1:ℝ)^i))
lemma dcosine (n:ℕ) (x:ℝ):HasDerivAt (cosine (n+1)) (-sine n x) x:=by
 have h:=(HasDerivAt.fun_sum (u:=range (n+1))
   (fun i _=>(dmon (2*i+1) x).const_mul (-((-1:ℝ)^i)))).add_const 1
 have he:cosine (n+1)=fun t=>
     (∑i∈range (n+1),-((-1:ℝ)^i)*mon (2*i+1+1) t)+1:=by
   funext t
   rw[cosine,sum_range_succ']
   simp only[pow_succ,mul_neg_one,pow_zero,mul_zero,one_mul,Nat.mul_succ]
   rw[show mon 0 t=1 by simp[mon]]
 rw[he,sine,←Finset.sum_neg_distrib]
 simpa only[neg_mul] using h
lemma cosine_zero (n:ℕ):cosine n 0=1:=by
 rw[cosine,sum_range_succ']
 simp[mon,Nat.mul_succ,pow_add]
lemma sine_zero (n:ℕ):sine n 0=0:=by
 simp[sine,mon]
lemma estimate_sin (n:ℕ)
   (h:∀x,0≤x→0≤(-1:ℝ)^n*(cosine n x-cos x)):
   ∀x,0≤x→0≤(-1:ℝ)^n*(sine n x-sin x):=
 from_zero (fun x=>(-1:ℝ)^n*(sine n x-sin x))
   (fun x=>(-1:ℝ)^n*(cosine n x-cos x)) (by simp[sine_zero])
   (fun x=>((dsine n x).sub (dsin x)).const_mul _) h
lemma estimate_cos (n:ℕ):∀x,0≤x→0≤(-1:ℝ)^n*(cosine n x-cos x):=by
 induction n with
 | zero=>
   intro x _
   simpa [cosine,mon] using sub_nonneg.mpr (Real.cos_le_one x)
 | succ n ih=>
   have hs:=estimate_sin n ih
   apply from_zero (fun x=>(-1:ℝ)^(n+1)*(cosine (n+1) x-cos x))
     (fun x=>(-1:ℝ)^(n+1)*(-sine n x- -sin x))
   · simp[cosine_zero]
   · exact fun x=>((dcosine n x).sub (dcos x)).const_mul _
   intro x hx
   rw[pow_succ,mul_neg_one]
   linarith only[hs x hx]
lemma pi_bounds:(3.14159:ℝ)≤π∧π≤3.14160:=by
 have hl:=estimate_cos 7 (3.14159/2) (by norm_num)
 have hu:=estimate_cos 6 (3.14160/2) (by norm_num)
 norm_num[cosine,mon,Finset.sum_range_succ,Nat.factorial] at hl hu
 constructor
 · by_contra hn
   have ht:π/2<3.14159/2:=by linarith
   have hx:=Real.cos_neg_of_pi_div_two_lt_of_lt ht (by linarith[Real.two_le_pi])
   linarith only[hl,hx]
 · by_contra hn
   have ht:(3.14160:ℝ)/2<π/2:=by linarith
   have hx:=Real.cos_pos_of_mem_Ioo
     (show (3.14160:ℝ)/2∈Ioo (-(π/2)) (π/2) from ⟨by linarith[Real.pi_pos],ht⟩)
   linarith only[hu,hx]
end GW.Trig
end
section
namespace GW.Trig
open Real Finset
lemma sin_le {x:ℝ} (hx:0≤x):sin x≤x:=by
 have h:=estimate_sin 0 (estimate_cos 0) x hx
 simpa [sine,mon] using h
lemma sin_cubic {x:ℝ} (hx:0≤x):x-x^3/6≤sin x:=by
 have h:=estimate_sin 1 (estimate_cos 1) x hx
 norm_num[sine,mon,Finset.sum_range_succ,Nat.factorial] at h
 linarith only[h]
lemma cos_quadratic (x:ℝ):1-x^2/2≤cos x:=by
 have h:=estimate_cos 1 |x| (abs_nonneg x)
 norm_num[cosine,mon,Finset.sum_range_succ,Nat.factorial,Real.cos_abs,sq_abs] at h
 linarith only[h]
lemma short_sin (x:ℝ) (hx:0≤x) (h:x≤π/2):
   (x-sin x)*π≤x^2:=by
 have h1:=mulR (sin_cubic hx) Real.pi_pos.le
 have hπ:=pi_bounds.2
 have h2:x*π≤6:=by
   exact (mul_le_mul (show x≤3.14160/2 by linarith) hπ Real.pi_pos.le
     (by norm_num)).trans (by norm_num)
 linarith only[h1,mulL h2 (sq_nonneg x)]
lemma sin_error_pos (x:ℝ) (hx:0≤x):(x-sin x)*π≤x^2:=by
 rcases le_total x (π/2) with h|h
 · exact short_sin x hx h
 rcases le_total x π with he|he
 · have ht:=short_sin (π-x) (by linarith) (by linarith)
   rw[Real.sin_pi_sub] at ht
   linarith only[ht]
 · have ht:=sin_le (sub_nonneg.mpr he)
   rw[Real.sin_sub_pi] at ht
   linarith only[sq_nonneg (x-π),mulR ht Real.pi_pos.le]
lemma sin_error (x:ℝ):|sin x-x|≤x^2/π:=by
 rw[le_div_iff₀ Real.pi_pos]
 rcases le_total 0 x with h|h
 · rw[abs_of_nonpos (sub_nonpos.mpr (sin_le h)),neg_sub]
   exact sin_error_pos x h
 · have he:=neg_nonneg.mpr h
   have hi:=sin_le he
   have hs:=sin_error_pos (-x) he
   rw[Real.sin_neg] at hi hs
   rw[abs_of_nonneg (by linarith only[hi]:0≤sin x-x)]
   linarith only[hs]
lemma cos_twelve (x:ℝ):
   cos x≤1-x^2/2+x^4/24-x^6/720+x^8/40320-x^10/3628800+x^12/479001600:=by
 have h:=estimate_cos 6 |x| (abs_nonneg x)
 rw[Real.cos_abs] at h
 norm_num[cosine,mon,Finset.sum_range_succ,Nat.factorial] at h
 rcases le_total 0 x with hx|hx
 · rw[abs_of_nonneg hx] at h
   linarith only[h]
 · rw[abs_of_nonpos hx] at h
   linarith only[h]
lemma sinc_poly (x:ℝ) (hx:x≠0):
   1-x^2/12+x^4/360-x^6/20160+x^8/1814400-x^10/239500800≤
     (sin (x/2)/(x/2))^2:=by
 have h:cos x=1-2*(sin (x/2))^2:=by
   rw[←Real.cos_two_mul_eq_one_sub,mul_div_cancel₀ _ (by norm_num:(2:ℝ)≠0)]
 have he:=cos_twelve x
 rw[h] at he
 rw[div_pow,le_div_iff₀ (sq_pos_of_ne_zero (div_ne_zero hx (by norm_num)))]
 linarith only[he]
end GW.Trig
end
section
namespace GW.Fourier
open Finset Real
open scoped ComplexConjugate
def cis (x:ℝ):ℂ:=Complex.exp (x*Complex.I)
def sumWave (n d:ℕ) (a:ℕ→ℝ) (x:ℝ):ℂ:=
 ∑i∈range n,(a i:ℂ)*cis (↑(d*i)*x)
lemma norm_cis (x:ℝ):‖cis x‖=1:=Complex.norm_exp_ofReal_mul_I _
lemma re_cis (x:ℝ):(cis x).re=cos x:=Complex.exp_ofReal_mul_I_re _
lemma im_cis (x:ℝ):(cis x).im=sin x:=Complex.exp_ofReal_mul_I_im _
lemma mul_cis (x y:ℝ):cis x*cis y=cis (x+y):=by
 simp only[cis,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma cis_pow (x:ℝ) (n:ℕ):cis x^n=cis (n*x):=by
 rw[cis,cis,←Complex.exp_nat_mul]
 push_cast
 rw[mul_assoc]
lemma conj_cis (x:ℝ):conj (cis x)=cis (-x):=by
 apply Complex.ext<;>simp[re_cis,im_cis]
def primitiveCos (u x:ℝ):ℝ:=if u=0 then x else sin (u*x)/u
lemma primitiveCos_deriv (u x:ℝ):
   HasDerivAt (primitiveCos u) (cos (u*x)) x:=by
 unfold primitiveCos
 by_cases hu:u=0
 · subst u
   simpa [primitiveCos] using hasDerivAt_id' x
 · have h:=((Trig.dsin (u*x)).comp x ((hasDerivAt_id' x).const_mul u)).div_const u
   simpa [primitiveCos,hu,Function.comp_def] using h
lemma primitiveCos_zero (u:ℝ):primitiveCos u 0=0:=by simp[primitiveCos]
lemma primitiveCos_pi (k l:ℕ):
   primitiveCos ((k:ℝ)-l) π=if k=l then π else 0:=by
 have h:sin (((k:ℝ)-l)*π)=0:=by
   rw[sub_mul,Real.sin_sub,Real.sin_nat_mul_pi,Real.sin_nat_mul_pi]
   ring
 by_cases he:k=l
 · subst k; simp[primitiveCos]
 · rw[primitiveCos,if_neg (sub_ne_zero.mpr (Nat.cast_injective.ne he)),if_neg he,h,zero_div]
def primitive (n d:ℕ) (a:ℕ→ℝ) (j:ℕ) (x:ℝ):ℝ:=
 ∑i∈range n,a i*primitiveCos ((↑(d*i):ℝ)-↑(d*j)) x
lemma primitive_deriv (n d:ℕ) (a:ℕ→ℝ) (j:ℕ) (x:ℝ):
   HasDerivAt (primitive n d a j) (sumWave n d a x*cis (-(↑(d*j):ℝ)*x)).re x:=by
 have he:(sumWave n d a x*cis (-(↑(d*j):ℝ)*x)).re=
     ∑i∈range n,a i*cos (((↑(d*i):ℝ)-↑(d*j))*x):=by
   rw[sumWave,Finset.sum_mul,Complex.re_sum]
   refine sum_congr rfl ?_
   intro i _
   rw[mul_assoc,mul_cis,Complex.re_ofReal_mul,re_cis,sub_mul,neg_mul,sub_eq_add_neg]
 rw[he]
 exact HasDerivAt.fun_sum (u:=range n)
   (fun i _=>(primitiveCos_deriv ((↑(d*i):ℝ)-↑(d*j)) x).const_mul (a i))
lemma primitive_zero (n d:ℕ) (a:ℕ→ℝ) (j:ℕ):
   primitive n d a j 0=0:=by simp[primitive,primitiveCos_zero]
lemma primitive_pi (n d:ℕ) (a:ℕ→ℝ) (j:ℕ) (hd:0<d) (hj:j<n):
   primitive n d a j π=a j*π:=by
 rw[primitive,sum_eq_single j]
 · rw[primitiveCos_pi,if_pos rfl]
 · intro i _ hij
   rw[primitiveCos_pi,if_neg (fun h=>hij (Nat.eq_of_mul_eq_mul_left hd h)),mul_zero]
 · intro hn; exact False.elim (hn (mem_range.mpr hj))
def energy (n d:ℕ) (a:ℕ→ℝ) (x:ℝ):ℝ:=
 ∑j∈range n,a j*primitive n d a j x
lemma energy_deriv (n d:ℕ) (a:ℕ→ℝ) (x:ℝ):
   HasDerivAt (energy n d a) (‖sumWave n d a x‖^2) x:=by
 let y:=sumWave n d a x
 have he:‖y‖^2=∑j∈range n,a j*(y*cis (-(↑(d*j):ℝ)*x)).re:=by
   have h:y*conj y=
       ∑j∈range n,(a j:ℂ)*(y*cis (-(↑(d*j):ℝ)*x)):=by
     rw[show conj y=conj (∑j∈range n,(a j:ℂ)*cis (↑(d*j)*x)) by rfl,
       map_sum,Finset.mul_sum]
     refine sum_congr rfl ?_
     intro j _
     rw[map_mul,Complex.conj_ofReal,conj_cis,neg_mul,mul_left_comm]
   rw[Complex.mul_conj] at h
   have hr:=congrArg Complex.re h
   rw[Complex.ofReal_re,Complex.re_sum] at hr
   simpa only[Complex.re_ofReal_mul,Complex.sq_norm] using hr
 change HasDerivAt (energy n d a) (‖y‖^2) x
 rw[he]
 exact HasDerivAt.fun_sum (u:=range n)
   (fun j _=>(primitive_deriv n d a j x).const_mul (a j))
lemma energy_zero (n d:ℕ) (a:ℕ→ℝ):energy n d a 0=0:=by
 simp[energy,primitive_zero]
lemma energy_pi (n d:ℕ) (a:ℕ→ℝ) (hd:0<d):
   energy n d a π=π*(∑i∈range n,a i^2):=by
 rw[energy,Finset.mul_sum]
 apply sum_congr rfl
 intro i hi
 rw[primitive_pi n d a i hd (mem_range.mp hi)]
 ring
end GW.Fourier
end
section
namespace GW.Central
open scoped Real
private lemma power_bounds (z:ℂ) (ha:0<z.re) (n:ℕ)
   (hd:(n:ℝ)*((n:ℝ)-1)*z.im^2≤2*z.re^2):
   0≤(z^n).re∧(z^n).re≤z.re^n∧
   0≤(z^n).im*z.im∧
   (z^n).im*z.im*z.re≤(n:ℝ)*z.re^n*z.im^2∧
   (2*z.re^2-(n:ℝ)*((n:ℝ)-1)*z.im^2)*z.re^n≤
     2*z.re^2*(z^n).re:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw[Nat.cast_succ] at hd
   have hd':(n:ℝ)*((n:ℝ)-1)*z.im^2≤2*z.re^2:=by
     have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
     linarith only[hd,mul_nonneg hn (sq_nonneg z.im)]
   obtain ⟨hr,hr',hi,hi',hl⟩:=ih hd'
   have hlow:
       (2*z.re^2-((n:ℝ)+1)*((n:ℝ)+1-1)*z.im^2)*
         (z.re^n*z.re)≤
         2*z.re^2*((z^n).re*z.re-(z^n).im*z.im):=by
     linarith only[mulR hl ha.le,
       mulR hi' ha.le]
   rw[pow_succ z n,pow_succ z.re n,Complex.mul_re,Complex.mul_im,Nat.cast_succ]
   refine ⟨?_,?_,?_,?_,hlow⟩
   · apply le_of_mul_le_mul_left _ (show 0<2*z.re^2 by positivity)
     rw[mul_zero]
     exact (mul_nonneg (sub_nonneg.mpr hd) (by positivity)).trans hlow
   · exact (sub_le_self _ hi).trans (mulR hr' ha.le)
   · linarith only[mul_nonneg hr (sq_nonneg z.im),mul_nonneg hi ha.le]
   · linarith only[mulR hi' ha.le,
       mulR hr' (mul_nonneg (sq_nonneg z.im) ha.le)]
private lemma small_angle (z:ℂ) (p:ℕ) (hp:4≤p) (X:ℝ)
   (hx:0≤X) (hx':X≤7/4)
   (hr:1-X^2/(2*(p:ℝ))≤z.re)
   (hi:|z.im|≤X^2/(π*(p:ℝ))) (hpi:31/10≤π):
   0<z.re∧(p:ℝ)*((p:ℝ)-1)*z.im^2≤2*z.re^2:=by
 have hp4:(4:ℝ)≤p:=by exact_mod_cast hp
 have hp0:(0:ℝ)<p:=by linarith
 have hp1:(0:ℝ)≤(p:ℝ)-1:=by linarith
 have hx2:X^2≤(49:ℝ)/16:=by
   linarith only[pow_le_pow_left₀ hx hx' 2]
 have hpa:(p:ℝ)-49/32≤(p:ℝ)*z.re:=by
   have h:=(le_div_iff₀ (show 0<2*(p:ℝ) by positivity)).mp
     (show 1-z.re≤X^2/(2*(p:ℝ)) by linarith only[hr])
   linarith only[h,hx2]
 have hpa0:0<(p:ℝ)-49/32:=by linarith
 have hπ:0<π:=Real.pi_pos
 have hpb:(p:ℝ)*|z.im|≤(49/16:ℝ)/(31/10):=by
   calc
     _≤(p:ℝ)*(X^2/(π*(p:ℝ))):=mulL hi hp0.le
     _=X^2/π:=by field_simp<;>ring
     _≤_:=by
       rw[div_le_div_iff₀ hπ (by norm_num)]
       linarith only[hx2,hpi]
 have hquad:
     (p:ℝ)*((p:ℝ)-1)*((49/16:ℝ)/(31/10))^2≤
     2*((p:ℝ)-49/32)^2:=by
   linarith only[hp4,sq_nonneg ((p:ℝ)-4)]
 constructor
 · refine lt_of_not_ge ?_
   intro hn
   exact (not_le_of_gt (hpa0.trans_le hpa)) (mul_nonpos_of_nonneg_of_nonpos hp0.le hn)
 · have hb2:=pow_le_pow_left₀ (mul_nonneg hp0.le (abs_nonneg z.im)) hpb 2
   rw[mul_pow,sq_abs] at hb2
   have ha2:=pow_le_pow_left₀ hpa0.le hpa 2
   apply le_of_mul_le_mul_left _ (pow_pos hp0 2)
   linarith only[mulL hb2 (mul_nonneg hp0.le hp1),
     hquad,ha2]
lemma pow_re_nonneg (z:ℂ) (p:ℕ) (hp:4≤p) (X:ℝ)
   (hx:0≤X) (hx':X≤7/4)
   (hr:1-X^2/(2*(p:ℝ))≤z.re)
   (hi:|z.im|≤X^2/(π*(p:ℝ))) (hpi:31/10≤π):
   0≤(z^p).re:=by
 obtain ⟨ha,hd⟩:=small_angle z p hp X hx hx' hr hi hpi
 exact (power_bounds z ha p hd).1
private lemma cubic (y:ℝ) (hy:y≤1) (n:ℕ):
   1-(n:ℝ)*y+(n:ℝ)*((n:ℝ)-1)*y^2/2 -
     (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*y^3/6≤(1-y)^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have hc:0≤(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2):=by
     match n with
     | 0=>norm_num
     | 1=>norm_num
     | m+2=>
       have hm:(0:ℝ)≤m:=Nat.cast_nonneg m
       have h2:(2:ℝ)≤((m+2:ℕ):ℝ):=by push_cast; linarith
       exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
   rw[Nat.cast_succ,pow_succ (1-y) n]
   linarith only[mulR ih (sub_nonneg.mpr hy),
     mul_nonneg hc (sq_nonneg (y^2))]
lemma central_lower (z:ℂ) (hz:‖z‖≤1) (p:ℕ) (hp:4≤p) (X:ℝ)
   (hx:0≤X) (hx':X≤√2)
   (hr:1-X^2/(2*(p:ℝ))≤z.re)
   (hi:|z.im|≤X^2/(π*(p:ℝ))) (hpi:31/10≤π):
   1-X^2/2+((p:ℝ)-1)/(p:ℝ)*
     ((1/8-1/(2*π^2))*X^4 -
       ((p:ℝ)-2)/(p:ℝ)*X^6/48)≤(z^p).re:=by
 have hp4:(4:ℝ)≤p:=by exact_mod_cast hp
 have hp0:(0:ℝ)<p:=by linarith
 have hx2:X^2≤(2:ℝ):=by
   exact (pow_le_pow_left₀ hx hx' 2).trans_eq (Real.sq_sqrt (by norm_num))
 have hx7:X≤7/4:=by linarith only[hx2,sq_nonneg (X-1)]
 obtain ⟨ha,hd⟩:=small_angle z p hp X hx hx7 hr hi hpi
 have ha1:z.re≤1:=(le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hz)
 have hap:z.re^p≤z.re^2:=
   pow_le_pow_of_le_one ha.le ha1 (show 2≤p from le_trans (by decide:2≤4) hp)
 have hp1:(0:ℝ)≤(p:ℝ)-1:=by linarith
 have hpp:=mul_nonneg hp0.le hp1
 have hlow:=(power_bounds z ha p hd).2.2.2.2
 have herr:z.re^p-(p:ℝ)*((p:ℝ)-1)*z.im^2/2≤(z^p).re:=by
   apply le_of_mul_le_mul_left _ (pow_pos ha 2)
   linarith only[hlow,mulL hap (mul_nonneg hpp (sq_nonneg z.im))]
 have him2:=pow_le_pow_left₀ (abs_nonneg z.im) hi 2
 rw[sq_abs] at him2
 have hy:X^2/(2*(p:ℝ))≤1:=by
   rw[div_le_iff₀ (by positivity)]
   linarith
 have hbase:=(cubic _ hy p).trans (pow_le_pow_left₀ (sub_nonneg.mpr hy) hr p)
 have hπ:0<π:=Real.pi_pos
 refine le_trans ?_ herr
 calc
   _=1-(p:ℝ)*(X^2/(2*(p:ℝ)))+
         (p:ℝ)*((p:ℝ)-1)*(X^2/(2*(p:ℝ)))^2/2 -
         (p:ℝ)*((p:ℝ)-1)*((p:ℝ)-2)*(X^2/(2*(p:ℝ)))^3/6 -
         (p:ℝ)*((p:ℝ)-1)*(X^2/(π*(p:ℝ)))^2/2:=by
     field_simp
     <;>ring
   _≤_:=sub_le_sub hbase (div_le_div_of_nonneg_right
     (mulL him2 hpp) (by norm_num))
end GW.Central
end
section
namespace GW.Central
open Real Set
private lemma increasing {f g:ℝ→ℝ} {a b:ℝ}
   (hd:∀x∈Icc a b,HasDerivAt f (g x) x)
   (hn:∀x∈Icc a b,0≤g x):MonotoneOn f (Icc a b):=
 monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
   (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(hd x (interior_subset hx)).hasDerivWithinAt)
   (fun x hx=>hn x (interior_subset hx))
private def minorant (A B x:ℝ):ℝ:=
 1-(1/2:ℝ)*x^2+A*x^4-B*x^6
private def polyPrim (A B x:ℝ):ℝ:=
 x-(1/6:ℝ)*x^3+(A/5)*x^5-(B/7)*x^7
private lemma polyPrim_deriv (A B x:ℝ):
   HasDerivAt (polyPrim A B) (minorant A B x) x:=by
 have h:=hasDerivAt_id' x
 have h3:=(hasDerivAt_pow 3 x).const_mul (1/6:ℝ)
 have h5:=(hasDerivAt_pow 5 x).const_mul (A/5)
 have h7:=(hasDerivAt_pow 7 x).const_mul (B/7)
 unfold polyPrim minorant
 convert! (((h.sub h3).add h5).sub h7) using 1
 norm_num
 <;>ring
private lemma polyPrim_eval (A B:ℝ):
   polyPrim A B (√2)-polyPrim A B 0=
     √2*(2/3+4/5*A-8/7*B):=by
 have hs:(√2)^2=(2:ℝ):=Real.sq_sqrt (by norm_num)
 have h3:(√2)^3=2*√2:=by
   rw[show (√2)^3=(√2)^2*√2 by ring,hs]
 have h5:(√2)^5=4*√2:=by
   rw[show (√2)^5=(√2)^2*(√2)^3 by ring,hs,h3]
   ring
 have h7:(√2)^7=8*√2:=by
   rw[show (√2)^7=(√2)^2*(√2)^5 by ring,hs,h5]
   ring
 unfold polyPrim
 rw[h3,h5,h7]
 ring
private lemma numerical (u:ℝ) (hu:0≤u) (hu':u≤1/4)
   (hpi:3.14159≤Real.pi):
   (0.99:ℝ)≤√2*(2/3+
     4/5*((1-u)*(1/8-1/(2*π^2))) -
     8/7*((1-u)*(1-2*u)/48)):=by
 have hπ:0<π:=Real.pi_pos
 have hcut:1/(2*π^2)≤(51:ℝ)/1000:=by
   rw[div_le_iff₀ (by positivity)]
   linarith only[pow_le_pow_left₀ (by norm_num:(0:ℝ)≤3.14159) hpi 2]
 have hc:(37:ℝ)/500≤1/8-1/(2*π^2):=by linarith only[hcut]
 have hu1:0≤1-u:=by linarith only[hu']
 have hfactor:(701:ℝ)/1000≤2/3+
     4/5*((1-u)*(1/8-1/(2*π^2))) -
     8/7*((1-u)*(1-2*u)/48):=by
   linarith only[hu,hu',mul_nonneg hu (sub_nonneg.mpr hu'),
     mulL hc hu1]
 have hroot:(707:ℝ)/500≤√2:=Real.le_sqrt_of_sq_le (by norm_num)
 exact le_trans (by norm_num:(0.99:ℝ)≤707/500*(701/1000))
   (mul_le_mul hroot hfactor (by norm_num) (Real.sqrt_nonneg _))
lemma central_arc (φ:ℝ→ℂ) (F:ℝ→ℝ) (p:ℕ) (hp:4≤p)
   (hF:∀X∈Set.Icc (0:ℝ) (7/4),HasDerivAt F ((φ X)^p).re X)
   (hz:∀X∈Set.Icc (0:ℝ) (7/4),‖φ X‖≤1)
   (hr:∀X∈Set.Icc (0:ℝ) (7/4),
     1-X^2/(2*(p:ℝ))≤(φ X).re)
   (hi:∀X∈Set.Icc (0:ℝ) (7/4),
     |(φ X).im|≤X^2/(π*(p:ℝ)))
   (hpi:3.14159≤Real.pi):
   (0.99:ℝ)≤F (7/4)-F 0:=by
 have hp4:(4:ℝ)≤p:=by exact_mod_cast hp
 have hp0:(0:ℝ)<p:=by linarith only[hp4]
 let u:=1/(p:ℝ)
 have hu:0≤u:=by unfold u; positivity
 have hu':u≤1/4:=by
   unfold u
   rw[div_le_iff₀ hp0]
   linarith only[hp4]
 let A:=(1-u)*(1/8-1/(2*π^2))
 let B:=(1-u)*(1-2*u)/48
 have hπ:(31:ℝ)/10≤π:=by linarith only[hpi]
 have he1:((p:ℝ)-1)/(p:ℝ)=1-u:=by
   unfold u
   field_simp<;>ring
 have he2:((p:ℝ)-2)/(p:ℝ)=1-2*u:=by
   unfold u
   field_simp<;>ring
 have hroot:0≤√2:=Real.sqrt_nonneg _
 have hright:√2≤(7:ℝ)/4:=by
   linarith only[Real.sq_sqrt (by norm_num:(0:ℝ)≤2),sq_nonneg (√2-1)]
 have hmain:MonotoneOn (fun X=>F X-polyPrim A B X) (Icc 0 (√2)):=by
   apply increasing (g:=fun X=>((φ X)^p).re-minorant A B X)
   · intro X hX
     exact (hF X ⟨hX.1,hX.2.trans hright⟩).sub (polyPrim_deriv A B X)
   · intro X hX
     have hI:X∈Icc (0:ℝ) (7/4):=⟨hX.1,hX.2.trans hright⟩
     apply sub_nonneg.mpr
     refine le_trans (le_of_eq ?_) (central_lower (φ X) (hz X hI) p hp X
       hX.1 hX.2 (hr X hI) (hi X hI) hπ)
     rw[he1,he2]
     unfold minorant A B
     ring
 have htail:MonotoneOn F (Icc (√2) (7/4)):=by
   apply increasing (g:=fun X=>((φ X)^p).re)
   · intro X hX
     exact hF X ⟨hroot.trans hX.1,hX.2⟩
   · intro X hX
     have hI:X∈Icc (0:ℝ) (7/4):=⟨hroot.trans hX.1,hX.2⟩
     exact pow_re_nonneg (φ X) p hp X hI.1 hI.2 (hr X hI) (hi X hI) hπ
 have hnum:(0.99:ℝ)≤polyPrim A B (√2)-polyPrim A B 0:=by
   rw[polyPrim_eval]
   exact numerical u hu hu' hpi
 have h1:=hmain (show (0:ℝ)∈Icc 0 (√2) from ⟨le_rfl,hroot⟩)
   (show √2∈Icc (0:ℝ) (√2) from ⟨hroot,le_rfl⟩) hroot
 have h2:=htail (show √2∈Icc (√2) (7/4) from ⟨le_rfl,hright⟩)
   (show (7/4:ℝ)∈Icc (√2) (7/4) from ⟨hright,le_rfl⟩) hright
 linarith only[hnum,h1,h2]
end GW.Central
end
section
namespace GW.Central
open Real Set Finset GW.Fourier
def law (n:ℕ) (a y:ℕ→ℝ) (x:ℝ):ℂ:=
 ∑i∈range n,(a i:ℂ)*cis (y i*x)
lemma law_norm (n:ℕ) (a y:ℕ→ℝ)
   (ha:∀i∈range n,0≤a i) (ht:∑i∈range n,a i=1) (x:ℝ):
   ‖law n a y x‖≤1:=by
 unfold law
 refine (norm_sum_le _ _).trans ?_
 rw[←ht]
 exact sum_le_sum fun i hi=>by rw[norm_mul,norm_cis,mul_one,Complex.norm_of_nonneg (ha i hi)]
lemma law_real (n p:ℕ) (a y:ℕ→ℝ)
   (ha:∀i∈range n,0≤a i) (ht:∑i∈range n,a i=1)
   (hy:∑i∈range n,a i*(y i)^2=1/(p:ℝ)) (x:ℝ):
   1-x^2/(2*(p:ℝ))≤(law n a y x).re:=by
 rw[law,Complex.re_sum]
 calc
   _=(∑i∈range n,a i)-(x^2/2)*(∑i∈range n,a i*(y i)^2):=by
     rw[ht,hy]
     ring
   _≤_:=by
     rw[Finset.mul_sum,←sum_sub_distrib]
     refine sum_le_sum ?_
     intro i hi
     rw[Complex.re_ofReal_mul,re_cis]
     linarith only[mulL (Trig.cos_quadratic (y i*x)) (ha i hi)]
lemma law_imag (n p:ℕ) (a y:ℕ→ℝ)
   (ha:∀i∈range n,0≤a i) (hm:∑i∈range n,a i*y i=0)
   (hy:∑i∈range n,a i*(y i)^2=1/(p:ℝ)) (x:ℝ):
   |(law n a y x).im|≤x^2/(π*(p:ℝ)):=by
 have he:(law n a y x).im=∑i∈range n,a i*(sin (y i*x)-y i*x):=by
   rw[law,Complex.im_sum]
   simp_rw [Complex.im_ofReal_mul,im_cis,mul_sub,←mul_assoc (a _) (y _) x]
   rw[sum_sub_distrib,←Finset.sum_mul,hm,zero_mul,sub_zero]
 rw[he]
 refine (abs_sum_le_sum_abs _ _).trans ?_
 calc
   _≤(x^2/π)*(∑i∈range n,a i*(y i)^2):=by
     rw[Finset.mul_sum]
     refine sum_le_sum ?_
     intro i hi
     rw[abs_mul,abs_of_nonneg (ha i hi)]
     exact (mulL (Trig.sin_error (y i*x)) (ha i hi)).trans_eq (by ring)
   _=_:=by rw[hy]; ring
lemma finite_central (n p:ℕ) (a y:ℕ→ℝ) (F:ℝ→ℝ) (hp:4≤p)
   (ha:∀i∈range n,0≤a i) (ht:∑i∈range n,a i=1)
   (hm:∑i∈range n,a i*y i=0)
   (hy:∑i∈range n,a i*(y i)^2=1/(p:ℝ))
   (hF:∀X∈Icc (0:ℝ) (7/4),HasDerivAt F ((law n a y X)^p).re X):
   (0.99:ℝ)≤F (7/4)-F 0:=
 central_arc _ _ _ hp hF (fun x _=>law_norm _ _ _ ha ht x)
   (fun x _=>law_real _ _ _ _ ha ht hy x)
   (fun x _=>law_imag _ _ _ _ ha hm hy x) Trig.pi_bounds.1
end GW.Central
end
section
namespace GW.Row
open Polynomial Real Finset OMA.S_mo_330620 GW.Tilt GW.Cycle GW.Fourier
def cpoint (z:ℂ):Pol→+*ℂ:=eval₂RingHom (Nat.castRingHom ℂ) z
lemma cp_X (z:ℂ):cpoint z X=z:=eval₂_X _ _
lemma box_s (q:ℝ) (m n:ℕ):
   grid q m n=series (geom q n) m:=by
 induction m generalizing n with
 | zero=>simp[grid,gb_zero_right,series_zero]
 | succ m ih=>
   induction n with
   | zero=>simp[grid,gb_self,series_geom_zero]
   | succ n hin=>rw[grid_step,series_geom_step,ih,hin]
lemma box_c (z:ℂ) (m n:ℕ):
   cpoint z (box m n)=series (geom z n) m:=by
 unfold box
 induction m generalizing n with
 | zero=>simp[gb_zero_right,series_zero]
 | succ m ih=>
   induction n with
   | zero=>simp[gb_self,series_geom_zero]
   | succ n hin=>
     rw[series_geom_step,←ih,←hin,show m+1+(n+1)=m+(n+1)+1 by omega,
       show m+1+n=m+(n+1) by omega,gb,map_add,map_mul,map_pow,cp_X]
lemma sum_char (P:Pol) (D:ℕ) (hD:P.natDegree≤D) (q θ:ℝ):
   sumWave (D+1) 1 (prob P q) θ=cpoint (spin q θ) P/Complex.ofReal (point q P):=by
 have hc:cpoint (spin q θ) P=∑i∈range (D+1),(P.coeff i:ℂ)*(spin q θ)^i:=
   eval₂_eq_sum_range' (Nat.castRingHom ℂ) (Nat.lt_succ_of_le hD) _
 rw[hc,sum_fraction,sumWave]
 apply sum_congr rfl
 intro i _
 simp only[prob,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,
   Complex.ofReal_pow,one_mul,spin,mul_pow]
 change _=(P.coeff i:ℂ)*((q:ℂ)^i*cis θ^i)/_
 rw[cis_pow]
 ring
lemma row_char (m n p:ℕ) (q θ:ℝ):
   sumWave (p*(m*n)+1) 1 (prob (box m n^p) q) θ=wave q n m θ^p:=by
 rw[sum_char _ _ (power_degree _ _ _),map_pow,map_pow,box_c,box_eval,box_s,
   Complex.ofReal_pow,wave,div_pow]
def arc (m n p i:ℕ) (q:ℝ):ℝ→ℝ:=
 primitive (p*(m*n)+1) 1 (prob ((box m n)^p) q) i
lemma arc_deriv (m n p i:ℕ) (q θ:ℝ):
   HasDerivAt (arc m n p i q) (wave q n m θ^p*cis (-(i:ℝ)*θ)).re θ:=by
 have h:=primitive_deriv (p*(m*n)+1) 1 (prob ((box m n)^p) q) i θ
 rw[one_mul,row_char] at h
 exact h
lemma arc_bound (m n p i:ℕ) (q θ:ℝ):
   |(wave q n m θ^p*cis (-(i:ℝ)*θ)).re|≤‖wave q n m θ‖^p:=by
 refine (Complex.abs_re_le_norm _).trans ?_
 rw[norm_mul,norm_pow,norm_cis,mul_one]
lemma arc_zero (m n p i:ℕ) (q:ℝ):arc m n p i q 0=0:=
 primitive_zero _ _ _ _
lemma arc_pi (m n p i:ℕ) (q:ℝ) (hi:i≤p*(m*n)):
   arc m n p i q π=prob (box m n^p) q i*π:=
 primitive_pi _ _ _ _ (by decide) (Nat.lt_succ_of_le hi)
lemma centered (m n:ℕ) (q r x:ℝ):
   Central.law (m*n+1) (prob (box m n) q)
       (fun u=>((u:ℝ)-mean m n q)/r) x=
     wave q n m (x/r)*cis (-mean m n q*(x/r)):=by
 have h:=sum_char (box m n) _ (box_degree _ _) q (x/r)
 rw[box_c,box_eval,box_s] at h
 rw[wave,←h,sumWave,Finset.sum_mul,Central.law]
 apply sum_congr rfl
 intro u _
 rw[one_mul,mul_assoc,mul_cis]
 congr 2
 ring
lemma arc_at_mean (m n p i:ℕ) (hp:4≤p) {q r:ℝ}
   (hq:0<q) (hr:0<r) (hv:r^2=p*variance m n q)
   (hm:(p:ℝ)*mean m n q=i):
   (0.99:ℝ)≤r*arc m n p i q (7/4/r):=by
 let F (x:ℝ):=r*arc m n p i q (x/r)
 have hF:∀x:ℝ,HasDerivAt F
     ((Central.law (m*n+1) (prob (box m n) q)
         (fun u=>((u:ℝ)-mean m n q)/r) x)^p).re x:=by
   intro x
   rw[centered,mul_pow,cis_pow,show (p:ℝ)*(-mean m n q*(x/r))=
       -(i:ℝ)*(x/r) by rw[←hm]; ring]
   have hd:=((arc_deriv m n p i q (x/r)).comp x
     ((hasDerivAt_id' x).div_const r)).const_mul r
   convert! hd using 1
   field_simp
 have ht:=prob_sum (box m n) _ (box_degree _ _) q (grid_pos hq m n)
 have hb:=Central.finite_central _ p _ _ F hp (fun u _=>prob_nonneg m n hq u)
   ht (mean_centered m n hq r) (variance_scaled m n p q hr hv) (fun x _=>hF x)
 simpa only[F,zero_div,arc_zero,mul_zero,sub_zero] using hb
end GW.Row
end
section
namespace GW.Row
open Polynomial Real Finset GW.Tilt
def Z (n:ℕ) (a:ℕ→ℝ) (q:ℝ):ℝ:=∑i∈range n,a i*q^i
def tiltA (a:ℕ→ℝ) (i:ℕ):ℝ:=a i*i
def mu (n:ℕ) (a:ℕ→ℝ) (q:ℝ):ℝ:=Z n (tiltA a) q/Z n a q
def va (n:ℕ) (a:ℕ→ℝ) (q:ℝ):ℝ:=
 Z n (tiltA (tiltA a)) q/Z n a q-(mu n a q)^2
def co (P:Pol) (i:ℕ):ℝ:=P.coeff i
lemma Z_eval (P:Pol) (D:ℕ) (hD:P.natDegree≤D) (q:ℝ):
   Z (D+1) (co P) q=point q P:=
 (eval₂_eq_sum_range' (Nat.castRingHom ℝ) (Nat.lt_succ_of_le hD) q).symm
lemma mu_eval (P:Pol) (D:ℕ) (hD:P.natDegree≤D) (q:ℝ):
   mu (D+1) (co P) q=∑i∈range (D+1),prob P q i*i:=by
 rw[mu,Z_eval _ _ hD,Z,sum_fraction]
 apply sum_congr rfl
 intro i _
 unfold tiltA co prob
 ring
lemma va_eval (m n:ℕ) {q:ℝ} (hq:0<q):
   va (m*n+1) (co (box m n)) q=variance m n q:=by
 have h2:Z (m*n+1) (tiltA (tiltA (co (box m n)))) q/Z (m*n+1) (co (box m n)) q=
     ∑i∈range (m*n+1),prob (box m n) q i*(i:ℝ)^2:=by
   rw[Z_eval _ _ (box_degree m n),Z,sum_fraction]
   apply sum_congr rfl
   intro i _
   unfold tiltA co prob
   ring
 rw[va,h2,mu_eval _ _ (box_degree m n)]
 let P:=box m n
 let u:=mean m n q
 change (∑i∈range (m*n+1),prob P q i*(i:ℝ)^2)-u^2=
   ∑i∈range (m*n+1),prob P q i*((i:ℝ)-u)^2
 have ht:=prob_sum P _ (box_degree m n) q (grid_pos hq _ _)
 calc
   _=(∑i∈range (m*n+1),prob P q i*(i:ℝ)^2) -
       (∑i∈range (m*n+1),prob P q i*(i:ℝ))*(2*u)+
       (∑i∈range (m*n+1),prob P q i)*u^2:=by
         rw[ht,show ∑i∈range (m*n+1),prob P q i*(i:ℝ)=u by rfl]
         ring
   _=_:=by
     rw[Finset.sum_mul,Finset.sum_mul,←sum_sub_distrib,←sum_add_distrib]
     exact sum_congr rfl fun i _=>by ring
lemma dZ (n:ℕ) (a:ℕ→ℝ) (x:ℝ):
   HasDerivAt (fun t:ℝ=>Z n a (exp (-t))) (-Z n (tiltA a) (exp (-x))) x:=by
 unfold Z
 rw[←Finset.sum_neg_distrib]
 apply HasDerivAt.fun_sum
 intro i _
 simp only[←Real.exp_nat_mul,tiltA]
 convert! (((hasDerivAt_id' x).neg.const_mul (i:ℝ)).exp).const_mul (a i) using 1
 simp only[Pi.neg_apply]
 ring
lemma dlogZ (n:ℕ) (a:ℕ→ℝ) (x:ℝ) (h:0<Z n a (exp (-x))):
   HasDerivAt (fun t:ℝ=>log (Z n a (exp (-t)))) (-mu n a (exp (-x))) x:=by
 simpa only[mu,neg_div] using (dZ n a x).log h.ne'
lemma dmu (n:ℕ) (a:ℕ→ℝ) (x:ℝ) (h:0<Z n a (exp (-x))):
   HasDerivAt (fun t:ℝ=>mu n a (exp (-t))) (-va n a (exp (-x))) x:=by
 unfold va mu
 convert! (dZ n (tiltA a) x).div (dZ n a x) h.ne' using 1
 field_simp
 ring
lemma dlog_eval (P:Pol) (D:ℕ) (hD:P.natDegree≤D)
   (x:ℝ) (h:0<point (exp (-x)) P):
   HasDerivAt (fun t:ℝ=>log (point (exp (-t)) P)) (-mu (D+1) (co P) (exp (-x))) x:=by
 have hr:=dlogZ (D+1) (co P) x (by rw[Z_eval _ _ hD]; exact h)
 simpa only[Z_eval _ _ hD] using hr
lemma dlog_row (m n:ℕ) (x:ℝ):
   HasDerivAt (fun t:ℝ=>log (grid (exp (-t)) m n)) (-mean m n (exp (-x))) x:=by
 have hr:=dlog_eval (box m n) _ (box_degree m n) x (grid_pos (exp_pos _) _ _)
 rw[mu_eval _ _ (box_degree m n)] at hr
 exact hr
lemma dmean_row (m n:ℕ) (x:ℝ):
   HasDerivAt (fun t:ℝ=>mean m n (exp (-t))) (-variance m n (exp (-x))) x:=by
 have hr:=dmu (m*n+1) (co (box m n)) x
   (by rw[Z_eval _ _ (box_degree _ _),box_eval]; exact grid_pos (exp_pos _) _ _)
 rw[va_eval _ _ (exp_pos _)] at hr
 simpa only[mu_eval _ _ (box_degree _ _),mean] using hr
end GW.Row
end
section
namespace GW.Row
open Polynomial Real Finset GW.Tilt
def uniform (_i:ℕ):ℝ:=1
def geomMu (m:ℕ) (q:ℝ):=mu m uniform q
def geomVa (m:ℕ) (q:ℝ):=va m uniform q
lemma uniform_Z (m:ℕ) (q:ℝ):Z m uniform q=qi q m:=by
 simp only[Z,uniform,one_mul,qi]
lemma qi_slope (m:ℕ) (x:ℝ):
   HasDerivAt (fun t:ℝ=>log (qi (exp (-t)) (m+1))) (-geomMu (m+1) (exp (-x))) x:=by
 have h:=dlogZ (m+1) uniform x (by rw[uniform_Z]; exact qi_pos (exp_pos _) _)
 simpa only[geomMu,uniform_Z] using h
lemma qi_curve (m:ℕ) (x:ℝ):
   HasDerivAt (fun t:ℝ=>geomMu (m+1) (exp (-t))) (-geomVa (m+1) (exp (-x))) x:=
 dmu (m+1) uniform x (by rw[uniform_Z]; exact qi_pos (exp_pos _) _)
lemma grid_mu (m n:ℕ) (x:ℝ):
   mean m n (exp (-x))=∑i∈range m,
     (geomMu (n+i+1) (exp (-x))-geomMu (i+1) (exp (-x))):=by
 have hr:=dlog_row m n x
 simp only[grid_log (exp_pos _)] at hr
 have hg:=HasDerivAt.fun_sum (u:=range m)
   (fun i _=>(qi_slope (n+i) x).sub (qi_slope i x))
 have he:=hr.unique hg
 rw[sum_sub_distrib,sum_neg_distrib,sum_neg_distrib] at he
 rw[sum_sub_distrib]
 linarith only[he]
lemma grid_va (m n:ℕ) (x:ℝ):
   variance m n (exp (-x))=∑i∈range m,
     (geomVa (n+i+1) (exp (-x))-geomVa (i+1) (exp (-x))):=by
 have hr:=dmean_row m n x
 simp only[grid_mu] at hr
 have hg:=HasDerivAt.fun_sum (u:=range m)
   (fun i _=>(qi_curve (n+i) x).sub (qi_curve i x))
 have he:=hr.unique hg
 rw[sum_sub_distrib,sum_neg_distrib,sum_neg_distrib] at he
 rw[sum_sub_distrib]
 linarith only[he]
lemma product_mu (m n p D:ℕ) (hD:((box m n)^p).natDegree≤D) (x:ℝ):
   mu (D+1) (co ((box m n)^p)) (exp (-x))=(p:ℝ)*mean m n (exp (-x)):=by
 have hr:=dlog_eval ((box m n)^p) D hD x
   (by rw[map_pow,box_eval]; exact pow_pos (grid_pos (exp_pos _) _ _) _)
 simp only[map_pow,box_eval,Real.log_pow] at hr
 have he:=hr.unique ((dlog_row m n x).const_mul (p:ℝ))
 linarith only[he]
lemma saddle_of_sum (m n p D i:ℕ) (hD:((box m n)^p).natDegree≤D)
   {q:ℝ} (hq:0<q)
   (h:(∑u∈range (D+1),((u:ℝ)-i)*(((box m n)^p).coeff u:ℝ)*q^u)=0):
   (p:ℝ)*mean m n q=i:=by
 let P:=(box m n)^p
 have hp:0<point q P:=by
   dsimp only[P]
   rw[map_pow,box_eval]
   exact pow_pos (grid_pos hq _ _) _
 have hr:=product_mu m n p D hD (-log q)
 rw[neg_neg,exp_log hq] at hr
 rw[←hr,mu,Z_eval _ _ hD,div_eq_iff hp.ne',←Z_eval P _ hD,←sub_eq_zero]
 rw[Z,Z,mul_sum,←sum_sub_distrib,←h]
 apply sum_congr rfl
 intro u _
 unfold tiltA co P
 ring
end GW.Row
end
section
namespace GW.Row
open Real Finset GW.Tilt
def U1 (m:ℕ) (q:ℝ):=Z m (tiltA uniform) q
def U2 (m:ℕ) (q:ℝ):=Z m (tiltA (tiltA uniform)) q
lemma U1_succ (m:ℕ) (q:ℝ):U1 (m+1) q=U1 m q+m*q^m:=by
 simp only[U1,Z,sum_range_succ,tiltA,uniform,one_mul]
lemma U2_succ (m:ℕ) (q:ℝ):U2 (m+1) q=U2 m q+(m:ℝ)^2*q^m:=by
 simp only[U2,Z,sum_range_succ,tiltA,uniform,one_mul,sq]
lemma U1_gap (m:ℕ) (q:ℝ):U1 m q*(1-q)=q*qi q m-m*q^m:=by
 induction m with
 | zero=>simp[U1,Z,qi]
 | succ m ih=>
   rw[U1_succ,add_mul,ih,qi_succ,Nat.cast_succ,pow_succ]
   ring
lemma U2_gap (m:ℕ) (q:ℝ):
   U2 m q*(1-q)=q*(2*U1 m q+qi q m)-(m:ℝ)^2*q^m:=by
 induction m with
 | zero=>simp[U2,U1,Z,qi]
 | succ m ih=>
   rw[U2_succ,add_mul,ih,U1_succ,qi_succ,Nat.cast_succ,pow_succ]
   ring
lemma U1_uniform (m:ℕ):U1 m 1=m*((m:ℝ)-1)/2:=by
 induction m with
 | zero=>simp[U1,Z]
 | succ m ih=>rw[U1_succ,ih,one_pow,Nat.cast_succ]; ring
lemma U2_uniform (m:ℕ):U2 m 1=m*((m:ℝ)-1)*(2*m-1)/6:=by
 induction m with
 | zero=>simp[U2,Z]
 | succ m ih=>rw[U2_succ,ih,one_pow,Nat.cast_succ]; ring
lemma geomMu_eq (m:ℕ) (q:ℝ):geomMu m q=U1 m q/qi q m:=by
 rw[geomMu,mu,uniform_Z]; rfl
lemma geomVa_eq (m:ℕ) (q:ℝ):
   geomVa m q=U2 m q/qi q m-(geomMu m q)^2:=by
 rw[geomVa,va,uniform_Z]; rfl
lemma geomMu_one {m:ℕ} (hm:0<m):geomMu m 1=((m:ℝ)-1)/2:=by
 rw[geomMu_eq,U1_uniform,qi_one]
 have:0<(m:ℝ):=Nat.cast_pos.mpr hm
 field_simp
lemma geomVa_one {m:ℕ} (hm:0<m):geomVa m 1=((m:ℝ)^2-1)/12:=by
 rw[geomVa_eq,geomMu_one hm,U2_uniform,qi_one]
 have:0<(m:ℝ):=Nat.cast_pos.mpr hm
 field_simp
 ring
private lemma gp_norm (a b c d e x:ℝ) (hb:0<b) (hc:0<c)
   (he:b*c=e) (ha:a*c=x*b-d):
   a/b=x/c-d/e:=by
 rw[←he]
 field_simp
 <;>linarith only[ha]
lemma geomMu_posTilt (m:ℕ) (hm:0<m) {q:ℝ} (hq:0<q) (hq1:q<1):
   geomMu m q=q/(1-q)-(m:ℝ)*q^m/(1-q^m):=by
 obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
 rw[geomMu_eq]
 exact gp_norm _ _ _ _ _ _ (qi_pos hq _) (sub_pos.mpr hq1) (qi_diff _ _) (U1_gap _ _)
private lemma gp_var {q:ℝ} (h:q<1):
   (q/(1-q))^2+q/(1-q)=q/(1-q)^2:=by
 have:0<1-q:=sub_pos.mpr h
 field_simp
 <;>ring
lemma geomVa_posTilt (m:ℕ) (hm:0<m) {q:ℝ} (hq:0<q) (hq1:q<1):
   geomVa m q=q/(1-q)^2-(m:ℝ)^2*(q^m/(1-q^m)^2):=by
 have hs:0<qi q m:=by
   obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm.ne'
   exact qi_pos hq _
 have h2:U2 m q*(1-q)=
     (q*(2*geomMu m q+1))*qi q m-(m:ℝ)^2*q^m:=by
   rw[U2_gap,geomMu_eq]
   field_simp
   <;>ring
 have hn:q^m<1:=pow_lt_one₀ hq.le hq1 hm.ne'
 rw[geomVa_eq,gp_norm _ _ _ _ _ _ hs (sub_pos.mpr hq1) (qi_diff q m) h2,
     geomMu_posTilt m hm hq hq1,←gp_var hq1,←gp_var hn]
 ring
lemma grid_mean_formula (m n:ℕ) {t:ℝ} (ht:0<t):
   mean m n (exp (-t))=∑i∈range m,
     (((i:ℝ)+1)/(exp (((i:ℝ)+1)*t)-1) -
       (n+((i:ℝ)+1))/(exp ((n+((i:ℝ)+1))*t)-1)):=by
 have hq:=exp_pos (-t)
 have hq1:exp (-t)<1:=exp_lt_one_iff.mpr (by linarith)
 have aux (a:ℕ) (ha:0<a):
     (a:ℝ)*exp (-t)^a/(1-exp (-t)^a)=a/(exp (a*t)-1):=by
   rw[←Real.exp_nat_mul,mul_neg,Real.exp_neg]
   have h:1<exp (a*t):=Real.one_lt_exp_iff.mpr (by positivity)
   have he:=exp_pos (a*t)
   field_simp
   <;>ring
 rw[grid_mu]
 apply sum_congr rfl
 intro i _
 rw[geomMu_posTilt _ (Nat.succ_pos _) hq hq1,geomMu_posTilt _ (Nat.succ_pos _) hq hq1,
   aux _ (Nat.succ_pos _),aux _ (Nat.succ_pos _)]
 push_cast
 rw[add_assoc (n:ℝ)]
 ring
lemma grid_variance_uniform (m n:ℕ):
   variance m n 1=(m:ℝ)*n*((m:ℝ)+n+1)/12:=by
 have he:=grid_va m n 0
 simp only[neg_zero,exp_zero] at he
 rw[he]
 clear he
 induction m with
 | zero=>simp
 | succ m ih=>
   rw[sum_range_succ,ih,geomVa_one (Nat.succ_pos _),geomVa_one (Nat.succ_pos _)]
   push_cast
   ring
end GW.Row
end
section
namespace GW.GeoTail
open Finset
def v (x:ℝ):ℝ:=x^2*Real.exp (-x)/(1-Real.exp (-x))^2
def h0 (y:ℝ):ℝ:=y*Real.exp (-y)/(1-Real.exp (-y))
def h1 (y:ℝ):ℝ:=v y
def h2 (y:ℝ):ℝ:=
 y^3*Real.exp (-y)*(1+Real.exp (-y))/(1-Real.exp (-y))^3
def h3 (y:ℝ):ℝ:=
 y^4*Real.exp (-y)*(1+4*Real.exp (-y)+Real.exp (-y)^2)/
   (1-Real.exp (-y))^4
def h4 (y:ℝ):ℝ:=
 y^5*Real.exp (-y)*
   (1+11*Real.exp (-y)+11*Real.exp (-y)^2+Real.exp (-y)^3)/
   (1-Real.exp (-y))^5
lemma gap_pos {y:ℝ} (hy:0<y):0<1-Real.exp (-y):=by
 exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))
lemma v_nonneg (y:ℝ):0≤v y:=by
 have he:=Real.exp_pos (-y)
 unfold v
 positivity
lemma h0_pos {y:ℝ} (hy:0<y):0<h0 y:=by
 have hz:=gap_pos hy
 have he:=Real.exp_pos (-y)
 unfold h0
 positivity
lemma h2_pos {y:ℝ} (hy:0<y):0<h2 y:=by
 have hz:=gap_pos hy
 have he:=Real.exp_pos (-y)
 unfold h2
 positivity
lemma h3_pos {y:ℝ} (hy:0<y):0<h3 y:=by
 have hz:=gap_pos hy
 have he:=Real.exp_pos (-y)
 unfold h3
 positivity
lemma h4_pos {y:ℝ} (hy:0<y):0<h4 y:=by
 have hz:=gap_pos hy
 have he:=Real.exp_pos (-y)
 unfold h4
 positivity
lemma h0_step {y:ℝ} (hy:0<y):
   h0 y=Real.exp (-y)*(y+h0 y):=by
 have hz:=(gap_pos hy).ne'
 unfold h0
 field_simp
 <;>ring
lemma h1_step {y:ℝ} (hy:0<y):
   h1 y=Real.exp (-y)*(y^2+y*h0 y+h1 y):=by
 have hz:=(gap_pos hy).ne'
 unfold h1 v h0
 field_simp
 <;>ring
lemma h2_step {y:ℝ} (hy:0<y):
   h2 y=Real.exp (-y)*(y^3+y^2*h0 y+2*y*h1 y+h2 y):=by
 have hz:=(gap_pos hy).ne'
 unfold h2 h1 v h0
 field_simp
 <;>ring
lemma h3_step {y:ℝ} (hy:0<y):
   h3 y=Real.exp (-y)*
     (y^4+y^3*h0 y+3*y^2*h1 y+3*y*h2 y+h3 y):=by
 have hz:=(gap_pos hy).ne'
 unfold h3 h2 h1 v h0
 field_simp
 <;>ring
lemma h4_step {y:ℝ} (hy:0<y):
   h4 y=Real.exp (-y)*
     (y^5+y^4*h0 y+4*y^3*h1 y+6*y^2*h2 y+
       4*y*h3 y+h4 y):=by
 have hz:=(gap_pos hy).ne'
 unfold h4 h3 h2 h1 v h0
 field_simp
 <;>ring
lemma h2_sq {y:ℝ} (hy:0<y):
   h2 y^2=v y^2*(4*v y+y^2):=by
 have hz:=(gap_pos hy).ne'
 unfold h2 v
 field_simp
 <;>ring
lemma h4_factor {y:ℝ} (hy:0<y):
   h4 y=h2 y*(y^2+12*v y):=by
 have hz:=(gap_pos hy).ne'
 unfold h4 h2 v
 field_simp
 <;>ring
def rho (n t:ℝ):ℝ:=t^2+12*v (n*t)/n^2
def g2 (y u:ℝ):ℝ:=u^2*h0 y+2*u*h1 y+h2 y
def g4 (y u:ℝ):ℝ:=
 u^4*h0 y+4*u^3*h1 y+6*u^2*h2 y+4*u*h3 y+h4 y
lemma g2_step {y:ℝ} (hy:0<y) (u:ℝ):
   g2 y u-Real.exp (-y)*g2 y (u+y)=Real.exp (-y)*y*(u+y)^2:=by
 conv_lhs=>
   lhs
   unfold g2
   rw[h0_step hy,h1_step hy,h2_step hy]
 unfold g2
 ring
lemma g4_step {y:ℝ} (hy:0<y) (u:ℝ):
   g4 y u-Real.exp (-y)*g4 y (u+y)=Real.exp (-y)*y*(u+y)^4:=by
 conv_lhs=>
   lhs
   unfold g4
   rw[h0_step hy,h1_step hy,h2_step hy,h3_step hy,h4_step hy]
 unfold g4
 ring
def G2 (n t x:ℝ):ℝ:=Real.exp (-(n*x))*g2 (n*t) (n*x)/n^3
def G4 (n t x:ℝ):ℝ:=Real.exp (-(n*x))*g4 (n*t) (n*x)/n^5
lemma G2_step {n t:ℝ} (hn:0<n) (ht:0<t) (x:ℝ):
   G2 n t x-G2 n t (x+t)=t*(x+t)^2*Real.exp (-(n*(x+t))):=by
 unfold G2
 rw[mul_add n x t,show -(n*x+n*t)=-(n*x)+-(n*t) by ring,Real.exp_add,
   ←sub_div,mul_assoc,
   ←mul_sub,g2_step (mul_pos hn ht)]
 field_simp
 <;>ring
lemma G4_step {n t:ℝ} (hn:0<n) (ht:0<t) (x:ℝ):
   G4 n t x-G4 n t (x+t)=t*(x+t)^4*Real.exp (-(n*(x+t))):=by
 unfold G4
 rw[mul_add n x t,show -(n*x+n*t)=-(n*x)+-(n*t) by ring,Real.exp_add,
   ←sub_div,mul_assoc,
   ←mul_sub,g4_step (mul_pos hn ht)]
 field_simp
 <;>ring
private lemma telescope (F f:ℝ→ℝ) (t x:ℝ)
   (hs:∀z:ℝ,F z-F (z+t)=f (z+t)) (M:ℕ):
   (∑i∈range M,f (x+((i:ℝ)+1)*t))=F x-F (x+(M:ℝ)*t):=by
 induction M with
 | zero=>simp
 | succ M ih=>
   rw[sum_range_succ,ih,Nat.cast_succ,
     show x+((M:ℝ)+1)*t=x+(M:ℝ)*t+t by ring,
     ←hs (x+(M:ℝ)*t)]
   ring
lemma sum_G2 {n t:ℝ} (hn:0<n) (ht:0<t) (x:ℝ) (M:ℕ):
   t*(∑i∈range M,(x+((i:ℝ)+1)*t)^2*
       Real.exp (-(n*(x+((i:ℝ)+1)*t))))=G2 n t x-G2 n t (x+(M:ℝ)*t):=by
 rw[Finset.mul_sum]
 simpa only[mul_assoc] using telescope (G2 n t)
   (fun z=>t*z^2*Real.exp (-(n*z))) t x (G2_step hn ht) M
lemma v_le_one_of_upper {y:ℝ} (hu:v y*(1+y^2/12)≤1):v y≤1:=by
 nlinarith[mul_nonneg (v_nonneg y) (sq_nonneg y)]
lemma h2_upper {y:ℝ} (hy:0<y) (hu:v y*(1+y^2/12)≤1):
   h2 y≤2:=by
 let u:=1+y^2/12
 have up:0<u:=by unfold u; positivity
 have wp:0≤v y*u:=mul_nonneg (v_nonneg y) up.le
 have wh:v y*u≤1:=hu
 have w2:(v y*u)^2≤1:=by simpa using pow_le_pow_left₀ wp wh 2
 have w3:(v y*u)^3≤1:=by simpa using pow_le_pow_left₀ wp wh 3
 have hs:h2 y^2*u^3≤4*u^3:=by
   calc
     _=4*(v y*u)^3+y^2*u*(v y*u)^2:=by rw[h2_sq hy]; ring
     _≤4*1+y^2*u*1:=
       add_le_add (mulL w3 (by norm_num))
         (mulL w2 (by positivity))
     _≤4*u^3:=by
       unfold u
       nlinarith only[show 0≤y^6 by positivity]
 have hp:h2 y^2≤4:=le_of_mul_le_mul_right hs (by positivity)
 nlinarith only[hp,sq_nonneg (h2 y-2)]
lemma h2_lower {y c d:ℝ} (hy:0<y) (hl:1-y^2/12≤v y)
   (hc:y^2/12≤c) (hc':c≤1/3)
   (hd:d^2≤4*(1-3*c^2+2*c^3)):d≤h2 y:=by
 let u:=y^2/12
 have hu:0≤u:=by unfold u; positivity
 have huc:u≤c:=hc
 have cp:=hu.trans huc
 have hpos:0≤1-u:=by linarith
 have hl':1-u≤v y:=hl
 have hpoly:1-3*c^2+2*c^3≤1-3*u^2+2*u^3:=by
   have h1:0≤3-2*(u+c):=by linarith
   have h2':0≤(u+c)*(3-2*(u+c))+2*u*c:=
     add_nonneg (mul_nonneg (by positivity) h1) (by positivity)
   nlinarith only[mul_nonneg (sub_nonneg.mpr huc) h2']
 have hs:d^2≤h2 y^2:=by
   calc
     _≤4*(1-3*u^2+2*u^3):=
       hd.trans (mulL hpoly (by norm_num))
     _=(1-u)^2*(4*(1-u)+y^2):=by unfold u; ring
     _≤v y^2*(4*v y+y^2):=
       mul_le_mul (pow_le_pow_left₀ hpos hl' 2) (by linarith)
         (add_nonneg (mul_nonneg (by norm_num) hpos) (sq_nonneg y)) (sq_nonneg _)
     _=h2 y^2:=(h2_sq hy).symm
 by_contra h
 have hd':=lt_of_not_ge h
 nlinarith only[hs,mul_pos (sub_pos.mpr hd') (add_pos ((h2_pos hy).trans hd') (h2_pos hy))]
lemma h2_three {t:ℝ} (ht:0<t) (hs:t≤0.65)
   (hl:∀y:ℝ,0<y→y≤1.95→1-y^2/12≤v y):
   1.98≤h2 t∧1.92≤h2 (2*t)∧1.72≤h2 (3*t):=by
 have ht2:t^2≤0.65^2:=pow_le_pow_left₀ ht.le hs 2
 refine ⟨h2_lower (c:=0.036) ht (hl t ht (by linarith)) ?_ ?_ ?_,
   h2_lower (c:=0.141) (by positivity) (hl (2*t) (by positivity) (by linarith)) ?_ ?_ ?_,
   h2_lower (c:=0.317) (by positivity) (hl (3*t) (by positivity) (by linarith)) ?_ ?_ ?_⟩
 all_goals nlinarith only[ht2]
lemma rho_one_upper {t:ℝ} (ht:0<t) (hs:t≤0.65)
   (hu:v t*(1+t^2/12)≤1):rho 1 t≤12.02:=by
 have ht4:t^4≤0.65^4:=pow_le_pow_left₀ ht.le hs 4
 unfold rho
 rw[one_mul,one_pow,div_one]
 apply le_of_mul_le_mul_right _ (show 0<1+t^2/12 by positivity)
 nlinarith only[ht4,hu,sq_nonneg t]
def tail (n t x:ℝ):ℝ:=n*(G4 n t x-10*G2 n t x)
lemma tail_zero {n t:ℝ} (hn:0<n) (ht:0<t):
   tail n t 0=h2 (n*t)/n^2*(rho n t-10):=by
 unfold tail G4 G2 g4 g2 rho
 rw[h4_factor (mul_pos hn ht)]
 simp only[mul_zero,neg_zero,Real.exp_zero]
 field_simp
 <;>ring
lemma tail_nonneg {n t x:ℝ} (hn:0<n) (ht:0<t)
   (hx:0≤x) (hx2:10≤x^2):0≤tail n t x:=by
 have hy:=mul_pos hn ht
 have hu:=mul_nonneg hn.le hx
 have hp0:=h0_pos hy
 have hp1:0≤h1 (n*t):=v_nonneg _
 have hp2:=h2_pos hy
 have hp3:=h3_pos hy
 have hp4:=h4_pos hy
 have hg:0≤g2 (n*t) (n*x):=by unfold g2; positivity
 have hge:10*n^2*g2 (n*t) (n*x)≤g4 (n*t) (n*x):=by
   calc
     _≤(n*x)^2*g2 (n*t) (n*x):=by
       apply mulR _ hg
       nlinarith only[mulL hx2 (sq_nonneg n)]
     _≤g4 (n*t) (n*x):=by
       unfold g2 g4
       nlinarith only[show 0≤2*(n*x)^3*h1 (n*t)+5*(n*x)^2*h2 (n*t)+
         4*(n*x)*h3 (n*t)+h4 (n*t) by positivity]
 unfold tail G2 G4
 apply mul_nonneg hn.le
 apply sub_nonneg.mpr
 rw[←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
 have hp:=mulL hge
   (mul_nonneg (Real.exp_pos (-(n*x))).le (show 0≤n^3 by positivity))
 nlinarith only[hp]
lemma three_tail_zero {t:ℝ} (ht:0<t) (hs:t≤0.65)
   (hl:∀y:ℝ,0<y→y≤1.95→1-y^2/12≤v y)
   (hu:∀y:ℝ,0<y→y≤1.95→v y*(1+y^2/12)≤1):
   tail 1 t 0+tail 2 t 0+tail 3 t 0≤0:=by
 have hu1:=hu t ht (by linarith)
 have hu2:=v_le_one_of_upper (hu (2*t) (by positivity) (by linarith))
 have hu3:=v_le_one_of_upper (hu (3*t) (by positivity) (by linarith))
 have hr1:=rho_one_upper ht hs hu1
 have ht2:=pow_le_pow_left₀ ht.le hs 2
 have hr2:rho 2 t≤3.43:=by
   unfold rho
   rw[show (2:ℝ)^2=4 by norm_num]
   nlinarith only[ht2,hu2]
 have hr3:rho 3 t≤1.76:=by
   unfold rho
   rw[show (3:ℝ)^2=9 by norm_num]
   nlinarith only[ht2,hu3]
 obtain ⟨_,hs2,hs3⟩:=h2_three ht hs hl
 have hb1:tail 1 t 0≤2*2.02:=by
   rw[tail_zero (n:=1) (by norm_num) ht,one_mul,one_pow,div_one]
   exact (mulL (show rho 1 t-10≤2.02 by linarith)
     (h2_pos ht).le).trans (mulR (h2_upper ht hu1) (by norm_num))
 have hb2:tail 2 t 0≤1.92/4*(-6.57):=by
   rw[tail_zero (n:=2) (by norm_num) ht,show (2:ℝ)^2=4 by norm_num]
   have hp:=h2_pos (show 0<2*t by positivity)
   have hb:=mulL (show rho 2 t-10≤-6.57 by linarith) hp.le
   nlinarith only[hb,hs2]
 have hb3:tail 3 t 0≤1.72/9*(-8.24):=by
   rw[tail_zero (n:=3) (by norm_num) ht,show (3:ℝ)^2=9 by norm_num]
   have hp:=h2_pos (show 0<3*t by positivity)
   have hb:=mulL (show rho 3 t-10≤-8.24 by linarith) hp.le
   nlinarith only[hb,hs3]
 linarith only[hb1,hb2,hb3]
lemma tail_step {n t:ℝ} (hn:0<n) (ht:0<t) (x:ℝ):
   tail n t x-tail n t (x+t)=
     t*(((x+t)^2-10)*((x+t)^2*(n*Real.exp (-(n*(x+t)))))):=by
 calc
   _=n*((G4 n t x-G4 n t (x+t))-10*(G2 n t x-G2 n t (x+t))):=by
     unfold tail
     ring
   _=_:=by rw[G4_step hn ht,G2_step hn ht]; ring
def b (x:ℝ):ℝ:=
 x^2*(Real.exp (-x)+2*Real.exp (-(2*x))+3*Real.exp (-(3*x)))
def threeTail (t x:ℝ):ℝ:=tail 1 t x+tail 2 t x+tail 3 t x
lemma threeTail_step {t:ℝ} (ht:0<t) (x:ℝ):
   threeTail t x-threeTail t (x+t)=t*(((x+t)^2-10)*b (x+t)):=by
 calc
   _=(tail 1 t x-tail 1 t (x+t))+(tail 2 t x-tail 2 t (x+t))+
       (tail 3 t x-tail 3 t (x+t)):=by unfold threeTail; ring
   _=_:=by
     rw[tail_step (n:=1) (by norm_num) ht,tail_step (n:=2) (by norm_num) ht,
       tail_step (n:=3) (by norm_num) ht]
     simp only[one_mul]
     unfold b
     ring
lemma sum_threeTail {t:ℝ} (ht:0<t) (M:ℕ):
   t*(∑i∈range M,((((i:ℝ)+1)*t)^2-10)*b (((i:ℝ)+1)*t))=
     threeTail t 0-threeTail t ((M:ℝ)*t):=by
 rw[Finset.mul_sum]
 simpa only[zero_add] using telescope (threeTail t)
   (fun z=>t*((z^2-10)*b z)) t 0 (threeTail_step ht) M
def ratio (x:ℝ):ℝ:=
 (1-Real.exp (-x))^2*(1+2*Real.exp (-x)+3*Real.exp (-x)^2)
lemma ratio_pos {x:ℝ} (hx:0<x):0<ratio x:=by
 have hz:=gap_pos hx
 have he:=Real.exp_pos (-x)
 unfold ratio
 positivity
lemma b_eq {x:ℝ} (hx:0<x):b x=ratio x*v x:=by
 have hz:=(gap_pos hx).ne'
 unfold b ratio v
 rw[show -(2*x)=-x+-x by ring,show -(3*x)=-x+(-x+-x) by ring,
   Real.exp_add (-x) (-x+-x),Real.exp_add (-x) (-x)]
 field_simp
 <;>ring
lemma ratio_mono {x y:ℝ} (hx:0<x) (hxy:x≤y):
   ratio x≤ratio y:=by
 let p:=Real.exp (-x)
 let q:=Real.exp (-y)
 have hp:0<p:=Real.exp_pos _
 have hq:0<q:=Real.exp_pos _
 have hqp:q≤p:=Real.exp_le_exp.mpr (neg_le_neg hxy)
 have hpa:0≤1-p:=(gap_pos hx).le
 have hqa:0≤1-q:=(gap_pos (hx.trans_le hxy)).le
 apply sub_nonneg.mp
 rw[show ratio y-ratio x=(p-q)*((1-p)*(3*p^2+2*p*q+q^2)+
     (1-q)*(p^2+2*p*q+3*q^2)) by unfold ratio p q; ring]
 exact mul_nonneg (sub_nonneg.mpr hqp)
   (add_nonneg (mul_nonneg hpa (by positivity)) (mul_nonneg hqa (by positivity)))
lemma transfer {x:ℝ} (hx:0<x):
   (x^2*v x-10*v x)*ratio (Real.sqrt 10)≤(x^2-10)*b x:=by
 have hz:0<Real.sqrt 10:=by positivity
 have hz2:(Real.sqrt 10)^2=(10:ℝ):=Real.sq_sqrt (by norm_num)
 have h:0≤(x^2-10)*(ratio x-ratio (Real.sqrt 10)):=by
   rcases le_total x (Real.sqrt 10) with h | h
   · exact mul_nonneg_of_nonpos_of_nonpos
       (sub_nonpos.mpr ((pow_le_pow_left₀ hx.le h 2).trans_eq hz2))
       (sub_nonpos.mpr (ratio_mono hx h))
   · exact mul_nonneg
       (sub_nonneg.mpr (hz2.ge.trans (pow_le_pow_left₀ hz.le h 2)))
       (sub_nonneg.mpr (ratio_mono hz h))
 rw[b_eq hx]
 nlinarith only[mul_nonneg h (v_nonneg x)]
lemma weighted_moment_of_bounds {t:ℝ} (ht:0<t) (hs:t≤0.65)
   (hl:∀y:ℝ,0<y→y≤1.95→1-y^2/12≤v y)
   (hu:∀y:ℝ,0<y→y≤1.95→v y*(1+y^2/12)≤1)
   (M:ℕ):
   (∑i∈range M,(((i:ℝ)+1)*t)^2*v (((i:ℝ)+1)*t))≤
     10*∑i∈range M,v (((i:ℝ)+1)*t):=by
 rw[Finset.mul_sum]
 rcases le_total (((M:ℝ)*t)^2) 10 with hp | hp
 · apply Finset.sum_le_sum
   intro i hi
   have hi':(i:ℝ)+1≤(M:ℝ):=by
     have hh:i+1≤M:=Finset.mem_range.mp hi
     simpa only[Nat.cast_add,Nat.cast_one] using
       (Nat.cast_le.mpr hh:((i+1:ℕ):ℝ)≤M)
   have hxi:=mulR hi' ht.le
   exact mulR
     ((pow_le_pow_left₀ (by positivity) hxi 2).trans hp) (v_nonneg _)
 · apply sub_nonpos.mp
   rw[←Finset.sum_sub_distrib]
   apply le_of_mul_le_mul_right _ (ratio_pos (show 0<Real.sqrt 10 by positivity))
   rw[zero_mul,Finset.sum_mul]
   refine le_trans (Finset.sum_le_sum (fun i _=>
     transfer (x:=((i:ℝ)+1)*t) (by positivity))) ?_
   apply le_of_mul_le_mul_left _ ht
   rw[mul_zero,sum_threeTail ht]
   have hmt:0≤(M:ℝ)*t:=by positivity
   have hnonneg:0≤threeTail t ((M:ℝ)*t):=
     add_nonneg (add_nonneg (tail_nonneg (n:=1) (by norm_num) ht hmt hp)
       (tail_nonneg (n:=2) (by norm_num) ht hmt hp))
         (tail_nonneg (n:=3) (by norm_num) ht hmt hp)
   exact sub_nonpos.mpr ((three_tail_zero ht hs hl hu).trans hnonneg)
private lemma exp_eight {x:ℝ} (hx:|x|≤2):
   |Real.exp x-∑i∈range 8,x^i/(i.factorial:ℝ)|≤
     |x|^8/((8:ℕ).factorial:ℝ)*2:=by
 have hxc:‖(x:ℂ)‖≤2:=by exact_mod_cast hx
 have h:‖(x:ℂ)‖/((8:ℕ).succ:ℝ)≤1/2:=by
   norm_num
   linarith
 convert Complex.exp_bound' (n:=8) h<;>norm_cast
private lemma paired_exp {x:ℝ} (hx:0<x) (hs:x≤2):
   x^2+x^4/12≤Real.exp x+Real.exp (-x)-2∧
   Real.exp x+Real.exp (-x)-2≤x^2+x^4/12+x^6/180:=by
 have hp:=exp_eight (x:=x) (by rwa[abs_of_pos hx])
 have hn:=exp_eight (x:=-x) (by rwa[abs_neg,abs_of_pos hx])
 have hsum:=add_le_add (abs_le.mp hp).1 (abs_le.mp hn).1
 have hsum':=add_le_add (abs_le.mp hp).2 (abs_le.mp hn).2
 have h8:x^8≤28*x^6:=by
   have h2':x^2≤28:=by nlinarith[pow_le_pow_left₀ hx.le hs 2]
   nlinarith only[mulR h2' (show 0≤x^6 by positivity)]
 have hseries:
     (∑i∈range 8,x^i/(i.factorial:ℝ))+
     (∑i∈range 8,(-x)^i/(i.factorial:ℝ))=
     2+x^2+x^4/12+x^6/360:=by
   norm_num[Finset.sum_range_succ,Nat.factorial]
   <;>ring
 have hfac:((8:ℕ).factorial:ℝ)=40320:=by norm_num[Nat.factorial]
 rw[abs_neg,abs_of_pos hx,hfac] at hsum hsum'
 constructor
 · linarith only[hsum,hseries,h8]
 · linarith only[hsum',hseries,h8]
lemma v_bounds {x:ℝ} (hx:0<x) (hs:x≤2):
   1-x^2/12≤v x∧v x*(1+x^2/12)≤1:=by
 obtain ⟨hl,hu⟩:=paired_exp hx hs
 have hp:0<Real.exp x+Real.exp (-x)-2:=
   lt_of_lt_of_le (by positivity) hl
 have hv:v x=x^2/(Real.exp x+Real.exp (-x)-2):=by
   have he:Real.exp x*Real.exp (-x)=1:=by
     rw[←Real.exp_add,add_neg_cancel,Real.exp_zero]
   unfold v
   apply (div_eq_div_iff (pow_ne_zero 2 (gap_pos hx).ne') hp.ne').mpr
   nlinarith only[congrArg (fun r:ℝ=>x^2*r) he]
 rw[hv]
 constructor
 · apply (le_div_iff₀ hp).mpr
   have hpos:0≤1-x^2/12:=by
     nlinarith only[pow_le_pow_left₀ hx.le hs 2]
   exact (mulL hu hpos).trans (by
     nlinarith only[show 0≤x^6 by positivity,show 0≤x^8 by positivity])
 · rw[div_mul_eq_mul_div,div_le_iff₀ hp]
   nlinarith only[hl]
lemma weighted_moment {t:ℝ} (ht:0<t) (hs:t≤0.65) (M:ℕ):
   (∑i∈range M,(((i:ℝ)+1)*t)^2*v (((i:ℝ)+1)*t))≤
     10*∑i∈range M,v (((i:ℝ)+1)*t):=
 weighted_moment_of_bounds ht hs
   (fun _ hy hy'=>(v_bounds hy (by linarith)).1)
   (fun _ hy hy'=>(v_bounds hy (by linarith)).2) M
end GW.GeoTail
end
section
namespace GW.GeoTail
open Real Set
open GW.Tilt
def g (x:ℝ):ℝ:=
 (x*sinh x-2*(cosh x-1))/(2*(cosh x-1)^2)
def gSlope (x:ℝ):ℝ:=
 (3*sinh x-x*cosh x-2*x)/(2*(cosh x-1)^2)
private lemma from_zero (f f':ℝ→ℝ) (hz:0≤f 0)
   (hd:∀x:ℝ,HasDerivAt f (f' x) x)
   (hn:∀x:ℝ,0≤x→0≤f' x) {x:ℝ} (hx:0≤x):0≤f x:=by
 have hm:MonotoneOn f (Ici 0):=
   monoFrom (f':=f') (convex_Ici _) (fun t _=>hd t) (fun t ht=>hn t ht)
 exact hz.trans (hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hx) hx)
private lemma dsq (x:ℝ):HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by
 convert! (hasDerivAt_id' x).fun_pow 2 using 1
 norm_num
private lemma dthird (x:ℝ):HasDerivAt (fun t:ℝ=>t^3/3) (x^2) x:=by
 convert! ((hasDerivAt_id' x).fun_pow 3).div_const 3 using 1
 norm_num<;>ring
private lemma dfourth (x:ℝ):
   HasDerivAt (fun t:ℝ=>t^4/12) (x^3/3) x:=by
 convert! ((hasDerivAt_id' x).fun_pow 4).div_const 12 using 1
 norm_num<;>ring
private lemma dnumerator (x:ℝ):
   HasDerivAt (fun t:ℝ=>t*sinh t-2*(cosh t-1))
     (x*cosh x-sinh x) x:=by
 convert! ((hasDerivAt_id' x).mul (dsinh x)).sub
   (((dcosh x).sub_const 1).const_mul 2) using 1
 ring
private lemma cosh_mul_lower {x:ℝ} (hx:0≤x):
   x^3/3≤x*cosh x-sinh x:=by
 apply sub_nonneg.mp
 refine from_zero (fun t=>t*cosh t-sinh t-t^3/3)
   (fun t=>t*(sinh t-t)) (by simp) ?_ ?_ hx
 · intro t
   convert! (((hasDerivAt_id' t).mul (dcosh t)).sub (dsinh t)).sub (dthird t) using 1
   ring
 · exact fun t ht=>mul_nonneg ht (sub_nonneg.mpr (sinhAbove t ht))
private lemma numerator_lower {x:ℝ} (hx:0≤x):
   x^4/12≤x*sinh x-2*(cosh x-1):=by
 apply sub_nonneg.mp
 refine from_zero (fun t=>t*sinh t-2*(cosh t-1)-t^4/12)
   (fun t=>t*cosh t-sinh t-t^3/3) (by simp) ?_ ?_ hx
 · exact fun t=>(dnumerator t).sub (dfourth t)
 · exact fun _ ht=>sub_nonneg.mpr (cosh_mul_lower ht)
private lemma slope_numerator {x:ℝ} (hx:0≤x):
   x^5/60≤x*cosh x+2*x-3*sinh x:=by
 apply sub_nonneg.mp
 refine from_zero (fun t=>t*cosh t+2*t-3*sinh t-t^5/60)
   (fun t=>t*sinh t-2*(cosh t-1)-t^4/12) (by simp) ?_ ?_ hx
 · intro t
   have hd:HasDerivAt (fun u:ℝ=>u^5/60) (t^4/12) t:=by
     convert! ((hasDerivAt_id' t).fun_pow 5).div_const 60 using 1
     norm_num<;>ring
   convert! ((((hasDerivAt_id' t).mul (dcosh t)).add
     ((hasDerivAt_id' t).const_mul 2)).sub ((dsinh t).const_mul 3)).sub hd using 1
   ring
 · exact fun _ ht=>sub_nonneg.mpr (numerator_lower ht)
lemma v_eq_cosh (x:ℝ):v x=x^2/(2*(cosh x-1)):=by
 have he:exp x*exp (-x)=1:=by rw[←exp_add,add_neg_cancel,exp_zero]
 have h:(1-exp (-x))^2=2*(cosh x-1)*exp (-x):=by
   rw[cosh_eq]
   nlinarith only[he]
 unfold v
 rw[h,mul_div_mul_right _ _ (exp_pos (-x)).ne']
lemma v_pos {x:ℝ} (hx:0<x):0<v x:=by
 have hz:=gap_pos hx
 unfold v
 positivity
private lemma cosh_gap {x:ℝ} (hx:0<x):0<cosh x-1:=by
 have hp:=v_pos hx
 rw[v_eq_cosh] at hp
 by_contra h
 have hn:=le_of_not_gt h
 exact hp.not_ge (div_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
   (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn))
lemma v_deriv {x:ℝ} (hx:0<x):HasDerivAt v (-(x*g x)) x:=by
 have hc:=(cosh_gap hx).ne'
 have hd:=(dsq x).div (((dcosh x).sub_const 1).const_mul 2)
   (show 2*(cosh x-1)≠0 from mul_ne_zero (by norm_num) hc)
 rw[show v=(fun t:ℝ=>t^2/(2*(cosh t-1))) from funext v_eq_cosh]
 convert! hd using 1
 unfold g
 field_simp [hc]<;>ring
lemma g_deriv {x:ℝ} (hx:0<x):HasDerivAt g (gSlope x) x:=by
 have hc:=(cosh_gap hx).ne'
 have hd:HasDerivAt (fun t:ℝ=>2*(cosh t-1)^2)
     (4*(cosh x-1)*sinh x) x:=by
   convert! ((((dcosh x).sub_const 1).fun_pow 2).const_mul 2) using 1
   norm_num<;>ring
 have hn:2*(cosh x-1)^2≠0:=mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)
 have hs:sinh x^2=cosh x^2-1:=by rw[cosh_sq]; ring
 have hg:gSlope x=
     ((x*cosh x-sinh x)*(cosh x-1)-2*x*sinh x^2+
       4*(cosh x-1)*sinh x)/(2*(cosh x-1)^3):=by
   unfold gSlope
   rw[hs]
   field_simp [hc]<;>ring
 rw[hg]
 unfold g
 convert! (dnumerator x).div hd hn using 1
 field_simp [hc]<;>ring
lemma g_lower_v_sq {x:ℝ} (hx:0<x):v x^2/6≤g x:=by
 have hc:=(cosh_gap hx).ne'
 rw[v_eq_cosh]
 calc
   (x^2/(2*(cosh x-1)))^2/6=
       (x^4/12)/(2*(cosh x-1)^2):=by field_simp [hc]<;>ring
   _≤g x:=div_le_div_of_nonneg_right (numerator_lower hx.le) (by positivity)
lemma g_pos {x:ℝ} (hx:0<x):0<g x:=by
 have hp:=v_pos hx
 exact lt_of_lt_of_le (by positivity) (g_lower_v_sq hx)
lemma gSlope_neg {x:ℝ} (hx:0<x):gSlope x<0:=by
 have hp:0<x*cosh x+2*x-3*sinh x:=
   lt_of_lt_of_le (by positivity) (slope_numerator hx.le)
 have hc:=cosh_gap hx
 unfold gSlope
 exact div_neg_of_neg_of_pos (by linarith only[hp]) (by positivity)
lemma g_strictAnti:StrictAntiOn g (Ioi 0):=by
 refine strictAntiOn_of_deriv_neg (convex_Ioi _)
   (fun _ ht=>(g_deriv ht).continuousAt.continuousWithinAt) ?_
 intro t ht
 have hh:0<t:=interior_subset ht
 rw[(g_deriv hh).deriv]
 exact gSlope_neg hh
lemma g_antitone:AntitoneOn g (Ioi 0):=g_strictAnti.antitoneOn
lemma v_strictAnti:StrictAntiOn v (Ioi 0):=by
 refine strictAntiOn_of_deriv_neg (convex_Ioi _)
   (fun _ ht=>(v_deriv ht).continuousAt.continuousWithinAt) ?_
 intro t ht
 have hh:0<t:=interior_subset ht
 rw[(v_deriv hh).deriv]
 exact neg_neg_of_pos (mul_pos hh (g_pos hh))
lemma v_antitone:AntitoneOn v (Ioi 0):=v_strictAnti.antitoneOn
lemma v_le_one {x:ℝ} (hx:0<x):v x≤1:=by
 have ht:0<min x 1:=lt_min hx (by norm_num)
 have h₁:=min_le_right x (1:ℝ)
 exact (v_antitone ht hx (min_le_left _ _)).trans
   (v_le_one_of_upper (v_bounds ht (by linarith)).2)
lemma v_double {x:ℝ} (hx:0<x):v (2*x)=(x/sinh x)^2:=by
 have hs:sinh x≠0:=(hx.trans_le (sinhAbove x hx.le)).ne'
 have h:cosh (2*x)-1=2*sinh x^2:=by
   rw[two_mul,cosh_add,←pow_two (cosh x),cosh_sq]
   ring
 rw[v_eq_cosh,h]
 field_simp [hs]<;>ring
lemma v_add_le {x y:ℝ} (hx:0<x) (hy:0<y):
   v (x+y)≤v x*v y:=by
 suffices h:∀u w:ℝ,0<u→0<w→
     v (2*(u+w))≤v (2*u)*v (2*w) by
   have ht:=h (x/2) (y/2) (by positivity) (by positivity)
   rw[show 2*(x/2+y/2)=x+y by ring,
     show 2*(x/2)=x by ring,show 2*(y/2)=y by ring] at ht
   exact ht
 intro u w hu hw
 have su:=hu.trans_le (sinhAbove u hu.le)
 have sw:=hw.trans_le (sinhAbove w hw.le)
 have suw:=(add_pos hu hw).trans_le (sinhAbove (u+w) (add_pos hu hw).le)
 have au:sinh u≤u*cosh u:=by
   linarith only[cosh_mul_lower hu.le,show 0≤u^3 by positivity]
 have aw:sinh w≤w*cosh w:=by
   linarith only[cosh_mul_lower hw.le,show 0≤w^3 by positivity]
 rw[v_double (add_pos hu hw),v_double hu,v_double hw,←mul_pow]
 refine pow_le_pow_left₀ (by positivity) ?_ 2
 rw[div_mul_div_comm,div_le_div_iff₀ suw (mul_pos su sw),sinh_add]
 nlinarith only[mulR au (mul_pos hw sw).le,
   mulR aw (mul_pos hu su).le]
private lemma numerator_upper {x:ℝ} (hx:0≤x):
   6*(x*sinh x-2*(cosh x-1))≤x^2*(cosh x-1):=by
 have h₂:∀t:ℝ,0≤t→0≤(t^2+2)*cosh t-2*t*sinh t-2:=by
   intro t ht
   refine from_zero (fun u=>(u^2+2)*cosh u-2*u*sinh u-2)
     (fun u=>u^2*sinh u) (by simp) ?_ ?_ ht
   · intro u
     convert! ((((dsq u).add_const 2).mul (dcosh u)).sub
       (((hasDerivAt_id' u).const_mul 2).mul (dsinh u))).sub_const 2 using 1
     ring
   · exact fun u hu=>mul_nonneg (sq_nonneg u) (hu.trans (sinhAbove u hu))
 have h₁:∀t:ℝ,0≤t→
     0≤(t^2+6)*sinh t-4*t*cosh t-2*t:=by
   intro t ht
   refine from_zero (fun u=>(u^2+6)*sinh u-4*u*cosh u-2*u)
     (fun u=>(u^2+2)*cosh u-2*u*sinh u-2) (by simp) ?_ h₂ ht
   intro u
   convert! ((((dsq u).add_const 6).mul (dsinh u)).sub
     (((hasDerivAt_id' u).const_mul 4).mul (dcosh u))).sub
       ((hasDerivAt_id' u).const_mul 2) using 1
   ring
 apply sub_nonneg.mp
 refine from_zero (fun u=>u^2*(cosh u-1)-6*(u*sinh u-2*(cosh u-1)))
   (fun u=>(u^2+6)*sinh u-4*u*cosh u-2*u) (by simp) ?_ h₁ hx
 intro u
 convert! ((dsq u).mul ((dcosh u).sub_const 1)).sub
   ((dnumerator u).const_mul 6) using 1
 ring
lemma g_le_v_div_six {x:ℝ} (hx:0<x):g x≤v x/6:=by
 have hc:=cosh_gap hx
 rw[v_eq_cosh]
 unfold g
 calc
   _≤(x^2*(cosh x-1)/6)/(2*(cosh x-1)^2):=
     div_le_div_of_nonneg_right (by linarith only[numerator_upper hx.le]) (by positivity)
   _=x^2/(2*(cosh x-1))/6:=by field_simp<;>ring
lemma g_le_sixth {x:ℝ} (hx:0<x):g x≤1/6:=
 (g_le_v_div_six hx).trans (div_le_div_of_nonneg_right (v_le_one hx) (by norm_num))
lemma v_scaled_mono:MonotoneOn (fun x=>exp (x^2/12)*v x) (Ioi 0):=by
 refine monoFrom (f':=fun x=>exp (x^2/12)*x*(v x/6-g x))
   (convex_Ioi _) ?_ ?_
 · intro x hx
   convert! ((dsq x).div_const 12).exp.mul (v_deriv hx) using 1
   ring
 · intro x hx
   exact mul_nonneg (mul_nonneg (exp_pos _).le (le_of_lt hx))
     (sub_nonneg.mpr (g_le_v_div_six hx))
private lemma mono_floor {f:ℝ→ℝ} {a:ℝ} (hm:MonotoneOn f (Ioi 0))
   (hl:∀t:ℝ,0<t→t≤1→a-t^2/12≤f t)
   {x:ℝ} (hx:0<x):a≤f x:=by
 by_contra h
 have he:=lt_of_not_ge h
 let t:=min x (min 1 (a-f x))
 have ht:0<t:=lt_min hx (lt_min (by norm_num) (sub_pos.mpr he))
 have ht₁:t≤1:=(min_le_right x (min 1 (a-f x))).trans (min_le_left _ _)
 have ht₂:t≤a-f x:=(min_le_right x (min 1 (a-f x))).trans (min_le_right _ _)
 have htx:t≤x:=min_le_left _ _
 have hsq:t^2≤t:=by
   simpa only[pow_two,mul_one] using (mulL ht₁ ht.le)
 linarith only[he,ht₂,hsq,(hl t ht ht₁).trans (hm ht hx htx)]
private lemma le_exp_mul {u c:ℝ} (hu:0≤u) (hc:0≤c):
   c≤exp u*c:=by
 have h:1≤exp u:=by linarith only[hu,add_one_le_exp u]
 exact le_mul_of_one_le_left hc h
lemma v_exp_lower {x:ℝ} (hx:0<x):exp (-(x^2/12))≤v x:=by
 have hb:1≤exp (x^2/12)*v x:=by
   refine mono_floor v_scaled_mono ?_ hx
   intro t ht ht'
   exact (v_bounds ht (by linarith)).1.trans (le_exp_mul (by positivity) (v_nonneg t))
 rw[exp_neg,←one_div]
 exact (div_le_iff₀ (exp_pos _)).mpr (by rwa[mul_comm] at hb)
lemma v_lower {x:ℝ} (hx:0<x):1-x^2/12≤v x:=by
 exact le_trans (by linarith only[add_one_le_exp (-(x^2/12))]) (v_exp_lower hx)
end GW.GeoTail
end
section
namespace GW.GeoTail
open Finset Real
open Set (Icc)
open GW.Tilt
private def junction (c x:ℝ):ℝ:=v x+g c*x^2/2
private lemma junction_deriv (c:ℝ) {x:ℝ} (hx:0<x):
   HasDerivAt (junction c) (x*(g c-g x)) x:=by
 have hd:HasDerivAt (fun u:ℝ=>u^2) (2*x) x:=by
   convert! (hasDerivAt_id' x).fun_pow 2 using 1
   norm_num
 unfold junction
 convert! (v_deriv hx).add ((hd.const_mul (g c)).div_const 2) using 1
 ring
lemma v_secant {x y:ℝ} (hx:0<x) (hxy:x≤y):
   (y^2-x^2)*g y/2≤v x-v y∧
   v x-v y≤(y^2-x^2)*g x/2:=by
 have hy:=hx.trans_le hxy
 have h₁:MonotoneOn (fun u=>-junction y u) (Icc x y):=by
   refine monoFrom (f':=fun u=>-(u*(g y-g u))) (convex_Icc x y) ?_ ?_
   · exact fun _ hu=>(junction_deriv y (hx.trans_le hu.1)).neg
   · intro u hu
     have hp:=hx.trans_le hu.1
     exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp.le
       (sub_nonpos.mpr (g_antitone hp hy hu.2)))
 have h₂:MonotoneOn (junction x) (Icc x y):=by
   refine monoFrom (f':=fun u=>u*(g x-g u)) (convex_Icc x y) ?_ ?_
   · exact fun _ hu=>junction_deriv x (hx.trans_le hu.1)
   · intro u hu
     have hp:=hx.trans_le hu.1
     exact mul_nonneg hp.le (sub_nonneg.mpr (g_antitone hx hp hu.1))
 have hleft:=h₁ (show x∈Icc x y from ⟨le_rfl,hxy⟩)
   (show y∈Icc x y from ⟨hxy,le_rfl⟩) hxy
 have hright:=h₂ (show x∈Icc x y from ⟨le_rfl,hxy⟩)
   (show y∈Icc x y from ⟨hxy,le_rfl⟩) hxy
 change -junction y x≤-junction y y at hleft
 unfold junction at hleft hright
 constructor
 · nlinarith only[hleft]
 · nlinarith only[hright]
private lemma sq_gap_nonneg {x y:ℝ} (hx:0<x) (hxy:x≤y):
   0≤y^2-x^2:=sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2)
private lemma secant_adjacent {x y z:ℝ} (hx:0<x) (hxy:x≤y)
   (hyz:y≤z):
   (v y-v z)*(y^2-x^2)≤(v x-v y)*(z^2-y^2):=by
 have hy:=hx.trans_le hxy
 calc
   _≤((z^2-y^2)*g y/2)*(y^2-x^2):=
     mulR (v_secant hy hyz).2 (sq_gap_nonneg hx hxy)
   _=((y^2-x^2)*g y/2)*(z^2-y^2):=by ring
   _≤_:=mulR (v_secant hx hxy).1 (sq_gap_nonneg hy hyz)
lemma v_secant_compare {a b c d:ℝ} (ha:0<a) (hab:a<b)
   (hac:a≤c) (hbd:b≤d) (hcd:c≤d):
   (v c-v d)*(b^2-a^2)≤(v a-v b)*(d^2-c^2):=by
 have had:=hab.trans_le hbd
 have hp:0<d^2-a^2:=by
   rw[show d^2-a^2=(d-a)*(d+a) by ring]
   exact mul_pos (sub_pos.mpr had) (add_pos (ha.trans had) ha)
 have h₁:(v c-v d)*(d^2-a^2)≤(v a-v d)*(d^2-c^2):=by
   nlinarith only[secant_adjacent ha hac hcd]
 have h₂:(v a-v d)*(b^2-a^2)≤(v a-v b)*(d^2-a^2):=by
   nlinarith only[secant_adjacent ha hab.le hbd]
 refine le_of_mul_le_mul_right ?_ hp
 calc
   _=((v c-v d)*(d^2-a^2))*(b^2-a^2):=by ring
   _≤((v a-v d)*(d^2-c^2))*(b^2-a^2):=
     mulR h₁ (sq_gap_nonneg ha hab.le)
   _=((v a-v d)*(b^2-a^2))*(d^2-c^2):=by ring
   _≤((v a-v b)*(d^2-a^2))*(d^2-c^2):=
     mulR h₂ (sq_gap_nonneg (ha.trans_le hac) hcd)
   _=_:=by ring
def rowVarScaled (M N:ℕ) (t:ℝ):ℝ:=
 ∑i∈range M,(v (((i:ℝ)+1)*t)-v ((N:ℝ)*t+((i:ℝ)+1)*t))
def rowShape (M N:ℕ):ℝ:=(M:ℝ)*N*((M:ℝ)+N+1)
def rowVariance (M N:ℕ) (t:ℝ):ℝ:=
 if t=0 then rowShape M N/12 else rowVarScaled M N t/t^2
def sigmaP (p M N:ℕ) (t:ℝ):ℝ:=sqrt ((p:ℝ)*rowVariance M N t)
private def cell (N:ℕ) (t:ℝ) (i:ℕ):ℝ:=
 v (((i:ℝ)+1)*t)-v ((N:ℝ)*t+((i:ℝ)+1)*t)
private def weight (N i:ℕ):ℝ:=
 ((N:ℝ)+((i:ℝ)+1))^2-((i:ℝ)+1)^2
private lemma weight_sum (M N:ℕ):
   (∑i∈range M,weight N i)=rowShape M N:=by
 induction M with
 | zero=>simp[rowShape]
 | succ M ih=>
   rw[sum_range_succ,ih]
   unfold rowShape weight
   rw[Nat.cast_succ]
   ring
private lemma cell_compare {N i j:ℕ} {t:ℝ} (hN:0<N) (ht:0<t)
   (hij:i≤j):
   cell N t j*weight N i≤cell N t i*weight N j:=by
 have hn:0<(N:ℝ):=Nat.cast_pos.mpr hN
 have hi:0<((i:ℝ)+1)*t:=by positivity
 have hp:=mul_pos hn ht
 have hil:((i:ℝ)+1)*t≤((j:ℝ)+1)*t:=
   mulR (add_le_add (Nat.cast_le.mpr hij) le_rfl) ht.le
 have h:=v_secant_compare hi (lt_add_of_pos_left _ hp) hil
   (add_le_add le_rfl hil) (le_add_of_nonneg_left hp.le)
 refine le_of_mul_le_mul_right ?_ (pow_pos ht 2)
 unfold cell weight
 convert! h using 1<;>ring
lemma rowShape_pos {M N:ℕ} (hM:0<M) (hN:0<N):0<rowShape M N:=by
 have hm:0<(M:ℝ):=Nat.cast_pos.mpr hM
 have hn:0<(N:ℝ):=Nat.cast_pos.mpr hN
 unfold rowShape
 positivity
lemma rowVarScaled_pos {M N:ℕ} {t:ℝ} (hM:0<M) (hN:0<N)
   (ht:0<t):0<rowVarScaled M N t:=by
 have hn:0<(N:ℝ):=Nat.cast_pos.mpr hN
 unfold rowVarScaled
 refine sum_pos ?_ ⟨0,mem_range.mpr hM⟩
 intro i _
 have hi:0<((i:ℝ)+1)*t:=by positivity
 exact sub_pos.mpr (v_strictAnti hi (add_pos (mul_pos hn ht) hi)
   (lt_add_of_pos_left _ (mul_pos hn ht)))
private lemma row_prefix (M N:ℕ) (t:ℝ):
   rowVarScaled M N t=
     (∑i∈range M,v (((i:ℝ)+1)*t))+
     (∑i∈range N,v (((i:ℝ)+1)*t)) -
     (∑i∈range (N+M),v (((i:ℝ)+1)*t)):=by
 have h:(∑i∈range M,v ((N:ℝ)*t+((i:ℝ)+1)*t))=
     ∑i∈range M,v ((((N+i:ℕ):ℝ)+1)*t):=by
   refine sum_congr rfl ?_
   intro i _
   rw[Nat.cast_add,show ((N:ℝ)+i+1)*t=
       (N:ℝ)*t+((i:ℝ)+1)*t by ring]
 unfold rowVarScaled
 rw[sum_sub_distrib,h,sum_range_add (fun i:ℕ=>v (((i:ℝ)+1)*t)) N M]
 ring
lemma rowVarScaled_symm (M N:ℕ) (t:ℝ):
   rowVarScaled M N t=rowVarScaled N M t:=by
 rw[row_prefix M N,row_prefix N M,Nat.add_comm N M,add_comm
   (∑i∈range M,v (((i:ℝ)+1)*t))]
private lemma rowShape_symm (M N:ℕ):rowShape M N=rowShape N M:=by
 unfold rowShape
 ring
lemma rowVarScaled_compare_left {M L N:ℕ} {t:ℝ} (hN:0<N)
   (ht:0<t) (hML:M≤L):
   rowVarScaled L N t*rowShape M N≤rowVarScaled M N t*rowShape L N:=by
 suffices h:∀d:ℕ,rowVarScaled (M+d) N t*rowShape M N≤
     rowVarScaled M N t*rowShape (M+d) N by
   obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hML
   exact h d
 intro d
 induction d with
 | zero=>exact le_rfl
 | succ d ih=>
   have hstep:cell N t (M+d)*rowShape M N≤
       rowVarScaled M N t*weight N (M+d):=by
     rw[←weight_sum]
     change cell N t (M+d)*(∑i∈range M,weight N i)≤
       (∑i∈range M,cell N t i)*weight N (M+d)
     rw[Finset.mul_sum,Finset.sum_mul]
     refine sum_le_sum ?_
     intro i hi
     exact cell_compare hN ht ((mem_range.mp hi).le.trans (Nat.le_add_right _ _))
   have hs:rowVarScaled (M+d+1) N t=
       rowVarScaled (M+d) N t+cell N t (M+d):=by
     unfold rowVarScaled cell
     rw[sum_range_succ]
   have hw:rowShape (M+d+1) N=
       rowShape (M+d) N+weight N (M+d):=by
     rw[←weight_sum,sum_range_succ,weight_sum]
   rw[Nat.add_succ,hs,hw,add_mul,mul_add]
   exact add_le_add ih hstep
lemma rowVarScaled_compare {M N L R:ℕ} {t:ℝ}
   (hM:0<M) (hN:0<N) (ht:0<t) (hML:M≤L) (hNR:N≤R):
   rowVarScaled L R t*rowShape M N≤rowVarScaled M N t*rowShape L R:=by
 have hL:=hM.trans_le hML
 have h₁:=rowVarScaled_compare_left hN ht hML
 have h₂:=rowVarScaled_compare_left hL ht hNR
 rw[rowVarScaled_symm R L,rowVarScaled_symm N L,rowShape_symm R L,
   rowShape_symm N L] at h₂
 refine le_of_mul_le_mul_right ?_ (rowShape_pos hL hN)
 calc
   _=rowVarScaled L R t*rowShape L N*rowShape M N:=by ring
   _≤rowVarScaled L N t*rowShape L R*rowShape M N:=
     mulR h₂ (rowShape_pos hM hN).le
   _=rowVarScaled L N t*rowShape M N*rowShape L R:=by ring
   _≤rowVarScaled M N t*rowShape L N*rowShape L R:=
     mulR h₁ (rowShape_pos hL (hN.trans_le hNR)).le
   _=_:=by ring
lemma rowShape_cube (a c:ℕ) {j k:ℕ} (hjk:j≤k):
   (j:ℝ)^3*rowShape (k*a) (k*c)≤
     (k:ℝ)^3*rowShape (j*a) (j*c):=by
 have h:(j:ℝ)≤k:=Nat.cast_le.mpr hjk
 apply sub_nonneg.mp
 unfold rowShape
 simp only[Nat.cast_mul]
 calc
   0≤(j:ℝ)^2*(k:ℝ)^2*a*c*((k:ℝ)-j):=
     mul_nonneg (by positivity) (sub_nonneg.mpr h)
   _=_:=by ring
lemma rowVarScaled_cube {j k a c:ℕ} {t:ℝ} (hj:0<j) (hjk:j≤k)
   (ha:0<a) (hc:0<c) (ht:0<t):
   (j:ℝ)^3*rowVarScaled (k*a) (k*c) t≤
     (k:ℝ)^3*rowVarScaled (j*a) (j*c) t:=by
 have hja:=Nat.mul_pos hj ha
 have hjc:=Nat.mul_pos hj hc
 have h:=rowVarScaled_compare hja hjc ht
   (Nat.mul_le_mul_right a hjk) (Nat.mul_le_mul_right c hjk)
 refine le_of_mul_le_mul_right ?_ (rowShape_pos hja hjc)
 calc
   _=(j:ℝ)^3*(rowVarScaled (k*a) (k*c) t*
       rowShape (j*a) (j*c)):=by ring
   _≤(j:ℝ)^3*(rowVarScaled (j*a) (j*c) t*
       rowShape (k*a) (k*c)):=mulL h (by positivity)
   _=rowVarScaled (j*a) (j*c) t*
       ((j:ℝ)^3*rowShape (k*a) (k*c)):=by ring
   _≤rowVarScaled (j*a) (j*c) t*
       ((k:ℝ)^3*rowShape (j*a) (j*c)):=
     mulL (rowShape_cube a c hjk) (rowVarScaled_pos hja hjc ht).le
   _=_:=by ring
lemma rowVariance_zero (M N:ℕ):
   rowVariance M N 0=(M:ℝ)*N*((M:ℝ)+N+1)/12:=by
 rw[rowVariance,if_pos rfl,rowShape]
lemma rowVariance_mul_sq (M N:ℕ) {t:ℝ} (ht:0<t):
   t^2*rowVariance M N t=rowVarScaled M N t:=by
 rw[rowVariance,if_neg ht.ne']
 field_simp
lemma rowVariance_pos {M N:ℕ} {t:ℝ} (hM:0<M) (hN:0<N)
   (ht:0≤t):0<rowVariance M N t:=by
 rcases ht.eq_or_lt with he | hp
 · subst t
   rw[rowVariance,if_pos rfl]
   exact div_pos (rowShape_pos hM hN) (by norm_num)
 · rw[rowVariance,if_neg hp.ne']
   exact div_pos (rowVarScaled_pos hM hN hp) (pow_pos hp 2)
lemma rowVariance_cube {j k a c:ℕ} {t:ℝ} (hj:0<j) (hjk:j≤k)
   (ha:0<a) (hc:0<c) (ht:0≤t):
   (j:ℝ)^3*rowVariance (k*a) (k*c) t≤
     (k:ℝ)^3*rowVariance (j*a) (j*c) t:=by
 rcases ht.eq_or_lt with he | hp
 · subst t
   rw[rowVariance,rowVariance,if_pos rfl,if_pos rfl,←mul_div_assoc,←mul_div_assoc]
   exact div_le_div_of_nonneg_right (rowShape_cube a c hjk) (show (0:ℝ)≤12 by norm_num)
 · simp only[rowVariance,if_neg hp.ne',←mul_div_assoc]
   exact div_le_div_of_nonneg_right (rowVarScaled_cube hj hjk ha hc hp) (sq_nonneg t)
lemma sigmaP_pos {p M N:ℕ} {t:ℝ} (hp:0<p) (hM:0<M)
   (hN:0<N) (ht:0≤t):0<sigmaP p M N t:=
 Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.mpr hp) (rowVariance_pos hM hN ht))
lemma sigmaP_sq (p:ℕ) {M N:ℕ} {t:ℝ} (hM:0<M)
   (hN:0<N) (ht:0≤t):
   sigmaP p M N t^2=(p:ℝ)*rowVariance M N t:=
 Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg p) (rowVariance_pos hM hN ht).le)
lemma sigmaP_compare {j k a c:ℕ} {t:ℝ}
   (hj:0<j) (hjk:j≤k) (ha:0<a) (hc:0<c) (ht:0≤t):
   (j:ℝ)*sigmaP j (k*a) (k*c) t≤
     (k:ℝ)*sigmaP k (j*a) (j*c) t:=by
 have hk:=hj.trans_le hjk
 have hja:=Nat.mul_pos hj ha
 have hjc:=Nat.mul_pos hj hc
 have hka:=Nat.mul_pos hk ha
 have hkc:=Nat.mul_pos hk hc
 have hs:((j:ℝ)*sigmaP j (k*a) (k*c) t)^2≤
     ((k:ℝ)*sigmaP k (j*a) (j*c) t)^2:=by
   rw[mul_pow,mul_pow,sigmaP_sq j hka hkc ht,sigmaP_sq k hja hjc ht]
   convert! rowVariance_cube hj hjk ha hc ht using 1<;>ring
 have hr:0<(k:ℝ)*sigmaP k (j*a) (j*c) t:=
   mul_pos (Nat.cast_pos.mpr hk) (sigmaP_pos hk hja hjc ht)
 by_contra h
 have hlt:=lt_of_not_ge h
 nlinarith only[hs,mul_pos (sub_pos.mpr hlt) (add_pos (hr.trans hlt) hr)]
lemma sigmaP_ratio {j k a c:ℕ} {t:ℝ}
   (hj:0<j) (hjk:j≤k) (ha:0<a) (hc:0<c) (ht:0≤t):
   sigmaP j (k*a) (k*c) t/sigmaP k (j*a) (j*c) t≤
     (k:ℝ)/j:=by
 have hr:=sigmaP_pos (hj.trans_le hjk) (Nat.mul_pos hj ha) (Nat.mul_pos hj hc) ht
 rw[div_le_div_iff₀ hr (Nat.cast_pos.mpr hj),mul_comm _ (j:ℝ)]
 exact sigmaP_compare hj hjk ha hc ht
end GW.GeoTail
end
section
namespace GW.Row
open Finset Real GW.GeoTail
lemma gap_v (m:ℕ) {t:ℝ} (ht:0<t):
   (m:ℝ)^2*((exp (-t))^m/(1-(exp (-t))^m)^2)=
     v ((m:ℝ)*t)/t^2:=by
 rw[v,←Real.exp_nat_mul,mul_neg,mul_pow]
 rw[div_right_comm _ _ (t^2),mul_assoc,mul_div_assoc,
   mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')]
 ring
lemma grid_variance_formula (m n:ℕ) {t:ℝ} (ht:0≤t):
   variance m n (exp (-t))=rowVariance m n t:=by
 rcases ht.eq_or_lt with he | ht
 · subst t
   rw[neg_zero,exp_zero,grid_variance_uniform,rowVariance_zero]
 have hq:=exp_pos (-t)
 have hq1:exp (-t)<1:=exp_lt_one_iff.mpr (by linarith)
 rw[grid_va,rowVariance,if_neg ht.ne',rowVarScaled,sum_fraction]
 apply sum_congr rfl
 intro i _
 rw[geomVa_posTilt _ (Nat.succ_pos _) hq hq1,geomVa_posTilt _ (Nat.succ_pos _) hq hq1,
   gap_v _ ht,gap_v _ ht]
 push_cast
 rw[add_assoc (n:ℝ),add_mul (n:ℝ)]
 ring
lemma sigma_sq (p:ℕ) {m n:ℕ} {t:ℝ}
   (hm:0<m) (hn:0<n) (ht:0≤t):
   sigmaP p m n t^2=(p:ℝ)*variance m n (exp (-t)):=by
 rw[grid_variance_formula m n ht,sigmaP_sq p hm hn ht]
lemma gamma_sq (p:ℕ) {m n:ℕ} {t:ℝ}
   (hm:0<m) (hn:0<n) (ht:0<t):
   (t*sigmaP p m n t)^2=(p:ℝ)*rowVarScaled m n t:=by
 rw[mul_pow,sigmaP_sq p hm hn ht.le,mul_left_comm,rowVariance_mul_sq _ _ ht]
end GW.Row
end
section
namespace GW.Row
open Finset Real GW.Cycle GW.GeoTail
def scaledArc (m n p i:ℕ) (t x:ℝ):ℝ:=
 sigmaP p m n t*arc m n p i (exp (-t)) (x/sigmaP p m n t)
def scaledSlope (m n p i:ℕ) (t x:ℝ):ℝ:=
 let θ:=x/sigmaP p m n t
 (wave (exp (-t)) n m θ^p*Fourier.cis (-(i:ℝ)*θ)).re
lemma scaled_zero (m n p i:ℕ) (t:ℝ):
   scaledArc m n p i t 0=0:=by
 rw[scaledArc,zero_div,arc_zero,mul_zero]
lemma scaled_deriv {m n p:ℕ} (i:ℕ) {t:ℝ}
   (hr:0<sigmaP p m n t) (x:ℝ):
   HasDerivAt (scaledArc m n p i t) (scaledSlope m n p i t x) x:=by
 let r:=sigmaP p m n t
 have h:=((arc_deriv m n p i (exp (-t)) (x/r)).comp x
   ((hasDerivAt_id' x).div_const r)).const_mul r
 convert! h using 1
 change scaledSlope m n p i t x=r*(scaledSlope m n p i t x*(1/r))
 have hr':0<r:=hr
 field_simp
lemma scaled_abs (m n p i:ℕ) (t x:ℝ):
   |scaledSlope m n p i t x|≤‖wave (exp (-t)) n m (x/sigmaP p m n t)‖^p:=
 arc_bound _ _ _ _ _ _
lemma scaled_pi {m n p i:ℕ} {t:ℝ}
   (hr:0<sigmaP p m n t) (hi:i≤p*(m*n)):
   scaledArc m n p i t (π*sigmaP p m n t)=
     sigmaP p m n t*(prob (box m n^p) (exp (-t)) i*π):=by
 rw[scaledArc,mul_div_cancel_right₀ _ hr.ne',arc_pi _ _ _ _ _ hi]
lemma scaled_at_mean {m n p i:ℕ} {t:ℝ} (hm:0<m) (hn:0<n)
   (hp:4≤p) (ht:0≤t) (hmean:(p:ℝ)*mean m n (exp (-t))=i):
   0.99≤scaledArc m n p i t (7/4):=
 arc_at_mean m n p i hp (exp_pos _) (sigmaP_pos (by omega) hm hn ht)
   (sigma_sq p hm hn ht) hmean
lemma scaled_span (m n p i:ℕ) (t a b:ℝ) (hr:0<sigmaP p m n t):
   |scaledArc m n p i t (b*sigmaP p m n t) -
     scaledArc m n p i t (a*sigmaP p m n t)|=
     sigmaP p m n t*|arc m n p i (exp (-t)) b-arc m n p i (exp (-t)) a|:=by
 rw[scaledArc,scaledArc,mul_div_cancel_right₀ _ hr.ne',
   mul_div_cancel_right₀ _ hr.ne',←mul_sub,abs_mul,abs_of_pos hr]
end GW.Row
end
section
namespace GW.Row
open Finset Real GW.Cycle GW.Fourier
section
variable {K:Type} [Field K]
def qNum (z:K) (m:ℕ):K:=∑i∈range m,z^i
lemma qNum_add (z:K) (m n:ℕ):
   qNum z (m+n)=qNum z m+z^m*qNum z n:=by
 rw[qNum,qNum,qNum,sum_range_add,Finset.mul_sum]
 simp only[pow_add]
lemma qNum_gap (z:K) (m:ℕ):
   qNum z m*(1-z)=1-z^m:=by
 induction m with
 | zero=>simp[qNum]
 | succ m ih=>
   rw[show qNum z (m+1)=qNum z m+z^m by exact sum_range_succ _ m,
     add_mul,ih,pow_succ]
   ring
lemma qNum_product [CharZero K] (z:K) (m n:ℕ):
   series (geom z n) m*(∏ i∈range m,qNum z (i+1))=
     ∏ i∈range m,qNum z (n+i+1):=by
 induction m generalizing n with
 | zero=>simp[series_zero]
 | succ m ih=>
   induction n with
   | zero=>simp[series_geom_zero]
   | succ n hin=>
     have hp:(∏ i∈range (m+1),qNum z (n+i+1))=
         (∏ i∈range m,qNum z (n+1+i+1))*qNum z (n+1):=by
       rw[prod_range_succ']
       rw[Nat.add_zero]
       congr 1
       exact prod_congr rfl fun i _=>congrArg (qNum z) (by omega)
     rw[series_geom_step,add_mul,mul_assoc (z^(m+1)),hin,hp,prod_range_succ,
       ←mul_assoc,ih,prod_range_succ,show n+1+m+1=m+1+(n+1) by omega,
       qNum_add z (m+1) (n+1)]
     ring
end
def numNorm (q θ:ℝ) (i:ℕ):=‖qNum (spin q θ) i‖/‖qNum q i‖
lemma wave_product (q θ:ℝ) (m n:ℕ):
   ‖wave q n m θ‖*(∏ i∈range m,numNorm q θ (i+1))=
     ∏ i∈range m,numNorm q θ (n+i+1):=by
 unfold wave numNorm
 rw[norm_div,Complex.norm_real,prod_div_distrib,prod_div_distrib,div_mul_div_comm,
   ←norm_prod,←norm_prod,←norm_prod,←norm_prod,
   ←norm_mul,←norm_mul,qNum_product,qNum_product]
lemma wave_sq_product (q θ:ℝ) (m n:ℕ):
   ‖wave q n m θ‖^2*(∏ i∈range m,(numNorm q θ (i+1))^2)=
     ∏ i∈range m,(numNorm q θ (n+i+1))^2:=by
 have h:=congrArg (fun x:ℝ=>x^2) (wave_product q θ m n)
 simpa only[mul_pow,prod_pow] using h
lemma wave_sq_scaled (q θ:ℝ) (m n:ℕ) (B:ℕ→ℝ)
   (hB:∀i,0< i→numNorm q θ i^2*B 1=B i):
   ‖wave q n m θ‖^2*(∏ i∈range m,B (i+1))=∏ i∈range m,B (n+i+1):=by
 have h:=congrArg (fun x:ℝ=>x*(∏ _i∈range m,B 1)) (wave_sq_product q θ m n)
 rw[mul_assoc,←prod_mul_distrib,←prod_mul_distrib] at h
 simpa only[hB _ (Nat.succ_pos _)] using h
lemma spin_gap_norm (q θ:ℝ) (i:ℕ):
   ‖1-spin q θ^i‖^2=
     (1-q^i)^2+4*q^i*(sin ((i:ℝ)*θ/2))^2:=by
 have hx:spin q θ^i=(↑(q^i):ℂ)*cis ((i:ℝ)*θ):=by
   change ((q:ℂ)*cis θ)^i=_
   rw[mul_pow,cis_pow,Complex.ofReal_pow]
 let x:=(i:ℝ)*θ
 have hh:cos x=1-2*(sin (x/2))^2:=by
   calc
     _=cos (2*(x/2)):=by rw[show 2*(x/2)=x by ring]
     _=_:=by rw[Real.cos_two_mul]; nlinarith[Real.sin_sq_add_cos_sq (x/2)]
 rw[hx,Complex.sq_norm,Complex.normSq_apply]
 simp only[Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
   Complex.re_ofReal_mul,Complex.im_ofReal_mul,re_cis,im_cis]
 change (1-q^i*cos x)*(1-q^i*cos x)+(0-q^i*sin x)*(0-q^i*sin x)=
   (1-q^i)^2+4*q^i*(sin (x/2))^2
 linear_combination (q^i)^2*Real.sin_sq_add_cos_sq x-2*q^i*hh
end GW.Row
section
namespace GW.PairModulus
open Real Set GW.GeoTail GW.Tilt
lemma exp_chord {u:ℝ} (hu:0≤u):(2-u)*exp u≤2+u:=by
 have hm:MonotoneOn (fun x:ℝ=>2+x-(2-x)*exp x) (Ici 0):=by
   apply monoFrom (f':=fun x=>1-(1-x)*exp x) (convex_Ici _)
   · intro x _
     have h:=hasDerivAt_id' x
     have h2:=hasDerivAt_const x (2:ℝ)
     convert! (h2.add h).sub ((h2.sub h).mul (hasDerivAt_exp x)) using 1
     simp only[Pi.sub_apply]
     ring
   · intro x _
     have he:=mulR (add_one_le_exp (-x)) (exp_pos x).le
     rw[←exp_add,neg_add_cancel,exp_zero] at he
     linarith only[he]
 have h:=hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hu) hu
 change 2+0-(2-0)*exp 0≤2+u-(2-u)*exp u at h
 rw[exp_zero] at h
 linarith only[h]
lemma v_secant {s x:ℝ} (hs:0<s) (hsx:s≤x):
   2*(v s-v x)≤(x^2-s^2)/12*(v s+v x):=by
 have hx:=hs.trans_le hsx
 let d:=(x^2-s^2)/12
 have hd:0≤d:=div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs.le hsx 2))
   (by norm_num)
 have h:v s≤exp d*v x:=by
   apply le_of_mul_le_mul_left _ (exp_pos (s^2/12))
   rw[←mul_assoc,←exp_add,show s^2/12+d=x^2/12 by unfold d; ring]
   exact v_scaled_mono hs hx hsx
 change 2*(v s-v x)≤d*(v s+v x)
 suffices hc:(2-d)*v s≤(2+d)*v x by linarith only[hc]
 rcases le_total d 2 with hd2 | hd2
 · refine (mulL h (sub_nonneg.mpr hd2)).trans ?_
   rw[←mul_assoc]
   exact mulR (exp_chord hd) (v_nonneg x)
 · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd2) (v_nonneg s))
     (mul_nonneg (by positivity) (v_nonneg x))
def H (x:ℝ):ℝ:=if x=0 then 1 else (sin (x/2)/(x/2))^2
lemma H_zero:H 0=1:=by simp[H]
lemma H_of_pos {x:ℝ} (hx:0<x):H x=(sin (x/2)/(x/2))^2:=by
 simp only[H,if_neg hx.ne']
lemma H_nonneg (x:ℝ):0≤H x:=by
 unfold H
 split
 · norm_num
 · exact sq_nonneg _
lemma H_pos {x:ℝ} (hx:0≤x) (hu:x<2*π):0<H x:=by
 rcases hx.eq_or_lt with hx | hx
 · rw[←hx,H_zero]
   norm_num
 rw[H_of_pos hx]
 have hsin:=Real.sin_pos_of_pos_of_lt_pi (show 0<x/2 by positivity)
   (by linarith only[hu])
 positivity
lemma H_lower {x:ℝ} (hx:0≤x):1-x^2/12≤H x:=by
 rcases hx.eq_or_lt with hx | hx
 · rw[←hx,H_zero]
   norm_num
 have ht:0<x/2:=by positivity
 have hl:=Trig.estimate_sin 1 (Trig.estimate_cos 1) (x/2) ht.le
 norm_num[Trig.sine,Trig.mon,Finset.sum_range_succ,Nat.factorial] at hl
 have hs:1-x^2/24≤sin (x/2)/(x/2):=by
   rw[le_div_iff₀ ht]
   linarith only[hl]
 rw[H_of_pos hx]
 linarith only[hs,sq_nonneg (sin (x/2)/(x/2)-1)]
lemma H_le_one {x:ℝ} (hx:0≤x) (hu:x≤2*π):H x≤1:=by
 rcases hx.eq_or_lt with hx | hx
 · rw[←hx,H_zero]
 have ht:0<x/2:=by positivity
 have hsin:=Real.sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith only[hu])
 have hl:=Trig.estimate_sin 0 (Trig.estimate_cos 0) (x/2) ht.le
 norm_num[Trig.sine,Trig.mon,Finset.sum_range_succ,Nat.factorial] at hl
 have hs:sin (x/2)/(x/2)≤1:=by
   rw[div_le_iff₀ ht]
   linarith only[hl]
 rw[H_of_pos hx]
 simpa only[one_pow] using pow_le_pow_left₀ (div_nonneg hsin ht.le) hs 2
private lemma sin_gap {z:ℝ} (hz:0≤z) (hz':z≤π):
   0≤sin z-z*cos z:=by
 have hm:MonotoneOn (fun u:ℝ=>sin u-u*cos u) (Icc 0 π):=by
   apply monoFrom (f':=fun u=>u*sin u) (convex_Icc _ _)
   · intro u _
     convert! (Trig.dsin u).sub ((hasDerivAt_id' u).mul (Trig.dcos u)) using 1
     ring
   · exact fun u hu=>mul_nonneg hu.1 (Real.sin_nonneg_of_mem_Icc hu)
 have h:=hm (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,Real.pi_pos.le⟩)
   (show z∈Icc 0 π from ⟨hz,hz'⟩) hz
 simpa only[sin_zero,zero_mul,sub_zero] using h
private lemma sin_gap_cubic {z:ℝ} (hz:0≤z) (hz':z≤π):
   0≤(1-z^2/3)*sin z-z*cos z:=by
 have hm:MonotoneOn (fun u:ℝ=>(1-u^2/3)*sin u-u*cos u)
     (Icc 0 π):=by
   apply monoFrom (f':=fun u=>u/3*(sin u-u*cos u)) (convex_Icc _ _)
   · intro u _
     have hd:=(hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_pow 2 u).div_const 3)
     convert! (hd.mul (Trig.dsin u)).sub ((hasDerivAt_id' u).mul (Trig.dcos u)) using 1
     norm_num<;>ring
   · exact fun u hu=>mul_nonneg (div_nonneg hu.1 (by norm_num)) (sin_gap hu.1 hu.2)
 have h:=hm (show (0:ℝ)∈Icc 0 π from ⟨le_rfl,Real.pi_pos.le⟩)
   (show z∈Icc 0 π from ⟨hz,hz'⟩) hz
 simpa only[sin_zero,mul_zero,zero_mul,sub_zero] using h
private lemma sinc_scaled {s z:ℝ} (hs:0<s) (hsz:s≤z) (hz:z≤π):
   exp (z^2/6)*(sin z/z)≤exp (s^2/6)*(sin s/s):=by
 have hm:MonotoneOn (fun u:ℝ=>-(exp (u^2/6)*(sin u/u))) (Icc s z):=by
   apply monoFrom (f':=fun u=>exp (u^2/6)/u^2*
     ((1-u^2/3)*sin u-u*cos u)) (convex_Icc _ _)
   · intro u hu
     have hu0:=hs.trans_le hu.1
     have hd:=((hasDerivAt_pow 2 u).div_const 6).exp
     have hq:=(Trig.dsin u).div (hasDerivAt_id' u) hu0.ne'
     convert! (hd.mul hq).neg using 1
     norm_num<;>field_simp<;>ring
   · intro u hu
     exact mul_nonneg (div_nonneg (exp_pos _).le (sq_nonneg _))
       (sin_gap_cubic (hs.le.trans hu.1) (hu.2.trans hz))
 exact neg_le_neg_iff.mp (hm (show s∈Icc s z from ⟨le_rfl,hsz⟩)
   (show z∈Icc s z from ⟨hsz,le_rfl⟩) hsz)
private lemma scaled_square {x:ℝ} (hx:0<x):
   (exp ((x/2)^2/6)*(sin (x/2)/(x/2)))^2=
     exp (x^2/12)*H x:=by
 rw[mul_pow,H_of_pos hx,pow_two (exp _),←exp_add]
 rw[show (x/2)^2/6+(x/2)^2/6=x^2/12 by ring]
lemma H_secant {s x:ℝ} (hs:0<s) (hsx:s≤x) (hx:x≤2*π):
   (1+(x^2-s^2)/12)*H x≤H s:=by
 have hx0:=hs.trans_le hsx
 have hhalf:x/2≤π:=by linarith only[hx]
 have hs0:0<s/2:=by positivity
 have hx2:0<x/2:=by positivity
 have hlo:=Real.sin_nonneg_of_nonneg_of_le_pi hx2.le hhalf
 have h:=pow_le_pow_left₀
   (mul_nonneg (exp_pos _).le (div_nonneg hlo hx2.le))
   (sinc_scaled hs0 (by linarith only[hsx]:s/2≤x/2) hhalf) 2
 rw[scaled_square hx0,scaled_square hs] at h
 have he:1+(x^2-s^2)/12≤exp ((x^2-s^2)/12):=by
   rw[add_comm]
   exact add_one_le_exp _
 refine (mulR he (H_nonneg x)).trans ?_
 apply le_of_mul_le_mul_left _ (exp_pos (s^2/12))
 rw[←mul_assoc,←exp_add,show s^2/12+(x^2-s^2)/12=x^2/12 by ring]
 exact h
lemma H_antitone:AntitoneOn H (Icc 0 (2*π)):=by
 intro s hs x hx hsx
 rcases hs.1.eq_or_lt with hz | hz
 · rw[←hz,H_zero]
   exact H_le_one hx.1 hx.2
 have hd:1≤1+(x^2-s^2)/12:=by
   linarith only[pow_le_pow_left₀ hz.le hsx 2]
 exact (le_mul_of_one_le_left (H_nonneg x) hd).trans (H_secant hz hsx hx.2)
end GW.PairModulus
end
section
namespace GW.PairModulus
open Real GW.GeoTail
lemma exp_of_chord {C D u:ℝ} (hD:0≤D) (hu:0≤u)
   (h:u*(D+C)≤2*(D-C)):C≤exp (-u)*D:=by
 have ha:(2+u)*C≤(2-u)*D:=by linarith only[h]
 have hb:C*exp u≤D:=by
   apply le_of_mul_le_mul_left _ (show 0<2+u by positivity)
   linarith only[mulR ha (exp_pos u).le,
     mulR (exp_chord hu) hD]
 rw[exp_neg,←div_eq_inv_mul,le_div_iff₀ (exp_pos u)]
 exact hb
private lemma initial_gap {h k Y K:ℝ} (hk:0≤k) (hY:0≤Y) (hK:0≤K)
   (hsec:(1+Y)*k≤h) (h₁:K*(1+Y/2)≤1):
   K*Y*(h+k)≤2*(h-k):=by
 have hdiff:0≤h-k:=by linarith only[hsec,mul_nonneg hY hk]
 have hstep:Y*(h+k)≤(2+Y)*(h-k):=by linarith only[hsec]
 linarith only[mulL hstep hK,mulR h₁ hdiff]
private lemma weighted_gap {A B h k Y K:ℝ}
   (hB:0≤B) (hBA:B≤A) (hA:A≤1) (hh:0≤h) (hk:0≤k)
   (hY:0≤Y) (hK:0≤K) (hsec:(1+Y)*k≤h)
   (h₁:K*(1+Y/2)≤1) (h₂:K*(1+Y*h/4)≤h):
   K*Y*(A+B)/2*(A*h+B*k)≤
     2*(A*h-B*k)-2*K*(A-B):=by
 have ha:=hB.trans hBA
 have hleft:=initial_gap hk hY hK hsec h₁
 have hright:K*Y*h/2≤2*(h-K):=by linarith only[h₂]
 have hsum:A+B≤2:=by linarith only[hBA,hA]
 calc
   _≤K*Y*((A+B)*h/2+B*k):=by
     apply le_of_eq_of_le
       (show K*Y*(A+B)/2*(A*h+B*k)=
         K*Y*((A+B)/2*(A*h+B*k)) by ring)
     apply mulL _ (mul_nonneg hK hY)
     linarith only[mulR hA (mul_nonneg (add_nonneg ha hB) hh),
       mulR hsum (mul_nonneg hB hk)]
   _≤_:=by
     linarith only[mulL hleft hB,
       mulL hright (sub_nonneg.mpr hBA)]
lemma factor_mul_le (A B h k t θ V Y K:ℝ)
   (hB:0≤B) (hBA:B≤A) (hA:A≤1) (hh:0≤h) (hk:0≤k)
   (hV:0≤V) (hY:0≤Y) (hK:0≤K)
   (htV:t^2*V=A-B) (hcap:2*θ^2*V≤Y*(A+B))
   (hsec:(1+Y)*k≤h)
   (h₁:K*(1+Y/2)≤1) (h₂:K*(1+Y*h/4)≤h):
   t^2+θ^2*(B*k)≤exp (-(K*θ^2*V))*(t^2+θ^2*(A*h)):=by
 have ha:=hB.trans hBA
 have hg:=weighted_gap hB hBA hA hh hk hY hK hsec h₁ h₂
 have hsum:=add_nonneg (mul_nonneg ha hh) (mul_nonneg hB hk)
 have hs:K*θ^2*V*(2*t^2+θ^2*(A*h+B*k))≤
     θ^2*(2*(A*h-B*k)):=by
   have hl:K*θ^2*V*(A*h+B*k)+2*K*(t^2*V)≤
       2*(A*h-B*k):=by
     rw[htV]
     linarith only[hg,mulL hcap (mul_nonneg hK hsum)]
   linarith only[mulL hl (sq_nonneg θ)]
 refine exp_of_chord (by positivity) (by positivity) ?_
 linarith only[hs]
lemma factor_ratio_le (A B h k t θ V Y K:ℝ)
   (hB:0≤B) (hBA:B≤A) (hA:A≤1) (hh:0≤h) (hk:0≤k)
   (hV:0≤V) (hY:0≤Y) (hK:0≤K)
   (htV:t^2*V=A-B) (hcap:2*θ^2*V≤Y*(A+B))
   (hsec:(1+Y)*k≤h)
   (h₁:K*(1+Y/2)≤1) (h₂:K*(1+Y*h/4)≤h):
   (t^2+θ^2*(B*k))/(t^2+θ^2*(A*h))≤
     exp (-(K*θ^2*V)):=by
 have ha:=hB.trans hBA
 have hd:0≤t^2+θ^2*(A*h):=by positivity
 rcases hd.eq_or_lt with he | hp
 · rw[←he,div_zero]
   exact (exp_pos _).le
 exact (div_le_iff₀ hp).mpr
   (factor_mul_le A B h k t θ V Y K hB hBA hA hh hk hV hY hK htV hcap hsec h₁ h₂)
def vAt (i t:ℝ):ℝ:=if t=0 then 1 else v (i*t)
def pairVar (i a t:ℝ):ℝ:=
 if t=0 then (a^2-i^2)/12 else (v (i*t)-v (a*t))/t^2
def pairY (i a θ:ℝ):ℝ:=θ^2*((a^2-i^2)/12)
def pairBase (i t θ:ℝ):ℝ:=t^2+θ^2*(vAt i t*H (i*θ))
lemma variance_facts (i a t:ℝ) (hi:0< i) (hia:i≤a) (ht:0≤t):
   0≤vAt a t∧vAt a t≤vAt i t∧vAt i t≤1∧
   0≤pairVar i a t∧t^2*pairVar i a t=vAt i t-vAt a t∧
   2*pairVar i a t≤(a^2-i^2)/12*(vAt i t+vAt a t):=by
 have hsq:=pow_le_pow_left₀ hi.le hia 2
 rcases ht.eq_or_lt with he | hp
 · subst t
   simp only[vAt,pairVar,if_true]
   refine ⟨by norm_num,le_rfl,le_rfl,?_,?_,?_⟩
   · linarith only[hsq]
   · ring
   · exact le_of_eq (by ring)
 have hit:=mul_pos hi hp
 have hat:=mul_pos (hi.trans_le hia) hp
 have hia':=mulR hia hp.le
 have hv:=v_antitone hit hat hia'
 simp only[vAt,pairVar,if_neg hp.ne']
 refine ⟨v_nonneg _,hv,v_le_one hit,div_nonneg (sub_nonneg.mpr hv) (sq_nonneg t),?_,?_⟩
 · field_simp
 · have h:=v_secant hit hia'
   rw[←mul_div_assoc,div_le_iff₀ (pow_pos hp 2)]
   linarith only[h]
lemma pairBase_pos {i t θ:ℝ} (hi:0< i) (ht:0≤t) (hθ:0<θ)
   (hu:i*θ≤π):0<pairBase i t θ:=by
 have h1:=H_pos (mul_pos hi hθ).le (by linarith only[hu,Real.pi_pos])
 have h2:0<vAt i t:=by
   rcases ht.eq_or_lt with he | hp
   · rw[vAt,if_pos he.symm]
     norm_num
   · rw[vAt,if_neg hp.ne']
     exact v_pos (mul_pos hi hp)
 unfold pairBase
 positivity
lemma pair_conditions (i a t θ:ℝ) (hi:0< i) (hia:i≤a)
   (ht:0≤t) (hθ:0≤θ) (hu:a*θ≤2*π):
   0≤pairY i a θ∧
   2*θ^2*pairVar i a t≤pairY i a θ*(vAt i t+vAt a t)∧
   (1+pairY i a θ)*H (a*θ)≤H (i*θ):=by
 have hs:=pow_le_pow_left₀ hi.le hia 2
 have hv:=(variance_facts i a t hi hia ht).2.2.2.2.2
 unfold pairY
 refine ⟨mul_nonneg (sq_nonneg θ) (div_nonneg (sub_nonneg.mpr hs) (by norm_num)),?_,?_⟩
 · linarith only[mulL hv (sq_nonneg θ)]
 · rcases hθ.eq_or_lt with he | hp
   · subst θ
     simp
   have h:=H_secant (mul_pos hi hp) (mulR hia hp.le) hu
   rw[show θ^2*((a^2-i^2)/12)=
     ((a*θ)^2-(i*θ)^2)/12 by ring]
   exact h
lemma pair_ratio_le (i a t θ K:ℝ) (hi:0< i) (hia:i≤a)
   (ht:0≤t) (hθ:0≤θ) (hu:a*θ≤2*π) (hK:0≤K)
   (h₁:K*(1+pairY i a θ/2)≤1)
   (h₂:K*(1+pairY i a θ*H (i*θ)/4)≤H (i*θ)):
   pairBase a t θ/pairBase i t θ≤exp (-(K*θ^2*pairVar i a t)):=by
 obtain ⟨hB,hBA,hA,hV,htV,_⟩:=variance_facts i a t hi hia ht
 obtain ⟨hY,hcap,hsec⟩:=pair_conditions i a t θ hi hia ht hθ hu
 exact factor_ratio_le (vAt i t) (vAt a t) (H (i*θ)) (H (a*θ)) t θ
   (pairVar i a t) (pairY i a θ) K hB hBA hA (H_nonneg _) (H_nonneg _) hV hY hK
   htV hcap hsec h₁ h₂
end GW.PairModulus
end
section
namespace GW.PairModulus
open Real Set
structure Tests (n i θ K:ℝ):Prop where
 upper:(n+i)*θ≤2*π
 nonneg:0≤K
 first:K*(1+pairY i (n+i) θ/2)≤1
 second:K*(1+pairY i (n+i) θ*H (i*θ)/4)≤H (i*θ)
lemma Tests.ratio {n i θ K:ℝ} (h:Tests n i θ K)
   (hi:0< i) (hin:i≤n) (hθ:0<θ) {t:ℝ} (ht:0≤t):
   pairBase (n+i) t θ/pairBase i t θ≤
     exp (-(K*θ^2*pairVar i (n+i) t)):=
 pair_ratio_le i (n+i) t θ K hi (by linarith only[hi,hin]) ht hθ.le
   h.upper h.nonneg h.first h.second
lemma Tests.weaken {n i θ K k:ℝ} (h:Tests n i θ K)
   (hk:0≤k) (hle:k≤K):Tests n i θ k:=by
 refine ⟨h.upper,hk,?_,?_⟩
 · rcases le_total 0 (1+pairY i (n+i) θ/2) with hp | hn
   · exact (mulR hle hp).trans h.first
   · exact (mul_nonpos_of_nonneg_of_nonpos hk hn).trans zero_le_one
 · rcases le_total 0 (1+pairY i (n+i) θ*H (i*θ)/4) with hp | hn
   · exact (mulR hle hp).trans h.second
   · exact (mul_nonpos_of_nonneg_of_nonpos hk hn).trans (H_nonneg _)
private lemma angle_upper {n i θ:ℝ} (hin:i≤n) (hθ:0<θ)
   (hw:n*θ≤π):(n+i)*θ≤2*π:=by
 linarith only[hw,mulR hin hθ.le]
private lemma y_upper {n i:ℝ} (hn:0≤n) (hin:i≤n) (θ:ℝ):
   pairY i (n+i) θ≤(n*θ)^2/4:=by
 unfold pairY
 linarith only[mulR (mulL hin hn)
   (sq_nonneg θ)]
private lemma y_narrow {n i:ℝ} (hn:0≤n) (hin:6*i≤n) (θ:ℝ):
   pairY i (n+i) θ≤(n*θ)^2/9:=by
 unfold pairY
 linarith only[mulR (mulL hin hn)
   (sq_nonneg θ)]
private lemma scaled_H {x:ℝ} (hx:0<x):
   x^2*H x=4*sin (x/2)^2:=by
 rw[H_of_pos hx]
 field_simp
 <;>ring
private lemma H_checkpoint {s W x:ℝ} (hs:0<s) (hsW:s≤W)
   (hW:W≤π) (hx:0≤x) (hxW:x≤W):
   s^2*(1-s^2/12)≤W^2*H x:=by
 have hW0:=hs.trans_le hsW
 have hπ:W≤2*π:=by linarith only[hW,Real.pi_pos]
 have hHx:H W≤H x:=H_antitone
   (show x∈Icc 0 (2*π) from ⟨hx,hxW.trans hπ⟩)
   (show W∈Icc 0 (2*π) from ⟨hW0.le,hπ⟩) hxW
 have hsin:=Real.sin_le_sin_of_le_of_le_pi_div_two
   (show -(π/2)≤s/2 by linarith only[hs,Real.pi_pos])
   (show W/2≤π/2 by linarith only[hW]) (by linarith only[hsW])
 have hpos:=Real.sin_nonneg_of_nonneg_of_le_pi
   (show 0≤s/2 by positivity) (by linarith only[hsW,hW,Real.pi_pos])
 calc
   _≤s^2*H s:=mulL (H_lower hs.le) (sq_nonneg s)
   _≤W^2*H W:=by
     rw[scaled_H hs,scaled_H hW0]
     exact mulL (pow_le_pow_left₀ hpos hsin 2) (by norm_num)
   _≤_:=mulL hHx (sq_nonneg W)
lemma tests_low {n i θ:ℝ} (hi:0≤ i) (hin:i≤n) (hθ:0<θ)
   (hw:n*θ≤1.5):Tests n i θ 0.72:=by
 have hn:=hi.trans hin
 have hW:=mul_nonneg hn hθ.le
 have hx:=mul_nonneg hi hθ.le
 have hxi:=mulR hin hθ.le
 have hsq:=pow_le_pow_left₀ hW hw 2
 have hy:pairY i (n+i) θ≤9/16:=by
   linarith only[y_upper hn hin θ,hsq]
 have hh:13/16≤H (i*θ):=by
   linarith only[H_lower hx,pow_le_pow_left₀ hx hxi 2,hsq]
 refine ⟨angle_upper hin hθ (by linarith only[hw,Real.two_le_pi]),by norm_num,?_,?_⟩
 · linarith only[hy]
 · linarith only[hh,mulR hy (H_nonneg (i*θ))]
lemma tests_mid {n i θ:ℝ} (hi:0≤ i) (hin:i≤n) (hθ:0<θ)
   (hl:1.5≤n*θ) (hu:n*θ≤π):
   Tests n i θ (1.62/(n*θ)^2):=by
 have hW:0<n*θ:=by linarith only[hl]
 have hw2:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1.5) hl 2
 have hy:=y_upper (hi.trans hin) hin θ
 have hh:=H_checkpoint (by norm_num:(0:ℝ)<1.5) hl hu
   (mul_nonneg hi hθ.le) (mulR hin hθ.le)
 refine ⟨angle_upper hin hθ hu,by positivity,?_,?_⟩
 · rw[div_mul_eq_mul_div,div_le_iff₀ (pow_pos hW 2)]
   linarith only[hw2,hy]
 · rw[div_mul_eq_mul_div,div_le_iff₀ (pow_pos hW 2)]
   linarith only[hh,mulR hy (H_nonneg (i*θ))]
lemma tests_high {n i θ:ℝ} (hi:0≤ i) (hin:i≤n) (hθ:0<θ)
   (hl:2≤n*θ) (hu:n*θ≤π):
   Tests n i θ ((16/7)/(n*θ)^2):=by
 have hW:0<n*θ:=by linarith only[hl]
 have hw2:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) hl 2
 have hy:=y_upper (hi.trans hin) hin θ
 have hh:=H_checkpoint (by norm_num:(0:ℝ)<2) hl hu
   (mul_nonneg hi hθ.le) (mulR hin hθ.le)
 refine ⟨angle_upper hin hθ hu,by positivity,?_,?_⟩
 · rw[div_mul_eq_mul_div,div_le_iff₀ (pow_pos hW 2)]
   linarith only[hw2,hy]
 · rw[div_mul_eq_mul_div,div_le_iff₀ (pow_pos hW 2)]
   linarith only[hh,mulR hy (H_nonneg (i*θ))]
lemma tests_high_098 {n i θ:ℝ} (hi:0≤ i) (hin:i≤n) (hθ:0<θ)
   (hl:2≤n*θ) (hu:n*θ≤π):
   Tests n i θ (1.96/(n*θ)^2):=
 (tests_high hi hin hθ hl hu).weaken (by positivity)
   (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
lemma tests_narrow {n i θ:ℝ} (hi:0≤ i) (hin:6*i≤n) (hθ:0<θ)
   (hw:n*θ≤π):Tests n i θ (1/(1+(n*θ)^2/18)):=by
 have hi':i≤n:=by linarith only[hi,hin]
 have hn:=hi.trans hi'
 have hW:=mul_nonneg hn hθ.le
 have hx:=mul_nonneg hi hθ.le
 have hxi:i*θ≤n*θ/6:=by
   linarith only[mulR hin hθ.le]
 have hw4:n*θ≤4:=by linarith only[hw,Trig.pi_bounds.2]
 have hw2:(n*θ)^2≤16:=by linarith only[pow_le_pow_left₀ hW hw4 2]
 have hy:=y_narrow hn hin θ
 have hh:1-(n*θ)^2/432≤H (i*θ):=by
   linarith only[H_lower hx,pow_le_pow_left₀ hx hxi 2]
 have hh':1≤H (i*θ)*(1+(n*θ)^2/36):=by
   refine le_trans ?_ (mulR hh
     (show 0≤1+(n*θ)^2/36 by positivity))
   linarith only[mul_nonneg (sq_nonneg (n*θ)) (sub_nonneg.mpr hw2),sq_nonneg (n*θ)]
 have hd:0<1+(n*θ)^2/18:=by positivity
 refine ⟨angle_upper hi' hθ hw,by positivity,?_,?_⟩
 · rw[div_mul_eq_mul_div,div_le_iff₀ hd]
   linarith only[hy]
 · rw[div_mul_eq_mul_div,div_le_iff₀ hd]
   linarith only[hh',mulR hy (H_nonneg (i*θ))]
lemma tests_narrow_0396 {n i θ:ℝ} (hi:0≤ i) (hin:6*i≤n) (hθ:0<θ)
   (hw:n*θ≤2):Tests n i θ 0.792:=by
 have hW:=mul_nonneg (show 0≤n by linarith only[hi,hin]) hθ.le
 refine (tests_narrow hi hin hθ (hw.trans Real.two_le_pi)).weaken (by norm_num) ?_
 rw[le_div_iff₀ (by positivity)]
 linarith only[pow_le_pow_left₀ hW hw 2]
lemma rate_mid {W:ℝ} (hw:1.5≤W):1.62/W^2*W^2/2=0.81:=by
 have hp:0<W:=by linarith only[hw]
 field_simp
 <;>norm_num
 <;>ring
lemma rate_high_098 {W:ℝ} (hw:2≤W):1.96/W^2*W^2/2=0.98:=by
 have hp:0<W:=by linarith only[hw]
 field_simp
 <;>norm_num
 <;>ring
lemma rate_narrow (W:ℝ):
   1/(1+W^2/18)*W^2/2=9*W^2/(18+W^2):=by
 field_simp
 <;>ring
lemma rate_narrow_linear {W:ℝ} (hl:2≤W) (hu:W≤π):
   1.60+0.88*(W-2)≤1/(1+W^2/18)*W^2/2:=by
 rw[rate_narrow,le_div_iff₀ (by positivity)]
 have hw:W≤4:=by linarith only[hu,Trig.pi_bounds.2]
 linarith only[hl,sq_nonneg (W-2),mul_nonneg (sq_nonneg (W-2)) (sub_nonneg.mpr hw)]
end GW.PairModulus
end
section
namespace GW.Row
open Finset Real GW.Cycle GW.GeoTail GW.PairModulus
def stepScale (t:ℝ):ℝ:=if t=0 then 1 else t/(1-exp (-t))
lemma sin_H {i θ:ℝ} (hi:0< i) (hθ:0<θ):
   4*sin (i*θ/2)^2=θ^2*H (i*θ)*i^2:=by
 rw[H_of_pos (mul_pos hi hθ)]
 field_simp
 <;>ring
lemma spin_scale_pos (i:ℕ) (hi:0< i) {t θ:ℝ} (ht:0<t) (hθ:0<θ):
   ‖1-spin (exp (-t)) θ^i‖^2*t^2=
     pairBase i t θ*(1-exp (-t)^i)^2:=by
 have hr:0<(i:ℝ):=Nat.cast_pos.mpr hi
 have hx:exp (-t)^i=exp (-(i*t)):=by rw[←Real.exp_nat_mul,mul_neg]
 have hz:=(gap_pos (mul_pos hr ht)).ne'
 rw[spin_gap_norm,pairBase,vAt,if_neg ht.ne',v,hx,
   mul_right_comm 4,sin_H hr hθ]
 field_simp
lemma spin_scale (i:ℕ) (hi:0< i) {t θ:ℝ} (ht:0≤t) (hθ:0<θ):
   ‖1-spin (exp (-t)) θ^i‖^2*stepScale t^2=
     pairBase i t θ*‖qNum (exp (-t)) i‖^2:=by
 rcases ht.eq_or_lt with h | ht
 · subst t
   have hi':(0:ℝ)< i:=Nat.cast_pos.mpr hi
   rw[spin_gap_norm,neg_zero,exp_zero,one_pow,mul_one,stepScale,if_pos rfl,
      pairBase,vAt,if_pos rfl,show qNum (1:ℝ) i=(i:ℝ) by simp[qNum],
      Real.norm_eq_abs,abs_of_pos hi']
   linear_combination sin_H hi' hθ
 have hz:=(gap_pos ht).ne'
 rw[stepScale,if_neg ht.ne',div_pow,←mul_div_assoc,spin_scale_pos i hi ht hθ,
   ←qNum_gap (exp (-t)) i,mul_pow,Real.norm_eq_abs,sq_abs]
 field_simp
lemma qNum_pos {q:ℝ} (hq:0<q) (i:ℕ) (hi:0< i):
   0<qNum q i:=
 sum_pos (fun _ _=>pow_pos hq _) ⟨0,mem_range.mpr hi⟩
lemma numNorm_scale (i:ℕ) (hi:0< i) {t θ:ℝ} (ht:0≤t) (hθ:0<θ):
   numNorm (exp (-t)) θ i^2*pairBase 1 t θ=pairBase i t θ:=by
 let q:=exp (-t)
 have h₁:=spin_scale 1 (by decide) ht hθ
 simp only[pow_one,Nat.cast_one,qNum,sum_range_one,pow_zero,norm_one,one_pow,mul_one] at h₁
 rw[←h₁,numNorm,div_pow,div_mul_eq_mul_div,
   div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr (qNum_pos (exp_pos _) i hi).ne')),
   ←mul_assoc,←mul_pow,←norm_mul,qNum_gap]
 exact spin_scale i hi ht hθ
lemma wave_base (m n:ℕ) {t θ:ℝ} (ht:0≤t) (hθ:0<θ)
   (hp:∀i∈range m,0<pairBase ((i:ℝ)+1) t θ):
   ‖wave (exp (-t)) n m θ‖^2=∏ i∈range m,
     (pairBase ((n:ℝ)+((i:ℝ)+1)) t θ/pairBase ((i:ℝ)+1) t θ):=by
 have he:=wave_sq_scaled (exp (-t)) θ m n (fun a=>pairBase (a:ℝ) t θ)
   (fun i hi=>by simpa only[Nat.cast_one] using numNorm_scale i hi ht hθ)
 rw[prod_div_distrib,eq_div_iff (prod_pos hp).ne']
 simpa only[Nat.cast_add,Nat.cast_one,add_assoc] using he
lemma wave_base_pos (m n:ℕ) {t θ:ℝ} (ht:0<t) (hθ:0<θ):
   ‖wave (exp (-t)) n m θ‖^2=∏ i∈range m,
     (pairBase ((n:ℝ)+((i:ℝ)+1)) t θ/pairBase ((i:ℝ)+1) t θ):=by
 apply wave_base m n ht.le hθ
 intro i _
 rw[pairBase,vAt,if_neg ht.ne']
 exact add_pos_of_pos_of_nonneg (by positivity)
   (mul_nonneg (sq_nonneg _) (mul_nonneg (v_nonneg _) (H_nonneg _)))
end GW.Row
end
section
namespace GW.Row
open Finset Real GW.Cycle GW.GeoTail GW.PairModulus
lemma pair_sum (m n:ℕ) (t:ℝ):
   (∑i∈range m,pairVar ((i:ℝ)+1) (n+((i:ℝ)+1)) t)=rowVariance m n t:=by
 by_cases ht:t=0
 · subst t
   rw[rowVariance_zero]
   induction m with
   | zero=>simp
   | succ m ih=>
     rw[sum_range_succ,ih,pairVar,if_pos rfl,Nat.cast_succ]
     ring
 rw[rowVariance,if_neg ht,rowVarScaled]
 simp only[pairVar,if_neg ht,add_mul (n:ℝ),div_eq_mul_inv,Finset.sum_mul]
lemma exp_pow_half {x y:ℝ} (hx:0≤x) (p:ℕ) (h:x^2≤exp y):
   x^p≤exp (p*y/2):=by
 rw[←sq_le_sq₀ (pow_nonneg hx p) (exp_pos _).le]
 rw[←pow_mul,Nat.mul_comm,pow_mul,←exp_nat_mul,Nat.cast_ofNat,
   show (2:ℝ)*(p*y/2)=p*y by ring,exp_nat_mul]
 exact pow_le_pow_left₀ (sq_nonneg x) h p
lemma wave_test {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:m≤n)
   {t θ K:ℝ} (ht:0≤t) (hθ:0<θ) (hu:(n:ℝ)*θ≤π)
   (htest:∀i:ℝ,0< i→i≤m→Tests n i θ K):
   ‖wave (exp (-t)) n m θ‖^p≤exp (-(K*(sigmaP p m n t*θ)^2/2)):=by
 have hn:=hm.trans_le hmn
 have hn':(m:ℝ)≤n:=by exact_mod_cast hmn
 have hi (i:ℕ) (h:i∈range m):(i:ℝ)+1≤m:=by
   exact_mod_cast Nat.succ_le_of_lt (mem_range.mp h)
 have hp (i:ℕ) (h:i∈range m):0<pairBase ((i:ℝ)+1) t θ:=
   pairBase_pos (by positivity) ht hθ
     ((mulR ((hi i h).trans hn') hθ.le).trans hu)
 have hc:‖wave (exp (-t)) n m θ‖^2≤exp (-(K*θ^2*rowVariance m n t)):=by
   rw[wave_base m n ht hθ hp,←pair_sum,Finset.mul_sum,←Finset.sum_neg_distrib,
       Real.exp_sum]
   apply Finset.prod_le_prod
   · intro i hi'
     refine div_nonneg ?_ (hp i hi').le
     rw[pairBase]
     apply add_nonneg (sq_nonneg _)
     apply mul_nonneg (sq_nonneg _)
     apply mul_nonneg _ (H_nonneg _)
     unfold vAt
     split
     · exact zero_le_one
     exact v_nonneg _
   intro i hi'
   exact (htest _ (by positivity) (hi i hi')).ratio (by positivity)
     ((hi i hi').trans hn') hθ ht
 convert! exp_pow_half (norm_nonneg _) p hc using 1
 rw[mul_pow,sigmaP_sq p hm hn ht]
 congr 1
 ring
lemma wave_W {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:m≤n)
   {t θ K B:ℝ} (ht:0≤t) (hθ:0<θ) (hu:(n:ℝ)*θ≤π)
   (htest:∀i:ℝ,0< i→i≤m→Tests n i θ K)
   (hB:B≤K*((n:ℝ)*θ)^2/2):
   ‖wave (exp (-t)) n m θ‖^p≤exp (-(B*(sigmaP p m n t/n)^2)):=by
 refine (wave_test p hm hmn ht hθ hu htest).trans (exp_le_exp.mpr (neg_le_neg ?_))
 have hn:0<(n:ℝ):=Nat.cast_pos.mpr (hm.trans_le hmn)
 refine (mulR hB (sq_nonneg _)).trans ?_
 apply le_of_eq
 field_simp
 <;>ring
lemma wave_low {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:m≤n)
   {t θ:ℝ} (ht:0≤t) (hθ:0≤θ) (hu:(n:ℝ)*θ≤1.5):
   ‖wave (exp (-t)) n m θ‖^p≤exp (-(0.36*(sigmaP p m n t*θ)^2)):=by
 rcases hθ.eq_or_lt with hz | hθ
 · subst θ; rw[mul_zero,zero_pow (by decide:2≠0),mul_zero,neg_zero,exp_zero]
   have hq:=(exp_pos (-t)).le
   have hq':exp (-t)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr ht)
   have h:=wave_decay (exp (-t)) 1 n m p hq hq' hm
     (by rw[one_mul]; exact geom_ge_one hq n 1) le_rfl 0 (atom_one hq n 0 1)
   simpa only[decay,sub_self,neg_zero,zero_mul,exp_zero] using h
 have hn':(m:ℝ)≤n:=by exact_mod_cast hmn
 have hp:=hu.trans (show 1.5≤π by linarith[Trig.pi_bounds.1])
 have h:=wave_test p hm hmn ht hθ hp (fun _ hi hin=>tests_low hi.le (hin.trans hn') hθ hu)
 convert! h using 1
 congr 2
 ring
lemma wave_mid {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:m≤n)
   {t θ:ℝ} (ht:0≤t) (hθ:0<θ) (hl:1.5≤(n:ℝ)*θ) (hu:(n:ℝ)*θ≤π):
   ‖wave (exp (-t)) n m θ‖^p≤exp (-(0.81*(sigmaP p m n t/n)^2)):=by
 have hn':(m:ℝ)≤n:=by exact_mod_cast hmn
 exact wave_W p hm hmn ht hθ hu
   (fun _ hi hin=>tests_mid hi.le (hin.trans hn') hθ hl hu) (rate_mid hl).ge
lemma wave_high {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:m≤n)
   {t θ:ℝ} (ht:0≤t) (hθ:0<θ) (hl:2≤(n:ℝ)*θ) (hu:(n:ℝ)*θ≤π):
   ‖wave (exp (-t)) n m θ‖^p≤exp (-(0.98*(sigmaP p m n t/n)^2)):=by
 have hn':(m:ℝ)≤n:=by exact_mod_cast hmn
 exact wave_W p hm hmn ht hθ hu
   (fun _ hi hin=>tests_high_098 hi.le (hin.trans hn') hθ hl hu) (rate_high_098 hl).ge
end GW.Row
end
section
namespace GW.Row
open Finset Real GW.Cycle GW.GeoTail GW.PairModulus
lemma wave_unit {m:ℕ} (p n:ℕ) (hm:0<m) {t:ℝ} (ht:0≤t) (θ:ℝ):
   ‖wave (exp (-t)) n m θ‖^p≤1:=by
 have hq:=(exp_pos (-t)).le
 have hq':exp (-t)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr ht)
 have h:=wave_decay (exp (-t)) 1 n m p hq hq' hm
   (by rw[one_mul]; exact geom_ge_one hq n 1) le_rfl θ (atom_one hq n θ 1)
 simpa only[decay,sub_self,neg_zero,zero_mul,exp_zero] using h
lemma wave_thin_low {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:6*m≤n)
   {t θ:ℝ} (ht:0≤t) (hθ:0≤θ) (hu:(n:ℝ)*θ≤2):
   ‖wave (exp (-t)) n m θ‖^p≤exp (-(0.396*(sigmaP p m n t*θ)^2)):=by
 rcases hθ.eq_or_lt with hz | hθ
 · subst θ; rw[mul_zero,zero_pow (by decide:2≠0),mul_zero,neg_zero,exp_zero]
   exact wave_unit p n hm ht 0
 have hn':6*(m:ℝ)≤n:=by exact_mod_cast hmn
 have h:=wave_test p hm (show m≤n by omega) ht hθ (hu.trans Real.two_le_pi)
   (fun i hi hin=>tests_narrow_0396 hi.le (by linarith only[hn',hin]) hθ hu)
 convert! h using 1
 congr 2
 ring
lemma wave_thin_linear {m n:ℕ} (p:ℕ) (hm:0<m) (hmn:6*m≤n)
   {t θ:ℝ} (ht:0≤t) (hθ:0<θ) (hl:2≤(n:ℝ)*θ) (hu:(n:ℝ)*θ≤π):
   ‖wave (exp (-t)) n m θ‖^p≤
     exp (-((1.60+0.88*((n:ℝ)*θ-2))*(sigmaP p m n t/n)^2)):=by
 have hn':6*(m:ℝ)≤n:=by exact_mod_cast hmn
 exact wave_W p hm (show m≤n by omega) ht hθ hu
   (fun i hi hin=>tests_narrow hi.le (by linarith only[hn',hin]) hθ hu)
   (rate_narrow_linear hl hu)
end GW.Row
end
section
namespace GW.Cycle
open Real Finset GW.Fourier
lemma spin_pow (q x:ℝ) (n:ℕ):
   spin q x^n=(↑(q^n):ℂ)*cis ((n:ℝ)*x):=by
 change ((q:ℂ)*cis x)^n=_
 rw[mul_pow,cis_pow,Complex.ofReal_pow]
lemma geom_sumWave (q x:ℝ) (N d:ℕ):
   geom (spin q x) N d=sumWave (N+1) d (fun i=>(q^d)^i) x:=by
 unfold geom sumWave
 refine sum_congr rfl ?_
 intro i _
 dsimp only
 rw[←pow_mul,←pow_mul,spin_pow]
def atomPrim (q:ℝ) (N d:ℕ) (x:ℝ):ℝ:=
 energy (N+1) d (fun i=>(q^d)^i) x/(geom q N d)^2
def atomTotal (q:ℝ) (N d:ℕ):ℝ:=
 π*geom q N (2*d)/(geom q N d)^2
lemma atomPrim_deriv (q x:ℝ) (N d:ℕ):
   HasDerivAt (atomPrim q N d) ((atom q N x d)^2) x:=by
 rw[atom,div_pow,geom_sumWave]
 exact (energy_deriv _ _ _ x).div_const _
lemma atomPrim_zero (q:ℝ) (N d:ℕ):atomPrim q N d 0=0:=by
 rw[atomPrim,energy_zero,zero_div]
lemma atomPrim_pi (q:ℝ) (N d:ℕ) (hd:0<d):
   atomPrim q N d π=atomTotal q N d:=by
 have he:(∑i∈range (N+1),((q^d)^i)^2)=geom q N (2*d):=by
   unfold geom
   refine sum_congr rfl ?_
   intro i _
   rw[←pow_mul,←pow_mul,←pow_mul]
   congr 1
   ring
 rw[atomPrim,energy_pi _ _ _ hd,he]
 rfl
lemma atomPrim_mono (q:ℝ) (N d:ℕ):Monotone (atomPrim q N d):=
 monotone_of_hasDerivAt_nonneg (fun x=>atomPrim_deriv q x N d) (fun _=>sq_nonneg _)
lemma atomPrim_cost (q:ℝ) (N d:ℕ) (hd:0<d) (a b:ℝ) (ha:0≤a) (hb:b≤π):
   atomPrim q N d b-atomPrim q N d a≤atomTotal q N d:=by
 have hm:=atomPrim_mono q N d
 rw[←atomPrim_pi _ _ _ hd]
 exact (sub_le_self _ (by rw[←atomPrim_zero q N d]; exact hm ha)).trans (hm hb)
lemma atomTotal_one (N d:ℕ):atomTotal 1 N d=π/(N+1):=by
 have he (l:ℕ):geom (1:ℝ) N l=N+1:=by simp[geom]
 rw[atomTotal,he,he]
 field_simp
lemma atomTotal_formula (q:ℝ) (N d:ℕ)
   (hq:0≤q) (hq':q<1) (hd:0<d):
   atomTotal q N d=
     π*((1-q^d)/(1+q^d))*((1+(q^(N+1))^d)/(1-(q^(N+1))^d)):=by
 have ha:0<1-q^d:=sub_pos.mpr (pow_lt_one₀ hq hq' hd.ne')
 have hb:0<1-(q^(N+1))^d:=sub_pos.mpr
   (pow_lt_one₀ (pow_nonneg hq _) (pow_lt_one₀ hq hq' (by omega)) hd.ne')
 have hc:0<1+q^d:=by positivity
 have he:1-q^(2*d)=(1-q^d)*(1+q^d):=by rw[Nat.mul_comm,pow_mul]; ring
 have hx:geom q N d=(1-(q^(N+1))^d)/(1-q^d):=
   (eq_div_iff ha.ne').mpr (by rw[mul_comm,geom_eq])
 have hy:geom q N (2*d)=(1-((q^(N+1))^d)^2)/((1-q^d)*(1+q^d)):=by
   apply (eq_div_iff (mul_pos ha hc).ne').mpr
   rw[←he,mul_comm,geom_eq,Nat.mul_comm 2 d,pow_mul]
 rw[atomTotal,hx,hy]
 field_simp
 ring
end GW.Cycle
end
section
namespace GW.Cycle
open Real Set Finset
lemma gain_control {a b:ℝ} (hab:a≤b) (F f G g:ℝ→ℝ)
   (hf:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hg:∀x∈Icc a b,HasDerivAt G (g x) x)
   (h:∀x∈Icc a b,|f x|≤g x):
   |F b-F a|≤G b-G a:=by
 have h₁:MonotoneOn (fun x=>G x+F x) (Icc a b):=
   monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f':=fun x=>g x+f x)
     (fun x hx=>((hg x hx).add (hf x hx)).continuousAt.continuousWithinAt)
     (fun x hx=>((hg x (interior_subset hx)).add (hf x (interior_subset hx))).hasDerivWithinAt)
     (fun x hx=>by linarith only[(abs_le.mp (h x (interior_subset hx))).1])
 have h₂:MonotoneOn (fun x=>G x-F x) (Icc a b):=
   monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f':=fun x=>g x-f x)
     (fun x hx=>((hg x hx).sub (hf x hx)).continuousAt.continuousWithinAt)
     (fun x hx=>((hg x (interior_subset hx)).sub (hf x (interior_subset hx))).hasDerivWithinAt)
     (fun x hx=>sub_nonneg.mpr (le_trans (le_abs_self _) (h x (interior_subset hx))))
 have h₃:=h₁ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
 have h₄:=h₂ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
 dsimp only at h₃ h₄
 exact abs_le.mpr ⟨by linarith only[h₃],by linarith only[h₄]⟩
def mixPrim (q:ℝ) (N m:ℕ) (b:ℕ→ℝ) (x:ℝ):ℝ:=
 ∑i∈range m,b i*atomPrim q N (m-i) x
lemma mixPrim_deriv (q:ℝ) (N m:ℕ) (b:ℕ→ℝ) (x:ℝ):
   HasDerivAt (mixPrim q N m b) (∑i∈range m,b i*(atom q N x (m-i))^2) x:=
 HasDerivAt.fun_sum (u:=range m) (fun i _=>(atomPrim_deriv q x N (m-i)).const_mul (b i))
lemma mixPrim_cost (q:ℝ) (N m:ℕ) (b:ℕ→ℝ)
   (hb:∀i∈range m,0≤b i) (hb':∑i∈range m,b i=1)
   (x y:ℝ) (hx:0≤x) (hy:y≤π)
   (K:ℝ) (hK:∀d,0<d→d≤m→atomTotal q N d≤K):
   mixPrim q N m b y-mixPrim q N m b x≤K:=by
 rw[mixPrim,mixPrim,←sum_sub_distrib]
 calc
   _≤∑i∈range m,b i*K:=by
     apply sum_le_sum
     intro i hi
     have hd:=Nat.sub_pos_of_lt (mem_range.mp hi)
     rw[←mul_sub]
     exact mulL
       ((atomPrim_cost q N (m-i) hd x y hx hy).trans (hK _ hd (Nat.sub_le _ _))) (hb i hi)
   _=K:=by rw[←Finset.sum_mul,hb',one_mul]
lemma short_arc_cost (q v:ℝ) (N m p:ℕ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hv:1≤v*geom q N 1) (hv':v≤1)
   (a b:ℝ) (hab:a≤b) (F f:ℝ→ℝ)
   (hf:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hwave:∀x∈Icc a b,|f x|≤‖wave q N m x‖^p)
   (hcap:∀x∈Icc a b,atom q N x 1≤v):
   |F b-F a|≤(b-a)*decay q N m p v:=by
 rw[sub_mul]
 exact gain_control hab F f (fun x=>x*decay q N m p v) (fun _=>decay q N m p v)
   hf (fun x _=>by simpa using (hasDerivAt_id' x).mul_const (decay q N m p v))
   (fun x hx=>(hwave x hx).trans (wave_decay q v N m p hq hq' hm hv hv' x (hcap x hx)))
lemma long_arc_cost (q v w:ℝ) (N m p:ℕ) (hq:0≤q) (hq':q≤1)
   (hm:0<m) (hp:2≤p) (hv0:0<v) (hv:1≤v*geom q N 1) (hv':v≤1)
   (hw0:0<w) (hw:1≤w*geom q N 1) (hw':w≤1)
   (a b:ℝ) (ha:0≤a) (hab:a≤b) (hb:b≤π) (F f:ℝ→ℝ)
   (hf:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hwave:∀x∈Icc a b,|f x|≤‖wave q N m x‖^p)
   (hcap:∀x∈Icc a b,atom q N x 1≤v)
   (C K:ℝ) (hC:atomTotal q N 1≤C)
   (hK:∀d,0<d→d≤m→atomTotal q N d≤K):
   |F b-F a|≤decay q N m p v/v^2*C+decay q N m p w/w*K:=by
 obtain ⟨u,hu,hu',h⟩:=wave_rare q v w N m p hq hq' hm hp hv0 hv hv' hw0 hw hw'
 let A:=decay q N m p v/v^2
 let B:=decay q N m p w/w
 let G:=fun x=>A*atomPrim q N 1 x+B*mixPrim q N m u x
 let g:=fun x=>A*(atom q N x 1)^2+
   B*∑i∈range m,u i*(atom q N x (m-i))^2
 have hg (x:ℝ) (_:x∈Icc a b):HasDerivAt G (g x) x:=
   ((atomPrim_deriv q x N 1).const_mul A).add ((mixPrim_deriv q N m u x).const_mul B)
 have hh (x:ℝ) (hx:x∈Icc a b):|f x|≤g x:=by
   refine ((hwave x hx).trans (h x (hcap x hx))).trans_eq ?_
   unfold g A B
   ring
 refine (gain_control hab F f G g hf hg hh).trans ?_
 have hA:0≤A:=by unfold A decay; positivity
 have hB:0≤B:=by unfold B decay; positivity
 have h1:=mulL ((atomPrim_cost q N 1 one_pos a b ha hb).trans hC) hA
 have h2:=mulL (mixPrim_cost q N m u hu hu' a b ha hb K hK) hB
 change (A*_+B*_)-(A*_+B*_)≤A*C+B*K
 linarith only[h1,h2]
end GW.Cycle
end
section
namespace GW.Central
open Real Set
private lemma gauss_mono {F f:ℝ→ℝ} {a b:ℝ}
   (hd:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hn:∀x∈Icc a b,0≤f x):MonotoneOn F (Icc a b):=
 monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
   (fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(hd x (interior_subset hx)).hasDerivWithinAt)
   (fun x hx=>hn x (interior_subset hx))
private lemma gauss_compare {F f H h:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
   (hd:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hH:∀x∈Icc a b,HasDerivAt H (h x) x)
   (hle:∀x∈Icc a b,f x≤h x):F b-F a≤H b-H a:=by
 have hm:MonotoneOn (fun x=>H x-F x) (Icc a b):=
   gauss_mono (f:=fun x=>h x-f x) (fun x hx=>(hH x hx).sub (hd x hx))
     (fun x hx=>sub_nonneg.mpr (hle x hx))
 have ht:=hm (show a∈Icc a b from ⟨le_rfl,hab⟩)
   (show b∈Icc a b from ⟨hab,le_rfl⟩) hab
 linarith only[ht]
private def upper8 (u:ℝ):ℝ:=
 1-u+u^2/2-u^3/6+u^4/24 -
   u^5/120+u^6/720-u^7/5040+u^8/40320
private lemma upper8_deriv (u:ℝ):
   HasDerivAt upper8 (u^8/40320-upper8 u) u:=by
 have h1:=(hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id' u)
 have h2:=h1.add ((hasDerivAt_pow 2 u).div_const 2)
 have h3:=h2.sub ((hasDerivAt_pow 3 u).div_const 6)
 have h4:=h3.add ((hasDerivAt_pow 4 u).div_const 24)
 have h5:=h4.sub ((hasDerivAt_pow 5 u).div_const 120)
 have h6:=h5.add ((hasDerivAt_pow 6 u).div_const 720)
 have h7:=h6.sub ((hasDerivAt_pow 7 u).div_const 5040)
 have h8:=h7.add ((hasDerivAt_pow 8 u).div_const 40320)
 unfold upper8
 convert! h8 using 1
 norm_num
 <;>ring
private lemma exp_upper8 (u:ℝ) (hu:0≤u):exp (-u)≤upper8 u:=by
 have hm:MonotoneOn (fun x=>exp x*upper8 x) (Icc 0 u):=by
   apply gauss_mono (f:=fun x=>exp x*(x^8/40320))
   · intro x _
     convert! (hasDerivAt_exp x).mul (upper8_deriv x) using 1
     ring
   · intro x _
     positivity
 have h:=hm (show (0:ℝ)∈Icc 0 u from ⟨le_rfl,hu⟩)
   (show u∈Icc 0 u from ⟨hu,le_rfl⟩) hu
 have he:upper8 0=1:=by norm_num[upper8]
 change exp 0*upper8 0≤exp u*upper8 u at h
 rw[exp_zero,he,one_mul] at h
 rw[exp_neg,←one_div,div_le_iff₀ (exp_pos _),mul_comm]
 exact h
private def innerPrim (x:ℝ):ℝ:=
 x-x^3/6+x^5/40-x^7/336+x^9/3456 -
   x^11/42240+x^13/599040-x^15/9676800+x^17/175472640
private lemma inner_deriv (x:ℝ):
   HasDerivAt innerPrim (upper8 (x^2/2)) x:=by
 have h3:=(hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)
 have h5:=h3.add ((hasDerivAt_pow 5 x).div_const 40)
 have h7:=h5.sub ((hasDerivAt_pow 7 x).div_const 336)
 have h9:=h7.add ((hasDerivAt_pow 9 x).div_const 3456)
 have h11:=h9.sub ((hasDerivAt_pow 11 x).div_const 42240)
 have h13:=h11.add ((hasDerivAt_pow 13 x).div_const 599040)
 have h15:=h13.sub ((hasDerivAt_pow 15 x).div_const 9676800)
 have h17:=h15.add ((hasDerivAt_pow 17 x).div_const 175472640)
 unfold innerPrim upper8
 convert! h17 using 1
 norm_num
 <;>ring
private lemma inner_cost (F f:ℝ→ℝ) (b:ℝ) (hb:0≤b) (hb2:b≤2)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,f x≤exp (-(x^2/2))):
   F b-F 0≤1.1965:=by
 have hc:=gauss_compare (H:=innerPrim) (h:=fun x=>upper8 (x^2/2))
   hb hF (fun x _=> inner_deriv x)
   (fun x hx=>(hf x hx).trans (exp_upper8 (x^2/2) (by positivity)))
 have hm:MonotoneOn innerPrim (Icc b 2):=
   gauss_mono (f:=fun x=>upper8 (x^2/2)) (fun x _=> inner_deriv x)
     (fun x _=>(exp_pos _).le.trans (exp_upper8 (x^2/2) (by positivity)))
 have h:=hm (show b∈Icc b 2 from ⟨le_rfl,hb2⟩)
   (show (2:ℝ)∈Icc b 2 from ⟨hb2,le_rfl⟩) hb2
 have hn:innerPrim 2-innerPrim 0≤1.1965:=by norm_num[innerPrim]
 linarith only[hc,h,hn]
private def mills (x:ℝ):ℝ:=
 (x^4+9*x^2+8)/(x*(x^4+10*x^2+15))
private def remTerm (x:ℝ):ℝ:=
 120/(x^2*(x^4+10*x^2+15)^2)
private lemma mills_deriv (x:ℝ) (hx:0<x):
   HasDerivAt mills (x*mills x-1-remTerm x) x:=by
 have h2:=hasDerivAt_pow 2 x
 have h4:=hasDerivAt_pow 4 x
 have ha:=(h4.add (h2.const_mul 9)).add (hasDerivAt_const x (8:ℝ))
 have hb:=(hasDerivAt_id' x).mul
   ((h4.add (h2.const_mul 10)).add (hasDerivAt_const x (15:ℝ)))
 have hn:x*(x^4+10*x^2+15)≠0:=by positivity
 unfold mills remTerm
 convert! ha.div hb hn using 1
 norm_num
 <;>field_simp
 <;>ring
private def outerPrim (x:ℝ):ℝ:=-mills x*exp (-(x^2/2))
private lemma outer_deriv (x:ℝ) (hx:0<x):
   HasDerivAt outerPrim ((1+remTerm x)*exp (-(x^2/2))) x:=by
 have h:=((hasDerivAt_pow 2 x).div_const 2).neg.exp
 unfold outerPrim
 convert! (mills_deriv x hx).neg.mul h using 1
 norm_num
 <;>ring
lemma gaussian_tail_normalized (F f:ℝ→ℝ) (a b:ℝ) (ha:0<a) (hab:a≤b)
   (hF:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc a b,f x≤exp (-(x^2/2))):
   F b-F a≤(a^4+9*a^2+8)/(a*(a^4+10*a^2+15))*
     exp (-(a^2/2)):=by
 have hc:F b-F a≤outerPrim b-outerPrim a:=by
   apply gauss_compare (h:=fun x=>(1+remTerm x)*exp (-(x^2/2))) hab hF
   · exact fun x hx=>outer_deriv x (ha.trans_le hx.1)
   · intro x hx
     have hr:0≤remTerm x:=by unfold remTerm; positivity
     exact (hf x hx).trans (le_mul_of_one_le_left (exp_pos _).le (by linarith only[hr]))
 have hb:=ha.trans_le hab
 have hpos:0≤mills b*exp (-(b^2/2)):=by unfold mills; positivity
 change F b-F a≤mills a*exp (-(a^2/2))
 unfold outerPrim at hc
 linarith only[hc,hpos]
lemma gaussian_total_normalized (F f:ℝ→ℝ) (b:ℝ) (hb:0≤b)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,f x≤exp (-(x^2/2))):
   F b-F 0≤1.254:=by
 rcases le_total b 2 with hb2 | h2b
 · exact (inner_cost F f b hb hb2 hF hf).trans (by norm_num)
 have h1:=inner_cost F f 2 (by norm_num) le_rfl
   (fun x hx=>hF x ⟨hx.1,hx.2.trans h2b⟩) (fun x hx=>hf x ⟨hx.1,hx.2.trans h2b⟩)
 have h2:=gaussian_tail_normalized F f 2 b (by norm_num) h2b
   (fun x hx=>hF x ⟨(by norm_num:(0:ℝ)≤2).trans hx.1,hx.2⟩)
   (fun x hx=>hf x ⟨(by norm_num:(0:ℝ)≤2).trans hx.1,hx.2⟩)
 rw[show ((2:ℝ)^4+9*2^2+8)/(2*(2^4+10*2^2+15))=30/71
       by norm_num] at h2
 have he:exp (-((2:ℝ)^2/2))≤0.136:=by
   rw[show -((2:ℝ)^2/2)=-1+-1 by norm_num,exp_add,←pow_two]
   exact (pow_le_pow_left₀ (exp_pos _).le (exp_upper8 1 (by norm_num)) 2).trans
     (by norm_num[upper8])
 linarith only[h1,h2,he]
private lemma rescale_upper (F f:ℝ→ℝ) (a b c s U:ℝ) (hs:0<s)
   (hsc:s^2/2≤c)
   (hF:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc a b,f x≤exp (-(c*x^2)))
   (hh:∀H h:ℝ→ℝ,
     (∀y∈Icc (s*a) (s*b),HasDerivAt H (h y) y)→
     (∀y∈Icc (s*a) (s*b),h y≤exp (-(y^2/2)))→
     H (s*b)-H (s*a)≤s*U):
   F b-F a≤U:=by
 have hmem (y:ℝ) (hy:y∈Icc (s*a) (s*b)):y/s∈Icc a b:=by
   constructor
   · rw[le_div_iff₀ hs,mul_comm a s]
     exact hy.1
   · rw[div_le_iff₀ hs,mul_comm b s]
     exact hy.2
 have hd (y:ℝ) (hy:y∈Icc (s*a) (s*b)):
     HasDerivAt (fun t=>s*F (t/s)) (f (y/s)) y:=by
   have h:=(hF _ (hmem y hy)).comp y ((hasDerivAt_id' y).div_const s)
   convert! h.const_mul s using 1
   field_simp
   <;>ring
 have hle (y:ℝ) (hy:y∈Icc (s*a) (s*b)):
     f (y/s)≤exp (-(y^2/2)):=by
   refine (hf _ (hmem y hy)).trans (exp_le_exp.mpr (neg_le_neg ?_))
   calc
     y^2/2=s^2/2*(y/s)^2:=by field_simp<;>ring
     _≤_:=mulR hsc (sq_nonneg _)
 have h:=hh (fun y=>s*F (y/s)) (fun y=>f (y/s)) hd hle
 have hcancel (x:ℝ):s*x/s=x:=by field_simp
 change s*F (s*b/s)-s*F (s*a/s)≤s*U at h
 rw[hcancel,hcancel,←mul_sub] at h
 exact le_of_mul_le_mul_left h hs
private lemma total_at_scale (F f:ℝ→ℝ) (b c s U:ℝ) (hb:0≤b)
   (hs:0<s) (hsc:s^2/2≤c) (ht:1.254≤s*U)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,f x≤exp (-(c*x^2))):
   F b-F 0≤U:=by
 apply rescale_upper F f 0 b c s U hs hsc hF hf
 rw[mul_zero]
 intro H h hd hle
 exact (gaussian_total_normalized H h (s*b) (mul_nonneg hs.le hb) hd hle).trans ht
private lemma tail_at_scale (F f:ℝ→ℝ) (b c s U:ℝ) (hb:7/4≤b)
   (hs:0<s) (hsc:s^2/2≤c)
   (ht:mills (s*(7/4))*upper8 ((s*(7/4))^2/2)≤s*U)
   (hF:∀x∈Icc (7/4) b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) b,f x≤exp (-(c*x^2))):
   F b-F (7/4)≤U:=by
 apply rescale_upper F f (7/4) b c s U hs hsc hF hf
 intro H h hd hle
 have hm:0≤mills (s*(7/4)):=by unfold mills; positivity
 refine (gaussian_tail_normalized H h (s*(7/4)) (s*b) (by positivity)
   (mulL hb hs.le) hd hle).trans ?_
 exact (mulL
   (exp_upper8 ((s*(7/4))^2/2) (by positivity)) hm).trans ht
lemma gaussian_total_36 (F f:ℝ→ℝ) (b:ℝ) (hb:0≤b)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,f x≤exp (-(0.36*x^2))):
   F b-F 0≤1.48:=
 total_at_scale F f b 0.36 0.848 1.48 hb (by norm_num) (by norm_num) (by norm_num) hF hf
lemma gaussian_tail_36 (F f:ℝ→ℝ) (b:ℝ) (hb:7/4≤b)
   (hF:∀x∈Icc (7/4) b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) b,f x≤exp (-(0.36*x^2))):
   F b-F (7/4)≤0.213:=
 tail_at_scale F f b 0.36 0.848 0.213 hb (by norm_num) (by norm_num)
   (by norm_num[mills,upper8]) hF hf
lemma gaussian_total_396 (F f:ℝ→ℝ) (b:ℝ) (hb:0≤b)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,f x≤exp (-(0.396*x^2))):
   F b-F 0≤1.410:=
 total_at_scale F f b 0.396 0.8899 1.410 hb (by norm_num) (by norm_num) (by norm_num) hF hf
lemma gaussian_tail_396 (F f:ℝ→ℝ) (b:ℝ) (hb:7/4≤b)
   (hF:∀x∈Icc (7/4) b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) b,f x≤exp (-(0.396*x^2))):
   F b-F (7/4)≤0.181:=
 tail_at_scale F f b 0.396 0.8899 0.181 hb (by norm_num) (by norm_num)
   (by norm_num[mills,upper8]) hF hf
private lemma abs_from_upper {a b c U:ℝ} (F f:ℝ→ℝ)
   (hF:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc a b,|f x|≤exp (-(c*x^2)))
   (hu:∀H h:ℝ→ℝ,
     (∀x∈Icc a b,HasDerivAt H (h x) x)→
     (∀x∈Icc a b,h x≤exp (-(c*x^2)))→H b-H a≤U):
   |F b-F a|≤U:=by
 apply abs_le.mpr
 constructor
 · have h:=hu (fun x=>-F x) (fun x=>-f x)
     (fun x hx=>(hF x hx).neg) (fun x hx=>(neg_le_abs _).trans (hf x hx))
   linarith only[h]
 · exact hu F f hF (fun x hx=>(le_abs_self _).trans (hf x hx))
lemma gaussian_total_36_abs (F f:ℝ→ℝ) (b:ℝ) (hb:0≤b)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,|f x|≤exp (-(0.36*x^2))):
   |F b-F 0|≤1.48:=
 abs_from_upper F f hF hf (fun H h=>gaussian_total_36 H h b hb)
lemma gaussian_tail_36_abs (F f:ℝ→ℝ) (b:ℝ) (hb:7/4≤b)
   (hF:∀x∈Icc (7/4) b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) b,|f x|≤exp (-(0.36*x^2))):
   |F b-F (7/4)|≤0.213:=
 abs_from_upper F f hF hf (fun H h=>gaussian_tail_36 H h b hb)
lemma gaussian_total_396_abs (F f:ℝ→ℝ) (b:ℝ) (hb:0≤b)
   (hF:∀x∈Icc 0 b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc 0 b,|f x|≤exp (-(0.396*x^2))):
   |F b-F 0|≤1.410:=
 abs_from_upper F f hF hf (fun H h=>gaussian_total_396 H h b hb)
lemma gaussian_tail_396_abs (F f:ℝ→ℝ) (b:ℝ) (hb:7/4≤b)
   (hF:∀x∈Icc (7/4) b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) b,|f x|≤exp (-(0.396*x^2))):
   |F b-F (7/4)|≤0.181:=
 abs_from_upper F f hF hf (fun H h=>gaussian_tail_396 H h b hb)
end GW.Central
end
section
namespace GW.Central
open Real Finset
lemma pow_exp_antitone (k:ℕ) {b x y:ℝ} (hx:0<x) (hxy:x≤y)
   (hk:(k:ℝ)≤b*x):
   y^k*exp (-(b*y))≤x^k*exp (-(b*x)):=by
 let u:=(y-x)/x
 have hu:0≤u:=div_nonneg (sub_nonneg.mpr hxy) hx.le
 have hxu:x*u=y-x:=by
   unfold u
   field_simp
 have hy:y≤x*exp u:=by
   have h:=mulL (Real.add_one_le_exp u) hx.le
   rwa[mul_add,hxu,mul_one,sub_add_cancel] at h
 have ht:(k:ℝ)*u+-(b*y)≤-(b*x):=by
   have h:=mulR hk hu
   rw[mul_assoc,hxu] at h
   linarith only[h]
 calc
   _≤(x*exp u)^k*exp (-(b*y)):=
     mulR (pow_le_pow_left₀ (hx.le.trans hxy) hy k) (exp_pos _).le
   _=x^k*exp ((k:ℝ)*u+-(b*y)):=by
     rw[mul_pow,←Real.exp_nat_mul,mul_assoc,Real.exp_add]
   _≤_:=mulL (Real.exp_le_exp.mpr ht) (pow_nonneg hx.le k)
private lemma square_decay (k:ℕ) (b x:ℝ):
   (x^k*exp (-(b*x^2)))^2=
     (x^2)^k*exp (-(2*b*x^2)):=by
 rw[mul_pow,←pow_mul,Nat.mul_comm k 2,pow_mul,←Real.exp_nat_mul,
   show ((2:ℕ):ℝ)=2 by norm_num,
   show 2*-(b*x^2)=-(2*b*x^2) by ring]
lemma pow_exp_sq_antitone (k:ℕ) {b x y:ℝ} (hx:0<x) (hxy:x≤y)
   (hk:(k:ℝ)≤2*b*x^2):
   y^k*exp (-(b*y^2))≤x^k*exp (-(b*x^2)):=by
 have hy:=hx.trans_le hxy
 have h:=pow_exp_antitone k (pow_pos hx 2) (pow_le_pow_left₀ hx.le hxy 2) hk
 rw[←square_decay k b y,←square_decay k b x] at h
 exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num:(2:ℕ)≠0)).mp h
def cubicBound (n:ℕ) (x:ℝ):ℝ:=
 1/(1+x/n+(x/n)^2/2+(x/n)^3/6)^n
lemma exp_neg_cubic {n:ℕ} (hn:0<n) {x:ℝ} (hx:0≤x):
   exp (-x)≤cubicBound n x:=by
 have hn':(0:ℝ)<n:=by exact_mod_cast hn
 have h:1+x/n+(x/n)^2/2+(x/n)^3/6≤exp (x/n):=by
   refine le_trans ?_ (Real.sum_le_exp_of_nonneg (div_nonneg hx hn'.le) 4)
   norm_num[Finset.sum_range_succ,Nat.factorial]
   <;>exact le_of_eq (by ring)
 have hp:0<1+x/n+(x/n)^2/2+(x/n)^3/6:=by positivity
 have hpw:=pow_le_pow_left₀ hp.le h n
 rw[←Real.exp_nat_mul,show (n:ℝ)*(x/n)=x by field_simp] at hpw
 rw[Real.exp_neg,←one_div,cubicBound]
 exact one_div_le_one_div_of_le (pow_pos hp n) hpw
def broadCost (a:ℝ):ℝ:=
 0.5*a*exp (-(0.81*a^2))+(π-2)*a*exp (-(0.98*a^2))
def thinCost (a:ℝ):ℝ:=exp (-(1.60*a^2))/(0.88*a)
lemma broadCost_antitone {x y:ℝ} (hx:1.34≤x) (hxy:x≤y):
   broadCost y≤broadCost x:=by
 have hx':0<x:=by linarith only[hx]
 have hs:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1.34) hx 2
 have ha:=pow_exp_sq_antitone 1 (b:=0.81) hx' hxy (by norm_num; linarith only[hs])
 have hb:=pow_exp_sq_antitone 1 (b:=0.98) hx' hxy (by norm_num; linarith only[hs])
 rw[pow_one,pow_one] at ha hb
 unfold broadCost
 linarith only[ha,mulL hb (sub_nonneg.mpr Real.two_le_pi)]
lemma thinCost_antitone {x y:ℝ} (hx:0<x) (hxy:x≤y):
   thinCost y≤thinCost x:=by
 have hy:=hx.trans_le hxy
 have he:exp (-(1.60*y^2))≤exp (-(1.60*x^2)):=
   Real.exp_le_exp.mpr (neg_le_neg (mulL
     (pow_le_pow_left₀ hx.le hxy 2) (by norm_num)))
 unfold thinCost
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 exact mul_le_mul he (mulL hxy (by norm_num)) (by positivity)
   (exp_pos _).le
private lemma broad_endpoint {x y u v c:ℝ} (hx:1.34≤x) (hxy:x≤y)
   (hu:cubicBound 16 (0.81*x^2)≤u)
   (hv:cubicBound 16 (0.98*x^2)≤v)
   (hc:0.5*x*u+1.14160*x*v≤c):
   broadCost y≤c:=by
 have hpos:0<x:=by linarith only[hx]
 have hπ:π-2≤1.14160:=by linarith only[GW.Trig.pi_bounds.2]
 have ha:=(exp_neg_cubic (by norm_num:0<(16:ℕ))
   (by positivity:0≤0.81*x^2)).trans hu
 have hb:=(exp_neg_cubic (by norm_num:0<(16:ℕ))
   (by positivity:0≤0.98*x^2)).trans hv
 refine (broadCost_antitone hx hxy).trans (le_trans ?_ hc)
 unfold broadCost
 exact add_le_add (mulL ha (by positivity))
   (mul_le_mul (mulR hπ hpos.le) hb (exp_pos _).le (by positivity))
lemma broadCost_195 {a:ℝ} (ha:1.95≤a):broadCost a≤0.101:=by
 refine broad_endpoint (u:=0.0465) (v:=0.0245) (by norm_num) ha ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma broadCost_167 {a:ℝ} (ha:1.67≤a):broadCost a≤0.22:=by
 refine broad_endpoint (u:=0.106) (v:=0.067) (by norm_num) ha ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma broadCost_134 {a:ℝ} (ha:1.34≤a):broadCost a≤0.43:=by
 refine broad_endpoint (u:=0.236) (v:=0.175) le_rfl ha ?_ ?_ ?_
 all_goals norm_num[cubicBound]
private lemma thin_endpoint {x y c:ℝ} (hx:0<x) (hxy:x≤y)
   (hc:cubicBound 16 (1.60*x^2)≤c*(0.88*x)):thinCost y≤c:=by
 refine (thinCost_antitone hx hxy).trans ?_
 rw[thinCost,div_le_iff₀ (by positivity)]
 exact (exp_neg_cubic (by norm_num:0<(16:ℕ)) (by positivity)).trans hc
lemma thinCost_120 {a:ℝ} (ha:1.20≤a):thinCost a≤0.095:=by
 refine thin_endpoint (by norm_num) ha ?_
 norm_num[cubicBound]
lemma thinCost_0986 {a:ℝ} (ha:0.986≤a):thinCost a≤0.244:=by
 refine thin_endpoint (by norm_num) ha ?_
 norm_num[cubicBound]
end GW.Central
end
section
namespace GW.Central
open Real Set GW.Cycle
lemma join_cost {A B C u v:ℝ} (hb:|B-A|≤u) (hc:|C-B|≤v):
   |C-A|≤u+v:=by
 rw[abs_le] at*
 constructor<;>linarith only[hb.1,hb.2,hc.1,hc.2]
lemma constant_cost (F f:ℝ→ℝ) {a b y:ℝ} (hab:a≤b)
   (hd:∀x:ℝ,HasDerivAt F (f x) x)
   (hc:∀x∈Icc a b,|f x|≤y):|F b-F a|≤(b-a)*y:=by
 rw[sub_mul]
 exact gain_control hab F f (fun x=>x*y) (fun _=>y)
   (fun x _=>hd x) (fun x _=>by simpa using (hasDerivAt_id' x).mul_const y) hc
lemma broad_part (F f:ℝ→ℝ) {a:ℝ} (ha:1.34≤a)
   (hd:∀x:ℝ,HasDerivAt F (f x) x)
   (hl:∀x∈Icc 0 (1.5*a),|f x|≤exp (-(0.36*x^2)))
   (hm:∀x∈Icc (1.5*a) (2*a),|f x|≤exp (-(0.81*a^2)))
   (hu:∀x∈Icc (2*a) (π*a),|f x|≤exp (-(0.98*a^2))):
   |F (π*a)-F 0|≤1.48+broadCost a∧
   |F (π*a)-F (7/4)|≤0.213+broadCost a:=by
 have ha':0<a:=by linarith
 have ht:=gaussian_total_36_abs F f (1.5*a) (by positivity) (fun x _=>hd x) hl
 have hr:=gaussian_tail_36_abs F f (1.5*a) (by linarith) (fun x _=>hd x)
   (fun x hx=>hl x ⟨by linarith[hx.1],hx.2⟩)
 have hs:=constant_cost F f (by linarith only[ha]:1.5*a≤2*a) hd hm
 have he:=constant_cost F f (mulR Real.two_le_pi ha'.le) hd hu
 have hj:=join_cost hs he
 rw[show 2*a-1.5*a=0.5*a by ring,←sub_mul] at hj
 exact ⟨join_cost ht hj,join_cost hr hj⟩
def thinPrimitive (a x:ℝ):ℝ:=
 -exp (-((1.60+0.88*(x/a-2))*a^2))/(0.88*a)
lemma thinPrimitive_deriv (a x:ℝ) (ha:0<a):
   HasDerivAt (thinPrimitive a) (exp (-((1.60+0.88*(x/a-2))*a^2))) x:=by
 have h:=((((hasDerivAt_id' x).div_const a).sub_const 2).const_mul 0.88).const_add 1.60
 convert! (((h.mul_const (a^2)).neg.exp).neg.div_const (0.88*a)) using 1
 simp only[Pi.neg_apply]
 field_simp
 <;>ring
lemma thin_part (F f:ℝ→ℝ) {a:ℝ} (ha:0.986≤a)
   (hd:∀x:ℝ,HasDerivAt F (f x) x)
   (hl:∀x∈Icc 0 (2*a),|f x|≤exp (-(0.396*x^2)))
   (hu:∀x∈Icc (2*a) (π*a),
     |f x|≤exp (-((1.60+0.88*(x/a-2))*a^2))):
   |F (π*a)-F 0|≤1.410+thinCost a∧
   |F (π*a)-F (7/4)|≤0.181+thinCost a:=by
 have ha':0<a:=by linarith
 have ht:=gaussian_total_396_abs F f (2*a) (by positivity) (fun x _=>hd x) hl
 have hr:=gaussian_tail_396_abs F f (2*a) (by linarith) (fun x _=>hd x)
   (fun x hx=>hl x ⟨by linarith[hx.1],hx.2⟩)
 have hs:=gain_control (mulR Real.two_le_pi ha'.le)
   F f (thinPrimitive a) (fun x=>exp (-((1.60+0.88*(x/a-2))*a^2)))
   (fun x _=>hd x) (fun x _=>thinPrimitive_deriv a x ha') hu
 have hz:thinPrimitive a (π*a)≤0:=div_nonpos_of_nonpos_of_nonneg
   (neg_nonpos.mpr (exp_pos _).le) (by positivity)
 have he:thinPrimitive a (2*a)=-thinCost a:=by
   rw[thinPrimitive,thinCost,mul_div_cancel_right₀ _ ha'.ne',sub_self,mul_zero,
       add_zero,neg_div]
 have hj:|F (π*a)-F (2*a)|≤thinCost a:=by linarith only[hs,hz,he]
 exact ⟨join_cost ht hj,join_cost hr hj⟩
end GW.Central
end
section
namespace GW.Row
open Real Set GW.Cycle GW.GeoTail GW.Central
private lemma phase_eq {r:ℝ} (n:ℕ) (x:ℝ):
   (n:ℝ)*(x/r)=x/(r/n):=by
 rw[div_div_eq_mul_div]
 ring
lemma small_core {m n p:ℕ} {t a r:ℝ} (hm:0<m) (hmn:m≤n)
   (ht:0≤t) (hr:0<r) (he:r=sigmaP p m n t)
   (ha:1.34≤a) (hae:a=r/n)
   (F f:ℝ→ℝ) (hd:∀x,HasDerivAt F (f x) x)
   (hf:∀x,|f x|≤‖wave (exp (-t)) n m (x/r)‖^p):
   |F (π*a)-F 0|≤1.48+broadCost a∧
   |F (π*a)-F (7/4)|≤0.213+broadCost a:=by
 have h:0<a:=by linarith
 have hφ (x:ℝ):(n:ℝ)*(x/r)=x/a:=by rw[hae,phase_eq]
 refine broad_part F f ha hd ?_ ?_ ?_
 · intro x hx
   have hθ:=div_nonneg hx.1 hr.le
   have hh:(n:ℝ)*(x/r)≤1.5:=by rw[hφ]; exact (div_le_iff₀ h).mpr hx.2
   have hw:=wave_low p hm hmn ht hθ hh
   rw[←he,mul_div_cancel₀ _ hr.ne'] at hw
   exact (hf x).trans hw
 · intro x hx
   have hθ:=div_pos (show 0<x by linarith[hx.1]) hr
   have hl:1.5≤(n:ℝ)*(x/r):=by rw[hφ]; exact (le_div_iff₀ h).mpr hx.1
   have hu:(n:ℝ)*(x/r)≤π:=by
     rw[hφ]
     exact ((div_le_iff₀ h).mpr hx.2).trans Real.two_le_pi
   have hw:=wave_mid p hm hmn ht hθ hl hu
   rw[←he,←hae] at hw
   exact (hf x).trans hw
 intro x hx
 have hθ:=div_pos (show 0<x by linarith[hx.1]) hr
 have hl:2≤(n:ℝ)*(x/r):=by rw[hφ]; exact (le_div_iff₀ h).mpr hx.1
 have hu:(n:ℝ)*(x/r)≤π:=by rw[hφ]; exact (div_le_iff₀ h).mpr hx.2
 have hw:=wave_high p hm hmn ht hθ hl hu
 rw[←he,←hae] at hw
 exact (hf x).trans hw
lemma small_core_thin {m n p:ℕ} {t a r:ℝ} (hm:0<m) (hmn:6*m≤n)
   (ht:0≤t) (hr:0<r) (he:r=sigmaP p m n t)
   (ha:0.986≤a) (hae:a=r/n)
   (F f:ℝ→ℝ) (hd:∀x,HasDerivAt F (f x) x)
   (hf:∀x,|f x|≤‖wave (exp (-t)) n m (x/r)‖^p):
   |F (π*a)-F 0|≤1.410+thinCost a∧
   |F (π*a)-F (7/4)|≤0.181+thinCost a:=by
 have h:0<a:=by linarith
 have hφ (x:ℝ):(n:ℝ)*(x/r)=x/a:=by rw[hae,phase_eq]
 refine thin_part F f ha hd ?_ ?_
 · intro x hx
   have hθ:=div_nonneg hx.1 hr.le
   have hh:(n:ℝ)*(x/r)≤2:=by rw[hφ]; exact (div_le_iff₀ h).mpr hx.2
   have hw:=wave_thin_low p hm hmn ht hθ hh
   rw[←he,mul_div_cancel₀ _ hr.ne'] at hw
   exact (hf x).trans hw
 intro x hx
 have hθ:=div_pos (show 0<x by linarith[hx.1]) hr
 have hl:2≤(n:ℝ)*(x/r):=by rw[hφ]; exact (le_div_iff₀ h).mpr hx.1
 have hu:(n:ℝ)*(x/r)≤π:=by rw[hφ]; exact (div_le_iff₀ h).mpr hx.2
 have hw:=wave_thin_linear p hm hmn ht hθ hl hu
 rw[←he,hφ,←hae] at hw
 exact (hf x).trans hw
end GW.Row
end
section
namespace GW.GeoTail
open Finset
def R (x:ℝ):ℝ:=
 (x^2+2*x+2)*Real.exp (-x)/(1-Real.exp (-x))^2
lemma h0_upper {y:ℝ} (hy:0<y):h0 y≤1:=by
 unfold h0
 rw[div_le_iff₀ (gap_pos hy)]
 have he:Real.exp y*Real.exp (-y)=1:=by
   rw[←Real.exp_add,add_neg_cancel,Real.exp_zero]
 have h:=mulR (Real.add_one_le_exp y) (Real.exp_pos (-y)).le
 nlinarith only[he,h]
private lemma exp_poly {y:ℝ} (hy:2≤y):
   2+y^2+y^4/12≤Real.exp y:=by
 have h:0≤y:=by linarith
 have hz:0≤y-2:=sub_nonneg.mpr hy
 apply le_trans _ (Real.sum_le_exp_of_nonneg h 7)
 apply sub_nonneg.mp
 calc
   0≤1/45+3*(y-2)/5+(y-2)^2/2+7*(y-2)^3/18+
       (y-2)^4/8+(y-2)^5/40+(y-2)^6/720:=by positivity
   _=_:=by
     norm_num[Finset.sum_range_succ,Nat.factorial]
     <;>ring
lemma v_upper_all {y:ℝ} (hy:0<y):v y*(1+y^2/12)≤1:=by
 rcases le_total y 2 with hs | hs
 · exact (v_bounds hy hs).2
 have he:Real.exp y*Real.exp (-y)=1:=by
   rw[←Real.exp_add,add_neg_cancel,Real.exp_zero]
 have h:=mulR (exp_poly hs) (Real.exp_pos (-y)).le
 unfold v
 rw[div_mul_eq_mul_div,div_le_iff₀ (pow_pos (gap_pos hy) 2)]
 nlinarith only[he,h,sq_nonneg (Real.exp (-y))]
lemma h1_upper {y:ℝ} (hy:0<y):h1 y≤1:=
 v_le_one_of_upper (v_upper_all hy)
lemma h2_upper_all {y:ℝ} (hy:0<y):h2 y≤2:=
 h2_upper hy (v_upper_all hy)
lemma G2_nonneg {n t x:ℝ} (hn:0<n) (ht:0<t) (hx:0≤x):
   0≤G2 n t x:=by
 have h0':=h0_pos (mul_pos hn ht)
 have h1':0≤h1 (n*t):=v_nonneg _
 have h2':=h2_pos (mul_pos hn ht)
 have he:=Real.exp_pos (-(n*x))
 unfold G2 g2
 positivity
lemma nG2_zero {n:ℝ} (hn:0<n) (t:ℝ):
   n*G2 n t 0=h2 (n*t)/n^2:=by
 unfold G2 g2
 simp only[mul_zero,neg_zero,Real.exp_zero]
 field_simp
 <;>ring
lemma nG2_upper {n t x:ℝ} (hn:1≤n) (ht:0<t) (hx:0≤x):
   n*G2 n t x≤(x^2+2*x+2)*Real.exp (-(n*x)):=by
 have hn':0<n:=by linarith
 have hy:=mul_pos hn' ht
 have h0':=mulL (h0_upper hy) (sq_nonneg (n*x))
 have h1':=mulL (h1_upper hy) (show 0≤2*(n*x) by positivity)
 have h2':=h2_upper_all hy
 have hn2:0≤n^2-n:=by nlinarith
 have hg:g2 (n*t) (n*x)≤n^2*(x^2+2*x+2):=by
   unfold g2
   nlinarith only[h0',h1',h2',hn,hn2,mul_nonneg hn2 hx]
 calc
   _=g2 (n*t) (n*x)*Real.exp (-(n*x))/n^2:=by
     unfold G2
     field_simp
     <;>ring
   _≤_:=by
     rw[div_le_iff₀ (by positivity)]
     nlinarith only[mulR hg (Real.exp_pos (-(n*x))).le]
lemma G2_one_upper {t x:ℝ} (ht:0<t) (hx:0≤x):
   G2 1 t x≤(x^2+2*x+2)*Real.exp (-x):=by
 simpa only[one_mul] using nG2_upper (n:=1) le_rfl ht hx
lemma v_scaled_upper {x y:ℝ} (hx:0<x) (hxy:x≤y):
   v y*(1-Real.exp (-x))^2≤y^2*Real.exp (-y):=by
 have hgap:1-Real.exp (-x)≤1-Real.exp (-y):=
   sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) 1
 have hp:=gap_pos (hx.trans_le hxy)
 calc
   _≤v y*(1-Real.exp (-y))^2:=
     mulL (pow_le_pow_left₀ (gap_pos hx).le hgap 2) (v_nonneg y)
   _=_:=by unfold v; exact div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')
lemma variance_upper {t x:ℝ} (ht:0<t) (hx:0<x) (M:ℕ):
   t*(∑i∈range M,v (x+((i:ℝ)+1)*t))≤R x:=by
 have hsum:=sum_G2 (n:=1) (by norm_num) ht x M
 simp only[one_mul] at hsum
 unfold R
 rw[le_div_iff₀ (pow_pos (gap_pos hx) 2),mul_assoc,Finset.sum_mul]
 calc
   _≤t*(∑i∈range M,(x+((i:ℝ)+1)*t)^2*
       Real.exp (-(x+((i:ℝ)+1)*t))):=by
     apply mulL _ ht.le
     apply Finset.sum_le_sum
     intro i _
     exact v_scaled_upper hx (le_add_of_nonneg_right (by positivity))
   _=G2 1 t x-G2 1 t (x+(M:ℝ)*t):=hsum
   _≤G2 1 t x:=sub_le_self _ (G2_nonneg (by norm_num) ht (by positivity))
   _≤_:=G2_one_upper ht hx.le
def K (t x:ℝ):ℝ:=G2 1 t x+2*G2 2 t x+3*G2 3 t x
lemma K_step {t:ℝ} (ht:0<t) (x:ℝ):
   K t x-K t (x+t)=t*b (x+t):=by
 calc
   _=(G2 1 t x-G2 1 t (x+t))+2*(G2 2 t x-G2 2 t (x+t))+
         3*(G2 3 t x-G2 3 t (x+t)):=by unfold K; ring
   _=_:=by
     rw[G2_step (n:=1) (by norm_num) ht,G2_step (n:=2) (by norm_num) ht,
       G2_step (n:=3) (by norm_num) ht]
     simp only[one_mul]
     unfold b
     ring
lemma sum_b {t:ℝ} (ht:0<t) (M:ℕ):
   t*(∑i∈range M,b (((i:ℝ)+1)*t))=K t 0-K t ((M:ℝ)*t):=by
 induction M with
 | zero=>simp
 | succ M ih=>
   rw[Finset.sum_range_succ,mul_add,ih,Nat.cast_succ,
     show ((M:ℝ)+1)*t=(M:ℝ)*t+t by ring,←K_step ht ((M:ℝ)*t)]
   ring
lemma b_le_v {x:ℝ} (hx:0<x):b x≤v x:=by
 have hq:=gap_pos hx
 have hp:=Real.exp_pos (-x)
 have hratio:ratio x≤1:=by
   unfold ratio
   have h:0≤(Real.exp (-x))^3*(4-3*Real.exp (-x)):=
     mul_nonneg (by positivity) (by linarith)
   nlinarith only[h]
 rw[b_eq hx]
 exact mul_le_of_le_one_left (v_nonneg x) hratio
lemma K_zero_lower {t:ℝ} (ht:0<t) (hs:t≤0.65):2.65≤K t 0:=by
 obtain ⟨ha,hb,hc⟩:=h2_three ht hs
   (fun _ hy hy'=>(v_bounds hy (by linarith)).1)
 have h1':=nG2_zero (n:=1) (by norm_num) t
 simp only[one_mul,one_pow,div_one] at h1'
 unfold K
 rw[h1',nG2_zero (n:=2) (by norm_num),nG2_zero (n:=3) (by norm_num),
   show (2:ℝ)^2=4 by norm_num,show (3:ℝ)^2=9 by norm_num]
 linarith only[ha,hb,hc]
lemma K_upper {t x:ℝ} (ht:0<t) (hx:0<x):K t x≤R x:=by
 have h1':=G2_one_upper ht hx.le
 have h2':=nG2_upper (n:=2) (by norm_num) ht hx.le
 have h3':=nG2_upper (n:=3) (by norm_num) ht hx.le
 rw[show -(2*x)=-x+-x by ring,Real.exp_add] at h2'
 rw[show -(3*x)=-x+(-x+-x) by ring,Real.exp_add,Real.exp_add] at h3'
 let q:=Real.exp (-x)
 have hq:0<q:=Real.exp_pos _
 have hgap:0<1-q:=gap_pos hx
 have hsum:(q+q^2+q^3)*(1-q)^2≤q:=by
   nlinarith only[sq_nonneg q,mul_nonneg (show 0≤q^4 by positivity) hgap.le]
 calc
   _≤(x^2+2*x+2)*(q+q^2+q^3):=by
     unfold K q
     nlinarith only[h1',h2',h3']
   _≤_:=by
     unfold R
     rw[le_div_iff₀ (pow_pos (gap_pos hx) 2),mul_assoc]
     exact mulL hsum (by positivity)
lemma variance_lower {t:ℝ} (ht:0<t) (hs:t≤0.65) {M:ℕ} (hM:0<M):
   2.65-R ((M:ℝ)*t)≤t*(∑i∈range M,v (((i:ℝ)+1)*t)):=by
 have hmt:0<(M:ℝ)*t:=by positivity
 calc
   _≤K t 0-K t ((M:ℝ)*t):=sub_le_sub (K_zero_lower ht hs) (K_upper ht hmt)
   _=t*(∑i∈range M,b (((i:ℝ)+1)*t)):=(sum_b ht M).symm
   _≤_:=by
     apply mulL _ ht.le
     exact Finset.sum_le_sum (fun i _=>b_le_v (by positivity))
lemma R_scaled {x d r:ℝ} (hx:0<x) (hd:0≤d) (hr:0≤r)
   (ha:(x+d)^2+2*(x+d)+2≤r*(x^2+2*x+2)*(1+d+d^2/2)):
   R (x+d)≤r*R x:=by
 have hxd:0<x+d:=by positivity
 have he:=Real.exp_pos (-(x+d))
 have hf:=Real.exp_pos (-x)
 have hm:(1-Real.exp (-x))^2≤(1-Real.exp (-(x+d)))^2:=
   pow_le_pow_left₀ (gap_pos hx).le (sub_le_sub_left
     (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right hd))) 1) 2
 have hn:((x+d)^2+2*(x+d)+2)*Real.exp (-(x+d))≤
     r*((x^2+2*x+2)*Real.exp (-x)):=by
   calc
     _≤r*(x^2+2*x+2)*Real.exp d*Real.exp (-(x+d)):=by
       apply mulR _ he.le
       exact ha.trans (mulL (Real.quadratic_le_exp_of_nonneg hd)
         (by positivity))
     _=_:=by
       rw[mul_assoc (r*(x^2+2*x+2)),←Real.exp_add,
         show d+-(x+d)=-x by ring]
       ring
 unfold R
 rw[←mul_div_assoc,div_le_div_iff₀ (pow_pos (gap_pos hxd) 2) (pow_pos (gap_pos hx) 2)]
 exact mul_le_mul hn hm (sq_nonneg _) (by positivity)
lemma R_antitone {x y:ℝ} (hx:0<x) (hxy:x≤y):R y≤R x:=by
 have hd:0≤y-x:=sub_nonneg.mpr hxy
 have h:=R_scaled hx hd (show (0:ℝ)≤1 by norm_num) (by
   nlinarith only[show 0≤x^2*(y-x) by positivity,
     show 0≤(x^2+2*x)*(y-x)^2 by positivity])
 rw[show x+(y-x)=y by ring,one_mul] at h
 exact h
lemma exp_half_floor (m:ℕ):
   (1.6485:ℝ)^m≤Real.exp ((m:ℝ)*(1/2)):=by
 have h:(1.6485:ℝ)≤Real.exp (1/2):=by
   apply le_trans _ (Real.sum_le_exp_of_nonneg (x:=1/2) (by norm_num) 6)
   norm_num[Finset.sum_range_succ,Nat.factorial]
 rw[Real.exp_nat_mul]
 exact pow_le_pow_left₀ (by norm_num) h m
lemma exp_three_half:(33:ℝ)≤Real.exp 3.5:=by
 have h:=exp_half_floor 7
 rw[show ((7:ℕ):ℝ)*(1/2)=3.5 by norm_num] at h
 exact le_trans (by norm_num) h
lemma exp_four:(54:ℝ)≤Real.exp 4:=by
 have h:=exp_half_floor 8
 rw[show ((8:ℕ):ℝ)*(1/2)=4 by norm_num] at h
 exact le_trans (by norm_num) h
lemma exp_five:(148:ℝ)≤Real.exp 5:=by
 have h:=exp_half_floor 10
 rw[show ((10:ℕ):ℝ)*(1/2)=5 by norm_num] at h
 exact le_trans (by norm_num) h
lemma geometric_lt {x a d c:ℝ} (hx:0<x) (ha:0≤a) (hd:1<d)
   (he:d≤Real.exp x) (hc:0≤c) (hnum:a*d<c*(d-1)^2):
   a*Real.exp (-x)/(1-Real.exp (-x))^2<c:=by
 have hd':0<d:=by linarith
 have hprod:Real.exp x*Real.exp (-x)=1:=by
   rw[←Real.exp_add,add_neg_cancel,Real.exp_zero]
 have hq:d*Real.exp (-x)≤1:=
   (mulR he (Real.exp_pos (-x)).le).trans_eq hprod
 have hgap:d-1≤d*(1-Real.exp (-x)):=by linarith
 rw[div_lt_iff₀ (pow_pos (gap_pos hx) 2)]
 apply lt_of_not_ge
 intro h
 apply not_lt_of_ge (mulR h (sq_nonneg d))
 calc
   _≤a*d:=by nlinarith only[mulL hq (mul_nonneg ha hd'.le)]
   _<c*(d-1)^2:=hnum
   _≤c*(d*(1-Real.exp (-x)))^2:=
     mulL (pow_le_pow_left₀ (sub_pos.mpr hd).le hgap 2) hc
   _=_:=by ring
lemma R_three_half:R 3.5<0.69:=by
 unfold R
 exact geometric_lt (by norm_num) (by norm_num) (by norm_num) exp_three_half
   (by norm_num) (by norm_num)
lemma R_four:R 4<0.5:=by
 unfold R
 exact geometric_lt (by norm_num) (by norm_num) (by norm_num) exp_four
   (by norm_num) (by norm_num)
lemma R_five:R 5<0.26:=by
 unfold R
 exact geometric_lt (by norm_num) (by norm_num) (by norm_num) exp_five
   (by norm_num) (by norm_num)
lemma R_linear {s:ℝ} (hs:0≤s) (hs':s≤1):
   R (4+s)<0.5*(1-0.4*s):=by
 have hr:0<1-0.4*s:=by linarith
 have h:=R_scaled (x:=4) (by norm_num) hs hr.le (by
   have h3:=pow_le_pow_left₀ hs hs' 2
   nlinarith only[hs,sq_nonneg s,mulR h3 hs])
 rw[mul_comm (0.5:ℝ)]
 exact h.trans_lt (mul_lt_mul_of_pos_left R_four hr)
lemma variance_difference {t T:ℝ} (ht:0<t) (hs:t≤0.65)
   {M:ℕ} (hM:0<M) (hT:(M:ℝ)*t≤T):
   2.65-2*R ((M:ℝ)*t)≤
     t*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 have hp:0<(M:ℝ)*t:=by positivity
 have hl:=variance_lower ht hs hM
 have hu:=(variance_upper ht (hp.trans_le hT) M).trans (R_antitone hp hT)
 rw[Finset.sum_sub_distrib,mul_sub]
 linarith only[hl,hu]
lemma variance_four_to_five {t T:ℝ} (ht:0<t) (hs:t≤0.65)
   {M:ℕ} (hM:0<M) (hT:(M:ℝ)*t≤T)
   (hp:4≤(M:ℝ)*t) (hp':(M:ℝ)*t≤5):
   0.41*((M:ℝ)*t)<
     t*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 have h:=R_linear (sub_nonneg.mpr hp) (by linarith)
 rw[show 4+((M:ℝ)*t-4)=(M:ℝ)*t by ring] at h
 exact lt_of_lt_of_le (by linarith only[h,hp']) (variance_difference ht hs hM hT)
lemma variance_above_five {t T:ℝ} (ht:0<t) (hs:t≤0.65)
   {M:ℕ} (hM:0<M) (hT:(M:ℝ)*t≤T) (hp:5≤(M:ℝ)*t):
   2.13<t*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 have h:=(R_antitone (by norm_num) hp).trans_lt R_five
 exact lt_of_lt_of_le (by linarith only[h]) (variance_difference ht hs hM hT)
end GW.GeoTail
end
section
namespace GW.Cycle
open Finset Real GW.Fourier GW.GeoTail
private lemma complex_geom_one (z:ℂ) (N:ℕ):
   (1-z)*geom z N 1=1-z^(N+1):=by
 simp only[geom,pow_one]
 induction N with
 | zero=>simp
 | succ N ih=>
   rw[Finset.sum_range_succ,mul_add,ih,pow_succ z (N+1)]
   ring
lemma spin_gap_sq (q θ:ℝ):
   ‖1-spin q θ‖^2=(1-q)^2+4*q*sin (θ/2)^2:=by
 have hc:cos θ=1-2*sin (θ/2)^2:=by
   have h:=Real.cos_add (θ/2) (θ/2)
   rw[show θ/2+θ/2=θ by ring] at h
   nlinarith only[h,sin_sq_add_cos_sq (θ/2)]
 change ‖(1:ℂ)-(q:ℂ)*cis θ‖^2=_
 rw[Complex.sq_norm]
 change ((1:ℂ)-(q:ℂ)*cis θ).re*((1:ℂ)-(q:ℂ)*cis θ).re+
   ((1:ℂ)-(q:ℂ)*cis θ).im*((1:ℂ)-(q:ℂ)*cis θ).im=_
 simp only[Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
   Complex.re_ofReal_mul,Complex.im_ofReal_mul,re_cis,im_cis]
 nlinarith only[congrArg (fun z:ℝ=>q^2*z) (sin_sq_add_cos_sq θ),
   congrArg (fun z:ℝ=>q*z) hc]
lemma atom_gap_identity {q:ℝ} (hq:0≤q) (N:ℕ) (θ:ℝ):
   atom q N θ 1^2*geom q N 1^2*((1-q)^2+4*q*sin (θ/2)^2)=
     (1-q^(N+1))^2+4*q^(N+1)*sin ((((N+1:ℕ):ℝ)*θ)/2)^2:=by
 have hpow:spin q θ^(N+1)=spin (q^(N+1)) (((N+1:ℕ):ℝ)*θ):=
   spin_pow q θ (N+1)
 have h:=congrArg (fun z:ℂ=>‖z‖^2) (complex_geom_one (spin q θ) N)
 rw[norm_mul,mul_pow,spin_gap_sq,hpow,spin_gap_sq] at h
 have hp:=zero_lt_one.trans_le (geom_ge_one hq N 1)
 rw[atom,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne'),mul_comm]
 exact h
def gapRatio (q θ:ℝ):ℝ:=1+4*q*sin (θ/2)^2/(1-q)^2
private lemma gapRatio_mul {q:ℝ} (hq:q<1) (θ:ℝ):
   gapRatio q θ*(1-q)^2=(1-q)^2+4*q*sin (θ/2)^2:=by
 unfold gapRatio
 rw[add_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 (sub_pos.mpr hq).ne')]
lemma atom_sq_ratio {q:ℝ} (hq:0≤q) (hq':q<1) (N:ℕ) (θ:ℝ):
   atom q N θ 1^2*gapRatio q θ=
     gapRatio (q^(N+1)) (((N+1:ℕ):ℝ)*θ):=by
 have hp:=pow_lt_one₀ hq hq' (Nat.succ_ne_zero N)
 have hg:=geom_eq q N 1
 simp only[pow_one] at hg
 apply mul_right_cancel₀ (pow_ne_zero 2 (sub_pos.mpr hp).ne')
 rw[gapRatio_mul hp]
 calc
   _=atom q N θ 1^2*geom q N 1^2*(gapRatio q θ*(1-q)^2):=by
     rw[←hg]
     ring
   _=_:=by rw[gapRatio_mul hq']; exact atom_gap_identity hq N θ
lemma atom_sq_untilted (N:ℕ) (θ:ℝ):
   atom 1 N θ 1^2*((N:ℝ)+1)^2*sin (θ/2)^2=
     sin ((((N:ℝ)+1)*θ)/2)^2:=by
 have h:=atom_gap_identity (q:=1) (by norm_num) N θ
 have hg:geom (1:ℝ) N 1=(N:ℝ)+1:=by simp[geom]
 rw[hg,one_pow,Nat.cast_add,Nat.cast_one] at h
 nlinarith only[h]
def halfCot (x:ℝ):ℝ:=(1+exp (-x))/(1-exp (-x))
lemma halfCot_pos {x:ℝ} (hx:0<x):0<halfCot x:=
 div_pos (add_pos zero_lt_one (exp_pos _)) (gap_pos hx)
lemma halfCot_anti {x y:ℝ} (hx:0<x) (hxy:x≤y):
   halfCot y≤halfCot x:=by
 unfold halfCot
 rw[div_le_div_iff₀ (gap_pos (hx.trans_le hxy)) (gap_pos hx)]
 nlinarith only[exp_le_exp.mpr (neg_le_neg hxy)]
lemma gapRatio_pos {q:ℝ} (hq:0≤q) (θ:ℝ):0<gapRatio q θ:=by
 unfold gapRatio
 positivity
private lemma sine_square_le (x:ℝ):sin x^2≤1:=by
 nlinarith only[Real.sin_sq_add_cos_sq x,sq_nonneg (cos x)]
lemma gapRatio_le {x:ℝ} (hx:0<x) (θ:ℝ):
   gapRatio (exp (-x)) θ≤halfCot x^2:=by
 have hq:=(gap_pos hx).ne'
 have hs:=mulL (sine_square_le (θ/2)) (exp_pos (-x)).le
 unfold halfCot gapRatio
 rw[div_pow,le_div_iff₀ (pow_pos (gap_pos hx) 2),add_mul,
   div_mul_cancel₀ _ (pow_ne_zero 2 hq)]
 nlinarith only[hs]
private lemma exp_neg_pow (x:ℝ) (n:ℕ):
   exp (-x)^n=exp (-((n:ℝ)*x)):=by
 rw[←Real.exp_nat_mul,mul_neg]
lemma atom_sq_exp {t:ℝ} (ht:0<t) (N:ℕ) (θ:ℝ):
   atom (exp (-t)) N θ 1^2=
     gapRatio (exp (-(((N:ℝ)+1)*t))) (((N:ℝ)+1)*θ)/gapRatio (exp (-t)) θ:=by
 rw[eq_div_iff (gapRatio_pos (exp_pos (-t)).le θ).ne',
   atom_sq_ratio (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos ht)),
   exp_neg_pow,Nat.cast_add,Nat.cast_one]
lemma atom_ratio_cap {t:ℝ} (ht:0<t) {N:ℕ} (hN:0<N) (θ:ℝ):
   atom (exp (-t)) N θ 1^2*gapRatio (exp (-t)) θ≤halfCot ((N:ℝ)*t)^2:=by
 have hx:0<(N:ℝ)*t:=by positivity
 have hxy:(N:ℝ)*t≤((N:ℝ)+1)*t:=by nlinarith
 rw[atom_sq_exp ht,div_mul_cancel₀ _ (gapRatio_pos (exp_pos _).le θ).ne']
 exact (gapRatio_le (hx.trans_le hxy) _).trans
   (pow_le_pow_left₀ (halfCot_pos (hx.trans_le hxy)).le (halfCot_anti hx hxy) 2)
lemma gapRatio_scaled {t:ℝ} (ht:0<t) (θ:ℝ):
   t^2*gapRatio (exp (-t)) θ=t^2+(2*sin (θ/2))^2*v t:=by
 have hz:=(gap_pos ht).ne'
 unfold gapRatio v
 field_simp
 <;>ring
lemma halfCot_scaled {t:ℝ} (ht:0<t):
   (t*halfCot t)^2=t^2+4*v t:=by
 have hz:=(gap_pos ht).ne'
 unfold halfCot v
 field_simp
 <;>ring
def capLoss (A b:ℝ):ℝ:=(1-A^2/24)^2*(1-b^2/12)
lemma cap_sine {a A θ:ℝ} (ha:0≤a) (haA:a≤A) (hA:A≤2)
   (hθ:a≤θ) (hπ:θ≤π):
   ((1-A^2/24)*a)^2≤(2*sin (θ/2))^2:=by
 have hx:=pow_le_pow_left₀ ha haA 2
 have hy:=pow_le_pow_left₀ (ha.trans haA) hA 2
 have hs:=GW.Trig.estimate_sin 1 (GW.Trig.estimate_cos 1)
   (a/2) (by positivity)
 norm_num[GW.Trig.sine,GW.Trig.mon,Finset.sum_range_succ,
   Nat.factorial] at hs
 have hm:sin (a/2)≤sin (θ/2):=
   Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith[Real.pi_pos])
     (by linarith) (by linarith)
 apply pow_le_pow_left₀ (mul_nonneg (by nlinarith only[hy]) ha)
 nlinarith only[hs,hm,mulR hx ha]
lemma cap_denominator {t a A b θ c:ℝ} (ht:0<t) (htb:t≤b) (hb:b≤2)
   (ha:0≤a) (haA:a≤A) (hA:A≤2) (hθ:a≤θ) (hπ:θ≤π)
   (hc:c≤capLoss A b):
   t^2+c*a^2≤t^2*gapRatio (exp (-t)) θ:=by
 have hy:=pow_le_pow_left₀ ht.le htb 2
 have hz:=pow_le_pow_left₀ (ht.le.trans htb) hb 2
 have hv:1-b^2/12≤v t:=by linarith only[hy,v_lower ht]
 rw[gapRatio_scaled ht]
 have h:=mul_le_mul (cap_sine ha haA hA hθ hπ) hv
   (show 0≤1-b^2/12 by linarith only[hz]) (sq_nonneg _)
 unfold capLoss at hc
 nlinarith only[h,mulR hc (sq_nonneg a)]
lemma atom_large_cap {t w A b θ c:ℝ} {N:ℕ} (hN:0<N)
   (ht:0<t) (htb:t≤b) (hb:b≤2)
   (hw:0≤w) (hwa:w*t≤A) (hA:A≤2)
   (hθ:w*t≤θ) (hπ:θ≤π) (hc:c≤capLoss A b):
   atom (exp (-t)) N θ 1^2*(1+c*w^2)≤halfCot ((N:ℝ)*t)^2:=by
 have h:=cap_denominator ht htb hb (mul_nonneg hw ht.le) hwa hA hθ hπ hc
 have hd:1+c*w^2≤gapRatio (exp (-t)) θ:=by
   apply le_of_mul_le_mul_left _ (pow_pos ht 2)
   nlinarith only[h]
 exact (mulL hd (sq_nonneg _)).trans (atom_ratio_cap ht hN θ)
lemma atom_width_cap {t w A b θ c:ℝ} {N:ℕ} (hN:0<N)
   (ht:0<t) (htb:t≤b) (hb:b≤2)
   (hw:0≤w) (hwa:w≤(N:ℝ)*A) (hA:A≤2)
   (hθ:w≤(N:ℝ)*θ) (hπ:θ≤π) (hc:c≤capLoss A b):
   atom (exp (-t)) N θ 1^2*(((N:ℝ)*t)^2+c*w^2)≤
     ((N:ℝ)*t*halfCot ((N:ℝ)*t))^2:=by
 have hn:0<(N:ℝ):=by positivity
 have ha:w/(N:ℝ)≤A:=(div_le_iff₀ hn).mpr (by rwa[mul_comm])
 have hθ':w/(N:ℝ)≤θ:=(div_le_iff₀ hn).mpr (by rwa[mul_comm])
 have h:=cap_denominator ht htb hb (div_nonneg hw hn.le) ha hA hθ' hπ hc
 have hd:((N:ℝ)*t)^2+c*w^2≤((N:ℝ)*t)^2*gapRatio (exp (-t)) θ:=by
   calc
     _=(N:ℝ)^2*(t^2+c*(w/(N:ℝ))^2):=by field_simp<;>ring
     _≤(N:ℝ)^2*(t^2*gapRatio (exp (-t)) θ):=
       mulL h (sq_nonneg _)
     _=_:=by ring
 refine (mulL hd (sq_nonneg _)).trans ?_
 nlinarith only[mulL (atom_ratio_cap ht hN θ) (sq_nonneg ((N:ℝ)*t))]
lemma atom_width_zero {w A b θ c:ℝ} {N:ℕ} (hN:0<N)
   (hw:0≤w) (hwa:w≤(N:ℝ)*A) (hA:A≤2)
   (hθ:w≤(N:ℝ)*θ) (hπ:θ≤π) (hc:c≤capLoss A b):
   atom 1 N θ 1^2*(c*w^2)≤4:=by
 have hn:0<(N:ℝ):=by positivity
 have ha:w/(N:ℝ)≤A:=(div_le_iff₀ hn).mpr (by rwa[mul_comm])
 have hθ':w/(N:ℝ)≤θ:=(div_le_iff₀ hn).mpr (by rwa[mul_comm])
 have hs:=cap_sine (div_nonneg hw hn.le) ha hA hθ' hπ
 have hc':c≤(1-A^2/24)^2:=hc.trans
   (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith[sq_nonneg b]))
 have hd:c*w^2≤((N:ℝ)+1)^2*(2*sin (θ/2))^2:=by
   calc
     _≤(1-A^2/24)^2*w^2:=mulR hc' (sq_nonneg _)
     _=(N:ℝ)^2*((1-A^2/24)*(w/(N:ℝ)))^2:=by field_simp<;>ring
     _≤((N:ℝ)+1)^2*(2*sin (θ/2))^2:=
       mul_le_mul (pow_le_pow_left₀ hn.le (by linarith) 2) hs (sq_nonneg _) (sq_nonneg _)
 refine (mulL hd (sq_nonneg _)).trans ?_
 nlinarith only[atom_sq_untilted N θ,sine_square_le ((((N:ℝ)+1)*θ)/2)]
def capTop (T:ℝ):ℝ:=T^2+4*v T
lemma capTop_deriv {x:ℝ} (hx:0<x):
   HasDerivAt capTop (2*x*(1-2*g x)) x:=by
 unfold capTop
 convert! ((hasDerivAt_pow 2 x).add ((v_deriv hx).const_mul 4)) using 1
 norm_num
 <;>ring
lemma capTop_mono:MonotoneOn capTop (Set.Ioi 0):=by
 refine GW.Tilt.monoFrom (f':=fun x=>2*x*(1-2*g x)) (convex_Ioi _) ?_ ?_
 · exact fun _ hx=>capTop_deriv hx
 · intro x hx
   exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hx))
     (by linarith only[g_le_sixth hx])
lemma capTop_sign {x z:ℝ} (hx:0<x) (hz:6≤z):
   0≤(1-2*g x)*(x^2+z)-capTop x:=by
 have h₁:0≤1-2*g x:=by linarith only[g_le_sixth hx]
 have h₂:=mulR (g_le_v_div_six hx)
   (show 0≤x^2+6 by positivity)
 unfold capTop
 nlinarith only[h₂,v_upper_all hx,mul_nonneg h₁ (sub_nonneg.mpr hz),
   mul_nonneg (v_nonneg x) (sq_nonneg x)]
lemma capTop_div_mono {z:ℝ} (hz:6≤z):
   MonotoneOn (fun x:ℝ=>capTop x/(x^2+z)) (Set.Ioi 0):=by
 have hp:0<z:=by linarith
 refine GW.Tilt.monoFrom
   (f':=fun x=>2*x*((1-2*g x)*(x^2+z)-capTop x)/(x^2+z)^2)
   (convex_Ioi _) ?_ ?_
 · intro x hx
   convert! (capTop_deriv hx).div ((hasDerivAt_pow 2 x).add_const z)
     (show x^2+z≠0 by positivity) using 1
   norm_num
   <;>ring
 · intro x hx
   exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hx))
     (capTop_sign hx hz)) (sq_nonneg _)
private lemma cap_of_sq {x u:ℝ} (hu:0≤u) (hs:x^2≤u^2):x≤u:=by
 apply le_of_not_gt
 intro h
 have hsum:0<x+u:=by linarith
 nlinarith only[hs,mul_pos (sub_pos.mpr h) hsum]
lemma capTop_floor {U:ℝ} (hU:0<U):4+(2/3)*U^2≤capTop U:=by
 unfold capTop
 linarith only[v_lower hU]
lemma atom_width_bound {t w A b θ c U u:ℝ} {N:ℕ} (hN:0<N)
   (ht:0≤t) (htb:t≤b) (hb:b≤2)
   (hw:0≤w) (hwa:w≤(N:ℝ)*A) (hA:A≤2)
   (hθ:w≤(N:ℝ)*θ) (hπ:θ≤π) (hc:c≤capLoss A b)
   (hz:6≤c*w^2) (hU:0<U) (hT:(N:ℝ)*t≤U)
   (hu:0≤u) (hnum:capTop U≤u^2*(U^2+c*w^2)):
   atom (exp (-t)) N θ 1≤u:=by
 have hzp:0<c*w^2:=by linarith
 have htop:capTop U/(U^2+c*w^2)≤u^2:=(div_le_iff₀ (by positivity)).mpr hnum
 apply cap_of_sq hu
 apply le_trans _ htop
 rcases ht.eq_or_lt with h | h
 · subst t
   rw[neg_zero,exp_zero]
   have hs:=atom_width_zero hN hw hwa hA hθ hπ hc
   refine le_trans ((le_div_iff₀ hzp).mpr hs) ?_
   rw[div_le_div_iff₀ hzp (by positivity)]
   nlinarith only[mulR (capTop_floor hU) hzp.le,
     mulR hz (sq_nonneg U)]
 · have hx:0<(N:ℝ)*t:=by positivity
   have hs:=atom_width_cap hN h htb hb hw hwa hA hθ hπ hc
   rw[halfCot_scaled hx] at hs
   refine le_trans ?_ (capTop_div_mono hz hx hU hT)
   exact (le_div_iff₀ (by positivity)).mpr hs
lemma halfCot_large {T:ℝ} (hT:3.5≤T):halfCot T≤17/16:=by
 have h:=exp_three_half.trans (exp_le_exp.mpr hT)
 have he:exp T*exp (-T)=1:=by
   rw[←Real.exp_add,add_neg_cancel,exp_zero]
 unfold halfCot
 rw[div_le_iff₀ (gap_pos (by linarith:0<T))]
 nlinarith only[mulR h (exp_pos (-T)).le,he]
lemma atom_large_bound {t w A b θ c u:ℝ} {N:ℕ} (hN:0<N)
   (ht:0<t) (htb:t≤b) (hb:b≤2)
   (hw:0≤w) (hwa:w*t≤A) (hA:A≤2)
   (hθ:w*t≤θ) (hπ:θ≤π) (hc:c≤capLoss A b)
   (hc':0≤c) (hT:3.5≤(N:ℝ)*t) (hu:0≤u)
   (hnum:(17/16)^2≤u^2*(1+c*w^2)):
   atom (exp (-t)) N θ 1≤u:=by
 have hx:0<(N:ℝ)*t:=by positivity
 have hr:=pow_le_pow_left₀ (halfCot_pos hx).le (halfCot_large hT) 2
 apply cap_of_sq hu
 apply le_of_mul_le_mul_right _ (show 0<1+c*w^2 by positivity)
 exact (atom_large_cap hN ht htb hb hw hwa hA hθ hπ hc).trans (hr.trans hnum)
lemma capLoss_table:
   0.95≤capLoss (8/12) (3.5/12)∧0.87≤capLoss (8/7) (3.5/7)∧
   0.80≤capLoss (8/6) (3.5/6)∧0.93^2≤capLoss (1.5*0.65) 0.65∧
   0.89^2≤capLoss (2.2*0.65) 0.65:=by
 norm_num[capLoss]
lemma atom_large_table {t θ:ℝ} {N:ℕ} (hN:0<N)
   (ht:0<t) (hb:t≤0.65) (hT:3.5≤(N:ℝ)*t) (hπ:θ≤π):
   (t≤θ→atom (exp (-t)) N θ 1≤0.78)∧
   (1.2*t≤θ→atom (exp (-t)) N θ 1≤0.71)∧
   (1.5*t≤θ→atom (exp (-t)) N θ 1≤0.63)∧
   (2.2*t≤θ→atom (exp (-t)) N θ 1≤0.50):=by
 obtain ⟨_,_,_,h₁,h₂⟩:=capLoss_table
 refine ⟨?_,?_,?_,?_⟩
 · intro h
   exact atom_large_bound (w:=1) hN ht hb (by norm_num) (by norm_num)
     (by linarith only[hb]) (by norm_num) (by simpa using h) hπ h₁ (by norm_num)
     hT (by norm_num) (by norm_num)
 · intro h
   exact atom_large_bound (w:=1.2) hN ht hb (by norm_num) (by norm_num)
     (by linarith only[hb]) (by norm_num) h hπ h₁ (by norm_num)
     hT (by norm_num) (by norm_num)
 · intro h
   exact atom_large_bound (w:=1.5) hN ht hb (by norm_num) (by norm_num)
     (by linarith only[hb]) (by norm_num) h hπ h₁ (by norm_num)
     hT (by norm_num) (by norm_num)
 · intro h
   exact atom_large_bound (w:=2.2) hN ht hb (by norm_num) (by norm_num)
     (by linarith only[hb]) (by norm_num) h hπ h₂ (by norm_num)
     hT (by norm_num) (by norm_num)
lemma capTop_first:capTop 1.5≤2.37^2:=by
 have he:(4.47:ℝ)≤exp 1.5:=by
   have h:=exp_half_floor 3
   rw[show ((3:ℕ):ℝ)*(1/2)=1.5 by norm_num] at h
   exact le_trans (by norm_num) h
 have hv:v 1.5<0.836:=by
   unfold v
   exact geometric_lt (by norm_num) (by norm_num) (by norm_num) he (by norm_num) (by norm_num)
 unfold capTop
 linarith only[hv]
lemma capTop_middle:capTop 2.5≤2.95^2:=by
 have he:(12.15:ℝ)≤exp 2.5:=by
   have h:=exp_half_floor 5
   rw[show ((5:ℕ):ℝ)*(1/2)=2.5 by norm_num] at h
   exact le_trans (by norm_num) h
 have hv:v 2.5<0.612:=by
   unfold v
   exact geometric_lt (by norm_num) (by norm_num) (by norm_num) he (by norm_num) (by norm_num)
 unfold capTop
 linarith only[hv]
lemma capTop_last:capTop 3.5≤3.72^2:=by
 have hv:v 3.5<0.396:=by
   unfold v
   exact geometric_lt (by norm_num) (by norm_num) (by norm_num) exp_three_half
     (by norm_num) (by norm_num)
 unfold capTop
 linarith only[hv]
lemma half_tanh_upper {x:ℝ} (hx:0<x):
   (1-exp (-x))/(1+exp (-x))≤x/2:=by
 have hp:=mul_pos hx (halfCot_pos hx)
 have hs:2^2≤(x*halfCot x)^2:=by
   rw[halfCot_scaled hx]
   linarith only[capTop_floor hx,show capTop x=x^2+4*v x from rfl,sq_nonneg x]
 have h:=cap_of_sq hp.le hs
 unfold halfCot at h
 rw[←mul_div_assoc,le_div_iff₀ (gap_pos hx)] at h
 rw[div_le_iff₀ (add_pos zero_lt_one (exp_pos _))]
 nlinarith only[h]
lemma atomTotal_cap {t:ℝ} (ht:0<t) {N d:ℕ} (hN:0<N) (hd:0<d):
   atomTotal (exp (-t)) N d≤π*((d:ℝ)*t/2)*halfCot ((N:ℝ)*t):=by
 have hx:0<(N:ℝ)*t:=by positivity
 have hy:0<(d:ℝ)*t:=by positivity
 have h1:(1:ℝ)≤d:=by exact_mod_cast (show 1≤d from hd)
 have hxy:(N:ℝ)*t≤(d:ℝ)*(((N:ℝ)+1)*t):=by
   exact le_trans (by nlinarith:(N:ℝ)*t≤((N:ℝ)+1)*t)
     (le_mul_of_one_le_left (by positivity) h1)
 rw[atomTotal_formula _ _ _ (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos ht)) hd,
   exp_neg_pow,exp_neg_pow,exp_neg_pow,Nat.cast_add,Nat.cast_one]
 exact mul_le_mul (mulL (half_tanh_upper hy) pi_pos.le)
   (halfCot_anti hx hxy) (halfCot_pos (hx.trans_le hxy)).le (by positivity)
lemma atomTotal_small {t:ℝ} (ht:0≤t) {N d:ℕ} (hN:0<N) (hd:0<d)
   (hT:(N:ℝ)*t≤3.5):
   atomTotal (exp (-t)) N d≤6*(d:ℝ)/(N:ℝ):=by
 have hn:0<(N:ℝ):=by positivity
 have hd':(1:ℝ)≤d:=by exact_mod_cast (show 1≤d from hd)
 have hπ:=GW.Trig.pi_bounds.2
 rw[le_div_iff₀ hn]
 rcases ht.eq_or_lt with h | h
 · subst t
   rw[neg_zero,exp_zero,atomTotal_one,div_mul_eq_mul_div,
     div_le_iff₀ (show 0<(N:ℝ)+1 by positivity)]
   nlinarith only[hd',mulR hπ hn.le,
     mulR hd' hn.le,hn]
 · have hx:0<(N:ℝ)*t:=by positivity
   have hs:((N:ℝ)*t*halfCot ((N:ℝ)*t))^2≤3.72^2:=by
     rw[halfCot_scaled hx]
     exact (capTop_mono hx (by norm_num) hT).trans capTop_last
   have hm:=cap_of_sq (by norm_num:(0:ℝ)≤3.72) hs
   refine (mulR (atomTotal_cap h hN hd) hn.le).trans ?_
   have hmul:=mul_le_mul hπ hm (mul_pos hx (halfCot_pos hx)).le (by norm_num)
   nlinarith only[mulR hmul (show 0≤(d:ℝ) by positivity),
     show 0≤(d:ℝ) by positivity]
lemma atomTotal_large {t:ℝ} (ht:0<t) {N d:ℕ} (hN:0<N) (hd:0<d)
   (hT:3.5≤(N:ℝ)*t):
   atomTotal (exp (-t)) N d≤π*(17/32)*((d:ℝ)*t):=by
 refine (atomTotal_cap ht hN hd).trans ?_
 have h:=mulL (halfCot_large hT)
   (show 0≤π*((d:ℝ)*t/2) by positivity)
 nlinarith only[h]
end GW.Cycle
end
section
namespace GW.Cycle
open Real Finset
private lemma cap_mesh {t U k:ℝ} {N:ℕ} (ht:0≤t) (hk:0<k)
   (hN:k≤(N:ℝ)) (hT:(N:ℝ)*t≤U):t≤U/k:=by
 rw[le_div_iff₀ hk,mul_comm]
 exact (mulR hN ht).trans hT
private lemma cap_test {t θ U B k c:ℝ} {N:ℕ}
   (ht:0≤t) (hπ:θ≤π) (hk:6≤k) (hN:k≤(N:ℝ))
   (hU:0<U) (hU':U≤3.5) (hT:(N:ℝ)*t≤U)
   (hc:c≤capLoss (8/k) (3.5/k)) (hB:capTop U≤B^2):
   ∀w u:ℝ,(0≤w∧w≤8∧6≤c*w^2∧0≤u∧B^2≤u^2*(U^2+c*w^2))→
     w≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤u:=by
 have hkp:0<k:=by linarith
 have hn:0<N:=by exact_mod_cast (hkp.trans_le hN)
 have hb:=cap_mesh ht hkp hN (hT.trans hU')
 have hA:8≤(N:ℝ)*(8/k):=by
   rw[←mul_div_assoc,le_div_iff₀ hkp]
   linarith only[hN]
 intro w u h hθ
 obtain ⟨hw,hw',hz,hu,hnum⟩:=h
 exact atom_width_bound hn ht hb (by rw[div_le_iff₀ hkp]; linarith) hw
   (hw'.trans hA) (by rw[div_le_iff₀ hkp]; linarith) hθ hπ hc hz hU hT hu (hB.trans hnum)
private lemma at_pi {x:ℝ} (h:π≤x):(3.14:ℝ)≤x:=by
 linarith only[GW.Trig.pi_bounds.1,h]
lemma cap_table7_first {N:ℕ} {t θ:ℝ} (hN:7≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤1.5) (hπ:θ≤π):
   (π≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.73)∧
   (4≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.60)∧
   (8≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.40):=by
 have h:=cap_test (k:=7) ht hπ (by norm_num) (by exact_mod_cast hN)
   (by norm_num) (by norm_num) hT capLoss_table.2.1 capTop_first
 exact ⟨fun hw=>h 3.14 0.73 (by norm_num) (at_pi hw),
   h 4 0.60 (by norm_num),h 8 0.40 (by norm_num)⟩
lemma cap_table7_middle {N:ℕ} {t θ:ℝ} (hN:7≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤2.5) (hπ:θ≤π):
   (π≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.77)∧
   (4≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.66)∧
   (8≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.40):=by
 have h:=cap_test (k:=7) ht hπ (by norm_num) (by exact_mod_cast hN)
   (by norm_num) (by norm_num) hT capLoss_table.2.1 capTop_middle
 exact ⟨fun hw=>h 3.14 0.77 (by norm_num) (at_pi hw),
   h 4 0.66 (by norm_num),h 8 0.40 (by norm_num)⟩
lemma cap_table7_last {N:ℕ} {t θ:ℝ} (hN:7≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤3.5) (hπ:θ≤π):
   (π≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.82)∧
   (3.5≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.78)∧
   (4≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.73)∧
   (5≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.64)∧
   (6≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.57)∧
   (8≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.46):=by
 have h:=cap_test (k:=7) ht hπ (by norm_num) (by exact_mod_cast hN)
   (by norm_num) le_rfl hT capLoss_table.2.1 capTop_last
 exact ⟨fun hw=>h 3.14 0.82 (by norm_num) (at_pi hw),
   h 3.5 0.78 (by norm_num),h 4 0.73 (by norm_num),h 5 0.64 (by norm_num),
   h 6 0.57 (by norm_num),h 8 0.46 (by norm_num)⟩
lemma cap_table6 {N:ℕ} {t θ:ℝ} (hN:6≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤3.5) (hπ:θ≤π) (hw:8≤(N:ℝ)*θ):
   atom (exp (-t)) N θ 1≤0.50:=by
 exact cap_test (k:=6) ht hπ le_rfl (by exact_mod_cast hN)
   (by norm_num) le_rfl hT capLoss_table.2.2.1 capTop_last 8 0.50 (by norm_num) hw
lemma cap_table12_first {N:ℕ} {t θ:ℝ} (hN:12≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤1.5) (hπ:θ≤π):
   (π≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.70)∧
   (4≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.58)∧
   (8≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.40):=by
 have h:=cap_test (k:=12) ht hπ (by norm_num) (by exact_mod_cast hN)
   (by norm_num) (by norm_num) hT capLoss_table.1 capTop_first
 exact ⟨fun hw=>h 3.14 0.70 (by norm_num) (at_pi hw),
   h 4 0.58 (by norm_num),h 8 0.40 (by norm_num)⟩
lemma cap_table12_last {N:ℕ} {t θ:ℝ} (hN:12≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤3.5) (hπ:θ≤π):
   (π≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.81)∧
   (3.5≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.77)∧
   (4≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.72)∧
   (5≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.63)∧
   (6≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.55)∧
   (8≤(N:ℝ)*θ→atom (exp (-t)) N θ 1≤0.45):=by
 have h:=cap_test (k:=12) ht hπ (by norm_num) (by exact_mod_cast hN)
   (by norm_num) le_rfl hT capLoss_table.1 capTop_last
 exact ⟨fun hw=>h 3.14 0.81 (by norm_num) (at_pi hw),
   h 3.5 0.77 (by norm_num),h 4 0.72 (by norm_num),h 5 0.63 (by norm_num),
   h 6 0.55 (by norm_num),h 8 0.45 (by norm_num)⟩
private lemma exp_floor_cap {t x r:ℝ} (ht:t≤x) (hx:0≤x)
   (hx':x≤1) (hr:0≤r) (hnum:r*(1+x+x^2/2+2*x^3/9)≤1):
   r≤exp (-t):=by
 have he:exp x≤1+x+x^2/2+2*x^3/9:=by
   apply le_trans (Real.exp_bound' hx hx' (n:=3) (by norm_num))
   norm_num[Finset.sum_range_succ,Nat.factorial]
   <;>linarith
 rw[exp_neg,←one_div,le_div_iff₀ (exp_pos _)]
 exact (mulL ((exp_le_exp.mpr ht).trans he) hr).trans hnum
lemma cap_geom_transfer {q r v:ℝ} {m N:ℕ} (hr:0≤r) (hr':r<1)
   (hq:r≤q) (hm:m≤N) (hv:0≤v) (hnum:1-r≤v*(1-r^(m+1))):
   1≤v*geom q N 1:=by
 have hq':=hr.trans hq
 have hgeom:geom r m 1≤geom q N 1:=by
   simp only[geom,pow_one]
   calc
     _≤∑i∈range (m+1),q^i:=
       Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ hr hq i)
     _≤_:=Finset.sum_le_sum_of_subset_of_nonneg
       (Finset.range_mono (Nat.add_le_add_right hm 1)) (fun _ _ _=>by positivity)
 refine le_trans ?_ (mulL hgeom hv)
 have he:=geom_eq r m 1
 simp only[pow_one] at he
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hr')
 rw[mul_one,mul_left_comm,he]
 exact hnum
lemma cap_floor_mono {q v w:ℝ} {N:ℕ} (hq:0≤q)
   (hv:1≤v*geom q N 1) (hw:v≤w):1≤w*geom q N 1:=
 hv.trans (mulR hw (zero_le_one.trans (geom_ge_one hq N 1)))
lemma cap_floor7_first {N:ℕ} {t:ℝ} (hN:7≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤1.5):
   1≤0.30*geom (exp (-t)) N 1:=by
 have hb:=cap_mesh (k:=7) ht (by norm_num) (by exact_mod_cast hN) hT
 have hq:=exp_floor_cap (r:=0.75) hb (by norm_num) (by norm_num)
   (by norm_num) (by norm_num)
 exact cap_geom_transfer (by norm_num) (by norm_num) hq hN (by norm_num) (by norm_num)
lemma cap_floor7_middle {N:ℕ} {t:ℝ} (hN:7≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤2.5):
   1≤0.35*geom (exp (-t)) N 1:=by
 have hb:=cap_mesh (k:=7) ht (by norm_num) (by exact_mod_cast hN) hT
 have hq:=exp_floor_cap (r:=0.69) hb (by norm_num) (by norm_num)
   (by norm_num) (by norm_num)
 exact cap_geom_transfer (by norm_num) (by norm_num) hq hN (by norm_num) (by norm_num)
lemma cap_floor7_last {N:ℕ} {t:ℝ} (hN:7≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤3.5):
   1≤0.41*geom (exp (-t)) N 1:=by
 have hb:=cap_mesh (k:=7) ht (by norm_num) (by exact_mod_cast hN) hT
 have hq:=exp_floor_cap (r:=0.60) hb (by norm_num) (by norm_num)
   (by norm_num) (by norm_num)
 exact cap_geom_transfer (by norm_num) (by norm_num) hq hN (by norm_num) (by norm_num)
lemma cap_floor6 {N:ℕ} {t:ℝ} (hN:6≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤3.5):
   1≤0.46*geom (exp (-t)) N 1:=by
 have hb:=cap_mesh (k:=6) ht (by norm_num) (by exact_mod_cast hN) hT
 have hq:=exp_floor_cap (r:=0.55) hb (by norm_num) (by norm_num)
   (by norm_num) (by norm_num)
 exact cap_geom_transfer (by norm_num) (by norm_num) hq hN (by norm_num) (by norm_num)
lemma cap_floor24 {N:ℕ} {t:ℝ} (hN:24≤N)
   (ht:0≤t) (hT:(N:ℝ)*t≤3.5):
   1≤0.20*geom (exp (-t)) N 1:=by
 have hb:=cap_mesh (k:=24) ht (by norm_num) (by exact_mod_cast hN) hT
 have hq:=exp_floor_cap (r:=0.85) hb (by norm_num) (by norm_num)
   (by norm_num) (by norm_num)
 exact cap_geom_transfer (m:=8) (by norm_num) (by norm_num) hq
   (by omega) (by norm_num) (by norm_num)
end GW.Cycle
end
section
namespace GW.Cycle
open Real Set
structure WidthWave (t μ:ℝ) (N M p:ℕ) (F f:ℝ→ℝ):Prop where
 ht:0≤t
 hm:0<M
 hp:4≤p
 hμ:μ=(p:ℝ)*intensity (exp (-t)) N M
 hf:∀x∈Icc (0:ℝ) π,HasDerivAt F (f x) x
 hwave:∀x∈Icc (0:ℝ) π,|f x|≤‖wave (exp (-t)) N M x‖^p
variable {t μ:ℝ} {N M p:ℕ} {F f:ℝ→ℝ}
private lemma eight_div_width (hN:6≤N):8/(N:ℝ)≤π:=by
 have hn:(6:ℝ)≤N:=by exact_mod_cast hN
 rw[div_le_iff₀ (by linarith only[hn]:(0:ℝ)<N)]
 nlinarith only[mul_le_mul (show (3:ℝ)≤π by
   linarith only[GW.Trig.pi_bounds.1]) hn (by norm_num) pi_pos.le]
lemma width_step (h:WidthWave t μ N M p F f) (hN:6≤N)
   {a b L u R:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤8) (hL:b-a≤L)
   (hu:1≤u*geom (exp (-t)) N 1) (hu':u≤1)
   (hc:∀x:ℝ,x≤π→a≤(N:ℝ)*x→atom (exp (-t)) N x 1≤u)
   (hr:(N:ℝ)*|F π-F (b/(N:ℝ))|≤R):
   (N:ℝ)*|F π-F (a/(N:ℝ))|≤L*exp (-(1-u)*μ)+R:=by
 have hn:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
 have ha':0≤a/(N:ℝ):=div_nonneg ha hn.le
 have hb':=(div_le_div_of_nonneg_right hb hn.le).trans (eight_div_width hN)
 have sub:Icc (a/(N:ℝ)) (b/(N:ℝ)) ⊆ Icc (0:ℝ) π:=
   fun _ hx=>⟨ha'.trans hx.1,hx.2.trans hb'⟩
 have hs:=short_arc_cost (exp (-t)) u N M p (exp_pos _).le
   (exp_le_one_iff.mpr (neg_nonpos.mpr h.ht)) h.hm hu hu' _ _
   (div_le_div_of_nonneg_right hab hn.le) F f
   (fun x hx=>h.hf x (sub hx)) (fun x hx=>h.hwave x (sub hx))
   (fun x hx=>hc x (sub hx).2 (by
     rw[mul_comm]
     exact (div_le_iff₀ hn).mp hx.1))
 have hs':=mulL hs hn.le
 rw[←mul_assoc,mul_sub,mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne',
   decay,←h.hμ] at hs'
 have hs'':=hs'.trans (mulR hL (exp_pos _).le)
 have ht:=mulL
   (abs_sub_le (F π) (F (b/(N:ℝ))) (F (a/(N:ℝ)))) hn.le
 rw[mul_add,add_comm] at ht
 exact ht.trans (add_le_add hs'' hr)
lemma width_terminal (h:WidthWave t μ N M p F f) (hN:6≤N)
   (hT:(N:ℝ)*t≤3.5) {w v:ℝ} (hw:0<w) (hwv:w≤v) (hv:v≤1)
   (hfl:1≤w*geom (exp (-t)) N 1)
   (hc:∀x:ℝ,x≤π→8≤(N:ℝ)*x→atom (exp (-t)) N x 1≤v):
   (N:ℝ)*|F π-F (8/(N:ℝ))|≤
     6*(exp (-(1-v)*μ)/v^2+(M:ℝ)*exp (-(1-w)*μ)/w):=by
 have hn:0<N:=by omega
 have hn':(0:ℝ)<N:=by positivity
 have ha:0≤8/(N:ℝ):=by positivity
 have sub:Icc (8/(N:ℝ)) π ⊆ Icc (0:ℝ) π:=fun _ hx=>⟨ha.trans hx.1,hx.2⟩
 have hC:atomTotal (exp (-t)) N 1≤6/(N:ℝ):=by
   simpa using atomTotal_small h.ht hn one_pos hT
 have hK (d:ℕ) (hd:0<d) (hd':d≤M):
     atomTotal (exp (-t)) N d≤6*(M:ℝ)/(N:ℝ):=
   (atomTotal_small h.ht hn hd hT).trans
     (div_le_div_of_nonneg_right (mulL
       (by exact_mod_cast hd':(d:ℝ)≤M) (by norm_num)) hn'.le)
 have hp:2≤p:=le_trans (by norm_num) h.hp
 have hv0:=hw.trans_le hwv
 have hl:=long_arc_cost (exp (-t)) v w N M p (exp_pos _).le
   (exp_le_one_iff.mpr (neg_nonpos.mpr h.ht)) h.hm hp hv0
   (cap_floor_mono (exp_pos _).le hfl hwv) hv hw hfl (hwv.trans hv)
   _ _ ha (eight_div_width hN) le_rfl F f
   (fun x hx=>h.hf x (sub hx)) (fun x hx=>h.hwave x (sub hx))
   (fun x hx=>hc x hx.2 (by
     rw[mul_comm]
     exact (div_le_iff₀ hn').mp hx.1)) _ _ hC hK
 refine (mulL hl hn'.le).trans_eq ?_
 simp only[decay,←h.hμ]
 field_simp
 <;>ring
private lemma width_three (h:WidthWave t μ N M p F f) (hN:6≤N)
   (hT:(N:ℝ)*t≤3.5) {w u r v:ℝ}
   (hfl:1≤w*geom (exp (-t)) N 1)
   (hord:0<w∧w≤v∧v≤r∧r≤u∧u≤1)
   (hc:∀x:ℝ,x≤π→
     (π≤(N:ℝ)*x→atom (exp (-t)) N x 1≤u)∧
     (4≤(N:ℝ)*x→atom (exp (-t)) N x 1≤r)∧
     (8≤(N:ℝ)*x→atom (exp (-t)) N x 1≤v)):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.86*exp (-(1-u)*μ)+4*exp (-(1-r)*μ)+
     6*(exp (-(1-v)*μ)/v^2+(M:ℝ)*exp (-(1-w)*μ)/w):=by
 obtain ⟨hw,hwv,hvr,hru,hu⟩:=hord
 have hr:=hru.trans hu
 have hv:=hvr.trans hr
 have h8:=width_terminal h hN hT hw hwv hv hfl (fun x hx=>(hc x hx).2.2)
 have hfr:=cap_floor_mono (exp_pos _).le hfl (hwv.trans hvr)
 have h4:=width_step h hN (a:=4) (b:=8) (L:=4) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hfr hr (fun x hx=>(hc x hx).2.1) h8
 rw[add_assoc]
 exact width_step h hN (b:=4) (L:=0.86) pi_pos.le
   (by linarith only[GW.Trig.pi_bounds.2])
   (by norm_num) (by linarith only[GW.Trig.pi_bounds.1])
   (cap_floor_mono (exp_pos _).le hfr hru) hu (fun x hx=>(hc x hx).1) h4
private lemma width_six (h:WidthWave t μ N M p F f) (hN:6≤N)
   (hT:(N:ℝ)*t≤3.5) {w u r s y z v:ℝ}
   (hfl:1≤w*geom (exp (-t)) N 1)
   (hord:0<w∧w≤v∧v≤z∧z≤y∧y≤s∧s≤r∧r≤u∧u≤1)
   (hc:∀x:ℝ,x≤π→
     (π≤(N:ℝ)*x→atom (exp (-t)) N x 1≤u)∧
     (3.5≤(N:ℝ)*x→atom (exp (-t)) N x 1≤r)∧
     (4≤(N:ℝ)*x→atom (exp (-t)) N x 1≤s)∧
     (5≤(N:ℝ)*x→atom (exp (-t)) N x 1≤y)∧
     (6≤(N:ℝ)*x→atom (exp (-t)) N x 1≤z)∧
     (8≤(N:ℝ)*x→atom (exp (-t)) N x 1≤v)):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.36*exp (-(1-u)*μ)+0.5*exp (-(1-r)*μ)+exp (-(1-s)*μ)+
     exp (-(1-y)*μ)+2*exp (-(1-z)*μ)+
     6*(exp (-(1-v)*μ)/v^2+(M:ℝ)*exp (-(1-w)*μ)/w):=by
 obtain ⟨hw,hwv,hvz,hzy,hys,hsr,hru,hu⟩:=hord
 have hr:=hru.trans hu
 have hs:=hsr.trans hr
 have hy:=hys.trans hs
 have hz:=hzy.trans hy
 have h8:=width_terminal h hN hT hw hwv (hvz.trans hz) hfl
   (fun x hx=>(hc x hx).2.2.2.2.2)
 have hfz:=cap_floor_mono (exp_pos _).le hfl (hwv.trans hvz)
 have hfy:=cap_floor_mono (exp_pos _).le hfz hzy
 have hfs:=cap_floor_mono (exp_pos _).le hfy hys
 have hfr:=cap_floor_mono (exp_pos _).le hfs hsr
 have h6:=width_step h hN (a:=6) (b:=8) (L:=2) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hfz hz (fun x hx=>(hc x hx).2.2.2.2.1) h8
 have h5:=width_step h hN (a:=5) (b:=6) (L:=1) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hfy hy (fun x hx=>(hc x hx).2.2.2.1) h6
 have h4:=width_step h hN (a:=4) (b:=5) (L:=1) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hfs hs (fun x hx=>(hc x hx).2.2.1) h5
 have h35:=width_step h hN (a:=3.5) (b:=4) (L:=0.5) (by norm_num) (by norm_num)
   (by norm_num) (by norm_num) hfr hr (fun x hx=>(hc x hx).2.1) h4
 have hall:=width_step h hN (b:=3.5) (L:=0.36) pi_pos.le
   (by linarith only[GW.Trig.pi_bounds.2]) (by norm_num)
   (by linarith only[GW.Trig.pi_bounds.1])
   (cap_floor_mono (exp_pos _).le hfr hru) hu (fun x hx=>(hc x hx).1) h35
 simpa only[add_assoc,one_mul] using hall
lemma width_tail7_first (h:WidthWave t μ N M p F f) (hN:7≤N)
   (hT:(N:ℝ)*t≤1.5):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.86*exp (-0.27*μ)+4*exp (-0.40*μ)+
     6*(exp (-0.60*μ)/0.40^2+(M:ℝ)*exp (-0.70*μ)/0.30):=by
 have hh:=width_three h (by omega) (hT.trans (by norm_num))
   (u:=0.73) (r:=0.60) (v:=0.40) (cap_floor7_first hN h.ht hT)
   (by norm_num) (fun _ hx=>cap_table7_first hN h.ht hT hx)
 rw[show (1-0.73:ℝ)=0.27 by norm_num,show (1-0.60:ℝ)=0.40 by norm_num,
   show (1-0.40:ℝ)=0.60 by norm_num,show (1-0.30:ℝ)=0.70 by norm_num] at hh
 exact hh
lemma width_tail7_middle (h:WidthWave t μ N M p F f) (hN:7≤N)
   (hT:(N:ℝ)*t≤2.5):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.86*exp (-0.23*μ)+4*exp (-0.34*μ)+
     6*(exp (-0.60*μ)/0.40^2+(M:ℝ)*exp (-0.65*μ)/0.35):=by
 have hh:=width_three h (by omega) (hT.trans (by norm_num))
   (u:=0.77) (r:=0.66) (v:=0.40) (cap_floor7_middle hN h.ht hT)
   (by norm_num) (fun _ hx=>cap_table7_middle hN h.ht hT hx)
 rw[show (1-0.77:ℝ)=0.23 by norm_num,show (1-0.66:ℝ)=0.34 by norm_num,
   show (1-0.40:ℝ)=0.60 by norm_num,show (1-0.35:ℝ)=0.65 by norm_num] at hh
 exact hh
lemma width_tail7_last (h:WidthWave t μ N M p F f) (hN:7≤N)
   (hT:(N:ℝ)*t≤3.5):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.36*exp (-0.18*μ)+0.5*exp (-0.22*μ)+exp (-0.27*μ)+
     exp (-0.36*μ)+2*exp (-0.43*μ)+
     6*(exp (-0.54*μ)/0.46^2+(M:ℝ)*exp (-0.59*μ)/0.41):=by
 have hh:=width_six h (by omega) hT
   (u:=0.82) (r:=0.78) (s:=0.73) (y:=0.64) (z:=0.57) (v:=0.46)
   (cap_floor7_last hN h.ht hT) (by norm_num) (fun _ hx=>cap_table7_last hN h.ht hT hx)
 rw[show (1-0.82:ℝ)=0.18 by norm_num,show (1-0.78:ℝ)=0.22 by norm_num,
   show (1-0.73:ℝ)=0.27 by norm_num,show (1-0.64:ℝ)=0.36 by norm_num,
   show (1-0.57:ℝ)=0.43 by norm_num,show (1-0.46:ℝ)=0.54 by norm_num,
   show (1-0.41:ℝ)=0.59 by norm_num] at hh
 exact hh
lemma width_tail24_first (h:WidthWave t μ N M p F f) (hN:24≤N)
   (hT:(N:ℝ)*t≤1.5):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.86*exp (-0.30*μ)+4*exp (-0.42*μ)+
     6*(exp (-0.60*μ)/0.40^2+(M:ℝ)*exp (-0.80*μ)/0.20):=by
 have ht':(N:ℝ)*t≤3.5:=hT.trans (by norm_num)
 have hh:=width_three h (by omega) ht'
   (u:=0.70) (r:=0.58) (v:=0.40) (cap_floor24 hN h.ht ht')
   (by norm_num) (fun _ hx=>cap_table12_first (by omega) h.ht hT hx)
 rw[show (1-0.70:ℝ)=0.30 by norm_num,show (1-0.58:ℝ)=0.42 by norm_num,
   show (1-0.40:ℝ)=0.60 by norm_num,show (1-0.20:ℝ)=0.80 by norm_num] at hh
 exact hh
lemma width_tail24_last (h:WidthWave t μ N M p F f) (hN:24≤N)
   (hT:(N:ℝ)*t≤3.5):
   (N:ℝ)*|F π-F (π/(N:ℝ))|≤
     0.36*exp (-0.19*μ)+0.5*exp (-0.23*μ)+exp (-0.28*μ)+
     exp (-0.37*μ)+2*exp (-0.45*μ)+
     6*(exp (-0.55*μ)/0.45^2+(M:ℝ)*exp (-0.80*μ)/0.20):=by
 have hh:=width_six h (by omega) hT
   (u:=0.81) (r:=0.77) (s:=0.72) (y:=0.63) (z:=0.55) (v:=0.45)
   (cap_floor24 hN h.ht hT) (by norm_num) (fun _ hx=>cap_table12_last (by omega) h.ht hT hx)
 rw[show (1-0.81:ℝ)=0.19 by norm_num,show (1-0.77:ℝ)=0.23 by norm_num,
   show (1-0.72:ℝ)=0.28 by norm_num,show (1-0.63:ℝ)=0.37 by norm_num,
   show (1-0.55:ℝ)=0.45 by norm_num,show (1-0.45:ℝ)=0.55 by norm_num,
   show (1-0.20:ℝ)=0.80 by norm_num] at hh
 exact hh
lemma width_tail6 (h:WidthWave t μ N M p F f) (hN:6≤N)
   (hT:(N:ℝ)*t≤3.5):
   (N:ℝ)*|F π-F 0|≤
     8+6*(exp (-0.50*μ)/0.50^2+(M:ℝ)*exp (-0.54*μ)/0.46):=by
 have h8:=width_terminal h hN hT (w:=0.46) (v:=0.50)
   (by norm_num) (by norm_num) (by norm_num) (cap_floor6 hN h.ht hT)
   (fun _ hx=>cap_table6 hN h.ht hT hx)
 have hh:=width_step h hN (a:=0) (b:=8) (L:=8) (u:=1)
   le_rfl (by norm_num) le_rfl (by norm_num)
   (by rw[one_mul]; exact geom_ge_one (exp_pos _).le N 1) le_rfl
   (fun x _ _=>atom_one (exp_pos _).le N x 1) h8
 rw[show (1-0.50:ℝ)=0.50 by norm_num,show (1-0.46:ℝ)=0.54 by norm_num] at hh
 simpa only[zero_div,sub_self,neg_zero,zero_mul,Real.exp_zero,mul_one] using hh
end GW.Cycle
end
section
namespace GW.Cycle
open Real GW.Tilt
def meanC (x:ℝ):ℝ:=1+x/2*slopeF (x/2)
lemma meanC_zero:meanC 0=1:=by simp[meanC]
lemma one_le_meanC {x:ℝ} (hx:0≤x):1≤meanC x:=by
 rcases hx.eq_or_lt with he | hx
 · subst x
   exact meanC_zero.ge
 unfold meanC
 exact le_add_of_nonneg_right (mul_nonneg (by positivity)
   (slopeF_nonneg (x/2) (by positivity)))
lemma meanC_mono {x y:ℝ} (hx:0≤x) (hxy:x≤y):meanC x≤meanC y:=by
 rcases hx.eq_or_lt with he | hx
 · subst x
   rw[meanC_zero]
   exact one_le_meanC hxy
 have hx':0<x/2:=by positivity
 have hxy':=div_le_div_of_nonneg_right hxy (by norm_num:(0:ℝ)≤2)
 unfold meanC
 exact add_le_add le_rfl (mul_le_mul hxy'
   (slopeF_mono hx' (hx'.trans_le hxy') hxy') (slopeF_nonneg _ hx')
   (hx'.trans_le hxy').le)
lemma meanC_mul {x:ℝ} (hx:0<x):
   meanC x*(1-exp (-x))=x/2*(1+exp (-x)):=by
 have hy:0<x/2:=by positivity
 have hs:=hy.trans_le (sinhAbove _ hy.le)
 have he:exp (x/2)*exp (-(x/2))=1:=by
   rw[←exp_add,add_neg_cancel,exp_zero]
 have he':exp (-(x/2))*exp (-(x/2))=exp (-x):=by
   rw[←exp_add,show -(x/2)+-(x/2)=-x by ring]
 have hsub:1-exp (-x)=2*sinh (x/2)*exp (-(x/2)):=by
   rw[sinh_eq]
   nlinarith only[he,he']
 have hadd:1+exp (-x)=2*cosh (x/2)*exp (-(x/2)):=by
   rw[cosh_eq]
   nlinarith only[he,he']
 unfold meanC slopeF
 rw[hsub,hadd]
 field_simp<;>ring
private lemma meanC_cap {x b:ℝ} (hx:0<x) (hb:0≤b-x/2)
   (n:ℕ) (hn:b+x/2≤(b-x/2)*
     ∑i∈Finset.range n,x^i/(i.factorial:ℝ)):
   meanC x≤b:=by
 have he:=hn.trans (mulL (sum_le_exp_of_nonneg hx.le n) hb)
 have h:=mulR he (exp_pos (-x)).le
 rw[mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one] at h
 apply le_of_mul_le_mul_right _ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx)))
 linarith only[h,meanC_mul hx]
lemma meanC_15:meanC 1.5≤1.185:=by
 refine meanC_cap (by norm_num) (by norm_num) 6 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
lemma meanC_25:meanC 2.5≤1.48:=by
 refine meanC_cap (by norm_num) (by norm_num) 7 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
lemma meanC_35:meanC 3.5≤1.86:=by
 refine meanC_cap (by norm_num) (by norm_num) 10 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
lemma meanC_wide:meanC (3.5/6)≤1.05:=by
 refine meanC_cap (by norm_num) (by norm_num) 4 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
private lemma first_sum_floor {t:ℝ} (ht:0<t) (N:ℕ):
   (1+t/2)*(1-exp (-t)^N)≤t*geom (exp (-t)) N 1:=by
 have hq:=exp_lt_one_iff.mpr (neg_neg_of_pos ht)
 have hq₀:=(exp_pos (-t)).le
 have hstep:(1+t/2)*(1-exp (-t))≤t:=by
   have h:=mulR (one_le_meanC ht.le) (sub_nonneg.mpr hq.le)
   rw[meanC_mul ht] at h
   linarith only[h]
 have hg:=geom_eq (exp (-t)) N 1
 rw[pow_one,pow_one,pow_succ] at hg
 have hgap:1-exp (-t)^N≤(1-exp (-t))*geom (exp (-t)) N 1:=by
   rw[hg]
   exact sub_le_sub_left (mul_le_of_le_one_right (pow_nonneg hq₀ N) hq.le) _
 refine (mulL hgap (by positivity:0≤1+t/2)).trans ?_
 rw[←mul_assoc]
 exact mulR hstep (zero_le_one.trans (geom_ge_one hq₀ N 1))
private lemma meanC_cost {P T r:ℝ} (hP:0<P) (hT:0<T) (hr:P≤r*T):
   P*(1-exp (-T)*exp (-P))≤
     (meanC P+r*meanC T)*(1-exp (-T))*(1-exp (-P)):=by
 have hgap:=sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hP)).le
 have h:=mulR hr (mul_nonneg
   (show 0≤1+exp (-T) by positivity) hgap)
 calc
   _≤P/2*(1+exp (-P))*(1-exp (-T))+
       r*(T/2*(1+exp (-T)))*(1-exp (-P)):=by nlinarith only[h]
   _=_:=by rw[←meanC_mul hP,←meanC_mul hT]; ring
private lemma nat_exp_neg (N:ℕ) (t:ℝ):
   exp (-((N:ℝ)*t))=exp (-t)^N:=by
 rw[←mul_neg,exp_nat_mul]
private lemma intensity_posTilt {M N:ℕ} {t r:ℝ} (hM:0<M) (hN:0<N)
   (ht:0<t) (hmn:(M:ℝ)≤r*N):
   (M:ℝ)*(1+t/2)≤ intensity (exp (-t)) N M*
     (meanC ((M:ℝ)*t)+r*meanC ((N:ℝ)*t)):=by
 let q:=exp (-t)
 let C:=meanC ((M:ℝ)*t)+r*meanC ((N:ℝ)*t)
 have hq:q<1:=exp_lt_one_iff.mpr (neg_neg_of_pos ht)
 have hq₀:0≤q:=(exp_pos _).le
 have hT:0<1-q^N:=sub_pos.mpr (pow_lt_one₀ hq₀ hq (by omega))
 have hP:0<1-q^M:=sub_pos.mpr (pow_lt_one₀ hq₀ hq (by omega))
 have hD:0<1-q^(N+M):=
   sub_pos.mpr (pow_lt_one₀ hq₀ hq (by omega))
 have hc:(M:ℝ)*t*(1-q^(N+M))≤C*(1-q^N)*(1-q^M):=by
   have hrt:=mulR hmn ht.le
   rw[mul_assoc] at hrt
   have h:=meanC_cost (show 0<(M:ℝ)*t by positivity)
     (show 0<(N:ℝ)*t by positivity) hrt
   rw[nat_exp_neg,nat_exp_neg] at h
   rw[pow_add]
   exact h
 have hi:intensity q N M*(1-q^(N+M))=geom q N 1*(1-q^M):=by
   rw[intensity,fraction,if_neg hq.ne,mul_assoc,div_mul_cancel₀ _ hD.ne']
 have hi₀:0≤ intensity q N M:=by
   rw[intensity,fraction,if_neg hq.ne]
   exact mul_nonneg (zero_le_one.trans (geom_ge_one hq₀ N 1)) (div_nonneg hP.le hD.le)
 change (M:ℝ)*(1+t/2)≤ intensity q N M*C
 apply le_of_mul_le_mul_right _ (mul_pos hT hP)
 calc
   _=(M:ℝ)*((1+t/2)*(1-q^N))*(1-q^M):=by ring
   _≤(M:ℝ)*(t*geom q N 1)*(1-q^M):=
     mulR
       (mulL (first_sum_floor ht N) (Nat.cast_nonneg M)) hP.le
   _=(M:ℝ)*t*(geom q N 1*(1-q^M)):=by ring
   _=intensity q N M*((M:ℝ)*t*(1-q^(N+M))):=by rw[←hi]; ring
   _≤ intensity q N M*(C*(1-q^N)*(1-q^M)):=
     mulL hc hi₀
   _=_:=by ring
lemma intensity_cost {M N:ℕ} {t r:ℝ} (hM:0<M) (hN:0<N)
   (ht:0≤t) (hmn:(M:ℝ)≤r*N):
   (M:ℝ)*(1+t/2)≤ intensity (exp (-t)) N M*
     (meanC ((M:ℝ)*t)+r*meanC ((N:ℝ)*t)):=by
 rcases ht.eq_or_lt with he | ht
 · subst t
   have hg:geom 1 N 1=(N:ℝ)+1:=by simp[geom]
   rw[neg_zero,exp_zero,intensity,hg,fraction,if_pos rfl]
   simp only[mul_zero,meanC_zero,zero_div,add_zero,mul_one,Nat.cast_add]
   rw[←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
   have h:=mulL hmn (Nat.cast_nonneg M)
   have hr:0≤r:=nonneg_of_mul_nonneg_left ((Nat.cast_nonneg M).trans hmn)
     (Nat.cast_pos.mpr hN)
   nlinarith only[h,show 0≤(M:ℝ)*(1+r) by positivity]
 · exact intensity_posTilt hM hN ht hmn
lemma intensity_from_caps {M N:ℕ} {p t r u a b:ℝ}
   (hM:0<M) (hN:0<N) (hp:0≤p) (ht:0≤t)
   (hr:0≤r) (hmn:(M:ℝ)≤r*N)
   (ha:meanC ((M:ℝ)*t)≤a) (hb:meanC ((N:ℝ)*t)≤b)
   (hu:0≤u) (hnum:u*(a+r*b)≤1+t/2):
   u*(p*M)≤p*intensity (exp (-t)) N M:=by
 let C:=meanC ((M:ℝ)*t)+r*meanC ((N:ℝ)*t)
 have hC:0<C:=by
   have h₁:=one_le_meanC (show 0≤(M:ℝ)*t by positivity)
   have h₂:=one_le_meanC (show 0≤(N:ℝ)*t by positivity)
   exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le h₁)
     (mul_nonneg hr (zero_le_one.trans h₂))
 have hc:u*C≤1+t/2:=
   (mulL (add_le_add ha (mulL hb hr)) hu).trans hnum
 rw[mul_left_comm]
 apply mulL _ hp
 apply le_of_mul_le_mul_right _ hC
 rw[mul_comm u,mul_assoc]
 exact (mulL hc (Nat.cast_nonneg M)).trans
   (intensity_cost hM hN ht hmn)
private lemma intensity_square_cap {M N:ℕ} {p t u b:ℝ}
   (hM:0<M) (hMN:M≤N) (hp:0≤p) (ht:0≤t)
   (hb:meanC ((N:ℝ)*t)≤b)
   (hu:0≤u) (hnum:u*(b+1*b)≤1+t/2):
   u*(p*M)≤p*intensity (exp (-t)) N M:=by
 have hmn:(M:ℝ)≤N:=Nat.cast_le.mpr hMN
 have ha:=(meanC_mono (by positivity) (mulR hmn ht)).trans hb
 exact intensity_from_caps hM (hM.trans_le hMN) hp ht zero_le_one
   (by simpa only[one_mul] using hmn) ha hb hu hnum
lemma smallMean_linear {M N:ℕ} {p t:ℝ} (hM:0<M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t):
   ((N:ℝ)*t≤1.5→0.42*(p*M)≤p*intensity (exp (-t)) N M)∧
   ((N:ℝ)*t≤2.5→0.33*(p*M)≤p*intensity (exp (-t)) N M)∧
   ((N:ℝ)*t≤3.5→(4/15)*(p*M)≤p*intensity (exp (-t)) N M):=by
 refine ⟨?_,?_,?_⟩
 · intro hT
   exact intensity_square_cap hM hMN hp ht ((meanC_mono (by positivity) hT).trans meanC_15)
     (by norm_num) (by linarith only[ht])
 · intro hT
   exact intensity_square_cap hM hMN hp ht ((meanC_mono (by positivity) hT).trans meanC_25)
     (by norm_num) (by linarith only[ht])
 · intro hT
   exact intensity_square_cap hM hMN hp ht ((meanC_mono (by positivity) hT).trans meanC_35)
     (by norm_num) (by linarith only[ht])
lemma smallMean_short {M N:ℕ} {p t:ℝ} (hM:0<M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t) (hT:(N:ℝ)*t≤3.5)
   (hd:N≤14∨3*M≤2*N):
   (2/7)*(p*M)≤p*intensity (exp (-t)) N M:=by
 have hb:=(meanC_mono (by positivity) hT).trans meanC_35
 rcases hd with hn | hn
 · rcases le_total ((N:ℝ)*t) 2.5 with h | h
   · exact intensity_square_cap hM hMN hp ht ((meanC_mono (by positivity) h).trans meanC_25)
       (by norm_num) (by linarith only[ht])
   · have hn':(N:ℝ)≤14:=by exact_mod_cast hn
     have hmesh:=h.trans (mulR hn' ht)
     exact intensity_square_cap hM hMN hp ht hb (by norm_num) (by linarith only[hmesh])
 · have hn':(3:ℝ)*M≤2*N:=by exact_mod_cast hn
   have hmn:(M:ℝ)≤N:=Nat.cast_le.mpr hMN
   have ha:=(meanC_mono (by positivity) (mulR hmn ht)).trans hb
   exact intensity_from_caps hM (hM.trans_le hMN) hp ht
     (by norm_num:(0:ℝ)≤2/3) (by linarith only[hn']) ha hb
     (by norm_num) (by linarith only[ht])
lemma smallMean_floor {M N:ℕ} {p t:ℝ} (hM:0<M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t) (hT:(N:ℝ)*t≤3.5)
   (hJ:56≤p*M) (hd:p*M<60→N≤14∨3*M≤2*N):
   max 16 ((4/15)*(p*M))≤p*intensity (exp (-t)) N M:=by
 have h:=(smallMean_linear hM hMN hp ht).2.2 hT
 refine max_le ?_ h
 rcases lt_or_ge (p*M) 60 with hlt | hge
 · linarith only[smallMean_short hM hMN hp ht hT (hd hlt),hJ]
 · linarith only[h,hge]
lemma smallMean_exceptional {M N:ℕ} {p t:ℝ} (hM:0<M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t) (hT:(N:ℝ)*t≤3.5) (hJ:66≤p*M):
   17.6≤p*intensity (exp (-t)) N M:=by
 linarith only[(smallMean_linear hM hMN hp ht).2.2 hT,hJ]
lemma smallMean_wide {M N:ℕ} {p t:ℝ} (hM:0<M) (hMN:6*M≤N)
   (hp:0≤p) (ht:0≤t):
   ((N:ℝ)*t≤1.5→0.75*(p*M)≤p*intensity (exp (-t)) N M)∧
   ((N:ℝ)*t≤3.5→0.72*(p*M)≤p*intensity (exp (-t)) N M):=by
 have hN:=(Nat.mul_pos (by norm_num:0<6) hM).trans_le hMN
 have hn:(6:ℝ)*M≤N:=by exact_mod_cast hMN
 have hmn:(M:ℝ)≤1/6*N:=by linarith only[hn]
 have ha (hT:(N:ℝ)*t≤3.5):meanC ((M:ℝ)*t)≤1.05:=by
   refine (meanC_mono (by positivity) ?_).trans meanC_wide
   linarith only[mulR hn ht,hT]
 constructor
 · intro hT
   exact intensity_from_caps hM hN hp ht (by norm_num) hmn (ha (by linarith only[hT]))
     ((meanC_mono (by positivity) hT).trans meanC_15)
     (by norm_num) (by linarith only[ht])
 · intro hT
   exact intensity_from_caps hM hN hp ht (by norm_num) hmn (ha hT)
     ((meanC_mono (by positivity) hT).trans meanC_35)
     (by norm_num) (by linarith only[ht])
end GW.Cycle
end
section
namespace GW.Central
open Real
def farTail (m μ v s:ℝ):ℝ:=
 6*(1/v^2*exp (-(1-v)*μ)+m/s*exp (-(1-s)*μ))
def twoArcTail (a m μ u₁ u₂ s:ℝ):ℝ:=
 a*(0.86*exp (-(1-u₁)*μ)+4*exp (-(1-u₂)*μ)+
   farTail m μ 0.40 s)
def fiveArcTail (a m μ u₁ u₂ u₃ u₄ u₅ v s:ℝ):ℝ:=
 a*(0.36*exp (-(1-u₁)*μ)+0.5*exp (-(1-u₂)*μ)+
   exp (-(1-u₃)*μ)+exp (-(1-u₄)*μ)+2*exp (-(1-u₅)*μ)+
   farTail m μ v s)
private structure TailEnvelope (a m μ A M U:ℝ):Prop where
 a₀:0≤a
 m₀:0≤m
 A₀:0≤A
 M₀:0≤M
 U₀:0<U
 hu:U≤μ
 ha:a≤A*(μ/U)
 hm:m≤M*(μ/U)
private lemma tailRatio {J L U μ b:ℝ} (hU:0<U) (hL:0≤L)
   (hμ:b*J≤μ) (he:U=b*L):J≤L*(μ/U):=by
 rw[←mul_div_assoc,le_div_iff₀ hU,he]
 nlinarith only[mulL hμ hL]
private lemma tailEnvelope {a m μ A M U J c L:ℝ} (ha₀:0≤a) (hm₀:0≤m)
   (hJ:0≤J) (ha:a≤c*√J) (hm:m≤J/4)
   (hA:0≤A) (hM:0≤M) (hU:0<U) (hu:U≤μ)
   (hL:J≤L*(μ/U)) (hc:c^2*L≤A^2) (h₄:L/4≤M):
   TailEnvelope a m μ A M U:=by
 have hz:1≤μ/U:=(le_div_iff₀ hU).mpr (by simpa only[one_mul] using hu)
 have hz₀:=zero_le_one.trans hz
 refine ⟨ha₀,hm₀,hA,hM,hU,hu,?_,?_⟩
 · apply (pow_le_pow_iff_left₀ ha₀ (mul_nonneg hA hz₀)
     (by norm_num:(2:ℕ)≠0)).mp
   have hsq:=pow_le_pow_left₀ ha₀ ha 2
   rw[mul_pow,Real.sq_sqrt hJ] at hsq
   rw[mul_pow]
   calc
     _≤c^2*J:=hsq
     _≤c^2*(L*(μ/U)):=mulL hL (sq_nonneg c)
     _=c^2*L*(μ/U):=(mul_assoc _ _ _).symm
     _≤A^2*(μ/U)^2:=
       mul_le_mul hc (by rw[pow_two]; exact le_mul_of_one_le_right hz₀ hz)
         hz₀ (sq_nonneg A)
 · linarith only[hm,hL,mulR h₄ hz₀]
private lemma tailPower (k:ℕ) {μ U v e:ℝ} (hU:0<U) (hu:U≤μ)
   (hk:(k:ℝ)≤(1-v)*U) (he:cubicBound 32 ((1-v)*U)≤e):
   (μ/U)^k*exp (-(1-v)*μ)≤e:=by
 have hz:1≤μ/U:=(le_div_iff₀ hU).mpr (by simpa only[one_mul] using hu)
 have h:=pow_exp_antitone k (b:=(1-v)*U) zero_lt_one hz
   (by simpa only[mul_one] using hk)
 rw[one_pow,one_mul,mul_one,
   show -((1-v)*U*(μ/U))=-(1-v)*μ by field_simp<;>ring] at h
 exact h.trans ((exp_neg_cubic (by norm_num:0<(32:ℕ))
   ((Nat.cast_nonneg k).trans hk)).trans he)
private lemma TailEnvelope.single {a m μ A M U v e:ℝ} (h:TailEnvelope a m μ A M U)
   (hk:1≤(1-v)*U) (he:cubicBound 32 ((1-v)*U)≤e):
   a*exp (-(1-v)*μ)≤A*e:=by
 have hd:=tailPower 1 h.U₀ h.hu (by simpa only[Nat.cast_one] using hk) he
 rw[pow_one] at hd
 refine (mulR h.ha (exp_pos _).le).trans ?_
 rw[mul_assoc]
 exact mulL hd h.A₀
private lemma TailEnvelope.double {a m μ A M U v e:ℝ} (h:TailEnvelope a m μ A M U)
   (hk:2≤(1-v)*U) (he:cubicBound 32 ((1-v)*U)≤e):
   a*m*exp (-(1-v)*μ)≤A*M*e:=by
 have hd:=tailPower 2 h.U₀ h.hu (by simpa using hk) he
 have hz:=div_nonneg (h.U₀.le.trans h.hu) h.U₀.le
 have ham:=mul_le_mul h.ha h.hm h.m₀ (mul_nonneg h.A₀ hz)
 calc
   _≤A*(μ/U)*(M*(μ/U))*exp (-(1-v)*μ):=
     mulR ham (exp_pos _).le
   _=A*M*((μ/U)^2*exp (-(1-v)*μ)):=by ring
   _≤_:=mulL hd (mul_nonneg h.A₀ h.M₀)
lemma broadTail_15 {a m μ J:ℝ} (ha₀:0≤a) (hm₀:0≤m) (hJ:56≤J)
   (ha:a≤0.423*√J) (hm:m≤J/4) (hμ:0.42*J≤μ):
   twoArcTail a m μ 0.73 0.60 0.30≤0.009:=by
 have h:TailEnvelope a m μ 3.17 14 23.52:=
   tailEnvelope (L:=56) ha₀ hm₀ (by linarith only[hJ]) ha hm
     (by norm_num) (by norm_num) (by norm_num) (by linarith only[hJ,hμ])
     (tailRatio (by norm_num) (by norm_num) hμ (by norm_num)) (by norm_num) (by norm_num)
 have h₁:=h.single (v:=0.73) (e:=0.002) (by norm_num) (by norm_num[cubicBound])
 have h₂:=h.single (v:=0.60) (e:=0.0001) (by norm_num) (by norm_num[cubicBound])
 have h₃:=h.single (v:=0.40) (e:=0.000001) (by norm_num) (by norm_num[cubicBound])
 have h₄:=h.double (v:=0.30) (e:=0.0000001) (by norm_num) (by norm_num[cubicBound])
 unfold twoArcTail farTail
 ring_nf at h₁ h₂ h₃ h₄ ⊢
 linarith only[h₁,h₂,h₃,h₄]
lemma broadTail_25 {a m μ J:ℝ} (ha₀:0≤a) (hm₀:0≤m) (hJ:56≤J)
   (ha:a≤0.423*√J) (hm:m≤J/4) (hμ:0.33*J≤μ):
   twoArcTail a m μ 0.77 0.66 0.35≤0.08:=by
 have h:TailEnvelope a m μ 3.17 14 18.48:=
   tailEnvelope (L:=56) ha₀ hm₀ (by linarith only[hJ]) ha hm
     (by norm_num) (by norm_num) (by norm_num) (by linarith only[hJ,hμ])
     (tailRatio (by norm_num) (by norm_num) hμ (by norm_num)) (by norm_num) (by norm_num)
 have h₁:=h.single (v:=0.77) (e:=0.015) (by norm_num) (by norm_num[cubicBound])
 have h₂:=h.single (v:=0.66) (e:=0.002) (by norm_num) (by norm_num[cubicBound])
 have h₃:=h.single (v:=0.40) (e:=0.000017) (by norm_num) (by norm_num[cubicBound])
 have h₄:=h.double (v:=0.35) (e:=0.000007) (by norm_num) (by norm_num[cubicBound])
 unfold twoArcTail farTail
 ring_nf at h₁ h₂ h₃ h₄ ⊢
 linarith only[h₁,h₂,h₃,h₄]
lemma broadTail_35 {a m μ J:ℝ} (ha₀:0≤a) (hm₀:0≤m) (hJ:56≤J)
   (ha:a≤0.423*√J) (hm:m≤J/4) (hμ:max 16 (4/15*J)≤μ):
   fiveArcTail a m μ 0.82 0.78 0.73 0.64 0.57 0.46 0.41≤0.26:=by
 have h:TailEnvelope a m μ 3.3 15 16:=
   tailEnvelope (L:=60) ha₀ hm₀ (by linarith only[hJ]) ha hm
     (by norm_num) (by norm_num) (by norm_num) ((max_le_iff.mp hμ).1)
     (tailRatio (by norm_num) (by norm_num) (max_le_iff.mp hμ).2 (by norm_num))
     (by norm_num) (by norm_num)
 have h₁:=h.single (v:=0.82) (e:=0.0563) (by norm_num) (by norm_num[cubicBound])
 have h₂:=h.single (v:=0.78) (e:=0.0298) (by norm_num) (by norm_num[cubicBound])
 have h₃:=h.single (v:=0.73) (e:=0.0134) (by norm_num) (by norm_num[cubicBound])
 have h₄:=h.single (v:=0.64) (e:=0.00319) (by norm_num) (by norm_num[cubicBound])
 have h₅:=h.single (v:=0.57) (e:=0.00105) (by norm_num) (by norm_num[cubicBound])
 have h₆:=h.single (v:=0.46) (e:=0.00018) (by norm_num) (by norm_num[cubicBound])
 have h₇:=h.double (v:=0.41) (e:=0.000081) (by norm_num) (by norm_num[cubicBound])
 unfold fiveArcTail farTail
 ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,h₇]
lemma exceptionalTail {a μ:ℝ} (ha₀:0≤a) (ha:a≤3.5) (hμ:17.6≤μ):
   a*(8+farTail 6 μ 0.50 0.46)≤29:=by
 have hz:1≤μ/17.6:=(le_div_iff₀ (by norm_num:(0:ℝ)<17.6)).mpr
   (by simpa only[one_mul] using hμ)
 have h:TailEnvelope a 6 μ 3.5 6 17.6:=
   ⟨ha₀,by norm_num,by norm_num,by norm_num,by norm_num,hμ,
     ha.trans (le_mul_of_one_le_right (by norm_num) hz),
     le_mul_of_one_le_right (by norm_num) hz⟩
 have h₁:=h.single (v:=0.50) (e:=0.00016) (by norm_num) (by norm_num[cubicBound])
 have h₂:=h.double (v:=0.46) (e:=0.00008) (by norm_num) (by norm_num[cubicBound])
 unfold farTail
 ring_nf at h₁ h₂ ⊢
 linarith only[ha,h₁,h₂]
lemma thinTail_15 {a m μ J:ℝ} (ha₀:0≤a) (hm₀:0≤m) (hJ:20≤J)
   (ha:a≤0.318*√J) (hm:m≤J/4) (hμ:0.75*J≤μ):
   twoArcTail a m μ 0.70 0.58 0.20≤0.033:=by
 have h:TailEnvelope a m μ 1.423 5 15:=
   tailEnvelope (L:=20) ha₀ hm₀ (by linarith only[hJ]) ha hm
     (by norm_num) (by norm_num) (by norm_num) (by linarith only[hJ,hμ])
     (tailRatio (by norm_num) (by norm_num) hμ (by norm_num)) (by norm_num) (by norm_num)
 have h₁:=h.single (v:=0.70) (e:=0.01115) (by norm_num) (by norm_num[cubicBound])
 have h₂:=h.single (v:=0.58) (e:=0.00185) (by norm_num) (by norm_num[cubicBound])
 have h₃:=h.single (v:=0.40) (e:=0.000125) (by norm_num) (by norm_num[cubicBound])
 have h₄:=h.double (v:=0.20) (e:=0.0000064) (by norm_num) (by norm_num[cubicBound])
 unfold twoArcTail farTail
 ring_nf at h₁ h₂ h₃ h₄ ⊢
 linarith only[h₁,h₂,h₃,h₄]
lemma thinTail_35 {a m μ J:ℝ} (ha₀:0≤a) (hm₀:0≤m) (hJ:20≤J)
   (ha:a≤0.318*√J) (hm:m≤J/4) (hμ:0.72*J≤μ):
   fiveArcTail a m μ 0.81 0.77 0.72 0.63 0.55 0.45 0.20≤0.115:=by
 have h:TailEnvelope a m μ 1.423 5 14.4:=
   tailEnvelope (L:=20) ha₀ hm₀ (by linarith only[hJ]) ha hm
     (by norm_num) (by norm_num) (by norm_num) (by linarith only[hJ,hμ])
     (tailRatio (by norm_num) (by norm_num) hμ (by norm_num)) (by norm_num) (by norm_num)
 have h₁:=h.single (v:=0.81) (e:=0.065) (by norm_num) (by norm_num[cubicBound])
 have h₂:=h.single (v:=0.77) (e:=0.0366) (by norm_num) (by norm_num[cubicBound])
 have h₃:=h.single (v:=0.72) (e:=0.0178) (by norm_num) (by norm_num[cubicBound])
 have h₄:=h.single (v:=0.63) (e:=0.0049) (by norm_num) (by norm_num[cubicBound])
 have h₅:=h.single (v:=0.55) (e:=0.00155) (by norm_num) (by norm_num[cubicBound])
 have h₆:=h.single (v:=0.45) (e:=0.000367) (by norm_num) (by norm_num[cubicBound])
 have h₇:=h.double (v:=0.20) (e:=0.0000103) (by norm_num) (by norm_num[cubicBound])
 unfold fiveArcTail farTail
 ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,h₇]
end GW.Central
end
section
namespace GW.Cycle
open Real GW.Central
variable {t μ r:ℝ} {N M p:ℕ} {F f:ℝ→ℝ}
private lemma scale_width {x y:ℝ} (hn:0<N) (hr:0≤r)
   (h:(N:ℝ)*x≤y):r*x≤r/(N:ℝ)*y:=by
 have hn':0<(N:ℝ):=by positivity
 calc
   _=r/(N:ℝ)*((N:ℝ)*x):=by rw[←mul_assoc,div_mul_cancel₀ _ hn'.ne']
   _≤_:=mulL h (div_nonneg hr hn'.le)
private lemma width_quarter (h:WidthWave t μ N M p F f):
   (M:ℝ)≤(p:ℝ)*M/4:=by
 have hp:(4:ℝ)≤p:=by exact_mod_cast h.hp
 linarith only[mulR hp (show 0≤(M:ℝ) by positivity)]
private lemma far_width (m μ v s:ℝ):
   farTail m μ v s=6*(exp (-(1-v)*μ)/v^2+m*exp (-(1-s)*μ)/s):=by
 unfold farTail
 ring
lemma width_cost7_first (h:WidthWave t μ N M p F f)
   (hN:7≤N) (hmn:M≤N) (hJ:56≤p*M) (hT:(N:ℝ)*t≤1.5)
   (hr:0≤r) (ha:r/(N:ℝ)≤0.423*√((p:ℝ)*M)):
   r*|F π-F (π/(N:ℝ))|≤0.009:=by
 have hj:56≤(p:ℝ)*M:=by exact_mod_cast hJ
 have hp:0≤(p:ℝ):=by positivity
 have hm:=((smallMean_linear h.hm hmn hp h.ht).1 hT).trans_eq h.hμ.symm
 have hs:=broadTail_15 (by positivity) (by positivity) hj ha (width_quarter h) hm
 refine (scale_width (by omega) hr (width_tail7_first h hN hT)).trans ?_
 simpa only[twoArcTail,far_width,
   show (1-0.73:ℝ)=0.27 by norm_num,show (1-0.60:ℝ)=0.40 by norm_num,
   show (1-0.40:ℝ)=0.60 by norm_num,show (1-0.30:ℝ)=0.70 by norm_num] using hs
lemma width_cost7_middle (h:WidthWave t μ N M p F f)
   (hN:7≤N) (hmn:M≤N) (hJ:56≤p*M) (hT:(N:ℝ)*t≤2.5)
   (hr:0≤r) (ha:r/(N:ℝ)≤0.423*√((p:ℝ)*M)):
   r*|F π-F (π/(N:ℝ))|≤0.08:=by
 have hj:56≤(p:ℝ)*M:=by exact_mod_cast hJ
 have hp:0≤(p:ℝ):=by positivity
 have hm:=((smallMean_linear h.hm hmn hp h.ht).2.1 hT).trans_eq h.hμ.symm
 have hs:=broadTail_25 (by positivity) (by positivity) hj ha (width_quarter h) hm
 refine (scale_width (by omega) hr (width_tail7_middle h hN hT)).trans ?_
 simpa only[twoArcTail,far_width,
   show (1-0.77:ℝ)=0.23 by norm_num,show (1-0.66:ℝ)=0.34 by norm_num,
   show (1-0.40:ℝ)=0.60 by norm_num,show (1-0.35:ℝ)=0.65 by norm_num] using hs
lemma width_cost7_last (h:WidthWave t μ N M p F f)
   (hN:7≤N) (hmn:M≤N) (hJ:56≤p*M) (hT:(N:ℝ)*t≤3.5)
   (hd:p*M<60→N≤14∨3*M≤2*N)
   (hr:0≤r) (ha:r/(N:ℝ)≤0.423*√((p:ℝ)*M)):
   r*|F π-F (π/(N:ℝ))|≤0.26:=by
 have hj:56≤(p:ℝ)*M:=by exact_mod_cast hJ
 have hp:0≤(p:ℝ):=by positivity
 have hd':(p:ℝ)*M<60→N≤14∨3*M≤2*N:=
   fun hx=>hd (by exact_mod_cast hx)
 have hm:=(smallMean_floor h.hm hmn hp h.ht hT hj hd').trans_eq h.hμ.symm
 have hs:=broadTail_35 (by positivity) (by positivity) hj ha (width_quarter h) hm
 refine (scale_width (by omega) hr (width_tail7_last h hN hT)).trans ?_
 simpa only[fiveArcTail,far_width,
   show (1-0.82:ℝ)=0.18 by norm_num,show (1-0.78:ℝ)=0.22 by norm_num,
   show (1-0.73:ℝ)=0.27 by norm_num,show (1-0.64:ℝ)=0.36 by norm_num,
   show (1-0.57:ℝ)=0.43 by norm_num,show (1-0.46:ℝ)=0.54 by norm_num,
   show (1-0.41:ℝ)=0.59 by norm_num] using hs
lemma width_cost24_first (h:WidthWave t μ N M p F f)
   (hN:24≤N) (hmn:6*M≤N) (hJ:20≤p*M) (hT:(N:ℝ)*t≤1.5)
   (hr:0≤r) (ha:r/(N:ℝ)≤0.318*√((p:ℝ)*M)):
   r*|F π-F (π/(N:ℝ))|≤0.033:=by
 have hj:20≤(p:ℝ)*M:=by exact_mod_cast hJ
 have hp:0≤(p:ℝ):=by positivity
 have hm:=((smallMean_wide h.hm hmn hp h.ht).1 hT).trans_eq h.hμ.symm
 have hs:=thinTail_15 (by positivity) (by positivity) hj ha (width_quarter h) hm
 refine (scale_width (by omega) hr (width_tail24_first h hN hT)).trans ?_
 simpa only[twoArcTail,far_width,
   show (1-0.70:ℝ)=0.30 by norm_num,show (1-0.58:ℝ)=0.42 by norm_num,
   show (1-0.40:ℝ)=0.60 by norm_num,show (1-0.20:ℝ)=0.80 by norm_num] using hs
lemma width_cost24_last (h:WidthWave t μ N M p F f)
   (hN:24≤N) (hmn:6*M≤N) (hJ:20≤p*M) (hT:(N:ℝ)*t≤3.5)
   (hr:0≤r) (ha:r/(N:ℝ)≤0.318*√((p:ℝ)*M)):
   r*|F π-F (π/(N:ℝ))|≤0.115:=by
 have hj:20≤(p:ℝ)*M:=by exact_mod_cast hJ
 have hp:0≤(p:ℝ):=by positivity
 have hm:=((smallMean_wide h.hm hmn hp h.ht).2 hT).trans_eq h.hμ.symm
 have hs:=thinTail_35 (by positivity) (by positivity) hj ha (width_quarter h) hm
 refine (scale_width (by omega) hr (width_tail24_last h hN hT)).trans ?_
 simpa only[fiveArcTail,far_width,
   show (1-0.81:ℝ)=0.19 by norm_num,show (1-0.77:ℝ)=0.23 by norm_num,
   show (1-0.72:ℝ)=0.28 by norm_num,show (1-0.63:ℝ)=0.37 by norm_num,
   show (1-0.55:ℝ)=0.45 by norm_num,show (1-0.45:ℝ)=0.55 by norm_num,
   show (1-0.20:ℝ)=0.80 by norm_num] using hs
lemma width_cost6 (h:WidthWave t μ N 6 p F f) (hN:6≤N)
   (hp:11≤p) (hT:(N:ℝ)*t≤3.5) (hr:0≤r) (ha:r/(N:ℝ)≤3.5):
   r*|F π-F 0|≤29:=by
 have hj:66≤(p:ℝ)*((6:ℕ):ℝ):=by exact_mod_cast (show 66≤p*6 by omega)
 have hm:=(smallMean_exceptional h.hm hN (show 0≤(p:ℝ) by positivity)
   h.ht hT hj).trans_eq h.hμ.symm
 have hs:=exceptionalTail (by positivity) ha hm
 refine (scale_width (by omega) hr (width_tail6 h hN hT)).trans ?_
 simpa only[far_width,show ((6:ℕ):ℝ)=6 by norm_num,
   show (1-0.50:ℝ)=0.50 by norm_num,show (1-0.46:ℝ)=0.54 by norm_num] using hs
end GW.Cycle
end
section
namespace GW.GeoTail
open Finset
lemma exp_neg_half_floor:(0.606:ℝ)≤Real.exp (-0.5):=by
 have he:Real.exp (0.5:ℝ)≤1.65:=by
   apply le_trans (Real.exp_bound' (x:=0.5) (n:=4) (by norm_num)
     (by norm_num) (by norm_num))
   norm_num[Finset.sum_range_succ,Nat.factorial]
 rw[Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)]
 linarith only[he]
lemma sum_v_tangent {t:ℝ} (ht:0<t) {M:ℕ}
   (hv:∀x:ℝ,0<x→Real.exp (-(x^2)/12)≤v x)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤
     0.40*(M:ℝ)*((M:ℝ)*t)^2) (a:ℝ):
   Real.exp (-a)*((M:ℝ)*(1+a-((M:ℝ)*t)^2/30))≤
     ∑i∈range M,v (((i:ℝ)+1)*t):=by
 calc
   _≤Real.exp (-a)*
       (∑i∈range M,(1+a-(1/12)*(((i:ℝ)+1)*t)^2)):=by
     apply mulL _ (Real.exp_pos _).le
     rw[Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
       nsmul_eq_mul,←Finset.mul_sum]
     nlinarith only[hm]
   _≤_:=by
     rw[Finset.mul_sum]
     apply Finset.sum_le_sum
     intro i _
     let x:=((i:ℝ)+1)*t
     have hx:0<x:=by unfold x; positivity
     have h:=mulL (Real.add_one_le_exp (a-x^2/12))
       (Real.exp_pos (-a)).le
     rw[←Real.exp_add,show -a+(a-x^2/12)=-(x^2)/12 by ring] at h
     change Real.exp (-a)*(1+a-(1/12)*x^2)≤v x
     exact le_trans (by nlinarith only[h]) (hv x hx)
lemma variance_through_three {t T:ℝ} (ht:0<t) {M:ℕ}
   (hp:(M:ℝ)*t≤3)
   (hv:∀x:ℝ,0<x→Real.exp (-(x^2)/12)≤v x)
   (hshift:∀x:ℝ,0<x→v (T+x)≤v T*v x)
   (hvT:v T≤0.4)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤
     0.40*(M:ℝ)*((M:ℝ)*t)^2):
   0.42*(M:ℝ)≤
     ∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t)):=by
 have hl:=sum_v_tangent ht hv hm 0
 rw[neg_zero,Real.exp_zero,one_mul] at hl
 have hs:(∑i∈range M,v (T+((i:ℝ)+1)*t))≤
     0.4*∑i∈range M,v (((i:ℝ)+1)*t):=by
   rw[Finset.mul_sum]
   apply Finset.sum_le_sum
   intro i _
   exact (hshift (((i:ℝ)+1)*t) (by positivity)).trans
     (mulR hvT (v_nonneg _))
 have hp2:=pow_le_pow_left₀ (show 0≤(M:ℝ)*t by positivity) hp 2
 rw[Finset.sum_sub_distrib]
 nlinarith only[hl,hs,mulL hp2 (show 0≤(M:ℝ) by positivity)]
lemma tangent_three_to_four {P:ℝ} (hp:3≤P) (hp':P≤4):
   0.41*P+0.69<0.606*P*(1+0.5-P^2/30):=by
 have hq:0≤(0.606/30)*(P^2+4*P+16)-0.499:=by
   nlinarith only[hp,sq_nonneg P]
 nlinarith only[mul_nonneg (sub_nonneg.mpr hp') hq]
lemma variance_three_to_four {t T:ℝ} (ht:0<t) {M:ℕ}
   (hT:3.5≤T) (hp:3≤(M:ℝ)*t) (hp':(M:ℝ)*t≤4)
   (hv:∀x:ℝ,0<x→Real.exp (-(x^2)/12)≤v x)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤
     0.40*(M:ℝ)*((M:ℝ)*t)^2):
   0.41*((M:ℝ)*t)<
     t*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 have hp2:=pow_le_pow_left₀ (show 0≤(M:ℝ)*t by positivity) hp' 2
 have hpos:0≤(M:ℝ)*(1+0.5-((M:ℝ)*t)^2/30):=
   mul_nonneg (Nat.cast_nonneg _) (by nlinarith only[hp2])
 have hl:=(mulR exp_neg_half_floor hpos).trans
   (sum_v_tangent ht hv hm 0.5)
 have hu:=(variance_upper ht (show 0<T by linarith) M).trans_lt
   ((R_antitone (by norm_num) hT).trans_lt R_three_half)
 rw[Finset.sum_sub_distrib,mul_sub]
 nlinarith only[mulL hl ht.le,hu,tangent_three_to_four hp hp']
lemma variance_through_five {t T:ℝ} (ht:0<t) (hs:t≤0.65)
   {M:ℕ} (hM:0<M) (hT:(M:ℝ)*t≤T) (hT':3.5≤T)
   (hp:(M:ℝ)*t≤5)
   (hv:∀x:ℝ,0<x→Real.exp (-(x^2)/12)≤v x)
   (hshift:∀x:ℝ,0<x→v (T+x)≤v T*v x)
   (hvT:v T≤0.4)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤
     0.40*(M:ℝ)*((M:ℝ)*t)^2):
   0.41*((M:ℝ)*t)<
     t*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 rcases le_total ((M:ℝ)*t) 3 with h3 | h3
 · have hl:=variance_through_three ht h3 hv hshift hvT hm
   have hpos:0<(M:ℝ)*t:=by positivity
   exact lt_of_lt_of_le (by nlinarith only[hpos]) (mulL hl ht.le)
 rcases le_total ((M:ℝ)*t) 4 with h4 | h4
 · exact variance_three_to_four ht hT' h3 h4 hv hm
 · exact variance_four_to_five ht hs hM hT h4 hp
lemma gamma_sq_gt {t T p:ℝ} {M:ℕ}
   (ht:0<t) (hs:t≤0.65) (hM:8≤M)
   (hT:(M:ℝ)*t≤T) (hT':3.5≤T)
   (hJ:56≤p*(M:ℝ)) (hpt:10.9≤p/t)
   (hv:∀x:ℝ,0<x→Real.exp (-(x^2)/12)≤v x)
   (hshift:∀x:ℝ,0<x→v (T+x)≤v T*v x)
   (hvT:v T≤0.4)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤
     0.40*(M:ℝ)*((M:ℝ)*t)^2):
   4.75^2<p*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 have hM':0<M:=lt_of_lt_of_le (by norm_num) hM
 have hp:0<p/t:=lt_of_lt_of_le (by norm_num) hpt
 let D:=∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))
 change 4.75^2<p*D
 have hcancel:p/t*(t*D)=p*D:=by rw[←mul_assoc,div_mul_cancel₀ _ ht.ne']
 rw[←hcancel]
 rcases le_total ((M:ℝ)*t) 5 with h5 | h5
 · have hl:=variance_through_five ht hs hM' hT hT' h5 hv hshift hvT hm
   calc
     _<0.41*(p*(M:ℝ)):=by linarith only[hJ]
     _=p/t*(0.41*((M:ℝ)*t)):=by field_simp<;>ring
     _<_:=mul_lt_mul_of_pos_left hl hp
 · have hl:=variance_above_five ht hs hM' hT h5
   exact lt_trans (by linarith only[hpt]) (mul_lt_mul_of_pos_left hl hp)
end GW.GeoTail
end
section
namespace GW.GeoTail
open Finset Set Real
lemma squares (t:ℝ) (M:ℕ):
   (∑i∈range M,(((i:ℝ)+1)*t)^2)=
     t^2*(M:ℝ)*(M+1)*(2*M+1)/6:=by
 induction M with
 | zero=>simp
 | succ M ih=>
   rw[sum_range_succ,ih,Nat.cast_succ]
   ring
lemma squares_ratio (t:ℝ) {M:ℕ} {c:ℝ}
   (h:((M:ℝ)+1)*(2*M+1)≤6*c*M^2):
   (∑i∈range M,(((i:ℝ)+1)*t)^2)≤c*(M:ℝ)*((M:ℝ)*t)^2:=by
 rw[squares]
 linarith only[mulL h (show 0≤t^2*(M:ℝ) by positivity)]
lemma squares_8 (t:ℝ) {M:ℕ} (hM:8≤M):
   (∑i∈range M,(((i:ℝ)+1)*t)^2)≤0.40*(M:ℝ)*((M:ℝ)*t)^2:=by
 have h:(8:ℝ)≤M:=by exact_mod_cast hM
 apply squares_ratio
 linarith only[h,sq_nonneg ((M:ℝ)-8)]
lemma squares_7 (t:ℝ) {M:ℕ} (hM:7≤M):
   (∑i∈range M,(((i:ℝ)+1)*t)^2)≤0.41*(M:ℝ)*((M:ℝ)*t)^2:=by
 have h:(7:ℝ)≤M:=by exact_mod_cast hM
 apply squares_ratio
 linarith only[h,sq_nonneg ((M:ℝ)-7)]
lemma squares_4 (t:ℝ) {M:ℕ} (hM:4≤M):
   (∑i∈range M,(((i:ℝ)+1)*t)^2)≤0.47*(M:ℝ)*((M:ℝ)*t)^2:=by
 have h:(4:ℝ)≤M:=by exact_mod_cast hM
 apply squares_ratio
 linarith only[h,sq_nonneg ((M:ℝ)-4)]
lemma v_large {T:ℝ} (hT:3.5≤T):v T≤0.395:=by
 refine (v_antitone (mem_Ioi.mpr (by norm_num:(0:ℝ)<3.5))
   (mem_Ioi.mpr (by linarith)) hT).trans ?_
 unfold v
 exact (geometric_lt (by norm_num) (by norm_num) (by norm_num) exp_three_half
   (by norm_num) (by norm_num)).le
lemma gamma_floor {t T p:ℝ} {M:ℕ}
   (ht:0<t) (hs:t≤0.65) (hM:8≤M)
   (hT:(M:ℝ)*t≤T) (hT':3.5≤T)
   (hJ:56≤p*(M:ℝ)) (hpt:10.9≤p/t):
   4.75^2<p*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (T+((i:ℝ)+1)*t))):=by
 apply gamma_sq_gt ht hs hM hT hT' hJ hpt
 · intro x hx
   rw[neg_div]
   exact v_exp_lower hx
 · exact fun _ hx=>v_add_le (by linarith only[hT']) hx
 · exact (v_large hT').trans (by norm_num)
 · exact squares_8 _ hM
end GW.GeoTail
end
section
namespace GW.GeoTail
open Finset Real
def smallScale (M N:ℕ) (p t:ℝ):ℝ:=
 Real.sqrt (p*rowVariance M N t)/(N:ℝ)
lemma smallScale_nonneg (M N:ℕ) (p t:ℝ):0≤smallScale M N p t:=
 div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
lemma smallScale_sq {M N:ℕ} {p t:ℝ} (hM:0<M) (hN:0<N)
   (hp:0≤p) (ht:0≤t):
   smallScale M N p t^2=p*rowVariance M N t/(N:ℝ)^2:=by
 unfold smallScale
 rw[div_pow,Real.sq_sqrt (mul_nonneg hp (rowVariance_pos hM hN ht).le)]
lemma smallScale_sq_posTilt {M N:ℕ} {p t:ℝ} (hM:0<M) (hN:0<N)
   (hp:0≤p) (ht:0<t):
   smallScale M N p t^2=p*rowVarScaled M N t/((N:ℝ)*t)^2:=by
 rw[smallScale_sq hM hN hp ht.le,←rowVariance_mul_sq M N ht]
 have hn:0<(N:ℝ):=Nat.cast_pos.mpr hN
 field_simp<;>ring
lemma rowVariance_upper (M N:ℕ) {t:ℝ} (ht:0≤t):
   rowVariance M N t≤(M:ℝ)*N*((M:ℝ)+N+1)/12:=by
 rcases ht.eq_or_lt with he | ht
 · subst t
   exact (rowVariance_zero M N).le
 refine le_of_mul_le_mul_left ?_ (pow_pos ht 2)
 rw[rowVariance_mul_sq M N ht]
 have hsum:(∑i∈range M,
     (((N:ℝ)*t+((i:ℝ)+1)*t)^2-(((i:ℝ)+1)*t)^2)/12)=
     t^2*((M:ℝ)*N*((M:ℝ)+N+1)/12):=by
   induction M with
   | zero=>simp
   | succ M ih=>
     rw[sum_range_succ,ih,Nat.cast_succ]
     ring
 rw[←hsum]
 unfold rowVarScaled
 refine sum_le_sum ?_
 intro i _
 let x:=((i:ℝ)+1)*t
 let y:=(N:ℝ)*t+x
 have hx:0<x:=by unfold x; positivity
 have hxy:x≤y:=le_add_of_nonneg_left (by positivity)
 have hd:=sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2)
 change v x-v y≤(y^2-x^2)/12
 exact (v_secant hx hxy).2.trans (by
   nlinarith only[mulL (g_le_sixth hx) hd])
lemma v_gap_ratio_anti {x y:ℝ} (hx:0<x) (hxy:x≤y):
   (1-v y)/y^2≤(1-v x)/x^2:=by
 have hy:=hx.trans_le hxy
 have h₁:x^2*g x/2≤1-v x:=by
   nlinarith only[mulL (g_le_v_div_six hx) (sq_nonneg x),
     v_upper_all hx]
 have hd:=sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy 2)
 have h₂:=mulL h₁ hd
 have h₃:=mulL (v_secant hx hxy).2 (sq_nonneg x)
 rw[div_le_div_iff₀ (pow_pos hy 2) (pow_pos hx 2)]
 nlinarith only[h₂,h₃]
lemma sum_v_exp_floor {M:ℕ} {t A:ℝ} (ht:0<t)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤12*A*M):
   exp (-A)*M≤∑i∈range M,v (((i:ℝ)+1)*t):=by
 calc
   _≤exp (-A)*(∑i∈range M,(1+A-(1/12)*(((i:ℝ)+1)*t)^2)):=by
     apply mulL _ (exp_pos _).le
     rw[sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,←Finset.mul_sum]
     nlinarith only[hm]
   _≤_:=by
     rw[Finset.mul_sum]
     refine sum_le_sum ?_
     intro i _
     let x:=((i:ℝ)+1)*t
     have hx:0<x:=by unfold x; positivity
     have h:=mulL (add_one_le_exp (A-x^2/12))
       (exp_pos (-A)).le
     rw[←exp_add,show -A+(A-x^2/12)=-(x^2/12) by ring] at h
     change exp (-A)*(1+A-(1/12)*x^2)≤v x
     exact le_trans (by nlinarith only[h]) (v_exp_lower hx)
lemma rowVarScaled_floor {M N:ℕ} {t A:ℝ} (hN:0<N) (ht:0<t)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤12*A*M):
   (1-v ((N:ℝ)*t))*(exp (-A)*M)≤rowVarScaled M N t:=by
 have hT:0<(N:ℝ)*t:=mul_pos (Nat.cast_pos.mpr hN) ht
 refine le_trans (mulL (sum_v_exp_floor ht hm)
   (sub_nonneg.mpr (v_le_one hT))) ?_
 unfold rowVarScaled
 rw[Finset.mul_sum]
 refine sum_le_sum ?_
 intro i _
 have hx:0<((i:ℝ)+1)*t:=by positivity
 rw[sub_mul,one_mul]
 exact sub_le_sub_left (v_add_le hT hx) _
lemma smallScale_floor {M N:ℕ} {p t A B:ℝ} (hM:0<M) (hN:0<N)
   (hp:0≤p) (ht:0≤t) (hB:0<B) (hT:(N:ℝ)*t≤B) (hA:0≤A)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤12*A*M):
   p*M*((1-v B)/B^2)*exp (-A)≤smallScale M N p t^2:=by
 have hn:0<(N:ℝ):=Nat.cast_pos.mpr hN
 rcases ht.eq_or_lt with he | ht
 · subst t
   have hg:(1-v B)/B^2≤1/12:=by
     rw[div_le_iff₀ (pow_pos hB 2)]
     linarith only[v_lower hB]
   have he:exp (-A)≤1:=exp_le_one_iff.mpr (neg_nonpos.mpr hA)
   have hbase:p*M*(1/12)≤smallScale M N p 0^2:=by
     rw[smallScale_sq hM hN hp le_rfl,rowVariance_zero,le_div_iff₀ (pow_pos hn 2)]
     nlinarith only[show 0≤p*(M:ℝ)*N*((M:ℝ)+1) by positivity]
   exact le_trans (mul_le_mul
     (mulL hg (by positivity:0≤p*(M:ℝ)))
     he (exp_pos _).le (by positivity)) (by simpa only[mul_one] using hbase)
 · have hNT:=mul_pos hn ht
   have hgap:=v_gap_ratio_anti hNT hT
   have lower:=mulR
     (mulL hgap (show 0≤p*(M:ℝ) by positivity)) (exp_pos (-A)).le
   rw[smallScale_sq_posTilt hM hN hp ht]
   refine lower.trans ?_
   refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
     (mulL (rowVarScaled_floor hN ht hm) hp) (sq_nonneg _))
   ring
private lemma from_squares {x y:ℝ} (hy:0≤y) (h:x^2≤y^2):x≤y:=by
 by_contra he
 have hlt:=lt_of_not_ge he
 have hs:=add_pos_of_pos_of_nonneg (hy.trans_lt hlt) hy
 nlinarith only[h,mul_pos (sub_pos.mpr hlt) hs]
lemma smallScale_upper {M N:ℕ} {p t c:ℝ} (hM:0<M) (hN:0<N)
   (hp:0≤p) (ht:0≤t) (hc:0≤c)
   (hsize:(M:ℝ)+N+1≤12*c^2*N):
   smallScale M N p t≤c*Real.sqrt (p*M):=by
 have hn:0<(N:ℝ):=Nat.cast_pos.mpr hN
 apply from_squares (by positivity)
 rw[smallScale_sq hM hN hp ht,mul_pow,Real.sq_sqrt (by positivity),
   div_le_iff₀ (pow_pos hn 2)]
 refine (mulL (rowVariance_upper M N ht) hp).trans ?_
 nlinarith only[mulL hsize
   (show 0≤p*(M:ℝ)*N by positivity)]
lemma smallScale_upper_7 {M N:ℕ} {p t:ℝ} (hM:7≤M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t):
   smallScale M N p t≤0.423*Real.sqrt (p*M):=by
 have hm:(7:ℝ)≤M:=by exact_mod_cast hM
 have hn:(M:ℝ)≤N:=Nat.cast_le.mpr hMN
 apply smallScale_upper (lt_of_lt_of_le (by decide:0<7) hM)
   (lt_of_lt_of_le (by decide:0<7) (hM.trans hMN)) hp ht (by norm_num)
 linarith only[hm,hn]
lemma smallScale_upper_4 {M N:ℕ} {p t:ℝ} (hM:4≤M) (hMN:6*M≤N)
   (hp:0≤p) (ht:0≤t):
   smallScale M N p t≤0.318*Real.sqrt (p*M):=by
 have hm:(4:ℝ)≤M:=by exact_mod_cast hM
 have hn:(6:ℝ)*M≤N:=by exact_mod_cast hMN
 have hm₀:0<M:=lt_of_lt_of_le (by decide:0<4) hM
 apply smallScale_upper hm₀ ((Nat.mul_pos (by decide:0<6) hm₀).trans_le hMN)
   hp ht (by norm_num)
 linarith only[hm,hn]
lemma smallScale_exceptional {M N:ℕ} {p t:ℝ} (hM:6≤M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t) (hJ:p*M≤66):
   smallScale M N p t<3.5:=by
 have hm:(6:ℝ)≤M:=by exact_mod_cast hM
 have hn:(M:ℝ)≤N:=Nat.cast_le.mpr hMN
 have hm₀:0<M:=lt_of_lt_of_le (by decide:0<6) hM
 refine lt_of_le_of_lt (smallScale_upper hm₀ (hm₀.trans_le hMN)
   hp ht (by norm_num:(0:ℝ)≤0.425) (by linarith only[hm,hn])) ?_
 have hs:Real.sqrt (p*M)≤8.2:=by
   apply from_squares (by norm_num)
   rw[Real.sq_sqrt (by positivity)]
   linarith only[hJ]
 linarith only[hs]
lemma v_at_one_half:v 1.5≤0.834:=by
 have he:=exp_half_floor 3
 rw[show ((3:ℕ):ℝ)*(1/2)=1.5 by norm_num] at he
 unfold v
 exact (geometric_lt (by norm_num) (by norm_num) (by norm_num) he
   (by norm_num) (by norm_num)).le
lemma v_at_two_half:v 2.5≤0.611:=by
 have he:=exp_half_floor 5
 rw[show ((5:ℕ):ℝ)*(1/2)=2.5 by norm_num] at he
 unfold v
 exact (geometric_lt (by norm_num) (by norm_num) (by norm_num) he
   (by norm_num) (by norm_num)).le
private def halfMinor (A:ℝ):ℝ:=
 0.606*∑i∈range 4,(0.5-A)^i/(i.factorial:ℝ)
private lemma halfMinor_le {A:ℝ} (ha:A≤0.5):halfMinor A≤exp (-A):=by
 have h:=Real.sum_le_exp_of_nonneg (sub_nonneg.mpr ha) 4
 calc
   halfMinor A≤0.606*exp (0.5-A):=
     mulL h (by norm_num)
   _≤exp (-0.5)*exp (0.5-A):=
     mulR exp_neg_half_floor (exp_pos _).le
   _=exp (-A):=by rw[←exp_add,show -(0.5:ℝ)+(0.5-A)=-A by ring]
private lemma numeric_floor {M N:ℕ} {p t A B J r u e:ℝ}
   (hf:p*M*((1-v B)/B^2)*exp (-A)≤smallScale M N p t^2)
   (hj:0≤J) (hJ:J≤p*M) (hu:0≤u) (hv:v B≤1-u)
   (he:0≤e) (hexp:e≤exp (-A)) (hnum:r^2≤J*(u/B^2)*e):
   r≤smallScale M N p t:=by
 have hgap:=div_le_div_of_nonneg_right
   (show u≤1-v B by linarith only[hv]) (sq_nonneg B)
 have h₁:=mul_le_mul hJ hgap (div_nonneg hu (sq_nonneg B)) (hj.trans hJ)
 have hbase:=mul_nonneg hj (div_nonneg hu (sq_nonneg B))
 have h₂:=mul_le_mul h₁ hexp he (hbase.trans h₁)
 exact from_squares (smallScale_nonneg _ _ _ _) (hnum.trans (h₂.trans hf))
lemma smallScale_sq_7 {M N:ℕ} {p t B:ℝ} (hM:7≤M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t) (hB:0<B) (hT:(N:ℝ)*t≤B):
   p*M*((1-v B)/B^2)*exp (-(0.035*B^2))≤
     smallScale M N p t^2:=by
 have hm₀:0<M:=lt_of_lt_of_le (by decide:0<7) hM
 refine smallScale_floor hm₀ (hm₀.trans_le hMN) hp ht hB hT (by positivity) ?_
 refine (squares_7 t hM).trans ?_
 have hmt:=(mulR
   (show (M:ℝ)≤N from Nat.cast_le.mpr hMN) ht).trans hT
 have hsq:=pow_le_pow_left₀ (show 0≤(M:ℝ)*t by positivity) hmt 2
 nlinarith only[mulL hsq (Nat.cast_nonneg M),
   show 0≤(M:ℝ)*B^2 by positivity]
lemma smallScale_sq_4 {M N:ℕ} {p t B:ℝ} (hM:4≤M) (hMN:6*M≤N)
   (hp:0≤p) (ht:0≤t) (hB:0<B) (hT:(N:ℝ)*t≤B):
   p*M*((1-v B)/B^2)*exp (-(0.47*(B/6)^2/12))≤
     smallScale M N p t^2:=by
 have hm₀:0<M:=lt_of_lt_of_le (by decide:0<4) hM
 have hn₀:=(Nat.mul_pos (by decide:0<6) hm₀).trans_le hMN
 refine smallScale_floor hm₀ hn₀ hp ht hB hT (by positivity) ?_
 refine (squares_4 t hM).trans ?_
 have hn:(6:ℝ)*M≤N:=by exact_mod_cast hMN
 have hmt:(M:ℝ)*t≤B/6:=by
   nlinarith only[mulR hn ht,hT]
 have hsq:=pow_le_pow_left₀ (show 0≤(M:ℝ)*t by positivity) hmt 2
 nlinarith only[mulL hsq (Nat.cast_nonneg M)]
lemma smallScale_lower_7 {M N:ℕ} {p t:ℝ} (hM:7≤M) (hMN:M≤N)
   (hp:0≤p) (ht:0≤t) (hJ:56≤p*M):
   ((N:ℝ)*t≤1.5→1.95≤smallScale M N p t)∧
   ((N:ℝ)*t≤2.5→1.67≤smallScale M N p t)∧
   ((N:ℝ)*t≤3.5→1.34≤smallScale M N p t):=by
 refine ⟨?_,?_,?_⟩
 · intro hT
   refine numeric_floor (u:=0.166) (e:=halfMinor (0.035*1.5^2))
     (smallScale_sq_7 hM hMN hp ht (by norm_num) hT) (by norm_num) hJ
     (by norm_num) (by linarith only[v_at_one_half]) ?_ (halfMinor_le (by norm_num)) ?_
   · norm_num[halfMinor,Finset.sum_range_succ,Nat.factorial]
   · norm_num[halfMinor,Finset.sum_range_succ,Nat.factorial]
 · intro hT
   refine numeric_floor (u:=0.389) (e:=halfMinor (0.035*2.5^2))
     (smallScale_sq_7 hM hMN hp ht (by norm_num) hT) (by norm_num) hJ
     (by norm_num) (by linarith only[v_at_two_half]) ?_ (halfMinor_le (by norm_num)) ?_
   · norm_num[halfMinor,Finset.sum_range_succ,Nat.factorial]
   · norm_num[halfMinor,Finset.sum_range_succ,Nat.factorial]
 · intro hT
   refine numeric_floor (u:=0.605) (e:=halfMinor (0.035*3.5^2))
     (smallScale_sq_7 hM hMN hp ht (by norm_num) hT) (by norm_num) hJ
     (by norm_num) (by linarith only[v_large (T:=3.5) le_rfl])
     ?_ (halfMinor_le (by norm_num)) ?_
   · norm_num[halfMinor,Finset.sum_range_succ,Nat.factorial]
   · norm_num[halfMinor,Finset.sum_range_succ,Nat.factorial]
lemma smallScale_lower_4 {M N:ℕ} {p t:ℝ} (hM:4≤M) (hMN:6*M≤N)
   (hp:0≤p) (ht:0≤t) (hJ:20≤p*M):
   ((N:ℝ)*t≤1.5→1.20≤smallScale M N p t)∧
   ((N:ℝ)*t≤3.5→0.986≤smallScale M N p t):=by
 constructor
 · intro hT
   refine numeric_floor (u:=0.166) (e:=1-0.47*(1.5/6)^2/12)
     (smallScale_sq_4 hM hMN hp ht (by norm_num) hT) (by norm_num) hJ
     (by norm_num) (by linarith only[v_at_one_half]) (by norm_num) ?_ (by norm_num)
   linarith only[add_one_le_exp (-(0.47*(1.5/6)^2/12))]
 · intro hT
   refine numeric_floor (u:=0.605) (e:=1-0.47*(3.5/6)^2/12)
     (smallScale_sq_4 hM hMN hp ht (by norm_num) hT) (by norm_num) hJ
     (by norm_num) (by linarith only[v_large (T:=3.5) le_rfl])
     (by norm_num) ?_ (by norm_num)
   linarith only[add_one_le_exp (-(0.47*(3.5/6)^2/12))]
private lemma gamma_small_aux {M N:ℕ} {p t J P:ℝ} (hM:4≤M) (hN:0<N)
   (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hj:0≤J) (hJ:J≤p*M) (hP:(M:ℝ)*t≤P)
   (he:0≤1-0.47*P^2/12)
   (hn:(3.3:ℝ)^2<J*0.605*(1-0.47*P^2/12)):
   (3.3:ℝ)^2<p*rowVarScaled M N t:=by
 let A:=0.47*P^2/12
 have hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤12*A*M:=by
   refine (squares_4 t hM).trans ?_
   have hsq:=pow_le_pow_left₀ (show 0≤(M:ℝ)*t by positivity) hP 2
   unfold A
   nlinarith only[mulL hsq (Nat.cast_nonneg M)]
 have hgap:0.605≤1-v ((N:ℝ)*t):=by linarith only[v_large hT]
 have hlow:1-A≤exp (-A):=by linarith only[add_one_le_exp (-A)]
 have h₁:=mul_le_mul hJ hgap (by norm_num) (hj.trans hJ)
 have hbase:0≤J*0.605:=mul_nonneg hj (by norm_num)
 have h₂:=mul_le_mul h₁ hlow he (hbase.trans h₁)
 refine lt_of_lt_of_le hn (h₂.trans ?_)
 calc
   _=p*((1-v ((N:ℝ)*t))*(exp (-A)*M)):=by ring
   _≤_:=mulL (rowVarScaled_floor hN ht hm) hp
lemma gamma_floor_small {M N:ℕ} {p t:ℝ} (hM:4≤M) (hN:0<N)
   (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hJ:20≤p*M) (hP:(M:ℝ)*t≤1.7)
   (hd:(M:ℝ)*t≤1.2∨28≤p*M):
   (3.3:ℝ)^2<p*rowVarScaled M N t:=by
 rcases hd with h | h
 · exact gamma_small_aux hM hN hp ht hT (by norm_num) hJ h (by norm_num) (by norm_num)
 · exact gamma_small_aux hM hN hp ht hT (by norm_num) h hP (by norm_num) (by norm_num)
end GW.GeoTail
end
section
namespace GW.Row
open Real GW.Cycle GW.GeoTail GW.Central
def massIntegral (m n p i:ℕ) (t:ℝ):ℝ:=
 sigmaP p m n t*(prob (box m n^p) (exp (-t)) i*π)
def Covered (m n p:ℕ) (t lo hi:ℝ):Prop:=
 ∀i:ℕ,i≤p*(m*n)→
   massIntegral m n p i t≤hi∧
   ((p:ℝ)*mean m n (exp (-t))=i→lo≤massIntegral m n p i t)
lemma as_width {m n p:ℕ} (i:ℕ) {t:ℝ} (ht:0≤t) (hm:0<m) (hp:4≤p):
   WidthWave t ((p:ℝ)*intensity (exp (-t)) n m) n m p
     (arc m n p i (exp (-t)))
     (fun θ=>(wave (exp (-t)) n m θ^p*Fourier.cis (-(i:ℝ)*θ)).re):=
 ⟨ht,hm,hp,rfl,fun x _=>arc_deriv _ _ _ _ _ x,fun x _=>arc_bound _ _ _ _ _ x⟩
private lemma combine_core {m n p i:ℕ} {t lo hi u v c d:ℝ}
   (hm:0<m) (hn:0<n) (hp:4≤p) (ht:0≤t) (hi':i≤p*(m*n))
   (H:
     |scaledArc m n p i t (π*(sigmaP p m n t/n))-scaledArc m n p i t 0|≤u+c∧
     |scaledArc m n p i t (π*(sigmaP p m n t/n))-scaledArc m n p i t (7/4)|≤v+c)
   (tail:sigmaP p m n t*
     |arc m n p i (exp (-t)) π-arc m n p i (exp (-t)) (π/n)|≤d)
   (hlo:lo≤0.99-(v+c+d)) (hhi:u+c+d≤hi):
   massIntegral m n p i t≤hi∧
   ((p:ℝ)*mean m n (exp (-t))=i→lo≤massIntegral m n p i t):=by
 have hr:=sigmaP_pos (by omega:0<p) hm hn ht
 rw[←scaled_span m n p i t (π/n) π hr,
     show π/n*sigmaP p m n t=π*(sigmaP p m n t/n) by ring,
     scaled_pi hr hi'] at tail
 have h₁:=(join_cost H.1 tail).trans hhi
 rw[scaled_zero,sub_zero] at h₁
 refine ⟨(le_abs_self _).trans h₁,?_⟩
 intro hmean
 have h₀:=scaled_at_mean hm hn hp ht hmean
 have h₂:=(abs_le.mp (join_cost H.2 tail)).1
 unfold massIntegral
 linarith only[h₀,h₂,hlo]
lemma broad_cover {m n p:ℕ} {t:ℝ} (hm:7≤m) (hmn:m≤n)
   (hp:4≤p) (ht:0≤t) (hJ:56≤p*m) (hd:p*m<60→n≤14∨3*m≤2*n):
   ((n:ℝ)*t≤1.5→Covered m n p t 0.655 1.59)∧
   ((n:ℝ)*t≤2.5→Covered m n p t 0.465 1.78)∧
   ((n:ℝ)*t≤3.5→Covered m n p t 0.075 2.17):=by
 have hm':0<m:=by omega
 have hn:=hm'.trans_le hmn
 have hn7:=hm.trans hmn
 have hr:=sigmaP_pos (by omega:0<p) hm' hn ht
 have ha:=smallScale_upper_7 hm hmn (Nat.cast_nonneg p) ht
 obtain ⟨h₁,h₂,h₃⟩:=smallScale_lower_7 hm hmn (Nat.cast_nonneg p) ht (by exact_mod_cast hJ)
 have H (i:ℕ) (hT:(n:ℝ)*t≤3.5):=
   small_core hm' hmn ht hr rfl (h₃ hT) rfl _ _ (scaled_deriv i hr)
     (scaled_abs m n p i t)
 refine ⟨?_,?_,?_⟩
 · intro hT i hi
   apply combine_core hm' hn hp ht hi (H i (by linarith))
     (width_cost7_first (as_width i ht hm' hp) hn7 hmn hJ hT hr.le ha)
   all_goals linarith only[broadCost_195 (h₁ hT)]
 · intro hT i hi
   apply combine_core hm' hn hp ht hi (H i (by linarith))
     (width_cost7_middle (as_width i ht hm' hp) hn7 hmn hJ hT hr.le ha)
   all_goals linarith only[broadCost_167 (h₂ hT)]
 intro hT i hi
 apply combine_core hm' hn hp ht hi (H i hT)
   (width_cost7_last (as_width i ht hm' hp) hn7 hmn hJ hT hd hr.le ha)
 all_goals linarith only[broadCost_134 (h₃ hT)]
lemma thin_cover {m n p:ℕ} {t:ℝ} (hm:4≤m) (hmn:6*m≤n)
   (hp:4≤p) (ht:0≤t) (hJ:20≤p*m):
   ((n:ℝ)*t≤1.5→Covered m n p t 0.681 1.538)∧
   ((n:ℝ)*t≤3.5→Covered m n p t 0.450 1.769):=by
 have hm':0<m:=by omega
 have hn:0<n:=by omega
 have hn24:24≤n:=by omega
 have hr:=sigmaP_pos (by omega:0<p) hm' hn ht
 have ha:=smallScale_upper_4 hm hmn (Nat.cast_nonneg p) ht
 obtain ⟨h₁,h₂⟩:=smallScale_lower_4 hm hmn (Nat.cast_nonneg p) ht (by exact_mod_cast hJ)
 have H (i:ℕ) (hT:(n:ℝ)*t≤3.5):=
   small_core_thin hm' hmn ht hr rfl (h₂ hT) rfl _ _ (scaled_deriv i hr)
     (scaled_abs m n p i t)
 constructor
 · intro hT i hi
   apply combine_core hm' hn hp ht hi (H i (by linarith))
     (width_cost24_first (as_width i ht hm' hp) hn24 hmn hJ hT hr.le ha)
   all_goals linarith only[thinCost_120 (h₁ hT)]
 intro hT i hi
 apply combine_core hm' hn hp ht hi (H i hT)
   (width_cost24_last (as_width i ht hm' hp) hn24 hmn hJ hT hr.le ha)
 all_goals linarith only[thinCost_0986 (h₂ hT)]
lemma exceptional_cover {n:ℕ} {t:ℝ} (hn:6≤n) (ht:0≤t)
   (hT:(n:ℝ)*t≤3.5) (i:ℕ) (hi:i≤11*(6*n)):
   massIntegral 6 n 11 i t≤29:=by
 have hr:=sigmaP_pos (by decide:0<11) (by decide:0<6)
   (show 0<n by omega) ht
 have ha:=smallScale_exceptional (by decide:6≤6) hn (Nat.cast_nonneg 11) ht (by norm_num)
 have h:=width_cost6 (as_width i ht (by decide:0<6) (by decide:4≤11))
   hn le_rfl hT hr.le ha.le
 rw[←scaled_span 6 n 11 i t 0 π hr,zero_mul,scaled_zero,sub_zero,scaled_pi hr hi] at h
 exact (le_abs_self _).trans h
end GW.Row
end
section
namespace GW.Tilt
private lemma gain_first (T:ℝ):1≤stepGain T:=by
 unfold stepGain
 split_ifs<;>norm_num
private lemma gain_second {T:ℝ} (hT:1.5≤T):103/100≤stepGain T:=by
 unfold stepGain
 rw[if_neg (by linarith only[hT]:¬ 2*T<3)]
 split_ifs<;>norm_num
private lemma gain_third {T:ℝ} (hT:2.5≤T):13/12≤stepGain T:=by
 unfold stepGain
 rw[if_neg (by linarith only[hT]:¬ 2*T<3),
   if_neg (by linarith only[hT]:¬ 2*T<5)]
 split_ifs<;>norm_num
private lemma gain_last {T:ℝ} (hT:3.5≤T):7/6≤stepGain T:=by
 unfold stepGain
 rw[if_neg (by linarith only[hT]:¬ 2*T<3),
   if_neg (by linarith only[hT]:¬ 2*T<5),
   if_neg (by linarith only[hT]:¬ 2*T<7)]
lemma allowance_ratio (a j k:ℕ) (T:ℝ) {r u:ℝ} {n:ℕ}
   (hr:1≤r) (ht:r≤stepGain T) (hn:n≤5*(j*a))
   (hu:u≤(beta0 a j k:ℝ)/20*r^n):
   (k:ℝ)/j*u≤allowance a j k T:=by
 have hp:r^n≤(stepGain T)^(5*(j*a)):=
   (pow_le_pow_right₀ hr hn).trans (pow_le_pow_left₀ (zero_le_one.trans hr) ht _)
 calc
   _≤(k:ℝ)/j*((beta0 a j k:ℝ)/20*(stepGain T)^(5*(j*a))):=
     mulL (hu.trans (mulL hp (by positivity)))
       (by positivity)
   _=allowance a j k T:=by
     unfold allowance floor0
     by_cases hj:(j:ℝ)=0
     · simp[hj]
     field_simp
     <;>ring
private lemma ordinary (a j k:ℕ) (T:ℝ) {r u:ℝ} {n:ℕ}
   (hr:1≤r) (ht:r≤stepGain T) (hn:n≤5*(j*a))
   (hu:u≤49/20*r^n):
   (k:ℝ)/j*u≤allowance a j k T:=by
 have hb:(49:ℝ)/20≤(beta0 a j k:ℝ)/20:=by
   unfold beta0
   split_ifs<;>norm_num
 exact allowance_ratio a j k T hr ht hn
   (hu.trans (mulR hb (pow_nonneg (zero_le_one.trans hr) n)))
lemma allowance_broad_first (a j k:ℕ) (T:ℝ):
   (k:ℝ)/j*(1.59/0.655)≤allowance a j k T:=
 ordinary a j k T le_rfl (gain_first T) (Nat.zero_le _) (by norm_num)
lemma allowance_broad_second {a j:ℕ} (k:ℕ) {T:ℝ}
   (hA:7≤j*a) (hT:1.5≤T):
   (k:ℝ)/j*(1.78/0.465)≤allowance a j k T:=
 ordinary a j k T (by norm_num) (gain_second hT) (Nat.mul_le_mul_left 5 hA) (by norm_num)
lemma allowance_broad_third {a j:ℕ} (k:ℕ) {T:ℝ}
   (hA:7≤j*a) (hT:2.5≤T):
   (k:ℝ)/j*(2.17/0.075)≤allowance a j k T:=
 ordinary a j k T (by norm_num) (gain_third hT) (Nat.mul_le_mul_left 5 hA) (by norm_num)
lemma allowance_exceptional_first (T:ℝ):
   (11:ℝ)/6*(29/0.465)≤allowance 1 6 11 T:=by
 have h:=allowance_ratio 1 6 11 T (u:=29/0.465) le_rfl (gain_first T)
   (Nat.zero_le _) (by norm_num[beta0])
 exact le_trans (by norm_num) h
lemma allowance_exceptional_third {T:ℝ} (hT:2.5≤T):
   (11:ℝ)/6*(29/0.075)≤allowance 1 6 11 T:=by
 have h:=allowance_ratio 1 6 11 T (u:=29/0.075) (by norm_num) (gain_third hT)
   le_rfl (by norm_num[beta0])
 exact le_trans (by norm_num) h
lemma allowance_thin_first (a j k:ℕ) (T:ℝ):
   (k:ℝ)/j*(1.538/0.681)≤allowance a j k T:=
 ordinary a j k T le_rfl (gain_first T) (Nat.zero_le _) (by norm_num)
lemma allowance_thin_second {a j:ℕ} (k:ℕ) {T:ℝ}
   (hA:4≤j*a) (hT:1.5≤T):
   (k:ℝ)/j*(1.769/0.450)≤allowance a j k T:=
 ordinary a j k T (by norm_num) (gain_second hT) (Nat.mul_le_mul_left 5 hA) (by norm_num)
lemma allowance_growth {A:ℕ} (hA:7≤A):
   46*(A:ℝ)≤49/20*(7/6)^(5*A):=by
 induction A,hA using Nat.le_induction with
 | base=>norm_num
 | succ A hA ih=>
   have h:(7:ℝ)≤A:=by exact_mod_cast hA
   rw[Nat.cast_succ,Nat.mul_succ,pow_add,←mul_assoc]
   calc
     _≤46*(A:ℝ)*(8/7):=by linarith only[h]
     _≤_:=mul_le_mul ih (by norm_num) (by norm_num) (by positivity)
lemma allowance_large {a j k:ℕ} {T:ℝ} (hA:7≤j*a)
   (hjk:j≤k) (hT:3.5≤T):
   46*((j*a:ℕ):ℝ)≤allowance a j k T:=by
 have hj:0<j:=by
   by_contra hn
   rw[Nat.eq_zero_of_not_pos hn,zero_mul] at hA
   norm_num at hA
 have hjk':(1:ℝ)≤(k:ℝ)/j:=by
   rw[le_div_iff₀ (by positivity:(0:ℝ)<j),one_mul]
   exact_mod_cast hjk
 exact (le_mul_of_one_le_left (by positivity:0≤46*((j*a:ℕ):ℝ)) hjk').trans
   (ordinary a j k T (by norm_num) (gain_last hT) le_rfl (allowance_growth hA))
lemma allowance_large_exceptional {T:ℝ} (hT:3.5≤T):
   46*(6:ℝ)≤allowance 1 6 11 T:=by
 have h:=allowance_ratio 1 6 11 T (u:=276) (by norm_num) (gain_last hT)
   le_rfl (by norm_num[beta0])
 exact le_trans (by norm_num) h
lemma allowance_large_thin {a j k:ℕ} {T:ℝ} (hA:4≤j*a)
   (hjk:7*j≤6*k) (hT:3.5≤T):
   54≤allowance a j k T:=by
 have hj:0<j:=by
   by_contra hn
   rw[Nat.eq_zero_of_not_pos hn,zero_mul] at hA
   norm_num at hA
 have hk:(7:ℝ)/6≤(k:ℝ)/j:=by
   rw[div_le_div_iff₀ (by norm_num:(0:ℝ)<6) (by positivity:(0:ℝ)<j),
     mul_comm (k:ℝ) 6]
   exact_mod_cast hjk
 calc
   (54:ℝ)≤7/6*(49/20*(7/6)^(5*4:ℕ)):=by norm_num
   _≤(k:ℝ)/j*(49/20*(7/6)^(5*4:ℕ)):=
     mulR hk (by positivity)
   _≤_:=ordinary a j k T (by norm_num) (gain_last hT) (Nat.mul_le_mul_left 5 hA) le_rfl
end GW.Tilt
end
section
namespace GW.Row
open Real
private lemma clear_mass {P:ℝ} (hP:0<P) (s a q:ℝ):
   s*(a*q/P*π)*P=s*(a*q)*π:=by
 field_simp
 <;>ring
lemma compare_scaled_mass {rL rR L R l r qPow lo hi K B:ℝ}
   (hrL:0<rL) (hrR:0<rR) (hL:0<L) (hR:0<R) (hq:0<qPow)
   (hlo:0<lo) (hhi:0≤hi)
   (hl:lo≤rL*(l*qPow/L*π)) (hr:rR*(r*qPow/R*π)≤hi)
   (hscale:rL/rR≤K) (hB:K*(hi/lo)≤B):
   r*L≤B*l*R:=by
 have h:=(mulR hscale (div_nonneg hhi hlo.le)).trans hB
 have hb:0≤B:=(mul_nonneg (div_nonneg hrL.le hrR.le) (div_nonneg hhi hlo.le)).trans h
 rw[div_mul_div_comm,div_le_iff₀ (mul_pos hrR hlo)] at h
 have hl':=mulR hl hL.le
 have hr':=mulR hr hR.le
 rw[clear_mass hL] at hl'
 rw[clear_mass hR] at hr'
 apply le_of_mul_le_mul_left _ (show 0<rL*rR*qPow*π by positivity)
 linarith only[mulR hr' (show 0≤rL*L by positivity),
   mulR h (mul_pos hL hR).le,
   mulR hl' (show 0≤B*rR*R by positivity)]
lemma mass_gap {c:ℝ} (hc:10≤c):0.99≤1-exp (-c):=by
 have he:(100:ℝ)≤exp 10:=by
   refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=10) (by norm_num) 4)
   norm_num[Finset.sum_range_succ,Nat.factorial]
 have hu:exp (-c)≤1/100:=by
   rw[Real.exp_neg,←one_div]
   exact one_div_le_one_div_of_le (by norm_num) (he.trans (Real.exp_le_exp.mpr hc))
 linarith only[hu]
lemma left_mass_of_scale {rL L l qPow t lo c B:ℝ}
   (hrL:0<rL) (hL:0<L) (hlo:0≤lo) (hc:10≤c) (hB:0≤B)
   (hl:lo≤rL*(l*qPow/L*π))
   (hscale:t*rL*π≤B*0.99*lo):
   t*L≤B*(1-exp (-c))*(l*qPow):=by
 have hg:=mass_gap hc
 have hs:=hscale.trans (mulR (mulL hg hB) hlo)
 have hm:=mulR hl hL.le
 rw[clear_mass hL] at hm
 have hpos:0≤B*(1-exp (-c)):=mul_nonneg hB (le_trans (by norm_num) hg)
 apply le_of_mul_le_mul_left _ (mul_pos hrL Real.pi_pos)
 linarith only[mulR hs hL.le,mulL hm hpos]
lemma left_mass_broad {rL L l qPow t γ J A B:ℝ}
   (hrL:0<rL) (hL:0<L) (hA:0≤A)
   (hγ:γ=t*rL) (hγJ:γ^2≤J) (hJ:J≤2*A^2)
   (hl:0.115≤rL*(l*qPow/L*π)) (hB:46*A≤B):
   t*L≤B*(1-exp (-(4.75^2)))*(l*qPow):=by
 have hs:γ≤1.5*A:=by
   apply le_of_not_gt
   intro h
   have hp:0<γ+1.5*A:=by linarith only[h,hA]
   linarith only[mul_pos (sub_pos.mpr h) hp,hγJ,hJ,sq_nonneg A]
 refine left_mass_of_scale hrL hL (by norm_num) (by norm_num) (le_trans (by positivity) hB)
   hl ?_
 rw[←hγ]
 have hu:=mul_le_mul hs GW.Trig.pi_bounds.2 Real.pi_pos.le (by positivity)
 linarith only[hu,hA,hB]
lemma left_mass_thin {rL L l qPow t γ J B:ℝ}
   (hrL:0<rL) (hL:0<L)
   (hγ:γ=t*rL) (hγJ:γ^2≤J) (hJ:J≤45)
   (hl:0.396≤rL*(l*qPow/L*π)) (hB:54≤B):
   t*L≤B*(1-exp (-(3.3^2)))*(l*qPow):=by
 have hs:γ≤6.71:=by linarith only[sq_nonneg (γ-6.71),hγJ,hJ]
 refine left_mass_of_scale hrL hL (by norm_num) (by norm_num) (le_trans (by norm_num) hB)
   hl ?_
 rw[←hγ]
 have hu:=mul_le_mul hs GW.Trig.pi_bounds.2 Real.pi_pos.le (by norm_num)
 linarith only[hu,hB]
end GW.Row
end
namespace GW.RowSizes
lemma total_lower {a j k:ℕ} (hj:4≤j) (hjk:j<k):
   20*a≤a*j*k:=by
 have h:20≤j*k:=Nat.mul_le_mul hj (show 5≤k by omega)
 rw[Nat.mul_comm 20 a,Nat.mul_assoc]
 exact Nat.mul_le_mul_left a h
lemma row_products {a j k:ℕ} (hj:4≤j) (hjk:j<k):
   j*(k*a)=a*j*k∧k*(j*a)=a*j*k∧
     4*(k*a)≤a*j*k∧4*(j*a)≤a*j*k:=by
 have hl:j*(k*a)=a*j*k:=by
   simp only[Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
 have hr:k*(j*a)=a*j*k:=by
   simp only[Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
 exact ⟨hl,hr,(Nat.mul_le_mul_right _ hj).trans hl.le,
   (Nat.mul_le_mul_right _ (show 4≤k by omega)).trans hr.le⟩
lemma size_upper {a j k:ℕ} (ha:1≤a) (hj:4≤j) (hk:k<2*j):
   k<2*(j*a)∧a*j*k<2*(j*a)^2:=by
 have hja:=Nat.mul_le_mul_left j ha
 rw[Nat.mul_one] at hja
 have h:k<2*(j*a):=by omega
 refine ⟨h,?_⟩
 calc
   _=j*a*k:=by rw[Nat.mul_comm a j]
   _<j*a*(2*(j*a)):=Nat.mul_lt_mul_of_pos_left h (by omega)
   _=_:=by rw[Nat.pow_two,Nat.mul_left_comm]
private lemma options_four {k:ℕ} (hjk:4<k) (hk:k<2*4)
   (hc:Nat.Coprime 4 k):k=5∨k=7:=by
 have h6:k≠6:=by
   intro e
   subst k
   exact (by decide:¬ Nat.Coprime 4 6) hc
 omega
private lemma options_six {k:ℕ} (hjk:6<k) (hk:k<2*6)
   (hc:Nat.Coprime 6 k):k=7∨k=11:=by
 have h8:k≠8:=by
   intro e
   subst k
   exact (by decide:¬ Nat.Coprime 6 8) hc
 have h9:k≠9:=by
   intro e
   subst k
   exact (by decide:¬ Nat.Coprime 6 9) hc
 have h10:k≠10:=by
   intro e
   subst k
   exact (by decide:¬ Nat.Coprime 6 10) hc
 omega
lemma small_cases {a j k:ℕ} (ha:1≤a) (hj:4≤j) (hjk:j<k)
   (hk:k<2*j) (hc:Nat.Coprime j k) (hJ:a*j*k<56):
   (a=1∧j=4∧k=5)∨(a=1∧j=4∧k=7)∨
   (a=1∧j=5∧6≤k∧k≤9)∨(a=1∧j=6∧k=7)∨
   (a=2∧j=4∧k=5):=by
 have hj₆:j≤6:=by
   by_contra hn
   have h:56≤a*j*k:=
     Nat.mul_le_mul (Nat.mul_le_mul ha (show 7≤j by omega)) (show 8≤k by omega)
   omega
 rcases (show j=4∨j=5∨j=6 by omega) with rfl | rfl | rfl
 · rcases options_four hjk hk hc with rfl | rfl<;>omega
 · have h:=Nat.mul_le_mul_left (a*5) (show 6≤k by omega)
   omega
 · rcases options_six hjk hk hc with rfl | rfl<;>omega
lemma small {a j k:ℕ} (ha:1≤a) (hj:4≤j) (hjk:j<k)
   (hk:k<2*j) (hc:Nat.Coprime j k) (hJ:a*j*k<56):
   20≤a*j*k∧a*j*k≤45∧
     (a*j*k=20∨28≤a*j*k)∧7*j≤6*k:=by
 rcases small_cases ha hj hjk hk hc hJ with
   ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,_,_⟩ |
   ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩<;>omega
lemma large_left {a j k:ℕ} (ha:1≤a) (hjk:j<k) (hJ:56≤a*j*k):
   8≤k*a:=by
 by_contra hn
 have hka:=Nat.mul_le_mul_left k ha
 rw[Nat.mul_one] at hka
 have h:=Nat.mul_le_mul (show k*a≤7 by omega) (show j≤6 by omega)
 rw[show k*a*j=a*j*k by
   simp only[Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]] at h
 omega
lemma large_right {a j k:ℕ} (ha:1≤a) (hj:4≤j) (hjk:j<k)
   (hk:k<2*j) (hc:Nat.Coprime j k) (hJ:56≤a*j*k):
   7≤j*a∨(a=1∧j=6∧k=11):=by
 by_cases h:2≤a
 · have h8:8≤j*a:=Nat.mul_le_mul hj h
   exact Or.inl (by omega)
 have ha₁:a=1:=by omega
 subst a
 rw[Nat.one_mul] at hJ
 rw[Nat.mul_one]
 rcases le_or_gt 7 j with h7 | h7
 · exact Or.inl h7
 have hj₆:j=6:=by
   by_contra hn
   have h45:j*k≤45:=Nat.mul_le_mul (show j≤5 by omega) (show k≤9 by omega)
   omega
 subst j
 rcases options_six hjk hk hc with rfl | rfl<;>omega
lemma short_width {a c j k m:ℕ} (hac:a≤c)
   (hj:4≤j) (hjk:j<k) (hJ:a*j*k<60) (hm:m≤k):
   m*c≤14∨3*(m*a)≤2*(m*c):=by
 have ha₂:a≤2:=by
   have h:=total_lower (a:=a) hj hjk
   omega
 by_cases he:c=a
 · subst c
   have h:=(row_products (a:=a) hj hjk).2.2.1
   have hma:=Nat.mul_le_mul_right a hm
   omega
 · right
   rw[Nat.mul_left_comm 3,Nat.mul_left_comm 2]
   exact Nat.mul_le_mul_left m (by omega)
private lemma product_lower {a c j k u v d:ℕ}
   (hac:a≤c) (ha:u≤a) (hk:v≤k) (hd:d≤k-j):
   u*u*v*d≤a*c*k*(k-j):=
 Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha (ha.trans hac)) hk) hd
lemma large_C {a c j k:ℕ} (ha:1≤a) (hac:a≤c) (hj:4≤j)
   (hjk:j<k) (hk:k<2*j) (hc:Nat.Coprime j k) (hJ:56≤a*j*k):
   8≤a*c*k*(k-j)∧
   (j<7→24≤a*c*k*(k-j))∧
   (j=4→45≤a*c*k*(k-j))∧
   (j=5→24≤a*c*k*(k-j))∧
   (j=6→28≤a*c*k*(k-j)):=by
 have hR:=large_right ha hj hjk hk hc hJ
 have hd:1≤k-j:=by omega
 have h8:8≤a*c*k*(k-j):=by
   calc
     8=8*1*1:=rfl
     _≤k*a*c*(k-j):=
       Nat.mul_le_mul (Nat.mul_le_mul (large_left ha hjk hJ) (ha.trans hac)) hd
     _=_:=by rw[Nat.mul_assoc k a c,Nat.mul_comm k (a*c)]
 have h4 (e:j=4):45≤a*c*k*(k-j):=by
   subst j
   have ha₂:2≤a:=by omega
   by_cases ha₃:3≤a
   · exact product_lower hac ha₃ (show 5≤k by omega) hd
   have he:a=2:=by omega
   rw[he] at hJ
   have h7:7≤k:=by omega
   have h84:=product_lower hac ha₂ h7 (show 3≤k-4 by omega)
   omega
 have h5 (e:j=5):24≤a*c*k*(k-j):=by
   subst j
   have ha₂:2≤a:=by omega
   exact product_lower hac ha₂ (show 6≤k by omega) hd
 have h6 (e:j=6):28≤a*c*k*(k-j):=by
   subst j
   by_cases ha₂:2≤a
   · exact product_lower hac ha₂ (show 7≤k by omega) hd
   have h11:11≤k:=by omega
   have h55:=product_lower hac ha h11 (show 5≤k-6 by omega)
   omega
 refine ⟨h8,?_,h4,h5,h6⟩
 intro h7
 rcases (show j=4∨j=5∨j=6 by omega) with e | e | e
 · exact le_trans (by omega:24≤45) (h4 e)
 · exact h5 e
 · exact le_trans (by omega:24≤28) (h6 e)
lemma large_weighted_C {a c j k:ℕ} (ha:1≤a) (hac:a≤c) (hj:4≤j)
   (hjk:j<k) (hk:k<2*j) (hc:Nat.Coprime j k) (hJ:56≤a*j*k):
   392≤j^2*(a*c*k*(k-j))∧
     (j<7→600≤j^2*(a*c*k*(k-j))):=by
 obtain ⟨h8,h24,h45,_,_⟩:=large_C ha hac hj hjk hk hc hJ
 rw[Nat.pow_two]
 have h600 (h:j<7):600≤j*j*(a*c*k*(k-j)):=by
   by_cases e:j=4
   · have h720:=Nat.mul_le_mul (Nat.mul_le_mul hj hj) (h45 e)
     omega
   have h5:5≤j:=by omega
   exact Nat.mul_le_mul (Nat.mul_le_mul h5 h5) (h24 h)
 refine ⟨?_,h600⟩
 rcases lt_or_ge j 7 with h | h
 · exact le_trans (by omega:392≤600) (h600 h)
 · exact Nat.mul_le_mul (Nat.mul_le_mul h h) h8
end GW.RowSizes
section
namespace GW.Row
open Real GW.GeoTail GW.Tilt
private lemma from_integrals {a c j k i u:ℕ} {t lo hi B:ℝ}
   (ha:1≤a) (hac:a≤c) (hj:4≤j) (hjk:j<k) (ht:0≤t)
   (hl:lo≤massIntegral (k*a) (k*c) j i t)
   (hr:massIntegral (j*a) (j*c) k u t≤hi) (hlo:0<lo) (hhi:0≤hi)
   (hB:(k:ℝ)/j*(hi/lo)≤B):
   prob (box (j*a) (j*c)^k) (exp (-t)) u≤B*prob (box (k*a) (k*c)^j) (exp (-t)) i:=by
 have ha':0<a:=ha
 have hc:0<c:=by omega
 have hj':0<j:=by omega
 have hk:0<k:=by omega
 have hrL:=sigmaP_pos hj' (Nat.mul_pos hk ha') (Nat.mul_pos hk hc) ht
 have hrR:=sigmaP_pos hk (Nat.mul_pos hj' ha') (Nat.mul_pos hj' hc) ht
 have hsc:=sigmaP_ratio hj' hjk.le ha' hc ht
 have h:=compare_scaled_mass (l:=prob (box (k*a) (k*c)^j) (exp (-t)) i)
   (r:=prob (box (j*a) (j*c)^k) (exp (-t)) u)
   hrL hrR zero_lt_one zero_lt_one zero_lt_one hlo hhi
   (by simpa only[massIntegral,mul_one,div_one] using hl)
   (by simpa only[massIntegral,mul_one,div_one] using hr) hsc hB
 simpa only[mul_one] using h
lemma local_small {a c j k i u:ℕ} {t:ℝ}
   (ha:1≤a) (hac:a≤c) (hj:4≤j) (hjk:j<k) (hk:k<2*j)
   (hc:Nat.Coprime j k) (hside:56≤a*j*k∨6*a≤c)
   (hi:i≤j*(k*a*(k*c))) (hu:u≤k*(j*a*(j*c))) (ht:0≤t)
   (hmean:(j:ℝ)*mean (k*a) (k*c) (exp (-t))=i)
   (hT:((k*c:ℕ):ℝ)*t≤3.5):
   prob (box (j*a) (j*c)^k) (exp (-t)) u≤
     allowance a j k (((k*c:ℕ):ℝ)*t)*prob (box (k*a) (k*c)^j) (exp (-t)) i:=by
 have htrk:=Nat.mul_le_mul_right c hjk.le
 have htr:((j*c:ℕ):ℝ)*t≤((k*c:ℕ):ℝ)*t:=
   mulR (Nat.cast_le.mpr htrk) ht
 have hkr:4≤k:=by omega
 have hja:4≤j*a:=(show 4≤4*1 by decide).trans (Nat.mul_le_mul hj ha)
 have hka:4≤k*a:=(show 4≤4*1 by decide).trans (Nat.mul_le_mul hkr ha)
 have hL:=Nat.mul_le_mul_left k hac
 have hR:=Nat.mul_le_mul_left j hac
 obtain ⟨heL,heR,_⟩:=RowSizes.row_products (a:=a) hj hjk
 rcases lt_or_ge (a*j*k) 56 with hJ | hJ
 · have hw:=hside.resolve_left hJ.not_ge
   have hwt (x:ℕ):6*(x*a)≤x*c:=by
     rw[mul_left_comm]; exact Nat.mul_le_mul_left x hw
   have h20:=(RowSizes.small ha hj hjk hk hc hJ).1
   obtain ⟨l₁,l₂⟩:=thin_cover hka (hwt k) hj ht (heL.symm ▸ h20:20≤j*(k*a))
   obtain ⟨r₁,r₂⟩:=thin_cover hja (hwt j) hkr ht (heR.symm ▸ h20:20≤k*(j*a))
   rcases le_total (((k*c:ℕ):ℝ)*t) 1.5 with h | h
   · exact from_integrals ha hac hj hjk ht ((l₁ h i hi).2 hmean)
       (r₁ (htr.trans h) u hu).1 (by norm_num) (by norm_num) (allowance_thin_first _ _ _ _)
   exact from_integrals ha hac hj hjk ht ((l₂ hT i hi).2 hmean)
     (r₂ (htr.trans hT) u hu).1 (by norm_num) (by norm_num) (allowance_thin_second _ hja h)
 have h8:=RowSizes.large_left ha hjk hJ
 obtain ⟨l₁,l₂,l₃⟩:=broad_cover (by omega:7≤k*a) hL hj ht
   (by rw[heL]; exact hJ) (fun h=>RowSizes.short_width hac hj hjk (heL ▸ h) le_rfl)
 rcases RowSizes.large_right ha hj hjk hk hc hJ with h7 | ⟨rfl,rfl,rfl⟩
 · obtain ⟨r₁,r₂,r₃⟩:=broad_cover h7 hR hkr ht (by rw[heR]; exact hJ)
     (fun h=>RowSizes.short_width hac hj hjk (heR ▸ h) hjk.le)
   rcases le_total (((k*c:ℕ):ℝ)*t) 1.5 with h | h
   · exact from_integrals ha hac hj hjk ht ((l₁ h i hi).2 hmean)
       (r₁ (htr.trans h) u hu).1 (by norm_num) (by norm_num) (allowance_broad_first _ _ _ _)
   rcases le_total (((k*c:ℕ):ℝ)*t) 2.5 with h' | h'
   · exact from_integrals ha hac hj hjk ht ((l₂ h' i hi).2 hmean)
       (r₂ (htr.trans h') u hu).1 (by norm_num) (by norm_num) (allowance_broad_second _ h7 h)
   exact from_integrals ha hac hj hjk ht ((l₃ hT i hi).2 hmean)
     (r₃ (htr.trans hT) u hu).1 (by norm_num) (by norm_num) (allowance_broad_third _ h7 h')
 have hb:=exceptional_cover hR ht (htr.trans hT) u hu
 rcases le_total (((11*c:ℕ):ℝ)*t) 2.5 with h | h
 · exact from_integrals ha hac hj hjk ht ((l₂ h i hi).2 hmean) hb
     (by norm_num) (by norm_num) (by simpa only[Nat.cast_ofNat] using (allowance_exceptional_first (((11*c:ℕ):ℝ)*t)))
 exact from_integrals ha hac hj hjk ht ((l₃ hT i hi).2 hmean) hb
   (by norm_num) (by norm_num) (by simpa only[Nat.cast_ofNat] using allowance_exceptional_third h)
end GW.Row
end
section
namespace GW.Sinc
def Q (s:ℝ):ℝ:=
 1-s/12+s^2/360-s^3/20160+
   s^4/1814400-s^5/239500800
def Qprime (s:ℝ):ℝ:=
 -(1/12)+s/180-s^2/6720+s^3/453600-s^4/47900160
private def lowerCert (s u:ℝ):ℝ:=
 68800+6760*(64-(s+2*u))+40*(s+2*u-64)^2+
   (32-s)*(s^2+2*s*u+3*u^2)+
   40*(s^2+2*s*u)+4*u^2*(30-u)+20*(s-u)^2
private lemma lower_factor (s u:ℝ):
   Q s-(Q u+Qprime u*(s-u))=
     (s-u)^2*lowerCert s u/239500800:=by
 unfold Q Qprime lowerCert
 ring
lemma Q_tangent (u s:ℝ) (hu:0≤u) (hu':u≤17)
   (hs:0≤s) (hs':s≤30):
   Q u+Qprime u*(s-u)≤Q s:=by
 have hw:0≤64-(s+2*u):=by linarith
 have hsu:0≤32-s:=by linarith
 have huu:0≤30-u:=by linarith
 have hc:0≤lowerCert s u:=by
   unfold lowerCert
   positivity
 apply sub_nonneg.mp
 rw[lower_factor]
 positivity
lemma Qprime_mono (u v:ℝ) (hu:0≤u) (huv:u≤v) (hv:v≤17):
   Qprime u≤Qprime v:=by
 rcases huv.eq_or_lt with he | hlt
 · exact (congrArg Qprime he).le
 have h₁:=Q_tangent u v hu (huv.trans hv) (hu.trans huv) (by linarith)
 have h₂:=Q_tangent v u (hu.trans huv) hv hu (by linarith)
 rw[show u-v=-(v-u) by ring,mul_neg] at h₂
 refine le_of_mul_le_mul_right ?_ (sub_pos.mpr hlt)
 linarith only[h₁,h₂]
lemma Qprime_neg (u:ℝ) (hu:0≤u) (hu':u≤17):
   Qprime u<0:=by
 exact lt_of_le_of_lt (Qprime_mono u 17 hu hu' le_rfl) (by norm_num[Qprime])
lemma tangent_far (u s:ℝ) (hu:0≤u) (hu':u≤17) (hs:30≤s):
   Q u+Qprime u*(s-u)<0:=by
 have h₁:=Q_tangent u 17 hu hu' (by norm_num) (by norm_num)
 have h₂:=mulR (Qprime_mono u 17 hu hu' le_rfl)
   (show 0≤s-17 by linarith)
 have h₃:=mul_le_mul_of_nonpos_left (show (13:ℝ)≤s-17 by linarith)
   (Qprime_neg 17 (by norm_num) le_rfl).le
 have h₄:Q 17+Qprime 17*13<0:=by norm_num[Q,Qprime]
 calc
   Q u+Qprime u*(s-u)=
       (Q u+Qprime u*(17-u))+Qprime u*(s-17):=by ring
   _≤Q 17+Qprime 17*13:=add_le_add h₁ (h₂.trans h₃)
   _<0:=h₄
lemma tangent_of_lower (u y h:ℝ) (hu:0≤u) (hu':u≤17)
   (hq:Q (y^2)≤h) (hh:0≤h):
   Q u+Qprime u*(y^2-u)≤h:=by
 rcases le_total (y^2) 30 with hs | hs
 · exact (Q_tangent u (y^2) hu hu' (sq_nonneg y) hs).trans hq
 · exact (tangent_far u (y^2) hu hu' hs).le.trans hh
private def upperCert (s u:ℝ):ℝ:=
 801+858*(51-(s+2*u))+41*(s+2*u-51)^2+
   (s+2*u)^2/9+185*(s-u)^2/9+
   (17-s)*(s^2+4*s*u/3+u^2)+
   (17-u)*(2*s^2/3+2*s*u+4*u^2)+
   (s^4+2*s^3*u+3*s^2*u^2+4*s*u^3+5*u^4)/132
end GW.Sinc
end
section
namespace GW.Sinc
open Real
lemma Q_quadratic {s:ℝ} (hs:0≤s) (hu:s≤10):
   1-s/12+0.00228*s^2≤Q s:=by
 have h₂:0≤s^2:=sq_nonneg s
 have h₄:0≤s^4:=pow_nonneg hs 4
 have h₃:=mul_nonneg h₂ (sub_nonneg.mpr hu)
 have h₅:=mul_nonneg h₄ (sub_nonneg.mpr hu)
 unfold Q
 linarith only[h₂,h₃,h₄,h₅]
private lemma test_of_split {z E r d b P:ℝ} (hz:0≤z) (hb:0≤b)
   (hP:P≤Q (E*z))
   (hlo:z≤1/3→(1+z/2)*(1+b*(r*z))≤(1+b*z)*P)
   (hhi:1/3≤z→(1+z/2)*(1+b*d)≤(1+b*z)*P):
   (1+z/2)*(1+b*min (r*z) d)≤(1+b*z)*Q (E*z):=by
 refine le_trans ?_ (mulL hP (by positivity:0≤1+b*z))
 rcases le_total z (1/3) with hl | hh
 · refine le_trans ?_ (hlo hl)
   apply mulL _ (show 0≤1+z/2 by positivity)
   linarith only[mulL (min_le_left (r*z) d) hb]
 · refine le_trans ?_ (hhi hh)
   apply mulL _ (show 0≤1+z/2 by positivity)
   linarith only[mulL (min_le_right (r*z) d) hb]
lemma log_test_77 {z:ℝ} (hz:0≤z) (hu:z≤1):
   (1+z/2)*(1+3.5*min (0.40*z) 0.13)≤
     (1+3.5*z)*Q (7.7*z):=by
 refine test_of_split (P:=1-0.65*z+0.14*z^2) hz
   (show (0:ℝ)≤3.5 by norm_num) ?_ ?_ ?_
 · have h:=Q_quadratic (by positivity:0≤7.7*z) (by linarith only[hu])
   linarith only[h,hz,mul_nonneg hz (sub_nonneg.mpr hu)]
 · intro h
   linarith only[hz,mul_nonneg hz (sub_nonneg.mpr h),show 0≤z^3 by positivity]
 · intro h
   have h₀:=sub_nonneg.mpr h
   have h₁:=sub_nonneg.mpr hu
   linarith only[h₀,h₁,mul_nonneg h₀ h₁,mul_nonneg h₀ (sq_nonneg (1-z))]
lemma log_test_10 {z:ℝ} (hz:0≤z) (hu:z≤1):
   (1+z/2)*(1+3.5*min (0.25*z) 0.052)≤
     (1+3.5*z)*Q (10*z):=by
 refine test_of_split (P:=1-0.834*z+0.228*z^2) hz
   (show (0:ℝ)≤3.5 by norm_num) ?_ ?_ ?_
 · have h:=Q_quadratic (by positivity:0≤10*z) (by linarith only[hu])
   linarith only[h,hz]
 · intro h
   linarith only[hz,mul_nonneg hz (sub_nonneg.mpr h),show 0≤z^3 by positivity]
 · intro h
   have h₀:=sub_nonneg.mpr h
   have h₁:=sub_nonneg.mpr hu
   linarith only[h₀,h₁,mul_nonneg h₀ h₁,mul_nonneg h₀ (sq_nonneg (1-z))]
lemma log_test_14 {z:ℝ} (hz:0≤z) (hu:z≤1):
   (1+z/2)*(1+1.3*min (0.40*z) 0.13)≤
     (1+1.3*z)*Q (1.4*z):=by
 refine test_of_split (P:=1-1.4*z/12) hz
   (show (0:ℝ)≤1.3 by norm_num) ?_ ?_ ?_
 · have h:=Q_quadratic (by positivity:0≤1.4*z) (by linarith only[hu])
   linarith only[h,sq_nonneg z]
 · intro h
   linarith only[hz,mul_nonneg hz (sub_nonneg.mpr h)]
 · intro h
   have h₀:=sub_nonneg.mpr h
   have h₁:=sub_nonneg.mpr hu
   linarith only[h₀,h₁,mul_nonneg h₀ h₁]
lemma log_test_bound {E r₀ d b z S R U L:ℝ}
   (hz:0≤z) (hb:0≤b) (hS:0≤S) (hR:R≤r₀*S)
   (hU:U≤z*R) (hUd:U≤d*S)
   (hg:z*S*Q (E*z)/(1+z/2)≤L+U)
   (ht:(1+z/2)*(1+b*min (r₀*z) d)≤(1+b*z)*Q (E*z)):
   z*(S-R)≤(1+b*z)*L:=by
 have hm:U≤min (r₀*z) d*S:=by
   rcases le_total (r₀*z) d with h | h
   · rw[min_eq_left h]
     linarith only[hU,mulL hR hz]
   · rw[min_eq_right h]
     exact hUd
 have hs:z*(S-R)+(1+b*z)*U≤z*S*(1+b*min (r₀*z) d):=by
   linarith only[hU,mulL hm (mul_nonneg hb hz)]
 have h₁:0<1+b*z:=by positivity
 have h₂:0<1+z/2:=by positivity
 have hq:=(div_le_iff₀ h₂).mp hg
 apply le_of_mul_le_mul_left _ h₂
 linarith only[mulL hs h₂.le,
   mulL ht (mul_nonneg hz hS),
   mulL hq h₁.le]
end GW.Sinc
end
section
namespace GW.Sinc
open Real Finset GW.GeoTail GW.PairModulus
lemma Q_le_H (y:ℝ):Q (y^2)≤H y:=by
 by_cases hy:y=0
 · subst y
   norm_num[Q,H_zero]
 rw[H,if_neg hy]
 unfold Q
 linarith only[GW.Trig.sinc_poly y hy]
private lemma H_cap (y:ℝ):y^2*H y≤4:=by
 by_cases hy:y=0
 · subst y
   norm_num
 have hs:=pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (y/2)) 2
 rw[sq_abs,one_pow] at hs
 rw[H,if_neg hy,div_pow,←mul_div_assoc,
   div_le_iff₀ (sq_pos_of_ne_zero (div_ne_zero hy (by norm_num)))]
 linarith only[mulL hs (sq_nonneg y)]
private lemma H_unit {y:ℝ} (hy:0≤y):H y≤1:=by
 rcases le_total y (2*π) with h | h
 · exact H_le_one hy h
 have h₂:(2:ℝ)≤y:=by linarith only[h,GW.Trig.pi_bounds.1]
 have h₃:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2) h₂ 2
 linarith only[H_cap y,mulR h₃ (H_nonneg y)]
def charge (x w:ℝ):ℝ:=w^2*(v x*H (x*w))
lemma charge_nonneg (x w:ℝ):0≤charge x w:=
 mul_nonneg (sq_nonneg _) (mul_nonneg (v_nonneg _) (H_nonneg _))
lemma charge_le {x w:ℝ} (hx:0<x) (hw:0≤w):
   charge x w≤w^2*v x:=by
 unfold charge
 exact mulL
   (mul_le_of_le_one_right (v_nonneg x) (H_unit (mul_nonneg hx.le hw))) (sq_nonneg _)
lemma charge_shift_le {T x d:ℝ} (w:ℝ) (hT:0<T) (hx:0<x)
   (hd:4*exp (-T)/(1-exp (-T))^2≤d):
   charge (T+x) w≤d*v x:=by
 have hcap:(T+x)^2*charge (T+x) w≤4*v (T+x):=by
   unfold charge
   linarith only[mulR (H_cap ((T+x)*w)) (v_nonneg (T+x))]
 have hv:4*v T≤T^2*d:=by
   unfold v
   refine le_of_eq_of_le ?_ (mulL hd (sq_nonneg T))
   ring
 apply le_of_mul_le_mul_left _ (pow_pos hT 2)
 have hsq:=pow_le_pow_left₀ hT.le (le_add_of_nonneg_right hx.le) 2
 linarith only[hcap,mulR hsq (charge_nonneg (T+x) w),
   v_add_le hT hx,mulR hv (v_nonneg x)]
variable {ι:Type*}
lemma charge_sum_lower (s:Finset ι) (x:ι→ℝ) {w E:ℝ}
   (hw:0≤w) (hw':w≤1) (hE:0≤E) (hE':E≤10)
   (hm:(∑j∈s,v (x j)*(x j)^2)≤E*∑j∈s,v (x j)):
   w^2*(∑j∈s,v (x j))*Q (E*w^2)≤∑j∈s,charge (x j) w:=by
 have hu:0≤E*w^2:=by positivity
 have hu':E*w^2≤17:=by
   have hl:=pow_le_pow_left₀ hw hw' 2
   rw[one_pow] at hl
   linarith only[hE',mulL hl hE]
 let c:=w^2*w^2*Qprime (E*w^2)
 have hc:c≤0:=mul_nonpos_of_nonneg_of_nonpos (by positivity) (Qprime_neg _ hu hu').le
 calc
   _≤w^2*(∑j∈s,v (x j))*Q (E*w^2)+
       c*((∑j∈s,v (x j)*(x j)^2)-E*∑j∈s,v (x j)):=
     le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hc (sub_nonpos.mpr hm))
   _=∑j∈s,(w^2*v (x j)*Q (E*w^2)+
       c*(v (x j)*(x j)^2-E*v (x j))):=by
     simp only[Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
       mul_sub]
   _≤_:=by
     refine Finset.sum_le_sum ?_
     intro j _
     have h:=tangent_of_lower _ _ _ hu hu' (Q_le_H (x j*w)) (H_nonneg _)
     unfold charge c
     linarith only[mulL h (mul_nonneg (sq_nonneg w) (v_nonneg (x j)))]
private lemma ratio_exp {A B z:ℝ} (ha:0≤A) (haz:A≤z):
   (1+B)/(1+A)≤exp (B-A/(1+z/2)):=by
 have hz:=ha.trans haz
 have hc:A/(1+z/2)*((1+A)+1)≤2*((1+A)-1):=by
   rw[div_mul_eq_mul_div,div_le_iff₀ (show 0<1+z/2 by positivity)]
   linarith only[mulL haz ha]
 have he:=exp_of_chord (by positivity:0≤1+A) (by positivity:0≤A/(1+z/2)) hc
 rw[div_le_iff₀ (show 0<1+A by positivity),sub_eq_add_neg,exp_add,mul_assoc]
 exact (show 1+B≤exp B by linarith only[add_one_le_exp B]).trans
   (le_mul_of_one_le_right (exp_pos B).le he)
private lemma pair_normalized (i:ℝ) {t θ w:ℝ} (ht:0<t) (hθ:θ=t*w):
   pairBase i t θ=t^2*(1+charge (i*t) w):=by
 rw[pairBase,vAt,if_neg ht.ne',hθ,charge,←mul_assoc i t w]
 ring
lemma pair_charge (i N:ℝ) {t θ w:ℝ} (hi:0< i) (ht:0<t)
   (hw:0≤w) (hθ:θ=t*w):
   0≤pairBase (N+i) t θ/pairBase i t θ∧
   pairBase (N+i) t θ/pairBase i t θ≤
     exp (charge (N*t+i*t) w-charge (i*t) w/(1+w^2/2)):=by
 rw[pair_normalized (N+i) ht hθ,pair_normalized i ht hθ,add_mul N i t,
   mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')]
 have ha:=charge_nonneg (i*t) w
 have hb:=charge_nonneg (N*t+i*t) w
 refine ⟨by positivity,ratio_exp ha ?_⟩
 exact (charge_le (mul_pos hi ht) hw).trans
   (mul_le_of_le_one_right (sq_nonneg w) (v_le_one (mul_pos hi ht)))
lemma charge_exponent (s:Finset ι) (x:ι→ℝ) {T w E r₀ d b:ℝ}
   (hx:∀j∈s,0<x j) (hT:0<T) (hw:0≤w) (hw':w≤1)
   (hE:0≤E) (hE':E≤10) (hb:0≤b)
   (hm:(∑j∈s,v (x j)*(x j)^2)≤E*∑j∈s,v (x j))
   (hr:v T≤r₀) (hd:4*exp (-T)/(1-exp (-T))^2≤d)
   (htest:(1+w^2/2)*(1+b*min (r₀*w^2) d)≤
     (1+b*w^2)*Q (E*w^2)):
   (∑j∈s,(charge (T+x j) w-charge (x j) w/(1+w^2/2)))≤
     -(w^2*((∑j∈s,v (x j))-∑j∈s,v (T+x j))/(1+b*w^2)):=by
 let S:=∑j∈s,v (x j)
 let R:=∑j∈s,v (T+x j)
 let U:=∑j∈s,charge (T+x j) w
 let D:=(∑j∈s,charge (x j) w)/(1+w^2/2)
 have hS:0≤S:=Finset.sum_nonneg (fun _ _=>v_nonneg _)
 have hR:R≤r₀*S:=by
   unfold R S
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum fun j hj=>(v_add_le hT (hx j hj)).trans
     (mulR hr (v_nonneg _))
 have hU:U≤w^2*R:=by
   unfold U R
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum fun j hj=>charge_le (add_pos hT (hx j hj)) hw
 have hUd:U≤d*S:=by
   unfold U S
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum fun j hj=>charge_shift_le w hT (hx j hj) hd
 have hg:w^2*S*Q (E*w^2)/(1+w^2/2)≤(D-U)+U:=by
   rw[sub_add_cancel]
   exact div_le_div_of_nonneg_right (charge_sum_lower s x hw hw' hE hE' hm) (by positivity)
 have hl:=log_test_bound (sq_nonneg w) hb hS hR hU hUd hg htest
 have hf:w^2*(S-R)/(1+b*w^2)≤D-U:=by
   rw[div_le_iff₀ (show 0<1+b*w^2 by positivity),mul_comm (D-U)]
   exact hl
 rw[Finset.sum_sub_distrib]
 have he:(∑j∈s,charge (x j) w/(1+w^2/2))=D:=by
   unfold D
   simp only[div_eq_mul_inv,Finset.sum_mul]
 rw[he]
 change U-D≤-(w^2*(S-R)/(1+b*w^2))
 exact (neg_sub D U).symm.le.trans (neg_le_neg hf)
private lemma product_exp (s:Finset ι) (A B:ι→ℝ)
   (h:∀j∈s,0≤A j∧A j≤exp (B j)):
   0≤(∏ j∈s,A j)∧(∏ j∈s,A j)≤exp (∑j∈s,B j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert j s hj ih=>
   have ha:=h j (Finset.mem_insert_self _ _)
   have hs:=ih (fun k hk=>h k (Finset.mem_insert.mpr (Or.inr hk)))
   rw[Finset.prod_insert hj,Finset.sum_insert hj,exp_add]
   exact ⟨mul_nonneg ha.1 hs.1,mul_le_mul ha.2 hs.2 hs.1 (exp_pos _).le⟩
lemma pair_product_le (s:Finset ι) (i:ι→ℝ) {N t θ w E r₀ d b:ℝ}
   (hi:∀j∈s,0< i j) (hN:0<N) (ht:0<t)
   (hw:0≤w) (hw':w≤1) (hθ:θ=t*w)
   (hE:0≤E) (hE':E≤10) (hb:0≤b)
   (hm:(∑j∈s,v (i j*t)*(i j*t)^2)≤E*∑j∈s,v (i j*t))
   (hr:v (N*t)≤r₀) (hd:4*exp (-(N*t))/(1-exp (-(N*t)))^2≤d)
   (htest:(1+w^2/2)*(1+b*min (r₀*w^2) d)≤
     (1+b*w^2)*Q (E*w^2)):
   (∏ j∈s,pairBase (N+i j) t θ/pairBase (i j) t θ)≤
     exp (-(w^2*((∑j∈s,v (i j*t))-∑j∈s,v ((N+i j)*t))/
       (1+b*w^2))):=by
 have hs:=charge_exponent s (fun j=> i j*t) (fun j hj=>mul_pos (hi j hj) ht)
   (mul_pos hN ht) hw hw' hE hE' hb hm hr hd htest
 simp only[add_mul N]
 have hp:=product_exp s (fun j=>pairBase (N+i j) t θ/pairBase (i j) t θ)
   (fun j=>charge (N*t+i j*t) w-charge (i j*t) w/(1+w^2/2))
   (fun j hj=>pair_charge (i j) N (hi j hj) ht hw hθ)
 exact hp.2.trans (Real.exp_le_exp.mpr hs)
lemma modulus_of_product {φ P z S R b X:ℝ} (p:ℕ)
   (hz:0≤z) (hb:0≤b) (hφ:0≤φ) (hsq:φ^2≤P)
   (hP:P≤exp (-(z*(S-R)/(1+b*z))))
   (hX:X^2=(p:ℝ)*(S-R)*z):
   φ^p≤exp (-(X^2/(2+2*b*z))):=by
 refine (pow_le_pow_iff_left₀ (pow_nonneg hφ p) (exp_pos _).le
   (by norm_num:(2:ℕ)≠0)).mp ?_
 rw[←pow_mul,Nat.mul_comm p 2,pow_mul]
 refine (pow_le_pow_left₀ (sq_nonneg φ) (hsq.trans hP) p).trans ?_
 rw[←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
 have hp:0<1+b*z:=by positivity
 rw[hX,show 2+2*b*z=2*(1+b*z) by ring,
   show ((2:ℕ):ℝ)=2 by norm_num]
 exact le_of_eq (by field_simp<;>ring)
end GW.Sinc
end
section
namespace GW.GeoTail
open Real Finset
lemma weighted_from_squares {M:ℕ} {t E:ℝ} (ht:0<t) (hE:0<E)
   (hm:(∑i∈range M,(((i:ℝ)+1)*t)^2)≤(M:ℝ)*E):
   (∑i∈range M,v (((i:ℝ)+1)*t)*(((i:ℝ)+1)*t)^2)≤
     E*∑i∈range M,v (((i:ℝ)+1)*t):=by
 have hp:0<Real.sqrt E:=Real.sqrt_pos.2 hE
 have he:=Real.sq_sqrt hE.le
 have h:∀x:ℝ,0<x→v x*x^2-E*v x≤v (Real.sqrt E)*(x^2-E):=by
   intro x hx
   rcases le_total x (Real.sqrt E) with hle | hle
   · have hs:x^2-E≤0:=
       sub_nonpos.mpr ((pow_le_pow_left₀ hx.le hle 2).trans_eq he)
     linarith only[mul_le_mul_of_nonpos_right (v_antitone hx hp hle) hs]
   · have hs:0≤x^2-E:=
       sub_nonneg.mpr (he.ge.trans (pow_le_pow_left₀ hp.le hle 2))
     linarith only[mulR (v_antitone hp hx hle) hs]
 apply sub_nonpos.mp
 calc
   _=∑i∈range M,(v (((i:ℝ)+1)*t)*(((i:ℝ)+1)*t)^2 -
         E*v (((i:ℝ)+1)*t)):=by rw[Finset.sum_sub_distrib,Finset.mul_sum]
   _≤∑i∈range M,v (Real.sqrt E)*((((i:ℝ)+1)*t)^2-E):=
     Finset.sum_le_sum (fun i _=>h (((i:ℝ)+1)*t) (by positivity))
   _≤0:=by
     rw[←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
       Finset.card_range,nsmul_eq_mul]
     exact mul_nonpos_of_nonneg_of_nonpos (v_nonneg _) (sub_nonpos.mpr hm)
lemma exp_floor_438:(79:ℝ)≤exp 4.38:=by
 have hl:(2.4:ℝ)≤exp 0.88:=by
   refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=0.88) (by norm_num) 5)
   norm_num[Finset.sum_range_succ,Nat.factorial]
 rw[show (4.38:ℝ)=3.5+0.88 by norm_num,Real.exp_add]
 exact le_trans (by norm_num) (mul_le_mul exp_three_half hl (by norm_num) (exp_pos _).le)
lemma log_tail_35 {T:ℝ} (hT:3.5≤T):
   v T≤0.40∧4*exp (-T)/(1-exp (-T))^2≤0.13:=by
 have he:=exp_three_half.trans (Real.exp_le_exp.mpr hT)
 refine ⟨(v_large hT).trans (by norm_num),?_⟩
 exact (geometric_lt (by linarith only[hT]) (by norm_num) (by norm_num) he
   (by norm_num) (by norm_num)).le
lemma log_tail_438 {T:ℝ} (hT:4.38≤T):
   v T≤0.25∧4*exp (-T)/(1-exp (-T))^2≤0.052:=by
 have he:=exp_floor_438.trans (Real.exp_le_exp.mpr hT)
 constructor
 · refine (v_antitone (by norm_num:(0:ℝ)<4.38)
     (by linarith only[hT]:0<T) hT).trans ?_
   unfold v
   exact (geometric_lt (by norm_num) (by norm_num) (by norm_num) exp_floor_438
     (by norm_num) (by norm_num)).le
 · exact (geometric_lt (by linarith only[hT]) (by norm_num) (by norm_num) he
     (by norm_num) (by norm_num)).le
lemma log_parameters_77 {M:ℕ} {t T:ℝ} (ht:0<t) (hM:8≤M)
   (hMT:(M:ℝ)*t≤T) (hT:3.5≤T) (hT':T≤4.38):
   (∑i∈range M,v (((i:ℝ)+1)*t)*(((i:ℝ)+1)*t)^2)≤
     7.7*(∑i∈range M,v (((i:ℝ)+1)*t))∧
   v T≤0.40∧4*exp (-T)/(1-exp (-T))^2≤0.13:=by
 refine ⟨weighted_from_squares ht (by norm_num) ?_,log_tail_35 hT⟩
 have hsq:=pow_le_pow_left₀ (by positivity:0≤(M:ℝ)*t) (hMT.trans hT') 2
 have hm:(0:ℝ)≤M:=Nat.cast_nonneg M
 linarith only[squares_8 t hM,mulL hsq hm,hm]
lemma log_parameters_10 (M:ℕ) {t T:ℝ} (ht:0<t) (hs:t≤0.65)
   (hT:4.38≤T):
   (∑i∈range M,v (((i:ℝ)+1)*t)*(((i:ℝ)+1)*t)^2)≤
     10*(∑i∈range M,v (((i:ℝ)+1)*t))∧
   v T≤0.25∧4*exp (-T)/(1-exp (-T))^2≤0.052:=by
 refine ⟨le_trans ?_ (weighted_moment ht hs M),log_tail_438 hT⟩
 exact Finset.sum_le_sum (fun _ _=>(mul_comm _ _).le)
lemma log_parameters_14 {M:ℕ} {t T:ℝ} (ht:0<t) (hM:4≤M)
   (hP:(M:ℝ)*t≤1.7) (hT:3.5≤T):
   (∑i∈range M,v (((i:ℝ)+1)*t)*(((i:ℝ)+1)*t)^2)≤
     1.4*(∑i∈range M,v (((i:ℝ)+1)*t))∧
   v T≤0.40∧4*exp (-T)/(1-exp (-T))^2≤0.13:=by
 refine ⟨weighted_from_squares ht (by norm_num) ?_,log_tail_35 hT⟩
 have hsq:=pow_le_pow_left₀ (by positivity:0≤(M:ℝ)*t) hP 2
 have hm:(0:ℝ)≤M:=Nat.cast_nonneg M
 linarith only[squares_4 t hM,mulL hsq hm,hm]
end GW.GeoTail
end
section
namespace GW.Row
open Finset Real GW.Cycle GW.GeoTail GW.Sinc
lemma wave_log {m n:ℕ} (p:ℕ) (hm:0<m) (hn:0<n)
   {t w E r d b:ℝ} (ht:0<t) (hw:0<w) (hw':w≤1)
   (hE:0≤E) (hE':E≤10) (hb:0≤b)
   (hpar:(∑i∈range m,v (((i:ℝ)+1)*t)*(((i:ℝ)+1)*t)^2)≤
     E*(∑i∈range m,v (((i:ℝ)+1)*t))∧
     v ((n:ℝ)*t)≤r∧4*exp (-(n*t))/(1-exp (-(n*t)))^2≤d)
   (htest:(1+w^2/2)*(1+b*min (r*w^2) d)≤(1+b*w^2)*Q (E*w^2)):
   ‖wave (exp (-t)) n m (t*w)‖^p≤
     exp (-((t*sigmaP p m n t*w)^2/(2+2*b*w^2))):=by
 have hp:=pair_product_le (range m) (fun i=>(i:ℝ)+1)
   (fun i _=>by positivity) (Nat.cast_pos.mpr hn) ht hw.le hw' rfl hE hE' hb
   hpar.1 hpar.2.1 hpar.2.2 htest
 apply modulus_of_product p (sq_nonneg w) hb (norm_nonneg _)
   (wave_base_pos m n ht (mul_pos ht hw)).le hp
 rw[mul_pow,mul_pow,sigmaP_sq p hm hn ht.le,mul_left_comm (t^2),
   rowVariance_mul_sq _ _ ht,rowVarScaled,sum_sub_distrib]
 simp only[add_mul (n:ℝ)]
lemma wave_large {m n:ℕ} (p:ℕ) (hm:8≤m) (hmn:m≤n)
   {t w:ℝ} (ht:0<t) (hs:t≤0.65) (hT:3.5≤(n:ℝ)*t)
   (hw:0<w) (hw':w≤1):
   ‖wave (exp (-t)) n m (t*w)‖^p≤
     exp (-((t*sigmaP p m n t*w)^2/(2+2*3.5*w^2))):=by
 have hmp:0<m:=by omega
 have hnp:=hmp.trans_le hmn
 have hw2:w^2≤1:=pow_le_one₀ hw.le hw'
 rcases le_total ((n:ℝ)*t) 4.38 with h | h
 · exact wave_log p hmp hnp ht hw hw' (by norm_num:(0:ℝ)≤7.7) (by norm_num)
     (by norm_num) (log_parameters_77 ht hm
       (mulR (Nat.cast_le.mpr hmn) ht.le) hT h)
     (log_test_77 (sq_nonneg w) hw2)
 exact wave_log p hmp hnp ht hw hw' (by norm_num:(0:ℝ)≤10) le_rfl
   (by norm_num) (log_parameters_10 m ht hs h) (log_test_10 (sq_nonneg w) hw2)
lemma wave_large_thin {m n:ℕ} (p:ℕ) (hm:4≤m) (hmn:m≤n)
   {t w:ℝ} (ht:0<t) (hP:(m:ℝ)*t≤1.7) (hT:3.5≤(n:ℝ)*t)
   (hw:0<w) (hw':w≤1):
   ‖wave (exp (-t)) n m (t*w)‖^p≤
     exp (-((t*sigmaP p m n t*w)^2/(2+2*1.3*w^2))):=by
 have hmp:0<m:=by omega
 exact wave_log p hmp (hmp.trans_le hmn) ht hw hw' (by norm_num:(0:ℝ)≤1.4)
   (by norm_num) (by norm_num) (log_parameters_14 ht hm hP hT)
   (log_test_14 (sq_nonneg w) (pow_le_one₀ hw.le hw'))
end GW.Row
end
section
namespace GW.GeoTail
open Finset
private lemma reciprocal_step {x:ℝ} (hx:0≤x):
   1/(x+1)^2+2/(2*(x+1)+1)≤2/(2*x+1):=by
 field_simp
 <;>nlinarith
lemma reciprocal_squares {L:ℕ} (hL:5≤L):
   (∑n∈range L,(1:ℝ)/((n:ℝ)+1)^2)≤1.64543:=by
 suffices h:(∑n∈range L,(1:ℝ)/((n:ℝ)+1)^2)+
     2/(2*(L:ℝ)+1)≤1.64543 from
   (le_add_of_nonneg_right (by positivity)).trans h
 induction L,hL using Nat.le_induction with
 | base=>norm_num[Finset.sum_range_succ]
 | succ L _ ih=>
   rw[Finset.sum_range_succ,Nat.cast_succ]
   linarith only[ih,reciprocal_step (show 0≤(L:ℝ) by positivity)]
private lemma large_cutoff {t:ℝ} (ht:0<t):
   ∃L:ℕ,5≤L∧400000≤(L:ℝ)*t:=by
 obtain ⟨L,hL⟩:=exists_nat_gt (400000/t+5)
 have hu:(0:ℝ)<400000/t:=by positivity
 have h5:(5:ℝ)≤L:=by linarith
 exact ⟨L,by exact_mod_cast h5,(div_le_iff₀ ht).mp (by linarith)⟩
private lemma exp_next (a x:ℝ):
   Real.exp (-((a+1)*x))=Real.exp (-(a*x))*Real.exp (-x):=by
 rw[show -((a+1)*x)=-(a*x)+-x by ring,Real.exp_add]
lemma finite_h0 {x:ℝ} (hx:0<x) (L:ℕ):
   (∑n∈range L,x*Real.exp (-(((n:ℝ)+1)*x)))=
     h0 x*(1-Real.exp (-((L:ℝ)*x))):=by
 induction L with
 | zero=>simp
 | succ L ih=>
   rw[Finset.sum_range_succ,ih,Nat.cast_succ,exp_next]
   nlinarith only[congrArg (fun z:ℝ=>Real.exp (-((L:ℝ)*x))*z) (h0_step hx)]
lemma finite_v {x:ℝ} (hx:0<x) (L:ℕ):
   (∑n∈range L,x^2*((n:ℝ)+1)*Real.exp (-(((n:ℝ)+1)*x)))=
     v x*(1-(1+(L:ℝ)*(1-Real.exp (-x)))*Real.exp (-((L:ℝ)*x))):=by
 have hv:v x*(1-Real.exp (-x))^2=x^2*Real.exp (-x):=by
   unfold v
   exact div_mul_cancel₀ _ (pow_ne_zero 2 (gap_pos hx).ne')
 induction L with
 | zero=>simp
 | succ L ih=>
   rw[Finset.sum_range_succ,ih,Nat.cast_succ,exp_next]
   nlinarith only[congrArg
     (fun z:ℝ=>((L:ℝ)+1)*Real.exp (-((L:ℝ)*x))*z) hv]
lemma exp_tail_small {u:ℝ} (hu:400000≤u):
   (1+u)*Real.exp (-u)≤0.00001:=by
 have hp:0≤u:=by linarith
 rw[Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
 nlinarith only[hu,mul_nonneg hp (sub_nonneg.mpr hu),Real.quadratic_le_exp_of_nonneg hp]
lemma truncated_factors {x:ℝ} {L:ℕ} (hx:0<x) (hL:400000≤(L:ℝ)*x):
   0.99999≤1-Real.exp (-((L:ℝ)*x))∧
   0.99999≤1-(1+(L:ℝ)*(1-Real.exp (-x)))*Real.exp (-((L:ℝ)*x)):=by
 have he:=(Real.exp_pos (-((L:ℝ)*x))).le
 have hl:0≤(L:ℝ):=by positivity
 have ha:1-Real.exp (-x)≤x:=by linarith only[Real.one_sub_le_exp_neg x]
 have hb:=mulL ha hl
 have hc:=mulR hb he
 have hd:=exp_tail_small hL
 constructor
 · nlinarith only[hd,mul_nonneg (mul_nonneg hl hx.le) he]
 · nlinarith only[hc,hd]
lemma h0_column {n t:ℝ} (hn:0<n) (ht:0<t) (M:ℕ):
   t*(∑i∈range M,(((i:ℝ)+1)*t)*Real.exp (-(n*(((i:ℝ)+1)*t))))≤
     1/n^2:=by
 have hy:=mul_pos hn ht
 rw[le_div_iff₀ (pow_pos hn 2)]
 calc
   _=∑i∈range M,(n*t)^2*((i:ℝ)+1)*Real.exp (-(((i:ℝ)+1)*(n*t))):=by
     rw[Finset.mul_sum,Finset.sum_mul]
     apply Finset.sum_congr rfl
     intro i _
     rw[show n*(((i:ℝ)+1)*t)=((i:ℝ)+1)*(n*t) by ring]
     ring
   _≤v (n*t):=by
     rw[finite_v hy]
     apply mul_le_of_le_one_right (v_nonneg _)
     have hp:=gap_pos hy
     have he:=Real.exp_pos (-((M:ℝ)*(n*t)))
     exact sub_le_self _ (by positivity)
   _≤1:=v_le_one_of_upper (v_upper_all hy)
lemma v_column {n t:ℝ} (hn:0<n) (ht:0<t) (M:ℕ):
   t*(∑i∈range M,(((i:ℝ)+1)*t)^2*n*Real.exp (-(n*(((i:ℝ)+1)*t))))≤
     2*(1/n^2):=by
 have hsum:=sum_G2 hn ht 0 M
 simp only[zero_add] at hsum
 calc
   _=n*(t*(∑i∈range M,(((i:ℝ)+1)*t)^2*
         Real.exp (-(n*(((i:ℝ)+1)*t))))):=by
     simp only[Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro i _
     ring
   _≤n*G2 n t 0:=by
     rw[hsum]
     exact mulL (sub_le_self _ (G2_nonneg hn ht (by positivity))) hn.le
   _≤_:=by
     rw[nG2_zero hn,←mul_div_assoc,mul_one]
     exact div_le_div_of_nonneg_right (h2_upper_all (mul_pos hn ht)) (sq_nonneg n)
private lemma transpose_bound {t c:ℝ} (ht:0<t) (hc:0≤c)
   (M L:ℕ) (hL:5≤L) (f:ℕ→ℝ) (a:ℕ→ℕ→ℝ)
   (hrow:∀i,0.99999*f i≤∑n∈range L,a i n)
   (hcol:∀n,t*(∑i∈range M,a i n)≤c*(1/((n:ℝ)+1)^2)):
   t*(∑i∈range M,f i)≤c*1.6455:=by
 have h:0.99999*(t*(∑i∈range M,f i))≤c*1.64543:=by
   calc
     _=t*(∑i∈range M,0.99999*f i):=by rw[←Finset.mul_sum]; ring
     _≤t*(∑i∈range M,∑n∈range L,a i n):=
       mulL (Finset.sum_le_sum fun i _=>hrow i) ht.le
     _=∑n∈range L,t*(∑i∈range M,a i n):=by
       rw[Finset.sum_comm,Finset.mul_sum]
     _≤∑n∈range L,c*(1/((n:ℝ)+1)^2):=
       Finset.sum_le_sum fun n _=>hcol n
     _≤_:=by
       rw[←Finset.mul_sum]
       exact mulL (reciprocal_squares hL) hc
 linarith only[h,hc]
lemma h0_sum_upper {t:ℝ} (ht:0<t) (M:ℕ):
   t*(∑i∈range M,h0 (((i:ℝ)+1)*t))≤1.6455:=by
 obtain ⟨L,h5,hL⟩:=large_cutoff ht
 have h:=transpose_bound ht (show (0:ℝ)≤1 by norm_num) M L h5
   (fun i=>h0 (((i:ℝ)+1)*t))
   (fun i n=>(((i:ℝ)+1)*t)*Real.exp (-(((n:ℝ)+1)*(((i:ℝ)+1)*t))))
 rw[←one_mul (1.6455:ℝ)]
 apply h
 · intro i
   have hx:t≤((i:ℝ)+1)*t:=by nlinarith only[show 0≤(i:ℝ)*t by positivity]
   have hp:=ht.trans_le hx
   have hc:=hL.trans (mulL hx (by positivity))
   rw[finite_h0 hp,mul_comm (0.99999:ℝ)]
   exact mulL (truncated_factors hp hc).1 (h0_pos hp).le
 · intro n
   rw[one_mul (1/((n:ℝ)+1)^2)]
   exact h0_column (n:=(n:ℝ)+1) (by positivity) ht M
lemma v_sum_upper {t:ℝ} (ht:0<t) (M:ℕ):
   t*(∑i∈range M,v (((i:ℝ)+1)*t))≤3.291:=by
 obtain ⟨L,h5,hL⟩:=large_cutoff ht
 rw[show (3.291:ℝ)=2*1.6455 by norm_num]
 refine transpose_bound ht (show (0:ℝ)≤2 by norm_num) M L h5
   (fun i=>v (((i:ℝ)+1)*t))
   (fun i n=>(((i:ℝ)+1)*t)^2*((n:ℝ)+1)*
     Real.exp (-(((n:ℝ)+1)*(((i:ℝ)+1)*t)))) ?_ ?_
 · intro i
   have hx:t≤((i:ℝ)+1)*t:=by nlinarith only[show 0≤(i:ℝ)*t by positivity]
   have hp:=ht.trans_le hx
   have hc:=hL.trans (mulL hx (by positivity))
   rw[finite_v hp,mul_comm (0.99999:ℝ)]
   exact mulL (truncated_factors hp hc).2 (v_nonneg _)
 · intro n
   exact v_column (n:=(n:ℝ)+1) (by positivity) ht M
lemma h0_div_exp {t z:ℝ} (ht:0<t) (hz:0<z):
   t*(z/(Real.exp (z*t)-1))=h0 (z*t):=by
 have hx:=mul_pos hz ht
 have h1:=sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
 have he:Real.exp (z*t)*Real.exp (-(z*t))=1:=by
   rw[←Real.exp_add,add_neg_cancel,Real.exp_zero]
 unfold h0
 rw[←mul_div_assoc,div_eq_div_iff h1.ne' (gap_pos hx).ne']
 nlinarith only[congrArg (fun u:ℝ=>t*z*u) he]
lemma endpoint_series {t:ℝ} (ht:0<t) (M:ℕ):
   t^2*(∑i∈range M,((i:ℝ)+1)/(Real.exp (((i:ℝ)+1)*t)-1))≤1.6455:=by
 rw[sq,mul_assoc]
 apply le_trans _ (h0_sum_upper ht M)
 apply mulL _ ht.le
 rw[Finset.mul_sum]
 exact Finset.sum_le_sum (fun i _=>(h0_div_exp ht (by positivity)).le)
lemma saddle_endpoint {t C:ℝ} (ht:0<t) {M:ℕ}
   (h:C/2≤∑i∈range M,((i:ℝ)+1)/(Real.exp (((i:ℝ)+1)*t)-1)):
   C*t^2≤3.291:=by
 have hh:=(mulL h (sq_nonneg t)).trans (endpoint_series ht M)
 nlinarith only[hh]
lemma endpoint_of_mean {t p C N I:ℝ} {M:ℕ} (ht:0<t) (hp:0<p)
   (hN:0≤N) (hs:p*C/2≤I)
   (hmean:I=p*(∑i∈range M,
     (((i:ℝ)+1)/(Real.exp (((i:ℝ)+1)*t)-1) -
       (N+((i:ℝ)+1))/(Real.exp ((N+((i:ℝ)+1))*t)-1)))):
   C*t^2≤3.291:=by
 apply saddle_endpoint (M:=M) ht
 apply le_of_mul_le_mul_left _ hp
 rw[←mul_div_assoc]
 refine hs.trans (hmean.le.trans (mulL ?_ hp.le))
 apply Finset.sum_le_sum
 intro i _
 have hz:0<N+((i:ℝ)+1):=by positivity
 exact sub_le_self _ (div_nonneg hz.le
   (sub_nonneg.mpr (Real.one_le_exp (mul_pos hz ht).le)))
lemma endpoint_scale_gt {p t C B:ℝ} (hp:0<p) (ht:0<t)
   (h:C*t^2≤3.291) (hb:3.291*B^2<p^2*C):B<p/t:=by
 rw[lt_div_iff₀ ht]
 have hs:(B*t)^2<p^2:=by
   nlinarith only[mul_lt_mul_of_pos_right hb (pow_pos ht 2),
     mulL h (sq_nonneg p)]
 apply lt_of_not_ge
 intro hle
 exact not_le_of_gt hs (pow_le_pow_left₀ hp.le hle 2)
lemma v_shift_floor {x y:ℝ} (hx:0≤x) (hy:0<y):
   Real.exp (-x)*v y≤v (x+y):=by
 have hxy:=add_pos_of_nonneg_of_pos hx hy
 have hp:=Real.exp_pos (-y)
 have he:Real.exp y*Real.exp (-y)=1:=by
   rw[←Real.exp_add,add_neg_cancel,Real.exp_zero]
 have ha:y*Real.exp (-y)≤1-Real.exp (-y):=by
   nlinarith only[mulR (Real.add_one_le_exp y) hp.le,he]
 have hb:1-Real.exp (-x)≤x:=by linarith only[Real.one_sub_le_exp_neg x]
 have hc:y*(1-Real.exp (-(x+y)))≤(x+y)*(1-Real.exp (-y)):=by
   rw[show -(x+y)=-x+-y by ring,Real.exp_add]
   nlinarith only[mulL ha hx,
     mulL hb (mul_pos hy hp).le]
 have hd:=pow_le_pow_left₀ (mul_pos hy (gap_pos hxy)).le hc 2
 unfold v
 rw[←mul_div_assoc,div_le_div_iff₀ (pow_pos (gap_pos hy) 2) (pow_pos (gap_pos hxy) 2)]
 have hg:=mulL hd (Real.exp_pos (-(x+y))).le
 rw[show -(x+y)=-x+-y by ring,Real.exp_add] at hg ⊢
 nlinarith only[hg]
private def mesh (t:ℝ) (M:ℕ):ℝ:=
 ∑i∈range M,v (((i:ℝ)+1)*t)
private lemma mesh_add {t:ℝ} (ht:0<t) (M K:ℕ):
   mesh t M+Real.exp (-((M:ℝ)*t))*mesh t K≤mesh t (M+K):=by
 unfold mesh
 rw[Finset.sum_range_add,Finset.mul_sum]
 apply add_le_add le_rfl
 apply Finset.sum_le_sum
 intro i _
 rw[Nat.cast_add,show ((M:ℝ)+(i:ℝ)+1)*t=(M:ℝ)*t+((i:ℝ)+1)*t by ring]
 exact v_shift_floor (by positivity) (by positivity)
private lemma mesh_blocks {t:ℝ} (ht:0<t) {M:ℕ} (hM:0<M) (L:ℕ):
   (1-Real.exp (-((L:ℝ)*((M:ℝ)*t))))*mesh t M≤
     (1-Real.exp (-((M:ℝ)*t)))*mesh t (L*M):=by
 have hx:0<(M:ℝ)*t:=by positivity
 induction L with
 | zero=>simp[mesh]
 | succ L ih=>
   rw[Nat.succ_mul,Nat.add_comm (L*M) M,Nat.cast_succ,exp_next]
   have ha:=mulL (mesh_add ht M (L*M)) (gap_pos hx).le
   have hb:=mulL ih (Real.exp_pos (-((M:ℝ)*t))).le
   nlinarith only[ha,hb]
lemma v_sum_scaled {t:ℝ} (ht:0<t) {M:ℕ} (hM:0<M):
   t*(∑i∈range M,v (((i:ℝ)+1)*t))≤
     3.292*(1-Real.exp (-((M:ℝ)*t))):=by
 have hx:0<(M:ℝ)*t:=by positivity
 obtain ⟨L,_,hL⟩:=large_cutoff hx
 have hc:=(truncated_factors hx hL).1
 have hmesh:0≤mesh t M:=Finset.sum_nonneg (fun _ _=>v_nonneg _)
 have hh:=(mulR hc hmesh).trans (mesh_blocks ht hM L)
 have hu:t*mesh t (L*M)≤3.291:=v_sum_upper ht (L*M)
 have hg:=(gap_pos hx).le
 change t*mesh t M≤_
 nlinarith only[mulL hh ht.le,mulL hu hg,hg]
lemma endpoint_mesh_le {C t:ℝ} (h:C*t^2≤3.291) (hc:8≤C):t≤0.65:=by
 nlinarith only[h,mulR hc (sq_nonneg t),sq_nonneg (t-0.65)]
lemma endpoint_mesh_small {C t:ℝ} (h:C*t^2≤3.291) (hc:24≤C):t≤0.41:=by
 nlinarith only[h,mulR hc (sq_nonneg t),sq_nonneg (t-0.41)]
lemma endpoint_table {C p t:ℝ} (ht:0<t) (h:C*t^2≤3.291):
   (7≤p→8≤C→10.91<p/t)∧
   (4≤p→84≤C→20<p/t)∧
   (4≤p→45≤C→14.7<p/t)∧
   (5≤p→24≤C→13.5<p/t)∧
   (6≤p→55≤C→24<p/t)∧
   (6≤p→28≤C→17.5<p/t):=by
 have aux:∀(p₀ C₀ B:ℝ),0<p₀→0≤C₀→3.291*B^2<p₀^2*C₀→
     p₀≤p→C₀≤C→B<p/t:=by
   intro p₀ C₀ B hp₀ hc₀ hb hp hc
   exact endpoint_scale_gt (hp₀.trans_le hp) ht h
     (hb.trans_le (mul_le_mul (pow_le_pow_left₀ hp₀.le hp 2) hc hc₀ (sq_nonneg _)))
 refine ⟨aux 7 8 10.91 ?_ ?_ ?_,aux 4 84 20 ?_ ?_ ?_,aux 4 45 14.7 ?_ ?_ ?_,
   aux 5 24 13.5 ?_ ?_ ?_,aux 6 55 24 ?_ ?_ ?_,aux 6 28 17.5 ?_ ?_ ?_⟩
 all_goals norm_num
end GW.GeoTail
end
section
namespace GW.Cycle
open Real GW.Tilt
private lemma gap_floor {x c:ℝ} (hx:0≤x) (hc:c≤1) (n:ℕ)
   (hn:1≤(1-c)*∑i∈Finset.range n,x^i/(i.factorial:ℝ)):
   c≤1-exp (-x):=by
 have he:=hn.trans (mulL (sum_le_exp_of_nonneg hx n)
   (sub_nonneg.mpr hc))
 have h:=mulR he (exp_pos (-x)).le
 rw[mul_assoc,←exp_add,add_neg_cancel,exp_zero] at h
 linarith only[h]
private lemma gap_mono {x y:ℝ} (hxy:x≤y):1-exp (-x)≤1-exp (-y):=
 sub_le_sub_left (exp_le_exp.mpr (neg_le_neg hxy)) _
lemma large_gap {T:ℝ} (hT:3.5≤T):0.969≤1-exp (-T):=by
 refine le_trans ?_ (gap_mono hT)
 refine gap_floor (by norm_num) (by norm_num) 10 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
private lemma gap_5:(0.993:ℝ)≤1-exp (-5):=by
 refine gap_floor (by norm_num) (by norm_num) 11 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
private lemma gap_4:(0.98:ℝ)≤1-exp (-4):=by
 refine gap_floor (by norm_num) (by norm_num) 8 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
private lemma gap_119:(0.69:ℝ)≤1-exp (-1.19):=by
 refine gap_floor (by norm_num) (by norm_num) 5 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
private lemma gap_2:(0.86:ℝ)≤1-exp (-2):=by
 refine gap_floor (by norm_num) (by norm_num) 6 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
private lemma gap_17:(0.815:ℝ)≤1-exp (-1.7):=by
 refine gap_floor (by norm_num) (by norm_num) 7 ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
lemma large_geom_gap {t:ℝ} {N:ℕ} (ht:0<t) (hT:3.5≤(N:ℝ)*t):
   0.969≤(1-exp (-t))*geom (exp (-t)) N 1:=by
 have h:=large_gap hT
 rw[←mul_neg,exp_nat_mul] at h
 have hg:=geom_eq (exp (-t)) N 1
 rw[pow_one,pow_one,pow_succ] at hg
 rw[hg]
 exact h.trans (sub_le_sub_left (mul_le_of_le_one_right (by positivity)
   (exp_lt_one_iff.mpr (neg_neg_of_pos ht)).le) _)
lemma large_geom_floor {t:ℝ} {N:ℕ} (ht:0<t) (hT:3.5≤(N:ℝ)*t):
   0.969*(1/t+1/2)≤geom (exp (-t)) N 1:=by
 have hq:=exp_lt_one_iff.mpr (neg_neg_of_pos ht)
 have hstep:(1+t/2)*(1-exp (-t))≤t:=by
   have h:=mulR (one_le_meanC ht.le) (sub_nonneg.mpr hq.le)
   rw[meanC_mul ht] at h
   linarith only[h]
 apply le_of_mul_le_mul_left _ ht
 calc
   _=(1+t/2)*0.969:=by field_simp<;>ring
   _≤(1+t/2)*((1-exp (-t))*geom (exp (-t)) N 1):=
     mulL (large_geom_gap ht hT) (by positivity)
   _≤_:=by
     rw[←mul_assoc]
     exact mulR hstep
       (zero_le_one.trans (geom_ge_one (exp_pos _).le N 1))
lemma largeMean_base {M N:ℕ} {p t:ℝ} (hM:0<M) (hp:0≤p)
   (ht:0<t) (hT:3.5≤(N:ℝ)*t):
   0.969*((p/t+p/2)*(1-exp (-((M:ℝ)*t))))≤
     p*intensity (exp (-t)) N M:=by
 have hq:=exp_lt_one_iff.mpr (neg_neg_of_pos ht)
 have hq₀:=(exp_pos (-t)).le
 have hd:0<1-exp (-t)^(N+M):=sub_pos.mpr (pow_lt_one₀ hq₀ hq (by omega))
 have h₀:=sub_nonneg.mpr (pow_le_one₀ hq₀ hq.le (n:=M))
 have hf:1-exp (-t)^M≤fraction (exp (-t)) N M:=by
   rw[fraction,if_neg hq.ne,le_div_iff₀ hd]
   exact mul_le_of_le_one_right h₀ (sub_le_self _ (pow_nonneg hq₀ _))
 rw[←mul_neg,exp_nat_mul,intensity]
 calc
   _=p*((0.969*(1/t+1/2))*(1-exp (-t)^M)):=by ring
   _≤_:=mulL
     (mul_le_mul (large_geom_floor ht hT) hf h₀ (zero_le_one.trans (geom_ge_one hq₀ N 1))) hp
lemma largeMean_simple {M N:ℕ} {p t:ℝ} (hM:0<M) (hp:0≤p)
   (ht:0<t) (hT:3.5≤(N:ℝ)*t):
   0.969*(p/t)*(1-exp (-((M:ℝ)*t)))≤
     p*intensity (exp (-t)) N M:=by
 have hg:0≤1-exp (-((M:ℝ)*t)):=
   sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
 refine le_trans ?_ (largeMean_base hM hp ht hT)
 rw[mul_assoc]
 exact mulL
   (mulR (le_add_of_nonneg_right (by positivity)) hg) (by norm_num)
private lemma meanC_gap {x:ℝ} (hx:0<x):
   (meanC x+x/2)*(1-exp (-x))=x:=by
 rw[add_mul,meanC_mul hx]
 ring
lemma gap_affine {P X L J d:ℝ} (hP:0<P) (hPX:P≤X)
   (hL:0≤L) (hJ:L≤J) (hX:L*X≤(J+d*X)*(1-exp (-X))):
   L*P≤(J+d*P)*(1-exp (-P)):=by
 have hx:=hP.trans_le hPX
 have hcap:L*(meanC X+X/2)≤J+d*X:=by
   apply le_of_mul_le_mul_right _ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx)))
   rw[mul_assoc,meanC_gap hx]
   exact hX
 have hs:=slopeF_mono (show 0<P/2 by positivity) (show 0<X/2 by positivity)
   (div_le_div_of_nonneg_right hPX (by norm_num:(0:ℝ)≤2))
 have hmid:L*(meanC P+P/2)≤J+d*P:=by
   apply le_of_mul_le_mul_right _ hx
   unfold meanC at hcap ⊢
   nlinarith only[mulL hcap hP.le,
     mulL hs (show 0≤L*P*X by positivity),
     mul_nonneg (sub_nonneg.mpr hPX) (sub_nonneg.mpr hJ)]
 have hg:=sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hP)).le
 simpa only[mul_assoc,meanC_gap hP] using mulR hmid hg
lemma largeMean_endpoint {M N:ℕ} {p t b d X L:ℝ} (hM:0<M) (hp:0≤p)
   (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hb:b≤p/t) (hd:d≤p/2) (hbd:0≤b+d) (hJ:b*X≤p*M)
   (hL:0≤L) (hcap:L≤b*X) (hgap:L≤(b+d)*(1-exp (-X))):
   0.969*L≤p*intensity (exp (-t)) N M:=by
 refine le_trans (mulL ?_ (by norm_num:(0:ℝ)≤0.969))
   (largeMean_base hM hp ht hT)
 let P:=(M:ℝ)*t
 have hP:0<P:=by unfold P; positivity
 have hpos:=sub_nonneg.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hP)).le
 change L≤(p/t+p/2)*(1-exp (-P))
 rcases le_total P X with h | h
 · have ha:=gap_affine (J:=b*X) (d:=d) hP h hL hcap
     (by nlinarith only[mulR hgap (hP.le.trans h)])
   have he:(p/t)*P=p*M:=by unfold P; field_simp<;>ring
   have hmul:b*X+d*P≤(p/t+p/2)*P:=by
     rw[add_mul,he]
     exact add_le_add hJ (mulR hd hP.le)
   apply le_of_mul_le_mul_right _ hP
   exact ha.trans ((mulR hmul hpos).trans (le_of_eq (by ring)))
 · exact hgap.trans ((mulL (gap_mono h) hbd).trans
     (mulR (add_le_add hb hd) hpos))
lemma largeMean_floor {M N:ℕ} {p t:ℝ} (hM:0<M) (hp:4≤p)
   (ht:0<t) (hT:3.5≤(N:ℝ)*t) (hJ:56≤p*M)
   (hB:10.9≤p/t) (hsmall:p<7→13.5≤p/t):
   13.85≤p*intensity (exp (-t)) N M:=by
 have hp₀:0≤p:=by linarith only[hp]
 refine le_trans (by norm_num:(13.85:ℝ)≤0.969*14.295) ?_
 rcases lt_or_ge p 7 with h | h
 · exact largeMean_endpoint (X:=4) (d:=2) hM hp₀ ht hT (hsmall h)
     (by linarith only[hp]) (by norm_num) (by linarith only[hJ])
     (by norm_num) (by norm_num) (by linarith only[gap_4])
 · exact largeMean_endpoint (X:=5) (d:=3.5) hM hp₀ ht hT hB
     (by linarith only[h]) (by norm_num) (by linarith only[hJ])
     (by norm_num) (by norm_num) (by linarith only[gap_5])
lemma largeMean_floor_small {M N:ℕ} {p t:ℝ} (hM:0<M) (hp:4≤p)
   (ht:0<t) (hT:3.5≤(N:ℝ)*t) (hJ:20≤p*M)
   (hB:16.72≤p/t):
   12.5≤p*intensity (exp (-t)) N M:=by
 have hp₀:0≤p:=by linarith only[hp]
 refine le_trans (by norm_num:(12.5:ℝ)≤0.969*12.91) ?_
 exact largeMean_endpoint (X:=1.19) (d:=2) hM hp₀ ht hT hB
   (by linarith only[hp]) (by norm_num) (by linarith only[hJ])
   (by norm_num) (by norm_num) (by linarith only[gap_119])
private lemma largeMean_linear_aux {M N:ℕ} {p t c X:ℝ}
   (hM:0<M) (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hP:(M:ℝ)*t≤X) (hc:0≤c) (hc':c≤1)
   (hcap:c*X≤1-exp (-X)):
   0.969*c*(p*M)≤p*intensity (exp (-t)) N M:=by
 have h:=gap_affine (J:=1) (d:=0) (by positivity) hP hc hc'
   (by simpa only[zero_mul,add_zero,one_mul] using hcap)
 simp only[zero_mul,add_zero,one_mul] at h
 refine le_trans ?_ (largeMean_simple hM hp ht hT)
 calc
   _=0.969*(p/t)*(c*((M:ℝ)*t)):=by field_simp<;>ring
   _≤_:=mulL h (by positivity)
lemma largeMean_through_two {M N:ℕ} {p t:ℝ}
   (hM:0<M) (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hP:(M:ℝ)*t≤2):
   0.41*(p*M)≤p*intensity (exp (-t)) N M:=by
 refine le_trans ?_ (largeMean_linear_aux (c:=0.43) hM hp ht hT hP
   (by norm_num) (by norm_num) (by linarith only[gap_2]))
 exact mulR (by norm_num) (by positivity)
lemma largeMean_above_two {M N:ℕ} {p t:ℝ}
   (hM:0<M) (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hP:2≤(M:ℝ)*t):
   0.83*(p/t)≤p*intensity (exp (-t)) N M:=by
 refine le_trans ?_ (largeMean_simple hM hp ht hT)
 have h:=gap_2.trans (gap_mono hP)
 linarith only[mulL h (show 0≤p/t by positivity),
   show 0≤p/t by positivity]
lemma largeMean_scale_small {M N:ℕ} {p t:ℝ}
   (hM:0<M) (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hP:(M:ℝ)*t≤1.7):
   p*M≤1.47^2*(p*intensity (exp (-t)) N M):=by
 have h:=largeMean_linear_aux (c:=0.479) hM hp ht hT hP
   (by norm_num) (by norm_num) (by linarith only[gap_17])
 linarith only[h,show 0≤p*(M:ℝ) by positivity]
private lemma large_geom_inv_aux {t b c:ℝ} {N:ℕ} (ht:0<t)
   (hT:3.5≤(N:ℝ)*t) (hb:t≤b) (hc:0≤c)
   (hcap:(1-0.969*c)*exp b≤1):
   1/geom (exp (-t)) N 1≤c:=by
 have h₀:=mulR hcap (exp_pos (-b)).le
 rw[mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one,one_mul] at h₀
 have hq:=h₀.trans (exp_le_exp.mpr (neg_le_neg hb))
 have hg:0<geom (exp (-t)) N 1:=zero_lt_one.trans_le (geom_ge_one (exp_pos _).le _ _)
 rw[div_le_iff₀ hg]
 apply le_of_mul_le_mul_right _ (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht)))
 linarith only[hq,mulL (large_geom_gap ht hT) hc]
lemma large_geom_inv {t:ℝ} {N:ℕ} (ht:0<t)
   (hT:3.5≤(N:ℝ)*t) (hb:t≤0.65):
   1/geom (exp (-t)) N 1≤0.50:=by
 refine large_geom_inv_aux ht hT hb (by norm_num) ?_
 refine le_trans (mulL
   (Real.exp_bound' (x:=0.65) (n:=6) (by norm_num) (by norm_num) (by norm_num))
   (by norm_num)) ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
lemma large_geom_inv_few {t:ℝ} {N:ℕ} (ht:0<t)
   (hT:3.5≤(N:ℝ)*t) (hb:t≤0.41):
   1/geom (exp (-t)) N 1≤0.35:=by
 refine large_geom_inv_aux ht hT hb (by norm_num) ?_
 refine le_trans (mulL
   (Real.exp_bound' (x:=0.41) (n:=6) (by norm_num) (by norm_num) (by norm_num))
   (by norm_num)) ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
lemma large_geom_inv_small {t:ℝ} {N:ℕ} (ht:0<t)
   (hT:3.5≤(N:ℝ)*t) (hb:t≤0.24):
   1/geom (exp (-t)) N 1≤0.23:=by
 refine large_geom_inv_aux ht hT hb (by norm_num) ?_
 refine le_trans (mulL
   (Real.exp_bound' (x:=0.24) (n:=6) (by norm_num) (by norm_num) (by norm_num))
   (by norm_num)) ?_
 norm_num[Finset.sum_range_succ,Nat.factorial]
end GW.Cycle
end
section
namespace GW.Row
open Finset Real GW.GeoTail GW.Cycle
lemma gamma_upper {m n:ℕ} (p:ℕ) {t:ℝ} (hm:0<m) (hn:0<n) (ht:0<t):
   (t*sigmaP p m n t)^2≤(p:ℝ)*m:=by
 rw[gamma_sq p hm hn ht,rowVarScaled]
 apply mulL _ (Nat.cast_nonneg p)
 calc
   _≤∑_i∈range m,(1:ℝ):=by
     refine sum_le_sum fun i _=>?_
     exact (sub_le_self _ (v_nonneg _)).trans (v_le_one (by positivity))
   _=_:=by simp
lemma gamma_to_mean {m n:ℕ} (p:ℕ) {t:ℝ}
   (hm:0<m) (hn:0<n) (ht:0<t) (hT:3.5≤(n:ℝ)*t):
   t*sigmaP p m n t≤1.85*sqrt ((p:ℝ)*intensity (exp (-t)) n m):=by
 have hγ:0≤t*sigmaP p m n t:=
   mul_nonneg ht.le (sqrt_nonneg _)
 have hμ:=largeMean_simple hm (Nat.cast_nonneg p) ht hT
 have hg:=(gap_pos (show 0<(m:ℝ)*t by positivity)).le
 have hμ₀:0≤(p:ℝ)*intensity (exp (-t)) n m:=
   (mul_nonneg (show 0≤0.969*((p:ℝ)/t) by positivity) hg).trans hμ
 rw[←sq_le_sq₀ hγ (by positivity),mul_pow (1.85:ℝ),Real.sq_sqrt hμ₀,gamma_sq p hm hn ht]
 calc
   _≤(p:ℝ)/t*(t*(∑i∈range m,v (((i:ℝ)+1)*t))):=by
     rw[←mul_assoc,div_mul_cancel₀ _ ht.ne']
     exact mulL
       (sum_le_sum fun i _=>sub_le_self _ (v_nonneg _)) (Nat.cast_nonneg p)
   _≤(p:ℝ)/t*(3.292*(1-exp (-((m:ℝ)*t)))):=
     mulL (v_sum_scaled ht hm) (by positivity)
   _≤_:=by
     linarith only[hμ,mul_nonneg (show 0≤(p:ℝ)/t by positivity) hg]
lemma gamma_to_mean_thin {m n:ℕ} (p:ℕ) {t:ℝ}
   (hm:0<m) (hn:0<n) (ht:0<t) (hT:3.5≤(n:ℝ)*t)
   (hP:(m:ℝ)*t≤1.7):
   t*sigmaP p m n t≤1.47*sqrt ((p:ℝ)*intensity (exp (-t)) n m):=by
 have hγ:0≤t*sigmaP p m n t:=
   mul_nonneg ht.le (sqrt_nonneg _)
 have hμ:=largeMean_scale_small hm (Nat.cast_nonneg p) ht hT hP
 have hμ₀:0≤(p:ℝ)*intensity (exp (-t)) n m:=by
   linarith only[hμ,show 0≤(p:ℝ)*m by positivity]
 rw[←sq_le_sq₀ hγ (by positivity),mul_pow (1.47:ℝ),Real.sq_sqrt hμ₀]
 exact (gamma_upper p hm hn ht).trans hμ
lemma gamma_broad {m n p:ℕ} {t:ℝ}
   (hm:8≤m) (hmn:m≤n) (ht:0<t) (hs:t≤0.65)
   (hT:3.5≤(n:ℝ)*t) (hJ:56≤(p:ℝ)*m) (hB:10.9≤(p:ℝ)/t):
   4.75≤t*sigmaP p m n t:=by
 have hx:=gamma_floor ht hs hm
   (mulR (Nat.cast_le.mpr hmn) ht.le) hT hJ hB
 have hγ:0≤t*sigmaP p m n t:=mul_nonneg ht.le (sqrt_nonneg _)
 rw[←sq_le_sq₀ (by norm_num:(0:ℝ)≤4.75) hγ,
   gamma_sq p (by omega) (by omega) ht]
 exact hx.le
lemma gamma_thin {m n p:ℕ} {t:ℝ}
   (hm:4≤m) (hn:0<n) (ht:0<t) (hT:3.5≤(n:ℝ)*t)
   (hJ:20≤(p:ℝ)*m) (hP:(m:ℝ)*t≤1.7) (hd:(m:ℝ)*t≤1.2∨28≤(p:ℝ)*m):
   3.3≤t*sigmaP p m n t:=by
 have hγ:0≤t*sigmaP p m n t:=mul_nonneg ht.le (sqrt_nonneg _)
 rw[←sq_le_sq₀ (by norm_num:(0:ℝ)≤3.3) hγ,
   gamma_sq p (by omega) hn ht]
 exact (gamma_floor_small hm hn (Nat.cast_nonneg p) ht hT hJ hP hd).le
end GW.Row
end
section
namespace GW.Cycle
open Real
lemma atomTotal_le_pi {q:ℝ} (hq:0≤q) (hq':q≤1) (N d:ℕ):
   atomTotal q N d≤π:=by
 have hd:q^(2*d)≤q^d:=by
   rw[Nat.mul_comm,pow_mul,pow_two]
   exact mul_le_of_le_one_right (pow_nonneg hq _) (pow_le_one₀ hq hq')
 have hg:geom q N (2*d)≤geom q N d:=by
   unfold geom
   exact Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (pow_nonneg hq _) hd i
 have h:=geom_ge_one hq N d
 have hp:=zero_lt_one.trans_le h
 rw[atomTotal,div_le_iff₀ (pow_pos hp 2),pow_two]
 exact mulL (hg.trans (le_mul_of_one_le_right hp.le h)) pi_pos.le
lemma largeMean_2296 {M N:ℕ} {p t:ℝ}
   (hM:0<M) (hp:7≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hJ:56≤p*M) (hP:(M:ℝ)*t≤2):
   22.96≤p*intensity (exp (-t)) N M:=by
 have hm:=largeMean_through_two hM (by linarith only[hp]:0≤p) ht hT hP
 linarith only[hm,hJ]
private lemma large_prefactor_pi {M N:ℕ} {p t C:ℝ}
   (hM:0<M) (hp:0≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t)
   (hP:2≤(M:ℝ)*t) (hC:0≤C) (hnum:π≤C*(0.83*p)) (d:ℕ):
   atomTotal (exp (-t)) N d≤C*t*(p*intensity (exp (-t)) N M):=by
 have hm:=mulR (largeMean_above_two hM hp ht hT hP) ht.le
 rw[mul_assoc,div_mul_cancel₀ _ ht.ne'] at hm
 refine (atomTotal_le_pi (exp_pos _).le (exp_lt_one_iff.mpr (neg_neg_of_pos ht)).le
   N d).trans (hnum.trans ?_)
 rw[mul_assoc C t,mul_comm t]
 exact mulL hm hC
lemma largePrefactor_sharp {M N:ℕ} {p t:ℝ}
   (hp:7≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t) (hP:2≤(M:ℝ)*t):
   ∀d:ℕ,1≤d→d≤M→
     atomTotal (exp (-t)) N d≤0.542*t*(p*intensity (exp (-t)) N M):=by
 intro d hd hdM
 have hM:0<M:=lt_of_lt_of_le (show 0<d from hd) hdM
 exact large_prefactor_pi hM (by linarith only[hp]) ht hT hP (by norm_num)
   (by linarith only[GW.Trig.pi_bounds.2,hp]) d
lemma largePrefactor {M N:ℕ} {p t:ℝ}
   (hp:4≤p) (ht:0<t) (hT:3.5≤(N:ℝ)*t):
   ∀d:ℕ,1≤d→d≤M→
     atomTotal (exp (-t)) N d≤1.04*t*(p*intensity (exp (-t)) N M):=by
 intro d hd hdM
 have hM:0<M:=lt_of_lt_of_le (show 0<d from hd) hdM
 have hp₀:0≤p:=by linarith only[hp]
 rcases le_total ((M:ℝ)*t) 2 with hP | hP
 · have hN:0<N:=by
     by_contra hn
     have hz:N=0:=by omega
     rw[hz,Nat.cast_zero,zero_mul] at hT
     norm_num at hT
   have hπ:π*(17/32)≤1.04*(0.41*4):=by
     linarith only[GW.Trig.pi_bounds.2]
   have hdt:=mulR (show (d:ℝ)≤M from Nat.cast_le.mpr hdM) ht.le
   have hpm:=mulR hp (Nat.cast_nonneg M)
   have hm:=largeMean_through_two hM hp₀ ht hT hP
   calc
     _≤π*(17/32)*((d:ℝ)*t):=atomTotal_large ht hN hd hT
     _≤1.04*(0.41*4)*((M:ℝ)*t):=mul_le_mul hπ hdt (by positivity) (by norm_num)
     _=1.04*t*(0.41*(4*(M:ℝ))):=by ring
     _≤_:=mulL
       ((mulL hpm (by norm_num:(0:ℝ)≤0.41)).trans hm)
       (by positivity)
 · exact large_prefactor_pi hM hp₀ ht hT hP (by norm_num)
     (by linarith only[GW.Trig.pi_bounds.2,hp]) d
end GW.Cycle
end
section
namespace GW.Central
open Real
lemma large_endpoint (k:ℕ) {μ γ x q r b c:ℝ} (hm:x≤μ)
   (hg:γ≤q*Real.sqrt μ) (hx:0<x) (hq:0≤q)
   (hr:0≤r) (hs:x≤r^2) (hb:0≤b)
   (hk:((2*k+1:ℕ):ℝ)≤2*b*x)
   (hc:q*r*x^k*cubicBound 32 (b*x)≤c):
   γ*μ^k*exp (-(b*μ))≤c:=by
 have hμ:=hx.trans_le hm
 have he:∀y:ℝ,0≤y→Real.sqrt y^(2*k+1)=Real.sqrt y*y^k:=by
   intro y hy
   rw[pow_succ,pow_mul,Real.sq_sqrt hy,mul_comm]
 have hcut:((2*k+1:ℕ):ℝ)≤2*b*Real.sqrt x^2:=by
   rwa[Real.sq_sqrt hx.le]
 have hd:=pow_exp_sq_antitone (2*k+1) (Real.sqrt_pos.2 hx)
   (Real.sqrt_le_sqrt hm) hcut
 rw[he μ hμ.le,he x hx.le,Real.sq_sqrt hμ.le,Real.sq_sqrt hx.le] at hd
 have hsr:=Real.sqrt_le_sqrt hs
 rw[Real.sqrt_sq hr] at hsr
 calc
   _≤q*Real.sqrt μ*μ^k*exp (-(b*μ)):=
     mulR (mulR hg (pow_nonneg hμ.le k))
       (exp_pos _).le
   _≤q*Real.sqrt x*x^k*exp (-(b*x)):=by
     simpa only[mul_assoc] using mulL hd hq
   _≤q*r*x^k*cubicBound 32 (b*x):=
     mul_le_mul (mulR (mulL hsr hq)
       (pow_nonneg hx.le k)) (exp_neg_cubic (by norm_num) (mul_nonneg hb hx.le))
       (exp_pos _).le (by positivity)
   _≤c:=hc
def largeBands (γ μ:ℝ):ℝ:=
 γ*(0.2*exp (-(0.22*μ))+0.3*exp (-(0.29*μ))+0.7*exp (-(0.37*μ)))
def largeFar (γ μ:ℝ):ℝ:=γ*(17*π/8)*exp (-(0.5*μ))
private lemma bands_far {μ γ x q r a b c d U V:ℝ} (hm:x≤μ)
   (hg:γ≤q*Real.sqrt μ) (hx:12≤x) (hq:0≤q)
   (hr:0≤r) (hs:x≤r^2)
   (ha:q*r*cubicBound 32 (0.22*x)≤a)
   (hb:q*r*cubicBound 32 (0.29*x)≤b)
   (hc:q*r*cubicBound 32 (0.37*x)≤c)
   (hd:q*r*cubicBound 32 (0.5*x)≤d)
   (hd':0≤d) (hu:0.2*a+0.3*b+0.7*c≤U)
   (hv:17*3.14160/8*d≤V):
   largeBands γ μ≤U∧largeFar γ μ≤V:=by
 have h:∀t u:ℝ,0.22≤t→q*r*cubicBound 32 (t*x)≤u→
     γ*exp (-(t*μ))≤u:=by
   intro t u ht hu'
   have ht':0≤t:=by linarith only[ht]
   have hcut:((2*0+1:ℕ):ℝ)≤2*t*x:=by
     norm_num
     linarith only[ht,mulL hx ht']
   have hl:=large_endpoint 0 hm hg (by linarith only[hx]) hq hr hs ht' hcut
     (c:=u) (by simpa only[pow_zero,mul_one] using hu')
   simpa only[pow_zero,mul_one] using hl
 constructor
 · unfold largeBands
   linarith only[h _ _ le_rfl ha,h _ _ (by norm_num) hb,h _ _ (by norm_num) hc,hu]
 · have hp:0≤17*π/8:=by positivity
   have hπ:17*π/8≤17*3.14160/8:=by
     linarith only[GW.Trig.pi_bounds.2]
   unfold largeFar
   linarith only[mulL (h _ _ (by norm_num) hd) hp,
     mulR hπ hd',hv]
lemma large_broad_parts {μ γ:ℝ} (hm:13.85≤μ) (hg:γ≤1.85*Real.sqrt μ):
   largeBands γ μ≤0.134∧largeFar γ μ≤0.046:=by
 refine bands_far (r:=3.722) (a:=0.328) (b:=0.125) (c:=0.0415)
   (d:=0.00685) hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma large_thin_parts {μ γ:ℝ} (hm:12.5≤μ) (hg:γ≤1.47*Real.sqrt μ):
   largeBands γ μ≤0.145∧largeFar γ μ≤0.068:=by
 refine bands_far (r:=3.536) (a:=0.334) (b:=0.1395) (c:=0.0515)
   (d:=0.01015) hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals norm_num[cubicBound]
private lemma rare_at {μ γ x q r b A C:ℝ} (hm:x≤μ)
   (hg:γ≤q*Real.sqrt μ) (hx:0<x) (hq:0≤q)
   (hr:0≤r) (hs:x≤r^2) (hb:0≤b) (hk:3≤2*b*x)
   (ha:0≤A) (hc:A*(q*r*x*cubicBound 32 (b*x))≤C):
   A*γ*μ*exp (-(b*μ))≤C:=by
 have h:=large_endpoint 1 hm hg hx hq hr hs hb (by norm_num; exact hk)
   (le_refl _)
 rw[pow_one,pow_one] at h
 simpa only[mul_assoc] using (mulL h ha).trans hc
lemma large_rare_high {μ γ:ℝ} (hm:13.85≤μ) (hg:γ≤1.85*Real.sqrt μ):
   2*0.542*γ*μ*exp (-(0.5*μ))≤0.104:=by
 refine rare_at (r:=3.722) hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma large_rare_low {μ γ:ℝ} (hm:22.96≤μ) (hg:γ≤1.85*Real.sqrt μ):
   2*1.04*γ*μ*exp (-(0.5*μ))≤0.104:=by
 refine rare_at (r:=4.8) hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma large_rare_few {μ γ:ℝ} (hm:13.85≤μ) (hg:γ≤1.85*Real.sqrt μ):
   (1.04/0.35)*γ*μ*exp (-(0.65*μ))≤0.104:=by
 refine rare_at (r:=3.722) hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma large_rare_thin {μ γ:ℝ} (hm:12.5≤μ) (hg:γ≤1.47*Real.sqrt μ):
   (1.04/0.23)*γ*μ*exp (-(0.77*μ))≤0.021:=by
 refine rare_at (r:=3.536) hm hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 all_goals norm_num[cubicBound]
lemma large_broad_total {μ γ F:ℝ} (hm:13.85≤μ) (hg:γ≤1.85*Real.sqrt μ)
   (hF:F≤2*0.542*γ*μ*exp (-(0.5*μ))∨
     (22.96≤μ∧F≤2*1.04*γ*μ*exp (-(0.5*μ)))∨
     F≤(1.04/0.35)*γ*μ*exp (-(0.65*μ))):
   largeBands γ μ+largeFar γ μ+F≤0.284:=by
 have hf:F≤0.104:=by
   rcases hF with h | ⟨h',h⟩ | h
   · exact h.trans (large_rare_high hm hg)
   · exact h.trans (large_rare_low h' hg)
   · exact h.trans (large_rare_few hm hg)
 obtain ⟨h₁,h₂⟩:=large_broad_parts hm hg
 linarith only[h₁,h₂,hf]
lemma large_thin_total {μ γ:ℝ} (hm:12.5≤μ) (hg:γ≤1.47*Real.sqrt μ):
   largeBands γ μ+largeFar γ μ+(1.04/0.23)*γ*μ*exp (-(0.77*μ))≤0.234:=by
 obtain ⟨h₁,h₂⟩:=large_thin_parts hm hg
 linarith only[h₁,h₂,large_rare_thin hm hg]
end GW.Central
end
section
namespace GW.Cycle
open Real Set GW.Central
lemma large_tail_raw {m n p:ℕ} {t w C r:ℝ} (hm:0<m) (hn:0<n)
   (hp:2≤p) (ht:0<t) (hs:t≤0.65) (hT:3.5≤(n:ℝ)*t)
   (hr:0≤r) (hw:0<w) (hw':w≤1) (hwi:1/geom (exp (-t)) n 1≤w)
   (hK:∀d:ℕ,1≤d→d≤m→
     atomTotal (exp (-t)) n d≤C*t*((p:ℝ)*intensity (exp (-t)) n m))
   (F f:ℝ→ℝ) (hd:∀x,HasDerivAt F (f x) x)
   (hbound:∀x,|f x|≤‖wave (exp (-t)) n m x‖^p):
   let γ:=t*r
   let μ:=(p:ℝ)*intensity (exp (-t)) n m
   r*|F π-F t|≤largeBands γ μ+largeFar γ μ+
     (C/w)*γ*μ*exp (-((1-w)*μ)):=by
 let q:=exp (-t)
 let μ:=(p:ℝ)*intensity q n m
 have hq:0≤q:=(exp_pos _).le
 have hq':q≤1:=exp_le_one_iff.mpr (by linarith)
 have hg:0<geom q n 1:=zero_lt_one.trans_le (geom_ge_one hq _ _)
 have hv {v:ℝ} (h:0.50≤v):1≤v*geom q n 1:=
   (div_le_iff₀ hg).mp ((large_geom_inv ht hT hs).trans h)
 have hπ:2.2*t≤π:=by linarith only[hs,Trig.pi_bounds.1]
 have h₁:=short_arc_cost q 0.78 n m p hq hq' hm (hv (by norm_num)) (by norm_num)
   t (1.2*t) (by linarith) F f (fun x _=>hd x) (fun x _=>hbound x)
   (fun x hx=>(atom_large_table hn ht hs hT (by linarith only[hx.2,hπ,ht])).1 hx.1)
 have h₂:=short_arc_cost q 0.71 n m p hq hq' hm (hv (by norm_num)) (by norm_num)
   (1.2*t) (1.5*t) (by linarith) F f (fun x _=>hd x) (fun x _=>hbound x)
   (fun x hx=>(atom_large_table hn ht hs hT (by linarith only[hx.2,hπ,ht])).2.1 hx.1)
 have h₃:=short_arc_cost q 0.63 n m p hq hq' hm (hv (by norm_num)) (by norm_num)
   (1.5*t) (2.2*t) (by linarith) F f (fun x _=>hd x) (fun x _=>hbound x)
   (fun x hx=>(atom_large_table hn ht hs hT (hx.2.trans hπ)).2.2.1 hx.1)
 have h₄:=long_arc_cost q 0.50 w n m p hq hq' hm hp (by norm_num) (hv le_rfl)
   (by norm_num) hw ((div_le_iff₀ hg).mp hwi) hw' (2.2*t) π (by positivity) hπ le_rfl
   F f (fun x _=>hd x) (fun x _=>hbound x)
   (fun x hx=>(atom_large_table hn ht hs hT hx.2).2.2.2 hx.1)
   _ _ (atomTotal_large ht hn (by decide:0<1) hT) hK
 have hsum {a b c u v:ℝ} (h:|b-a|≤u) (k:|c-b|≤v):|c-a|≤u+v:=by
   rw[abs_le] at*
   constructor<;>linarith only[h.1,h.2,k.1,k.2]
 refine (mulL (hsum (hsum (hsum h₁ h₂) h₃) h₄) hr).trans ?_
 apply le_of_eq
 dsimp only[largeBands,largeFar,decay,q]
 rw[show (1-0.78:ℝ)=0.22 by norm_num,show (1-0.71:ℝ)=0.29 by norm_num,
   show (1-0.63:ℝ)=0.37 by norm_num,show (1-0.50:ℝ)=0.5 by norm_num]
 simp only[Nat.cast_one,neg_mul]
 ring
lemma large_tail {m n p:ℕ} {t r:ℝ} (hm:0<m) (hn:0<n)
   (hp:4≤p) (ht:0<t) (hs:t≤0.65) (hT:3.5≤(n:ℝ)*t)
   (hr:0≤r) (hJ:56≤(p:ℝ)*m)
   (hs':(p:ℝ)<7→t≤0.41)
   (hμ:13.85≤(p:ℝ)*intensity (exp (-t)) n m)
   (hγ:t*r≤1.85*sqrt ((p:ℝ)*intensity (exp (-t)) n m))
   (F f:ℝ→ℝ) (hd:∀x,HasDerivAt F (f x) x)
   (hbound:∀x,|f x|≤‖wave (exp (-t)) n m x‖^p):
   r*|F π-F t|≤0.284:=by
 have hp':(4:ℝ)≤p:=by exact_mod_cast hp
 have h (w C r:ℝ):=@large_tail_raw m n p t w C r
 rcases lt_or_ge (p:ℝ) 7 with h7 | h7
 · have he:=h 0.35 1.04 r hm hn (by omega) ht hs hT hr (by norm_num) (by norm_num)
     (large_geom_inv_few ht hT (hs' h7)) (largePrefactor hp' ht hT) F f hd hbound
   dsimp only at he
   rw[show (1-0.35:ℝ)=0.65 by norm_num] at he
   exact he.trans (large_broad_total hμ hγ (Or.inr (Or.inr le_rfl)))
 rcases le_total ((m:ℝ)*t) 2 with hP | hP
 · have he:=h 0.5 1.04 r hm hn (by omega) ht hs hT hr (by norm_num) (by norm_num)
     ((large_geom_inv ht hT hs).trans (by norm_num:(0.50:ℝ)≤0.5))
     (largePrefactor hp' ht hT) F f hd hbound
   dsimp only at he
   rw[show (1-0.5:ℝ)=0.5 by norm_num,show (1.04/0.5:ℝ)=2*1.04 by norm_num] at he
   exact he.trans (large_broad_total hμ hγ (Or.inr (Or.inl
     ⟨largeMean_2296 hm h7 ht hT hJ hP,le_rfl⟩)))
 have he:=h 0.5 0.542 r hm hn (by omega) ht hs hT hr (by norm_num) (by norm_num)
   ((large_geom_inv ht hT hs).trans (by norm_num:(0.50:ℝ)≤0.5))
   (largePrefactor_sharp h7 ht hT hP) F f hd hbound
 dsimp only at he
 rw[show (1-0.5:ℝ)=0.5 by norm_num,show (0.542/0.5:ℝ)=2*0.542 by norm_num] at he
 exact he.trans (large_broad_total hμ hγ (Or.inl le_rfl))
lemma large_tail_thin {m n p:ℕ} {t r:ℝ} (hm:0<m) (hn:0<n)
   (hp:4≤p) (ht:0<t) (hs:t≤0.24) (hT:3.5≤(n:ℝ)*t)
   (hr:0≤r) (hμ:12.5≤(p:ℝ)*intensity (exp (-t)) n m)
   (hγ:t*r≤1.47*sqrt ((p:ℝ)*intensity (exp (-t)) n m))
   (F f:ℝ→ℝ) (hd:∀x,HasDerivAt F (f x) x)
   (hbound:∀x,|f x|≤‖wave (exp (-t)) n m x‖^p):
   r*|F π-F t|≤0.234:=by
 have hp':(4:ℝ)≤p:=by exact_mod_cast hp
 have he:=large_tail_raw (p:=p) hm hn (by omega) ht (by linarith) hT hr
   (by norm_num:(0:ℝ)<0.23) (by norm_num) (large_geom_inv_small ht hT hs)
   (largePrefactor hp' ht hT) F f hd hbound
 dsimp only at he
 rw[show (1-0.23:ℝ)=0.77 by norm_num] at he
 exact he.trans (large_thin_total hμ hγ)
end GW.Cycle
end
section
namespace GW.Central
open Real Set
private lemma cost_mono {F f:ℝ→ℝ} {a b:ℝ}
   (hF:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hf:∀x∈Icc a b,0≤f x):MonotoneOn F (Icc a b):=
 monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
   (fun x hx=>(hF x hx).continuousAt.continuousWithinAt)
   (fun x hx=>(hF x (interior_subset hx)).hasDerivWithinAt)
   (fun x hx=>hf x (interior_subset hx))
private lemma cost_compare {F f P g:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
   (hF:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hP:∀x∈Icc a b,HasDerivAt P (g x) x)
   (hf:∀x∈Icc a b,f x≤g x):F b-F a≤P b-P a:=by
 have hm:MonotoneOn (fun x=>P x-F x) (Icc a b):=
   cost_mono (f:=fun x=>g x-f x) (fun x hx=>(hP x hx).sub (hF x hx))
     (fun x hx=>sub_nonneg.mpr (hf x hx))
 have h:=hm (show a∈Icc a b from ⟨le_rfl,hab⟩)
   (show b∈Icc a b from ⟨hab,le_rfl⟩) hab
 linarith only[h]
private lemma abs_cost_compare {F f P g:ℝ→ℝ} {a b:ℝ} (hab:a≤b)
   (hF:∀x∈Icc a b,HasDerivAt F (f x) x)
   (hP:∀x∈Icc a b,HasDerivAt P (g x) x)
   (hf:∀x∈Icc a b,|f x|≤g x):|F b-F a|≤P b-P a:=by
 apply abs_le.mpr
 constructor
 · have h:=cost_compare (F:=fun x=>-F x) (f:=fun x=>-f x) hab
     (fun x hx=>(hF x hx).neg) hP
     (fun x hx=>(neg_le_abs (f x)).trans (hf x hx))
   linarith only[h]
 · exact cost_compare hab hF hP (fun x hx=>(le_abs_self _).trans (hf x hx))
private lemma exp_quadratic (x:ℝ) (hx:0≤x):
   1+x+x^2/2≤exp x:=by
 have h:(fun t:ℝ=>t+t^2/2) x-(fun t:ℝ=>t+t^2/2) 0≤
     exp x-exp 0:=by
   apply cost_compare (F:=fun t=>t+t^2/2) (P:=exp)
     (f:=fun t=>1+t) (g:=exp) hx
   · intro t _
     convert! (hasDerivAt_id' t).add ((hasDerivAt_pow 2 t).div_const 2) using 1
     norm_num
     <;>ring
   · exact fun t _=>hasDerivAt_exp t
   · intro t _
     rw[add_comm]
     exact add_one_le_exp t
 rw[exp_zero] at h
 linarith only[h]
private lemma exp_lower32 (x y:ℝ) (hx:0≤x)
   (hy:y≤(1+x/32+(x/32)^2/2)^32):y≤exp x:=by
 have h:=pow_le_pow_left₀ (by positivity) (exp_quadratic (x/32) (by positivity)) 32
 rw[←exp_nat_mul,show ((32:ℕ):ℝ)*(x/32)=x by norm_num; ring] at h
 exact hy.trans h
private lemma exp_tail32 (x y:ℝ) (hx:0≤x) (hy:0<y)
   (ht:1/y≤(1+x/32+(x/32)^2/2)^32):
   exp (-x)≤y:=by
 rw[exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
 rw[mul_comm]
 exact (div_le_iff₀ hy).mp (exp_lower32 x (1/y) hx ht)
private def gap (x:ℝ):=(1-0.21*x)*exp x-2*x
private def slope (x:ℝ):=(0.79-0.21*x)*exp x-2
private lemma gap_deriv (x:ℝ):HasDerivAt gap (slope x) x:=by
 have h:=hasDerivAt_id' x
 have ha:=(hasDerivAt_const x (1:ℝ)).sub (h.const_mul 0.21)
 unfold gap slope
 convert! (ha.mul (hasDerivAt_exp x)).sub (h.const_mul 2) using 1
 norm_num
 <;>ring
private lemma slope_mono:MonotoneOn slope (Icc 1 (8/3)):=by
 apply cost_mono (f:=fun x=>(0.58-0.21*x)*exp x)
 · intro x _
   have ha:=(hasDerivAt_const x (0.79:ℝ)).sub ((hasDerivAt_id' x).const_mul 0.21)
   unfold slope
   convert! (ha.mul (hasDerivAt_exp x)).sub (hasDerivAt_const x (2:ℝ)) using 1
   norm_num
   <;>ring
 · intro x hx
   exact mul_nonneg (by linarith only[hx.2]) (exp_pos _).le
private lemma gap_nonneg (u:ℝ) (hu:1≤u) (hu':u≤8/3):0≤gap u:=by
 have he:(4.47:ℝ)≤exp (3/2):=exp_lower32 _ _ (by norm_num) (by norm_num)
 let m:=slope (3/2)
 have hm:0≤m:=by unfold m slope; linarith only[he]
 have ht:0≤gap (3/2)-m/2:=by unfold gap m slope; linarith only[he]
 have hmul:0≤m*(u-1):=mul_nonneg hm (sub_nonneg.mpr hu)
 have hmid:(3/2:ℝ)∈Icc (1:ℝ) (8/3):=by constructor<;>norm_num
 have hline (x:ℝ):HasDerivAt (fun t=>m*t) m x:=by
   simpa only[mul_one] using (hasDerivAt_id' x).const_mul m
 rcases le_total u (3/2) with hlu | hru
 · have h:=cost_compare (F:=gap) (f:=slope) (P:=fun t=>m*t) (g:=fun _=>m)
     hlu (fun t _=>gap_deriv t) (fun t _=>hline t)
     (fun t h=>slope_mono ⟨hu.trans h.1,h.2.trans hmid.2⟩ hmid h.2)
   linarith only[ht,hmul,h]
 · have h:=cost_compare (F:=fun t=>m*t) (f:=fun _=>m) (P:=gap) (g:=slope)
     hru (fun t _=>hline t) (fun t _=>gap_deriv t)
     (fun t h=>slope_mono hmid ⟨hmid.1.trans h.1,h.2.trans hu'⟩ h.1)
   linarith only[ht,hmul,h]
lemma exp_rational (u:ℝ) (hu:1≤u) (hu':u≤8/3):
   exp (-u)≤1/(2*u)-0.105:=by
 have h:=gap_nonneg u hu hu'
 unfold gap at h
 have hu0:0<u:=by linarith only[hu]
 have hcancel:2*u*(1/(2*u))=1:=by field_simp
 rw[exp_neg,←one_div,div_le_iff₀ (exp_pos _)]
 apply le_of_mul_le_mul_left _ (show 0<2*u by positivity)
 rw[←mul_assoc,mul_sub,hcancel]
 linarith only[h]
private lemma exponent_mono (c x y:ℝ) (hc:0≤c) (hx:0≤x) (hxy:x≤y):
   x^2/(2+c*x^2)≤y^2/(2+c*y^2):=by
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 linarith only[pow_le_pow_left₀ hx hxy 2]
private def firstPrim (c x:ℝ):=-x⁻¹+(c/2-0.105)*x
private lemma first_deriv (c x:ℝ) (hx:0<x):
   HasDerivAt (firstPrim c) ((x^2)⁻¹+(c/2-0.105)) x:=by
 unfold firstPrim
 convert! (hasDerivAt_inv hx.ne').neg.add
   ((hasDerivAt_id' x).const_mul (c/2-0.105)) using 1
 ring
lemma arc_first (F f:ℝ→ℝ) (G c:ℝ) (hG:7/4≤G) (hc:0≤c)
   (hlo:1≤(7/4:ℝ)^2/(2+c*(7/4)^2))
   (hhi:G^2/(2+c*G^2)≤8/3)
   (hF:∀x∈Icc (7/4) G,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) G,|f x|≤exp (-(x^2/(2+c*x^2)))):
   |F G-F (7/4)|≤4/7-1/G+(c/2-0.105)*(G-7/4):=by
 have h:|F G-F (7/4)|≤firstPrim c G-firstPrim c (7/4):=by
   apply abs_cost_compare (g:=fun x=>(x^2)⁻¹+(c/2-0.105)) hG hF
   · intro x hx
     exact first_deriv c x (by linarith only[hx.1])
   · intro x hx
     have hx0:0<x:=by linarith only[hx.1]
     have h1:=hlo.trans (exponent_mono c (7/4) x hc (by norm_num) hx.1)
     have h2:=(exponent_mono c x G hc hx0.le hx.2).trans hhi
     refine (hf x hx).trans ((exp_rational _ h1 h2).trans_eq ?_)
     field_simp
     <;>ring
 refine h.trans_eq ?_
 unfold firstPrim
 norm_num
 <;>ring
private def tailPrim (G b x:ℝ):=
 -((1+b)/G)*exp (-(x^2/(2+2*b)))
private lemma tail_deriv (G b x:ℝ) (hG:0<G) (hb:0≤b):
   HasDerivAt (tailPrim G b) (x/G*exp (-(x^2/(2+2*b)))) x:=by
 have h:=((hasDerivAt_pow 2 x).div_const (2+2*b)).neg.exp
 unfold tailPrim
 convert! h.const_mul (-((1+b)/G)) using 1
 norm_num
 <;>field_simp
 <;>ring
lemma arc_second (F f:ℝ→ℝ) (G b γ:ℝ) (hG:0<G) (hb:0≤b)
   (hγ:G≤γ) (hF:∀x∈Icc G γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc G γ,|f x|≤exp (-(x^2/(2+2*b)))):
   |F γ-F G|≤(1+b)/G*exp (-(G^2/(2+2*b))):=by
 have h:|F γ-F G|≤tailPrim G b γ-tailPrim G b G:=by
   apply abs_cost_compare (g:=fun x=>x/G*exp (-(x^2/(2+2*b)))) hγ hF
   · exact fun x _=>tail_deriv G b x hG hb
   · intro x hx
     have h1:1≤x/G:=(one_le_div hG).mpr hx.1
     exact (hf x hx).trans (le_mul_of_one_le_left (exp_pos _).le h1)
 have ht:0≤(1+b)/G*exp (-(γ^2/(2+2*b))):=by positivity
 unfold tailPrim at h
 linarith only[h,ht]
lemma arc_cost_split (F f:ℝ→ℝ) (G c b γ:ℝ)
   (hG:7/4≤G) (hc:0≤c) (hb:0≤b) (hγ:G≤γ)
   (hlo:1≤(7/4:ℝ)^2/(2+c*(7/4)^2))
   (hhi:G^2/(2+c*G^2)≤8/3)
   (hF:∀x∈Icc (7/4) γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) G,|f x|≤exp (-(x^2/(2+c*x^2))))
   (ht:∀x∈Icc G γ,|f x|≤exp (-(x^2/(2+2*b)))):
   |F γ-F (7/4)|≤4/7-1/G+(c/2-0.105)*(G-7/4)+
     (1+b)/G*exp (-(G^2/(2+2*b))):=by
 have h1:=arc_first F f G c hG hc hlo hhi
   (fun x hx=>hF x ⟨hx.1,hx.2.trans hγ⟩) hf
 have h2:=arc_second F f G b γ (by linarith only[hG]) hb hγ
   (fun x hx=>hF x ⟨hG.trans hx.1,hx.2⟩) ht
 exact (abs_sub_le (F γ) (F G) (F (7/4))).trans
   ((add_le_add h2 h1).trans_eq (add_comm _ _))
private lemma exp_denom (x a d:ℝ) (ha:0≤a) (had:a≤d):
   exp (-(x^2/(2+a)))≤exp (-(x^2/(2+d))):=by
 have hd:=ha.trans had
 apply exp_le_exp.mpr
 apply neg_le_neg
 rw[div_le_div_iff₀ (by positivity) (by positivity)]
 exact mulL (by linarith only[had]) (sq_nonneg x)
lemma arc_split_bounds (f:ℝ→ℝ) (G c b γ:ℝ)
   (hG:7/4≤G) (hc:0≤c) (hb:0≤b) (hγ:G≤γ)
   (hcb:2*b≤c*G^2)
   (hf:∀x∈Icc (7/4) γ,|f x|≤exp (-(x^2/(2+2*b*(x/γ)^2)))):
   (∀x∈Icc (7/4) G,|f x|≤exp (-(x^2/(2+c*x^2))))∧
   (∀x∈Icc G γ,|f x|≤exp (-(x^2/(2+2*b)))):=by
 have hG0:0<G:=by linarith only[hG]
 have hγ0:=hG0.trans_le hγ
 constructor
 · intro x hx
   refine (hf x ⟨hx.1,hx.2.trans hγ⟩).trans (exp_denom _ _ _ (by positivity) ?_)
   have hcg:=hcb.trans (mulL (pow_le_pow_left₀ hG0.le hγ 2) hc)
   rw[div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos hγ0 2)]
   linarith only[mulR hcg (sq_nonneg x)]
 · intro x hx
   refine (hf x ⟨hG.trans hx.1,hx.2⟩).trans (exp_denom _ _ _ (by positivity) ?_)
   have h1:x/γ≤1:=(div_le_one hγ0).mpr hx.2
   have h2:=pow_le_pow_left₀ (div_nonneg (hG0.le.trans hx.1) hγ0.le) h1 2
   rw[one_pow] at h2
   exact mul_le_of_le_one_right (by positivity) h2
private lemma combined (F f:ℝ→ℝ) (G c b γ E U:ℝ)
   (hG:7/4≤G) (hc:0≤c) (hb:0≤b) (hγ:G≤γ)
   (hlo:1≤(7/4:ℝ)^2/(2+c*(7/4)^2))
   (hhi:G^2/(2+c*G^2)≤8/3)
   (he:exp (-(G^2/(2+2*b)))≤E)
   (hnum:4/7-1/G+(c/2-0.105)*(G-7/4)+(1+b)/G*E≤U)
   (hF:∀x∈Icc (7/4) γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) G,|f x|≤exp (-(x^2/(2+c*x^2))))
   (ht:∀x∈Icc G γ,|f x|≤exp (-(x^2/(2+2*b)))):
   |F γ-F (7/4)|≤U:=by
 have hG0:0<G:=by linarith only[hG]
 refine (arc_cost_split F f G c b γ hG hc hb hγ hlo hhi hF hf ht).trans ?_
 exact le_trans (add_le_add le_rfl (mulL he (by positivity))) hnum
lemma arc_cost_large (F f:ℝ→ℝ) (γ:ℝ) (hγ:4.75≤γ)
   (hF:∀x∈Icc (7/4) γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) (4.75:ℝ),|f x|≤exp (-(x^2/(2+0.311*x^2))))
   (ht:∀x∈Icc 4.75 γ,|f x|≤exp (-(x^2/(2+2*3.5)))):
   |F γ-F (7/4)|≤0.591:=by
 refine combined F f 4.75 0.311 3.5 γ 0.082 0.591 (by norm_num) (by norm_num)
   (by norm_num) hγ (by norm_num) (by norm_num) ?_ (by norm_num) hF hf ht
 exact exp_tail32 _ _ (by norm_num) (by norm_num) (by norm_num)
lemma arc_cost_small (F f:ℝ→ℝ) (γ:ℝ) (hγ:3.3≤γ)
   (hF:∀x∈Icc (7/4) γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) (3.3:ℝ),|f x|≤exp (-(x^2/(2+0.24*x^2))))
   (ht:∀x∈Icc 3.3 γ,|f x|≤exp (-(x^2/(2+2*1.3)))):
   |F γ-F (7/4)|≤0.36:=by
 refine combined F f 3.3 0.24 1.3 γ 0.094 0.36 (by norm_num) (by norm_num)
   (by norm_num) hγ (by norm_num) (by norm_num) ?_ (by norm_num) hF hf ht
 exact exp_tail32 _ _ (by norm_num) (by norm_num) (by norm_num)
lemma arc_cost_large_of_modulus (F f:ℝ→ℝ) (γ:ℝ) (hγ:4.75≤γ)
   (hF:∀x∈Icc (7/4) γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) γ,
     |f x|≤exp (-(x^2/(2+2*3.5*(x/γ)^2)))):
   |F γ-F (7/4)|≤0.591:=by
 obtain ⟨ha,hb⟩:=arc_split_bounds f 4.75 0.311 3.5 γ
   (by norm_num) (by norm_num) (by norm_num) hγ (by norm_num) hf
 exact arc_cost_large F f γ hγ hF ha hb
lemma arc_cost_small_of_modulus (F f:ℝ→ℝ) (γ:ℝ) (hγ:3.3≤γ)
   (hF:∀x∈Icc (7/4) γ,HasDerivAt F (f x) x)
   (hf:∀x∈Icc (7/4) γ,
     |f x|≤exp (-(x^2/(2+2*1.3*(x/γ)^2)))):
   |F γ-F (7/4)|≤0.36:=by
 obtain ⟨ha,hb⟩:=arc_split_bounds f 3.3 0.24 1.3 γ
   (by norm_num) (by norm_num) (by norm_num) hγ (by norm_num) hf
 exact arc_cost_small F f γ hγ hF ha hb
end GW.Central
end
section
namespace GW.Row
open Real Set GW.Cycle GW.GeoTail GW.Central
private lemma standardized_modulus {m n p:ℕ} (i:ℕ) {t b:ℝ}
   (ht:0<t) (hr:0<sigmaP p m n t)
   (hw:∀w:ℝ,0<w→w≤1→
     ‖wave (exp (-t)) n m (t*w)‖^p≤
       exp (-((t*sigmaP p m n t*w)^2/(2+2*b*w^2)))):
   ∀x∈Icc (7/4) (t*sigmaP p m n t),
     |scaledSlope m n p i t x|≤
       exp (-(x^2/(2+2*b*(x/(t*sigmaP p m n t))^2))):=by
 intro x hx
 have hγ:=mul_pos ht hr
 have h:=hw (x/(t*sigmaP p m n t))
   (div_pos (by linarith only[hx.1]) hγ) ((div_le_one hγ).mpr hx.2)
 rw[mul_div_cancel₀ _ hγ.ne',show t*(x/(t*sigmaP p m n t))=
   x/sigmaP p m n t by field_simp] at h
 exact (scaled_abs _ _ _ _ _ _).trans h
private lemma total_left {m n p i:ℕ} {t lo u v:ℝ} (hm:0<m) (hn:0<n)
   (hp:4≤p) (ht:0<t) (hi:i≤p*(m*n))
   (hmean:(p:ℝ)*mean m n (exp (-t))=i)
   (hc:|scaledArc m n p i t (t*sigmaP p m n t)-scaledArc m n p i t (7/4)|≤u)
   (hf:sigmaP p m n t*
     |arc m n p i (exp (-t)) π-arc m n p i (exp (-t)) t|≤v)
   (hl:lo≤0.99-u-v):
   lo≤sigmaP p m n t*(prob (box m n^p) (exp (-t)) i*π):=by
 have hr:=sigmaP_pos (by omega:0<p) hm hn ht.le
 have ha:=scaled_at_mean hm hn hp ht.le hmean
 rw[←scaled_span m n p i t t π hr,scaled_pi hr hi] at hf
 linarith only[ha,hl,(abs_le.mp hc).1,(abs_le.mp hf).1]
lemma broad_left {m n p i:ℕ} {t:ℝ} (hm:8≤m) (hmn:m≤n)
   (hp:4≤p) (ht:0<t) (hT:3.5≤(n:ℝ)*t) (hi:i≤p*(m*n))
   (hmean:(p:ℝ)*mean m n (exp (-t))=i)
   (hJ:56≤(p:ℝ)*m) (hs:t≤0.65) (hB:10.9≤(p:ℝ)/t)
   (hfew:(p:ℝ)<7→t≤0.41∧13.5≤(p:ℝ)/t):
   0.115≤sigmaP p m n t*(prob (box m n^p) (exp (-t)) i*π):=by
 have hm':0<m:=by omega
 have hn:=hm'.trans_le hmn
 have hp':(4:ℝ)≤p:=by exact_mod_cast hp
 have hr:=sigmaP_pos (by omega:0<p) hm' hn ht.le
 have hγ:=gamma_broad hm hmn ht hs hT hJ hB
 have hμ:=largeMean_floor hm' hp' ht hT hJ hB (fun h=>(hfew h).2)
 have hmod:=standardized_modulus i ht hr (b:=3.5)
   (fun _ hw hw'=>wave_large p hm hmn ht hs hT hw hw')
 have hi':=arc_cost_large_of_modulus _ _ _ hγ (fun x _=>scaled_deriv i hr x) hmod
 have ho:=large_tail hm' hn hp ht hs hT hr.le hJ (fun h=>(hfew h).1)
   hμ (gamma_to_mean p hm' hn ht hT) _ _ (arc_deriv m n p i (exp (-t)))
   (arc_bound m n p i (exp (-t)))
 exact total_left hm' hn hp ht hi hmean hi' ho (by norm_num)
lemma thin_left {m n p i:ℕ} {t:ℝ} (hm:4≤m) (hmn:m≤n)
   (hp:4≤p) (ht:0<t) (hT:3.5≤(n:ℝ)*t) (hi:i≤p*(m*n))
   (hmean:(p:ℝ)*mean m n (exp (-t))=i)
   (hJ:20≤(p:ℝ)*m) (hs:t≤0.24) (hB:16.72≤(p:ℝ)/t)
   (hP:(m:ℝ)*t≤1.7) (hd:(m:ℝ)*t≤1.2∨28≤(p:ℝ)*m):
   0.396≤sigmaP p m n t*(prob (box m n^p) (exp (-t)) i*π):=by
 have hm':0<m:=by omega
 have hn:=hm'.trans_le hmn
 have hp':(4:ℝ)≤p:=by exact_mod_cast hp
 have hr:=sigmaP_pos (by omega:0<p) hm' hn ht.le
 have hγ:=gamma_thin hm hn ht hT hJ hP hd
 have hμ:=largeMean_floor_small hm' hp' ht hT hJ hB
 have hmod:=standardized_modulus i ht hr (b:=1.3)
   (fun _ hw hw'=>wave_large_thin p hm hmn ht hP hT hw hw')
 have hi':=arc_cost_small_of_modulus _ _ _ hγ (fun x _=>scaled_deriv i hr x) hmod
 have ho:=large_tail_thin hm' hn hp ht hs hT hr.le hμ (gamma_to_mean_thin p hm' hn ht hT hP)
   _ _ (arc_deriv m n p i (exp (-t))) (arc_bound m n p i (exp (-t)))
 exact total_left hm' hn hp ht hi hmean hi' ho (by norm_num)
end GW.Row
end
section
namespace GW.GeoTail
open Finset
lemma h0_quadratic {x:ℝ} (hx:0<x):
   h0 x≤1-x/2+x^2/12:=by
 have he:(x/2+h0 x)^2=v x+x^2/4:=by
   have hz:=(gap_pos hx).ne'
   unfold h0 v
   field_simp
   <;>ring
 have hs:(x/2+h0 x)^2≤(1+x^2/12)^2:=by
   apply le_of_mul_le_mul_right _ (show 0<1+x^2/12 by positivity)
   rw[he]
   nlinarith only[v_upper_all hx,show 0≤x^6 by positivity]
 by_contra h
 have hl:1+x^2/12<x/2+h0 x:=by linarith only[h]
 have hp:0<1+x^2/12:=by positivity
 exact (not_lt_of_ge hs) (by
   nlinarith only[mul_pos (sub_pos.mpr hl) (add_pos (hp.trans hl) hp)])
private lemma quadratic_sum (t:ℝ) (M:ℕ):
   (∑i∈range M,(1-((i:ℝ)+1)*t/2+(((i:ℝ)+1)*t)^2/12))=
     (M:ℝ)*(1-((M:ℝ)+1)*t/4+((M:ℝ)+1)*(2*(M:ℝ)+1)*t^2/72):=by
 induction M with
 | zero=>simp
 | succ M ih=>
   rw[sum_range_succ,ih,Nat.cast_succ]
   ring
lemma thin_reciprocal {t p B N I:ℝ} {M:ℕ} (ht:0<t) (hp:0<p)
   (hM:0<M) (hN:0≤N) (hs:p*((M:ℝ)*B)/2≤I)
   (hmean:I=p*(∑i∈range M,
     (((i:ℝ)+1)/(Real.exp (((i:ℝ)+1)*t)-1) -
       (N+((i:ℝ)+1))/(Real.exp ((N+((i:ℝ)+1))*t)-1)))):
   B/2≤1/t∧
     B/2+((M:ℝ)+1)/4-((M:ℝ)+1)*(2*(M:ℝ)+1)*t/72≤1/t:=by
 have hlo:(M:ℝ)*B/2≤
     ∑i∈range M,((i:ℝ)+1)/(Real.exp (((i:ℝ)+1)*t)-1):=by
   apply le_of_mul_le_mul_left _ hp
   rw[←mul_div_assoc]
   refine hs.trans (hmean.le.trans (mulL ?_ hp.le))
   apply Finset.sum_le_sum
   intro i _
   have hz:0<N+((i:ℝ)+1):=by positivity
   exact sub_le_self _ (div_nonneg hz.le
     (sub_nonneg.mpr (Real.one_le_exp (mul_pos hz ht).le)))
 have hsum:t*((M:ℝ)*B/2)≤∑i∈range M,h0 (((i:ℝ)+1)*t):=by
   refine (mulL hlo ht.le).trans ?_
   rw[Finset.mul_sum]
   exact Finset.sum_le_sum (fun i _=>(h0_div_exp ht (by positivity)).le)
 have hm:0<(M:ℝ):=by exact_mod_cast hM
 constructor
 · have hu:t*((M:ℝ)*B/2)≤∑_i∈range M,(1:ℝ):=
     hsum.trans (Finset.sum_le_sum (fun i _=>h0_upper (by positivity)))
   simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hu
   rw[le_div_iff₀ ht]
   apply le_of_mul_le_mul_left _ hm
   nlinarith only[hu]
 · have hu:t*((M:ℝ)*B/2)≤
       ∑i∈range M,(1-((i:ℝ)+1)*t/2+(((i:ℝ)+1)*t)^2/12):=
     hsum.trans (Finset.sum_le_sum (fun i _=>h0_quadratic (by positivity)))
   rw[quadratic_sum] at hu
   rw[le_div_iff₀ ht]
   apply le_of_mul_le_mul_left _ hm
   nlinarith only[hu]
private lemma thin_short_side {B m t:ℝ} (ht:0<t) (hb:6≤B)
   (hm:5≤m) (hm':m≤7) (h0':B/2≤1/t)
   (h1':B/2+(m+1)/4-(m+1)*(2*m+1)*t/72≤1/t):
   4.18≤1/t:=by
 have ht3:t≤1/3:=by
   have hr:3≤1/t:=by linarith only[hb,h0']
   linarith only[(le_div_iff₀ ht).mp hr]
 have hm0:0<m:=by linarith only[hm]
 have hmul:=mulL ht3
   (show 0≤(m+1)*(2*m+1) by positivity)
 have hdiff:=mul_nonneg (sub_nonneg.mpr hm)
   (show 0≤41-2*m by linarith only[hm'])
 nlinarith only[h1',hb,hmul,hdiff]
private lemma thin_cases {a c j k:ℕ} (ha:1≤a) (hc:6*a≤c)
   (hj:4≤j) (hjk:j<k) (hkj:k<2*j) (hJ:a*j*k<56):
   (6≤c*(k-j)∧5≤k*a∧k*a≤7∧(a*j*k=20→k*a≤5))∨
   (12≤c*(k-j)∧6*(k*a)≤5*(c*(k-j))∧20<a*j*k):=by
 have hk:5≤k:=by omega
 have hd:1≤k-j:=by omega
 by_cases hu:a=1∧k-j=1
 · obtain ⟨ha1,hd1⟩:=hu
   have hk7:k≤7:=by
     by_contra h
     have hl:=Nat.mul_le_mul (Nat.mul_le_mul ha (show 7≤j by omega))
       (show 8≤k by omega)
     omega
   left
   simp only[ha1,hd1,mul_one,one_mul]
   refine ⟨by omega,hk,hk7,?_⟩
   intro h20
   have hl:=Nat.mul_le_mul hj (le_refl k)
   omega
 have hwide:2≤a*(k-j)∧k≤5*(k-j)∧20<a*j*k:=by
   by_cases hd1:k-j=1
   · have ha2:2≤a:=by omega
     have hk5:k≤5:=by
       by_contra h
       have hl:=Nat.mul_le_mul (Nat.mul_le_mul ha2 (show 5≤j by omega))
         (show 6≤k by omega)
       omega
     have hl:=Nat.mul_le_mul (Nat.mul_le_mul ha2 hj) hk
     exact ⟨Nat.mul_le_mul ha2 hd,by omega,by omega⟩
   · have hd2:2≤k-j:=by omega
     have hk10:k≤10:=by
       by_contra h
       have hl:=Nat.mul_le_mul (Nat.mul_le_mul ha (show 6≤j by omega))
         (show 11≤k by omega)
       omega
     have hl:=Nat.mul_le_mul (Nat.mul_le_mul ha hj) (show 6≤k by omega)
     exact ⟨Nat.mul_le_mul ha hd2,by omega,by omega⟩
 obtain ⟨had,hkd,h20⟩:=hwide
 have hb:6*(a*(k-j))≤c*(k-j):=by
   rw[←Nat.mul_assoc]
   exact Nat.mul_le_mul_right _ hc
 right
 refine ⟨by omega,?_,h20⟩
 calc
   6*(k*a)≤6*((5*(k-j))*a):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hkd)
   _=5*(6*(a*(k-j))):=by ring
   _≤_:=Nat.mul_le_mul_left _ hb
private lemma thin_sizes {a c j k:ℕ} {t:ℝ}
   (ha:1≤a) (hc:6*a≤c) (hj:4≤j) (hjk:j<k) (hkj:k<2*j)
   (hJ:a*j*k<56) (ht:0<t)
   (hlo:((c*(k-j):ℕ):ℝ)/2≤1/t)
   (hhi:((c*(k-j):ℕ):ℝ)/2+(((k*a:ℕ):ℝ)+1)/4 -
     (((k*a:ℕ):ℝ)+1)*(2*((k*a:ℕ):ℝ)+1)*t/72≤1/t):
   4.18≤1/t∧((k*a:ℕ):ℝ)*t≤1.7∧
     (a*j*k=20→((k*a:ℕ):ℝ)*t≤1.2):=by
 rcases thin_cases ha hc hj hjk hkj hJ with ⟨hb,hm,hm',hsmall⟩ | ⟨hb,hm,hlarge⟩
 · have hr:=thin_short_side (B:=((c*(k-j):ℕ):ℝ)) (m:=((k*a:ℕ):ℝ))
     ht (by exact_mod_cast hb) (by exact_mod_cast hm) (by exact_mod_cast hm') hlo hhi
   have ht':=(le_div_iff₀ ht).mp hr
   refine ⟨hr,?_,?_⟩
   · have h7:((k*a:ℕ):ℝ)≤7:=by exact_mod_cast hm'
     linarith only[ht',mulR h7 ht.le]
   · intro h20
     have h5:((k*a:ℕ):ℝ)≤5:=by exact_mod_cast hsmall h20
     linarith only[ht',mulR h5 ht.le]
 · have hb':(12:ℝ)≤((c*(k-j):ℕ):ℝ):=by exact_mod_cast hb
   have hm':6*((k*a:ℕ):ℝ)≤5*((c*(k-j):ℕ):ℝ):=by exact_mod_cast hm
   refine ⟨by linarith only[hlo,hb'],?_,fun h20=>(hlarge.ne h20.symm).elim⟩
   have hr:3*((k*a:ℕ):ℝ)/5≤1/t:=by linarith only[hlo,hm']
   nlinarith only[(le_div_iff₀ ht).mp hr]
lemma thin_endpoint {a c j k i:ℕ} {t:ℝ}
   (ha:1≤a) (hc:6*a≤c) (hj:4≤j) (hjk:j<k) (hkj:k<2*j)
   (hJ:a*j*k<56) (ht:0<t) (hs:a*c*j*(k-j)*k/2< i)
   (hmean:(i:ℝ)=(j:ℝ)*(∑r∈range (k*a),
     (((r:ℝ)+1)/(Real.exp (((r:ℝ)+1)*t)-1) -
       (((k*c:ℕ):ℝ)+((r:ℝ)+1))/
         (Real.exp ((((k*c:ℕ):ℝ)+((r:ℝ)+1))*t)-1)))):
   t≤0.24∧16.72≤(j:ℝ)/t∧((k*a:ℕ):ℝ)*t≤1.7∧
     (a*j*k=20→((k*a:ℕ):ℝ)*t≤1.2):=by
 have hnat:j*((k*a)*(c*(k-j)))≤2*i:=by
   rw[show j*((k*a)*(c*(k-j)))=a*c*j*(k-j)*k by ring]
   omega
 have hreal:(j:ℝ)*(((k*a:ℕ):ℝ)*((c*(k-j):ℕ):ℝ))≤2*(i:ℝ):=by
   exact_mod_cast hnat
 have hshift:(j:ℝ)*(((k*a:ℕ):ℝ)*((c*(k-j):ℕ):ℝ))/2≤(i:ℝ):=by
   linarith only[hreal]
 have hj4:(4:ℝ)≤j:=by exact_mod_cast hj
 have hm:0<k*a:=Nat.mul_pos (by omega) ha
 have hn:0≤((k*c:ℕ):ℝ):=by positivity
 obtain ⟨hlo,hhi⟩:=thin_reciprocal ht (show 0<(j:ℝ) by linarith only[hj4])
   hm hn hshift hmean
 obtain ⟨hr,hp,hp20⟩:=thin_sizes ha hc hj hjk hkj hJ ht hlo hhi
 have ht':=(le_div_iff₀ ht).mp hr
 exact ⟨by linarith only[ht'],(le_div_iff₀ ht).mpr (by linarith only[ht',hj4]),
   hp,hp20⟩
end GW.GeoTail
end
section
namespace GW.GeoTail
open Finset
lemma large_endpoint {a c j k i:ℕ} {t:ℝ}
   (ha:1≤a) (hc:a≤c) (hj:4≤j) (hjk:j<k) (hkj:k<2*j)
   (hcop:Nat.Coprime j k) (hJ:56≤a*j*k) (ht:0<t)
   (hs:a*c*j*(k-j)*k/2< i)
   (hmean:(i:ℝ)=(j:ℝ)*(∑r∈range (k*a),
     (((r:ℝ)+1)/(Real.exp (((r:ℝ)+1)*t)-1) -
       (((k*c:ℕ):ℝ)+((r:ℝ)+1))/
         (Real.exp ((((k*c:ℕ):ℝ)+((r:ℝ)+1))*t)-1)))):
   t≤0.65∧10.9≤(j:ℝ)/t∧
     ((j:ℝ)<7→t≤0.41∧13.5≤(j:ℝ)/t):=by
 have hnat:j*(a*c*k*(k-j))≤2*i:=by
   rw[show j*(a*c*k*(k-j))=a*c*j*(k-j)*k by ring]
   omega
 have hreal:(j:ℝ)*((a*c*k*(k-j):ℕ):ℝ)≤2*(i:ℝ):=by
   exact_mod_cast hnat
 have hshift:(j:ℝ)*((a*c*k*(k-j):ℕ):ℝ)/2≤(i:ℝ):=by
   linarith only[hreal]
 have hp:0<(j:ℝ):=Nat.cast_pos.mpr (by omega)
 have hn:0≤((k*c:ℕ):ℝ):=Nat.cast_nonneg _
 have hcost:=endpoint_of_mean ht hp hn hshift hmean
 obtain ⟨h8,h24,_⟩:=RowSizes.large_C ha hc hj hjk hkj hcop hJ
 have h8':(8:ℝ)≤((a*c*k*(k-j):ℕ):ℝ):=by exact_mod_cast h8
 have hfew (hlt:(j:ℝ)<7):t≤0.41∧13.5≤(j:ℝ)/t:=by
   have hlt':j<7:=by exact_mod_cast hlt
   have h24':(24:ℝ)≤((a*c*k*(k-j):ℕ):ℝ):=by exact_mod_cast h24 hlt'
   have hw:=(RowSizes.large_weighted_C ha hc hj hjk hkj hcop hJ).2 hlt'
   have h600:(600:ℝ)≤(j:ℝ)^2*((a*c*k*(k-j):ℕ):ℝ):=by
     exact_mod_cast hw
   have hb:3.291*(13.5:ℝ)^2<600:=by norm_num
   exact ⟨endpoint_mesh_small hcost h24',(endpoint_scale_gt hp ht hcost (hb.trans_le h600)).le⟩
 refine ⟨endpoint_mesh_le hcost h8',?_,hfew⟩
 rcases lt_or_ge (j:ℝ) 7 with h | h
 · exact le_trans (by norm_num:(10.9:ℝ)≤13.5) (hfew h).2
 · have hb:=(endpoint_table (p:=(j:ℝ)) ht hcost).1 h h8'
   exact le_trans (by norm_num:(10.9:ℝ)≤10.91) hb.le
lemma small_endpoint {a c j k i:ℕ} {t:ℝ}
   (ha:1≤a) (hc:6*a≤c) (hj:4≤j) (hjk:j<k) (hkj:k<2*j)
   (hcop:Nat.Coprime j k) (hJ:a*j*k<56) (ht:0<t)
   (hs:a*c*j*(k-j)*k/2< i)
   (hmean:(i:ℝ)=(j:ℝ)*(∑r∈range (k*a),
     (((r:ℝ)+1)/(Real.exp (((r:ℝ)+1)*t)-1) -
       (((k*c:ℕ):ℝ)+((r:ℝ)+1))/
         (Real.exp ((((k*c:ℕ):ℝ)+((r:ℝ)+1))*t)-1)))):
   20≤(j:ℝ)*((k*a:ℕ):ℝ)∧(j:ℝ)*((k*a:ℕ):ℝ)≤45∧
     t≤0.24∧16.72≤(j:ℝ)/t∧((k*a:ℕ):ℝ)*t≤1.7∧
     (((k*a:ℕ):ℝ)*t≤1.2∨28≤(j:ℝ)*((k*a:ℕ):ℝ)):=by
 obtain ⟨h20,h45,hgap,_⟩:=RowSizes.small ha hj hjk hkj hcop hJ
 have he:=(RowSizes.row_products (a:=a) hj hjk).1
 rw[←he] at h20 h45
 obtain ⟨ht',hb,hp,hp20⟩:=thin_endpoint ha hc hj hjk hkj hJ ht hs hmean
 refine ⟨by exact_mod_cast h20,by exact_mod_cast h45,ht',hb,hp,?_⟩
 rcases hgap with h | h
 · exact Or.inl (hp20 h)
 · rw[←he] at h
   exact Or.inr (by exact_mod_cast h)
end GW.GeoTail
end
section
namespace GW.GeoTail
open Finset Real
def eta (x:ℝ):ℝ:=x/2+h0 x
lemma eta_mul_v {x:ℝ} (hx:0<x):eta x*v x=h2 x/2:=by
 have hz:=(gap_pos hx).ne'
 unfold eta h0 v h2
 field_simp
 <;>ring
lemma eta_deriv {x:ℝ} (hx:0<x):
   HasDerivAt eta ((eta x-v x)/x) x:=by
 have hz:=(gap_pos hx).ne'
 have he:HasDerivAt (fun y:ℝ=>exp (-y)) (exp (-x)*-1) x:=
   (hasDerivAt_id' x).neg.exp
 have hd:=((hasDerivAt_id' x).mul he).div ((hasDerivAt_const x (1:ℝ)).sub he) hz
 unfold eta h0 v
 convert! ((hasDerivAt_id' x).div_const 2).add hd using 1
 simp only[Pi.sub_apply,Pi.mul_apply]
 field_simp
 <;>ring
lemma v_eta_deriv {x:ℝ} (hx:0<x):
   HasDerivAt v (2*v x*(1-eta x)/x) x:=by
 have hz:=(gap_pos hx).ne'
 have he:HasDerivAt (fun y:ℝ=>exp (-y)) (exp (-x)*-1) x:=
   (hasDerivAt_id' x).neg.exp
 have hd:=(((hasDerivAt_id' x).fun_pow 2).mul he).div
   (((hasDerivAt_const x (1:ℝ)).sub he).fun_pow 2) (pow_ne_zero 2 hz)
 unfold eta h0 v
 convert! hd using 1
 norm_num
 <;>field_simp
 <;>ring
lemma eta_sign {x:ℝ} (hx:0<x):
   0≤eta x+v x-2*eta x*v x:=by
 have he:0<eta x:=add_pos (half_pos hx) (h0_pos hx)
 have hv:=v_nonneg x
 have hp:=mul_nonneg he.le hv
 have hu:eta x*v x≤1:=by
   rw[eta_mul_v hx]
   linarith only[h2_upper_all hx]
 have hs:(2*eta x*v x)^2≤(eta x+v x)^2:=by
   nlinarith only[sq_nonneg (eta x-v x),mul_nonneg hp (sub_nonneg.mpr hu)]
 apply sub_nonneg.mpr
 apply le_of_not_gt
 intro h
 have ha:0<2*eta x*v x+(eta x+v x):=by positivity
 nlinarith only[hs,mul_pos (sub_pos.mpr h) ha]
lemma eta_add_v_mono:MonotoneOn (fun x=>eta x+v x) (Set.Ioi 0):=by
 refine GW.Tilt.monoFrom
   (f':=fun x=>(eta x+v x-2*eta x*v x)/x) (convex_Ioi _) ?_ ?_
 · intro x hx
   convert! (eta_deriv hx).add (v_eta_deriv hx) using 1
   ring
 · intro x hx
   exact div_nonneg (eta_sign hx) (le_of_lt hx)
lemma displacement_pair {t z N:ℝ} (ht:0<t) (hz:0<z) (hN:0≤N):
   v (z*t)-v (N*t+z*t)≤
     t*(N/2-(z/(exp (z*t)-1)-(N+z)/(exp ((N+z)*t)-1))):=by
 have hy:0<N+z:=by positivity
 have hxy:=mulR (le_add_of_nonneg_left hN:z≤N+z) ht.le
 have h:=eta_add_v_mono (mul_pos hz ht) (mul_pos hy ht) hxy
 change eta (z*t)+v (z*t)≤eta ((N+z)*t)+v ((N+z)*t) at h
 unfold eta at h
 rw[←h0_div_exp ht hz,←h0_div_exp ht hy] at h
 rw[←add_mul N z t]
 nlinarith only[h]
lemma displacement_sum {t p N I:ℝ} {M:ℕ} (ht:0<t) (hp:0≤p)
   (hN:0≤N)
   (hmean:I=p*(∑i∈range M,
     (((i:ℝ)+1)/(exp (((i:ℝ)+1)*t)-1) -
       (N+((i:ℝ)+1))/(exp ((N+((i:ℝ)+1))*t)-1)))):
   p*(∑i∈range M,(v (((i:ℝ)+1)*t)-v (N*t+((i:ℝ)+1)*t)))≤
     t*(p*(M:ℝ)*N/2-I):=by
 calc
   _≤p*(∑i∈range M,t*(N/2 -
       (((i:ℝ)+1)/(exp (((i:ℝ)+1)*t)-1) -
         (N+((i:ℝ)+1))/(exp ((N+((i:ℝ)+1))*t)-1)))):=by
     apply mulL _ hp
     apply Finset.sum_le_sum
     intro i _
     exact displacement_pair ht (by positivity) hN
   _=_:=by
     rw[←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
       Finset.card_range,nsmul_eq_mul,hmean]
     ring
lemma displacement_of_mean {t p N D I γ:ℝ} {M:ℕ} (ht:0<t) (hp:0≤p)
   (hN:0≤N) (hD:D=p*(M:ℝ)*N)
   (hmean:I=p*(∑i∈range M,
     (((i:ℝ)+1)/(exp (((i:ℝ)+1)*t)-1) -
       (N+((i:ℝ)+1))/(exp ((N+((i:ℝ)+1))*t)-1))))
   (hvar:γ^2=p*(∑i∈range M,
     (v (((i:ℝ)+1)*t)-v (N*t+((i:ℝ)+1)*t)))):
   γ^2≤t*(D/2-I):=by
 rw[hvar,hD]
 exact displacement_sum ht hp hN hmean
lemma geometric_window {t q:ℝ} (ht:0<t) (hq:q=exp (-t)) (L:ℕ):
   1-q^L≤t*(∑j∈range L,q^j):=by
 have hq':0<q:=by rw[hq]; exact exp_pos _
 have hs:1-q≤t:=by rw[hq]; linarith only[one_sub_le_exp_neg t]
 induction L with
 | zero=>simp
 | succ L ih=>
   rw[sum_range_succ,pow_succ]
   nlinarith only[ih,mulL hs (pow_pos hq' L).le]
lemma window_floor {t c q:ℝ} (ht:0<t) (hq:q=exp (-t)) {D i:ℕ}
   (hd:c≤t*((D:ℝ)/2-(i:ℝ))):
   1-exp (-c)≤t*(∑j∈range (D/2+1-i),q^j):=by
 let L:=D/2+1-i
 have hn:D≤2*(L+i):=by unfold L; omega
 have hn':(D:ℝ)≤2*((L:ℝ)+(i:ℝ)):=by exact_mod_cast hn
 have hc:=hd.trans (mulL
   (show (D:ℝ)/2-(i:ℝ)≤(L:ℝ) by linarith only[hn']) ht.le)
 have he:q^L≤exp (-c):=by
   rw[hq,←Real.exp_nat_mul]
   exact Real.exp_le_exp.mpr (by nlinarith only[hc])
 exact (sub_le_sub_left he 1).trans (geometric_window ht hq L)
lemma unimodal_window (a:ℕ→ℕ) {D i:ℕ} (hi:2*i≤D)
   (hm:∀n:ℕ,i≤n→2*n≤D→a i≤a n)
   {q:ℝ} (hq:0≤q):
   ((a i:ℝ)*q^i)*(∑j∈range (D/2+1-i),q^j)≤
     ∑u∈range (D+1),(a u:ℝ)*q^u:=by
 let L:=D/2+1-i
 let w:ℕ→ℝ:=fun u=>(a u:ℝ)*q^u
 have hw:∀u,0≤w u:=by intro u; unfold w; positivity
 calc
   _≤∑j∈range L,w (i+j):=by
     rw[Finset.mul_sum]
     apply Finset.sum_le_sum
     intro j hj
     have hj':j<D/2+1-i:=Finset.mem_range.mp hj
     have ham:(a i:ℝ)≤(a (i+j):ℝ):=
       Nat.cast_le.mpr (hm (i+j) (by omega) (by omega))
     unfold w
     rw[pow_add,mul_assoc]
     exact mulR ham (by positivity)
   _≤(∑u∈range i,w u)+∑j∈range L,w (i+j):=
     le_add_of_nonneg_left (Finset.sum_nonneg fun u _=>hw u)
   _=∑u∈range (i+L),w u:=by rw[Finset.sum_range_add]
   _≤∑u∈range (D+1),w u:=by
     exact Finset.sum_le_sum_of_subset_of_nonneg
       (Finset.range_mono (by unfold L; omega)) (fun u _ _=>hw u)
lemma unimodal_mass_bound (a:ℕ→ℕ) {D i:ℕ} (hi:2*i≤D)
   (hm:∀n:ℕ,i≤n→2*n≤D→a i≤a n)
   {t c q:ℝ} (ht:0<t) (hq:q=exp (-t))
   (hd:c≤t*((D:ℝ)/2-(i:ℝ))):
   (1-exp (-c))*((a i:ℝ)*q^i)≤t*(∑u∈range (D+1),(a u:ℝ)*q^u):=by
 have hq':0<q:=by rw[hq]; exact exp_pos _
 have h:=mulR (window_floor ht hq hd)
   (show 0≤(a i:ℝ)*q^i by positivity)
 exact h.trans (by
   rw[mul_assoc,mul_comm (∑j∈range (D/2+1-i),q^j)]
   exact mulL (unimodal_window a hi hm hq'.le) ht.le)
lemma compare_of_left_mass (L R:ℕ→ℕ) {D i:ℕ} (hi:2*i≤D)
   (hm:∀n:ℕ,i≤n→2*n≤D→R i≤R n)
   {t c q B:ℝ} (ht:0<t) (hq:q=exp (-t))
   (hd:c≤t*((D:ℝ)/2-(i:ℝ))) (hc:0<c)
   (hl:t*(∑u∈range (D+1),(L u:ℝ)*q^u)≤
     B*(1-exp (-c))*((L i:ℝ)*q^i)):
   (R i:ℝ)*(∑u∈range (D+1),(L u:ℝ)*q^u)≤
     B*(L i:ℝ)*(∑u∈range (D+1),(R u:ℝ)*q^u):=by
 have hq':0<q:=by rw[hq]; exact exp_pos _
 have hz:0≤∑u∈range (D+1),(L u:ℝ)*q^u:=
   Finset.sum_nonneg (fun _ _=>by positivity)
 have hw:0≤∑u∈range (D+1),(R u:ℝ)*q^u:=
   Finset.sum_nonneg (fun _ _=>by positivity)
 have hr:=unimodal_mass_bound R hi hm ht hq hd
 apply le_of_mul_le_mul_left _ (mul_pos (gap_pos hc) (pow_pos hq' i))
 nlinarith only[mulR hr hz,mulR hl hw]
end GW.GeoTail
end
section
namespace GW.Row
open Real GW.GeoTail GW.Tilt
lemma local_large {a c j k i D:ℕ} {t:ℝ}
   (ha:1≤a) (hac:a≤c) (hj:4≤j) (hjk:j<k) (hk:k<2*j)
   (hc:Nat.Coprime j k) (hside:56≤a*j*k∨6*a≤c)
   (hD:j*(k*a*(k*c))=D) (hs:a*c*j*(k-j)*k/2< i)
   (hi:2*i≤D) (ht:0<t)
   (hmean:(j:ℝ)*mean (k*a) (k*c) (exp (-t))=i)
   (hT:3.5≤((k*c:ℕ):ℝ)*t):
   let L:=box (k*a) (k*c)^j
   let B:=allowance a j k (((k*c:ℕ):ℝ)*t)
   ∃x:ℝ,x≤t*((D:ℝ)/2-i)∧0<x∧
     t*point (exp (-t)) L≤B*(1-exp (-x))*((L.coeff i:ℝ)*exp (-t)^i):=by
 have hj':0<j:=by omega
 have hk':0<k:=by omega
 have hca:0<c:=by omega
 have hm:=Nat.mul_pos hk' (show 0<a from ha)
 have hn:=Nat.mul_pos hk' hca
 have hmn:=Nat.mul_le_mul_left k hac
 have hr:=sigmaP_pos hj' hm hn ht.le
 have hL:0<point (exp (-t)) (box (k*a) (k*c)^j):=by
   rw[map_pow,box_eval]; exact pow_pos (grid_pos (exp_pos _) _ _) _
 have hi':i≤j*(k*a*(k*c)):=by omega
 have hhe:=hmean.symm
 rw[grid_mean_formula _ _ ht] at hhe
 have hd:(D:ℝ)=(j:ℝ)*((k*a:ℕ):ℝ)*((k*c:ℕ):ℝ):=by
   rw[←hD]; push_cast; ring
 have hγ:=gamma_sq j hm hn ht
 have hδ:=displacement_of_mean ht (Nat.cast_nonneg j) (Nat.cast_nonneg (k*c)) hd hhe hγ
 have hu:=gamma_upper j hm hn ht
 dsimp only
 rcases lt_or_ge (a*j*k) 56 with hJ | hJ
 · have hw:=hside.resolve_left hJ.not_ge
   obtain ⟨h20,h45,h₁,h₂,h₃,h₄⟩:=small_endpoint ha hw hj hjk hk hc hJ ht hs hhe
   have h4:4≤k*a:=(show 4≤4*1 by decide).trans (Nat.mul_le_mul (by omega) ha)
   have ha4:4≤j*a:=(show 4≤4*1 by decide).trans (Nat.mul_le_mul hj ha)
   have hx:=gamma_thin h4 hn ht hT h20 h₃ h₄
   have hl:=thin_left h4 hmn hj ht hT hi' hmean h20 h₁ h₂ h₃ h₄
   have hB:=allowance_large_thin ha4 (RowSizes.small ha hj hjk hk hc hJ).2.2.2 hT
   exact ⟨3.3^2,(pow_le_pow_left₀ (by norm_num) hx 2).trans hδ,by norm_num,
     left_mass_thin hr hL rfl hu h45 hl hB⟩
 have h8:=RowSizes.large_left ha hjk hJ
 obtain ⟨h₁,h₂,h₃⟩:=large_endpoint ha hac hj hjk hk hc hJ ht hs hhe
 have he:=(RowSizes.row_products (a:=a) hj hjk).1
 have h56:56≤(j:ℝ)*((k*a:ℕ):ℝ):=by
   exact_mod_cast (show 56≤j*(k*a) by rw[he]; exact hJ)
 have hx:=gamma_broad h8 hmn ht h₁ hT h56 h₂
 have hl:=broad_left h8 hmn hj ht hT hi' hmean h56 h₁ h₂ h₃
 have hjk':(j:ℝ)*((k*a:ℕ):ℝ)≤2*((j*a:ℕ):ℝ)^2:=by
   have h:=(RowSizes.size_upper ha hj hk).2.le
   rw[←he] at h
   exact_mod_cast h
 have hB:46*((j*a:ℕ):ℝ)≤allowance a j k (((k*c:ℕ):ℝ)*t):=by
   rcases RowSizes.large_right ha hj hjk hk hc hJ with h7 | ⟨rfl,rfl,rfl⟩
   · exact allowance_large h7 hjk.le hT
   simpa only[Nat.mul_one,Nat.cast_ofNat] using allowance_large_exceptional hT
 exact ⟨4.75^2,(pow_le_pow_left₀ (by norm_num) hx 2).trans hδ,by norm_num,
   left_mass_broad hr hL (Nat.cast_nonneg (j*a)) rfl hu hjk' hl hB⟩
end GW.Row
end
namespace QDom
open OMA.S_mo_330620 GW.Row GW.Tilt GW.GeoTail Real
lemma normalized_local:Hlocal:=by
 intro a b j k ha hb hj hjk hk hc hside
 dsimp only
 intro i hs hi q hq hq1 hsum
 let c:=b-a
 let s:=a*c*j*(k-j)*k/2
 let D:=j*k^2*a*c
 let t:=-log q
 have hac:a≤c:=by unfold c; omega
 have hq':q=exp (-t):=by unfold t; rw[neg_neg,exp_log hq]
 have ht:0≤t:=neg_nonneg.mpr (log_nonpos hq.le hq1)
 have hT:-log q*(k:ℝ)*((b-a:ℕ):ℝ)=((k*c:ℕ):ℝ)*t:=by
   unfold c t
   push_cast
   ring
 have hL (u:ℕ):gb (u*b) (u*a)=box (u*a) (u*c):=by
   rw[box,←Nat.mul_add,show a+c=b by unfold c; omega]
 rw[hL k] at hsum
 rw[hL k,hL j,hT]
 have hd:j*(k*a*(k*c))=D:=by unfold D; ring
 have he:2*s+k*(j*a*(j*c))=D:=by
   unfold s D
   rw[double_shift a c j k hjk.le]
   calc
     _=a*c*j*((k-j)+j)*k:=by ring
     _=_:=by rw[Nat.sub_add_cancel hjk.le]; ring
 have hdeg:((box (k*a) (k*c))^j).natDegree≤D:=
   (power_degree _ _ _).trans hd.le
 have hpos:0<point q ((box (k*a) (k*c))^j):=by
   rw[map_pow,box_eval]
   exact pow_pos (grid_pos hq _ _) _
 have hm:=saddle_of_sum (k*a) (k*c) j D i hdeg hq hsum
 rw[hq'] at hm
 change s< i at hs
 change 2*i≤D at hi
 rcases le_or_gt (((k*c:ℕ):ℝ)*t) 3.5 with hu | hl
 · apply right_transfer _ (j*a) (j*c) k s D i hs.le he hdeg hq hpos
   rw[hq']
   exact local_small ha hac hj hjk hk hc hside (by omega) (by omega) ht hm hu
 have ht':0<t:=lt_of_le_of_ne ht (by
   intro h
   rw[←h,mul_zero] at hl
   norm_num at hl)
 obtain ⟨x,hx,hx',hw⟩:=local_large ha hac hj hjk hk hc hside hd hs hi ht' hm hl.le
 refine compare_of_left_mass ((box (k*a) (k*c)^j).coeff)
   ((Polynomial.X^s*box (j*a) (j*c)^k).coeff) hi (right_window (j*a) (j*c) k s D i hs.le hi he)
   ht' hq' hx hx' ?_
 rw[finite_point _ _ hdeg,hq']
 exact hw
end QDom
open OMA.S_mo_330620
theorem OMA.solution : type_of% @OMA.S_mo_330620.main := by
 exact QDom.complete_of_local QDom.normalized_local
end
