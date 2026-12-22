import OMAStatements.S_oeis_a344502
import Mathlib
open Polynomial OMA.S_oeis_a344502 Finset
open scoped Nat
namespace M
noncomputable section
def W:ℚ[X]:=1+X+X^2
def B:ℚ[X]:=W*(1+X)
lemma E(q:ℚ[X])m:(X*q.derivative).coeff m=m*q.coeff m:=by
 cases m<;>simp[coeff_derivative];ring
lemma L(n k:ℕ)(h:k≤n):((1-X^2)*W^n).coeff (n-k)=∑ j∈range ((n-k)/2+1),((k+1:ℕ):ℚ)*n !/(j !*(k+j+1)!*(n-k-2*j)!):=by
 have e:=congrArg (fun z:ℚ[X]=>z.coeff (n-k)) (show C (n+1:ℚ)*((1-X^2)*W^n)=C (n+1:ℚ)*W^(n+1)-X*(W^(n+1)).derivative by
  rw[derivative_pow_succ,pow_succ];simp[W];ring)
 simp only[coeff_C_mul,coeff_sub,E,Nat.cast_sub h] at e
 have r:((1-X^2)*W^n).coeff (n-k)=((k+1:ℕ):ℚ)*(W^(n+1)).coeff (n-k)/(n+1:ℕ):=by
  push_cast;apply (eq_div_iff (by positivity)).2;linear_combination e
 have s:(W^(n+1)).coeff (n-k)=∑ j∈range ((n-k)/2+1),((n+1).choose j:ℚ)*(n+1-j).choose (n-k-2*j):=by
  rw[show W=X^2+(1+X) by rw[W];ring,add_pow,finsetSum_coeff]
  trans ∑ j∈range ((n-k)/2+1),((X^2)^j*(1+X:ℚ[X])^(n+1-j)*((n+1).choose j:ℚ[X])).coeff (n-k)
  · refine (sum_subset (by intro j hj;simp only[mem_range] at *;omega) fun j _ h=>?_).symm
    rw[←pow_mul,←C_eq_natCast,coeff_mul_C,coeff_X_pow_mul',if_neg (by simp at h;omega)];simp
  refine sum_congr rfl fun j hj=>?_
  simp at hj
  rw[←pow_mul,←C_eq_natCast,coeff_mul_C,coeff_X_pow_mul',if_pos (by omega),coeff_one_add_X_pow];ring
 rw[r,s,mul_sum,sum_div]
 refine sum_congr rfl fun j hj=>?_
 simp at hj
 symm
 rw[Nat.cast_choose ℚ (by omega:j≤n+1),Nat.cast_choose ℚ (by omega:n-k-2*j≤n+1-j),show n+1-j-(n-k-2*j)=k+j+1 by omega,Nat.factorial_succ]
 push_cast
 have:(j !:ℚ)≠0:=by positivity
 have:((k+j+1)!:ℚ)≠0:=by positivity
 have:((n-k-2*j)!:ℚ)≠0:=by positivity
 have:((n+1-j)!:ℚ)≠0:=by positivity
 field_simp<;>push_cast[Nat.factorial_succ]<;>ring
lemma A n:a n=((1-X^2)*B^n).coeff n:=by
 rw[show (1-X^2)*B^n=(1-X^2)*W^n*(X+1)^n by simp[B,mul_pow,add_comm];ring,add_pow,mul_sum,finsetSum_coeff]
 refine sum_congr rfl fun k hk=>?_
 simp at hk
 rw[←L n k (by omega)]
 simp only[one_pow,mul_one,←C_eq_natCast]
 rw[←mul_assoc,coeff_mul_C,coeff_mul_X_pow',if_pos (by omega)]
 ring
def c(n:ℚ):ℚ[X]:=
 C (n*(n*(n*(24280*n+304644)+1252580)+1697244)+77220)+
 C (n*(n*(n*(-112852*n-1447110)-7102900)-15988956)-13746424)*X+
 C (n*(n*(n*(-137132*n-1743888)-8501218)-18945346)-15401152)*X^2+
 C (n*(n*(n*(231774*n+3172362)+15873828)+34422688)+29086108)*X^3+
 C (n*(n*(n*(505697*n+6955322)+35760531)+81423374)+71510600)*X^4+
 C (n*(n*(n*(162526*n+2770750)+17894838)+50687158)+54455992)*X^5+
 C (n*(n*(n*(-347445*n-3843286)-13618967)-14712434)+3708932)*X^6+
 C (n*(n*(n*(-431402*n-5352823)-23850459)-45032594)-29801008)*X^7+
 C (n*(n*(n*(-130380*n-1867762)-10243220)-25699774)-24779136)*X^8+
 C (n*(n*(n*(137814*n+1496873)+4999631)+3682578)-4696308)*X^9+
 C (n*(n*(n*(84980*n+975204)+3699900)+4688252)+212784)*X^10+
 C (n*(n*(n*(12140*n+140182)+534668)+680442)+30888)*X^11
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma I(n:ℚ):C ((n+3)*(n+4))*((1-X^2)*(C (p 0 (n+4))*B^4+C (p 1 (n+4))*X*B^3+C (p 2 (n+4))*X^2*B^2+C (p 3 (n+4))*X^3*B+C (p 4 (n+4))*X^4))=X*B*(c n).derivative+(C (n+1)*X*B.derivative-C (n+4)*B)*c n:=by
 simp only[p,c,B,W,derivative_mul,derivative_C,derivative_ofNat,C_eq_natCast,derivative_one,derivative_X,derivative_X_pow,map_mul,map_add,map_sub,map_neg,map_pow,map_ofNat,map_one,zero_mul,mul_zero,zero_add,add_zero]
 ring
def w(n j:ℕ):ℚ[X]:=C (p j (n+4:ℚ))*((1-X^2)*B^(n+(4-j))*X^j)
theorem all(n:ℕ)(h:4≤n):∑ j∈range 5,p j n*a (n-j)=0:=by
 obtain ⟨n,rfl⟩:∃k,n=k+4:=⟨n-4,by omega⟩
 have:C ((n+3:ℚ)*(n+4))*∑ j∈range 5,w n j=X*(c n*B^(n+1)).derivative-C (n+4:ℚ)*(c n*B^(n+1)):=by
  rw[derivative_mul,derivative_pow_succ]
  simp only[w,sum_range_succ,sum_range_zero,zero_add,Nat.reduceSub,pow_add,pow_zero,pow_one]
  linear_combination B^n*I n
 have h:=congrArg (fun z:ℚ[X]=>z.coeff (n+4)) this
 simp only[coeff_C_mul,coeff_sub,finsetSum_coeff,E,Nat.cast_add,Nat.cast_ofNat,sub_self] at h
 push_cast
 refine .trans (sum_congr rfl fun j hj=>?_) ((mul_eq_zero.mp h).resolve_left (by positivity))
 simp at hj
 rw[w,coeff_C_mul,coeff_mul_X_pow',if_pos (by omega),A,show n+4-j=n+(4-j) by omega]
end
end M
theorem OMA.solution : type_of% @OMA.S_oeis_a344502.main := M.all
