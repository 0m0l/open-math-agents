import OMAStatements.S_oeis_a383410
import Mathlib
open PowerSeries OMA.S_oeis_a383410 Finset Nat
noncomputable section
def L:ℚ⟦X⟧:=exp ℚ-1
def Q(k N:ℕ):ℚ⟦X⟧:=∑ m∈range N,((m+1)^(k+1):ℚ)•L^m
lemma c(m n:ℕ)(h:n < m)(q:ℚ⟦X⟧):coeff n (L^m*q)=0:=X_pow_dvd_iff.1 ((pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp[L])) m).mul_right q) n h
lemma v(V:ℚ⟦X⟧)(n:ℕ):∑ i:Fin (n+1),(n.choose i*i !:ℚ)*coeff i V=coeff n (V*exp ℚ)*n !:=by
 simp[coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range,sum_mul,cast_choose,coeff_exp,Fin.is_le];field_simp
lemma K(n k N:ℕ)(h:n<N):(A n k:ℚ)=coeff n (Q k N)*n !:=by
 induction' n using Nat.strongRecOn with n ih generalizing k N
 obtain _|M:=N;omega;rcases n with _|n;·simp[A,Q,sum_range_succ',L]
 have e(i:Fin (n+1)):∑ j∈range (k+2),(n.choose i*(k+1).choose j*A i j:ℚ)=(n.choose i*i !:ℚ)*coeff i (∑ m∈range M,((m+1)*(m+1+1)^(k+1):ℚ)•L^m):=by
  simp[ih i i.2 _ M (by omega),Q,mul_sum,sum_mul,add_pow (_+1:ℚ) 1,pow_succ];rw[sum_comm];ac_rfl
 push_cast[A,e,v,factorial_succ,←mul_assoc,←coeff_derivative];simp[Q,sum_range_succ',L,sum_mul,derivative_exp,-nsmul_eq_mul,map_nsmul];exact sum_congr rfl fun x _=>by ring
theorem OMA.solution : type_of% @OMA.S_oeis_a383410.main := fun n=>by
 have u:=PowerSeries.mul_inv_cancel (2-exp ℚ) (by simp[←map_ofNat C];norm_num)
 simp[K n 0 (n+1),a];generalize (2-exp ℚ)⁻¹=I at u⊢
 have t(N:ℕ):Q 0 N=I^2+L^N*(I^2*(N*L-(N+1))):=by
  induction N with|zero=>simp[Q]|succ N ih=>rw[Q,sum_range_succ,←Q,ih,smul_eq_C_mul];simp[L];linear_combination (-(N+1)*(exp ℚ-1)^N*(I*(2-exp ℚ)+1))*u
 simp[t,c,mul_comm]
