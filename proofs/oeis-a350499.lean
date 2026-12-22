import OMAStatements.S_oeis_a350499
open OMA.S_oeis_a350499 PowerSeries
noncomputable def P (k):=mk fun n=>R (n+1) (k+1)
noncomputable def T (k):=mk fun n=>R 1 (k+n+1)
theorem p (k):P k+X*(P k*P 0)=C (R 1 (k+1))+X*P (k+1):=by
 ext (_|n):1<;>simp[coeff_succ_X_mul,P,R]
 simp[coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←Fin.sum_univ_eq_sum_range,Nat.sub_add_comm,Fin.is_le]
theorem t (k):T k=C (R 1 (k+1))+X*T (k+1):=by
 ext (_|n):1<;>simp[T];ring_nf
theorem m:M=1+X*T 0:=by
 ext (_|n):1<;>simp[M,T,R]
theorem OMA.solution : type_of% @OMA.S_oeis_a350499.main := by
 intro c q n hn
 have a:constantCoeff (X*M)=0:=by simp
 have b:=HasSubst.of_constantCoeff_zero' a
 set D:=fun k=>X*M*subst (X*M) (P k)-X*T k
 have h:∀ k,D k*(M+D 0)=X*(M*D (k+1)-T k*D 0):=fun k=>by
  have e:=congrArg (subst (X*M)) (p k)
  simp only[subst_add b,subst_mul b,subst_X b,subst_C,←C_apply] at e
  linear_combination X*M*(e+subst (X*M) (P k)*m-t k)
 have u:IsUnit (M+D 0):=by simp[isUnit_iff_constantCoeff,D,m]
 have d:∀ j k,X^j∣D k:=fun j=>by
  induction j with | zero=>simp | succ j ih=>exact fun k=>u.dvd_mul_right.1 (by rw[h,pow_succ'];exact mul_dvd_mul_left X (dvd_sub ((ih _).mul_left _) ((ih _).mul_left _)))
 have z:D 0=0:=ext fun j=>by simpa using X_pow_dvd_iff.1 (d (j+1) 0) j (by omega)
 have l:∀ f,subst (substInvOfIsUnit (X*M) (by simp[M])) (subst (X*M) f)=f:=fun f=>by
  rw[subst_comp_subst_apply b (.substInvOfIsUnit _ _),subst_substInvOfIsUnit_right _ a,X_subst]
 have:c=C 1+X*P 0:=by
  rw[←l c,←l (C 1+X*P 0),q,subst_add b,subst_mul b,subst_X b,subst_C,map_one]
  congr 1
  linear_combination m-z
 cases n<;>simp_all[P]
