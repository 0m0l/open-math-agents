import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Crofton area estimate for disjoint nonsplit angular rectangles. -/
-- ===== EHP.Definitions =====
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/
-- Direct argument: a non-split real derivative loses two roots, so Rolle bounds the intersection count.

open Polynomial
namespace A
noncomputable def J (P:ℂ[X]):ℝ[X]:=.ofFinsupp ⟨P.toFinsupp.coeff.mapRange Complex.im (by simp)⟩
lemma jc (P n):(J P).coeff n=(P.coeff n).im:=rfl
lemma jd (P):(J P).natDegree≤P.natDegree:=natDegree_le_iff_coeff_eq_zero.2 fun n h=>by simp [jc,coeff_eq_zero_of_natDegree_lt h]
lemma je (P) (x:ℝ):(J P).eval x=(P.eval (x:ℂ)).im:=by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (jd P)),eval_eq_sum_range,Complex.im_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [jc,←Complex.ofReal_pow,Complex.im_mul_ofReal]
lemma ns {S:ℝ[X]} (h:¬S.Splits):S.roots.card+2≤S.natDegree:=by
  obtain ⟨q,e,c,-⟩:=exists_prod_multiset_X_sub_C_mul S
  by_contra k
  refine h (e ▸ .mul ?_ (.of_natDegree_le_one (by omega)))
  exact Splits.multisetProd fun _ m=>by
    obtain ⟨a,-,rfl⟩:=Multiset.mem_map.1 m
    exact Splits.X_sub_C a
lemma fn {F:ℂ[X]} {n:ℕ} (d:F.natDegree=n+3) (θ h:ℝ) (H:¬(J (taylor (h*Complex.I) (C ((n+3:ℕ):ℂ)⁻¹*hasseDeriv 1 (F.comp (C (Complex.exp (θ*Complex.I))*X))))).Splits):({z:ℂ|(F.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard:ENNReal)≤(n+1:ℕ):=by
  set G:=F.comp (C (Complex.exp (θ*Complex.I))*X)
  set S:=J (taylor (h*Complex.I) (C ((n+3:ℕ):ℂ)⁻¹*hasseDeriv 1 G))
  set T:=J (taylor (h*Complex.I) G)
  have e:derivative T=C ((n+3:ℕ):ℝ)*S:=by
    ext k
    rw [coeff_derivative,coeff_C_mul,jc,jc,hasseDeriv_one,taylor_mul,taylor_C,coeff_C_mul,show taylor (h*Complex.I) (derivative G)=derivative (taylor (h*Complex.I) G) by simp [taylor_apply,derivative_comp],coeff_derivative,←Complex.ofReal_natCast (n+3),←Complex.ofReal_inv,Complex.im_ofReal_mul]
    norm_cast
    rw [←Complex.ofReal_natCast (k+1),Complex.im_mul_ofReal]
    field_simp
  have o:((n+3:ℕ):ℝ)≠0:=by positivity
  have s0:S≠0:=fun h=>H (h ▸ .zero)
  have T0:T≠0:=fun h=>by
    rw [h,derivative_zero,eq_comm,mul_eq_zero,C_eq_zero] at e
    tauto
  have r:=card_roots_le_derivative T
  rw [e,roots_C_mul _ o] at r
  have l:=ns H
  have Sd:S.natDegree≤n+2:=by
    refine (jd _).trans ?_
    rw [natDegree_taylor]
    refine (natDegree_C_mul_le _ _).trans ((natDegree_hasseDeriv_le _ _).trans ?_)
    have:G.natDegree≤F.natDegree*1:=natDegree_comp_le.trans <|Nat.mul_le_mul_left _ (by compute_degree)
    omega
  have k:{z:ℂ|(F.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}⊆(fun x:ℝ=>Complex.exp (θ*Complex.I)*(x+h*Complex.I)) '' T.roots.toFinset:=by
    rintro z ⟨a,b⟩
    have E:Complex.exp (θ*Complex.I)*((Complex.exp (-(θ:ℂ)*Complex.I)*z).re+h*Complex.I)=z:=by
      rw [←b,Complex.re_add_im,←mul_assoc,←Complex.exp_add]
      simp
    refine ⟨_,?_,E⟩
    simp only [Finset.mem_coe,Multiset.mem_toFinset,mem_roots T0,IsRoot,T,je,taylor_eval,G,eval_comp,eval_mul,eval_C,eval_X]
    rw [E,a]
  have:=(Set.encard_le_encard k).trans (Set.encard_image_le _ _)
  rw [Set.encard_coe_eq_coe_finsetCard] at this
  have:=this.trans (Nat.cast_le.2 (T.roots.toFinset_card_le.trans (show _≤n+1 by omega)))
  exact_mod_cast ENat.toENNReal_le.2 this
end A
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3:=fun _ _ d _ θ h H=>A.fn d θ h H
