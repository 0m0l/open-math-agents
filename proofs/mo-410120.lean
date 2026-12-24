import OMAStatements.S_mo_410120
-- Earlier partial proof by: gemini-4-neon-xhigh
open OMA.S_mo_410120
namespace OMA.S_mo_410120
abbrev jA.{u}:Prop:=∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (_ : CompleteSpace E),
 ¬ FiniteDimensional ℂ E ∧ Superreflexive E ∧ HereditarilyIndecomposable E ∧
 IsDedekindFiniteMonoid (E →L[ℂ] E) ∧ BidualDedekindFinite (E →L[ℂ] E)
alias aA:=mul_le_mul_of_nonneg_left
alias aB:=sq_nonneg
alias aC:=mul_le_mul_of_nonneg_right
alias aD:=mul_nonneg
alias aE:=Finset.sum_congr
alias aF:=Complex.norm_real
alias aG:=Real.norm_of_nonneg
alias aH:=norm_nonneg
alias aI:=pow_le_pow_left₀
alias aJ:=Finsupp.smul_apply
alias aK:=Finset.sum_le_sum
alias aL:=Finsupp.notMem_support_iff
alias aM:=Finsupp.mem_support_iff
alias aN:=Finsupp.mapRange_apply
alias aO:=smul_eq_mul
alias aP:=Finset.sum_add_distrib
alias aQ:=Real.sqrt_nonneg
alias aR:=Finsupp.finsetSum_apply
alias aS:=Finset.mem_range
alias aU:=abs_le_of_sq_le_sq'
alias aV:=Finset.mul_sum
alias aW:=HasCompactSupport.of_compactSpace
alias aX:=Filter.Eventually.of_forall
alias aY:=map_smul
alias aZ:=Finset.sum_le_sum_of_subset_of_nonneg
alias a9:=Real.sq_sqrt
alias bA:=nsmul_eq_mul
alias bB:=Real.sum_mul_le_sqrt_mul_sqrt
alias bC:=add_le_add
alias bD:=le_trans
alias bF:=Finset.sum_insert
alias bG:=ContinuousMap.smul_apply
alias bH:=isCompactOperator_iff_isCompact_closure_image_closedBall
alias bI:=Finset.mem_Ico
alias bJ:=Finsupp.add_apply
alias bK:=mul_pow
alias bM:=Finset.sum_nonneg
alias bR:=norm_add_le
alias bS:=one_mul
alias bT:=ContinuousLinearMap.opNorm_le_bound
alias bU:=Finset.sum_eq_zero
alias bV:=Finset.sum_subset
alias bW:=mul_le_of_le_one_left
alias bX:=dist_eq_norm
alias bY:=norm_smul
alias bZ:=add_nonneg
alias b7:=Real.sqrt_le_iff
alias b8:=Real.le_sqrt_of_sq_le
alias b9:=Nat.cast_nonneg
alias cA:=Metric.mem_closedBall
alias cB:=mul_le_mul
alias cC:=ContinuousMap.mul_apply
alias cD:=congrArg
alias cF:=Finset.mem_filter
alias cJ:=Complex.ofReal_mul
alias cK:=zero_le_one
alias cM:=tendsto_one_div_add_atTop_nhds_zero_nat
alias cN:=tendsto_const_nhds
alias cO:=inv_mul_cancel₀
alias cQ:=smul_zero
alias cR:=continuous_subtype_val
alias cU:=min_le_right
alias cX:=Real.sqrt_sq
alias cY:=Finsupp.filter_apply
alias cZ:=Finset.subset_union_left
alias c6:=map_add
alias c9:=mul_comm
alias dB:=UniformSpace.Completion.norm_coe
alias dE:=min_le_left
alias dF:=div_le_iff₀
alias dH:=Finset.sum_sub_distrib
alias dI:=mul_assoc
alias dJ:=Finset.sum_eq_single_of_mem
alias dL:=dist_zero_right
alias dM:=zero_add
alias dN:=continuous_const
alias dO:=Real.sqrt_le_sqrt
alias dQ:=Finset.subset_union_right
alias dS:=Nat.zero_le
alias dT:=LinearIsometryEquiv.norm_map
alias dV:=Real.norm_eq_abs
alias dW:=Finset.sum_le_card_nsmul
alias dY:=le_antisymm
alias dZ:=Nat.lt_succ_of_le
alias d1:=norm_mul
alias d2:=add_zero
alias d3:=ContinuousMap.add_apply
alias d4:=map_sub
alias d5:=Finsupp.filter_eq_self_iff
alias d6:=norm_sub_le
alias d7:=cauchySeq_tendsto_of_complete
alias d8:=tendsto_nhds_unique
alias eD:=div_nonneg
alias eE:=div_le_one
alias eF:=Finset.card_range
alias eG:=mul_div_assoc
alias eH:=one_div_le_one_div_of_le
alias eI:=map_sum
alias eJ:=le_max_right
alias eK:=Function.iterate_succ_apply'
alias eL:=Finsupp.support_mapRange
alias eM:=Classical.choose_spec
alias eO:=div_mul_eq_mul_div
alias eP:=Complex.re_le_norm
alias eQ:=one_smul
alias eR:=map_zero
alias eT:=Metric.cauchySeq_iff
alias eU:=Finsupp.support_smul
alias eW:=mul_le_of_le_one_right
alias e6:=lt_or_gt_of_ne
alias e7:=smul_smul
alias e8:=Finset.sum_filter
alias e9:=le_of_eq
alias fB:=strictMono_nat_of_lt_succ
alias fC:=div_le_div_iff₀
alias fF:=Finset.smul_sum
alias fH:=norm_sub_rev
alias fJ:=Summable.of_nonneg_of_le
alias fK:=Finset.Subset.refl
alias fM:=lt_of_le_of_lt
alias fN:=Nat.mul_le_mul_right
alias fO:=Metric.mem_closure_range_iff
alias fP:=Finset.single_le_sum
alias fQ:=Finset.disjoint_left
alias fR:=le_of_forall_pos_le_add
alias fT:=tendsto_finsetSum
alias fU:=pow_le_pow_right₀
alias fW:=Finset.sum_comm
alias fX:=Complex.ofReal_zero
alias fY:=zero_lt_one
alias fZ:=tendsto_iff_norm_sub_tendsto_zero
alias f6:=Metric.mem_closure_iff
alias f9:=Finset.sum_mul
alias gA:=Finset.mem_biUnion
alias gE:=Finsupp.linearCombination_apply
alias gI:=inv_mul_le_iff₀
alias gJ:=abs_nonneg
alias gK:=Metric.tendsto_atTop
alias gL:=ContinuousMap.norm_coe_le_norm
alias gM:=ContinuousLinearMap.comp_apply
alias gO:=one_pow
alias gP:=Complex.ofReal_re
alias gT:=Real.sqrt_mul
alias gU:=ContinuousMap.sub_apply
alias gW:=Finsupp.support_add
alias gX:=sub_add_cancel
alias gY:=pow_succ
alias gZ:=mul_one
alias g5:=Real.tsum_le_of_sum_range_le
alias g7:=FunLike.coe_smul
alias g8:=Complex.coe_smul
alias g9:=one_le_pow₀
alias iB:=le_div_iff₀
alias iC:=le_abs_self
alias iD:=inv_nonneg
alias iE:=norm_zero
alias iH:=Set.mem_univ
alias iI:=Finset.exists_ne_zero_of_sum_ne_zero
alias iJ:=Complex.ofReal_one
alias iL:=mul_inv_cancel₀
alias iP:=Nat.not_lt_zero
alias iQ:=FunLike.coe_sub
alias iR:=Finset.sum_range_succ
alias iS:=Filter.eventually_all
alias iT:=tsum_mul_left
alias iU:=norm_neg
alias iY:=Pi.smul_apply
alias iZ:=Filter.eventually_gt_atTop
alias i4:=Filter.eventually_ge_atTop
alias i5:=LinearMap.mem_ker
alias i6:=Finsupp.sub_apply
alias jB:=MeasureTheory.norm_setIntegral_le_of_norm_le_const
alias jC:=LinearMap.smul_apply
alias jD:=sub_eq_zero
alias jE:=le_max_left
alias jF:=TopologicalSpace.exists_dense_seq
alias jG:=Submodule.finiteDimensional_of_le
alias jH:=Finset.sum_sq_le_sq_sum_of_nonneg
alias jI:=smul_mul_assoc
alias jL:=Set.mem_iUnion
alias jN:=sub_self
alias jO:=smul_sub
alias jP:=max_eq_right
alias jS:=le_of_tendsto_of_tendsto
alias jV:=Nat.lt_succ_self
alias jW:=Finset.card_le_card
alias jX:=UniformSpace.Completion.coe_sub
alias jY:=Finsupp.support_onFinset_subset
alias j0:=pow_unbounded_of_one_lt
alias j1:=mul_lt_mul_of_pos_right
alias j3:=Summable.tsum_finsetSum
alias j4:=Submodule.mem_sup_right
alias j5:=Nat.exists_eq_add_of_lt
alias j6:=Filter.eventually_atTop
alias j8:=Finset.le_sup
alias j9:=sub_nonneg
alias kA:=one_div_mul_eq_div
alias kE:=div_mul_cancel₀
alias kG:=add_lt_add
alias kH:=abs_of_pos
alias kI:=Submodule.smul_mem
alias kJ:=Fin.forall_fin_two
alias kL:=summable_geometric_two
alias kM:=mul_lt_mul_of_pos_left
alias kN:=max_eq_left
alias kS:=div_lt_iff₀
alias kT:=Submodule.mem_sup_left
alias kU:=Nat.le_succ
alias kV:=Complex.ofReal_ne_zero
alias kW:=Submodule.Quotient.mk_eq_zero
alias kY:=div_le_one_of_le₀
alias kZ:=Complex.conj_mul'
alias k0:=summable_geometric_of_lt_one
alias k6:=subset_closure
alias k7:=pow_mul
alias k9:=norm_pos_iff
alias lA:=mul_div_assoc'
alias lE:=Summable.tsum_le_tsum
alias lF:=Pi.sub_apply
alias lG:=Pi.add_apply
alias lH:=Complex.re_ofReal_mul
alias lI:=summable_iff_vanishing_norm
alias lJ:=pow_succ'
alias lK:=ContinuousLinearMap.coe_coe
alias lM:=norm_sub_norm_le
alias lS:=isClosed_closure
alias lT:=Set.mem_preimage
alias lU:=RingHom.id_apply
alias lW:=Real.continuous_sqrt
alias lX:=Finset.sum_empty
alias lY:=Finset.sum_const
alias l5:=lt_trichotomy
alias l6:=isCompact_iff_compactSpace
alias l7:=isClosed_of_closure_subset
alias mA:=div_le_div_of_nonneg_right
alias mB:=abs_of_nonneg
alias mD:=one_div_pow
alias mG:=div_pow
alias mI:=UniformSpace.Completion.denseRange_coe
alias mJ:=Metric.isCompact_of_isClosed_isBounded
alias mM:=FunLike.coe_add
alias mN:=TopologicalSpace.isSeparable_univ_iff
alias mO:=summable_of_sum_range_le
alias mP:=sub_zero
alias mQ:=norm_inv
alias mR:=norm_inner_le_norm
alias m1:=le_total
alias m4:=WeakDual.eval_continuous
alias m5:=Nat.card_Ico
alias m7:=Finsupp.lmapDomain_apply
alias m8:=Complex.ofReal_sum
alias m9:=mul_sub
alias nA:=mul_add
alias nJ:=List.mem_range
alias nK:=InnerProductSpace.toDual_symm_apply
alias nL:=Finsupp.linearCombination_mapDomain
alias nM:=Complex.re_sum
alias nN:=exists_pow_lt_of_lt_one
alias nO:=Finsupp.single_eq_of_ne
alias nS:=exists_seq_of_forall_finset_exists
alias nT:=Nat.succ_le_of_lt
alias nU:=Complex.re_add_im
alias nV:=min_eq_left
alias n7:=UniformConvexSpace.uniform_convex
alias n8:=mul_smul_comm
alias oB:=le_of_tendsto
alias oC:=Nat.find_spec
alias oD:=sub_smul
alias oF:=norm_ne_zero_iff
alias oL:=Submodule.Quotient.mk_surjective
alias oM:=Nat.le_add_right
alias oN:=Complex.star_def
alias oO:=zero_smul
alias oP:=one_div
alias oQ:=norm_norm
alias oU:=exists_nat_one_div_lt
alias oV:=div_pos
alias oX:=add_mul
alias oY:=abs_mul
alias oZ:=Submodule.subset_span
alias o0:=Submodule.Quotient.eq
alias o1:=Ne.symm
alias o2:=ContinuousMap.norm_le
alias o6:=tendsto_pi_nhds
alias o7:=summable_sum
alias o8:=right_ne_zero_of_mul
alias o9:=pow_le_pow_of_le_one
alias pO:=SetLike.mem_coe
alias pP:=Nat.succ_mul
alias pQ:=Nat.find_min
alias pR:=Finset.sum_range_one
alias pS:=Finset.sum_mul_sq_le_sq_mul_sq
alias pT:=Finset.filter_subset
alias pU:=FiniteDimensional.of_injective
alias pV:=ContinuousMap.coe_mk
alias pW:=ContinuousLinearMap.mul_apply'
alias p6:=eq_one_div_of_mul_eq_one_left
alias p7:=WeakDual.isCompact_closedBall
alias p8:=Submodule.Quotient.norm_mk_le
alias p9:=Set.not_nonempty_iff_eq_empty
alias qA:=RealRMK.integral_rieszMeasure
alias qB:=Finsupp.support_single_subset
alias qD:=Nat.succ_eq_add_one
alias qE:=Module.Finite.equiv
alias qG:=ne_of_gt
alias qH:=monotone_const
alias qO:=le_of_tendsto'
alias qP:=le_csSup
alias qQ:=isBounded_iff_forall_norm_le
alias qS:=Finset.subset_biUnion_of_mem
alias qT:=Finset.measurableSet_biUnion
alias qU:=Complex.sub_re
alias qZ:=gt_mem_nhds
alias rA:=parallelogram_law_with_norm
alias rH:=le_of_max_le_right
alias rI:=div_eq_mul_one_div
alias rJ:=Function.leftInverse_invFun
alias rK:=Finsupp.sum_single
alias rL:=Finsupp.sum_mapDomain_index
alias rM:=Complex.ofReal_add
alias rN:=summable_of_ne_finset_zero
alias rT:=Real.sqrt_pos
alias rX:=le_sub_iff_add_le
alias rY:=isCompact_univ_pi
alias r6:=Submodule.sum_mem
alias r7:=Submodule.sub_mem
alias r8:=Submodule.mem_map
alias r9:=Set.disjoint_left
alias sA:=Real.sqrt_le_left
alias sB:=Finset.range_mono
alias sC:=Complex.real_smul
alias sD:=subset_rfl
alias sE:=sq_sum_le_card_mul_sum_sq
alias sN:=div_le_div_of_nonneg_left
alias sO:=disjointed_eq_inter_compl
alias sP:=Metric.totallyBounded_iff
alias sQ:=Finset.mem_singleton_self
alias sS:=one_pos
alias sT:=mul_pos
alias sU:=if_true
alias sV:=zpow_natCast
alias sW:=smul_add
alias tH:=exists_extension_norm_eq
alias tI:=div_self
alias tJ:=csSup_le
alias tK:=csInf_le
alias tL:=abs_sub_comm
alias tM:=Real.sqrt_le_one
alias tN:=MeasurableSet.disjointed
alias tO:=Finsupp.filter_apply_neg
alias tP:=Finset.sum_image
alias tQ:=Finset.sum_apply
alias tR:=ContinuousMap.zero_apply
alias tS:=monotone_nat_of_le_succ
alias tU:=integral_complex_ofReal
alias tV:=antitone_nat_of_succ_le
alias tW:=mul_self_nonneg
alias tX:=mul_div_cancel₀
alias t9:=discrim_le_zero
alias uA:=Nat.le_add_left
alias uB:=Metric.mem_ball
alias uC:=Circle.norm_coe
alias uD:=tsum_nonneg
alias uF:=pow_le_one₀
alias uG:=one_ne_zero
alias uH:=norm_sum_le
alias uI:=mem_closure_of_tendsto
alias uN:=isCompactOperator_zero
alias uO:=fourier_add
alias uP:=Summable.of_nat_of_neg
alias uQ:=Submodule.disjoint_def
alias uR:=LinearMap.range_eq_top
alias uS:=Finsupp.mapDomain_comp
alias uT:=Finset.mem_insert_self
alias uU:=Complex.ext
alias uV:=two_pos
alias uW:=sub_mul
alias uX:=sub_eq_add_neg
alias uZ:=pow_add
alias vE:=lt_of_lt_of_le
alias vF:=le_of_mul_le_mul_left
alias vG:=isCompact_univ
alias vH:=inv_mul_le_one
alias vI:=inv_mul_eq_div
alias vJ:=exists_lt_of_csInf_lt
alias vK:=Real.sqrt_zero
alias vL:=Nat.mul_le_mul
alias vM:=Finset.card_filter_le
alias vN:=Complex.norm_I
alias vP:=one_lt_two
alias vQ:=neg_smul
alias v7:=add_comm
alias v8:=Nat.sub_le
alias wG:=fourier_apply
alias wH:=dist_triangle
alias wI:=Nat.cast_zero
alias wJ:=squeeze_zero
alias wL:=norm_star
alias wM:=neg_one_smul
alias wN:=min_eq_right
alias xG:=le_div_iff₀'
alias xI:=List.mem_map
end OMA.S_mo_410120
open Finset (range Ico)
open Filter (Tendsto atTop)
open Finsupp (mapRange single)
open AddCircle (haarAddCircle)
open NormedSpace (inclusionInDoubleDual)
open UniformSpace (Completion)
open Function (Injective Surjective)
namespace OMA.S_mo_410120.Reduction
noncomputable section
universe u v
theorem nH {E:Type u}{F:Type v}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 (e:E ≃L[ℂ] F) (B:HereditarilyIndecomposable F) :
 HereditarilyIndecomposable E:=by
 intro Y Z A z b j
 let Y':Submodule ℂ F:=Y.map e.toLinearEquiv.toLinearMap
 let Z':Submodule ℂ F:=Z.map e.toLinearEquiv.toLinearMap
 have k:IsClosed (Y':Set F):=by
  have a:(Y':Set F)=e.symm ⁻¹' (Y:Set E):=by
   ext y
   simp only[Y',pO,r8,lT]
   constructor
   ·rintro⟨x,hx,rfl⟩
    simpa using hx
   ·intro c
    exact⟨e.symm y,c,by simp⟩
  rw[a]
  exact A.preimage e.symm.continuous
 have i:IsClosed (Z':Set F):=by
  have a:(Z':Set F)=e.symm ⁻¹' (Z:Set E):=by
   ext y
   simp only[Z',pO,r8,lT]
   constructor
   ·rintro⟨x,hx,rfl⟩
    simpa using hx
   ·intro c
    exact⟨e.symm y,c,by simp⟩
  rw[a]
  exact z.preimage e.symm.continuous
 have d:Disjoint Y' Z':=by
  rw[uQ]at b ⊢
  intro y m l
  rcases m with ⟨x1,o,rfl⟩
  rcases l with ⟨x2,n,g⟩
  have s:x1=x2:=e.injective g.symm
  subst s
  have p:x1=0:=b x1 o n
  simp[p]
 have f:IsClosed ((Y'⊔Z':Submodule ℂ F):Set F):=by
  have h:(Y'⊔Z':Submodule ℂ F)=(Y⊔Z).map e.toLinearEquiv.toLinearMap:=by
   exact (Submodule.map_sup Y Z e.toLinearEquiv.toLinearMap).symm
  have a:((Y'⊔Z':Submodule ℂ F):Set F)=e.symm ⁻¹' ((Y⊔Z:Submodule ℂ E):Set E):=by
   rw[h]
   ext y
   simp only[pO,r8,lT]
   constructor
   ·rintro⟨x,hx,rfl⟩
    simpa using hx
   ·intro c
    exact⟨e.symm y,c,by simp⟩
  rw[a]
  exact j.preimage e.symm.continuous
 rcases B Y' Z' k i d f with r | q
 ·left
  have w:Y ≃ₗ[ℂ] Y':=e.toLinearEquiv.submoduleMap Y
  exact qE w.symm
 ·right
  have t:Z ≃ₗ[ℂ] Z':=e.toLinearEquiv.submoduleMap Z
  exact qE t.symm
def f5 {E:Type u} {F:Type v}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 (e:E ≃L[ℂ] F):(E →L[ℂ] E) ≃L[ℂ] (F →L[ℂ] F):=
 ContinuousLinearEquiv.equivOfInverse
  ((ContinuousLinearMap.compL ℂ F E F (e:E →L[ℂ] F)).comp
   ((ContinuousLinearMap.compL ℂ F E E).flip (e.symm:F →L[ℂ] E)))
  ((ContinuousLinearMap.compL ℂ E F E (e.symm:F →L[ℂ] E)).comp
   ((ContinuousLinearMap.compL ℂ E F F).flip (e:E →L[ℂ] F)))
  (λT=>by ext x;simp)
  (λT=>by ext y;simp)
lemma rV {E:Type u}{F:Type v}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 (e:E ≃L[ℂ] F) (T:E →L[ℂ] E) (y:F) :
 f5 e T y=e (T (e.symm y)):=rfl
lemma pC {E:Type u}{F:Type v}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 (e:E ≃L[ℂ] F) (S T:E →L[ℂ] E) :
 f5 e (S*T)=f5 e S*f5 e T:=by
 ext y
 simp[rV]
lemma pB {E:Type u}{F:Type v}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 (e:E ≃L[ℂ] F) :
 f5 e 1=1:=by
 ext y
 simp[rV]
theorem o3 {E:Type u}{F:Type v}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 (e:E ≃L[ℂ] F) (d:IsDedekindFiniteMonoid (F →L[ℂ] F)) :
 IsDedekindFiniteMonoid (E →L[ℂ] E):=by
 refine⟨λ{a b} c=>?_⟩
 have g:f5 e a*f5 e b=1:=by
  rw[<-pC,c,pB]
 have f:f5 e b*f5 e a=1:=
  d.mul_eq_one_symm g
 apply (f5 e).injective
 rw[pC,pB]
 exact f
theorem oK {A:Type u}{B:Type v}
 [NormedRing A] [NormedAlgebra ℂ A]
 [NormedRing B] [NormedAlgebra ℂ B]
 (e:A ≃L[ℂ] B)
 (h:∀a1 a2:A,e (a1*a2)=e a1*e a2)
 (f:e 1=1)
 (hB:BidualDedekindFinite B) :
 BidualDedekindFinite A:=by
 have b:e.symm 1=1:=by
  apply e.injective
  simp[f]
 let pushDual:StrongDual ℂ B →L[ℂ] StrongDual ℂ A:=
  (ContinuousLinearMap.compL ℂ A B ℂ).flip (e:A →L[ℂ] B)
 let pullDual:StrongDual ℂ A →L[ℂ] StrongDual ℂ B:=
  (ContinuousLinearMap.compL ℂ B A ℂ).flip (e.symm:B →L[ℂ] A)
 let pushBidual:StrongDual ℂ (StrongDual ℂ A)->StrongDual ℂ (StrongDual ℂ B):=
  λF=>F.comp pushDual
 have g:∀(ψ:StrongDual ℂ B) (a:A),
  pushDual (productForm ψ (e a))=productForm (pushDual ψ) a:=by
  intro ψ a
  ext a'
  simp[pushDual,productForm,pW,h]
 have c:∀(F G:StrongDual ℂ (StrongDual ℂ A)) (ψ:StrongDual ℂ B),
  arensValue (pushBidual F) (pushBidual G) ψ=arensValue F G (pushDual ψ):=by
  intro F G ψ
  simp only[arensValue,pushBidual,gM]
  congr 1
  ext a
  simp only[pushDual,gM,ContinuousLinearMap.flip_apply,
   ContinuousLinearMap.compL_apply]
  exact cD G (g ψ a)
 intro F G k φ
 have i:∀ψ:StrongDual ℂ B,arensValue (pushBidual F) (pushBidual G) ψ=ψ 1:=by
  intro ψ
  rw[c,k (pushDual ψ)]
  simp[pushDual,f]
 have d:=hB (pushBidual F) (pushBidual G) i (pullDual φ)
 rw[c]at d
 have j:pushDual (pullDual φ)=φ:=by
  ext a
  simp[pushDual,pullDual]
 rw[j]at d
 simpa [pullDual,b] using d
def qF (E:Type 0) [NormedAddCommGroup E] [NormedSpace ℂ E] :
 ULift.{u} E ≃L[ℂ] E where
 toFun:=ULift.down
 invFun:=ULift.up
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 left_inv _:=rfl
 right_inv _:=rfl
 continuous_toFun:=continuous_uliftDown
 continuous_invFun:=continuous_uliftUp
theorem vO {E:Type 0}[NormedAddCommGroup E][NormedSpace ℂ E]
 (g:Superreflexive E):Superreflexive (ULift.{u} E):=by
 rcases g with ⟨Y,inst1,inst2,e,⟨eY⟩⟩
 let _:NormedAddCommGroup (ULift.{u} Y):=ULift.normedAddCommGroup
 let _:NormedSpace ℂ (ULift.{u} Y):=ULift.normedSpace
 have a:UniformConvexSpace (ULift.{u} Y):=by
  refine⟨λε b=>?_⟩
  rcases e.uniform_convex b with ⟨δ,c,h⟩
  refine⟨δ,c,λx hx y f d=>?_⟩
  exact h hx f d
 refine⟨ULift.{u} Y,inferInstance,inferInstance,a,⟨?_⟩⟩
 exact (qF E).trans (eY.trans (qF Y).symm)
theorem Aj
 (h:∃(E:Type 0) (_:NormedAddCommGroup E) (_:NormedSpace ℂ E) (_:CompleteSpace E),
  ¬ FiniteDimensional ℂ E/\Superreflexive E/\HereditarilyIndecomposable E /\
  IsDedekindFiniteMonoid (E →L[ℂ] E)/\BidualDedekindFinite (E →L[ℂ] E)) :
 jA.{u}:=by
 rcases h with ⟨E,inst1,inst2,inst3,a,c,d,e,b⟩
 refine⟨ULift.{u} E,inferInstance,inferInstance,inferInstance,?_,?_,?_,?_,?_⟩
 ·intro f
  exact a (qE (qF.{u} E).toLinearEquiv)
 ·exact vO.{u} c
 ·exact nH (qF.{u} E) d
 ·exact o3 (qF.{u} E) e
 ·exact oK (f5 (qF.{u} E))
   (pC _) (pB _) b
lemma rU {A:Type u}[NormedRing A][NormedAlgebra ℂ A]
 (φ:StrongDual ℂ A) (a b:A) :
 productForm φ a b=φ (a*b):=by
 simp[productForm,pW]
def zI (A:Type u) [NormedRing A] [NormedAlgebra ℂ A] :
 StrongDual ℂ A →L[ℂ] (A →L[ℂ] StrongDual ℂ A):=
 ((ContinuousLinearMap.compL ℂ A (A →L[ℂ] A) (StrongDual ℂ A)).flip
  (ContinuousLinearMap.mul ℂ A)).comp
  (ContinuousLinearMap.compL ℂ A A ℂ)
def yI {A:Type u} [NormedRing A] [NormedAlgebra ℂ A]
 (F G:StrongDual ℂ (StrongDual ℂ A)):StrongDual ℂ (StrongDual ℂ A):=
 F.comp (((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ) G).comp (zI A))
lemma qR {A:Type u}[NormedRing A][NormedAlgebra ℂ A]
 (F G:StrongDual ℂ (StrongDual ℂ A)) (φ:StrongDual ℂ A) :
 yI F G φ=arensValue F G φ:=rfl
theorem mL {A:Type u}[NormedRing A][NormedAlgebra ℂ A]
 (χ:StrongDual ℂ A) (d:χ 1=1)
 (K:Submodule ℂ A)
 (j:∀a b:A,χ a=0->χ b=0->a*b∈K)
 (η:StrongDual ℂ A) (f:∀k∈K,η k=0)
 (F G:StrongDual ℂ (StrongDual ℂ A)) :
 arensValue F G η=F χ*G η+G χ*F η-F χ*G χ*η 1:=by
 have c:∀a b:A,η (a*b)=χ a*η b+χ b*η a-χ a*χ b*η 1:=by
  intro a b
  let a0:A:=a-χ a•(1:A)
  let b0:A:=b-χ b•(1:A)
  have ha0:χ a0=0:=by
   simp[a0,d]
  have m:χ b0=0:=by
   simp[b0,d]
  have h:a0*b0∈K:=j a0 b0 ha0 m
  have i:η (a0*b0)=0:=f _ h
  have g:a0*b0=a*b-χ a•b-χ b•a+(χ a*χ b)•(1:A):=by
   simp only[a0,b0,uW,m9,jI,n8,bS,gZ,
    jO,e7,c9 (χ b) (χ a)]
   abel
  rw[g]at i
  simp only[c6,d4,aY,aO]at i
  linear_combination i
 have e:G.comp (productForm η) =
  G η•χ+G χ•η-(G χ*η 1)•χ:=by
  ext a
  have l:productForm η a=χ a•η+(η a-χ a*η 1)•χ:=by
   ext b
   simp only[rU,mM,g7,
    lG,iY,aO]
   rw[c a b]
   ring
  simp only[gM,l,c6,aY,aO,
   iQ,mM,g7,
   lF,lG,iY]
  ring
 rw[arensValue,e]
 simp only[d4,c6,aY,aO]
 ring
theorem pN {A:Type u}[NormedRing A][NormedAlgebra ℂ A]
 (χ:StrongDual ℂ A) (d:χ 1=1)
 (K:Submodule ℂ A)
 (e:∀a b:A,χ a=0->χ b=0->a*b∈K)
 (η:StrongDual ℂ A) (c:∀k∈K,η k=0)
 (F G:StrongDual ℂ (StrongDual ℂ A)) :
 arensValue G F η=arensValue F G η:=by
 rw[mL χ d K e η c G F,
  mL χ d K e η c F G]
 ring
def dC {E:Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (x:E) (y:StrongDual ℂ E):StrongDual ℂ (E →L[ℂ] E):=
 y.comp (ContinuousLinearMap.apply ℂ E x)
lemma jZ {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (x:E) (y:StrongDual ℂ E) (T:E →L[ℂ] E) :
 dC x y T=y (T x):=rfl
lemma pZ {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (x:E) (y:StrongDual ℂ E) (A:E →L[ℂ] E) :
 productForm (dC x y) A=dC x (y.comp A):=by
 ext B
 simp[rU,jZ]
def m3 {E:Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (F:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E))) :
 E →L[ℂ] StrongDual ℂ (StrongDual ℂ E):=
 ((ContinuousLinearMap.compL ℂ (StrongDual ℂ E) (StrongDual ℂ (E →L[ℂ] E)) ℂ) F).comp
  (((ContinuousLinearMap.compL ℂ (E →L[ℂ] E) E ℂ).flip).comp
   (ContinuousLinearMap.apply ℂ E))
def eA {E:Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (a:Surjective (inclusionInDoubleDual ℂ E))
 (F:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E))):E →L[ℂ] E:=
 let eRefl:E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E):=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) a
 eRefl.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (m3 F)
lemma pM {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (a:Surjective (inclusionInDoubleDual ℂ E))
 (F:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E))) (x:E) (y:StrongDual ℂ E) :
 y (eA a F x)=F (dC x y):=by
 let eRefl:E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E):=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) a
 have c:eRefl (eA a F x)=m3 F x:=
  eRefl.apply_symm_apply (m3 F x)
 have b:eRefl (eA a F x) y=y (eA a F x):=rfl
 rw[<-b,c]
 rfl
theorem lD {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (a:Surjective (inclusionInDoubleDual ℂ E))
 (F G:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E)))
 (x:E) (y:StrongDual ℂ E) :
 arensValue F G (dC x y)=y (eA a F (eA a G x)):=by
 have b:G.comp (productForm (dC x y)) =
  dC (eA a G x) y:=by
  ext A
  simp only[gM,pZ,
   jZ]
  rw[<-pM a G x (y.comp A)]
  rfl
 rw[arensValue,b,<-pM a F (eA a G x) y]
theorem v6 {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (a:Surjective (inclusionInDoubleDual ℂ E))
 (F G:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E)))
 (b:∀φ:StrongDual ℂ (E →L[ℂ] E),arensValue F G φ=φ 1) :
 eA a F*eA a G=1:=by
 ext x
 apply (NormedSpace.inclusionInDoubleDualLi ℂ).injective
 ext y
 change y (eA a F (eA a G x))=y ((1:E →L[ℂ] E) x)
 rw[<-lD a F G x y,b (dC x y)]
 rfl
theorem n5 {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (a:Surjective (inclusionInDoubleDual ℂ E))
 (c:IsDedekindFiniteMonoid (E →L[ℂ] E))
 (F G:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E)))
 (b:∀φ:StrongDual ℂ (E →L[ℂ] E),arensValue F G φ=φ 1)
 (x:E) (y:StrongDual ℂ E) :
 arensValue G F (dC x y)=dC x y 1:=by
 have e:eA a F*eA a G=1:=
  v6 a F G b
 have d:eA a G*eA a F=1:=
  c.mul_eq_one_symm e
 rw[lD a G F x y]
 change y ((eA a G*eA a F) x)=y ((1:E →L[ℂ] E) x)
 rw[d]
def cG (E:Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] :
 Submodule ℂ (StrongDual ℂ (E →L[ℂ] E)):=
 Submodule.span ℂ {φ | ∃(x:E) (y:StrongDual ℂ E),φ=dC x y}
theorem n6 {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (d:Surjective (inclusionInDoubleDual ℂ E))
 (h:IsDedekindFiniteMonoid (E →L[ℂ] E))
 (F G:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E)))
 (g:∀φ:StrongDual ℂ (E →L[ℂ] E),arensValue F G φ=φ 1)
 {ψ:StrongDual ℂ (E →L[ℂ] E)}
 (f:ψ∈(cG E).topologicalClosure) :
 arensValue G F ψ=ψ 1:=by
 let L1:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E)):=yI G F
 let L2:StrongDual ℂ (StrongDual ℂ (E →L[ℂ] E)):=
  inclusionInDoubleDual ℂ (E →L[ℂ] E) 1
 change L1 ψ=L2 ψ
 have e:cG E<=LinearMap.ker (L1-L2).toLinearMap:=by
  rw[cG,Submodule.span_le]
  rintro φ ⟨x,y,rfl⟩
  simp only[pO,i5,lK,
   iQ,lF,jD,L1,L2,qR]
  exact n5 d h F G g x y
 have a:IsClosed (LinearMap.ker (L1-L2).toLinearMap:Set (StrongDual ℂ (E →L[ℂ] E))):=by
  have:(LinearMap.ker (L1-L2).toLinearMap:Set (StrongDual ℂ (E →L[ℂ] E))) =
   (L1-L2) ⁻¹' {(0:ℂ)}:=by
   ext φ
   simp
  rw[this]
  exact isClosed_singleton.preimage (L1-L2).continuous
 have c:(cG E).topologicalClosure<=LinearMap.ker (L1-L2).toLinearMap:=
  Submodule.topologicalClosure_minimal (cG E) e a
 have b:=c f
 simp only[i5,lK,iQ,
  lF,jD]at b
 exact b
theorem j2
 {E:Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (b:Surjective (inclusionInDoubleDual ℂ E))
 (h:IsDedekindFiniteMonoid (E →L[ℂ] E))
 (χ:StrongDual ℂ (E →L[ℂ] E))
 (e:χ 1=1)
 (K:Submodule ℂ (E →L[ℂ] E))
 (g:∀A B:E →L[ℂ] E,χ A=0->χ B=0->A*B∈K)
 (a:∀φ:StrongDual ℂ (E →L[ℂ] E),
  ∃ψ∈(cG E).topologicalClosure,
   ∃η:StrongDual ℂ (E →L[ℂ] E),(∀k∈K,η k=0)/\φ=ψ+η) :
 BidualDedekindFinite (E →L[ℂ] E):=by
 intro F G c φ
 rcases a φ with ⟨ψ,f,η,d,rfl⟩
 have j:arensValue G F ψ=ψ 1:=
  n6 b h F G c f
 have i:arensValue G F η=η 1:=by
  rw[pN χ e K g η d F G]
  exact c η
 change yI G F (ψ+η)=(ψ+η) 1
 rw[c6,mM,lG,qR,qR,j,i]
theorem iK
 {E:Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
 (b:Surjective (inclusionInDoubleDual ℂ E))
 (g:IsDedekindFiniteMonoid (E →L[ℂ] E))
 (χ:StrongDual ℂ (E →L[ℂ] E))
 (d:χ 1=1) (e:∀A B:E →L[ℂ] E,χ (A*B)=χ A*χ B)
 (a:∀φ:StrongDual ℂ (E →L[ℂ] E),
  ∃ψ∈(cG E).topologicalClosure,∃c:ℂ,φ=ψ+c•χ) :
 BidualDedekindFinite (E →L[ℂ] E):=by
 refine j2 b g χ d
  (LinearMap.ker χ.toLinearMap) ?_ ?_
 ·intro A B hA _
  simp[e,hA]
 ·intro φ
  rcases a φ with ⟨ψ,f,c,rfl⟩
  refine⟨ψ,f,c•χ,?_,rfl⟩
  intro k hk
  simp only[i5,lK]at hk
  simp[hk]
theorem fG {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 (a:¬ FiniteDimensional ℂ E) :
 ¬ IsCompactOperator (ContinuousLinearMap.id ℂ E:E->E):=by
 intro c
 have hc:IsCompact (closure ((ContinuousLinearMap.id ℂ E:E->E) '' Metric.closedBall 0 1)):=
  (bH
   (ContinuousLinearMap.id ℂ E).toLinearMap fY).mp c
 have b:((ContinuousLinearMap.id ℂ E:E->E) '' Metric.closedBall 0 1)=Metric.closedBall 0 1:=by
  simp
 rw[b,Metric.isClosed_closedBall.closure_eq]at hc
 exact a (FiniteDimensional.of_isCompact_closedBall ℂ fY hc)
lemma pow_mul_pow_eq_one {M:Type*}[Monoid M]{a b:M}(c:a*b=1):
 ∀n:ℕ,a^n*b^n=1
 | 0=>by simp
 | n+1=>by
  rw[gY,lJ,dI,<-dI a b,c,bS]
  exact pow_mul_pow_eq_one c n
lemma rS {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 {S T:E →L[ℂ] E} (k:S*T=1) :
 IsClosed (LinearMap.range T.toLinearMap:Set E):=by
 have i:∀x:E,‖x‖<=‖S‖*‖T x‖:=by
  intro x
  have hx:S (T x)=x:=by
   change (S*T) x=(1:E →L[ℂ] E) x
   rw[k]
  calc
   ‖x‖=‖S (T x)‖:=by rw[hx]
   _<=‖S‖*‖T x‖:=S.le_opNorm (T x)
 rw[<-isSeqClosed_iff_isClosed]
 intro u y p f
 have g:∀n,∃x:E,T x=u n:=λn=>p n
 choose v d using g
 have a:CauchySeq v:=by
  rw[eT]
  intro ε e
  have c:CauchySeq u:=f.cauchySeq
  rw[eT]at c
  have b:0<‖S‖+1:=by positivity
  rcases c (ε/(‖S‖+1)) (oV e b) with ⟨N,r⟩
  refine⟨N,λm hm n q=>?_⟩
  rw[bX]
  have o:‖T (v m-v n)‖<ε/(‖S‖+1):=by
   have h:T (v m-v n)=u m-u n:=by
    rw[d4,d m,d n]
   rw[h,<-bX]
   exact r m hm n q
  calc
   ‖v m-v n‖<=‖S‖*‖T (v m-v n)‖:=i (v m-v n)
   _<=(‖S‖+1)*‖T (v m-v n)‖:=by
    gcongr
    linarith
   _<(‖S‖+1)*(ε/(‖S‖+1)):=by
    gcongr
   _=ε:=tX ε (qG b)
 rcases d7 a with ⟨x,hx⟩
 have j:Tendsto (λn=>T (v n)) atTop (nhds (T x)):=
  (T.continuous.tendsto x).comp hx
 have l:T x=y:=by
  apply d8 j
  simpa only[d] using f
 exact⟨x,l⟩
theorem o4 {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 {S K:E →L[ℂ] E} (hK:IsCompactOperator (K:E->E))
 (X:S*(1+K)=1) :
 Surjective (1+K:E →L[ℂ] E):=by
 let T:E →L[ℂ] E:=1+K
 have w:S*T=1:=X
 have d:∀n:ℕ,Injective (T^n):=by
  intro n x1 x2 h0
  have h1:(S^n) ((T^n) x1)=x1:=by
   change (S^n*T^n) x1=(1:E →L[ℂ] E) x1
   rw[pow_mul_pow_eq_one w n]
  have Z:(S^n) ((T^n) x2)=x2:=by
   change (S^n*T^n) x2=(1:E →L[ℂ] E) x2
   rw[pow_mul_pow_eq_one w n]
  rw[<-h1,<-Z,h0]
 by_contra a
 rw[Surjective]at a
 push Not at a
 rcases a with ⟨v0,Q⟩
 let R:ℕ->Submodule ℂ E:=λn=>LinearMap.range (T^n).toLinearMap
 have b:∀{m n:ℕ},m<=n->R n<=R m:=by
  intro m n h y j
  rcases j with ⟨z,rfl⟩
  obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  refine⟨(T^k) z,?_⟩
  change (T^m*T^k) z=(T^(m+k)) z
  rw[<-uZ]
 have f:∀n:ℕ,IsClosed (R n:Set E):=λn=>
  rS (pow_mul_pow_eq_one w n)
 have e:∀n:ℕ,∃x:R n,(x:E)∉R (n+1):=by
  intro n
  refine⟨⟨(T^n) v0,⟨v0,rfl⟩⟩,?_⟩
  rintro⟨z,r⟩
  have Y:(T^n) (T z)=(T^n) v0:=by
   change (T^n*T) z=(T^n) v0
   rw[<-gY]
   exact r
  have W:T z=v0:=d n Y
  exact Q z W
 have p:∀n:ℕ,∃x:E,x∈R n/\‖x‖<=3/\∀y∈R (n+1),1<=‖x-y‖:=by
  intro n
  let Rn:Type u:=R n
  let F:Submodule ℂ Rn:=(R (n+1)).comap (R n).subtype
  have g:IsClosed (F:Set Rn):=
   (f (n+1)).preimage cR
  have O:∃x:Rn,x∉F:=by
   rcases e n with ⟨x,hx⟩
   exact⟨x,hx⟩
  have hc:(1:ℝ)<‖(2:ℂ)‖:=by norm_num
  have I:‖(2:ℂ)‖<(3:ℝ):=by norm_num
  rcases riesz_lemma_of_norm_lt hc I g O with ⟨x0,l,o⟩
  refine⟨x0.1,x0.2,l,λy j=>?_⟩
  have B:y∈R n:=b (kU n) j
  exact o ⟨y,B⟩ j
 choose x v s t using p
 have C:∀m n:ℕ,m<n->1<=‖K (x m)-K (x n)‖:=by
  intro m n h
  have H:T (x m)∈R (m+1):=by
   rcases v m with ⟨z,r⟩
   refine⟨z,?_⟩
   change (T^(m+1)) z=T (x m)
   rw[lJ]
   exact cD T r
  have P:x n∈R (m+1):=b h (v n)
  have G:T (x n)∈R (m+1):=by
   rcases v n with ⟨z,r⟩
   have:T (x n)∈R (n+1):=by
    refine⟨z,?_⟩
    change (T^(n+1)) z=T (x n)
    rw[lJ]
    exact cD T r
   exact b (Nat.le_succ_of_le h) this
  have j:T (x m)-T (x n)+x n∈R (m+1):=
   (R (m+1)).add_mem ((R (m+1)).sub_mem H G) P
  have V:K (x m)-K (x n)=-(x m-(T (x m)-T (x n)+x n)):=by
   have M:K (x m)=T (x m)-x m:=by
    change K (x m)=(x m+K (x m))-x m
    abel
   have J:K (x n)=T (x n)-x n:=by
    change K (x n)=(x n+K (x n))-x n
    abel
   rw[M,J]
   abel
  rw[V,iU]
  exact t m _ j
 have A:IsCompact (closure ((K:E->E) '' Metric.closedBall 0 3)):=
  (bH K.toLinearMap (by norm_num:(0:ℝ)<3)).mp hK
 have D:∀n:ℕ,K (x n)∈closure ((K:E->E) '' Metric.closedBall 0 3):=by
  intro n
  apply k6
  exact⟨x n,by simpa [cA,dL] using s n,rfl⟩
 rcases A.isSeqCompact D with ⟨z,_,φ,i,q⟩
 have c:CauchySeq (λn=>K (x (φ n))):=q.cauchySeq
 rw[eT]at c
 rcases c 1 fY with ⟨N,hN⟩
 have U:φ N<φ (N+1):=i (jV N)
 have h1:1<=‖K (x (φ N))-K (x (φ (N+1)))‖:=C (φ N) (φ (N+1)) U
 have Z:‖K (x (φ N))-K (x (φ (N+1)))‖<1:=by
  rw[<-bX]
  exact hN N (le_refl N) (N+1) (kU N)
 linarith
theorem kD {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 (k:¬ FiniteDimensional ℂ E)
 (b:∀T:E →L[ℂ] E,∃c:ℂ,IsCompactOperator ((T-c•(1:E →L[ℂ] E)):E->E)) :
 IsDedekindFiniteMonoid (E →L[ℂ] E):=by
 refine⟨λ{S T} f=>?_⟩
 rcases b S with ⟨cS,q⟩
 rcases b T with ⟨cT,i⟩
 let KS:E →L[ℂ] E:=S-cS•1
 let KT:E →L[ℂ] E:=T-cT•1
 have r:S=cS•1+KS:=by simp[KS]
 have o:T=cT•1+KT:=by simp[KT]
 have d:cT≠0:=by
  intro n
  have e:IsCompactOperator (T:E->E):=by
   simpa [n] using i
  have g:IsCompactOperator ((1:E →L[ℂ] E):E->E):=by
   rw[<-f]
   exact e.clm_comp S
  exact fG k g
 have j:(cT•S)*(1+cT⁻¹•KT)=1:=by
  have m:T=cT•(1+cT⁻¹•KT):=by
   rw[sW,e7,iL d,eQ,<-o]
  calc
   (cT•S)*(1+cT⁻¹•KT)
    = S*(cT•(1+cT⁻¹•KT)):=by
     rw[jI,n8]
   _=S*T:=by rw[<-m]
   _=1:=f
 have p:IsCompactOperator ((cT⁻¹•KT:E →L[ℂ] E):E->E):=
  i.smul cT⁻¹
 have h:Surjective (1+cT⁻¹•KT:E →L[ℂ] E):=
  o4 p j
 have a:Surjective T:=by
  intro y
  rcases h (cT⁻¹•y) with ⟨x,hx⟩
  refine⟨x,?_⟩
  have m:T x=cT•((1+cT⁻¹•KT) x):=by
   have:T=cT•(1+cT⁻¹•KT):=by
    rw[sW,e7,iL d,eQ,<-o]
   rw[this]
   rfl
  rw[m,hx,e7,iL d,eQ]
 ext y
 rcases a y with ⟨x,rfl⟩
 have l:S (T x)=x:=by
  change (S*T) x=(1:E →L[ℂ] E) x
  rw[f]
 change T (S (T x))=T x
 rw[l]
theorem sM {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] :
 IsClosed {T:E →L[ℂ] E | IsCompactOperator (T:E->E)}:=by
 rw[<-closure_subset_iff_isClosed]
 intro T i
 change IsCompactOperator (T.toLinearMap:E->E)
 rw[bH T.toLinearMap fY]
 rw[isCompact_iff_totallyBounded_isComplete]
 refine⟨?_,lS.isComplete⟩
 apply TotallyBounded.closure
 rw[sP]
 intro ε m
 rw[f6]at i
 rcases i (ε/3) (by positivity) with ⟨K,l,h⟩
 have j:IsCompact (closure ((K:E->E) '' Metric.closedBall 0 1)):=
  (bH K.toLinearMap fY).mp l
 have a:TotallyBounded ((K:E->E) '' Metric.closedBall 0 1):=
  j.totallyBounded.subset k6
 rw[sP]at a
 rcases a (ε/3) (by positivity) with ⟨t,b,c⟩
 refine⟨t,b,?_⟩
 rintro _ ⟨x,hx,rfl⟩
 have f:K x∈⋃ y∈t,Metric.ball y (ε/3):=c ⟨x,hx,rfl⟩
 simp only[jL,uB]at f ⊢
 rcases f with ⟨y,g,k⟩
 refine⟨y,g,?_⟩
 have n:‖x‖<=1:=by simpa [cA,dL] using hx
 have e:dist (T x) (K x)<ε/3:=by
  rw[bX]
  have d:‖T-K‖<ε/3:=by simpa [bX] using h
  calc
   ‖T x-K x‖=‖(T-K) x‖:=rfl
   _<=‖T-K‖*‖x‖:=(T-K).le_opNorm x
   _<=‖T-K‖*1:=by gcongr
   _=‖T-K‖:=gZ _
   _<ε/3:=d
 calc
  dist (T x) y<=dist (T x) (K x)+dist (K x) y:=wH _ _ _
  _<ε/3+ε/3:=kG e k
  _<ε:=by linarith
theorem l9 {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 (n:¬ FiniteDimensional ℂ E)
 (l:∀T:E →L[ℂ] E,∃c:ℂ,IsCompactOperator ((T-c•(1:E →L[ℂ] E)):E->E)) :
 ∃χ:StrongDual ℂ (E →L[ℂ] E),
  χ 1=1/\(∀A B:E →L[ℂ] E,χ (A*B)=χ A*χ B) /\
  (∀T:E →L[ℂ] E,χ T=0↔IsCompactOperator (T:E->E)):=by
 have t:∀(T:E →L[ℂ] E) (c1 c2:ℂ),
  IsCompactOperator ((T-c1•(1:E →L[ℂ] E)):E->E) ->
  IsCompactOperator ((T-c2•(1:E →L[ℂ] E)):E->E)->c1=c2:=by
  intro T c1 c2 P O
  by_contra D
  have w:IsCompactOperator ((((c2-c1)•(1:E →L[ℂ] E)):E →L[ℂ] E):E->E):=by
   have a:(c2-c1)•(1:E →L[ℂ] E)=(T-c1•1)+(-1:ℂ)•(T-c2•1):=by
    rw[oD,jO,e7]
    simp only[neg_mul,bS,vQ,eQ]
    abel
   rw[a]
   exact P.add (O.smul (-1:ℂ))
  have y:c2-c1≠0:=sub_ne_zero.mpr (o1 D)
  have F:IsCompactOperator ((1:E →L[ℂ] E):E->E):=by
   have a:(1:E →L[ℂ] E)=(c2-c1)⁻¹•((c2-c1)•(1:E →L[ℂ] E)):=by
    rw[e7,cO y,eQ]
   rw[a]
   exact w.smul (c2-c1)⁻¹
  exact fG n F
 let f:(E →L[ℂ] E)->ℂ:=λT=>Classical.choose (l T)
 have j:∀T:E →L[ℂ] E,IsCompactOperator ((T-f T•(1:E →L[ℂ] E)):E->E):=
  λT=>eM (l T)
 have b:∀(T:E →L[ℂ] E) (c:ℂ),
  IsCompactOperator ((T-c•(1:E →L[ℂ] E)):E->E)->f T=c:=
  λT c hc=>t T (f T) c (j T) hc
 have g:f 1=1:=by
  apply b 1 1
  simp only[eQ,jN]
  exact uN
 have h:∀A B:E →L[ℂ] E,f (A+B)=f A+f B:=by
  intro A B
  apply b (A+B) (f A+f B)
  have a:(⇑(A+B)-(f A+f B)•⇑(1:E →L[ℂ] E)) =
   ⇑(A-f A•(1:E →L[ℂ] E))+⇑(B-f B•(1:E →L[ℂ] E)):=by
   ext x
   simp only[lF,lG,iY,mM,iQ,
    g7,add_smul]
   abel
  rw[a]
  exact (j A).add (j B)
 have e:∀(c:ℂ) (A:E →L[ℂ] E),f (c•A)=c*f A:=by
  intro c A
  apply b (c•A) (c*f A)
  have a:(⇑(c•A)-(c*f A)•⇑(1:E →L[ℂ] E)) =
   c•⇑(A-f A•(1:E →L[ℂ] E)):=by
   ext x
   simp only[lF,iY,iQ,g7,
    jO,e7]
  rw[a]
  exact (j A).smul c
 have o:∀A B:E →L[ℂ] E,f (A*B)=f A*f B:=by
  intro A B
  apply b (A*B) (f A*f B)
  have a:(⇑(A*B)-(f A*f B)•⇑(1:E →L[ℂ] E)) =
   f A•⇑(B-f B•(1:E →L[ℂ] E))+(⇑(A-f A•(1:E →L[ℂ] E))∘⇑B):=by
   ext x
   simp only[lF,lG,iY,Function.comp_apply,
    iQ,g7,mul_apply_eq_comp,
    one_apply_eq_self,jO,e7]
   abel
  rw[a]
  exact ((j B).smul (f A)).add ((j A).comp_clm B)
 have d:∀T:E →L[ℂ] E,f T=0↔IsCompactOperator (T:E->E):=by
  intro T
  constructor
  ·intro s
   simpa [s] using j T
  ·intro N
   apply b T 0
   simpa using N
 have i:IsOpen {T:E →L[ℂ] E | IsCompactOperator (T:E->E)}ᶜ:=
  sM.isOpen_compl
 have v:(1:E →L[ℂ] E)∈{T:E →L[ℂ] E | IsCompactOperator (T:E->E)}ᶜ:=
  fG n
 rw[Metric.isOpen_iff]at i
 rcases i 1 v with ⟨r,I,m⟩
 let fLin:(E →L[ℂ] E) →ₗ[ℂ] ℂ:=
  {
   toFun:=f
   map_add':=h
   map_smul':=e }
 have p:∀T:E →L[ℂ] E,‖fLin T‖<=r⁻¹*‖T‖:=by
  intro T
  by_cases s:f T=0
  ·simp only[fLin,LinearMap.coe_mk,AddHom.coe_mk,s,iE]
   positivity
  ·let K:E →L[ℂ] E:=1-(f T)⁻¹•T
   have G:f K=0:=by
    simp only[K]
    have:f (1+(-(f T)⁻¹)•T)=f 1+(-(f T)⁻¹)*f T:=by
     rw[h,e]
    have C:1-(f T)⁻¹•T=1+(-(f T)⁻¹)•T:=by
     rw[vQ,uX]
    rw[C,this,g,neg_mul,cO s,add_neg_cancel]
   have H:IsCompactOperator (K:E->E):=(d K).mp G
   have k:K∉Metric.ball (1:E →L[ℂ] E) r:=λz=>m z H
   rw[uB,not_lt,bX]at k
   have q:‖K-1‖=‖f T‖⁻¹*‖T‖:=by
    have a:K-1=(-(f T)⁻¹)•T:=by
     simp only[K,vQ]
     abel
    rw[a,bY,iU,mQ]
   rw[q]at k
   have M:0<‖f T‖:=k9.mpr s
   have J:r*‖f T‖<=‖T‖:=by
    calc
     r*‖f T‖<=(‖f T‖⁻¹*‖T‖)*‖f T‖:=by gcongr
     _=‖T‖:=by field_simp
   calc
    ‖fLin T‖=‖f T‖:=rfl
    _=r⁻¹*(r*‖f T‖):=by field_simp
    _<=r⁻¹*‖T‖:=by gcongr
 let χ:StrongDual ℂ (E →L[ℂ] E):=fLin.mkContinuous r⁻¹ p
 exact⟨χ,g,o,d⟩
private lemma uE {n:ℕ}(L:(Fin n->ℂ) →L[ℝ] ℝ):
 ∃c:Fin n->ℂ,∀z:Fin n->ℂ,L z=∑i:Fin n,(c i*z i).re:=by
 let c:Fin n->ℂ:=λi=>
  (L (Pi.single i (1:ℂ)):ℂ)-Complex.I*(L (Pi.single i Complex.I):ℂ)
 refine⟨c,λz=>?_⟩
 have a:z=∑i:Fin n,
  (((z i).re:ℝ)•(Pi.single i (1:ℂ):Fin n->ℂ) +
   ((z i).im:ℝ)•(Pi.single i Complex.I:Fin n->ℂ)):=by
  ext j
  simp only[tQ,lG,iY,sC,
   Pi.single_apply,aP,mul_ite,mul_zero,gZ,
   Finset.sum_ite_eq,Finset.mem_univ,ite_true,nU]
 conv_lhs=>rw[a]
 rw[eI]
 refine aE rfl λi _=>?_
 rw[c6,L.map_smul,L.map_smul]
 simp only[c,aO,Complex.mul_re,qU,Complex.sub_im,
  gP,Complex.ofReal_im,Complex.I_re,Complex.I_im,
  Complex.mul_im]
 ring
theorem Bf {E:Type u}[NormedAddCommGroup E][NormedSpace ℂ E]
 (F:StrongDual ℂ (StrongDual ℂ E)) {n:ℕ} (g:Fin n->StrongDual ℂ E)
 {ε:ℝ} (s:0<ε) :
 ∃x:E,‖x‖<=‖F‖+ε/\∀i:Fin n,‖g i x-F (g i)‖<=ε:=by
 let R:ℝ:=‖F‖+ε/2
 have b:0<R:=add_pos_of_nonneg_of_pos (aH F) (half_pos s)
 let Φ:E →L[ℝ] (Fin n->ℂ):=
  ContinuousLinearMap.pi (λi=>(g i).restrictScalars ℝ)
 let t:Set (Fin n->ℂ):=closure (Φ '' Metric.closedBall (0:E) R)
 let w:Fin n->ℂ:=λi=>F (g i)
 have v:w∈t:=by
  by_contra l
  have p:Convex ℝ t:=
   ((convex_closedBall (0:E) R).linear_image Φ.toLinearMap).closure
  have f:IsClosed t:=lS
  rcases geometric_hahn_banach_point_closed p f l with ⟨L,u,Q,z⟩
  have N:(0:Fin n->ℂ)∈t:=by
   apply k6
   refine⟨0,?_,?_⟩
   ·simp[cA,le_of_lt b]
   ·ext i
    simp[Φ]
  have k:u<0:=by
   have:=z 0 N
   simpa using this
  have J:0 < -u:=neg_pos.mpr k
  rcases uE (-L) with ⟨c,hc⟩
  let ψ:StrongDual ℂ E:=∑i:Fin n,c i•g i
  have A:∀x:E,(ψ x).re=-L (Φ x):=by
   intro x
   have r:-L (Φ x)=∑i:Fin n,(c i*Φ x i).re:=by
    simpa using hc (Φ x)
   rw[r]
   have q:ψ x=∑i:Fin n,c i*g i x:=by
    simp[ψ,aO]
   rw[q,nM]
   rfl
  have B:(F ψ).re=-L w:=by
   have r:-L w=∑i:Fin n,(c i*w i).re:=by
    simpa using hc w
   rw[r]
   have q:F ψ=∑i:Fin n,c i*F (g i):=by
    simp[ψ,eI,aY,aO]
   rw[q,nM]
  have D:‖ψ‖<=(-u)/R:=by
   apply bT ψ (by positivity)
   intro x
   by_cases j:x=0
   ·simp[j]
   ·by_cases a:ψ x=0
    ·simp only[a,iE]
     positivity
    ·let θ:ℂ:=((‖ψ x‖:ℝ):ℂ)/ψ x
     have d:‖θ‖=1:=by
      simp[θ,aF,tI (oF.mpr a)]
     let x':E:=(R/‖x‖:ℝ)•(θ•x)
     have e:‖x'‖<=R:=by
      rw[bY,bY,d,bS,aG (by positivity)]
      rw[kE _ (oF.mpr j)]
     have C:Φ x'∈t:=
      k6 ⟨x',by simpa [cA,dL] using e,rfl⟩
     have K:=z (Φ x') C
     have I:(ψ x').re=(R/‖x‖)*‖ψ x‖:=by
      have m:ψ x'=((R/‖x‖:ℝ):ℂ)*(θ*ψ x):=by
       simp[x',aY,sC]
      rw[m]
      have h:θ*ψ x=((‖ψ x‖:ℝ):ℂ):=by
       simp[θ,kE _ a]
      rw[h]
      simp
     have P:(R/‖x‖)*‖ψ x‖<=-u:=by
      rw[<-I,A x']
      linarith
     have O:0<‖x‖:=k9.mpr j
     calc
      ‖ψ x‖=(‖x‖/R)*((R/‖x‖)*‖ψ x‖):=by field_simp
      _<=(‖x‖/R)*(-u):=by gcongr
      _=(-u)/R*‖x‖:=by ring
  have G:-u<‖F‖*((-u)/R):=by
   calc
    -u < -L w:=by linarith
    _=(F ψ).re:=B.symm
    _<=‖F ψ‖:=eP (F ψ)
    _<=‖F‖*‖ψ‖:=F.le_opNorm ψ
    _<=‖F‖*((-u)/R):=by gcongr
  have S:‖F‖*((-u)/R)<=-u:=by
   have K:‖F‖<=R:=by dsimp [R];linarith
   have M:0<=(-u)/R:=by positivity
   calc
    ‖F‖*((-u)/R)<=R*((-u)/R):=by gcongr
    _=-u:=tX (-u) (qG b)
  linarith
 rw[f6]at v
 rcases v ε s with ⟨y,⟨x,hx,rfl⟩,o⟩
 refine⟨x,?_,?_⟩
 ·have H:‖x‖<=R:=by simpa [cA,dL] using hx
  dsimp [R]at H
  linarith
 ·intro i
  have r:dist (Φ x i) (w i)<=dist (Φ x) w:=dist_le_pi_dist (Φ x) w i
  have q:dist (Φ x) w<ε:=by rw[dist_comm];exact o
  have T:‖g i x-F (g i)‖=dist (Φ x i) (w i):=by
   rw[bX]
   rfl
  linarith
theorem tT {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [UniformConvexSpace E] :
 Surjective (inclusionInDoubleDual ℂ E):=by
 classical
 intro F
 by_cases ha:F=0
 ·refine⟨0,?_⟩
  subst ha
  ext f
  simp
 suffices Z:∀F0:StrongDual ℂ (StrongDual ℂ E),‖F0‖=1 ->
  ∃x:E,inclusionInDoubleDual ℂ E x=F0 by
  have Y:‖F‖≠0:=by
   intro h
   apply ha
   ext g
   have I:=F.le_opNorm g
   rw[h,zero_mul]at I
   exact norm_le_zero_iff.mp I
  let c:ℂ:=(‖F‖:ℂ)
  have X:c≠0:=kV.mpr Y
  have U:‖c⁻¹•F‖=1:=by
   have hG:0<‖F‖:=lt_of_le_of_ne (aH F) (o1 Y)
   have q:‖c‖=‖F‖:=by
    simp[c,aF,aG (aH F)]
   apply dY
   ·apply bT _ cK
    intro g
    change ‖c⁻¹*F g‖<=1*‖g‖
    rw[d1,mQ,q,bS]
    calc
     ‖F‖⁻¹*‖F g‖<=‖F‖⁻¹*(‖F‖*‖g‖):=by gcongr;exact F.le_opNorm g
     _=‖g‖:=by field_simp
   ·have I:‖F‖<=‖F‖*‖c⁻¹•F‖:=by
     apply bT F (by positivity)
     intro g
     have a:F g=c*((c⁻¹•F) g):=by
      change F g=c*(c⁻¹*F g)
      rw[<-dI,iL X,bS]
     rw[a,d1,q]
     calc
      ‖F‖*‖(c⁻¹•F) g‖<=‖F‖*(‖c⁻¹•F‖*‖g‖):=by
       gcongr
       exact (c⁻¹•F).le_opNorm g
      _=‖F‖*‖c⁻¹•F‖*‖g‖:=by ring
    nlinarith
  rcases Z (c⁻¹•F) U with ⟨x0,ho⟩
  refine⟨c•x0,?_⟩
  rw[aY,ho,e7,iL X,eQ]
 intro F0 M
 let C:Finset (StrongDual ℂ E)->ℝ->Set E:=λS η=>
  {x:E | ‖x‖<=1+η/\∀f∈S,‖f x-F0 f‖<=η}
 have d:∀(S:Finset (StrongDual ℂ E)) (η:ℝ),0<η->(C S η).Nonempty:=by
  intro S η hη
  let e:=S.equivFin
  let g:Fin S.card->StrongDual ℂ E:=λi=>(e.symm i).1
  rcases Bf F0 g hη with ⟨x,O,hl⟩
  refine⟨x,?_,?_⟩
  ·simpa [M] using O
  ·intro f L
   have:=hl (e ⟨f,L⟩)
   simpa [g] using this
 have h6:∀ε:ℝ,0<ε->∃(f1:StrongDual ℂ E) (η:ℝ),0<η /\
  ∀x∈C {f1} η,∀y∈C {f1} η,‖x-y‖<=ε:=by
  intro ε w
  rcases @n7 E _ _ (ε/4) (by positivity) with ⟨δ,hg,hB⟩
  let η:ℝ:=min (min (1/16:ℝ) (δ/16)) (ε/32)
  have b:0<η:=by positivity
  have hI:η<=1/16:=bD (dE _ _) (dE _ _)
  have hE:η<=δ/16:=bD (dE _ _) (cU _ _)
  have hD:η<=ε/32:=cU _ _
  have hA:∃f0:StrongDual ℂ E,(1-η)*‖f0‖<‖F0 f0‖:=by
   by_contra T
   push Not at T
   have I:‖F0‖<=1-η:=bT F0 (by linarith) T
   linarith
  rcases hA with ⟨f0,hw⟩
  have h5:f0≠0:=by
   intro h0
   simp[h0]at hw
  have K:0<‖f0‖:=k9.mpr h5
  let f1:StrongDual ℂ E:=((‖f0‖⁻¹:ℝ):ℂ)•f0
  have j:‖f1‖=1:=by
   rw[bY,aF,aG (by positivity),
    cO (qG K)]
  have hH:1-η<‖F0 f1‖:=by
   have l:‖F0 f1‖=‖f0‖⁻¹*‖F0 f0‖:=by
    rw[aY,bY,aF,aG (by positivity)]
   rw[l]
   calc
    1-η=‖f0‖⁻¹*((1-η)*‖f0‖):=by field_simp
    _<‖f0‖⁻¹*‖F0 f0‖:=by gcongr
  refine⟨f1,η,b,λx hx y hy=>?_⟩
  have hL:‖x‖<=1+η:=hx.1
  have hJ:‖y‖<=1+η:=hy.1
  have hu:‖f1 x-F0 f1‖<=η:=hx.2 f1 (sQ f1)
  have ht:‖f1 y-F0 f1‖<=η:=hy.2 f1 (sQ f1)
  have hM:1-2*η<=‖x‖:=by
   have l:‖F0 f1‖-η<=‖f1 x‖:=by
    have:=lM (F0 f1) (f1 x)
    rw[fH]at this
    linarith
   have B:‖f1 x‖<=‖x‖:=by
    calc
     ‖f1 x‖<=‖f1‖*‖x‖:=f1.le_opNorm x
     _=‖x‖:=by rw[j,bS]
   linarith
  have hK:1-2*η<=‖y‖:=by
   have l:‖F0 f1‖-η<=‖f1 y‖:=by
    have:=lM (F0 f1) (f1 y)
    rw[fH]at this
    linarith
   have B:‖f1 y‖<=‖y‖:=by
    calc
     ‖f1 y‖<=‖f1‖*‖y‖:=f1.le_opNorm y
     _=‖y‖:=by rw[j,bS]
   linarith
  have t:0<‖x‖:=by linarith
  have s:0<‖y‖:=by linarith
  have hF:2-4*η<=‖x+y‖:=by
   have hP:‖f1 (x+y)-(2:ℂ)*F0 f1‖<=2*η:=by
    have a:f1 (x+y)-(2:ℂ)*F0 f1=(f1 x-F0 f1)+(f1 y-F0 f1):=by
     rw[c6];ring
    rw[a]
    calc
     ‖(f1 x-F0 f1)+(f1 y-F0 f1)‖<=‖f1 x-F0 f1‖+‖f1 y-F0 f1‖:=
      bR _ _
     _<=η+η:=bC hu ht
     _=2*η:=by ring
   have l:2*‖F0 f1‖-2*η<=‖f1 (x+y)‖:=by
    have B:=lM ((2:ℂ)*F0 f1) (f1 (x+y))
    rw[fH,d1,Complex.norm_ofNat]at B
    linarith
   have B:‖f1 (x+y)‖<=‖x+y‖:=by
    calc
     ‖f1 (x+y)‖<=‖f1‖*‖x+y‖:=f1.le_opNorm (x+y)
     _=‖x+y‖:=by rw[j,bS]
   linarith
  let u:E:=(‖x‖⁻¹:ℝ)•x
  let v:E:=(‖y‖⁻¹:ℝ)•y
  have Q:‖u‖=1:=by
   rw[bY,aG (by positivity),cO (qG t)]
  have P:‖v‖=1:=by
   rw[bY,aG (by positivity),cO (qG s)]
  have hR:‖u-x‖<=2*η:=by
   have a:u-x=(‖x‖⁻¹-1:ℝ)•x:=by
    rw[oD,eQ]
   rw[a,bY,dV]
   have l:|‖x‖⁻¹-1| *‖x‖=|1-‖x‖|:=by
    calc
     |‖x‖⁻¹-1| *‖x‖=|‖x‖⁻¹-1| *|‖x‖|:=by rw[kH t]
     _=|(‖x‖⁻¹-1)*‖x‖|:=(oY _ _).symm
     _=|1-‖x‖|:=by rw[uW,cO (qG t),bS]
   rw[l,abs_le]
   constructor<;>linarith
  have hQ:‖v-y‖<=2*η:=by
   have a:v-y=(‖y‖⁻¹-1:ℝ)•y:=by
    rw[oD,eQ]
   rw[a,bY,dV]
   have l:|‖y‖⁻¹-1| *‖y‖=|1-‖y‖|:=by
    calc
     |‖y‖⁻¹-1| *‖y‖=|‖y‖⁻¹-1| *|‖y‖|:=by rw[kH s]
     _=|(‖y‖⁻¹-1)*‖y‖|:=(oY _ _).symm
     _=|1-‖y‖|:=by rw[uW,cO (qG s),bS]
   rw[l,abs_le]
   constructor<;>linarith
  have he:2-δ<‖u+v‖:=by
   have hO:‖x+y‖<=‖u+v‖+‖u-x‖+‖v-y‖:=by
    have a:x+y=(u+v)+(-(u-x))+(-(v-y)):=by abel
    calc
     ‖x+y‖=‖(u+v)+(-(u-x))+(-(v-y))‖:=by rw[a]
     _<=‖(u+v)+(-(u-x))‖+‖-(v-y)‖:=bR _ _
     _<=‖u+v‖+‖-(u-x)‖+‖-(v-y)‖:=by linarith[bR (u+v) (-(u-x))]
     _=‖u+v‖+‖u-x‖+‖v-y‖:=by rw[iU,iU]
   linarith
  have hd:‖u-v‖<ε/4:=by
   by_contra h9
   push Not at h9
   have:=hB Q P h9
   linarith
  have a:x-y=(-(u-x))+(u-v)+(v-y):=by abel
  calc
   ‖x-y‖=‖(-(u-x))+(u-v)+(v-y)‖:=by rw[a]
   _<=‖(-(u-x))+(u-v)‖+‖v-y‖:=bR _ _
   _<=‖-(u-x)‖+‖u-v‖+‖v-y‖:=by linarith[bR (-(u-x)) (u-v)]
   _=‖u-x‖+‖u-v‖+‖v-y‖:=by rw[iU]
   _<=ε:=by linarith
 have h4:∀n:ℕ,∃(f1:StrongDual ℂ E) (η:ℝ),0<η /\
  ∀x∈C {f1} η,∀y∈C {f1} η,‖x-y‖<=1/(n+1:ℝ):=
  λn=>h6 (1/(n+1:ℝ)) (by positivity)
 choose fSeq ηSeq b p using h4
 let S:ℕ->Finset (StrongDual ℂ E):=λn=>(range (n+1)).image fSeq
 let r:ℕ->ℝ:=Nat.rec (min 1 (ηSeq 0))
  (λn prev=>min prev (min (1/(n+2:ℝ)) (ηSeq (n+1))))
 have H:∀n:ℕ,0<r n:=by
  intro n
  induction n with
  | zero=>exact lt_min fY (b 0)
  | succ n ih=>exact lt_min ih (lt_min (by positivity) (b (n+1)))
 have R:Antitone r:=by
  apply tV
  intro n
  exact dE _ _
 have G:∀n:ℕ,r n<=1/(n+1:ℝ):=by
  intro n
  cases n with
  | zero=>
   simp only[r,wI,dM,div_one]
   exact dE (1:ℝ) (ηSeq 0)
  | succ n=>
   have l:r (n+1)<=min (1/(n+2:ℝ)) (ηSeq (n+1)):=cU _ _
   have B:r (n+1)<=1/(n+2:ℝ):=bD l (dE _ _)
   have h7:((n+1:ℕ):ℝ)+1=(n:ℝ)+2:=by push_cast;ring
   rw[h7]
   exact B
 have J:∀n:ℕ,r n<=ηSeq n:=by
  intro n
  cases n with
  | zero=>exact cU _ _
  | succ n=>exact bD (cU _ _) (cU _ _)
 have o:∀{n m:ℕ},n<=m->C (S m) (r m)⊆C {fSeq n} (ηSeq n):=by
  intro n m h8 x hx
  have hp:r m<=ηSeq n:=bD (R h8) (J n)
  refine⟨by linarith[hx.1],λf L=>?_⟩
  rw[Finset.mem_singleton]at L
  subst L
  have hv:fSeq n∈S m:=
   Finset.mem_image.mpr ⟨n,aS.mpr (dZ h8),rfl⟩
  exact bD (hx.2 (fSeq n) hv) hp
 choose x hx using λn=>d (S n) (r n) (H n)
 have D:CauchySeq x:=by
  rw[eT]
  intro ε w
  obtain⟨N,hN⟩:=oU w
  refine⟨N,λm hm k hk=>?_⟩
  have hr:x m∈C {fSeq N} (ηSeq N):=o hm (hx m)
  have hs:x k∈C {fSeq N} (ηSeq N):=o hk (hx k)
  rw[bX]
  exact fM (p N (x m) hr (x k) hs) hN
 rcases d7 D with ⟨x0,A⟩
 refine⟨x0,?_⟩
 ext g
 change g x0=F0 g
 choose z hz using λn=>d (insert g (S n)) (r n) (H n)
 have hh:Tendsto (λn=>z n) atTop (nhds x0):=by
  rw[gK]at A ⊢
  intro ε w
  rcases A (ε/2) (by positivity) with ⟨N1,hC⟩
  obtain⟨N2,hT⟩:=oU (by positivity:(0:ℝ)<ε/2)
  refine⟨max N1 N2,λn hn=>?_⟩
  have hq:N1<=n:=le_of_max_le_left hn
  have hS:N2<=n:=rH hn
  have hi:z n∈C {fSeq n} (ηSeq n):=by
   apply o (le_refl n)
   refine⟨(hz n).1,λf L=>(hz n).2 f (Finset.mem_insert_of_mem L)⟩
  have hj:x n∈C {fSeq n} (ηSeq n):=o (le_refl n) (hx n)
  have W:dist (z n) (x n)<ε/2:=by
   rw[bX]
   have l:=p n (z n) hi (x n) hj
   have B:1/(n+1:ℝ)<=1/(N2+1:ℝ):=by
    gcongr
   linarith
  have V:dist (x n) x0<ε/2:=hC n hq
  calc
   dist (z n) x0<=dist (z n) (x n)+dist (x n) x0:=wH _ _ _
   _<ε/2+ε/2:=kG W V
   _=ε:=add_halves ε
 have hc:Tendsto (λn=>g (z n)) atTop (nhds (g x0)):=
  (g.continuous.tendsto x0).comp hh
 have hb:Tendsto (λn=>g (z n)) atTop (nhds (F0 g)):=by
  rw[gK]
  intro ε w
  obtain⟨N,hN⟩:=oU w
  refine⟨N,λn hn=>?_⟩
  rw[bX]
  have l:‖g (z n)-F0 g‖<=r n:=(hz n).2 g (uT g (S n))
  have B:r n<=1/(n+1:ℝ):=G n
  have h3:1/(n+1:ℝ)<=1/(N+1:ℝ):=by gcongr
  linarith
 exact d8 hc hb
theorem gF {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 (h:Superreflexive E) :
 Surjective (inclusionInDoubleDual ℂ E):=by
 rcases h with ⟨Y,inst1,inst2,l,⟨e⟩⟩
 have d:CompleteSpace Y:=by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u k
  have j:CauchySeq (λn=>e.symm (u n)):=
   e.symm.toContinuousLinearMap.uniformContinuous.comp_cauchySeq k
  rcases d7 j with ⟨x,hx⟩
  refine⟨e x,?_⟩
  have c:Tendsto (λn=>e (e.symm (u n))) atTop (nhds (e x)):=
   (e.continuous.tendsto x).comp hx
  have b:(λn=>e (e.symm (u n)))=u:=by
   ext n
   simp
  rwa [b]at c
 have a:Surjective (inclusionInDoubleDual ℂ Y):=
  tT
 intro F
 let pullDual:StrongDual ℂ Y →L[ℂ] StrongDual ℂ E:=
  (ContinuousLinearMap.compL ℂ E Y ℂ).flip (e:E →L[ℂ] Y)
 let FY:StrongDual ℂ (StrongDual ℂ Y):=F.comp pullDual
 rcases a FY with ⟨y,i⟩
 refine⟨e.symm y,?_⟩
 ext f
 change f (e.symm y)=F f
 let g:StrongDual ℂ Y:=f.comp (e.symm:Y →L[ℂ] E)
 have c:g y=FY g:=by
  have:=cD (λT=>T g) i
  exact this
 have b:pullDual g=f:=by
  ext x
  simp[pullDual,g]
 simpa [g,FY,b] using c
theorem kB
 {E:Type 0} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 (a:¬ FiniteDimensional ℂ E)
 (g:Superreflexive E)
 (m:HereditarilyIndecomposable E)
 (b:∀T:E →L[ℂ] E,∃c:ℂ,IsCompactOperator ((T-c•(1:E →L[ℂ] E)):E->E))
 (n:∀φ:StrongDual ℂ (E →L[ℂ] E),
  ∃ψ∈(cG E).topologicalClosure,
   ∀K:E →L[ℂ] E,IsCompactOperator (K:E->E)->φ K=ψ K) :
 jA.{u}:=by
 have f:=gF g
 have h:=kD a b
 rcases l9 a b with ⟨χ,d,i,j⟩
 have k:BidualDedekindFinite (E →L[ℂ] E):=by
  refine iK f h χ d i ?_
  intro φ
  rcases n φ with ⟨ψ,l,e⟩
  refine⟨ψ,l,φ 1-ψ 1,?_⟩
  ext T
  have p:IsCompactOperator ((T-χ T•(1:E →L[ℂ] E):E →L[ℂ] E):E->E):=by
   exact (j (T-χ T•(1:E →L[ℂ] E))).mp (by simp[d])
  have o:=e (T-χ T•(1:E →L[ℂ] E)) p
  simp only[d4,aY,aO,mM,g7,
   lG,iY]at o ⊢
  linear_combination o
 exact Aj ⟨E,inferInstance,inferInstance,inferInstance,a,g,m,h,k⟩
section FederSaphar
open scoped CompactlySupported
open MeasureTheory
private def bO {K:Type*} [TopologicalSpace K] [CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) (f:C(K,ℝ)):ℝ:=
 sSup { r:ℝ | ∃g:C(K,ℝ),(∀x,0<=g x)/\(∀x,g x<=f x)/\L g=r }
private lemma fA {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) (f:C(K,ℝ)) :
 BddAbove { r:ℝ | ∃g:C(K,ℝ),(∀x,0<=g x)/\(∀x,g x<=f x)/\L g=r }:=by
 refine⟨‖L‖*‖f‖,?_⟩
 rintro r ⟨g,c,b,rfl⟩
 have a:‖g‖<=‖f‖:=by
  rw[o2 _ (aH f)]
  intro x
  rw[aG (c x)]
  exact bD (b x) (bD (iC (f x)) (gL f x))
 exact bD (iC (L g)) (bD (L.le_opNorm g)
  (aA a (aH L)))
private lemma rZ {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) {f:C(K,ℝ)} (a:∀x,0<=f x) :
 0<=bO L f:=by
 refine qP (fA L f) ⟨0,λ_=>le_rfl,a,eR L⟩
private lemma Ay {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) {f:C(K,ℝ)} (a:∀x,0<=f x) :
 L f<=bO L f:=
 qP (fA L f) ⟨f,a,λ_=>le_rfl,rfl⟩
private lemma nI {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) {f₁ f₂:C(K,ℝ)}
 (f:∀x,0<=f₁ x) (e:∀x,0<=f₂ x) :
 bO L (f₁+f₂)=bO L f₁+bO L f₂:=by
 have n:∀x,0<=(f₁+f₂) x:=λx=>bZ (f x) (e x)
 apply dY
 ·refine tJ ⟨0,⟨0,λ_=>le_rfl,n,eR L⟩⟩ ?_
  rintro r ⟨g,m,l,rfl⟩
  let g₁:C(K,ℝ):=⟨λx=>min (g x) (f₁ x),g.continuous.min f₁.continuous⟩
  let g₂:C(K,ℝ):=g-g₁
  have d:∀x,0<=g₁ x:=λx=>le_min (m x) (f x)
  have b:∀x,g₁ x<=f₁ x:=λx=>cU _ _
  have c:∀x,0<=g₂ x:=λx=>j9.mpr (dE _ _)
  have a:∀x,g₂ x<=f₂ x:=by
   intro x
   change g x-min (g x) (f₁ x)<=f₂ x
   rcases m1 (g x) (f₁ x) with h | h
   ·rw[nV h,jN]
    exact e x
   ·rw[wN h]
    have hx:=l x
    change g x<=f₁ x+f₂ x at hx
    linarith
  have k:g=g₁+g₂:=by
   ext x
   simp[g₂]
  rw[k,c6]
  exact bC
   (qP (fA L f₁) ⟨g₁,d,b,rfl⟩)
   (qP (fA L f₂) ⟨g₂,c,a,rfl⟩)
 ·have i:∀r₁∈{ r:ℝ | ∃g:C(K,ℝ),(∀x,0<=g x)/\(∀x,g x<=f₁ x)/\L g=r },
   r₁+bO L f₂<=bO L (f₁+f₂):=by
   rintro r₁ ⟨g₁,d,b,rfl⟩
   rw[<-le_sub_iff_add_le']
   refine tJ ⟨0,⟨0,λ_=>le_rfl,e,eR L⟩⟩ ?_
   rintro r₂ ⟨g₂,c,a,rfl⟩
   rw[le_sub_iff_add_le']
   rw[<-c6]
   exact qP (fA L (f₁+f₂))
    ⟨g₁+g₂,λx=>bZ (d x) (c x),
     λx=>bC (b x) (a x),rfl⟩
  rw[<-rX]
  refine tJ ⟨0,⟨0,λ_=>le_rfl,f,eR L⟩⟩ ?_
  intro r₁ j
  rw[rX]
  exact i r₁ j
private lemma kF {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) {c:ℝ} (hc:0<=c) {f:C(K,ℝ)} (i:∀x,0<=f x) :
 bO L (c•f)=c*bO L f:=by
 rcases hc.eq_or_lt with rfl | a
 ·simp only[oO,zero_mul]
  apply dY
  ·refine tJ ⟨0,⟨0,λ_=>le_rfl,λ_=>le_rfl,eR L⟩⟩ ?_
   rintro r ⟨g,b,h,rfl⟩
   have j:g=0:=by
    ext x
    exact dY (h x) (b x)
   rw[j,eR]
  ·exact rZ L (λ_=>le_rfl)
 ·apply dY
  ·refine tJ ⟨0,⟨0,λ_=>le_rfl,λx=>aD a.le (i x),eR L⟩⟩ ?_
   rintro r ⟨g,b,d,rfl⟩
   have e:g=c•(c⁻¹•g):=by rw[e7,iL a.ne',eQ]
   rw[e,aY,aO]
   refine aA ?_ a.le
   refine qP (fA L f) ⟨c⁻¹•g,?_,?_,rfl⟩
   ·intro x;exact aD (iD.mpr a.le) (b x)
   ·intro x
    change c⁻¹*g x<=f x
    rw[gI a]
    exact d x
  ·rw[<-xG a]
   refine tJ ⟨0,⟨0,λ_=>le_rfl,i,eR L⟩⟩ ?_
   rintro r ⟨g,b,d,rfl⟩
   rw[xG a]
   have e:c*L g=L (c•g):=by rw[aY,aO]
   rw[e]
   exact qP (fA L (c•f))
    ⟨c•g,λx=>aD a.le (b x),
     λx=>aA (d x) a.le,rfl⟩
private def dG {K:Type*} [TopologicalSpace K] [CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) (f:C(K,ℝ)):ℝ:=
 bO L ⟨λx=>max (f x) 0,f.continuous.max dN⟩-
  bO L ⟨λx=>max (-f x) 0,f.continuous.neg.max dN⟩
private lemma iO {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) {f a b:C(K,ℝ)}
 (l:∀x,0<=a x) (k:∀x,0<=b x) (d:f=a-b) :
 dG L f=bO L a-bO L b:=by
 let fp:C(K,ℝ):=⟨λx=>max (f x) 0,f.continuous.max dN⟩
 let fm:C(K,ℝ):=⟨λx=>max (-f x) 0,f.continuous.neg.max dN⟩
 have g:∀x,0<=fp x:=λx=>eJ _ _
 have i:∀x,0<=fm x:=λx=>eJ _ _
 have j:fp+b=a+fm:=by
  ext x
  have e:f x=a x-b x:=by rw[d];rfl
  change max (f x) 0+b x=a x+max (-f x) 0
  rw[e]
  rcases m1 (a x) (b x) with h | h
  ·rw[jP (by linarith),kN (by linarith)];linarith
  ·rw[kN (by linarith),jP (by linarith)];linarith
 have c:=cD (bO L) j
 rw[nI L g k,nI L l i]at c
 change bO L fp-bO L fm=bO L a-bO L b
 linarith
private lemma oW {K:Type*}[TopologicalSpace K][CompactSpace K]
 (L:StrongDual ℝ C(K,ℝ)) {f:C(K,ℝ)} (c:∀x,0<=f x) :
 dG L f=bO L f:=by
 have h:=iO L (f:=f) (a:=f) (b:=(0:C(K,ℝ))) c (λ_=>le_rfl) (by simp)
 have d:bO L 0=0:=by
  have:=kF L (le_refl (0:ℝ)) (f:=(0:C(K,ℝ))) (λ_=>le_rfl)
  simpa using this
 linarith
private lemma jU {K:Type*}
 [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
 (L:StrongDual ℝ C(K,ℝ)) :
 ∃(μ₁ μ₂:Measure K),IsFiniteMeasure μ₁/\IsFiniteMeasure μ₂ /\
  ∀u:C(K,ℝ),L u=(∫x,u x ∂μ₁)-(∫x,u x ∂μ₂):=by
 have e:∀f₁ f₂:C(K,ℝ),dG L (f₁+f₂)=dG L f₁+dG L f₂:=by
  intro f₁ f₂
  let a₁:C(K,ℝ):=⟨λx=>max (f₁ x) 0,f₁.continuous.max dN⟩
  let b₁:C(K,ℝ):=⟨λx=>max (-f₁ x) 0,f₁.continuous.neg.max dN⟩
  let a₂:C(K,ℝ):=⟨λx=>max (f₂ x) 0,f₂.continuous.max dN⟩
  let b₂:C(K,ℝ):=⟨λx=>max (-f₂ x) 0,f₂.continuous.neg.max dN⟩
  have o:∀x,0<=a₁ x:=λx=>eJ _ _
  have m:∀x,0<=b₁ x:=λx=>eJ _ _
  have n:∀x,0<=a₂ x:=λx=>eJ _ _
  have l:∀x,0<=b₂ x:=λx=>eJ _ _
  have i:f₁=a₁-b₁:=by
   ext x;change f₁ x=max (f₁ x) 0-max (-f₁ x) 0
   rcases m1 0 (f₁ x) with h | h
   ·rw[kN h,jP (by linarith)];linarith
   ·rw[jP h,kN (by linarith)];linarith
  have w:f₂=a₂-b₂:=by
   ext x;change f₂ x=max (f₂ x) 0-max (-f₂ x) 0
   rcases m1 0 (f₂ x) with h | h
   ·rw[kN h,jP (by linarith)];linarith
   ·rw[jP h,kN (by linarith)];linarith
  have z:f₁+f₂=(a₁+a₂)-(b₁+b₂):=by rw[i,w];abel
  rw[iO L (λx=>bZ (o x) (n x))
   (λx=>bZ (m x) (l x)) z,
   nI L o n,nI L m l]
  change bO L a₁+bO L a₂-(bO L b₁+bO L b₂) =
   (bO L a₁-bO L b₁)+(bO L a₂-bO L b₂)
  ring
 have j:∀(c:ℝ) (f:C(K,ℝ)),dG L (c•f)=c*dG L f:=by
  intro c f
  let a:C(K,ℝ):=⟨λx=>max (f x) 0,f.continuous.max dN⟩
  let b:C(K,ℝ):=⟨λx=>max (-f x) 0,f.continuous.neg.max dN⟩
  have v:∀x,0<=a x:=λx=>eJ _ _
  have t:∀x,0<=b x:=λx=>eJ _ _
  have y:f=a-b:=by
   ext x;change f x=max (f x) 0-max (-f x) 0
   rcases m1 0 (f x) with h | h
   ·rw[kN h,jP (by linarith)];linarith
   ·rw[jP h,kN (by linarith)];linarith
  rcases m1 0 c with hc | hc
  ·have s:c•f=c•a-c•b:=by rw[y,jO]
   rw[iO L (λx=>aD hc (v x)) (λx=>aD hc (t x)) s,
    kF L hc v,kF L hc t]
   change c*bO L a-c*bO L b=c*(bO L a-bO L b)
   ring
  ·have k:0<=-c:=by linarith
   have s:c•f=(-c)•b-(-c)•a:=by
    rw[y,jO,vQ,vQ];abel
   rw[iO L (λx=>aD k (t x)) (λx=>aD k (v x)) s,
    kF L k t,kF L k v]
   change -c*bO L b- -c*bO L a=c*(bO L a-bO L b)
   ring
 let Λ₁:C_c(K,ℝ) →ₚ[ℝ] ℝ:=
  {
   toFun:=λf=>dG L f.toContinuousMap
   map_add':=λf g=>e f.toContinuousMap g.toContinuousMap
   map_smul':=λc f=>by
    change dG L (c•f.toContinuousMap)=c*dG L f.toContinuousMap
    exact j c f.toContinuousMap
   monotone':=λf g r=>by
    have d:∀x,0<=(g.toContinuousMap-f.toContinuousMap) x:=
     λx=>j9.mpr (r x)
    have i:g.toContinuousMap=f.toContinuousMap+(g.toContinuousMap-f.toContinuousMap):=
     by abel
    change dG L f.toContinuousMap<=dG L g.toContinuousMap
    rw[i,e,oW L d]
    linarith[rZ L d] }
 let Λ₂:C_c(K,ℝ) →ₚ[ℝ] ℝ:=
  {
   toFun:=λf=>dG L f.toContinuousMap-L f.toContinuousMap
   map_add':=λf g=>by
    have:=e f.toContinuousMap g.toContinuousMap
    change dG L (f.toContinuousMap+g.toContinuousMap) -
     L (f.toContinuousMap+g.toContinuousMap)=_
    rw[this,c6];ring
   map_smul':=λc f=>by
    have:=j c f.toContinuousMap
    change dG L (c•f.toContinuousMap)-L (c•f.toContinuousMap)=_
    rw[this,aY,aO,lU,aO];ring
   monotone':=λf g r=>by
    have d:∀x,0<=(g.toContinuousMap-f.toContinuousMap) x:=
     λx=>j9.mpr (r x)
    have i:g.toContinuousMap=f.toContinuousMap+(g.toContinuousMap-f.toContinuousMap):=
     by abel
    change dG L f.toContinuousMap-L f.toContinuousMap <=
     dG L g.toContinuousMap-L g.toContinuousMap
    rw[i,e,c6,oW L d]
    linarith[Ay L d] }
 let μ₁:=RealRMK.rieszMeasure Λ₁
 let μ₂:=RealRMK.rieszMeasure Λ₂
 have q:IsFiniteMeasure μ₁:=⟨vG.measure_lt_top⟩
 have p:IsFiniteMeasure μ₂:=⟨vG.measure_lt_top⟩
 refine⟨μ₁,μ₂,q,p,?_⟩
 intro u
 let uc:C_c(K,ℝ):=CompactlySupportedContinuousMap.continuousMapEquiv u
 have i:∫x,u x ∂μ₁=Λ₁ uc:=qA Λ₁ uc
 have w:∫x,u x ∂μ₂=Λ₂ uc:=qA Λ₂ uc
 rw[i,w]
 change L u=dG L u-(dG L u-L u)
 ring
private lemma m2 {K:Type*}
 [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
 (φ:StrongDual ℂ C(K,ℂ)) :
 ∃(μ₁ μ₂ μ₃ μ₄:Measure K),
  IsFiniteMeasure μ₁/\IsFiniteMeasure μ₂/\IsFiniteMeasure μ₃/\IsFiniteMeasure μ₄ /\
  ∀f:C(K,ℂ),
   φ f=(∫x,f x ∂μ₁)-(∫x,f x ∂μ₂) +
    Complex.I*(∫x,f x ∂μ₃)-Complex.I*(∫x,f x ∂μ₄):=by
 let embedR:C(K,ℝ) →L[ℝ] C(K,ℂ):=
  LinearMap.mkContinuous
   {
    toFun:=λu=>⟨λx=>(u x:ℂ),Complex.continuous_ofReal.comp u.continuous⟩
    map_add':=λu v=>by ext x;simp
    map_smul':=λc u=>by ext x;simp }
   1 (λu=>by
    rw[bS,o2 _ (aH u)]
    intro x
    simpa [aF] using gL u x)
 let Lre:StrongDual ℝ C(K,ℝ):=Complex.reCLM.comp ((φ.restrictScalars ℝ).comp embedR)
 let Lim:StrongDual ℝ C(K,ℝ):=Complex.imCLM.comp ((φ.restrictScalars ℝ).comp embedR)
 rcases jU Lre with ⟨μ₁,μ₂,j,i,m⟩
 rcases jU Lim with ⟨μ₃,μ₄,h,g,n⟩
 refine⟨μ₁,μ₂,μ₃,μ₄,j,i,h,g,?_⟩
 have d:∀u:C(K,ℝ),
  φ (embedR u)=(∫x,(embedR u) x ∂μ₁)-(∫x,(embedR u) x ∂μ₂) +
   Complex.I*(∫x,(embedR u) x ∂μ₃)-Complex.I*(∫x,(embedR u) x ∂μ₄):=by
  intro u
  have k:=m u
  have l:=n u
  have o:φ (embedR u)=((φ (embedR u)).re:ℂ)+Complex.I*((φ (embedR u)).im:ℂ):=by
   simpa [c9] using (nU (φ (embedR u))).symm
  have e:∀μ:Measure K,(∫x,(embedR u) x ∂μ)=((∫x,u x ∂μ:ℝ):ℂ):=by
   intro μ
   exact integral_ofReal
  rw[o,e μ₁,e μ₂,e μ₃,e μ₄]
  change (Lre u:ℂ)+Complex.I*(Lim u:ℂ)=_
  rw[k,l]
  push_cast
  ring
 intro f
 let ure:C(K,ℝ):=⟨λx=>(f x).re,Complex.continuous_re.comp f.continuous⟩
 let uim:C(K,ℝ):=⟨λx=>(f x).im,Complex.continuous_im.comp f.continuous⟩
 have a:f=embedR ure+Complex.I•embedR uim:=by
  ext x
  change f x=((f x).re:ℂ)+Complex.I*((f x).im:ℂ)
  simpa [c9] using (nU (f x)).symm
 have b:∀(μ:Measure K) [IsFiniteMeasure μ],
  ∫x,f x ∂μ=(∫x,(embedR ure) x ∂μ)+Complex.I*(∫x,(embedR uim) x ∂μ):=by
  intro μ _
  have q:Integrable (λx=>(embedR ure) x) μ:=(embedR ure).continuous.integrable_of_hasCompactSupport (aW _)
  have p:Integrable (λx=>Complex.I*(embedR uim) x) μ:=
   (dN.mul (embedR uim).continuous).integrable_of_hasCompactSupport (aW _)
  calc
   ∫x,f x ∂μ
    = ∫x,((embedR ure) x+Complex.I*(embedR uim) x) ∂μ:=by
     congr 1;ext x;rw[a];rfl
   _=(∫x,(embedR ure) x ∂μ)+∫x,Complex.I*(embedR uim) x ∂μ:=integral_add q p
   _=(∫x,(embedR ure) x ∂μ)+Complex.I*(∫x,(embedR uim) x ∂μ):=by
    rw[integral_const_mul]
 conv_lhs=>rw[a]
 rw[c6,aY,aO,d ure,d uim,
  b μ₁,b μ₂,b μ₃,b μ₄]
 ring
private lemma kR {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 (T:E →L[ℂ] E) (k:FiniteDimensional ℂ (LinearMap.range (T:E →ₗ[ℂ] E))) :
 IsCompactOperator (T:E->E):=by
 change IsCompactOperator (T.toLinearMap:E->E)
 rw[bH T.toLinearMap fY]
 let R:Submodule ℂ E:=LinearMap.range (T:E →ₗ[ℂ] E)
 have b:IsClosed (R:Set E):=R.closed_of_finiteDimensional
 have h:T.toLinearMap '' Metric.closedBall (0:E) 1⊆(R:Set E):=by
  rintro y ⟨x,_,rfl⟩
  exact⟨x,rfl⟩
 have c:closure (T.toLinearMap '' Metric.closedBall (0:E) 1)⊆(R:Set E):=
  closure_minimal h b
 have d:Bornology.IsBounded (closure (T.toLinearMap '' Metric.closedBall (0:E) 1)):=by
  refine (qQ.mpr ⟨‖T‖,?_⟩).closure
  rintro y ⟨x,hx,rfl⟩
  rw[cA,dL]at hx
  exact bD (T.le_opNorm x) (by nlinarith[aH T])
 let S:Set R:=((↑):R->E) ⁻¹' closure (T.toLinearMap '' Metric.closedBall (0:E) 1)
 have a:IsClosed S:=lS.preimage cR
 have f:Bornology.IsBounded S:=by
  rw[qQ]at d ⊢
  rcases d with ⟨C,l⟩
  exact⟨C,λz g=>l z.1 g⟩
 have e:IsCompact S:=mJ a f
 have i:((↑):R->E) '' S=closure (T.toLinearMap '' Metric.closedBall (0:E) 1):=by
  ext y
  constructor
  ·rintro⟨z,g,rfl⟩;exact g
  ·intro j;exact⟨⟨y,c j⟩,j,rfl⟩
 rw[<-i]
 exact e.image cR
private lemma iG {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 (i:Surjective (inclusionInDoubleDual ℂ E))
 (T:E →L[ℂ] E) (s:IsCompactOperator (T:E->E)) :
 let eRefl:E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E):=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) i
 Continuous (λp:{ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 } ×
  { F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }=>
  (WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1)))):=by
 intro eRefl
 let Bdd:={ F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }
 let S:Set E:=closure (T.toLinearMap '' Metric.closedBall (0:E) 1)
 have h:IsCompact S:=
  (bH T.toLinearMap fY).mp s
 have:CompactSpace S:=l6.mp h
 let fS:Bdd->S:=λF=>
  ⟨T (eRefl.symm (WeakDual.toStrongDual F.1)),k6 ⟨eRefl.symm (WeakDual.toStrongDual F.1),by
   rw[cA,dL,dT]
   exact F.2,rfl⟩⟩
 let ev:S->(StrongDual ℂ E->ℂ):=λz g=>g z.1
 have c:Continuous ev:=
  continuous_pi λg=>g.continuous.comp cR
 have e:Injective ev:=by
  intro z₁ z₂ o
  ext
  apply jD.mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R:=ℂ)
  intro g
  rw[d4,jD]
  exact congrFun o g
 have f:Topology.IsInducing ev:=
  (c.isClosedEmbedding e).isInducing
 have b:Continuous fS:=by
  rw[f.continuous_iff]
  refine continuous_pi λg=>?_
  have l:(λF:Bdd=>ev (fS F) g) =
   λF:Bdd=>F.1 (g.comp T):=by
   ext F
   change g (T (eRefl.symm (WeakDual.toStrongDual F.1))) =
    (WeakDual.toStrongDual F.1) (g.comp T)
   have m:=eRefl.apply_symm_apply (WeakDual.toStrongDual F.1)
   have t:=cD (λH:StrongDual ℂ (StrongDual ℂ E)=>H (g.comp T)) m
   exact t
  show Continuous (λF:Bdd=>ev (fS F) g)
  rw[l]
  exact (m4 (g.comp T)).comp cR
 have d:Continuous (λF:Bdd=>
  T (eRefl.symm (WeakDual.toStrongDual F.1))):=
  cR.comp b
 rw[continuous_iff_continuousAt]
 rintro⟨y₀,F₀⟩
 rw[ContinuousAt,Metric.tendsto_nhds]
 intro ε v
 let z₀:E:=T (eRefl.symm (WeakDual.toStrongDual F₀.1))
 have r:(λy:{ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 }=>
  (WeakDual.toStrongDual y.1) z₀) ⁻¹'
  Metric.ball ((WeakDual.toStrongDual y₀.1) z₀) (ε/2)∈nhds y₀:=by
  have hc:Continuous (λy:{ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 }=>
   (WeakDual.toStrongDual y.1) z₀):=
   (m4 z₀).comp cR
  have a:Metric.ball ((WeakDual.toStrongDual y₀.1) z₀) (ε/2) ∈
   nhds ((WeakDual.toStrongDual y₀.1) z₀):=Metric.ball_mem_nhds _ (by linarith)
  exact hc.continuousAt.preimage_mem_nhds a
 have hV:(λF:Bdd=>
  T (eRefl.symm (WeakDual.toStrongDual F.1))) ⁻¹' Metric.ball z₀ (ε/2)∈nhds F₀:=by
  have a:Metric.ball z₀ (ε/2)∈nhds z₀:=Metric.ball_mem_nhds _ (by linarith)
  exact d.continuousAt.preimage_mem_nhds a
 rw[nhds_prod_eq]
 filter_upwards [Filter.prod_mem_prod r hV] with p q
 rcases q with ⟨j,n⟩
 rw[lT,uB,bX]at j n
 rw[bX]
 change ‖(WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1))) -
  (WeakDual.toStrongDual y₀.1) z₀‖<ε
 have k:(WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1))) -
  (WeakDual.toStrongDual y₀.1) z₀ =
  (WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1))-z₀) +
  ((WeakDual.toStrongDual p.1.1) z₀-(WeakDual.toStrongDual y₀.1) z₀):=by
  rw[d4];ring
 rw[k]
 have m:‖(WeakDual.toStrongDual p.1.1)
  (T (eRefl.symm (WeakDual.toStrongDual p.2.1))-z₀)‖<ε/2:=by
  calc
   ‖(WeakDual.toStrongDual p.1.1)
    (T (eRefl.symm (WeakDual.toStrongDual p.2.1))-z₀)‖
    <= ‖WeakDual.toStrongDual p.1.1‖ *
     ‖T (eRefl.symm (WeakDual.toStrongDual p.2.1))-z₀‖:=
     (WeakDual.toStrongDual p.1.1).le_opNorm _
   _<=1*‖T (eRefl.symm (WeakDual.toStrongDual p.2.1))-z₀‖:=
    aC p.1.2 (aH _)
   _<ε/2:=by linarith
 exact fM (bR _ _) (by linarith[j,m])
private lemma jT {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E] (y₀:StrongDual ℂ E) (r:ℝ) :
 IsClosed { y:WeakDual ℂ E | ‖WeakDual.toStrongDual y-y₀‖<=r }:=by
 have a:{ y:WeakDual ℂ E | ‖WeakDual.toStrongDual y-y₀‖<=r } =
  WeakDual.toStrongDual ⁻¹' Metric.closedBall y₀ r:=by
  ext y
  simp[cA,bX]
 rw[a]
 exact WeakDual.isClosed_closedBall y₀ r
private lemma fE {F:Type u}
 [NormedAddCommGroup F] [NormedSpace ℂ F] :
 CompactSpace { y:WeakDual ℂ F // ‖WeakDual.toStrongDual y‖<=1 }:=by
 have a:IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:StrongDual ℂ F) 1):=
  p7 (0:StrongDual ℂ F) 1
 have b:{ y:WeakDual ℂ F | ‖WeakDual.toStrongDual y‖<=1 } =
  WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:StrongDual ℂ F) 1:=by
  ext y
  simp only[Set.mem_ofPred_eq,lT,cA,dL]
 rw[<-b]at a
 exact l6.mp a
private lemma gD {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℂ E)]
 (o:Surjective (inclusionInDoubleDual ℂ E))
 (μ:@Measure ({ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 } ×
  { F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 })
  (borel _))
 (hu:@IsFiniteMeasure _ (borel _) μ)
 {ε:ℝ} (q:0<ε) :
 letI:MeasurableSpace ({ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 } ×
  { F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }):=borel _
 let eRefl:E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E):=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) o
 ∃ψ∈cG E,
  ∀T:E →L[ℂ] E,IsCompactOperator (T:E->E) ->
   ‖(∫p,(WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1))) ∂μ) -
    ψ T‖<=(2*(μ Set.univ).toReal+1)*ε*‖T‖:=by
 let _:MeasurableSpace ({ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 } ×
  { F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }):=borel _
 have:BorelSpace ({ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 } ×
  { F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }):=⟨rfl⟩
 have:IsFiniteMeasure μ:=hu
 let eRefl:E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E):=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) o
 let Bstar:={ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 }
 let Bdd:={ F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }
 have:CompactSpace Bstar:=fE
 have:CompactSpace Bdd:=fE
 have:Nonempty (Metric.closedBall (0:E) 1):=⟨⟨0,by simp⟩⟩
 have:Nonempty (Metric.closedBall (0:StrongDual ℂ E) 1):=⟨⟨0,by simp⟩⟩
 obtain⟨xSeq,Q⟩:=jF (Metric.closedBall (0:E) 1)
 obtain⟨ySeq,P⟩:=jF (Metric.closedBall (0:StrongDual ℂ E) 1)
 let U:ℕ->Set Bdd:=λk=>
  { F:Bdd | ‖WeakDual.toStrongDual F.1-eRefl (xSeq k).1‖<=ε }
 let V:ℕ->Set Bstar:=λl=>
  { y:Bstar | ‖WeakDual.toStrongDual y.1-(ySeq l).1‖<=ε }
 have K:∀k,IsClosed (U k):=λk=>
  (jT (eRefl (xSeq k).1) ε).preimage cR
 have J:∀l,IsClosed (V l):=λl=>
  (jT (ySeq l).1 ε).preimage cR
 have hn:(⋃ k,U k)=Set.univ:=by
  ext F
  simp only[jL,iH,iff_true]
  have hd:eRefl.symm (WeakDual.toStrongDual F.1)∈Metric.closedBall (0:E) 1:=by
   rw[cA,dL,dT];exact F.2
  obtain⟨k,hk⟩:=fO.mp (Q ⟨eRefl.symm (WeakDual.toStrongDual F.1),hd⟩) ε q
  refine⟨k,?_⟩
  have i:‖eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq k).1‖<ε:=by
   simpa [Subtype.dist_eq,bX] using hk
  have hg:‖WeakDual.toStrongDual F.1-eRefl (xSeq k).1‖ =
   ‖eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq k).1‖:=by
   rw[<-dT eRefl,eRefl.map_sub,eRefl.apply_symm_apply]
  show ‖WeakDual.toStrongDual F.1-eRefl (xSeq k).1‖<=ε
  rw[hg]
  exact i.le
 have hm:(⋃ l,V l)=Set.univ:=by
  ext y
  simp only[jL,iH,iff_true]
  have hc:WeakDual.toStrongDual y.1∈Metric.closedBall (0:StrongDual ℂ E) 1:=by
   rw[cA,dL];exact y.2
  obtain⟨l,hl⟩:=fO.mp (P ⟨WeakDual.toStrongDual y.1,hc⟩) ε q
  refine⟨l,?_⟩
  have i:‖WeakDual.toStrongDual y.1-(ySeq l).1‖<ε:=by
   simpa [Subtype.dist_eq,bX] using hl
  exact i.le
 let A:ℕ->Set Bdd:=disjointed U
 let B:ℕ->Set Bstar:=disjointed V
 have W:Pairwise (Function.onFun Disjoint A):=disjoint_disjointed U
 have S:Pairwise (Function.onFun Disjoint B):=disjoint_disjointed V
 have h7:∀k,A k⊆U k:=disjointed_subset U
 have h5:∀l,B l⊆V l:=disjointed_subset V
 have h8:(⋃ k,A k)=Set.univ:=by rw[iUnion_disjointed,hn]
 have h6:(⋃ l,B l)=Set.univ:=by rw[iUnion_disjointed,hm]
 let C:ℕ×ℕ->Set (Bstar×Bdd):=λkl=>B kl.2 ×ˢ A kl.1
 have c:∀kl,MeasurableSet (C kl):=by
  rintro⟨k,l⟩
  have hv:∀j,MeasurableSet ((Prod.fst:Bstar×Bdd->Bstar) ⁻¹' V j):=
   λj=>((J j).preimage continuous_fst).measurableSet
  have hw:∀j,MeasurableSet ((Prod.snd:Bstar×Bdd->Bdd) ⁻¹' U j):=
   λj=>((K j).preimage continuous_snd).measurableSet
  have w:B l ×ˢ A k =
   ((Prod.fst:Bstar×Bdd->Bstar) ⁻¹' B l) ∩
   ((Prod.snd:Bstar×Bdd->Bdd) ⁻¹' A k):=rfl
  have hr:(Prod.fst:Bstar×Bdd->Bstar) ⁻¹' B l =
   disjointed (λj=>(Prod.fst:Bstar×Bdd->Bstar) ⁻¹' V j) l:=by
   ext p;simp[B,sO]
  have hs:(Prod.snd:Bstar×Bdd->Bdd) ⁻¹' A k =
   disjointed (λj=>(Prod.snd:Bstar×Bdd->Bdd) ⁻¹' U j) k:=by
   ext p;simp[A,sO]
  change MeasurableSet (B l ×ˢ A k)
  rw[w,hr,hs]
  exact (tN hv l).inter (tN hw k)
 have g:Pairwise (Function.onFun Disjoint C):=by
  rintro⟨k₁,l₁⟩ ⟨k₂,l₂⟩ h2
  rw[Function.onFun,r9]
  rintro⟨y,F⟩ ⟨hb,hq⟩ ⟨h9,ho⟩
  apply h2
  have hk:k₁=k₂:=by
   by_contra h
   exact r9.mp (W h) hq ho
  have hl:l₁=l₂:=by
   by_contra h
   exact r9.mp (S h) hb h9
  exact Prod.ext hk hl
 let SN:ℕ->Set (Bstar×Bdd):=λN=>
  ⋃ p∈(range N ×ˢ range N:Finset (ℕ×ℕ)),C p
 have M:Monotone SN:=by
  intro m n ht
  refine Set.biUnion_subset_biUnion_left ?_
  intro p hp
  simp only[Finset.mem_coe,Finset.mem_product,aS]at hp ⊢
  exact⟨vE hp.1 ht,vE hp.2 ht⟩
 have v:(⋃ N,SN N)=Set.univ:=by
  ext ⟨y,F⟩
  simp only[jL,iH,iff_true]
  have hy:y∈⋃ l,B l:=h6 ▸ iH y
  have hF:F∈⋃ k,A k:=h8 ▸ iH F
  rcases jL.mp hy with ⟨l,hl⟩
  rcases jL.mp hF with ⟨k,hk⟩
  refine⟨max k l+1,?_⟩
  have h3:(k,l)∈(range (max k l+1) ×ˢ range (max k l+1):Finset (ℕ×ℕ)):=
   Finset.mem_product.mpr ⟨aS.mpr (dZ (jE k l)),
    aS.mpr (dZ (eJ k l))⟩
  exact Set.mem_biUnion h3 ⟨hl,hk⟩
 have he:Tendsto (λN=>μ (SN N)) atTop (nhds (μ Set.univ)):=by
  rw[<-v]
  exact tendsto_measure_iUnion_atTop M
 have r:Tendsto (λN=>(μ (SN N)).toReal) atTop
  (nhds (μ Set.univ).toReal):=
  (ENNReal.continuousAt_toReal (measure_ne_top μ Set.univ)).tendsto.comp he
 have hH:∀ᶠ N in atTop,(μ Set.univ).toReal-(μ (SN N)).toReal<ε:=by
  have Y:Tendsto (λN=>(μ Set.univ).toReal-(μ (SN N)).toReal) atTop
   (nhds ((μ Set.univ).toReal-(μ Set.univ).toReal)):=
   cN.sub r
  rw[jN]at Y
  exact Y.eventually (qZ q)
 rcases hH.exists with ⟨N,hN⟩
 let idx:Finset (ℕ×ℕ):=range N ×ˢ range N
 let ψ:StrongDual ℂ (E →L[ℂ] E):=
  ∑kl∈idx,((μ (C kl)).toReal:ℂ)•dC (xSeq kl.1).1 (ySeq kl.2).1
 have O:ψ∈cG E:=by
  refine r6 _ λkl _=>kI _ _ ?_
  exact oZ ⟨(xSeq kl.1).1,(ySeq kl.2).1,rfl⟩
 refine⟨ψ,O,?_⟩
 intro T hT
 let f:Bstar×Bdd->ℂ:=λp=>
  (WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1)))
 have R:Continuous f:=iG o T hT
 have b:Integrable f μ:=
  R.integrable_of_hasCompactSupport (aW _)
 have H:∀p:Bstar×Bdd,‖f p‖<=‖T‖:=by
  intro p
  calc
   ‖(WeakDual.toStrongDual p.1.1) (T (eRefl.symm (WeakDual.toStrongDual p.2.1)))‖
    <= ‖WeakDual.toStrongDual p.1.1‖*‖T (eRefl.symm (WeakDual.toStrongDual p.2.1))‖:=
     (WeakDual.toStrongDual p.1.1).le_opNorm _
   _<=1*(‖T‖*‖eRefl.symm (WeakDual.toStrongDual p.2.1)‖):=
    cB p.1.2 (T.le_opNorm _) (aH _) cK
   _<=1*(‖T‖*1):=by
    rw[dT]
    exact aA (aA p.2.2 (aH T)) cK
   _=‖T‖:=by ring
 have d:MeasurableSet (SN N):=
  qT idx λkl _=>c kl
 have Z:∫p,f p ∂μ=(∫p in SN N,f p ∂μ)+(∫p in (SN N)ᶜ,f p ∂μ):=by
  rw[<-setIntegral_union (disjoint_compl_right) d.compl b.integrableOn b.integrableOn,
   Set.union_compl_self,setIntegral_univ]
 have z:∫p in SN N,f p ∂μ=∑kl∈idx,∫p in C kl,f p ∂μ:=by
  change ∫p in (⋃ kl∈idx,C kl),f p ∂μ=∑kl∈idx,∫p in C kl,f p ∂μ
  refine Finset.induction_on idx (by simp) λa s ha ih=>?_
  rw[Finset.set_biUnion_insert,bF ha]
  have hj:Disjoint (C a) (⋃ kl∈s,C kl):=
   Set.disjoint_iUnion₂_right.mpr λkl h3=>g (λh=>ha (h ▸ h3))
  have hh:MeasurableSet (⋃ kl∈s,C kl):=
   qT s λkl _=>c kl
  rw[setIntegral_union hj hh b.integrableOn b.integrableOn,ih]
 have x:ψ T=∑kl∈idx,∫_ in C kl,(ySeq kl.2).1 (T (xSeq kl.1).1) ∂μ:=by
  simp only[ψ,FunLike.coe_sum,tQ,g7,
   iY,aO,jZ,setIntegral_const,Measure.real,
   sC]
 have I:(∫p,f p ∂μ)-ψ T =
  (∑kl∈idx,∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ) +
  (∫p in (SN N)ᶜ,f p ∂μ):=by
  rw[Z,z,x]
  have D:(∑kl∈idx,∫p in C kl,f p ∂μ) -
   (∑kl∈idx,∫_ in C kl,(ySeq kl.2).1 (T (xSeq kl.1).1) ∂μ) =
   ∑kl∈idx,∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ:=by
   rw[<-dH]
   refine aE rfl λkl _=>?_
   rw[integral_sub b.integrableOn (integrableOn_const (measure_ne_top μ _))]
  rw[add_sub_right_comm,D]
 have h0:∀kl∈idx,
  ‖∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ‖ <=
   (2*ε*‖T‖)*(μ (C kl)).toReal:=by
  intro kl _
  have hC:∀p∈C kl,‖f p-(ySeq kl.2).1 (T (xSeq kl.1).1)‖<=2*ε*‖T‖:=by
   rintro⟨y,F⟩ ⟨hz,hG⟩
   have hx:‖WeakDual.toStrongDual y.1-(ySeq kl.2).1‖<=ε:=h5 kl.2 hz
   have hE:‖eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1‖<=ε:=by
    have w:‖WeakDual.toStrongDual F.1-eRefl (xSeq kl.1).1‖<=ε:=h7 kl.1 hG
    rwa [<-dT eRefl,eRefl.map_sub,eRefl.apply_symm_apply]
   have X:‖(xSeq kl.1).1‖<=1:=by
    have h:=cA.mp (xSeq kl.1).2
    rwa [dL]at h
   have hD:f (y,F)-(ySeq kl.2).1 (T (xSeq kl.1).1) =
    (WeakDual.toStrongDual y.1) (T (eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1)) +
    (WeakDual.toStrongDual y.1-(ySeq kl.2).1) (T (xSeq kl.1).1):=by
    simp only[f,d4,iQ,lF]
    ring
   rw[hD]
   have hB:‖(WeakDual.toStrongDual y.1) (T (eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1))‖<=ε*‖T‖:=by
    calc
     ‖(WeakDual.toStrongDual y.1) (T (eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1))‖
      <= ‖WeakDual.toStrongDual y.1‖*‖T (eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1)‖:=
       (WeakDual.toStrongDual y.1).le_opNorm _
     _<=1*(‖T‖*‖eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1‖):=
      cB y.2 (T.le_opNorm _) (aH _) cK
     _<=1*(‖T‖*ε):=
      aA (aA hE (aH T)) cK
     _=ε*‖T‖:=by ring
   have hA:‖(WeakDual.toStrongDual y.1-(ySeq kl.2).1) (T (xSeq kl.1).1)‖<=ε*‖T‖:=by
    calc
     ‖(WeakDual.toStrongDual y.1-(ySeq kl.2).1) (T (xSeq kl.1).1)‖
      <= ‖WeakDual.toStrongDual y.1-(ySeq kl.2).1‖*‖T (xSeq kl.1).1‖:=
       (WeakDual.toStrongDual y.1-(ySeq kl.2).1).le_opNorm _
     _<=ε*(‖T‖*‖(xSeq kl.1).1‖):=
      cB hx (T.le_opNorm _) (aH _) q.le
     _<=ε*(‖T‖*1):=
      aA (aA X (aH T)) q.le
     _=ε*‖T‖:=by ring
   calc
    ‖(WeakDual.toStrongDual y.1) (T (eRefl.symm (WeakDual.toStrongDual F.1)-(xSeq kl.1).1)) +
     (WeakDual.toStrongDual y.1-(ySeq kl.2).1) (T (xSeq kl.1).1)‖
     <= ε*‖T‖+ε*‖T‖:=bD (bR _ _) (bC hB hA)
    _=2*ε*‖T‖:=by ring
  have G:=jB (measure_lt_top μ (C kl)) hC
  simpa [Measure.real,c9] using G
 have t:(∑kl∈idx,(μ (C kl)).toReal)=(μ (SN N)).toReal:=by
  have w:μ (SN N)=∑kl∈idx,μ (C kl):=
   measure_biUnion_finset (λkl₁ _ kl₂ _ h2=>g h2) (λkl _=>c kl)
  rw[w,ENNReal.toReal_sum (λkl _=>measure_ne_top μ (C kl))]
 have h4:(μ (SN N)).toReal<=(μ Set.univ).toReal:=
  ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ _))
 have e:(μ (SN N)ᶜ).toReal<ε:=by
  have w:μ (SN N)ᶜ=μ Set.univ-μ (SN N):=measure_compl d (measure_ne_top μ _)
  rw[w,ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _)) (measure_ne_top μ _)]
  exact hN
 have hf:‖∫p in (SN N)ᶜ,f p ∂μ‖<=ε*‖T‖:=by
  have w:=jB (measure_lt_top μ (SN N)ᶜ)
   (λp _=>H p)
  calc
   ‖∫p in (SN N)ᶜ,f p ∂μ‖<=‖T‖*(μ (SN N)ᶜ).toReal:=by simpa [Measure.real] using w
   _<=‖T‖*ε:=aA e.le (aH T)
   _=ε*‖T‖:=c9 _ _
 have hi:‖∑kl∈idx,∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ‖ <=
  2*ε*‖T‖*(μ Set.univ).toReal:=by
  calc
   ‖∑kl∈idx,∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ‖
    <= ∑kl∈idx,‖∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ‖:=
     uH _ _
   _<=∑kl∈idx,(2*ε*‖T‖)*(μ (C kl)).toReal:=aK h0
   _=(2*ε*‖T‖)*∑kl∈idx,(μ (C kl)).toReal:=(aV _ _ _).symm
   _=(2*ε*‖T‖)*(μ (SN N)).toReal:=by rw[t]
   _<=(2*ε*‖T‖)*(μ Set.univ).toReal:=
    aA h4 (by positivity)
 rw[I]
 calc
  ‖(∑kl∈idx,∫p in C kl,(f p-(ySeq kl.2).1 (T (xSeq kl.1).1)) ∂μ) +
   (∫p in (SN N)ᶜ,f p ∂μ)‖
   <= 2*ε*‖T‖*(μ Set.univ).toReal+ε*‖T‖:=
    bD (bR _ _) (bC hi hf)
  _=(2*(μ Set.univ).toReal+1)*ε*‖T‖:=by ring
private lemma oJ {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℂ E)]
 (b:Surjective (inclusionInDoubleDual ℂ E))
 (φ:StrongDual ℂ (E →L[ℂ] E)) :
 ∀n:ℕ,∃ψ∈cG E,
  ∀K:E →L[ℂ] E,IsCompactOperator (K:E->E) ->
   ‖φ K-ψ K‖<=(1/((n:ℝ)+1))*‖K‖:=by
 let eRefl:E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E):=
  LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℂ) b
 let Bstar:={ y:WeakDual ℂ E // ‖WeakDual.toStrongDual y‖<=1 }
 let Bdd:={ F:WeakDual ℂ (StrongDual ℂ E) // ‖WeakDual.toStrongDual F‖<=1 }
 have:CompactSpace Bstar:=fE
 have:CompactSpace Bdd:=fE
 let Ksub:Submodule ℂ (E →L[ℂ] E):=
  {
   carrier:={ T:E →L[ℂ] E | IsCompactOperator (T:E->E) }
   add_mem':=λZ hb=>Z.add hb
   zero_mem':=uN
   smul_mem':=λc _ Z=>Z.smul c }
 let Φ:Ksub →ₗ[ℂ] C(Bstar×Bdd,ℂ):=
  {
   toFun:=λT=>
    ⟨λp=>(WeakDual.toStrongDual p.1.1) (T.1 (eRefl.symm (WeakDual.toStrongDual p.2.1))),
     iG b T.1 T.2⟩
   map_add':=λT₁ T₂=>by ext p;simp
   map_smul':=λc T=>by ext p;simp }
 have h:∀T:Ksub,‖Φ T‖=‖T.1‖:=λT=>by
  apply dY
  ·rw[o2 _ (aH T.1)]
   intro p
   calc
    ‖(WeakDual.toStrongDual p.1.1) (T.1 (eRefl.symm (WeakDual.toStrongDual p.2.1)))‖
     <= ‖WeakDual.toStrongDual p.1.1‖*‖T.1 (eRefl.symm (WeakDual.toStrongDual p.2.1))‖:=
      (WeakDual.toStrongDual p.1.1).le_opNorm _
    _<=1*(‖T.1‖*‖eRefl.symm (WeakDual.toStrongDual p.2.1)‖):=
     cB p.1.2 (T.1.le_opNorm _) (aH _) cK
    _<=1*(‖T.1‖*1):=by
     rw[dT]
     exact aA (aA p.2.2 (aH T.1))
      cK
    _=‖T.1‖:=by ring
  ·refine bT T.1 (aH _) λx=>?_
   by_cases X:x=0
   ·simp[X]
   ·have i:0<‖x‖:=k9.mpr X
    let u:E:=(‖x‖⁻¹:ℝ)•x
    have B:‖u‖=1:=by
     rw[bY,aG (iD.mpr i.le),cO i.ne']
    obtain⟨y,z,D⟩:=exists_dual_vector'' ℂ (T.1 u)
    let p:Bstar×Bdd:=
     (⟨StrongDual.toWeakDual y,z⟩,
      ⟨StrongDual.toWeakDual (eRefl u),by
       change ‖eRefl u‖<=1
       rw[dT,B]⟩)
    have A:‖T.1 u‖<=‖Φ T‖:=by
     have d:=gL (Φ T) p
     have o:(Φ T) p=(‖T.1 u‖:ℂ):=by
      change y (T.1 (eRefl.symm (eRefl u)))=(‖T.1 u‖:ℂ)
      rw[eRefl.symm_apply_apply]
      exact D
     rw[o,aF,aG (aH _)]at d
     exact d
    have h6:‖T.1 u‖=‖x‖⁻¹*‖T.1 x‖:=by
     have h0:T.1 u=(‖x‖⁻¹:ℝ)•T.1 x:=by
      rw[show u=((‖x‖⁻¹:ℝ):ℂ)•x from (g8 _ _).symm,aY,g8]
     rw[h0,bY,aG (iD.mpr i.le)]
    rw[h6,gI i]at A
    simpa [c9] using A
 have f:Injective Φ:=by
  intro T₁ T₂ k
  apply Subtype.ext
  apply jD.mp
  apply norm_eq_zero.mp
  have d:Φ (T₁-T₂)=0:=by rw[d4,k,jN]
  have o:=h (T₁-T₂)
  rw[d,iE]at o
  exact o.symm
 let rng:Submodule ℂ C(Bstar×Bdd,ℂ):=LinearMap.range Φ
 let φ0:StrongDual ℂ rng:=
  LinearMap.mkContinuous
   {
    toFun:=λg=>φ (Classical.choose g.2).1
    map_add':=λg₁ g₂=>by
     have d:=eM g₁.2
     have o:=eM g₂.2
     have h7:=eM (g₁+g₂).2
     have m:Classical.choose (g₁+g₂).2=Classical.choose g₁.2+Classical.choose g₂.2:=by
      apply f
      rw[c6]
      exact h7.trans (congrArg₂ (·+·) d.symm o.symm)
     rw[m];exact c6 φ _ _
    map_smul':=λc g=>by
     have d:=eM g.2
     have hc:=eM (c•g).2
     have m:Classical.choose (c•g).2=c•Classical.choose g.2:=by
      apply f
      rw[aY]
      exact hc.trans (cD (c•·) d.symm)
     rw[m];exact aY φ c _ }
   ‖φ‖ (λg=>by
    have d:Φ (Classical.choose g.2)=g.1:=eM g.2
    have J:‖(Classical.choose g.2).1‖=‖g‖:=by
     calc
      ‖(Classical.choose g.2).1‖=‖Φ (Classical.choose g.2)‖:=(h _).symm
      _=‖g.1‖:=cD norm d
      _=‖g‖:=rfl
    calc
     ‖φ (Classical.choose g.2).1‖<=‖φ‖*‖(Classical.choose g.2).1‖:=φ.le_opNorm _
     _=‖φ‖*‖g‖:=by rw[J])
 obtain⟨φExt,l,_⟩:=tH rng φ0
 have e:∀(T:E →L[ℂ] E) (k:IsCompactOperator (T:E->E)),
  φExt (Φ ⟨T,k⟩)=φ T:=by
  intro T k
  have j:Φ ⟨T,k⟩∈rng:=⟨⟨T,k⟩,rfl⟩
  have d:=l ⟨Φ ⟨T,k⟩,j⟩
  have G:=eM j
  have m:Classical.choose j=⟨T,k⟩:=f G
  change φExt (Φ ⟨T,k⟩)=φ (Classical.choose j).1 at d
  rw[m]at d
  exact d
 let _:MeasurableSpace (Bstar×Bdd):=borel _
 have:BorelSpace (Bstar×Bdd):=⟨rfl⟩
 rcases m2 φExt with
  ⟨μ₁,μ₂,μ₃,μ₄,Q,P,O,N,H⟩
 let M:ℝ:=(2*(μ₁ Set.univ).toReal+1)+(2*(μ₂ Set.univ).toReal+1) +
  (2*(μ₃ Set.univ).toReal+1)+(2*(μ₄ Set.univ).toReal+1)
 have W:0<M:=by positivity
 intro n
 have q:0<1/(((n:ℝ)+1)*M):=by positivity
 rcases gD b μ₁ Q q with ⟨ψ₁,v,V⟩
 rcases gD b μ₂ P q with ⟨ψ₂,t,U⟩
 rcases gD b μ₃ O q with ⟨ψ₃,s,S⟩
 rcases gD b μ₄ N q with ⟨ψ₄,r,R⟩
 let ψ:StrongDual ℂ (E →L[ℂ] E):=ψ₁-ψ₂+Complex.I•ψ₃-Complex.I•ψ₄
 have w:ψ∈cG E:=
  r7 _ (Submodule.add_mem _ (r7 _ v t)
   (kI _ _ s)) (kI _ _ r)
 refine⟨ψ,w,λK a=>?_⟩
 rw[<-e K a,H (Φ ⟨K,a⟩)]
 have d:=V K a
 have o:=U K a
 have h3:=S K a
 have h4:=R K a
 have h5:((∫p,(Φ ⟨K,a⟩) p ∂μ₁)-(∫p,(Φ ⟨K,a⟩) p ∂μ₂) +
  Complex.I*(∫p,(Φ ⟨K,a⟩) p ∂μ₃)-Complex.I*(∫p,(Φ ⟨K,a⟩) p ∂μ₄))-ψ K =
  ((∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K) -
  ((∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K) +
  Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K) -
  Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K):=by
  have Y:ψ K=ψ₁ K-ψ₂ K+Complex.I*ψ₃ K-Complex.I*ψ₄ K:=rfl
  rw[Y]
  ring
 rw[h5]
 have ht:‖((∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K) -
  ((∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K) +
  Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K) -
  Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K)‖ <=
  ‖(∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K‖+‖(∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K‖ +
  ‖(∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K‖+‖(∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K‖:=by
  have hI:‖Complex.I‖=1:=vN
  calc
   ‖((∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K)-((∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K) +
    Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K) -
    Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K)‖
    <= ‖((∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K)-((∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K) +
     Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K)‖ +
     ‖Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K)‖:=d6 _ _
   _<=(‖((∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K)-((∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K)‖ +
    ‖Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K)‖) +
    ‖Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K)‖:=
    bC (bR _ _) le_rfl
   _<=((‖(∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K‖+‖(∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K‖) +
    ‖Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K)‖) +
    ‖Complex.I*((∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K)‖:=
    bC (bC (d6 _ _) le_rfl) le_rfl
   _=‖(∫p,(Φ ⟨K,a⟩) p ∂μ₁)-ψ₁ K‖+‖(∫p,(Φ ⟨K,a⟩) p ∂μ₂)-ψ₂ K‖ +
    ‖(∫p,(Φ ⟨K,a⟩) p ∂μ₃)-ψ₃ K‖+‖(∫p,(Φ ⟨K,a⟩) p ∂μ₄)-ψ₄ K‖:=by
    simp only[d1,hI,bS]
 calc
  _<=(2*(μ₁ Set.univ).toReal+1)*(1/(((n:ℝ)+1)*M))*‖K‖ +
   (2*(μ₂ Set.univ).toReal+1)*(1/(((n:ℝ)+1)*M))*‖K‖ +
   (2*(μ₃ Set.univ).toReal+1)*(1/(((n:ℝ)+1)*M))*‖K‖ +
   (2*(μ₄ Set.univ).toReal+1)*(1/(((n:ℝ)+1)*M))*‖K‖:=
   bD ht (bC (bC (bC d o) h3) h4)
  _=M*(1/(((n:ℝ)+1)*M))*‖K‖:=by ring
  _=(1/((n:ℝ)+1))*‖K‖:=by field_simp [W.ne']
private lemma p4 {A:Type u}
 [NormedAddCommGroup A] [NormedSpace ℂ A]
 {S:Submodule ℂ (StrongDual ℂ A)} {f:ℕ->StrongDual ℂ A} {l:StrongDual ℂ A}
 (a:∀n,f n∈S)
 (ht:Tendsto (λn=>‖f n-l‖) atTop (nhds 0)) :
 l∈S.topologicalClosure:=
 uI (fZ.mpr ht) (aX a)
theorem l8 {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℂ E)]
 (Q:Surjective (inclusionInDoubleDual ℂ E))
 (P:ℕ->(E →L[ℂ] E))
 (C:ℝ) (hC:0<=C) (M:∀n,‖P n‖<=C)
 (R:∀n,FiniteDimensional ℂ (LinearMap.range (P n:E →ₗ[ℂ] E)))
 (q:∀x:E,Tendsto (λn=>P n x) atTop (nhds x))
 (φ:StrongDual ℂ (E →L[ℂ] E)) :
 ∃ψ∈(cG E).topologicalClosure,
  ∀K:E →L[ℂ] E,IsCompactOperator (K:E->E)->φ K=ψ K:=by
 have A:=oJ Q φ
 choose ψSeq g f using A
 have i:∀ψ∈cG E,∀T:E →L[ℂ] E,
  Tendsto (λk=>ψ (P k*T)) atTop (nhds (ψ T)):=by
  intro ψ D T
  refine Submodule.span_induction
   (p:=λψ _=>Tendsto (λk=>ψ (P k*T)) atTop (nhds (ψ T)))
   ?_ ?_ ?_ ?_ D
  ·rintro _ ⟨x,y,rfl⟩
   exact (y.continuous.tendsto (T x)).comp (q (T x))
  ·simp
  ·intro a b _ _ W hb
   simpa using W.add hb
  ·intro c a _ W
   simpa using W.const_smul c
 have l:∀ψ∈cG E,∀B:ℝ,0<=B ->
  (∀K:E →L[ℂ] E,IsCompactOperator (K:E->E)->‖ψ K‖<=B*‖K‖) ->
  ‖ψ‖<=C*B:=by
  intro ψ D B hB h7
  refine bT ψ (aD hC hB) λT=>?_
  have ht:=(i ψ D T).norm
  refine oB ht (aX λk=>?_)
  have r:FiniteDimensional ℂ (LinearMap.range ((P k*T:E →L[ℂ] E):E →ₗ[ℂ] E)):=by
   have:=R k
   have V:LinearMap.range ((P k*T:E →L[ℂ] E):E →ₗ[ℂ] E) <=
    LinearMap.range (P k:E →ₗ[ℂ] E):=by
    rintro y ⟨x,rfl⟩
    exact⟨T x,rfl⟩
   exact jG V
  have s:IsCompactOperator ((P k*T:E →L[ℂ] E):E->E):=
   kR (P k*T) r
  calc
   ‖ψ (P k*T)‖<=B*‖P k*T‖:=h7 (P k*T) s
   _<=B*(‖P k‖*‖T‖):=aA (ContinuousLinearMap.opNorm_comp_le _ _) hB
   _<=B*(C*‖T‖):=
    aA (aC (M k) (aH T)) hB
   _=C*B*‖T‖:=by ring
 have e:∀m n:ℕ,‖ψSeq m-ψSeq n‖<=C*(1/((m:ℝ)+1)+1/((n:ℝ)+1)):=by
  intro m n
  have o:ψSeq m-ψSeq n∈cG E:=
   r7 _ (g m) (g n)
  have w:∀K:E →L[ℂ] E,IsCompactOperator (K:E->E) ->
   ‖(ψSeq m-ψSeq n) K‖<=(1/((m:ℝ)+1)+1/((n:ℝ)+1))*‖K‖:=by
   intro K S
   have h5:(ψSeq m-ψSeq n) K=(φ K-ψSeq n K)-(φ K-ψSeq m K):=by
    change ψSeq m K-ψSeq n K=_
    ring
   rw[h5]
   calc
    ‖(φ K-ψSeq n K)-(φ K-ψSeq m K)‖
     <= ‖φ K-ψSeq n K‖+‖φ K-ψSeq m K‖:=d6 _ _
    _<=(1/((n:ℝ)+1))*‖K‖+(1/((m:ℝ)+1))*‖K‖:=
     bC (f n K S) (f m K S)
    _=(1/((m:ℝ)+1)+1/((n:ℝ)+1))*‖K‖:=by ring
  exact l (ψSeq m-ψSeq n) o
   (1/((m:ℝ)+1)+1/((n:ℝ)+1)) (by positivity) w
 have v:∀T:E →L[ℂ] E,∃z:ℂ,Tendsto (λn=>ψSeq n T) atTop (nhds z):=by
  intro T
  refine d7 (eT.mpr λε X=>?_)
  obtain⟨N,hN⟩:=exists_nat_gt (2*(C+1)*(‖T‖+1)/ε)
  refine⟨N,λm hm n hn=>?_⟩
  rw[bX]
  have hd:(N:ℝ)<(m:ℝ)+1:=by exact_mod_cast (dZ hm)
  have U:(N:ℝ)<(n:ℝ)+1:=by exact_mod_cast (dZ hn)
  have hc:0<(N:ℝ):=lt_trans (by positivity) hN
  have h9:2*(C+1)*(‖T‖+1)<(N:ℝ)*ε:=(kS X).mp hN
  have H:1/((m:ℝ)+1)<ε/(2*(C+1)*(‖T‖+1)):=by
   rw[div_lt_div_iff₀ (by positivity) (by positivity)]
   nlinarith
  have G:1/((n:ℝ)+1)<ε/(2*(C+1)*(‖T‖+1)):=by
   rw[div_lt_div_iff₀ (by positivity) (by positivity)]
   nlinarith
  calc
   ‖ψSeq m T-ψSeq n T‖=‖(ψSeq m-ψSeq n) T‖:=rfl
   _<=‖ψSeq m-ψSeq n‖*‖T‖:=(ψSeq m-ψSeq n).le_opNorm T
   _<=(C*(1/((m:ℝ)+1)+1/((n:ℝ)+1)))*‖T‖:=
    aC (e m n) (aH T)
   _<=((C+1)*(1/((m:ℝ)+1)+1/((n:ℝ)+1)))*(‖T‖+1):=by
    have h1:C*(1/((m:ℝ)+1)+1/((n:ℝ)+1)) <=
     (C+1)*(1/((m:ℝ)+1)+1/((n:ℝ)+1)):=
     aC (by linarith) (by positivity)
    exact cB h1 (by linarith) (aH T) (by positivity)
   _<((C+1)*(ε/(2*(C+1)*(‖T‖+1))+ε/(2*(C+1)*(‖T‖+1))))*(‖T‖+1):=by
    refine j1 ?_ (by positivity)
    exact kM (kG H G) (by positivity)
   _=ε:=by
    have h8:(C+1:ℝ)≠0:=by positivity
    have h6:(‖T‖+1:ℝ)≠0:=by positivity
    field_simp [h8,h6]
    ring
 choose limFun d using v
 let ψ:StrongDual ℂ (E →L[ℂ] E):=
  LinearMap.mkContinuous
   {
    toFun:=limFun
    map_add':=λT₁ T₂=>
     d8 (d (T₁+T₂))
      (by
       have h:=(d T₁).add (d T₂)
       have I:(λn=>ψSeq n (T₁+T₂))=λn=>ψSeq n T₁+ψSeq n T₂:=
        funext λn=>c6 (ψSeq n) T₁ T₂
       rwa [I])
    map_smul':=λc T=>
     d8 (d (c•T))
      (by
       have h:=(d T).const_smul c
       have I:(λn=>ψSeq n (c•T))=λn=>c•ψSeq n T:=
        funext λn=>aY (ψSeq n) c T
       rwa [I]) }
   (‖ψSeq 0‖+2*C) (λT=>by
    refine oB (d T).norm (aX λn=>?_)
    have U:‖ψSeq n‖<=‖ψSeq 0‖+2*C:=by
     have h1:‖ψSeq n‖<=‖ψSeq n-ψSeq 0‖+‖ψSeq 0‖:=by
      have:=ContinuousLinearMap.opNorm_add_le (ψSeq n-ψSeq 0) (ψSeq 0)
      rwa [gX]at this
     have h2:1/((n:ℝ)+1)<=1:=by
      rw[eE (by positivity)];linarith
     have h3:=e n 0
     simp only[wI,dM,div_one]at h3
     have h4:C*(1/((n:ℝ)+1)+1)<=C*2:=
      aA (by linarith) hC
     linarith
    exact bD ((ψSeq n).le_opNorm T) (aC U (aH T)))
 have j:Tendsto (λm=>‖ψSeq m-ψ‖) atTop (nhds 0):=by
  have Z:∀m:ℕ,‖ψSeq m-ψ‖<=C*(1/((m:ℝ)+1)):=by
   intro m
   refine bT _ (by positivity) λT=>?_
   have ht:Tendsto (λn=>‖ψSeq m T-ψSeq n T‖) atTop (nhds ‖(ψSeq m-ψ) T‖):=
    (cN.sub (d T)).norm
   have F:Tendsto (λn:ℕ=>C*(1/((m:ℝ)+1)+1/((n:ℝ)+1))*‖T‖)
    atTop (nhds (C*(1/((m:ℝ)+1)+0)*‖T‖)):=by
    have O:Tendsto (λn:ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (nhds 0):=
     cM
    exact ((cN.add O).const_mul C).mul_const ‖T‖
   have J:=jS ht F (aX λn=>by
    exact bD ((ψSeq m-ψSeq n).le_opNorm T)
     (aC (e m n) (aH T)))
   simpa using J
  refine wJ (λm=>ContinuousLinearMap.opNorm_nonneg (ψSeq m-ψ)) Z ?_
  have O:Tendsto (λm:ℕ=>(1:ℝ)/((m:ℝ)+1)) atTop (nhds 0):=
   cM
  simpa using O.const_mul C
 have t:ψ∈(cG E).topologicalClosure:=
  p4 g j
 refine⟨ψ,t,λK S=>?_⟩
 apply jD.mp
 apply norm_le_zero_iff.mp
 have Y:Tendsto (λn=>‖φ K-ψSeq n K‖) atTop (nhds ‖φ K-ψ K‖):=
  (cN.sub (d K)).norm
 have F:Tendsto (λn:ℕ=>(1/((n:ℝ)+1))*‖K‖) atTop (nhds 0):=by
  have O:Tendsto (λn:ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (nhds 0):=
   cM
  simpa using O.mul_const ‖K‖
 exact jS Y F (aX λn=>f n K S)
end FederSaphar
theorem jJ
 {E:Type 0} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
 [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℂ E)]
 (g:¬ FiniteDimensional ℂ E)
 (e:Superreflexive E)
 (h:HereditarilyIndecomposable E)
 (P:ℕ->(E →L[ℂ] E))
 (C:ℝ) (i:0<=C) (b:∀n,‖P n‖<=C)
 (d:∀n,FiniteDimensional ℂ (LinearMap.range (P n:E →ₗ[ℂ] E)))
 (a:∀x:E,Tendsto (λn=>P n x) atTop (nhds x))
 (f:∀T:E →L[ℂ] E,∃c:ℂ,IsCompactOperator ((T-c•(1:E →L[ℂ] E)):E->E)) :
 jA.{u}:=
 kB g e h f
  (l8 (gF e) P C i b d
   a)
section ShiftUniformConvexity
theorem kK
 {L:Type u} [NormedAddCommGroup L] [NormedSpace ℂ L]
 {H:Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {E₀:Type u} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
 (π:L →ₗ[ℂ] E₀) (ι₁:L →ₗ[ℂ] H) (S:L →ₗ[ℂ] L)
 (D:∀v:L,π (S v)=π v)
 (hS0:∀v:L,‖S v‖=(1/2:ℝ)*‖v‖)
 (hS1:∀v:L,‖ι₁ (S v)‖=2*‖ι₁ v‖)
 (g:∀v:L,‖π v‖^2<=‖v‖^2+‖ι₁ v‖^2)
 (w:∀(x:E₀) (η:ℝ),0<η->∃v:L,π v=x/\‖v‖^2+‖ι₁ v‖^2<‖x‖^2+η) :
 UniformConvexSpace E₀:=by
 have m:∀(n:ℕ) (v:L),‖S^[n] v‖=(1/2:ℝ)^n*‖v‖:=by
  intro n
  induction n with
  | zero=>intro v;simp
  | succ n ih=>
   intro v
   rw[eK,hS0,ih,lJ]
   ring
 have l:∀(n:ℕ) (v:L),‖ι₁ (S^[n] v)‖=(2:ℝ)^n*‖ι₁ v‖:=by
  intro n
  induction n with
  | zero=>intro v;simp
  | succ n ih=>
   intro v
   rw[eK,hS1,ih,lJ]
   ring
 have j:∀(n:ℕ) (v:L),π (S^[n] v)=π v:=by
  intro n
  induction n with
  | zero=>intro v;rfl
  | succ n ih=>
   intro v
   rw[eK,D,ih]
 refine⟨λε hε=>?_⟩
 have T:0<(ε/2)^2:=by positivity
 obtain⟨n,hn⟩:=nN (show 0<(ε/2)^2/4 by positivity)
  (show (1/4:ℝ)<1 by norm_num)
 let δ₀:ℝ:=min (1/2) (((ε/2)^2/4)/(4:ℝ)^n)
 have A:0<δ₀:=lt_min (by norm_num) (by positivity)
 have B:δ₀<1:=fM (dE _ _) (by norm_num)
 have z:(4:ℝ)^n*δ₀<=(ε/2)^2/4:=by
  have e:δ₀<=((ε/2)^2/4)/(4:ℝ)^n:=cU _ _
  have Z:(0:ℝ)<(4:ℝ)^n:=by positivity
  exact (xG Z).mp e
 let δ:ℝ:=2*(1-√(1-δ₀))
 have o:0<δ:=by
  have h3:√(1-δ₀)<1:=by
   rw[Real.sqrt_lt' fY]
   linarith
  linarith
 refine⟨δ,o,?_⟩
 intro x hx y U h0
 have t:‖(1/2:ℂ)•(x+y)‖^2<=1-δ₀:=by
  by_contra O
  push Not at O
  have Y:(ε/2)^2/2<(ε/2)^2-((1/4:ℝ)^n+(4:ℝ)^n*δ₀):=by linarith
  let η:ℝ:=((ε/2)^2/2)/(2*((1/4:ℝ)^n+(4:ℝ)^n))
  have f:0<η:=by positivity
  rcases w x η f with ⟨u,r,s⟩
  rcases w y η f with ⟨v,p,q⟩
  rw[hx,gO]at s
  rw[U,gO]at q
  let a:L:=(1/2:ℂ)•(u+v)
  let b:L:=(1/2:ℂ)•(u-v)
  have G:π a=(1/2:ℂ)•(x+y):=by simp[a,aY,c6,r,p]
  have F:π b=(1/2:ℂ)•(x-y):=by simp[b,aY,d4,r,p]
  have ha0:‖a‖^2<=(‖u‖^2+‖v‖^2)/2:=by
   have e:‖a‖<=(‖u‖+‖v‖)/2:=by
    rw[show a=(1/2:ℂ)•(u+v) from rfl,bY]
    have c:‖(1/2:ℂ)‖=1/2:=by simp
    rw[c]
    linarith[bR u v]
   have Q:‖a‖^2<=((‖u‖+‖v‖)/2)^2:=by
    nlinarith[aH a]
   nlinarith[aB (‖u‖-‖v‖)]
  have h5:‖b‖^2<=(‖u‖^2+‖v‖^2)/2:=by
   have e:‖b‖<=(‖u‖+‖v‖)/2:=by
    rw[show b=(1/2:ℂ)•(u-v) from rfl,bY]
    have c:‖(1/2:ℂ)‖=1/2:=by simp
    rw[c]
    linarith[d6 u v]
   have Q:‖b‖^2<=((‖u‖+‖v‖)/2)^2:=by
    nlinarith[aH b]
   nlinarith[aB (‖u‖-‖v‖)]
  have R:‖ι₁ a‖^2+‖ι₁ b‖^2=(‖ι₁ u‖^2+‖ι₁ v‖^2)/2:=by
   have W:=rA (𝕜:=ℂ) (ι₁ u) (ι₁ v)
   have ha1:‖ι₁ a‖=(1/2:ℝ)*‖ι₁ u+ι₁ v‖:=by
    rw[show ι₁ a=(1/2:ℂ)•(ι₁ u+ι₁ v) by simp[a,aY,c6],bY]
    simp
   have P:‖ι₁ b‖=(1/2:ℝ)*‖ι₁ u-ι₁ v‖:=by
    rw[show ι₁ b=(1/2:ℂ)•(ι₁ u-ι₁ v) by simp[b,aY,d4],bY]
    simp
   rw[ha1,P,bK,bK]
   linarith[W]
  have k:‖π a‖^2+‖ι₁ b‖^2<1+η:=by
   have e:‖π a‖^2<=‖a‖^2+‖ι₁ a‖^2:=g a
   linarith
  have h:‖ι₁ b‖^2<δ₀+η:=by
   rw[G]at k
   linarith
  have i:‖b‖^2<1+η:=by
   have e:‖u‖^2<1+η:=by linarith[aB ‖ι₁ u‖]
   have Q:‖v‖^2<1+η:=by linarith[aB ‖ι₁ v‖]
   linarith
  have C:‖π (S^[n] b)‖^2<=(1/4:ℝ)^n*‖b‖^2+(4:ℝ)^n*‖ι₁ b‖^2:=by
   have e:=g (S^[n] b)
   rw[m n b,l n b,bK,bK]at e
   have M:((1/2:ℝ)^n)^2=(1/4:ℝ)^n:=by
    rw[<-k7,c9,k7];norm_num
   have K:((2:ℝ)^n)^2=(4:ℝ)^n:=by
    rw[<-k7,c9,k7];norm_num
   rw[M,K]at e
   exact e
  have X:(ε/2)^2<=‖π (S^[n] b)‖^2:=by
   rw[j n b,F,bY]
   have c:‖(1/2:ℂ)‖=1/2:=by simp
   rw[c]
   have N:ε/2<=1/2*‖x-y‖:=by linarith
   exact aI (by positivity) N 2
  have V:(1/4:ℝ)^n*‖b‖^2+(4:ℝ)^n*‖ι₁ b‖^2 <
   (1/4:ℝ)^n*(1+η)+(4:ℝ)^n*(δ₀+η):=
   kG
    (kM i (by positivity))
    (kM h (by positivity))
  have J:((1/4:ℝ)^n+(4:ℝ)^n)*η=(ε/2)^2/4:=by
   have E:(0:ℝ)<(1/4:ℝ)^n+(4:ℝ)^n:=by positivity
   change ((1/4:ℝ)^n+(4:ℝ)^n)*(((ε/2)^2/2)/(2*((1/4:ℝ)^n+(4:ℝ)^n)))=_
   field_simp [E.ne']
   ring
  have I:(1/4:ℝ)^n*(1+η)+(4:ℝ)^n*(δ₀+η) =
   (1/4:ℝ)^n+(4:ℝ)^n*δ₀+((1/4:ℝ)^n+(4:ℝ)^n)*η:=by ring
  linarith
 have d:‖(1/2:ℂ)•(x+y)‖<=√(1-δ₀):=by
  rw[<-cX (aH _)]
  exact dO t
 rw[bY]at d
 have c:‖(1/2:ℂ)‖=1/2:=by simp
 rw[c]at d
 have:‖x+y‖<=2*√(1-δ₀):=by linarith
 linarith
theorem pX {E₀:Type u}[NormedAddCommGroup E₀][NormedSpace ℝ E₀]
 [UniformConvexSpace E₀]:UniformConvexSpace (Completion E₀):=by
 refine⟨λε I=>?_⟩
 rcases n7 (E:=E₀) (ε:=ε/2) (by linarith) with ⟨δ,J,s⟩
 refine⟨δ/2,by linarith,?_⟩
 intro x hx y B K
 have z:DenseRange ((↑):E₀->Completion E₀):=
  mI
 let r:ℝ:=min (min (ε/16) (δ/16)) (1/4)
 have f:0<r:=by positivity
 obtain⟨u,G⟩:=fO.mp (z x) r f
 obtain⟨v,D⟩:=fO.mp (z y) r f
 have n:‖(u:Completion E₀)-x‖<r:=by
  simpa [bX,fH] using G
 have m:‖(v:Completion E₀)-y‖<r:=by
  simpa [bX,fH] using D
 have e:|‖u‖-1|<r:=by
  have c:‖(u:Completion E₀)‖=‖u‖:=dB u
  rw[<-hx,<-c]
  exact fM (abs_norm_sub_norm_le _ _) n
 have d:|‖v‖-1|<r:=by
  have c:‖(v:Completion E₀)‖=‖v‖:=dB v
  rw[<-B,<-c]
  exact fM (abs_norm_sub_norm_le _ _) m
 have b:0<‖u‖:=by
  have q:r<=1/4:=cU _ _
  linarith[(abs_lt.mp e).1]
 have a:0<‖v‖:=by
  have q:r<=1/4:=cU _ _
  linarith[(abs_lt.mp d).1]
 let u':E₀:=‖u‖⁻¹•u
 let v':E₀:=‖v‖⁻¹•v
 have i:‖u'‖=1:=by
  rw[bY,aG (iD.mpr b.le),cO b.ne']
 have h:‖v'‖=1:=by
  rw[bY,aG (iD.mpr a.le),cO a.ne']
 have p:‖u'-u‖<r:=by
  have j:u'-u=(‖u‖⁻¹-1)•u:=by rw[oD,eQ]
  rw[j,bY,dV]
  have c:|‖u‖⁻¹-1| *‖u‖=|1-‖u‖|:=by
   calc
    |‖u‖⁻¹-1| *‖u‖=|‖u‖⁻¹-1| *|‖u‖|:=by rw[kH b]
    _=|(‖u‖⁻¹-1)*‖u‖|:=(oY _ _).symm
    _=|1-‖u‖|:=by rw[uW,cO b.ne',bS]
  rw[c,tL]
  exact e
 have o:‖v'-v‖<r:=by
  have j:v'-v=(‖v‖⁻¹-1)•v:=by rw[oD,eQ]
  rw[j,bY,dV]
  have c:|‖v‖⁻¹-1| *‖v‖=|1-‖v‖|:=by
   calc
    |‖v‖⁻¹-1| *‖v‖=|‖v‖⁻¹-1| *|‖v‖|:=by rw[kH a]
    _=|(‖v‖⁻¹-1)*‖v‖|:=(oY _ _).symm
    _=|1-‖v‖|:=by rw[uW,cO a.ne',bS]
  rw[c,tL]
  exact d
 have F:‖(u':Completion E₀)-x‖<2*r:=by
  have k:(u':Completion E₀)-x =
   ((u'-u:E₀):Completion E₀)+((u:Completion E₀)-x):=by
   rw[jX];abel
  rw[k]
  calc
   ‖((u'-u:E₀):Completion E₀)+((u:Completion E₀)-x)‖
    <= ‖((u'-u:E₀):Completion E₀)‖+‖(u:Completion E₀)-x‖:=
     bR _ _
   _=‖u'-u‖+‖(u:Completion E₀)-x‖:=by rw[dB]
   _<r+r:=kG p n
   _=2*r:=by ring
 have C:‖(v':Completion E₀)-y‖<2*r:=by
  have k:(v':Completion E₀)-y =
   ((v'-v:E₀):Completion E₀)+((v:Completion E₀)-y):=by
   rw[jX];abel
  rw[k]
  calc
   ‖((v'-v:E₀):Completion E₀)+((v:Completion E₀)-y)‖
    <= ‖((v'-v:E₀):Completion E₀)‖+‖(v:Completion E₀)-y‖:=
     bR _ _
   _=‖v'-v‖+‖(v:Completion E₀)-y‖:=by rw[dB]
   _<r+r:=kG o m
   _=2*r:=by ring
 have t:r<=ε/16:=bD (dE _ _) (dE _ _)
 have w:r<=δ/16:=bD (dE _ _) (cU _ _)
 have l:ε/2<=‖u'-v'‖:=by
  have c:x-y=((u'-v':E₀):Completion E₀) -
   ((u':Completion E₀)-x)+((v':Completion E₀)-y):=by
   rw[jX];abel
  have L:‖x-y‖<=‖u'-v'‖+‖(u':Completion E₀)-x‖ +
   ‖(v':Completion E₀)-y‖:=by
   rw[c]
   calc
    ‖((u'-v':E₀):Completion E₀) -
     ((u':Completion E₀)-x)+((v':Completion E₀)-y)‖
     <= ‖((u'-v':E₀):Completion E₀) -
      ((u':Completion E₀)-x)‖+‖(v':Completion E₀)-y‖:=
      bR _ _
    _<=‖((u'-v':E₀):Completion E₀)‖ +
     ‖(u':Completion E₀)-x‖+‖(v':Completion E₀)-y‖:=
     bC (d6 _ _) le_rfl
    _=‖u'-v'‖+‖(u':Completion E₀)-x‖ +
     ‖(v':Completion E₀)-y‖:=by rw[dB]
  linarith
 have H:‖u'+v'‖<=2-δ:=s i h l
 have g:x+y=((u'+v':E₀):Completion E₀) -
  ((u':Completion E₀)-x)-((v':Completion E₀)-y):=by
  rw[Completion.coe_add];abel
 have A:‖x+y‖<=‖u'+v'‖+‖(u':Completion E₀)-x‖ +
  ‖(v':Completion E₀)-y‖:=by
  rw[g]
  calc
   ‖((u'+v':E₀):Completion E₀) -
    ((u':Completion E₀)-x)-((v':Completion E₀)-y)‖
    <= ‖((u'+v':E₀):Completion E₀) -
     ((u':Completion E₀)-x)‖+‖(v':Completion E₀)-y‖:=
     d6 _ _
   _<=‖((u'+v':E₀):Completion E₀)‖ +
    ‖(u':Completion E₀)-x‖+‖(v':Completion E₀)-y‖:=
    bC (d6 _ _) le_rfl
   _=‖u'+v'‖+‖(u':Completion E₀)-x‖ +
    ‖(v':Completion E₀)-y‖:=by rw[dB]
 linarith
theorem lL
 {L:Type u} [NormedAddCommGroup L] [NormedSpace ℂ L]
 {H:Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 {E₀:Type u} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
 (π:L →ₗ[ℂ] E₀) (ι₁:L →ₗ[ℂ] H) (S:L →ₗ[ℂ] L)
 (b:∀v:L,π (S v)=π v)
 (hS0:∀v:L,‖S v‖=(1/2:ℝ)*‖v‖)
 (hS1:∀v:L,‖ι₁ (S v)‖=2*‖ι₁ v‖)
 (a:∀v:L,‖π v‖^2<=‖v‖^2+‖ι₁ v‖^2)
 (c:∀(x:E₀) (η:ℝ),0<η->∃v:L,π v=x/\‖v‖^2+‖ι₁ v‖^2<‖x‖^2+η) :
 Superreflexive (Completion E₀):=by
 have:UniformConvexSpace E₀:=
  kK π ι₁ S b hS0 hS1 a c
 have:UniformConvexSpace (Completion E₀):=pX
 exact⟨Completion E₀,inferInstance,inferInstance,inferInstance,
  ⟨ContinuousLinearEquiv.refl ℂ _⟩⟩
end ShiftUniformConvexity
section BlockEstimateToMain
private lemma o5 {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 [TopologicalSpace.SeparableSpace (StrongDual ℂ E)]
 (H:Surjective (inclusionInDoubleDual ℂ E))
 (W:Submodule ℂ E) (Q:IsClosed (W:Set E))
 (u:ℕ->W) (R:ℝ) (hR:0<=R) (i:∀n,‖u n‖<=R) :
 ∃(φ:ℕ->ℕ) (w:W),StrictMono φ /\
  ∀f:StrongDual ℂ E,Tendsto (λn=>f (u (φ n))) atTop (nhds (f w)):=by
 have:Nonempty (StrongDual ℂ E):=⟨0⟩
 obtain⟨fSeq,A⟩:=jF (StrongDual ℂ E)
 let K:ℕ->Type:=λk=>Metric.closedBall (0:ℂ) (R*‖fSeq k‖)
 have:∀k,CompactSpace (K k):=λk=>
  l6.mp (isCompact_closedBall (0:ℂ) (R*‖fSeq k‖))
 let seqP:ℕ->∀k,K k:=λn k=>
  ⟨fSeq k (u n),by
   rw[cA,dL]
   calc
    ‖fSeq k (u n)‖<=‖fSeq k‖*‖(u n:E)‖:=(fSeq k).le_opNorm _
    _<=‖fSeq k‖*R:=aA (i n) (aH _)
    _=R*‖fSeq k‖:=c9 _ _⟩
 rcases (vG (X:=∀k,K k)).isSeqCompact (λn=>iH (seqP n)) with
  ⟨L,_,φ,v,C⟩
 have o:∀k:ℕ,
  Tendsto (λn=>fSeq k (u (φ n))) atTop (nhds (L k).1):=by
  intro k
  have S:=((continuous_apply k).continuousAt.tendsto.comp C)
  exact cR.continuousAt.tendsto.comp S
 have p:∀f:StrongDual ℂ E,
  ∃z:ℂ,Tendsto (λn=>f (u (φ n))) atTop (nhds z):=by
  intro f
  refine d7 (eT.mpr λε hε=>?_)
  have T:0<ε/(3*(R+1)):=by positivity
  obtain⟨k,hk⟩:=fO.mp (A f) (ε/(3*(R+1))) T
  have h4:‖f-fSeq k‖<ε/(3*(R+1)):=by
   simpa [bX] using hk
  have B:=(o k).cauchySeq
  rcases eT.mp B (ε/3) (by positivity) with ⟨N,hN⟩
  refine⟨N,λm hm n hn=>?_⟩
  rw[bX]
  have h5:f (u (φ m))-f (u (φ n)) =
   (f-fSeq k) (u (φ m))+(fSeq k (u (φ m))-fSeq k (u (φ n))) -
   (f-fSeq k) (u (φ n)):=by
   change f (u (φ m))-f (u (φ n)) =
    (f (u (φ m))-fSeq k (u (φ m)))+(fSeq k (u (φ m))-fSeq k (u (φ n))) -
    (f (u (φ n))-fSeq k (u (φ n)))
   ring
  rw[h5]
  have s:∀j,‖(f-fSeq k) (u (φ j))‖<ε/3:=λj=>by
   calc
    ‖(f-fSeq k) (u (φ j))‖<=‖f-fSeq k‖*‖(u (φ j):E)‖:=(f-fSeq k).le_opNorm _
    _<=‖f-fSeq k‖*(R+1):=
     aA (bD (i (φ j)) (by linarith)) (aH _)
    _<(ε/(3*(R+1)))*(R+1):=
     j1 h4 (by positivity)
    _=ε/3:=by field_simp [show R+1≠0 by positivity]
  have O:‖fSeq k (u (φ m))-fSeq k (u (φ n))‖<ε/3:=by
   simpa [bX] using hN m hm n hn
  calc
   ‖(f-fSeq k) (u (φ m))+(fSeq k (u (φ m))-fSeq k (u (φ n))) -
    (f-fSeq k) (u (φ n))‖
    <= ‖(f-fSeq k) (u (φ m))+(fSeq k (u (φ m))-fSeq k (u (φ n)))‖ +
     ‖(f-fSeq k) (u (φ n))‖:=d6 _ _
   _<=‖(f-fSeq k) (u (φ m))‖+‖fSeq k (u (φ m))-fSeq k (u (φ n))‖ +
    ‖(f-fSeq k) (u (φ n))‖:=bC (bR _ _) le_rfl
   _<ε/3+ε/3+ε/3:=kG (kG (s m) O) (s n)
   _=ε:=by ring
 choose limVal d using p
 let Φ:StrongDual ℂ (StrongDual ℂ E):=
  LinearMap.mkContinuous
   {
    toFun:=limVal
    map_add':=λf g=>
     d8 (d (f+g))
      (by
       have h:(λn=>(f+g) (u (φ n)))=λn=>f (u (φ n))+g (u (φ n)):=
        funext λn=>rfl
       simpa [h] using (d f).add (d g))
    map_smul':=λc f=>
     d8 (d (c•f))
      (by
       have h:(λn=>(c•f) (u (φ n)))=λn=>c•f (u (φ n)):=
        funext λn=>rfl
       simpa [h] using (d f).const_smul c) }
   R (λf=>by
    refine oB (d f).norm (aX λn=>?_)
    calc
     ‖f (u (φ n))‖<=‖f‖*‖(u (φ n):E)‖:=f.le_opNorm _
     _<=‖f‖*R:=aA (i (φ n)) (aH _)
     _=R*‖f‖:=c9 _ _)
 rcases H Φ with ⟨x,hx⟩
 have q:∀f:StrongDual ℂ E,
  Tendsto (λn=>f (u (φ n))) atTop (nhds (f x)):=by
  intro f
  have h3:limVal f=f x:=(cD (λF=>F f) hx).symm
  rw[<-h3]
  exact d f
 have U:x∈W:=by
  by_contra G
  rcases geometric_hahn_banach_closed_point (W.restrictScalars ℝ).convex Q G with
   ⟨gR,r,M,h7⟩
  have e:∀y∈W,gR y=0:=by
   intro y D
   by_contra Z
   let t:ℝ:=(|r|+1)/gR y
   have V:t•y∈W:=by
    have:(t:ℂ)•y∈W:=W.smul_mem (t:ℂ) D
    simpa [g8] using this
   have J:=M (t•y) V
   rw[aY,aO]at J
   have h:t*gR y=|r|+1:=kE _ Z
   rw[h]at J
   linarith[iC r]
  let gC:StrongDual ℂ E:=
   LinearMap.mkContinuous
    {
     toFun:=λz=>Complex.ofReal (gR z)-Complex.I*Complex.ofReal (gR (Complex.I•z))
     map_add':=λa b=>by simp only[sW,c6,rM];ring
     map_smul':=λc z=>by
      have S:c•z=c.re•z+c.im•(Complex.I•z):=by
       rw[<-g8,<-g8,e7,<-add_smul]
       congr 1
       exact (nU c).symm
      have h2:Complex.I•(c•z)=c.re•(Complex.I•z)-c.im•z:=by
       rw[e7,show Complex.I*c=((c.re:ℂ)*Complex.I)-(c.im:ℂ) by
        apply uU<;>simp,oD,mul_smul,g8,g8]
      rw[h2,S,c6,d4,gR.map_smul c.re,gR.map_smul c.im,
       gR.map_smul c.re,gR.map_smul c.im]
      simp only[aO,rM,Complex.ofReal_sub,cJ]
      apply uU<;>(simp;try ring) }
    (2*‖gR‖) (λz=>by
     calc
      ‖Complex.ofReal (gR z)-Complex.I*Complex.ofReal (gR (Complex.I•z))‖
       <= ‖Complex.ofReal (gR z)‖+‖Complex.I*Complex.ofReal (gR (Complex.I•z))‖:=
        d6 _ _
      _=‖gR z‖+‖gR (Complex.I•z)‖:=by
       simp only[d1,vN,bS,aF]
      _<=‖gR‖*‖z‖+‖gR‖*‖Complex.I•z‖:=
       bC (gR.le_opNorm z) (gR.le_opNorm (Complex.I•z))
      _=2*‖gR‖*‖z‖:=by
       rw[bY,vN,bS];ring)
  have l:∀y∈W,gC y=0:=λy D=>by
   change Complex.ofReal (gR y)-Complex.I*Complex.ofReal (gR (Complex.I•y))=0
   rw[e y D,e (Complex.I•y) (W.smul_mem Complex.I D)]
   simp
  have P:gC x=0:=by
   have h0:Tendsto (λn=>gC (u (φ n))) atTop (nhds 0):=by
    have h:(λn=>gC (u (φ n)))=λ_=>0:=funext λn=>l _ (u (φ n)).2
    rw[h];exact cN
   exact d8 (q gC) h0
  have Y:(gC x).re=gR x:=by
   change (Complex.ofReal (gR x)-Complex.I*Complex.ofReal (gR (Complex.I•x))).re=gR x
   simp
  have h6:gR x=0:=by rw[<-Y,P];simp
  have h8:(0:ℝ)<r:=by
   have:=M 0 (W.zero_mem)
   rwa [eR]at this
  linarith
 exact⟨φ,⟨x,U⟩,v,q⟩
private lemma pY {E:Type u}
 [NormedAddCommGroup E] [NormedSpace ℂ E]
 (P:E →L[ℂ] E) (d:FiniteDimensional ℂ (LinearMap.range (P:E →ₗ[ℂ] E)))
 (u:ℕ->E) (e:∀f:StrongDual ℂ E,Tendsto (λn=>f (u n)) atTop (nhds 0)) :
 Tendsto (λn=>P (u n)) atTop (nhds 0):=by
 let R:=LinearMap.range (P:E →ₗ[ℂ] E)
 have:FiniteDimensional ℂ R:=d
 let b:=Module.finBasis ℂ R
 let Pcod:E →L[ℂ] R:=P.codRestrict R λx=>⟨x,rfl⟩
 let coord:Fin (Module.finrank ℂ R)->StrongDual ℂ E:=λi=>
  (LinearMap.toContinuousLinearMap (b.coord i)).comp Pcod
 have c:∀n,P (u n)=∑i:Fin (Module.finrank ℂ R),coord i (u n)•(b i:E):=by
  intro n
  have h:=b.sum_repr ⟨P (u n),⟨u n,rfl⟩⟩
  have g:(↑(∑i,b.repr ⟨P (u n),⟨u n,rfl⟩⟩ i•b i):E)=P (u n):=
   cD Subtype.val h
  rw[<-g,AddSubmonoidClass.coe_finsetSum]
  refine aE rfl λi _=>rfl
 have a:Tendsto (λn=>∑i:Fin (Module.finrank ℂ R),coord i (u n)•(b i:E))
  atTop (nhds (∑i:Fin (Module.finrank ℂ R),(0:ℂ)•(b i:E))):=
  fT _ λi _=>(e (coord i)).smul_const (b i:E)
 simp only[oO,Finset.sum_const_zero]at a
 simpa only[<-c] using a
end BlockEstimateToMain
end
end OMA.S_mo_410120.Reduction
namespace OMA.S_mo_410120.HI
open MeasureTheory
noncomputable section
abbrev Cir:Type:=AddCircle (1:ℝ)
abbrev aT:Type:=C(Cir,ℂ)
abbrev Vec:Type:=ℕ →₀ aT
def n1 (a:aT):ℝ:=∫t,‖a t‖ ∂haarAddCircle
def n2 (a:aT):ℝ:=√(∫t,‖a t‖^2 ∂haarAddCircle)
def l2 (F:Vec):ℝ:=√(∑i∈F.support,n2 (F i)^2)
def pair (f F:Vec):aT:=∑i∈f.support,f i*F i
def cut (a b:ℕ) (F:Vec):Vec:=F.filter (λi=>a<=i/\i<b)
def rz:ℕ->aT
 | 0=>0
 | (n+1)=>TopologicalSpace.denseSeq aT n
def rv (q:ℕ →₀ ℕ):Vec:=q.mapRange rz rfl
abbrev Grp:Type:=ℕ×(ℕ →₀ ℚ)×(ℕ →₀ (ℕ →₀ ℕ))
def lab (G:Grp):ℕ:=G.1
def co (G:Grp) (g:ℕ):ℝ:=((G.2.1 g:ℚ):ℝ)
def bv (G:Grp) (g:ℕ):Vec:=rv (G.2.2 g)
def bE (G:Grp):Vec:=∑g∈G.2.1.support,((co G g:ℝ):ℂ)•bv G g
def eV (G:Grp):Finset ℕ:=G.2.1.support.biUnion λg=>(G.2.2 g).support
def dd (n:ℕ):ℕ:=2^(4*(n+6))
def ww (n:ℕ):ℝ:=1/2^(n+6)
def c7 (sg:ℕ×List Grp->ℕ):Prop:=
 Injective sg/\(∀p,Odd (sg p)) /\
 ∀p:ℕ×List Grp,dd p.1<sg p /\
  ∀G∈p.2,lab G<sg p/\∀i∈eV G,i<sg p
def IsChain (sg:ℕ×List Grp->ℕ) (n:ℕ) (G:ℕ->Grp):Prop:=
 (∃k,lab (G 0)=2*Nat.pair n k)/\dd n<=lab (G 0) /\
 (∀j,j+1<dd n->lab (G (j+1))=sg (n,(List.range (j+1)).map G)) /\
 ∀i j,i<j->j<dd n->∀a∈eV (G i),∀b∈eV (G j),a<b
def Dom (Psi:Vec->ℕ->ℝ) (g:ℕ) (b:Vec):Prop:=∀F:Vec,n1 (pair b F)<=Psi F g
def Adm (A:ℕ->Set (ℕ->ℝ)) (Psi:Vec->ℕ->ℝ) (G:Grp):Prop:=
 (∑g∈G.2.1.support,co G g^2<=1) /\
 (∃c∈A (lab G),∀g,|co G g|<=2*c g) /\
 ∀g∈G.2.1.support,Dom Psi g (bv G g)
def gN (A:ℕ->Set (ℕ->ℝ)) (sg:ℕ×List Grp->ℕ) (Psi:Vec->ℕ->ℝ) (n N:ℕ)
 (G:ℕ->ℕ->Grp) (a:ℕ->ℕ):Prop:=
 Monotone a/\∀k<N,IsChain sg n (G k)/\∀j<dd n,Adm A Psi (G k j)
def cE (n N:ℕ) (G:ℕ->ℕ->Grp) (a:ℕ->ℕ) (F:Vec):ℝ:=
 √(∑k∈range N,
  (ww n*n1 (pair (∑j∈range (dd n),bE (G k j)) (cut (a k) (a (k+1)) F)))^2)
structure bQ (A:ℕ->Set (ℕ->ℝ)) (sg:ℕ×List Grp->ℕ) (Psi:Vec->ℕ->ℝ):Prop where
 nonneg:∀F g,0<=Psi F g
 even:∀F i,Psi F (2*i)=n2 (F i)
 lower:∀F n N G a,gN A sg Psi n N G a->ww n*l2 F+cE n N G a F<=Psi F (2*n+1)
 upper:∀F n (B:ℝ),(∀N G a,gN A sg Psi n N G a->cE n N G a F<=B)->0<=B ->
  Psi F (2*n+1)<=ww n*l2 F+B
 bound:∀F n,Psi F (2*n+1)<=4*ww n*∑i∈F.support,n2 (F i)
def Wn (Psi:Vec->ℕ->ℝ) (F:Vec):ℝ:=√(∑' g,Psi F g^2)
structure IsW (W:Vec->ℝ):Prop where
 add:∀F G,W (F+G)<=W F+W G
 smul:∀(c:ℂ) F,W (c•F)=‖c‖*W F
 mul:∀(h:aT) (r:ℝ) F,(∀t,‖h t‖<=r)->W (F.mapRange (λa=>h*a) (mul_zero h))<=r*W F
 l2le:∀F,l2 F<=W F
 le:∀F,W F<=2*∑i∈F.support,n2 (F i)
 cut2:∀F (a:ℕ->ℕ) N,Monotone a ->
  ∑k∈range N,W (cut (a k) (a (k+1)) F)^2<=W F^2
abbrev bL:Type:=ℕ →₀ (ℤ →₀ ℂ)
def bdr (r:ℝ) (p:ℤ →₀ ℂ):aT:=∑k∈p.support,(p k*((r^k:ℝ):ℂ))•fourier (T:=(1:ℝ)) k
def ev1 (p:ℤ →₀ ℂ):ℂ:=∑k∈p.support,p k
def bd (r:ℝ) (F:bL):Vec:=F.mapRange (bdr r) (by simp[bdr])
def proj (F:bL):ℕ →₀ ℂ:=F.mapRange ev1 (by simp[ev1])
def eN (W:Vec->ℝ) (x:ℕ →₀ ℂ):ℝ:=
 √(sInf {s:ℝ | ∃F:bL,proj F=x/\s=W (bd (1/2) F)^2+l2 (bd 2 F)^2})
def d0 (a b:ℕ) (x:ℕ →₀ ℂ):ℕ →₀ ℂ:=x.filter (λi=>a<=i/\i<b)
def j7 (mu:ℕ->ℝ) (a b:ℕ):Prop:=
 (∀g,0<=mu g)/\(∀g,mu g≠0->a<=g/\g<b)/\∑g∈range b,mu g=1
structure g6 (A:ℕ->Set (ℕ->ℝ)):Prop where
 basic:∀h,∀c∈A h,∃b,(∀g,0<=c g)/\(∀g,c g≠0->g<b) /\
  ∑g∈range b,c g^2=1/\∀g,c g<=1/2^(h+1)
 orth:∀h h':ℕ,h≠h'->∀c∈A h,∀c'∈A h',∀b,
  ∑g∈range b,c g*c' g<=1/2^(min h h')
 select:∀(h:ℕ) (e:ℝ),0<e->∃(q:ℕ) (L:ℕ->ℕ) (Good:ℕ->(ℕ->ℝ)->Prop),1<=q /\
  (∀(M:ℕ) (mu:ℕ->ℕ->ℝ) (t:ℕ->ℕ),Monotone t->M<=t 0 ->
   (∀i<L M,j7 (mu i) (t i) (t (i+1))) ->
   ∃I⊆range (L M),I.Nonempty/\Good M (λg=>(1/(I.card:ℝ))*∑i∈I,mu i g)) /\
  ∀(nu:ℕ->ℕ->ℝ) (M:ℕ->ℕ),Monotone M ->
   (∀j<q,Good (M j) (nu j)/\j7 (nu j) (M j) (M (j+1))) ->
   ∃c∈A h,∀b,∑g∈range b,|(1/(q:ℝ))*∑j∈range q,nu j g-c g^2|<=e
def xN (nn:(ℕ →₀ ℂ)->ℝ):Prop:=
 ∃K:ℝ,0<=K/\∀(e:ℝ),0<=e->∀m:ℕ->ℕ,StrictMono m ->
  ∀x w r s:ℕ->(ℕ →₀ ℂ),
   (∀i,d0 (m i) (m (i+1)) (x i)=x i)->(∀i,d0 (m i) (m (i+1)) (w i)=w i) ->
   (∀i,d0 (m i) (m (i+1)) (r i)=r i)->(∀i,d0 (m i) (m (i+1)) (s i)=s i) ->
   (∀i,nn (x i)=1)->(∀i,nn (w i)=1)->(∀i,nn (r i)<=e)->(∀i,nn (s i)<=e) ->
   ∀δ:ℝ,0<δ->∃(S:Finset ℕ) (a b:ℕ->ℝ),
    (∀i∈S,0<=a i/\a i<=1/\0<=b i/\b i<=1) /\
    0<nn (∑i∈S,(a i:ℂ)•x i) /\
    nn (∑i∈S,(a i:ℂ)•x i-∑i∈S,(b i:ℂ)•w i)+1<=δ*nn (∑i∈S,(a i:ℂ)•x i) /\
    nn (∑i∈S,(a i:ℂ)•r i-∑i∈S,(b i:ℂ)•s i) <=
     (K*e+δ)*nn (∑i∈S,(a i:ℂ)•x i)
structure lV (nn:(ℕ →₀ ℂ)->ℝ) (E:Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (j:(ℕ →₀ ℂ) →ₗ[ℂ] E) (P:ℕ->(E →L[ℂ] E)):Prop where
 norm_j:∀x,‖j x‖=nn x
 dense_j:DenseRange j
 P_j:∀n x,P n (j x)=j (d0 0 n x)
 range_P:∀n y,∃x,P n y=j (d0 0 n x)
 mul:∀a b,P a*P b=P (min a b)
 norm_P:∀n,‖P n‖<=1
 int_P:∀a b,a<=b->‖P b-P a‖<=1
 fin_P:∀n,FiniteDimensional ℂ (LinearMap.range (P n:E →ₗ[ℂ] E))
 strong_P:∀x:E,Tendsto (λn=>P n x) atTop (nhds x)
 dual_P:∀f:StrongDual ℂ E,Tendsto (λn=>‖f-f.comp (P n)‖) atTop (nhds 0)
 sepE:TopologicalSpace.SeparableSpace E
 sepD:TopologicalSpace.SeparableSpace (StrongDual ℂ E)
 infdim:¬ FiniteDimensional ℂ E
def ip (f F:Vec):ℂ:=∫t,pair f F t ∂haarAddCircle
def bP (al:ℕ →₀ ℝ) (b:ℕ->Vec):Vec:=∑g∈al.support,((al g:ℝ):ℂ)•b g
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Psi:Vec->ℕ->ℝ}
theorem nY {V:Type}[NormedAddCommGroup V][NormedSpace ℂ V][CompleteSpace V]
 [Nontrivial V] (a:V →L[ℂ] V) (ε:ℝ) (k:0<ε) (g:∀Z,ε*‖Z‖<=‖a Z‖)
 (f:a∈closure {y:V →L[ℂ] V | IsUnit y}):IsUnit a:=by
 obtain⟨y,⟨x,rfl⟩,b⟩:=f6.mp f (ε/2) (by positivity)
 rw[bX]at b
 have d:‖((x⁻¹:(V →L[ℂ] V)ˣ):V →L[ℂ] V)‖<=(ε/2)⁻¹:=by
  refine bT _ (by positivity) λZ=>?_
  set U:=((x⁻¹:(V →L[ℂ] V)ˣ):V →L[ℂ] V) Z with l
  have j:(x:V →L[ℂ] V) U=Z:=by
   have:((x:V →L[ℂ] V)*((x⁻¹:(V →L[ℂ] V)ˣ):V →L[ℂ] V)) Z=Z:=by simp
   exact this
  have o:‖(a-x) U‖<=ε/2*‖U‖:=
   bD ((a-x:V →L[ℂ] V).le_opNorm U) (aC b.le (aH _))
  have i:a U=(a-x) U+Z:=by
   rw[sub_apply,j,gX]
  have n:=g U
  have m:‖a U‖<=‖(a-x) U‖+‖Z‖:=by rw[i];exact bR _ _
  have h:ε/2*‖U‖<=‖Z‖:=by linarith
  calc
   ‖U‖=(ε/2)⁻¹*(ε/2*‖U‖):=by field_simp
   _<=(ε/2)⁻¹*‖Z‖:=aA h (by positivity)
 have c:0<‖((x⁻¹:(V →L[ℂ] V)ˣ):V →L[ℂ] V)‖:=Units.norm_pos _
 have e:‖a-x‖<‖((x⁻¹:(V →L[ℂ] V)ˣ):V →L[ℂ] V)‖⁻¹:=
  vE b ((le_inv_comm₀ c (by positivity)).mp d)
 exact (Units.ofNearby x a e).isUnit
theorem rE {V:Type}[NormedAddCommGroup V][NormedSpace ℂ V]
 [CompleteSpace V] [Nontrivial V] (B:V →L[ℂ] V) :
 ∃lam:ℂ,∀ε:ℝ,0<ε->∃Z:V,Z≠0/\‖B Z-lam•Z‖<ε*‖Z‖:=by
 by_contra f
 push Not at f
 have c:Continuous λlam:ℂ=>B-lam•(1:V →L[ℂ] V):=by fun_prop
 let O:Set ℂ:=(λlam:ℂ=>B-lam•(1:V →L[ℂ] V)) ⁻¹' {y | IsUnit y}
 have m:IsOpen O:=Units.isOpen.preimage c
 have n:IsClosed O:=by
  refine l7 λlam b=>?_
  obtain⟨ε,i,h⟩:=f lam
  refine nY _ ε i (λZ=>?_) ?_
  ·by_cases l:Z=0
   ·simp[l]
   ·simpa using h Z l
  ·exact c.closure_preimage_subset _ b
 have d:∀lam:ℂ,lam∈O↔lam∉spectrum ℂ B:=by
  intro lam
  rw[spectrum.notMem_iff,<-IsUnit.neg_iff,neg_sub,Algebra.algebraMap_eq_smul_one]
  rfl
 have j:O.Nonempty:=by
  by_contra a
  rw[p9]at a
  have g:spectrum ℂ B=Set.univ:=Set.eq_univ_of_forall λlam=>by
   by_contra h
   have:=(d lam).mpr h
   rw[a]at this
   exact this
  have k:=spectrum.isBounded (𝕜:=ℂ) B
  rw[g]at k
  exact NoncompactSpace.noncompact_univ (X:=ℂ) (mJ isClosed_univ k)
 have e:O=Set.univ:=IsClopen.eq_univ ⟨n,m⟩ j
 obtain⟨lam,b⟩:=spectrum.nonempty B
 exact (d lam).mp (e ▸ iH lam) b
theorem p5 {V:Type}[NormedAddCommGroup V][NormedSpace ℂ V]
 [CompleteSpace V] [Nontrivial V] (B:V →L[ℂ] V) (K:ℝ)
 (j:∀(t:ℂ) (Z:V),‖Z‖<=K*‖Z-t•B Z‖):B=0:=by
 have b:Continuous λt:ℂ=>(1:V →L[ℂ] V)-t•B:=by fun_prop
 have c:0<K:=by
  obtain⟨Z,n⟩:=exists_ne (0:V)
  have h:=j 0 Z
  simp only[oO,mP]at h
  have s:=k9.mpr n
  by_contra u
  nlinarith
 let O:Set ℂ:=(λt:ℂ=>(1:V →L[ℂ] V)-t•B) ⁻¹' {y | IsUnit y}
 have o:IsOpen O:=Units.isOpen.preimage b
 have p:IsClosed O:=by
  refine l7 λt ht=>?_
  refine nY _ K⁻¹ (by positivity) (λZ=>?_) (b.closure_preimage_subset _ ht)
  have:=j t Z
  rw[gI c]
  simpa using this
 have f:O=Set.univ:=IsClopen.eq_univ ⟨p,o⟩ ⟨0,by simp[O]⟩
 have a:∀t:ℂ,IsUnit ((1:V →L[ℂ] V)-t•B):=λt=>by
  have:t∈O:=f ▸ iH t
  exact this
 let F:ℂ->(V →L[ℂ] V):=λt=>Ring.inverse ((1:V →L[ℂ] V)-t•B)
 have g:Differentiable ℂ F:=by
  intro t
  have d:DifferentiableAt ℂ (Ring.inverse:(V →L[ℂ] V)->(V →L[ℂ] V)) ((1:V →L[ℂ] V)-t•B):=
   differentiableAt_inverse (a t)
  have k:DifferentiableAt ℂ (λt:ℂ=>(1:V →L[ℂ] V)-t•B) t:=by fun_prop
  exact DifferentiableAt.comp t d k
 have e:∀t,((1:V →L[ℂ] V)-t•B)*F t=1:=λt=>Ring.mul_inverse_cancel _ (a t)
 have l:∀t,‖F t‖<=K:=by
  intro t
  refine bT _ c.le λZ=>?_
  have d:=j t (F t Z)
  have k:F t Z-t•B (F t Z)=Z:=by
   have:=cD (λA:V →L[ℂ] V=>A Z) (e t)
   simpa using this
  rwa [k]at d
 have i:Bornology.IsBounded (Set.range F):=
  (Metric.isBounded_closedBall (x:=(0:V →L[ℂ] V)) (r:=K)).subset (by
   rintro _ ⟨t,rfl⟩
   simpa [cA] using l t)
 have m:F 1=F 0:=g.apply_eq_apply_of_bounded i 1 0
 have q:F 0=1:=by simp[F]
 have d:=e 1
 rw[m,q,gZ,eQ]at d
 simpa using d
theorem tB {F:Type}[NormedAddCommGroup F]:
 IsClosed {x:BoundedContinuousFunction ℕ F | Tendsto (λn=>x n) atTop (nhds 0)}:=by
 refine l7 λx hx=>?_
 refine gK.mpr λε e=>?_
 obtain⟨y,b,a⟩:=f6.mp hx (ε/2) (by positivity)
 obtain⟨N,d⟩:=gK.mp b (ε/2) (by positivity)
 refine⟨N,λn c=>?_⟩
 calc
  dist (x n) 0<=dist (x n) (y n)+dist (y n) 0:=wH _ _ _
  _<ε/2+ε/2:=kG (fM (BoundedContinuousFunction.dist_coe_le_dist n) a) (d n c)
  _=ε:=by ring
def eS (E:Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
 Submodule ℂ (BoundedContinuousFunction ℕ E) where
 carrier:={x | ∀f:StrongDual ℂ E,Tendsto (λn=>f (x n)) atTop (nhds 0)}
 add_mem':=λ{x y} hx a f=>by simpa using (hx f).add (a f)
 zero_mem':=λf=>by simp
 smul_mem':=λc x hx f=>by simpa using (hx f).const_mul c
def iW (E:Type) [NormedAddCommGroup E] [NormedSpace ℂ E]:Submodule ℂ (eS E) where
 carrier:={x | Tendsto (λn=>x.1 n) atTop (nhds 0)}
 add_mem':=λ{x y} hx a=>by
  have h:Tendsto (λn=>x.1 n+y.1 n) atTop (nhds (0+0)):=Tendsto.add hx a
  rw[d2]at h
  exact h
 zero_mem':=cN
 smul_mem':=λc x hx=>by
  have h:Tendsto (λn=>c•x.1 n) atTop (nhds (c•0)):=Tendsto.const_smul hx c
  rw[cQ]at h
  exact h
instance m1_isClosed_N (E:Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
 IsClosed (iW E:Set (eS E)):=
 tB.preimage cR
theorem zO (E:Type)[NormedAddCommGroup E][NormedSpace ℂ E]:
 IsClosed (eS E:Set (BoundedContinuousFunction ℕ E)):=by
 have h:(eS E:Set (BoundedContinuousFunction ℕ E)) =
  ⋂ f:StrongDual ℂ E,(λx=>ContinuousLinearMap.compLeftContinuousBounded ℕ f x) ⁻¹'
   {x:BoundedContinuousFunction ℕ ℂ | Tendsto (λn=>x n) atTop (nhds 0)}:=by
  ext x
  simp[eS]
 rw[h]
 exact isClosed_iInter λf=>tB.preimage (ContinuousLinearMap.continuous _)
def nZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T:E →L[ℂ] E) :
 eS E →L[ℂ] eS E:=
 ((T.compLeftContinuousBounded ℕ).comp (eS E).subtypeL).codRestrict (eS E)
  (λx f=>x.2 (f.comp T))
def pI {E:Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T:E →L[ℂ] E) :
 (eS E ⧸ iW E) →L[ℂ] (eS E ⧸ iW E):=
 (iW E).liftQL ((iW E).mkQL.comp (nZ T)) (λx hx=>by
  have a:Tendsto (λn=>x.1 n) atTop (nhds 0):=hx
  have h:nZ T x∈iW E:=by
   have b:=(T.continuous.tendsto 0).comp a
   rw[eR]at b
   exact b
  exact (kW (iW E)).mpr h)
theorem Dp {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E](T:E →L[ℂ] E)
 (x:eS E):pI T (Submodule.Quotient.mk x)=Submodule.Quotient.mk (nZ T x):=rfl
theorem zA {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E](A:E →L[ℂ] E)
 (z:eS E) (e:ℝ) (he:0<e)
 (h:‖(Submodule.Quotient.mk (nZ A z):eS E ⧸ iW E)‖ <
  e*‖(Submodule.Quotient.mk z:eS E ⧸ iW E)‖) :
 ∃w:ℕ->E,(∀i,‖w i‖=1) /\
  (∀f:StrongDual ℂ E,Tendsto (λn=>f (w n)) atTop (nhds 0)) /\
  ∀i,‖A (w i)‖<=e:=by
 have G:‖(Submodule.Quotient.mk (nZ A z):eS E ⧸ iW E)‖/e <
  ‖(Submodule.Quotient.mk z:eS E ⧸ iW E)‖:=by
  rw[kS he,c9];exact h
 obtain⟨q,l,H⟩:=exists_between G
 have c:0<q:=fM (by positivity) l
 have F:‖(Submodule.Quotient.mk (nZ A z):eS E ⧸ iW E)‖<e*q:=by
  rw[kS he,c9]at l;exact l
 have C:∀ᶠ n in atTop,‖A (z.1 n)‖<e*q:=by
  obtain⟨m,hm,o⟩:=Submodule.Quotient.norm_mk_lt
   (Submodule.Quotient.mk (nZ A z):eS E ⧸ iW E) (sub_pos.mpr F)
  rw[add_sub_cancel]at o
  have s:nZ A z-m∈iW E:=(o0 (iW E)).mp hm.symm
  have p:Tendsto (λn=>A (z.1 n)-m.1 n) atTop (nhds 0):=s
  have r:=p.norm
  rw[iE]at r
  filter_upwards [r.eventually (qZ (sub_pos.mpr o))] with n b
  have K:‖m.1 n‖<=‖m‖:=m.1.norm_coe_le_norm n
  have J:‖A (z.1 n)‖<=‖A (z.1 n)-m.1 n‖+‖m.1 n‖:=by
   have:=bR (A (z.1 n)-m.1 n) (m.1 n)
   rwa [gX]at this
  linarith
 have B:∃ᶠ n in atTop,q<‖z.1 n‖:=by
  by_contra t
  rw[Filter.not_frequently]at t
  obtain⟨N0,D⟩:=j6.mp t
  have u:∀n,‖(if n<N0 then 0 else z.1 n:E)‖<=q:=λn=>by
   by_cases b:n<N0
   ·simp[b,c.le]
   ·simpa [b] using D n (not_lt.mp b)
  let z':BoundedContinuousFunction ℕ E:=
   BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (λn=>if n<N0 then 0 else z.1 n) q u
  have g:∀n,N0<=n->z' n=z.1 n:=λn b=>by
   simp[z',not_lt.mpr b]
  have j:z'∈eS E:=λf=>by
   refine (z.2 f).congr' ?_
   filter_upwards [i4 N0] with n b
   rw[g n b]
  have x:z-⟨z',j⟩∈iW E:=by
   have:Tendsto (λn=>z.1 n-z' n) atTop (nhds 0):=by
    refine cN.congr' ?_
    filter_upwards [i4 N0] with n b
    rw[g n b,jN]
   exact this
  have y:(Submodule.Quotient.mk z:eS E ⧸ iW E)=Submodule.Quotient.mk ⟨z',j⟩:=
   (o0 (iW E)).mpr x
  have I:‖(Submodule.Quotient.mk z:eS E ⧸ iW E)‖<=q:=by
   rw[y]
   refine bD (p8 _ _) ?_
   exact (BoundedContinuousFunction.norm_le c.le).mpr u
  linarith
 obtain⟨φ,v,a⟩:=Filter.extraction_of_frequently_atTop (B.and_eventually C)
 refine⟨λk=>((‖z.1 (φ k)‖⁻¹:ℝ):ℂ)•z.1 (φ k),λk=>?_,λf=>?_,λk=>?_⟩
 ·have d:0<‖z.1 (φ k)‖:=c.trans (a k).1
  rw[bY,aF,mQ,oQ,cO d.ne']
 ·have r:=((z.2 f).comp v.tendsto_atTop).norm.const_mul q⁻¹
  rw[iE,mul_zero]at r
  refine squeeze_zero_norm (λk=>?_) r
  have d:0<‖z.1 (φ k)‖:=c.trans (a k).1
  rw[aY,bY,aF,mQ,oQ]
  exact aC (inv_anti₀ c (a k).1.le) (aH _)
 ·have d:0<‖z.1 (φ k)‖:=c.trans (a k).1
  rw[aY,bY,aF,mQ,oQ,gI d]
  have:=(a k)
  nlinarith[this.1,this.2]
theorem yG {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
 (K:ℝ) (J:0<=K)
 (j:∀(T:E →L[ℂ] E) (lam mu:ℂ) (e:ℝ),0<=e->∀X W:ℕ->E,
  (∀i,‖X i‖=1)->(∀i,‖W i‖=1) ->
  (∀f:StrongDual ℂ E,Tendsto (λn=>f (X n)) atTop (nhds 0)) ->
  (∀f:StrongDual ℂ E,Tendsto (λn=>f (W n)) atTop (nhds 0)) ->
  (∀i,‖T (X i)-lam•X i‖<=e)->(∀i,‖T (W i)-mu•W i‖<=e)->‖lam-mu‖<=K*e)
 (T:E →L[ℂ] E) :
 ∃c:ℂ,∀z:eS E,
  Tendsto (λn=>(T-c•(1:E →L[ℂ] E)) (z.1 n)) atTop (nhds 0):=by
 have G:CompleteSpace (eS E):=(zO E).completeSpace_coe
 have g:∀S:E →L[ℂ] E,pI S=0->∀z:eS E,
  Tendsto (λn=>S (z.1 n)) atTop (nhds 0):=by
  intro S C z
  have a:pI S (Submodule.Quotient.mk z)=0:=by rw[C];rfl
  rw[Dp]at a
  exact (kW (iW E)).mp a
 rcases subsingleton_or_nontrivial (eS E ⧸ iW E) with A | F
 ·exact⟨0,g _ (ContinuousLinearMap.ext λZ=>Subsingleton.elim _ _)⟩
 obtain⟨lam,l⟩:=rE (V:=eS E ⧸ iW E) (pI T)
 refine⟨lam,g _ ?_⟩
 set s:E →L[ℂ] E:=T-lam•(1:E →L[ℂ] E) with N
 refine p5 (V:=eS E ⧸ iW E) (pI s) K λt Z=>?_
 by_contra b
 rw[not_le]at b
 have d:0<‖Z‖:=fM (by positivity) b
 set M:ℝ:=‖Z-t•pI s Z‖/‖Z‖ with y
 have x:0<=M:=by positivity
 have I:K*M<1:=by
  rw[y,<-eG,div_lt_one d];exact b
 obtain⟨e,k,H⟩:∃e,M<e/\K*e<1:=by
  refine⟨M+(1-K*M)/(2*(K+1)),?_,?_⟩
  ·have:0<(1-K*M)/(2*(K+1)):=oV (by linarith) (by positivity)
   linarith
  ·have a:K*((1-K*M)/(2*(K+1)))<=(1-K*M)/2:=by
    rw[<-eG,fC (by positivity) (by positivity)]
    nlinarith
   rw[nA]
   linarith
 have he:0<e:=fM x k
 have m:‖Z-t•pI s Z‖<e*‖Z‖:=by
  rwa [y,kS d]at k
 obtain⟨z,rfl⟩:=oL _ Z
 obtain⟨X,r,p,q⟩:=zA ((1:E →L[ℂ] E)-t•s) z e he (by
  have a:(Submodule.Quotient.mk (nZ ((1:E →L[ℂ] E)-t•s) z):eS E ⧸ iW E) =
   Submodule.Quotient.mk z-t•pI s (Submodule.Quotient.mk z):=rfl
  rw[a];exact m)
 obtain⟨Z',B,o⟩:=l (e/(‖t‖+1)) (by positivity)
 obtain⟨z',rfl⟩:=oL _ Z'
 obtain⟨W,w,u,v⟩:=zA s z' (e/(‖t‖+1)) (by positivity) (by
  have a:(Submodule.Quotient.mk (nZ s z'):eS E ⧸ iW E) =
   pI T (Submodule.Quotient.mk z')-lam•Submodule.Quotient.mk z':=rfl
  rw[a];exact o)
 have h:=j (t•s) 1 0 e he.le X W r w p u (λi=>by
  have:=q i
  rw[fH]
  simpa using this) (λi=>by
  have a:=v i
  have D:(t•s) (W i)-(0:ℂ)•W i=t•s (W i):=by simp
  rw[D,bY]
  calc
   ‖t‖*‖s (W i)‖<=(‖t‖+1)*(e/(‖t‖+1)):=
    cB (by linarith) a (aH _) (by positivity)
   _=e:=by field_simp)
 simp only[mP,norm_one]at h
 linarith
theorem rP {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 [TopologicalSpace.SeparableSpace (StrongDual ℂ E)]
 (o:Surjective (inclusionInDoubleDual ℂ E)) (K:E →L[ℂ] E)
 (u:∀z:eS E,Tendsto (λn=>K (z.1 n)) atTop (nhds 0)) :
 IsCompactOperator (K:E->E):=by
 change IsCompactOperator (K.toLinearMap:E->E)
 rw[bH K.toLinearMap fY]
 refine isCompact_iff_isSeqCompact.mpr λzSeq e=>?_
 have j:∀n:ℕ,∃w:E,‖w‖<=1/\‖zSeq n-K w‖<1/((n:ℝ)+1):=by
  intro n
  rcases f6.mp (e n) (1/((n:ℝ)+1)) (by positivity) with
   ⟨y,⟨w,t,rfl⟩,s⟩
  refine⟨w,?_,?_⟩
  ·have h:=cA.mp t
   rwa [dL]at h
  ·simpa [bX] using s
 choose wSeq d g using j
 rcases Reduction.o5 o ⊤ isClosed_univ
  (λn=>⟨wSeq n,trivial⟩) 1 cK d with ⟨φ,w0',a,m⟩
 set w0:E:=w0'.1 with B
 have i:∀f:StrongDual ℂ E,
  Tendsto (λn=>f (wSeq (φ n)-w0)) atTop (nhds 0):=λf=>by
  have h:=(m f).sub (cN (x:=f w0))
  rw[jN]at h
  refine h.congr λn=>?_
  rw[d4]
 have b:∀n,‖wSeq (φ n)-w0‖<=1+‖w0‖:=λn=>
  bD (d6 _ _) (bC (d (φ n)) le_rfl)
 have k:Tendsto (λn=>K (wSeq (φ n)-w0)) atTop (nhds 0):=
  u ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (λn=>wSeq (φ n)-w0)
   (1+‖w0‖) b,i⟩
 have l:Tendsto (λn=>K (wSeq (φ n))) atTop (nhds (K w0)):=by
  have q:(λn=>K (wSeq (φ n)))=λn=>K (wSeq (φ n)-w0)+K w0:=
   funext λn=>by rw[d4,gX]
  rw[q]
  simpa using k.add (cN (x:=K w0))
 have c:Tendsto (λn=>zSeq (φ n)) atTop (nhds (K w0)):=by
  refine fZ.mpr ?_
  refine wJ (λn=>aH _) (λn=>?_) (by
   have A:Tendsto (λn=>(1:ℝ)/((φ n:ℝ)+1)) atTop (nhds 0):=
    cM.comp a.tendsto_atTop
   have v:=fZ.mp l
   simpa using A.add v)
  have r:zSeq (φ n)-K w0=(zSeq (φ n)-K (wSeq (φ n)))+(K (wSeq (φ n))-K w0):=by abel
  rw[r]
  exact bD (bR _ _) (bC (by simpa only[oP] using (g (φ n)).le) le_rfl)
 have p:K w0∈closure ((K.toLinearMap:E->E) '' Metric.closedBall 0 1):=
  lS.mem_of_tendsto c (aX λn=>e (φ n))
 exact⟨K w0,p,φ,a,c⟩
theorem Bw {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 (P:ℕ->(E →L[ℂ] E))
 (e:∀n,FiniteDimensional ℂ (LinearMap.range (P n:E →ₗ[ℂ] E)))
 (b:∀x:E,Tendsto (λn=>P n x) atTop (nhds x))
 (u:Fin 4->ℕ->E)
 (q:∀k,∀f:StrongDual ℂ E,Tendsto (λn=>f (u k n)) atTop (nhds 0))
 (ε:ℕ->ℝ) (g:∀i,0<ε i) :
 ∃(m:ℕ->ℕ) (idx:ℕ->ℕ),StrictMono m /\
  ∀i k,‖u k (idx i)-(P (m (i+1))-P (m i)) (u k (idx i))‖<ε i:=by
 have c:∀(i mPrev:ℕ),∃(mNext idx:ℕ),mPrev< mNext /\
  ∀k,‖u k idx-(P mNext-P mPrev) (u k idx)‖<ε i:=by
  intro i mPrev
  have s:∀ᶠ n in atTop,∀k,‖P mPrev (u k n)‖<ε i/2:=by
   rw[iS]
   intro k
   have h:=(Reduction.pY (P mPrev) (e mPrev) (u k) (q k)).norm
   rw[iE]at h
   exact h.eventually (qZ (half_pos (g i)))
  obtain⟨idx,a⟩:=s.exists
  have r:∀ᶠ l in atTop,∀k,‖u k idx-P l (u k idx)‖<ε i/2:=by
   rw[iS]
   intro k
   have o:Tendsto (λl=>‖u k idx-P l (u k idx)‖) atTop (nhds 0):=by
    simpa [jN] using ((cN (x:=u k idx)).sub (b (u k idx))).norm
   exact o.eventually (qZ (half_pos (g i)))
  obtain⟨mNext,hm,j⟩:=(r.and (iZ mPrev)).exists
  refine⟨mNext,idx,j,λk=>?_⟩
  have p:u k idx-(P mNext-P mPrev) (u k idx) =
   (u k idx-P mNext (u k idx))+P mPrev (u k idx):=by
   change u k idx-(P mNext (u k idx)-P mPrev (u k idx))=_
   abel
  rw[p]
  exact fM (bR _ _) (by linarith[a k,hm k])
 choose next idx d a using c
 let m:ℕ->ℕ:=Nat.rec 0 λi prev=>next i prev
 exact⟨m,λi=>idx i (m i),fB λi=>d i (m i),
  λi k=>a i (m i) k⟩
theorem A4 (a b:ℕ)(c:ℂ)(x:ℕ →₀ ℂ):d0 a b (c•x)=c•d0 a b x:=
 Finsupp.filter_smul
theorem D5 {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 {nn:(ℕ →₀ ℂ)->ℝ} {j:(ℕ →₀ ℂ) →ₗ[ℂ] E} {P:ℕ->(E →L[ℂ] E)} (c:lV nn E j P)
 {a b:ℕ} (d:a<=b) (y:E):∃x,d0 a b x=x/\j x=(P b-P a) y:=by
 obtain⟨z,f⟩:=c.range_P b y
 have e:P a y=P a (P b y):=by
  have h:=cD (λA:E →L[ℂ] E=>A y) (c.mul a b)
  rw[nV d]at h
  exact h.symm
 refine⟨d0 a b z,?_,?_⟩
 ·ext i
  simp only[d0,cY]
  split_ifs<;>rfl
 ·change _=P b y-P a y
  rw[e,f,c.P_j,<-d4]
  congr 1
  ext i
  simp only[d0,cY,i6]
  split_ifs<;>first | (exfalso;omega) | simp
theorem qL {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 {nn:(ℕ →₀ ℂ)->ℝ} {j:(ℕ →₀ ℂ) →ₗ[ℂ] E} {P:ℕ->(E →L[ℂ] E)} (e:lV nn E j P)
 {a b:ℕ} (d:a<=b) (y:E) (ε:ℝ) (h:‖y-(P b-P a) y‖<ε) :
 ∃x,d0 a b x=x/\nn x<=‖y‖/\‖y-j x‖<=ε:=by
 obtain⟨x,f,c⟩:=D5 e d y
 refine⟨x,f,?_,by rw[c];exact h.le⟩
 rw[<-e.norm_j,c]
 calc
  _<=‖P b-P a‖*‖y‖:=(P b-P a).le_opNorm y
  _<=1*‖y‖:=aC (e.int_P a b d) (aH _)
  _=‖y‖:=bS _
theorem wA {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 {nn:(ℕ →₀ ℂ)->ℝ} {j:(ℕ →₀ ℂ) →ₗ[ℂ] E} {P:ℕ->(E →L[ℂ] E)} (d:lV nn E j P)
 {a b:ℕ} (i:a<=b) (y:E) (e:‖y‖=1) (ε:ℝ) (l:ε<1)
 (h:‖y-(P b-P a) y‖<ε) :
 ∃x,d0 a b x=x/\nn x=1/\‖y-j x‖<=2*ε:=by
 obtain⟨x,g,f,m⟩:=qL d i y ε h
 rw[<-d.norm_j,e]at f
 have o:1-ε<=‖j x‖:=by
  have:=bR (y-j x) (j x)
  rw[gX,e]at this
  linarith
 have c:0<‖j x‖:=by linarith
 refine⟨((‖j x‖⁻¹:ℝ):ℂ)•x,by rw[A4,g],?_,?_⟩
 ·rw[<-d.norm_j,aY,bY,aF,mQ,oQ,
   cO c.ne']
 ·have n:‖j x-((‖j x‖⁻¹:ℝ):ℂ)•j x‖<=ε:=by
   have k:j x-((‖j x‖⁻¹:ℝ):ℂ)•j x=((1-‖j x‖⁻¹:ℝ):ℂ)•j x:=by
    push_cast
    rw[oD,eQ]
   rw[k,bY,aF,dV]
   nth_rewrite 2 [<-kH c]
   rw[<-oY,uW,cO c.ne',bS,abs_le]
   constructor<;>linarith
  rw[aY]
  calc
   _=‖(y-j x)+(j x-((‖j x‖⁻¹:ℝ):ℂ)•j x)‖:=by congr 1;abel
   _<=_:=bR _ _
   _<=2*ε:=by linarith
theorem sI {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E](S:Finset ℕ)(a:ℕ->ℝ)
 (c:∀i∈S,0<=a i/\a i<=1) (p q:ℕ->E)
 (h:∀i,‖p i-q i‖<=2*((1/2:ℝ)^i/16)) :
 ‖∑i∈S,(a i:ℂ)•p i-∑i∈S,(a i:ℂ)•q i‖<=1/4:=by
 rw[<-dH]
 have d:∑i∈S,(1/2:ℝ)^i<=2:=
  (kL.sum_le_tsum S λi _=>by positivity).trans_eq tsum_geometric_two
 calc
  _<=∑i∈S,(1/2:ℝ)^i/8:=by
   refine norm_sum_le_of_le S λi b=>?_
   rw[<-jO,bY,aF,aG (c i b).1]
   calc
    a i*‖p i-q i‖<=1*(2*((1/2:ℝ)^i/16)):=
     cB (c i b).2 (h i) (aH _) cK
    _=_:=by ring
  _=(∑i∈S,(1/2:ℝ)^i)/8:=(Finset.sum_div _ _ _).symm
  _<=1/4:=by linarith
theorem BR {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 {nn:(ℕ →₀ ℂ)->ℝ} {j:(ℕ →₀ ℂ) →ₗ[ℂ] E} {P:ℕ->(E →L[ℂ] E)} (o:lV nn E j P)
 (F:xN nn) :
 ∃K:ℝ,0<=K/\∀(D:Submodule ℂ E) (T:D →L[ℂ] E) (lam mu:ℂ) (e:ℝ),0<=e ->
  ∀X W:ℕ->D,(∀i,‖X i‖=1)->(∀i,‖W i‖=1) ->
  (∀f:StrongDual ℂ E,Tendsto (λn=>f (X n)) atTop (nhds 0)) ->
  (∀f:StrongDual ℂ E,Tendsto (λn=>f (W n)) atTop (nhds 0)) ->
  (∀i,‖T (X i)-lam•(X i:E)‖<=e)->(∀i,‖T (W i)-mu•(W i:E)‖<=e) ->
  ‖lam-mu‖<=K*e:=by
 obtain⟨K,hs,hS⟩:=F
 refine⟨K,hs,λD T lam mu e he X W hl ho H I hk hn=>?_⟩
 have J:∀(Y:ℕ->D) (c:ℂ),
  (∀f:StrongDual ℂ E,Tendsto (λn=>f (Y n)) atTop (nhds 0)) ->
  ∀f:StrongDual ℂ E,
   Tendsto (λn=>f (T (Y n)-c•(Y n:E))) atTop (nhds 0):=by
  intro Y c hY f
  obtain⟨g,hg,-⟩:=tH D (f.comp T)
  have h:=(hY g).sub ((hY f).const_mul c)
  rw[mul_zero,mP]at h
  refine h.congr λn=>?_
  rw[hg,d4,aY]
  rfl
 let R:ℕ->E:=λn=>T (X n)-lam•(X n:E)
 let S':ℕ->E:=λn=>T (W n)-mu•(W n:E)
 obtain⟨m,idx,hm,l⟩:=Bw P o.fin_P o.strong_P
  ![λn=>(X n:E),λn=>(W n:E),R,S'] (by
   intro k
   fin_cases k
   ·exact H
   ·exact I
   ·exact J X lam H
   ·exact J W mu I) (λi=>(1/2:ℝ)^i/16) (λi=>by positivity)
 have p:∀i:ℕ,0<(1/2:ℝ)^i/16:=λi=>by positivity
 have q:∀i:ℕ,(1/2:ℝ)^i/16<1:=λi=>by
  have:(1/2:ℝ)^i<=1:=uF (by norm_num) (by norm_num)
  linarith
 have d:∀i,m i<=m (i+1):=λi=>(hm (jV i)).le
 choose x V U Q using λi=>
  wA o (d i) (X (idx i):E) (hl _) _ (q i) (l i 0)
 choose w h4 h0 Z using λi=>
  wA o (d i) (W (idx i):E) (ho _) _ (q i) (l i 1)
 choose r hh hf hc using λi=>qL o (d i) (R (idx i)) _ (l i 2)
 choose s h9 h8 h7 using λi=>qL o (d i) (S' (idx i)) _ (l i 3)
 have B:∀δ:ℝ,0<δ ->
  ‖lam-mu‖<=K*e+δ*(‖T‖+‖mu‖+2+‖lam-mu‖):=by
  intro δ O
  obtain⟨S,a,b,y,hA,M,t⟩:=hS e he m hm x w r s V h4 hh h9 U h0
   (λi=>(hf i).trans (hk _)) (λi=>(h8 i).trans (hn _)) δ O
  have ha:∀i∈S,0<=a i/\a i<=1:=λi C=>⟨(y i C).1,(y i C).2.1⟩
  have hb:∀i∈S,0<=b i/\b i<=1:=λi C=>(y i C).2.2
  rw[<-o.norm_j,d4]at M t
  rw[<-o.norm_j]at hA M t
  simp only[eI,aY]at hA M t
  have e1:=sI S a ha (λi=>(X (idx i):E)) (λi=>j (x i)) Q
  have e2:=sI S b hb (λi=>(W (idx i):E)) (λi=>j (w i)) Z
  have e3:=sI S a ha (λi=>R (idx i)) (λi=>j (r i))
   (λi=>(hc i).trans (by linarith[p i]))
  have e4:=sI S b hb (λi=>S' (idx i)) (λi=>j (s i))
   (λi=>(h7 i).trans (by linarith[p i]))
  set ux:E:=∑i∈S,(a i:ℂ)•j (x i)
  set vx:E:=∑i∈S,(b i:ℂ)•j (w i)
  set ur:E:=∑i∈S,(a i:ℂ)•j (r i)
  set vs:E:=∑i∈S,(b i:ℂ)•j (s i)
  let u:D:=∑i∈S,(a i:ℂ)•X (idx i)
  let v:D:=∑i∈S,(b i:ℂ)•W (idx i)
  have hu:(u:E)=∑i∈S,(a i:ℂ)•(X (idx i):E):=by
   simp[u]
  have hv:(v:E)=∑i∈S,(b i:ℂ)•(W (idx i):E):=by
   simp[v]
  have hq:∑i∈S,(a i:ℂ)•R (idx i)=T u-lam•(u:E):=by
   rw[hu,eI,fF,<-dH]
   refine aE rfl λi _=>?_
   rw[aY,smul_comm lam,<-jO]
  have hp:∑i∈S,(b i:ℂ)•S' (idx i)=T v-mu•(v:E):=by
   rw[hv,eI,fF,<-dH]
   refine aE rfl λi _=>?_
   rw[aY,smul_comm mu,<-jO]
  rw[hq]at e3
  rw[hp]at e4
  rw[<-hu]at e1
  rw[<-hv]at e2
  set A:ℝ:=‖ux‖ with hw
  have hx:1<=δ*A:=by linarith[aH (ux-vx)]
  have G:‖(u:E)-v‖<=δ*A:=by
   have z:(u:E)-v=((u:E)-ux)+(ux-vx)-((v:E)-vx):=by abel
   have h2:=d6 (((u:E)-ux)+(ux-vx)) ((v:E)-vx)
   have h3:=bR ((u:E)-ux) (ux-vx)
   rw[z]
   linarith
  have hr:‖(T u-lam•(u:E))-(T v-mu•(v:E))‖<=(K*e+2*δ)*A:=by
   have z:(T u-lam•(u:E))-(T v-mu•(v:E)) =
    ((T u-lam•(u:E))-ur)+(ur-vs)-((T v-mu•(v:E))-vs):=by abel
   have h2:=d6 (((T u-lam•(u:E))-ur)+(ur-vs)) ((T v-mu•(v:E))-vs)
   have h3:=bR ((T u-lam•(u:E))-ur) (ur-vs)
   rw[z]
   linarith
  have h6:A-δ*A<=‖(u:E)‖:=by
   have z:=lM ux (ux-u)
   rw[sub_sub_cancel,fH]at z
   linarith
  have N:‖T (u-v)‖<=‖T‖*(δ*A):=
   bD (T.le_opNorm _) (aA G (aH _))
  have hj:(lam-mu)•(u:E) =
   T (u-v)-((T u-lam•(u:E))-(T v-mu•(v:E)))-mu•((u:E)-v):=by
   rw[d4,oD,jO]
   abel
  have ht:‖lam-mu‖*‖(u:E)‖ <=
   ‖T‖*(δ*A)+(K*e+2*δ)*A+‖mu‖*(δ*A):=by
   rw[<-bY,hj]
   refine (d6 _ _).trans (bC ((d6 _ _).trans (bC N hr)) ?_)
   rw[bY]
   exact aA G (aH _)
  have h5:=aA h6 (aH (lam-mu))
  refine le_of_mul_le_mul_right ?_ hA
  linarith
 refine fR λη hη=>?_
 have hC:0<‖T‖+‖mu‖+2+‖lam-mu‖:=by positivity
 have h:=B (η/(‖T‖+‖mu‖+2+‖lam-mu‖)) (by positivity)
 rwa [kE _ hC.ne']at h
theorem w4 {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 {nn:(ℕ →₀ ℂ)->ℝ} {j:(ℕ →₀ ℂ) →ₗ[ℂ] E} {P:ℕ->(E →L[ℂ] E)} (i:lV nn E j P)
 (Y:Submodule ℂ E) (o:¬ FiniteDimensional ℂ Y) :
 ∃y:ℕ->Y,(∀n,‖y n‖=1) /\
  ∀f:StrongDual ℂ E,Tendsto (λn=>f (y n)) atTop (nhds 0):=by
 have r:∀n,∃y:Y,‖y‖=1/\P n y=0:=by
  intro n
  let g:Y →ₗ[ℂ] LinearMap.range (P n:E →ₗ[ℂ] E):=
   (P n:E →ₗ[ℂ] E).rangeRestrict.comp Y.subtype
  have s:=i.fin_P n
  have e:LinearMap.ker g≠⊥:=λh=>
   o (pU g (LinearMap.ker_eq_bot.mp h))
  obtain⟨y,m,d⟩:=(Submodule.ne_bot_iff _).mp e
  have k:P n y=0:=cD Subtype.val (i5.mp m)
  have b:0<‖y‖:=k9.mpr d
  refine⟨((‖y‖⁻¹:ℝ):ℂ)•y,?_,?_⟩
  ·rw[bY,aF,mQ,oQ,cO b.ne']
  ·rw[Submodule.coe_smul,aY,k,cQ]
 choose y a c using r
 refine⟨y,a,λf=>squeeze_zero_norm (λn=>?_) (i.dual_P f)⟩
 have q:f (y n)=(f-f.comp (P n)) (y n):=by simp[c n]
 have l:=(f-f.comp (P n)).le_opNorm (y n:E)
 have p:‖(y n:E)‖=1:=a n
 rw[p,gZ]at l
 rw[q]
 exact l
theorem FS {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
 {nn:(ℕ →₀ ℂ)->ℝ} {j:(ℕ →₀ ℂ) →ₗ[ℂ] E} {P:ℕ->(E →L[ℂ] E)} (x:lV nn E j P)
 (t:xN nn):HereditarilyIndecomposable E:=by
 intro Y Z v u n s
 by_contra b
 push Not at b
 rcases b with ⟨r,o⟩
 let W:Submodule ℂ E:=Y⊔Z
 have:CompleteSpace Y:=v.completeSpace_coe
 have:CompleteSpace Z:=u.completeSpace_coe
 have:CompleteSpace W:=s.completeSpace_coe
 let sumMap:(Y×Z) →L[ℂ] W:=
  LinearMap.mkContinuous
   {
    toFun:=λp=>⟨p.1.1+p.2.1,Submodule.add_mem_sup p.1.2 p.2.2⟩
    map_add':=λp q=>by ext;simp;abel
    map_smul':=λc p=>by ext;simp }
   2 (λp=>by
    change ‖p.1.1+p.2.1‖<=2*‖p‖
    calc
     ‖p.1.1+p.2.1‖<=‖p.1.1‖+‖p.2.1‖:=bR _ _
     _<=‖p‖+‖p‖:=bC (jE _ _) (eJ _ _)
     _=2*‖p‖:=by ring)
 have d:Function.Bijective sumMap:=by
  constructor
  ·intro p q F
   have k:p.1.1+p.2.1=q.1.1+q.2.1:=cD Subtype.val F
   have a:p.1.1-q.1.1=q.2.1-p.2.1:=eq_sub_of_add_eq (by rw[sub_add_eq_add_sub,k];abel)
   have m:p.1.1-q.1.1∈Y:=Y.sub_mem p.1.2 q.1.2
   have l:p.1.1-q.1.1∈Z:=a ▸ Z.sub_mem q.2.2 p.2.2
   have I:p.1.1-q.1.1=0:=
    (uQ.mp n) (p.1.1-q.1.1) m l
   have H:p.1=q.1:=Subtype.ext (jD.mp I)
   have G:p.2=q.2:=Subtype.ext (jD.mp (a.symm.trans I)).symm
   exact Prod.ext H G
  ·rintro⟨w,N⟩
   rcases Submodule.mem_sup.mp N with ⟨y,M,z,J,rfl⟩
   exact⟨(⟨y,M⟩,⟨z,J⟩),rfl⟩
 let e:=ContinuousLinearEquiv.ofBijective sumMap
  (LinearMap.ker_eq_bot.mpr d.1) (uR.mpr d.2)
 let proj:W →L[ℂ] E:=(Y.subtypeL.comp (ContinuousLinearMap.fst ℂ Y Z)).comp e.symm.toContinuousLinearMap
 have g:∀y:Y,proj ⟨y.1,kT y.2⟩=y.1:=by
  intro y
  have k:e (y,(0:Z))=⟨y.1,kT y.2⟩:=by ext;simp[e,sumMap]
  have a:e.symm ⟨y.1,kT y.2⟩=(y,(0:Z)):=by
   rw[<-k,e.symm_apply_apply]
  simp[proj,a]
 have f:∀z:Z,proj ⟨z.1,j4 z.2⟩=0:=by
  intro z
  have k:e ((0:Y),z)=⟨z.1,j4 z.2⟩:=by ext;simp[e,sumMap]
  have a:e.symm ⟨z.1,j4 z.2⟩=((0:Y),z):=by
   rw[<-k,e.symm_apply_apply]
  simp[proj,a]
 obtain⟨K,-,O⟩:=BR x t
 obtain⟨y,D,C⟩:=w4 x Y r
 obtain⟨z,B,A⟩:=w4 x Z o
 have h:=O W proj 1 0 0 le_rfl (λi=>⟨(y i).1,kT (y i).2⟩)
  (λi=>⟨(z i).1,j4 (z i).2⟩) D B C A
  (λi=>by rw[g];simp) (λi=>by rw[f];simp)
 simp at h
 linarith
theorem AH.{u}{E:Type}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
 (nn:(ℕ →₀ ℂ)->ℝ) (j:(ℕ →₀ ℂ) →ₗ[ℂ] E) (P:ℕ->(E →L[ℂ] E)) (a:lV nn E j P)
 (d:Superreflexive E) (b:xN nn):jA.{u}:=by
 have q:=a.sepE
 have p:=a.sepD
 refine Reduction.jJ a.infdim d (FS a b)
  P 1 cK a.norm_P a.fin_P a.strong_P λT=>?_
 obtain⟨K,m,o⟩:=BR a b
 obtain⟨c,hc⟩:=yG K m (λT lam mu e he X W h l f i g k=>
  o ⊤ (T.comp (⊤:Submodule ℂ E).subtypeL) lam mu e he (λn=>⟨X n,trivial⟩)
   (λn=>⟨W n,trivial⟩) h l f i g k) T
 exact⟨c,rP (Reduction.gF d) _ hc⟩
section
open Finset Real
variable {p m q N M:ℕ}{t:ℕ->ℕ}{u v w:ℕ->ℕ->ℝ}{r ε D:ℝ}{a b f g c:ℕ->ℝ}
def dP (m:ℕ):ℝ:=10+log m
def m6 (m:ℕ) (v:ℕ->ℕ->ℝ):Prop:=
 ∀i j,i<j->j< m->∀x y,v i x≠0->v j y≠0->x<y
inductive M2V:(ℕ->ℝ)->Prop
 | unit (i:ℕ):M2V (λx=>if x=i then 1 else 0)
 | dom (v v':ℕ->ℝ):M2V v->(∀x,0<=v' x)->(∀x,v' x<=v x)->M2V v'
 | conv (v v':ℕ->ℝ) (r:ℝ):M2V v->M2V v'->0<=r->r<=1 ->
   M2V (λx=>(1-r)*v x+r*v' x)
 | lim (f:ℕ->ℕ->ℝ) (v:ℕ->ℝ):(∀n,M2V (f n)) ->
   (∀x,Tendsto (λn=>f n x) atTop (nhds (v x)))->M2V v
 | avg (m:ℕ) (v:ℕ->ℕ->ℝ):(∀j,j< m->M2V (v j))->m6 m v ->
   M2V (λx=>1/dP m*∑j∈range m,v j x)
def A3 (r:ℝ) (u:ℕ->ℝ):Prop:=∀v,M2V v->∀N,∑x∈range N,v x*u x<=r
def kQ (M:ℕ):ℕ:=⌈exp M⌉₊
def Bh (M:ℕ) (u:ℕ->ℝ):Prop:=
 (∀x,0<=u x)/\A3 1 u/\∃w:ℕ->ℕ->ℝ,(∀k x,0<=w k x)/\m6 (kQ M) w /\
  (∀k<kQ M,A3 (1/(kQ M:ℝ)) (w k))/\∀x,u x=∑k∈range (kQ M),w k x
structure zH (p:ℕ) (t:ℕ->ℕ) (u:ℕ->ℕ->ℝ):Prop where
 mono:Monotone t
 av:∀i<p,Bh (t i) (u i)
 sup:∀i<p,∀x,u i x≠0->t i<=x/\x<t (i+1)
lemma qK (m:ℕ):10<=dP m:=by unfold dP;linarith[log_natCast_nonneg m]
lemma jR (m:ℕ):0<dP m:=by linarith[qK m]
lemma Ac {a b:ℕ}(h:a<=b):dP a<=dP b:=by
 unfold dP
 rcases a.eq_zero_or_pos with rfl | c
 ·simpa using log_natCast_nonneg b
 ·gcongr
lemma yF (M:ℕ):0<kQ M:=Nat.ceil_pos.2 (exp_pos _)
lemma Do (M:ℕ):(M:ℝ)<=dP (kQ M):=by
 have:=log_le_log (exp_pos _) (Nat.le_ceil (exp M))
 rw[log_exp]at this
 unfold dP kQ;linarith
lemma sH (b:m6 m v)(x:ℕ)(h:∀j< m,0<=v j x/\v j x<=1):
 0<=∑j∈range m,v j x/\∑j∈range m,v j x<=1:=by
 refine⟨sum_nonneg λj a=>(h j (mem_range.1 a)).1,?_⟩
 by_cases hx:∃j< m,v j x≠0
 ·obtain⟨j,a,hx⟩:=hx
  rw[sum_eq_single_of_mem j (mem_range.2 a)]
  ·exact (h j a).2
  ·intro i e d
   by_contra c
   rcases d.lt_or_gt with l | l
   ·exact (b i j l a x x c hx).false
   ·exact (b j i l (mem_range.1 e) x x hx c).false
 ·push Not at hx
  rw[sum_eq_zero λj a=>hx j (mem_range.1 a)]
  simp
lemma iN {v:ℕ->ℝ}(k:M2V v)(x:ℕ):0<=v x/\v x<=1:=by
 induction k with
 | unit i=>dsimp only;split_ifs<;>simp
 | dom v v' _ j e ih=>exact⟨j x,(e x).trans ih.2⟩
 | conv v v' r _ _ j e ih ih'=>
  obtain⟨a,b⟩:=ih
  obtain⟨c,d⟩:=ih'
  have:=j9.2 e
  constructor<;>dsimp only<;>nlinarith
 | lim f v _ g ih=>
  exact⟨ge_of_tendsto' (g x) λn=>(ih n).1,qO (g x) λn=>(ih n).2⟩
 | avg m v _ l ih=>
  have h:=sH l x ih
  have o:=qK m
  dsimp only
  rw[kA]
  exact⟨eD h.1 (by linarith),(eE (by linarith)).2 (by linarith)⟩
lemma v4 {u:ℕ->ℝ}(h:A3 r u)(x:ℕ):u x<=r:=by
 simpa using h _ (.unit x) (x+1)
lemma BQ (c:∀j< m,M2V (v j))(d:m6 m v)(h:A3 r a)(N:ℕ):
 ∑x∈range N,(∑j∈range m,v j x)*a x<=dP m*r:=by
 have b:=h _ (.avg m v c d) N
 simp_rw [dI,<-mul_sum]at b
 rwa [kA,div_le_iff₀' (jR m)]at b
open Classical in
lemma D4 (m:ℕ)(S:Finset ℕ)(R:ℕ->ℕ->Prop)
 (d:∀j j' i i',j<j'->j'< m->i'< i->i∈S->i'∈S->R j i->R j' i'->False) :
 ∑j∈range m,#(S.filter (R j))<=m+#S:=by
 have b:∀i∈S,∀i'∈S,i'< i->#(S.filter (·< i'))<#(S.filter (·< i)):=
  λi _ i' h' l=>card_lt_card ⟨λa c=>by
   rw[mem_filter]at *;exact⟨c.1,c.2.trans l⟩,
   λh=>by simpa using h (mem_filter.2 ⟨h',l⟩)⟩
 rw[<-card_sigma]
 refine (card_le_card_of_injOn (t:=range (m+#S))
  (λa=>a.1+#(S.filter (·<a.2))) ?_ ?_).trans (card_range _).le
 ·rintro⟨j,i⟩ h
  simp at h
  have:#(S.filter (·< i))<#S:=
   card_lt_card ⟨filter_subset _ _,λk=>by simpa using k h.2.1⟩
  simp only[coe_range,Set.mem_Iio]
  omega
 ·rintro⟨j,i⟩ h ⟨j',i'⟩ h' e
  simp at h h'
  dsimp only at e
  rcases l5 i i' with l | rfl | l
  ·have:=b i' h'.2.1 i h.2.1 l
   exact (d j' j i' i (by omega) h.1 l h'.2.1 h.2.1 h'.2.2 h.2.2).elim
  ·obtain rfl:j=j':=by omega
   rfl
  ·have:=b i h.2.1 i' h'.2.1 l
   exact (d j j' i i' (by omega) h'.1 l h.2.1 h'.2.1 h.2.2 h'.2.2).elim
lemma zN (N:ℕ)(S:Finset ℕ)(a:ℕ->ℝ)(u:ℕ->ℕ->ℝ):
 ∑x∈range N,a x*∑i∈S,u i x=∑i∈S,∑x∈range N,a x*u i x:=by
 simp_rw [mul_sum]
 exact sum_comm
lemma AW {S:Finset ℕ}(n:m6 m v)
 (l:∀i∈S,∀i'< i,∀x y,w i' x≠0->w i y≠0->x<y) (N:ℕ) :
 ∃T:ℕ->Finset ℕ,(∀j,T j⊆S)/\∑j∈range m,#(T j)<=m+#S /\
  ∑x∈range N,(∑j∈range m,v j x)*∑i∈S,w i x =
   ∑j∈range m,∑x∈range N,v j x*∑i∈T j,w i x:=by
 classical
 refine⟨λj=>S.filter λi=>∃x,v j x≠0/\w i x≠0,λj=>filter_subset _ _,
  D4 m S (λj i=>∃x,v j x≠0/\w i x≠0)
   λj j' i i' a b c d _ ⟨x,e,f⟩ ⟨y,g,h⟩=>
    lt_asymm (n j j' a b x y e g) (l i d i' c y x h f),?_⟩
 simp_rw [sum_mul]
 rw[sum_comm]
 refine sum_congr rfl λj _=>sum_congr rfl λx _=>?_
 by_cases hx:v j x=0
 ·simp[hx]
 congr 1
 refine (sum_subset (filter_subset _ _) λi o p=>?_).symm
 by_contra k
 exact p (mem_filter.2 ⟨o,x,hx,k⟩)
lemma A2 (b:Bh M a)(d:∀j< m,M2V (v j))(f:m6 m v)
 (hm:m<=kQ M) (N:ℕ):∑x∈range N,(∑j∈range m,v j x)*a x<=2:=by
 obtain⟨_,_,w,_,c,o,b⟩:=b
 have p:(0:ℝ)<kQ M:=by exact_mod_cast yF M
 obtain⟨T,n,hc,e⟩:=AW (w:=w) f
  (λi h i' l=>c i' i l (mem_range.1 h)) N
 rw[card_range]at hc
 simp_rw [b,e]
 calc
  _<=∑j∈range m,(#(T j):ℝ)*(1/kQ M):=sum_le_sum λj g=>by
   rw[zN,<-bA]
   exact sum_le_card_nsmul _ _ _ λk hk=>
    o k (mem_range.1 (n j hk)) _ (d j (mem_range.1 g)) N
  _<=2*(kQ M:ℝ)*(1/kQ M):=by
   rw[<-sum_mul,<-Nat.cast_sum]
   gcongr
   exact_mod_cast (hc.trans (by omega):_<=2*kQ M)
  _=2:=by field_simp
lemma v3 (b:∀x,0<=a x){A B:Finset ℕ}(h:∀x,a x≠0->x∈B):
 ∑x∈A,a x<=∑x∈B,a x:=by
 classical
 rw[<-sum_filter_ne_zero]
 exact sum_le_sum_of_subset_of_nonneg (λx hx=>h x (mem_filter.1 hx).2) λx _ _=>b x
lemma FP (h:zH p t u){i:ℕ}(c:i<p)(d:∀x,0<=a x/\a x<=1)(N:ℕ):
 ∑x∈range N,a x*u i x<=(t (i+1):ℝ)-t i:=by
 have b:=h.av i c
 refine (v3 (B:=Ico (t i) (t (i+1))) (λx=>aD (d x).1 (b.1 x))
  λx hx=>mem_Ico.2 (h.sup i c x (o8 hx))).trans
  ((sum_le_card_nsmul _ _ 1 λx _=>
   mul_le_one₀ (d x).2 (b.1 x) (v4 b.2.1 x)).trans ?_)
 simp[Nat.cast_sub (h.mono (i.le_add_right 1))]
lemma Ep (h:zH p t u)(c:∀j< m,M2V (v j))(d:m6 m v)(S:Finset ℕ)
 (b:S⊆range p) (N:ℕ) :
 ∑x∈range N,(∑j∈range m,v j x)*∑i∈S,u i x<=2*dP m+2*#S:=by
 classical
 rw[zN]
 have f:∀i∈S,i<p:=λi a=>mem_range.1 (b a)
 set T:ℕ->ℝ:=λi=>∑x∈range N,(∑j∈range m,v j x)*u i x
 set B:=S.filter λi=>¬ m<=kQ (t i)
 rw[<-sum_filter_add_sum_filter_not S λi=>m<=kQ (t i)]
 have q:∑i∈S.filter (λi=>m<=kQ (t i)),T i<=2*#S:=by
  refine (sum_le_card_nsmul _ _ 2 λi a=>?_).trans ?_
  ·rw[mem_filter]at a
   exact A2 (h.av i (f i a.1)) c d a.2 N
  ·rw[bA,c9]
   exact_mod_cast Nat.mul_le_mul_left 2 (card_filter_le _ _)
 have o:∑i∈B,T i<=2*dP m:=by
  rcases B.eq_empty_or_nonempty with e | e
  ·rw[e,sum_empty];linarith[jR m]
  ·have hB:=B.max'_mem e
   set s:=B.max' e
   have b:=mem_filter.1 hB
   rw[<-add_sum_erase B T hB]
   have n:T s<=dP m*1:=BQ c d (h.av s (f s b.1)).2.1 N
   have k:∑i∈B.erase s,T i<=∑i∈range s,((t (i+1):ℝ)-t i):=
    (sum_le_sum λi a=>FP h (f i (mem_filter.1 (mem_of_mem_erase a)).1)
     (λx=>sH d x λj g=>iN (c j g) x) N).trans
    (sum_le_sum_of_subset_of_nonneg (λi a=>mem_range.2
     ((B.le_max' i (mem_of_mem_erase a)).lt_of_ne (ne_of_mem_erase a)))
     λi _ _=>j9.2 (by exact_mod_cast h.mono (i.le_add_right 1)))
   rw[sum_range_sub (λi=>(t i:ℝ))]at k
   have l:=(Do (t s)).trans (Ac (not_le.1 b.2).le)
   linarith[(t 0).cast_nonneg (α:=ℝ)]
 linarith
lemma AY (a:1<=p):dP p<=12*√p:=by
 have d:(1:ℝ)<=p:=by exact_mod_cast a
 have c:=one_le_sqrt.2 d
 have b:=log_le_sub_one_of_pos (fY.trans_le c)
 rw[log_sqrt (by linarith)]at b
 unfold dP;linarith
lemma y9 (b:1<=p)(h:p<=m^4):dP p<=4*dP m:=by
 have a:=log_le_log (by exact_mod_cast b) (show (p:ℝ)<=m^4 by exact_mod_cast h)
 rw[log_pow]at a
 push_cast at a
 unfold dP;linarith
lemma w3 (a:1<=p):1<=√p/\√p<=12*(p/dP p):=by
 have b:(1:ℝ)<=p:=by exact_mod_cast a
 have c:=one_le_sqrt.2 b
 rw[<-eG,iB (jR p)]
 exact⟨c,by nlinarith[AY a,mul_self_sqrt (cK.trans b)]⟩
lemma AX {c:ℕ->ℕ}(hm:m^4<=p)(a:1<=p)(hc:∑j∈range m,c j<=m+p):
 ∑j∈range m,(c j:ℝ)/dP (c j)<=10*(p/dP p):=by
 have d:=jR p
 rcases m.eq_zero_or_pos with rfl | e
 ·simp only[range_zero,sum_empty];positivity
 have f:(1:ℝ)<=m:=by exact_mod_cast e
 have key:∀j∈range m,(c j:ℝ)/dP (c j)<=4/dP p*c j+√p/10*(1/m):=by
  intro j _
  have o:=qK (c j)
  have g:(0:ℝ)<=c j:=b9 _
  rcases le_or_gt p (c j^4) with h | h
  ·refine le_add_of_le_of_nonneg ?_ (by positivity)
   rw[eO,fC (by linarith) d]
   nlinarith[y9 a h]
  ·have b:(c j:ℝ)*m<=√p:=by
    apply le_sqrt_of_sq_le
    have:(c j*m)^2<=p:=by
     rw[<-Nat.pow_le_pow_iff_left two_ne_zero]
     calc
      _=c j^4*m^4:=by ring
      _<=p*p:=vL h.le hm
      _=_:=by ring
    exact_mod_cast this
   refine le_add_of_nonneg_of_le (by positivity) ?_
   rw[<-eG,gZ,div_div,fC (by linarith) (by positivity)]
   nlinarith[sqrt_nonneg p]
 refine (sum_le_sum key).trans ?_
 rw[sum_add_distrib,<-mul_sum,sum_const,card_range,bA]
 have n:=(Nat.le_self_pow (by norm_num) m).trans hm
 have b:∑j∈range m,(c j:ℝ)<=2*p:=by
  exact_mod_cast (hc.trans (by omega):_<=2*p)
 have l:=aA b (show 0<=4/dP p by positivity)
 have k:(m:ℝ)*(√p/10*(1/m))=√p/10:=by field_simp
 have i:0<=p/dP p:=by positivity
 linarith[(w3 a).2,show 4/dP p*(2*p)=8*(p/dP p) by ring]
lemma qY (h:zH p t u):m6 p u:=λi j l a x y hx b=>
 (h.sup i (l.trans a) x hx).2.trans_le
  ((h.mono (nT l)).trans (h.sup j a y b).1)
lemma FR (h:zH p t u)(B:M2V a):∀S⊆range p,∀N,
 ∑x∈range N,a x*∑i∈S,u i x<=40*(#S/dP #S):=by
 classical
 have q:∀i∈range p,∀x,0<=u i x:=λi d=>(h.av i (mem_range.1 d)).1
 induction B with
 | unit i=>
  intro S b N
  rcases S.eq_empty_or_nonempty with rfl | e
  ·simp
  have g:=w3 (card_pos.2 e)
  refine bD ?_ (show 1<=40*((#S:ℝ)/dP #S) by linarith)
  simp only[ite_mul,bS,zero_mul,sum_ite_eq']
  split_ifs
  ·exact (sum_le_sum_of_subset_of_nonneg b λj c _=>q j c i).trans
    (sH (qY h) i λj c=>
     ⟨(h.av j c).1 i,v4 (h.av j c).2.1 i⟩).2
  ·exact cK
 | dom v v' _ o g ih=>
  exact λS b N=>(sum_le_sum λx _=>aC (g x)
   (sum_nonneg λi d=>q i (b d) x)).trans (ih S b N)
 | conv v v' r _ _ o g ih ih'=>
  intro S b N
  simp_rw [oX,sum_add_distrib,dI,<-mul_sum]
  linarith[aA (ih S b N) (j9.2 g),
   aA (ih' S b N) o]
 | lim f v _ z ih=>
  exact λS b N=>qO (fT _ λx _=>(z x).mul_const _)
   λn=>ih n S b N
 | avg m v y w ih=>
  intro S b N
  rcases S.eq_empty_or_nonempty with rfl | e
  ·simp
  have s:=card_pos.2 e
  have F:=qK m
  have A:=jR #S
  have o:0<=(#S:ℝ)/dP #S:=by positivity
  simp_rw [dI,<-mul_sum]
  rw[oP,gI (by linarith)]
  rcases le_or_gt (m^4) #S with hm | hm
  ·obtain⟨T,C,hc,k⟩:=AW w
    (λi d i' l=>qY h i' i l (mem_range.1 (b d))) N
   have E:=sum_le_sum λj c=>ih j (mem_range.1 c) (T j) ((C j).trans b) N
   rw[<-mul_sum]at E
   rw[k]
   nlinarith[AX hm s hc]
  ·have g:=Ep h y w S b N
   have G:=w3 s
   have D:=aC (y9 s hm.le) o
   rw[tX _ A.ne']at D
   nlinarith
lemma CA: IsCompact {v:ℕ->ℝ | M2V v}:=
 (rY λ_=>isCompact_Icc (a:=(0:ℝ)) (b:=1)).of_isClosed_subset
  (IsSeqClosed.isClosed λf v e d=>.lim f v e (o6.1 d))
  λ_ c x _=>iN c x
def AB (N:ℕ) (b f:ℕ->ℝ):Prop:=
 M2V f/\(∀x<N,b x≠0->0<f x)/\∀g,M2V g->(∀x<N,b x≠0->0<g x) ->
  ∑x∈range N,b x*log (g x)<=∑x∈range N,b x*log (f x)
lemma Fg (N:ℕ)(o:∀x,0<=b x):∃f,AB N b f:=by
 set G:(ℕ->ℝ)->ℝ:=λg=>∏x∈range N,g x^b x
 have hc:Continuous G:=continuous_finsetProd _ λx _=>
  (continuous_rpow_const (o x)).comp (continuous_apply x)
 have hG:∀g:ℕ->ℝ,(∀x<N,b x≠0->0<g x)->0<G g /\
  log (G g)=∑x∈range N,b x*log (g x):=by
  intro g c
  have d:∀x∈range N,0<g x^b x/\log (g x^b x)=b x*log (g x):=by
   intro x hx
   by_cases a:b x=0
   ·simp[a]
   ·have:=c x (mem_range.1 hx) a
    exact⟨rpow_pos_of_pos this _,log_rpow this _⟩
  exact⟨prod_pos λx hx=>(d x hx).1,(log_prod λx hx=>(d x hx).1.ne').trans
   (sum_congr rfl λx hx=>(d x hx).2)⟩
 have he:=M2V.avg N (λj x=>if x=j then 1 else 0) (λj _=>.unit j)
  λi j l _ x y hx m=>by
   simp only[ne_eq,ite_eq_right_iff,uG,imp_false,not_not]at hx m
   omega
 obtain⟨f,k,hm⟩:=CA.exists_isMaxOn ⟨_,he⟩ hc.continuousOn
 have n:0<G f:=(hG _ λx hx _=>by
  have:=jR N
  simp only[sum_ite_eq,mem_range,hx,sU]
  positivity).1.trans_le (hm he)
 have a:∀x<N,b x≠0->0<f x:=λx hx h=>
  (iN k x).1.lt_of_ne λe=>n.ne'
   (prod_eq_zero (mem_range.2 hx) (by rw[<-e,zero_rpow h]))
 refine⟨f,k,a,λg c h=>?_⟩
 rw[<-(hG g h).2,<-(hG f a).2]
 exact log_le_log (hG g h).1 (hm c)
lemma Dn (o:∀x,0<=b x)(h:AB N b f)(j:M2V g):
 ∑x∈range N,b x/f x*g x<=∑x∈range N,b x:=by
 obtain⟨n,c,hm⟩:=h
 have m:Tendsto (λt:ℝ=>∑x∈range N,
  b x*((g x-f x)/((1-t)*f x+t*g x))) (nhdsWithin 0 (Set.Ioi 0))
  (nhds (∑x∈range N,b x*((g x-f x)/f x))):=by
  refine fT _ λx hx=>?_
  by_cases h:b x=0
  ·simp[h]
  have a:=c x (mem_range.1 hx) h
  have:ContinuousAt (λt:ℝ=>b x*((g x-f x)/((1-t)*f x+t*g x))) 0:=by
   have:(1-0)*f x+0*g x≠0:=by simp[a.ne']
   fun_prop (disch:=assumption)
  simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
 have i:∑x∈range N,b x*((g x-f x)/f x)<=0:=by
  apply oB m
  filter_upwards [Ioo_mem_nhdsGT fY] with t ht
  have e:∀x<N,b x≠0->0<(1-t)*f x+t*g x:=λx hx h=>
   add_pos_of_pos_of_nonneg (sT (sub_pos.2 ht.2) (c x hx h))
    (aD ht.1.le (iN j x).1)
  have a:=hm _ (.conv f g t n j ht.1.le ht.2.le) e
  rw[<-sub_nonpos,<-sum_sub_distrib]at a
  refine nonpos_of_mul_nonpos_right (bD ?_ a) ht.1
  rw[mul_sum]
  refine sum_le_sum λx hx=>?_
  by_cases h:b x=0
  ·simp[h]
  have l:=c x (mem_range.1 hx) h
  have d:=e x (mem_range.1 hx) h
  have k:=one_sub_inv_le_log_of_pos (oV d l)
  rw[log_div d.ne' l.ne',inv_div]at k
  have p:t*(b x*((g x-f x)/((1-t)*f x+t*g x))) =
   b x*(1-f x/((1-t)*f x+t*g x)):=by
   rw[one_sub_div d.ne']
   ring
  rw[p,<-m9]
  exact aA k (o x)
 rw[<-sub_nonpos,<-sum_sub_distrib]
 refine bD (e9 (sum_congr rfl λx hx=>?_)) i
 by_cases h:b x=0
 ·simp[h]
 have:=c x (mem_range.1 hx) h
 field_simp
lemma EN {q:ℕ->ℝ}{E:ℝ}(f:∀x,0<=b x)(e:∀x,0<=q x)
 (l:∑x∈range N,b x=1) (k:∑x∈range N,q x<=1)
 (h:∀x<N,b x≠0->0<q x)
 (m:∑x∈range N,b x*(log (b x)-log (q x))<=E) :
 (∑x∈range N,|b x-q x|)^2<=4*E:=by
 have e1:=λx=>mul_self_sqrt (f x)
 have e2:=λx=>mul_self_sqrt (e x)
 have j:∀x∈range N,|b x-q x|=|√(b x)-√(q x)| *(√(b x)+√(q x)):=by
  intro x _
  rw[<-mB (show 0<=√(b x)+√(q x) by positivity),<-oY]
  congr 1
  linarith[e1 x,e2 x]
 have hA:∑x∈range N,|√(b x)-√(q x)|^2<=E:=by
  have i:∀x∈range N,|√(b x)-√(q x)|^2 <=
   q x-b x+b x*(log (b x)-log (q x)):=by
   intro x hx
   rw[sq_abs]
   by_cases d:b x=0
   ·simp[d,sq_sqrt (e x)]
   have c:=(f x).lt_of_ne' d
   have a:=h x (mem_range.1 hx) d
   have s1:=sqrt_pos.2 c
   have s2:=sqrt_pos.2 a
   have g:=log_le_sub_one_of_pos (oV s2 s1)
   rw[log_div s2.ne' s1.ne',log_sqrt c.le,log_sqrt a.le,div_sub_one s1.ne',
    iB s1]at g
   nlinarith[e1 x,e2 x,aA g s1.le]
  refine (sum_le_sum i).trans ?_
  rw[sum_add_distrib,sum_sub_distrib]
  linarith
 have hB:∑x∈range N,(√(b x)+√(q x))^2<=4:=by
  refine (sum_le_sum λx _=>(?_:_<=2*b x+2*q x)).trans ?_
  ·nlinarith[e1 x,e2 x,aB (√(b x)-√(q x))]
  ·rw[sum_add_distrib,<-mul_sum,<-mul_sum]
   linarith
 rw[sum_congr rfl j]
 exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans ((cB hA hB (by positivity)
  ((by positivity:(0:ℝ)<=∑x∈range N,|√(b x)-√(q x)|^2).trans hA)).trans
  (c9 _ _).le)
lemma Fh (m:ℕ)(d:0<r):∃K:ℕ,log (dP (m^K))<K*r:=by
 have h:=log_natCast_nonneg m
 obtain⟨K,b⟩:=exists_nat_ge (max 1 (2*(log m+10)/r^2))
 obtain⟨c,a⟩:=max_le_iff.1 b
 rw[dF (by positivity)]at a
 refine⟨K,(log_lt_iff_lt_exp (jR _)).2 ?_⟩
 have g:=quadratic_le_exp_of_nonneg (show 0<=K*r by positivity)
 have f:dP (m^K)=10+K*log m:=by
  unfold dP;push_cast;rw[log_pow]
 have e:0<K*r:=by positivity
 nlinarith[aA a (cK.trans c)]
lemma y8 (g:ℕ->ℝ)(a m:ℕ):
 ∑i∈range (a*m),g i=∑i∈range a,∑j∈range m,g (i*m+j):=by
 induction a with
 | zero=>simp
 | succ a ih=>rw[pP,sum_range_add,ih,sum_range_succ]
lemma EL (m K:ℕ)(h:ℕ->ℕ->ℝ)(c:∀k<K,∀a< m^(K-(k+1)),
 (m:ℝ)^(k+1)*r<∑j∈range m,h k (a*m+j)-h (k+1) a) :
 ∀k≤K,∀a< m^(K-k),
  h k a+k*(m:ℝ)^k*r<=∑i∈range (m^k),h 0 (a*m^k+i):=by
 intro k
 induction k with
 | zero=>intro _ a _;simp
 | succ k ih=>
  intro hk a d
  have f:=c k hk a d
  have e:=sum_le_sum λj (b:j∈range m)=>ih (by omega) (a*m+j) (by
   rw[show K-k=K-(k+1)+1 by omega,gY]
   have:=mem_range.1 b
   nlinarith)
  rw[sum_add_distrib,sum_const,card_range,bA]at e
  rw[lJ m k,y8]
  simp_rw [show ∀j i,a*(m*m^k)+(j*m^k+i)=(a*m+j)*m^k+i by
   intros;ring]
  push_cast
  linarith[show ((k:ℝ)+1)*(m:ℝ)^(k+1)*r =
   (m:ℝ)^(k+1)*r+m*(k*(m:ℝ)^k*r) by ring]
lemma EM (hm:0< m){s:ℝ}(c:0<s)(z:0<ε){B f:ℕ->ℕ->ℝ}
 (d:∀j x,0<=B j x) (C:∀j x,B j x≠0->x<N) (hB:m6 m B)
 (v:∀j< m,∑x∈range N,B j x=s) (n:∀j,AB N (B j) (f j))
 (p:AB N (λx=>∑j∈range m,B j x) g)
 (q:∑j∈range m,∑x∈range N,B j x*log (f j x) -
  ∑x∈range N,(∑j∈range m,B j x)*log (g x)<=s*(ε^2/4)) :
 ∃w:ℕ->ℕ->ℝ,(∀k x,0<=w k x)/\m6 m w/\(∀k< m,A3 (1/(m:ℝ)) (w k)) /\
  (∀k x,w k x≠0->B k x≠0)/\∀N',∑x∈range N',
   |(∑k∈range m,w k x)*g x-1/(m*s)*∑j∈range m,B j x|<=ε:=by
 have J:(0:ℝ)< m:=by exact_mod_cast hm
 have t:∀j x,0<=B j x/f j x:=λj x=>eD (d j x) (iN (n j).1 x).1
 have o:∀j x,B j x/f j x*(1/(s*m))≠0->B j x≠0:=λj x h e=>
  h (by simp[e])
 refine⟨λj x=>B j x/f j x*(1/(s*m)),λj x=>aD (t j x) (by positivity),
  λi j l b x y hx D=>hB i j l b x y (o _ _ hx) (o _ _ D),λj b a A N'=>?_,o,
  λN'=>?_⟩
 ·refine (v3 (B:=range N) (λx=>aD (iN A x).1
   (aD (t j x) (by positivity)))
   λx hx=>mem_range.2 (C j x (o j x (o8 hx)))).trans ?_
  have r:=Dn (d j) (n j) A
  rw[v j b]at r
  calc
   _=1/(s*m)*∑x∈range N,B j x/f j x*a x:=by
    rw[mul_sum]
    exact sum_congr rfl λx _=>by ring
   _<=1/(s*m)*s:=aA r (by positivity)
   _=_:=by field_simp
 have u:∀j< m,∀x<N,B j x≠0->0<g x:=λj b x hx h=>
  p.2.1 x hx (((d j x).lt_of_ne' h).trans_le
   (single_le_sum (f:=λj=>B j x) (λi _=>d i x) (mem_range.2 b))).ne'
 have G:∀j< m,∑x∈range N,B j x*(log (f j x)-log (g x))<=s*(ε^2/4):=by
  intro j b
  simp_rw [sum_mul]at q
  rw[sum_comm (s:=range N),<-sum_sub_distrib]at q
  simp_rw [<-sum_sub_distrib,<-m9]at q
  refine (single_le_sum (f:=λj=>∑x∈range N,B j x*(log (f j x)-log (g x)))
   (λi F=>?_) (mem_range.2 b)).trans q
  simp_rw [m9,sum_sub_distrib]
  exact j9.2 ((n i).2.2 g p.1 (u i (mem_range.1 F)))
 have b:∀j< m,∑x∈range N,|B j x/s-B j x/f j x*g x/s|<=ε:=by
  intro j b
  refine (aU ((EN (E:=ε^2/4) (λx=>eD (d j x) c.le)
   (λx=>eD (aD (t j x) (iN p.1 x).1) c.le) ?_ ?_ ?_ ?_).trans
   (by linarith)) z.le).2
  ·rw[<-sum_div,v j b,tI c.ne']
  ·rw[<-sum_div,eE c,<-v j b]
   exact Dn (d j) (n j) p.1
  ·intro x hx h
   have h:=(div_ne_zero_iff.1 h).1
   exact oV (sT (oV ((d j x).lt_of_ne' h) ((n j).2.1 x hx h))
    (u j b x hx h)) c
  ·refine bD (e9 ?_) ((div_le_iff₀' c).2 (G j b))
   rw[sum_div]
   refine sum_congr rfl λx hx=>?_
   by_cases h:B j x=0
   ·simp[h]
   have r:=(n j).2.1 x (mem_range.1 hx) h
   have I:=u j b x (mem_range.1 hx) h
   rw[log_div h c.ne',log_div (by positivity) c.ne',log_mul (by positivity) I.ne',
    log_div h r.ne']
   ring
 refine (v3 (B:=range N) (λx=>gJ _) λx hx=>?_).trans ?_
 ·by_contra k
  have H:∀j,B j x=0:=λj=>by_contra λh=>k (mem_range.2 (C j x h))
  exact hx (by simp[H])
 calc
  _<=∑x∈range N,∑j∈range m,
   1/(m:ℝ)*|B j x/s-B j x/f j x*g x/s|:=by
   refine sum_le_sum λx _=>?_
   rw[tL,sum_mul,mul_sum,<-sum_sub_distrib]
   refine (abs_sum_le_sum_abs _ _).trans (sum_congr rfl λj _=>?_).le
   rw[show 1/(m*s)*B j x-B j x/f j x*(1/(s*m))*g x =
    1/m*(B j x/s-B j x/f j x*g x/s) by ring,oY,
    kH (by positivity:0<1/(m:ℝ))]
  _<=∑j∈range m,1/(m:ℝ)*ε:=by
   rw[sum_comm]
   refine sum_le_sum λj l=>?_
   rw[<-mul_sum]
   exact aA (b j (mem_range.1 l)) (by positivity)
  _=ε:=by rw[sum_const,card_range,bA];field_simp
set_option maxHeartbeats 1000000 in
lemma FQ (M:ℕ)(O:0<ε):∃L:ℕ,∀(mu:ℕ->ℕ->ℝ) (t:ℕ->ℕ),Monotone t ->
 (∀i<L,j7 (mu i) (t i) (t (i+1))) ->
 ∃I⊆range L,I.Nonempty/\∃u v,Bh M u/\M2V v /\
  (∀x,u x≠0->(1/(#I:ℝ))*∑i∈I,mu i x≠0) /\
  ∀N,∑x∈range N,|u x*v x-(1/(#I:ℝ))*∑i∈I,mu i x|<=ε:=by
 classical
 obtain⟨m,hm⟩:∃m,m=kQ M:=⟨_,rfl⟩
 have m0:0< m:=hm ▸ yF M
 obtain⟨K,T⟩:=Fh m (show 0<ε^2/(4*m) by positivity)
 refine⟨m^K,λmu t ht q=>?_⟩
 set nu:ℕ->ℕ->ℝ:=λi x=>if i< m^K then mu i x else 0 with p
 have n0:∀i x,0<=nu i x:=λi x=>by
  simp only[p]
  split_ifs with h
  exacts [(q i h).1 x,le_rfl]
 have ns:∀i x,nu i x≠0->i< m^K/\t i<=x/\x<t (i+1):=λi x h=>by
  simp only[p,ne_eq,ite_eq_right_iff,Classical.not_imp]at h
  exact⟨h.1,(q i h.1).2.1 x h.2⟩
 obtain⟨N,R⟩:∃N,N=t (m^K):=⟨_,rfl⟩
 have n1:∀i< m^K,∑x∈range N,nu i x=1:=λi d=>by
  rw[<-(q i d).2.2]
  simp only[p,d,sU]
  refine (sum_subset (range_subset_range.2 (R ▸ ht d)) λx _ hx=>?_).symm
  by_contra h
  exact hx (mem_range.2 ((q i d).2.1 x h).2)
 set b:ℕ->ℕ->ℕ->ℝ:=λk c x=>∑i∈range (m^k),nu (c*m^k+i) x with D
 have b0:∀k c x,0<=b k c x:=λk c x=>sum_nonneg λi _=>n0 _ x
 have bs:∀k c x,b k c x≠0->∃i< m^k,nu (c*m^k+i) x≠0:=λk c x h=>by
  obtain⟨i,d,h⟩:=exists_ne_zero_of_sum_ne_zero h
  exact⟨i,mem_range.1 d,h⟩
 have bl:∀k c c' x y,c<c'->b k c x≠0->b k c' y≠0->x<y:=by
  intro k c c' x y hc h h'
  obtain⟨i,d,h⟩:=bs k c x h
  obtain⟨j,_,h'⟩:=bs k c' y h'
  have V:(c+1)*m^k<=c'*m^k:=fN _ hc
  rw[pP]at V
  exact (ns _ _ h).2.2.trans_le
   ((ht (show c*m^k+i+1<=c'*m^k+j by omega)).trans (ns _ _ h').2.1)
 have bN:∀k c x,b k c x≠0->x<N:=λk c x h=>by
  obtain⟨i,_,h⟩:=bs k c x h
  exact R ▸ (ns _ _ h).2.2.trans_le (ht (ns _ _ h).1)
 have b1:∀k c,(c+1)*m^k<=m^K->∑x∈range N,b k c x=(m:ℝ)^k:=by
  intro k c hc
  rw[pP]at hc
  simp only[D]
  rw[sum_comm,sum_congr rfl λi d=>n1 (c*m^k+i) (by
   have:=mem_range.1 d
   omega)]
  simp
 have bm:∀k a x,b (k+1) a x=∑j∈range m,b k (a*m+j) x:=by
  intro k a x
  simp only[D]
  rw[lJ,y8 (λi=>nu (a*(m*m^k)+i) x)]
  refine sum_congr rfl λj _=>sum_congr rfl λi _=>?_
  congr 1;ring
 have bz:∀i x,b 0 i x=nu i x:=λi x=>by simp[D]
 choose F n using λk c=>Fg N (b0 k c)
 set h:ℕ->ℕ->ℝ:=λk c=>∑x∈range N,b k c x*log (F k c x) with Q
 have top:∑i∈range (m^K),h 0 i<=h K 0+(m:ℝ)^K*log (dP (m^K)):=by
  have f0:=jR (m^K)
  set z:=dP (m^K)
  have F0:∀i x,0<=if b 0 i x≠0 then F 0 i x else 0:=λi x=>by
   split_ifs
   exacts [(iN (n 0 i).1 x).1,le_rfl]
  have gV:=M2V.avg (m^K) (λi x=>if b 0 i x≠0 then F 0 i x else 0)
   (λi _=>.dom _ _ (n 0 i).1 (F0 i) λx=>by
    split_ifs
    exacts [le_rfl,(iN (n 0 i).1 x).1])
   λi j l _ x y hx G=>bl 0 i j x y l (λe=>hx (by simp[e])) λe=>G (by simp[e])
  set g:ℕ->ℝ:=λx=>1/z*∑i∈range (m^K),(if b 0 i x≠0 then F 0 i x else 0)
  have C:∀i< m^K,∀x<N,nu i x≠0->0<F 0 i x/\F 0 i x/z<=g x:=by
   intro i d x hx e
   rw[<-bz]at e
   have A:=single_le_sum (λj _=>F0 j x) (mem_range.2 d)
   rw[if_pos e]at A
   refine⟨(n 0 i).2.1 x hx e,?_⟩
   rw[rI,c9]
   exact aA A (by positivity)
  have A:=(n K 0).2.2 g gV λx hx e=>by
   obtain⟨i,d,e⟩:=bs K 0 x e
   rw[zero_mul,dM]at e
   have o:=C i d x hx e
   exact (oV o.1 f0).trans_le o.2
  have o:∑x∈range N,∑i∈range (m^K),nu i x*(log (F 0 i x)-log z) <=
   ∑x∈range N,b K 0 x*log (g x):=by
   refine sum_le_sum λx hx=>?_
   simp only[D,zero_mul,dM]
   rw[sum_mul]
   refine sum_le_sum λi d=>?_
   by_cases e:nu i x=0
   ·simp[e]
   have E:=C i (mem_range.1 d) x (mem_range.1 hx) e
   rw[<-log_div E.1.ne' f0.ne']
   exact aA (log_le_log (oV E.1 f0) E.2) (n0 i x)
  rw[sum_comm]at o
  simp_rw [m9,sum_sub_distrib,<-sum_mul]at o
  rw[sum_congr rfl λi d=>n1 i (mem_range.1 d)]at o
  simp only[Q,bz,sum_const,card_range,bA,gZ,Nat.cast_pow]at A o ⊢
  linarith
 obtain⟨k,hk,a,S,U⟩:∃k<K,∃a< m^(K-(k+1)),
  ∑j∈range m,h k (a*m+j)-h (k+1) a<=(m:ℝ)^(k+1)*(ε^2/(4*m)):=by
  by_contra H
  push Not at H
  have A:=EL m K h H K le_rfl 0 (by simp)
  simp only[zero_mul,dM]at A
  have E:=kM T (show (0:ℝ)<(m:ℝ)^K by positivity)
  linarith
 have d:(a+1)*m^(k+1)<=m^K:=
  (fN _ S).trans (by rw[<-uZ];congr! 1;omega)
 have P:=n (k+1) a
 rw[funext (bm k a)]at P
 obtain⟨w,w0,ws,w1,wB,wd⟩:=EM (N:=N) m0 (s:=(m:ℝ)^k) (by positivity) O
  (B:=λj=>b k (a*m+j)) (f:=λj=>F k (a*m+j))
  (λj x=>b0 _ _ x) (λj x=>bN _ _ x)
  (λi j l _ x y hx G=>bl k _ _ x y (by omega) hx G)
  (λj r=>b1 k _ (by
   refine bD ?_ d
   rw[lJ,<-dI]
   exact fN _ (by rw[pP];omega)))
  (λj=>n _ _) P (by
   rw[show (m:ℝ)^k*(ε^2/4)=(m:ℝ)^(k+1)*(ε^2/(4*m)) by
    rw[gY (m:ℝ)];field_simp]
   refine bD (e9 ?_) U
   simp only[Q,bm k a])
 obtain⟨I,J⟩:∃I,I=(range (m^(k+1))).map (addLeftEmbedding (a*m^(k+1))):=
  ⟨_,rfl⟩
 have Ic:#I=m^(k+1):=by rw[J,card_map,card_range]
 have Il:∀i< m^(k+1),a*m^(k+1)+i< m^K:=λi _=>by
  rw[pP]at d
  omega
 have Is:∀x,∑i∈I,mu i x=∑j∈range m,b k (a*m+j) x:=λx=>by
  rw[<-bm,J,sum_map]
  refine sum_congr rfl λi d=>?_
  simp only[addLeftEmbedding_apply,p,Il i (mem_range.1 d),sU]
 have I0:(0:ℝ)<#I:=by rw[Ic];positivity
 have Ir:(#I:ℝ)=m*(m:ℝ)^k:=by rw[Ic];push_cast;ring
 refine⟨I,λi d=>?_,card_pos.1 (by exact_mod_cast I0),λx=>∑j∈range m,w j x,
  F (k+1) a,⟨λx=>sum_nonneg λj _=>w0 j x,λg C N'=>?_,
  hm ▸ ⟨w,w0,ws,w1,λx=>rfl⟩⟩,(n (k+1) a).1,λx hx=>?_,λN'=>?_⟩
 ·rw[J,mem_map]at d
  obtain⟨j,r,rfl⟩:=d
  exact mem_range.2 (Il j (mem_range.1 r))
 ·rw[zN N' (range m) g w]
  refine (sum_le_sum λj r=>w1 j (mem_range.1 r) g C N').trans ?_
  rw[sum_const,card_range,bA]
  exact e9 (by field_simp)
 ·obtain⟨j,r,e⟩:=exists_ne_zero_of_sum_ne_zero hx
  rw[Is x]
  exact mul_ne_zero (one_div_pos.2 I0).ne' (((b0 _ _ x).lt_of_ne' (wB j x e)).trans_le
   (single_le_sum (f:=λj=>b k (a*m+j) x) (λi _=>b0 _ _ x) r)).ne'
 ·refine bD (e9 (sum_congr rfl λx _=>?_)) (wd N')
  exact cD (λz=>|(∑j∈range m,w j x)*F (k+1) a x-z|) (by rw[Is x,Ir])
lemma BP (h:ℕ):(4:ℝ)^h=(2^h)^2:=by
 rw[show (4:ℝ)=2^2 by norm_num,<-k7,<-k7,c9]
lemma Dm (h a:ℕ):∃p:ℕ,512*4^h*dP p<=p/\(a:ℝ)<=dP p:=by
 set C:ℕ:=6144*4^h with b
 refine⟨max (kQ a) (C^2),?_,(Do a).trans (Ac (jE _ _))⟩
 have d:=AY ((yF a).trans_le (jE _ (C^2)))
 have f:(C:ℝ)^2<=(max (kQ a) (C^2):ℕ):=by
  exact_mod_cast eJ (kQ a) (C^2)
 set p:=max (kQ a) (C^2)
 have c:(C:ℝ)=6144*4^h:=by simp[b]
 have e:=le_sqrt_of_sq_le f
 rw[c]at e
 nlinarith[mul_self_sqrt (b9 (α:=ℝ) p),sqrt_nonneg p,
  aA d (show (0:ℝ)<=512*4^h by positivity)]
lemma FZ: ∃p:ℕ->ℕ,(∀h,512*4^h*dP (p h)<=p h) /\
 ∀h h',h<h'->(p h:ℝ)<=dP (p h'):=by
 choose g a b using Dm
 obtain⟨p,p0,ps⟩:∃p:ℕ->ℕ,p 0=g 0 0/\∀h,p (h+1)=g (h+1) (p h):=
  ⟨λh=>Nat.rec (motive:=λ_=>ℕ) (g 0 0) (λh r=>g (h+1) r) h,rfl,λ_=>rfl⟩
 have p1:∀h,512*4^h*dP (p h)<=p h:=by
  rintro (_ | h)
  ·rw[p0];exact a 0 0
  ·rw[ps];exact a _ _
 have p2:∀h,(p h:ℝ)<=dP (p (h+1)):=λh=>by rw[ps];exact b _ _
 have p3:Monotone p:=tS λh=>by
  have c:(1:ℝ)<=4^(h+1):=g9 (by norm_num)
  have:(p h:ℝ)<=p (h+1):=by nlinarith[p1 (h+1),p2 h,qK (p (h+1))]
  exact_mod_cast this
 refine⟨p,p1,λh h' l=>?_⟩
 obtain⟨k,rfl⟩:=j5 l
 exact bD (by exact_mod_cast p3 (h.le_add_right k)) (p2 (h+k))
structure v9 (p:ℕ) (t:ℕ->ℕ) (u v:ℕ->ℕ->ℝ) (D:ℝ) (c:ℕ->ℝ):Prop where
 ris:zH p t u
 mem:∀i<p,M2V (v i)
 sup:∀i<p,∀x,v i x≠0->u i x≠0
 big:3/4*(p:ℝ)<=D
 val:∑x∈range (t p),∑i∈range p,u i x*v i x=D
 eq:∀x,c x=√((∑i∈range p,u i x*v i x)/D)
lemma A1 (h:v9 p t u v D c):m6 p v/\∀x,0<=∑i∈range p,u i x /\
 0<=∑i∈range p,v i x/\0<=∑i∈range p,u i x*v i x /\
 ∑i∈range p,u i x*v i x<=(∑i∈range p,u i x)*∑i∈range p,v i x:=by
 have e:∀i∈range p,∀x,0<=u i x:=λi a=>(h.ris.av i (mem_range.1 a)).1
 have d:∀i∈range p,∀x,0<=v i x:=λi a x=>
  (iN (h.mem i (mem_range.1 a)) x).1
 refine⟨λi j l b x y hx g=>qY h.ris i j l b x y
  (h.sup i (l.trans b) x hx) (h.sup j b y g),λx=>⟨sum_nonneg λi a=>e i a x,
  sum_nonneg λi a=>d i a x,sum_nonneg λi a=>aD (e i a x) (d i a x),?_⟩⟩
 rw[sum_mul]
 exact sum_le_sum λi a=>aA
  (single_le_sum (f:=λi=>v i x) (λj b=>d j b x) a) (e i a x)
lemma AZ {h:ℕ}(l:512*4^h*dP p<=p)(H:v9 p t u v D c):
 ∃b,(∀g,0<=c g)/\(∀g,c g≠0->g<b) /\
 ∑g∈range b,c g^2=1/\∀g,c g<=1/2^(h+1):=by
 have m:(0:ℝ)<4^h:=by positivity
 have n:3840*(4:ℝ)^h<=D:=by nlinarith[H.big,qK p]
 have d:0<D:=by linarith
 have k:=λx=>((A1 H).2 x).2.2.1
 refine⟨t p,λg=>H.eq g ▸ sqrt_nonneg _,λg j=>?_,?_,λg=>?_⟩
 ·obtain⟨i,a,f⟩:=exists_ne_zero_of_sum_ne_zero
   (λe=>j (by rw[H.eq,e];simp):∑i∈range p,u i g*v i g≠0)
  have a:=mem_range.1 a
  exact (H.ris.sup i a g (left_ne_zero_of_mul f)).2.trans_le (H.ris.mono a)
 ·simp_rw [H.eq,sq_sqrt (eD (k _) d.le)]
  rw[<-sum_div,H.val,tI d.ne']
 ·have f:∑i∈range p,u i g*v i g<=1:=
   (sum_le_sum λi a=>eW ((H.ris.av i (mem_range.1 a)).1 g)
    (iN (H.mem i (mem_range.1 a)) g).2).trans
    (sH (qY H.ris) g λi a=>
     ⟨(H.ris.av i a).1 g,v4 (H.ris.av i a).2.1 g⟩).2
  rw[H.eq,sqrt_le_iff,show ((1:ℝ)/2^(h+1))^2=1/(4*4^h) by
   rw[BP];ring,fC d (by positivity)]
  exact⟨by positivity,by nlinarith⟩
lemma x3 {h:ℕ}(m:512*4^h*dP p<=p)(l:1<=q)(o:(p:ℝ)<=dP q)
 {t':ℕ->ℕ} {u' v':ℕ->ℕ->ℝ} {D':ℝ} {c':ℕ->ℝ}
 (H:v9 p t u v D c) (H':v9 q t' u' v' D' c') (b:ℕ) :
 ∑g∈range b,c g*c' g<=1/2^h:=by
 have e:(0:ℝ)<4^h:=by positivity
 have fq:=jR q
 have p0:0<(p:ℝ):=by nlinarith[qK p]
 have q0:0<(q:ℝ):=by exact_mod_cast l
 have D0:0<D:=by linarith[H.big]
 have D0':0<D':=by linarith[H'.big]
 obtain⟨s,d⟩:=A1 H
 obtain⟨s',a⟩:=A1 H'
 have j:=Ep H.ris H'.mem s' _ sD b
 have f:=BQ H.mem s (λg n N=>FR H'.ris n _ sD N) b
 rw[card_range]at j f
 set U:ℕ->ℝ:=λx=>∑i∈range p,u i x
 set V:ℕ->ℝ:=λx=>∑i∈range p,v i x
 set U':ℕ->ℝ:=λx=>∑i∈range q,u' i x
 set V':ℕ->ℝ:=λx=>∑i∈range q,v' i x
 have a0:∀x,0<=V' x*U x:=λx=>aD (a x).2.1 (d x).1
 have b0:∀x,0<=V x*U' x:=λx=>aD (d x).2.1 (a x).1
 have z:∀x,0<=V' x*U x/(D*D'):=λx=>eD (a0 x) (by positivity)
 have X0:=sum_nonneg λx (_:x∈range b)=>a0 x
 have Y0:=sum_nonneg λx (_:x∈range b)=>b0 x
 refine (sum_le_sum λx _=>(?_:_<=√(V' x*U x/(D*D'))*√(V x*U' x))).trans
  ((sum_sqrt_mul_sqrt_le _ z b0).trans ?_)
 ·rw[H.eq,H'.eq,<-sqrt_mul (eD (d x).2.2.1 D0.le),<-sqrt_mul (z x),
   div_mul_div_comm,eO]
  refine sqrt_le_sqrt (mA ((cB (d x).2.2.2 (a x).2.2.2
   (a x).2.2.1 (aD (d x).1 (d x).2.1)).trans (e9 (by ring))) (by positivity))
 rw[<-sum_div,<-sqrt_mul (eD X0 (by positivity)),sqrt_le_iff,mG,gO,
  <-BP,eO,fC (by positivity) e,bS]
 refine⟨by positivity,?_⟩
 have k:=cB (j.trans (show _<=4*dP q by linarith)) f Y0 (by positivity)
 rw[show 4*dP q*(dP p*(40*(q/dP q)))=160*(dP p*q) by
  field_simp;ring]at k
 have r:=cB H.big H'.big (by positivity) D0.le
 nlinarith[aC m q0.le,aC k e.le,
  sT (sT e (jR p)) q0]
lemma Cz (y:1<=q)(I:0<ε)(w:ε<=1/4){nu:ℕ->ℕ->ℝ}
 (n:Monotone t) (p:∀j<q,Bh (t j) (u j)) (k:∀j<q,M2V (v j))
 (m:∀j<q,∀x,u j x≠0->nu j x≠0)
 (z:∀j<q,∀N,∑x∈range N,|u j x*v j x-nu j x|<=ε)
 (l:∀j<q,j7 (nu j) (t j) (t (j+1))) :
 ∃D c,v9 q t u (λj x=>if u j x≠0 then v j x else 0) D c /\
  ∀b,∑g∈range b,|(1/(q:ℝ))*∑j∈range q,nu j g-c g^2|<=2*ε:=by
 classical
 have q0:0<(q:ℝ):=by exact_mod_cast y
 have e1:∀j x,u j x*(if u j x≠0 then v j x else 0)=u j x*v j x:=λj x=>by
  by_cases h:u j x=0<;>simp[h]
 set a:ℕ->ℝ:=λx=>∑j∈range q,u j x*v j x with A
 have a0:∀x,0<=a x:=λx=>sum_nonneg λj d=>
  aD ((p j (mem_range.1 d)).1 x) (iN (k j (mem_range.1 d)) x).1
 obtain⟨D,o⟩:∃D,D=∑x∈range (t q),a x:=⟨_,rfl⟩
 have H:∑x∈range (t q),∑j∈range q,nu j x=q:=by
  rw[sum_comm,sum_congr rfl λj d=>((sum_subset (range_subset_range.2
   (n (mem_range.1 d))) λx _ hx=>by_contra λh=>hx (mem_range.2
   ((l j (mem_range.1 d)).2.1 x h).2)).symm.trans (l j (mem_range.1 d)).2.2)]
  simp
 have s:∀N,∑x∈range N,|∑j∈range q,nu j x-a x|<=q*ε:=λN=>by
  calc
   _<=∑x∈range N,∑j∈range q,|u j x*v j x-nu j x|:=by
    refine sum_le_sum λx _=>?_
    rw[tL,<-sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
   _=∑j∈range q,∑x∈range N,|u j x*v j x-nu j x|:=sum_comm
   _<=∑j∈range q,ε:=sum_le_sum λj d=>z j (mem_range.1 d) N
   _=_:=by simp
 have r:|(q:ℝ)-D|<=q*ε:=by
  rw[show (q:ℝ)-D=∑x∈range (t q),(∑j∈range q,nu j x-a x) by
   rw[sum_sub_distrib,H,o]]
  exact (abs_sum_le_sum_abs _ _).trans (s _)
 have G:3/4*(q:ℝ)<=D:=by nlinarith[(abs_le.1 r).2]
 have D0:0<D:=by linarith
 refine⟨D,λx=>√(a x/D),⟨⟨n,p,λi f x h=>(l i f).2.1 x (m i f x h)⟩,
  λi f=>.dom _ _ (k i f) (λx=>?_) λx=>?_,λi _ x h e=>h (by simp[e]),G,
  by simp only[e1];exact o.symm,λx=>by simp only[e1,A]⟩,λb=>?_⟩
 ·split_ifs
  exacts [(iN (k i f) x).1,le_rfl]
 ·split_ifs
  exacts [le_rfl,(iN (k i f) x).1]
 have F:∀x∈range b,|(1/(q:ℝ))*∑j∈range q,nu j x-√(a x/D)^2| <=
  1/q*|∑j∈range q,nu j x-a x|+|(q:ℝ)-D|/(q*D)*a x:=by
  intro x _
  rw[sq_sqrt (eD (a0 x) D0.le),show (1/(q:ℝ))*∑j∈range q,nu j x-a x/D =
   1/q*(∑j∈range q,nu j x-a x)+-((q-D)/(q*D)*a x) by field_simp;ring]
  refine (abs_add_le _ _).trans (e9 ?_)
  rw[abs_neg,oY,oY,kH (by positivity:0<1/(q:ℝ)),abs_div,
   kH (by positivity:0<(q:ℝ)*D),mB (a0 x)]
 refine (sum_le_sum F).trans ?_
 rw[sum_add_distrib,<-mul_sum,<-mul_sum]
 have E:∑x∈range b,a x<=D:=o ▸ v3 a0 λx hx=>by
  obtain⟨j,d,h⟩:=exists_ne_zero_of_sum_ne_zero hx
  have d:=mem_range.1 d
  exact mem_range.2 (((l j d).2.1 x (m j d x (left_ne_zero_of_mul h))).2.trans_le (n d))
 have C:=aA (s b) (show 0<=1/(q:ℝ) by positivity)
 have B:=cB (mA r (show 0<=q*D by positivity)) E
  (sum_nonneg λx _=>a0 x) (by positivity)
 rw[show 1/(q:ℝ)*(q*ε)=ε by field_simp]at C
 rw[show q*ε/(q*D)*D=ε by field_simp]at B
 linarith
theorem DE: ∃A:ℕ->Set (ℕ->ℝ),g6 A:=by
 classical
 obtain⟨p,f,n⟩:=FZ
 have p0:∀h,1<=p h:=λh=>by
  have:=(sT (show (0:ℝ)<512*4^h by positivity) (jR (p h))).trans_le (f h)
  exact_mod_cast this
 refine⟨λh=>{c | ∃t u v D,v9 (p h) t u v D c},?_,?_,λh e he=>?_⟩
 ·rintro h c ⟨t,u,v,D,H⟩
  exact AZ (f h) H
 ·rintro h h' k c ⟨t,u,v,D,H⟩ c' ⟨t',u',v',D',H'⟩ b
  rcases k.lt_or_gt with l | l
  ·rw[nV l.le]
   exact x3 (f h) (p0 h') (n h h' l) H H' b
  ·rw[wN l.le]
   exact (sum_congr rfl λx _=>c9 _ _).trans_le
    (x3 (f h') (p0 h) (n h' h l) H' H b)
 ·have e0:0< min (1/4) (e/2):=lt_min (by norm_num) (by positivity)
  choose L r using λM=>FQ M e0
  refine⟨p h,L,λM ν=>∃u v,Bh M u/\M2V v/\(∀x,u x≠0->ν x≠0) /\
   ∀N,∑x∈range N,|u x*v x-ν x|<=min (1/4) (e/2),p0 h,
   λM mu t ht _ m=>r M mu t ht m,λnu M q hG=>?_⟩
  have g:=λj i=>(hG j i).1
  dsimp only at g
  choose! u v a b c d using g
  obtain⟨D,c,H,o⟩:=Cz (p0 h) e0 (dE _ _) q a b c d
   λj i=>(hG j i).2
  exact⟨c,(⟨_,_,_,_,H⟩:∃t u v D,v9 (p h) t u v D c),
   λb=>(o b).trans (by linarith[cU (1/4) (e/2)])⟩
end
section M4sec
lemma rC (a:aT):Integrable (λt=>‖a t‖) (haarAddCircle (T:=(1:ℝ))):=
 a.continuous.norm.integrable_of_hasCompactSupport (aW _)
lemma qJ {f:Cir->ℝ}(a:Continuous f):Integrable f (haarAddCircle (T:=(1:ℝ))):=
 a.integrable_of_hasCompactSupport (aW _)
lemma cW (a:aT):0<=n1 a:=integral_nonneg λ_=>aH _
lemma cV (a:aT):0<=n2 a:=aQ _
lemma c8 (F:Vec):0<=l2 F:=aQ _
lemma nD: n1 0=0:=by simp[n1]
lemma dX: n2 0=0:=by simp[n2]
lemma fV (a b:aT):n1 (a+b)<=n1 a+n1 b:=by
 unfold n1
 rw[<-integral_add (rC a) (rC b)]
 exact integral_mono (rC (a+b)) ((rC a).add (rC b)) λt=>bR _ _
lemma z4 (h a:aT)(r:ℝ)(b:∀t,‖h t‖<=r):n1 (h*a)<=r*n1 a:=by
 unfold n1
 rw[<-integral_const_mul]
 refine integral_mono (rC (h*a)) ((rC a).const_mul r) λt=>?_
 simp only[cC,d1]
 exact aC (b t) (aH _)
lemma oH (a:aT):n2 a^2=∫t,‖a t‖^2 ∂haarAddCircle:=
 a9 (integral_nonneg λ_=>by positivity)
lemma z3 (h a:aT)(r:ℝ)(b:0<=r)(c:∀t,‖h t‖<=r):n2 (h*a)<=r*n2 a:=by
 refine aU ?_ (aD b (cV a)) |>.2
 rw[bK,oH,oH,<-integral_const_mul]
 refine integral_mono (qJ (by fun_prop)) (qJ (by fun_prop)) λt=>?_
 simp only[cC,d1,bK]
 exact aC (aI (aH _) (c t) 2) (by positivity)
lemma Eo (a b:aT):(∫t,‖a t‖*‖b t‖ ∂haarAddCircle (T:=(1:ℝ)))<=n2 a*n2 b:=by
 set C:=∫t,‖a t‖*‖b t‖ ∂haarAddCircle (T:=(1:ℝ)) with e
 have f:0<=C:=integral_nonneg λ_=>by positivity
 have c:∀x:ℝ,0<=n2 a^2*(x*x)+(-2*C)*x+n2 b^2:=by
  intro x
  have h:0<=∫t,(x*‖a t‖-‖b t‖)^2 ∂haarAddCircle (T:=(1:ℝ)):=
   integral_nonneg λ_=>by positivity
  have g:(∫t,(x*‖a t‖-‖b t‖)^2 ∂haarAddCircle (T:=(1:ℝ))) =
   (x*x)*(∫t,‖a t‖^2 ∂haarAddCircle (T:=(1:ℝ)))+(-2*x)*C +
    ∫t,‖b t‖^2 ∂haarAddCircle (T:=(1:ℝ)):=by
   rw[e,<-integral_const_mul,<-integral_const_mul,<-integral_add,<-integral_add]
   ·refine integral_congr_ae (aX λt=>?_)
    simp only
    ring
   all_goals exact qJ (by fun_prop)
  rw[oH,oH]
  linarith
 have d:=t9 c
 unfold discrim at d
 refine aU ?_ (aD (cV a) (cV b)) |>.2
 nlinarith
lemma wV (a b:aT):n2 (a+b)<=n2 a+n2 b:=by
 refine aU ?_ (bZ (cV a) (cV b)) |>.2
 have h:=Eo a b
 have c:n2 (a+b)^2<=(∫t,‖a t‖^2 ∂haarAddCircle (T:=(1:ℝ))) +
  2*(∫t,‖a t‖*‖b t‖ ∂haarAddCircle (T:=(1:ℝ))) +
  ∫t,‖b t‖^2 ∂haarAddCircle (T:=(1:ℝ)):=by
  rw[oH,<-integral_const_mul,<-integral_add,<-integral_add]
  ·refine integral_mono (qJ (by fun_prop)) (qJ (by fun_prop)) λt=>?_
   simp only[d3]
   have:=bR (a t) (b t)
   nlinarith[aH (a t+b t),aH (a t),aH (b t)]
  all_goals exact qJ (by fun_prop)
 rw[<-oH,<-oH]at c
 nlinarith
lemma uJ (a b:aT):n1 (a*b)<=n2 a*n2 b:=by
 refine bD (e9 ?_) (Eo a b)
 simp[n1]
lemma u5 {ι:Type}(s:Finset ι)(f g h:ι->ℝ)(c:∀i∈s,0<=h i)
 (a:∀i∈s,h i<=f i+g i) :
 √(∑i∈s,h i^2)<=√(∑i∈s,f i^2)+√(∑i∈s,g i^2):=by
 have j:=a9 (bM λi (_:i∈s)=>aB (f i))
 have e:=a9 (bM λi (_:i∈s)=>aB (g i))
 have d:=bB s f g
 refine b7.2 ⟨by positivity,?_⟩
 have k:∑i∈s,h i^2<=∑i∈s,f i^2+2*∑i∈s,f i*g i+∑i∈s,g i^2:=by
  rw[aV,<-aP,<-aP]
  refine aK λi b=>?_
  have:=aI (c i b) (a i b) 2
  nlinarith
 nlinarith
lemma jQ (F:Vec)(T:Finset ℕ)(b:F.support⊆T):l2 F^2=∑i∈T,n2 (F i)^2:=by
 unfold l2
 rw[a9 (bM λ_ _=>aB _)]
 refine bV b λi _ a=>?_
 rw[aL.1 a,dX];simp
lemma kP (F:Vec)(T:Finset ℕ)(a:F.support⊆T):
 l2 F=√(∑i∈T,n2 (F i)^2):=by
 rw[<-jQ F T a,cX (c8 F)]
lemma wY (F G:Vec):l2 (F+G)<=l2 F+l2 G:=by
 classical
 rw[kP (F+G) (F.support∪G.support) gW,
  kP F _ cZ,kP G _ (dQ (s₁:=F.support))]
 exact u5 _ _ _ _ (λi _=>cV _) λi _=>wV _ _
lemma Dd (a:aT)(r:ℝ)(F:Vec)(c:0<=r)(d:∀t,‖a t‖<=r):
 l2 (F.mapRange (λb=>a*b) (mul_zero a))<=r*l2 F:=by
 rw[kP _ F.support eL]
 refine b7.2 ⟨aD c (c8 F),?_⟩
 rw[bK,jQ F _ (fK _),aV]
 refine aK λi _=>?_
 rw[<-bK,aN]
 exact aI (cV _) (z3 a _ r c d) 2
lemma wX (F:Vec):l2 F<=∑i∈F.support,n2 (F i):=by
 refine b7.2 ⟨bM λ_ _=>cV _,?_⟩
 exact jH λ_ _=>cV _
lemma a8 (a b:ℕ)(F:Vec)(i:ℕ):cut a b F i=if a<=i/\i<b then F i else 0:=by
 unfold cut;rw[cY]
lemma nW (a b:ℕ)(F:Vec):(cut a b F).support⊆F.support:=by
 intro i c
 rw[aM,a8]at c
 rw[aM]
 exact λh=>c (by simp[h])
lemma Cl (F:Vec)(a b c:ℕ)(g:a<=b)(f:b<=c):
 l2 (cut a b F)^2+l2 (cut b c F)^2<=l2 (cut a c F)^2:=by
 rw[jQ _ F.support (nW _ _ _),jQ _ F.support (nW _ _ _),
  jQ _ F.support (nW _ _ _),<-aP]
 refine aK λi _=>?_
 simp only[a8]
 by_cases e:a<=i/\i<b
 ·rw[if_pos e,if_neg (by omega),if_pos (by omega),dX];simp
 ·rw[if_neg e]
  by_cases d:b<=i/\i<c
  ·rw[if_pos d,if_pos (by omega),dX];simp
  ·rw[if_neg d,dX]
   nlinarith[aB (n2 (if a<=i/\i<c then F i else 0))]
lemma De (F:Vec)(a b:ℕ):l2 (cut a b F)<=l2 F:=by
 refine aU ?_ (c8 F) |>.2
 rw[jQ _ F.support (nW _ _ _),jQ F F.support (fK _)]
 refine aK λi _=>?_
 rw[a8]
 split_ifs
 ·exact le_rfl
 ·rw[dX];nlinarith[aB (n2 (F i))]
lemma lP (f F:Vec)(T:Finset ℕ)(b:f.support⊆T):pair f F=∑i∈T,f i*F i:=by
 unfold pair
 refine bV b λi _ a=>?_
 rw[aL.1 a,zero_mul]
lemma dA (f g F:Vec):pair (f+g) F=pair f F+pair g F:=by
 classical
 rw[lP (f+g) F (f.support∪g.support) gW,
  lP f F _ cZ,lP g F _ (dQ (s₁:=f.support)),
  <-aP]
 exact aE rfl λi _=>by rw[bJ,oX]
lemma nQ (f F G:Vec):pair f (F+G)=pair f F+pair f G:=by
 unfold pair
 rw[<-aP]
 exact aE rfl λi _=>by rw[bJ,nA]
lemma xO (F:Vec):pair 0 F=0:=by simp[pair]
lemma wU (f:Vec):pair f 0=0:=by simp[pair]
lemma cI {ι:Type}(s:Finset ι)(f:ι->Vec)(F:Vec):
 pair (∑j∈s,f j) F=∑j∈s,pair (f j) F:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[xO]
 | insert a s b ih=>rw[bF b,bF b,dA,ih]
lemma kX {ι:Type}(s:Finset ι)(F:ι->Vec)(f:Vec):
 pair f (∑j∈s,F j)=∑j∈s,pair f (F j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[wU]
 | insert a s b ih=>rw[bF b,bF b,nQ,ih]
lemma dD (c:ℂ)(f F:Vec):pair (c•f) F=c•pair f F:=by
 rw[lP (c•f) F f.support eU]
 unfold pair
 rw[fF]
 exact aE rfl λi _=>by rw[aJ,jI]
lemma xP (a:aT)(f F:Vec):
 pair f (F.mapRange (λb=>a*b) (mul_zero a))=a*pair f F:=by
 unfold pair
 rw[aV]
 exact aE rfl λi _=>by rw[aN];ring
lemma d9 {ι:Type}(s:Finset ι)(f:ι->aT):n1 (∑j∈s,f j)<=∑j∈s,n1 (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[nD]
 | insert a s b ih=>
  rw[bF b,bF b]
  exact (fV _ _).trans (by linarith)
lemma eB (c:ℂ)(a:aT):n1 (c•a)=‖c‖*n1 a:=by
 unfold n1
 rw[<-integral_const_mul]
 simp
lemma dR (n:ℕ):0<ww n:=by unfold ww;positivity
lemma AO (n:ℕ):ww n^2=1/4096*(1/4)^n:=by
 unfold ww
 rw[mG,<-k7,gO,show (n+6)*2=2*n+12 by ring,uZ,k7,mG]
 norm_num
lemma AP: HasSum (λn=>ww n^2) (1/3072):=by
 have h:=(hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left (1/4096)
 rw[show (λn=>ww n^2)=λn=>1/4096*(1/4)^n from funext AO]
 rw[show (1/3072:ℝ)=1/4096*(1-1/4)⁻¹ by norm_num]
 exact h
def m4S (F:Vec):ℝ:=∑i∈F.support,n2 (F i)
def m4U (F:Vec) (g:ℕ):ℝ:=if g % 2=0 then n2 (F (g/2)) else 4*ww (g/2)*m4S F
lemma lQ (F:Vec):0<=m4S F:=bM λ_ _=>cV _
lemma s0 (F:Vec)(i:ℕ):m4U F (2*i)=n2 (F i):=by simp[m4U]
lemma u6 (F:Vec)(n:ℕ):m4U F (2*n+1)=4*ww n*m4S F:=by
 unfold m4U
 rw[if_neg (by omega),show (2*n+1)/2=n by omega]
lemma Cr (F:Vec)(g:ℕ):0<=m4U F g:=by
 unfold m4U
 split_ifs
 ·exact cV _
 ·have:=dR (g/2)
  have:=lQ F
  positivity
lemma sG (F:Vec):HasSum (λg=>m4U F g^2) (l2 F^2+16*m4S F^2*(1/3072)):=by
 refine HasSum.even_add_odd ?_ ?_
 ·simp only[s0]
  rw[jQ F _ (fK _)]
  refine hasSum_sum_of_ne_finset_zero λi a=>?_
  rw[aL.1 a,dX];simp
 ·have h:=AP.mul_left (16*m4S F^2)
  rw[show (λn=>m4U F (2*n+1)^2)=λn=>16*m4S F^2*ww n^2 from
   funext λn=>by rw[u6];ring]
  exact h
lemma z5 (F:Vec):l2 F^2+16*m4S F^2*(1/3072)<=4*m4S F^2:=by
 have h:=aI (c8 F) (wX F) 2
 change l2 F^2<=m4S F^2 at h
 nlinarith[aB (m4S F)]
def m4V (w:ℝ) (N:ℕ) (f:ℕ->Vec) (a:ℕ->ℕ) (F:Vec):ℝ:=
 √(∑k∈range N,(w*n1 (pair (f k) (cut (a k) (a (k+1)) F)))^2)
def m4f (n:ℕ) (G:ℕ->Grp):Vec:=∑j∈range (dd n),bE (G j)
lemma nX (n N:ℕ)(G:ℕ->ℕ->Grp)(a:ℕ->ℕ)(F:Vec):
 cE n N G a F=m4V (ww n) N (λk=>m4f n (G k)) a F:=rfl
lemma Cp (w:ℝ)(N:ℕ)(f:ℕ->Vec)(a:ℕ->ℕ)(F:Vec):0<=m4V w N f a F:=
 aQ _
lemma y2 (w:ℝ)(N:ℕ)(f:ℕ->Vec)(a:ℕ->ℕ)(F:Vec):
 m4V w N f a F^2=∑k∈range N,(w*n1 (pair (f k) (cut (a k) (a (k+1)) F)))^2:=
 a9 (bM λ_ _=>aB _)
lemma t5 (n N:ℕ)(G:ℕ->ℕ->Grp)(a:ℕ->ℕ)(F:Vec):0<=cE n N G a F:=
 aQ _
lemma EJ (w:ℝ)(b:0<=w)(N:ℕ)(f:ℕ->Vec)(a:ℕ->ℕ)(F F':Vec):
 m4V w N f a (F+F')<=m4V w N f a F+m4V w N f a F':=by
 refine u5 _ _ _ _ (λk _=>aD b (cW _)) λk _=>?_
 rw[<-nA]
 refine aA ?_ b
 have:cut (a k) (a (k+1)) (F+F')=cut (a k) (a (k+1)) F+cut (a k) (a (k+1)) F':=by
  unfold cut;exact Finsupp.filter_add
 rw[this,nQ]
 exact fV _ _
lemma AS (n N:ℕ)(G:ℕ->ℕ->Grp)(a:ℕ->ℕ)(F F':Vec):
 cE n N G a (F+F')<=cE n N G a F+cE n N G a F':=by
 simp only[nX]
 exact EJ _ (dR n).le _ _ _ _ _
lemma Cm (x y:ℕ)(a:aT)(F:Vec):
 cut x y (F.mapRange (λb=>a*b) (mul_zero a))=(cut x y F).mapRange (λb=>a*b) (mul_zero a):=by
 ext1 i
 rw[a8,aN,aN,a8]
 split_ifs
 ·rfl
 ·rw[mul_zero]
lemma EI (w:ℝ)(d:0<=w)(N:ℕ)(f:ℕ->Vec)(a:ℕ->ℕ)(F:Vec)(c:aT)(r:ℝ)(e:0<=r)
 (hc:∀t,‖c t‖<=r) :
 m4V w N f a (F.mapRange (λb=>c*b) (mul_zero c))<=r*m4V w N f a F:=by
 refine b7.2 ⟨aD e (Cp _ _ _ _ _),?_⟩
 rw[bK,y2,aV]
 refine aK λk _=>?_
 rw[<-bK]
 refine aI (aD d (cW _)) ?_ 2
 rw[Cm,xP]
 have g:=aA (z4 c (pair (f k) (cut (a k) (a (k+1)) F)) r hc) d
 linarith
lemma AR (n N:ℕ)(G:ℕ->ℕ->Grp)(a:ℕ->ℕ)(F:Vec)(c:aT)(r:ℝ)(d:0<=r)
 (hc:∀t,‖c t‖<=r) :
 cE n N G a (F.mapRange (λb=>c*b) (mul_zero c))<=r*cE n N G a F:=by
 simp only[nX]
 exact EI _ (dR n).le _ _ _ _ _ _ d hc
def lO (c d:ℕ) (a:ℕ->ℕ) (k:ℕ):ℕ:=max c (min d (a k))
lemma t4 (c d:ℕ){a:ℕ->ℕ}(e:Monotone a):Monotone (lO c d a):=by
 intro i j b
 have:=e b
 unfold lO
 omega
lemma Cn (c d x y:ℕ)(F:Vec):
 cut x y (cut c d F)=cut (max c (min d x)) (max c (min d y)) F:=by
 ext1 i
 simp only[a8]
 by_cases h:max c (min d x)<=i/\i< max c (min d y)
 ·rw[if_pos h,if_pos (by omega),if_pos (by omega)]
 ·rw[if_neg h]
  by_cases a:x<=i/\i<y
  ·rw[if_pos a,if_neg (by omega)]
  ·rw[if_neg a]
lemma lB (n N:ℕ)(G:ℕ->ℕ->Grp)(a:ℕ->ℕ)(c d:ℕ)(F:Vec):
 cE n N G a (cut c d F)=cE n N G (lO c d a) F:=by
 simp only[nX]
 unfold m4V lO
 simp only[Cn]
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Psi:Vec->ℕ->ℝ}
lemma rB (h:bQ A sg Psi)(F:Vec)(n:ℕ):ww n*l2 F<=Psi F (2*n+1):=by
 have b:=h.lower F n 0 (λ_ _=>0) (λ_=>0) ⟨qH,λk hk=>absurd hk (iP k)⟩
 have a:=t5 n 0 (λ_ _=>0) (λ_=>0) F
 linarith
theorem sR (h:bQ A sg Psi)(F G:Vec)(g:ℕ):Psi (F+G) g<=Psi F g+Psi G g:=by
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·rw[h.even,h.even,h.even,bJ];exact wV _ _
 ·have b:=dR n
  have f:=rB h F n
  have e:=rB h G n
  have d:=h.upper (F+G) n (Psi F (2*n+1)-ww n*l2 F+(Psi G (2*n+1)-ww n*l2 G))
   (λN Gr a hc=>by
    have e1:=h.lower F n N Gr a hc
    have e2:=h.lower G n N Gr a hc
    have e3:=AS n N Gr a F G
    linarith) (by linarith)
  have c:=aA (wY F G) b.le
  linarith
theorem BK (h:bQ A sg Psi)(a:aT)(r:ℝ)(F:Vec)(g:ℕ)(d:∀t,‖a t‖<=r):
 Psi (F.mapRange (λb=>a*b) (mul_zero a)) g<=r*Psi F g:=by
 have c:0<=r:=(aH _).trans (d 0)
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·rw[h.even,h.even,aN];exact z3 _ _ r c d
 ·have e:=dR n
  have j:=rB h F n
  have i:=h.upper (F.mapRange (λb=>a*b) (mul_zero a)) n (r*(Psi F (2*n+1)-ww n*l2 F))
   (λN Gr b hc=>by
    have e1:=h.lower F n N Gr b hc
    refine (AR n N Gr b F a r c d).trans (aA (by linarith) c))
   (aD c (by linarith))
  have f:=aA (Dd a r F c d) e.le
  nlinarith
lemma yY (h:bQ A sg Psi)(c:ℂ)(F:Vec)(g:ℕ):Psi (c•F) g<=‖c‖*Psi F g:=by
 have d:=BK h (ContinuousMap.const _ c) ‖c‖ F g (λt=>le_rfl)
 have a:F.mapRange (λb=>(ContinuousMap.const _ c:aT)*b) (mul_zero _)=c•F:=by
  ext i t
  simp
 rwa [a]at d
theorem oE (h:bQ A sg Psi)(c:ℂ)(F:Vec)(g:ℕ):Psi (c•F) g=‖c‖*Psi F g:=by
 refine dY (yY h c F g) ?_
 by_cases hc:c=0
 ·rw[hc,iE,zero_mul];exact h.nonneg _ _
 ·have a:=yY h c⁻¹ (c•F) g
  rw[inv_smul_smul₀ hc F,mQ]at a
  have b:0<‖c‖:=k9.2 hc
  rwa [vI,iB b,c9]at a
theorem uY (h:bQ A sg Psi)(a b:ℕ)(F:Vec)(g:ℕ):Psi (cut a b F) g<=Psi F g:=by
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·rw[h.even,h.even,a8]
  split_ifs
  ·exact le_rfl
  ·rw[dX];exact cV _
 ·have c:=dR n
  have f:=rB h F n
  have e:=h.upper (cut a b F) n (Psi F (2*n+1)-ww n*l2 F)
   (λN Gr x hc=>by
    have e1:=h.lower F n N Gr (lO a b x) ⟨t4 a b hc.1,hc.2⟩
    rw[lB]
    linarith) (by linarith)
  have d:=aA (De F a b) c.le
  linarith
theorem cH (h:bQ A sg Psi)(F:Vec):Summable (λg=>Psi F g^2):=by
 refine fJ (λg=>aB _) (λg=>?_) (sG F).summable
 refine aI (h.nonneg _ _) ?_ 2
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·rw[h.even,s0]
 ·rw[u6];exact h.bound F n
lemma AQ (V:Vec->ℕ->ℝ)(G:Grp)(hG:∀g∈G.2.1.support,Dom V g (bv G g))(F:Vec):
 n1 (pair (bE G) F)<=∑g∈G.2.1.support,|co G g| *V F g:=by
 unfold bE
 rw[cI]
 refine (d9 _ _).trans (aK λg a=>?_)
 rw[dD,eB,aF,dV]
 exact aA (hG g a F) (gJ _)
theorem mF (h:bQ A sg Psi)(G:Grp)(hG:Adm A Psi G)(F:Vec):
 n1 (pair (bE G) F)<=∑g∈G.2.1.support,|co G g| *Psi F g:=by
 have _:=h
 exact AQ Psi G hG.2.2 F
lemma Cq (w:ℝ)(N₁ N₂:ℕ)(f₁ f₂:ℕ->Vec)(f₀:Vec)(a₁ a₂:ℕ->ℕ)(F:Vec):
 m4V w N₁ f₁ a₁ F^2+m4V w N₂ f₂ a₂ F^2 <=
  m4V w (N₁+1+N₂) (λk=>if k<N₁ then f₁ k else if k=N₁ then f₀ else f₂ (k-(N₁+1)))
   (λk=>if k<=N₁ then a₁ k else a₂ (k-(N₁+1))) F^2:=by
 rw[y2,y2,y2,Finset.sum_range_add,iR]
 have c:∀x∈range N₁,(w*n1 (pair (f₁ x) (cut (a₁ x) (a₁ (x+1)) F)))^2 =
  (w*n1 (pair (if x<N₁ then f₁ x else if x=N₁ then f₀ else f₂ (x-(N₁+1)))
   (cut (if x<=N₁ then a₁ x else a₂ (x-(N₁+1)))
    (if x+1<=N₁ then a₁ (x+1) else a₂ (x+1-(N₁+1))) F)))^2:=by
  intro x hx
  have a:=aS.1 hx
  rw[if_pos a,if_pos a.le,if_pos (by omega)]
 have b:∀x∈range N₂,(w*n1 (pair (f₂ x) (cut (a₂ x) (a₂ (x+1)) F)))^2 =
  (w*n1 (pair (if N₁+1+x<N₁ then f₁ (N₁+1+x) else if N₁+1+x=N₁ then f₀ else
   f₂ (N₁+1+x-(N₁+1)))
   (cut (if N₁+1+x<=N₁ then a₁ (N₁+1+x) else a₂ (N₁+1+x-(N₁+1)))
    (if N₁+1+x+1<=N₁ then a₁ (N₁+1+x+1) else a₂ (N₁+1+x+1-(N₁+1))) F)))^2:=by
  intro x _
  rw[if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
   show N₁+1+x-(N₁+1)=x by omega,show N₁+1+x+1-(N₁+1)=x+1 by omega]
 rw[aE rfl c,aE rfl b]
 have d:=aB (w*n1 (pair (if N₁<N₁ then f₁ N₁ else if N₁=N₁ then f₀ else f₂ (N₁-(N₁+1)))
  (cut (if N₁<=N₁ then a₁ N₁ else a₂ (N₁-(N₁+1)))
   (if N₁+1<=N₁ then a₁ (N₁+1) else a₂ (N₁+1-(N₁+1))) F)))
 linarith
lemma Dg {n N₁ N₂:ℕ}{G₁ G₂:ℕ->ℕ->Grp}{a₁ a₂:ℕ->ℕ}
 (e:gN A sg Psi n N₁ G₁ a₁) (d:gN A sg Psi n N₂ G₂ a₂) (a b c:ℕ) (l:a<=b)
 (h:b<=c) (F:Vec):∃N G x,gN A sg Psi n N G x /\
  cE n N₁ G₁ a₁ (cut a b F)^2+cE n N₂ G₂ a₂ (cut b c F)^2 <=
   cE n N G x (cut a c F)^2:=by
 rcases Nat.eq_zero_or_pos N₁ with f | f
 ·refine⟨N₂,G₂,lO b c a₂,⟨t4 b c d.1,d.2⟩,?_⟩
  have e1:cE n N₁ G₁ a₁ (cut a b F)=0:=by rw[f];simp[cE]
  have e2:lO a c (lO b c a₂)=lO b c a₂:=by
   funext k;unfold lO;omega
  rw[e1,lB,lB,e2]
  simp
 ·refine⟨N₁+1+N₂,λk=>if k<N₁ then G₁ k else if k=N₁ then G₁ 0 else G₂ (k-(N₁+1)),
   λk=>if k<=N₁ then lO a b a₁ k else lO b c a₂ (k-(N₁+1)),⟨?_,?_⟩,?_⟩
  ·intro i j g
   have e1:=t4 a b e.1 g
   have e2:=t4 b c d.1 (show i-(N₁+1)<=j-(N₁+1) by omega)
   dsimp only
   split_ifs with c1 c2 c2
   ·exact e1
   ·unfold lO;omega
   ·omega
   ·exact e2
  ·intro k hk
   dsimp only
   split_ifs with c1 c2
   ·exact e.2 k c1
   ·exact e.2 0 f
   ·exact d.2 _ (by omega)
  ·have e2:lO a c (λk=>if k<=N₁ then lO a b a₁ k else lO b c a₂ (k-(N₁+1))) =
    λk=>if k<=N₁ then lO a b a₁ k else lO b c a₂ (k-(N₁+1)):=by
    funext k
    unfold lO
    dsimp only
    split_ifs<;>omega
   rw[lB,lB,lB,e2]
   simp only[nX,apply_ite (m4f n)]
   exact Cq (ww n) N₁ N₂ (λk=>m4f n (G₁ k)) (λk=>m4f n (G₂ k)) (m4f n (G₁ 0)) _ _ F
lemma Ck (h:bQ A sg Psi)(F:Vec)(a b c:ℕ)(f:a<=b)(e:b<=c)(n:ℕ):
 Psi (cut a b F) (2*n+1)^2+Psi (cut b c F) (2*n+1)^2<=Psi (cut a c F) (2*n+1)^2:=by
 have q:=dR n
 have l1:=rB h (cut a b F) n
 have l2':=rB h (cut b c F) n
 have l3:=rB h (cut a c F) n
 have o:=Cl F a b c f e
 have p1:=c8 (cut a b F)
 have p2:=c8 (cut b c F)
 have p3:=c8 (cut a c F)
 obtain⟨C1,v⟩:∃C,C=Psi (cut a b F) (2*n+1)-ww n*l2 (cut a b F):=⟨_,rfl⟩
 obtain⟨C2,u⟩:∃C,C=Psi (cut b c F) (2*n+1)-ww n*l2 (cut b c F):=⟨_,rfl⟩
 obtain⟨C3,t⟩:∃C,C=Psi (cut a c F) (2*n+1)-ww n*l2 (cut a c F):=⟨_,rfl⟩
 have key:∀N₁ G₁ a₁ N₂ G₂ a₂,gN A sg Psi n N₁ G₁ a₁->gN A sg Psi n N₂ G₂ a₂ ->
  cE n N₁ G₁ a₁ (cut a b F)^2+cE n N₂ G₂ a₂ (cut b c F)^2<=C3^2:=by
  intro N₁ G₁ a₁ N₂ G₂ a₂ g d
  obtain⟨N,G,x,hx,m⟩:=Dg g d a b c f e F
  refine m.trans (aI (t5 _ _ _ _ _) ?_ 2)
  have:=h.lower (cut a c F) n N G x hx
  linarith
 have key1:∀N₂ G₂ a₂,gN A sg Psi n N₂ G₂ a₂ ->
  C1^2+cE n N₂ G₂ a₂ (cut b c F)^2<=C3^2:=by
  intro N₂ G₂ a₂ d
  have s:=key 0 (λ_ _=>0) (λ_=>0) N₂ G₂ a₂
   ⟨qH,λk hk=>absurd hk (iP k)⟩ d
  have l:0<=C3^2-cE n N₂ G₂ a₂ (cut b c F)^2:=by
   nlinarith[aB (cE n 0 (λ_ _=>0) (λ_=>0) (cut a b F))]
  have r:=h.upper (cut a b F) n (√(C3^2-cE n N₂ G₂ a₂ (cut b c F)^2))
   (λN G x hx=>b8 (by have:=key N G x N₂ G₂ a₂ hx d;linarith))
   (aQ _)
  have j:C1<=√(C3^2-cE n N₂ G₂ a₂ (cut b c F)^2):=by linarith
  have i:=aI (by linarith) j 2
  rw[a9 l]at i
  linarith
 have key2:C1^2+C2^2<=C3^2:=by
  have s:=key1 0 (λ_ _=>0) (λ_=>0)
   ⟨qH,λk hk=>absurd hk (iP k)⟩
  have l:0<=C3^2-C1^2:=by
   nlinarith[aB (cE n 0 (λ_ _=>0) (λ_=>0) (cut b c F))]
  have r:=h.upper (cut b c F) n (√(C3^2-C1^2))
   (λN G x hx=>b8 (by have:=key1 N G x hx;linarith))
   (aQ _)
  have j:C2<=√(C3^2-C1^2):=by linarith
  have i:=aI (by linarith) j 2
  rw[a9 l]at i
  linarith
 have q1:Psi (cut a b F) (2*n+1)=ww n*l2 (cut a b F)+C1:=by linarith
 have q2:Psi (cut b c F) (2*n+1)=ww n*l2 (cut b c F)+C2:=by linarith
 have q3:Psi (cut a c F) (2*n+1)=ww n*l2 (cut a c F)+C3:=by linarith
 have c1:0<=C1:=by linarith
 have c2:0<=C2:=by linarith
 have c3:0<=C3:=by linarith
 rw[q1,q2,q3]
 generalize l2 (cut a b F)=u1 at *
 generalize l2 (cut b c F)=u2 at *
 generalize l2 (cut a c F)=u3 at *
 have p:u1*C1+u2*C2<=u3*C3:=by
  refine aU ?_ (aD p3 c3) |>.2
  have e1:(u1*C1+u2*C2)^2<=(u1^2+u2^2)*(C1^2+C2^2):=by
   nlinarith[aB (u1*C2-u2*C1)]
  have e2:(u1^2+u2^2)*(C1^2+C2^2)<=u3^2*C3^2:=
   cB o key2 (by positivity) (by positivity)
  rw[bK]
  exact e1.trans e2
 have t1:=aA o (aB (ww n))
 have t2:=aA p q.le
 nlinarith
lemma Ff (h:bQ A sg Psi)(F:Vec)(a b c:ℕ)(e:a<=b)(d:b<=c)(g:ℕ):
 Psi (cut a b F) g^2+Psi (cut b c F) g^2<=Psi (cut a c F) g^2:=by
 obtain⟨i,rfl | rfl⟩:=g.even_or_odd'
 ·rw[h.even,h.even,h.even,a8,a8,a8]
  by_cases j:a<=i/\i<b
  ·rw[if_pos j,if_neg (by omega),if_pos (by omega),dX];simp
  ·rw[if_neg j]
   by_cases f:b<=i/\i<c
   ·rw[if_pos f,if_pos (by omega),dX];simp
   ·rw[if_neg f,dX]
    nlinarith[aB (n2 (if a<=i/\i<c then F i else 0))]
 ·exact Ck h F a b c e d i
theorem x8 (h:bQ A sg Psi)(F:Vec)(a:ℕ->ℕ)(N g:ℕ)(b:Monotone a):
 ∑k∈range N,Psi (cut (a k) (a (k+1)) F) g^2<=Psi F g^2:=by
 have c:∀N,∑k∈range N,Psi (cut (a k) (a (k+1)) F) g^2<=Psi (cut (a 0) (a N) F) g^2:=by
  intro N
  induction N with
  | zero=>simp only[Finset.range_zero,lX];exact aB _
  | succ N ih=>
   rw[iR]
   have:=Ff h F (a 0) (a N) (a (N+1)) (b (dS _)) (b (kU _)) g
   linarith
 exact (c N).trans (aI (h.nonneg _ _) (uY h _ _ F g) 2)
lemma vY (_h:bQ A sg Psi)(F:Vec):Wn Psi F^2=∑' g,Psi F g^2:=by
 exact a9 (uD λ_=>aB _)
lemma dU (F:Vec):0<=Wn Psi F:=aQ _
lemma Bs (h:bQ A sg Psi)(F:Vec)(g:ℕ):Psi F g<=m4U F g:=by
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·rw[h.even,s0]
 ·rw[u6];exact h.bound F n
lemma Dh (h:bQ A sg Psi)(a:aT)(r:ℝ)(F:Vec)(d:∀t,‖a t‖<=r):
 Wn Psi (F.mapRange (λb=>a*b) (mul_zero a))<=r*Wn Psi F:=by
 have c:0<=r:=(aH _).trans (d 0)
 refine aU ?_ (aD c (dU F)) |>.2
 rw[bK,vY h,vY h,<-iT]
 refine lE (λg=>?_) (cH h _) ((cH h F).mul_left _)
 rw[<-bK]
 exact aI (h.nonneg _ _) (BK h a r F g d) 2
theorem eC
 (h:bQ A sg Psi):IsW (Wn Psi):=by
 refine⟨?_,?_,?_,?_,?_,?_⟩
 ·intro F G
  refine b7.2 ⟨bZ (dU F) (dU G),?_⟩
  refine Real.tsum_le_of_sum_le (λg=>aB _) λs=>?_
  have b:=u5 s (Psi F) (Psi G) (Psi (F+G)) (λg _=>h.nonneg _ _) (λg _=>sR h F G g)
  have d:∀H:Vec,√(∑i∈s,Psi H i^2)<=Wn Psi H:=λH=>
   dO ((cH h H).sum_le_tsum s λ_ _=>aB _)
  have l:=b.trans (bC (d F) (d G))
  exact (sA (bZ (dU F) (dU G))).1 l
 ·intro c F
  unfold Wn
  simp only[oE h,bK]
  rw[iT,gT (aB _),cX (aH _)]
 ·intro a r F e
  exact Dh h a r F e
 ·intro F
  refine aU ?_ (dU F) |>.2
  rw[vY h,jQ F _ (fK _)]
  have b:=(cH h F).sum_le_tsum (F.support.map ⟨λi=>2*i,λx y f=>by
   simpa using f⟩) (λ_ _=>aB _)
  rw[Finset.sum_map]at b
  have d:∑i∈F.support,Psi F (2*i)^2<=∑' g,Psi F g^2:=b
  simpa only[h.even] using d
 ·intro F
  have j:=lQ F
  refine b7.2 ⟨aD (by norm_num) j,?_⟩
  have b:=lE (λg=>aI (h.nonneg F g) (Bs h F g) 2)
   (cH h F) (sG F).summable
  rw[(sG F).tsum_eq]at b
  have d:=z5 F
  change _<=(2*m4S F)^2
  linarith
 ·intro F a N e
  simp only[vY h]
  rw[<-j3 λk _=>cH h _]
  exact lE (λg=>x8 h F a N g e) (o7 λk _=>cH h _)
   (cH h F)
theorem zE: ∃sg:ℕ×List Grp->ℕ,c7 sg:=by
 classical
 obtain⟨e,he⟩:=exists_injective_nat (ℕ×List Grp)
 let bd:ℕ×List Grp->ℕ:=λp=>
  dd p.1+(p.2.map λG=>lab G+∑i∈eV G,i).sum
 refine⟨λp=>2*Nat.pair (e p) (bd p)+1,?_,?_,?_⟩
 ·intro p q a
  have b:Nat.pair (e p) (bd p)=Nat.pair (e q) (bd q):=by
   have:2*Nat.pair (e p) (bd p)+1=2*Nat.pair (e q) (bd q)+1:=a
   omega
  exact he (Nat.pair_eq_pair.1 b).1
 ·intro p
  exact⟨_,rfl⟩
 ·intro p
  have h:bd p<=Nat.pair (e p) (bd p):=Nat.right_le_pair _ _
  refine⟨?_,λG hG=>?_⟩
  ·have:dd p.1<=bd p:=oM _ _
   change dd p.1<2*Nat.pair (e p) (bd p)+1
   omega
  ·have b:lab G+∑i∈eV G,i<=(p.2.map λG=>lab G+∑i∈eV G,i).sum:=
    List.single_le_sum (λ_ _=>dS _) _ (List.mem_map_of_mem hG)
   have g:(p.2.map λG=>lab G+∑i∈eV G,i).sum<=bd p:=uA _ _
   refine⟨?_,λi c=>?_⟩
   ·change lab G<2*Nat.pair (e p) (bd p)+1
    omega
   ·have d:i<=∑i∈eV G,i:=fP (f:=λi=>i) (λ_ _=>dS _) c
    change i<2*Nat.pair (e p) (bd p)+1
    omega
def m4P (A:ℕ->Set (ℕ->ℝ)) (sg:ℕ×List Grp->ℕ) (V:Vec->ℕ->ℝ):Prop:=
 (∀F g,0<=V F g)/\(∀F i,n2 (F i)<=V F (2*i)) /\
 ∀F n N G a,gN A sg V n N G a->ww n*l2 F+cE n N G a F<=V F (2*n+1)
lemma xX {V V':Vec->ℕ->ℝ}(hV:∀F g,V F g<=V' F g){n N:ℕ}{G:ℕ->ℕ->Grp}{a:ℕ->ℕ}
 (h:gN A sg V n N G a):gN A sg V' n N G a:=
 ⟨h.1,λk hk=>⟨(h.2 k hk).1,λj b=>
  ⟨((h.2 k hk).2 j b).1,((h.2 k hk).2 j b).2.1,λg c F=>
   (((h.2 k hk).2 j b).2.2 g c F).trans (hV F g)⟩⟩⟩
lemma y3 (i:ℕ)(x:aT):m4S (single i x)=n2 x:=by
 unfold m4S
 rw[bV (qB (a:=i) (b:=x))]
 ·simp
 ·intro j _ c
  rw[aL.1 c,dX]
lemma Co (G:Grp)(a:∑g∈G.2.1.support,co G g^2<=1)
 (hG:∀g∈G.2.1.support,Dom m4U g (bv G g)) (i:ℕ) (x:aT) :
 n1 (pair (bE G) (single i x))<=2*n2 x:=by
 refine (AQ m4U G hG _).trans ?_
 refine (bB _ _ _).trans ?_
 have e1:√(∑g∈G.2.1.support,|co G g|^2)<=1:=by
  refine tM.2 ?_
  simpa only[sq_abs] using a
 have e2:√(∑g∈G.2.1.support,m4U (single i x) g^2)<=2*n2 x:=by
  refine b7.2 ⟨aD (by norm_num) (cV x),?_⟩
  refine (sum_le_hasSum _ (λ_ _=>aB _) (sG _)).trans ((z5 _).trans ?_)
  rw[y3]
  exact e9 (by ring)
 calc
  _<=1*(2*n2 x):=cB e1 e2 (aQ _) cK
  _=_:=bS _
lemma pG (G:Grp)(i:ℕ)(a:i∉eV G):bE G i=0:=by
 unfold bE
 rw[aR]
 refine bU λg b=>?_
 have d:i∉(G.2.2 g).support:=λh=>a (gA.2 ⟨g,b,h⟩)
 have c:bv G g i=rz (G.2.2 g i):=rfl
 rw[aJ,c,aL.1 d]
 exact cQ _
lemma jK (f:Vec)(i:ℕ)(x:aT):pair f (single i x)=f i*x:=by
 classical
 rw[lP f _ (insert i f.support) (Finset.subset_insert _ _),
  dJ i (uT _ _)]
 ·simp
 ·intro j _ a
  rw[nO a,mul_zero]
lemma xQ (D:ℕ)(G:ℕ->Grp)
 (n:∀i j,i<j->j<D->∀a∈eV (G i),∀b∈eV (G j),a<b)
 (hG:∀j<D,(∑g∈(G j).2.1.support,co (G j) g^2<=1) /\
  ∀g∈(G j).2.1.support,Dom m4U g (bv (G j) g)) (i:ℕ) (x:aT) :
 n1 (pair (∑j∈range D,bE (G j)) (single i x))<=2*n2 x:=by
 by_cases h:∃j<D,i∈eV (G j)
 ·obtain⟨j,d,e⟩:=h
  have l:(∑j∈range D,bE (G j)) i=bE (G j) i:=by
   rw[aR]
   refine dJ j (aS.2 d) λk hk m=>?_
   refine pG _ _ λc=>?_
   rcases e6 m with f | f
   ·exact lt_irrefl _ (n k j f d i c i e)
   ·exact lt_irrefl _ (n j k f (aS.1 hk) i e i c)
  rw[jK,l,<-jK]
  exact Co (G j) (hG j d).1 (hG j d).2 i x
 ·have l:(∑j∈range D,bE (G j)) i=0:=by
   rw[aR]
   exact bU λk hk=>pG _ _ λc=>h ⟨k,aS.1 hk,c⟩
  rw[jK,l,zero_mul,nD]
  exact aD (by norm_num) (cV x)
lemma yZ (f:Vec)(a:∀i x,n1 (pair f (single i x))<=2*n2 x)(F:Vec):
 n1 (pair f F)<=2*m4S F:=by
 have b:F=∑i∈F.support,single i (F i):=(rK F).symm
 calc
  n1 (pair f F)=n1 (∑i∈F.support,pair f (single i (F i))):=by
   rw[<-kX,<-b]
  _<=∑i∈F.support,n1 (pair f (single i (F i))):=d9 _ _
  _<=∑i∈F.support,2*n2 (F i):=aK λi _=>a i _
  _=2*m4S F:=by rw[<-aV];rfl
lemma xL (F:Vec)(a b:ℕ):m4S (cut a b F)=∑i∈F.support,n2 (cut a b F i):=by
 unfold m4S
 refine bV (nW a b F) λi _ c=>?_
 rw[aL.1 c,dX]
lemma Bt (F:Vec)(a:ℕ->ℕ)(b:Monotone a)(N:ℕ):
 ∑k∈range N,m4S (cut (a k) (a (k+1)) F)<=m4S (cut (a 0) (a N) F):=by
 induction N with
 | zero=>simp only[Finset.range_zero,lX];exact lQ _
 | succ N ih=>
  rw[iR]
  refine (add_le_add_left ih _).trans ?_
  rw[xL,xL,xL,<-aP]
  refine aK λi _=>?_
  have d:=b (dS N)
  have c:a N<=a (N+1):=b (kU N)
  simp only[a8]
  by_cases c1:a 0<=i/\i<a N
  ·rw[if_pos c1,if_neg (by omega),if_pos (by omega),dX,d2]
  ·rw[if_neg c1,dX,dM]
   by_cases c2:a N<=i/\i<a (N+1)
   ·rw[if_pos c2,if_pos (by omega)]
   ·rw[if_neg c2,dX];exact cV _
lemma Cs (F:Vec)(a b:ℕ):m4S (cut a b F)<=m4S F:=by
 rw[xL]
 refine aK λi _=>?_
 rw[a8]
 split_ifs
 ·exact le_rfl
 ·rw[dX];exact cV _
lemma FN (w:ℝ)(b:0<=w)(N:ℕ)(f:ℕ->Vec)(a:ℕ->ℕ)(d:Monotone a)(F:Vec)
 (c:∀k<N,∀i x,n1 (pair (f k) (single i x))<=2*n2 x) :
 m4V w N f a F<=w*(2*m4S F):=by
 have e:=lQ F
 refine b7.2 ⟨by positivity,?_⟩
 calc
  ∑k∈range N,(w*n1 (pair (f k) (cut (a k) (a (k+1)) F)))^2
   <= ∑k∈range N,(w*(2*m4S (cut (a k) (a (k+1)) F)))^2:=by
    refine aK λk hk=>?_
    refine aI (aD b (cW _)) ?_ 2
    exact aA (yZ _ (c k (aS.1 hk)) _) b
  _<=(∑k∈range N,w*(2*m4S (cut (a k) (a (k+1)) F)))^2:=
   jH λk _=>
    aD b (aD (by norm_num) (lQ _))
  _<=(w*(2*m4S F))^2:=by
   refine aI (bM λk _=>
    aD b (aD (by norm_num) (lQ _))) ?_ 2
   rw[<-aV,<-aV]
   exact aA (aA
    ((Bt F a d N).trans (Cs F _ _)) (by norm_num)) b
lemma yC (A:ℕ->Set (ℕ->ℝ))(sg:ℕ×List Grp->ℕ):m4P A sg m4U:=by
 refine⟨Cr,λF i=>(s0 F i).ge,?_⟩
 intro F n N G a h
 have b:=dR n
 have f:cE n N G a F<=ww n*(2*m4S F):=by
  rw[nX]
  refine FN _ b.le N _ a h.1 F λk hk i x=>?_
  exact xQ (dd n) (G k) (h.2 k hk).1.2.2.2
   (λj c=>⟨((h.2 k hk).2 j c).1,((h.2 k hk).2 j c).2.2⟩) i x
 have e:ww n*l2 F<=ww n*m4S F:=aA (wX F) b.le
 have d:0<=ww n*m4S F:=aD b.le (lQ F)
 rw[u6]
 linarith
def i8 (A:ℕ->Set (ℕ->ℝ)) (sg:ℕ×List Grp->ℕ) (F:Vec) (g:ℕ):ℝ:=
 sInf {y:ℝ | ∃V,m4P A sg V/\y=V F g}
lemma vZ {V:Vec->ℕ->ℝ}(hV:m4P A sg V)(F:Vec)(g:ℕ):i8 A sg F g<=V F g:=by
 refine tK ⟨0,?_⟩ ⟨V,hV,rfl⟩
 rintro y ⟨V',a,rfl⟩
 exact a.1 F g
lemma wW (F:Vec)(g:ℕ)(y:ℝ)(a:∀V,m4P A sg V->y<=V F g):y<=i8 A sg F g:=by
 refine le_csInf ⟨_,m4U,yC A sg,rfl⟩ ?_
 rintro z ⟨V,hV,rfl⟩
 exact a V hV
lemma z6: m4P A sg (i8 A sg):=by
 refine⟨λF g=>wW F g 0 λV hV=>hV.1 F g,λF i=>wW F _ _ λV hV=>hV.2.1 F i,?_⟩
 intro F n N G a h
 exact wW F _ _ λV hV=>hV.2.2 F n N G a (xX (vZ hV) h)
lemma Bu (F:Vec)(n:ℕ)(B:ℝ)
 (hB:∀N G a,gN A sg (i8 A sg) n N G a->cE n N G a F<=B) (hB0:0<=B) :
 i8 A sg F (2*n+1)<=ww n*l2 F+B:=by
 classical
 have d:=z6 (A:=A) (sg:=sg)
 let V:Vec->ℕ->ℝ:=λF' g=>if F'=F/\g=2*n+1 then min (i8 A sg F' g) (ww n*l2 F+B)
  else i8 A sg F' g
 have e:∀F' g,V F' g<=i8 A sg F' g:=by
  intro F' g
  change (if F'=F/\g=2*n+1 then min (i8 A sg F' g) (ww n*l2 F+B) else i8 A sg F' g)<=_
  split_ifs
  ·exact dE _ _
  ·exact le_rfl
 have hV:m4P A sg V:=by
  refine⟨λF' g=>?_,λF' i=>?_,λF' n' N G a h=>?_⟩
  ·change 0<=(if F'=F/\g=2*n+1 then min (i8 A sg F' g) (ww n*l2 F+B) else i8 A sg F' g)
   split_ifs
   ·exact le_min (d.1 _ _) (bZ (aD (dR n).le (c8 F)) hB0)
   ·exact d.1 _ _
  ·change _<=(if F'=F/\2*i=2*n+1 then min (i8 A sg F' (2*i)) (ww n*l2 F+B)
    else i8 A sg F' (2*i))
   rw[if_neg (by omega)]
   exact d.2.1 _ _
  ·have h':=xX e h
   have b:=d.2.2 F' n' N G a h'
   change _<=(if F'=F/\2*n'+1=2*n+1 then min (i8 A sg F' (2*n'+1)) (ww n*l2 F+B)
    else i8 A sg F' (2*n'+1))
   by_cases c:F'=F/\2*n'+1=2*n+1
   ·rw[if_pos c]
    refine le_min b ?_
    obtain⟨c1,c2⟩:=c
    obtain rfl:n'=n:=by omega
    subst c1
    have:=hB N G a h'
    linarith
   ·rw[if_neg c];exact b
 have b:=vZ hV F (2*n+1)
 change _<=(if F=F/\2*n+1=2*n+1 then min (i8 A sg F (2*n+1)) (ww n*l2 F+B)
  else i8 A sg F (2*n+1)) at b
 rw[if_pos ⟨rfl,rfl⟩]at b
 exact b.trans (cU _ _)
theorem CN (A:ℕ->Set (ℕ->ℝ))(sg:ℕ×List Grp->ℕ)(hsg:c7 sg):
 ∃Psi:Vec->ℕ->ℝ,bQ A sg Psi:=by
 have _:=hsg
 have a:=z6 (A:=A) (sg:=sg)
 refine⟨i8 A sg,a.1,λF i=>?_,a.2.2,Bu,λF n=>?_⟩
 ·refine dY ?_ (a.2.1 F i)
  rw[<-s0]
  exact vZ (yC A sg) F _
 ·have b:=vZ (yC A sg) F (2*n+1)
  rw[u6]at b
  exact b
end M4sec
theorem rW {u:ℕ->ℂ}{z:ℂ}{C:Set ℂ}(d:IsClosed C)
 (b:MapClusterPt z atTop u) (c:∀ᶠ N in atTop,u N∈C):z∈C:=by
 by_contra a
 have g:=(mapClusterPt_iff_frequently.1 b) Cᶜ (d.isOpen_compl.mem_nhds a)
 obtain⟨N,f,e⟩:=(g.and_eventually c).exists
 exact f e
theorem C9 {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E](P:ℕ->(E →L[ℂ] E))
 (o:∀a b,P a*P b=P (min a b)) (j:∀n,‖P n‖<=1)
 (h:∀x:E,Tendsto (λn=>P n x) atTop (nhds x))
 (i:Surjective (inclusionInDoubleDual ℂ E)) (f:StrongDual ℂ E) :
 Tendsto (λn=>‖f-f.comp (P n)‖) atTop (nhds 0):=by
 by_contra c
 rw[gK]at c
 push Not at c
 obtain⟨ε,Y,q⟩:=c
 have key:∀N:ℕ,∃y:E,‖y‖<=2/\(∀k≤N,P k y=0)/\ε/2<=‖f y‖:=by
  intro N
  obtain⟨n,Q,A⟩:=q N
  rw[dL,oQ]at A
  have C:∃x:E,‖x‖<=1/\ε/2<‖(f-f.comp (P n)) x‖:=by
   by_contra m
   push Not at m
   have h1:‖f-f.comp (P n)‖<=ε/2:=by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    exact m x hx.le
   linarith
  obtain⟨x,hx,B⟩:=C
  refine⟨x-P n x,?_,?_,?_⟩
  ·have Z:‖P n x‖<=1*‖x‖:=(P n).le_of_opNorm_le (j n) x
   calc
    ‖x-P n x‖<=‖x‖+‖P n x‖:=d6 _ _
    _<=2:=by linarith
  ·intro k hk
   have X:P k (P n x)=P k x:=by
    have H:=cD (λT:E →L[ℂ] E=>T x) (o k n)
    simp only[nV (hk.trans Q)]at H
    exact H
   rw[d4,X,jN]
  ·have W:f (x-P n x)=(f-f.comp (P n)) x:=by simp
   rw[W]
   exact B.le
 choose y v t s using key
 let Φ:ℕ->WeakDual ℂ (StrongDual ℂ E):=λN=>
  StrongDual.toWeakDual (inclusionInDoubleDual ℂ E (y N))
 have l:=p7 (𝕜:=ℂ) (E:=StrongDual ℂ E) 0 2
 have p:∀N,Φ N∈WeakDual.toStrongDual ⁻¹' Metric.closedBall (0:StrongDual ℂ (StrongDual ℂ E)) 2:=by
  intro N
  have V:‖inclusionInDoubleDual ℂ E (y N)‖<=2:=
   (NormedSpace.double_dual_bound ℂ E (y N)).trans (v N)
  exact (dL (inclusionInDoubleDual ℂ E (y N))).le.trans V
 obtain⟨φ,-,r⟩:=l.exists_mapClusterPt (f:=atTop) (u:=Φ)
  (Filter.le_principal_iff.2 (Filter.mem_map.2 (aX p)))
 obtain⟨x,hx⟩:=i (WeakDual.toStrongDual φ)
 have d:∀g:StrongDual ℂ E,MapClusterPt (g x) atTop (λN=>g (y N)):=by
  intro g
  have U:Continuous (λψ:WeakDual ℂ (StrongDual ℂ E)=>ψ g):=m4 g
  have G:=r.continuousAt_comp U.continuousAt
  have S:φ g=g x:=by
   have:=cD (λT:StrongDual ℂ (StrongDual ℂ E)=>T g) hx
   simpa using this.symm
  rw[S]at G
  exact G
 have F:∀k,P k x=0:=by
  intro k
  rw[SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R:=ℂ)]
  intro g
  have O:=d (g.comp (P k))
  have M:∀ᶠ N in atTop,(g.comp (P k)) (y N)∈({0}:Set ℂ):=by
   filter_upwards [i4 k] with N q
   simp[t N k q]
  have e:=rW isClosed_singleton O M
  simpa using e
 have w:x=0:=by
  have e:=h x
  simp only[F]at e
  exact (d8 e cN)
 have K:=d f
 have D:IsClosed {z:ℂ | ε/2<=‖z‖}:=isClosed_le dN continuous_norm
 have J:f x∈{z:ℂ | ε/2<=‖z‖}:=
  rW D K (aX s)
 have I:ε/2<=‖f x‖:=J
 rw[w,eR,iE]at I
 linarith
theorem EH {E:Type}[NormedAddCommGroup E][NormedSpace ℂ E](P:ℕ->(E →L[ℂ] E))
 (c:∀n,FiniteDimensional ℂ (LinearMap.range (P n:E →ₗ[ℂ] E)))
 (a:∀f:StrongDual ℂ E,Tendsto (λn=>‖f-f.comp (P n)‖) atTop (nhds 0)) :
 TopologicalSpace.SeparableSpace (StrongDual ℂ E):=by
 let R:ℕ->Submodule ℂ E:=λn=>LinearMap.range (P n:E →ₗ[ℂ] E)
 let T:∀n,StrongDual ℂ (R n) →L[ℂ] StrongDual ℂ E:=λn=>
  (ContinuousLinearMap.compL ℂ E (R n) ℂ).flip (P n).rangeRestrict
 have e:∀n,TopologicalSpace.IsSeparable (Set.range (T n)):=by
  intro n
  have:=c n
  have:FiniteDimensional ℂ (StrongDual ℂ (R n)):=inferInstance
  have d:=FiniteDimensional.proper ℂ (StrongDual ℂ (R n))
  have:TopologicalSpace.SeparableSpace (StrongDual ℂ (R n)):=inferInstance
  exact TopologicalSpace.isSeparable_range (T n).continuous
 have g:=(TopologicalSpace.IsSeparable.iUnion e).closure
 rw[<-mN]
 refine g.mono ?_
 intro f _
 have b:Tendsto (λn=>f.comp (P n)) atTop (nhds f):=by
  rw[fZ]
  refine (a f).congr λn=>fH _ _
 refine uI b (aX λn=>?_)
 refine jL.2 ⟨n,f.comp (R n).subtypeL,?_⟩
 ext x
 rfl
theorem gQ (a b:ℕ)(x:ℕ →₀ ℂ)(i:ℕ):
 d0 a b x i=if a<=i/\i<b then x i else 0:=by
 simp[d0,cY]
def oG (a b:ℕ):(ℕ →₀ ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) where
 toFun:=d0 a b
 map_add' x y:=by ext i;simp only[gQ,bJ];split_ifs<;>simp
 map_smul' c x:=by
  ext i;simp only[gQ,aJ,lU];split_ifs<;>simp
theorem AL (n:ℕ):FiniteDimensional ℂ (LinearMap.range (oG 0 n)):=by
 have c:LinearMap.range (oG 0 n)<=Submodule.span ℂ
  ((range n).image (λi=>single i (1:ℂ)):Set (ℕ →₀ ℂ)):=by
  rintro _ ⟨x,rfl⟩
  have b:oG 0 n x=∑i∈range n,x i•single i (1:ℂ):=by
   ext i
   simp[oG,gQ,aR,Finsupp.single_apply]
  rw[b]
  refine r6 _ λi a=>kI _ _ (oZ ?_)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ a)
 have:=FiniteDimensional.span_finset ℂ ((range n).image (λi=>single i (1:ℂ)))
 exact jG c
theorem Bp {nn:(ℕ →₀ ℂ)->ℝ}{E:Type}[NormedAddCommGroup E][NormedSpace ℂ E]
 (j:(ℕ →₀ ℂ) →ₗ[ℂ] E) (P:ℕ->(E →L[ℂ] E))
 (norm_j:∀x,‖j x‖=nn x) (dense_j:DenseRange j) (inj_j:Injective j)
 (P_j:∀n x,P n (j x)=j (d0 0 n x))
 (s:∀a b,a<=b->∀x,‖j (d0 a b x)‖<=‖j x‖)
 (o:Surjective (inclusionInDoubleDual ℂ E)) :
 lV nn E j P:=by
 have k:∀a b,P a*P b=P (min a b):=by
  intro a b
  ext y
  refine dense_j.induction_on y (isClosed_eq (P a*P b).continuous (P (min a b)).continuous) ?_
  intro x
  change P a (P b (j x))=_
  rw[P_j,P_j,P_j]
  congr 1
  ext i
  simp only[gQ]
  split_ifs<;>first | rfl | (exfalso;omega)
 have l:∀a b,a<=b->‖P b-P a‖<=1:=by
  intro a b w
  refine bT _ cK λy=>?_
  rw[bS]
  refine dense_j.induction_on y (isClosed_le (P b-P a).continuous.norm continuous_norm) ?_
  intro x
  have g:(P b-P a) (j x)=j (d0 a b x):=by
   change P b (j x)-P a (j x)=_
   rw[P_j,P_j,<-d4]
   congr 1
   ext i
   simp only[gQ,i6]
   split_ifs<;>first | (exfalso;omega) | simp
  rw[g]
  exact s a b w x
 have A:P 0=0:=by
  ext y
  refine dense_j.induction_on y (isClosed_eq (P 0).continuous dN) ?_
  intro x
  rw[P_j]
  have:d0 0 0 x=0:=by ext i;simp[gQ]
  simp[this]
 have d:∀n,‖P n‖<=1:=by
  intro n
  have:=l 0 n (dS n)
  rwa [A,mP]at this
 let R:ℕ->Submodule ℂ E:=λn=>(LinearMap.range (oG 0 n)).map j
 have f:∀n,FiniteDimensional ℂ (R n):=by
  intro n
  have:=AL n
  exact inferInstanceAs (FiniteDimensional ℂ ((LinearMap.range (oG 0 n)).map j))
 have r:∀n y,P n y∈R n:=by
  intro n y
  have:=f n
  have v:IsClosed (R n:Set E):=Submodule.closed_of_finiteDimensional _
  refine dense_j.induction_on (p:=λy=>P n y∈R n) y (v.preimage (P n).continuous) ?_
  intro x
  rw[P_j]
  exact⟨d0 0 n x,⟨x,rfl⟩,rfl⟩
 have m:∀n,FiniteDimensional ℂ (LinearMap.range (P n:E →ₗ[ℂ] E)):=by
  intro n
  have:=f n
  refine jG (S₂:=R n) ?_
  rintro _ ⟨y,rfl⟩
  exact r n y
 have c:∀x:E,Tendsto (λn=>P n x) atTop (nhds x):=by
  intro x
  rw[gK]
  intro ε t
  obtain⟨z,B⟩:=dense_j.exists_dist_lt x (half_pos t)
  obtain⟨N,C⟩:=z.support.exists_nat_subset_range
  refine⟨N,λn D=>?_⟩
  have g:P n (j z)=j z:=by
   rw[P_j]
   congr 1
   ext i
   rw[gQ]
   split_ifs with h
   ·rfl
   ·by_contra u
    have:i∈z.support:=aM.2 (o1 u)
    have:=aS.1 (C this)
    exact h ⟨dS _,by omega⟩
  have q:P n x-x=P n (x-j z)-(x-j z):=by rw[d4,g];abel
  have G:‖P n (x-j z)‖<=1*‖x-j z‖:=(P n).le_of_opNorm_le (d n) _
  rw[bX]at B ⊢
  rw[q]
  calc
   _<=‖P n (x-j z)‖+‖x-j z‖:=d6 _ _
   _<ε:=by linarith
 have e:=C9 P k d c o
 refine⟨norm_j,dense_j,P_j,?_,k,d,l,m,c,e,?_,EH P m e,?_⟩
 ·intro n y
  obtain⟨_,⟨x,rfl⟩,hx⟩:=r n y
  exact⟨x,hx.symm⟩
 ·have g:TopologicalSpace.IsSeparable (Set.range (λi:ℕ=>j (single i (1:ℂ)))):=
   (Set.countable_range _).isSeparable
  have q:=(g.span (R:=ℂ)).closure
  rw[<-mN,<-dense_j.closure_range]
  refine q.mono (closure_mono ?_)
  rintro _ ⟨x,rfl⟩
  rw[<-rK x,Finsupp.sum,eI]
  refine r6 _ λi _=>?_
  have:single i (x i)=x i•single i (1:ℂ):=by simp
  rw[this,aY]
  exact kI _ _ (oZ ⟨i,rfl⟩)
 ·intro F
  have g:FiniteDimensional ℂ (ℕ →₀ ℂ):=pU j inj_j
  have q:=Module.Finite.finite_basis (Finsupp.basisSingleOne (R:=ℂ) (ι:=ℕ))
  exact not_finite ℕ
abbrev Cj:Type:=Lp ℂ 2 (haarAddCircle (T:=(1:ℝ)))
abbrev Fe:Type:=lp (λ_:ℕ=>Cj) 2
def sY:aT →L[ℂ] Cj:=ContinuousMap.toLp 2 haarAddCircle ℂ
theorem t3 (a:aT):‖sY a‖=n2 a:=by
 have e:‖sY a‖^2=∫t,‖a t‖^2 ∂haarAddCircle:=by
  have b:inner ℂ (sY a) (sY a)=∫t,a t*(starRingEnd ℂ) (a t) ∂haarAddCircle:=
   ContinuousMap.inner_toLp haarAddCircle a a
  have d:∀t,a t*(starRingEnd ℂ) (a t)=((‖a t‖^2:ℝ):ℂ):=by
   intro t
   rw[Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only[d]at b
  rw[tU]at b
  have c:=cD Complex.re b
  rw[gP]at c
  rw[<-c]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) (sY a)).symm
 rw[n2,<-e,cX (aH _)]
theorem vV: n2 0=0:=by rw[<-t3,eR,iE]
theorem mU (a:aT):0<=n2 a:=aQ _
theorem Fd (F:Vec):Memℓp (λi=>sY (F i)) 2:=by
 apply memℓp_gen
 apply rN (s:=F.support)
 intro i a
 rw[aL.1 a]
 simp
def pF:Vec →ₗ[ℂ] Fe where
 toFun F:=⟨λi=>sY (F i),Fd F⟩
 map_add' F G:=by ext1;funext i;simp[bJ];rfl
 map_smul' c F:=by ext1;funext i;simp[aJ]
theorem xW (F:Vec)(i:ℕ):(pF F:∀_:ℕ,Cj) i=sY (F i):=rfl
theorem DW (F:Vec):l2 F^2=∑i∈F.support,n2 (F i)^2:=
 a9 (bM λ_ _=>aB _)
theorem fI (F:Vec):0<=l2 F:=aQ _
theorem pE (F:Vec):‖pF F‖=l2 F:=by
 have a:=lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (pF F)
 simp only[ENNReal.toReal_ofNat,Real.rpow_ofNat,xW,t3]at a
 rw[tsum_eq_sum (s:=F.support)]at a
 ·rw[l2,<-a,cX (aH _)]
 ·intro i b
  rw[aL.1 b,vV]
  norm_num
theorem kO (F:Vec)(i:ℕ):n2 (F i)<=l2 F:=by
 rw[<-pE,<-t3,<-xW]
 exact lp.norm_apply_le_norm (by norm_num) _ i
def xK (r:ℝ):(ℤ →₀ ℂ) →ₗ[ℂ] aT:=
 Finsupp.linearCombination ℂ (λk:ℤ=>((r^k:ℝ):ℂ)•fourier (T:=(1:ℝ)) k)
theorem n9 (r:ℝ)(p:ℤ →₀ ℂ):xK r p=bdr r p:=by
 simp[xK,bdr,gE,Finsupp.sum,e7]
def wT (r:ℝ):bL →ₗ[ℂ] Vec:=mapRange.linearMap (xK r)
theorem iF (r:ℝ)(F:bL):wT r F=bd r F:=by
 ext1 i
 simp[wT,bd,n9]
theorem iA (r:ℝ)(F:bL)(i:ℕ):bd r F i=bdr r (F i):=by simp[bd]
def u4:(ℤ →₀ ℂ) →ₗ[ℂ] ℂ:=Finsupp.linearCombination ℂ (λ_:ℤ=>(1:ℂ))
theorem lZ (p:ℤ →₀ ℂ):u4 p=ev1 p:=by
 simp[u4,ev1,gE,Finsupp.sum]
def vU:bL →ₗ[ℂ] (ℕ →₀ ℂ):=mapRange.linearMap u4
theorem eX (F:bL):vU F=proj F:=by
 ext i
 simp[vU,proj,lZ]
theorem iV (F:bL)(i:ℕ):proj F i=ev1 (F i):=by simp[proj]
theorem vX (r:ℝ)(e:0<r)(p:ℤ →₀ ℂ)(k:ℤ):‖p k‖*r^k<=n2 (bdr r p):=by
 have a:=orthonormal_fourier (T:=(1:ℝ))
 have c:sY (bdr r p) =
  ∑m∈p.support,(p m*((r^m:ℝ):ℂ))•fourierLp (T:=(1:ℝ)) 2 m:=by
  rw[bdr,eI]
  refine aE rfl λm _=>?_
  rw[aY]
  rfl
 have d:inner ℂ (fourierLp (T:=(1:ℝ)) 2 k) (sY (bdr r p))=p k*((r^k:ℝ):ℂ):=by
  by_cases hk:k∈p.support
  ·rw[c,a.inner_right_sum (λm=>p m*((r^m:ℝ):ℂ)) hk]
  ·rw[c,inner_sum,bU,aL.1 hk,zero_mul]
   intro m hm
   rw[inner_smul_right,a.2 (λh:k=m=>hk (by rw[h];exact hm)),mul_zero]
 have b:=mR (𝕜:=ℂ) (fourierLp (T:=(1:ℝ)) 2 k) (sY (bdr r p))
 rw[d,a.1 k,bS,t3,d1,aF,aG (by positivity)]at b
 exact b
theorem Bo: Summable (λk:ℤ=>((1:ℝ)/2)^k.natAbs):=by
 apply uP
 ·simpa using kL
 ·simpa using kL
def qI:ℝ:=∑' k:ℤ,((1:ℝ)/2)^k.natAbs
theorem Br: 0<=qI:=uD λ_=>by positivity
theorem C6 (p:ℤ →₀ ℂ):‖ev1 p‖<=qI*(n2 (bdr (1/2) p)+n2 (bdr 2 p)):=by
 have hk:∀k:ℤ,‖p k‖<=(1/2)^k.natAbs*(n2 (bdr (1/2) p)+n2 (bdr 2 p)):=by
  intro k
  have b:=vX (1/2) (by norm_num) p k
  have a:=vX 2 (by norm_num) p k
  have d:=mU (bdr (1/2) p)
  have c:=mU (bdr 2 p)
  have key:‖p k‖*2^k.natAbs<=n2 (bdr (1/2) p)+n2 (bdr 2 p):=by
   rcases Int.natAbs_eq k with h | h
   ·rw[h,sV]at a
    rw[<-h]at a
    linarith
   ·rw[h,zpow_neg,sV,oP,inv_pow,inv_inv]at b
    rw[<-h]at b
    rw[oP]
    linarith
  rw[mD,oP,<-div_eq_inv_mul,iB (by positivity)]
  exact key
 calc
  ‖ev1 p‖<=∑k∈p.support,‖p k‖:=uH _ _
  _<=∑k∈p.support,(1/2)^k.natAbs*(n2 (bdr (1/2) p)+n2 (bdr 2 p)):=
   aK λk _=>hk k
  _=(∑k∈p.support,((1:ℝ)/2)^k.natAbs)*(n2 (bdr (1/2) p)+n2 (bdr 2 p)):=by
   rw[f9]
  _<=_:=by
   refine aC ?_ (bZ (mU _) (mU _))
   exact Bo.sum_le_tsum _ λ_ _=>by positivity
def oA:bL →ₗ[ℂ] bL:=
 mapRange.linearMap (Finsupp.lmapDomain ℂ ℂ (λk:ℤ=>k+1))
theorem DX (p:ℤ →₀ ℂ):ev1 (Finsupp.lmapDomain ℂ ℂ (λk:ℤ=>k+1) p)=ev1 p:=by
 rw[<-lZ,<-lZ,u4,m7,
  nL]
 rfl
theorem wS (F:bL):proj (oA F)=proj F:=by
 ext i
 rw[iV,iV,<-DX (F i)]
 simp[oA]
theorem DY (r:ℝ)(a:r≠0)(p:ℤ →₀ ℂ):
 bdr r (Finsupp.lmapDomain ℂ ℂ (λk:ℤ=>k+1) p)=((r:ℂ)•fourier (T:=(1:ℝ)) 1)*bdr r p:=by
 rw[<-n9,<-n9,xK,m7,
  nL,gE,
  gE,Finsupp.sum,Finsupp.sum,aV]
 refine aE rfl λk _=>?_
 ext t
 simp only[Function.comp,bG,cC,uO,
  zpow_add_one₀ a,aO,cJ]
 ring
theorem zM (r:ℝ)(b:r≠0)(F:bL):
 bd r (oA F)=(bd r F).mapRange (λa=>((r:ℂ)•fourier (T:=(1:ℝ)) 1)*a) (mul_zero _):=by
 ext1 i
 rw[aN,iA,iA,<-DY r b]
 simp[oA]
theorem DZ (r:ℝ)(b:r≠0)(F:bL):
 bd r F=(bd r (oA F)).mapRange
  (λa=>(((r⁻¹:ℝ):ℂ)•fourier (T:=(1:ℝ)) (-1))*a) (mul_zero _):=by
 rw[zM r b]
 ext i t
 have d:fourier (T:=(1:ℝ)) (-1) t*fourier 1 t=1:=by
  rw[<-uO]
  simp
 have c:((r⁻¹:ℝ):ℂ)*(r:ℂ)=1:=by
  rw[<-cJ,cO b,iJ]
 simp only[aN,cC,bG,aO]
 calc
  bd r F i t=(((r⁻¹:ℝ):ℂ)*(r:ℂ))*(fourier (T:=(1:ℝ)) (-1) t*fourier 1 t)*bd r F i t:=by
   rw[d,c];ring
  _=_:=by ring
theorem lN (r:ℝ)(a:0<=r)(k:ℤ)(t:Cir):
 ‖((r:ℂ)•fourier (T:=(1:ℝ)) k) t‖=r:=by
 rw[bG,bY,aF,aG a,wG,
  uC,gZ]
theorem C5 (h a:aT)(r:ℝ)(b:0<=r)(c:∀t,‖h t‖=r):n2 (h*a)=r*n2 a:=by
 simp only[n2,cC,d1,c,bK]
 rw[integral_const_mul,gT (aB r),cX b]
theorem yA (F:Vec)(s:Finset ℕ)(a:F.support⊆s):l2 F=√(∑i∈s,n2 (F i)^2):=by
 rw[l2]
 congr 1
 refine bV a λi _ b=>?_
 rw[aL.1 b,vV]
 norm_num
theorem zL (F:bL):l2 (bd 2 (oA F))=2*l2 (bd 2 F):=by
 rw[zM 2 (by norm_num),yA _ _ eL,l2]
 simp only[aN]
 have a:∀i,n2 (((2:ℝ):ℂ)•fourier (T:=(1:ℝ)) 1*bd 2 F i)=2*n2 (bd 2 F i):=λi=>
  C5 _ _ 2 (by norm_num) (lN 2 (by norm_num) 1)
 simp only[a,bK]
 rw[<-aV,gT (by norm_num),cX (by norm_num)]
theorem AN {W:Vec->ℝ}(a:IsW W)(F:bL):
 W (bd (1/2) (oA F))=1/2*W (bd (1/2) F):=by
 apply dY
 ·rw[zM (1/2) (by norm_num)]
  exact a.mul _ _ _ λt=>(lN (1/2) (by norm_num) 1 t).le
 ·have b:=a.mul (((((1/2:ℝ)⁻¹:ℝ):ℂ)•fourier (T:=(1:ℝ)) (-1))) (1/2:ℝ)⁻¹
   (bd (1/2) (oA F)) λt=>(lN _ (by norm_num) (-1) t).le
  rw[<-DZ (1/2) (by norm_num)]at b
  norm_num at b ⊢
  linarith
theorem mW (a b:ℕ)(F:Vec)(i:ℕ):cut a b F i=if a<=i/\i<b then F i else 0:=by
 simp[cut,cY]
theorem zY (a b:ℕ)(F:Vec):l2 (cut a b F)<=l2 F:=by
 rw[yA (cut a b F) F.support (by
  intro i c
  rw[aM,mW]at c
  rw[aM]
  intro h
  simp[h]at c),l2]
 refine dO (aK λi _=>?_)
 rw[mW]
 split_ifs
 ·exact le_rfl
 ·rw[vV]
  exact aI le_rfl (mU _) 2
theorem fL {W:Vec->ℝ}(a:IsW W)(F:Vec):0<=W F:=(fI F).trans (a.l2le F)
theorem yB {W:Vec->ℝ}(c:IsW W)(a b:ℕ)(f:a<=b)(F:Vec):W (cut a b F)<=W F:=by
 have d:=c.cut2 F (λk=>if k=0 then a else b) 1 (by
  intro x y e
  dsimp only
  split_ifs<;>omega)
 simp only[pR,sU,dM,uG,if_false]at d
 exact (sq_le_sq₀ (fL c _) (fL c _)).1 d
def oR (a b:ℕ) (F:bL):bL:=F.filter (λi=>a<=i/\i<b)
theorem rO (a b:ℕ)(F:bL)(i:ℕ):
 oR a b F i=if a<=i/\i<b then F i else 0:=by
 simp[oR,cY]
theorem nC (r:ℝ)(a b:ℕ)(F:bL):bd r (oR a b F)=cut a b (bd r F):=by
 ext1 i
 rw[iA,mW,rO,iA]
 split_ifs
 ·rfl
 ·rw[<-n9,eR]
theorem sX (a b:ℕ)(F:bL):proj (oR a b F)=d0 a b (proj F):=by
 ext i
 rw[iV,gQ,rO,iV]
 split_ifs
 ·rfl
 ·rw[<-lZ,eR]
theorem wQ (x:ℕ →₀ ℂ):∃F:bL,proj F=x:=by
 refine⟨x.mapRange (λc=>single (0:ℤ) c) (Finsupp.single_zero 0),?_⟩
 ext i
 rw[iV,aN,<-lZ]
 simp[u4]
def nP (W:Vec->ℝ) (F:bL):ℝ:=W (bd (1/2) F)^2+l2 (bd 2 F)^2
theorem mV (W:Vec->ℝ)(x:ℕ →₀ ℂ):0<=eN W x:=aQ _
theorem AM (W:Vec->ℝ)(x:ℕ →₀ ℂ):
 eN W x^2=sInf {s:ℝ | ∃F:bL,proj F=x/\s=nP W F}:=by
 refine a9 (Real.sInf_nonneg ?_)
 rintro _ ⟨F,-,rfl⟩
 positivity
theorem qW (W:Vec->ℝ)(F:bL):eN W (proj F)^2<=nP W F:=by
 rw[AM]
 refine tK ⟨0,?_⟩ ⟨F,rfl,rfl⟩
 rintro _ ⟨F,-,rfl⟩
 unfold nP
 positivity
theorem oS (W:Vec->ℝ)(x:ℕ →₀ ℂ)(η:ℝ)(b:0<η):
 ∃F:bL,proj F=x/\nP W F<eN W x^2+η:=by
 have c:{s:ℝ | ∃F:bL,proj F=x/\s=nP W F}.Nonempty:=by
  obtain⟨F,a⟩:=wQ x
  exact⟨_,F,a,rfl⟩
 obtain⟨_,⟨F,a,rfl⟩,d⟩:=Real.lt_sInf_add_pos c b
 exact⟨F,a,by rwa [AM]⟩
theorem zZ (F G:Vec):l2 (F+G)<=l2 F+l2 G:=by
 simp only[<-pE,c6]
 exact bR _ _
theorem nB (c:ℂ)(F:Vec):l2 (c•F)=‖c‖*l2 F:=by
 simp only[<-pE,aY,bY]
theorem oT (r:ℝ)(F G:bL):bd r (F+G)=bd r F+bd r G:=by
 simp only[<-iF,c6]
theorem kC (r:ℝ)(c:ℂ)(F:bL):bd r (c•F)=c•bd r F:=by
 simp only[<-iF,aY]
theorem xV (F G:bL):proj (F+G)=proj F+proj G:=by
 simp only[<-eX,c6]
theorem wR (c:ℂ)(F:bL):proj (c•F)=c•proj F:=by
 simp only[<-eX,aY]
theorem C8 {W:Vec->ℝ}(d:IsW W)(x y:ℕ →₀ ℂ):eN W (x+y)<=eN W x+eN W y:=by
 refine fR λε h=>?_
 have hx:=mV W x
 have m:=mV W y
 obtain⟨F,rfl,f⟩:=oS W x ((eN W x+ε/2)^2-eN W x^2) (by nlinarith)
 obtain⟨G,rfl,hG⟩:=oS W y ((eN W y+ε/2)^2-eN W y^2) (by nlinarith)
 have e:=qW W (F+G)
 rw[xV]at e
 set X:=eN W (proj F)+ε/2 with o
 set Y:=eN W (proj G)+ε/2 with n
 have j:0<=X:=by positivity
 have i:0<=Y:=by positivity
 have l:W (bd (1/2) F)^2+l2 (bd 2 F)^2<=X^2:=by unfold nP at f;linarith
 have k:W (bd (1/2) G)^2+l2 (bd 2 G)^2<=Y^2:=by unfold nP at hG;linarith
 have a1:=d.add (bd (1/2) F) (bd (1/2) G)
 have a2:=zZ (bd 2 F) (bd 2 G)
 rw[<-oT]at a1 a2
 have b1:=fL d (bd (1/2) F)
 have b2:=fL d (bd (1/2) G)
 have b3:=fL d (bd (1/2) (F+G))
 have b4:=fI (bd 2 F)
 have b5:=fI (bd 2 G)
 have b6:=fI (bd 2 (F+G))
 unfold nP at e
 generalize W (bd (1/2) F)=a at *
 generalize W (bd (1/2) G)=a' at *
 generalize l2 (bd 2 F)=b at *
 generalize l2 (bd 2 G)=b' at *
 generalize W (bd (1/2) (F+G))=c at *
 generalize l2 (bd 2 (F+G))=c' at *
 have s:a*a'+b*b'<=X*Y:=by
  refine aU ?_ (by positivity) |>.2
  calc
   (a*a'+b*b')^2<=(a^2+b^2)*(a'^2+b'^2):=by nlinarith[aB (a*b'-b*a')]
   _<=X^2*Y^2:=by gcongr
   _=_:=by ring
 have r:c^2<=(a+a')^2:=by gcongr
 have q:c'^2<=(b+b')^2:=by gcongr
 have g:eN W (proj F+proj G)^2<=(X+Y)^2:=by nlinarith
 have p:=aU g (by positivity) |>.2
 linarith
theorem vW {W:Vec->ℝ}(a:IsW W)(c:ℂ)(x:ℕ →₀ ℂ):eN W (c•x)<=‖c‖*eN W x:=by
 have hx:=mV W x
 have b:eN W (c•x)^2<=(‖c‖*eN W x)^2:=by
  refine fR λδ f=>?_
  obtain⟨F,rfl,g⟩:=oS W x (δ/(‖c‖^2+1)) (by positivity)
  have e:=qW W (c•F)
  rw[wR,nP,kC,kC,a.smul,nB]at e
  have h:‖c‖^2*(δ/(‖c‖^2+1))<=δ:=by
   rw[lA,dF (by positivity)]
   nlinarith[aB ‖c‖]
  have d:‖c‖^2*nP W F<=‖c‖^2*(eN W (proj F)^2+δ/(‖c‖^2+1)):=by gcongr
  unfold nP at d
  nlinarith
 exact aU b (by positivity) |>.2
theorem Bq {W:Vec->ℝ}(c:IsW W)(x:ℕ →₀ ℂ)(hx:eN W x=0):x=0:=by
 ext i
 have e:‖x i‖^2<=0:=by
  refine fR λδ f=>?_
  have h:=Br
  obtain⟨F,rfl,d⟩:=oS W x (δ/(4*qI^2+1)) (by positivity)
  rw[hx]at d
  have b:=C6 (F i)
  rw[<-iV,<-iA,<-iA]at b
  have o:=(kO (bd (1/2) F) i).trans (c.l2le _)
  have n:=kO (bd 2 F) i
  have m:‖proj F i‖<=qI*(W (bd (1/2) F)+l2 (bd 2 F)):=b.trans (by gcongr)
  have a:‖proj F i‖^2<=(qI*(W (bd (1/2) F)+l2 (bd 2 F)))^2:=by gcongr
  have l:(W (bd (1/2) F)+l2 (bd 2 F))^2<=2*nP W F:=by
   unfold nP
   nlinarith[aB (W (bd (1/2) F)-l2 (bd 2 F))]
  have k:qI^2*(W (bd (1/2) F)+l2 (bd 2 F))^2<=qI^2*(2*(δ/(4*qI^2+1))):=by
   gcongr
   linarith
  have j:4*qI^2*(δ/(4*qI^2+1))<=δ:=by
   rw[lA,dF (by positivity)]
   nlinarith[aB qI]
  have g:0<=qI^2*(δ/(4*qI^2+1)):=by positivity
  rw[bK]at a
  linarith
 have a:‖x i‖=0:=by
  have:=aB ‖x i‖
  exact pow_eq_zero_iff two_ne_zero |>.1 (dY e this)
 simpa using a
theorem z2 {W:Vec->ℝ}(e:IsW W)(a b:ℕ)(d:a<=b)(x:ℕ →₀ ℂ):
 eN W (d0 a b x)<=eN W x:=by
 have f:eN W (d0 a b x)^2<=eN W x^2:=by
  refine fR λδ c=>?_
  obtain⟨F,rfl,h⟩:=oS W x δ c
  have g:=qW W (oR a b F)
  rw[sX]at g
  have k:=yB e a b d (bd (1/2) F)
  have j:=zY a b (bd 2 F)
  have i:nP W (oR a b F)<=nP W F:=by
   unfold nP
   rw[nC,nC]
   have:=fL e (cut a b (bd (1/2) F))
   have:=fI (cut a b (bd 2 F))
   gcongr
  linarith
 exact aU f (mV _ _) |>.2
theorem Ci {W:Vec->ℝ}(b:IsW W):eN W 0=0:=by
 have a:=vW b 0 0
 rw[oO,iE,zero_mul]at a
 exact dY a (mV _ _)
theorem D3 {W:Vec->ℝ}(c:IsW W)(F:bL)(d:W (bd (1/2) F)=0):F=0:=by
 ext i k
 have b:=vX (1/2) (by norm_num) (F i) k
 rw[<-iA]at b
 have g:=(b.trans (kO (bd (1/2) F) i)).trans (c.l2le _)
 rw[d]at g
 have f:(0:ℝ)<(1/2)^k:=by positivity
 have e:‖F i k‖<=0:=by
  by_contra a
  push Not at a
  have:=sT a f
  linarith
 simpa using e
theorem D1 {W:Vec->ℝ}(b:IsW W)(F:Vec):W (-F)=W F:=by
 have a:=b.smul (-1) F
 rw[iU,norm_one,bS]at a
 rw[<-a]
 congr 1
 ext i t
 simp
theorem Dc {W:Vec->ℝ}(b:IsW W):W (bd (1/2) (0:bL))=0:=by
 have a:=b.smul (0:ℂ) (bd (1/2) (0:bL))
 rw[iE,zero_mul,<-kC,cQ]at a
 exact a
theorem Da (r:ℝ)(F:bL):bd r (-F)=- bd r F:=by
 have a:-F=(-1:ℂ)•F:=by
  ext i k
  simp
 rw[a,kC]
 ext i t
 simp
theorem C7 {W:Vec->ℝ}(b:IsW W)(x:ℕ →₀ ℂ):eN W (-x)=eN W x:=by
 have a:∀y:ℕ →₀ ℂ,eN W (-y)<=eN W y:=by
  intro y
  have d:=vW b (-1) y
  rwa [iU,norm_one,bS,wM]at d
 refine dY (a x) ?_
 have c:=a (-x)
 rwa [neg_neg]at c
def sZ {W:Vec->ℝ} (_:IsW W):Type:=bL
instance m5_instL1 {W:Vec->ℝ} (a:IsW W):AddCommGroup (sZ a):=inferInstanceAs (AddCommGroup bL)
instance m5_instL2 {W:Vec->ℝ} (a:IsW W):Module ℂ (sZ a):=inferInstanceAs (Module ℂ bL)
def DU {W:Vec->ℝ} (a:IsW W):AddGroupNorm (sZ a) where
 toFun F:=W (bd (1/2) F)
 map_zero':=Dc a
 add_le' F G:=(cD W (oT _ F G)).trans_le (a.add _ _)
 neg' F:=(cD W (Da _ F)).trans (D1 a _)
 eq_zero_of_map_eq_zero' F b:=D3 a F b
instance m5_instL3 {W:Vec->ℝ} (a:IsW W):NormedAddCommGroup (sZ a):=
 AddGroupNorm.toNormedAddCommGroup (DU a)
instance m5_instL4 {W:Vec->ℝ} (a:IsW W):NormedSpace ℂ (sZ a) where
 norm_smul_le c F:=((cD W (kC _ c F)).trans (a.smul _ _)).le
def gB {W:Vec->ℝ} (_:IsW W):Type:=ℕ →₀ ℂ
instance m5_instE1 {W:Vec->ℝ} (a:IsW W):AddCommGroup (gB a):=inferInstanceAs (AddCommGroup (ℕ →₀ ℂ))
instance m5_instE2 {W:Vec->ℝ} (a:IsW W):Module ℂ (gB a):=inferInstanceAs (Module ℂ (ℕ →₀ ℂ))
def DV {W:Vec->ℝ} (a:IsW W):AddGroupNorm (gB a) where
 toFun x:=eN W x
 map_zero':=Ci a
 add_le' x y:=C8 a x y
 neg' x:=C7 a x
 eq_zero_of_map_eq_zero' x hx:=Bq a x hx
instance m5_instE3 {W:Vec->ℝ} (a:IsW W):NormedAddCommGroup (gB a):=
 AddGroupNorm.toNormedAddCommGroup (DV a)
instance m5_instE4 {W:Vec->ℝ} (a:IsW W):NormedSpace ℂ (gB a) where
 norm_smul_le c x:=vW a c x
theorem FM {W:Vec->ℝ}(a:IsW W):Superreflexive (Completion (gB a)):=by
 let π:sZ a →ₗ[ℂ] gB a:=vU
 let ι₁:sZ a →ₗ[ℂ] Fe:=pF.comp (wT 2)
 let S:sZ a →ₗ[ℂ] sZ a:=oA
 have b:∀v:sZ a,π v=proj v:=eX
 have c:∀v:sZ a,‖ι₁ v‖=l2 (bd 2 v):=by
  intro v
  have g:ι₁ v=pF (bd 2 v):=cD pF (iF 2 v)
  rw[g,pE]
 refine Reduction.lL π ι₁ S ?_ ?_ ?_ ?_ ?_
 ·intro v
  rw[b,b]
  exact wS v
 ·intro v
  exact AN a v
 ·intro v
  rw[c,c]
  exact zL v
 ·intro v
  rw[c,b]
  exact qW W v
 ·intro x η d
  obtain⟨F,f,e⟩:=oS W x η d
  refine⟨F,(b F).trans f,?_⟩
  exact (cD (λr=>W (bd (1/2) F)^2+r^2) (c F)).trans_lt e
theorem Bg (W:Vec->ℝ)(d:IsW W):
 ∃(E:Type) (_:NormedAddCommGroup E) (_:NormedSpace ℂ E) (_:CompleteSpace E)
  (j:(ℕ →₀ ℂ) →ₗ[ℂ] E) (P:ℕ->(E →L[ℂ] E)),lV (eN W) E j P/\Superreflexive E:=by
 have g:=FM d
 let j:gB d →ₗ[ℂ] Completion (gB d):=
  (Completion.toComplL (𝕜:=ℂ) (E:=gB d)).toLinearMap
 have l:∀x:gB d,j x=(x:Completion (gB d)):=λ_=>rfl
 have f:∀x:gB d,‖j x‖=eN W x:=λx=>by
  rw[l,dB]
  rfl
 let c:ℕ->(gB d →L[ℂ] gB d):=λn=>
  LinearMap.mkContinuous (oG 0 n:gB d →ₗ[ℂ] gB d) 1 λx=>by
   rw[bS]
   exact z2 d 0 n (dS n) x
 have e:DenseRange j:=mI
 let P:ℕ->(Completion (gB d) →L[ℂ] Completion (gB d)):=λn=>
  ((Completion.toComplL (𝕜:=ℂ) (E:=gB d)).comp (c n)).extend
   (Completion.toComplL (𝕜:=ℂ) (E:=gB d))
 have k:∀n (x:gB d),P n (j x)=j (d0 0 n x):=by
  intro n x
  exact ContinuousLinearMap.extend_eq _ e
   (Completion.isUniformInducing_coe _) x
 refine⟨Completion (gB d),inferInstance,inferInstance,inferInstance,j,P,?_,g⟩
 refine Bp j P f e ?_ k ?_ (Reduction.gF g)
 ·intro x y h
  exact Completion.coe_injective (gB d) h
 ·intro a b i x
  exact (f (d0 a b x)).trans_le ((z2 d a b i x).trans (f x).ge)
lemma rD (a:aT):Integrable (λt=>‖a t‖) (haarAddCircle (T:=(1:ℝ))):=
 a.continuous.norm.integrable_of_hasCompactSupport (aW _)
lemma s9 {f:Cir->ℝ}(a:Continuous f):Integrable f (haarAddCircle (T:=(1:ℝ))):=
 a.integrable_of_hasCompactSupport (aW _)
lemma AU (a:aT):0<=n1 a:=integral_nonneg λ_=>aH _
lemma gH (a:aT):0<=n2 a:=aQ _
lemma mX (F:Vec):0<=l2 F:=aQ _
lemma Ct: n1 0=0:=by simp[n1]
lemma y4: n2 0=0:=by simp[n2]
lemma z9 (a b:aT):n1 (a+b)<=n1 a+n1 b:=by
 unfold n1
 rw[<-integral_add (rD a) (rD b)]
 exact integral_mono (rD (a+b)) ((rD a).add (rD b)) λt=>bR _ _
lemma Dj (h a:aT)(r:ℝ)(b:∀t,‖h t‖<=r):n1 (h*a)<=r*n1 a:=by
 unfold n1
 rw[<-integral_const_mul]
 refine integral_mono (rD (h*a)) ((rD a).const_mul r) λt=>?_
 simp only[cC,d1]
 exact aC (b t) (aH _)
lemma s7 (a:aT):n2 a^2=∫t,‖a t‖^2 ∂haarAddCircle:=
 a9 (integral_nonneg λ_=>by positivity)
lemma Di (h a:aT)(r:ℝ)(b:0<=r)(c:∀t,‖h t‖<=r):n2 (h*a)<=r*n2 a:=by
 refine aU ?_ (aD b (gH a)) |>.2
 rw[bK,s7,s7,<-integral_const_mul]
 refine integral_mono (s9 (by fun_prop)) (s9 (by fun_prop)) λt=>?_
 simp only[cC,d1,bK]
 exact aC (aI (aH _) (c t) 2) (by positivity)
lemma FO (a b:aT):(∫t,‖a t‖*‖b t‖ ∂haarAddCircle (T:=(1:ℝ)))<=n2 a*n2 b:=by
 set C:=∫t,‖a t‖*‖b t‖ ∂haarAddCircle (T:=(1:ℝ)) with e
 have f:0<=C:=integral_nonneg λ_=>by positivity
 have c:∀x:ℝ,0<=n2 a^2*(x*x)+(-2*C)*x+n2 b^2:=by
  intro x
  have h:0<=∫t,(x*‖a t‖-‖b t‖)^2 ∂haarAddCircle (T:=(1:ℝ)):=
   integral_nonneg λ_=>by positivity
  have g:(∫t,(x*‖a t‖-‖b t‖)^2 ∂haarAddCircle (T:=(1:ℝ))) =
   (x*x)*(∫t,‖a t‖^2 ∂haarAddCircle (T:=(1:ℝ)))+(-2*x)*C +
    ∫t,‖b t‖^2 ∂haarAddCircle (T:=(1:ℝ)):=by
   rw[e,<-integral_const_mul,<-integral_const_mul,<-integral_add,<-integral_add]
   ·refine integral_congr_ae (aX λt=>?_)
    simp only
    ring
   all_goals exact s9 (by fun_prop)
  rw[s7,s7]
  linarith
 have d:=t9 c
 unfold discrim at d
 refine aU ?_ (aD (gH a) (gH b)) |>.2
 nlinarith
lemma xY (a b:aT):n1 (a*b)<=n2 a*n2 b:=by
 refine bD (e9 ?_) (FO a b)
 simp[n1]
lemma s8 (F:Vec)(T:Finset ℕ)(b:F.support⊆T):l2 F^2=∑i∈T,n2 (F i)^2:=by
 unfold l2
 rw[a9 (bM λ_ _=>aB _)]
 refine bV b λi _ a=>?_
 rw[aL.1 a,y4];simp
lemma yE (F:Vec)(T:Finset ℕ)(a:F.support⊆T):
 l2 F=√(∑i∈T,n2 (F i)^2):=by
 rw[<-s8 F T a,cX (mX F)]
lemma Dk (a:aT)(r:ℝ)(F:Vec)(c:0<=r)(d:∀t,‖a t‖<=r):
 l2 (F.mapRange (λb=>a*b) (mul_zero a))<=r*l2 F:=by
 rw[yE _ F.support eL]
 refine b7.2 ⟨aD c (mX F),?_⟩
 rw[bK,s8 F _ (fK _),aV]
 refine aK λi _=>?_
 rw[<-bK,aN]
 exact aI (gH _) (Di a _ r c d) 2
lemma mY (a b:ℕ)(F:Vec)(i:ℕ):cut a b F i=if a<=i/\i<b then F i else 0:=by
 unfold cut;rw[cY]
lemma xZ (a b:ℕ)(F:Vec):(cut a b F).support⊆F.support:=by
 intro i c
 rw[aM,mY]at c
 rw[aM]
 exact λh=>c (by simp[h])
lemma Aa (F:Vec)(a b:ℕ):l2 (cut a b F)<=l2 F:=by
 refine aU ?_ (mX F) |>.2
 rw[s8 _ F.support (xZ _ _ _),s8 F F.support (fK _)]
 refine aK λi _=>?_
 rw[mY]
 split_ifs
 ·exact le_rfl
 ·rw[y4];nlinarith[aB (n2 (F i))]
lemma i9 (f F:Vec)(T:Finset ℕ)(b:f.support⊆T):pair f F=∑i∈T,f i*F i:=by
 unfold pair
 refine bV b λi _ a=>?_
 rw[aL.1 a,zero_mul]
lemma oI (f g F:Vec):pair (f+g) F=pair f F+pair g F:=by
 classical
 rw[i9 (f+g) F (f.support∪g.support) gW,
  i9 f F _ cZ,i9 g F _ (dQ (s₁:=f.support)),
  <-aP]
 exact aE rfl λi _=>by rw[bJ,oX]
lemma xR (F:Vec):pair 0 F=0:=by simp[pair]
lemma yD {ι:Type}(s:Finset ι)(f:ι->Vec)(F:Vec):
 pair (∑j∈s,f j) F=∑j∈s,pair (f j) F:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[xR]
 | insert a s b ih=>rw[bF b,bF b,oI,ih]
lemma nR (c:ℂ)(f F:Vec):pair (c•f) F=c•pair f F:=by
 rw[i9 (c•f) F f.support eU]
 unfold pair
 rw[fF]
 exact aE rfl λi _=>by rw[aJ,jI]
lemma xS (a:aT)(f F:Vec):
 pair f (F.mapRange (λb=>a*b) (mul_zero a))=a*pair f F:=by
 unfold pair
 rw[aV]
 exact aE rfl λi _=>by rw[aN];ring
lemma z8 {ι:Type}(s:Finset ι)(f:ι->aT):n1 (∑j∈s,f j)<=∑j∈s,n1 (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[Ct]
 | insert a s b ih=>
  rw[bF b,bF b]
  exact (z9 _ _).trans (by linarith)
lemma v1 (c:ℂ)(a:aT):n1 (c•a)=‖c‖*n1 a:=by
 unfold n1
 rw[<-integral_const_mul]
 simp
lemma z7 (n:ℕ):0<ww n:=by unfold ww;positivity
lemma qX (a b:ℕ)(f F:Vec):pair (cut a b f) F=pair f (cut a b F):=by
 rw[i9 (cut a b f) F f.support (xZ a b f)]
 unfold pair
 refine aE rfl λi _=>?_
 rw[mY,mY]
 split_ifs<;>simp
lemma Cv (h:bQ A sg Psi)
 (g a b:ℕ) (f:Vec) (c:Dom Psi g f):Dom Psi g (cut a b f):=λF=>by
 rw[qX];exact (c _).trans (uY h a b F g)
def w2:aT →ₗ[ℂ] ℂ where
 toFun u:=∫t,u t ∂haarAddCircle
 map_add' u v:=integral_add (u.continuous.integrable_of_hasCompactSupport (aW _))
  (v.continuous.integrable_of_hasCompactSupport (aW _))
 map_smul' c _u:=integral_const_mul c _
lemma f7 (f F:Vec):ip f F=w2 (pair f F):=rfl
lemma v2 (u:aT):w2 u=∫t,u t ∂haarAddCircle:=rfl
lemma EK (u:aT):(w2 u).re=∫t,(u t).re ∂haarAddCircle:=by
 rw[v2]
 exact (integral_re (𝕜:=ℂ) (f:=λt=>u t)
  (u.continuous.integrable_of_hasCompactSupport (aW _))).symm
lemma t6 (u:aT):w2 (star u*u)=((n2 u^2:ℝ):ℂ):=by
 rw[s7,v2,<-tU]
 refine integral_congr_ae (aX λt=>?_)
 simp only[cC,ContinuousMap.star_apply,oN]
 rw[kZ,Complex.ofReal_pow]
lemma nE (u:aT):n2 (star u)=n2 u:=by simp[n2]
lemma AT (q:aT)(d:ℝ)(f:0<d):
 ∃w:aT,(∀t,‖w t‖<=1)/\n1 q-d<=(w2 (w*q)).re:=by
 have c:∀t,((‖q t‖+d:ℝ):ℂ)≠0:=λt=>
  kV.2 (by have:=aH (q t);linarith)
 refine⟨⟨λt=>star (q t)/((‖q t‖+d:ℝ):ℂ),?_⟩,?_,?_⟩
 ·exact Continuous.div (by fun_prop) (by fun_prop) c
 ·intro t
  have:=aH (q t)
  simp only[pV,norm_div,wL,aF,dV]
  rw[kH (by linarith),eE (by linarith)]
  linarith
 ·rw[EK]
  have e:n1 q-d=∫t,(‖q t‖-d) ∂haarAddCircle (T:=(1:ℝ)):=by
   rw[integral_sub (rD q) (integrable_const _)]
   simp[n1]
  rw[e]
  have b:∀t,((star (q t)/((‖q t‖+d:ℝ):ℂ))*q t).re=‖q t‖^2/(‖q t‖+d):=by
   intro t
   rw[eO,oN,kZ,<-Complex.ofReal_pow,<-Complex.ofReal_div,
    gP]
  have a:∀t,0<‖q t‖+d:=λt=>by have:=aH (q t);linarith
  refine integral_mono (s9 (by fun_prop)) ?_ λt=>?_
  ·refine s9 ?_
   simp only[cC,pV,b]
   exact Continuous.div (by fun_prop) (by fun_prop) λt=>(a t).ne'
  ·simp only[cC,pV]
   rw[b,iB (a t)]
   nlinarith
def f8 (F:Vec):Vec:=F.mapRange star (star_zero _)
lemma pH (F:Vec):(f8 F).support⊆F.support:=eL
lemma tA (F:Vec):ip (f8 F) F=((l2 F^2:ℝ):ℂ):=by
 rw[f7,i9 _ F F.support (pH F),eI,
  s8 F _ (fK _),m8]
 exact aE rfl λi _=>by rw[f8,aN,t6]
lemma Bv (F F':Vec):n1 (pair (f8 F) F')<=l2 F*l2 F':=by
 classical
 rw[i9 _ F' (F.support∪F'.support) ((pH F).trans cZ)]
 refine (z8 _ _).trans ?_
 rw[yE F _ cZ,yE F' _ (dQ (s₁:=F.support))]
 refine bD (aK λi _=>?_) (bB _ _ _)
 refine (xY _ _).trans (e9 ?_)
 rw[f8,aN,nE]
lemma AV (F:Vec)(w:ℝ)(c:0<=w):
 ∃f:Vec,(∀F',n1 (pair f F')<=w*l2 F')/\(ip f F).re=w*l2 F:=by
 refine⟨((w*(l2 F)⁻¹:ℝ):ℂ)•f8 F,λF'=>?_,?_⟩
 ·have h:=mX F
  have a:=mX F'
  rw[nR,v1,aF,dV,mB (by positivity)]
  have g:=aA (Bv F F') (show 0<=w*(l2 F)⁻¹ by positivity)
  refine g.trans ?_
  have e:(l2 F)⁻¹*l2 F<=1:=vH
  have d:=aA e (aD c a)
  calc
   _=w*l2 F'*((l2 F)⁻¹*l2 F):=by ring
   _<=w*l2 F'*1:=d
   _=_:=gZ _
 ·rw[f7,nR,aY,<-f7,tA,aO,<-cJ,
   gP]
  by_cases b:l2 F=0
  ·simp[b]
  ·field_simp
def Cw (r:ℝ) (N:ℕ) (S:ℕ->Vec) (a:ℕ->ℕ) (F:Vec):ℝ:=
 √(∑k∈range N,(r*n1 (pair (S k) (cut (a k) (a (k+1)) F)))^2)
lemma Ak (r:ℝ)(h:0<r)(u:r<=1)(N:ℕ)(S:ℕ->Vec)(a:ℕ->ℕ)(F:Vec)
 (e:ℝ) (he:0<e) :
 ∃f:Vec,(∀F',n1 (pair f F')<=Cw r N S a F')/\Cw r N S a F-e<=(ip f F).re:=by
 set x:Vec->ℕ->ℝ:=λF' k=>r*n1 (pair (S k) (cut (a k) (a (k+1)) F')) with hx
 have s:∀F' k,0<=x F' k:=λF' k=>aD h.le (AU _)
 have B:∀F',Cw r N S a F'=√(∑k∈range N,x F' k^2):=λF'=>rfl
 set v:=Cw r N S a F with z
 have A:0<=v:=aQ _
 have m:v^2=∑k∈range N,x F k^2:=by
  rw[z,B,a9 (bM λ_ _=>aB _)]
 set d:=e/(N+1) with G
 have H:(0:ℝ)<N+1:=by positivity
 have n:0<d:=by positivity
 choose w y t using λk=>AT (pair (S k) (cut (a k) (a (k+1)) F)) d n
 set β:ℕ->ℝ:=λk=>x F k*v⁻¹ with l
 have c:∀k,0<=β k:=λk=>aD (s _ _) (iD.2 A)
 have g:∑k∈range N,β k^2<=1:=by
  simp only[l,bK]
  rw[<-f9,<-m,<-bK]
  exact uF (by positivity) mul_inv_le_one
 have p:∀k∈range N,β k<=1:=λk hk=>by
  have:=(fP (f:=λk=>β k^2) (λ_ _=>aB _) hk).trans g
  exact (sq_le_one_iff₀ (c k)).1 this
 have o:∑k∈range N,β k*x F k=v:=by
  have:∑k∈range N,β k*x F k=v^2*v⁻¹:=by
   rw[m,f9]
   exact aE rfl λk _=>by simp only[l];ring
  rw[this]
  by_cases E:v=0
  ·simp[E]
  ·field_simp
 have C:∀F',pair (∑k∈range N,((β k*r:ℝ):ℂ) •
  (cut (a k) (a (k+1)) (S k)).mapRange (λb=>w k*b) (mul_zero (w k))) F' =
  ∑k∈range N,((β k*r:ℝ):ℂ)•(w k*pair (S k) (cut (a k) (a (k+1)) F')):=by
  intro F'
  rw[yD]
  refine aE rfl λk _=>?_
  rw[nR,<-qX]
  congr 1
  rw[i9 _ F' _ eL,pair,aV]
  exact aE rfl λi _=>by rw[aN,dI]
 refine⟨∑k∈range N,((β k*r:ℝ):ℂ) •
  (cut (a k) (a (k+1)) (S k)).mapRange (λb=>w k*b) (mul_zero (w k)),λF'=>?_,?_⟩
 ·rw[C]
  refine (z8 _ _).trans ?_
  have q:∀k∈range N,
   n1 (((β k*r:ℝ):ℂ)•(w k*pair (S k) (cut (a k) (a (k+1)) F')))<=β k*x F' k:=by
   intro k _
   rw[v1,aF,dV,mB (aD (c k) h.le),dI]
   refine aA (aA ?_ h.le) (c k)
   exact (Dj _ _ 1 (y k)).trans (bS _).le
  refine (aK q).trans ((bB _ _ _).trans ?_)
  rw[<-B]
  have j:=dO g
  rw[Real.sqrt_one]at j
  exact (aC j (aQ _)).trans (bS _).le
 ·rw[f7,C,eI,nM]
  have q:∀k∈range N,β k*x F k-d <=
   (w2 (((β k*r:ℝ):ℂ)•(w k*pair (S k) (cut (a k) (a (k+1)) F)))).re:=by
   intro k hk
   rw[aY,aO,lH]
   have j:=aA (t k) (aD (c k) h.le)
   have D:β k*r<=1:=mul_le_one₀ (p k hk) h.le u
   have I:=aC D n.le
   simp only[hx]
   nlinarith
  have j:=aK q
  rw[dH,o,lY,eF,bA]at j
  have D:(N:ℝ)*d<=e:=by
   rw[G,lA,dF H]
   nlinarith
  linarith
lemma y6 (n N:ℕ)(G:ℕ->ℕ->Grp)(a:ℕ->ℕ)(F:Vec)(e:ℝ)(he:0<e):
 ∃f:Vec,(∀F',n1 (pair f F')<=cE n N G a F')/\cE n N G a F-e<=(ip f F).re:=by
 have b:ww n<=1:=by
  unfold ww
  rw[eE (by positivity)]
  exact g9 (by norm_num)
 exact Ak (ww n) (z7 n) b N (λk=>∑j∈range (dd n),bE (G k j)) a F e he
theorem zF (h:bQ A sg Psi)
 (F:Vec) (a b g:ℕ) (r:cut a b F=F) (e:ℝ) (he:0<e) :
 ∃f:Vec,Dom Psi g f/\cut a b f=f/\Psi F g-e<=(ip f F).re:=by
 suffices H:∃f:Vec,Dom Psi g f/\Psi F g-e<=(ip f F).re by
  obtain⟨f,d,l⟩:=H
  refine⟨cut a b f,Cv h g a b f d,?_,?_⟩
  ·ext1 i;simp only[mY];split_ifs<;>rfl
  ·rw[f7,qX,r];exact l
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·have o:=gH (F n)
  have m:∀F':Vec,pair (single n ((((n2 (F n))⁻¹:ℝ):ℂ)•star (F n))) F' =
   (((n2 (F n))⁻¹:ℝ):ℂ)•(star (F n)*F' n):=by
   intro F'
   rw[i9 _ F' {n} qB,Finset.sum_singleton,Finsupp.single_eq_same,
    jI]
  refine⟨single n ((((n2 (F n))⁻¹:ℝ):ℂ)•star (F n)),λF'=>?_,?_⟩
  ·rw[m,v1,h.even,aF,dV,mB (iD.2 o)]
   have d:=aA (xY (star (F n)) (F' n)) (iD.2 o)
   rw[nE,<-dI]at d
   exact d.trans ((aC vH (gH _)).trans (bS _).le)
  ·rw[f7,m,aY,t6,aO,<-cJ,gP,h.even]
   have:(n2 (F n))⁻¹*n2 (F n)^2=n2 (F n):=by
    by_cases p:n2 (F n)=0
    ·simp[p]
    ·field_simp
   rw[this]
   linarith
 ·have q:=z7 n
  obtain⟨N,G,c,hc,u⟩:∃N G c,gN A sg Psi n N G c /\
   Psi F (2*n+1)-ww n*l2 F-e/2<=cE n N G c F:=by
   by_cases hB:0<=Psi F (2*n+1)-ww n*l2 F-e/2
   ·by_contra j
    push Not at j
    have:=h.upper F n _ (λN G c hc=>(j N G c hc).le) hB
    linarith
   ·refine⟨0,λ_ _=>0,λ_=>0,⟨qH,λk hk=>absurd hk (iP k)⟩,?_⟩
    exact (le_of_lt (not_le.1 hB)).trans (aQ _)
  obtain⟨f1,d,t⟩:=y6 n N G c F (e/2) (by linarith)
  obtain⟨f2,l,s⟩:=AV F (ww n) q.le
  refine⟨f1+f2,λF'=>?_,?_⟩
  ·rw[oI]
   have y:=h.lower F' n N G c hc
   have x:=z9 (pair f1 F') (pair f2 F')
   have w:=d F'
   have v:=l F'
   linarith
  ·rw[f7,oI,c6,Complex.add_re,<-f7,<-f7]
   linarith
lemma Cu {V H:Type}[AddCommGroup V][Module ℂ V][NormedAddCommGroup H][InnerProductSpace ℂ H]
 [CompleteSpace H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H] (J:V →ₗ[ℂ] H) (hJ:DenseRange J)
 (phi:V →ₗ[ℂ] ℂ) (S:Set H) (I:Convex ℝ S) (q:S.Nonempty) (B:ℝ) (hB:∀s∈S,‖s‖<=B)
 (h:∀F:V,∀e:ℝ,0<e->∃s∈S,(phi F).re<=(inner ℂ s (J F):ℂ).re+e) :
 ∀e:ℝ,0<e->∃s∈S,∀F:V,‖phi F-inner ℂ s (J F)‖<=e*‖J F‖:=by
 have hB0:0<=B:=by obtain⟨s,a⟩:=q;exact (aH s).trans (hB s a)
 have d:∀s∈S,∀x:H,(inner ℂ s x:ℂ).re<=B*‖x‖:=λs a x=>
  (eP _).trans ((mR s x).trans
   (aC (hB s a) (aH _)))
 have G:∀F,‖phi F‖<=B*‖J F‖:=by
  intro F
  obtain⟨u,j,o⟩:∃u:ℂ,‖u‖=1/\u*phi F=(‖phi F‖:ℂ):=by
   by_cases i:phi F=0
   ·exact⟨1,by simp,by simp[i]⟩
   ·have A:(‖phi F‖:ℂ)≠0:=kV.2 (oF.2 i)
    refine⟨star (phi F)/‖phi F‖,?_,?_⟩
    ·rw[norm_div,wL,aF,oQ,tI (oF.2 i)]
    ·rw[eO,oN,kZ,pow_two,eG,tI A,gZ]
  refine fR λe he=>?_
  obtain⟨s,a,c⟩:=h (u•F) e he
  rw[aY,aO,o,gP]at c
  have n:=d s a (J (u•F))
  rw[aY,bY,j,bS]at n
  rw[aY]at c
  linarith
 set P:StrongDual ℂ H:=phi.extendOfNorm J with N
 have t:∀F,P (J F)=phi F:=λF=>LinearMap.extendOfNorm_eq hJ ⟨B,G⟩ F
 set k:H:=(InnerProductSpace.toDual ℂ H).symm P with hk
 have g:∀F,inner ℂ k (J F)=phi F:=λF=>by
  rw[hk,nK,t]
 have l:k∈closure S:=by
  by_contra m
  obtain⟨f,u,E,j⟩:=RCLike.geometric_hahn_banach_closed_point (𝕜:=ℂ) I.closure lS m
  set w:H:=(InnerProductSpace.toDual ℂ H).symm f with z
  have r:∀x,f x=inner ℂ w x:=λx=>by rw[z,nK]
  have b:∀x,RCLike.re (f x)=(inner ℂ x w:ℂ).re:=λx=>by
   rw[r];exact inner_re_symm (𝕜:=ℂ) w x
  rw[b]at j
  set gap:=(inner ℂ k w:ℂ).re-u with D
  have M:0<gap:=by linarith
  set C:=‖k‖+B+1 with K
  have y:0<C:=by have:=aH k;linarith
  obtain⟨F,v⟩:=hJ.exists_dist_lt w (show 0<gap/(4*C) by positivity)
  rw[bX]at v
  obtain⟨s,a,c⟩:=h F (gap/4) (by linarith)
  have n:=E s (k6 a)
  rw[b]at n
  have L:(inner ℂ k w:ℂ).re-(inner ℂ k (J F):ℂ).re<=‖k‖*‖w-J F‖:=by
   rw[<-qU,<-inner_sub_right]
   exact (eP _).trans (mR _ _)
  have R:(inner ℂ s (J F):ℂ).re-(inner ℂ s w:ℂ).re<=B*‖w-J F‖:=by
   rw[<-qU,<-inner_sub_right,fH w]
   exact d s a _
  rw[g]at L
  have Q:C*‖w-J F‖<=gap/4:=by
   have:=aA v.le y.le
   refine this.trans (e9 ?_)
   field_simp
  have O:C*‖w-J F‖=‖k‖*‖w-J F‖+B*‖w-J F‖+‖w-J F‖:=by rw[K];ring
  have:=aH (w-J F)
  linarith
 intro e he
 obtain⟨s,a,p⟩:=f6.1 l e he
 refine⟨s,a,λF=>?_⟩
 rw[<-g,<-inner_sub_left]
 refine (mR _ _).trans (aC ?_ (aH _))
 rw[<-bX];exact p.le
abbrev FX (I:Type) [Fintype I]:Type:=
 PiLp 2 (λ_:I=>Lp ℂ 2 (haarAddCircle (T:=(1:ℝ))))
def wZ:aT →L[ℂ] Lp ℂ 2 (haarAddCircle (T:=(1:ℝ))):=
 ContinuousMap.toLp 2 (haarAddCircle (T:=(1:ℝ))) ℂ
lemma y5 (u v:aT):(inner ℂ (wZ (star u)) (wZ v):ℂ)=∫t,u t*v t ∂haarAddCircle:=by
 unfold wZ
 rw[ContinuousMap.inner_toLp]
 refine integral_congr_ae (aX λt=>?_)
 simp[c9]
lemma Dl (u:aT):‖wZ u‖=n2 u:=by
 have c:((‖wZ u‖^2:ℝ):ℂ)=((n2 u^2:ℝ):ℂ):=by
  have a:=y5 (star u) u
  rw[star_star,inner_self_eq_norm_sq_to_K]at a
  rw[<-t6,v2]
  simpa using a
 have b:=Complex.ofReal_injective c
 exact (sq_eq_sq₀ (aH _) (gH _)).1 b
def uK (I:Type) [Fintype I]:(I->aT) →ₗ[ℂ] FX I:=
 (WithLp.linearEquiv 2 ℂ (I->Lp ℂ 2 (haarAddCircle (T:=(1:ℝ))))).symm.toLinearMap ∘ₗ
  LinearMap.pi λi=>wZ.toLinearMap ∘ₗ LinearMap.proj i
lemma Cy {I:Type}[Fintype I](F:I->aT)(i:I):uK I F i=wZ (F i):=rfl
lemma Cx (I:Type)[Fintype I]:DenseRange (uK I):=by
 have a:DenseRange (λF:I->aT=>λi=>wZ (F i)):=
  DenseRange.piMap λ_=>ContinuousMap.toLp_denseRange ℂ _ ℂ (by norm_num)
 exact (WithLp.toLp_surjective 2).denseRange.comp a (PiLp.continuous_toLp 2 _)
lemma Ab {I:Type}[Fintype I](F:I->aT):‖uK I F‖<=∑i,n2 (F i):=by
 rw[PiLp.norm_eq_of_L2]
 refine b7.2 ⟨bM λ_ _=>gH _,?_⟩
 simp only[Cy,Dl]
 exact jH λ_ _=>gH _
lemma y7 {I:Type}[Fintype I](c F:I->aT):
 (inner ℂ (uK I (star c)) (uK I F):ℂ)=∑i,∫t,c i t*F i t ∂haarAddCircle:=by
 rw[PiLp.inner_apply]
 exact aE rfl λi _=>y5 (c i) (F i)
theorem Fi {I:Type}[Fintype I](C:Set (I->aT))(l:Convex ℝ C)(f:C.Nonempty)(B:ℝ)
 (hB:∀c∈C,∀i,n2 (c i)<=B) (phi:(I->aT) →ₗ[ℂ] ℂ)
 (h:∀F:I->aT,∀e:ℝ,0<e->∃c∈C,
  (phi F).re<=(∑i,∫t,c i t*F i t ∂haarAddCircle).re+e) :
 ∀e:ℝ,0<e->∃c∈C,∀F:I->aT,
  ‖phi F-∑i,∫t,c i t*F i t ∂haarAddCircle‖<=e*∑i,n2 (F i):=by
 intro e he
 have a:Convex ℝ ((λc:I->aT=>uK I (star c)) '' C):=by
  rintro _ ⟨c,hc,rfl⟩ _ ⟨c',g,rfl⟩ x y hx k d
  refine⟨x•c+y•c',l hc g hx k d,?_⟩
  have b:star (x•c+y•c')=(x:ℂ)•star c+(y:ℂ)•star c':=by
   ext i t
   simp
  show uK I (star (x•c+y•c'))=x•uK I (star c)+y•uK I (star c')
  rw[b,c6,aY,aY]
  rfl
 obtain⟨_,⟨c,hc,rfl⟩,m⟩:=Cu (uK I) (Cx I) phi _ a (f.image _) (∑_i:I,B)
  (by
   rintro _ ⟨c,hc,rfl⟩
   refine (Ab _).trans (aK λi _=>?_)
   rw[Pi.star_apply,nE]
   exact hB c hc i)
  (λF e he=>by
   obtain⟨c,hc,b⟩:=h F e he
   refine⟨_,⟨c,hc,rfl⟩,?_⟩
   rw[y7];exact b) e he
 refine⟨c,hc,λF=>?_⟩
 have j:=m F
 rw[y7]at j
 exact j.trans (aA (Ab F) he.le)
def mT (n:ℤ) (F:bL):bL:=
 F.mapRange (λp=>Finsupp.mapDomain (λk:ℤ=>k+n) p) (by simp)
theorem C0 (n:ℤ)(p:ℤ →₀ ℂ):ev1 (Finsupp.mapDomain (λk:ℤ=>k+n) p)=ev1 p:=by
 have a:∀q:ℤ →₀ ℂ,ev1 q=q.sum (λ_ c=>c):=λq=>rfl
 rw[a,a,rL (λ_=>rfl) (λ_ _ _=>rfl)]
theorem yW (n:ℤ)(F:bL):proj (mT n F)=proj F:=by
 ext i
 simp only[proj,mT,aN]
 exact C0 n (F i)
theorem C4 (r:ℝ)(b:r≠0)(n:ℤ)(p:ℤ →₀ ℂ):
 bdr r (Finsupp.mapDomain (λk:ℤ=>k+n) p) =
  ((r^n:ℝ):ℂ)•(fourier (T:=(1:ℝ)) n*bdr r p):=by
 have a:∀q:ℤ →₀ ℂ,bdr r q =
  q.sum (λk c=>(c*((r^k:ℝ):ℂ))•fourier (T:=(1:ℝ)) k):=λq=>rfl
 rw[a,a,rL (λ_=>by ext;simp) (λ_ _ _=>by ext;simp[oX])]
 simp only[Finsupp.sum,aV,fF]
 refine aE rfl (λk _=>?_)
 ext t
 simp only[bG,cC,aO]
 rw[uO,zpow_add₀ b]
 push_cast
 ring
theorem vT (r:ℝ)(b:r≠0)(n:ℤ)(F:bL):
 bd r (mT n F)=((r^n:ℝ):ℂ) •
  (bd r F).mapRange (λa=>fourier (T:=(1:ℝ)) n*a) (mul_zero _):=by
 ext i:1
 simp only[bd,mT,aN,aJ]
 exact C4 r b n (F i)
theorem yX {W:Vec->ℝ}(b:IsW W)(r:ℝ)(a:0<r)(n:ℤ)(F:bL):
 W (bd r (mT n F))<=r^n*W (bd r F):=by
 rw[vT r a.ne',b.smul]
 have hm:=b.mul (fourier (T:=(1:ℝ)) n) 1 (bd r F)
  (λt=>by rw[wG];exact (uC _).le)
 have c:0<r^n:=zpow_pos a n
 rw[aF,aG c.le]
 nlinarith
theorem DS (n m:ℤ)(F:bL):mT n (mT m F)=mT (m+n) F:=by
 ext i:1
 simp only[mT,aN]
 rw[<-uS]
 congr 1
 funext k
 simp only[Function.comp]
 ring
theorem Ch (F:bL):mT 0 F=F:=by
 ext i:1
 simp only[mT,aN,d2]
 exact Finsupp.mapDomain_id
theorem EG {W:Vec->ℝ}(c:IsW W)(r:ℝ)(a:0<r)(n:ℤ)(F:bL):
 W (bd r (mT n F))=r^n*W (bd r F):=by
 apply dY (yX c r a n F)
 have b:=yX c r a (-n) (mT n F)
 rw[DS,add_neg_cancel,Ch]at b
 have d:0<r^n:=zpow_pos a n
 rw[zpow_neg]at b
 rw[le_inv_mul_iff₀ d]at b
 linarith
theorem CZ (c:ℂ)(h:aT)(d:∀t,‖h t‖=1)(a:aT):
 n2 (c•(h*a))=‖c‖*n2 a:=by
 unfold n2
 have b:∀t,‖(c•(h*a)) t‖^2=‖c‖^2*‖a t‖^2:=by
  intro t
  rw[bG,cC,aO,d1,d1,d,bS]
  ring
 simp only[b]
 rw[MeasureTheory.integral_const_mul,gT (aB _),cX (aH _)]
theorem zX (c:ℂ)(h:aT)(g:∀t,‖h t‖=1)(G:Vec):
 l2 (c•G.mapRange (λa=>h*a) (mul_zero h))=‖c‖*l2 G:=by
 unfold l2
 have e:(c•G.mapRange (λa=>h*a) (mul_zero h)).support⊆G.support:=by
  intro i d
  rw[aM]at d ⊢
  intro j
  apply d
  rw[aJ,aN,j,mul_zero,cQ]
 have f:n2 0=0:=by
  unfold n2
  simp
 rw[bV e (λi _ d=>by rw[aL.mp d,f];ring)]
 have b:∀i∈G.support,n2 ((c•G.mapRange (λa=>h*a) (mul_zero h)) i)^2 =
  ‖c‖^2*n2 (G i)^2:=by
  intro i _
  rw[aJ,aN,CZ c h g,bK]
 rw[aE rfl b,<-aV,gT (aB _),
  cX (aH _)]
theorem DT (r:ℝ)(a:0<r)(n:ℤ)(F:bL):
 l2 (bd r (mT n F))=r^n*l2 (bd r F):=by
 rw[vT r a.ne',zX _ _ (λt=>by rw[wG];exact uC _)]
 rw[aF,aG (zpow_pos a n).le]
def pkQ (W:Vec->ℝ) (t:ℝ) (F:bL):ℝ:=t*W (bd (1/2) F)^2+l2 (bd 2 F)^2/t
def pkM (g:aT) (F:Vec):Vec:=F.mapRange (λa=>g*a) (mul_zero g)
section P1sec
open Finset
lemma FW (f:Vec):(0:ℂ)•f=0:=by ext i t;simp
lemma Eh (c d:ℂ)(f:Vec):c•d•f=(c*d)•f:=by ext i t;simp[dI]
lemma BY (c:ℂ)(f g:Vec):c•(f+g)=c•f+c•g:=by
 ext i t
 exact nA c (f i t) (g i t)
lemma yK (c:ℂ)(f F:Vec):ip (c•f) F=c*ip f F:=by
 rw[f7,dD,aY,aO];rfl
lemma AF {ι:Type}(s:Finset ι)(f:ι->Vec)(F:Vec):
 ip (∑j∈s,f j) F=∑j∈s,ip (f j) F:=by
 rw[f7,cI,eI];rfl
lemma pA (a b:ℕ)(F G:Vec):cut a b (F+G)=cut a b F+cut a b G:=by
 ext i t
 simp only[a8,bJ]
 split_ifs<;>simp
lemma mC (a b:ℕ)(c:ℂ)(F:Vec):cut a b (c•F)=c•cut a b F:=by
 ext i t
 simp only[a8,aJ]
 split_ifs<;>simp
lemma i7 (be:ℕ →₀ ℝ)(f:ℕ->Vec)(T:Finset ℕ)(b:be.support⊆T):
 bP be f=∑g∈T,((be g:ℝ):ℂ)•f g:=sum_subset b λi _ a=>by
 rw[aL.1 a,fX,FW]
lemma gG (be:ℕ →₀ ℝ)(T:Finset ℕ)(b:be.support⊆T):
 ∑g∈be.support,be g^2=∑g∈T,be g^2:=sum_subset b λi _ a=>by
 simp[aL.1 a]
lemma k8 (c:ℝ)(be:ℕ →₀ ℝ)(f:ℕ->Vec):bP (c•be) f=(c:ℂ)•bP be f:=by
 rw[i7 _ f _ eU,bP]
 ext i t
 simp[aR,mul_sum,dI]
lemma BZ {x:ℝ}(hx:0<=x)(f F:Vec):n1 (pair ((x:ℂ)•f) F)=x*n1 (pair f F):=by
 rw[dD,eB,aF,aG hx]
lemma wK (Psi:Vec->ℕ->ℝ)(a b:ℕ)(be be':ℕ →₀ ℝ)(h:∀g,0<=be g)(c:∀g,0<=be' g)
 (f f':ℕ->Vec) (e:∀g,Dom Psi g (f g)/\cut a b (f g)=f g)
 (d:∀g,Dom Psi g (f' g)/\cut a b (f' g)=f' g) :
 ∃f'':ℕ->Vec,(∀g,Dom Psi g (f'' g)/\cut a b (f'' g)=f'' g) /\
  bP (be+be') f''=bP be f+bP be' f':=by
 classical
 refine⟨λg=>((be g/(be g+be' g):ℝ):ℂ)•f g+((be' g/(be g+be' g):ℝ):ℂ)•f' g,
  λg=>⟨λF=>?_,by rw[pA,mC,mC,(e g).2,(d g).2]⟩,?_⟩
 ·have j:=bZ (h g) (c g)
  have hx:=eD (h g) j
  have i:=eD (c g) j
  rw[dA]
  refine (fV _ _).trans ?_
  rw[BZ hx,BZ i]
  refine (bC (aA ((e g).1 F) hx) (aA ((d g).1 F) i)).trans ?_
  rw[<-oX,<-add_div]
  exact bW ((cW _).trans ((e g).1 F)) (div_self_le_one _)
 ·rw[i7 _ _ (be.support∪be'.support) gW,i7 be f _ subset_union_left,
   i7 be' f' _ (subset_union_right (s₁:=be.support)),<-sum_add_distrib]
  refine sum_congr rfl λg _=>?_
  have:=h g
  have:=c g
  rw[bJ,BY,Eh,Eh,<-cJ,<-cJ,
   mul_div_cancel_of_imp' λ_=>by linarith,mul_div_cancel_of_imp' λ_=>by linarith]
def p1C (Psi:Vec->ℕ->ℝ) (a b:ℕ) (r:ℝ):Set Vec:=
 {v | ∃(be:ℕ →₀ ℝ) (f:ℕ->Vec),(∀g,0<=be g)/\∑g∈be.support,be g^2<=r^2 /\
  (∀g,Dom Psi g (f g)/\cut a b (f g)=f g)/\v=bP be f}
lemma B2 (Psi:Vec->ℕ->ℝ)(a b:ℕ)(r:ℝ)(v:Vec)(n:v∈p1C Psi a b r)(w:Vec)
 (m:w∈p1C Psi a b r) (x y:ℝ) (hx:0<=x) (d:0<=y) (q:x+y=1) :
 (x:ℂ)•v+(y:ℂ)•w∈p1C Psi a b r:=by
 classical
 obtain⟨be,f,p,h,o,rfl⟩:=n
 obtain⟨be',f',l,c,i,rfl⟩:=m
 have k:=λg=>aD hx (p g)
 have j:=λg=>aD d (l g)
 obtain⟨f'',e,he⟩:=wK Psi a b (x•be) (y•be') k j f f' o i
 refine⟨_,f'',λg=>bZ (k g) (j g),?_,e,by rw[he,k8,k8]⟩
 rw[gG _ (be.support∪be'.support)
  (gW.trans (union_subset_union eU eU))]
 rw[gG be _ (subset_union_left (s₂:=be'.support))]at h
 rw[gG be' _ (subset_union_right (s₁:=be.support))]at c
 obtain rfl:y=1-x:=by linarith
 refine (sum_le_sum (g:=λg=>x*be g^2+(1-x)*be' g^2) λg _=>?_).trans ?_
 ·simp only[bJ,aJ,aO]
  nlinarith[aD (aD hx d) (aB (be g-be' g))]
 ·rw[sum_add_distrib,<-mul_sum,<-mul_sum]
  linarith[aA h hx,aA c d]
lemma zJ (Psi:Vec->ℕ->ℝ)(a b:ℕ)(r:ℝ)(v:Vec)(c:v∈p1C Psi a b r):cut a b v=v:=by
 obtain⟨be,f,-,-,e,rfl⟩:=c
 ext1 i
 rw[a8]
 split_ifs with d
 ·rfl
 ·rw[bP,aR]
  exact (sum_eq_zero λg _=>by
   rw[aJ,<-(e g).2,a8,if_neg d,cQ]).symm
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Psi:Vec->ℕ->ℝ}
lemma AG (h:bQ A sg Psi)(a b:ℕ)(r:ℝ)(c:0<=r)(v:Vec)(j:v∈p1C Psi a b r)(i:ℕ):
 n2 (v i)<=2*r:=by
 obtain⟨be,f,e,l,m,rfl⟩:=j
 set u:=bP be f i with k
 have o:n1 (pair (bP be f) (single i (star u)))<=r*Wn Psi (single i (star u)):=by
  rw[bP,cI]
  refine (d9 _ _).trans (bD (sum_le_sum λg _=>?_)
   ((bB _ be (Psi _)).trans (cB (b7.2 ⟨c,l⟩)
    (dO ((cH h _).sum_le_tsum _ λ_ _=>aB _)) (aQ _) c)))
  rw[BZ (e g)]
  exact aA ((m g).1 _) (e g)
 have d:=o.trans (aA ((eC h).le _) c)
 change _<=r*(2*m4S _) at d
 rw[y3,nE,jK,<-k,c9 u]at d
 have n:‖w2 (star u*u)‖<=n1 (star u*u):=norm_integral_le_integral_norm _
 rw[t6,aF,aG (aB _)]at n
 by_contra hc
 nlinarith[cV u]
lemma B3 (h:bQ A sg Psi)(a b:ℕ)(r:ℝ)(j:0<=r)(F:Vec)(z:cut a b F=F)
 (e:ℝ) (he:0<e):∃v∈p1C Psi a b r,r*Wn Psi F<=(ip v F).re+e:=by
 classical
 have k:∀c:ℝ,0<=c->∃d:ℝ,0<d/\c*d<=e/2:=λc hc=>⟨e/2/(c+1),by positivity,by
  rw[<-eG,dF (by positivity)]
  nlinarith⟩
 obtain⟨d,x,H⟩:=k r j
 have E:Tendsto (λS:Finset ℕ=>√(∑g∈S,Psi F g^2)) atTop (nhds (Wn Psi F)):=
  (lW.tendsto _).comp (cH h F).hasSum
 obtain⟨S,y⟩:=(E.eventually (lt_mem_nhds (sub_lt_self _ x))).exists
 set L:=√(∑g∈S,Psi F g^2)
 have m:0<=L:=aQ _
 have n:L^2=∑g∈S,Psi F g^2:=a9 (sum_nonneg λ_ _=>aB _)
 obtain⟨d',l,G⟩:=k (r*S.card) (by positivity)
 choose f t s q using λg=>zF h F a b g z d' l
 have w:∀g,0<=r*(Psi F g/L):=λg=>aD j (eD (h.nonneg F g) m)
 set be:ℕ →₀ ℝ:=Finsupp.indicator S λg _=>r*(Psi F g/L)
 have u:∀g∈S,be g=r*(Psi F g/L):=λg i=>Finsupp.indicator_of_mem i _
 have p:be.support⊆S:=Finsupp.support_indicator_subset _ _
 refine⟨bP be f,⟨be,f,λg=>?_,?_,λg=>⟨t g,s g⟩,rfl⟩,?_⟩
 ·rw[Finsupp.indicator_apply]
  split_ifs
  exacts [w g,le_rfl]
 ·have D:∑g∈S,be g^2=(r*(L/L))^2:=by
   rw[bK,mG,n,sum_div,mul_sum,<-n]
   exact sum_congr rfl λg i=>by rw[u g i];ring
  rw[gG be S p,D]
  exact aI (by positivity) (eW j (div_self_le_one L)) 2
 ·rw[i7 be f S p,AF,nM]
  have C:∀g∈S,r/L*Psi F g^2-r*d'<=(ip (((be g:ℝ):ℂ)•f g) F).re:=λg i=>by
   rw[yK,lH,u g i]
   have o:=eW j (kY (b8
    (single_le_sum (f:=λg=>Psi F g^2) (λ_ _=>aB _) i)) m)
   have I:r/L*Psi F g^2=r*(Psi F g/L)*Psi F g:=by ring
   linarith[aA (q g) (w g),aC o l.le]
  have B:=sum_le_sum C
  have o:r/L*L^2=r*L:=by
   rcases eq_or_ne L 0 with h | h
   ·simp[h]
   ·field_simp
  rw[sum_sub_distrib,<-mul_sum,<-n,o,sum_const,bA]at B
  linarith[aA y.le j]
lemma B1 (a b:ℕ)(C:Set Vec)(m:C.Nonempty)
 (A:∀v∈C,∀w∈C,∀x y:ℝ,0<=x->0<=y->x+y=1->(x:ℂ)•v+(y:ℂ)•w∈C)
 (_:∀v∈C,cut a b v=v) (B:ℝ) (hB:∀v∈C,∀i,n2 (v i)<=B) (φ:Vec →ₗ[ℂ] ℂ)
 (h:∀u,cut a b u=u->∀e:ℝ,0<e->∃v∈C,(φ u).re<=(ip v u).re+e) (e:ℝ) (he:0<e) :
 ∃v∈C,∀u,cut a b u=u->‖ip v u-φ u‖<=e*l2 u:=by
 classical
 let E:(Ico a b->aT)->Vec:=λF=>∑i,single i.1 (F i)
 have n:∀F (v:Vec),∑i:Ico a b,∫t,v i t*F i t ∂haarAddCircle=ip v (E F):=
  λF v=>by
   simp only[f7,E,kX,jK,eI]
   rfl
 have r:∀F,cut a b (E F)=E F:=λF=>by
  ext1 j
  rw[a8]
  split_ifs with s
  ·rfl
  ·rw[aR]
   exact (sum_eq_zero λi _=>nO λh=>s (by
    rw[h];exact mem_Ico.1 i.2)).symm
 let p:(Ico a b->aT) →ₗ[ℂ] ℂ:=∑i,φ ∘ₗ Finsupp.lsingle i.1 ∘ₗ LinearMap.proj i
 have l:∀F,p F=φ (E F):=λF=>by
  simp only[p,E,eI,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,Finsupp.lsingle_apply]
 obtain⟨_,⟨v,c,rfl⟩,hc⟩:=Fi ((λ(v:Vec) (i:Ico a b)=>v i) '' C) (by
  rintro _ ⟨v,c,rfl⟩ _ ⟨w,q,rfl⟩ x y hx o g
  exact⟨_,A v c w q x y hx o g,by ext i t;simp⟩) (m.image _) B
  (by rintro _ ⟨v,c,rfl⟩ i;exact hB v c i) p (λF d z=>by
  obtain⟨v,c,f⟩:=h _ (r F) d z
  exact⟨_,⟨v,c,rfl⟩,by rwa [n F v,l]⟩) (e/(b+1)) (by positivity)
 refine⟨v,c,λu k=>?_⟩
 have G:E (λi=>u i)=u:=by
  ext1 j
  change (∑i:Ico a b,single i.1 (u i)) j=_
  rw[sum_coe_sort (Ico a b) (λi=>single i (u i)),aR]
  conv_rhs=>rw[<-k,a8]
  simp[Finsupp.single_apply]
 have f:=hc λi=>u i
 rw[n _ v,l,G,fH]at f
 refine f.trans ?_
 have D:=sum_le_card_nsmul univ (λi:Ico a b=>n2 (u i)) _ λi _=>kO u i
 rw[card_univ,Fintype.card_coe,m5,bA]at D
 have H:((b-a:ℕ):ℝ)<=b:=by exact_mod_cast v8 b a
 rw[eO,dF (by positivity),dI]
 exact aA (by nlinarith[c8 u]) he.le
theorem CQ (h:bQ A sg Psi)
 (a b:ℕ) (φ:Vec →ₗ[ℂ] ℂ) (c:ℝ) (hc:0<=c) (j:∀u,cut a b u=u->‖φ u‖<=c*Wn Psi u)
 (e:ℝ) (he:0<e):∃(al:ℕ →₀ ℝ) (f:ℕ->Vec),(∀g,0<=al g)/\∑g∈al.support,al g^2<=c^2 /\
  (∀g,Dom Psi g (f g)/\cut a b (f g)=f g) /\
  ∀u,cut a b u=u->‖ip (bP al f) u-φ u‖<=e*l2 u:=by
 have m:=B3 h a b c hc
 obtain⟨v,⟨al,f,p,n,o,rfl⟩,d⟩:=B1 a b (p1C Psi a b c)
  (by obtain⟨v,d,-⟩:=m 0 (by ext1 i;simp[a8]) 1 sS;exact⟨v,d⟩)
  (B2 Psi a b c) (zJ Psi a b c) _ (AG h a b c hc) φ (λu l e he=>by
   obtain⟨v,d,k⟩:=m u l e he
   exact⟨v,d,((eP _).trans (j u l)).trans k⟩) e he
 exact⟨al,f,p,n,o,d⟩
theorem BU (a b:ℕ)(φ:Vec →ₗ[ℂ] ℂ)(c:ℝ)(hc:0<=c)(f:∀u,cut a b u=u->‖φ u‖<=c*l2 u)
 (e:ℝ) (he:0<e):∃om:Vec,cut a b om=om/\l2 om<=c /\
  ∀u,cut a b u=u->‖ip om u-φ u‖<=e*l2 u:=by
 obtain⟨v,d,j⟩:=B1 a b {v | cut a b v=v/\l2 v<=c}
  ⟨0,by ext1 i;simp[a8],by simpa [l2] using hc⟩
  (λv d w h x y hx g p=>⟨by rw[pA,mC,mC,d.1,h.1],by
   refine (wY _ _).trans ?_
   rw[nB,nB,aF,aF,aG hx,aG g]
   obtain rfl:y=1-x:=by linarith
   linarith[aA d.2 hx,aA h.2 g]⟩)
  (λv d=>d.1) c (λv d i=>(kO v i).trans d.2) φ (λu k e he=>by
   have o:=c8 u
   have m:l2 (f8 u)=l2 u:=by
    rw[kP _ u.support (pH u),kP u _ sD]
    simp only[f8,aN,nE]
   have n:=(eP _).trans (f u k)
   refine⟨((c/l2 u:ℝ):ℂ)•f8 u,⟨?_,?_⟩,?_⟩
   ·rw[mC]
    congr 1
    ext1 i
    conv_rhs=>rw[<-k]
    simp only[f8,a8,aN]
    split_ifs<;>simp
   ·rw[nB,m,aF,aG (by positivity),eO,eG]
    exact eW hc (div_self_le_one _)
   ·rw[yK,tA,lH,gP]
    rcases o.eq_or_lt with l | l
    ·rw[<-l]at n ⊢;linarith
    ·rw[show c/l2 u*l2 u^2=c*l2 u by field_simp];linarith) e he
 exact⟨v,d.1,d.2,j⟩
end P1sec
theorem Fk {W:Vec->ℝ}(a:IsW W)(s:ℝ)(n:ℤ)(F:bL):
 pkQ W s (mT n F)=pkQ W (s/4^n) F:=by
 unfold pkQ
 rw[EG a _ (by norm_num),DT _ (by norm_num)]
 have c:((1/2:ℝ)^n)^2=(4^n)⁻¹:=by
  rw[<-sV,<-zpow_mul,c9,zpow_mul,<-inv_zpow];norm_num
 have b:((2:ℝ)^n)^2=4^n:=by
  rw[<-sV,<-zpow_mul,c9,zpow_mul];norm_num
 rw[bK,bK,c,b,div_div_eq_mul_div]
 ring
theorem Ex (W:Vec->ℝ)(s t:ℝ)(h:1/2<=s)(ht:1/2<=t)(F:bL):
 pkQ W t F<=(1+2*|t-s|)*pkQ W s F:=by
 unfold pkQ
 have b:0<s:=by linarith
 have a:0<t:=by linarith
 have c:=gJ (t-s)
 have g:t<=(1+2*|t-s|)*s:=by nlinarith[iC (t-s),aD c (by linarith:0<=2*s-1)]
 have f:1/t<=(1+2*|t-s|)*(1/s):=by
  rw[mul_one_div,fC a b]
  nlinarith[neg_abs_le (t-s),aD c (by linarith:0<=2*t-1)]
 have e:=aC g (aB (W (bd (1/2) F)))
 have d:=aC f (aB (l2 (bd 2 F)))
 calc
  _=t*W (bd (1/2) F)^2+1/t*l2 (bd 2 F)^2:=by ring
  _<=_:=bC e d
  _=_:=by ring
theorem Eq {W:Vec->ℝ}(E:IsW W)(x:ℕ →₀ ℂ)(hx:eN W x=1):
 ∃t nu:ℝ,1/2<=t/\t<=2/\0<nu/\1/2<=nu^2/\nu<=1 /\
  (∀s:ℝ,0<s->∀F,proj F=x->nu^2<=pkQ W s F) /\
  ∀e:ℝ,0<e->∃F,proj F=x/\pkQ W t F<=nu^2+e:=by
 set S:Set ℝ:={s:ℝ | ∃F:bL,proj F=x/\s=W (bd (1/2) F)^2+l2 (bd 2 F)^2} with I
 have hS1:sInf S=1:=Real.sqrt_eq_one.mp hx
 have f:S.Nonempty:=by
  by_contra D
  rw[p9.mp D,Real.sInf_empty]at hS1
  exact zero_ne_one hS1
 have B:BddBelow S:=⟨0,by rintro _ ⟨F,-,rfl⟩;positivity⟩
 set T:Set ℝ:={r:ℝ | ∃(s:ℝ) (F:bL),(1/2<=s/\s<=2)/\proj F=x/\r=pkQ W s F} with H
 have h:∀r∈T,1/2<=r:=by
  rintro _ ⟨s,F,c,a,rfl⟩
  have L:1<=W (bd (1/2) F)^2+l2 (bd 2 F)^2:=
   hS1.symm.le.trans (tK B ⟨F,a,rfl⟩)
  have K:l2 (bd 2 F)^2/2<=l2 (bd 2 F)^2/s:=
   sN (aB _) (by linarith) c.2
  have J:=aC c.1 (aB (W (bd (1/2) F)))
  unfold pkQ
  linarith
 have j:S⊆T:=by
  rintro _ ⟨F,a,rfl⟩
  exact⟨1,F,by norm_num,a,by simp[pkQ]⟩
 have i:BddBelow T:=⟨1/2,h⟩
 have d:T.Nonempty:=f.mono j
 have m:sInf T<=1:=hS1 ▸ csInf_le_csInf i f j
 have o:1/2<=sInf T:=le_csInf d h
 have b:√(sInf T)^2=sInf T:=a9 (by linarith)
 have A:∀n:ℕ,∃p:ℝ×bL,(1/2<=p.1/\p.1<=2)/\proj p.2=x /\
  pkQ W p.1 p.2<sInf T+1/((n:ℝ)+1):=by
  intro n
  obtain⟨_,⟨s,F,c,a,rfl⟩,z⟩:=vJ d
   (lt_add_of_pos_right (sInf T) (Nat.one_div_pos_of_nat (α:=ℝ) (n:=n)))
  exact⟨(s,F),c,a,z⟩
 choose p g v u using A
 obtain⟨t,ht,ph,q,k⟩:=isCompact_Icc.tendsto_subseq (x:=λn=>(p n).1)
  (s:=Set.Icc (1/2:ℝ) 2) g
 refine⟨t,√(sInf T),ht.1,ht.2,rT.mpr (by linarith),by rw[b];exact o,
  tM.mpr m,?_,?_⟩
 ·intro s c F a
  rw[b]
  obtain⟨n,G,w⟩:=exists_mem_Ico_zpow (x:=2*s) (y:=4) (by linarith) (by norm_num)
  have l:(0:ℝ)<4^n:=by positivity
  rw[zpow_add_one₀ (by norm_num)]at w
  refine tK i ⟨s/4^n,mT (-n) F,⟨?_,?_⟩,by rw[yW,a],?_⟩
  ·rw[iB l];linarith
  ·rw[dF l];linarith
  ·rw[Fk E,zpow_neg,div_inv_eq_mul,kE _ l.ne']
 ·intro e he
  rw[b]
  have l1:Tendsto (λn=>(1+2*|t-(p (ph n)).1|)*(sInf T+1/((ph n:ℝ)+1)))
   atTop (nhds ((1+2*|t-t|)*(sInf T+0))):=
   (((k.const_sub t).abs.const_mul 2).const_add 1).mul
    ((cM.comp q.tendsto_atTop).const_add _)
  rw[jN,abs_zero,mul_zero,d2,d2,bS]at l1
  obtain⟨n,C⟩:=(l1.eventually (qZ (lt_add_of_pos_right (sInf T) he))).exists
  refine⟨(p (ph n)).2,v _,?_⟩
  refine (Ex W _ t (g (ph n)).1 ht.1 _).trans (bD ?_ C.le)
  exact aA (u (ph n)).le (by positivity)
theorem BV (w l t nu:ℝ)(b:0<=w)(g:0<=l)(ht:0<t)
 (h:∀s:ℝ,0<s->nu^2<=s*w+l/s) (d:ℝ) (i:t*w+l/t<=nu^2+d) :
 (t*w-l/t)^2<=(nu^2+d)^2-(nu^2)^2:=by
 have f:discrim w (-nu^2) l<=0:=by
  refine t9 λs=>?_
  rcases le_or_gt s 0 with a | a
  ·nlinarith[aD b (tW s),aD (aB nu) (neg_nonneg.2 a)]
  ·have e:=aA (h s a) a.le
   have c:s*(s*w+l/s)=w*(s*s)+l:=by field_simp
   rw[c]at e
   linarith
 have m:(t*w)*(l/t)=w*l:=by field_simp
 have k:0<=t*w+l/t:=by positivity
 have j:(t*w+l/t)^2<=(nu^2+d)^2:=by gcongr
 unfold discrim at f
 nlinarith
theorem Ew (w l:ℕ->ℝ)(t nu:ℝ)(g:∀n,0<=w n)(i:∀n,0<=l n)(ht:0<t)
 (h:∀n,∀s:ℝ,0<s->nu^2<=s*w n+l n/s)
 (d:∀n:ℕ,t*w n+l n/t<=nu^2+1/((n:ℝ)+1)) :
 Tendsto w atTop (nhds (nu^2/(2*t))) /\
  Tendsto l atTop (nhds (t*nu^2/2)):=by
 have c:=cM (𝕜:=ℝ)
 have f:Tendsto (λn=>t*w n+l n/t) atTop (nhds (nu^2)):=by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le cN ?_ (λn=>h n t ht) d
  simpa using c.const_add (nu^2)
 have j:Tendsto (λn=>(t*w n-l n/t)^2) atTop (nhds 0):=by
  refine wJ (λn=>aB _)
   (λn=>BV (w n) (l n) t nu (g n) (i n) ht (h n) _ (d n)) ?_
  have b:=((c.const_add (nu^2)).pow 2).sub_const ((nu^2)^2)
  rwa [d2,jN]at b
 have e:Tendsto (λn=>t*w n-l n/t) atTop (nhds 0):=by
  have b:=(lW.tendsto 0).comp j
  rw[vK]at b
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 (b.congr λn=>?_)
  exact Real.sqrt_sq_eq_abs _
 constructor
 ·have a:=(f.add e).div_const (2*t)
  rw[d2]at a
  refine a.congr λn=>?_
  field_simp
  ring
 ·have a:=((f.sub e).mul_const t).div_const 2
  rw[mP,c9 (nu^2) t]at a
  refine a.congr λn=>?_
  field_simp
  ring
theorem Ev {V:Type}(D:ℕ->Set V)(S:V->ℝ)(T:V->V->ℝ)(M:ℝ)
 (b:∀n m,n<=m->D m⊆D n) (k:∀n,(D n).Nonempty) (A:∀v,0<=S v)
 (B:∀n,∀v∈D n,S v<=M)
 (s:∀n,∀u∈D n,∀v∈D n,∃z∈D n,T u v=2*S u+2*S v-4*S z)
 (g:∀u v,T u v=T v u) :
 ∃F:ℕ->V,(∀n,F n∈D n)/\∀e:ℝ,0<e->∃N,∀n≥N,∀m≥N,T (F n) (F m)<=e:=by
 let r:ℕ->ℝ:=λn=>sInf (S '' D n)
 have d:∀n,BddBelow (S '' D n):=λn=>⟨0,by rintro _ ⟨v,-,rfl⟩;exact A v⟩
 have w:∀n,∀v∈D n,r n<=S v:=λn v q=>tK (d n) ⟨v,q,rfl⟩
 have x:∀n:ℕ,∃v∈D n,S v<r n+1/((n:ℝ)+1):=by
  intro n
  obtain⟨_,⟨v,q,rfl⟩,h⟩:=Real.lt_sInf_add_pos ((k n).image S)
   (show (0:ℝ)<1/((n:ℝ)+1) by positivity)
  exact⟨v,q,h⟩
 choose F f o using x
 have i:Monotone r:=λn m a=>
  csInf_le_csInf (d n) ((k m).image S) (Set.image_mono (b n m a))
 have j:BddAbove (Set.range r):=by
  refine⟨M,?_⟩
  rintro _ ⟨n,rfl⟩
  exact (w n _ (f n)).trans (B n _ (f n))
 have t:=tendsto_atTop_ciSup i j
 refine⟨F,f,λe he=>?_⟩
 have p:=cM (𝕜:=ℝ)
 obtain⟨N1,y⟩:=j6.1 (t.eventually_const_lt (sub_lt_self _ (show 0<e/4 by positivity)))
 obtain⟨N2,l⟩:=j6.1 (p.eventually_lt_const (show 0<e/8 by positivity))
 have key:∀n m,max N1 N2<=n->n<=m->T (F n) (F m)<=e:=by
  intro n m c a
  obtain⟨z,p,C⟩:=s n _ (f n) _ (b n m a (f m))
  have a1:=w n z p
  have a2:=y n (le_of_max_le_left c)
  have a3:=l n (rH c)
  have a4:=l m ((rH c).trans a)
  have a5:=le_ciSup j m
  have a6:=o n
  have a7:=o m
  linarith
 refine⟨max N1 N2,λn c m hm=>?_⟩
 rcases m1 n m with h | h
 ·exact key n m c h
 ·rw[g]
  exact key m n hm h
theorem BN (u v:Vec):l2 (u-v)^2=2*l2 u^2+2*l2 v^2-l2 (u+v)^2:=by
 have c:u-v=u+(-1:ℂ)•v:=by
  ext i s
  simp[uX]
 have b:pF (u-v)=pF u-pF v:=by
  rw[c,c6,aY,wM,uX]
 have a:=rA ℂ (pF u) (pF v)
 rw[<-b,<-c6]at a
 simp only[pE]at a
 linarith
theorem BX (r:ℝ)(F G:bL):bd r F-bd r G=bd r (F-G):=by
 have b:F=(F-G)+G:=by ext i k;simp
 have a:bd r F=bd r (F-G)+bd r G:=by rw[<-oT,<-b]
 rw[a]
 ext i s
 simp
theorem DI {W:Vec->ℝ}(d:IsW W)(b:ℕ)(u:Vec)(a:∀i,u i≠0->i<b):
 W u<=2*b*l2 u:=by
 have f:u.support⊆range b:=λi c=>aS.2 (a i (aM.1 c))
 have e:(u.support.card:ℝ)<=b:=by
  exact_mod_cast (jW f).trans (eF b).le
 have h:∑i∈u.support,n2 (u i)<=u.support.card*l2 u:=by
  rw[<-bA]
  exact dW _ _ _ λi _=>kO u i
 have g:=aC e (fI u)
 linarith[d.le u]
theorem CR {W:Vec->ℝ}(c:IsW W)(a b:ℕ)(F:Vec):W (cut a b F)<=W F:=by
 have d:cut a b F=cut a (max a b) F:=by
  ext1 i
  rw[mW,mW]
  congr 1
  exact propext (by omega)
 rw[d]
 exact yB c a _ (jE _ _) F
theorem CS {W:Vec->ℝ}(a:IsW W)(t:ℝ)(ht:0<t)(F G:bL):
 pkQ W t ((1/2:ℂ)•(F+G))<=(pkQ W t F+pkQ W t G)/2:=by
 have b:‖(1/2:ℂ)‖=1/2:=by norm_num
 have a1:=a.add (bd (1/2) F) (bd (1/2) G)
 have a2:=zZ (bd 2 F) (bd 2 G)
 have b1:=fL a (bd (1/2) F+bd (1/2) G)
 have b2:=fI (bd 2 F+bd 2 G)
 unfold pkQ
 rw[kC,kC,a.smul,nB,oT,oT,b]
 have c1:(1/2*W (bd (1/2) F+bd (1/2) G))^2<=(W (bd (1/2) F)^2+W (bd (1/2) G)^2)/2:=by
  nlinarith[aB (W (bd (1/2) F)-W (bd (1/2) G))]
 have c2:(1/2*l2 (bd 2 F+bd 2 G))^2<=(l2 (bd 2 F)^2+l2 (bd 2 G)^2)/2:=by
  nlinarith[aB (l2 (bd 2 F)-l2 (bd 2 G))]
 calc
  _<=t*((W (bd (1/2) F)^2+W (bd (1/2) G)^2)/2)+(l2 (bd 2 F)^2+l2 (bd 2 G)^2)/2/t:=by
   gcongr
  _=_:=by ring
theorem CP {W:Vec->ℝ}(j:IsW W)(x:ℕ →₀ ℂ)(a b:ℕ)(y:d0 a b x=x)(t nu:ℝ)
 (ht:1/2<=t) (M:t<=2) (v:0<nu) (u:nu<=1)
 (L:∀s:ℝ,0<s->∀F,proj F=x->nu^2<=pkQ W s F)
 (K:∀e:ℝ,0<e->∃F,proj F=x/\pkQ W t F<=nu^2+e) :
 ∃F:ℕ->bL,(∀n,proj (F n)=x)/\(∀n i,F n i≠0->a<=i/\i<b) /\
  Tendsto (λn=>W (bd (1/2) (F n))^2) atTop (nhds (nu^2/(2*t))) /\
  Tendsto (λn=>l2 (bd 2 (F n))^2) atTop (nhds (t*nu^2/2)) /\
  ∀e:ℝ,0<e->∃N,∀n≥N,∀m≥N,
   W (bd (1/2) (F n)-bd (1/2) (F m))<=e/\l2 (bd 2 (F n)-bd 2 (F m))<=e:=by
 have q:0<t:=by linarith
 let D:ℕ->Set bL:=λn=>{F | proj F=x/\(∀i,F i≠0->a<=i/\i<b) /\
  pkQ W t F<=nu^2+1/((n:ℝ)+1)}
 let S:bL->ℝ:=λF=>l2 (bd (1/2) F)^2+l2 (bd 2 F)^2
 let T:bL->bL->ℝ:=λF G=>l2 (bd (1/2) F-bd (1/2) G)^2+l2 (bd 2 F-bd 2 G)^2
 have o:∀F G:bL,T F G=2*S F+2*S G-4*S ((1/2:ℂ)•(F+G)):=by
  intro F G
  have w:‖(1/2:ℂ)‖=1/2:=by norm_num
  simp only[S,T,BN,kC,nB,oT,w]
  ring
 have p:∃F:ℕ->bL,(∀n,F n∈D n)/\∀e:ℝ,0<e->∃N,∀n≥N,∀m≥N,T (F n) (F m)<=e:=by
  refine Ev D S T 8 ?_ ?_ ?_ ?_ ?_ ?_
  ·rintro n m O G ⟨g1,g2,g3⟩
   refine⟨g1,g2,g3.trans ?_⟩
   gcongr
  ·intro n
   obtain⟨G,hG,C⟩:=K (1/((n:ℝ)+1)) (by positivity)
   refine⟨oR a b G,?_,?_,?_⟩
   ·rw[sX,hG,y]
   ·intro i f
    rw[rO]at f
    by_contra c
    exact f (if_neg c)
   ·refine bD ?_ C
    unfold pkQ
    rw[nC,nC]
    have:=fL j (cut a b (bd (1/2) G))
    have:=fI (cut a b (bd 2 G))
    have:=CR j a b (bd (1/2) G)
    have:=zY a b (bd 2 G)
    gcongr
  ·intro G
   positivity
  ·rintro n G ⟨-,-,g3⟩
   have c1:1/((n:ℝ)+1)<=1:=by
    rw[eE (by positivity)]
    linarith[(b9 n:(0:ℝ)<=n)]
   have c2:l2 (bd (1/2) G)^2<=W (bd (1/2) G)^2:=
    aI (fI _) (j.l2le _) 2
   have c3:1/2*W (bd (1/2) G)^2<=t*W (bd (1/2) G)^2:=by gcongr
   have c4:l2 (bd 2 G)^2/2<=l2 (bd 2 G)^2/t:=by gcongr
   have c5:nu^2<=1:=uF v.le u
   unfold pkQ at g3
   change l2 (bd (1/2) G)^2+l2 (bd 2 G)^2<=8
   linarith
  ·rintro n G ⟨g1,g2,g3⟩ H ⟨k1,k2,k3⟩
   refine⟨_,⟨?_,?_,(CS j t q G H).trans (by linarith)⟩,o G H⟩
   ·rw[wR,xV,g1,k1]
    ext i
    simp
    ring
   ·intro i f
    by_contra c
    apply f
    have e1:G i=0:=by_contra λh=>c (g2 i h)
    have e2:H i=0:=by_contra λh=>c (k2 i h)
    simp[e1,e2]
  ·intro G H
   change l2 _^2+l2 _^2=l2 _^2+l2 _^2
   simp only[BN,v7 (bd (1/2) G),v7 (bd 2 G)]
   ring
 obtain⟨F,l,I⟩:=p
 have g:=Ew (λn=>W (bd (1/2) (F n))^2) (λn=>l2 (bd 2 (F n))^2) t nu
  (λn=>aB _) (λn=>aB _) q (λn s A=>L s A _ (l n).1) (λn=>(l n).2.2)
 refine⟨F,λn=>(l n).1,λn=>(l n).2.1,g.1,g.2,λe he=>?_⟩
 set d:ℝ:=e/(2*b+1) with B
 have r:0<d:=by positivity
 have P:(2*b+1)*d=e:=by rw[B];field_simp
 have Q:0<=2*(b:ℝ)*d:=by positivity
 obtain⟨N,E⟩:=I (d^2) (by positivity)
 refine⟨N,λn w m hm=>?_⟩
 have Y:l2 (bd (1/2) (F n)-bd (1/2) (F m))^2+l2 (bd 2 (F n)-bd 2 (F m))^2<=d^2:=
  E n w m hm
 have X:l2 (bd (1/2) (F n)-bd (1/2) (F m))<=d:=
  le_of_sq_le_sq (by nlinarith[aB (l2 (bd 2 (F n)-bd 2 (F m)))]) r.le
 have V:l2 (bd 2 (F n)-bd 2 (F m))<=d:=
  le_of_sq_le_sq (by nlinarith[aB (l2 (bd (1/2) (F n)-bd (1/2) (F m)))]) r.le
 have U:=DI j b (bd (1/2) (F n)-bd (1/2) (F m)) (by
  intro i f
  by_contra c
  have z:∀k,F k i=0:=λk=>by
   by_contra J
   exact c ((l k).2.1 i J).2
  apply f
  rw[BX,iA,i6,z,z]
  simp[bdr])
 have R:2*(b:ℝ)*l2 (bd (1/2) (F n)-bd (1/2) (F m))<=2*b*d:=by gcongr
 constructor<;>linarith
theorem E5 {V:Type}[AddCommGroup V][Module ℂ V](p:Seminorm ℂ V)(M:Submodule ℂ V)(x:V)
 (nu:ℝ) (e:0<nu) (h:∀m∈M,nu<=p (x+m)) :
 ∃L:V →ₗ[ℂ] ℂ,(∀v,‖L v‖<=p v)/\(∀m∈M,L m=0)/\L x=nu:=by
 let _:=p.toAddGroupSeminorm.toSeminormedAddCommGroup
 let _:NormedSpace ℂ V:={ norm_smul_le:=λc v=>(map_smul_eq_mul p c v).le }
 have d:nu<=‖M.mkQ x‖:=by
  by_contra hc
  obtain⟨m,hm,f⟩:=QuotientAddGroup.norm_lt_iff.1 (not_le.1 hc)
  have b:=h (m-x) ((o0 M).1 hm)
  rw[add_sub_cancel]at b
  exact absurd f (not_lt.2 b)
 have a:0<‖M.mkQ x‖:=e.trans_le d
 obtain⟨g,j,i⟩:=exists_dual_vector ℂ (M.mkQ x) a.ne'
 refine⟨((nu/‖M.mkQ x‖:ℝ):ℂ)•(g.toLinearMap ∘ₗ M.mkQ),λv=>?_,λm hm=>?_,?_⟩
 ·have b:‖g (M.mkQ v)‖<=p v:=by
   have:=g.le_opNorm (M.mkQ v)
   rw[j,bS]at this
   exact this.trans (p8 M v)
  have l:nu/‖M.mkQ x‖<=1:=(eE a).2 d
  show ‖((nu/‖M.mkQ x‖:ℝ):ℂ)*g (M.mkQ v)‖<=p v
  rw[d1,aF,aG (by positivity)]
  exact (bW (aH _) l).trans b
 ·show ((nu/‖M.mkQ x‖:ℝ):ℂ)*g (M.mkQ m)=0
  have k:M.mkQ m=0:=(kW M).2 hm
  rw[k,eR,mul_zero]
 ·show ((nu/‖M.mkQ x‖:ℝ):ℂ)*g (M.mkQ x)=nu
  rw[i]
  exact (cJ _ _).symm.trans (cD _ (kE _ a.ne'))
theorem DH {U V:Type}[AddCommGroup U][Module ℂ U][AddCommGroup V][Module ℂ V](f:U →ₗ[ℂ] ℂ)
 (g:V →ₗ[ℂ] ℂ) (p:U->ℝ) (q:V->ℝ) (b:∀u,0<=p u) (l:∀v,0<=q v)
 (i:∀(c:ℂ) u,p (c•u)=‖c‖*p u) (e:∀(c:ℂ) v,q (c•v)=‖c‖*q v)
 (h:∀u v,‖f u+g v‖^2<=p u^2+q v^2) :
 ∃A B:ℝ,0<=A/\0<=B/\A^2+B^2<=1/\(∀u,‖f u‖<=A*p u)/\∀v,‖g v‖<=B*q v:=by
 have hp0:p 0=0:=by simpa using i 0 0
 have o:q 0=0:=by simpa using e 0 0
 have w:∀u,‖f u‖<=p u:=λu=>by
  have:=h u 0
  rw[eR,d2,o]at this
  exact aU (by linarith) (b u) |>.2
 have s:∀v,‖g v‖<=q v:=λv=>by
  have:=h 0 v
  rw[eR,dM,hp0]at this
  exact aU (by linarith) (l v) |>.2
 have D:∀u v,‖f u‖^2*q v^2+‖g v‖^2*p u^2<=p u^2*q v^2:=by
  intro u v
  have C:=h ((star (f u)*((q v^2:ℝ):ℂ))•u) ((star (g v)*((p u^2:ℝ):ℂ))•v)
  have z:star (f u)*((q v^2:ℝ):ℂ)*f u+star (g v)*((p u^2:ℝ):ℂ)*g v =
   ((‖f u‖^2*q v^2+‖g v‖^2*p u^2:ℝ):ℂ):=by
   have e1:=kZ (f u)
   have e2:=kZ (g v)
   rw[oN]
   push_cast
   rw[<-e1,<-e2]
   ring
  rw[aY,aY,aO,aO,z,i,e,aF,dV,sq_abs,
   d1,d1,wL,wL,aF,aF,
   aG (aB _),aG (aB _)]at C
  by_contra hc
  have y:0<=p u^2*q v^2:=by positivity
  have I:=j1 (not_le.1 hc) (y.trans_lt (not_le.1 hc))
  nlinarith
 set r:U->ℝ:=λu=>‖f u‖/p u with n
 have d:∀u,r u<=1:=λu=>kY (w u) (b u)
 have j:BddAbove (Set.range r):=⟨1,by rintro _ ⟨u,rfl⟩;exact d u⟩
 have k:0<=⨆ u,r u:=(eD (aH _) (b 0)).trans (le_ciSup j 0)
 have G:(⨆ u,r u)<=1:=ciSup_le d
 have hB:0<=1-(⨆ u,r u)^2:=by nlinarith
 refine⟨⨆ u,r u,√(1-(⨆ u,r u)^2),k,aQ _,?_,λu=>?_,λv=>?_⟩
 ·rw[a9 hB];linarith
 ·rcases (b u).eq_or_lt with a | a
  ·have:=w u
   rw[<-a]at this ⊢
   simpa using this
  ·exact (dF a).1 (le_ciSup j u)
 ·rcases (l v).eq_or_lt with a | a
  ·have:=s v
   rw[<-a]at this ⊢
   simpa using this
  ·rw[<-dF a]
   have E:‖g v‖/q v<=1:=kY (s v) (l v)
   have F:0<=‖g v‖/q v:=by positivity
   have x:(⨆ u,r u)<=√(1-(‖g v‖/q v)^2):=by
    refine ciSup_le λu=>b8 ?_
    rcases (b u).eq_or_lt with m | m
    ·simp only[n,<-m,div_zero]
     nlinarith
    ·have H:=D u v
     simp only[n,mG]
     rw[rX,div_add_div _ _ (by positivity) (by positivity),eE (by positivity)]
     linarith
   have t:=aI k x 2
   rw[a9 (by nlinarith)]at t
   exact b8 (by linarith)
theorem Eu {X U V Z:Type}[AddCommGroup X][Module ℂ X][AddCommGroup U][Module ℂ U][AddCommGroup V]
 [Module ℂ V] [AddCommGroup Z] [Module ℂ Z] (b1:X →ₗ[ℂ] U) (b2:X →ₗ[ℂ] V) (π:X →ₗ[ℂ] Z)
 (b:Surjective π) (p:U->ℝ) (q:V->ℝ) (hp0:∀u,0<=p u) (e:∀v,0<=q v)
 (k:∀u u',p (u+u')<=p u+p u') (j:∀v v',q (v+v')<=q v+q v')
 (f:∀(c:ℂ) u,p (c•u)=‖c‖*p u) (d:∀(c:ℂ) v,q (c•v)=‖c‖*q v) (x:Z) (nu:ℝ)
 (l:0<nu) (I:∀F,π F=x->nu^2<=p (b1 F)^2+q (b2 F)^2) :
 ∃(φ1:U →ₗ[ℂ] ℂ) (φ2:V →ₗ[ℂ] ℂ) (Y:Z →ₗ[ℂ] ℂ) (A B:ℝ),0<=A/\0<=B/\A^2+B^2<=1 /\
  (∀u,‖φ1 u‖<=A*p u)/\(∀v,‖φ2 v‖<=B*q v) /\
  (∀F,φ1 (b1 F)+φ2 (b2 F)=Y (π F))/\Y x=nu:=by
 let N:Seminorm ℂ (U×V):=Seminorm.of (λz:U×V=>√(p z.1^2+q z.2^2))
  (λy z:U×V=>by
   have h:=u5 (Finset.univ:Finset (Fin 2)) ![p y.1,q y.2] ![p z.1,q z.2]
    ![p (y.1+z.1),q (y.2+z.2)]
    (by intro i _;fin_cases i<;>[exact hp0 _;exact e _])
    (by intro i _;fin_cases i<;>[exact k _ _;exact j _ _])
   simpa [Fin.sum_univ_two] using h)
  (λ(c:ℂ) (z:U×V)=>by
   simp only[Prod.smul_fst,Prod.smul_snd,f,d]
   rw[<-cX (aH c),<-gT (aB _),cX (aH c)]
   congr 1;ring)
 have n:∀z:U×V,N z=√(p z.1^2+q z.2^2):=λ_=>rfl
 obtain⟨F0,g⟩:=b x
 obtain⟨L,s,r,o⟩:=E5 N ((LinearMap.ker π).map (b1.prod b2)) (b1.prod b2 F0) nu l (by
  rintro _ ⟨F,H,rfl⟩
  rw[<-c6,n]
  refine b8 (I _ ?_)
  rw[c6,i5.1 H,d2,g])
 obtain⟨S,G⟩:=LinearMap.exists_rightInverse_of_surjective π (uR.2 b)
 have m:∀F,L (b1.prod b2 F)=L (b1.prod b2 (S (π F))):=λF=>by
  rw[<-jD,<-d4,<-d4]
  refine r _ ⟨_,?_,rfl⟩
  have:=LinearMap.congr_fun G (π F)
  simp only[LinearMap.comp_apply,LinearMap.id_apply]at this
  show _∈LinearMap.ker π
  rw[i5,d4,this,jN]
 have a:∀u v,L (u,0)+L (0,v)=L (u,v):=λu v=>by rw[<-c6];simp
 obtain⟨A,B,hA,hB,t,E,D⟩:=DH (L ∘ₗ LinearMap.inl ℂ U V) (L ∘ₗ LinearMap.inr ℂ U V)
  p q hp0 e f d (λu v=>by
   have C:=s (u,v)
   rw[n]at C
   have w:=aI (aH _) C 2
   rw[a9 (by positivity)]at w
   simpa only[LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,a] using w)
 refine⟨_,_,L ∘ₗ b1.prod b2 ∘ₗ S,A,B,hA,hB,t,E,D,λF=>?_,?_⟩
 ·simp only[LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,a]
  exact m F
 ·simp only[LinearMap.comp_apply]
  rw[<-g,<-m,o]
theorem Fj {W:Vec->ℝ}(e:IsW W)(x:ℕ →₀ ℂ)(t nu:ℝ)(ht:0<t)(g:0<nu)
 (k:∀F,proj F=x->nu^2<=pkQ W t F) (hx:∃F,proj F=x) :
 ∃(φ1 φ2:Vec →ₗ[ℂ] ℂ) (Y:(ℕ →₀ ℂ) →ₗ[ℂ] ℂ) (A B:ℝ),0<=A/\0<=B/\A^2+B^2<=1 /\
  (∀u,‖φ1 u‖<=A*(√t*W u))/\(∀v,‖φ2 v‖<=B*(l2 v/√t)) /\
  (∀F,φ1 (bd (1/2) F)+φ2 (bd 2 F)=Y (proj F))/\Y x=nu:=by
 have _:=hx
 have f:∀u,0<=W u:=λu=>(c8 u).trans (e.l2le u)
 have j:∀(c:ℂ) v,l2 (c•v)=‖c‖*l2 v:=λc v=>by
  have:=zX c 1 (λ_=>by simp) v
  rwa [show v.mapRange (λa=>(1:aT)*a) (mul_zero 1)=v by ext1 i;simp]at this
 have b:0<√t:=rT.2 ht
 have h:=Eu (wT (1/2)) (wT 2) vU
  (λx=>(wQ x).imp λF d=>(eX F).trans d)
  (λu=>√t*W u) (λv=>l2 v/√t) (λu=>aD b.le (f u))
  (λv=>eD (c8 v) b.le)
  (λu v=>by rw[<-nA];exact aA (e.add u v) b.le)
  (λu v=>by rw[<-add_div];exact mA (wY u v) b.le)
  (λc u=>by rw[e.smul];ring) (λc v=>by rw[j];ring) x nu g
  (λF d=>by
   rw[eX]at d
   rw[iF,iF,bK,mG,a9 ht.le]
   exact k F d)
 simpa only[iF,eX] using h
lemma Et (n:ℤ):∫s,fourier (T:=(1:ℝ)) n s ∂haarAddCircle=if n=0 then 1 else 0:=by
 split_ifs with a
 ·subst a;simp
 ·exact integral_eq_zero_of_add_right_eq_neg (μ:=haarAddCircle)
   (fourier_add_half_inv_index a sS)
lemma BM (R:aT):∃L:aT →L[ℂ] ℂ,∀g,L g=∫s,g s*R s ∂haarAddCircle:=by
 have a:∀g:aT,Integrable (λs=>g s*R s) (haarAddCircle (T:=(1:ℝ))):=λg=>
  (g*R).continuous.integrable_of_hasCompactSupport (aW _)
 refine⟨LinearMap.mkContinuous
  {
   toFun:=λg=>∫s,g s*R s ∂haarAddCircle
   map_add':=λf g=>?_
   map_smul':=λc g=>?_ } ‖R‖ λg=>?_,λg=>rfl⟩
 ·rw[<-integral_add (a f) (a g)]
  exact integral_congr_ae (aX λs=>by simp[oX])
 ·rw[lU,aO,<-integral_const_mul]
  exact integral_congr_ae (aX λs=>by simp[dI])
 ·have h:=norm_integral_le_of_norm_le_const (μ:=haarAddCircle (T:=(1:ℝ)))
   (f:=λs=>g s*R s) (C:=‖R‖*‖g‖) (aX λs=>by
    rw[d1,c9]
    exact cB (R.norm_coe_le_norm s) (g.norm_coe_le_norm s) (aH _) (aH _))
  simpa using h
def mK (k:ℤ):ℂ:=1/((2:ℂ)^k+2^(-k))
lemma zV (k:ℤ):mK (-k)=mK k:=by unfold mK;rw[neg_neg,v7]
lemma DG (n:ℕ):‖mK n‖<=(1/2)^n:=by
 have a:mK n=((1/((2:ℝ)^n+(2^n)⁻¹):ℝ):ℂ):=by unfold mK;push_cast;simp
 rw[a,aF,aG (by positivity),mD]
 exact eH (by positivity) (by linarith[iD.2 (pow_nonneg (zero_le_two (α:=ℝ)) n)])
lemma Es: Summable λk:ℤ=>mK k•(fourier (T:=(1:ℝ)) k:aT):=by
 refine Summable.of_norm ?_
 have h:∀k:ℤ,‖mK k•(fourier (T:=(1:ℝ)) k:aT)‖=‖mK k‖:=λk=>by
  rw[bY,fourier_norm,gZ]
 simp only[h]
 have a:Summable λn:ℕ=>‖mK n‖:=
  fJ (λ_=>aH _) DG
   (k0 (by norm_num) (by norm_num))
 exact uP a (by simpa only[zV] using a)
theorem FV: ∃R:aT,∀m:ℤ,
 ∫s,fourier (T:=(1:ℝ)) m s*R s ∂haarAddCircle=1/((2:ℂ)^m+2^(-m)):=by
 refine⟨∑' k:ℤ,mK k•(fourier (T:=(1:ℝ)) k:aT),λm=>?_⟩
 obtain⟨L,a⟩:=BM (fourier m)
 have b:∀k:ℤ,L (mK k•(fourier (T:=(1:ℝ)) k:aT))=if k=-m then mK m else 0:=by
  intro k
  rw[aY,a]
  simp only[<-uO]
  rw[Et,aO]
  by_cases hk:k=-m
  ·rw[if_pos (by omega),if_pos hk,hk,zV,gZ]
  ·rw[if_neg (by omega),if_neg hk,mul_zero]
 calc
  _=L (∑' k:ℤ,mK k•(fourier (T:=(1:ℝ)) k:aT)):=by
   rw[a];simp only[c9]
  _=_:=by rw[L.map_tsum Es];simp only[b];rw[tsum_ite_eq];rfl
lemma AC (ρ:aT →ₗ[ℂ] ℂ)(c:ℝ)(a:∀(g:aT) (C:ℝ),(∀s,‖g s‖<=C)->‖ρ g‖<=c*C)
 (k:ρ 1=c) (hc:0<c) (g:aT) (b:∀s,(g s).im=0):(ρ g).im=0:=by
 have key:∀r:ℝ,((ρ g).im+r*c)^2<=c^2*(‖g‖^2+r^2):=by
  intro r
  have e:=a (g+((r:ℂ)*Complex.I)•1) (√(‖g‖^2+r^2)) λs=>by
   refine b8 ?_
   have j:=aI (aH _) (g.norm_coe_le_norm s) 2
   rw[Complex.sq_norm,Complex.normSq_apply,b s]at j
   rw[Complex.sq_norm,Complex.normSq_apply]
   simp[b s]
   nlinarith
  rw[c6,aY,k]at e
  have d:=(Complex.abs_im_le_norm _).trans e
  have i:(ρ g+((r:ℂ)*Complex.I)•(c:ℂ)).im=(ρ g).im+r*c:=by simp
  rw[i]at d
  have f:=aI (gJ _) d 2
  rwa [sq_abs,bK,a9 (by positivity)]at f
 by_contra h
 have n:=key ((c^2*‖g‖^2)/(2*c*(ρ g).im))
 have m:2*(ρ g).im*((c^2*‖g‖^2)/(2*c*(ρ g).im)*c)=c^2*‖g‖^2:=by
  field_simp
 have l:0<(ρ g).im^2:=by positivity
 nlinarith
lemma AE (ρ:aT →ₗ[ℂ] ℂ)(c:ℝ)(d:∀(g:aT) (C:ℝ),(∀s,‖g s‖<=C)->‖ρ g‖<=c*C)
 (e:ρ 1=c) (hc:0<c) (m:ℤ) :
 ρ (fourier (T:=(1:ℝ)) (-m))=(starRingEnd ℂ) (ρ (fourier (T:=(1:ℝ)) m)):=by
 have a:=AC ρ c d e hc (fourier m+fourier (-m)) λs=>by
  rw[d3,fourier_neg];simp
 have b:=AC ρ c d e hc (Complex.I•(fourier m-fourier (-m))) λs=>by
  rw[bG,gU,fourier_neg];simp
 rw[c6,Complex.add_im]at a
 rw[aY,d4,aO,Complex.I_mul_im,qU]at b
 apply uU
 ·rw[Complex.conj_re];linarith
 ·rw[Complex.conj_im];linarith
lemma AD (x y:ℂ)(c:ℝ)(hx:‖x‖<=c)(b:‖y‖<=c)(h:x+y=2*c):x=c:=by
 have i:=(eP x).trans hx
 have g:=(eP y).trans b
 have f:=cD Complex.re h
 simp at f
 have a:x.re=c:=by linarith
 have e:=aI (aH _) hx 2
 rw[Complex.sq_norm,Complex.normSq_apply,a]at e
 have d:x.im=0:=by nlinarith[tW x.im]
 exact uU (by simpa using a) (by simpa using d)
theorem CO (ρ σ:aT →ₗ[ℂ] ℂ)(nu:ℝ)(z:0<nu)
 (a:∀(g:aT) (C:ℝ),(∀s,‖g s‖<=C)->‖ρ g‖<=nu/2*C)
 (d:∀(g:aT) (C:ℝ),(∀s,‖g s‖<=C)->‖σ g‖<=nu/2*C)
 (hm:∀m:ℤ,(2:ℂ)^(-m)*ρ (fourier (T:=(1:ℝ)) m)+2^m*σ (fourier (T:=(1:ℝ)) m)=nu)
 (R:aT) (u:∀m:ℤ,
  ∫s,fourier (T:=(1:ℝ)) m s*R s ∂haarAddCircle=1/((2:ℂ)^m+2^(-m))) (g:aT) :
 ρ g=nu*∫s,g s*R s ∂haarAddCircle:=by
 have e1:(fourier (T:=(1:ℝ)) 0:aT)=1:=by ext s;simp
 have c:=hm 0
 rw[e1]at c
 simp only[neg_zero,zpow_zero,bS]at c
 have b1:‖ρ 1‖<=nu/2:=by simpa using a 1 1 λs=>by simp
 have b2:‖σ 1‖<=nu/2:=by simpa using d 1 1 λs=>by simp
 have r1:ρ 1=((nu/2:ℝ):ℂ):=AD _ _ _ b1 b2 (by rw[c];push_cast;ring)
 have s1:σ 1=((nu/2:ℝ):ℂ):=AD _ _ _ b2 b1 (by rw[v7,c];push_cast;ring)
 have t:∀m:ℤ,ρ (fourier (T:=(1:ℝ)) m)=nu*(1/((2:ℂ)^m+2^(-m))):=by
  intro m
  by_cases e:m=0
  ·subst e;rw[e1,r1];push_cast;norm_num;ring
  have j:=hm m
  have b:=cD (starRingEnd ℂ) (hm (-m))
  rw[AE ρ _ a r1 (by positivity),AE σ _ d s1 (by positivity)]at b
  simp only[c6,map_mul,map_zpow₀,Complex.conj_conj,Complex.conj_ofReal,neg_neg,map_ofNat]at b
  obtain⟨q,f⟩:∃q:ℝ,q=(2:ℝ)^m:=⟨_,rfl⟩
  have n:0<q:=by rw[f];positivity
  have l:q≠1:=by
   rw[f];intro h
   exact e ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).1 h)
  have k:(2:ℂ)^m=q:=by rw[f];push_cast;rfl
  have A:(q:ℂ)≠0:=by exact_mod_cast n.ne'
  have p:(q:ℂ)^2-1≠0:=by
   have:q^2-1≠0:=by
    intro h
    exact l (by nlinarith[tW (q-1)])
   exact_mod_cast this
  have o:(q:ℂ)^2+1≠0:=by
   have:q^2+1≠0:=by positivity
   exact_mod_cast this
  rw[zpow_neg,k]at j b ⊢
  generalize ρ (fourier (T:=(1:ℝ)) m)=x at *
  generalize σ (fourier (T:=(1:ℝ)) m)=y at *
  have w:x*((q:ℂ)^2+1)=nu*q:=by
   field_simp at j b
   refine mul_left_cancel₀ p ?_
   linear_combination (q:ℂ)^2*b-j
  have v:(q:ℂ)+(q:ℂ)⁻¹=(q^2+1)/q:=by field_simp
  rw[v,one_div_div,<-eG,eq_div_iff o,w]
 obtain⟨L,r⟩:=BM R
 have i:ρ.mkContinuous (nu/2) (λg=>a g _ g.norm_coe_le_norm)=(nu:ℂ)•L:=by
  refine ContinuousLinearMap.ext_on (s:=Set.range (fourier (T:=(1:ℝ)))) ?_ ?_
  ·exact Submodule.dense_iff_topologicalClosure_eq_top.2 span_fourier_closure_eq_top
  ·rintro _ ⟨m,rfl⟩
   rw[LinearMap.mkContinuous_apply,t,_root_.smul_apply,r,u,aO]
 have:=cD (λT:aT →L[ℂ] ℂ=>T g) i
 simpa only[LinearMap.mkContinuous_apply,_root_.smul_apply,r,aO] using this
theorem E4 (g:aT)(C:ℝ)(v:Vec)(c:∀s,‖g s‖<=C):l2 (pkM g v)<=C*l2 v:=by
 have d:0<=C:=(aH _).trans (c 0)
 have b:∀a:aT,Integrable (λt=>‖a t‖^2) haarAddCircle:=λa=>
  (by fun_prop:Continuous λt=>‖a t‖^2).integrable_of_hasCompactSupport
   (aW _)
 have e:∀a:aT,n2 (g*a)^2<=C^2*n2 a^2:=by
  intro a
  rw[n2,n2,a9 (integral_nonneg λt=>by positivity),
   a9 (integral_nonneg λt=>by positivity),<-integral_const_mul]
  refine integral_mono (b (g*a)) ((b a).const_mul _) λt=>?_
  simp only[cC,d1,bK]
  gcongr
  exact c t
 rw[yA (pkM g v) v.support eL]
 refine b7.mpr ⟨aD d (fI v),?_⟩
 rw[bK,DW,aV]
 exact aK λi _=>e (v i)
theorem BL (S:Vec->ℝ)(φ:Vec →ₗ[ℂ] ℂ)(K L:ℝ)(o:0<=K)(j:∀u,‖φ u‖<=K*S u)
 (l:∀(g:aT) (C:ℝ) u,(∀s,‖g s‖<=C)->S (pkM g u)<=C*S u) (u:ℕ->Vec)
 (q:∀e:ℝ,0<e->∃N,∀n≥N,∀m≥N,S (u n-u m)<=e)
 (t:Tendsto (λn=>S (u n)) atTop (nhds L)) :
 ∃ρ:aT →ₗ[ℂ] ℂ,(∀g,Tendsto (λn=>φ (pkM g (u n))) atTop (nhds (ρ g))) /\
  (∀(g:aT) (C:ℝ),(∀s,‖g s‖<=C)->‖ρ g‖<=K*L*C) /\
  ∀e:ℝ,0<e->∃N,∀n≥N,∀g:aT,(∀s,‖g s‖<=1)->‖φ (pkM g (u n))-ρ g‖<=e:=by
 have k:∀e:ℝ,0<e->∃N,∀n≥N,∀m≥N,∀(g:aT) (C:ℝ),(∀s,‖g s‖<=C) ->
  ‖φ (pkM g (u n))-φ (pkM g (u m))‖<=C*e:=by
  intro e he
  obtain⟨N,d⟩:=q (e/(K+1)) (by positivity)
  refine⟨N,λn b m hm g C a=>?_⟩
  have p:0<=C:=(aH _).trans (a 0)
  have x:pkM g (u n)-pkM g (u m)=pkM g (u n-u m):=by
   ext i:1
   simp[pkM,m9]
  rw[<-d4,x]
  refine ((j _).trans (aA ((l g C _ a).trans
   (aA (d n b m hm) p)) o)).trans ?_
  have w:K*(e/(K+1))<=e:=by
   rw[<-eG,dF (by positivity)]
   nlinarith
  nlinarith[aA w p]
 let T:ℕ->aT →ₗ[ℂ] ℂ:=λn=>
  {
   toFun:=λg=>φ (pkM g (u n))
   map_add':=λg h=>by
    rw[<-c6]
    congr 1
    ext i:1
    simp[pkM,oX]
   map_smul':=λc g=>by
    rw[lU,<-aY]
    congr 1
    ext i:1
    exact jI c g (u n i) }
 have hc:∀g:aT,CauchySeq (λn=>φ (pkM g (u n))):=by
  intro g
  rw[eT]
  intro e he
  obtain⟨N,d⟩:=k (e/(2*(‖g‖+1))) (by positivity)
  refine⟨N,λm hm n b=>?_⟩
  rw[bX]
  refine (d m hm n b g (‖g‖+1) (λs=>(g.norm_coe_le_norm s).trans (by linarith))).trans_lt ?_
  have y:(‖g‖+1)*(e/(2*(‖g‖+1)))=e/2:=by
   have:‖g‖+1≠0:=by positivity
   field_simp
  linarith
 choose r f using λg=>d7 (hc g)
 refine⟨linearMapOfTendsto r T (o6.2 f),f,?_,?_⟩
 ·intro g C a
  refine jS (f g).norm ((t.const_mul K).mul_const C)
   (aX λn=>?_)
  have v:=(j (pkM g (u n))).trans (aA (l g C _ a) o)
  calc
   _<=_:=v
   _=_:=by ring
 ·intro e he
  obtain⟨N,d⟩:=k e he
  refine⟨N,λn b g a=>?_⟩
  refine oB ((cN.sub (f g)).norm)
   (j6.2 ⟨N,λm hm=>?_⟩)
  simpa using d n b m hm g 1 a
theorem E3 {W:Vec->ℝ}(l:IsW W)(x:ℕ →₀ ℂ)(t nu:ℝ)(ht:0<t)(b:0<nu)(F:ℕ->bL)
 (L:∀n,proj (F n)=x)
 (y:Tendsto (λn=>W (bd (1/2) (F n))^2) atTop (nhds (nu^2/(2*t))))
 (w:Tendsto (λn=>l2 (bd 2 (F n))^2) atTop (nhds (t*nu^2/2)))
 (c:∀e:ℝ,0<e->∃N,∀n≥N,∀m≥N,
  W (bd (1/2) (F n)-bd (1/2) (F m))<=e/\l2 (bd 2 (F n)-bd 2 (F m))<=e)
 (φ1 φ2:Vec →ₗ[ℂ] ℂ) (Y:(ℕ →₀ ℂ) →ₗ[ℂ] ℂ) (A B:ℝ) (hA:0<=A) (hB:0<=B) (z:A^2+B^2<=1)
 (f:∀u,‖φ1 u‖<=A*(√t*W u)) (d:∀v,‖φ2 v‖<=B*(l2 v/√t))
 (I:∀F,φ1 (bd (1/2) F)+φ2 (bd 2 F)=Y (proj F)) (hx:Y x=nu)
 (R:aT) (J:∀m:ℤ,
  ∫s,fourier (T:=(1:ℝ)) m s*R s ∂haarAddCircle=1/((2:ℂ)^m+2^(-m)))
 (e:ℝ) (he:0<e):∃N,∀n≥N,∀g:aT,(∀s,‖g s‖<=1) ->
  ‖φ1 (pkM g (bd (1/2) (F n)))-nu*∫s,g s*R s ∂haarAddCircle‖<=e:=by
 have O:0<√t:=rT.2 ht
 have r:Tendsto (λn=>W (bd (1/2) (F n))) atTop
  (nhds (√(nu^2/(2*t)))):=
  y.sqrt.congr λn=>cX (fL l _)
 have o:Tendsto (λn=>l2 (bd 2 (F n))) atTop
  (nhds (√(t*nu^2/2))):=
  w.sqrt.congr λn=>cX (fI _)
 obtain⟨ρ,r1,r2,r3⟩:=BL W φ1 (A*√t) _ (by positivity)
  (λu=>(f u).trans_eq (by ring)) (λg C u i=>l.mul g C u i) (λn=>bd (1/2) (F n))
  (λe he=>(c e he).imp λN h n a m hm=>(h n a m hm).1) r
 obtain⟨σ,s1,s2,-⟩:=BL l2 φ2 (B/√t) _ (by positivity)
  (λu=>(d u).trans_eq (by ring)) E4 (λn=>bd 2 (F n))
  (λe he=>(c e he).imp λN h n a m hm=>(h n a m hm).2) o
 have hm:∀m:ℤ,(2:ℂ)^(-m)*ρ (fourier (T:=(1:ℝ)) m) +
  2^m*σ (fourier (T:=(1:ℝ)) m)=nu:=by
  intro m
  refine d8 (((r1 _).const_mul _).add ((s1 _).const_mul _))
   (cN.congr λn=>?_)
  have h:=I (mT m (F n))
  rw[yW,L,hx,vT _ (by norm_num),vT _ (by norm_num),aY,aY]at h
  rw[<-h,aO,aO]
  push_cast
  rw[oP,inv_zpow']
  rfl
 set p:=A*√t*√(nu^2/(2*t)) with H
 set q:=B/√t*√(t*nu^2/2) with G
 have S:p^2=A^2*(nu^2/2):=by
  rw[H,bK,bK,a9 ht.le,a9 (by positivity)]
  field_simp
 have P:q^2=B^2*(nu^2/2):=by
  rw[G,bK,mG,a9 ht.le,a9 (by positivity)]
  field_simp
 have D:∀s,‖fourier (T:=(1:ℝ)) 0 s‖<=1:=λs=>by simp
 have Q:nu<=p+q:=by
  have E:=hm 0
  simp only[neg_zero,zpow_zero,bS]at E
  have M:‖(nu:ℂ)‖=nu:=by rw[aF,aG b.le]
  rw[<-M,<-E]
  exact (bR _ _).trans (by linarith[r2 _ 1 D,s2 _ 1 D])
 have U:(p-nu/2)^2+(q-nu/2)^2<=0:=by
  nlinarith[aC z (by positivity:0<=nu^2/2)]
 have k:p=nu/2:=by nlinarith[aB (p-nu/2),aB (q-nu/2)]
 have j:q=nu/2:=by nlinarith[aB (p-nu/2),aB (q-nu/2)]
 rw[k]at r2
 rw[j]at s2
 obtain⟨N,K⟩:=r3 e he
 refine⟨N,λn a g i=>?_⟩
 rw[<-CO ρ σ nu b r2 s2 hm R J g]
 exact K n a g i
lemma sF (a b:ℕ)(f:Vec):cut a b f=f↔∀i,f i≠0->a<=i/\i<b:=
 d5 _ _
lemma yJ (a b:ℕ)(f:Vec):cut a b (cut a b f)=cut a b f:=by
 refine (sF a b _).2 λi d=>?_
 by_contra c
 exact d (tO _ _ c)
lemma Bl (a b:ℕ)(al:ℕ →₀ ℝ)(f:ℕ->Vec)(e:∀g,cut a b (f g)=f g):
 cut a b (bP al f)=bP al f:=by
 refine (sF a b _).2 λi d=>?_
 by_contra c
 apply d
 unfold bP
 rw[aR]
 refine bU λg _=>?_
 rw[aJ,not_not.1 (mt ((sF a b _).1 (e g) i) c),cQ]
lemma zU (a b:ℕ)(f F:Vec)(c:cut a b f=f):ip f F=ip f (cut a b F):=by
 unfold ip
 rw[<-qX,c]
lemma DF (a b:ℕ)(Y:(ℕ →₀ ℂ) →ₗ[ℂ] ℂ):∃y:ℕ →₀ ℂ,d0 a b y=y /\
 ∀z,(∑i∈y.support,y i*z i=Y (d0 a b z)) /\
  (d0 a b z=z->∑i∈z.support,y i*z i=Y z):=by
 have key:∀z:ℕ →₀ ℂ,Y z=∑i∈z.support,z i*Y (single i 1):=by
  intro z
  conv_lhs=>rw[<-rK z]
  rw[Finsupp.sum,eI]
  refine aE rfl λi _=>?_
  rw[<-aO,<-aY,Finsupp.smul_single,aO,gZ]
 let y:ℕ →₀ ℂ:=Finsupp.onFinset (Ico a b)
  (λi=>if a<=i/\i<b then Y (single i 1) else 0) (by
   intro i c
   rw[bI]
   by_contra g
   exact c (if_neg g))
 have h:∀i,a<=i/\i<b->y i=Y (single i 1):=λi c=>if_pos c
 have d:∀i,¬(a<=i/\i<b)->y i=0:=λi c=>if_neg c
 refine⟨y,(d5 _ _).2 λi c=>not_not.1 (mt (d i) c),λz=>⟨?_,λe=>?_⟩⟩
 ·rw[key,bV (s₂:=Ico a b) (f:=λi=>y i*z i)
   (λi c=>bI.2 (not_not.1 (mt (d i) (aM.1 c))))
   (λi _ c=>by rw[aL.1 c,zero_mul]),
   bV (s₂:=Ico a b) (s₁:=(d0 a b z).support)
    (λi c=>bI.2 (by
     by_contra g
     exact aM.1 c (tO _ _ g)))
    (λi _ c=>by rw[aL.1 c,zero_mul])]
  refine aE rfl λi c=>?_
  have e:d0 a b z i=z i:=Finsupp.filter_apply_pos _ _ (bI.1 c)
  rw[h i (bI.1 c),c9,e]
 ·rw[key]
  refine aE rfl λi c=>?_
  rw[h i ((d5 _ _).1 e i (aM.1 c)),c9]
theorem Er (h:bQ A sg Psi):
 ∃R:aT,∀(x:ℕ →₀ ℂ) (a b:ℕ),d0 a b x=x->eN (Wn Psi) x=1->∀e:ℝ,0<e ->
  ∃(F:bL) (al:ℕ →₀ ℝ) (f:ℕ->Vec) (om:Vec) (y:ℕ →₀ ℂ),
   proj F=x/\(∀i,F i≠0->a<=i/\i<b) /\
   Wn Psi (bd (1/2) F)<=3/\l2 (bd 2 F)<=3 /\
   (∀g,0<=al g)/\∑g∈al.support,al g^2<=9 /\
   (∀g,Dom Psi g (f g)/\cut a b (f g)=f g) /\
   l2 om<=3/\cut a b om=om/\d0 a b y=y/\∑i∈x.support,y i*x i=1 /\
   (∀F':bL,‖ip (bP al f) (bd (1/2) F')+ip om (bd 2 F') -
    ∑i∈y.support,y i*proj F' i‖<=e*(Wn Psi (bd (1/2) F')+l2 (bd 2 F'))) /\
   n1 (pair (bP al f) (bd (1/2) F)-R)<=e:=by
 obtain⟨R,hR⟩:=FV
 refine⟨R,λx a b B hx e he=>?_⟩
 have j:=eC h
 obtain⟨t,nu,ht,U,c,L,M,h1,h2⟩:=Eq j x hx
 obtain⟨F,Q,D,G,E,hb⟩:=CP j x a b B t nu ht U c M h1 h2
 have d:0<t:=by linarith
 obtain⟨φ1,φ2,Y,A',B',hA,hB,hh,m,l,hY,C⟩:=Fj j x t nu d c (h1 t d) ⟨F 0,Q 0⟩
 obtain⟨N,hN⟩:=E3 j x t nu d c F Q G E hb φ1 φ2 Y A' B' hA hB hh m l hY C R hR
  (nu*(e/4)) (by positivity)
 have hj:nu^2<=1:=by nlinarith
 obtain⟨n,⟨hl,hk⟩,X⟩:=(((G.eventually_lt_const (u:=9) (by
  rw[kS (by linarith)];linarith)).and (E.eventually_lt_const (u:=9) (by nlinarith))).and
  (i4 N)).exists
 have k:∀v:Vec,0<=l2 v:=λv=>aQ _
 have V:0<√t:=rT.2 d
 have q:√t^2=t:=a9 d.le
 have p:‖((nu:ℂ))⁻¹‖=nu⁻¹:=by rw[mQ,aF,aG c.le]
 have r:(nu:ℂ)≠0:=kV.2 c.ne'
 have hg:A'*√t<=3*nu:=by
  refine (aU ?_ (by positivity)).2
  rw[bK,q]
  nlinarith[aB B',aC (show A'^2<=1 by nlinarith[aB B']) d.le]
 have hd:B'<=3*nu*√t:=by
  refine (aU ?_ (by positivity)).2
  rw[bK,bK,q]
  nlinarith[aB A',cB L ht (by norm_num) (aB nu)]
 have I:∀u,‖((nu:ℂ)⁻¹•φ1) u‖<=3*Wn Psi u:=by
  intro u
  rw[jC,aO,d1,p,gI c]
  refine (m u).trans ?_
  have:=aC hg ((k u).trans (j.l2le u))
  linarith
 have H:∀u,‖((nu:ℂ)⁻¹•φ2) u‖<=3*l2 u:=by
  intro u
  rw[jC,aO,d1,p,gI c]
  refine (l u).trans ?_
  rw[<-eG,dF V]
  have:=aC hd (k u)
  linarith
 obtain⟨al,f,P,O,hf,z⟩:=CQ h a b ((nu:ℂ)⁻¹•φ1) 3 (by norm_num) (λu _=>I u)
  (e/12) (by positivity)
 obtain⟨om,o,K,J⟩:=BU a b ((nu:ℂ)⁻¹•φ2) 3 (by norm_num) (λu _=>H u)
  (e/12) (by positivity)
 obtain⟨y,S,T⟩:=DF a b ((nu:ℂ)⁻¹•Y)
 have W:=Bl a b al f λg=>(hf g).2
 have ha:Wn Psi (bd (1/2) (F n))<=3:=(aU (by linarith) (by norm_num)).2
 refine⟨F n,al,f,om,y,Q n,D n,ha,(aU (by linarith) (by norm_num)).2,P,
  O.trans (by norm_num),hf,K,o,S,?_,λF'=>?_,?_⟩
 ·rw[(T x).2 B,jC,C,aO,cO r]
 ·have h3:=hY (oR a b F')
  rw[nC,nC,sX]at h3
  have h4:=z _ (yJ a b (bd (1/2) F'))
  have h5:=J _ (yJ a b (bd 2 F'))
  rw[zU a b _ (bd (1/2) F') W,zU a b _ (bd 2 F') o,(T (proj F')).1,
   jC,<-h3,sW,add_sub_add_comm]
  refine (bR _ _).trans ((bC h4 h5).trans ?_)
  have h6:=(Aa (bd (1/2) F') a b).trans (j.l2le _)
  have h7:=Aa (bd 2 F') a b
  have h8:=(k _).trans h6
  have h9:=k (bd 2 F')
  nlinarith
 ·obtain⟨g,w,Z⟩:=AT (pair (bP al f) (bd (1/2) (F n))-R) (e/4) (by positivity)
  have e1:w2 (g*(pair (bP al f) (bd (1/2) (F n))-R)) =
   ip (bP al f) (pkM g (bd (1/2) (F n)))-∫s,g s*R s ∂haarAddCircle:=by
   rw[m9,d4,<-xS]
   rfl
  have hc:cut a b (pkM g (bd (1/2) (F n)))=pkM g (bd (1/2) (F n)):=
   (sF a b _).2 λi hi=>D n i λh0=>hi (by simp[pkM,bd,h0,bdr])
  have h5:=z _ hc
  have h6:l2 (pkM g (bd (1/2) (F n)))<=1*l2 (bd (1/2) (F n)):=Dk g 1 _ cK w
  have h7:=j.l2le (bd (1/2) (F n))
  have h8:‖((nu:ℂ)⁻¹•φ1) (pkM g (bd (1/2) (F n)))-∫s,g s*R s ∂haarAddCircle‖<=e/4:=by
   have h9:=hN n X g w
   rw[jC,aO,<-inv_mul_cancel_left₀ r (∫s,g s*R s ∂haarAddCircle),
    <-m9,d1,p,gI c]
   exact h9
  rw[e1]at Z
  have hm:=(eP _).trans (norm_sub_le_norm_sub_add_norm_sub (ip (bP al f) (pkM g (bd (1/2) (F n))))
   (((nu:ℂ)⁻¹•φ1) (pkM g (bd (1/2) (F n)))) (∫s,g s*R s ∂haarAddCircle))
  nlinarith
def wt (g:ℕ):ℝ:=if g % 2=1 then ww (g/2) else 0
def win (a b:ℕ) (u:ℕ->ℝ) (g:ℕ):ℝ:=if a<=g/\g<b then u g else 0
section
open Finset
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Psi:Vec->ℕ->ℝ}
theorem iM {a b c:ℝ}(h:b<=c)(k:0<=a):a*b<=a*c:=aA h k
theorem yS {a b c:ℝ}(h:b<=c)(k:0<=a):b*a<=c*a:=aC h k
theorem xJ {p:Prop}[Decidable p]{a:ℝ}(h:0<=a):0<=if p then a else 0:=by split_ifs;exacts [h,le_rfl]
def dK (s:Finset ℕ) (u:ℕ->ℝ):ℝ:=√(∑g∈s,u g^2)
theorem tZ (s:Finset ℕ)(u:ℕ->ℝ):0<=dK s u:=aQ _
theorem tY (s:Finset ℕ)(u:ℕ->ℝ):dK s u^2=∑g∈s,u g^2:=
 a9 (sum_nonneg λ_ _=>aB _)
theorem Cc {s:Finset ℕ}{u v:ℕ->ℝ}(b:∀g∈s,0<=u g)(h:∀g∈s,u g<=v g):
 dK s u<=dK s v:=
 dO (sum_le_sum λg a=>aI (b g a) (h g a) 2)
theorem qV {s:Finset ℕ}{u:ℕ->ℝ}{c:ℝ}(hc:0<=c)(h:∑g∈s,u g^2<=c^2):
 dK s u<=c:=b7.mpr ⟨hc,h⟩
theorem pD (s:Finset ℕ)(u v:ℕ->ℝ):
 dK s (λg=>u g+v g)<=dK s u+dK s v:=by
 refine qV (bZ (tZ _ _) (tZ _ _)) ?_
 have d:∑g∈s,u g*v g<=dK s u*dK s v:=bB s u v
 have c:=tY s u
 have b:=tY s v
 have a:∑g∈s,(u g+v g)^2=∑g∈s,u g^2+2*∑g∈s,u g*v g+∑g∈s,v g^2:=by
  rw[mul_sum,<-sum_add_distrib,<-sum_add_distrib]
  exact sum_congr rfl λ_ _=>by ring
 rw[a]
 nlinarith
theorem Cb (s:Finset ℕ)(c:ℝ)(hc:0<=c)(u:ℕ->ℝ):
 dK s (λg=>c*u g)=c*dK s u:=by
 unfold dK
 have:∑g∈s,(c*u g)^2=c^2*∑g∈s,u g^2:=by
  rw[mul_sum]
  exact sum_congr rfl λ_ _=>by ring
 rw[this,gT (aB c),cX hc]
theorem Fn (s T:Finset ℕ)(f:ℕ->ℕ->ℝ):
 dK s (λg=>∑i∈T,f i g)<=∑i∈T,dK s (f i):=by
 rw[<-sum_fn]
 exact le_sum_of_subadditive _ (by simp[dK]) (pD s) _ _
theorem Ca {s:Finset ℕ}{u:ℕ->ℝ}(a:∀g∈s,0<=u g):dK s u<=∑g∈s,u g:=by
 refine qV (sum_nonneg a) ?_
 exact sum_sq_le_sq_sum_of_nonneg a
theorem AA (f:Vec)(S:Finset ℕ)(c:ℕ->ℂ)(F:ℕ->Vec):
 pair f (∑i∈S,c i•F i)=∑i∈S,c i•pair f (F i):=by
 rw[kX]
 exact sum_congr rfl λi _=>by simp[pair,smul_sum,n8]
theorem FL (f F:Vec)(h:∀i,f i≠0->F i=0):pair f F=0:=by
 refine sum_eq_zero λi a=>?_
 rw[h i (aM.mp a),mul_zero]
theorem En (a b:ℕ)(S:Finset ℕ)(c:ℕ->ℂ)(F:ℕ->Vec):
 cut a b (∑i∈S,c i•F i)=∑i∈S,c i•cut a b (F i):=by
 ext1 j
 rw[a8,aR,aR]
 simp only[aJ,a8]
 split_ifs with h
 ·rfl
 ·simp
theorem FK (F:Vec):∃M,cut 0 M F=F:=by
 refine⟨F.support.sup id+1,?_⟩
 ext1 j
 rw[a8]
 split_ifs with h
 ·rfl
 ·by_contra a
  exact h ⟨dS _,dZ (le_sup (f:=id) (aM.mpr (o1 a)))⟩
theorem FJ (n:ℕ):ww n<=1:=by
 unfold ww
 rw[eE (by positivity)]
 exact g9 (by norm_num)
theorem yV (h:bQ A sg Psi)(F:Vec)(s:Finset ℕ):dK s (Psi F)<=Wn Psi F:=
 dO ((cH h F).sum_le_tsum s λ_ _=>aB _)
section
variable (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi){n:ℕ}{G:ℕ->Grp}(hG:IsChain sg n G)(hAd:∀j<dd n,Adm A Psi (G j))(m:ℕ->ℕ)(hm:StrictMono m)(V:ℕ->Vec)(hV:∀i,cut (m i) (m (i+1)) (V i)=V i)(B:ℝ)(hB0:0<B)(hB:∀i,Wn Psi (V i)<=B)(S:Finset ℕ)(a:ℕ->ℝ)(ha0:∀i,0<=a i)
include h hG hAd in
theorem Em (z:Vec):
 ww n*n1 (pair (∑j∈range (dd n),bE (G j)) z)<=Psi z (2*n+1):=by
 obtain⟨M,d⟩:=FK z
 have a:=h.lower z n 1 (λ_=>G) (λk=>if k=0 then 0 else M)
  ⟨by
   intro i j e
   by_cases c:i=0<;>by_cases b:j=0<;>simp[c,b]
   omega,λk _=>⟨hG,hAd⟩⟩
 unfold cE at a
 simp only[range_one,sum_singleton,sU,dM,uG,if_false,d]at a
 rw[cX (aD (dR n).le (cW _))]at a
 have f:0<=ww n*l2 z:=aD (dR n).le (aQ _)
 linarith
theorem El (h:bQ A sg Psi)(G:Grp)(hG:Adm A Psi G)(F:Vec):
 n1 (pair (bE G) F)<=Wn Psi F:=by
 refine (mF h G hG F).trans ?_
 refine (bB _ _ _).trans ?_
 have b:√(∑g∈G.2.1.support,|co G g|^2)<=1:=by
  refine b7.mpr ⟨cK,?_⟩
  simpa only[sq_abs,gO] using hG.1
 have a:=yV h F G.2.1.support
 calc
  _<=1*Wn Psi F:=cB b a (aQ _) cK
  _=_:=bS _
include h hG hAd ha0 in
theorem FI (ha1:∀i∈S,a i<=1)(z:ℕ->Vec)(e:ℝ)(he:0<=e)
 (y:∀i∈S,∀i'∈S,i≠i'->∀t j j',t<dd n->(∃i0∈S,∃q∈eV (G t),z i0 q≠0) ->
  t<j->j<=j'->j'<dd n->e<n1 (pair (bE (G j)) (z i))->e<n1 (pair (bE (G j')) (z i'))->False) :
 ∃F⊆S,#F<=1 /\
  ww n*n1 (pair (∑j∈range (dd n),bE (G j)) (∑i∈S,(a i:ℂ)•z i)) <=
   ww n*Wn Psi (∑i∈S,(a i:ℂ)•z i) +
   ∑i∈F,(a i*Psi (z i) (2*n+1)+a i*(ww n*Wn Psi (z i)))+#S*(dd n*e):=by
 classical
 have m:=(dR n).le
 have K:0<=(dd n:ℝ)*e:=aD (b9 _) he
 let Z t:=t<dd n/\∃i0∈S,∃q∈eV (G t),z i0 q≠0
 have C j (c:j<dd n) (v:¬ Z j) i (b:i∈S):pair (bE (G j)) (z i)=0:=
  FL _ _ λq E=>not_not.mp λo=>
   v ⟨c,i,b,q,not_not.mp λI=>E (pG _ _ I),o⟩
 by_cases k:∃t,Z t
 ·obtain⟨t,⟨d,r⟩,hm⟩:∃t,Z t/\∀j<t,¬ Z j:=
   ⟨Nat.find k,oC k,λj=>pQ k⟩
  set R:Vec:=∑j∈Ico (t+1) (dd n),bE (G j)
  set H:Vec:=∑j∈range (dd n),bE (G j) with L
  have o i (b:i∈S):pair H (z i)=pair (bE (G t)) (z i)+pair R (z i):=by
   rw[L,<-sum_range_add_sum_Ico _ (nT d),sum_range_succ,dA,dA,
    cI,sum_eq_zero λj c=>C j ((mem_range.mp c).trans d) (hm j (mem_range.mp c)) i b,dM]
  have D:pair H (∑i∈S,(a i:ℂ)•z i) =
   pair (bE (G t)) (∑i∈S,(a i:ℂ)•z i)+∑i∈S,(a i:ℂ)•pair R (z i):=by
   rw[AA,AA,<-sum_add_distrib]
   exact sum_congr rfl λi b=>by rw[o i b];ext;simp[nA]
  refine⟨S.filter λi=>∃j,t<j/\j<dd n/\e<n1 (pair (bE (G j)) (z i)),filter_subset _ _,
   card_le_one.mpr λi b i' g=>?_,?_⟩
  ·obtain⟨b,j,x,l,f⟩:=mem_filter.mp b
   obtain⟨g,j',B,A,u⟩:=mem_filter.mp g
   by_contra s
   rcases m1 j j' with c | c
   ·exact y i b i' g s t j j' d r x c A f u
   ·exact y i' g i b (o1 s) t j' j d r B c l u f
  ·have x:∀i∈S,ww n*(a i*n1 (pair R (z i))) <=
    (if ∃j,t<j/\j<dd n/\e<n1 (pair (bE (G j)) (z i)) then
     (a i*Psi (z i) (2*n+1)+a i*(ww n*Wn Psi (z i))) else 0)+dd n*e:=by
    intro i b
    split_ifs with M
    ·have l:n1 (pair R (z i))<=n1 (pair H (z i))+n1 (pair (bE (G t)) (z i)):=by
      rw[show pair R (z i)=pair H (z i)+(-1:ℂ)•pair (bE (G t)) (z i) by
       rw[o i b];ext;simp]
      simpa [eB] using fV (pair H (z i)) ((-1:ℂ)•pair (bE (G t)) (z i))
     have f:=Em h hG hAd (z i)
     have w:=El h (G t) (hAd t d) (z i)
     have p:ww n*n1 (pair R (z i))<=Psi (z i) (2*n+1)+ww n*Wn Psi (z i):=by
      linarith[iM l m,iM w m]
     linarith[iM p (ha0 i)]
    ·have l:n1 (pair R (z i))<=dd n*e:=by
      rw[cI]
      refine (d9 _ _).trans ((sum_le_card_nsmul _ _ e λj c=>?_).trans ?_)
      ·exact not_lt.mp λJ=>M ⟨j,(mem_Ico.mp c).1,(mem_Ico.mp c).2,J⟩
      ·rw[bA,m5]
       exact yS (by exact_mod_cast v8 _ _) he
     have f:=aD (ha0 i) (cW (pair R (z i)))
     linarith[bW f (FJ n),bW (cW (pair R (z i))) (ha1 i b)]
   have l:=sum_le_sum x
   rw[sum_add_distrib,sum_const,bA,<-sum_filter,<-mul_sum]at l
   have f:=El h (G t) (hAd t d) (∑i∈S,(a i:ℂ)•z i)
   have w:=fV (pair (bE (G t)) (∑i∈S,(a i:ℂ)•z i)) (∑i∈S,(a i:ℂ)•pair R (z i))
   have p:=d9 S λi=>(a i:ℂ)•pair R (z i)
   simp only[eB,aF,aG (ha0 _)]at p
   rw[D]
   linarith[iM f m,iM (w.trans (add_le_add_right p _)) m]
 ·refine⟨∅,empty_subset _,by simp,?_⟩
  rw[AA,sum_eq_zero λi b=>by
   rw[cI,sum_eq_zero λj c=>C j (mem_range.mp c) (λv=>k ⟨j,v⟩) i b,cQ],
   nD,mul_zero,sum_empty,d2]
  exact bZ (aD m (dU _)) (aD (b9 _) K)
theorem FH (hA:g6 A)(h:bQ A sg Psi)(B e:ℝ)(hB:0<B)(he:0<e)(d:ℕ)
 (D:8*B^2<=e^2*2^d) (x:Vec) (hx:Wn Psi x<=B) (H:Finset ℕ)
 (p:∀l∈H,d<=l/\∃G,Adm A Psi G/\e<∑g∈G.2.1.support,|co G g| *Psi x g/\lab G=l) :
 (#H:ℝ)*e^2<=2*B^2:=by
 classical
 choose! K j using λl a=>(p l a).2
 set M:=(H.biUnion λl=>(K l).2.1.support).sup id+1 with E
 have q:∀l∈H,(K l).2.1.support⊆range M:=λl a g o=>
  mem_range.mpr (dZ (le_sup (f:=id) (mem_biUnion.mpr ⟨l,a,o⟩)))
 let v l g:=|co (K l) g|
 have n:(0:ℝ)<2^d:=by positivity
 have i:#H*e<=dK (range M) (λg=>∑l∈H,v l g)*B:=by
  have C:∀l∈H,e<=∑g∈range M,v l g*Psi x g:=λl a=>(j l a).2.1.le.trans
   (sum_le_sum_of_subset_of_nonneg (q l a) λg _ _=>aD (gJ _) (h.nonneg _ _))
  have i:=card_nsmul_le_sum H _ e C
  rw[sum_comm,bA]at i
  simp only[<-sum_mul]at i
  exact i.trans ((bB _ _ _).trans
   (iM ((yV h x _).trans hx) (tZ _ _)))
 have z:∀l∈H,∀l'∈H,∑g∈range M,v l g*v l' g<=(if l=l' then 1 else 0)+4/2^d:=by
  intro l a l' m
  split_ifs with k
  ·subst k
   have b:∑g∈range M,v l g*v l g=∑g∈(K l).2.1.support,co (K l) g^2:=by
    simp only[v,<-sq,sq_abs]
    exact (sum_subset (f:=λg=>co (K l) g^2) (q l a) λg _ o=>by
     simp[co,aL.mp o]).symm
   rw[b]
   linarith[(j l a).1.1,oV four_pos n]
  ·obtain⟨⟨_,⟨c,hc,b⟩,_⟩,_,w⟩:=j l a
   obtain⟨⟨_,⟨c',r,y⟩,_⟩,_,u⟩:=j l' m
   have t:=(hA.orth l l' k c (w ▸ hc) c' (u ▸ r) M).trans (eH n
    (fU one_le_two (le_min (p l a).1 (p l' m).1)))
   refine (sum_le_sum λg _=>(?_:_<=4*(c g*c' g))).trans ?_
   ·linarith[cB (b g) (y g) (gJ _) ((gJ _).trans (b g))]
   ·rw[<-mul_sum,dM,rI]
    linarith
 have b:dK (range M) (λg=>∑l∈H,v l g)^2<=#H+#H*#H*(4/2^d):=by
  rw[tY]
  simp_rw [sq,sum_mul_sum]
  rw[sum_comm]
  simp_rw [sum_comm (s:=range M)]
  refine (sum_le_sum λl a=>sum_le_sum (z l a)).trans (e9 ?_)
  simp only[sum_add_distrib,sum_const,bA,sum_ite_eq]
  rw[sum_congr rfl λl a=>if_pos a,sum_const,bA]
  ring
 have w:=(aI (by positivity) i 2).trans
  ((bK _ _ 2).trans_le (yS b (aB B)))
 have t:4/2^d*B^2<=e^2/2:=by
  rw[eO,dF n]
  linarith
 rcases Nat.eq_zero_or_pos #H with hc | hc
 ·rw[hc]
  simp
  positivity
 ·have hc:(0:ℝ)<#H:=by exact_mod_cast hc
  exact vF (by nlinarith[iM t (aD hc.le hc.le)] :
   #H*(#H*e^2)<=#H*(2*B^2)) hc
theorem FG (hA:g6 A)(h:bQ A sg Psi)(B e:ℝ)(hB:0<B)(he:0<e):
 ∃K:ℕ,∀x,Wn Psi x<=B->∃U:Finset ℕ,#U<=K /\
  ∀G,Adm A Psi G->e<∑g∈G.2.1.support,|co G g| *Psi x g->lab G∈U:=by
 classical
 obtain⟨a,j⟩:=j0 (8*B^2/e^2) (vP (α:=ℝ))
 obtain⟨K,d⟩:=exists_nat_gt (2*B^2/e^2)
 rw[kS (by positivity)]at d j
 refine⟨a+K,λx hx=>?_⟩
 let P:Set ℕ:={l | a<=l/\∃G,Adm A Psi G/\e<∑g∈G.2.1.support,|co G g| *Psi x g/\lab G=l}
 have hc (H:Finset ℕ) (k:(H:Set ℕ)⊆P):#H<=K:=by
  have m:=FH hA h B e hB he a (by linarith) x hx H λl b=>k b
  exact_mod_cast (lt_of_mul_lt_mul_right (m.trans_lt d) (aB e)).le
 have c:P.Finite:=by
  by_contra i
  obtain⟨t,ht,n⟩:=Set.Infinite.exists_subset_card_eq i (K+1)
  have:=hc t ht
  omega
 refine⟨range a∪c.toFinset,(card_union_le _ _).trans ?_,λG hG f=>?_⟩
 ·rw[card_range]
  exact Nat.add_le_add_left (hc _ (by simp)) _
 ·rw[mem_union,mem_range]
  exact (lt_or_ge (lab G) a).imp_right λb=>c.mem_toFinset.mpr ⟨b,G,hG,f,rfl⟩
theorem FE (hsg:c7 sg){n:ℕ}{G G':ℕ->Grp}(hG:IsChain sg n G)(q:IsChain sg n G')
 {j j':ℕ} (o:j<dd n) (e:j'<dd n) (b:lab (G j)=lab (G' j')) :
 ∀i≤j,lab (G i)=lab (G' i):=by
 obtain⟨⟨k,hk⟩,-,g,-⟩:=hG
 obtain⟨⟨k',m⟩,-,d,-⟩:=q
 have l p a:sg p≠2*a:=λh=>Nat.not_odd_iff_even.mpr (even_two_mul a) (h ▸ hsg.2.1 p)
 rcases j with _ | j<;>rcases j' with _ | j'
 ·intro i f
  rwa [Nat.le_zero.mp f]
 ·rw[d j' e,hk]at b
  exact (l _ _ b.symm).elim
 ·rw[g j o,m]at b
  exact (l _ _ b).elim
 ·have s:=b
  rw[g j o,d j' e]at b
  have r:=(Prod.mk.inj (hsg.1 b)).2
  obtain rfl:j=j':=by simpa using cD List.length r
  intro i f
  rcases Nat.lt_or_ge i (j+1) with c | c
  ·rw[List.map_inj_left.mp r i (nJ.mpr c)]
  ·rwa [dY f c]
theorem FD (hsg:c7 sg)(n:ℕ)(U:Finset ℕ):
 ∃T:Finset ℕ,#T<=#U*dd n/\∀G:ℕ->Grp,IsChain sg n G->∀j j',j<=j'->j'<dd n ->
  lab (G j')∈U->lab (G j)∈T:=by
 classical
 have g (u:ℕ):∃K:ℕ->Grp,∀G:ℕ->Grp,IsChain sg n G->∀j',j'<dd n->lab (G j')=u ->
  ∀j≤j',lab (G j)=lab (K j):=by
  by_cases d:∃G:ℕ->Grp,IsChain sg n G/\∃j',j'<dd n/\lab (G j')=u
  ·obtain⟨K,e,_,c,b⟩:=d
   exact⟨K,λG hG j' a f=>FE hsg hG e a c (f.trans b.symm)⟩
  ·exact⟨λ_=>0,λG hG j' a b=>(d ⟨G,hG,j',a,b⟩).elim⟩
 choose K e using g
 refine⟨(U ×ˢ range (dd n)).image λq=>lab (K q.1 q.2),card_image_le.trans (by rw[card_product,card_range]),
  λG hG j j' c a b=>mem_image.mpr ⟨(lab (G j'),j),
   mem_product.mpr ⟨b,mem_range.mpr (c.trans_lt a)⟩,(e _ G hG j' a rfl j c).symm⟩⟩
theorem FC (K:ℕ):∀(I:Set ℕ) (T:ℕ->Finset ℕ),I.Infinite->(∀i∈I,#(T i)<=K) ->
 ∃J⊆I,J.Infinite/\∃R:Finset ℕ,∀i∈J,∀j∈J,i≠j->T i∩T j⊆R:=by
 classical
 induction K with
 | zero=>exact λI T n m=>⟨I,sD,n,∅,λi c j _ _=>by
  rw[card_eq_zero.mp (Nat.le_zero.mp (m i c)),empty_inter]⟩
 | succ K ih=>
  intro I T n m
  by_cases e:∃l,{i∈I | l∈T i}.Infinite
  ·obtain⟨l,d⟩:=e
   obtain⟨J,hJ,v,R,B⟩:=ih _ (λi=>(T i).erase l) d λi c=>by
    rw[card_erase_of_mem c.2]
    exact Nat.sub_le_of_le_add (m i c.1)
   refine⟨J,λi c=>(hJ c).1,v,insert l R,λi c j z u q C=>?_⟩
   have:=@B i c j z u q
   simp only[mem_inter,mem_erase,mem_insert]at *
   tauto
  ·push Not at e
   obtain⟨f,A,o⟩:=nS (·∈I) (λi j=>i<j/\Disjoint (T i) (T j))
    λs _=>by
     have w:(⋃ l∈s.biUnion T,{i∈I | l∈T i}).Finite:=
      Set.Finite.biUnion (finite_toSet _) λl _=>e l
     obtain⟨y,r,k⟩:=(n.sdiff (w.union (Set.finite_Iic (s.sup id)))).nonempty
     refine⟨y,r,λx hx=>⟨not_le.mp λd=>k (.inr (d.trans (le_sup (f:=id) hx))),
      disjoint_left.mpr λl d t=>k (.inl ?_)⟩⟩
     exact Set.mem_biUnion (mem_biUnion.mpr ⟨x,hx,d⟩) ⟨r,t⟩
   have hm:StrictMono f:=λa b g=>(o a b g).1
   refine⟨Set.range f,by rintro _ ⟨a,rfl⟩;exact A a,Set.infinite_range_of_injective hm.injective,∅,?_⟩
   rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ g
   rcases e6 (λh=>g (by rw[h]):a≠b) with p | p
   ·rw[disjoint_iff_inter_eq_empty.mp (o a b p).2]
   ·rw[inter_comm,disjoint_iff_inter_eq_empty.mp (o b a p).2]
include hV in
theorem yU (i r:ℕ)
 (a:V i r≠0):m i<=r/\r< m (i+1):=by
 rw[<-hV i,a8]at a
 exact not_not.mp λb=>a (if_neg b)
include hV in
theorem Cg (al be i q:ℕ)
 (a:cut al be (V i) q≠0):al<=q/\q<be/\m i<=q/\q< m (i+1):=by
 rw[a8]at a
 split_ifs at a with b
 ·exact⟨b.1,b.2,yU m V hV i q a⟩
 ·exact (a rfl).elim
include hA hsg h hm hV hB0 hB in
theorem FB (n:ℕ)(e:ℝ)(he:0<e)(I:Set ℕ)(D:I.Infinite):
 ∃J⊆I,J.Infinite/\∀i∈J,∀i'∈J,i≠i'->∀G:ℕ->Grp,IsChain sg n G ->
  (∀j<dd n,Adm A Psi (G j))->∀al be t j j',t<dd n ->
  (∃i0∈J,∃q∈eV (G t),cut al be (V i0) q≠0) ->
  t<j->j<=j'->j'<dd n->e<n1 (pair (bE (G j)) (cut al be (V i))) ->
  e<n1 (pair (bE (G j')) (cut al be (V i')))->False:=by
 classical
 obtain⟨K,C⟩:=FG hA h B e hB0 he
 choose U c H using λi=>C (V i) (hB i)
 choose T y v using λi=>FD hsg n (U i)
 obtain⟨J,u,hJ,R,z⟩:=FC (K*dd n) I T D λi _=>
  (y i).trans (fN _ (c i))
 refine⟨J \ Set.Iic (R.sup id),λi d=>u d.1,hJ.sdiff (Set.finite_Iic _),?_⟩
 rintro i d i' s p G hG hAd al be t j j' ht ⟨i0,r,q,w,o⟩ l b a F E
 have c i j (b:j<dd n) (x:e<n1 (pair (bE (G j)) (cut al be (V i)))):lab (G j)∈U i:=
  H i (G j) (hAd j b) (x.trans_le ((mF h _ (hAd j b) _).trans
   (sum_le_sum λg _=>iM (uY h _ _ _ _) (gJ _))))
 have P:lab (G j)<=R.sup id:=le_sup (f:=id) (z i d.1 i' s.1 p (mem_inter.mpr
  ⟨v i G hG j j le_rfl (b.trans_lt a) (c i j (b.trans_lt a) F),v i' G hG j j' b a (c i' j' a E)⟩))
 have O:q<lab (G j):=by
  obtain⟨j,rfl⟩:∃k,j=k+1:=⟨j-1,by omega⟩
  rw[hG.2.2.1 j (b.trans_lt a)]
  exact ((hsg.2.2 (n,(List.range (j+1)).map G)).2 (G t)
   (xI.mpr ⟨t,nJ.mpr l,rfl⟩)).2 q w
 obtain⟨-,-,N⟩:=Cg m V hV al be i0 q o
 have M:R.sup id< i0:=not_le.mp r.2
 have L:i0<=m i0:=hm.id_le i0
 omega
theorem Cf (S s:Finset ℕ)(F:ℕ->Finset ℕ)(a:∀g,F g⊆S)(hc:∀g,(F g).card<=1)
 (q:ℕ->ℕ->ℝ) :
 ∑g∈s,(∑i∈F g,q g i)^2<=∑i∈S,∑g∈s,q g i^2:=by
 rw[sum_comm]
 refine sum_le_sum λg _=>?_
 have b:(∑i∈F g,q g i)^2=∑i∈F g,q g i^2:=by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hc g) with h | h
  ·rw[card_eq_zero.mp h];simp
  ·obtain⟨x,hx⟩:=card_eq_one.mp h
   rw[hx];simp
 rw[b]
 exact sum_le_sum_of_subset_of_nonneg (a g) λ_ _ _=>aB _
def yT (Psi:Vec->ℕ->ℝ) (V:ℕ->Vec) (n k:ℕ) (B tau:ℝ) (J:Set ℕ):Prop:=
 ∀S:Finset ℕ,(S:Set ℕ)⊆J->S.card<=k->∀a:ℕ->ℝ,(∀i,0<=a i)->∑i∈S,a i^2<=1 ->
  Psi (∑i∈S,(a i:ℂ)•V i) (2*n+1) <=
   ww n*(2*Wn Psi (∑i∈S,(a i:ℂ)•V i)+2*B) +
    dK S (λi=>a i*Psi (V i) (2*n+1))+tau
theorem Ce (S:Finset ℕ)(a:ℕ->ℝ)(ha1:∑i∈S,a i^2<=1):∀i∈S,a i<=1:=by
 intro i b
 have c:a i^2<=1:=(single_le_sum (f:=λi=>a i^2) (λ_ _=>aB _) b).trans ha1
 nlinarith
include hm hV in
theorem FA (c:ℕ->ℕ)(hc:Monotone c)(Q:Finset ℕ)
 (n:∀r∈Q,∃i∈S,∃i',i< i'/\cut (c r) (c (r+1)) (V i)≠0/\cut (c r) (c (r+1)) (V i')≠0) :
 #Q<=#S:=by
 choose! f g using n
 have key:∀r∈Q,∀r'∈Q,r<r'->f r≠f r':=by
  intro r d r' a j b
  obtain⟨-,i',l,-,s⟩:=g r d
  obtain⟨-,-,-,p,-⟩:=g r' a
  obtain⟨q,k⟩:=DFunLike.ne_iff.mp s
  obtain⟨q',h⟩:=DFunLike.ne_iff.mp p
  have:=Cg m V hV _ _ _ q k
  have:=Cg m V hV _ _ _ q' h
  have t:c (r+1)<=c r':=hc j
  have o:m (f r+1)<=m i':=hm.monotone l
  rw[b]at o
  omega
 refine card_le_card_of_injOn f (λr d=>(g r d).1) λr d r' a b=>?_
 rcases l5 r r' with e | e | e
 ·exact (key r d r' a e b).elim
 ·exact e
 ·exact (key r' a r d e b.symm).elim
include h hG hAd ha0 in
theorem Fz (z:ℕ->Vec):
 ww n*n1 (pair (∑j∈range (dd n),bE (G j)) (∑i∈S,(a i:ℂ)•z i)) <=
  ∑i∈S,a i*Psi (z i) (2*n+1):=by
 rw[AA]
 refine (iM (d9 _ _) (dR n).le).trans ?_
 rw[mul_sum]
 refine sum_le_sum λi _=>?_
 rw[eB,aF,aG (ha0 i)]
 linarith[iM (Em h hG hAd (z i)) (ha0 i)]
include hA hsg h hm hV hB0 hB in
theorem Fx (n k:ℕ)(tau:ℝ)(R:0<tau)(I:Set ℕ)(Z:I.Infinite):
 ∃J⊆I,J.Infinite/\yT Psi V n k B tau J:=by
 classical
 obtain⟨e,he,b⟩:∃e:ℝ,0<e/\k*(k*(dd n*e))<=tau:=by
  have d:(0:ℝ)<=k*(k*dd n):=by exact_mod_cast dS _
  refine⟨tau/(k*(k*dd n)+1),by positivity,?_⟩
  rw[<-dI,<-dI,<-eG,dF (by positivity)]
  linarith
 have E:(0:ℝ)<=dd n*e:=aD (b9 _) he.le
 have O:0<=k*(dd n*e):=aD (b9 _) E
 have g:=(dR n).le
 have u:=eC h
 obtain⟨J,K,hJ,L⟩:=FB hA hsg h m hm V hV B hB0 hB n e he I Z
 refine⟨J,K,hJ,λS v hk a ha0 ha1=>?_⟩
 set s:Vec:=∑i∈S,(a i:ℂ)•V i with hs
 set Q:ℝ:=dK S (λi=>a i*Psi (V i) (2*n+1)) with Y
 have H:0<=Q:=tZ _ _
 have A:0<=Wn Psi s:=dU s
 have hf:Psi s (2*n+1)<=ww n*l2 s+((ww n*Wn Psi s+Q)+(ww n*B+tau)):=by
  refine h.upper s n _ ?_ (by positivity)
  rintro N G c ⟨hc,hG⟩
  let z r i:=cut (c r) (c (r+1)) (V i)
  have P r:cut (c r) (c (r+1)) s=∑i∈S,(a i:ℂ)•z r i:=En _ _ _ _ _
  set X:=(range N).filter λr=>1<#{i∈S | z r i≠0}
  have W:#X<=#S:=FA m hm V hV S c hc X λr b=>by
   obtain⟨i,o,i',f,l⟩:=one_lt_card.mp (mem_filter.mp b).2
   rw[mem_filter]at o f
   rcases e6 l with d | d
   ·exact⟨i,o.1,i',d,o.2,f.2⟩
   ·exact⟨i',f.1,i,d,f.2,o.2⟩
  have D r:∃F⊆S,#F<=1/\(r<N ->
   ww n*n1 (pair (∑j∈range (dd n),bE (G r j)) (cut (c r) (c (r+1)) s)) <=
    (ww n*Wn Psi (cut (c r) (c (r+1)) s)+∑i∈F,a i*Psi (z r i) (2*n+1)) +
    (∑i∈F,a i*(ww n*Wn Psi (z r i))+if r∈X then k*(dd n*e) else 0)):=by
   by_cases w:r<N
   swap
   ·exact⟨∅,empty_subset _,by simp,λd=>(w d).elim⟩
   obtain⟨d,y⟩:=hG r w
   rw[P]
   by_cases b:r∈X
   ·obtain⟨F,q,p,x⟩:=FI h d y S a ha0 (Ce S a ha1) (z r) e he.le
     λi o i' f l t j j' ht ⟨i0,C,T⟩=>
      L i (v o) i' (v f) l (G r) d y _ _ t j j' ht ⟨i0,v C,T⟩
    refine⟨F,q,p,λ_=>?_⟩
    rw[if_pos b]
    have:#S*(dd n*e)<=k*(dd n*e):=yS (by exact_mod_cast hk) E
    rw[sum_add_distrib]at x
    linarith
   ·refine⟨S.filter (z r ·≠0),filter_subset _ _,
     not_lt.mp λU=>b (mem_filter.mpr ⟨mem_range.mpr w,U⟩),λ_=>?_⟩
    have x:=Fz h d y (S.filter (z r ·≠0)) a ha0 (z r)
    rw[sum_subset (filter_subset _ S) λi o q=>by
     rw[not_not.mp λl=>q (mem_filter.mpr ⟨o,l⟩),cQ]]at x
    rw[if_neg b]
    linarith[aD g (dU (Psi:=Psi) (∑i∈S,(a i:ℂ)•z r i)),
     sum_nonneg λi (_:i∈S.filter (z r ·≠0))=>aD (ha0 i) (aD g (dU (Psi:=Psi) (z r i)))]
  choose F q p M using D
  refine (Cc (λr _=>aD g (cW _)) λr b=>M r (mem_range.mp b)).trans
   ((pD _ _ _).trans (bC ((pD _ _ _).trans (bC ?_ ?_))
    ((pD _ _ _).trans (bC ?_ ?_))))
  ·rw[Cb _ _ g]
   exact iM (qV A (u.cut2 s c N hc)) g
  ·refine qV H ((Cf S _ F q p _).trans ?_)
   rw[Y,tY]
   refine sum_le_sum λi _=>?_
   simp only[bK]
   rw[<-mul_sum]
   exact iM (x8 h (V i) c N _ hc) (aB _)
  ·refine qV (aD g hB0.le) ((Cf S _ F q p _).trans
    ((sum_le_sum λi _=>(?_:_<=a i^2*(ww n*B)^2)).trans ?_))
   ·simp only[bK]
    rw[<-mul_sum,<-mul_sum]
    exact iM (iM ((u.cut2 (V i) c N hc).trans
     (aI (dU _) (hB i) 2)) (aB _)) (aB _)
   ·rw[<-sum_mul]
    exact bW (aB _) ha1
  ·refine (Ca λr _=>xJ O).trans ?_
   rw[<-sum_filter,sum_const,bA]
   refine (yS ?_ O).trans b
   exact_mod_cast (card_le_card λr b=>(mem_filter.mp b).2).trans (W.trans hk)
 linarith[iM (u.l2le s) g,aD g hB0.le]
end
theorem Fy (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)(m:ℕ->ℕ)(hm:StrictMono m)
 (V:Fin 4->ℕ->Vec) (hV:∀l i,cut (m i) (m (i+1)) (V l i)=V l i) (B:ℝ) (hB0:0<B)
 (hB:∀l i,Wn Psi (V l i)<=B) (n k:ℕ) (tau:ℝ) (a:0<tau) (I:Set ℕ) (f:I.Infinite) :
 ∃J⊆I,J.Infinite/\∀l,yT Psi (V l) n k B tau J:=by
 suffices H:∀T:Finset (Fin 4),∃J⊆I,J.Infinite/\∀l∈T,yT Psi (V l) n k B tau J by simpa using H univ
 intro T
 induction T using Finset.induction_on with
 | empty=>exact⟨I,sD,f,by simp⟩
 | insert l T _ ih=>
  obtain⟨J,q,p,o⟩:=ih
  obtain⟨K,c,j,g⟩:=Fx hA hsg h m hm (V l) (hV l) B hB0 (hB l) n k tau a J p
  exact⟨K,c.trans q,j,λi b=>(mem_insert.mp b).elim (λe=>e ▸ g) λb S d=>
   o i b S (d.trans c)⟩
theorem Fw (Q:ℕ->Set ℕ->Prop)(c:∀n (I:Set ℕ),I.Infinite->∃J⊆I,J.Infinite/\Q n J):
 ∃J:ℕ->Set ℕ,Antitone J/\∀n,(J n).Infinite/\Q n (J n):=by
 choose! F b using c
 let J:ℕ->Set ℕ:=λn=>Nat.rec (motive:=λ_=>Set ℕ) (F 0 Set.univ) (λn I=>F (n+1) I) n
 have a:∀n,(J n).Infinite:=by
  intro n
  induction n with
  | zero=>exact (b 0 _ Set.infinite_univ).2.1
  | succ n ih=>exact (b (n+1) _ ih).2.1
 refine⟨J,tV λn=>(b (n+1) _ (a n)).1,λn=>⟨a n,?_⟩⟩
 cases n with
 | zero=>exact (b 0 _ Set.infinite_univ).2.2
 | succ n=>exact (b (n+1) _ (a n)).2.2
theorem Fv (h:bQ A sg Psi)(F:Vec)(g:ℕ):Psi F g<=Wn Psi F:=by
 have a:=yV h F {g}
 unfold dK at a
 rwa [sum_singleton,cX (h.nonneg _ _)]at a
theorem Fu (h:bQ A sg Psi)(V:Fin 4->ℕ->Vec)(B:ℝ)(hB:∀l i,Wn Psi (V l i)<=B):
 ∃(p:Fin 4->ℕ->ℝ) (f:ℕ->ℕ),StrictMono f /\
  ∀l g,Tendsto (λi=>Psi (V l (f i)) g) atTop (nhds (p l g)):=by
 have hc:IsCompact (Set.pi Set.univ (λ_:Fin 4×ℕ=>Set.Icc (0:ℝ) B)):=
  rY λ_=>isCompact_Icc
 obtain⟨p,-,f,b,a⟩:=hc.tendsto_subseq (x:=λi (q:Fin 4×ℕ)=>Psi (V q.1 i) q.2)
  (λi q _=>⟨h.nonneg _ _,(Fv h _ _).trans (hB _ _)⟩)
 exact⟨λl g=>p (l,g),f,b,λl g=>(o6.mp a) (l,g)⟩
def vS (Psi:Vec->ℕ->ℝ) (x:ℕ->Vec) (p:ℕ->ℝ) (t:ℕ->ℕ) (i g:ℕ):ℝ:=
 (if g<t i then |Psi (x i) g-p g| else 0)+(if t (i+1)<=g then Psi (x i) g else 0)
theorem Ek (h:bQ A sg Psi)(x:ℕ->Vec)(p:ℕ->ℝ)(t:ℕ->ℕ)(i g:ℕ):
 0<=vS Psi x p t i g:=
 bZ (xJ (gJ _)) (xJ (h.nonneg _ _))
theorem Ej (u:ℕ->ℝ)(c:Summable λg=>u g^2)(ε:ℝ)(a:0<ε):
 ∀ᶠ w in atTop,∀N,dK (Ico w N) u<=ε:=by
 filter_upwards [(tendsto_sum_nat_add λg=>u g^2).eventually_lt_const (by positivity:0<ε^2)] with w b N
 refine qV a.le (bD ?_ b.le)
 rw[sum_Ico_eq_sum_range]
 simp_rw [v7 w]
 exact ((summable_nat_add_iff w).mpr c).sum_le_tsum _ λ_ _=>aB _
theorem Ft (u:Fin 4->ℕ->ℕ->ℝ)(p:Fin 4->ℕ->ℝ)(n:∀l i,Summable λg=>u l i g^2)
 (f:ℕ->ℕ) (o:StrictMono f) (k:∀l g,Tendsto (λi=>u l (f i) g) atTop (nhds (p l g))) :
 ∃q t:ℕ->ℕ,StrictMono q/\StrictMono t /\
  (∀l g,Tendsto (λi=>u l (q i) g) atTop (nhds (p l g))) /\
  (∀l i,dK (range (t i)) (λg=>|u l (q i) g-p l g|)<=1/2^i) /\
  ∀l i N,dK (Ico (t (i+1)) N) (u l (q i))<=1/2^i:=by
 have st:∀q:ℕ×ℕ,∃r:ℕ×ℕ,q.1<r.1/\q.2<r.2 /\
  (∀l,dK (range q.2) (λg=>|u l (f r.1) g-p l g|)<=1/2^q.2) /\
  ∀l N,dK (Ico r.2 N) (u l (f r.1))<=1/2^q.2:=by
  rintro⟨q,w⟩
  have b:(0:ℝ)<1/2^w:=by positivity
  have h l:Tendsto (λi=>dK (range w) (λg=>|u l (f i) g-p l g|)) atTop (nhds 0):=by
   have a:=(lW.tendsto _).comp
    (fT (range w) λg _=>(((k l g).sub_const (p l g)).abs).pow 2)
   rw[show √(∑g∈range w,|p l g-p l g|^2)=0 by simp]at a
   exact a
  obtain⟨r,a,e⟩:=((iS.mpr λl=>(h l).eventually_lt_const b).and
   (iZ q)).exists
  obtain⟨v,d,x⟩:=((iS.mpr λl=>Ej _ (n l (f r)) _ b).and
   (iZ w)).exists
  exact⟨(r,v),e,x,λl=>(a l).le,d⟩
 choose F h a e d using st
 obtain⟨s,c⟩:∃s:ℕ->ℕ×ℕ,∀i,s (i+1)=F (s i):=
  ⟨λi=>F^[i] (0,0),λi=>eK F i (0,0)⟩
 have ht:StrictMono λi=>(s i).2:=fB λi=>by
  simp only[c]
  exact a _
 have j:StrictMono λi=>(s (i+1)).1:=fB λi=>by
  simp only[c (i+1)]
  exact h _
 have m i:(1:ℝ)/2^(s i).2<=1/2^i:=
  eH (by positivity) (fU (by norm_num) (ht.id_le i))
 refine⟨_,_,o.comp j,ht,λl g=>(k l g).comp j.tendsto_atTop,λl i=>?_,λl i N=>?_⟩<;>
  simp only[Function.comp,c i]
 ·exact (e _ l).trans (m i)
 ·exact (d _ l N).trans (m i)
theorem Fs (N:ℕ):dK (range N) wt<=1/50:=by
 have a (N:ℕ):∑g∈range (2*N),wt g^2<=1/3072*(1-(1/4)^N):=by
  induction N with
  | zero=>simp
  | succ N ih=>
   rw[show 2*(N+1)=2*N+1+1 by ring,sum_range_succ,sum_range_succ,
    show wt (2*N)=0 from if_neg (by omega),show wt (2*N+1)=ww N by
     rw[wt,if_pos (by omega)]
     congr 1
     omega,AO,gY (1/4:ℝ)]
   linarith
 refine qV (by norm_num) ((sum_le_sum_of_subset_of_nonneg
  (range_mono (by omega:N<=2*N)) λ_ _ _=>aB _).trans ((a N).trans ?_))
 have:(0:ℝ)<=(1/4)^N:=by positivity
 linarith
theorem Fr (e:ℝ)(he:0<=e)(N:ℕ):dK (range N) (λg=>e/2^(g+1))<=e:=by
 refine (Ca λg _=>by positivity).trans ?_
 have a:∑g∈range N,e/2^(g+1)=e/2*∑g∈range N,(1/2:ℝ)^g:=by
  rw[mul_sum]
  exact sum_congr rfl λg _=>by rw[gY,mD];ring
 rw[a]
 linarith[iM (sum_geometric_two_le N) (by positivity:0<=e/2)]
theorem Cd (s T:Finset ℕ)(P:ℕ->Prop)[DecidablePred P](f:ℕ->ℝ)(b:∀g∈s,P g->g∈T):
 dK s (λg=>if P g then f g else 0)<=dK T f:=by
 refine dO ?_
 simp only[ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,<-sum_filter]
 exact sum_le_sum_of_subset_of_nonneg (λg a=>b g (mem_filter.mp a).1 (mem_filter.mp a).2)
  λ_ _ _=>aB _
theorem Fq {t:ℕ->ℕ}(ht:StrictMono t){T0:ℕ}{J:ℕ->Set ℕ}(hJ:Antitone J){S:Finset ℕ}
 (h:∀i∈S,T0<=i/\i∈J T0) (l:∀i∈S,∀j∈S,i<j->j∈J (t (i+1))) (g:ℕ) :
 ∃i0,(∀i∈S,¬ i0< i->T0<=g/\(i=i0\/t (i+1)<=g)) /\
  ∀i∈S,i0< i->g<t i/\∀n,g=2*n+1->i∈J n:=by
 classical
 rcases lt_or_ge g T0 with c | c
 ·refine⟨0,λi a _=>?_,λi a _=>⟨?_,λn _=>hJ (by omega) (h i a).2⟩⟩<;>
  have e:=(h i a).1
  ·omega
  ·exact c.trans_le (e.trans (ht.id_le i))
 by_cases d:∃i,i∈S/\g<t (i+1)
 ·have ⟨e,k⟩:=oC d
  exact⟨_,λi a b=>⟨c,(not_lt.mp b).eq_or_lt.imp_right λb=>
   not_lt.mp λh'=>pQ d b ⟨a,h'⟩⟩,λi a b=>
   ⟨k.trans_le (ht.monotone b),λn _=>hJ (by omega) (l _ e i a b)⟩⟩
 ·exact⟨S.sup id,λi a _=>⟨c,.inr (not_lt.mp λh'=>d ⟨i,a,h'⟩)⟩,
   λi a b=>absurd (le_sup (f:=id) a) b.not_ge⟩
section
variable (h:bQ A sg Psi){m:ℕ->ℕ}(hm:StrictMono m){x:ℕ->Vec}
 (hx:∀i,cut (m i) (m (i+1)) (x i)=x i) {S:Finset ℕ} {a:ℕ->ℝ} (ha0:∀i,0<=a i)
include h ha0 in
theorem Fp (g:ℕ):Psi (∑i∈S,(a i:ℂ)•x i) g<=∑i∈S,a i*Psi (x i) g:=
 (le_sum_of_subadditive (λF=>Psi F g) (by simpa using (oE h 0 0 g).le) (λF G=>sR h F G g) S _).trans_eq
  (sum_congr rfl λi _=>by rw[oE h,aF,aG (ha0 i)])
include h hm hx
theorem Fo (i0:ℕ):
 Wn Psi (∑i∈S with i0< i,(a i:ℂ)•x i)<=Wn Psi (∑i∈S,(a i:ℂ)•x i):=by
 have j:∑i∈S with i0< i,(a i:ℂ)•x i =
  cut (m (i0+1)) (m (i0+1+S.sup id+1)) (∑i∈S,(a i:ℂ)•x i):=by
  rw[En,sum_filter]
  refine sum_congr rfl λi g=>?_
  have k:i<=S.sup id:=le_sup (f:=id) g
  have c:cut (m (i0+1)) (m (i0+1+S.sup id+1)) (x i)=if i0< i then x i else 0:=by
   ext1 q
   rw[a8]
   by_cases e:x i q=0
   ·split_ifs<;>simp[e]
   have b:=yU m x hx i q e
   by_cases d:i0< i
   ·rw[if_pos d,if_pos ⟨(hm.monotone d).trans b.1,b.2.trans_le (hm.monotone (by omega))⟩]
   ·rw[if_neg d,if_neg λc=>(hm.monotone (by omega)).not_gt (c.1.trans_lt b.2)]
    rfl
  rw[c]
  split_ifs<;>simp
 rw[j]
 exact yB (eC h) _ _ (hm.monotone (by omega)) _
variable (ha1:∑i∈S,a i^2<=1)
include ha0 ha1
theorem Fm (g:ℕ){P:ℝ}(p:0<=P){E:ℕ->ℝ}(d:∀i,0<=E i)
 (k:∀i∈S,Psi (x i) g<=P+E i) {B M e1:ℝ} (he:0<=e1) (t:Wn Psi (∑i∈S,(a i:ℂ)•x i)<=M)
 (hk:∀n,g=2*n+1->Psi (∑i∈S,(a i:ℂ)•x i) (2*n+1) <=
  ww n*(2*Wn Psi (∑i∈S,(a i:ℂ)•x i)+2*B) +
   dK S (λi=>a i*Psi (x i) (2*n+1))+e1) :
 Psi (∑i∈S,(a i:ℂ)•x i) g<=(2*M+2*B)*wt g+P+∑i∈S,E i+e1:=by
 have l:=Ce S a ha1
 have v:=sum_nonneg λi (_:i∈S)=>d i
 obtain⟨r,rfl | rfl⟩:=Nat.even_or_odd' g
 ·rw[show wt (2*r)=0 from if_neg (by omega),mul_zero,dM,h.even,aR]
  by_cases e:∃i∈S,x i r≠0
  ·obtain⟨i,b,s⟩:=e
   rw[sum_eq_single i (λj _ o=>?_) λc=>(c b).elim,<-h.even,oE h,aF,
    aG (ha0 i)]
   ·linarith[k i b,single_le_sum (λi _=>d i) b,bW (h.nonneg (x i) (2*r)) (l i b)]
   ·by_contra c
    have q:=yU m x hx i r s
    have f:=yU m x hx j r λu=>c (by rw[aJ,u,cQ])
    have y:=hm.lt_iff_lt.mp (q.1.trans_lt f.2)
    have w:=hm.lt_iff_lt.mp (f.1.trans_lt q.2)
    omega
  ·rw[sum_eq_zero λj o=>by rw[aJ,not_not.mp λc=>e ⟨j,o,c⟩,cQ],
    show n2 0=0 by simp[n2]]
   linarith
 ·rw[show wt (2*r+1)=ww r by
   rw[wt,if_pos (by omega)]
   congr 1
   omega]
  have f:dK S (λi=>a i*Psi (x i) (2*r+1))<=P+∑i∈S,E i:=by
   refine (Cc (λi _=>aD (ha0 i) (h.nonneg _ _)) λi b=>
    (by linarith[iM (k i b) (ha0 i)]:_<=P*a i+a i*E i)).trans
    ((pD _ _ _).trans (bC ?_ ?_))
   ·rw[Cb _ _ p]
    exact eW p (qV cK (by rwa [gO]))
   ·exact (Ca λi _=>aD (ha0 i) (d i)).trans
     (sum_le_sum λi b=>bW (d i) (l i b))
  linarith[hk r rfl,iM t (dR r).le]
variable {p:ℕ->ℝ}(hp0:∀g,0<=p g){t:ℕ->ℕ}(ht:StrictMono t){T0 k:ℕ}{e B:ℝ}(he:0<e)
 {J:ℕ->Set ℕ} (hJa:Antitone J) (hJ:∀n,yT Psi x n k B (e/2^(2*n+1+1)) (J n))
 (hk:#S<=k) (hS0:∀i∈S,T0<=i/\i∈J T0) (hS1:∀i∈S,∀j∈S,i<j->j∈J (t (i+1)))
include hp0 ht he hJa hJ hk hS0 hS1
theorem Fl (g:ℕ):
 Psi (∑i∈S,(a i:ℂ)•x i) g<=∑i∈S,a i*win (t i) (t (i+1)) (Psi (x i)) g+p g +
  (2*Wn Psi (∑i∈S,(a i:ℂ)•x i)+2*B)*wt g +
  (∑i∈S,vS Psi x p t i g+(if T0<=g then p g else 0)+e/2^(g+1)):=by
 classical
 obtain⟨i0,q,l⟩:=Fq ht hJa hS0 hS1 g
 have d:=(sum_le_sum_of_subset_of_nonneg (filter_subset (i0<·) S) λi _ _=>aB (a i)).trans ha1
 have f:=hp0 g
 have w:=Fm h hm hx ha0 d g f (λi=>Ek h x p t i g) (λi b=>by
  unfold vS
  rw[if_pos (l i (mem_filter.mp b).1 (mem_filter.mp b).2).1]
  have:=h.nonneg (x i) g
  have:=iC (Psi (x i) g-p g)
  split_ifs<;>linarith) (B:=B) (by positivity:0<=e/2^(g+1)) (Fo h hm hx i0) λn j=>by
  have:=hJ n _ (λi b=>(l i (mem_filter.mp b).1 (mem_filter.mp b).2).2 n j)
   ((card_le_card (filter_subset _ _)).trans hk) a ha0 d
  rwa [<-j]at this ⊢
 have o:∀i∈S.filter (¬ i0<·),a i*Psi (x i) g<=a i*win (t i) (t (i+1)) (Psi (x i)) g +
  vS Psi x p t i g+if i=i0 then (if T0<=g then p g else 0) else 0:=by
  intro i b
  have ⟨b,k⟩:=mem_filter.mp b
  have c:=q i b k
  have:=h.nonneg (x i) g
  have:=aD (ha0 i) this
  have:=bW (h.nonneg (x i) g) (Ce S a ha1 i b)
  have:=iC (Psi (x i) g-p g)
  have:=gJ (Psi (x i) g-p g)
  have:=ht (lt_add_one i)
  unfold vS win
  split_ifs<;>first | omega | linarith
 have c:=sum_le_sum o
 simp only[sum_add_distrib,sum_ite_eq']at c
 have m:=sR h (∑i∈S with i0< i,(a i:ℂ)•x i) (∑i∈S with ¬ i0< i,(a i:ℂ)•x i) g
 rw[sum_filter_add_sum_filter_not]at m
 have v:=Fp h (S:=S.filter (¬ i0<·)) (x:=x) ha0 g
 have u:=sum_filter_add_sum_filter_not S (i0<·) λi=>vS Psi x p t i g
 have s:=sum_filter_add_sum_filter_not S (i0<·) λi=>a i*win (t i) (t (i+1)) (Psi (x i)) g
 have r:0<=∑i∈S with i0< i,a i*win (t i) (t (i+1)) (Psi (x i)) g:=sum_nonneg λi _=>
  aD (ha0 i) (xJ (h.nonneg _ _))
 split_ifs at c ⊢<;>linarith
theorem Fc (hB:∀i,Wn Psi (x i)<=B)(m:∀N,dK (range N) p<=B)
 (y:∀i,dK (range (t i)) (λg=>|Psi (x i) g-p g|)<=1/2^i)
 (w:∀i N,dK (Ico (t (i+1)) N) (Psi (x i))<=1/2^i) (z:4*e<=B)
 (v:∀N,dK (Ico T0 N) p<=e) (n:∀i∈S,(2:ℝ)/2^i<=e/(k+1)) :
 Wn Psi (∑i∈S,(a i:ℂ)•x i)<=3*B/\∃D:ℕ->ℝ,(∀g,0<=D g) /\
  (∀N,dK (range N) D<=e+e+e) /\
  ∀g,Psi (∑i∈S,(a i:ℂ)•x i) g<=∑i∈S,a i*win (t i) (t (i+1)) (Psi (x i)) g +
   p g+10*B*wt g+D g:=by
 classical
 have d:=Fl h hm hx ha0 ha1 hp0 ht he hJa hJ hk hS0 hS1
 have hB0:0<=B:=by linarith
 set M:=Wn Psi (∑i∈S,(a i:ℂ)•x i)
 have C:0<=M:=dU _
 have hc:0<=2*M+2*B:=by positivity
 have o (N):dK (range N) (λg=>∑i∈S,vS Psi x p t i g+(if T0<=g then p g else 0) +
  e/2^(g+1))<=e+e+e:=by
  refine (pD _ _ _).trans (bC ((pD _ _ _).trans (bC ?_
   ((Cd _ _ _ _ λg c b=>mem_Ico.mpr ⟨b,mem_range.mp c⟩).trans (v N)))) (Fr e he.le N))
  refine (Fn _ S _).trans ((sum_le_sum λi f=>(?_:_<=(1:ℝ)/2^i+1/2^i).trans
   ((by ring:_=(2:ℝ)/2^i).trans_le (n i f))).trans ?_)
  ·exact (pD _ _ _).trans (bC ((Cd _ _ _ _ λg _ c=>mem_range.mpr c).trans (y i))
    ((Cd _ _ _ _ λg c b=>mem_Ico.mpr ⟨b,mem_range.mp c⟩).trans (w i N)))
  ·rw[sum_const,bA,<-eG,dF (by positivity)]
   have:(#S:ℝ)<=k:=by exact_mod_cast hk
   nlinarith
 have u (N):dK (range N) (λg=>∑i∈S,a i*win (t i) (t (i+1)) (Psi (x i)) g)<=B:=by
  have l:(λg=>∑i∈S,a i*win (t i) (t (i+1)) (Psi (x i)) g) =
   λg=>∑i∈S with t i<=g/\g<t (i+1),a i*Psi (x i) g:=by
   funext g
   simp only[sum_filter,win,mul_ite,mul_zero]
  rw[l]
  refine qV hB0 ((Cf S _ _ (λg=>filter_subset _ _) (λg=>?_) _).trans ?_)
  ·refine card_le_one.mpr λi f j s=>?_
   have r:=(mem_filter.mp f).2
   have q:=(mem_filter.mp s).2
   have F:=ht.lt_iff_lt.mp (r.1.trans_lt q.2)
   have E:=ht.lt_iff_lt.mp (q.1.trans_lt r.2)
   omega
  ·refine (sum_le_sum λi _=>?_:_<=∑i∈S,a i^2*B^2).trans ?_
   ·simp only[bK]
    rw[<-mul_sum,<-tY]
    exact iM (aI (tZ _ _) ((yV h _ _).trans (hB i)) 2)
     (aB _)
   ·rw[<-sum_mul]
    exact bW (aB _) ha1
 have A:M<=B+B+(2*M+2*B)*(1/50)+(e+e+e):=by
  refine b7.mpr ⟨by positivity,g5 (λ_=>aB _) λN=>?_⟩
  rw[<-tY]
  refine aI (tZ _ _) ((Cc (λg _=>h.nonneg _ _) λg _=>d g).trans
   ((pD _ _ _).trans (bC ((pD _ _ _).trans (bC ((pD _ _ _).trans
    (bC (u N) (m N))) ?_)) (o N)))) 2
  rw[Cb _ _ hc]
  exact iM (Fs N) hc
 refine⟨by linarith,_,λg=>bZ (bZ (sum_nonneg λi _=>Ek h x p t i g) (xJ (hp0 g)))
  (by positivity),o,λg=>(d g).trans ?_⟩
 ·have l:0<=wt g:=by
   exact xJ (dR _).le
  have:=yS (by linarith:2*M+2*B<=10*B) l
  linarith
end
theorem xH (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) (m:ℕ->ℕ) (hm:StrictMono m)
 (V:Fin 4->ℕ->Vec) (hV:∀l i,cut (m i) (m (i+1)) (V l i)=V l i)
 (B:ℝ) (hB0:0<B) (hB:∀l i,Wn Psi (V l i)<=B) :
 ∃(ph t:ℕ->ℕ) (p:Fin 4->ℕ->ℝ),StrictMono ph/\StrictMono t /\
  (∀l g,0<=p l g)/\(∀l,Summable (λg=>p l g^2))/\(∀l,∑' g,p l g^2<=B^2) /\
  (∀l g,Tendsto (λi=>Psi (V l (ph i)) g) atTop (nhds (p l g))) /\
  ∀(k:ℕ) (e:ℝ),0<e->∃ps:ℕ->ℕ,StrictMono ps /\
   ∀(S:Finset ℕ) (a:ℕ->ℝ),S.card<=k->(∀i,0<=a i)->∑i∈S,a i^2<=1 ->
    ∀l,Wn Psi (∑i∈S,(a i:ℂ)•V l (ph (ps i)))<=3*B+e /\
     ∃D:ℕ->ℝ,(∀g,0<=D g)/\Summable (λg=>D g^2)/\∑' g,D g^2<=e^2 /\
      ∀g,Psi (∑i∈S,(a i:ℂ)•V l (ph (ps i))) g <=
       ∑i∈S,a i*win (t (ps i)) (t (ps i+1)) (Psi (V l (ph (ps i)))) g +
        p l g+10*B*wt g+D g:=by
 classical
 obtain⟨p,f,Y,E⟩:=Fu h V B hB
 obtain⟨ph,t,v,ht,z,E,h2⟩:=Ft (λl i g=>Psi (V l i) g) p (λl i=>cH h _) f Y E
 have hp0 l g:0<=p l g:=ge_of_tendsto' (z l g) λi=>h.nonneg _ _
 have w l N:∑g∈range N,p l g^2<=B^2:=by
  refine qO (fT (range N) λg _=>(z l g).pow 2) λi=>?_
  rw[<-tY]
  exact aI (tZ _ _) ((yV h _ _).trans (hB l _)) 2
 have G l:=mO (λ_=>aB _) (w l)
 refine⟨ph,t,p,v,ht,hp0,G,λl=>g5 (λ_=>aB _) (w l),z,?_⟩
 intro k e he
 have u:StrictMono λi=>m (ph i):=hm.comp v
 have hx l i:cut (m (ph i)) (m (ph (i+1))) (V l (ph i))=V l (ph i):=by
  ext1 q
  rw[a8]
  split_ifs with C
  ·rfl
  ·by_contra X
   have o:=yU m (V l) (hV l) _ q (o1 X)
   exact C ⟨o.1,o.2.trans_le (hm.monotone (v (lt_add_one i)))⟩
 obtain⟨d,M,ha,L⟩:∃d:ℝ,0<d/\4*d<=e/\4*d<=B:=
  ⟨min e B/4,by have:=lt_min he hB0;positivity,by linarith[dE e B],by linarith[cU e B]⟩
 obtain⟨T0,Z⟩:=(iS.mpr λl=>Ej (p l) (G l) d M).exists
 obtain⟨J,hJa,hJ⟩:=Fw
  (λn J=>∀l,yT Psi (λi=>V l (ph i)) n k B (d/2^(2*n+1+1)) J)
  λn I hI=>Fy hA hsg h _ u (λl i=>V l (ph i)) hx B hB0 (λl i=>hB l _) n k _ (by positivity) I hI
 have W:0<d/(k+1):=by positivity
 obtain⟨J0,C⟩:=j0 (2/(d/(k+1))) vP
 obtain⟨ps,o,U⟩:=nS (λi=>(T0<=i/\i∈J T0)/\J0<=i)
  (λi j=>i<j/\j∈J (t (i+1))) λs _=>by
   obtain⟨y,F,h0⟩:=(hJ (T0+J0+s.sup λi=>i+t (i+1))).1.exists_gt
    (T0+J0+s.sup λi=>i+t (i+1))
   refine⟨y,⟨⟨by omega,hJa (by omega) F⟩,by omega⟩,λx hx=>?_⟩
   have:=le_sup (f:=λi=>i+t (i+1)) hx
   exact⟨by omega,hJa (by omega) F⟩
 have r:StrictMono ps:=λa b Q=>(U a b Q).1
 refine⟨ps,r,λS a hk ha0 ha1 l=>?_⟩
 obtain⟨b,O,P⟩:∃b:ℕ->ℝ,(∀i,0<=b i)/\∀j,b (ps j)=a j:=
  ⟨λi=>a (Function.invFun ps i),λi=>ha0 _,λj=>
   cD a (rJ r.injective j)⟩
 have c:Set.InjOn ps (S:Set ℕ):=r.injective.injOn
 have hc:=Fc h u (hx l) (S:=S.image ps) (B:=B) O (by simpa only[sum_image c,P] using ha1) (hp0 l)
  ht M hJa (λn=>(hJ n).2 l) (card_image_le.trans hk) (T0:=T0) (by
   intro i c
   obtain⟨j,-,rfl⟩:=mem_image.mp c
   exact (o j).1) (by
   intro i c i' K H
   obtain⟨j,-,rfl⟩:=mem_image.mp c
   obtain⟨j',-,rfl⟩:=mem_image.mp K
   exact (U j j' (r.lt_iff_lt.mp H)).2) (λi=>hB l _) (λN=>qV hB0.le (w l N)) (E l) (h2 l)
  L (Z l) (by
   intro i c
   obtain⟨j,-,rfl⟩:=mem_image.mp c
   rw[kS W]at C
   rw[dF (by positivity)]
   nlinarith[fU (one_le_two (α:=ℝ)) (o j).2])
 simp only[sum_image c,P]at hc
 obtain⟨h7,D,R,hD,h8⟩:=hc
 have T N:∑g∈range N,D g^2<=e^2:=by
  rw[<-tY]
  exact aI (tZ _ _) ((hD N).trans (by linarith)) 2
 exact⟨by linarith,D,R,mO (λ_=>aB _) T,
  g5 (λ_=>aB _) T,h8⟩
end
section
open Finset Filter
abbrev AK (D:ℕ->ℝ) (e:ℝ):=(∀g,0<=D g)/\Summable (λg=>D g^2)/\∑' g,D g^2<=e
theorem Az (n:ℕ)(h:0<n):(n:ℝ)*(1/√n)^2=1:=by
 have:(0:ℝ)<n:=by exact_mod_cast h
 rw[mG,a9 this.le]
 field_simp
theorem zW (K:Finset ℕ)(w:ℝ)(d:K.card*w^2<=1)(f:ℕ->ℕ->ℝ)(c:∀i,Summable λg=>f i g^2):
 Summable (λg=>(∑i∈K,w*f i g)^2)/\∑' g,(∑i∈K,w*f i g)^2<=∑i∈K,∑' g,f i g^2:=by
 have h g:(∑i∈K,w*f i g)^2<=∑i∈K,f i g^2:=by
  have a:=sum_mul_sq_le_sq_mul_sq K (λ_=>w) (f · g)
  have b:0<=∑i∈K,f i g^2:=by positivity
  simp only[sum_const,bA]at a
  nlinarith only[a,b,d]
 have s:=o7 λi (_:i∈K)=>c i
 have t:=fJ (λ_=>aB _) h s
 exact⟨t,(t.tsum_le_tsum h s).trans_eq (j3 λi _=>c i)⟩
theorem DQ (x:Bool->Fin 4->ℕ->ℝ)(lo d:ℕ)(H:lo<d)(hx:∀b l g,x b l g≠0->lo<=g/\g<d)
 (n:∀b l,∑g∈range d,x b l g^2<=1) :
 ∃mu,j7 mu lo d/\∀b l g,x b l g^2<=9*mu g:=by
 set M:ℕ->ℝ:=λg=>∑i:Bool×Fin 4,x i.1 i.2 g^2+if g=lo then 1 else 0 with h
 set W:=∑g∈range d,M g with m
 have e:W=∑i:Bool×Fin 4,∑g∈range d,x i.1 i.2 g^2+1:=by
  rw[m,h,sum_add_distrib,sum_comm,sum_ite_eq',if_pos (mem_range.2 H)]
 have a:1<=W:=by
  have:0<=∑i:Bool×Fin 4,∑g∈range d,x i.1 i.2 g^2:=by positivity
  linarith
 have b:W<=9:=by
  have:=(sum_le_sum λ(i:Bool×Fin 4) (_:i∈univ)=>n i.1 i.2).trans_eq (show _=(8:ℝ) by norm_num)
  linarith
 have c g:0<=M g:=by simp only[h];positivity
 refine⟨λg=>M g/W,⟨λg=>eD (c g) (by linarith),λg j=>?_,by rw[<-sum_div];exact tI (by linarith)⟩,λb l g=>?_⟩
 ·by_contra k
  have u b l:x b l g=0:=by_contra λv=>k (hx _ _ _ v)
  have v:g≠lo:=by rintro rfl;exact k ⟨le_rfl,H⟩
  simp[h,u,v]at j
 ·have u:x b l g^2<=∑i:Bool×Fin 4,x i.1 i.2 g^2:=single_le_sum (f:=λi:Bool×Fin 4=>x i.1 i.2 g^2) (λ_ _=>aB _) (mem_univ (b,l))
  have v:M g<=9*(M g/W):=by
   rw[lA,iB (by linarith)]
   nlinarith[c g]
  refine .trans ?_ v
  simp only[h]
  split_ifs<;>linarith
theorem Bm (be:Fin 4->ℕ->(ℕ →₀ ℝ))(t:ℕ->ℕ)(ht:StrictMono t)(h:∀l g,Tendsto (λi=>be l i g) atTop (nhds 0)):
 ∃lo c:ℕ->ℕ,(∀i,lo i<=t i/\t (i+1)<=c i/\lo i<c i)/\Tendsto lo atTop atTop/\(∀l i g,be l i g≠0->g<c i) /\
  ∀l i,∑g∈range (lo i),be l i g^2<=1/((lo i:ℝ)+1):=by
 classical
 let Q i (N:ℕ):=∑l,∑g∈range N,be l i g^2<=1/((N:ℝ)+1)
 refine⟨λi=>Nat.findGreatest (Q i) (t i),λi=>t (i+1)+∑l,((be l i).support.sup id+1),λi=>⟨Nat.findGreatest_le _,oM _ _,
  (Nat.findGreatest_le _).trans_lt ((ht i.lt_succ_self).trans_le (oM _ _))⟩,tendsto_atTop.2 λN=>?_,λl i g d=>?_,λl i=>?_⟩
 ·have a:Tendsto (λi=>∑l,∑g∈range N,be l i g^2) atTop (nhds (∑_l:Fin 4,∑_g∈range N,(0:ℝ)^2)):=
   fT _ λl _=>fT _ λg _=>(h l g).pow 2
  filter_upwards [a.eventually_lt_const (u:=1/((N:ℝ)+1)) (by simp;positivity),eventually_ge_atTop N] with i u v
  exact Nat.le_findGreatest (v.trans ht.le_apply) u.le
 ·have a:g<=(be l i).support.sup id:=j8 (f:=id) (aM.2 d)
  have b:=single_le_sum (f:=λl=>(be l i).support.sup id+1) (λ_ _=>dS _) (mem_univ l)
  exact ((dZ a).trans_le b).trans_le (uA _ _)
 ·exact (single_le_sum (f:=λl=>∑g∈range (Nat.findGreatest (Q i) (t i)),be l i g^2) (λ_ _=>by positivity) (mem_univ l)).trans
   (Nat.findGreatest_spec (P:=Q i) (dS _) (by simp[Q]))
theorem EE (q:ℕ)(J:ℕ->Finset ℕ)(b:ℕ->ℝ)(f:∀j,0<=b j)(d:∀i j,i≠j->Disjoint (J i) (J j)):
 ∃a:ℕ->ℝ,(∀n,0<=a n)/\(∀n∉(range q).biUnion J,a n=0)/\∀(E:Type) [AddCommMonoid E] (G:ℝ->ℕ->E),
  ∑n∈(range q).biUnion J,G (a n) n=∑j∈range q,∑n∈J j,G (b j) n:=by
 refine⟨λn=>∑j∈range q,if n∈J j then b j else 0,λn=>sum_nonneg λj _=>by split_ifs<;>simp[f],
  λn h=>sum_eq_zero λj k=>if_neg λl=>h (mem_biUnion.2 ⟨j,k,l⟩),λE _ G=>?_⟩
 rw[sum_biUnion λi _ j _=>d i j]
 exact sum_congr rfl λj e=>sum_congr rfl λn c=>cD (G · n)
  ((sum_eq_single_of_mem j e λi _ k=>if_neg λl=>fQ.1 (d i j k) l c).trans (if_pos c))
theorem B7 (f u:ℕ->ℕ)(a:Tendsto f atTop atTop)(N:ℕ):
 ∃s:ℕ->ℕ,StrictMono s/\∀k,N<=f (s k)/\N<=s k/\u (s k)<=f (s (k+1)):=by
 have h n:∃n',n<n'/\u n<=f n'/\N<=f n'/\N<=n':=
  ((eventually_gt_atTop n).and ((a.eventually_ge_atTop _).and ((a.eventually_ge_atTop N).and (eventually_ge_atTop N)))).exists
 choose x h using h
 have e k:x^[k+1] 0=x (x^[k] 0):=eK _ _ _
 refine⟨λk=>x^[k+1] 0,fB λk=>?_,λk=>⟨?_,?_,?_⟩⟩<;>simp only[e]
 exacts [(h _).1,(h _).2.2.1,(h _).2.2.2,(h _).2.1]
theorem wP (I:Finset ℕ)(b:I.Nonempty)(x mu:ℕ->ℝ)(d:∀i j,i≠j->mu i=0\/mu j=0)(h:∀i,x i^2<=9*mu i):
 ∑i∈I,1/√I.card*x i<=3*√(1/(I.card:ℝ)*∑i∈I,mu i):=by
 have c:(0:ℝ)<I.card:=by exact_mod_cast b.card_pos
 have z i (k:mu i=0):x i=0:=by
  have:=h i
  rw[k,mul_zero]at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (this.antisymm (aB _))
 have s:∑i∈I,x i*x i<=9*∑i∈I,mu i:=by
  rw[mul_sum]
  exact sum_le_sum λi _=>by nlinarith only[h i]
 rw[show (3:ℝ)=√(3^2) by simp,<-gT (by positivity)]
 refine b8 ?_
 rw[<-mul_sum,bK,mG,gO,a9 c.le,sq (∑i∈I,x i),sum_mul_sum,
  sum_congr rfl λi a=>sum_eq_single_of_mem i a λj _ e=>(d i j e.symm).elim (λu=>by rw[z i u,zero_mul]) λu=>by rw[z j u,mul_zero]]
 have:=aA s (by positivity:0<=1/(I.card:ℝ))
 linarith
theorem AJ {mu:ℕ->ℝ}{a b a' b':ℕ}(h:j7 mu a b)(d:a'<=a)(c:b<=b'):j7 mu a' b':=
 ⟨h.1,λg k=>⟨d.trans (h.2.1 g k).1,(h.2.1 g k).2.trans_le c⟩,(sum_subset (range_mono c) λg _ k=>
  by_contra λl=>k (mem_range.2 (h.2.1 g l).2)).symm.trans h.2.2⟩
theorem EF {I:Finset ℕ}(d:I.Nonempty){mu:ℕ->ℕ->ℝ}{a b:ℕ}(h:∀i∈I,j7 (mu i) a b):
 j7 (λg=>1/(I.card:ℝ)*∑i∈I,mu i g) a b:=
 ⟨λg=>aD (by positivity) (sum_nonneg λi c=>(h i c).1 g),λg k=>by
  obtain⟨i,c,u⟩:=exists_ne_zero_of_sum_ne_zero (o8 k)
  exact (h i c).2.1 g u,by
  rw[<-mul_sum,sum_comm,sum_congr rfl λi c=>(h i c).2.2]
  simp[d.ne_empty]⟩
theorem CY {nu:ℕ->ℕ->ℝ}{a b:ℕ->ℕ}(h:∀i,j7 (nu i) (a i) (b i))(m:∀i j,i<j->b i<=a j)(g i j:ℕ)(e:i≠j):
 nu i g=0\/nu j g=0:=by
 by_contra! k
 have u:=(h i).2.1 g k.1
 have v:=(h j).2.1 g k.2
 rcases e6 e with k | k<;>have:=m _ _ k<;>omega
theorem B9 (a b:ℕ)(K:Finset ℕ)(c:ℂ)(F:ℕ->Vec)(h:∀i∈K,∃a' b',a<=a'/\b'<=b/\cut a' b' (F i)=F i):
 cut a b (∑i∈K,c•F i)=∑i∈K,c•F i:=by
 rw[cut,d5]
 intro n d
 rw[aR]at d
 obtain⟨i,e,k⟩:=exists_ne_zero_of_sum_ne_zero d
 obtain⟨a',b',u,v,w⟩:=h i e
 rw[cut,d5]at w
 have:=w n λz=>k (by rw[aJ,z,cQ])
 omega
theorem ED (g:ℕ):0<=wt g:=by
 unfold wt ww
 split_ifs<;>positivity
theorem DR (p:Fin 4->ℕ->ℝ)(a:∀l,Summable (λg=>p l g^2)):Summable (λg=>(∑l,2*p l g+60*wt g)^2):=by
 have b:Summable (λg=>wt g^2):=.of_nonneg_of_le (λg=>aB _) (λg=>by
  unfold wt ww
  split_ifs
  ·rw[<-mD,<-k7]
   exact o9 (by norm_num) (by norm_num) (by omega:g<=_)
  ·simp) (k0 (by norm_num) (by norm_num:(1/2:ℝ)<1))
 refine .of_nonneg_of_le (λg=>aB _) (λg=>?_) (((o7 λl (_:l∈univ)=>a l).mul_left 32).add (b.mul_left 7200))
 simp only[Fin.sum_univ_four]
 nlinarith only[aB (p 0 g-p 1 g),aB (p 0 g-p 2 g),aB (p 0 g-p 3 g),aB (p 1 g-p 2 g),aB (p 1 g-p 3 g),
  aB (p 2 g-p 3 g),aB (2*(p 0 g+p 1 g+p 2 g+p 3 g)-60*wt g)]
theorem B6 (q:ℕ)(w:ℝ)(f:0<=w)(o:w<=1)(t ps:ℕ->ℕ)(ht:StrictMono t)(d:StrictMono ps)(u:ℕ->ℕ->ℝ)(v:ℕ->ℝ)(R:ℝ)
 (g:ℕ) (l:∀j,0<=v j) (e:0<=R) (h:∀j,u j g<=v j+R) :
 ∑j∈range q,w*win (t (ps j)) (t (ps j+1)) (u j) g<=∑j∈range q,w*v j+R:=by
 have a:∑j∈range q,(if t (ps j)<=g/\g<t (ps j+1) then R else 0)<=R:=by
  rw[<-sum_filter,sum_const,bA]
  refine bW e (Nat.cast_le_one.2 (card_le_one.2 λi n j m=>?_))
  have b:=(mem_filter.1 n).2
  have c:=(mem_filter.1 m).2
  rcases l5 i j with k | k | k
  ·have:=ht.monotone (d k)
   dsimp at this
   omega
  ·exact k
  ·have:=ht.monotone (d k)
   dsimp at this
   omega
 refine (sum_le_sum λj _=>?_).trans (sum_add_distrib.trans_le (by gcongr))
 unfold win
 split_ifs
 ·nlinarith only[aA (h j) f,aC o e]
 ·simpa using aD f (l j)
theorem B8 (q:ℕ)(h:0<q)(nu:ℕ->ℕ->ℝ)(o:∀j g,0<=nu j g)(d:∀g i j,i≠j->nu i g=0\/nu j g=0)(c:ℕ->ℝ)(a:∀g,0<=c g)
 (e1 ep e:ℝ) (hc:∀b,∑g∈range b,|(1/(q:ℝ))*∑j∈range q,nu j g-c g^2|<=e1) (F:ℕ->ℕ->ℝ) (f:∀j,AK (F j) (ep*(1/2)^j))
 (m:0<=ep) (G:ℕ->ℝ) (hG:AK G ((e/4)^2)) (n:27*e1+6*ep<=e^2/2) :
 ∃D,AK D (e^2)/\∀g,∑j∈range q,1/√q*(3*√(nu j g)+F j g)+G g<=3*c g+D g:=by
 obtain⟨a1,a2⟩:=zW (range q) (1/√q) (by rw[card_range];exact (Az q h).le) F λj=>(f j).2.1
 have a3:=a2.trans (sum_le_sum λj _=>(f j).2.2)
 rw[<-mul_sum]at a3
 have a4:=aA (sum_geometric_two_le q) m
 set B:ℕ->ℝ:=λg=>∑j∈range q,1/√q*F j g with hB
 have B0 g:0<=B g:=sum_nonneg λj _=>aD (by positivity) ((f j).1 g)
 set X:ℕ->ℝ:=λg=>|(1/(q:ℝ))*∑j∈range q,nu j g-c g^2| with p
 have X0 g:0<=X g:=gJ _
 have Xs:Summable X:=mO X0 hc
 have Xt:=g5 X0 hc
 have z g:(3*√(X g)+B g+G g)^2<=27*X g+3*B g^2+3*G g^2:=by
  nlinarith only[a9 (X0 g),aB (3*√(X g)-B g),aB (3*√(X g)-G g),aB (B g-G g)]
 have s:=(Xs.mul_left 27).add (a1.mul_left 3)
 have s2:=s.add (hG.2.1.mul_left 3)
 have s1:=fJ (λ_=>aB _) z s2
 refine⟨λg=>3*√(X g)+B g+G g,⟨λg=>bZ (bZ (by positivity) (B0 g)) (hG.1 g),s1,(s1.tsum_le_tsum z s2).trans ?_⟩,λg=>?_⟩
 ·rw[s.tsum_add (hG.2.1.mul_left 3),(Xs.mul_left 27).tsum_add (a1.mul_left 3),iT,iT,iT]
  nlinarith only[Xt,a3,a4,hG.2.2,n,aB e]
 ·have k:=wP (range q) ⟨0,mem_range.2 h⟩ (λj=>3*√(nu j g)) (λj=>nu j g) (d g) λj=>by
   rw[bK,a9 (o j g)];norm_num
  simp only[card_range]at k
  have l:√((1/(q:ℝ))*∑j∈range q,nu j g)<=c g+√(X g):=by
   rw[sA (bZ (a g) (by positivity))]
   have:_<=X g:=iC _
   nlinarith only[this,a9 (X0 g),aD (a g) (aQ (X g))]
  simp only[nA,sum_add_distrib]at k ⊢
  linarith
theorem Bn (K:Finset ℕ)(w v:ℝ)(F:ℕ->Vec):∑i∈K,((w*v:ℝ):ℂ)•F i=(w:ℂ)•∑i∈K,(v:ℂ)•F i:=by
 rw[sum_congr rfl λi _=>show _=(w:ℂ)•((v:ℂ)•F i) by rw[cJ];exact mul_smul (w:ℂ) (v:ℂ) (F i)]
 exact (fF (r:=(w:ℂ)) (f:=λi=>(v:ℂ)•F i) (s:=K)).symm
end
open Finset Filter in
set_option maxHeartbeats 4000000 in
theorem Bj (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) (m:ℕ->ℕ) (hm:StrictMono m)
 (V:Fin 4->ℕ->Vec) (hV:∀l i,cut (m i) (m (i+1)) (V l i)=V l i)
 (hB:∀l i,Wn Psi (V l i)<=1)
 (al:Fin 4->ℕ->(ℕ →₀ ℝ)) (h8:∀l i g,0<=al l i g)
 (h7:∀l i,∑g∈(al l i).support,al l i g^2<=1)
 (h6:∀l g,Tendsto (λi=>al l i g) atTop (nhds 0)) :
 ∃P:ℕ->ℝ,(∀g,0<=P g)/\Summable (λg=>P g^2) /\
  ∀(Q T:ℕ) (e:ℝ),0<e->∃(S:Finset ℕ) (a:ℕ->ℝ),∃c∈A Q,
   (∀i∈S,T<=i)/\(∀i,0<=a i)/\(∀i,i∉S->a i=0)/\∑i∈S,a i^2=1 /\
   ∀l,Wn Psi (∑i∈S,(a i:ℂ)•V l i)<=100 /\
    ∃D:ℕ->ℝ,(∀g,0<=D g)/\Summable (λg=>D g^2)/\∑' g,D g^2<=e^2 /\
     (∀g,Psi (∑i∈S,(a i:ℂ)•V l i) g<=100*c g+P g+D g) /\
     (∀g,∑i∈S,a i*al l i g<=100*c g+D g):=by
 classical
 obtain⟨ph,t,p,H,ht,hp0,s,-,-,U⟩:=xH hA hsg h m hm V hV 1 sS hB
 obtain⟨lo,y,Y,h5,C,h4⟩:=Bm (λl i=>al l (ph i)) t ht λl g=>(h6 l g).comp H.tendsto_atTop
 have wt0:=ED
 refine⟨λg=>∑l,2*p l g+60*wt g,λg=>bZ (sum_nonneg λl _=>aD uV.le (hp0 l g)) (aD (by norm_num) (wt0 g)),
  DR p s,λQ T e he=>?_⟩
 have J i:∃mu,j7 mu (lo i) (y i)/\∀b l g,(bif b then win (t i) (t (i+1)) (Psi (V l (ph i))) g else if lo i<=g then al l (ph i) g else 0)^2<=9*mu g:=by
  obtain⟨a1,a2,a3⟩:=Y i
  refine DQ _ _ _ a3 ?_ ?_
  ·rintro (_ | _) l g k
   ·simp only[cond_false,ne_eq,ite_eq_right_iff,Classical.not_imp]at k
    exact⟨k.1,C l i g k.2⟩
   ·simp only[win,cond_true,ne_eq,ite_eq_right_iff,Classical.not_imp]at k
    have:=k.1
    omega
  ·rintro (_ | _) l
   ·refine (sum_le_sum (g:=λg=>al l (ph i) g^2) λg _=>?_).trans ((sum_subset (λg k=>mem_range.2 (C l i g (aM.1 k)))
     λg _ k=>by rw[aL.1 k];norm_num).ge.trans (h7 l (ph i)))
    simp only[cond_false]
    split_ifs<;>simp[aB]
   ·have k:=(cH h (V l (ph i))).sum_le_tsum (range (y i)) λg _=>aB _
    refine (sum_le_sum λg _=>?_).trans (k.trans ((sA sS.le).1 (hB l (ph i)) |>.trans_eq (gO 2)))
    simp only[win,cond_true]
    split_ifs<;>simp[aB]
 choose mu J W using J
 obtain⟨q,L,Good,K,hd,ha⟩:=hA.select Q (e^2/108) (by positivity)
 obtain⟨ep,h0,h1,h2⟩:∃ep:ℝ,0<ep/\ep<=1/\ep<=e^2/24:=⟨min 1 (e^2/24),by positivity,dE _ _,cU _ _⟩
 have stage M:∃(I:Finset ℕ) (M':ℕ) (nu:ℕ->ℝ),M<M'/\I.Nonempty/\(∀n∈I,M<=n/\n<M')/\j7 nu M M'/\Good M nu /\
  ∀l,Wn Psi (∑n∈I,((1/√I.card:ℝ):ℂ)•V l n)<=4/\∃D,AK D (ep*(1/2)^M) /\
   ∀g,Psi (∑n∈I,((1/√I.card:ℝ):ℂ)•V l n) g<=3*√(nu g)+p l g+10*wt g+D g /\
    ∑n∈I,1/√I.card*al l n g<=3*√(nu g)+D g:=by
  have y0:0<ep*(1/2:ℝ)^M:=by positivity
  have y1:ep*(1/2:ℝ)^M<=1:=mul_le_one₀ h1 (by positivity) (uF (by norm_num) (by norm_num))
  generalize ep*(1/2:ℝ)^M=d at *
  obtain⟨ps,s,hc⟩:=U (L M) (d/2) (by positivity)
  obtain⟨N,hN⟩:=exists_nat_ge (4*(L M:ℝ)/d)
  obtain⟨nn,hn,hk⟩:=B7 (λk=>lo (ps k)) (λk=>y (ps k)) (h5.comp s.tendsto_atTop) (M+N)
  have mo:Monotone λk=>lo (ps (nn k)):=tS λk=>(Y _).2.2.le.trans (hk k).2.2
  have h' k:=J (ps (nn k))
  have dj:=CY h' λi j e=>(hk i).2.2.trans (mo e)
  obtain⟨I,hI,n0,hG⟩:=hd M (λk=>mu (ps (nn k))) _ mo ((oM M N).trans (hk 0).1) λk _=>AJ (h' k) le_rfl (hk k).2.2
  have inj:Injective λk=>ph (ps (nn k)):=(H.comp (s.comp hn)).injective
  have im {E:Type} [AddCommMonoid E] (f:ℕ->E):∑n∈I.image λk=>ph (ps (nn k)),f n=∑k∈I,f (ph (ps (nn k))):=sum_image λ_ _ _ _ e=>inj e
  have im' {E:Type} [AddCommMonoid E] (f:ℕ->E):∑n∈I.image nn,f n=∑k∈I,f (nn k):=sum_image λ_ _ _ _ e=>hn.injective e
  have bd k (u:k∈I):=single_le_sum (f:=λk=>ph (ps (nn k))+y (ps (nn k))) (λ_ _=>dS _) u
  have gk k:M+N<=ph (ps (nn k)):=(hk k).2.1.trans (s.le_apply.trans H.le_apply)
  have w:=Az I.card n0.card_pos
  have cL:I.card<=L M:=by simpa using card_le_card hI
  refine⟨I.image λk=>ph (ps (nn k)),M+1+∑k∈I,(ph (ps (nn k))+y (ps (nn k))),λg=>1/(I.card:ℝ)*∑k∈I,mu (ps (nn k)) g,
   by omega,n0.image _,?_,EF n0 λk u=>AJ (h' k) (by have:=(hk k).1;omega) (by have:=bd k u;omega),hG,?_⟩
  ·intro n z
   obtain⟨k,u,rfl⟩:=mem_image.1 z
   have:=bd k u
   have:=gk k
   omega
  simp only[im,card_image_of_injective _ inj]
  intro l
  obtain⟨c1,D,⟨D0,Ds,Dt,Db⟩⟩:=hc (I.image nn) (λ_=>1/√I.card) (card_image_le.trans cL) (λ_=>by positivity)
   (by rw[im',sum_const,bA];exact w.le) l
  simp only[im']at c1 Db
  set f:ℕ->ℕ->ℝ:=λk g=>if g<lo (ps (nn k)) then al l (ph (ps (nn k))) g else 0 with o
  have a1 k:∀g∉range (lo (ps (nn k))),f k g^2=0:=λg u=>by
   rw[mem_range]at u
   simp[o,u]
  have a2 k:∑' g,f k g^2<=1/((N:ℝ)+1):=by
   rw[tsum_eq_sum (a1 k)]
   refine ((sum_congr rfl λg u=>by simp only[o,if_pos (mem_range.1 u)]).le.trans (h4 l _)).trans (eH (by positivity) ?_)
   have:N<=lo (ps (nn k)):=(uA N M).trans (hk k).1
   exact_mod_cast Nat.succ_le_succ this
  obtain⟨b1,b2⟩:=zW I (1/√I.card) w.le f λk=>rN (a1 k)
  have b3:=b2.trans (sum_le_sum λk _=>a2 k)
  rw[sum_const,bA,mul_one_div,iB (by positivity)]at b3
  rw[dF y0]at hN
  have cL':(I.card:ℝ)<=L M:=by exact_mod_cast cL
  set E:ℕ->ℝ:=λg=>∑k∈I,1/√I.card*f k g with hE
  have b4:∑' g,E g^2<=d/4:=by
   by_contra! u
   nlinarith only[j1 u (by positivity:(0:ℝ)<N+1),b3,hN,cL',y0]
  have E0 g:0<=E g:=sum_nonneg λk _=>aD (by positivity) (by simp only[o];split_ifs;exacts [h8 _ _ _,le_rfl])
  have z g:(D g+E g)^2<=2*D g^2+2*E g^2:=by nlinarith only[aB (D g-E g)]
  have s2:=(Ds.mul_left 2).add (b1.mul_left 2)
  have s1:=fJ (λ_=>aB _) z s2
  refine⟨by linarith only[c1,y1],λg=>D g+E g,⟨λg=>bZ (D0 g) (E0 g),s1,(s1.tsum_le_tsum z s2).trans ?_⟩,λg=>⟨?_,?_⟩⟩
  ·rw[(Ds.mul_left 2).tsum_add (b1.mul_left 2),iT,iT]
   nlinarith only[Dt,b4,y0,y1]
  ·have u:=wP I n0 _ (λk=>mu (ps (nn k)) g) (dj g) λk=>W _ true l g
   simp only[cond_true]at u
   linarith only[Db g,E0 g,u]
  ·have u:=wP I n0 _ (λk=>mu (ps (nn k)) g) (dj g) λk=>W _ false l g
   have v:∑k∈I,1/√I.card*al l (ph (ps (nn k))) g=∑k∈I,1/√I.card*(if lo (ps (nn k))<=g then al l (ph (ps (nn k))) g else 0)+E g:=by
    rw[<-sum_add_distrib]
    refine sum_congr rfl λk _=>?_
    simp only[o]
    split_ifs<;>first | omega | ring
   simp only[cond_false]at u
   linarith only[u,v,D0 g]
 choose I M' nu hM hI F O hG hW D B hb using stage
 set R:ℕ->ℕ:=λr=>M'^[r] T with hR
 have Rs r:R (r+1)=M' (R r):=eK M' r T
 have Rm:StrictMono R:=fB λr=>by rw[Rs];exact hM _
 have h3 l r:AK (D (R r) l) (ep*(1/2)^r):=⟨(B _ l).1,(B _ l).2.1,(B _ l).2.2.trans
  (aA (o9 (by norm_num) (by norm_num) Rm.le_apply) h0.le)⟩
 obtain⟨f,t',p',o,h9,-,-,-,hj,hc⟩:=xH hA hsg h (λr=>m (R r)) (hm.comp Rm)
  (λl r=>∑n∈I (R r),((1/√(I (R r)).card:ℝ):ℂ)•V l n) (λl r=>B9 _ _ _ _ _ λn u=>
   ⟨_,_,hm.monotone (F _ n u).1,hm.monotone (by rw[Rs];exact (F _ n u).2),hV l n⟩) 4 (by norm_num) λl r=>(hW _ l)
 have hl l g:p' l g<=p l g+10*wt g:=by
  have a:Tendsto (λr:ℕ=>p l g+10*wt g+√(ep*(1/2:ℝ)^r)) atTop (nhds (p l g+10*wt g+√(ep*0))):=
   (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul ep).sqrt).const_add _
  rw[mul_zero,vK,d2]at a
  refine jS (hj l g) (a.comp o.tendsto_atTop) ?_
  filter_upwards [eventually_gt_atTop g] with i y
  have u:=(hb (R (f i)) l g).1
  have v:nu (R (f i)) g=0:=by
   by_contra k
   have:=((O _).2.1 g k).1.trans_lt y
   exact absurd (o.le_apply.trans Rm.le_apply) this.not_ge
  have w:=b8 (((h3 l (f i)).2.1.le_tsum g λ_ _=>aB _).trans (h3 l (f i)).2.2)
  rw[v,vK]at u
  simp only[Function.comp]
  linarith only[u,w]
 obtain⟨ps,hs,hc⟩:=hc q (min 1 (e/4)) (by positivity)
 set r:ℕ->ℕ:=λj=>R (f (ps j)) with hg
 have rm:StrictMono r:=Rm.comp (o.comp hs)
 have rs {i j} (k:i<j):M' (r i)<=r j:=by
  rw[hg,<-Rs]
  exact Rm.monotone (o (hs k))
 have dj:=CY (λj=>O (r j)) λi j=>rs
 obtain⟨c,Z,ho⟩:=ha (λj=>nu (r j)) r rm.monotone λj _=>⟨hG _,AJ (O _) le_rfl (rs j.lt_succ_self)⟩
 have c0:=(hA.basic Q c Z).choose_spec.1
 have q0:(0:ℝ)<q:=by exact_mod_cast K
 have w:=Az q K
 obtain⟨a,a0,a1,a2⟩:=EE q (λj=>I (r j)) (λj=>1/√q*(1/√(I (r j)).card)) (λj=>by positivity) λi j k=>by
  refine fQ.2 λn u v=>?_
  have:=F _ n u
  have:=F _ n v
  rcases e6 k with k | k<;>have:=rs k<;>omega
 refine⟨_,a,c,Z,λn u=>?_,a0,a1,?_,λl=>?_⟩
 ·obtain⟨j,-,u⟩:=mem_biUnion.1 u
  exact (Rm.monotone (dS _)).trans (F _ n u).1
 ·rw[a2 ℝ λx _=>x^2]
  simp only[bK (1/√(q:ℝ)),<-mul_sum,sum_const,bA,Az _ (hI _).card_pos,card_range,gZ]
  exact w
 have w1:1/√(q:ℝ)<=1:=by
  rw[eE (by positivity)]
  exact Real.one_le_sqrt.2 (by exact_mod_cast K)
 obtain⟨b1,G,G0,Gs,Gt,Gb⟩:=hc (range q) (λ_=>1/√q) (by simp) (λ_=>by positivity) (by rw[sum_const,card_range,bA];exact w.le) l
 obtain⟨X,X1,X2⟩:=B8 q K (λj=>nu (r j)) (λj=>(O _).1) dj c c0 _ ep e ho (λj=>D (r j) l)
  (λj=>⟨(B _ l).1,(B _ l).2.1,(B _ l).2.2.trans (aA (o9 (by norm_num) (by norm_num) rm.le_apply) h0.le)⟩)
  h0.le G ⟨G0,Gs,Gt.trans (aI (by positivity) (cU _ _) 2)⟩ (by linarith only[h2])
 have e1:∑n∈(range q).biUnion λj=>I (r j),(a n:ℂ)•V l n=∑j∈range q,((1/√q:ℝ):ℂ)•∑n∈I (r j),((1/√(I (r j)).card:ℝ):ℂ)•V l n:=
  (a2 Vec λx n=>(x:ℂ)•V l n).trans (sum_congr rfl λj _=>Bn _ _ _ _)
 rw[e1]
 refine⟨b1.trans (by linarith only[dE 1 (e/4)]),X,X1.1,X1.2.1,X1.2.2,λg=>?_,λg=>?_⟩
 ·have u:=B6 q (1/√q) (by positivity) w1 t' ps h9 hs (λj=>Psi (∑n∈I (r j),((1/√(I (r j)).card:ℝ):ℂ)•V l n))
   (λj=>3*√(nu (r j) g)+D (r j) l g) (p l g+10*wt g) g (λj=>bZ (by positivity) ((B _ l).1 g))
   (bZ (hp0 l g) (aD (by norm_num) (wt0 g))) λj=>by linarith only[(hb (r j) l g).1]
  have v:=single_le_sum (f:=λl=>2*p l g) (λl _=>aD uV.le (hp0 l g)) (mem_univ l)
  linarith only[u,v,Gb g,X2 g,hl l g,c0 g]
 ·have u:∑n∈(range q).biUnion λj=>I (r j),a n*al l n g<=∑j∈range q,1/√q*(3*√(nu (r j) g)+D (r j) l g):=by
   rw[a2 ℝ λx n=>x*al l n g]
   refine sum_le_sum λj _=>?_
   rw[sum_congr rfl λn _=>dI _ _ _,<-mul_sum]
   exact aA (hb (r j) l g).2 (by positivity)
  linarith only[u,X2 g,G0 g,c0 g]
section M9
open Finset (mem_range mul_sum range single_le_sum subset_union_left subset_union_right sum_add_distrib sum_congr sum_const sum_le_sum sum_mul sum_nonneg sum_range_succ)
open Finsupp (mapRange_apply mem_support_iff onFinset support_add support_smul)
open Filter (atTop)
open Complex (norm_real)
open Real (sq_sqrt sqrt sqrt_le_iff sqrt_nonneg)
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Q:Vec->ℕ->ℝ}
lemma u0 (f g F:Vec):ip (f+g) F=ip f F+ip g F:=by
 rw[f7,dA,c6];rfl
lemma yN (f F G:Vec):ip f (F+G)=ip f F+ip f G:=by
 rw[f7,nQ,c6];rfl
lemma x9 (c:ℂ)(f F:Vec):ip f (c•F)=c*ip f F:=by
 have:pair f (c•F)=c•pair f F:=by
  simp only[pair,fF,aJ,n8]
 rw[f7,this,aY];rfl
lemma Ei (al:ℕ →₀ ℝ)(b:∑g∈al.support,al g^2<=1)(g:ℕ):al g<=1:=by
 by_cases a:g∈al.support
 ·have:=(single_le_sum (f:=λg=>al g^2) (λ_ _=>aB _) a).trans b
  nlinarith
 ·rw[aL.1 a];exact cK
lemma B4 (f F:Vec):‖ip f F‖<=n1 (pair f F):=norm_integral_le_integral_norm _
lemma DL (f F:Vec):(ip f F).re<=n1 (pair f F):=
 (eP _).trans (B4 f F)
abbrev m9F (Q:Vec->ℕ->ℝ) (a b:ℕ) (f:ℕ->Vec):Prop:=
 ∀g,Dom Q g (f g)/\cut a b (f g)=f g
lemma yO (Q:Vec->ℕ->ℝ)(be:ℕ →₀ ℝ)(a:∀g,0<=be g)(f:ℕ->Vec)
 (b:∀g,Dom Q g (f g)) (F:Vec) :
 n1 (pair (bP be f) F)<=∑g∈be.support,be g*Q F g:=by
 unfold bP
 rw[cI]
 refine (d9 _ _).trans (sum_le_sum λg _=>?_)
 rw[dD,eB,norm_real,aG (a g)]
 exact aA (b g F) (a g)
def m9C (Q:Vec->ℕ->ℝ) (a b s:ℕ) (r:ℝ) (v:Vec):Prop:=
 ∃(be:ℕ →₀ ℝ) (f:ℕ->Vec),(∀g,0<=be g)/\(∀g<s,be g=0) /\
  ∑g∈be.support,be g^2<=r^2/\m9F Q a b f/\v=bP be f
lemma yQ (Q:Vec->ℕ->ℝ)(a b s:ℕ)(r:ℝ)(v w:Vec)(q:m9C Q a b s r v)
 (p:m9C Q a b s r w) (x y:ℝ) (hx:0<=x) (c:0<=y) (j:x+y=1) :
 m9C Q a b s r ((x:ℂ)•v+(y:ℂ)•w):=by
 classical
 obtain⟨be,f,o,t,l,u,rfl⟩:=q
 obtain⟨be',f',e,k,d,n,rfl⟩:=p
 obtain⟨f'',h,he⟩:=wK Q a b (x•be) (y•be') (λg=>aD hx (o g))
  (λg=>aD c (e g)) f f' u n
 refine⟨x•be+y•be',f'',λg=>bZ (aD hx (o g)) (aD c (e g)),?_,?_,h,?_⟩
 ·intro g m
  simp[t g m,k g m]
 ·rw[gG _ (be.support∪be'.support)
   (support_add.trans (Finset.union_subset_union support_smul support_smul))]
  rw[gG be _ (subset_union_left (s₂:=be'.support))]at l
  rw[gG be' _ (subset_union_right (s₁:=be.support))]at d
  have C:∑g∈be.support∪be'.support,(x•be+y•be') g^2 <=
   x*∑g∈be.support∪be'.support,be g^2+y*∑g∈be.support∪be'.support,be' g^2:=by
   rw[mul_sum,mul_sum,<-sum_add_distrib]
   refine sum_le_sum λg _=>?_
   simp only[bJ,aJ,aO]
   have i:y=1-x:=by linarith
   subst i
   nlinarith[aD (aD hx c) (aB (be g-be' g))]
  have B:=aA l hx
  have A:=aA d c
  have z:x*r^2+y*r^2=r^2:=by rw[<-oX,j,bS]
  linarith
 ·rw[he,k8,k8]
def m9q (Q:Vec->ℕ->ℝ) (s:ℕ) (F:Vec) (g:ℕ):ℝ:=if s<=g then Q F g else 0
def m9T (Q:Vec->ℕ->ℝ) (s:ℕ) (F:Vec):ℝ:=sqrt (∑' g,m9q Q s F g^2)
lemma B5 (s:ℕ)(F:Vec):0<=m9T Q s F:=sqrt_nonneg _
lemma CW (s:ℕ)(F:Vec):m9T Q s F^2=∑' g,m9q Q s F g^2:=
 sq_sqrt (uD λ_=>aB _)
lemma vR (F:Vec):m9T Q 0 F=Wn Q F:=by
 unfold m9T Wn m9q
 simp
lemma yP (G:Grp)(F:Vec)(b:∀i∈eV G,F i=0):pair (bE G) F=0:=by
 unfold bE
 rw[cI]
 refine bU λg c=>?_
 rw[dD]
 have:pair (bv G g) F=0:=by
  unfold pair
  refine bU λi a=>?_
  have d:i∈(G.2.2 g).support:=by
   unfold bv rv at a
   exact eL a
  rw[b i (gA.2 ⟨g,c,d⟩),mul_zero]
 rw[this];ext t;simp
lemma Fb (F F':Vec):n1 (pair (f8 F) F')<=l2 F*l2 F':=by
 classical
 rw[lP _ F' (F.support∪F'.support) ((pH F).trans subset_union_left),
  kP F _ subset_union_left,kP F' _ (subset_union_right (s₁:=F.support))]
 refine (d9 _ _).trans (bD (sum_le_sum λi _=>?_) (bB _ _ _))
 exact (uJ _ _).trans (by rw[f8,aN,nE])
lemma zK (a b s:ℕ)(r:ℝ)(v:Vec)(c:m9C Q a b s r v):v∈p1C Q a b r:=by
 obtain⟨be,f,g,-,d,e,rfl⟩:=c
 exact⟨be,f,g,d,e,rfl⟩
lemma xU (be be':ℕ →₀ ℝ)(f:ℕ->Vec):bP (be+be') f=bP be f+bP be' f:=by
 classical
 rw[i7 (be+be') f (be.support∪be'.support) support_add,
  i7 be f _ subset_union_left,i7 be' f _ (subset_union_right (s₁:=be.support)),
  <-sum_add_distrib]
 refine sum_congr rfl λg _=>?_
 ext i t
 simp only[bJ,aJ,d3,bG,
  rM,aO]
 ring
lemma wO (be be':ℕ →₀ ℝ)(r r':ℝ)(h:∑g∈be.support,be g^2<=r)
 (h':∑g∈be'.support,be' g^2<=r') :
 ∑g∈(be+be').support,(be+be') g^2<=2*r+2*r':=by
 classical
 rw[gG _ (be.support∪be'.support) support_add]
 rw[gG be _ (subset_union_left (s₂:=be'.support))]at h
 rw[gG be' _ (subset_union_right (s₁:=be.support))]at h'
 have a:∑g∈be.support∪be'.support,(be+be') g^2 <=
  2*∑g∈be.support∪be'.support,be g^2+2*∑g∈be.support∪be'.support,be' g^2:=by
  rw[mul_sum,mul_sum,<-sum_add_distrib]
  refine sum_le_sum λg _=>?_
  rw[bJ]
  nlinarith[aB (be g-be' g)]
 linarith
lemma CU (D:ℕ):∑j∈range D,ww j<=1/32:=by
 have:∑j∈range D,ww j=1/32-1/2^(D+5):=by
  induction D with
  | zero=>norm_num
  | succ D ih=>rw[sum_range_succ,ih,ww];simp only[gY];ring
 rw[this]
 linarith[show (0:ℝ)<1/2^(D+5) by positivity]
lemma E6 (u:ℕ->ℝ)(D:ℕ):
 ∑g∈range (2*D),u g=∑j∈range D,(u (2*j)+u (2*j+1)):=by
 induction D with
 | zero=>simp
 | succ D ih=>
  rw[show 2*(D+1)=2*D+1+1 by ring,sum_range_succ,sum_range_succ,ih,
   sum_range_succ]
  ring
lemma Fa (D:ℕ):∃A0:ℕ,∀a:ℕ,A0<=a->∀n<D,dd n*(a/2^a:ℝ)<=1:=by
 have k:Tendsto (λa:ℕ=>(a:ℝ)/2^a) atTop (nhds 0):=by
  have:=tendsto_pow_const_div_const_pow_of_one_lt 1 (r:=(2:ℝ)) (by norm_num)
  simpa using this
 obtain⟨K,i,g⟩:∃K:ℝ,0<K/\∀n<D,(dd n:ℝ)<=K:=by
  have d:∀n∈range D,(0:ℝ)<=(dd n:ℝ):=λn _=>b9 _
  refine⟨∑n∈range D,(dd n:ℝ)+1,?_,λn b=>?_⟩
  ·have:=sum_nonneg d
   linarith
  ·have:(dd n:ℝ)<=∑n∈range D,(dd n:ℝ):=single_le_sum d (mem_range.2 b)
   linarith
 have e:(0:ℝ)<1/K:=by positivity
 obtain⟨A0,c⟩:=Filter.mem_atTop_sets.1 (k (Iic_mem_nhds e))
 refine⟨A0,λa f n b=>?_⟩
 have j:(a:ℝ)/2^a<=1/K:=c a f
 have h:(0:ℝ)<=(a:ℝ)/2^a:=by positivity
 calc
  (dd n:ℝ)*(a/2^a)<=K*(1/K):=cB (g n b) j h i.le
  _=1:=by field_simp
lemma E7 (al:ℕ->ℕ →₀ ℝ)(l:∀i g,0<=al i g)(f:∀i,∑g∈(al i).support,al i g^2<=1):
 ∃(p:ℕ->ℝ) (ph:ℕ->ℕ),StrictMono ph/\(∀g,0<=p g) /\
  (∀g,Tendsto (λi=>al (ph i) g) atTop (nhds (p g))) /\
  ∀S:Finset ℕ,∑g∈S,p g^2<=1:=by
 classical
 have d:=λi=>Ei (al i) (f i)
 have j:IsCompact (Set.univ.pi λ_:ℕ=>Set.Icc (0:ℝ) 1):=rY λ_=>isCompact_Icc
 obtain⟨p,h,ph,c,b⟩:=j.tendsto_subseq (x:=λi g=>al i g) (λi g _=>⟨l i g,d i g⟩)
 have a:∀g,Tendsto (λi=>al (ph i) g) atTop (nhds (p g)):=
  λg=>(o6.1 b) g
 refine⟨p,ph,c,λg=>(h g (iH _)).1,a,λS=>?_⟩
 have k:Tendsto (λi=>∑g∈S,al (ph i) g^2) atTop (nhds (∑g∈S,p g^2)):=
  fT _ λg _=>(a g).pow 2
 refine qO k λi=>?_
 have e:=f (ph i)
 rw[gG (al (ph i)) _ (subset_union_right (s₁:=S))]at e
 exact (aZ subset_union_left λ_ _ _=>aB _).trans e
lemma Ey (p:ℕ->ℝ)(h:∀S:Finset ℕ,∑g∈S,p g^2<=1)(e:ℝ)(he:0<e):
 ∃D:ℕ,∀S:Finset ℕ,(∀g∈S,D<=g)->∑g∈S,p g^2<=e:=by
 have a:Summable λg=>p g^2:=summable_of_sum_le (λ_=>aB _) h
 obtain⟨s,a⟩:=lI.1 a e he
 refine⟨s.sup id+1,λS i=>?_⟩
 have d:Disjoint S s:=fQ.2 λg c b=>by
  have k:=i g c
  have j:g<=s.sup id:=j8 (f:=id) b
  omega
 exact (Real.le_norm_self _).trans (a S d).le
lemma yM (c:ℝ)(be:ℕ →₀ ℝ):
 ∑g∈(c•be).support,(c•be) g^2=c^2*∑g∈be.support,be g^2:=by
 rw[gG (c•be) be.support support_smul,mul_sum]
 refine sum_congr rfl λg _=>?_
 rw[aJ,aO];ring
def m9P (Q:Vec->ℕ->ℝ) (eta:ℝ):Prop:=
 ∀(a b:ℕ->ℕ),(∀i,i<=a i)->∀(al:ℕ->ℕ →₀ ℝ) (f:ℕ->ℕ->Vec),(∀i g,0<=al i g) ->
  (∀i,∑g∈(al i).support,al i g^2<=1)->(∀i,m9F Q (a i) (b i) (f i)) ->
  ∃(ph:ℕ->ℕ) (M:ℝ) (al':ℕ->ℕ →₀ ℝ) (f':ℕ->ℕ->Vec),StrictMono ph/\0<=M /\
   (∀i g,0<=al' i g)/\(∀i,∑g∈(al' i).support,al' i g^2<=M) /\
   (∀g,Tendsto (λi=>al' i g) atTop (nhds 0)) /\
   (∀i,m9F Q (a (ph i)) (b (ph i)) (f' i)) /\
   ∀i F,n1 (pair (bP (al (ph i)) (f (ph i))+(-1:ℂ)•bP (al' i) (f' i)) F)<=eta*Wn Q F
lemma Ez (x y:Vec):x-y=x+(-1:ℂ)•y:=by
 ext i t
 simp only[i6,bJ,aJ,gU,
  d3,bG,aO]
 ring
variable (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Q)
include h
lemma yL (s:ℕ)(F:Vec)(g:ℕ):0<=m9q Q s F g:=by
 unfold m9q;split_ifs
 ·exact h.nonneg _ _
 ·exact le_rfl
lemma CT (s:ℕ)(F:Vec)(g:ℕ):m9q Q s F g<=Q F g:=by
 unfold m9q;split_ifs
 ·exact le_rfl
 ·exact h.nonneg _ _
lemma mS (s:ℕ)(F:Vec):Summable (λg=>m9q Q s F g^2):=
 fJ (λ_=>aB _)
  (λg=>aI (yL h s F g) (CT h s F g) 2) (cH h F)
lemma BO (s:ℕ)(F:Vec)(S:Finset ℕ):
 ∑g∈S,m9q Q s F g^2<=m9T Q s F^2:=by
 rw[CW]
 exact (mS h s F).sum_le_tsum S λ_ _=>aB _
lemma AI (s:ℕ)(F:Vec)(S:Finset ℕ)(c:ℕ->ℝ)(r:ℝ)(a:0<=r)
 (b:∀g∈S,g<s->c g=0) (hc:∑g∈S,c g^2<=r^2) :
 ∑g∈S,c g*Q F g<=r*m9T Q s F:=by
 have e:∑g∈S,c g*Q F g=∑g∈S,c g*m9q Q s F g:=by
  refine sum_congr rfl λg d=>?_
  unfold m9q
  split_ifs with f
  ·rfl
  ·rw[b g d (by omega)];simp
 rw[e]
 refine (bB S c (m9q Q s F)).trans ?_
 refine cB ?_ ?_ (sqrt_nonneg _) a
 ·exact sqrt_le_iff.2 ⟨a,hc⟩
 ·exact sqrt_le_iff.2 ⟨B5 _ _,BO h s F S⟩
lemma CV (F:Vec)(g:ℕ):Q F g<=Wn Q F:=by
 have:=BO h 0 F {g}
 rw[Finset.sum_singleton,vR]at this
 unfold m9q at this
 simp only[dS,sU]at this
 exact aU this (sqrt_nonneg _) |>.2
lemma DO (s:ℕ)(F:Vec)(a:ℕ->ℕ)(N:ℕ)(b:Monotone a):
 ∑k∈range N,m9T Q s (cut (a k) (a (k+1)) F)^2<=m9T Q s F^2:=by
 simp only[CW]
 rw[<-j3 λk _=>mS h s _]
 refine lE (λg=>?_) (o7 λk _=>mS h s _) (mS h s F)
 unfold m9q
 split_ifs
 ·exact x8 h F a N g b
 ·simp
lemma CX (a b s:ℕ)(r:ℝ)(e:0<=r)(v:Vec)(c:m9C Q a b s r v)(F:Vec):
 n1 (pair v F)<=r*m9T Q s F:=by
 obtain⟨be,f,l,d,i,k,rfl⟩:=c
 exact (yO Q be l f (λg=>(k g).1) F).trans
  (AI h s F _ _ r e (λg _ j=>d g j) i)
lemma yR (a b s:ℕ)(r:ℝ)(t:0<=r)(F:Vec)(B:cut a b F=F)
 (e:ℝ) (he:0<e):∃v,m9C Q a b s r v/\r*m9T Q s F-e<=(ip v F).re:=by
 classical
 obtain⟨S,z⟩:=(((((lW.tendsto _).comp (mS h s F).hasSum).const_mul r).eventually
  (lt_mem_nhds (show r*m9T Q s F-e/2<r*m9T Q s F by linarith)))).exists
 obtain⟨L,l⟩:∃L,L=sqrt (∑g∈S,m9q Q s F g^2):=⟨_,rfl⟩
 change _<r*sqrt (∑g∈S,m9q Q s F g^2) at z
 have i:0<=L:=l ▸ sqrt_nonneg _
 have n:L^2=∑g∈S,m9q Q s F g^2:=l ▸ sq_sqrt (sum_nonneg λ_ _=>aB _)
 rw[<-l]at z
 obtain⟨d,y,G⟩:∃d:ℝ,0<d/\S.card*(r*d)<=e/2:=by
  refine⟨e/(2*(r*S.card+1)),by positivity,?_⟩
  rw[<-dI,<-eG,fC (by positivity) (by norm_num)]
  nlinarith
 choose f x w u using λg=>zF h F a b g B d y
 have j:∀g∈S,Finsupp.indicator S (λg _=>r*(m9q Q s F g/L)) g=r*(m9q Q s F g/L):=
  λg c=>Finsupp.indicator_of_mem c _
 have p:∀g∉S,Finsupp.indicator S (λg _=>r*(m9q Q s F g/L)) g=0:=
  λg c=>Finsupp.indicator_of_notMem c _
 have o:=Finsupp.support_indicator_subset S (λg _=>r*(m9q Q s F g/L))
 generalize Finsupp.indicator S (λg _=>r*(m9q Q s F g/L))=be at j p o
 have q:∀g,0<=be g:=λg=>by
  by_cases c:g∈S
  ·rw[j g c];exact aD t (eD (yL h s F g) i)
  ·rw[p g c]
 refine⟨bP be f,⟨be,f,q,λg c=>?_,?_,λg=>⟨x g,w g⟩,rfl⟩,?_⟩
 ·by_cases m:g∈S
  ·rw[j g m,m9q,if_neg (by omega)];simp
  ·exact p g m
 ·rw[gG be S o,sum_congr rfl λg c=>show be g^2=(r/L)^2*m9q Q s F g^2 by
   rw[j g c];ring,<-mul_sum,<-n]
  rcases i.eq_or_lt with k | k
  ·rw[<-k];simp;positivity
  ·field_simp;rfl
 ·rw[i7 be f S o,AF,nM]
  have E:∀g∈S,r/L*m9q Q s F g^2-r*d<=(ip (((be g:ℝ):ℂ)•f g) F).re:=λg c=>by
   have A:be g<=r:=by
    rw[j g c]
    refine eW t (kY ?_ i)
    rw[l]
    exact b8 (single_le_sum (f:=λg=>m9q Q s F g^2) (λ_ _=>aB _) c)
   have C:r/L*m9q Q s F g^2=be g*m9q Q s F g:=by rw[j g c];ring
   rw[yK,lH,C]
   nlinarith[aA (u g) (q g),aC A y.le,
    aA (CT h s F g) (q g)]
  have D:=sum_le_sum E
  rw[dH,<-mul_sum,<-n,sum_const,bA]at D
  have A:r/L*L^2=r*L:=by
   rcases i.eq_or_lt with k | k
   ·rw[<-k];simp
   ·field_simp
  linarith
lemma DM (G:Grp)(hG:Adm A Q G)(F:Vec):
 n1 (pair (bE G) F)<=Wn Q F:=by
 refine (mF h G hG F).trans ?_
 have b:=AI h 0 F G.2.1.support (λg=>|co G g|) 1 cK
  (λg _ a=>absurd a (iP _)) (by simpa only[sq_abs,gO] using hG.1)
 rwa [bS,vR]at b
lemma DK (a b s:ℕ)(r1 r2:ℝ)(n:0<=r1)(m:0<=r2)(x:Vec)
 (hx:cut a b x=x)
 (A:∀F,cut a b F=F->(ip x F).re<=r1*Wn Q F+r2*m9T Q s F) (e:ℝ) (he:0<e) :
 ∃v w,m9C Q a b 0 r1 v/\m9C Q a b s r2 w/\∀F,n1 (pair (x+(-1:ℂ)•(v+w)) F)<=e*Wn Q F:=by
 have hc:∀s r v,m9C Q a b s r v->cut a b v=v:=λs r v d=>zJ Q a b r v (zK a b s r v d)
 have key:∀u,cut a b u=u->∀e:ℝ,0<e->∃z∈{z | ∃v w,m9C Q a b 0 r1 v/\m9C Q a b s r2 w/\z=v+w},
  (ip x u).re<=(ip z u).re+e:=by
  intro u p e he
  obtain⟨v,d,j⟩:=yR h a b 0 r1 n u p (e/2) (by linarith)
  obtain⟨w,f,l⟩:=yR h a b s r2 m u p (e/2) (by linarith)
  refine⟨_,⟨v,w,d,f,rfl⟩,?_⟩
  rw[u0,Complex.add_re]
  rw[vR]at j
  linarith[A u p]
 obtain⟨_,⟨v,w,d,f,rfl⟩,o⟩:=B1 a b _
  (by obtain⟨z,o,-⟩:=key 0 (by ext1 i;rw[a8];simp) 1 sS;exact⟨z,o⟩)
  (by
   rintro _ ⟨v,w,d,f,rfl⟩ _ ⟨v',w',j,l,rfl⟩ x y hx g k
   refine⟨_,_,yQ Q a b 0 r1 v v' d j x y hx g k,
    yQ Q a b s r2 w w' f l x y hx g k,?_⟩
   rw[BY,BY];abel)
  (by rintro _ ⟨v,w,d,f,rfl⟩;rw[pA,hc _ _ _ d,hc _ _ _ f]) (2*r1+2*r2)
  (by
   rintro _ ⟨v,w,d,f,rfl⟩ i
   rw[bJ]
   exact (wV _ _).trans (bC (AG h a b r1 n v (zK _ _ _ _ _ d) i)
    (AG h a b r2 m w (zK _ _ _ _ _ f) i)))
  { toFun:=ip x,map_add':=yN x,map_smul':=λc=>x9 c x } key e he
 refine⟨v,w,d,f,λF=>?_⟩
 obtain⟨y,g⟩:∃y,y=f8 (x+(-1:ℂ)•(v+w)):=⟨_,rfl⟩
 have e1:x+(-1:ℂ)•(v+w)=f8 y:=by
  ext1 i;rw[g,f8,f8,mapRange_apply,mapRange_apply,star_star]
 have q:=o y (by
  ext1 i
  rw[a8]
  split_ifs with t
  ·rfl
  ·have D:cut a b (x+(-1:ℂ)•(v+w))=x+(-1:ℂ)•(v+w):=by
    rw[pA,mC,pA,hx,hc _ _ _ d,hc _ _ _ f]
   rw[g,f8,mapRange_apply,<-D,a8,if_neg t,star_zero])
 have C:ip x y-ip (v+w) y=((l2 y^2:ℝ):ℂ):=by
  rw[<-tA,<-e1,u0 x,yK];ring
 change ‖ip (v+w) y-ip x y‖<=_ at q
 rw[fH,C,norm_real,aG (aB _)]at q
 have E:=c8 y
 have B:l2 y<=e:=by
  by_contra hc
  nlinarith
 rw[e1]
 exact (Fb y F).trans (cB B ((eC h).l2le F) (c8 F) he.le)
lemma EB: m9P Q 1:=by
 intro a b _ al f g e c
 refine⟨id,0,λ_=>0,f,strictMono_id,le_rfl,λ_ _=>le_rfl,λ_=>by simp,
  λ_=>cN,c,λi F=>?_⟩
 have e1:bP (al (id i)) (f (id i))+(-1:ℂ)•bP 0 (f i)=bP (al i) (f i):=by
  have:bP 0 (f i)=0:=by simp[bP]
  rw[this]
  ext j t
  rw[bJ,aJ,Finsupp.zero_apply,cQ,d2]
  rfl
 rw[e1,<-vR]
 exact CX h (a i) (b i) 0 1 cK _ ⟨al i,f i,g i,λ_ d=>absurd d (iP _),
  by rw[gO];exact e i,c i,rfl⟩ F
include hA
lemma EA (G:Grp)(hG:Adm A Q G)(a:ℕ)(o:a<=lab G)(F:Vec):
 n1 (pair (bE G) F)<=(a/2^a:ℝ)*Wn Q F+m9T Q a F:=by
 classical
 refine (mF h G hG F).trans ?_
 obtain⟨m,⟨c,hc,i⟩,-⟩:=hG
 obtain⟨b,n,-,-,l⟩:=hA.basic _ c hc
 have p:0<=Wn Q F:=sqrt_nonneg _
 rw[<-Finset.sum_filter_add_sum_filter_not G.2.1.support (λg=>g<a)]
 refine bC ?_ ?_
 ·have e:∀g∈G.2.1.support.filter (λg=>g<a),|co G g| *Q F g<=1/2^a*Wn Q F:=by
   intro g _
   refine cB ?_ (CV h F g) (h.nonneg _ _) (by positivity)
   refine (i g).trans ?_
   have k:=l g
   have j:(1:ℝ)/2^(lab G+1)<=1/2^(a+1):=
    eH (by positivity) (fU (by norm_num) (by omega))
   have q:(1:ℝ)/2^(a+1)=1/2^a/2:=by rw[gY];field_simp
   linarith
  refine (dW _ _ _ e).trans ?_
  rw[bA]
  have k:((G.2.1.support.filter (λg=>g<a)).card:ℝ)<=a:=by
   have:(G.2.1.support.filter (λg=>g<a)).card<=(range a).card:=
    jW λg d=>mem_range.2 (cF.1 d).2
   rw[eF]at this
   exact_mod_cast this
  have j:0<=1/2^a*Wn Q F:=by positivity
  calc
   _<=(a:ℝ)*(1/2^a*Wn Q F):=aC k j
   _=_:=by ring
 ·have e:=AI h a F (G.2.1.support.filter (λg=>¬ g<a)) (λg=>|co G g|) 1 cK
   (λg d f=>absurd f (cF.1 d).2) (by
    simp only[sq_abs,gO]
    exact (aZ (pT _ _) λ_ _ _=>aB _).trans m)
  rwa [bS]at e
include hsg
lemma DN (n a:ℕ)(G:ℕ->Grp)
 (hG:IsChain sg n G) (hAd:∀j<dd n,Adm A Q (G j)) (F:Vec) (o:∀i<a,F i=0) :
 n1 (pair (∑j∈range (dd n),bE (G j)) F) <=
  (1+dd n*(a/2^a:ℝ))*Wn Q F+dd n*m9T Q a F:=by
 classical
 have q:0<=Wn Q F:=sqrt_nonneg _
 have r:0<=m9T Q a F:=sqrt_nonneg _
 have s:0<=(a/2^a:ℝ)*Wn Q F+m9T Q a F:=by positivity
 rw[cI]
 refine (d9 _ _).trans ?_
 have key:∃t0,∀j<dd n,n1 (pair (bE (G j)) F) <=
  (if j=t0 then Wn Q F else 0)+((a/2^a:ℝ)*Wn Q F+m9T Q a F):=by
  by_cases b:∃j,j<dd n/\∃i∈eV (G j),a<=i
  ·refine⟨Nat.find b,λj c=>?_⟩
   obtain⟨ht,i,d,p⟩:=oC b
   rcases l5 j (Nat.find b) with f | m | g
   ·have k:=pQ b f
    have e:pair (bE (G j)) F=0:=yP _ _ λi d=>o i (by
     by_contra hc
     exact k ⟨c,i,d,by omega⟩)
    rw[e,nD,if_neg f.ne];linarith
   ·rw[if_pos m]
    have:=DM h (G j) (hAd j c) F
    linarith
   ·rw[if_neg g.ne']
    obtain⟨j',rfl⟩:∃j',j=j'+1:=⟨j-1,by omega⟩
    have k:=hG.2.2.1 j' c
    have e:=(hsg.2.2 (n,(List.range (j'+1)).map G)).2 (G (Nat.find b))
     (xI.2 ⟨_,nJ.2 g,rfl⟩)
    have t:=e.2 i d
    have:=EA hA h (G (j'+1)) (hAd _ c) a (by rw[k];omega) F
    linarith
  ·refine⟨dd n,λj c=>?_⟩
   have e:pair (bE (G j)) F=0:=yP _ _ λi d=>o i (by
    by_contra hc
    exact b ⟨j,c,i,d,by omega⟩)
   rw[e,nD,if_neg c.ne];linarith
 obtain⟨t0,l⟩:=key
 refine (sum_le_sum λj c=>l j (mem_range.1 c)).trans ?_
 rw[sum_add_distrib,sum_const,eF,bA,Finset.sum_ite_eq']
 have:(if t0∈range (dd n) then Wn Q F else 0)<=Wn Q F:=by split_ifs<;>linarith
 nlinarith
lemma E8 (n a:ℕ)(F:Vec)(g:∀i<a,F i=0):
 Q F (2*n+1)<=ww n*((2+dd n*(a/2^a:ℝ))*Wn Q F)+ww n*dd n*m9T Q a F:=by
 have o:0<=Wn Q F:=sqrt_nonneg _
 have p:0<=m9T Q a F:=sqrt_nonneg _
 have d:=(dR n).le
 have e:=(eC h).l2le F
 have hx:(0:ℝ)<=1+dd n*(a/2^a:ℝ):=by positivity
 have m:=h.upper F n (ww n*((1+dd n*(a/2^a:ℝ))*Wn Q F)+ww n*(dd n*m9T Q a F)) ?_
  (by positivity)
 ·refine m.trans ?_
  have:=aA e d
  nlinarith
 ·intro N G b c
  refine (u5 (range N)
   (λk=>ww n*((1+dd n*(a/2^a:ℝ))*Wn Q (cut (b k) (b (k+1)) F)))
   (λk=>ww n*(dd n*m9T Q a (cut (b k) (b (k+1)) F))) _
   (λk _=>aD d (cW _)) (λk hk=>?_)).trans (bC ?_ ?_)
  ·obtain⟨l,j⟩:=c.2 k (mem_range.1 hk)
   rw[<-nA]
   refine aA ?_ d
   refine DN hA hsg h n a (G k) l j _ λi f=>?_
   rw[a8,g i f];simp
  ·refine sqrt_le_iff.2 ⟨by positivity,?_⟩
   simp only[bK,<-mul_sum]
   have:=(eC h).cut2 F b N c.1
   gcongr
  ·refine sqrt_le_iff.2 ⟨by positivity,?_⟩
   simp only[bK,<-mul_sum]
   have:=DO h a F b N c.1
   gcongr
lemma E9 (D a:ℕ)(o:D<=a)
 (c:∀n<D,dd n*(a/2^a:ℝ)<=1) (F:Vec) (d:∀i<a,F i=0) :
 ∑g∈range D,Q F g<=1/8*Wn Q F+(∑j∈range D,ww j*dd j)*m9T Q a F:=by
 have f:0<=Wn Q F:=sqrt_nonneg _
 have p:0<=m9T Q a F:=sqrt_nonneg _
 have m:∑g∈range D,Q F g<=∑g∈range (2*D),Q F g:=
  aZ (sB (by omega)) λ_ _ _=>h.nonneg _ _
 refine m.trans ?_
 rw[E6]
 have l:∀j∈range D,Q F (2*j)+Q F (2*j+1) <=
  ww j*(3*Wn Q F)+(ww j*dd j)*m9T Q a F:=by
  intro j e
  have b:=mem_range.1 e
  rw[h.even,d j (by omega),dX,dM]
  refine (E8 hA hsg h j a F d).trans ?_
  have k:ww j*((2+dd j*(a/2^a:ℝ))*Wn Q F)<=ww j*(3*Wn Q F):=by
   refine aA (aC ?_ f) (dR j).le
   linarith[c j b]
  linarith
 refine (sum_le_sum l).trans ?_
 rw[sum_add_distrib,<-sum_mul,<-sum_mul]
 have k:=aC (CU D) (show 0<=3*Wn Q F by positivity)
 linarith
lemma DJ (D:ℕ)(p:ℕ->ℝ)(hp0:∀g,0<=p g)
 (A:∀S:Finset ℕ,(∀g∈S,D<=g)->∑g∈S,p g^2<=(1/8)^2)
 (a b:ℕ) (J:D<=a) (H:∀n<D,dd n*(a/2^a:ℝ)<=1)
 (al:ℕ →₀ ℝ) (f:ℕ->Vec) (e:∀g,0<=al g) (l:∑g∈al.support,al g^2<=1)
 (m:m9F Q a b f) (eps:ℝ) (y:0<eps) :
 ∃(v:Vec) (al':ℕ →₀ ℝ) (f':ℕ->Vec),m9C Q a b 0 (1/4) v/\(∀g,0<=al' g) /\
  (∀g<a,al' g<=|al g-p g|) /\
  ∑g∈al'.support,al' g^2<=2*(∑j∈range D,ww j*dd j)^2+2/\m9F Q a b f' /\
  ∀F,n1 (pair (bP al f+(-1:ℂ)•(v+bP al' f')) F)<=eps*Wn Q F:=by
 classical
 set M:=∑j∈range D,ww j*dd j with X
 have K:0<=M:=sum_nonneg λj _=>aD (dR j).le (b9 _)
 have q:∀u:ℕ->ℝ,(∀g,al g=0->u g=0)->∀g,u g≠0->g∈al.support:=by
  intro u O g c
  rw[mem_support_iff]
  exact λP=>c (O g P)
 set lo:ℕ →₀ ℝ:=onFinset al.support (λg=>if g<D then al g else 0)
  (q _ λg c=>by simp[c]) with V
 set mi:ℕ →₀ ℝ:=onFinset al.support (λg=>if D<=g then min (al g) (p g) else 0)
  (q _ λg c=>by simp[c,hp0 g]) with U
 set d:ℕ →₀ ℝ:=onFinset al.support (λg=>if D<=g then al g-min (al g) (p g) else 0)
  (q _ λg c=>by simp[c,hp0 g]) with W
 have vlo:∀g,lo g=if g<D then al g else 0:=λg=>rfl
 have vmi:∀g,mi g=if D<=g then min (al g) (p g) else 0:=λg=>rfl
 have vhi:∀g,d g=if D<=g then al g-min (al g) (p g) else 0:=λg=>rfl
 have I:al=lo+(mi+d):=by
  ext g
  rw[bJ,bJ,vlo,vmi,vhi]
  by_cases c:g<D
  ·rw[if_pos c,if_neg (by omega),if_neg (by omega)];ring
  ·rw[if_neg c,if_pos (by omega),if_pos (by omega)];ring
 have lo0:∀g,0<=lo g:=λg=>by rw[vlo];split_ifs;exacts [e g,le_rfl]
 have mi0:∀g,0<=mi g:=λg=>by rw[vmi];split_ifs;exacts [le_min (e g) (hp0 g),le_rfl]
 have k:∀g,0<=d g:=λg=>by
  rw[vhi];split_ifs
  exacts [j9.2 (dE _ _),le_rfl]
 have o:=Ei al l
 have s:cut a b (bP lo f)=bP lo f:=
  zJ Q a b _ _ ⟨lo,f,lo0,(sq_sqrt
   (sum_nonneg λ_ _=>aB _)).ge,m,rfl⟩
 obtain⟨v,w,N,L,z⟩:=DK h a b a (1/8) M (by norm_num) K (bP lo f) s (by
  intro F R
  refine (DL _ _).trans ((yO Q lo lo0 f (λg=>(m g).1) F).trans ?_)
  refine bD ?_ (E9 hA hsg h D a J H F (λi d=>by
   rw[<-R,a8,if_neg (by omega)]))
  have T:lo.support⊆range D:=by
   intro g c
   rw[mem_support_iff,vlo]at c
   by_contra hc
   exact c (if_neg (by simpa using hc))
  refine (aZ T λg _ _=>aD (lo0 g) (h.nonneg F g)).trans ?_
  refine sum_le_sum λg c=>?_
  rw[vlo,if_pos (mem_range.1 c)]
  have:=aC (o g) (h.nonneg F g)
  linarith) eps y
 obtain⟨be1,f1,b10,-,b1n,G,rfl⟩:=N
 obtain⟨be2,f2,b20,b2s,b2n,E,rfl⟩:=L
 obtain⟨f3,C,e3⟩:=wK Q a b be1 mi b10 mi0 f1 f G m
 obtain⟨f4,B,e4⟩:=wK Q a b be2 d b20 k f2 f E m
 have r:∑g∈mi.support,mi g^2<=(1/8)^2:=by
  refine bD (sum_le_sum λg c=>?_) (A mi.support λg c=>?_)
  ·refine aI (mi0 g) ?_ 2
   rw[vmi];split_ifs
   exacts [cU _ _,hp0 g]
  ·rw[mem_support_iff,vmi]at c
   by_contra hc
   exact c (if_neg hc)
 have x:∑g∈d.support,d g^2<=1:=by
  refine bD ?_ l
  rw[gG d al.support jY]
  refine sum_le_sum λg _=>aI (k g) ?_ 2
  rw[vhi];split_ifs
  ·linarith[le_min (e g) (hp0 g)]
  ·exact e g
 refine⟨bP (be1+mi) f3,be2+d,f4,⟨be1+mi,f3,λg=>bZ (b10 g) (mi0 g),
  λ_ c=>absurd c (iP _),?_,C,rfl⟩,λg=>bZ (b20 g) (k g),?_,?_,B,?_⟩
 ·exact (wO be1 mi _ _ b1n r).trans (by norm_num)
 ·intro g c
  rw[bJ,b2s g c,dM,vhi]
  split_ifs
  ·rcases m1 (al g) (p g) with hc | hc
   ·rw[nV hc];simp
   ·rw[wN hc];exact iC _
  ·exact gJ _
 ·exact (wO be2 d _ _ b2n x).trans (by linarith)
 ·intro F
  have:bP al f+(-1:ℂ)•(bP (be1+mi) f3+bP (be2+d) f4) =
   bP lo f+(-1:ℂ)•(bP be1 f1+bP be2 f2):=by
   rw[e3,e4]
   conv_lhs=>rw[I,xU,xU]
   ext i t
   simp only[bJ,aJ,d3,bG,
    aO]
   ring
  rw[this]
  exact z F
lemma DP (eta:ℝ)(he:0<eta)
 (U:m9P Q eta):m9P Q (eta/2):=by
 classical
 intro a b q al f S R T
 obtain⟨p,ph0,m,hp0,s,x⟩:=E7 al S R
 obtain⟨D,V⟩:=Ey p x ((1/8)^2) (by norm_num)
 obtain⟨A0,H⟩:=Fa D
 obtain⟨ph1,c⟩:∃ph1:ℕ->ℕ,ph1=λi=>ph0 (i+(D+A0)):=⟨_,rfl⟩
 have e:StrictMono ph1:=by
  rw[c];exact λi j y=>m (Nat.add_lt_add_right y _)
 have d:∀i,i+(D+A0)<=a (ph1 i):=by
  intro i
  rw[c];exact (m.le_apply).trans (q _)
 have key:=λi=>DJ hA hsg h D p hp0 V (a (ph1 i)) (b (ph1 i)) (by have:=d i;omega)
  (H _ (by have:=d i;omega)) (al (ph1 i)) (f (ph1 i)) (S _) (R _) (T _) (eta/4) (by positivity)
 choose v al1 f1 w n P N C O using key
 unfold m9C at w
 choose be fe G _ E z u using w
 obtain⟨ph2,M2,al2,f2,l,X,r,K,L,B,M⟩:=U (λi=>a (ph1 i)) (λi=>b (ph1 i))
  (λi=>(e.le_apply).trans (q _)) (λi=>(4:ℝ)•be i) fe
  (λi g=>aD (by norm_num) (G i g))
  (λi=>by
   have o:=E i
   rw[yM]
   norm_num at o ⊢
   linarith) z
 have mix:=λi=>wK Q (a (ph1 (ph2 i))) (b (ph1 (ph2 i))) (al1 (ph2 i)) ((1/4:ℝ)•al2 i) (n _)
  (λg=>aD (by norm_num) (r i g)) (f1 (ph2 i)) (f2 i) (C _) (B i)
 choose f3 A e3 using mix
 refine⟨λi=>ph1 (ph2 i),2*(2*(∑j∈range D,ww j*dd j)^2+2)+2*M2,
  λi=>al1 (ph2 i)+(1/4:ℝ)•al2 i,f3,e.comp l,by positivity,
  λi g=>bZ (n _ g) (aD (by norm_num) (r i g)),λi=>?_,λg=>?_,A,λi F=>?_⟩
 ·refine wO _ _ _ _ (N (ph2 i)) ?_
  rw[yM]
  have o:=K i
  norm_num
  linarith
 ·have o:Tendsto (λi=>|al (ph1 i) g-p g|) atTop (nhds 0):=by
   have J:=(((s g).comp (Filter.tendsto_add_atTop_nat (D+A0))).sub_const (p g)).abs
   rw[jN,abs_zero]at J
   rw[c]
   exact J
  have W:Tendsto (λi=>al1 i g) atTop (nhds 0):=by
   refine squeeze_zero' (aX λi=>n i g) ?_ o
   filter_upwards [iZ g] with i Y
   exact P i g (by have:=d i;omega)
  have I:=(W.comp l.tendsto_atTop).add ((L g).const_mul (1/4))
  rw[mul_zero,d2]at I
  exact I
 ·have E1:=O (ph2 i) F
  have E2:n1 (pair (bP ((4:ℝ)•be (ph2 i)) (fe (ph2 i))+(-1:ℂ)•bP (al2 i) (f2 i)) F) <=
   eta*Wn Q F:=M i F
  have e4:bP (al (ph1 (ph2 i))) (f (ph1 (ph2 i))) +
   (-1:ℂ)•bP (al1 (ph2 i)+(1/4:ℝ)•al2 i) (f3 i) =
   (bP (al (ph1 (ph2 i))) (f (ph1 (ph2 i)))+(-1:ℂ)•(v (ph2 i)+bP (al1 (ph2 i)) (f1 (ph2 i)))) +
   ((1/4:ℝ):ℂ)•(bP ((4:ℝ)•be (ph2 i)) (fe (ph2 i))+(-1:ℂ)•bP (al2 i) (f2 i)):=by
   rw[e3 i,k8,k8,u (ph2 i)]
   ext k t
   simp only[bJ,aJ,d3,bG,
    aO]
   push_cast
   ring
  rw[e4,dA,dD]
  refine (fV _ _).trans ?_
  rw[eB,norm_real,aG (by norm_num)]
  linarith
lemma EC (eta:ℝ)(he:0<eta):m9P Q eta:=by
 have e:∀q:ℕ,m9P Q ((1/2)^q):=by
  intro q
  induction q with
  | zero=>rw[pow_zero];exact EB h
  | succ q ih=>
   have:=DP hA hsg h _ (by positivity) ih
   rwa [rI,<-gY]at this
 obtain⟨q,c⟩:=nN he (show (1/2:ℝ)<1 by norm_num)
 intro a b d al f s r g
 obtain⟨ph,M,al',f',p,o,n,m,l,k,j⟩:=e q a b d al f s r g
 exact⟨ph,M,al',f',p,o,n,m,l,k,λi F=>
  (j i F).trans (aC c.le (sqrt_nonneg _))⟩
end M9
theorem x7 (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) (m:ℕ->ℕ) (hm:StrictMono m)
 (al:ℕ->(ℕ →₀ ℝ)) (f:ℕ->ℕ->Vec) (b:∀i g,0<=al i g)
 (a:∀i,∑g∈(al i).support,al i g^2<=1)
 (c:∀i g,Dom Psi g (f i g)/\cut (m i) (m (i+1)) (f i g)=f i g) (eta:ℝ) (heta:0<eta) :
 ∃(ph:ℕ->ℕ) (M:ℝ) (al':ℕ->(ℕ →₀ ℝ)) (f':ℕ->ℕ->Vec),StrictMono ph/\1<=M /\
  (∀i g,0<=al' i g)/\(∀i,∑g∈(al' i).support,al' i g^2<=M^2) /\
  (∀g,Tendsto (λi=>al' i g) atTop (nhds 0)) /\
  (∀i g,Dom Psi g (f' i g)/\cut (m (ph i)) (m (ph i+1)) (f' i g)=f' i g) /\
  ∀i F,n1 (pair (bP (al (ph i)) (f (ph i))-bP (al' i) (f' i)) F)<=eta*Wn Psi F:=by
 obtain⟨ph,M,al',f',n,o,l,k,j,e,d⟩:=EC hA hsg h eta heta m (λi=>m (i+1))
  (λi=>hm.le_apply) al f b a c
 refine⟨ph,M+1,al',f',n,by linarith,l,λi=>(k i).trans (by nlinarith),j,e,λi F=>?_⟩
 rw[Ez]
 exact d i F
theorem vD (a:aT):Integrable (λt=>‖a t‖) haarAddCircle:=
 (a.continuous.norm).integrable_of_hasCompactSupport (aW _)
theorem Aw (a:aT):0<=n1 a:=integral_nonneg λ_=>aH _
theorem n4: n1 (0:aT)=0:=by simp[n1]
theorem nG (a b:aT):n1 (a+b)<=n1 a+n1 b:=by
 unfold n1
 rw[<-integral_add (vD a) (vD b)]
 exact integral_mono (vD _) ((vD a).add (vD b)) λt=>bR _ _
theorem sL {ι:Type}(S:Finset ι)(f:ι->aT):n1 (∑i∈S,f i)<=∑i∈S,n1 (f i):=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[n4]
 | insert a S b ih=>
  rw[bF b,bF b]
  exact (nG _ _).trans (by linarith)
theorem xF {ι:Type}(f:Vec)(S:Finset ι)(F:ι->Vec):
 pair f (∑i∈S,F i)=∑i∈S,pair f (F i):=by
 unfold pair
 rw[fW]
 refine aE rfl λi _=>?_
 rw[aR,aV]
theorem BF (f F:Vec):pair f F=∑i∈F.support,f i*F i:=by
 unfold pair
 have c:∑i∈f.support,f i*F i=∑i∈f.support∪F.support,f i*F i:=by
  refine bV cZ λi _ a=>?_
  rw[aL.mp a,zero_mul]
 have b:∑i∈F.support,f i*F i=∑i∈f.support∪F.support,f i*F i:=by
  refine bV dQ λi _ a=>?_
  rw[aL.mp a,mul_zero]
 rw[c,b]
theorem xT {ι:Type}(F:Vec)(S:Finset ι)(f:ι->Vec):
 pair (∑i∈S,f i) F=∑i∈S,pair (f i) F:=by
 simp_rw [BF]
 rw[fW]
 refine aE rfl λi _=>?_
 rw[aR,f9]
theorem gS (a b:ℕ)(F:Vec)(i:ℕ):
 cut a b F i=if a<=i/\i<b then F i else 0:=by
 unfold cut;rw[cY]
theorem uM {ι:Type}(a b:ℕ)(S:Finset ι)(F:ι->Vec):
 cut a b (∑i∈S,F i)=∑i∈S,cut a b (F i):=by
 ext1 i
 rw[gS,aR,aR]
 simp_rw [gS]
 split_ifs<;>simp
theorem Ax (G:Grp)(i:ℕ)(b:i∉eV G):bE G i=0:=by
 unfold bE
 rw[aR]
 refine bU λg c=>?_
 have:(G.2.2 g) i=0:=by
  by_contra a
  exact b (gA.mpr ⟨g,c,aM.mpr a⟩)
 have e:bv G g i=0:=by
  have d:bv G g i=rz ((G.2.2 g) i):=rfl
  rw[d,this];rfl
 rw[aJ,e,cQ]
theorem rR (G:Grp)(F:Vec)(b:∀i∈eV G,F i=0):pair (bE G) F=0:=by
 unfold pair
 refine bU λi _=>?_
 by_cases a:i∈eV G
 ·rw[b i a,mul_zero]
 ·rw[Ax G i a,zero_mul]
section
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Psi:Vec->ℕ->ℝ}
theorem Be (_h:bQ A sg Psi)(F:Vec):Wn Psi F^2=∑' g,Psi F g^2:=
 a9 (uD λ_=>aB _)
theorem lC (F:Vec):0<=Wn Psi F:=aQ _
theorem v5 (h:bQ A sg Psi)(F:Vec)(S:Finset ℕ):
 ∑g∈S,Psi F g^2<=Wn Psi F^2:=by
 rw[Be h]
 exact (cH h F).sum_le_tsum S λ_ _=>aB _
theorem CJ (h:bQ A sg Psi)(F:Vec)(S:Finset ℕ):
 ∑n∈S,Psi F (2*n+1)^2<=Wn Psi F^2:=by
 have:=v5 h F (S.image λn=>2*n+1)
 rwa [tP (λa _ b _ c=>by simpa using c)]at this
theorem t8 (h:bQ A sg Psi)(a b:ℕ)(F:Vec):Wn Psi (cut a b F)<=Wn Psi F:=by
 refine dO ?_
 exact (cH h _).tsum_le_tsum
  (λg=>aI (h.nonneg _ _) (uY h a b F g) 2) (cH h _)
theorem Bd (h:bQ A sg Psi)(G:Grp)(hG:Adm A Psi G)(F:Vec):
 n1 (pair (bE G) F)<=Wn Psi F:=by
 refine (mF h G hG F).trans ?_
 have a:=pS G.2.1.support (λg=>|co G g|) (λg=>Psi F g)
 simp only[sq_abs]at a
 have d:=v5 h F G.2.1.support
 have c:=hG.1
 have b:0<=∑g∈G.2.1.support,Psi F g^2:=bM λ_ _=>aB _
 refine aU ?_ (lC F) |>.2
 nlinarith
theorem Eg (hA:g6 A)(k:ℕ)(c:ℕ->ℝ)(hc:c∈A k)(b:ℕ):
 ∑g∈range b,c g^2<=1:=by
 obtain⟨b0,i,f,e,-⟩:=hA.basic k c hc
 rw[<-e]
 calc
  ∑g∈range b,c g^2<=∑g∈range (max b b0),c g^2:=
   aZ (sB (jE _ _))
    λ_ _ _=>aB _
  _=_:=by
   symm
   refine bV (sB (eJ _ _)) λg _ d=>?_
   by_contra a
   exact d (aS.mpr (f g λh=>a (by rw[h];norm_num)))
theorem BG (hA:g6 A)(h:bQ A sg Psi)(G:Grp)(hG:Adm A Psi G)(F:Vec)(u v:ℕ)
 (k M:ℕ) (c P D:ℕ->ℝ) (B:ℝ) (hB:1<=B) (hc:c∈A k) (hk:lab G≠k)
 (i:M<=k) (o:M<=lab G) (s:∀g,0<=P g) (w:∀g,0<=D g)
 (p:Summable (λg=>D g^2)) (q:∑' g,D g^2<=(1/2^k)^2)
 (t:∀g,Psi F g<=B*c g+P g+D g)
 (n:∀c'∈A (lab G),∀b,∑g∈range b,c' g*P g<=1/2^M) :
 n1 (pair (bE G) (cut u v F))<=6*B*(1/2^M):=by
 obtain⟨-,⟨c',a,l⟩,-⟩:=id hG
 obtain⟨b1,e,-,-,-⟩:=hA.basic _ c' a
 obtain⟨b2,m,-,-,-⟩:=hA.basic _ c hc
 set b:=G.2.1.support.sup id+1 with y
 have j:G.2.1.support⊆range b:=λg r=>
  aS.mpr (dZ (j8 (f:=id) r))
 have d:∀x:ℕ,M<=x->(1:ℝ)/2^x<=1/2^M:=λx hx=>
  eH (by positivity) (fU (by norm_num) hx)
 have e1:∑g∈range b,c' g*c g<=1/2^M:=
  (hA.orth _ _ hk c' a c hc b).trans (d _ (le_min o i))
 have e2:=n c' a b
 have e3:∑g∈range b,c' g*D g<=1/2^M:=by
  refine bD ?_ (d k i)
  have q1:=pS (range b) c' D
  have q2:=Eg hA _ c' a b
  have q3:∑g∈range b,D g^2<=(1/2^k)^2:=
   (p.sum_le_tsum _ λ_ _=>aB _).trans q
  have q4:0<=∑g∈range b,D g^2:=bM λ_ _=>aB _
  refine aU ?_ (by positivity) |>.2
  nlinarith
 calc
  n1 (pair (bE G) (cut u v F))<=∑g∈G.2.1.support,|co G g| *Psi (cut u v F) g:=
   mF h G hG _
  _<=∑g∈G.2.1.support,(2*c' g)*(B*c g+P g+D g):=by
   refine aK λg _=>?_
   exact cB (l g) ((uY h u v F g).trans (t g)) (h.nonneg _ _)
    (by linarith[e g])
  _<=∑g∈range b,(2*c' g)*(B*c g+P g+D g):=by
   refine aZ j λg _ _=>?_
   have:=e g;have:=m g;have:=s g;have:=w g
   positivity
  _=2*B*∑g∈range b,c' g*c g+2*∑g∈range b,c' g*P g
   + 2*∑g∈range b,c' g*D g:=by
   rw[aV,aV,aV,<-aP,
    <-aP]
   exact aE rfl λg _=>by ring
  _<=_:=by
   have:(0:ℝ)<1/2^M:=by positivity
   nlinarith
theorem CG (T:Finset ℕ):∑n∈T,ww n^2<=1/3000:=by
 have b:Summable (λn:ℕ=>((1:ℝ)/4)^n):=
  k0 (by norm_num) (by norm_num)
 have c:∀n,ww n^2=1/4096*(1/4:ℝ)^n:=λn=>by
  unfold ww
  rw[mG,gO,<-k7,mD,show (4:ℝ)=2^2 by norm_num,<-k7,
   show (n+6)*2=2*n+12 by ring,uZ]
  field_simp
  norm_num
 simp_rw [c]
 rw[<-aV]
 have a:=b.sum_le_tsum T λ_ _=>by positivity
 rw[tsum_geometric_of_lt_one (by norm_num) (by norm_num)]at a
 norm_num at a ⊢
 linarith
theorem Ai (hsg:c7 sg)(n n':ℕ)(G G':ℕ->Grp)(hG:IsChain sg n G)
 (e:IsChain sg n' G') (i j:ℕ) (d:0< i) (c:0<j) (g:i<dd n) (f:j<dd n')
 (a:lab (G i)=lab (G' j)):n=n'/\i=j/\∀l< i,G l=G' l:=by
 obtain⟨i,rfl⟩:=j5 d
 obtain⟨j,rfl⟩:=j5 c
 rw[dM]at *
 rw[dM]at *
 rw[hG.2.2.1 i g,e.2.2.1 j f]at a
 have b:=hsg.1 a
 rw[Prod.mk.injEq]at b
 have k:i=j:=by simpa using cD List.length b.2
 subst k
 refine⟨b.1,rfl,λl a=>?_⟩
 have h:=List.map_inj_left.mp b.2 l (nJ.mpr a)
 exact h
theorem Bb (hsg:c7 sg)(n:ℕ)(G:ℕ->Grp)(hG:IsChain sg n G)
 (t0 t:ℕ) (a:t0<t) (ht:t<dd n) (i:ℕ) (b:i∈eV (G t0)):i<lab (G t):=by
 obtain⟨t,rfl⟩:=j5 (Nat.zero_lt_of_lt a)
 rw[dM]at *
 rw[hG.2.2.1 t ht]
 exact ((hsg.2.2 (n,(List.range (t+1)).map G)).2 (G t0)
  (xI.mpr ⟨t0,nJ.mpr a,rfl⟩)).2 i b
end
structure jM (A:ℕ->Set (ℕ->ℝ)) (sg:ℕ×List Grp->ℕ) (Psi:Vec->ℕ->ℝ) (n:ℕ) (G:ℕ->Grp)
  (V:ℕ->Vec) (Rr:ℕ->ℕ) (P:ℕ->ℝ) (c D:ℕ->ℕ->ℝ) (B E0 E1:ℝ):Prop where
 hB:1<=B
 hE0:0<=E0
 hE1:0<=E1
 chain:IsChain sg n G
 adm:∀j<dd n,Adm A Psi (G j)
 mono:StrictMono Rr
 start:dd n<=Rr 0
 supp:∀j<dd n,cut (Rr j) (Rr (j+1)) (V j)=V j
 labs:∀j,j+1<dd n->Rr j<=lab (G (j+1))
 W:∀j<dd n,Wn Psi (V j)<=B
 hc:∀j<dd n,c j∈A (lab (G j))
 P0:∀g,0<=P g
 D0:∀j g,0<=D j g
 Ds:∀j,Summable (λg=>D j g^2)
 D2:∀j<dd n,∑' g,D j g^2<=(1/2^(lab (G j)))^2
 F:∀j<dd n,∀g,Psi (V j) g<=B*c j g+P g+D j g
 PA:∀s k,Rr (s+1)<=k->∀c'∈A k,∀b,∑g∈range b,c' g*P g<=1/2^(Rr s)
 tail:∀j<dd n,∀T:Finset ℕ,(∀n'∈T,Rr (j+1)<dd n') ->
    ∑n'∈T,Psi (V j) (2*n'+1)^2<=(1/(dd n:ℝ))^2
 E:∀s e,s<=e->e<=dd n ->
    n1 (∑j∈Ico s e,pair (bE (G j)) (V j))<=E0+(e-s:ℕ)*E1
def eZ (Rr:ℕ->ℕ) (d u v:ℕ):ℕ:=((range d).filter λj=>u<=Rr j/\Rr j<v).card
theorem EY (F:Finset ℕ)(d:ℕ)(f:∀x∈F,x<d)
 (hc:∀a∈F,∀b∈F,∀x,a<=x->x<=b->x∈F):∃s e,s<=e/\e<=d/\F=Ico s e:=by
 rcases F.eq_empty_or_nonempty with rfl | c
 ·exact⟨0,0,le_rfl,dS _,by simp⟩
 ·refine⟨F.min' c,F.max' c+1,?_,f _ (F.max'_mem c),?_⟩
  ·exact (F.min'_le_max' c).trans (kU _)
  ·ext x
   rw[bI]
   constructor
   ·exact λhx=>⟨F.min'_le x hx,dZ (F.le_max' x hx)⟩
   ·exact λhx=>hc _ (F.min'_mem c) _ (F.max'_mem c) x hx.1 (Nat.le_of_lt_succ hx.2)
theorem BT (S:Finset ℕ)(Q:ℕ->Prop)[DecidablePred Q](f:ℕ->ℝ)(B:ℝ)(hB:0<=B)
 (d:∀j∈S,f j<=B) (h:∀i j,Q i->Q j->i=j) :
 ∑j∈S,(if Q j then f j else 0)<=B:=by
 rw[<-e8]
 have l:(S.filter Q).card<=1:=Finset.card_le_one.mpr λa g b e=>
  h a b (cF.mp g).2 (cF.mp e).2
 have k:=dW (S.filter Q) f B λj c=>d j (cF.mp c).1
 rw[bA]at k
 have m:((S.filter Q).card:ℝ)<=1:=by exact_mod_cast l
 nlinarith
section
variable {n:ℕ}{G:ℕ->Grp}
 {V:ℕ->Vec} {Rr:ℕ->ℕ} {P:ℕ->ℝ} {c D:ℕ->ℕ->ℝ} {B E0 E1:ℝ}
theorem lR (d:jM A sg Psi n G V Rr P c D B E0 E1)(j:ℕ)(b:j<dd n)(i:ℕ)
 (e:V j i≠0):Rr j<=i/\i<Rr (j+1):=by
 have f:=d.supp j b
 by_contra a
 apply e
 rw[<-f,gS,if_neg a]
theorem CM (h:bQ A sg Psi)(d:jM A sg Psi n G V Rr P c D B E0 E1)
 (u v p q:ℕ) (H:q<=dd n) :
 n1 (∑j∈Ico p q,pair (bE (G j)) (cut u v (V j))) <=
  2*B+E0+eZ Rr (dd n) u v*E1:=by
 have hB:=d.hB
 set f:ℕ->aT:=λj=>pair (bE (G j)) (cut u v (V j)) with hf
 set full:ℕ->Prop:=λj=>u<=Rr j/\Rr (j+1)<=v with J
 set Pu:ℕ->Prop:=λj=>Rr j<u/\u<Rr (j+1) with h0
 set Pv:ℕ->Prop:=λj=>Rr j<v/\v<Rr (j+1) with Z
 classical
 have r:∀w i j,(Rr i<w/\w<Rr (i+1))->(Rr j<w/\w<Rr (j+1))->i=j:=by
  intro w i j I y
  rcases l5 i j with m | m | m
  ·have:=d.mono.monotone (nT m);simp only[qD]at this;omega
  ·exact m
  ·have:=d.mono.monotone (nT m);simp only[qD]at this;omega
 have N:∀j∈Ico p q,n1 (f j)<=B:=λj y=>by
  have t:=(bI.mp y).2.trans_le H
  exact ((Bd h (G j) (d.adm j t) _).trans (t8 h u v (V j))).trans (d.W j t)
 have z:∀j∈Ico p q,f j=(if full j then pair (bE (G j)) (V j) else 0) +
  ((if Pu j then f j else 0)+(if Pv j/\¬ Pu j then f j else 0)):=by
  intro j y
  have t:=(bI.mp y).2.trans_le H
  have S:=lR d j t
  have F:(Rr (j+1)<=u\/v<=Rr j)->f j=0:=by
   intro g
   apply rR
   intro i _
   rw[gS]
   split_ifs with I
   ·by_contra C
    have:=S i C
    omega
   ·rfl
  have U:full j->f j=pair (bE (G j)) (V j):=by
   intro g
   have:cut u v (V j)=V j:=by
    ext1 i
    rw[gS]
    split_ifs with I
    ·rfl
    ·by_contra C
     have l:=S i (o1 C)
     have k:=g.1
     have o:=g.2
     omega
   simp only[hf,this]
  have T:=d.mono (jV j)
  simp only[qD]at T
  by_cases l:full j
  ·have k:¬ Pu j:=λg=>absurd g.1 (not_lt.mpr l.1)
   have o:¬ Pv j:=λg=>absurd g.2 (not_lt.mpr l.2)
   rw[if_pos l,if_neg k,if_neg (λg=>o g.1),U l,d2,d2]
  ·by_cases k:Pu j
   ·rw[if_neg l,if_pos k,if_neg (λg=>g.2 k),dM,d2]
   ·by_cases o:Pv j
    ·rw[if_neg l,if_neg k,if_pos ⟨o,k⟩,dM,dM]
    ·rw[if_neg l,if_neg k,if_neg (λg=>o g.1),d2,d2]
     apply F
     simp only[J,h0,Z,not_and,not_lt,not_le]at l k o
     by_cases q1:u<=Rr j
     ·have:=l q1
      right
      by_contra q2
      have:=o (not_le.mp q2)
      omega
     ·left;exact k (not_le.mp q1)
 rw[aE rfl z,aP,aP]
 have M:∀(Q:Prop) [Decidable Q] (x:aT),n1 (if Q then x else 0)=if Q then n1 x else 0:=by
  intro Q _ x;split_ifs;rfl;exact n4
 have b1:n1 (∑j∈Ico p q,if Pu j then f j else 0)<=B:=by
  refine (sL _ _).trans ?_
  simp_rw [M]
  exact BT _ Pu _ B (by linarith) N (r u)
 have b2:n1 (∑j∈Ico p q,if Pv j/\¬ Pu j then f j else 0)<=B:=by
  refine (sL _ _).trans ?_
  simp_rw [M]
  exact BT _ (λj=>Pv j/\¬ Pu j) _ B (by linarith) N
   (λi j I y=>r v i j I.1 y.1)
 have b3:n1 (∑j∈Ico p q,if full j then pair (bE (G j)) (V j) else 0) <=
  E0+eZ Rr (dd n) u v*E1:=by
  rw[<-e8]
  obtain⟨s,e,R,he,hF⟩:=EY ((Ico p q).filter full) (dd n)
   (λx hx=>(bI.mp (cF.mp hx).1).2.trans_le H) (by
    intro a Y b X x O L
    rw[cF,bI]at *
    refine⟨⟨Y.1.1.trans O,L.trans_lt X.1.2⟩,?_,?_⟩
    ·exact Y.2.1.trans (d.mono.monotone O)
    ·exact (d.mono.monotone (Nat.succ_le_succ L)).trans X.2.2)
  have K:e-s<=eZ Rr (dd n) u v:=by
   rw[<-m5,<-hF]
   refine jW λx hx=>?_
   rw[cF,bI]at hx
   rw[cF,aS]
   exact⟨hx.1.2.trans_le H,hx.2.1,(d.mono (jV x)).trans_le hx.2.2⟩
  rw[hF]
  refine (d.E s e R he).trans ?_
  have:((e-s:ℕ):ℝ)<=eZ Rr (dd n) u v:=by exact_mod_cast K
  have:=aC this d.hE1
  linarith
 have t1:=nG (∑j∈Ico p q,if full j then pair (bE (G j)) (V j) else 0)
  ((∑j∈Ico p q,if Pu j then f j else 0)+∑j∈Ico p q,if Pv j/\¬ Pu j then f j else 0)
 have t2:=nG (∑j∈Ico p q,if Pu j then f j else 0)
  (∑j∈Ico p q,if Pv j/\¬ Pu j then f j else 0)
 linarith
end
section
variable {n:ℕ}{G:ℕ->Grp}
 {V:ℕ->Vec} {Rr:ℕ->ℕ} {P:ℕ->ℝ} {c D:ℕ->ℕ->ℝ} {B E0 E1:ℝ}
theorem Ba (B E0 E1:ℝ)(k:ℕ)(hB:1<=B)(hE0:0<=E0)(hE1:0<=E1):
 0<=3*B+E0+k*E1:=by
 have:=aD (b9 k:(0:ℝ)<=k) hE1
 linarith
theorem CL (hsg:c7 sg)(h:bQ A sg Psi)(d:jM A sg Psi n G V Rr P c D B E0 E1)
 (n':ℕ) (G':ℕ->Grp) (i:IsChain sg n' G') (k:∀j<dd n',Adm A Psi (G' j))
 (s u v t0:ℕ) (J:Finset ℕ)
 (hJ:∀t,t∈J↔(t0<t/\t<dd n')/\s+2<=t/\t<dd n/\lab (G' t)=lab (G t)) :
 n1 (∑t∈J,pair (bE (G' t)) (cut u v (V t))) <=
  if n'=n then 3*B+E0+eZ Rr (dd n) u v*E1 else 0:=by
 have hB:=d.hB
 have hE0:=d.hE0
 have hE1:=d.hE1
 rcases J.eq_empty_or_nonempty with rfl | a
 ·rw[lX,n4]
  split_ifs
  ·exact Ba _ _ _ _ hB hE0 hE1
  ·exact le_rfl
 ·have hm:=(hJ _).mp (J.max'_mem a)
  set jm:=J.max' a with l
  obtain⟨e1,-,e2⟩:=Ai hsg n n' G G' d.chain i jm jm (by omega) (by omega) hm.2.2.1
   hm.1.2 hm.2.2.2.symm
  subst e1
  rw[if_pos rfl]
  have g:J=insert jm (Ico (max (t0+1) (s+2)) jm):=by
   ext x
   rw[Finset.mem_insert,bI,max_le_iff]
   constructor
   ·intro hx
    have f:=J.le_max' x hx
    have e:=(hJ x).mp hx
    rcases f.eq_or_lt with b | b
    ·exact Or.inl b
    ·exact Or.inr ⟨⟨e.1.1,e.2.1⟩,b⟩
   ·rintro (rfl | hx)
    ·exact J.max'_mem a
    ·refine (hJ x).mpr ⟨⟨hx.1.1,by omega⟩,hx.1.2,by omega,by rw[e2 x hx.2]⟩
  rw[g,bF (by simp)]
  have f:∑t∈Ico (max (t0+1) (s+2)) jm,pair (bE (G' t)) (cut u v (V t)) =
   ∑t∈Ico (max (t0+1) (s+2)) jm,pair (bE (G t)) (cut u v (V t)):=
   aE rfl λt ht=>by rw[e2 t (bI.mp ht).2]
  rw[f]
  have e:=CM h d u v (max (t0+1) (s+2)) jm hm.1.2.le
  have b:n1 (pair (bE (G' jm)) (cut u v (V jm)))<=B:=
   ((Bd h (G' jm) (k jm hm.1.2) _).trans (t8 h u v (V jm))).trans (d.W jm hm.1.2)
  have m:=nG (pair (bE (G' jm)) (cut u v (V jm)))
   (∑t∈Ico (max (t0+1) (s+2)) jm,pair (bE (G t)) (cut u v (V t)))
  linarith
theorem Bc (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1)
 (n':ℕ) (G':ℕ->Grp) (E:IsChain sg n' G') (H:∀j<dd n',Adm A Psi (G' j))
 (s u v:ℕ) :
 n1 (pair (∑t∈range (dd n'),bE (G' t))
  (cut u v (∑j∈Ico (s+2) (dd n),V j))) <=
  Wn Psi (cut u v (∑j∈Ico (s+2) (dd n),V j)) +
  dd n'*(dd n*(6*B*(1/2^(Rr (s+1))))) +
  (if n'=n then 3*B+E0+eZ Rr (dd n) u v*E1 else 0):=by
 classical
 have hB:=d.hB
 have hE0:=d.hE0
 have hE1:=d.hE1
 set U:=cut u v (∑j∈Ico (s+2) (dd n),V j) with hU
 have N:U=∑j∈Ico (s+2) (dd n),cut u v (V j):=uM _ _ _ _
 have h5:(0:ℝ)<=if n'=n then 3*B+E0+eZ Rr (dd n) u v*E1 else 0:=by
  split_ifs
  ·exact Ba _ _ _ _ hB hE0 hE1
  ·exact le_rfl
 have ha:0<=Wn Psi U:=lC U
 set eps:ℝ:=6*B*(1/2^(Rr (s+1))) with h7
 have g:0<=eps:=
  aD (by linarith) (one_div_nonneg.mpr (pow_nonneg (by norm_num) _))
 have q:∀x:ℝ,0<=x->∀k:ℕ,0<=(k:ℝ)*x:=λx hx k=>aD (b9 k) hx
 have h6:=q _ (q _ g (dd n)) (dd n')
 rw[xT]
 by_cases I:∃t,t<dd n'/\∃i∈eV (G' t),U i≠0
 swap
 ·have:∑t∈range (dd n'),pair (bE (G' t)) U=0:=by
   refine bU λt ht=>rR _ _ λi W=>?_
   by_contra o
   exact I ⟨t,aS.mp ht,i,W,o⟩
  rw[this,n4]
  linarith
 set t0:=Nat.find I with h8
 obtain⟨b,i0,h4,C⟩:=oC I
 have Q:∀t<t0,pair (bE (G' t)) U=0:=by
  intro t ht
  refine rR _ _ λi W=>?_
  by_contra o
  exact pQ I ht ⟨ht.trans b,i,W,o⟩
 have T:Rr (s+2)<=i0:=by
  rw[N,aR]at C
  obtain⟨j,a,L⟩:=iI C
  rw[bI]at a
  rw[gS]at L
  have h3:V j i0≠0:=λhh=>L (by rw[hh];simp)
  exact (d.mono.monotone a.1).trans (lR d j a.2 i0 h3).1
 have R:∀t,t0<t->t<dd n'->Rr (s+2)<=lab (G' t):=λt l r=>
  T.trans (Bb hsg n' G' E t0 t l r i0 h4).le
 have J:Rr (s+1)<=Rr (s+2):=d.mono.monotone (kU _)
 have z:∀t,t0<t->t<dd n'->∀j∈Ico (s+2) (dd n),lab (G' t)≠lab (G j) ->
  n1 (pair (bE (G' t)) (cut u v (V j)))<=eps:=by
  intro t l r j a o
  rw[bI]at a
  have e:=R t l r
  have h0:Rr (s+1)<=lab (G j):=by
   obtain⟨j',rfl⟩:∃j',j=j'+1:=⟨j-1,by omega⟩
   exact (d.mono.monotone (show s+1<=j' by omega)).trans (d.labs j' a.2)
  exact BG hA h (G' t) (H t r) (V j) u v (lab (G j)) (Rr (s+1)) (c j) P (D j) B hB
   (d.hc j a.2) o h0 (J.trans e) d.P0 (d.D0 j) (d.Ds j) (d.D2 j a.2) (d.F j a.2)
   (d.PA (s+1) _ e)
 set mt:ℕ->Prop:=λt=>s+2<=t/\t<dd n/\lab (G' t)=lab (G t) with h9
 set m:ℕ->aT:=λt=>if mt t then pair (bE (G' t)) (cut u v (V t)) else 0 with hm
 have K:∀S⊆Ico (s+2) (dd n),(S.card:ℝ)<=dd n:=by
  intro S X
  have l:=jW X
  rw[m5]at l
  exact_mod_cast l.trans (v8 _ _)
 have M:∀S⊆Ico (s+2) (dd n),∀f:ℕ->aT,(∀j∈S,n1 (f j)<=eps) ->
  n1 (∑j∈S,f j)<=dd n*eps:=by
  intro S X f hf
  refine (sL _ _).trans ((dW S _ eps hf).trans ?_)
  rw[bA]
  exact aC (K S X) g
 have O:∀t∈Ico (t0+1) (dd n'),n1 (pair (bE (G' t)) U-m t)<=dd n*eps:=by
  intro t ht
  rw[bI]at ht
  have w:∀j∈Ico (s+2) (dd n),lab (G' t)=lab (G j)->j=t:=by
   intro j a e
   rw[bI]at a
   exact (Ai hsg n n' G G' d.chain E j t (by omega) (by omega) a.2 ht.2 e.symm).2.1
  rw[N,xF]
  by_cases p:mt t
  ·have Y:t∈Ico (s+2) (dd n):=bI.mpr ⟨p.1,p.2.1⟩
   rw[<-Finset.add_sum_erase _ _ Y]
   simp only[hm,if_pos p,add_sub_cancel_left]
   refine M _ (Finset.erase_subset _ _) _ λj a=>?_
   rw[Finset.mem_erase]at a
   exact z t ht.1 ht.2 j a.2 λe=>a.1 (w j a.2 e)
  ·simp only[hm,if_neg p,mP]
   refine M _ (fK _) _ λj a=>?_
   refine z t ht.1 ht.2 j a λe=>p ?_
   have Z:=w j a e
   subst Z
   exact⟨(bI.mp a).1,(bI.mp a).2,e⟩
 have y:∑t∈range (dd n'),pair (bE (G' t)) U=pair (bE (G' t0)) U +
  (∑t∈Ico (t0+1) (dd n'),(pair (bE (G' t)) U-m t) +
   ∑t∈Ico (t0+1) (dd n'),m t):=by
  rw[<-aP]
  simp only[gX]
  rw[Finset.range_eq_Ico,<-Finset.sum_Ico_consecutive _ (dS t0) b.le,
   Finset.sum_eq_sum_Ico_succ_bot b,bU,dM]
  exact λt ht=>Q t (bI.mp ht).2
 have r1:n1 (pair (bE (G' t0)) U)<=Wn Psi U:=Bd h _ (H t0 b) U
 have r2:n1 (∑t∈Ico (t0+1) (dd n'),(pair (bE (G' t)) U-m t)) <=
  dd n'*(dd n*eps):=by
  refine (sL _ _).trans ((dW _ _ _ O).trans ?_)
  rw[bA,m5]
  refine aC ?_ (q _ g _)
  exact_mod_cast v8 _ _
 have r3:n1 (∑t∈Ico (t0+1) (dd n'),m t) <=
  if n'=n then 3*B+E0+eZ Rr (dd n) u v*E1 else 0:=by
  simp only[hm]
  rw[<-e8]
  refine CL hsg h d n' G' E H s u v t0 _ λt=>⟨λhx=>?_,λhx=>?_⟩
  ·have l:=cF.mp hx
   have r:=bI.mp l.1
   exact⟨⟨r.1,r.2⟩,l.2⟩
  ·exact cF.mpr ⟨bI.mpr ⟨hx.1.1,hx.1.2⟩,hx.2⟩
 rw[y]
 have t1:=nG (pair (bE (G' t0)) U)
  (∑t∈Ico (t0+1) (dd n'),(pair (bE (G' t)) U-m t) +
   ∑t∈Ico (t0+1) (dd n'),m t)
 have t2:=nG (∑t∈Ico (t0+1) (dd n'),(pair (bE (G' t)) U-m t))
  (∑t∈Ico (t0+1) (dd n'),m t)
 linarith
end
section
variable {n:ℕ}{G:ℕ->Grp}
 {V:ℕ->Vec} {Rr:ℕ->ℕ} {P:ℕ->ℝ} {c D:ℕ->ℕ->ℝ} {B E0 E1:ℝ}
theorem BH (Rr:ℕ->ℕ)(d N:ℕ)(a:ℕ->ℕ)(c:Monotone a):
 ∑k∈range N,eZ Rr d (a k) (a (k+1))<=d:=by
 unfold eZ
 simp_rw [Finset.card_filter]
 rw[fW]
 calc
  _<=∑j∈range d,1:=by
   refine aK λj _=>?_
   rw[<-Finset.card_filter]
   refine Finset.card_le_one.mpr λx hx y e=>?_
   rw[cF]at hx e
   rcases l5 x y with b | b | b
   ·have:a (x+1)<=a y:=c b
    omega
   ·exact b
   ·have:a (y+1)<=a x:=c b
    omega
  _=d:=by simp
theorem CI (d:jM A sg Psi n G V Rr P c D B E0 E1)(g:Vec)(w:ℝ)(s u v:ℕ)
 (hc:eZ Rr (dd n) u v=0) :
 (w*n1 (pair g (cut u v (∑j∈Ico (s+2) (dd n),V j))))^2 <=
  ∑j∈range (dd n),(w*n1 (pair g (cut u v (V j))))^2:=by
 rw[uM]
 by_cases p:∃j∈Ico (s+2) (dd n),cut u v (V j)≠0
 ·obtain⟨j,h,m⟩:=p
  have l:∀x∈Ico (s+2) (dd n),∀y∈Ico (s+2) (dd n),
   cut u v (V x)≠0->cut u v (V y)≠0->¬ x<y:=by
   intro x hx y o b q r
   rw[bI]at hx o
   obtain⟨i,k⟩:=Finsupp.ne_iff.mp b
   obtain⟨i',e⟩:=Finsupp.ne_iff.mp q
   rw[gS,Finsupp.zero_apply]at k e
   have q1:u<=i/\i<v:=by by_contra a;exact k (if_neg a)
   have q2:u<=i'/\i'<v:=by by_contra a;exact e (if_neg a)
   rw[if_pos q1]at k
   rw[if_pos q2]at e
   have r1:=lR d x hx.2 i k
   have r2:=lR d y o.2 i' e
   have r3:Rr (x+1)<=Rr y:=d.mono.monotone r
   unfold eZ at hc
   rw[Finset.card_eq_zero,Finset.filter_eq_empty_iff]at hc
   exact hc (aS.mpr o.2) ⟨by omega,by omega⟩
  have z:∀x∈Ico (s+2) (dd n),x≠j->cut u v (V x)=0:=by
   intro x hx t
   by_contra b
   rcases e6 t with a | a
   ·exact l x hx j h b m a
   ·exact l j h x hx m b a
  rw[dJ j h z]
  exact fP (f:=λj=>(w*n1 (pair g (cut u v (V j))))^2)
   (λ_ _=>aB _) (aS.mpr (bI.mp h).2)
 ·have:∑j∈Ico (s+2) (dd n),cut u v (V j)=0:=
   bU λj h=>by by_contra C;exact p ⟨j,h,C⟩
  rw[this]
  have E:pair g (0:Vec)=0:=by simp[pair]
  rw[E,n4,mul_zero]
  exact (by norm_num:(0:ℝ)^2<=0).trans (bM λ_ _=>aB _)
theorem wF (d:jM A sg Psi n G V Rr P c D B E0 E1)(s:ℕ):
 ∑j∈Ico (s+2) (dd n),V j =
  cut (Rr (s+2)) (Rr (dd n)) (∑j∈range (dd n),V j):=by
 rw[uM]
 have e:Ico (s+2) (dd n)=(range (dd n)).filter λj=>s+2<=j:=by
  ext x
  rw[bI,cF,aS,and_comm]
 rw[e,e8]
 refine aE rfl λj a=>?_
 rw[aS]at a
 ext1 i
 rw[gS]
 by_cases b:V j i=0
 ·split_ifs<;>simp[b]
 ·have g:=lR d j a i b
  have f:Rr (j+1)<=Rr (dd n):=d.mono.monotone a
  split_ifs with q1 q2 q2
  ·rfl
  ·have:=d.mono.monotone q1
   omega
  ·have:Rr (j+1)<=Rr (s+2):=d.mono.monotone (by omega)
   omega
  ·rfl
theorem Ef (M:ℕ)(c:10<=M):M^3<=2^M:=by
 induction M,c using Nat.le_induction with
 | base=>norm_num
 | succ M c ih=>
  rw[gY 2 M]
  have a:10*(M*M)<=M*(M*M):=fN _ c
  have b:10*M<=M*M:=fN _ c
  nlinarith[a,b,ih,c]
theorem EZ (x y M:ℕ)(hx:x<=M)(c:y<=M)(b:1<=y)(f:10<=M)(w B:ℝ):
 y*(w*(x*(y*(6*B*(1/2^M)))))^2<=36*B^2*w^2:=by
 have j:x*y*y<=2^M:=by
  refine bD ?_ (Ef M f)
  calc
   x*y*y<=M*M*M:=vL (vL hx c) c
   _=M^3:=by ring
 have i:(x:ℝ)*y*y<=2^M:=by exact_mod_cast j
 have a:(1:ℝ)<=y:=by exact_mod_cast b
 have k:(0:ℝ)<=x:=b9 x
 have e:(0:ℝ)<2^M:=by positivity
 set q:ℝ:=x*y*y*(1/2^M) with d
 have m:0<=q:=by positivity
 have l:q<=1:=by rw[d,mul_one_div,eE e];exact i
 have p:(y:ℝ)*(w*(x*(y*(6*B*(1/2^M)))))^2*y=36*B^2*w^2*q^2:=by
  rw[d];ring
 have h:0<=(y:ℝ)*(w*(x*(y*(6*B*(1/2^M)))))^2:=by positivity
 have g:q^2<=1:=by nlinarith
 have o:36*B^2*w^2*q^2<=36*B^2*w^2:=eW (by positivity) g
 have n:=aA a h
 linarith
end
section
variable {n:ℕ}{G:ℕ->Grp}
 {V:ℕ->Vec} {Rr:ℕ->ℕ} {P:ℕ->ℝ} {c D:ℕ->ℕ->ℝ} {B E0 E1:ℝ}
theorem zD (n:ℕ):10<=dd n:=by
 unfold dd
 calc
  10<=2^4:=by norm_num
  _<=2^(4*(n+6)):=Nat.pow_le_pow_right (by norm_num) (by omega)
theorem xM (n:ℕ):0<=ww n:=by unfold ww;positivity
theorem EU (n:ℕ):ww n<=1:=by
 unfold ww
 exact kY (g9 (by norm_num)) (by positivity)
theorem Ea (w x X e r R:ℝ)(_hw:0<=w)(hx:0<=x)(h:x<=X+e+r)(b:r^2<=R):
 (w*x)^2<=3*w^2*X^2+3*(w*e)^2+3*w^2*R:=by
 have f:x^2<=(X+e+r)^2:=aI hx h 2
 have d:(X+e+r)^2<=3*X^2+3*e^2+3*r^2:=by
  nlinarith[aB (X-e),aB (X-r),aB (e-r)]
 have a:x^2<=3*X^2+3*e^2+3*R:=by linarith
 have c:=aA a (aB w)
 nlinarith
theorem t7 (n' N:ℕ)(G':ℕ->ℕ->Grp)(a:ℕ->ℕ)(F:Vec):
 cE n' N G' a F^2=∑k∈range N,
  (ww n'*n1 (pair (∑j∈range (dd n'),bE (G' k j)) (cut (a k) (a (k+1)) F)))^2:=
 a9 (bM λ_ _=>aB _)
theorem Ec (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1)
 (n':ℕ) (G':ℕ->Grp) (l:IsChain sg n' G') (m:∀j<dd n',Adm A Psi (G' j)) (s u v:ℕ) :
 (ww n'*n1 (pair (∑t∈range (dd n'),bE (G' t))
  (cut u v (∑j∈Ico (s+2) (dd n),V j))))^2 <=
  ∑j∈range (dd n),
   (ww n'*n1 (pair (∑t∈range (dd n'),bE (G' t)) (cut u v (V j))))^2 +
  3*ww n'^2*Wn Psi (cut u v (∑j∈Ico (s+2) (dd n),V j))^2 +
  eZ Rr (dd n) u v*(3*(ww n'*(dd n'*(dd n*(6*B*(1/2^(Rr (s+1)))))))^2 +
   (if n'=n then 6*ww n^2*(3*B+E0)^2 else 0)) +
  (eZ Rr (dd n) u v:ℝ)^2*(if n'=n then 6*ww n^2*E1^2 else 0):=by
 have z0:(0:ℝ)<=if n'=n then 6*ww n^2*(3*B+E0)^2 else 0:=by
  split_ifs
  ·exact aD (aD (by norm_num) (aB _)) (aB _)
  ·exact le_rfl
 have z1:(0:ℝ)<=if n'=n then 6*ww n^2*E1^2 else 0:=by
  split_ifs
  ·exact aD (aD (by norm_num) (aB _)) (aB _)
  ·exact le_rfl
 have g:=Bc hA hsg h d n' G' l m s u v
 have a:=CI d (∑t∈range (dd n'),bE (G' t)) (ww n') s u v
 have i:=Aw (pair (∑t∈range (dd n'),bE (G' t))
  (cut u v (∑j∈Ico (s+2) (dd n),V j)))
 have r:0<=∑j∈range (dd n),
  (ww n'*n1 (pair (∑t∈range (dd n'),bE (G' t)) (cut u v (V j))))^2:=
  bM λ_ _=>aB _
 generalize ∑j∈range (dd n),
  (ww n'*n1 (pair (∑t∈range (dd n'),bE (G' t)) (cut u v (V j))))^2=Y at *
 generalize n1 (pair (∑t∈range (dd n'),bE (G' t))
  (cut u v (∑j∈Ico (s+2) (dd n),V j)))=x at *
 generalize Wn Psi (cut u v (∑j∈Ico (s+2) (dd n),V j))=X at *
 generalize (dd n':ℝ)*(dd n*(6*B*(1/2^(Rr (s+1)))))=e at *
 have p:=xM n'
 by_cases hc:eZ Rr (dd n) u v=0
 ·have:=a hc
  rw[hc]
  have q:0<=3*ww n'^2*X^2:=
   aD (aD (by norm_num) (aB _)) (aB _)
  simp only[wI,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,d2]
  linarith
 ·have b:(1:ℝ)<=eZ Rr (dd n) u v:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
  generalize (eZ Rr (dd n) u v:ℝ)=C at *
  have o:=Ea (ww n') x X e _
   (if n'=n then 2*(3*B+E0)^2+2*(C^2*E1^2) else 0) p i g (by
    split_ifs
    ·nlinarith[aB (3*B+E0-C*E1)]
    ·norm_num)
  have q1:0<=3*(ww n'*e)^2:=aD (by norm_num) (aB _)
  by_cases f:n'=n
  ·have k:ww n=ww n':=by rw[f]
   simp only[if_pos f,k]at o z0 ⊢
   have q2:=aC b (bZ q1 z0)
   linarith
  ·simp only[if_neg f]at o ⊢
   have q2:=aC b q1
   linarith
theorem CK (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1) (n' s:ℕ) (e:dd n'<=Rr (s+1))
 (N:ℕ) (G':ℕ->ℕ->Grp) (a:ℕ->ℕ) (b:gN A sg Psi n' N G' a) :
 cE n' N G' a (∑j∈Ico (s+2) (dd n),V j)^2 <=
  ∑j∈range (dd n),Psi (V j) (2*n'+1)^2 +
  3*ww n'^2*Wn Psi (∑j∈range (dd n),V j)^2+108*B^2*ww n'^2 +
  (if n'=n then 6*ww n^2*(dd n*(3*B+E0)^2+(dd n:ℝ)^2*E1^2) else 0):=by
 have f:=aK λk (hk:k∈range N)=>
  Ec hA hsg h d n' (G' k) (b.2 k (aS.mp hk)).1
   (b.2 k (aS.mp hk)).2 s (a k) (a (k+1))
 rw[<-t7 n' N G' a]at f
 refine f.trans ?_
 rw[aP,aP,aP,fW,
  <-aV,<-f9,<-f9]
 have s1:∑j∈range (dd n),∑k∈range N,(ww n'*n1 (pair (∑t∈range (dd n'),
  bE (G' k t)) (cut (a k) (a (k+1)) (V j))))^2 <=
  ∑j∈range (dd n),Psi (V j) (2*n'+1)^2:=by
  refine aK λj _=>?_
  rw[<-t7 n' N G' a]
  have q1:=h.lower (V j) n' N G' a b
  have q2:0<=ww n'*l2 (V j):=aD (xM n') (aQ _)
  have q3:cE n' N G' a (V j)<=Psi (V j) (2*n'+1):=by linarith
  exact aI (aQ _) q3 2
 have s2:∑k∈range N,Wn Psi (cut (a k) (a (k+1)) (∑j∈Ico (s+2) (dd n),V j))^2 <=
  Wn Psi (∑j∈range (dd n),V j)^2:=by
  refine ((eC h).cut2 _ a N b.1).trans ?_
  rw[wF d s]
  exact aI (lC _) (t8 h _ _ _) 2
 have s3:∑k∈range N,(eZ Rr (dd n) (a k) (a (k+1)):ℝ)<=dd n:=by
  exact_mod_cast BH Rr (dd n) N a b.1
 have s4:∑k∈range N,(eZ Rr (dd n) (a k) (a (k+1)):ℝ)^2<=(dd n:ℝ)^2:=by
  calc
   _<=∑k∈range N,(dd n:ℝ)*(eZ Rr (dd n) (a k) (a (k+1)):ℝ):=by
    refine aK λk _=>?_
    have q:(eZ Rr (dd n) (a k) (a (k+1)):ℝ)<=dd n:=by
     have:=vM (range (dd n))
      (λj=>a k<=Rr j/\Rr j<a (k+1))
     rw[eF]at this
     exact_mod_cast this
    rw[sq]
    exact aC q (b9 _)
   _<=_:=by
    rw[<-aV,sq]
    exact aA s3 (b9 _)
 have s5:=EZ (dd n') (dd n) (Rr (s+1)) e (d.start.trans (d.mono.monotone (dS _)))
  (bD (by norm_num) (zD n)) ((zD n').trans e) (ww n') B
 have z0:(0:ℝ)<=if n'=n then 6*ww n^2*(3*B+E0)^2 else 0:=by
  split_ifs
  ·exact aD (aD (by norm_num) (aB _)) (aB _)
  ·exact le_rfl
 have z1:(0:ℝ)<=if n'=n then 6*ww n^2*E1^2 else 0:=by
  split_ifs
  ·exact aD (aD (by norm_num) (aB _)) (aB _)
  ·exact le_rfl
 have r2:=aA s2 (aD (by norm_num:(0:ℝ)<=3) (aB (ww n')))
 have r3:=aC s3 (bZ (aD (by norm_num:(0:ℝ)<=3)
  (aB (ww n'*(dd n'*(dd n*(6*B*(1/2^(Rr (s+1))))))))) z0)
 have r4:=aC s4 z1
 have r5:(if n'=n then 6*ww n^2*(dd n*(3*B+E0)^2+(dd n:ℝ)^2*E1^2) else 0) =
  dd n*(if n'=n then 6*ww n^2*(3*B+E0)^2 else 0) +
  (dd n:ℝ)^2*(if n'=n then 6*ww n^2*E1^2 else 0):=by
  split_ifs<;>ring
 rw[r5]
 generalize ww n'*((dd n':ℝ)*((dd n:ℝ)*(6*B*(1/2^(Rr (s+1))))))=del at r3 s5 ⊢
 linarith
end
section
variable {n:ℕ}{G:ℕ->Grp}
 {V:ℕ->Vec} {Rr:ℕ->ℕ} {P:ℕ->ℝ} {c D:ℕ->ℕ->ℝ} {B E0 E1:ℝ}
theorem CH {M:Type}[AddCommMonoid M](V:ℕ->M)(d s:ℕ):
 ∑j∈range d,V j =
  ∑j∈(range d).filter (λj=>j<s),V j +
  ∑j∈(range d).filter (λj=>j=s\/j=s+1),V j +
  ∑j∈Ico (s+2) d,V j:=by
 have a:Ico (s+2) d=(range d).filter λj=>s+2<=j:=by
  ext x
  rw[bI,cF,aS,and_comm]
 rw[a,e8,e8,e8,<-aP,
  <-aP]
 refine aE rfl λj _=>?_
 rcases lt_or_ge j s with q | q
 ·rw[if_pos q,if_neg (by omega),if_neg (by omega),d2,d2]
 ·by_cases q2:s+2<=j
  ·rw[if_neg (by omega),if_neg (by omega),if_pos q2,dM,dM]
  ·rw[if_neg (by omega),if_pos (by omega),if_neg q2,dM,d2]
theorem EW (p w X b Y:ℝ)(a:0<=p)(d:p<=w*X+b)(c:b^2=Y):
 p^2<=2*w^2*X^2+2*Y:=by
 have e:=aI a d 2
 rw[<-c]
 nlinarith[aB (w*X-b)]
theorem EV (Q p1 p2 p3 y S1 S1' S0 S B X w K:ℝ)(a:0<=Q)(b:Q<=p1+p2+p3)
 (hm:p1^2<=y*S1) (c:y*S1<=y*S1') (g:p2^2<=2*S0) (d:S0<=S)
 (e:p3^2<=2*w^2*X^2+2*(S+3*w^2*X^2+108*B^2*w^2+K)) :
 Q^2<=3*y*S1'+12*S+(24*X^2+648*B^2)*w^2+6*K:=by
 have f:=aI a b 2
 have a4:(p1+p2+p3)^2<=3*p1^2+3*p2^2+3*p3^2:=by
  nlinarith[aB (p1-p2),aB (p1-p3),aB (p2-p3)]
 linarith
theorem BE (h:bQ A sg Psi)(S:Finset ℕ)(F:ℕ->Vec)(g:ℕ):
 Psi (∑j∈S,F j) g<=∑j∈S,Psi (F j) g:=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  have e:(0:ℂ)•(0:Vec)=0:=cQ _
  have this:Psi (0:Vec) g=‖(0:ℂ)‖*Psi (0:Vec) g:=
   (cD (λF=>Psi F g) e.symm).trans (oE h 0 0 g)
  rw[iE,zero_mul]at this
  rw[lX,lX,this]
 | insert a S b ih=>
  rw[bF b,bF b]
  exact (sR h _ _ g).trans (by linarith)
theorem vC (h:bQ A sg Psi)(S:Finset ℕ)(F:ℕ->Vec)(g m:ℕ)(a:S.card<=m):
 Psi (∑j∈S,F j) g^2<=m*∑j∈S,Psi (F j) g^2:=by
 refine (aI (h.nonneg _ _) (BE h S F g) 2).trans ?_
 refine sE.trans ?_
 exact aC (by exact_mod_cast a) (bM λ_ _=>aB _)
set_option maxHeartbeats 1000000 in
theorem Eb (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1) (n' s:ℕ) (l:dd n'<=Rr (s+1)) (X K:ℝ)
 (g:X=Wn Psi (∑j∈range (dd n),V j))
 (k:K=6*ww n^2*(dd n*(3*B+E0)^2+(dd n:ℝ)^2*E1^2)) :
 Psi (∑j∈Ico (s+2) (dd n),V j) (2*n'+1)^2<=2*ww n'^2*X^2 +
  2*(∑j∈range (dd n),Psi (V j) (2*n'+1)^2 +
  3*ww n'^2*X^2+108*B^2*ww n'^2+(if n'=n then K else 0)):=by
 have b:=CK hA hsg h d n' s l
 rw[<-g,<-k]at b
 have i:0<=K:=by
  rw[k]
  exact aD (aD (by norm_num) (aB _)) (bZ
   (aD (b9 _) (aB _)) (aD (aB _) (aB _)))
 have e:0<=∑j∈range (dd n),Psi (V j) (2*n'+1)^2 +
  3*ww n'^2*X^2+108*B^2*ww n'^2+(if n'=n then K else 0):=by
  have q1:0<=∑j∈range (dd n),Psi (V j) (2*n'+1)^2:=
   bM λ_ _=>aB _
  have q2:0<=if n'=n then K else 0:=by split_ifs;exact i;exact le_rfl
  have q3:=aD (aD (by norm_num:(0:ℝ)<=3) (aB (ww n'))) (aB X)
  have q4:=aD (aD (by norm_num:(0:ℝ)<=108) (aB B)) (aB (ww n'))
  linarith
 obtain⟨Y,o⟩:∃Y,Y=∑j∈range (dd n),Psi (V j) (2*n'+1)^2 +
  3*ww n'^2*X^2+108*B^2*ww n'^2+(if n'=n then K else 0):=⟨_,rfl⟩
 rw[<-o]at b e ⊢
 have f:=h.upper (∑j∈Ico (s+2) (dd n),V j) n' (√Y)
  (λN G' a p=>b8 (b N G' a p)) (aQ _)
 have m:l2 (∑j∈Ico (s+2) (dd n),V j)<=X:=by
  rw[g]
  refine ((eC h).l2le _).trans ?_
  rw[wF d s]
  exact t8 h _ _ _
 have q:Psi (∑j∈Ico (s+2) (dd n),V j) (2*n'+1)<=ww n'*X+√Y:=
  f.trans (by have:=aA m (xM n');linarith)
 exact EW _ _ _ _ _ (h.nonneg _ _) q (a9 e)
set_option maxHeartbeats 1000000 in
theorem FT (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1) (n':ℕ) (X K:ℝ)
 (r:X=Wn Psi (∑j∈range (dd n),V j))
 (u:K=6*ww n^2*(dd n*(3*B+E0)^2+(dd n:ℝ)^2*E1^2)) :
 Psi (∑j∈range (dd n),V j) (2*n'+1)^2 <=
  3*dd n*∑j∈range (dd n),(if Rr (j+1)<dd n' then Psi (V j) (2*n'+1)^2 else 0) +
  12*∑j∈range (dd n),Psi (V j) (2*n'+1)^2 +
  (24*X^2+648*B^2)*ww n'^2+6*(if n'=n then K else 0):=by
 classical
 have a:∃s,dd n'<=Rr (s+1):=⟨dd n',(kU _).trans (d.mono.le_apply)⟩
 set s:=Nat.find a with m
 have o:dd n'<=Rr (s+1):=oC a
 have i:∀j,j<s->Rr (j+1)<dd n':=λj p=>not_le.mp (pQ a p)
 have b:=Eb hA hsg h d n' s o X K r u
 have e:∑j∈range (dd n),V j =
  ∑j∈(range (dd n)).filter (λj=>j<s),V j +
  ∑j∈(range (dd n)).filter (λj=>j=s\/j=s+1),V j +
  ∑j∈Ico (s+2) (dd n),V j:=CH V (dd n) s
 have hm:=vC h ((range (dd n)).filter (λj=>j<s)) V (2*n'+1) (dd n)
  ((vM _ _).trans (eF _).le)
 have g:∑j∈(range (dd n)).filter (λj=>j<s),Psi (V j) (2*n'+1)^2 <=
  ∑j∈range (dd n),(if Rr (j+1)<dd n' then Psi (V j) (2*n'+1)^2 else 0):=by
  rw[e8]
  refine aK λj _=>?_
  by_cases q:j<s
  ·rw[if_pos q,if_pos (i j q)]
  ·rw[if_neg q]
   split_ifs
   ·exact aB _
   ·exact le_rfl
 have l:=vC h ((range (dd n)).filter (λj=>j=s\/j=s+1)) V (2*n'+1) 2
  (by
   refine (jW (t:={s,s+1}) λx hx=>?_).trans Finset.card_le_two
   rw[cF]at hx
   simpa using hx.2)
 have k:∑j∈(range (dd n)).filter (λj=>j=s\/j=s+1),Psi (V j) (2*n'+1)^2 <=
  ∑j∈range (dd n),Psi (V j) (2*n'+1)^2:=
  aZ (pT _ _) λ_ _ _=>aB _
 have f:=aA g (b9 (dd n):(0:ℝ)<=dd n)
 have a1:=sR h (∑j∈(range (dd n)).filter (λj=>j<s),V j +
  ∑j∈(range (dd n)).filter (λj=>j=s\/j=s+1),V j)
  (∑j∈Ico (s+2) (dd n),V j) (2*n'+1)
 have a2:=sR h (∑j∈(range (dd n)).filter (λj=>j<s),V j)
  (∑j∈(range (dd n)).filter (λj=>j=s\/j=s+1),V j) (2*n'+1)
 rw[<-e]at a1
 simp only[Nat.cast_ofNat]at l
 exact EV _ _ _ _ _ _ _ _ _ B X (ww n') _ (h.nonneg _ _) (a1.trans (bC a2 le_rfl))
  hm f l k b
theorem Ee (h:bQ A sg Psi)(d:jM A sg Psi n G V Rr P c D B E0 E1)(T:Finset ℕ):
 ∑i∈T,Psi (∑j∈range (dd n),V j) (2*i)^2<=dd n*B^2:=by
 classical
 have hB:=d.hB
 have t:∀i,Psi (∑j∈range (dd n),V j) (2*i)^2 <=
  ∑j∈range (dd n),Psi (V j) (2*i)^2:=by
  intro i
  simp_rw [h.even]
  rw[aR]
  by_cases l:∃j∈range (dd n),V j i≠0
  ·obtain⟨j,e,r⟩:=l
   have g:∀x∈range (dd n),x≠j->V x i=0:=by
    intro x hx m
    by_contra o
    have r1:=lR d j (aS.mp e) i r
    have r2:=lR d x (aS.mp hx) i o
    rcases e6 m with k | k
    ·have r3:Rr (x+1)<=Rr j:=d.mono.monotone k
     omega
    ·have r3:Rr (j+1)<=Rr x:=d.mono.monotone k
     omega
   rw[dJ j e g]
   exact fP (f:=λj=>n2 (V j i)^2) (λ_ _=>aB _) e
  ·have g:∀j∈range (dd n),V j i=0:=λj e=>by
    by_contra p;exact l ⟨j,e,p⟩
   rw[bU g]
   have:n2 (0:aT)=0:=by simp[n2]
   rw[this]
   exact (by norm_num:(0:ℝ)^2<=0).trans (bM λ_ _=>aB _)
 calc
  _<=∑i∈T,∑j∈range (dd n),Psi (V j) (2*i)^2:=aK λi _=>t i
  _=∑j∈range (dd n),∑i∈T,Psi (V j) (2*i)^2:=fW
  _<=∑j∈range (dd n),B^2:=by
   refine aK λj e=>?_
   have q:=v5 h (V j) (T.image λi=>2*i)
   rw[tP (λa _ b _ s=>by simpa using s)]at q
   exact q.trans (aI (lC _) (d.W j (aS.mp e)) 2)
  _=_:=by rw[lY,eF,bA]
theorem EX (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1) (T:Finset ℕ) (X K:ℝ)
 (g:X=Wn Psi (∑j∈range (dd n),V j))
 (f:K=6*ww n^2*(dd n*(3*B+E0)^2+(dd n:ℝ)^2*E1^2)) :
 ∑n'∈T,Psi (∑j∈range (dd n),V j) (2*n'+1)^2 <=
  3+12*(dd n*B^2)+(24*X^2+648*B^2)*(1/3000)+6*K:=by
 classical
 have i:(1:ℝ)<=dd n:=by exact_mod_cast bD (by norm_num) (zD n)
 have e:0<=K:=by
  rw[f]
  exact aD (aD (by norm_num) (aB _)) (bZ
   (aD (b9 _) (aB _)) (aD (aB _) (aB _)))
 refine (aK λn' _=>FT hA hsg h d n' X K g f).trans ?_
 rw[aP,aP,aP,<-aV,
  <-aV,<-aV,<-aV]
 have s1:∑n'∈T,∑j∈range (dd n),
  (if Rr (j+1)<dd n' then Psi (V j) (2*n'+1)^2 else 0)<=dd n*(1/(dd n:ℝ))^2:=by
  rw[fW]
  calc
   _<=∑j∈range (dd n),(1/(dd n:ℝ))^2:=by
    refine aK λj a=>?_
    rw[<-e8]
    exact d.tail j (aS.mp a) _ λn' b=>(cF.mp b).2
   _=_:=by rw[lY,eF,bA]
 have s2:∑n'∈T,∑j∈range (dd n),Psi (V j) (2*n'+1)^2<=dd n*B^2:=by
  rw[fW]
  calc
   _<=∑j∈range (dd n),B^2:=by
    refine aK λj a=>(CJ h (V j) T).trans ?_
    exact aI (lC _) (d.W j (aS.mp a)) 2
   _=_:=by rw[lY,eF,bA]
 have s3:=aA (CG T)
  (by linarith[aB X,aB B]:0<=24*X^2+648*B^2)
 have s4:∑n'∈T,(if n'=n then K else 0)<=K:=by
  rw[Finset.sum_ite_eq']
  split_ifs
  ·exact le_rfl
  ·exact e
 have s5:3*(dd n:ℝ)*(dd n*(1/(dd n:ℝ))^2)=3:=by
  have:(dd n:ℝ)≠0:=by linarith
  field_simp
 have s6:=aA s1 (by linarith:(0:ℝ)<=3*dd n)
 rw[s5]at s6
 linarith
theorem Ed (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi)
 (d:jM A sg Psi n G V Rr P c D B E0 E1) :
 Wn Psi (∑j∈range (dd n),V j) <=
  40*(√(dd n)*(B+ww n*E0)+ww n*dd n*E1):=by
 have hB:=d.hB
 have hE0:=d.hE0
 have hE1:=d.hE1
 have H:(1:ℝ)<=dd n:=by exact_mod_cast bD (by norm_num) (zD n)
 have E:=xM n
 have C:=EU n
 have m:=Ee h d
 have q:=λT=>EX hA hsg h d T _ _ rfl rfl
 have t:=Be h (∑j∈range (dd n),V j)
 have e:=cH h (∑j∈range (dd n),V j)
 have p:Summable λi=>Psi (∑j∈range (dd n),V j) (2*i)^2:=
  e.comp_injective (i:=λi:ℕ=>2*i) λa b l=>by simpa using l
 have o:Summable λi=>Psi (∑j∈range (dd n),V j) (2*i+1)^2:=
  e.comp_injective (i:=λi:ℕ=>2*i+1) λa b l=>by simpa using l
 have k:(∑' i,Psi (∑j∈range (dd n),V j) (2*i)^2) +
  ∑' i,Psi (∑j∈range (dd n),V j) (2*i+1)^2 =
  ∑' g,Psi (∑j∈range (dd n),V j) g^2:=
  tsum_even_add_odd (f:=λg=>Psi (∑j∈range (dd n),V j) g^2) p o
 rw[<-k]at t
 have t1:=p.tsum_le_of_sum_le m
 have t2:=o.tsum_le_of_sum_le q
 have I:=lC (Psi:=Psi) (∑j∈range (dd n),V j)
 generalize Wn Psi (∑j∈range (dd n),V j)=X at *
 have F:=aQ (dd n:ℝ)
 have v:=a9 (b9 (dd n):(0:ℝ)<=dd n)
 generalize √(dd n:ℝ)=r at *
 generalize (dd n:ℝ)=y at *
 generalize ww n=w at *
 have z:0<=y:=by linarith
 have hB0:0<=B:=by linarith
 have s:w^2<=1:=by nlinarith
 have x:1<=y*B^2:=by nlinarith
 have u:B^2<=y*B^2:=by nlinarith[aB B]
 have k1:(3*B+E0)^2<=18*B^2+2*E0^2:=by nlinarith[aB (3*B-E0)]
 have k2:w^2*(y*(3*B+E0)^2)<=18*(y*B^2)+2*(y*(w*E0)^2):=by
  have q1:=aA k1 (by positivity:0<=w^2*y)
  have q2:=aC s (by positivity:0<=y*B^2)
  linarith
 have k3:X^2<=1600*(y*B^2+y*(w*E0)^2+(w*y*E1)^2):=by
  have q1:0<=y*(w*E0)^2:=by positivity
  have q2:0<=(w*y*E1)^2:=by positivity
  have q3:w^2*(y^2*E1^2)=(w*y*E1)^2:=by ring
  linarith
 have k4:y*B^2+y*(w*E0)^2+(w*y*E1)^2<=(r*(B+w*E0)+w*y*E1)^2:=by
  rw[<-v]
  have q1:0<=r^2*(B*(w*E0)):=by positivity
  have q2:0<=r*(B+w*E0)*(w*r^2*E1):=by positivity
  linarith
 have k5:0<=r*(B+w*E0)+w*y*E1:=by positivity
 refine aU ?_ (by linarith) |>.2
 rw[bK]
 linarith
end
theorem BI (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) :
 ∃C:ℝ,0<C/\∀(n:ℕ) (G:ℕ->Grp) (V:ℕ->Vec) (Rr:ℕ->ℕ) (P:ℕ->ℝ) (c D:ℕ->ℕ->ℝ)
  (B E0 E1:ℝ),1<=B->0<=E0->0<=E1 ->
  IsChain sg n G->(∀j<dd n,Adm A Psi (G j))->StrictMono Rr->dd n<=Rr 0 ->
  (∀j<dd n,cut (Rr j) (Rr (j+1)) (V j)=V j) ->
  (∀j<dd n,∀i∈eV (G j),Rr j<=i/\i<Rr (j+1)) ->
  Rr 0<=lab (G 0)->(∀j,j+1<dd n->Rr j<=lab (G (j+1))) ->
  (∀j<dd n,Wn Psi (V j)<=B) ->
  (∀j<dd n,c j∈A (lab (G j))) ->
  (∀g,0<=P g)->(∀j g,0<=D j g)->(∀j,Summable (λg=>D j g^2)) ->
  (∀j<dd n,∑' g,D j g^2<=(1/2^(lab (G j)))^2) ->
  (∀j<dd n,∀g,Psi (V j) g<=B*c j g+P g+D j g) ->
  (∀k,Rr 0<=k->∀c'∈A k,∀b,∑g∈range b,c' g*P g<=1/2^(dd n)) ->
  (∀s k,Rr (s+1)<=k->∀c'∈A k,∀b,∑g∈range b,c' g*P g<=1/2^(Rr s)) ->
  (∀j<dd n,∀T:Finset ℕ,(∀n'∈T,Rr (j+1)<dd n') ->
   ∑n'∈T,Psi (V j) (2*n'+1)^2<=(1/(dd n:ℝ))^2) ->
  (∀s e,s<=e->e<=dd n ->
   n1 (∑j∈Ico s e,pair (bE (G j)) (V j))<=E0+(e-s:ℕ)*E1) ->
  Wn Psi (∑j∈range (dd n),V j) <=
   C*(√(dd n)*(B+ww n*E0)+ww n*dd n*E1):=by
 refine⟨40,by norm_num,?_⟩
 intro n G V Rr P c D B E0 E1 hB hE0 hE1 p o l a f _ _ m w hc r v t u x _ q
  d y
 exact Ed hA hsg h ⟨hB,hE0,hE1,p,o,l,a,f,m,w,hc,r,v,t,
  u,x,q,d,y⟩
structure zG (A:ℕ->Set (ℕ->ℝ)) (Psi:Vec->ℕ->ℝ) (m:ℕ->ℕ) (R:aT) (e1 eta Mn:ℝ)
  (X r:Fin 2->ℕ->(ℕ →₀ ℂ)) (FF RR:Fin 2->ℕ->bL) (ps om:Fin 2->ℕ->Vec)
  (Y:Fin 2->ℕ->(ℕ →₀ ℂ)) (al:Fin 2->ℕ->(ℕ →₀ ℝ)) (f:Fin 2->ℕ->ℕ->Vec):Prop where
 hm:StrictMono m
 he1:0<e1
 heta:0<eta
 heta1:eta<=1
 hMn:1<=Mn
 projF:∀k i,proj (FF k i)=X k i
 projR:∀k i,proj (RR k i)=r k i
 suppF:∀k i q,FF k i q≠0->m i<=q/\q< m (i+1)
 suppR:∀k i q,RR k i q≠0->m i<=q/\q< m (i+1)
 WF:∀k i,Wn Psi (bd (1/2) (FF k i))<=3
 HF:∀k i,l2 (bd 2 (FF k i))<=3
 WR:∀k i,Wn Psi (bd (1/2) (RR k i))<=e1
 HR:∀k i,l2 (bd 2 (RR k i))<=e1
 psS:∀k i,cut (m i) (m (i+1)) (ps k i)=ps k i
 omS:∀k i,cut (m i) (m (i+1)) (om k i)=om k i
 YS:∀k i,d0 (m i) (m (i+1)) (Y k i)=Y k i
 om3:∀k i,l2 (om k i)<=3
 YX:∀k i,∑q∈(X k i).support,Y k i q*X k i q=1
 rep:∀k i (F':bL),‖ip (ps k i) (bd (1/2) F')+ip (om k i) (bd 2 F') -
   ∑q∈(Y k i).support,Y k i q*proj F' q‖ <=
    eta/2^(i+2)*(Wn Psi (bd (1/2) F')+l2 (bd 2 F'))
 uni:∀k i,n1 (pair (ps k i) (bd (1/2) (FF k i))-R)<=eta
 ps3:∀k i F,n1 (pair (ps k i) F)<=3*Wn Psi F
 flat:∀k i F,n1 (pair (ps k i-((3*Mn:ℝ):ℂ)•bP (al k i) (f k i)) F)<=3*eta*Wn Psi F
 al0:∀k i g,0<=al k i g
 al1:∀k i,∑g∈(al k i).support,al k i g^2<=1
 al2:∀k g,Tendsto (λi=>al k i g) atTop (nhds 0)
 fD:∀k i g,Dom Psi g (f k i g)/\cut (m i) (m (i+1)) (f k i g)=f k i g
lemma tD (a:aT):Integrable (λt=>‖a t‖) (haarAddCircle (T:=(1:ℝ))):=
 a.continuous.norm.integrable_of_hasCompactSupport (aW _)
lemma Bz (a b:aT):n1 (a+b)<=n1 a+n1 b:=by
 unfold n1
 rw[<-integral_add (tD a) (tD b)]
 exact integral_mono (tD (a+b)) ((tD a).add (tD b)) λt=>bR _ _
lemma By {ι:Type}(s:Finset ι)(f:ι->aT):n1 (∑j∈s,f j)<=∑j∈s,n1 (f j):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[n1]
 | insert a s b ih=>
  rw[bF b,bF b]
  exact (Bz _ _).trans (by linarith)
lemma xB (c:ℂ)(a:aT):n1 (c•a)=‖c‖*n1 a:=by
 unfold n1
 rw[<-integral_const_mul]
 simp
lemma pK (f F:Vec)(T:Finset ℕ)(b:f.support⊆T):pair f F=∑i∈T,f i*F i:=by
 unfold pair
 refine bV b λi _ a=>?_
 rw[aL.1 a,zero_mul]
lemma xA (f g F:Vec):pair (f+g) F=pair f F+pair g F:=by
 classical
 rw[pK (f+g) F (f.support∪g.support) gW,
  pK f F _ cZ,pK g F _ (dQ (s₁:=f.support)),
  <-aP]
 exact aE rfl λi _=>by rw[bJ,oX]
lemma w9 {ι:Type}(s:Finset ι)(f:ι->Vec)(F:Vec):
 pair (∑j∈s,f j) F=∑j∈s,pair (f j) F:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[pair]
 | insert a s b ih=>rw[bF b,bF b,xA,ih]
lemma qC (c:ℂ)(f F:Vec):pair (c•f) F=c•pair f F:=by
 rw[pK (c•f) F f.support eU]
 unfold pair
 rw[fF]
 exact aE rfl λi _=>by rw[aJ,jI]
lemma Ap (c:ℂ)(F G:Vec):c•(F+G)=c•F+c•G:=sW c F G
lemma zQ (F:Vec):(0:ℂ)•F=0:=oO ℂ F
lemma Ao (c:ℂ)(F G:Vec):c•(F-G)=c•F-c•G:=jO c F G
lemma qM (c d:ℂ)(F:Vec):c•d•F=(c*d)•F:=e7 c d F
lemma Ar (F:Vec):(1:ℂ)•F=F:=eQ ℂ F
lemma An (c:ℂ)(s:Finset ℕ)(F:ℕ->Vec):c•∑g∈s,F g=∑g∈s,c•F g:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact cQ c
 | insert a s b ih=>rw[bF b,bF b,Ap,ih]
lemma vA (c:ℝ)(al:ℕ →₀ ℝ)(f:ℕ->Vec):
 bP (c•al) f=((c:ℝ):ℂ)•bP al f:=by
 unfold bP
 rw[An,bV (eU (b:=c) (g:=al))]
 ·refine aE rfl λg _=>?_
  rw[aJ,qM,aO,cJ]
 ·intro g _ a
  rw[aL.1 a,fX,zQ]
lemma w8 (c:ℝ)(al:ℕ →₀ ℝ):
 ∑g∈(c•al).support,(c•al) g^2=c^2*∑g∈al.support,al g^2:=by
 rw[aV,bV (eU (b:=c) (g:=al))]
 ·refine aE rfl λg _=>?_
  rw[aJ,aO,bK]
 ·intro g _ a
  rw[aL.1 a]
  simp
lemma tE (a b:ℕ)(f:Vec):cut a b f=f↔∀i,f i≠0->a<=i/\i<b:=
 d5 _ _
lemma Aq (a b:ℕ)(f:ℕ →₀ ℂ):d0 a b f=f↔∀i,f i≠0->a<=i/\i<b:=
 d5 _ _
lemma l4 {a b a' b':ℕ}(g:a'<=a)(e:b<=b'){f:Vec}(c:cut a b f=f):
 cut a' b' f=f:=by
 rw[tE]at c ⊢
 exact λi d=>⟨g.trans (c i d).1,(c i d).2.trans_le e⟩
lemma zR {a b a' b':ℕ}(g:a'<=a)(e:b<=b'){f:ℕ →₀ ℂ}(c:d0 a b f=f):
 d0 a' b' f=f:=by
 rw[Aq]at c ⊢
 exact λi d=>⟨g.trans (c i d).1,(c i d).2.trans_le e⟩
lemma As (a b:ℕ)(al:ℕ →₀ ℝ)(f:ℕ->Vec)(e:∀g,cut a b (f g)=f g):
 cut a b (bP al f)=bP al f:=by
 rw[tE]
 intro i d
 by_contra c
 apply d
 unfold bP
 rw[aR]
 refine bU λg _=>?_
 have j:f g i=0:=by
  by_contra h
  exact c ((tE a b _).1 (e g) i h)
 rw[aJ,j,cQ]
lemma zC (h:bQ A sg Psi)
 (al:ℕ →₀ ℝ) (f:ℕ->Vec) (a:∀g,0<=al g) (d:∀g,Dom Psi g (f g)) (c:ℝ) (hc:0<=c)
 (b:∑g∈al.support,al g^2<=c^2) (F:Vec) :
 n1 (pair (bP al f) F)<=c*Wn Psi F:=by
 have e:n1 (pair (bP al f) F)<=∑g∈al.support,al g*Psi F g:=by
  unfold bP
  rw[w9]
  refine (By _ _).trans (aK λg _=>?_)
  rw[qC,xB,aF,aG (a g)]
  exact aA (d g F) (a g)
 refine e.trans ((bB _ _ _).trans ?_)
 refine cB ?_ ?_ (aQ _) hc
 ·exact b7.2 ⟨hc,b⟩
 ·exact dO ((cH h F).sum_le_tsum _ λ_ _=>aB _)
lemma qN (a b:ℕ)(F:Vec)(i:ℕ):cut a b F i=if a<=i/\i<b then F i else 0:=by
 unfold cut;rw[cY]
lemma u9 (F:Vec):0<=l2 F:=aQ _
lemma BA (a b:ℕ)(F:Vec):l2 (cut a b F)<=l2 F:=by
 unfold l2
 refine dO ?_
 have d:(cut a b F).support⊆F.support:=by
  unfold cut
  rw[Finsupp.support_filter]
  exact pT _ _
 refine bD (aK λi c=>?_)
  (aZ d λ_ _ _=>aB _)
 rw[aM,qN]at c
 rw[qN]
 split_ifs at c ⊢ with e
 ·exact le_rfl
 ·exact absurd rfl c
lemma wC {W:Vec->ℝ}(a:IsW W)(F:Vec):0<=W F:=(u9 F).trans (a.l2le F)
lemma CD {W:Vec->ℝ}(c:IsW W)(a b:ℕ)(f:a<=b)(F:Vec):W (cut a b F)<=W F:=by
 have d:=c.cut2 F (λk=>if k=0 then a else b) 1 (by
  intro x y e
  dsimp only
  split_ifs<;>omega)
 simp only[pR,sU,dM,uG,if_false]at d
 exact (sq_le_sq₀ (wC c _) (wC c _)).1 d
def rG (a b:ℕ) (F:bL):bL:=F.filter (λi=>a<=i/\i<b)
lemma pL (a b:ℕ)(F:bL)(i:ℕ):
 rG a b F i=if a<=i/\i<b then F i else 0:=by
 unfold rG;rw[cY]
lemma xC (r:ℝ)(a b:ℕ)(F:bL):bd r (rG a b F)=cut a b (bd r F):=by
 ext1 i
 rw[qN]
 unfold bd
 rw[aN,aN,pL]
 split_ifs
 ·rfl
 ·simp[bdr]
lemma zT (a b:ℕ)(F:bL):proj (rG a b F)=d0 a b (proj F):=by
 ext i
 unfold d0 proj
 rw[cY,aN,aN,pL]
 split_ifs
 ·rfl
 ·simp[ev1]
lemma zS (x:ℕ →₀ ℂ):∃F:bL,proj F=x:=by
 refine⟨x.mapRange (λc=>single (0:ℤ) c) (Finsupp.single_zero 0),?_⟩
 ext i
 unfold proj
 rw[aN,aN]
 unfold ev1
 by_cases h:x i=0
 ·simp[h]
 ·rw[Finsupp.support_single _ h]
  simp
lemma Dw {W:Vec->ℝ}(l:IsW W)(a b:ℕ)(i:a<=b)(x:ℕ →₀ ℂ)(hx:d0 a b x=x)
 (e e1:ℝ) (he:e<e1) (d:0<e1) (f:eN W x<=e) :
 ∃F:bL,proj F=x/\(∀q,F q≠0->a<=q/\q<b)/\W (bd (1/2) F)<=e1/\l2 (bd 2 F)<=e1:=by
 have g:{s:ℝ | ∃F:bL,proj F=x/\s=W (bd (1/2) F)^2+l2 (bd 2 F)^2}.Nonempty:=by
  obtain⟨F,c⟩:=zS x
  exact⟨_,F,c,rfl⟩
 have h:sInf {s:ℝ | ∃F:bL,proj F=x/\s=W (bd (1/2) F)^2+l2 (bd 2 F)^2}<e1^2:=
  (Real.sqrt_lt' d).1 (f.trans_lt he)
 obtain⟨_,⟨F,c,rfl⟩,m⟩:=vJ g h
 refine⟨rG a b F,by rw[zT,c,hx],?_,?_,?_⟩
 ·intro q j
  by_contra k
  exact j (by rw[pL,if_neg k])
 ·rw[xC]
  refine (CD l a b i _).trans (aU ?_ d.le).2
  nlinarith[aB (l2 (bd 2 F))]
 ·rw[xC]
  refine (BA a b _).trans (aU ?_ d.le).2
  nlinarith[aB (W (bd (1/2) F))]
lemma CC (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) (m:ℕ->ℕ) (hm:StrictMono m)
 (al:Fin 2->ℕ->(ℕ →₀ ℝ)) (f:Fin 2->ℕ->ℕ->Vec) (e:∀k i g,0<=al k i g)
 (d:∀k i,∑g∈(al k i).support,al k i g^2<=1)
 (n:∀k i g,Dom Psi g (f k i g)/\cut (m i) (m (i+1)) (f k i g)=f k i g) (eta:ℝ) (heta:0<eta) :
 ∃(ph:ℕ->ℕ) (M:ℝ) (al':Fin 2->ℕ->(ℕ →₀ ℝ)) (f':Fin 2->ℕ->ℕ->Vec),StrictMono ph/\1<=M /\
  (∀k i g,0<=al' k i g)/\(∀k i,∑g∈(al' k i).support,al' k i g^2<=M^2) /\
  (∀k g,Tendsto (λi=>al' k i g) atTop (nhds 0)) /\
  (∀k i g,Dom Psi g (f' k i g)/\cut (m (ph i)) (m (ph (i+1))) (f' k i g)=f' k i g) /\
  ∀k i F,n1 (pair (bP (al k (ph i)) (f k (ph i))-bP (al' k i) (f' k i)) F)<=eta*Wn Psi F:=by
 obtain⟨p1,M1,a1,f1,b,w,ha1,s,q,l,u⟩:=
  x7 hA hsg h m hm (al 0) (f 0) (e 0) (d 0) (n 0) eta heta
 have a:∀{p:ℕ->ℕ},StrictMono p->∀i,p i+1<=p (i+1):=λx i=>x (jV i)
 obtain⟨p2,M2,a2,f2,c,y,v,r,o,j,t⟩:=
  x7 hA hsg h (λi=>m (p1 i)) (hm.comp b) (λi=>al 1 (p1 i)) (λi=>f 1 (p1 i))
   (λi=>e 1 (p1 i)) (λi=>d 1 (p1 i))
   (λi g=>⟨(n 1 (p1 i) g).1,l4 le_rfl (hm.monotone (a b i)) (n 1 (p1 i) g).2⟩) eta heta
 refine⟨λi=>p1 (p2 i),max M1 M2,![λi=>a1 (p2 i),a2],![λi=>f1 (p2 i),f2],
  b.comp c,w.trans (jE _ _),?_,?_,?_,?_,?_⟩
 ·refine kJ.2 ⟨λi g=>ha1 (p2 i) g,λi g=>v i g⟩
 ·refine kJ.2 ⟨λi=>(s (p2 i)).trans ?_,λi=>(r i).trans ?_⟩
  ·exact aI (by linarith) (jE _ _) 2
  ·exact aI (by linarith) (eJ _ _) 2
 ·refine kJ.2 ⟨λg=>(q g).comp c.tendsto_atTop,λg=>o g⟩
 ·refine kJ.2 ⟨λi g=>⟨(l (p2 i) g).1,l4 le_rfl
   (hm.monotone ((a b (p2 i)).trans (b.monotone (a c i)))) (l (p2 i) g).2⟩,
   λi g=>⟨(j i g).1,l4 le_rfl
   (hm.monotone (b.monotone (a c i))) (j i g).2⟩⟩
 ·exact kJ.2 ⟨λi F=>u (p2 i) F,λi F=>t i F⟩
theorem FU (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) :
 ∃R:aT,∀(m:ℕ->ℕ) (X r:Fin 2->ℕ->(ℕ →₀ ℂ)) (e e1 eta:ℝ),StrictMono m ->
  (∀k i,d0 (m i) (m (i+1)) (X k i)=X k i)->(∀k i,d0 (m i) (m (i+1)) (r k i)=r k i) ->
  (∀k i,eN (Wn Psi) (X k i)=1)->(∀k i,eN (Wn Psi) (r k i)<=e) ->
  0<=e->e<e1->0<eta->eta<=1 ->
  ∃(ph:ℕ->ℕ) (M0:ℝ),StrictMono ph/\1<=M0/\∀Mn:ℝ,M0<=Mn ->
   ∃FF RR ps om Y al f,zG A Psi (λi=>m (ph i)) R e1 eta Mn
    (λk i=>X k (ph i)) (λk i=>r k (ph i)) FF RR ps om Y al f:=by
 obtain⟨R,W⟩:=Er h
 refine⟨R,?_⟩
 intro m X r e e1 eta hm U S H B D l heta heta1
 have V:IsW (Wn Psi):=eC h
 have he1:0<e1:=D.trans_lt l
 have I:∀F,0<=Wn Psi F:=λF=>aQ _
 choose FF a0 f0 om Y O p Q P ha0 n d v u G E t s using
  λ(k:Fin 2) (i:ℕ)=>W (X k i) (m i) (m (i+1)) (U k i) (H k i) (eta/2^(i+2)) (by positivity)
 choose RR J o L K using
  λ(k:Fin 2) (i:ℕ)=>Dw V (m i) (m (i+1)) (hm.monotone (kU i)) (r k i) (S k i)
   e e1 l he1 (B k i)
 obtain⟨ph,M,al',f',b,N,z,y,x,C,T⟩:=
  CC hA hsg h m hm (λk i=>(1/3:ℝ)•a0 k i) f0
   (λk i g=>by
    rw[aJ,aO]
    exact aD (by norm_num) (ha0 k i g))
   (λk i=>by
    rw[w8]
    linarith[n k i]) d eta heta
 have a:∀i,m (ph i+1)<=m (ph (i+1)):=λi=>hm.monotone (b (jV i))
 have w:∀i,eta/2^(ph i+2)<=eta/2^(i+2):=λi=>
  sN heta.le (by positivity)
   (fU (by norm_num) (Nat.add_le_add_right (b.id_le i) 2))
 refine⟨ph,M,b,N,λMn hMn=>?_⟩
 have h0:0<Mn:=by linarith
 refine⟨λk i=>FF k (ph i),λk i=>RR k (ph i),λk i=>bP (a0 k (ph i)) (f0 k (ph i)),
  λk i=>om k (ph i),λk i=>Y k (ph i),λk i=>(1/Mn:ℝ)•al' k i,f',?_⟩
 exact
 {
  hm:=hm.comp b
  he1:=he1
  heta:=heta
  heta1:=heta1
  hMn:=N.trans hMn
  projF:=λk i=>O k (ph i)
  projR:=λk i=>J k (ph i)
  suppF:=λk i q c=>⟨(p k (ph i) q c).1,(p k (ph i) q c).2.trans_le (a i)⟩
  suppR:=λk i q c=>⟨(o k (ph i) q c).1,(o k (ph i) q c).2.trans_le (a i)⟩
  WF:=λk i=>Q k (ph i)
  HF:=λk i=>P k (ph i)
  WR:=λk i=>L k (ph i)
  HR:=λk i=>K k (ph i)
  psS:=λk i=>As _ _ _ _ λg=>l4 le_rfl (a i) (d k (ph i) g).2
  omS:=λk i=>l4 le_rfl (a i) (u k (ph i))
  YS:=λk i=>zR le_rfl (a i) (G k (ph i))
  om3:=λk i=>v k (ph i)
  YX:=λk i=>E k (ph i)
  rep:=λk i F'=>(t k (ph i) F').trans
   (aC (w i) (bZ (I _) (u9 _)))
  uni:=λk i=>(s k (ph i)).trans
   (div_le_self heta.le (g9 (by norm_num)))
  ps3:=λk i F=>zC h _ _ (ha0 k (ph i)) (λg=>(d k (ph i) g).1) 3 (by norm_num)
   ((n k (ph i)).trans (by norm_num)) F
  flat:=λk i F=>by
   have j:=T k i F
   have Z:bP (a0 k (ph i)) (f0 k (ph i))-((3*Mn:ℝ):ℂ)•bP ((1/Mn:ℝ)•al' k i) (f' k i) =
    ((3:ℝ):ℂ)•(bP ((1/3:ℝ)•a0 k (ph i)) (f0 k (ph i))-bP (al' k i) (f' k i)):=by
    rw[vA,vA,Ao,qM,qM,<-cJ,
     <-cJ,show (3*Mn)*(1/Mn)=3 by field_simp,
     show (3:ℝ)*(1/3)=1 by norm_num,iJ,Ar]
   show n1 (pair (bP (a0 k (ph i)) (f0 k (ph i)) -
    ((3*Mn:ℝ):ℂ)•bP ((1/Mn:ℝ)•al' k i) (f' k i)) F)<=3*eta*Wn Psi F
   rw[Z,qC,xB,aF,aG (by norm_num:(0:ℝ)<=3),
    dI]
   exact aA j (by norm_num)
  al0:=λk i g=>by
   show 0<=((1/Mn:ℝ)•al' k i) g
   rw[aJ,aO]
   exact aD (by positivity) (z k i g)
  al1:=λk i=>by
   show ∑g∈((1/Mn:ℝ)•al' k i).support,((1/Mn:ℝ)•al' k i) g^2<=1
   rw[w8]
   calc
    (1/Mn)^2*∑g∈(al' k i).support,al' k i g^2<=(1/Mn)^2*Mn^2:=
     aA ((y k i).trans (aI (by linarith) hMn 2)) (by positivity)
    _=1:=by field_simp
  al2:=λk g=>by
   have j:=(x k g).const_mul (1/Mn)
   rw[mul_zero]at j
   exact j
  fD:=C }
lemma u8 (a:aT):n1 a<=n2 a:=by
 simpa [n2] using uJ 1 a
lemma zB (a:aT)(h:n1 (a*star a)=0):a=0:=by
 have b:=(Continuous.ae_eq_iff_eq (haarAddCircle (T:=(1:ℝ))) (by fun_prop) continuous_zero).1
  ((integral_eq_zero_iff_of_nonneg (λ_=>aH _) (rC (a*star a))).1 h)
 ext t
 simpa using congrFun b t
lemma Al (c:ℂ)(F G:Vec):c•(F+G)=c•F+c•G:=sW c F G
lemma nF (F:Vec):(0:ℂ)•F=0:=oO ℂ F
lemma u7 (c d:ℂ)(F:Vec):c•d•F=(c*d)•F:=e7 c d F
lemma Am (F:Vec):(1:ℂ)•F=F:=eQ ℂ F
lemma zP (c d:ℂ)(F:Vec):c•d•F=d•c•F:=smul_comm c d F
section M11bsec
variable (F G:Vec)(c:ℂ)(s:Finset ℕ)(f g:ℕ->Vec)
lemma rF (i:ℕ)(t:Cir):(F-G) i t=F i t-G i t:=rfl
lemma w7 (i:ℕ)(t:Cir):(F+G) i t=F i t+G i t:=rfl
lemma pJ (i:ℕ)(t:Cir):(c•F) i t=c*F i t:=rfl
lemma l0: c•∑g∈s,f g=∑g∈s,c•f g:=by
 classical
 induction s using Finset.induction_on with
 | empty=>exact cQ c
 | insert a s b ih=>rw[bF b,bF b,Al,ih]
lemma tC: ∑i∈s,f i-∑i∈s,g i=∑i∈s,(f i-g i):=by
 have a:∑i∈s,f i=∑i∈s,(f i-g i)+∑i∈s,g i:=by
  rw[<-aP]
  exact aE rfl λi _=>(gX (f i) (g i)).symm
 rw[a]
 exact add_sub_cancel_right (∑i∈s,(f i-g i)) (∑i∈s,g i)
lemma mE {r:ℝ}(a:0<=r):n1 (pair ((r:ℂ)•F) G)=r*n1 (pair F G):=by
 rw[dD,eB,aF,aG a]
lemma mZ (a b:ℕ):cut a b F=F↔∀i,F i≠0->a<=i/\i<b:=by
 constructor
 ·intro d i c
  by_contra e
  rw[<-d,a8,if_neg e]at c
  exact c rfl
 ·intro d
  ext1 i
  rw[a8]
  split_ifs with c
  ·rfl
  ·by_contra e
   exact c (d i (o1 e))
end M11bsec
section M11bsec
variable {A:ℕ->Set (ℕ->ℝ)}{sg:ℕ×List Grp->ℕ}{Psi:Vec->ℕ->ℝ}
lemma Bx (h:bQ A sg Psi)(F:Vec)(g:ℕ):Psi F g<=Wn Psi F:=
 b8 ((cH h F).le_tsum g λ_ _=>aB _)
lemma D6 (h:bQ A sg Psi)(g:ℕ)(f:Vec)(d:Dom Psi g f):
 ∃κ:ℝ,0<κ/\∀i,f i≠0->∀F,κ*n1 (F i)<=Psi F g:=by
 obtain⟨n,rfl | rfl⟩:=g.even_or_odd'
 ·refine⟨1,sS,λi c F=>?_⟩
  obtain rfl:i=n:=by
   by_contra b
   refine c (zB _ (dY ?_ (cW _)))
   have e:=d (single i (star (f i)))
   rwa [jK,h.even,nO (o1 b),dX]at e
  rw[h.even,bS]
  exact u8 _
 ·have a:0<ww n:=by unfold ww;positivity
  exact⟨_,a,λi _ F=>(aA ((u8 _).trans (kO F i)) a.le).trans
   (rB h F n)⟩
lemma Du (h:bQ A sg Psi)(g:ℕ)(f:Vec)(e:Dom Psi g f)(a b:ℕ)(hc:cut a b f=f)
 (δ:ℝ) (z:0<δ):∃q:ℕ →₀ ℕ,(∀i∈q.support,a<=i/\i<b)/\Dom Psi g (rv q) /\
  ∀F,n1 (pair (f-rv q) F)<=δ*Psi F g:=by
 obtain⟨κ,y,o⟩:=D6 h g f e
 obtain⟨s,n,x,w⟩:∃s:ℝ,0<s/\s<=1/\2*s<=δ:=
  ⟨min 1 (δ/2),by positivity,dE _ _,by linarith[cU (1:ℝ) (δ/2)]⟩
 set K:ℝ:=f.support.card+1 with B
 have k:0<K:=by positivity
 choose d p using λi=>(TopologicalSpace.denseRange_denseSeq aT).exists_dist_lt
  (((1-s:ℝ):ℂ)•f i) (show 0<κ*s/K by positivity)
 let q:ℕ →₀ ℕ:=Finsupp.indicator f.support λi _=>d i+1
 have j i (c:f i=0):q i=0:=Finsupp.indicator_of_notMem (by simpa using c) λi _=>d i+1
 let E:Vec:=((1-s:ℝ):ℂ)•f-rv q
 have l F:n1 (pair E F)<=s*Psi F g:=by
  rw[lP E F f.support λi c=>aM.2 λm=>aM.1 c (by
   ext t
   simp only[E,rF,pJ,m]
   change _*0-rz (q i) t=0
   rw[j i m]
   simp[rz])]
  refine (d9 _ _).trans ((dW _ _ (s/K*Psi F g) λi c=>?_).trans ?_)
  ·have r:E i=((1-s:ℝ):ℂ)•f i-TopologicalSpace.denseSeq aT (d i):=by
    change _-rz (q i)=_
    rw[show q i=d i+1 from Finsupp.indicator_of_mem c λi _=>d i+1]
    rfl
   rw[r]
   refine (z4 _ (F i) (κ*s/K) λt=>(gL _ t).trans ?_).trans ?_
   ·rw[<-bX]
    exact (p i).le
   ·have v:=aA (o i (aM.1 c) F) (show 0<=s/K by positivity)
    exact (e9 (by ring)).trans v
  ·rw[bA,<-dI]
   refine aC ?_ (h.nonneg _ _)
   rw[lA,dF k]
   nlinarith
 refine⟨q,λi c=>(mZ f a b).1 hc i λu=>aM.1 c (j i u),
  λF=>?_,λF=>?_⟩
 ·rw[show rv q=((1-s:ℝ):ℂ)•f+(-1:ℂ)•E by
   ext i t
   simp only[E,rF,w7,pJ]
   ring,dA]
  refine (fV _ _).trans ?_
  rw[mE _ _ (by linarith),dD,eB,iU,norm_one]
  linarith[aA (e F) (j9.2 x),l F]
 ·rw[show f-rv q=(s:ℂ)•f+E by
   ext i t
   simp only[E,rF,w7,pJ]
   push_cast
   ring,dA]
  refine (fV _ _).trans ?_
  rw[mE _ _ n.le]
  linarith[aA (e F) n.le,l F,aC w (h.nonneg F g)]
theorem Bk (hA:g6 A)
 (h:bQ A sg Psi) (k a b:ℕ) (c:ℕ->ℝ) (hc:c∈A k) (be:ℕ →₀ ℝ) (f:ℕ->Vec)
 (o:∀g,0<=be g) (y:∀g,be g<=c g) (n:∀g,Dom Psi g (f g)/\cut a b (f g)=f g)
 (th:ℝ) (H:0<th) :
 ∃G:Grp,lab G=k/\Adm A Psi G/\(∀i∈eV G,a<=i/\i<b) /\
  ∀F,n1 (pair (bP be f-bE G) F)<=th*Wn Psi F:=by
 obtain⟨b0,w,s,v,u⟩:=hA.basic k c hc
 set K:ℝ:=be.support.card+1 with J
 have I:0<K:=by positivity
 set δ:=th/(2*K) with C
 have p:0<δ:=by positivity
 choose q q1 q2 q3 using λg=>Du h g (f g) (n g).1 a b (n g).2 δ p
 have B g:∃r:ℚ,0<=(r:ℝ)/\(r:ℝ)<=be g/\be g-δ<=r:=by
  obtain⟨x,E,D⟩:=exists_rat_btwn (show be g-δ<be g by linarith)
  refine⟨max x 0,?_,?_,?_⟩<;>push_cast
  exacts [eJ _ _,max_le D.le (o g),E.le.trans (jE _ _)]
 choose r r0 r1 r2 using B
 have r3 g:(r g:ℝ)<=c g:=(r1 g).trans (y g)
 let co':ℕ →₀ ℚ:=Finsupp.onFinset be.support r λg d=>aM.2 λl=>
  d (by exact_mod_cast dY (l ▸ r1 g) (r0 g))
 let G:Grp:=(k,co',Finsupp.indicator be.support λg _=>q g)
 have m:co'.support⊆be.support:=jY
 have hG g (d:g∈be.support):G.2.2 g=q g:=Finsupp.indicator_of_mem d λg _=>q g
 refine⟨G,rfl,⟨?_,⟨c,hc,λg=>?_⟩,λg d=>?_⟩,λi j=>?_,λF=>?_⟩
 ·refine (aK λg _=>aI (r0 g) (r3 g) 2).trans
   ((aZ (λg d=>aS.2 (s g λl=>
    aM.1 d ?_)) λ_ _ _=>aB _).trans v.le)
  change r g=0
  exact_mod_cast dY (l ▸ r3 g) (r0 g)
 ·change |(r g:ℝ)|<=_
  rw[mB (r0 g)]
  linarith[r3 g,w g]
 ·change Dom Psi g (rv (G.2.2 g))
  rw[hG g (m d)]
  exact q2 g
 ·obtain⟨g,d,j⟩:=gA.1 j
  rw[hG g (m d)]at j
  exact q1 g i j
 ·have e:bE G=∑g∈be.support,((r g:ℝ):ℂ)•rv (q g):=by
   refine (bV m λg _ d=>?_).trans (aE rfl λg d=>?_)
   ·change ((r g:ℝ):ℂ)•_=_
    rw[show r g=0 from aL.1 d,Rat.cast_zero,fX,nF]
   ·change _•rv (G.2.2 g)=_
    rw[hG g d]
    rfl
  rw[e,bP,tC,cI]
  refine (d9 _ _).trans ((dW _ _ (2*δ*Wn Psi F) λg _=>?_).trans ?_)
  ·rw[show (be g:ℂ)•f g-((r g:ℝ):ℂ)•rv (q g) =
    ((be g-r g:ℝ):ℂ)•f g+((r g:ℝ):ℂ)•(f g-rv (q g)) by
    ext i t
    simp only[rF,w7,pJ]
    push_cast
    ring,dA]
   refine (fV _ _).trans ?_
   rw[mE _ _ (by linarith[r1 g]),mE _ _ (r0 g)]
   have z:=Bx h F g
   have k3:(r g:ℝ)<=1:=(r3 g).trans ((u g).trans (by
    rw[eE (by positivity)]
    exact g9 (by norm_num)))
   linarith[cB (show be g-r g<=δ by linarith[r2 g]) (((n g).1 F).trans z) (cW _) p.le,
    cB k3 ((q3 g F).trans (aA z p.le)) (cW _) cK]
  ·rw[bA,<-dI]
   refine aC ?_ (dU _)
   have:2*δ*K=th:=by rw[C];field_simp
   nlinarith
lemma x5 (hA:g6 A)(P:ℕ->ℝ)(a:∀g,0<=P g)(n:Summable λg=>P g^2)
 (δ:ℝ) (r:0<δ):∃K:ℕ,∀k,K<=k->∀c∈A k,∀b,∑g∈range b,c g*P g<=δ:=by
 classical
 obtain⟨s,l⟩:=lI.1 n ((δ/2)^2) (by positivity)
 set M:ℝ:=∑g∈s,P g
 have t:0<=M:=bM λg _=>a g
 have he:0<δ/(2*(M+1)):=by positivity
 obtain⟨K,o⟩:=nN he (show (1/2:ℝ)<1 by norm_num)
 refine⟨K,λk hk c hc b=>?_⟩
 obtain⟨b0,i,d,h,e⟩:=hA.basic k c hc
 have f g:c g<=δ/(2*(M+1)):=by
  refine (e g).trans (bD ?_ o.le)
  rw[mG,gO]
  exact eH (by positivity) (fU (by norm_num) (by omega))
 have v:∑g∈range b∩s,c g*P g<=δ/2:=by
  calc
   _<=∑g∈s,c g*P g:=aZ Finset.inter_subset_right
    λg _ _=>aD (i g) (a g)
   _<=∑g∈s,δ/(2*(M+1))*P g:=aK λg _=>aC (f g) (a g)
   _=δ/(2*(M+1))*M:=by rw[<-aV]
   _<=δ/(2*(M+1))*(M+1):=aA (by linarith) he.le
   _=δ/2:=by field_simp
 have q:∑g∈range b \ s,c g^2<=1:=((Finset.sum_filter_ne_zero _).symm.le.trans
  (aZ (λg m=>aS.2 (d g λj=>
   (cF.1 m).2 (by simp[j]))) λ_ _ _=>aB _)).trans h.le
 have p:=l (range b \ s) Finset.sdiff_disjoint
 have u:=(bB (range b \ s) c P).trans (cB (tM.2 q)
  (b7.2 ⟨by positivity,(iC _).trans p.le⟩) (aQ _) cK)
 rw[<-Finset.sum_inter_add_sum_sdiff (range b) s]
 linarith
lemma Ad (h:bQ A sg Psi)(V:Vec)(δ:ℝ)(a:0<δ):
 ∃N:ℕ,∀T:Finset ℕ,(∀n∈T,N<dd n)->∑n∈T,Psi V (2*n+1)^2<=δ:=by
 classical
 obtain⟨s,e⟩:=lI.1 (cH h V) δ a
 refine⟨dd (s.sup id),λT k=>?_⟩
 have d:=e (T.image λn=>2*n+1) (by
  rw[fQ]
  intro g j c
  obtain⟨n,i,rfl⟩:=Finset.mem_image.1 j
  have m:2*n+1<=s.sup id:=j8 (f:=id) c
  have l:=(Nat.pow_lt_pow_iff_right (by norm_num:1<2)).1 (k n i)
  omega)
 rw[tP λx _ y _ b=>by simpa using b]at d
 exact (iC _).trans d.le
lemma Dq (hsg:c7 sg)(n K:ℕ)(L:List Grp)(G:Grp):
 ∃G':Grp,lab G'=lab G/\eV G'=eV G/\bE G'=bE G /\
  (Adm A Psi G->Adm A Psi G')/\K<=sg (n,L ++ [G']):=by
 classical
 obtain⟨g1,e⟩:=Infinite.exists_notMem_finset G.2.1.support
 let Gn (N:ℕ):Grp:=(G.1,G.2.1,G.2.2.update g1 (single 0 N))
 have b N g (a:g∈G.2.1.support):(Gn N).2.2 g=G.2.2 g:=by
  simp only[Gn,Finsupp.update_apply,if_neg λi:g=g1=>e (i ▸ a)]
 have f N g (a:g∈G.2.1.support):bv (Gn N) g=bv G g:=cD rv (b N g a)
 obtain⟨N,j⟩:∃N,K<=sg (n,L ++ [Gn N]):=by
  by_contra! d
  refine not_injective_infinite_finite (λN=>(⟨sg (n,L ++ [Gn N]),d N⟩:Fin K)) λx y c=>?_
  have h:=hsg.1 (Fin.mk.inj c)
  simp only[Prod.mk.injEq,true_and,List.append_cancel_left_eq,List.cons.injEq,and_true]at h
  simpa [Gn] using cD (λG:Grp=>G.2.2 g1 0) (show Gn x=Gn y from h)
 exact⟨Gn N,rfl,Finset.biUnion_congr rfl λg a=>by rw[b N g a],
  aE rfl λg a=>by rw[f N g a];rfl,
  λhG=>⟨hG.1,hG.2.1,λg a=>by rw[f N g a];exact hG.2.2 g a⟩,j⟩
lemma iX (a b:ℕ)(u:Vec)(c:ℂ)(d:cut a b u=u):cut a b (c•u)=c•u:=
 Finsupp.filter_smul.trans (cD _ d)
lemma w6 (a b:ℕ)(u v:Vec)(d:cut a b u=u)(c:cut a b v=v):cut a b (u+v)=u+v:=
 Finsupp.filter_add.trans (congrArg₂ _ d c)
lemma w5 (s:Finset ℕ)(a b:ℕ)(u:ℕ->Vec)(c:∀i∈s,cut a b (u i)=u i):
 cut a b (∑i∈s,u i)=∑i∈s,u i:=by
 induction s using Finset.cons_induction with
 | empty=>exact Finsupp.filter_zero _
 | cons x s hx ih=>
  rw[Finset.sum_cons]
  exact w6 _ _ _ _ (c x (by simp)) (ih λi d=>c i (by simp[d]))
lemma Dv (h:bQ A sg Psi)(m:ℕ->ℕ)(hm:StrictMono m)(S:Finset ℕ)(a:ℕ->ℝ)
 (ha0:∀i,0<=a i) (l:∑i∈S,a i^2=1) (u:ℕ->Vec) (η:ℝ) (b:0<=η)
 (d:∀i,cut (m i) (m (i+1)) (u i)=u i) (c:∀i F,n1 (pair (u i) F)<=η*Wn Psi F) (F:Vec) :
 n1 (pair (∑i∈S,(a i:ℂ)•u i) F)<=η*Wn Psi F:=by
 rw[cI]
 refine (d9 _ _).trans ((aK (g:=λi=>η*(a i*Wn Psi (cut (m i) (m (i+1)) F)))
  λi _=>?_).trans ?_)
 ·rw[mE _ _ (ha0 i),show pair (u i) F=pair (u i) (cut (m i) (m (i+1)) F) from
   aE rfl λj e=>by
    rw[a8,if_pos ((mZ _ _ _).1 (d i) j (aM.1 e))]]
  linarith[aA (c i (cut (m i) (m (i+1)) F)) (ha0 i)]
 rw[<-aV]
 refine aA ((bB S a _).trans ?_) b
 rw[l,Real.sqrt_one,bS]
 exact b7.2 ⟨dU _,(aZ (λi k=>aS.2
  (dZ (j8 (f:=id) k))) λ_ _ _=>aB _).trans
  ((eC h).cut2 F m (S.sup id+1) hm.monotone)⟩
lemma Ae (al:ℕ →₀ ℝ)(f:ℕ->Vec){U:Finset ℕ}(h:al.support⊆U):
 bP al f=∑g∈U,(al g:ℂ)•f g:=
 bV h λg _ a=>by
  rw[aL.1 a,fX,nF]
lemma CB (h:bQ A sg Psi)(S:Finset ℕ)(a:ℕ->ℝ)(ha0:∀i,0<=a i)
 (al:ℕ->(ℕ →₀ ℝ)) (q:∀i g,0<=al i g) (f:ℕ->ℕ->Vec) (M M':ℕ)
 (n:∀i∈S,∀g,Dom Psi g (f i g)/\cut M M' (f i g)=f i g)
 (c D:ℕ->ℝ) (j:∀g,0<=c g) (k:∀g,0<=D g) (r:Summable λg=>D g^2)
 (ε:ℝ) (e:0<=ε) (x:∑' g,D g^2<=ε^2) (m:∀g,∑i∈S,a i*al i g<=100*c g+D g) :
 ∃(be:ℕ →₀ ℝ) (fs:ℕ->Vec),(∀g,0<=be g)/\(∀g,be g<=c g) /\
  (∀g,Dom Psi g (fs g)/\cut M M' (fs g)=fs g) /\
  ∀F,n1 (pair (∑i∈S,(a i:ℂ)•bP (al i) (f i)-((100:ℝ):ℂ)•bP be fs) F)<=ε*Wn Psi F:=by
 classical
 let U:=S.biUnion λi=>(al i).support
 set B:ℕ->ℝ:=λg=>∑i∈S,a i*al i g with hB
 have d i g:=aD (ha0 i) (q i g)
 have hB0 g:0<=B g:=bM λi _=>d i g
 let be:ℕ →₀ ℝ:=Finsupp.onFinset U (λg=>min (B g/100) (c g)) (by
  intro g v
  by_contra w
  refine v ?_
  rw[show B g=0 from bU λi b=>by
   rw[aL.1 λh=>w (gA.2 ⟨i,b,h⟩),mul_zero],zero_div]
  exact nV (j g))
 have p g:be g=min (B g/100) (c g):=rfl
 let fs (g:ℕ):Vec:=(((B g)⁻¹:ℝ):ℂ)•∑i∈S,((a i*al i g:ℝ):ℂ)•f i g
 have s g:(B g:ℂ)•fs g=∑i∈S,((a i*al i g:ℝ):ℂ)•f i g:=by
  by_cases l:B g=0
  ·rw[l,fX,nF]
   symm
   apply bU
   intro i b
   rw[(Finset.sum_eq_zero_iff_of_nonneg λi _=>d i g).1 l i b,fX,nF]
  ·simp only[fs]
   rw[u7,<-cJ,iL l,iJ,Am]
 have o g:Dom Psi g (fs g):=by
  intro F
  simp only[fs]
  rw[mE _ _ (iD.2 (hB0 g)),cI]
  refine (aA ((d9 _ _).trans (aK
   (g:=λi=>a i*al i g*Psi F g) λi b=>?_)) (iD.2 (hB0 g))).trans ?_
  ·rw[mE _ _ (d i g)]
   exact aA ((n i b g).1 F) (d i g)
  ·rw[<-f9,<-dI]
   exact bW (h.nonneg F g) vH
 refine⟨be,fs,λg=>le_min (eD (hB0 g) (by norm_num)) (j g),λg=>cU _ _,
  λg=>⟨o g,iX _ _ _ _ (w5 _ _ _ _ λi b=>iX _ _ _ _ (n i b g).2)⟩,
  λF=>?_⟩
 have e1:∑i∈S,(a i:ℂ)•bP (al i) (f i)=∑g∈U,(B g:ℂ)•fs g:=by
  simp only[s]
  rw[fW]
  refine aE rfl λi b=>?_
  rw[Ae _ _ (qS (λi=>(al i).support) b),l0]
  exact aE rfl λg _=>by rw[u7,cJ]
 rw[e1,Ae be fs jY,l0,tC,cI]
 refine (d9 _ _).trans ((aK (g:=λg=>D g*Psi F g) λg _=>?_).trans
  ((bB U D _).trans (cB
   (b7.2 ⟨e,(r.sum_le_tsum U λ_ _=>aB _).trans x⟩)
   (dO ((cH h F).sum_le_tsum U λ_ _=>aB _)) (aQ _) e)))
 have y:0<=B g-100*be g:=by linarith[dE (B g/100) (c g),p g]
 rw[show (B g:ℂ)•fs g-((100:ℝ):ℂ)•(be g:ℂ)•fs g=((B g-100*be g:ℝ):ℂ)•fs g by
  ext i t
  simp only[rF,pJ]
  push_cast
  ring,mE _ _ y]
 refine cB ?_ (o g F) (cW _) (k g)
 have z:B g<=100*c g+D g:=m g
 rw[p]
 rcases min_choice (B g/100) (c g) with u | u<;>rw[u]<;>linarith[k g]
lemma x4 (r:ℝ)(F:bL)(a b:ℕ)(d:∀q,F q≠0->a<=q/\q<b):
 cut a b (bd r F)=bd r F:=
 (mZ _ _ _).2 λq c=>d q λe=>c (by rw[bd,aN,e];simp[bdr])
lemma Dr (hA:g6 A)(hsg:c7 sg)(h:bQ A sg Psi){m:ℕ->ℕ}{R:aT}{e1 eta Mn:ℝ}
 {X r:Fin 2->ℕ->(ℕ →₀ ℂ)} {FF RR:Fin 2->ℕ->bL} {ps om:Fin 2->ℕ->Vec}
 {Y:Fin 2->ℕ->(ℕ →₀ ℂ)} {al:Fin 2->ℕ->(ℕ →₀ ℝ)} {f:Fin 2->ℕ->ℕ->Vec}
 (d:zG A Psi m R e1 eta Mn X r FF RR ps om Y al f) (n:ℕ) :
 ∃P:ℕ->ℝ,(∀g,0<=P g)/\Summable (λg=>P g^2) /\
  ∀(k:Fin 2) (j T:ℕ) (L:List Grp),
   ∃(S:Finset ℕ) (a:ℕ->ℝ) (c D:ℕ->ℝ) (G:Grp) (T':ℕ),
    T<T'/\lab G=j/\Adm A Psi G/\(∀i∈S,T<=i/\i<T')/\(∀i,0<=a i) /\
    ∑i∈S,a i^2=1/\(∀i∈eV G,m T<=i/\i< m T')/\m T<=sg (n,L ++ [G]) /\
    c∈A j/\(∀g,0<=D g)/\Summable (λg=>D g^2)/\∑' g,D g^2<=(1/2^j)^2 /\
    (∀k,m T'<=k->∀c'∈A k,∀b,∑g∈range b,c' g*P g<=1/2^(m T)) /\
    (∀F,n1 (pair (∑i∈S,(a i:ℂ)•ps k i-((300*Mn:ℝ):ℂ)•bE G) F)<=4*eta*Wn Psi F) /\
    ∀V:Vec,(V=∑i∈S,(a i:ℂ)•bd (1/2) (FF k i) \/
     V=((1/e1:ℝ):ℂ)•∑i∈S,(a i:ℂ)•bd (1/2) (RR k i)) ->
     Wn Psi V<=300/\(∀g,Psi V g<=300*c g+P g+D g) /\
     ∀T'':Finset ℕ,(∀n'∈T'',m T'<dd n') ->
      ∑n'∈T'',Psi V (2*n'+1)^2<=(1/(dd n:ℝ))^2:=by
 have hW:=eC h
 have he1:=d.he1
 have heta:=d.heta
 have hM:0<Mn:=sS.trans_le d.hMn
 let κ (l:Fin 4):Fin 2:=⟨l % 2,Nat.mod_lt _ uV⟩
 let V (l:Fin 4) (i:ℕ):Vec:=if l.val<2 then ((1/3:ℝ):ℂ)•bd (1/2) (FF (κ l) i)
  else ((1/e1:ℝ):ℂ)•bd (1/2) (RR (κ l) i)
 obtain⟨P,hP,hj,N⟩:=Bj hA hsg h m d.hm V (by
  intro l i
  simp only[V]
  split_ifs
  exacts [iX _ _ _ _ (x4 _ _ _ _ (d.suppF _ i)),
   iX _ _ _ _ (x4 _ _ _ _ (d.suppR _ i))]) (by
  intro l i
  simp only[V]
  split_ifs<;>rw[hW.smul,aF,aG (by positivity)]
  ·linarith[d.WF (κ l) i]
  ·rw[oP,<-div_eq_inv_mul]
   exact (eE he1).2 (d.WR _ i))
  (λl=>al (κ l)) (λl=>d.al0 _) (λl=>d.al1 _) (λl=>d.al2 _)
 have E g:0<=3*P g:=aD (by norm_num) (hP g)
 have u:Summable λg=>(3*P g)^2:=by
  simp only[bK]
  exact hj.mul_left _
 refine⟨λg=>3*P g,E,u,λk j T L=>?_⟩
 obtain⟨l1,l2,Z,W,U⟩:∃l1 l2:Fin 4,(∀i,V l1 i=((1/3:ℝ):ℂ)•bd (1/2) (FF k i)) /\
  (∀i,V l2 i=((1/e1:ℝ):ℂ)•bd (1/2) (RR k i))/\κ l1=k:=by
  fin_cases k
  exacts [⟨0,2,λ_=>rfl,λ_=>rfl,rfl⟩,⟨1,3,λ_=>rfl,λ_=>rfl,rfl⟩]
 obtain⟨e,he,h4,h3⟩:∃e:ℝ,0<e/\6*e<=1/2^j/\e*(6*Mn)<=eta:=
  ⟨min (1/2^j/6) (eta/(6*Mn)),by positivity,
   by linarith[dE (1/2^j/6:ℝ) (eta/(6*Mn))],
   (iB (by positivity)).1 (cU _ _)⟩
 obtain⟨S,a,c,hc,hg,ha0,-,ha1,h9⟩:=N j T e he
 choose C D M v I J hv using h9
 obtain⟨-,z,-⟩:=hA.basic j c hc
 set V1:Vec:=∑i∈S,(a i:ℂ)•bd (1/2) (FF k i) with hd
 set V2:Vec:=((1/e1:ℝ):ℂ)•∑i∈S,(a i:ℂ)•bd (1/2) (RR k i) with ha
 have B:V1=((3:ℝ):ℂ)•∑i∈S,(a i:ℂ)•V l1 i:=by
  rw[hd,l0]
  refine aE rfl λi _=>?_
  rw[Z]
  ext q t
  simp only[pJ]
  push_cast
  ring
 have h8:V2=∑i∈S,(a i:ℂ)•V l2 i:=by
  rw[ha,l0]
  exact aE rfl λi _=>by rw[W,zP]
 obtain⟨K,hK⟩:=x5 hA _ E u (1/2^(m T)) (by positivity)
 have hy:(0:ℝ)<dd n:=by unfold dd;positivity
 obtain⟨N1,hn⟩:=Ad h V1 ((1/(dd n:ℝ))^2) (by positivity)
 obtain⟨N2,hl⟩:=Ad h V2 ((1/(dd n:ℝ))^2) (by positivity)
 set T':ℕ:=T+1+(S.sup id+1)+K+N1+N2 with hz
 have hw:T'<=m T':=d.hm.le_apply
 have s:∀i∈S,T<=i/\i<T':=λi p=>by
  have h2:i<=S.sup id:=j8 (f:=id) p
  exact⟨hg i p,by omega⟩
 obtain⟨be,fs,O,h7,h0,h6⟩:=CB h S a ha0 (al k) (d.al0 k) (f k) (m T) (m T')
  (λi p g=>⟨(d.fD k i g).1,(mZ _ _ _).2 λq hq=>by
   have w:=(mZ _ _ _).1 (d.fD k i g).2 q hq
   exact⟨(d.hm.monotone (s i p).1).trans w.1,w.2.trans_le (d.hm.monotone (s i p).2)⟩⟩)
  c (D l1) z (M l1) (v l1) e he.le (I l1) (λg=>by simpa only[U] using hv l1 g)
 obtain⟨G0,g1,g2,g3,g4⟩:=Bk hA h j (m T) (m T') c hc be fs O h7 h0
  (eta/(600*Mn)) (by positivity)
 obtain⟨G,ht,hs,hr,hp,ho⟩:=Dq (A:=A) (Psi:=Psi) hsg n (m T) L G0
 have y g:(3*√(∑l,D l g^2))^2=9*∑l,D l g^2:=by
  rw[bK,a9 (bM λ_ _=>aB _)]
  norm_num
 have H l g:D l g<=√(∑l,D l g^2):=b8
  (fP (f:=λl=>D l g^2) (λ_ _=>aB _) (Finset.mem_univ l))
 refine⟨S,a,c,λg=>3*√(∑l,D l g^2),G,T',by omega,ht.trans g1,hp g2,s,
  ha0,ha1,by rw[hs];exact g3,ho,hc,
  λg=>aD (by norm_num) (aQ _),?_,?_,λk hk=>hK k (by omega),?_,?_⟩
 ·simp only[y]
  exact (o7 λl _=>v l).mul_left _
 ·simp only[y]
  rw[iT,j3 λl _=>v l]
  have w:=aK λl (_:l∈Finset.univ)=>I l
  simp only[lY,Finset.card_univ,Fintype.card_fin,bA]at w
  have h2:=aI (by positivity) h4 2
  push_cast at w
  linarith
 ·intro F
  have hF:=dU (Psi:=Psi) F
  have x:=Dv h m d.hm S a ha0 ha1 _ (3*eta) (by positivity) (λi=>by
   rw[show ps k i-((3*Mn:ℝ):ℂ)•bP (al k i) (f k i) =
    ps k i+(-1:ℂ)•((3*Mn:ℝ):ℂ)•bP (al k i) (f k i) by
    ext q t
    simp only[rF,w7,pJ]
    ring]
   exact w6 _ _ _ _ (d.psS k i) (iX _ _ _ _ (iX _ _ _ _
    (w5 _ _ _ _ λg _=>iX _ _ _ _ (d.fD k i g).2)))) (d.flat k) F
  rw[show ∑i∈S,(a i:ℂ)•(ps k i-((3*Mn:ℝ):ℂ)•bP (al k i) (f k i)) =
   ∑i∈S,(a i:ℂ)•ps k i-((3*Mn:ℝ):ℂ)•∑i∈S,(a i:ℂ)•bP (al k i) (f k i) by
   rw[l0,tC]
   refine aE rfl λi _=>?_
   ext q t
   simp only[rF,pJ]
   ring]at x
  have hb:=h6 F
  rw[hr]
  generalize ∑i∈S,(a i:ℂ)•bP (al k i) (f k i)=Y at x hb
  generalize ∑i∈S,(a i:ℂ)•ps k i=X at x ⊢
  rw[show X-((300*Mn:ℝ):ℂ)•bE G0=(X-((3*Mn:ℝ):ℂ)•Y)+(((3*Mn:ℝ):ℂ) •
   (Y-((100:ℝ):ℂ)•bP be fs)+((300*Mn:ℝ):ℂ)•(bP be fs-bE G0)) by
   ext q t
   simp only[rF,w7,pJ]
   push_cast
   ring,dA,dA]
  refine (fV _ _).trans ((bC x (fV _ _)).trans ?_)
  rw[mE _ _ (by positivity),mE _ _ (by positivity)]
  have k1:=aA hb (by positivity:0<=3*Mn)
  have k2:=aA (g4 F) (by positivity:0<=300*Mn)
  have k3:300*Mn*(eta/(600*Mn))<=eta/2:=by
   rw[lA,dF (by positivity)]
   linarith
  linarith[aC h3 hF,aC k3 hF]
 ·intro V' hf
  have h5:V'=V1\/V'=V2:=hf
  rcases h5 with hx | hx<;>rw[hx]
  ·refine⟨?_,λg=>?_,λT'' Q=>hn T'' λn' o=>by have:=Q n' o;omega⟩
   ·rw[B,hW.smul,aF,aG (by norm_num)]
    linarith[C l1]
   ·rw[B,oE h,aF,aG (by norm_num)]
    linarith[J l1 g,H l1 g]
  ·refine⟨?_,λg=>?_,λT'' Q=>hl T'' λn' o=>by have:=Q n' o;omega⟩<;>rw[h8]
   ·linarith[C l2]
   ·linarith[J l2 g,H l2 g,z g,hP g,M l2 g]
end M11bsec
theorem BJ (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi) {m:ℕ->ℕ} {R:aT} {e1 eta Mn:ℝ}
 {X r:Fin 2->ℕ->(ℕ →₀ ℂ)} {FF RR:Fin 2->ℕ->bL} {ps om:Fin 2->ℕ->Vec}
 {Y:Fin 2->ℕ->(ℕ →₀ ℂ)} {al:Fin 2->ℕ->(ℕ →₀ ℝ)} {f:Fin 2->ℕ->ℕ->Vec}
 (t:zG A Psi m R e1 eta Mn X r FF RR ps om Y al f) (n:ℕ) :
 ∃(S:ℕ->Finset ℕ) (a:ℕ->ℝ) (G:ℕ->Grp) (T:ℕ->ℕ) (P:ℕ->ℝ) (c D:ℕ->ℕ->ℝ),
  IsChain sg n G/\(∀j<dd n,Adm A Psi (G j))/\StrictMono T/\dd n<=m (T 0) /\
  (∀j,∀i∈S j,T j<=i/\i<T (j+1))/\(∀i,0<=a i) /\
  (∀j<dd n,∑i∈S j,a i^2=1) /\
  (∀j<dd n,∀i∈eV (G j),m (T j)<=i/\i< m (T (j+1))) /\
  m (T 0)<=lab (G 0)/\(∀j,j+1<dd n->m (T j)<=lab (G (j+1))) /\
  (∀j<dd n,c j∈A (lab (G j))) /\
  (∀g,0<=P g)/\(∀j g,0<=D j g)/\(∀j,Summable (λg=>D j g^2)) /\
  (∀j<dd n,∑' g,D j g^2<=(1/2^(lab (G j)))^2) /\
  (∀k,m (T 0)<=k->∀c'∈A k,∀b,∑g∈range b,c' g*P g<=1/2^(dd n)) /\
  (∀s k,m (T (s+1))<=k->∀c'∈A k,∀b,∑g∈range b,c' g*P g<=1/2^(m (T s))) /\
  (∀j<dd n,∀k:Fin 2,k.val=j % 2->∀F,
   n1 (pair (∑i∈S j,(a i:ℂ)•ps k i-((300*Mn:ℝ):ℂ)•bE (G j)) F)<=4*eta*Wn Psi F) /\
  ∀j<dd n,∀k:Fin 2,k.val=j % 2 ->
   (∀V:Vec,(V=∑i∈S j,(a i:ℂ)•bd (1/2) (FF k i) \/
    V=((1/e1:ℝ):ℂ)•∑i∈S j,(a i:ℂ)•bd (1/2) (RR k i)) ->
    Wn Psi V<=300/\(∀g,Psi V g<=300*c j g+P g+D j g) /\
    ∀T':Finset ℕ,(∀n'∈T',m (T (j+1))<dd n') ->
     ∑n'∈T',Psi V (2*n'+1)^2<=(1/(dd n:ℝ))^2):=by
 classical
 obtain⟨P,J,I,u⟩:=Dr hA hsg h t n
 choose Sf af cf Df Gf Tf q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 using u
 obtain⟨K,Q⟩:=x5 hA P J I (1/2^(dd n)) (by positivity)
 set T0:ℕ:=dd n+K with U
 have h0:T0<=m T0:=t.hm.le_apply
 let κ (j:ℕ):Fin 2:=⟨j % 2,Nat.mod_lt _ uV⟩
 let lb (L:List Grp):ℕ:=if L=[] then 2*Nat.pair n (m T0) else sg (n,L)
 let st (j:ℕ):List Grp×ℕ:=Nat.rec ([],T0)
  (λj s=>(s.1 ++ [Gf (κ j) (lb s.1) s.2 s.1],Tf (κ j) (lb s.1) s.2 s.1)) j
 let T (j:ℕ):=(st j).2
 let H (j:ℕ):=lb (st j).1
 let G (j:ℕ):Grp:=Gf (κ j) (H j) (T j) (st j).1
 have O j:(st j).1=(List.range j).map G:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
   rw[List.range_succ,List.map_append,<-ih]
   rfl
 have l j:lab (G j)=H j:=q2 _ _ _ _
 have w:lab (G 0)=2*Nat.pair n (m T0):=(l 0).trans (if_pos rfl)
 have p j:lab (G (j+1))=sg (n,(st (j+1)).1):=(l _).trans (if_neg (List.append_ne_nil_of_right_ne_nil _ (by simp)))
 have o:StrictMono T:=fB λj=>q1 _ _ _ _
 have Z:m T0<=Nat.pair n (m T0):=Nat.right_le_pair _ _
 let S (j:ℕ):=Sf (κ j) (H j) (T j) (st j).1
 let aj (j:ℕ):=af (κ j) (H j) (T j) (st j).1
 have e j:∀i∈S j,T j<=i/\i<T (j+1):=q4 _ _ _ _
 have q j:∀i∈eV (G j),m (T j)<=i/\i< m (T (j+1)):=q7 _ _ _ _
 have N j j' i (d:i∈S j) (C:i∈S j'):j=j':=by
  have h1:=e j i d
  have h2:=e j' i C
  by_contra v
  rcases Nat.lt_or_gt_of_ne v with hx | hx
  ·have:=o.monotone (show j+1<=j' from hx)
   omega
  ·have:=o.monotone (show j'+1<=j from hx)
   omega
 let aa (i:ℕ):ℝ:=if d:∃j,i∈S j then aj d.choose i else 0
 have E j i (d:i∈S j):aa i=aj j i:=by
  have hx:∃j,i∈S j:=⟨j,d⟩
  simp only[aa]
  rw[dif_pos hx,N _ _ i hx.choose_spec d]
 have hV j (W:ℕ->Vec):∑i∈S j,(aa i:ℂ)•W i=∑i∈S j,(aj j i:ℂ)•W i:=
  aE rfl λi d=>by rw[E j i d]
 refine⟨S,aa,G,T,P,λj=>cf (κ j) (H j) (T j) (st j).1,λj=>Df (κ j) (H j) (T j) (st j).1,
  ⟨⟨_,w⟩,by omega,λj _=>(p j).trans (cD (λL=>sg (n,L)) (O (j+1))),
   λi j B _ x hx y M=>(q i x hx).2.trans_le
    ((t.hm.monotone (o.monotone (show i+1<=j from B))).trans (q j y M).1)⟩,
  λj _=>q3 _ _ _ _,o,(by omega:dd n<=m T0),e,λi=>?_,
  λj _=>(aE rfl λi d=>by rw[E j i d]).trans (q6 (κ j) (H j) (T j) (st j).1),
  λj _=>q j,(by omega:m T0<=_),λj _=>(q8 (κ j) (H j) (T j) (st j).1).trans_eq (p j).symm,
  λj _=>?_,J,λj=>q10 _ _ _ _,λj=>q11 _ _ _ _,λj _=>?_,
  λk (hk:m T0<=k)=>Q k (by omega),λs=>q13 (κ s) (H s) (T s) (st s).1,λj _ k hk F=>?_,
  λj _ k hk V hx=>?_⟩
 ·simp only[aa]
  split_ifs
  exacts [q5 _ _ _ _ _,le_rfl]
 ·rw[l]
  exact q9 _ _ _ _
 ·rw[l]
  exact q12 _ _ _ _
 ·obtain rfl:k=κ j:=Fin.ext hk
  rw[hV]
  exact q14 _ _ _ _ F
 ·obtain rfl:k=κ j:=Fin.ext hk
  exact q15 (κ j) (H j) (T j) (st j).1 V (hx.imp (·.trans (hV j _))
   (·.trans (cD (λz:Vec=>((1/e1:ℝ):ℂ)•z) (hV j _))))
def S11 (F:Vec) (a b:ℕ):Prop:=∀q,F q≠0->a<=q/\q<b
theorem n3 (F:Vec)(a b:ℕ):cut a b F=F↔S11 F a b:=by
 constructor
 ·intro h q d
  by_contra f
  apply d
  have c:=a8 a b F q
  rw[if_neg f,h]at c
  exact c
 ·intro h
  ext1 q
  rw[a8]
  split_ifs with c
  ·rfl
  ·by_contra d
   exact c (h q (λe=>d e.symm))
theorem uL {ι:Type}(I:Finset ι)(c:ι->ℂ)(u:ι->Vec)(a b:ℕ)
 (h:∀i∈I,S11 (u i) a b):S11 (∑i∈I,c i•u i) a b:=by
 intro q d
 rw[aR]at d
 obtain⟨i,f,e⟩:=iI d
 refine h i f q λg=>e ?_
 rw[aJ,g,cQ]
theorem tF {F:Vec}{a b:ℕ}(h:S11 F a b)(c:ℂ):S11 (c•F) a b:=by
 intro q d
 refine h q λe=>d ?_
 rw[aJ,e,cQ]
theorem tG {F:Vec}{a b a' b':ℕ}(h:S11 F a b)(e:a'<=a)(d:b<=b'):S11 F a' b':=
 λq c=>⟨e.trans (h q c).1,(h q c).2.trans_le d⟩
theorem Au {f F:Vec}{a b c d:ℕ}(i:S11 f a b)(j:S11 F c d)(h:b<=c\/d<=a):
 pair f F=0:=by
 unfold pair
 refine bU λq g=>?_
 have l:=i q (aM.1 g)
 by_cases e:F q=0
 ·rw[e,mul_zero]
 ·have k:=j q e
  exfalso;omega
theorem A6 {f:Vec}{a b:ℕ}(d:S11 f a b)(F:Vec):pair f F=pair f (cut a b F):=by
 unfold pair
 refine aE rfl λq c=>?_
 rw[a8,if_pos (d q (aM.1 c))]
theorem mH (c:ℂ)(f F:Vec):pair f (c•F)=c•pair f F:=by
 unfold pair
 rw[fF]
 exact aE rfl λi _=>by rw[aJ,n8]
theorem wD (m:ℕ->ℕ)(hm:Monotone m)(I:Finset ℕ)(a:ℕ->ℝ)(u v:ℕ->Vec)
 (e:∀i∈I,S11 (u i) (m i) (m (i+1))) (d:∀i∈I,S11 (v i) (m i) (m (i+1))) :
 pair (∑i∈I,(a i:ℂ)•u i) (∑i∈I,(a i:ℂ)•v i) =
  ∑i∈I,((a i^2:ℝ):ℂ)•pair (u i) (v i):=by
 rw[cI]
 refine aE rfl λi c=>?_
 rw[dD,kX,dJ i c]
 ·rw[mH,e7];congr 1;push_cast;ring
 ·intro k hk b
  have f:pair (u i) (v k)=0:=by
   refine Au (e i c) (d k hk) ?_
   rcases e6 b with h | h
   ·right;exact hm h
   ·left;exact hm h
  rw[mH,f]
  ext t;rw[bG,tR,cQ]
theorem BC (c:ℂ)(a:aT):n2 (c•a)=‖c‖*n2 a:=by
 simp only[n2,bG,bY,bK]
 rw[integral_const_mul,gT (aB _),cX (aH c)]
theorem xD (M:ℕ->ℕ)(n:Monotone M)(I:Finset ℕ)(c:ℕ->ℂ)(u:ℕ->Vec)(κ:ℝ)
 (j:∀i∈I,S11 (u i) (M i) (M (i+1))) (hk:∀i∈I,l2 (u i)<=κ) :
 l2 (∑i∈I,c i•u i)^2<=κ^2*∑i∈I,‖c i‖^2:=by
 classical
 set T:=I.biUnion λi=>(u i).support with t
 have o:(∑i∈I,c i•u i).support⊆T:=by
  intro q d
  rw[aM,aR]at d
  obtain⟨i,a,b⟩:=iI d
  refine gA.2 ⟨i,a,aM.2 λg=>b ?_⟩
  rw[aJ,g,cQ]
 rw[jQ _ T o]
 have s:∀q∈T,n2 ((∑i∈I,c i•u i) q)^2<=∑i∈I,‖c i‖^2*n2 (u i q)^2:=by
  intro q d
  obtain⟨i,a,l⟩:=gA.1 d
  have b:=aM.1 l
  have r:(∑i∈I,c i•u i) q=c i•u i q:=by
   rw[aR,dJ i a,aJ]
   intro k hk m
   by_contra e
   have p:u k q≠0:=λg=>e (by rw[aJ,g,cQ])
   have w:=j k hk q p
   have v:=j i a q b
   rcases e6 m with h | h
   ·have:=n (show k+1<=i from h);omega
   ·have:=n (show i+1<=k from h);omega
  rw[r,BC,bK]
  exact fP (f:=λi=>‖c i‖^2*n2 (u i q)^2) (λi _=>by positivity) a
 refine (aK s).trans ?_
 rw[fW,aV]
 refine aK λi a=>?_
 rw[<-aV,<-jQ (u i) T (qS (λi=>(u i).support) a),c9]
 exact aC (aI (c8 _) (hk i a) 2) (by positivity)
theorem A7 {W:Vec->ℝ}(c:IsW W)(M:ℕ->ℕ)(h:Monotone M)(N:ℕ)(Φ:ℕ->Vec)
 (κ:ℝ) (a:0<=κ) (e:∀j<N,S11 (Φ j) (M j) (M (j+1)))
 (g:∀j<N,∀F,n1 (pair (Φ j) F)<=κ*W F) (F:Vec) :
 n1 (pair (∑j∈range N,Φ j) F)<=κ*(√N*W F):=by
 rw[cI]
 refine (d9 _ _).trans ?_
 have k:∑j∈range N,n1 (pair (Φ j) F) <=
  ∑j∈range N,κ*W (cut (M j) (M (j+1)) F):=
  aK λj b=>by
   rw[A6 (e j (aS.1 b)) F]
   exact g j (aS.1 b) _
 refine k.trans ?_
 rw[<-aV]
 refine aA ?_ a
 have i:(∑j∈range N,W (cut (M j) (M (j+1)) F))^2<=(N:ℝ)*W F^2:=by
  have d:=sE (s:=range N) (f:=λj=>W (cut (M j) (M (j+1)) F))
  rw[eF]at d
  exact d.trans (aA (c.cut2 F M N h) (b9 N))
 refine aU (bD i (e9 ?_))
  (aD (aQ _) (fL c F)) |>.2
 rw[bK,a9 (b9 N)]
theorem DD {W:Vec->ℝ}(b:IsW W)(F:bL)(x:ℕ →₀ ℂ)(c:proj F=x):
 eN W x<=W (bd (1/2) F)+l2 (bd 2 F):=by
 unfold eN
 have e:=fL b (bd (1/2) F)
 have d:=c8 (bd 2 F)
 refine b7.2 ⟨bZ e d,?_⟩
 have a:BddBelow {s:ℝ | ∃F:bL,proj F=x/\s=W (bd (1/2) F)^2+l2 (bd 2 F)^2}:=
  ⟨0,by rintro _ ⟨F',_,rfl⟩;positivity⟩
 exact (tK a ⟨F,c,rfl⟩).trans (by nlinarith)
theorem DA {W:Vec->ℝ}(x:ℕ →₀ ℂ)(B:ℝ)(b:∃F:bL,proj F=x)
 (h:∀F:bL,proj F=x->B^2<=W (bd (1/2) F)^2+l2 (bd 2 F)^2):B<=eN W x:=by
 unfold eN
 refine b8 (le_csInf ?_ ?_)
 ·obtain⟨F,a⟩:=b;exact⟨_,F,a,rfl⟩
 ·rintro _ ⟨F,a,rfl⟩;exact h F a
theorem Dx {W:Vec->ℝ}(a:IsW W)(s:ℕ)(F:bL):∃F',proj F'=proj F /\
 W (bd (1/2) F')=(1/2)^s*W (bd (1/2) F)/\l2 (bd 2 F')=2^s*l2 (bd 2 F):=by
 induction s with
 | zero=>exact⟨F,rfl,by simp,by simp⟩
 | succ s ih=>
  obtain⟨F',d,c,b⟩:=ih
  refine⟨oA F',by rw[wS,d],?_,?_⟩
  ·rw[AN a,c,gY];ring
  ·rw[zL,b,gY];ring
theorem BD (F:bL):∃F',oA F'=F:=by
 refine⟨mapRange.linearMap (Finsupp.lmapDomain ℂ ℂ (λk:ℤ=>k-1)) F,?_⟩
 ext1 i
 simp only[oA,mapRange.linearMap_apply,aN,m7]
 rw[<-uS]
 have:((λk:ℤ=>k+1)∘λk:ℤ=>k-1)=id:=by funext k;simp
 rw[this,Finsupp.mapDomain_id]
theorem At {W:Vec->ℝ}(b:IsW W)(s:ℕ)(F:bL):∃F',proj F'=proj F /\
 W (bd (1/2) F')=2^s*W (bd (1/2) F)/\l2 (bd 2 F')=(1/2)^s*l2 (bd 2 F):=by
 induction s with
 | zero=>exact⟨F,rfl,by simp,by simp⟩
 | succ s ih=>
  obtain⟨F',e,d,c⟩:=ih
  obtain⟨F'',h⟩:=BD F'
  refine⟨F'',?_,?_,?_⟩
  ·rw[<-wS,h,e]
  ·have a:=AN b F''
   rw[h,d]at a;rw[gY];linarith
  ·have a:=zL F''
   rw[h,c]at a;rw[gY];linarith
theorem D8 (F:Vec):(1:ℂ)•F=F:=by
 ext1 q;rw[aJ,eQ]
theorem yH (I:Finset ℕ)(c:ℂ)(f:ℕ->Vec):c•∑i∈I,f i=∑i∈I,c•f i:=by
 ext1 q
 rw[aJ,aR,aR,fF]
 exact aE rfl λi _=>(aJ _ _ _).symm
theorem Af (c d:ℂ)(F:Vec):c•d•F=d•c•F:=by
 ext1 q;simp only[aJ];exact smul_comm _ _ _
theorem BB (c d:ℂ)(a:c*d=1)(F:Vec):c•d•F=F:=by
 ext1 q;rw[aJ,aJ,e7,a,eQ]
theorem A5 (F G:Vec):F-G+G=F:=by
 ext1 q;rw[bJ,i6];exact gX _ _
theorem D7 (I:Finset ℕ)(c:ℂ)(f g:ℕ->Vec):
 ∑i∈I,f i=∑i∈I,(f i-c•g i)+c•∑i∈I,g i:=by
 rw[yH,<-aP]
 exact aE rfl λi _=>(A5 _ _).symm
theorem Dy (f F:Vec):n1 (pair f F)<=l2 f*l2 F:=by
 classical
 unfold pair
 refine (d9 _ _).trans ((aK λi _=>uJ _ _).trans ?_)
 rw[kP f (f.support∪F.support) cZ,
  kP F (f.support∪F.support) dQ]
 exact bD (aZ cZ
  λi _ _=>aD (cV _) (cV _)) (bB _ _ _)
def sK:aT →ₗ[ℂ] ℂ where
 toFun u:=∫t,u t ∂haarAddCircle
 map_add' u v:=integral_add (u.continuous.integrable_of_hasCompactSupport (aW _))
  (v.continuous.integrable_of_hasCompactSupport (aW _))
 map_smul' c _u:=integral_const_mul c _
theorem DB (f F:Vec):ip f F=sK (pair f F):=rfl
theorem A9 (u:aT):‖sK u‖<=n1 u:=norm_integral_le_integral_norm _
theorem x6 (ph:ℕ->ℕ)(c:Injective ph)(S:ℕ->Finset ℕ)(a:ℕ->ℝ)(N p:ℕ)
 (o:∀i j,i≠j->Disjoint (S i) (S j)) (r:∀i,0<=a i) (ha1:∀j<N,∀i∈S j,a i<=1) :
 ∃a':ℕ->ℝ,(∀q,0<=a' q/\a' q<=1)/\∀Z:ℕ->(ℕ →₀ ℂ),
  ∑q∈((range N).biUnion S).map ⟨ph,c⟩,(a' q:ℂ)•Z q =
   ∑j∈range N,if j % 2=p then ∑i∈S j,(a i:ℂ)•Z (ph i) else 0:=by
 classical
 refine⟨λq=>if ∃j<N,j % 2=p/\Function.invFun ph q∈S j then a (Function.invFun ph q) else 0,
  ?_,?_⟩
 ·intro q
  dsimp only
  split_ifs with h
  ·obtain⟨j,d,_,hm⟩:=h
   exact⟨r _,ha1 j d _ hm⟩
  ·exact⟨le_rfl,cK⟩
 ·intro Z
  rw[Finset.sum_map,Finset.sum_biUnion (λi _ j _ m=>o i j m)]
  refine aE rfl λj d=>?_
  have e:∀i,Function.invFun ph (ph i)=i:=rJ c
  simp only[Function.Embedding.coeFn_mk,e]
  by_cases b:j % 2=p
  ·rw[if_pos b]
   exact aE rfl λi f=>by rw[if_pos ⟨j,aS.1 d,b,f⟩]
  ·rw[if_neg b]
   refine bU λi f=>?_
   rw[if_neg,fX,oO]
   rintro⟨j',_,g,n⟩
   apply b
   have l:j=j':=by
    by_contra k
    exact fQ.1 (o j j' k) f n
   rw[l];exact g
theorem ET (s e:ℕ):‖∑j∈Ico s e,(-1:ℂ)^j‖<=1:=by
 rw[Finset.sum_Ico_eq_sum_range]
 simp only[uZ]
 rw[<-aV,neg_one_geom_sum,d1,norm_pow,iU,norm_one,gO,bS]
 split_ifs<;>simp
theorem CE (p:ℕ->aT)(Q:aT)(E1:ℝ)(N:ℕ)(a:∀j<N,n1 (p j-Q)<=E1)
 (s e:ℕ) (he:e<=N) :
 n1 (∑j∈Ico s e,(-1:ℂ)^j•p j)<=n1 Q+(e-s:ℕ)*E1:=by
 have c:∑j∈Ico s e,(-1:ℂ)^j•p j =
  (∑j∈Ico s e,(-1:ℂ)^j)•Q+∑j∈Ico s e,(-1:ℂ)^j•(p j-Q):=by
  have d:(∑j∈Ico s e,(-1:ℂ)^j)•Q=∑j∈Ico s e,(-1:ℂ)^j•Q:=by
   ext t
   simp only[bG,ContinuousMap.coe_sum,tQ,aO,f9]
  rw[d,<-aP]
  refine aE rfl λj _=>?_
  ext t
  simp only[d3,bG,gU,aO]
  ring
 rw[c]
 refine (fV _ _).trans (bC ?_ ?_)
 ·rw[eB]
  exact bW (cW Q) (ET s e)
 ·refine (d9 _ _).trans ?_
  refine (dW _ _ E1 λj b=>?_).trans (e9 ?_)
  ·rw[eB,norm_pow,iU,norm_one,gO,bS]
   exact a j ((bI.1 b).2.trans_le he)
  ·rw[m5,bA]
theorem Ah {W:Vec->ℝ}(g0 Φ V:Vec)(Mn eta:ℝ)(h:0<Mn)(b:0<eta)(Q:aT)(d:ℝ)
 (g:∀F,n1 (pair (Φ-((300*Mn:ℝ):ℂ)•g0) F)<=4*eta*W F) (hV:W V<=300)
 (k:n1 (pair Φ V-Q)<=d) :
 n1 (pair g0 V-((1/(300*Mn):ℝ):ℂ)•Q)<=1/(300*Mn)*(1200*eta+d):=by
 have f:pair (Φ-((300*Mn:ℝ):ℂ)•g0) V=pair Φ V-((300*Mn:ℝ):ℂ)•pair g0 V:=by
  have a:=dA (Φ-((300*Mn:ℝ):ℂ)•g0) (((300*Mn:ℝ):ℂ)•g0) V
  rw[A5,dD]at a
  rw[a];exact (add_sub_cancel_right _ _).symm
 have e:((1/(300*Mn):ℝ):ℂ)*((300*Mn:ℝ):ℂ)=1:=by
  rw[<-cJ,one_div_mul_cancel (by positivity),iJ]
 have e1:pair g0 V-((1/(300*Mn):ℝ):ℂ)•Q=((1/(300*Mn):ℝ):ℂ) •
  ((pair Φ V-Q)+(-1:ℂ)•pair (Φ-((300*Mn:ℝ):ℂ)•g0) V):=by
  have c:pair Φ V-Q+(-1:ℂ)•(pair Φ V-((300*Mn:ℝ):ℂ)•pair g0 V) =
   ((300*Mn:ℝ):ℂ)•pair g0 V-Q:=by
   ext t
   simp only[d3,bG,gU,aO]
   ring
  rw[f,c]
  ext t
  simp only[bG,gU,aO,m9]
  rw[<-dI,e,bS]
 rw[e1,eB,aF,aG (by positivity)]
 refine aA ?_ (by positivity)
 refine (fV _ _).trans ?_
 rw[eB,iU,norm_one,bS]
 have j:=g V
 have i:=aA hV (show 0<=4*eta by positivity)
 linarith
theorem BS (I:Finset ℕ)(a:ℕ->ℝ)(b:∑i∈I,a i^2=1)(z:ℕ->aT)(Q:aT)(d:ℝ)
 (c:∀i∈I,n1 (z i-Q)<=d):n1 (∑i∈I,((a i^2:ℝ):ℂ)•z i-Q)<=d:=by
 have f:∑i∈I,((a i^2:ℝ):ℂ)•z i-Q=∑i∈I,((a i^2:ℝ):ℂ)•(z i-Q):=by
  simp only[jO,dH]
  rw[<-Finset.sum_smul,<-m8,b,iJ,eQ]
 rw[f]
 refine (d9 _ _).trans ?_
 calc
  _<=∑i∈I,a i^2*d:=aK λi e=>by
   rw[eB,aF,aG (aB _)]
   exact aA (c i e) (aB _)
  _=d:=by rw[<-f9,b,bS]
theorem Av (h:bQ A sg Psi)
 (n:ℕ) (G:ℕ->Grp) (hG:IsChain sg n G) (hAd:∀j<dd n,Adm A Psi (G j)) (F:Vec) :
 ww n*n1 (pair (∑j∈range (dd n),bE (G j)) F)<=Wn Psi F:=by
 set b:=F.support.sup id+1 with i
 have hc:cut 0 b F=F:=by
  rw[n3]
  intro q c
  have:q<=F.support.sup id:=j8 (f:=id) (aM.2 c)
  exact⟨dS _,by omega⟩
 have e:=h.lower F n 1 (λ_=>G) (λk=>k*b)
  ⟨λx y a=>fN b a,λk _=>⟨hG,hAd⟩⟩
 have g:0<=ww n*n1 (pair (∑j∈range (dd n),bE (G j)) F):=
  aD (dR n).le (cW _)
 have d:cE n 1 (λ_=>G) (λk=>k*b) F =
  ww n*n1 (pair (∑j∈range (dd n),bE (G j)) F):=by
  unfold cE
  rw[pR]
  simp only[zero_mul,dM,bS]
  rw[hc,cX g]
 rw[d]at e
 have m:Psi F (2*n+1)<=Wn Psi F:=by
  refine b8 ?_
  exact (cH h F).le_tsum (2*n+1) (λ_ _=>aB _)
 have l:=aD (dR n).le (c8 F)
 linarith
theorem DC (p:ℕ):∑j∈range (2*p),(if j % 2=0 then (1:ℝ) else 0)=p:=by
 induction p with
 | zero=>simp
 | succ p ih=>
  rw[show 2*(p+1)=2*p+1+1 by ring,iR,iR,ih,
   if_pos (by omega),if_neg (by omega)]
  push_cast;ring
def cP (j:ℕ):Fin 2:=⟨j % 2,Nat.mod_lt _ uV⟩
theorem CF (N:ℕ)(Z:Fin 2->ℕ->(ℕ →₀ ℂ))(S:ℕ->Finset ℕ)(a:ℕ->ℝ):
 ∑j∈range N,(-1:ℂ)^j•∑i∈S j,(a i:ℂ)•Z (cP j) i =
  (∑j∈range N,if j % 2=0 then ∑i∈S j,(a i:ℂ)•Z 0 i else 0) -
   ∑j∈range N,if j % 2=1 then ∑i∈S j,(a i:ℂ)•Z 1 i else 0:=by
 rw[<-dH]
 refine aE rfl λj _=>?_
 rcases Nat.mod_two_eq_zero_or_one j with b | b
 ·have c:cP j=0:=Fin.ext b
  rw[c,if_pos b,if_neg (by omega),mP,(Nat.even_iff.2 b).neg_one_pow,eQ]
 ·have c:cP j=1:=Fin.ext b
  rw[c,if_neg (by omega),if_pos b,zero_sub,(Nat.odd_iff.2 b).neg_one_pow,wM]
theorem sJ {F:bL}{a b:ℕ}(h:∀q,F q≠0->a<=q/\q<b)(r:ℝ):S11 (bd r F) a b:=by
 intro q c
 refine h q λd=>c ?_
 rw[iA,d];simp[bdr]
theorem wE (m T:ℕ->ℕ)(hm:Monotone m)(n:Monotone T)(N:ℕ)(S:ℕ->Finset ℕ)(a:ℕ->ℝ)
 (b:∀j,∀i∈S j,T j<=i/\i<T (j+1)) (ha1:∀j<N,∑i∈S j,a i^2=1)
 (u:Fin 2->ℕ->Vec) (f:∀k i,S11 (u k i) (m i) (m (i+1))) (κ:ℝ) (e:0<=κ)
 (l:∀k i,l2 (u k i)<=κ) (c:ℕ->ℂ) (hc:∀j,‖c j‖=1) :
 l2 (∑j∈range N,c j•∑i∈S j,(a i:ℂ)•u (cP j) i)<=κ*√N:=by
 have o:∀j<N,l2 (∑i∈S j,(a i:ℂ)•u (cP j) i)<=κ:=by
  intro j d
  have h:=xD m hm (S j) (λi=>(a i:ℂ)) (λi=>u (cP j) i) κ
   (λi _=>f _ i) (λi _=>l _ i)
  have h':∑i∈S j,‖(a i:ℂ)‖^2=1:=by
   rw[<-ha1 j d]
   exact aE rfl λi _=>by rw[aF,dV,sq_abs]
  beta_reduce at h
  rw[h',gZ]at h
  exact aU h e |>.2
 have h:=xD (λj=>m (T j)) (hm.comp n) (range N) c
  (λj=>∑i∈S j,(a i:ℂ)•u (cP j) i) κ
  (λj _=>uL _ _ _ _ _ λi g=>
   tG (f _ i) (hm (b j i g).1) (hm (b j i g).2))
  (λj d=>o j (aS.1 d))
 have h':∑j∈range N,‖c j‖^2=N:=by simp[hc]
 refine aU ?_ (by positivity) |>.2
 rw[bK,a9 (b9 N),<-h'];exact h
theorem Ag {W:Vec->ℝ}(c:IsW W)(m T:ℕ->ℕ)(hm:Monotone m)(o:Monotone T)(N:ℕ)
 (S:ℕ->Finset ℕ) (a:ℕ->ℝ)
 (d:∀j,∀i∈S j,T j<=i/\i<T (j+1)) (ha1:∀j<N,∑i∈S j,a i^2=1)
 (LL:Fin 2->ℕ->bL) (xx:Fin 2->ℕ->(ℕ →₀ ℂ)) (l:∀k i,proj (LL k i)=xx k i)
 (h:∀k i q,LL k i q≠0->m i<=q/\q< m (i+1)) (κ BW:ℝ) (b:0<=κ)
 (n:∀k i,l2 (bd 2 (LL k i))<=κ)
 (f:W (∑j∈range N,(-1:ℂ)^j•∑i∈S j,(a i:ℂ)•bd (1/2) (LL (cP j) i))<=BW)
 (s:ℕ) :
 eN W ((∑j∈range N,if j % 2=0 then ∑i∈S j,(a i:ℂ)•xx 0 i else 0) -
  ∑j∈range N,if j % 2=1 then ∑i∈S j,(a i:ℂ)•xx 1 i else 0) <=
  (1/2)^s*BW+2^s*(κ*√N):=by
 set F:bL:=∑j∈range N,(-1:ℂ)^j•∑i∈S j,(a i:ℂ)•LL (cP j) i with e
 have g:∀r,bd r F =
  ∑j∈range N,(-1:ℂ)^j•∑i∈S j,(a i:ℂ)•bd r (LL (cP j) i):=by
  intro r
  rw[<-iF,e,eI]
  refine aE rfl λj _=>?_
  rw[aY,eI]
  congr 1
  exact aE rfl λi _=>by rw[aY,iF]
 have u:proj F=(∑j∈range N,if j % 2=0 then ∑i∈S j,(a i:ℂ)•xx 0 i else 0) -
  ∑j∈range N,if j % 2=1 then ∑i∈S j,(a i:ℂ)•xx 1 i else 0:=by
  rw[<-CF N xx S a,<-eX,e,eI]
  refine aE rfl λj _=>?_
  rw[aY,eI]
  congr 1
  exact aE rfl λi _=>by rw[aY,eX,l]
 have t:l2 (bd 2 F)<=κ*√N:=by
  rw[g]
  exact wE m T hm o N S a d ha1 (λk i=>bd 2 (LL k i))
   (λk i=>sJ (h k i) 2) κ b n (λj=>(-1:ℂ)^j) (λj=>by simp)
 obtain⟨F',e1,e2,e3⟩:=Dx c s F
 refine (DD c F' _ (e1.trans u)).trans ?_
 rw[e2,e3]
 have p:W (bd (1/2) F)<=BW:=by rw[g];exact f
 exact bC (aA p (by positivity)) (aA t (by positivity))
def vB (y:ℕ →₀ ℂ):(ℕ →₀ ℂ) →ₗ[ℂ] ℂ where
 toFun x:=∑q∈y.support,y q*x q
 map_add' x x':=by
  rw[<-aP]
  exact aE rfl λq _=>by rw[bJ,nA]
 map_smul' c x:=by
  simp only[aJ,aO,lU,aV]
  exact aE rfl λq _=>by ring
theorem rQ (y x:ℕ →₀ ℂ):vB y x=∑q∈y.support,y q*x q:=rfl
theorem A8 (y x:ℕ →₀ ℂ):∑q∈y.support,y q*x q=∑q∈x.support,y q*x q:=by
 classical
 exact (bV (cZ (s₂:=x.support))
  (λq _ a=>by rw[aL.1 a,zero_mul])).trans
  (bV (dQ (s₁:=y.support))
   (λq _ a=>by rw[aL.1 a,mul_zero])).symm
theorem xE (m:ℕ->ℕ)(hm:Monotone m)(y x:ℕ →₀ ℂ)(i i':ℕ)(a:i≠i')
 (c:∀q,y q≠0->m i<=q/\q< m (i+1)) (hx:∀q,x q≠0->m i'<=q/\q< m (i'+1)) :
 vB y x=0:=by
 rw[rQ]
 refine bU λq d=>?_
 have f:=c q (aM.1 d)
 by_cases b:x q=0
 ·rw[b,mul_zero]
 ·have e:=hx q b
  exfalso
  rcases e6 a with h | h
  ·have:=hm (show i+1<=i' from h);omega
  ·have:=hm (show i'+1<=i from h);omega
theorem EO (N:ℕ)(S:ℕ->Finset ℕ)(b:∀i j,i≠j->Disjoint (S i) (S j)):
 ∑j∈range N,∑i∈S j,(1:ℝ)/2^(i+2)<=1/2:=by
 classical
 rw[<-Finset.sum_biUnion (λi _ j _ a=>b i j a)]
 have d:∀i:ℕ,(1:ℝ)/2^(i+2)=1/4*(1/2)^i:=λi=>by
  rw[uZ,mD];field_simp;norm_num
 simp only[d]
 rw[<-aV]
 have c:=kL.sum_le_tsum ((range N).biUnion S) (λi _=>by positivity)
 rw[tsum_geometric_two]at c
 linarith
theorem Dz (h:bQ A sg Psi)
 {m:ℕ->ℕ} {R:aT} {e1 eta Mn:ℝ} {X r:Fin 2->ℕ->(ℕ →₀ ℂ)} {FF RR:Fin 2->ℕ->bL}
 {ps om:Fin 2->ℕ->Vec} {Y:Fin 2->ℕ->(ℕ →₀ ℂ)} {al:Fin 2->ℕ->(ℕ →₀ ℝ)} {f:Fin 2->ℕ->ℕ->Vec}
 (c:zG A Psi m R e1 eta Mn X r FF RR ps om Y al f) (n:ℕ)
 (S:ℕ->Finset ℕ) (a:ℕ->ℝ) (G:ℕ->Grp) (T:ℕ->ℕ) (U:IsChain sg n G)
 (hAd:∀j<dd n,Adm A Psi (G j)) (hT:StrictMono T) (s:∀j,∀i∈S j,T j<=i/\i<T (j+1))
 (ha0:∀i,0<=a i) (ha1:∀j<dd n,∑i∈S j,a i^2=1)
 (ha:∀j<dd n,∀i∈eV (G j),m (T j)<=i/\i< m (T (j+1)))
 (hE:∀j<dd n,∀k:Fin 2,k.val=j % 2->∀F,
  n1 (pair (∑i∈S j,(a i:ℂ)•ps k i-((300*Mn:ℝ):ℂ)•bE (G j)) F)<=4*eta*Wn Psi F)
 (Q:∀i j,i≠j->Disjoint (S i) (S j)) (W:∀j<dd n,∀i∈S j,a i<=1)
 (z:ℝ) (J:1<=z) (K:ww n=1/z) (P:(dd n:ℝ)=z^4) (M:√(dd n)=z^2)
 (hMn:Mn=eta*z) (F:bL)
 (hF:proj F=∑j∈range (dd n),if j % 2=0 then ∑i∈S j,(a i:ℂ)•X 0 i else 0) :
 z^2/2<=305*eta*Wn Psi (bd (1/2) F)+4*l2 (bd 2 F):=by
 have hW:=eC h
 have hm:=c.hm.monotone
 have heta:=c.heta
 have hf:=fL hW (bd (1/2) F)
 have B:=c8 (bd 2 F)
 set w:=Wn Psi (bd (1/2) F) with hw
 set H:=l2 (bd 2 F) with hH
 have y:∀k i q,X k i q≠0->m i<=q/\q< m (i+1):=by
  intro k i q b
  refine c.suppF k i q λh0=>b ?_
  rw[<-c.projF,iV,h0];simp[ev1]
 have x:∀k i q,Y k i q≠0->m i<=q/\q< m (i+1):=by
  intro k i q b
  by_contra g
  apply b
  rw[<-c.YS k i,d0,cY,if_neg g]
 have Z:∀k i,vB (Y k i) (X k i)=1:=by
  intro k i
  rw[rQ,A8];exact c.YX k i
 have hB:∀j<dd n,∀i∈S j,vB (Y (cP j) i) (proj F)=if j % 2=0 then (a i:ℂ) else 0:=by
  intro j d i e
  rw[hF,eI,dJ j (aS.2 d)]
  ·split_ifs with o
   ·have l:cP j=0:=Fin.ext o
    rw[eI,dJ i e,aY,l,Z,aO,gZ]
    intro i' _ b
    rw[aY,xE m hm _ _ i i' b.symm (x _ i) (y _ i'),cQ]
   ·exact eR _
  ·intro j' _ b
   split_ifs with o
   ·rw[eI]
    refine bU λi' O=>?_
    have N:i≠i':=by
     rintro rfl
     exact fQ.1 (Q j j' b.symm) e O
    rw[aY,xE m hm _ _ i i' N (x _ i) (y _ i'),cQ]
   ·exact eR _
 have C:∑j∈range (dd n),∑i∈S j,(a i:ℂ)*vB (Y (cP j) i) (proj F) =
  ((z^4/2:ℝ):ℂ):=by
  obtain⟨p,o⟩:∃p,dd n=2*p:=⟨2^(4*(n+6)-1),by
   unfold dd;rw[<-lJ];congr 1⟩
  have l:(z^4/2:ℝ)=∑j∈range (dd n),(if j % 2=0 then (1:ℝ) else 0):=by
   rw[<-P,o,DC];push_cast;ring
  rw[l,m8]
  refine aE rfl λj d=>?_
  have v:=aS.1 d
  rw[aE rfl λi e=>by rw[hB j v i e]]
  split_ifs with o
  ·rw[<-ha1 j v,m8]
   exact aE rfl λi _=>by push_cast;ring
  ·simp
 have hI:∀(u:Fin 2->ℕ->Vec) (V:Vec),
  sK (pair (∑j∈range (dd n),∑i∈S j,(a i:ℂ)•u (cP j) i) V) =
   ∑j∈range (dd n),∑i∈S j,(a i:ℂ)*ip (u (cP j) i) V:=by
  intro u V
  rw[cI,eI]
  refine aE rfl λj _=>?_
  rw[cI,eI]
  exact aE rfl λi _=>by rw[dD,aY,aO,DB]
 set Φ:=∑j∈range (dd n),∑i∈S j,(a i:ℂ)•ps (cP j) i with hΦ
 set Ω:=∑j∈range (dd n),∑i∈S j,(a i:ℂ)•om (cP j) i with hΩ
 have he:‖sK (pair Φ (bd (1/2) F))+sK (pair Ω (bd 2 F))-((z^4/2:ℝ):ℂ)‖ <=
  eta*(w+H)*(1/2):=by
  rw[hI ps,hI om,<-C,<-aP,<-dH]
  refine (uH _ _).trans ?_
  refine bD ?_ (aA (EO (dd n) S Q) (by positivity))
  rw[aV]
  refine aK λj d=>?_
  rw[<-aP,<-dH,aV]
  refine (uH _ _).trans (aK λi e=>?_)
  rw[<-nA,<-m9,d1,aF,aG (ha0 i)]
  have l:=c.rep (cP j) i F
  rw[<-rQ]at l
  refine (bW (aH _) (W j (aS.1 d) i e)).trans (l.trans (e9 ?_))
  ring
 have D:∀k i,S11 (ps k i) (m i) (m (i+1)):=λk i=>(n3 _ _ _).1 (c.psS k i)
 have E:∀k i,S11 (om k i) (m i) (m (i+1)):=λk i=>(n3 _ _ _).1 (c.omS k i)
 have h2:n1 (pair Ω (bd 2 F))<=3*z^2*H:=by
  refine (Dy _ _).trans (aC ?_ B)
  have t:=wE m T hm hT.monotone (dd n) S a s ha1 om E 3 (by norm_num) c.om3
   (λ_=>1) (λ_=>norm_one)
  simp only[D8]at t
  rw[M]at t
  exact t
 have t:n1 (pair Φ (bd (1/2) F))<=304*eta*z^2*w:=by
  have h4:Φ=∑j∈range (dd n),(∑i∈S j,(a i:ℂ)•ps (cP j) i -
   ((300*Mn:ℝ):ℂ)•bE (G j))+((300*Mn:ℝ):ℂ)•∑j∈range (dd n),bE (G j):=by
   exact D7 _ _ _ _
  have h5:n1 (pair (∑j∈range (dd n),(∑i∈S j,(a i:ℂ)•ps (cP j) i -
   ((300*Mn:ℝ):ℂ)•bE (G j))) (bd (1/2) F))<=4*eta*(√(dd n)*w):=by
   refine A7 hW (λj=>m (T j)) (hm.comp hT.monotone) (dd n) _ (4*eta) (by positivity) ?_
    (λj d=>hE j d (cP j) rfl) _
   intro j d q b
   by_contra g
   apply b
   have e2:(∑i∈S j,(a i:ℂ)•ps (cP j) i) q=0:=by
    by_contra hc
    exact g (uL (S j) _ _ _ _ (λi e=>
     tG (D _ i) (hm (s j i e).1) (hm (s j i e).2)) q hc)
   have e3:bE (G j) q=0:=pG (G j) q (λL=>g (ha j d q L))
   rw[i6,aJ,e2,e3,cQ,mP]
  have h6:=Av h n G U hAd (bd (1/2) F)
  rw[K,kA,dF (by linarith)]at h6
  rw[h4,dA,dD]
  refine (fV _ _).trans ?_
  rw[eB,aF,aG (by have:=c.hMn;positivity)]
  rw[M]at h5
  have h7:=aA h6 (show 0<=300*Mn by have:=c.hMn;positivity)
  have h8:300*Mn*(w*z)=300*eta*z^2*w:=by rw[hMn];ring
  linarith
 have h9:z^4/2<=eta*(w+H)*(1/2)+304*eta*z^2*w+3*z^2*H:=by
  have e1:‖((z^4/2:ℝ):ℂ)‖=z^4/2:=by
   rw[aF,aG (by positivity)]
  have e2:=lM ((z^4/2:ℝ):ℂ) (sK (pair Φ (bd (1/2) F))+sK (pair Ω (bd 2 F)))
  rw[fH,e1]at e2
  have e3:=bR (sK (pair Φ (bd (1/2) F))) (sK (pair Ω (bd 2 F)))
  have e4:=(A9 (pair Φ (bd (1/2) F))).trans t
  have e5:=(A9 (pair Ω (bd 2 F))).trans h2
  linarith
 have I:1<=z^2:=g9 J
 have hg:eta*(w+H)*(1/2)<=z^2*(eta*w+H):=by
  have e1:eta*H<=H:=bW B c.heta1
  have e2:0<=eta*w:=by positivity
  have e3:eta*w+H<=z^2*(eta*w+H):=le_mul_of_one_le_left (by positivity) I
  nlinarith
 have hb:z^2*(z^2/2)<=z^2*(305*eta*w+4*H):=by nlinarith
 exact vF hb (by positivity)
theorem ES {eta Mn:ℝ}(h:0<eta)(a:0<Mn):1/(300*Mn)*(1200*eta+eta)<=5*eta/Mn:=by
 rw[oP,vI,fC (by positivity) a]
 nlinarith[sT h a]
theorem ER {eta Mn:ℝ}(h:eta<=1)(a:0<Mn):1/(300*Mn)*(1200*eta+3)<=5/Mn:=by
 rw[oP,vI,fC (by positivity) a]
 nlinarith[aC h a.le]
theorem EQ {z v ρ:ℝ}(h:v<=ρ):z^2*(300+v)+5*z^2<=(305+ρ)*z^2:=by
 nlinarith[aA h (aB z)]
theorem EP {z t w H:ℝ}(ht:0<t)(a:z^2/2<=(305*w+4*H)/t):
 (z^2*t/620)^2<=w^2+H^2:=by
 rw[fC uV ht]at a
 have b:(z^2*t)^2<=((305*w+4*H)*2)^2:=aI (by positivity) a 2
 nlinarith[aB (8*w-610*H),aB w,aB H]
set_option maxHeartbeats 1000000 in
theorem D9 (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi):∃C:ℝ,0<C /\
 ∀(m:ℕ->ℕ) (R:aT) (e1 eta Mn:ℝ) (X r:Fin 2->ℕ->(ℕ →₀ ℂ)) (FF RR:Fin 2->ℕ->bL)
  (ps om:Fin 2->ℕ->Vec) (Y:Fin 2->ℕ->(ℕ →₀ ℂ)) (al:Fin 2->ℕ->(ℕ →₀ ℝ)) (f:Fin 2->ℕ->ℕ->Vec),
  zG A Psi m R e1 eta Mn X r FF RR ps om Y al f->∀n s:ℕ,Mn=eta*2^(n+6) ->
  eta*(2^s*2^s)=1 ->
  ∃(S:ℕ->Finset ℕ) (a:ℕ->ℝ),(∀i j,i≠j->Disjoint (S i) (S j))/\(∀i,0<=a i) /\
   (∀j<dd n,∀i∈S j,a i<=1) /\
   √(dd n)*2^s<=620*eN (Wn Psi)
    (∑j∈range (dd n),if j % 2=0 then ∑i∈S j,(a i:ℂ)•X 0 i else 0) /\
   eN (Wn Psi) ((∑j∈range (dd n),if j % 2=0 then ∑i∈S j,(a i:ℂ)•X 0 i else 0) -
    ∑j∈range (dd n),if j % 2=1 then ∑i∈S j,(a i:ℂ)•X 1 i else 0) <=
    (C*(305+n1 R)+3)*√(dd n) /\
   eN (Wn Psi) ((∑j∈range (dd n),if j % 2=0 then ∑i∈S j,(a i:ℂ)•r 0 i else 0) -
    ∑j∈range (dd n),if j % 2=1 then ∑i∈S j,(a i:ℂ)•r 1 i else 0) <=
    e1*(305*C+1)*(√(dd n)*2^s):=by
 obtain⟨C,hC,hh⟩:=BI hA hsg h
 refine⟨C,hC,?_⟩
 intro m R e1 eta Mn X r FF RR ps om Y al f d n s hMn hs
 have E:=eC h
 obtain⟨S,a,G,T,P,c,D,Z,hAd,I,hr,o,ha0,ha1,h6,hc,hb,hk,hx,hD,hy,hB,
  hw,hv,hE,hV⟩:=BJ hA hsg h d n
 have heta:=d.heta
 have M:=d.hMn
 have he1:=d.he1
 have hm:=d.hm.monotone
 have x:0<Mn:=by linarith only[M]
 have hd:∀i j,i≠j->Disjoint (S i) (S j):=by
  intro i j hf
  refine fQ.2 λq B b=>?_
  have l:=o i q B
  have O:=o j q b
  rcases e6 hf with hl | hl
  ·have:=I.monotone (show i+1<=j from hl);omega
  ·have:=I.monotone (show j+1<=i from hl);omega
 have h4:∀j<dd n,∀i∈S j,a i<=1:=by
  intro j b i B
  have l:=fP (f:=λi=>a i^2) (λi _=>aB _) B
  rw[ha1 j b]at l
  exact (sq_le_one_iff₀ (ha0 i)).1 l
 obtain⟨z,N⟩:∃z:ℝ,z=2^(n+6):=⟨_,rfl⟩
 have J:1<=z:=by rw[N];exact g9 (by norm_num)
 have u:ww n=1/z:=by rw[N];rfl
 have v:(dd n:ℝ)=z^4:=by rw[N,<-k7];unfold dd;push_cast;congr 1;ring
 have y:√(dd n)=z^2:=by
  rw[v,show z^4=(z^2)^2 by ring];exact cX (by positivity)
 rw[<-N]at hMn
 obtain⟨t,ht⟩:∃t:ℝ,t=2^s:=⟨_,rfl⟩
 have V:1<=t:=by rw[ht];exact g9 (by norm_num)
 have U:(1/2:ℝ)^s=1/t:=by rw[ht,mD]
 have h8:0<z:=by linarith only[J]
 have ha:0<t:=by linarith only[V]
 rw[<-ht]at hs ⊢
 have key:∀(V':ℕ->Vec) (Q:aT) (E0 E1:ℝ),n1 Q<=E0->0<=E1 ->
  (∀j<dd n,S11 (V' j) (m (T j)) (m (T (j+1)))) ->
  (∀j<dd n,Wn Psi (V' j)<=300/\(∀g,Psi (V' j) g<=300*c j g+P g+D j g) /\
   ∀T':Finset ℕ,(∀n'∈T',m (T (j+1))<dd n') ->
    ∑n'∈T',Psi (V' j) (2*n'+1)^2<=(1/(dd n:ℝ))^2) ->
  (∀j<dd n,n1 (pair (bE (G j)) (V' j)-Q)<=E1) ->
  Wn Psi (∑j∈range (dd n),(-1:ℂ)^j•V' j) <=
   C*(√(dd n)*(300+ww n*E0)+ww n*dd n*E1):=by
  intro V' Q E0 E1 hQ hE1 h7 p hg
  have h5:∀j g,Psi ((-1:ℂ)^j•V' j) g=Psi (V' j) g:=λj g=>by
   rw[oE h,norm_pow,iU,norm_one,gO,bS]
  have hn:∀j,Wn Psi ((-1:ℂ)^j•V' j)=Wn Psi (V' j):=λj=>by
   rw[E.smul,norm_pow,iU,norm_one,gO,bS]
  refine hh n G (λj=>(-1:ℂ)^j•V' j) (λj=>m (T j)) P c D 300 E0 E1 (by norm_num)
   ((cW Q).trans hQ) hE1 Z hAd (d.hm.comp I) hr ?_ h6 hc hb ?_ hk hx hD hy hB ?_
   hw hv ?_ ?_
  ·intro j b;exact (n3 _ _ _).2 (tF (h7 j b) _)
  ·intro j b;beta_reduce;rw[hn];exact (p j b).1
  ·intro j b g;beta_reduce;rw[h5];exact (p j b).2.1 g
  ·intro j b T' hu;simp only[h5];exact (p j b).2.2 T' hu
  ·intro s e _ he
   have l:=CE (λj=>pair (bE (G j)) (V' j)) Q E1 (dd n) hg s e he
   simp only[mH]
   exact l.trans (bC hQ le_rfl)
 have L:∀(LL:Fin 2->ℕ->bL),(∀k i q,LL k i q≠0->m i<=q/\q< m (i+1))->∀j,
  S11 (∑i∈S j,(a i:ℂ)•bd (1/2) (LL (cP j) i)) (m (T j)) (m (T (j+1))):=λLL hL j=>
  uL _ _ _ _ _ λi B=>
   tG (sJ (hL _ i) _) (hm (o j i B).1) (hm (o j i B).2)
 have K:∀k i,S11 (ps k i) (m i) (m (i+1)):=λk i=>(n3 _ _ _).1 (d.psS k i)
 have hp:Wn Psi (∑j∈range (dd n),(-1:ℂ)^j •
  ∑i∈S j,(a i:ℂ)•bd (1/2) (FF (cP j) i))<=C*(305+n1 R)*z^2:=by
  refine (key (λj=>∑i∈S j,(a i:ℂ)•bd (1/2) (FF (cP j) i))
   (((1/(300*Mn):ℝ):ℂ)•R) (n1 R) (5*eta/Mn) ?_ (by positivity) ?_ ?_ ?_).trans ?_
  ·rw[eB,aF,aG (by positivity)]
   exact bW (cW R) (by rw[eE (by positivity)];linarith only[M])
  ·intro j _;exact L FF d.suppF j
  ·intro j b;exact hV j b (cP j) rfl _ (Or.inl rfl)
  ·intro j b
   refine (Ah (W:=Wn Psi) (bE (G j)) (∑i∈S j,(a i:ℂ)•ps (cP j) i) _ Mn eta x heta R eta
    (hE j b (cP j) rfl) (hV j b (cP j) rfl _ (Or.inl rfl)).1 ?_).trans ?_
   ·rw[wD m hm (S j) a _ _ (λi _=>K _ i) (λi _=>sJ (d.suppF _ i) _)]
    exact BS (S j) a (ha1 j b) _ R eta λi _=>d.uni _ i
   ·exact ES heta x
  ·have e1:ww n*dd n*(5*eta/Mn)=5*z^2:=by
    rw[u,v,hMn];field_simp
   have e2:ww n*n1 R<=n1 R:=
    bW (cW R) (by rw[u,eE h8];exact J)
   rw[e1,y,dI C]
   refine aA ?_ hC.le
   exact EQ e2
 have ho:Wn Psi (∑j∈range (dd n),(-1:ℂ)^j •
  ∑i∈S j,(a i:ℂ)•bd (1/2) (RR (cP j) i))<=e1*(305*C*z^2*(t*t)):=by
  have e0:∑j∈range (dd n),(-1:ℂ)^j•∑i∈S j,(a i:ℂ)•bd (1/2) (RR (cP j) i) =
   ((e1:ℝ):ℂ)•∑j∈range (dd n),(-1:ℂ)^j •
    (((1/e1:ℝ):ℂ)•∑i∈S j,(a i:ℂ)•bd (1/2) (RR (cP j) i)):=by
   rw[yH]
   refine aE rfl λj _=>?_
   rw[Af ((e1:ℝ):ℂ) ((-1:ℂ)^j),BB ((e1:ℝ):ℂ) ((1/e1:ℝ):ℂ)
    (by rw[<-cJ,mul_one_div_cancel he1.ne',iJ])]
  rw[e0,E.smul,aF,aG he1.le]
  refine aA ?_ he1.le
  refine (key (λj=>((1/e1:ℝ):ℂ)•∑i∈S j,(a i:ℂ)•bd (1/2) (RR (cP j) i))
   0 0 (5/Mn) (by rw[nD]) (by positivity) ?_ ?_ ?_).trans ?_
  ·intro j _;exact tF (L RR d.suppR j) _
  ·intro j b;exact hV j b (cP j) rfl _ (Or.inr rfl)
  ·intro j b
   have l:=Ah (W:=Wn Psi) (bE (G j)) (∑i∈S j,(a i:ℂ)•ps (cP j) i)
    (((1/e1:ℝ):ℂ)•∑i∈S j,(a i:ℂ)•bd (1/2) (RR (cP j) i)) Mn eta x heta 0 3
    (hE j b (cP j) rfl) (hV j b (cP j) rfl _ (Or.inr rfl)).1 ?_
   ·have h0:((1/(300*Mn):ℝ):ℂ)•(0:aT)=0:=by
     ext t;rw[bG,tR,cQ]
    rw[h0]at l
    exact l.trans (ER d.heta1 x)
   ·have e3:((1/e1:ℝ):ℂ)•∑i∈S j,(a i:ℂ)•bd (1/2) (RR (cP j) i) =
     ∑i∈S j,(a i:ℂ)•(((1/e1:ℝ):ℂ)•bd (1/2) (RR (cP j) i)):=by
     rw[yH];exact aE rfl λi _=>Af _ _ _
    rw[e3,wD m hm (S j) a _ _ (λi _=>K _ i)
     (λi _=>tF (sJ (d.suppR _ i) _) _)]
    refine BS (S j) a (ha1 j b) _ 0 3 λi _=>?_
    rw[mP]
    refine (d.ps3 _ i _).trans ?_
    rw[E.smul,aF,aG (by positivity),kA]
    have h9:=(eE he1).2 (d.WR (cP j) i)
    linarith only[h9]
  ·have e1:ww n*dd n*(5/Mn)=5*z^2*(t*t):=by
    rw[u,v,hMn,p6 hs];field_simp
   have e2:1<=t*t:=by nlinarith only[V]
   have e3:z^2<=z^2*(t*t):=le_mul_of_one_le_right (by positivity) e2
   rw[e1,y,mul_zero,d2]
   calc
    C*(z^2*300+5*z^2*(t*t))<=C*(305*(z^2*(t*t))):=
     aA (by linarith only[e3]) hC.le
    _=_:=by ring
 refine⟨S,a,hd,ha0,h4,?_,?_,?_⟩
 ·rw[y]
  have l:z^2*t/620<=eN (Wn Psi)
   (∑j∈range (dd n),if j % 2=0 then ∑i∈S j,(a i:ℂ)•X 0 i else 0):=by
   refine DA _ _ ?_ ?_
   ·refine⟨∑j∈range (dd n),if j % 2=0 then ∑i∈S j,(a i:ℂ)•FF 0 i else 0,?_⟩
    rw[<-eX,eI]
    refine aE rfl λj _=>?_
    split_ifs
    ·rw[eI]
     exact aE rfl λi _=>by rw[aY,eX,d.projF]
    ·exact eR _
   ·intro F hF
    obtain⟨F',e1,e2,e3⟩:=At E s F
    have O:=Dz h d n S a G T Z hAd I o ha0 ha1 h6 hE hd h4 z J u v y hMn F' (e1.trans hF)
    rw[e2,e3,U,<-ht]at O
    set w:=Wn Psi (bd (1/2) F)
    set H:=l2 (bd 2 F)
    have h3:305*eta*(t*w)+4*(1/t*H)=(305*w+4*H)/t:=by
     rw[p6 hs];field_simp
    rw[h3]at O
    exact EP ha O
  linarith only[l]
 ·have l:=Ag E m T hm I.monotone (dd n) S a o ha1 FF X d.projF d.suppF 3 _ (by norm_num)
   d.HF hp 0
  refine l.trans (e9 ?_)
  rw[y];ring
 ·have l:=Ag E m T hm I.monotone (dd n) S a o ha1 RR r d.projR d.suppR e1 _ he1.le
   d.HR ho s
  refine l.trans (e9 ?_)
  rw[y,U,<-ht];field_simp
theorem Bi (hA:g6 A)
 (hsg:c7 sg) (h:bQ A sg Psi):xN (eN (Wn Psi)):=by
 obtain⟨C,hC,g⟩:=D9 hA hsg h
 obtain⟨R,b⟩:=FU hA hsg h
 have hW:=eC h
 have Z:=cW R
 set K:ℝ:=620*(305*C+1) with U
 have H:0<K:=by positivity
 refine⟨K,H.le,?_⟩
 intro e he m hm x w r s hx L O M y z D B δ l
 set C1:ℝ:=C*(305+n1 R)+3 with h3
 have V:0<C1:=by positivity
 obtain⟨p,E⟩:=j0 (620*(C1+1)/δ) (vP:(1:ℝ)<2)
 have W:(1:ℝ)<=2^p:=g9 (by norm_num)
 obtain⟨ph,M0,c,h0,b⟩:=b m ![x,w] ![r,s] e (e+δ/(K+1)) (1/(2^p*2^p)) hm
  (by intro k i;fin_cases k;exacts [hx i,L i]) (by intro k i;fin_cases k;exacts [O i,M i])
  (by intro k i;fin_cases k;exacts [y i,z i]) (by intro k i;fin_cases k;exacts [D i,B i])
  he (by
   have:0<δ/(K+1):=by positivity
   linarith) (by positivity) (by rw[eE (by positivity)];nlinarith)
 obtain⟨n,P⟩:=j0 (M0*(2^p*2^p)) (vP:(1:ℝ)<2)
 obtain⟨FF,RR,ps,om,Y,al,f,Q⟩:=b (1/(2^p*2^p)*2^(n+6)) (by
  rw[kA,iB (by positivity)]
  exact P.le.trans (fU (by norm_num) (by omega)))
 obtain⟨S,a,F,ha0,t,j,G,v⟩:=g _ R _ _ _ _ _ FF RR ps om Y al f Q n p rfl
  (one_div_mul_cancel (by positivity))
 obtain⟨a',u,d⟩:=x6 ph c.injective S a (dd n) 0 F ha0 t
 obtain⟨b',q,o⟩:=x6 ph c.injective S a (dd n) 1 F ha0 t
 simp only[Matrix.cons_val_zero,Matrix.cons_val_one]at j G v
 rw[<-d x]at j
 have X:1<=√(dd n):=by
  rw[Real.one_le_sqrt];exact_mod_cast Nat.one_le_two_pow
 refine⟨((range (dd n)).biUnion S).map ⟨ph,c.injective⟩,a',b',
  λi _=>⟨(u i).1,(u i).2,(q i).1,(q i).2⟩,?_,?_,?_⟩
 ·have:0<√(dd n)*2^p:=by positivity
  linarith
 ·rw[<-d x,<-o w]at G
  set N:=eN (Wn Psi) (∑i∈((range (dd n)).biUnion S).map ⟨ph,c.injective⟩,(a' i:ℂ)•x i)
  rw[kS l]at E
  have J:(C1+1)*√(dd n)*620<=δ*(√(dd n)*2^p):=by
   nlinarith[aC E.le (aQ (dd n))]
  have I:=aA j l.le
  nlinarith
 ·rw[<-d r,<-o s]at v
  set N:=eN (Wn Psi) (∑i∈((range (dd n)).biUnion S).map ⟨ph,c.injective⟩,(a' i:ℂ)•x i)
  have T:0<=N:=aQ _
  have J:0<=(e+δ/(K+1))*(305*C+1):=by positivity
  refine v.trans ((aA j J).trans ?_)
  have I:(e+δ/(K+1))*K<=K*e+δ:=by
   have:δ/(K+1)*K<=δ:=by
    rw[eO,dF (by positivity)];nlinarith
   linarith
  calc
   _=(e+δ/(K+1))*K*N:=by rw[U];ring
   _<=_:=aC I T
end
end OMA.S_mo_410120.HI
open OMA.S_mo_410120.HI in
theorem OMA.solution : type_of% @OMA.S_mo_410120.main := by
 obtain⟨A,hA⟩:=DE
 obtain⟨sg,hsg⟩:=zE
 obtain⟨Psi,h⟩:=CN A sg hsg
 obtain⟨E,i1,i2,i3,j,P,b,a⟩:=Bg (Wn Psi) (eC h)
 exact AH (eN (Wn Psi)) j P b a (Bi hA hsg h)
