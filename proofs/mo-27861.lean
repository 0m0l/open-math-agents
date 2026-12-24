import OMAStatements.S_mo_27861
import Mathlib

open Abelianization renaming of->GY,lift_apply_of->JA,lift->Kv
open AddCommGroup renaming zmodModule->B6,equiv_directSum_zmod_of_finite->HR
open AddHom renaming coe_mk->GQ
open AddMonoidHom renaming toMultiplicativeRight->IV,toZModLinearMapEquiv->I7
open Additive renaming ofMul->AR,toMul->DM
open Classical renaming not_imp->KC
open CommGroup renaming equiv_prod_multiplicative_zmod_of_finite->Ex
open Commute renaming refl->Dx,one_right->FI,one_left->Jd,inv_right_iff->Kd,pow_pow_self->Kk
open ConjAct renaming toConjAct->CR,fixedPoints_eq_center->Gn
open DFunLike renaming congr_fun->Aw,coe_injective->Cu
open DirectSum renaming addEquivProd->J9
open Eq renaming trans->KH
open Equiv renaming subtypeEquivRight->FF,ofBijective->I4
open Equiv.Perm renaming exists_fixed_point_of_prime'->It,mul_apply->Kl
open Finite renaming of_injective->BH,one_lt_card_iff_nontrivial->B5,injective_iff_surjective->Ce,surjective_of_injective->CJ,one_lt_card->CM,of_equiv->HB
open Finset renaming sum_add_distrib->AP,sum_sub_distrib->Bu,mem_filter->Da,smul_sum->Dd,sum_congr->EC,mem_univ->Fg,sum_const->FX,card_univ->F3,range->Gh,univ->HM,prod_congr->IS,mem_erase->Jh,mem_range->Ji
open Fintype renaming ofFinite->Dk,card->Dz,card_multiplicative->GE,card_unit->IW,card_pos->Jj
open Function renaming Injective->Ap,Surjective->Av,Bijective->ET,injective_id->Kc
open Group renaming IsNilpotent->Ao,normalizerCondition_of_isNilpotent->BI,nilpotent_of_surjective->CO,nilpotent_of_mulEquiv->Ef,mem_conjugatesOfSet_iff->Gm,isNilpotent_congr->Hx
open Inhabited renaming default->Cj
open Inv renaming inv->KL
open IsCoatomic renaming eq_top_or_exists_le_coatom->Bt
open IsCyclic renaming card_mulAut->C3,exists_generator->DR,exists_zpow_surjective->DT,isMulCommutative->Fj,exists_ofOrder_eq_natCard->FK,exists_monoid_generator->F6
open IsMulCommutative renaming of_comm->Hd
open IsPGroup renaming of_card_dvd_pow->EG,iff_card->EV,of_card->Hm,iff_orderOf->Il,coprime_card_of_ne->JJ,of_subsingleton->J1,disjoint_of_ne->J5
open LinearMap renaming range->AL,mem_ker->Bf,ker->BJ,comp_apply->DZ,smul_apply->Ev,ker_eq_bot->Ew,sum_apply->EK,finrank_le_finrank_of_injective->E5,coe_mk->FZ,injective_iff_surjective_of_finrank_eq_finrank->Gx,mem_range_self->Hk,pi->Ho,proj->H7,exists_leftInverse_of_injective->Ib,add_apply->Ix,single->Jr,finrank_range_of_inj->Jv,sum_single_apply->JO,codRestrict->Kh,congr_fun->Ku,ext->KN,id->KQ
open Module renaming natCard_eq_pow_finrank->Bd,finrank->BP,finBasis->D0,finrank_pi_fintype->Fk,finrank_pos->IQ,Finite->JP
open Module.Finite renaming of_finite->Hy
open Module.Projective renaming exists_dual_ne_zero->IC
open MonoidHom renaming mem_ker->Au,ext->A7,comp_apply->Br,mul_apply->B8,pow_apply->CP,isMulCommutative_of_isCyclic_of_ker_le_center->CX,inv_apply->Dc,range_eq_top->Dy,fst->DB,ker_eq_bot_iff->DY,noncommCoprod_range->D6,mk'->Eo,snd->Ep,toAdditive->Eu,inl->EO,map_zpowers->EY,zpow_apply->Gc,mulSingle->Gp,id->Hg,map_closure->HW,inr->Io,ker->Ip,ofInjective->Ke,range_comp->Km,one_apply->Kr,comap_ker->Kt,id_apply->Kx
open MulAction renaming fixedPoints->H6
open MulAut renaming conj->Ac,mul_apply->Aq,conj_apply->As,conjNormal->AN,one_apply->AY,apply_inv_self->BA,conjNormal_apply->B7,congr->Cn,inv_apply_self->Ei
open MulDistribMulAction renaming smul_one->Gs
open MulEquiv renaming ext->Ay,ofBijective->A9,refl->BL,prodCongr->BN,piCongrRight->Ej,apply_symm_apply->G3,subgroupCongr->HJ,prodComm->IU,piMultiplicative->JQ,coe_toMonoidHom->JV,map_eq_one_iff->J4,toAdditive->Kq,uniqueProd->Ks,prodAssoc->Ky,ofUnique->KD,piUnique->KE
open MulMemClass renaming mul_mem->Kg
open Multiplicative renaming ofAdd->Cs,toAdd->Gd,ext->KA
open Nat renaming card->Aa,card_le_card_of_injective->Ar,prime_of_mem_primeFactors->AF,card_pos->AO,card_zpowers->AZ,card_congr->A3,le_of_mul_le_mul_left->A8,card_prod->Bh,card_zmod->Bj,le_of_mul_le_mul_right->Bl,succ->Bn,zero->Bo,mul_le_mul_right->Bp,mul_le_mul_left->Bw,bijective_iff_injective_and_card->BF,log->BZ,eq_of_mul_eq_mul_right->B2,eq_one_of_dvd_coprimes->B3,le_log_of_pow_le->Cd,card_fun->Ci,eq_of_mul_eq_mul_left->Cq,pow_le_pow_right->Cr,exists_eq_succ_of_ne_zero->CN,prime_dvd_prime_iff_eq->C4,mul_comm->Di,card_eq_fintype_card->Dn,card_eq_two_iff'->Ds,dvd_of_mem_primeFactors->Dv,dvd_prime->DC,pow_le_pow_iff_right->DW,card_fin->Eh,prime_two->Es,log_mono_right->ES,mul_le_mul->EX,totient_prime_pow_succ->Fc,bijective_iff_surjective_and_card->Fm,coprime_primes->Fq,sSup_mem->Fx,one_le_iff_ne_zero->FM,log_pow->FO,cast_succ->FV,add_comm->Ga,not_even_iff_odd->Gg,card_le_card_of_surjective->Gk,zero_le->Gz,Prime->GF,mul_lt_mul_of_pos_left->GJ,le_of_dvd->GK,coprime_prod_right_iff->GR,card_eq_one_iff_unique->GW,pow_lt_pow_iff_right->G6,minFac_prime->Hl,sInf_mem->Hr,mul_div_cancel_left->Hs,le_mul_of_pos_right->Ht,pow_le_pow_iff_left->Hu,le_self_pow->Hz,le_mul_of_pos_left->HI,coprime_pow_primes->HN,minFac_dvd->HZ,totient_lt->H3,card_sigma->H9,pow_lt_pow_right->Ic,mul_assoc->In,mul_left_cancel->Iu,pos_of_ne_zero->IE,sub_add_cancel->IF,succ_le_of_lt->IR,dvd_prime_pow->IX,Coprime->I5,sInf_le->Jb,le_induction->Jk,card_pos_iff->Js,lt_or_ge->JT,mul_one->J7,dvd_one->J8,card_pi->Ka,ModEq->KB
open Ne renaming symm->Kb
open Nontrivial renaming of_not_isCyclic->GV
open OneMemClass renaming one_mem->El
open Or renaming inl->IG,inr->JU
open Pi renaming mulSingle->BT,zero_apply->CF,evalMonoidHom->DF,mulSingle_eq_of_ne->Em,mul_apply->EE,one_apply->Fp,smul_apply->FU,add_apply->Ge,pow_apply->Gf,mulSingle_mul->Hh,mulSingle_eq_same->Ii,single->JF,sub_apply->JX
open Prod renaming ext->Bq,fst->EU,snd->FW,fst_mul->JY,snd_mul->JZ
open Prod.mk renaming inj->FL
open Quotient renaming out->IK,out_eq'->KJ
open QuotientGroup renaming mk'->Af,eq_one_iff->Ai,mk'_surjective->Al,subgroup_eq_top_of_subsingleton->AQ,ker_mk'->BM,mk_surjective->BX,lift->Cv,le_comap_mk'->CI,eq->DG,mk->Ea,comap_map_mk'->Eg,mk_pow->Ey,mk'_eq_mk'->EH,quotientKerEquivOfSurjective->E0,mk_mul_of_mem->E9,quotientKerEquivRange->FB,mk'_apply->FE,eq_iff_div_mem->Gw,quotientInfEquivProdNormalizerQuotient->GS,lift_surjective_of_surjective->HS,map->I3,injective_lift_iff->Jo,mk_out_eq_mul->JI,map_mk'_self->JM,mk_mul->Kp
open RingHom renaming id_apply->F0
open SMulCommClass renaming smul_comm->JE
open SemidirectProduct renaming ext->A5,left->DA,right->D7,equivProd->Fa,rightHom_surjective->Gr,inr_injective->GU,inr->GZ,inl->Hn,mulEquivSubgroup->Jp,inl_injective->JN,rightHom->J2
open Set renaming not_subset->FA,mem_insert_iff->GG,toFinite->IJ,range_nonempty->IL,mem_range_self->IM,mem_ofPred_eq->IY,mem_setOf_eq->Jl,range->JG
open Set.Subset renaming antisymm->Gq
open SetLike renaming mem_coe->HC,exists_of_lt->Ij,not_le_iff_exists->JR
open Sigma renaming mk->KG
open Subgroup renaming center->Ae,mem_center_iff->Ah,centralizer->Am,zpowers->At,mem_centralizer_singleton_iff->AA,mem_centralizer_iff->AC,eq_of_le_of_card_ge->AH,characteristic_iff_le_comap->AM,upperCentralSeries->AT,mem_zpowers->AU,mem_zpowers_iff->A2,zpowers_le->Ba,card_map_of_injective->Bs,mem_top->By,card_le_of_le->BK,mem_bot->BR,mem_upperCentralSeries_succ_iff->BY,index_mul_card->B0,le_centralizer_iff->B4,mem_sup_left->Co,coe_mul->Cz,index_ker->CB,upperCentralSeries_one->CD,mem_map_of_mem->CE,relIndex_eq_one->CK,normalClosure->CS,relIndex_sup_right->CY,normalClosure_le_normal->CZ,mem_sup_of_normal_right->C2,commutator_top_left_le_iff->C5,eq_bot_of_card_eq->Dh,card_eq_card_quotient_mul_card_subgroup->Dl,mem_sup_right->Do,nontrivial_iff_ne_bot->Dp,map_eq_bot_iff->Dt,commutator_mono->Dw,commutator_le->DD,subset_closure->DL,relIndex_mul_relIndex->DO,center_le_centralizer->DP,centralizer_le->DQ,centralizer_le_normalizer->DS,card_dvd_of_le->D5,isCoatom_comap_of_surjective->D9,coe_pow->Eb,normalizer->Ec,closure_le->Ed,mem_sup_of_normal_left->Ee,closure->Ek,index_eq_one->En,range_subtype->Er,normal_of_index_eq_minFac_card->Ez,le_normalClosure->ED,map_comap_eq_self_of_surjective->EL,map_lowerCentralSeries->EM,closure_induction->Fb,coe_one->Fe,mul_injective_of_disjoint->Ff,commutator_mem_commutator->Fh,map_commutator->Fl,mem_iInf->Fn,inclusion->Fo,commutator_eq_bot_iff_le_centralizer->Fr,relIndex_ker->Fs,lowerCentralSeries_antitone->Ft,coe_mul_of_left_le_normalizer_right->Fz,disjoint_def->FN,upperCentralSeries_mono->F4,upperCentralSeries_zero->F5,inclusion_injective->Gu,map_mono->Gv,mem_normalizer_iff->GC,card_le_card_group->GD,one_lt_card_iff_ne_bot->GI,center_eq_top_iff->G0,characteristic_iff_map_eq->G5,relIndex_le_of_le_right->Hw,commutator_upperCentralSeries_top_le->HG,map_normalClosure->HQ,normalizer_eq_top_iff->HV,map_top_of_surjective->HX,nilpotent_iff_lowerCentralSeries->Ia,card_top->Ig,comap_mono->Ih,center_prod->Im,mem_map->Iq,subgroupOfEquivOfLe->Iw,isNilpotent_of_ker_le_center->IB,relIndex_mul_index->IN,index_comap_of_surjective->I0,relIndex_bot_left->I1,mul_mem_sup->I6,isMulCommutative_closure->I9,coe_map->Jf,index_ne_zero_of_finite->Jm,lowerCentralSeries_mono->Jn,centralizer_univ->Jq,centerCongr->Ju,mul_mem_cancel_left->Jy,mem_subgroupOf->Jz,pow_exponent_eq_one->JC,le_normalizer->JK,index_eq_card->JL,card_bot->JW,comap_map_eq->Kf,eq_top_iff'->Kn,orderOf_coe->Ko,orderOf_mk->Kw,prodEquiv->Kz,topEquiv->KF,map_sup->KI,ext->KO,map->KP
open Subgroup.FiniteIndex renaming index_ne_zero->JS
open Subgroup.Normal renaming commutator_le_of_self_sup_commutative_eq_top->Gj,map->Gl,conj_mem->Hi
open Subgroup.NormalizerCondition renaming normal_of_coatom->Dj
open Subgroup.upperCentralSeries renaming map->C7
open Submodule renaming eq_of_le_of_finrank_eq->EJ,finrank_mono->FQ,mkQ_apply->IA,nontrivial_iff_ne_bot->Jt,span_induction->J3,subset_span->Kj,span->KM
open Submodule.Quotient renaming mk_eq_zero->Go
open Submonoid renaming mem_powers_iff->Hj
open Subsingleton renaming elim->Cm
open Subtype renaming ext->Ad,val->Az,ext_iff->HA,coe_injective->H4,val_injective->Ki,val_inj->KK
open Sylow renaming exists_subgroup_card_pow_prime->Fw,mapSurjective->Iz
open WellFoundedGT renaming induction->J6
open ZMod renaming natCast_zmod_val->DN,val_zero->EQ,val_one->Gi,natCast_eq_natCast_iff->GH,val_one''->H5,pow_card_pow->IZ,card->JH,val_add->J0
alias Ag:=map_mul
alias Aj:=congrArg
alias Ak:=mul_assoc
alias An:=mul_inv_eq_iff_eq_mul
alias Ax:=mul_inv_cancel_right
alias AB:=map_one
alias AD:=mul_one
alias AE:=map_pow
alias AG:=map_inv
alias AI:=not_subsingleton_iff_nontrivial
alias AJ:=commutatorElement_eq_one_iff_mul_comm
alias AK:=one_mul
alias AS:=orderOf_dvd_iff_pow_eq_one
alias AV:=exists_prime_orderOf_dvd_card'
alias AW:=congrFun
alias AX:=mul_inv_cancel
alias A0:=mul_inv_cancel_left
alias A1:=le_antisymm
alias A4:=orderOf_dvd_of_pow_eq_one
alias A6:=pow_succ'
alias Bb:=orderOf_eq_prime_iff
alias Bc:=le_sup_right
alias Be:=mem_zpowers_of_prime_card
alias Bg:=mul_right_cancel
alias Bi:=funext
alias Bk:=le_rfl
alias Bm:=inv_mul_cancel
alias Bv:=isCyclic_iff_exists_zpowers_eq_top
alias Bx:=mul_left_cancel
alias Bz:=inf_le_left
alias BB:=injective_iff_map_eq_one
alias BC:=setLike_mul_comm
alias BD:=pow_card_eq_one'
alias BE:=sup_le
alias BO:=pow_one
alias BQ:=le_sup_left
alias BS:=orderOf_eq_prime
alias BU:=mul_comm
alias BV:=pow_succ
alias BW:=map_add
alias B1:=lt_of_le_of_ne
alias B9:=orderOf_dvd_natCard
alias Ca:=add_zero
alias Cc:=pow_zero
alias Cf:=dvd_pow_self
alias Cg:=map_zpow
alias Ch:=frattini_le_coatom
alias Ck:=inv_mul_cancel_left
alias Cl:=orderOf_pow_orderOf_div
alias Ct:=mul_inv_rev
alias Cw:=mul_inv_eq_one
alias Cx:=add_smul
alias Cy:=map_smul
alias CA:=map_commutatorElement
alias CH:=orderOf_dvd_of_mem_zpowers
alias CL:=orderOf_eq_one_iff
alias CQ:=pow_le_pow_right₀
alias CT:=inv_inv
alias CV:=inf_le_right
alias CW:=add_left_cancel
alias C6:=mem_powers_iff_mem_zpowers
alias C8:=map_div
alias C9:=isCyclic_of_prime_card
alias Db:=zero_add
alias De:=monoidHomOfForallMemZpowers_apply_gen
alias Df:=orderOf_eq_card_of_forall_mem_zpowers
alias Dg:=mul_eq_one_iff_inv_eq
alias Dm:=sup_le_sup_right
alias Dq:=inv_mul_eq_one
alias Dr:=pow_add
alias Du:=map_zero
alias DE:=eq_top_iff
alias DH:=commutatorElement_def
alias DI:=div_mul_cancel
alias DJ:=inv_one
alias DK:=pow_mul
alias DU:=not_nontrivial_iff_subsingleton
alias DV:=add_eq_left
alias DX:=inv_mul_cancel_right
alias D1:=dvd_of_eq
alias D3:=exists_ne
alias D4:=conj_eq_commutatorElement_mul
alias D8:=commutatorElement_mul_left_eq_conj_mul
alias Et:=add_sub_cancel_right
alias EA:=one_pow
alias EB:=map_sub
alias EI:=isCyclic_of_subsingleton
alias EN:=trivial
alias EP:=pow_pos
alias ER:=div_self'
alias EW:=eq_comm
alias EZ:=pow_le_pow_iff_right₀
alias E1:=isCyclic_of_injective
alias E3:=le_top
alias E4:=sup_eq_right
alias Fd:=orderOf_pos
alias Fi:=orderOf_map_dvd
alias Fu:=pow_orderOf_eq_one
alias Fv:=mem_powers_of_prime_card
alias Fy:=div_eq_one
alias FC:=eq_bot_iff
alias FD:=lt_of_lt_of_le
alias FH:=eq_sub_iff_add_eq
alias FJ:=isPGroup_iff_exists_pow_pow_eq_one
alias FR:=dvd_mul_right
alias FT:=mul_right_inj
alias FY:=one_smul
alias F7:=le_trans
alias F8:=map_sum
alias F9:=commutatorElement_inv
alias Gb:=isMulCommutative_iff
alias Gt:=inv_pow
alias Gy:=le_csSup
alias GA:=pow_dvd_pow
alias GB:=mul_eq_left
alias GM:=mul_left_comm
alias GN:=sub_right_inj
alias GX:=div_eq_iff_eq_mul
alias G1:=lt_top_iff_ne_top
alias G4:=injective_iff_map_eq_zero
alias G7:=add_sub_add_right_eq_sub
alias G8:=div_div_div_cancel_right
alias G9:=mul_mul_mul_comm
alias Ha:=one_zpow
alias Hb:=sub_left_inj
alias Hc:=zpow_mul
alias He:=add_comm
alias Hf:=zpow_natCast
alias Hp:=le_total
alias Hq:=le_inf
alias Hv:=mul_div_mul_left_eq_div
alias HK:=toMul_nsmul
alias HL:=lt_mul_of_one_lt_right
alias HO:=isOfFinOrder_of_finite
alias HP:=orderOf_one
alias HT:=dvd_rfl
alias HU:=mul_pow
alias HY:=pow_lt_pow_iff_right₀
alias H8:=lt_of_le_of_lt
alias Ie:=zpow_add
alias If:=mul_div_cancel_right
alias Ik:=pow_eq_pow_iff_modEq
alias Ir:=toAdd_eq_zero
alias Iv:=mul_div_cancel_left
alias Iy:=pow_eq_pow_of_modEq
alias ID:=if_neg
alias IH:=div_left_injective
alias IP:=orderOf_pow_of_dvd
alias IT:=sub_eq_iff_eq_add
alias I2:=orderOf_injective
alias I8:=one_ne_zero
alias Ja:=inf_eq_left
alias Jc:=div_mul_div_comm
alias Je:=isConj_one_right
alias Jg:=even_iff_two_dvd
alias Jw:=bot_ne_top
alias Jx:=div_one
namespace MO27861Skel
open OMA.S_mo_27861
def Qi (G:Type) [Group G]:Prop:=
 Finite G∧IsEmpty (MulAut G≃*G)∧
  ∃n:ℕ,2≤n∧
   letI:=(tower G n).2
   Nonempty ((tower G n).1≃*G)
def Qk (K:Type) [Group K]:Prop:=
 Ae K= ⊥ ∧Av (Ac:K→*MulAut K)
def QaM (G K N:Type) [Group G] [Group K] [Group N]:Prop:=
 Nonempty (G≃*K×N)∧Qk K∧Ao N
namespace PG
namespace NilReduction
variable {G H:Type} [Group G] [Group H]
abbrev Qf (G:Type) [Group G] (i:ℕ):=(tower G i).1
local instance levelGroup (G:Type) [Group G] (i:ℕ):Group (Qf G i):=
 (tower G i).2
theorem QcN (e:G≃*H) (i:ℕ):Nonempty (Qf G i≃*Qf H i):=by
 induction i with
 |zero=>exact⟨e⟩
 |succ i ih=>
  obtain⟨f⟩:=ih
  exact⟨MulAut.congr f⟩
theorem QgP (G:Type) [Group G] (i j:ℕ):
  Nonempty (Qf G (i+j)≃*Qf (Qf G i) j):=by
 induction j with
 |zero=>exact⟨MulEquiv.refl _⟩
 |succ j ih=>
  obtain⟨f⟩:=ih
  exact⟨MulAut.congr f⟩
theorem QeL (G:Type) [Group G] (i:ℕ):
  Nonempty (Qf G (i+1)≃*Qf (MulAut G) i):=by
 rw[Ga]
 exact QgP G 1 i
theorem Qe9 (hc : Qi G) : Qi (MulAut G) := by
  obtain ⟨hf, hem, n, hn, ⟨e⟩⟩ := hc
  obtain ⟨s⟩ := QeL G n
  refine ⟨inferInstance, ⟨fun a => ?_⟩, n, hn, ⟨s.symm.trans (MulAut.congr e)⟩⟩
  have aux : ∀ m : ℕ, 1 ≤ m → Nonempty (MulAut (Qf G m) ≃* Qf G m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro _
      cases m with
      | zero => exact ⟨a⟩
      | succ m =>
        obtain ⟨f⟩ := ih (Nat.succ_pos _)
        exact ⟨MulAut.congr f⟩
  obtain ⟨f⟩ := aux n (by omega)
  exact hem.false (((MulAut.congr e).symm.trans f).trans e)
theorem QN (hc:Qi G) (i:ℕ):Qi (Qf G i):=by
 induction i with
 |zero=>exact hc
 |succ i ih=>exact Qe9 ih
theorem QhT (h:Ao (MulAut G)):Ao G:=by
 apply IB (Ac:G→*MulAut G)
 intro x hx
 apply Ah.mpr
 intro y
 have hxy:x*y*x⁻¹=y:=
  Aw (Au.mp hx) y
 exact(An.mp hxy).symm
theorem Qgd (G:Type) [Group G] (n:ℕ)
  (h:Group.IsNilpotent (Qf G n)):Group.IsNilpotent G:=by
 induction n with
 |zero=>exact h
 |succ n ih=>exact ih (QhT (G:=Qf G n) h)
theorem Qcp (hc:Qi G) (h:Group.IsNilpotent G) (i:ℕ):
  Group.IsNilpotent (Qf G i):=by
 induction i with
 |zero=>exact h
 |succ i ih=>
  obtain⟨_,_,n,hn,⟨e⟩⟩:=QN hc i
  obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain⟨s⟩:=QeL (Qf G i) m
  exact Qgd (MulAut (Qf G i)) m
   ((Group.isNilpotent_congr (e.symm.trans s)).mp ih)
section Separation
open Subgroup
variable {p q:ℕ} [hp:Fact p.Prime] [Finite G]
theorem QU [Nontrivial G] (hg:IsPGroup p G) (hh:Aa H=p):
  ∃f:G→*H,Av f:=by
 obtain⟨n,hn,he⟩:=hg.nontrivial_iff_card.mp (inferInstance:Nontrivial G)
 obtain⟨m,rfl⟩:=CN hn.ne'
 obtain⟨L,hL⟩:=Fw (G:=G) p (n:=m)
  (by rw[he,BV];exact FR _ _)
 have hi:L.index=p:=by
  apply B2 (AO (α:=L))
  rw[L.index_mul_card,hL,he,BV,Di]
 have hmin:=Hl (CM (α:=G)).ne'
 have heq:=(C4 hmin hp.out).mp
  (hmin.dvd_of_dvd_pow (show(Aa G).minFac∣p^(m+1) by
   exact(HZ (Aa G)).trans (D1 he)))
 have:L.Normal:=Ez (hi.trans heq.symm)
 let e:=mulEquivOfPrimeCardEq (G:=G⧸L) (L.index_eq_card.symm.trans hi) hh
 exact⟨e.toMonoidHom.comp (Af L),
  e.surjective.comp (Al L)⟩
theorem QgO [Ao G] [hq:Fact q.Prime] (hne:p≠q)
  {x y:G} (hx:x^p=1) (hy: ∃k:ℕ,y^q^k=1):Commute x y:=by
 obtain⟨k,hk⟩:=hy
 have hx':IsPGroup p (At x):=EG (n:=1)
  (by rw[AZ,BO];exact A4 hx)
 have hy':IsPGroup q (At y):=EG (n:=k)
  (by rw[AZ];exact A4 hk)
 obtain⟨P,hP⟩:=hx'.exists_le_sylow
 obtain⟨Q,hQ⟩:=hy'.exists_le_sylow
 exact commute_of_normal_of_disjoint _ _ (show P.Normal from inferInstance)
  (show Q.Normal from inferInstance)
  (J5 p q hne _ _ P.isPGroup' Q.isPGroup')
  x y (hP (AU _)) (hQ (AU _))
omit [Finite G] in
theorem Qdh (a:MulAut G) {x z:G} (h:a x=x*z) (hz:a z=z) (n:ℕ):
  (a^n) x=x*z^n:=by
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[pow_succ',MulAut.mul_apply,ih,map_mul,h,map_pow,hz,mul_assoc, ←pow_succ']
omit hp [Finite G] in
theorem Qiz (f:G→*G) (h: ∀x,f x∈Ae G) (hk: ∀x,f (f x)=1)
  (ht: ∀x,f x^p=1):
  ∃a:MulAut G,a^p=1∧ ∀x,a x=x*f x:=by
 let a:MulAut G:=
  {toFun:=fun x=>x*f x
   invFun:=fun x=>x/f x
   left_inv:=by intro x;simp[hk]
   right_inv:=by intro x;simp[hk]
   map_mul':=by
    intro x y
    rw[Ag,Ak,Ak, ←Ak y,Ah.mp (h x) y,
     Ak]}
 refine⟨a,Ay fun x=>?_,fun _=>rfl⟩
 have hz:a (f x)=f x:=by change f x*f (f x)=_;rw[hk,AD]
 rw[Qdh a (x:=x) rfl hz,ht,AD,AY]
variable [Ao (MulAut G)] [hq:Fact q.Prime]
theorem QeM (hg:IsPGroup p G) (hne:q≠p) (a:MulAut G) (ha:a^q=1)
  {z:G} (hz:orderOf z=p) (hc:z∈Ae G) (D:Subgroup G) [D.Normal]
  (hd:D≠ ⊤) (hzd:z∈D) (had:p=2∨ ∀x,x⁻¹*a x∈D):a z=z:=by
 have:Nontrivial (G⧸D):=AI.mp
  (fun h=>hd (AQ D h))
 have hcard:=(AZ z).trans hz
 obtain⟨u,hu⟩:=QU (hg.to_quotient D) hcard
 let v:=u.comp (Af D)
 let f:=(At z).subtype.comp v
 have fmem (x:G):f x∈At z:=(v x).property
 have fk (x:G) (hx:x∈D):f x=1:=by
  have hx':Af D x=1:=(Ai x).mpr hx
  change (At z).subtype (u (Af D x))=1
  rw[hx',AB,AB]
 obtain⟨b,hb,hbx⟩:=Qiz f (fun x=>Ba.mpr hc (fmem x))
  (fun x=>fk _ (Ba.mpr hzd (fmem x)))
  (p:=p) (fun x=>AS.mp
   ((CH (fmem x)).trans (D1 hz)))
 have hcomm:=QgO hne ha ⟨1,by simpa using hb⟩
 obtain⟨x,hx⟩:=(hu.comp (Al D)) ⟨z,AU _⟩
 have hx':f x=z:=Aj Az hx
 have eq:=Aw hcomm.eq x
 simp only[Aq,hbx,Ag,FT] at eq
 rw[hx'] at eq
 rcases had with h2|had
 ·have hz1:=(Bb.mp hz).2
  have huq:=(Ds (1:At z)).mp (hcard.trans h2)
  have ha1:f (a x)≠1:=eq▸(a.map_ne_one_iff.mpr hz1)
  exact eq.trans (Aj Az (huq.unique (y₁:=v (a x))
   (y₂:=⟨z,AU z⟩) (fun h=>ha1 (Aj Az h))
   (fun h=>hz1 (Aj Az h))))
 ·have e:=fk _ (had x)
  rw[Ag,AG,hx',Dq] at e
  exact eq.trans e.symm
theorem QaG (hg:IsPGroup p G) (hne:q≠p)
  (a:MulAut G) (ha:a^q=1) (x:G):x⁻¹*a x∈Ae G:=by
 obtain⟨k,hk⟩:=hg x
 have hx:(Ac x)^p^k=1:=by rw[←AE,hk,AB]
 have comm:=QgO hne ha ⟨k,hx⟩
 have ce:Ac (a x)=Ac x:=by
  apply Ay
  intro y
  obtain⟨w,rfl⟩:=a.surjective y
  simpa only[Aq,As,Ag,AG] using
   Aw comm.eq w
 have one:Ac (x⁻¹*a x)=1:=by rw[Ag,AG,ce,Bm]
 exact Ah.mpr fun y=>
  (An.mp (show(x⁻¹*a x) *y* (x⁻¹*a x)⁻¹=y from
   Aw one y)).symm
theorem QiY (hg:IsPGroup p G) (hne:q≠p)
  (a:MulAut G) (ha:a^q=1) (hn: ¬IsCyclic G)
  (hd:p=2∨ ∃D:Subgroup G,D.Normal∧D≠ ⊤ ∧ ∀x,x⁻¹*a x∈D):a=1:=by
 apply Ay
 intro x
 change a x=x
 by_contra hx
 let d:=x⁻¹*a x
 have hd1:d≠1:=fun h=>hx (Dq.mp h).symm
 have hc:d∈Ae G:=QaG hg hne a ha x
 let k:=orderOf d/p
 let z:=d^k
 have hz:orderOf z=p:=Cl
  (hg.isOfFinOrder hp.out.ne_zero d).orderOf_pos.ne' (hg.dvd_orderOf hd1)
 have hzc:z∈Ae G:=(Ae G).pow_mem hc k
 have hfix:a z=z:=by
  rcases hd with h2|⟨D,hD,hdt,had⟩
  ·have:(At z).Normal:=by
    constructor
    intro y hy w
    rw[Ah.mp (Ba.mpr hzc hy) w,Ak,AX,AD]
    exact hy
   exact QeM hg hne a ha hz hzc _ (fun h=>
    hn (Bv.mpr ⟨z,h⟩)) (AU _) (.inl h2)
  ·exact QeM hg hne a ha hz hzc D hdt (D.pow_mem (had x) k) (.inr had)
 have hmove:a (x^k)=x^k*z:=by
  have hxd:Commute x d:=Ah.mp hc x
  rw[AE,show a x=x*d by simp[d],hxd.mul_pow]
 have eq:=Qdh a hmove hfix q
 rw[ha,AY,EW,GB] at eq
 exact hne ((C4 hp.out hq.out).mp
  (hz▸A4 eq)).symm
theorem Qen {A:Type} [CommGroup A] [Finite A] [Ao (MulAut A)]
  (hg:IsPGroup p A) (hp2:p≠2):IsCyclic A:=by
 classical
 by_contra hn
 have:Nontrivial A:=GV hn
 obtain⟨ι,_,n,hn',⟨e⟩⟩:=Ex A
 obtain⟨x,hx⟩:=D3 (1:A)
 obtain⟨i,hi⟩: ∃i,e x i≠1:=by
  by_contra! h
  exact hx (e.map_eq_one_iff.mp (Bi h))
 let u:=(DF (fun j=>Multiplicative (ZMod (n j))) i).comp e.toMonoidHom
 let v:=e.symm.toMonoidHom.comp (Gp
  (f:=fun j=>Multiplicative (ZMod (n j))) i)
 have uv (y:Multiplicative (ZMod (n i))):u (v y)=y:=by simp[u,v]
 let t (y:A):=v (u y)^2*y⁻¹
 have ut (y:A):u (t y)=u y:=by simp[t,uv,sq,Ak]
 have tt (y:A):t (t y)=y:=by
  change v (u (t y))^2* (t y)⁻¹=_
  rw[ut]
  simp[t,BU,GM]
 let a:MulAut A:=
  {toFun:=t
   invFun:=t
   left_inv:=tt
   right_inv:=tt
   map_mul':=by intro y z;simp[t,HU,BU,GM,Ak]}
 have ha:a^2=1:=by
  rw[sq]
  exact Ay tt
 have hd:u.ker≠ ⊤ :=fun h=>hi (Au.mp
  (show x∈u.ker by rw[h];trivial))
 have hnil:a=1:=QiY hg hp2.symm a ha hn (.inr ⟨u.ker,inferInstance,hd,by
  intro y
  apply Au.mpr
  rw[Ag,AG,show u (a y)=u y from ut y,Bm]⟩)
 apply hn
 apply E1 u
 apply(DY u).mp
 apply FC.mpr
 intro y hy
 have ht:v (u y)^2*y⁻¹=y:=Aw hnil y
 rw[Au.mp hy,AB,EA,AK] at ht
 have hy2:y^2=1:=by rw[sq];simpa only[ht] using Bm y
 exact BR.mpr (CL.mp (B3
  (hg.orderOf_coprime ((Fq hp.out Es).mpr hp2) y)
  HT (A4 hy2)))
theorem Qdg (hg:IsPGroup p G) (hp2:p≠2) (hn: ¬IsCyclic G):
  ¬IsMulCommutative G:=by
 intro h
 let:CommGroup G:={‹Group G›with mul_comm:=h.is_comm.comm}
 exact hn (Qen hg hp2)
theorem Qaz (hg:IsPGroup p G) (hn: ¬IsCyclic G):IsPGroup p (MulAut G):=by
 apply(isPGroup_iff_primeFactors_card_subset hp.out.ne_zero).mpr
 intro r hr
 have hpr:=AF hr
 have:Fact r.Prime:=⟨hpr⟩
 by_cases hne:r=p
 ·exact hne.symm▸hp.out.mem_primeFactors_self
 obtain⟨a,ha⟩:=AV r (Dv hr)
 obtain⟨ap,an⟩:=Bb.mp ha
 refine(an (QiY hg hne a ap hn ?_)).elim
 by_cases h2:p=2
 ·exact .inl h2
 exact .inr ⟨Ae G,inferInstance,
  fun h=>Qdg hg h2 hn (G0.mp h),
  QaG hg hne a ap⟩
theorem Qbw (hg:IsPGroup p G) (hp2:p≠2) (hn: ¬IsCyclic G):
  ¬IsCyclic (MulAut G):=by
 intro hc
 apply Qdg hg hp2 hn
 apply CX (Ac:G→*MulAut G)
 intro x hx
 exact Ah.mpr fun y=>
  (An.mp (show x*y*x⁻¹=y from
   Aw (Au.mp hx) y)).symm
end Separation
end NilReduction
open Subgroup
def Qa (p:ℕ) {P:Type} [Group P] (H:Subgroup P):Prop:=
 (∀x∈H, ∀y∈H,x*y=y*x)∧ ∀x∈H,x^p=1
noncomputable def Qu (p:ℕ) (P:Type) [Group P]:ℕ:=
 sSup {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}
def Qe (p:ℕ) {P:Type} [Group P] (M:Subgroup P):Prop:=
 Qa p M∧Aa M=p^Qu p P
noncomputable def Qp (p : ℕ) {P : Type} [Group P] (M : Subgroup P) : ℕ :=
  BZ p (Aa ↥⁅CS (M : Set P), CS (M : Set P)⁆)
noncomputable def Qcc (p:ℕ) (P:Type) [Group P]:ℕ:=
 sInf {c:ℕ| ∃M:Subgroup P,Qe p M∧Qp p M=c}
noncomputable def Qf0 (P:Type) [Group P]:ℕ:=Monoid.exponent (Ae P)
noncomputable def QaN (p:ℕ) (P:Type) [Group P]:ℕ:=
 Aa {z:P//z∈Ae P∧z^p=1}
def Q6 (p:ℕ) (P:Type) [Group P]:Prop:= ∀z∈Ae P,z^p=1
def Qo (p:ℕ) (P:Type) [Group P]:Prop:=
 ∀z∈Ae P,z^p=1→z∈frattini P
def Qb (p:ℕ) {P:Type} [Group P] (M:Subgroup P):Prop:=
 Qe p M∧M.Normal
def QbD (p:ℕ) (P:Type) [Group P]:Prop:=
 ∃M:Subgroup P,Qb p M∧M<Am (M:Set P)
def Qa2 (p:ℕ) (P:Type) [Group P]:Prop:=
 ∀M:Subgroup P,Qb p M→M<Am (M:Set P)→
  ∃! H:Subgroup P,M≤H∧Aa H=p*Aa M
def Qam (p:ℕ) (P:Type) [Group P]:Prop:=
 IsPGroup p P∧IsPGroup p (MulAut P)∧ ¬IsMulCommutative P∧Qu p (MulAut P)=Qu p P
section Proved_aut_noncomm
namespace OppositeShears
theorem QhS {ι:Type} [Fintype ι] (A:ι→Type)
  [∀i,Group (A i)] [∀i,Finite (A i)] [∀i,IsCyclic (A i)]
  (cop:Pairwise fun i j=>I5 (Aa (A i)) (Aa (A j))):
  IsCyclic (∀i,A i):=by
 classical
 choose x hx using fun i=>FK (α:=A i)
 apply isCyclic_of_orderOf_eq_card x
 apply Nat.dvd_antisymm (B9 x)
 rw[Ka]
 suffices∀s:Finset ι,(∏i∈s,Aa (A i))∣orderOf x from this _
 intro s
 induction s using Finset.induction_on with
 |empty=>simp
 | @insert i s hi ih=>
  rw[Finset.prod_insert hi]
  have hcop:I5 (Aa (A i)) (∏j∈s,Aa (A j)):=
   GR.mpr fun j hj=>cop (fun e=>hi (e.symm▸hj))
  apply hcop.mul_dvd_of_dvd_of_dvd _ ih
  rw[←hx i]
  exact Fi (DF A i) x
theorem QjZ (A B:Type) [Group A] [Group B] [Finite B]
  [IsCyclic A] [IsCyclic B] (hn:1<Aa A) (hd:Aa A∣Aa B):
  ∃(f:B→*A) (g:A→*B) (b:B),g (f b)≠1:=by
 obtain⟨a,ha⟩:=DR (α:=A)
 obtain⟨b,hb⟩:=DR (α:=B)
 rw[←Df ha] at hn hd
 rw[←Df hb] at hd
 have ht:=Cl (Fd b).ne' hd
 refine⟨monoidHomOfForallMemZpowers hb hd,monoidHomOfForallMemZpowers ha ht.dvd,b,?_⟩
 rw[De,De,
  Ne, ←CL,ht]
 exact hn.ne'
theorem Qi9 {ι:Type} (A:ι→Type) [∀i,CommGroup (A i)]
  {i j:ι} (hij:i≠j) (f:A j→*A i) (g:A i→*A j)
  (b:A j) (hb:g (f b)≠1): ¬IsMulCommutative (MulAut (∀i,A i)):=by
 classical
 let shear (k l:ι) (hne:k≠l) (u:A l→*A k):MulAut (∀i,A i):=
  {toFun:=fun x=>x*BT k (u (x l))
   invFun:=fun x=>x/BT k (u (x l))
   left_inv:=by intro x;simp[Em hne.symm]
   right_inv:=by intro x;simp[Em hne.symm]
   map_mul':=by intro x y;rw[EE,Ag,Hh,G9]}
 intro hc
 have he:=hc.is_comm.comm (shear j i hij.symm g) (shear i j hij f)
 have h:=Aj (fun u:MulAut (∀i,A i)=>u (BT j b) j) he
 apply hb
 simpa[Aq,shear,Em hij,Em hij.symm]
  using h
end OppositeShears
theorem Qf5 {X:Type} [Group X] [Finite X] (hc:IsMulCommutative X) (hn: ¬IsCyclic X):
  ¬IsMulCommutative (MulAut X):=by
 classical
 intro ha
 let:CommGroup X:={‹Group X›with mul_comm:=hc.is_comm.comm}
 obtain⟨ι,_,p,hp,n,⟨d⟩⟩:=HR (Additive X)
 let A (i:ι):=Multiplicative (ZMod (p i^n i))
 let e:X≃* (∀i,A i):=Kq.symm<|
  d.trans ((J9 _).trans (JQ _).toAdditiveRight)
 have hcomm:IsMulCommutative (MulAut (∀i,A i)):=by
  apply Gb.mpr
  intro a b
  apply(Cn e.symm).injective
  rw[Ag,Ag,ha.is_comm.comm]
 have card (i:ι):Aa (A i)=p i^n i:=Bj _
 have fin (i:ι):Finite (A i):=
  (Js.mp (show 0<Aa (A i) by rw[card];exact EP (hp i).pos _)).2
 have excl (i j:ι) (hij:i≠j) (he:p i=p j) (hi:n i≠0) (hle:n i≤n j):
   False:=by
  have hn':1<Aa (A i):=by rw[card];exact one_lt_pow₀ (hp i).one_lt hi
  have hd:Aa (A i)∣Aa (A j):=by
   rw[card,card,he]
   exact GA _ hle
  obtain⟨f,g,b,hb⟩:=OppositeShears.QjZ _ _ hn' hd
  exact OppositeShears.Qi9 A hij f g b hb hcomm
 apply hn
 apply e.isCyclic.mpr
 apply OppositeShears.QhS A
 intro i j hij
 rw[card,card]
 by_cases he:p i=p j
 ·by_cases hi:n i=0
  ·simp[hi]
  by_cases hj:n j=0
  ·simp[hj]
  exact((Hp (n i) (n j)).elim (excl i j hij he hi) (excl j i hij.symm he.symm hj)).elim
 exact HN _ _ (hp i) (hp j) he
end Proved_aut_noncomm
section Proved_split_central
variable {p:ℕ} {P:Type} [Group P]
private lemma split_central_disjoint [Finite P] (hp:p.Prime) {z:P} (hzp:z^p=1)
  {H:Subgroup P} (hzH:z∉H):Disjoint H (At z):=by
 have:Fact p.Prime:=⟨hp⟩
 have hz1:z≠1:=fun h=>hzH (h▸El _)
 have hcard:=(AZ z).trans (BS hzp hz1)
 have hle:H⊓At z≤At z:=CV
 have hdvd:=D5 hle
 rw[hcard,DC hp] at hdvd
 rcases hdvd with h|h
 ·exact disjoint_iff.mpr (Dh _ h)
 ·have heq:=AH hle (hcard.trans h.symm).le
  have hz:z∈H⊓At z:=heq.symm▸AU z
  exact(hzH hz.1).elim
theorem QeW [Finite P] (hp:p.Prime) (hP:IsPGroup p P) {z:P} (hz:z∈Ae P)
  (hzp:z^p=1) (hzf:z∉frattini P): ∃H:Subgroup P,Nonempty (P≃*H×At z):=by
 have hex: ∃H:Subgroup P,IsCoatom H∧z∉H:=by
  by_contra h
  apply hzf
  refine Fn.mpr fun H=>Fn.mpr fun hH=>?_
  by_contra hzH
  exact h ⟨H,hH,hzH⟩
 obtain⟨H,hH,hzH⟩:=hex
 have hcomm: ∀x y,Commute (H.subtype x) ((At z).subtype y):=
  fun x y=>Ah.mp (Ba.mpr hz y.property) x
 let f:=H.subtype.noncommCoprod (At z).subtype hcomm
 refine⟨H,⟨(A9 f ⟨Ff
  (split_central_disjoint hp hzp hzH),?_⟩).symm⟩⟩
 apply Dy.mp
 refine(D6 _ _ hcomm).trans ?_
 rw[Er,Er]
 exact hH.2 _ ⟨BQ,fun h=>hzH (h (Do (AU z)))⟩
end Proved_split_central
section Proved_normal_max_of_q_zero
variable {p:ℕ} {P:Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa P),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd hp.one_lt (hk▸H.card_le_card_group)
private lemma qInv_attained [Finite P] (hp:p.Prime):
  ∃M:Subgroup P,Qe p M∧Qp p M=Qcc p P:=by
 have hb:Qa p (⊥ :Subgroup P):=by simp[Qa]
 have hs:{k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}.Nonempty:=
  ⟨0, ⊥,hb,by simp⟩
 obtain⟨H,hH⟩:=Fx hs (rankSet_bddAbove hp)
 exact Hr (s:={c:ℕ| ∃M:Subgroup P,Qe p M∧Qp p M=c})
  ⟨Qp p H,H,hH,rfl⟩
private lemma elemAb_normalClosure_of_cost_zero [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    {M : Subgroup P} (hM : Qa p M) (hc : Qp p M = 0) :
    Qa p (CS (M : Set P)) := by
  have : Fact p.Prime := ⟨hp⟩
  let N := CS (M : Set P)
  have hbot : ⁅N, N⁆ = ⊥ := by
    obtain ⟨k, hk⟩ := (hP.to_subgroup ⁅N, N⁆).exists_card_eq
    change BZ p (Aa ↥⁅N, N⁆) = 0 at hc
    rw [hk, FO hp.one_lt] at hc
    exact Dh _ (by rw [hk, hc, Cc])
  have comm (x : P) (hx : x ∈ N) (y : P) (hy : y ∈ N) : Commute x y := by
    apply AJ.mp
    exact BR.mp (hbot ▸ Fh hx hy)
  refine ⟨comm, ?_⟩
  intro x hx
  induction hx using Fb with
  | mem x hx =>
    obtain ⟨a, ha, hax⟩ := Gm.mp hx
    exact Je.mp (hM.2 a ha ▸ hax.pow p)
  | one => exact EA _
  | mul x y hx hy ix iy => rw [(comm x hx y hy).mul_pow, ix, iy, AK]
  | inv x _ ix => rw [Gt, ix, DJ]
theorem QbU [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hq:Qcc p P=0):
  ∃M:Subgroup P,Qb p M:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨M,hM,hc⟩:=qInv_attained (P:=P) hp
 let N:=CS (M:Set P)
 have hN:Qa p N:=elemAb_normalClosure_of_cost_zero hp hP hM.1 (hc.trans hq)
 obtain⟨k,hk⟩:=(hP.to_subgroup N).exists_card_eq
 have hle:k≤Qu p P:=Gy (rankSet_bddAbove (P:=P) hp) ⟨N,hN,hk⟩
 have heq:M=N:=AH ED (by
  rw[hk,hM.2]
  exact CQ hp.one_lt.le hle)
 refine⟨M,hM,?_⟩
 rw[heq]
 infer_instance
end Proved_normal_max_of_q_zero
section Proved_zexp_step
namespace ZExpStep
variable {G H:Type} [Group G] [Group H]
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
lemma QhJ (hA:IsPGroup p (MulAut G)) (a:MulAut G) (D:Subgroup G)
  (hd:Nat.card D=p) (hs:D.map a.toMonoidHom=D) (z:D):a z=z:=by
 let b:MulAut D:=(a.subgroupMap D).trans (MulEquiv.subgroupCongr hs)
 have act (n:ℕ) (x:D):((b^n) x:G)=(a^n) x:=by
  induction n with
  |zero=>rfl
  |succ n ih=>
   rw[pow_succ',pow_succ',MulAut.mul_apply,MulAut.mul_apply, ←ih]
   rfl
 obtain⟨k,hk⟩:=hA a
 have hb:b^p^k=1:=by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  rw[act,hk]
  rfl
 have:IsCyclic D:=isCyclic_of_prime_card hd
 have cop:p.Coprime (Nat.card (MulAut D)):=by
  rw[IsCyclic.card_mulAut,hd,Nat.totient_prime hp.out,
   Nat.coprime_self_sub_right hp.out.one_lt.le]
  exact Nat.coprime_one_right p
 have he:b=1:=orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
  (cop.pow_left k) (orderOf_dvd_of_pow_eq_one hb) (orderOf_dvd_natCard b))
 exact congrArg Subtype.val (DFunLike.congr_fun he z)
lemma Qdd (hG:IsPGroup p G) (hA:IsPGroup p (MulAut G))
  (hn: ¬IsCyclic G) (a:MulAut G) (ha:a∈Ae (MulAut G))
  {z:G} (hc:z∈Ae G) (hz:z^p=1):a z=z:=by
 by_cases hz1:z=1
 ·rw[hz1,AB]
 let D:=At z
 have hd:Aa D=p:=(AZ z).trans (BS hz hz1)
 have hdc:D≤Ae G:=Ba.mpr hc
 have:D.Normal:=by
  constructor
  intro y hy w
  rw[Ah.mp (hdc hy) w,Ak,AX,AD]
  exact hy
 have:Nontrivial (G⧸D):=AI.mp fun h=>
  hn (Bv.mpr
   ⟨z,AQ D h⟩)
 obtain⟨u,hu⟩:=NilReduction.QU (hG.to_quotient D) hd
 let v:=u.comp (Af D)
 let f:=D.subtype.comp v
 have fmem (x:G):f x∈D:=(v x).property
 have fk (x:G):f (f x)=1:=by
  have hx:Af D (f x)=1:=(Ai _).mpr (fmem x)
  change D.subtype (u (Af D (f x)))=1
  rw[hx,AB,AB]
 obtain⟨b,_,hbx⟩:=NilReduction.Qiz f (fun x=>hdc (fmem x)) fk
  (p:=p) (fun x=>AS.mp
   ((CH (fmem x)).trans (A4 hz)))
 have hs:D.map a.toMonoidHom≤D:=by
  rintro _ ⟨y,hy,rfl⟩
  obtain⟨x,hx⟩:=(hu.comp (Al D)) ⟨y,hy⟩
  have hx':f x=y:=Aj Az hx
  have eq:=Aw (Ah.mp ha b).symm x
  simp only[Aq,hbx,Ag,FT,hx'] at eq
  change a y∈D
  rw[eq]
  exact fmem _
 exact QhJ hA a D hd
  (AH hs (A3 (a.subgroupMap D).toEquiv).le) ⟨z,AU _⟩
omit hp [Finite G] in
lemma Qbu (a:MulAut G) (ha:a∈Ae (MulAut G)) (x:G):
  x⁻¹*a x∈Ae G:=by
 have ce:Ac (a x)=Ac x:=by
  apply Ay
  intro y
  obtain⟨w,rfl⟩:=a.surjective y
  simpa only[Aq,As,Ag,AG] using
   Aw (Ah.mp ha (Ac x)).symm w
 have one:Ac (x⁻¹*a x)=1:=by rw[Ag,AG,ce,Bm]
 exact Ah.mpr fun y=>
  (An.mp (show(x⁻¹*a x) *y* (x⁻¹*a x)⁻¹=y from
   Aw one y)).symm
omit hp [Finite G] in
lemma QaD (a:MulAut G) (ha:a∈Ae (MulAut G)) (x:G) (k:ℕ):
  a (x^k)=x^k* (x⁻¹*a x)^k:=by
 have h:Commute x (x⁻¹*a x):=Ah.mp (Qbu a ha x) x
 rw[AE, ←h.mul_pow,A0]
omit hp [Finite G] in
lemma Qiy (n:ℕ) (a:MulAut G) (ha:a∈center (MulAut G))
  (hf: ∀z∈center G,z^p=1→a z=z) (x:G)
  (hx:(x⁻¹*a x)^p^n=1):(a^p^n) x=x:=by
 induction n generalizing a with
 |zero=>
  rw[pow_zero,pow_one,inv_mul_eq_one] at hx
  rw[pow_zero,pow_one, ←hx]
 |succ n ih=>
  rw[pow_succ,pow_mul] at hx
  have hd:=hf _ ((center G).pow_mem (Qbu a ha x) (p^n)) hx
  have he:=NilReduction.Qdh a (QaD a ha x (p^n)) hd p
  rw[hx,mul_one] at he
  have hap:=(center (MulAut G)).pow_mem ha p
  rw[pow_succ',pow_mul]
  apply ih (a^p) hap
  ·intro z hz hzp
   have hz':a z=z*1:=by rw[hf z hz hzp,mul_one]
   simpa using NilReduction.Qdh a hz' (map_one a) p
  ·rw[QaD _ hap x (p^n),mul_eq_left] at he
   exact he
lemma Qju (hG:IsPGroup p G) (hA:IsPGroup p (MulAut G)) (hn: ¬IsCyclic G)
  (n:ℕ) (h: ∀a∈Ae (MulAut G), ∀x:G,(x⁻¹*a x)^p^n=1):
  Qf0 (MulAut G)≤p^n:=by
 apply GK (EP hp.out.pos n)
 apply Monoid.exponent_dvd_of_forall_pow_eq_one
 intro a
 apply Ad
 apply Ay
 intro x
 exact Qiy n a.val a.property
  (fun _=>Qdd hG hA hn a.val a.property) x (h a.val a.property x)
end ZExpStep
variable {p:ℕ} {P:Type} [Group P]
theorem Qfr [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hn: ¬IsCyclic P):
  Qf0 (MulAut P)≤Qf0 P∧(IsMulCommutative P→Qf0 (MulAut P)<Qf0 P):=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨n,he⟩:=isPGroup_iff_exponent_eq_pow.mp (hP.to_subgroup (Ae P))
 have kill (x:P) (hx:x∈Ae P):x^p^n=1:=by
  rw[←he]
  exact JC hx
 change Qf0 P=p^n at he
 rw[he]
 constructor
 ·exact ZExpStep.Qju hP hA hn n fun a ha x=>kill _ (ZExpStep.Qbu a ha x)
 intro hc
 have:Nontrivial P:=GV hn
 have:Nontrivial (Ae P):=hP.center_nontrivial
 have hne:n≠0:=by
  intro h
  have hlt:1<Qf0 P:=Monoid.one_lt_exponent
  rw[he,h,Cc] at hlt
  exact lt_irrefl _ hlt
 obtain⟨m,rfl⟩:=CN hne
 refine H8 (ZExpStep.Qju hP hA hn m ?_) (Nat.pow_lt_pow_succ hp.one_lt)
 intro a ha x
 have hx:x∈Ae P:=(G0.mpr hc).symm▸By x
 have hpw:=kill x hx
 rw[BV,DK] at hpw
 have hf:=ZExpStep.Qdd hP hA hn a ha ((Ae P).pow_mem hx (p^m)) hpw
 rw[ZExpStep.QaD a ha x (p^m),GB] at hf
 exact hf
end Proved_zexp_step
section Proved_center_elem_step
variable {p:ℕ} {P:Type} [Group P]
namespace CenterElem
theorem QI {G H:Type} [Group G] [Group H] [Finite G] [Nontrivial G]
  [hp:Fact p.Prime] (hg:IsPGroup p G) (hh:Aa H=p):
  ∃f:G→*H,Av f:=by
 obtain⟨n,hn,he⟩:=hg.nontrivial_iff_card.mp (inferInstance:Nontrivial G)
 obtain⟨m,rfl⟩:=CN hn.ne'
 obtain⟨L,hL⟩:=Fw (G:=G) p (n:=m)
  (by rw[he,BV];exact FR _ _)
 have hi:L.index=p:=by
  apply B2 (AO (α:=L))
  rw[L.index_mul_card,hL,he,BV,Di]
 have hmin:=Hl (CM (α:=G)).ne'
 have heq:=(C4 hmin hp.out).mp
  (hmin.dvd_of_dvd_pow (show(Aa G).minFac∣p^(m+1) by
   exact(HZ (Aa G)).trans (D1 he)))
 have:L.Normal:=Ez (hi.trans heq.symm)
 let e:=mulEquivOfPrimeCardEq (G:=G⧸L) (L.index_eq_card.symm.trans hi) hh
 exact⟨e.toMonoidHom.comp (Af L),
  e.surjective.comp (Al L)⟩
theorem QfC {a:MulAut P} (ha:a∈Ae (MulAut P)) (x:P):
  x⁻¹*a x∈Ae P:=by
 have ce:Ac (a x)=Ac x:=by
  apply Ay
  intro y
  obtain⟨w,rfl⟩:=a.surjective y
  simpa only[Aq,As,Ag,AG] using
   Aw (Ah.mp ha (Ac x)).symm w
 have one:Ac (x⁻¹*a x)=1:=by rw[Ag,AG,ce,Bm]
 exact Ah.mpr fun y=>
  (An.mp (show(x⁻¹*a x) *y* (x⁻¹*a x)⁻¹=y from
   Aw one y)).symm
theorem QfB [Finite P] [Fact p.Prime] (hP:IsPGroup p P) (hn: ¬IsCyclic P)
  {a:MulAut P} (ha:a∈Ae (MulAut P)) {z:P} (hc:z∈Ae P)
  (ho:orderOf z=p):a z∈At z:=by
 have hle:At z≤Ae P:=Ba.mpr hc
 have:(At z).Normal:=by
  constructor
  intro y hy w
  rw[Ah.mp (hle hy) w,Ax]
  exact hy
 have:Nontrivial (P⧸At z):=AI.mp fun h=>
  hn (Bv.mpr
   ⟨z,AQ (At z) h⟩)
 obtain⟨u,hu⟩:=QI (hP.to_quotient (At z)) ((AZ z).trans ho)
 let v:=u.comp (Af (At z))
 let f:=(At z).subtype.comp v
 have hf (x:P):f x∈At z:=(v x).property
 have hk (x:P):f (f x)=1:=by
  have e:Af (At z) (f x)=1:=(Ai _).mpr (hf x)
  change (At z).subtype (u (Af (At z) (f x)))=1
  rw[e,AB,AB]
 let b:MulAut P:=
  {toFun:=fun x=>x*f x
   invFun:=fun x=>x/f x
   left_inv:=by intro x;simp[hk]
   right_inv:=by intro x;simp[hk]
   map_mul':=by
    intro x y
    rw[Ag,Ak,Ak, ←Ak y,Ah.mp (hle (hf x)) y,
     Ak]}
 obtain⟨x,hx⟩:=(hu.comp (Al (At z))) ⟨z,AU _⟩
 have hx':f x=z:=Aj Az hx
 have eq:a x*f (a x)=a (x*f x):=Aw (Ah.mp ha b) x
 rw[hx',Ag,FT] at eq
 rw[←eq]
 exact hf _
theorem QhW [Fact p.Prime] (hA:IsPGroup p (MulAut P)) {a:MulAut P} {z:P}
  (ho:orderOf z=p) (h:a z∈zpowers z):a z=z:=by
 obtain⟨m,hm⟩:=mem_zpowers_iff.mp h
 have iter (n:ℕ):(a^n) z=z^(m^n):=by
  induction n with
  |zero=>simp
  |succ n ih=>
   rw[pow_succ' a,MulAut.mul_apply,ih,map_zpow, ←hm, ←zpow_mul,pow_succ' m]
 obtain⟨k,hk⟩:=hA a
 calc
  a z=z^m:=hm.symm
  _=z^(m^(p^k)):=by
   rw[zpow_eq_zpow_iff_modEq,ho, ←ZMod.intCast_eq_intCast_iff,Int.cast_pow,
    ZMod.pow_card_pow]
  _=z:=by rw[←iter,hk,MulAut.one_apply]
end CenterElem
theorem Qdo [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hn: ¬IsCyclic P) (hz:Q6 p P):Q6 p (MulAut P):=by
 have:Fact p.Prime:=⟨hp⟩
 intro a ha
 apply MulEquiv.ext
 intro x
 let z:=x⁻¹*a x
 have hc:z∈center P:=CenterElem.QfC ha x
 have ht:=hz z hc
 have hf:a z=z:=by
  by_cases h:z=1
  ·rw[h,map_one]
  have ho:orderOf z=p:=orderOf_eq_prime_iff.mpr ⟨ht,h⟩
  exact CenterElem.QhW hA ho (CenterElem.QfB hP hn ha hc ho)
 have hx:a x=x*z:=by simp[z]
 have iter (n:ℕ):(a^n) x=x*z^n:=by
  induction n with
  |zero=>simp
  |succ n ih=>
   rw[pow_succ',MulAut.mul_apply,ih,map_mul,hx,map_pow,hf,mul_assoc, ←pow_succ']
 rw[iter,ht,mul_one,MulAut.one_apply]
end Proved_center_elem_step
section Proved_gaschutz_order
section GaschutzOrder
variable {p:ℕ} {P:Type} [Group P]
theorem Qa1:(Ac:P→*MulAut P).range.Normal:=by
 refine⟨fun n hn φ=>?_⟩
 obtain⟨g,rfl⟩:=hn
 refine⟨φ g,?_⟩
 ext x
 simp[Aq,As]
theorem Qh:(Ac:P→*MulAut P).ker=Ae P:=by
 ext g
 rw[Au,Ah]
 constructor
 ·intro h x
  have:=Aj (fun φ:MulAut P=>φ x) h
  simp only[As,AY] at this
  exact(An.mp this).symm
 ·intro h
  ext x
  simp only[As,AY]
  rw[←h x];group
theorem QbY [Finite P]:
  Aa (Ac:P→*MulAut P).range*Aa (Ae P)=Aa P:=by
 have h1:=Dl
  (Ip (Ac:P→*MulAut P))
 have h2:Aa (P⧸Ip (Ac:P→*MulAut P))=
   Aa (Ac:P→*MulAut P).range:=
  A3 (FB _).toEquiv
 have h3:Aa (Ip (Ac:P→*MulAut P))=Aa (Ae P):=by
  rw[Qh]
 rw[h1,h2,h3]
theorem Qfs [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (H : Subgroup (MulAut P))
    (hH : IsPGroup p H) (hn : ¬ H ≤ (Ac : P →* MulAut P).range) :
    p * Aa (Ac : P →* MulAut P).range ≤ Aa (MulAut P) := by
  have : Fact p.Prime := ⟨hp⟩
  set I := (Ac : P →* MulAut P).range
  have : I.Normal := Qa1
  have hI : IsPGroup p I :=
    hP.of_surjective (Ac : P →* MulAut P).rangeRestrict
      (Ac : P →* MulAut P).rangeRestrict_surjective
  have hS : IsPGroup p (I ⊔ H : Subgroup (MulAut P)) := hI.to_sup_of_normal_left hH
  obtain ⟨n, hn'⟩ := hI.exists_card_eq
  obtain ⟨m, hm⟩ := hS.exists_card_eq
  have hle : I ≤ I ⊔ H := BQ
  have hdvd : Aa I ∣ Aa (I ⊔ H : Subgroup (MulAut P)) := D5 hle
  have hne : Aa I ≠ Aa (I ⊔ H : Subgroup (MulAut P)) := by
    intro he
    apply hn
    have := AH hle he.ge
    rw [this]; exact Bc
  rw [hn', hm] at hdvd hne
  have hnm : n ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hnm' : n < m := B1 hnm (fun h => hne (h ▸ rfl))
  calc p * Aa I = p ^ (n + 1) := by rw [hn', BV, BU]
    _ ≤ p ^ m := Cr hp.pos hnm'
    _ = Aa (I ⊔ H : Subgroup (MulAut P)) := hm.symm
    _ ≤ Aa (MulAut P) := GD _
theorem QaY [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hz:Aa (Ae P)≤p):Aa (Ae P)=p:=by
 have:Fact p.Prime:=⟨hp⟩
 have:Nontrivial P:=by
  by_contra h
  rw[DU] at h
  exact hn ⟨⟨fun a b=>Cm _ _⟩⟩
 have hc:Nontrivial (Ae P):=hP.center_nontrivial
 obtain⟨k,hk⟩:=(hP.to_subgroup (Ae P)).exists_card_eq
 have h1:1<Aa (Ae P):=B5.mpr hc
 rw[hk] at h1 hz⊢
 have hk0:k≠0:=by rintro rfl;simp at h1
 apply A1 hz
 calc p=p^1:=(BO p).symm
  _≤p^k:=Cr hp.pos (FM.mpr hk0)
theorem Qe0 [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hz:Aa (Ae P)≤p) (f:P→*P) (hf: ∀x,f x∈Ae P):
  ∀x,f (f x)=1:=by
 have:Fact p.Prime:=⟨hp⟩
 have hZ:=QaY hp hP hn hz
 by_contra hne
 push Not at hne
 obtain⟨x0,hx0⟩:=hne
 have hZK:Ae P⊓f.ker= ⊥ :=by
  have hle:Ae P⊓f.ker≤Ae P:=Bz
  have hdvd:=D5 hle
  rw[hZ,DC hp] at hdvd
  rcases hdvd with h|h
  ·exact Dh _ h
  ·exfalso
   have heq:=AH hle (by rw[h,hZ])
   have hm:f x0∈Ae P⊓f.ker:=by rw[heq];exact hf x0
   exact hx0 hm.2
 have hinj: ∀a∈Ae P,f a=1→a=1:=fun a ha h1=>by
  have hm:a∈Ae P⊓f.ker:=⟨ha,h1⟩
  rw[hZK] at hm
  exact hm
 let g:Ae P→Ae P:=fun a=>⟨f a,hf a⟩
 have ginj:Ap g:=by
  intro a b hab
  have hab':f a=f b:=Aj Az hab
  apply Ad
  have hm:(a:P) * (b:P)⁻¹∈Ae P:=(Ae P).mul_mem a.2 ((Ae P).inv_mem b.2)
  have:=hinj _ hm (by rw[Ag,AG,hab',AX])
  exact Cw.mp this
 have gsurj:=Ce.mp ginj
 have hKc: ∀k∈f.ker,(∀k'∈f.ker,k*k'=k'*k)→k=1:=by
  intro k hk hcomm
  have hkZ:k∈Ae P:=by
   rw[Ah]
   intro x
   obtain⟨⟨z,hz⟩,hgz⟩:=gsurj ⟨f x,hf x⟩
   have hfz:f z=f x:=Aj Az hgz
   have hk':x*z⁻¹∈f.ker:=by
    rw[Au,Ag,AG,hfz,AX]
   have h1:=hcomm _ hk'
   have h2:k*z=z*k:=(Ah.mp hz k)
   calc x*k=(x*z⁻¹) * (z*k):=by group
    _=(x*z⁻¹) * (k*z):=by rw[h2]
    _=(k* (x*z⁻¹)) *z:=by rw[←Ak, ←h1]
    _=k*x:=by group
  exact hinj k hkZ hk
 have hKbot:f.ker= ⊥ :=by
  by_contra hK
  have:Nontrivial f.ker:=(Dp _).mpr hK
  have hpk:IsPGroup p f.ker:=hP.to_subgroup f.ker
  have:Nontrivial (Ae f.ker):=hpk.center_nontrivial
  obtain⟨⟨k,hk⟩,hk1⟩:=D3 (1:Ae f.ker)
  apply hk1
  have hk2:=hKc k k.2 (fun k' hk'=>
   (Aj Az (Ah.mp hk ⟨k',hk'⟩)).symm)
  exact Ad (Ad hk2)
 apply hn
 have finj:Ap f:=(DY f).mp hKbot
 refine⟨⟨fun a b=>finj ?_⟩⟩
 rw[Ag,Ag]
 exact Ah.mp (hf b) (f a)
theorem Qiv (f:P→*P) (h: ∀x,f x∈Ae P) (hk: ∀x,f (f x)=1)
  (ht: ∀x,f x^p=1):
  ∃a:MulAut P,a^p=1∧ ∀x,a x=x*f x:=by
 let a:MulAut P:=
  {toFun:=fun x=>x*f x
   invFun:=fun x=>x/f x
   left_inv:=by intro x;simp[hk]
   right_inv:=by intro x;simp[hk]
   map_mul':=by
    intro x y
    rw[Ag,Ak,Ak, ←Ak y,Ah.mp (h x) y,
     Ak]}
 refine⟨a,Ay fun x=>?_,fun _=>rfl⟩
 have hz:a (f x)=f x:=by change f x*f (f x)=_;rw[hk,AD]
 rw[NilReduction.Qdh a (x:=x) rfl hz,ht,AD,AY]
theorem Qdn [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hz:Aa (Ae P)≤p) (f:P→*P) (hf: ∀x,f x∈Ae P)
  (hnc: ¬ ∃c:P, ∀x,f x=x⁻¹* (c*x*c⁻¹)):
  ∃H:Subgroup (MulAut P),IsPGroup p H∧ ¬H≤(Ac:P→*MulAut P).range:=by
 have hZ:=QaY hp hP hn hz
 have ht: ∀x,f x^p=1:=by
  intro x
  have h1:(⟨f x,hf x⟩:Ae P)^Aa (Ae P)=1:=BD
  rw[hZ] at h1
  exact Aj Az h1
 obtain⟨a,hap,ha⟩:=Qiv f hf (Qe0 hp hP hn hz f hf) ht
 refine⟨At a,EG (n:=1) ?_,?_⟩
 ·rw[AZ,BO];exact A4 hap
 ·intro hle
  obtain⟨c,hc⟩:=hle (AU a)
  apply hnc
  refine⟨c,fun x=>?_⟩
  have:=Aj (fun φ:MulAut P=>φ x) hc
  simp only[As] at this
  rw[this,ha x];group
def gzSecond (x:P):Prop:= ∀y:P, ∃z∈Ae P,Ac x y=y*z
def Qe1 (p : ℕ) (P : Type) [Group P] : Prop :=
  ∀ x y : P, gzSecond x → gzSecond y → x * y = y * x →
    ∃ (A : Subgroup P) (t : P), Ae P ≤ A ∧ x ∈ A ∧ y ∈ A ∧ gzSecond t ∧ t ∉ A ∧
      ∀ u ∈ A, (u * t) ^ p = t ^ p → u ∈ Ae P
theorem QcF [Finite P] (hz:Aa (Ae P)=p) {z:P} (h:z∈Ae P):
  z^p=1:=by
 have e:(⟨z,h⟩:Ae P)^Aa (Ae P)=1:=BD
 rw[hz] at e
 exact Aj Az e
theorem QhG {z:P} (h:z∈Ae P) (x:P):Ac x z=z:=by
 rw[As,Ah.mp h,Ax]
theorem gzSecond.mul {x t:P} (hx:gzSecond x) (ht:gzSecond t):gzSecond (x*t):=by
 intro a
 obtain⟨u,hu,eu⟩:=hx a
 obtain⟨v,hv,ev⟩:=ht a
 refine⟨u*v,(Ae P).mul_mem hu hv,?_⟩
 rw[Ag,Aq,ev,Ag,QhG hv,eu,Ak]
theorem gzSecond.one:gzSecond (1:P):=
 fun a=>⟨1,(Ae P).one_mem,by simp⟩
theorem gzSecond.pow {x:P} (hx:gzSecond x) (n:ℕ):gzSecond (x^n):=by
 induction n with
 |zero=>rw[pow_zero];exact gzSecond.one
 |succ n ih=>rw[pow_succ];exact ih.mul hx
theorem gzSecond.Qah [Finite P] {x:P} (hx:gzSecond x) (hz:Aa (Ae P)=p):
  x^p∈Ae P:=by
 rw[←Qh,Au,AE]
 apply Ay
 intro a
 obtain⟨z,hz',ez⟩:=hx a
 rw[NilReduction.Qdh _ ez (QhG hz' x),QcF hz hz',AD,AY]
theorem QeI {t:P} (ht:gzSecond t) (x:P):
  ∃z∈center P,MulAut.conj t x=x*z∧
   ∀n:ℕ,(x*t)^n=x^n*z^(n.choose 2) *t^n:=by
 obtain⟨z,hz,e⟩:=ht x
 refine⟨z,hz,e,?_⟩
 intro n
 induction n with
 |zero=>simp
 |succ n ih=>
  have hconj:=NilReduction.Qdh _ e (QhG hz t) n
  rw[←map_pow,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at hconj
  have hc:Commute x z:=mem_center_iff.mp hz x
  have hchoose:(n+1).choose 2=n.choose 2+n:=by
   rw[Nat.choose_succ_succ' n 1,Nat.choose_one_right,Nat.add_comm]
  rw[pow_succ,ih, ←mul_assoc,mul_assoc _ (t^n) x,hconj, ←mul_assoc,
   ←mul_assoc,mul_assoc (x^n) _ x, ←(hc.pow_right (n.choose 2)).eq,
   hchoose,pow_add,pow_succ x,pow_succ t]
  group
theorem Qjt [Finite P] (hp : p.Prime) (h2 : p ≠ 2) (hz : Aa (Ae P) = p)
    (h : Qe1 p P) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have he : ∀ (x t : P), gzSecond t → (x*t)^p = x^p * t^p := by
    intro x t ht
    obtain ⟨z, hz', _, e⟩ := QeI ht x
    obtain ⟨k, hk⟩ := hp.dvd_choose_self (by decide : 2 ≠ 0) (by have := hp.two_le; omega)
    rw [e, hk, DK, QcF hz hz', EA, AD]
  have hall : ∀ x : P, gzSecond x → x ^ p = 1 → x ∈ Ae P := by
    intro x hx hxp
    obtain ⟨A, t, _, ha, _, ht, _, H⟩ := h x x hx hx rfl
    exact H x ha (by rw [he _ _ ht, hxp, AK])
  obtain ⟨B, x, hb, _, _, hx, hxB, _⟩ := h 1 1 gzSecond.one gzSecond.one rfl
  obtain ⟨A, t, ha, hxA, _, ht, htA, _⟩ := h x x hx hx rfl
  have hn : (⟨x^p, hx.Qah hz⟩ : Ae P) ≠ 1 :=
    fun e => hxB (hb (hall x hx (Aj Az e)))
  obtain ⟨k, hk⟩ := Fv (g' :=
    (⟨(t^p)⁻¹, (Ae P).inv_mem (ht.Qah hz)⟩ : Ae P)) hz hn
  have hk' : (x^p)^k = (t^p)⁻¹ := Aj Az hk
  have hc := hall _ ((hx.pow k).mul ht) (by rw [he _ _ ht, pow_right_comm, hk', Bm])
  exact htA ((A.mul_mem_cancel_left (A.pow_mem hxA k)).mp (ha hc))
theorem Qjs [Finite P] (hz : Aa (Ae P) = 2) (h : Qe1 2 P) : False := by
  have hu : ∀ a ∈ Ae P, ∀ b ∈ Ae P, a ≠ 1 → b ≠ 1 → a = b := by
    intro a ha b hb ha' hb'
    have : Fact (GF 2) := ⟨Es⟩
    obtain ⟨n, hn⟩ := Fv (g' := (⟨b,hb⟩ : Ae P)) hz
      (show (⟨a,ha⟩ : Ae P) ≠ 1 from fun e => ha' (Aj Az e))
    have e : a ^ n = b := Aj Az hn
    rw [← Nat.mod_add_div n 2, Dr, DK, QcF hz ha, EA, AD] at e
    have hn2 := Nat.mod_lt n (by decide : 0 < 2)
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0|h1
    · rw [h0, Cc] at e; exact (hb' e.symm).elim
    · rwa [h1, BO] at e
  have hc : ∀ x t : P, gzSecond x → gzSecond t → x ^ 2 ≠ 1 →
      ((x*t)^2 = t^2 → x ∈ Ae P) → Commute x t := by
    intro x t hx ht hn hs
    obtain ⟨z, he, ez, e⟩ := QeI ht x
    by_cases hh : z = 1
    · rw [hh, AD, As, An] at ez
      exact ez.symm
    · have eq := hu _ (hx.Qah hz) _ he hn hh
      have hxz := hs (by rw [e, show Nat.choose 2 2 = 1 by decide, BO, eq, ← sq,
        QcF hz he, AK])
      exact (Ah.mp hxz t).symm
  have hall : ∀ x : P, gzSecond x → x^2 = 1 := by
    intro x hx
    by_contra hn
    obtain ⟨A,t,hza,ha,_,ht,htA,hs⟩ := h x x hx hx rfl
    have ht' := hc x t hx ht hn (hs x ha)
    obtain ⟨B,u,hb,hxB,htB,hu',_,hs'⟩ := h x t hx ht ht'.eq
    have hxu := hc x u hx hu' hn (hs' x hxB)
    have hxt := B.mul_mem hxB htB
    by_cases he : t^2 = 1
    · have hne : (x*t)^2 ≠ 1 := by rwa [ht'.mul_pow, he, AD]
      have heq := hc _ _ (hx.mul ht) hu' hne (hs' _ hxt)
      have htu : Commute t u := Bx (a := x) (by
        rw [← Ak, heq.eq, ← Ak, ← hxu.eq, Ak])
      have htz := hs' t htB (by rw [htu.mul_pow, he, AK])
      exact htA (hza htz)
    · have htu := hc _ _ ht hu' he (hs' _ htB)
      have hxtp : (x*t)^2 = 1 := by
        rw [ht'.mul_pow, hu _ (hx.Qah hz) _ (ht.Qah hz) hn he, ← sq,
          QcF hz (ht.Qah hz)]
      have hzt := hs' _ hxt (by rw [(hxu.mul_left htu).mul_pow, hxtp, AK])
      exact htA ((A.mul_mem_cancel_left ha).mp (hza hzt))
  obtain ⟨A,x,ha,_,_,hx,hxa,_⟩ := h 1 1 gzSecond.one gzSecond.one rfl
  obtain ⟨B,t,_,hb,_,ht,_,hs⟩ := h x x hx hx rfl
  exact hxa (ha (hs x hb (by rw [hall _ (hx.mul ht), hall _ ht])))
theorem QhH [Finite P] (hp:p.Prime) (hz:Aa (Ae P)=p)
  (h:Qe1 p P):False:=by
 by_cases h2:p=2
 ·subst h2;exact Qjs hz h
 ·exact Qjt hp h2 hz h
theorem QcE (A:Subgroup P) [na:A.Normal] [IsMulCommutative A]
  (x:P) (hx:x∈Am (A:Set P))
  (he: ∀g:P,g*x*g⁻¹*x⁻¹∈A):
  ∃B:Subgroup P,A≤B∧x∈B∧B.Normal∧IsMulCommutative B:=by
 let B:=Ek (insert x (A:Set P))
 have ha:A≤B:=fun _ h=>DL (Set.mem_insert_of_mem _ h)
 have hb:x∈B:=DL (Set.mem_insert _ _)
 refine⟨B,ha,hb,⟨fun b h g=>?_⟩,?_⟩
 ·suffices B≤B.comap (Ac g).toMonoidHom from this h
  refine(Ed _).mpr ?_
  intro a hat
  change g*a*g⁻¹∈B
  rcases GG.mp hat with rfl|hm
  ·simpa using B.mul_mem (ha (he g)) hb
  ·exact ha (na.conj_mem _ hm _)
 ·refine I9 ?_
  intro a ha' b hb'
  rcases GG.mp ha' with rfl|ha''<;>
   rcases GG.mp hb' with rfl|hb''
  ·rfl
  ·exact(AC.mp hx _ hb'').symm
  ·exact AC.mp hx _ ha''
  ·exact BC ha'' hb''
theorem Qai [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (A:Subgroup P) [A.Normal] (hn:A≠ ⊥): ∃x∈A,x∈Ae P∧x≠1:=by
 have:Fact p.Prime:=⟨hp⟩
 have ha:Nontrivial A:=(Dp _).mpr hn
 obtain⟨k,hk,e⟩:=(hP.to_subgroup A).nontrivial_iff_card.mp ha
 obtain⟨x,hx,hnx⟩:=(hP.of_equiv CR).exists_fixed_point_of_prime_dvd_card_of_fixed_point
  A (by rw[e];exact Cf p hk.ne') (a:=1) (fun _=>Gs _)
 refine⟨x,x.2,Ah.mpr fun g=>?_,fun hh=>hnx (Ad hh.symm)⟩
 have e':g* (x:P) *g⁻¹=(x:P):=Aj Az (hx (CR g))
 exact An.mp e'
theorem QeG [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (x y:P) (hx:gzSecond x) (hy:gzSecond y) (hxy:x*y=y*x):
  ∃A:Subgroup P,Ae P≤A∧x∈A∧y∈A∧A.Normal∧
   IsMulCommutative A∧Am (A:Set P)≤A:=by
 have hstep: ∀z:P,gzSecond z→ ∀g:P,g*z*g⁻¹*z⁻¹∈Ae P:=by
  intro z hz g
  obtain⟨v,hv,e⟩:=hz g
  rw[As,Ah.mp hv] at e
  have e':z*g*z⁻¹*g⁻¹=v:=by rw[e,Ax]
  rw[show g*z*g⁻¹*z⁻¹=(z*g*z⁻¹*g⁻¹)⁻¹ by group,e']
  exact(Ae P).inv_mem hv
 obtain⟨D,hD,hd,nd,cd⟩:=QcE (Ae P) x (by rw[centralizer_center];trivial)
  (hstep x hx)
 let E:=D⊓Am ({y}:Set P)
 have he:Ae P≤E:=Hq hD (DP _)
 have hxe:x∈E:=⟨hd,AC.mpr (by
  intro g hg
  obtain rfl:g=y:=hg
  exact hxy.symm)⟩
 have ne:E.Normal:=by
  refine⟨fun a ha g=>⟨nd.conj_mem _ ha.1 _,?_⟩⟩
  have hem:g⁻¹*y*g∈Am ({a}:Set P):=by
   have hya:y∈Am ({a}:Set P):=by
    rw[AC]
    rintro _ (rfl:_=a)
    exact(AC.mp ha.2 y rfl).symm
   have hj:=(DP ({a}:Set P)) (hstep y hy g⁻¹)
   simpa using(Am ({a}:Set P)).mul_mem hj hya
  have hcomm:=AC.mp hem a rfl
  change g*a*g⁻¹∈Am ({y}:Set P)
  rw[AC]
  intro b hb
  have eb:b=y:=hb
  subst b
  calc y* (g*a*g⁻¹)=g* (g⁻¹*y*g*a) *g⁻¹:=by group
   _=_:=by rw[←hcomm];group
 have ce:IsMulCommutative E:=le_centralizer_iff_isMulCommutative.mp
  ((show E≤D from Bz).trans
   ((le_centralizer D).trans (DQ (show(E:Set P)⊆D from Bz))))
 obtain⟨F,hf,hyf,nf,cf⟩:=QcE E y
  (AC.mpr fun a ha=>(AC.mp ha.2 y rfl).symm)
  (fun g=>he (hstep y hy g))
 let s:={A:Subgroup P|F≤A∧A.Normal∧IsMulCommutative A}
 obtain⟨A,⟨hfa,na,ca⟩,hm⟩:=s.toFinite.exists_maximal
  (show s.Nonempty from ⟨F,Bk,nf,cf⟩)
 refine⟨A,(he.trans hf).trans hfa,hfa (hf hxe),hfa hyf,na,ca,?_⟩
 let q:=Af A
 let C:=Am (A:Set P)
 have nc:(C.map q).Normal:=Gl (by infer_instance:C.Normal) q
  (Al _)
 by_contra hn
 have hne:C.map q≠ ⊥ :=by
  rw[Ne,Dt,show q.ker=A from BM _]
  exact hn
 obtain⟨_,⟨g,hg,rfl⟩,hc,hg'⟩:=Qai hp (hP.to_quotient A) (C.map q) hne
 have hstep': ∀u:P,u*g*u⁻¹*g⁻¹∈A:=by
  intro u
  apply(Ai _).mp
  change q _=1
  rw[Ag,Ag,Ag,AG,AG,Ah.mp hc]
  group
 obtain⟨B,hab,hgb,nb,cb⟩:=QcE A g hg hstep'
 exact hg' ((Ai _).mpr ((hm
  (show B∈s from ⟨hfa.trans hab,nb,cb⟩) hab) hgb))
def QaO (A N:Subgroup P):Prop:=
 ∀f:P→P,(∀x∈N, ∀y∈N,f (x*y)=f x*f y)→
  (∀x∈N,f x*x⁻¹∈A)→(∀a∈A,f a=a)→
  ∃a∈A, ∀x∈N,f x=a*x*a⁻¹
theorem Qi5 [Finite P] (hP : IsPGroup p P) (A : Subgroup P) (ha : centralizer (A : Set P) ≤ A)
    (hall : ∀ H : Subgroup (MulAut P), IsPGroup p H → H ≤ (MulAut.conj : P →* MulAut P).range) :
    QaO A ⊤ := by
  intro f hf hdisp hfix
  let F : P →* P := MonoidHom.mk' f (fun a b => hf a trivial b trivial)
  have hker : F.ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    have he : f x = 1 := hx
    have h := hdisp x trivial
    rw [he, one_mul, inv_mem_iff] at h
    exact (hfix _ h).symm.trans he
  have hinj := (MonoidHom.ker_eq_bot_iff F).mp hker
  let e : MulAut P := MulEquiv.ofBijective F ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  obtain ⟨k,hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
  have he : e ^ (p ^ k) = 1 := by
    apply MulEquiv.ext
    intro x
    let u := f x * x⁻¹
    have hu : e u = u := hfix _ (hdisp _ trivial)
    have hx : e x = u*x := by change f x = f x * x⁻¹ * x; group
    have he' : ∀ n : ℕ, (e^n) x = u^n * x := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hu, hx, ← mul_assoc, pow_succ]
    rw [he', hk, one_mul, MulAut.one_apply]
  have hp' : IsPGroup p (zpowers e) :=
    IsPGroup.of_card_dvd_pow (n := k) (by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one he)
  obtain ⟨a,ha'⟩ := hall _ hp' (mem_zpowers e)
  have heq : ∀ x, a*x*a⁻¹ = f x := fun x => DFunLike.congr_fun ha' x
  exact ⟨a, ha (mem_centralizer_iff.mpr fun x hx =>
    (mul_inv_eq_iff_eq_mul.mp ((heq x).trans (hfix x hx))).symm), fun x _ => (heq x).symm⟩
structure GzStep (M N:Subgroup P) (x:P) (p:ℕ):Prop where
 le:M≤N
 mem:x∈N
 gen: ∀n∈N, ∃a∈M, ∃k:ℕ,a*x^k=n
 norm: ∀m∈M,x*m*x⁻¹∈M
 period: ∀k:ℕ,x^k∈M↔p∣k
theorem GzStep.QgS {M N:Subgroup P} {x:P} (s:GzStep M N x p)
  (f:P→P) (y:P) (hm: ∀a∈M, ∀b∈M,f (a*b)=f a*f b)
  (hc: ∀a∈M,f (x*a*x⁻¹)=y*f a*y⁻¹) (hp:f (x^p)=y^p):
  ∃F:P→P,(∀a∈N, ∀b∈N,F (a*b)=F a*F b)∧
   (∀a∈M, ∀k:ℕ,F (a*x^k)=f a*y^k)∧(∀a∈M,F a=f a)∧F x=y:=by
 classical
 have hone:f 1=1:=by
  have he:=hm _ M.one_mem _ M.one_mem
  simpa using he
 have hpow: ∀k:ℕ,x^k∈M→f (x^k)=y^k:=by
  intro k hk
  obtain⟨n,rfl⟩:=(s.period k).mp hk
  rw[pow_mul,pow_mul, ←hp]
  clear hk
  have hxp:=(s.period p).mpr dvd_rfl
  induction n with
  |zero=>simp[hone]
  |succ n ih=>rw[pow_succ,hm _ (M.pow_mem hxp n) _ hxp,ih,pow_succ]
 have hle: ∀a∈M, ∀b∈M, ∀k l:ℕ,l≤k→a*x^k=b*x^l→
   f a*y^k=f b*y^l:=by
  intro a ha b hb k l hl he
  obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le hl
  rw[Nat.add_comm,pow_add, ←mul_assoc] at he
  have hd:=mul_right_cancel he
  have hm':x^d∈M:=(M.mul_mem_cancel_left ha).mp (hd.symm▸hb)
  rw[Nat.add_comm,pow_add, ←mul_assoc, ←hpow _ hm', ←hm _ ha _ hm',hd]
 choose a ha k hk using s.gen
 let F:P→P:=fun u=>if h:u∈N then f (a u h) *y^(k u h) else 1
 have hF: ∀b∈M, ∀l:ℕ,F (b*x^l)=f b*y^l:=by
  intro b hb l
  have hu:=N.mul_mem (s.le hb) (N.pow_mem s.mem l)
  simp only[F,dif_pos hu]
  rcases le_total l (k _ hu) with h|h
  ·exact hle _ (ha _ hu) _ hb _ _ h (hk _ hu)
  ·exact(hle _ hb _ (ha _ hu) _ _ h (hk _ hu).symm).symm
 refine⟨F,?_,hF,fun b hb=>by simpa using hF _ hb 0,
  by simpa[hone] using hF _ M.one_mem 1⟩
 intro u hu v hv
 obtain⟨b,hb,l,rfl⟩:=s.gen _ hu
 obtain⟨c,hc',j,rfl⟩:=s.gen _ hv
 have hcon:x^l*c*(x^l)⁻¹∈M∧
   f (x^l*c*(x^l)⁻¹)=y^l*f c*(y^l)⁻¹:=by
  clear hu
  induction l with
  |zero=>simpa using hc'
  |succ l ih=>
   rw[pow_succ',pow_succ',show x*x^l*c*(x*x^l)⁻¹=x*(x^l*c*(x^l)⁻¹)*x⁻¹ by group]
   exact⟨s.norm _ ih.1,by rw[hc _ ih.1,ih.2];group⟩
 rw[show b*x^l*(c*x^j)=b*(x^l*c*(x^l)⁻¹)*x^(l+j) by rw[pow_add];group,
  hF _ (M.mul_mem hb hcon.1),hm _ hb _ hcon.1,hcon.2,hF _ hb,hF _ hc',pow_add]
 group
theorem Qf2 [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  {M:Subgroup P} (hm:M≠ ⊤):
  ∃(N:Subgroup P) (x:P),GzStep M N x p∧M<N:=by
 have:Fact p.Prime:=⟨hp⟩
 have:Ao P:=hP.isNilpotent
 let W:=Ec (M:Set P)
 have hl:M≤W:=JK
 let D:=M.subgroupOf W
 let q:=Af D
 have hq: ∀x:W,q x=1↔(x:P)∈M:=fun x=>Ai _
 have hnt:Nontrivial (W⧸D):=by
  rw[←AI]
  intro h
  have hw:W≤M:=fun x hx=>(hq ⟨x,hx⟩).mp (Cm _ _)
  exact hm ((normalizerCondition_iff_only_full_group_self_normalizing.mp
   BI) M (A1 hw hl))
 obtain⟨k,hk,he⟩:=((hP.to_subgroup W).to_quotient D).nontrivial_iff_card.mp hnt
 obtain⟨g,hg⟩:=AV (G:=W⧸D) p
  (by rw[he];exact Cf _ hk.ne')
 obtain⟨x,rfl⟩:=(Al D) g
 let N:=((At (q x)).comap q).map W.subtype
 have hmN:M≤N:=fun a ha=>⟨⟨a,hl ha⟩,show q ⟨a,hl ha⟩∈At (q x) by
  rw[(hq ⟨a,hl ha⟩).mpr ha];exact El _,rfl⟩
 have hxN:(x:P)∈N:=⟨x,AU _,rfl⟩
 change orderOf (q x)=p at hg
 refine⟨N,x,⟨hmN,hxN,?_,fun m h=>(GC.mp x.2 m).mp h,?_⟩,
  lt_of_le_not_ge hmN ?_⟩
 ·rintro _ ⟨a,(ha:q a∈At (q x)),rfl⟩
  obtain⟨n,hn⟩:=C6.mpr ha
  change q x^n=q a at hn
  refine⟨(↑(a*(x^n)⁻¹):P),(hq _).mp ?_,n,?_⟩
  ·rw[Ag,AG,AE,hn,AX]
  ·change (a:P) * ((x:P)^n)⁻¹* (x:P)^n=a
   group
 ·intro n
  change (↑(x^n):P)∈M↔p∣n
  rw[←hq,AE, ←AS,hg]
 ·intro h
  rw[(hq x).mpr (h hxN),HP] at hg
  exact hp.ne_one hg.symm
theorem GzStep.QjW [Finite P] {M N:Subgroup P} {x:P} (s:GzStep M N x p)
  (m:P) (hm:m∈M):x⁻¹*m*x∈M:=by
 let c:M→M:=fun a=>⟨x*a*x⁻¹,s.norm _ a.2⟩
 have hi:Ap c:=fun a b h=>Ad
  (Bx (Bg (show x*(a:P)*x⁻¹=x*(b:P)*x⁻¹ from
   Aj Az h)))
 obtain⟨a,ha⟩:=Ce.mp hi ⟨m,hm⟩
 have he:x*(a:P)*x⁻¹=m:=Aj Az ha
 rw[←he,show x⁻¹*(x*(a:P)*x⁻¹)*x=(a:P) by group]
 exact a.2
theorem QeY {D:Type} [Group D] [Finite D] (f g:D→*D)
  (h1:f.ker≤g.range) (h2:f.range≤g.ker):g.ker≤f.range:=by
 have he:=f.ker.index_mul_card
 have he':=g.ker.card_mul_index
 rw[CB] at he he'
 have hpos:0<Aa g.range:=AO
 refine(AH h2 ?_).ge
 apply Bl _ hpos
 rw[he', ←he]
 exact Bw _ (BK h1)
theorem QdK {A:Subgroup P} [A.Normal] {u v:P} (h:u*v⁻¹∈A):
  Af A u=Af A v:=by
 apply Cw.mp
 rw[←AG, ←Ag]
 exact(Ai _).mpr h
theorem QeZ {A:Subgroup P} [na:A.Normal] [IsMulCommutative A]
  (x y z:P) (hy:y*x⁻¹∈A) (hz:z∈A) (n:ℕ):
  (z*y)^n* (y^n)⁻¹=(z*x)^n* (x^n)⁻¹:=by
 induction n with
 |zero=>simp
 |succ n ih=>
  have hk:(z*x)^n* (x^n)⁻¹∈A:=by
   apply(QuotientGroup.eq_one_iff _).mp
   change QuotientGroup.mk' A _=1
   rw[map_mul,map_inv,map_pow,map_mul,map_pow,
    show QuotientGroup.mk' A z=1 from (QuotientGroup.eq_one_iff _).mpr hz,
    one_mul,mul_inv_cancel]
  have hcomm:=setLike_mul_comm hy (na.conj_mem _ hk x)
  calc
   _=z* (y* ((z*y)^n* (y^n)⁻¹) *y⁻¹):=by rw[pow_succ',pow_succ' y];group
   _=z* ((y*x⁻¹) * (x* ((z*x)^n* (x^n)⁻¹) *x⁻¹) * (y*x⁻¹)⁻¹):=by
    rw[ih];group
   _=_:=by rw[hcomm,pow_succ' (z*x),pow_succ' x];group
theorem Qi4 [Finite P] {A M N:Subgroup P} [na:A.Normal] [IsMulCommutative A]
  (ham:A≤M) (hg:QaO A N) {x:P} (s:GzStep M N x p)
  (z:P) (hz:z∈A⊓centralizer (M:Set P)) (hzx:z*x=x*z):
  ∃a∈A⊓centralizer (M:Set P),(a*x)^p* (x^p)⁻¹=z:=by
 let D:=A⊓centralizer (M:Set P)
 have hxp:=(s.period p).mpr dvd_rfl
 have conj: ∀u∈D,x*u*x⁻¹∈D:=by
  intro u hu
  refine⟨na.conj_mem _ hu.1 _,mem_centralizer_iff.mpr fun m hm=>?_⟩
  have h:=mem_centralizer_iff.mp hu.2 _ (s.QjW _ hm)
  calc m* (x*u*x⁻¹)=x* (x⁻¹*m*x*u) *x⁻¹:=by group
   _=_:=by rw[h];group
 have norm: ∀u∈D, ∀k:ℕ,(u*x)^k* (x^k)⁻¹∈D:=by
  intro u hu k
  induction k with
  |zero=>simp
  |succ k ih=>
   rw[show(u*x)^(k+1)*(x^(k+1))⁻¹=
    u* (x* ((u*x)^k* (x^k)⁻¹) *x⁻¹) by rw[pow_succ',pow_succ' x];group]
   exact D.mul_mem hu (conj _ ih)
 let f:D→*D:=MonoidHom.mk' (fun u=>⟨_,norm _ u.2 p⟩) (by
  intro u v
  apply Subtype.ext
  change ((u:P)*v*x)^p*(x^p)⁻¹=((u:P)*x)^p*(x^p)⁻¹* (((v:P)*x)^p*(x^p)⁻¹)
  have he:=QeZ (A:=A) x ((v:P)*x) u (by simpa using v.2.1) u.2.1 p
  rw[mul_assoc (u:P), ←he];group)
 let g:D→*D:=MonoidHom.mk' (fun u=>
  ⟨(u:P)*(x*(u:P)⁻¹*x⁻¹),D.mul_mem u.2 (conj _ (D.inv_mem u.2))⟩) (by
  intro u v
  apply Subtype.ext
  change (u:P)*v*(x*((u:P)*v)⁻¹*x⁻¹)=((u:P)*(x*(u:P)⁻¹*x⁻¹))*((v:P)*(x*(v:P)⁻¹*x⁻¹))
  have hc:=setLike_mul_comm (conj _ (D.inv_mem u.2)).1 (D.mul_mem v.2
   (conj _ (D.inv_mem v.2))).1
  rw[mul_assoc (u:P) (x*(u:P)⁻¹*x⁻¹),hc]
  group)
 have ker: ∀a:D,a∈g.ker↔(a:P)*x=x*a:=by
  intro a
  rw[MonoidHom.mem_ker,Subtype.ext_iff]
  change (a:P)*(x*(a:P)⁻¹*x⁻¹)=1↔_
  rw[←mul_assoc, ←mul_assoc,mul_inv_eq_one,mul_inv_eq_iff_eq_mul]
 have h1:f.ker≤g.range:=by
  intro u hu
  have he:((u:P)*x)^p=x^p:=mul_inv_eq_one.mp
   (congrArg Subtype.val (MonoidHom.mem_ker.mp hu))
  have hc: ∀a∈M,id (x*a*x⁻¹)=((u:P)*x)*id a*((u:P)*x)⁻¹:=by
   intro a ha
   change x*a*x⁻¹=((u:P)*x)*a*((u:P)*x)⁻¹
   have h:=mem_centralizer_iff.mp u.2.2 _ (s.norm _ ha)
   calc
    _=(u:P)*(x*a*x⁻¹)*(u:P)⁻¹:=by rw[←h,mul_inv_cancel_right]
    _=_:=by group
  obtain⟨F,hF,form,fix,hx⟩:=s.QgS id _ (fun _ _ _ _=>rfl) hc he.symm
  have hd: ∀a∈N,F a*a⁻¹∈A:=by
   intro a ha
   obtain⟨m,hm,k,rfl⟩:=s.gen _ ha
   rw[form _ hm,id_eq,show m*((u:P)*x)^k*(m*x^k)⁻¹=
    m*(((u:P)*x)^k*(x^k)⁻¹)*m⁻¹ by group]
   exact na.conj_mem _ (norm _ u.2 k).1 _
  obtain⟨a,ha,e⟩:=hg F hF hd (fun _ h=>fix _ (ham h))
  have hda:a∈D:=⟨ha,mem_centralizer_iff.mpr fun m hm=>
   (mul_inv_eq_iff_eq_mul.mp ((e m (s.le hm)).symm.trans (fix _ hm))).symm⟩
  refine⟨⟨a,hda⟩,Subtype.ext ?_⟩
  change a* (x*a⁻¹*x⁻¹)=(u:P)
  rw[←mul_assoc, ←mul_assoc, ←e x s.mem,hx,mul_inv_cancel_right]
 have h2:f.range≤g.ker:=by
  rintro _ ⟨u,rfl⟩
  rw[ker]
  let v:=((u:P)*x)^p*(x^p)⁻¹
  have hv:=norm _ u.2 p
  have e:Commute ((u:P)*x) (x^p):=
   (show Commute (u:P) (x^p) from (mem_centralizer_iff.mp u.2.2 _ hxp).symm).mul_left
    ((Commute.refl x).pow_right _)
  have hvc:Commute ((u:P)*x) v:=((Commute.refl _).pow_right _).mul_right e.inv_right
  have he:Commute (u:P) v:=setLike_mul_comm u.2.1 hv.1
  change v*x=x*v
  exact mul_left_cancel (show(u:P)*(v*x)=(u:P)*(x*v) by
   rw[←mul_assoc,he.eq,mul_assoc, ←hvc.eq,mul_assoc])
 obtain⟨a,ea⟩:=QeY f g h1 h2 ((ker ⟨z,hz⟩).mpr hzx)
 exact⟨a,a.2,congrArg Subtype.val ea⟩
theorem QhF [Finite P] (_hp:p.Prime) (_hP:IsPGroup p P)
  {A M N:Subgroup P} [A.Normal] [IsMulCommutative A]
  (ham:A≤M) (hg:QaO A N) {x:P} (s:GzStep M N x p)
  (f:P→P) (hm: ∀a∈M, ∀b∈M,f (a*b)=f a*f b)
  (hd: ∀a∈M,f a*a⁻¹∈A)
  (hi: ∃y:P,y*x⁻¹∈A∧ ∀a∈M,f (x*a*x⁻¹)=y*f a*y⁻¹):
  ∃F:P→P,(∀a∈N, ∀b∈N,F (a*b)=F a*F b)∧
   (∀a∈N,F a*a⁻¹∈A)∧(∀a∈M,F a=f a):=by
 obtain⟨y,hy,hc⟩:=hi
 let q:=QuotientGroup.mk' A
 have eq: ∀a:P,q a=1↔a∈A:=fun a=>QuotientGroup.eq_one_iff a
 have ey:q y=q x:=QdK hy
 have ef: ∀a∈M,q (f a)=q a:=fun a ha=>QdK (hd a ha)
 have hf: ∀a∈M,f a∈M:=fun a ha=>by
  simpa using M.mul_mem (ham (hd a ha)) ha
 have hxp:=(s.period p).mpr dvd_rfl
 let z:=f (x^p) * (y^p)⁻¹
 have hza:z∈A:=by
  rw[←eq]
  unfold z
  rw[map_mul,map_inv,ef _ hxp,map_pow,map_pow,ey,mul_inv_cancel]
 have hcx:=hc _ hxp
 rw[show x*x^p*x⁻¹=x^p by group] at hcx
 have ec:Commute y (f (x^p)):=mul_inv_eq_iff_eq_mul.mp hcx.symm
 have eyz:Commute y z:=ec.mul_right ((Commute.refl y).pow_right p).inv_right
 have hzx:z*x=x*z:=by
  have e:Commute (y*x⁻¹) z:=setLike_mul_comm hy hza
  simpa using(e.inv_left.mul_left eyz).symm.eq
 have hc': ∀m∈M, ∀n:ℕ,x^n*m*(x^n)⁻¹∈M∧
   f (x^n*m*(x^n)⁻¹)=y^n*f m*(y^n)⁻¹:=by
  intro m h n
  induction n with
  |zero=>simpa using h
  |succ n ih=>
   rw[pow_succ',pow_succ',show x*x^n*m*(x*x^n)⁻¹=x*(x^n*m*(x^n)⁻¹)*x⁻¹ by group]
   exact⟨s.norm _ ih.1,by rw[hc _ ih.1,ih.2];group⟩
 have hzc:z∈centralizer (M:Set P):=by
  rw[mem_centralizer_iff]
  intro m hm'
  have hh:=(hc' m hm' p).2
  have eh:f ((x^p)⁻¹)=(f (x^p))⁻¹:=by
   have hone:f 1=1:=by simpa using hm _ M.one_mem _ M.one_mem
   apply eq_inv_of_mul_eq_one_left
   rw[←hm _ (M.inv_mem hxp) _ hxp,inv_mul_cancel,hone]
  rw[hm _ (M.mul_mem hxp hm') _ (M.inv_mem hxp),hm _ hxp _ hm',eh] at hh
  have hcom:Commute (f m) z:=by
   have hcon:Commute ((f (x^p))⁻¹*y^p) (f m):=by
    change (f (x^p))⁻¹*y^p*f m=f m*((f (x^p))⁻¹*y^p)
    calc
     _=(f (x^p))⁻¹*(y^p*f m*(y^p)⁻¹)*y^p:=by group
     _=_:=by rw[←hh];group
   have ez:(f (x^p))⁻¹*y^p=z⁻¹:=by
    unfold z
    rw[(ec.pow_left p).inv_right.eq.symm,mul_inv_rev,inv_inv]
   rw[ez] at hcon
   simpa using hcon.inv_left.symm
  have hv:Commute (f m*m⁻¹) z:=setLike_mul_comm (hd m hm') hza
  have h':=hv.inv_left.mul_left hcom
  simpa using h'.eq
 obtain⟨a,ha,ea⟩:=Qi4 ham hg s z ⟨hza,hzc⟩ hzx
 have eap:f (x^p)=(a*y)^p:=by
  have h:=(QeZ x y a hy ha.1 p).trans ea
  exact(mul_right_cancel h).symm
 have ea': ∀m∈M,f (x*m*x⁻¹)=a*y*f m*(a*y)⁻¹:=by
  intro m h
  have hcomm:=mem_centralizer_iff.mp ha.2 _ (hf _ (s.norm _ h))
  calc
   _=a*f (x*m*x⁻¹) *a⁻¹:=by rw[←hcomm,mul_inv_cancel_right]
   _=_:=by rw[hc _ h];group
 obtain⟨F,hF,form,fix,_⟩:=s.QgS f (a*y) hm ea' eap
 refine⟨F,hF,?_,fix⟩
 intro m h
 obtain⟨b,hb,k,rfl⟩:=s.gen _ h
 rw[form _ hb, ←eq,map_mul,map_inv,map_mul,map_pow,map_mul,(eq _).mpr ha.1,
  one_mul,map_mul,map_pow,ef _ hb,ey,mul_inv_cancel]
section Descent
variable (A M:Subgroup P) [na:A.Normal] [IsMulCommutative A]
def Qg8:Subgroup (P→P) where
 carrier:={d|(∀m∈M,d m∈A)∧(∀a∈A,d a=1)∧
  ∀m∈M, ∀n∈M,d (m*n)=d m* (m*d n*m⁻¹)}
 one_mem':=⟨fun _ _=>A.one_mem,fun _ _=>rfl,by simp⟩
 mul_mem':=by
  intro d e hd he
  refine⟨fun m hm=>A.mul_mem (hd.1 m hm) (he.1 m hm),
   fun a ha=>by simp[hd.2.1 a ha,he.2.1 a ha],?_⟩
  intro m hm n hn
  simp only[EE,hd.2.2 _ hm _ hn,he.2.2 _ hm _ hn]
  rw[Ak (d m), ←Ak _ (e m),BC
   (na.conj_mem _ (hd.1 _ hn) m) (he.1 _ hm)]
  group
 inv_mem':=by
  intro d hd
  refine⟨fun m hm=>A.inv_mem (hd.1 m hm),fun a ha=>by simp[hd.2.1 a ha],?_⟩
  intro m hm n hn
  simp only[Pi.inv_apply,hd.2.2 _ hm _ hn]
  rw[BC (hd.1 _ hm) (na.conj_mem _ (hd.1 _ hn) m)]
  group
def gzB:Subgroup (Qg8 A M) where
 carrier:={d| ∃a∈A, ∀m∈M,(d:P→P) m=a*m*a⁻¹*m⁻¹}
 one_mem':=⟨1,A.one_mem,fun _ _=>by simp⟩
 mul_mem':=by
  rintro d e ⟨a,ha,hd⟩ ⟨b,hb,he⟩
  refine⟨a*b,A.mul_mem ha hb,fun m hm=>?_⟩
  change (d:P→P) m* (e:P→P) m=_
  rw[hd m hm,he m hm]
  have hcomm:=BC (na.conj_mem _ (A.inv_mem ha) m)
   (A.mul_mem hb (na.conj_mem _ (A.inv_mem hb) m))
  calc
   _=a* ((m*a⁻¹*m⁻¹) * (b*(m*b⁻¹*m⁻¹))):=by group
   _=_:=by rw[hcomm];group
 inv_mem':=by
  rintro d ⟨a,ha,hd⟩
  refine⟨a⁻¹,A.inv_mem ha,fun m hm=>?_⟩
  change ((d:P→P) m)⁻¹=_
  rw[hd m hm,show a*m*a⁻¹*m⁻¹=a*(m*a⁻¹*m⁻¹) by group,
   BC ha (na.conj_mem _ (A.inv_mem ha) m)]
  group
theorem Qg9:(gzB A M).Normal:=by
 refine⟨fun d hd e=>?_⟩
 obtain⟨a,ha,h⟩:=hd
 refine⟨a,ha,fun m hm=>?_⟩
 change (e:P→P) m* (d:P→P) m* ((e:P→P) m)⁻¹=_
 rw[BC (e.2.1 _ hm) (d.2.1 _ hm),Ax,h _ hm]
def Qdb (g:Ec (M:Set P)):Qg8 A M→*Qg8 A M:=
 Eo (fun d=>
  ⟨fun m=>Ac (g:P) ((d:P→P) (Ac (g:P)⁻¹ m)),by
   have hb: ∀m∈M,Ac (g:P)⁻¹ m∈M:=fun m hm=>
    (GC.mp ((Ec (M:Set P)).inv_mem g.2) _).mp hm
   refine⟨fun m hm=>na.conj_mem _ (d.2.1 _ (hb m hm)) _,?_,?_⟩
   ·intro a ha
    dsimp only
    rw[d.2.2.1 (Ac (g:P)⁻¹ a) (na.conj_mem _ ha (g:P)⁻¹),AB]
   ·intro m hm n hn
    dsimp only
    rw[Ag,d.2.2.2 _ (hb _ hm) _ (hb _ hn)]
    simp only[As]
    group⟩) (by
   intro d e
   apply Ad
   funext m
   exact Ag (Ac (g:P)) _ _)
theorem Qf3 (g:Ec (M:Set P)):
  gzB A M≤(gzB A M).comap (Qdb A M g):=by
 rintro d ⟨a,ha,h⟩
 refine⟨(g:P)*a*(g:P)⁻¹,na.conj_mem _ ha _,fun m hm=>?_⟩
 change (g:P) * (d:P→P) ((g:P)⁻¹*m*(g:P)⁻¹⁻¹) * (g:P)⁻¹=_
 rw[CT,h _ ((mem_normalizer_iff''.mp g.2 _).mp hm)]
 group
theorem Qix [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hb:gzB A M≠ ⊤) (x:Ec (M:Set P)):
  ∃d:Qg8 A M,d∉gzB A M∧
   Qdb A M x d/d∈gzB A M:=by
 have:Fact p.Prime:=⟨hp⟩
 have:=Qg9 A M
 let D:=Qg8 A M
 let B:=gzB A M
 let W:=Ec (M:Set P)
 let T:W→(D⧸B→*D⧸B):=
  fun g=>I3 B B (Qdb A M g) (Qf3 A M g)
 let _:MulAction W (D⧸B):=
  {smul:=fun g q=>T g q
   one_smul:=by
    intro q
    obtain⟨d,rfl⟩:=BX q
    change T 1 _=_
    have he:Qdb A M 1 d=d:=by
     apply Ad
     funext m
     change (1:P) * (d:P→P) ((1:P)⁻¹*m*(1:P)⁻¹⁻¹) *1⁻¹=(d:P→P) m
     simp
    exact Aj (Af B) he
   mul_smul:=by
    intro g h q
    obtain⟨d,rfl⟩:=BX q
    suffices Qdb A M (g*h) d=Qdb A M g (Qdb A M h d) from
     Aj (Af B) this
    apply Ad
    funext m
    change ((g:P)*h) * (d:P→P) (((g:P)*h)⁻¹*m*((g:P)*h)⁻¹⁻¹) * ((g:P)*h)⁻¹=
     (g:P)*((h:P)*(d:P→P) ((h:P)⁻¹*((g:P)⁻¹*m*(g:P)⁻¹⁻¹)*(h:P)⁻¹⁻¹)*(h:P)⁻¹)*(g:P)⁻¹
    simp only[Ct,CT,Ak]}
 have hpi:IsPGroup p (P→P):=by
  obtain⟨k,hk⟩:=FJ.mp hP
  exact fun f=>⟨k,Bi fun a=>by rw[Gf,hk,Fp]⟩
 have ht:Nontrivial (D⧸B):=by
  rw[←AI]
  exact fun h=>hb (AQ B h)
 obtain⟨n,hn,he⟩:=((hpi.to_subgroup D).to_quotient B).nontrivial_iff_card.mp ht
 obtain⟨q,hq,hne⟩:=(hP.to_subgroup W).exists_fixed_point_of_prime_dvd_card_of_fixed_point
  (D⧸B) (by rw[he];exact Cf p hn.ne') (a:=1) (fun g=>AB (T g))
 obtain⟨d,rfl⟩:=BX q
 refine⟨d,fun h=>hne ((Ai d).mpr h).symm,?_⟩
 exact Gw.mp (show(↑(Qdb A M x d):D⧸B)= ↑d from hq x)
end Descent
theorem Qi6 [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  {A M N:Subgroup P} [na:A.Normal] [IsMulCommutative A]
  (ham:A≤M) (hg:QaO A N) {x:P} (s:GzStep M N x p):
  QaO A M:=by
 have hb:gzB A M= ⊤ :=by
  by_contra h
  have hxi:x⁻¹∈Ec (M:Set P):=by
   apply(Ec (M:Set P)).inv_mem
   rw[GC]
   intro m
   exact⟨s.norm m,fun hm=>by simpa[Ak] using s.QjW _ hm⟩
  obtain⟨d,hnd,a,ha,e⟩:=Qix A M hp hP h ⟨x⁻¹,hxi⟩
  let f:=fun m=>(d:P→P) m*m
  have hm: ∀m∈M, ∀n∈M,f (m*n)=f m*f n:=by
   intro m hm n hn
   unfold f
   rw[d.2.2.2 _ hm _ hn];group
  have hd: ∀m∈M,f m*m⁻¹∈A:=fun m hm=>by simpa[f] using d.2.1 _ hm
  have hi: ∀m∈M,f (x*m*x⁻¹)=x*a*f m*(x*a)⁻¹:=by
   intro m hmem
   have he:=e m hmem
   change (x⁻¹*(d:P→P) (x⁻¹⁻¹*m*x⁻¹⁻¹⁻¹)*x⁻¹⁻¹) / (d:P→P) m=_ at he
   simp only[CT,div_eq_mul_inv] at he
   have hh:=An.mp he
   have hc:=BC (A.mul_mem ha (na.conj_mem _ (A.inv_mem ha) m))
    (d.2.1 _ hmem)
   unfold f
   calc
    _=x* (x⁻¹*(d:P→P) (x*m*x⁻¹)*x) *m*x⁻¹:=by group
    _=x* ((a*(m*a⁻¹*m⁻¹)) * (d:P→P) m) *m*x⁻¹:=by rw[hh];group
    _=_:=by rw[hc, ←Ak ((d:P→P) m) a,
     BC (d.2.1 _ hmem) ha];group
  obtain⟨F,hF,dF,eF⟩:=QhF hp hP ham hg s f hm hd ⟨x*a,na.conj_mem _ ha _,hi⟩
  obtain⟨b,hb,hbe⟩:=hg F hF dF (fun c hc=>by rw[eF _ (ham hc)];simp[f,d.2.2.1 c hc])
  apply hnd
  refine⟨b,hb,fun m hm'=>?_⟩
  have hh:=(eF m hm').symm.trans (hbe m (s.le hm'))
  change (d:P→P) m*m=b*m*b⁻¹ at hh
  rw[←hh,Ax]
 intro f hm hd he
 let d:Qg8 A M:=⟨fun m=>f m*m⁻¹,hd,fun a ha=>by simp[he _ ha],
  fun m hm' n hn=>by dsimp only;rw[hm _ hm' _ hn];group⟩
 have h:d∈gzB A M:=by rw[hb];trivial
 obtain⟨a,ha,e⟩:=h
 exact⟨a,ha,fun m hm'=>Bg (show f m*m⁻¹=a*m*a⁻¹*m⁻¹ from e _ hm')⟩
theorem QeH [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (A : Subgroup P) [A.Normal] [IsMulCommutative A] (hg : QaO A ⊤)
    (N : Subgroup P) (hn : A ≤ N) : QaO A N := by
  by_contra h
  let S := {M : Subgroup P | A ≤ M ∧ ¬ QaO A M}
  obtain ⟨M,⟨ham,hbad⟩,hmax⟩ := S.toFinite.exists_maximal ⟨N,hn,h⟩
  have hm : M ≠ ⊤ := fun he => hbad (he.symm ▸ hg)
  obtain ⟨K,x,s,hlt⟩ := Qf2 hp hP hm
  apply hbad
  refine Qi6 hp hP ham ?_ s
  by_contra hk
  exact hlt.not_ge (hmax (show K ∈ S from ⟨ham.trans s.le,hk⟩) s.le)
theorem Qg7 {A M:Subgroup P} [na:A.Normal] [IsMulCommutative A]
  (_ham:A≤M) (hg:QaO A M) {x:P} (hx: ∀a∈M,x*a*x⁻¹∈M)
  (f:P→P) (hm: ∀a∈M, ∀b∈M,f (a*b)=f a*f b)
  (hd: ∀a∈M,f a*a⁻¹∈A) (he: ∀a∈A,f a=1):
  ∃y:P,y*x⁻¹∈A∧ ∀a∈M,f (x*a*x⁻¹)=y*f a*y⁻¹:=by
 let g:P→P:=fun a=>x⁻¹*f (x*a*x⁻¹) *x
 have gm: ∀a∈M, ∀b∈M,g (a*b)=g a*g b:=by
  intro a ha b hb
  unfold g
  rw[show x*(a*b)*x⁻¹=x*a*x⁻¹*(x*b*x⁻¹) by group,hm _ (hx a ha) _ (hx b hb)]
  group
 have gd: ∀a∈M,g a*a⁻¹∈A:=by
  intro a ha
  convert na.conj_mem' _ (hd _ (hx a ha)) x using 1
  unfold g
  group
 have hf: ∀a∈M,a* (f a)⁻¹∈A:=by
  intro a ha
  simpa using A.inv_mem (hd a ha)
 let d:=fun a=>g a* (f a)⁻¹*a
 have hd': ∀a∈M,d a*a⁻¹∈A:=by
  intro a ha
  simpa[d,Ak] using A.mul_mem (gd a ha) (hf a ha)
 have dm: ∀a∈M, ∀b∈M,d (a*b)=d a*d b:=by
  intro a ha b hb
  have hh:(f a)⁻¹*a∈A:=by
   simpa[Ak] using na.conj_mem' _ (hf _ ha) a
  have hk:g b* (f b)⁻¹∈A:=by simpa[d] using hd' b hb
  have e:=BC hh hk
  unfold d
  rw[gm _ ha _ hb,hm _ ha _ hb]
  calc
   _=g a* ((g b*(f b)⁻¹) * ((f a)⁻¹*a)) *b:=by group
   _=_:=by rw[←e];group
 have de: ∀a∈A,d a=a:=by
  intro a ha
  simp[d,g,he _ (na.conj_mem _ ha _),he a ha]
 obtain⟨c,hc,hc'⟩:=hg d dm hd' de
 refine⟨x*c,na.conj_mem _ hc _,fun a ha=>?_⟩
 have hh:(f a)⁻¹*a∈A:=by simpa[Ak] using na.conj_mem' _ (hf _ ha) a
 have e:=hc' a ha
 change x⁻¹*f (x*a*x⁻¹) *x* (f a)⁻¹*a=c*a*c⁻¹ at e
 have hcomm:=BC (A.inv_mem hc) hh
 calc
  f (x*a*x⁻¹)=x* (x⁻¹*f (x*a*x⁻¹) *x* (f a)⁻¹*a) * ((f a)⁻¹*a)⁻¹*x⁻¹:=by group
  _=x* (c*f a* (c⁻¹* ((f a)⁻¹*a))) * ((f a)⁻¹*a)⁻¹*x⁻¹:=by
   rw[e,hcomm];group
  _=_:=by group
theorem Qcf [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (A:Subgroup P) [A.Normal] [IsMulCommutative A]
  (hg: ∀N:Subgroup P,A≤N→QaO A N):
  ∃f:P→*P,(∀a∈A,f a=1)∧ ∀a,f a*a⁻¹∈A:=by
 let S:={M:Subgroup P|A≤M∧ ∃f:P→P,
  (∀a∈M, ∀b∈M,f (a*b)=f a*f b)∧
  (∀a∈M,f a*a⁻¹∈A)∧(∀a∈A,f a=1)}
 have hs:S.Nonempty:=⟨A,Bk,fun _=>1,by simp,fun a ha=>by simpa using ha,
  fun _ _=>rfl⟩
 obtain⟨M,⟨ham,f,hm,hd,he⟩,hmax⟩:=S.toFinite.exists_maximal hs
 by_cases ht:M= ⊤
 ·subst M
  exact⟨Eo f (fun a b=>hm a EN b EN),he,fun a=>hd a EN⟩
 obtain⟨N,x,s,hlt⟩:=Qf2 hp hP ht
 have han:=ham.trans s.le
 obtain⟨F,hF,dF,eF⟩:=QhF hp hP ham (hg N han) s f hm hd
  (Qg7 ham (hg _ ham) s.norm f hm hd he)
 exact(hlt.not_ge (hmax (show N∈S from ⟨han,F,hF,dF,fun a ha=>
  (eF a (ham ha)).trans (he a ha)⟩) s.le)).elim
theorem Qiu [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (A:Subgroup P) [A.Normal] [IsMulCommutative A]
  (hg: ∀N:Subgroup P,A≤N→QaO A N) (ha:A≠ ⊥)
  (hz:Aa (Ae P)=p):
  ∃f:P→*P,(∀x,f x∈Ae P)∧ ∃a∈A,f a≠1:=by
 obtain⟨f,he,hd⟩:=Qcf hp hP A hg
 obtain⟨z,hzA,hz',hne⟩:=Qai hp hP A ha
 have hproper:f.range≠ ⊤ :=by
  intro e
  have hs:Av f:=Dy.mp e
  exact hne (Ce.mpr hs ((he z hzA).trans (AB f).symm))
 obtain⟨M,hm,hle⟩:=(Bt f.range).resolve_left hproper
 obtain⟨N,x,s,hs⟩:=Qf2 hp hP hm.1
 have hN:=hm.2 N hs
 subst N
 obtain⟨F,hF,hform,hfix,hx⟩:=s.QgS (fun _=>1) z (by simp) (by simp)
  (QcF hz hz').symm
 let g:=Eo F (fun a b=>hF a EN b EN)
 refine⟨g,fun a=>?_,f x*x⁻¹,hd x,?_⟩
 ·obtain⟨b,hb,k,rfl⟩:=s.gen a EN
  change F _∈Ae P
  rw[hform b hb k,AK]
  exact(Ae P).pow_mem hz' k
 ·have eh:g (f x)=1:=hfix _ (hle ⟨x,rfl⟩)
  have ex:g x=z:=hx
  rw[Ag,AG,eh,ex,AK,inv_ne_one]
  exact hne
theorem Qfu [Finite P] (hp : p.Prime) (_hP : IsPGroup p P)
    (A : Subgroup P) [na : A.Normal] [IsMulCommutative A]
    (hg : ∀ N : Subgroup P, A ≤ N → QaO A N)
    (t : P) (ht : t ∉ A) (htp : t^p ∈ A)
    (u : P) (hu : u ∈ A) (h : (u*t)^p = t^p) :
    ∃ a ∈ A, u*t = a*t*a⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  let N := A ⊔ At t
  let q := Af A
  have he : ∀ x : P, q x = 1 ↔ x ∈ A := fun x => Ai x
  have ht' : orderOf (q t) = p := BS (by rw [← AE, he]; exact htp)
    (fun e => ht ((he _).mp e))
  have s : GzStep A N t p := by
    refine ⟨BQ, (show At t ≤ N from Bc) (AU t), ?_,
      fun a ha => na.conj_mem _ ha _, ?_⟩
    · intro n hn
      obtain ⟨a,ha,b,hb,rfl⟩ := Ee.mp hn
      obtain ⟨k,rfl⟩ := C6.mpr hb
      exact ⟨a,ha,k,rfl⟩
    · intro k
      rw [← he, AE, ← AS, ht']
  have hc : ∀ a ∈ A, id (t*a*t⁻¹) = (u*t) * id a * (u*t)⁻¹ := by
    intro a ha
    change t*a*t⁻¹ = u*t*a*(u*t)⁻¹
    calc t*a*t⁻¹ = u*(t*a*t⁻¹)*u⁻¹ := by
            rw [BC hu (na.conj_mem _ ha t), Ax]
      _ = _ := by group
  obtain ⟨f,hf,hform,hfix,hft⟩ := s.QgS id (u*t) (fun _ _ _ _ => rfl) hc h.symm
  have hd : ∀ x ∈ N, f x * x⁻¹ ∈ A := by
    intro x hx
    obtain ⟨a,ha,k,rfl⟩ := s.gen _ hx
    rw [hform _ ha, ← he, Ag, AG, Ag, AE, Ag, (he _).mpr hu,
      AK, Ag, AE, id_eq, AX]
  obtain ⟨a,ha,heq⟩ := hg N s.le f hf hd hfix
  exact ⟨a,ha,hft.symm.trans (heq _ s.mem)⟩
theorem Qiw [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (_hn : ¬ IsMulCommutative P)
    (hz : Aa (Ae P) = p)
    (hc : ∀ f : P →* P, (∀ x, f x ∈ Ae P) → ∃ c : P, ∀ x, f x = x⁻¹ * (c * x * c⁻¹))
    (hall : ∀ H : Subgroup (MulAut P), IsPGroup p H → H ≤ (Ac : P →* MulAut P).range) :
    Qe1 p P := by
  intro x y hx hy hxy
  obtain ⟨A,hza,hxA,hyA,na,ca,ha⟩ := QeG hp hP x y hx hy hxy
  have hg := QeH hp hP A (Qi5 hP A ha hall)
  have hab : A ≠ ⊥ := by
    intro he
    have hzb : Ae P = ⊥ := FC.mpr (he ▸ hza)
    rw [hzb, JW] at hz
    exact hp.ne_one hz.symm
  obtain ⟨f,hf,a,ha',hne⟩ := Qiu hp hP A hg hab hz
  obtain ⟨t,ht⟩ := hc f hf
  have hs : gzSecond t := fun x => ⟨f x, hf x, by rw [ht, As]; group⟩
  have hnt : t ∉ A := by
    intro htA
    apply hne
    rw [ht, BC htA ha']
    group
  refine ⟨A,t,hza,hxA,hyA,hs,hnt,fun u hu e => ?_⟩
  obtain ⟨b,_,hb⟩ := Qfu hp hP A hg t hnt (hza (hs.Qah hz)) u hu e
  obtain ⟨v,hv,ev⟩ := hs b
  rw [As, An] at ev
  have hv' : u = v⁻¹ := by
    apply Bg (b := t)
    rw [hb]
    calc b*t*b⁻¹ = v⁻¹ * (b*v*t) * b⁻¹ := by rw [Ah.mp hv b]; group
      _ = v⁻¹*t := by rw [← ev]; group
  rw [hv']
  exact (Ae P).inv_mem hv
theorem Qe2 [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hz:Aa (Ae P)≤p)
  (hc: ∀f:P→*P,(∀x,f x∈Ae P)→ ∃c:P, ∀x,f x=x⁻¹* (c*x*c⁻¹)):
  ∃H:Subgroup (MulAut P),IsPGroup p H∧ ¬H≤(Ac:P→*MulAut P).range:=by
 by_contra h
 push Not at h
 have hZ:=QaY hp hP hn hz
 exact QhH hp hZ (Qiw hp hP hn hZ hc h)
theorem Qea [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hz:Aa (Ae P)≤p):
  ∃H:Subgroup (MulAut P),IsPGroup p H∧ ¬H≤(Ac:P→*MulAut P).range:=by
 by_cases hc: ∀f:P→*P,(∀x,f x∈Ae P)→ ∃c:P, ∀x,f x=x⁻¹* (c*x*c⁻¹)
 ·exact Qe2 hp hP hn hz hc
 ·push Not at hc
  obtain⟨f,hf,hnc⟩:=hc
  exact Qdn hp hP hn hz f hf (by push Not;exact hnc)
theorem Qeb [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hz:Aa (Ae P)≤p):Aa P≤Aa (MulAut P):=by
 obtain⟨H,hH,hn'⟩:=Qea hp hP hn hz
 have h1:=QbY (P:=P)
 have h2:=Qfs hp hP H hH hn'
 calc Aa P=Aa (Ac:P→*MulAut P).range*Aa (Ae P):=h1.symm
  _≤Aa (Ac:P→*MulAut P).range*p:=Bw _ hz
  _=p*Aa (Ac:P→*MulAut P).range:=BU _ _
  _≤Aa (MulAut P):=h2
end GaschutzOrder
end Proved_gaschutz_order
section Proved_muller_r1
section MullerR1
variable {p:ℕ} {P:Type} [Group P]
namespace MullerR1
theorem QV [Finite P] [hp:Fact p.Prime] (hP:IsPGroup p P) {M:Subgroup P}
  (hM:IsCoatom M) {Z:Type} [Group Z] (hZ:Aa Z=p):
  ∃f:P→*Z, ∀x,f x=1↔x∈M:=by
 have:Ao P:=hP.isNilpotent
 have hN:M.Normal:=(BI).normal_of_coatom M hM
 have hQ:IsPGroup p (P⧸M):=hP.to_quotient M
 have hnt:Nontrivial (P⧸M):=by
  rw[←AI]
  intro h
  exact hM.1 (AQ M h)
 obtain⟨n,hn,hc⟩:=hQ.nontrivial_iff_card.mp hnt
 obtain⟨g,hg⟩:=AV (G:=P⧸M) p
  (by rw[hc];exact Cf p hn.ne')
 let H:=(At g).comap (Af M)
 have hMH:M<H:=by
  refine B1 (fun x hx=>?_) (fun he=>?_)
  ·change (Af M x)∈At g
   rw[FE,(Ai x).mpr hx]
   exact El _
  ·obtain⟨x,hx⟩:=BX g
   have hxH:x∈H:=by
    change (Af M x)∈At g
    rw[FE,hx]
    exact AU g
   rw[←he] at hxH
   have h1:g=1:=by rw[←hx];exact(Ai x).mpr hxH
   rw[h1,HP] at hg
   exact hp.out.one_lt.ne hg
 have hHtop:H= ⊤ :=hM.2 H hMH
 have hall: ∀q:P⧸M,q∈At g:=by
  intro q
  obtain⟨x,rfl⟩:=BX q
  have hx:x∈H:=hHtop▸By x
  exact hx
 have hcard:Aa (P⧸M)=p:=(Df hall).symm.trans hg
 let e:=mulEquivOfPrimeCardEq hcard hZ
 refine⟨e.toMonoidHom.comp (Af M),fun x=>?_⟩
 simp only[Br,JV,J4,
  FE]
 exact Ai x
theorem QgR (F:P→*P) (h: ∀x,F x∈Ae P) (hk: ∀x,F (F x)=1):
  ∃a:MulAut P, ∀x,a x=x*F x:=by
 let a:MulAut P:=
  {toFun:=fun x=>x*F x
   invFun:=fun x=>x/F x
   left_inv:=by intro x;simp[hk]
   right_inv:=by intro x;simp[hk]
   map_mul':=by
    intro x y
    rw[Ag,Ak,Ak, ←Ak y,Ah.mp (h x) y,
     Ak]}
 exact⟨a,fun _=>rfl⟩
theorem Qba (α:MulAut P) {z:P} (hz:z∈Ae P):α z∈Ae P:=by
 rw[Ah] at hz⊢
 intro g
 have:g=α (α.symm g):=(G3 α g).symm
 rw[this, ←Ag, ←Ag,hz]
theorem Qjb [Finite P] [hp:Fact p.Prime] (hA:IsPGroup p (MulAut P))
  (hZ:Nat.card (center P)=p) (α:MulAut P): ∀z∈center P,α z=z:=by
 intro z hz
 by_cases h1:z=1
 ·rw[h1,map_one]
 have hzp:z^p=1:=by
  have:=pow_card_eq_one' (x:=(⟨z,hz⟩:center P))
  rw[hZ] at this
  exact congrArg Subtype.val this
 have hoz:orderOf z=p:=orderOf_eq_prime hzp h1
 have hle:zpowers z≤center P:=zpowers_le.mpr hz
 have heq:zpowers z=center P:=
  eq_of_le_of_card_ge hle (by rw[hZ,Nat.card_zpowers,hoz])
 have hαz:α z∈zpowers z:=heq▸Qba α hz
 obtain⟨k,hk⟩:=mem_powers_iff_mem_zpowers.mpr hαz
 simp only at hk
 have hn: ∀n:ℕ,(α^n) z=z^(k^n):=by
  intro n
  induction n with
  |zero=>simp
  |succ n ih=>
   rw[pow_succ',MulAut.mul_apply,ih,map_pow, ←hk, ←pow_mul,pow_succ',mul_comm]
 have:Finite (MulAut P):=inferInstance
 obtain⟨m,hm⟩:=hA.exists_card_eq
 have h1':z^(k^p^m)=z^1:=by
  rw[←hn, ←hm,pow_card_eq_one',pow_one,MulAut.one_apply]
 rw[pow_eq_pow_iff_modEq,hoz] at h1'
 have h2:((k^p^m:ℕ):ZMod p)=((1:ℕ):ZMod p):=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1'
 rw[Nat.cast_pow,ZMod.pow_card_pow] at h2
 have h3:k≡1 [MOD orderOf z]:=hoz▸(ZMod.natCast_eq_natCast_iff _ _ _).mp h2
 rw[←hk,(pow_eq_pow_iff_modEq).mpr h3,pow_one]
theorem Qbx (A:Type) [Group A] {H K:Subgroup A} (hp:p.Prime) (hHK:H≤K)
  (hi:H.index=p) (hK: ¬K≤H):K= ⊤ :=by
 have h:=IN hHK
 rw[hi] at h
 have hd:K.index∣p:=Dvd.intro_left _ h
 rcases(DC hp).mp hd with h1|h1
 ·exact En.mp h1
 ·rw[h1] at h
  have:H.relIndex K=1:=by
   have:=hp.pos
   nlinarith
  exact absurd (CK.mp this) hK
theorem Qdi [Finite P] (hcard:Aa (MulAut P)=Aa P):
  (Ac:P→*MulAut P).range.index=Aa (Ae P):=by
 have h1:=(Ac:P→*MulAut P).range.card_mul_index
 have h2:=(Ae P).card_mul_index
 have h3:=CB (Ac:P→*MulAut P)
 rw[Qh] at h3
 rw[hcard, ←h3, ←h2,BU] at h1
 have:0<(Ae P).index:=IE (JS)
 exact B2 this h1
theorem QjA [Finite P] [hp:Fact p.Prime] (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hn: ¬IsCyclic P) (hZ:Aa (Ae P)=p) (hZF:Ae P≤frattini P)
  (α:MulAut P) (hα: ∀x,x⁻¹*α x∈frattini P)
  (htop: ∀K:Subgroup (MulAut P),(Ac:P→*MulAut P).range≤K→α∈K→
   K= ⊤):
  p<Aa (Ae (MulAut P)):=by
 have hcent: ∀M:Subgroup P,IsCoatom M→ ∃τ∈Ae (MulAut P), ∃F:P→*P,
   (∀x,τ x=x*F x)∧(∀x,F x=1↔x∈M)∧(∀x,F x∈Ae P):=by
  intro M hM
  obtain⟨f,hf⟩:=QV hP hM hZ
  let F:P→*P:=(Ae P).subtype.comp f
  have hFc: ∀x,F x∈Ae P:=fun x=>(f x).2
  have hF1: ∀x,F x=1↔x∈M:=by
   intro x
   rw[←hf x]
   simp[F]
  have hΦ: ∀x∈frattini P,F x=1:=fun x hx=>(hF1 x).mpr (Ch hM hx)
  have hk: ∀x,F (F x)=1:=fun x=>hΦ _ (hZF (hFc x))
  obtain⟨τ,hτ⟩:=QgR F hFc hk
  refine⟨τ,?_,F,hτ,hF1,hFc⟩
  have hK:Am {τ}= ⊤ :=by
   apply htop
   ·rintro _ ⟨g,rfl⟩
    rw[AA]
    ext x
    rw[Aq,Aq,hτ,As,As,hτ,
     Ag,Ag,AG]
    have c1:=Ah.mp (hFc x) g⁻¹
    have c2:=Ah.mp (hFc g) (F x)
    rw[←c2,Ax]
    simp only[Ak]
    rw[c1]
   ·rw[AA]
    ext x
    rw[Aq,Aq,hτ,hτ,Ag,
     Qjb hA hZ α _ (hFc x)]
    congr 1
    have:α x=x* (x⁻¹*α x):=by group
    rw[this,Ag,hΦ _ (hα x),AD]
  rw[Ah]
  intro g
  have hg:g∈Am {τ}:=hK▸By g
  rw[AA] at hg
  exact hg
 have hnt:Nontrivial P:=by
  by_contra h
  rw[DU] at h
  exact hn EI
 obtain⟨M1,hM1, -⟩:=(Bt (⊥ :Subgroup P)).resolve_left Jw
 obtain⟨y,hy⟩: ∃y,y∉M1:=by
  by_contra h
  push Not at h
  exact hM1.1 (DE.mpr fun y _=>h y)
 have hzy:At y≠ ⊤ :=fun h=>hn ⟨⟨y,fun x=>(h▸By x:x∈At y)⟩⟩
 obtain⟨M2,hM2,hyM2⟩:=(Bt (At y)).resolve_left hzy
 obtain⟨x,hx1,hx2⟩: ∃x,x∈M1∧x∉M2:=by
  by_contra h
  push Not at h
  rcases hM1.le_iff.mp h with h'|h'
  ·exact hM2.1 h'
  ·exact hy (h'▸hyM2 (AU y))
 obtain⟨τ1,hτ1c,F1,hτ1,hF1,hF1c⟩:=hcent M1 hM1
 obtain⟨τ2,hτ2c,F2,hτ2,hF2, -⟩:=hcent M2 hM2
 by_contra hle
 push Not at hle
 have hτ1ne:τ1≠1:=by
  intro h
  have:=hτ1 y
  rw[h,AY,left_eq_mul] at this
  exact hy ((hF1 y).mp this)
 obtain⟨k,hk⟩:=(hA.to_subgroup (Ae (MulAut P))).exists_card_eq
 have hcard:Aa (Ae (MulAut P))=p:=by
  rcases JT k 2 with h|h
  ·interval_cases k
   ·exfalso
    rw[Cc] at hk
    have:=Dh _ hk
    exact hτ1ne (BR.mp (this▸hτ1c))
   ·rw[hk,BO]
  ·exfalso
   have:p^2≤p^k:=Cr hp.out.pos h
   have:p<p^2:=by
    rw[sq];exact lt_mul_left hp.out.pos hp.out.one_lt
   omega
 have hτ1p:τ1^p=1:=by
  have:=BD (x:=(⟨τ1,hτ1c⟩:Ae (MulAut P)))
  rw[hcard] at this
  exact Aj Az this
 have hcy:At τ1=Ae (MulAut P):=
  AH (Ba.mpr hτ1c)
   (by rw[hcard,AZ,BS hτ1p hτ1ne])
 obtain⟨j,hj⟩:=C6.mpr (hcy▸hτ2c:τ2∈At τ1)
 simp only at hj
 have hfix:τ1 (F1 x)=F1 x:=by
  rw[hτ1,(hF1 _).mpr (Ch hM1 (hZF (hF1c x))),AD]
 have h1:=NilReduction.Qdh τ1 (hτ1 x) hfix j
 rw[hj,hτ2,(hF1 x).mpr hx1,EA,AD,GB] at h1
 exact hx2 ((hF2 x).mp h1)
section Extra
open scoped commutatorElement
variable [Finite P] [hp:Fact p.Prime]
theorem Qbz (hP:IsPGroup p P) (hZ:Aa (Ae P)=p)
  (hΦ:frattini P≤Ae P):
  (∀x y:P, ⁅x,y⁆ ∈Ae P)∧ ∀x:P,x^p∈Ae P:=by
 have aux (t:P) (ht: ∀f:P→*Ae P,f t=1):t∈Ae P:=by
  apply hΦ
  simp only[frattini,Order.radical,Fn,IY]
  intro M hM
  obtain⟨f,hf⟩:=QV hP hM hZ
  exact(hf _).mp (ht _)
 constructor
 ·intro x y
  apply aux
  intro f
  rw[CA,AJ]
  exact Ad (Ah.mp (f y).property (f x))
 ·intro x
  apply aux
  intro f
  rw[AE, ←hZ]
  exact BD
omit hp in
private lemma mr_bdd {G:Type} [Group G] [Finite G] (h:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup G,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa G),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd h.one_lt (hk▸H.card_le_card_group)
theorem Qby (hP:IsPGroup p P) (hZ:Aa (Ae P)=p)
  {M:Subgroup P} (hm:IsCoatom M):M.index=p:=by
 obtain⟨f,hf⟩:=QV hP hm hZ
 have he:M=f.ker:=KO fun x=>(hf x).symm
 have hd:M.index∣p:=by
  rw[he,CB, ←hZ]
  exact f.range.card_subgroup_dvd_card
 exact((DC hp.out).mp hd).resolve_left (one_lt_index_of_ne_top hm.1).ne'
theorem Qep (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hn: ¬IsMulCommutative P) (hr:Qu p (MulAut P)=Qu p P)
  (hZ:Aa (Ae P)=p) (hΦ:frattini P≤Ae P):
  ∃E:Subgroup P,IsCoatom E∧Qa p E:=by
 obtain⟨hc,ht⟩:=Qbz hP hZ hΦ
 let c:=(Ac:P→*MulAut P)
 have hi:Qa p c.range:=by
  constructor
  ·rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
   rw[←AJ, ←CA]
   exact Au.mp (show⁅x,y⁆ ∈c.ker by rw[Qh];exact hc x y)
  ·rintro _ ⟨x,rfl⟩
   rw[←AE]
   exact Au.mp (show x^p∈c.ker by rw[Qh];exact ht x)
 obtain⟨k,hk⟩:=(hA.to_subgroup c.range).exists_card_eq
 have hle:k≤Qu p (MulAut P):=Gy (mr_bdd hp.out) ⟨c.range,hi,hk⟩
 rw[hr] at hle
 have hb:Qa p (⊥ :Subgroup P):=by simp[Qa]
 have hs:{k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}.Nonempty:=
  ⟨0, ⊥,hb,by simp⟩
 obtain⟨E,hel,hE⟩:=Fx hs (mr_bdd hp.out)
 have he:E≠ ⊤ :=by
  intro h
  exact hn ⟨⟨fun x y=>hel.1 x (h.ge (By _)) y (h.ge (By _))⟩⟩
 obtain⟨M,hm,hem⟩:=(Bt E).resolve_left he
 have hm':Aa M=Aa c.range:=by
  apply B2 hp.out.pos
  rw[←Qby hP hZ hm,M.card_mul_index,Qby hP hZ hm,
   ←hZ, ←CB,Qh,B0]
 have h:E=M:=AH hem (by
  rw[hm',hk,hE]
  exact CQ hp.out.one_lt.le hle)
 exact⟨E,h.symm▸hm,hel⟩
theorem QgQ (hP:IsPGroup p P) (hn: ¬IsMulCommutative P)
  (hZ:Aa (Ae P)=p) (hΦ:frattini P≤Ae P)
  {E:Subgroup P} (he:IsCoatom E) (hel:Qa p E)
  {x:P} (hx:x∉E):
  ∃M K:Subgroup P,M.Normal∧M.IsComplement' K∧Aa K=p∧
   IsMulCommutative M∧x∈M∧(∀k:K,k≠1→ ⁅k.val,x⁆ ≠1)∧
   (∀m∈M, ∃n:ℤ, ∃z∈Ae P,m=x^n*z):=by
 have gen (H:Subgroup P) (hle:E≤H) (hh:x∈H):H= ⊤ :=
  he.2 H (B1 hle fun h=>hx (h.ge hh))
 have cent (z:P) (hz:z∈E) (h:z*x=x*z):z∈Ae P:=by
  have ht:Am {z}= ⊤ :=
   gen _ (fun t ht=>AA.mpr (hel.1 t ht z hz))
    (AA.mpr h.symm)
  exact Ah.mpr fun g=>AA.mp (ht.ge (By _))
 obtain⟨y,hy,hny⟩: ∃y∈E,y*x≠x*y:=by
  by_contra! h
  have hc:x∈Ae P:=by
   have ht:Am {x}= ⊤ :=
    gen _ (fun t ht=>AA.mpr (h t ht))
     (AA.mpr rfl)
   exact Ah.mpr fun g=>AA.mp (ht.ge (By _))
  exact hn (G0.mp (gen _ (fun t ht=>cent t ht (h t ht)) hc))
 have hc:=(Qbz hP hZ hΦ).1
 let f:P→*Ae P:=
  {toFun:=fun t=>⟨⁅t,x⁆,hc t x⟩
   map_one':=Ad (AJ.mpr (by simp))
   map_mul':=by
    intro a b
    apply Ad
    change⁅a*b,x⁆ = ⁅a,x⁆ * ⁅b,x⁆
    rw[D8,Ah.mp (hc b x) a,
     Ax,Ah.mp (hc a x) _]}
 have mem (t:P):t∈f.ker↔t*x=x*t:=by
  rw[Au, ←KK, ←AJ]
  rfl
 have hfy:f y≠1:=fun h=>hny ((mem y).mp h)
 have hr:f.range= ⊤ :=DE.mpr fun t _=>
  (Ba.mpr (show f y∈f.range from ⟨y,rfl⟩)) (Be hZ hfy)
 have hy1:y≠1:=fun h=>hfy (h▸AB f)
 have hk:Aa (At y)=p:=(AZ _).trans
  (BS (hel.2 y hy) hy1)
 have hd:Disjoint f.ker (At y):=by
  apply FN.mpr
  intro g hg hgy
  by_contra hg1
  obtain⟨n,hn'⟩:=A2.mp (Be hk
   (g:=⟨g,hgy⟩) (g':=⟨y,AU _⟩) (fun h=>hg1 (Aj Az h)))
  exact hfy (Au.mp ((show g^n=y from Aj Az hn')▸
   f.ker.zpow_mem hg n))
 have hs:f.ker.IsComplement' (At y):=isComplement'_of_card_mul_and_disjoint
  (by rw[hk, ←hZ, ←f.ker.card_mul_index,CB,hr,Ig]) hd
 have hxm:=(mem x).mpr rfl
 obtain⟨u,hu⟩:=QV hP he hZ
 have ux:u x≠1:=fun h=>hx ((hu x).mp h)
 have decomp (m:P) (hm:m∈f.ker): ∃n:ℤ, ∃z∈Ae P,m=x^n*z:=by
  obtain⟨n,h⟩:=A2.mp (Be hZ ux (g':=u m))
  have hz:(x^n)⁻¹*m∈E:=(hu _).mp (by rw[Ag,AG,Cg,h,Bm])
  refine⟨n,_,cent _ hz ((mem _).mp (f.ker.mul_mem (f.ker.inv_mem
   (f.ker.zpow_mem hxm n)) hm)),(A0 _ _).symm⟩
 refine⟨_,_,inferInstance,hs,hk,?_,hxm,?_,decomp⟩
 ·constructor
  constructor
  intro a b
  apply Ad
  change a.val*b.val=b.val*a.val
  obtain⟨n,z,hz,ha⟩:=decomp a a.property
  rw[ha]
  exact(((show Commute b.val x from (mem _).mp b.property).zpow_right n).mul_right
   (show Commute b.val z from Ah.mp hz _)).symm.eq
 ·intro k hkn h
  exact hkn (Ad (FN.mp hd
   ((mem _).mpr (AJ.mp h)) k.property))
open SemidirectProduct
def QiB {H L:Type} [Group H] [Group L] (φ:L→*MulAut H)
  (ha:IsMulCommutative H):MulAut (H⋊[φ] L) where
 toFun g:=⟨g.left⁻¹,g.right⟩
 invFun g:=⟨g.left⁻¹,g.right⟩
 left_inv g:=A5 (CT _) rfl
 right_inv g:=A5 (CT _) rfl
 map_mul' g h:=by
  apply A5
  ·change (g.left*φ g.right h.left)⁻¹=g.left⁻¹*φ g.right h.left⁻¹
   rw[AG,Ct,ha.is_comm.comm]
  ·rfl
omit [Finite P] in
theorem QhU (hA:IsPGroup p (MulAut P)) (hn: ¬IsMulCommutative P)
  {M K:Subgroup P} [M.Normal] (hc:M.IsComplement' K) (hk:Aa K=p)
  (ha:IsMulCommutative M) (hP:IsPGroup p P):p=2:=by
 by_contra hne
 have hcop:=(Fq hp.out Es).mpr hne
 let e:=Jp hc
 let φ:=M.normalizerMonoidHom.comp (Fo (show K≤Ec M by
  rw[M.normalizer_eq_top];exact E3))
 let a:=QiB φ ha
 have ht:a^2=1:=by
  rw[sq]
  exact Ay fun g=>A5 (CT g.left) rfl
 have hi:a=1:=CL.mp (B3
  ((hA.of_equiv (Cn e.symm)).orderOf_coprime hcop a) HT
  (A4 ht))
 have hb:M= ⊥ :=by
  apply FC.mpr
  intro x hx
  have hm:(⟨x,hx⟩:M)⁻¹=⟨x,hx⟩:=
   Aj DA (Aw hi (Hn (φ:=φ) (⟨x,hx⟩:M)))
  have ht':x^2=1:=by rw[sq,Dg];exact Aj Az hm
  exact BR.mpr (CL.mp (B3
   (hP.orderOf_coprime hcop x) HT (A4 ht')))
 have hcard:Aa P=p:=by rw[←hc.card_mul_card,hb,hk];simp
 have:IsCyclic P:=C9 hcard
 exact hn Fj
theorem QhV {H L:Type} [Group H] [Group L] (φ:L→*MulAut H)
  (hk:Aa L=2) (ha:IsMulCommutative H)
  (hi: ∀k:L,k≠1→ ∀m:H,φ k m=m⁻¹)
  (hx: ∃x:H,x^2≠1):
  ∃F:H⋊[φ] L→*MulAut (H⋊[φ] L),Ap F:=by
 classical
 let t (a:H) (k:L):=if k=1 then 1 else a
 have ht (a:H) (i j:L):t a (i*j)=t a i*φ i (t a j):=by
  by_cases hi':i=1
  ·simp[t,hi']
  by_cases hj:j=1
  ·simp[t,hj]
  have hij:=((Ds (1:L)).mp hk).unique hi' hj
  have h1:i*j=1:=by rw[←hij, ←sq, ←hk];exact BD
  simp[t,h1,hi',hj,hi i hi']
 let act (w g:H⋊[φ] L):H⋊[φ] L:=
  ⟨φ w.right g.left*t w.left g.right,g.right⟩
 have one (g:H⋊[φ] L):act 1 g=g:=by
  refine A5 ?_ rfl
  change φ 1 g.left*t 1 g.right=g.left
  simp[t]
 have comp (w v g:H⋊[φ] L):act (w*v) g=act w (act v g):=by
  refine A5 ?_ rfl
  change φ (w.right*v.right) g.left*t (w.left*φ w.right v.left) g.right=
   φ w.right (φ v.right g.left*t v.left g.right) *t w.left g.right
  rw[Ag,Aq,Ag,Ak]
  by_cases hg:g.right=1
  ·simp[t,hg]
  simp only[t,ID hg]
  rw[ha.is_comm.comm w.left]
 have mult (w g h:H⋊[φ] L):act w (g*h)=act w g*act w h:=by
  refine A5 ?_ rfl
  change φ w.right (g.left*φ g.right h.left) *t w.left (g.right*h.right)=
   φ w.right g.left*t w.left g.right*
    φ g.right (φ w.right h.left*t w.left h.right)
  have:IsCyclic L:=C9 hk
  have eq:=(Fj (α:=L)).is_comm.comm w.right g.right
  rw[Ag,ht,Ag, ←Aq, ←Ag,eq,Ag,Aq]
  simp only[Ak]
  rw[←Ak (φ g.right (φ w.right h.left)),ha.is_comm.comm _ (t w.left g.right),
   Ak]
 let F:H⋊[φ] L→*MulAut (H⋊[φ] L):=
  {toFun:=fun w=>
    {toFun:=act w
     invFun:=act w⁻¹
     left_inv:=fun g=>by rw[←comp,Bm,one]
     right_inv:=fun g=>by rw[←comp,AX,one]
     map_mul':=mult w}
   map_one':=Ay one
   map_mul':=fun w v=>Ay (comp w v)}
 refine⟨F,(BB _).mpr ?_⟩
 intro w hw
 have he (g:H⋊[φ] L):φ w.right g.left*t w.left g.right=g.left:=
  Aj DA (Aw hw g)
 obtain⟨k,hk',-⟩:=(Ds (1:L)).mp hk
 apply A5
 ·simpa[t,hk'] using he (GZ k)
 ·change w.right=1
  by_contra hn
  obtain⟨x,hx⟩:=hx
  apply hx
  rw[sq,Dg]
  simpa[t,hi _ hn] using he (Hn x)
omit hp in
theorem Qgf {M K:Subgroup P} [M.Normal] (hc:M.IsComplement' K)
  (hk:Aa K=2) (ha:IsMulCommutative M)
  (hi: ∀k:K,k≠1→ ∀m:M,k.val*m.val*k.val⁻¹=m.val⁻¹)
  (hx: ∃x:M,x^2≠1) (hcard:Aa (MulAut P)=Aa P):
  Nonempty (MulAut P≃*P):=by
 let φ:=M.normalizerMonoidHom.comp (Fo (show K≤Ec M by
  rw[M.normalizer_eq_top];exact E3))
 let e:=Jp hc
 obtain⟨F,hF⟩:=QhV φ hk ha (fun k h m=>Ad (hi k h m)) hx
 let g:=(Cn e).toMonoidHom.comp (F.comp e.symm.toMonoidHom)
 have hg:Ap g:=(Cn e).injective.comp (hF.comp e.symm.injective)
 exact⟨(A9 g ((BF g).mpr
  ⟨hg,hcard.symm⟩)).symm⟩
theorem Qbb (hP:IsPGroup p P)
  (hA:IsPGroup p (MulAut P)) (hn: ¬IsMulCommutative P) (hZ:Aa (Ae P)=p)
  (hΦ:frattini P≤Ae P) (hr:Qu p (MulAut P)=Qu p P)
  (hcard:Aa (MulAut P)=Aa P):Nonempty (MulAut P≃*P):=by
 obtain⟨E,he,hel⟩:=Qep hP hA hn hr hZ hΦ
 have hp2:p=2:=by
  obtain⟨x,hx⟩: ∃x,x∉E:=by
   by_contra! hall
   exact he.1 (DE.mpr fun t _=>hall t)
  obtain⟨M,K,hM,hc,hk,ha,-⟩:=QgQ hP hn hZ hΦ he hel hx
  exact QhU hA hn hc hk ha hP
 subst hp2
 obtain⟨x,hx⟩: ∃x:P,x^2≠1:=by
  by_contra! hall
  have inv (g:P):g⁻¹=g:=Dg.mp (by rw[←sq,hall])
  refine hn ⟨⟨fun a b=>?_⟩⟩
  exact(inv (a*b)).symm.trans ((Ct a b).trans (by rw[inv,inv]))
 obtain⟨M,K,hM,hc,hk,ha,hxm,hkm,hd⟩:=
  QgQ hP hn hZ hΦ he hel (show x∉E from fun h=>hx (hel.2 _ h))
 refine Qgf hc hk ha ?_ ⟨⟨x,hxm⟩,fun h=>hx (Aj Az h)⟩ hcard
 intro k hkn m
 obtain⟨hc',ht⟩:=Qbz hP hZ hΦ
 have hi:Ac k.val x=x⁻¹:=by
  have eq: ⁅k.val,x⁆ =(x^2)⁻¹:=Aj Az
   (((Ds (1:Ae P)).mp hZ).unique
    (y₁:=⟨_,hc' k.val x⟩) (y₂:=⟨_,(Ae P).inv_mem (ht x)⟩)
    (fun h=>hkm k hkn (Aj Az h))
    (fun h=>hx (inv_eq_one.mp (Aj Az h))))
  rw[D4,eq,sq,Ct,Ak,Bm,AD]
 obtain⟨n,z,hz,hm⟩:=hd m m.property
 have hz2:z^2=1:=by
  have h:=BD (x:=(⟨z,hz⟩:Ae P))
  rw[hZ] at h
  exact Aj Az h
 have hz':z⁻¹=z:=Dg.mp (by rwa[←sq])
 have hzfix:Ac k.val z=z:=by
  rw[As,Ah.mp hz,Ax]
 change Ac k.val m.val=m.val⁻¹
 rw[hm,Ag,Cg,hi,hzfix,Ct,hz',inv_zpow,Ah.mp hz]
end Extra
section Descent
variable (A M:Subgroup P) [na:A.Normal] [IsMulCommutative A]
end Descent
def Qfa (P:Type) [Group P]:Prop:=
 ∀M:Subgroup P,IsCoatom M→ ∃x:P,gzSecond x∧Am {x}=M
def QjO (x y:P):Prop:=
 gzSecond x∧gzSecond y∧x*y=y*x∧x∉Ae P∧ ∀n:ℕ,y*x^n∉Ae P
theorem Qge [Finite P] [hp:Fact p.Prime] (hP:IsPGroup p P)
  (hA:IsPGroup p (MulAut P)) (hn: ¬IsCyclic P) (hz:Aa (Ae P)=p)
  (hZF:Ae P≤frattini P) (hcard:Aa (MulAut P)=Aa P)
  (hs:Aa (Ae (MulAut P))≤p):Qfa P:=by
 intro M hM
 obtain⟨f,hf⟩:=QV hP hM hz
 let F:P→*P:=(Ae P).subtype.comp f
 have hc (x):F x∈Ae P:=(f x).property
 have hk (x):F x=1↔x∈M:=by rw[←hf x];simp[F]
 obtain⟨α,hα⟩:=QgR F hc (fun x=>
  (hk _).mpr (Ch hM (hZF (hc _))))
 have hi:α∈(Ac:P→*MulAut P).range:=by
  by_contra hout
  refine hs.not_gt (QjA hP hA hn hz hZF α ?_ ?_)
  ·intro x
   rw[hα,Ck]
   exact hZF (hc x)
  ·intro K hK hαK
   exact Qbx (MulAut P) hp.out hK (by rw[Qdi hcard,hz])
    (fun h=>hout (h hαK))
 obtain⟨x,rfl⟩:=hi
 refine⟨x,fun y=>⟨F y,hc y,hα y⟩,?_⟩
 ext g
 have h:=hα g
 rw[As,An] at h
 rw[AA, ←hk,h,mul_right_cancel_iff,left_eq_mul]
theorem Qja [Finite P] (hn: ¬IsCyclic P) (hr:Qfa P)
  (hΦ: ¬frattini P≤Ae P): ∃x y:P,QjO x y:=by
 have hct:Am (frattini P:Set P)≠ ⊤ :=
  fun h=>hΦ (centralizer_eq_top_iff_subset.mp h)
 obtain⟨M,hM,hle⟩:=(Bt _).resolve_left hct
 obtain⟨b,hb⟩: ∃b,b∉M:=by
  by_contra! h
  exact hM.1 (DE.mpr fun a _=>h a)
 have hproper:At b≠ ⊤ :=fun h=>hn
  (Bv.mpr ⟨b,h⟩)
 obtain⟨N,hN,hbN⟩:=(Bt _).resolve_left hproper
 obtain⟨x,hx,hcx⟩:=hr N hN
 obtain⟨y,hy,hcy⟩:=hr M hM
 have hxc:x∈Am (frattini P:Set P):=by
  apply AC.mpr
  intro u hu
  exact AA.mp (hcx.ge (Ch hN hu))
 refine⟨x,y,hx,hy,AA.mp (hcy.ge (hle hxc)),?_,?_⟩
 ·intro h
  exact hN.1 (hcx.symm.trans (DE.mpr fun g _=>
   AA.mpr (Ah.mp h g)))
 ·intro n h
  have hbx:Commute b x:=AA.mp (hcx.ge (hbN (AU b)))
  apply hb
  rw[←hcy,AA]
  apply Bg (b:=x^n)
  rw[Ak,Ah.mp h,Ak, ←(hbx.pow_right n).eq,Ak]
theorem QiA [Finite P] [hp : Fact p.Prime]
    (hz : Aa (Ae P) = p) (hcard : Aa (MulAut P) = Aa P)
    (hs : Aa (Ae (MulAut P)) ≤ p) {x y : P} (hxy : QjO x y)
    {A : Subgroup P} (hx : x ∈ A) (hy : y ∈ A) (ha : Am (A : Set P) ≤ A) :
    QaO A ⊤ := by
  intro f hf hd hfix
  let F : P →* P := Eo f (fun a b => hf a EN b EN)
  have hinj : Ap F := by
    apply (BB F).mpr
    intro g hg
    have he : f g = 1 := hg
    have h := hd g EN
    rw [he,AK,inv_mem_iff] at h
    exact (hfix g h).symm.trans he
  let α : MulAut P := A9 F ⟨hinj,CJ hinj⟩
  by_cases hi : α ∈ (Ac : P →* MulAut P).range
  · obtain ⟨a,he⟩ := hi
    have e (g : P) : a*g*a⁻¹ = f g := Aw he g
    exact ⟨a,ha (AC.mpr fun g hg =>
      (An.mp ((e g).trans (hfix _ hg))).symm),fun g _ => (e g).symm⟩
  have cent (u : P) (hu : u ∈ A) (hc : gzSecond u) : Ac u ∈ Ae (MulAut P) := by
    have htop : Am {Ac u} = ⊤ := by
      refine Qbx _ hp.out (H := (Ac : P →* MulAut P).range) ?_
        ((Qdi hcard).trans hz) (fun h => hi (h ?_))
      · rintro _ ⟨g,rfl⟩
        obtain ⟨z,hz',he⟩ := hc g
        have hz1 : Ac z = 1 := Au.mp (Qh.ge hz')
        have e := Aj Ac he
        rw [As,Ag,Ag,AG,Ag,hz1,AD,
          An] at e
        exact AA.mpr e.symm
      · rw [AA]
        apply Ay
        intro g
        have hu' : α u = u := hfix u hu
        rw [Aq,Aq,As,As,
          Ag,Ag,AG,hu']
    exact Ah.mpr fun g => AA.mp (htop.ge (By _))
  obtain ⟨hxx,hyy,-,hxz,hind⟩ := hxy
  have ho : orderOf (Ac x) = p := BS
    (by rw [← AE]; exact Au.mp (Qh.ge (hxx.Qah hz)))
    (fun h => hxz (Qh.le (Au.mpr h)))
  have he : At (Ac x) = Ae (MulAut P) :=
    AH (Ba.mpr (cent x hx hxx)) (by rw [AZ,ho]; exact hs)
  obtain ⟨n,hn⟩ := C6.mpr
    (he.ge ((Ae (MulAut P)).inv_mem (cent y hy hyy)))
  have hn' : Ac x ^ n = (Ac y)⁻¹ := hn
  apply (hind n).elim
  rw [← Qh,Au,Ag,AE,hn',AX]
theorem Qeo [Finite P] [hp : Fact p.Prime] (hP : IsPGroup p P)
    (hz : Aa (Ae P) = p) (hr : Qfa P) {x y : P} (hxy : QjO x y)
    {A : Subgroup P} [A.Normal] [IsMulCommutative A] (hza : Ae P ≤ A)
    (hx : x ∈ A) (hy : y ∈ A) (hg : QaO A ⊤) : False := by
  obtain ⟨hxx,hyy,-,hxz,hind⟩ := hxy
  have good := QeH hp.out hP A hg
  obtain ⟨f,hf,hd⟩ := Qcf hp.out hP A good
  have hproper : f.range ≠ ⊤ := by
    intro he
    have hi := Ce.mpr (Dy.mp he)
    exact hxz ((hi ((hf x hx).trans (AB f).symm)) ▸ (Ae P).one_mem)
  obtain ⟨M,hm,hmf⟩ := (Bt f.range).resolve_left hproper
  obtain ⟨t,ht,htM⟩ := hr M hm
  have hta : t ∉ A := by
    intro ha
    have ham : A ≤ M := fun u hu => htM.le (AA.mpr
      (BC hu ha))
    apply hm.1
    refine DE.mpr fun g _ => ?_
    exact M.inv_mem_iff.mp ((M.mul_mem_cancel_left (hmf ⟨g,rfl⟩)).mp (ham (hd g)))
  let N : A →* P := Eo (fun u => (u.val*t)^p * (t^p)⁻¹) (by
    intro u v
    change ((u:P)*v*t)^p*(t^p)⁻¹ = ((u:P)*t)^p*(t^p)⁻¹ * (((v:P)*t)^p*(t^p)⁻¹)
    have he := QeZ (A := A) t ((v:P)*t) u (by simp) u.2 p
    rw [Ak (u:P), ← he]; group)
  have ker (u : A) (hu : N u = 1) : u.val ∈ Ae P := by
    have e : (u.val*t)^p = t^p := Cw.mp hu
    obtain ⟨b,_,hb⟩ := Qfu hp.out hP A good t hta (hza (ht.Qah hz)) u u.property e
    obtain ⟨v,hv,ev⟩ := ht b
    rw [As,An] at ev
    have hv' : u.val = v⁻¹ := by
      apply Bg (b := t)
      rw [hb]
      calc b*t*b⁻¹ = v⁻¹ * (b*v*t) * b⁻¹ := by rw [Ah.mp hv b]; group
        _ = v⁻¹*t := by rw [← ev]; group
    rw [hv']
    exact (Ae P).inv_mem hv
  let a : A := ⟨x,hx⟩
  let b : A := ⟨y,hy⟩
  have nx : N a ∈ Ae P := (Ae P).mul_mem ((hxx.mul ht).Qah hz)
    ((Ae P).inv_mem (ht.Qah hz))
  have ny : N b ∈ Ae P := (Ae P).mul_mem ((hyy.mul ht).Qah hz)
    ((Ae P).inv_mem (ht.Qah hz))
  have hne : (⟨N a,nx⟩ : Ae P) ≠ 1 :=
    fun h => hxz (ker a (Aj Az h))
  obtain ⟨n,hn⟩ := Fv
    (g' := (⟨(N b)⁻¹,(Ae P).inv_mem ny⟩ : Ae P)) hz hne
  have hn' : N a ^ n = (N b)⁻¹ := Aj Az hn
  exact hind n (ker (b*a^n) (by rw [Ag,AE,hn',AX]))
end MullerR1
theorem QhE [Finite P] (hp : p.Prime) (hE : Qam p P) (hS : Qo p P)
    (hz : Aa (Ae P) ≤ p) (hcard : Aa (MulAut P) = Aa P)
    (hfix : IsEmpty (MulAut P ≃* P)) : p < Aa (Ae (MulAut P)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hP, hA, hn, hr⟩ := hE
  have hncyc : ¬ IsCyclic P := fun h => hn Fj
  have hnt : Nontrivial P := by
    by_contra h
    rw [DU] at h
    exact hncyc EI
  have hZnt : Nontrivial (Ae P) := hP.center_nontrivial
  have hZ : Aa (Ae P) = p := by
    obtain ⟨k, hk⟩ := (hP.to_subgroup (Ae P)).exists_card_eq
    have h1 : 1 < Aa (Ae P) := CM
    rcases JT k 2 with h | h
    · interval_cases k
      · rw [hk, Cc] at h1
        exact absurd h1 (lt_irrefl 1)
      · rw [hk, BO]
    · exfalso
      have : p ^ 2 ≤ p ^ k := Cr hp.pos h
      have : p < p ^ 2 := by
        rw [sq]; exact lt_mul_left hp.pos hp.one_lt
      omega
  have hZF : Ae P ≤ frattini P := by
    intro z hzc
    apply hS z hzc
    have := BD (x := (⟨z, hzc⟩ : Ae P))
    rw [hZ] at this
    exact Aj Az this
  by_contra! hs
  by_cases hΦ : frattini P ≤ Ae P
  · exact hfix.false (MullerR1.Qbb hP hA hn hZ hΦ hr hcard).some
  have hreal := MullerR1.Qge hP hA hncyc hZ hZF hcard hs
  obtain ⟨x,y,hxy⟩ := MullerR1.Qja hncyc hreal hΦ
  obtain ⟨A,hza,hx,hy,na,ca,ha⟩ :=
    QeG hp hP x y hxy.1 hxy.2.1 hxy.2.2.1
  have hg := MullerR1.QiA hZ hcard hs hxy hx hy ha
  exact MullerR1.Qeo hP hZ hreal hxy hza hx hy hg
end MullerR1
end Proved_muller_r1
section Proved_q_mono
namespace BG
open scoped commutatorElement
variable {p:ℕ} {P:Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa P),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd hp.one_lt (hk▸H.card_le_card_group)
private lemma qInv_attained [Finite P] (hp:p.Prime):
  ∃M:Subgroup P,Qe p M∧Qp p M=Qcc p P:=by
 have hb:Qa p (⊥ :Subgroup P):=by simp[Qa]
 have hs:{k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}.Nonempty:=
  ⟨0, ⊥,hb,by simp⟩
 obtain⟨H,hH⟩:=Fx hs (rankSet_bddAbove hp)
 exact Hr (s:={c:ℕ| ∃M:Subgroup P,Qe p M∧Qp p M=c})
  ⟨Qp p H,H,hH,rfl⟩
variable {N L K M B R J:Subgroup P}
abbrev inn (H:Subgroup P):=H.map (Ac:P→*MulAut P)
structure Layers (p:ℕ) (N L K:Subgroup P):Prop where
 soc: ∀z,z∈L↔z∈N∧z∈Am (N:Set P)∧z^p=1
 base:K=L⊔ ⁅(⊤ :Subgroup P),N⁆ ⊔Ek {z| ∃x∈N,x^p=z}
 ln:L.Normal
 kn:K.Normal
 lk:L≤K
 knle:K≤N
 generate: ∀H:Subgroup P,H.Normal→L≤H→H⊔K=N→H=N
structure Shifts (p:ℕ) (N L K:Subgroup P) (D:Subgroup (MulAut P)):Prop where
 elem:Qa p D
 move: ∀a∈D, ∀g:P,a g*g⁻¹∈L
 central: ∀a∈D, ∀n∈N,a n*n⁻¹∈Ae P
 fixK: ∀a∈D, ∀k∈K,a k=k
lemma Qbq (a b:MulAut P) (x:P) (hf:a (b x*x⁻¹)=b x*x⁻¹):
  (a*b) x*x⁻¹=b x*x⁻¹* (a x*x⁻¹):=by
 rw[Ag,AG] at hf
 rw[Aq, ←hf,Ak,Ck]
def Qg (N L K:Subgroup P) (lk:L≤K):Subgroup (MulAut P) where
 carrier:={a|(∀g:P,a g*g⁻¹∈L)∧
  (∀n∈N,a n*n⁻¹∈Ae P)∧ ∀k∈K,a k=k}
 one_mem':=by simp
 mul_mem':=by
  intro a b ha hb
  have he (x:P):=Qbq a b x (ha.2.2 _ (lk (hb.1 x)))
  exact⟨fun g=>(he g).symm▸L.mul_mem (hb.1 g) (ha.1 g),
   fun n hn=>(he n).symm▸(Ae P).mul_mem (hb.2.1 n hn) (ha.2.1 n hn),
   fun k hk=>by rw[Aq,hb.2.2 k hk,ha.2.2 k hk]⟩
 inv_mem':=by
  intro a ha
  have he (x:P):a⁻¹ x*x⁻¹=(a x*x⁻¹)⁻¹:=by
   apply a.injective
   rw[Ag,BA,AG,AG,ha.2.2 _ (lk (ha.1 x)),
    Ct,CT]
  refine⟨fun g=>(he g).symm▸L.inv_mem (ha.1 g),
   fun n hn=>(he n).symm▸(Ae P).inv_mem (ha.2.1 n hn),?_⟩
  intro k hk
  apply a.injective
  rw[BA,ha.2.2 k hk]
lemma Qn (hl:Qa p L) (lk:L≤K) (N:Subgroup P):
  Shifts p N L K (Qg N L K lk):=by
 have he (a:MulAut P) (ha:a∈Qg N L K lk)
   (b:MulAut P) (hb:b∈Qg N L K lk) (x:P):
   (a*b) x*x⁻¹=b x*x⁻¹* (a x*x⁻¹):=
  Qbq a b x (ha.2.2 _ (lk (hb.1 x)))
 refine⟨⟨?_,?_⟩,fun _ ha=>ha.1,fun _ ha=>ha.2.1,fun _ ha=>ha.2.2⟩
 ·intro a ha b hb
  apply MulEquiv.ext
  intro x
  apply mul_right_cancel (b:=x⁻¹)
  rw[he a ha b hb,he b hb a ha,hl.1 _ (hb.1 x) _ (ha.1 x)]
 ·intro a ha
  apply MulEquiv.ext
  intro x
  have hh (i:ℕ):(a^i) x*x⁻¹=(a x*x⁻¹)^i:=by
   induction i with
   |zero=>simp
   |succ i ih=>
    rw[pow_succ,he _ ((Qg N L K lk).pow_mem ha i) _ ha,ih, ←pow_succ']
  exact mul_inv_eq_one.mp ((hh p).trans (hl.2 _ (ha.1 x)))
lemma QbE (hn:N.Characteristic) (hl:L.Characteristic) (hk:K.Characteristic)
  (lk:L≤K):(Qg N L K lk).Normal:=by
 constructor
 intro a ha f
 have he (x:P):(f*a*f⁻¹) x*x⁻¹=f (a (f⁻¹ x) * (f⁻¹ x)⁻¹):=by
  rw[Aq,Aq,Ag,AG,BA]
 constructor
 ·intro x
  rw[he]
  exact AM.mp hl f (ha.1 _)
 constructor
 ·intro x hx
  rw[he]
  exact AM.mp (show(Ae P).Characteristic from inferInstance) f
   (ha.2.1 _ (AM.mp hn f⁻¹ hx))
 ·intro x hx
  have hfx:f⁻¹ x∈K:=AM.mp hk f⁻¹ hx
  rw[Aq,Aq,ha.2.2 _ hfx,BA]
lemma QaA (b:Layers p N L K):Qa p L:=
 ⟨fun _ hx _ hy=>((b.soc _).mp hy).2.1 _ ((b.soc _).mp hx).1,
  fun _ hx=>((b.soc _).mp hx).2.2⟩
lemma QeQ (b:Layers p N L K) (hn:N.Characteristic):L.Characteristic:=by
 apply AM.mpr
 intro a x hx
 obtain⟨hxN,hxC,hxp⟩:=(b.soc x).mp hx
 exact(b.soc _).mpr ⟨AM.mp hn a hxN,
  AM.mp (show(Am (N:Set P)).Characteristic from
   inferInstance) a hxC,by rw[←AE,hxp,AB]⟩
abbrev Cp (p:ℕ):=Multiplicative (ZMod p)
lemma QW [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  {G:Type} [Group G] [Finite G] (hg:IsPGroup p G) (ρ:G→*MulAut P)
  {H:Subgroup P} [H.Normal] (hlt:H<N)
  (hs: ∀g:G, ∀x∈H,ρ g x∈H) (hn: ∀g:G, ∀x∈N,ρ g x∈N):
  ∃J:Subgroup P,H≤J∧J≤N∧J.relIndex N=p∧
   (∀g:G, ∀x∈N,ρ g x*x⁻¹∈J)∧ ∀x∈N,x^p∈J:=by
 have:Fact p.Prime:=⟨hp⟩
 have hc:Aa (Cp p)=p:=Bj _
 let T:=H.subgroupOf N
 have ht:T≠ ⊤ :=fun h=>hlt.not_ge fun x hx=>
  show(⟨x,hx⟩:N)∈T from h.ge (By _)
 have:Nontrivial (N⧸T):=AI.mp
  (fun e=>ht (AQ T e))
 obtain⟨u,hu⟩:=CenterElem.QI ((hP.to_subgroup N).to_quotient T) hc
 let D:Subgroup (N→*Cp p):=
  {carrier:={f|T≤f.ker}
   one_mem':=fun _ _=>rfl
   mul_mem':=by
    intro f k hf hk x hx
    exact Au.mpr (by rw[B8,
     Au.mp (hf hx),Au.mp (hk hx),AK])
   inv_mem':=by
    intro f hf x hx
    exact Au.mpr (by rw[Dc,
     Au.mp (hf hx),DJ])}
 let f:=u.comp (Af T)
 have hf:f∈D:=by
  intro x hx
  change u (Af T x)=1
  rw[show Af T x=1 from (Ai _).mpr hx,AB]
 have:Nontrivial D:=by
  obtain⟨z,hz⟩:=D3 (1:Cp p)
  obtain⟨x,hx⟩:=(hu.comp (Al T)) z
  exact⟨⟨f,hf⟩,1,fun h=>hz (hx.symm.trans (Aw
   (show f=1 from Aj Az h) x))⟩
 have:Finite (N→*Cp p):=BH
  (fun k:N→*Cp p=>(k:N→Cp p)) Cu
 have hd:IsPGroup p D:=by
  intro k
  refine⟨1,Ad (A7 fun x=>?_)⟩
  change (k.val^p^1) x=1
  rw[BO,CP]
  exact AS.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
 obtain⟨i,hi,hd'⟩:=hd.nontrivial_iff_card.mp inferInstance
 let act (g:G):N→*N:=
  {toFun x:=⟨ρ g x,hn g x x.property⟩
   map_one':=Ad (AB (ρ g))
   map_mul' x y:=Ad (Ag (ρ g) (x:P) (y:P))}
 let _:MulAction G D:=
  {smul g k:=⟨k.val.comp (act g⁻¹),fun x hx=>k.property (hs g⁻¹ x hx)⟩
   one_smul k:=by
    apply Ad
    apply A7
    intro x
    change k.val (act (1:G)⁻¹ x)=k.val x
    apply Aj k.val
    apply Ad
    change ρ (1:G)⁻¹ x=x
    rw[DJ,AB,AY]
   mul_smul g j k:=by
    apply Ad
    apply A7
    intro x
    change k.val (act (g*j)⁻¹ x)=k.val (act j⁻¹ (act g⁻¹ x))
    apply Aj k.val
    apply Ad
    change ρ (g*j)⁻¹ x=ρ j⁻¹ (ρ g⁻¹ x)
    rw[Ct,Ag,Aq]}
 obtain⟨k,hk,hne⟩:=hg.exists_fixed_point_of_prime_dvd_card_of_fixed_point D
  (hd'.symm▸Cf _ hi.ne') (a:=1) (fun _=>Ad (A7 fun _=>rfl))
 have htop:k.val.range= ⊤ :=by
  obtain⟨x,hx⟩: ∃x,k.val x≠1:=by
   by_contra! h
   exact hne (Ad (A7 fun x=>(h x).symm))
  exact DE.mpr fun y _=>Ba.mpr (show k.val x∈k.val.range from
   ⟨x,rfl⟩) (Be hc hx)
 let J:=k.val.ker.map N.subtype
 refine⟨J,fun x hx=>⟨⟨x,hlt.le hx⟩,k.property hx,rfl⟩,?_,?_,?_,?_⟩
 ·rintro _ ⟨x,_,rfl⟩
  exact x.property
 ·change (J.comap N.subtype).index=p
  rw[show J.comap N.subtype=k.val.ker from
   comap_map_eq_self_of_injective N.subtype_injective _,CB,htop,Ig,hc]
 ·intro g x hx
  let y:N:=⟨x,hx⟩
  have hy:k.val (act (g⁻¹)⁻¹ y)=k.val y:=
   Aw (Aj Az (hk g⁻¹)) y
  rw[CT] at hy
  refine⟨act g y*y⁻¹,Au.mpr ?_,rfl⟩
  rw[Ag,AG,hy,AX]
 ·intro x hx
  refine⟨(⟨x,hx⟩:N)^p,Au.mpr ?_,rfl⟩
  rw[AE]
  exact AS.mp ((_root_.orderOf_dvd_natCard _).trans hc.dvd)
lemma Qc0 [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn:N.Normal) {H:Subgroup P} (hh:H.Normal) (hle:H≤N)
  (h:N≤H⊔ ⁅(⊤ :Subgroup P),N⁆ ⊔Ek {z| ∃x∈N,x^p=z}):H=N:=by
 by_contra he
 obtain⟨J,hj,hjn,hi,hc,hpow⟩:=QW hp hP hP Ac
  (B1 hle he) (fun g x hx=>hh.conj_mem x hx g) (fun g x hx=>hn.conj_mem x hx g)
 have hnj:N≤J:=by
  refine h.trans (BE (BE hj (DD.mpr ?_)) ((Ed _).mpr ?_))
  ·exact fun g _ x hx=>hc g x hx
  ·rintro _ ⟨x,hx,rfl⟩
   exact hpow x hx
 exact hp.ne_one (hi.symm.trans (CK.mpr hnj))
lemma QaU [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn:N.Normal):
  ∃L K,Layers p N L K∧(N.Characteristic→K.Characteristic):=by
 let C:=Am (N:Set P)
 let L:Subgroup P:=
  {carrier:={z|z∈N∧z∈C∧z^p=1}
   one_mem':=by simp
   mul_mem':=by
    rintro x y ⟨hx,cx,px⟩ ⟨hy,cy,py⟩
    refine⟨N.mul_mem hx hy,C.mul_mem cx cy,?_⟩
    rw[(show Commute x y from cy x hx).mul_pow,px,py,AK]
   inv_mem':=by
    rintro x ⟨hx,cx,px⟩
    exact⟨N.inv_mem hx,C.inv_mem cx,by rw[Gt,px,DJ]⟩}
 let W:=Ek {z| ∃x∈N,x^p=z}
 let K:=L⊔ ⁅(⊤ :Subgroup P),N⁆ ⊔W
 have hl:L.Normal:=by
  constructor
  intro x hx g
  refine⟨hn.conj_mem _ hx.1 g,(show C.Normal from inferInstance).conj_mem _ hx.2.1 g,?_⟩
  change (Ac g x)^p=1
  rw[←AE,hx.2.2,AB]
 have hw (a:MulAut P) (ha: ∀x∈N,a x∈N):W≤W.comap a.toMonoidHom:=by
  apply(Ed _).mpr
  rintro _ ⟨x,hx,rfl⟩
  exact DL ⟨a x,ha x hx,(AE a x p).symm⟩
 have hW:W.Normal:=by
  constructor
  exact fun _ hx g=>hw (Ac g) (fun x h=>hn.conj_mem x h g) hx
 have hkn:K≤N:=by
  refine BE (BE (fun _ hx=>hx.1) (commutator_le_right _ _)) ((Ed _).mpr ?_)
  rintro _ ⟨x,hx,rfl⟩
  exact N.pow_mem hx p
 have b:Layers p N L K:=by
  refine⟨fun _=>Iff.rfl,rfl,hl,inferInstance,BQ.trans BQ,hkn,?_⟩
  intro H hh hlh he
  apply Qc0 hp hP hn hh (BQ.trans he.le)
  exact he.ge.trans (BE (BQ.trans BQ)
   (Dm (Dm hlh _) _))
 refine⟨L,K,b,?_⟩
 intro hc
 have:=QeQ b hc
 have:W.Characteristic:=AM.mpr
  (fun a=>hw a (fun _ hx=>AM.mp hc a hx))
 exact inferInstance
lemma Qb5 [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (ha:Qa p M):
  Aa M≤p^Qu p P:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨k,hk⟩:=(hP.to_subgroup M).exists_card_eq
 rw[hk]
 exact CQ hp.one_lt.le (show k≤Qu p P from
  Gy (rankSet_bddAbove hp) ⟨M,ha,hk⟩)
lemma QdE [Finite P] (hp:p.Prime) (hE:Qam p P)
  {D:Subgroup (MulAut P)} (hd:Qa p D) (hm:Qe p M)
  (h:Aa M≤Aa D):Qe p D:=by
 refine⟨hd,A1 (Qb5 hp hE.2.1 hd) ?_⟩
 rwa[hE.2.2.2, ←hm.2]
lemma Qq (h : M ≤ N) : Aa M * M.relIndex N = Aa N := by
  simpa only [I1] using DO ⊥ M N bot_le h
lemma Qs (M K : Subgroup P) :
    Aa ↥(M ⊓ K) * K.relIndex M = Aa M := by
  rw [← inf_relIndex_left M K, Qq Bz]
lemma QbH (hc : M ≤ Am (K : Set P)) :
    Aa ↥(M ⊔ K) = Aa K * K.relIndex M := by
  let := normal_subgroupOf_of_le_normalizer (hc.trans (DS _))
  let := normal_subgroupOf_sup_of_le_normalizer (hc.trans (DS _))
  have he : K.relIndex (M ⊔ K) = K.relIndex M :=
    A3 (GS M K
      (hc.trans (DS _))).toEquiv.symm
  rw [← he, Qq Bc]
lemma Qfk (hm:Qa p M) (hk:Qa p K)
  (hc:M≤Am (K:Set P)):Qa p (M⊔K):=by
 have comm:M⊔K≤Am (↑(M⊔K):Set P):=by
  have h1:M≤Am (M:Set P):=fun _ hx _ hy=>hm.1 _ hy _ hx
  have h2:K≤Am (K:Set P):=fun _ hx _ hy=>hk.1 _ hy _ hx
  exact BE (B4.mpr (BE h1 (B4.mp hc)))
   (B4.mpr (BE hc h2))
 refine⟨fun x hx y hy=>comm hy x hx,?_⟩
 intro x hx
 rw[←HC,Fz M K
  (hc.trans (DS _))] at hx
 obtain⟨y,hy,z,hz,rfl⟩:=hx
 rw[(show Commute y z from (hc hy z hz).symm).mul_pow,hm.2 y hy,hk.2 z hz,AK]
lemma Qb9 (hm:Qa p M) {y:P} (hy:y^p=1)
  (hc:y∈Am (M:Set P)):Qa p (At y⊔M):=by
 refine Qfk ⟨?_,?_⟩ hm (Ba.mpr hc)
 ·rintro x hx z hz
  obtain⟨i,rfl⟩:=A2.mp hx
  obtain⟨j,rfl⟩:=A2.mp hz
  exact((Dx y).zpow_left i|>.zpow_right j).eq
 ·exact fun x hx=>AS.mp
   ((CH hx).trans (A4 hy))
lemma Ql [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hm:Qe p M)
  {y:P} (hy:y^p=1) (hc:y∈Am (M:Set P)):y∈M:=by
 have he:M=At y⊔M:=AH Bc
  ((Qb5 hp hP (Qb9 hm.1 hy hc)).trans hm.2.ge)
 exact(he.ge:At y⊔M≤M) (Co (AU y))
lemma Qfj [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (b:Layers p N L K)
  (hm:Qe p M) (hmn:M≤N):L≤M:=by
 intro z hz
 obtain⟨_,hc,he⟩:=(b.soc z).mp hz
 exact Ql hp hP hm he (DQ hmn hc)
lemma Q0 [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (K M:Subgroup P):
  p^BZ p (K.relIndex M)=K.relIndex M:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨k,hk⟩:=(hP.to_subgroup M).exists_card_eq
 obtain⟨i,_,hi⟩:=(IX hp).mp (hk▸relIndex_dvd_card K M)
 rw[hi,FO hp.one_lt]
lemma QaB [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (h: ¬M≤K):
  p≤K.relIndex M:=by
 have he:=Q0 hp hP K M
 have hi:1≤BZ p (K.relIndex M):=FM.mpr fun hz=>
  h (CK.mp (by rw[hz,Cc] at he;exact he.symm))
 exact(show p=p^1 from (BO _).symm).le.trans
  ((CQ hp.one_lt.le hi).trans he.le)
lemma Qdl [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn:N.Normal) (hne:N≠ ⊥):
  ∃z∈N,z∈Ae P∧orderOf z=p:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨k,hk,hcard⟩:=(hP.to_subgroup N).nontrivial_iff_card.mp
  (B5.mp (N.one_lt_card_iff_ne_bot.mpr hne))
 have hd:p∣Aa N:=hcard.symm▸Cf _ hk.ne'
 obtain⟨z,hz,hz1⟩:=
  (hP.of_equiv CR).exists_fixed_point_of_prime_dvd_card_of_fixed_point
   N hd (show(1:N)∈H6 (ConjAct P) N from fun g=>Gs g)
 have hc:(z:P)∈Ae P:=Ah.mpr fun g=>
  An.mp (show g* (z:P) *g⁻¹=(z:P) from
   Aj Az (hz (CR g)))
 have hz':(z:P)≠1:=fun h=>hz1 (Ad h.symm)
 exact⟨_,N.pow_mem z.property _,(Ae P).pow_mem hc _,
  Cl (Fd (z:P)).ne' (hP.dvd_orderOf hz')⟩
section Plane
variable {W V:Type} [Group W] [Group V]
def Qd (β:W→W→ZMod p):Prop:=
 (∀x,β 1 x=0∧β x 1=0)∧
  ∀x y z,β x y+β (x*y) z=β y z+β x (y*z)
def Qav (ρ:W→*MulAut V) (β γ:W→W→ZMod p) (t:V):=
 {z:V×(W→V) // (∀x,ρ x z.1=z.1)∧z.2 1=1∧
  ∀x y,z.2 x*ρ x (z.2 y)=
   z.1^(β x y).val*t^(γ x y).val*z.2 (x*y)}
instance [Finite W] [Finite V] (ρ:W→*MulAut V)
  (β γ:W→W→ZMod p) (t:V):Finite (Qav ρ β γ t):=by
 unfold Qav
 infer_instance
abbrev Col (p r:ℕ):=Fin r→ZMod p
abbrev Qv (W:Type) (p r h:ℕ):=W→(Col p r→ₗ[ZMod p] Col p h)
section Regular
variable [Fintype W] {r h j:ℕ} {D:Qv W p r h} {B:Qv W p h j}
 {ρ:W→*MulAut V} {β:W→W→ZMod p}
noncomputable def Qm (D : Qv W p r h) (u : W → Col p r) (t : W) : Col p h :=
  ∑ a, D a (u (a * t))
noncomputable def Qc (β:W→W→ZMod p) (D:Qv W p r h)
  (B:Qv W p h j):Col p r→ₗ[ZMod p] Col p j:=
 ∑b, ∑a,β a b•(B b).comp (D a)
noncomputable def QB (β:W→W→ZMod p) (D:Qv W p r h)
  (B:Qv W p h j):ℕ:=
 BP (ZMod p) (AL (Qc β D B))
structure ComplexPair (D:Qv W p r h) (B:Qv W p h j):Prop where
 augD: ∀s:Col p r, ∑a,D a s=0
 augB: ∀b:Col p h, ∑a,B a b=0
 zero: ∀u,Qm B (Qm D u)=0
structure Resolution (ρ : W →* MulAut V) (D : Qv W p r h) (B : Qv W p h j)
    (ι : V → W → Col p r) : Prop extends ComplexPair D B where
  constantsB : ∀ c, ∃ v, Qm B v = fun _ => c
  exactB : ∀ v, Qm B v = 0 → ∃ u, Qm D u = v
  exactD : ∀ u, Qm D u = 0 ↔ ∃ l, ι l = u
  inj : Ap ι
  mul : ∀ u v t, ι (u * v) t = ι u t + ι v t
  equivariant : ∀ x u t, ι (ρ x u) t = ι u (t * x)
section Orbit
variable [Fact p.Prime] {U:Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
omit [Fintype W] in
lemma Qae (hW:IsPGroup p W) (T:W→U→ₗ[ZMod p] U)
  (unit: ∀u,T 1 u=u) (prod: ∀x y u,T (x*y) u=T x (T y u))
  (S:Submodule (ZMod p) U) (stable: ∀x u,u∈S→T x u∈S)
  (detect: ∀u∈S,(∀x,T x u=u)→u=0):S= ⊥ :=by
 by_contra hn
 have:Nontrivial S:=Jt.mpr hn
 let _:MulAction W S:={
  smul:=fun x u=>⟨T x u,stable x _ u.property⟩
  one_smul:=fun u=>Ad (unit u)
  mul_smul:=fun x y u=>Ad (prod x y u)}
 have hd:p∣Aa S:=by
  rw[Bd (K:=ZMod p),Bj]
  exact Cf _ (IQ (R:=ZMod p) (M:=S)).ne'
 obtain⟨v,hv,hne⟩:=hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point
  S hd (a:=0) (fun x=>Ad (Du (T x)))
 exact hne (Ad (detect v v.property (fun x=>Aj Az (hv x))).symm)
omit [Fintype W] in
lemma QbG (hW : IsPGroup p W) (T : W → U →ₗ[ZMod p] U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r : ℕ) (E : U →ₗ[ZMod p] (W → Col p r)), Ap E ∧
      (∀ x u t, E (T x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ AL E := by
  let F : Submodule (ZMod p) U := {
    carrier := {u | ∀ x, T x u = u}
    zero_mem' := fun x => Du _
    add_mem' := fun {u v} hu hv x => by rw [BW, hu x, hv x]
    smul_mem' := fun c u hu x => by rw [Cy, hu x] }
  let r := BP (ZMod p) F
  let b : F ≃ₗ[ZMod p] Col p r := (D0 (ZMod p) F).equivFun
  obtain ⟨π, hπ⟩ := b.toLinearMap.exists_extend
  have hres (v : F) : π v = b v := Aw hπ v
  let E : U →ₗ[ZMod p] (W → Col p r) := Ho (fun x => π.comp (T x))
  have eq (x u t) : E (T x u) t = E u (t * x) := Aj π (prod t x u).symm
  refine ⟨r, E, Ew.mp ?_, eq, ?_⟩
  · apply Qae hW T unit prod
    · intro x u hu
      refine Bf.mpr (Bi fun t => ?_)
      rw [eq, Bf.mp hu, CF, CF]
    · intro u hu hfix
      have h : π (T 1 u) = 0 := AW (Bf.mp hu) 1
      rw [unit] at h
      have h' : b ⟨u, hfix⟩ = 0 := (hres ⟨u, hfix⟩).symm.trans h
      exact Aj Az (b.injective (h'.trans (Du b).symm))
  · intro c
    obtain ⟨v, rfl⟩ := b.surjective c
    refine ⟨v, Bi fun x => ?_⟩
    change π (T x v) = b v
    rw [v.property x, hres]
noncomputable def Qr (p r : ℕ) (x : W) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p r) where
  toFun u t := u (t * x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma Qak (hW : IsPGroup p W) (S : Submodule (ZMod p) (W → Col p r))
    (stable : ∀ x u, u ∈ S → Qr p r x u ∈ S) :
    ∃ (h : ℕ) (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h)),
      (∀ u, E u = 0 ↔ u ∈ S) ∧
      (∀ x u t, E (Qr p r x u) t = E u (t * x)) ∧
      ∀ c, (fun _ : W => c) ∈ AL E := by
  let T (x : W) := S.mapQ S (Qr p r x) (fun u hu => stable x u hu)
  have : Finite ((W → Col p r) ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  have unit (u) : T 1 u = u := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact Aj S.mkQ (show Qr p r 1 u = u from Bi fun t => by
      change u (t * 1) = u t; rw [AD])
  have prod (x y : W) (u) : T (x * y) u = T x (T y u) := by
    obtain ⟨u, rfl⟩ := S.mkQ_surjective u
    exact Aj S.mkQ (show Qr p r (x * y) u =
      Qr p r x (Qr p r y u) from Bi fun t => Aj u (Ak t x y).symm)
  obtain ⟨h, E, hi, he, hc⟩ := QbG hW T unit prod
  refine ⟨h, E.comp S.mkQ, fun u => ?_, fun x u t => he x (S.mkQ u) t, fun c => ?_⟩
  · rw [DZ, ← Du E, hi.eq_iff, IA,
      Go]
  · obtain ⟨v, hv⟩ := hc c
    obtain ⟨u, rfl⟩ := S.mkQ_surjective v
    exact ⟨u, hv⟩
lemma QdF (E : (W → Col p r) →ₗ[ZMod p] (W → Col p h))
    (he : ∀ x u t, E (Qr p r x u) t = E u (t * x)) :
    ∃ D : Qv W p r h, ∀ u, Qm D u = E u := by
  classical
  let f : (W → Col p r) →ₗ[ZMod p] Col p h := (H7 1).comp E
  refine ⟨fun a => f.comp (Jr (ZMod p) (fun _ : W => Col p r) a),
    fun u => Bi fun t => ?_⟩
  change (∑ a, f (JF a ((Qr p r t u) a))) = E u t
  rw [← F8, JO]
  exact (he t u 1).trans (Aj (E u) (AK _))
lemma QaI (hW : IsPGroup p W) (T : W → U →+ U)
    (unit : ∀ u, T 1 u = u) (prod : ∀ x y u, T (x * y) u = T x (T y u)) :
    ∃ (r h j : ℕ) (D : Qv W p r h) (B : Qv W p h j) (I : U →+ (W → Col p r)),
      ComplexPair D B ∧ (∀ c, ∃ v, Qm B v = fun _ => c) ∧ (∀ v, Qm B v = 0 → ∃ u, Qm D u = v) ∧
      (∀ u, Qm D u = 0 ↔ ∃ l, I l = u) ∧ Ap I ∧
      ∀ x u t, I (T x u) t = I u (t * x) := by
  obtain ⟨r, I, hi, heq, hconst⟩ := QbG hW
    (fun x => (T x).toZModLinearMap p) unit prod
  obtain ⟨h, F, hf, hfe, hfc⟩ := Qak hW (AL I) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨T x u, Bi (heq x u)⟩)
  obtain ⟨j, G, hg, hge, hgc⟩ := Qak hW (AL F) (by
    rintro x _ ⟨u, rfl⟩
    exact ⟨Qr p r x u, Bi (hfe x u)⟩)
  obtain ⟨D, hd⟩ := QdF F hfe
  obtain ⟨B, hb⟩ := QdF G hge
  refine ⟨r, h, j, D, B, I.toAddMonoidHom, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, hi, heq⟩
  · intro s
    exact AW ((hd _).trans ((hf _).mpr (hconst s))) 1
  · intro s
    exact AW ((hb _).trans ((hg _).mpr (hfc s))) 1
  · intro u
    rw [hd, hb, hg]
    exact ⟨u, rfl⟩
  · intro c
    obtain ⟨v,hv⟩ := hgc c
    exact ⟨v,(hb v).trans hv⟩
  · intro v hv
    rw [hb, hg] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨u, hd u⟩
  · intro u
    rw [hd, hf]
    rfl
end Orbit
lemma Qad [Finite V] (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ∀ u v : V, u * v = v * u) (he : ∀ u : V, u ^ p = 1) (ρ : W →* MulAut V) :
    ∃ (r h j : ℕ) (D : Qv W p r h) (B : Qv W p h j) (ι : V → W → Col p r),
      Resolution ρ D B ι := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hc }
  let _ : Module (ZMod p) (Additive V) := B6 (n := p) (fun v => by
    apply DM.injective
    rw [HK, he]; rfl)
  let T (x : W) := Eu (ρ x).toMonoidHom
  have unit (u : Additive V) : T 1 u = u := by
    change AR (ρ 1 u.toMul) = u
    rw [AB]; rfl
  have prod (x y : W) (u : Additive V) : T (x * y) u = T x (T y u) := by
    change AR (ρ (x * y) u.toMul) = _
    rw [Ag]; rfl
  obtain ⟨r, h, j, D, B, I, pair, cb, eb, ed, hi, heq⟩ := QaI hW T unit prod
  refine ⟨r, h, j, D, B, fun v => I (AR v), ⟨pair, cb, eb, ?_,
    hi.comp AR.injective, ?_, ?_⟩⟩
  · exact ed
  · exact fun u v t => AW (BW I (AR u) (AR v)) t
  · exact fun x u t => heq x (AR u) t
variable {ι : V → W → Col p r}
lemma Resolution.Qi0 (R : Resolution ρ D B ι) (l : V) (t : W) : Qm D (ι l) t = 0 :=
  AW ((R.exactD (ι l)).mpr ⟨l, rfl⟩) t
lemma Resolution.QjE [NeZero p] (R : Resolution ρ D B ι)
    (v : V) (a : ZMod p) (t : W) : ι (v ^ a.val) t = a • ι v t := by
  have h (n : ℕ) : ι (v ^ n) t = (n : ZMod p) • ι v t := by
    induction n with
    | zero =>
      have h := R.mul (1 : V) 1 t
      simp only [one_mul] at h
      simp [show ι 1 t = 0 from (add_eq_left.mp h.symm)]
    | succ n ih => rw [pow_succ, R.mul, ih, Nat.cast_succ, add_smul, one_smul]
  rw [h, ZMod.natCast_zmod_val]
noncomputable def Qj (β:W→W→ZMod p) (D:Qv W p r h) (s:Col p r)
  (t:W):Col p h:= ∑a,β a t•D a s
lemma QC (hc : ComplexPair D B) (hβ : Qd β) (s : Col p r) (x t : W) :
    Qm D (fun z => β z x • s) t = Qj β D s (t * x) - Qj β D s t := by
  have step (a : W) : D a (β (a * t) x • s) =
      β t x • D a s + β a (t * x) • D a s - β a t • D a s := by
    rw [Cy, ← Cx, ← sub_smul, ← hβ.2 a t x, add_sub_cancel_left]
  simp only [Qm, Qj, step, Bu, AP,
    ← Dd, hc.augD, smul_zero, Db]
noncomputable def Q7 (β : W → W → ZMod p) (D : Qv W p r h)
    (u : W → Col p r) (t : W) : Col p h := ∑ a, β a t • D a (u (a * t))
noncomputable def QD (β : W → W → ZMod p) (D : Qv W p r h)
    (B : Qv W p h j) (u : W → Col p r) (t : W) : Col p j :=
  ∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))
lemma Qc2 (hc : ComplexPair D B) (hβ : Qd β) (u : W → Col p r) :
    Q7 β B (Qm D u) + Qm B (Q7 β D u) = QD β D B u := by
  funext t
  have hz := AW (hc.zero (fun z => β (z * t⁻¹) t • u z)) t
  simp only [Qm, F8, Cy, ← Ak, Ax, CF] at hz
  change Q7 β B (Qm D u) t + Qm B (Q7 β D u) t = QD β D B u t
  unfold QD
  rw [← Ca (∑ b, ∑ a, β a b • B b (D a (u (a * b * t)))), ← hz]
  simp only [Q7, Qm, F8, Cy, Dd, ← Ak,
    ← AP, ← Cx, hβ.2]
lemma QaV (s:Col p r):
  QD β D B (fun _=>s)=fun _=>Qc β D B s:=by
 ext t i
 simp only[QD,Qc,EK,Ev,
  DZ]
lemma QR (hc : ComplexPair D B) (hβ : Qd β) (s : Col p r) :
    Qm B (Qj β D s) = fun _ => Qc β D B s := by
  have h := Qc2 hc hβ (fun _ => s)
  have hz : Qm D (fun _ => s) = 0 := Bi fun _ => hc.augD _
  have hz' : Q7 β B 0 = 0 := by ext; simp [Q7]
  rw [hz, hz', Db, QaV] at h
  exact h
noncomputable def Qw (D : Qv W p r h) :
    (W → Col p r) →ₗ[ZMod p] (W → Col p h) where
  toFun := Qm D
  map_add' u v := by funext t; simp only [Qm, Ge, BW, AP]
  map_smul' c u := by
    funext t
    simp only [Qm, FU, Cy, Dd, F0]
lemma QM [Fact p.Prime] (hW : IsPGroup p W)
    (σ : AL (Qc β D B) →ₗ[ZMod p] Col p r)
    (hs : ∀ c, Qc β D B (σ c) = c.val) :
    Ap (fun u : W → AL (Qc β D B) =>
      QD β D B (fun x => σ (u x))) := by
  let U := AL (Qc β D B)
  let A : (W → U) →ₗ[ZMod p] (W → Col p j) := {
    toFun := fun u => QD β D B (fun x => σ (u x))
    map_add' := by
      intro u v
      funext t
      simp only [QD, Ge, BW, smul_add, AP]
    map_smul' := by
      intro c u
      funext t
      simp only [QD, FU, Cy, F0, Dd]
      exact EC rfl fun b _ => EC rfl fun a _ => JE _ _ _ }
  let T (x : W) : (W → U) →ₗ[ZMod p] (W → U) := {
    toFun := fun u t => u (t * x)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  change Ap A
  apply Ew.mp
  apply Qae hW T (fun u => Bi fun t => Aj u (AD _))
    (fun x y u => Bi fun t => Aj u (Ak t x y).symm)
  · intro x u hu
    apply Bf.mpr
    funext t
    have h := AW (Bf.mp hu) (t * x)
    change QD β D B (fun y => σ (u (y * x))) t = 0
    change QD β D B (fun y => σ (u y)) (t * x) = 0 at h
    simpa only [QD, Ak] using h
  · intro u hu hfix
    have eq : u = fun _ => u 1 := by
      funext x
      have h : u (1 * x) = u 1 := AW (hfix x) 1
      rwa [AK] at h
    have ha := Bf.mp hu
    rw [eq] at ha ⊢
    change QD β D B (fun _ => σ (u 1)) = 0 at ha
    rw [QaV, hs] at ha
    exact Bi fun x => Ad (AW ha x)
lemma Qar (hp : p.Prime) (hW : IsPGroup p W)
    (hc : ComplexPair D B) (hβ : Qd β) :
    QB β D B ≤ h ∧ (QB β D B = h →
      ∀ s, (fun _ : W => s) ∈ AL (Qw B) →
        ∃ c, Qc β D B c = s) ∧
      (QB β D B = h → ∀ b, Qm B b = 0 →
        Q7 β B b ∈ AL (Qw B) → b = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  let U := AL (Qc β D B)
  let F := Qw B
  let f := (Qc β D B).rangeRestrict
  obtain ⟨σ, hσ⟩ := f.exists_rightInverse_of_surjective
    (Qc β D B).range_rangeRestrict
  have hs (c) : Qc β D B (σ c) = c.val :=
    Aj Az (Aw hσ c)
  let lift (u : W → U) := fun x => σ (u x)
  let pair (u : W → U) : BJ F × AL F :=
    (⟨Qm D (lift u), hc.zero _⟩, ⟨Qm B (Q7 β D (lift u)), _, rfl⟩)
  have de (u : W → U) :
      Q7 β B (pair u).1.val + (pair u).2.val = QD β D B (lift u) :=
    Qc2 hc hβ _
  have inj : Ap pair := by
    intro u v e
    apply QM hW σ hs
    change QD β D B (lift u) = QD β D B (lift v)
    rw [← de, ← de, e]
  have card1 : Aa (W → U) = (p ^ QB β D B) ^ Aa W := by
    rw [Ci, Bd (K := ZMod p), Bj]
    rfl
  have card2 : Aa (BJ F × AL F) =
      (p ^ h) ^ Aa W := by
    rw [Bh, BU]
    conv_lhs => rhs; rw [Bd (K := ZMod p)]
    rw [Bd (K := ZMod p), ← Dr, F.finrank_range_add_finrank_ker,
      ← Bd (K := ZMod p)]
    simp only [Col, Ci, Eh, Bj]
  constructor
  · have bound := Ar pair inj
    rw [card1, card2, Hu AO.ne',
      DW hp.one_lt] at bound
    exact bound
  constructor
  rotate_left
  · intro eq b hb hm
    have sur := ((BF pair).mpr
      ⟨inj, by rw [card1, card2, eq]⟩).2
    obtain ⟨u,hu⟩ := sur (⟨b,hb⟩,⟨_,(AL F).neg_mem hm⟩)
    have h := de u
    rw [hu] at h
    change Q7 β B b + -Q7 β B b = QD β D B (lift u) at h
    rw [add_neg_cancel] at h
    have eu : u = 0 := by
      apply QM hW σ hs
      change QD β D B (lift u) = _
      rw [← h]
      funext t
      simp [QD]
    have e := Aj (fun z : BJ F × AL F => z.1.val) hu
    change Qm D (lift u) = b at e
    rw [← e,eu]
    ext; simp [Qm,lift]
  intro eq s hmem
  have sur := ((BF pair).mpr
    ⟨inj, by rw [card1, card2, eq]⟩).2
  obtain ⟨u,hu⟩ := sur (0, ⟨_, hmem⟩)
  have h := de u
  rw [hu] at h
  change Q7 β B 0 + (fun _ => s) = QD β D B (lift u) at h
  have hz : Q7 β B 0 = 0 := by ext; simp [Q7]
  rw [hz, Db] at h
  have eu : (fun _ : W => u 1) = u := by
    have fix (x : W) : (fun y => u (y * x)) = u := by
      apply QM hW σ hs
      funext t
      change QD β D B (fun z => σ (u (z * x))) t = QD β D B (lift u) t
      rw [← h]
      simpa only [lift, QD, Ak] using AW h.symm (t * x)
    funext x
    have e : u (1 * x) = u 1 := AW (fix x) 1
    simpa using e.symm
  rw [← eu] at h
  change (fun _ : W => s) = QD β D B (fun _ => σ (u 1)) at h
  rw [QaV] at h
  exact ⟨_, AW h.symm 1⟩
variable {γ:W→W→ZMod p}
lemma Qgt (R : Resolution ρ D B ι) (hβ : Qd β) (hγ : Qd γ)
    (s d : Col p r) (hz : Qc β D B s + Qc γ D B d = 0)
    (b : Col p h) :
    ∃ u, ∀ t, Qm D u t = Qj β D s t + Qj γ D d t + b := by
  have he : Qm B (fun t => Qj β D s t + Qj γ D d t + b) = 0 := by
    funext t
    have e1 := AW (QR R.toComplexPair hβ s) t
    have e2 := AW (QR R.toComplexPair hγ d) t
    simp only [Qm] at e1 e2
    simp only [Qm, BW, AP, R.augB, Ca, e1, e2,
      hz, CF]
  obtain ⟨u,hu⟩ := R.exactB _ he
  exact ⟨u, AW hu⟩
lemma Qdy [NeZero p] (R : Resolution ρ D B ι)
    (hβ : Qd β) (hγ : Qd γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (s : Col p r) (b : Col p h) (u : W → Col p r)
    (hu : ∀ t, Qm D u t = Qj β D s t + Qj γ D d t + b) :
    ∃ z : Qav ρ β γ v, (∀ t, ι z.val.1 t = s) ∧
      ∀ x t, ι (z.val.2 x) t = β t x • s + γ t x • d - (u (t * x) - u t) := by
  let f (x t : W) := β t x • s + γ t x • d - (u (t * x) - u t)
  have hs : Qm D (fun _ => s) = 0 := Bi fun _ => R.augD s
  obtain ⟨l, hl⟩ := (R.exactD _).mp hs
  have hker (x : W) : Qm D (f x) = 0 := by
    funext t
    change Qm D (f x) t = 0
    calc
      _ = Qm D (fun z => β z x • s) t + Qm D (fun z => γ z x • d) t -
          (Qm D u (t * x) - Qm D u t) := by
        simp only [Qm, f, BW, EB, AP, Bu,
          Ak]
      _ = 0 := by
        rw [QC R.toComplexPair hβ, QC R.toComplexPair hγ, hu, hu]
        abel
  choose g hg using fun x => (R.exactD _).mp (hker x)
  refine ⟨⟨(l, g), ?_, ?_, ?_⟩, AW hl, fun x => AW (hg x)⟩
  · intro x
    exact R.inj (Bi fun t => by rw [R.equivariant, hl])
  · apply R.inj
    funext t
    have h := R.mul (1 : V) 1 t
    simp only [AK] at h
    simpa [hg, f, (hβ.1 t).2, (hγ.1 t).2] using (DV.mp h.symm).symm
  · intro x y
    apply R.inj
    funext t
    rw [R.mul, R.mul, R.mul, R.equivariant, R.QjE, R.QjE, hl, hd, hg, hg, hg]
    have e1 : β t x • s + β (t * x) y • s = β x y • s + β t (x * y) • s := by
      rw [← Cx, ← Cx, hβ.2]
    have e2 : γ t x • d + γ (t * x) y • d = γ x y • d + γ t (x * y) • d := by
      rw [← Cx, ← Cx, hγ.2]
    dsimp only [f]
    rw [Ak, FH.mpr e1, FH.mpr e2]
    abel
lemma Qhn [Finite V] [NeZero p] (R : Resolution ρ D B ι)
    (hβ : Qd β) (hγ : Qd γ) (v : V) (d : Col p r)
    (hd : ∀ t, ι v t = d) (a : Col p r) (ha : Qc β D B a + Qc γ D B d = 0) :
    Aa (BJ (Qc β D B)) * (p ^ h * Aa V) ≤
      Aa (Qav ρ β γ v) * p ^ r := by
  let S := BJ (Qc β D B)
  let X := S × Col p h × V
  have hzero (s : S) : Qc β D B (a + s.val) + Qc γ D B d = 0 := by
    rw [BW, Bf.mp s.property, Ca, ha]
  choose w hw using fun s : S => Qgt R hβ hγ _ _ (hzero s)
  let u (x : X) (t : W) := w x.1 x.2.1 t + ι x.2.2 t
  have hu (x : X) (t : W) : Qm D (u x) t =
      Qj β D (a + x.1.val) t + Qj γ D d t + x.2.1 := by
    have hz := R.Qi0 x.2.2 t
    simp only [Qm] at hz
    simpa only [Qm, u, BW, AP, hz, Ca] using hw x.1 x.2.1 t
  choose z hs hf using fun x : X =>
    Qdy R hβ hγ v d hd (a + x.1.val) x.2.1 (u x) (hu x)
  let F (x : X) : Qav ρ β γ v × Col p r := (z x, u x 1)
  have inj : Ap F := by
    rintro ⟨s, b, l⟩ ⟨s', b', l'⟩ he
    obtain ⟨hz, h1⟩ := FL he
    have hss : s = s' := Ad (by
      have hh := hs (s, b, l) 1
      rw [hz, hs] at hh
      exact CW hh.symm)
    subst s'
    have heq (t : W) : u (s, b, l) t = u (s, b', l') t := by
      have hh := hf (s, b, l) t 1
      rw [hz, hf, h1, AK] at hh
      exact (Hb.mp (GN.mp hh)).symm
    have hb : b = b' := by
      have hh := hu (s, b, l) 1
      rw [Bi heq, hu] at hh
      exact (CW hh).symm
    subst b'
    have hl : l = l' := R.inj (Bi fun t => CW (heq t))
    rw [hl]
  have hcard := Ar F inj
  simpa only [X, S, Col, Bh, Ci, Eh, Bj] using hcard
lemma Qb7 [Finite V] (hp:p.Prime) (R:Resolution ρ D B ι)
  (hβ:Qd β) (hγ:Qd γ) (v:V) (d:Col p r)
  (hd: ∀t,ι v t=d) (a:Col p r) (ha:Qc β D B a+Qc γ D B d=0):
  Aa V*p^h≤Aa (Qav ρ β γ v) *p^QB β D B:=by
 have:Fact p.Prime:=⟨hp⟩
 have hn:=(Qc β D B).finrank_range_add_finrank_ker
 rw[show BP (ZMod p) (Col p r)=r by simp[Col]] at hn
 change QB β D B+_=r at hn
 let k:=BP (ZMod p) (BJ (Qc β D B))
 have hle:=Qhn R hβ hγ v d hd a ha
 rw[Bd (K:=ZMod p),Bj,
  show p^r=p^QB β D B*p^k by rw[←Dr,hn]] at hle
 apply Bl _ (EP hp.pos k)
 rw[Ak (Aa (Qav ρ β γ v)),BU _ (p^k),BU (Aa V)]
 exact hle
end Regular
lemma QfM [Finite W] [Finite V] (hp:p.Prime) (hW:IsPGroup p W)
  (hc: ∀u v:V,u*v=v*u) (he: ∀u:V,u^p=1)
  (ρ:W→*MulAut V) {β γ:W→W→ZMod p} (hβ:Qd β) (hγ:Qd γ)
  (h:Aa (Qav ρ β γ 1)≤Aa V) (t:V) (ht: ∀x,ρ x t=t):
  Aa V≤Aa (Qav ρ β γ t):=by
 classical
 let:Fintype W:=Dk _
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨r,m,j,D,B,ι,R⟩:=Qad hp hW hc he ρ
 obtain⟨hupper,hlift,_⟩:=Qar hp hW R.toComplexPair hβ
 have h1 (x):ι 1 x=0:=by
  have e:=R.mul (1:V) 1 x
  rw[AK] at e
  exact DV.mp e.symm
 have hlow:=Qb7 hp R hβ hγ 1 0 h1 0 (by simp)
 have eq:QB β D B=m:=by
  apply A1 hupper
  apply(DW hp.one_lt).mp
  exact A8
   (hlow.trans (Bp _ h)) AO
 let d:=ι t 1
 have hd (x):ι t x=d:=by
  have h:=R.equivariant x t 1
  rw[ht,AK] at h
  exact h.symm
 obtain⟨s,hs⟩:=hlift eq (Qc γ D B d)
  ⟨Qj γ D d,QR R.toComplexPair hγ d⟩
 have hh:=Qb7 hp R hβ hγ t d hd (-s) (by rw[map_neg,hs,neg_add_cancel])
 rw[eq] at hh
 exact Bl hh (EP hp.pos _)
lemma QO [NeZero p] {s:V} (hs:s^p=1) (i j:ZMod p):
  s^(i+j).val=s^i.val*s^j.val:=by
 rw[J0, ←Dr]
 exact Iy (by simp[KB]) hs
structure Coordinates (J K:Subgroup P) (q:P→*W)
  (β:W→W→ZMod p) (coord:P→ZMod p):Prop where
 zero: ∀x∈J,coord x=0
 unit: ∃x∈K,coord x=1
 factor: ∀x y,coord (x*y)=coord x+coord y+β (q x) (q y)
lemma Qbg [Finite P] [N.Normal] [J.Normal] (hp:p.Prime) (hP:IsPGroup p P)
  (hjk:J⊔K=N) (hi:J.relIndex N=p):
  ∃β coord,Coordinates J K (Af N) β coord∧Qd (p:=p) β:=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 let r:=Af J
 let A:=N.map r
 have ha:Aa A=p:=by
  have hr:=Fs N r
  rw[show r.ker=J from BM _,hi] at hr
  exact hr.symm
 have an:A.Normal:=Gl inferInstance r (Al J)
 obtain⟨z,hz,hzc,hzo⟩:=Qdl hp (hP.to_quotient J) an
  (A.one_lt_card_iff_ne_bot.mp (ha.symm▸hp.one_lt))
 have hle:A≤Ae (P⧸J):=by
  have hza:At z=A:=AH (Ba.mpr hz)
   (by rw[AZ,hzo,ha])
  exact hza▸Ba.mpr hzc
 let E:=mulEquivOfPrimeCardEq (G:=A) (G':=Multiplicative (ZMod p)) ha
  (by rw[Dn,GE,JH])
 let f:=(r.comp N.subtype).codRestrict A (fun x=>⟨x,x.property,rfl⟩)
 let u:=E.toMonoidHom.comp f
 have hinv (g:P) (x:N):u (AN g x)=u x:=by
  apply Aj E
  apply Ad
  change r (g*x.val*g⁻¹)=r x.val
  have hx:r x.val∈A:=⟨x,x.property,rfl⟩
  rw[Ag,Ag,AG,Ah.mp (hle hx),Ax]
 let q:=Af N
 have hmem (x:P):q x=1↔x∈N:=Ai _
 have sur:Av q:=Al N
 choose s hs using sur
 let t:P⧸N→P:=fun x=>if x=1 then 1 else s x
 have ht (x):q (t x)=x:=by
  unfold t
  split
  ·rename_i h;rw[AB,h]
  ·exact hs x
 have ht1:t 1=1:=if_pos rfl
 let n (x:P):N:=⟨x* (t (q x))⁻¹,(hmem _).mp (by rw[Ag,AG,ht,AX])⟩
 let coord (x:P):=(u (n x)).toAdd
 let β (x y:P⧸N):=coord (t x*t y)
 have hcoord (x:N):coord x=(u x).toAdd:=by
  have h:n x=x:=Ad (by
   change x.val* (t (q x.val))⁻¹=x.val
   rw[(hmem _).mpr x.property,ht1,DJ,AD])
  simp only[coord,h]
 have ht0 (x):coord (t x)=0:=by
  have h:n (t x)=1:=Ad (by
   change t x* (t (q (t x)))⁻¹=1
   rw[ht,AX])
  simp[coord,h]
 have fac (x y:P):coord (x*y)=coord x+coord y+β (q x) (q y):=by
  have h:n (x*y)=n x*AN (t (q x)) (n y) *n (t (q x) *t (q y)):=by
   apply Ad
   simp only[Cz,B7,n,Ag,ht]
   group
  simp only[β,coord,h,Ag,hinv,toAdd_mul]
 have sc:Qd β:=by
  refine⟨fun x=>by simp[β,ht1,ht0],fun x y z=>?_⟩
  have hh:=Aj coord (Ak (t x) (t y) (t z))
  simp only[fac,Ag,ht,ht0,Db,Ca] at hh
  exact hh
 have zero (x) (hx:x∈J):coord x=0:=by
  have hxN:=hjk.le (Co hx)
  rw[hcoord ⟨x,hxN⟩,Ir]
  change E _=1
  rw[←AB E,E.injective.eq_iff,HA]
  exact(Ai _).mpr hx
 refine⟨β,coord,⟨zero,?_,fac⟩,sc⟩
 obtain⟨⟨_,x,hx,rfl⟩,hx'⟩:=E.surjective (Cs 1)
 have h1:coord x=1:=(hcoord ⟨x,hx⟩).trans (Aj Gd hx')
 obtain⟨j,hj,k,hk,rfl⟩:=Ee.mp (hjk.ge hx)
 rw[fac,zero _ hj,(hmem _).mpr (hjk.le (Co hj)),(sc.1 _).1,
  Db,Ca] at h1
 exact⟨k,hk,h1⟩
lemma Qbp [Finite P] [L.Normal] {H:Subgroup P} (lh:L≤H)
  (c:P→L) (hfix: ∀x∈H,c x=1)
  (hcent: ∀x∈N,(c x).val∈Ae P)
  (hmul: ∀x y,c (x*y)=c x*AN x (c y)):
  ∃a:Qg N L H lh, ∀x,a.val x=(c x).val*x:=by
 let α:P→*P:={
  toFun:=fun x=>(c x).val*x
  map_one':=by simp[hfix _ H.one_mem]
  map_mul':=by
   intro x y
   rw[hmul,Cz,B7]
   group}
 have fix (x) (hx:x∈H):α x=x:=by
  change (c x).val*x=x
  simp[hfix x hx]
 have inj:Ap α:=by
  intro x y e
  have he:x*y⁻¹∈H:=by
   change (c x).val*x=(c y).val*y at e
   exact lh (show x*y⁻¹∈L from by
    have ht:x*y⁻¹=(c x).val⁻¹* (c y).val:=by
     rw[An,Ak,eq_inv_mul_iff_mul_eq]
     exact e
    rw[ht]
    exact L.mul_mem (L.inv_mem (c x).property) (c y).property)
  apply Cw.mp
  rw[←fix _ he,Ag,AG,e,AX]
 let a:MulAut P:=A9 α
  ((BF α).mpr ⟨inj,rfl⟩)
 have move (x):a x*x⁻¹=(c x).val:=Ax _ _
 exact⟨⟨a,fun x=>(move x).symm▸(c x).property,
  fun x hx=>(move x).symm▸hcent x hx,fix⟩,fun _=>rfl⟩
lemma Qb8 [Finite P] [L.Normal] {H:Subgroup P} (hp:p.Prime)
  (he:Qa p L) (lh:L≤H) (hj:H≤J) (hjk:J⊔K=N)
  (q:P→*W) (sur:Av q) (hker: ∀x∈N,q x=1)
  (ρ:W→*MulAut L) (hρ: ∀x,ρ (q x)=AN x)
  {β γ:W→W→ZMod p} {b g:P→ZMod p}
  (hb:Coordinates J K q β b) (hg: ∀x y,g (x*y)=g x+g y+γ (q x) (q y))
  {T:Type} (t:T→L) (hi:Ap t)
  (sep:Coordinates K J q γ g∨ ∀u,t u=1)
  (ht: ∀u x,ρ x (t u)=t u) (hz: ∀u x,x∈H→t u^(g x).val=1):
  Aa (Σu,Qav ρ β γ (t u))≤Aa (Qg N L H lh):=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 have:Fact (1<p):=⟨hp.one_lt⟩
 let:CommGroup L:={(inferInstance:Group L) with
  mul_comm:=fun a d=>Ad (he.1 _ a.property _ d.property)}
 have exp (a:L):a^p=1:=Ad (by rw[Eb];exact he.2 _ a.property)
 have cent (a:L) (ha: ∀x,ρ x a=a):a.val∈Ae P:=by
  apply Ah.mpr
  intro x
  have e:=ha (q x)
  rw[hρ] at e
  exact An.mp (Aj Az e)
 let D:= Σu,Qav ρ β γ (t u)
 let c (w:D) (x:P):=w.2.val.1^(b x).val*t w.1^(g x).val*w.2.val.2 (q x)
 have cn (w:D) (x) (hx:x∈N):
   c w x=w.2.val.1^(b x).val*t w.1^(g x).val:=by
  simp only[c,hker x hx,w.2.property.2.1,AD]
 have ex (w:D): ∃a:Qg N L H lh, ∀x,a.val x=(c w x).val*x:=by
  apply Qbp lh (c w)
  ·intro x hx
   have h:=hj hx
   rw[cn w x (hjk.le (Co h)),hb.zero x h,EQ,Cc,
    AK,hz _ _ hx]
  ·intro x hx
   rw[cn w x hx]
   apply cent
   intro y
   rw[Ag,AE,AE,w.2.property.1,ht]
  ·intro x y
   have hw:=w.2.property.2.2 (q x) (q y)
   simp only[c, ←hρ,hb.factor,hg,QO (exp _),Ag,AE,
    w.2.property.1,ht]
   calc
    _=w.2.val.1^(b x).val*t w.1^(g x).val*
      (w.2.val.1^(b y).val*t w.1^(g y).val) *
      (w.2.val.1^(β (q x) (q y)).val*t w.1^(γ (q x) (q y)).val*
      w.2.val.2 (q x*q y)):=by ac_rfl
    _=_:=by rw[←hw,G9]
 choose a ha using ex
 apply Ar a
 intro w v e
 have ec (x):c w x=c v x:=by
  apply Ad
  apply Bg (b:=x)
  rw[←ha, ←ha,e]
 obtain⟨y,hy,ey⟩:=hb.unit
 have hyN:=hjk.le (Do hy)
 have eu:w.1=v.1:=by
  apply hi
  rcases sep with hs|hs
  ·obtain⟨x,hx,ex⟩:=hs.unit
   have hxN:=hjk.le (Co hx)
   simpa only[cn w x hxN,cn v x hxN,hb.zero x hx,ex,EQ,Gi,
    Cc,BO,AK] using ec x
  ·rw[hs,hs]
 have es:w.2.val.1=v.2.val.1:=by
  simpa only[cn w y hyN,cn v y hyN,eu,ey,Gi,BO,mul_left_inj]
   using ec y
 have ef:w.2.val.2=v.2.val.2:=by
  funext z
  obtain⟨r,rfl⟩:=sur z
  have h:=ec r
  simp only[c,es,eu,FT] at h
  exact h
 obtain⟨u,w⟩:=w
 obtain⟨u',v⟩:=v
 change u=u' at eu
 subst u'
 exact Aj (KG u) (Ad (Bq es ef))
section Modules
variable {F:Type} [CommGroup F]
lemma QfJ (hp:p.Prime) (he: ∀x:F,x^p=1) (A:Subgroup F):
  ∃f:F→*A, ∀a:A,f a=a:=by
 have:Fact p.Prime:=⟨hp⟩
 let _:Module (ZMod p) (Additive F):=
  B6 (fun x=>Aj AR (he x.toMul))
 let _:Module (ZMod p) (Additive A):=
  B6 (fun x=>Aj AR
   (show x.toMul^p=1 from Ad (he _)))
 let i:Additive A→ₗ[ZMod p] Additive F:=A.subtype.toAdditive.toZModLinearMap p
 obtain⟨r,hr⟩:=Ib i
  (Ew.mpr (fun x y h=>
   Aj AR (show x.toMul=y.toMul from Ad h)))
 exact⟨Eu.symm r.toAddMonoidHom,fun a=>
  Ku hr (AR a)⟩
end Modules
lemma Qbo [Finite P] [N.Normal] [L.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (he : Qa p L) (hlj : L ≤ J) (hjn : J ≤ N)
    (ρ : (P ⧸ N) →* MulAut L) (hρ : ∀ x, ρ (Af N x) = AN x)
    {β : (P ⧸ N) → (P ⧸ N) → ZMod p} {b : P → ZMod p}
    (hb : Coordinates J N (Af N) β b) (hβ : Qd β)
    [Fintype (P ⧸ N)] {r h j : ℕ} {D : Qv (P ⧸ N) p r h} {B : Qv (P ⧸ N) p h j}
    {ι : L → (P ⧸ N) → Col p r} (res : Resolution ρ D B ι)
    (hu : Aa (Qg N L J hlj) ≤ Aa L) :
    Aa (Qg N L J hlj) = Aa L ∧ QB β D B = h := by
  have : Fact p.Prime := ⟨hp⟩
  let q := Af N
  have hker (x) (hx : x ∈ N) : q x = 1 := (Ai _).mpr hx
  have hbnd : Aa (Qav ρ β β 1) ≤ Aa (Qg N L J hlj) := by
    have h1 := Qb8 hp he hlj Bk (E4.mpr hjn) q
      (Al N) hker ρ hρ hb hb.factor
      (fun _ : Unit => (1 : L)) (fun _ _ _ => Cm _ _)
      (JU (fun _ => rfl)) (fun _ _ => AB _) (fun _ _ _ => EA _)
    simpa only [H9, FX, F3, IW,
      FY] using h1
  have h1 (x) : ι 1 x = 0 := by
    have e := res.mul (1 : L) 1 x
    rw [AK] at e
    exact DV.mp e.symm
  have hlow := (Qb7 hp res hβ hβ 1 0 h1 0 (by simp)).trans
    (Bp _ hbnd)
  have ub := (Qar hp (hP.to_quotient N) res.toComplexPair hβ).1
  have eq : QB β D B = h := A1 ub ((DW hp.one_lt).mp
    (A8 (hlow.trans (Bp _ hu)) AO))
  rw [eq] at hlow
  exact ⟨A1 hu (Bl hlow (EP hp.pos _)),eq⟩
lemma Qhr [Fintype W] {r h j : ℕ} {D : Qv W p r h} {B : Qv W p h j}
    {ρ : W →* MulAut V} {ι : V → W → Col p r} (res : Resolution ρ D B ι)
    (q : P →* W) (sur : Av q)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (hc : Coordinates J N q β c) (hβ : Qd β)
    (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hz : ∀ x, Qm B (f x) = 0) (b : Col p h)
    (hk : ∀ x, q x = 1 → ∀ t, f x t = c x • b) :
    Q7 β B (fun _ => b) ∈ AL (Qw B) := by
  have sur' := sur
  choose s hs using sur
  let v (t : W) := f (s t) 1 - c (s t) • b
  have hv (x : P) : v (q x) = f x 1 - c x • b := by
    let n := x * (s (q x))⁻¹
    have hn : q n = 1 := by simp [n,hs]
    have e : x = n * s (q x) := by simp [n]
    have e1 := hf n (s (q x)) 1
    have e2 := hc.factor n (s (q x))
    rw [← e,hk n hn,hn,AD] at e1
    rw [← e,hn,(hβ.1 _).1,Ca] at e2
    unfold v
    rw [e1,e2,Cx]
    abel
  have step (x : P) (a : W) :
      β a (q x) • b = f x a - c x • b - (v (a * q x) - v a) := by
    have e := hv (s a * x)
    rw [Ag,hs,hf,hs,AK,hc.factor,hs,Cx,Cx] at e
    rw [e]
    unfold v
    abel
  obtain ⟨w,hw⟩ := res.constantsB (Qm B v 1)
  refine ⟨w-v,?_⟩
  rw [EB]
  change Qm B w - Qm B v = _
  rw [hw]
  funext t
  obtain ⟨x,rfl⟩ := sur' t
  have e := AW (hz x) 1
  simp only [Qm,AD,CF] at e
  simp only [Q7, ← Cy,step,EB,Bu,e,res.augB,
    Qm,AD,JX]
  abel
lemma QdY [N.Normal] [J.Normal] (hp : p.Prime) (hn : Qa p N)
    (hjn : J ≤ N) {r : ℕ} (q : P →* W) (sur : Av q)
    (hk : ∀ x, q x = 1 ↔ x ∈ N) (ι : J → W → Col p r)
    (hm : ∀ x y t, ι (x*y) t = ι x t + ι y t)
    (he : ∀ x (a : J) t, ι (AN x a) t = ι a (t * q x)) :
    ∃ F : P → W → Col p r, (∀ x y t, F (x*y) t = F x t + F y (t*q x)) ∧
      ∀ a : J, F a = ι a := by
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun a b => Ad (hn.1 _ a.property _ b.property) }
  obtain ⟨π,hπ⟩ := QfJ hp (fun x : N => Ad
    (show (x : P) ^ p = 1 from hn.2 x x.property)) (J.subgroupOf N)
  let proj (a : N) : J := ⟨(π a).val.val,(π a).property⟩
  have hproj (a b : N) : proj (a*b) = proj a * proj b := by
    apply Ad
    change (π (a*b)).val.val = _
    rw [Ag]; rfl
  choose s hs using sur
  let n (x : P) (t : W) : N := ⟨s t * x * (s (t*q x))⁻¹,
    (hk _).mp (by simp only [Ag,AG,hs,AX])⟩
  refine ⟨fun x t => ι (proj (n x t)) 1,?_,?_⟩
  · intro x y t
    have h : n (x*y) t = n x t * n y (t*q x) := by
      apply Ad
      simp only [n,Ag,Cz,Ak]
      group
    dsimp only
    rw [h,hproj,hm]
  intro a
  funext t
  have eq : proj (n a t) = AN (s t) a := by
    let j := AN (s t) a
    let u : J.subgroupOf N := ⟨⟨j.val,hjn j.property⟩,j.property⟩
    have hn : n a t = u.val := Ad (by
      change s t * a.val * (s (t*q a))⁻¹ = s t * a.val * (s t)⁻¹
      rw [(hk _).mpr (hjn a.property),AD])
    apply Ad
    change (π (n a t)).val.val = _
    rw [hn,hπ]
  dsimp only
  rw [eq,he,hs,AK]
lemma QcZ [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    [J.Normal] (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J)
    {β : W → W → ZMod p} {c : P → ZMod p}
    (q : P →* W) (sur : Function.Surjective q) (hk : ∀ x, q x = 1 ↔ x ∈ N)
    (hc : Coordinates J N q β c) (hβ : Qd β)
    {h : ℕ} (f : P → W → Col p h) (hf : ∀ x y t, f (x*y) t = f x t + f y (t*q x))
    (hj : ∀ x ∈ J, ∀ t, f x t = 0) (e : P) (hen : e ∈ N) (heu : c e = 1) :
    ∀ x, q x = 1 → ∀ t, f x t = c x • f e 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have qe := (hk e).mpr hen
  have con (t : W) : f e t = f e 1 := by
    obtain ⟨g,rfl⟩ := sur t
    have h := commutator_le.mp hz g (mem_top _) e hen
    have eq := hf ⁅g,e⁆ (e*g) 1
    rw [show ⁅g,e⁆ * (e*g) = g*e by rw [commutatorElement_def]; group,
      hj _ h, (hk _).mpr (hjn h), mul_one, zero_add, hf, hf, qe, one_mul, one_mul,
      add_comm (f e 1)] at eq
    exact add_left_cancel eq
  have hej : e ∉ J := fun h => one_ne_zero (heu.symm.trans (hc.zero e h))
  have join : zpowers e ⊔ J = N := by
    apply eq_of_le_of_card_ge (sup_le (zpowers_le.mpr hen) hjn)
    rw [← Qq hjn,hi,← Qq (show J ≤ zpowers e ⊔ J from le_sup_right)]
    exact Nat.mul_le_mul_left _ (QaB hp hP
      (fun h => hej (h (mem_sup_left (mem_zpowers e)))))
  intro x hx t
  obtain ⟨w,hw,y,hy,rfl⟩ := mem_sup_of_normal_right.mp (join.ge ((hk x).mp hx))
  obtain ⟨n,rfl⟩ := mem_powers_iff_mem_zpowers.mpr hw
  have en (n : ℕ) : f (e^n) t = c (e^n) • f e 1 := by
    induction n with
    | zero => rw [pow_zero,hj _ J.one_mem,hc.zero _ J.one_mem,zero_smul]
    | succ n ih =>
      rw [pow_succ,hf,ih,con (t*q (e^n)),hc.factor,qe,(hβ.1 _).2,add_zero,heu,
        add_smul,one_smul]
  rw [hf,hj _ hy,add_zero,hc.factor,hc.zero _ hy,(hk _).mpr (hjn hy),
    (hβ.1 _).2,add_zero,add_zero,en]
set_option maxHeartbeats 1000000 in
lemma QfI [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hj : J.Normal) (hn' : Qa p N) (he : Qa p J)
    (hc : J ≤ Am (N : Set P)) (hjn : J ≤ N) (hi : J.relIndex N = p)
    (hs : ∀ x ∈ Ae P, x ^ p = 1 → x ∈ J) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ J) :
    Aa J < Aa (Qg N J J Bk) := by
  classical
  by_contra! hu
  let : Fintype (P ⧸ N) := Dk _
  have : Fact p.Prime := ⟨hp⟩
  let q := Af N
  have hk (x) : q x = 1 ↔ x ∈ N := Ai _
  have sur : Av q := Al N
  have le : N ≤ (AN (H := J)).ker := by
    intro x hx
    apply Au.mpr
    apply Ay
    intro a
    apply Ad
    rw [B7, hc a.property x hx, Ax]
    rfl
  let ρ := Cv N (AN (H := J)) le
  obtain ⟨β,c,hc',hβ⟩ := Qbg hp hP (E4.mpr hjn) hi
  obtain ⟨r,h,j,D,B,ι,res⟩ := Qad hp (hP.to_quotient N)
    (fun x y : J => Ad (he.1 _ x.property _ y.property))
    (fun x : J => Ad (by rw [Eb]; exact he.2 _ x.property)) ρ
  have eq := (Qbo hp hP he Bk hjn ρ (fun _ => rfl) hc' hβ res hu).2
  obtain ⟨F,hF,hJ⟩ := QdY hp hn' hjn q sur hk ι res.mul
    (fun x => res.equivariant (q x))
  let f (x : P) := Qm D (F x)
  have hf (x y : P) (t) : f (x*y) t = f x t + f y (t*q x) := by
    simp only [f,Qm,hF,BW,AP,Ak]
  have hzero (x : P) (hx : x ∈ J) (t) : f x t = 0 := by
    unfold f
    rw [hJ ⟨x,hx⟩]
    exact res.Qi0 _ _
  obtain ⟨e,hen,heu⟩ := hc'.unit
  have heq := QcZ hp hP hjn hi hz q sur hk hc' hβ f hf hzero e hen heu
  have he1 : f e = fun _ => f e 1 := Bi fun t => by
    simpa only [heu,FY] using heq e ((hk _).mpr hen) t
  have hmem := Qhr res q sur hc' hβ f hf (fun x => res.zero (F x)) (f e 1) heq
  rw [← he1] at hmem
  have he0 := (Qar hp (hP.to_quotient N) res.toComplexPair hβ).2.2
    eq (f e) (res.zero _) hmem
  obtain ⟨a,ha⟩ := (res.exactD (F e)).mp he0
  have ea : F a = F e := (hJ a).trans ha
  let z := e * (a : P)⁻¹
  have zn : z ∈ N := N.mul_mem hen (N.inv_mem (hjn a.property))
  have f1 (t) : F 1 t = 0 := by
    have h := hF 1 1 t
    rw [AK,AB,AD] at h
    exact DV.mp h.symm
  have zf (t) : F z t = 0 := by
    have h := hF (a : P) (a : P)⁻¹ t
    rw [AX,f1,(hk _).mpr (hjn a.property),AD,ea] at h
    unfold z
    rw [hF,(hk _).mpr hen,AD]
    exact h.symm
  have zc : z ∈ Ae P := by
    apply Ah.mpr
    intro g
    have mem := DD.mp hz g (By _) z zn
    have zero : F ⁅g,z⁆ = F 1 := by
      funext t
      have h := hF ⁅g,z⁆ (z*g) t
      rw [show ⁅g,z⁆ * (z*g) = g*z by rw [DH]; group,
        (hk _).mpr (hjn mem),AD,hF g z,hF z g,(hk _).mpr zn,AD,zf,zf,
        Ca,Db] at h
      rw [f1]
      exact add_eq_right.mp h.symm
    have hz' : (⟨⁅g,z⁆,mem⟩ : J) = 1 := res.inj
      ((hJ _).symm.trans (zero.trans (hJ 1)))
    exact AJ.mp (Aj Az hz')
  have ez := J.mul_mem (hs z zc (hn'.2 z zn)) a.property
  rw [show z * (a : P) = e by simp [z]] at ez
  exact I8 (heu.symm.trans (hc'.zero _ ez))
end Plane
lemma Qa5 [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn:N.Normal) (hj:J.Normal) (hk:K.Normal) (hl:L.Normal)
  (he:Qa p L) (hc:L≤Am (N:Set P))
  (hs: ∀z∈Ae P,z^p=1→z∈L)
  (hjk:J⊔K=N) (hij:J.relIndex N=p) (hik:K.relIndex N=p)
  (hlj:L≤J) (hlk:L≤K)
  (h:Aa (Qg N L J hlj)≤Aa L):
  Aa L*QaN p P≤Aa (Qg N L (J⊓K) (Hq hlj hlk)):=by
 classical
 let q:=Af N
 have hker (x) (hx:x∈N):q x=1:=(Ai _).mpr hx
 have sur:Av q:=Al N
 have le:N≤(AN (H:=L)).ker:=by
  intro x hx
  apply Au.mpr
  apply Ay
  intro a
  apply Ad
  rw[B7,hc a.property x hx,Ax]
  rfl
 let ρ:=Cv N (AN (H:=L)) le
 have hρ (x):ρ (q x)=AN x:=rfl
 obtain⟨β,b,hb,hβ⟩:=Qbg hp hP hjk hij
 obtain⟨γ,g,hg,hγ⟩:=Qbg hp hP ((sup_comm K J).trans hjk) hik
 have atOne:Aa (Qav ρ β γ 1)≤Aa L:=by
  have h1:=Qb8 hp he hlj Bk hjk q sur hker ρ hρ hb hg.factor
   (fun _:Unit=>(1:L)) (fun _ _ _=>Cm _ _)
   (JU (fun _=>rfl)) (fun _ _=>AB _) (fun _ _ _=>EA _)
  simpa only[H9,FX,F3,IW,
   FY] using h1.trans h
 let T:={z:P//z∈Ae P∧z^p=1}
 let:Fintype T:=Dk _
 let t:T→L:=fun u=>⟨u.val,hs u.val u.property.1 u.property.2⟩
 have ht (u:T) (x):ρ x (t u)=t u:=by
  obtain⟨x,rfl⟩:=sur x
  rw[hρ]
  apply Ad
  rw[B7,Ah.mp (show(t u).val∈Ae P from u.property.1),
   Ax]
 have hlow (u:T):=QfM hp (hP.to_quotient N)
  (fun x y:L=>Ad (he.1 _ x.property _ y.property))
  (fun x:L=>Ad (by rw[Eb];exact he.2 _ x.property))
  ρ hβ hγ atOne (t u) (ht u)
 refine F7 ?_ (Qb8 hp he (Hq hlj hlk) Bz hjk q sur hker ρ hρ hb hg.factor
  t (fun _ _ e=>Ad (Aj (fun a:L=>a.val) e)) (IG hg) ht
  (fun u x hx=>by rw[hg.zero x hx.2,EQ,Cc]))
 rw[H9]
 refine F7 ?_ (Finset.sum_le_sum (s:=HM) (fun u _=>hlow u))
 change Aa L*Aa T≤ ∑_u:T,Aa L
 rw[FX,F3,smul_eq_mul,Dn (α:=T),
  BU]
lemma Qaq [Finite P] (hp : p.Prime)
    (hkn : K ≤ N) (hz : ⁅(⊤ : Subgroup P),N⁆ ≤ K) (hpw : ∀ n ∈ N, n ^ p ∈ K)
    {x : P} (hxn : x ∈ N) (hxk : x ∉ K) :
    ∃ J : Subgroup P, K ≤ J ∧ J ≤ N ∧ J.relIndex N = p ∧ x ∉ J ∧ At x ⊔ J = N := by
  let s : Set ℕ := {i | ∃ J : Subgroup P, Aa J = i ∧ K ≤ J ∧ J ≤ N ∧ x ∉ J}
  have hs : s.Nonempty := ⟨_, K, rfl, Bk, hkn, hxk⟩
  have hb : BddAbove s := by
    refine ⟨Aa N, ?_⟩
    rintro _ ⟨J, rfl, _, hj, _⟩
    exact BK hj
  obtain ⟨J, he, hkj, hjn, hxj⟩ := Fx hs hb
  have hj : J.Normal := C5.mp
    ((Dw Bk hjn).trans (hz.trans hkj))
  have idx (y : P) (hy : y ∈ N) (hyj : y ∉ J) : J.relIndex (At y ⊔ J) = p := by
    rw [CY]
    have hpow : (Af J y) ^ p = 1 := by
      rw [← AE]
      exact (Ai _).mpr (hkj (hpw y hy))
    have hne' : Af J y ≠ 1 := fun h => hyj ((Ai _).mp h)
    have hi := Fs (At y) (Af J)
    rw [BM, EY, AZ] at hi
    have : Fact p.Prime := ⟨hp⟩
    exact hi.trans (BS hpow hne')
  have hall : At x ⊔ J = N := by
    refine A1 (BE (Ba.mpr hxn) hjn) ?_
    intro y hy
    by_cases hyj : y ∈ J
    · exact Do hyj
    have hx' : x ∈ At y ⊔ J := by
      by_contra hn
      have hm := Gy hb (show Aa ↥(At y ⊔ J) ∈ s from
        ⟨_, rfl, hkj.trans Bc, BE (Ba.mpr hy) hjn, hn⟩)
      exact hyj ((AH Bc (hm.trans he.ge)).ge
        (Co (AU y)))
    have hxy : At x ⊔ J = At y ⊔ J := by
      apply AH (BE (Ba.mpr hx') Bc)
      rw [← Qq (show J ≤ At y ⊔ J from Bc), idx y hy hyj,
        ← Qq (show J ≤ At x ⊔ J from Bc), idx x hxn hxj]
    exact hxy.ge (Co (AU y))
  exact ⟨J, hkj, hjn, by rw [← hall]; exact idx x hxn hxj, hxj, hall⟩
lemma Qc1 (b:Layers p N L K): ⁅(⊤ :Subgroup P),N⁆ ≤K:=by
 rw[b.base]
 exact Bc.trans BQ
lemma QeR (b:Layers p N L K):L≤Am (N:Set P):=
 fun _ h=>((b.soc _).mp h).2.1
lemma Qcs [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn:N.Normal) (b:Layers p N L K)
  (hkj:K≤J) (hjn:J≤N) (hi:J.relIndex N=p):
  Aa L≤Aa (Qg N L J (b.lk.trans hkj)):=by
 classical
 have hl:=b.ln
 have hj:J.Normal:=C5.mp
  ((Dw Bk hjn).trans ((Qc1 b).trans hkj))
 by_cases hu:Aa (Qg N L J (b.lk.trans hkj))≤Aa L
 ·have le:N≤(AN (H:=L)).ker:=by
   intro x hx
   apply Au.mpr
   apply Ay
   intro a
   apply Ad
   rw[B7,QeR b a.property x hx,Ax]
   rfl
  let ρ:=Cv N (AN (H:=L)) le
  let:Fintype (P⧸N):=Dk _
  have he:=QaA b
  obtain⟨β,c,hc,hβ⟩:=Qbg hp hP (E4.mpr hjn) hi
  obtain⟨r,h,j,D,B,ι,res⟩:=Qad hp (hP.to_quotient N)
   (fun x y:L=>Ad (he.1 _ x.property _ y.property))
   (fun x:L=>Ad (by rw[Eb];exact he.2 _ x.property)) ρ
  exact(Qbo hp hP he (b.lk.trans hkj) hjn ρ (fun _=>rfl) hc hβ res hu).1.ge
 exact le_of_not_ge hu
lemma QbF [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn:N.Normal) (b:Layers p N L K) (hm:Qe p M) (hmn:M≤N)
  (hkj:K≤J) (hjn:J≤N) (hi:J.relIndex N=p)
  (he:Aa (Qg N L J (b.lk.trans hkj))=Aa L):
  Aa L*QaN p P^(BZ p (K.relIndex N) -1)≤
   Aa (Qg N L K b.lk):=by
 have hz:=Qc1 b
 suffices∀R:Subgroup P, ∀hkr:K≤R,R≤J→
   Aa L*QaN p P^(BZ p (R.relIndex N) -1)≤
    Aa (Qg N L R (b.lk.trans hkr)) from this K Bk hkj
 intro R
 induction R using J6 with
 |ind R ih=>
  intro hkr hrj
  by_cases hjr:J≤R
  ·have er:=A1 hrj hjr
   subst R
   have elog:BZ p p=1:=by simpa using FO hp.one_lt 1
   rw[hi,elog,Nat.sub_self,Cc,AD]
   exact he.ge
  obtain⟨x,hx,hxr⟩:=FA.mp (show ¬(J:Set P)⊆R from hjr)
  have hr:R.Normal:=C5.mp
   ((Dw Bk (hrj.trans hjn)).trans (hz.trans hkr))
  have pw (n:P) (hn:n∈N):n^p∈R:=by
   apply hkr
   rw[b.base]
   exact Do (DL ⟨n,hn,rfl⟩)
  let T:=At x⊔R
  have hrt:R<T:=lt_of_le_not_ge Bc
   (fun h=>hxr (h (Co (AU x))))
  have htj:T≤J:=BE (Ba.mpr hx) hrj
  have hti:R.relIndex T=p:=by
   have hpow:(Af R x)^p=1:=by
    rw[←AE]
    exact(Ai _).mpr (pw x (hjn hx))
   have hne:Af R x≠1:=
    fun h=>hxr ((Ai _).mp h)
   have h:=Fs (At x) (Af R)
   rw[BM,EY,AZ] at h
   have:Fact p.Prime:=⟨hp⟩
   unfold T
   rw[CY]
   exact h.trans (BS hpow hne)
  have e:=DO R T N hrt.le (htj.trans hjn)
  have e':=DO T J N htj hjn
  rw[hti] at e
  rw[hi] at e'
  have epos:0<T.relIndex J:=by
   have:Fact p.Prime:=⟨hp⟩
   rw[←Q0 hp hP]
   exact EP hp.pos _
  have lt:1≤BZ p (T.relIndex N):=Cd hp.one_lt (by
   rw[BO,←e'];exact HI _ epos)
  have el:BZ p (R.relIndex N)=1+BZ p (T.relIndex N):=by
   apply Nat.pow_right_injective hp.one_lt
   dsimp only
   rw[Q0 hp hP,Dr,BO,Q0 hp hP,e]
  have rem:=ih T hrt (hkr.trans hrt.le) htj
  rw[show BZ p (R.relIndex N) -1=BZ p (T.relIndex N) -1+1 by omega,
   BV, ←In]
  refine(Bp _ rem).trans ?_
  obtain⟨B,hrb,hbn,hbi,hxb,hjoin⟩:=Qaq hp (hrj.trans hjn)
   (hz.trans hkr) pw (hjn hx) hxr
  have hb:B.Normal:=C5.mp
   ((Dw Bk hbn).trans ((hz.trans hkr).trans hrb))
  have hj:J.Normal:=C5.mp
   ((Dw Bk hjn).trans (hz.trans hkj))
  have hjb:J⊔B=N:=A1 (BE hjn hbn)
   (hjoin.ge.trans (Dm (Ba.mpr hx) _))
  have hs (s:P) (hs:s∈Ae P) (hs':s^p=1):s∈L:=
   (b.soc _).mpr ⟨hmn (Ql hp hP hm hs'
    (fun y _=>Ah.mp hs y)),fun y _=>Ah.mp hs y,hs'⟩
  have hplane:=Qa5 hp hP hn hj hb b.ln (QaA b) (QeR b)
   hs hjb hi hbi (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)) he.le
  let E:=Qg N L (J⊓B) (Hq (b.lk.trans hkj) (b.lk.trans (hkr.trans hrb)))
  let F:=Qg N L T (b.lk.trans (hkr.trans hrt.le))
  let A:=Qg N L R (b.lk.trans hkr)
  have subE:E≤A:=fun _ h=>⟨h.1,h.2.1,fun y hy=>h.2.2 y ⟨hrj hy,hrb hy⟩⟩
  have subF:F≤A:=fun _ h=>⟨h.1,h.2.1,fun y hy=>h.2.2 y (hrt.le hy)⟩
  have hinter:E⊓F≤Qg N L J (b.lk.trans hkj):=by
   intro a ha
   refine⟨ha.1.1,ha.1.2.1,fun y hy=>?_⟩
   obtain⟨l,hl,k,hk,rfl⟩:=C2.mp (hjoin.ge (hjn hy))
   have hk':k∈J:=(J.mul_mem_cancel_left (Ba.mpr hx hl)).mp hy
   rw[Ag,ha.2.2.2 l (Co hl),ha.1.2.2 k ⟨hk',hk⟩]
  have hind:QaN p P≤F.relIndex E:=by
   have hbound:=(BK hinter).trans he.le
   apply A8 _ (AO (α:=L))
   exact hplane.trans ((Qs E F).ge.trans (Bp _ hbound))
  have commute:E≤Am (F:Set (MulAut P)):=fun _ he _ hf=>
   (Qn (QaA b) (b.lk.trans hkr) N).elem.1 _ (subF hf) _ (subE he)
  exact(Bw (Aa F) hind).trans
   ((QbH commute).ge.trans (BK (BE subE subF)))
lemma QaT [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hm:Qb p M) (hj:J.Normal) (hjm:J≤M) (hi:J.relIndex M=p)
  (hs: ∀x∈Ae P,x^p=1→x∈J):
  Aa M≤Aa (Qg M J J Bk):=by
 have hlt:J<M:=⟨hjm,fun h=>hp.ne_one (hi.symm.trans (CK.mpr h))⟩
 obtain⟨T,hjt,htm,hti,ht,_⟩:=QW hp hP hP Ac hlt
  (fun g x hx=>hj.conj_mem x hx g) (fun g x hx=>hm.2.conj_mem x hx g)
 have et:J=T:=AH hjt (Bl
  (show Aa T*p≤Aa J*p by
   rw[←hti,Qq htm,hti,←hi,Qq hjm]) hp.pos)
 subst T
 have hz: ⁅(⊤ :Subgroup P),M⁆ ≤J:=
  DD.mpr fun g _ x hx=>ht g x hx
 have ha:Qa p J:=⟨fun x hx y hy=>hm.1.1.1 x (hjm hx) y (hjm hy),
  fun x hx=>hm.1.1.2 x (hjm hx)⟩
 have hc:J≤Am (M:Set P):=
  fun x hx y hy=>hm.1.1.1 y hy x (hjm hx)
 have lb:=QfI hp hP hm.2 hj hm.1.1 ha hc hjm hi hs hz
 let D:=Qg M J J Bk
 have hd:IsPGroup p D:=fun x=>⟨1,by
  rw[BO];exact Ad ((Qn ha Bk M).elem.2 _ x.property)⟩
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨d,ed⟩:=hd.exists_card_eq
 obtain⟨j,ej⟩:=(hP.to_subgroup J).exists_card_eq
 change Aa J<Aa D at lb
 rw[ej,ed] at lb
 change Aa M≤Aa D
 rw[←Qq hjm,hi,ej,ed, ←BV]
 exact CQ hp.one_lt.le (Nat.succ_le_iff.mpr ((HY hp.one_lt).mp lb))
lemma QdA [Finite P] (hp:p.Prime)
  (b:Layers p N L K) (hmn:M≤N) (hne: ¬M≤K):
  ∃J:Subgroup P,K≤J∧J≤N∧J.relIndex N=p∧M⊔J=N:=by
 obtain⟨x,hx,hxk⟩:=FA.mp (show ¬(M:Set P)⊆K from hne)
 have pw (n:P) (hn:n∈N):n^p∈K:=by
  rw[b.base]
  exact Do (DL ⟨n,hn,rfl⟩)
 obtain⟨J,hkj,hjn,hi,_,hall⟩:=
  Qaq hp b.knle (Qc1 b) pw (hmn hx) hxk
 refine⟨J,hkj,hjn,hi,?_⟩
 exact A1 (BE hmn hjn) (hall.ge.trans (Dm (Ba.mpr hx) _))
lemma Qh4 {a:MulAut P} {y:P} (hz:a y*y⁻¹∈Ae P):
  Ac y*a=a*Ac y:=by
 rw[←Qh,Au,Ag,AG,Cw] at hz
 apply Ay
 intro x
 rw[Aq,Aq]
 conv_lhs=>rw[←hz]
 rw[As,As,Ag,Ag,AG]
lemma QdX {D:Subgroup (MulAut P)} (d:Shifts p N L K D):
  inn N≤Am (D:Set (MulAut P)):=by
 rintro _ ⟨n,hn,rfl⟩ a ha
 exact(Qh4 (d.central a ha n hn)).symm
lemma QdD [Finite P] (hp:p.Prime) (hE:Qam p P):1<QaN p P:=by
 have:Fact p.Prime:=⟨hp⟩
 have:Nontrivial P:=AI.mp fun hs=>
  hE.2.2.1 ⟨⟨fun _ _=>hs.elim _ _⟩⟩
 have:=hE.1.center_nontrivial
 obtain⟨z,hz⟩:=D3 (1:Ae P)
 have hz':(z:P)≠1:=fun h=>hz (Ad h)
 have ho:=Cl (Fd (z:P)).ne' (hE.1.dvd_orderOf hz')
 obtain⟨he,hn⟩:=Bb.mp ho
 exact B5.mpr
  ⟨⟨⟨_,(Ae P).pow_mem z.property _,he⟩,⟨1,El _,EA _⟩,
   fun h=>hn (Aj Az h)⟩⟩
lemma QiE [Finite P] [hp:Fact p.Prime] (hg:IsPGroup p P)
  (hn: ¬IsMulCommutative P):
  ∃χ:P→*Cp p×Cp p,Av χ∧frattini P≤χ.ker:=by
 have:Nontrivial P:=AI.mp fun hs=>
  hn ⟨⟨fun _ _=>hs.elim _ _⟩⟩
 have hc:Aa (Cp p)=p:=Bj _
 have:Fact (Aa (Cp p)).Prime:=⟨hc.symm▸hp.out⟩
 have coatom:IsCoatom (⊥ :Subgroup (Cp p)):=
  ⟨Jw,fun K h=>K.eq_bot_or_eq_top_of_prime_card.resolve_left h.ne'⟩
 obtain⟨f,hf⟩:=CenterElem.QI hg hc
 obtain⟨a,ha⟩:=AV p (D1 hc.symm)
 obtain⟨x,rfl⟩:=hf a
 rcases Bt (At x) with h|⟨U,hu,hx⟩
 ·exact(hn (Bv.mpr ⟨x,h⟩).isMulCommutative).elim
 have:=hg.isNilpotent
 have:U.Normal:=Dj U
  BI hu
 have:Nontrivial (P⧸U):=AI.mp
  (fun h=>hu.1 (AQ U h))
 obtain⟨g,hg'⟩:=CenterElem.QI (hg.to_quotient U) hc
 let b:=g.comp (Af U)
 have hb:Av b:=hg'.comp (Al U)
 have bx:b x=1:=by
  rw[show b x=g (Ea x) from rfl,
   (Ai _).mpr (hx (AU x)),AB]
 refine⟨f.prod b,?_,fun y hy=>Au.mpr (Bq
  (BR.mp (Ch (D9 hf coatom) hy))
  (BR.mp (Ch (D9 hb coatom) hy)))⟩
 rintro⟨u,v⟩
 obtain⟨y,rfl⟩:=hb v
 obtain⟨m,hm'⟩:=A2.mp
  (Be hc (Bb.mp ha).2 (g':=u/f y))
 refine⟨x^m*y,Bq ?_ ?_⟩
 ·change f (x^m*y)=u
  rw[Ag,Cg,hm',DI]
 ·change b (x^m*y)=b y
  rw[Ag,Cg,bx,Ha,AK]
lemma Qgr [Finite P] (hp:p.Prime) (hE:Qam p P) (hS:Qo p P)
  (hm:Qe p M): ¬M≤Ae P:=by
 intro hmc
 have:Fact p.Prime:=⟨hp⟩
 have hbig:1<Aa M:=by
  let f (z:{z:P//z∈Ae P∧z^p=1}):M:=
   ⟨z,Ql hp hE.1 hm z.property.2 (fun y _=>Ah.mp z.property.1 y)⟩
  exact(QdD hp hE).trans_le (Ar f
   (fun _ _ h=>Ad (Aj (fun m:M=>m.val) h)))
 obtain⟨χ,hχ,hφ⟩:=QiE hE.1 hE.2.2.1
 have tr (x:P) (hx:x∈M):χ x=1:=
  Au.mp (hφ (hS x (hmc hx) (hm.1.2 x hx)))
 have hc:Aa (Cp p)=p:=Bj _
 obtain⟨g,hg⟩:=AV p (D1 hc.symm)
 have gen: ∀x,x∈At g:=fun _=>
  Be hc (Bb.mp hg).2
 have d (v:M):orderOf v∣orderOf g:=by
  rw[hg,AS]
  exact Ad (hm.1.2 _ v.property)
 let _:CommGroup M:={(inferInstance:Group M) with
  mul_comm:=fun v w=>Ad (hm.1.1 _ v.property _ w.property)}
 let u (v:M):=monoidHomOfForallMemZpowers gen (d v)
 let b (v:M×M):P→*M:=
  (u v.1).comp ((DB _ _).comp χ) * (u v.2).comp ((Ep _ _).comp χ)
 have fix (v:M×M) (x:P) (hx:x∈M):b v x=1:=by simp[b,tr x hx]
 let D:=Qg M M M Bk
 have shifts (v:M×M): ∃a:D, ∀x:P,a.val x=(b v x:P) *x:=by
  let a:MulAut P:=
   {toFun x:=(b v x:P) *x
    invFun x:=(b v x:P)⁻¹*x
    left_inv x:=by simp[fix v _ (b v x).property]
    right_inv x:=by simp[fix v _ (b v x).property]
    map_mul' x y:=by
     rw[Ag,Cz,Ak,Ak, ←Ak (b v y:P),
      ←Ah.mp (hmc (b v y).property) x,Ak]}
  have diff (x:P):a x*x⁻¹=b v x:=Ax _ _
  refine⟨⟨a,fun x=>(diff x).symm▸(b v x).property,fun x _=>
   (diff x).symm▸hmc (b v x).property,fun x hx=>?_⟩,fun x=>rfl⟩
  exact Cw.mp ((diff x).trans (Aj Az (fix v x hx)))
 choose a ha using shifts
 have hi:Ap a:=by
  intro v w h
  have he (x:P):b v x=b w x:=Ad (Bg
   ((ha v x).symm.trans (by rw[h,ha])))
  obtain⟨x,hx⟩:=hχ (g,1)
  obtain⟨y,hy⟩:=hχ (1,g)
  exact Bq (by simpa[b,hx,u] using he x) (by simpa[b,hy,u] using he y)
 have hbd:Aa (M×M)≤Aa M:=(Ar a hi).trans
  ((Qb5 hp hE.2.1 (Qn hm.1 Bk M).elem).trans_eq
   (by rw[hE.2.2.2,hm.2]))
 rw[Bh] at hbd
 exact(HL AO hbig).not_ge hbd
lemma Qat [Finite P] (hp:p.Prime) (hE:Qam p P) (hS:Qo p P)
  (hm:Qe p M) (hc:M.Characteristic):
  ∃J:Subgroup P,J.Characteristic∧J≤M∧J.relIndex M=p∧
   ∀x∈Ae P,x^p=1→x∈J:=by
 have ht:M⊓Ae P<M:=B1 Bz
  (fun h=>Qgr hp hE hS hm (h.ge.trans CV))
 obtain⟨J,hj,hjm,hi,hfix,_⟩:=QW hp hE.1 hE.2.1 (Hg _) ht
  (fun g _ hx=>AM.mp (by infer_instance) g hx)
  (fun g _ hx=>AM.mp hc g hx)
 refine⟨J,AM.mpr ?_,hjm,hi,fun x hx he=>
  hj ⟨Ql hp hE.1 hm he (fun y _=>Ah.mp hx y),hx⟩⟩
 intro g x hx
 have h:g x*x⁻¹*x∈J:=J.mul_mem (hfix g x (hjm hx)) hx
 rw[DX] at h
 exact h
lemma QjD (hm:Qa p M):Qa p (inn M):=by
 constructor
 ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw[←Ag, ←Ag,hm.1 x hx y hy]
 ·rintro _ ⟨x,hx,rfl⟩
  rw[←AE,hm.2 x hx,AB]
lemma Qct {D : Subgroup (MulAut P)} (d : Shifts p N L K D)
    (hm : Qe p M) (hmn : M ≤ N) :
    Qa p (inn M ⊔ D) ∧ Aa ↥(inn M ⊔ D) =
      Aa D * (D.comap Ac).relIndex M := by
  have hc := (Gv hmn).trans (QdX d)
  exact ⟨Qfk (QjD hm.1) d.elem hc, by rw [QbH hc, relIndex_comap]⟩
lemma Qgs [Finite P] (K M:Subgroup P):0<K.relIndex M:=
 IE (fun h=>(AO (α:=M)).ne' (by
  have he:=Qs M K
  rw[h,mul_zero] at he
  exact he.symm))
lemma Qau [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hm : Qe p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Aa D ≤ Aa ↥(M ⊓ D.comap Ac) := by
  obtain ⟨hea, hcard⟩ := Qct d hm hmn
  apply Bl _ (Qgs (D.comap Ac) M)
  rw [Qs, ← hcard, hm.2, ← hE.2.2.2]
  exact Qb5 hp hE.2.1 hea
lemma Qcu [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hkj:K≤J) (hjn:J≤N):
  BZ p (K.relIndex J)+BZ p (J.relIndex N)=BZ p (K.relIndex N):=by
 rw[←FO hp.one_lt (BZ p (K.relIndex J)+_),Dr,
  Q0 hp hP,Q0 hp hP,DO _ _ _ hkj hjn]
lemma Qdz [Finite P] (hr : ∀ y ∈ R, y ^ p = 1) (x : P)
    (hc : ∀ y ∈ R, ⁅y,x⁆ ∈ Ae P) :
    Aa R ≤ Aa ↥(R ⊓ Am ({x} : Set P)) * QaN p P := by
  let f : R →* P :=
    { toFun := fun y => ⁅(y : P), x⁆
      map_one' := commutatorElement_one_left _
      map_mul' := by
        intro y z
        change ⁅(y : P) * z,x⁆ = ⁅(y : P),x⁆ * ⁅(z : P),x⁆
        rw [D8, Ah.mp (hc z z.property) y,
          Ax, Ah.mp (hc y y.property)] }
  have hk : f.ker.map R.subtype = R ⊓ Am ({x} : Set P) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, AA.mpr
        (AJ.mp (Au.mp hz))⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨⟨y, hy⟩, Au.mpr
        (AJ.mpr (AA.mp hy')), rfl⟩
  have hs (z : f.range) : (z : P) ∈ Ae P ∧ (z : P) ^ p = 1 := by
    obtain ⟨z, y, rfl⟩ := z
    refine ⟨hc y y.property, ?_⟩
    change f y ^ p = 1
    rw [← AE, show y ^ p = 1 from Ad (hr y y.property), AB]
  have hcard : Aa f.range ≤ QaN p P :=
    Ar (fun z : f.range =>
      (⟨z, hs z⟩ : {z : P // z ∈ Ae P ∧ z ^ p = 1}))
      (fun _ _ h => Ad
        (Aj (fun z : {z : P // z ∈ Ae P ∧ z ^ p = 1} => z.val) h))
  rw [← hk, Bs R.subtype_injective, ← f.ker.card_mul_index, CB]
  exact Bw _ hcard
lemma QfK [Finite P] (hp : p.Prime) (hP : IsPGroup p P) (b : Layers p N L K)
    (i : ℕ) {T : Subgroup P} (ht : T ≤ N) (hi : Nat.log p (T.relIndex N) ≤ i)
    (hr : R ≤ N) (hpw : ∀ y ∈ R, y ^ p = 1) (hc : ∀ y ∈ R, ∀ x ∈ N, ⁅y,x⁆ ∈ center P)
    (hf : R ≤ centralizer (T : Set P)) :
    Nat.card R ≤ Nat.card L * QaN p P ^ i := by
  have hs : 1 ≤ QaN p P := Nat.card_pos_iff.mpr
    ⟨⟨⟨1, one_mem _, one_pow _⟩⟩, inferInstance⟩
  induction i generalizing R T with
  | zero =>
    have he : T = N := by
      apply le_antisymm ht
      apply relIndex_eq_one.mp
      rw [← Q0 hp hP, Nat.eq_zero_of_le_zero hi, pow_zero]
    subst T
    rw [pow_zero, mul_one]
    exact card_le_of_le (fun _ hy => (b.soc _).mpr ⟨hr hy, hf hy, hpw _ hy⟩)
  | succ i ih =>
    by_cases hnt : N ≤ T
    · have hrl : R ≤ L := fun _ hy => (b.soc _).mpr
        ⟨hr hy, centralizer_le hnt (hf hy), hpw _ hy⟩
      exact (card_le_of_le hrl).trans (Nat.le_mul_of_pos_right _ (pow_pos hs _))
    obtain ⟨x, hx, hxT⟩ := Set.not_subset.mp (show ¬ (N : Set P) ⊆ T from hnt)
    let U := T ⊔ zpowers x
    have htu : T ≤ U := le_sup_left
    have hun : U ≤ N := sup_le ht (zpowers_le.mpr hx)
    have hu : 1 ≤ Nat.log p (T.relIndex U) := Nat.le_log_of_pow_le hp.one_lt (by
      rw [pow_one]
      exact QaB hp hP (fun h => hxT (h (mem_sup_right (mem_zpowers x)))))
    have hu' := Qcu hp hP htu hun
    let R' := R ⊓ centralizer ({x} : Set P)
    have hfix : R' ≤ centralizer (U : Set P) := by
      apply le_centralizer_iff.mpr
      exact sup_le (le_centralizer_iff.mp (inf_le_left.trans hf))
        (zpowers_le.mpr fun _ hy => mem_centralizer_singleton_iff.mp hy.2)
    have hrec := ih hun (by omega) (show R' ≤ N from inf_le_left.trans hr)
      (fun _ hy => hpw _ hy.1) (fun _ hy => hc _ hy.1) hfix
    rw [pow_succ, ← Nat.mul_assoc]
    exact (Qdz hpw x (fun _ hy => hc _ hy _ hx)).trans (Nat.mul_le_mul_right _ hrec)
lemma QcY [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (b : Layers p N L K) (hm : Qe p M) (hmn : M ≤ N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) :
    Aa ↥(M ⊓ D.comap Ac) ≤
      Aa L * QaN p P ^ (BZ p (K.relIndex N) - BZ p (K.relIndex M)) := by
  have := b.kn
  have ht := BE hmn b.knle
  have hi := Qcu hp hP (show K ≤ M ⊔ K from Bc) ht
  rw [CY] at hi
  refine QfK hp hP b _ ht (by omega) (Bz.trans hmn)
    (fun y hy => hm.1.2 y hy.1) (fun y hy n hn => d.central (Ac y) hy.2 n hn) ?_
  apply B4.mpr
  apply BE
  · exact fun x hx y hy => hm.1.1 y hy.1 x hx
  · intro k hk y hy
    exact An.mp (show y * k * y⁻¹ = k from d.fixK _ hy.2 k hk)
lemma Qgq [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : Qe p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    Aa L * QaN p P ^ (BZ p (K.relIndex N) - 1) ≤
      Aa (Qg N L K b.lk) := by
  obtain ⟨J, hkj, hjn, hi, hMJ⟩ := QdA hp b hmn hne
  let D := Qg N L J (b.lk.trans hkj)
  have d : Shifts p N L J D := Qn (QaA b) _ _
  have hr : M ⊓ D.comap Ac ≤ L := by
    intro x hx
    refine (b.soc x).mpr ⟨hmn hx.1, ?_, hm.1.2 x hx.1⟩
    have hc : N ≤ Am ({x} : Set P) := by
      rw [← hMJ]
      refine BE (fun _ hy => AA.mpr (hm.1.1 _ hy _ hx.1)) ?_
      intro z hz
      exact AA.mpr (An.mp
        (show x * z * x⁻¹ = z from d.fixK _ hx.2 z hz)).symm
    exact fun _ hz => AA.mp (hc hz)
  exact QbF hp hE.1 hn b hm hmn hkj hjn hi
    (A1 ((Qau hp hE hm hmn d).trans (BK hr))
      (Qcs hp hE.1 hn b hkj hjn hi))
structure Realizes (p:ℕ) (N L K M R:Subgroup P):Prop where
 le:R≤M
 fix:R≤Am (K:Set P)
 move: ∀y∈R, ∀g:P, ⁅y,g⁆ ∈L
 cent: ∀y∈R, ∀n∈N, ⁅y,n⁆ ∈Ae P
 large:M⊔K≠N→Aa L*QaN p P≤Aa R
lemma Qfi [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hn : N.Normal) (b : Layers p N L K) (hm : Qe p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) :
    K.relIndex M = p ∧ ∃ R, Realizes p N L K M R ∧
      Qe p (inn M ⊔ Qg N L K b.lk) := by
  have := b.kn
  let D := Qg N L K b.lk
  have d : Shifts p N L K D := Qn (QaA b) _ _
  have hd := Qgq hp hE hn b hm hmn hne
  let R := M ⊓ D.comap Ac
  let i := (D.comap Ac).relIndex M
  let m := BZ p (K.relIndex N)
  let t := BZ p (K.relIndex M)
  have hs := QdD hp hE
  obtain ⟨hea, hcard⟩ := Qct d hm hmn
  have hr : Aa R * i = Aa M := Qs _ _
  have hrD : Aa D ≤ Aa R := Qau hp hE hm hmn d
  have hupper : Aa R ≤ Aa L * QaN p P ^ (m - t) :=
    QcY hp hE.1 b hm hmn d
  have hlow : Aa L * QaN p P ^ (m - 1) ≤ Aa R := hd.trans hrD
  have he : m - 1 ≤ m - t := by
    exact (EZ hs).mp
      (A8 (hlow.trans hupper) AO)
  have ht : 1 ≤ t := Cd hp.one_lt (by
    rw [BO]; exact QaB hp hE.1 hne)
  have htm : t ≤ m := ES (Hw hmn (Qgs K N).ne')
  have ht1 : t = 1 := by omega
  have ht' : K.relIndex M = p := by
    have h : p ^ t = K.relIndex M := Q0 hp hE.1 K M
    rwa [ht1, BO, EW] at h
  have hrmax : Aa R ≤ Aa D := by
    rw [ht1] at hupper
    exact hupper.trans hd
  refine ⟨ht', R, ⟨Bz, ?_, ?_, ?_, ?_⟩, QdE hp hE hea hm ?_⟩
  · intro y hy k hk'
    exact (An.mp (show y * k * y⁻¹ = k from
      d.fixK (Ac y) hy.2 k hk')).symm
  · exact fun y hy g => d.move (Ac y) hy.2 g
  · exact fun y hy n hn' => d.central (Ac y) hy.2 n hn'
  · intro hne'
    have h2 : 2 ≤ m := by
      by_contra! h
      have he' : m = t := by omega
      apply hne'
      apply AH (BE hmn b.knle)
      rw [← Qq b.knle, ← Qq (show K ≤ M ⊔ K from Bc),
        CY]
      exact Bw _ (show K.relIndex N = K.relIndex M from
        (Q0 hp hE.1 K N).symm.trans ((Aj (p ^ ·) he').trans
          (Q0 hp hE.1 K M))).le
    exact (Bw _ (show QaN p P ≤ QaN p P ^ (m - 1) from
      (BO _).ge.trans (CQ hs.le (by omega)))).trans hlow
  · rw [hcard, ← hr]
    exact Bp _ hrmax
lemma Qhm [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hm:Qe p M) (hb:Qe p B) (hi:K.relIndex M=p)
  (r:Realizes p N L K B R) (hint:R⊓(M⊓K)≤L):Aa R≤Aa L*p:=by
 have hc:R≤Am (↑(M⊓K):Set P):=r.fix.trans (DQ CV)
 have hea:Qa p (R⊔(M⊓K)):=Qfk
  ⟨fun x hx y hy=>hb.1.1 x (r.le hx) y (r.le hy),fun x hx=>hb.1.2 x (r.le hx)⟩
  ⟨fun x hx y hy=>hm.1.1 x hx.1 y hy.1,fun x hx=>hm.1.2 x hx.1⟩ hc
 have h:=(Qb5 hp hP hea).trans hm.2.ge
 rw[QbH hc, ←Qs M K,hi] at h
 rw[←Qs R (M⊓K)]
 exact EX (BK hint) (A8 h AO)
lemma Qdk (h:M≤Am (B:Set P)) (ha:B≤Am (B:Set P)):
  ⁅M⊔B,M⊔B⁆ ≤ ⁅M,M⁆ :=by
 have hc:M⊔B≤Am (B:Set P):=BE h ha
 have fac: ∀x∈M⊔B, ∃m∈M, ∃b∈B,m*b=x:=by
  intro x hx
  rw[←HC,Fz M B
   (h.trans (DS _))] at hx
  exact hx
 apply DD.mpr
 intro x hx y hy
 obtain⟨m,hm,z,hz,rfl⟩:=fac x hx
 obtain⟨n,hn,w,hw,rfl⟩:=fac y hy
 rw[D8,AJ.mpr (hc hy _ hz),
  AD,AX,AK,commutatorElement_mul_right_eq_mul_conj,
  AJ.mpr (h hm _ hw).symm,AD,Ax]
 exact Fh hm hn
lemma Qdj [Finite P] (hm : Qe p M) (hn : N.Normal) (hle : M ≤ N) :
    Qcc p P ≤ BZ p (Aa ↥⁅N,N⁆) := by
  have h : CS (M : Set P) ≤ N := CZ hle
  have hq : Qcc p P ≤ Qp p M := Jb
    (s := {c | ∃ H : Subgroup P, Qe p H ∧ Qp p H = c}) ⟨M, hm, rfl⟩
  exact hq.trans (ES (BK (Dw h h)))
lemma QiZ [Finite P] (hm:Qe p M) (hn:M.Normal):Qcc p P=0:=by
 have h: ⁅M,M⁆ = ⊥ :=Fr.mpr
  (fun _ hx _ hy=>hm.1.1 _ hy _ hx)
 have hq:=Qdj hm hn Bk
 simpa[h] using hq
lemma QeS (hn:N.Characteristic):(inn N).Normal:=by
 constructor
 rintro _ ⟨x,hx,rfl⟩ a
 refine⟨a x,AM.mp hn a hx,?_⟩
 apply Ay
 intro y
 simp[Aq,As,Ag,AG]
lemma Qhp [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : N.Normal) (hne : N ≠ ⊥) :
    BZ p (Aa (inn N)) ≤ BZ p (Aa N) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk, hcard⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp
    (B5.mp (N.one_lt_card_iff_ne_bot.mpr hne))
  have hd : p ∣ Aa N := hcard.symm ▸ Cf _ hk.ne'
  obtain ⟨z, hz, hz1⟩ :=
    (hP.of_equiv CR).exists_fixed_point_of_prime_dvd_card_of_fixed_point
      N hd (show (1 : N) ∈ H6 (ConjAct P) N from fun g => Gs g)
  have hc : (z : P) ∈ Ae P := Ah.mpr fun g =>
    An.mp (show g * (z : P) * g⁻¹ = (z : P) from
      Aj Az (hz (CR g)))
  have hbig : 1 < Aa ↥(N ⊓ Ae P) := by
    apply (N ⊓ Ae P).one_lt_card_iff_ne_bot.mpr
    intro he
    have hz' : (z : P) ∈ N ⊓ Ae P := ⟨z.property, hc⟩
    exact hz1 (Ad (BR.mp (he ▸ hz')).symm)
  have hi : p ≤ Aa ↥(N ⊓ Ae P) := by
    obtain ⟨j, hj⟩ := (hP.to_subgroup (N ⊓ Ae P)).exists_card_eq
    rw [hj] at hbig ⊢
    have hpos : 1 ≤ j := FM.mpr fun h => by simp [h] at hbig
    exact (BO p).ge.trans (CQ hp.one_lt.le hpos)
  have hbound : p * Aa (inn N) ≤ Aa N := by
    have hcidx := Qs N (Ac : P →* MulAut P).ker
    rw [Fs, Qh] at hcidx
    exact (Bp _ hi).trans hcidx.le
  rw [hcard, FO hp.one_lt]
  refine (ES (b := p) (m := p ^ (k - 1)) ?_).trans
    (FO hp.one_lt _).le
  apply A8 _ hp.pos
  rw [← A6, IF hk, ← hcard]
  exact hbound
lemma QiF [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hn : N.Characteristic) (b : Layers p N L K)
    (hm : Qe p M) (hmn : M ≤ N) (hq : Qp p M = Qcc p P)
    (he : M ⊔ K = N) (hk : K < N)
    {D : Subgroup (MulAut P)} (d : Shifts p N L K D) (hd : D.Normal)
    (hmax : Qe p (inn M ⊔ D)) :
    Qcc p (MulAut P) ≤ Qcc p P - 1 := by
  have hcl : CS (M : Set P) = N := by
    have hle : CS (M : Set P) ≤ N := CZ hmn
    apply b.generate _ inferInstance ((Qfj hp hE.1 b hm hmn).trans ED)
    exact A1 (BE hle b.knle) (he.ge.trans (Dm ED _))
  have hne : ⁅N,N⁆ ≠ ⊥ := by
    intro hc
    have ha := Fr.mp hc
    apply hk.not_ge
    rw [← he]
    exact BE (fun x hx => b.lk ((b.soc x).mpr ⟨hmn hx, ha (hmn hx), hm.1.2 x hx⟩)) Bk
  have := QeS hn
  have hqA := Qdj hmax (show (inn N ⊔ D).Normal from inferInstance)
    (Dm (Gv hmn) _)
  have hder : ⁅inn N ⊔ D, inn N ⊔ D⁆ ≤ inn ⁅N,N⁆ := by
    unfold inn
    rw [Fl]
    exact Qdk (QdX d) (fun _ hx _ hy => d.elem.1 _ hy _ hx)
  rw [← hq, Qp, hcl]
  exact hqA.trans ((ES (BK hder)).trans
    (Qhp hp hE.1 inferInstance hne))
structure MinCover (p:ℕ) (N:Subgroup P):Prop where
 char:N.Characteristic
 min: ∀T:Subgroup P,T.Characteristic→T≤N→
  ∀B:Subgroup P,Qe p B→B≤T→Qp p B≤Qcc p P→N≤T
lemma Qh3 [Finite P] (hp:p.Prime):
  ∃N M:Subgroup P,MinCover p N∧Qe p M∧M≤N∧Qp p M=Qcc p P:=by
 let s:Set ℕ:={k| ∃H B:Subgroup P,Aa H=k∧H.Characteristic∧
  Qe p B∧B≤H∧Qp p B=Qcc p P}
 obtain⟨B,hb,hq⟩:=qInv_attained (P:=P) hp
 have hs:s.Nonempty:=⟨_, ⊤,B,rfl,inferInstance,hb,E3,hq⟩
 obtain⟨N,M,hn,hc,hm,hmn,hmq⟩:=Hr hs
 refine⟨N,M,⟨hc,?_⟩,hm,hmn,hmq⟩
 intro T ht htn X hx hxt hxq
 have hqX:Qcc p P≤Qp p X:=Jb
  (s:={c| ∃H:Subgroup P,Qe p H∧Qp p H=c}) ⟨X,hx,rfl⟩
 exact(AH htn (hn.le.trans (Jb
  (s:=s) ⟨T,X,rfl,ht,hx,hxt,A1 hxq hqX⟩))).ge
lemma Qa6 {s:Set P} (h: ∀a:MulAut P, ∀x∈s,a x∈s):
  (Ek s).Characteristic:=by
 apply AM.mpr
 intro a
 exact(Ed _).mpr (fun x hx=>DL (h a x hx))
lemma QiG (c:MinCover p N) (hm:Qe p M) (hmn:M≤N)
  (hq:Qp p M=Qcc p P) {H:Subgroup P}
  (h: ∀B:Subgroup P,Qe p B→B≤N→Qp p B=Qcc p P→B≤H):
  N≤H:=by
 let s:Set P:={x| ∃(a:MulAut P) (m:P),m∈M∧a m=x}
 have hc:(Ek s).Characteristic:=by
  apply Qa6
  rintro a _ ⟨f,m,hm',rfl⟩
  exact⟨a*f,m,hm',rfl⟩
 have hs:Ek s≤N:=by
  apply(Ed _).mpr
  rintro _ ⟨a,m,hm',rfl⟩
  exact AM.mp c.char a (hmn hm')
 have hms:M≤Ek s:=fun x hx=>DL
  (show x∈s from ⟨1,x,hx,rfl⟩)
 refine(c.min _ hc hs M hm hms hq.le).trans ((Ed _).mpr ?_)
 rintro _ ⟨a,m,hm',rfl⟩
 apply h (M.map a.toMonoidHom) _ _ _ (show a m∈M.map a.toMonoidHom from ⟨m,hm',rfl⟩)
 ·refine⟨⟨?_,?_⟩,by rw[Bs a.injective,hm.2]⟩
  ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   rw[←Ag, ←Ag,hm.1.1 x hx y hy]
  ·rintro _ ⟨x,hx,rfl⟩
   rw[←AE,hm.1.2 x hx,AB]
 ·exact(Gv hmn).trans (characteristic_iff_map_le.mp c.char a)
 ·unfold Qp at*
  rw[Jf, ←HQ _ _ a.surjective, ←Fl,
   Bs a.injective,hq]
lemma QfL [Finite P] (b:Layers p N L K) (r:Realizes p N L K M R)
  {y:P} (hy:y∈R) (hyp:y^p=1) (B:Subgroup P):
  Qp p (At y⊔(B⊓K))≤Qp p B:=by
 have:=b.kn
 have:=b.ln
 let A:=CS (↑(B⊓K):Set P)
 let E:=At y⊔L
 have he:E.Normal:=by
  constructor
  intro z hz g
  have hc:E≤E.comap (Ac g).toMonoidHom:=by
   apply BE
   ·apply Ba.mpr
    change Ac g y∈E
    rw[D4, ←F9 y g]
    exact E.mul_mem (Do (L.inv_mem (r.move y hy g))) (Co (AU y))
   ·exact fun x hx=>Do (b.ln.conj_mem x hx g)
  exact hc hz
 have hAk:A≤K:=CZ (show B⊓K≤K from CV)
 have hEc:E≤Am (K:Set P):=BE (Ba.mpr (r.fix hy))
  (fun z hz=>DQ b.knle ((b.soc z).mp hz).2.1)
 have helem:Qa p E:=Qb9
  ⟨fun _ hx _ hz=>((b.soc _).mp hz).2.1 _ (b.knle (b.lk hx)),
   fun _ hx=>((b.soc _).mp hx).2.2⟩ hyp (DQ b.lk (r.fix hy))
 have hcl:CS (↑(At y⊔(B⊓K)):Set P)≤A⊔E:=
  CZ (show At y⊔(B⊓K)≤A⊔E from
   BE (BQ.trans Bc) (ED.trans BQ))
 have hder:=Qdk (B4.mp (hEc.trans (DQ hAk)))
  (fun _ hx _ hz=>helem.1 _ hz _ hx)
 have hAB:A≤CS (B:Set P):=
  normalClosure_mono (show B⊓K≤B from Bz)
 exact ES (BK ((Dw hcl hcl).trans
  (hder.trans (Dw hAB hAB))))
lemma Qb6 [Finite P] (hp:p.Prime) (hE:Qam p P)
  (c:MinCover p N) (b:Layers p N L K) (hk:K<N) (hkc:K.Characteristic)
  (hm:Qe p M) (hmn:M≤N) (hq:Qp p M=Qcc p P)
  (r:Realizes p N L K M R):R⊓K≤L:=by
 have:=c.char
 intro y hy
 have hyp:=hm.1.2 y (r.le hy.1)
 refine(b.soc y).mpr ⟨hmn (r.le hy.1),?_,hyp⟩
 suffices h:N≤Am ({y}:Set P) from
  fun x hx=>AA.mp (h hx)
 apply QiG c hm hmn hq
 intro B hb hbn hbq
 have hbk: ¬B≤K:=fun h=>hk.not_ge (c.min _ hkc hk.le B hb h hbq.le)
 have hi:=(Qfi hp hE inferInstance b hb hbn hbk).1
 by_cases hyb:y∈B
 ·exact fun x hx=>AA.mpr (hb.1.1 x hx y hyb)
 have hc:y∈Am (↑(B⊓K):Set P):=DQ CV (r.fix hy.1)
 have ha:=Qb9 (M:=B⊓K)
  (p:=p) ⟨fun _ hx _ hz=>hb.1.1 _ hx.1 _ hz.1,fun _ hx=>hb.1.2 _ hx.1⟩ hyp hc
 have hmax:Qe p (At y⊔(B⊓K)):=by
  refine⟨ha,A1 (Qb5 hp hE.1 ha) ?_⟩
  rw[QbH (Ba.mpr hc), ←hb.2, ←Qs B K,hi]
  exact Bw _ (QaB hp hE.1 (fun h=>hyb (h (AU y)).1))
 exact(hk.not_ge (c.min _ hkc hk.le _ hmax (BE (Ba.mpr hy.2) CV)
  ((QfL b r hy.1 hyp B).trans hbq.le))).elim
lemma Qhq [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (c : MinCover p N) (b : Layers p N L K) (hkc : K.Characteristic)
    (hm : Qe p M) (hmn : M ≤ N) (hq : Qp p M = Qcc p P)
    (hi : K.relIndex M = p) (r : Realizes p N L K M R) (hr : ¬ R ≤ K) :
    Qa p (inn N) := by
  have := c.char
  let s : Set P := {x | x ∈ N ∧ x ^ p = 1 ∧ ∀ z ∈ N, ⁅x,z⁆ ∈ Ae P}
  have hc : (Ek s).Characteristic := by
    apply Qa6
    rintro a x ⟨hx, hx', hxc⟩
    refine ⟨AM.mp c.char a hx, by rw [← AE, hx', AB], ?_⟩
    intro z hz
    have hz' : a.symm z ∈ N := AM.mp c.char a.symm hz
    have he : a ⁅x,a.symm z⁆ ∈ Ae P :=
      AM.mp (show (Ae P).Characteristic from inferInstance) a
        (hxc _ hz')
    rwa [CA, G3] at he
  have hL : L ≤ Ek s := by
    intro x hx
    obtain ⟨hxN, hxC, hxp⟩ := (b.soc x).mp hx
    refine DL (show x ∈ s from ⟨hxN, hxp, ?_⟩)
    intro z hz
    rw [AJ.mpr (hxC z hz).symm]
    exact El _
  have hR : R ≤ Ek s := fun x hx => DL (show x ∈ s from
    ⟨hmn (r.le hx), hm.1.2 x (r.le hx), r.cent x hx⟩)
  have hjoin : R ⊔ K = M ⊔ K := by
    apply AH (Dm r.le _)
    rw [← Qq (show K ≤ M ⊔ K from Bc),
      ← Qq (show K ≤ R ⊔ K from Bc), CY, CY, hi]
    exact Bw _ (QaB hp hP hr)
  have hcl : Ek s = N := by
    apply b.generate _ inferInstance hL
    have hle : Ek s ⊔ K ≤ N := BE ((Ed _).mpr fun _ hx => hx.1) b.knle
    apply A1 hle
    apply c.min _ inferInstance hle M hm _ hq.le
    exact (show M ≤ M ⊔ K from BQ).trans
      (hjoin.ge.trans (Dm hR _))
  have hcent : inn (Ek s) ≤ Am (inn N : Set (MulAut P)) := by
    rw [inn, HW]
    apply (Ed _).mpr
    rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
    apply Eq.symm
    apply AJ.mp
    rw [← CA]
    exact Au.mp (Qh.ge (hx.2.2 z hz))
  rw [hcl] at hcent
  have hcomm : ∀ a ∈ inn N, ∀ f ∈ inn N, a * f = f * a :=
    fun _ ha _ hf => hcent hf _ ha
  refine ⟨hcomm, ?_⟩
  have hmap : inn N = Ek ((Ac : P →* MulAut P) '' s) := by
    rw [← HW, hcl]
  intro a ha
  rw [hmap] at ha
  induction ha using Fb with
  | mem a ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    rw [← AE, hx.2.1, AB]
  | one => exact EA _
  | mul x y hx hy ix iy =>
    rw [(show Commute x y from hcomm _ (hmap.ge hx) _ (hmap.ge hy)).mul_pow, ix, iy, AK]
  | inv x _ ix => rw [Gt, ix, DJ]
lemma Qho [Finite P] (hp : p.Prime) (hE : Qam p P)
    (b : Layers p N L K) (hm : Qe p M) (hmn : M ≤ N)
    (hne : ¬ M ≤ K) (hs : QaN p P ≤ p) : Aa M ≤ Aa (inn N) := by
  have hstrict : ¬ inn N ≤ inn M := by
    intro h
    apply hne
    intro x hx
    refine b.lk ((b.soc x).mpr ⟨hmn hx, ?_, hm.1.2 x hx⟩)
    intro n hn
    obtain ⟨m, hm', he⟩ := h (show Ac n ∈ inn N from ⟨n, hn, rfl⟩)
    apply An.mp
    change Ac n x = x
    rw [← he, As]
    exact An.mpr (hm.1.1 m hm' x hx)
  have hsize : Aa ↥(M ⊓ Ae P) ≤ QaN p P := by
    let f : ↥(M ⊓ Ae P) → {z : P // z ∈ Ae P ∧ z ^ p = 1} :=
      fun z => ⟨z, z.property.2, hm.1.2 z z.property.1⟩
    exact Ar f (fun _ _ h => Ad
      (Aj (fun z : {z : P // z ∈ Ae P ∧ z ^ p = 1} => z.val) h))
  have he := Qs M (Ac : P →* MulAut P).ker
  rw [Fs, Qh] at he
  rw [← he, ← Qq (show inn M ≤ inn N from Gv hmn), Di]
  exact Bw _ (hsize.trans (hs.trans (QaB hp hE.2.1 hstrict)))
lemma Qhl [Finite P] (hp:p.Prime) (hE:Qam p P)
  (c:MinCover p N) (b:Layers p N L K) (hk:K<N) (hkc:K.Characteristic)
  (hm:Qe p M) (hmn:M≤N) (hq:Qp p M=Qcc p P)
  (hne: ¬M≤K) (hi:K.relIndex M=p) (r:Realizes p N L K M R)
  (hmk:M⊔K≠N):Qcc p (MulAut P)=0:=by
 have hint:=Qb6 hp hE c b hk hkc hm hmn hq r
 have hupper:=Qhm hp hE.1 hm hm hi r
  (fun _ hx=>hint ⟨hx.1,hx.2.2⟩)
 have hs:=A8 ((r.large hmk).trans hupper) AO
 have hr: ¬R≤K:=by
  intro h
  have hrl:R≤L:=fun _ hx=>hint ⟨hx,h hx⟩
  exact(QdD hp hE).not_ge (A8
   ((r.large hmk).trans ((BK hrl).trans (J7 _).ge)) AO)
 exact QiZ (QdE hp hE (Qhq hp hE.1 c b hkc hm hmn hq hi r hr)
  hm (Qho hp hE b hm hmn hne hs)) (QeS c.char)
end BG
open BG
variable {p:ℕ} {P:Type} [Group P]
theorem Qjq [Finite P] (hp:p.Prime) (hE:Qam p P) (hS:Qo p P):
  Qcc p (MulAut P)≤Qcc p P-1:=by
 obtain⟨N,M,c,hm,hmn,hq⟩:=Qh3 (P:=P) hp
 have:=c.char
 obtain⟨L,K,b,hc⟩:=QaU hp hE.1 (show N.Normal from inferInstance)
 have hk:=hc c.char
 by_cases he:L=N
 ·have hmN:=A1 hmn (he.ge.trans (Qfj hp hE.1 b hm hmn))
  have hmc:M.Characteristic:=hmN.symm▸c.char
  obtain⟨J,hj,hjm,hi,hs⟩:=Qat hp hE hS hm hmc
  have ha:Qa p J:=⟨fun x hx y hy=>hm.1.1 x (hjm hx) y (hjm hy),
   fun x hx=>hm.1.2 x (hjm hx)⟩
  have hsize:=QaT hp hE.1 ⟨hm,inferInstance⟩ inferInstance hjm hi hs
  have hd:=QbE hmc hj hj Bk
  rw[QiZ (QdE hp hE (Qn ha Bk M).elem hm hsize) hd]
  exact Gz _
 have hlt:K<N:=⟨b.knle,fun h=>he (b.generate L b.ln Bk
  (A1 (BE (b.lk.trans b.knle) b.knle) (h.trans Bc)))⟩
 have hne: ¬M≤K:=fun h=>hlt.not_ge (c.min _ hk hlt.le M hm h hq.le)
 obtain⟨hi,R,r,hmax⟩:=Qfi hp hE inferInstance b hm hmn hne
 by_cases hmk:M⊔K=N
 ·exact QiF hp hE c.char b hm hmn hq hmk hlt
   (Qn (QaA b) b.lk N)
   (QbE c.char (QeQ b c.char) hk b.lk) hmax
 ·rw[Qhl hp hE c b hlt hk hm hmn hq hne hi r hmk]
  exact Gz _
end Proved_q_mono
section Proved_rank_mono
namespace RankLift
variable {p:ℕ} {P Q:Type} [Group P] [Group Q]
lemma Qbk [Finite P] (hp:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa P),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd hp.one_lt (hk▸H.card_le_card_group)
lemma QZ [Finite P] (hp:p.Prime): ∃M:Subgroup P,Qe p M:=by
 have hs:{k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}.Nonempty:=
  ⟨0, ⊥,by simp[Qa],by simp⟩
 exact Fx hs (Qbk hp)
lemma Qay [Finite P] (hp:p.Prime) {M:Subgroup P} (hM:Qa p M):
  Aa M≤p^Qu p P:=by
 have:Fact p.Prime:=⟨hp⟩
 have hm:IsPGroup p M:=fun x=>⟨1,by
  rw[BO]
  exact Ad (by simpa using hM.2 x x.property)⟩
 obtain⟨k,hk⟩:=hm.exists_card_eq
 rw[hk]
 exact CQ hp.one_lt.le
  (Gy (Qbk (P:=P) hp) ⟨M,hM,hk⟩)
lemma Qe7 (f:P→*Q) {M:Subgroup P} (h:Qa p M):
  Qa p (M.map f):=by
 constructor
 ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw[←Ag, ←Ag,h.1 x hx y hy]
 ·rintro _ ⟨x,hx,rfl⟩
  rw[←AE,h.2 x hx,AB]
variable {M N K L:Subgroup P}
def QdR (M K L:Subgroup P):Subgroup (MulAut P) where
 carrier:={a|(∀x∈K,a x=x)∧(∀x,a x*x⁻¹∈L)∧
  ∀m∈M,Commute (Ac m) a}
 one_mem':=by simp
 mul_mem':=by
  intro a b ha hb
  refine⟨fun x hx=>by rw[Aq,hb.1 x hx,ha.1 x hx],fun x=>?_,
   fun m hm=>(ha.2.2 m hm).mul_right (hb.2.2 m hm)⟩
  simpa[Ak] using L.mul_mem (ha.2.1 (b x)) (hb.2.1 x)
 inv_mem':=by
  intro a ha
  refine⟨fun x hx=>?_,fun x=>?_,fun m hm=>(ha.2.2 m hm).inv_right⟩
  ·rw[←ha.1 x hx,Ei,ha.1 x hx]
  ·simpa using L.inv_mem (ha.2.1 (a⁻¹ x))
lemma Qga (hM:Qa p M) (hlm:L≤M) (hlk:L≤K):
  Qa p (QdR M K L):=by
 have act (a:MulAut P) (ha:a∈QdR M K L) (x y:P) (hy:y*x⁻¹∈L):
   a y=(y*x⁻¹) *a x:=by
  rw[←ha.1 _ (hlk hy),map_mul,map_inv,mul_assoc,inv_mul_cancel,mul_one]
 constructor
 ·intro a ha b hb
  apply MulEquiv.ext
  intro x
  rw[MulAut.mul_apply,MulAut.mul_apply,act a ha x (b x) (hb.2.1 x),
   act b hb x (a x) (ha.2.1 x)]
  have h:=hM.1 _ (hlm (hb.2.1 x)) _ (hlm (ha.2.1 x))
  simpa[mul_assoc] using congrArg (fun z=>z*x) h
 ·intro a ha
  apply MulEquiv.ext
  intro x
  have iter (n:ℕ):(a^n) x=(a x*x⁻¹)^n*x:=by
   induction n with
   |zero=>simp
   |succ n ih=>
    rw[pow_succ',MulAut.mul_apply,ih,map_mul,map_pow,ha.1 _ (hlk (ha.2.1 x)),
     pow_succ,mul_assoc,inv_mul_cancel_right]
  rw[iter,hM.2 _ (hlm (ha.2.1 x)),one_mul,MulAut.one_apply]
def Q9 (A:Subgroup (MulAut P)):Prop:=
 ∀(B:Type) [CommGroup B] (f:P→*B),frattini P≤f.ker→
  ∀a∈A, ∀x,f (a x)=f x
lemma QcM {G:Type} [Group G] {N:Subgroup Q} (f:M×N→*G) (hM:Qa p M)
  (hN:Qa p N):Qa p f.range:=by
 constructor
 ·rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  rw[←Ag, ←Ag]
  exact Aj f (Bq (Ad (hM.1 _ x.1.property _ y.1.property))
   (Ad (hN.1 _ x.2.property _ y.2.property)))
 ·rintro _ ⟨x,rfl⟩
  rw[←AE,show x^p=1 from Bq
   (Ad (by simpa using hM.2 _ x.1.property))
   (Ad (by simpa using hN.2 _ x.2.property)),AB]
lemma Qe6 [Finite P] (hM : Qe p M) (hlm : L ≤ M) (hlk : L ≤ K)
    (hφ : Qo p P → L ≤ frattini P)
    (count : Aa ↥(M ⊓ Am (K : Set P)) ≤ Aa (QdR M K L)) :
    ∃ A : Subgroup (MulAut P), Qa p A ∧ p ^ Qu p P ≤ Aa A ∧
      (Qo p P → Q9 A) := by
  let D := QdR M K L
  let f := Ac.comp M.subtype
  let F : M × D →* MulAut P :=
    f.noncommCoprod D.subtype (fun m a => a.property.2.2 m m.property)
  have eq (u : F.ker) : Ac (u.val.1 : P) * u.val.2.val = 1 :=
    Au.mp u.property
  have mem (u : F.ker) : (u.val.1 : P) ∈ M ⊓ Am (K : Set P) := by
    refine ⟨u.val.1.property, AC.mpr fun x hx => ?_⟩
    have h := Aw (eq u) x
    rw [Aq, u.val.2.property.1 x hx, As, AY] at h
    exact (An.mp h).symm
  have hk : Aa F.ker ≤ Aa ↥(M ⊓ Am (K : Set P)) := by
    apply Ar (fun u : F.ker =>
      (⟨u.val.1, mem u⟩ : ↥(M ⊓ Am (K : Set P))))
    intro u v huv
    have h : (u.val.1 : P) = (v.val.1 : P) :=
      Aj (fun z : ↥(M ⊓ Am (K : Set P)) => z.val) huv
    refine Ad (Bq (Ad h) (Ad ?_))
    exact Bx (show Ac (v.val.1 : P) * u.val.2.val =
      Ac (v.val.1 : P) * v.val.2.val by rw [eq v, ← h, eq u])
  refine ⟨F.range, QcM F hM.1 (Qga hM.1 hlm hlk), ?_, ?_⟩
  · apply Bl _ (AO (α := D))
    rw [← hM.2, ← Bh, ← F.ker.index_mul_card, CB]
    exact Bw _ (hk.trans count)
  · intro hs B _ χ hχ a ha x
    obtain ⟨⟨m, b⟩, rfl⟩ := ha
    have hb := Au.mp (hχ (hφ hs (b.property.2.1 x)))
    rw [Ag, AG, Cw] at hb
    change χ ((m : P) * b.val x * (m : P)⁻¹) = χ x
    rw [Ag, Ag, AG, hb, BU (χ m.val), Ak, AX, AD]
lemma QdS [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (A:Subgroup P) [A.Normal] (hn:A≠ ⊥):A⊓Ae P≠ ⊥ :=by
 have:Fact p.Prime:=⟨hp⟩
 have ha:Nontrivial A:=(Dp _).mpr hn
 obtain⟨k,hk,e⟩:=(hP.to_subgroup A).nontrivial_iff_card.mp ha
 obtain⟨x,hx,hnx⟩:=(hP.of_equiv CR).exists_fixed_point_of_prime_dvd_card_of_fixed_point
  A (by rw[e];exact Cf p hk.ne') (a:=1) (fun _=>Gs _)
 have hxc:(x:P)∈Ae P:=by
  refine Ah.mpr fun g=>?_
  have e':g* (x:P) *g⁻¹=(x:P):=Aj Az (hx (CR g))
  exact An.mp e'
 intro h
 have hx':(x:P)∈A⊓Ae P:=⟨x.property,hxc⟩
 rw[h,BR] at hx'
 exact hnx (Ad hx'.symm)
lemma QaE [Finite P] [K.Normal] (hkn:K≤N):
  Aa N=Aa (N.map (Af K)) *Aa K:=by
 let q:=Af K
 have hi:(N.map q).index=N.index:=
  N.index_map_eq (Al K) (by rwa[BM])
 apply Cq (show 0<N.index by rw[N.index_eq_card];exact AO)
 change N.index*Aa N=N.index* (Aa (N.map q) *Aa K)
 rw[B0, ←Ak, ←hi,B0, ←K.index_eq_card,B0]
lemma QH [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  [N.Normal] [L.Normal] (hlt:L<N):
  ∃K:Subgroup P,L≤K∧K<N∧K.Normal∧Aa N=p*Aa K:=by
 have:Fact p.Prime:=⟨hp⟩
 let s:={J:Subgroup P|L≤J∧J<N∧J.Normal}
 obtain⟨K,⟨hlk,hkn,kn⟩,hmax⟩:=s.toFinite.exists_maximal ⟨L,Bk,hlt,inferInstance⟩
 let q:=Af K
 have hq:Av q:=Al K
 have hker:q.ker=K:=BM _
 let A:=N.map q
 have an:A.Normal:=Gl inferInstance q hq
 have ha:A≠ ⊥ :=by
  rw[Ne,show A=N.map q from rfl,Dt,hker]
  exact hkn.not_ge
 have hQ:=hP.to_quotient K
 let C:=A⊓Ae (P⧸K)
 have hnt:Nontrivial C:=(Dp _).mpr (QdS hp hQ A ha)
 obtain⟨n,hn,hc⟩:=(hQ.to_subgroup C).nontrivial_iff_card.mp hnt
 obtain⟨z,hz⟩:=AV (G:=C) p
  (by rw[hc];exact Cf p hn.ne')
 let Z:=(At z).map C.subtype
 have hzp:Aa Z=p:=by
  rw[show Z=(At z).map C.subtype from rfl,Bs C.subtype_injective,
   AZ,hz]
 have hzc:Z≤C:=by
  rintro _ ⟨y,_,rfl⟩
  exact y.property
 have zn:Z.Normal:=by
  refine⟨fun x hx g=>?_⟩
  rw[Ah.mp (hzc hx).2,Ax]
  exact hx
 let J:=Z.comap q
 have hkj:K≤J:=hker▸Z.ker_le_comap q
 have hjn:J≤N:=(Ih (hzc.trans Bz)).trans
  (comap_map_eq_self (show q.ker≤N by rw[hker];exact hkn.le)).le
 have hj:J=N:=by
  by_contra h
  have hjk:J≤K:=hmax (show J∈s from ⟨hlk.trans hkj,B1 hjn h,
   inferInstance⟩) hkj
  have he:Z= ⊥ :=(EL hq Z).symm.trans
   ((Dt J).mpr (by rw[hker];exact hjk))
  rw[he,JW] at hzp
  exact hp.one_lt.ne hzp
 refine⟨K,hlk,hkn,kn,?_⟩
 rw[QaE hkn.le, ←hj,show J=Z.comap q from rfl,
  show Af K=q from rfl,EL hq,hzp]
lemma Qb2 [Finite P] (hp:p.Prime) (hmn:M≤N) (hkn:K≤N)
  (hc:Aa N=p*Aa K) (hne: ¬M≤K):M⊔K=N:=by
 have hle:=BE hmn hkn
 obtain⟨b,hb⟩:=D5 (show K≤M⊔K from Bc)
 obtain⟨d,hd⟩:=D5 hle
 have hbd:p=b*d:=by
  apply Cq (AO (α:=K))
  rw[←Ak, ←hb, ←hd,hc,Di]
 rcases(DC hp).mp (show b∣p from ⟨d,hbd⟩) with h|h
 ·have heq:K=M⊔K:=AH Bc (by rw[hb,h,AD])
  exact(hne (heq.symm▸BQ)).elim
 ·exact AH hle (by rw[hb,h,hc,Di])
lemma Qa3 (hM:Qa p M) (h:M⊔K=N):
  M⊓Am (K:Set P)≤M⊓Am (N:Set P):=by
 refine Hq Bz (B4.mpr ?_)
 rw[←h,sup_le_iff]
 refine⟨B4.mpr ?_,B4.mpr CV⟩
 exact fun x hx=>AC.mpr fun y hy=>hM.1 y hy x hx.1
lemma QaF [Finite P] (hp:p.Prime) (hM:Qe p M) [N.Normal]
  (hmn:M≤N):(M⊓Am (N:Set P)).Normal:=by
 let T:=M⊓Am (N:Set P)
 let Z:=CS (T:Set P)
 have hzn:Z≤N:=CZ (show T≤N from Bz.trans hmn)
 have hzc:Z≤Am (N:Set P):=
  CZ (show T≤Am (N:Set P) from CV)
 have he:Qa p Z:=by
  have comm (x:P) (hx:x∈Z) (y:P) (hy:y∈Z):Commute x y:=
   AC.mp (hzc hy) x (hzn hx)
  refine⟨comm,?_⟩
  intro x hx
  induction hx using Fb with
  |mem x hx=>
   obtain⟨a,ha,hax⟩:=Gm.mp hx
   exact Je.mp (hM.1.2 a ha.1▸hax.pow p)
  |one=>exact EA _
  |mul x y hx hy ix iy=>rw[(comm x hx y hy).mul_pow,ix,iy,AK]
  |inv x _ ix=>rw[Gt,ix,DJ]
 have comm: ∀m z,Commute (M.subtype m) (Z.subtype z):=
  fun m z=>AC.mp (hzc z.property) m (hmn m.property)
 have hsup:=QcM (M.subtype.noncommCoprod Z.subtype comm) hM.1 he
 rw[D6,Er,Er] at hsup
 have hem:M=M⊔Z:=AH BQ
  (hM.2.symm▸Qay hp hsup)
 have hz:T=Z:=A1 ED
  (Hq (show Z≤M by exact hem.symm▸Bc) hzc)
 change T.Normal
 rw[hz]
 infer_instance
structure Layer (p e:ℕ) (M N K L:Subgroup P):Prop where
 mN:M≤N
 kN:K≤N
 lK:L≤K
 lM:L≤M
 nNorm:N.Normal
 kNorm:K.Normal
 lNorm:L.Normal
 central:L≤Am (N:Set P)
 index:Aa N=p*Aa K
 extra:e=0∨(e=1∧N=M∧K=L∧M⊓Ae P≤L)
def Qjy (p e : ℕ) (M N K L : Subgroup P) : Prop :=
  Layer p e M N K L ∧ (Qo p P → L ≤ frattini P) ∧
    Aa ↥(M ⊓ Am (K : Set P)) ≤ Aa L * p ^ e
lemma Qfx [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) (hM : Qe p M) :
    ∃ (N K L : Subgroup P) (e : ℕ), Qjy p e M N K L := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : M < ⊤ := G1.mpr fun h => hn
    ⟨⟨fun x y => hM.1.1 x (h.symm ▸ By _) y (h.symm ▸ By _)⟩⟩
  have hz : (M ⊓ Ae P).Normal := by
    simpa only [coe_top, Jq] using
      QaF hp hM (N := ⊤) E3
  have hs : Qo p P → M ⊓ Ae P ≤ frattini P :=
    fun h x hx => h x hx.2 (hM.1.2 x hx.1)
  by_cases hc : M ≤ Ae P
  · have : M.Normal := Ja.mpr hc ▸ hz
    obtain ⟨K, hmk, hk, hkN, hindex⟩ := QH hp hP ht
    refine ⟨⊤, K, M, 0, ⟨E3, hk.le, hmk, Bk, inferInstance, hkN, inferInstance,
      hc.trans (DP _), hindex, IG rfl⟩, ?_, ?_⟩
    · exact fun h x hx => hs h ⟨hx, hc hx⟩
    · rw [Cc, AD]
      exact BK Bz
  by_cases hφ : Qo p P → M ≤ frattini P
  · let N := CS (M : Set P)
    have hmn : M ≤ N := ED
    by_cases he : M = N
    · have : M.Normal := he.symm ▸ (inferInstance : N.Normal)
      have hlt : M ⊓ Ae P < M :=
        B1 Bz (fun h => hc (Ja.mp h))
      obtain ⟨K, hsk, hk, hkN, hindex⟩ := QH hp hP hlt
      refine ⟨M, K, K, 1, ⟨Bk, hk.le, Bk, hk.le, inferInstance, hkN, hkN,
        ?_, hindex, JU ⟨rfl, rfl, rfl, hsk⟩⟩, fun h => hk.le.trans (hφ h), ?_⟩
      · exact fun x hx => AC.mpr fun y hy => hM.1.1 y hy x (hk.le hx)
      · rw [BO, Di, ← hindex]
        exact BK Bz
    · let T := M ⊓ Am (N : Set P)
      have : T.Normal := QaF hp hM hmn
      obtain ⟨K, htk, hk, hkN, hindex⟩ :=
        QH hp hP (show T < N from H8 Bz (B1 hmn he))
      have hmk : ¬ M ≤ K := fun h => hk.not_ge (CZ h)
      refine ⟨N, K, T, 0, ⟨hmn, hk.le, htk, Bz, inferInstance, hkN,
        inferInstance, CV, hindex, IG rfl⟩, fun h => Bz.trans (hφ h), ?_⟩
      rw [Cc, AD]
      exact BK (Qa3 hM.1 (Qb2 hp hmn hk.le hindex hmk))
  · obtain ⟨hS, hm⟩ := KC.mp hφ
    obtain ⟨x, hx, hxφ⟩ := FA.mp (show ¬ (M : Set P) ⊆ frattini P from hm)
    have hex : ∃ K : Subgroup P, IsCoatom K ∧ x ∉ K := by
      by_contra h
      apply hxφ
      refine Fn.mpr fun K => Fn.mpr fun hK => ?_
      by_contra hxK
      exact h ⟨K, hK, hxK⟩
    obtain ⟨K, hk, hxk⟩ := hex
    have : K.Normal := ((Group.isNilpotent_of_finite_tfae (G := P)).out 0 2 rfl rfl).mp
      hP.isNilpotent K hk
    obtain ⟨J, hkj, hj, _, hindex⟩ := QH hp hP (G1.mpr hk.1)
    have h : K = J := hkj.eq_or_lt.resolve_right fun h => hj.ne (hk.2 J h)
    subst J
    have hgen : M ⊔ K = ⊤ := hk.2 _ ⟨Bc, fun h => hxk (h (Co hx))⟩
    refine ⟨⊤, K, M ⊓ Ae P, 0, ⟨E3, E3, (hs hS).trans (Ch hk),
      Bz, inferInstance, inferInstance, hz, CV.trans (DP _),
      hindex, IG rfl⟩, hs, ?_⟩
    rw [Cc, AD]
    apply BK
    simpa only [coe_top, Jq] using Qa3 hM.1 hgen
variable {W V:Type} [Group W] [Group V] {e:ℕ}
def QaP (ρ:W→*MulAut V) (β:W→W→ZMod p):Prop:=
 ∃(c:W→V) (a:W→W→V),
  (∀x y,c (x*y)=c x*ρ x (c y))∧
  (¬ ∃u:V, ∀x,c x*u=ρ x u)∧
  ∀x y z,a (x*y) z*a x y=ρ x (a y z) *a x (y*z) *c x^(β y z).val
def QF (ρ:W→*MulAut V) (β:W→W→ZMod p):=
 {z:V×(W→V) // (∀x,ρ x z.1=z.1)∧z.2 1=1∧
  ∀x y,z.2 x*ρ x (z.2 y)=z.1^(β x y).val*z.2 (x*y)}
structure Coordinates (M K:Subgroup P) (q:P→*W) (ρ:W→*MulAut L)
  (β:W→W→ZMod p) (coord:P→ZMod p):Prop where
 onto:Av q
 trivial:M≤q.ker
 zero: ∀x∈K,q x=1∧coord x=0
 unit: ∃x,q x=1∧coord x=1
 action: ∀x (l:L),(ρ (q x) l:P)=x*l*x⁻¹
 factor: ∀x y,coord (x*y)=coord x+coord y+β (q x) (q y)
lemma Qgb [Finite P] [N.Normal] [K.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hkn : K ≤ N) (hi : Aa N = p * Aa K) :
    ∃ f : N →* Multiplicative (ZMod p), Av f ∧
      (∀ x : N, f x = 1 ↔ x.val ∈ K) ∧ ∀ g : P, ∀ x : N, f (AN g x) = f x := by
  have : Fact p.Prime := ⟨hp⟩
  let q := Af K
  let A := N.map q
  have ha : Aa A = p := B2 (AO (α := K))
    ((QaE hkn).symm.trans hi)
  have an : A.Normal := Gl inferInstance q (Al K)
  have hc := QdS hp (hP.to_quotient K) A (A.one_lt_card_iff_ne_bot.mp (ha.symm ▸ hp.one_lt))
  have hle : A ≤ Ae (P ⧸ K) := by
    have hd : Aa ↥(A ⊓ Ae (P ⧸ K)) ∣ p := ha ▸ D5 Bz
    have he := ((DC hp).mp hd).resolve_left
      ((GI _).mpr hc).ne'
    exact Ja.mp (AH Bz (by rw [ha, he]))
  let E := mulEquivOfPrimeCardEq (G := A) (G' := Multiplicative (ZMod p)) ha
    (by rw [Dn, GE, JH])
  let f := (q.comp N.subtype).codRestrict A (fun x => ⟨x, x.property, rfl⟩)
  refine ⟨E.toMonoidHom.comp f, E.surjective.comp ?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · intro x
    change E (f x) = 1 ↔ _
    rw [← AB E, E.injective.eq_iff, HA]
    exact Ai _
  · intro g x
    apply Aj E
    apply Ad
    change q (g * x.val * g⁻¹) = q x.val
    have hx : q x.val ∈ A := ⟨x, x.property, rfl⟩
    rw [Ag, Ag, AG, Ah.mp (hle hx), Ax]
lemma QcL [Fact p.Prime] [M.Normal] [L.Normal] (hM:Qa p M)
  (hlm:L≤M) (hz:M⊓center P≤L)
  {q:P→*W} (hq:q.ker=M) {ρ:W→*MulAut L}
  {β:W→W→ZMod p} {coord:P→ZMod p} (hc:Coordinates M L q ρ β coord)
  (hβ:BG.Qd β) (hzero: ∀m∈M,coord m=0→m∈L)
  (t:W→P) (ht: ∀x,q (t x)=x) (ht0: ∀x,coord (t x)=0):
  QaP ρ β:=by
 let:CommGroup M:={(inferInstance:Group M) with
  mul_comm:=fun x y=>Subtype.ext (hM.1 _ x.property _ y.property)}
 let i:L→*M:=Subgroup.inclusion hlm
 have hi:Function.Injective i:=fun _ _ h=>Subtype.ext (congrArg (fun x:M=>x.val) h)
 have mem (x:P):q x=1↔x∈M:=by rw[←MonoidHom.mem_ker,hq]
 have qm (m:M):=(mem m).mpr m.property
 have left (m:M) (x:P):coord (m*x)=coord m+coord x:=by
  rw[hc.factor,qm,(hβ.1 _).1,add_zero]
 have right (m:M) (x:P):coord (x*m)=coord x+coord m:=by
  rw[hc.factor,qm,(hβ.1 _).2,add_zero]
 let T (x:W):MulAut M:=MulAut.conjNormal (t x)
 have act (x:W) (m:M) (g:P) (hg:q g=x):
   (T x m:P)=g*m*g⁻¹:=by
  have hn:(t x)⁻¹*g∈M:=(mem _).mp (by rw[map_mul,map_inv,ht,hg,inv_mul_cancel])
  have he:=congrArg (fun y=>t x*y*g⁻¹) (hM.1 _ hn m m.property)
  change t x* (m:P) * (t x)⁻¹=_
  simpa[mul_assoc] using he.symm
 have acti (x:W) (l:L):i (ρ x l)=T x (i l):=by
  apply Subtype.ext
  change (ρ x l:P)=t x* (l:P) * (t x)⁻¹
  exact(congrArg (fun u=>(ρ u l:P)) (ht x).symm).trans (hc.action _ _)
 have prod (x y:W) (m:M):T (x*y) m=T x (T y m):=by
  apply Subtype.ext
  rw[act _ _ (t x*t y) (by rw[map_mul,ht,ht])]
  simp only[T,MulAut.conjNormal_apply,mul_inv_rev,mul_assoc]
 have inv (x:W) (m:M):coord (T x m)=coord m:=by
  have h:=left (T x m) (t x)
  rw[show(T x m:P) *t x=t x*m from inv_mul_cancel_right _ _,right,ht0,
   zero_add,add_zero] at h
  exact h.symm
 obtain⟨w,hw,hw'⟩:=hc.unit
 let v:M:=⟨w,(mem _).mp hw⟩
 have hv:coord v=1:=hw'
 have hvp:v^p=1:=Subtype.ext (by simpa using hM.2 v v.property)
 have hpv (n:ℕ):coord ((v^n:M):P)=(n:ZMod p):=by
  induction n with
  |zero=>rw[pow_zero,coe_one,(hc.zero _ L.one_mem).2,Nat.cast_zero]
  |succ n ih=>rw[pow_succ,coe_mul,left,ih,hv,Nat.cast_succ]
 have diff (m n:M) (he:coord m=coord n): ∃l:L,i l*n=m:=by
  have h:coord ((m/n:M):P)=0:=by
   apply add_right_cancel (b:=coord n)
   rw[←left, ←coe_mul,div_mul_cancel,zero_add,he]
  exact⟨⟨m/n,hzero _ (m/n).property h⟩,div_mul_cancel m n⟩
 choose c hc' using fun x=>diff (T x v) v (inv x v)
 let α (x y:W):M:=⟨t x*t y* (t (x*y))⁻¹,
  (mem _).mp (by rw[map_mul,map_mul,map_inv,ht,ht,ht,mul_inv_cancel])⟩
 have hα (x y:W):coord (α x y)=β x y:=by
  have h:=left (α x y) (t (x*y))
  rw[show(α x y:P) *t (x*y)=t x*t y from inv_mul_cancel_right _ _,
   hc.factor,ht,ht,ht0,ht0,ht0,zero_add,zero_add,add_zero] at h
  exact h.symm
 choose a ha using fun x y=>diff (α x y) (v^(β x y).val)
  (by rw[hpv,ZMod.natCast_zmod_val,hα])
 refine⟨c,a,?_,?_,?_⟩
 ·intro x y
  apply hi
  apply mul_right_cancel (b:=v)
  rw[hc',prod, ←hc' y,map_mul, ←hc' x,map_mul,acti]
  simp only[mul_comm,mul_left_comm]
 ·rintro⟨u,hu⟩
  have hz':((v/i u:M):P)∈center P:=by
   refine mem_center_iff.mpr fun g=>mul_inv_eq_iff_eq_mul.mp ?_
   rw[←act (q g) _ g rfl]
   apply congrArg Subtype.val
   rw[map_div, ←acti, ←hu,map_mul, ←hc',mul_div_mul_left_eq_div]
  have h0:=(hc.zero _ (hz ⟨(v/i u).property,hz'⟩)).2
  have h:=left (v/i u) (i u)
  rw[←coe_mul,div_mul_cancel,hv,h0,zero_add,
   show coord (i u)=0 from (hc.zero _ u.property).2] at h
  exact one_ne_zero h
 ·intro x y z
  have eq:α x y*α (x*y) z=T x (α y z) *α x (y*z):=by
   apply Subtype.ext
   simp only[coe_mul,T,MulAut.conjNormal_apply,α]
   group
  apply hi
  apply mul_right_cancel (b:=v^(β x y+β (x*y) z).val)
  rw[map_mul,map_mul,map_mul,acti,map_pow]
  calc
   _=α x y*α (x*y) z:=by
    rw[BG.QO hvp, ←ha x y, ←ha (x*y) z]
    ac_rfl
   _=_:=by
    rw[eq, ←ha y z, ←ha x (y*z),map_mul,map_pow, ←hc',mul_pow,
     hβ.2,BG.QO hvp]
    simp only[mul_assoc,mul_comm,mul_left_comm]
lemma Qbv [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hM:Qa p M) (d:Layer p e M N K L):
  letI:=d.nNorm
  ∃(ρ:(P⧸N)→*MulAut L) (β:(P⧸N)→(P⧸N)→ZMod p) (coord:P→ZMod p),
   Coordinates M K (Af N) ρ β coord∧BG.Qd β∧
    (e=1→QaP ρ β):=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 have:=d.nNorm
 have:=d.kNorm
 have:=d.lNorm
 let q:=Af N
 have hq:q.ker=N:=BM _
 have hmem (x:P):q x=1↔x∈N:=by rw[←Au,hq]
 have hact:N≤(AN:P→*MulAut L).ker:=by
  intro n hn
  refine Au.mpr (Ay fun l=>Ad ?_)
  change n* (l:P) *n⁻¹=(l:P)
  rw[AC.mp (d.central l.property) n hn,Ax]
 let ρ:=Cv N AN hact
 obtain⟨f,hf,hfk,hfinv⟩:=Qgb hp hP d.kN d.index
 have sur:Av q:=Al N
 choose s hs using sur
 let t:P⧸N→P:=fun x=>if x=1 then 1 else s x
 have ht (x):q (t x)=x:=by
  unfold t
  split
  ·rename_i h;rw[AB,h]
  ·exact hs x
 have ht1:t 1=1:=if_pos rfl
 let n (x:P):N:=⟨x* (t (q x))⁻¹,(hmem _).mp (by rw[Ag,AG,ht,AX])⟩
 let coord (x:P):=(f (n x)).toAdd
 let β (x y:P⧸N):=coord (t x*t y)
 have hcoord (x:N):coord x=(f x).toAdd:=by
  have h:n x=x:=Ad (by
   change x.val* (t (q x.val))⁻¹=x.val
   rw[(hmem _).mpr x.property,ht1,DJ,AD])
  simp only[coord,h]
 have ht0 (x):coord (t x)=0:=by
  have h:n (t x)=1:=Ad (by
   change t x* (t (q (t x)))⁻¹=1
   rw[ht,AX])
  simp[coord,h]
 have fac (x y:P):coord (x*y)=coord x+coord y+β (q x) (q y):=by
  have hn:n (x*y)=n x*AN (t (q x)) (n y) *n (t (q x) *t (q y)):=by
   apply Ad
   simp only[Cz,B7,n,Ag,ht]
   group
  simp only[β,coord,hn,Ag,hfinv,toAdd_mul]
 have sc:BG.Qd β:=by
  refine⟨fun x=>by simp[β,ht1,ht0],fun x y z=>?_⟩
  have hh:=Aj coord (Ak (t x) (t y) (t z))
  simp only[fac,Ag,ht,ht0,Db,Ca] at hh
  exact hh
 have co:Coordinates M K q ρ β coord:=by
  refine⟨Al N,by rw[hq];exact d.mN,?_,?_,fun _ _=>rfl,fac⟩
  ·intro x hx
   exact⟨(hmem _).mpr (d.kN hx),(hcoord ⟨x,d.kN hx⟩).trans
    (Ir.mpr ((hfk _).mpr hx))⟩
  ·obtain⟨x,hx⟩:=hf (Cs 1)
   exact⟨x,(hmem _).mpr x.property,(hcoord x).trans (by rw[hx];rfl)⟩
 refine⟨ρ,β,coord,co,sc,?_⟩
 intro he
 obtain⟨_,rfl,rfl,hz⟩:=d.extra.resolve_left (by omega)
 refine QcL hM d.lM hz hq co sc ?_ t ht ht0
 intro m hm hm0
 exact(hfk ⟨m,hm⟩).mp (Ir.mp ((hcoord ⟨m,hm⟩).symm.trans hm0))
lemma Qe8 (hlk:L≤K) (c:P→L) (hK: ∀x∈K,c x=1)
  (hM: ∀m∈M,(c m:P)∈Ae P)
  (h: ∀x y,(c (x*y):P)=(c x:P) * (x* (c y:P) *x⁻¹)):
  ∃a:QdR M K L, ∀x,a.val x=(c x:P) *x:=by
 have fix (l:L) (x:P):(c ((l:P) *x):P) * ((l:P) *x)=l* ((c x:P) *x):=by
  rw[h,hK _ (hlk l.property),Fe,AK]
  group
 let a:MulAut P:=
  {toFun:=fun x=>(c x:P) *x
   invFun:=fun x=>(c x:P)⁻¹*x
   left_inv:=by
    intro x
    have hc:(c ((c x:P) *x):P)=(c x:P) *c x* (c x:P)⁻¹:=by
     rw[h,hK _ (hlk (c x).property),Fe,AK]
    dsimp only
    rw[hc]
    group
   right_inv:=by
    intro x
    simpa using fix (c x)⁻¹ x
   map_mul':=by
    intro x y
    rw[h]
    group}
 refine⟨⟨a,?_,?_,?_⟩,fun _=>rfl⟩
 ·intro x hx
  change (c x:P) *x=x
  rw[hK x hx,Fe,AK]
 ·intro x
  change (c x:P) *x*x⁻¹∈L
  rw[Ax]
  exact(c x).property
 ·intro m hm
  change Ac m*a=a*Ac m
  apply Ay
  intro x
  rw[Aq,Aq,As,As,Ag,
   Ag,AG,show a m=(c m:P) *m from rfl,Ct, ←Ak _ m⁻¹,
   Ak (c m:P) m,Ak (c m:P) (m*a x),
   ←Ah.mp (hM m hm) _,Ax]
lemma QdQ [Finite P] [Finite W] (hp:p.Prime) (hM:Qa p M)
  (hlm:L≤M) (hlk:L≤K) {q:P→*W} {ρ:W→*MulAut L}
  {β:W→W→ZMod p} {coord:P→ZMod p} (hc:Coordinates M K q ρ β coord):
  Aa (QF ρ β)≤Aa (QdR M K L):=by
 have:NeZero p:=⟨hp.ne_zero⟩
 let c (z:QF ρ β) (x:P):=z.val.1^(coord x).val*z.val.2 (q x)
 have build (z:QF ρ β): ∃a:QdR M K L, ∀x,a.val x=(c z x:P) *x:=by
  apply Qe8 hlk
  ·intro x hx
   obtain⟨hq,hcoord⟩:=hc.zero x hx
   simp[c,hq,hcoord,z.property.2.1]
  ·intro m hm
   have hs:(z.val.1:P)∈Ae P:=by
    refine Ah.mpr fun x=>An.mp ?_
    rw[←hc.action,z.property.1]
   simp only[c,Au.mp (hc.trivial hm),z.property.2.1,AD,
    Eb]
   exact(Ae P).pow_mem hs _
  ·intro x y
   rw[←hc.action, ←Cz]
   apply Aj Az
   have hs:z.val.1^p=1:=Ad (by simpa using hM.2 _ (hlm z.val.1.property))
   have comm (u v:L):u*v=v*u:=
    Ad (hM.1 _ (hlm u.property) _ (hlm v.property))
   dsimp only[c]
   rw[hc.factor,BG.QO hs,BG.QO hs,Ag q,Ag (ρ (q x)),
    AE,z.property.1,Ak, ←z.property.2.2]
   exact(show Commute (z.val.1^(coord y).val) (z.val.2 (q x)) from
    comm _ _).mul_mul_mul_comm _ _
 choose a ha using build
 apply Ar a
 intro z z' he
 have heq (x:P):c z x=c z' x:=by
  exact Ad (Bg ((ha z x).symm.trans (by rw[he,ha])))
 obtain⟨x,hx,hcoord⟩:=hc.unit
 have hs:z.val.1=z'.val.1:=by
  simpa[c,hcoord,hx,z.property.2.1,z'.property.2.1,H5 hp.ne_one] using heq x
 refine Ad (Bq hs (Bi fun w=>?_))
 obtain⟨y,rfl⟩:=hc.onto w
 simpa[c,hs] using heq y
section Regular
variable [Fintype W] {r h j:ℕ} {D:BG.Qv W p r h} {B:BG.Qv W p h j}
 {ρ:W→*MulAut V} {β:W→W→ZMod p}
structure Resolution (ρ:W→*MulAut V) (D:BG.Qv W p r h) (B:BG.Qv W p h j)
  (ι:V→W→BG.Col p r):Prop extends BG.ComplexPair D B where
 constB: ∀c, ∃v,BG.Qm B v=fun _=>c
 exactB: ∀v,BG.Qm B v=0→ ∃u,BG.Qm D u=v
 exactD: ∀u,BG.Qm D u=0↔ ∃l,ι l=u
 inj:Ap ι
 mul: ∀u v t,ι (u*v) t=ι u t+ι v t
 equivariant: ∀x u t,ι (ρ x u) t=ι u (t*x)
section Orbit
variable [Fact p.Prime] {U:Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
end Orbit
lemma Qcn [Finite V] (hp:p.Prime) (hW:IsPGroup p W)
  (hc: ∀u v:V,u*v=v*u) (he: ∀u:V,u^p=1) (ρ:W→*MulAut V):
  ∃(r h j:ℕ) (D:BG.Qv W p r h) (B:BG.Qv W p h j) (ι:V→W→BG.Col p r),
   Resolution ρ D B ι:=by
 have:Fact p.Prime:=⟨hp⟩
 let _:CommGroup V:={(inferInstance:Group V) with mul_comm:=hc}
 let _:Module (ZMod p) (Additive V):=B6 (n:=p) (fun v=>by
  apply DM.injective
  rw[HK,he];rfl)
 let T (x:W):=Eu (ρ x).toMonoidHom
 have unit (u:Additive V):T 1 u=u:=by
  change AR (ρ 1 u.toMul)=u
  rw[AB];rfl
 have prod (x y:W) (u:Additive V):T (x*y) u=T x (T y u):=by
  change AR (ρ (x*y) u.toMul)=_
  rw[Ag];rfl
 obtain⟨r,h,j,D,B,I,pair,cb,eb,ed,hi,heq⟩:=BG.QaI hW T unit prod
 refine⟨r,h,j,D,B,fun v=>I (AR v),⟨pair,cb,eb,?_,
  hi.comp AR.injective,?_,?_⟩⟩
 ·exact ed
 ·exact fun u v t=>AW (BW I (AR u) (AR v)) t
 ·exact fun x u t=>heq x (AR u) t
section Variation
open LinearMap Module
lemma Qgc {k X Y Z:Type} [Field k]
  [AddCommGroup X] [Module k X] [FiniteDimensional k X]
  [AddCommGroup Y] [Module k Y] [FiniteDimensional k Y]
  [AddCommGroup Z] [Module k Z]
  (d d':X→ₗ[k] Y) (b b':Y→ₗ[k] Z) (hz: ∀x,b (d x)=0)
  (hinj:Ap (fun x=>b' (d x)+b (d' x))):
  BP k X≤BP k Y∧(BP k X=BP k Y→
   ∀y,b y=0→b' y∈AL b→y=0):=by
 have hle:AL d≤BJ b:=by
  rintro _ ⟨x,rfl⟩
  exact hz x
 let f:=b.rangeRestrict.comp (d'.comp (BJ d).subtype)
 have hf:Ap f:=by
  intro x y he
  refine Ad (hinj ?_)
  dsimp only
  rw[Bf.mp x.property,Bf.mp y.property]
  exact Aj (b' 0+ ·) (Aj Az he)
 have h₁:=FQ hle
 have h₂:=E5 hf
 have hd:=d.finrank_range_add_finrank_ker
 have hb:=b.finrank_range_add_finrank_ker
 refine⟨by omega,fun eq y hy hy'=>?_⟩
 have hr:=EJ hle (by omega)
 obtain⟨x,rfl⟩:=(show y∈AL d by rw[hr];exact hy)
 have hs:Av f:=
  (Gx (by omega)).mp hf
 obtain⟨u,hu⟩:=hs ⟨b' (d x)+b (d' x),(AL b).add_mem hy' ⟨_,rfl⟩⟩
 have hx:x=u:=hinj (by
  dsimp only
  rw[Bf.mp u.property,Du,Db]
  exact(Aj Az hu).symm)
 rw[hx,Bf.mp u.property]
noncomputable def QY (β:W→W→ZMod p) (D:BG.Qv W p r h):
  (W→BG.Col p r)→ₗ[ZMod p] (W→BG.Col p h) where
 toFun u t:= ∑a,β a t•D a (u (a*t))
 map_add' u v:=by ext1 t;simp[smul_add,AP]
 map_smul' c u:=by
  ext1 t
  simp only[FU,Cy,F0,Dd]
  exact EC rfl (fun _ _=>JE _ _ _)
noncomputable def QhQ (β:W→W→ZMod p) (x:W) (u:W→BG.Col p r) (t:W):=
 β t x•u (t*x)
lemma Qek (hβ:BG.Qd β) (D:BG.Qv W p r h) (x:W) (u:W→BG.Col p r):
  QY β D (BG.Qr p r x u)=
   BG.Qr p h x (QY β D u)+QhQ β x (BG.Qw D u) -
    BG.Qw D (QhQ β x u):=by
 funext t
 simp only[QY,BG.Qr,BG.Qw,FZ,GQ,
  JX,Ge,BG.Qm,QhQ,Cy,Dd,Ak,
  ←AP, ←Bu]
 apply EC rfl
 intro a _
 rw[←Cx, ←sub_smul,He, ←hβ.2,Et]
lemma Qem (D:BG.Qv W p r h) (x:W) (u:W→BG.Col p r):
  BG.Qw D (BG.Qr p r x u)=BG.Qr p h x (BG.Qw D u):=by
 funext t
 change BG.Qm D (fun a=>u (a*x)) t=BG.Qm D u (t*x)
 simp only[BG.Qm,Ak]
noncomputable def QcI (β:W→W→ZMod p) (D:BG.Qv W p r h) (B:BG.Qv W p h j):=
 (QY β B).comp (BG.Qw D)+(BG.Qw B).comp (QY β D)
lemma QcH (hβ:BG.Qd β) (hc:BG.ComplexPair D B) (x:W)
  (u:W→BG.Col p r):
  QcI β D B (BG.Qr p r x u)=BG.Qr p j x (QcI β D B u):=by
 have hz (v):BG.Qw B (BG.Qw D v)=0:=hc.zero v
 have h0:QhQ β x (0:W→BG.Col p j)=0:=by ext1;simp[QhQ]
 simp only[QcI,Ix,DZ,Qem,Qek hβ,
  BW,EB,hz,h0]
 abel
lemma Qe5 (hβ:BG.Qd β) (s:BG.Col p r):
  QcI β D B (fun _=>s) 1=BG.Qc β D B s:=by
 simp only[QcI,Ix,DZ,Ge,QY,BG.Qw,
  FZ,GQ,BG.Qm,AD,fun a=>(hβ.1 a).2,
  zero_smul,Finset.sum_const_zero,Db,F8,Cy,BG.Qc,
  EK,Ev]
lemma Qb3 [Fact p.Prime] (O:BG.Col p r→ₗ[ZMod p] BG.Col p j):
  ∃J:BG.Col p (BP (ZMod p) (AL O))→ₗ[ZMod p] BG.Col p r,
   Ap (O.comp J):=by
 obtain⟨i,hi⟩:=O.rangeRestrict.exists_rightInverse_of_surjective O.range_rangeRestrict
 let e:=(D0 (ZMod p) (AL O)).equivFun.symm
 refine⟨i.comp e.toLinearMap,fun x y h=>e.injective ?_⟩
 have eq (a:AL O):O (i a)=a:=Aj Az (Aw hi a)
 apply Ad
 rw[←eq, ←eq (e y)]
 exact h
lemma QcK (hp:p.Prime) (hW:IsPGroup p W) (hβ:BG.Qd β)
  (hc:BG.ComplexPair D B):
  BG.QB β D B≤h∧(BG.QB β D B=h→ ∀b,BG.Qm B b=0→
   QY β B b∈AL (BG.Qw B)→b=0):=by
 have:Fact p.Prime:=⟨hp⟩
 let q:=BG.QB β D B
 obtain⟨J,hJ⟩:=Qb3 (BG.Qc β D B)
 let I:(W→BG.Col p q)→ₗ[ZMod p] (W→BG.Col p r):=
  Ho (fun t=>J.comp (H7 t))
 let A:=(QcI β D B).comp I
 have hinj:Ap A:=by
  apply Ew.mp
  apply BG.Qae hW (BG.Qr p q)
  ·exact fun u=>Bi fun t=>Aj u (AD t)
  ·exact fun x y u=>Bi fun t=>Aj u (Ak t x y).symm
  ·intro x u hu
   have eq:A (BG.Qr p q x u)=BG.Qr p j x (A u):=
    QcH hβ hc x (I u)
   exact Bf.mpr (eq.trans (by rw[Bf.mp hu,Du]))
  ·intro u hu hfix
   have hconst:u=fun _=>u 1:=by
    funext x
    have h:u (1*x)=u 1:=AW (hfix x) 1
    rwa[AK] at h
   have hz:A (fun _=>u 1) 1=0:=AW (hconst▸Bf.mp hu) 1
   have hzero:u 1=0:=hJ ((Qe5 (D:=D) (B:=B) hβ (J (u 1))).symm.trans
    (hz.trans (Du _).symm))
   exact hconst.trans (by rw[hzero];rfl)
 have out:=Qgc ((BG.Qw D).comp I) ((QY β D).comp I)
  (BG.Qw B) (QY β B) (fun x=>hc.zero (I x)) hinj
 have dim (n:ℕ):BP (ZMod p) (W→BG.Col p n)=Dz W*n:=by
  rw[Fk]
  simp[BG.Col]
 rw[dim,dim] at out
 refine⟨A8 out.1 Jj,?_⟩
 intro he
 exact out.2 (Aj (Dz W* ·) he)
end Variation
def QbM (β:W→W→ZMod p) (s:BG.Col p r) (f:W→W→BG.Col p r):Prop:=
 ∀x y t,f x t+f y (t*x) -f (x*y) t=β x y•s
lemma Qcm (hc: ∀c, ∃v,BG.Qm B v=fun _=>c)
  {s:BG.Col p h} {f:W→W→BG.Col p h}
  (hf:QbM β s f) (hB: ∀x,BG.Qm B (f x)=0):
  QY β B (fun _=>s)∈AL (BG.Qw B):=by
 let u (x:W):=f x 1
 obtain⟨v,hv⟩:=hc (BG.Qm B u 1)
 refine⟨v-u,?_⟩
 rw[EB,show BG.Qw B v=_ from hv]
 funext t
 have eq (a:W):β a t•B a s=B a (u a)+B a (f t a) -B a (u (a*t)):=by
  have hh:=hf a t 1
  rw[AK] at hh
  simp only[←Cy, ←hh,EB,BW,u]
 have hz:=AW (hB t) 1
 simp only[BG.Qm,AD,CF] at hz
 change BG.Qm B u 1-BG.Qm B u t= ∑a,β a t•B a s
 simp only[eq,Bu,AP,hz,Ca,BG.Qm,AD]
variable {ι:V→W→BG.Col p r}
lemma Resolution.QhR (R:Resolution ρ D B ι) (l:V) (t:W):BG.Qm D (ι l) t=0:=
 AW ((R.exactD (ι l)).mpr ⟨l,rfl⟩) t
lemma Resolution.Qjz [NeZero p] (R:Resolution ρ D B ι)
  (v:V) (a:ZMod p) (t:W):ι (v^a.val) t=a•ι v t:=by
 have h (n:ℕ):ι (v^n) t=(n:ZMod p)•ι v t:=by
  induction n with
  |zero=>
   have h:=R.mul (1:V) 1 t
   simp only[one_mul] at h
   simp[show ι 1 t=0 from (add_eq_left.mp h.symm)]
  |succ n ih=>rw[pow_succ,R.mul,ih,Nat.cast_succ,add_smul,one_smul]
 rw[h,ZMod.natCast_zmod_val]
lemma Qco (D:BG.Qv W p r h) (f g l v:W→BG.Col p r) (x t:W)
  (he: ∀a,f a+g (a*x) -l a=v a):
  BG.Qm D f t+BG.Qm D g (t*x) -BG.Qm D l t=BG.Qm D v t:=by
 simp only[BG.Qm, ←AP, ←Bu, ←BW,
  ←EB, ←Ak,he]
lemma Qdu [NeZero p] (R:Resolution ρ D B ι) (he:QaP ρ β):
  ∃(b:BG.Col p h) (f:W→W→BG.Col p r),b≠0∧QbM β b (fun x=>BG.Qm D (f x)):=by
 obtain⟨c,a,hc,hnon,ha⟩:=he
 let u (x:W):=ι (c x) 1
 have hu (t x:W):u (t*x)=u t+ι (c x) t:=by
  dsimp only[u]
  rw[hc,R.mul,R.equivariant,AK]
 have hconst (t:W):BG.Qm D u t=BG.Qm D u 1:=by
  have hzero:=R.QhR (c t) 1
  simp only[BG.Qm,AD] at hzero
  simp only[BG.Qm,AD,hu,BW,AP,hzero,Ca]
 let f (x t:W):=ι (a t x) 1
 refine⟨BG.Qm D u 1,f,?_,?_⟩
 ·intro hb
  obtain⟨l,hl⟩:=(R.exactD u).mp (Bi fun t=>(hconst t).trans hb)
  refine hnon ⟨l,fun x=>R.inj (Bi fun t=>?_)⟩
  rw[R.mul,R.equivariant,hl,hu,He]
 ·intro x y t
  let v (z:W):=ι (a x y) z+β x y•u z
  have eq (z:W):f x z+f y (z*x) -f (x*y) z=v z:=by
   have hh:=Aj (fun l=>ι l 1) (ha z x y)
   rw[R.mul,R.mul,R.mul,R.equivariant,AK,R.Qjz] at hh
   dsimp only[f,v,u]
   rw[He,hh]
   abel
  rw[Qco D _ _ _ v x t eq, ←hconst t]
  have hz:=R.QhR (a x y) t
  simp only[BG.Qm] at hz
  simp only[BG.Qm,v,BW,Cy,AP,hz,Db,
   Dd]
lemma QcJ (hp:p.Prime) (hW:IsPGroup p W)
  (R:Resolution ρ D B ι) (hβ:BG.Qd β)
  (he:e=0∨e=1) (hplus:e=1→QaP ρ β):
  BG.QB β D B+e≤h:=by
 have:NeZero p:=⟨hp.ne_zero⟩
 obtain⟨hle,hrev⟩:=QcK hp hW hβ R.toComplexPair
 rcases he with rfl|rfl
 ·exact hle
 ·apply IR
  refine B1 hle fun heq=>?_
  obtain⟨b,f,hb,hf⟩:=Qdu R (hplus rfl)
  have hz:=hrev heq (fun _=>b) (Bi fun _=>R.augB b)
   (Qcm R.constB hf (fun x=>R.zero (f x)))
  exact hb (AW hz 1)
lemma Qel (R:Resolution ρ D B ι) (hβ:BG.Qd β)
  (s:BJ (BG.Qc β D B)) (b:BG.Col p h):
  ∃u, ∀t,BG.Qm D u t=BG.Qj β D s.val t+b:=by
 let v:=BG.Qj β D s.val
 have h1:BG.Qm B v 1=0:=by
  have hz:=Bf.mp s.property
  simpa only[BG.Qm,v,BG.Qj,AD,F8,Cy,BG.Qc,
   EK,DZ,Ev] using hz
 have hv (x:W):BG.Qm B v x=0:=by
  have hz:=AW (R.zero (fun z=>β z x•s.val)) 1
  change (∑a,B a (BG.Qm D (fun z=>β z x•s.val) (a*1)))=0 at hz
  simp only[AD,BG.QC R.toComplexPair hβ,EB,Bu] at hz
  simp only[BG.Qm,AD] at h1
  exact(sub_eq_zero.mp hz).trans h1
 have h:BG.Qm B (fun t=>v t+b)=0:=by
  funext t
  simpa only[BG.Qm,BW,AP,R.augB,Ca,CF] using hv t
 obtain⟨u,hu⟩:=R.exactB _ h
 exact⟨u,AW hu⟩
lemma Qdt [NeZero p] (R:Resolution ρ D B ι) (hβ:BG.Qd β)
  (s:BG.Col p r) (b:BG.Col p h) (u:W→BG.Col p r)
  (hu: ∀t,BG.Qm D u t=BG.Qj β D s t+b):
  ∃z:QF ρ β,(∀t,ι z.val.1 t=s)∧
   ∀x t,ι (z.val.2 x) t=β t x•s- (u (t*x) -u t):=by
 let f (x t:W):=β t x•s- (u (t*x) -u t)
 have hs:BG.Qm D (fun _=>s)=0:=Bi fun _=>R.augD s
 obtain⟨l,hl⟩:=(R.exactD _).mp hs
 have hker (x:W):BG.Qm D (f x)=0:=by
  funext t
  change BG.Qm D (f x) t=0
  calc
   _=BG.Qm D (fun z=>β z x•s) t- (BG.Qm D u (t*x) -BG.Qm D u t):=by
    simp only[BG.Qm,f,EB,Bu,Ak]
   _=0:=by rw[BG.QC R.toComplexPair hβ,hu,hu,G7,
    sub_self]
 choose g hg using fun x=>(R.exactD _).mp (hker x)
 have hsol:QbM β s f:=by
  intro x y t
  have h:β t x•s+β (t*x) y•s=β x y•s+β t (x*y)•s:=by
   rw[←Cx, ←Cx,hβ.2]
  calc
   _=β t x•s+β (t*x) y•s-β t (x*y)•s:=by
    dsimp only[f]
    rw[Ak]
    abel
   _=_:=by rw[h,Et]
 refine⟨⟨(l,g),?_,?_,?_⟩,AW hl,fun x=>AW (hg x)⟩
 ·intro x
  exact R.inj (Bi fun t=>by rw[R.equivariant,hl])
 ·apply R.inj
  funext t
  have h:=R.mul (1:V) 1 t
  simp only[AK] at h
  simpa[hg,f,(hβ.1 t).2] using(DV.mp h.symm).symm
 ·intro x y
  apply R.inj
  funext t
  rw[R.mul,R.mul,R.equivariant,R.Qjz,hl,hg,hg,hg]
  exact IT.mp (hsol x y t)
lemma Qhe [Finite V] [NeZero p] (R:Resolution ρ D B ι) (hβ:BG.Qd β):
  Aa (BJ (BG.Qc β D B)) * (p^h*Aa V)≤
   Aa (QF ρ β) *p^r:=by
 let S:=BJ (BG.Qc β D B)
 let X:=S×BG.Col p h×V
 choose w hw using Qel R hβ
 let u (x:X) (t:W):=w x.1 x.2.1 t+ι x.2.2 t
 have hu (x:X) (t:W):BG.Qm D (u x) t=BG.Qj β D x.1.val t+x.2.1:=by
  have hz:=R.QhR x.2.2 t
  simp only[BG.Qm] at hz
  simpa only[BG.Qm,u,BW,AP,hz,Ca] using hw x.1 x.2.1 t
 choose z hs hf using fun x:X=>Qdt R hβ x.1.val x.2.1 (u x) (hu x)
 let F (x:X):QF ρ β×BG.Col p r:=(z x,u x 1)
 have inj:Ap F:=by
  rintro⟨s,b,l⟩ ⟨s',b',l'⟩ he
  obtain⟨hz,h1⟩:=FL he
  have hss:s=s':=Ad (by
   have hh:=hs (s,b,l) 1
   rw[hz,hs] at hh
   exact hh.symm)
  subst s'
  have heq (t:W):u (s,b,l) t=u (s,b',l') t:=by
   have hh:=hf (s,b,l) t 1
   rw[hz,hf,h1,AK] at hh
   exact(Hb.mp (GN.mp hh)).symm
  have hb:b=b':=by
   have hh:=hu (s,b,l) 1
   rw[Bi heq,hu] at hh
   exact(CW hh).symm
  subst b'
  have hl:l=l':=R.inj (Bi fun t=>CW (heq t))
  rw[hl]
 have:Finite (QF ρ β):=by unfold QF;infer_instance
 have hcard:=Ar F inj
 simpa only[X,S,BG.Col,Bh,Ci,Eh,Bj] using hcard
lemma QdP [Finite V] (hp:p.Prime) (hW:IsPGroup p W)
  (hc: ∀u v:V,u*v=v*u) (hexp: ∀u:V,u^p=1)
  (hβ:BG.Qd β) (he:e=0∨e=1) (hplus:e=1→QaP ρ β):
  Aa V*p^e≤Aa (QF ρ β):=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨r,h,j,D,B,ι,R⟩:=Qcn hp hW hc hexp ρ
 have hr:=QcJ hp hW R hβ he hplus
 have hn:=(BG.Qc β D B).finrank_range_add_finrank_ker
 rw[show BP (ZMod p) (BG.Col p r)=r by simp[BG.Col]] at hn
 change BG.QB β D B+_=r at hn
 have hle:=Qhe R hβ
 rw[Bd (K:=ZMod p),Bj] at hle
 apply Bl _ (EP hp.pos r)
 refine F7 ?_ hle
 rw[Ak, ←Dr, ←Ak, ←Dr,Di _ (Aa V)]
 exact Bw _ (CQ hp.one_lt.le (by omega))
end Regular
lemma Qbj [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hn : ¬ IsMulCommutative P) :
    ∃ A : Subgroup (MulAut P), Qa p A ∧ p ^ Qu p P ≤ Aa A ∧
      (Qo p P → Q9 A) := by
  obtain ⟨M, hM⟩ := QZ (P := P) hp
  obtain ⟨N, K, L, e, d, hφ, hc⟩ := Qfx hp hP hn hM
  have := d.nNorm
  let _ := Dk (P ⧸ N)
  obtain ⟨ρ, β, coord, hm, hβ, hplus⟩ := Qbv hp hP hM.1 d
  have he : e = 0 ∨ e = 1 := d.extra.imp_right And.left
  have comm (x y : L) : x * y = y * x :=
    Ad (hM.1.1 _ (d.lM x.property) _ (d.lM y.property))
  have exp (x : L) : x ^ p = 1 := Ad (by simpa using hM.1.2 _ (d.lM x.property))
  exact Qe6 hM d.lM d.lK hφ (hc.trans
    ((QdP hp (hP.to_quotient N) comm exp hβ he hplus).trans
      (QdQ hp hM.1 d.lM d.lK hm)))
end RankLift
variable {p:ℕ} {P:Type} [Group P]
theorem QhD [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hn: ¬IsMulCommutative P):Qu p P≤Qu p (MulAut P):=by
 obtain⟨A,ha,hcard,_⟩:=RankLift.Qbj hp hP hn
 exact(EZ hp.one_lt).mp (hcard.trans (RankLift.Qay hp ha))
end Proved_rank_mono
section Proved_uniq_above
variable {p:ℕ} {P:Type} [Group P]
namespace Above30
def QbI (M:Subgroup P):Subgroup (MulAut P) where
 carrier:={a| ∀m∈M,a m=m}
 one_mem':=fun _ _=>rfl
 mul_mem':=by
  intro a b ha hb m hm
  rw[Aq,hb m hm,ha m hm]
 inv_mem':=by
  intro a ha m hm
  apply a.injective
  rw[BA,ha m hm]
def QJ (M:Subgroup P):Subgroup (MulAut P) where
 carrier:={a| ∀x,x⁻¹*a x∈M}
 one_mem':=by intro x;simp
 mul_mem':=by
  intro a b ha hb x
  simpa only[Aq,Ak,A0] using
   M.mul_mem (hb x) (ha (b x))
 inv_mem':=by
  intro a ha x
  simpa only[BA,Ct,CT] using M.inv_mem (ha (a⁻¹ x))
def Qt (M:Subgroup P):=QbI M⊓QJ M
def QaJ (M:Subgroup P) (x:P):Subgroup M:=
 (Am ({x}:Set P)).subgroupOf M
def Qbh (p:ℕ) (M:Subgroup P) (x:P):Prop:=
 ∀z∈M,Commute x z→ ∃m∈M,(x*m)^p=z
variable {M B:Subgroup P}
variable {L J:Subgroup P}
namespace Cyc
variable {p:ℕ} {W F:Type} [Group W] [CommGroup F]
def QaK (ρ:W→*MulAut F):Subgroup F where
 carrier:={x| ∀g,ρ g x=x}
 one_mem':=fun g=>AB _
 mul_mem':=fun {x y} hx hy g=>by rw[Ag,hx g,hy g]
 inv_mem':=fun {x} hx g=>by rw[AG,hx g]
lemma QjQ [Finite W] [Finite F] (hp:p.Prime) (hW:IsPGroup p W)
  (he: ∀x:F,x^p=1) (ρ:W→*MulAut F) (U:Subgroup W) [U.Normal]
  (hu: ∀g∈U,ρ g=1):
  ∃i:F→* ((W⧸U)→QaK ρ),Ap i∧
   ∀x g t,i (ρ g x) t=i x (t*Af U g):=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨r,hr⟩:=BG.QfJ hp he (QaK ρ)
 let q:=Af U
 let σ:=Cv U ρ (show U≤ρ.ker from fun g hg=>hu g hg)
 let i:F→* ((W⧸U)→QaK ρ):=
  {toFun x t:=r (σ t x)
   map_one':=by funext t;simp
   map_mul':=by intro x y;funext t;simp}
 have hi (x g t):i (ρ g x) t=i x (t*q g):=by
  change r (σ t (σ (q g) x))=r (σ (t*q g) x)
  rw[Ag,Aq]
 refine⟨i,?_,hi⟩
 have hk (g:W) (x:i.ker):ρ g x.val∈i.ker:=by
  apply Au.mpr
  funext t
  rw[hi,Au.mp x.property]
  rfl
 let _:MulAction W i.ker:=
  {smul:=fun g x=>⟨ρ g x.val,hk g x⟩
   one_smul:=fun x=>Ad (show ρ 1 x.val=x.val by rw[AB];rfl)
   mul_smul:=fun a b x=>Ad
    (show ρ (a*b) x.val=ρ a (ρ b x.val) by rw[Ag];rfl)}
 apply(DY _).mp
 by_contra hh
 have hf:IsPGroup p F:=fun x=>⟨1,by rw[BO,he]⟩
 have hd:=(hf.to_subgroup i.ker).card_eq_or_dvd.resolve_left
  (fun h=>hh (Dh _ h))
 obtain⟨x,hx,hne⟩:=hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point i.ker hd
  (a:=1) (fun g=>Ad (AB (ρ g)))
 let y:QaK ρ:=⟨x.val,fun g=>Aj Az (hx g)⟩
 have h:r (σ 1 y.val)=1:=AW (Au.mp x.property) 1
 rw[AB,AY,hr] at h
 exact hne (Ad (Aj (QaK ρ).subtype h.symm))
variable (ρ:W→*MulAut F) (u:W)
def Qx:Subgroup (W→F) where
 carrier:={f|f 1=1∧ ∀t,f (t*u)=f t*ρ t (f u)}
 one_mem':=by simp
 mul_mem':=by
  rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
  exact⟨by simp[ha,hb],fun t=>by
   simp only[EE,ha',hb',Ag]
   ac_rfl⟩
 inv_mem':=by
  rintro a ⟨ha,ha'⟩
  exact⟨by simp[ha],fun t=>by simp[ha',BU]⟩
variable {ρ u}
def act (hz:u∈Ae W) (hu:ρ u=1) (g:W) (f:Qx ρ u):Qx ρ u:=
 ⟨fun t=>f.val (t*g) /ρ t (f.val g),by
  constructor
  ·simp
  intro t
  dsimp only
  rw[Ak, ←Ah.mp hz g, ←Ak,f.property.2,
   f.property.2,Ag ρ,Ag ρ,hu,AD,
   Aq,AY,Iv,div_mul_eq_mul_div]⟩
lemma Qgw (hz:u∈Ae W) (hu:ρ u=1) (g h:W) (f:Qx ρ u):
  act hz hu (g*h) f=act hz hu g (act hz hu h f):=by
 apply Ad
 funext t
 simp only[act,C8,Ag,Aq,Ak]
 rw[G8]
lemma Qgv (hz:u∈Ae W) (hu:ρ u=1) (f:Qx ρ u):
  act hz hu 1 f=f:=by
 apply Ad
 funext t
 simp[act,f.property.1]
def QaL (hz:u∈Ae W) (hu:ρ u=1):W→*MulAut (Qx ρ u) where
 toFun g:=
  {toFun:=act hz hu g
   invFun:=act hz hu g⁻¹
   left_inv:=by intro f;rw[←Qgw,Bm,Qgv]
   right_inv:=by intro f;rw[←Qgw,AX,Qgv]
   map_mul':=by
    intro f k
    apply Ad
    funext t
    simp only[act,Cz,EE,Ag,Jc]}
 map_one':=Ay (Qgv hz hu)
 map_mul':=fun g h=>Ay (Qgw hz hu g h)
lemma Qd2 (hz:u∈Ae W) (hu:ρ u=1) (g:W) (f:Qx ρ u):
  (QaL hz hu g f).val u=ρ g (f.val u):=by
 change f.val (u*g) /ρ u (f.val g)=_
 rw[←Ah.mp hz g,f.property.2,hu,AY,Iv]
lemma Qgu (hz:u∈Ae W) (hu:ρ u=1):QaL hz hu u=1:=by
 apply Ay
 intro f
 apply Ad
 funext t
 change f.val (t*u) /ρ t (f.val u)=f.val t
 rw[f.property.2,If]
variable {U:Subgroup W}
lemma QjR (hz:U≤Ae W) (x:W) (hd: ∀w∈U,w∈At x→w=1):
  ∃c:W→U,c 1=1∧(∀t (v:U),c (t*v.val)=c t*v)∧
   (∀t,c (t*x)=c t):=by
 have:U.Normal:=by
  constructor
  intro a ha g
  rw[Ah.mp (hz ha) g,Ax]
  exact ha
 let K:=At x⊔U
 let r (t:W):=(Ea t:W⧸K).out
 have ex (t:W): ∃v:U, ∃b∈At x,r t* (b*v.val)=t:=by
  have hm:(r t)⁻¹*t∈K:=DG.mp (KJ _)
  obtain⟨b,hb,a,ha,he⟩:=C2.mp hm
  exact⟨⟨a,ha⟩,b,hb,by rw[he,A0]⟩
 choose c b hb he using ex
 have uniq (t:W) (a:U) (y:W) (hy:y∈At x)
   (h:r t* (y*a.val)=t):c t=a:=by
  have h':=Bx ((he t).trans h.symm)
  have hh:(c t).val*a.val⁻¹=(b t)⁻¹*y:=by
   rw[←An] at h'
   rw[←h',Ak (b t),Ck]
  exact Ad (Cw.mp (hd _ (U.mul_mem (c t).property (U.inv_mem a.property))
   (hh.symm▸(At x).mul_mem ((At x).inv_mem (hb t)) hy)))
 refine⟨fun t=>(c 1)⁻¹*c t,Bm _,?_,?_⟩
 ·intro t a
  rw[Ak]
  apply Aj ((c 1)⁻¹* ·)
  apply uniq _ _ (b t) (hb t)
  have hr:r (t*a.val)=r t:=Aj IK
   (E9 t (show a.val∈K from Do a.property))
  rw[hr,Cz, ←Ak (b t), ←Ak,he]
 ·intro t
  apply Aj ((c 1)⁻¹* ·)
  apply uniq _ _ (b t*x) ((At x).mul_mem (hb t) (AU x))
  have hr:r (t*x)=r t:=Aj IK
   (E9 t (show x∈K from Co (AU x)))
  rw[hr,Ak (b t),Ah.mp (hz (c t).property) x,
   ←Ak (b t), ←Ak,he]
lemma Qc4 (hp:p.Prime) (hu:Aa U=p) (hz:U≤Ae W)
  (hρ: ∀g∈U,ρ g=1) (a:U) (ha:a≠1)
  (x:W) (hd: ∀w∈U,w∈At x→w=1)
  (z:F) (hzp:z^p=1) (hx:ρ x z=z):
  ∃f:Qx ρ a.val,f.val a.val=z∧
   QaL (hz a.property) (hρ _ a.property) x f=f:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨c,h1,hc,hcx⟩:=QjR hz x hd
 have hg: ∀y:U,y∈At a:=fun _=>Be hu ha
 have ho:orderOf a=p:=BS (by rw[←hu];exact BD) ha
 have hdv:orderOf z∣orderOf a:=ho.symm▸A4 hzp
 let l:U→*F:=monoidHomOfForallMemZpowers hg hdv
 have hla:l a=z:=De hg hdv
 have hlx (v:U):ρ x (l v)=l v:=by
  obtain⟨n,rfl⟩:=A2.mp (hg v)
  rw[Cg,hla,Cg,hx]
 let f (t:W):=ρ t (l (c t))
 have ha':f a.val=z:=by
  have he:=hc 1 a
  rw[AK,h1,AK] at he
  simp[f,he,hla,hρ _ a.property]
 have hfx:f x=1:=by
  have he:=hcx 1
  rw[AK,h1] at he
  simp[f,he]
 have hf:f∈Qx ρ a.val:=by
  refine⟨by simp[f,h1],fun t=>?_⟩
  rw[ha']
  simp[f,hc,Ag,hρ _ a.property,hla]
 refine⟨⟨f,hf⟩,ha',Ad ?_⟩
 funext t
 change f (t*x) /ρ t (f x)=f t
 rw[hfx,AB,Jx]
 simp only[f,hcx,Ag,Aq,hlx]
def ev (ρ:W→*MulAut F) (u:W):Qx ρ u→*F where
 toFun f:=f.val u
 map_one':=rfl
 map_mul':=fun _ _=>rfl
lemma Qhu [Finite W] [Finite F] [U.Normal] (hp:p.Prime)
  (he: ∀z:F,z^p=1) (hu:Aa U=p) (hz:U≤Ae W)
  (hρ: ∀g∈U,ρ g=1) (a:U) (ha:a≠1):
  Aa ((W⧸U)→F)≤Aa (Qx ρ a.val):=by
 let e:=ev ρ a.val
 have hs:Av e:=by
  intro z
  obtain⟨f,hf,_⟩:=Qc4 hp hu hz hρ a ha 1
   (by intro w _ hw;simpa using hw) z (he z) (by simp)
  exact⟨f,hf⟩
 let q:=Af U
 have hq:q a.val=1:=(Ai _).mpr a.property
 let j:((W⧸U)→F)→F×e.ker:=fun v=>
  (v 1,⟨⟨fun t=>v (q t) /v 1,by
   refine⟨by simp,?_⟩
   intro t
   simp[hq]⟩,by
   change v (q a.val) /v 1=1
   rw[hq,ER]⟩)
 have hi:Ap j:=by
  intro v w h
  have h1:v 1=w 1:=Aj EU h
  funext t
  obtain⟨g,rfl⟩:=Al U t
  have hg:v (q g) /v 1=w (q g) /w 1:=
   Aj (fun k:F×e.ker=>k.2.val.val g) h
  rw[h1] at hg
  exact IH hg
 refine(Ar _ hi).trans_eq ?_
 rw[Bh, ←show Aa e.range=Aa F by
  rw[Dy.mpr hs,Ig], ←CB,B0]
lemma Qje [Finite W] [Finite F] [U.Normal] (hp:p.Prime) (hW:IsPGroup p W)
  (he: ∀z:F,z^p=1) (hu:Aa U=p) (hz:U≤Ae W)
  (hρ: ∀g∈U,ρ g=1) (a:U) (ha:a≠1):
  let θ:=QaL (hz a.property) (hρ _ a.property)
  Aa F≤Aa (QaK θ)∧
  (Aa (QaK θ)≤Aa F→
   ∃i:Qx ρ a.val→* ((W⧸U)→QaK θ),ET i∧
    ∀f g t,i (θ g f) t=i f (t*Af U g)):=by
 intro θ
 have:Fact p.Prime:=⟨hp⟩
 have hk (g:W) (hg:g∈U):θ g=1:=by
  obtain⟨n,hn⟩:=A2.mp (Be hu ha
   (g':=(⟨g,hg⟩:U)))
  have hn':a.val^n=g:=Aj U.subtype hn
  rw[←hn',Cg,show θ a.val=1 from Qgu _ _,Ha]
 have he' (f:Qx ρ a.val):f^p=1:=Ad (Bi fun t=>he (f.val t))
 obtain⟨i,hi,heq⟩:=QjQ hp hW he' θ U hk
 have hlow:=Qhu hp he hu hz hρ a ha
 have hupp:=Ar i hi
 have hc:=hlow.trans hupp
 rw[Ci,Ci] at hc
 refine⟨le_of_not_gt fun h=>(Nat.pow_lt_pow_left h (AO (α:=W⧸U)).ne').not_ge hc,
  fun h=>⟨i,(BF i).mpr ⟨hi,A1 hupp ?_⟩,heq⟩⟩
 refine F7 ?_ hlow
 rw[Ci,Ci]
 exact Nat.pow_le_pow_left h _
lemma QeB {V A:Type} [Group V] [CommGroup A] [Finite V]
  (y:V) (hy:orderOf y=p) (v:V→A) (hv: ∀t,v (t*y)=v t):
  ∃b:V→A, ∀t, ∏n∈Finset.range p,b (t*y^n)=v t:=by
 classical
 let H:=zpowers y
 let r (t:V):=(QuotientGroup.mk t:V⧸H).out
 refine⟨fun t=>if t=r t then v t else 1,fun t=>?_⟩
 have hr (n:ℕ):r (t*y^n)=r t:=congrArg Quotient.out
  (QuotientGroup.mk_mul_of_mem t (H.pow_mem (mem_zpowers y) n))
 have hv' (n:ℕ):v (t*y^n)=v t:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw[pow_succ, ←mul_assoc,hv,ih]
 obtain⟨w,hw⟩:=QuotientGroup.mk_out_eq_mul H t
 let j:=(finEquivZPowers (isOfFinOrder_of_finite y)).symm w
 have hj:t*y^j.val=r t:=
  (congrArg (t* ·) (pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite y) w)).trans hw.symm
 rw[Finset.prod_eq_single_of_mem j.val (Finset.mem_range.mpr (hy▸j.isLt))]
 ·dsimp only
  rw[hr,if_pos hj,hv']
 intro n hn hnj
 dsimp only
 rw[hr,if_neg]
 intro e
 exact hnj (pow_injOn_Iio_orderOf (show n<orderOf y by rw[hy];exact Finset.mem_range.mp hn)
  j.isLt (mul_left_cancel (e.trans hj.symm)))
lemma Qh7 [Finite W] [Finite F] [U.Normal] (hp:p.Prime) (hW:IsPGroup p W)
  (he: ∀z:F,z^p=1) (hu:Aa U=p) (hz:U≤Ae W)
  (hρ: ∀g∈U,ρ g=1) (a:U) (ha:a≠1)
  (hcard:Aa (QaK (QaL (hz a.property) (hρ _ a.property)))≤Aa F)
  (x:W) (hx:x∉U) (hxp:x^p=1)
  (z:F) (hfix:ρ x z=z):
  ∃m:F, ∏n∈Gh p,ρ (x^n) m=z:=by
 have:Fact p.Prime:=⟨hp⟩
 let q:=Af U
 have ho:orderOf (q x)=p:=BS (by rw[←AE,hxp,AB])
  (fun h=>hx ((Ai _).mp h))
 have hd (w:W) (hw:w∈U) (hw':w∈At x):w=1:=by
  have hx1:x≠1:=fun h=>hx (h▸U.one_mem)
  have hc:Aa (At x)=p:=(AZ _).trans (BS hxp hx1)
  by_contra hn
  have e:x∈At w:=by
   obtain⟨k,hk⟩:=A2.mp (Be hc
    (show(⟨w,hw'⟩:At x)≠1 from fun h=>hn (Aj (At x).subtype h))
    (g':=⟨x,AU x⟩))
   exact A2.mpr ⟨k,Aj (At x).subtype hk⟩
  exact hx (Ba.mpr hw e)
 let θ:=QaL (hz a.property) (hρ _ a.property)
 obtain⟨i,hi,hi'⟩:=(Qje hp hW he hu hz hρ a ha).2 hcard
 obtain⟨f,hf,hf'⟩:=Qc4 hp hu hz hρ a ha x hd z (he z) hfix
 obtain⟨b,hb⟩:=QeB (q x) ho (i f)
  (fun t=>(hi' f x t).symm.trans (by rw[hf']))
 obtain⟨k,rfl⟩:=hi.2 b
 have hnorm: ∏n∈Gh p,θ (x^n) k=f:=by
  apply hi.1
  rw[map_prod]
  funext t
  rw[Finset.prod_apply]
  refine KH (IS rfl fun n _=>?_) (hb t)
  exact(hi' k (x^n) t).trans (by rw[AE])
 have h:=Aj (ev ρ a.val) hnorm
 rw[map_prod] at h
 refine⟨k.val a.val,?_⟩
 refine KH (IS rfl fun n _=>(Qd2 (hz a.property)
  (hρ _ a.property) (x^n) k).symm) (h.trans hf)
end Cyc
lemma Qcw [J.Normal] [Finite P] (hn : L.Normal) (hj : L ≤ J)
    {Z : Type} (c : Z → (P ⧸ J) → L) (hi : Ap c)
    (h1 : ∀ z, c z 1 = 1)
    (hm : ∀ z x y, (c z (Af J (x*y)) : P) =
      c z (Af J x) * Ac x (c z (Af J y))) :
    Aa Z ≤ Aa ↥(QbI J ⊓ QJ L) := by
  let q := Af J
  let f (z : Z) : P →* P :=
    { toFun := fun x => c z (q x) * x
      map_one' := by simp [h1]
      map_mul' := by
        intro x y
        rw [show (c z (q (x*y)) : P) = c z (q x) * Ac x (c z (q y)) from hm z x y,
          As]
        simp only [Ak, Ck] }
  have hf (z : Z) (x : P) (hx : x ∈ J) : f z x = x := by
    change (c z (q x) : P) * x = x
    rw [show q x = 1 from (Ai _).mpr hx, h1, Fe, AK]
  have hfi (z : Z) : Ap (f z) := by
    apply (BB _).mpr
    intro x hx
    have h : x ∈ J := (J.mul_mem_cancel_left (hj (c z (q x)).property)).mp
      (show f z x ∈ J from hx ▸ J.one_mem)
    exact (hf z x h).symm.trans hx
  let a (z : Z) : MulAut P :=
    A9 (f z) ⟨hfi z, CJ (hfi z)⟩
  have hc (z : Z) : a z ∈ QbI J ⊓ QJ L := by
    refine ⟨hf z, fun x => ?_⟩
    change x⁻¹ * ((c z (q x) : P) * x) ∈ L
    rw [← Ak]
    simpa only [CT] using hn.conj_mem _ (c z (q x)).property x⁻¹
  apply Ar (fun z => (⟨a z, hc z⟩ : ↥(QbI J ⊓ QJ L)))
  intro z w e
  have h : a z = a w := Aj Az e
  apply hi
  funext t
  obtain ⟨x, rfl⟩ := Al J t
  exact Ad (Bg (show (c z (q x) : P) * x = c w (q x) * x
    from Aw h x))
lemma Qz [Finite P] [J.Normal] (hp : p.Prime) (hP : IsPGroup p P)
    (hl : Qa p L) (hn : L.Normal) (hj : L ≤ J)
    (U : Subgroup (P ⧸ J)) (hu : Nat.card U = p) (hz : U ≤ center (P ⧸ J))
    (ht : U.comap (QuotientGroup.mk' J) ≤ centralizer (L : Set P)) :
    Nat.card L ≤ Nat.card ↥(QbI J ⊓ QJ L) ∧
      (Nat.card ↥(QbI J ⊓ QJ L) = Nat.card L →
        ∀ x : P, QuotientGroup.mk' J x ∉ U → x ^ p ∈ L → Qbh p L x) := by
  let _ : CommGroup L := { (inferInstance : Group L) with
    mul_comm := fun x y => Subtype.ext (hl.1 _ x.property _ y.property) }
  have : U.Normal := by
    constructor
    intro a ha g
    rw [mem_center_iff.mp (hz ha) g, mul_inv_cancel_right]
    exact ha
  have : Nontrivial U := Finite.one_lt_card_iff_nontrivial.mp (hu.symm ▸ hp.one_lt)
  obtain ⟨a,ha⟩ := exists_ne (1 : U)
  let q := QuotientGroup.mk' J
  have ht' (g : P) (hg : q g ∈ U) : (MulAut.conjNormal g : MulAut L) = 1 := by
    exact MulEquiv.ext fun m => Subtype.ext
      (mul_inv_eq_iff_eq_mul.mpr (ht hg _ m.property).symm)
  let ρ : (P ⧸ J) →* MulAut L := QuotientGroup.lift J MulAut.conjNormal
    (fun g hg => ht' g ((QuotientGroup.le_comap_mk' J U) hg))
  have hρ (g : P ⧸ J) (hg : g ∈ U) : ρ g = 1 := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective J g
    exact ht' x hg
  have he (z : L) : z ^ p = 1 := Subtype.ext (hl.2 _ z.property)
  let θ := Cyc.QaL (hz a.property) (hρ _ a.property)
  have hcount : Nat.card (Cyc.QaK θ) ≤ Nat.card ↥(QbI J ⊓ QJ L) := by
    refine Qcw hn hj (fun f : Cyc.QaK θ => f.val.val)
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun f => f.val.property.1) ?_
    intro f x y
    have hf : f.val.val (q x * q y) / ρ (q x) (f.val.val (q y)) = f.val.val (q x) :=
      congrFun (congrArg (Cyc.Qx ρ a.val).subtype (f.property (q y))) (q x)
    rw [map_mul]
    exact congrArg L.subtype (div_eq_iff_eq_mul.mp hf)
  refine ⟨(Cyc.Qje hp (hP.to_quotient J) he hu hz hρ a ha).1.trans hcount, ?_⟩
  intro hc x hx hxp z hzL hzx
  let v : L := ⟨(x^p)⁻¹ * z, L.mul_mem (L.inv_mem hxp) hzL⟩
  have hv : ρ (q x)⁻¹ v = v := by
    have hh : ρ (q x) v = v := by
      apply Subtype.ext
      change x * ((x^p)⁻¹ * z) * x⁻¹ = (x^p)⁻¹ * z
      exact mul_inv_eq_iff_eq_mul.mpr
        (((Commute.refl x).pow_right p).inv_right.mul_right hzx).eq
    rw [map_inv, ← show ρ (q x) v = v from hh, MulAut.inv_apply_self, hh]
  have hxq : (q x)⁻¹ ^ p = 1 := by
    rw [inv_pow, ← map_pow, show q (x^p) = 1 from (QuotientGroup.eq_one_iff _).mpr (hj hxp),
      inv_one]
  obtain ⟨m,hm⟩ := Cyc.Qh7 hp (hP.to_quotient J) he hu hz hρ a ha (hcount.trans hc.le)
    (q x)⁻¹ (fun h => hx (U.inv_mem_iff.mp h)) hxq v hv
  have product (k : ℕ) : (x * m.val)^k =
      x^k * ((∏ i ∈ Finset.range k, ρ ((q x)⁻¹ ^ i) m : L) : P) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hconj : (ρ ((q x)⁻¹ ^ k) m : P) = (x^k)⁻¹ * m.val * x^k := by
        rw [← map_inv, ← map_pow, inv_pow]
        change (x^k)⁻¹ * m.val * ((x^k)⁻¹)⁻¹ = _
        rw [inv_inv]
      rw [pow_succ' (x*m.val), ih, pow_succ' x, Finset.prod_range_succ, mul_comm
        (∏ i ∈ Finset.range k, ρ ((q x)⁻¹ ^ i) m), coe_mul, hconj]
      simp only [mul_assoc, mul_inv_cancel_left]
  refine ⟨m.val,m.property,?_⟩
  rw [product, hm]
  exact mul_inv_cancel_left (x^p) z
lemma QiI (hM:Qa p M) (hn:M.Normal) (x:P) (n:ℕ)
  {a b:P} (ha:a∈M) (hb:b∈M):
  (x^n)⁻¹* (x* (a*b))^n=
   ((x^n)⁻¹* (x*a)^n) * ((x^n)⁻¹* (x*b)^n):=by
 have aux (k:ℕ) (u:P):
   (x^(k+1))⁻¹* (x*u)^(k+1)=
    MulAut.conj ((x^k)⁻¹) u* ((x^k)⁻¹* (x*u)^k):=by
  rw[pow_succ',pow_succ' (x*u),MulAut.conj_apply,inv_inv,mul_inv_rev,
   mul_assoc,mul_assoc x u,inv_mul_cancel_left,mul_assoc _ (x^k),
   mul_inv_cancel_left,mul_assoc]
 have mem (k:ℕ):(x^k)⁻¹* (x*a)^k∈M:=by
  induction k with
  |zero=>simp
  |succ k ih=>
   rw[aux]
   exact M.mul_mem (hn.conj_mem a ha _) ih
 induction n with
 |zero=>simp
 |succ n ih=>
  rw[aux,aux n a,aux n b,ih,map_mul,mul_assoc, ←mul_assoc _ ((x^n)⁻¹* (x*a)^n),
   hM.1 _ (show MulAut.conj ((x^n)⁻¹) b∈M from hn.conj_mem b hb _) _ (mem n)]
  simp only[mul_assoc]
lemma Qex [Finite P] (_hp:p.Prime) (hM:Qa p M) (hn:M.Normal)
  {x:P} (hx:x^p=1) (hf:Qbh p M x)
  {y:P} (hy:y^p=1) (hxy:x⁻¹*y∈M):
  ∃m∈M,Ac m x=y:=by
 let N:M→*P:=
  {toFun:=fun m=>(x*m.val)^p
   map_one':=by simp[hx]
   map_mul':=fun a b=>by
    simpa only[hx,DJ,AK,Cz] using QiI hM hn x p a.property b.property}
 let F:M→*M:=
  {toFun:=fun m=>⟨x⁻¹*Ac m.val x,by
    rw[As, ←Ak, ←Ak]
    simpa only[CT] using M.mul_mem (hn.conj_mem _ m.property x⁻¹)
     (M.inv_mem m.property)⟩
   map_one':=by apply Ad;simp
   map_mul':=by
    intro a b
    apply Ad
    change x⁻¹*Ac (a.val*b.val) x=
     (x⁻¹*Ac a.val x) * (x⁻¹*Ac b.val x)
    have hm:x⁻¹*Ac b.val x∈M:=by
     rw[As, ←Ak, ←Ak]
     simpa only[CT] using M.mul_mem (hn.conj_mem _ b.property x⁻¹)
      (M.inv_mem b.property)
    rw[Ag,Aq,Ak,
     ←show Ac a.val (x⁻¹*Ac b.val x)=
      x⁻¹*Ac b.val x from
       An.mpr (hM.1 _ a.property _ hm),
     ←Ag,A0]}
 have sub:F.range≤N.ker:=by
  rintro _ ⟨m,rfl⟩
  change (x* (x⁻¹*Ac m.val x))^p=1
  rw[A0, ←AE,hx,AB]
 have le:Aa F.ker≤Aa N.range:=by
  let j (m:F.ker):N.range:=⟨m.val.val,by
   have he:x⁻¹*Ac m.val.val x=1:=Aj Az
    (Au.mp m.property)
   rw[Dq,EW,As,An] at he
   obtain⟨a,ha,h⟩:=hf _ m.val.property he.symm
   exact⟨⟨a,ha⟩,h⟩⟩
  exact Ar j fun _ _ e=>
   Ad (Ad (Aj (fun z:N.range=>z.val) e))
 have eq:F.range=N.ker:=by
  apply AH sub
  apply A8 _ (AO (α:=F.ker))
  exact(Bp (Aa N.ker) le).trans (by
   rw[←CB,B0,Di, ←CB,B0])
 have hy':(⟨_,hxy⟩:M)∈F.range:=by
  rw[eq]
  change (x* (x⁻¹*y))^p=1
  rw[A0,hy]
 obtain⟨m,hm⟩:=hy'
 exact⟨_,m.property,Bx (show x⁻¹*Ac m.val x=x⁻¹*y
  from Aj Az hm)⟩
lemma Qa8 [Finite P] (hp:p.Prime) (hP:IsPGroup p P) {N:Subgroup P}
  (he:Qa p N):Aa N≤p^Qu p P:=by
 have:Fact p.Prime:=⟨hp⟩
 have hb:BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
  refine⟨BZ p (Aa P),?_⟩
  rintro k ⟨H,_,hk⟩
  exact Cd hp.one_lt (hk▸H.card_le_card_group)
 obtain⟨k,hk⟩:=(hP.to_subgroup N).exists_card_eq
 have hle:k≤Qu p P:=Gy hb ⟨N,he,hk⟩
 rw[hk]
 exact CQ hp.one_lt.le hle
lemma Q5 (hM:Qa p M):Qa p (Qt M):=by
 have act (a:MulAut P) (ha:a∈Qt M) (x:P) (m:P) (hm:m∈M):
   a (x*m)=a x*m:=by rw[map_mul,ha.1 m hm]
 constructor
 ·intro a ha b hb
  apply MulEquiv.ext
  intro x
  have h (d e:MulAut P) (hd:d∈Qt M) (he:e∈Qt M):
    (d*e) x=x* ((x⁻¹*d x) * (x⁻¹*e x)):=by
   rw[←mul_assoc,mul_inv_cancel_left, ←act d hd x _ (he.2 x),mul_inv_cancel_left]
   rfl
  rw[h a b ha hb,h b a hb ha,hM.1 _ (ha.2 x) _ (hb.2 x)]
 ·intro a ha
  apply MulEquiv.ext
  intro x
  have iter (n:ℕ):(a^n) x=x* (x⁻¹*a x)^n:=by
   induction n with
   |zero=>simp
   |succ n ih=>
    rw[pow_succ',MulAut.mul_apply,ih,act a ha x _ (M.pow_mem (ha.2 x) n),
     pow_succ', ←mul_assoc,mul_inv_cancel_left]
  rw[iter,hM.2 _ (ha.2 x),mul_one,MulAut.one_apply]
lemma QaC [Finite P] (M:Subgroup P) [M.Normal] (H:Subgroup (P⧸M)):
  Aa (H.comap (Af M))=Aa H*Aa M:=by
 apply Cq (show 0<H.index from AO (α:=(P⧸M)⧸H))
 rw[←Ak,H.index_mul_card, ←M.card_eq_card_quotient_mul_card_subgroup,
  ←H.index_comap_of_surjective (Al M),B0]
lemma QbJ [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  {C:Subgroup P} [C.Normal] (hne:C≠ ⊥):
  ∃U:Subgroup P,U≤C∧Aa U=p∧U≤Ae P:=by
 have:Fact p.Prime:=⟨hp⟩
 have hd:=(hP.to_subgroup C).card_eq_or_dvd.resolve_left
  (fun h=>hne (Dh C h))
 obtain⟨z,hz,hne'⟩:=
  (hP.of_equiv CR).exists_fixed_point_of_prime_dvd_card_of_fixed_point C
   hd (a:=1) (fun g=>Gs g)
 have hz1:z.val≠1:=fun he=>hne' (Ad he.symm)
 have hzc:z.val∈Ae P:=by
  change z.val∈(Ae P:Set P)
  rw[←Gn]
  exact fun g=>Aj Az (hz g)
 let n:=orderOf z.val/p
 have ho:orderOf (z.val^n)=p:=
  Cl (Fd _).ne' (hP.dvd_orderOf hz1)
 exact⟨At (z.val^n),Ba.mpr (C.pow_mem z.property n),
  (AZ _).trans ho,Ba.mpr ((Ae P).pow_mem hzc n)⟩
lemma QbQ [Finite P] [M.Normal] (hp:p.Prime) (hP:IsPGroup p P)
  (hC:M<Am (M:Set P)):
  ∃U:Subgroup (P⧸M),Aa U=p∧U≤Ae (P⧸M)∧
   U.comap (Af M)≤Am (M:Set P):=by
 let C:=Am (M:Set P)
 let q:=Af M
 have he:(C.map q).comap q=C:=(Eg M C).trans
  (E4.mpr hC.le)
 have hne:C.map q≠ ⊥ :=by
  intro h
  apply hC.not_ge
  intro x hx
  have hxq:q x∈C.map q:=⟨x,hx,rfl⟩
  rw[h] at hxq
  exact(Ai x).mp (BR.mp hxq)
 obtain⟨U,hUC,hu,hz⟩:=QbJ hp (hP.to_quotient M) hne
 exact⟨U,hu,hz,(Ih hUC).trans he.le⟩
lemma Qa7 [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hM : Qb p M) (hC : M < Am (M : Set P)) :
    Aa (Qt M) = Aa M := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hz, ht⟩ := QbQ hp hE.1 hC
  refine A1 ?_ ((Qz hp hE.1 hM.1.1 hM.2 Bk U hu hz ht).1)
  rw [hM.1.2, ← hE.2.2.2]
  exact Qa8 hp hE.2.1 (Q5 hM.1.1)
lemma Qh5 [Finite P] (hp:p.Prime) (hE:Qam p P)
  (hM:Qb p M) (hC:M<Am (M:Set P)):
  Qe p (Qt M):=
 ⟨Q5 hM.1.1,by rw[Qa7 hp hE hM hC,hM.1.2,hE.2.2.2]⟩
lemma Qcv [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hM : Qb p M) (hC : M < Am (M : Set P)) :
    ∃ T : Subgroup P, M ≤ T ∧ Aa T = p * Aa M ∧ T ≤ Am (M : Set P) ∧
      ∀ x : P, x ∉ T → x ^ p ∈ M → Qbh p M x := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hz, ht⟩ := QbQ hp hE.1 hC
  exact ⟨U.comap (Af M), CI M _,
    by rw [QaC, hu], ht,
    (Qz hp hE.1 hM.1.1 hM.2 Bk U hu hz ht).2 (Qa7 hp hE hM hC)⟩
lemma Q3 (x:P):Ac x∈QbI M↔x∈Am (M:Set P):=by
 change (∀m∈M,Ac x m=m)↔_
 simp only[As,An,AC,HC,
  EW (a:=x*_)]
lemma Qht {x:P} {a:MulAut P} (hz:x⁻¹*a x∈Ae P):
  a*Ac x=Ac x*a:=by
 apply Ay
 intro y
 have h:a x*a y=x*a y* (x⁻¹*a x):=by
  rw[Ak,Ah.mp hz (a y), ←Ak,A0]
 simp only[Aq,As,Ag,AG]
 rw[h,Ak,Ak (x⁻¹),AX,AD]
lemma QiH [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  {N:Subgroup P} [N.Normal] [B.Normal] (hb:B<N):
  ∃(J:Subgroup P) (_:J.Normal) (U:Subgroup (P⧸J)),
   B≤J∧Aa U=p∧U≤Ae (P⧸J)∧U.comap (Af J)=N:=by
 let s:={K:Subgroup P|K.Normal∧B≤K∧K<N}
 obtain⟨J,⟨hj,hbj,hjn⟩,hmax⟩:=(IJ s).exists_maximal
  ⟨B,inferInstance,Bk,hb⟩
 let q:=Af J
 have:(N.map q).Normal:=Gl inferInstance _ (Al J)
 have hne:N.map q≠ ⊥ :=by
  intro h
  apply hjn.not_ge
  intro x hx
  exact(Ai x).mp (BR.mp (h▸
   (show q x∈N.map q from CE q hx)))
 obtain⟨U,hu,hc,hz⟩:=QbJ hp (hP.to_quotient J) hne
 have:U.Normal:=by
  constructor
  intro u h g
  rw[Ah.mp (hz h) g,Ax]
  exact h
 have hle:U.comap q≤N:=(Ih hu).trans
  ((Eg J N).trans (E4.mpr hjn.le)).le
 refine⟨J,hj,U,hbj,hc,hz,hle.eq_or_lt.resolve_right ?_⟩
 intro hlt
 have hju:J≤U.comap q:=CI J U
 have hle':U.comap q≤J:=hmax ⟨inferInstance,hbj.trans hju,hlt⟩ hju
 have he:U= ⊥ :=by
  apply FC.mpr
  intro u h
  obtain⟨x,rfl⟩:=Al J u
  exact BR.mpr ((Ai x).mpr (hle' h))
 exact hp.ne_one (by rw[←hc,he,JW])
lemma Qcx [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hM:Qb p M) (hC:M<Am (M:Set P)):
  ∃t∈Am (M:Set P),t∉M∧t^p∈M∧t^p∈Ae P:=by
 have:M.Normal:=hM.2
 obtain⟨U,hu,hz,ht⟩:=QbQ hp hP hC
 have:Nontrivial U:=B5.mp (hu.symm▸hp.one_lt)
 obtain⟨u,hne⟩:=D3 (1:U)
 obtain⟨t,he⟩:=Al M u.val
 let q:=Af M
 have htu:q t∈U:=he.symm▸u.property
 have htc:=ht (show t∈U.comap q from htu)
 have htp:t^p∈M:=by
  apply(Ai _).mp
  change q (t^p)=1
  rw[AE,show q t=u.val from he, ←hu]
  exact Aj Az (show u^Aa U=1 from BD)
 refine⟨t,htc,fun h=>hne (Ad (he.symm.trans ((Ai _).mpr h))),
  htp,Ah.mpr ?_⟩
 intro g
 let m:=t⁻¹*Ac g t
 have hm:m∈M:=by
  apply(Ai _).mp
  change q (t⁻¹* (g*t*g⁻¹))=1
  rw[Ag,AG,Ag,Ag,AG,Ah.mp (hz htu) (q g),
   Ax,Bm]
 apply An.mp
 change Ac g (t^p)=t^p
 rw[AE,show Ac g t=t*m from (A0 t _).symm,
  (show Commute t m from (htc m hm).symm).mul_pow,hM.1.1.2 _ hm,AD]
lemma Qez [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hM : Qe p M) (hB : Qe p B)
    (D : Subgroup (MulAut P)) (hd : Qa p D) (hb : D ≤ QbI B)
    (hc : ∀ m ∈ M, ∀ d ∈ D, Commute (Ac m) d) :
    Aa D ≤ Aa ↥(M ⊓ B) := by
  let f := (Ac.comp M.subtype).noncommCoprod D.subtype
    (fun m d => hc _ m.property _ d.property)
  have he : Qa p f.range := by
    constructor
    · rintro _ ⟨⟨m, d⟩, rfl⟩ _ ⟨⟨n, e⟩, rfl⟩
      rw [← Ag, ← Ag]
      exact Aj f (Bq (Ad (hM.1.1 _ m.property _ n.property))
        (Ad (hd.1 _ d.property _ e.property)))
    · rintro _ ⟨⟨m, d⟩, rfl⟩
      have ha : (m, d) ^ p = 1 :=
        Bq (Ad (hM.1.2 _ m.property)) (Ad (hd.2 _ d.property))
      rw [← AE, ha, AB]
  have hr : Aa f.range ≤ Aa M := by
    rw [hM.2, ← hE.2.2.2]
    exact Qa8 hp hE.2.1 he
  have eq (k : f.ker) : k.val.2.val = (Ac k.val.1.val)⁻¹ :=
    (Dg.mp (show Ac k.val.1.val * k.val.2.val = 1
      from k.property)).symm
  let i (k : f.ker) : ↥(M ⊓ B) := ⟨k.val.1.val, k.val.1.property, by
    have h : Ac k.val.1.val ∈ D := by
      rw [← CT (Ac k.val.1.val), ← eq k]
      exact D.inv_mem k.val.2.property
    exact BG.Ql hp hE.1 hB (hM.1.2 _ k.val.1.property)
      ((Q3 _).mp (hb h))⟩
  have hi : Ap i := by
    intro a b h
    have hab : a.val.1.val = b.val.1.val := Aj (fun z : ↥(M ⊓ B) => z.val) h
    refine Ad (Bq (Ad hab) (Ad ?_))
    rw [eq, eq, hab]
  apply A8 _ (AO (α := M))
  refine F7 ?_ (EX hr (Ar i hi))
  rw [← CB, B0, Bh]
lemma Qd1 [J.Normal] {U:Subgroup (P⧸J)}
  (hz:U≤Ae (P⧸J))
  (ht:U.comap (Af J)≤Am (L:Set P))
  {m:P} (hm:m∈U.comap (Af J))
  {d:MulAut P} (hd:d∈QbI J⊓QJ L):
  Commute (Ac m) d:=by
 let q:=Af J
 have hmq:q m∈Ae (P⧸J):=hz hm
 apply Ay
 intro g
 have hj:g⁻¹*Ac m g∈J:=by
  apply(Ai _).mp
  change q (g⁻¹* (m*g*m⁻¹))=1
  rw[Ag,AG,Ag,Ag,AG, ←Ah.mp hmq,
   Ax,Bm]
 have hf:Ac m (g⁻¹*d g)=g⁻¹*d g:=
  An.mpr (ht hm _ (hd.2 g)).symm
 have hk:=hd.1 _ hj
 rw[Ag,AG] at hk hf
 rw[Aq,Aq]
 calc
  _=Ac m g* (g⁻¹*d g):=by rw[←hf,A0]
  _=g* (g⁻¹*Ac m g) * (g⁻¹*d g):=by rw[A0]
  _=g* (g⁻¹*d g) * (g⁻¹*Ac m g):=by
   rw[Ak g,Ak g,show g⁻¹*Ac m g* (g⁻¹*d g)=
     (g⁻¹*d g) * (g⁻¹*Ac m g) from
    (ht (CI J U hj) _ (hd.2 g)).symm]
  _=_:=by rw[A0, ←hk,A0]
lemma Qdm [Finite P] (hp : p.Prime) (hE : Qam p P) (_hS : Qo p P)
    (hM : Qb p M) (hC : M < Am (M : Set P)) (hB : Qb p B) :
    B = M := by
  by_contra hne
  have : M.Normal := hM.2
  have : B.Normal := hB.2
  have hb : B < M ⊔ B := B1 Bc fun he =>
    hne (AH (show M ≤ B from BQ.trans he.ge)
      (hB.1.2.trans hM.1.2.symm).le).symm
  obtain ⟨J, hj, U, hbj, hu, hz, hn⟩ := QiH hp hE.1 hb
  let L := M ⊓ B
  have hl : Qa p L :=
    ⟨fun x hx y hy => hM.1.1.1 _ hx.1 _ hy.1, fun x hx => hM.1.1.2 x hx.1⟩
  have hlj : L ≤ J := CV.trans hbj
  have ht : U.comap (Af J) ≤ Am (L : Set P) := by
    rw [hn]
    exact BE (fun _ hx _ hy => hM.1.1.1 _ hy.1 _ hx)
      (fun _ hx _ hy => hB.1.1.1 _ hy.2 _ hx)
  let D := QbI J ⊓ QJ L
  have hd : Qa p D := by
    have hs : D ≤ Qt L := fun _ h => ⟨fun _ hx => h.1 _ (hlj hx), h.2⟩
    exact ⟨fun _ ha _ hb' => (Q5 hl).1 _ (hs ha) _ (hs hb'),
      fun _ ha => (Q5 hl).2 _ (hs ha)⟩
  have hc : Aa D = Aa L := by
    refine A1 (Qez hp hE hM.1 hB.1 D hd
      (fun _ ha _ hx => ha.1 _ (hbj hx)) ?_)
      ((Qz hp hE.1 hl inferInstance hlj U hu hz ht).1)
    exact fun _ hm _ ha => Qd1 hz ht (hn.ge (Co hm)) ha
  obtain ⟨t, htc, htm, htp, htz⟩ := Qcx hp hE.1 hM hC
  have htl : t ^ p ∈ L := ⟨htp, BG.Ql hp hE.1 hB.1 (hM.1.1.2 _ htp)
    (fun _ _ => Ah.mp htz _)⟩
  have htu : Af J t ∉ U := by
    intro h
    obtain ⟨m, hm, b, hb', rfl⟩ := C2.mp (hn.le h)
    have hbc : b ∈ Am (M : Set P) :=
      (Jy _ (hC.le hm)).mp htc
    exact htm (M.mul_mem hm (BG.Ql hp hE.1 hM.1 (hB.1.1.2 b hb') hbc))
  obtain ⟨m, hm, he⟩ := (Qz hp hE.1 hl inferInstance hlj U hu hz ht).2
    hc t htu htl 1 L.one_mem (FI _)
  have hx : t * m ∈ Am (M : Set P) :=
    (Am (M : Set P)).mul_mem htc (hC.le hm.1)
  exact htm ((M.mul_mem_cancel_right hm.1).mp (BG.Ql hp hE.1 hM.1 he hx))
lemma QfN [Finite P] (hp:p.Prime) (hE:Qam p P) (hS:Qo p P)
  (hM:Qb p M) (hC:M<Am (M:Set P)):
  (Qt M).Normal:=by
 have hch:M.Characteristic:=by
  refine G5.mpr fun a=>Qdm hp hE hS hM hC ?_
  refine⟨⟨⟨?_,?_⟩,?_⟩,hM.2.map a.toMonoidHom a.surjective⟩
  ·rintro _ ⟨m,hm,rfl⟩ _ ⟨n,hn,rfl⟩
   rw[←Ag, ←Ag,hM.1.1.1 _ hm _ hn]
  ·rintro _ ⟨m,hm,rfl⟩
   rw[←AE,hM.1.1.2 _ hm,AB]
  ·rw[Bs a.injective,hM.1.2]
 have keep (a:MulAut P) {m:P} (hm:m∈M):a m∈M:=
  AM.mp hch a hm
 constructor
 intro d hd a
 constructor
 ·intro m hm
  rw[Aq,Aq,hd.1 _ (keep a⁻¹ hm),BA]
 ·intro x
  simpa only[Ag,AG,Aq,BA] using
   keep a (hd.2 (a⁻¹ x))
lemma QiJ [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hS:Qo p P) (hSA:Qo p (MulAut P)) (hBA:QbD p (MulAut P))
  (hM:Qb p M) (hC:M<Am (M:Set P)):
  Qb p (Qt M)∧Qt M<Am (Qt M:Set (MulAut P)):=by
 have hd:Qb p (Qt M):=
  ⟨Qh5 hp hE hM hC,QfN hp hE hS hM hC⟩
 obtain⟨B,hB,hBC⟩:=hBA
 exact⟨hd,by rw[Qdm hp hEA hSA hB hBC hd];exact hBC⟩
def Qc3 (M:Subgroup P) (x:P):Qt M→*P where
 toFun d:=x⁻¹*d.val x
 map_one':=Bm x
 map_mul':=by
  intro d e
  change x⁻¹*d.val (e.val x)=(x⁻¹*d.val x) * (x⁻¹*e.val x)
  rw[Ak, ←d.property.1 _ (e.property.2 x), ←Ag,A0]
lemma QdZ (hM:Qb p M) {m:P} (hm:m∈M):Ac m∈Qt M:=by
 refine⟨(Q3 _).mpr (AC.mpr fun z hz=>hM.1.1.1 z hz m hm),?_⟩
 intro x
 rw[As, ←Ak, ←Ak]
 simpa only[CT] using M.mul_mem (hM.2.conj_mem m hm x⁻¹) (M.inv_mem hm)
def Qh6 (hM:Qb p M):M→*Qt M:=
 (Ac.comp M.subtype).codRestrict (Qt M) fun m=>QdZ hM m.property
lemma QdB [Finite P] (hp:p.Prime) (hM:Qb p M)
  (hcard:Aa (Qt M)=Aa M) {x:P}
  (hx:x^p=1) (hf:Qbh p M x):
  Aa (Qc3 M x).ker=Aa (QaJ M x):=by
 let e:=Qc3 M x
 let f:=e.comp (Qh6 hM)
 have hr:f.range=e.range:=by
  apply A1
  ·rintro _ ⟨m,rfl⟩
   exact⟨Qh6 hM m,rfl⟩
  ·rintro _ ⟨d,rfl⟩
   have hdp:(d.val x)^p=1:=by rw[←AE,hx,AB]
   obtain⟨m,hm,he⟩:=Qex hp hM.1.1 hM.2 hx hf hdp (d.property.2 x)
   refine⟨⟨m,hm⟩,?_⟩
   change x⁻¹*Ac m x=x⁻¹*d.val x
   rw[he]
 have hk:f.ker=QaJ M x:=by
  ext m
  rw[Au,QaJ,Jz,AA]
  change x⁻¹*Ac (m:P) x=1↔_
  rw[Dq,As,EW,An]
 change Aa e.ker=_
 apply Cq (AO (α:=e.range))
 calc
  _=Aa (Qt M):=by rw[←CB,B0]
  _=Aa M:=hcard
  _=_:=by rw[←hr, ←hk, ←CB,B0]
lemma QeA [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hM:Qb p M) (hC:M<Am (M:Set P)):
  ∃z∈M,z∈Ae P∧z≠1:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨y,_,hy⟩:=JR.mp hC.not_ge
 have:Nontrivial P:=⟨⟨y,1,fun h=>hy (h▸M.one_mem)⟩⟩
 have:Nontrivial (Ae P):=hP.center_nontrivial
 have hd:=(hP.to_subgroup (Ae P)).card_eq_or_dvd.resolve_left
  (ne_of_gt (CM (α:=Ae P)))
 obtain⟨z,hz⟩:=AV (G:=Ae P) p hd
 have hzp:(z:P)^p=1:=by rw[←Eb, ←hz,Fu,Fe]
 have hzc:(z:P)∈Am (M:Set P):=
  AC.mpr fun y _=>Ah.mp z.property y
 refine⟨z,BG.Ql hp hP hM.1 hzp hzc,z.property,fun h=>?_⟩
 have he:z=1:=Ad h
 exact hp.ne_one (by rw[←hz,he,HP])
lemma Qhs (hM:Qb p M) {x:P} (hx:x^p=1)
  {d:MulAut P} (hd:d∈Qt M):
  ∃m∈M,(MulAut.conj x*d)^p=MulAut.conj m:=by
 have aux (n:ℕ): ∃m∈M,(MulAut.conj x*d)^n=
   MulAut.conj (x^n*m) *d^n:=by
  induction n with
  |zero=>exact⟨1,M.one_mem,by simp⟩
  |succ n ih=>
   obtain⟨m,hm,he⟩:=ih
   let y:=x^n*m
   have hy:d*MulAut.conj y=MulAut.conj (d y) *d:=by
    apply MulEquiv.ext
    intro t
    simp only[MulAut.mul_apply,MulAut.conj_apply,map_mul,map_inv]
   refine⟨m* (y⁻¹*d y),M.mul_mem hm (hd.2 y),?_⟩
   have hy':x^(n+1) * (m* (y⁻¹*d y))=x*d y:=by
    rw[pow_succ',mul_assoc, ←mul_assoc (x^n) m,show x^n*m=y from rfl,
     mul_inv_cancel_left]
   rw[pow_succ',he,hy',pow_succ' d,mul_assoc, ←mul_assoc d,hy,
    ←mul_assoc, ←mul_assoc, ←map_mul,mul_assoc]
 obtain⟨m,hm,he⟩:=aux p
 rw[hx,one_mul,(Q5 hM.1.1).2 d hd,mul_one] at he
 exact⟨m,hm,he⟩
lemma Qey [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hM:Qb p M) (hC:M<Am (M:Set P))
  (hc:Aa (Qt M)=Aa M)
  {x:P} (hx:x^p=1) (hf:Qbh p M x):
  ¬Qbh p (Qt M) (Ac x):=by
 intro h
 let f:QaJ M x→(Qc3 M x).ker:=fun m=>⟨Qh6 hM m.val,by
  change x⁻¹*Ac m.val.val x=1
  rw[Dq,EW,As,An]
  exact AA.mp m.property⟩
 have hs:Av f:=by
  intro d
  have he:x⁻¹*d.val.val x=1:=d.property
  have comm:Commute (Ac x) d.val.val:=
   (Qht (a:=d.val.val) (by rw[he];exact El _)).symm
  obtain⟨b,hb,hb'⟩:=h _ d.val.property comm
  obtain⟨m,hm,hm'⟩:=Qhs hM hx hb
  have hmd:=hm'.symm.trans hb'
  have hmx:(⟨m,hm⟩:M)∈QaJ M x:=by
   rw[←hmd,Dq,EW,As,An] at he
   exact AA.mpr he
  exact⟨⟨⟨m,hm⟩,hmx⟩,Ad (Ad hmd)⟩
 have hi:=((Fm f).mpr
  ⟨hs,(QdB hp hM hc hx hf).symm⟩).1
 obtain⟨z,hz,hzc,hne⟩:=QeA hp hP hM hC
 let v:QaJ M x:=⟨⟨z,hz⟩,AA.mpr
  (Ah.mp hzc x).symm⟩
 have he:f v=f 1:=by
  apply Ad
  apply Ad
  change Ac z=Ac (1:P)
  rw[AB]
  exact Ay fun y=>An.mpr (Ah.mp hzc y).symm
 exact hne (Aj (fun w:QaJ M x=>w.val.val) (hi he))
lemma Qd0 [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hS:Qo p P) (hSA:Qo p (MulAut P)) (hBA:QbD p (MulAut P))
  (hM:Qb p M) (hC:M<Am (M:Set P))
  {x:P} (hx:x^p=1) (hxM:x∉M) (hf:Qbh p M x):False:=by
 obtain⟨hD,hDC⟩:=QiJ hp hE hEA hS hSA hBA hM hC
 obtain⟨T,_,_,hTC,hfree⟩:=Qcv hp hEA hD hDC
 have hxp:Ac x^p=1:=by rw[←AE,hx,AB]
 have hxt:Ac x∉T:=by
  intro ht
  have hd:=BG.Ql hp hE.2.1 hD.1 hxp (hTC ht)
  exact hxM (BG.Ql hp hE.1 hM.1 hx ((Q3 x).mp hd.1))
 have hf':=hfree _ hxt (by rw[hxp];exact El _)
 exact Qey hp hE.1 hM hC (Qa7 hp hE hM hC) hx hf hf'
lemma Qfl [Finite P] [M.Normal] (h:M≤B) (hc:Aa B=p*Aa M):
  Aa (B.map (Af M))=p:=by
 apply B2 (AO (α:=M))
 rw[←QaC,Eg,E4.mpr h,hc]
end Above30
open Above30
theorem QeF [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hS:Qo p P) (hSA:Qo p (MulAut P)) (hBA:QbD p (MulAut P)):
  Qa2 p P:=by
 intro M hM hC
 have:M.Normal:=hM.2
 obtain⟨T,hMT,hT,_,hfree⟩:=Qcv hp hE hM hC
 refine⟨T,⟨hMT,hT⟩,?_⟩
 rintro H ⟨hMH,hH⟩
 apply AH _ (hT.trans hH.symm).le
 intro x hx
 by_contra hxt
 have hxp:x^p∈M:=by
  let K:=H.map (Af M)
  let w:K:=⟨Af M x,⟨x,hx,rfl⟩⟩
  have hw:w^p=1:=by rw[←Qfl hMH hH];exact BD
  apply(Ai _).mp
  change Af M (x^p)=1
  rw[AE]
  exact Aj Az hw
 obtain⟨m,hm,hxm⟩:=hfree x hxt hxp 1 M.one_mem (FI x)
 have hout:x*m∉T:=fun h=>hxt ((T.mul_mem_cancel_right (hMT hm)).mp h)
 exact Qd0 hp hE hEA hS hSA hBA hM hC hxm (fun h=>hout (hMT h))
  (hfree _ hout (by rw[hxm];exact M.one_mem))
end Proved_uniq_above
section Proved_normal_max_unique
namespace Unique30
open scoped commutatorElement
variable {p:ℕ} {P:Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa P),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd hp.one_lt (hk▸H.card_le_card_group)
variable {N L K M B R J:Subgroup P}
lemma Qfv [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : M.Normal) (hn : N.Normal) (hlt : M < N) :
    ∃ x : P, let J := At x ⊔ M
             M < J ∧ J ≤ N ∧ J.Normal ∧ Aa J = Aa M * p ∧
               ⁅(⊤ : Subgroup P), J⁆ ≤ M ∧ ∀ y ∈ J, y ^ p ∈ M := by
  let f := Af M
  have hk : f.ker = M := BM _
  have hn' : N.map f ≠ ⊥ := by
    rw [Ne, Dt, hk]
    exact hlt.not_ge
  obtain ⟨_, ⟨x,hx,rfl⟩, hxc, ho⟩ :=
    BG.Qdl hp (hP.to_quotient M) (hn.map f (Al M)) hn'
  let J := At x ⊔ M
  have hmj : M ≤ J := Bc
  have hi : M.relIndex J = p := by
    have h := Fs (At x) f
    rw [hk, EY, AZ, ho] at h
    exact (CY _ _).trans h
  have hc : J.map f = At (f x) := by
    rw [show J = At x ⊔ M from rfl, KI, EY,
      (Dt M).mpr hk.ge, sup_bot_eq]
  have hcomm : ⁅(⊤ : Subgroup P), J⁆ ≤ M := by
    apply DD.mpr
    intro g _ y hy
    have hy' : f y ∈ Ae (P ⧸ M) :=
      (hc.le.trans (Ba.mpr hxc)) (CE f hy)
    rw [← hk, Au, CA, AJ]
    exact Ah.mp hy' _
  refine ⟨x, ⟨hmj, fun h => hp.ne_one (hi.symm.trans (CK.mpr h))⟩,
    BE (Ba.mpr hx) hlt.le, C5.mp (hcomm.trans hmj),
    ?_, hcomm, ?_⟩
  · simpa only [I1, hi] using
      (DO ⊥ M J bot_le hmj).symm
  · intro y hy
    rw [← hk, Au, AE]
    exact AS.mp
      ((CH (hc.le (CE f hy))).trans ho.dvd)
section Plane
variable {W V:Type} [Group W] [Group V]
instance [Finite W] [Finite V] (ρ:W→*MulAut V)
  (β γ:W→W→ZMod p) (t:V):Finite (BG.Qav ρ β γ t):=by
 unfold BG.Qav
 infer_instance
section Regular
variable [Fintype W] {r h j:ℕ} {D:BG.Qv W p r h} {B:BG.Qv W p h j}
 {ρ:W→*MulAut V} {β:W→W→ZMod p}
structure Resolution (ρ:W→*MulAut V) (D:BG.Qv W p r h) (B:BG.Qv W p h j)
  (ι:V→W→BG.Col p r):Prop extends BG.ComplexPair D B where
 exactB: ∀v,BG.Qm B v=0→ ∃u,BG.Qm D u=v
 exactD: ∀u,BG.Qm D u=0↔ ∃l,ι l=u
 inj:Ap ι
 mul: ∀u v t,ι (u*v) t=ι u t+ι v t
 equivariant: ∀x u t,ι (ρ x u) t=ι u (t*x)
section Orbit
variable [Fact p.Prime] {U:Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
lemma QdL (hW:IsPGroup p W) (T:W→U→ₗ[ZMod p] U)
  (unit: ∀u,T 1 u=u) (prod: ∀x y u,T (x*y) u=T x (T y u)):
  ∃(r:ℕ) (E:U→ₗ[ZMod p] (W→BG.Col p r)),Ap E∧
   (∀x u t,E (T x u) t=E u (t*x))∧
   ∀c,(fun _:W=>c)∈AL E:=by
 let F:Submodule (ZMod p) U:={
  carrier:={u| ∀x,T x u=u}
  zero_mem':=fun x=>Du _
  add_mem':=fun {u v} hu hv x=>by rw[BW,hu x,hv x]
  smul_mem':=fun c u hu x=>by rw[Cy,hu x]}
 let r:=BP (ZMod p) F
 let b:F≃ₗ[ZMod p] BG.Col p r:=(D0 (ZMod p) F).equivFun
 obtain⟨π,hπ⟩:=b.toLinearMap.exists_extend
 have hres (v:F):π v=b v:=Aw hπ v
 let E:U→ₗ[ZMod p] (W→BG.Col p r):=Ho (fun x=>π.comp (T x))
 have eq (x u t):E (T x u) t=E u (t*x):=Aj π (prod t x u).symm
 refine⟨r,E,Ew.mp ?_,eq,?_⟩
 ·apply BG.Qae hW T unit prod
  ·intro x u hu
   refine Bf.mpr (Bi fun t=>?_)
   rw[eq,Bf.mp hu,CF,CF]
  ·intro u hu hfix
   have h:π (T 1 u)=0:=AW (Bf.mp hu) 1
   rw[unit] at h
   have h':b ⟨u,hfix⟩=0:=(hres ⟨u,hfix⟩).symm.trans h
   exact Aj Az (b.injective (h'.trans (Du b).symm))
 ·intro c
  obtain⟨v,rfl⟩:=b.surjective c
  refine⟨v,Bi fun x=>?_⟩
  change π (T x v)=b v
  rw[v.property x,hres]
lemma QbZ (hW:IsPGroup p W) (T:W→U→+U)
  (unit: ∀u,T 1 u=u) (prod: ∀x y u,T (x*y) u=T x (T y u)):
  ∃(r h j:ℕ) (D:BG.Qv W p r h) (B:BG.Qv W p h j) (I:U→+(W→BG.Col p r)),
   BG.ComplexPair D B∧(∀v,BG.Qm B v=0→ ∃u,BG.Qm D u=v)∧
   (∀u,BG.Qm D u=0↔ ∃l,I l=u)∧Ap I∧
   ∀x u t,I (T x u) t=I u (t*x):=by
 obtain⟨r,I,hi,heq,hconst⟩:=QdL hW
  (fun x=>(T x).toZModLinearMap p) unit prod
 obtain⟨h,F,hf,hfe,hfc⟩:=BG.Qak hW (AL I) (by
  rintro x _ ⟨u,rfl⟩
  exact⟨T x u,Bi (heq x u)⟩)
 obtain⟨j,G,hg,hge,_⟩:=BG.Qak hW (AL F) (by
  rintro x _ ⟨u,rfl⟩
  exact⟨BG.Qr p r x u,Bi (hfe x u)⟩)
 obtain⟨D,hd⟩:=BG.QdF F hfe
 obtain⟨B,hb⟩:=BG.QdF G hge
 refine⟨r,h,j,D,B,I.toAddMonoidHom,⟨?_,?_,?_⟩,?_,?_,hi,heq⟩
 ·intro s
  exact AW ((hd _).trans ((hf _).mpr (hconst s))) 1
 ·intro s
  exact AW ((hb _).trans ((hg _).mpr (hfc s))) 1
 ·intro u
  rw[hd,hb,hg]
  exact⟨u,rfl⟩
 ·intro v hv
  rw[hb,hg] at hv
  obtain⟨u,rfl⟩:=hv
  exact⟨u,hd u⟩
 ·intro u
  rw[hd,hf]
  rfl
end Orbit
lemma QgK [Finite V] (hp:p.Prime) (hW:IsPGroup p W)
  (hc: ∀u v:V,u*v=v*u) (he: ∀u:V,u^p=1) (ρ:W→*MulAut V):
  ∃(r h j:ℕ) (D:BG.Qv W p r h) (B:BG.Qv W p h j) (ι:V→W→BG.Col p r),
   Resolution ρ D B ι:=by
 have:Fact p.Prime:=⟨hp⟩
 let _:CommGroup V:={(inferInstance:Group V) with mul_comm:=hc}
 let _:Module (ZMod p) (Additive V):=B6 (n:=p) (fun v=>by
  apply DM.injective
  rw[HK,he];rfl)
 let T (x:W):=Eu (ρ x).toMonoidHom
 have unit (u:Additive V):T 1 u=u:=by
  change AR (ρ 1 u.toMul)=u
  rw[AB];rfl
 have prod (x y:W) (u:Additive V):T (x*y) u=T x (T y u):=by
  change AR (ρ (x*y) u.toMul)=_
  rw[Ag];rfl
 obtain⟨r,h,j,D,B,I,pair,eb,ed,hi,heq⟩:=QbZ hW T unit prod
 refine⟨r,h,j,D,B,fun v=>I (AR v),⟨pair,eb,?_,
  hi.comp AR.injective,?_,?_⟩⟩
 ·exact ed
 ·exact fun u v t=>AW (BW I (AR u) (AR v)) t
 ·exact fun x u t=>heq x (AR u) t
variable {ι:V→W→BG.Col p r}
lemma Resolution.Qjv (R:Resolution ρ D B ι) (l:V) (t:W):BG.Qm D (ι l) t=0:=
 AW ((R.exactD (ι l)).mpr ⟨l,rfl⟩) t
lemma Resolution.Qjw [NeZero p] (R:Resolution ρ D B ι)
  (v:V) (a:ZMod p) (t:W):ι (v^a.val) t=a•ι v t:=by
 have h (n:ℕ):ι (v^n) t=(n:ZMod p)•ι v t:=by
  induction n with
  |zero=>
   have h:=R.mul (1:V) 1 t
   simp only[one_mul] at h
   simp[show ι 1 t=0 from (add_eq_left.mp h.symm)]
  |succ n ih=>rw[pow_succ,R.mul,ih,Nat.cast_succ,add_smul,one_smul]
 rw[h,ZMod.natCast_zmod_val]
lemma QhC (hp:p.Prime) (hW:IsPGroup p W)
  (hc:BG.ComplexPair D B) (hβ:BG.Qd β):
  BG.QB β D B≤h∧(BG.QB β D B=h→
   ∀s,(fun _:W=>s)∈AL (BG.Qw B)→
    ∃c,BG.Qc β D B c=s):=by
 have:Fact p.Prime:=⟨hp⟩
 let U:=AL (BG.Qc β D B)
 let F:=BG.Qw B
 let f:=(BG.Qc β D B).rangeRestrict
 obtain⟨σ,hσ⟩:=f.exists_rightInverse_of_surjective
  (BG.Qc β D B).range_rangeRestrict
 have hs (c):BG.Qc β D B (σ c)=c.val:=
  Aj Az (Aw hσ c)
 let lift (u:W→U):=fun x=>σ (u x)
 let pair (u:W→U):BJ F×AL F:=
  (⟨BG.Qm D (lift u),hc.zero _⟩,⟨BG.Qm B (BG.Q7 β D (lift u)),_,rfl⟩)
 have de (u:W→U):
   BG.Q7 β B (pair u).1.val+(pair u).2.val=BG.QD β D B (lift u):=
  BG.Qc2 hc hβ _
 have inj:Ap pair:=by
  intro u v e
  apply BG.QM hW σ hs
  change BG.QD β D B (lift u)=BG.QD β D B (lift v)
  rw[←de, ←de,e]
 have card1:Aa (W→U)=(p^BG.QB β D B)^Aa W:=by
  rw[Ci,Bd (K:=ZMod p),Bj]
  rfl
 have card2:Aa (BJ F×AL F)=
   (p^h)^Aa W:=by
  rw[Bh,BU]
  conv_lhs=>rhs;rw[Bd (K:=ZMod p)]
  rw[Bd (K:=ZMod p), ←Dr,F.finrank_range_add_finrank_ker,
   ←Bd (K:=ZMod p)]
  simp only[BG.Col,Ci,Eh,Bj]
 constructor
 ·have bound:=Ar pair inj
  rw[card1,card2,Hu AO.ne',
   DW hp.one_lt] at bound
  exact bound
 intro eq s hmem
 have sur:=((BF pair).mpr
  ⟨inj,by rw[card1,card2,eq]⟩).2
 obtain⟨u,hu⟩:=sur (0,⟨_,hmem⟩)
 have h:=de u
 rw[hu] at h
 change BG.Q7 β B 0+(fun _=>s)=BG.QD β D B (lift u) at h
 have hz:BG.Q7 β B 0=0:=by ext;simp[BG.Q7]
 rw[hz,Db] at h
 have eu:(fun _:W=>u 1)=u:=by
  have fix (x:W):(fun y=>u (y*x))=u:=by
   apply BG.QM hW σ hs
   funext t
   change BG.QD β D B (fun z=>σ (u (z*x))) t=BG.QD β D B (lift u) t
   rw[←h]
   simpa only[lift,BG.QD,Ak] using AW h.symm (t*x)
  funext x
  have e:u (1*x)=u 1:=AW (fix x) 1
  simpa using e.symm
 rw[←eu] at h
 change (fun _:W=>s)=BG.QD β D B (fun _=>σ (u 1)) at h
 rw[BG.QaV] at h
 exact⟨_,AW h.symm 1⟩
variable {γ:W→W→ZMod p}
lemma Qf6 (R:Resolution ρ D B ι) (hβ:BG.Qd β) (hγ:BG.Qd γ)
  (s d:BG.Col p r) (hz:BG.Qc β D B s+BG.Qc γ D B d=0)
  (b:BG.Col p h):
  ∃u, ∀t,BG.Qm D u t=BG.Qj β D s t+BG.Qj γ D d t+b:=by
 have he:BG.Qm B (fun t=>BG.Qj β D s t+BG.Qj γ D d t+b)=0:=by
  funext t
  have e1:=AW (BG.QR R.toComplexPair hβ s) t
  have e2:=AW (BG.QR R.toComplexPair hγ d) t
  simp only[BG.Qm] at e1 e2
  simp only[BG.Qm,BW,AP,R.augB,Ca,e1,e2,
   hz,CF]
 obtain⟨u,hu⟩:=R.exactB _ he
 exact⟨u,AW hu⟩
lemma Qdp [NeZero p] (R:Resolution ρ D B ι)
  (hβ:BG.Qd β) (hγ:BG.Qd γ) (v:V) (d:BG.Col p r)
  (hd: ∀t,ι v t=d) (s:BG.Col p r) (b:BG.Col p h) (u:W→BG.Col p r)
  (hu: ∀t,BG.Qm D u t=BG.Qj β D s t+BG.Qj γ D d t+b):
  ∃z:BG.Qav ρ β γ v,(∀t,ι z.val.1 t=s)∧
   ∀x t,ι (z.val.2 x) t=β t x•s+γ t x•d- (u (t*x) -u t):=by
 let f (x t:W):=β t x•s+γ t x•d- (u (t*x) -u t)
 have hs:BG.Qm D (fun _=>s)=0:=Bi fun _=>R.augD s
 obtain⟨l,hl⟩:=(R.exactD _).mp hs
 have hker (x:W):BG.Qm D (f x)=0:=by
  funext t
  change BG.Qm D (f x) t=0
  calc
   _=BG.Qm D (fun z=>β z x•s) t+BG.Qm D (fun z=>γ z x•d) t-
     (BG.Qm D u (t*x) -BG.Qm D u t):=by
    simp only[BG.Qm,f,BW,EB,AP,Bu,
     Ak]
   _=0:=by
    rw[BG.QC R.toComplexPair hβ,BG.QC R.toComplexPair hγ,hu,hu]
    abel
 choose g hg using fun x=>(R.exactD _).mp (hker x)
 refine⟨⟨(l,g),?_,?_,?_⟩,AW hl,fun x=>AW (hg x)⟩
 ·intro x
  exact R.inj (Bi fun t=>by rw[R.equivariant,hl])
 ·apply R.inj
  funext t
  have h:=R.mul (1:V) 1 t
  simp only[AK] at h
  simpa[hg,f,(hβ.1 t).2,(hγ.1 t).2] using(DV.mp h.symm).symm
 ·intro x y
  apply R.inj
  funext t
  rw[R.mul,R.mul,R.mul,R.equivariant,R.Qjw,R.Qjw,hl,hd,hg,hg,hg]
  have e1:β t x•s+β (t*x) y•s=β x y•s+β t (x*y)•s:=by
   rw[←Cx, ←Cx,hβ.2]
  have e2:γ t x•d+γ (t*x) y•d=γ x y•d+γ t (x*y)•d:=by
   rw[←Cx, ←Cx,hγ.2]
  dsimp only[f]
  rw[Ak,FH.mpr e1,FH.mpr e2]
  abel
lemma Qhb [Finite V] [NeZero p] (R:Resolution ρ D B ι)
  (hβ:BG.Qd β) (hγ:BG.Qd γ) (v:V) (d:BG.Col p r)
  (hd: ∀t,ι v t=d) (a:BG.Col p r) (ha:BG.Qc β D B a+BG.Qc γ D B d=0):
  Aa (BJ (BG.Qc β D B)) * (p^h*Aa V)≤
   Aa (BG.Qav ρ β γ v) *p^r:=by
 let S:=BJ (BG.Qc β D B)
 let X:=S×BG.Col p h×V
 have hzero (s:S):BG.Qc β D B (a+s.val)+BG.Qc γ D B d=0:=by
  rw[BW,Bf.mp s.property,Ca,ha]
 choose w hw using fun s:S=>Qf6 R hβ hγ _ _ (hzero s)
 let u (x:X) (t:W):=w x.1 x.2.1 t+ι x.2.2 t
 have hu (x:X) (t:W):BG.Qm D (u x) t=
   BG.Qj β D (a+x.1.val) t+BG.Qj γ D d t+x.2.1:=by
  have hz:=R.Qjv x.2.2 t
  simp only[BG.Qm] at hz
  simpa only[BG.Qm,u,BW,AP,hz,Ca] using hw x.1 x.2.1 t
 choose z hs hf using fun x:X=>
  Qdp R hβ hγ v d hd (a+x.1.val) x.2.1 (u x) (hu x)
 let F (x:X):BG.Qav ρ β γ v×BG.Col p r:=(z x,u x 1)
 have inj:Ap F:=by
  rintro⟨s,b,l⟩ ⟨s',b',l'⟩ he
  obtain⟨hz,h1⟩:=FL he
  have hss:s=s':=Ad (by
   have hh:=hs (s,b,l) 1
   rw[hz,hs] at hh
   exact CW hh.symm)
  subst s'
  have heq (t:W):u (s,b,l) t=u (s,b',l') t:=by
   have hh:=hf (s,b,l) t 1
   rw[hz,hf,h1,AK] at hh
   exact(Hb.mp (GN.mp hh)).symm
  have hb:b=b':=by
   have hh:=hu (s,b,l) 1
   rw[Bi heq,hu] at hh
   exact(CW hh).symm
  subst b'
  have hl:l=l':=R.inj (Bi fun t=>CW (heq t))
  rw[hl]
 have hcard:=Ar F inj
 simpa only[X,S,BG.Col,Bh,Ci,Eh,Bj] using hcard
lemma Qi7 [Finite V] (hp:p.Prime) (R:Resolution ρ D B ι)
  (hβ:BG.Qd β) (hγ:BG.Qd γ) (v:V) (d:BG.Col p r)
  (hd: ∀t,ι v t=d) (a:BG.Col p r) (ha:BG.Qc β D B a+BG.Qc γ D B d=0):
  Aa V*p^h≤Aa (BG.Qav ρ β γ v) *p^BG.QB β D B:=by
 have:Fact p.Prime:=⟨hp⟩
 have hn:=(BG.Qc β D B).finrank_range_add_finrank_ker
 rw[show BP (ZMod p) (BG.Col p r)=r by simp[BG.Col]] at hn
 change BG.QB β D B+_=r at hn
 let k:=BP (ZMod p) (BJ (BG.Qc β D B))
 have hle:=Qhb R hβ hγ v d hd a ha
 rw[Bd (K:=ZMod p),Bj,
  show p^r=p^BG.QB β D B*p^k by rw[←Dr,hn]] at hle
 apply Bl _ (EP hp.pos k)
 rw[Ak (Aa (BG.Qav ρ β γ v)),BU _ (p^k),BU (Aa V)]
 exact hle
end Regular
lemma Qi8 [Finite P] [L.Normal] {H:Subgroup P} (hp:p.Prime)
  (he:Qa p L) (lh:L≤H) (hj:H≤J) (hjk:J⊔K=N)
  (q:P→*W) (sur:Av q) (hker: ∀x∈N,q x=1)
  (ρ:W→*MulAut L) (hρ: ∀x,ρ (q x)=AN x)
  {β γ:W→W→ZMod p} {b g:P→ZMod p}
  (hb:BG.Coordinates J K q β b) (hg:BG.Coordinates K J q γ g)
  {T:Type} (t:T→L) (hi:Ap t)
  (ht: ∀u x,ρ x (t u)=t u) (hz: ∀u x,x∈H→t u^(g x).val=1):
  Aa (Σu,BG.Qav ρ β γ (t u))≤Aa (BG.Qg N L H lh):=by
 classical
 have:Fact p.Prime:=⟨hp⟩
 have:Fact (1<p):=⟨hp.one_lt⟩
 let:CommGroup L:={(inferInstance:Group L) with
  mul_comm:=fun a d=>Ad (he.1 _ a.property _ d.property)}
 have exp (a:L):a^p=1:=Ad (by rw[Eb];exact he.2 _ a.property)
 have cent (a:L) (ha: ∀x,ρ x a=a):a.val∈Ae P:=by
  apply Ah.mpr
  intro x
  have e:=ha (q x)
  rw[hρ] at e
  exact An.mp (Aj Az e)
 let D:= Σu,BG.Qav ρ β γ (t u)
 let c (w:D) (x:P):=w.2.val.1^(b x).val*t w.1^(g x).val*w.2.val.2 (q x)
 have cn (w:D) (x) (hx:x∈N):
   c w x=w.2.val.1^(b x).val*t w.1^(g x).val:=by
  simp only[c,hker x hx,w.2.property.2.1,AD]
 have ex (w:D): ∃a:BG.Qg N L H lh, ∀x,a.val x=(c w x).val*x:=by
  apply BG.Qbp lh (c w)
  ·intro x hx
   have h:=hj hx
   rw[cn w x (hjk.le (Co h)),hb.zero x h,EQ,Cc,
    AK,hz _ _ hx]
  ·intro x hx
   rw[cn w x hx]
   apply cent
   intro y
   rw[Ag,AE,AE,w.2.property.1,ht]
  ·intro x y
   have hw:=w.2.property.2.2 (q x) (q y)
   simp only[c, ←hρ,hb.factor,hg.factor,BG.QO (exp _),Ag,AE,
    w.2.property.1,ht]
   calc
    _=w.2.val.1^(b x).val*t w.1^(g x).val*
      (w.2.val.1^(b y).val*t w.1^(g y).val) *
      (w.2.val.1^(β (q x) (q y)).val*t w.1^(γ (q x) (q y)).val*
      w.2.val.2 (q x*q y)):=by ac_rfl
    _=_:=by rw[←hw,G9]
 choose a ha using ex
 apply Ar a
 intro w v e
 have ec (x):c w x=c v x:=by
  apply Ad
  apply Bg (b:=x)
  rw[←ha, ←ha,e]
 obtain⟨x,hx,ex⟩:=hg.unit
 obtain⟨y,hy,ey⟩:=hb.unit
 have hxN:=hjk.le (Co hx)
 have hyN:=hjk.le (Do hy)
 have eu:w.1=v.1:=by
  apply hi
  simpa only[cn w x hxN,cn v x hxN,hb.zero x hx,ex,EQ,Gi,
   Cc,BO,AK] using ec x
 have es:w.2.val.1=v.2.val.1:=by
  simpa only[cn w y hyN,cn v y hyN,hg.zero y hy,ey,EQ,Gi,
   Cc,BO,AD] using ec y
 have ef:w.2.val.2=v.2.val.2:=by
  funext z
  obtain⟨r,rfl⟩:=sur z
  have h:=ec r
  simp only[c,es,eu,FT] at h
  exact h
 obtain⟨u,w⟩:=w
 obtain⟨u',v⟩:=v
 change u=u' at eu
 subst u'
 exact Aj (KG u) (Ad (Bq es ef))
end Plane
lemma QbL [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn:N.Normal) {H:Subgroup P} (hh:H.Normal) (hlt:H<N):
  ∃J:Subgroup P,H≤J∧J.Normal∧J≤N∧J.relIndex N=p:=by
 let s:Set (Subgroup P):={J|H≤J∧J.Normal∧J<N}
 obtain⟨J,⟨hhj,hj,hjn⟩,hmax⟩:=s.toFinite.exists_maximal ⟨H,Bk,hh,hlt⟩
 obtain⟨x,hjx,hxn,hx,hi,_,_⟩:=Qfv hp hP hj hn hjn
 have heq:At x⊔J=N:=by
  by_contra hne
  exact hjx.not_ge (hmax ⟨hhj.trans hjx.le,hx,B1 hxn hne⟩ hjx.le)
 rw[heq] at hi
 exact⟨J,hhj,hj,hjn.le,Cq AO
  ((BG.Qq hjn.le).trans hi)⟩
lemma Qed [Finite P] (hp : p.Prime) (hP : IsPGroup p P)
    (hm : Qe p M) (hb : Qe p B) (hr : R ≤ B)
    (hc : R ≤ Am (↑(M ⊓ K) : Set P)) :
    Aa R ≤ Aa ↥(M ⊓ B) * K.relIndex M := by
  have hea : Qa p (R ⊔ (M ⊓ K)) := BG.Qfk
    ⟨fun x hx y hy => hb.1.1 x (hr hx) y (hr hy), fun x hx => hb.1.2 x (hr hx)⟩
    ⟨fun x hx y hy => hm.1.1 x hx.1 y hy.1, fun x hx => hm.1.2 x hx.1⟩ hc
  have h := (BG.Qb5 hp hP hea).trans hm.2.ge
  rw [BG.QbH hc, ← BG.Qs M K] at h
  rw [← BG.Qs R (M ⊓ K)]
  exact EX (BK (show R ⊓ (M ⊓ K) ≤ M ⊓ B from
    fun _ hy => ⟨hy.2.1, hr hy.1⟩)) (A8 h AO)
lemma Qck [Finite P] (hp : p.Prime) (hE : Qam p P)
    (hm : Qb p M) (hb : Qb p B) (hn : N.Normal)
    (hj : J.Normal) (hk : K.Normal) (hmj : M ≤ J) (hbk : B ≤ K)
    (hjk : J ⊔ K = N) (hij : J.relIndex N = p) (hik : K.relIndex N = p)
    (hc : M ⊓ B ≤ Am (N : Set P)) :
    QaN p P ≤ K.relIndex M := by
  have := hm.2
  have := hb.2
  let L := M ⊓ B
  have hbN : B ≤ N := hbk.trans (Bc.trans hjk.le)
  have he : Qa p L :=
    ⟨fun x hx y hy => hm.1.1.1 x hx.1 y hy.1, fun x hx => hm.1.1.2 x hx.1⟩
  have hs : ∀ z ∈ Ae P, z ^ p = 1 → z ∈ L := fun _ hz hz' =>
    ⟨BG.Ql hp hE.1 hm.1 hz' (DP _ hz),
      BG.Ql hp hE.1 hb.1 hz' (DP _ hz)⟩
  have hlj : L ≤ J := Bz.trans hmj
  have hlk : L ≤ K := CV.trans hbk
  have hu : Aa (BG.Qg N L J hlj) ≤ Aa L := by
    refine (BG.Qau hp hE hb.1 hbN (BG.Qn he hlj N)).trans
      (BK ?_)
    intro x hx
    refine ⟨BG.Ql hp hE.1 hm.1 (hb.1.1.2 x hx.1) ?_, hx.1⟩
    intro m hmem
    exact (An.mp (show x * m * x⁻¹ = m from
      hx.2.2.2 _ (hmj hmem))).symm
  let D := BG.Qg N L (J ⊓ K) (Hq hlj hlk)
  have hd : BG.Shifts p N L (J ⊓ K) D := BG.Qn he _ _
  have hlow := BG.Qa5 hp hE.1 hn hj hk inferInstance he hc hs hjk hij hik hlj hlk hu
  have hfix : B ⊓ D.comap Ac ≤ Am (↑(M ⊓ K) : Set P) := by
    intro x hx m hmem
    exact (An.mp (show x * m * x⁻¹ = m from
      hd.fixK _ hx.2 m ⟨hmj hmem.1, hmem.2⟩)).symm
  exact A8
    (hlow.trans ((BG.Qau hp hE hb.1 hbN hd).trans
      (Qed hp hE.1 hm.1 hb.1 Bz hfix))) AO
end Unique30
open Unique30
variable {p:ℕ} {P:Type} [Group P]
theorem QcD [Finite P] (hp:p.Prime) (hE:Qam p P) (hS:Qo p P)
  {M B:Subgroup P} (hM:Qb p M) (hB:Qb p B)
  (h:p<QaN p P∨M<Am (M:Set P)):B=M:=by
 have:=hM.2
 have:=hB.2
 by_contra hne
 have hbm: ¬B≤M:=fun hle=>
  hne (AH hle (hM.1.2.trans hB.1.2.symm).le)
 have hmb: ¬M≤B:=fun hle=>
  hne (AH hle (hB.1.2.trans hM.1.2.symm).le).symm
 have hc:M⊓B≤Am (↑(M⊔B):Set P):=by
  apply B4.mpr
  exact BE (fun _ hx _ hy=>hM.1.1.1 _ hy.1 _ hx)
   (fun _ hx _ hy=>hB.1.1.1 _ hy.2 _ hx)
 rcases h with hr|hC
 ·have hn:(M⊔B).Normal:=inferInstance
  obtain⟨J,hmj,hj,hjn,hij⟩:=QbL hp hE.1 hn hM.2
   ⟨BQ,fun h=>hbm (Bc.trans h)⟩
  obtain⟨K,hbk,hk,hkn,hik⟩:=QbL hp hE.1 hn hB.2
   ⟨Bc,fun h=>hmb (BQ.trans h)⟩
  have heq:=A1 (BE hjn hkn) (sup_le_sup hmj hbk)
  have bound:=Qck hp hE hM hB hn hj hk hmj hbk heq hij hik hc
  exact hr.not_ge (bound.trans ((Hw BQ
   (BG.Qgs K (M⊔B)).ne').trans hik.le))
 ·
  let C:=Am (M:Set P)
  let N:=C⊔B
  have hn:N.Normal:=inferInstance
  have hbc:B⊓C≤M:=fun x hx=>
   BG.Ql hp hE.1 hM.1 (hB.1.1.2 x hx.1) hx.2
  have hcN:C<N:=⟨BQ,fun h=>hbm
   (F7 (Hq Bk (Bc.trans h)) hbc)⟩
  have hmbN:M⊔B<N:=by
   refine⟨Dm hC.le _,fun h=>hC.not_ge ?_⟩
   intro x hx
   obtain⟨m,hm,b,hb,rfl⟩:=C2.mp (h (Co hx))
   have hbC:b∈C:=by simpa using C.mul_mem (C.inv_mem (hC.le hm)) hx
   exact M.mul_mem hm (hbc ⟨hb,hbC⟩)
  obtain⟨J,hcj,hj,hjn,hij⟩:=QbL hp hE.1 hn inferInstance hcN
  obtain⟨K,hmk,hk,hkn,hik⟩:=QbL hp hE.1 hn inferInstance hmbN
  have hbk:B≤K:=Bc.trans hmk
  have heq:=A1 (BE hjn hkn) (sup_le_sup hcj hbk)
  have hc':M⊓B≤Am (N:Set P):=by
   apply B4.mpr
   exact BE (DQ Bz) (Bc.trans (B4.mp hc))
  have bound:=Qck hp hE hM hB hn hj hk (hC.le.trans hcj) hbk heq hij hik hc'
  rw[CK.mpr (show M≤K from BQ.trans hmk)] at bound
  exact(BG.QdD hp hE).not_ge bound
end Proved_normal_max_unique
section Proved_rank_strict_of_abelian_factor
namespace StrictLift
variable {p:ℕ} {P Q:Type} [Group P] [Group Q]
lemma Qdr [Finite P] (hp:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa P),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd hp.one_lt (hk▸H.card_le_card_group)
lemma QgM (e:P≃*Q):
  {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}⊆
   {k:ℕ| ∃H:Subgroup Q,Qa p H∧Aa H=p^k}:=by
 rintro k ⟨H,hH,hc⟩
 exact⟨H.map e.toMonoidHom,RankLift.Qe7 _ hH,by
  rw[Bs e.injective];exact hc⟩
lemma QeK (e:P≃*Q):Qu p P=Qu p Q:=by
 unfold Qu
 rw[Gq (QgM e) (QgM e.symm)]
lemma QhM {M:Subgroup P} {N:Subgroup Q} (hM:Qa p M) (hN:Qa p N):
  Qa p (M.prod N):=by
 exact⟨fun x hx y hy=>Bq (hM.1 _ hx.1 _ hy.1) (hN.1 _ hx.2 _ hy.2),
  fun x hx=>Bq (by simpa using hM.2 _ hx.1) (by simpa using hN.2 _ hx.2)⟩
lemma QhL [Finite P] [Finite Q] (hp:p.Prime):
  Qu p (P×Q)=Qu p P+Qu p Q:=by
 obtain⟨M,hM⟩:=RankLift.QZ (P:=P) hp
 obtain⟨N,hN⟩:=RankLift.QZ (P:=Q) hp
 obtain⟨T,hT⟩:=RankLift.QZ (P:=P×Q) hp
 have size:Aa (M.prod N)=p^(Qu p P+Qu p Q):=by
  rw[A3 (M.prodEquiv N).toEquiv,Bh,hM.2,hN.2,Dr]
 refine A1 ?_ (Gy (Qdr (P:=P×Q) hp)
  ⟨M.prod N,QhM hM.1 hN.1,size⟩)
 apply(EZ hp.one_lt).mp
 rw[←hT.2,Dr]
 have hle:T≤(T.map (DB P Q)).prod (T.map (Ep P Q)):=
  fun x hx=>⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
 refine(BK hle).trans ?_
 rw[A3 (Kz _ _).toEquiv,Bh]
 exact EX (RankLift.Qay hp (RankLift.Qe7 _ hT.1)) (RankLift.Qay hp (RankLift.Qe7 _ hT.1))
variable {M N K L:Subgroup P}
lemma QbW [Fact p.Prime] {G:Type} [Group G] {f:G→*BG.Cp p}
  (h:f≠1):Av f:=by
 obtain⟨x,hx⟩: ∃x,f x≠1:=by
  by_contra! hh
  exact h (A7 hh)
 intro y
 obtain⟨m,hm⟩:=A2.mp
  (Be (show Aa (BG.Cp p)=p from Bj _) hx (g':=y))
 exact⟨x^m,by rw[Cg,hm]⟩
lemma Qf8 [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  [N.Normal] [L.Normal] (hlt:L<N):
  ∃f:N→*BG.Cp p,Av f∧(∀x:N,x.val∈L→f x=1)∧
   (∀g:P, ∀x:N,f (AN g x)=f x):=by
 have:Fact p.Prime:=⟨hp⟩
 let A:Subgroup (N→*BG.Cp p):=
  {carrier:={f| ∀x:N,x.val∈L→f x=1}
   one_mem':=fun _ _=>rfl
   mul_mem':=by intro f g hf hg x hx;rw[B8,hf x hx,hg x hx,AK]
   inv_mem':=by intro f hf x hx;rw[Dc,hf x hx,DJ]}
 have:Finite (N→*BG.Cp p):=
  BH (fun f:N→*BG.Cp p=>(f:N→BG.Cp p)) Cu
 have:Nontrivial (N⧸L.subgroupOf N):=AI.mp fun h=>
  hlt.not_ge (subgroupOf_eq_top.mp (AQ _ h))
 have hc:Aa (BG.Cp p)=p:=Bj _
 obtain⟨v,hv⟩:=CenterElem.QI ((hP.to_subgroup N).to_quotient (L.subgroupOf N)) hc
 let u:=v.comp (Af (L.subgroupOf N))
 have hu:u∈A:=by
  intro x hx
  change v (Ea x)=1
  rw[(Ai x).mpr (show x∈L.subgroupOf N from hx),AB]
 have:Nontrivial A:=by
  obtain⟨y,hy⟩:=D3 (1:BG.Cp p)
  obtain⟨x,rfl⟩:=(hv.comp (Al (L.subgroupOf N))) y
  exact⟨⟨u,hu⟩,1,fun h=>hy (Aj (fun f:A=>f.val x) h)⟩
 have ha:IsPGroup p A:=by
  intro f
  refine⟨1,Ad (A7 fun x=>?_)⟩
  change (f.val^p^1) x=1
  rw[BO,CP]
  simpa only[hc] using(show f.val x^Aa (BG.Cp p)=1 from BD)
 obtain⟨n,hn,hcard⟩:=ha.nontrivial_iff_card.mp inferInstance
 let:MulAction P A:=
  {smul:=fun g f=>⟨f.val.comp (AN (H:=N) g⁻¹).toMonoidHom,
    fun x hx=>f.property (AN g⁻¹ x)
     (Hi inferInstance _ hx g⁻¹)⟩
   one_smul:=by
    intro f
    exact Ad (A7 fun x=>Aj f.val
     (show AN (1:P)⁻¹ x=x by simp))
   mul_smul:=by
    intro g h f
    exact Ad (A7 fun x=>Aj f.val
     (show AN (g*h)⁻¹ x=AN h⁻¹ (AN g⁻¹ x)
      by rw[Ct,Ag,Aq]))}
 obtain⟨f,hf,hne⟩:=hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
  (hcard.symm▸Cf p hn.ne') (a:=1) (fun _=>Ad (A7 fun _=>rfl))
 refine⟨f.val,QbW (fun h=>hne (Ad h.symm)),f.property,?_⟩
 intro g x
 have eq:f.val (AN (g⁻¹)⁻¹ x)=f.val x:=
  Aj (fun u:A=>u.val x) (hf g⁻¹)
 rwa[CT] at eq
variable {W V:Type} [Group W] [Group V] {e:ℕ}
lemma QgN [Fact p.Prime] {A:Type} [CommGroup A]
  (i:V→*A) (hi:Ap i) (f:A→*BG.Cp p)
  (hk: ∀a,f a=1↔ ∃u,i u=a) (v:A) (hv:(f v).toAdd=1) (hpv:v^p=1)
  (ρ:W→*MulAut V) (π:W→*MulAut A)
  (he: ∀x u,i (ρ x u)=π x (i u)) (hf: ∀x a,f (π x a)=f a)
  (hfix: ∀a,(∀x,π x a=a)→f a=1)
  (α:W→W→A) (β:W→W→ZMod p)
  (hα: ∀x y z,α x y*α (x*y) z=π x (α y z) *α x (y*z))
  (hβ:BG.Qd β) (hfβ: ∀x y,(f (α x y)).toAdd=β x y):
  RankLift.QaP ρ β:=by
 have hexc (x:W): ∃c,i c*v=π x v:=by
  obtain⟨c,hc⟩:=(hk (π x v/v)).mp (by rw[C8,hf,ER])
  exact⟨c,by rw[hc,DI]⟩
 choose c hc using hexc
 have hexa (x y:W): ∃a,i a*v^(β x y).val=α x y:=by
  have hz:f (α x y/v^(β x y).val)=1:=by
   rw[C8,AE,Fy]
   apply KA
   rw[hfβ,toAdd_pow,hv,nsmul_eq_mul,AD,DN]
  obtain⟨a,ha⟩:=(hk _).mp hz
  exact⟨a,by rw[ha,DI]⟩
 choose a ha using hexa
 refine⟨c,a,?_,?_,?_⟩
 ·intro x y
  apply hi
  apply Bg (b:=v)
  rw[hc,Ag π,Aq, ←hc y,Ag, ←hc x,Ag i,he]
  ac_rfl
 ·rintro⟨u,hu⟩
  have hz:f (v/i u)=1:=hfix _ (fun x=>by
   rw[C8, ←hc, ←he, ←hu,Ag,Hv])
  rw[C8,(hk _).mpr ⟨u,rfl⟩,Jx] at hz
  rw[hz,toAdd_one] at hv
  exact zero_ne_one hv
 ·intro x y z
  apply hi
  have hsc:=Aj (fun t:ZMod p=>v^t.val) (hβ.2 x y z)
  rw[BG.QO hpv,BG.QO hpv] at hsc
  have h:=hα x y z
  rw[←ha, ←ha, ←ha, ←ha,Ag,AE, ←hc,HU] at h
  rw[Ag,Ag,Ag,he,AE]
  apply Bg (b:=v^(β x y).val*v^(β (x*y) z).val)
  have shuffle (a b c d e:A):a* (b*c) * (d*e)=a*d*b* (c*e):=by ac_rfl
  exact(show _=i (a x y) *v^(β x y).val*
   (i (a (x*y) z) *v^(β (x*y) z).val) by ac_rfl).trans
   (h.trans (by rw[hsc];exact shuffle _ _ _ _ _))
section Regular
variable [Fintype W] {r h j:ℕ} {D:BG.Qv W p r h} {B:BG.Qv W p h j}
 {ρ:W→*MulAut V} {β:W→W→ZMod p}
structure Resolution (ρ:W→*MulAut V) (D:BG.Qv W p r h) (B:BG.Qv W p h j)
  (ι:V→W→BG.Col p r):Prop extends BG.ComplexPair D B where
 constants: ∀z, ∃v,BG.Qm B v=fun _=>z
 exactB: ∀v,BG.Qm B v=0→ ∃u,BG.Qm D u=v
 exactD: ∀u,BG.Qm D u=0↔ ∃l,ι l=u
 inj:Ap ι
 mul: ∀u v t,ι (u*v) t=ι u t+ι v t
 equivariant: ∀x u t,ι (ρ x u) t=ι u (t*x)
section Linear
variable {k X Y Z:Type} [Field k] [AddCommGroup X] [Module k X]
 [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
 [Finite X] [Finite Y]
lemma QhK (D:X→ₗ[k] Y) (B:Y→ₗ[k] Z) (C:X→ₗ[k] Z)
  (hi:Ap C) (hzero: ∀x,B (D x)=0)
  (hl: ∀x,D x=0→C x∈AL B):
  BP k X≤BP k Y∧
   (BP k X=BP k Y→
    (∀y,B y=0→ ∃x,D x=y)∧(∀x,C x∈AL B→D x=0)):=by
 let T:=C.comp (BJ D).subtype
 have ht:AL T≤AL B:=by
  rintro _ ⟨x,rfl⟩
  exact hl _ x.property
 have hd:AL D≤BJ B:=by
  rintro _ ⟨x,rfl⟩
  exact hzero x
 have eq:=Jv (f:=T) (hi.comp Ki)
 have h₁:=FQ ht
 have h₂:=FQ hd
 have h₃:=D.finrank_range_add_finrank_ker
 have h₄:=B.finrank_range_add_finrank_ker
 refine⟨by omega,fun he=>?_⟩
 have et:=EJ ht (by omega)
 have ed:=EJ hd (by omega)
 constructor
 ·intro y hy
  change y∈AL D
  rw[ed]
  exact hy
 ·intro x hx
  rw[←et] at hx
  obtain⟨u,hu⟩:=hx
  rw[←show u.val=x from hi hu]
  exact u.property
end Linear
noncomputable def Qax (β:W→W→ZMod p) (D:BG.Qv W p r h)
  (B:BG.Qv W p h j):(W→BG.Col p r)→ₗ[ZMod p] (W→BG.Col p j) where
 toFun u t:= ∑b, ∑a,β a b•B b (D a (u (a*(b*t))))
 map_add':=by intro x y;funext t;simp[smul_add,AP]
 map_smul':=by
  intro c x
  funext t
  simp only[FU,Cy,F0,Dd]
  exact EC rfl fun b _=>EC rfl fun a _=>JE _ _ _
lemma Qe4 (hc:BG.ComplexPair D B) (hβ:BG.Qd β) (u:W→BG.Col p r):
  Qax β D B u=BG.Q7 β B (BG.Qm D u)+BG.Qm B (BG.Q7 β D u):=by
 funext t
 have hz:=AW (hc.zero (fun a=>β a t•u (a*t))) 1
 simp only[BG.Qm,AD,F8,Cy,CF,Ak] at hz
 rw[Ge, ←sub_zero (_+_), ←hz]
 simp only[Qax,FZ,GQ,BG.Q7,BG.Qm,
  F8,Cy,Dd, ←AP, ←Bu,
  ←Cx, ←sub_smul, ←hβ.2,Et]
omit [Fintype W] in
lemma Qdf [Fact p.Prime] (hW:IsPGroup p W) {X:Type} [AddCommGroup X]
  [Module (ZMod p) X] [Finite X] (π:W→X→ₗ[ZMod p] X)
  (h1: ∀x,π 1 x=x) (hm: ∀g h x,π (g*h) x=π g (π h x))
  (S:Submodule (ZMod p) X) (hs: ∀g, ∀x∈S,π g x∈S)
  (h: ∀x∈S,(∀g,π g x=x)→x=0): ∀x∈S,x=0:=by
 intro x hx
 by_contra hne
 have:Nontrivial S:=⟨⟨x,hx⟩,0,fun e=>hne (Aj Az e)⟩
 let:MulAction W S:=
  {smul g x:=⟨π g x,hs g _ x.property⟩
   one_smul x:=Ad (h1 _)
   mul_smul g h x:=Ad (hm _ _ _)}
 have hd:p∣Aa S:=by
  rw[Bd (K:=ZMod p),Bj]
  exact Cf p (IQ (R:=ZMod p) (M:=S)).ne'
 obtain⟨v,hv,hv0⟩:=hW.exists_fixed_point_of_prime_dvd_card_of_fixed_point S hd
  (a:=0) (fun g=>Ad (Du (π g)))
 exact hv0 (Ad (h v v.property (fun g=>Aj Az (hv g))).symm)
omit [Fintype W] in
lemma Qcl [Fact p.Prime] (hW:IsPGroup p W) {X:Type} [AddCommGroup X]
  [Module (ZMod p) X] [Finite X] (π:W→X→ₗ[ZMod p] X)
  (h1: ∀x,π 1 x=x) (hm: ∀g h x,π (g*h) x=π g (π h x)):
  ∃(r:ℕ) (i:X→ₗ[ZMod p] (W→BG.Col p r)),Ap i∧
   (∀z, ∃x,i x=fun _=>z)∧(∀g x t,i (π g x) t=i x (t*g)):=by
 let S:Submodule (ZMod p) X:=
  {carrier:={x| ∀g,π g x=x}
   zero_mem':=fun g=>Du _
   add_mem':=fun {x y} hx hy g=>by rw[BW,hx g,hy g]
   smul_mem':=fun a x hx g=>by rw[Cy,hx g]}
 let r:=BP (ZMod p) S
 let e:S≃ₗ[ZMod p] BG.Col p r:=(D0 (ZMod p) S).equivFun
 obtain⟨b,hb⟩:=e.toLinearMap.exists_extend
 have bs (x:S):b x=e x:=Aw hb x
 let i:X→ₗ[ZMod p] (W→BG.Col p r):=Ho fun t=>b.comp (π t)
 have eq (g:W) (x:X) (t:W):i (π g x) t=i x (t*g):=
  Aj b (hm t g x).symm
 refine⟨r,i,(G4 i).mpr ?_,?_,eq⟩
 ·refine Qdf hW π h1 hm (BJ i) ?_ ?_
  ·intro g x hx
   exact Bf.mpr (Bi fun t=>
    (eq g x t).trans (AW (Bf.mp hx) (t*g)))
  ·intro x hx hf
   have hz:b (π 1 x)=0:=AW (Bf.mp hx) 1
   rw[h1] at hz
   exact Aj Az (e.injective (show e ⟨x,hf⟩=e 0 by
    rw[←bs,Du];exact hz))
 ·intro z
  obtain⟨x,rfl⟩:=e.surjective z
  exact⟨x,Bi fun t=>(Aj b (x.property t)).trans (bs x)⟩
lemma Qde [Fact p.Prime] (hW:IsPGroup p W)
  (S:Submodule (ZMod p) (W→BG.Col p r))
  (hs: ∀x, ∀u∈S,(fun t=>u (t*x))∈S) (hc: ∀z,(fun _=>z)∈S):
  ∃(h:ℕ) (D:BG.Qv W p r h),(∀z, ∑a,D a z=0)∧
   (∀u,BG.Qm D u=0↔u∈S)∧(∀z, ∃u,BG.Qm D u=fun _=>z):=by
 classical
 let π (x:W):(W→BG.Col p r)→ₗ[ZMod p] (W→BG.Col p r):=
  {toFun:=fun u t=>u (t*x)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl}
 let σ (x:W):=S.mapQ S (π x) (fun u hu=>hs x u hu)
 have h1 (u):σ 1 u=u:=by
  obtain⟨v,rfl⟩:=S.mkQ_surjective u
  exact Aj S.mkQ (show π 1 v=v from Bi fun t=>Aj v (AD t))
 have hm (g h u):σ (g*h) u=σ g (σ h u):=by
  obtain⟨v,rfl⟩:=S.mkQ_surjective u
  exact Aj S.mkQ (show π (g*h) v=π g (π h v) from
   Bi fun t=>Aj v (Ak t g h).symm)
 obtain⟨h,i,hi,hconst,he⟩:=Qcl hW σ h1 hm
 let b:(W→BG.Col p r)→ₗ[ZMod p] BG.Col p h:=
  (H7 1).comp (i.comp S.mkQ)
 let D:BG.Qv W p r h:=fun a=>b.comp (Jr _ (fun _:W=>BG.Col p r) a)
 have hD (u):BG.Qm D u=i (S.mkQ u):=by
  funext t
  change (∑a,b (JF a ((π t u) a)))=_
  rw[←F8,Finset.univ_sum_single]
  change i (σ t (S.mkQ u)) 1=_
  rw[he,AK]
 have hk (u):BG.Qm D u=0↔u∈S:=by
  rw[hD, ←Du i,hi.eq_iff,IA,Go]
 refine⟨h,D,fun z=>?_,hk,fun z=>?_⟩
 ·exact AW ((hk _).mpr (hc z)) 1
 ·obtain⟨v,hv⟩:=hconst z
  obtain⟨u,rfl⟩:=S.mkQ_surjective v
  exact⟨u,(hD u).trans hv⟩
lemma QaZ {V:Type} [CommGroup V] [Finite V]
  [Fact p.Prime] [Module (ZMod p) (Additive V)] (hW:IsPGroup p W) (ρ:W→*MulAut V):
  ∃(r h j:ℕ) (D:BG.Qv W p r h) (B:BG.Qv W p h j) (ι:V→W→BG.Col p r),
   Resolution ρ D B ι:=by
 let π (x:W):Additive V→ₗ[ZMod p] Additive V:=
  ((ρ x).toMonoidHom.toAdditive).toZModLinearMap p
 have h1 (u:Additive V):π 1 u=u:=Aj AR
  (show ρ 1 u.toMul=u.toMul by rw[AB,AY])
 have hm (x y:W) (u:Additive V):π (x*y) u=π x (π y u):=
  Aj AR (Aw (Ag ρ x y) u.toMul)
 obtain⟨r,i,hi,hconst,heq⟩:=Qcl hW π h1 hm
 obtain⟨h,D,hD,hd,hcD⟩:=Qde hW (AL i) (by
  rintro x _ ⟨u,rfl⟩
  exact⟨π x u,Bi (heq x u)⟩) hconst
 obtain⟨j,B,hB,hb,hcB⟩:=Qde hW (AL (BG.Qw D)) (by
  rintro x _ ⟨u,rfl⟩
  refine⟨fun t=>u (t*x),Bi fun t=>?_⟩
  simp[BG.Qw,BG.Qm,Ak]) hcD
 refine⟨r,h,j,D,B,fun v=>i (AR v),
  ⟨⟨hD,hB,fun u=>(hb _).mpr ⟨u,rfl⟩⟩,hcB,fun v hv=>(hb v).mp hv,?_,?_,?_,?_⟩⟩
 ·intro u
  rw[hd]
  exact⟨fun⟨v,hv⟩=>⟨v.toMul,hv⟩,fun⟨v,hv⟩=>⟨AR v,hv⟩⟩
 ·exact fun x y h=>Aj DM (hi h)
 ·exact fun u v t=>AW (BW i (AR u) (AR v)) t
 ·exact fun x v t=>heq x (AR v) t
lemma QgL {V:Type} [CommGroup V] [Finite V] (hp:p.Prime) (hW:IsPGroup p W)
  (he: ∀u:V,u^p=1) (ρ:W→*MulAut V):
  ∃(r h j:ℕ) (D:BG.Qv W p r h) (B:BG.Qv W p h j) (ι:V→W→BG.Col p r),
   Resolution ρ D B ι:=by
 have:Fact p.Prime:=⟨hp⟩
 let _:Module (ZMod p) (Additive V):=
  B6 (fun v=>Aj AR (he v.toMul))
 exact QaZ hW ρ
lemma Qei [Fact p.Prime] (hW:IsPGroup p W)
  {X:Type} [AddCommGroup X] [Module (ZMod p) X] [Finite X]
  (s:X→ₗ[ZMod p] BG.Col p r) (hi:Ap ((BG.Qc β D B).comp s))
  (C:(W→X)→ₗ[ZMod p] (W→BG.Col p j))
  (he: ∀u,C u=Qax β D B (fun t=>s (u t))):Ap C:=by
 let π (x:W):(W→X)→ₗ[ZMod p] (W→X):=
  {toFun:=fun u t=>u (t*x)
   map_add':=fun _ _=>rfl
   map_smul':=fun _ _=>rfl}
 apply(G4 C).mpr
 refine Qdf hW π (fun u=>Bi fun t=>Aj u (AD t))
  (fun g h u=>Bi fun t=>Aj u (Ak t g h).symm)
  (BJ C) ?_ ?_
 ·intro g u hu
  apply Bf.mpr
  funext t
  have hz:=AW (Bf.mp hu) (t*g)
  simpa[he,Qax,π,Ak] using hz
 ·intro u hu hfix
  have hv (t:W):u t=u 1:=by simpa[π] using AW (hfix t) 1
  have hz:=AW (Bf.mp hu) 1
  have h0:((BG.Qc β D B).comp s) (u 1)=0:=by
   simpa only[he,Qax,FZ,GQ,hv,CF,
    BG.Qc,DZ,EK,Ev] using hz
  exact Bi fun t=>(hv t).trans (hi (h0.trans (Du _).symm))
lemma Qej (hs: ∀z, ∃v,BG.Qm D v=fun _=>z) {s:BG.Col p r} {f:W→W→BG.Col p r}
  (hf:RankLift.QbM β s f) (hD: ∀x,BG.Qm D (f x)=0):
  BG.Q7 β D (fun _=>s)∈AL (BG.Qw D):=by
 let u (x:W):=f x 1
 have step (b:W):(∑a,β a b•D a s)=BG.Qm D u 1-BG.Qm D u b:=by
  have eq (a:W):β a b•D a s=D a (u a)+D a (f b a) -D a (u (a*b)):=by
   have hh:=hf a b 1
   rw[AK] at hh
   simp only[←Cy, ←hh,EB,BW,u]
  have hz:=AW (hD b) 1
  simp only[BG.Qm,AD,CF] at hz
  simp only[eq,Bu,AP,hz,Ca,BG.Qm,AD]
 obtain⟨v,hv⟩:=hs (BG.Qm D u 1)
 refine⟨v-u,?_⟩
 rw[EB]
 exact Bi fun t=>(Aj (· -BG.Qm D u t) (AW hv t)).trans (step t).symm
variable {ι:V→W→BG.Col p r}
lemma Resolution.QhO (R:Resolution ρ D B ι) (l:V) (t:W):BG.Qm D (ι l) t=0:=
 AW ((R.exactD (ι l)).mpr ⟨l,rfl⟩) t
lemma Resolution.Qjx [NeZero p] (R:Resolution ρ D B ι)
  (v:V) (a:ZMod p) (t:W):ι (v^a.val) t=a•ι v t:=by
 have h (n:ℕ):ι (v^n) t=(n:ZMod p)•ι v t:=by
  induction n with
  |zero=>
   have h:=R.mul (1:V) 1 t
   simp only[one_mul] at h
   simp[show ι 1 t=0 from (add_eq_left.mp h.symm)]
  |succ n ih=>rw[pow_succ,R.mul,ih,Nat.cast_succ,add_smul,one_smul]
 rw[h,ZMod.natCast_zmod_val]
lemma Qds [NeZero p] (R:Resolution ρ D B ι) (he:RankLift.QaP ρ β):
  ∃(b:BG.Col p h) (f:W→W→BG.Col p r),b≠0∧RankLift.QbM β b (fun x=>BG.Qm D (f x)):=by
 obtain⟨c,a,hc,hnon,ha⟩:=he
 let u (x:W):=ι (c x) 1
 have hu (t x:W):u (t*x)=u t+ι (c x) t:=by
  dsimp only[u]
  rw[hc,R.mul,R.equivariant,AK]
 have hconst (t:W):BG.Qm D u t=BG.Qm D u 1:=by
  have hzero:=R.QhO (c t) 1
  simp only[BG.Qm,AD] at hzero
  simp only[BG.Qm,AD,hu,BW,AP,hzero,Ca]
 let f (x t:W):=ι (a t x) 1
 refine⟨BG.Qm D u 1,f,?_,?_⟩
 ·intro hb
  obtain⟨l,hl⟩:=(R.exactD u).mp (Bi fun t=>(hconst t).trans hb)
  refine hnon ⟨l,fun x=>R.inj (Bi fun t=>?_)⟩
  rw[R.mul,R.equivariant,hl,hu,He]
 ·intro x y t
  let v (z:W):=ι (a x y) z+β x y•u z
  have eq (z:W):f x z+f y (z*x) -f (x*y) z=v z:=by
   have hh:=Aj (fun l=>ι l 1) (ha z x y)
   rw[R.mul,R.mul,R.mul,R.equivariant,AK,R.Qjx] at hh
   dsimp only[f,v,u]
   rw[He,hh]
   abel
  rw[RankLift.Qco D _ _ _ v x t eq, ←hconst t]
  have hz:=R.QhO (a x y) t
  simp only[BG.Qm] at hz
  simp only[BG.Qm,v,BW,Cy,AP,hz,Db,
   Dd]
lemma Qhd (hp:p.Prime) (hW:IsPGroup p W)
  (R:Resolution ρ D B ι) (hβ:BG.Qd β)
  (he:e=0∨e=1) (hplus:e=1→RankLift.QaP ρ β):
  BG.QB β D B+e≤h:=by
 have:Fact p.Prime:=⟨hp⟩
 let U:=BG.Qc β D B
 let X:=AL U
 obtain⟨s,hs⟩:=U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
 have hs' (x:X):U (s x)=x:=Aj Az (Aw hs x)
 have hi:Ap (U.comp s):=fun x y h=>Ad
  ((hs' x).symm.trans (h.trans (hs' y)))
 let S:(W→X)→ₗ[ZMod p] (W→BG.Col p r):=
  {toFun u t:=s (u t)
   map_add':=fun u v=>Bi fun t=>BW s (u t) (v t)
   map_smul':=fun a u=>Bi fun t=>Cy s a (u t)}
 let C:=(Qax β D B).comp S
 let D':=(BG.Qw D).comp S
 have hC:Ap C:=Qei hW s hi C (fun _=>rfl)
 have hc (u:W→X):C u=BG.Q7 β B (D' u)+BG.Qw B (BG.Q7 β D (S u)):=
  Qe4 R.toComplexPair hβ _
 have test:=QhK D' (BG.Qw B) C hC (fun u=>R.zero (S u)) (by
  intro u hu
  rw[hc,hu,show BG.Q7 β B 0=0 by funext t;simp[BG.Q7],Db]
  exact Hk _ _)
 have hdim:BP (ZMod p) (W→X)=Dz W*BG.QB β D B:=by
  rw[Fk]
  simp[X,U,BG.QB]
 have hdim':BP (ZMod p) (W→BG.Col p h)=Dz W*h:=by
  rw[Fk]
  simp[BG.Col]
 rw[hdim,hdim'] at test
 have hle:=A8 test.1 Jj
 rcases he with rfl|rfl
 ·exact hle
 ·apply IR
  refine B1 hle fun heq=>?_
  obtain⟨sur,ker⟩:=test.2 (by rw[heq])
  obtain⟨b,f,hb,hf⟩:=Qds R (hplus rfl)
  obtain⟨u,hu⟩:=sur (fun _=>b) (Bi fun _=>R.augB b)
  have hz:D' u=0:=ker u (by
   rw[hc,hu]
   exact(AL (BG.Qw B)).add_mem (Qej R.constants hf (fun x=>R.zero _))
    (Hk _ _))
  exact hb (AW (hu.symm.trans hz) 1)
lemma Qeh (R:Resolution ρ D B ι) (hβ:BG.Qd β)
  (s:BJ (BG.Qc β D B)) (b:BG.Col p h):
  ∃u, ∀t,BG.Qm D u t=BG.Qj β D s.val t+b:=by
 let v:=BG.Qj β D s.val
 have h1:BG.Qm B v 1=0:=by
  have hz:=Bf.mp s.property
  simpa only[BG.Qm,v,BG.Qj,AD,F8,Cy,BG.Qc,
   EK,DZ,Ev] using hz
 have hv (x:W):BG.Qm B v x=0:=by
  have hz:=AW (R.zero (fun z=>β z x•s.val)) 1
  change (∑a,B a (BG.Qm D (fun z=>β z x•s.val) (a*1)))=0 at hz
  simp only[AD,BG.QC R.toComplexPair hβ,EB,Bu] at hz
  simp only[BG.Qm,AD] at h1
  exact(sub_eq_zero.mp hz).trans h1
 have h:BG.Qm B (fun t=>v t+b)=0:=by
  funext t
  simpa only[BG.Qm,BW,AP,R.augB,Ca,CF] using hv t
 obtain⟨u,hu⟩:=R.exactB _ h
 exact⟨u,AW hu⟩
lemma Qdq [NeZero p] (R:Resolution ρ D B ι) (hβ:BG.Qd β)
  (s:BG.Col p r) (b:BG.Col p h) (u:W→BG.Col p r)
  (hu: ∀t,BG.Qm D u t=BG.Qj β D s t+b):
  ∃z:RankLift.QF ρ β,(∀t,ι z.val.1 t=s)∧
   ∀x t,ι (z.val.2 x) t=β t x•s- (u (t*x) -u t):=by
 let f (x t:W):=β t x•s- (u (t*x) -u t)
 have hs:BG.Qm D (fun _=>s)=0:=Bi fun _=>R.augD s
 obtain⟨l,hl⟩:=(R.exactD _).mp hs
 have hker (x:W):BG.Qm D (f x)=0:=by
  funext t
  change BG.Qm D (f x) t=0
  calc
   _=BG.Qm D (fun z=>β z x•s) t- (BG.Qm D u (t*x) -BG.Qm D u t):=by
    simp only[BG.Qm,f,EB,Bu,Ak]
   _=0:=by rw[BG.QC R.toComplexPair hβ,hu,hu,G7,
    sub_self]
 choose g hg using fun x=>(R.exactD _).mp (hker x)
 have hsol:RankLift.QbM β s f:=by
  intro x y t
  have h:β t x•s+β (t*x) y•s=β x y•s+β t (x*y)•s:=by
   rw[←Cx, ←Cx,hβ.2]
  calc
   _=β t x•s+β (t*x) y•s-β t (x*y)•s:=by
    dsimp only[f]
    rw[Ak]
    abel
   _=_:=by rw[h,Et]
 refine⟨⟨(l,g),?_,?_,?_⟩,AW hl,fun x=>AW (hg x)⟩
 ·intro x
  exact R.inj (Bi fun t=>by rw[R.equivariant,hl])
 ·apply R.inj
  funext t
  have h:=R.mul (1:V) 1 t
  simp only[AK] at h
  simpa[hg,f,(hβ.1 t).2] using(DV.mp h.symm).symm
 ·intro x y
  apply R.inj
  funext t
  rw[R.mul,R.mul,R.equivariant,R.Qjx,hl,hg,hg,hg]
  exact IT.mp (hsol x y t)
lemma Qjp [Finite V] [NeZero p] (R:Resolution ρ D B ι) (hβ:BG.Qd β):
  Aa (BJ (BG.Qc β D B)) * (p^h*Aa V)≤
   Aa (RankLift.QF ρ β) *p^r:=by
 let S:=BJ (BG.Qc β D B)
 let X:=S×BG.Col p h×V
 choose w hw using Qeh R hβ
 let u (x:X) (t:W):=w x.1 x.2.1 t+ι x.2.2 t
 have hu (x:X) (t:W):BG.Qm D (u x) t=BG.Qj β D x.1.val t+x.2.1:=by
  have hz:=R.QhO x.2.2 t
  simp only[BG.Qm] at hz
  simpa only[BG.Qm,u,BW,AP,hz,Ca] using hw x.1 x.2.1 t
 choose z hs hf using fun x:X=>Qdq R hβ x.1.val x.2.1 (u x) (hu x)
 let F (x:X):RankLift.QF ρ β×BG.Col p r:=(z x,u x 1)
 have inj:Ap F:=by
  rintro⟨s,b,l⟩ ⟨s',b',l'⟩ he
  obtain⟨hz,h1⟩:=FL he
  have hss:s=s':=Ad (by
   have hh:=hs (s,b,l) 1
   rw[hz,hs] at hh
   exact hh.symm)
  subst s'
  have heq (t:W):u (s,b,l) t=u (s,b',l') t:=by
   have hh:=hf (s,b,l) t 1
   rw[hz,hf,h1,AK] at hh
   exact(Hb.mp (GN.mp hh)).symm
  have hb:b=b':=by
   have hh:=hu (s,b,l) 1
   rw[Bi heq,hu] at hh
   exact(CW hh).symm
  subst b'
  have hl:l=l':=R.inj (Bi fun t=>CW (heq t))
  rw[hl]
 have:Finite (RankLift.QF ρ β):=by unfold RankLift.QF;infer_instance
 have hcard:=Ar F inj
 simpa only[X,S,BG.Col,Bh,Ci,Eh,Bj] using hcard
end Regular
lemma Qee [Finite P] (hp:p.Prime) (hP:IsPGroup p P)
  (hn: ¬IsMulCommutative P):
  ∃q:P→*BG.Cp p×BG.Cp p,Av q∧frattini P≤q.ker:=by
 have:Fact p.Prime:=⟨hp⟩
 have:Nontrivial P:=AI.mp fun h=>
  hn (Hd fun _ _=>h.elim _ _)
 have hc:Aa (BG.Cp p)=p:=Bj _
 obtain⟨f,hf⟩:=CenterElem.QI hP hc
 obtain⟨a,ha⟩:=AV p (D1 hc.symm)
 obtain⟨x,rfl⟩:=hf a
 rcases Bt (At x) with h|⟨M,hm,hx⟩
 ·exact(hn (Bv.mpr ⟨x,h⟩).isMulCommutative).elim
 have:=hP.isNilpotent
 have:M.Normal:=Dj M
  BI hm
 have:Nontrivial (P⧸M):=AI.mp
  (fun h=>hm.1 (AQ M h))
 obtain⟨g,hg'⟩:=CenterElem.QI (hP.to_quotient M) hc
 let b:=g.comp (Af M)
 have hb:Av b:=hg'.comp (Al M)
 have bx:b x=1:=by
  rw[show b x=g (Ea x) from rfl,
   (Ai _).mpr (hx (AU x)),AB]
 have hbot:IsCoatom (⊥ :Subgroup (BG.Cp p)):=by
  refine⟨Jw,fun K hK=>?_⟩
  apply DE.mpr
  obtain⟨z,hz,hne⟩:=FA.mp
   (show ¬(K:Set (BG.Cp p))⊆(⊥ :Subgroup (BG.Cp p)) from hK.not_ge)
  intro y _
  exact Ba.mpr hz (Be hc (fun h=>hne (BR.mpr h)))
 refine⟨f.prod b,?_,fun z hz=>Bq (BR.mp
  (Ch (D9 hf hbot) hz:f z∈(⊥ :Subgroup _)))
  (BR.mp (Ch (D9 hb hbot) hz:
   b z∈(⊥ :Subgroup _)))⟩
 rintro⟨u,v⟩
 obtain⟨y,rfl⟩:=hb v
 obtain⟨m,hm'⟩:=A2.mp
  (Be hc (Bb.mp ha).2 (g':=u/f y))
 refine⟨x^m*y,Bq ?_ ?_⟩
 ·change f (x^m*y)=u
  rw[Ag,Cg,hm',DI]
 ·change b (x^m*y)=b y
  rw[Ag,Cg,bx,Ha,AK]
section Shears
variable {H B:Type} [Group H] [CommGroup B]
def Qaw (p:ℕ) (H B:Type) [Group H] [CommGroup B]:Subgroup (H→*B) where
 carrier:={f|frattini H≤f.ker∧ ∀x,f x^p=1}
 one_mem':=by simp
 mul_mem':=by
  intro f g hf hg
  refine⟨fun x hx=>Au.mpr ?_,fun x=>?_⟩
  ·rw[B8,Au.mp (hf.1 hx),
    Au.mp (hg.1 hx),AK]
  ·rw[B8,HU,hf.2 x,hg.2 x,AK]
 inv_mem':=by
  intro f hf
  refine⟨fun x hx=>Au.mpr ?_,fun x=>?_⟩
  ·rw[Dc,Au.mp (hf.1 hx),DJ]
  ·rw[Dc,Gt,hf.2 x,DJ]
lemma Qhc:Qa p (Qaw p H B):=by
 refine⟨fun x _ y _=>BU x y,fun f hf=>A7 fun x=>?_⟩
 rw[CP,hf.2,Kr]
lemma Qf7 [Finite H] [Finite B] [Nontrivial B] (hp:p.Prime)
  (hH:IsPGroup p H) (hn: ¬IsMulCommutative H) (hB:IsPGroup p B):
  p^Qu p B<Aa (Qaw p H B):=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨q,hq,hk⟩:=Qee hp hH hn
 obtain⟨T,ht⟩:=RankLift.QZ (P:=B) hp
 have hpos:1<Aa T:=by
  obtain⟨k,hk,he⟩:=hB.nontrivial_iff_card.mp (inferInstance:Nontrivial B)
  obtain⟨x,hx⟩:=AV (G:=B) p
   (he.symm▸Cf p hk.ne')
  have h:Qa p (At x):=by
   refine⟨fun a _ b _=>BU a b,fun y hy=>?_⟩
   exact AS.mp (hx▸CH hy)
  have hle:=RankLift.Qay hp h
  rw[AZ,hx, ←ht.2] at hle
  exact hp.one_lt.trans_le hle
 let f (z:T×T):H→*B:=
  {toFun:=fun x=>z.1.val^(q x).1.toAdd.val*z.2.val^(q x).2.toAdd.val
   map_one':=by simp
   map_mul':=by
    intro x y
    simp only[Ag,JY,JZ,toAdd_mul,
     BG.QO (ht.1.2 _ z.1.property),BG.QO (ht.1.2 _ z.2.property)]
    ac_rfl}
 have mem (z:T×T):f z∈Qaw p H B:=by
  refine⟨fun x hx=>Au.mpr ?_,fun x=>?_⟩
  ·simp[f,Au.mp (hk hx)]
  ·exact ht.1.2 _ (T.mul_mem (T.pow_mem z.1.property _) (T.pow_mem z.2.property _))
 have hinj:Ap (fun z:T×T=>(⟨f z,mem z⟩:Qaw p H B)):=by
  intro z z' he
  obtain⟨x,hx⟩:=hq (Cs 1,1)
  obtain⟨y,hy⟩:=hq (1,Cs 1)
  have h:f z=f z':=Aj (fun g:Qaw p H B=>g.val) he
  apply Bq<;>apply Ad
  ·simpa[f,hx,H5 hp.ne_one] using Aw h x
  ·simpa[f,hy,H5 hp.ne_one] using Aw h y
 have:Finite (H→*B):=
  BH (fun f:H→*B=>(f:H→B)) Cu
 refine FD ?_ (Ar _ hinj)
 rw[←ht.2,Bh]
 simpa using GJ hpos (AO (α:=T))
def QhN {A:Subgroup (MulAut H)} (hf:RankLift.Q9 A):
  A×Qaw p H B→*MulAut (H×B) where
 toFun z:=
  {toFun:=fun x=>(z.1.val x.1,z.2.val x.1*x.2)
   invFun:=fun x=>(z.1.val⁻¹ x.1,(z.2.val (z.1.val⁻¹ x.1))⁻¹*x.2)
   left_inv:=by intro x;simp
   right_inv:=by intro x;simp
   map_mul':=by
    intro x y
    simp only[JY,JZ,Ag,Prod.mk_mul_mk]
    congr 1
    ac_rfl}
 map_one':=by
  apply Ay
  intro x
  change ((1:MulAut H) x.1,(1:H→*B) x.1*x.2)=x
  simp
 map_mul':=by
  intro z w
  apply Ay
  intro x
  change (z.1.val (w.1.val x.1),(z.2.val x.1*w.2.val x.1) *x.2)=
   (z.1.val (w.1.val x.1),z.2.val (w.1.val x.1) * (w.2.val x.1*x.2))
  rw[hf B z.2.val z.2.property.1 _ w.1.property,Ak]
lemma QcG {A:Subgroup (MulAut H)} (hf:RankLift.Q9 A):
  Ap (QhN (p:=p) (B:=B) hf):=by
 intro z w h
 have hh (x:H):(z.1.val x,z.2.val x* (1:B))=(w.1.val x,w.2.val x*1):=
  Aw h (x,1)
 refine Bq (Ad (Ay fun x=>(FL (hh x)).1))
  (Ad (A7 fun x=>?_))
 exact Bg (FL (hh x)).2
lemma Qef [Finite H] [Finite B] [Nontrivial B] (hp:p.Prime)
  (hH:IsPGroup p H) (hn: ¬IsMulCommutative H) (hs:Qo p H) (hB:IsPGroup p B):
  Qu p (H×B)<Qu p (MulAut (H×B)):=by
 obtain⟨A,ha,hc,hf⟩:=RankLift.Qbj hp hH hn
 let f:=QhN (p:=p) (B:=B) (hf hs)
 have hi:Ap f:=QcG (hf hs)
 have hle:=RankLift.Qay hp (RankLift.QcM f ha Qhc)
 rw[A3 (Ke hi).toEquiv.symm,Bh] at hle
 rw[QhL hp]
 apply(HY hp.one_lt).mp
 rw[Dr]
 refine FD ?_ hle
 exact FD (GJ (Qf7 hp hH hn hB) (EP hp.pos _))
  (Bp _ hc)
end Shears
lemma Qeg [Finite P] (hp:p.Prime) {z:P} (hzp:z^p=1)
  {H:Subgroup P} (hzH:z∉H):Disjoint H (At z):=by
 have:Fact p.Prime:=⟨hp⟩
 have hz1:z≠1:=fun h=>hzH (h▸El _)
 have hcard:=(AZ z).trans (BS hzp hz1)
 have hle:H⊓At z≤At z:=CV
 have hdvd:=D5 hle
 rw[hcard,DC hp] at hdvd
 rcases hdvd with h|h
 ·exact disjoint_iff.mpr (Dh _ h)
 ·have heq:=AH hle (hcard.trans h.symm).le
  have hz:z∈H⊓At z:=heq.symm▸AU z
  exact(hzH hz.1).elim
lemma Qe3 [Finite P] (hp:p.Prime) {z:P} (hz:z∈Ae P)
  (hzp:z^p=1) (hzf:z∉frattini P):
  ∃H:Subgroup P,Aa H<Aa P∧Nonempty (P≃*H×At z):=by
 have hex: ∃H:Subgroup P,IsCoatom H∧z∉H:=by
  by_contra h
  apply hzf
  refine Fn.mpr fun H=>Fn.mpr fun hH=>?_
  by_contra hzH
  exact h ⟨H,hH,hzH⟩
 obtain⟨H,hH,hzH⟩:=hex
 have hcomm: ∀x y,Commute (H.subtype x) ((At z).subtype y):=
  fun x y=>Ah.mp (Ba.mpr hz y.property) x
 let f:=H.subtype.noncommCoprod (At z).subtype hcomm
 refine⟨H,?_,⟨(A9 f ⟨Ff
  (Qeg hp hzp hzH),?_⟩).symm⟩⟩
 ·exact lt_of_not_ge (fun h=>hH.1 (AH E3 (by simpa using h)))
 ·apply Dy.mp
  refine(D6 _ _ hcomm).trans ?_
  rw[Er,Er]
  exact hH.2 _ ⟨BQ,fun h=>hzH (h (Do (AU z)))⟩
lemma Qbi [Finite P] {H B:Type} [Group H] [Group B] [Finite H]
  [Finite B] [Nontrivial B] (hp:p.Prime) (hP:IsPGroup p P)
  (hn: ¬IsMulCommutative P) (e:P≃*H×B) (hB: ∀x y:B,x*y=y*x):
  Qu p P<Qu p (MulAut P):=by
 by_cases hs:Qo p H
 ·have hh:=(hP.of_equiv e).of_injective (EO H B) (fun _ _ h=>Aj EU h)
  have hb:=(hP.of_equiv e).of_injective (Io H B) (fun _ _ h=>Aj FW h)
  have hnc: ¬IsMulCommutative H:=by
   intro h
   refine hn (Hd fun x y=>e.injective ?_)
   rw[Ag,Ag]
   exact Bq (mul_comm' _ _) (hB _ _)
  let _:CommGroup B:={‹Group B›with mul_comm:=hB}
  rw[QeK e,QeK (Cn e)]
  exact Qef hp hh hnc hs hb
 ·unfold Qo at hs
  push Not at hs
  obtain⟨z,hz,hpz,hφ⟩:=hs
  obtain⟨T,ht,⟨u⟩⟩:=Qe3 hp hz hpz hφ
  let v:P≃*T×(At z×B):=
   e.trans ((u.prodCongr (BL B)).trans Ky)
  have hcomm: ∀x y:At z×B,x*y=y*x:=by
   intro x y
   exact Bq (Ad (Ah.mp (Ba.mpr hz y.1.property) x.1))
    (hB _ _)
  exact Qbi hp hP hn v hcomm
termination_by Aa H
decreasing_by exact ht
end StrictLift
variable {p:ℕ} {P:Type} [Group P]
theorem Qao [Finite P] {H B:Type} [Group H] [Group B] [Finite H]
  [Finite B] [Nontrivial B] (hp:p.Prime) (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hn: ¬IsMulCommutative P) (e:P≃*H×B) (hB: ∀x y:B,x*y=y*x):
  Qu p P<Qu p (MulAut P):=by
 exact StrictLift.Qbi hp hP hn e hB
end Proved_rank_strict_of_abelian_factor
section Proved_big_contra
variable {p:ℕ} {P:Type} [Group P]
namespace BigContra
variable {M B:Subgroup P} {Q:Type} [Group Q]
def Qac (p:ℕ) (P:Type) [Group P]:Prop:=
 ∀H K:Subgroup P,Aa H=p→Aa K=p→H=K
lemma Qbe [Finite P] [M.Normal] (hU:Qa2 p P)
  (hM:Qb p M) (hC:M<Am (M:Set P)):
  Qac p (P⧸M):=by
 obtain⟨T,_,hu⟩:=hU M hM hC
 have aux (H:Subgroup (P⧸M)) (hc:Aa H=p):
   H.comap (Af M)=T:=
  hu _ ⟨CI M H,by rw[Above30.QaC,hc]⟩
 intro H K hH hK
 have h:=Aj (KP (Af M)) ((aux H hH).trans (aux K hK).symm)
 simpa only[EL (Al M)] using h
lemma Qab [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hU:Qac p P)
  {x y:P} (hc:Commute x y) (ho:orderOf x≤orderOf y):x∈zpowers y:=by
 have:Fact p.Prime:=⟨hp⟩
 obtain⟨j,hj⟩:=hP.exists_orderOf_eq_pow x
 obtain⟨k,hk⟩:=hP.exists_orderOf_eq_pow y
 have hx:x^(p^k)=1:=by
  rw[←orderOf_dvd_iff_pow_eq_one,hj]
  rw[hj,hk] at ho
  exact pow_dvd_pow p ((pow_le_pow_iff_right₀ hp.one_lt).mp ho)
 clear hj ho
 induction k generalizing x y with
 |zero=>
  simp only[pow_zero,pow_one] at hx
  exact hx.symm▸(zpowers y).one_mem
 |succ k ih=>
  have hy:orderOf (y^p)=p^k:=by
   rw[orderOf_pow_of_dvd hp.ne_zero (by rw[hk,pow_succ'];exact dvd_mul_right _ _),
    hk,pow_succ',Nat.mul_div_cancel_left _ hp.pos]
  have hx':(x^p)^(p^k)=1:=by rw[←pow_mul,←pow_succ',hx]
  obtain⟨i,hi⟩:=mem_zpowers_iff.mp (ih ((hc.pow_left p).pow_right p) hy hx')
  have he:(y^i)^p=x^p:=by
   rw[←zpow_natCast,←zpow_mul,zpow_mul',zpow_natCast,hi]
  have hz:(x* (y^i)⁻¹)^p=1:=by
   rw[(Commute.inv_right_iff.mpr (hc.zpow_right i)).mul_pow,inv_pow,he,mul_inv_cancel]
  have hmem:x* (y^i)⁻¹∈zpowers y:=by
   by_cases ht:x* (y^i)⁻¹=1
   ·rw[ht];exact one_mem _
   have hline:=hU (zpowers (x* (y^i)⁻¹)) (zpowers (y^(orderOf y/p)))
    ((Nat.card_zpowers _).trans (orderOf_eq_prime hz ht))
    ((Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (orderOf_pos _).ne'
     (by rw[hk,pow_succ'];exact dvd_mul_right _ _)))
   exact(zpowers_le.mpr ((zpowers y).pow_mem (mem_zpowers y) _)) (hline.le (mem_zpowers _))
  simpa only[inv_mul_cancel_right] using
   (zpowers y).mul_mem hmem ((zpowers y).zpow_mem (mem_zpowers _) i)
lemma Qgp [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hU:Qac p P)
  (hc:IsMulCommutative P):IsCyclic P:=by
 obtain⟨x,_,hmax⟩:=Set.exists_max_image (Set.univ:Set P) orderOf
  (Set.finite_univ) Set.univ_nonempty
 exact Bv.mpr ⟨x,(At x).eq_top_iff'.mpr
  fun y=>Qab hp hP hU (hc.is_comm.comm y x) (hmax y (Set.mem_univ _))⟩
lemma Qag (f:P→*Q) (hk:f.ker≤Ae P)
  {x y:P} (h:f x∈At (f y)):Commute x y:=by
 obtain⟨n,hn⟩:=A2.mp h
 have hz:x* (y^n)⁻¹∈Ae P:=by
  apply hk
  rw[Au,Ag,AG,Cg,hn,AX]
 have hc:Commute (x* (y^n)⁻¹) y:=(Ah.mp hz y).symm
 simpa only[DX] using hc.mul_left ((Dx y).zpow_left n)
lemma Qfh [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hn: ¬IsMulCommutative P):
  ∃b:P,b∉Ae P∧ ∀a:P,b⁻¹*Ac a b∈Ae P∧
   (b⁻¹*Ac a b)^p=1:=by
 have:Fact p.Prime:=⟨hp⟩
 let q:=Af (Ae P)
 have:Nontrivial (P⧸Ae P):=AI.mp fun h=>by
  apply hn
  exact Gb.mpr fun a b=>
   Ah.mp ((Ai b).mp (Cm _ _)) a
 have hQ:=hP.to_quotient (Ae P)
 have:Nontrivial (Ae (P⧸Ae P)):=hQ.center_nontrivial
 have hd:=(hQ.to_subgroup (Ae (P⧸Ae P))).card_eq_or_dvd.resolve_left
  (ne_of_gt (CM (α:=Ae (P⧸Ae P))))
 obtain⟨z,hz⟩:=AV (G:=Ae (P⧸Ae P)) p hd
 obtain⟨b,hb⟩:=Al (Ae P) z.val
 change q b=z.val at hb
 have hbp:b^p∈Ae P:=by
  apply(Ai _).mp
  change q (b^p)=1
  rw[AE,hb, ←Eb, ←hz,Fu,Fe]
 refine⟨b,?_,fun a=>?_⟩
 ·intro h
  have he:z=1:=Ad (hb.symm.trans ((Ai b).mpr h))
  exact hp.ne_one (by rw[←hz,he,HP])
 ·have hc:b⁻¹*Ac a b∈Ae P:=by
   apply(Ai _).mp
   change q (b⁻¹*Ac a b)=1
   rw[As,Ag,AG,Ag,Ag,AG,hb,
    Ah.mp z.property (q a),Ak z.val,AX,AD,Bm]
  refine⟨hc,?_⟩
  have he:=(show Commute b (b⁻¹*Ac a b) from Ah.mp hc b).mul_pow p
  rw[A0, ←AE,As,
   Ah.mp hbp a,Ak,AX,AD] at he
  exact Bx (he.symm.trans (AD _).symm)
lemma QcX [Finite P] [Finite Q] (hp:p.Prime) (hP:IsPGroup p P)
  (hQ:IsPGroup p Q) (hU:Qac p P) (hV:Qac p Q)
  (f:P→*Q) (hk:f.ker≤Ae P)
  (ht: ∀z∈Ae P,z^p=1→f z=1):IsCyclic P:=by
 apply Qgp hp hP hU
 by_contra hn
 obtain⟨b,hb,hd⟩:=Qfh hp hP hn
 apply hb
 refine Ah.mpr fun a=>?_
 have he:=ht _ (hd a).1 (hd a).2
 rw[As,Ag,AG,Dq,Ag,Ag,AG,
  EW,An] at he
 rcases Hp (orderOf (f a)) (orderOf (f b)) with h|h
 ·exact Qag f hk (Qab hp hQ hV he h)
 ·exact(Qag f hk (Qab hp hQ hV he.symm h)).symm
lemma QbC [M.Normal] (x:P):
  Ac x∈Above30.QJ M↔Af M x∈Ae (P⧸M):=by
 let q:=Af M
 have aux (y:P):y⁻¹*Ac x y∈M↔q y*q x=q x*q y:=by
  rw[←Ai]
  change q (y⁻¹*Ac x y)=1↔_
  rw[Ag,AG,Dq,As,Ag,Ag,AG,
   EW,An,EW]
 constructor
 ·intro h
  apply Ah.mpr
  intro w
  obtain⟨y,rfl⟩:=Al M w
  exact(aux y).mp (h y)
 ·exact fun h y=>(aux y).mpr (Ah.mp h (q y))
lemma Qy [Finite P] [M.Normal] (hp:p.Prime) (hE:Qam p P)
  (_hM:Qb p M) (hC:M<Am (M:Set P))
  (hU:Qac p (P⧸M)) {x:P} (hx:(Af M x)^p=1):
  x∈Am (M:Set P):=by
 have:Fact p.Prime:=⟨hp⟩
 by_cases hm:Af M x=1
 ·exact hC.le ((Ai _).mp hm)
 let C:=Am (M:Set P)
 let q:=Af M
 have he:(C.map q).comap q=C:=(Eg M C).trans
  (E4.mpr hC.le)
 have hne:C.map q≠ ⊥ :=by
  intro h
  apply hC.not_ge
  intro x hx
  have hxq:q x∈C.map q:=⟨x,hx,rfl⟩
  rw[h] at hxq
  exact(Ai x).mp (BR.mp hxq)
 obtain⟨U,hUC,hu,hz⟩:=Above30.QbJ hp (hE.1.to_quotient M) hne
 have ht:U.comap q≤C:=(Ih hUC).trans he.le
 have he:=hU (At (q x)) U ((AZ _).trans (BS hx hm)) hu
 exact ht (show q x∈U from he.le (AU _))
lemma QbP [Finite P] [M.Normal] (hp:p.Prime) (hE:Qam p P)
  (hM:Qb p M) (hC:M<Am (M:Set P))
  (hU:Qac p (P⧸M)) {x:P} (hx:x^p=1):x∈M:=by
 apply BG.Ql hp hE.1 hM.1 hx
 apply Qy hp hE hM hC hU
 rw[←AE,hx,AB]
variable {N:Subgroup (MulAut P)}
lemma Q2 {x:P} (hx:Ac x=1):x∈Ae P:=
 Ah.mpr fun y=>(An.mp
  (show x*y*x⁻¹=y from Aw hx y)).symm
lemma QfH [Finite P] [M.Normal] [N.Normal] (hp:p.Prime)
  (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hM:Qb p M) (hC:M<centralizer (M:Set P)) (hW:Qac p (P⧸M))
  (hN:Qb p N) (hNC:N<centralizer (N:Set (MulAut P)))
  (hV:Qac p (MulAut P⧸N)) {x:P} (hx:MulAut.conj x∈N):
  QuotientGroup.mk' M x∈center (P⧸M):=by
 let q:=QuotientGroup.mk' M
 have hxp:x^p∈center P:=Q2 (by
  rw[map_pow];exact hN.1.1.2 _ hx)
 have step (y:P) (hy:MulAut.conj (y^p)∈N):Commute (q y) (q x):=by
  have hc:MulAut.conj y∈centralizer (N:Set (MulAut P)):=by
   apply Qy hp hEA hN hNC hV
   rw[←map_pow, ←map_pow]
   exact(QuotientGroup.eq_one_iff _).mpr hy
  have hcomm:=mem_centralizer_iff.mp hc _ hx
  have hz:x⁻¹*MulAut.conj y x∈center P:=by
   apply Q2
   rw[MulAut.conj_apply,map_mul,map_inv,map_mul,map_mul,map_inv, ←hcomm,
    mul_inv_cancel_right,inv_mul_cancel]
  have he:=(show Commute x (x⁻¹*MulAut.conj y x) from mem_center_iff.mp hz x).mul_pow p
  rw[mul_inv_cancel_left, ←map_pow,MulAut.conj_apply,
   mem_center_iff.mp hxp y,mul_assoc,mul_inv_cancel,mul_one] at he
  have hm:=QbP hp hE hM hC hW (mul_left_cancel (he.symm.trans (mul_one _).symm))
  have hq:q (x⁻¹*MulAut.conj y x)=1:=(QuotientGroup.eq_one_iff _).mpr hm
  rw[map_mul,map_inv,inv_mul_eq_one,MulAut.conj_apply,map_mul,map_mul,map_inv,
   eq_comm,mul_inv_eq_iff_eq_mul] at hq
  exact hq
 apply mem_center_iff.mpr
 intro w
 obtain⟨y,rfl⟩:=QuotientGroup.mk'_surjective M w
 obtain⟨k,hk⟩:=hE.1 y
 change Commute (q y) (q x)
 induction k generalizing y with
 |zero=>
  simp only[pow_zero,pow_one] at hk
  rw[hk,map_one]
  exact Commute.one_left _
 |succ k ih=>
  have hc:=ih (y^p) (by rw[←pow_mul,←pow_succ',hk])
  rcases le_total (orderOf (q (y^p))) (orderOf (q x)) with h|h
  ·obtain⟨i,hi⟩:=mem_zpowers_iff.mp (Qab hp (hE.1.to_quotient M) hW hc h)
   rw[←map_zpow] at hi
   obtain⟨m,hm,he⟩:=(QuotientGroup.mk'_eq_mk' M).mp hi
   apply step
   rw[←he,map_mul,map_zpow]
   exact N.mul_mem (N.zpow_mem hx i)
    (QbP hp hEA hN hNC hV (by rw[←map_pow,hM.1.1.2 _ hm,map_one]))
  ·obtain⟨i,hi⟩:=mem_zpowers_iff.mp (Qab hp (hE.1.to_quotient M) hW hc.symm h)
   rw[←hi,map_pow]
   exact((Commute.refl (q y)).pow_right p).zpow_right i
lemma QdW [Finite P] [M.Normal] [N.Normal] (hp:p.Prime)
  (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hM:Qb p M) (hC:M<Am (M:Set P)) (hW:Qac p (P⧸M))
  (hN:Qb p N) (hNC:N<Am (N:Set (MulAut P)))
  (hV:Qac p (MulAut P⧸N)):IsCyclic (P⧸M):=by
 have hs:Above30.Qt M≤N:=fun d hd=>QbP hp hEA hN hNC hV (Above30.Q5 hM.1.1|>.2 d hd)
 let f:=I3 M N Ac (fun _ h=>hs (Above30.QdZ hM h))
 apply QcX hp (hE.1.to_quotient M) (hEA.1.to_quotient N) hW hV f
 ·intro w hw
  obtain⟨x,rfl⟩:=Al M w
  apply QfH hp hE hEA hM hC hW hN hNC hV
  exact(Ai _).mp (Au.mp hw)
 ·intro w hw hwp
  obtain⟨x,rfl⟩:=Al M w
  have hc:=Qy hp hE hM hC hW hwp
  exact(Ai (Ac x)).mpr
   (hs ⟨(Above30.Q3 _).mpr hc,(QbC _).mpr hw⟩)
lemma Qbf [M.Normal] {x:P}
  (hg: ∀w,w∈At (Af M x)) (y:P):
  ∃i:ℤ, ∃m∈M,x^i*m=y:=by
 obtain⟨i,hi⟩:=A2.mp (hg (Af M y))
 rw[←Cg] at hi
 exact⟨i,(EH M).mp hi⟩
lemma Qcr [M.Normal] {x:P}
  (hg: ∀w,w∈At (Af M x)) {n:ℕ}
  (hc:x^n∈Am (M:Set P)):x^n∈Ae P:=by
 apply Ah.mpr
 intro y
 obtain⟨i,m,hm,rfl⟩:=Qbf hg y
 exact(((Dx x).pow_right n).zpow_left i).mul_left
  (show Commute m (x^n) from AC.mp hc _ hm)
lemma Qa0 [M.Normal] {x:P} (hM:Qa p M) (hn: ¬IsMulCommutative P)
  (hg: ∀w,w∈At (Af M x)):
  x∉Am (M:Set P):=by
 intro hc
 have hz:x∈Ae P:=by simpa using Qcr hg (n:=1) (by simpa using hc)
 apply hn
 apply Gb.mpr
 intro a b
 obtain⟨i,m,hm,rfl⟩:=Qbf hg a
 obtain⟨j,t,ht,rfl⟩:=Qbf hg b
 have h1:Commute (x^i) (x^j*t):=
  (show Commute x (x^j*t) from (Ah.mp hz _).symm).zpow_left i
 exact h1.mul_left ((show Commute m x from Ah.mp hz _).zpow_right j
  |>.mul_right (show Commute m t from hM.1 m hm t ht))
lemma QcW [Finite P] [M.Normal] (hM:Qa p M) {x y:P}
  (hg: ∀w,w∈At (Af M x))
  (hy:Af M y=Af M x)
  (hr:y^orderOf (Af M x)=x^orderOf (Af M x)):
  ∃a∈Above30.Qt M,a x=y:=by
 let q:=Af M
 let d (i:ℤ):=y^i* (x^i)⁻¹
 have hd (i:ℤ):d i∈M:=by
  apply(Ai _).mp
  change q (y^i* (x^i)⁻¹)=1
  rw[Ag,AG,Cg,Cg,show q y=q x from hy,AX]
 have well (i j:ℤ) (he:q x^i=q x^j):d i=d j:=by
  obtain⟨n,hn⟩:=orderOf_dvd_sub_iff_zpow_eq_zpow.mpr he
  have h:y^(i-j)=x^(i-j):=by
   rw[hn,Hc,Hc,Hf,Hf,hr]
  change y^i* (x^i)⁻¹=y^j* (x^j)⁻¹
  rw[show y^i=y^j*y^(i-j) by rw[←Ie];congr 1;omega,
   h,show x^(i-j)=(x^j)⁻¹*x^i by
    rw[show i-j= -j+i by omega,Ie,zpow_neg],Ak,Ak,
   AX,AD]
 choose idx hi using fun g:P=>A2.mp (hg (q g))
 let f (g:P):=d (idx g) *g
 have eval (g:P) (i:ℤ) (h:q x^i=q g):f g=d i*g:=by
  unfold f
  rw[well _ i ((hi g).trans h.symm)]
 have fix (g:P) (h:g∈M):f g=g:=by
  rw[eval g 0 ((zpow_zero _).trans ((Ai _).mpr h).symm)]
  simp[d]
 have mul (g t:P):f (g*t)=f g*f t:=by
  let i:=idx g
  let j:=idx t
  have h:(x^i)⁻¹*g∈M:=by
   apply(Ai _).mp
   change q ((x^i)⁻¹*g)=1
   rw[Ag,AG,Cg,show q x^i=q g from hi g,Bm]
  rw[eval _ (i+j) (by rw[Ie,Ag];exact congrArg₂ (· * ·) (hi g) (hi t))]
  change (y^(i+j) * (x^(i+j))⁻¹) * (g*t)=
   (y^i* (x^i)⁻¹*g) * (d j*t)
  rw[Ie,Ie,Ct,Ak (y^i) (y^j),
   ←Ak (y^j),Ak (y^i),Ak (y^i),Ak (d j),
   ←Ak ((x^i)⁻¹), ←Ak (d j),hM.1 _ (hd j) _ h]
  simp only[Ak]
 let F:P→*P:={toFun:=f,map_one':=fix 1 M.one_mem,map_mul':=mul}
 have cosets (g:P):g⁻¹*F g∈M:=by
  apply(Ai _).mp
  change q (g⁻¹* (d (idx g) *g))=1
  rw[Ag,AG,Ag,show q (d (idx g))=1 from
   (Ai _).mpr (hd _),AK,Bm]
 have inj:Ap F:=by
  apply(BB F).mpr
  intro g he
  have hm:=cosets g
  rw[he,AD] at hm
  exact(fix g (by simpa using M.inv_mem hm)).symm.trans he
 refine⟨A9 F ⟨inj,CJ inj⟩,⟨fix,cosets⟩,?_⟩
 change f x=y
 rw[eval x 1 (zpow_one _)]
 simp[d]
lemma Qcq [Finite P] [M.Normal] (hp:p.Prime) (hE:Qam p P)
  (hM:Qb p M) (hC:M<Am (M:Set P))
  (hU:Qac p (P⧸M)) {x:P} (hg: ∀w,w∈At (Af M x))
  (m:P) (hm:m∈M): ∃a∈Above30.Qt M,a x=x*m:=by
 have:Fact p.Prime:=⟨hp⟩
 let q:=Af M
 have hy:q (x*m)=q x:=by
  rw[Ag,show q m=1 from (Ai _).mpr hm,AD]
 apply QcW hM.1.1 hg hy
 have hx:q x≠1:=fun he=>Qa0 hM.1.1 hE.2.2.1 hg
  (hC.le ((Ai _).mp he))
 obtain⟨n,hn⟩:=(hE.1.to_quotient M).dvd_orderOf hx
 have hc:x^n∈Am (M:Set P):=by
  apply Qy hp hE hM hC hU
  rw[AE, ←DK,Di, ←hn,Fu]
 have eq:q (x^n)=q ((x*m)^n):=by rw[AE,AE,hy]
 obtain⟨t,ht,he⟩:=(EH M).mp eq
 have hcomm:Commute (x^n) t:=(AC.mp hc _ ht).symm
 change (x*m)^orderOf (q x)=x^orderOf (q x)
 rw[hn,Di,DK,DK,←he,hcomm.mul_pow,hM.1.1.2 t ht,AD]
lemma Qhk [Finite P] [M.Normal] (hp:p.Prime) (hP:IsPGroup p P)
  (hM:Qa p M) {x:P} (hg: ∀w,w∈At (Af M x))
  {n:ℕ} (hn:p∣n) (hc:x^n∈Ae P):
  ∃a:MulAut P,a∈Above30.QbI M∧a x=x^(n+1):=by
 have:Fact p.Prime:=⟨hp⟩
 let q:=Af M
 have hd:orderOf (x^n)∣orderOf (q x):=by
  apply AS.mpr
  have hm:x^orderOf (q x)∈M:=by
   apply(Ai _).mp
   change q (x^orderOf (q x))=1
   rw[AE,Fu]
  rw[←DK,Di,DK]
  exact AS.mp ((A4 (hM.2 _ hm)).trans hn)
 let f:P⧸M→*P:=monoidHomOfForallMemZpowers hg hd
 have hfx:f (q x)=x^n:=De hg hd
 have hfc (w:P⧸M):f w∈Ae P:=by
  obtain⟨i,rfl⟩:=A2.mp (hg w)
  rw[Cg,hfx]
  exact(Ae P).zpow_mem hc i
 let A:P→*P:=
  {toFun:=fun g=>g*f (q g)
   map_one':=by simp
   map_mul':=by
    intro g h
    rw[Ag,Ag,Ak,Ak, ←Ak h,
     Ah.mp (hfc (q g)) h,Ak]}
 have ha (m:P) (hm:m∈M):A m=m:=by
  have hqm:q m=1:=(Ai _).mpr hm
  change m*f (q m)=m
  rw[hqm,AB,AD]
 have hax:A x=x^(n+1):=by
  change x*f (q x)=_
  rw[hfx,A6]
 have hcop:p.Coprime (n+1):=
  hp.coprime_iff_not_dvd.mpr fun h=>hp.ne_one (J8.mp ((Nat.dvd_add_right hn).mp h))
 have hx:x∈A.range:=by
  obtain⟨k,hk⟩:=Il.mp hP x
  have hpw:x∈At (x^(n+1)):=mem_zpowers_pow_iff.mpr (by
   rw[hk]
   exact(hcop.pow_left k).symm)
  exact(Ba.mpr (show x^(n+1)∈A.range from ⟨x,hax⟩)) hpw
 have hs:Av A:=by
  intro y
  obtain⟨i,m,hm,rfl⟩:=Qbf hg y
  exact A.range.mul_mem (A.range.zpow_mem hx i) (show m∈A.range from ⟨m,ha _ hm⟩)
 exact⟨A9 A ⟨Ce.mpr hs,hs⟩,ha,hax⟩
lemma Qdx [Finite P] [M.Normal] (hp:p.Prime) (hE:Qam p P)
  (hM:Qb p M) (hC:M<Am (M:Set P))
  (hU:Qac p (P⧸M)) {x:P} (hg: ∀w,w∈At (Af M x)):
  ∃a∈Above30.QbI M,a∉Above30.QJ M:=by
 have:Fact p.Prime:=⟨hp⟩
 let q:=Af M
 have hnp:(q x)^p≠1:=fun h=>
  Qa0 hM.1.1 hE.2.2.1 hg (Qy hp hE hM hC hU h)
 obtain⟨k,hk⟩:=Il.mp (hE.1.to_quotient M) (q x)
 have h2:2≤k:=by
  by_contra! h
  apply hnp
  apply AS.mp
  rw[hk]
  simpa only[BO] using GA p (show k≤1 by omega)
 let n:=p^(k-1)
 have hn:p∣n:=by
  simpa only[BO] using GA p (show 1≤k-1 by omega)
 have horder:orderOf (q x)=n*p:=by
  rw[hk, ←BV,IF (by omega:1≤k)]
 have ho:orderOf (q (x^n))=p:=by
  rw[AE,IP (x:=q x) (show n≠0 from pow_ne_zero _ hp.ne_zero)
   (by rw[horder];exact FR _ _),horder,
   Hs _ (EP hp.pos _)]
 have hcen:=Qy hp hE hM hC hU (Bb.mp ho).1
 obtain⟨a,ha,hax⟩:=Qhk hp hE.1 hM.1.1 hg hn (Qcr hg hcen)
 refine⟨a,ha,fun h=>(Bb.mp ho).2 ?_⟩
 apply(Ai _).mpr
 have hm:=h x
 rwa[hax,A6,Ck] at hm
lemma Qgo [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (H K:Subgroup P)
  [(H⊓K:Subgroup P).Normal] (hU:Qac p (P⧸(H⊓K:Subgroup P)))
  {a b:P} (ha:a∈H) (ha':a∉K) (hb:b∈K) (hb':b∉H):False:=by
 have:Fact p.Prime:=⟨hp⟩
 let D:=H⊓K
 let q:=Af D
 have hQ:=hP.to_quotient D
 have subline (x:P) (hx:x∉D): ∃n:ℕ,orderOf (q (x^n))=p:=by
  have he:q x≠1:=fun h=>hx ((Ai _).mp h)
  exact⟨orderOf (q x) /p,by
   rw[AE,Cl (Fd _).ne' (hQ.dvd_orderOf he)]⟩
 obtain⟨i,hi⟩:=subline a (fun h=>ha' h.2)
 obtain⟨j,hj⟩:=subline b (fun h=>hb' h.1)
 have hline:=hU _ _ ((AZ _).trans hi) ((AZ _).trans hj)
 obtain⟨k,hk⟩:=A2.mp (hline.le (AU _))
 rw[←Cg] at hk
 obtain⟨d,hd,he⟩:=(EH D).mp hk
 have hka:a^i∈K:=he▸K.mul_mem (K.zpow_mem (K.pow_mem hb j) k) hd.2
 exact(Bb.mp hi).2 ((Ai _).mpr
  (show a^i∈D from ⟨H.pow_mem ha i,hka⟩))
end BigContra
open BigContra in
theorem Qha [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hS:Qo p P) (hSA:Qo p (MulAut P)) (hB:QbD p P) (hBA:QbD p (MulAut P))
  (hU:Qa2 p P) (hUA:Qa2 p (MulAut P)):False:=by
 clear hS hSA
 obtain⟨M,hM,hC⟩:=hB
 obtain⟨N,hN,hNC⟩:=hBA
 have:M.Normal:=hM.2
 have:N.Normal:=hN.2
 have hW:=Qbe hU hM hC
 have hV:=Qbe hUA hN hNC
 have hcyc:=QdW hp hE hEA hM hC hW hN hNC hV
 obtain⟨w,hw⟩:=DR (α:=P⧸M)
 obtain⟨x,rfl⟩:=Al M w
 have hs:Above30.Qt M≤N:=fun d hd=>QbP hp hEA hN hNC hV ((Above30.Q5 hM.1.1).2 d hd)
 have heq:Above30.Qt M=N:=by
  apply AH hs
  rw[hN.1.2,hE.2.2.2, ←hM.1.2]
  choose a ha he using fun m:M=>Qcq hp hE hM hC hW hw m m.property
  apply Ar (fun m:M=>(⟨a m,ha m⟩:Above30.Qt M))
  intro m n h
  exact Ad (Bx ((he m).symm.trans
   ((Aw (Aj Az h) x).trans (he n))))
 have hD:Qb p (Above30.Qt M):=heq.symm▸hN
 have hDC:Above30.Qt M<Am (Above30.Qt M:Set (MulAut P)):=by rwa[heq]
 have:(Above30.Qt M).Normal:=hD.2
 have hV':=Qbe hUA hD hDC
 obtain⟨a,ha,hna⟩:=Qdx hp hE hM hC hW hw
 have hcx:Ac x∈Above30.QJ M:=(QbC _).mpr (Ah.mpr
  fun y=>hcyc.isMulCommutative.is_comm.comm y _)
 have hnx:Ac x∉Above30.QbI M:=fun h=>
  Qa0 hM.1.1 hE.2.2.1 hw ((Above30.Q3 _).mp h)
 have:(Above30.QbI M⊓Above30.QJ M:Subgroup (MulAut P)).Normal:=hD.2
 exact Qgo hp hE.2.1 (Above30.QbI M) (Above30.QJ M) hV' ha hna hcx hnx
end Proved_big_contra
section Proved_noDrop_selfCentralizing
namespace SC31
namespace BG
open scoped commutatorElement
variable {p:ℕ} {P:Type} [Group P]
private lemma rankSet_bddAbove [Finite P] (hp:p.Prime):
  BddAbove {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}:=by
 refine⟨BZ p (Aa P),?_⟩
 rintro k ⟨H,_,hk⟩
 exact Cd hp.one_lt (hk▸H.card_le_card_group)
private lemma qInv_attained [Finite P] (hp:p.Prime):
  ∃M:Subgroup P,Qe p M∧Qp p M=Qcc p P:=by
 have hb:Qa p (⊥ :Subgroup P):=by simp[Qa]
 have hs:{k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}.Nonempty:=
  ⟨0, ⊥,hb,by simp⟩
 obtain⟨H,hH⟩:=Fx hs (rankSet_bddAbove hp)
 exact Hr (s:={c:ℕ| ∃M:Subgroup P,Qe p M∧Qp p M=c})
  ⟨Qp p H,H,hH,rfl⟩
variable {N L K M B R J:Subgroup P}
section Plane
variable {W V:Type} [Group W] [Group V]
instance [Finite W] [Finite V] (ρ:W→*MulAut V)
  (β γ:W→W→ZMod p) (t:V):Finite (BG.Qav ρ β γ t):=by
 unfold BG.Qav
 infer_instance
section Regular
variable [Fintype W] {r h j:ℕ} {D:BG.Qv W p r h} {B:BG.Qv W p h j}
 {ρ:W→*MulAut V} {β:W→W→ZMod p}
section Orbit
variable [Fact p.Prime] {U:Type} [AddCommGroup U] [Module (ZMod p) U] [Finite U]
end Orbit
variable {ι:V→W→BG.Col p r}
variable {γ:W→W→ZMod p}
end Regular
section Modules
variable {F:Type} [CommGroup F]
end Modules
end Plane
end BG
open BG
open scoped commutatorElement
variable {p:ℕ} {P:Type} [Group P] {M J:Subgroup P}
theorem Qb1 {Q:Type} [Group Q] (e:P≃*Q) {H:Subgroup P} (h:Qa p H):
  Qa p (H.map e.toMonoidHom):=by
 constructor
 ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw[←Ag, ←Ag,h.1 x hx y hy]
 ·rintro _ ⟨x,hx,rfl⟩
  rw[←AE,h.2 x hx,AB]
theorem QbX {M:Subgroup P} (hM:Qb p M)
  (hu: ∀B:Subgroup P,Qb p B→B=M) (α:MulAut P) (x:P):
  α x∈M↔x∈M:=by
 have hB:Qb p (M.map α.toMonoidHom):=by
  refine⟨⟨Qb1 α hM.1.1,?_⟩,hM.2.map _ α.surjective⟩
  rw[Bs α.injective]
  exact hM.1.2
 have he:=hu _ hB
 constructor
 ·intro h
  rw[←he] at h
  obtain⟨y,hy,hxy⟩:=Iq.mp h
  have:y=x:=α.injective (by simpa using hxy)
  exact this▸hy
 ·intro h
  rw[←he]
  exact Iq.mpr ⟨x,h,rfl⟩
theorem QA {G H:Type} [Group G] [Group H] (f:G→*H):
  Aa f.range*Aa f.ker=Aa G:=by
 rw[A3 (FB f).toEquiv.symm,
  ←Dl]
theorem QdO:
  Aa (Ac:P→*MulAut P).range*Aa (Ae P)=Aa P:=by
 rw[←Qh]
 exact QA _
theorem QdM (D:Subgroup (MulAut P)) [D.Normal]:
  ((Ac:P→*MulAut P).range⊔D).index*Aa P*Aa D=
   Aa (MulAut P) *Aa (D.comap (Ac:P→*MulAut P)):=by
 set ψ:=(Af D).comp (Ac:P→*MulAut P) with hψ
 have h1:(Ac:P→*MulAut P).range⊔D=ψ.range.comap (Af D):=by
  rw[hψ,Km,Kf,BM]
 have h2:((Ac:P→*MulAut P).range⊔D).index=ψ.range.index:=by
  rw[h1,I0 _ (Al D)]
 have h3:D.comap (Ac:P→*MulAut P)=ψ.ker:=by
  rw[hψ, ←Kt,BM]
 have h4:=QA ψ
 have h5:=ψ.range.card_mul_index
 have h6:=Dl D
 rw[h2,h3, ←h4,h6, ←h5]
 ring
lemma Qfw (hp:p.Prime) (hi:J.relIndex M=p)
  {T:Subgroup P} (hjt:J<T) (htm:T≤M):T=M:=by
 have he:=(DO _ _ _ hjt.le htm).trans hi
 have hjt':=((DC hp).mp (show J.relIndex T∣p from
  ⟨_,he.symm⟩)).resolve_left (fun h=>hjt.not_ge (CK.mp h))
 rw[hjt'] at he
 exact A1 htm (CK.mp
  (Cq hp.pos (he.trans (J7 p).symm)))
lemma Qb0 [Finite P] (hp:p.Prime) {D N:Subgroup P}
  (hD:Qa p D) (hN:N.Normal) (hDN:D⊔N= ⊤):
  ⁅(⊤ :Subgroup P), ⊤⁆ ≤N∧(∀x:P,x^p∈N)∧frattini P≤N:=by
 have hc: ⁅(⊤ :Subgroup P), ⊤⁆ ≤N:=
  Gj
   ((sup_comm N D).trans hDN)
   ⟨⟨fun x y=>Ad (hD.1 x x.property y y.property)⟩⟩
 have hw (x:P):x^p∈N:=by
  obtain⟨d,hd,n,hn,rfl⟩:=C2.mp (hDN.ge (By x))
  rw[←Ai,Ey,Kp,
   (Ai _).mpr hn,AD, ←Ey,
   hD.2 _ hd,Ai]
  exact N.one_mem
 refine⟨hc,hw,?_⟩
 intro x hx
 by_contra hxn
 obtain⟨J,_,_,hi,hxj,_⟩:=BG.Qaq hp E3 hc (fun n _=>hw n)
  (By x) hxn
 have hJ:IsCoatom J:=⟨fun he=>hxj (he.ge (By _)),
  fun _ hj=>Qfw hp hi hj E3⟩
 exact hxj (Ch hJ hx)
lemma Qf9 [Finite P] (hp:p.Prime) (hE:Qam p P)
  (hS:Qo p P) {D N:Subgroup P} (hD:Qe p D) (hN:N.Normal)
  (hDN:D⊔N= ⊤):Aa P≤p*Aa N:=by
 obtain⟨hc,hw,hf⟩:=Qb0 hp hD.1 hN hDN
 obtain⟨L,K,b,_⟩:=BG.QaU hp hE.1
  (show(⊤ :Subgroup P).Normal from inferInstance)
 have hkn:K≤N:=by
  rw[b.base]
  refine BE (BE ?_ hc) ((Ed _).mpr ?_)
  ·intro z hz
   obtain⟨_,hzc,hzp⟩:=(b.soc z).mp hz
   exact hf (hS z (Ah.mpr fun g=>hzc g (By _)) hzp)
  ·rintro _ ⟨x,_,rfl⟩
   exact hw x
 have hi:N.index≤p:=by
  rw[←N.relIndex_top_right, ←hDN,CY]
  by_cases hdk:D≤K
  ·rw[CK.mpr (hdk.trans hkn)]
   exact hp.one_lt.le
  have he:=(BG.Qfi hp hE inferInstance b hD E3 hdk).1
  exact(relIndex_le_of_le_left hkn (he.symm▸hp.ne_zero)).trans he.le
 rw[←N.index_mul_card]
 exact Bp _ hi
lemma QdN [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hj:J.Normal):
  ∃N:Subgroup P,N.Normal∧ ∀y:P,
   y∈N↔(∀g:P, ⁅g,y⁆ ∈J)∧y^p∈J:=by
 obtain⟨S,_,b,_⟩:=BG.QaU hp (hP.to_quotient J)
  (show(⊤ :Subgroup (P⧸J)).Normal from inferInstance)
 let q:=Af J
 have:=b.ln
 refine⟨S.comap q,inferInstance,?_⟩
 intro y
 rw[mem_comap,b.soc]
 have hker (z:P):z∈J↔q z=1:=(Ai z).symm
 have comm (g:P): ⁅g,y⁆ ∈J↔q g*q y=q y*q g:=by
  rw[hker,CA,AJ]
 rw[hker (y^p),AE]
 constructor
 ·rintro⟨_,hc,he⟩
  exact⟨fun g=>(comm g).mpr (hc _ (By _)),he⟩
 ·rintro⟨hc,he⟩
  refine⟨By _,?_,he⟩
  intro z _
  obtain⟨g,rfl⟩:=(show Av q from Al J) z
  exact(comm g).mp (hc g)
lemma eq5 [Finite P] (hp:p.Prime) (hE:Qam p P) (hz:Q6 p P)
  (hr:p<Aa (Ae P)) (hM:Qe p M)
  (hc:Am (M:Set P)=M) (hj:J.Normal) (hjm:J≤M)
  (hi:J.relIndex M=p) (hzj:Ae P≤J) (hmj: ⁅(⊤ :Subgroup P),M⁆ ≤J)
  {x:P} (hx:Ac x∈BG.Qg M J J Bk):x∈M:=by
 by_contra hxm
 have ha:Qa p J:=
  ⟨fun u hu v hv=>hM.1.1 u (hjm hu) v (hjm hv),fun u hu=>hM.1.2 u (hjm hu)⟩
 have hxp:x^p∈J:=by
  apply hzj
  rw[←Qh,Au,AE]
  exact(BG.Qn ha Bk M).elem.2 _ hx
 obtain⟨T,ht,ht'⟩:=QdN hp hE.1 hj
 let N:=T⊓Am (J:Set P)
 have hmn:M≤N:=by
  intro m hm
  refine⟨(ht' m).mpr ⟨fun g=>DD.mp hmj g (By _) m hm,?_⟩,
   fun j hj'=>hM.1.1 j (hjm hj') m hm⟩
  rw[hM.1.2 m hm]
  exact J.one_mem
 have hxn:x∈N:=by
  refine⟨(ht' x).mpr ⟨?_,hxp⟩,?_⟩
  ·intro g
   rw[←F9]
   exact J.inv_mem (hx.1 g)
  ·intro j hj'
   exact(An.mp (show x*j*x⁻¹=j from hx.2.2 j hj')).symm
 have hn:N.Normal:=inferInstance
 obtain⟨L,K,b,_⟩:=BG.QaU hp hE.1 hn
 have hjl:J≤L:=by
  intro j hj'
  exact(b.soc j).mpr ⟨hmn (hjm hj'),fun n hn'=>(hn'.2 j hj').symm,ha.2 j hj'⟩
 have hl:L=J:=by
  by_contra h
  have hlm:=Qfw hp hi (B1 hjl (Kb h)) (BG.Qfj hp hE.1 b hM hmn)
  apply hxm
  rw[←hc]
  intro m hm
  exact(((b.soc m).mp (hlm.ge hm)).2.1 x hxn).symm
 have hkj:K≤J:=by
  rw[b.base]
  refine BE (BE hl.le (DD.mpr ?_)) ((Ed _).mpr ?_)
  ·exact fun g _ n hn'=>((ht' n).mp hn'.1).1 g
  ·rintro _ ⟨n,hn',rfl⟩
   exact((ht' n).mp hn'.1).2
 have hmk: ¬M≤K:=fun h=>hp.ne_one
  (hi.symm.trans (CK.mpr (h.trans hkj)))
 obtain⟨_,R,r,_⟩:=BG.Qfi hp hE hn b hM hmn hmk
 have hne:M⊔K≠N:=fun h=>hxm ((BE Bk (hkj.trans hjm)) (h.ge hxn))
 have hbd:=(r.large hne).trans (BK r.le)
 have hs:QaN p P=Aa (Ae P):=
  A3 (FF fun z=>⟨fun h=>h.1,fun h=>⟨h,hz z h⟩⟩)
 rw[hl,hs, ←BG.Qq hjm,hi] at hbd
 exact hr.not_ge (A8 hbd AO)
lemma QhP [Finite P] (hp:p.Prime) (hE:Qam p P) (hS:Qo p P)
  (hz:Q6 p P) (hr:p<Aa (Ae P)) (hM:Qb p M)
  (hch:M.Characteristic) (hc:Am (M:Set P)=M):
  ∃D:Subgroup (MulAut P),Qe p D∧D.Normal∧
   D.comap (Ac:P→*MulAut P)=M:=by
 obtain⟨J,hj,hjm,hi,hs⟩:=BG.Qat hp hE hS hM.1 hch
 have hjn:J.Normal:=inferInstance
 have hlt:J<M:=⟨hjm,fun h=>hp.ne_one (hi.symm.trans (CK.mpr h))⟩
 obtain⟨T,hjt,htm,hti,hact,_⟩:=BG.QW hp hE.1 hE.1 Ac hlt
  (fun g x hx=>hjn.conj_mem x hx g) (fun g x hx=>hM.2.conj_mem x hx g)
 have et:J=T:=AH hjt (Bl
  (show Aa T*p≤Aa J*p by
   rw[←hti,BG.Qq htm,hti, ←hi,BG.Qq hjm]) hp.pos)
 subst T
 have hmj: ⁅(⊤ :Subgroup P),M⁆ ≤J:=
  DD.mpr fun g _ m hm=>hact g m hm
 have ha:Qa p J:=
  ⟨fun u hu v hv=>hM.1.1.1 u (hjm hu) v (hjm hv),fun u hu=>hM.1.1.2 u (hjm hu)⟩
 have hsize:=BG.QaT hp hE.1 hM hjn hjm hi hs
 refine⟨BG.Qg M J J Bk,BG.QdE hp hE (BG.Qn ha Bk M).elem
  hM.1 hsize,BG.QbE hch hj hj Bk,A1 ?_ ?_⟩
 ·exact fun x hx=>eq5 hp hE hz hr hM.1 hc hjn hjm hi (fun z h=>hs z h (hz z h)) hmj hx
 ·intro x hx
  have fix (y:P) (hy:y∈M):Ac x y=y:=
   An.mpr (hM.1.1.1 x hx y hy)
  refine⟨?_,?_,fun j hj'=>fix j (hjm hj')⟩
  ·intro g
   change⁅x,g⁆ ∈J
   rw[←F9]
   exact J.inv_mem (DD.mp hmj g (By _) x hx)
  ·intro y hy
   rw[fix y hy,AX]
   exact El _
end SC31
open SC31
variable {p:ℕ} {P:Type} [Group P]
theorem Q8 [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hS:Qo p P) (hSA:Qo p (MulAut P)) (hz:Q6 p P)
  (hr:p<Aa (Ae P)) {M:Subgroup P} (hM:Qb p M)
  (hu: ∀B:Subgroup P,Qb p B→B=M) (hc:Am (M:Set P)=M):
  Aa P<Aa (MulAut P):=by
 have hch:M.Characteristic:=AM.mpr
  (fun a x hx=>(QbX hM hu a x).mpr hx)
 obtain⟨D,hD,hDn,hker⟩:=QhP hp hE hS hz hr hM hch hc
 have hcnt:=QdM (P:=P) D
 rw[hker,hD.2,hE.2.2.2, ←hM.1.2] at hcnt
 have hMpos:0<Aa M:=AO
 have hcnt':((Ac:P→*MulAut P).range⊔D).index*Aa P=
   Aa (MulAut P):=B2 hMpos hcnt
 by_contra! hlt
 have hPpos:0<Aa P:=AO
 have hi0:((Ac:P→*MulAut P).range⊔D).index≠0:=
  Jm
 have hi1:((Ac:P→*MulAut P).range⊔D).index=1:=by
  by_contra h
  have h2:2≤((Ac:P→*MulAut P).range⊔D).index:=by omega
  nlinarith
 have htop:D⊔(Ac:P→*MulAut P).range= ⊤ :=by
  rw[sup_comm]
  exact En.mp hi1
 have hb:=Qf9 hp hEA hSA hD Qa1 htop
 have hI:=QdO (P:=P)
 have hIpos:0<Aa (Ac:P→*MulAut P).range:=AO
 rw[hi1,AK] at hcnt'
 nlinarith
end Proved_noDrop_selfCentralizing
section Proved_noDrop_bigCentralizer
variable {p:ℕ} {P:Type} [Group P]
namespace Line31
variable {M:Subgroup P}
variable {L J:Subgroup P}
namespace Cyc
variable {p:ℕ} {W F:Type} [Group W] [CommGroup F]
variable (ρ:W→*MulAut F) (u:W)
variable {ρ u}
variable {U:Subgroup W}
end Cyc
end Line31
namespace BigOrder31
abbrev QbA (G:Type) [Group G]:Subgroup (MulAut G):=
 (Ac:G→*MulAut G).range
theorem Q4 (G:Type) [Group G]:
  (Ac:G→*MulAut G).ker=Ae G:=by
 ext x
 rw[Au,Ah]
 constructor
 ·intro h y
  exact(An.mp
   (show x*y*x⁻¹=y from Aw h y)).symm
 ·intro h
  exact Ay fun y=>An.mpr (h y).symm
theorem Qgm (G:Type) [Group G]:(QbA G).Normal:=by
 constructor
 rintro _ ⟨x,rfl⟩ a
 refine⟨a x,?_⟩
 apply Ay
 intro y
 simp only[Aq,As,Ag,AG,BA]
theorem Qhi (G:Type) [Group G]:
  Aa (QbA G) *Aa (Ae G)=Aa G:=by
 rw[←Q4]
 exact SC31.QA _
theorem QeP {G H:Type} [Group G] [Group H] (f:G→*H) {M:Subgroup G}
  (hle:f.ker≤M):Aa (M.map f) *Aa f.ker=Aa M:=by
 have h:=SC31.QA (f.comp M.subtype)
 have hr:(f.comp M.subtype).range=M.map f:=by
  ext y
  exact⟨fun⟨x,hx⟩=>⟨x,x.property,hx⟩,fun⟨x,hx,e⟩=>⟨⟨x,hx⟩,e⟩⟩
 have hk:(f.comp M.subtype).ker=f.ker.subgroupOf M:=rfl
 rw[hr,hk,A3 (Iw hle).toEquiv] at h
 exact h
theorem QfE [Finite P] {D:Subgroup (MulAut P)} (hn:D.Normal)
  {M:Subgroup P} (hd:Aa D=Aa M) {t:ℕ}
  (hk:Aa (D.comap Ac)=t*Aa M):
  Aa (MulAut P) *t=(QbA P⊔D).index*Aa P:=by
 have h:(D.comap Ac).index* (QbA P⊔D).index=D.index:=by
  rw[index_comap, ←CY (QbA P) D]
  exact IN Bc
 calc
  _=(D.comap Ac).index* (QbA P⊔D).index*Aa M*t:=by
   rw[h, ←hd,B0]
  _=(QbA P⊔D).index* ((D.comap Ac).index* (t*Aa M)):=by ring
  _=_:=by rw[←hk,B0]
theorem QcV [Finite P] {M:Subgroup P} (hm:Qb p M)
  (hu: ∀B:Subgroup P,Qb p B→B=M):M.Characteristic:=by
 rw[G5]
 intro a
 apply hu
 refine⟨⟨?_,(Bs a.injective).trans hm.1.2⟩,
  hm.2.map _ a.surjective⟩
 constructor
 ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw[←Ag, ←Ag,hm.1.1.1 _ hx _ hy]
 ·rintro _ ⟨x,hx,rfl⟩
  rw[←AE,hm.1.1.2 _ hx,AB]
theorem QgT {M L:Subgroup P} (hm:Qa p M) (hl:Qa p L)
  (hc: ∀x∈M, ∀y∈L,Commute x y):
  Qa p (M⊔L):=by
 have h: ∀x y,Commute (M.subtype x) (L.subtype y):=
  fun x y=>hc _ x.property _ y.property
 have hr:=D6 M.subtype L.subtype h
 rw[Er,Er] at hr
 rw[←hr]
 constructor
 ·rintro _ ⟨⟨m,l⟩,rfl⟩ _ ⟨⟨n,k⟩,rfl⟩
  rw[←Ag, ←Ag]
  congr 1
  exact Bq (Ad (hm.1 _ m.property _ n.property))
   (Ad (hl.1 _ l.property _ k.property))
 ·rintro _ ⟨⟨m,l⟩,rfl⟩
  rw[←AE]
  have e:(m,l)^p=(1:M×L):=Bq (Ad (hm.2 _ m.property))
   (Ad (hl.2 _ l.property))
  rw[e,AB]
theorem Qbd [Finite P] (hp:p.Prime) (hg:IsPGroup p P)
  (hz:Q6 p P) {M:Subgroup P} (hm:Qe p M):Ae P≤M:=by
 have h:Qa p (Ae P):=
  ⟨fun x _ y hy=>Ah.mp hy x,hz⟩
 have he:=QgT hm.1 h (fun x _ y hy=>Ah.mp hy x)
 have hs:M=M⊔Ae P:=AH BQ
  ((Above30.Qa8 hp hg he).trans hm.2.ge)
 exact Bc.trans hs.ge
def QaH (K L:Subgroup P) (hle:L≤K):Subgroup (MulAut P) where
 carrier:={a|(∀x∈K,a x=x)∧ ∀y:P,a y*y⁻¹∈L}
 one_mem':=⟨fun _ _=>rfl,fun y=>by simp⟩
 mul_mem':=by
  intro a b ha hb
  refine⟨fun x hx=>by rw[Aq,hb.1 x hx,ha.1 x hx],?_⟩
  intro y
  have h:=ha.1 _ (hle (hb.2 y))
  rw[Ag,AG] at h
  rw[Aq, ←Ck (a y) y⁻¹, ←Ak,h]
  exact L.mul_mem (hb.2 y) (ha.2 y)
 inv_mem':=by
  intro a ha
  refine⟨fun x hx=>by
   exact(Aj (fun y=>a⁻¹ y) (ha.1 x hx)).symm.trans (Ei _ a x),?_⟩
  intro y
  simpa using L.inv_mem (ha.2 (a⁻¹ y))
abbrev Qd9 (M:Subgroup P):=QaH M M Bk
abbrev Qaj (M:Subgroup P):=(Qd9 M).comap Ac
theorem Qfd {K L:Subgroup P} {hle:L≤K} {a b:MulAut P}
  (ha:a∈QaH K L hle) (hb:b∈QaH K L hle) (y:P):
  (a*b) y*y⁻¹=(b y*y⁻¹) * (a y*y⁻¹):=by
 have h:=ha.1 _ (hle (hb.2 y))
 rw[Ag,AG] at h
 rw[Aq, ←h]
 group
theorem QbO {K L:Subgroup P} (hle:L≤K) (hl:Qa p L):
  Qa p (QaH K L hle):=by
 constructor
 ·intro a ha b hb
  apply MulEquiv.ext
  intro x
  apply mul_right_cancel (b:=x⁻¹)
  rw[Qfd ha hb,Qfd hb ha,hl.1 _ (hb.2 x) _ (ha.2 x)]
 ·intro a ha
  apply MulEquiv.ext
  intro x
  have act (n:ℕ):(a^n) x*x⁻¹=(a x*x⁻¹)^n:=by
   induction n with
   |zero=>simp
   |succ n ih=>
    rw[pow_succ',Qfd ha ((QaH K L hle).pow_mem ha n),ih,pow_succ]
  exact mul_inv_eq_one.mp ((act p).trans (hl.2 _ (ha.2 x)))
theorem Qhj {M:Subgroup P} (hc:M.Characteristic):(Qd9 M).Normal:=by
 have h: ∀a:MulAut P, ∀x∈M,a x∈M:=
  fun a _ hx=>AM.mp hc a hx
 constructor
 intro b hb a
 constructor
 ·intro x hx
  rw[Aq,Aq,hb.1 _ (h a⁻¹ x hx),BA]
 ·intro x
  simpa only[Ag,AG,BA,Aq] using
   h a _ (hb.2 (a⁻¹ x))
theorem Qfe {M:Subgroup P} (hm:Qb p M):M≤Qaj M:=by
 intro m h
 refine⟨fun x hx=>An.mpr (hm.1.1.1 m h x hx),?_⟩
 intro y
 rw[As,Ak m y,Ak m]
 exact M.mul_mem h (hm.2.conj_mem _ (M.inv_mem h) y)
theorem QeO (M:Subgroup P):Qaj M≤Am (M:Set P):=by
 intro x hx
 exact AC.mpr fun y hy=>
  (An.mp (show x*y*x⁻¹=y from hx.1 y hy)).symm
theorem Qh0 [Finite P] (hp:p.Prime) (hg:IsPGroup p P) {M:Subgroup P}
  (hm:Qb p M) (hc:M<Am (M:Set P)):
  M<Qaj M:=by
 have:M.Normal:=hm.2
 let q:=Af M
 let C:=Am (M:Set P)
 have:(C.map q).Normal:=(normal_centralizer (H:=M)).map q
  (Al M)
 have hn:C.map q≠ ⊥ :=by
  rw[ne_eq,Dt,show q.ker=M from BM M]
  exact hc.not_ge
 obtain⟨_,⟨x,hx,rfl⟩,hz,hne⟩:=Qai hp (hg.to_quotient M) _ hn
 refine B1 (Qfe hm) fun he=>hne ((Ai x).mpr ?_)
 rw[he]
 refine⟨fun y hy=>An.mpr (AC.mp hx y hy).symm,?_⟩
 intro y
 apply(Ai _).mp
 change q (Ac x y*y⁻¹)=1
 rw[As,Ag,Ag,Ag,AG,AG,
  ←Ah.mp hz (q y),Ax,AX]
theorem QhY {M:Subgroup P} (hn:M.Normal):
  Qd9 M=Above30.QbI M⊓Above30.QJ M:=by
 ext a
 constructor
 ·intro h
  refine⟨h.1,fun x=>?_⟩
  simpa only[CT,Ak,Bm,AD] using
   hn.conj_mem _ (h.2 x) x⁻¹
 ·intro h
  refine⟨h.1,fun x=>?_⟩
  simpa only[←Ak,AX,AK] using
   hn.conj_mem _ (h.2 x) x
theorem QhX [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : Qb p M) (hc : M < Am (M : Set P)) :
    Aa M ≤ Aa (Qd9 M) := by
  have : M.Normal := hm.2
  obtain ⟨U, hu, hz, ht⟩ := Above30.QbQ hp hg hc
  rw [QhY hm.2]
  exact (Above30.Qz hp hg hm.1.1 hm.2 Bk U hu hz ht).1
theorem Qb4 [Finite P] (hp : p.Prime) (hg : IsPGroup p P)
    {M N : Subgroup P} (hm : Qb p M) (heq : Aa (Qd9 M) = Aa M)
    (hle : M ≤ N)
    (hc : N ≤ Am (M : Set P)) (hpow : ∀ x ∈ N, x ^ p ∈ M) :
    Aa N ≤ p * Aa M := by
  have : M.Normal := hm.2
  rcases hle.eq_or_lt with e|hlt
  · rw [← e]
    exact HI _ hp.pos
  obtain ⟨U, hu, hz, ht⟩ := Above30.QbQ hp hg (hlt.trans_le hc)
  rw [QhY hm.2] at heq
  have hn := (Above30.Qz hp hg hm.1.1 hm.2 Bk U hu hz ht).2 heq
  have hsub : N ≤ U.comap (Af M) := by
    intro x hx
    by_contra h
    obtain ⟨m,hm',he⟩ := hn x h (hpow x hx) 1 M.one_mem (FI x)
    have hxm := BG.Ql hp hg hm.1 he
      ((Am (M : Set P)).mul_mem (hc hx) (hc (hle hm')))
    exact h (CI M U ((M.mul_mem_cancel_right hm').mp hxm))
  exact (Ar (Fo hsub)
    (Gu hsub)).trans_eq
      (by rw [Above30.QaC,hu])
theorem Qjc [Finite P] (hp:p.Prime) (he:Qam p P)
  (hz:Q6 p P) {M:Subgroup P} (hm:Qb p M) (hchar:M.Characteristic)
  (hc:M<Am (M:Set P)):
  Qb p (Qd9 M)∧Aa (Qaj M)=p*Aa M∧
   Aa (MulAut P) *p=(QbA P⊔Qd9 M).index*Aa P:=by
 have:Fact p.Prime:=⟨hp⟩
 have hdel:Qa p (Qd9 M):=QbO Bk hm.1.1
 have hcard:Aa (Qd9 M)=Aa M:=A1
  (by rw[hm.1.2, ←he.2.2.2];exact Above30.Qa8 hp he.2.1 hdel) (QhX hp he.1 hm hc)
 have hn:=Qhj hchar
 have hlt:=Qh0 hp he.1 hm hc
 have hupper:Aa (Qaj M)≤p*Aa M:=by
  apply Qb4 hp he.1 hm hcard hlt.le (QeO M)
  intro x hx
  apply Qbd hp he.1 hz hm.1
  rw[←Q4,Au,AE]
  exact hdel.2 _ hx
 have heq:Aa (Qaj M)=p*Aa M:=by
  obtain⟨i,hi⟩:=(he.1.to_subgroup M).exists_card_eq
  obtain⟨j,hj⟩:=(he.1.to_subgroup (Qaj M)).exists_card_eq
  have hij:i<j:=by
   by_contra! h
   exact hlt.ne (AH hlt.le (by
    rw[hi,hj];exact Cr hp.pos h))
  apply A1 hupper
  rw[hi,hj,←A6]
  exact Cr hp.pos hij
 exact⟨⟨⟨hdel,by rw[hcard,hm.1.2,he.2.2.2]⟩,hn⟩,heq,QfE hn hcard heq⟩
theorem QcR {M:Subgroup P} [M.Normal] (hz:Ae P≤M)
  (hc:M<Am (M:Set P)): ¬IsCyclic (P⧸M):=by
 intro h
 let q:=Af M
 obtain⟨w,hw⟩:=DT (G:=P⧸M)
 obtain⟨y,rfl⟩:=(Al M) w
 have express (g:P): ∃n:ℤ,(y^n)⁻¹*g∈M:=by
  obtain⟨n,hn⟩:=hw (q g)
  exact⟨n,DG.mp ((Cg q y n).trans hn)⟩
 obtain⟨x,hx,hne⟩:=Ij hc
 obtain⟨n,hn⟩:=express x
 have hy:y^n∈Am (M:Set P):=by
  simpa using(Am (M:Set P)).mul_mem hx
   ((Am (M:Set P)).inv_mem (hc.le hn))
 have hz':y^n∈Ae P:=by
  apply Ah.mpr
  intro g
  obtain⟨k,hk⟩:=express g
  have h1:Commute (y^k) (y^n):=(Dx y).zpow_zpow k n
  have h2:Commute ((y^k)⁻¹*g) (y^n):=AC.mp hy _ hk
  simpa using(h1.mul_left h2).eq
 exact hne (by simpa using M.mul_mem (hz hz') hn)
theorem QdT [Finite P] (hp:p.Prime) {H:Subgroup P}
  (hi:H.index=p):IsCoatom H:=by
 refine⟨fun h=>hp.ne_one (hi.symm.trans (En.mpr h)),?_⟩
 intro K h
 rcases(DC hp).mp ((index_dvd_of_le h.le).trans (D1 hi)) with h1|h2
 ·exact En.mp h1
 have e:Aa H=Aa K:=by
  apply Iu hp.pos
  calc
   _=Aa P:=by rw[←hi,B0]
   _=_:=by rw[←h2,B0]
 exact(h.ne (AH h.le e.ge)).elim
section Translations
variable {M:Subgroup P} [M.Normal]
def QaS {R:Subgroup P} (hz:R≤M) (hr:R≤Ae P)
  (f:(P⧸M)→*R):MulAut P:=
 let t:=R.subtype.comp (f.comp (Af M))
 have tk (x:P):t (t x)=1:=by
  have ht:Af M (t x)=1:=
   (Ai _).mpr (hz (f (Af M x)).property)
  change R.subtype (f (Af M (t x)))=1
  rw[ht,AB,AB]
 {toFun:=fun x=>x*t x
  invFun:=fun x=>x/t x
  left_inv:=by intro x;simp[tk]
  right_inv:=by intro x;simp[tk]
  map_mul':=by
   intro x y
   have hx:t x∈Ae P:=hr (f (Af M x)).property
   rw[Ag,Ak,Ak, ←Ak y,Ah.mp hx y,Ak]}
theorem Qbm {R:Subgroup P} (hz:R≤M) (hr:R≤Ae P):
  Ap (QaS hz hr):=by
 intro f g e
 apply A7
 intro w
 obtain⟨x,rfl⟩:=Al M w
 exact Ad (Bx (a:=x) (Aw e x))
abbrev Qa4 (hz:Ae P≤M):=QaS hz Bk
theorem Qfc (hz:Ae P≤M):Ap (Qa4 hz):=
 Qbm hz Bk
theorem Qbl [Finite P] {R:Subgroup P} (hz:R≤M) (hr:R≤Ae P):
  Aa ((P⧸M)→*R)≤Aa (QaH M R hz):=by
 have hmem (f:(P⧸M)→*R):QaS hz hr f∈QaH M R hz:=by
  constructor
  ·intro x h
   change x* (f (Af M x):P)=x
   rw[show Af M x=1 from (Ai x).mpr h,AB]
   exact AD _
  ·intro x
   change x* (f (Af M x):P) *x⁻¹∈R
   rw[Ah.mp (hr (f _).property),Ax]
   exact(f _).property
 exact Ar (fun f=>⟨QaS hz hr f,hmem f⟩)
  fun _ _ e=>Qbm hz hr (Aj Az e)
theorem Qer (hz:Ae P≤M) (f:(P⧸M)→*Ae P):
  QbA P⊔Qd9 M≤Am ({Qa4 hz f}:Set (MulAut P)):=by
 let q:=Af M
 have test (a:MulAut P) (ha: ∀x:P,(f (q (a x)):P)=a (f (q x))):
   a∈Am ({Qa4 hz f}:Set (MulAut P)):=by
  apply AC.mpr
  rintro _ rfl
  apply Ay
  intro x
  change a x* (f (q (a x)):P)=a (x* (f (q x):P))
  rw[Ag,ha]
 apply BE
 ·rintro _ ⟨g,rfl⟩
  apply test
  intro x
  have hf:f (q (Ac g x))=f (q x):=by
   have e:f (q g) *f (q x)=f (q x) *f (q g):=
    Ad (Ah.mp (f (q x)).property _)
   rw[As,Ag,Ag,AG,Ag,Ag,
    AG,e,Ax]
  rw[hf,As,Ah.mp (f (q x)).property g,Ax]
 ·intro a ha
  apply test
  intro x
  have he:q (a x)=q x:=Gw.mpr
   (by rw[div_eq_mul_inv];exact ha.2 x)
  rw[he,ha.1 _ (hz (f (q x)).property)]
theorem QcP (hz:Ae P≤M) (f:(P⧸M)→*Ae P)
  (a:MulAut P) (hgen:(QbA P⊔Qd9 M)⊔At a= ⊤)
  (ha: ∀x:P,(f (Af M (a x)):P)=a (f (Af M x))):
  Qa4 hz f∈Ae (MulAut P):=by
 have h:(⊤ :Subgroup (MulAut P))≤Am ({Qa4 hz f}:Set (MulAut P)):=by
  rw[←hgen]
  refine BE (Qer hz f) (Ba.mpr (AC.mpr ?_))
  rintro _ rfl
  apply Ay
  intro x
  change a x* (f (Af M (a x)):P)=
   a (x* (f (Af M x):P))
  rw[Ag,ha]
 exact Ah.mpr fun b=>
  (AC.mp (h (By b)) _ rfl).symm
end Translations
section Jordan
variable {X Y:Type} [Group X] [Group Y]
local instance finiteHom [Finite X] [Finite Y]:Finite (X→*Y):=
 BH (fun f:X→*Y=>(f:X→Y)) Cu
theorem Qbn [Finite X] (hp:p.Prime) (hg:IsPGroup p X)
  {H:Subgroup X} (hc:IsCoatom H):H.Normal∧H.index=p:=by
 have:Fact p.Prime:=⟨hp⟩
 have:Ao X:=hg.isNilpotent
 have hn:=HV.mp
  (hc.2 _ (BI H (G1.mpr hc.1)))
 refine⟨hn,?_⟩
 have:Nontrivial (X⧸H):=AI.mp fun h=>
  hc.1 (AQ H h)
 obtain⟨k,hk,he⟩:=(hg.to_quotient H).nontrivial_iff_card.mp this
 obtain⟨x,hx⟩:=AV (G:=X⧸H) p
  (by rw[he];exact Cf _ hk.ne')
 let q:=Af H
 have hq:=Al H
 have hkq:q.ker=H:=BM H
 have hgt:H<(At x).comap q:=by
  refine B1 (hkq.ge.trans (ker_le_comap q _)) fun h=>?_
  obtain⟨y,hy⟩:=hq x
  have hy':y∈H:=h.ge (show q y∈At x by rw[show q y=x from hy];exact AU _)
  have he':x=1:=hy.symm.trans ((Ai _).mpr hy')
  exact(Bb.mp hx).2 he'
 have htop:At x= ⊤ :=comap_injective hq ((hc.2 _ hgt).trans (comap_top q).symm)
 rw[JL,←Ig,←htop,AZ,hx]
theorem QdV [Finite X] (hp:p.Prime) (hg:IsPGroup p X):
  Qa p (⊤ :Subgroup (X⧸frattini X)):=by
 have:Fact p.Prime:=⟨hp⟩
 have hall (z:X) (hz: ∀(H:Subgroup X),IsCoatom H→z∈H):z∈frattini X:=by
  change z∈ ⨅H∈{H:Subgroup X|IsCoatom H},H
  simp only[Fn,IY]
  exact hz
 constructor
 ·intro a _ b _
  obtain⟨x,rfl⟩:=Al (frattini X) a
  obtain⟨y,rfl⟩:=Al (frattini X) b
  rw[←Ag,←Ag]
  apply DG.mpr
  apply hall
  intro H h
  obtain⟨hn,hi⟩:=Qbn hp hg h
  have:IsCyclic (X⧸H):=C9 (H.index_eq_card.symm.trans hi)
  apply DG.mp
  let r:=Af H
  change r (x*y)=r (y*x)
  rw[Ag,Ag]
  obtain⟨g,hg⟩:=DT (G:=X⧸H)
  obtain⟨i,hi⟩:=hg (r x)
  obtain⟨j,hj⟩:=hg (r y)
  rw[←hi,←hj]
  exact(Dx g).zpow_zpow i j
 ·intro a _
  obtain⟨x,rfl⟩:=Al (frattini X) a
  rw[←AE]
  apply(Ai _).mpr
  apply hall
  intro H h
  obtain⟨hn,hi⟩:=Qbn hp hg h
  apply(Ai _).mp
  change Af H (x^p)=1
  rw[AE]
  exact AS.mp ((_root_.orderOf_dvd_natCard _).trans
   (D1 (H.index_eq_card.symm.trans hi)))
theorem Qfg [Finite X] (hp:p.Prime) (hg:IsPGroup p X)
  (hn: ¬IsCyclic X):
  Qa p (⊤ :Subgroup (X⧸frattini X))∧p<Aa (X⧸frattini X):=by
 have:Fact p.Prime:=⟨hp⟩
 refine⟨QdV hp hg,?_⟩
 by_contra! h
 have hcy:IsCyclic (X⧸frattini X):=by
  rcases subsingleton_or_nontrivial (X⧸frattini X) with h0|h0
  ·exact EI
  obtain⟨n,hn,he⟩:=(hg.to_quotient (frattini X)).nontrivial_iff_card.mp h0
  exact C9 (A1 h (by rw[he];exact Hz hn.ne' p))
 obtain⟨w,hw⟩:=DT (G:=X⧸frattini X)
 let q:=Af (frattini X)
 obtain⟨x,rfl⟩:=Al (frattini X) w
 apply hn
 refine _root_.isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x,frattini_nongenerating ?_⟩
 apply(Kn _).mpr
 intro y
 obtain⟨n,hn⟩:=hw (q y)
 have hm:(x^n)⁻¹*y∈frattini X:=DG.mp ((Cg q x n).trans hn)
 simpa using I6 (show x^n∈At x from A2.mpr ⟨n,rfl⟩) hm
section Linearize
theorem QcQ (hx:Qa p (⊤ :Subgroup X)) (x:Additive X):p•x=0:=by
 apply DM.injective
 rw[HK,hx.2 _ (By _)]
 rfl
theorem Qgk {X Y:Type} [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]
  [hp:Fact p.Prime] [Module (ZMod p) (Additive X)] [Module (ZMod p) (Additive Y)]
  {k:ℕ} (hd:p^k≤Aa X):Aa Y^k≤Aa (X→*Y):=by
 have:JP (ZMod p) (Additive X):=Hy
 have h:=A3 (D0 (ZMod p) (Additive X)).equivFun.toEquiv
 rw[Ci,Eh,Dn (α:=ZMod p),JH] at h
 rw[A3 (AR (α:=X)),h] at hd
 have hk:=(DW hp.out.one_lt).mp hd
 let e:(X→*Y)≃(Fin (BP (ZMod p) (Additive X))→Additive Y):=
  Eu.trans ((I7 p).toEquiv.trans
   ((D0 (ZMod p) (Additive X)).constr (ZMod p)).symm.toEquiv)
 rw[A3 e,Ci,Eh,A3 (AR (α:=Y))]
 exact Cr AO hk
abbrev Q1 (hx:Qa p (⊤ :Subgroup X)):CommGroup X:=
 {‹Group X›with mul_comm:=fun x y=>hx.1 x (By _) y (By _)}
theorem Qgl [Finite X] [Finite Y] (hp:p.Prime)
  (hx:Qa p (⊤ :Subgroup X)) (hy:Qa p (⊤ :Subgroup Y))
  {k:ℕ} (hd:p^k≤Aa X):Aa Y^k≤Aa (X→*Y):=by
 let gx:=Q1 hx
 let gy:=Q1 hy
 have:Fact p.Prime:=⟨hp⟩
 let mx:Module (ZMod p) (Additive X):=B6 (QcQ hx)
 let my:Module (ZMod p) (Additive Y):=B6 (QcQ hy)
 exact Qgk hd
end Linearize
theorem Qeu (N:Subgroup X) [N.Normal]:
  Ap (fun f:(X⧸N)→*Y=>f.comp (Af N)):=by
 intro f g e
 apply A7
 intro w
 obtain⟨x,rfl⟩:=Al N w
 exact Aw e x
theorem Qap (hz:Q6 p P):Qa p (⊤ :Subgroup (Ae P)):=
 ⟨fun x _ y _=>Ad (Ah.mp y.property x),
  fun x _=>Ad (hz _ x.property)⟩
theorem Qh1 [Finite P] (hp : p.Prime) (hg : IsPGroup p P) (hz : Q6 p P)
    {M : Subgroup P} [M.Normal] (hzM : Ae P ≤ M) (hc : M < Am (M : Set P))
    (ht : QbA P ⊔ Qd9 M = ⊤) : Aa (Ae P) ^ 2 ≤ Aa (Ae (MulAut P)) := by
  obtain ⟨hx,hd⟩ := Qfg hp (hg.to_quotient M) (QcR hzM hc)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := ((hg.to_quotient M).to_quotient (frattini (P ⧸ M))).exists_card_eq
  have h := Qgl hp hx (Qap hz) (k := 2) (by
    rw [hi] at hd ⊢
    have hi' : 1 < i := (G6 hp.one_lt).mp (by simpa using hd)
    exact Cr hp.pos hi')
  let lift : ((P ⧸ M) →* Ae P) → Ae (MulAut P) := fun f =>
    ⟨Qa4 hzM f, QcP hzM f 1 (by simp [ht]) (fun _ => rfl)⟩
  exact h.trans ((Ar _ (Qeu (Y := Ae P)
    (frattini (P ⧸ M)))).trans (Ar lift fun _ _ e =>
      Qfc hzM (Aj Az e)))
end Jordan
section Budget
theorem QcS [Finite P] (hp:p.Prime) (hz:Q6 p P)
  {J:Subgroup P} [J.Normal] (hi:J.index=p) (hzj:Ae P≤J):
  Aa (Ae P)≤Aa (QaH J (Ae P) hzj):=by
 have:Fact p.Prime:=⟨hp⟩
 have hj:Aa (P⧸J)=p:=J.index_eq_card.symm.trans hi
 have:IsCyclic (P⧸J):=C9 hj
 have hx:Qa p (⊤ :Subgroup (P⧸J)):=by
  refine⟨fun x _ y _=>?_,fun x _=>?_⟩
  ·obtain⟨g,hg⟩:=DT (G:=P⧸J)
   obtain⟨m,rfl⟩:=hg x
   obtain⟨n,rfl⟩:=hg y
   exact(Dx g).zpow_zpow m n
  ·exact AS.mp ((B9 x).trans (D1 hj))
 have h:=Qgl hp hx (Qap hz) (k:=1) (by rw[BO,hj])
 rw[BO] at h
 exact h.trans (Qbl hzj Bk)
theorem QbB [Finite P] (hp:p.Prime) (hg:IsPGroup p P)
  {B C:Subgroup P} (hb:Qa p B) (hc:Qa p C)
  (hcomm: ∀x∈B, ∀y∈C,Commute x y) (hd:Disjoint B C):
  Aa B*Aa C≤p^Qu p P:=by
 let f:B×C→(B⊔C:Subgroup P):=
  fun z=>⟨z.1*z.2,I6 z.1.property z.2.property⟩
 have hi:Ap f:=fun _ _ e=>
  Ff hd (Aj Az e)
 rw[←Bh]
 exact(Ar f hi).trans (Above30.Qa8 hp hg (QgT hb hc hcomm))
end Budget
theorem Qet {X:Type} [CommGroup X] [Finite X] [Fact p.Prime]
  [Module (ZMod p) (Additive X)] {x:X} (hx:x≠1):
  ∃f:X→*Multiplicative (ZMod p),f x≠1:=by
 have:JP (ZMod p) (Additive X):=Hy
 let b:=D0 (ZMod p) (Additive X)
 by_contra! h
 apply hx
 apply AR.injective
 apply b.ext_elem
 intro i
 change b.coord i (AR x)=b.coord i 0
 rw[Du]
 exact Aj Gd (h (IV
  (b.coord i).toAddMonoidHom))
theorem Qdw [Finite P] (hp:p.Prime) {J:Subgroup P} [J.Normal]
  (hq:Qa p (⊤ :Subgroup (P⧸J))):frattini P≤J:=by
 have:Fact p.Prime:=⟨hp⟩
 let gx:=Q1 hq
 let mx:Module (ZMod p) (Additive (P⧸J)):=B6 (QcQ hq)
 intro x hx
 by_contra hn
 let q:=Af J
 obtain⟨f,hf⟩:=Qet (p:=p) (x:=q x) fun e=>hn ((Ai _).mp e)
 let g:=f.comp q
 have hne:g.ker≠ ⊤ :=fun h=>hf (Au.mp
  (show x∈g.ker by rw[h];exact By _))
 have hd:g.ker.index∣p:=by
  rw[CB]
  exact g.range.card_subgroup_dvd_card.trans (D1
   ((A3 Gd).trans (Bj p)))
 have hi:=((DC hp).mp hd).resolve_left fun e=>hne (En.mp e)
 exact hf (Au.mp (Ch (QdT hp hi) hx))
theorem QbV {M J:Subgroup P} (hj:J.Normal) (hm:Qa p M)
  (ht:J⊔M= ⊤):Qa p (⊤ :Subgroup (P⧸J)):=by
 let q:=Af J
 have reps (w:P⧸J): ∃m∈M,q m=w:=by
  obtain⟨x,rfl⟩:=Al J w
  obtain⟨y,hy,m,hmem,rfl⟩:=Ee.mp
   (show x∈J⊔M by rw[ht];exact By _)
  exact⟨m,hmem,by rw[Ag,(show Af J y=1 from
   (Ai _).mpr hy),AK]⟩
 constructor
 ·intro a _ b _
  obtain⟨x,hx,rfl⟩:=reps a
  obtain⟨y,hy,rfl⟩:=reps b
  rw[←Ag,←Ag,hm.1 x hx y hy]
 ·intro a _
  obtain⟨x,hx,rfl⟩:=reps a
  rw[←AE,hm.2 _ hx,AB]
theorem QdU (M:Subgroup P):
  Aa (M.map Ac) *Aa (M⊓Ae P:Subgroup P)=Aa M:=by
 let f:=Ac.comp M.subtype
 have hr:f.range=M.map Ac:=by
  ext y
  exact⟨fun⟨x,hx⟩=>⟨x,x.property,hx⟩,fun⟨x,hx,e⟩=>⟨⟨x,hx⟩,e⟩⟩
 have hk:f.ker=(M⊓Ae P).subgroupOf M:=by
  ext x
  rw[Jz,mem_inf,←Q4]
  exact⟨fun h=>⟨x.property,h⟩,fun h=>h.2⟩
 have e:=SC31.QA f
 rw[hr,hk,A3 (Iw (Bz (a:=M) (b:=Ae P))).toEquiv] at e
 exact e
theorem QcT [Finite P] (hp:p.Prime) (he:Qam p P)
  (hs:Qo p P) {M J:Subgroup P} (hm:Qb p M) (hj:J.Normal)
  (ht:J⊔M= ⊤):J.index≤p:=by
 have:Fact p.Prime:=⟨hp⟩
 have:M.Normal:=hm.2
 by_contra! hi
 have hn:M≠ ⊥ :=by
  intro h
  rw[h,sup_bot_eq] at ht
  exact hi.not_ge ((En.mpr ht).le.trans hp.one_lt.le)
 obtain⟨z,hz,hzc,hne⟩:=Qai hp he.1 M hn
 let R:=M⊓Ae P
 have:Nontrivial R:=⟨⟨⟨z,hz,hzc⟩,1,fun e=>hne (Aj Az e)⟩⟩
 have hr:=CM (α:=R)
 have hq:=QbV hj hm.1.1 ht
 have hrj:R≤J:=fun x h=>
  Qdw hp hq (hs x h.2 (hm.1.1.2 x h.1))
 have her:Qa p R:=⟨fun x hx y hy=>hm.1.1.1 _ hx.1 _ hy.1,
  fun x hx=>hm.1.1.2 _ hx.1⟩
 have her':Qa p (⊤ :Subgroup R):=
  ⟨fun x _ y _=>Ad (her.1 _ x.property _ y.property),
   fun x _=>Ad (her.2 _ x.property)⟩
 have hi':p^2≤Aa (P⧸J):=by
  obtain⟨n,hn⟩:=he.1.index J
  rw[←JL,hn]
  rw[hn] at hi
  exact Cr hp.pos
   (show 1<n from (G6 hp.one_lt).mp (by simpa using hi))
 let B:=M.map Ac
 let C:=QaH J R hrj
 have hb:Qa p B:=by
  constructor
  ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   rw[←Ag,←Ag,hm.1.1.1 x hx y hy]
  ·rintro _ ⟨x,hx,rfl⟩
   rw[←AE,hm.1.1.2 _ hx,AB]
 have hc:Aa R^2≤Aa C:=
  (Qgl hp hq her' hi').trans (Qbl hrj CV)
 have comm: ∀a∈B, ∀b∈C,Commute a b:=by
  rintro _ ⟨x,hx,rfl⟩ b hb
  apply Ay
  intro y
  rw[Aq,Aq,As,As,
   Ag,Ag,AG]
  have hz:=Ah.mp (hb.2 x).2 (x*b y*x⁻¹)
  calc
   _=(b x*x⁻¹) * (x*b y*x⁻¹) * (b x*x⁻¹)⁻¹:=by
    rw[←hz,Ax]
   _=_:=by group
 have disj:Disjoint B C:=by
  apply FN.mpr
  rintro _ ⟨x,hx,rfl⟩ h
  apply Ay
  intro y
  obtain⟨j,hj',m,hm',rfl⟩:=Ee.mp
   (show y∈J⊔M by rw[ht];exact By _)
  rw[Ag,h.1 _ hj',As,hm.1.1.1 _ hx _ hm',Ax,
   AY]
 have h:=(Bw (Aa B) hc).trans
  (QbB hp he.2.1 hb (QbO hrj her) comm disj)
 rw[he.2.2.2,←hm.1.2,←QdU M] at h
 have hle:Aa R^2≤Aa R:=A8 h
  (AO (α:=B))
 exact(Ic hr (show 1<2 by decide)).not_ge (by simpa using hle)
section Extension
theorem Qgi [Finite P] (hp:p.Prime) (he:Qam p P) (hs:Qo p P)
  (hz:Q6 p P) {D J F:Subgroup P} (hd:Qb p D) (hj:J.Normal)
  (hne:J≠ ⊤) (ht:J⊔D= ⊤) (hf:F≤D) (hfj:F≤J):
  Aa (Ae P) *Aa (QaH D F hf)≤Aa D:=by
 have:Fact p.Prime:=⟨hp⟩
 have hi:J.index=p:=by
  have hu:=QcT hp he hs hd hj ht
  obtain⟨n,hn⟩:=he.1.index J
  have hn':n≠0:=fun h=>hne (En.mp (by rw[hn,h,Cc]))
  exact A1 hu (hn.symm▸Hz hn' p)
 have hzj:Ae P≤J:=fun z h=>
  Ch (QdT hp hi) (hs z h (hz z h))
 have hzd:=Qbd hp he.1 hz hd.1
 let B:=QaH J (Ae P) hzj
 let C:=QaH D F hf
 have hb:Qa p B:=
  QbO hzj ⟨fun x _ y hy=>Ah.mp hy x,hz⟩
 have hc:Qa p C:=QbO hf
  ⟨fun x hx y hy=>hd.1.1.1 _ (hf hx) _ (hf hy),fun x hx=>hd.1.1.2 _ (hf hx)⟩
 have hcomm: ∀a∈B, ∀b∈C,Commute a b:=by
  intro a ha b hb
  apply Ay
  intro x
  have h1:=ha.1 _ (hfj (hb.2 x))
  have h2:=hb.1 _ (hzd (ha.2 x))
  rw[Ag,AG] at h1 h2
  rw[Aq,Aq]
  have ha':a (b x)=b x*x⁻¹*a x:=An.mp h1
  have hb':b (a x)=a x*x⁻¹*b x:=An.mp h2
  rw[ha',hb']
  calc
   _=b x* (a x*x⁻¹):=by
    have hx:=Ah.mp (ha.2 x) x⁻¹
    have eq:x⁻¹*a x=a x*x⁻¹:=by
     apply Bg (b:=x⁻¹)
     rw[Ak,hx]
    rw[Ak,eq]
   _=_:=Ah.mp (ha.2 x) _
 have hdis:Disjoint B C:=by
  apply FN.mpr
  intro a ha hb
  apply Ay
  intro x
  obtain⟨y,hy,z,hz',rfl⟩:=Ee.mp
   (show x∈J⊔D by rw[ht];exact By _)
  rw[Ag,ha.1 y hy,hb.1 z hz',AY]
 rw[hd.1.2,←he.2.2.2]
 exact(Bp _ (QcS hp hz hi hzj)).trans
  (QbB hp he.2.1 hb hc hcomm hdis)
end Extension
section Cochains
variable {V:Type} [Group V]
abbrev two (q:P→*V) (L:Subgroup P):=
 {c:V→V→L// ∀x y z:P,
  (c (q x) (q y):P) *c (q (x*y)) (q z)=
   (x* (c (q y) (q z):P) *x⁻¹) *c (q x) (q (y*z))}
abbrev one (q:P→*V) (L:Subgroup P):=
 {c:V→L// ∀x y:P,
  (c (q (x*y)):P)=(c (q x):P) * (x* (c (q y):P) *x⁻¹)}
namespace Balance
open Line31.Cyc
variable {W F Z:Type} [Group W] [CommGroup F]
 {π:W→*V} {ρ:W→*MulAut F} {u:W}
lemma Qjd (hπ:Av π) (hu:π u=1) (hz:u∈Ae W)
  (hr:ρ u=1) (b:V→V→F)
  (hb: ∀x y z:W,b (π x) (π y) *b (π (x*y)) (π z)=
   ρ x (b (π y) (π z)) *b (π x) (π (y*z))):
  ∃k:V→Above30.Cyc.Qx ρ u,
   (∀j t,(k j).val t=b (π t) j/ρ t (b 1 1))∧
   (∀j,(k j).val u=1)∧
   ∀g h:W,k (π (g*h))=k (π g) *Above30.Cyc.QaL hz hr g (k (π h)):=by
 have h1 (j:V):b 1 j=b 1 1:=by
  obtain⟨x,rfl⟩:=hπ j
  have he:=hb 1 1 x
  simp only[AB,AK,AY] at he
  exact(Bg he).symm
 let k (j:V):Above30.Cyc.Qx ρ u:=
  ⟨fun t=>b (π t) j/ρ t (b 1 1),by
   constructor
   ·simp[h1]
   intro t
   simp[hu,hr,h1]⟩
 refine⟨k,fun _ _=>rfl,fun j=>?_,?_⟩
 ·change b (π u) j/ρ u (b 1 1)=1
  rw[hu,hr,AY,h1,ER]
 intro g h
 apply Ad
 funext t
 change b (π t) (π (g*h)) /ρ t (b 1 1)=
  b (π t) (π g) /ρ t (b 1 1) *
   (b (π (t*g)) (π h) /ρ (t*g) (b 1 1) /
    ρ t (b (π g) (π h) /ρ g (b 1 1)))
 rw[C8,Ag ρ,Aq,G8,Jc,
  hb,BU (ρ t (b (π g) (π h))),mul_div_mul_right_eq_div]
lemma Qh2 (hπ:Av π) (hz:u∈Ae W) (hr:ρ u=1)
  (k:V→Above30.Cyc.Qx ρ u)
  (hk: ∀g h:W,k (π (g*h))=k (π g) *Above30.Cyc.QaL hz hr g (k (π h)))
  {D:Type} [CommGroup D] (i:Above30.Cyc.Qx ρ u→* ((W⧸π.ker)→D))
  (hi:ET i)
  (hi': ∀f g t,i (Above30.Cyc.QaL hz hr g f) t=i f (t*Af π.ker g))
  (d:D):
  ∃f:Above30.Cyc.Qx ρ u,i f 1=d∧ ∀g,Above30.Cyc.QaL hz hr g f=f*k (π g):=by
 let e:=E0 π hπ
 let q:=Af π.ker
 have h1:k (π 1)=1:=by
  have he:=hk 1 1
  rw[AK,AB (Above30.Cyc.QaL hz hr),AY] at he
  exact(Bx ((AD _).trans he)).symm
 obtain⟨f,hf⟩:=hi.2 (fun t=>d*i (k (e t)) 1)
 refine⟨f,?_,fun g=>hi.1 ?_⟩
 ·rw[hf]
  change d*i (k (e 1)) 1=d
  rw[AB e, ←AB π,h1,AB,Fp,AD]
 funext t
 obtain⟨x,rfl⟩:=Al π.ker t
 rw[hi',Ag i,EE,hf, ←Ag (Af π.ker)]
 change d*i (k (π (x*g))) 1=d*i (k (π x)) 1*i (k (π g)) (q x)
 rw[hk,Ag i,EE,hi',AK,Ak]
lemma QjP [Finite W] [Finite V] [Finite F] (hp:p.Prime) (hw:IsPGroup p W)
  (he: ∀z:F,z^p=1) (hπ:Av π) (hu:Aa π.ker=p)
  (hz:π.ker≤Ae W) (hr: ∀g∈π.ker,ρ g=1) (a:π.ker) (ha:a≠1)
  (hfix:Aa (Above30.Cyc.QaK (Above30.Cyc.QaL (hz a.property) (hr _ a.property)))≤Aa F)
  (b:Z→V→V→F) (hinj:Ap b)
  (hb: ∀z (x y t:W),b z (π x) (π y) *b z (π (x*y)) (π t)=
   ρ x (b z (π y) (π t)) *b z (π x) (π (y*t))):
  Aa Z*Aa F≤Aa F^Aa V*Aa (Above30.Cyc.QaK ρ):=by
 let θ:=Above30.Cyc.QaL (hz a.property) (hr _ a.property)
 obtain⟨hlo,hs⟩:=Above30.Cyc.Qje hp hw he hu hz hr a ha
 obtain⟨i,hi,hi'⟩:=hs hfix
 have hcard:Aa (Above30.Cyc.QaK θ)=Aa F:=A1 hfix hlo
 have hc:Aa (Above30.Cyc.Qx ρ a.val)=Aa F^Aa V:=by
  rw[A3 (I4 i hi),Ci,
   A3 (E0 π hπ).toEquiv,hcard]
 choose k hk hk1 hk2 using fun z=>Qjd hπ (Au.mp a.property)
  (hz a.property) (hr _ a.property) (b z) (hb z)
 choose f hf hf' using fun(z:Z) (d:Above30.Cyc.QaK θ)=>
  Qh2 hπ (hz a.property) (hr _ a.property) (k z) (hk2 z) i hi hi' d
 have hval (z:Z) (d:Above30.Cyc.QaK θ):(f z d).val a.val∈Above30.Cyc.QaK ρ:=by
  intro g
  rw[←Above30.Cyc.Qd2 (hz a.property) (hr _ a.property) g,hf',Cz,
   EE,hk1,AD]
 choose lift hl _ using fun m:F=>
  Above30.Cyc.Qc4 hp hu hz hr a ha 1 (by intro w _ h;simpa using h) m (he m) (by simp)
 let j:(Z×Above30.Cyc.QaK θ)×F→(Above30.Cyc.Qx ρ a.val×Above30.Cyc.QaK ρ)×F:=
  fun⟨⟨z,d⟩,m⟩=>((f z d*lift m,⟨(f z d).val a.val,hval z d⟩),b z 1 1)
 have hj:Ap j:=by
  rintro⟨⟨z,d⟩,m⟩ ⟨⟨w,e⟩,n⟩ h
  have hmul:f z d*lift m=f w e*lift n:=
   Aj (fun v=>v.1.1) h
  have hev:(f z d).val a.val=(f w e).val a.val:=
   Aj (fun v=>v.1.2.val) h
  have hc0:b z 1 1=b w 1 1:=Aj FW h
  have hmn:m=n:=by
   have hv:=Aj (Above30.Cyc.ev ρ a.val) hmul
   rw[Ag,Ag] at hv
   change (f z d).val a.val* (lift m).val a.val=
    (f w e).val a.val* (lift n).val a.val at hv
   rw[hl,hl,hev] at hv
   exact Bx hv
  subst n
  have hfe:=Bg hmul
  have hde:d=e:=(hf z d).symm.trans ((Aj (fun l=>i l 1) hfe).trans (hf w e))
  have hzw:z=w:=by
   apply hinj
   funext r s
   obtain⟨x,rfl⟩:=hπ r
   obtain⟨g,rfl⟩:=hπ s
   have hke:k z (π g)=k w (π g):=by
    apply Bx (a:=f z d)
    rw[←hf',hfe,hf']
   have hh:=Aj (fun l:Above30.Cyc.Qx ρ a.val=>l.val x) hke
   rw[hk,hk,hc0] at hh
   exact IH hh
  rw[hzw,hde]
 have h:=Ar j hj
 rw[Bh,Bh,Bh,Bh,hcard,hc] at h
 exact Bl h AO
end Balance
theorem Qgn [Finite P] [Finite V] (hp : p.Prime) (hg : IsPGroup p P)
    {M : Subgroup P} (hm : Qb p M)
    (heq : Aa (Qd9 M) = Aa M)
    (q : P →* V) (hq : Av q) (hle : M ≤ q.ker)
    (hc : q.ker ≤ Am (M : Set P)) (hi : Aa q.ker = p * Aa M)
    (hcent : ∀ x ∈ q.ker, ∀ y : P, x * y * x⁻¹ * y⁻¹ ∈ M) :
    Aa (two q M) * Aa M ≤ Aa M ^ Aa V * Aa (Ae P) := by
  have : M.Normal := hm.2
  let _ : CommGroup M := { (inferInstance : Group M) with
    mul_comm := fun x y => Ad (hm.1.1.1 _ x.property _ y.property) }
  let r := Af M
  let π := Cv M q hle
  have hπ : Av π := fun v => by
    obtain ⟨x,hx⟩ := hq v
    exact ⟨r x,hx⟩
  have hu : Aa π.ker = p := by
    apply Nat.mul_right_cancel (AO (α := M))
    rw [← Above30.QaC]
    exact hi
  have hz : π.ker ≤ Ae (P ⧸ M) := by
    intro g h
    obtain ⟨x,rfl⟩ := Al M g
    apply Ah.mpr
    intro t
    obtain ⟨y,rfl⟩ := Al M t
    have eq : r (x*y*x⁻¹*y⁻¹) = 1 := (Ai _).mpr (hcent x h y)
    rw [Ag, Ag, Ag, AG, AG, Cw,
      An] at eq
    exact eq.symm
  have ht (g : P) (h : g ∈ q.ker) : (AN g : MulAut M) = 1 :=
    Ay fun m => Ad (An.mpr (hc h _ m.property).symm)
  let ρ : (P ⧸ M) →* MulAut M := Cv M AN
    (fun g h => ht g (hle h))
  have hr (g : P ⧸ M) (h : g ∈ π.ker) : ρ g = 1 := by
    obtain ⟨x,rfl⟩ := Al M g
    exact ht x h
  have : Nontrivial π.ker := B5.mp (hu.symm ▸ hp.one_lt)
  obtain ⟨a,ha⟩ := D3 (1 : π.ker)
  let θ := Above30.Cyc.QaL (hz a.property) (hr _ a.property)
  have hfix : Aa (Above30.Cyc.QaK θ) ≤ Aa M := by
    rw [QhY hm.2] at heq
    refine F7 ?_ heq.le
    refine Above30.Qcw hm.2 Bk (fun f : Above30.Cyc.QaK θ => f.val.val)
      (fun _ _ h => Ad (Ad h)) (fun f => f.val.property.1) ?_
    intro f x y
    have hf : f.val.val (r x * r y) / ρ (r x) (f.val.val (r y)) = f.val.val (r x) :=
      AW (Aj (Above30.Cyc.Qx ρ a.val).subtype (f.property (r y))) (r x)
    rw [Ag]
    exact Aj M.subtype (GX.mp hf)
  have hb (z : two q M) (x y t : P ⧸ M) :
      z.val (π x) (π y) * z.val (π (x*y)) (π t) =
        ρ x (z.val (π y) (π t)) * z.val (π x) (π (y*t)) := by
    obtain ⟨i,rfl⟩ := Al M x
    obtain ⟨j,rfl⟩ := Al M y
    obtain ⟨l,rfl⟩ := Al M t
    rw [← Ag, ← Ag]
    exact Ad (z.property i j l)
  have hf : Aa (Above30.Cyc.QaK ρ) ≤ Aa (Ae P) := by
    let incl : Above30.Cyc.QaK ρ → Ae P := fun m =>
      ⟨m.val.val, Ah.mpr fun x => An.mp
        (show x * m.val.val * x⁻¹ = m.val.val from Aj M.subtype (m.property (r x)))⟩
    exact Ar incl fun _ _ e =>
      Ad (Ad (Aj (Ae P).subtype e))
  exact (Balance.QjP hp (hg.to_quotient M) (fun z => Ad (hm.1.1.2 _ z.property))
    hπ hu hz hr a ha hfix (fun z : two q M => z.val) (fun _ _ e => Ad e) hb).trans
      (Bw _ hf)
abbrev Qaa (V B:Type) [Group V] [AddCommGroup B]:=
 {u:V→V→B// ∀x y z:V,u x y+u (x*y) z=u y z+u x (y*z)}
theorem QfD (V B:Type) [Group V] [AddCommGroup B] [Finite V] [Finite B]:
  Aa B^Aa V≤Aa (Qaa V B):=by
 classical
 let _:=Dk V
 let e (x:V):V→ℤ:=JF x 1
 let d (x y:V):=e x+e y-e (x*y)
 let W:=KM ℤ (JG (fun z:V×V=>d z.1 z.2))
 have hd (x y:V):d x y∈W:=Kj ⟨(x,y),rfl⟩
 let D (x y:V):W:=⟨d x y,hd x y⟩
 have hD (x y z:V):D x y+D (x*y) z=D y z+D x (y*z):=by
  apply Ad
  change d x y+d (x*y) z=d y z+d x (y*z)
  simp only[d,Ak]
  abel
 have he (x:V):(Dz V:ℤ)•e x∈W:=by
  have h: ∑y:V,d x y∈W:=W.sum_mem (fun y _=>hd x y)
  have hs:(∑y:V,e (x*y))= ∑y:V,e y:=Equiv.sum_comp (Equiv.mulLeft x) e
  simp only[d,Bu,AP,hs,Et,
   FX,F3] at h
  simpa using h
 have hall (u:V→ℤ):(Dz V:ℤ)•u∈W:=by
  have h: ∑x:V,(u x)•((Dz V:ℤ)•e x)∈W:=
   W.sum_mem (fun x _=>W.smul_mem _ (he x))
  have eq:(∑x:V,(u x)•((Dz V:ℤ)•e x))=(Dz V:ℤ)•u:=by
   funext i
   simp[e,Finset.sum_apply,FU,Pi.single_apply,mul_ite,BU]
  exact eq▸h
 let j:(V→ℤ)→ₗ[ℤ] W:=
  Kh W ((Dz V:ℤ)•KQ) hall
 have hj:Ap j:=fun _ _ h=>
  smul_right_injective (V→ℤ) (show(Dz V:ℤ)≠0 by positivity)
   (Aj Az h)
 have bound:=E5 hj
 rw[Module.finrank_pi] at bound
 let phi:(W→ₗ[ℤ] B)→Qaa V B:=fun f=>
  ⟨fun x y=>f (D x y),fun x y z=>by rw[←BW,hD,BW]⟩
 have inj:Ap phi:=by
  intro f g h
  apply KN
  rintro⟨v,hv⟩
  induction hv using J3 with
  |mem v hv=>
   obtain⟨⟨x,y⟩,rfl⟩:=hv
   exact Aj (fun u:Qaa V B=>u.val x y) h
  |zero=>exact(Du f).trans (Du g).symm
  |add x y hx hy ih1 ih2=>
   change f (⟨x,hx⟩+⟨y,hy⟩)=g (⟨x,hx⟩+⟨y,hy⟩)
   rw[BW,BW,ih1,ih2]
  |smul a x hx ih=>
   change f (a•(⟨x,hx⟩:W))=g (a•(⟨x,hx⟩:W))
   rw[Cy,Cy,ih]
 apply F7 _ (Ar phi inj)
 let b:=D0 ℤ W
 have hcard:=A3 (b.constr (M':=B) ℤ).toEquiv
 rw[←hcard,Ci,Eh,Dn (α:=V)]
 exact Cr AO bound
theorem Qhh [Finite P] [Finite V]
  (hz:Q6 p P) (q:P→*V):
  Aa (Ae P)^Aa V≤Aa (two q (Ae P)):=by
 let _:=Q1 (Qap hz)
 let g:Qaa V (Additive (Ae P))→two q (Ae P):=fun u=>
  ⟨fun x y=>DM (u.val x y),fun x y z=>by
   rw[Ag,Ag,Ah.mp (DM (u.val (q y) (q z))).property,
    Ax]
   exact Aj (fun w=>(DM w:Ae P).val) (u.property (q x) (q y) (q z))⟩
 have hi:Ap g:=by
  intro u v h
  apply Ad
  funext i j
  exact DM.injective (Aj (fun w:two q (Ae P)=>w.val i j) h)
 rw[A3 (AR (α:=Ae P))]
 exact(QfD V _).trans (Ar _ hi)
theorem QgV {M:Subgroup P} {q:P→*V}
  (hc:q.ker≤Am (M:Set P)) {x y m:P} (hm:m∈M)
  (he:q x=q y):x*m*x⁻¹=y*m*y⁻¹:=by
 have hk:y⁻¹*x∈q.ker:=by
  rw[Au,Ag,AG,he,Bm]
 have h:=AC.mp (hc hk) m hm
 calc
  _=y* (y⁻¹*x*m) *x⁻¹:=by group
  _=_:=by rw[←h];group
theorem QgU (q:P→*V) (hq:Av q) {M:Subgroup P}
  (hn:M.Normal) (hab: ∀x∈M, ∀y∈M,x*y=y*x)
  (hc:q.ker≤Am (M:Set P)):
  ∃d:(V→M)→* (V→V→M), ∀(u:V→M) (x y:P),
   (d u (q x) (q y):P)=
    u (q x) * (x* (u (q y):P) *x⁻¹) * (u (q (x*y)):P)⁻¹:=by
 choose s hs using hq
 let t (i:V):MulAut M:=AN (s i)
 let d (u:V→M) (i j:V):=u i*t i (u j) * (u (i*j))⁻¹
 have hcomm (a b:M):a*b=b*a:=Ad (hab _ a.property _ b.property)
 have hm (u v:V→M):d (u*v)=d u*d v:=by
  funext i j
  simp only[d,EE,Ag,Ct]
  have:Std.Commutative (fun a b:M=>a*b):=⟨hcomm⟩
  ac_rfl
 refine⟨{toFun:=d,map_one':=by ext i j;simp[d],map_mul':=hm},?_⟩
 intro u x y
 change (u (q x):P) * (s (q x) * (u (q y):P) * (s (q x))⁻¹) *
  (u (q x*q y):P)⁻¹=_
 rw[QgV hc (u _).property (hs (q x)),Ag]
theorem Qff [Finite P] [Finite V] (q:P→*V) (hq:Av q)
  {M:Subgroup P} (hn:M.Normal) (hab: ∀x∈M, ∀y∈M,x*y=y*x)
  (hc:q.ker≤Am (M:Set P)):
  ∃B:Subgroup (V→V→M),
   Aa M^Aa V=Aa B*Aa (one q M)∧
   ∀b:B, ∃u:V→M, ∀x y:P,(b.val (q x) (q y):P)=
    u (q x) * (x* (u (q y):P) *x⁻¹) * (u (q (x*y)):P)⁻¹:=by
 obtain⟨d,hd⟩:=QgU q hq hn hab hc
 have hk:Aa d.ker=Aa (one q M):=by
  apply A3
  apply FF
  intro u
  change d u=1↔_
  constructor
  ·intro e x y
   have h:=hd u x y
   rw[e] at h
   exact(Cw.mp h.symm).symm
  ·intro e
   funext i j
   obtain⟨x,rfl⟩:=hq i
   obtain⟨y,rfl⟩:=hq j
   apply Ad
   rw[hd,e x y,AX]
   rfl
 refine⟨d.range,?_,?_⟩
 ·rw[←hk,SC31.QA,Ci]
 ·rintro⟨_,u,rfl⟩
  exact⟨u,hd u⟩
theorem Qev (q:P→*V) (hq:Av q)
  {M:Subgroup P} (hn:M.Normal) (hab: ∀x∈M, ∀y∈M,x*y=y*x)
  (hc:q.ker≤Am (M:Set P)) (u:V→M):
  ∃c:two q M, ∀x y:P,(c.val (q x) (q y):P)=
   u (q x) * (x* (u (q y):P) *x⁻¹) * (u (q (x*y)):P)⁻¹:=by
 obtain⟨d,hd⟩:=QgU q hq hn hab hc
 refine⟨⟨d u,?_⟩,hd u⟩
 intro x y z
 rw[hd u x y,hd u (x*y) z,hd u x (y*z),←Ak (x*_*x⁻¹),
  ←Ak (x*_*x⁻¹),
  hab _ (hn.conj_mem _ (d u (q y) (q z)).property x) _ (u _).property,hd u y z,Ak x y z]
 group
theorem Qgj {q:P→*V} {M S:Subgroup P} (hn:M.Normal)
  (hab: ∀x∈M, ∀y∈M,x*y=y*x) (hk:S≤M) (c:two q M) (b:two q S):
  ∃e:two q M, ∀i j,(e.val i j:P)=c.val i j* (b.val i j:P):=by
 let e (i j:V):M:=⟨(c.val i j:P) * (b.val i j:P),M.mul_mem (c.val i j).property
  (hk (b.val i j).property)⟩
 refine⟨⟨e,?_⟩,fun _ _=>rfl⟩
 intro x y z
 simp only[e]
 rw[Ak (c.val (q x) (q y):P),←Ak (b.val (q x) (q y):P),
  hab _ (hk (b.val _ _).property) _ (c.val _ _).property,
  Ak (c.val (q (x*y)) (q z):P),←Ak,c.property,b.property]
 have h:=hab _ (c.val (q x) (q (y*z))).property _
  (hn.conj_mem _ (hk (b.val (q y) (q z)).property) x)
 rw[Ak (x*_*x⁻¹),←Ak (c.val (q x) (q (y*z)):P),h]
 group
theorem QcU [Finite P] [Finite V] {A:Type} [Group A] [Finite A]
  (f:P→*A) (r:A→*V) (hq:Av (r.comp f))
  {M:Subgroup P} (hn:M.Normal) (hab: ∀x∈M, ∀y∈M,x*y=y*x)
  (hk:f.ker≤M) (hc:(r.comp f).ker≤Am (M:Set P))
  (ha:r.ker≤Am (M.map f:Set A)):
  Aa (M.map f)^Aa V*Aa (two (r.comp f) f.ker)≤
   Aa (two (r.comp f) M) *Aa (one r (M.map f)):=by
 let q:=r.comp f
 let F:=M.map f
 have hr:Av r:=fun i=>by
  obtain⟨x,hx⟩:=hq i
  exact⟨f x,hx⟩
 have hfn:F.Normal:=by
  constructor
  rintro _ ⟨m,hm,rfl⟩ a
  obtain⟨x,hx⟩:=hq (r a)
  rw[←QgV ha (CE f hm) (show r (f x)=r a from hx)]
  exact⟨x*m*x⁻¹,hn.conj_mem _ hm x,by rw[Ag,Ag,AG]⟩
 have hfab: ∀x∈F, ∀y∈F,x*y=y*x:=by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw[←Ag,←Ag,hab _ hx _ hy]
 obtain⟨B,hB,hrep⟩:=Qff r hr hfn hfab ha
 have lift (b:B): ∃c:two q M, ∀i j,f (c.val i j)=b.val i j:=by
  obtain⟨u,hu⟩:=hrep b
  choose m hm he using fun i=>Iq.mp (u i).property
  let w:V→M:=fun i=>⟨m i,hm i⟩
  obtain⟨c,hc'⟩:=Qev q hq hn hab hc w
  refine⟨c,?_⟩
  intro i j
  obtain⟨x,hx⟩:=hq i
  obtain⟨y,hy⟩:=hq j
  rw[←show q x=i from hx,←show q y=j from hy,hc']
  simp only[Ag,AG,w,he,q,Br,hu]
 choose lift hl using lift
 choose combine he using fun(b:B) (u:two q f.ker)=>Qgj hn hab hk (lift b) u
 let g:B×two q f.ker→two q M:=fun z=>combine z.1 z.2
 have hi:Ap g:=by
  rintro⟨b,u⟩ ⟨c,v⟩ h
  have eq (i j:V):(lift b).val i j* (u.val i j:P)=
    (lift c).val i j* (v.val i j:P):=by
   rw[←he,←he]
   exact Aj (fun z:two q M=>(z.val i j:P)) h
  have bc:b=c:=by
   apply Ad
   funext i j
   apply Ad
   have e:=Aj f (eq i j)
   rw[Ag,Ag,hl,hl,Au.mp (u.val i j).property,
    Au.mp (v.val i j).property,AD,AD] at e
   exact e
  subst c
  have uv:u=v:=Ad (Bi fun i=>Bi fun j=>
   Ad (Bx (eq i j)))
  rw[uv]
 have h:=Ar g hi
 rw[Bh] at h
 rw[hB,mul_right_comm]
 exact Bp _ h
theorem Qes [Finite P] {D F:Subgroup P} [D.Normal] (hf:F≤D):
  Aa (one (Af D) F)≤Aa (QaH D F hf):=by
 let q:=Af D
 have ht (f:one q F) (x:P):q (f.val (q x))=1:=
  (Ai _).mpr (hf (f.val _).property)
 let sh (f:one q F):MulAut P:=
  {toFun:=fun x=>(f.val (q x):P) *x
   invFun:=fun x=>(f.val (q x):P)⁻¹*x
   left_inv:=by intro x;simp only[Ag,ht,AK,Ck]
   right_inv:=by intro x;simp only[Ag,AG,ht,DJ,AK,A0]
   map_mul':=by
    intro x y
    rw[f.property]
    group}
 have hmem (f:one q F):sh f∈QaH D F hf:=by
  constructor
  ·intro x hx
   have h1:(f.val (q 1):P)=1:=by
    have h:(f.val (q 1):P)=(f.val (q 1):P) * (f.val (q 1):P):=by
     simpa only[AK,DJ,AD] using f.property 1 1
    exact Bx ((AD _).trans h)|>.symm
   change (f.val (q x):P) *x=x
   rw[show q x=q 1 by rw[AB];exact(Ai _).mpr hx,h1,AK]
  ·intro x
   change (f.val (q x):P) *x*x⁻¹∈F
   rw[Ax]
   exact(f.val _).property
 apply Ar (fun f=>⟨sh f,hmem f⟩)
 intro f g e
 apply Ad
 funext w
 obtain⟨x,rfl⟩:=Al D w
 have h:sh f=sh g:=Aj Az e
 exact Ad (Bg (b:=x) (Aw h x))
theorem Qew {s m f t u v w : ℕ} (hs : 0 < s) (hm : 0 < m)
    (hms : f * s = m) (hu : u * m ≤ m ^ t * s) (hv : s ^ t ≤ v)
    (hw : f ^ t * v ≤ u * w) : f ≤ w := by
  have h1 : m ^ t ≤ u * w := by
    calc
      _ = f ^ t * s ^ t := by rw [← hms,HU]
      _ ≤ _ := (Bw _ hv).trans hw
  have h2 : m ^ t * m ≤ m ^ t * (s * w) := by
    calc
      _ ≤ u * w * m := Bp _ h1
      _ = u * m * w := by ring
      _ ≤ _ := by rw [← Ak]; exact Bp _ hu
  have h3 := A8 h2 (EP hm t)
  rw [← hms,BU s] at h3
  exact Bl h3 hs
theorem QfF {A:Type} [Group A] (f:P→*A) {D:Subgroup A}
  [D.Normal] (ht:f.range⊔D= ⊤):
  Av ((Af D).comp f):=by
 intro w
 obtain⟨a,rfl⟩:=Al D w
 obtain⟨_,⟨x,rfl⟩,d,hd,rfl⟩:=C2.mp
  (show a∈f.range⊔D by rw[ht];exact By _)
 exact⟨x,DG.mpr (by rw[Ck];exact hd)⟩
theorem QfG [Finite P] (hp : p.Prime) (he : Qam p P)
    (hz : Q6 p P) {M : Subgroup P} (hm : Qb p M)
    (hd : Qb p (Qd9 M)) (hi : Aa (Qaj M) = p * Aa M)
    (ht : QbA P ⊔ Qd9 M = ⊤) (hf : M.map Ac ≤ Qd9 M) :
    Aa (M.map Ac) ≤ Aa (QaH (Qd9 M) (M.map Ac) hf) := by
  have : (Qd9 M).Normal := hd.2
  let r := Af (Qd9 M)
  let q := r.comp (Ac : P →* MulAut P)
  have hq : Av q := QfF Ac ht
  have hk : q.ker = Qaj M := by
    ext x
    exact Ai _
  have hc : q.ker ≤ Am (M : Set P) := hk.le.trans (QeO M)
  have hle : Ae P ≤ M := Qbd hp he.1 hz hm.1
  have hker : (Ac : P →* MulAut P).ker ≤ M := (Q4 P).le.trans hle
  have hcount := QeP Ac hker
  rw [Q4] at hcount
  have heq : Aa (Qd9 M) = Aa M := by rw [hd.1.2,he.2.2.2,hm.1.2]
  have hu := Qgn hp he.1 hm heq q hq ((Qfe hm).trans hk.ge) hc (hk ▸ hi)
    (fun x hx => (show x ∈ Qaj M from hk.le hx).2)
  have ha : r.ker ≤ Am (M.map Ac : Set (MulAut P)) := by
    rw [show r.ker = Qd9 M from BM _]
    exact fun x hx => AC.mpr fun y hy => hd.1.1.1 _ (hf hy) _ hx
  have hw := QcU Ac r hq hm.2 hm.1.1.1 hker hc ha
  rw [Q4] at hw
  exact (Qew AO AO hcount hu
    (Qhh hz q) hw).trans (Qes hf)
end Cochains
theorem QhZ [Finite P] (hp:p.Prime) (hg:IsPGroup p (MulAut P))
  {D:Subgroup (MulAut P)} (hr:p<Aa (Ae P))
  (h:Aa (MulAut P) *p=(QbA P⊔D).index*Aa P)
  (hdrop:Aa (MulAut P)<Aa P):
  QbA P⊔D= ⊤ ∧QbA P≠ ⊤ :=by
 have:Fact p.Prime:=⟨hp⟩
 have hi:(QbA P⊔D).index<p:=Nat.lt_of_mul_lt_mul_right (a:=Aa P) (by
  rw[←h,BU p];exact Nat.mul_lt_mul_of_pos_right hdrop hp.pos)
 obtain⟨n,hn⟩:=hg.index (QbA P⊔D)
 have h0:n=0:=by
  by_contra hne
  exact hi.not_ge (by rw[hn];exact Hz hne p)
 rw[h0,Cc] at hn
 refine⟨En.mp hn,fun he=>?_⟩
 rw[hn,AK] at h
 have e:=Qhi P
 rw[he,Ig] at e
 exact hr.ne (Iu (AO (α:=MulAut P)) (h.trans e.symm))
end BigOrder31
open BigOrder31
theorem Qbs [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (_hS:Qo p P) (hSA:Qo p (MulAut P)) (hz:Q6 p P) (hzA:Q6 p (MulAut P))
  (hr:p<Aa (Ae P)) {M:Subgroup P} (hM:Qb p M)
  (hu: ∀B:Subgroup P,Qb p B→B=M) (hc:M<Am (M:Set P)):
  Aa P≤Aa (MulAut P):=by
 have:M.Normal:=hM.2
 obtain⟨hd,hi,hprod⟩:=Qjc hp hE hz hM (QcV hM hu) hc
 by_contra! hdrop
 obtain⟨ht,hproper⟩:=QhZ hp hE.2.1 hr hprod hdrop
 have hzM:=Qbd hp hE.1 hz hM.1
 have hf:M.map Ac≤Qd9 M:=map_le_iff_le_comap.mpr (Qfe hM)
 have h1:=Qh1 hp hE.1 hz hzM hc ht
 have h2:=QfG hp hE hz hM hd hi ht hf
 have h3:=Qgi hp hEA hSA hzA hd (Qgm P) hproper ht hf
  (map_le_range Ac M)
 have h4:=QeP Ac ((Q4 P).le.trans hzM)
 rw[Q4,BU] at h4
 have h5:=(EX h1 h2).trans h3
 rw[hd.1.2,hE.2.2.2,←hM.1.2,←h4] at h5
 have h6:=Bl h5 (AO (α:=M.map Ac))
 have hz1:=hp.one_lt.trans hr
 exact(Ic hz1 (show 1<2 by decide)).not_ge (by simpa using h6)
end Proved_noDrop_bigCentralizer
section Proved_jordan_center
namespace Jordan
variable {p:ℕ} {P:Type} [Group P]
variable {M B:Subgroup P}
variable {L J:Subgroup P}
namespace Cyc
variable {p:ℕ} {W F:Type} [Group W] [CommGroup F]
variable (ρ:W→*MulAut F) (u:W)
variable {ρ u}
variable {U:Subgroup W}
end Cyc
def QeN (M:Subgroup P) (β:MulAut P):Set (P→*P):=
 {f|(∀g,f g∈Ae P)∧(∀m∈M,f m=1)∧ ∀g,β (f g)=f (β g)}
def QiC (f:P→*P) (h: ∀x,f x∈Ae P) (hk: ∀x,f (f x)=1):MulAut P where
 toFun x:=x*f x
 invFun x:=x/f x
 left_inv:=by intro x;simp[hk]
 right_inv:=by intro x;simp[hk]
 map_mul':=by
  intro x y
  rw[Ag,Ak,Ak, ←Ak y,Ah.mp (h x) y,Ak]
theorem Qfb {M:Subgroup P} (hch: ∀(α:MulAut P) (x:P),α x∈M↔x∈M):
  (Above30.Qt M).Normal:=by
 constructor
 rintro a ⟨ha1,ha2⟩ b
 refine⟨fun m hm=>?_,fun g=>?_⟩
 ·have hm':b⁻¹ m∈M:=(hch b (b⁻¹ m)).mp (by simpa using hm)
  show b (a (b⁻¹ m))=m
  rw[ha1 _ hm',BA]
 ·have h2:=(hch b _).mpr (ha2 (b⁻¹ g))
  simpa[Aq,Ag,AG] using h2
theorem Qdv {M:Subgroup P} (hZM:Ae P≤M) (f:P→*P)
  (hf1: ∀g,f g∈Ae P) (hf2: ∀m∈M,f m=1) {γ:MulAut P}
  (hγ:γ∈(Ac:P→*MulAut P).range⊔Above30.Qt M) (g:P):γ (f g)=f (γ g):=by
 let St:Subgroup (MulAut P):=
  {carrier:={γ| ∀g,γ (f g)=f (γ g)}
   mul_mem':=by
    intro a b ha hb g
    simp only[Jl,Aq] at*
    rw[hb g,ha (b g)]
   one_mem':=by intro g;rfl
   inv_mem':=by
    intro a ha g
    simp only[Jl] at*
    have:=ha (a⁻¹ g)
    rw[BA] at this
    rw[←this,Ei]}
 have h1:(Ac:P→*MulAut P).range≤St:=by
  rintro _ ⟨x,rfl⟩ g
  show x*f g*x⁻¹=f (x*g*x⁻¹)
  have hc1:=Ah.mp (hf1 g) x
  have hc2:=Ah.mp (hf1 g) (f x)
  rw[Ag,Ag,AG,hc1,Ax,hc2,Ax]
 have h2:Above30.Qt M≤St:=by
  rintro d ⟨hd1,hd2⟩ g
  have e1:d (f g)=f g:=hd1 _ (hZM (hf1 g))
  have e2:f (d g)=f g:=by
   have:d g=g* (g⁻¹*d g):=by group
   rw[this,Ag,hf2 _ (hd2 g),AD]
  show d (f g)=f (d g)
  rw[e1,e2]
 have:=(BE h1 h2) hγ
 exact this g
lemma QjC [Finite P] (hp : p.Prime) (hE : Qam p P) (hz : Q6 p P)
    {M : Subgroup P} (hM : Qb p M) (hc : M < Am (M : Set P)) :
    Aa ((Above30.Qt M).comap (Ac : P →* MulAut P)) = p * Aa M := by
  have : M.Normal := hM.2
  obtain ⟨U, hu, hU, ht⟩ := Above30.QbQ hp hE.1 hc
  have hk : (Above30.Qt M).comap (Ac : P →* MulAut P) = U.comap (Af M) := by
    ext x
    constructor
    · intro hx
      have ha : Ac x ∈ Above30.Qt M := hx
      have hxc := (Above30.Q3 x).mp ha.1
      have hxp : x ^ p ∈ Ae P := BigContra.Q2 (by
        rw [AE]; exact (Above30.Q5 hM.1.1).2 _ ha)
      have hxm := BG.Ql hp hE.1 hM.1 (hz _ hxp)
        (AC.mpr fun y _ => Ah.mp hxp y)
      by_contra hout
      have hn := (Above30.Qz hp hE.1 hM.1.1 hM.2 Bk U hu hU ht).2
        (Above30.Qa7 hp hE hM hc) x hout hxm
      obtain ⟨m,hm,he⟩ := hn 1 M.one_mem (FI x)
      have hxm' := BG.Ql hp hE.1 hM.1 he (Kg hxc (hc.le hm))
      exact hout (CI M U ((M.mul_mem_cancel_right hm).mp hxm'))
    · intro hx
      exact ⟨(Above30.Q3 x).mpr (ht hx), (BigContra.QbC x).mpr (hU hx)⟩
  rw [hk, Above30.QaC, hu]
theorem Qgg {X:Type} [Group X] [Finite X] (hp:p.Prime) (hX:IsPGroup p X)
  (E:Subgroup X) (hE:E.index=p):
  ∃β:X,β^p∈E∧ ∀α:X, ∃k:ℕ,(β^k)⁻¹*α∈E:=by
 haveI:Fact p.Prime:=⟨hp⟩
 obtain⟨n,hn⟩:=EV.mp hX
 have hdvd:p∣Aa X:=by rw[←hE];exact E.index_dvd_card
 have hmin:(Aa X).minFac=p:=by
  have h1:Aa X≠1:=by
   intro h
   rw[h] at hdvd
   exact hp.one_lt.ne' (J8.mp hdvd)
  have hmp:=Hl h1
  have:(Aa X).minFac∣p:=by
   have h2:(Aa X).minFac∣p^n:=by rw[←hn];exact HZ _
   exact hmp.dvd_of_dvd_pow h2
  exact(C4 hmp hp).mp this
 haveI hEn:E.Normal:=Ez (hE.trans hmin.symm)
 have hcardQ:Aa (X⧸E)=p:=hE
 haveI:IsCyclic (X⧸E):=C9 hcardQ
 obtain⟨q,hq⟩:=F6 (α:=X⧸E)
 obtain⟨β,rfl⟩:=BX q
 refine⟨β,?_,fun α=>?_⟩
 ·rw[←Ai,Ey, ←hcardQ,BD]
 ·obtain⟨k,hk⟩:=(Hj _ _).mp (hq (α:X⧸E))
  refine⟨k,?_⟩
  rw[←DG,Ey,hk]
theorem Qgh [Finite P] (hp:p.Prime) (hP:IsPGroup p P) {M:Subgroup P} (hMn:M.Normal)
  (hZM:Ae P≤M) (hc:M<Am (M:Set P)): ¬IsCyclic (P⧸M):=by
 intro hcyc
 obtain⟨c,hcC,hcM⟩:=Ij hc
 obtain⟨q,hq⟩:=F6 (α:=P⧸M)
 obtain⟨g,rfl⟩:=BX q
 have hdec: ∀x:P, ∃j:ℕ,(g^j)⁻¹*x∈M:=fun x=>by
  obtain⟨j,hj⟩:=(Hj _ _).mp (hq (x:P⧸M))
  exact⟨j,by rw[←DG,Ey,hj]⟩
 obtain⟨j,hj⟩:=hdec c
 have hgC:g^j∈Am (M:Set P):=by
  have:=Kg hcC (hc.le (inv_mem hj))
  convert this using 1
  group
 have hgM:g^j∉M:=fun h=>hcM (by
  have:=Kg h hj
  convert this using 1
  group)
 apply hgM
 apply hZM
 rw[Ah]
 intro x
 obtain⟨i,hi⟩:=hdec x
 have h1:Commute (g^i) (g^j):=Kk g i j
 have h2:((g^i)⁻¹*x) *g^j=g^j* ((g^i)⁻¹*x):=AC.mp hgC _ hi
 calc x*g^j=g^i* (((g^i)⁻¹*x) *g^j):=by group
  _=g^i* (g^j* ((g^i)⁻¹*x)):=by rw[h2]
  _=(g^i*g^j) * ((g^i)⁻¹*x):=by group
  _=(g^j*g^i) * ((g^i)⁻¹*x):=by rw[h1.eq]
  _=g^j*x:=by group
lemma QjB {E:Type} [CommGroup E] [Finite E] [Fact p.Prime]
  (he: ∀z:E,z^p=1) (hne: ¬IsCyclic E)
  (T:MulAut E) {n:ℕ} (ht:T^(p^n)=1):
  ∃u v:E,u≠1∧T u=u∧v∉zpowers u∧(T v=v∨T v=v*u):=by
 by_cases hid: ∀x,T x=x
 ·have:Nontrivial E:=not_subsingleton_iff_nontrivial.mp fun h=>
   hne isCyclic_of_subsingleton
  obtain⟨u,hu⟩:=exists_ne (1:E)
  obtain⟨v,hv⟩: ∃v,v∉zpowers u:=by
   by_contra! hall
   exact hne ⟨u,hall⟩
  exact⟨u,v,hu,hid u,hv,Or.inl (hid v)⟩
 push Not at hid
 obtain⟨a,ha⟩:=hid
 let d:=T.toMonoidHom/MonoidHom.id E
 have hd (x:E):d x=T x/x:=rfl
 have hne':d.range≠ ⊥ :=by
  intro h
  have hx:d a∈d.range:=⟨a,rfl⟩
  rw[h,mem_bot,hd,div_eq_one] at hx
  exact ha hx
 let f:d.range→d.range:=fun x=>⟨T x.val,by
  obtain⟨y,hy⟩:=x.property
  exact⟨T y,by rw[←hy,hd,hd,map_div]⟩⟩
 have hi:Function.Injective f:=fun _ _ h=>Subtype.ext (T.injective (congrArg Subtype.val h))
 let σ:=Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
 have hσ:σ^(p^n)=1:=by
  have aux (k:ℕ) (x:d.range):((σ^k) x).val=(T^k) x.val:=by
   induction k with
   |zero=>rfl
   |succ k ih=>
    rw[pow_succ',pow_succ' T,Equiv.Perm.mul_apply,MulAut.mul_apply]
    exact congrArg T ih
  exact Equiv.ext fun x=>Subtype.ext ((aux _ x).trans (by rw[ht];rfl))
 let _:=Fintype.ofFinite d.range
 have hE:IsPGroup p E:=fun x=>⟨1,by rw[pow_one,he]⟩
 have hcard:=(hE.to_subgroup d.range).card_eq_or_dvd.resolve_left
  (fun h=>hne' (eq_bot_of_card_eq _ h))
 rw[Nat.card_eq_fintype_card] at hcard
 obtain⟨u,hu,hu1⟩:=Equiv.Perm.exists_fixed_point_of_prime' hcard hσ
  (a:=1) (Subtype.ext (map_one T))
 have hfix:T u.val=u.val:=congrArg Subtype.val hu
 obtain⟨v,hv⟩:=u.property
 rw[hd,div_eq_iff_eq_mul,mul_comm] at hv
 refine⟨u.val,v,fun h=>hu1 (Subtype.ext h),hfix,?_,Or.inr hv⟩
 intro h
 obtain⟨i,hi⟩:=mem_zpowers_iff.mp h
 have hv':T v=v:=by rw[←hi,map_zpow,hfix]
 exact hu1 (Subtype.ext (mul_left_cancel (hv.symm.trans (hv'.trans (mul_one _).symm))))
def QQ (M:Subgroup P) (E:Type) [CommGroup E]:Subgroup (P→*E) where
 carrier:={f| ∀m∈M,f m=1}
 one_mem':=fun _ _=>rfl
 mul_mem':=by intro f g hf hg x hx;rw[B8,hf x hx,hg x hx,AK]
 inv_mem':=by intro f hf x hx;rw[Dc,hf x hx,DJ]
lemma Qeq [Finite P] [Fact p.Prime] (hP:IsPGroup p P)
  (M:Subgroup P) [M.Normal] (hn: ¬IsCyclic (P⧸M)):
  ¬IsCyclic (QQ M (BG.Cp p)):=by
 intro hcy
 obtain⟨f,hf⟩:=DR (α:=QQ M (BG.Cp p))
 have hc:Aa (BG.Cp p)=p:=Bj _
 have hx: ∃x:P, ∀y:P,f.val y∈At (f.val x):=by
  by_cases h: ∀x,f.val x=1
  ·exact⟨1,fun y=>(h y).symm▸El _⟩
  push Not at h
  obtain⟨x,hx⟩:=h
  exact⟨x,fun _=>Be hc hx⟩
 obtain⟨x,hx⟩:=hx
 let q:=Af M
 have hn':At (q x)≠ ⊤ :=fun h=>
  hn ⟨q x,fun y=>(h▸By y:y∈At (q x))⟩
 obtain⟨K,hK,hxK⟩:=(Bt (At (q x))).resolve_left hn'
 obtain⟨g,hg⟩:=MullerR1.QV (hP.to_quotient M) hK hc
 let v:QQ M (BG.Cp p):=⟨g.comp q,fun m hm=>by
  change g (Ea m)=1
  rw[(Ai m).mpr hm,AB]⟩
 obtain⟨i,hi⟩:=A2.mp (hf v)
 have hv (y:P):f.val y^i=g (q y):=
  Aj (fun h:QQ M (BG.Cp p)=>h.val y) hi
 have hx1:=(hv x).trans ((hg _).mpr (hxK (AU _)))
 apply hK.1
 apply DE.mpr
 intro w _
 obtain⟨y,rfl⟩:=Al M w
 obtain⟨j,hj⟩:=A2.mp (hx y)
 apply(hg _).mp
 change g (q y)=1
 rw[←hv, ←hj, ←Hc,BU,Hc,hx1,Ha]
local instance centerComm (P:Type) [Group P]:CommGroup (Ae P):=
 {(inferInstance:Group (Ae P)) with
  mul_comm:=fun x y=>Ad (Ah.mp y.property x.val)}
def QaR (β:MulAut P):MulAut (Ae P) where
 toFun x:=⟨β x,MullerR1.Qba β x.property⟩
 invFun x:=⟨β.symm x,MullerR1.Qba β.symm x.property⟩
 left_inv x:=Ad (β.symm_apply_apply x)
 right_inv x:=Ad (β.apply_symm_apply x)
 map_mul' x y:=Ad (Ag β x.val y.val)
def Qfz (M:Subgroup P) (β:MulAut P) (hb: ∀x,β x∈M↔x∈M) (p:ℕ):
  MulAut (QQ M (BG.Cp p)) where
 toFun f:=⟨f.val.comp β.toMonoidHom,fun x hx=>f.property _ ((hb x).mpr hx)⟩
 invFun f:=⟨f.val.comp β.symm.toMonoidHom,
  fun x hx=>f.property _ ((hb _).mp (by simpa using hx))⟩
 left_inv f:=Ad (A7 fun x=>Aj f.val (β.apply_symm_apply x))
 right_inv f:=Ad (A7 fun x=>Aj f.val (β.symm_apply_apply x))
 map_mul' _ _:=rfl
def QiD (M:Subgroup P) (β:MulAut P):Subgroup (P→*Ae P) where
 carrier:={f|(∀m∈M,f m=1)∧ ∀x,QaR β (f x)=f (β x)}
 one_mem':=⟨fun _ _=>rfl,fun _=>AB _⟩
 mul_mem':=by
  rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact⟨fun x hx=>by rw[B8,hf _ hx,hg _ hx,AK],
   fun x=>by rw[B8,Ag,hf',hg',B8]⟩
 inv_mem':=by
  rintro f ⟨hf,hf'⟩
  exact⟨fun x hx=>by rw[Dc,hf _ hx,DJ],
   fun x=>by rw[Dc,AG,hf',Dc]⟩
section Tensors
variable [Fact p.Prime]
def QaQ (hz:Q6 p P) (z:Ae P):BG.Cp p→*Ae P where
 toFun i:=z^i.toAdd.val
 map_one':=by change z^(0:ZMod p).val=1;rw[EQ,Cc]
 map_mul' i j:=by
  change z^(i.toAdd+j.toAdd).val=z^i.toAdd.val*z^j.toAdd.val
  rw[J0, ←Dr]
  exact Iy (by simp[KB]) (Ad (hz z z.property))
lemma Qbc (hz:Q6 p P) (z:Ae P):
  QaQ hz z (Cs 1)=z:=by
 change z^(1:ZMod p).val=z
 rw[Gi,BO]
lemma Qhg (hz:Q6 p P) {z:Ae P} (hn:z≠1):
  Ap (QaQ hz z):=by
 apply(BB _).mpr
 intro y hy
 by_contra h
 obtain⟨i,hi⟩:=A2.mp (Be
  (show Aa (BG.Cp p)=p from Bj _) h (g':=Cs 1))
 apply hn
 calc
  z=QaQ hz z (Cs 1):=(Qbc hz z).symm
  _=1:=by rw[←hi,Cg,hy,Ha]
lemma QbN (hz:Q6 p P) (β:MulAut P) (z:Ae P) (i:BG.Cp p):
  QaR β (QaQ hz z i)=QaQ hz (QaR β z) i:=
 AE _ _ _
lemma Qhf (hz:Q6 p P) (z w:Ae P) (i:BG.Cp p):
  QaQ hz (z*w) i=QaQ hz z i*QaQ hz w i:=
 HU z w i.toAdd.val
lemma QcO [Finite P] (hz:Q6 p P) {M:Subgroup P} {β:MulAut P}
  {a:P→*Ae P} (ha:a∈QiD M β) (ha1:a≠1)
  {b:P→*Ae P} (hb:b∈QiD M β) (hb':b∉At a):
  p<Aa (QiD M β):=by
 have:Finite (P→*Ae P):=
  BH (fun f:P→*Ae P=>(f:P→Ae P)) Cu
 have hap:a^p=1:=A7 fun x=>by
  rw[CP]
  exact Ad (hz _ (a x).property)
 by_contra! h
 have he:=AH (Ba.mpr ha)
  (by rw[AZ,BS hap ha1];exact h)
 exact hb' (he.ge hb)
lemma Qfy [Finite P] (hz:Q6 p P) {M:Subgroup P} (β:MulAut P)
  (hβM: ∀x,β x∈M↔x∈M)
  (f g:QQ M (BG.Cp p)) (hf:f≠1) (hf':Qfz M β hβM p f=f)
  (hg:g∉At f)
  (hg':Qfz M β hβM p g=g∨Qfz M β hβM p g=g*f)
  (z w:Ae P) (hz1:z≠1) (hz':QaR β z=z)
  (hw:w∉At z) (hw':QaR β w=w∨QaR β w=w*z):
  p<Aa (QiD M β):=by
 have hfx (x:P):f.val (β x)=f.val x:=
  Aj (fun l:QQ M (BG.Cp p)=>l.val x) hf'
 obtain⟨x,hx⟩:=StrictLift.QbW (show f.val≠1 from fun h=>hf (Ad h))
  (Cs 1)
 let a:=(QaQ hz z).comp f.val
 have ha:a∈QiD M β:=by
  refine⟨fun m hm=>?_,fun y=>?_⟩
  ·rw[Br,f.property _ hm,AB]
  ·rw[Br,QbN,hz',Br,hfx]
 have hax:a x=z:=by rw[Br,hx,Qbc]
 have ha1:a≠1:=fun h=>hz1 (hax.symm.trans (Aw h x))
 have notpow (b:P→*Ae P) (he: ∃t∈At z,b x=w*t):
   b∉At a:=by
  obtain⟨t,ht,he⟩:=he
  intro hb
  obtain⟨i,hi⟩:=A2.mp hb
  rw[←hi,Gc,hax] at he
  exact hw (((At z).mul_mem_cancel_right ht).mp
   (he▸(At z).zpow_mem (AU _) i))
 rcases hg' with h|h
 ·let b:=(QaQ hz z).comp g.val
  have hb:b∈QiD M β:=by
   refine⟨fun m hm=>?_,fun y=>?_⟩
   ·rw[Br,g.property _ hm,AB]
   ·have hgy:g.val (β y)=g.val y:=
     Aj (fun l:QQ M (BG.Cp p)=>l.val y) h
    rw[Br,QbN,hz',Br,hgy]
  apply QcO hz ha ha1 hb
  intro hb'
  obtain⟨i,hi⟩:=A2.mp hb'
  apply hg
  refine A2.mpr ⟨i,Ad (A7 fun y=>?_)⟩
  change (f.val^i) y=g.val y
  apply Qhg hz hz1
  rw[Gc,Cg]
  exact(Gc a i y).symm.trans (Aw hi y)
 rcases hw' with k|k
 ·let b:=(QaQ hz w).comp f.val
  have hb:b∈QiD M β:=by
   refine⟨fun m hm=>?_,fun y=>?_⟩
   ·rw[Br,f.property _ hm,AB]
   ·rw[Br,QbN,k,Br,hfx]
  exact QcO hz ha ha1 hb (notpow b ⟨1,El _,by
   rw[Br,hx,Qbc,AD]⟩)
 let b:=(QaQ hz w).comp f.val* (QaQ hz z).comp g.val
 have hb:b∈QiD M β:=by
  refine⟨fun m hm=>?_,fun y=>?_⟩
  ·simp only[b,B8,Br,f.property _ hm,
    g.property _ hm,AB,AK]
  ·have hgy:g.val (β y)=g.val y*f.val y:=
    Aj (fun l:QQ M (BG.Cp p)=>l.val y) h
   simp only[b,B8,Br,Ag,QbN,
    k,hz',Qhf,hfx,hgy]
   ac_rfl
 apply QcO hz ha ha1 hb
 refine notpow b ⟨QaQ hz z (g.val x),(At z).pow_mem (AU _) (g.val x).toAdd.val,?_⟩
 simp only[b,B8,Br,hx,Qbc]
end Tensors
theorem QfA [Finite P] (hp:p.Prime) (hP:IsPGroup p P) (hA:IsPGroup p (MulAut P))
  (hz:Q6 p P) (hr:p<Nat.card (center P)) {M:Subgroup P} (hMn:M.Normal)
  (hW: ¬IsCyclic (P⧸M)) (β:MulAut P) (hβM: ∀x,β x∈M↔x∈M):
  p<Nat.card (QeN M β):=by
 have:Fact p.Prime:=⟨hp⟩
 have:Finite (P→*BG.Cp p):=
  Finite.of_injective (fun f:P→*BG.Cp p=>(f:P→BG.Cp p)) DFunLike.coe_injective
 have:Finite (P→*P):=
  Finite.of_injective (fun f:P→*P=>(f:P→P)) DFunLike.coe_injective
 obtain⟨n,hn⟩:=hA β
 have hd:(Qfz M β hβM p)^(p^n)=1:=by
  have act (k:ℕ) (l:QQ M (BG.Cp p)) (y:P):
    ((Qfz M β hβM p^k) l).val y=l.val ((β^k) y):=by
   induction k generalizing y with
   |zero=>rfl
   |succ k ih=>
    rw[pow_succ',pow_succ β,MulAut.mul_apply,MulAut.mul_apply]
    exact ih (β y)
  exact MulEquiv.ext fun l=>Subtype.ext (MonoidHom.ext fun y=>
   (act _ l y).trans (by rw[hn];rfl))
 have hc:(QaR β)^(p^n)=1:=by
  have act (k:ℕ) (z:center P):((QaR β^k) z).val=(β^k) z.val:=by
   induction k with
   |zero=>rfl
   |succ k ih=>
    rw[pow_succ',pow_succ' β,MulAut.mul_apply,MulAut.mul_apply]
    exact congrArg β ih
  exact MulEquiv.ext fun z=>Subtype.ext ((act _ z).trans (by rw[hn];rfl))
 have ed (l:QQ M (BG.Cp p)):l^p=1:=by
  apply Subtype.ext
  apply MonoidHom.ext
  intro y
  change (l.val^p) y=1
  rw[MonoidHom.pow_apply]
  have hc':Nat.card (BG.Cp p)=p:=Nat.card_zmod _
  simpa only[hc'] using(show l.val y^Nat.card (BG.Cp p)=1 from pow_card_eq_one')
 have ez (z:center P):z^p=1:=Subtype.ext (hz z z.property)
 have hnz: ¬IsCyclic (center P):=by
  intro h
  obtain⟨z,hz'⟩:=IsCyclic.exists_generator (α:=center P)
  exact hr.not_ge ((orderOf_eq_card_of_forall_mem_zpowers hz')▸
   Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (ez z)))
 obtain⟨f,g,hf,hf',hg,hg'⟩:=QjB ed (Qeq hP M hW) _ hd
 obtain⟨z,w,hz1,hz',hw,hw'⟩:=QjB ez hnz _ hc
 have h:=Qfy hz β hβM f g hf hf' hg hg' z w hz1 hz' hw hw'
 let i:QiD M β→QeN M β:=fun a=>⟨(center P).subtype.comp a.val,
  fun x=>(a.val x).property,fun m hm=>congrArg Subtype.val (a.property.1 m hm),
  fun x=>congrArg Subtype.val (a.property.2 x)⟩
 exact lt_of_lt_of_le h (Nat.card_le_card_of_injective i fun _ _ he=>
  Subtype.ext (MonoidHom.ext fun x=>Subtype.ext
   (congrArg (fun u:QeN M β=>u.val x) he)))
end Jordan
variable {p:ℕ} {P:Type} [Group P]
open Jordan in
theorem QeX [Finite P] (hp:p.Prime) (hE:Qam p P) (hEA:Qam p (MulAut P))
  (hS:Qo p P) (hSA:Qo p (MulAut P)) (hz:Q6 p P) (hzA:Q6 p (MulAut P))
  (hr:p<Nat.card (center P)) {M:Subgroup P} (hM:Qb p M)
  (hu: ∀B:Subgroup P,Qb p B→B=M) (hc:M<centralizer (M:Set P))
  (hcard:Nat.card (MulAut P)=Nat.card P):p<Nat.card (center (MulAut P)):=by
 have hch:=SC31.QbX hM hu
 haveI hDn:(Above30.Qt M).Normal:=Qfb hch
 have hDcard:=Above30.Qa7 hp hE hM hc
 have hJ:=QjC hp hE hz hM hc
 have hZM:center P≤M:=fun x hx=>BG.Ql hp hE.1 hM.1 (hz x hx)
  (mem_centralizer_iff.mpr fun y _=>mem_center_iff.mp hx y)
 have hcnt:=SC31.QdM (P:=P) (Above30.Qt M)
 rw[hJ,hDcard] at hcnt
 have hMpos:0<Nat.card M:=Nat.card_pos
 have hPpos:0<Nat.card P:=Nat.card_pos
 have hcnt':((MulAut.conj:P→*MulAut P).range⊔Above30.Qt M).index*Nat.card P=
   Nat.card (MulAut P) *p:=by
  apply Nat.eq_of_mul_eq_mul_right hMpos
  rw[hcnt]
  ring
 rw[hcard,mul_comm (Nat.card P)] at hcnt'
 have hidx:((MulAut.conj:P→*MulAut P).range⊔Above30.Qt M).index=p:=
  Nat.eq_of_mul_eq_mul_right hPpos hcnt'
 obtain⟨β, -,hβ⟩:=Qgg hp hE.2.1 _ hidx
 have hpow: ∀f:P→*P,(∀g,β (f g)=f (β g))→ ∀k:ℕ, ∀g,(β^k) (f g)=f ((β^k) g):=by
  intro f hf k
  induction k with
  |zero=>intro g;rfl
  |succ k ih=>
   intro g
   rw[pow_succ,MulAut.mul_apply,MulAut.mul_apply,hf,ih]
 have hall: ∀f∈QeN M β, ∀α:MulAut P, ∀g,α (f g)=f (α g):=by
  rintro f ⟨hf1,hf2,hf3⟩ α g
  obtain⟨k,hk⟩:=hβ α
  obtain⟨γ,hγE,rfl⟩: ∃γ∈(MulAut.conj:P→*MulAut P).range⊔Above30.Qt M,α=β^k*γ:=
   ⟨_,hk,by group⟩
  rw[MulAut.mul_apply,MulAut.mul_apply,Qdv hZM f hf1 hf2 hγE,hpow f hf3 k]
 have hW:=Qgh hp hE.1 hM.2 hZM hc
 have hjc:=QfA hp hE.1 hE.2.1 hz hr hM.2 hW β (hch β)
 have hkk: ∀f∈QeN M β, ∀x,f (f x)=1:=fun f hf x=>hf.2.1 _ (hZM (hf.1 x))
 let Φ:QeN M β→center (MulAut P):=fun f=>
  ⟨QiC f.1 f.2.1 (hkk f.1 f.2),mem_center_iff.mpr fun α=>by
   ext g
   show α (g*f.1 g)=α g*f.1 (α g)
   rw[map_mul,hall f.1 f.2 α g]⟩
 have hinj:Function.Injective Φ:=by
  intro f₁ f₂ h
  have h':=congrArg (fun z:center (MulAut P)=>(z:MulAut P)) h
  apply Subtype.ext
  ext x
  have:=DFunLike.congr_fun h' x
  exact mul_left_cancel (this:x*f₁.1 x=x*f₂.1 x)
 have hle:=Nat.card_le_card_of_injective Φ hinj
 exact lt_of_lt_of_le hjc hle
end Proved_jordan_center
section Leaves
variable {p:ℕ} {P:Type} [Group P]
theorem Qbt {X:Type} [Group X] [Finite X] [IsCyclic X]:
  Aa (MulAut X)≤Aa X∧(1<Aa X→Aa (MulAut X)<Aa X):=by
 rw[C3]
 exact⟨Nat.totient_le _,H3 _⟩
end Leaves
section Local
variable {p:ℕ} {P:Type} [Group P]
theorem QeJ {Q:Type} [Group Q] (e:P≃*Q):
  {k:ℕ| ∃H:Subgroup P,Qa p H∧Aa H=p^k}⊆
   {k:ℕ| ∃H:Subgroup Q,Qa p H∧Aa H=p^k}:=by
 rintro k ⟨H,hH,hc⟩
 exact⟨H.map e.toMonoidHom,SC31.Qb1 e hH,by
  rw[Bs e.injective];exact hc⟩
theorem Qdc {Q:Type} [Group Q] (e:P≃*Q):Qu p P=Qu p Q:=by
 unfold Qu
 rw[Gq (QeJ e) (QeJ e.symm)]
theorem Qf1 {Q:Type} [Group Q] (e:P≃*Q) (M:Subgroup P):
  Qp p (M.map e.toMonoidHom)=Qp p M:=by
 unfold Qp
 rw[Jf, ←HQ _ _ e.surjective, ←Fl,
  Bs e.injective]
theorem QgJ {Q:Type} [Group Q] (e:P≃*Q):
  {c:ℕ| ∃M:Subgroup P,Qe p M∧Qp p M=c}⊆
   {c:ℕ| ∃M:Subgroup Q,Qe p M∧Qp p M=c}:=by
 rintro c ⟨M,hM,hc⟩
 refine⟨M.map e.toMonoidHom,⟨SC31.Qb1 e hM.1,?_⟩,by rw[Qf1];exact hc⟩
 rw[Bs e.injective,hM.2,Qdc e]
theorem Qg6 {Q:Type} [Group Q] (e:P≃*Q):Qcc p P=Qcc p Q:=by
 unfold Qcc
 rw[Gq (QgJ e) (QgJ e.symm)]
theorem Qg5 {Q:Type} [Group Q] (e:P≃*Q):Qf0 P=Qf0 Q:=
 Monoid.exponent_eq_of_mulEquiv (Ju e)
theorem QaX {M:Subgroup P} (hM:Qe p M):M≤Am (M:Set P):=
 fun x hx=>AC.mpr fun h hh=>hM.1.1 h hh x hx
theorem Qcj {M:Subgroup P} (hM:Qe p M) (hz: ¬Q6 p P):
  M<Am (M:Set P):=by
 obtain⟨z,hzc,hzp⟩: ∃z∈Ae P,z^p≠1:=by
  by_contra h
  push Not at h
  exact hz h
 refine B1 (QaX hM) fun heq=>hzp (hM.1.2 z ?_)
 rw[heq]
 exact AC.mpr fun h _=>Ah.mp hzc h
theorem Qit (hz:Q6 p P):QaN p P=Aa (Ae P):=
 A3 (FF fun z=>⟨fun h=>h.1,fun h=>⟨h,hz z h⟩⟩)
theorem Qis [Finite P] (hp:p.Prime) (hE:Qam p P):Qo p P:=by
 intro z hz hzp
 by_contra hzf
 obtain⟨H,⟨e⟩⟩:=QeW hp hE.1 hz hzp hzf
 have hz1:z≠1:=fun h=>hzf (h▸El _)
 haveI:Nontrivial (At z):=
  ⟨⟨⟨z,AU z⟩,1,fun h=>hz1 (Aj Az h)⟩⟩
 have hcomm: ∀x y:At z,x*y=y*x:=by
  intro x y
  obtain⟨k,hk⟩:=A2.mp x.2
  obtain⟨l,hl⟩:=A2.mp y.2
  apply Ad
  simp only[Cz]
  rw[←hk, ←hl]
  exact zpow_mul_comm z k l
 have:=Qao hp hE.1 hE.2.1 hE.2.2.1 e hcomm
 have:=hE.2.2.2
 omega
theorem Qci {X:Type} [Group X] (h:IsCyclic (MulAut X)):IsMulCommutative X:=by
 apply CX (Ac:X→*MulAut X)
 intro x hx
 exact Ah.mpr fun y=>
  (An.mp (show x*y*x⁻¹=y from
   Aw (Au.mp hx) y)).symm
theorem Qec {X:Type} [Group X] (h:IsCyclic X):IsMulCommutative X:=by
 apply CX (Hg X)
 intro x hx
 rw[Au,Kx] at hx
 rw[hx]
 exact El _
end Local
theorem Qcg {f : ℕ → ℕ} {n i0 : ℕ} (hn : 1 ≤ n) (hper : ∀ i, f (i + n) = f i)
    (hmono : ∀ i, i0 ≤ i → f i ≤ f (i + 1)) : ∀ i, i0 ≤ i → f (i + 1) = f i := by
  intro i hi
  have key : ∀ j, f (i + 1) ≤ f (i + 1 + j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (hmono (i + 1 + j) (by omega))
  have h := key (n - 1)
  rw [show i + 1 + (n - 1) = i + n by omega, hper] at h
  exact le_antisymm h (hmono i hi)
theorem Qch {f : ℕ → ℕ} {n i0 : ℕ} (hn : 1 ≤ n) (hper : ∀ i, f (i + n) = f i)
    (hanti : ∀ i, i0 ≤ i → f (i + 1) ≤ f i) : ∀ i, i0 ≤ i → f (i + 1) = f i := by
  intro i hi
  have key : ∀ j, f (i + 1 + j) ≤ f (i + 1) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hanti (i + 1 + j) (by omega)).trans ih
  have h := key (n - 1)
  rw [show i + 1 + (n - 1) = i + n by omega, hper] at h
  exact le_antisymm (hanti i hi) h
instance lvGroup (G:Type) [Group G] (i:ℕ):Group (NilReduction.Qf G i):=(tower G i).2
section Cycle
variable {G:Type} [Group G]
theorem Qce (hc:Qi G) (i:ℕ):Finite (NilReduction.Qf G i):=(NilReduction.QN hc i).1
theorem QiX (hc:Qi G): ∃n,2≤n∧(∀i,Nonempty (NilReduction.Qf G (i+n)≃*NilReduction.Qf G i))∧
  ∀i k,Nonempty (NilReduction.Qf G (i+k*n)≃*NilReduction.Qf G i):=by
 obtain⟨_,_,n,hn,⟨e⟩⟩:=hc
 have h1: ∀i,Nonempty (NilReduction.Qf G (i+n)≃*NilReduction.Qf G i):=by
  intro i
  rw[Nat.add_comm i n]
  obtain⟨a⟩:=NilReduction.QgP G n i
  obtain⟨b⟩:=NilReduction.QcN e i
  exact⟨a.trans b⟩
 refine⟨n,hn,h1,fun i k=>?_⟩
 induction k with
 |zero=>
  rw[Nat.zero_mul,Nat.add_zero]
  exact⟨MulEquiv.refl _⟩
 |succ k ih=>
  rw[Nat.succ_mul, ←Nat.add_assoc]
  obtain⟨a⟩:=h1 (i+k*n)
  obtain⟨b⟩:=ih
  exact⟨a.trans b⟩
theorem Qf4 (hc:Qi G) (i:ℕ) (h:IsCyclic (NilReduction.Qf G (i+1))):IsCyclic (NilReduction.Qf G i):=by
 haveI:=Qce hc i
 by_contra hn
 have h':IsCyclic (MulAut (NilReduction.Qf G i)):=h
 exact Qf5 (Qci h') hn (Qec h')
theorem QhI (hc:Qi G):
  ∀k m N,m+k=N→IsCyclic (NilReduction.Qf G N)→IsCyclic (NilReduction.Qf G m):=by
 intro k
 induction k with
 |zero=>
  intro m N h hN
  subst h
  exact hN
 |succ k ih=>
  intro m N h hN
  exact Qf4 hc m (ih (m+1) N (by omega) hN)
theorem Qft (hc:Qi G) (j:ℕ): ¬IsCyclic (NilReduction.Qf G j):=by
 intro hj
 obtain⟨n,hn,h1,_⟩:=QiX hc
 obtain⟨e⟩:=h1 j
 have hjn:IsCyclic (NilReduction.Qf G (j+n)):=isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
 have hall: ∀m,m≤j+n→IsCyclic (NilReduction.Qf G m):=fun m hm=>
  QhI hc (j+n-m) m (j+n) (by omega) hjn
 have hcard: ∀m,m+1≤j+n→Nat.card (NilReduction.Qf G (m+1))≤Nat.card (NilReduction.Qf G m):=by
  intro m hm
  haveI:=Qce hc m
  haveI:IsCyclic (NilReduction.Qf G m):=hall m (by omega)
  exact(Qbt (X:=NilReduction.Qf G m)).1
 have hchain: ∀t,1+t≤n→Nat.card (NilReduction.Qf G (1+t))≤Nat.card (NilReduction.Qf G 1):=by
  intro t
  induction t with
  |zero=>intro _;exact le_rfl
  |succ t ih=>
   intro ht
   exact(hcard (1+t) (by omega)).trans (ih (by omega))
 have hn1:=hchain (n-1) (by omega)
 rw[show 1+(n-1)=n by omega] at hn1
 have hG0:IsCyclic (NilReduction.Qf G 0):=hall 0 (by omega)
 haveI:=Qce hc 0
 obtain⟨e0⟩:=h1 0
 have hc0:Nat.card (NilReduction.Qf G (0+n))=Nat.card (NilReduction.Qf G 0):=Nat.card_congr e0.toEquiv
 rw[Nat.zero_add] at hc0
 have h10:Nat.card (NilReduction.Qf G 1)=Nat.card (MulAut (NilReduction.Qf G 0)):=rfl
 by_cases h1G:1<Nat.card (NilReduction.Qf G 0)
 ·have:=(Qbt (X:=NilReduction.Qf G 0)).2 h1G
  omega
 ·have hG1:Nat.card G≤1:=by
   change Nat.card (NilReduction.Qf G 0)≤1
   omega
  haveI:Finite G:=hc.1
  haveI:Subsingleton G:=Finite.card_le_one_iff_subsingleton.mp hG1
  haveI:Subsingleton (MulAut G):=⟨fun a b=>MulEquiv.ext fun x=>Subsingleton.elim _ _⟩
  exact hc.2.1.false (MulEquiv.ofBijective (1:MulAut G→*G)
   ⟨fun a b _=>Subsingleton.elim a b,fun y=>⟨1,Subsingleton.elim _ _⟩⟩)
theorem QjY {p:ℕ} (hp:p.Prime) (hc:Qi G) (h:IsPGroup p G):
  ∀i,IsPGroup p (NilReduction.Qf G i):=by
 haveI:Fact p.Prime:=⟨hp⟩
 haveI:Finite G:=hc.1
 have hnil:Group.IsNilpotent G:=h.isNilpotent
 intro i
 induction i with
 |zero=>exact h
 |succ i ih=>
  haveI:=Qce hc i
  haveI:Group.IsNilpotent (MulAut (NilReduction.Qf G i)):=NilReduction.Qcp hc hnil (i+1)
  exact NilReduction.Qaz ih (Qft hc i)
theorem QjN (hc:Qi G) (i:ℕ):IsEmpty (MulAut (NilReduction.Qf G i)≃*NilReduction.Qf G i):=
 (NilReduction.QN hc i).2.1
end Cycle
theorem Qjr (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hc : Qi G) (h : IsPGroup p G) :
    False := by
  obtain ⟨n, hn, h1, -⟩ := QiX hc
  have hfin := Qce hc
  have hpg := QjY hp hc h
  have hnc := Qft hc
  have hzc : ∀ i, 0 ≤ i → Qf0 (NilReduction.Qf G (i + 1)) = Qf0 (NilReduction.Qf G i) :=
    Qch (f := fun i => Qf0 (NilReduction.Qf G i)) (by omega)
      (fun i => Qg5 (h1 i).some)
      (fun i _ => by haveI := hfin i; exact (Qfr hp (hpg i) (hpg (i + 1)) (hnc i)).1)
  have hnab : ∀ i, ¬ IsMulCommutative (NilReduction.Qf G i) := by
    intro i hab
    haveI := hfin i
    have h2 : Qf0 (MulAut (NilReduction.Qf G i)) < Qf0 (NilReduction.Qf G i) :=
      (Qfr hp (hpg i) (hpg (i + 1)) (hnc i)).2 hab
    have h3 : Qf0 (MulAut (NilReduction.Qf G i)) = Qf0 (NilReduction.Qf G i) := hzc i (Nat.zero_le _)
    omega
  have hrk : ∀ i, 0 ≤ i → Qu p (NilReduction.Qf G (i + 1)) = Qu p (NilReduction.Qf G i) :=
    Qcg (f := fun i => Qu p (NilReduction.Qf G i)) (by omega)
      (fun i => Qdc (h1 i).some)
      (fun i _ => by haveI := hfin i; exact QhD hp (hpg i) (hpg (i + 1)) (hnab i))
  have hE : ∀ i, Qam p (NilReduction.Qf G i) := fun i =>
    ⟨hpg i, hpg (i + 1), hnab i, hrk i (Nat.zero_le _)⟩
  have hS : ∀ i, Qo p (NilReduction.Qf G i) := fun i => by haveI := hfin i; exact Qis hp (hE i)
  have hqm : ∀ i, Qcc p (NilReduction.Qf G (i + 1)) ≤ Qcc p (NilReduction.Qf G i) - 1 := fun i => by
    haveI := hfin i; exact Qjq hp (hE i) (hS i)
  have hqc : ∀ i, 0 ≤ i → Qcc p (NilReduction.Qf G (i + 1)) = Qcc p (NilReduction.Qf G i) :=
    Qch (f := fun i => Qcc p (NilReduction.Qf G i)) (by omega)
      (fun i => Qg6 (h1 i).some)
      (fun i _ => (hqm i).trans (Nat.sub_le _ _))
  have hNM : ∀ i, ∃ M : Subgroup (NilReduction.Qf G i), Qb p M := by
    intro i
    haveI := hfin i
    have a := hqm i
    have b := hqc i (Nat.zero_le _)
    exact QbU hp (hpg i) (by omega)
  have bigsF : ∀ j, (∀ k, j ≤ k → QbD p (NilReduction.Qf G k)) → False := by
    intro j hb
    haveI := hfin j
    haveI := hfin (j + 1)
    have hU : Qa2 p (NilReduction.Qf G j) :=
      QeF hp (hE j) (hE (j + 1)) (hS j) (hS (j + 1)) (hb (j + 1) (by omega))
    have hUA : Qa2 p (NilReduction.Qf G (j + 1)) :=
      QeF hp (hE (j + 1)) (hE (j + 2)) (hS (j + 1)) (hS (j + 2)) (hb (j + 2) (by omega))
    exact Qha hp (hE j) (hE (j + 1)) (hS j) (hS (j + 1)) (hb j le_rfl) (hb (j + 1) (by omega))
      hU hUA
  obtain ⟨j, hj⟩ : ∃ j, ¬ QbD p (NilReduction.Qf G j) := by
    by_contra hcon
    push Not at hcon
    exact bigsF 0 fun k _ => hcon k
  have hZj : Q6 p (NilReduction.Qf G j) := by
    by_contra hz
    obtain ⟨M, hM⟩ := hNM j
    exact hj ⟨M, hM, Qcj hM.1 hz⟩
  have hZ : ∀ k, j ≤ k → Q6 p (NilReduction.Qf G k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hZj
    | succ k _ ih =>
      haveI := hfin k
      exact Qdo hp (hpg k) (hpg (k + 1)) (hnc k) ih
  have huniq : ∀ k, j ≤ k → p < Nat.card (center (NilReduction.Qf G k)) → ∀ M : Subgroup (NilReduction.Qf G k),
      Qb p M → ∀ B : Subgroup (NilReduction.Qf G k), Qb p B → B = M := by
    intro k hk hr M hM B hB
    haveI := hfin k
    exact QcD hp (hE k) (hS k) hM hB (Or.inl (by rw [Qit (hZ k hk)]; exact hr))
  have hmono : ∀ k, j ≤ k → Nat.card (NilReduction.Qf G k) ≤ Nat.card (NilReduction.Qf G (k + 1)) := by
    intro k hk
    haveI := hfin k
    by_cases hr : p < Nat.card (center (NilReduction.Qf G k))
    · obtain ⟨M, hM⟩ := hNM k
      have hu := huniq k hk hr M hM
      rcases lt_or_eq_of_le (QaX hM.1) with hlt | heq
      · exact Qbs hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
          (hZ (k + 1) (by omega)) hr hM hu hlt
      · exact (Q8 hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
          hr hM hu heq.symm).le
    · exact Qeb hp (hpg k) (hnab k) (by omega)
  have hcard : ∀ k, j ≤ k → Nat.card (NilReduction.Qf G (k + 1)) = Nat.card (NilReduction.Qf G k) :=
    Qcg (f := fun i => Nat.card (NilReduction.Qf G i)) (by omega)
      (fun i => Nat.card_congr (h1 i).some.toEquiv) hmono
  obtain ⟨k0, hk0, hr0⟩ : ∃ k0, j ≤ k0 ∧ p < Nat.card (center (NilReduction.Qf G k0)) := by
    by_contra hcon
    push Not at hcon
    haveI := hfin j
    have hm := QhE hp (hE j) (hS j) (hcon j le_rfl) (hcard j le_rfl) (QjN hc j)
    exact absurd hm (not_lt.mpr (hcon (j + 1) (by omega)))
  have hstep : ∀ k, j ≤ k → p < Nat.card (center (NilReduction.Qf G k)) →
      QbD p (NilReduction.Qf G k) ∧ p < Nat.card (center (NilReduction.Qf G (k + 1))) := by
    intro k hk hr
    haveI := hfin k
    obtain ⟨M, hM⟩ := hNM k
    have hu := huniq k hk hr M hM
    rcases lt_or_eq_of_le (QaX hM.1) with hlt | heq
    · exact ⟨⟨M, hM, hlt⟩, QeX hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
        (hZ (k + 1) (by omega)) hr hM hu hlt (hcard k hk)⟩
    · have h3 := Q8 hp (hE k) (hE (k + 1)) (hS k) (hS (k + 1)) (hZ k hk)
        hr hM hu heq.symm
      have h2 : Nat.card (MulAut (NilReduction.Qf G k)) = Nat.card (NilReduction.Qf G k) := hcard k hk
      omega
  have hrall : ∀ k, k0 ≤ k → p < Nat.card (center (NilReduction.Qf G k)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hr0
    | succ k hk ih => exact (hstep k (by omega) ih).2
  exact bigsF k0 fun k hk => (hstep k (by omega) (hrall k hk)).1
end PG
namespace NilReduction
variable {G H:Type} [Group G] [Group H]
local instance levelGroup (G:Type) [Group G] (i:ℕ):Group (PG.NilReduction.Qf G i):=
 (tower G i).2
section Product
variable {ι:Type} [Fintype ι] {X:ι→Type} [∀i,Group (X i)]
theorem Qgx (cop:Pairwise fun i j=>(Aa (X i)).Coprime (Aa (X j)))
  (f:MulAut (∀i,X i)) (i:ι) (x y: ∀i,X i) (h:x i=y i):
  f x i=f y i:=by
 classical
 let m:= ∏j∈HM.erase i,Aa (X j)
 have hm:(Aa (X i)).Coprime m:=GR.mpr
  fun j hj=>cop (Jh.mp hj).1.symm
 have hp:(x/y)^m=1:=by
  funext j
  rw[Gf,Fp]
  by_cases hj:j=i
  ·subst j
   simp[h]
  ·exact AS.mp ((B9 _).trans
    (Finset.dvd_prod_of_mem (fun j=>Aa (X j)) (Jh.mpr
     ⟨hj,Fg _⟩)))
 have im:=Aj (fun z=>f z i) hp
 simp only[AE,C8,Gf,Pi.div_apply,AB,Fp] at im
 exact Fy.mp (CL.mp
  (B3 hm (B9 _) (A4 im)))
theorem QjF (cop:Pairwise fun i j=>(Aa (X i)).Coprime (Aa (X j))):
  Nonempty ((∀i,MulAut (X i))≃*MulAut (∀i,X i)):=by
 classical
 let F:(∀i,MulAut (X i))→*MulAut (∀i,X i):=
  {toFun:=fun a=>Ej a
   map_one':=rfl
   map_mul':=fun _ _=>rfl}
 refine⟨A9 F ⟨?_,?_⟩⟩
 ·intro a b h
  funext i
  apply Ay
  intro x
  have eq:=Aj (fun e:MulAut (∀i,X i)=>e (BT i x) i) h
  change a i ((BT i x: ∀j,X j) i)=b i ((BT i x: ∀j,X j) i) at eq
  simpa using eq
 ·intro f
  let E (i:ι):MulAut (X i):=
   {toFun:=fun x=>f (BT i x) i
    invFun:=fun x=>f.symm (BT i x) i
    left_inv:=by
     intro x
     refine(Qgx cop f.symm i _ (f (BT i x)) (by simp)).trans ?_
     simp
    right_inv:=by
     intro x
     refine(Qgx cop f i _ (f.symm (BT i x)) (by simp)).trans ?_
     simp
    map_mul':=by
     intro x y
     simp[Hh]}
  refine⟨E,Ay fun x=>Bi fun i=>?_⟩
  exact Qgx cop f i (BT i (x i)) x (by simp)
end Product
noncomputable abbrev Syl (G:Type) [Group G] (p:ℕ):Subgroup G:=(Cj:Sylow p G)
abbrev Pr (G:Type):= ↥(Aa G).primeFactors
theorem QfO (G:Type) [Group G] [Finite G] [Ao G]:
  Nonempty ((∀p:Pr G,Syl G p)≃*G):=by
 let e:=Sylow.directProductOfNormal (G:=G) (fun _=>inferInstance)
 have d:Nonempty ((∀p:Pr G, ∀P:Sylow p G,P)≃* (∀p:Pr G,Syl G p)):=by
  refine⟨Ej ?_⟩
  intro p
  haveI:Fact (GF p.val):=⟨AF p.property⟩
  letI:=Sylow.unique_of_normal (Cj:Sylow p G) inferInstance
  exact KE _
 obtain⟨f⟩:=d
 exact⟨f.symm.trans e⟩
theorem QbR (G:Type) [Group G] [Finite G] [Ao G]:
  Nonempty ((∀p:Pr G,MulAut (Syl G p))≃*MulAut G):=by
 obtain⟨e⟩:=QfO G
 have cop:Pairwise fun i j:Pr G=>(Aa (Syl G i)).Coprime (Aa (Syl G j)):=by
  intro i j hij
  have:Fact (GF i.val):=⟨AF i.property⟩
  have:Fact (GF j.val):=⟨AF j.property⟩
  exact JJ i j (fun h=>hij (Ad h)) _ _
   (Cj:Sylow i G).isPGroup' (Cj:Sylow j G).isPGroup'
 obtain⟨f⟩:=QjF (X:=fun i:Pr G=> ↥(Syl G i)) cop
 exact⟨f.trans (Cn e)⟩
section Separation
open Subgroup
variable {p q:ℕ} [hp:Fact p.Prime] [Finite G]
variable [Ao (MulAut G)] [hq:Fact q.Prime]
end Separation
section Components
variable {p:ℕ} [hp:Fact p.Prime] [Finite G]
theorem QgW [Finite H] (p:ℕ) [Fact p.Prime] (e:G≃*H):
  Nonempty (Syl G p≃*Syl H p):=by
 let Q:=Iz (f:=e.toMonoidHom) e.surjective (Cj:Sylow p G)
 exact⟨(e.subgroupMap (Syl G p)).trans (Q.equiv Cj)⟩
omit hp [Finite G] in
theorem Qh8 (hg:IsPGroup p G):Nonempty (Syl G p≃*G):=by
 have ht:IsPGroup p (⊤ :Subgroup G):=hg.to_subgroup _
 have he:Syl G p= ⊤ :=((Cj:Sylow p G).is_maximal' ht E3).symm
 exact⟨(HJ he).trans KF⟩
theorem Qib (hg:IsPGroup 2 G) [IsCyclic G]:IsPGroup 2 (MulAut G):=by
 obtain⟨n,hn⟩:=IsPGroup.iff_card.mp hg
 cases n with
 |zero=>exact IsPGroup.of_card (n:=0) (by rw[IsCyclic.card_mulAut,hn];simp)
 |succ n=>
  exact IsPGroup.of_card (n:=n) (by rw[IsCyclic.card_mulAut,hn,
   Nat.totient_prime_pow_succ Nat.prime_two];simp)
def Bad (G:Type) [Group G] (p:ℕ):=
 p∈(Aa G).primeFactors∧p≠2∧IsCyclic (Syl G p)
variable [Ao G] [Ao (MulAut G)]
theorem QfP (i:Pr G):Ao (MulAut (Syl G i)):=by
 classical
 obtain⟨e⟩:=QbR G
 have:Ao (∀j:Pr G,MulAut (Syl G j)):=Ef e.symm
 apply CO (DF (fun j:Pr G=>MulAut (Syl G j)) i)
 exact fun x=>⟨BT i x,Ii _ _⟩
theorem Qcy (i:Pr G) (hn: ¬Bad G i):IsPGroup i (MulAut (Syl G i)):=by
 have:Fact (GF i.val):=⟨AF i.property⟩
 have:=QfP i
 by_cases hc:IsCyclic (Syl G i)
 ·have he:i.val=2:=by_contra fun h=>hn ⟨i.property,h,hc⟩
  have h:IsPGroup i.val (Syl G i):=(Cj:Sylow i G).isPGroup'
  rw[he] at h hc⊢
  exact Qib h
 ·exact PG.NilReduction.Qaz (Cj:Sylow i G).isPGroup' hc
theorem Qjf (hl: ∀r,p<r→ ¬Bad G r) (i:Pr G) (hne:i.val≠p):
  p.Coprime (Nat.card (MulAut (Syl G i))):=by
 have hi:=Nat.prime_of_mem_primeFactors i.property
 have:Fact (Nat.Prime i.val):=⟨hi⟩
 by_cases hb:Bad G i
 ·have lt:i.val<p:=lt_of_le_of_ne (le_of_not_gt fun h=>hl _ h hb) hne
  have hc:=hb.2.2
  obtain⟨k,hk⟩:=IsPGroup.iff_card.mp (default:Sylow i G).isPGroup'
  rw[IsCyclic.card_mulAut,show Nat.card (Syl G i)=i.val^k from hk]
  cases k with
  |zero=>simp
  |succ n=>
   rw[Nat.totient_prime_pow_succ hi]
   exact(((Nat.coprime_primes hp.out hi).mpr hne.symm).pow_right n).mul_right
    (Nat.coprime_of_lt_prime (by have:=hi.two_le;omega) (by omega) hp.out)
 ·obtain⟨k,hk⟩:=IsPGroup.iff_card.mp (Qcy i hb)
  rw[hk]
  exact((Nat.coprime_primes hp.out hi).mpr hne.symm).pow_right _
theorem Qh9 (hl: ∀r,p<r→ ¬Bad G r):
  (p∈(Aa (MulAut G)).primeFactors→p∈(Aa G).primeFactors)∧
  (p∈(Aa G).primeFactors→
   Nonempty (Syl (MulAut G) p≃*Syl (MulAut (Syl G p)) p)):=by
 classical
 obtain⟨e⟩:=QbR G
 let P:=(Cj:Sylow p (MulAut G))
 have van (x:P) (j:Pr G) (hj:j.val≠p):e.symm x.val j=1:=by
  obtain⟨k,hk⟩:=P.isPGroup' x
  have he:x.val^p^k=1:=Aj Az hk
  have hx:e.symm x.val j^p^k=1:=by
   rw[←Gf, ←AE,he,AB,Fp]
  exact CL.mp (B3 ((Qjf hl j hj).pow_left k)
   (A4 hx) (B9 _))
 constructor
 ·intro hin
  by_contra h
  have:Nontrivial P:=(Dp _).mpr
   (P.ne_bot_of_dvd_card (Dv hin))
  obtain⟨x,hx⟩:=D3 (1:P)
  exact hx (Ad (e.symm.map_eq_one_iff.mp (Bi fun j=>
   van x j (fun he=>h (he▸j.property)))))
 ·intro hin
  let i:Pr G:=⟨p,hin⟩
  let f:=(DF (fun j:Pr G=>MulAut (Syl G j)) i).comp e.symm.toMonoidHom
  have hf:Av f:=by
   intro y
   refine⟨e (BT i y),?_⟩
   change e.symm (e _) i=y
   rw[e.symm_apply_apply,Ii]
  let Q:=Iz hf P
  have inj:Ap (f.subgroupMap P):=by
   apply(DY _).mp
   apply FC.mpr
   intro x hx
   apply BR.mpr
   apply Ad
   apply e.symm.map_eq_one_iff.mp
   funext j
   by_cases hj:j.val=p
   ·have hji:j=i:=Ad hj
    subst j
    exact Aj Az (Au.mp hx)
   exact van x j hj
  exact⟨(A9 (f.subgroupMap P) ⟨inj,f.subgroupMap_surjective P⟩).trans
   (Q.equiv Cj)⟩
theorem Qia (hl: ∀r,p<r→ ¬Bad G r) (hb:Bad (MulAut G) p):
  Bad G p∧Aa (Syl (MulAut G) p)<Aa (Syl G p):=by
 obtain⟨occ,iso⟩:=Qh9 hl
 have hin:=occ hb.1
 let i:Pr G:=⟨p,hin⟩
 obtain⟨e⟩:=iso hin
 have hc:IsCyclic (Syl G p):=by
  by_contra hn
  have:Ao (MulAut (Syl G p)):=QfP i
  have hg:IsPGroup p (Syl G p):=(Cj:Sylow p G).isPGroup'
  obtain⟨f⟩:=Qh8 (PG.NilReduction.Qaz hg hn)
  exact PG.NilReduction.Qbw hg hb.2.1 hn ((e.trans f).isCyclic.mp hb.2.2)
 refine⟨⟨hin,hb.2.1,hc⟩,?_⟩
 rw[A3 e.toEquiv]
 refine H8 (GD _) ?_
 rw[C3]
 exact H3 _ ((GI _).mpr
  ((Cj:Sylow p G).ne_bot_of_dvd_card (Dv hin)))
end Components
theorem QiK (hc:Qi G) (hn:Group.IsNilpotent G) (p:ℕ) (hp:p.Prime)
  (hl: ∀r,p<r→ ¬Bad G r) (n:ℕ):
  (∀r,p<r→ ¬Bad (PG.NilReduction.Qf G n) r)∧
  (Bad (PG.NilReduction.Qf G n) p→Nat.card (Syl (PG.NilReduction.Qf G n) p)+n≤Nat.card (Syl G p)):=by
 have:Fact p.Prime:=⟨hp⟩
 induction n with
 |zero=>exact⟨hl,fun _=>le_rfl⟩
 |succ n ih=>
  have:Finite (PG.NilReduction.Qf G n):=(PG.NilReduction.QN hc n).1
  have:Group.IsNilpotent (PG.NilReduction.Qf G n):=PG.NilReduction.Qcp hc hn n
  have:Group.IsNilpotent (MulAut (PG.NilReduction.Qf G n)):=PG.NilReduction.Qcp hc hn (n+1)
  constructor
  ·intro r hr hb
   have:Fact r.Prime:=⟨Nat.prime_of_mem_primeFactors hb.1⟩
   exact ih.1 r hr (Qia (G:=PG.NilReduction.Qf G n) (p:=r)
    (fun s hs=>ih.1 s (lt_trans hr hs)) hb).1
  ·intro hb
   obtain⟨hb',hlt⟩:=Qia ih.1 hb
   change Nat.card (Syl (PG.NilReduction.Qf G (n+1)) p)<Nat.card (Syl (PG.NilReduction.Qf G n) p) at hlt
   have:=ih.2 hb'
   omega
theorem QjS (hc:Qi G) (hn:Ao G): ∀p, ¬Bad G p:=by
 classical
 intro q hq
 let s:=(Aa G).primeFactors.filter (Bad G)
 have hs:s.Nonempty:=⟨q,Da.mpr ⟨hq.1,hq⟩⟩
 obtain⟨p,hp,hmax⟩:=s.exists_max_image id hs
 have hb:=(Da.mp hp).2
 have hl: ∀r,p<r→ ¬Bad G r:=fun r hr h=>
  (not_le.mpr hr) (hmax r (Da.mpr ⟨h.1,h⟩))
 have hprime:=AF hb.1
 have:Fact p.Prime:=⟨hprime⟩
 obtain⟨n,h2,⟨e⟩⟩:=hc.2.2
 have:Finite G:=hc.1
 have:Finite (PG.NilReduction.Qf G n):=(PG.NilReduction.QN hc n).1
 obtain⟨f⟩:=QgW p (G:=PG.NilReduction.Qf G n) e
 have hb':Bad (PG.NilReduction.Qf G n) p:=by
  refine⟨?_,hb.2.1,f.isCyclic.mpr hb.2.2⟩
  rw[A3 e.toEquiv]
  exact hb.1
 have hle:=(QiK hc hn p hprime hl n).2 hb'
 rw[A3 f.toEquiv] at hle
 omega
theorem QeC (hc:Qi G) (hn:Group.IsNilpotent G) (p n:ℕ)
  (hin:p∈(Nat.card (PG.NilReduction.Qf G n)).primeFactors):
  Nonempty (PG.NilReduction.Qf (Syl G p) n≃*Syl (PG.NilReduction.Qf G n) p):=by
 have:Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hin⟩
 induction n with
 |zero=>exact⟨MulEquiv.refl _⟩
 |succ n ih=>
  have h:=PG.NilReduction.QN hc n
  have:Finite (PG.NilReduction.Qf G n):=h.1
  have hnil:=PG.NilReduction.Qcp hc hn n
  have:Group.IsNilpotent (MulAut (PG.NilReduction.Qf G n)):=PG.NilReduction.Qcp hc hn (n+1)
  have good:=QjS h hnil
  obtain⟨occ,iso⟩:=Qh9 (G:=PG.NilReduction.Qf G n) (p:=p) (fun r _=>good r)
  have hi:=occ hin
  obtain⟨e⟩:=ih hi
  obtain⟨f⟩:=iso hi
  obtain⟨g⟩:=Qh8 (Qcy (G:=PG.NilReduction.Qf G n) ⟨p,hi⟩ (good p))
  exact⟨(MulAut.congr e).trans (f.trans g).symm⟩
theorem Qd3 (hc:Qi G) (hn:Ao G) (i:Pr G)
  (hm:IsEmpty (MulAut (Syl G i)≃*Syl G i)):Qi (Syl G i):=by
 have:Fact i.val.Prime:=⟨AF i.property⟩
 obtain⟨n,h2,⟨e⟩⟩:=hc.2.2
 have:Finite G:=hc.1
 have:Finite (PG.NilReduction.Qf G n):=(PG.NilReduction.QN hc n).1
 have hin:i.val∈(Aa (PG.NilReduction.Qf G n)).primeFactors:=by
  rw[A3 e.toEquiv]
  exact i.property
 obtain⟨f⟩:=QeC hc hn i n hin
 obtain⟨g⟩:=QgW i (G:=PG.NilReduction.Qf G n) e
 exact⟨inferInstance,hm,n,h2,⟨f.trans g⟩⟩
end NilReduction
open NilReduction
theorem QjM (G:Type) [Group G] (hG:Qi G) (hnil:Ao G)
  (hnp: ∀p:ℕ,p.Prime→ ¬IsPGroup p G):
  ∃(p:ℕ) (H:Type) (_:Group H),p.Prime∧Qi H∧IsPGroup p H:=by
 classical
 clear hnp
 have:Finite G:=hG.1
 by_contra h
 have fixed: ∀i:Pr G,Nonempty (MulAut (Syl G i)≃*Syl G i):=by
  intro i
  by_contra he
  exact h ⟨i,Syl G i,inferInstance,AF i.property,
   Qd3 hG hnil i ⟨fun e=>he ⟨e⟩⟩,(Cj:Sylow i G).isPGroup'⟩
 obtain⟨e⟩:=QbR G
 obtain⟨f⟩:=QfO G
 exact hG.2.1.false ((e.symm.trans (Ej fun i=>(fixed i).some)).trans f)
namespace Direct
open Subgroup
open scoped commutatorElement
variable {K G N X Y:Type} [Group K] [Group G] [Group N] [Group X] [Group Y]
local instance levelGroup (G:Type) [Group G] (n:ℕ):Group (PG.NilReduction.Qf G n):=(tower G n).2
theorem QgD (e:MulAut X≃*Y) (n:ℕ):
  Nonempty (PG.NilReduction.Qf X (n+1)≃*PG.NilReduction.Qf Y n):=by
 induction n with
 |zero=>exact⟨e⟩
 |succ n ih=>exact⟨MulAut.congr ih.some⟩
def Qin (K G:Type) [Group K] [Group G]:Prop:=
 ∃(f:G→*K) (d:ℕ), ∀x,f x=1→x∈AT G d
theorem Qcz (d:ℕ) (x:X)
  (hx:MulAut.conj x∈Subgroup.upperCentralSeries (MulAut X) d):
  x∈Subgroup.upperCentralSeries X (d+1):=by
 induction d generalizing x with
 |zero=>
  rw[Subgroup.upperCentralSeries_zero,mem_bot] at hx
  rw[Subgroup.upperCentralSeries_one,Subgroup.mem_center_iff]
  intro y
  have h:=DFunLike.congr_fun hx y
  rw[MulAut.conj_apply,MulAut.one_apply,mul_inv_eq_iff_eq_mul] at h
  exact h.symm
 |succ d ih=>
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  apply ih
  rw[map_commutatorElement]
  exact Subgroup.mem_upperCentralSeries_succ_iff.mp hx _
theorem Qhy (h:Qin K (MulAut X)):Qin K X:=by
 obtain⟨f,d,hf⟩:=h
 exact⟨f.comp Ac,d+1,fun x hx=>Qcz d x (hf _ hx)⟩
theorem QcA (e:X≃*K×N) (d:ℕ) (x:X) (hk:(e x).1=1)
  (hn:(e x).2∈Subgroup.upperCentralSeries N d):
  x∈Subgroup.upperCentralSeries X d:=by
 induction d generalizing x with
 |zero=>
  rw[Subgroup.upperCentralSeries_zero,mem_bot] at hn⊢
  exact e.injective ((Prod.ext hk hn:e x=1).trans (map_one e).symm)
 |succ d ih=>
  apply Subgroup.mem_upperCentralSeries_succ_iff.mpr
  intro y
  apply ih
  ·simp[commutatorElement_def,hk]
  ·simpa[commutatorElement_def] using
    Subgroup.mem_upperCentralSeries_succ_iff.mp hn (e y).2
theorem Qfo (hn:Ao N) (e:X≃*K×N):Qin K X:=by
 obtain⟨d,hd⟩:=hn.nilpotent'
 exact⟨(DB K N).comp e.toMonoidHom,d,
  fun x hx=>QcA e d x hx (by rw[hd];exact By _)⟩
theorem Qi2 [Finite K] (hk:Qk K) (f:K×X→*K) (d:ℕ)
  (hf: ∀x,f x=1→x∈Subgroup.upperCentralSeries (K×X) d):
  Function.Bijective (fun k:K=>f (k,1))∧(∀x:X,f (1,x)=1)∧
  Group.IsNilpotent X:=by
 have hzero: ∀i,Subgroup.upperCentralSeries K i= ⊥ :=by
  intro i
  induction i with
  |zero=>rfl
  |succ i ih=>
   ext k
   rw[Subgroup.mem_upperCentralSeries_succ_iff, ←hk.1,Subgroup.mem_center_iff]
   simp only[ih,mem_bot,commutatorElement_eq_one_iff_mul_comm,eq_comm]
 have hi:Function.Injective (fun k:K=>f (k,1)):=by
  apply(injective_iff_map_eq_one (f.comp (MonoidHom.inl K X))).mpr
  intro k h
  have hu:k∈Subgroup.upperCentralSeries K d:=
   Subgroup.upperCentralSeries.map (f:=MonoidHom.fst K X)
    (fun a=>⟨(a,1),rfl⟩) d ⟨(k,1),hf _ h,rfl⟩
  rwa[hzero,mem_bot] at hu
 have hs:=Finite.surjective_of_injective hi
 have hz: ∀x:X,f (1,x)=1:=by
  intro x
  rw[←mem_bot, ←hk.1,Subgroup.mem_center_iff]
  intro k
  obtain⟨a,rfl⟩:=hs k
  change f (a,1) *f (1,x)=f (1,x) *f (a,1)
  rw[←map_mul, ←map_mul]
  simp
 refine⟨⟨hi,hs⟩,hz,⟨d,eq_top_iff.mpr ?_⟩⟩
 intro x _
 exact Subgroup.upperCentralSeries.map (f:=MonoidHom.snd K X)
  (fun a=>⟨(1,a),rfl⟩) d ⟨(1,x),hf _ (hz x),rfl⟩
local instance centerComm (N:Type) [Group N]:CommGroup (Ae N) where
 mul_comm a b:=Ad (Ah.mp b.property a)
abbrev QS (K N:Type) [Group K] [Group N]:=K→*Ae N
theorem Qi1 [Finite K] [Finite N] [Finite X] (hk:Qk K)
  (hn:Ao N) (e:K×X≃*K×N):
  ∃(c:K) (u:QS K N) (v:X≃*N),
   ∀k x,e (k,x)=(Ac c k,(u k:N) *v x):=by
 obtain⟨d,hd⟩:=hn.nilpotent'
 let f:=(DB K N).comp e.toMonoidHom
 obtain⟨hb,hz,_⟩:=Qi2 hk f d
  (fun z h=>QcA e d z h (by rw[hd];exact By _))
 obtain⟨c,hc⟩:=hk.2 (A9 (f.comp (EO K X)) hb)
 let g:=(Ep K N).comp e.toMonoidHom
 have hcard:Aa X=Aa N:=by
  have h:=A3 e.toEquiv
  rw[Bh,Bh] at h
  exact Cq AO h
 have hi:Ap (g.comp (Io K X)):=by
  intro a b h
  have he:e (1,a)=e (1,b):=Bq ((hz a).trans (hz b).symm) h
  exact Aj FW (e.injective he)
 let v:=A9 (g.comp (Io K X))
  ((BF _).mpr ⟨hi,hcard⟩)
 have hu: ∀k,g (k,1)∈Ae N:=by
  intro k
  rw[Ah]
  intro n
  obtain⟨x,rfl⟩:=v.surjective n
  change g (1,x) *g (k,1)=g (k,1) *g (1,x)
  rw[←Ag, ←Ag]
  simp
 refine⟨c,(g.comp (EO K X)).codRestrict (Ae N) hu,v,?_⟩
 intro k x
 have he:(k,x)=((k,1):K×X) * (1,x):=by simp
 rw[he,Ag]
 apply Bq
 ·change f (k,1) *f (1,x)=Ac c k
  rw[hz,AD,hc]
  rfl
 ·rfl
theorem Qil [Finite K] [Finite N] [Finite X] (hk:Qk K)
  (hn:Ao N) (e:K×X≃*K×N):Nonempty (X≃*N):=by
 obtain⟨_,_,v,_⟩:=Qi1 hk hn e
 exact⟨v⟩
def Qbr (K N:Type) [Group K] [Group N]:MulAut N→*MulAut (QS K N) where
 toFun a:=(Ju a).monoidHomCongrRight
 map_one':=by ext;rfl
 map_mul' _ _:=by ext;rfl
abbrev QP (K N:Type) [Group K] [Group N]:=QS K N⋊[Qbr K N] MulAut N
local instance finiteNext [Finite K] [Finite N]:Finite (QP K N):=by
 have:Finite (QS K N):=
  BH (fun u:QS K N=>(u:K→Ae N)) Cu
 exact HB _ Fa.symm
def QgZ (c:K) (u:QS K N) (v:MulAut N):K×N→*K×N where
 toFun z:=(Ac c z.1,(u z.1:N) *v z.2)
 map_one':=by simp
 map_mul' a b:=by
  apply Bq
  ·exact Ag (Ac c) _ _
  ·change (u (a.1*b.1):N) *v (a.2*b.2)=(u a.1:N) *v a.2* ((u b.1:N) *v b.2)
   rw[Ag,Ag,Cz,Ak, ←Ak (u b.1:N),
    ←Ah.mp (u b.1).property (v a.2)]
   simp only[Ak]
theorem QfU [Finite K] [Finite N] (c:K) (u:QS K N) (v:MulAut N):
  ET (QgZ c u v):=by
 suffices hi:Ap (QgZ c u v) from ⟨hi,CJ hi⟩
 rintro⟨a,x⟩ ⟨b,y⟩ h
 have hab:=(Ac c).injective (show Ac c a=Ac c b from Aj EU h)
 subst b
 have hxy:(u a:N) *v x=(u a:N) *v y:=Aj FW h
 rw[v.injective (Bx hxy)]
noncomputable def Qhx (K N:Type) [Group K] [Group N] [Finite K] [Finite N]:
  K×QP K N→*MulAut (K×N) where
 toFun z:=A9 _ (QfU z.1 z.2.left z.2.right)
 map_one':=by
  apply Ay
  rintro⟨k,x⟩
  change (Ac (1:K) k,(↑((1:QS K N) k):N) *x)=(k,x)
  simp
 map_mul' a b:=by
  apply Ay
  rintro⟨k,x⟩
  apply Bq
  ·exact Aw (Ag Ac a.1 b.1) k
  ·change (a.2.left k:N) *a.2.right (b.2.left k) *a.2.right (b.2.right x)=
    (a.2.left (Ac b.1 k):N) *a.2.right ((b.2.left k:N) *b.2.right x)
   have h:a.2.left (Ac b.1 k)=a.2.left k:=by
    rw[As,Ag,Ag,AG,BU (a.2.left b.1),
     Ax]
   rw[h,Ag,Ak]
theorem Qfp [Finite K] [Finite N] (hk:Qk K) (hn:Ao N):
  Nonempty (MulAut (K×N)≃*K×QP K N):=by
 refine⟨(A9 (Qhx K N) ⟨?_,?_⟩).symm⟩
 ·apply(BB _).mpr
  rintro⟨c,⟨u,v⟩⟩ h
  have he: ∀k x,(Ac c k,(u k:N) *v x)=(k,x):=
   fun k x=>Aw h (k,x)
  have hc:c=1:=by
   rw[←BR, ←hk.1,Ah]
   intro k
   have hh:Ac c k=k:=Aj EU (he k 1)
   rw[As,An] at hh
   exact hh.symm
  have hu:u=1:=by
   ext k
   simpa using Aj FW (he k 1)
  have hv:v=1:=by
   apply Ay
   intro x
   simpa using Aj FW (he 1 x)
  subst c u v
  rfl
 ·intro e
  obtain⟨c,u,v,h⟩:=Qi1 hk hn e
  exact⟨(c,⟨u,v⟩),Ay fun z=>(h z.1 z.2).symm⟩
theorem Qg2 {m:ℕ} (ho:Odd m) (hn:Group.IsNilpotent X) (x y:X)
  (hp:x^m=1) (hi:x*y=y*x⁻¹):x=1:=by
 obtain⟨d,hd⟩:=hn.nilpotent'
 have hx:x∈Subgroup.upperCentralSeries X d:=by rw[hd];exact mem_top _
 clear hd
 induction d generalizing x with
 |zero=>exact hx
 |succ d ih=>
  have hc:=Subgroup.mem_upperCentralSeries_succ_iff.mp hx y
  rw[commutatorElement_def,mul_assoc x y, ←hi, ←mul_assoc,mul_inv_cancel_right] at hc
  have hs:x*x=1:=by
   apply ih _ _ _ hc
   ·rw[←sq, ←pow_mul,Nat.mul_comm,pow_mul,hp,one_pow]
   ·rw[mul_assoc,hi, ←mul_assoc,hi,mul_assoc,mul_inv_rev]
  obtain⟨a,rfl⟩:=ho
  rwa[pow_succ,pow_mul,sq,hs,one_pow,one_mul] at hp
theorem Qd5 (u:QS K N):u^Aa (Abelianization K)=1:=by
 apply A7
 intro k
 rw[CP, ←JA u k, ←AE,
   BD,AB]
 rfl
theorem Qhz [Finite K] (u:QS K N): ∃(b:K→*QS K N) (k:K),b k=u:=by
 obtain⟨ι,_,n,_,⟨e⟩⟩:=Ex (Abelianization K)
 let f:=e.toMonoidHom.comp GY
 let g:=(Kv u).comp e.symm.toMonoidHom
 let t (x y:K):(i:ι)→Multiplicative (ZMod (n i)):=
  fun i=>Cs ((f x i).toAdd* (f y i).toAdd)
 let h (x:K):QS K N:=
  {toFun:=fun y=>g (t x y)
   map_one':=by
    have ht:t x 1=1:=by funext i;simp[t]
    rw[ht,AB]
   map_mul':=by
    intro y z
    have ht:t x (y*z)=t x y*t x z:=by funext i;simp[t,mul_add]
    rw[ht,Ag]}
 let b:K→*QS K N:=
  {toFun:=h
   map_one':=by
    apply A7
    intro y
    have ht:t 1 y=1:=by funext i;simp[t]
    change g (t 1 y)=1
    rw[ht,AB]
   map_mul':=by
    intro x z
    apply A7
    intro y
    have ht:t (x*z) y=t x y*t z y:=by funext i;simp[t,add_mul]
    change g (t (x*z) y)=g (t x y) *g (t z y)
    rw[ht,Ag]}
 have hf:Av f:=e.surjective.comp
  (show Av (GY:K→*Abelianization K) from
   BX)
 obtain⟨k,hk⟩:=hf (fun i=>Cs 1)
 refine⟨b,k,A7 fun y=>?_⟩
 have ht:t k y=f y:=by funext i;simp[t,hk]
 change g (t k y)=u y
 rw[ht]
 simp[g,f]
def Qa9 (K N:Type) [Group K] [Group N]:MulAut (QP K N) where
 toFun z:=⟨z.left⁻¹,z.right⟩
 invFun z:=⟨z.left⁻¹,z.right⟩
 left_inv z:=by simp
 right_inv z:=by simp
 map_mul' a b:=by
  apply A5
  ·change (a.left*Qbr K N a.right b.left)⁻¹=
    a.left⁻¹*Qbr K N a.right b.left⁻¹
   rw[AG,Ct,BU]
  ·rfl
open SemidirectProduct
theorem QdC {m:ℕ} (ho:Odd m) (h:Ao (QP K X))
  (s:MulAut X) (z:X) (hz:z^m=1) (hi:s z=z⁻¹):z∈Ae X:=by
 have hc:Ac z*s=s* (Ac z)⁻¹:=by
  apply Ay
  intro y
  rw[←AG,Aq,Aq,As,As,
   Ag,Ag,AG,hi,CT]
  simp[hi]
 have he:(GZ (Ac z):QP K X)=1:=by
  apply Qg2 ho h _ (GZ s)
  ·rw[←AE, ←AE,hz,AB,AB]
  ·rw[←AG, ←Ag, ←Ag,hc]
 have ht:Ac z=1:=Aj D7 he
 rw[Ah]
 intro y
 have hh:=Aw ht y
 rw[As,AY,An] at hh
 exact hh.symm
theorem QeD (ho:Odd (Aa (Abelianization K)))
  (h:Ao (QP K X)) (s:MulAut X) (t:QS K X)
  (hi: ∀k,s (t k)=(t k:X)⁻¹):t=1:=by
 have ha:Qbr K X s t=t⁻¹:=A7 fun k=>Ad (hi k)
 have he:(Hn t:QP K X)=1:=by
  apply Qg2 ho h _ (GZ s)
  ·rw[←AE,Qd5,AB]
  ·rw[←AG]
   apply A5
   ·simp[ha]
   ·simp
 exact Aj DA he
theorem Qjk [Finite K] (ho:Odd (Aa (Abelianization K)))
  (h:Ao (QP K (QP K N))):Nonempty (QP K N≃*MulAut N):=by
 have hz (u:QS K N):(Hn u:QP K N)∈Ae (QP K N):=by
  apply QdC ho h (Qa9 K N)
  ·rw[←AE,Qd5,AB]
  ·rw[←AG]
   rfl
 have hu (u:QS K N):u=1:=by
  obtain⟨b,k,hk⟩:=Qhz u
  let t:QS K (QP K N):=(Hn.comp b).codRestrict _ (fun a=>hz (b a))
  have ht:t=1:=by
   apply QeD ho h (Qa9 K N)
   intro a
   change Qa9 K N (Hn (b a))=(Hn (b a))⁻¹
   rw[←AG]
   rfl
  rw[←hk]
  exact Aj (fun z:Ae (QP K N)=>z.val.left) (Aw ht k)
 refine⟨A9 J2 ⟨?_,Gr⟩⟩
 intro a b h
 exact A5 ((hu a.left).trans (hu b.left).symm) h
theorem QgC (n:ℕ) (h:Qin K (PG.NilReduction.Qf X n)):Qin K X:=by
 induction n with
 |zero=>exact h
 |succ _ ih=>exact ih (Qhy h)
def QhB (X:Type) [Group X] (d:ℕ):=Nonempty (PG.NilReduction.Qf X (d+1)≃*X)
theorem QfV {d:ℕ} (hc:QhB X d) (e:MulAut X≃*Y):
  QhB Y d∧Nonempty (PG.NilReduction.Qf Y d≃*X):=by
 obtain⟨r⟩:=hc
 obtain⟨s⟩:=QgD e d
 exact⟨⟨(Cn (s.symm.trans r)).trans e⟩,⟨s.symm.trans r⟩⟩
theorem QbT [Finite K] {d:ℕ} (hk:Qk K)
  (hn:Ao N) (hc:QhB (K×N) d) (e:MulAut (K×N)≃*K×X):
  QhB (K×X) d∧Ao X:=by
 obtain⟨hl,⟨r⟩⟩:=QfV hc e
 obtain⟨f,i,hf⟩:=QgC d (Qfo hn r)
 exact⟨hl,(Qi2 hk f i hf).2.2⟩
theorem QcB [Finite K] [Finite N] {d:ℕ} (hk:Qk K)
  (hn:Ao N) (ho:Odd (Aa (Abelianization K)))
  (hc:QhB (K×N) d):Nonempty (MulAut (K×N)≃*K×MulAut N):=by
 obtain⟨a⟩:=Qfp hk hn
 obtain⟨hl,h₁⟩:=QbT hk hn hc a
 obtain⟨b⟩:=Qfp hk h₁
 have h₂:=(QbT hk h₁ hl b).2
 obtain⟨e⟩:=Qjk ho h₂
 exact⟨a.trans (BN (BL K) e)⟩
theorem QjJ [Finite K] [Finite N] {d:ℕ} (hk:Qk K)
  (hn:Group.IsNilpotent N) (ho:Odd (Nat.card (Abelianization K)))
  (hc:QhB (K×N) d) (i:ℕ):Nonempty (PG.NilReduction.Qf (K×N) i≃*K×PG.NilReduction.Qf N i):=by
 induction i generalizing N with
 |zero=>exact⟨MulEquiv.refl _⟩
 |succ i ih=>
  obtain⟨e⟩:=QcB hk hn ho hc
  obtain⟨hl,h₁⟩:=QbT hk hn hc e
  obtain⟨r⟩:=ih h₁ hl
  obtain⟨s⟩:=QgD e i
  obtain⟨t⟩:=QgD (MulEquiv.refl (MulAut N)) i
  exact⟨(s.trans r).trans (MulEquiv.prodCongr (MulEquiv.refl K) t.symm)⟩
theorem Qan [Finite X] (n:ℕ):Finite (PG.NilReduction.Qf X n):=by
 induction n with
 |zero=>exact‹Finite X›
 |succ n ih=>
  change Finite (MulAut (PG.NilReduction.Qf X n))
  infer_instance
theorem QjI [Finite K] [Finite N] (hk:Qk K) (hn:Group.IsNilpotent N)
  (ho:Odd (Nat.card (Abelianization K))) (e:G≃*K×N) (hc:Qi G):
  Qi N:=by
 obtain⟨_,hem,d,hd,⟨r⟩⟩:=hc
 cases d with
 |zero=>omega
 |succ d=>
  obtain⟨s⟩:=PG.NilReduction.QcN e (d+1)
  have hl:QhB (K×N) d:=⟨s.symm.trans (r.trans e)⟩
  obtain⟨a⟩:=QcB hk hn ho hl
  obtain⟨b⟩:=QjJ hk hn ho hl (d+1)
  have:Finite (PG.NilReduction.Qf N (d+1)):=Qan _
  refine⟨inferInstance,⟨fun t=>hem.false ?_⟩,d+1,hd,Qil hk hn (b.symm.trans hl.some)⟩
  exact((MulAut.congr e).trans a).trans ((MulEquiv.prodCongr (MulEquiv.refl K) t).trans e.symm)
end Direct
namespace Direct.PrimeReduction
local instance levelGroupPR (G:Type) [Group G] (n:ℕ):Group (PG.NilReduction.Qf G n):=Direct.levelGroup G n
variable {G H:Type} [Group G] [Group H]
theorem QhA (G:Type) [Group G] (i:ℕ):
  Nonempty (PG.NilReduction.Qf G (i+1)≃*PG.NilReduction.Qf (MulAut G) i):=by
 exact QgD (BL (MulAut G)) i
theorem Qda (hc:Qi G) (i:ℕ):Qi (PG.NilReduction.Qf G i):=by
 induction i with
 |zero=>exact hc
 |succ i ih=>exact PG.NilReduction.Qe9 ih
theorem QgG (G:Type) [Group G] (n:ℕ)
  (h:Group.IsNilpotent (PG.NilReduction.Qf G n)):Group.IsNilpotent G:=by
 induction n with
 |zero=>exact h
 |succ n ih=>exact ih (PG.NilReduction.QhT (G:=PG.NilReduction.Qf G n) h)
theorem QdI (hc:Qi G) (h:Group.IsNilpotent G) (i:ℕ):
  Group.IsNilpotent (PG.NilReduction.Qf G i):=by
 induction i with
 |zero=>exact h
 |succ i ih=>
  obtain⟨_,_,n,hn,⟨e⟩⟩:=Qda hc i
  obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  obtain⟨s⟩:=QhA (PG.NilReduction.Qf G i) m
  exact QgG (MulAut (PG.NilReduction.Qf G i)) m
   ((Group.isNilpotent_congr (e.symm.trans s)).mp ih)
section Product
variable {ι:Type} [Fintype ι] {X:ι→Type} [∀i,Group (X i)]
end Product
section Separation
open Subgroup
variable {p q:ℕ} [hp:Fact p.Prime] [Finite G]
variable [Ao (MulAut G)] [hq:Fact q.Prime]
end Separation
theorem Qc9 [Finite G] [Group.IsNilpotent (MulAut G)] (hg:IsPGroup 2 G):
  IsPGroup 2 (MulAut G):=by
 by_cases h:IsCyclic G
 ·obtain⟨a,ha⟩:=hg.exists_card_eq
  rw[IsPGroup.iff_card,IsCyclic.card_mulAut,ha]
  cases a with
  |zero=>exact⟨0,by simp⟩
  |succ a=>exact⟨a,by simp[Nat.totient_prime_pow_succ Nat.prime_two]⟩
 exact PG.NilReduction.Qaz hg h
theorem QfZ {p:ℕ} [Fact p.Prime] [Finite H] (f:G→*H)
  (hf:Ap f) (hg:IsPGroup p G) (h:IsCyclic (NilReduction.Syl H p)):
  IsCyclic G:=by
 have hr:IsPGroup p f.range:=hg.of_surjective _ f.rangeRestrict_surjective
 obtain⟨P,hP⟩:=hr.exists_le_sylow
 let e:=P.equiv (Cj:Sylow p H)
 have:IsCyclic P:=E1 e.toMonoidHom e.injective
 have:IsCyclic f.range:=E1 (Fo hP)
  (Gu hP)
 exact E1 f.rangeRestrict (fun _ _ h=>hf (Aj Az h))
theorem QgH {ι:Type} {X:ι→Type} [∀i,Group (X i)] {p:ℕ}
  (hp:p.Prime) (x: ∀i,X i) {a:ℕ} (hx:orderOf x=p^(a+1)):
  ∃i,orderOf (x i)=p^(a+1):=by
 by_contra! h
 have ht:x^p^a=1:=by
  funext i
  rw[Gf,Fp, ←AS]
  have hd:orderOf (x i)∣p^(a+1):=by
   rw[←hx]
   exact Fi (DF X i) x
  obtain⟨b,hb,hb'⟩:=(IX hp).mp hd
  have hne:b≠a+1:=fun e=>h i (hb'.trans (Aj (p^ ·) e))
  rw[hb']
  exact GA p (by omega)
 have hl:=orderOf_le_of_pow_eq_one (EP hp.pos a) ht
 rw[hx] at hl
 exact(pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self a)).not_ge hl
def QT (G:Type) [Group G] (b:ℕ):Prop:=
 ∀p:NilReduction.Pr G,p.val≠2→IsCyclic (NilReduction.Syl G p)→Aa (NilReduction.Syl G p)≤b
lemma Qio [Finite G] (p:NilReduction.Pr G):1<Aa (NilReduction.Syl G p):=by
 have hp:=AF p.property
 have:Fact p.val.Prime:=⟨hp⟩
 exact hp.one_lt.trans_le (GK AO
  ((Cj:Sylow p G).dvd_card_of_dvd_card (Dv p.property)))
theorem QeV [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
  {b:ℕ} (h:QT G (b+1)) (e:MulAut G≃*H):QT H b:=by
 classical
 intro p hp2 hcy
 have hp:=Nat.prime_of_mem_primeFactors p.property
 have:Fact p.val.Prime:=⟨hp⟩
 obtain⟨z,hz⟩:=IsCyclic.exists_ofOrder_eq_natCard (α:=NilReduction.Syl H p)
 obtain⟨a,ha⟩:=(default:Sylow p H).isPGroup'.exists_card_eq
 have hbig:=Qio p
 cases a with
 |zero=>simp[ha] at hbig
 |succ a=>
  obtain⟨r⟩:=NilReduction.QbR G
  let s:=r.trans e
  let x:=s.symm (z:H)
  have hx:orderOf x=p.val^(a+1):=
   (orderOf_injective s.symm.toMonoidHom s.symm.injective (z:H)).trans
    ((orderOf_injective (NilReduction.Syl H p).subtype Subtype.coe_injective z).trans (hz.trans ha))
  obtain⟨q,hq⟩:=QgH hp x hx
  have hqp:=Nat.prime_of_mem_primeFactors q.property
  have:Fact q.val.Prime:=⟨hqp⟩
  have hpg:=(default:Sylow q G).isPGroup'
  have hprod:Group.IsNilpotent (∀i:NilReduction.Pr G,MulAut (NilReduction.Syl G i)):=
   Group.nilpotent_of_mulEquiv s.symm
  have:Group.IsNilpotent (MulAut (NilReduction.Syl G q)):=
   Group.nilpotent_of_surjective (Pi.evalMonoidHom (fun i:NilReduction.Pr G=>MulAut (NilReduction.Syl G i)) q)
    (fun a=>⟨Pi.mulSingle q a,by simp⟩)
  have same (hA:IsPGroup q.val (MulAut (NilReduction.Syl G q))):p.val=q.val:=by
   obtain⟨k,hk⟩:=hA.exists_orderOf_eq_pow (x q)
   apply(Nat.prime_dvd_prime_iff_eq hp hqp).mp
   apply hp.dvd_of_dvd_pow (n:=k)
   rw[←hk,hq]
   exact dvd_pow_self _ (by omega)
  have hq2:q.val≠2:=by
   intro hh
   have h₂:IsPGroup 2 (NilReduction.Syl G q):=by rw[←hh];exact hpg
   have hA:IsPGroup q.val (MulAut (NilReduction.Syl G q)):=by
    have ha:=Qc9 h₂
    exact Eq.mpr (congrArg (fun n=>IsPGroup n (MulAut (NilReduction.Syl G q))) hh) ha
   exact hp2 ((same hA).trans hh)
  have hqc:IsCyclic (NilReduction.Syl G q):=by
   by_contra hn
   have hA:=PG.NilReduction.Qaz hpg hn
   have heq:=same hA
   apply PG.NilReduction.Qbw hpg hq2 hn
   let f:=s.toMonoidHom.comp (MonoidHom.mulSingle (f:=fun i:NilReduction.Pr G=>MulAut (NilReduction.Syl G i)) q)
   exact QfZ f (s.injective.comp
    (Pi.mulSingle_injective (M:=fun i:NilReduction.Pr G=>MulAut (NilReduction.Syl G i)) q))
    (show IsPGroup p.val (MulAut (NilReduction.Syl G q)) by rw[heq];exact hA) hcy
  have hc:Nat.card (NilReduction.Syl H p)≤Nat.card (MulAut (NilReduction.Syl G q)):=by
   rw[ha,←hq]
   exact orderOf_le_card
  rw[IsCyclic.card_mulAut] at hc
  have lt:=hc.trans_lt (Nat.totient_lt _ (Qio q))
  have le:=h q hq2 hqc
  omega
theorem QgI (hc:Qi G) (hn:Group.IsNilpotent G):QT G 0:=by
 have:Finite G:=hc.1
 have reduceBound (b:ℕ) (h:QT G (b+1)):QT G b:=by
  have aux (i:ℕ):QT (PG.NilReduction.Qf G i) (b+1):=by
   induction i with
   |zero=>exact h
   |succ i ih=>
    have:Finite (PG.NilReduction.Qf G i):=(Qda hc i).1
    have:Group.IsNilpotent (PG.NilReduction.Qf G i):=QdI hc hn i
    have:Group.IsNilpotent (MulAut (PG.NilReduction.Qf G i)):=QdI hc hn (i+1)
    have hs:=QeV ih (MulEquiv.refl (MulAut (PG.NilReduction.Qf G i)))
    exact fun p hp hp'=>(hs p hp hp').trans (Nat.le_succ _)
  obtain⟨d,hd,⟨e⟩⟩:=hc.2.2
  cases d with
  |zero=>omega
  |succ d=>
   have:Finite (PG.NilReduction.Qf G d):=(Qda hc d).1
   have:Group.IsNilpotent (PG.NilReduction.Qf G d):=QdI hc hn d
   exact QeV (aux d) e
 have go (b:ℕ) (h:QT G b):QT G 0:=by
  induction b with
  |zero=>exact h
  |succ b ih=>exact ih (reduceBound b h)
 apply go (Nat.card G)
 intro p _ _
 exact Nat.le_of_dvd Nat.card_pos (NilReduction.Syl G p).card_subgroup_dvd_card
section Coordinates
variable {ι:Type} {X Y:ι→Type} [∀i,Group (X i)] [∀i,Group (Y i)]
theorem Qiq (cop : ∀ i j, i ≠ j → (Aa (X i)).Coprime (Aa (Y j)))
    (e : (∀ i, X i) ≃* (∀ i, Y i)) (i : ι) : Nonempty (X i ≃* Y i) := by
  classical
  have off {A B : ι → Type} [∀ j, Group (A j)] [∀ j, Group (B j)]
      (co : ∀ j k, j ≠ k → (Aa (A j)).Coprime (Aa (B k)))
      (f : (∀ j, A j) ≃* (∀ j, B j)) (x : A i) :
      f (BT i x) = BT i (f (BT i x) i) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    rw [Em hj]
    let g := (DF B j).comp
      (f.toMonoidHom.comp (Gp (f := A) i))
    exact CL.mp (B3 (co i j (Kb hj))
      ((Fi g x).trans (B9 x)) (B9 _))
  refine ⟨{ toFun := fun x => e (BT i x) i
            invFun := fun y => e.symm (BT i y) i
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro x
    dsimp only
    rw [← off cop e x]
    simp
  · intro y
    dsimp only
    rw [← off (fun j k h => (cop k j h.symm).symm) e.symm y]
    simp
  · intro x y
    simp [Hh]
end Coordinates
theorem QjV [Finite G] [Finite H] {p q:ℕ} [hp:Fact p.Prime] [hq:Fact q.Prime]
  (h:p≠q) (a:IsPGroup p G) (b:IsPGroup q H):
  I5 (Aa G) (Aa H):=by
 obtain⟨_,ha⟩:=a.exists_card_eq
 obtain⟨_,hb⟩:=b.exists_card_eq
 rw[ha,hb]
 exact HN _ _ hp.out hq.out h
theorem Qip [Finite G] (hc:Qi G) (hn:Group.IsNilpotent G) (n:ℕ):
  Nonempty ((∀p:NilReduction.Pr G,PG.NilReduction.Qf (NilReduction.Syl G p) n)≃*PG.NilReduction.Qf G n)∧
  ∀p:NilReduction.Pr G,IsPGroup p (PG.NilReduction.Qf (NilReduction.Syl G p) n)∧
   (p.val≠2→ ¬IsCyclic (PG.NilReduction.Qf (NilReduction.Syl G p) n)):=by
 classical
 induction n with
 |zero=>
  refine⟨NilReduction.QfO G,fun p=>⟨(default:Sylow p G).isPGroup',fun hp h=>?_⟩⟩
  exact(Nat.not_lt_of_le (QgI hc hn p hp h)) (Nat.zero_lt_of_lt (Qio p))
 |succ n ih=>
  obtain⟨⟨r⟩,h⟩:=ih
  let A (p:NilReduction.Pr G):=PG.NilReduction.Qf (NilReduction.Syl G p) n
  let: ∀i,Group (A i):=fun i=>levelGroup (NilReduction.Syl G i) n
  have fin: ∀i,Finite (A i):=fun i=>Qan _
  have cop:Pairwise fun i j:NilReduction.Pr G=>(Nat.card (A i)).Coprime (Nat.card (A j)):=by
   intro i j hij
   have:Fact i.val.Prime:=⟨Nat.prime_of_mem_primeFactors i.property⟩
   have:Fact j.val.Prime:=⟨Nat.prime_of_mem_primeFactors j.property⟩
   exact QjV (fun e=>hij (Subtype.ext e)) (h i).1 (h j).1
  obtain⟨a⟩:=NilReduction.QjF (X:=A) cop
  let s:=a.trans (MulAut.congr r)
  refine⟨⟨s⟩,?_⟩
  have:Group.IsNilpotent (MulAut (PG.NilReduction.Qf G n)):=QdI hc hn (n+1)
  have:Group.IsNilpotent (∀i,MulAut (A i)):=Group.nilpotent_of_mulEquiv s.symm
  intro p
  have:Fact p.val.Prime:=⟨Nat.prime_of_mem_primeFactors p.property⟩
  have:Group.IsNilpotent (MulAut (A p)):=
   Group.nilpotent_of_surjective (Pi.evalMonoidHom (fun i=>MulAut (A i)) p)
    (fun x=>⟨Pi.mulSingle p x,by simp⟩)
  change IsPGroup p.val (MulAut (A p))∧(p.val≠2→ ¬IsCyclic (MulAut (A p)))
  have hp:IsPGroup p.val (A p):=(h p).1
  refine⟨?_,fun h2=>PG.NilReduction.Qbw hp h2 ((h p).2 h2)⟩
  by_cases h2:p.val=2
  ·exact Eq.mpr (congrArg (fun m=>IsPGroup m (MulAut (A p))) h2)
    (Qc9 (Eq.mp (congrArg (fun m=>IsPGroup m (A p)) h2) hp))
  exact PG.NilReduction.Qaz hp ((h p).2 h2)
theorem QiU (hn:Ao G) (hc:Qi G):
  ∃(p:ℕ) (H:Type) (_:Group H),p.Prime∧Qi H∧IsPGroup p H:=by
 classical
 have:Finite G:=hc.1
 obtain⟨n,hn',⟨r⟩⟩:=hc.2.2
 obtain⟨⟨s⟩,h⟩:=Qip hc hn n
 obtain⟨e⟩:=NilReduction.QfO G
 have vary: ∃p:NilReduction.Pr G,IsEmpty (MulAut (NilReduction.Syl G p)≃* (NilReduction.Syl G p)):=by
  by_contra! hv
  obtain⟨a⟩:=NilReduction.QbR G
  exact hc.2.1.false ((a.symm.trans (Ej fun p=>(hv p).some)).trans e)
 obtain⟨p,hp⟩:=vary
 refine⟨p,NilReduction.Syl G p,inferInstance,AF p.property,
  ⟨inferInstance,hp,n,hn',?_⟩,(Cj:Sylow p G).isPGroup'⟩
 apply Qiq (X:=fun i:NilReduction.Pr G=>PG.NilReduction.Qf (NilReduction.Syl G i) n)
  (Y:=fun i:NilReduction.Pr G=> ↥(NilReduction.Syl G i)) _ ((s.trans r).trans e.symm) p
 intro i j hij
 have:Fact i.val.Prime:=⟨AF i.property⟩
 have:Fact j.val.Prime:=⟨AF j.property⟩
 have:Finite (PG.NilReduction.Qf (NilReduction.Syl G i) n):=Qan _
 exact QjV (fun eq=>hij (Ad eq)) (h i).1 (Cj:Sylow j G).isPGroup'
theorem QiT (ho:Odd (Aa G)) (hn:Ao G) (hc:Qi G):
  ∃(p:ℕ) (H:Type) (_:Group H),p.Prime∧p≠2∧Qi H∧IsPGroup p H:=by
 classical
 have:Finite G:=hc.1
 obtain⟨n,hn',⟨r⟩⟩:=hc.2.2
 obtain⟨⟨s⟩,h⟩:=Qip hc hn n
 obtain⟨e⟩:=NilReduction.QfO G
 have vary: ∃p:NilReduction.Pr G,IsEmpty (MulAut (NilReduction.Syl G p)≃* (NilReduction.Syl G p)):=by
  by_contra! hv
  obtain⟨a⟩:=NilReduction.QbR G
  exact hc.2.1.false ((a.symm.trans (Ej fun p=>(hv p).some)).trans e)
 obtain⟨p,hp⟩:=vary
 refine⟨p,NilReduction.Syl G p,inferInstance,AF p.property,
  fun he=>Gg.mpr ho (Jg.mpr
   (he▸(Nat.mem_primeFactors.mp p.property).2.1:2∣Aa G)),
  ⟨inferInstance,hp,n,hn',?_⟩,(Cj:Sylow p G).isPGroup'⟩
 apply Qiq (X:=fun i:NilReduction.Pr G=>PG.NilReduction.Qf (NilReduction.Syl G i) n)
  (Y:=fun i:NilReduction.Pr G=> ↥(NilReduction.Syl G i)) _ ((s.trans r).trans e.symm) p
 intro i j hij
 have:Fact i.val.Prime:=⟨AF i.property⟩
 have:Fact j.val.Prime:=⟨AF j.property⟩
 have:Finite (PG.NilReduction.Qf (NilReduction.Syl G i) n):=Qan _
 exact QjV (fun eq=>hij (Ad eq)) (h i).1 (Cj:Sylow j G).isPGroup'
end Direct.PrimeReduction
theorem Qir (G K N:Type) [Group G] [Group K] [Group N] (hG:Qi G) (hd:QaM G K N)
  (hodd:Odd (Aa (Abelianization K))):
  ∃(p:ℕ) (H:Type) (_:Group H),p.Prime∧Qi H∧IsPGroup p H:=by
 obtain⟨⟨e⟩,hk,hn⟩:=hd
 have:Finite G:=hG.1
 have:Finite (K×N):=HB G e.toEquiv
 have:Finite K:=BH (fun k:K=>(k,(1:N))) (by simp[Ap])
 have:Finite N:=BH (fun n:N=>((1:K),n)) (by simp[Ap])
 have hc:=Direct.QjI hk hn hodd e hG
 exact Direct.PrimeReduction.QiU hn hc
namespace Direct
open Subgroup SemidirectProduct PrimeReduction
local instance centerComm' (N:Type) [Group N]:CommGroup (Ae N):=centerComm N
local instance finiteNext' {K N:Type} [Group K] [Group N] [Finite K] [Finite N]:Finite (QP K N):=
 finiteNext
local instance levelGroup' (G:Type) [Group G] (n:ℕ):Group (PG.NilReduction.Qf G n):=levelGroup G n
variable {K G N X Y P T:Type} [Group K] [Group G] [Group N] [Group X] [Group Y] [Group P] [Group T]
def QX (X:Type) [Group X]:= ∀x:X,x^2=1
theorem Qas (X:Type) [Group X] [Finite X]:
  ∃E:Subgroup X,QX E∧ ∀B:Subgroup X,QX B→Aa B≤Aa E:=by
 classical
 let _:=Dk (Subgroup X)
 let s:=HM.filter (fun H:Subgroup X=>QX H)
 have hs:s.Nonempty:=⟨⊥,Da.mpr ⟨Fg _,fun _=>Cm _ _⟩⟩
 obtain⟨E,hE,hm⟩:=s.exists_max_image (fun H=>Aa H) hs
 exact⟨E,(Da.mp hE).2,fun B hB=>hm B (Da.mpr ⟨Fg _,hB⟩)⟩
noncomputable def QG (X:Type) [Group X] [Finite X]:=
 Aa (Qas X).choose
theorem QiR [Finite X] [Finite Y] (f:X→*Y) (hi:Ap f) (hb:QX X):
  Aa X≤QG Y:=by
 have h:QX f.range:=by
  rintro⟨_,x,rfl⟩
  apply Ad
  change f x^2=1
  rw[←AE,hb,AB]
 exact(Ar _ (show Ap f.rangeRestrict from
  fun _ _ e=>hi (Aj Az e))).trans ((Qas Y).choose_spec.2 _ h)
theorem QgF [Finite X] [Finite Y] (f:X→*Y) (hi:Ap f):
  QG X≤QG Y:=
 QiR (f.comp (Qas X).choose.subtype) (hi.comp H4) (Qas X).choose_spec.1
theorem QiS [Finite X] [Finite Y] (e:X≃*Y):QG X=QG Y:=
 A1 (QgF e.toMonoidHom e.injective) (QgF e.symm.toMonoidHom e.symm.injective)
theorem Qcb (hx:QX X) (hy:QX Y):QX (X×Y):=
 fun x=>Bq (hx x.1) (hy x.2)
theorem Qg4 [Finite X] [Finite Y] (f:X→*Y) (hi:Ap f)
  (hb:QX X) (he:QG Y≤Aa X) (z:Y) (hz:z^2=1)
  (hc: ∀x,Commute (f x) z):z∈f.range:=by
 let g:=f.noncommCoprod (At z).subtype (by
  intro x w
  obtain⟨w,n,rfl⟩:=w
  exact(hc x).zpow_right n)
 have hz':QX (At z):=by
  intro w
  apply Ad
  exact AS.mp
   ((CH w.property).trans (A4 hz))
 have hle:f.range≤g.range:=by
  rintro _ ⟨x,rfl⟩
  exact⟨(x,1),AD _⟩
 have hge:Aa g.range≤Aa f.range:=by
  have h:QX g.range:=by
   rintro⟨_,x,rfl⟩
   apply Ad
   change g x^2=1
   rw[←AE,Qcb hb hz' x,AB]
  exact((Qas Y).choose_spec.2 _ h).trans (he.trans
   (Ar _ (show Ap f.rangeRestrict from
    fun _ _ e=>hi (Aj Az e))))
 rw[AH hle hge]
 exact⟨(1,⟨z,AU z⟩),by simp[g]⟩
abbrev QiW:=Multiplicative (ZMod 2)
theorem QdH:Aa QiW=2:=by
 change Aa (ZMod 2)=_
 exact Bj _
theorem QfX [Finite K] (he:Even (Aa (Abelianization K))):
  ∃χ:K→*QiW,Av χ:=by
 let s:Abelianization K→*Abelianization K:=powMonoidHom 2
 have hs:s.range≠ ⊤ :=by
  intro h
  have hi:=Ce.mpr (Dy.mp h)
  obtain⟨x,hx⟩:=AV 2 he.two_dvd
  obtain⟨h₁,h₂⟩:=Bb.mp hx
  exact h₂ (hi (h₁.trans (AB s).symm))
 have:Nontrivial (Abelianization K⧸s.range):=AI.mp
  (fun h=>hs (AQ s.range h))
 have hp:IsPGroup 2 (Abelianization K⧸s.range):=by
  intro y
  obtain⟨x,rfl⟩:=Al s.range y
  refine⟨1,?_⟩
  rw[BO, ←AE]
  exact(Ai _).mpr ⟨x,rfl⟩
 obtain⟨f,hf⟩:=PG.NilReduction.QU hp QdH
 exact⟨(f.comp (Af s.range)).comp GY,
  (hf.comp (Al s.range)).comp BX⟩
theorem Qim (χ : K →* QiW) (z : X) (hz : z ^ 2 = 1) :
    ∃ f : K →* X, ∀ k, f k = if χ k = 1 then 1 else z := by
  refine ⟨{ toFun := fun k => if χ k = 1 then 1 else z
            map_one' := by simp
            map_mul' := ?_ }, fun k => rfl⟩
  intro x y
  rw [Ag]
  by_cases hx : χ x = 1
  · simp [hx]
  by_cases hy : χ y = 1
  · simp [hy]
  have hxy := ((Ds (1 : QiW)).mp QdH).unique hx hy
  have h2 : χ x * χ y = 1 := by
    rw [← hxy, ← pow_two]
    simpa only [QdH] using (show χ x ^ Aa QiW = 1 from BD)
  simp [h2,hx,hy,← pow_two,hz]
def QiV (X:Type) [Group X] (a:MulAut X):Prop:=
 a^2=1∧(∀z∈Ae X,z^2=1→a z=z)∧
  (∀x,Commute (Ac x) a)
theorem QcC (x:X) (m:QS K X):Qbr K X (Ac x) m=m:=by
 ext k
 change x* (m k:X) *x⁻¹=(m k:X)
 exact An.mpr (Ah.mp (m k).property x)
theorem Qjm (E : Subgroup X) (hb : QX E) (χ : K →* QiW)
    (hχ : Av χ) :
    let f := (Ac : X →* MulAut X).comp E.subtype
    ∃ b : f.ker →* QS K X, Ap b := by
  intro f
  have hc (x : f.ker) : (x.val : X) ∈ Ae X := by
    have h : Ac (x.val : X) = 1 := x.property
    exact Ah.mpr fun y =>
      (An.mp (show (x.val : X) * y * (x.val : X)⁻¹ = y from
        Aw h y)).symm
  let z (x : f.ker) : Ae X := ⟨x.val,hc x⟩
  have hz (x : f.ker) : z x ^ 2 = 1 := Ad (Aj E.subtype (hb x.val))
  choose b h using fun x => Qim χ (z x) (hz x)
  refine ⟨{ toFun := b
            map_one' := ?_
            map_mul' := ?_ }, ?_⟩
  · apply A7
    intro k
    rw [h]
    split <;> rfl
  · intro x y
    apply A7
    intro k
    rw [B8,h,h,h]
    split
    · rw [AK]
    · rfl
  · intro x y e
    obtain ⟨t,ht⟩ := D3 (1 : QiW)
    obtain ⟨k,rfl⟩ := hχ t
    have he : b x k = b y k := Aw e k
    rw [h,h,ID ht,ID ht] at he
    exact Ad (Ad (Aj (Ae X).subtype he))
theorem QfW [Finite K] [Finite X] (he:Even (Aa (Abelianization K))):
  QG X≤QG (QP K X)∧
  (QG (QP K X)≤QG X→ ∀a:MulAut X,QiV X a→ ∃x,Ac x=a):=by
 let E:=(Qas X).choose
 have hb:QX E:=(Qas X).choose_spec.1
 let f:=(Ac:X→*MulAut X).comp E.subtype
 obtain⟨χ,hχ⟩:=QfX he
 obtain⟨b,hi⟩:=Qjm E hb χ hχ
 have hr:QX f.range:=by
  rintro⟨_,x,rfl⟩
  apply Ad
  change f x^2=1
  rw[←AE,hb,AB]
 have hk:QX f.ker:=fun x=>Ad (hb x.val)
 have ht (u:f.range) (m:QS K X):Qbr K X u.val m=m:=by
  obtain⟨_,x,rfl⟩:=u
  exact QcC _ _
 let j:f.range×f.ker→*QP K X:=
  {toFun:=fun x=>⟨b x.2,x.1.val⟩
   map_one':=A5 (AB b) rfl
   map_mul':=by
    intro x y
    apply A5
    ·change b (x.2*y.2)=b x.2*Qbr K X x.1.val (b y.2)
     rw[Ag,ht]
    ·rfl}
 have hj:Ap j:=fun _ _ e=>
  Bq (Ad (Aj D7 e)) (hi (Aj DA e))
 have hc:Aa (f.range×f.ker)=QG X:=by
  rw[Bh, ←CB,B0]
  rfl
 refine⟨hc▸QiR j hj (Qcb hr hk),?_⟩
 intro h a ha
 have ha':(GZ a:QP K X)^2=1:=by rw[←AE,ha.1,AB]
 have comm (w:f.range×f.ker):Commute (j w) (GZ a):=by
  show j w*GZ a=GZ a*j w
  apply A5
  ·change b w.2*Qbr K X w.1.val 1=1*Qbr K X a (b w.2)
   rw[AB,AD,AK]
   ext k
   have hh:b w.2^2=1:=by rw[←AE,hk,AB]
   have hz:(b w.2 k:X)^2=1:=by
    have e:=Aw hh k
    rw[CP] at e
    exact Aj Az e
   exact(ha.2.1 _ (b w.2 k).property hz).symm
  ·obtain⟨x,hx⟩:=w.1.property
   change w.1.val*a=a*w.1.val
   rw[←hx]
   exact ha.2.2 _
 obtain⟨w,hw⟩:=Qg4 j hj (Qcb hr hk) (h.trans_eq hc.symm) _ ha' comm
 obtain⟨x,hx⟩:=w.1.property
 exact⟨x,hx.trans (Aj D7 hw)⟩
def Qi3 (X:Type) [Group X]:= ∀x y:X,x*y=y*x
theorem QeU [Finite X] (hp:IsPGroup 2 X) (M:Subgroup X)
  [M.Normal] [Nontrivial M]: ∃z∈M,z∈Ae X∧z^2=1∧z≠1:=by
 obtain⟨n,hn,hn'⟩:=(hp.to_subgroup M).nontrivial_iff_card.mp inferInstance
 have hd:2∣Aa M:=hn'.symm▸Cf _ hn.ne'
 obtain⟨x,hx,hnx⟩:=(hp.of_equiv CR).exists_fixed_point_of_prime_dvd_card_of_fixed_point
  M hd (a:=1) (fun g=>Gs g)
 have hc:(x:X)∈Ae X:=by
  change x.val∈(Ae X:Set X)
  rw[←Gn]
  exact fun g=>Aj M.subtype (hx g)
 have hne:(x:X)≠1:=fun h=>hnx (Ad h.symm)
 let m:=orderOf (x:X) /2
 have he:orderOf ((x:X)^m)=2:=Cl
  (hp.isOfFinOrder Es.ne_zero x.val).orderOf_pos.ne' (hp.dvd_orderOf hne)
 exact⟨_,M.pow_mem x.property m,(Ae X).pow_mem hc m,Bb.mp he⟩
theorem QeE (f:X→*X) (hc: ∀x,f x∈Ae X)
  (hk: ∀x∈Ae X,f x=1) (ht: ∀x,f x^2=1):
  ∃a:MulAut X,QiV X a∧ ∀x,a x=x*f x:=by
 obtain⟨a,ha,hax⟩:=PG.NilReduction.Qiz f hc (fun x=>hk _ (hc x)) ht
 refine⟨a,⟨ha,fun z hz _=>by rw[hax,hk z hz,AD],?_⟩,hax⟩
 intro x
 show Ac x*a=a*Ac x
 apply Ay
 intro y
 have hh:f (Ac x y)=f y:=by
  rw[As,Ag,Ag,AG,Ah.mp (hc y) (f x),
   Ax]
 rw[Aq,Aq,hax,hax,hh,Ag]
 rw[As x (f y),Ah.mp (hc y) x,Ax]
theorem Qd6 [Finite X] (hp:IsPGroup 2 X)
  (hr: ∀a:MulAut X,QiV X a→ ∃x,Ac x=a)
  (D M:Subgroup X) [M.Normal] (hd:D≠ ⊤) (hZ:Ae X≤D)
  (hs:M⊔D= ⊤) (z:X) (hz:z∈Ae X) (hz2:z^2=1):z∈M:=by
 by_contra hn
 have hz1:z≠1:=by rintro rfl;exact hn M.one_mem
 have ho:orderOf z=2:=Bb.mpr ⟨hz2,hz1⟩
 have hcard:=(AZ z).trans ho
 obtain⟨L,hL,hle⟩:=(Bt D).resolve_left hd
 have:Ao X:=hp.isNilpotent
 have:L.Normal:=Dj L BI hL
 have:Nontrivial (X⧸L):=AI.mp
  (fun h=>hL.1 (AQ L h))
 obtain⟨u,hu⟩:=PG.NilReduction.QU (hp.to_quotient L) hcard
 let v:=u.comp (Af L)
 let f:=(At z).subtype.comp v
 have fm (x:X):f x∈At z:=(v x).property
 have fk (x:X) (hx:x∈D):f x=1:=by
  have hx':Af L x=1:=(Ai x).mpr (hle hx)
  change (At z).subtype (u (Af L x))=1
  rw[hx',AB,AB]
 obtain⟨a,ha,hax⟩:=QeE f (fun x=>Ba.mpr hz (fm x))
  (fun x hx=>fk x (hZ hx)) (fun x=>AS.mp
   ((CH (fm x)).trans ho.dvd))
 obtain⟨b,rfl⟩:=hr a ha
 have hl:M≤f.ker:=by
  intro x hx
  have hmem:f x∈M:=by
   have h:Ac b x∈M:=Hi inferInstance x hx b
   rw[hax] at h
   simpa only[Ck] using M.mul_mem (M.inv_mem hx) h
  change f x=1
  by_contra hne
  have eq:v x=⟨z,AU _⟩:=((Ds (1:At z)).mp hcard).unique
   (fun h=>hne (Aj (At z).subtype h)) (fun h=>hz1 (Aj (At z).subtype h))
  apply hn
  have:f x=z:=Aj (At z).subtype eq
  rwa[←this]
 have htop: ⊤ ≤f.ker:=hs▸BE hl (show D≤f.ker from fun x hx=>fk x hx)
 obtain⟨x,hx⟩:=(hu.comp (Al L)) ⟨z,AU _⟩
 exact hz1 ((Aj (At z).subtype hx).symm.trans (show f x=1 from htop (By _)))
theorem Qg3 [Finite X] (hp:IsPGroup 2 (MulAut X)) (hx: ¬Qi3 X):
  ∃a:MulAut X,a∈Ae (MulAut X)∧a^2=1∧a≠1∧ ∃x,Ac x=a:=by
 let I:=(Ac:X→*MulAut X).range
 have:I.Normal:=by
  constructor
  rintro _ ⟨x,rfl⟩ a
  refine⟨a x,?_⟩
  apply Ay
  intro y
  obtain⟨w,rfl⟩:=a.surjective y
  change a x*a w* (a x)⁻¹=a (x*a.symm (a w) *x⁻¹)
  rw[a.symm_apply_apply,Ag,Ag,AG]
 have:Nontrivial I:=AI.mp fun h=>by
  apply hx
  intro x y
  have he:Ac x=1:=Aj I.subtype
   (h.elim (⟨_,x,rfl⟩:I) 1)
  exact An.mp (show x*y*x⁻¹=y from Aw he y)
 obtain⟨a,ha,hc,ht,hn⟩:=QeU hp I
 exact⟨a,hc,ht,hn,ha⟩
theorem QbK [Finite K] [Finite X] [Nontrivial X]
  (he:Even (Aa (Abelianization K))) (hp:IsPGroup 2 X):
  Nontrivial (QS K X):=by
 obtain⟨χ,hχ⟩:=QfX he
 have:Nontrivial (Ae X):=hp.center_nontrivial
 obtain⟨n,hn,he'⟩:=(hp.to_subgroup (Ae X)).nontrivial_iff_card.mp inferInstance
 obtain⟨z,hz⟩:=AV 2
  (show 2∣Aa (Ae X) by rw[he'];exact Cf _ hn.ne')
 obtain⟨hz2,hz1⟩:=Bb.mp hz
 obtain⟨b,hb⟩:=Qim χ z hz2
 obtain⟨t,ht⟩:=D3 (1:QiW)
 obtain⟨k,rfl⟩:=hχ t
 refine⟨b,1,fun e=>hz1 ?_⟩
 have hh:=hb k
 rw[ID ht,e] at hh
 exact hh.symm
theorem QjH [Finite K] [Finite X] (he:Even (Aa (Abelianization K)))
  (hp:IsPGroup 2 X) (hy:IsPGroup 2 (QP K X)) (hx: ¬Qi3 X)
  (hny: ¬Qi3 (QP K X)):
  QG (QP K X)<QG (QP K (QP K X)):=by
 by_contra! h
 have hr:=(QfW (X:=QP K X) he).2 h
 let B:=(GZ:MulAut X→*QP K X).range
 let M:=(Hn:QS K X→*QP K X).range
 let Z:=Ae (QP K X)
 have:M.Normal:=by
  dsimp only[M]
  rw[range_inl_eq_ker_rightHom]
  infer_instance
 by_cases ht:B⊔Z= ⊤
 ·have:B.Normal:=HV.mp (DE.mpr
   (ht▸(show B⊔Z≤Ec B from BE JK (center_le_normalizer _))))
  have:Nontrivial X:=AI.mp fun h=>hx (fun _ _=>h.elim _ _)
  have:Nontrivial (QS K X):=QbK he hp
  have:Nontrivial M:=by
   obtain⟨m,hm⟩:=D3 (1:QS K X)
   exact⟨⟨Hn m,m,rfl⟩,1,fun e=>hm (Aj (fun x:M=>x.val.left) e)⟩
  obtain⟨z,⟨m,hm⟩,hc,hz,hne⟩:=QeU hy M
  have hzt:Z≠ ⊤ :=fun e=>hny fun x y=>
   Ah.mp (show y∈Z by rw[e];exact By _) x
  obtain⟨b,hb⟩:=Qd6 hy hr Z B hzt Bk ht z hc hz
  exact hne (A5 (by rw[←hb];rfl) (by rw[←hm];rfl))
 ·have hs:M⊔(B⊔Z)= ⊤ :=by
   apply DE.mpr
   intro x _
   exact inl_left_mul_inr_right x▸I6
    (show Hn x.left∈M from ⟨_,rfl⟩) (show GZ x.right∈B⊔Z from
     (show B≤B⊔Z from BQ) (show GZ x.right∈B from ⟨_,rfl⟩))
  obtain⟨a,ha,ha2,ha1,x,rfl⟩:=Qg3 (hy.of_injective GZ GU) hx
  have hc:(GZ (Ac x):QP K X)∈Z:=by
   apply Ah.mpr
   intro w
   apply A5
   ·change w.left*Qbr K X w.right 1=1*Qbr K X (Ac x) w.left
    rw[AB,AD,AK,QcC]
   ·exact Ah.mp ha w.right
  obtain⟨b,hb⟩:=Qd6 hy hr (B⊔Z) M ht Bc hs _ hc
   (by rw[←AE,ha2,AB])
  exact ha1 (Aj D7 hb).symm
theorem Qd7 [Finite X] (hx:QX X):QG X=Aa X:=
 A1 (Ar _ (Qas X).choose.subtype_injective)
  (QiR (Hg X) Kc hx)
theorem Qjo {A:Type} [CommGroup A] (hb:QX A) (x:A) (hx:x≠1):
  ∃f:A→*QiW,f x≠1:=by
 let _:Module (ZMod 2) (Additive A):=B6
  (fun a=>Aj AR (hb a.toMul))
 obtain⟨f,hf⟩:=IC (ZMod 2)
  (show AR x≠0 from hx)
 exact⟨f.toAddMonoidHom.toMultiplicativeRight,hf⟩
theorem Qj1 [Finite X] (hp:IsPGroup 2 X) (ha:IsPGroup 2 (MulAut X))
  (hc:Qi3 X) (hb:QX X):Aa X≤2:=by
 by_cases h:Nontrivial X
 ·let _:CommGroup X:={‹Group X›with mul_comm:=fun x y=>hc x y}
  obtain⟨n,hn,hn'⟩:=hp.nontrivial_iff_card.mp h
  have hd:2∣Aa X:=hn'.symm▸Cf _ hn.ne'
  obtain⟨x,hx,hx1⟩:=ha.exists_fixed_point_of_prime_dvd_card_of_fixed_point
   X hd (a:=1) (fun g=>Gs g)
  obtain⟨χ,hχ⟩:=Qjo hb x (Kb hx1)
  suffices hi:Ap χ by
   exact(Ar _ hi).trans_eq QdH
  apply(BB χ).mpr
  intro z hz
  obtain⟨f,hf⟩:=Qim χ z (hb z)
  have hk (y:X):f (f y)=1:=by
   rw[hf y]
   split
   ·exact AB _
   ·rw[hf,if_pos hz]
  obtain⟨a,_,hax⟩:=PG.NilReduction.Qiz f (fun y=>Ah.mpr fun _=>hc _ _) hk (fun _=>hb _)
  have h':a x=x:=hx a
  rw[hax,hf,ID hχ,GB] at h'
  exact h'
 have:=DU.mp h
 simp
theorem Qd8 [Finite K] [Finite X] (he:Even (Aa (Abelianization K)))
  (hp:IsPGroup 2 X) (hy:IsPGroup 2 (QP K X))
  (hr:QG (QP K X)≤QG X) (hx:Qi3 X):
  QX X∧Aa X≤2:=by
 let a:MulAut X:=
  {toFun:=KL
   invFun:=KL
   left_inv:=CT
   right_inv:=CT
   map_mul':=fun x y=>(Ct x y).trans (hx _ _)}
 have hi (x:X):Ac x=1:=by
  apply Ay
  intro y
  exact An.mpr (hx x y)
 have ha:QiV X a:=by
  refine⟨by rw[sq];exact Ay CT,?_,?_⟩
  ·intro z _ hz
   exact inv_eq_iff_mul_eq_one.mpr (by rwa[←sq])
  ·intro x
   rw[hi]
   exact Jd _
 obtain⟨x,heq⟩:=(QfW he).2 hr a ha
 have hb:QX X:=by
  intro y
  rw[sq,Dg]
  exact Aw (heq.symm.trans (hi x)) y
 exact⟨hb,Qj1 hp (hy.of_injective GZ GU) hx hb⟩
theorem Qd4 [Finite X] (hx:Aa X≤2) (a:MulAut X):a=1:=by
 apply Ay
 intro x
 by_cases he:x=1
 ·rw[he,AB,AY]
 have:Nontrivial X:=⟨x,1,he⟩
 have heq:Aa X=2:=A1 hx (CM (α:=X))
 exact((Ds (1:X)).mp heq).unique (a.map_ne_one_iff.mpr he) he
theorem QfY [Finite K] [Finite X] (he:Even (Aa (Abelianization K)))
  (hp:IsPGroup 2 X) (hy:IsPGroup 2 (QP K X))
  (hz:IsPGroup 2 (QP K (QP K X)))
  (hxy:QG (QP K X)=QG X)
  (hyz:QG (QP K (QP K X))≤QG (QP K X)):
  Nonempty (QP K X≃*X):=by
 have hY:Qi3 (QP K X):=by
  by_contra hh
  have hx: ¬Qi3 X:=by
   intro hc
   have ht:=(Qd8 he hp hy hxy.le hc).2
   apply hh
   intro a b
   apply A5
   ·simp only[mul_left,Qd4 ht a.right,Qd4 ht b.right,AB,AY]
    exact BU _ _
   ·rw[mul_right,mul_right,Qd4 ht a.right,AK,AD]
  exact(not_lt_of_ge hyz) (QjH he hp hy hx hh)
 obtain⟨hby,hty⟩:=Qd8 he hy hz hyz hY
 have hx:Qi3 X:=by
  by_contra hn
  have:Nontrivial X:=AI.mp fun h=>hn fun _ _=>h.elim _ _
  have:Nontrivial (QS K X):=QbK he hp
  obtain⟨a,_,_,ha,_⟩:=Qg3 (hy.of_injective GZ GU) hn
  have:Nontrivial (MulAut X):=⟨a,1,ha⟩
  have:Finite (QS K X):=BH
   (Hn:QS K X→QP K X) JN
  rw[A3 Fa,Bh] at hty
  have h4:2*2≤Aa (QS K X) *Aa (MulAut X):=
   EX CM CM
  exact(by decide: ¬2*2≤2) (h4.trans hty)
 obtain⟨hbx,htx⟩:=Qd8 he hp hy hxy.le hx
 rw[Qd7 hby,Qd7 hbx] at hxy
 by_cases h:Aa X=2
 ·exact⟨mulEquivOfPrimeCardEq (hxy.trans h) h⟩
 have h1:Aa X=1:=by have:=AO (α:=X);omega
 have:=(GW.mp h1).1
 have:=(GW.mp (hxy.trans h1)).1
 let _:Unique X:=⟨⟨1⟩,fun _=>Cm _ _⟩
 let _:Unique (QP K X):=⟨⟨1⟩,fun _=>Cm _ _⟩
 exact⟨KD⟩
theorem QiP [Finite N] (hn:Ao N):
  ∃(P T:Type) (_:Group P) (_:Group T),Finite P∧Finite T∧
   IsPGroup 2 P∧Odd (Aa T)∧Nonempty (N≃*P×T):=by
 classical
 by_cases hd:2∣Aa N
 ·let i:NilReduction.Pr N:=⟨2,Es.mem_primeFactors' hd⟩
  let T:=(j:{j:NilReduction.Pr N//j≠i})→ ↥(NilReduction.Syl N j.val)
  obtain⟨e⟩:=NilReduction.QfO N
  let a:((j:NilReduction.Pr N)→ ↥(NilReduction.Syl N j))≃* ↥(NilReduction.Syl N i)×T:=
   {toEquiv:=Equiv.piSplitAt i (fun j=> ↥(NilReduction.Syl N j))
    map_mul':=fun _ _=>rfl}
  let b:=e.symm.trans a
  refine⟨NilReduction.Syl N i,T,inferInstance,inferInstance,inferInstance,inferInstance,
   (Cj:Sylow 2 N).isPGroup',?_,⟨b⟩⟩
  have hc:=A3 b.toEquiv
  rw[Bh] at hc
  have hi:Aa T=(NilReduction.Syl N i).index:=
   Cq AO (hc.symm.trans (NilReduction.Syl N i).card_mul_index.symm)
  rw[hi,←Gg,Jg]
  exact(Cj:Sylow 2 N).not_dvd_index
 exact⟨PUnit,N,inferInstance,inferInstance,inferInstance,inferInstance,
  J1 _ _,Gg.mp (mt Even.two_dvd hd),
  ⟨(Ks:PUnit×N≃*N).symm⟩⟩
theorem off (e:X×Y≃*P×T) (hc:(Aa X).Coprime (Aa T)) (x:X):
  (e (x,1)).2=1:=by
 let f:=(Ep P T).comp (e.toMonoidHom.comp (EO X Y))
 exact CL.mp (B3 hc
  ((Fi f x).trans (B9 x)) (B9 _))
theorem Qg0 (e : X × Y ≃* P × T) (h : (Aa X).Coprime (Aa T))
    (k : (Aa P).Coprime (Aa Y)) :
    ∃ a : X ≃* P, ∀ x, e (x,1) = (a x,1) := by
  refine ⟨{ toFun := fun x => (e (x,1)).1
            invFun := fun y => (e.symm (y,1)).1
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ },fun x => Bq rfl (off e h x)⟩
  · intro x
    have he : e (x,1) = ((e (x,1)).1,1) := Bq rfl (off e h x)
    exact Aj EU ((Aj e.symm he.symm).trans (e.symm_apply_apply _))
  · intro y
    have he : e.symm (y,1) = ((e.symm (y,1)).1,1) := Bq rfl (off e.symm k y)
    exact Aj EU ((Aj e he.symm).trans (e.apply_symm_apply _))
  · intro x y
    simpa using Aj EU (Ag e (x,1) (y,1))
theorem QeT (e:X×Y≃*P×T) (h:(Aa X).Coprime (Aa T))
  (k:(Aa P).Coprime (Aa Y)):
  ∃(a:X≃*P) (b:Y≃*T),e=BN a b:=by
 obtain⟨a,ha⟩:=Qg0 e h k
 obtain⟨b,hb⟩:=Qg0 ((IU.trans e).trans IU) k.symm h.symm
 refine⟨a,b,Ay ?_⟩
 rintro⟨x,y⟩
 have hby:e (1,y)=(1,b y):=Aj Prod.swap (hb y)
 have he:(x,y)=((x,1):X×Y) * (1,y):=by simp
 change e (x,y)=(a x,b y)
 rw[he,Ag,ha,hby]
 simp
def QjK (u:QS K X) (v:QS K Y):QS K (X×Y) where
 toFun k:=⟨(u k,v k),by
  rw[Im]
  exact⟨(u k).property,(v k).property⟩⟩
 map_one':=by apply Ad;simp
 map_mul':=by intro a b;apply Ad;simp
theorem Qig (K:Type) [Group K] (h:(Aa X).Coprime (Aa Y)):
  Nonempty (QP K (X×Y)≃*QP K X×QP K Y):=by
 let f:QP K X×QP K Y→*QP K (X×Y):=
  {toFun:=fun w=>⟨QjK w.1.left w.2.left,BN w.1.right w.2.right⟩
   map_one':=rfl
   map_mul':=fun _ _=>rfl}
 refine⟨(A9 f ⟨?_,?_⟩).symm⟩
 ·apply(BB f).mpr
  rintro⟨⟨u,a⟩,⟨v,b⟩⟩ he
  have ht:QjK u v=1:=Aj DA he
  have hs:(BN a b:MulAut (X×Y))=1:=
   Aj D7 he
  apply Bq
  ·apply A5
   ·exact A7 fun k=>Ad
     (Aj (fun z:Ae (X×Y)=>z.val.1) (Aw ht k))
   ·exact Ay fun x=>Aj EU (Aw hs (x,1))
  ·apply A5
   ·exact A7 fun k=>Ad
     (Aj (fun z:Ae (X×Y)=>z.val.2) (Aw ht k))
   ·exact Ay fun y=>Aj FW (Aw hs (1,y))
 ·rintro⟨m,g⟩
  obtain⟨a,b,rfl⟩:=QeT g h h
  let p:=(Ae (X×Y)).subtype.comp m
  have hm (k:K):p k∈(Ae X).prod (Ae Y):=by
   rw[←Im]
   exact(m k).property
  let u:=((DB X Y).comp p).codRestrict (Ae X) (fun k=>(hm k).1)
  let v:=((Ep X Y).comp p).codRestrict (Ae Y) (fun k=>(hm k).2)
  exact⟨(⟨u,a⟩,⟨v,b⟩),rfl⟩
theorem Qc7 (ho:Odd (Aa X)) (x:X) (h:x^2=1):x=1:=
 CL.mp (B3 ho.coprime_two_right
  (B9 _) (A4 h))
theorem Qih [Finite X] [Finite Y] (ho:Odd (Aa Y)):
  QG (X×Y)=QG X:=by
 refine A1 ?_ (QgF (EO X Y) (fun _ _ e=>Aj EU e))
 let E:=(Qas (X×Y)).choose
 have hb:QX E:=(Qas (X×Y)).choose_spec.1
 apply QiR ((DB X Y).comp E.subtype) _ hb
 intro x y h
 have he (w:E):w.val.2=1:=Qc7 ho _ (Aj (fun z:E=>z.val.2) (hb w))
 exact Ad (Bq h ((he x).trans (he y).symm))
theorem Qii [Finite X] [Finite Y] (h:QG (X×Y)≤QG X):
  Odd (Aa Y):=by
 by_contra hn
 obtain⟨y,hy⟩:=AV 2 (Nat.not_odd_iff_even.mp hn).two_dvd
 let E:=(Qas X).choose
 let f:=(EO X Y).comp E.subtype
 have hi:Ap f:=fun _ _ he=>Ad (Aj EU he)
 have hb:QX E:=(Qas X).choose_spec.1
 have ht:((1,y):X×Y)^2=1:=Bq (EA _) (Bb.mp hy).1
 obtain⟨x,hx⟩:=Qg4 f hi hb h (1,y) ht (fun x=>by
  show(x.val,(1:Y)) * (1,y)=(1,y) * (x.val,1)
  simp)
 exact(Bb.mp hy).2 (Aj FW hx).symm
theorem Qjn [Finite K] [Finite N] [Finite X] {d:ℕ} (hk:Qk K)
  (he:Even (Nat.card (Abelianization K))) (hn:Group.IsNilpotent N)
  (hx:Group.IsNilpotent X) (hc:QhB (K×N) d) (i:ℕ)
  (e:PG.NilReduction.Qf (K×N) i≃*K×X):QG N≤QG X:=by
 induction i generalizing N with
 |zero=>
  obtain⟨a⟩:=Qil hk hx (show K×N≃*K×X from e)
  exact(QiS a).le
 |succ i ih=>
  obtain⟨a⟩:=Qfp hk hn
  obtain⟨hl,hy⟩:=QbT hk hn hc a
  obtain⟨s⟩:=QgD a i
  exact(QfW he).1.trans (ih hy hl (s.symm.trans e))
omit [Group T] in
theorem Qc8 [Finite P] (hp:IsPGroup 2 P) (ho:Odd (Aa T)):
  (Aa P).Coprime (Aa T):=by
 obtain⟨n,hn⟩:=hp.exists_card_eq
 rw[hn]
 exact ho.coprime_two_left.pow_left _
theorem Qjl [Finite K] [Finite P] (hp:IsPGroup 2 P)
  (hy:Ao (QP K P)):IsPGroup 2 (QP K P):=by
 have:Ao (MulAut P):=
  CO (J2:QP K P→*MulAut P) Gr
 have:Finite (QS K P):=BH
  (Hn:QS K P→QP K P) JN
 have hm:IsPGroup 2 (QS K P):=by
  obtain⟨n,hn⟩:=hp.exists_card_eq
  intro m
  refine⟨n,A7 fun k=>?_⟩
  rw[CP,←hn]
  apply Ad
  exact BD
 obtain⟨m,hm'⟩:=hm.exists_card_eq
 obtain⟨n,hn'⟩:=(Qc9 hp).exists_card_eq
 apply Hm (n:=m+n)
 rw[A3 Fa,Bh,hm',hn',Dr]
theorem Qg1 [Finite K] [Finite P] [Finite T] {d:ℕ} (hk:Qk K)
  (he:Even (Aa (Abelianization K))) (hp:IsPGroup 2 P) (ho:Odd (Aa T))
  (hn:Ao (P×T)) (hc:QhB (K×(P×T)) d):
  Nonempty (MulAut (K×(P×T))≃*K×(QP K P×QP K T))∧
  Ao (QP K P×QP K T)∧QhB (K×(QP K P×QP K T)) d∧
  IsPGroup 2 (QP K P)∧Odd (Aa (QP K T))∧QG (QP K P)=QG P:=by
 obtain⟨e⟩:=Qfp hk hn
 obtain⟨a⟩:=Qig K (Qc8 hp ho)
 let b:=e.trans (BN (BL K) a)
 obtain⟨hl,hy⟩:=QbT hk hn hc b
 have hp':Ao (QP K P):=CO
  (DB (QP K P) (QP K T)) (fun x=>⟨(x,1),rfl⟩)
 obtain⟨r⟩:=(QfV hc b).2
 have h:=Qjn hk he hy hn hl d r
 rw[Qih ho] at h
 have ho':=Qii (h.trans (QfW (X:=P) he).1)
 rw[Qih ho'] at h
 exact⟨⟨b⟩,hy,hl,Qjl hp hp',ho',A1 h (QfW he).1⟩
theorem QgE (ho:Odd (Aa (QP K T)))
  (ho':Odd (Aa (QP K (QP K T)))):
  Nonempty (QP K T≃*MulAut T):=by
 have h2:Qa9 K T^2=1:=by
  rw[sq]
  apply Ay
  intro x
  exact A5 (CT x.left) rfl
 have ha:Qa9 K T=1:=GU (φ:=Qbr K (QP K T))
  ((Qc7 ho' (GZ (Qa9 K T)) (by rw[←AE,h2,AB])).trans (AB GZ).symm)
 have hu (u:QS K T):u=1:=by
  have he:(Hn u:QP K T)⁻¹=Hn u:=by
   rw[←AG]
   exact Aw ha (Hn u)
  have h:(Hn u:QP K T)^2=1:=by rw[sq,Dg];exact he
  exact Aj DA (Qc7 ho _ h)
 refine⟨A9 J2 ⟨?_,Gr⟩⟩
 intro a b h
 exact A5 ((hu a.left).trans (hu b.left).symm) h
theorem Qij [Finite K] [Finite P] [Finite T] {d:ℕ} (hk:Qk K)
  (he:Even (Aa (Abelianization K))) (hp:IsPGroup 2 P) (ho:Odd (Aa T))
  (hn:Ao (P×T)) (hc:QhB (K×(P×T)) d):
  Nonempty (MulAut (K×(P×T))≃*K×(P×MulAut T))∧Odd (Aa (MulAut T)):=by
 obtain⟨⟨a⟩,h₁,l₁,p₁,o₁,r₁⟩:=Qg1 hk he hp ho hn hc
 obtain⟨_,_,_,p₂,o₂,r₂⟩:=Qg1 hk he p₁ o₁ h₁ l₁
 obtain⟨b⟩:=QfY he hp p₁ p₂ r₁ r₂.le
 obtain⟨t⟩:=QgE o₁ o₂
 exact⟨⟨a.trans (BN (BL K) (BN b t))⟩,
  (A3 t.toEquiv)▸o₁⟩
theorem Qik [Finite K] [Finite P] [Finite T] {d:ℕ} (hk:Qk K)
  (he:Even (Nat.card (Abelianization K))) (hp:IsPGroup 2 P) (ho:Odd (Nat.card T))
  (hn:Group.IsNilpotent (P×T)) (hc:QhB (K×(P×T)) d) (i:ℕ):
  Nonempty (PG.NilReduction.Qf (K×(P×T)) i≃*K×(P×PG.NilReduction.Qf T i))∧Odd (Nat.card (PG.NilReduction.Qf T i)):=by
 induction i generalizing T with
 |zero=>exact⟨⟨MulEquiv.refl _⟩,ho⟩
 |succ i ih=>
  obtain⟨⟨e⟩,ho'⟩:=Qij hk he hp ho hn hc
  obtain⟨hl,h₁⟩:=QbT hk hn hc e
  obtain⟨⟨r⟩,hr⟩:=ih ho' h₁ hl
  obtain⟨s⟩:=QgD e i
  obtain⟨t⟩:=QgD (MulEquiv.refl (MulAut T)) i
  refine⟨⟨(s.trans r).trans
   (MulEquiv.prodCongr (MulEquiv.refl K) (MulEquiv.prodCongr (MulEquiv.refl P) t.symm))⟩,?_⟩
  rw[Nat.card_congr t.toEquiv]
  exact hr
theorem QiQ [Finite K] [Finite P] [Finite T] (hk:Qk K)
  (he:Even (Nat.card (Abelianization K))) (hp:IsPGroup 2 P) (ho:Odd (Nat.card T))
  (hn:Group.IsNilpotent (P×T)) (e:G≃*K×(P×T)) (hc:Qi G):
  Qi T:=by
 obtain⟨_,hem,d,hd,⟨r⟩⟩:=hc
 cases d with
 |zero=>omega
 |succ d=>
  obtain⟨s⟩:=PG.NilReduction.QcN e (d+1)
  have hl:QhB (K×(P×T)) d:=⟨s.symm.trans (r.trans e)⟩
  obtain⟨⟨a⟩,_⟩:=Qij hk he hp ho hn hl
  obtain⟨⟨b⟩,ho'⟩:=Qik hk he hp ho hn hl (d+1)
  have:Finite (PG.NilReduction.Qf T (d+1)):=Qan _
  obtain⟨f⟩:=Qil hk hn (b.symm.trans hl.some)
  obtain⟨_,t,_⟩:=QeT f (Qc8 hp ho) (Qc8 hp ho')
  refine⟨inferInstance,⟨fun g=>hem.false ?_⟩,d+1,hd,⟨t⟩⟩
  exact((MulAut.congr e).trans a).trans ((MulEquiv.prodCongr (MulEquiv.refl K)
   (MulEquiv.prodCongr (MulEquiv.refl P) g)).trans e.symm)
end Direct
theorem Qfq (G K N:Type) [Group G] [Group K] [Group N] (hG:Qi G)
  (hd:QaM G K N) (heven:Even (Aa (Abelianization K))):
  ∃(p:ℕ) (H:Type) (_:Group H),p.Prime∧p≠2∧Qi H∧IsPGroup p H:=by
 obtain⟨⟨e⟩,hk,hn⟩:=hd
 have:Finite G:=hG.1
 have:Finite (K×N):=HB G e.toEquiv
 have:Finite K:=BH (fun k:K=>(k,(1:N))) (by simp[Ap])
 have:Finite N:=BH (fun n:N=>((1:K),n)) (by simp[Ap])
 obtain⟨P,T,_,_,_,_,hp,ho,⟨a⟩⟩:=Direct.QiP hn
 have hpt:=Ef a
 have ht:Ao T:=CO (Ep P T)
  (fun x=>⟨(1,x),rfl⟩)
 have hc:=Direct.QiQ hk heven hp ho hpt
  (e.trans (BN (BL K) a)) hG
 exact Direct.PrimeReduction.QiT ho ht hc
namespace NdA
open Subgroup
open scoped commutatorElement
variable {G H:Type} [Group G] [Group H]
local instance levelGroup (G:Type) [Group G] (i:ℕ):Group (PG.NilReduction.Qf G i):=
 (tower G i).2
section
variable {p q:ℕ} [hp:Fact p.Prime] [Finite G]
end
theorem Qif (P : ∀ X : Type, [Group X] → Prop)
    (step : ∀ (X : Type) [Group X], Qi X → P X → P (MulAut X))
    (hc : Qi G) (h : P (MulAut G)) :
    ∃ (X : Type) (_ : Group X), Qi X ∧ P X ∧ Nonempty (X ≃* G) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hc.2.2
  refine ⟨PG.NilReduction.Qf G n, inferInstance, PG.NilReduction.QN hc n, ?_, ⟨e⟩⟩
  suffices ∀ i, 1 ≤ i → P (PG.NilReduction.Qf G i) from this n (by omega)
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro _
    cases i with
    | zero => exact h
    | succ i => exact step _ (PG.NilReduction.QN hc (i+1)) (ih (by omega))
section
variable (X:Type) [Group X] [Finite X]
theorem QK: ∃n, ∀i,AT X i≤AT X n:=by
 obtain⟨_,⟨n,rfl⟩,hm⟩:=(IJ (JG (AT X))).exists_maximal
  (IL _)
 refine⟨n,fun i=>?_⟩
 rcases Hp i n with h|h
 ·exact F4 X h
 ·exact hm (IM i) (F4 X h)
theorem QL: ∃n, ∀i,(⊤ :Subgroup X).lowerCentralSeries n≤
  (⊤ :Subgroup X).lowerCentralSeries i:=by
 obtain⟨_,⟨n,rfl⟩,hm⟩:=(IJ (JG (⊤ :Subgroup X).lowerCentralSeries)).exists_minimal
  (IL _)
 refine⟨n,fun i=>?_⟩
 rcases Hp n i with h|h
 ·exact hm (IM i) (Ft _ h)
 ·exact Ft _ h
noncomputable abbrev QE:=AT X (QK X).choose
noncomputable abbrev res:=(⊤ :Subgroup X).lowerCentralSeries (QL X).choose
abbrev Qcd:=X⧸QE X
noncomputable abbrev quo:=Af (QE X)
end
section
variable [Finite G]
theorem Qaf {x:G}:quo G x=1↔x∈QE G:=Ai _
theorem QaW:Av (quo G):=Al _
theorem Qca [Finite H] (e:G≃*H) {x:G} (hx:x∈QE G):e x∈QE H:=
 (QK H).choose_spec _ (C7
  (f:=e.toMonoidHom) e.surjective _ (CE _ hx))
theorem Qc5 [Finite H] (f:G→*Qcd H) (hk:f.ker≤QE G):
  Aa (Qcd G)≤Aa (Qcd H):=by
 have a:=index_antitone hk
 rw[CB] at a
 exact a.trans (Ar _ (f.range.subtype_injective))
theorem QgA [Finite H] (e:G≃*H):Aa (Qcd G)≤Aa (Qcd H):=by
 apply Qc5 ((quo H).comp e.toMonoidHom)
 intro x hx
 simpa using Qca e.symm (Qaf.mp (show quo H (e x)=1 from hx))
theorem QgB:((quo (MulAut G)).comp Ac).ker≤QE G:=by
 intro x hx
 exact(QK G).choose_spec _ (Direct.Qcz _ x (Qaf.mp hx))
theorem QdG (hc:Qi G):
  ∃e:Qcd G≃*Qcd (MulAut G), ∀x,e (quo G x)=quo (MulAut G) (Ac x):=by
 let f:=(quo (MulAut G)).comp (Ac:G→*MulAut G)
 have hle:Aa (Qcd (MulAut G))≤Aa (Qcd G):=by
  obtain⟨X,_,hX,h,⟨e⟩⟩:=Qif
   (fun Y _=> ∀[Finite Y],Aa (Qcd (MulAut G))≤Aa (Qcd Y))
   (by
    intro Y _ hy ih _
    have:=hy.1
    exact ih.trans (Qc5 _ QgB)) hc Bk
  have:=hX.1
  exact h.trans (QgA e)
 have he:QE G=f.ker:=by
  refine(eq_of_le_of_not_lt (show f.ker≤QE G from QgB) ?_).symm
  intro h
  have a:=index_strictAnti h
  rw[CB] at a
  exact a.not_ge ((Ar _ f.range.subtype_injective).trans hle)
 let g:=Cv (QE G) f he.le
 have hb:=(BF g).mpr
  ⟨(Jo _ _ _).mpr he,A1 (Qc5 _ QgB) hle⟩
 exact⟨A9 g hb,fun _=>rfl⟩
omit [Finite G] in
theorem Qc6 (a:MulAut G) (x:G):
  a*Ac x*a⁻¹=Ac (a x):=by
 apply Ay
 intro y
 simp[Aq,As]
theorem Qal (hc:Qi G): ∃f:MulAut G→*Qcd G,
  Av f∧(∀x,f (Ac x)=quo G x)∧
  (∀a,f a=1↔a∈QE (MulAut G))∧
  (∀a x,quo G (a x)=Ac (f a) (quo G x)):=by
 obtain⟨e,he⟩:=QdG hc
 let f:=e.symm.toMonoidHom.comp (quo (MulAut G))
 have c (x):f (Ac x)=quo G x:=by
  change e.symm _=_
  rw[←he,e.symm_apply_apply]
 refine⟨f,e.symm.surjective.comp QaW,c,?_,?_⟩
 ·intro a
  change e.symm _=1↔_
  rw[←AB e.symm,e.symm.injective.eq_iff,Qaf]
 intro a x
 rw[←c, ←Qc6,Ag,Ag,AG,c,As]
theorem Qid [Finite H] (f:G→*H) (hf:Av f):
  (res G).map f=res H:=by
 have m (n):((⊤ :Subgroup G).lowerCentralSeries n).map f=
   (⊤ :Subgroup H).lowerCentralSeries n:=by
  rw[EM,HX _ hf]
 apply A1
 ·exact(Gv ((QL G).choose_spec _)).trans_eq (m (QL H).choose)
 ·unfold res
  rw[m]
  exact(QL H).choose_spec _
theorem Qjg (hc:Qi G):
  res (MulAut G)≤(res G).map MulAut.conj:=by
 obtain⟨f,hf,c,k,_⟩:=Qal hc
 let B:=(res G).map MulAut.conj
 have:B.Normal:=by
  constructor
  rintro _ ⟨x,hx,rfl⟩ a
  rw[Qc6]
  exact mem_map_of_mem _ ((characteristic_iff_le_comap.mp
   (inferInstance:(res G).Characteristic)) a hx)
 let b:=QuotientGroup.mk' B
 have base:(res (MulAut G)).map b≤Subgroup.upperCentralSeries _ (QK (MulAut G)).choose:=by
  rintro _ ⟨a,ha,rfl⟩
  have h:f a∈(res G).map (quo G):=by
   rw[Qid _ QaW, ←Qid f hf]
   exact mem_map_of_mem _ ha
  obtain⟨x,hx,hxa⟩:=h
  have hz:a/MulAut.conj x∈QE (MulAut G):=
   (k _).mp (by rw[map_div,c,hxa,div_self'])
  have ht:=Subgroup.upperCentralSeries.map (f:=b) (QuotientGroup.mk'_surjective B) _
   (mem_map_of_mem _ hz)
  have hb:b (MulAut.conj x)=1:=(QuotientGroup.eq_one_iff _).mpr (mem_map_of_mem _ hx)
  rwa[map_div,hb,div_one] at ht
 have drop (n:ℕ) (h:(res (MulAut G)).map b≤Subgroup.upperCentralSeries _ n):
   (res (MulAut G)).map b≤ ⊥ :=by
  induction n with
  |zero=>exact h
  |succ n ih=>
   apply ih
   have hs:res (MulAut G)≤ ⁅res (MulAut G), ⊤⁆ :=
    (QL (MulAut G)).choose_spec ((QL (MulAut G)).choose+1)
   refine(map_mono (f:=b) hs).trans ?_
   rw[Subgroup.map_commutator]
   exact(commutator_mono h le_top).trans (Subgroup.commutator_upperCentralSeries_top_le _ _)
 intro a ha
 exact(QuotientGroup.eq_one_iff _).mp (mem_bot.mp (drop _ base (mem_map_of_mem _ ha)))
theorem Qic (hc : Qi G) :
    ∃ f : res G → res (MulAut G), Av f ∧ ∀ x, (f x).val = Ac x.val := by
  have hs : (res G).map Ac ≤ res (MulAut G) := by
    refine (Gv ((QL G).choose_spec (QL (MulAut G)).choose)).trans ?_
    rw [EM]
    exact Jn _ E3
  refine ⟨fun x => ⟨_,hs (CE _ x.property)⟩,?_,fun _ => rfl⟩
  intro a
  obtain ⟨x,hx,hxa⟩ := Qjg hc a.property
  exact ⟨⟨x,hx⟩,Ad hxa⟩
theorem QiM (hc : Qi G) : ∀ x ∈ QE G, x ∈ res G → x = 1 := by
  obtain ⟨f,hf,fc⟩ := Qic hc
  have hle : Nat.card (res G) ≤ Nat.card (res (MulAut G)) := by
    obtain ⟨X,_,hX,h,⟨e⟩⟩ := Qif
      (fun Y _ => ∀ [Finite Y], Nat.card (res Y) ≤ Nat.card (res (MulAut G)))
      (by
        intro Y _ hy ih _
        have := hy.1
        obtain ⟨g,hg,_⟩ := Qic hy
        exact (Nat.card_le_card_of_surjective _ hg).trans ih) hc le_rfl
    have := hX.1
    rw [← Qid e.toMonoidHom e.surjective,card_map_of_injective e.injective]
    exact h
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hf,le_antisymm hle (Nat.card_le_card_of_surjective _ hf)⟩).1
  suffices ∀ n, ∀ x ∈ Subgroup.upperCentralSeries G n, x ∈ res G → x = 1 from
    this (QK G).choose
  intro n
  induction n with
  | zero => exact fun _ hx _ => mem_bot.mp hx
  | succ n ih =>
    intro x hx hxr
    have h : f ⟨x,hxr⟩ = f 1 := by
      apply Subtype.ext
      rw [fc,fc]
      change MulAut.conj x = MulAut.conj (1 : G)
      rw [map_one]
      apply MulEquiv.ext
      intro y
      rw [conj_eq_commutatorElement_mul, ih _ (hx y) (commutator_le_left (res G) ⊤
        (commutator_mem_commutator hxr (mem_top y))), one_mul, MulAut.one_apply]
    exact congrArg Subtype.val (hi h)
theorem Qfn:Ae (Qcd G)= ⊥ :=by
 apply FC.mpr
 intro k hk
 obtain⟨x,rfl⟩:=QaW k
 apply BR.mpr
 apply Qaf.mpr
 apply(QK G).choose_spec ((QK G).choose+1)
 intro y
 apply Qaf.mp
 rw[CA,AJ]
 exact(Ah.mp hk _).symm
theorem QgY:Ap (Ac:Qcd G→*MulAut (Qcd G)):=by
 apply(BB _).mpr
 intro x hx
 have h:x∈Ae (Qcd G):=by
  rw[←CD]
  exact Direct.Qcz 0 x (BR.mpr hx)
 rwa[Qfn,BR] at h
theorem QgX:Group.IsNilpotent (QE G):=by
 refine⟨⟨(QK G).choose,eq_top_iff.mpr ?_⟩⟩
 have sub (n:ℕ) (x:QE G) (h:x.val∈Subgroup.upperCentralSeries G n):
   x∈Subgroup.upperCentralSeries (QE G) n:=by
  induction n generalizing x with
  |zero=>exact Subtype.ext (mem_bot.mp h)
  |succ n ih=>
   intro y
   exact ih _ (h y.val)
 exact fun x _=>sub _ x x.property
theorem QfS (p:ℕ) [hp:Fact p.Prime] (hd:p∣Nat.card (QE G)):
  ∃z∈center G,z^p=1∧z≠1:=by
 have:=QgX (G:=G)
 let S:Sylow p (QE G):=default
 have hchar:=S.characteristic_of_normal (by infer_instance)
 have hclose (x:QE G) (hx:x∈S) (y:G):
   ∃w:QE G,w∈S∧w.val= ⁅x.val,y⁆ :=by
  have hy:MulAut.conjNormal y x∈S:=
   characteristic_iff_le_comap.mp hchar (MulAut.conjNormal y) hx
  exact⟨_,S.toSubgroup.mul_mem hx (S.toSubgroup.inv_mem hy),
   by simp[MulAut.conjNormal_apply,commutatorElement_def,mul_assoc]⟩
 obtain⟨x,hx⟩:=exists_prime_orderOf_dvd_card' p (S.dvd_card_of_dvd_card hd)
 have exists_c: ∃w:QE G,w∈S∧w.val∈center G∧w.val≠1:=by
  by_contra hn
  have trivial (n:ℕ) (w:QE G) (hw:w∈S)
    (h:w.val∈Subgroup.upperCentralSeries G n):w.val=1:=by
   induction n generalizing w with
   |zero=>exact mem_bot.mp h
   |succ n ih=>
    by_contra hne
    apply hn
    refine⟨w,hw,?_,hne⟩
    rw[←Subgroup.upperCentralSeries_one]
    intro y
    obtain⟨u,hu,he⟩:=hclose w hw y
    rw[←he]
    exact ih u hu (he.symm▸h y)
  exact(orderOf_eq_prime_iff.mp hx).2 (Subtype.ext (Subtype.ext
   (trivial _ x.val x.property x.val.property)))
 obtain⟨w,hw,hc,hn⟩:=exists_c
 have hd':p∣orderOf w.val:=by
  let z:S:=⟨w,hw⟩
  have hz:z≠1:=fun h=>hn (congrArg (fun a:S=>a.val.val) h)
  rw[Subgroup.orderOf_coe, ←Subgroup.orderOf_mk w hw]
  exact S.isPGroup'.dvd_orderOf hz
 have he:orderOf (w.val^(orderOf w.val/p))=p:=
  orderOf_pow_orderOf_div (orderOf_pos _).ne' hd'
 exact⟨_,(center G).pow_mem hc _,orderOf_eq_prime_iff.mp he⟩
local instance centerComm (X:Type) [Group X]:CommGroup (Ae X) where
 mul_comm a b:=Ad (Ah.mp b.property a)
abbrev V (G:Type) [Group G] (p:ℕ):=(powMonoidHom p:Ae G→*Ae G).ker
abbrev Sh (G:Type) [Group G] [Finite G] (p:ℕ):=Qcd G→*V G p
local instance finiteSh (p:ℕ):Finite (Sh G p):=
 BH (fun u:Sh G p=>(u:Qcd G→V G p)) Cu
theorem QbS {z:G} (hz:z∈Ae G):quo G z=1:=
 Qaf.mpr ((QK G).choose_spec 1 (by rwa[CD]))
variable {p:ℕ}
def QiO (p:ℕ) (E:Subgroup G):Prop:=
 (∀x∈E,quo G x=1∧x^p=1)∧
 ∀k:Qcd G, ∃y:G,quo G y=k∧ ∀x∈E,Commute x y
theorem Qjh (G:Type) [Group G] [Finite G] (p:ℕ):
  ∃E:Subgroup G,QiO p E∧ ∀B:Subgroup G,QiO p B→Aa B≤Aa E:=by
 classical
 let _:=Dk (Subgroup G)
 let s:=HM.filter (fun E:Subgroup G=>QiO p E)
 have hb:QiO p (⊥ :Subgroup G):=by
  constructor
  ·intro x hx
   simp[BR.mp hx]
  intro k
  obtain⟨y,rfl⟩:=QaW k
  exact⟨y,rfl,fun x hx=>by simp[BR.mp hx]⟩
 obtain⟨E,hE,hm⟩:=s.exists_max_image (fun E=>Aa E)
  ⟨⊥,Da.mpr ⟨Fg _,hb⟩⟩
 exact⟨E,(Da.mp hE).2,fun B hB=>hm B (Da.mpr ⟨Fg _,hB⟩)⟩
noncomputable def QfR (G:Type) [Group G] [Finite G] (p:ℕ):Sh G p→*MulAut G where
 toFun u:=
  {toFun:=fun x=>x* (u (quo G x)).val.val
   invFun:=fun x=>x/ (u (quo G x)).val.val
   left_inv:=by
    intro x
    dsimp only
    rw[Ag,QbS (u _).val.property,AD,If]
   right_inv:=by
    intro x
    dsimp only
    rw[C8,QbS (u _).val.property,Jx,DI]
   map_mul':=by
    intro x y
    rw[Ag,Ag]
    change x*y* ((u (quo G x)).val.val* (u (quo G y)).val.val)=_
    rw[Ak,Ak, ←Ak y,Ah.mp (u _).val.property y,Ak]}
 map_one':=Ay fun x=>AD x
 map_mul':=by
  intro u v
  apply Ay
  intro x
  change x* ((u (quo G x)).val.val* (v (quo G x)).val.val)=
   x* (v (quo G x)).val.val* (u (quo G (x* (v (quo G x)).val.val))).val.val
  rw[Ag,QbS (v _).val.property,AD,Ak,
   Ah.mp (v _).val.property]
theorem QfQ (x:G) (u:Sh G p):Commute (Ac x) (QfR G p u):=by
 have h:=Qc6 (QfR G p u) x
 change _=Ac (x* (u (quo G x)).val.val) at h
 have hz:Ac (u (quo G x)).val.val=1:=by
  ext y
  rw[As, ←Ah.mp (u _).val.property,Ax]
  rfl
 rw[Ag,hz,AD,An] at h
 exact h.symm
theorem QjG [hp:Fact p.Prime] (χ:Qcd G→*PG.BG.Cp p×PG.BG.Cp p) (hχ:Av χ):
  Aa (V G p) *Aa (V G p)≤Aa (Sh G p):=by
 have hcard:Aa (PG.BG.Cp p)=p:=Bj _
 obtain⟨g,hg⟩:=AV p (D1 hcard.symm)
 have ht:At g= ⊤ :=(At g).eq_top_of_card_eq ((AZ g).trans (hg.trans hcard.symm))
 have gen: ∀x,x∈At g:=fun x=>ht.ge (By x)
 have d (v:V G p):orderOf v∣orderOf g:=by
  rw[hg,AS]
  exact Ad (show v.val^p=1 from v.property)
 let u (v:V G p):=monoidHomOfForallMemZpowers gen (d v)
 let b (v:V G p×V G p):Sh G p:=
  (u v.1).comp ((DB _ _).comp χ) * (u v.2).comp ((Ep _ _).comp χ)
 rw[←Bh]
 apply Ar b
 intro a c h
 obtain⟨x,hx⟩:=hχ (g,1)
 obtain⟨y,hy⟩:=hχ (1,g)
 exact Bq (by simpa[b,hx,u] using Aw h x)
  (by simpa[b,hy,u] using Aw h y)
theorem QjX [Fact p.Prime] (hc:Qi G) (χ:Qcd G→*PG.BG.Cp p×PG.BG.Cp p)
  (hχ:Av χ) (E:Subgroup G) (he:QiO p E):
  ∃B:Subgroup (MulAut G),QiO p B∧Aa E*Aa (V G p)≤Aa B:=by
 obtain⟨f,hf,c,k,act⟩:=Qal hc
 have hs (u:Sh G p):f (QfR G p u)=1:=by
  apply QgY
  rw[AB]
  apply Ay
  intro z
  obtain⟨x,rfl⟩:=QaW z
  rw[←act]
  change quo G (x* (u (quo G x)).val.val)=quo G x
  rw[Ag,QbS (u _).val.property,AD]
 let d:=(Ac:G→*MulAut G).comp E.subtype
 have hd (a:d.range): ∃x∈E,Ac x=a.val:=by
  obtain⟨x,hx⟩:=a.property
  exact⟨_,x.property,hx⟩
 let j:=d.range.subtype.noncommCoprod (QfR G p) (by
  intro a u
  obtain⟨x,hx,h⟩:=hd a
  change Commute a.val _
  rw[←h]
  exact QfQ _ _)
 have hj:Ap j:=by
  apply(BB _).mpr
  rintro⟨a,u⟩ h
  change a.val*QfR G p u=1 at h
  obtain⟨x,hx,ha⟩:=hd a
  have hu:u=1:=by
   apply A7
   intro z
   obtain⟨y,rfl,hy⟩:=he.2 z
   have hfix:a.val y=y:=by
    rw[←ha,As,(hy _ hx).eq,Ax]
   have eq:a.val (QfR G p u y)=y:=Aw h y
   have hu':=a.val.injective (eq.trans hfix.symm)
   change y* (u (quo G y)).val.val=y at hu'
   exact Ad (Ad (Bx (hu'.trans (AD y).symm)))
  rw[hu,AB,AD] at h
  exact Bq (Ad h) hu
 refine⟨j.range,⟨?_,?_⟩,?_⟩
 ·rintro _ ⟨⟨a,u⟩,rfl⟩
  obtain⟨x,hx,ha⟩:=hd a
  constructor
  ·apply Qaf.mpr
   apply(k _).mp
   change f (a.val*QfR G p u)=1
   rw[Ag,hs,←ha,c,(he.1 _ hx).1,AD]
  ·have hp:(a,u)^p=1:=by
    apply Bq
    ·apply Ad
     change a.val^p=1
     rw[←ha,←AE,(he.1 _ hx).2,AB]
    ·change u^p=1
     apply A7
     intro z
     rw[CP]
     exact Ad (show(u z).val^p=1 from (u z).property)
   rw[←AE,hp,AB]
 ·obtain⟨e,h⟩:=QdG hc
  intro z
  obtain⟨w,rfl⟩:=e.surjective z
  obtain⟨y,rfl,hy⟩:=he.2 w
  refine⟨Ac y,(h y).symm,?_⟩
  rintro _ ⟨⟨a,u⟩,rfl⟩
  obtain⟨x,hx,ha⟩:=hd a
  change Commute (a.val*QfR G p u) _
  rw[←ha]
  exact((hy x hx).map Ac).mul_left (QfQ y u).symm
 ·have bound:Aa d.ker≤Aa (V G p):=by
   have hz (x:d.ker):x.val.val∈Ae G:=by
    rw[←CD]
    exact Direct.Qcz 0 _ (BR.mpr (show Ac x.val.val=1 from x.property))
   let i (x:d.ker):V G p:=
    ⟨⟨_,hz x⟩,show(⟨_,hz x⟩:Ae G)^p=1 from Ad (he.1 _ x.val.property).2⟩
   exact Ar i (fun _ _ h=>Ad (Ad
    (Aj (fun z:V G p=>z.val.val) h)))
  have hc':Aa d.range*Aa d.ker=Aa E:=by
   rw[←CB,B0]
  rw[←hc',In]
  refine(Bw _ ((Bp _ bound).trans (QjG χ hχ))).trans ?_
  rw[←Bh]
  exact Ar j.rangeRestrict
   (fun _ _ h=>hj (Aj Az h))
theorem Qji [Finite H] (e:G≃*H) (E:Subgroup G) (he:QiO p E):
  QiO p (E.map e.toMonoidHom):=by
 constructor
 ·rintro _ ⟨x,hx,rfl⟩
  refine⟨Qaf.mpr (Qca e (Qaf.mp (he.1 _ hx).1)),?_⟩
  rw[←AE,(he.1 _ hx).2,AB]
 intro z
 obtain⟨w,rfl⟩:=QaW z
 obtain⟨x,rfl⟩:=e.surjective w
 obtain⟨y,hy,hy'⟩:=he.2 (quo G x)
 refine⟨e y,?_,?_⟩
 ·have h:=Qaf.mpr (Qca e (Qaf.mp
   (show quo G (y/x)=1 by rw[C8,hy,ER])))
  rwa[C8,C8,Fy] at h
 ·rintro _ ⟨u,hu,rfl⟩
  exact(hy' _ hu).map e
theorem QjT (hc:Qi G) (p:ℕ) [Fact p.Prime] (hd:p∣Aa (QE G))
  (χ:Qcd G→*PG.BG.Cp p×PG.BG.Cp p): ¬Av χ:=by
 intro hχ
 obtain⟨E,he,hm⟩:=Qjh G p
 let P (Y:Type) [Group Y]:Prop:= ∀[Finite Y], ∃(B:Subgroup Y)
  (b:Qcd Y→*PG.BG.Cp p×PG.BG.Cp p),QiO p B∧Aa E<Aa B∧Av b
 have step (Y:Type) [Group Y] (hy:Qi Y):P Y→P (MulAut Y):=by
  intro h _
  have:=hy.1
  obtain⟨B,b,hB,hc',hb⟩:=h
  obtain⟨C,hC,hl⟩:=QjX hy b hb B hB
  obtain⟨e,_⟩:=QdG hy
  exact⟨C,b.comp e.symm.toMonoidHom,hC,hc'.trans_le
   ((Ht _ AO).trans hl),hb.comp e.symm.surjective⟩
 have start:P (MulAut G):=by
  intro _
  obtain⟨B,hB,hl⟩:=QjX hc χ hχ E he
  obtain⟨e,_⟩:=QdG hc
  obtain⟨z,hz,hp,hne⟩:=QfS p hd
  let v:V G p:=⟨⟨z,hz⟩,show(⟨z,hz⟩:Ae G)^p=1 from Ad hp⟩
  have:Nontrivial (V G p):=⟨v,1,fun h=>hne (Aj (fun a:V G p=>a.val.val) h)⟩
  exact⟨B,χ.comp e.symm.toMonoidHom,hB,
   (HL AO CM).trans_le hl,
   hχ.comp e.symm.surjective⟩
 obtain⟨X,_,hx,h,⟨e⟩⟩:=Qif P step hc start
 have:=hx.1
 obtain⟨B,_,hB,hl,_⟩:=h
 exact hl.not_ge ((Bs (K:=B) e.injective).symm.le.trans (hm _ (Qji e B hB)))
theorem QiL [hp:Fact p.Prime] (hg:IsPGroup p G) (hn: ¬IsCyclic G):
  ∃χ:G→*PG.BG.Cp p×PG.BG.Cp p,Av χ:=by
 have:Nontrivial G:=AI.mp (fun hs=>
  hn (Bv.mpr ⟨1,Cm _ _⟩))
 have hc:Aa (PG.BG.Cp p)=p:=Bj _
 obtain⟨f,hf⟩:=PG.NilReduction.QU hg hc
 obtain⟨a,ha⟩:=AV p (D1 hc.symm)
 obtain⟨x,rfl⟩:=hf a
 rcases Bt (At x) with h|⟨M,hm,hx⟩
 ·exact(hn (Bv.mpr ⟨x,h⟩)).elim
 have:=hg.isNilpotent
 have:M.Normal:=Dj M
  BI hm
 have:Nontrivial (G⧸M):=AI.mp
  (fun h=>hm.1 (AQ M h))
 obtain⟨g,hg'⟩:=PG.NilReduction.QU (hg.to_quotient M) hc
 let b:=g.comp (Af M)
 have hb:Av b:=hg'.comp (Al M)
 have bx:b x=1:=by
  rw[show b x=g (Ea x) from rfl,
   (Ai _).mpr (hx (AU x)),AB]
 refine⟨f.prod b,?_⟩
 rintro⟨u,v⟩
 obtain⟨y,rfl⟩:=hb v
 obtain⟨m,hm'⟩:=A2.mp
  (Be hc (Bb.mp ha).2 (g':=u/f y))
 refine⟨x^m*y,Bq ?_ ?_⟩
 ·change f (x^m*y)=u
  rw[Ag,Cg,hm',DI]
 ·change b (x^m*y)=b y
  rw[Ag,Cg,bx,Ha,AK]
theorem QfT [Finite H] [Ao H] (hc:Qi G)
  (b:Qcd G→*H) (hb:Av b)
  (support: ∀p:ℕ,p.Prime→p∣Aa H→p∣Aa (QE G)):
  ∀x y:H,x*y=y*x:=by
 classical
 obtain⟨e⟩:=NilReduction.QfO H
 intro x y
 apply e.symm.injective
 rw[Ag,Ag]
 funext i
 have hp:=AF i.property
 have:Fact i.val.Prime:=⟨hp⟩
 have hcy:IsCyclic (NilReduction.Syl H i):=by
  by_contra hn
  obtain⟨χ,hχ⟩:=QiL (Cj:Sylow i.val H).isPGroup' hn
  let a:H→*NilReduction.Syl H i:=
   {toFun:=fun z=>e.symm z i
    map_one':=by simp
    map_mul':=by simp}
  have ha:Av a:=by
   intro z
   refine⟨e (BT i z),?_⟩
   change e.symm _ i=_
   simp
  exact QjT hc _ (support _ hp (Dv i.property))
   (χ.comp (a.comp b)) (hχ.comp (ha.comp hb))
 exact hcy.isMulCommutative.is_comm.comm _ _
theorem Qgy:Ao (G⧸res G):=by
 apply Ia.mpr
 refine⟨(QL G).choose,?_⟩
 have h:(res G).map (Af (res G))= ⊥ :=JM _
 unfold res at h
 rw[EM,HX _ (Al _)] at h
 exact h
theorem Qfm (hc:Qi G):
  ∃(P:Type) (_:Group P) (_:Finite P) (_:Ao P) (f:G→*P),
   Av f∧
   (∀x∈QE G,f x=1→x=1)∧
   (∀a:MulAut G, ∀x,f x=1→f (a x)=1)∧
   (∀p:ℕ,p.Prime→p∣Aa P→p∣Aa (QE G)):=by
 classical
 let A:=G⧸res G
 have:Ao A:=Qgy
 let r:G→*A:=Af (res G)
 obtain⟨e⟩:=NilReduction.QfO A
 let I:={i:NilReduction.Pr A//i.val∣Aa (QE G)}
 let T:=(i:I)→ ↥(NilReduction.Syl A i.val)
 let F:G→* (MulAut G→T):=
  {toFun:=fun x a i=>e.symm (r (a x)) i.val
   map_one':=by funext a i;simp;rfl
   map_mul':=by intro x y;funext a i;simp}
 have:Ao (MulAut G→T):=by
  unfold T
  infer_instance
 refine⟨F.range,inferInstance,inferInstance,inferInstance,F.rangeRestrict,
  F.rangeRestrict_surjective,?_,?_,?_⟩
 ·intro x hx h
  have hF:F x=1:=Aj Az h
  apply QiM hc x hx
  apply(Ai _).mp
  change r x=1
  apply e.symm.injective
  rw[AB]
  funext i
  by_cases hi:i.val∣Aa (QE G)
  ·exact AW (AW hF 1) ⟨i,hi⟩
  let v:QE G:=⟨x,hx⟩
  let f:QE G→*NilReduction.Syl A i:=
   {toFun:=fun z=>e.symm (r z.val) i
    map_one':=by simp
    map_mul':=by simp}
  have:Fact i.val.Prime:=⟨AF i.property⟩
  change f v=1
  by_contra hn
  exact hi (((Cj:Sylow i.val A).isPGroup'.dvd_orderOf hn).trans
   ((Fi f v).trans (B9 _)))
 ·intro a x hx
  have h:F x=1:=Aj Az hx
  apply Ad
  change F (a x)=1
  funext b
  exact AW h (b*a)
 ·intro q hq h
  have hh:=h.trans F.range.card_subgroup_dvd_card
  rw[Ci] at hh
  have ht:=hq.dvd_of_dvd_pow hh
  unfold T at ht
  rw[Ka] at ht
  obtain⟨i,_,hi⟩:=(Prime.dvd_finsetProd_iff hq.prime _).mp ht
  have hp:=AF i.val.property
  have:Fact i.val.val.Prime:=⟨hp⟩
  obtain⟨n,hn⟩:=(Cj:Sylow i.val.val A).isPGroup'.exists_card_eq
  have eq:=(C4 hq hp).mp
   (hq.dvd_of_dvd_pow (hi.trans (D1 hn)))
  exact eq.symm▸i.property
theorem Qhw (hc : Qi G) :
    ∃ (P : Type) (_ : Group P) (f : G →* P),
      (∀ x ∈ QE G, f x = 1 → x = 1) ∧
      (∀ a : MulAut G, ∀ x, f x = 1 → f (a x) = 1) ∧
      (∀ x y : G, ∃ h ∈ QE G, f ⁅x,y⁆ = f h) := by
  obtain ⟨P,_,_,_,f,hf,sep,stable,support⟩ := Qfm hc
  let N := (QE G).map f
  have : N.Normal := (inferInstance : (QE G).Normal).map f hf
  let a := (Af N).comp f
  have hk : QE G ≤ a.ker := fun x hx =>
    (Ai _).mpr (CE _ hx)
  let b := Cv (QE G) a hk
  have hb : Av b := HS (QE G) a
    ((Al N).comp hf) hk
  have h := QfT hc b hb (fun p hp hd => support p hp (hd.trans N.card_quotient_dvd_card))
  refine ⟨P,_,f,sep,stable,?_⟩
  intro x y
  have hm : f ⁅x,y⁆ ∈ N := by
    apply (Ai _).mp
    change a ⁅x,y⁆ = 1
    rw [CA,AJ]
    exact h _ _
  obtain ⟨z,hz,he⟩ := hm
  exact ⟨z,hz,he.symm⟩
theorem Qhv {P : Type} [Group P] (f : G →* P)
    (sep : ∀ x ∈ QE G, f x = 1 → x = 1)
    (comm : ∀ x y : G, ∃ h ∈ QE G, f ⁅x,y⁆ = f h) :
    ∃ s : Qcd G →* MulAut G,
      (∀ k x, quo G (s k x) = Ac k (quo G x)) ∧ (∀ k x, f (s k x) = f x) := by
  have uniq (x y : G) (hq : quo G x = quo G y) (hf : f x = f y) : x = y := by
    apply Fy.mp
    apply sep
    · apply Qaf.mp
      rw [C8,hq,ER]
    · rw [C8,hf,ER]
  have ex (k : Qcd G) (y : G) : ∃ z : G,
      quo G z = Ac k (quo G y) ∧ f z = f y := by
    obtain ⟨x,rfl⟩ := QaW k
    obtain ⟨h,hh,he⟩ := comm x y
    refine ⟨h⁻¹ * Ac x y,?_,?_⟩
    · rw [Ag,AG,Qaf.mpr hh,DJ,AK,As,
        Ag,Ag,AG,As]
    · rw [Ag,AG,D4,Ag,he,Ck]
  choose t ht hf using ex
  let a (k : Qcd G) : MulAut G :=
    { toFun := t k
      invFun := t k⁻¹
      left_inv := fun x => uniq _ _ (by
        rw [ht,ht,AG,Ei]) (by rw [hf,hf])
      right_inv := fun x => uniq _ _ (by
        rw [ht,ht,AG,BA]) (by rw [hf,hf])
      map_mul' := fun x y => uniq _ _ (by rw [ht,Ag,Ag,Ag,ht,ht])
        (by rw [hf,Ag,Ag,hf,hf]) }
  refine ⟨{ toFun := a, map_one' := ?_, map_mul' := ?_ },ht,hf⟩
  · apply Ay
    intro x
    change t 1 x = x
    exact uniq _ _ (by rw [ht,AB,AY]) (hf _ _)
  intro k l
  apply Ay
  intro x
  change t (k*l) x = t k (t l x)
  exact uniq _ _ (by rw [ht,ht,ht,Ag,Aq]) (by rw [hf,hf,hf])
theorem Qie (hc:Qi G):
  Nonempty (MulAut G≃*Qcd G×QE (MulAut G)):=by
 obtain⟨P,_,f,sep,stable,comm⟩:=Qhw hc
 obtain⟨s,hq,hf⟩:=Qhv f sep comm
 obtain⟨b,_,_,hk,ha⟩:=Qal hc
 have bs (k):b (s k)=k:=by
  apply QgY
  apply Ay
  intro y
  obtain⟨x,rfl⟩:=QaW y
  rw[←ha,hq]
 have acts (a:QE (MulAut G)) (x:G):quo G (a.val x)=quo G x:=by
  rw[ha,(hk _).mpr a.property,AB,AY]
 have centralizes (k) (a:QE (MulAut G)):
   Commute (s k) ((QE (MulAut G)).subtype a):=by
  apply Ay
  intro x
  change s k (a.val x)=a.val (s k x)
  apply Fy.mp
  apply sep
  ·apply Qaf.mp
   rw[C8,hq,acts,acts,hq,ER]
  have he:=stable a.val (s k x/x) (by rw[C8,hf,ER])
  rw[C8,C8,Fy] at he
  rw[C8,hf,he,ER]
 let j:=s.noncommCoprod (QE (MulAut G)).subtype centralizes
 have hj:ET j:=by
  constructor
  ·apply(BB _).mpr
   rintro⟨k,a⟩ h
   change s k*a.val=1 at h
   have he:=Aj b h
   rw[Ag,bs,(hk _).mpr a.property,AD,AB] at he
   rw[he,AB,AK] at h
   exact Bq he (Ad h)
  intro a
  have he:(s (b a))⁻¹*a∈QE (MulAut G):=by
   apply(hk _).mp
   rw[Ag,AG,bs,Bm]
  exact⟨(b a,⟨_,he⟩),A0 _ _⟩
 exact⟨(A9 j hj).symm⟩
theorem Qgz [Finite H] (hc:Qi G) (π:G→*H)
  (hp:Function.Surjective π) (hz:center H= ⊥) (a:MulAut G):
  ∃k:H, ∀x,π (a x)=MulAut.conj k (π x):=by
 have trivial (n:ℕ) (x:H) (hx:x∈Subgroup.upperCentralSeries H n):x=1:=by
  induction n generalizing x with
  |zero=>exact mem_bot.mp hx
  |succ n ih=>
   apply mem_bot.mp
   rw[←hz,←Subgroup.upperCentralSeries_one]
   exact fun y=>mem_bot.mpr (ih _ (hx y))
 have hk:QE G≤π.ker:=by
  intro x hx
  exact trivial _ _ (Subgroup.upperCentralSeries.map hp _ (mem_map_of_mem π hx))
 let b:=QuotientGroup.lift (QE G) π hk
 obtain⟨f,_,_,_,ha⟩:=Qal hc
 refine⟨b (f a),fun x=>?_⟩
 change b (quo G (a x))=MulAut.conj (b (f a)) (b (quo G x))
 rw[ha,MulAut.conj_apply,map_mul,map_mul,map_inv,MulAut.conj_apply]
theorem QiN (hc:Qi G)
  (e:MulAut G≃*Qcd G×QE (MulAut G)):Qk (Qcd G):=by
 refine⟨Qfn,?_⟩
 intro a
 let π:=(DB _ _).comp e.toMonoidHom
 have hp:Av π:=by
  intro k
  exact⟨e.symm (k,1),Aj EU (e.apply_symm_apply _)⟩
 let b:MulAut (MulAut G):=
  (e.trans (BN a (BL _))).trans e.symm
 have he (x):π (b x)=a (π x):=by
  change (e (e.symm (a (e x).1,(e x).2))).1=a (e x).1
  rw[e.apply_symm_apply]
 obtain⟨k,hk⟩:=Qgz (PG.NilReduction.Qe9 hc) π hp Qfn b
 refine⟨k,Ay fun y=>?_⟩
 obtain⟨x,rfl⟩:=hp y
 exact(hk x).symm.trans (he x)
end
end NdA
theorem QdJ (G:Type) [Group G] (hG:Qi G) (hnil: ¬Ao G)
  (hnd: ∀(K N:Type) [Group K] [Group N], ¬QaM G K N):False:=by
 obtain⟨n,hn,⟨e⟩⟩:=hG.2.2
 obtain⟨m,rfl⟩:=CN (show n≠0 by omega)
 have h:=PG.NilReduction.QN hG m
 let _:=NdA.levelGroup G m
 have:=h.1
 change MulAut (PG.NilReduction.Qf G m)≃*G at e
 obtain⟨a⟩:=NdA.Qie h
 exact hnd _ _ ⟨⟨e.symm.trans a⟩,NdA.QiN h a,NdA.QgX⟩
theorem Qj0 (G:Type) [Group G] (hG:Qi G): ¬IsPGroup 2 G:=
 fun h=>PG.Qjr 2 G Es hG h
theorem QjU (p:ℕ) (G:Type) [Group G] (hp:p.Prime) (_hp2:p≠2) (hG:Qi G):
  ¬IsPGroup p G:=
 fun h=>PG.Qjr p G hp hG h
theorem Qjj (G K N:Type) [Group G] [Group K] [Group N] (hG:Qi G) (hd:QaM G K N)
  (heven:Even (Aa (Abelianization K))):False:=by
 obtain⟨p,H,_,hp,hp2,hH,hP⟩:=Qfq G K N hG hd heven
 exact QjU p H hp hp2 hH hP
theorem QjL:
  ¬(∃(G:Type) (_:Group G) (_:Finite G),
   IsEmpty (MulAut G≃*G)∧
   ∃n:ℕ,2≤n∧
    letI:=(tower G n).2
    Nonempty ((tower G n).1≃*G)):=by
 rintro⟨G,_,hfin,hemp,hn⟩
 have hc:Qi G:=⟨hfin,hemp,hn⟩
 by_cases hpg: ∃p:ℕ,p.Prime∧IsPGroup p G
 ·obtain⟨p,hp,hP⟩:=hpg
  exact PG.Qjr p G hp hc hP
 have hnp: ∀p:ℕ,p.Prime→ ¬IsPGroup p G:=fun p hp hP=>hpg ⟨p,hp,hP⟩
 by_cases hnil:Ao G
 ·obtain⟨p,H,_,hp,hH,hP⟩:=QjM G hc hnil hnp
  exact PG.Qjr p H hp hH hP
 by_cases hds: ∃(K N:Type) (_:Group K) (_:Group N),QaM G K N
 ·obtain⟨K,N,_,_,hd⟩:=hds
  rcases Nat.even_or_odd (Aa (Abelianization K)) with he|ho
  ·exact Qjj G K N hc hd he
  ·obtain⟨p,H,_,hp,hH,hP⟩:=Qir G K N hc hd ho
   exact PG.Qjr p H hp hH hP
 ·exact QdJ G hc hnil fun K N _ _ hd=>hds ⟨K,N,inferInstance,inferInstance,hd⟩
end MO27861Skel
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27861.main) :=
 MO27861Skel.QjL
