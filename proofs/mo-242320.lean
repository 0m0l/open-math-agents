import OMAStatements.S_mo_242320
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.Smooth.IntegralClosure
open AlgEquiv renaming ofBijective → Bw,quotientBot → BB,ofAlgHom → C8
open AlgHom renaming congr_fun → Ch,ext → D0
open Algebra renaming FormallySmooth → aF,EssFiniteType → aE,FormallyEtale → Be,subset_adjoin → Bo,smul_def → i2,Smooth → aS,trdeg → CL
open Algebra.FormallySmooth renaming iff_injective_cotangentComplexBaseChange → A0,of_equiv → Am,comp → aC
open Algebra.IsIntegral renaming isIntegral → As
open Algebra.TensorProduct renaming includeLeftRingHom → Aa,tmul_mul_tmul → Af,rightAlgebra → Ag,lift → k9
open AlgebraicGeometry renaming IsClosedImmersion → cI
open AlgebraicGeometry.Proj renaming basicOpenIsoAway → Bd
open AlgebraicGeometry.Spec renaming map_comp → k5,map → k4
open CategoryTheory.Category renaming assoc → cL
open CategoryTheory.Limits.pullback renaming fst → CO,snd → cQ
open Classical renaming byContradiction → eB,choose_spec → eS,choose → eC
open CommRingCat renaming ofHom → cH
open Derivation renaming map_algebraMap → AH,leibniz → BT
open Fin renaming succAbove_right_injective → Au,succAbove_ne → Cn,sum_univ_two → Co
open Finset renaming card_filter_add_card_filter_not → i3,eq_empty_of_forall_notMem → Ai,card_union_of_disjoint → At,filter_congr_decidable → Av,card_le_card_of_injOn → sJ,mem_insert_of_mem → f6,card_erase_of_mem → AP,mem_of_mem_filter → AR,mem_antidiagonal → AU,mem_of_mem_erase → B0,card_biUnion_le → sK,sum_add_distrib → B4,mem_insert_self → f5,sum_sub_distrib → B6,mem_union_right → B7,mem_union_left → Bf,sum_range_succ → Bi,mul_prod_erase → Bn,disjoint_left → d9,sum_eq_single → Bt,single_le_sum → Bu,card_union_le → Bv,mem_singleton → Bx,filter_subset → By,card_le_card → sL,induction_on → BE,card_product → BH,antidiagonal → BK,mem_powerset → BL,notMem_erase → BM,card_le_univ → BO,mem_biUnion → d0,mem_product → b6,sum_eq_zero → sZ,subset_univ → g7,prod_insert → BV,mem_filter → a2,prod_congr → sP,sum_le_sum → sN,sum_nonneg → sG,mem_attach → C0,sum_attach → C3,sum_subset → Ca,card_empty → Cd,sum_insert → Ce,mem_range → e4,mem_image → i9,sum_congr → sC,card_univ → e7,sum_const → Ck,mem_erase → Cp,mem_sdiff → Cs,mem_univ → sV,smul_sum → Cu,card_bij → Cv,sum_comm → Cw,mul_sum → f9,sum_mul → CA,mem_Ico → CC,min'_le → CE,mem_map → CF,le_sup → g1,sup_le → CK,range → sA,univ → sU,Ico → D1
open Finsupp renaming prod_of_support_subset → i6,equivFunOnFinite → AM,sum_single_index → AQ,mem_support_iff → dS,single_eq_of_ne → AW,mapDomain_apply → B1,weight_apply → dW,sum_fintype → BG,add_apply → C7,single → dG,degree → e0,sum → dM
open Fintype renaming linearIndependent_iff → e5,card_subtype → fS,one_lt_card → fL,card_congr → BX,card_prod → C1,ofFinite → fO,card_fin → i1,card_pos → Cg,piFinset → Cl,card_coe → Cm,card → fC
open Function renaming Surjective → gS,Injective → gI,Bijective → gB
open HomogeneousLocalization renaming fromZeroRingHom → Ab,val_injective → oV,awayMap_mk → oK,val_zero → oZ,awayMap → oW,val_mul → oU,val_one → oO,val_add → oD,mapId → Aw,Away → oA
open HomogeneousLocalization.Away renaming mk_surjective → oS,mk → oM
open Ideal renaming finite_minimalPrimes_of_isNoetherianRing → A5,height_add_one_le_of_lt_of_isPrime → A9,map_isPrime_of_surjective → iP,mem_map_iff_of_surjective → iO,span_singleton_le_iff_mem → Al,comap_map_of_surjective → iC,exists_minimalPrimes_le → iV,toCotangent_surjective → b4,eq_top_of_isUnit_mem → iE,toCotangent_eq_zero → b5,map_le_iff_le_comap → AL,mem_span_singleton → b8,exists_le_maximal → iX,mem_map_of_mem → iM,eq_top_iff_one → BC,mul_mem_right → iR,mem_sup_right → iW,quotEquivOfEq → BQ,mul_mem_left → iF,subset_span → iB,mul_mem_mul → iU,pow_le_self → e6,isPrime_bot → C2,pow_mem_pow → C9,map_span → CH,span_le → d7,add_mem → iA,sum_mem → iN,mem_bot → CM,IsPrime → CN,mk_ker → qK,span → iS
open Ideal.Quotient renaming maximal_of_isField → Ah,subsingleton_iff → b9,eq_zero_iff_mem → a3,nontrivial_iff → g8,mk_surjective → qS,isDomain → qD,factor → Bq,liftₐ → Br,field → g5,lift → b1,mkₐ → qA,eq → d5,mk → qM
open IsFractionRing renaming injective → AN
open IsLocalRing renaming residue_eq_zero_iff → lZ,notMem_maximalIdeal → Aj,residue_surjective → An,residue → lR,CotangentSpace → cS,maximalIdeal → mI,ResidueField → rF
open IsLocalization renaming map_eq_zero_iff → jZ,mk'_surjective → Ap,lift_mk'_spec → jL,mk'_spec' → jK,map_units → jW,lift_eq → jF,lift → a7,mk' → jM
open IsLocalization.AtPrime renaming to_map_mem_maximal_iff → A6,isUnit_mk'_iff → i5
open IsLocalization.Away renaming mul_invSelf → jV,invSelf → jI,lift_eq → f7,lift → f8
open IsScalarTower renaming of_algebraMap_eq → f0,algebraMap_smul → Aq,toAlgHom → aT
open KaehlerDifferential renaming span_range_map_derivation_of_isLocalization → A1,tensorKaehlerEquivOfFormallyEtale → g9,cotangentComplexBaseChange_tmul → A2,cotangentComplexBaseChange → A4,map_D → AG,map → l1,D → kD
open LinearMap renaming finrank_le_finrank_of_injective → A7,finrank_range_add_finrank_ker → Ac,range_eq_top → Bb,ker_eq_bot → Bz,mem_ker → Cb,ker → CJ
open List renaming get_mem → CR
open Localization renaming mk_eq_mk' → lE,AtPrime → lP,Away → lA,mk → lM
open Module renaming finrank_eq_card_basis → Ax,card_eq_pow_finrank → Az,finite_of_finite → g2,finrank_pos → BW,finrank → mK,Finite → mF,Basis → mB,Free → mE
open Module.Finite renaming of_basis → Ba,equiv → BN
open MvPolynomial renaming trdeg_of_isDomain → Ao,support_nonempty → Ar,gradedAlgebra → a8,induction_on → AE,mem_restrictTotalDegree → rM,algHom_ext → AX,homogeneousSubmodule → Bs,restrictTotalDegree → rD,map → Cf,mem_support_iff → b2,isHomogeneous_X → Ct,X → CI,monomial → mO
open Nat renaming card_eq_fintype_card → nF,eq_zero_of_le_zero → B9,pow_le_pow_right → g4,mul_le_mul_right → BA,mul_le_mul_left → BD,card_coe_set_eq → BF,pow_le_pow_left → BI,div_le_div_left → BJ,sub_add_cancel → BU,lt_succ_of_le → g3,succ_le_of_lt → C6,le_of_lt_succ → Cc,lt_succ_iff → g6,cast_nonneg → nP,mul_div_le → CD,add_le_add → CG,factorial → nK,cast_sub → CP,succ_pos → CQ,cast_one → CS,cast_mul → CT,one_pos → nO,zero_le → CV,le_succ → CW,cast_le → CY,card → nC
open Polynomial renaming natDegree_sub_eq_left_of_natDegree_lt → A3,natDegree_le_iff_coeff_eq_zero → a6,coeff_eq_zero_of_natDegree_lt → A8,leadingCoeff_ne_zero → Ak,finsetSum_coeff → d6,natDegree_X_pow → AD,SplittingField → AF,eval_finsetSum → AI,coeff_monomial → AJ,aeval_monomial → AK,natDegree_pow → AO,coeff_C_mul → e8,coeff_X_pow → e9,coeff_zero → Bl,eval_mul → pM,eval_pow → pW,eval_sub → pS,eval_C → pK,eval_X → pV,aeval → pA,map_X → Cr,C → pC,X → pX
open Prod renaming snd → D2
open RingEquiv renaming apply_symm_apply → rE,symm_apply_apply → rY,ofBijective → Bm
open RingHom renaming ker_eq_comap_bot → rK,congr_fun → rG,ker → rH,ext → CZ
open Set renaming ncard_eq_toFinset_card → i4,singleton_subset_iff → i7,mem_singleton_iff → Bp,image_singleton → BP,range → tR
open Set.Finite renaming mem_toFinset → b3
open Submodule renaming mul_induction_on → AA,span_induction → d8,subset_span → uB,smul_mem → uM,zero_mem → uZ,sum_mem → uN,add_mem → uA,mem_top → C4,mem_sup → C5,liftQ → Cx,span → uS
open Submodule.Quotient renaming mk_surjective → uR,mk_eq_zero → uK,mk_zero → AC,mk → Bc
open Submonoid renaming powers → a5
open Subsingleton renaming elim → f3
open Subtype renaming ext → eU,val → CU
open TensorProduct renaming induction_on → AB,smul_tmul' → a9,tmul_smul → b0,zero_tmul → AV,tmul_add → B5,tmul_sum → B8
private abbrev MP:=MvPolynomial
private abbrev pY:=Polynomial
universe u
namespace N1
open scoped BigOperators
open MvPolynomial
private def z0I {n:ℕ} (a:Fin n →₀ ℕ):ℕ ×ₗ Lex (Fin n→ℕ):=toLex (a.sum (fun _ e=>e),toLex (fun i=>a i))
private lemma z13 (n:ℕ):gI (@z0I n):=by
 intro a b h
 have h2:(fun i=>a i)=(fun i=>b i):=congrArg (ofLex ∘ D2 ∘ ofLex) h
 ext i
 exact congrFun h2 i
private def yv {n:ℕ} (a b:Fin n →₀ ℕ):Prop:=z0I a < z0I b
private lemma z0S {n:ℕ} (a:Fin n →₀ ℕ) : ¬yv a a:=lt_irrefl (z0I a)
private lemma z1a {n:ℕ} {a b c:Fin n →₀ ℕ}
  (hab:yv a b) (hbc:yv b c):yv a c :=
 lt_trans hab hbc
private lemma z0H {n:ℕ} (a b:Fin n →₀ ℕ):yv a b∨a=b∨yv b a:=by
 rcases lt_trichotomy (z0I a) (z0I b) with h | h | h
 ·exact Or.inl h
 ·exact Or.inr (Or.inl (z13 n h))
 ·exact Or.inr (Or.inr h)
private def zl {n:ℕ} (a:Fin n →₀ ℕ):ℕ:=a.sum (fun _ e=>e)
private lemma yf {n:ℕ} (a:Fin n →₀ ℕ):zl a = ∑ i:Fin n,a i:=by
 simp[zl,BG]
private lemma yg {n:ℕ} (a b:Fin n →₀ ℕ):zl (a+b)=zl a+zl b:=by
 simp[yf,B4]
private lemma z0A {n:ℕ} {a b:Fin n →₀ ℕ}
  (h:yv a b):zl a≤zl b:=by
 rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1,_⟩
 ·exact Nat.le_of_lt h1
 ·exact le_of_eq h1
private lemma z1o {n:ℕ} {a b:Fin n →₀ ℕ} (c:Fin n →₀ ℕ)
  (h:yv a b):yv (c+a) (c+b):=by
 rw[yv,Prod.Lex.lt_iff] at h ⊢
 rcases h with hdeg | ⟨hdeg,hlex⟩
 ·left
  change zl (c+a) < zl (c+b)
  rw[yg,yg]
  exact Nat.add_lt_add_left hdeg _
 ·right
  refine⟨?_,?_⟩
  ·change zl (c+a)=zl (c+b)
   rw[yg,yg]
   exact congrArg (zl c + ·) hdeg
  ·obtain⟨j,hj,hlt⟩:=hlex
   exact⟨j,fun i hi=>by
    exact congrArg (c i + ·) (hj i hi), by
    exact Nat.add_lt_add_left hlt (c j)⟩
private lemma z1O (n:ℕ):WellFounded (@yv n):=InvImage.wf z0I (WellFounded.prod_lex Nat.lt_wfRel.wf wellFounded_lt)
private lemma yj {n:ℕ} (s:Finset (Fin n →₀ ℕ)) (hs:s.Nonempty) : ∃a∈s,∀b∈s,b≠a→yv b a:=by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact⟨a,Finset.mem_singleton_self a,fun b hb hba =>
      False.elim (hba (Bx.mp hb))⟩
  | cons a s has _ ih =>
    obtain⟨m,hms,hm⟩:=ih
    rcases z0H a m with ham | rfl | hma
    · refine⟨m,Finset.mem_cons_of_mem hms,fun b hb hbm=>?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · exact ham
      · exact hm b hbs hbm
    · exact False.elim (has hms)
    · refine⟨a,Finset.mem_cons_self a s,fun b hb hba=>?_⟩
      rcases Finset.mem_cons.mp hb with rfl | hbs
      · exact False.elim (hba rfl)
      · rcases eq_or_ne b m with rfl | hbm
        · exact hma
        · exact z1a (hm b hbs hbm) hma
private noncomputable def za {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} (hf:f≠0):Fin n →₀ ℕ :=
 eC (yj f.support (Ar.mpr hf))
private lemma zO {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} (hf:f≠0):za hf∈f.support :=
 (eS (yj f.support (Ar.mpr hf))).1
private lemma yh {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} (hf:f≠0) {b:Fin n →₀ ℕ}
  (hb:b∈f.support) (hba:b≠za hf):yv b (za hf) :=
 (eS (yj f.support (Ar.mpr hf))).2
  b hb hba
private lemma z1b {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} (hf:f≠0) :
  zl (za hf)=f.totalDegree:=by
 apply le_antisymm
 ·exact g1 (f:=zl) (zO hf)
 ·apply CK
  intro b hb
  rcases eq_or_ne b (za hf) with rfl | hne
  ·exact le_rfl
  ·exact z0A (yh hf hb hne)
private lemma zY {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} (hf:f≠0) (c:Fin n →₀ ℕ) {r:k} (hr:r≠0) :
  mO c r*f≠0:=by
 intro h
 have hc:coeff (c+za hf) (mO c r*f)=0:=by rw[h,coeff_zero]
 rw[coeff_monomial_mul] at hc
 exact mul_ne_zero hr (b2.mp (zO hf)) hc
private lemma z0o {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} (hf:f≠0) (c:Fin n →₀ ℕ) {r:k} (hr:r≠0) :
  za (zY hf c hr)=c+za hf:=by
 set hg:=zY hf c hr
 have hmem:c+za hf∈(mO c r*f).support:=by
  rw[b2,coeff_monomial_mul]
  exact mul_ne_zero hr (b2.mp (zO hf))
 by_contra hne
 have h1:yv (c+za hf) (za hg):=yh hg hmem (Ne.symm hne)
 have hlg:coeff (za hg) (mO c r*f)≠0:=b2.mp (zO hg)
 have hle:c≤za hg:=by
  by_contra hnot
  apply hlg
  rw[coeff_mul]
  refine sZ fun uv huv=>?_
  by_cases huc:uv.1=c
  ·exfalso;apply hnot
   rw[←AU.mp huv,huc]
   exact le_self_add
  ·simp[coeff_monomial,Ne.symm huc]
 have hbf:za hg - c∈f.support:=by
  rw[b2]
  intro hz
  apply hlg
  have hc:coeff (c+(za hg - c)) (mO c r*f)=r*coeff (za hg - c) f:=coeff_monomial_mul (za hg - c) c r f
  rw[add_tsub_cancel_of_le hle,hz,mul_zero] at hc
  exact hc
 rw[←add_tsub_cancel_of_le hle] at h1
 rcases eq_or_ne (za hg - c) (za hf) with heq | hbne
 ·rw[heq] at h1;exact z0S _ h1
 ·exact z0S _ (z1a h1 (z1o c (yh hf hbf hbne)))
private def z05 {k:Type u} [Field k] {n:ℕ} (I:Ideal (MP (Fin n) k)):Set (Fin n →₀ ℕ) :=
 {a | ∃(f:MP (Fin n) k) (hf:f≠0),f∈I∧za hf=a}
private lemma yS {k:Type u} [Field k] {n:ℕ}
  (I:Ideal (MP (Fin n) k)) ⦃a b:Fin n →₀ ℕ⦄
  (ha:a∈z05 I) (hab:a≤b):b∈z05 I:=by
 obtain⟨f,hf,hfI,rfl⟩:=ha
 refine⟨mO (b - za hf) 1*f,zY hf (b - za hf) one_ne_zero,I.mul_mem_left _ hfI,?_⟩
 rw[z0o hf (b - za hf) one_ne_zero,tsub_add_cancel_of_le hab]
private noncomputable def quotDim {k:Type u} [Field k] {n:ℕ}
  (I:Ideal (MP (Fin n) k)) (M:ℕ):ℕ :=
 mK k
  (rD (Fin n) k M⧸(I.restrictScalars k).comap (rD (Fin n) k M).subtype)
private noncomputable def zc (n M:ℕ):Finset (Fin n →₀ ℕ):=((Cl fun _:Fin n=>sA (M+1)).filter
  (fun f=>∑ i,f i≤M)).map
  ⟨AM.symm,AM.symm.injective⟩
private lemma z9 {n M:ℕ} (a:Fin n →₀ ℕ):a∈zc n M↔zl a≤M:=by
 simp only[zc,CF,Function.Embedding.coeFn_mk,a2,Fintype.mem_piFinset,e4,yf]
 constructor
 ·rintro⟨f,⟨_,hsum⟩,rfl⟩
  simpa using hsum
 ·intro hsum
  refine⟨fun i=>a i,⟨fun i=>g3
   ((Bu (fun _ _=>CV _) (sV i)).trans hsum),
   hsum⟩,?_⟩
  ext i;simp
private lemma z0X (n M:ℕ):(zc n M).card=Nat.choose (M+n) n:=by
  induction n generalizing M with
  | zero =>
    rw[Nat.add_zero,Nat.choose_zero_right]
    have:zc 0 M={0}:=by
      ext a
      simp[z9,yf,f3 a 0]
    rw[this,Finset.card_singleton]
  | succ n ih =>
    have hbij:(zc (n+1) M).card = ∑ j∈sA (M+1),(zc n (M - j)).card:=by
      rw[←Finset.card_sigma]
      refine Cv (fun a _ =>
        ⟨a 0,AM.symm (fun i:Fin n=>a i.succ)⟩) ?_ ?_ ?_
      · intro a ha
        rw[z9,yf,Fin.sum_univ_succ] at ha
        simp only[Finset.mem_sigma,e4,z9,yf]
        exact⟨g3 (le_trans (Nat.le_add_right _ _) ha), by
          simpa using Nat.le_sub_of_add_le' ha⟩
      · intro a₁ _ a₂ _ h
        have h0:a₁ 0=a₂ 0:=congrArg Sigma.fst h
        have hs:(AM.symm (fun i:Fin n=>a₁ i.succ):Fin n →₀ ℕ)=AM.symm (fun i:Fin n=>a₂ i.succ):=by
          simpa[h0] using h
        ext i
        refine Fin.cases h0 (fun j=>?_) i
        exact congrFun (congrArg AM hs) j
      · rintro⟨j,b⟩ hjb
        simp only[Finset.mem_sigma,e4,z9,yf] at hjb
        let a:Fin (n+1) →₀ ℕ:=AM.symm (Fin.cases j (fun i=>b i))
        refine⟨a,?_,?_⟩
        · rw[z9,yf,Fin.sum_univ_succ]
          have hj:j≤M:=g6.mp hjb.1
          simpa[a] using Nat.add_le_of_le_sub' hj hjb.2
        · ext
          · simp[a]
          · simp[a]
    rw[hbij]
    simp_rw [ih]
    clear ih hbij
    induction M with
    | zero=>simp
    | succ M ihM =>
      rw[Finset.sum_range_succ']
      simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      rw[ihM]
      have h0:M+1+(n+1)=(M+n+1)+1:=by omega
      have h1:M+1+n=M+n+1:=by omega
      have h2:M+(n+1)=M+n+1:=by omega
      rw[h0,h1,h2,Nat.choose_succ_succ (M+n+1) n,add_comm]
private lemma zI {k:Type u} [Field k] {n M:ℕ}
  {a:Fin n →₀ ℕ} (r:k) (ha:zl a≤M) :
  mO a r∈rD (Fin n) k M:=by
 rw[rM]
 exact(totalDegree_monomial_le (s:=a) r).trans (by simpa[zl,dM] using ha)
private lemma z0G {k:Type u} [Field k] {n:ℕ}
    (I:Ideal (MP (Fin n) k)) (M:ℕ) [DecidablePred (· ∉ z05 I)] :
    quotDim I M=((zc n M).filter (fun a=>a∉z05 I)).card:=by
  classical
  let S:=(zc n M).filter (fun a=>a∉z05 I)
  let V:=rD (Fin n) k M
  let W:=(I.restrictScalars k).comap V.subtype
  let v:S→V⧸W:=fun a =>
    Bc ⟨mO a.1 (1:k),zI 1 ((z9 a.1).mp (AR a.1 a.2))⟩
  have hli:LinearIndependent k v:=by
    rw[e5]
    intro c hc
    by_contra hnot
    push Not at hnot
    obtain⟨a₀,ha₀⟩:=hnot
    let f:MP (Fin n) k:=∑ a:S,mO a.1 (c a)
    have x2 : ∀b:Fin n →₀ ℕ,coeff b f=if hb:b∈S then c ⟨b,hb⟩ else 0:=by
      intro b
      simp only[f,coeff_sum,coeff_monomial]
      split_ifs with hb
      · rw[Bt (⟨b,hb⟩:S)]
        · simp
        · intro x _ hxb
          exact if_neg (fun (h:x.1=b)=>hxb (eU h))
        · intro h;exact False.elim (h (sV _))
      · refine sZ fun x _=>?_
        exact if_neg (fun (h:x.1=b)=>hb (h▸x.2))
    have x4:f≠0:=by
      intro h0
      have:=x2 a₀.1
      rw[h0,coeff_zero,dif_pos a₀.2] at this
      exact ha₀ this.symm
    have hfV:f∈V:=uN V fun a _ =>
      zI (c a) ((z9 a.1).mp (AR a.1 a.2))
    have hfI:f∈I:=by
      have hsum:(∑ a:S,c a • v a)=Bc (p:=W) ⟨f,hfV⟩:=by
        have hmk : ∀a:S,c a • v a=W.mkQ (c a • ⟨mO a.1 (1:k),zI 1 ((z9 a.1).mp (AR a.1 a.2))⟩):=fun _=>rfl
        simp_rw [hmk,←map_sum]
        refine congrArg W.mkQ (eU ?_)
        simp[f,smul_monomial]
      rw[hc] at hsum
      exact(uK W).mp hsum.symm
    have hlm:za x4∈S:=by
      have hms:=b2.mp (zO x4)
      rw[x2] at hms
      by_contra hns
      rw[dif_neg hns] at hms
      exact hms rfl
    exact(a2.mp hlm).2 ⟨f,x4,hfI,rfl⟩
  have hsp:uS k (tR v) = ⊤:=by
    have x7 : ∀(a:Fin n →₀ ℕ) (f:MP (Fin n) k) (hf0:f≠0)
        (hfV:f∈V),za hf0=a →
        Bc (p:=W) ⟨f,hfV⟩∈uS k (tR v):=by
      intro a
      induction a using (z1O n).induction with
      | h a ih =>
        intro f hf0 hfV ha
        have hfM:f.totalDegree≤M:=(@rM (Fin n) k _ _ _).mp hfV
        have x1:zl a≤M:=by rw[←ha,z1b hf0];exact hfM
        by_cases haI:a∈z05 I
        · obtain⟨g,hg0,hgI,hlg⟩:=haI
          let r:k:=coeff a f / coeff a g
          have hcg:coeff a g≠0:=by rw[←hlg];exact b2.mp (zO hg0)
          let f':MP (Fin n) k:=f - C r*g
          have hgM:(C r*g).totalDegree≤M:=by
            refine(totalDegree_mul _ _).trans ?_
            rw[totalDegree_C,zero_add,←z1b hg0,hlg]
            exact x1
          have x0:f'∈V:=(@rM (Fin n) k _ _ _).mpr
            ((totalDegree_sub f (C r*g)).trans (max_le hfM hgM))
          have x5:(Bc (p:=W) ⟨f,hfV⟩:V⧸W)=Bc ⟨f',x0⟩:=by
            rw[Submodule.Quotient.eq]
            change f - f'∈I
            rw[sub_sub_cancel]
            exact I.mul_mem_left _ hgI
          rw[x5]
          by_cases hf'0:f'=0
          · have hz:(⟨f',x0⟩:V)=0:=eU hf'0
            rw[hz,AC]
            exact uZ _
          · have hlt:yv (za hf'0) a:=by
              have hmem:za hf'0∈f'.support:=zO hf'0
              have hne:za hf'0≠a:=by
                intro heq
                apply b2.mp hmem
                rw[heq];simp[f',coeff_C_mul,r,div_mul_cancel₀ _ hcg]
              have x6:coeff (za hf'0) f≠0∨coeff (za hf'0) (C r*g)≠0:=by
                by_contra hall;push Not at hall
                apply b2.mp hmem
                simp[f',hall.1,hall.2]
              rcases x6 with h1 | h2
              · rw[←ha];exact yh hf0 (b2.mpr h1) (ha▸hne)
              · rw[coeff_C_mul] at h2
                rw[←hlg]
                exact yh hg0 (b2.mpr (right_ne_zero_of_mul h2)) (hlg▸hne)
            exact ih (za hf'0) hlt f' hf'0 x0 rfl
        · have haS:a∈S:=a2.mpr ⟨(z9 a).mpr x1,haI⟩
          let r:k:=coeff a f
          let f':MP (Fin n) k:=f - mO a r
          have x0:f'∈V:=(@rM (Fin n) k _ _ _).mpr
            ((totalDegree_sub f (mO a r)).trans
              (max_le hfM ((@rM (Fin n) k _ _ _).mp (zI r x1))))
          have x3:(Bc (p:=W) ⟨f,hfV⟩:V⧸W)=r • v ⟨a,haS⟩+Bc ⟨f',x0⟩:=by
            simp only[v,←Submodule.Quotient.mk_smul,←Submodule.Quotient.mk_add]
            congr 1;ext1
            simp[f',smul_monomial]
          rw[x3]
          refine uA _
            (uM _ r (uB ⟨⟨a,haS⟩,rfl⟩)) ?_
          by_cases hf'0:f'=0
          · have hz:(⟨f',x0⟩:V)=0:=eU hf'0
            rw[hz,AC]
            exact uZ _
          · have hlt:yv (za hf'0) a:=by
              have hmem:za hf'0∈f'.support:=zO hf'0
              have hne:za hf'0≠a:=by
                intro heq
                apply b2.mp hmem
                rw[heq];simp[f',r]
              have hcf:coeff (za hf'0) f≠0:=by
                intro hz
                apply b2.mp hmem
                simp[f',hz,coeff_monomial,Ne.symm hne]
              rw[←ha];exact yh hf0 (b2.mpr hcf) (ha▸hne)
            exact ih (za hf'0) hlt f' hf'0 x0 rfl
    rw[eq_top_iff]
    rintro q -
    obtain⟨⟨f,hfV⟩,rfl⟩:=uR W q
    by_cases hf0:f=0
    · have hz:(⟨f,hfV⟩:V)=0:=eU hf0
      rw[hz,AC]
      exact uZ _
    · exact x7 (za hf0) f hf0 hfV rfl
  let hb:=Module.Basis.mk hli hsp.ge
  change mK k (V⧸W)=S.card
  rw[Ax hb,Cm]
private lemma yk {n:ℕ} (U:Set (Fin n →₀ ℕ))
  (_hup : ∀ ⦃a b⦄,a∈U→a≤b→b∈U) :
  ∃G:Finset (Fin n →₀ ℕ),(↑G:Set (Fin n →₀ ℕ))⊆U ∧ ∀b∈U,∃a∈G,a≤b:=by
 classical
 let U':Set (Fin n→ℕ):=(fun a:Fin n →₀ ℕ=>(a:Fin n→ℕ)) '' U
 have hpwo:U'.IsPWO:=Set.isPWO_of_wellQuasiOrderedLE U'
 let Mset:Set (Fin n→ℕ) := {x | Minimal (· ∈ U') x}
 have hfin:Mset.Finite:=by
  by_contra hinf
  let g:ℕ ↪ Mset:=Set.Infinite.natEmbedding Mset hinf
  obtain⟨m,m',hlt,hle⟩:=hpwo (fun i=>⟨(g i).1,(g i).2.prop⟩)
  exact(Nat.ne_of_lt hlt) (g.injective (eU ((g m').2.eq_of_le (g m).2.prop hle)))
 let G:Finset (Fin n →₀ ℕ):=hfin.toFinset.map ⟨AM.symm,AM.symm.injective⟩
 refine⟨G,?_,?_⟩
 ·intro a ha
  obtain⟨f,hf,rfl⟩:=CF.mp ha
  have hfM:Minimal (· ∈ U') f:=hfin.mem_toFinset.mp hf
  obtain⟨a',ha'U,ha'f⟩:=hfM.prop
  have heq:AM.symm f=a':=by
   ext i;simpa using (congrFun ha'f i).symm
  exact heq▸ha'U
 ·intro b hb
  obtain⟨f,hfb,hfmin⟩:=hpwo.exists_le_minimal ⟨b,hb,rfl⟩
  refine⟨AM.symm f,CF.mpr ⟨f,hfin.mem_toFinset.mpr hfmin,rfl⟩,fun i=>by simpa using hfb i⟩
private lemma z1q {n:ℕ} (c:Fin n →₀ ℕ) {M:ℕ}
  (hM:zl c≤M) :
  ((zc n M).filter (fun a=>c≤a)).card=Nat.choose (M - zl c+n) n:=by
 rw[←z0X n (M - zl c)]
 refine Cv (fun a _=>a - c) ?_ ?_ ?_
 ·intro a ha
  simp only[a2,z9] at ha
  rw[z9]
  have:zl a=zl (a - c)+zl c:=by
   rw[←yg,tsub_add_cancel_of_le ha.2]
  omega
 ·intro a₁ h₁ a₂ h₂ heq
  simp only[a2] at h₁ h₂
  rw[←tsub_add_cancel_of_le h₁.2,←tsub_add_cancel_of_le h₂.2,heq]
 ·intro b hb
  rw[z9] at hb
  refine⟨b+c,?_,add_tsub_cancel_right b c⟩
  simp only[a2,z9,yg]
  exact⟨by omega,le_add_left le_rfl⟩
private theorem y8 {k:Type u} [Field k] {n:ℕ}
  (I:Ideal (MP (Fin n) k)) :
  ∃(Q:pY ℚ) (M₀:ℕ),Q.natDegree≤n ∧ ∀M≥M₀,(quotDim I M:ℚ)=Q.eval (M:ℚ):=by
 classical
 obtain⟨G,hGU,hgen⟩:=yk (z05 I) (yS I)
 let x0:Finset (Fin n →₀ ℕ)→(Fin n →₀ ℕ):=fun T=>T.sup id
 let M₀:ℕ:=G.powerset.sup (fun T=>zl (x0 T))
 let Q:pY ℚ:=∑ T∈G.powerset,(-1:ℚ)^T.card • Polynomial.preHilbertPoly ℚ n (zl (x0 T))
 refine⟨Q,M₀,?_,?_⟩
 ·refine(Polynomial.natDegree_sum_le _ _).trans ?_
  apply CK
  intro T _
  refine(Polynomial.natDegree_smul_le _ _).trans ?_
  rw[Polynomial.natDegree_preHilbertPoly]
 ·intro M hM
  rw[@z0G k _ n I M (Classical.decPred _)]
  have x3:(zc n M).filter (fun a=>a∉z05 I)=(zc n M).filter (fun a=>∀g∈G,¬g≤a):=by
   refine Finset.filter_congr fun a _=>?_
   exact⟨fun hna g hg hga=>hna (yS I (hGU hg) hga),fun hall ha=>let ⟨g,hg,hga⟩:=hgen a ha;hall g hg hga⟩
  have hfc:(@Finset.filter _ (· ∉ z05 I) (Classical.decPred _) (zc n M)).card=((zc n M).filter (fun a=>∀g∈G,¬g≤a)).card:=by congr 1;ext a;simp only[a2];exact and_congr_right fun _=>⟨fun hna g hg hga=>hna (yS I (hGU hg) hga),fun hall ha=>let ⟨g,hg,hga⟩:=hgen a ha;hall g hg hga⟩
  rw[hfc];clear x3
  have hie:(((zc n M).filter (fun a=>∀g∈G,¬g≤a)).card:ℚ) = ∑ T∈G.powerset,(-1:ℚ)^T.card*(((zc n M).filter (fun a=>x0 T≤a)).card:ℚ):=by
   have h1 : ∀a:Fin n →₀ ℕ,(if ∀g∈G,¬g≤a then (1:ℚ) else 0) = ∑ T∈G.powerset,(-1:ℚ)^T.card*(if x0 T≤a then 1 else 0):=by
    intro a
    let Ga:Finset (Fin n →₀ ℕ):=G.filter (fun g=>g≤a)
    have x4 : ∀T∈G.powerset,x0 T≤a↔T∈Ga.powerset:=by
     intro T hT
     simp only[x0,Finset.sup_le_iff,id_eq,BL,Ga,Finset.subset_iff,a2]
     exact⟨fun h g hg=>⟨BL.mp hT hg,h g hg⟩,fun h g hg=>(h hg).2⟩
    have hsum:(∑ T∈G.powerset,(-1:ℚ)^T.card*(if x0 T≤a then 1 else 0)) = ∑ T∈Ga.powerset,(-1:ℚ)^T.card:=by
     rw[←Ca (Finset.powerset_mono.mpr (By (fun g=>g≤a) G))]
     ·refine sC rfl fun T hT=>?_
      have hle:x0 T≤a:=(x4 T (Finset.powerset_mono.mpr (By (fun g=>g≤a) G) hT)).mpr hT
      simp[hle]
     ·intro T hT hnT
      have x5 : ¬x0 T≤a:=fun h=>hnT ((x4 T hT).mp h)
      simp[x5]
    rw[hsum]
    by_cases hGa:Ga = ∅
    ·have hall : ∀g∈G,¬g≤a:=fun g hg hga=>by
      have:g∈Ga:=a2.mpr ⟨hg,hga⟩
      simp[hGa] at this
     rw[if_pos hall,hGa];simp
    ·obtain⟨g,hg⟩:=Finset.nonempty_iff_ne_empty.mpr hGa
     obtain⟨hgG,hga⟩:=a2.mp hg
     have : ¬ ∀g∈G,¬g≤a:=fun h=>h g hgG hga
     rw[if_neg this]
     have x1:Ga.powerset=(Ga.erase g).powerset ∪ (Ga.erase g).powerset.image (insert g):=by
      ext T;simp only[BL,Finset.mem_union,i9]
      by_cases hgT:g∈T
      ·refine⟨fun hT=>Or.inr ⟨T.erase g,Finset.erase_subset_erase g hT,Finset.insert_erase hgT⟩,?_⟩
       rintro(hT | ⟨U,hU,rfl⟩)
       ·exact hT.trans (Finset.erase_subset g Ga)
       ·exact Finset.insert_subset_iff.mpr ⟨hg,hU.trans (Finset.erase_subset g Ga)⟩
      ·refine⟨fun hT=>Or.inl (Finset.subset_erase.mpr ⟨hT,hgT⟩),?_⟩
       rintro(hT | ⟨U,_,rfl⟩)
       ·exact hT.trans (Finset.erase_subset g Ga)
       ·exact False.elim (hgT (f5 g U))
     have x2:Disjoint (Ga.erase g).powerset ((Ga.erase g).powerset.image (insert g)):=d9.mpr fun T hT hTi=>by
       obtain⟨U,_,rfl⟩:=i9.mp hTi
       exact(BM g Ga) (BL.mp hT (f5 g U))
     rw[x1,Finset.sum_union x2,Finset.sum_image (fun U₁ h₁ U₂ h₂ heq=>by
      have h1:g∉U₁:=fun h=>(BM g Ga) (BL.mp h₁ h)
      have h2:g∉U₂:=fun h=>(BM g Ga) (BL.mp h₂ h)
      rw[←Finset.erase_insert h1,←Finset.erase_insert h2,heq])]
     rw[←B4]
     refine(sZ fun U hU=>?_).symm
     have hng:g∉U:=fun h=>(BM g Ga) (BL.mp hU h)
     rw[Finset.card_insert_of_notMem hng,pow_succ];ring
   simp_rw [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,CS,Nat.cast_zero,h1]
   rw[Cw]
   refine sC rfl fun T _=>?_
   rw[f9]
  rw[hie]
  simp only[Q,AI,Polynomial.eval_smul,smul_eq_mul]
  refine sC rfl fun T hT=>?_
  congr 1
  have hTM:zl (x0 T)≤M:=(g1 (f:=fun T=>zl (x0 T)) hT).trans hM
  rw[z1q (x0 T) hTM,Polynomial.preHilbertPoly_eq_choose_sub_add ℚ n hTM]
private noncomputable def idealHilbertPoly {k:Type u} [Field k] {n:ℕ}
  (I:Ideal (MP (Fin n) k)):pY ℚ :=
 eC (y8 I)
private lemma z5 {k:Type u} [Field k] {n:ℕ}
  (I:Ideal (MP (Fin n) k)) :
  ∃M₀:ℕ,∀M≥M₀,(quotDim I M:ℚ)=(idealHilbertPoly I).eval (M:ℚ):=by
 obtain⟨M₀,_,h⟩:=eS (y8 I)
 exact⟨M₀,h⟩
private lemma yX (q:ℚ) : ∃N:ℕ,q < (N:ℚ):=by
 refine⟨q.num.natAbs+1,?_⟩
 have x0:(1:ℚ)≤(q.den:ℚ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr q.den_nz
 have hpos:(0:ℚ) < (q.den:ℚ):=by linarith
 have h1z:q.num < ((q.num.natAbs+1:ℕ):ℤ):=by omega
 have h1:(q.num:ℚ) < ((q.num.natAbs+1:ℕ):ℚ):=by
  have:(q.num:ℚ) < (((q.num.natAbs+1:ℕ):ℤ):ℚ):=Int.cast_lt.mpr h1z
  simpa using this
 have h2:((q.num.natAbs+1:ℕ):ℚ)≤((q.num.natAbs+1:ℕ):ℚ)*(q.den:ℚ):=le_mul_of_one_le_right (nP _) x0
 have h3:(q.num:ℚ) / (q.den:ℚ) < ((q.num.natAbs+1:ℕ):ℚ):=(div_lt_iff₀ hpos).mpr (lt_of_lt_of_le h1 h2)
 rwa[Rat.num_div_den q] at h3
private lemma zp {P Q:pY ℚ} {c:ℕ}
  (hP : ∀j > c,P.coeff j=0) (hQ : ∀j > c,Q.coeff j=0)
  (hle : ∃M₀:ℕ,∀M≥M₀,P.eval (M:ℚ)≤Q.eval (M:ℚ)) :
  P.coeff c≤Q.coeff c:=by
 obtain⟨M₀,hle⟩:=hle
 set R:=Q - P
 have hR : ∀j > c,R.coeff j=0:=fun j hj=>by simp[R,hP j hj,hQ j hj]
 have hdeg:R.natDegree≤c:=a6.mpr hR
 suffices 0≤R.coeff c by linarith [show R.coeff c=Q.coeff c - P.coeff c by simp[R]]
 by_contra hneg
 push Not at hneg
 have hRc:R.coeff c < 0:=hneg
 let S:ℚ:=∑ j∈sA c,|R.coeff j|
 have hpos:0 < -R.coeff c:=neg_pos.mpr hRc
 obtain⟨M₁,hM₁⟩:=yX (S / (-R.coeff c))
 let M:ℕ:=max (max M₀ 1) M₁
 have hM0:M₀≤M:=le_trans (le_max_left _ _) (le_max_left _ _)
 have hM1:(1:ℚ)≤(M:ℚ):=by exact_mod_cast le_trans (le_max_right M₀ 1) (le_max_left _ _)
 have hSM:S < (-R.coeff c)*(M:ℚ):=by
  have:S / (-R.coeff c) < (M:ℚ):=lt_of_lt_of_le hM₁ (by exact_mod_cast le_max_right _ _)
  rw[div_lt_iff₀ hpos] at this;linarith
 have x3:R.eval (M:ℚ)=R.coeff c*(M:ℚ)^c + ∑ j∈sA c,R.coeff j*(M:ℚ)^j:=by
  rw[Polynomial.eval_eq_sum_range' (g3 hdeg),Bi,add_comm]
 have x1 : ∑ j∈sA c,R.coeff j*(M:ℚ)^j < (-R.coeff c)*(M:ℚ)^c:=by
  rcases c with _ | c'
  ·simp;linarith
  ·have hsum : ∑ j∈sA (c'+1),R.coeff j*(M:ℚ)^j≤S*(M:ℚ)^c':=by
    rw[CA]
    refine sN fun j hj=>?_
    have hpow:(M:ℚ)^j≤(M:ℚ)^c':=pow_le_pow_right₀ hM1 (g6.mp (e4.mp hj))
    exact le_trans (le_abs_self _) (by
     rw[abs_mul,abs_of_nonneg (a:=(M:ℚ)^j) (pow_nonneg (nP M) j)]
     exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
   refine lt_of_le_of_lt hsum ?_
   have x2:=mul_lt_mul_of_pos_right hSM (pow_pos (lt_of_lt_of_le zero_lt_one hM1) c')
   linarith [show(-R.coeff (c'+1))*(M:ℚ)^(c'+1)=(-R.coeff (c'+1))*(M:ℚ)*(M:ℚ)^c' by rw[pow_succ];ring]
 have x4:R.eval (M:ℚ) < 0:=by linarith
 have x0:0≤R.eval (M:ℚ):=by
  simp only[R,pS]
  linarith [hle M hM0]
 linarith
private lemma zH {P:pY ℚ} {c:ℕ} {B:ℚ}
  (hle : ∃M₀:ℕ,∀M≥M₀,0≤P.eval (M:ℚ)∧P.eval (M:ℚ)≤B*(M:ℚ)^c) :
  ∀j > c,P.coeff j=0:=by
 intro j hj
 by_contra hne
 have hd:c < P.natDegree:=lt_of_lt_of_le hj (Polynomial.le_natDegree_of_ne_zero hne)
 let Q:pY ℚ:=pC (max B 0)*pX^c
 have hQ : ∀i > P.natDegree,Q.coeff i=0:=fun i hi=>by
  simp only[Q,e8,e9]
  have:i≠c:=by omega
  simp[this]
 have hP : ∀i > P.natDegree,P.coeff i=0 :=
  fun i hi=>A8 hi
 obtain⟨M₀,hM⟩:=hle
 have hc1:P.coeff P.natDegree≤Q.coeff P.natDegree:=by
  refine zp hP hQ ⟨M₀,fun M hM0=>?_⟩
  simp only[Q,pM,pK,pW,pV]
  exact(hM M hM0).2.trans
   (mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg (nP M) c))
 have hc2:(0:pY ℚ).coeff P.natDegree≤P.coeff P.natDegree:=zp (fun _ _=>rfl) hP ⟨M₀,fun M hM0=>by simpa using (hM M hM0).1⟩
 have hQd:Q.coeff P.natDegree=0:=by
  simp only[Q,e8,e9]
  have:P.natDegree≠c:=by omega
  simp[this]
 rw[hQd] at hc1
 rw[Bl] at hc2
 have hlc:P.coeff P.natDegree=0:=le_antisymm hc1 hc2
 have hP0:P=0:=Polynomial.leadingCoeff_eq_zero.mp hlc
 exact hne (by simp[hP0])
private lemma z12 {P:pY ℚ} {c:ℕ}
  (hP : ∀j > c,P.coeff j=0)
  (hnn : ∃M₀:ℕ,∀M≥M₀,0≤P.eval (M:ℚ)) :
  0≤P.coeff c:=by
 simpa using zp (P:=0) (Q:=P) (fun _ _=>rfl) hP
  (let ⟨M₀,h⟩:=hnn;⟨M₀,fun M hM=>by simpa using h M hM⟩)
private def HasDeg {k:Type u} [Field k] {n:ℕ} (c:ℕ)
  (I:Ideal (MP (Fin n) k)):Prop :=
 ∀j > c,(idealHilbertPoly I).coeff j=0
private noncomputable def hdegQ {k:Type u} [Field k] {n:ℕ} (c:ℕ)
  (I:Ideal (MP (Fin n) k)):ℚ :=
 (c.factorial:ℚ)*(idealHilbertPoly I).coeff c
private lemma hdegQ_nonneg {k:Type u} [Field k] {n:ℕ} {c:ℕ}
  {I:Ideal (MP (Fin n) k)} (hI:HasDeg c I) :
  0≤hdegQ c I:=by
 refine mul_nonneg (nP _) (z12 hI ?_)
 obtain⟨M₀,hM⟩:=z5 I
 exact⟨M₀,fun M h=>by rw[←hM M h];exact nP _⟩
private lemma z1V {k:Type u} [Field k] (n:ℕ) (I:Ideal (MP (Fin n) k)):HasDeg n I:=by
 intro j hj
 exact A8
  (lt_of_le_of_lt (eS (y8 I)).choose_spec.1 hj)
private lemma z0l {k:Type u} [Field k] {n:ℕ}
  {I J:Ideal (MP (Fin n) k)} (hIJ:I≤J) (M:ℕ) :
  quotDim J M≤quotDim I M:=by
 let V:=rD (Fin n) k M
 let WI:=(I.restrictScalars k).comap V.subtype
 let WJ:=(J.restrictScalars k).comap V.subtype
 have hW:WI≤WJ:=fun x hx=>hIJ hx
 have x0:gS (Submodule.factor hW):=Submodule.factor_surjective hW
 have hr:=Ac (Submodule.factor hW)
 rw[Bb.mpr x0,finrank_top] at hr
 change mK k (V⧸WJ)≤mK k (V⧸WI);omega
private lemma hasDeg_mono {k:Type u} [Field k] {n c:ℕ}
    {I J:Ideal (MP (Fin n) k)} (hIJ:I≤J) (hI:HasDeg c I) :
    HasDeg c J∧hdegQ c J≤hdegQ c I:=by
  obtain⟨M₁,h1⟩:=z5 I
  obtain⟨M₂,h2⟩:=z5 J
  have x0:(idealHilbertPoly I).natDegree≤c:=a6.mpr hI
  let B:ℚ:=∑ i∈sA (c+1),|(idealHilbertPoly I).coeff i|
  have hJ:HasDeg c J:=by
    refine zH (B:=B) ⟨max (max M₁ M₂) 1,fun M hM=>?_⟩
    have hM1:M₁≤M:=((le_max_left M₁ M₂).trans (le_max_left _ 1)).trans hM
    have hM2:M₂≤M:=((le_max_right M₁ M₂).trans (le_max_left _ 1)).trans hM
    have x1:(1:ℚ)≤(M:ℚ):=by exact_mod_cast (le_max_right (max M₁ M₂) 1).trans hM
    refine⟨by rw[←h2 M hM2];exact nP _,?_⟩
    calc (idealHilbertPoly J).eval (M:ℚ)
        = (quotDim J M:ℚ):=(h2 M hM2).symm
      _≤(quotDim I M:ℚ):=by exact_mod_cast z0l hIJ M
      _=(idealHilbertPoly I).eval (M:ℚ):=h1 M hM1
      _ = ∑ i∈sA (c+1),(idealHilbertPoly I).coeff i*(M:ℚ)^i:=Polynomial.eval_eq_sum_range' (g3 x0) (M:ℚ)
      _≤B*(M:ℚ)^c:=by
          rw[CA]
          refine sN fun i hi=>?_
          have hpow:(M:ℚ)^i≤(M:ℚ)^c:=pow_le_pow_right₀ x1 (g6.mp (e4.mp hi))
          exact le_trans (le_abs_self _) (by
            rw[abs_mul,abs_of_nonneg (a:=(M:ℚ)^i) (pow_nonneg (nP M) i)]
            exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
  refine⟨hJ,mul_le_mul_of_nonneg_left ?_ (nP _)⟩
  refine zp hJ hI ⟨max M₁ M₂,fun M hM=>?_⟩
  rw[←h2 M ((le_max_right M₁ M₂).trans hM),←h1 M ((le_max_left M₁ M₂).trans hM)]
  exact_mod_cast z0l hIJ M
private lemma z0a {P:pY ℚ} {c:ℕ} (hP : ∀j > c,P.coeff j=0)
    (s:ℚ) :
    let Ps:=P.comp (pX - pC s)
    (∀j > c,Ps.coeff j=0)∧Ps.coeff c=P.coeff c:=by
  intro Ps
  have hdeg:P.natDegree≤c:=a6.mpr hP
  have x0:(pX - pC s).natDegree=1:=Polynomial.natDegree_X_sub_C s
  have x1:Ps.natDegree≤c:=by
    calc Ps.natDegree≤P.natDegree*(pX - pC s).natDegree:=Polynomial.natDegree_comp_le
      _≤c*1:=by rw[x0];exact BA 1 hdeg
      _=c:=Nat.mul_one c
  refine⟨fun j hj=>A8 (lt_of_le_of_lt x1 hj),?_⟩
  have x2:Ps = ∑ i∈sA (c+1),pC (P.coeff i)*(pX - pC s)^i:=by
    change P.comp (pX - pC s)=_
    conv_lhs=>rw[Polynomial.as_sum_range' P (c+1) (g3 hdeg)]
    simp[Polynomial.sum_comp]
  rw[x2,Bi,Polynomial.coeff_add,e8]
  have hlow:(∑ i∈sA c,pC (P.coeff i)*(pX - pC s)^i).coeff c=0:=by
    rw[d6]
    refine sZ fun i hi=>?_
    apply A8
    refine(Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    rw[AO,x0,mul_one]
    exact e4.mp hi
  have htop:((pX - pC s)^c).coeff c=1:=by
    have hmon:((pX - pC s)^c).Monic:=(Polynomial.monic_X_sub_C s).pow c
    have hd:((pX - pC s)^c).natDegree=c:=by
      rw[AO,x0,mul_one]
    have hmc:=hmon.coeff_natDegree;rwa[hd] at hmc
  rw[hlow,htop,zero_add,mul_one]
private lemma poly_diff_coeff {P:pY ℚ} {c:ℕ} (hP : ∀j > c+1,P.coeff j=0)
    (D:ℚ) :
    let Δ:=P - P.comp (pX - pC D)
    (∀j > c,Δ.coeff j=0)∧Δ.coeff c=((c+1:ℕ):ℚ)*D*P.coeff (c+1):=by
  intro Δ
  have hdeg:P.natDegree≤c+1:=a6.mpr hP
  have x4:(pX - pC D).natDegree=1:=Polynomial.natDegree_X_sub_C D
  have x3:Δ = ∑ i∈sA (c+2),pC (P.coeff i)*(pX^i - (pX - pC D)^i):=by
    change P - P.comp (pX - pC D)=_
    conv_lhs =>
      arg 1;rw[Polynomial.as_sum_range' P (c+2) (g3 hdeg)]
    conv_lhs =>
      arg 2;arg 1;rw[Polynomial.as_sum_range' P (c+2) (g3 hdeg)]
    simp[Polynomial.sum_comp,Polynomial.C_mul_X_pow_eq_monomial,←B6,mul_sub]
  have x1 : ∀i:ℕ,(pX^i - (pX - pC D)^i).coeff i=0:=by
    intro i
    rw[Polynomial.coeff_sub,Polynomial.coeff_X_pow_self]
    have hmon:((pX - pC D)^i).Monic:=(Polynomial.monic_X_sub_C D).pow i
    have hd:((pX - pC D)^i).natDegree=i:=by
      rw[AO,x4,mul_one]
    have:((pX - pC D)^i).coeff i=1:=by
      have hmc:=hmon.coeff_natDegree;rwa[hd] at hmc
    rw[this,sub_self]
  have x0 : ∀i j:ℕ,i≤j→(pX^i - (pX - pC D)^i).coeff j=0:=by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact x1 i
    · rw[Polynomial.coeff_sub,A8 (by simpa using hlt),A8
          (by rw[AO,x4,mul_one];exact hlt),
        sub_self]
  refine⟨?_,?_⟩
  · intro j hj
    rw[x3,d6]
    refine sZ fun i hi=>?_
    rw[e8,x0 i j (by have:=e4.mp hi;omega),mul_zero]
  · rw[x3,Bi,Polynomial.coeff_add,d6]
    have h0 : ∑ i∈sA (c+1),(pC (P.coeff i)*(pX^i - (pX - pC D)^i)).coeff c=0:=by
      refine sZ fun i hi=>?_
      rw[e8,x0 i c (g6.mp (e4.mp hi)),mul_zero]
    rw[h0,zero_add,e8,Polynomial.coeff_sub]
    have hXc:(pX^(c+1):pY ℚ).coeff c=0:=by
      simp[e9]
    have x2:((pX - pC D)^(c+1)).coeff c = -((c+1:ℕ):ℚ)*D:=by
      rw[sub_eq_add_neg,←Polynomial.C_neg,Commute.add_pow (Commute.all pX (pC (-D))) (c+1),d6,Bt c]
      · rw[Nat.add_sub_cancel_left,pow_one,Nat.choose_succ_self_right,←Polynomial.C_eq_natCast,mul_assoc,←Polynomial.C_mul,mul_comm,e8,Polynomial.coeff_X_pow_self,mul_one];ring
      · intro m _ hmc
        have hce:(pX^m*pC (-D)^(c+1 - m)*pC ((Nat.choose (c+1) m:ℕ):ℚ)).coeff c=0:=by
          rw[←Polynomial.C_pow,mul_assoc,←Polynomial.C_mul,mul_comm,e8,e9,if_neg hmc.symm,mul_zero]
        simpa using hce
      · intro hc;exact False.elim (hc (e4.mpr (by omega)))
    rw[hXc,x2]
    ring
private theorem hasDeg_slice {k:Type u} [Field k] {n c D:ℕ}
    {p:Ideal (MP (Fin n) k)} [p.IsPrime]
    (hp:HasDeg (c+1) p) {P:MP (Fin n) k}
    (x7:P.totalDegree≤D) (x4:P∉p) :
    HasDeg c (p⊔iS {P})∧hdegQ c (p⊔iS {P})≤(D:ℚ)*hdegQ (c+1) p:=by
  have x3 : ∀M≥D,quotDim (p⊔iS {P}) M+quotDim p (M - D)≤quotDim p M:=by
    intro M hMD
    let V0:=rD (Fin n) k (M - D)
    let VM:=rD (Fin n) k M
    let W0:=(p.restrictScalars k).comap V0.subtype
    let WM:=(p.restrictScalars k).comap VM.subtype
    let WJ:=((p⊔iS {P}).restrictScalars k).comap VM.subtype
    have hle:WM≤WJ:=fun x hx=>Ideal.mem_sup_left hx
    let x1:V0→ₗ[k] VM :=
      { toFun:=fun x=>⟨P*x.1,(@rM (Fin n) k _ _ _).mpr<|(totalDegree_mul _ _).trans (by
            have hx:=(@rM (Fin n) k _ _ _).mp x.2
            omega)⟩
        map_add':=fun x y=>eU (mul_add P x.1 y.1)
        map_smul':=fun r x=>eU (mul_smul_comm r P x.1)}
    let π:(VM⧸WM)→ₗ[k] (VM⧸WJ):=Submodule.factor hle
    have hrn:=Ac π
    rw[Bb.mpr (Submodule.factor_surjective hle),finrank_top] at hrn
    let ψ:(V0⧸W0)→ₗ[k] CJ π:=Cx W0
        ({ toFun:=fun x=>⟨WM.mkQ (x1 x),(uK WJ).mpr
               (iW (b8.mpr ⟨x.1,rfl⟩))⟩
           map_add':=fun x y=>eU (map_add (WM.mkQ.comp x1) x y)
           map_smul':=fun r x=>eU (map_smul (WM.mkQ.comp x1) r x)})
        (fun x hx=>eU ((uK WM).mpr (p.mul_mem_left P hx)))
    have hinj:gI ψ:=by
      rw[←Bz,eq_bot_iff]
      intro q hq
      obtain⟨x,rfl⟩:=uR W0 q
      have hmem:P*x.1∈p:=(uK WM).mp (congrArg CU hq)
      exact(uK W0).mpr
        ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left x4)
    have hker:mK k (V0⧸W0)≤mK k (CJ π):=A7 hinj
    change mK k (VM⧸WJ)+mK k (V0⧸W0)≤mK k (VM⧸WM)
    omega
  set J:=p⊔iS {P}
  obtain⟨M₁,h1⟩:=z5 p
  obtain⟨M₂,h2⟩:=z5 J
  let Δ:pY ℚ:=idealHilbertPoly p - (idealHilbertPoly p).comp (pX - pC (D:ℚ))
  obtain⟨hΔhi,hΔc⟩:=poly_diff_coeff hp (D:ℚ)
  have x0:Δ.natDegree≤c:=a6.mpr hΔhi
  have hev : ∀M≥max (M₁+D) M₂,(idealHilbertPoly J).eval (M:ℚ)≤Δ.eval (M:ℚ):=by
    intro M hM
    have hMD:D≤M:=by omega
    have hM1:M₁≤M - D:=by omega
    have x6:M₁≤M:=by omega
    have hM2:M₂≤M:=(le_max_right _ _).trans hM
    have hs:(quotDim J M:ℚ)≤(quotDim p M:ℚ) - (quotDim p (M - D):ℚ):=by
      have:=x3 M hMD
      have:(quotDim J M:ℚ)+(quotDim p (M - D):ℚ)≤(quotDim p M:ℚ):=by
        exact_mod_cast this
      linarith
    have x5:((M - D:ℕ):ℚ)=(M:ℚ) - (D:ℚ):=CP hMD
    rw[h2 M hM2,h1 M x6,h1 (M - D) hM1,x5] at hs
    simpa[Δ] using hs
  let B:ℚ:=∑ i∈sA (c+1),|Δ.coeff i|
  have hJ:HasDeg c J:=by
    refine zH (B:=B) ⟨max (max (M₁+D) M₂) 1,fun M hM=>?_⟩
    have hM0:max (M₁+D) M₂≤M:=(le_max_left _ _).trans hM
    have x2:(1:ℚ)≤(M:ℚ):=by exact_mod_cast (le_max_right _ _).trans hM
    refine⟨by rw[←h2 M ((le_max_right _ _).trans hM0)];exact nP _,(hev M hM0).trans ?_⟩
    rw[Polynomial.eval_eq_sum_range' (g3 x0),CA]
    refine sN fun i hi=>?_
    have hpow:(M:ℚ)^i≤(M:ℚ)^c:=pow_le_pow_right₀ x2 (g6.mp (e4.mp hi))
    exact le_trans (le_abs_self _) (by
      rw[abs_mul,abs_of_nonneg (a:=(M:ℚ)^i) (pow_nonneg (nP M) i)]
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
  refine⟨hJ,?_⟩
  have hcl:(idealHilbertPoly J).coeff c≤Δ.coeff c:=zp hJ hΔhi ⟨max (M₁+D) M₂,hev⟩
  unfold hdegQ
  rw[Nat.factorial_succ,CT]
  calc (c.factorial:ℚ)*(idealHilbertPoly J).coeff c
      ≤ (c.factorial:ℚ)*Δ.coeff c:=mul_le_mul_of_nonneg_left hcl (nP _)
    _=(D:ℚ)*(((c+1:ℕ):ℚ)*(c.factorial:ℚ)*(idealHilbertPoly p).coeff (c+1)):=by
        rw[hΔc];ring
private theorem hdegQ_sum_incomparable {k:Type u} [Field k] {n c:ℕ}
    {J:Ideal (MP (Fin n) k)} (hJ:HasDeg c J)
    (F:Finset (Ideal (MP (Fin n) k)))
    (x0 : ∀q∈F,q.IsPrime)
    (hle : ∀q∈F,J≤q)
    (x3 : ∀q₁∈F,∀q₂∈F,q₁≠q₂ → ¬q₂≤q₁) :
    (∀q∈F,HasDeg c q) ∧ ∑ q∈F,hdegQ c q≤hdegQ c J:=by
  classical
  have x1 : ∀q∈F,HasDeg c q:=fun q hq=>(hasDeg_mono (hle q hq) hJ).1
  refine⟨x1,?_⟩
  have hex : ∀q∈F,∃s:MP (Fin n) k,s∉q ∧ ∀q'∈F,q'≠q→s∈q':=by
    intro q hq
    have hqP:q.IsPrime:=x0 q hq
    have : ∀q'∈F.erase q,∃s:MP (Fin n) k,s∈q'∧s∉q:=by
      intro q' hq'
      obtain⟨hne,hq'F⟩:=Cp.mp hq'
      by_contra hall;push Not at hall
      exact x3 q hq q' hq'F hne.symm hall
    choose fs hfs using this
    refine⟨∏ q'∈F.erase q,(if h:q'∈F.erase q then fs q' h else 1),?_,?_⟩
    · intro hmem
      obtain⟨q',hq',hmem'⟩:=Ideal.IsPrime.prod_mem_iff.mp hmem
      rw[dif_pos hq'] at hmem'
      exact(hfs q' hq').2 hmem'
    · intro q' hq' hne
      have x5:q'∈F.erase q:=Cp.mpr ⟨hne,hq'⟩
      rw[←Bn _ _ x5,dif_pos x5]
      exact q'.mul_mem_right _ (hfs q' x5).1
  choose s hs using hex
  let b:ℕ:=F.attach.sup (fun q=>(s q.1 q.2).totalDegree)
  have xa : ∀M≥b,∑ q∈F,quotDim q (M - b)≤quotDim J M:=by
    intro M hMb
    let J':Ideal (MP (Fin n) k):=⨅ q∈F,q
    have x9:J≤J':=le_iInf₂ fun q hq=>hle q hq
    let V0:=rD (Fin n) k (M - b)
    let VM:=rD (Fin n) k M
    let Wq:Ideal (MP (Fin n) k)→Submodule k V0 :=
      fun q=>(q.restrictScalars k).comap V0.subtype
    let WJ':=(J'.restrictScalars k).comap VM.subtype
    let φq : ∀q:{q // q∈F},(V0⧸Wq q.1)→ₗ[k] (VM⧸WJ'):=fun q =>
      Cx (Wq q.1)
        ({ toFun:=fun x=>Bc ⟨s q.1 q.2*x.1,(@rM (Fin n) k _ _ _).mpr<|(totalDegree_mul _ _).trans (by
               have hsb:(s q.1 q.2).totalDegree≤b:=g1 (f:=fun q:{q // q∈F}=>(s q.1 q.2).totalDegree)
                   (C0 F q)
               have hx:=(@rM (Fin n) k _ _ _).mp x.2
               omega)⟩
           map_add':=fun x y=>by rw[←Submodule.Quotient.mk_add];congr 1;ext1;exact mul_add _ _ _
           map_smul':=fun r x=>by
             rw[←Submodule.Quotient.mk_smul];congr 1;ext1;exact mul_smul_comm _ _ _})
        (fun x hx=>(uK WJ').mpr<|Ideal.mem_iInf.mpr fun q'=>Ideal.mem_iInf.mpr fun hq'=>by
            by_cases hqq':q'=q.1
            · subst hqq';exact q.1.mul_mem_left _ hx
            · exact iR _ q' ((hs q.1 q.2).2 q' hq' hqq'))
    let Φ:(∀q:{q // q∈F},V0⧸Wq q.1)→ₗ[k] (VM⧸WJ') :=
      { toFun:=fun f=>∑ q:{q // q∈F},φq q (f q)
        map_add':=fun f g=>by simp[B4]
        map_smul':=fun r f=>by simp[Cu]}
    have hinj:gI Φ:=by
      intro f₁ f₂ hfeq
      suffices ∀f,Φ f=0→f=0 by exact sub_eq_zero.mp (this (f₁ - f₂) (by change ∑ q:{q // q∈F},φq q (f₁ q - f₂ q)=0;simp_rw [map_sub,B6];exact sub_eq_zero.mpr hfeq))
      intro f hf
      choose rep hrep using fun q:{q // q∈F}=>uR (Wq q.1) (f q)
      have hsum : ∑ q:{q // q∈F},s q.1 q.2*(rep q).1∈J':=by
        have hq0:Bc (p:=WJ')
            ⟨∑ q:{q // q∈F},s q.1 q.2*(rep q).1,uN VM fun q _ =>
              (@rM (Fin n) k _ _ _).mpr<|(totalDegree_mul _ _).trans (by
                have hsb:(s q.1 q.2).totalDegree≤b:=g1 (f:=fun q:{q // q∈F}=>(s q.1 q.2).totalDegree)
                    (C0 F q)
                have hx:=(@rM (Fin n) k _ _ _).mp (rep q).2
                omega)⟩=0:=by
          have heq:Φ f=WJ'.mkQ ⟨∑ q:{q // q∈F},s q.1 q.2*(rep q).1,uN VM fun q _=>(@rM (Fin n) k _ _ _).mpr ((totalDegree_mul _ _).trans (by have hsb:(s q.1 q.2).totalDegree≤b:=g1 (f:=fun q:{q // q∈F}=>(s q.1 q.2).totalDegree) (C0 F q);have hx:=(@rM (Fin n) k _ _ _).mp (rep q).2;omega))⟩:=by
            change (∑ q:{q // q∈F},φq q (f q))=_
            have x2 : ∀q:{q // q∈F},φq q (f q)=WJ'.mkQ ⟨s q.1 q.2*(rep q).1,(@rM (Fin n) k _ _ _).mpr ((totalDegree_mul _ _).trans (by have hsb:(s q.1 q.2).totalDegree≤b:=g1 (f:=fun q:{q // q∈F}=>(s q.1 q.2).totalDegree) (C0 F q);have hx:=(@rM (Fin n) k _ _ _).mp (rep q).2;omega))⟩:=fun q=>by rw[←hrep q];rfl
            simp_rw [x2,←map_sum]
            refine congrArg WJ'.mkQ (eU ?_);simp
          exact heq.symm.trans hf
        exact(uK WJ').mp hq0
      funext q
      rw[←hrep q]
      refine(uK (Wq q.1)).mpr ?_
      have x4 : ∑ q':{q' // q'∈F},s q'.1 q'.2*(rep q').1∈q.1:=(Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hsum q.1) q.2)
      rw[←Finset.add_sum_erase _ _ (sV q)] at x4
      have x6 : ∑ q'∈Finset.univ.erase q,s q'.1 q'.2*(rep q').1∈q.1:=by
        refine iN q.1 fun q' hq'=>?_
        have hne:q.1≠q'.1:=fun h=>(Cp.mp hq').1 (eU h.symm)
        exact q.1.mul_mem_right _ ((hs q'.1 q'.2).2 q.1 q.2 hne)
      have x2:s q.1 q.2*(rep q).1∈q.1:=by
        have:=q.1.sub_mem x4 x6
        rwa[add_sub_cancel_right] at this
      have:q.1.IsPrime:=x0 q.1 q.2
      exact(Ideal.IsPrime.mem_or_mem inferInstance x2).resolve_left (hs q.1 q.2).1
    have hfr:=A7 hinj
    have hpi:mK k (∀q:{q // q∈F},V0⧸Wq q.1) = ∑ q:{q // q∈F},mK k (V0⧸Wq q.1):=by have : ∀q:{q // q∈F},mE k (V0⧸Wq q.1):=fun q=>Module.Free.of_divisionRing k (V0⧸Wq q.1);exact Module.finrank_pi_fintype k
    rw[hpi] at hfr
    calc ∑ q∈F,quotDim q (M - b)
        = ∑ q:{q // q∈F},mK k (V0⧸Wq q.1):=(C3 F _).symm
      _≤mK k (VM⧸WJ'):=hfr
      _≤quotDim J M:=z0l x9 M
  choose Mq hMq using fun q:Ideal (MP (Fin n) k)=>z5 q
  obtain⟨MJ,hMJ⟩:=z5 J
  let M₀:ℕ:=max MJ (F.sup Mq+b)
  let Psum:pY ℚ:=∑ q∈F,(idealHilbertPoly q).comp (pX - pC (b:ℚ))
  have x8 : ∀j > c,Psum.coeff j=0:=by
    intro j hj
    rw[d6]
    exact sZ fun q hq=>(z0a (x1 q hq) (b:ℚ)).1 j hj
  have hPc:Psum.coeff c = ∑ q∈F,(idealHilbertPoly q).coeff c:=by
    rw[d6]
    exact sC rfl fun q hq=>(z0a (x1 q hq) (b:ℚ)).2
  have hcl:Psum.coeff c≤(idealHilbertPoly J).coeff c:=by
    refine zp x8 hJ ⟨M₀,fun M hM=>?_⟩
    have xb:MJ≤M:=le_trans (le_max_left _ _) hM
    have xc:F.sup Mq+b≤M:=le_trans (le_max_right _ _) hM
    have hMb:b≤M:=by omega
    have x7:((M - b:ℕ):ℚ)=(M:ℚ) - (b:ℚ):=CP hMb
    rw[←hMJ M xb]
    simp only[Psum,AI,Polynomial.eval_comp,pS,pV,pK,←x7]
    have hsum : ∑ q∈F,(idealHilbertPoly q).eval ((M - b:ℕ):ℚ) = ∑ q∈F,(quotDim q (M - b):ℚ):=by
      refine sC rfl fun q hq=>(hMq q (M - b) ?_).symm
      have:Mq q≤F.sup Mq:=g1 hq
      omega
    rw[hsum]
    exact_mod_cast xa M hMb
  simp only[hdegQ,←f9]
  exact mul_le_mul_of_nonneg_left (hPc▸hcl) (nP _)
private lemma one_le_hdegQ_zero {k:Type u} [Field k] {n:ℕ}
  {I:Ideal (MP (Fin n) k)} (hI:I ≠ ⊤) (hd:HasDeg 0 I) :
  (1:ℚ)≤hdegQ 0 I:=by
 obtain⟨M₀,hM⟩:=z5 I
 have hdeg:(idealHilbertPoly I).natDegree≤0:=a6.mpr hd
 have hev:(idealHilbertPoly I).eval (M₀:ℚ)=(idealHilbertPoly I).coeff 0:=by
  rw[Polynomial.eq_C_of_natDegree_le_zero hdeg,pK,Polynomial.coeff_C_zero]
 have hpos:1≤quotDim I M₀:=by
  have h1:(1:MP (Fin n) k)∈rD (Fin n) k M₀:=by
   rw[rM,totalDegree_one];exact CV _
  have hne:(Bc ⟨1,h1⟩:rD (Fin n) k M₀⧸(I.restrictScalars k).comap (rD (Fin n) k M₀).subtype)≠0:=by
   intro h0
   have h1I:(1:MP (Fin n) k)∈I:=(uK ((I.restrictScalars k).comap (rD (Fin n) k M₀).subtype)).mp h0
   exact hI (iE I h1I isUnit_one)
  have:Nontrivial (rD (Fin n) k M₀⧸(I.restrictScalars k).comap (rD (Fin n) k M₀).subtype):=⟨⟨_,0,hne⟩⟩
  exact BW
 simp only[hdegQ,Nat.factorial_zero,CS,one_mul,←hev,←hM M₀ le_rfl]
 exact_mod_cast hpos
private lemma isMaximal_of_hasDeg_zero {k:Type u} [Field k] {n:ℕ}
  {p:Ideal (MP (Fin n) k)} [p.IsPrime] (hd:HasDeg 0 p) :
  p.IsMaximal:=by
 obtain⟨M₀,hM⟩:=z5 p
 have hdeg:(idealHilbertPoly p).natDegree≤0:=a6.mpr hd
 let c0:ℚ:=(idealHilbertPoly p).coeff 0
 have x1 : ∀M≥M₀,(quotDim p M:ℚ)=c0:=fun M h=>by
  rw[hM M h,Polynomial.eq_C_of_natDegree_le_zero hdeg,pK]
 obtain⟨K,hK⟩:=yX c0
 have x4:Algebra.IsIntegral k (MP (Fin n) k⧸p):=by
  rw[Algebra.isIntegral_def]
  intro x
  obtain⟨f,rfl⟩:=qS x
  let M:ℕ:=max M₀ (K*max f.totalDegree 1)
  have x0 : ¬LinearIndependent k
    (fun i:Fin (K+1)=>(qM p f)^(i:ℕ)):=by
   intro hli
   let V:=rD (Fin n) k M
   let W:=(p.restrictScalars k).comap V.subtype
   let w:Fin (K+1)→V⧸W:=fun i =>
    Bc ⟨f^(i:ℕ),(@rM (Fin n) k _ _ _).mpr<|by
     refine(totalDegree_pow f i).trans ?_
     have hi:(i:ℕ)≤K:=g6.mp i.2
     have h1:(i:ℕ)*f.totalDegree≤K*max f.totalDegree 1:=Nat.mul_le_mul hi (le_max_left _ _)
     exact h1.trans (le_max_right _ _)⟩
   have hw:LinearIndependent k w:=by
    rw[e5] at hli ⊢
    intro g hg
    refine hli g ?_
    have hq:(qA k p) (∑ i:Fin (K+1),g i • f^(i:ℕ))=0:=by
     change qM p _=0
     rw[a3]
     have:Bc (p:=W) ⟨∑ i:Fin (K+1),g i • f^(i:ℕ),uN V fun i _=>(@rM (Fin n) k _ _ _).mpr<|(totalDegree_smul_le (g i) _).trans<|(totalDegree_pow f i).trans<|(Nat.mul_le_mul (g6.mp i.2) (le_max_left _ _)).trans
          (le_max_right _ _)⟩=0:=by
      have hmk : ∀i:Fin (K+1),g i • w i=W.mkQ (g i • ⟨f^(i:ℕ),(@rM (Fin n) k _ _ _).mpr ((totalDegree_pow f i).trans ((Nat.mul_le_mul (g6.mp i.2) (le_max_left _ _)).trans (le_max_right _ _)))⟩):=fun _=>rfl
      rw[←hg];simp_rw [hmk,←map_sum]
      exact(congrArg W.mkQ (eU (by simp))).symm
     exact(uK W).mp this
    simpa[map_sum,map_smul,map_pow] using hq
   have hcard:K+1≤quotDim p M:=by
    have:=hw.fintype_card_le_finrank;rw[i1] at this;exact this
   have hqM:(quotDim p M:ℚ)=c0:=x1 M (le_max_left _ _)
   have:(K:ℚ)+1≤c0:=by rw[←hqM];exact_mod_cast hcard
   linarith
  rw[not_linearIndependent_iff] at x0
  obtain⟨s,g,hsum,i₀,hi₀s,hgi₀⟩:=x0
  let P:pY k:=∑ i∈s,Polynomial.monomial (i:ℕ) (g i)
  have x3:P≠0:=by
   intro h0
   have:=congrArg (Polynomial.coeff · (i₀:ℕ)) h0
   simp only[P,d6,AJ,Bl] at this
   rw[Bt i₀] at this
   ·simp at this;exact hgi₀ this
   ·intro j _ hji
    have:(j:ℕ)≠(i₀:ℕ):=fun h=>hji (Fin.ext h)
    simp[this]
   ·intro h;exact False.elim (h hi₀s)
  have x2:pA (qM p f) P=0:=by
   simpa[P,map_sum,←i2] using hsum
  exact isAlgebraic_iff_isIntegral.mp ⟨P,x3,x2⟩
 rw[Ideal.Quotient.maximal_ideal_iff_isField_quotient]
 exact isField_of_isIntegral_of_isField' (Field.toIsField k)
private lemma zu {k:Type u} [Field k] {n:ℕ}
    {p:Ideal (MP (Fin n) k)} [p.IsPrime] (hnot : ¬HasDeg 0 p) :
    ∀ τ:ℕ,τ+1≤quotDim p τ:=by
  by_contra hall0
  obtain⟨τ₀,hτ₀⟩:=not_forall.mp hall0
  have hall : ∀i:Fin n,∃ τ:ℕ,quotDim p τ < τ+1:=fun _=>⟨τ₀,not_le.mp hτ₀⟩
  have x3 : ∀i:Fin n,∃d:ℕ,∀m:ℕ,qM p (X i^m)∈uS k
        ((fun j:Fin (d+1)=>qM p (X i^(j:ℕ))) '' Set.univ):=by
    intro i
    obtain⟨τ,hτ⟩:=hall i
    refine⟨τ,?_⟩
    have hdep : ¬LinearIndependent k
        (fun j:Fin (τ+1)=>qM p (X i^(j:ℕ))):=by
      intro hli
      let V:=rD (Fin n) k τ
      let W:=(p.restrictScalars k).comap V.subtype
      let w:Fin (τ+1)→V⧸W:=fun j =>
        Bc ⟨X i^(j:ℕ),(@rM (Fin n) k _ _ _).mpr<|by
          refine(totalDegree_pow (X i) j).trans ?_
          rw[totalDegree_X,mul_one];exact g6.mp j.2⟩
      have hw:LinearIndependent k w:=by
        rw[e5] at hli ⊢
        intro g hg
        refine hli g ?_
        have hmem : ∑ j:Fin (τ+1),g j • (X i:MP (Fin n) k)^(j:ℕ)∈p:=by
          have hq:Bc (p:=W)
              ⟨∑ j:Fin (τ+1),g j • X i^(j:ℕ),uN V fun j _ =>
                (@rM (Fin n) k _ _ _).mpr<|(totalDegree_smul_le _ _).trans<|(totalDegree_pow (X i) j).trans (by rw[totalDegree_X,mul_one];omega)⟩=0:=by
            have hmk : ∀j:Fin (τ+1),g j • w j=W.mkQ (g j • ⟨X i^(j:ℕ),(@rM (Fin n) k _ _ _).mpr ((totalDegree_pow (X i) j).trans (by rw[totalDegree_X,mul_one];exact g6.mp j.2))⟩):=fun _=>rfl
            rw[←hg];simp_rw [hmk,←map_sum]
            refine(congrArg W.mkQ (eU ?_)).symm
            simp
          exact(uK W).mp hq
        have hq:(qA k p) (∑ j:Fin (τ+1),g j • (X i:MP (Fin n) k)^(j:ℕ))=0:=(a3).mpr hmem
        simpa[map_sum,map_smul,map_pow] using hq
      have hle:τ+1≤quotDim p τ:=by
        have:=hw.fintype_card_le_finrank;rw[i1] at this;exact this
      omega
    have hP : ∃P:pY k,P.Monic∧P.natDegree≤τ∧pA (qM p (X i)) P=0:=by
      rw[e5] at hdep
      push Not at hdep
      obtain⟨g,hsum,j₀,hgj₀⟩:=hdep
      let Q:pY k:=∑ j:Fin (τ+1),Polynomial.monomial (j:ℕ) (g j)
      have x1:Q≠0:=by
        intro h0
        have:=congrArg (Polynomial.coeff · (j₀:ℕ)) h0
        simp only[Q,d6,AJ,Bl] at this
        rw[Bt j₀] at this
        · simp at this;exact hgj₀ this
        · intro j _ hjj₀
          have:(j:ℕ)≠(j₀:ℕ):=fun h=>hjj₀ (Fin.ext h)
          simp[this]
        · intro h;exact False.elim (h (sV j₀))
      have hQd:Q.natDegree≤τ:=by
        refine(Polynomial.natDegree_sum_le _ _).trans ?_
        apply CK
        intro j _
        exact(Polynomial.natDegree_monomial_le (a:=g j)).trans (g6.mp j.2)
      refine⟨Q*pC Q.leadingCoeff⁻¹,?_,?_,?_⟩
      · rw[Polynomial.Monic,Polynomial.leadingCoeff,Polynomial.natDegree_mul_C
          (inv_ne_zero (Ak.mpr x1)),Polynomial.coeff_mul_C]
        exact mul_inv_cancel₀ (Ak.mpr x1)
      · rwa[Polynomial.natDegree_mul_C (inv_ne_zero (Ak.mpr x1))]
      · rw[map_mul]
        have hQe:pA (qM p (X i)) Q=0:=by
          simpa[Q,map_sum,←i2] using hsum
        rw[hQe,zero_mul]
    obtain⟨P,hPmon,hPd,hPe⟩:=hP
    intro m
    let r:=pX^m %ₘ P
    have heq:(qM p (X i))^m=pA (qM p (X i)) r:=by
      have x2:=(Polynomial.modByMonic_add_div (pX^m) P).symm
      have:=congrArg (pA (qM p (X i))) x2
      simpa[r,hPe] using this
    rw[map_pow,heq]
    by_cases hr0:r=0
    · simp[hr0]
    · have hrd:r.natDegree≤τ:=by
        rcases eq_or_lt_of_le (CV P.natDegree) with hP0 | hPpos
        · exfalso
          have hP1:P=1:=Polynomial.eq_one_of_monic_natDegree_zero hPmon hP0.symm
          rw[hP1,map_one] at hPe
          exact one_ne_zero hPe
        · have hlt:r.natDegree < P.natDegree:=Polynomial.natDegree_lt_natDegree hr0 (Polynomial.degree_modByMonic_lt _ hPmon)
          omega
      rw[Polynomial.as_sum_range' r (τ+1) (g3 hrd),map_sum]
      refine uN _ fun j hj=>?_
      have hjl:j < τ+1:=e4.mp hj
      rw[AK,←i2,←map_pow]
      exact uM _ _ (uB ⟨⟨j,hjl⟩,Set.mem_univ _,rfl⟩)
  choose d hd using x3
  have hfin:mF k (MP (Fin n) k⧸p):=by
    classical
    let B:Finset (Fin n →₀ ℕ):=(Cl fun i:Fin n=>sA (d i+1)).map
        ⟨AM.symm,AM.symm.injective⟩
    refine⟨⟨B.image (fun a=>qM p (mO a 1)),?_⟩⟩
    rw[eq_top_iff]
    rintro q -
    obtain⟨f,rfl⟩:=qS q
    induction f using MvPolynomial.induction_on' with
    | monomial a r =>
      have:qM p (mO a r)=r • ∏ i:Fin n,qM p (X i^a i):=by
        have hfp:(a.prod fun i e=>(X i:MP (Fin n) k)^e) = ∏ i:Fin n,X i^a i:=Finsupp.prod_fintype a (fun i e=>X i^e) (fun _=>pow_zero _)
        change (qA k p) (mO a r)=_
        rw[monomial_eq,hfp,←smul_eq_C_mul,map_smul,map_prod];rfl
      rw[this]
      refine uM _ r ?_
      have hmem : ∀i:Fin n,qM p (X i^a i)∈uS k
          ((fun j:Fin (d i+1)=>qM p (X i^(j:ℕ))) '' Set.univ) :=
        fun i=>hd i (a i)
      have hprod : ∀S:Finset (Fin n),∏ i∈S,qM p (X i^a i)∈uS k
            (tR fun g : ∀i:Fin n,Fin (d i+1) =>
              ∏ i∈S,qM p (X i^(g i:ℕ))):=by
        intro S
        induction S using Finset.cons_induction with
        | empty =>
          simp only[Finset.prod_empty]
          exact uB ⟨fun i=>⟨0,CQ _⟩,rfl⟩
        | cons i₀ S hi₀ ih =>
          rw[Finset.prod_cons]
          refine d8
            (p:=fun u _=>∀v∈uS k
                (tR fun g : ∀i:Fin n,Fin (d i+1) =>
                  ∏ i∈S,qM p (X i^(g i:ℕ))),
              u*v∈uS k
                (tR fun g : ∀i:Fin n,Fin (d i+1) =>
                  ∏ i∈Finset.cons i₀ S hi₀,qM p (X i^(g i:ℕ))))
            ?_ ?_ ?_ ?_ (hmem i₀) _ ih
          · rintro _ ⟨j₀,-,rfl⟩ v hv
            refine d8 ?_ ?_ ?_ ?_ hv
            · rintro _ ⟨g,rfl⟩
              refine uB ⟨Function.update g i₀ j₀,?_⟩
              dsimp only;rw[Finset.prod_cons,Function.update_self]
              congr 1
              refine sP rfl fun i hi=>?_
              rw[Function.update_of_ne (fun (h:i=i₀)=>hi₀ (h▸hi))]
            · simp
            · intro x y _ _ hx hy;rw[mul_add];exact uA _ hx hy
            · intro c x _ hx;rw[mul_smul_comm];exact uM _ c hx
          · intro _ _;simp
          · intro x y _ _ hx hy v hv;rw[add_mul];exact uA _ (hx v hv) (hy v hv)
          · intro c x _ hx v hv;rw[smul_mul_assoc];exact uM _ c (hx v hv)
      refine Submodule.span_mono ?_ (hprod sU)
      rintro _ ⟨g,rfl⟩
      rw[Finset.coe_image]
      refine⟨AM.symm (fun i=>(g i:ℕ)),?_,?_⟩
      · exact CF.mpr ⟨fun i=>(g i:ℕ),Fintype.mem_piFinset.mpr fun i=>e4.mpr (g i).2,rfl⟩
      · dsimp only
        rw[monomial_eq,C_1,one_mul,Finsupp.prod_fintype _ (fun i e=>(X i:MP (Fin n) k)^e) (fun _=>pow_zero _),map_prod]
        refine sP rfl fun _ _=>by simp
    | add f₁ f₂ h₁ h₂=>rw[map_add];exact uA _ h₁ h₂
  have x0 : ∀M:ℕ,quotDim p M≤mK k (MP (Fin n) k⧸p):=by
    intro M
    let V:=rD (Fin n) k M
    let W:=(p.restrictScalars k).comap V.subtype
    let ι:(V⧸W)→ₗ[k] (MP (Fin n) k⧸p):=Cx W
        ((qA k p).toLinearMap.comp V.subtype)
        (fun x hx=>(a3).mpr hx)
    refine A7 (f:=ι) ?_
    rw[←Bz,eq_bot_iff]
    intro q hq
    obtain⟨x,rfl⟩:=uR W q
    exact(uK W).mpr ((a3 (I:=p)).mp hq)
  obtain⟨M₀,hM⟩:=z5 p
  refine hnot (zH (B:=(mK k (MP (Fin n) k⧸p):ℚ))
    ⟨M₀,fun M h=>?_⟩)
  rw[←hM M h,pow_zero,mul_one]
  exact⟨nP _, by exact_mod_cast x0 M⟩
private lemma z1x {k:Type u} [Field k] {n c:ℕ}
  {p:Ideal (MP (Fin n) k)} (hc:1≤c) (hpos:0 < hdegQ c p) :
  ¬HasDeg 0 p:=by
 intro h0
 have hc0:(idealHilbertPoly p).coeff c=0:=h0 c (by omega)
 simp[hdegQ,hc0] at hpos
private theorem zy {k:Type u} [Field k] {n:ℕ}
    (J:Ideal (MP (Fin n) k)) [mF k (MP (Fin n) k⧸J)] (d:ℕ) :
    let π:=(qA k J).toLinearMap
    min (d+1) (mK k (MP (Fin n) k⧸J))≤mK k ((rD (Fin n) k d).map π):=by
  intro π
  let W:ℕ→Submodule k (MP (Fin n) k⧸J) :=
    fun s=>(rD (Fin n) k s).map π
  have x1 : ∀s,W s≤W (s+1):=fun s =>
    Submodule.map_mono (fun f hf=>(@rM (Fin n) k _ _ _).mpr (le_trans ((@rM (Fin n) k _ _ _).mp hf) (CW s)))
  have x0 : ∀s,W s=W (s+1)→W s = ⊤:=by
    intro s heq
    have x2 : ∀i:Fin n,∀q∈W s,π (X i)*q∈W s:=by
      intro i q hq
      obtain⟨f,hf,rfl⟩:=hq
      have hXf:X i*f∈rD (Fin n) k (s+1):=by
        have hf':f.totalDegree≤s:=(@rM (Fin n) k _ s f).mp hf
        refine(@rM (Fin n) k _ (s+1) (X i*f)).mpr ?_
        refine(totalDegree_mul _ _).trans ?_
        rw[totalDegree_X];omega
      have hmem:π (X i*f)∈W (s+1):=⟨X i*f,hXf,rfl⟩
      rw[←heq] at hmem
      simpa[π,map_mul] using hmem
    have h1:(1:MP (Fin n) k⧸J)∈W s:=⟨1,(@rM (Fin n) k _ _ _).mpr (by rw[totalDegree_one];exact CV _),rfl⟩
    rw[eq_top_iff]
    rintro q -
    obtain⟨f,rfl⟩:=qS q
    induction f using AE with
    | C r =>
      have:qM J (C r)=r • (1:MP (Fin n) k⧸J):=by
        rw[←map_one (qA k J),←map_smul,smul_eq_C_mul,mul_one];rfl
      rw[this];exact uM _ r h1
    | add f₁ f₂ h₁ h₂=>rw[map_add];exact uA _ h₁ h₂
    | mul_X f i ih =>
      rw[map_mul,mul_comm]
      exact x2 i _ ih
  induction d with
  | zero =>
    by_cases hJ:J = ⊤
    · have:Subsingleton (MP (Fin n) k⧸J):=b9.mpr hJ
      simp[Module.finrank_zero_of_subsingleton]
    · have h1:(1:MP (Fin n) k⧸J)∈W 0:=⟨1,(@rM (Fin n) k _ _ _).mpr (by simp),rfl⟩
      have x3:(1:MP (Fin n) k⧸J)≠0:=by
        intro h0
        exact hJ (iE J ((a3).mp h0) isUnit_one)
      have:Nontrivial (W 0):=⟨⟨⟨1,h1⟩,0,fun h=>x3 (congrArg CU h)⟩⟩
      have hpos:1≤mK k (W 0):=BW
      exact(min_le_left _ _).trans hpos
  | succ d ih =>
    by_cases heq:W d=W (d+1)
    · have htop:W (d+1) = ⊤:=heq▸x0 d heq
      change min (d+2) _≤mK k (W (d+1))
      rw[htop,finrank_top]
      exact min_le_right _ _
    · have hlt:mK k (W d) < mK k (W (d+1)):=Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (x1 d) heq)
      change min (d+2) _≤mK k (W (d+1))
      change min (d+1) _≤mK k (W d) at ih
      omega
private theorem y5 {k:Type u} [Field k] {n:ℕ}
  (J:Ideal (MP (Fin n) k)) [mF k (MP (Fin n) k⧸J)]
  {d:ℕ} (hd:mK k (MP (Fin n) k⧸J)≤d+1) :
  ∀q:MP (Fin n) k⧸J,∃f∈rD (Fin n) k d,qM J f=q:=by
 have hge:=zy J d
 rw[min_eq_right hd] at hge
 have htop:(rD (Fin n) k d).map (qA k J).toLinearMap = ⊤:=Submodule.eq_top_of_finrank_eq
   (le_antisymm (Submodule.finrank_le _) hge)
 intro q
 have hq:q∈(rD (Fin n) k d).map (qA k J).toLinearMap:=by
  rw[htop];trivial
 obtain⟨f,hf,rfl⟩:=hq
 exact⟨f,hf,rfl⟩
end N1
namespace N2
open scoped BigOperators TensorProduct
open MvPolynomial IsLocalRing
private noncomputable def cotToKaehler {k:Type u} [Field k]
    (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P] :
    cS P→ₗ[rF P] rF P ⊗[P] Ω[P⁄k] :=
  { toFun:=Cx (R:=P) ((mI P) • (⊤ : Submodule P (mI P)))
      ({ toFun:=fun x=>(1:rF P) ⊗ₜ[P] kD k P x.1
         map_add':=fun x y=>by simp[map_add,B5]
         map_smul':=fun r x=>by
           change (1:rF P) ⊗ₜ[P] kD k P (r*x.1)=r • ((1:rF P) ⊗ₜ[P] kD k P x.1)
           rw[BT,B5,b0,b0,a9,a9]
           have hx0:x.1 • (1:rF P)=0:=by
             rw[i2,mul_one]
             exact(lZ _).mpr x.2
           rw[hx0,AV,add_zero]}:mI P→ₗ[P] _)
      (fun x hx=>by
        change (1:rF P) ⊗ₜ[P] kD k P x.1=0
        refine Submodule.smul_induction_on' (p:=fun z _ =>
          (1:rF P) ⊗ₜ[P] kD k P z.1=0) hx ?_ ?_
        · intro a ha b _
          change (1:rF P) ⊗ₜ[P] kD k P (a*b.1)=0
          rw[BT,B5,b0,b0,a9,a9]
          have ha0:a • (1:rF P)=0:=by
            rw[i2,mul_one];exact(lZ _).mpr ha
          have hb0:b.1 • (1:rF P)=0:=by
            rw[i2,mul_one];exact(lZ _).mpr b.2
          rw[ha0,hb0,AV,AV,add_zero]
        · intro y _ z _ hy hz
          change (1:rF P) ⊗ₜ[P] kD k P (y.1+z.1)=0
          rw[map_add,B5,hy,hz,add_zero])
    map_add':=fun u v=>map_add _ u v
    map_smul':=fun c u=>by
      obtain⟨r,rfl⟩:=qS c
      obtain⟨x,rfl⟩:=b4 (mI P) u
      change (1:rF P) ⊗ₜ[P] kD k P (r*x.1)=(lR P r) • ((1:rF P) ⊗ₜ[P] kD k P x.1)
      rw[BT,B5,b0,b0,a9,a9]
      have hx0:x.1 • (1:rF P)=0:=by
        rw[i2,mul_one];exact(lZ _).mpr x.2
      rw[hx0,AV,add_zero]
      rfl}
private lemma cotToKaehler_apply {k:Type u} [Field k]
  (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P] (x:mI P) :
  cotToKaehler P ((mI P).toCotangent x)=(1:rF P) ⊗ₜ[P] kD k P x.1:=rfl
private lemma yd {k:Type u} [Field k] [PerfectField k]
    (P:Type u) [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [Algebra k P]
    [aF k P] [mE P Ω[P⁄k]] [mF P Ω[P⁄k]]
    [mF k (rF P)] :
    gB (cotToKaehler (k:=k) P):=by
  let κ:=rF P
  have x6:gS (algebraMap P κ):=qS
  have hker:rH (algebraMap P κ)=mI P:=qK
  have hfg:(rH (algebraMap P κ)).FG:=hker▸IsNoetherian.noetherian _
  have x1:gI (A4 k κ P κ):=(A0 P κ x6 hfg
      (fun x hx=>by
        have hx0:x=0:=by simpa[IsLocalRing.maximalIdeal_eq_bot (R:=κ)] using hx
        simp[hx0])).mp
      (by have:Algebra.FiniteType k κ:=Module.Finite.finiteType κ;exact Algebra.FormallySmooth.of_perfectField (K:=k) (L:=κ))
  refine⟨?_,?_⟩
  · rw[←Bz,eq_bot_iff]
    intro v hv
    obtain⟨x,rfl⟩:=b4 (mI P) v
    have x2:x.1∈rH (algebraMap P κ):=by rw[hker];exact x.2
    have h0:A4 k κ P κ
        ((1:κ) ⊗ₜ[P] (⟨x.1,x2⟩:rH (algebraMap P κ)))=0:=by
      rw[A2,one_smul]
      exact Cb.mp hv
    have x5:((1:κ) ⊗ₜ[P] (⟨x.1,x2⟩:rH (algebraMap P κ)))=0:=x1 (by rwa[map_zero])
    let x7:κ ⊗[P] (rH (algebraMap P κ))→ₗ[P] cS P:=TensorProduct.lift
        { toFun:=fun c =>
            { toFun:=fun y=>c • (mI P).toCotangent ⟨y.1,hker▸y.2⟩
              map_add':=fun y₁ y₂=>by rw[←smul_add,←map_add];rfl
              map_smul':=fun r y=>by
                change c • (mI P).toCotangent ⟨r*y.1,_⟩=r • (c • (mI P).toCotangent ⟨y.1,_⟩)
                rw[smul_comm];congr 1}
          map_add':=fun c₁ c₂=>LinearMap.ext fun y=>add_smul c₁ c₂ _
          map_smul':=fun r c=>LinearMap.ext fun y=>mul_smul (algebraMap P κ r) c _}
    have:=congrArg x7 x5
    simpa[x7] using this
  · rw[←Bb,eq_top_iff]
    intro w _
    refine AB w (uZ _) ?_
      (fun _ _ h₁ h₂=>uA _ h₁ h₂)
    intro c ω
    have hc:c ⊗ₜ[P] ω=c • ((1:κ) ⊗ₜ[P] ω):=by
      rw[a9,smul_eq_mul,mul_one]
    rw[hc]
    refine uM _ c ?_
    have hω:ω∈uS P (tR (kD k P)):=by
      rw[KaehlerDifferential.span_range_derivation];trivial
    refine d8 ?_ (by simp)
      (fun u v _ _ hu hv=>by rw[B5];exact uA _ hu hv)
      (fun r u _ hu=>by
        rw[b0,a9]
        exact uM _ (algebraMap P κ r) hu) hω
    rintro _ ⟨x,rfl⟩
    let α:κ:=algebraMap P κ x
    have x9:IsIntegral k α:=As α
    have hsep:IsSeparable k α:=Algebra.IsSeparable.isSeparable k α
    let g:pY k:=minpoly k α
    have x4:pA α g=0:=minpoly.aeval k α
    have x3:pA α g.derivative≠0:=by
      intro h0
      obtain⟨u,v,huv⟩:=hsep
      have:=congrArg (pA α) huv
      simp only[map_add,map_mul,map_one,g] at x4 h0 this
      rw[x4,h0,mul_zero,mul_zero,add_zero] at this
      exact zero_ne_one this
    have hgx:pA x g∈mI P:=by
      rw[←lZ]
      change algebraMap P κ (pA x g)=0
      have:algebraMap P κ (pA x g)=pA α g:=(Polynomial.aeval_algebraMap_apply κ x g).symm
      rw[this,x4]
    have x0 : ∀q:pY k,kD k P (pA x q)=(pA x q.derivative) • kD k P x:=fun q=>by
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ =>
        rw[map_add,map_add,Polynomial.derivative_add,map_add,add_smul,h₁,h₂]
      | monomial d r =>
        rcases d with _ | d'
        · simp[Polynomial.monomial_zero_left,AH]
        · simp only[AK,Polynomial.derivative_monomial,map_mul,BT,AH,smul_zero,add_zero,Derivation.leibniz_pow,Nat.add_sub_cancel]
          rw[←Nat.cast_smul_eq_nsmul P (d'+1),smul_smul,smul_smul,map_natCast (algebraMap k P),Nat.cast_add,CS]
    have x8:=x0 g
    have himg:cotToKaehler (k:=k) P ((mI P).toCotangent ⟨pA x g,hgx⟩)=(pA α g.derivative) • ((1:κ) ⊗ₜ[P] kD k P x):=by
      rw[cotToKaehler_apply,x8,b0,a9]
      have h1:algebraMap P κ (pA x g.derivative)=pA α g.derivative:=(Polynomial.aeval_algebraMap_apply κ x g.derivative).symm
      have h2:(pA x g.derivative) • (1:κ)=pA α g.derivative:=by
        rw[i2,mul_one,h1]
      rw[h2,a9,smul_eq_mul,mul_one]
    refine⟨(pA α g.derivative)⁻¹ •
      (mI P).toCotangent ⟨pA x g,hgx⟩,?_⟩
    rw[map_smul,himg,inv_smul_smul₀ x3]
private theorem zs {k:Type u} [Field k] [PerfectField k]
  (P:Type u) [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [Algebra k P]
  [aF k P] [mE P Ω[P⁄k]] [mF P Ω[P⁄k]]
  [mF k (rF P)]
  {r:ℕ} (f:Fin r→mI P)
  (hli:LinearIndependent (rF P) (fun i=>(mI P).toCotangent (f i))) :
  aF k (P⧸iS (tR (fun i=>(f i).1))):=by
 let κ:=rF P
 let I:Ideal P:=iS (tR (fun i=>(f i).1))
 have x1:I≤mI P:=by
  rw[d7];rintro _ ⟨i,rfl⟩;exact(f i).2
 have hIn:I ≠ ⊤:=ne_of_lt (lt_of_le_of_lt x1 (maximalIdeal.isMaximal P).lt_top)
 have:Nontrivial (P⧸I):=g8.mpr hIn
 have:IsLocalRing (P⧸I):=IsLocalRing.of_surjective' (qM I) qS
 let πκ:P⧸I→+* κ:=b1 I (algebraMap P κ)
  (fun x hx=>(lZ _).mpr (x1 hx))
 let _:Algebra (P⧸I) κ:=πκ.toAlgebra
 have:IsScalarTower P (P⧸I) κ:=f0 (fun _=>rfl)
 have hmax:mI (P⧸I)≤rH (algebraMap (P⧸I) κ):=by
  intro q hq
  obtain⟨x,rfl⟩:=qS q
  rw[RingHom.mem_ker]
  change lR P x=0
  rw[lZ]
  by_contra hxnot
  have hu:IsUnit x:=Aj.mp hxnot
  exact Aj.mpr (hu.map (qM I)) hq
 have x2:gS (algebraMap P (P⧸I)):=qS
 have hker:rH (algebraMap P (P⧸I))=I:=qK
 have hfg:(rH (algebraMap P (P⧸I))).FG:=hker▸IsNoetherian.noetherian _
 rw[A0 P κ x2 hfg hmax,←Bz,eq_bot_iff]
 intro z hz
 have hgen : ∀y:rH (algebraMap P (P⧸I)),∃a:Fin r→P,y.1 = ∑ i:Fin r,a i*(f i).1:=by
  intro y
  have hyI:y.1∈I:=(a3).mp y.2
  rw[Ideal.mem_span_range_iff_exists_fun] at hyI
  obtain⟨a,ha⟩:=hyI
  exact⟨a,ha.symm⟩
 have x0 : ∀i:Fin r,(f i).1∈rH (algebraMap P (P⧸I)) :=
  fun i=>by rw[hker];exact iB ⟨i,rfl⟩
 have x3 : ∃c:Fin r→κ,z = ∑ i:Fin r,c i ⊗ₜ[P] (⟨(f i).1,x0 i⟩:rH (algebraMap P (P⧸I))):=by
  refine AB z ⟨0, by simp⟩ ?_ ?_
  ·intro c y
   obtain⟨a,ha⟩:=hgen y
   refine⟨fun i=>c*algebraMap P κ (a i),?_⟩
   have hy:y = ∑ i:Fin r,a i •
     (⟨(f i).1,x0 i⟩:rH (algebraMap P (P⧸I))):=by
    apply eU
    simpa using ha
   rw[hy,B8]
   refine sC rfl fun i _=>?_
   dsimp only;rw[b0,a9,i2,mul_comm _ c]
  ·rintro u v ⟨cu,rfl⟩ ⟨cv,rfl⟩
   refine⟨cu+cv,?_⟩
   rw[←B4]
   exact sC rfl fun i _=>(TensorProduct.add_tmul (cu i) (cv i) _).symm
 obtain⟨c,rfl⟩:=x3
 have hz0:A4 k (P⧸I) P κ (∑ i:Fin r,c i ⊗ₜ[P] ⟨(f i).1,x0 i⟩)=0:=Cb.mp hz
 rw[map_sum] at hz0
 have hsum:cotToKaehler (k:=k) P (∑ i:Fin r,c i • (mI P).toCotangent (f i))=0:=by
  rw[map_sum]
  convert hz0 using 2 with i
  rw[map_smul,cotToKaehler_apply,A2]
  rfl
 have hc0 : ∀i:Fin r,c i=0:=e5.mp hli c
   ((yd (k:=k) P).1 (by rwa[map_zero]))
 simp[hc0]
private theorem yt {k:Type u} [Field k] [PerfectField k]
  (P:Type u) [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [Algebra k P]
  [aF k P] [mE P Ω[P⁄k]] [mF P Ω[P⁄k]]
  [mF k (rF P)]
  (a:P) (ha:a∉mI P^2) :
  aF k (P⧸iS {a}):=by
 by_cases ham:a∈mI P
 ·have hne:(mI P).toCotangent ⟨a,ham⟩≠0:=by
   rwa[ne_eq,b5]
  have hli:LinearIndependent (rF P)
    (fun _:Fin 1=>(mI P).toCotangent ⟨a,ham⟩) :=
   e5.mpr fun g hg i=>by fin_cases i;exact(smul_eq_zero.mp (by simpa using hg)).resolve_right hne
  have x0:tR (fun _:Fin 1=>a)={a}:=by ext x;simp
  have hsm:=zs (k:=k) P (fun _:Fin 1=>⟨a,ham⟩) hli
  rwa[x0] at hsm
 ·have htop:iS ({a}:Set P) = ⊤:=iE _ (iB rfl)
    (Aj.mp ham)
  have:Subsingleton (P⧸iS {a}):=b9.mpr htop
  infer_instance
private theorem yU {k:Type u} [Field k] [PerfectField k]
  (P:Type u) [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [Algebra k P]
  [aF k P] [mE P Ω[P⁄k]] [mF P Ω[P⁄k]]
  [mF k (rF P)]
  (a b:P)
  (hli : ∀(ha:a∈mI P) (hb:b∈mI P),LinearIndependent (rF P)
    ![(mI P).toCotangent ⟨a,ha⟩,(mI P).toCotangent ⟨b,hb⟩]) :
  aF k (P⧸iS {a,b}):=by
 by_cases ha:a∈mI P
 ·by_cases hb:b∈mI P
  ·let f:Fin 2→mI P:=![⟨a,ha⟩,⟨b,hb⟩]
   have x1:tR (fun i=>(f i).1)={a,b}:=by
    ext x;simp[f,Fin.exists_fin_two,eq_comm]
   have x0:LinearIndependent (rF P)
     (fun i:Fin 2=>(mI P).toCotangent (f i)):=by
    convert hli ha hb using 1
    ext i;fin_cases i <;> rfl
   have hsm:=zs (k:=k) P f x0
   rwa[x1] at hsm
  ·have htop:iS ({a,b}:Set P) = ⊤:=iE _ (iB (Or.inr rfl))
     (Aj.mp hb)
   have:Subsingleton (P⧸iS {a,b}):=b9.mpr htop
   infer_instance
 ·have htop:iS ({a,b}:Set P) = ⊤:=iE _ (iB (Or.inl rfl))
    (Aj.mp ha)
  have:Subsingleton (P⧸iS {a,b}):=b9.mpr htop
  infer_instance
private theorem y4 {k:Type u} [Field k] {n:ℕ}
  (J:Ideal (MP (Fin n) k))
  (hmax : ∀(m:Ideal (MP (Fin n) k⧸J)) [m.IsMaximal],aF k (lP m)) :
  aS k (MP (Fin n) k⧸J):=by
 let A:=MP (Fin n) k⧸J
 have:Algebra.FinitePresentation k A:=Algebra.FinitePresentation.of_finiteType.mp inferInstance
 refine⟨?_,inferInstance⟩
 rw[←Algebra.smoothLocus_eq_univ_iff]
 by_contra hne
 have hcl:IsClosed (Algebra.smoothLocus k A)ᶜ:=(Algebra.isOpen_smoothLocus (R:=k) (A:=A)).isClosed_compl
 obtain⟨p,hp⟩:=Set.nonempty_compl.mpr hne
 obtain⟨I,hI⟩:=(PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hcl
 have hpI:I≤p.asIdeal:=(PrimeSpectrum.mem_zeroLocus _ _).mp (hI▸hp)
 have x1:I ≠ ⊤:=fun ht=>p.isPrime.ne_top (top_le_iff.mp (ht▸hpI))
 obtain⟨m,hm,hIm⟩:=iX I x1
 have x0:(⟨m,hm.isPrime⟩:PrimeSpectrum A)∈(Algebra.smoothLocus k A)ᶜ:=by
  rw[hI];exact hIm
 apply x0
 change Algebra.IsSmoothAt k m
 exact hmax m
private def IsGoodLocalPair (P:Type u) [CommRing P] [IsLocalRing P] (a b:P⧸mI P^2):Prop:=a≠0∧b≠0 ∧ ∀(x y:P),qM _ x=a→qM _ y=b → ∀(hx:x∈mI P) (hy:y∈mI P),LinearIndependent (rF P)
     ![(mI P).toCotangent ⟨x,hx⟩,(mI P).toCotangent ⟨y,hy⟩]
private noncomputable def z04 {k:Type u} [Field k]
  (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P] :
  (P⧸mI P^2)→ₗ[k] rF P :=
 (Ideal.Quotient.factorₐ k (e6 (I:=mI P) (by norm_num))).toLinearMap
private noncomputable def yn {k:Type u} [Field k]
    (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P] :
    cS P≃ₗ[k] CJ (z04 (k:=k) P) :=
  let rep:cS P→mI P :=
    fun v=>eC (b4 (mI P) v)
  have hrep : ∀v,(mI P).toCotangent (rep v)=v :=
    fun v=>eS (b4 (mI P) v)
  have hmk : ∀x:mI P,qM (mI P^2) (rep ((mI P).toCotangent x)).1=qM (mI P^2) x.1:=fun x =>
    d5.mpr<|(b5 (mI P)
      (rep ((mI P).toCotangent x) - x)).mp<|by
      rw[map_sub,hrep,sub_self]
  let x0:cS P→CJ (z04 (k:=k) P):=fun v =>
    ⟨qM (mI P^2) (rep v).1,Cb.mpr (a3.mpr (rep v).2)⟩
  LinearEquiv.ofBijective
    { toFun:=x0
      map_add':=fun u v=>eU<|by
        change qM (mI P^2) (rep (u+v)).1=qM (mI P^2) (rep u).1+qM (mI P^2) (rep v).1
        obtain⟨x,rfl⟩:=b4 _ u
        obtain⟨y,rfl⟩:=b4 _ v
        rw[←map_add,hmk,hmk,hmk];rfl
      map_smul':=fun r u=>eU<|by
        change qM (mI P^2) (rep (r • u)).1=r • qM (mI P^2) (rep u).1
        obtain⟨x,rfl⟩:=b4 _ u
        have hsm:r • (mI P).toCotangent x=(mI P).toCotangent (algebraMap k P r • x):=by
          rw[map_smul,algebraMap_smul]
        rw[hsm,hmk,hmk,show(algebraMap k P r • x).1=r • x.1 from algebraMap_smul P r x.1]
        exact map_smul (qA k (mI P^2)) r x.1}
    ⟨fun u v huv=>by
      rw[←hrep u,←hrep v,←sub_eq_zero,←map_sub,b5]
      exact d5.mp (congrArg CU huv),
     fun ⟨q,hq⟩=>by
      obtain⟨x,rfl⟩:=qS q
      have hxm:x∈mI P:=a3.mp (Cb.mp hq)
      exact⟨(mI P).toCotangent ⟨x,hxm⟩,eU (hmk ⟨x,hxm⟩)⟩⟩
private lemma zR {k:Type u} [Field k]
  (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P] (x:mI P) :
  (yn (k:=k) P ((mI P).toCotangent x)).1=qM (mI P^2) x.1:=by
 let v:=(mI P).toCotangent x
 have hrep:=eS (b4 (mI P) v)
 exact d5.mpr ((b5 (mI P)
  (eC (b4 (mI P) v) - x)).mp
   (by rw[map_sub,hrep,sub_self]))
private lemma z0U {k:Type u} [Field k]
  (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
  [mF k (rF P)] [mF (rF P) (cS P)] :
  mF k (P⧸mI P^2)∧mK k (P⧸mI P^2)=(mK (rF P) (cS P)+1)*mK k (rF P):=by
 let π:=z04 (k:=k) P
 have hπ:gS π:=fun c =>
  let ⟨x,hx⟩:=qS c;⟨qM _ x,hx⟩
 let e:=yn (k:=k) P
 have:IsScalarTower k (rF P) (cS P):=IsScalarTower.of_algebraMap_smul fun r v=>by
   obtain⟨x,rfl⟩:=b4 _ v
   exact algebraMap_smul P r ((mI P).toCotangent x)
 have:mF k (cS P):=mF.trans (rF P) _
 have:mF k (CJ π):=BN e
 have:mF k ((P⧸mI P^2)⧸CJ π):=BN (π.quotKerEquivOfSurjective hπ).symm
 have hfin:mF k (P⧸mI P^2):=Module.Finite.of_submodule_quotient (CJ π)
 refine⟨hfin,?_⟩
 have hrn:=Ac π
 have hmul:=Module.finrank_mul_finrank k (rF P) (cS P)
 rw[Bb.mpr hπ,finrank_top,←e.finrank_eq,←hmul] at hrn
 linarith
private theorem y0 {k:Type u} [Field k] [Fintype k]
    (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
    [mF k (rF P)] [mF (rF P) (cS P)] :
    let e:ℕ:=mK k (rF P)
    let m:ℕ:=mK (rF P) (cS P)
    let Q:ℕ:=(fC k)^e
    Finite (P⧸mI P^2)∧mK k (P⧸mI P^2)=(m+1)*e∧nC (P⧸mI P^2)=Q^(m+1)∧0 < nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // IsGoodLocalPair P ab.1 ab.2}∧((nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // ¬IsGoodLocalPair P ab.1 ab.2}:ℝ) / ((nC (P⧸mI P^2):ℝ)^2))≤3 / ((Q:ℝ)^(m+1)):=by
  classical
  have:Finite (rF P):=g2 k
  let fκ:Fintype (rF P):=fO (rF P)
  let e:ℕ:=mK k (rF P)
  let m:ℕ:=mK (rF P) (cS P)
  let Q:ℕ:=(fC k)^e
  have x4:nC (rF P)=Q:=by
    rw[nF,Az (K:=k)]
  have xj:2≤Q:=by
    rw[←x4,nF];exact fL
  have xw:(0:ℝ) < (Q:ℝ):=by positivity
  let V:=P⧸mI P^2
  let π:V→ₗ[k] rF P:=z04 (k:=k) P
  let eKer:cS P≃ₗ[k] CJ π:=yn (k:=k) P
  obtain⟨hVmodfin,hVfr⟩:=z0U (k:=k) P
  have xk:Finite V:=g2 k
  have hVcard:nC V=Q^(m+1):=by
    let _:Fintype V:=fO V
    rw[nF,Az (K:=k),hVfr,mul_comm,pow_mul]
  have xi:nC (cS P)=Q^m:=by
    have:Finite (cS P):=g2 (rF P)
    let _:Fintype (cS P):=fO (cS P)
    rw[nF,Az (K:=rF P),←nF,x4]
  have hKcard:nC (CJ π)=Q^m:=by
    rw[←Nat.card_congr eKer.toEquiv,xi]
  let _:Fintype V:=fO V
  have:Finite (cS P):=g2 (rF P)
  let _:Fintype (cS P):=fO (cS P)
  let nonKer:Finset V:=Finset.univ.filter (fun a=>π a≠0)
  let kerNz:Finset V:=Finset.univ.filter (fun a=>π a=0∧a≠0)
  have xh:fC V=Q^(m+1):=by rwa[←nF]
  have x9:(Finset.univ.filter (fun a:V=>π a=0)).card=Q^m:=by
    rw[←hKcard,nF]
    exact(fS (fun a:V=>π a=0)).symm
  have x6:nonKer.card=Q^(m+1) - Q^m:=by
    have:=i3 (s:=(sU:Finset V))
      (fun a:V=>π a=0)
    rw[e7,xh,x9] at this
    change (Finset.univ.filter (fun a:V=>¬ π a=0)).card=_
    omega
  have xf:kerNz.card=Q^m - 1:=by
    have h0:(0:V)∈Finset.univ.filter (fun a:V=>π a=0):=by simp
    have heq:kerNz=(Finset.univ.filter (fun a:V=>π a=0)).erase 0:=by
      ext a;simp[kerNz,and_comm]
    rw[heq,AP h0,x9]
  let liPairs:Finset (V × V):=(kerNz×ˢkerNz).filter (fun ab=>IsGoodLocalPair P ab.1 ab.2)
  let goodSet:Finset (V × V):=Finset.univ.filter (fun ab=>IsGoodLocalPair P ab.1 ab.2)
  have x3:goodSet.card=nonKer.card*nonKer.card+2*(kerNz.card*nonKer.card)+liPairs.card:=by
    have x0 : ∀a b:V,(a∈nonKer∧b∈nonKer)∨(a∈kerNz∧b∈nonKer)∨(a∈nonKer∧b∈kerNz)→IsGoodLocalPair P a b:=by
      intro a b h
      have hne:a≠0∧b≠0:=by
        rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
        · exact⟨fun h0=>(a2.mp ha).2 (by simp[h0]),fun h0=>(a2.mp hb).2 (by simp[h0])⟩
        · exact⟨(a2.mp ha).2.2,fun h0=>(a2.mp hb).2 (by simp[h0])⟩
        · exact⟨fun h0=>(a2.mp ha).2 (by simp[h0]),(a2.mp hb).2.2⟩
      refine⟨hne.1,hne.2,fun x y hxa hyb hx hy=>False.elim ?_⟩
      have hpa:π a=0:=by rw[←hxa];exact(lZ _).mpr hx
      have hpb:π b=0:=by rw[←hyb];exact(lZ _).mpr hy
      rcases h with ⟨ha,_⟩ | ⟨_,hb⟩ | ⟨ha,_⟩
      · exact(a2.mp ha).2 hpa
      · exact(a2.mp hb).2 hpb
      · exact(a2.mp ha).2 hpa
    have heq:goodSet=(nonKer×ˢnonKer) ∪ ((kerNz×ˢnonKer) ∪ ((nonKer×ˢkerNz) ∪ liPairs)):=by
      ext ⟨a,b⟩
      simp only[goodSet,liPairs,nonKer,kerNz,a2,sV,true_and,Finset.mem_union,b6]
      constructor
      · intro hg
        by_cases ha:π a=0 <;> by_cases hb:π b=0
        · exact Or.inr (Or.inr (Or.inr ⟨⟨⟨ha,hg.1⟩,⟨hb,hg.2.1⟩⟩,hg⟩))
        · exact Or.inr (Or.inl ⟨⟨ha,hg.1⟩,hb⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨ha,⟨hb,hg.2.1⟩⟩))
        · exact Or.inl ⟨ha,hb⟩
      · rintro(h | h | h | ⟨_,hg⟩)
        · exact x0 a b (Or.inl ⟨by simpa[nonKer] using h.1, by simpa[nonKer] using h.2⟩)
        · exact x0 a b (Or.inr (Or.inl ⟨by simpa[kerNz] using h.1, by simpa[nonKer] using h.2⟩))
        · exact x0 a b (Or.inr (Or.inr ⟨by simpa[nonKer] using h.1, by simpa[kerNz] using h.2⟩))
        · exact hg
    have x2:Disjoint nonKer kerNz:=d9.mpr fun a ha hk=>(a2.mp ha).2 (a2.mp hk).2.1
    have hd3:Disjoint (nonKer×ˢkerNz) liPairs:=d9.mpr fun ab h1 h2 =>
        d9.mp x2 (b6.mp h1).1
          (b6.mp (a2.mp h2).1).1
    have hd2:Disjoint (kerNz×ˢnonKer) ((nonKer×ˢkerNz) ∪ liPairs):=d9.mpr fun ab h1 h2=>by
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact d9.mp x2 (b6.mp h2a).1 (b6.mp h1).1
        · exact d9.mp x2 (b6.mp h1).2
            (b6.mp (a2.mp h2b).1).2
    have hd1:Disjoint (nonKer×ˢnonKer) ((kerNz×ˢnonKer) ∪ ((nonKer×ˢkerNz) ∪ liPairs)):=d9.mpr fun ab h1 h2=>by
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact d9.mp x2 (b6.mp h1).1 (b6.mp h2a).1
        · rcases Finset.mem_union.mp h2b with h2c | h2d
          · exact d9.mp x2 (b6.mp h1).2 (b6.mp h2c).2
          · exact d9.mp x2 (b6.mp h1).1
              (b6.mp (a2.mp h2d).1).1
    rw[heq,At hd1,At hd2,At hd3,BH,BH,BH]
    ring
  have xr:(Q^m - 1)*(Q^m - Q)≤liPairs.card:=by
    rcases eq_or_lt_of_le (CV m) with hm0 | hmpos
    · simp[←hm0]
    ·
      let S2:Finset (cS P × cS P):=Finset.univ.filter (fun uv=>uv.1≠0 ∧ ∀c:rF P,uv.2≠c • uv.1)
      have xa:S2.card=(Q^m - 1)*(Q^m - Q):=by
        have xs:S2=(Finset.univ.erase (0:cS P)).biUnion
            (fun u=>(Finset.univ.filter (fun v:cS P =>
              ∀c:rF P,v≠c • u)).map
              ⟨fun v=>(u,v),fun _ _ h=>congrArg D2 h⟩):=by
          ext ⟨u,v⟩
          simp only[S2,a2,sV,true_and,d0,Cp,CF,and_true]
          exact⟨fun ⟨hu,hv⟩=>⟨u,hu,v,hv,rfl⟩,fun ⟨_,hu,_,hv,h⟩=>by cases h;exact⟨hu,hv⟩⟩
        rw[xs,Finset.card_biUnion (fun u₁ _ u₂ _ hne=>d9.mpr fun x h1 h2=>by
          obtain⟨v₁,_,rfl⟩:=CF.mp h1
          obtain⟨v₂,_,heq⟩:=CF.mp h2
          exact hne (congrArg Prod.fst heq).symm)]
        have hcc:fC (cS P)=Q^m:=by rwa[←nF]
        have xl : ∀u∈Finset.univ.erase (0:cS P),((Finset.univ.filter (fun v:cS P =>
              ∀c:rF P,v≠c • u)).map
              ⟨fun v=>(u,v),fun _ _ h=>congrArg D2 h⟩).card=Q^m - Q:=by
          intro u hu
          have xu:u≠0:=(Cp.mp hu).1
          rw[Finset.card_map]
          let line:Finset (cS P):=Finset.univ.image (fun c:rF P=>c • u)
          have xo:Finset.univ.filter (fun v:cS P=>∀c:rF P,v≠c • u)=sU \ line:=by
            ext v;simp[line,eq_comm]
          have xg:line.card=Q:=by
            rw[Finset.card_image_of_injective _ (fun c₁ c₂ h =>
              by_contra fun hne=>xu ((smul_eq_zero.mp (by rw[sub_smul,h,sub_self])).resolve_left
                (sub_ne_zero.mpr hne))),
              e7,←nF,x4]
          rw[xo,Finset.card_sdiff,Finset.inter_univ,e7,hcc,xg]
        rw[sC rfl xl,Ck,AP (sV 0),e7,hcc,smul_eq_mul]
      rw[←xa]
      refine sJ (fun uv=>((eKer uv.1).1,(eKer uv.2).1)) ?_ ?_
      · rintro⟨u,v⟩ huv
        obtain⟨hu0,hv⟩:=a2.mp huv |>.2
        have hv0:v≠0:=fun h=>hv 0 (by simp[h])
        have huK:(eKer u).1∈kerNz:=a2.mpr
          ⟨sV _,(eKer u).2,fun h=>hu0 (eKer.injective (eU (by simpa using h)))⟩
        have hvK:(eKer v).1∈kerNz:=a2.mpr
          ⟨sV _,(eKer v).2,fun h=>hv0 (eKer.injective (eU (by simpa using h)))⟩
        refine a2.mpr ⟨b6.mpr ⟨huK,hvK⟩,(a2.mp huK).2.2,(a2.mp hvK).2.2,?_⟩
        intro x y hxa hyb hx hy
        have hxu:(mI P).toCotangent ⟨x,hx⟩=u:=eKer.injective (eU ((zR P ⟨x,hx⟩).trans hxa))
        have hyv:(mI P).toCotangent ⟨y,hy⟩=v:=eKer.injective (eU ((zR P ⟨y,hy⟩).trans hyb))
        rw[hxu,hyv,e5]
        intro g hg
        rw[Co] at hg
        dsimp at hg
        by_cases hg1:g 1=0
        · rw[hg1,zero_smul,add_zero] at hg
          have hg0:g 0=0:=(smul_eq_zero.mp hg).resolve_right hu0
          intro i;fin_cases i <;> assumption
        · exfalso
          refine hv (-(g 1)⁻¹ * g 0) ?_
          have:g 1 • v = -(g 0 • u):=eq_neg_of_add_eq_zero_right hg
          calc v=(g 1)⁻¹ • (g 1 • v):=(inv_smul_smul₀ hg1 v).symm
            _=(-(g 1)⁻¹ * g 0) • u:=by rw[this,smul_neg,smul_smul,neg_mul,neg_smul]
      · rintro⟨u₁,v₁⟩ _ ⟨u₂,v₂⟩ _ h
        exact Prod.ext (eKer.injective (eU (congrArg Prod.fst h)))
          (eKer.injective (eU (congrArg D2 h)))
  have x8:0 < goodSet.card:=by
    have xp:0 < nonKer.card:=by
      rw[x6,pow_succ]
      have h1:1≤Q^m:=Nat.one_le_pow m Q (by omega)
      have h2:Q^m*1 < Q^m*Q:=Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    rw[x3];positivity
  have x5:nC {ab:V × V // IsGoodLocalPair P ab.1 ab.2}=goodSet.card:=by
    rw[nF,fS]
  have x7:nC {ab:V × V // ¬IsGoodLocalPair P ab.1 ab.2}=(Q^(m+1))^2 - goodSet.card:=by
    rw[nF,fS]
    have:=i3 (s:=(sU:Finset (V × V)))
      (fun ab:V × V=>IsGoodLocalPair P ab.1 ab.2)
    rw[e7,C1,xh,←pow_two] at this
    change (Finset.univ.filter (fun ab:V × V=>¬IsGoodLocalPair P ab.1 ab.2)).card=_
    change goodSet.card+_=_ at this
    omega
  refine⟨xk,hVfr,hVcard,x5▸x8,?_⟩
  rw[x7,hVcard]
  have xb:goodSet.card≤(Q^(m+1))^2:=by
    calc goodSet.card≤(sU:Finset (V × V)).card:=BO _
      _=(Q^(m+1))^2:=by rw[e7,C1,xh,pow_two]
  rw[CP xb,div_le_iff₀ (by positivity)]
  have hQr:(2:ℝ)≤(Q:ℝ):=by exact_mod_cast xj
  have xx:(1:ℝ)≤(Q:ℝ)^m:=one_le_pow₀ (by linarith)
  have x1:((nonKer.card:ℝ)^2+2*(kerNz.card:ℝ)*(nonKer.card:ℝ)+(((Q^m - 1)*(Q^m - Q):ℕ):ℝ))≤(goodSet.card:ℝ):=by
    have:nonKer.card*nonKer.card+2*(kerNz.card*nonKer.card)+(Q^m - 1)*(Q^m - Q)≤goodSet.card:=by omega
    have xc:((nonKer.card*nonKer.card+2*(kerNz.card*nonKer.card)+(Q^m - 1)*(Q^m - Q):ℕ):ℝ)≤(goodSet.card:ℝ):=by exact_mod_cast this
    rw[Nat.cast_add,Nat.cast_add,CT,CT,CT] at xc
    push_cast [pow_two] at xc ⊢
    linarith
  have xe:(nonKer.card:ℝ)=(Q:ℝ)^(m+1) - (Q:ℝ)^m:=by
    rw[x6,CP (g4 (by omega) (CW m))]
    push_cast;rfl
  have xd:(kerNz.card:ℝ)=(Q:ℝ)^m - 1:=by
    rw[xf,CP (Nat.one_le_pow m Q (by omega))]
    push_cast;rfl
  change ((((Q^(m+1))^2:ℕ):ℝ) - (goodSet.card:ℝ))≤(3 / (Q:ℝ)^(m+1))*(((Q^(m+1)):ℕ):ℝ)^2
  have xt:(3 / (Q:ℝ)^(m+1))*(((Q^(m+1)):ℕ):ℝ)^2=3*(Q:ℝ)^(m+1):=by
    push_cast;field_simp
  rw[xt]
  rcases m with _ | m'
  ·
    simp only[zero_add,pow_zero,pow_one] at xe xd x1 ⊢
    rw[xe,xd] at x1
    push_cast at x1 ⊢
    have hid:(Q:ℝ)^2 - ((Q:ℝ) - 1)^2=2*(Q:ℝ) - 1:=by ring
    linarith
  ·
    have xn:Q≤Q^(m'+1):=by
      simpa using g4 (by omega) (CQ m')
    have xq:1≤Q^(m'+1):=by omega
    have xv:(((Q^(m'+1) - 1)*(Q^(m'+1) - Q):ℕ):ℝ)=((Q:ℝ)^(m'+1) - 1)*((Q:ℝ)^(m'+1) - (Q:ℝ)):=by
      rw[CT,CP xq,CP xn];push_cast;rfl
    rw[xv,xe,xd] at x1
    push_cast
    have hA:(Q:ℝ)≤(Q:ℝ)^(m'+1):=by exact_mod_cast xn
    set A:ℝ:=(Q:ℝ)^(m'+1)
    have xm:(Q:ℝ)^(m'+1+1)=A*(Q:ℝ):=by rw[pow_succ]
    rw[xm] at x1 ⊢
    have hid:(A*(Q:ℝ))^2 - ((A*(Q:ℝ) - A)^2+2*(A - 1)*(A*(Q:ℝ) - A)+(A - 1)*(A - (Q:ℝ)))=3*(A*(Q:ℝ)) - A - (Q:ℝ):=by ring
    linarith
private theorem z0t {k:Type u} [Field k] [Fintype k]
  (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
  [mF k (rF P)] [mF (rF P) (cS P)] :
  let e:ℕ:=mK k (rF P)
  let m:ℕ:=mK (rF P) (cS P)
  let Q:ℕ:=(fC k)^e
  0 < nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // ab.1≠0∧ab.2≠0} ∧
  ((nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // ¬(ab.1≠0∧ab.2≠0)}:ℝ) / ((nC (P⧸mI P^2):ℝ)^2))≤2 / ((Q:ℝ)^(m+1)):=by
 classical
 obtain⟨hfin,_,hcard,_,_⟩:=y0 (k:=k) P
 let e:ℕ:=mK k (rF P)
 let m:ℕ:=mK (rF P) (cS P)
 let Q:ℕ:=(fC k)^e
 have:Finite (rF P):=g2 k
 let _:Fintype (rF P):=fO (rF P)
 have x2:2≤Q:=by
  have:fC (rF P)=Q:=Az (K:=k)
  rw[←this];exact fL
 let V:=P⧸mI P^2
 let _:Fintype V:=fO V
 have x4:fC V=Q^(m+1):=by rwa[←nF]
 have x3:2≤Q^(m+1):=le_trans x2 (by
  simpa using g4 (by omega) (CQ m))
 have hgood:nC {ab:V × V // ab.1≠0∧ab.2≠0}=(Q^(m+1) - 1)^2:=by
  rw[nF,fS]
  have:Finset.univ.filter (fun ab:V × V=>ab.1≠0∧ab.2≠0)=(Finset.univ.erase (0:V))×ˢ(Finset.univ.erase (0:V)):=by
   ext ⟨a,b⟩;simp
  rw[this,BH,AP (sV 0),e7,x4,pow_two]
 have hbad:nC {ab:V × V // ¬(ab.1≠0∧ab.2≠0)}=(Q^(m+1))^2 - (Q^(m+1) - 1)^2:=by
  rw[nF,fS]
  have h1:=i3 (s:=(sU:Finset (V × V)))
   (fun ab:V × V=>ab.1≠0∧ab.2≠0)
  rw[e7,C1,x4,←pow_two] at h1
  have h2:(Finset.univ.filter (fun ab:V × V=>ab.1≠0∧ab.2≠0)).card=(Q^(m+1) - 1)^2:=by
   rw[←fS,←nF,hgood]
  rw[h2] at h1
  omega
 refine⟨by rw[hgood];exact pow_pos (by omega) 2,?_⟩
 rw[hbad,hcard]
 set N:ℕ:=Q^(m+1)
 have hle:(N - 1)^2≤N^2:=BI (Nat.sub_le N 1) 2
 have x0:(((N^2 - (N - 1)^2:ℕ):ℝ))=(N:ℝ)^2 - ((N:ℝ) - 1)^2:=by
  rw[CP hle,Nat.cast_pow (N - 1) 2,CP (by omega:1≤N),CS]
  push_cast;rfl
 have x1:((Q:ℝ)^(m+1))=(N:ℝ):=by dsimp only[N];push_cast;rfl
 change (((N^2 - (N - 1)^2:ℕ):ℝ)) / ((N:ℝ)^2)≤(2:ℝ) / ((Q:ℝ)^(m+1))
 rw[x0,x1,div_le_iff₀ (by positivity)]
 have hNr:(2:ℝ)≤(N:ℝ):=by exact_mod_cast x3
 have x5:(2:ℝ) / (N:ℝ)*(N:ℝ)^2=2*(N:ℝ):=by field_simp
 rw[x5]
 have hid:(N:ℝ)^2 - ((N:ℝ) - 1)^2=2*(N:ℝ) - 1:=by ring
 linarith
private theorem yV {k:Type u} [Field k] [Fintype k]
    (P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
    [mF k (rF P)] [mF (rF P) (cS P)]
    (hm:1≤mK (rF P) (cS P)) :
    ∃a b:P⧸mI P^2,IsGoodLocalPair P a b∧(∀x:P,qM _ x=a→x∈mI P)∧(∀y:P,qM _ y=b→y∉mI P):=by
  have hnt:Nontrivial (cS P):=Module.nontrivial_of_finrank_pos (R:=rF P) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  obtain⟨v,hv⟩:=exists_ne (0:cS P)
  obtain⟨x,rfl⟩:=b4 _ v
  have hx2:x.1∉mI P^2:=by rwa[ne_eq,b5] at hv
  refine⟨qM _ x.1,qM _ 1,?_,?_,?_⟩
  · refine⟨fun h=>hx2 ((a3).mp h),fun h=>(maximalIdeal.isMaximal P).ne_top
        (iE _ (e6 (by norm_num)
          ((a3).mp h)) isUnit_one),
      fun x' y' _ hy' _ hy'm=>False.elim ?_⟩
    have x0:y' - 1∈mI P:=e6 (by norm_num) (d5.mp hy')
    have h1:(1:P)∈mI P:=by
      have:=(mI P).sub_mem hy'm x0;simp at this
    exact(maximalIdeal.isMaximal P).ne_top (iE _ h1 isUnit_one)
  · intro x' hx'
    have x0:x' - x.1∈mI P:=e6 (by norm_num) (d5.mp hx')
    have:=(mI P).add_mem x0 x.2
    simpa using this
  · intro y' hy' hy'm
    have x0:y' - 1∈mI P:=e6 (by norm_num) (d5.mp hy')
    have h1:(1:P)∈mI P:=by
      have:=(mI P).sub_mem hy'm x0;simp at this
    exact(maximalIdeal.isMaximal P).ne_top (iE _ h1 isUnit_one)
private theorem zA {k:Type u} [Field k]
    (P:Type u) [CommRing P] [IsDomain P] [IsLocalRing P] [Algebra k P]
    [aF k P] [mE P Ω[P⁄k]] [mF P Ω[P⁄k]]
    {a:P} (ha0:a≠0) (ham:a∈mI P)
    [aF k (P⧸iS {a})] :
    a∉mI P^2:=by
  intro ha2
  let κ:=rF P
  let I:Ideal P:=iS {a}
  have x3:I≤mI P:=by
    rw[d7];rintro _ rfl;exact ham
  have hIn:I ≠ ⊤:=ne_of_lt (lt_of_le_of_lt x3 (maximalIdeal.isMaximal P).lt_top)
  have:Nontrivial (P⧸I):=g8.mpr hIn
  have:IsLocalRing (P⧸I):=IsLocalRing.of_surjective' (qM I) qS
  let πκ:P⧸I→+* κ:=b1 I (algebraMap P κ)
    (fun x hx=>(lZ _).mpr (x3 hx))
  let _:Algebra (P⧸I) κ:=πκ.toAlgebra
  have:IsScalarTower P (P⧸I) κ:=f0 (fun _=>rfl)
  have hmax:mI (P⧸I)≤rH (algebraMap (P⧸I) κ):=by
    intro q hq
    obtain⟨x,rfl⟩:=qS q
    have hxm:x∈mI P:=by
      by_contra hnx
      exact Aj.mpr
        ((Aj.mp hnx).map (qM I)) hq
    exact(lZ _).mpr hxm
  have x1:rH (algebraMap P (P⧸I))=I:=qK
  have hfg:(rH (algebraMap P (P⧸I))).FG:=x1▸⟨{a}, by simp[I]⟩
  have x4:gS (algebraMap P (P⧸I)):=qS
  have hinj:=(A0
    P κ x4 hfg hmax).mp (inferInstance:aF k (P⧸I))
  let K:=rH (algebraMap P (P⧸I))
  let x0:K:=⟨a, by change a∈rH _;rw[x1];exact iB rfl⟩
  have himg:A4 k (P⧸I) P κ
      ((1:κ) ⊗ₜ[P] x0)=0:=by
    rw[A2,one_smul]
    change cotToKaehler (k:=k) P ((mI P).toCotangent ⟨a,ham⟩)=0
    rw[(b5 (mI P) ⟨a,ham⟩).mpr ha2,map_zero]
  have x5:((1:κ) ⊗ₜ[P] x0)=0:=hinj (himg.trans (map_zero _).symm)
  have hK : ∀y:K,∃u:P,y.1=a*u:=fun y =>
    b8.mp (by have hy:y.1∈rH _:=y.2;rwa[x1] at hy)
  let x2:κ ⊗[P] K→ₗ[P] κ:=TensorProduct.lift
      { toFun:=fun c =>
          { toFun:=fun y=>c*lR P (eC (hK y))
            map_add':=fun y₁ y₂=>by
              have heq:eC (hK (y₁+y₂))=eC (hK y₁)+eC (hK y₂):=mul_left_cancel₀ ha0 (by
                  rw[mul_add,←eS (hK y₁),←eS (hK y₂),←eS (hK (y₁+y₂))];rfl)
              rw[heq,map_add,mul_add]
            map_smul':=fun r y=>by
              have hy1:y.1=a*eC (hK y):=eS (hK y)
              have hry:r*y.1=a*eC (hK (r • y)):=eS (hK (r • y))
              have heq:eC (hK (r • y))=r*eC (hK y):=mul_left_cancel₀ ha0 (hry.symm.trans ((congrArg (r * ·) hy1).trans
                  (mul_left_comm r a _)))
              rw[heq,map_mul]
              change c*(lR P r*_)=lR P r*(c*_)
              rw[mul_left_comm]}
        map_add':=fun c₁ c₂=>LinearMap.ext fun _=>add_mul c₁ c₂ _
        map_smul':=fun r c=>LinearMap.ext fun _=>mul_assoc (lR P r) c _}
  have x6:eC (hK x0)=1:=mul_left_cancel₀ ha0 (by rw[←eS (hK x0),mul_one])
  have h1:x2 ((1:κ) ⊗ₜ[P] x0)=1:=by
    change (1:κ)*lR P (eC (hK x0))=1
    rw[x6,map_one,mul_one]
  have h0:x2 ((1:κ) ⊗ₜ[P] x0)=0:=by rw[x5,map_zero]
  exact zero_ne_one (h0.symm.trans h1)
end N2
namespace N3
open scoped BigOperators TensorProduct
open MvPolynomial IsLocalRing
private noncomputable local instance z1F {k:Type u} [Field k]
  {B:Type u} [CommRing B] [Algebra k B] :
  Module B Ω[B⁄k] :=
 inferInstance
private local instance z1v {k:Type u} [Field k]
  {B:Type u} [CommRing B] [Algebra k B] :
  SMulCommClass B B Ω[B⁄k] :=
 inferInstance
private local instance z1l {k:Type u} [Field k]
  {B:Type u} [CommRing B] [Algebra k B] :
  IsScalarTower B B Ω[B⁄k] :=
 inferInstance
private noncomputable local instance z1L {k:Type u} [Field k]
  {B:Type u} [CommRing B] [Algebra k B] (q:Ideal B) [q.IsPrime] :
  Module (lP q) Ω[lP q⁄k] :=
 inferInstance
private noncomputable local instance z1T {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime] :
  Algebra (lP q) (rF (lP q)) :=
 inferInstance
private noncomputable local instance z1S {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime] :
  Module (lP q) (rF (lP q)) :=
 inferInstance
private local instance z1K {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime] [Nontrivial (lP q)] :
  StrongRankCondition (lP q) :=
 commRing_strongRankCondition _
private noncomputable def pairCot (P:Type u) [CommRing P] [IsLocalRing P]
  {x y:P} (hx:x∈mI P) (hy:y∈mI P) :
  Fin 2→cS P :=
 ![(mI P).toCotangent ⟨x,hx⟩,(mI P).toCotangent ⟨y,hy⟩]
private structure P1Ctx (k:Type u) [Field k] where
  quotDim : ∀{n:ℕ},Ideal (MP (Fin n) k)→ℕ→ℕ
  quotDim_def : ∀{n:ℕ} (I:Ideal (MP (Fin n) k)) (M:ℕ),quotDim I M=mK k
      (↥(rD (Fin n) k M)⧸(I.restrictScalars k).comap (rD (Fin n) k M).subtype)
  idealHilbertPoly : ∀{n:ℕ},Ideal (MP (Fin n) k)→pY ℚ
  idealHilbertPoly_ev : ∀{n:ℕ} (I:Ideal (MP (Fin n) k)),∃M₀:ℕ,∀M≥M₀,(quotDim I M:ℚ)=(idealHilbertPoly I).eval (M:ℚ)
  poly_vanish_above : ∀{P:pY ℚ} {c:ℕ} {B:ℚ},(∃M₀:ℕ,1≤M₀ ∧ ∀M≥M₀,|P.eval (M:ℚ)| ≤ B*(M:ℚ)^c) → ∀j > c,P.coeff j=0
  poly_diff_coeff : ∀{P:pY ℚ} {c:ℕ},(∀j > c+1,P.coeff j=0) → ∀D:ℚ,(∀j > c,(P - P.comp (pX - pC D)).coeff j=0)∧(P - P.comp (pX - pC D)).coeff c=((c+1:ℕ):ℚ)*D*P.coeff (c+1)
  hdegQ_nonneg : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},(∀j > c,(idealHilbertPoly I).coeff j=0)→0≤(idealHilbertPoly I).coeff c
  hasDeg_mono : ∀{n c:ℕ} {I J:Ideal (MP (Fin n) k)},I≤J→(∀j > c,(idealHilbertPoly I).coeff j=0)→(∀j > c,(idealHilbertPoly J).coeff j=0)∧(idealHilbertPoly J).coeff c≤(idealHilbertPoly I).coeff c
  hasDeg_slice : ∀{n c D:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],(∀j > c+1,(idealHilbertPoly p).coeff j=0) → ∀{P:MP (Fin n) k},P.totalDegree≤D→P∉p → ∀j > c,(idealHilbertPoly (p⊔iS {P})).coeff j=0
  one_le_hdegQ_zero : ∀{n:ℕ} {I:Ideal (MP (Fin n) k)},I ≠ ⊤ → (∀j > 0,(idealHilbertPoly I).coeff j=0)→(1:ℚ)≤(idealHilbertPoly I).coeff 0
  isMaximal_of_hasDeg_zero : ∀{n:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],(∀j > 0,(idealHilbertPoly p).coeff j=0)→p.IsMaximal
  cotToKaehler : ∀(P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P],cS P→ₗ[rF P] rF P ⊗[P] Ω[P⁄k]
  cotToKaehler_apply : ∀(P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
    (x:mI P),
    cotToKaehler P ((mI P).toCotangent x)=(1:rF P) ⊗ₜ[P] kD k P x.1
  cotToKaehler_bij : ∀[PerfectField k] (P:Type u) [CommRing P] [IsLocalRing P]
    [IsNoetherianRing P] [Algebra k P] [aF k P]
    [mE P Ω[P⁄k]] [mF P Ω[P⁄k]] [mF k (rF P)],
    gB (cotToKaehler P)
private def z0u {k:Type u} [Field k] (ctx:P1Ctx k) {n:ℕ} (c:ℕ)
  (I:Ideal (MP (Fin n) k)):Prop :=
 ∀j > c,(ctx.idealHilbertPoly I).coeff j=0
private noncomputable def z1G {k:Type u} [Field k] (ctx:P1Ctx k) {n:ℕ} (c:ℕ)
  (I:Ideal (MP (Fin n) k)):ℚ :=
 (ctx.idealHilbertPoly I).coeff c
private def ExactDeg {k:Type u} [Field k] (ctx:P1Ctx k) {n:ℕ} (c:ℕ)
  (I:Ideal (MP (Fin n) k)):Prop :=
 z0u ctx c I ∧ ∀r < c,¬z0u ctx r I
private lemma yD {k:Type u} [Field k] (ctx:P1Ctx k) : ∀{c:ℕ} {P:pY ℚ},(∀j > c,P.coeff j=0)→0 < P.coeff c→(∃M₀:ℕ,∀M≥M₀,∃z:ℤ,P.eval (M:ℚ)=(z:ℚ))→(1:ℚ)≤(nK c:ℚ)*P.coeff c
  | 0,P,hhi,hpos,⟨M₀,hM⟩=>by
    have hdeg:P.natDegree=0:=B9 (a6.mpr hhi)
    have hP:P=pC (P.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero hdeg
    obtain⟨z,hz⟩:=hM M₀ le_rfl
    rw[hP,pK] at hz
    have x2:(0:ℤ) < z:=by exact_mod_cast (hz▸hpos:(0:ℚ) < (z:ℚ))
    have hz1:(1:ℚ)≤(z:ℚ):=by exact_mod_cast (Int.add_one_le_iff.mpr x2)
    simpa[Nat.factorial_zero,hz] using hz1
  | c+1,P,hhi,hpos,⟨M₀,hM⟩=>by
    obtain⟨hΔhi,hΔc⟩:=ctx.poly_diff_coeff hhi 1
    have x1:0 < (P - P.comp (pX - pC 1)).coeff c:=by
      rw[hΔc,mul_one];positivity
    have x0 : ∃M₁:ℕ,∀M≥M₁,∃z:ℤ,(P - P.comp (pX - pC 1)).eval (M:ℚ)=(z:ℚ):=by
      refine⟨M₀+1,fun M hM1=>?_⟩
      obtain⟨z₁,hz₁⟩:=hM M (by omega)
      obtain⟨z₂,hz₂⟩:=hM (M - 1) (by omega)
      refine⟨z₁ - z₂,?_⟩
      have x3:((M - 1:ℕ):ℚ)=(M:ℚ) - 1:=by
        rw[CP (by omega:1≤M),CS]
      simp[pS,Polynomial.eval_comp,hz₁,←x3,hz₂]
    have ih:=yD ctx hΔhi x1 x0
    rw[hΔc,mul_one,←mul_assoc,show(nK c:ℚ)*((c+1:ℕ):ℚ)=(nK (c+1):ℚ) by
        rw[Nat.factorial_succ];push_cast;ring] at ih
    exact ih
private lemma exactDeg_hdegQ_ge {k:Type u} [Field k] (ctx:P1Ctx k) {n c:ℕ}
  {I:Ideal (MP (Fin n) k)} (hI:I ≠ ⊤) (hd:ExactDeg ctx c I) :
  (1:ℚ)≤(nK c:ℚ)*z1G ctx c I:=by
 rcases c with _ | c
 ·simpa[z1G,Nat.factorial_zero] using ctx.one_le_hdegQ_zero hI hd.1
 ·have hnn:0≤z1G ctx (c+1) I:=ctx.hdegQ_nonneg hd.1
  have hne:z1G ctx (c+1) I≠0:=by
   intro h0
   refine hd.2 c (Nat.lt_succ_self c) fun j hj=>?_
   rcases eq_or_lt_of_le (C6 hj) with rfl | hgt
   ·exact h0
   ·exact hd.1 j hgt
  obtain⟨M₀,hM₀⟩:=ctx.idealHilbertPoly_ev I
  exact yD ctx hd.1 (lt_of_le_of_ne hnn hne.symm)
   ⟨M₀,fun M hM=>⟨(ctx.quotDim I M:ℤ), by rw[Int.cast_natCast,←hM₀ M hM]⟩⟩
private def yL {k:Type u} [Field k] {n:ℕ}
  (p:Ideal (MP (Fin n) k)) (E:Finset (Fin n)):Prop :=
 ∀i:Fin n,i∉E → ∃(d:ℕ) (c:ℕ→MP (Fin n) k),1≤d∧(∀t≤d,(c t).vars⊆E)∧c d∉p ∧ ∑ t∈sA (d+1),c t*X i^t∈p
private def zX {k:Type u} [Field k] {n:ℕ}
  (p:Ideal (MP (Fin n) k)) (E:Finset (Fin n)):Prop :=
 ∀f:MP (Fin n) k,f.vars⊆E→f∈p→f=0
private lemma zd {k:Type u} [Field k] {n:ℕ}
  {f:MP (Fin n) k} {E:Finset (Fin n)} (hf:f.vars⊆E)
  {u:Fin n →₀ ℕ} (hu:u∈f.support) {i:Fin n} (hi:i∉E):u i=0:=by
 by_contra hne
 exact hi (hf ((mem_vars_iff_mem_support i).mpr ⟨u,hu,dS.mpr hne⟩))
private lemma z08 {k:Type u} [Field k] {n:ℕ} {ι:Type*}
    (s:Finset ι) (f:ι→MP (Fin n) k) (E:Finset (Fin n))
    (h : ∀a∈s,(f a).vars⊆E):(∏ a∈s,f a).vars⊆E:=by
  classical
  induction s using BE with
  | empty=>simp
  | insert a s ha ih =>
    rw[BV ha]
    exact(vars_mul _ _).trans (Finset.union_subset
      (h a (f5 a s))
      (ih fun b hb=>h b (f6 hb)))
private lemma yT {k:Type u} [Field k] (ctx:P1Ctx k) {n:ℕ}
    {p:Ideal (MP (Fin n) k)} [p.IsPrime] {E:Finset (Fin n)}
    (xa:yL p E):z0u ctx E.card p:=by
  classical
  let d:Fin n→ℕ:=fun i=>if hi:i∉E then (xa i hi).choose else 1
  let c:Fin n→ℕ→MP (Fin n) k:=fun i =>
    if hi:i∉E then (xa i hi).choose_spec.choose else 0
  have hd1 : ∀i,1≤d i:=fun i=>by
    by_cases hi:i∉E
    · simp only[d,dif_pos hi];exact(xa i hi).choose_spec.choose_spec.1
    · simp only[d,dif_neg hi];exact le_rfl
  have hcv : ∀i,i∉E → ∀t≤d i,(c i t).vars⊆E:=fun i hi t ht=>by
    simp only[c,d,dif_pos hi] at ht ⊢;exact(xa i hi).choose_spec.choose_spec.2.1 t ht
  have hcd : ∀i,i∉E→c i (d i)∉p:=fun i hi=>by
    simp only[c,d,dif_pos hi];exact(xa i hi).choose_spec.choose_spec.2.2.1
  have hrel : ∀i,i∉E → ∑ t∈sA (d i+1),c i t*X i^t∈p:=fun i hi=>by
    simp only[c,d,dif_pos hi];exact(xa i hi).choose_spec.choose_spec.2.2.2
  let Ec:Finset (Fin n):=Finset.univ.filter (· ∉ E)
  let cProd:MP (Fin n) k:=∏ i∈Ec,c i (d i)
  have xj:cProd∉p:=by
    have : ∀s:Finset (Fin n),(∀i∈s,c i (d i)∉p)→(∏ i∈s,c i (d i))∉p:=by
      intro s;induction s using BE with
      | empty=>intro _ h1;exact Ideal.IsPrime.ne_top ‹p.IsPrime› (iE p (by simpa using h1) isUnit_one)
      | insert a s ha ih =>
        intro hs hmem
        rw[BV ha] at hmem
        exact(Ideal.IsPrime.mem_or_mem ‹p.IsPrime› hmem).elim
          (hs a (f5 a s))
          (ih fun b hb=>hs b (f6 hb))
    exact this Ec fun i hi=>hcd i (a2.mp hi).2
  have xb:cProd.vars⊆E:=z08 Ec _ E fun i hi=>hcv i (a2.mp hi).2 _ le_rfl
  let xz:ℕ:=Ec.sup fun i=>(sA (d i+1)).sup fun t=>(c i t).totalDegree
  let H:ℕ:=max 1 (cProd.totalDegree+xz)
  let S:ℕ:=2*H
  let Bbox:ℕ→Finset (Fin n →₀ ℕ):=fun N =>
    ((Cl fun i:Fin n=>sA (if i∈E then N+1 else d i)).image
      (fun f=>AM.symm f)).filter (fun a=>a.sum (fun _ e=>e)≤N)
  have x1 : ∀N (a:Fin n →₀ ℕ),a∈Bbox N↔(∀i∉E,a i < d i)∧a.sum (fun _ e=>e)≤N:=fun N a=>by
    simp only[Bbox,a2,i9,Fintype.mem_piFinset,e4]
    refine⟨fun ⟨⟨_,hf,hfa⟩,hdeg⟩=>⟨fun i hi=>by
      have:=hf i;rw[if_neg hi] at this;rwa[←hfa],hdeg⟩,
      fun ⟨hlt,hdeg⟩=>⟨⟨a,fun i=>?_,Finsupp.equivFunOnFinite.symm_apply_apply a⟩,hdeg⟩⟩
    by_cases hi:i∈E
    · rw[if_pos hi]
      have hle:a i≤a.sum (fun _ e=>e):=by
        by_cases hai:a i=0
        · omega
        · exact Bu (f:=fun j=>a j) (fun _ _=>CV _)
            (dS.mpr hai)
      omega
    · rw[if_neg hi];exact hlt i hi
  have x5 : ∀N,(Bbox N).card≤(∏ i∈Ec,d i)*(N+1)^E.card:=fun N=>by
    calc (Bbox N).card
        ≤ (Cl fun i:Fin n=>sA (if i∈E then N+1 else d i)).card:=(Finset.card_filter_le _ _).trans Finset.card_image_le
      _ = ∏ i:Fin n,(if i∈E then N+1 else d i):=by simp[Fintype.card_piFinset]
      _=(∏ i∈E,(N+1))*(∏ i∈Ec,d i):=by
          rw[←Finset.prod_filter_mul_prod_filter_not sU (· ∈ E)]
          congr 1
          · refine sP (by ext i;simp) fun i hi=>if_pos (by simpa using hi)
          · refine sP rfl fun i hi=>if_neg (a2.mp hi).2
      _=(∏ i∈Ec,d i)*(N+1)^E.card:=by rw[Finset.prod_const,mul_comm]
  let x0:ℕ→Submodule k (MP (Fin n) k):=fun N =>
    uS k ((fun a:Fin n →₀ ℕ=>(mO a (1:k):MP (Fin n) k)) ''
      (Bbox N:Set (Fin n →₀ ℕ)))
  have x3 : ∀{N₁ N₂},N₁≤N₂→x0 N₁≤x0 N₂:=fun hN =>
    Submodule.span_mono<|Set.image_mono fun a ha=>by
      have ⟨h1,h2⟩:=(x1 _ a).mp ha
      exact(x1 _ a).mpr ⟨h1,h2.trans hN⟩
  have x6 : ∀{N} (w:MP (Fin n) k),w.vars⊆E → ∀g∈x0 N,w*g∈x0 (N+w.totalDegree):=by
    intro N w hw g hg
    refine d8 ?_ (by simp)
      (fun x y _ _ hx hy=>by rw[mul_add];exact uA _ hx hy)
      (fun r x _ hx=>by rw[mul_smul_comm];exact uM _ r hx) hg
    rintro _ ⟨b,hb,rfl⟩
    obtain⟨hblt,hbdeg⟩:=(x1 N b).mp hb
    have hws:w*mO b 1 = ∑ u∈w.support,mO u (w.coeff u)*mO b 1:=by
      conv_lhs=>arg 1;rw[w.as_sum]
      exact CA _ _ _
    rw[hws]
    refine uN _ fun u hu=>?_
    have hwu:mO u (w.coeff u)*mO b 1=w.coeff u • mO (u+b) (1:k):=by
      rw[monomial_mul,mul_one,smul_monomial,smul_eq_mul,mul_one]
    rw[hwu]
    refine uM _ _ (uB ⟨u+b,(x1 _ _).mpr ⟨?_,?_⟩,rfl⟩)
    · intro i hi
      simp[C7,zd hw hu hi,hblt i hi]
    · have hud:u.sum (fun _ e=>e)≤w.totalDegree:=le_totalDegree hu
      rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl)];omega
  have x2 : ∀m:ℕ,(cProd^m).vars⊆E:=fun m=>by
    induction m with
    | zero=>simp
    | succ m ih =>
      rw[pow_succ];exact(vars_mul _ _).trans (Finset.union_subset ih xb)
  have x4 : ∀m:ℕ,(cProd^m).totalDegree≤m*cProd.totalDegree:=fun m=>by
    induction m with
    | zero=>simp
    | succ m ih =>
      rw[pow_succ,Nat.succ_mul]
      exact(totalDegree_mul _ _).trans (CG ih le_rfl)
  have xI : ∀K:ℕ,∀a:Fin n →₀ ℕ,∑ i∈Ec,a i=K → ∃g∈x0 (a.sum (fun _ e=>e)+S*K),cProd^K*mO a 1 - g∈p:=by
    intro K
    induction K using Nat.strong_induction_on with
    | h K ih =>
      intro a haK
      by_cases hall : ∀i∉E,a i < d i
      · have ha0:mO a (1:k)∈x0 (a.sum (fun _ e=>e)):=uB ⟨a,(x1 _ a).mpr ⟨hall,le_rfl⟩,rfl⟩
        have hmem:cProd^K*mO a 1∈x0 (a.sum (fun _ e=>e)+S*K):=x3 (by
            have:=x4 K
            have:cProd.totalDegree≤S:=by dsimp[S,H];omega
            have:K*cProd.totalDegree≤K*S:=BD K this
            linarith) (x6 (cProd^K) (x2 K) _ ha0)
        exact⟨cProd^K*mO a 1,hmem, by simp⟩
      · push Not at hall
        obtain⟨i,hiE,hdi⟩:=hall
        have x9:i∈Ec:=a2.mpr ⟨sV i,hiE⟩
        have hK1:1≤K:=by
          have:=hd1 i
          have:a i ≤ ∑ j∈Ec,a j:=Bu (fun _ _=>CV _) x9
          omega
        let a':Fin n →₀ ℕ:=a - dG i (d i)
        have xe:a=a'+dG i (d i):=by
          ext j;by_cases hj:j=i
          · subst hj;simp[a'];omega
          · simp[a',AW hj]
        have xf:(mO a (1:k):MP (Fin n) k)=X i^d i*mO a' 1:=by
          rw[xe,X_pow_eq_monomial,monomial_mul,one_mul,add_comm]
        let cRest:MP (Fin n) k:=∏ j∈Ec.erase i,c j (d j)
        have x7:cProd=c i (d i)*cRest:=(Bn Ec (fun j=>c j (d j)) x9).symm
        have xd:cRest.vars⊆E:=z08 _ _ E fun j hj =>
            hcv j (a2.mp (B0 hj)).2 _ le_rfl
        have xh:cRest.totalDegree≤cProd.totalDegree:=by
          have xB : ∀j∈Ec,c j (d j)≠0:=fun j hj h0 =>
            hcd j (a2.mp hj).2 (h0▸p.zero_mem)
          have h1:c i (d i)≠0:=xB i x9
          have h2:cRest≠0:=Finset.prod_ne_zero_iff.mpr fun j hj =>
            xB j (B0 hj)
          rw[x7,totalDegree_mul_of_isDomain h1 h2];omega
        have xs:c i (d i)*X i^d i - (- ∑ t∈sA (d i),c i t*X i^t)∈p:=by
          have hr:=hrel i hiE
          rw[Bi,add_comm] at hr
          rwa[sub_neg_eq_add]
        have xu:cProd^K*mO a 1 - (- ∑ t∈sA (d i),cProd^(K - 1)*((cRest*c i t)*mO (a'+dG i t) 1))∈p:=by
          have xw:cProd^K=cProd^(K - 1)*(c i (d i)*cRest):=by
            conv_lhs=>rw[←BU hK1,pow_succ]
            rw[←x7]
          have xG : - ∑ t∈sA (d i),cProd^(K - 1)*((cRest*c i t)*mO (a'+dG i t) 1)=cProd^(K - 1)*cRest*(- ∑ t∈sA (d i),c i t*X i^t)*mO a' 1:=by
            simp only[mul_neg,neg_mul,f9,CA]
            congr 1;refine sC rfl fun t _=>?_
            have:(mO (a'+dG i t) (1:k):MP (Fin n) k)=mO a' 1*X i^t:=by
              rw[X_pow_eq_monomial,monomial_mul,mul_one]
            rw[this];ring
          have xp:cProd^K*mO a 1=cProd^(K - 1)*cRest*(c i (d i)*X i^d i)*mO a' 1:=by
            rw[xw,xf];ring
          rw[xp,xG]
          have:cProd^(K - 1)*cRest*(c i (d i)*X i^d i)*mO a' 1 - cProd^(K - 1)*cRest*(- ∑ t∈sA (d i),c i t*X i^t)*mO a' 1=(cProd^(K - 1)*cRest*mO a' 1)*(c i (d i)*X i^d i - (- ∑ t∈sA (d i),c i t*X i^t)):=by
            ring
          rw[this];exact p.mul_mem_left _ xs
        let Ntarget:=a.sum (fun _ e=>e)+S*K
        have xy : ∀t∈sA (d i),∃gt∈x0 Ntarget,cProd^(K - 1)*((cRest*c i t)*mO (a'+dG i t) 1) - gt∈p:=by
          intro t ht
          have xA:t < d i:=e4.mp ht
          let w:MP (Fin n) k:=cRest*c i t
          have xi:w.vars⊆E:=(vars_mul _ _).trans
            (Finset.union_subset xd (hcv i hiE t (le_of_lt xA)))
          have xg:(c i t).totalDegree≤xz:=by
            refine le_trans ?_ (g1 (f:=fun j =>
              (sA (d j+1)).sup fun s=>(c j s).totalDegree) x9)
            exact g1 (f:=fun s=>(c i s).totalDegree) (e4.mpr (Nat.lt_succ_of_lt xA))
          have xq:w.totalDegree≤H:=((totalDegree_mul cRest (c i t)).trans (CG xh xg)).trans (le_max_right _ _)
          have xn : ∀u∈w.support,∃gu∈x0 Ntarget,cProd^(K - 1)*(mO u (w.coeff u)*mO (a'+dG i t) 1) - gu∈p:=by
            intro u hu
            let a'':Fin n →₀ ℕ:=u+(a'+dG i t)
            have xE : ∑ j∈Ec,a'' j=K - d i+t:=by
              have hu0 : ∑ j∈Ec,u j=0:=sZ fun j hj =>
                zd xi hu (a2.mp hj).2
              have hst : ∀m:ℕ,∑ j∈Ec,(dG i m:Fin n →₀ ℕ) j=m:=fun m=>by
                rw[Bt i (fun j _ hne=>AW hne) (fun h=>absurd x9 h),Finsupp.single_eq_same]
              have xv : ∑ j∈Ec,a'' j = ∑ j∈Ec,u j+(∑ j∈Ec,a' j+t):=by
                simp only[a'',C7,B4,hst t]
              have xH:K = ∑ j∈Ec,a' j+d i:=by
                rw[←haK,show(∑ j∈Ec,a j) = ∑ j∈Ec,(a' j+(dG i (d i):Fin n →₀ ℕ) j) from sC rfl fun j _=>congrArg (fun v:Fin n →₀ ℕ=>v j) xe,B4,hst (d i)]
              omega
            have xL:d i≤K:=hdi.trans (haK▸Bu (f:=fun j=>a j) (fun _ _=>CV _) x9)
            have x8:K - d i+t≤K - 1:=by omega
            obtain⟨g₀,hg₀,hpg₀⟩:=ih (K - d i+t) (by omega) a'' xE
            let rem:=(K - 1) - (K - d i+t)
            have xl:cProd^(K - 1)=cProd^rem*cProd^(K - d i+t):=by
              rw[←pow_add,BU x8]
            let gu:=w.coeff u • (cProd^rem*g₀)
            refine⟨gu,?_,?_⟩
            · refine uM _ _ (x3 ?_ (x6 _ (x2 rem) g₀ hg₀))
              have hud:u.sum (fun _ e=>e)≤H:=(le_totalDegree hu).trans xq
              have xF:a''.sum (fun _ e=>e)≤a.sum (fun _ e=>e)+H:=by
                have h1:a''.sum (fun _ e=>e)=u.sum (fun _ e=>e)+(a'.sum (fun _ e=>e)+t):=by
                  dsimp[a'']
                  rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),AQ rfl]
                have h2:a.sum (fun _ e=>e)=a'.sum (fun _ e=>e)+d i:=by
                  conv_lhs=>rw[xe]
                  rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),AQ rfl]
                omega
              have xJ:(cProd^rem).totalDegree≤rem*S:=(x4 rem).trans (BD rem (by dsimp[S,H];omega))
              have hH1:1≤H:=le_max_left _ _
              have xK:S=2*H:=rfl
              have xc:rem+(K - d i+t)=K - 1:=BU x8
              calc a''.sum (fun _ e=>e)+S*(K - d i+t)+(cProd^rem).totalDegree
                  ≤ (a.sum (fun _ e=>e)+H)+S*(K - d i+t)+S*rem:=by
                    linarith [mul_comm rem S]
                _=a.sum (fun _ e=>e)+H+S*(K - 1):=by
                    rw[add_assoc (a.sum _+H),←mul_add,add_comm (K - d i+t),xc]
                _≤a.sum (fun _ e=>e)+S*K:=by
                    have:S*(K - 1)+S=S*K:=by
                      rw[←mul_add_one,BU hK1]
                    omega
            · have hmc:mO u (w.coeff u)*mO (a'+dG i t) 1=C (w.coeff u)*mO a'' 1:=by
                simp[a'',monomial_mul,C_mul_monomial]
              have hgu:gu=C (w.coeff u)*cProd^rem*g₀:=by
                simp[gu,smul_eq_C_mul,mul_assoc]
              rw[hmc,xl,hgu]
              have:cProd^rem*cProd^(K - d i+t)*(C (w.coeff u)*mO a'' 1) - C (w.coeff u)*cProd^rem*g₀=(C (w.coeff u)*cProd^rem)*(cProd^(K - d i+t)*mO a'' 1 - g₀):=by
                ring
              rw[this];exact p.mul_mem_left _ hpg₀
          choose gu hgu using fun u:w.support=>xn u.1 u.2
          refine⟨∑ u∈w.support.attach,gu u,uN _ fun u _=>(hgu u).1,?_⟩
          have xt:w = ∑ u∈w.support.attach,mO u.1 (w.coeff u.1):=by
            rw[C3 w.support (fun u=>mO u (w.coeff u))];exact w.as_sum
          have xp:cProd^(K - 1)*(w*mO (a'+dG i t) 1) = ∑ u∈w.support.attach,cProd^(K - 1)*(mO u.1 (w.coeff u.1)*mO (a'+dG i t) 1):=by
            conv_lhs=>arg 2;arg 1;rw[xt]
            simp only[CA,f9]
          rw[xp,←B6]
          exact p.sum_mem fun u _=>(hgu u).2
        choose gt hgt using fun t:sA (d i)=>xy t.1 t.2
        refine⟨- ∑ t∈(sA (d i)).attach,gt t,Submodule.neg_mem _ (uN _ fun t _=>(hgt t).1),?_⟩
        have xC:(- ∑ t∈sA (d i),cProd^(K - 1)*((cRest*c i t)*mO (a'+dG i t) 1)) - (- ∑ t∈(sA (d i)).attach,gt t)∈p:=by
          have hneg:=p.neg_mem (p.sum_mem (t:=(sA (d i)).attach) fun t _=>(hgt t).2)
          have h1:=C3 (sA (d i)) (fun t=>cProd^(K - 1)*((cRest*c i t)*mO (a'+dG i t) 1))
          rw[←h1]
          convert hneg using 1
          rw[B6];ring
        have:=p.add_mem xu xC
        simpa using this
  have xk : ∀M:ℕ,ctx.quotDim p M≤(∏ i∈Ec,d i)*((S+1)*M+1)^E.card:=fun M=>by
    have xm : ∀f∈rD (Fin n) k M,∃g∈x0 ((S+1)*M),cProd^M*f - g∈p:=by
      intro f hf
      have xr:f.totalDegree≤M:=(@rM (Fin n) k _ _ _).mp hf
      have xo : ∀a∈f.support,∃ga∈x0 ((S+1)*M),cProd^M*mO a (f.coeff a) - ga∈p:=by
        intro a ha
        have had:a.sum (fun _ e=>e)≤M:=(le_totalDegree ha).trans xr
        let K:=∑ i∈Ec,a i
        have hKM:K≤M:=(Finset.sum_le_univ_sum_of_nonneg fun _=>CV _).trans
          ((BG a _ (fun _=>rfl)).symm.le.trans had)
        obtain⟨g₀,hg₀,hpg₀⟩:=xI K a rfl
        refine⟨f.coeff a • (cProd^(M - K)*g₀),uM _ _ (x3 ?_ (x6 _ (x2 (M - K)) g₀ hg₀)),?_⟩
        · have h1:=(x4 (M - K)).trans
            (BD (M - K) (by dsimp[S,H];omega:cProd.totalDegree≤S))
          have h2:S*K+(M - K)*S=S*M:=by
            rw[mul_comm (M - K) S,←mul_add,add_comm K,BU hKM]
          calc a.sum (fun _ e=>e)+S*K+(cProd^(M - K)).totalDegree
              ≤ M+(S*K+(M - K)*S):=by omega
            _=(S+1)*M:=by rw[h2];ring
        · have hsp:cProd^M=cProd^(M - K)*cProd^K:=by
            rw[←pow_add,BU hKM]
          have hmc:mO a (f.coeff a)=C (f.coeff a)*mO a 1:=by
            rw[C_mul_monomial,mul_one]
          rw[hsp,hmc,smul_eq_C_mul]
          have:cProd^(M - K)*cProd^K*(C (f.coeff a)*mO a 1) - C (f.coeff a)*(cProd^(M - K)*g₀)=(C (f.coeff a)*cProd^(M - K))*(cProd^K*mO a 1 - g₀):=by ring
          rw[this];exact p.mul_mem_left _ hpg₀
      choose ga hga using fun a:f.support=>xo a.1 a.2
      refine⟨∑ a∈f.support.attach,ga a,uN _ fun a _=>(hga a).1,?_⟩
      have xx:cProd^M*f = ∑ a∈f.support.attach,cProd^M*mO a.1 (f.coeff a.1):=by
        rw[←f9,C3 f.support (fun a=>mO a (f.coeff a))]
        exact congrArg (cProd^M * ·) f.as_sum
      rw[xx,←B6]
      exact p.sum_mem fun a _=>(hga a).2
    let π:=(qA k p).toLinearMap
    let U:=(x0 ((S+1)*M)).map π
    have hUfin:mF k U:=by
      have:mF k (x0 ((S+1)*M)):=Module.Finite.span_of_finite k ((Bbox ((S+1)*M)).finite_toSet.image _)
      exact Module.Finite.map _ _
    have hUfr:mK k U≤(Bbox ((S+1)*M)).card:=by
      have:mF k (x0 ((S+1)*M)):=Module.Finite.span_of_finite k ((Bbox ((S+1)*M)).finite_toSet.image _)
      let xD:x0 ((S+1)*M)→ₗ[k] U :=
        { toFun:=fun x=>⟨π x.1,Submodule.mem_map_of_mem x.2⟩
          map_add':=fun x y=>eU (map_add π x.1 y.1)
          map_smul':=fun r x=>eU (map_smul π r x.1)}
      have hsc:mK k (x0 ((S+1)*M))≤(Bbox ((S+1)*M)).card:=by
        have hsp:x0 ((S+1)*M)=uS k (↑((Bbox ((S+1)*M)).image (fun a=>(mO a (1:k):MP (Fin n) k))):Set (MP (Fin n) k)):=by
          dsimp[x0];rw[Finset.coe_image]
        rw[hsp];exact(finrank_span_finset_le_card _).trans Finset.card_image_le
      exact(LinearMap.finrank_le_finrank_of_surjective (f:=xD)
        (fun ⟨_,g,hg,hgy⟩=>⟨⟨g,hg⟩,eU hgy⟩)).trans hsc
    let VM:=rD (Fin n) k M
    let WM:=(p.restrictScalars k).comap VM.subtype
    let φ0:VM→ₗ[k] U :=
      { toFun:=fun x=>⟨π (cProd^M*x.1), by
          obtain⟨g,hg,hpg⟩:=xm x.1 x.2
          exact⟨g,hg,(d5.mpr (by simpa[sub_eq_neg_add] using p.neg_mem hpg))⟩⟩
        map_add':=fun x y=>eU (by change π (cProd^M*(x.1+y.1))=π _+π _;rw[mul_add,map_add])
        map_smul':=fun r x=>eU (by change π (cProd^M*(r • x.1))=r • π (cProd^M*x.1);rw[mul_smul_comm];exact map_smul π r _)}
    let φ:(VM⧸WM)→ₗ[k] U:=Cx WM φ0 fun x hx=>eU<|(a3).mpr (p.mul_mem_left _ hx)
    have hinj:gI φ:=by
      rw[←Bz,eq_bot_iff]
      intro q hq
      obtain⟨x,rfl⟩:=uR WM q
      have hmem:cProd^M*x.1∈p:=(a3).mp (congrArg CU hq)
      exact(uK WM).mpr
        ((Ideal.IsPrime.mem_or_mem ‹p.IsPrime› hmem).resolve_left
          (fun hpM=>xj (Ideal.IsPrime.mem_of_pow_mem ‹p.IsPrime› M hpM)))
    rw[ctx.quotDim_def]
    exact(A7 hinj).trans
      (hUfr.trans (x5 ((S+1)*M)))
  obtain⟨M₀,hM₀⟩:=ctx.idealHilbertPoly_ev p
  let B:ℚ:=((∏ i∈Ec,d i:ℕ):ℚ)*((S+2:ℕ):ℚ)^E.card
  refine ctx.poly_vanish_above (B:=B) ⟨max M₀ 1,le_max_right _ _,fun M hM=>?_⟩
  have hM1:1≤M:=(le_max_right _ _).trans hM
  rw[←hM₀ M ((le_max_left _ _).trans hM),abs_of_nonneg (nP _)]
  have h1:(S+1)*M+1≤(S+2)*M:=by nlinarith
  have h2:ctx.quotDim p M≤(∏ i∈Ec,d i)*((S+2)^E.card*M^E.card):=(xk M).trans (BD _ (by rw[←Nat.mul_pow];exact BI h1 _))
  have h2q:(ctx.quotDim p M:ℚ)≤B*(M:ℚ)^E.card:=by
    have:(ctx.quotDim p M:ℚ)≤(((∏ i∈Ec,d i)*((S+2)^E.card*M^E.card):ℕ):ℚ):=by exact_mod_cast h2
    refine this.trans (le_of_eq ?_);simp[B];ring
  exact h2q
private lemma zN {k:Type u} [Field k] (ctx:P1Ctx k) {n c:ℕ}
    {p:Ideal (MP (Fin n) k)} {E:Finset (Fin n)} (hind:zX p E) (hdeg:z0u ctx c p) :
    E.card≤c:=by
  classical
  by_contra hlt
  have hce:c+1≤E.card:=by omega
  have x1:1≤E.card:=by omega
  have hlb : ∀L:ℕ,(L+1)^E.card≤ctx.quotDim p (E.card*L):=fun L=>by
    let idx:=E→Fin (L+1)
    let x0:idx→(Fin n →₀ ℕ):=fun f =>
      AM.symm (fun i=>if hi:i∈E then (f ⟨i,hi⟩).1 else 0)
    have hinj:gI x0:=fun f₁ f₂ h=>by
      funext ⟨i,hi⟩;apply Fin.ext
      have:=congrFun (congrArg AM h) i
      simpa[x0,hi] using this
    let M:=E.card*L
    let VM:=rD (Fin n) k M
    let WM:=(p.restrictScalars k).comap VM.subtype
    let vec:idx→VM⧸WM:=fun f=>Bc ⟨mO (x0 f) 1,(@rM (Fin n) k _ _ _).mpr<|by
        rw[totalDegree_monomial _ one_ne_zero,BG _ _ (fun _=>rfl)]
        calc ∑ i:Fin n,(x0 f) i
            = ∑ i∈E,(x0 f) i:=(Ca (g7 E)
                fun i _ hi=>by simp[x0,hi]).symm
          _ ≤ ∑ _i∈E,L:=sN fun i hi=>by
              change (if h:i∈E then (f ⟨i,h⟩).1 else 0)≤L;rw[dif_pos hi];exact Cc (f ⟨i,hi⟩).2
          _=E.card*L:=by simp⟩
    have hli:LinearIndependent k vec:=by
      rw[e5]
      intro r hr
      have hmem:(∑ f:idx,mO (x0 f) (r f))∈p:=by
        let x4:idx→VM:=fun f=>⟨mO (x0 f) 1,(@rM (Fin n) k _ _ _).mpr<|by
            rw[totalDegree_monomial _ one_ne_zero,BG _ _ (fun _=>rfl)]
            calc ∑ i:Fin n,(x0 f) i
                = ∑ i∈E,(x0 f) i:=(Ca (g7 E)
                    fun i _ hi=>by simp[x0,hi]).symm
              _ ≤ ∑ _i∈E,L:=sN fun i hi=>by
                  change (if h:i∈E then (f ⟨i,h⟩).1 else 0)≤L
                  rw[dif_pos hi];exact Cc (f ⟨i,hi⟩).2
              _=E.card*L:=by simp⟩
        have hq:Bc (p:=WM) (∑ f:idx,r f • x4 f)=0:=by
          rw[←WM.mkQ_apply,map_sum];simpa only[Submodule.mkQ_apply,map_smul] using hr
        have hm0:(∑ f:idx,r f • x4 f).1∈p:=(uK WM).mp hq
        rw[AddSubmonoidClass.coe_finsetSum] at hm0
        convert hm0 using 1
        exact sC rfl fun f _=>by
          change mO (x0 f) (r f)=r f • mO (x0 f) 1
          rw[smul_monomial,smul_eq_mul,mul_one]
      have x2:(∑ f:idx,mO (x0 f) (r f)).vars⊆E:=by
        intro i hi
        obtain⟨u,hu,hui⟩:=(mem_vars_iff_mem_support i).mp hi
        obtain⟨f,_,hfu⟩:=d0.mp (support_sum hu)
        have:u=x0 f:=Bx.mp (support_monomial_subset hfu)
        subst this
        by_contra hni
        exact(dS.mp hui) (by simp[x0,hni])
      have h0:=hind _ x2 hmem
      intro f₀
      have:=congrArg (coeff (x0 f₀)) h0
      simp only[coeff_sum,coeff_monomial,coeff_zero] at this
      rwa[Bt f₀ (fun f _ hne=>if_neg (hinj.ne hne)) (by simp),if_pos rfl]
        at this
    rw[ctx.quotDim_def]
    have:=hli.fintype_card_le_finrank
    simpa[idx] using this
  set P:=ctx.idealHilbertPoly p
  have x3:P.natDegree≤c:=a6.mpr hdeg
  let B:ℚ:=1 + ∑ j∈sA (c+1),|P.coeff j|
  have x6:0 < B:=lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (sG fun _ _=>abs_nonneg _))
  have x5 : ∀M:ℕ,1≤M→P.eval (M:ℚ)≤B*(M:ℚ)^c:=fun M hM1=>by
    rw[Polynomial.eval_eq_sum_range' (g3 x3)]
    calc ∑ j∈sA (c+1),P.coeff j*(M:ℚ)^j
        ≤ ∑ j∈sA (c+1),|P.coeff j| * (M:ℚ)^c:=sN fun j hj=>by
            have h1:P.coeff j*(M:ℚ)^j ≤ |P.coeff j| * (M:ℚ)^j:=mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            exact h1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by exact_mod_cast hM1) (by have:=e4.mp hj;omega))
              (abs_nonneg _))
      _=(∑ j∈sA (c+1),|P.coeff j|)*(M:ℚ)^c:=(CA ..).symm
      _≤B*(M:ℚ)^c:=mul_le_mul_of_nonneg_right (by dsimp[B];linarith) (by positivity)
  obtain⟨M₀,hM₀⟩:=ctx.idealHilbertPoly_ev p
  let L:ℕ:=max (max M₀ 1) (Nat.ceil (B*((E.card:ℚ)^c))+1)
  have hL1:1≤L:=(le_max_right M₀ 1).trans (le_max_left _ _)
  have hML:M₀≤E.card*L:=((le_max_left M₀ 1).trans (le_max_left _ _)).trans (Nat.le_mul_of_pos_left L x1)
  have h1q:((L+1:ℚ)^(c+1))≤P.eval ((E.card*L:ℕ):ℚ):=by
    have hpow:(L+1)^(c+1)≤(L+1)^E.card:=g4 (by omega) hce
    have:(((L+1)^(c+1):ℕ):ℚ)≤(ctx.quotDim p (E.card*L):ℚ):=by
      exact_mod_cast hpow.trans (hlb L)
    rw[hM₀ _ hML,Nat.cast_pow,Nat.cast_add,CS] at this;exact this
  have h2q:P.eval ((E.card*L:ℕ):ℚ)≤(B*(E.card:ℚ)^c)*(L:ℚ)^c:=(x5 (E.card*L) (Nat.mul_pos x1 hL1)).trans_eq (by push_cast;ring)
  have hLB:B*(E.card:ℚ)^c < (L+1:ℚ):=by
    have hle:Nat.ceil (B*(E.card:ℚ)^c)+1≤L:=le_max_right _ _
    have hcl:B*(E.card:ℚ)^c≤(Nat.ceil (B*(E.card:ℚ)^c):ℚ):=Nat.le_ceil _
    have:(Nat.ceil (B*(E.card:ℚ)^c):ℚ)+1≤(L:ℚ):=by exact_mod_cast hle
    linarith
  have h3q:(B*(E.card:ℚ)^c)*(L:ℚ)^c < (L+1:ℚ)^(c+1):=by
    calc (B*(E.card:ℚ)^c)*(L:ℚ)^c
        ≤ (B*(E.card:ℚ)^c)*((L:ℚ)+1)^c:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) c) (by positivity)
      _ < ((L:ℚ)+1)*((L:ℚ)+1)^c:=mul_lt_mul_of_pos_right hLB (pow_pos (by linarith:(0:ℚ) < (L:ℚ)+1) c)
      _=((L:ℚ)+1)^(c+1):=(pow_succ' _ _).symm
  linarith
private lemma y9 {k:Type u} [Field k] {n:ℕ}
  {p:Ideal (MP (Fin n) k)} {E:Finset (Fin n)} :
  zX p E↔AlgebraicIndependent k (fun j:E=>qM p (X j.1)):=by
 rw[algebraicIndependent_iff]
 refine⟨fun hind g hg=>?_,fun hai f hfv hfp=>?_⟩
 ·have hmem:rename (CU:E→Fin n) g∈p:=by
   refine(a3).mp ?_
   have:qM p (rename (CU:E→Fin n) g)=aeval (fun j:E=>qM p (X j.1)) g:=by
    change (qA k p) (rename CU g)=_
    rw[←AlgHom.comp_apply,rename_eq_aeval];congr 1;apply AX;intro j;simp
   rw[this,hg]
  have x0:(rename (CU:E→Fin n) g).vars⊆E:=(vars_rename _ _).trans (by intro i hi;obtain⟨j,_,rfl⟩:=i9.mp hi;exact j.2)
  exact rename_injective _ Subtype.val_injective (by rw[hind _ x0 hmem,map_zero])
 ·
  let g:MP E k:=∑ a∈f.support,mO (AM.symm fun j:E=>a j.1) (f.coeff a)
  have hrg:rename (CU:E→Fin n) g=f:=by
   conv_rhs=>rw[f.as_sum]
   simp only[g,map_sum,rename_monomial]
   refine sC rfl fun a ha=>congrArg (mO · (f.coeff a)) ?_
   ext i
   by_cases hi:i∈E
   ·change (Finsupp.mapDomain CU _) (⟨i,hi⟩:E).1=a i
    rw[B1 Subtype.val_injective];rfl
   ·rw[Finsupp.mapDomain_of_notMem_range,zd hfv ha hi]
    rintro⟨⟨j,hj⟩,rfl⟩;exact hi hj
  have x1:aeval (fun j:E=>qM p (X j.1)) g=0:=by
   have:aeval (fun j:E=>qM p (X j.1)) g=qM p (rename (CU:E→Fin n) g):=by
    change _=(qA k p) (rename CU g)
    rw[←AlgHom.comp_apply,rename_eq_aeval];congr 1;apply AX;intro j;simp
   rw[this,hrg];exact a3.mpr hfp
  rw[←hrg,hai g x1,map_zero]
private lemma z1w {k:Type u} [Field k] {n:ℕ}
  (f:MP (Fin n) k) (E:Finset (Fin n)) (i:Fin n) (hiE:i∉E)
  (hfv:f.vars⊆insert i E) :
  let d:=f.degreeOf i
  ∃c:ℕ→MP (Fin n) k,(∀t,(c t).vars⊆E)∧(f≠0→c d≠0)∧f = ∑ t∈sA (d+1),c t*X i^t:=by
 classical
 intro d
 let c:ℕ→MP (Fin n) k:=fun t =>
  ∑ a∈f.support.filter (fun a=>a i=t),mO (a.erase i) (f.coeff a)
 refine⟨c,fun t=>?_,fun hf0=>?_,?_⟩
 ·intro j hj
  obtain⟨u,hu,huj⟩:=(mem_vars_iff_mem_support j).mp hj
  obtain⟨a,ha,hau⟩:=d0.mp (support_sum hu)
  have hfa:=(a2.mp ha).1
  have hueq:u=a.erase i:=Bx.mp (support_monomial_subset hau)
  subst hueq
  have hji:j≠i:=fun h=>by subst h;exact dS.mp huj (by simp)
  have x0:j∈insert i E:=hfv ((mem_vars_iff_mem_support j).mpr ⟨a,hfa,dS.mpr<|by
   have:=dS.mp huj;rwa[Finsupp.erase_ne hji] at this⟩)
  exact(Finset.mem_insert.mp x0).resolve_left hji
 ·
  have hex : ∃a₀∈f.support,a₀ i=d:=by
   dsimp only[d];rw[degreeOf_eq_sup]
   obtain⟨a₀,ha₀,heq⟩:=Finset.exists_mem_eq_sup f.support
    (support_nonempty.mpr hf0) (fun a=>a i)
   exact⟨a₀,ha₀,heq.symm⟩
  obtain⟨a₀,ha₀,ha₀d⟩:=hex
  intro hcd0
  have hcf:=congrArg (coeff (a₀.erase i)) hcd0
  simp only[c,coeff_sum,coeff_monomial,coeff_zero] at hcf
  rw[Bt a₀
   (fun a ha hne=>if_neg fun he=>hne<|by
    ext j;by_cases hji:j=i
    ·subst hji;rw[(a2.mp ha).2,ha₀d]
    ·have:=congrArg (fun u=>u j) he;simpa[Finsupp.erase_ne hji] using this)
   (fun hnot=>absurd (a2.mpr ⟨ha₀,ha₀d⟩) hnot),
   if_pos rfl] at hcf
  exact(b2.mp ha₀) hcf
 ·conv_lhs=>rw[f.as_sum]
  simp only[c,CA]
  have x1 : ∀t₁∈sA (d+1),∀t₂∈sA (d+1),t₁≠t₂→Disjoint (f.support.filter fun a=>a i=t₁) (f.support.filter fun a=>a i=t₂) :=
   fun t₁ _ t₂ _ hne=>d9.mpr fun a h1 h2 =>
    hne ((a2.mp h1).2.symm.trans (a2.mp h2).2)
  rw[show(∑ t∈sA (d+1),∑ a∈f.support.filter (fun a=>a i=t),mO (a.erase i) (f.coeff a)*X i^t) = ∑ t∈sA (d+1),∑ a∈f.support.filter (fun a=>a i=t),mO (a.erase i) (f.coeff a)*X i^(a i) from sC rfl fun t _=>sC rfl fun a ha=>by
    rw[(a2.mp ha).2],←Finset.sum_biUnion x1]
  have x2:(sA (d+1)).biUnion (fun t=>f.support.filter (fun a=>a i=t))=f.support:=by
   ext a;simp only[d0,e4,a2]
   exact⟨fun ⟨_,_,ha,_⟩=>ha,fun ha=>⟨a i,g3 (monomial_le_degreeOf i ha),ha,rfl⟩⟩
  rw[x2]
  refine sC rfl fun a _=>?_
  rw[X_pow_eq_monomial,monomial_mul,mul_one]
  refine congrArg (fun e=>mO e (coeff a f)) (Finsupp.ext fun j=>?_)
  by_cases hji:j=i
  ·subst hji;simp
  ·simp only[C7,Finsupp.erase_ne hji]
   rw[AW hji,add_zero]
private lemma zU {k:Type u} [Field k] {n:ℕ}
    (p:Ideal (MP (Fin n) k)) [p.IsPrime] :
    ∃E:Finset (Fin n),zX p E∧yL p E∧IsTranscendenceBasis k (fun j:E=>qM p (X j.1)):=by
  classical
  have hemp:zX p ∅:=fun f hfv hfp=>by
    have hfC:f=C (coeff 0 f):=by
      conv_lhs=>rw[f.as_sum]
      by_cases h0:(0:Fin n →₀ ℕ)∈f.support
      · have x2:f.support={0}:=Finset.Subset.antisymm (fun a ha=>Bx.mpr<|by
          ext i;exact zd hfv ha (Finset.notMem_empty i))
          (Finset.singleton_subset_iff.mpr h0)
        rw[x2,Finset.sum_singleton];rfl
      · have x2:f.support = ∅:=Ai fun a ha=>by
          have:a=0:=by ext i;exact zd hfv ha (Finset.notMem_empty i)
          exact h0 (this▸ha)
        rw[x2,Finset.sum_empty,notMem_support_iff.mp h0,map_zero]
    rw[hfC] at hfp ⊢
    by_cases hr:coeff 0 f=0
    · simp[hr]
    · exact absurd (iE p hfp ((IsUnit.mk0 _ hr).map C))
        (Ideal.IsPrime.ne_top ‹p.IsPrime›)
  let S:Finset (Finset (Fin n)):=Finset.univ.filter (zX p)
  have x4:S.Nonempty:=⟨∅,a2.mpr ⟨sV _,hemp⟩⟩
  obtain⟨E,hES,hmax⟩:=S.exists_max_image Finset.card x4
  have hEind:zX p E:=(a2.mp hES).2
  have hEalg:yL p E:=fun i hiE=>by
    have hnot : ¬zX p (insert i E):=fun hins=>by
      have:=hmax (insert i E) (a2.mpr ⟨sV _,hins⟩)
      rw[Finset.card_insert_of_notMem hiE] at this;omega
    unfold zX at hnot;push Not at hnot
    obtain⟨f,hfv,hfp,hf0⟩:=hnot
    obtain⟨c,hcv,hcd0,hfeq⟩:=z1w f E i hiE hfv
    have x0:c (f.degreeOf i)∉p:=fun hcp=>hcd0 hf0 (hEind _ (hcv _) hcp)
    have hd1:1≤f.degreeOf i:=by
      by_contra hd0
      have hdz:f.degreeOf i=0:=by omega
      rw[hdz,Finset.range_one,Finset.sum_singleton,pow_zero,mul_one] at hfeq
      exact x0 (hdz▸hfeq▸hfp)
    exact⟨f.degreeOf i,c,hd1,fun t _=>hcv t,x0,hfeq▸hfp⟩
  refine⟨E,hEind,hEalg,?_⟩
  have hai:=y9.mp hEind
  rw[hai.isTranscendenceBasis_iff_isAlgebraic]
  let A₀:=Algebra.adjoin k (tR fun j:E=>qM p (X j.1))
  have x1 : ∀g:MP (Fin n) k,g.vars⊆E→qM p g∈A₀:=by
    intro g hgv;rw[g.as_sum,map_sum]
    refine Subalgebra.sum_mem A₀ fun a ha=>?_
    rw[monomial_eq,map_mul]
    refine Subalgebra.mul_mem A₀ (by
      change algebraMap k _ (g.coeff a)∈A₀;exact A₀.algebraMap_mem _) ?_
    rw[Finsupp.prod,map_prod]
    refine Subalgebra.prod_mem A₀ fun j hj=>?_
    rw[map_pow]
    have hjE:j∈E:=hgv ((mem_vars_iff_mem_support j).mpr ⟨a,ha,hj⟩)
    exact Subalgebra.pow_mem A₀ (Bo ⟨⟨j,hjE⟩,rfl⟩) (a j)
  have x3 : ∀i:Fin n,IsAlgebraic A₀ (qM p (X i)):=fun i=>by
    by_cases hi:i∈E
    · exact isAlgebraic_algebraMap (⟨_,Bo ⟨⟨i,hi⟩,rfl⟩⟩:A₀)
    · obtain⟨d,c,_,hcv,hcd,hrel⟩:=hEalg i hi
      let cA:ℕ→A₀:=fun t=>if ht:t≤d then
        ⟨qM p (c t),x1 _ (hcv t ht)⟩ else 0
      let P:pY A₀:=∑ t∈sA (d+1),Polynomial.monomial t (cA t)
      refine⟨P,fun hP0=>hcd ?_,?_⟩
      · have:=congrArg (fun q:pY A₀=>(q.coeff d).1) hP0
        have hcf:P.coeff d=cA d:=by
          simp only[P,d6,AJ]
          rw[Bt d (fun t _ hne=>if_neg hne) (by simp),if_pos rfl]
        rw[hcf] at this
        simp only[cA,dif_pos (le_rfl:d≤d),Bl,ZeroMemClass.coe_zero] at this
        exact a3.mp this
      · simp only[P,map_sum,AK]
        have : ∑ x∈sA (d+1),(algebraMap A₀ _ (cA x))*(qM p (X i))^x=qM p (∑ x∈sA (d+1),c x*X i^x):=by
          rw[map_sum];refine sC rfl fun x hx=>by
            have hxd:x≤d:=Cc (e4.mp hx)
            have x5:algebraMap A₀ _ (cA x)=qM p (c x):=by simp[cA,dif_pos hxd]
            rw[x5,map_mul,map_pow]
        rw[this];exact a3.mpr hrel
  refine⟨fun q=>?_⟩
  obtain⟨f,rfl⟩:=qS q
  induction f using AE with
  | C r =>
    have:qM p (C r)=algebraMap A₀ _ (algebraMap k A₀ r):=rfl
    rw[this];exact isAlgebraic_algebraMap _
  | add f₁ f₂ h₁ h₂=>rw[map_add];exact h₁.add h₂
  | mul_X f i ih=>rw[map_mul];exact ih.mul (x3 i)
private lemma yI {k:Type u} [Field k] (ctx:P1Ctx k) {n c:ℕ}
  {p:Ideal (MP (Fin n) k)} [p.IsPrime] :
  z0u ctx c p↔CL k (MP (Fin n) k⧸p)≤(c:Cardinal):=by
 obtain⟨E,hEind,hEalg,hEtb⟩:=zU p
 have htr:CL k (MP (Fin n) k⧸p)=(E.card:Cardinal):=by
  have hcl:=hEtb.lift_cardinalMk_eq_trdeg
  rw[Cardinal.mk_fintype,Cm,Cardinal.lift_natCast,Cardinal.lift_id'] at hcl
  exact hcl.symm
 rw[htr,CY]
 exact⟨zN ctx hEind,fun hle j hj=>yT ctx hEalg j (lt_of_le_of_lt hle hj)⟩
private lemma zJ {k:Type u} [Field k] (ctx:P1Ctx k) {n c:ℕ}
  {p:Ideal (MP (Fin n) k)} [p.IsPrime] :
  ExactDeg ctx c p↔CL k (MP (Fin n) k⧸p)=(c:Cardinal):=by
 obtain⟨E,_,_,hEtb⟩:=zU p
 have htr:CL k (MP (Fin n) k⧸p)=(E.card:Cardinal):=by
  have hcl:=hEtb.lift_cardinalMk_eq_trdeg
  rw[Cardinal.mk_fintype,Cm,Cardinal.lift_natCast,Cardinal.lift_id'] at hcl
  exact hcl.symm
 simp only[ExactDeg,yI,htr,CY,Nat.cast_inj,not_le]
 exact⟨fun ⟨h1,h2⟩=>by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  ·rfl
  ·exact absurd (h2 E.card hlt) (lt_irrefl _),
  fun heq=>⟨heq.le,fun r hr=>heq.symm▸hr⟩⟩
private theorem zB {k:Type u} [Field k] (ctx:P1Ctx k)
    {n c:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime]
    (hp:ExactDeg ctx (c+1) p) {u:MP (Fin n) k} (hu:u∉p)
    {q:Ideal (MP (Fin n) k)} (hq:q∈(p⊔iS {u}).minimalPrimes) :
    q.IsPrime∧ExactDeg ctx c q:=by
  classical
  have hqp:q.IsPrime:=hq.1.1
  have hpq:p≤q:=le_sup_left.trans hq.1.2
  have hqc:z0u ctx c q:=(ctx.hasDeg_mono hq.1.2 (ctx.hasDeg_slice hp.1 le_rfl hu)).1
  refine⟨hqp,(zJ ctx).mpr (le_antisymm ((yI ctx).mp hqc) ?_)⟩
  let A:=MP (Fin n) k⧸p
  obtain⟨s,_,g,hginj,hgint⟩:=exists_integral_inj_algHom_of_quotient p (Ideal.IsPrime.ne_top ‹p.IsPrime›)
  let S₀:=MP (Fin s) k
  let _:Algebra S₀ A:=g.toRingHom.toAlgebra
  have:IsScalarTower k S₀ A:=f0 fun r=>(g.commutes r).symm
  have:FaithfulSMul S₀ A:=(faithfulSMul_iff_algebraMap_injective S₀ A).mpr hginj
  have:Algebra.IsIntegral S₀ A:=⟨hgint⟩
  have hsc:s=c+1:=by
    have hadd:=trdeg_add_eq k S₀ (A:=A)
    have h0:CL S₀ A=0:=trdeg_eq_zero
    rw[h0,add_zero,Ao,Cardinal.mk_fintype,i1,Cardinal.lift_natCast,(zJ ctx).mp hp,Nat.cast_inj] at hadd
    exact hadd
  let πp:=qM p
  let qbar:Ideal A:=q.map πp
  have xa:qbar.IsPrime:=iP qS
      (by have hk:rH πp=p:=qK;rwa[hk])
  have x0:qbar.comap πp=q:=(iC πp qS q).trans
      (by rw[←rK,show rH πp=p from qK]
          exact sup_eq_left.mpr hpq)
  have x3:qbar∈(iS {πp u}).minimalPrimes:=by
    refine⟨⟨xa,d7.mpr fun _ hx=>by
      rcases Bp.mp hx with rfl
      exact iM πp (hq.1.2 (iW (iB rfl)))⟩,?_⟩
    intro r ⟨hrp,hru⟩ hrq
    have hmin:=hq.2 ⟨hrp.comap πp,sup_le
      (fun x hx=>by change πp x∈r;rw[a3.mpr hx];exact r.zero_mem)
      (d7.mpr fun _ hx=>by
        rcases Bp.mp hx with rfl;exact hru (iB rfl))⟩
      (fun x hx=>by
        have:πp x∈qbar:=hrq hx
        rw[←x0];exact this)
    rintro y hy
    obtain⟨x,rfl⟩:=qS y
    have hxq:x∈q:=by rw[←x0];exact hy
    exact hmin hxq
  have x5:qbar.height≤1:=Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (iS {πp u}) qbar x3
  let p₀:Ideal S₀:=qbar.comap (algebraMap S₀ A)
  have:p₀.IsPrime:=qbar.comap_isPrime (algebraMap S₀ A)
  have:qbar.LiesOver p₀:=⟨rfl⟩
  have x4:p₀.height≤1:=by
    have heq:=Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (R:=S₀) (S:=A) p₀ qbar
    exact(le_self_add (a:=p₀.height)).trans (heq▸x5)
  have htr_S₀:(c:Cardinal)≤CL k (S₀⧸p₀):=by
    by_cases hp0:p₀ = ⊥
    · have heq:(S₀⧸p₀)≃ₐ[k] S₀:=(Ideal.quotientEquivAlgOfEq k hp0).trans (BB k S₀)
      rw[heq.trdeg_eq,Ao,Cardinal.mk_fintype,i1,Cardinal.lift_natCast,hsc]
      exact_mod_cast CW c
    · obtain⟨f,hfp,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hp0
      have x7 : ∀w:S₀,w≠0→w∈p₀ → ∃h:S₀,Irreducible h∧h∈p₀:=fun w =>
        WfDvdMonoid.induction_on_irreducible w (fun h0=>absurd rfl h0)
          (fun _ hu _ hup=>absurd (iE p₀ hup hu)
            (Ideal.IsPrime.ne_top ‹p₀.IsPrime›))
          (fun a b ha0 hbi ih _ hab=>(‹p₀.IsPrime›.mem_or_mem hab).elim
            (fun hbp=>⟨b,hbi,hbp⟩) (ih ha0))
      obtain⟨h,hhirr,hhp⟩:=x7 f hf0 hfp
      have xc:(iS {h}:Ideal S₀).IsPrime:=(Ideal.span_singleton_prime hhirr.ne_zero).mpr hhirr.prime
      have x8:(⊥ : Ideal S₀) < iS {h}:=lt_of_le_of_ne bot_le (fun he=>hhirr.ne_zero
          (CM.mp (he▸iB rfl)))
      have xb:p₀=iS {h}:=by
        by_contra hne
        have hlt:iS {h} < p₀:=lt_of_le_of_ne ((Al p₀).mpr hhp) (fun he=>hne he.symm)
        have:(⊥ : Ideal S₀).IsPrime:=C2
        have h1:=A9 x8
        have h2:=A9 hlt
        have h2le:(2:ℕ∞)≤p₀.height :=
          calc (2:ℕ∞)=0+1+1:=rfl
            _≤(⊥ : Ideal S₀).height+1+1:=by gcongr;exact bot_le
            _≤(iS {h}:Ideal S₀).height+1:=by gcongr
            _≤p₀.height:=h2
        exact absurd (h2le.trans x4) (by norm_num)
      have x6:h.vars.Nonempty:=by
        by_contra hemp
        rw[Finset.not_nonempty_iff_eq_empty] at hemp
        have xd:h.totalDegree=0:=by
          rw[totalDegree_eq_zero_iff];intro a ha i
          exact zd (hemp▸Finset.Subset.refl _) ha (Finset.notMem_empty i)
        rw[totalDegree_eq_zero_iff_eq_C.mp xd] at hhirr
        exact hhirr.not_isUnit ((IsUnit.mk0 (coeff 0 h)
          (fun h0=>by simp[h0] at hhirr)).map C)
      obtain⟨i₀,hi₀⟩:=x6
      have xe:1≤h.degreeOf i₀:=by
        obtain⟨a,ha,hai⟩:=(mem_vars_iff_mem_support i₀).mp hi₀
        have:=dS.mp hai
        have:=monomial_le_degreeOf i₀ ha;omega
      let E₀:Finset (Fin s):=Finset.univ.erase i₀
      have x1:E₀.card=c:=by
        rw[AP (sV i₀),Finset.card_fin,hsc];omega
      have x2:zX p₀ E₀:=fun w hwv hwp=>by
        by_contra hw0
        rw[xb,b8] at hwp
        obtain⟨v,rfl⟩:=hwp
        have hv0:v≠0:=right_ne_zero_of_mul hw0
        have hd0:(h*v).degreeOf i₀=0:=by
          rw[degreeOf_eq_sup]
          exact B9 (CK fun a ha =>
            Nat.le_zero.mpr (zd hwv ha (BM i₀ _)))
        rw[degreeOf_mul_eq hhirr.ne_zero hv0] at hd0;omega
      have hai:=y9.mp x2
      have hcl:=hai.lift_cardinalMk_le_trdeg
      rw[Cardinal.mk_fintype,Cm,x1,Cardinal.lift_natCast,←Cardinal.lift_natCast.{0,u} c,Cardinal.lift_le] at hcl
      exact hcl
  let ψ:(S₀⧸p₀)→ₐ[k] MP (Fin n) k⧸q:=Br p₀ ((Ideal.Quotient.factorₐ k hpq).comp g)
      (fun x hx=>by
        have hgx:g x∈qbar:=hx
        obtain⟨z,hz⟩:=qS (g x)
        change Bq hpq (g x)=0
        rw[←hz];exact a3.mpr (by rw[←x0];rwa[←hz] at hgx))
  have x9:gI ψ:=by
    rw[RingHom.injective_iff_ker_eq_bot,eq_bot_iff]
    intro y hy;obtain⟨x,rfl⟩:=qS y
    refine a3.mpr ?_
    change g x∈qbar
    obtain⟨z,hz⟩:=qS (g x)
    have h0:qM q z=0:=by
      have:Bq hpq (g x)=0:=hy
      rwa[←hz] at this
    rw[←hz];exact iM πp (a3.mp h0)
  let _:Algebra (S₀⧸p₀) (MP (Fin n) k⧸q):=ψ.toRingHom.toAlgebra
  have:IsScalarTower k (S₀⧸p₀) (MP (Fin n) k⧸q):=f0 fun r=>(ψ.commutes r).symm
  have:FaithfulSMul (S₀⧸p₀) (MP (Fin n) k⧸q):=(faithfulSMul_iff_algebraMap_injective _ _).mpr x9
  have hadd:=trdeg_add_eq k (S₀⧸p₀) (A:=MP (Fin n) k⧸q)
  exact htr_S₀.trans (hadd▸le_self_add)
private theorem yr {k:Type u} [Field k] [PerfectField k]
    (ctx:P1Ctx k) {n m:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime]
    (hfin:mF (FractionRing (MP (Fin n) k⧸p))
      Ω[FractionRing (MP (Fin n) k⧸p)⁄k])
    (hfr:mK (FractionRing (MP (Fin n) k⧸p))
      Ω[FractionRing (MP (Fin n) k⧸p)⁄k]=m) :
    ExactDeg ctx m p:=by
  let B:=MP (Fin n) k⧸p
  let L:=FractionRing B
  have:aE k L:=Algebra.EssFiniteType.comp k B L
  obtain⟨s,hs,hsep⟩:=exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L
  let A₀:=Algebra.adjoin k (tR ((↑):s→L))
  let F₀:=IntermediateField.adjoin k (tR ((↑):s→L))
  have:Algebra.IsSeparable F₀ L:=by
    have x3:F₀=IntermediateField.adjoin k s:=congrArg (IntermediateField.adjoin k) Subtype.range_coe
    exact x3▸hsep
  have:Be F₀ L:=Algebra.FormallyEtale.of_isSeparable F₀ L
  let _:Algebra A₀ F₀:=(Subalgebra.inclusion (show A₀≤F₀.toSubalgebra from fun x hx =>
      Algebra.adjoin_le (fun y hy=>IntermediateField.subset_adjoin k _ hy) hx)).toRingHom.toAlgebra
  have:IsScalarTower k A₀ F₀:=f0 fun _=>rfl
  have:IsScalarTower A₀ F₀ L:=f0 fun _=>rfl
  have x2 : ∀z:F₀,∃(a b:A₀),b≠0∧z.1*b.1=a.1:=fun z=>by
    let Sfield:IntermediateField k L :=
      { carrier := {w:L | ∃(a b:A₀),b≠0∧w*b.1=a.1}
        add_mem':=by
          rintro w₁ w₂ ⟨a₁,b₁,hb₁,h1⟩ ⟨a₂,b₂,hb₂,h2⟩
          refine⟨a₁*b₂+a₂*b₁,b₁*b₂,mul_ne_zero hb₁ hb₂,?_⟩
          push_cast;linear_combination b₂.1*h1+b₁.1*h2
        zero_mem':=⟨0,1,one_ne_zero, by simp⟩
        mul_mem':=by
          rintro w₁ w₂ ⟨a₁,b₁,hb₁,h1⟩ ⟨a₂,b₂,hb₂,h2⟩
          refine⟨a₁*a₂,b₁*b₂,mul_ne_zero hb₁ hb₂,?_⟩
          push_cast
          calc w₁*w₂*(b₁.1*b₂.1)=(w₁*b₁.1)*(w₂*b₂.1):=by ring
            _=a₁.1*a₂.1:=by rw[h1,h2]
        one_mem':=⟨1,1,one_ne_zero, by simp⟩
        inv_mem':=by
          rintro w ⟨a,b,hb,h⟩
          by_cases hw:w=0
          · exact⟨0,1,one_ne_zero, by simp[hw]⟩
          · have ha:a≠0:=fun ha0=>by
              rw[ha0] at h
              exact(mul_eq_zero.mp h).elim hw (fun hb0=>hb (eU hb0))
            exact⟨b,a,ha, by rw[←h,inv_mul_cancel_left₀ hw]⟩
        algebraMap_mem':=fun r=>⟨algebraMap k A₀ r,1,one_ne_zero, by simp⟩}
    have hle:F₀≤Sfield:=IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨⟨y,Bo hy⟩,1,one_ne_zero, by simp⟩
    exact hle z.2
  have:IsFractionRing A₀ F₀ :=
    { map_units:=fun ⟨y,hy⟩=>isUnit_iff_ne_zero.mpr fun h0 =>
        mem_nonZeroDivisors_iff_ne_zero.mp hy (eU (show y.1=0 from congrArg CU h0))
      surj:=fun z=>by
        obtain⟨a,b,hb0,heq⟩:=x2 z
        exact⟨(a,⟨b,mem_nonZeroDivisors_iff_ne_zero.mpr hb0⟩),eU heq⟩
      exists_of_eq:=fun {x₁ x₂} h =>
        ⟨1, by simp only[Submonoid.coe_one,one_mul]
               exact eU (congrArg (fun z:F₀=>z.1) h)⟩}
  have:Be A₀ F₀:=Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A₀)
  have:Be A₀ L:=Algebra.FormallyEtale.comp A₀ F₀ L
  let ePoly:MP s k≃ₐ[k] A₀:=hs.1.aevalEquiv
  let bA₀:mB s A₀ Ω[A₀⁄k]:=by
    let _:Algebra (MP s k) A₀:=ePoly.toAlgHom.toRingHom.toAlgebra
    have:IsScalarTower k (MP s k) A₀:=f0 fun r=>(ePoly.commutes r).symm
    have:Be (MP s k) A₀:=Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f:=ePoly.toRingEquiv) fun _=>rfl)
    exact((KaehlerDifferential.mvPolynomialBasis k s).baseChange A₀).map
      (g9 k (MP s k) A₀)
  let bL:mB s L Ω[L⁄k]:=(bA₀.baseChange L).map (g9 k A₀ L)
  have:Finite s:=Module.Finite.finite_basis bL
  let _:Fintype s:=fO s
  have x0:fC s=m:=by rw[←hfr,Ax bL]
  rw[zJ ctx]
  have x1:CL k B=CL k L:=by
    have:Algebra.IsAlgebraic B L:=⟨fun z=>by
      obtain⟨a,b,hb,rfl⟩:=IsFractionRing.div_surjective (A:=B) z
      have hb0:b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hbL:algebraMap B L b≠0:=fun h0 =>
        hb0 ((AN B L) (h0.trans (map_zero _).symm))
      refine⟨pC b*pX - pC a,fun h0=>hb0 (by simpa using congrArg (fun q=>q.coeff 1) h0),?_⟩
      simp[mul_div_cancel₀ _ hbL]⟩
    have:FaithfulSMul B L:=(faithfulSMul_iff_algebraMap_injective B L).mpr (AN B L)
    have hadd:=trdeg_add_eq k B (A:=L)
    rw[trdeg_eq_zero (R:=B) (A:=L),add_zero] at hadd
    exact hadd
  rw[x1,←hs.cardinalMk_eq_trdeg,Cardinal.mk_fintype,x0]
private lemma zt {k:Type u} [Field k] {n:ℕ}
  (M:Ideal (MP (Fin n) k)) [M.IsMaximal] :
  mF k (MP (Fin n) k⧸M):=by
 let _:Field (MP (Fin n) k⧸M):=g5 M
 exact finite_of_finite_type_of_isJacobsonRing k (MP (Fin n) k⧸M)
private lemma yl {k:Type u} [Field k] [Fintype k]
    {n e:ℕ} (he:1≤e) (M:Ideal (MP (Fin n) k)) [M.IsMaximal]
    (hfr:mK k (MP (Fin n) k⧸M)=e) :
    let pol:pY k:=pX^(fC k^e) - pX
    ∃ φ:MP (Fin n) k→ₐ[k] AF pol,rH φ.toRingHom=M:=by
  intro pol
  let κ:=MP (Fin n) k⧸M
  let _:Field κ:=g5 M
  have:mF k κ:=zt M
  have:Finite κ:=g2 k
  let _:Fintype κ:=fO κ
  have hcard:fC κ=fC k^e:=by
    rw[Az (K:=k) (V:=κ),hfr]
  have x1:1 < fC k^e:=one_lt_pow₀ fL (by omega)
  have x0:pol.map (algebraMap k κ)=pX^fC κ - pX:=by
    simp[pol,hcard]
  obtain⟨_,hpκ,_⟩:=FiniteField.card κ (ringChar κ)
  have:Fact (ringChar κ).Prime:=⟨hpκ⟩
  let _:Algebra (ZMod (ringChar κ)) κ:=ZMod.algebra κ (ringChar κ)
  have hsp:Polynomial.IsSplittingField k κ pol :=
    { splits':=by
        have h0:=FiniteField.splits_X_pow_card_sub_X (p:=ringChar κ) (K:=κ)
        simpa only[pol,hcard,Polynomial.map_sub,Polynomial.map_pow,Cr] using h0
      adjoin_rootSet':=eq_top_iff.mpr fun x _=>Bo<|(Polynomial.mem_rootSet_of_ne (show pol≠0 from fun h0=>by
          have h1:=congrArg Polynomial.natDegree h0
          rw[A3 (by simp;exact x1),AD,Polynomial.natDegree_zero] at h1
          omega)).mpr (by
            simp[pol,Polynomial.aeval_def,←hcard,FiniteField.pow_card])}
  let iso:κ≃ₐ[k] AF pol:=Polynomial.IsSplittingField.algEquiv κ pol
  refine⟨iso.toAlgHom.comp (qA k M),?_⟩
  ext f
  change iso (qM M f)=0↔f∈M
  rw[map_eq_zero_iff iso iso.injective,a3]
private lemma z0N {k:Type u} [Field k] [Fintype k] {e:ℕ} (he:1≤e) :
    let pol:pY k:=pX^(fC k^e) - pX
    Finite (AF pol)∧nC (AF pol)=fC k^e:=by
  classical
  intro pol
  let K:=AF pol
  let Q:=fC k^e
  have x3:1 < Q:=one_lt_pow₀ fL (by omega)
  have hfin:mF k K:=inferInstance
  have hKfin:Finite K:=g2 k
  let _:Fintype K:=fO K
  have x5:(fC k:K)=0:=by
    let p₀:=ringChar k
    obtain⟨a,hp₀,ha⟩:=FiniteField.card k p₀
    have x8:(p₀:k)=0:=CharP.cast_eq_zero k p₀
    have hck:(fC k:k)=0:=by
      rw[ha,Nat.cast_pow,x8,zero_pow (PNat.ne_zero a)]
    have:=congrArg (algebraMap k K) hck;rwa[map_natCast,map_zero] at this
  have hQ0:(Q:K)=0:=by
    dsimp[Q];rw[Nat.cast_pow,x5,zero_pow (by omega)]
  let S:Subfield K :=
    { carrier := {x:K | x^Q=x}
      mul_mem':=fun {x y} hx hy=>by dsimp at *;rw[mul_pow,hx,hy]
      one_mem':=by simp
      add_mem':=fun {x y} hx hy=>by
        dsimp at *
        let p₀:=ringChar k
        obtain⟨a,hp₀,ha⟩:=FiniteField.card k p₀
        have:Fact p₀.Prime:=⟨hp₀⟩
        have:CharP K p₀:=charP_of_injective_algebraMap (algebraMap k K).injective p₀
        have hQp:Q=p₀^((a:ℕ)*e):=by dsimp[Q];rw[ha,←pow_mul]
        rw[hQp,add_pow_char_pow,←hQp,hx,hy]
      zero_mem':=by dsimp;rw[zero_pow (by omega)]
      neg_mem':=fun {x} hx=>by
        dsimp at *
        let p₀:=ringChar k
        obtain⟨a,hp₀,ha⟩:=FiniteField.card k p₀
        have:Fact p₀.Prime:=⟨hp₀⟩
        have:CharP K p₀:=charP_of_injective_algebraMap (algebraMap k K).injective p₀
        have hQp:Q=p₀^((a:ℕ)*e):=by dsimp[Q];rw[ha,←pow_mul]
        have:(-x)^Q = -(x^Q):=by
          have x0 : ∀m:ℕ,(-x)^(p₀^m) = -(x^(p₀^m)):=fun m=>by
            induction m with
            | zero=>simp
            | succ m ih =>
              rw[pow_succ,pow_mul,ih]
              rcases hp₀.eq_two_or_odd' with h2 | hodd
              · rw[h2];have:CharP K 2:=h2 ▸ ‹CharP K p₀›
                have h20:(2:K)=0:=by
                  have:=CharP.cast_eq_zero K 2;norm_cast at this ⊢
                have hneg : ∀y:K,-y=y:=fun y =>
                  neg_eq_iff_add_eq_zero.mpr (by rw[←two_mul,h20,zero_mul])
                rw[hneg,hneg,←pow_mul]
              · rw[hodd.neg_pow,←pow_mul]
          rw[hQp,x0]
        rw[this,hx]
      inv_mem':=fun {x} hx=>by dsimp at *;rw[inv_pow,hx]}
  let S':Subalgebra k K :=
    { S with
      algebraMap_mem':=fun r=>by
        dsimp[S,Q]
        have x0 : ∀m:ℕ,r^(fC k^m)=r:=fun m=>by
          induction m with
          | zero=>simp
          | succ m ih=>rw[pow_succ,pow_mul,ih,FiniteField.pow_card]
        rw[←map_pow,x0]}
  have x4:pol≠0:=fun h0=>by
    have h1:=congrArg Polynomial.natDegree h0
    rw[A3 (by simp;exact x3),AD,Polynomial.natDegree_zero] at h1
    omega
  have htop:S' = ⊤:=by
    rw[eq_top_iff,←Polynomial.IsSplittingField.adjoin_rootSet K pol]
    refine Algebra.adjoin_le fun x hx=>?_
    have h0:=(Polynomial.mem_rootSet_of_ne x4).mp hx
    simp only[pol,map_sub,map_pow,Polynomial.aeval_X,sub_eq_zero] at h0
    exact h0
  have x2:pol.map (algebraMap k K)≠0:=Polynomial.map_ne_zero x4
  have hsep:(pol.map (algebraMap k K)).Separable:=by
    have x7:(pol.map (algebraMap k K)).derivative = -1:=by
      simp only[pol,Polynomial.map_sub,Polynomial.map_pow,Cr,Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_X]
      rw[show(pC (Q:K):pY K)=0 by rw[hQ0,map_zero],zero_mul,zero_sub]
    exact⟨0,-1, by rw[x7];ring⟩
  have hdeg:(pol.map (algebraMap k K)).natDegree=Q:=by
    simp only[pol,Polynomial.map_sub,Polynomial.map_pow,Cr]
    rw[A3 (by simp;exact x3),AD]
  have hsp:(pol.map (algebraMap k K)).Splits:=Polynomial.SplittingField.splits pol
  have x1:(pol.map (algebraMap k K)).roots.toFinset.card=Q:=by
    rw[Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),hsp.natDegree_eq_card_roots.symm,hdeg]
  have x6:(pol.map (algebraMap k K)).roots.toFinset=sU:=by
    ext x;simp only[Multiset.mem_toFinset,Polynomial.mem_roots x2,sV,iff_true,Polynomial.IsRoot,Polynomial.eval_map,←Polynomial.aeval_def]
    have hx:x∈S':=by rw[htop];trivial
    have hxp:x^Q=x:=hx
    change pA x (pX^Q - pX)=0
    rw[map_sub,map_pow,Polynomial.aeval_X,hxp,sub_self]
  rw[x6,e7,←nF] at x1
  exact⟨hKfin,x1⟩
private theorem y3 {k:Type u} [Field k] [Fintype k]
    (ctx:P1Ctx k) {n:ℕ} :
    ∀{c:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],z0u ctx c p → ∃C:ℕ,1≤C ∧ ∀e:ℕ,1≤e→Set.Finite {M:Ideal (MP (Fin n) k) |
          p≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e} ∧
        nC {M:Ideal (MP (Fin n) k) |
          p≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e} ≤
          C*fC k^(c*e)
  | 0,p,hp,hdeg=>by
    have hmax:p.IsMaximal:=ctx.isMaximal_of_hasDeg_zero hdeg
    refine⟨1,le_rfl,fun e _=>?_⟩
    have xa:{M:Ideal (MP (Fin n) k) |
        p≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e}⊆{p} :=
      fun M ⟨hpM,hMm,_⟩=>Bp.mpr (hmax.eq_of_le hMm.ne_top hpM).symm
    refine⟨(Set.finite_singleton p).subset xa,?_⟩
    simpa using (Nat.card_mono (Set.finite_singleton p) xa).trans (by simp)
  | c+1,p,hp,hdeg=>by
    classical
    obtain⟨E,hEind,hEalg,_⟩:=zU p
    have hEc:E.card≤c+1:=zN ctx hEind hdeg
    let d:Fin n→ℕ:=fun i=>if hi:i∉E then (hEalg i hi).choose else 1
    let co:Fin n→ℕ→MP (Fin n) k:=fun i =>
      if hi:i∉E then (hEalg i hi).choose_spec.choose else 0
    have hd1 : ∀i,1≤d i:=fun i=>by
      by_cases hi:i∉E
      · simp only[d,dif_pos hi];exact(hEalg i hi).choose_spec.choose_spec.1
      · simp only[d,dif_neg hi];exact le_rfl
    have hcd : ∀i,i∉E→co i (d i)∉p:=fun i hi=>by
      simp only[co,d,dif_pos hi];exact(hEalg i hi).choose_spec.choose_spec.2.2.1
    have hcv : ∀i,i∉E → ∀t≤d i,(co i t).vars⊆E:=fun i hi t ht=>by
      simp only[co,d,dif_pos hi] at ht ⊢;exact(hEalg i hi).choose_spec.choose_spec.2.1 t ht
    have hrel : ∀i,i∉E → ∑ t∈sA (d i+1),co i t*X i^t∈p:=fun i hi=>by
      simp only[co,d,dif_pos hi];exact(hEalg i hi).choose_spec.choose_spec.2.2.2
    let Ec:Finset (Fin n):=Finset.univ.filter (· ∉ E)
    let cProd:MP (Fin n) k:=∏ i∈Ec,co i (d i)
    have x7:cProd∉p:=by
      have : ∀s:Finset (Fin n),(∀i∈s,co i (d i)∉p)→(∏ i∈s,co i (d i))∉p:=by
        intro s;induction s using BE with
        | empty=>intro _ h1;exact hp.ne_top (iE p (by simpa using h1) isUnit_one)
        | insert a s ha ih =>
          intro hs hm;rw[BV ha] at hm
          exact(hp.mem_or_mem hm).elim (hs a (f5 a s))
            (ih fun b hb=>hs b (f6 hb))
      exact this Ec fun i hi=>hcd i (a2.mp hi).2
    have hJ:z0u ctx c (p⊔iS {cProd}):=ctx.hasDeg_slice hdeg le_rfl x7
    have hmin_fin:(p⊔iS {cProd}).minimalPrimes.Finite:=A5 _ _
    let F:=hmin_fin.toFinset
    have xc : ∀q∈F,∃Cq:ℕ,1≤Cq ∧ ∀e:ℕ,1≤e→Set.Finite {M:Ideal (MP (Fin n) k) |
          q≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e} ∧
        nC {M:Ideal (MP (Fin n) k) |
          q≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e} ≤
          Cq*fC k^(c*e):=fun q hq=>by
      have hqm:=hmin_fin.mem_toFinset.mp hq
      have:q.IsPrime:=hqm.1.1
      exact y3 ctx (ctx.hasDeg_mono hqm.1.2 hJ).1
    choose Cq hCq using fun q:F=>xc q.1 q.2
    let Dprod:ℕ:=∏ i∈Ec,d i
    have xh:1≤Dprod:=Finset.one_le_prod' fun i _=>hd1 i
    let C:ℕ:=Dprod + ∑ q:F,Cq q
    refine⟨C, by omega,fun e he=>?_⟩
    let qk:=fC k
    have hq1:1≤qk:=Cg
    let Sm := {M:Ideal (MP (Fin n) k) |
      p≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e}
    let Sopen := {M∈Sm | cProd∉M}
    let Sclosed := {M∈Sm | cProd∈M}
    have hopen:Sopen.Finite∧nC Sopen≤Dprod*qk^((c+1)*e):=by
      let pol:pY k:=pX^(qk^e) - pX
      let K:=AF pol
      obtain⟨hKfin,hKcard⟩:=z0N (k:=k) he
      let _:Fintype K:=fO K
      have xf:fC K=qk^e:=by rwa[←nF]
      let Hset:Finset (E→K):=sU
      let x1:(E→K)→MP (Fin n) k→K:=fun y f =>
        aeval (fun i=>if hi:i∈E then y ⟨i,hi⟩ else 0) f
      have x2 : ∀(x:Fin n→K) (f:MP (Fin n) k),f.vars⊆E→aeval x f=x1 (fun j=>x j.1) f:=fun x f hfv=>by
        dsimp only[x1]
        conv_lhs=>arg 2;rw[f.as_sum]
        conv_rhs=>arg 2;rw[f.as_sum]
        simp only[map_sum,aeval_monomial]
        refine sC rfl fun a ha=>congrArg _ (Finsupp.prod_congr fun i hi=>?_)
        have hiE:i∈E:=hfv ((mem_vars_iff_mem_support i).mpr ⟨a,ha,hi⟩)
        rw[dif_pos hiE]
      let x0:(E→K)→(i:Fin n)→Finset K:=fun y i =>
        if hi:i∈E then {y ⟨i,hi⟩}
        else
          let P:pY K:=∑ t∈sA (d i+1),pC (x1 y (co i t))*pX^t
          if P=0 then ∅ else P.roots.toFinset
      let validPts:Finset (Fin n→K):=Hset.biUnion fun y=>Cl (x0 y)
      have x8:validPts.card≤Dprod*qk^(E.card*e):=by
        refine sK.trans ?_
        have xe : ∀y∈Hset,(Cl (x0 y)).card≤Dprod:=fun y _=>by
          rw[Fintype.card_piFinset]
          calc ∏ i:Fin n,(x0 y i).card
              ≤ ∏ i:Fin n,(if i∈E then 1 else d i):=Finset.prod_le_prod (fun _ _=>CV _) fun i _=>by
                  by_cases hi:i∈E
                  · simp[x0,hi]
                  · simp only[x0,dif_neg hi,if_neg hi]
                    split_ifs with hP
                    · simp
                    · refine(Multiset.toFinset_card_le _).trans
                        ((Polynomial.card_roots' _).trans ?_)
                      refine a6.mpr fun j hj=>?_
                      simp only[d6,e8,e9]
                      exact sZ fun t ht=>by
                        rw[if_neg (by have:=e4.mp ht;omega),mul_zero]
            _=Dprod:=by
                rw[←Finset.prod_filter_mul_prod_filter_not sU (· ∈ E)]
                have h1 : ∏ i∈Finset.univ.filter (· ∈ E),(if i∈E then 1 else d i)=1:=Finset.prod_eq_one fun i hi=>if_pos (a2.mp hi).2
                rw[h1,one_mul]
                exact sP rfl fun i hi=>if_neg (a2.mp hi).2
        calc ∑ y∈Hset,(Cl (x0 y)).card
            ≤ ∑ _y∈Hset,Dprod:=sN xe
          _=Hset.card*Dprod:=by simp
          _=Dprod*qk^(E.card*e):=by
              simp[Hset,xf,←pow_mul,mul_comm e E.card,mul_comm _ Dprod]
      have hmap : ∀M:Sopen,∃x∈validPts,rH (aeval (R:=k) x).toRingHom=M.1:=fun ⟨M,⟨hpM,hMm,hMe⟩,hcM⟩=>by
        have:M.IsMaximal:=hMm
        obtain⟨φ,hker⟩:=yl he M hMe
        let x:Fin n→K:=fun i=>φ (X i)
        have hφ:φ=aeval x:=by apply AX;intro i;simp[x]
        refine⟨x,d0.mpr ⟨fun j=>x j.1,sV _,Fintype.mem_piFinset.mpr fun i=>?_⟩,hφ▸hker⟩
        by_cases hi:i∈E
        · simp[x0,hi]
        · simp only[x0,dif_neg hi]
          have x9:x1 (fun j=>x j.1) (co i (d i))≠0:=by
            rw[←x2 x _ (hcv i hi _ le_rfl),←hφ]
            intro h0
            have xd:φ cProd=0:=by
              rw[map_prod]
              exact Finset.prod_eq_zero (a2.mpr ⟨sV i,hi⟩) h0
            have:cProd∈rH φ.toRingHom:=xd
            rw[hker] at this;exact hcM this
          let P:pY K:=∑ t∈sA (d i+1),pC (x1 (fun j=>x j.1) (co i t))*pX^t
          have xb:P≠0:=fun h0=>x9<|by
            have:=congrArg (fun q:pY K=>q.coeff (d i)) h0
            simp only[P,d6,e8,e9,Bl] at this
            rwa[Bt (d i) (fun t _ hne=>by simp[hne.symm]) (by simp),if_pos rfl,mul_one] at this
          rw[if_neg xb,Multiset.mem_toFinset,Polynomial.mem_roots xb,Polynomial.IsRoot]
          simp only[P,AI,pM,pK,pW,pV]
          have : ∑ t∈sA (d i+1),x1 (fun j=>x j.1) (co i t)*x i^t=φ (∑ t∈sA (d i+1),co i t*X i^t):=by
            rw[map_sum];refine sC rfl fun t ht=>?_
            rw[map_mul,map_pow,←x2 x _ (hcv i hi t (by
              have:=e4.mp ht;omega)),←hφ]
          rw[this]
          have hmem : ∑ t∈sA (d i+1),co i t*X i^t∈rH φ.toRingHom:=by
            rw[hker];exact hpM (hrel i hi)
          exact RingHom.mem_ker.mp hmem
      choose pt hpt using hmap
      have x3:gI (fun M:Sopen=>(⟨pt M,(hpt M).1⟩:validPts)) :=
        fun M₁ M₂ h=>eU<|by
          have:pt M₁=pt M₂:=congrArg CU h
          rw[←(hpt M₁).2,←(hpt M₂).2,this]
      have xg:Finite Sopen:=Finite.of_injective _ x3
      refine⟨Set.toFinite Sopen,?_⟩
      calc nC Sopen
          ≤ nC {x:Fin n→K // x∈validPts}:=Nat.card_le_card_of_injective _ x3
        _=validPts.card:=BF (validPts:Set (Fin n→K)) |>.trans
            (Set.ncard_coe_finset validPts)
        _≤Dprod*qk^(E.card*e):=x8
        _≤Dprod*qk^((c+1)*e):=BD _ (g4 hq1 (BA e hEc))
    let Sq:F→Set (Ideal (MP (Fin n) k)):=fun q =>
      {M | q.1≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e}
    have x4:Sclosed ⊆ ⋃ q:F,Sq q:=fun M ⟨⟨hpM,hMm,hMe⟩,hcM⟩=>by
      obtain⟨q,hqm,hqM⟩:=iV (J:=M)
        (sup_le hpM ((Al M).mpr hcM))
      exact Set.mem_iUnion.mpr ⟨⟨q,hmin_fin.mem_toFinset.mpr hqm⟩,hqM,hMm,hMe⟩
    have hUfin:(⋃ q:F,Sq q).Finite:=Set.finite_iUnion fun q=>(hCq q).2 e he |>.1
    have hcl_fin:Sclosed.Finite:=hUfin.subset x4
    have x6:nC Sclosed≤(∑ q:F,Cq q)*qk^((c+1)*e):=by
      let tf:=fun q:F=>((hCq q).2 e he).1.toFinset
      have h1:hcl_fin.toFinset⊆Finset.univ.biUnion tf:=fun M hM=>by
        obtain⟨q,hq⟩:=Set.mem_iUnion.mp (x4 (hcl_fin.mem_toFinset.mp hM))
        exact d0.mpr ⟨q,sV q,((hCq q).2 e he).1.mem_toFinset.mpr hq⟩
      rw[BF,i4 _ hcl_fin]
      calc hcl_fin.toFinset.card
          ≤ (Finset.univ.biUnion tf).card:=sL h1
        _ ≤ ∑ q:F,(tf q).card:=sK
        _ ≤ ∑ q:F,Cq q*qk^(c*e):=sN fun q _=>by
            have:=((hCq q).2 e he).2
            rwa[BF,i4 _ ((hCq q).2 e he).1] at this
        _=(∑ q:F,Cq q)*qk^(c*e):=(CA ..).symm
        _≤(∑ q:F,Cq q)*qk^((c+1)*e):=BD _ (g4 hq1 (BA e (CW c)))
    have x5:Sm=Sopen ∪ Sclosed:=by
      ext M;exact⟨fun h=>(em (cProd∈M)).elim (fun hc=>Or.inr ⟨h,hc⟩)
        (fun hc=>Or.inl ⟨h,hc⟩),fun h=>h.elim (·.1) (·.1)⟩
    have hSm_fin:Sm.Finite:=x5▸hopen.1.union hcl_fin
    refine⟨hSm_fin,?_⟩
    rw[BF,i4 _ hSm_fin]
    have htu:hSm_fin.toFinset=hopen.1.toFinset ∪ hcl_fin.toFinset:=by
      ext M;simp[x5]
    have hoc:hopen.1.toFinset.card≤Dprod*qk^((c+1)*e):=by
      have:=hopen.2;rwa[BF,i4 _ hopen.1] at this
    have hcc:hcl_fin.toFinset.card≤(∑ q:F,Cq q)*qk^((c+1)*e):=by
      rwa[BF,i4 _ hcl_fin] at x6
    rw[htu]
    have hu:=Bv hopen.1.toFinset hcl_fin.toFinset
    have hmul:(Dprod + ∑ q:F,Cq q)*qk^((c+1)*e)=Dprod*qk^((c+1)*e)+(∑ q:F,Cq q)*qk^((c+1)*e):=add_mul ..
    dsimp only[C];change _≤(Dprod + ∑ q:F,Cq q)*qk^((c+1)*e);omega
private structure EtaleChart {k:Type u} [Field k] {n:ℕ}
    (I:Ideal (MP (Fin n) k)) where
  s:MP (Fin n) k
  m:ℕ
  coord:Fin m ↪ Fin n
  P:Fin m→Fin n→MP (Fin n) k
  hdiag : ∀l r:Fin m,P l (coord r) - (if l=r then s else 0)∈I
  hrel : ∀l:Fin m,∀g∈I,(∑ i:Fin n,pderiv i g*P l i)∈I
  hspan : ∀i:Fin n,qM I s •
      kD k (MP (Fin n) k⧸I) (qM I (X i)) =
    ∑ l:Fin m,qM I (P l i) •
      kD k (MP (Fin n) k⧸I) (qM I (X (coord l)))
private noncomputable def EtaleChart.chartNum {k:Type u} [Field k] {n:ℕ}
  {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I) (l:Fin ch.m) :
  MP (Fin n) k→ₗ[k] MP (Fin n) k where
 toFun f:=∑ i:Fin n,pderiv i f*ch.P l i
 map_add' f₁ f₂:=by simp[map_add,add_mul,B4]
 map_smul' r f:=by simp[Cu]
private def EtaleChart.degBound {k:Type u} [Field k] {n:ℕ}
  {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I):ℕ :=
 Finset.univ.sup fun lp:Fin ch.m × Fin n=>(ch.P lp.1 lp.2).totalDegree
private lemma EtaleChart.totalDegree_chartNum_le {k:Type u} [Field k] {n:ℕ}
  {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I) (l:Fin ch.m)
  (f:MP (Fin n) k) :
  (ch.chartNum l f).totalDegree≤f.totalDegree+ch.degBound:=by
 refine(totalDegree_finsetSum _ _).trans (CK fun i _=>?_)
 refine(totalDegree_mul _ _).trans (CG ?_ ?_)
 ·rw[totalDegree];refine CK fun b hb=>?_
  have hmem:b+dG i 1∈f.support:=by
   rw[b2,coeff_pderiv] at hb
   exact b2.mpr fun h0=>hb (by rw[h0,zero_mul])
  have:=le_totalDegree hmem
  rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),AQ rfl] at this
  omega
 ·exact g1 (f:=fun lp:Fin ch.m × Fin n=>(ch.P lp.1 lp.2).totalDegree)
   (sV (l,i))
private lemma yF {k:Type u} [Field k] {n p:ℕ} [CharP k p]
  (i:Fin n) (g:MP (Fin n) k):pderiv i (g^p)=0:=by
 have:CharP (MP (Fin n) k) p:=charP_of_injective_algebraMap (C_injective (Fin n) k) p
 rw[(pderiv i).leibniz_pow g p,←Nat.cast_smul_eq_nsmul (MP (Fin n) k) p,CharP.cast_eq_zero,zero_smul]
private lemma EtaleChart.chartNum_frobenius {k:Type u} [Field k] {n p:ℕ}
  [CharP k p] {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I)
  (l:Fin ch.m) (h₀:MP (Fin n) k)
  (g:Fin ch.m→MP (Fin n) k) (g₀:MP (Fin n) k) :
  ch.chartNum l (h₀+(∑ r:Fin ch.m,g r^p*X (ch.coord r))+g₀^p) - (ch.chartNum l h₀+ch.s*g l^p)∈I:=by
 have hgp : ∀w:MP (Fin n) k,ch.chartNum l (w^p)=0:=fun w=>by
  change ∑ i:Fin n,pderiv i (w^p)*ch.P l i=0
  exact sZ fun i _=>by rw[yF,zero_mul]
 have x0 : ∀r:Fin ch.m,ch.chartNum l (g r^p*X (ch.coord r))=g r^p*ch.P l (ch.coord r):=fun r=>by
  classical
  change ∑ i:Fin n,pderiv i (g r^p*X (ch.coord r))*ch.P l i=_
  rw[Bt (ch.coord r)
   (fun i _ hne=>by
    rw[BT,yF,smul_zero,add_zero,pderiv_X,Pi.single_eq_of_ne hne.symm,smul_zero,zero_mul])
   (by simp)]
  rw[BT,yF,smul_zero,add_zero,pderiv_X,Pi.single_eq_same,smul_eq_mul,mul_one]
 simp only[map_add,map_sum,hgp g₀,add_zero,x0]
 have x1:(ch.chartNum l h₀ + ∑ r:Fin ch.m,g r^p*ch.P l (ch.coord r)) - (ch.chartNum l h₀+ch.s*g l^p) = ∑ r:Fin ch.m,g r^p*(ch.P l (ch.coord r) - if l=r then ch.s else 0):=by
  simp only[mul_sub,B6,mul_ite,mul_zero,Finset.sum_ite_eq,sV,if_true,mul_comm ch.s]
  ring
 rw[x1]
 exact I.sum_mem fun r _=>I.mul_mem_left _ (ch.hdiag l r)
private noncomputable def z1i {k B A:Type u} [Field k]
  [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  {n:ℕ} (π:MP (Fin n) k→ₐ[k] B) (hπ:gS π)
  (su:Aˣ) (L:MP (Fin n) k→ₗ[k] MP (Fin n) k)
  (h1:L 1=0) (x2 : ∀f₁ f₂,L (f₁*f₂)=f₁*L f₂+f₂*L f₁)
  (x1:B→ₗ[k] A) (x0 : ∀f,x1 (π f)=(↑su⁻¹ : A)*algebraMap B A (π (L f))) :
  Derivation k B A where
 toLinearMap:=x1
 map_one_eq_zero':=by rw[←map_one π,x0,h1,map_zero,map_zero,mul_zero]
 leibniz' x y:=by
  obtain⟨f₁,rfl⟩:=hπ x;obtain⟨f₂,rfl⟩:=hπ y
  rw[←map_mul,x0,x0,x0,x2,map_add,map_add,mul_add,map_mul,map_mul,map_mul,map_mul,i2,i2];ring
private noncomputable def y7 {k B A:Type u} [Field k]
  [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  [Be B A] (δ:Derivation k B A):Ω[A⁄k] →ₗ[A] A :=
 (LinearMap.liftBaseChange (R:=B) A (Derivation.liftKaehlerDifferential δ)).comp
  (g9 k B A).symm.toLinearMap
private lemma yw {k B A:Type u} [Field k]
  [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  [Be B A] (δ:Derivation k B A) (b:B) :
  y7 δ (kD k A (algebraMap B A b))=δ b:=by
 simp only[y7,LinearMap.comp_apply,LinearEquiv.coe_coe,KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]
private noncomputable def z0T {A ΩM:Type u} [CommRing A]
  [AddCommGroup ΩM] [Module A ΩM] {m:ℕ} (v:Fin m→ΩM) (φ:Fin m→ΩM→ₗ[A] A)
  (x0 : ∀l r,φ l (v r)=if l=r then 1 else 0)
  (hspan:uS A (tR v) = ⊤):mB (Fin m) A ΩM :=
 Module.Basis.mk (v:=v)
  (e5.mpr fun a ha l=>by
   have:=congrArg (φ l) ha
   simpa only[map_sum,map_smul,map_zero,x0,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,sV,if_true] using this)
  hspan.ge
private lemma EtaleChart.localBasis_span {k:Type u} [Field k] {n:ℕ}
    {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I)
    (q:Ideal (MP (Fin n) k⧸I)) [q.IsPrime]
    (hs:qM I ch.s∉q) :
    uS (lP q)
      (tR fun l:Fin ch.m=>kD k (lP q)
        (algebraMap (MP (Fin n) k) (lP q) (X (ch.coord l)))) = ⊤:=by
  let B:=MP (Fin n) k⧸I
  let A:=lP q
  let su:Aˣ:=(jW A (⟨qM I ch.s,hs⟩:q.primeCompl)).unit
  let v:Fin ch.m→Ω[A⁄k]:=fun l =>
    kD k A (algebraMap (MP (Fin n) k) A (X (ch.coord l)))
  refine eq_top_iff.mpr ?_
  rw[←A1
    (R:=k) (S:=B) (T:=A) q.primeCompl,Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  rw[Function.comp_apply,AG]
  obtain⟨f,rfl⟩:=qS b
  induction f using AE with
  | C r =>
    change kD k A (algebraMap k A r)∈_
    rw[AH];exact uZ _
  | add f₁ f₂ h₁ h₂ =>
    rw[map_add,map_add,map_add];exact uA _ h₁ h₂
  | mul_X f i ih =>
    rw[map_mul,map_mul,BT]
    refine uA _ (uM _ _ ?_) (uM _ _ ih)
    have hsp:=congrArg (l1 k k B A) (ch.hspan i)
    simp only[map_smul,map_sum] at hsp
    have x0:(su:A) • kD k A (algebraMap B A (qM I (X i))) = ∑ l:Fin ch.m,algebraMap B A (qM I (ch.P l i)) • v l:=by
      convert hsp using 1
      · exact(Aq A (qM I ch.s) _).trans
          (congrArg (_ • ·) (AG k k B A _).symm)
      · exact sC rfl fun l _ =>
          (Aq A (qM I (ch.P l i)) _).trans
            (congrArg (_ • ·) (AG k k B A _).symm)
    rw[show kD k A (algebraMap B A (qM I (X i)))=(↑su⁻¹ : A) • ((su:A) • kD k A
        (algebraMap B A (qM I (X i)))) by
      rw[smul_smul,show(↑su⁻¹ : A)*(su:A)=1 from su.inv_val,one_smul],x0]
    exact uM _ _ (uN _ fun l _ =>
      uM _ _ (uB ⟨l,rfl⟩))
private noncomputable def yG {k B:Type u} [Field k] [CommRing B] [Algebra k B]
  {n:ℕ} (π:MP (Fin n) k→ₐ[k] B) (hπ:gS π)
  (q:Ideal B) [q.IsPrime] {s:B} (hs:s∉q)
  (L:MP (Fin n) k→ₗ[k] MP (Fin n) k)
  (h1:L 1=0) (x0 : ∀f₁ f₂,L (f₁*f₂)=f₁*L f₂+f₂*L f₁)
  (qL:B→ₗ[k] B) (hqL : ∀f,qL (π f)=π (L f)) :
  Ω[lP q⁄k] →ₗ[lP q] lP q :=
 let A:=lP q
 let su:Aˣ:=(jW A (⟨s,hs⟩:q.primeCompl)).unit
 have:Be B A:=Algebra.FormallyEtale.of_isLocalization q.primeCompl
 y7<|z1i π hπ su L h1 x0
  ((LinearMap.mulLeft k (↑su⁻¹ : A)).comp ((aT k B A).toLinearMap.comp qL))
  (fun f=>by change (↑su⁻¹ : A)*algebraMap B A (qL (π f))=_;rw[hqL])
private lemma z14 {k B:Type u} [Field k] [CommRing B] [Algebra k B]
  {n:ℕ} (π:MP (Fin n) k→ₐ[k] B) (hπ:gS π)
  (q:Ideal B) [q.IsPrime] {s:B} (hs:s∉q)
  (L:MP (Fin n) k→ₗ[k] MP (Fin n) k)
  (h1:L 1=0) (x0 : ∀f₁ f₂,L (f₁*f₂)=f₁*L f₂+f₂*L f₁)
  (qL:B→ₗ[k] B) (hqL : ∀f,qL (π f)=π (L f)) (r:MP (Fin n) k)
  (hr:π (L r)=s) :
  yG π hπ q hs L h1 x0 qL hqL
   (kD k (lP q)
    (algebraMap B (lP q) (π r)))=1:=by
 let su:=(jW (lP q) (⟨s,hs⟩:q.primeCompl)).unit
 refine(yw _ (π r)).trans ?_
 change (↑su⁻¹ : lP q)*algebraMap B _ (qL (π r))=1
 rw[hqL,hr];exact su.inv_val
private lemma z0e {k B:Type u} [Field k] [CommRing B] [Algebra k B]
  {n:ℕ} (π:MP (Fin n) k→ₐ[k] B) (hπ:gS π)
  (q:Ideal B) [q.IsPrime] {s:B} (hs:s∉q)
  (L:MP (Fin n) k→ₗ[k] MP (Fin n) k)
  (h1:L 1=0) (x0 : ∀f₁ f₂,L (f₁*f₂)=f₁*L f₂+f₂*L f₁)
  (qL:B→ₗ[k] B) (hqL : ∀f,qL (π f)=π (L f)) (r:MP (Fin n) k)
  (hr:π (L r)=0) :
  yG π hπ q hs L h1 x0 qL hqL
   (kD k (lP q)
    (algebraMap B (lP q) (π r)))=0:=by
 refine(yw _ (π r)).trans ?_
 change _*algebraMap B (lP q) (qL (π r))=0
 rw[hqL,hr,map_zero,mul_zero]
private noncomputable def EtaleChart.localBasis {k:Type u} [Field k] {n:ℕ}
    {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I)
    (q:Ideal (MP (Fin n) k⧸I)) [q.IsPrime]
    (hs:qM I ch.s∉q) :
    mB (Fin ch.m) (lP q) Ω[lP q⁄k]:=by
  let B:=MP (Fin n) k⧸I
  let π:MP (Fin n) k→ₐ[k] B:=qA k I
  have h1L : ∀l,ch.chartNum l 1=0:=fun l=>by
    change ∑ i:Fin n,pderiv i (C 1)*ch.P l i=0
    exact sZ fun i _=>by rw[pderiv_C,zero_mul]
  have x0 : ∀l f₁ f₂,ch.chartNum l (f₁*f₂)=f₁*ch.chartNum l f₂+f₂*ch.chartNum l f₁ :=
    fun l f₁ f₂=>by
      simp only[EtaleChart.chartNum,LinearMap.coe_mk,AddHom.coe_mk,BT,smul_eq_mul,add_mul,B4,f9,mul_assoc]
  let x1:Fin ch.m→(B→ₗ[k] B):=fun l =>
    { toFun:=Quot.lift (fun f=>π (ch.chartNum l f)) fun f₁ f₂ h=>sub_eq_zero.mp<|by
        rw[←map_sub,←map_sub]
        exact a3.mpr (ch.hrel l _ ((Submodule.quotientRel_def I).mp h))
      map_add':=fun x y=>by
        obtain⟨f₁,rfl⟩:=qS x
        obtain⟨f₂,rfl⟩:=qS y
        exact(congrArg π (map_add (ch.chartNum l) f₁ f₂)).trans (map_add π _ _)
      map_smul':=fun c x=>by
        obtain⟨f,rfl⟩:=qS x
        exact(congrArg π (map_smul (ch.chartNum l) c f)).trans (map_smul π c (ch.chartNum l f))}
  let φ:Fin ch.m→(Ω[lP q⁄k] →ₗ[lP q]
      lP q):=fun l =>
    yG (B:=B) π qS q hs (ch.chartNum l)
      (h1L l) (x0 l) (x1 l) (fun _=>rfl)
  refine z0T
    (fun l=>kD k (lP q)
      (algebraMap (MP (Fin n) k) (lP q) (X (ch.coord l))))
    φ (fun l r=>?_) (ch.localBasis_span q hs)
  have hcn:ch.chartNum l (X (ch.coord r))=ch.P l (ch.coord r):=by
    simp only[EtaleChart.chartNum,LinearMap.coe_mk,AddHom.coe_mk,pderiv_X]
    rw[Bt (ch.coord r)
      (fun i _ hne=>by rw[Pi.single_eq_of_ne hne.symm,zero_mul]) (by simp),
      Pi.single_eq_same,one_mul]
  have hd:=sub_eq_zero.mp (by rw[←map_sub];exact a3.mpr (ch.hdiag l r):π (ch.P l (ch.coord r)) - π (if l=r then ch.s else 0)=0)
  by_cases hlr:l=r
  · rw[if_pos hlr];rw[if_pos hlr] at hd
    exact z14 (B:=B) π qS q hs (ch.chartNum l)
      (h1L l) (x0 l) (x1 l) (fun _=>rfl) (X (ch.coord r)) ((congrArg π hcn).trans hd)
  · rw[if_neg hlr];rw[if_neg hlr,map_zero] at hd
    exact z0e (B:=B) π qS q hs (ch.chartNum l)
      (h1L l) (x0 l) (x1 l) (fun _=>rfl) (X (ch.coord r)) ((congrArg π hcn).trans hd)
private lemma EtaleChart.localBasis_apply {k:Type u} [Field k] {n:ℕ}
  {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I)
  (q:Ideal (MP (Fin n) k⧸I)) [q.IsPrime]
  (hs:qM I ch.s∉q) (l:Fin ch.m) :
  ch.localBasis q hs l=kD k (lP q)
    (algebraMap (MP (Fin n) k) (lP q) (X (ch.coord l))):=by
 unfold EtaleChart.localBasis z0T
 exact Module.Basis.mk_apply _ _ l
private lemma EtaleChart.s_smul_D {k:Type u} [Field k] {n:ℕ}
    {I:Ideal (MP (Fin n) k)} (ch:EtaleChart I)
    (f:MP (Fin n) k) :
    qM I ch.s •
      kD k (MP (Fin n) k⧸I) (qM I f) =
    ∑ l:Fin ch.m,qM I (ch.chartNum l f) •
      kD k (MP (Fin n) k⧸I)
        (qM I (X (ch.coord l))):=by
  let B:=MP (Fin n) k⧸I
  have hd:kD k B (qM I f) = ∑ i:Fin n,qM I (pderiv i f) •
        kD k B (qM I (X i)):=by
    induction f using AE with
    | C r =>
      have h0 : ∑ i:Fin n,qM I (pderiv i (C r)) •
          kD k B (qM I (X i))=0 :=
        sZ fun i _=>by
          rw[pderiv_C,map_zero]
          exact zero_smul B (kD k B (qM I (X i)))
      rw[h0]
      change kD k B (algebraMap k B r)=0
      exact(kD k B).map_algebraMap r
    | add f₁ f₂ h₁ h₂ =>
      rw[map_add,map_add (kD k B),h₁,h₂,←B4]
      exact sC rfl fun i _=>by rw[map_add (pderiv i),map_add (qM I),add_smul]
    | mul_X f j ih =>
      classical
      rw[map_mul,(kD k B).leibniz,ih,Cu]
      have x0 : ∀i:Fin n,qM I (pderiv i (f*X j)) •
            kD k B (qM I (X i)) =
          (qM I f*qM I
            ((Pi.single j (1:MP (Fin n) k):Fin n→_) i)) •
            kD k B (qM I (X i)) +
          qM I (X j) • (qM I (pderiv i f) •
            kD k B (qM I (X i))):=fun i=>by
        rw[BT,pderiv_X,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,add_smul]
        have hps:(Pi.single i (1:MP (Fin n) k):Fin n→_) j=(Pi.single j (1:MP (Fin n) k):Fin n→_) i:=by
          by_cases hij:i=j
          · subst hij;rfl
          · rw[Pi.single_eq_of_ne (Ne.symm hij),Pi.single_eq_of_ne hij]
        rw[hps,mul_smul (qM I (X j))]
      simp_rw [x0,B4]
      congr 1
      rw[Bt j (fun i _ hne=>by
          rw[Pi.single_eq_of_ne hne,map_zero,mul_zero]
          exact zero_smul B (kD k B (qM I (X i)))) (by simp),
        Pi.single_eq_same,map_one,mul_one]
  change qM I ch.s • _=_
  rw[hd,Cu]
  calc ∑ i:Fin n,qM I ch.s • (qM I (pderiv i f) •
        kD k B (qM I (X i)))
      = ∑ i:Fin n,qM I (pderiv i f) •
          (∑ l:Fin ch.m,qM I (ch.P l i) •
            kD k B (qM I (X (ch.coord l)))) :=
        sC rfl fun i _=>by rw[smul_comm,ch.hspan i]
    _ = ∑ l:Fin ch.m,qM I (ch.chartNum l f) •
          kD k B (qM I (X (ch.coord l))):=by
        calc ∑ i:Fin n,qM I (pderiv i f) •
              (∑ l:Fin ch.m,qM I (ch.P l i) •
                kD k B (qM I (X (ch.coord l))))
            = ∑ i:Fin n,∑ l:Fin ch.m,(qM I (pderiv i f*ch.P l i)) •
                  kD k B (qM I (X (ch.coord l))) :=
              sC rfl fun i _=>by
                rw[Cu];exact sC rfl fun l _=>by
                  rw[map_mul]
                  exact(@mul_smul B Ω[B⁄k] _ _ (qM I (pderiv i f))
                    (qM I (ch.P l i)) _).symm
          _ = ∑ l:Fin ch.m,∑ i:Fin n,(qM I (pderiv i f*ch.P l i)) •
                  kD k B (qM I (X (ch.coord l))) :=
              Cw
          _=_:=sC rfl fun l _=>by
              change _=(qM I (∑ i,pderiv i f*ch.P l i)) • _
              rw[map_sum,Finset.sum_smul]
private lemma EtaleChart.exactDeg_minimalPrime {k:Type u} [Field k] [PerfectField k]
    (ctx:P1Ctx k) {n:ℕ} {I:Ideal (MP (Fin n) k)}
    [IsReduced (MP (Fin n) k⧸I)] (ch:EtaleChart I)
    {p:Ideal (MP (Fin n) k)} (hp:p∈I.minimalPrimes) (hs:ch.s∉p) :
    p.IsPrime∧ExactDeg ctx ch.m p:=by
  have:p.IsPrime:=hp.1.1
  let B:=MP (Fin n) k⧸I
  let π:=qM I
  let pbar:Ideal B:=p.map π
  have hIp:I≤p:=hp.1.2
  have x0:pbar.comap π=p:=(iC π qS p).trans
      (by rw[←rK,show rH π=I from qK];exact sup_eq_left.mpr hIp)
  have:pbar.IsPrime:=iP qS (by have hk:rH π=I:=qK;rwa[hk])
  have hsp:π ch.s∉pbar:=fun hm=>hs (x0▸hm)
  let A:=lP pbar
  have bA:mB (Fin ch.m) A Ω[A⁄k]:=ch.localBasis pbar hsp
  have:IsReduced A:=⟨fun x ⟨m,hxm⟩=>by
    obtain⟨⟨b,t⟩,rfl⟩:=Ap pbar.primeCompl x
    dsimp only at hxm ⊢
    rw[←IsLocalization.mk'_pow] at hxm
    obtain⟨u,hu⟩:=(IsLocalization.mk'_eq_zero_iff (b^m) (t^m)).mp hxm
    have hpow:(u.1*b)^m=0:=by
      rcases m with _ | m'
      · rw[pow_zero,mul_one] at hu;exact absurd hu (fun h0=>u.2 (h0▸pbar.zero_mem))
      · rw[mul_pow,pow_succ u.1 m',mul_assoc,hu,mul_zero]
    exact(IsLocalization.mk'_eq_zero_iff b t).mpr ⟨u,eq_zero_of_pow_eq_zero hpow⟩⟩
  have x2:mI A = ⊥:=by
    rw[eq_bot_iff]
    intro x hx
    have x7:x∈(⊥ : Ideal A).radical:=by
      rw[Ideal.radical_eq_sInf,Ideal.mem_sInf]
      rintro Q ⟨-,hQp⟩
      have x3:Q.comap (algebraMap B A)≤pbar:=fun b hb=>by
        by_contra hnb
        exact hQp.ne_top (iE Q hb
          (jW A (⟨b,hnb⟩:pbar.primeCompl)))
      have hpc:(Q.comap (algebraMap B A)).comap π=p:=le_antisymm (fun g hg=>x0▸x3 (by change algebraMap B A (π g)∈Q;exact hg))
          (hp.2 ⟨(hQp.comap _).comap π,fun g hg=>by
            change algebraMap B A (π g)∈Q
            rw[a3.mpr hg,map_zero];exact Q.zero_mem⟩
            (fun g hg=>x0▸x3 hg))
      have x6:Q.comap (algebraMap B A)=pbar:=le_antisymm x3 fun b hb=>by
        obtain⟨g,rfl⟩:=qS b
        have hgp:g∈p:=x0▸hb
        rw[←hpc] at hgp;exact hgp
      have x5:mI A≤Q:=by
        intro z hz
        obtain⟨⟨b,t⟩,rfl⟩:=Ap pbar.primeCompl z
        dsimp only at hz ⊢
        have hbp:b∈pbar:=by
          by_contra hnb
          exact notMem_maximalIdeal.mpr
            ((i5 A pbar b t).mpr hnb) hz
        rw[IsLocalization.mk'_eq_mul_mk'_one]
        exact Q.mul_mem_right _ (show b∈Q.comap (algebraMap B A) by rwa[x6])
      exact x5 hx
    obtain⟨m,hm⟩:=x7;exact eq_zero_of_pow_eq_zero hm
  have hAfield:IsField A:=(IsLocalRing.isField_iff_maximalIdeal_eq).mpr x2
  let _:Field A:=hAfield.toField
  let L:=FractionRing (MP (Fin n) k⧸p)
  let toL_B:B→ₐ[k] L:=(aT k (MP (Fin n) k⧸p) L).comp (Ideal.Quotient.factorₐ k hIp)
  have x1 : ∀t:pbar.primeCompl,IsUnit (toL_B t.1):=fun ⟨b,hb⟩=>by
    obtain⟨g,rfl⟩:=qS b
    have hgp:g∉p:=fun h=>hb (iM π h)
    refine isUnit_iff_ne_zero.mpr fun h0=>hgp ?_
    have h0':algebraMap (MP (Fin n) k⧸p) L (qM p g)=0:=h0
    exact a3.mp ((AN _ L) (h0'.trans (map_zero _).symm))
  let toL:A→ₐ[k] L :=
    { a7 (M:=pbar.primeCompl) (g:=toL_B.toRingHom) x1 with
      commutes':=fun r=>by
        change a7 x1 (algebraMap B A (algebraMap k B r))=_
        rw[jF];exact toL_B.commutes r}
  have x4:gS toL:=fun z=>by
    obtain⟨q₀,s₀,hs₀,rfl⟩:=IsFractionRing.div_surjective (A:=MP (Fin n) k⧸p) z
    obtain⟨g₁,rfl⟩:=qS q₀
    obtain⟨g₂,rfl⟩:=qS s₀
    have hg₂:π g₂∉pbar:=fun hm =>
      mem_nonZeroDivisors_iff_ne_zero.mp hs₀
        (a3.mpr (by rw[←x0];exact hm))
    refine⟨jM A (π g₁) (⟨π g₂,hg₂⟩:pbar.primeCompl),?_⟩
    change a7 x1 (jM A (π g₁) ⟨π g₂,hg₂⟩)=_
    refine(jL x1 (π g₁) _ ⟨π g₂,hg₂⟩).mpr ?_
    have h1:toL_B.toRingHom (π g₁)=algebraMap _ L (qM p g₁):=rfl
    have h2:toL_B.toRingHom (π g₂)=algebraMap _ L (qM p g₂):=rfl
    have h20:algebraMap (MP (Fin n) k⧸p) L (qM p g₂)≠0 :=
      fun h0=>mem_nonZeroDivisors_iff_ne_zero.mp hs₀
        ((AN _ L) (h0.trans (map_zero _).symm))
    change toL_B.toRingHom (π g₁)=toL_B.toRingHom (π g₂)*_
    rw[h1,h2,mul_div_cancel₀ _ h20]
  let eAL:A≃ₐ[k] L:=Bw toL ⟨toL.toRingHom.injective,x4⟩
  let _:Algebra A L:=eAL.toAlgHom.toRingHom.toAlgebra
  have:IsScalarTower k A L:=f0 fun r=>(eAL.commutes r).symm
  have:Be A L:=Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f:=eAL.toRingEquiv) fun _=>rfl)
  let bL:mB (Fin ch.m) L Ω[L⁄k]:=(bA.baseChange L).map (g9 k A L)
  have hfin:mF L Ω[L⁄k]:=Ba bL
  have hfr:mK L Ω[L⁄k]=ch.m:=by
    rw[Ax bL,i1]
  exact⟨inferInstance,yr ctx hfin hfr⟩
private lemma z0F {k:Type u} [Field k] {n:ℕ}
  (I M:Ideal (MP (Fin n) k)) [M.IsMaximal] (hIM:I≤M)
  [Ideal.IsMaximal (M.map (qM I))] :
  mF k (rF (lP (M.map (qM I)))):=by
 let B:=MP (Fin n) k⧸I
 let π:=qM I
 let Mbar:Ideal B:=M.map π
 let P:=lP Mbar
 have hcom:Mbar.comap π=M:=(iC π qS M).trans
   (by rw[←rK,qK];exact sup_eq_left.mpr hIM)
 have hrz : ∀f,lR P (algebraMap (MP (Fin n) k) P f)=0↔f∈M :=
  fun f=>(lZ _).trans<|(A6 P Mbar (π f)).trans
    ⟨fun h=>hcom▸h,iM π⟩
 have:mF k (MP (Fin n) k⧸M):=zt M
 let fRM:MP (Fin n) k⧸M→ₐ[k] rF P:=Br M (aT k (MP (Fin n) k) (rF P))
   (fun f hf=>(hrz f).mpr hf)
 refine Module.Finite.of_surjective fRM.toLinearMap fun c=>?_
 obtain⟨z,rfl⟩:=An c
 obtain⟨⟨b,⟨t,ht⟩⟩,rfl⟩:=Ap Mbar.primeCompl z
 obtain⟨f₁,rfl⟩:=qS b
 obtain⟨f₂,rfl⟩:=qS t
 have x0:f₂∉M:=fun hm=>ht (iM π hm)
 let _:Field (MP (Fin n) k⧸M):=g5 M
 have x1:qM M f₂≠0:=fun h0=>x0 (a3.mp h0)
 obtain⟨g,hg⟩:=qS
  (qM M f₁*(qM M f₂)⁻¹)
 refine⟨qM M g,mul_right_cancel₀
  (show lR P (algebraMap B P (π f₂))≠0 from fun h0=>x0 ((hrz f₂).mp h0)) ?_⟩
 have hgf:g*f₂ - f₁∈M:=d5.mp (by rw[map_mul,hg,inv_mul_cancel_right₀ x1])
 have hmk:algebraMap B P (π f₂)*jM P (π f₁) ⟨π f₂,ht⟩=algebraMap B P (π f₁):=jK P (π f₁) ⟨π f₂,ht⟩
 change lR P (algebraMap _ P g)*lR P (algebraMap B P (π f₂))=lR P (jM P (π f₁) ⟨π f₂,ht⟩)*_
 rw[←map_mul,←map_mul,mul_comm (jM P _ _),hmk]
 have hmul:algebraMap (MP (Fin n) k) P g*algebraMap B P (π f₂)=algebraMap (MP (Fin n) k) P (g*f₂):=(map_mul _ g f₂).symm
 let x3:MP (Fin n) k→+* rF P:=(lR P).comp (algebraMap (MP (Fin n) k) P)
 have x2:x3 (g*f₂ - f₁)=0:=(hrz (g*f₂ - f₁)).mpr hgf
 rw[map_sub,sub_eq_zero] at x2
 exact(congrArg (lR P) hmul).trans x2
private lemma z0L {κ V W:Type u} [Field κ]
  [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
  (e:V→ₗ[κ] W) {m:ℕ} (b:mB (Fin m) κ W)
  (s:κ) (v₁ v₂:V) (c₁ c₂:Fin m→κ)
  (h1:s • e v₁ = ∑ l,c₁ l • b l) (h2:s • e v₂ = ∑ l,c₂ l • b l)
  (hdep : ¬LinearIndependent κ ![v₁,v₂])
  {r₀:Fin m} (hr₀:c₁ r₀≠0) (l:Fin m) :
  c₁ r₀*c₂ l - c₁ l*c₂ r₀=0:=by
 rw[e5] at hdep
 push Not at hdep
 obtain⟨a,ha,i,hai⟩:=hdep
 rw[Co] at ha
 change a 0 • v₁+a 1 • v₂=0 at ha
 have h0:=congrArg (fun w=>s • e w) ha
 simp only[map_add,map_smul,map_zero,smul_zero,smul_add,smul_comm s,h1,h2,Cu,smul_smul,←B4,←add_smul] at h0
 have x0:=e5.mp b.linearIndependent _ h0
 have ha1:a 1≠0:=fun h=>by
  have h0r:=x0 r₀;rw[h,zero_mul,add_zero] at h0r
  have ha0:a 0=0:=(mul_eq_zero.mp h0r).resolve_right hr₀
  fin_cases i;exacts [hai ha0,hai h]
 refine mul_left_cancel₀ ha1 ?_
 rw[mul_zero]
 linear_combination c₁ r₀*x0 l - c₁ l*x0 r₀
private lemma z0f {R:Type u} [CommRing R] {I M:Ideal R}
    [M.IsMaximal] (hIM:I≤M):(M.map (qM I)).IsMaximal :=
  Ah _<|by
    have hcom:(M.map (qM I)).comap (qM I)=M:=(iC _ qS M).trans
        (by rw[←rK,qK];exact sup_eq_left.mpr hIM)
    have hbij:gB (b1 (M.map (qM I))
        (Bq hIM) (fun b hb=>by
          obtain⟨f,rfl⟩:=qS b
          exact a3.mpr (hcom▸hb))) :=
      ⟨fun q₁ q₂ h=>by
        obtain⟨b₁,rfl⟩:=qS q₁
        obtain⟨b₂,rfl⟩:=qS q₂
        obtain⟨f₁,rfl⟩:=qS b₁
        obtain⟨f₂,rfl⟩:=qS b₂
        exact d5.mpr (iM _ (d5.mp h)),
       fun q=>by
        obtain⟨f,rfl⟩:=qS q
        exact⟨qM _ (qM I f),rfl⟩⟩
    let _:Field (R⧸M):=g5 M
    exact(Bm _ hbij).toMulEquiv.isField (Field.toIsField (R⧸M))
private lemma z0s {k R P:Type u} [Field k] [PerfectField k] [CommRing R]
    [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [Algebra k P] (ctx:P1Ctx k)
    [aF k P] [mF k (rF P)]
    {m:ℕ} (bP:mB (Fin m) P Ω[P⁄k])
    (φ:R→+* P) (M:Ideal R) (x1 : ∀f,lR P (φ f)=0↔f∈M)
    (s:R) (hs:s∉M) (num:Fin m→R→R)
    (hsp : ∀f:R,φ s • kD k P (φ f) = ∑ l,φ (num l f) • bP l) :
    mE P Ω[P⁄k]∧mF P Ω[P⁄k] ∧
    mF (rF P) (cS P) ∧
    mK (rF P) (cS P)=m ∧
    (∀f∈M,φ f∈mI P^2 ↔ ∀l:Fin m,num l f∈M) ∧
    (∀(f g:R),f∈M→g∈M → ∀r₀:Fin m,num r₀ f∉M→(∃(hfp:φ f∈mI P) (hgp:φ g∈mI P),¬LinearIndependent (rF P) (pairCot P hfp hgp)) → ∀l:Fin m,num r₀ f*num l g - num l f*num r₀ g∈M):=by
  let κ:=rF P
  have x4:mE P Ω[P⁄k]:=Module.Free.of_basis bP
  have x6:mF P Ω[P⁄k]:=Ba bP
  have hbij:=ctx.cotToKaehler_bij P
  let bκ:mB (Fin m) κ (κ ⊗[P] Ω[P⁄k]):=bP.baseChange κ
  let x5:mB (Fin m) κ (cS P):=bκ.map (LinearEquiv.ofBijective (ctx.cotToKaehler P) hbij).symm
  let x0:R→+* κ:=(lR P).comp φ
  have x3:x0 s≠0:=fun h0=>hs ((x1 s).mp h0)
  have x2 : ∀(f:R) (hfp:φ f∈mI P),x0 s • ctx.cotToKaehler P ((mI P).toCotangent ⟨_,hfp⟩) = ∑ l:Fin m,x0 (num l f) • bκ l:=fun f hfp=>by
    rw[ctx.cotToKaehler_apply]
    calc x0 s • ((1:κ) ⊗ₜ[P] kD k P (φ f))
        = (1:κ) ⊗ₜ[P] (φ s • kD k P (φ f)):=by
          rw[b0,a9];rfl
      _ = ∑ l:Fin m,x0 (num l f) • bκ l:=by
          rw[hsp f,B8]
          exact sC rfl fun l _=>by
            rw[Module.Basis.baseChange_apply,b0,a9];rfl
  refine⟨x4,x6,Ba x5,(Ax x5).trans (i1 m),?_,?_⟩
  · intro f hf
    have hfp:φ f∈mI P:=(lZ _).mp ((x1 f).mpr hf)
    rw[←b5 (mI P) ⟨_,hfp⟩,←map_eq_zero_iff (ctx.cotToKaehler P) hbij.1,←smul_eq_zero_iff_right x3,x2 f hfp]
    exact⟨fun h l=>(x1 _).mp (e5.mp bκ.linearIndependent _ h l),fun h=>sZ fun l _=>by rw[show x0 (num l f)=0 from(x1 _).mpr (h l),zero_smul]⟩
  · intro f g _ _ r₀ hr₀ ⟨hfp,hgp,hdep⟩ l
    have h0:=z0L (ctx.cotToKaehler P) bκ (x0 s) _ _
      (fun j=>x0 (num j f)) (fun j=>x0 (num j g))
      (x2 f hfp) (x2 g hgp) hdep (fun h=>hr₀ ((x1 _).mp h)) l
    refine(x1 _).mp ?_
    change x0 (num r₀ f*num l g - num l f*num r₀ g)=0
    rwa[map_sub,map_mul,map_mul]
private theorem EtaleChart.local_criteria {k:Type u} [Field k] [PerfectField k]
    (ctx:P1Ctx k) {n:ℕ} {I:Ideal (MP (Fin n) k)}
    [aS k (MP (Fin n) k⧸I)] (ch:EtaleChart I)
    {M:Ideal (MP (Fin n) k)} [M.IsMaximal] (hIM:I≤M) (hs:ch.s∉M) :
    let Mbar:Ideal (MP (Fin n) k⧸I):=M.map (qM I)
    Mbar.IsMaximal∧(∀[Mbar.IsMaximal],
    let P:=lP Mbar
    mE P Ω[P⁄k] ∧
    mF P Ω[P⁄k] ∧
    mF (rF P) (cS P) ∧
    mK (rF P) (cS P)=ch.m ∧
    (∀f∈M,algebraMap (MP (Fin n) k) P f∈mI P^2 ↔ ∀l:Fin ch.m,ch.chartNum l f∈M) ∧
    (∀(f g:MP (Fin n) k),f∈M→g∈M → ∀(r₀:Fin ch.m),ch.chartNum r₀ f∉M→(∃(hfp:algebraMap (MP (Fin n) k) P f∈mI P)
         (hgp:algebraMap (MP (Fin n) k) P g∈mI P),
         ¬LinearIndependent (rF P) (pairCot P hfp hgp)) →
      ∀l:Fin ch.m,ch.chartNum r₀ f*ch.chartNum l g - ch.chartNum l f*ch.chartNum r₀ g∈M)):=by
  intro Mbar
  let B:=MP (Fin n) k⧸I
  let π:=qM I
  have x0:Mbar.comap π=M:=(iC π qS M).trans
      (by rw[←rK,show rH π=I from qK];exact sup_eq_left.mpr hIM)
  refine⟨z0f hIM,fun {_}=>?_⟩
  let P:=lP Mbar
  have x2:π ch.s∉Mbar:=fun hm=>hs (by rw[←x0];exact hm)
  let bP:mB (Fin ch.m) P Ω[P⁄k]:=ch.localBasis Mbar x2
  have:aF k P:=aC k B P
  have:mF k (rF P):=z0F I M hIM
  refine z0s ctx bP (algebraMap (MP (Fin n) k) P) M (fun f=>?_)
    ch.s hs (fun l f=>ch.chartNum l f) (fun f=>?_)
  · rw[lZ]
    change algebraMap B P (π f)∈mI P↔f∈M
    rw[A6 P Mbar (π f)]
    exact⟨fun h=>x0▸h,fun h=>iM π h⟩
  · have hsp:=congrArg (l1 k k B P) (ch.s_smul_D f)
    simp only[map_smul,map_sum] at hsp
    have x1 : ∀g:MP (Fin n) k,l1 k k B P (kD k B (π g))=kD k P (algebraMap (MP (Fin n) k) P g) :=
      fun g=>AG k k B P (π g)
    have hsm : ∀(a:MP (Fin n) k) (ω:Ω[P⁄k]),π a • ω=algebraMap (MP (Fin n) k) P a • ω :=
      fun a ω=>(Aq P (π a) ω).symm
    rw[x1,hsm] at hsp
    refine hsp.trans (sC rfl fun l _=>?_)
    rw[x1,hsm];exact congrArg (_ • ·) (ch.localBasis_apply Mbar x2 l).symm
private lemma z0J {P ΩM:Type u} [CommRing P] [IsLocalRing P]
    [AddCommGroup ΩM] [Module P ΩM] [mE P ΩM] [mF P ΩM]
    {n:ℕ} (vP:Fin n→ΩM) (x2:uS P (tR vP) = ⊤) :
    ∃(m:ℕ) (coord:Fin m ↪ Fin n) (bP:mB (Fin m) P ΩM),∀l:Fin m,bP l=vP (coord l):=by
  classical
  let m:ℕ:=mK P ΩM
  let κ:=rF P
  let vκ:Fin n→κ ⊗[P] ΩM:=fun i=>(1:κ) ⊗ₜ[P] vP i
  have x0:uS κ (tR vκ) = ⊤:=by
    rw[eq_top_iff];intro w _
    refine AB w (uZ _) ?_
      (fun _ _ h1 h2=>uA _ h1 h2)
    intro c ω
    rw[show c ⊗ₜ[P] ω=c • ((1:κ) ⊗ₜ[P] ω) by
      rw[a9,smul_eq_mul,mul_one]]
    refine uM _ c ?_
    have hω:ω∈uS P (tR vP):=by rw[x2];trivial
    exact d8
      (p:=fun u _=>(1:κ) ⊗ₜ[P] u∈uS κ (tR vκ))
      (fun _ h=>by rcases h with ⟨i,rfl⟩;exact uB ⟨i,rfl⟩)
      (by simp)
      (fun _ _ _ _ h1 h2=>by rw[B5];exact uA _ h1 h2)
      (fun r _ _ hu=>by
        rw[b0,a9]
        exact uM _ (lR P r) hu) hω
  obtain⟨Eset,hEsub,hEspan,hEli⟩:=exists_linearIndependent κ (tR vκ)
  choose idx hidx using fun x:Eset=>hEsub x.2
  have hidx_inj:gI idx:=fun x₁ x₂ h =>
    eU ((hidx x₁).symm.trans ((congrArg vκ h).trans (hidx x₂)))
  have:Finite Eset:=Finite.of_injective idx hidx_inj
  let _:Fintype Eset:=fO Eset
  let x9:mB Eset κ (κ ⊗[P] ΩM):=Module.Basis.mk hEli (by rw[Subtype.range_coe,hEspan,x0])
  let bP₀:mB (Fin m) P ΩM:=Module.finBasis P ΩM
  have xa:fC Eset=m:=by
    have h1:=Ax x9
    have h2:=Ax (bP₀.baseChange κ)
    rw[i1] at h2;omega
  let eFin:Fin m ≃ Eset:=(Fintype.equivFinOfCardEq xa).symm
  let coord:Fin m ↪ Fin n:=⟨fun l=>idx (eFin l),hidx_inj.comp eFin.injective⟩
  let N:Submodule P ΩM:=uS P (tR fun l:Fin m=>vP (coord l))
  have hNtop:N = ⊤:=by
    let Qmod:=ΩM⧸N
    have xf:(⊤ : Submodule P Qmod).FG:=Module.Finite.fg_top
    have hle:(⊤ : Submodule P Qmod)≤mI P • (⊤ : Submodule P Qmod):=by
      rintro q₀ -
      obtain⟨ω,rfl⟩:=uR N q₀
      have h1:(1:κ) ⊗ₜ[P] ω∈uS κ (tR fun l:Fin m=>vκ (coord l)):=by
        have hrg:tR (fun l:Fin m=>vκ (coord l))=(Eset:Set (κ ⊗[P] ΩM)):=by
          ext z;refine⟨fun ⟨l,hl⟩=>?_,fun hz=>⟨eFin.symm ⟨z,hz⟩, by simp[coord,hidx]⟩⟩
          rw[←hl];change vκ (idx (eFin l))∈Eset;rw[hidx (eFin l)];exact(eFin l).2
        rw[hrg,hEspan,x0];trivial
      obtain⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun κ).mp h1
      choose r hr using fun l:Fin m=>An (c l)
      let ω':ΩM:=ω - ∑ l:Fin m,r l • vP (coord l)
      have x7 : ∑ l:Fin m,r l • ((1:κ) ⊗ₜ[P] vP (coord l)) = ∑ l:Fin m,c l • vκ (coord l):=sC rfl fun l _=>by rw[←hr l];rfl
      have x3:(1:κ) ⊗ₜ[P] ω'=0:=by
        simp only[ω',TensorProduct.tmul_sub,B8,b0]
        rw[x7,hc,sub_self]
      have x5:ω'∈mI P • (⊤ : Submodule P ΩM):=by
        have xb:ω' = ∑ l:Fin m,bP₀.repr ω' l • bP₀ l:=(bP₀.sum_repr ω').symm
        rw[xb] at x3 ⊢
        simp only[B8,b0] at x3
        have xc : ∑ l:Fin m,lR P (bP₀.repr ω' l) •
            (bP₀.baseChange κ l)=0:=by
          rw[←x3];exact sC rfl fun l _=>by
            rw[Module.Basis.baseChange_apply,a9];rfl
        have hrc:=e5.mp (bP₀.baseChange κ).linearIndependent _ xc
        exact uN _ fun l _ =>
          Submodule.smul_mem_smul ((lZ _).mp (hrc l)) C4
      have xe:N.mkQ ω=N.mkQ ω':=by
        rw[eq_comm,←sub_eq_zero,←map_sub,Submodule.mkQ_apply,uK,show ω' - ω = -(∑ l:Fin m,r l • vP (coord l)) by
            simp only[ω',sub_sub_cancel_left]]
        exact Submodule.neg_mem _ (uN _ fun l _ =>
          uM _ _ (uB (Set.mem_range_self l)))
      change N.mkQ ω∈mI P • ⊤;rw[xe]
      exact Submodule.smul_induction_on'
        (p:=fun z _=>N.mkQ z∈mI P • ⊤) x5
        (fun a ha u _=>by rw[map_smul];exact Submodule.smul_mem_smul ha C4)
        (fun _ _ _ _ h1 h2=>by rw[map_add];exact uA _ h1 h2)
    have xd:(⊤ : Submodule P Qmod) = ⊥:=Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (mI P) ⊤ xf hle
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    rw[eq_top_iff];intro ω _
    have:(Bc (p:=N) ω:Qmod)∈(⊥ : Submodule P Qmod):=by
      rw[←xd];trivial
    exact(uK N).mp this
  let ψ:(Fin m→P)→ₗ[P] ΩM:=Fintype.linearCombination P (fun l:Fin m=>vP (coord l))
  have x4:gS ψ:=by
    rw[←Bb,Fintype.range_linearCombination];exact hNtop
  let x8:(Fin m→P)→ₗ[P] (Fin m→P):=(Finsupp.linearEquivFunOnFinite P P (Fin m)).toLinearMap.comp (bP₀.repr.toLinearMap.comp ψ)
  have x1:gI x8:=OrzechProperty.injective_of_surjective_endomorphism
    x8 ((Finsupp.linearEquivFunOnFinite P P (Fin m)).surjective.comp
      (bP₀.repr.surjective.comp x4))
  have x6:gI ψ:=fun _ _ h=>x1 (by simp[x8,h])
  let bP:mB (Fin m) P ΩM:=Module.Basis.mk (v:=fun l=>vP (coord l))
    (by rw[e5];intro a ha
        exact congrFun (x6 (by simpa[ψ,Fintype.linearCombination_apply] using ha))) hNtop.ge
  exact⟨m,coord,bP,fun l=>by simp[bP]⟩
private lemma yY {k:Type u} [Field k] {n:ℕ}
    {A:Type u} [CommRing A] [Algebra k A]
    (φ:MP (Fin n) k→ₐ[k] A)
    (f:MP (Fin n) k) :
    kD k A (φ f) = ∑ i:Fin n,φ (pderiv i f) • kD k A (φ (X i)):=by
  classical
  let δ:=kD k A
  induction f using AE with
  | C r =>
    simp only[pderiv_C,map_zero]
    rw[sZ fun i _=>zero_smul A (δ (φ (X i))),←algebraMap_eq,φ.commutes]
    exact δ.map_algebraMap r
  | add f₁ f₂ h₁ h₂ =>
    rw[map_add (f:=φ),map_add (f:=δ),h₁,h₂,←B4]
    exact sC rfl fun i _=>by rw[map_add,map_add,add_smul]
  | mul_X f j ih =>
    rw[map_mul,δ.leibniz,ih,Cu]
    have h1 : ∀i:Fin n,φ (pderiv i (f*X j)) • δ (φ (X i))=(φ f*φ ((Pi.single j (1:MP (Fin n) k):Fin n→_) i)) • δ (φ (X i))+φ (X j) • (φ (pderiv i f) • δ (φ (X i))):=fun i=>by
      rw[BT,pderiv_X,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,add_smul,mul_smul (φ (X j))]
      have hps:(Pi.single i (1:MP (Fin n) k):Fin n→_) j=(Pi.single j (1:MP (Fin n) k):Fin n→_) i:=by
        by_cases hij:i=j
        · subst hij;rfl
        · rw[Pi.single_eq_of_ne (Ne.symm hij),Pi.single_eq_of_ne hij]
      rw[hps]
    rw[sC rfl fun i _=>h1 i,B4];congr 1
    rw[Bt j
      (fun i _ hne=>by
        rw[Pi.single_eq_of_ne hne,map_zero,mul_zero]
        exact zero_smul A (δ (φ (X i))))
      (fun h=>absurd (sV j) h),
      Pi.single_eq_same,map_one,mul_one]
private lemma zV {R:Type u} [CommRing R] {q:Ideal R} (hq:q.IsPrime)
    {ι:Type*} (S:Finset ι) (f:ι→R) (hf : ∀x∈S,f x∉q) :
    (∏ x∈S,f x)∉q:=by
  classical
  induction S using BE with
  | empty=>intro h1;exact hq.ne_top (iE q h1 isUnit_one)
  | insert x S hx ih =>
    intro hm;rw[BV hx] at hm
    exact(hq.mem_or_mem hm).elim (hf x (f5 x S))
      (ih fun y hy=>hf y (f6 hy))
private theorem z07 {k:Type u} [Field k] {n:ℕ}
    (I:Ideal (MP (Fin n) k))
    [aS k (MP (Fin n) k⧸I)] :
    ∃charts:List (EtaleChart I),∀q:Ideal (MP (Fin n) k),q.IsPrime→I≤q → ∃ch∈charts,ch.s∉q:=by
  classical
  let R:=MP (Fin n) k
  let B:=R⧸I
  let π:R→+* B:=qM I
  have x9 : ∀q:Ideal R,q.IsPrime→I≤q → ∃ch:EtaleChart I,ch.s∉q:=by
    intro q hqp hIq
    let qbar:Ideal B:=q.map π
    have x8:qbar.comap π=q:=(iC π qS q).trans
        (by rw[←rK,show rH π=I from qK];exact sup_eq_left.mpr hIq)
    have:qbar.IsPrime:=iP qS (by have hk:rH π=I:=qK;rwa[hk])
    let P:=lP qbar
    have:aF k P:=aC k B P
    have:aE k P:=Algebra.EssFiniteType.comp k B P
    have:mE P Ω[P⁄k]:=Module.free_of_flat_of_isLocalRing
    let vP:Fin n→Ω[P⁄k]:=fun i=>kD k P (algebraMap R P (X i))
    have x1:uS P (tR vP) = ⊤:=by
      rw[eq_top_iff,←A1
        (R:=k) (S:=B) (T:=P) qbar.primeCompl]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨b,rfl⟩
      obtain⟨f,rfl⟩:=qS b
      simp only[Function.comp_apply,AG]
      induction f using AE with
      | C r =>
        change kD k P (algebraMap k P r)∈_
        rw[AH];exact uZ _
      | add f₁ f₂ h₁ h₂ =>
        rw[map_add,map_add,map_add];exact uA _ h₁ h₂
      | mul_X f i ih =>
        rw[map_mul,map_mul,BT]
        exact uA _
          (uM _ _ (uB ⟨i,rfl⟩))
          (uM _ _ ih)
    obtain⟨m,coord,bP,hbP⟩:=z0J (P:=P) (ΩM:=Ω[P⁄k]) vP x1
    let cP:Fin m→Fin n→P:=fun l i=>bP.repr (vP i) l
    have xj : ∀lp:Fin m × Fin n,∃(a t:R) (htq:t∉q),jM P (π a)
          (⟨π t,fun h=>htq (x8▸h)⟩:qbar.primeCompl) =
          cP lp.1 lp.2:=fun lp=>by
      obtain⟨⟨b,⟨tb,htb⟩⟩,heq⟩:=Ap qbar.primeCompl (cP lp.1 lp.2)
      obtain⟨a,rfl⟩:=qS b
      obtain⟨t,rfl⟩:=qS tb
      exact⟨a,t,fun h=>htb (iM π h),heq⟩
    choose a₀ t₀ ht₀ ht₀eq using xj
    let s₀:R:=∏ lp:Fin m × Fin n,t₀ lp
    have hs₀:s₀∉q:=zV hqp sU t₀ fun lp _=>ht₀ lp
    let P₁:Fin m→Fin n→R:=fun l i =>
      a₀ (l,i) * ∏ lp∈Finset.univ.erase (l,i),t₀ lp
    have x0 : ∀l i,algebraMap R P (P₁ l i)=algebraMap R P s₀*cP l i:=fun l i=>by
      have xd:s₀=t₀ (l,i) * ∏ lp∈Finset.univ.erase (l,i),t₀ lp:=(Bn sU t₀ (sV (l,i))).symm
      let xb:qbar.primeCompl:=⟨π (t₀ (l,i)),fun h=>ht₀ (l,i) (x8▸h)⟩
      have xe:algebraMap B P (π (t₀ (l,i)))*jM P (π (a₀ (l,i))) xb=algebraMap B P (π (a₀ (l,i))):=jK P (π (a₀ (l,i))) xb
      rw[←ht₀eq (l,i),xd]
      change algebraMap B P (π (a₀ (l,i)*_))=algebraMap B P (π (t₀ (l,i)*_))*jM P (π (a₀ (l,i))) xb
      rw[map_mul,map_mul,map_mul,map_mul,mul_right_comm (algebraMap B P (π (t₀ (l,i)))),xe,mul_comm]
    have hkill : ∀z:R,algebraMap R P z=0 → ∃u:R,u∉q∧u*z∈I:=fun z hz=>by
      obtain⟨⟨ub,hub⟩,huz⟩:=(jZ qbar.primeCompl P (π z)).mp hz
      obtain⟨u,rfl⟩:=qS ub
      exact⟨u,fun h=>hub (iM π h),a3.mp (by simpa[map_mul] using huz)⟩
    have x2 : ∀lr:Fin m × Fin m,∃u:R,u∉q∧u*(P₁ lr.1 (coord lr.2) - if lr.1=lr.2 then s₀ else 0)∈I:=by
      intro ⟨l,r⟩
      refine hkill _ ?_
      have hc:cP l (coord r)=if l=r then 1 else 0:=by
        change bP.repr (vP (coord r)) l=_
        rw[←hbP r,Module.Basis.repr_self,Finsupp.single_apply]
        by_cases h:l=r <;> simp[h,eq_comm]
      rw[map_sub,x0,hc]
      split_ifs <;> simp
    choose uD huD using x2
    obtain⟨G,hG⟩:=(IsNoetherian.noetherian I:I.FG)
    have x6 : ∀lg:Fin m × G,∃v:R,v∉q∧v*(∑ i:Fin n,pderiv i lg.2.1*P₁ lg.1 i)∈I:=by
      intro ⟨l,⟨g,hgG⟩⟩
      refine hkill _ ?_
      have hgI:g∈I:=hG▸iB hgG
      have hDg0:kD k P (algebraMap R P g)=0:=by
        change kD k P (algebraMap B P (π g))=0
        rw[a3.mpr hgI,map_zero,map_zero]
      have hdg:=yY (A:=P) (aT k R P) g
      have hcl:=congrArg (fun ω=>algebraMap R P s₀*bP.repr ω l) (hDg0.symm.trans hdg)
      simp only[map_zero,Finsupp.zero_apply,mul_zero,map_sum,LinearEquiv.map_smul,Finsupp.coe_finsetSum,Finsupp.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hcl
      rw[f9] at hcl
      rw[map_sum]
      refine Eq.trans (sC rfl fun i _=>?_) hcl.symm
      rw[map_mul,x0];change _=algebraMap R P s₀*(algebraMap R P (pderiv i g)*cP l i)
      ring
    choose vR hvR using x6
    have x3 : ∀i:Fin n,∃w:R,w∉q∧π w • (π s₀ • kD k B (π (X i)) - ∑ l:Fin m,π (P₁ l i) • kD k B (π (X (coord l))))=0:=by
      intro i
      let ω:Ω[B⁄k]:=π s₀ • kD k B (π (X i)) - ∑ l:Fin m,π (P₁ l i) • kD k B (π (X (coord l)))
      have xf:l1 k k B P ω=0:=by
        simp only[ω,map_sub,map_smul,map_sum,AG]
        have xc : ∀(b:B) (z:Ω[P⁄k]),b • z=(algebraMap B P b) • z :=
          fun b z=>(Aq P b z).symm
        have xa : ∑ l:Fin m,π (P₁ l i) •
            kD k P (algebraMap B P (π (X (coord l)))) =
            algebraMap R P s₀ • ∑ l:Fin m,cP l i • bP l:=by
          rw[Cu];refine sC rfl fun l _=>?_
          rw[xc,hbP l];change algebraMap R P (P₁ l i) • vP (coord l)=_
          rw[x0,mul_smul]
        rw[xc,xa,bP.sum_repr];exact sub_self _
      obtain⟨⟨wb,hwb⟩,hwz⟩:=(IsLocalizedModule.mk'_eq_zero'
        (f:=l1 k k B P) (1:qbar.primeCompl)).mp<|by
        rw[IsLocalizedModule.mk'_one];exact xf
      obtain⟨w,rfl⟩:=qS wb
      exact⟨w,fun h=>hwb (iM π h),hwz⟩
    choose wS hwS using x3
    let U:R:=(∏ lr:Fin m × Fin m,uD lr)*(∏ lg:Fin m × G,vR lg)*(∏ i:Fin n,wS i)
    have hU:U∉q:=by
      have h1:(∏ lr:Fin m × Fin m,uD lr)∉q:=zV hqp _ _ fun lr _=>(huD lr).1
      have h2:(∏ lg:Fin m × G,vR lg)∉q:=zV hqp _ _ fun lg _=>(hvR lg).1
      have h3:(∏ i:Fin n,wS i)∉q:=zV hqp _ _ fun i _=>(hwS i).1
      exact fun hm=>(hqp.mem_or_mem hm).elim
        (fun hm12=>(hqp.mem_or_mem hm12).elim h1 h2) h3
    have x5 : ∀lr,uD lr ∣ U:=fun lr =>
      (Finset.dvd_prod_of_mem uD (sV lr)).trans
        ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
    have x4 : ∀lg,vR lg ∣ U:=fun lg =>
      (Finset.dvd_prod_of_mem vR (sV lg)).trans
        ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    have x7 : ∀i,wS i ∣ U:=fun i =>
      (Finset.dvd_prod_of_mem wS (sV i)).trans (dvd_mul_left _ _)
    refine⟨{
      s:=U*s₀
      m:=m
      coord:=coord
      P:=fun l i=>U*P₁ l i
      hdiag:=fun l r=>by
        obtain⟨z,hz⟩:=x5 (l,r)
        have xh:U*P₁ l (coord r) - (if l=r then U*s₀ else 0)=z*(uD (l,r)*(P₁ l (coord r) - if l=r then s₀ else 0)):=by
          rw[hz];split_ifs <;> ring
        rw[xh];exact I.mul_mem_left z (huD (l,r)).2
      hrel:=fun l g hg=>by
        rw[←hG] at hg
        refine d8
          (p:=fun g _=>∑ i:Fin n,pderiv i g*(U*P₁ l i)∈I)
          (fun g₀ hg₀=>by
            obtain⟨z,hz⟩:=x4 (l,⟨g₀,hg₀⟩)
            have he : ∑ i:Fin n,pderiv i g₀*(U*P₁ l i)=z*(vR (l,⟨g₀,hg₀⟩) * ∑ i:Fin n,pderiv i g₀*P₁ l i):=by
              rw[hz,f9,f9]
              exact sC rfl fun _ _=>by ring
            rw[he];exact I.mul_mem_left z (hvR (l,⟨g₀,hg₀⟩)).2)
          (by simp)
          (fun _ _ _ _ h1 h2=>by
            simp only[map_add,add_mul,B4];exact I.add_mem h1 h2)
          (fun a g₀ hg₀ h1=>by
            have he : ∑ i:Fin n,pderiv i (a • g₀)*(U*P₁ l i)=a*(∑ i:Fin n,pderiv i g₀*(U*P₁ l i))+g₀*(∑ i:Fin n,pderiv i a*(U*P₁ l i)):=by
              rw[smul_eq_mul,f9,f9,←B4]
              exact sC rfl fun i _=>by
                rw[BT,smul_eq_mul,smul_eq_mul];ring
            rw[he];exact I.add_mem (I.mul_mem_left a h1) (I.mul_mem_right _ (hG▸hg₀))) hg
      hspan:=fun i=>by
        obtain⟨z,hz⟩:=x7 i
        have h0:=congrArg (π z • ·) (hwS i).2
        rw[smul_zero] at h0
        rw[smul_sub,smul_sub,sub_eq_zero,Cu,Cu] at h0
        have xi:π (U*s₀) • kD k B (π (X i))=π z • (π (wS i) • (π s₀ • kD k B (π (X i)))):=by
          rw[hz,show wS i*z*s₀=z*(wS i*s₀) by ring,map_mul,map_mul]
          exact(mul_smul (π z) (π (wS i)*π s₀) (kD k B (π (X i)))).trans
            (congrArg (π z • ·) (mul_smul (π (wS i)) (π s₀) (kD k B (π (X i)))))
        rw[xi,h0];refine sC rfl fun l _=>?_
        symm
        rw[hz,show wS i*z*P₁ l i=z*(wS i*P₁ l i) by ring,map_mul,map_mul]
        exact(mul_smul (π z) (π (wS i)*π (P₁ l i))
          (kD k B (π (X (coord l))))).trans
          (congrArg (π z • ·) (mul_smul (π (wS i)) (π (P₁ l i))
            (kD k B (π (X (coord l))))))
    },fun hm=>(hqp.mem_or_mem hm).elim hU hs₀⟩
  let Sset:Set R:=tR (fun ch:EtaleChart I=>ch.s)
  have htop:I⊔iS Sset = ⊤:=by
    by_contra hne
    obtain⟨M,hMm,hle⟩:=iX _ hne
    obtain⟨ch,hch⟩:=x9 M hMm.isPrime (le_sup_left.trans hle)
    exact hch (hle (iW (iB ⟨ch,rfl⟩)))
  have h1:(1:R)∈I⊔iS Sset:=by rw[htop];trivial
  rw[C5] at h1
  obtain⟨a,haI,b,hbS,hab⟩:=h1
  obtain⟨T,hTsub,hbT⟩:=Submodule.mem_span_finite_of_mem_span hbS
  choose chOf hchOf using fun s:T=>hTsub s.2
  refine⟨(sU:Finset T).toList.map chOf,fun q hqp hIq=>?_⟩
  by_contra hall;push Not at hall
  have xg:b∈q:=d7.mpr (fun s hs=>by
    have:=hall (chOf ⟨s,hs⟩) (List.mem_map.mpr ⟨⟨s,hs⟩,Finset.mem_toList.mpr
      (sV _),rfl⟩)
    have heq:(chOf ⟨s,hs⟩).s=s:=hchOf ⟨s,hs⟩
    rwa[heq] at this) hbT
  exact hqp.ne_top (iE q (hab▸q.add_mem (hIq haI) xg) isUnit_one)
private lemma exactDeg_unique {k:Type u} [Field k] (ctx:P1Ctx k)
  {n c₁ c₂:ℕ} {p:Ideal (MP (Fin n) k)}
  (h1:ExactDeg ctx c₁ p) (h2:ExactDeg ctx c₂ p):c₁=c₂:=by
 by_contra hne
 rcases lt_trichotomy c₁ c₂ with hlt | heq | hgt
 ·exact h2.2 c₁ hlt h1.1
 ·exact hne heq
 ·exact h1.2 c₂ hgt h2.1
private lemma exactDeg_bot {k:Type u} [Field k] (ctx:P1Ctx k) (n:ℕ):ExactDeg ctx n (⊥ : Ideal (MP (Fin n) k)):=by
 have:(⊥ : Ideal (MP (Fin n) k)).IsPrime:=C2
 rw[zJ ctx,(BB k (MP (Fin n) k)).trdeg_eq,Ao,Cardinal.mk_fintype,i1,Cardinal.lift_natCast]
end N3
private noncomputable def yQ (k:Type u) [Field k]:N3.P1Ctx k where
 quotDim:=N1.quotDim
 quotDim_def _ _:=rfl
 idealHilbertPoly:=N1.idealHilbertPoly
 idealHilbertPoly_ev:=N1.z5
 poly_vanish_above:=by
  intro P c B ⟨M₀,_,hM⟩
  have hQ:=N1.zH (P:=pC (max B 0)*pX^c+P)
   (c:=c) (B:=2*max B 0) ⟨M₀,fun M hM0=>by
    have hab:=abs_le.mp (hM M hM0)
    have hBm:B*(M:ℚ)^c≤max B 0*(M:ℚ)^c:=mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg (nP M) c)
    simp only[Polynomial.eval_add,pM,pK,pW,pV]
    exact⟨by linarith, by linarith⟩⟩
  intro j hj
  have:=hQ j hj
  have h0:(pC (max B 0)*pX^c).coeff j=0:=by
   rw[e8,e9,if_neg (by omega),mul_zero]
  rw[Polynomial.coeff_add,h0,zero_add] at this
  exact this
 poly_diff_coeff:=fun hP D=>N1.poly_diff_coeff hP D
 hdegQ_nonneg:=fun {n c I} h=>by
  have h1:0≤(nK c:ℚ)*(N1.idealHilbertPoly I).coeff c:=N1.hdegQ_nonneg h
  have h2:(0:ℚ) < (nK c:ℚ):=by exact_mod_cast Nat.factorial_pos c
  exact nonneg_of_mul_nonneg_right h1 h2
 hasDeg_mono:=fun {n c I J} hle h=>by
  obtain⟨h1,h2⟩:=N1.hasDeg_mono hle h
  have hf:(0:ℚ) < (nK c:ℚ):=by exact_mod_cast Nat.factorial_pos c
  exact⟨h1,le_of_mul_le_mul_left h2 hf⟩
 hasDeg_slice:=fun {_ _ _ _} _ h {_} hD hp=>(N1.hasDeg_slice h hD hp).1
 one_le_hdegQ_zero:=fun hI h=>by
  simpa[N1.hdegQ] using N1.one_le_hdegQ_zero hI h
 isMaximal_of_hasDeg_zero:=fun {_ _} _ h=>N1.isMaximal_of_hasDeg_zero h
 cotToKaehler:=N2.cotToKaehler
 cotToKaehler_apply:=N2.cotToKaehler_apply
 cotToKaehler_bij:=fun {_} P _ _ _ _ _ _ _ _=>N2.yd P
namespace N4
open scoped BigOperators Classical
open MvPolynomial
private structure SieveCtx (k:Type u) [Field k] where
  quotDim : ∀{n:ℕ},Ideal (MP (Fin n) k)→ℕ→ℕ
  quotDim_def : ∀{n:ℕ} (I:Ideal (MP (Fin n) k)) (M:ℕ),quotDim I M=mK k
      (↥(rD (Fin n) k M)⧸(I.restrictScalars k).comap (rD (Fin n) k M).subtype)
  HasDeg : ∀{n:ℕ},ℕ→Ideal (MP (Fin n) k)→Prop
  ExactDeg : ∀{n:ℕ},ℕ→Ideal (MP (Fin n) k)→Prop
  exactDeg_hasDeg : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},ExactDeg c I→HasDeg c I
  exactDeg_not_zero : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},ExactDeg (c+1) I → ¬HasDeg 0 I
  hdegQ : ∀{n:ℕ},ℕ→Ideal (MP (Fin n) k)→ℚ
  hdegQ_nonneg : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},HasDeg c I→0≤hdegQ c I
  exactDeg_hdegQ_ge : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},I ≠ ⊤ → ExactDeg c I→(1:ℚ)≤(nK c:ℚ)*hdegQ c I
  one_le_hdegQ_zero : ∀{n:ℕ} {I:Ideal (MP (Fin n) k)},I ≠ ⊤ → HasDeg 0 I→(1:ℚ)≤hdegQ 0 I
  isMaximal_of_hasDeg_zero : ∀{n:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],HasDeg 0 p→p.IsMaximal
  quotDim_ge_of_not_zero : ∀{n:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],¬HasDeg 0 p → ∀ τ:ℕ,τ+1≤quotDim p τ
  hasDeg_slice : ∀{n c D:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],HasDeg (c+1) p → ∀{P:MP (Fin n) k},P.totalDegree≤D→P∉p→HasDeg c (p⊔iS {P})∧hdegQ c (p⊔iS {P})≤(D:ℚ)*hdegQ (c+1) p
  hdegQ_sum_incomparable : ∀{n c:ℕ} {J:Ideal (MP (Fin n) k)},HasDeg c J → ∀(F:Finset (Ideal (MP (Fin n) k))),(∀q∈F,q.IsPrime)→(∀q∈F,J≤q)→(∀q₁∈F,∀q₂∈F,q₁≠q₂ → ¬q₂≤q₁)→(∀q∈F,HasDeg c q) ∧ ∑ q∈F,hdegQ c q≤hdegQ c J
  exactDeg_slice_min : ∀{n c:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],ExactDeg (c+1) p → ∀{u:MP (Fin n) k},u∉p → ∀{q:Ideal (MP (Fin n) k)},q∈(p⊔iS {u}).minimalPrimes→q.IsPrime∧ExactDeg c q
  finrank_img_ge : ∀{n:ℕ} (J:Ideal (MP (Fin n) k))
    [mF k (MP (Fin n) k⧸J)] (d:ℕ),
    min (d+1) (mK k (MP (Fin n) k⧸J))≤mK k ((rD (Fin n) k d).map
        (qA k J).toLinearMap)
  maxIdeal_finite : ∀{n:ℕ} (M:Ideal (MP (Fin n) k)) [M.IsMaximal],mF k (MP (Fin n) k⧸M)
private lemma zm {k:Type u} [Field k] [Fintype k] (n d:ℕ):mF k (rD (Fin n) k d)∧Finite (rD (Fin n) k d):=by
 classical
 let exps:Finset (Fin n →₀ ℕ):=(Cl fun _:Fin n=>sA (d+1)).image
   AM.symm
 let S:Set (rD (Fin n) k d) :=
  {x | ∃a∈exps,x.1=mO a 1}
 have x0:S.Finite:=by
  refine(exps.finite_toSet.image (fun a=>(mO a 1:MP (Fin n) k))).preimage
   (Subtype.val_injective.injOn) |> Set.Finite.subset<|fun x ⟨a,ha,hx⟩=>⟨a,ha,hx.symm⟩
 have hspan:uS k S = ⊤:=by
  rw[eq_top_iff];rintro⟨f,hf⟩ -
  have hfd:f.totalDegree≤d:=(@rM (Fin n) k _ _ _).mp hf
  have hsum:(⟨f,hf⟩:rD (Fin n) k d) = ∑ a∈f.support.attach,f.coeff a.1 • ⟨mO a.1 1,(@rM (Fin n) k _ _ _).mpr<|by
      rw[totalDegree_monomial _ one_ne_zero];exact(le_totalDegree a.2).trans hfd⟩:=by
   apply eU
   change f=_
   simp only[AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,smul_monomial,smul_eq_mul,mul_one]
   rw[C3 f.support (fun a=>mO a (f.coeff a))]
   exact f.as_sum
  rw[hsum]
  refine uN _ fun a _=>uM _ _ (uB ?_)
  refine⟨a.1,i9.mpr ⟨a.1,Fintype.mem_piFinset.mpr fun i=>e4.mpr ?_,Finsupp.equivFunOnFinite.symm_apply_apply a.1⟩,rfl⟩
  have hai:a.1 i≤a.1.sum (fun _ e=>e):=by
   by_cases h0:a.1 i=0
   ·omega
   ·exact Bu (f:=fun j=>a.1 j) (fun _ _=>CV _)
     (dS.mpr h0)
  have:=(le_totalDegree a.2).trans hfd;omega
 have hmf:mF k (rD (Fin n) k d):=⟨(Submodule.fg_def (N:=(⊤ : Submodule k
   (rD (Fin n) k d)))).mpr ⟨S,x0,hspan⟩⟩
 exact⟨hmf,g2 k⟩
private lemma yN {k:Type u} [Field k] [Fintype k]
    (ctx:SieveCtx k) {p_ch:ℕ} [CharP k p_ch] (hp:p_ch.Prime)
    {n τ:ℕ} {q:Ideal (MP (Fin n) k)} [q.IsPrime]
    (s' a₀:MP (Fin n) k) (hs':s'∉q) {r:ℕ} (hr:r≤ctx.quotDim q τ)
    [Fintype (rD (Fin n) k τ)] :
    ((Finset.univ.filter (fun g:rD (Fin n) k τ =>
        a₀+s'*g.1^p_ch∈q)).card:ℝ) ≤
      (fC (rD (Fin n) k τ):ℝ)*(fC k:ℝ)^(- (r:ℤ)):=by
  classical
  have:Fact p_ch.Prime:=⟨hp⟩
  have:CharP (MP (Fin n) k) p_ch:=charP_of_injective_algebraMap (C_injective (Fin n) k) p_ch
  let V:=rD (Fin n) k τ
  have x9:mF k V:=(zm n τ).1
  let S:Finset V:=Finset.univ.filter (fun g:V=>a₀+s'*g.1^p_ch∈q)
  by_cases hne:S.Nonempty
  · obtain⟨g₁,hg₁⟩:=hne
    have x3:a₀+s'*g₁.1^p_ch∈q:=(a2.mp hg₁).2
    let W:Submodule k V:=(q.restrictScalars k).comap V.subtype
    let Wset:Finset V:=Finset.univ.filter (· ∈ W)
    have x2:S.card≤Wset.card:=by
      refine sJ (fun g=>g - g₁) (fun g hg=>?_)
        (fun x _ y _ h=>sub_left_injective h)
      have hgq:a₀+s'*g.1^p_ch∈q:=(a2.mp hg).2
      have x6:s'*(g.1 - g₁.1)^p_ch∈q:=by
        rw[sub_pow_char]
        have:s'*(g.1^p_ch - g₁.1^p_ch)=(a₀+s'*g.1^p_ch) - (a₀+s'*g₁.1^p_ch):=by ring
        rw[this];exact q.sub_mem hgq x3
      have hpow:(g.1 - g₁.1)^p_ch∈q:=(Ideal.IsPrime.mem_or_mem ‹q.IsPrime› x6).resolve_left hs'
      exact a2.mpr ⟨sV _,Ideal.IsPrime.mem_of_pow_mem ‹q.IsPrime› p_ch hpow⟩
    have x4:Wset.card=fC W:=by
      rw[←Cm]
      exact BX (Equiv.subtypeEquivRight fun _=>by simp[Wset])
    have hrn:mK k (V⧸W)+mK k W=mK k V:=Submodule.finrank_quotient_add_finrank W
    have x8:ctx.quotDim q τ=mK k (V⧸W):=ctx.quotDim_def q τ
    have x5:r+mK k W≤mK k V:=by omega
    have x0:fC k^r*S.card≤fC V:=by
      calc fC k^r*S.card
          ≤ fC k^r*fC W:=BD _ (x4▸x2)
        _=fC k^(r+mK k W):=by
            rw[Az (K:=k) (V:=W),pow_add]
        _≤fC k^mK k V:=g4 Cg x5
        _=fC V:=(Az (K:=k) (V:=V)).symm
    have x1:(0:ℝ) < (fC k:ℝ)^r:=pow_pos (by exact_mod_cast Cg) r
    have x7:((fC k:ℝ)^r)*(S.card:ℝ)≤(fC V:ℝ):=by
      exact_mod_cast x0
    rw[zpow_neg,zpow_natCast,←div_eq_mul_inv,le_div_iff₀ x1]
    linarith
  · change (S.card:ℝ)≤_
    rw[Finset.not_nonempty_iff_eq_empty.mp hne,Cd,Nat.cast_zero]
    exact mul_nonneg (nP _) (zpow_nonneg (nP _) _)
private lemma z0b {k:Type u} [Field k] (ctx:SieveCtx k) {n d:ℕ}
    (J:Ideal (MP (Fin n) k)) :
    ctx.quotDim J d=mK k
      ((rD (Fin n) k d).map (qA k J).toLinearMap):=by
  let V:=rD (Fin n) k d
  let π:=(qA k J).toLinearMap
  let f:V→ₗ[k] V.map π :=
    { toFun:=fun x=>⟨π x.1,Submodule.mem_map_of_mem x.2⟩
      map_add':=fun x y=>eU (map_add π x.1 y.1)
      map_smul':=fun r x=>eU (map_smul π r x.1)}
  have x0:gS f:=fun ⟨_,g,hg,hgy⟩=>⟨⟨g,hg⟩,eU hgy⟩
  have hker:CJ f=(J.restrictScalars k).comap V.subtype:=by
    ext x
    change (⟨π x.1,_⟩:V.map π)=0↔x.1∈J
    rw[Subtype.ext_iff]
    exact a3
  rw[ctx.quotDim_def,←hker]
  exact(f.quotKerEquivOfSurjective x0).finrank_eq
private lemma z09 {k:Type u} [Field k] [Fintype k]
    (ctx:SieveCtx k) {p_ch:ℕ} [CharP k p_ch] (hp:p_ch.Prime)
    {n τ γ D eMin:ℕ} (hD:1≤D)
    [Fintype (rD (Fin n) k τ)]
    [Fintype (rD (Fin n) k γ)]
    (s':MP (Fin n) k) :
    ∀(c:ℕ)
      (Q:Finset (Ideal (MP (Fin n) k)))
      (_hQ : ∀q∈Q,q.IsPrime∧ctx.ExactDeg c q)
      {B:ℚ} (_hB0:0≤B) (_hBsum : ∑ q∈Q,ctx.hdegQ c q≤B)
      (a:Fin c→MP (Fin n) k)
      (_ha_deg : ∀l:Fin c,∀g:rD (Fin n) k τ,(a l+s'*g.1^p_ch).totalDegree≤D)
      (x0:(Fin c → rD (Fin n) k τ)→MP (Fin n) k),
      ((Finset.univ.filter (fun w:(Fin c → rD (Fin n) k τ) ×
            rD (Fin n) k γ =>
          ∃M:Ideal (MP (Fin n) k),(∃q∈Q,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧x0 w.1+w.2.1^p_ch∈M ∧ ∀l:Fin c,a l+s'*(w.1 l).1^p_ch∈M)).card:ℝ) ≤
        (fC ((Fin c → rD (Fin n) k τ) ×
            rD (Fin n) k γ):ℝ) *
          ((c:ℝ)*(nK c:ℝ)*(B:ℝ)*(D:ℝ)^c*(fC k:ℝ)^(- ((τ+1:ℕ):ℤ))+(B:ℝ)*(D:ℝ)^c*(fC k:ℝ)^(- ((min (γ+1) eMin:ℕ):ℤ)))
  | 0,Q,hQ,B,_hB0,hBsum,_a,_ha_deg,x0=>by
    classical
    let Vτ:=rD (Fin n) k τ
    let Vγ:=rD (Fin n) k γ
    let Qhi:=Q.filter (fun q=>eMin≤mK k (MP (Fin n) k⧸q))
    let g0:Fin 0→Vτ:=Fin.elim0
    have x2 : ∀g:Fin 0→Vτ,g=g0:=fun g=>funext fun i=>Fin.elim0 i
    let Bad:=Finset.univ.filter fun w:(Fin 0→Vτ) × Vγ =>
      ∃M:Ideal (MP (Fin n) k),(∃q∈Q,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧x0 w.1+w.2.1^p_ch∈M ∧ ∀l:Fin 0,_a l+s'*(w.1 l).1^p_ch∈M
    let x8:Ideal (MP (Fin n) k)→Finset Vγ:=fun q =>
      Finset.univ.filter (fun z:Vγ=>x0 g0+1*z.1^p_ch∈q)
    have hBad_le:Bad.card≤(Qhi.biUnion x8).card:=by
      refine sJ D2 (fun w hw=>?_)
        (fun w₁ _ w₂ _ h=>Prod.ext ((x2 w₁.1).trans (x2 w₂.1).symm) h)
      obtain⟨M,⟨q,hqQ,hqM⟩,hMm,_,hMe,hfM,_⟩:=(a2.mp hw).2
      have:q.IsPrime:=(hQ q hqQ).1
      have hqm:q.IsMaximal:=ctx.isMaximal_of_hasDeg_zero (ctx.exactDeg_hasDeg (hQ q hqQ).2)
      have heq:q=M:=hqm.eq_of_le hMm.ne_top hqM
      subst heq
      exact d0.mpr ⟨q,a2.mpr ⟨hqQ,hMe⟩,a2.mpr ⟨sV _, by rw[one_mul,←x2 w.1];exact hfM⟩⟩
    have xc:(Qhi.card:ℝ)≤(B:ℝ):=by
      have hq:(Qhi.card:ℚ)≤B:=by
        calc (Qhi.card:ℚ)≤(Q.card:ℚ):=by exact_mod_cast Finset.card_filter_le _ _
          _ = ∑ _q∈Q,(1:ℚ):=by simp
          _ ≤ ∑ q∈Q,ctx.hdegQ 0 q:=sN fun q hq =>
              ctx.one_le_hdegQ_zero (hQ q hq).1.ne_top (ctx.exactDeg_hasDeg (hQ q hq).2)
          _≤B:=hBsum
      exact_mod_cast hq
    have xu : ∀q∈Qhi,(x8 q).card≤(fC Vγ:ℝ)*(fC k:ℝ)^(- ((min (γ+1) eMin:ℕ):ℤ)):=by
      intro q hq
      obtain⟨hqQ,hqe⟩:=a2.mp hq
      have:q.IsPrime:=(hQ q hqQ).1
      have:q.IsMaximal:=ctx.isMaximal_of_hasDeg_zero (ctx.exactDeg_hasDeg (hQ q hqQ).2)
      have:mF k (MP (Fin n) k⧸q):=ctx.maxIdeal_finite q
      have xm:(1:MP (Fin n) k)∉q :=
        fun h1=>‹q.IsPrime›.ne_top (iE q h1 isUnit_one)
      have hr:min (γ+1) eMin≤ctx.quotDim q γ:=by
        rw[z0b ctx q]
        exact(min_le_min_left (γ+1) hqe).trans (ctx.finrank_img_ge q γ)
      exact yN ctx hp 1 (x0 g0) xm hr
    have xs:fC ((Fin 0→Vτ) × Vγ)=fC Vγ:=by simp
    simp only[Nat.cast_zero,zero_mul,zero_add,pow_zero,mul_one]
    rw[show fC ((Fin 0→Vτ) × Vγ)=fC Vγ from xs]
    calc (Bad.card:ℝ)
        ≤ ∑ q∈Qhi,((x8 q).card:ℝ):=by
          exact_mod_cast hBad_le.trans sK
      _ ≤ ∑ _q∈Qhi,(fC Vγ:ℝ)*(fC k:ℝ)^(- ((min (γ+1) eMin:ℕ):ℤ)):=sN xu
      _=(Qhi.card:ℝ)*((fC Vγ:ℝ)*(fC k:ℝ)^(- ((min (γ+1) eMin:ℕ):ℤ))):=by simp
      _≤(B:ℝ)*((fC Vγ:ℝ)*(fC k:ℝ)^(- ((min (γ+1) eMin:ℕ):ℤ))):=mul_le_mul_of_nonneg_right xc
            (mul_nonneg (nP _) (zpow_nonneg (nP _) _))
      _=_:=by ring
  | c+1,Q,hQ,B,hB0,hBsum,a,ha_deg,x0=>by
    classical
    let Vτ:=rD (Fin n) k τ
    let Vγ:=rD (Fin n) k γ
    let W':=(Fin c→Vτ) × Vγ
    let qk:ℝ:=(fC k:ℝ)
    let eτ:ℝ:=qk^(- ((τ+1:ℕ):ℤ))
    let eγ:ℝ:=qk^(- ((min (γ+1) eMin:ℕ):ℤ))
    let Q':=Q.filter (fun q=>s'∉q)
    have xa : ∑ q∈Q',ctx.hdegQ (c+1) q≤B:=(Finset.sum_le_sum_of_subset_of_nonneg (By _ Q) fun q hq _ =>
        ctx.hdegQ_nonneg (ctx.exactDeg_hasDeg (hQ q hq).2)).trans hBsum
    let BadHead:Finset Vτ:=Q'.biUnion fun q =>
      Finset.univ.filter (fun x:Vτ=>a 0+s'*x.1^p_ch∈q)
    have xe:(Q'.card:ℝ)≤(nK (c+1):ℝ)*(B:ℝ):=by
      have hq:(Q'.card:ℚ)≤(nK (c+1):ℚ)*B:=by
        calc (Q'.card:ℚ) = ∑ _q∈Q',(1:ℚ):=by simp
          _ ≤ ∑ q∈Q',(nK (c+1):ℚ)*ctx.hdegQ (c+1) q:=sN fun q hq=>by
                have hqQ:=(a2.mp hq).1
                exact ctx.exactDeg_hdegQ_ge (hQ q hqQ).1.ne_top (hQ q hqQ).2
          _=(nK (c+1):ℚ) * ∑ q∈Q',ctx.hdegQ (c+1) q:=(f9 ..).symm
          _≤(nK (c+1):ℚ)*B:=mul_le_mul_of_nonneg_left xa (nP _)
      exact_mod_cast hq
    have xp:0≤eτ:=zpow_nonneg (nP _) _
    have xq:0≤eγ:=zpow_nonneg (nP _) _
    have xh:(BadHead.card:ℝ)≤(fC Vτ:ℝ)*((nK (c+1):ℝ)*(B:ℝ)*eτ):=by
      calc (BadHead.card:ℝ)
          ≤ ∑ q∈Q',((Finset.univ.filter (fun x:Vτ=>a 0+s'*x.1^p_ch∈q)).card:ℝ):=by
            exact_mod_cast sK
        _ ≤ ∑ _q∈Q',(fC Vτ:ℝ)*eτ:=sN fun q hq=>by
            obtain⟨hqQ,hsq⟩:=a2.mp hq
            have:q.IsPrime:=(hQ q hqQ).1
            exact yN ctx hp s' (a 0) hsq
              (ctx.quotDim_ge_of_not_zero (ctx.exactDeg_not_zero (hQ q hqQ).2) τ)
        _=(Q'.card:ℝ)*((fC Vτ:ℝ)*eτ):=by simp
        _≤((nK (c+1):ℝ)*(B:ℝ))*((fC Vτ:ℝ)*eτ):=mul_le_mul_of_nonneg_right xe (by positivity)
        _=_:=by ring
    let x3:((Fin (c+1)→Vτ) × Vγ)→Prop:=fun w =>
      ∃M:Ideal (MP (Fin n) k),(∃q∈Q,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧x0 w.1+w.2.1^p_ch∈M ∧ ∀l:Fin (c+1),a l+s'*(w.1 l).1^p_ch∈M
    let x1:Vτ→Finset W':=fun x =>
      Finset.univ.filter fun w':W'=>x3 (Fin.cons x w'.1,w'.2)
    have x7 : ∀x∈sU \ BadHead,((x1 x).card:ℝ)≤(fC W':ℝ)*((c:ℝ)*(nK c:ℝ)*(B:ℝ)*(D:ℝ)^(c+1)*eτ+(B:ℝ)*(D:ℝ)^(c+1)*eγ):=by
      intro x hx
      have xi:x∉BadHead:=(Cs.mp hx).2
      let u:MP (Fin n) k:=a 0+s'*x.1^p_ch
      have xg:u.totalDegree≤D:=ha_deg 0 x
      have x9 : ∀q∈Q',u∉q:=fun q hq huq =>
        xi (d0.mpr ⟨q,hq,a2.mpr ⟨sV x,huq⟩⟩)
      let Fq:Ideal (MP (Fin n) k)→Finset (Ideal (MP (Fin n) k)):=fun q =>
        (A5 _ (q⊔iS {u})).toFinset
      let Qnext:Finset (Ideal (MP (Fin n) k)):=Q'.biUnion Fq
      have x4 : ∀q₁∈Qnext,q₁.IsPrime∧ctx.ExactDeg c q₁:=fun q₁ hq₁=>by
        obtain⟨q,hq,hq₁F⟩:=d0.mp hq₁
        have hqQ:=(a2.mp hq).1
        have:q.IsPrime:=(hQ q hqQ).1
        have hmin:=(b3 _).mp hq₁F
        exact ctx.exactDeg_slice_min (hQ q hqQ).2 (x9 q hq) hmin
      have xr : ∀(S:Finset (Ideal (MP (Fin n) k))),(∀q∈S,∀r∈Fq q,0≤ctx.hdegQ c r) → ∑ q₁∈S.biUnion Fq,ctx.hdegQ c q₁ ≤ ∑ q∈S,∑ q₁∈Fq q,ctx.hdegQ c q₁:=by
        intro S;induction S using BE with
        | empty=>simp
        | insert q₀ S hq₀ ih =>
          intro hnn
          rw[Finset.biUnion_insert,Ce hq₀]
          have hun : ∑ r∈Fq q₀ ∪ S.biUnion Fq,ctx.hdegQ c r ≤ ∑ r∈Fq q₀,ctx.hdegQ c r + ∑ r∈S.biUnion Fq,ctx.hdegQ c r:=by
            have:=Finset.sum_union_inter (s₁:=Fq q₀) (s₂:=S.biUnion Fq) (f:=ctx.hdegQ c)
            have xw:0 ≤ ∑ r∈Fq q₀ ∩ S.biUnion Fq,ctx.hdegQ c r:=sG fun r hr =>
                hnn q₀ (f5 q₀ S) r (Finset.mem_inter.mp hr).1
            linarith
          linarith [ih fun q hq=>hnn q (f6 hq)]
      have xd : ∑ q₁∈Qnext,ctx.hdegQ c q₁≤(D:ℚ)*B:=by
        calc ∑ q₁∈Qnext,ctx.hdegQ c q₁
            ≤ ∑ q∈Q',∑ q₁∈Fq q,ctx.hdegQ c q₁:=xr Q' fun q hq r hr=>ctx.hdegQ_nonneg (ctx.exactDeg_hasDeg
                (x4 r (d0.mpr ⟨q,hq,hr⟩)).2)
          _ ≤ ∑ q∈Q',(D:ℚ)*ctx.hdegQ (c+1) q:=sN fun q hq=>by
              have hqQ:=(a2.mp hq).1
              have:q.IsPrime:=(hQ q hqQ).1
              obtain⟨hJc,hJdeg⟩:=ctx.hasDeg_slice (ctx.exactDeg_hasDeg (hQ q hqQ).2)
                xg (x9 q hq)
              refine(ctx.hdegQ_sum_incomparable hJc (Fq q)
                (fun r hr=>((b3 _).mp hr).1.1)
                (fun r hr=>((b3 _).mp hr).1.2)
                (fun r₁ hr₁ r₂ hr₂ hne hle=>hne<|le_antisymm
                  (((b3 _).mp hr₁).2 ((b3 _).mp hr₂).1 hle)
                  hle)).2.trans hJdeg
          _=(D:ℚ) * ∑ q∈Q',ctx.hdegQ (c+1) q:=(f9 ..).symm
          _≤(D:ℚ)*B:=mul_le_mul_of_nonneg_left xa (nP D)
      have xt:x1 x⊆Finset.univ.filter (fun w':W' =>
          ∃M:Ideal (MP (Fin n) k),(∃q₁∈Qnext,q₁≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧x0 (Fin.cons x w'.1)+w'.2.1^p_ch∈M ∧ ∀l:Fin c,a l.succ+s'*(w'.1 l).1^p_ch∈M):=by
        intro w' hw'
        obtain⟨M,⟨q,hqQ,hqM⟩,hMm,hsM,hMe,hfM,hall⟩:=(a2.mp hw').2
        have hq':q∈Q':=a2.mpr ⟨hqQ,fun hsq=>hsM (hqM hsq)⟩
        have huM:u∈M:=by simpa[u] using hall 0
        obtain⟨q₁,hq₁m,hq₁M⟩:=iV (J:=M)
          (sup_le hqM (d7.mpr fun _ h=>by rcases Bp.mp h with rfl;exact huM))
        refine a2.mpr ⟨sV _,M,⟨q₁,d0.mpr ⟨q,hq',(b3 _).mpr hq₁m⟩,hq₁M⟩,hMm,hsM,hMe,hfM,fun l=>by simpa using hall l.succ⟩
      have hih:=z09 ctx hp (τ:=τ) (γ:=γ) (eMin:=eMin) hD s' c Qnext x4
        (mul_nonneg (nP D) hB0) xd
        (fun l=>a l.succ) (fun l g=>ha_deg l.succ g) (fun g'=>x0 (Fin.cons x g'))
      calc ((x1 x).card:ℝ)
          ≤ _:=CY.mpr (sL xt)
        _≤_:=hih
        _=_:=by rw[Rat.cast_mul,Rat.cast_natCast,pow_succ];dsimp[eτ,eγ,qk];ring
    let eSplit:((Fin (c+1)→Vτ) × Vγ) ≃ (Vτ × W') :=
      { toFun:=fun w=>(w.1 0,(Fin.tail w.1,w.2))
        invFun:=fun p=>(Fin.cons p.1 p.2.1,p.2.2)
        left_inv:=fun w=>Prod.ext (Fin.cons_self_tail w.1) rfl
        right_inv:=fun ⟨x,g',z⟩=>by simp[Fin.cons_zero,Fin.tail_cons]}
    have xf:(Finset.univ.filter x3).card = ∑ x:Vτ,(x1 x).card:=by
      have h1:(Finset.univ.filter x3).card=(Finset.univ.filter fun p:Vτ × W'=>x3 (eSplit.symm p)).card:=by
        refine Cv (fun w _=>eSplit w)
          (fun w hw=>a2.mpr ⟨sV _, by
            simpa using (a2.mp hw).2⟩)
          (fun _ _ _ _ h=>eSplit.injective h)
          (fun p hp=>⟨eSplit.symm p,a2.mpr ⟨sV _,(a2.mp hp).2⟩,eSplit.apply_symm_apply p⟩)
      rw[h1]
      have h2:(Finset.univ.filter fun p:Vτ × W'=>x3 (eSplit.symm p))=Finset.univ.biUnion (fun x:Vτ=>(x1 x).map
            ⟨fun w'=>(x,w'),fun _ _ h=>congrArg D2 h⟩):=by
        ext ⟨x,w'⟩
        simp only[x1,eSplit,Equiv.coe_fn_symm_mk,a2,sV,true_and,d0,CF]
        exact⟨fun h=>⟨x,w',h,rfl⟩,fun ⟨_,_,h,heq⟩=>by cases heq;exact h⟩
      rw[h2,Finset.card_biUnion (fun x₁ _ x₂ _ hne=>d9.mpr fun p h1 h2=>by
        obtain⟨_,_,rfl⟩:=CF.mp h1
        obtain⟨_,_,heq⟩:=CF.mp h2
        exact hne (congrArg Prod.fst heq).symm)]
      exact sC rfl fun x _=>Finset.card_map _
    have x6:(fC ((Fin (c+1)→Vτ) × Vγ):ℝ)=(fC Vτ:ℝ)*(fC W':ℝ):=by
      exact_mod_cast (BX eSplit).trans (C1 Vτ W')
    have x5:(∑ x:Vτ,((x1 x).card:ℝ))=(∑ x∈BadHead,((x1 x).card:ℝ))+(∑ x∈sU \ BadHead,((x1 x).card:ℝ)):=by
      rw[←Finset.sum_union Finset.disjoint_sdiff,Finset.union_sdiff_of_subset (g7 BadHead)]
    have xn : ∑ x∈BadHead,((x1 x).card:ℝ)≤(fC Vτ:ℝ)*(fC W':ℝ)*((nK (c+1):ℝ)*(B:ℝ)*(D:ℝ)^(c+1)*eτ):=by
      have xo:(1:ℝ)≤(D:ℝ)^(c+1):=one_le_pow₀ (by exact_mod_cast hD)
      have xl:(0:ℝ)≤(B:ℝ):=by exact_mod_cast hB0
      calc ∑ x∈BadHead,((x1 x).card:ℝ)
          ≤ ∑ _x∈BadHead,(fC W':ℝ):=sN fun x _=>by exact_mod_cast BO (x1 x)
        _=(BadHead.card:ℝ)*(fC W':ℝ):=by simp
        _≤((fC Vτ:ℝ)*((nK (c+1):ℝ)*(B:ℝ)*eτ))*(fC W':ℝ):=mul_le_mul_of_nonneg_right xh (nP _)
        _=((fC Vτ:ℝ)*(fC W':ℝ)*((nK (c+1):ℝ)*(B:ℝ)*eτ))*1:=by ring
        _≤((fC Vτ:ℝ)*(fC W':ℝ)*((nK (c+1):ℝ)*(B:ℝ)*eτ))*(D:ℝ)^(c+1):=mul_le_mul_of_nonneg_left xo (by positivity)
        _=_:=by ring
    have xk : ∑ x∈sU \ BadHead,((x1 x).card:ℝ)≤(fC Vτ:ℝ)*(fC W':ℝ)*((c:ℝ)*(nK c:ℝ)*(B:ℝ)*(D:ℝ)^(c+1)*eτ+(B:ℝ)*(D:ℝ)^(c+1)*eγ):=by
      have xl:(0:ℝ)≤(B:ℝ):=by exact_mod_cast hB0
      calc ∑ x∈sU \ BadHead,((x1 x).card:ℝ)
          ≤ ∑ _x∈sU \ BadHead,(fC W':ℝ)*((c:ℝ)*(nK c:ℝ)*(B:ℝ)*(D:ℝ)^(c+1)*eτ+(B:ℝ)*(D:ℝ)^(c+1)*eγ):=sN x7
        _=((sU \ BadHead).card:ℝ)*((fC W':ℝ)*((c:ℝ)*(nK c:ℝ)*(B:ℝ)*(D:ℝ)^(c+1)*eτ+(B:ℝ)*(D:ℝ)^(c+1)*eγ)):=by simp
        _≤(fC Vτ:ℝ)*((fC W':ℝ)*((c:ℝ)*(nK c:ℝ)*(B:ℝ)*(D:ℝ)^(c+1)*eτ+(B:ℝ)*(D:ℝ)^(c+1)*eγ)):=mul_le_mul_of_nonneg_right
              (by exact_mod_cast BO (sU \ BadHead)) (by positivity)
        _=_:=by ring
    have xb:(nK c:ℝ)≤(nK (c+1):ℝ):=by
      exact_mod_cast Nat.factorial_le (CW c)
    have xl:(0:ℝ)≤(B:ℝ):=by exact_mod_cast hB0
    have xv:(nK (c+1):ℝ)+(c:ℝ)*(nK c:ℝ)≤((c+1:ℕ):ℝ)*(nK (c+1):ℝ):=by
      have:(c:ℝ)*(nK c:ℝ)≤(c:ℝ)*(nK (c+1):ℝ):=mul_le_mul_of_nonneg_left xb (nP c)
      push_cast;linarith
    have hadd:=add_le_add xn xk
    rw[←x5] at hadd
    have xj:((Finset.univ.filter x3).card:ℝ) = ∑ x:Vτ,((x1 x).card:ℝ):=by
      rw[xf,Nat.cast_sum]
    change ((Finset.univ.filter x3).card:ℝ)≤_
    rw[xj,x6]
    refine hadd.trans ?_
    have hmul:(0:ℝ)≤(fC Vτ:ℝ)*(fC W':ℝ)*((B:ℝ)*(D:ℝ)^(c+1)*eτ):=by positivity
    nlinarith
private theorem z0p {k:Type u} [Field k] [Fintype k]
  (ctx:SieveCtx k) {p_ch:ℕ} [CharP k p_ch] (hp:p_ch.Prime)
  {n m' d D eMin:ℕ} (hd:1≤d) (hD:1≤D)
  [Fintype (rD (Fin n) k d)]
  (coord:Fin m' ↪ Fin n)
  (Q₀:Finset (Ideal (MP (Fin n) k)))
  (hQ₀ : ∀q∈Q₀,q.IsPrime∧ctx.ExactDeg m' q)
  {B₀:ℚ} (hB₀:0≤B₀) (x2 : ∑ q∈Q₀,ctx.hdegQ m' q≤B₀)
  (s':MP (Fin n) k)
  (L:Fin m'→MP (Fin n) k→ₗ[k] MP (Fin n) k)
  (x7 : ∀(l:Fin m') (h₀:rD (Fin n) k d)
   (g:rD (Fin n) k ((d - 1) / p_ch)),
   (L l h₀.1+s'*g.1^p_ch).totalDegree≤D)
  (x4 : ∀(l:Fin m') (h₀:MP (Fin n) k)
   (g:Fin m'→MP (Fin n) k) (g₀:MP (Fin n) k)
   (M:Ideal (MP (Fin n) k)),(∃q∈Q₀,q≤M) →
   L l (h₀+(∑ r:Fin m',g r^p_ch*X (coord r))+g₀^p_ch) - (L l h₀+s'*g l^p_ch)∈M) :
  ((Finset.univ.filter (fun f:rD (Fin n) k d =>
    ∃M:Ideal (MP (Fin n) k),(∃q∈Q₀,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧f.1∈M ∧ ∀l:Fin m',L l f.1∈M)).card:ℝ) /
   (fC (rD (Fin n) k d):ℝ) ≤
   (m':ℝ)*(nK m':ℝ)*(B₀:ℝ)*(D:ℝ)^m'*(fC k:ℝ)^(- ((((d - 1) / p_ch+1:ℕ)):ℤ)) +
   (B₀:ℝ)*(D:ℝ)^m'*(fC k:ℝ)^(- ((min (d / p_ch+1) eMin:ℕ):ℤ)):=by
 classical
 let τ:=(d - 1) / p_ch
 let γ:=d / p_ch
 have:Finite (rD (Fin n) k τ):=(zm n τ).2
 have:Finite (rD (Fin n) k γ):=(zm n γ).2
 let _:Fintype (rD (Fin n) k τ):=fO _
 let _:Fintype (rD (Fin n) k γ):=fO _
 let Vd:=rD (Fin n) k d
 let Vτ:=rD (Fin n) k τ
 let Vγ:=rD (Fin n) k γ
 let W:=(Fin m'→Vτ) × Vγ
 let x0:W→Vd:=fun w =>
  ⟨(∑ r:Fin m',(w.1 r).1^p_ch*X (coord r))+w.2.1^p_ch,(@rM (Fin n) k _ _ _).mpr<|(totalDegree_add _ _).trans<|max_le
    ((totalDegree_finsetSum _ _).trans<|Finset.sup_le fun r _=>by
     refine(totalDegree_mul _ _).trans ?_
     have h1:((w.1 r).1^p_ch).totalDegree≤p_ch*τ:=(totalDegree_pow _ _).trans (BD p_ch
       ((@rM (Fin n) k _ _ _).mp (w.1 r).2))
     have h2:(X (coord r):MP (Fin n) k).totalDegree≤1:=by
      rw[totalDegree_X]
     have h3:p_ch*τ≤d - 1:=CD (d - 1) p_ch
     omega)
    ((totalDegree_pow _ _).trans<|(BD p_ch ((@rM (Fin n) k _ _ _).mp w.2.2)).trans
      (CD d p_ch))⟩
 let x5:Vd→Prop:=fun f =>
  ∃M:Ideal (MP (Fin n) k),(∃q∈Q₀,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧f.1∈M ∧ ∀l:Fin m',L l f.1∈M
 let BadF:Finset Vd:=Finset.univ.filter x5
 let RHS:ℝ:=(m':ℝ)*(nK m':ℝ)*(B₀:ℝ)*(D:ℝ)^m'*(fC k:ℝ)^(- ((τ+1:ℕ):ℤ))+(B₀:ℝ)*(D:ℝ)^m'*(fC k:ℝ)^(- ((min (γ+1) eMin:ℕ):ℤ))
 have x3:BadF.card*fC W = ∑ h₀:Vd,(Finset.univ.filter fun w:W=>h₀+x0 w∈BadF).card:=by
  have h1 : ∑ h₀:Vd,(Finset.univ.filter fun w:W=>h₀+x0 w∈BadF).card = ∑ w:W,(Finset.univ.filter fun h₀:Vd=>h₀+x0 w∈BadF).card:=by
   simp only[Finset.card_filter];exact Cw
  have h2 : ∀w:W,(Finset.univ.filter fun h₀:Vd=>h₀+x0 w∈BadF).card=BadF.card :=
   fun w=>Cv (fun h₀ _=>h₀+x0 w)
    (fun h₀ hh=>(a2.mp hh).2)
    (fun _ _ _ _ h=>add_right_cancel h)
    (fun f hf=>⟨f - x0 w,a2.mpr ⟨sV _, by simpa using hf⟩,sub_add_cancel f _⟩)
  rw[h1,sC rfl fun w _=>h2 w,Ck,e7,smul_eq_mul,mul_comm]
 have x1 : ∀h₀:Vd,((Finset.univ.filter fun w:W=>h₀+x0 w∈BadF).card:ℝ)≤(fC W:ℝ)*RHS:=fun h₀=>by
  have x8:(Finset.univ.filter fun w:W=>h₀+x0 w∈BadF) ⊆
    Finset.univ.filter (fun w:W =>
     ∃M:Ideal (MP (Fin n) k),(∃q∈Q₀,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧(h₀.1 + ∑ r:Fin m',(w.1 r).1^p_ch*X (coord r))+w.2.1^p_ch∈M ∧ ∀l:Fin m',L l h₀.1+s'*(w.1 l).1^p_ch∈M):=by
   intro w hw
   obtain⟨M,hqM,hMm,hsM,hMe,hfM,hLM⟩:=(a2.mp (a2.mp hw).2).2
   have hfeq:(h₀+x0 w).1=h₀.1+(∑ r:Fin m',(w.1 r).1^p_ch*X (coord r))+w.2.1^p_ch:=by
    simp[x0,add_assoc]
   refine a2.mpr ⟨sV _,M,hqM,hMm,hsM,hMe,hfeq▸hfM,fun l=>?_⟩
   have x9:=x4 l h₀.1 (fun r=>(w.1 r).1) w.2.1 M hqM
   have hL1:L l (h₀.1+(∑ r,(w.1 r).1^p_ch*X (coord r))+w.2.1^p_ch)∈M:=hfeq▸hLM l
   have:=M.sub_mem hL1 x9
   simpa using this
  exact(CY.mpr (sL x8)).trans
   (z09 ctx hp (τ:=τ) (γ:=γ) (eMin:=eMin) hD s' m' Q₀ hQ₀ hB₀ x2
    (fun l=>L l h₀.1) (fun l g=>x7 l h₀ g)
    (fun g=>h₀.1 + ∑ r:Fin m',(g r).1^p_ch*X (coord r)))
 have hVd_pos:(0:ℝ) < (fC Vd:ℝ):=by
  have:Nonempty Vd:=⟨0⟩;exact_mod_cast Cg
 have x6:(0:ℝ) < (fC W:ℝ):=by
  have:Nonempty Vτ:=⟨0⟩;have:Nonempty Vγ:=⟨0⟩;exact_mod_cast Cg
 rw[div_le_iff₀ hVd_pos]
 refine le_of_mul_le_mul_right ?_ x6
 have hsum:(BadF.card:ℝ)*(fC W:ℝ)≤(fC Vd:ℝ)*((fC W:ℝ)*RHS):=by
  have hdc:(BadF.card:ℝ)*(fC W:ℝ) = ∑ h₀:Vd,((Finset.univ.filter fun w:W=>h₀+x0 w∈BadF).card:ℝ):=by
   exact_mod_cast x3
  rw[hdc]
  refine(sN fun h₀ _=>x1 h₀).trans (by simp)
 change (BadF.card:ℝ)*(fC W:ℝ)≤(RHS*(fC Vd:ℝ))*(fC W:ℝ)
 linarith
private lemma yE {qk:ℕ} (hqk:2≤qk)
    (C:ℝ) (hC:0≤C) (m K:ℕ) (hK:1≤K) {ε:ℝ} (hε:0 < ε) :
    ∃d₀:ℕ,∀d≥d₀,C*((3*d+K:ℕ):ℝ)^m*(qk:ℝ)^(- ((d / K:ℕ):ℤ)) < ε:=by
  have x2 : ∀s:ℕ,s+1≤2^s:=fun s=>by
    induction s with
    | zero=>simp
    | succ s ih=>rw[pow_succ];omega
  let A:ℝ:=C*((4*K*(m+2):ℕ):ℝ)^m
  obtain⟨N₀,hN₀⟩:=exists_nat_gt (A / ε)
  let s₀:ℕ:=max (max 2 m) N₀
  refine⟨K*((m+1)*(s₀+1)),fun d hd=>?_⟩
  let t:ℕ:=d / K
  have x9:(m+1)*(s₀+1)≤t:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa[mul_comm])
  let s:ℕ:=t / (m+1)
  have x8:s₀+1≤s:=(Nat.le_div_iff_mul_le (by omega)).mpr (by rwa[mul_comm])
  have x7:1≤s:=by omega
  have x3:3*d+K≤4*K*(m+2)*s:=by
    have h1:d≤K*t+K:=by
      have hdm:K*t+d % K=d:=Nat.div_add_mod d K
      have hlt:d % K < K:=Nat.mod_lt d hK
      omega
    have h2:t≤(m+1)*s+m:=by
      have htm:(m+1)*s+t % (m+1)=t:=Nat.div_add_mod t (m+1)
      have hlt:t % (m+1) < m+1:=Nat.mod_lt t (CQ m)
      omega
    have hms:m≤s:=by
      have:m≤s₀:=(le_max_right 2 m).trans (le_max_left _ _);omega
    have h3:t≤(m+2)*s:=by
      have:(m+2)*s=(m+1)*s+s:=by ring
      omega
    have h4:3*d+K≤3*K*t+4*K:=by nlinarith
    have h5:4*K≤K*((m+2)*s):=by
      have x5:4≤(m+2)*s:=by
        have:2≤s₀:=(le_max_left 2 m).trans (le_max_left _ _)
        have:3≤s:=by omega
        nlinarith
      rw[mul_comm 4 K];exact BD K x5
    have h6:3*K*t≤3*K*((m+2)*s):=BD (3*K) h3
    linarith
  have x1:((s+1:ℕ):ℝ)^(m+1)≤(qk:ℝ)^t:=by
    have h1:(s+1)^(m+1)≤(2^s)^(m+1):=BI (x2 s) (m+1)
    have h2:(2^s)^(m+1)≤2^t:=by
      rw[←pow_mul];exact g4 (by omega)
        (by rw[mul_comm];exact CD t (m+1))
    have h3:2^t≤qk^t:=BI hqk t
    exact_mod_cast h1.trans (h2.trans h3)
  have hqkt_pos:(0:ℝ) < (qk:ℝ)^t:=by positivity
  have x0:(0:ℝ) < ((s+1:ℕ):ℝ):=by positivity
  calc C*((3*d+K:ℕ):ℝ)^m*(qk:ℝ)^(- (t:ℤ))
      ≤ C*((4*K*(m+2)*s:ℕ):ℝ)^m / (qk:ℝ)^t:=by
        rw[zpow_neg,zpow_natCast,←div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nP _)
            (by exact_mod_cast x3) m) hC) hqkt_pos.le
    _=A*((s:ℝ)^m) / (qk:ℝ)^t:=by
        dsimp[A];push_cast;rw[mul_pow];ring
    _≤A*(((s+1:ℕ):ℝ)^m) / (((s+1:ℕ):ℝ)^(m+1)):=by
        have x4:A*(s:ℝ)^m≤A*((s+1:ℕ):ℝ)^m:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nP _)
            (by exact_mod_cast CW s) m) (by positivity)
        exact(div_le_div_of_nonneg_right x4 hqkt_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) x1)
    _=A / ((s+1:ℕ):ℝ):=by
        rw[pow_succ,←div_div,mul_div_cancel_right₀ _ (by positivity)]
    _ < ε:=by
        rw[div_lt_iff₀ x0]
        have x6:A / ε < ((s+1:ℕ):ℝ):=hN₀.trans (by
            have:N₀≤s₀:=le_max_right _ _
            exact_mod_cast (show N₀ < s+1 by omega))
        have:=mul_lt_mul_of_pos_right x6 hε
        rw[div_mul_cancel₀ A hε.ne',mul_comm] at this
        exact this
end N4
private noncomputable def z1I (k:Type u) [Field k]:N4.SieveCtx k where
 quotDim:=N1.quotDim
 quotDim_def _ _:=rfl
 HasDeg:=N1.HasDeg
 ExactDeg c I:=N3.ExactDeg (yQ k) c I
 exactDeg_hasDeg:=fun h j hj=>h.1 j hj
 exactDeg_not_zero:=fun h h0=>h.2 0 (CQ _) fun j hj=>h0 j hj
 hdegQ:=N1.hdegQ
 hdegQ_nonneg:=fun h=>N1.hdegQ_nonneg h
 exactDeg_hdegQ_ge:=fun {n c I} hI hd=>by
  have h1:(1:ℚ)≤(nK c:ℚ)*(N1.idealHilbertPoly I).coeff c:=N3.exactDeg_hdegQ_ge (yQ k) hI hd
  have h2:(1:ℚ)≤(nK c:ℚ):=by
   exact_mod_cast C6 (Nat.factorial_pos c)
  dsimp only[N1.hdegQ];nlinarith
 one_le_hdegQ_zero:=fun hI h=>N1.one_le_hdegQ_zero hI h
 isMaximal_of_hasDeg_zero:=fun {_ _} _ h=>N1.isMaximal_of_hasDeg_zero h
 quotDim_ge_of_not_zero:=fun {_ _} _ h=>N1.zu h
 hasDeg_slice:=fun {_ _ _ _} _ h {_} hD hp=>N1.hasDeg_slice h hD hp
 hdegQ_sum_incomparable:=fun h F h1 h2 h3=>N1.hdegQ_sum_incomparable h F h1 h2 h3
 exactDeg_slice_min:=fun {_ _ _} _ hp {_} hu {_} hq =>
  N3.zB (yQ k) hp hu hq
 finrank_img_ge:=fun J _ d=>N1.zy J d
 maxIdeal_finite:=fun M _=>N3.zt M
namespace N5
open scoped BigOperators Classical
open MvPolynomial IsLocalRing
private noncomputable local instance z1D {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime] [Nontrivial (lP q)] :
  StrongRankCondition (lP q) :=
 commRing_strongRankCondition _
private noncomputable local instance z1E {k:Type u} [Field k]
  {B:Type u} [CommRing B] [Algebra k B] (q:Ideal B) [q.IsPrime] :
  Module (lP q) Ω[lP q⁄k] :=
 inferInstance
private structure ChartData {k:Type u} [Field k] {n:ℕ}
    (I:Ideal (MP (Fin n) k)) where
  s:MP (Fin n) k
  m:ℕ
  coord:Fin m ↪ Fin n
  chartNum:Fin m→MP (Fin n) k→ₗ[k] MP (Fin n) k
  degBound:ℕ
  hdeg : ∀l f,(chartNum l f).totalDegree≤f.totalDegree+degBound
  hfrob : ∀{p:ℕ} [CharP k p] (l:Fin m) (h₀:MP (Fin n) k)
    (g:Fin m→MP (Fin n) k) (g₀:MP (Fin n) k),
    chartNum l (h₀+(∑ r:Fin m,g r^p*X (coord r))+g₀^p) - (chartNum l h₀+s*g l^p)∈I
private noncomputable def pairCot (P:Type u) [CommRing P] [IsLocalRing P]
  {x y:P} (hx:x∈mI P) (hy:y∈mI P) :
  Fin 2→cS P :=
 ![(mI P).toCotangent ⟨x,hx⟩,(mI P).toCotangent ⟨y,hy⟩]
private structure AllCtx (k:Type u) [Field k] [Fintype k] where
  IsGoodLocalPair : ∀(P:Type u) [CommRing P] [IsLocalRing P],(P⧸mI P^2)→(P⧸mI P^2)→Prop
  isGoodLocalPair_def : ∀(P:Type u) [CommRing P] [IsLocalRing P]
    (a b:P⧸mI P^2),
    IsGoodLocalPair P a b↔a≠0∧b≠0 ∧ ∀(x y:P),qM (mI P^2) x=a→qM (mI P^2) y=b → ∀(hx:x∈mI P) (hy:y∈mI P),LinearIndependent (rF P)
            ![(mI P).toCotangent ⟨x,hx⟩,(mI P).toCotangent ⟨y,hy⟩]
  quotDim : ∀{n:ℕ},Ideal (MP (Fin n) k)→ℕ→ℕ
  quotDim_def : ∀{n:ℕ} (I:Ideal (MP (Fin n) k)) (M:ℕ),quotDim I M=mK k
      (↥(rD (Fin n) k M)⧸(I.restrictScalars k).comap (rD (Fin n) k M).subtype)
  HasDeg : ∀{n:ℕ},ℕ→Ideal (MP (Fin n) k)→Prop
  ExactDeg : ∀{n:ℕ},ℕ→Ideal (MP (Fin n) k)→Prop
  exactDeg_hasDeg : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},ExactDeg c I→HasDeg c I
  exactDeg_not_zero : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},ExactDeg (c+1) I → ¬HasDeg 0 I
  exactDeg_unique : ∀{n c₁ c₂:ℕ} {I:Ideal (MP (Fin n) k)},ExactDeg c₁ I→ExactDeg c₂ I→c₁=c₂
  exactDeg_bot : ∀(n:ℕ),ExactDeg n (⊥ : Ideal (MP (Fin n) k))
  hdegQ : ∀{n:ℕ},ℕ→Ideal (MP (Fin n) k)→ℚ
  hdegQ_nonneg : ∀{n c:ℕ} {I:Ideal (MP (Fin n) k)},HasDeg c I→0≤hdegQ c I
  isMaximal_of_hasDeg_zero : ∀{n:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],HasDeg 0 p→p.IsMaximal
  quotDim_ge_of_not_zero : ∀{n:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],¬HasDeg 0 p → ∀ τ:ℕ,τ+1≤quotDim p τ
  hasDeg_slice : ∀{n c D:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],HasDeg (c+1) p → ∀{P:MP (Fin n) k},P.totalDegree≤D→P∉p→HasDeg c (p⊔iS {P})∧hdegQ c (p⊔iS {P})≤(D:ℚ)*hdegQ (c+1) p
  hdegQ_sum_incomparable : ∀{n c:ℕ} {J:Ideal (MP (Fin n) k)},HasDeg c J → ∀(F:Finset (Ideal (MP (Fin n) k))),(∀q∈F,q.IsPrime)→(∀q∈F,J≤q)→(∀q₁∈F,∀q₂∈F,q₁≠q₂ → ¬q₂≤q₁)→(∀q∈F,HasDeg c q) ∧ ∑ q∈F,hdegQ c q≤hdegQ c J
  exactDeg_slice_min : ∀{n c:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],ExactDeg (c+1) p → ∀{u:MP (Fin n) k},u∉p → ∀{q:Ideal (MP (Fin n) k)},q∈(p⊔iS {u}).minimalPrimes→q.IsPrime∧ExactDeg c q
  restrict_mk_surj : ∀{n:ℕ} (J:Ideal (MP (Fin n) k))
    [mF k (MP (Fin n) k⧸J)] {d:ℕ},
    mK k (MP (Fin n) k⧸J)≤d+1 →
    ∀q:MP (Fin n) k⧸J,∃f∈rD (Fin n) k d,qM J f=q
  restrict_finite : ∀(n d:ℕ),mF k (rD (Fin n) k d)∧Finite (rD (Fin n) k d)
  maxIdeal_finite : ∀{n:ℕ} (M:Ideal (MP (Fin n) k)) [M.IsMaximal],mF k (MP (Fin n) k⧸M)
  card_maxIdeals : ∀{n c:ℕ} {p:Ideal (MP (Fin n) k)} [p.IsPrime],HasDeg c p → ∃C:ℕ,1≤C ∧ ∀e:ℕ,1≤e→Set.Finite {M:Ideal (MP (Fin n) k) |
        p≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e} ∧
      nC {M:Ideal (MP (Fin n) k) |
        p≤M∧M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e} ≤
        C*fC k^(c*e)
  formallySmooth_single : ∀[PerfectField k] (P:Type u) [CommRing P] [IsLocalRing P]
    [IsNoetherianRing P] [Algebra k P] [aF k P]
    [mE P Ω[P⁄k]] [mF P Ω[P⁄k]] [mF k (rF P)]
    (a:P),a∉mI P^2→aF k (P⧸iS {a})
  formallySmooth_pair : ∀[PerfectField k] (P:Type u) [CommRing P] [IsLocalRing P]
    [IsNoetherianRing P] [Algebra k P] [aF k P]
    [mE P Ω[P⁄k]] [mF P Ω[P⁄k]] [mF k (rF P)]
    (a b:P),
    (∀(ha:a∈mI P) (hb:b∈mI P),LinearIndependent (rF P)
        ![(mI P).toCotangent ⟨a,ha⟩,(mI P).toCotangent ⟨b,hb⟩]) →
    aF k (P⧸iS {a,b})
  smooth_of_forall_max : ∀{n:ℕ} (J:Ideal (MP (Fin n) k)),(∀(m:Ideal (MP (Fin n) k⧸J)) [m.IsMaximal],aF k (lP m))→aS k (MP (Fin n) k⧸J)
  card_good_bounds : ∀(P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
    [mF k (rF P)] [mF (rF P) (cS P)],
    let e:=mK k (rF P)
    let m:=mK (rF P) (cS P)
    let Q:=fC k^e
    Finite (P⧸mI P^2)∧mK k (P⧸mI P^2)=(m+1)*e∧nC (P⧸mI P^2)=Q^(m+1)∧0 < nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // IsGoodLocalPair P ab.1 ab.2}∧(nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // ¬IsGoodLocalPair P ab.1 ab.2}:ℝ) / ((nC (P⧸mI P^2):ℝ)^2)≤3 / ((Q:ℝ)^(m+1))
  card_offX_bounds : ∀(P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
    [mF k (rF P)] [mF (rF P) (cS P)],
    let e:=mK k (rF P)
    let m:=mK (rF P) (cS P)
    let Q:=fC k^e
    0 < nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // ab.1≠0∧ab.2≠0} ∧
    (nC {ab:(P⧸mI P^2) × (P⧸mI P^2) // ¬(ab.1≠0∧ab.2≠0)}:ℝ) / ((nC (P⧸mI P^2):ℝ)^2)≤2 / ((Q:ℝ)^(m+1))
  exists_witness : ∀(P:Type u) [CommRing P] [IsLocalRing P] [Algebra k P]
    [mF k (rF P)] [mF (rF P) (cS P)],
    1≤mK (rF P) (cS P) →
    ∃a b:P⧸mI P^2,IsGoodLocalPair P a b∧(∀x:P,qM _ x=a→x∈mI P)∧(∀y:P,qM _ y=b→y∉mI P)
  chart_cover : ∀{n:ℕ} (I:Ideal (MP (Fin n) k))
    [aS k (MP (Fin n) k⧸I)]
    [IsReduced (MP (Fin n) k⧸I)],
    ∃charts:List (ChartData I),(∀q:Ideal (MP (Fin n) k),q.IsPrime→I≤q → ∃ch∈charts,ch.s∉q)∧(∀ch∈charts,∀p∈I.minimalPrimes,ch.s∉p→p.IsPrime∧ExactDeg ch.m p)∧(∀ch∈charts,∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],I≤M→ch.s∉M →
        let Mbar:=M.map (qM I)
        Mbar.IsMaximal∧(∀[Mbar.IsMaximal],
          let P:=lP Mbar
          mE P Ω[P⁄k] ∧
          mF P Ω[P⁄k] ∧
          mF (rF P) (cS P) ∧
          mK (rF P) (cS P)=ch.m ∧
          (∀f∈M,algebraMap (MP (Fin n) k) P f∈mI P^2 ↔ ∀l:Fin ch.m,ch.chartNum l f∈M) ∧
          (∀(f g:MP (Fin n) k),f∈M→g∈M → ∀r₀:Fin ch.m,ch.chartNum r₀ f∉M→(∃(hfp:algebraMap (MP (Fin n) k) P f∈mI P)
               (hgp:algebraMap (MP (Fin n) k) P g∈mI P),
               ¬LinearIndependent (rF P) (pairCot P hfp hgp)) →
            ∀l:Fin ch.m,ch.chartNum r₀ f*ch.chartNum l g - ch.chartNum l f*ch.chartNum r₀ g∈M)))
  frob_bound : ∀{p_ch:ℕ} [CharP k p_ch],p_ch.Prime → ∀{n m' d D eMin:ℕ},1≤d→1≤D → [Fintype (rD (Fin n) k d)] → ∀(coord:Fin m' ↪ Fin n) (Q₀:Finset (Ideal (MP (Fin n) k))),(∀q∈Q₀,q.IsPrime∧ExactDeg m' q) → ∀{B₀:ℚ},0≤B₀ → ∑ q∈Q₀,hdegQ m' q≤B₀ → ∀(s':MP (Fin n) k)
      (L:Fin m'→MP (Fin n) k→ₗ[k] MP (Fin n) k),
    (∀(l:Fin m') (h₀:rD (Fin n) k d)
      (g:rD (Fin n) k ((d - 1) / p_ch)),
      (L l h₀.1+s'*g.1^p_ch).totalDegree≤D) →
    (∀(l:Fin m') (h₀:MP (Fin n) k) (g:Fin m'→MP (Fin n) k)
      (g₀:MP (Fin n) k) (M:Ideal (MP (Fin n) k)),
      (∃q∈Q₀,q≤M) →
      L l (h₀+(∑ r:Fin m',g r^p_ch*X (coord r))+g₀^p_ch) - (L l h₀+s'*g l^p_ch)∈M) →
    ((Finset.univ.filter (fun f:rD (Fin n) k d =>
      ∃M:Ideal (MP (Fin n) k),(∃q∈Q₀,q≤M)∧M.IsMaximal∧s'∉M∧eMin≤mK k (MP (Fin n) k⧸M)∧f.1∈M ∧ ∀l:Fin m',L l f.1∈M)).card:ℝ) /
      (fC (rD (Fin n) k d):ℝ) ≤
      (m':ℝ)*(nK m':ℝ)*(B₀:ℝ)*(D:ℝ)^m'*(fC k:ℝ)^(- ((((d - 1) / p_ch+1:ℕ)):ℤ)) +
      (B₀:ℝ)*(D:ℝ)^m'*(fC k:ℝ)^(- ((min (d / p_ch+1) eMin:ℕ):ℤ))
  exp_decay : ∀(C:ℝ),0≤C → ∀(m K:ℕ),1≤K → ∀{ε:ℝ},0 < ε → ∃d₀:ℕ,∀d≥d₀,C*((3*d+K:ℕ):ℝ)^m*(fC k:ℝ)^(- ((d / K:ℕ):ℤ)) < ε
private def y2 {n:ℕ} (j i:Fin (n+1)) (_h:i≠j):Fin n :=
 if hlt:i.1 < j.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩
private lemma yu {n:ℕ} (j i:Fin (n+1)) (h:i≠j):j.succAbove (y2 j i h)=i:=by
 apply Fin.ext
 by_cases hlt:i.1 < j.1
 ·simp only[y2,dif_pos hlt]
  rw[Fin.succAbove_of_castSucc_lt _ _ (show(⟨i.1, by omega⟩:Fin n).castSucc < j from hlt)]
  rfl
 ·have hgt:j.1 < i.1:=lt_of_le_of_ne (not_lt.mp hlt) (fun he=>h (Fin.ext he.symm))
  simp only[y2,dif_neg hlt]
  rw[Fin.succAbove_of_le_castSucc _ _ (show j≤(⟨i.1 - 1, by omega⟩:Fin n).castSucc from show j.1 ≤ i.1 - 1 by omega)]
  change i.1 - 1+1=i.1;omega
private lemma yx {n:ℕ} (j:Fin (n+1)) (r:Fin n):y2 j (j.succAbove r) (Cn j r)=r:=Au (yu j (j.succAbove r) (Cn j r))
private noncomputable def z0 {k:Type u} [Field k] {n:ℕ} (j:Fin (n+1)):MP (Fin (n+1)) k→ₐ[k] MP (Fin n) k:=MvPolynomial.aeval fun i:Fin (n+1) =>
  if h:i=j then 1 else X (y2 j i h)
private lemma z1 {k:Type u} [Field k] {n:ℕ} (j:Fin (n+1)):z0 (k:=k) j (X j)=1:=by simp[z0]
private lemma zj {k:Type u} [Field k] {n:ℕ} (j i:Fin (n+1)) (h:i≠j):z0 (k:=k) j (X i)=X (y2 j i h):=by simp[z0,h]
private lemma zh {k:Type u} [Field k] {n:ℕ}
  (j:Fin (n+1)) (r:Fin n) :
  z0 (k:=k) j (X (j.succAbove r))=X r:=by
 rw[zj j _ (Cn j r),yx]
private noncomputable def y1 {n:ℕ} (j:Fin (n+1)) (d:ℕ) (b:Fin n →₀ ℕ):Fin (n+1) →₀ ℕ:=dG j (d - b.sum (fun _ e=>e))+b.mapDomain j.succAbove
private noncomputable def zg {n:ℕ} (j:Fin (n+1)) (a:Fin (n+1) →₀ ℕ):Fin n →₀ ℕ:=AM.symm fun r:Fin n=>a (j.succAbove r)
private lemma z0M {n:ℕ} (j:Fin (n+1)) (d:ℕ) (b:Fin n →₀ ℕ):zg j (y1 j d b)=b:=by
 ext r;change (y1 j d b) (j.succAbove r)=b r
 simp[y1,AW (Cn j r),B1 Au]
private lemma yo {n:ℕ} (j:Fin (n+1)) (a:Fin (n+1) →₀ ℕ):(zg j a).sum (fun _ e=>e)+a j=a.sum (fun _ e=>e):=by
 rw[BG _ _ (fun _=>rfl),BG a _ (fun _=>rfl),Fin.sum_univ_succAbove _ j,add_comm];rfl
private lemma zQ {n:ℕ} (j:Fin (n+1)) {d:ℕ} {a:Fin (n+1) →₀ ℕ}
  (ha:a.sum (fun _ e=>e)=d) :
  y1 j d (zg j a)=a:=by
 have hsum:=yo j a
 ext i
 by_cases hij:i=j
 ·subst hij;simp only[y1,C7,Finsupp.single_eq_same]
  have h0:(Finsupp.mapDomain i.succAbove (zg i a)) i=0:=Finsupp.mapDomain_of_notMem_range _ _ (by rintro⟨r,hr⟩;exact Cn i r hr)
  rw[h0];omega
 ·simp only[y1,C7]
  rw[AW hij,zero_add,←yu j i hij,B1 Au]
  rfl
private lemma z1y {n:ℕ} (j:Fin (n+1)) {d:ℕ} {b:Fin n →₀ ℕ}
  (hb:b.sum (fun _ e=>e)≤d) :
  (y1 j d b).sum (fun _ e=>e)=d:=by
 dsimp[y1]
 rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),AQ rfl,Finsupp.sum_mapDomain_index (fun _=>rfl) (fun _ _ _=>rfl)];omega
private lemma zC {k:Type u} [Field k] {n:ℕ} (j:Fin (n+1))
  (a:Fin (n+1) →₀ ℕ) (r:k) :
  z0 j (mO a r)=mO (zg j a) r:=by
 simp only[z0,aeval_monomial]
 rw[i6 a (g7 _) _ (fun _ _=>pow_zero _),Fin.prod_univ_succAbove _ j,dif_pos rfl,one_pow,one_mul]
 have hprod : ∏ s:Fin n,(if h:j.succAbove s=j then (1:MP (Fin n) k)
    else X (y2 j (j.succAbove s) h))^a (j.succAbove s) =
   mO (zg j a) 1:=by
  rw[monomial_eq,map_one,one_mul,i6 _ (g7 _) _ (fun _ _=>pow_zero _)]
  exact sP rfl fun s _=>by
   rw[dif_neg (Cn j s),yx];rfl
 rw[hprod,algebraMap_eq,C_mul_monomial,mul_one]
private noncomputable def z4 {k:Type u} [Field k] (n:ℕ) (j:Fin (n+1)) (d:ℕ):Bs (Fin (n+1)) k d≃ₗ[k] rD (Fin n) k d :=
  let toF:Bs (Fin (n+1)) k d→ₗ[k] rD (Fin n) k d :=
    { toFun:=fun f=>⟨z0 j f.1,(@rM (Fin n) k _ _ _).mpr<|by
          have hf:f.1.IsHomogeneous d:=f.2
          have hsum:z0 j f.1 = ∑ a∈f.1.support,mO (zg j a) (f.1.coeff a):=by
            rw[show z0 j f.1=z0 j (∑ a∈f.1.support,mO a (f.1.coeff a))
              from congrArg (z0 j) f.1.as_sum,map_sum]
            exact sC rfl fun a _=>zC j a _
          rw[hsum]
          refine(totalDegree_finsetSum _ _).trans (CK fun a ha =>
            (totalDegree_monomial_le _ _).trans ?_)
          have had:a.sum (fun _ e=>e)=d:=by
            simpa[dW,dM] using hf (b2.mp ha)
          have:=yo j a;change (zg j a).sum (fun _ e=>e)≤d;omega⟩
      map_add':=fun f₁ f₂=>eU (map_add (z0 j) f₁.1 f₂.1)
      map_smul':=fun r f=>eU (map_smul (z0 j) r f.1)}
  let x2:rD (Fin n) k d→MP (Fin (n+1)) k:=fun g =>
    ∑ b∈g.1.support,mO (y1 j d b) (g.1.coeff b)
  have x0 : ∀g:rD (Fin n) k d,(x2 g).IsHomogeneous d:=fun g=>by
    have hgd:=(@rM (Fin n) k _ _ _).mp g.2
    exact IsHomogeneous.sum _ _ _ fun b hb=>by
      refine isHomogeneous_monomial _ ?_
      have:=z1y j ((le_totalDegree hb).trans hgd)
      rw[Finsupp.degree_eq_weight_one,dW]
      simpa only[smul_eq_mul,mul_one] using this
  { toLinearMap:=toF
    invFun:=fun g=>⟨x2 g,x0 g⟩
    left_inv:=fun f=>eU<|by
      change ∑ b∈(z0 j f.1).support,mO (y1 j d b) ((z0 j f.1).coeff b)=f.1
      have hf:f.1.IsHomogeneous d:=f.2
      have had : ∀a∈f.1.support,a.sum (fun _ e=>e)=d:=fun a ha=>by
        simpa[dW,dM] using hf (b2.mp ha)
      have hds:z0 j f.1 = ∑ a∈f.1.support,mO (zg j a) (f.1.coeff a):=by
        rw[show z0 j f.1=z0 j (∑ a∈f.1.support,mO a (f.1.coeff a))
          from congrArg (z0 j) f.1.as_sum,map_sum]
        exact sC rfl fun a _=>zC j a _
      have hinj:Set.InjOn (zg j) f.1.support:=fun a₁ h1 a₂ h2 he=>by
        rw[←zQ j (had a₁ h1),←zQ j (had a₂ h2),he]
      have x1 : ∀a∈f.1.support,(z0 j f.1).coeff (zg j a)=f.1.coeff a :=
        fun a ha=>by
          rw[hds,coeff_sum,Bt a
            (fun a' ha' hne=>by rw[coeff_monomial,if_neg (hinj.ne ha' ha hne)])
            (fun h=>absurd ha h),coeff_monomial,if_pos rfl]
      have x3:(z0 j f.1).support=f.1.support.image (zg j):=by
        ext b;simp only[b2,i9]
        refine⟨fun hne=>?_,fun ⟨a,ha,hab⟩=>by
          rw[←hab,x1 a (b2.mpr ha)];exact ha⟩
        rw[hds,coeff_sum] at hne
        obtain⟨a,ha,hca⟩:=Finset.exists_ne_zero_of_sum_ne_zero hne
        rw[coeff_monomial] at hca
        split_ifs at hca with heq
        · exact⟨a,hca,heq⟩
        · exact absurd rfl hca
      rw[x3,Finset.sum_image hinj]
      conv_rhs=>rw[f.1.as_sum]
      exact sC rfl fun a ha=>by
        rw[x1 a ha,zQ j (had a ha)]
    right_inv:=fun g=>eU<|by
      change z0 j (x2 g)=g.1
      simp only[x2,map_sum,zC,z0M]
      exact g.1.as_sum.symm}
private noncomputable def zf {k:Type u} [Field k] {n:ℕ} (j₁ j₂:Fin (n+1)):MP (Fin n) k→ₐ[k]
   lA (z0 (k:=k) j₂ (X j₁)) :=
 MvPolynomial.aeval fun r:Fin n =>
  jI (z0 (k:=k) j₂ (X j₁))*algebraMap (MP (Fin n) k) _ (z0 (k:=k) j₂ (X (j₁.succAbove r)))
private lemma zW {k:Type u} [Field k] {n d:ℕ} (j₁ j₂:Fin (n+1))
    {f:MP (Fin (n+1)) k} (hf:f.IsHomogeneous d) :
    (algebraMap (MP (Fin n) k)
        (lA (z0 (k:=k) j₂ (X j₁)))
        (z0 j₂ (X j₁)))^d *
      zf j₁ j₂ (z0 j₁ f) =
    algebraMap (MP (Fin n) k) _ (z0 j₂ f):=by
  let u:=z0 (k:=k) j₂ (X j₁)
  let L:=lA u
  let ι:=algebraMap (MP (Fin n) k) L
  let x0:L:=jI u
  have huu:ι u*x0=1:=jV u
  have hfl:z0 j₁ f = ∑ a∈f.support,z0 j₁ (mO a (f.coeff a)):=by
    rw[←map_sum,←f.as_sum]
  have hfr:z0 j₂ f = ∑ a∈f.support,z0 j₂ (mO a (f.coeff a)):=by
    rw[←map_sum,←f.as_sum]
  rw[hfl,hfr,map_sum,map_sum,f9]
  refine sC rfl fun a ha=>?_
  have had:a.sum (fun _ e=>e)=d:=by
    simpa[dW,dM] using hf (b2.mp ha)
  have hsum:=yo j₁ a
  rw[zC,zf,aeval_monomial]
  have x1:ι u^d=ι u^a j₁*ι u^(zg j₁ a).sum (fun _ e=>e):=by
    rw[←pow_add,add_comm,hsum,had]
  have hprod:ι u^(zg j₁ a).sum (fun _ e=>e)*(zg j₁ a).prod (fun r e=>(x0*ι (z0 j₂ (X (j₁.succAbove r))))^e) = ∏ r:Fin n,ι (z0 j₂ (X (j₁.succAbove r)))^a (j₁.succAbove r):=by
    rw[BG _ _ (fun _=>rfl),i6 _ (g7 _) _ (fun _ _=>pow_zero _),←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    refine sP rfl fun r _=>?_
    change ι u^a (j₁.succAbove r)*(x0*_)^a (j₁.succAbove r)=_
    rw[←mul_pow,←mul_assoc,huu,one_mul]
  have x2:ι (z0 j₂ (mO a (f.coeff a)))=algebraMap k L (f.coeff a)*(ι u^a j₁ * ∏ r:Fin n,ι (z0 j₂ (X (j₁.succAbove r)))^a (j₁.succAbove r)):=by
    rw[monomial_eq,map_mul,map_mul,show z0 j₂ (C (f.coeff a))=C (f.coeff a) from(z0 j₂).commutes _,←algebraMap_eq,←IsScalarTower.algebraMap_apply,i6 a (g7 _) _ (fun _ _=>pow_zero _),map_prod,map_prod,Fin.prod_univ_succAbove _ j₁]
    simp[map_pow,u,ι]
  rw[x2,x1]
  calc (ι u^a j₁*ι u^(zg j₁ a).sum (fun _ e=>e))*(algebraMap k L (f.coeff a)*(zg j₁ a).prod fun r e=>(x0*ι (z0 j₂ (X (j₁.succAbove r))))^e)
      = algebraMap k L (f.coeff a)*(ι u^a j₁*(ι u^(zg j₁ a).sum (fun _ e=>e)*(zg j₁ a).prod fun r e =>
              (x0*ι (z0 j₂ (X (j₁.succAbove r))))^e)):=by ring
    _=_:=by rw[hprod]
private lemma ya {k:Type u} [Field k] {n:ℕ} (j₁ j₂:Fin (n+1)):IsUnit (zf (k:=k) j₁ j₂ (z0 j₁ (X j₂))):=by
 have:=zW (k:=k) j₁ j₂ (Ct k j₂)
 rw[pow_one,z1,map_one] at this
 exact IsUnit.of_mul_eq_one_right _ this
private lemma ye {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
    {n:ℕ} (I:Fin (n+1)→Ideal (MP (Fin n) k))
    (xq : ∀(j₁ j₂:Fin (n+1)) (g:MP (Fin n) k),g∈I j₁→zf j₁ j₂ g ∈
        (I j₂).map (algebraMap (MP (Fin n) k)
          (lA (z0 (k:=k) j₂ (X j₁)))))
    (j₁ j₂:Fin (n+1)) (M₂:Ideal (MP (Fin n) k)) [M₂.IsMaximal]
    (hnot:z0 (k:=k) j₂ (X j₁)∉M₂) :
    ∃(M₁:Ideal (MP (Fin n) k)) (_:M₁.IsMaximal)
      (e:lP M₁≃ₐ[k] lP M₂)
      (u:(lP M₂)ˣ),
      z0 j₁ (X j₂)∉M₁ ∧
      (∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(u:lP M₂)^d*e (algebraMap _ _ (z0 j₁ f))=algebraMap _ _ (z0 j₂ f)) ∧
      (∀j':Fin (n+1),z0 j₁ (X j')∈M₁↔z0 j₂ (X j')∈M₂) ∧
      mK k (MP (Fin n) k⧸M₁)=mK k (MP (Fin n) k⧸M₂) ∧
      (I j₁≤M₁↔I j₂≤M₂) ∧
      (I j₂≤M₂ → ∀(_:(M₁.map (qM (I j₁))).IsMaximal)
        (_:(M₂.map (qM (I j₂))).IsMaximal),
        ∃(eQ:lP (M₁.map (qM (I j₁)))≃ₐ[k]
              lP (M₂.map (qM (I j₂))))
          (uQ:(lP (M₂.map (qM (I j₂))))ˣ),
          ∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(uQ:lP (M₂.map (qM (I j₂))))^d*eQ (algebraMap _ _ (z0 j₁ f))=algebraMap _ _ (z0 j₂ f)):=by
  let R:=MP (Fin n) k
  let x1:R:=z0 j₂ (X j₁)
  let x0:R:=z0 j₁ (X j₂)
  let P₂:=lP M₂
  have hu₂₁:IsUnit (algebraMap R P₂ x1):=jW P₂ (⟨x1,hnot⟩:M₂.primeCompl)
  let lift₂:lA x1→ₐ[k] P₂ :=
    { f8 x1 hu₂₁ with
      commutes':=fun r=>by
        change f8 x1 hu₂₁ (algebraMap R _ (algebraMap k R r))=_
        rw[f7];rfl}
  let toP₂:R→ₐ[k] P₂:=lift₂.comp (zf j₁ j₂)
  let M₁:Ideal R:=(mI P₂).comap toP₂.toRingHom
  have:M₁.IsPrime:=Ideal.IsPrime.comap toP₂.toRingHom
  have x2 : ∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(hu₂₁.unit:P₂)^d*toP₂ (z0 j₁ f)=algebraMap R P₂ (z0 j₂ f):=by
    intro d f hf
    have h:=congrArg lift₂ (zW j₁ j₂ hf)
    simp only[map_mul,map_pow] at h
    have hl : ∀g:R,lift₂ (algebraMap R _ g)=algebraMap R P₂ g:=f7 x1 hu₂₁
    rw[hl,hl] at h;exact h
  have x7:x0∉M₁:=fun hm =>
    notMem_maximalIdeal.mpr ((ya j₁ j₂).map lift₂) hm
  let P₁:=lP M₁
  have x3 : ∀s:M₁.primeCompl,IsUnit (toP₂ s.1):=fun ⟨_,hs⟩=>notMem_maximalIdeal.mp hs
  let fwd:P₁→ₐ[k] P₂ :=
    { a7 (M:=M₁.primeCompl) (g:=toP₂.toRingHom) x3 with
      commutes':=fun r=>by
        change a7 x3 (algebraMap R P₁ (algebraMap k R r))=_
        rw[jF];exact toP₂.commutes r}
  have hu₁₂:IsUnit (algebraMap R P₁ x0):=jW P₁ (⟨x0,x7⟩:M₁.primeCompl)
  let lift₁:lA x0→ₐ[k] P₁ :=
    { f8 x0 hu₁₂ with
      commutes':=fun r=>by
        change f8 x0 hu₁₂ (algebraMap R _ (algebraMap k R r))=_
        rw[f7];rfl}
  let toP₁:R→ₐ[k] P₁:=lift₁.comp (zf j₂ j₁)
  have xb : ∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(hu₁₂.unit:P₁)^d*toP₁ (z0 j₂ f)=algebraMap R P₁ (z0 j₁ f):=by
    intro d f hf
    have h:=congrArg lift₁ (zW j₂ j₁ hf)
    simp only[map_mul,map_pow] at h
    have hl : ∀g:R,lift₁ (algebraMap R _ g)=algebraMap R P₁ g:=f7 x0 hu₁₂
    rw[hl,hl] at h;exact h
  have x6:fwd.comp toP₁=aT k R P₂:=by
    apply AX;intro r
    have h1:=congrArg fwd (xb 1 (X (j₂.succAbove r)) (Ct k _))
    simp only[pow_one,map_mul,zh] at h1
    have hfa : ∀g:R,fwd (algebraMap R P₁ g)=toP₂ g:=jF x3
    have xu:(hu₁₂.unit:P₁)=algebraMap R P₁ x0:=rfl
    rw[xu,hfa,hfa] at h1
    have h2:=x2 1 (X (j₂.succAbove r)) (Ct k _)
    have h3:=x2 1 (X j₂) (Ct k j₂)
    simp only[pow_one,zh,z1,map_one] at h2 h3
    change (hu₂₁.unit:P₂)*toP₂ x0=1 at h3
    exact hu₂₁.mul_left_cancel (by
      calc (hu₂₁.unit:P₂)*fwd (toP₁ (X r))
          = (hu₂₁.unit:P₂)*(1*fwd (toP₁ (X r))):=by rw[one_mul]
        _=(hu₂₁.unit:P₂)*(((hu₂₁.unit:P₂)*toP₂ x0)*fwd (toP₁ (X r))):=by rw[h3]
        _=(hu₂₁.unit:P₂)*((hu₂₁.unit:P₂)*(toP₂ x0*fwd (toP₁ (X r)))):=by rw[mul_assoc ((hu₂₁.unit:P₂))]
        _=(hu₂₁.unit:P₂)*algebraMap R P₂ (X r):=by rw[h1,h2])
  have x5 : ∀s:M₂.primeCompl,IsUnit (toP₁ s.1):=fun ⟨s,hs⟩=>by
    by_contra hnu
    obtain⟨⟨a,t⟩,heq⟩:=Ap M₁.primeCompl (toP₁ s)
    dsimp only at heq
    have xz:a∈M₁:=by
      by_contra hna;exact hnu (heq▸(i5 P₁ M₁ a t).mpr hna)
    have hmul:toP₂ a=toP₂ t.1*fwd (toP₁ s):=by
      rw[←heq];exact(jL x3 a _ t).mp rfl
    have hfs:fwd (toP₁ s)=algebraMap R P₂ s:=Ch x6 s
    rw[hfs,mul_comm] at hmul
    have hmem:algebraMap R P₂ s*toP₂ t.1∈mI P₂:=hmul▸xz
    exact notMem_maximalIdeal.mpr
      ((jW P₂ (⟨s,hs⟩:M₂.primeCompl)).mul (x3 t)) hmem
  let bwd:P₂→ₐ[k] P₁ :=
    { a7 (M:=M₂.primeCompl) (g:=toP₁.toRingHom) x5 with
      commutes':=fun r=>by
        change a7 x5 (algebraMap R P₂ (algebraMap k R r))=_
        rw[jF];exact toP₁.commutes r}
  have xl:bwd.comp toP₂=aT k R P₁:=by
    apply AX;intro r
    have h1:=congrArg bwd (x2 1 (X (j₁.succAbove r)) (Ct k _))
    simp only[pow_one,map_mul,zh] at h1
    have hba : ∀g:R,bwd (algebraMap R P₂ g)=toP₁ g:=jF x5
    have xs:(hu₂₁.unit:P₂)=algebraMap R P₂ x1:=rfl
    rw[xs,hba,hba] at h1
    have h2:=xb 1 (X (j₁.succAbove r)) (Ct k _)
    have h3:=xb 1 (X j₁) (Ct k j₁)
    simp only[pow_one,zh,z1,map_one] at h2 h3
    change (hu₁₂.unit:P₁)*toP₁ x1=1 at h3
    exact hu₁₂.mul_left_cancel (by
      calc (hu₁₂.unit:P₁)*bwd (toP₂ (X r))
          = (hu₁₂.unit:P₁)*(1*bwd (toP₂ (X r))):=by rw[one_mul]
        _=(hu₁₂.unit:P₁)*(((hu₁₂.unit:P₁)*toP₁ x1)*bwd (toP₂ (X r))):=by rw[h3]
        _=(hu₁₂.unit:P₁)*((hu₁₂.unit:P₁)*(toP₁ x1*bwd (toP₂ (X r)))):=by rw[mul_assoc ((hu₁₂.unit:P₁))]
        _=(hu₁₂.unit:P₁)*algebraMap R P₁ (X r):=by rw[h1,h2])
  have hfb : ∀z:P₂,fwd (bwd z)=z:=fun z=>by
    obtain⟨⟨a,t⟩,rfl⟩:=Ap M₂.primeCompl z
    dsimp only
    have hft:=congrArg fwd
      ((jL (M:=M₂.primeCompl) (S:=P₂) x5 a _ t).mp rfl)
    rw[map_mul,show fwd (toP₁.toRingHom t.1)=algebraMap R P₂ t.1 from Ch x6 t.1,show fwd (toP₁.toRingHom a)=algebraMap R P₂ a from Ch x6 a] at hft
    have hsp:algebraMap R P₂ t.1*jM P₂ a t=algebraMap R P₂ a:=jK (M:=M₂.primeCompl) P₂ a t
    exact(jW P₂ t).mul_left_cancel (hft.symm.trans hsp.symm)
  have hbf : ∀z:P₁,bwd (fwd z)=z:=fun z=>by
    obtain⟨⟨a,t⟩,rfl⟩:=Ap M₁.primeCompl z
    dsimp only
    have hbt:=congrArg bwd
      ((jL (M:=M₁.primeCompl) (S:=P₁) x3 a _ t).mp rfl)
    rw[map_mul,show bwd (toP₂.toRingHom t.1)=algebraMap R P₁ t.1 from Ch xl t.1,show bwd (toP₂.toRingHom a)=algebraMap R P₁ a from Ch xl a] at hbt
    have hsp:algebraMap R P₁ t.1*jM P₁ a t=algebraMap R P₁ a:=jK (M:=M₁.primeCompl) P₁ a t
    exact(jW P₁ t).mul_left_cancel (hbt.symm.trans hsp.symm)
  let e:P₁≃ₐ[k] P₂:=C8 fwd bwd (D0 hfb) (D0 hbf)
  have xo : ∀g:R,e (algebraMap R P₁ g)=toP₂ g:=jF x3
  have x9 : ∀g:R,lR P₂ (algebraMap R P₂ g)=0↔g∈M₂:=fun g =>
    (lZ _).trans
      (A6 P₂ M₂ g)
  let xp:R⧸M₂→ₐ[k] rF P₂:=Br M₂ (aT k R (rF P₂))
      (fun g hg=>(x9 g).mpr hg)
  have xg:gB xp:=⟨fun q₁ q₂ h=>by
      obtain⟨g₁,rfl⟩:=qS q₁
      obtain⟨g₂,rfl⟩:=qS q₂
      refine d5.mpr ((x9 (g₁ - g₂)).mp ?_)
      rw[map_sub,map_sub,sub_eq_zero];exact h,
    fun c=>by
      obtain⟨z,rfl⟩:=An c
      obtain⟨⟨a,⟨t,ht⟩⟩,rfl⟩:=Ap M₂.primeCompl z
      let _:Field (R⧸M₂):=g5 M₂
      have htu:qM M₂ t≠0:=fun h0=>ht (a3.mp h0)
      have hrt:xp (qM M₂ t)≠0:=fun h0=>ht ((x9 t).mp h0)
      refine⟨qM M₂ a*(qM M₂ t)⁻¹,mul_right_cancel₀ hrt ?_⟩
      rw[←map_mul,inv_mul_cancel_right₀ htu]
      change lR P₂ (algebraMap R P₂ a)=lR P₂ (jM P₂ a ⟨t,ht⟩)*lR P₂ (algebraMap R P₂ t)
      have xx:algebraMap R P₂ t*jM P₂ a ⟨t,ht⟩=algebraMap R P₂ a:=jK P₂ a ⟨t,ht⟩
      rw[←map_mul,mul_comm,xx]⟩
  have:mF k (R⧸M₂):=ctx.maxIdeal_finite M₂
  have:mF k (rF P₂):=BN (Bw xp xg).toLinearEquiv
  let φ₁:R⧸M₁→ₐ[k] rF P₂:=Br M₁ ((aT k P₂ (rF P₂)).comp toP₂)
      (fun g hg=>(lZ _).mpr hg)
  have xc:gI φ₁:=fun q₁ q₂ h=>by
    obtain⟨g₁,rfl⟩:=qS q₁
    obtain⟨g₂,rfl⟩:=qS q₂
    refine d5.mpr ((lZ _).mp ?_)
    change lR P₂ (toP₂ (g₁ - g₂))=0
    rw[map_sub,map_sub,sub_eq_zero];exact h
  have:mF k (R⧸M₁):=Module.Finite.of_injective φ₁.toLinearMap xc
  have xn:IsField (R⧸M₁):=by
    have:IsDomain (R⧸M₁):=qD M₁
    have:Finite (R⧸M₁):=g2 k
    exact Finite.isField_of_domain (R⧸M₁)
  have hM₁m:M₁.IsMaximal:=Ah M₁ xn
  have xk:gS φ₁:=fun c=>by
    obtain⟨z,rfl⟩:=An c
    obtain⟨⟨a,⟨t,ht⟩⟩,heq⟩:=Ap M₁.primeCompl (e.symm z)
    dsimp only at heq
    let _:Field (R⧸M₁):=g5 M₁
    have htu:qM M₁ t≠0:=fun h0=>ht (a3.mp h0)
    have hrt:φ₁ (qM M₁ t)≠0 :=
      fun h0=>ht ((lZ _).mp h0)
    refine⟨qM M₁ a*(qM M₁ t)⁻¹,mul_right_cancel₀ hrt ?_⟩
    rw[←map_mul,inv_mul_cancel_right₀ htu]
    have hmul:z*toP₂ t=toP₂ a:=by
      have hz:z=e (jM P₁ a ⟨t,ht⟩):=by rw[heq,e.apply_symm_apply]
      have xw:algebraMap R P₁ t*jM P₁ a ⟨t,ht⟩=algebraMap R P₁ a:=jK P₁ a ⟨t,ht⟩
      rw[hz,←xo t,←xo a,←map_mul,mul_comm,xw]
    change lR P₂ (toP₂ a)=lR P₂ z*lR P₂ (toP₂ t)
    rw[←map_mul,hmul]
  have xy:mK k (R⧸M₁)=mK k (R⧸M₂):=((Bw φ₁ ⟨xc,xk⟩).trans
      (Bw xp xg).symm).toLinearEquiv.finrank_eq
  have xe : ∀g∈I j₁,toP₂ g∈(I j₂).map (algebraMap R P₂):=fun g hg =>
    d8
      (p:=fun x _=>lift₂ x∈(I j₂).map (algebraMap R P₂))
      (fun _ h=>by
        rcases h with ⟨y,hy,he⟩
        rw[←he];change f8 x1 hu₂₁ (algebraMap R _ y)∈_
        rw[f7];exact iM _ hy)
      (by rw[map_zero];exact Ideal.zero_mem _)
      (fun _ _ _ _ h1 h2=>by rw[map_add];exact iA _ h1 h2)
      (fun a _ _ h1=>by rw[smul_eq_mul,map_mul];exact iF _ (lift₂ a) h1)
      (xq j₁ j₂ g hg)
  have xf : ∀g∈I j₂,toP₁ g∈(I j₁).map (algebraMap R P₁):=fun g hg =>
    d8
      (p:=fun x _=>lift₁ x∈(I j₁).map (algebraMap R P₁))
      (fun _ h=>by
        rcases h with ⟨y,hy,he⟩
        rw[←he];change f8 x0 hu₁₂ (algebraMap R _ y)∈_
        rw[f7];exact iM _ hy)
      (by rw[map_zero];exact Ideal.zero_mem _)
      (fun _ _ _ _ h1 h2=>by rw[map_add];exact iA _ h1 h2)
      (fun a _ _ h1=>by rw[smul_eq_mul,map_mul];exact iF _ (lift₁ a) h1)
      (xq j₂ j₁ g hg)
  have hI_iff:I j₁≤M₁↔I j₂≤M₂:=⟨fun h1 g hg=>by
      have hm:toP₁ g∈mI P₁:=AL.mpr (fun y hy=>by
          change algebraMap R P₁ y∈mI P₁
          exact(A6 P₁ M₁ y).mpr (h1 hy)) (xf g hg)
      have hfm:algebraMap R P₂ g∈mI P₂:=by
        have hfg:fwd (toP₁ g)=algebraMap R P₂ g:=Ch x6 g
        rw[←hfg]
        by_contra hnu
        have hu:IsUnit (bwd (fwd (toP₁ g))):=(notMem_maximalIdeal.mp hnu).map bwd
        rw[hbf] at hu
        exact notMem_maximalIdeal.mpr hu hm
      exact(x9 g).mp ((lZ _).mpr hfm),
    fun h2 g hg=>by
      have hle:(I j₂).map (algebraMap R P₂)≤mI P₂:=AL.mpr fun y hy =>
          (A6 P₂ M₂ y).mpr (h2 hy)
      exact hle (xe g hg)⟩
  refine⟨M₁,hM₁m,e,hu₂₁.unit,x7,fun d f hf=>by rw[xo];exact x2 d f hf,fun j'=>?_,xy,hI_iff,?_⟩
  · have h:=x2 1 (X j') (Ct k j')
    rw[pow_one] at h
    rw[←x9,lZ,←h]
    exact⟨fun hm=>(mI P₂).mul_mem_left _ hm,fun hm=>by
      have:=(mI P₂).mul_mem_left (↑hu₂₁.unit⁻¹ : P₂) hm
      rwa[←mul_assoc,Units.inv_mul,one_mul] at this⟩
  · intro hI₂ hMb₁ hMb₂
    have xA:I j₁≤M₁:=hI_iff.mpr hI₂
    let Q₁:=lP (M₁.map (qM (I j₁)))
    let Q₂:=lP (M₂.map (qM (I j₂)))
    have xv : ∀(j:Fin (n+1)) (M:Ideal R),I j≤M→(M.map (qM (I j))).comap (qM (I j))=M:=fun j M hIM =>
      (iC _ qS M).trans
        (by rw[←rK,qK];exact sup_eq_left.mpr hIM)
    have xa : ∀s:M₁.primeCompl,IsUnit (algebraMap R Q₁ s.1):=fun ⟨s,hs⟩ =>
      jW Q₁ (⟨qM (I j₁) s,fun hm=>hs (by rw[←xv j₁ M₁ xA];exact hm)⟩:(M₁.map (qM (I j₁))).primeCompl)
    have x4 : ∀s:M₂.primeCompl,IsUnit (algebraMap R Q₂ s.1):=fun ⟨s,hs⟩ =>
      jW Q₂ (⟨qM (I j₂) s,fun hm=>hs (by rw[←xv j₂ M₂ hI₂];exact hm)⟩:(M₂.map (qM (I j₂))).primeCompl)
    let πQ₁:P₁→ₐ[k] Q₁ :=
      { a7 (M:=M₁.primeCompl) (g:=algebraMap R Q₁) xa with
        commutes':=fun r=>by
          change a7 xa (algebraMap R P₁ (algebraMap k R r))=_
          rw[jF];rfl}
    let πQ₂:P₂→ₐ[k] Q₂ :=
      { a7 (M:=M₂.primeCompl) (g:=algebraMap R Q₂) x4 with
        commutes':=fun r=>by
          change a7 x4 (algebraMap R P₂ (algebraMap k R r))=_
          rw[jF];rfl}
    have xr : ∀z∈(I j₂).map (algebraMap R P₂),πQ₂ z=0:=fun z hz =>
      d8
        (fun _ h=>by
          rcases h with ⟨g,hg,he⟩
          rw[←he];change a7 x4 (algebraMap R P₂ g)=0
          rw[jF]
          change algebraMap (R⧸I j₂) Q₂ (qM (I j₂) g)=0
          rw[a3.mpr hg,map_zero])
        (by rw[map_zero]) (fun _ _ _ _ h1 h2=>by rw[map_add,h1,h2,add_zero])
        (fun a _ _ h1=>by rw[smul_eq_mul,map_mul,h1,mul_zero]) hz
    have xt : ∀z∈(I j₁).map (algebraMap R P₁),πQ₁ z=0:=fun z hz =>
      d8
        (fun _ h=>by
          rcases h with ⟨g,hg,he⟩
          rw[←he];change a7 xa (algebraMap R P₁ g)=0
          rw[jF]
          change algebraMap (R⧸I j₁) Q₁ (qM (I j₁) g)=0
          rw[a3.mpr hg,map_zero])
        (by rw[map_zero]) (fun _ _ _ _ h1 h2=>by rw[map_add,h1,h2,add_zero])
        (fun a _ _ h1=>by rw[smul_eq_mul,map_mul,h1,mul_zero]) hz
    let gB₁:R⧸I j₁→ₐ[k] Q₂:=Br (I j₁) (πQ₂.comp toP₂)
      (fun g hg=>xr _ (xe g hg))
    let gB₂:R⧸I j₂→ₐ[k] Q₁:=Br (I j₂) (πQ₁.comp toP₁)
      (fun g hg=>xt _ (xf g hg))
    have x8 : ∀s:(M₁.map (qM (I j₁))).primeCompl,IsUnit (gB₁ s.1):=by
      rintro⟨b,hb⟩;obtain⟨s,rfl⟩:=qS b
      exact(x3 ⟨s,fun hm=>hb (iM _ hm)⟩).map πQ₂
    have xd : ∀s:(M₂.map (qM (I j₂))).primeCompl,IsUnit (gB₂ s.1):=by
      rintro⟨b,hb⟩;obtain⟨s,rfl⟩:=qS b
      exact(x5 ⟨s,fun hm=>hb (iM _ hm)⟩).map πQ₁
    let fwdQ:Q₁→ₐ[k] Q₂ :=
      { a7 (M:=(M₁.map (qM (I j₁))).primeCompl)
          (g:=gB₁.toRingHom) x8 with
        commutes':=fun r=>by
          refine(jF x8 (algebraMap k (R⧸I j₁) r)).trans (gB₁.commutes r)}
    let bwdQ:Q₂→ₐ[k] Q₁ :=
      { a7 (M:=(M₂.map (qM (I j₂))).primeCompl)
          (g:=gB₂.toRingHom) xd with
        commutes':=fun r=>by
          refine(jF xd (algebraMap k (R⧸I j₂) r)).trans (gB₂.commutes r)}
    have xj:fwdQ.comp πQ₁=πQ₂.comp fwd:=by
      apply D0;intro z;obtain⟨⟨a,t⟩,rfl⟩:=Ap M₁.primeCompl z
      dsimp only
      have hf1:=congrArg fwdQ
        ((jL (M:=M₁.primeCompl) (S:=P₁) xa a _ t).mp rfl)
      have hfa : ∀g:R,fwdQ (algebraMap R Q₁ g)=πQ₂ (toP₂ g):=fun g =>
        jF x8 (qM (I j₁) g)
      rw[map_mul,hfa,hfa] at hf1
      have h2:=congrArg πQ₂
        ((jL (M:=M₁.primeCompl) (S:=P₁) x3 a _ t).mp rfl)
      rw[map_mul] at h2
      exact((x3 t).map πQ₂).mul_left_cancel (hf1.symm.trans h2)
    have xm:bwdQ.comp πQ₂=πQ₁.comp bwd:=by
      apply D0;intro z;obtain⟨⟨a,t⟩,rfl⟩:=Ap M₂.primeCompl z
      dsimp only
      have h1:=congrArg bwdQ
        ((jL (M:=M₂.primeCompl) (S:=P₂) x4 a _ t).mp rfl)
      have hba : ∀g:R,bwdQ (algebraMap R Q₂ g)=πQ₁ (toP₁ g):=fun g =>
        jF xd (qM (I j₂) g)
      rw[map_mul,hba,hba] at h1
      have h2:=congrArg πQ₁
        ((jL (M:=M₂.primeCompl) (S:=P₂) x5 a _ t).mp rfl)
      rw[map_mul] at h2
      exact((x5 t).map πQ₁).mul_left_cancel (h1.symm.trans h2)
    have xi:gS πQ₁:=fun w=>by
      obtain⟨⟨b,⟨tb,htb⟩⟩,rfl⟩:=Ap
        (M₁.map (qM (I j₁))).primeCompl w
      dsimp only
      obtain⟨a,rfl⟩:=qS b
      obtain⟨t,rfl⟩:=qS tb
      have ht:t∉M₁:=fun hm=>htb (iM _ hm)
      let tm:M₁.primeCompl:=⟨t,ht⟩
      refine⟨jM P₁ a tm,(xa tm).mul_left_cancel ?_⟩
      exact((jL (M:=M₁.primeCompl) (S:=P₁) xa a _ tm).mp rfl).symm.trans
        (jK (M:=(M₁.map (qM (I j₁))).primeCompl) Q₁
          (qM (I j₁) a) ⟨_,htb⟩).symm
    have xh:gS πQ₂:=fun w=>by
      obtain⟨⟨b,⟨tb,htb⟩⟩,rfl⟩:=Ap
        (M₂.map (qM (I j₂))).primeCompl w
      dsimp only
      obtain⟨a,rfl⟩:=qS b
      obtain⟨t,rfl⟩:=qS tb
      have ht:t∉M₂:=fun hm=>htb (iM _ hm)
      let tm:M₂.primeCompl:=⟨t,ht⟩
      refine⟨jM P₂ a tm,(x4 tm).mul_left_cancel ?_⟩
      exact((jL (M:=M₂.primeCompl) (S:=P₂) x4 a _ tm).mp rfl).symm.trans
        (jK (M:=(M₂.map (qM (I j₂))).primeCompl) Q₂
          (qM (I j₂) a) ⟨_,htb⟩).symm
    let eQ:Q₁≃ₐ[k] Q₂:=C8 fwdQ bwdQ
      (D0 fun w=>by
        obtain⟨z,rfl⟩:=xh w
        calc fwdQ (bwdQ (πQ₂ z))=fwdQ (πQ₁ (bwd z)):=congrArg fwdQ (Ch xm z)
          _=πQ₂ (fwd (bwd z)):=Ch xj (bwd z)
          _=πQ₂ z:=by rw[hfb])
      (D0 fun w=>by
        obtain⟨z,rfl⟩:=xi w
        calc bwdQ (fwdQ (πQ₁ z))=bwdQ (πQ₂ (fwd z)):=congrArg bwdQ (Ch xj z)
          _=πQ₁ (bwd (fwd z)):=Ch xm (fwd z)
          _=πQ₁ z:=by rw[hbf])
    refine⟨eQ,Units.map πQ₂.toRingHom.toMonoidHom hu₂₁.unit,fun d f hf=>?_⟩
    have h:=congrArg πQ₂ (x2 d f hf)
    rw[map_mul,map_pow] at h
    have xB : ∀g:R,πQ₂ (algebraMap R P₂ g)=algebraMap R Q₂ g:=jF x4
    have xC:eQ (algebraMap R Q₁ (z0 j₁ f))=πQ₂ (toP₂ (z0 j₁ f)):=jF x8 (qM (I j₁) (z0 j₁ f))
    rw[xB] at h;rw[xC];exact h
private lemma ze {Q₁ Q₂:Type u} [CommRing Q₁] [CommRing Q₂]
  [IsLocalRing Q₁] [IsLocalRing Q₂] (e:Q₁≃+* Q₂) {x:Q₁} :
  e x∈mI Q₂↔x∈mI Q₁:=by
 exact⟨fun h1 hu=>h1 (hu.map e.toRingHom),fun h2 hu=>h2 (e.symm_apply_apply x▸hu.map e.symm.toRingHom)⟩
private lemma zr {Q₁ Q₂:Type u} [CommRing Q₁] [CommRing Q₂]
  [IsLocalRing Q₁] [IsLocalRing Q₂] (e:Q₁≃+* Q₂) {x:Q₁} :
  e x∈mI Q₂^2↔x∈mI Q₁^2:=by
 have fwd : ∀{A B:Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
   (f:A≃+* B) {z:A},z∈mI A^2→f z∈mI B^2:=by
  intro A B _ _ _ _ f z hz;rw[sq] at hz ⊢
  exact AA hz
   (fun a ha b hb=>by
    rw[map_mul];exact iU ((ze f).mpr ha)
     ((ze f).mpr hb))
   (fun _ _ h1 h2=>by rw[map_add];exact iA _ h1 h2)
 exact⟨fun h=>by simpa using fwd e.symm h,fwd e⟩
private lemma yM {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {Q₁ Q₂:Type u} [CommRing Q₁] [CommRing Q₂] [IsLocalRing Q₁] [IsLocalRing Q₂]
  (e:Q₁≃+* Q₂) (u:Q₂ˣ) {x₁ y₁:Q₁} {x₂ y₂:Q₂}
  (hx:(u:Q₂)*e x₁=x₂) (hy:(u:Q₂)*e y₁=y₂) :
  ctx.IsGoodLocalPair Q₁ (qM _ x₁) (qM _ y₁)↔ctx.IsGoodLocalPair Q₂ (qM _ x₂) (qM _ y₂):=by
 have x2 : ∀{A B:Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
   (f:A≃+* B) (v:Bˣ) {a₁ b₁:A} {a₂ b₂:B},
   (v:B)*f a₁=a₂→(v:B)*f b₁=b₂ →
   ctx.IsGoodLocalPair A (qM _ a₁) (qM _ b₁) →
   ctx.IsGoodLocalPair B (qM _ a₂) (qM _ b₂):=by
  intro A B _ _ _ _ f v a₁ b₁ a₂ b₂ ha hb hg
  rw[ctx.isGoodLocalPair_def] at hg ⊢
  obtain⟨ha0,hb0,hli⟩:=hg
  have hnot2 : ∀{z:A} {w:B},(v:B)*f z=w→qM (mI A^2) z≠0→qM (mI B^2) w≠0:=fun hzw hz h0=>hz<|Ideal.Quotient.eq_zero_iff_mem.mpr<|(zr f).mp<|by
    have hm:=(mI B^2).mul_mem_left (↑v⁻¹ : B)
     (a3.mp h0)
    rwa[←hzw,←mul_assoc,Units.inv_mul,one_mul] at hm
  refine⟨hnot2 ha ha0,hnot2 hb hb0,fun x' y' hx' hy' hx'm hy'm=>?_⟩
  have x1:a₁∈mI A:=(ze f).mp<|by
   have hm:a₂∈mI B:=by
    have:=(mI B).sub_mem hx'm
     (e6 (by norm_num) (d5.mp hx'))
    simpa using this
   have:=(mI B).mul_mem_left (↑v⁻¹ : B) hm
   rwa[←ha,←mul_assoc,Units.inv_mul,one_mul] at this
  have x0:b₁∈mI A:=(ze f).mp<|by
   have hm:b₂∈mI B:=by
    have:=(mI B).sub_mem hy'm
     (e6 (by norm_num) (d5.mp hy'))
    simpa using this
   have:=(mI B).mul_mem_left (↑v⁻¹ : B) hm
   rwa[←hb,←mul_assoc,Units.inv_mul,one_mul] at this
  have x3:=hli a₁ b₁ rfl rfl x1 x0
  rw[e5] at x3 ⊢
  intro c hc
  rw[Co] at hc
  obtain⟨r₀,hr₀⟩:=An (c 0)
  obtain⟨r₁,hr₁⟩:=An (c 1)
  rw[←hr₀,←hr₁] at hc
  have x7:r₀*x'+r₁*y'∈mI B^2:=(b5 (mI B) ⟨r₀*x'+r₁*y',iA _ (iF _ _ hx'm) (iF _ _ hy'm)⟩).mp hc
  have x6:(v:B)*(r₀*f a₁+r₁*f b₁)∈mI B^2:=by
   have hd1:r₀*(a₂ - x')∈mI B^2:=iF _ r₀ (d5.mp hx'.symm)
   have hd2:r₁*(b₂ - y')∈mI B^2:=iF _ r₁ (d5.mp hy'.symm)
   have:=iA _ x7 (iA _ hd1 hd2)
   convert this using 1;rw[←ha,←hb];ring
  have x4:f (f.symm r₀*a₁+f.symm r₁*b₁)∈mI B^2:=by
   have:=iF _ (↑v⁻¹ : B) x6
   rw[←mul_assoc,Units.inv_mul,one_mul] at this
   simpa[map_add,map_mul] using this
  have x9:=(zr f).mp x4
  have x8:lR A (f.symm r₀) • (mI A).toCotangent ⟨a₁,x1⟩+lR A (f.symm r₁) • (mI A).toCotangent ⟨b₁,x0⟩=0:=(b5 (mI A) ⟨_,iA _
    (iF _ _ x1) (iF _ _ x0)⟩).mpr x9
  have x5:=x3 ![lR A (f.symm r₀),lR A (f.symm r₁)]
   (by rw[Co];exact x8)
  intro i;fin_cases i
  ·change c 0=0;rw[←hr₀]
   have hm:=(lZ _).mp (x5 0)
   exact(lZ r₀).mpr
    (by simpa using (ze f).mpr hm)
  ·change c 1=0;rw[←hr₁]
   have hm:=(lZ _).mp (x5 1)
   exact(lZ r₁).mpr
    (by simpa using (ze f).mpr hm)
 refine⟨x2 e u hx hy,x2 e.symm (Units.map e.symm.toRingHom.toMonoidHom u⁻¹) ?_ ?_⟩
 ·change e.symm (↑u⁻¹)*e.symm x₂=x₁
  rw[←hx,map_mul,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul,e.symm_apply_apply]
 ·change e.symm (↑u⁻¹)*e.symm y₂=y₁
  rw[←hy,map_mul,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul,e.symm_apply_apply]
private noncomputable local instance z1N {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime] :
  HasQuotient (lP q) (Ideal (lP q)) :=
 Submodule.hasQuotient
private noncomputable local instance z1M {k B:Type u} [Field k] [CommRing B]
  [Algebra k B] (q:Ideal B) [q.IsPrime] (J:Ideal (lP q)) :
  Module k (lP q⧸J):=inferInstance
private local instance z1Q {B:Type u} [CommRing B] [IsNoetherianRing B]
  (q:Ideal B) [q.IsPrime]:IsNoetherianRing (lP q) :=
 IsLocalization.isNoetherianRing q.primeCompl (lP q) ‹_›
private local instance z1B {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime]:AddCommGroup (lP q):=inferInstance
private noncomputable local instance z1P {B:Type u} [CommRing B]
  (q:Ideal B) [q.IsPrime] :
  Algebra (lP q) (rF (lP q)):=inferInstance
private noncomputable def z1z (P:Type u) [CommRing P] [IsLocalRing P] {x y:P}
  (hx:x∈mI P) (hy:y∈mI P):Fin 2→cS P :=
 ![(mI P).toCotangent ⟨x,hx⟩,(mI P).toCotangent ⟨y,hy⟩]
private noncomputable def z1u {k:Type u} [Field k]
  {A B:Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  (π:A→ₐ[k] B) (M:Ideal A) (q:Ideal B) [q.IsPrime]
  (hM : ∀g∈M,algebraMap B (lP q) (π g) ∈
   mI (lP q)) :
  (A⧸M^2)→ₗ[k] (lP q⧸mI (lP q)^2) :=
 (Br (M^2)
  ((qA k (mI (lP q)^2)).comp
   ((aT k B (lP q)).comp π))
  (fun g hg=>a3.mpr<|by
   rw[sq] at hg ⊢
   exact AA hg
    (fun a ha b hb=>by
     change algebraMap B _ (π (a*b))∈_
     rw[map_mul,map_mul];exact iU (hM a ha) (hM b hb))
    (fun _ _ h1 h2=>by
     change algebraMap B _ (π (_+_))∈_
     rw[map_add,map_add];exact iA _ h1 h2))).toLinearMap
private noncomputable def zv {k:Type u} [Field k] {n:ℕ}
  (I M:Ideal (MP (Fin n) k)) [M.IsMaximal] (_hIM:I≤M)
  [CN (M.map (qM I))] :
  (MP (Fin n) k⧸M^2)→ₗ[k]
   (lP (M.map (qM I))⧸mI (lP (M.map (qM I)))^2) :=
 z1u (qA k I) M (M.map (qM I)) fun g hg =>
  (A6 _ (M.map (qM I))
   (qM I g)).mpr (iM _ hg)
private lemma zo {k:Type u} [Field k] {n:ℕ}
    (I M:Ideal (MP (Fin n) k)) [M.IsMaximal] (hIM:I≤M)
    [CN (M.map (qM I))] :
    gS (zv I M hIM):=by
  intro q;obtain⟨z,rfl⟩:=qS q
  obtain⟨⟨b,⟨tb,htb⟩⟩,rfl⟩:=Ap (M.map (qM I)).primeCompl z
  dsimp only
  obtain⟨a,rfl⟩:=qS b
  obtain⟨t,rfl⟩:=qS tb
  have htM:t∉M:=fun hm=>htb (iM _ hm)
  have htop:M⊔iS {t} = ⊤:=by
    by_contra hne
    exact htM ((‹M.IsMaximal›.eq_of_le hne le_sup_left).symm▸iW (iB rfl))
  have h1:(1:MP (Fin n) k)∈M⊔iS {t}:=by rw[htop];trivial
  obtain⟨m,hm,s,hs,hms⟩:=C5.mp h1
  obtain⟨v,rfl⟩:=b8.mp hs
  let w:MP (Fin n) k:=2*v - t*v^2
  have hwt:t*w - 1∈M^2:=by
    have hm2:m^2∈M^2:=C9 hm 2
    have:t*w - 1 = -(m^2):=by
      have:m=1 - t*v:=eq_sub_of_add_eq hms
      rw[this];dsimp[w];ring
    rw[this];exact(M^2).neg_mem hm2
  refine⟨qM (M^2) (a*w),?_⟩
  let P:=lP (M.map (qM I))
  have htu:IsUnit (algebraMap (MP (Fin n) k) P t):=jW P ⟨qM I t,htb⟩
  change qM (mI P^2) (algebraMap _ P (a*w))=qM (mI P^2) (jM P (qM I a) ⟨_,htb⟩)
  refine d5.mpr ?_
  have hprod:algebraMap _ P t*(algebraMap _ P (a*w) - jM P (qM I a) ⟨_,htb⟩)=algebraMap _ P (a*(t*w - 1)):=by
    have hmk:algebraMap _ P t*jM P (qM I a) ⟨_,htb⟩=algebraMap _ P a:=jK (M:=(M.map (qM I)).primeCompl) P
        (qM I a) ⟨_,htb⟩
    have haw:algebraMap _ P (a*w)=algebraMap _ P a*algebraMap _ P w:=map_mul _ a w
    have hat:algebraMap _ P (a*(t*w - 1))=algebraMap _ P a*(algebraMap _ P t*algebraMap _ P w - 1):=by
      rw[map_mul,map_sub,map_mul,map_one]
    calc algebraMap _ P t*(algebraMap _ P (a*w) - jM P (qM I a) ⟨_,htb⟩)
        = algebraMap _ P t*(algebraMap _ P a*algebraMap _ P w) - algebraMap _ P t*jM P (qM I a) ⟨_,htb⟩:=by
          exact(congrArg (fun z=>algebraMap _ P t*(z - jM P (qM I a) ⟨_,htb⟩)) haw).trans
            (mul_sub (algebraMap _ P t) (algebraMap _ P a*algebraMap _ P w)
              (jM P (qM I a) ⟨_,htb⟩))
      _=algebraMap _ P (a*(t*w - 1)):=by rw[hmk,hat];ring
  have hmem:algebraMap _ P (a*(t*w - 1))∈mI P^2:=by
    have:qM (mI P^2) (algebraMap _ P (a*(t*w - 1)))=zv I M hIM (qM (M^2) (a*(t*w - 1))):=rfl
    refine a3.mp (this.trans ?_)
    rw[a3.mpr ((M^2).mul_mem_left a hwt),map_zero]
  have x0:=(mI P^2).mul_mem_left (↑htu.unit⁻¹ : P) (hprod.symm▸hmem)
  have hcan:(↑htu.unit⁻¹ : P)*algebraMap _ P t=1:=htu.unit.inv_val
  rwa[←mul_assoc,hcan,one_mul] at x0
private lemma zq {k:Type u} [Field k] {n:ℕ}
  (M:Ideal (MP (Fin n) k)) [M.IsMaximal]
  [CN (M.map (qM (⊥ : Ideal (MP (Fin n) k))))] :
  gB (zv (⊥ : Ideal (MP (Fin n) k)) M bot_le):=by
 refine⟨fun q₁ q₂ h=>?_,zo ⊥ M bot_le⟩
 obtain⟨g₁,rfl⟩:=qS q₁
 obtain⟨g₂,rfl⟩:=qS q₂
 have x3:zv ⊥ M bot_le (qM (M^2) (g₁ - g₂))=0:=by
  rw[RingHom.map_sub,map_sub,h,sub_self]
 let Mbar:=M.map (qM (⊥ : Ideal (MP (Fin n) k)))
 let P:=lP Mbar
 have hm2:algebraMap _ P (g₁ - g₂)∈mI P^2:=a3.mp x3
 have x1 : ∀z∈mI P^2,∃t∉M,∃y∈M^2,algebraMap _ P t*z=algebraMap _ P y:=fun z hz=>by
  rw[sq] at hz
  refine AA hz ?_ ?_
  ·intro z₁ hz₁ z₂ hz₂
   obtain⟨⟨b₁,⟨tb₁,htb₁⟩⟩,rfl⟩:=Ap Mbar.primeCompl z₁
   obtain⟨⟨b₂,⟨tb₂,htb₂⟩⟩,rfl⟩:=Ap Mbar.primeCompl z₂
   dsimp only
   obtain⟨a₁,rfl⟩:=qS b₁
   obtain⟨a₂,rfl⟩:=qS b₂
   obtain⟨t₁,rfl⟩:=qS tb₁
   obtain⟨t₂,rfl⟩:=qS tb₂
   have hcom:Mbar.comap (qM ⊥)=M:=(iC _ qS M).trans
     (by rw[←rK,qK,sup_bot_eq])
   have x2:a₁∈M:=by
    by_contra hna
    have hnu:qM ⊥ a₁∉Mbar:=fun hm=>hna (hcom▸hm)
    exact notMem_maximalIdeal.mpr
     ((i5 P Mbar _ ⟨_,htb₁⟩).mpr hnu) hz₁
   have x4:a₂∈M:=by
    by_contra hna
    have hnu:qM ⊥ a₂∉Mbar:=fun hm=>hna (hcom▸hm)
    exact notMem_maximalIdeal.mpr
     ((i5 P Mbar _ ⟨_,htb₂⟩).mpr hnu) hz₂
   refine⟨t₁*t₂,fun hm=>(‹M.IsMaximal›.isPrime.mem_or_mem hm).elim
    (fun h=>htb₁ (iM _ h)) (fun h=>htb₂ (iM _ h)),
    a₁*a₂, by rw[sq];exact iU x2 x4,?_⟩
   have h1:algebraMap _ P t₁*jM P (qM ⊥ a₁) ⟨_,htb₁⟩=algebraMap _ P a₁:=jK (M:=Mbar.primeCompl) P _ ⟨_,htb₁⟩
   have h2:algebraMap _ P t₂*jM P (qM ⊥ a₂) ⟨_,htb₂⟩=algebraMap _ P a₂:=jK (M:=Mbar.primeCompl) P _ ⟨_,htb₂⟩
   rw[map_mul,map_mul]
   linear_combination (jM P (qM ⊥ a₂) ⟨_,htb₂⟩)*(algebraMap _ P t₂)*h1+(algebraMap _ P a₁)*h2
  ·rintro u v ⟨t₁,ht₁,y₁,hy₁,hu⟩ ⟨t₂,ht₂,y₂,hy₂,hv⟩
   refine⟨t₁*t₂,fun hm=>(‹M.IsMaximal›.isPrime.mem_or_mem hm).elim ht₁ ht₂,t₂*y₁+t₁*y₂,iA _ (iF _ _ hy₁) (iF _ _ hy₂),?_⟩
   simp only[map_mul,map_add]
   linear_combination algebraMap _ P t₂*hu+algebraMap _ P t₁*hv
 obtain⟨t,ht,y,hy,heq⟩:=x1 _ hm2
 rw[←map_mul,←sub_eq_zero,←map_sub] at heq
 obtain⟨⟨sb,hsb⟩,hsz⟩:=(jZ Mbar.primeCompl P
  (qM ⊥ (t*(g₁ - g₂) - y))).mp heq
 obtain⟨s,rfl⟩:=qS sb
 have hsM:s∉M:=fun hm=>hsb (iM _ hm)
 have h0:s*(t*(g₁ - g₂) - y)=0:=CM.mp (a3.mp (by rwa[←map_mul] at hsz))
 have x7:s*t∉M:=fun hm=>(‹M.IsMaximal›.isPrime.mem_or_mem hm).elim hsM ht
 have x0:s*t*(g₁ - g₂)∈M^2:=by
  have:s*t*(g₁ - g₂)=s*y:=by linear_combination h0
  rw[this];exact(M^2).mul_mem_left s hy
 have htop:M⊔iS {s*t} = ⊤:=by
  by_contra hne
  exact x7 ((‹M.IsMaximal›.eq_of_le hne le_sup_left).symm▸iW (iB rfl))
 have x5:(1:MP (Fin n) k)∈M⊔iS {s*t}:=by rw[htop];trivial
 obtain⟨m,hm,z,hz,hmz⟩:=C5.mp x5
 obtain⟨v,rfl⟩:=b8.mp hz
 have x6:1 - (s*t)*(2*v - s*t*v^2)∈M^2:=by
  have:1 - (s*t)*(2*v - s*t*v^2)=m^2:=by
   rw[show m=1 - s*t*v from eq_sub_of_add_eq hmz];ring
  rw[this];exact C9 hm 2
 refine d5.mpr ?_
 have:=(M^2).add_mem ((M^2).mul_mem_right (g₁ - g₂) x6)
  ((M^2).mul_mem_left (2*v - s*t*v^2) x0)
 convert this using 1;ring
private def z8 {k:Type u} [Field k] {n:ℕ}
  (j:Fin (n+1)) (M:Ideal (MP (Fin n) k)):Prop :=
 M.IsMaximal ∧ ∀j':Fin (n+1),j' < j→z0 j (X j')∈M
private lemma z1k {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  {z₁ z₂:Fin (n+1) × Ideal (MP (Fin n) k)}
  (h1:z8 z₁.1 z₁.2) (h2:z8 z₂.1 z₂.2) (hne:z₁≠z₂) :
  ∃(d:ℕ) (a:MP (Fin (n+1)) k),1≤d∧a.IsHomogeneous d∧z0 z₂.1 a∈z₂.2∧z0 z₁.1 a∉z₁.2:=by
 rcases z₁ with ⟨j₁,M₁⟩;rcases z₂ with ⟨j₂,M₂⟩;dsimp at *
 have hM₁:M₁.IsMaximal:=h1.1
 have hM₂:M₂.IsMaximal:=h2.1
 rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
 ·exact⟨1,X j₁,le_rfl,Ct k j₁,h2.2 j₁ hlt,fun hm =>
   hM₁.ne_top (iE M₁ (z1 (k:=k) j₁▸hm) isUnit_one)⟩
 ·have x8:M₁≠M₂:=fun h=>hne (Prod.ext rfl h)
  have hnot : ¬(M₂≤M₁):=fun hle=>x8 (hM₂.eq_of_le hM₁.ne_top hle).symm
  obtain⟨g,hg₂,hg₁⟩:=Set.not_subset.mp hnot
  let d:=max 1 g.totalDegree
  let f:=(z4 (k:=k) n j₁ d).symm
   ⟨g,(@rM (Fin n) k _ _ _).mpr (le_max_right _ _)⟩
  have hfg:z0 j₁ f.1=g:=congrArg CU ((z4 (k:=k) n j₁ d).apply_symm_apply _)
  exact⟨d,f.1,le_max_left _ _,f.2,hfg▸hg₂,hfg▸hg₁⟩
 ·
  let _:Field (MP (Fin n) k⧸M₂):=g5 M₂
  have:mF k (MP (Fin n) k⧸M₂):=ctx.maxIdeal_finite M₂
  let α:MP (Fin n) k⧸M₂:=qM M₂ (z0 j₂ (X j₁))
  let μ:pY k:=minpoly k α
  have hmon:μ.Monic:=minpoly.monic (As α)
  let m:ℕ:=μ.natDegree
  have hm1:1≤m:=minpoly.natDegree_pos (As α)
  let a:MP (Fin (n+1)) k:=∑ t∈sA (m+1),C (μ.coeff t)*X j₁^t*X j₂^(m - t)
  have x3:a.IsHomogeneous m:=IsHomogeneous.sum _ _ _ fun t ht=>by
   have htm:t≤m:=Cc (e4.mp ht)
   have x7:=((isHomogeneous_C (Fin (n+1)) (μ.coeff t)).mul
    ((Ct k j₁).pow t)).mul ((Ct k j₂).pow (m - t))
   have hsum:0+1*t+1*(m - t)=m:=by omega
   rwa[hsum] at x7
  have x6:z0 j₂ a∈M₂:=by
   refine a3.mp ?_
   have:qM M₂ (z0 j₂ a)=pA α μ:=by
    rw[Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self m)]
    simp only[a,map_sum,map_mul,map_pow,z1,one_pow,mul_one]
    exact sC rfl fun t _=>by
     rw[i2];congr 1
     rw[show z0 j₂ (C (μ.coeff t))=algebraMap k _ (μ.coeff t) from(z0 j₂).commutes _];rfl
   rw[this,minpoly.aeval]
  have x4:z0 j₁ a∉M₁:=by
   have x5:z0 j₁ (X j₂)∈M₁:=h1.2 j₂ hgt
   have x1:z0 j₁ a=1 + ∑ t∈sA m,C (μ.coeff t)*(z0 j₁ (X j₂))^(m - t):=by
    dsimp only[a]
    rw[Bi,map_add,map_sum]
    have x0:z0 j₁ (C (μ.coeff m)*X j₁^m*X j₂^(m - m))=1:=by
     rw[Nat.sub_self,pow_zero,mul_one,hmon.coeff_natDegree,map_one,one_mul,map_pow,z1,one_pow]
    rw[x0,add_comm];congr 1
    exact sC rfl fun t _=>by
     simp only[map_mul,map_pow,z1,one_pow,mul_one]
     rw[z0,aeval_C,algebraMap_eq]
   have x2 : ∑ t∈sA m,C (μ.coeff t)*(z0 j₁ (X j₂))^(m - t)∈M₁:=M₁.sum_mem fun t ht=>M₁.mul_mem_left _
     (Ideal.pow_mem_of_mem M₁ x5 _ (by have:=e4.mp ht;omega))
   intro hm
   have h1M:(1:MP (Fin n) k)∈M₁:=by
    have:=M₁.sub_mem hm x2;rwa[x1,add_sub_cancel_right] at this
   exact hM₁.ne_top (iE M₁ h1M isUnit_one)
  exact⟨m,a,hm1,x3,x6,x4⟩
private lemma z0d {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
    (Z:Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
    (hZ : ∀z∈Z,z8 z.1 z.2)
    (hfin : ∀z∈Z,mF k (MP (Fin n) k⧸z.2^2)) :
    ∃d_low:ℕ,1≤d_low ∧ ∀d≥d_low,gS (fun f:Bs (Fin (n+1)) k d =>
        fun z:Z=>qM (z.1.2^2) (z0 z.1.1 f.1)):=by
  have x8 : ∀(z:Z) (z':Z.erase z.1),∃(d':ℕ) (a:MP (Fin (n+1)) k),1≤d'∧a.IsHomogeneous d'∧z0 z'.1.1 a∈z'.1.2∧z0 z.1.1 a∉z.1.2:=fun z z' =>
    z1k ctx (hZ z.1 z.2) (hZ z'.1 (B0 z'.2))
      (Cp.mp z'.2).1.symm
  choose dp ap hap using x8
  let Dz:Z→ℕ:=fun z=>∑ z':Z.erase z.1,2*dp z z'
  let Qz:(z:Z)→MP (Fin (n+1)) k:=fun z=>∏ z':Z.erase z.1,(ap z z')^2
  have x5 : ∀z:Z,(Qz z).IsHomogeneous (Dz z):=fun z=>by
    have : ∀(S:Finset (Z.erase z.1)),(∏ z'∈S,(ap z z')^2).IsHomogeneous (∑ z'∈S,2*dp z z'):=by
      intro S;induction S using BE with
      | empty=>simpa using isHomogeneous_one (Fin (n+1)) k
      | insert x S hx ih =>
        rw[BV hx,Ce hx]
        have hp2:((ap z x)^2).IsHomogeneous (2*dp z x):=by
          simpa only[mul_comm] using (hap z x).2.1.pow 2
        exact hp2.mul ih
    exact this sU
  have x3 : ∀z:Z,z0 z.1.1 (Qz z)∉z.1.2:=fun z=>by
    have hzp:=(hZ z.1 z.2).1.isPrime
    rw[map_prod]
    have : ∀(S:Finset (Z.erase z.1)),(∏ z'∈S,z0 z.1.1 ((ap z z')^2))∉z.1.2:=by
      intro S;induction S using BE with
      | empty=>intro h1;exact hzp.ne_top (iE _ h1 isUnit_one)
      | insert x S hx ih =>
        intro hm;rw[BV hx,map_pow] at hm
        exact(hzp.mem_or_mem hm).elim (fun h2=>(hap z x).2.2.2 (hzp.mem_of_pow_mem 2 h2)) ih
    exact this sU
  have x2 : ∀(z z₀:Z),z≠z₀→z0 z₀.1.1 (Qz z)∈z₀.1.2^2 :=
    fun z z₀ hne=>by
      have x0:z₀.1∈Z.erase z.1:=Cp.mpr ⟨fun h=>hne (eU h.symm),z₀.2⟩
      rw[map_prod,←Bn sU _ (sV (⟨z₀.1,x0⟩:Z.erase z.1)),map_pow]
      refine(z₀.1.2^2).mul_mem_right _ ?_
      have hm0:z0 z₀.1.1 (ap z ⟨z₀.1,x0⟩)∈z₀.1.2:=(hap z ⟨z₀.1,x0⟩).2.2.1
      exact C9 hm0 2
  let d_low:ℕ:=1+Finset.univ.sup fun z:Z =>
    Dz z+mK k (MP (Fin n) k⧸z.1.2^2)
  refine⟨d_low, by omega,fun d hd target=>?_⟩
  have x7 : ∀z:Z,∃u:rD (Fin n) k (d - Dz z),qM (z.1.2^2) (z0 z.1.1 (Qz z)*u.1)=target z:=fun z=>by
    have xb:Dz z+mK k (MP (Fin n) k⧸z.1.2^2)≤Finset.univ.sup fun w:Z =>
          Dz w+mK k (MP (Fin n) k⧸w.1.2^2) :=
      g1 (f:=fun w:Z =>
        Dz w+mK k (MP (Fin n) k⧸w.1.2^2)) (sV z)
    have x6:mK k (MP (Fin n) k⧸z.1.2^2)≤(d - Dz z)+1:=by
      omega
    have htop:z.1.2⊔iS {z0 z.1.1 (Qz z)} = ⊤:=by
      by_contra hne
      exact x3 z (((hZ z.1 z.2).1.eq_of_le hne le_sup_left).symm▸iW (iB rfl))
    have x9:(1:MP (Fin n) k)∈z.1.2⊔iS {z0 z.1.1 (Qz z)}:=by
      rw[htop];trivial
    obtain⟨m,hm,s,hs,hms⟩:=C5.mp x9
    obtain⟨v,rfl⟩:=b8.mp hs
    let x4:=2*v - z0 z.1.1 (Qz z)*v^2
    have xa:z0 z.1.1 (Qz z)*x4 - 1∈z.1.2^2:=by
      have:z0 z.1.1 (Qz z)*x4 - 1 = -(m^2):=by
        have xc:m=1 - z0 z.1.1 (Qz z)*v:=eq_sub_of_add_eq hms
        rw[xc];dsimp[x4];ring
      rw[this];exact(z.1.2^2).neg_mem (C9 hm 2)
    have:mF k (MP (Fin n) k⧸z.1.2^2):=hfin z.1 z.2
    obtain⟨u,hu,hueq⟩:=ctx.restrict_mk_surj (z.1.2^2) x6
      (qM (z.1.2^2) x4*target z)
    refine⟨⟨u,hu⟩,?_⟩
    rw[map_mul,hueq,←mul_assoc,←map_mul,show qM (z.1.2^2) (z0 z.1.1 (Qz z)*x4)=1 from d5.mpr (by simpa using xa),one_mul]
  choose uz huz using x7
  have x1 : ∀z:Z,(Qz z*((z4 (k:=k) n z.1.1 (d - Dz z)).symm (uz z)).1).IsHomogeneous d :=
    fun z=>by
      have hDz:Dz z≤d:=by
        have:=g1 (f:=fun w:Z =>
          Dz w+mK k (MP (Fin n) k⧸w.1.2^2)) (sV z)
        omega
      simpa[Nat.add_sub_cancel' hDz] using (x5 z).mul ((z4 (k:=k) n z.1.1 (d - Dz z)).symm (uz z)).2
  refine⟨⟨∑ z:Z,Qz z*((z4 (k:=k) n z.1.1 (d - Dz z)).symm (uz z)).1,IsHomogeneous.sum _ _ _ fun z _=>x1 z⟩,funext fun z₀=>?_⟩
  simp only[map_sum,map_mul]
  rw[Bt z₀
    (fun z _ hne=>by
      rw[a3.mpr (x2 z z₀ hne),zero_mul])
    (by simp)]
  have hde:z0 z₀.1.1 ((z4 (k:=k) n z₀.1.1 (d - Dz z₀)).symm (uz z₀)).1=(uz z₀).1:=congrArg CU ((z4 (k:=k) n z₀.1.1 (d - Dz z₀)).apply_symm_apply _)
  rw[hde,←map_mul,huz z₀]
private lemma zx {k:Type u} [Field k] [Fintype k]
  {A B:Type*} [AddCommGroup A] [Module k A] [Fintype A]
  [AddCommGroup B] [Module k B] [Fintype B]
  (φ:A→ₗ[k] B) (x1:gS φ) (S:Finset (B × B)) :
  ((Finset.univ.filter fun ab:A × A=>(φ ab.1,φ ab.2)∈S).card:ℝ) / ((fC A:ℝ)^2) =
  (S.card:ℝ) / ((fC B:ℝ)^2):=by
 have x0 : ∀y:B,(Finset.univ.filter fun x:A=>φ x=y).card=fC (CJ φ):=fun y=>by
  obtain⟨x₀,rfl⟩:=x1 y
  refine Cv (fun x hx=>⟨x - x₀,Cb.mpr<|by
    rw[map_sub,(a2.mp hx).2,sub_self]⟩)
   (fun _ _=>sV _)
   (fun _ _ _ _ h=>sub_left_injective (congrArg CU h))
   (fun ⟨z,hz⟩ _=>⟨z+x₀,a2.mpr ⟨sV _, by
    rw[map_add,Cb.mp hz,zero_add]⟩, by simp⟩)
 have hA:fC A=fC B*fC (CJ φ):=by
  have:(sU:Finset A).card = ∑ y:B,(Finset.univ.filter fun x:A=>φ x=y).card:=by
   simp_rw [Finset.card_filter]
   rw[Cw]
   simp
  simpa[x0] using this
 have x2:(Finset.univ.filter fun ab:A × A=>(φ ab.1,φ ab.2)∈S).card=S.card*(fC (CJ φ))^2:=by
  have h1:(Finset.univ.filter fun ab:A × A=>(φ ab.1,φ ab.2)∈S)=S.biUnion fun yz=>(Finset.univ.filter fun x:A=>φ x=yz.1)×ˢ(Finset.univ.filter fun x:A=>φ x=yz.2):=by
   ext ⟨x₁,x₂⟩;simp only[a2,sV,true_and,d0,b6]
   exact⟨fun h=>⟨(φ x₁,φ x₂),h,rfl,rfl⟩,fun ⟨⟨_,_⟩,h,rfl,rfl⟩=>h⟩
  rw[h1,Finset.card_biUnion (fun p₁ _ p₂ _ hne=>d9.mpr fun ab h₁ h₂=>by
   have e1:=(a2.mp (b6.mp h₁).1).2
   have e2:=(a2.mp (b6.mp h₁).2).2
   have f1:=(a2.mp (b6.mp h₂).1).2
   have f2:=(a2.mp (b6.mp h₂).2).2
   exact hne (Prod.ext (e1.symm.trans f1) (e2.symm.trans f2)))]
  simp[BH,x0,sq]
 have hKpos:(0:ℝ) < (fC (CJ φ):ℝ)^2:=by positivity
 rw[x2,hA];push_cast
 rw[mul_pow,mul_div_mul_right _ _ hKpos.ne']
private lemma z1m {ι:Type*} (S:Finset ι) (u:ι→ℝ)
    (h0 : ∀x∈S,0≤u x) (h1 : ∀x∈S,u x≤1) :
    1 - ∑ x∈S,u x ≤ ∏ x∈S,(1 - u x):=by
  induction S using BE with
  | empty=>simp
  | insert a S ha ih =>
    rw[Ce ha,BV ha]
    have hih:=ih (fun x hx=>h0 x (f6 hx))
      (fun x hx=>h1 x (f6 hx))
    have ha0:=h0 a (f5 a S)
    have ha1:=h1 a (f5 a S)
    have hS0:0 ≤ ∑ x∈S,u x:=sG fun x hx =>
      h0 x (f6 hx)
    calc 1 - (u a + ∑ x∈S,u x)
        ≤ (1 - u a)*(1 - ∑ x∈S,u x):=by nlinarith
      _≤(1 - u a) * ∏ x∈S,(1 - u x):=mul_le_mul_of_nonneg_left hih (by linarith)
private lemma z1c {qk:ℕ} (hqk:2≤qk) (C:ℝ) (hC:0≤C) (r₁ r₂:ℕ) : ∑ e∈D1 (r₁+1) (r₂+1),C / (qk:ℝ)^e≤2*C / (qk:ℝ)^(r₁+1):=by
  have hqr:(2:ℝ)≤(qk:ℝ):=by exact_mod_cast hqk
  have hqp:(0:ℝ) < (qk:ℝ):=by linarith
  have x0 : ∀e:ℕ,C / (qk:ℝ)^e≤2*C / (qk:ℝ)^e - 2*C / (qk:ℝ)^(e+1) :=
    fun e=>by
      have hpe:(0:ℝ) < (qk:ℝ)^e:=pow_pos hqp e
      rw[pow_succ,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
      have:(qk:ℝ)⁻¹ ≤ (1:ℝ) / 2:=by
        rw[inv_le_iff_one_le_mul₀ hqp];linarith
      nlinarith [mul_nonneg hC (inv_nonneg.mpr hpe.le)]
  by_cases hle:r₁≤r₂
  · induction r₂,hle using Nat.le_induction with
    | base=>simp;positivity
    | succ m hm ih =>
      have : ∑ e∈D1 (r₁+1) (m+1),C / (qk:ℝ)^e≤2*C / (qk:ℝ)^(r₁+1) - 2*C / (qk:ℝ)^(m+1):=by
        clear ih
        induction m,hm using Nat.le_induction with
        | base=>simp
        | succ t ht iht =>
          rw[Nat.add_right_comm t 1 1 |> fun _=>Finset.sum_Ico_succ_top (by omega:r₁+1≤t+1)]
          linarith [x0 (t+1)]
      rw[Finset.sum_Ico_succ_top (by omega:r₁+1≤m+1)]
      have hpos:0≤2*C / (qk:ℝ)^(m+2):=by positivity
      linarith [x0 (m+1)]
  · rw[Finset.Ico_eq_empty (by omega),Finset.sum_empty];positivity
private lemma z0B {k:Type u} [Field k] [Fintype k]
    (ctx:AllCtx k) {n:ℕ} (hp_ch:(ringChar k).Prime)
    {I:Ideal (MP (Fin n) k)} (ch:ChartData I)
    {p₀:Ideal (MP (Fin n) k)} (x1:p₀.IsPrime) (hIp₀:I≤p₀)
    (x0:ctx.ExactDeg ch.m p₀) {δ:ℝ} (hδ:0 < δ) :
    ∃d₁:ℕ,∀d≥d₁,∀[Fintype (rD (Fin n) k d)],((Finset.univ.filter fun f:rD (Fin n) k d =>
        ∃M:Ideal (MP (Fin n) k),p₀≤M∧M.IsMaximal∧ch.s∉M∧d / (n+1)+1≤mK k (MP (Fin n) k⧸M)∧f.1∈M ∧ ∀l:Fin ch.m,ch.chartNum l f.1∈M).card:ℝ) /
        (fC (rD (Fin n) k d):ℝ) < δ:=by
  let R:=MP (Fin n) k
  let p_ch:=ringChar k
  let B₀:ℚ:=ctx.hdegQ ch.m p₀
  have hB₀:0≤B₀:=ctx.hdegQ_nonneg (ctx.exactDeg_hasDeg x0)
  let K:ℕ:=max (max p_ch (n+1)) (ch.degBound+ch.s.totalDegree+1)
  have hK1:1≤K:=hp_ch.one_le.trans ((le_max_left p_ch (n+1)).trans (le_max_left _ _))
  let C:ℝ:=((ch.m:ℝ)*(nK ch.m:ℝ)+1)*(B₀:ℝ)
  obtain⟨d₁,hd₁⟩:=ctx.exp_decay C (by positivity) ch.m K hK1 hδ
  refine⟨max d₁ 1,fun d hd _=>?_⟩
  let D:ℕ:=3*d+K
  have hK2:ch.degBound+ch.s.totalDegree+1≤K:=le_max_right _ _
  have hfb:=ctx.frob_bound hp_ch (d:=d) (D:=D) (eMin:=d / (n+1)+1)
    ((le_max_right d₁ 1).trans hd) (by omega) ch.coord {p₀}
    (fun q hq=>by rw[Bx.mp hq];exact⟨x1,x0⟩)
    hB₀ (by simp[B₀]) ch.s ch.chartNum
    (fun l h₀ g=>(totalDegree_add _ _).trans<|max_le
      ((ch.hdeg l h₀.1).trans<|by
        have:=(@rM (Fin n) k _ _ _).mp h₀.2;omega)
      ((totalDegree_mul _ _).trans<|by
        have h1:(g.1^ringChar k).totalDegree≤d:=((totalDegree_pow _ _).trans (BD p_ch
            ((@rM (Fin n) k _ _ _).mp g.2))).trans
            ((CD (d - 1) p_ch).trans (Nat.sub_le d 1))
        omega))
    (fun l h₀ g g₀ M ⟨q,hq,hqM⟩=>by
      rw[Bx.mp hq] at hqM
      exact hqM (hIp₀ (ch.hfrob l h₀ g g₀)))
  have x4:(Finset.univ.filter fun f:rD (Fin n) k d =>
      ∃M:Ideal R,p₀≤M∧M.IsMaximal∧ch.s∉M∧d / (n+1)+1≤mK k (R⧸M)∧f.1∈M ∧ ∀l:Fin ch.m,ch.chartNum l f.1∈M) ⊆
      (Finset.univ.filter fun f:rD (Fin n) k d =>
        ∃M:Ideal R,(∃q∈({p₀}:Finset (Ideal R)),q≤M)∧M.IsMaximal∧ch.s∉M∧d / (n+1)+1≤mK k (R⧸M)∧f.1∈M ∧ ∀l:Fin ch.m,ch.chartNum l f.1∈M) :=
    fun f hf=>by
      obtain⟨M,hpM,rest⟩:=(a2.mp hf).2
      exact a2.mpr ⟨sV f,M,⟨p₀,Finset.mem_singleton_self p₀,hpM⟩,rest⟩
  have x2:(0:ℝ)≤(fC (rD (Fin n) k d):ℝ):=nP _
  have x3:(1:ℝ)≤(fC k:ℝ):=by
    have:2≤fC k:=fL
    exact_mod_cast (show 1≤fC k by omega)
  have he1:d / K≤(d - 1) / p_ch+1:=by
    have hKp:p_ch≤K:=(le_max_left _ _).trans (le_max_left _ _)
    calc d / K=((d - 1)+1) / K:=by congr 1;have:=(le_max_right d₁ 1).trans hd;omega
      _≤(d - 1) / K+1:=by
          have h3:=Nat.div_le_div_right (show(d - 1)+1≤(d - 1)+K by omega) (c:=K)
          rwa[Nat.add_div_right _ (by omega)] at h3
      _≤(d - 1) / p_ch+1:=Nat.add_le_add_right (BJ hKp hp_ch.pos) 1
  have he2:d / K≤min (d / p_ch+1) (d / (n+1)+1):=le_min ((BJ ((le_max_left _ _).trans (le_max_left _ _))
        hp_ch.pos).trans (CW _))
      ((BJ ((le_max_right _ _).trans (le_max_left _ _))
        (CQ n)).trans (CW _))
  calc _≤_:=div_le_div_of_nonneg_right (by exact_mod_cast sL x4) x2
    _≤_:=hfb
    _≤C*(D:ℝ)^ch.m*(fC k:ℝ)^(- ((d / K:ℕ):ℤ)):=by
        have h1:=mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ x3 (by omega : -(((d - 1) / p_ch+1:ℕ):ℤ) ≤ -((d / K:ℕ):ℤ)))
          (show 0≤(ch.m:ℝ)*(nK ch.m:ℝ)*(B₀:ℝ)*(D:ℝ)^ch.m by positivity)
        have h2:=mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ x3 (by omega : -((min (d / p_ch+1) (d / (n+1)+1):ℕ):ℤ) ≤ -((d / K:ℕ):ℤ)))
          (show 0≤(B₀:ℝ)*(D:ℝ)^ch.m by positivity)
        dsimp only[C];linarith
    _ < δ:=hd₁ d ((le_max_left _ _).trans hd)
private lemma z16 {k:Type u} [Field k] [Fintype k]
    (ctx:AllCtx k) {n:ℕ} (hp_ch:(ringChar k).Prime)
    {I:Ideal (MP (Fin n) k)} (ch:ChartData I)
    {p₀:Ideal (MP (Fin n) k)} (x7:p₀.IsPrime) (hIp₀:I≤p₀)
    (x9:ctx.ExactDeg ch.m p₀) {δ:ℝ} (hδ:0 < δ) :
    ∃d₂:ℕ,∀d≥d₂,∀[Fintype (rD (Fin n) k d)]
      (f:rD (Fin n) k d),f.1∉p₀ →
      ((Finset.univ.filter fun g:rD (Fin n) k d =>
        ∃(M:Ideal (MP (Fin n) k)) (r₀:Fin ch.m),p₀≤M∧M.IsMaximal∧ch.s∉M∧ch.chartNum r₀ f.1∉M∧d / (n+1)+1≤mK k (MP (Fin n) k⧸M)∧f.1∈M∧g.1∈M ∧ ∀l:Fin ch.m,ch.chartNum r₀ f.1*ch.chartNum l g.1 - ch.chartNum l f.1*ch.chartNum r₀ g.1∈M).card:ℝ) /
        (fC (rD (Fin n) k d):ℝ) < δ:=by
  let R:=MP (Fin n) k
  have hp1:1≤ringChar k:=hp_ch.one_le
  by_cases hm0:ch.m=0
  · refine⟨1,fun d _ _ f _=>?_⟩
    have hemp:(Finset.univ.filter fun g:rD (Fin n) k d =>
        ∃(M:Ideal R) (r₀:Fin ch.m),p₀≤M∧M.IsMaximal∧ch.s∉M∧ch.chartNum r₀ f.1∉M∧d / (n+1)+1≤mK k (R⧸M)∧f.1∈M∧g.1∈M ∧ ∀l:Fin ch.m,ch.chartNum r₀ f.1*ch.chartNum l g.1 - ch.chartNum l f.1*ch.chartNum r₀ g.1∈M) = ∅ :=
      Ai fun _ hg=>by
        obtain⟨_,r₀,_⟩:=(a2.mp hg).2;exact Fin.elim0 (hm0▸r₀)
    rw[hemp,Cd,Nat.cast_zero,zero_div];exact hδ
  · obtain⟨m',hm_eq⟩:=Nat.exists_eq_succ_of_ne_zero hm0
    have hm_eq':ch.m=m'+1:=hm_eq
    have x1:ctx.ExactDeg (m'+1) p₀:=hm_eq'▸x9
    let Bbase:ℚ:=ctx.hdegQ (m'+1) p₀
    have hBb:0≤Bbase:=ctx.hdegQ_nonneg (ctx.exactDeg_hasDeg x1)
    let K:ℕ:=max (max (ringChar k) (n+1)) (2*ch.degBound+ch.s.totalDegree+1)
    have hK1:1≤K:=((le_max_left (ringChar k) (n+1)).trans (le_max_left _ _)).trans' hp1
    let C:ℝ:=((m'+1:ℕ):ℝ)*(((m':ℝ)*(nK m':ℝ)+1)*(Bbase:ℝ))
    obtain⟨d₂,hd₂⟩:=ctx.exp_decay C (by positivity) (m'+1) K hK1 hδ
    refine⟨max d₂ 1,fun d hd _ f hfnot=>?_⟩
    have hd1:1≤d:=(le_max_right d₂ 1).trans hd
    let D:ℕ:=3*d+K
    let Q₀:Finset (Ideal R):=(A5 R (p₀⊔iS {f.1})).toFinset
    have hQ₀ : ∀q∈Q₀,q.IsPrime∧ctx.ExactDeg m' q:=fun q hq =>
      have:p₀.IsPrime:=x7
      ctx.exactDeg_slice_min x1 hfnot ((b3 _).mp hq)
    have x6 : ∑ q∈Q₀,ctx.hdegQ m' q≤(d:ℚ)*Bbase:=by
      have:p₀.IsPrime:=x7
      obtain⟨hJc,hJdeg⟩:=ctx.hasDeg_slice (ctx.exactDeg_hasDeg x1)
        ((@rM (Fin n) k _ _ _).mp f.2) hfnot
      exact(ctx.hdegQ_sum_incomparable hJc Q₀
        (fun q hq=>((b3 _).mp hq).1.1)
        (fun q hq=>((b3 _).mp hq).1.2)
        (fun q₁ h1 q₂ h2 hne hle=>hne<|le_antisymm
          (((b3 _).mp h1).2 ((b3 _).mp h2).1 hle)
          hle)).2.trans hJdeg
    let castFin:Fin (m'+1) ≃ Fin ch.m:=finCongr hm_eq'.symm
    let x8:Fin ch.m→Finset (rD (Fin n) k d):=fun r₀ =>
      Finset.univ.filter fun g=>∃M:Ideal R,(∃q∈Q₀,q≤M)∧M.IsMaximal∧ch.s*ch.chartNum r₀ f.1∉M∧d / (n+1)+1≤mK k (R⧸M)∧g.1∈M ∧ ∀l':Fin m',(ch.chartNum r₀ f.1*ch.chartNum (castFin ((castFin.symm r₀).succAbove l')) g.1 - ch.chartNum (castFin ((castFin.symm r₀).succAbove l')) f.1*ch.chartNum r₀ g.1)∈M
    have xc : ∀r₀:Fin ch.m,((x8 r₀).card:ℝ) / (fC (rD (Fin n) k d):ℝ)≤(((m':ℝ)*(nK m':ℝ)+1)*(Bbase:ℝ))*(D:ℝ)^(m'+1)*(fC k:ℝ)^(- ((d / K:ℕ):ℤ)):=fun r₀=>by
      let sub:Fin m' ↪ Fin ch.m:=(Fin.succAboveEmb (castFin.symm r₀)).trans castFin.toEmbedding
      have xb : ∀l':Fin m',sub l'≠r₀:=fun l' h =>
        Cn (castFin.symm r₀) l' (castFin.injective (by simpa[sub] using h))
      let L:Fin m'→R→ₗ[k] R:=fun l' =>
        (LinearMap.mulLeft k (ch.chartNum r₀ f.1)).comp (ch.chartNum (sub l')) -
        (LinearMap.mulLeft k (ch.chartNum (sub l') f.1)).comp (ch.chartNum r₀)
      have xf:2*ch.degBound+ch.s.totalDegree+1≤K:=le_max_right _ _
      have hfd:f.1.totalDegree≤d:=(@rM (Fin n) k _ _ _).mp f.2
      have hfb:=ctx.frob_bound hp_ch (d:=d) (D:=D) (eMin:=d / (n+1)+1)
        hd1 (by omega) (sub.trans ch.coord) Q₀ hQ₀
        (mul_nonneg (nP d) hBb) x6 (ch.s*ch.chartNum r₀ f.1) L
        (fun l' h₀ g=>(totalDegree_add _ _).trans<|max_le
          ((totalDegree_sub _ _).trans<|max_le
            ((totalDegree_mul _ _).trans<|by
              have:=ch.hdeg r₀ f.1;have:=ch.hdeg (sub l') h₀.1
              have:=(@rM (Fin n) k _ _ _).mp h₀.2;omega)
            ((totalDegree_mul _ _).trans<|by
              have:=ch.hdeg (sub l') f.1;have:=ch.hdeg r₀ h₀.1
              have:=(@rM (Fin n) k _ _ _).mp h₀.2;omega))
          ((totalDegree_mul _ _).trans<|by
            have h1:=(totalDegree_mul ch.s (ch.chartNum r₀ f.1)).trans
              (CG le_rfl (ch.hdeg r₀ f.1))
            have h2:(g.1^ringChar k).totalDegree≤d:=((totalDegree_pow _ _).trans (BD (ringChar k)
                ((@rM (Fin n) k _ _ _).mp g.2))).trans
                ((CD (d - 1) (ringChar k)).trans (Nat.sub_le d 1))
            omega))
        (fun l' h₀ g g₀ M ⟨q,hq,hqM⟩=>by
          have hIM:I≤M:=hIp₀.trans (le_sup_left.trans (((b3 _).mp hq).1.2.trans hqM))
          let x0:Fin ch.m→R:=fun l =>
            if h : ∃a:Fin m',sub a=l then g h.choose else 0
          have xa : ∑ r:Fin ch.m,x0 r^ringChar k*X (ch.coord r) = ∑ a:Fin m',g a^ringChar k*X (ch.coord (sub a)):=by
            have h1 : ∑ r∈Finset.univ.image sub,x0 r^ringChar k*X (ch.coord r) = ∑ a:Fin m',x0 (sub a)^ringChar k*X (ch.coord (sub a)):=Finset.sum_image fun _ _ _ _ h=>sub.injective h
            have h2 : ∑ r∈Finset.univ.image sub,x0 r^ringChar k*X (ch.coord r) = ∑ r:Fin ch.m,x0 r^ringChar k*X (ch.coord r):=Ca (g7 _) fun l _ hnl=>by
                have hne : ¬ ∃a:Fin m',sub a=l:=fun ⟨a,ha⟩ =>
                  hnl (i9.mpr ⟨a,sV a,ha⟩)
                simp[x0,hne,zero_pow hp_ch.ne_zero]
            refine h2.symm.trans (h1.trans (sC rfl fun a _=>?_))
            have hex : ∃b:Fin m',sub b=sub a:=⟨a,rfl⟩
            change (if h : ∃b:Fin m',sub b=sub a then g h.choose else 0)^ringChar k*_=_
            rw[dif_pos hex,sub.injective hex.choose_spec]
          let H:R:=h₀+(∑ a:Fin m',g a^ringChar k*X (ch.coord (sub a)))+g₀^ringChar k
          have hH:H=h₀+(∑ r:Fin ch.m,x0 r^ringChar k*X (ch.coord r))+g₀^ringChar k:=by
            rw[xa]
          have x3:=hIM (ch.hfrob (sub l') h₀ x0 g₀)
          have x2:=hIM (ch.hfrob r₀ h₀ x0 g₀)
          have x5:x0 (sub l')=g l':=by
            have hex : ∃b:Fin m',sub b=sub l':=⟨l',rfl⟩
            change (if h : ∃b:Fin m',sub b=sub l' then g h.choose else 0)=g l'
            rw[dif_pos hex,sub.injective hex.choose_spec]
          have x4:x0 r₀=0:=by
            have hne : ¬ ∃b:Fin m',sub b=r₀:=fun ⟨b,hb⟩=>xb b hb
            exact dif_neg hne
          rw[←hH,x5] at x3
          rw[←hH,x4,zero_pow hp_ch.ne_zero,mul_zero,add_zero] at x2
          have hid:L l' H - (L l' h₀+(ch.s*ch.chartNum r₀ f.1)*g l'^ringChar k)=ch.chartNum r₀ f.1*(ch.chartNum (sub l') H - (ch.chartNum (sub l') h₀+ch.s*g l'^ringChar k)) - ch.chartNum (sub l') f.1*(ch.chartNum r₀ H - ch.chartNum r₀ h₀):=by
            simp only[L,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply];ring
          change L l' H - (L l' h₀+(ch.s*ch.chartNum r₀ f.1)*g l'^ringChar k)∈M
          rw[hid]
          exact M.sub_mem (M.mul_mem_left _ x3) (M.mul_mem_left _ x2))
      have xe:(1:ℝ)≤(fC k:ℝ):=by
        have:2≤fC k:=fL
        exact_mod_cast (show 1≤fC k by omega)
      have he1:d / K≤(d - 1) / ringChar k+1:=by
        have hKp:ringChar k≤K:=(le_max_left _ _).trans (le_max_left _ _)
        calc d / K=((d - 1)+1) / K:=by congr 1;omega
          _≤(d - 1) / K+1:=by
              have h3:=Nat.div_le_div_right (show(d - 1)+1≤(d - 1)+K by omega) (c:=K)
              rwa[Nat.add_div_right _ (by omega)] at h3
          _≤(d - 1) / ringChar k+1:=Nat.add_le_add_right (BJ hKp hp_ch.pos) 1
      have he2:d / K≤min (d / ringChar k+1) (d / (n+1)+1):=le_min ((BJ ((le_max_left _ _).trans (le_max_left _ _))
            hp_ch.pos).trans (CW _))
          ((BJ ((le_max_right _ _).trans (le_max_left _ _))
            (CQ n)).trans (CW _))
      have hdD:(d:ℝ)≤(D:ℝ):=by exact_mod_cast (show d≤D by omega)
      rw[Rat.cast_mul,Rat.cast_natCast] at hfb
      refine hfb.trans ?_
      have h1:=mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ xe (by omega : -(((d - 1) / ringChar k+1:ℕ):ℤ) ≤ -((d / K:ℕ):ℤ)))
        (show 0≤(m':ℝ)*(nK m':ℝ)*((d:ℝ)*(Bbase:ℝ))*(D:ℝ)^m' by
          positivity)
      have h2:=mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ xe (by omega : -((min (d / ringChar k+1) (d / (n+1)+1):ℕ):ℤ) ≤ -((d / K:ℕ):ℤ)))
        (show 0≤((d:ℝ)*(Bbase:ℝ))*(D:ℝ)^m' by positivity)
      have h3:(d:ℝ)*(D:ℝ)^m'≤(D:ℝ)^(m'+1):=by
        rw[pow_succ'];exact mul_le_mul_of_nonneg_right hdD (by positivity)
      have h4:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
        (show 0≤((m':ℝ)*(nK m':ℝ)+1)*(Bbase:ℝ) by positivity))
        (zpow_nonneg (nP (fC k)) (-((d / K:ℕ):ℤ)))
      linarith
    have xd:(Finset.univ.filter fun g:rD (Fin n) k d =>
        ∃(M:Ideal R) (r₀:Fin ch.m),p₀≤M∧M.IsMaximal∧ch.s∉M∧ch.chartNum r₀ f.1∉M∧d / (n+1)+1≤mK k (R⧸M)∧f.1∈M∧g.1∈M ∧ ∀l:Fin ch.m,ch.chartNum r₀ f.1*ch.chartNum l g.1 - ch.chartNum l f.1*ch.chartNum r₀ g.1∈M) ⊆
        Finset.univ.biUnion x8:=fun g hg=>by
      obtain⟨M,r₀,hpM,hMm,hsM,hr₀M,hMe,hfM,hgM,hall⟩:=(a2.mp hg).2
      obtain⟨q,hqm,hqM⟩:=iV (J:=M)
        (sup_le hpM ((Al M).mpr hfM))
      exact d0.mpr ⟨r₀,sV r₀,a2.mpr
        ⟨sV g,M,⟨q,(b3 _).mpr hqm,hqM⟩,hMm,fun hmul=>(hMm.isPrime.mem_or_mem hmul).elim hsM hr₀M,hMe,hgM,fun l'=>hall _⟩⟩
    have hVd_pos:(0:ℝ) < (fC (rD (Fin n) k d):ℝ):=by
      have:Nonempty (rD (Fin n) k d):=⟨0⟩;exact_mod_cast Cg
    calc _≤(∑ r₀:Fin ch.m,((x8 r₀).card:ℝ)) / (fC (rD (Fin n) k d):ℝ):=div_le_div_of_nonneg_right
            (by exact_mod_cast (sL xd).trans sK)
            hVd_pos.le
      _ = ∑ r₀:Fin ch.m,((x8 r₀).card:ℝ) / (fC (rD (Fin n) k d):ℝ):=by
          simp_rw [div_eq_mul_inv,←CA]
      _ ≤ ∑ _r₀:Fin ch.m,(((m':ℝ)*(nK m':ℝ)+1)*(Bbase:ℝ))*(D:ℝ)^(m'+1)*(fC k:ℝ)^(- ((d / K:ℕ):ℤ)):=sN fun r₀ _=>xc r₀
      _=C*(D:ℝ)^(m'+1)*(fC k:ℝ)^(- ((d / K:ℕ):ℤ)):=by
          simp[Ck,hm_eq',C];ring
      _ < δ:=hd₂ d ((le_max_left _ _).trans hd)
private lemma yO {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  (P:Type u) [CommRing P] [IsLocalRing P] (a b:P)
  (h : ¬ctx.IsGoodLocalPair P (qM _ a) (qM _ b)) :
  a∈mI P^2∨b∈mI P^2∨(a∉mI P^2 ∧ ∃(ha:a∈mI P) (hb:b∈mI P),¬LinearIndependent (rF P) (z1z P ha hb)):=by
 by_cases ha2:a∈mI P^2
 ·exact Or.inl ha2
 ·by_cases hb2:b∈mI P^2
  ·exact Or.inr (Or.inl hb2)
  ·refine Or.inr (Or.inr ⟨ha2,?_⟩)
   rw[ctx.isGoodLocalPair_def] at h;push Not at h
   obtain⟨x,y,hxa,hyb,hxm,hym,hnd⟩:=h
    (fun h0=>ha2 (a3.mp h0))
    (fun h0=>hb2 (a3.mp h0))
   have ha:a∈mI P:=by
    simpa using (mI P).add_mem hxm
     (e6 (by norm_num) (d5.mp hxa.symm))
   have hb:b∈mI P:=by
    simpa using (mI P).add_mem hym
     (e6 (by norm_num) (d5.mp hyb.symm))
   refine⟨ha,hb,fun hli=>hnd ?_⟩
   have e1:(mI P).toCotangent ⟨x,hxm⟩=(mI P).toCotangent ⟨a,ha⟩:=by
    rw[←sub_eq_zero,←map_sub,b5];exact d5.mp hxa
   have e2:(mI P).toCotangent ⟨y,hym⟩=(mI P).toCotangent ⟨b,hb⟩:=by
    rw[←sub_eq_zero,←map_sub,b5];exact d5.mp hyb
   rwa[e1,e2]
private lemma z0C {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
    {n:ℕ} {I M:Ideal (MP (Fin n) k)} [M.IsMaximal]
    [Ideal.IsMaximal (M.map (qM I))] (hIM:I≤M)
    (ch:ChartData I) (f g:MP (Fin n) k)
    (hsq : ∀h∈M,algebraMap _ (lP (M.map (qM I))) h ∈
      mI (lP (M.map (qM I)))^2 ↔
      ∀l:Fin ch.m,ch.chartNum l h∈M)
    (hdep : ∀(h₁ h₂:MP (Fin n) k),h₁∈M→h₂∈M → ∀r₀:Fin ch.m,ch.chartNum r₀ h₁∉M→(∃(x0:algebraMap _ (lP (M.map (qM I))) h₁ ∈
            mI (lP (M.map (qM I))))
         (hp₂:algebraMap _ (lP (M.map (qM I))) h₂ ∈
            mI (lP (M.map (qM I)))),
        ¬LinearIndependent (rF (lP (M.map (qM I))))
            (pairCot (lP (M.map (qM I))) x0 hp₂)) →
      ∀l:Fin ch.m,ch.chartNum r₀ h₁*ch.chartNum l h₂ - ch.chartNum l h₁*ch.chartNum r₀ h₂∈M)
    (hnbad : ¬ctx.IsGoodLocalPair (lP (M.map (qM I)))
      (qM _ (algebraMap (MP (Fin n) k) _ f))
      (qM _ (algebraMap (MP (Fin n) k) _ g))) :
    (f∈M ∧ ∀l,ch.chartNum l f∈M)∨(g∈M ∧ ∀l,ch.chartNum l g∈M)∨(f∈M∧g∈M ∧ ∃r₀:Fin ch.m,ch.chartNum r₀ f∉M ∧ ∀l:Fin ch.m,ch.chartNum r₀ f*ch.chartNum l g - ch.chartNum l f*ch.chartNum r₀ g∈M):=by
  let P:=lP (M.map (qM I))
  have hcom:(M.map (qM I)).comap (qM I)=M:=(iC _ qS M).trans
      (by rw[←rK,qK];exact sup_eq_left.mpr hIM)
  have hM : ∀h,algebraMap _ P h∈mI P→h∈M:=fun h hh=>by
    have hm:qM I h∈M.map (qM I):=(A6 P (M.map (qM I))
        (qM I h)).mp hh
    exact hcom▸hm
  rcases yO ctx P (algebraMap _ P f) (algebraMap _ P g) hnbad with
    hf2 | hg2 | ⟨hnf2,hfp,hgp,hnd⟩
  · have hfM:=hM f (e6 (by norm_num) hf2)
    exact Or.inl ⟨hfM,(hsq f hfM).mp hf2⟩
  · have hgM:=hM g (e6 (by norm_num) hg2)
    exact Or.inr (Or.inl ⟨hgM,(hsq g hgM).mp hg2⟩)
  · have hfM:=hM f hfp;have hgM:=hM g hgp
    have ⟨r₀,hr₀⟩ : ∃r₀,ch.chartNum r₀ f∉M:=by
      by_contra hall;push Not at hall;exact hnf2 ((hsq f hfM).mpr hall)
    exact Or.inr (Or.inr ⟨hfM,hgM,r₀,hr₀,hdep f g hfM hgM r₀ hr₀ ⟨hfp,hgp,hnd⟩⟩)
private lemma z15 {α:Type*} [Fintype α] {m:ℕ} {δ ε:ℝ}
  (hV:(0:ℝ) < (fC α:ℝ)) (hδ:0 < δ)
  (x1:4*((m+1:ℕ):ℝ)*δ=ε)
  (Bad:Finset (α × α)) (BadS BadZ:Finset α) (BadRel:Finset (α × α))
  (hcov:Bad⊆(BadS×ˢsU) ∪ (sU×ˢBadS) ∪ (BadZ×ˢsU) ∪ BadRel)
  (hS:(BadS.card:ℝ)≤(m:ℝ)*(δ*(fC α:ℝ)))
  (hZ:(BadZ.card:ℝ)≤(m:ℝ)*(δ*(fC α:ℝ)))
  (hR:(BadRel.card:ℝ)≤(m:ℝ)*(δ*((fC α:ℝ)^2))) :
  (Bad.card:ℝ) / ((fC α:ℝ)^2) < ε:=by
 rw[div_lt_iff₀ (pow_pos hV 2)]
 have hun:(Bad.card:ℝ)≤(BadS.card:ℝ)*(fC α:ℝ)+(fC α:ℝ)*(BadS.card:ℝ)+(BadZ.card:ℝ)*(fC α:ℝ)+(BadRel.card:ℝ):=by
  have h1:=(sL hcov).trans (Bv _ _)
  have h2:=Bv (BadS×ˢ(sU:Finset α) ∪ sU×ˢBadS)
   (BadZ×ˢsU)
  have h3:=Bv (BadS×ˢ(sU:Finset α)) (sU×ˢBadS)
  simp only[BH,e7] at h1 h2 h3
  exact_mod_cast (show Bad.card≤BadS.card*fC α+fC α*BadS.card+BadZ.card*fC α+BadRel.card by omega)
 have x2:(BadS.card:ℝ)*(fC α:ℝ)+(fC α:ℝ)*(BadS.card:ℝ)+(BadZ.card:ℝ)*(fC α:ℝ)+(BadRel.card:ℝ)≤4*(m:ℝ)*δ*((fC α:ℝ)^2):=by
  nlinarith [mul_le_mul_of_nonneg_right hS hV.le,mul_le_mul_of_nonneg_right hZ hV.le]
 have hlt:(m:ℝ) < ((m+1:ℕ):ℝ):=by push_cast;linarith
 have x0:4*(m:ℝ)*δ*((fC α:ℝ)^2) <
   4*((m+1:ℕ):ℝ)*δ*((fC α:ℝ)^2) :=
  mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hδ) (pow_pos hV 2)
 linarith [show 4*((m+1:ℕ):ℝ)*δ*((fC α:ℝ)^2)=ε*((fC α:ℝ)^2) by rw[x1]]
private lemma z00 {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {n d:ℕ} [Fintype (rD (Fin n) k d)] {p:Ideal (MP (Fin n) k)}
  [p.IsPrime] (hn0 : ¬ctx.HasDeg 0 p) {δ:ℝ}
  (hd:((fC k:ℝ)^d)⁻¹ < δ) :
  ((Finset.univ.filter fun f:rD (Fin n) k d=>f.1∈p).card:ℝ) <
   δ*(fC (rD (Fin n) k d):ℝ):=by
 let Vd:=rD (Fin n) k d
 have:mF k Vd:=(ctx.restrict_finite n d).1
 let W:Submodule k Vd:=(p.restrictScalars k).comap Vd.subtype
 have hsum:d+mK k W≤mK k Vd:=by
  have h1:=ctx.quotDim_ge_of_not_zero hn0 d
  rw[ctx.quotDim_def p d] at h1
  change d+1≤mK k (Vd⧸W) at h1
  have h2:mK k (Vd⧸W)+mK k W=mK k Vd:=Submodule.finrank_quotient_add_finrank W
  omega
 have hwc:(Finset.univ.filter fun f:Vd=>f.1∈p).card=fC W:=by
  rw[←Cm];exact BX (Equiv.subtypeEquivRight fun _=>by simp[W])
 have hmul:((fC k:ℝ)^d)*(fC W:ℝ)≤(fC Vd:ℝ):=by
  exact_mod_cast show fC k^d*fC W≤fC Vd by
   rw[Az (K:=k) (V:=W),←pow_add,Az (K:=k) (V:=Vd)]
   exact g4 Cg hsum
 have hV:(0:ℝ) < (fC Vd:ℝ):=by have:Nonempty Vd:=⟨0⟩;positivity
 rw[hwc];exact lt_of_le_of_lt
  (by rw[inv_mul_eq_div,le_div_iff₀ (by positivity)];linarith)
  (mul_lt_mul_of_pos_right hd hV)
private lemma z0h {α:Type*} [Fintype α]
  {N:ℕ} {ε δ:ℝ} (hpos:(0:ℝ) < (fC α:ℝ)) (hδ:0 < δ)
  (hε:4*((N+1:ℕ):ℝ)*δ=ε) (Bad:Finset (α × α))
  (BS BZ:Fin N→Finset α) (P:Fin N→α→Prop) [∀i,DecidablePred (P i)]
  (BR:Fin N→α→Finset α)
  (hBS : ∀i,((BS i).card:ℝ) < δ*(fC α:ℝ))
  (hBZ : ∀i,((BZ i).card:ℝ) < δ*(fC α:ℝ))
  (hBR : ∀i f,P i f→((BR i f).card:ℝ) < δ*(fC α:ℝ))
  (hcov : ∀fg∈Bad,(∃i,fg.1∈BS i)∨(∃i,fg.2∈BS i)∨(∃i,fg.1∈BZ i)∨(∃i,P i fg.1∧fg.2∈BR i fg.1)) :
  (Bad.card:ℝ) / ((fC α:ℝ)^2) < ε:=by
 classical
 let S:=Finset.univ.biUnion BS
 let Z:=Finset.univ.biUnion BZ
 let Rel:Finset (α × α):=Finset.univ.biUnion fun i =>
  (Finset.univ.filter (P i)).biUnion fun f =>
   (BR i f).map ⟨fun g=>(f,g),fun _ _ h=>congrArg D2 h⟩
 have hS:(S.card:ℝ)≤(N:ℝ)*(δ*(fC α:ℝ)):=((CY.mpr sK).trans
   (by push_cast;exact sN fun i _=>(hBS i).le)).trans_eq
   (by rw[Ck,e7,i1,nsmul_eq_mul])
 have hZ:(Z.card:ℝ)≤(N:ℝ)*(δ*(fC α:ℝ)):=((CY.mpr sK).trans
   (by push_cast;exact sN fun i _=>(hBZ i).le)).trans_eq
   (by rw[Ck,e7,i1,nsmul_eq_mul])
 have hR:(Rel.card:ℝ)≤(N:ℝ)*(δ*((fC α:ℝ)^2)):=by
  have h1:(Rel.card:ℝ) ≤ ∑ i:Fin N,∑ f∈Finset.univ.filter (P i),((BR i f).card:ℝ):=by
   refine(CY.mpr sK).trans ?_
   push_cast;refine sN fun i _=>?_
   refine(CY.mpr sK).trans ?_
   push_cast;exact sN fun _ _=>by rw[Finset.card_map]
  refine h1.trans ((sN fun i _=>?_).trans_eq
   (by rw[Ck,e7,i1,nsmul_eq_mul,sq]))
  refine(sN fun f hf=>(hBR i f (a2.mp hf).2).le).trans ?_
  rw[Ck,nsmul_eq_mul]
  exact(mul_le_mul_of_nonneg_right (CY.mpr (BO _))
   (mul_pos hδ hpos).le).trans_eq (by ring)
 refine z15 hpos hδ hε Bad S Z Rel (fun ⟨f,g⟩ h=>?_) hS hZ hR
 rcases hcov (f,g) h with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,hp,hr⟩
 ·exact Bf _ (Bf _ (Bf _
   (b6.mpr ⟨d0.mpr ⟨i,sV i,hi⟩,sV g⟩)))
 ·exact Bf _ (Bf _ (B7 _
   (b6.mpr ⟨sV f,d0.mpr ⟨i,sV i,hi⟩⟩)))
 ·exact Bf _ (B7 _
   (b6.mpr ⟨d0.mpr ⟨i,sV i,hi⟩,sV g⟩))
 ·exact B7 _ (d0.mpr ⟨i,sV i,d0.mpr ⟨f,a2.mpr ⟨sV f,hp⟩,CF.mpr ⟨g,hr,rfl⟩⟩⟩)
private def zD {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (I:Ideal (MP (Fin n) k)) (d:ℕ) (f g:MP (Fin n) k):Prop :=
 ∃(M:Ideal (MP (Fin n) k)),∃(_:M.IsMaximal)
  (_:(M.map (qM I)).IsMaximal),
  I≤M∧d / (n+1) < mK k (MP (Fin n) k⧸M) ∧
  let P:=lP (M.map (qM I))
  ¬ctx.IsGoodLocalPair P
    (qM _ (algebraMap _ P f)) (qM _ (algebraMap _ P g))
private lemma zT {k:Type u} [Field k] [Fintype k]
  (ctx:AllCtx k) {n:ℕ} (_hn:1≤n) (I:Ideal (MP (Fin n) k))
  [aS k (MP (Fin n) k⧸I)] [IsReduced (MP (Fin n) k⧸I)]
  {ε:ℝ} (hε:0 < ε) :
  ∃d₀:ℕ,∀d≥d₀,∀[Fintype (rD (Fin n) k d)],((Finset.univ.filter fun fg:rD (Fin n) k d ×
     rD (Fin n) k d =>
    zD ctx I d fg.1.1 fg.2.1).card:ℝ) /
    ((fC (rD (Fin n) k d):ℝ)^2) < ε:=by
 let R:=MP (Fin n) k
 let p_ch:ℕ:=ringChar k
 obtain⟨_,hp_ch,_⟩:=FiniteField.card k p_ch
 have hp1:1≤p_ch:=hp_ch.one_le
 have x6:2≤fC k:=fL
 have:PerfectField k:=inferInstance
 obtain⟨charts,hcov,hmin_deg,hloc⟩:=ctx.chart_cover I
 let x4:Finset (Ideal R):=(A5 R I).toFinset
 have x0 : ∃pL:List (Fin charts.length × Ideal R),(∀idx (p₀:Ideal R),p₀∈I.minimalPrimes→(charts.get idx).s∉p₀→(idx,p₀)∈pL)∧(∀q∈pL,q.2∈I.minimalPrimes∧(charts.get q.1).s∉q.2):=⟨((sU×ˢx4).filter fun ip:Fin charts.length × Ideal R =>
    (charts.get ip.1).s∉ip.2).toList,
   fun idx p₀ hm hs=>Finset.mem_toList.mpr (a2.mpr
    ⟨b6.mpr ⟨sV idx,(b3 _).mpr hm⟩,hs⟩),
   fun q hq=>by
    obtain⟨hp,hs⟩:=a2.mp (Finset.mem_toList.mp hq)
    exact⟨(b3 _).mp (b6.mp hp).2,hs⟩⟩
 obtain⟨pL,hpL_mem,hpL_of⟩:=x0
 let Np:ℕ:=pL.length+1
 let δ:ℝ:=ε / (4*(Np:ℝ))
 have hδ:0 < δ:=by positivity
 choose d1 hd1 using fun ip:Fin pL.length =>
  let ⟨hm,hs⟩:=hpL_of _ (CR pL ip)
  let ⟨hp,hed⟩:=hmin_deg _ (CR charts (pL.get ip).1) _ hm hs
  z0B ctx hp_ch (charts.get (pL.get ip).1) hp hm.1.2 hed hδ
 choose d2 hd2 using fun ip:Fin pL.length =>
  let ⟨hm,hs⟩:=hpL_of _ (CR pL ip)
  let ⟨hp,hed⟩:=hmin_deg _ (CR charts (pL.get ip).1) _ hm hs
  z16 ctx hp_ch (charts.get (pL.get ip).1) hp hm.1.2 hed hδ
 obtain⟨d3,hd3⟩:=ctx.exp_decay 1 zero_le_one 0 1 le_rfl hδ
 have x1 : ∃d₀:ℕ,(∀ip,d1 ip≤d₀)∧(∀ip,d2 ip≤d₀)∧d3≤d₀∧(∀ip,ctx.HasDeg 0 (pL.get ip).2→(n+1)*mK k (R⧸(pL.get ip).2)+1≤d₀)∧1≤d₀:=by
  let f4:Fin pL.length→ℕ:=fun ip =>
   if ctx.HasDeg 0 (pL.get ip).2 then (n+1)*mK k (R⧸(pL.get ip).2)+1 else 0
  refine⟨max (max (Finset.univ.sup d1) (Finset.univ.sup d2)) (max (max d3 (Finset.univ.sup f4)) 1),fun ip=>(g1 (f:=d1) (sV ip)).trans
    ((le_max_left _ _).trans (le_max_left _ _)),
   fun ip=>(g1 (f:=d2) (sV ip)).trans
    ((le_max_right _ _).trans (le_max_left _ _)),
   ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _),
   fun ip h0=>?_,(le_max_right _ _).trans (le_max_right _ _)⟩
  have hh:=g1 (f:=f4) (sV ip)
  simp only[f4,if_pos h0] at hh
  exact hh.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
 obtain⟨d₀,hd₀1,hd₀2,hd₀3,hd₀4,_⟩:=x1
 refine⟨d₀,fun d hd _=>?_⟩
 let Vd:=rD (Fin n) k d
 have hVd_pos:(0:ℝ) < (fC Vd:ℝ):=by
  have:Nonempty Vd:=⟨0⟩;exact_mod_cast Cg
 have x5:4*((pL.length+1:ℕ):ℝ)≠0:=mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
 refine z0h hVd_pos hδ (mul_div_cancel₀ ε x5) _
  (fun ip=>Finset.univ.filter fun f:Vd =>
   ∃M:Ideal R,(pL.get ip).2≤M∧M.IsMaximal∧(charts.get (pL.get ip).1).s∉M∧d / (n+1)+1≤mK k (R⧸M)∧f.1∈M ∧ ∀l,(charts.get (pL.get ip).1).chartNum l f.1∈M)
  (fun ip=>if ctx.HasDeg 0 (pL.get ip).2 then ∅
   else Finset.univ.filter fun f:Vd=>f.1∈(pL.get ip).2)
  (fun ip (f:Vd)=>f.1∉(pL.get ip).2)
  (fun ip f=>Finset.univ.filter fun g:Vd =>
   ∃(M:Ideal R) (r₀:Fin (charts.get (pL.get ip).1).m),(pL.get ip).2≤M∧M.IsMaximal∧(charts.get (pL.get ip).1).s∉M∧(charts.get (pL.get ip).1).chartNum r₀ f.1∉M∧d / (n+1)+1≤mK k (R⧸M)∧f.1∈M∧g.1∈M ∧ ∀l,(charts.get (pL.get ip).1).chartNum r₀ f.1*(charts.get (pL.get ip).1).chartNum l g.1 - (charts.get (pL.get ip).1).chartNum l f.1*(charts.get (pL.get ip).1).chartNum r₀ g.1∈M)
  (fun ip=>(div_lt_iff₀ hVd_pos).mp (hd1 ip d ((hd₀1 ip).trans hd)))
  (fun ip=>by
   split_ifs with h0
   ·simp;positivity
   ·have:(pL.get ip).2.IsPrime:=(hpL_of _ (CR pL ip)).1.1.1
    have x3:=hd3 d (hd₀3.trans hd)
    simp only[pow_zero,mul_one,one_mul,Nat.div_one,zpow_neg,zpow_natCast] at x3
    exact z00 ctx h0 x3)
  (fun ip f hfp=>(div_lt_iff₀ hVd_pos).mp (hd2 ip d ((hd₀2 ip).trans hd) f hfp))
  (fun ⟨f,g⟩ hfg=>?_)
 obtain⟨M,hMm,hMbm,hIM,hMe,hnbad⟩:=(a2.mp hfg).2
 obtain⟨ch,hchL,hsM⟩:=hcov M hMm.isPrime hIM
 obtain⟨idx,rfl⟩:=List.mem_iff_get.mp hchL
 obtain⟨p₀,hp₀m,hp₀M⟩:=iV (J:=M) hIM
 obtain⟨ip,hip⟩:=List.mem_iff_get.mp (hpL_mem idx p₀ hp₀m fun hsp=>hsM (hp₀M hsp))
 have h1eq:(pL.get ip).1=idx:=congrArg Prod.fst hip
 have h2eq:(pL.get ip).2=p₀:=congrArg D2 hip
 let _:=hMbm
 obtain⟨_,_,_,_,hsq,hdep⟩:=(hloc (charts.get (pL.get ip).1) (CR _ _) M hIM (h1eq.symm▸hsM)).2
 rcases @z0C k _ _ ctx n I M hMm hMbm hIM (charts.get (pL.get ip).1) f.1 g.1
   hsq hdep hnbad with ⟨hfM,hall⟩ | ⟨hgM,hall⟩ | ⟨hfM,hgM,r₀,hr₀,hwr⟩
 ·exact Or.inl ⟨ip,a2.mpr
   ⟨sV f,M,h2eq.symm▸hp₀M,hMm,h1eq.symm▸hsM,C6 hMe,hfM,hall⟩⟩
 ·exact Or.inr (Or.inl ⟨ip,a2.mpr
   ⟨sV g,M,h2eq.symm▸hp₀M,hMm,h1eq.symm▸hsM,C6 hMe,hgM,hall⟩⟩)
 ·by_cases hfp₀:f.1∈(pL.get ip).2
  ·have hn0 : ¬ctx.HasDeg 0 (pL.get ip).2:=fun h0=>by
    have h0':ctx.HasDeg 0 p₀:=h2eq▸h0
    have:p₀.IsPrime:=hp₀m.1.1
    have heq:p₀=M:=(ctx.isMaximal_of_hasDeg_zero h0').eq_of_le hMm.ne_top hp₀M
    have x2:=(hd₀4 ip h0).trans hd
    rw[h2eq,heq] at x2
    nlinarith [Nat.div_add_mod d (n+1),Nat.mod_lt d (CQ n)]
   exact Or.inr (Or.inr (Or.inl ⟨ip, by
    rw[if_neg hn0];exact a2.mpr ⟨sV f,hfp₀⟩⟩))
  ·exact Or.inr (Or.inr (Or.inr ⟨ip,hfp₀,a2.mpr
    ⟨sV g,M,r₀,h2eq.symm▸hp₀M,hMm,h1eq.symm▸hsM,hr₀,C6 hMe,hfM,hgM,hwr⟩⟩))
private noncomputable def z1p {k R B₁ B₂:Type u} [Field k]
    [CommRing R] [Algebra k R] [CommRing B₁] [Algebra k B₁] [CommRing B₂] [Algebra k B₂]
    (π₁:R→ₐ[k] B₁) (x1:gS π₁)
    (π₂:R→ₐ[k] B₂) (x0:gS π₂)
    (K:Ideal R) (hker:rH π₂.toRingHom=rH π₁.toRingHom⊔K)
    (q₁:Ideal B₁) [q₁.IsPrime] (q₂:Ideal B₂) [q₂.IsPrime]
    (hcom:q₁.comap π₁.toRingHom=q₂.comap π₂.toRingHom) :
    lP q₂≃ₐ[k]
      (lP q₁⧸K.map ((algebraMap B₁ (lP q₁)).comp π₁.toRingHom)):=by
  let P:=lP q₁
  let L:=lP q₂
  let KP:=K.map ((algebraMap B₁ P).comp π₁.toRingHom)
  let toPK:R→ₐ[k] P⧸KP:=(qA k KP).comp ((aT k B₁ P).comp π₁)
  have x4 : ∀g∈rH π₂.toRingHom,toPK g=0:=fun g hg=>by
    rw[hker] at hg
    obtain⟨a,ha,b,hb,rfl⟩:=C5.mp hg
    rw[map_add]
    have ha0:toPK a=0:=by
      change qM KP (algebraMap B₁ P (π₁ a))=0
      rw[show π₁ a=0 from ha,map_zero,map_zero]
    rw[ha0,zero_add]
    exact a3.mpr (iM _ hb)
  let f₀:B₂→ₐ[k] P⧸KP :=
    { toFun:=fun b=>toPK (x0 b).choose
      map_one':=by
        have h:toPK ((x0 1).choose - 1)=0:=x4 _ (by
          change π₂ _=0;rw[map_sub,(x0 1).choose_spec,map_one,sub_self])
        rw[map_sub,map_one,sub_eq_zero] at h;exact h
      map_mul':=fun x y=>by
        have h:toPK ((x0 (x*y)).choose - (x0 x).choose*(x0 y).choose)=0:=x4 _ (by
          change π₂ _=0
          rw[map_sub,map_mul,(x0 _).choose_spec,(x0 x).choose_spec,(x0 y).choose_spec,sub_self])
        rw[map_sub,map_mul,sub_eq_zero] at h;exact h
      map_zero':=by
        have h:toPK (x0 0).choose=0:=x4 _ (by
          change π₂ _=0;exact(x0 0).choose_spec)
        exact h
      map_add':=fun x y=>by
        have h:toPK ((x0 (x+y)).choose - ((x0 x).choose+(x0 y).choose))=0:=x4 _ (by
          change π₂ _=0
          rw[map_sub,map_add,(x0 _).choose_spec,(x0 x).choose_spec,(x0 y).choose_spec,sub_self])
        rw[map_sub,map_add,sub_eq_zero] at h;exact h
      commutes':=fun c=>by
        have h:toPK ((x0 (algebraMap k B₂ c)).choose - algebraMap k R c)=0:=x4 _ (by
          change π₂ _=0;rw[map_sub,(x0 _).choose_spec,π₂.commutes,sub_self])
        rw[map_sub,toPK.commutes,sub_eq_zero] at h;exact h}
  have x5 : ∀r:R,f₀ (π₂ r)=toPK r:=fun r =>
    sub_eq_zero.mp<|(map_sub toPK _ r).symm.trans<|x4 _<|by
      change π₂ _=0;rw[map_sub,(x0 _).choose_spec,sub_self]
  have x7 : ∀s:q₂.primeCompl,IsUnit (f₀ s.1):=fun ⟨b,hb⟩=>by
    obtain⟨s,rfl⟩:=x0 b;rw[x5]
    have x9:π₁ s∉q₁:=fun h=>hb (by have:s∈q₂.comap π₂.toRingHom:=hcom▸h;exact this)
    exact(jW P (⟨π₁ s,x9⟩:q₁.primeCompl)).map (qM KP)
  let fwd:L→ₐ[k] P⧸KP :=
    { a7 (g:=f₀.toRingHom) x7 with
      commutes':=fun c=>(jF x7 (algebraMap k B₂ c)).trans (f₀.commutes c)}
  let toL:R→ₐ[k] L:=(aT k B₂ L).comp π₂
  have x3 : ∀g∈rH π₁.toRingHom,toL g=0:=fun g hg=>by
    have:g∈rH π₂.toRingHom:=hker▸Ideal.mem_sup_left hg
    change algebraMap B₂ L (π₂ g)=0;rw[show π₂ g=0 from this,map_zero]
  let g₀:B₁→ₐ[k] L :=
    { toFun:=fun b=>toL (x1 b).choose
      map_one':=sub_eq_zero.mp<|by rw[←map_one toL,←map_sub];exact x3 _ (by
        change π₁ _=0;rw[map_sub,(x1 1).choose_spec,map_one,sub_self])
      map_mul':=fun x y=>sub_eq_zero.mp<|by rw[←map_mul,←map_sub];exact x3 _ (by
        change π₁ _=0
        rw[map_sub,map_mul,(x1 _).choose_spec,(x1 x).choose_spec,(x1 y).choose_spec,sub_self])
      map_zero':=x3 _ (by change π₁ _=0;exact(x1 0).choose_spec)
      map_add':=fun x y=>sub_eq_zero.mp<|by rw[←map_add,←map_sub];exact x3 _ (by
        change π₁ _=0
        rw[map_sub,map_add,(x1 _).choose_spec,(x1 x).choose_spec,(x1 y).choose_spec,sub_self])
      commutes':=fun c=>sub_eq_zero.mp<|by rw[←toL.commutes,←map_sub];exact x3 _ (by
        change π₁ _=0;rw[map_sub,(x1 _).choose_spec,π₁.commutes,sub_self])}
  have x2 : ∀r:R,g₀ (π₁ r)=toL r:=fun r =>
    sub_eq_zero.mp<|(map_sub toL _ r).symm.trans<|x3 _<|by
      change π₁ _=0;rw[map_sub,(x1 _).choose_spec,sub_self]
  have x6 : ∀s:q₁.primeCompl,IsUnit (g₀ s.1):=fun ⟨b,hb⟩=>by
    obtain⟨s,rfl⟩:=x1 b;rw[x2]
    have x8:π₂ s∉q₂:=fun h=>hb (by have:s∈q₁.comap π₁.toRingHom:=hcom.symm▸h;exact this)
    exact jW L (⟨π₂ s,x8⟩:q₂.primeCompl)
  let gP:P→ₐ[k] L :=
    { a7 (g:=g₀.toRingHom) x6 with
      commutes':=fun c=>(jF x6 (algebraMap k B₁ c)).trans (g₀.commutes c)}
  let bwd:P⧸KP→ₐ[k] L:=Br KP gP fun z hz =>
    d8
      (fun _ ⟨r,hr,he⟩=>by
        rw[←he];change a7 x6 (algebraMap B₁ P (π₁ r))=0
        rw[jF];change g₀ (π₁ r)=0;rw[x2]
        have:r∈rH π₂.toRingHom:=hker▸iW hr
        change algebraMap B₂ L (π₂ r)=0;rw[show π₂ r=0 from this,map_zero])
      (map_zero gP) (fun _ _ _ _ h1 h2=>by rw[map_add,h1,h2,add_zero])
      (fun a _ _ h1=>by rw[smul_eq_mul,map_mul,h1,mul_zero]) hz
  refine C8 fwd bwd (D0 fun q=>?_) (D0 fun z=>?_)
  · obtain⟨w,rfl⟩:=qS q
    obtain⟨⟨b,⟨tb,htb⟩⟩,rfl⟩:=Ap q₁.primeCompl w
    obtain⟨a,rfl⟩:=x1 b;obtain⟨t,rfl⟩:=x1 tb
    let tm:q₁.primeCompl:=⟨π₁ t,htb⟩
    have h1:=((jL (M:=q₁.primeCompl) (S:=P)
      x6 (π₁ a) _ tm).mp rfl).symm
    change g₀ (π₁ t)*bwd (qM KP (jM P (π₁ a) tm))=g₀ (π₁ a) at h1
    rw[x2,x2] at h1
    have hf1:=congrArg fwd h1
    have hfa : ∀r:R,fwd (toL r)=toPK r:=fun r =>
      (jF x7 (π₂ r)).trans (x5 r)
    rw[map_mul,hfa,hfa] at hf1
    exact((jW P tm).map (qM KP)).mul_left_cancel
      (hf1.trans (show qM KP (algebraMap B₁ P (π₁ a))=qM KP (algebraMap B₁ P tm.1)*qM KP (jM P (π₁ a) tm) by
        rw[←map_mul];exact congrArg (qM KP)
          (jK (M:=q₁.primeCompl) P (π₁ a) tm).symm))
  · obtain⟨⟨b,⟨tb,htb⟩⟩,rfl⟩:=Ap q₂.primeCompl z
    obtain⟨a,rfl⟩:=x0 b;obtain⟨t,rfl⟩:=x0 tb
    let tm:q₂.primeCompl:=⟨π₂ t,htb⟩
    have h1:=((jL (M:=q₂.primeCompl) (S:=L)
      x7 (π₂ a) _ tm).mp rfl).symm
    change f₀ (π₂ t)*fwd (jM L (π₂ a) tm)=f₀ (π₂ a) at h1
    rw[x5,x5] at h1
    have hb1:=congrArg bwd h1
    have hba : ∀r:R,bwd (toPK r)=toL r:=fun r =>
      (jF x6 (π₁ r)).trans (x2 r)
    rw[map_mul,hba,hba] at hb1
    exact(jW L tm).mul_left_cancel
      (hb1.trans (jK (M:=q₂.primeCompl) L (π₂ a) tm).symm)
private lemma z0n {k:Type u} [Field k] {n:ℕ}
  (J K:Ideal (MP (Fin n) k))
  (m:Ideal (MP (Fin n) k⧸(J⊔K))) [m.IsMaximal] :
  let M:=m.comap (qM (J⊔K))
  ∃(_:M.IsMaximal),J≤M∧K≤M ∧ ∀(_:(M.map (qM J)).IsMaximal),Nonempty (lP m≃ₐ[k]
     (lP (M.map (qM J))⧸K.map (algebraMap (MP (Fin n) k)
       (lP (M.map (qM J)))))):=by
 let R:=MP (Fin n) k
 intro M
 have x0:J⊔K≤M:=fun g hg=>by
  change qM (J⊔K) g∈m
  rw[a3.mpr hg];exact m.zero_mem
 have hMm:M.IsMaximal:=Ah M<|by
  let _:Field ((R⧸(J⊔K))⧸m):=g5 m
  let φ:R⧸M→+* (R⧸(J⊔K))⧸m:=b1 M
   ((qM m).comp (qM (J⊔K)))
   (fun _ h=>a3.mpr h)
  exact(Bm φ ⟨fun q₁ q₂ h=>by
    obtain⟨g₁,rfl⟩:=qS q₁
    obtain⟨g₂,rfl⟩:=qS q₂
    exact d5.mpr (show qM (J⊔K) (g₁ - g₂)∈m from a3.mp (show φ (qM M (g₁ - g₂))=0 by
      rw[RingHom.map_sub,map_sub,h,sub_self])),
   fun q=>by
    obtain⟨b,rfl⟩:=qS q
    obtain⟨g,rfl⟩:=qS b
    exact⟨qM M g,rfl⟩⟩).toMulEquiv.isField (Field.toIsField _)
 refine⟨hMm,le_sup_left.trans x0,le_sup_right.trans x0,fun _ =>
  ⟨z1p (qA k J) qS
   (qA k (J⊔K)) qS K
   (show rH (qM (J⊔K))=rH (qM J)⊔K by
    rw[qK,qK])
   (M.map (qM J)) m
   ((iC _ qS M).trans
    (by rw[←rK,qK];exact sup_eq_left.mpr (le_sup_left.trans x0)))⟩⟩
private lemma zE {k:Type u} [Field k] [Fintype k] [PerfectField k]
  (ctx:AllCtx k) {n:ℕ} (J:Ideal (MP (Fin n) k))
  [aS k (MP (Fin n) k⧸J)] (h:MP (Fin n) k)
  (x0 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],J≤M → ∃(_:(M.map (qM J)).IsMaximal),mE (lP (M.map (qM J)))
     Ω[lP (M.map (qM J))⁄k] ∧
    mF (lP (M.map (qM J)))
     Ω[lP (M.map (qM J))⁄k] ∧
    mF k (rF (lP (M.map (qM J)))) ∧
    algebraMap (MP (Fin n) k) (lP (M.map (qM J))) h ∉
     mI (lP (M.map (qM J)))^2) :
  aS k (MP (Fin n) k⧸(J⊔iS {h})) :=
 ctx.smooth_of_forall_max _ fun m _=>by
  obtain⟨hMm,hJM,_,hIso⟩:=z0n (k:=k) J (iS {h}) m
  obtain⟨hMbm,hfr,hfi,hrf,hnot2⟩:=x0 _ hJM
  obtain⟨iso⟩:=hIso hMbm
  let P:=lP
   ((m.comap (qM (J⊔iS {h}))).map (qM J))
  have:aF k P:=aC k (_⧸J) P
  have hsp:(iS {h}:Ideal _).map (algebraMap _ P)=iS {algebraMap _ P h}:=by rw[CH,BP]
  have:aF k (P⧸iS {algebraMap _ P h}):=ctx.formallySmooth_single P _ hnot2
  exact Am (hsp▸iso).symm
private lemma z0y {k:Type u} [Field k] [Fintype k] [PerfectField k]
  (ctx:AllCtx k) {n:ℕ} (J:Ideal (MP (Fin n) k))
  [aS k (MP (Fin n) k⧸J)] (h₁ h₂:MP (Fin n) k)
  (x0 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],J≤M → ∃(_:(M.map (qM J)).IsMaximal),mE (lP (M.map (qM J)))
     Ω[lP (M.map (qM J))⁄k] ∧
    mF (lP (M.map (qM J)))
     Ω[lP (M.map (qM J))⁄k] ∧
    mF k (rF (lP (M.map (qM J)))) ∧
    ctx.IsGoodLocalPair (lP (M.map (qM J)))
     (qM _ (algebraMap _ _ h₁))
     (qM _ (algebraMap _ _ h₂))) :
  aS k (MP (Fin n) k⧸(J⊔iS {h₁,h₂})) :=
 ctx.smooth_of_forall_max _ fun m _=>by
  obtain⟨hMm,hJM,_,hIso⟩:=z0n (k:=k) J (iS {h₁,h₂}) m
  obtain⟨hMbm,hfr,hfi,hrf,hgood⟩:=x0 _ hJM
  obtain⟨iso⟩:=hIso hMbm
  let P:=lP
   ((m.comap (qM (J⊔iS {h₁,h₂}))).map (qM J))
  have:aF k P:=aC k (_⧸J) P
  obtain⟨_,_,hli⟩:=(ctx.isGoodLocalPair_def P _ _).mp hgood
  have hsp:(iS {h₁,h₂}:Ideal _).map (algebraMap _ P)=iS {algebraMap _ P h₁,algebraMap _ P h₂}:=by
   rw[CH,Set.image_pair]
  have:aF k (P⧸iS {algebraMap _ P h₁,algebraMap _ P h₂}):=ctx.formallySmooth_pair P _ _ (fun ha hb=>hli _ _ rfl rfl ha hb)
  exact Am (hsp▸iso).symm
private lemma z1f {P:Type u} [CommRing P] [IsLocalRing P]
  {a b u v:P} (ha:a∈mI P) (hb:b∈mI P)
  (hli:LinearIndependent (rF P) (z1z P ha hb))
  (hrel:u*b=v*a):u∈mI P:=by
 have x0:lR P (-v) • (mI P).toCotangent ⟨a,ha⟩+lR P u • (mI P).toCotangent ⟨b,hb⟩=0:=(b5 (mI P) ⟨_,iA _
   (iF _ _ ha) (iF _ _ hb)⟩).mpr
   (show -v*a+u*b∈mI P^2 by
    rw[neg_mul,hrel,neg_add_cancel];exact(mI P^2).zero_mem)
 exact(lZ u).mp<|Fintype.linearIndependent_iff.mp hli
  ![lR P (-v),lR P u]
  (by rw[Co];exact x0) 1
private lemma z0P {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  {J M:Ideal (MP (Fin n) k)} [M.IsMaximal]
  [Ideal.IsMaximal (M.map (qM J))]
  {h₁ h₂ u:MP (Fin n) k} (hJM:J≤M) (h1M:h₁∈M) (h2M:h₂∈M) (huM:u∉M)
  (hgood:ctx.IsGoodLocalPair (lP (M.map (qM J)))
   (qM _ (algebraMap _ _ h₁)) (qM _ (algebraMap _ _ h₂))) :
  u*h₂∉J⊔iS {h₁}:=fun hmem=>by
 let P:=lP (M.map (qM J))
 obtain⟨_,_,hli⟩:=(ctx.isGoodLocalPair_def P _ _).mp hgood
 have hfp:algebraMap _ P h₁∈mI P:=(A6 P _ (qM J h₁)).mpr
   (iM _ h1M)
 have hgp:algebraMap _ P h₂∈mI P:=(A6 P _ (qM J h₂)).mpr
   (iM _ h2M)
 obtain⟨a,haI,b,hbF,hab⟩:=C5.mp hmem
 obtain⟨v,rfl⟩:=b8.mp hbF
 have x0:algebraMap _ P u*algebraMap _ P h₂=algebraMap _ P v*algebraMap _ P h₁:=by
  have h:=congrArg (algebraMap _ P) hab
  rw[map_add,map_mul,map_mul] at h
  have ha0:algebraMap _ P a=0:=by
   change algebraMap (_⧸J) P (qM J a)=0
   rw[a3.mpr haI,map_zero]
  rw[ha0,zero_add,mul_comm (algebraMap _ P h₁)] at h;exact h.symm
 have hup:=z1f hfp hgp (hli _ _ rfl rfl hfp hgp) x0
 have hcom:(M.map (qM J)).comap (qM J)=M:=(iC _ qS M).trans
   (by rw[←rK,qK];exact sup_eq_left.mpr hJM)
 have x1:qM J u∈M.map (qM J):=(A6 P (M.map (qM J))
   (qM J u)).mp hup
 exact huM (hcom▸x1)
private lemma z0k {α β:Type*} [DecidableEq β]
    (S:Finset α) (Z:α→Finset β) (f:β→ℝ) (hf : ∀s∈S,∀z∈Z s,0≤f z) :
    ∑ z∈S.biUnion Z,f z ≤ ∑ s∈S,∑ z∈Z s,f z:=by
  induction S using BE with
  | empty=>simp
  | insert a S ha ih =>
    rw[Finset.biUnion_insert,Ce ha]
    have hu:=Finset.sum_union_inter (s₁:=Z a) (s₂:=S.biUnion Z) (f:=f)
    have hnn:0 ≤ ∑ z∈Z a ∩ S.biUnion Z,f z:=sG fun z hz =>
      hf a (f5 a S) z (Finset.mem_inter.mp hz).1
    have hih:=ih (fun s hs=>hf s (f6 hs))
    linarith
private lemma z1H {β:Type*} (Z:Finset β) (f:β→ℝ)
  {M:ℕ} {c:ℝ} (hc:0≤c) (hcard:Z.card≤M) (hf : ∀z∈Z,f z≤c) :
  ∑ z∈Z,f z≤(M:ℝ)*c :=
 (sN hf).trans (by
  rw[Ck,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (CY.mpr hcard) hc)
private lemma z1C {q e m K c:ℕ} (hq:0 < q):((K*q^(m*e):ℕ):ℝ)*((c:ℝ) / ((q^e:ℕ):ℝ)^(m+1))=((c*K:ℕ):ℝ) / (q:ℝ)^e:=by
 have hqp:(0:ℝ) < (q:ℝ):=Nat.cast_pos.mpr hq
 push_cast;rw[←pow_mul,show e*(m+1)=m*e+e by ring,pow_add];field_simp
private lemma z18 {α:Type*} [DecidableEq α] {q Ctot ew:ℕ} (hq:2≤q)
    (canonDeg : ∀e:ℕ,1≤e→Finset α) (canonLe:ℕ→Finset α)
    (P:α→Prop) (deg:α→ℕ)
    (hmD : ∀e he z,z∈canonDeg e he↔P z∧deg z=e)
    (hmL : ∀R z,z∈canonLe R↔P z∧deg z≤R)
    (bp:α→ℝ) (hbp : ∀z,P z→0≤bp z∧bp z < 1)
    (hsum : ∀e (he:1≤e),ew < e → ∑ z∈canonDeg e he,bp z≤(Ctot:ℝ) / (q:ℝ)^e) :
    ∃(r:ℕ) (c₀:ℝ),ew≤r∧0 < c₀∧c₀ ≤ ∏ z∈canonLe r,(1 - bp z)∧2*(Ctot:ℝ) / (q:ℝ)^(r+1) < c₀ / 3:=by
  have h2p : ∀m:ℕ,4*m≤2^(m+2):=fun m=>by
    induction m with
    | zero=>simp
    | succ m ih=>rw[show m+1+2=(m+2)+1 by omega,pow_succ];cases m <;> omega
  let r₀:ℕ:=max ew (Ctot+1)
  have x1:2*(Ctot:ℝ) / (q:ℝ)^(r₀+1)≤1 / 2:=by
    rw[div_le_iff₀ (by positivity)]
    have h2:(4:ℝ)*(Ctot:ℝ)≤(q:ℝ)^(r₀+1):=by
      exact_mod_cast ((h2p Ctot).trans (g4 (by omega)
        (by have:=le_max_right ew (Ctot+1);omega))).trans (BI hq _)
    linarith
  let c₀:ℝ:=(1 / 2) * ∏ z∈canonLe r₀,(1 - bp z)
  have x2:0 < c₀:=mul_pos (by norm_num)<|Finset.prod_pos fun z hz=>by
    have:=(hbp z ((hmL r₀ z).mp hz).1).2;linarith
  obtain⟨x0,hrBig⟩:=exists_nat_gt (2*(Ctot:ℝ) / (c₀ / 3))
  let r:ℕ:=max r₀ x0
  have hrg:r₀≤r:=le_max_left _ _
  refine⟨r,c₀,(le_max_left ew _).trans hrg,x2,?_,?_⟩
  · have x4:canonLe r₀⊆canonLe r:=fun z hz =>
      (hmL r z).mpr ⟨((hmL r₀ z).mp hz).1,((hmL r₀ z).mp hz).2.trans hrg⟩
    rw[←Finset.prod_sdiff x4]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun z hz=>by
      have:=(hbp z ((hmL r₀ z).mp hz).1).2;linarith)
    refine le_trans ?_ (z1m _ bp
      (fun z hz=>(hbp z ((hmL r z).mp (Cs.mp hz).1).1).1)
      (fun z hz=>(hbp z ((hmL r z).mp (Cs.mp hz).1).1).2.le))
    have x3:canonLe r \ canonLe r₀=(D1 (r₀+1) (r+1)).attach.biUnion
        fun e=>canonDeg e.1 (by have:=(CC.mp e.2).1;omega):=by
      ext z;simp only[Cs,hmL,d0,C0,true_and,Subtype.exists,CC]
      exact⟨fun ⟨⟨hc,h1⟩,h2⟩ =>
          have hn : ¬deg z≤r₀:=fun h=>h2 ⟨hc,h⟩
          ⟨_,⟨by omega, by omega⟩,(hmD _ _ z).mpr ⟨hc,rfl⟩⟩,
        fun ⟨e,⟨he1,he2⟩,hz⟩=>by
          obtain⟨hc,hfe⟩:=(hmD e (by omega) z).mp hz
          exact⟨⟨hc, by omega⟩,fun ⟨_,hle⟩=>by omega⟩⟩
    have hsl : ∑ z∈canonLe r \ canonLe r₀,bp z≤1 / 2:=by
      rw[x3,Finset.sum_biUnion fun e₁ _ e₂ _ hne=>d9.mpr fun z h1 h2 =>
        hne (eU (((hmD _ _ z).mp h1).2.symm.trans ((hmD _ _ z).mp h2).2))]
      calc _ ≤ ∑ e∈(D1 (r₀+1) (r+1)).attach,(Ctot:ℝ) / (q:ℝ)^e.1:=sN fun e _=>hsum e.1 (by have:=(CC.mp e.2).1;omega)
              (by have:=(CC.mp e.2).1;omega)
        _ = ∑ e∈D1 (r₀+1) (r+1),(Ctot:ℝ) / (q:ℝ)^e:=C3 _ (fun e=>(Ctot:ℝ) / (q:ℝ)^e)
        _≤2*(Ctot:ℝ) / (q:ℝ)^(r₀+1):=z1c hq _ (nP _) r₀ r
        _≤1 / 2:=x1
    linarith
  · rw[div_lt_iff₀ (by positivity)]
    have h1 : ∀m:ℕ,m < 2^m:=fun m=>by
      induction m with | zero=>simp | succ m ih=>rw[pow_succ];omega
    have h2:(x0:ℝ) < (q:ℝ)^(r+1):=by
      exact_mod_cast ((lt_of_le_of_lt (le_max_right r₀ x0) (Nat.lt_succ_self r)).trans
        (h1 (r+1))).trans_le (BI hq _)
    have h3:2*(Ctot:ℝ) < (c₀ / 3)*(x0:ℝ):=by
      have:=mul_lt_mul_of_pos_left hrBig (show 0 < c₀ / 3 by positivity)
      rwa[mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
private lemma z0Z {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
    {n d r ew Ctot:ℕ} {c₀:ℝ}
    [Fintype (Bs (Fin (n+1)) k d)]
    (x1 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],mF k (MP (Fin n) k⧸M^2)∧Finite (MP (Fin n) k⧸M^2)∧mK k (MP (Fin n) k⧸M^2)=(n+1)*mK k (MP (Fin n) k⧸M))
    (x0 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),(MP (Fin n) k⧸z.2^2) × (MP (Fin n) k⧸z.2^2)→Prop)
    [∀z,DecidablePred (x0 z)]
    (badProb:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ)
    (x2 : ∀(z:Fin (n+1) × Ideal (MP (Fin n) k)),z8 z.1 z.2 → ∀[z.2.IsMaximal] [Fintype (MP (Fin n) k⧸z.2^2)],badProb z=1 - ((Finset.univ.filter (x0 z)).card:ℝ) / ((fC (MP (Fin n) k⧸z.2^2):ℝ)^2))
    (canonDeg : ∀e:ℕ,1≤e→Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
    (hmem_canonDeg : ∀e he z,z∈canonDeg e he↔z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)
    (hr_ew:ew≤r)
    (hdeg_sum : ∀e (he:1≤e),ew < e → ∑ z∈canonDeg e he,badProb z≤(Ctot:ℝ) / (fC k:ℝ)^e)
    (hmed_tail:2*(Ctot:ℝ) / (fC k:ℝ)^(r+1) < c₀ / 3) :
    ((((D1 (r+1) (d / (n+1)+1)).attach.biUnion fun e =>
        canonDeg e.1 (by have:=(CC.mp e.2).1;omega)).biUnion
      (fun z=>Finset.univ.filter fun fg:Bs (Fin (n+1)) k d × Bs (Fin (n+1)) k d =>
        ¬x0 z (qM (z.2^2) (z0 z.1 fg.1.1),qM (z.2^2) (z0 z.1 fg.2.1)))).card:ℝ) /
      ((fC (Bs (Fin (n+1)) k d):ℝ)^2) < c₀ / 3:=by
  classical
  let R:=MP (Fin n) k
  let Ad:=Bs (Fin (n+1)) k d
  have hAd_pos:(0:ℝ) < (fC Ad:ℝ)^2:=by
    have:Nonempty Ad:=⟨0⟩;positivity
  let Zmed:=(D1 (r+1) (d / (n+1)+1)).attach.biUnion fun e =>
    canonDeg e.1 (by have:=(CC.mp e.2).1;omega)
  let BmedZ:(Fin (n+1) × Ideal R)→Finset (Ad × Ad):=fun z =>
    Finset.univ.filter fun fg=>¬x0 z
      (qM (z.2^2) (z0 z.1 fg.1.1),qM (z.2^2) (z0 z.1 fg.2.1))
  have x7 : ∀z∈Zmed,((BmedZ z).card:ℝ) / ((fC Ad:ℝ)^2)=badProb z:=by
    intro z hz
    simp only[Zmed,d0,C0,true_and,Subtype.exists,CC] at hz
    obtain⟨e,⟨he1,he2⟩,hzc⟩:=hz
    obtain⟨hcan,hfe⟩:=(hmem_canonDeg e (by omega) z).mp hzc
    have:z.2.IsMaximal:=hcan.1
    obtain⟨_,hsq_fin,hsq_fr⟩:=x1 z.2
    let _:Fintype (R⧸z.2^2):=@fO _ hsq_fin
    let φz:Ad→ₗ[k] R⧸z.2^2:=(qA k (z.2^2)).toLinearMap.comp
      ((rD (Fin n) k d).subtype.comp (z4 (k:=k) n z.1 d).toLinearMap)
    have x5:gS φz:=fun q=>by
      have hfr:mK k (R⧸z.2^2)≤d+1:=by
        rw[hsq_fr,hfe]
        exact(BD (n+1) (show e≤d / (n+1) by omega)).trans
          ((CD d (n+1)).trans (CW d))
      obtain⟨u,hu,rfl⟩:=ctx.restrict_mk_surj (z.2^2) hfr q
      refine⟨(z4 (k:=k) n z.1 d).symm ⟨u,hu⟩,?_⟩
      change qM (z.2^2) ((z4 n z.1 d ((z4 n z.1 d).symm ⟨u,hu⟩)).1)=_
      rw[LinearEquiv.apply_symm_apply]
    have x4:=zx φz x5 (Finset.univ.filter fun ab=>¬x0 z ab)
    have x6:(BmedZ z).card=(Finset.univ.filter fun fg:Ad × Ad =>
          (φz fg.1,φz fg.2)∈Finset.univ.filter fun ab=>¬x0 z ab).card:=by
      congr 1;ext ⟨f,g⟩;simp only[BmedZ,a2,sV,true_and];rfl
    rw[x6,x4,x2 z hcan]
    have hVp:(0:ℝ) < (fC (R⧸z.2^2):ℝ)^2:=by
      have:Nonempty (R⧸z.2^2):=⟨0⟩;positivity
    have x3:=i3
      (s:=(sU:Finset ((R⧸z.2^2) × (R⧸z.2^2)))) (x0 z)
    rw[Av (s:=sU) (p:=x0 z)] at x3
    rw[e7,C1,←sq] at x3
    have x8:((Finset.univ.filter (x0 z)).card:ℝ)+((Finset.univ.filter fun ab=>¬x0 z ab).card:ℝ)=(fC (R⧸z.2^2):ℝ)^2:=by exact_mod_cast x3
    rw[eq_sub_iff_add_eq,←add_div,div_eq_iff hVp.ne',one_mul];linarith
  calc ((Zmed.biUnion BmedZ).card:ℝ) / ((fC Ad:ℝ)^2)
      ≤ (∑ z∈Zmed,((BmedZ z).card:ℝ)) / ((fC Ad:ℝ)^2):=div_le_div_of_nonneg_right (by exact_mod_cast sK) hAd_pos.le
    _ = ∑ z∈Zmed,badProb z:=by
        rw[div_eq_mul_inv,CA]
        exact sC rfl fun z hz=>by rw[←div_eq_mul_inv,x7 z hz]
    _ = ∑ e∈(D1 (r+1) (d / (n+1)+1)).attach,∑ z∈canonDeg e.1 (by have:=(CC.mp e.2).1;omega),badProb z:=Finset.sum_biUnion fun e₁ _ e₂ _ hne=>d9.mpr fun z h1 h2 =>
          hne (eU (((hmem_canonDeg _ _ z).mp h1).2.symm.trans ((hmem_canonDeg _ _ z).mp h2).2))
    _ ≤ ∑ e∈D1 (r+1) (d / (n+1)+1),(Ctot:ℝ) / (fC k:ℝ)^e:=by
        rw[←Finset.sum_coe_sort _ (fun e=>(Ctot:ℝ) / (fC k:ℝ)^e)]
        exact sN fun e _=>hdeg_sum e.1
          (by have:=(CC.mp e.2).1;omega)
          (by have:=(CC.mp e.2).1;omega)
    _≤2*(Ctot:ℝ) / (fC k:ℝ)^(r+1):=z1c fL (Ctot:ℝ) (nP _) r (d / (n+1))
    _ < c₀ / 3:=hmed_tail
private lemma z0Q {ι:Type*} [Fintype ι] (V:ι→Type*) [∀i,Fintype (V i)]
  (P : ∀i,V i × V i→Prop) [∀i,DecidablePred (P i)] :
  ((Finset.univ.filter fun uv:(∀i,V i) × (∀i,V i)=>∀i,P i (uv.1 i,uv.2 i)).card:ℝ) / ((fC (∀i,V i):ℝ)^2) =
  ∏ i:ι,((Finset.univ.filter (P i)).card:ℝ) / ((fC (V i):ℝ)^2):=by
 classical
 have h1:(Finset.univ.filter fun uv:(∀i,V i) × (∀i,V i) =>
   ∀i,P i (uv.1 i,uv.2 i)).card = ∏ i:ι,(Finset.univ.filter (P i)).card:=by
  let eP:((∀i,V i) × (∀i,V i)) ≃ ∀i,V i × V i:=⟨fun uv i=>(uv.1 i,uv.2 i),fun h=>(fun i=>(h i).1,fun i=>(h i).2),fun _=>rfl,fun _=>rfl⟩
  rw[←Cm,←Fintype.card_piFinset fun i=>Finset.univ.filter (P i),←Cm]
  exact BX (Equiv.subtypeEquiv eP fun _=>by simp[eP,Fintype.mem_piFinset])
 rw[h1,Fintype.card_pi,Nat.cast_prod,Nat.cast_prod,←Finset.prod_pow,Finset.prod_div_distrib]
private lemma z0O {k U ι:Type*} [Field k] [Fintype k] [AddCommGroup U]
  [Module k U] [Fintype U] [Fintype ι] (V:ι→Type*) [∀i,AddCommGroup (V i)]
  [∀i,Module k (V i)] [∀i,Fintype (V i)] (φ : ∀i,U→ₗ[k] V i)
  (P : ∀i,V i × V i→Prop) [∀i,DecidablePred (P i)] (bp:ι→ℝ)
  (hbp : ∀i,bp i=1 - ((Finset.univ.filter (P i)).card:ℝ) / ((fC (V i):ℝ)^2))
  (x0 : ∀t : ∀i,V i,∃u:U,∀i,φ i u=t i) :
  ((Finset.univ.filter fun fg:U × U=>∀i,P i (φ i fg.1,φ i fg.2)).card:ℝ) / ((fC U:ℝ)^2) = ∏ i,(1 - bp i):=by
 have hs:gS (LinearMap.pi φ):=fun t=>let ⟨u,hu⟩:=x0 t;⟨u,funext hu⟩
 have hp:=zx (LinearMap.pi φ) hs
  (Finset.univ.filter fun uv=>∀i,P i (uv.1 i,uv.2 i))
 have hc:((Finset.univ.filter fun fg:U × U=>∀i,P i (φ i fg.1,φ i fg.2)).card:ℝ) / ((fC U:ℝ)^2)=((Finset.univ.filter fun uv:(∀i,V i) × (∀i,V i) =>
    ∀i,P i (uv.1 i,uv.2 i)).card:ℝ) /
   ((fC (∀i,V i):ℝ)^2):=by
  rw[←hp];congr 3;ext ab;simp
 rw[hc,z0Q V P]
 exact Fintype.prod_congr _ _ fun i=>by rw[hbp i,sub_sub_cancel]
private lemma z10 {k U α:Type*} [Field k] [Fintype k] [AddCommGroup U]
  [Module k U] [Fintype U] (S:Finset α) (V:α→Type*) [∀a,AddCommGroup (V a)]
  [∀a,Module k (V a)] [∀a:S,Fintype (V a.1)] (φ : ∀a:S,U→ₗ[k] V a.1)
  (P : ∀a,V a × V a→Prop) [∀a,DecidablePred (P a)] (bp:α→ℝ)
  (hbp : ∀a:S,bp a.1=1 - ((Finset.univ.filter (P a.1)).card:ℝ) / ((fC (V a.1):ℝ)^2))
  (x0 : ∀t : ∀a:S,V a.1,∃u:U,∀a:S,φ a u=t a)
  {c₀:ℝ} (hPr:c₀ ≤ ∏ a∈S,(1 - bp a)) :
  c₀≤((Finset.univ.filter fun fg:U × U=>∀a:S,P a.1 (φ a fg.1,φ a fg.2)).card:ℝ) / ((fC U:ℝ)^2):=by
 rw[z0O (fun a:S=>V a.1) φ (fun a=>P a.1) (fun a=>bp a.1) hbp x0,Finset.prod_coe_sort S (fun a=>1 - bp a)]
 exact hPr
private lemma z0x {α ι:Type*} [Fintype α] [Fintype ι] [Nonempty ι]
  [DecidableEq α] (A B:ι→Finset (α × α)) {ε c:ℝ}
  (hV:(0:ℝ) < (fC α:ℝ)^2)
  (hA : ∀i,((A i).card:ℝ) / ((fC α:ℝ)^2) < ε)
  (hB : ∀i,((B i).card:ℝ) / ((fC α:ℝ)^2) < ε)
  (hε:2*(fC ι:ℝ)*ε=c) :
  (((Finset.univ.biUnion A ∪ Finset.univ.biUnion B).card:ℝ)) / ((fC α:ℝ)^2) < c:=by
 rw[div_lt_iff₀ hV]
 have hu:((Finset.univ.biUnion A ∪ Finset.univ.biUnion B).card:ℝ)≤(∑ i,((A i).card:ℝ)) + ∑ i,((B i).card:ℝ):=by
  exact_mod_cast (Bv _ _).trans
   (CG sK sK)
 have h1 : ∑ i,((A i).card:ℝ) < (fC ι:ℝ)*(ε*(fC α:ℝ)^2):=by
  simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
   fun i _=>(div_lt_iff₀ hV).mp (hA i)
 have h2 : ∑ i,((B i).card:ℝ) < (fC ι:ℝ)*(ε*(fC α:ℝ)^2):=by
  simpa using Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
   fun i _=>(div_lt_iff₀ hV).mp (hB i)
 linarith [show 2*(fC ι:ℝ)*(ε*(fC α:ℝ)^2)=c*(fC α:ℝ)^2 by rw[←mul_assoc,hε]]
private lemma z11 {k:Type u} [Field k] [Fintype k]
  {n d:ℕ} [Fintype (rD (Fin n) k d)]
  [Fintype (Bs (Fin (n+1)) k d)]
  [DecidableEq (Bs (Fin (n+1)) k d)]
  (x0:Ideal (MP (Fin n) k) → rD (Fin n) k d × rD (Fin n) k d→Prop)
  [∀J,DecidablePred (x0 J)]
  (I:Fin (n+1)→Ideal (MP (Fin n) k))
  {ε c:ℝ} (hε:2*((n+1:ℕ):ℝ)*ε=c)
  (hB:((Finset.univ.filter (x0 ⊥)).card:ℝ) / ((fC (rD (Fin n) k d):ℝ)^2) < ε)
  (hX : ∀j,((Finset.univ.filter (x0 (I j))).card:ℝ) / ((fC (rD (Fin n) k d):ℝ)^2) < ε) :
  ∃Bhigh:Finset (Bs (Fin (n+1)) k d ×
    Bs (Fin (n+1)) k d),
   (∀fg j,x0 ⊥ (z4 n j d fg.1,z4 n j d fg.2)→fg∈Bhigh) ∧
   (∀fg j,x0 (I j) (z4 n j d fg.1,z4 n j d fg.2)→fg∈Bhigh) ∧
   (Bhigh.card:ℝ) / ((fC (Bs (Fin (n+1)) k d):ℝ)^2) < c:=by
 let Ad:=Bs (Fin (n+1)) k d
 have hAd:(0:ℝ) < (fC Ad:ℝ)^2:=by have:Nonempty Ad:=⟨0⟩;positivity
 let Bh:Ideal (MP (Fin n) k)→Fin (n+1)→Finset (Ad × Ad):=fun J j =>
  Finset.univ.filter fun fg=>x0 J (z4 n j d fg.1,z4 n j d fg.2)
 have hlt : ∀J j,((Finset.univ.filter (x0 J)).card:ℝ) / ((fC (rD (Fin n) k d):ℝ)^2) < ε→((Bh J j).card:ℝ) / ((fC Ad:ℝ)^2) < ε:=fun J j h=>by
  have hp:=zx (z4 (k:=k) n j d).toLinearMap
   (z4 (k:=k) n j d).surjective (Finset.univ.filter (x0 J))
  have heq:((Bh J j).card:ℝ) / ((fC Ad:ℝ)^2)=((Finset.univ.filter (x0 J)).card:ℝ) / ((fC (rD (Fin n) k d):ℝ)^2):=by
   rw[←hp];congr 3;ext ab;simp[Bh]
  exact heq.trans_lt h
 refine⟨Finset.univ.biUnion (Bh ⊥) ∪ Finset.univ.biUnion fun j=>Bh (I j) j,fun fg j h=>Bf _ (d0.mpr
   ⟨j,sV j,a2.mpr ⟨sV _,h⟩⟩),
  fun fg j h=>B7 _ (d0.mpr
   ⟨j,sV j,a2.mpr ⟨sV _,h⟩⟩),
  z0x (Bh ⊥) (fun j=>Bh (I j) j) hAd (fun j=>hlt ⊥ j hB)
   (fun j=>hlt (I j) j (hX j)) (by rwa[i1])⟩
private lemma z0V {α:Type*} [Fintype α] [DecidableEq α]
  (G A B:Finset α) {c:ℝ}
  (hG:c≤(G.card:ℝ) / (fC α:ℝ))
  (hA:(A.card:ℝ) / (fC α:ℝ) < c / 3)
  (hB:(B.card:ℝ) / (fC α:ℝ) < c / 3)
  (hpos:(0:ℝ) < (fC α:ℝ)) :
  ∃x,x∈G∧x∉A∧x∉B:=by
 have hc:0 < (G \ (A ∪ B)).card:=by
  by_contra h0
  have hemp:G⊆A ∪ B:=Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0))
  have hle:(G.card:ℝ)≤(A.card:ℝ)+(B.card:ℝ):=by
   exact_mod_cast (sL hemp).trans (Bv _ _)
  have h1:=(le_div_iff₀ hpos).mp hG
  have h2:=(div_lt_iff₀ hpos).mp hA
  have h3:=(div_lt_iff₀ hpos).mp hB
  linarith [mul_lt_mul_of_pos_right (show c / 3+c / 3 < c by linarith) hpos]
 obtain⟨x,hx⟩:=Finset.card_pos.mp hc
 obtain⟨h1,h2⟩:=Cs.mp hx
 exact⟨x,h1,fun h=>h2 (Bf _ h),fun h=>h2 (B7 _ h)⟩
private lemma z1e {k U α:Type*} [Field k] [Fintype k] [AddCommGroup U]
  [Module k U] [Fintype U] (S:Finset α) (V:α→Type*) [∀a,AddCommGroup (V a)]
  [∀a,Module k (V a)] (hfin : ∀a∈S,Finite (V a)) (φ : ∀a,U→ₗ[k] V a)
  (P : ∀a,V a × V a→Prop) [∀a,DecidablePred (P a)] (bp:α→ℝ)
  (hbp : ∀a,a∈S → ∀[Fintype (V a)],bp a=1 - ((Finset.univ.filter (P a)).card:ℝ) / ((fC (V a):ℝ)^2))
  (x0 : ∀t : ∀a:S,V a.1,∃u:U,∀a:S,φ a.1 u=t a)
  {c₀:ℝ} (hPr:c₀ ≤ ∏ a∈S,(1 - bp a)) :
  ∃Gl:Finset (U × U),(∀fg∈Gl,∀a∈S,P a (φ a fg.1,φ a fg.2))∧c₀≤(Gl.card:ℝ) / ((fC U:ℝ)^2):=by
 classical
 let _ : ∀a:S,Fintype (V a.1):=fun a=>@fO _ (hfin a.1 a.2)
 exact⟨Finset.univ.filter fun fg:U × U=>∀a:S,P a.1 (φ a.1 fg.1,φ a.1 fg.2),fun _ h a ha=>(a2.mp h).2 ⟨a,ha⟩,z10 S V (fun a=>φ a.1) P bp (fun a=>hbp a.1 a.2) x0 hPr⟩
private lemma z1j {α:Type*} (D : ∀e:ℕ,1≤e→Finset α)
  (P:α→Prop) (deg:α→ℕ) (hpos : ∀z,P z→1≤deg z)
  (hD : ∀e he z,z∈D e he↔P z∧deg z=e) :
  ∃L:ℕ→Finset α,∀r z,z∈L r↔P z∧deg z≤r :=
 ⟨fun r=>(D1 1 (r+1)).attach.biUnion fun e=>D e.1 (CC.mp e.2).1,fun r z=>by
  simp only[d0,C0,true_and,Subtype.exists,CC]
  exact⟨fun ⟨_,_,hz⟩=>let ⟨hc,hf⟩:=(hD _ _ z).mp hz;⟨hc, by omega⟩,fun ⟨hc,hle⟩=>⟨_,⟨hpos z hc, by omega⟩,(hD _ (hpos z hc) z).mpr ⟨hc,rfl⟩⟩⟩⟩
private lemma z1d {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n d r ew Ctot:ℕ}
  {c₀:ℝ} [Fintype (Bs (Fin (n+1)) k d)]
  (x1 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],mF k (MP (Fin n) k⧸M^2)∧Finite (MP (Fin n) k⧸M^2)∧mK k (MP (Fin n) k⧸M^2)=(n+1)*mK k (MP (Fin n) k⧸M))
  (x0 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),(MP (Fin n) k⧸z.2^2) × (MP (Fin n) k⧸z.2^2)→Prop)
  [∀z,DecidablePred (x0 z)]
  (badProb:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ)
  (x2 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2 → ∀[z.2.IsMaximal]
   [Fintype (MP (Fin n) k⧸z.2^2)],
   badProb z=1 - ((Finset.univ.filter (x0 z)).card:ℝ) / ((fC (MP (Fin n) k⧸z.2^2):ℝ)^2))
  (canonDeg : ∀e:ℕ,1≤e→Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
  (hmem_canonDeg : ∀e he z,z∈canonDeg e he↔z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)
  (hr_ew:ew≤r)
  (hdeg_sum : ∀e (he:1≤e),ew < e → ∑ z∈canonDeg e he,badProb z≤(Ctot:ℝ) / (fC k:ℝ)^e)
  (hmed_tail:2*(Ctot:ℝ) / (fC k:ℝ)^(r+1) < c₀ / 3) :
  ∃Bmed:Finset (Bs (Fin (n+1)) k d ×
    Bs (Fin (n+1)) k d),
   (∀fg z e (he:1≤e),r+1≤e→e≤d / (n+1)→z∈canonDeg e he → ¬x0 z (qM (z.2^2) (z0 z.1 fg.1.1),qM (z.2^2) (z0 z.1 fg.2.1))→fg∈Bmed) ∧
   (Bmed.card:ℝ) / ((fC (Bs (Fin (n+1)) k d):ℝ)^2) < c₀ / 3:=by
 classical
 exact⟨_,fun fg z e _ h1 h2 hzc hng=>d0.mpr ⟨z,d0.mpr
   ⟨⟨e,CC.mpr ⟨h1,g3 h2⟩⟩,C0 _ _,hzc⟩,
   a2.mpr ⟨sV _,hng⟩⟩,
  z0Z ctx x1 x0 badProb x2 canonDeg hmem_canonDeg
   hr_ew hdeg_sum hmed_tail⟩
private lemma z0Y {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
    {n r ew Ctot d:ℕ} {c₀:ℝ}
    (I:Fin (n+1)→Ideal (MP (Fin n) k))
    (x1 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],mF k (MP (Fin n) k⧸M^2)∧Finite (MP (Fin n) k⧸M^2)∧mK k (MP (Fin n) k⧸M^2)=(n+1)*mK k (MP (Fin n) k⧸M))
    (x0 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),(MP (Fin n) k⧸z.2^2) × (MP (Fin n) k⧸z.2^2)→Prop)
    [∀z,DecidablePred (x0 z)]
    (badProb:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ)
    (x2 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2 → ∀[z.2.IsMaximal] [Fintype (MP (Fin n) k⧸z.2^2)],badProb z=1 - ((Finset.univ.filter (x0 z)).card:ℝ) / ((fC (MP (Fin n) k⧸z.2^2):ℝ)^2))
    (canonDeg : ∀e:ℕ,1≤e→Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
    (hmem_canonDeg : ∀e he z,z∈canonDeg e he↔z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)
    (canonLe:Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
    (hmem_canonLe : ∀z,z∈canonLe↔z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)≤r)
    (hr_ew:ew≤r)
    (hdeg_sum : ∀e (he:1≤e),ew < e → ∑ z∈canonDeg e he,badProb z≤(Ctot:ℝ) / (fC k:ℝ)^e)
    (hPr_ge:c₀ ≤ ∏ z∈canonLe,(1 - badProb z))
    (hmed_tail:2*(Ctot:ℝ) / (fC k:ℝ)^(r+1) < c₀ / 3)
    (x3 : ∀t : ∀z:canonLe,MP (Fin n) k⧸z.1.2^2,∃f:MP (Fin (n+1)) k,f∈Bs (Fin (n+1)) k d ∧ ∀z:canonLe,qM (z.1.2^2) (z0 z.1.1 f)=t z)
    (hB : ∀[Fintype (rD (Fin n) k d)],((Finset.univ.filter fun fg:rD (Fin n) k d ×
          rD (Fin n) k d =>
        zD ctx ⊥ d fg.1.1 fg.2.1).card:ℝ) /
        ((fC (rD (Fin n) k d):ℝ)^2) <
      (c₀ / 3) / (2*((n+1:ℕ):ℝ)))
    (hX : ∀j [Fintype (rD (Fin n) k d)],((Finset.univ.filter fun fg:rD (Fin n) k d ×
          rD (Fin n) k d =>
        zD ctx (I j) d fg.1.1 fg.2.1).card:ℝ) /
        ((fC (rD (Fin n) k d):ℝ)^2) <
      (c₀ / 3) / (2*((n+1:ℕ):ℝ))) :
    ∃f g:Bs (Fin (n+1)) k d,(∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2→mK k (MP (Fin n) k⧸z.2)≤d / (n+1)→x0 z (qM (z.2^2) (z0 z.1 f.1),qM (z.2^2) (z0 z.1 g.1)))∧(∀j,¬zD ctx ⊥ d (z0 j f.1) (z0 j g.1))∧(∀j,¬zD ctx (I j) d (z0 j f.1) (z0 j g.1)):=by
  classical
  let R:=MP (Fin n) k
  let Ad:=Bs (Fin (n+1)) k d
  obtain⟨_⟩:Nonempty (Fintype (rD (Fin n) k d)):=⟨@fO _ (ctx.restrict_finite n d).2⟩
  obtain⟨_⟩:Nonempty (Fintype Ad):=⟨@fO _ (Finite.of_equiv _ (z4 (k:=k) n 0 d).symm.toEquiv)⟩
  have hAd_pos:(0:ℝ) < (fC Ad:ℝ)^2:=by have:Nonempty Ad:=⟨0⟩;positivity
  obtain⟨Gl,hGl_mem,hGl_ge⟩:=@z1e k Ad _ _ ‹_› _ _ ‹_› canonLe
    (fun z=>R⧸z.2^2) (fun z=>(Ideal.Quotient.commRing (z.2^2)).toAddCommGroup)
    (fun _=>inferInstance)
    (fun z hz=>by have:=((hmem_canonLe z).mp hz).1.1;exact(x1 z.2).2.1)
    (fun z=>(qA k (z.2^2)).toLinearMap.comp
      ((z0 z.1).toLinearMap.comp Ad.subtype))
    x0 _ badProb
    (fun z hz _=>by have hc:=((hmem_canonLe z).mp hz).1;have:=hc.1;exact x2 z hc)
    (fun t=>let ⟨f,hf,hft⟩:=x3 t;⟨⟨f,hf⟩,hft⟩) _ hPr_ge
  obtain⟨Bmed,hBmed_mem,hmed_lt⟩:=z1d ctx (d:=d) x1 x0 badProb x2
    canonDeg hmem_canonDeg hr_ew hdeg_sum hmed_tail
  obtain⟨Bhigh,hBh_bot,hBh_X,hhigh_lt⟩:=z11
    (fun J (fg:rD (Fin n) k d × rD (Fin n) k d) =>
      zD ctx J d fg.1.1 fg.2.1) I
    (mul_div_cancel₀ (c₀ / 3) (mul_ne_zero (by norm_num)
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))))
    (by have h:=hB;rwa[Av] at h)
    (fun j=>by have h:=hX j;rwa[Av] at h)
  have hcd_sq:(fC (Ad × Ad):ℝ)=(fC Ad:ℝ)^2:=by
    rw[C1,CT,sq]
  obtain⟨⟨f,g⟩,hlow,hnm,hnh⟩:=z0V Gl Bmed Bhigh
    (hcd_sq.symm▸hGl_ge) (hcd_sq.symm▸hmed_lt) (hcd_sq.symm▸hhigh_lt)
    (hcd_sq.symm▸hAd_pos)
  refine⟨f,g,fun z hcan hle=>?_,fun j h=>hnh (hBh_bot (f,g) j h),fun j h=>hnh (hBh_X (f,g) j h)⟩
  by_cases hlr:mK k (R⧸z.2)≤r
  · exact hGl_mem (f,g) hlow z ((hmem_canonLe z).mpr ⟨hcan,hlr⟩)
  · by_contra hng;apply hnm
    have:z.2.IsMaximal:=hcan.1
    have:mF k (R⧸z.2):=ctx.maxIdeal_finite z.2
    have:Nontrivial (R⧸z.2):=g8.mpr hcan.1.ne_top
    have h1:1≤mK k (R⧸z.2):=BW
    exact hBmed_mem (f,g) z _ h1 (by omega) hle ((hmem_canonDeg _ h1 z).mpr ⟨hcan,rfl⟩) hng
private lemma z03 {k:Type u} [Field k] [Fintype k]
  (ctx:AllCtx k) {n:ℕ} (hn:2≤n)
  (I:Fin (n+1)→Ideal (MP (Fin n) k))
  (x4 : ∀j,aS k (MP (Fin n) k⧸I j))
  (x6 : ∀j,IsReduced (MP (Fin n) k⧸I j))
  [aS k (MP (Fin n) k⧸(⊥ : Ideal (MP (Fin n) k)))]
  [IsReduced (MP (Fin n) k⧸(⊥ : Ideal (MP (Fin n) k)))]
  (x2 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],mF k (MP (Fin n) k⧸M^2)∧Finite (MP (Fin n) k⧸M^2)∧mK k (MP (Fin n) k⧸M^2)=(n+1)*mK k (MP (Fin n) k⧸M))
  (x0 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),(MP (Fin n) k⧸z.2^2) × (MP (Fin n) k⧸z.2^2)→Prop)
  [∀z,DecidablePred (x0 z)]
  (badProb:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ)
  (x3 : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2 → ∀[z.2.IsMaximal] [Fintype (MP (Fin n) k⧸z.2^2)],badProb z=1 - ((Finset.univ.filter (x0 z)).card:ℝ) / ((fC (MP (Fin n) k⧸z.2^2):ℝ)^2))
  (x1 : ∀z,z8 z.1 z.2→0≤badProb z∧badProb z < 1)
  (canonDeg : ∀e:ℕ,1≤e→Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
  (hmem_canonDeg : ∀e he z,z∈canonDeg e he↔z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)
  (ew Ctot:ℕ)
  (hdeg_sum : ∀e (he:1≤e),ew < e → ∑ z∈canonDeg e he,badProb z≤(Ctot:ℝ) / (fC k:ℝ)^e) :
  ∃(d:ℕ) (f g:Bs (Fin (n+1)) k d),1≤d∧ew≤d / (n+1)∧(∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2→mK k (MP (Fin n) k⧸z.2)≤d / (n+1)→x0 z (qM (z.2^2) (z0 z.1 f.1),qM (z.2^2) (z0 z.1 g.1)))∧(∀j,¬zD ctx ⊥ d (z0 j f.1) (z0 j g.1))∧(∀j,¬zD ctx (I j) d (z0 j f.1) (z0 j g.1)):=by
 classical
 let R:=MP (Fin n) k
 obtain⟨canonLe,hmem_canonLe⟩:=z1j canonDeg (fun z=>z8 z.1 z.2)
  (fun z=>mK k (R⧸z.2))
  (fun z hc=>by
   have:z.2.IsMaximal:=hc.1;have:=ctx.maxIdeal_finite z.2
   have:=g8.mpr hc.1.ne_top;exact BW)
  hmem_canonDeg
 obtain⟨r,c₀,hr_ew,hc₀_pos,hPr_ge,hmed_tail⟩:=z18 fL
  canonDeg canonLe (fun z=>z8 z.1 z.2) (fun z=>mK k (R⧸z.2))
  hmem_canonDeg hmem_canonLe badProb x1 hdeg_sum
 obtain⟨d_low,hd_low1,hjet_surj⟩:=z0d ctx (canonLe r)
  (fun z hz=>((hmem_canonLe r z).mp hz).1)
  (fun z hz=>by have:=((hmem_canonLe r z).mp hz).1.1;exact(x2 z.2).1)
 have x5:0 < (c₀ / 3) / (2*((n+1:ℕ):ℝ)):=by positivity
 obtain⟨d_hB,hd_hB⟩:=zT ctx (by omega) (⊥ : Ideal R) x5
 choose d_hX hd_hX using fun j:Fin (n+1) =>
  let _:=x4 j;let _:=x6 j
  zT ctx (by omega) (I j) x5
 obtain⟨d,hdl,hdb,hdx,hde⟩ : ∃d,d_low≤d∧d_hB≤d∧(∀j,d_hX j≤d)∧(n+1)*ew≤d:=⟨max (max d_low d_hB) (max (Finset.univ.sup d_hX) ((n+1)*ew)),(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),fun j=>((g1 (f:=d_hX) (sV j)).trans (le_max_left _ _)).trans
    (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
 obtain⟨f,g,h1,h2,h3⟩:=z0Y ctx I x2 x0 badProb x3
  canonDeg hmem_canonDeg (canonLe r) (hmem_canonLe r) hr_ew hdeg_sum hPr_ge hmed_tail
  (fun t=>let ⟨f,hft⟩:=hjet_surj d hdl t;⟨f.1,f.2,congrFun hft⟩)
  (hd_hB d hdb) (fun j=>hd_hX j d (hdx j))
 exact⟨d,f,g,hd_low1.trans hdl,(Nat.le_div_iff_mul_le (CQ n)).mpr (by rwa[mul_comm]),h1,h2,h3⟩
private lemma z06 {k:Type u} [Field k] {n:ℕ} (hn:1≤n)
    (I0:Ideal (MP (Fin n) k)) (x3:I0 = ⊤ ∨ I0.IsMaximal) :
    ∃(Mw:Ideal (MP (Fin n) k)) (aw bw:MP (Fin n) k⧸Mw^2),z8 (0:Fin (n+1)) Mw ∧ ¬I0≤Mw∧aw≠0∧bw≠0∧(∀x,qM (Mw^2) x=aw→x∈Mw)∧(∀y,qM (Mw^2) y=bw→y∉Mw):=by
  let R:=MP (Fin n) k
  let x1:(Fin n→k)→Ideal R:=fun x=>rH (MvPolynomial.eval x)
  have x0 : ∀x:Fin n→k,(x1 x).IsMaximal:=fun x =>
    Ah _<|(Bm (b1 (x1 x) (MvPolynomial.eval x) (fun _ h=>h))
        ⟨fun q₁ q₂ h=>by
          obtain⟨g₁,rfl⟩:=qS q₁
          obtain⟨g₂,rfl⟩:=qS q₂
          have h':eval x g₁=eval x g₂:=h
          exact d5.mpr (show eval x (g₁ - g₂)=0 by rw[map_sub,h',sub_self]),
         fun r=>⟨qM _ (C r),eval_C r⟩⟩).toMulEquiv.isField (Field.toIsField k)
  have i0:Fin n:=⟨0, by omega⟩
  have hex : ∃x:Fin n→k,¬I0≤x1 x:=by
    rcases x3 with htop | h0m
    · exact⟨0,fun hle=>(x0 0).ne_top (top_le_iff.mp (htop▸hle))⟩
    · by_cases h0:I0≤x1 0
      · refine⟨1,fun h1=>one_ne_zero (α:=k) ?_⟩
        have he:=(h0m.eq_of_le (x0 0).ne_top h0).symm.trans
          (h0m.eq_of_le (x0 1).ne_top h1)
        have hx0:(X i0:R)∈x1 0:=by change eval (0:Fin n→k) (X i0)=0;simp
        have hx1:(X i0:R)∈x1 1:=he▸hx0
        simpa using (show eval (1:Fin n→k) (X i0)=0 from hx1)
      · exact⟨0,h0⟩
  obtain⟨x,hxnot⟩:=hex
  let Mw:=x1 x
  have hMwm:Mw.IsMaximal:=x0 x
  let lin:R:=X i0 - C (x i0)
  have x4:lin∈Mw:=by change eval x (X i0 - C (x i0))=0;simp
  have x2:lin∉Mw^2:=fun hm2=>by
    have x5 : ∀g∈Mw^2,eval x (pderiv i0 g)=0:=fun g hg=>by
      rw[sq] at hg
      exact AA hg
        (fun a (ha:eval x a=0) b (hb:eval x b=0)=>by
          rw[BT];simp[ha,hb])
        (fun _ _ h1 h2=>by simp[map_add,h1,h2])
    exact one_ne_zero ((show eval x (pderiv i0 lin)=1 by simp[lin]).symm.trans
      (x5 lin hm2))
  exact⟨Mw,qM _ lin,qM _ 1,⟨hMwm,fun j' hj'=>absurd hj' (Fin.not_lt_zero j')⟩,hxnot,fun h0=>x2 (a3.mp h0),fun h0=>hMwm.ne_top (iE Mw
      (e6 (by norm_num) (a3.mp h0)) isUnit_one),
    fun z hz=>by
      simpa using Mw.add_mem x4 (e6 (by norm_num) (d5.mp hz)),
    fun z hz hzM=>hMwm.ne_top (iE Mw
      (by simpa using Mw.sub_mem hzM (e6 (by norm_num) (d5.mp hz)))
      isUnit_one)⟩
private lemma yc {A:Type u} [CommRing A]
  {M₁ M₂:Ideal A} [M₁.IsMaximal] [M₂.IsMaximal]
  (e:lP M₁≃+* lP M₂)
  (v:(lP M₂)ˣ) {a₁ a₂:A}
  (h:algebraMap A (lP M₂) a₂=(v:lP M₂)*e (algebraMap A (lP M₁) a₁))
  (hnz:qM (M₁^2) a₁≠0):a₂∉M₂^2:=fun hm2=>hnz<|by
 have x0:algebraMap A (lP M₂) a₂ ∈
   mI (lP M₂)^2:=by
  rw[sq] at hm2 ⊢
  exact AA hm2
   (fun x hx y hy=>by
    rw[map_mul];exact iU
     ((A6 _ M₂ x).mpr hx)
     ((A6 _ M₂ y).mpr hy))
   (fun _ _ h1 h2=>by rw[map_add];exact iA _ h1 h2)
 have he2:e (algebraMap A (lP M₁) a₁) ∈
   mI (lP M₂)^2:=by
  have:=iF _ (↑v⁻¹ : lP M₂) (h▸x0)
  rwa[←mul_assoc,Units.inv_mul,one_mul] at this
 have h12:algebraMap A (lP M₁) a₁ ∈
   (M₁.map (algebraMap A (lP M₁)))^2:=by
  rw[IsLocalization.AtPrime.map_eq_maximalIdeal M₁ (lP M₁)]
  exact(zr e).mp he2
 rw[←Ideal.map_pow] at h12
 obtain⟨⟨⟨b,hb⟩,⟨s,hs⟩⟩,hbs⟩:=(IsLocalization.mem_map_algebraMap_iff M₁.primeCompl _).mp h12
 dsimp only at hbs;rw[←map_mul] at hbs
 obtain⟨tv,hts⟩:=(IsLocalization.eq_iff_exists M₁.primeCompl _).mp hbs
 rcases tv with ⟨t,ht⟩;dsimp only at hts
 have hst:t*s∉M₁:=M₁.primeCompl.mul_mem ht hs
 have htop:M₁⊔iS {t*s} = ⊤:=by
  by_contra hne
  exact hst ((‹M₁.IsMaximal›.eq_of_le hne le_sup_left).symm▸iW (iB rfl))
 obtain⟨u,hu,m,hm,hum⟩:=C5.mp (show(1:A)∈_ by rw[htop];trivial)
 obtain⟨c,rfl⟩:=b8.mp hm
 have h1u:(1 - u)*a₁∈M₁^2:=by
  rw[show(1 - u)*a₁=c*(t*b) by linear_combination -a₁*hum+c*hts]
  exact iF _ c (iF _ t hb)
 have hu2:u^2*a₁∈M₁^2:=by
  rw[sq,sq];exact iR a₁ _ (iU hu hu)
 have hsum:=iA _ (iF _ (1+u) h1u) hu2
 rw[show(1+u)*((1 - u)*a₁)+u^2*a₁=a₁ by ring] at hsum
 exact a3.mpr hsum
private lemma ys {α:Type*} (S:Finset α) (f:α→ℝ)
    {C q m e:ℕ} (hq:0 < q) (hcard:S.card≤C*q^(m*e))
    (k0:ℕ) (hf : ∀z∈S,f z≤(k0:ℝ) / ((q^e:ℕ):ℝ)^(m+1)) :
    ∑ z∈S,f z≤((k0*C:ℕ):ℝ) / (q:ℝ)^e:=by
  have hqp:(0:ℝ) < (q:ℝ):=Nat.cast_pos.mpr hq
  calc ∑ z∈S,f z
      ≤ ∑ _z∈S,(k0:ℝ) / ((q^e:ℕ):ℝ)^(m+1):=sN hf
    _=(S.card:ℝ)*((k0:ℝ) / ((q^e:ℕ):ℝ)^(m+1)):=by simp
    _≤((C*q^(m*e):ℕ):ℝ)*((k0:ℝ) / ((q^e:ℕ):ℝ)^(m+1)):=mul_le_mul_of_nonneg_right (CY.mpr hcard) (by positivity)
    _=((k0*C:ℕ):ℝ) / (q:ℝ)^e:=by
        push_cast;rw[←pow_mul,show e*(m+1)=m*e+e by ring,pow_add];field_simp
private lemma z0z {k:Type u} [Field k] [Fintype k] [PerfectField k]
  (ctx:AllCtx k) {n:ℕ} (I:Fin (n+1)→Ideal (MP (Fin n) k))
  (f g:MP (Fin (n+1)) k)
  (x4 : ∀j,aS k (MP (Fin n) k⧸I j))
  [aS k (MP (Fin n) k⧸(⊥ : Ideal (MP (Fin n) k)))]
  (x2 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],∃(_:(M.map (qM (⊥ : Ideal (MP (Fin n) k)))).IsMaximal),
    let P:=lP (M.map (qM (⊥ : Ideal (MP (Fin n) k))))
    mE P Ω[P⁄k]∧mF P Ω[P⁄k]∧mF k (rF P))
  (x3 : ∀(j:Fin (n+1)) (M:Ideal (MP (Fin n) k)) [M.IsMaximal],I j≤M → ∃(_:(M.map (qM (I j))).IsMaximal),
    let P:=lP (M.map (qM (I j)))
    mE P Ω[P⁄k]∧mF P Ω[P⁄k]∧mF k (rF P))
  (x1 : ∀(j:Fin (n+1)) (M:Ideal (MP (Fin n) k)) [M.IsMaximal],z0 j f∉M^2∧z0 j g∉M^2)
  (x0 : ∀(j:Fin (n+1)) (M:Ideal (MP (Fin n) k)) [M.IsMaximal],I j≤M → ∀(_:(M.map (qM (I j))).IsMaximal),ctx.IsGoodLocalPair (lP (M.map (qM (I j))))
     (qM _ (algebraMap (MP (Fin n) k) _ (z0 j f)))
     (qM _ (algebraMap (MP (Fin n) k) _ (z0 j g))))
  (j:Fin (n+1)) :
  aS k (MP (Fin n) k⧸iS {z0 j f}) ∧
  aS k (MP (Fin n) k⧸iS {z0 j g}) ∧
  aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f})) ∧
  aS k (MP (Fin n) k⧸(I j⊔iS {z0 j g})) ∧
  aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f,z0 j g})):=by
 let R:=MP (Fin n) k;let _:=x4 j
 refine⟨?_,?_,zE ctx (I j) (z0 j f) fun M _ hIM=>?_,zE ctx (I j) (z0 j g) fun M _ hIM=>?_,z0y ctx (I j) (z0 j f) (z0 j g) fun M _ hIM=>?_⟩
 ·rw[←bot_sup_eq (iS {z0 j f})]
  refine zE ctx ⊥ (z0 j f) fun M _ _=>?_
  obtain⟨hMbm,hfr,hfi,hrf⟩:=x2 M
  exact⟨hMbm,hfr,hfi,hrf,fun hm2=>(x1 j M).1<|Ideal.Quotient.eq_zero_iff_mem.mp<|(zq M).1<|(a3.mpr hm2).trans (map_zero _).symm⟩
 ·rw[←bot_sup_eq (iS {z0 j g})]
  refine zE ctx ⊥ (z0 j g) fun M _ _=>?_
  obtain⟨hMbm,hfr,hfi,hrf⟩:=x2 M
  exact⟨hMbm,hfr,hfi,hrf,fun hm2=>(x1 j M).2<|Ideal.Quotient.eq_zero_iff_mem.mp<|(zq M).1<|(a3.mpr hm2).trans (map_zero _).symm⟩
 ·obtain⟨hMbm,hfr,hfi,hrf⟩:=x3 j M hIM
  exact⟨hMbm,hfr,hfi,hrf,fun hm2 =>
   ((ctx.isGoodLocalPair_def _ _ _).mp (x0 j M hIM hMbm)).1
    (a3.mpr hm2)⟩
 ·obtain⟨hMbm,hfr,hfi,hrf⟩:=x3 j M hIM
  exact⟨hMbm,hfr,hfi,hrf,fun hm2 =>
   ((ctx.isGoodLocalPair_def _ _ _).mp (x0 j M hIM hMbm)).2.1
    (a3.mpr hm2)⟩
 ·obtain⟨hMbm,hfr,hfi,hrf⟩:=x3 j M hIM
  exact⟨hMbm,hfr,hfi,hrf,x0 j M hIM hMbm⟩
private lemma yZ {α:Type*} [Fintype α] [Nonempty α] (P:α × α→Prop)
  [DecidablePred P] :
  1 - ((Finset.univ.filter P).card:ℝ) / ((fC α:ℝ)^2)=((Finset.univ.filter fun ab=>¬P ab).card:ℝ) / ((fC α:ℝ)^2):=by
 have hV:(0:ℝ) < (fC α:ℝ)^2:=by positivity
 have ht:=i3 (s:=(sU:Finset (α × α))) P
 rw[e7,C1,←sq] at ht
 rw[sub_eq_iff_eq_add,←add_div,eq_div_iff hV.ne',one_mul,add_comm];exact_mod_cast ht.symm
private lemma z0r {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {n:ℕ} (J:Ideal (MP (Fin n) k)) (hpt:J = ⊤ ∨ J.IsPrime)
  (chs:List (ChartData J))
  (hmd : ∀ch∈chs,∀p₀∈J.minimalPrimes,ch.s∉p₀→p₀.IsPrime∧ctx.ExactDeg ch.m p₀)
  (SB : ∀e:ℕ,1≤e→Finset (Ideal (MP (Fin n) k)))
  (hSB : ∀e he M,M∈SB e he→M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e) :
  ∃Cj:ℕ,1≤Cj ∧ ∀ch∈chs,∀e (he:1≤e),((SB e he).filter fun M=>J≤M∧ch.s∉M).card≤Cj*fC k^(ch.m*e):=by
 rcases hpt with htop | hpj
 ·refine⟨1,le_rfl,fun ch _ e he=>?_⟩
  rw[Ai fun M hM =>
   (hSB e he M (a2.mp hM).1).1.ne_top
    (top_le_iff.mp (htop▸(a2.mp hM).2.1)),Cd]
  exact CV _
 ·have hmin:J∈J.minimalPrimes:=⟨⟨hpj,le_rfl⟩,fun _ h _=>h.2⟩
  have x0 : ∀idx:Fin chs.length,∃Ci:ℕ,∀e (he:1≤e),((SB e he).filter fun M=>J≤M∧(chs.get idx).s∉M).card≤Ci*fC k^((chs.get idx).m*e):=fun idx=>by
   by_cases hsp:(chs.get idx).s∉J
   ·obtain⟨Ci,_,hCi⟩:=ctx.card_maxIdeals (p:=J)
     (ctx.exactDeg_hasDeg (hmd _ (CR _ idx) J hmin hsp).2)
    refine⟨Ci,fun e he=>?_⟩
    have hcc:=(hCi e he).2
    rw[BF,i4 _ (hCi e he).1] at hcc
    exact(sL fun M hM=>by
     obtain⟨hMB,hIM,_⟩:=a2.mp hM
     exact(hCi e he).1.mem_toFinset.mpr ⟨hIM,hSB e he M hMB⟩).trans hcc
   ·push Not at hsp;refine⟨0,fun e he=>?_⟩
    have he0:((SB e he).filter fun M=>J≤M∧(chs.get idx).s∉M) = ∅:=Ai fun M hM =>
      (a2.mp hM).2.2 ((a2.mp hM).2.1 hsp)
    rw[he0,Cd];exact CV _
  choose Ci hCi using x0
  refine⟨1 + ∑ idx,Ci idx, by omega,fun ch hchL e he=>?_⟩
  obtain⟨idx,rfl⟩:=List.mem_iff_get.mp hchL
  exact(hCi idx e he).trans (BA _
   ((Bu (fun _ _=>CV _) (sV idx)).trans (by omega)))
private lemma z1s {k:Type u} [Field k] [Fintype k] {n e:ℕ} (he:1≤e)
    (I:Fin (n+1)→Ideal (MP (Fin n) k))
    (chX : ∀j,List (ChartData (I j)))
    (hcov : ∀j (M:Ideal (MP (Fin n) k)),M.IsPrime→I j≤M → ∃ch∈chX j,ch.s∉M)
    (CX:Fin (n+1)→ℕ)
    (SB:Finset (Ideal (MP (Fin n) k)))
    (hSB : ∀M,M.IsMaximal→mK k (MP (Fin n) k⧸M)=e→M∈SB)
    (hCX : ∀j,∀ch∈chX j,(SB.filter fun M=>I j≤M∧ch.s∉M).card≤CX j*fC k^(ch.m*e))
    (Z:Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
    (hZ : ∀z∈Z,z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)
    (bp:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ)
    (x2 : ∀z,z8 z.1 z.2→0≤bp z)
    (x1 : ∀z∈Z,I z.1≤z.2 → ∀ch∈chX z.1,ch.s∉z.2→bp z≤3 / ((fC k^e:ℕ):ℝ)^(ch.m+1)) :
    ∑ z∈Z.filter (fun z=>I z.1≤z.2),bp z≤((3 * ∑ j:Fin (n+1),(chX j).length*CX j:ℕ):ℝ) / (fC k:ℝ)^e:=by
  let Zon:=Z.filter fun z=>I z.1≤z.2
  have _:=he
  have x3 : ∀j:Fin (n+1),∑ z∈Zon.filter (fun z=>z.1=j),bp z≤((3*((chX j).length*CX j):ℕ):ℝ) / (fC k:ℝ)^e:=fun j=>by
    let Zj:=fun idx:Fin (chX j).length =>
      (Zon.filter fun z=>z.1=j).filter fun z=>((chX j).get idx).s∉z.2
    have x0:Zon.filter (fun z=>z.1=j)=Finset.univ.biUnion Zj:=Finset.ext fun z=>by
      simp only[Zj,d0,sV,true_and,a2]
      refine⟨fun ⟨hz,hzj⟩=>?_,fun ⟨_,hz,_⟩=>hz⟩
      obtain⟨hzc,hIz⟩:=a2.mp hz;rw[hzj] at hIz
      obtain⟨ch,hchL,hsM⟩:=hcov j z.2 (hZ z hzc).1.1.isPrime hIz
      obtain⟨idx,rfl⟩:=List.mem_iff_get.mp hchL;exact⟨idx,⟨hz,hzj⟩,hsM⟩
    rw[x0]
    refine(z0k sU Zj bp fun _ _ z hz =>
      x2 z (hZ z (a2.mp (a2.mp
        (a2.mp hz).1).1).1).1).trans ?_
    calc ∑ idx:Fin (chX j).length,∑ z∈Zj idx,bp z
        ≤ ∑ _idx:Fin (chX j).length,((3*CX j:ℕ):ℝ) / (fC k:ℝ)^e:=sN fun idx _=>by
            let ch:=(chX j).get idx
            have hcj:(Zj idx).card≤CX j*fC k^(ch.m*e):=(sJ D2 (fun z hz=>by
                obtain⟨⟨⟨hzc,hIz⟩,hzj⟩,hsz⟩:=(a2.mp hz).imp_left fun h =>
                  (a2.mp h).imp_left a2.mp
                rw[hzj] at hIz
                exact a2.mpr ⟨hSB z.2 (hZ z hzc).1.1 (hZ z hzc).2,hIz,hsz⟩)
                (fun _ h1 _ h2 heq=>Prod.ext
                  ((a2.mp (a2.mp h1).1).2.trans
                    (a2.mp (a2.mp h2).1).2.symm) heq)).trans
                (hCX j ch (CR _ idx))
            refine ys (Zj idx) bp Cg hcj 3 fun z hz=>?_
            obtain⟨⟨hzon,hzj⟩,hsz⟩:=(a2.mp hz).imp_left a2.mp
            obtain⟨hzc,hIz⟩:=a2.mp hzon
            rcases z with ⟨jz,Mz⟩;dsimp at hzj;subst hzj
            exact x1 (jz,Mz) hzc hIz ch (CR _ idx) hsz
      _=_:=by simp[Ck];ring
  rw[←Finset.sum_fiberwise_of_maps_to (g:=Prod.fst) (fun _ _=>sV _)]
  exact(sN fun j _=>x3 j).trans_eq
    (by simp_rw [div_eq_mul_inv,←CA];push_cast;rw[f9])
private lemma zG {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (J M:Ideal (MP (Fin n) k)) [M.IsMaximal] (hJM:J≤M)
  [(M.map (qM J)).IsPrime] :
  mF k (rF (lP (M.map (qM J)))) ∧
  mK k (rF (lP (M.map (qM J))))=mK k (MP (Fin n) k⧸M):=by
 let R:=MP (Fin n) k
 have:mF k (R⧸M):=ctx.maxIdeal_finite M
 let Mbar:=M.map (qM J)
 let P:=lP Mbar
 have hcom:Mbar.comap (qM J)=M:=(iC _ qS M).trans
   (by rw[←rK,qK];exact sup_eq_left.mpr hJM)
 let φ:R⧸M→ₐ[k] rF P:=Br M
  (aT k R (rF P)) (fun g hg =>
   (lZ _).mpr<|(A6 P Mbar _).mpr (iM _ hg))
 have hbij:gB φ:=⟨fun q₁ q₂ h=>by
   obtain⟨g₁,rfl⟩:=qS q₁
   obtain⟨g₂,rfl⟩:=qS q₂
   have hm:=(A6 P Mbar _).mp
    ((lZ _).mp
     (show φ (qM M (g₁ - g₂))=0 by
      rw[RingHom.map_sub,map_sub,h,sub_self]))
   exact d5.mpr (by rwa[←hcom]),
  fun c=>by
   obtain⟨z,rfl⟩:=An c
   obtain⟨⟨b,⟨tb,htb⟩⟩,rfl⟩:=Ap Mbar.primeCompl z
   obtain⟨a,rfl⟩:=qS b
   obtain⟨t,rfl⟩:=qS tb
   have ht:t∉M:=fun hm=>htb (iM _ hm)
   let _:Field (R⧸M):=g5 M
   have htu:qM M t≠0:=fun h0=>ht (a3.mp h0)
   have hrt:φ (qM M t)≠0:=fun h0=>ht<|by
    have:=(A6 P Mbar _).mp
     ((lZ _).mp h0)
    rwa[←hcom]
   refine⟨qM M a*(qM M t)⁻¹,mul_right_cancel₀ hrt ?_⟩
   rw[←map_mul,inv_mul_cancel_right₀ htu]
   change lR P (algebraMap R P a)=lR P (jM P _ ⟨_,htb⟩)*lR P (algebraMap R P t)
   have hsp:algebraMap (R⧸J) P (qM J t)*jM P (qM J a) ⟨_,htb⟩=algebraMap (R⧸J) P (qM J a):=jK P _ _
   rw[←map_mul,mul_comm];exact congrArg (lR P) hsp.symm⟩
 let eq:=(Bw φ hbij).toLinearEquiv
 exact⟨BN eq,eq.symm.finrank_eq⟩
private lemma z1h {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (M:Ideal (MP (Fin n) k)) [M.IsMaximal]
  [(M.map (qM (⊥ : Ideal (MP (Fin n) k)))).IsMaximal]
  [Fintype (MP (Fin n) k⧸M^2)]
  [mF k
   (rF (lP (M.map (qM (⊥ : Ideal _)))))]
  [mF (rF (lP (M.map (qM (⊥ : Ideal _)))))
   (cS (lP (M.map (qM (⊥ : Ideal _)))))]
  (hre:mK k
   (rF (lP (M.map (qM (⊥ : Ideal _))))) =
   mK k (MP (Fin n) k⧸M))
  (hcfr:mK
   (rF (lP (M.map (qM (⊥ : Ideal _)))))
   (cS (lP (M.map (qM (⊥ : Ideal _)))))=n)
  (Pjet:(MP (Fin n) k⧸M^2) × (MP (Fin n) k⧸M^2)→Prop)
  [DecidablePred Pjet] (x1 : ∀ab,Pjet ab↔ab.1≠0∧ab.2≠0) :
  1 - ((Finset.univ.filter Pjet).card:ℝ) / ((fC (MP (Fin n) k⧸M^2):ℝ)^2) ≤
  2 / (((fC k^mK k (MP (Fin n) k⧸M):ℕ):ℝ)^(n+1)):=by
 classical
 have:Nonempty (MP (Fin n) k⧸M^2):=⟨0⟩
 rw[yZ Pjet]
 let P:=lP (M.map (qM (⊥ : Ideal (MP (Fin n) k))))
 have:Finite (P⧸mI P^2):=(ctx.card_good_bounds P).1
 let _:Fintype (P⧸mI P^2):=fO _
 let φ:=zv (⊥ : Ideal _) M bot_le
 have hbij:=zq M
 let Sbad:Finset ((P⧸mI P^2) × (P⧸mI P^2)):=Finset.univ.filter fun uv=>¬(uv.1≠0∧uv.2≠0)
 have heq:(Finset.univ.filter fun ab=>¬Pjet ab)=(Finset.univ.filter fun ab=>(φ ab.1,φ ab.2)∈Sbad):=by
  ext ⟨a,b⟩;simp[x1,Sbad,map_eq_zero_iff φ hbij.1]
 rw[heq,zx φ hbij.2 Sbad]
 have x0:=(ctx.card_offX_bounds P).2;rw[hre,hcfr] at x0
 simpa[Sbad,nF,fS] using x0
private lemma z0D {k:Type u} [Field k] {n:ℕ}
  (J M:Ideal (MP (Fin n) k)) [M.IsMaximal] (hJM:J≤M)
  [CN (M.map (qM J))] (x:MP (Fin n) k) :
  zv J M hJM (qM (M^2) x)=qM
    (mI (lP (M.map (qM J)))^2)
    (algebraMap (MP (Fin n) k)
     (lP (M.map (qM J))) x):=rfl
private lemma z0m {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {R:Type u} [CommRing R] [Algebra k R] (M:Ideal R)
  {P:Type u} [CommRing P] [IsLocalRing P] [Algebra k P]
  (g:R→P) (φ:(R⧸M^2)→(P⧸mI P^2)) (h0:φ 0=0)
  (hmk : ∀x,φ (qM (M^2) x)=qM (mI P^2) (g x))
  (a b:R⧸M^2) :
  (a≠0∧b≠0 ∧ ∀x y:R,qM (M^2) x=a→qM (M^2) y=b→ctx.IsGoodLocalPair P (qM _ (g x)) (qM _ (g y))) ↔
  ctx.IsGoodLocalPair P (φ a) (φ b):=by
 obtain⟨x,rfl⟩:=qS a
 obtain⟨y,rfl⟩:=qS b
 refine⟨fun h=>by rw[hmk,hmk];exact h.2.2 x y rfl rfl,fun h=>?_⟩
 obtain⟨hu0,hv0,_⟩:=(ctx.isGoodLocalPair_def P _ _).mp h
 refine⟨fun ha=>hu0 (by rw[ha,h0]),fun hb=>hv0 (by rw[hb,h0]),fun x' y' hx hy=>?_⟩
 rw[←hmk,←hmk,hx,hy];exact h
private lemma z1g {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {R:Type u} [CommRing R] [Algebra k R] (M:Ideal R) [Fintype (R⧸M^2)]
  {P:Type u} [CommRing P] [IsLocalRing P] [Algebra k P]
  [mF k (rF P)] [mF (rF P) (cS P)]
  {e m:ℕ} (hre:mK k (rF P)=e)
  (hcfr:mK (rF P) (cS P)=m)
  (g:R→P) (φ:(R⧸M^2)→ₗ[k] (P⧸mI P^2)) (hφ:gS φ)
  (hmk : ∀x,φ (qM (M^2) x)=qM (mI P^2) (g x))
  (Pjet:(R⧸M^2) × (R⧸M^2)→Prop) [DecidablePred Pjet]
  (x0 : ∀ab,Pjet ab↔ab.1≠0∧ab.2≠0 ∧ ∀x y:R,qM (M^2) x=ab.1→qM (M^2) y=ab.2→ctx.IsGoodLocalPair P (qM _ (g x)) (qM _ (g y))) :
  1 - ((Finset.univ.filter Pjet).card:ℝ) / ((fC (R⧸M^2):ℝ)^2)≤3 / (((fC k^e:ℕ):ℝ)^(m+1)):=by
 classical
 have:Nonempty (R⧸M^2):=⟨0⟩
 rw[yZ Pjet]
 have hF:Nonempty (Fintype (P⧸mI P^2)):=⟨@fO _ (ctx.card_good_bounds P).1⟩
 obtain⟨_⟩:=hF
 let Sbad:Finset ((P⧸mI P^2) × (P⧸mI P^2)):=Finset.univ.filter fun uv=>¬ctx.IsGoodLocalPair P uv.1 uv.2
 have heq:(Finset.univ.filter fun ab=>¬Pjet ab)=(Finset.univ.filter fun ab=>(φ ab.1,φ ab.2)∈Sbad):=by
  ext ⟨a,b⟩
  simp only[a2,sV,true_and,x0,z0m ctx M g φ (map_zero φ) hmk,Sbad]
 rw[heq,zx φ hφ Sbad]
 have hon:=(ctx.card_good_bounds P).2.2.2.2;rw[hre,hcfr] at hon
 simpa[Sbad,nF,fS] using hon
private lemma z0R {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {R:Type u} [CommRing R] [Algebra k R] (M:Ideal R)
  {P:Type u} [CommRing P] [IsLocalRing P] [Algebra k P]
  [mF k (rF P)] [mF (rF P) (cS P)]
  (g:R→P) (φ:(R⧸M^2)→(P⧸mI P^2)) (h0:φ 0=0)
  (hφ:gS φ)
  (hmk : ∀x,φ (qM (M^2) x)=qM (mI P^2) (g x)) :
  ∃a b:R⧸M^2,a≠0∧b≠0 ∧ ∀x y:R,qM (M^2) x=a→qM (M^2) y=b→ctx.IsGoodLocalPair P (qM _ (g x)) (qM _ (g y)):=by
 obtain⟨⟨⟨u,v⟩,huv⟩⟩:=Nat.card_pos_iff.mp (ctx.card_good_bounds P).2.2.2.1
 obtain⟨a,rfl⟩:=hφ u;obtain⟨b,rfl⟩:=hφ v
 exact⟨a,b,(z0m ctx M g φ h0 hmk a b).mpr huv⟩
private lemma z1n {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (J M:Ideal (MP (Fin n) k)) [M.IsMaximal] (hJM:J≤M)
  [(M.map (qM J)).IsMaximal] [Fintype (MP (Fin n) k⧸M^2)]
  [mF k (rF (lP (M.map (qM J))))]
  [mF (rF (lP (M.map (qM J))))
   (cS (lP (M.map (qM J))))]
  {m:ℕ}
  (hre:mK k (rF (lP (M.map (qM J))))=mK k (MP (Fin n) k⧸M))
  (hcfr:mK (rF (lP (M.map (qM J))))
   (cS (lP (M.map (qM J))))=m)
  (Pjet:(MP (Fin n) k⧸M^2) × (MP (Fin n) k⧸M^2)→Prop)
  [DecidablePred Pjet]
  (x0 : ∀ab,Pjet ab↔ab.1≠0∧ab.2≠0 ∧ ∀x y:MP (Fin n) k,qM (M^2) x=ab.1→qM (M^2) y=ab.2 →
    let P:=lP (M.map (qM J))
    ctx.IsGoodLocalPair P
     (qM _ (algebraMap _ P x)) (qM _ (algebraMap _ P y))) :
  1 - ((Finset.univ.filter Pjet).card:ℝ) / ((fC (MP (Fin n) k⧸M^2):ℝ)^2) ≤
  3 / (((fC k^mK k (MP (Fin n) k⧸M):ℕ):ℝ)^(m+1)) :=
 z1g ctx M hre hcfr _ (zv J M hJM)
  (zo J M hJM) (z0D J M hJM) Pjet x0
private lemma z1r {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (J M:Ideal (MP (Fin n) k)) [M.IsMaximal] (hJM:J≤M)
  [(M.map (qM J)).IsMaximal]
  [mF k (rF (lP (M.map (qM J))))]
  [mF (rF (lP (M.map (qM J))))
   (cS (lP (M.map (qM J))))] :
  ∃a b:MP (Fin n) k⧸M^2,a≠0∧b≠0 ∧ ∀x y:MP (Fin n) k,qM (M^2) x=a→qM (M^2) y=b →
    let P:=lP (M.map (qM J))
    ctx.IsGoodLocalPair P
     (qM _ (algebraMap _ P x)) (qM _ (algebraMap _ P y)) :=
 z0R ctx M _ (zv J M hJM) (map_zero _)
  (zo J M hJM) (z0D J M hJM)
private lemma z0j {k:Type u} [Field k] {n CB qk:ℕ}
  (B : ∀e:ℕ,1≤e→Finset (Ideal (MP (Fin n) k)))
  (hB : ∀e he M,M∈B e he↔M.IsMaximal∧mK k (MP (Fin n) k⧸M)=e)
  (hBc : ∀e he,(B e he).card≤CB*qk^(n*e)) :
  ∃D : ∀e:ℕ,1≤e→Finset (Fin (n+1) × Ideal (MP (Fin n) k)),(∀e he z,z∈D e he↔z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)∧(∀e he,(D e he).card≤(n+1)*(CB*qk^(n*e))):=by
 classical
 exact⟨fun e he=>(Finset.univ.biUnion fun j:Fin (n+1) =>
   (B e he).map ⟨fun M=>(j,M),fun _ _ h=>congrArg D2 h⟩).filter
   fun z=>z8 z.1 z.2,
  fun e he ⟨j,M⟩=>by
   simp only[a2,d0,sV,true_and,CF,hB]
   exact⟨fun ⟨⟨j',M',h,heq⟩,hc⟩=>by cases heq;exact⟨hc,h.2⟩,fun ⟨hc,hf⟩=>⟨⟨j,M,⟨hc.1,hf⟩,rfl⟩,hc⟩⟩,
  fun e he=>(sL (By _ _)).trans<|Finset.card_biUnion_le.trans<|by simpa[Finset.card_map] using hBc e he⟩
private lemma z1t {V:Type*} [Fintype V] [Nonempty V] (P:V × V→Prop)
  [DecidablePred P] (hpos:0 < (Finset.univ.filter P).card) {b:ℝ}
  (hb:b=1 - ((Finset.univ.filter P).card:ℝ) / ((fC V:ℝ)^2)) :
  0≤b∧b < 1:=by
 have hVp:(0:ℝ) < (fC V:ℝ)^2:=by positivity
 have hle:((Finset.univ.filter P).card:ℝ)≤(fC V:ℝ)^2:=by
  have:=BO (Finset.univ.filter P)
  rw[C1,←sq] at this;exact_mod_cast this
 rw[hb];exact⟨sub_nonneg.mpr ((div_le_one hVp).mpr hle),sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hpos) hVp)⟩
private lemma z0E {m:ℕ} (P:Fin m→Prop) (hne : ∃j,P j) : ∃j₁,P j₁ ∧ ∀j' < j₁,¬P j':=by
 classical
 let S:=Finset.univ.filter P
 have hS:S.Nonempty:=let ⟨j,hj⟩:=hne;⟨j,a2.mpr ⟨sV j,hj⟩⟩
 exact⟨S.min' hS,(a2.mp (S.min'_mem hS)).2,fun j' hj' h =>
  not_le.mpr hj' (S.min'_le j' (a2.mpr ⟨sV j',h⟩))⟩
private lemma z17 {k:Type u} [Field k] [Fintype k] {n:ℕ}
  (hfin : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],Finite (MP (Fin n) k⧸M^2))
  (P : ∀z:Fin (n+1) × Ideal (MP (Fin n) k),(MP (Fin n) k⧸z.2^2) × (MP (Fin n) k⧸z.2^2)→Prop) :
  ∃bp:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ,∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2 → ∀[z.2.IsMaximal] [Fintype (MP (Fin n) k⧸z.2^2)]
    [DecidablePred (P z)],
    bp z=1 - ((Finset.univ.filter (P z)).card:ℝ) / ((fC (MP (Fin n) k⧸z.2^2):ℝ)^2):=by
 classical
 exact⟨fun z=>if hz:z8 z.1 z.2 then
   have:z.2.IsMaximal:=hz.1
   let _:Fintype (MP (Fin n) k⧸z.2^2):=@fO _ (hfin z.2)
   1 - ((Finset.univ.filter (P z)).card:ℝ) / ((fC (MP (Fin n) k⧸z.2^2):ℝ)^2)
  else 0,
  fun z hz _ _ _=>by
   dsimp only;rw[dif_pos hz];congr 2
   ·rw[Nat.cast_inj];convert rfl
   ·congr 3;exact f3 _ _⟩
private lemma z0K {k:Type u} [Field k] [Fintype k] {n CB ew:ℕ}
  (I:Fin (n+1)→Ideal (MP (Fin n) k))
  (chX : ∀j,List (ChartData (I j)))
  (hcov : ∀j (M:Ideal (MP (Fin n) k)),M.IsPrime→I j≤M → ∃ch∈chX j,ch.s∉M)
  (CX:Fin (n+1)→ℕ)
  (B : ∀e:ℕ,1≤e→Finset (Ideal (MP (Fin n) k)))
  (hB : ∀e he M,M.IsMaximal→mK k (MP (Fin n) k⧸M)=e→M∈B e he)
  (hCX : ∀j ch,ch∈chX j → ∀e (he:1≤e),((B e he).filter fun M=>I j≤M∧ch.s∉M).card≤CX j*fC k^(ch.m*e))
  (D : ∀e:ℕ,1≤e→Finset (Fin (n+1) × Ideal (MP (Fin n) k)))
  (hD : ∀e he z,z∈D e he→z8 z.1 z.2∧mK k (MP (Fin n) k⧸z.2)=e)
  (hDc : ∀e he,(D e he).card≤(n+1)*(CB*fC k^(n*e)))
  (bp:Fin (n+1) × Ideal (MP (Fin n) k)→ℝ)
  (x1 : ∀z,z8 z.1 z.2→0≤bp z)
  (x0 : ∀e (he:1≤e),ew < e → ∀z∈D e he,¬I z.1≤z.2→bp z≤((2:ℕ):ℝ) / ((fC k^e:ℕ):ℝ)^(n+1))
  (hon : ∀e (he:1≤e),ew < e → ∀z∈D e he,I z.1≤z.2 → ∀ch∈chX z.1,ch.s∉z.2→bp z≤(3:ℝ) / ((fC k^e:ℕ):ℝ)^(ch.m+1)) :
  ∃Ctot:ℕ,∀e (he:1≤e),ew < e → ∑ z∈D e he,bp z≤(Ctot:ℝ) / (fC k:ℝ)^e:=by
 classical
 refine⟨2*(n+1)*CB+3 * ∑ j:Fin (n+1),(chX j).length*CX j,fun e he hew=>?_⟩
 let Zoff:=(D e he).filter fun z=>¬I z.1≤z.2
 have hsp : ∑ z∈D e he,bp z=(∑ z∈Zoff,bp z) + ∑ z∈(D e he).filter (fun z=>I z.1≤z.2),bp z:=by
  simpa[Zoff] using (Finset.sum_filter_add_sum_filter_not (D e he) (fun z=>¬I z.1≤z.2) bp).symm
 have h1 : ∑ z∈Zoff,bp z≤((2*(n+1)*CB:ℕ):ℝ) / (fC k:ℝ)^e:=by
  rw[show 2*(n+1)*CB=2*((n+1)*CB) by ring]
  refine ys Zoff bp Cg
   (by rw[mul_assoc];exact(sL (By _ _)).trans (hDc e he))
   2 fun z hz=>?_
  obtain⟨hzc,hnI⟩:=a2.mp hz
  exact x0 e he hew z hzc hnI
 have h2:=z1s he I chX hcov CX (B e he) (hB e he) (fun j ch hL=>hCX j ch hL e he)
  (D e he) (hD e he) bp x1 (hon e he hew)
 rw[hsp];exact(add_le_add h1 h2).trans_eq (by rw[←add_div];push_cast;rfl)
private lemma ym {P₁ P₂:Type u}
  [CommRing P₁] [IsLocalRing P₁] [mF (rF P₁) (cS P₁)]
  [CommRing P₂] [IsLocalRing P₂]
  (eQ:P₁≃+* P₂) (h0:mK (rF P₁) (cS P₁)=0) :
  mK (rF P₂) (cS P₂)=0:=by
 have:Subsingleton (cS P₁):=Module.finrank_zero_iff.mp h0
 have:Subsingleton (cS P₂):=⟨fun u v=>by
  obtain⟨x,rfl⟩:=b4 (mI P₂) u
  obtain⟨y,rfl⟩:=b4 (mI P₂) v
  rw[←sub_eq_zero,←map_sub,b5]
  have h1:eQ.symm (x.1 - y.1)∈mI P₁:=(ze eQ.symm).mpr (Ideal.sub_mem _ x.2 y.2)
  have h2:eQ.symm (x.1 - y.1)∈mI P₁^2:=(b5 (mI P₁) ⟨_,h1⟩).mp (f3 _ 0)
  have h3:=(zr eQ).mpr h2
  rwa[eQ.apply_symm_apply] at h3⟩
 exact Module.finrank_zero_of_subsingleton
private lemma yC {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {n:ℕ} {J:Ideal (MP (Fin n) k)} (hpt:J = ⊤ ∨ J.IsPrime)
  (ch:ChartData J) (hsp:ch.s∉J) (hed:ctx.ExactDeg ch.m J)
  (hloc : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],J≤M→ch.s∉M → ∃_:(M.map (qM J)).IsMaximal,mK (rF (lP (M.map (qM J))))
     (cS (lP (M.map (qM J))))=ch.m)
  (hall0 : ∀(M:Ideal (MP (Fin n) k)) [M.IsMaximal],J≤M → ∀_:(M.map (qM J)).IsMaximal,mK (rF (lP (M.map (qM J))))
     (cS (lP (M.map (qM J))))=0) :
  J = ⊤ ∨ J.IsMaximal :=
 hpt.imp_right fun hp=>by
  have:J.IsPrime:=hp
  by_cases h0:ch.m=0
  ·exact ctx.isMaximal_of_hasDeg_zero (ctx.exactDeg_hasDeg (h0▸hed))
  ·exfalso;apply hsp
   have x0:J.jacobson=J:=(@IsJacobsonRing.out (MP (Fin n) k) _ inferInstance J) hp.isRadical
   have hmem:ch.s∈J.jacobson:=Ideal.mem_sInf.mpr fun M ⟨hJM,hMm⟩=>by
    by_contra hsM
    obtain⟨hMb,hcfr⟩:=hloc M hJM hsM
    exact h0 (hcfr.symm.trans (hall0 M hJM hMb))
   exact SetLike.ext_iff.mp x0 ch.s |>.mp hmem
private def z0w {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (I M:Ideal (MP (Fin n) k)) [M.IsMaximal]
  [CN (M.map (qM I))] (_hI:I≤M)
  (a b:MP (Fin n) k⧸M^2):Prop :=
 ∀x y:MP (Fin n) k,qM (M^2) x=a→qM (M^2) y=b →
  let P:=lP (M.map (qM I))
  ctx.IsGoodLocalPair P
   (qM _ (algebraMap _ P x)) (qM _ (algebraMap _ P y))
private def zZ {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
  (I:Fin (n+1)→Ideal (MP (Fin n) k))
  (w:Fin (n+1) × Ideal (MP (Fin n) k))
  (aw bw:MP (Fin n) k⧸w.2^2)
  (z:Fin (n+1) × Ideal (MP (Fin n) k))
  (ab:(MP (Fin n) k⧸z.2^2) × (MP (Fin n) k⧸z.2^2)):Prop :=
 if hzw:z=w then
  (hzw▸ab.1:MP (Fin n) k⧸w.2^2)=aw ∧
  (hzw▸ab.2:MP (Fin n) k⧸w.2^2)=bw
 else if hI:I z.1≤z.2 then
  ab.1≠0∧ab.2≠0 ∧ ∀(_:z.2.IsMaximal) (_:(z.2.map (qM (I z.1))).IsMaximal),z0w ctx (I z.1) z.2 hI ab.1 ab.2
 else ab.1≠0∧ab.2≠0
private noncomputable def z0v {k:Type u} [Field k] {n:ℕ}
  (J M:Ideal (MP (Fin n) k)) [CN (M.map (qM J))]:ℕ :=
 mK (rF (lP (M.map (qM J))))
  (cS (lP (M.map (qM J))))
private lemma z1A {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {P:Type u} [CommRing P] [IsLocalRing P] {a₁ a₂ b₁ b₂:P⧸mI P^2}
  (ha:a₁=a₂) (hb:b₁=b₂) (h:ctx.IsGoodLocalPair P a₂ b₂) :
  ctx.IsGoodLocalPair P a₁ b₁:=ha▸hb▸h
private lemma z0W {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k) {n:ℕ}
    (J Mw:Ideal (MP (Fin n) k)) [Mw.IsMaximal] (hJM:J≤Mw)
    [(Mw.map (qM J)).IsMaximal]
    [mF k (rF (lP (Mw.map (qM J))))]
    [mF (rF (lP (Mw.map (qM J))))
      (cS (lP (Mw.map (qM J))))]
    (hm1:1≤z0v J Mw) :
    ∃aw bw:MP (Fin n) k⧸Mw^2,aw≠0∧bw≠0∧(∀x,qM (Mw^2) x=aw→x∈Mw)∧(∀y,qM (Mw^2) y=bw→y∉Mw)∧(∀x,qM (Mw^2) x=aw→x∉J)∧z0w ctx J Mw hJM aw bw:=by
  let Mbar:=Mw.map (qM J)
  let P:=lP Mbar
  obtain⟨aP,bP,hgoodP,haPm,hbPm⟩:=ctx.exists_witness P hm1
  obtain⟨aw,haw⟩:=zo J Mw hJM aP
  obtain⟨bw,hbw⟩:=zo J Mw hJM bP
  obtain⟨haP0,hbP0,_⟩:=(ctx.isGoodLocalPair_def P aP bP).mp hgoodP
  have hcom:Mbar.comap (qM J)=Mw:=(iC _ qS Mw).trans
      (by rw[←rK,qK];exact sup_eq_left.mpr hJM)
  refine⟨aw,bw,fun h0=>haP0 (by rw[←haw,h0,map_zero]),fun h0=>hbP0 (by rw[←hbw,h0,map_zero]),fun x hx=>?_,fun y hy hyM=>?_,fun x hx hxJ=>haP0 ?_,fun x y hx hy=>?_⟩
  · have hm:=haPm (algebraMap _ P x) (by rw[←haw,←hx];rfl)
    exact(SetLike.ext_iff.mp hcom x).mp
      ((A6 P Mbar (qM J x)).mp hm)
  · exact hbPm (algebraMap _ P y) (by rw[←hbw,←hy];rfl)
      ((A6 P Mbar (qM J y)).mpr
        (iM _ hyM))
  · rw[←haw,←hx]
    change qM _ (algebraMap (_⧸J) P (qM J x))=0
    rw[a3.mpr hxJ,map_zero,map_zero]
  · exact z1A ctx
      ((congrArg (zv J Mw hJM) hx).trans haw)
      ((congrArg (zv J Mw hJM) hy).trans hbw) hgoodP
private lemma yW {k:Type u} [Field k] [Fintype k]
  (ctx:AllCtx k) {n:ℕ} (hn:2≤n)
  (I:Fin (n+1)→Ideal (MP (Fin n) k))
  (x6 : ∀j,aS k (MP (Fin n) k⧸I j))
  (x3 : ∀j,I j = ⊤ ∨ (I j).IsPrime)
  (xb : ∀(j₁ j₂:Fin (n+1)) (g:MP (Fin n) k),g∈I j₁→zf j₁ j₂ g ∈
    (I j₂).map (algebraMap (MP (Fin n) k)
     (lA (z0 (k:=k) j₂ (X j₁))))) :
  ∃(w:Fin (n+1) × Ideal (MP (Fin n) k))
   (aw bw:MP (Fin n) k⧸w.2^2),
   z8 w.1 w.2∧aw≠0∧bw≠0 ∧
   (∀x,qM (w.2^2) x=aw→x∈w.2) ∧
   (∀y,qM (w.2^2) y=bw→y∉w.2) ∧
   (∀hIw:I w.1≤w.2,(∀x,qM (w.2^2) x=aw→x∉I w.1) ∧ ∀(_:(w.2.map (qM (I w.1))).IsMaximal) [w.2.IsMaximal],z0w ctx (I w.1) w.2 hIw aw bw) ∧
   ∃(d:ℕ) (f g:Bs (Fin (n+1)) k d),1≤d∧mK k (MP (Fin n) k⧸w.2)≤d / (n+1)∧(∀z:Fin (n+1) × Ideal (MP (Fin n) k),z8 z.1 z.2→mK k (MP (Fin n) k⧸z.2)≤d / (n+1)→zZ ctx I w aw bw z
      (qM (z.2^2) (z0 z.1 f.1),qM (z.2^2) (z0 z.1 g.1))) ∧
    (∀j,¬zD ctx ⊥ d (z0 j f.1) (z0 j g.1)) ∧
    (∀j,¬zD ctx (I j) d (z0 j f.1) (z0 j g.1)):=by
 let R:=MP (Fin n) k
 have:PerfectField k:=inferInstance
 have xf : ∀j,IsReduced (R⧸I j):=fun j=>by
  rcases x3 j with htop | hp
  ·have:Subsingleton (R⧸I j):=b9.mpr htop
   infer_instance
  ·have:IsDomain (R⧸I j):=qD (I j)
   infer_instance
 have xl:aS k R:=⟨inferInstance,inferInstance⟩
 have xk:aS k (R⧸(⊥ : Ideal R)):=Algebra.Smooth.of_equiv (BB k R).symm
 have xg:IsReduced (R⧸(⊥ : Ideal R)):=by
  have:(⊥ : Ideal R).IsPrime:=C2
  have:IsDomain (R⧸(⊥ : Ideal R)):=qD ⊥
  infer_instance
 have x5 : ∀(M:Ideal R) [M.IsMaximal],
   let Mbar:=M.map (qM (⊥ : Ideal R))
   Mbar.IsMaximal∧(∀[Mbar.IsMaximal],mE (lP Mbar) Ω[lP Mbar⁄k]∧mF (lP Mbar) Ω[lP Mbar⁄k]∧mF k (rF (lP Mbar))∧mK k (rF (lP Mbar))=mK k (R⧸M)∧mF (rF (lP Mbar))
     (cS (lP Mbar)) ∧
    mK (rF (lP Mbar))
     (cS (lP Mbar))=n):=by
  obtain⟨chB,hcovB,hminB,hlocB⟩:=ctx.chart_cover (⊥ : Ideal R)
  intro M hMm
  obtain⟨ch,hchL,hsM⟩:=hcovB M hMm.isPrime bot_le
  have x7:(⊥ : Ideal R)∈(⊥ : Ideal R).minimalPrimes:=⟨⟨C2,le_rfl⟩,fun _ _ _=>bot_le⟩
  have xc:ctx.ExactDeg ch.m (⊥ : Ideal R):=(hminB ch hchL ⊥ x7 (fun h0=>hsM (CM.mp h0▸M.zero_mem))).2
  have hmn:ch.m=n:=ctx.exactDeg_unique xc (ctx.exactDeg_bot n)
  obtain⟨hMbm,hrestB⟩:=hlocB ch hchL M bot_le hsM
  refine⟨hMbm,fun {_}=>?_⟩
  obtain⟨hfr,hfi,hcf,hcfr,_,_⟩:=hrestB
  obtain⟨hrf,hre⟩:=zG ctx (⊥ : Ideal R) M bot_le
  exact⟨hfr,hfi,hrf,hre,hcf,hcfr.trans hmn⟩
 choose chX hchX using fun j:Fin (n+1) =>
  @AllCtx.chart_cover k _ _ ctx n (I j) (x6 j) (xf j)
 have x9 : ∀(j:Fin (n+1)) (M:Ideal R) [M.IsMaximal],I j≤M →
   let Mbar:=M.map (qM (I j))
   ∃(ch:ChartData (I j)) (_:ch∈chX j) (_:ch.s∉M) (_:Mbar.IsMaximal),mE (lP Mbar) Ω[lP Mbar⁄k]∧mF (lP Mbar) Ω[lP Mbar⁄k]∧mF k (rF (lP Mbar))∧mK k (rF (lP Mbar))=mK k (R⧸M)∧mF (rF (lP Mbar))
     (cS (lP Mbar)) ∧
    mK (rF (lP Mbar))
     (cS (lP Mbar))=ch.m:=fun j M hMm hIM=>by
  obtain⟨ch,hchL,hsM⟩:=(hchX j).1 M hMm.isPrime hIM
  obtain⟨hMbm,hrestX⟩:=(hchX j).2.2 ch hchL M hIM hsM
  obtain⟨hfr,hfi,hcf,hcfr,_,_⟩:=hrestX
  obtain⟨hrf,hre⟩:=zG ctx (I j) M hIM
  exact⟨ch,hchL,hsM,hMbm,hfr,hfi,hrf,hre,hcf,hcfr⟩
 have xa : ∀(j₂:Fin (n+1)) (M₂:Ideal R) [M₂.IsMaximal],∃(j₁:Fin (n+1)) (M₁:Ideal R),z8 j₁ M₁∧z0 j₂ (X j₁)∉M₂ ∧ ∃(_:M₁.IsMaximal) (e:lP M₁≃ₐ[k] lP M₂)
     (u:(lP M₂)ˣ),
     (∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(u:lP M₂)^d*e (algebraMap _ _ (z0 j₁ f))=algebraMap _ _ (z0 j₂ f)) ∧
     mK k (R⧸M₁)=mK k (R⧸M₂) ∧
     (I j₁≤M₁↔I j₂≤M₂) ∧
     (I j₂≤M₂ → ∀(_:(M₁.map (qM (I j₁))).IsMaximal)
      (_:(M₂.map (qM (I j₂))).IsMaximal),
      ∃(eQ:lP (M₁.map (qM (I j₁)))≃ₐ[k]
         lP (M₂.map (qM (I j₂))))
       (uQ:(lP (M₂.map (qM (I j₂))))ˣ),
       ∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(uQ:lP (M₂.map (qM (I j₂))))^d*eQ (algebraMap _ _ (z0 j₁ f))=algebraMap _ _ (z0 j₂ f)):=fun j₂ M₂ hM₂m=>by
  obtain⟨j₁,hj₁not,hj₁min⟩:=z0E (fun j'=>z0 j₂ (X j')∉M₂)
   ⟨j₂,fun hm=>hM₂m.ne_top (iE M₂
    (z1 (k:=k) j₂▸hm) isUnit_one)⟩
  obtain⟨M₁,hM₁m,e,u,_,hde,hXj,hfr,hIiff,hQ⟩:=ye ctx I xb j₁ j₂ M₂ hj₁not
  exact⟨j₁,M₁,⟨hM₁m,fun j' hj'=>(hXj j').mpr
   (eB fun hnj=>hj₁min j' hj' hnj)⟩,
   hj₁not,hM₁m,e,u,hde,hfr,hIiff,hQ⟩
 have x1 : ∀(M:Ideal R) [M.IsMaximal],mF k (R⧸M^2)∧Finite (R⧸M^2)∧mK k (R⧸M^2)=(n+1)*mK k (R⧸M)∧nC (R⧸M^2)=(fC k^mK k (R⧸M))^(n+1) :=
  fun M hMm=>by
   obtain⟨hMbm,hrestB⟩:=x5 M
   obtain⟨_,_,hrf,hre,hcf,hcfr⟩:=hrestB
   let P:=lP (M.map (qM (⊥ : Ideal R)))
   obtain⟨hPfin,hPfr,hPcard,_,_⟩:=ctx.card_good_bounds P
   let eq:=LinearEquiv.ofBijective (zv (⊥ : Ideal R) M bot_le)
    (zq M)
   have:mF k (P⧸mI P^2):=Ba
    (Module.Basis.ofVectorSpace k _)
   refine⟨BN eq.symm,Finite.of_equiv _ eq.symm.toEquiv,eq.finrank_eq.trans (by rw[hPfr,hcfr,hre]),(Nat.card_congr eq.toEquiv).trans (by rw[hPcard,hre,hcfr])⟩
 have xj : ∃(w:Fin (n+1) × Ideal R) (aw bw:R⧸w.2^2),z8 w.1 w.2∧aw≠0∧bw≠0∧(∀x:R,qM (w.2^2) x=aw→x∈w.2)∧(∀y:R,qM (w.2^2) y=bw→y∉w.2)∧(∀hIw:I w.1≤w.2,(∀x:R,qM (w.2^2) x=aw→x∉I w.1) ∧ ∀(_:(w.2.map (qM (I w.1))).IsMaximal) [w.2.IsMaximal],z0w ctx (I w.1) w.2 hIw aw bw):=by
  by_cases hpos : ∃(j:Fin (n+1)) (M:Ideal R),z8 j M∧I j≤M ∧ ∃(_:M.IsMaximal) (_:(M.map (qM (I j))).IsMaximal),1≤z0v (I j) M
  ·obtain⟨jw,Mw,hcan,hIMw,hMwm,hMbm,hm1⟩:=hpos
   obtain⟨_,_,_,_,_,_,hrf,_,hcf,_⟩:=x9 jw Mw hIMw
   obtain⟨aw,bw,h1,h2,h3,h4,h5,h6⟩:=z0W ctx (I jw) Mw hIMw hm1
   exact⟨(jw,Mw),aw,bw,hcan,h1,h2,h3,h4,fun _=>⟨h5,fun _ _=>h6⟩⟩
  ·
   have hall0 : ∀(j:Fin (n+1)) (M:Ideal R) [M.IsMaximal],I j≤M → ∀(_:(M.map (qM (I j))).IsMaximal),z0v (I j) M=0:=by
    intro j M hMm hIM hMbm
    obtain⟨j₁,M₁,hcan₁,_,hM₁m,_,_,_,_,hIiff,hQ⟩:=xa j M
    have x8:=hIiff.mpr hIM
    obtain⟨_,_,_,hMb₁,_,_,hrf₁,_,hcf₁,_⟩:=x9 j₁ M₁ x8
    obtain⟨eQ,_,_⟩:=hQ hIM hMb₁ hMbm
    have xd:z0v (I j₁) M₁=0:=by
     by_contra hne;exact hpos ⟨j₁,M₁,hcan₁,x8,hM₁m,hMb₁, by omega⟩
    exact ym eQ.toRingEquiv xd
   have xi:I 0 = ⊤ ∨ (I 0).IsMaximal:=(x3 0).imp_right fun hp0=>by
    obtain⟨ch,hchL,hsp⟩:=(hchX 0).1 (I 0) hp0 le_rfl
    refine(yC ctx (Or.inr hp0) ch hsp
     ((hchX 0).2.1 ch hchL (I 0) ⟨⟨hp0,le_rfl⟩,fun _ h _=>h.2⟩ hsp).2
     (fun M _ hIM hsM=>?_) (fun M _ hIM hMb=>hall0 0 M hIM hMb)).resolve_left hp0.ne_top
    obtain⟨hb,hr⟩:=(hchX 0).2.2 ch hchL M hIM hsM
    exact⟨hb,hr.2.2.2.1⟩
   obtain⟨Mw,aw,bw,hcan0,hxnot,h1,h2,h3,h4⟩:=z06 (by omega) (I 0) xi
   exact⟨(0,Mw),aw,bw,hcan0,h1,h2,h3,h4,fun hI=>absurd hI hxnot⟩
 obtain⟨w,aw,bw,hw_can,haw0,hbw0,hawM,hbwM,hw_onX⟩:=xj
 have hwm:w.2.IsMaximal:=hw_can.1
 let ew:ℕ:=mK k (R⧸w.2)
 let x0:=zZ ctx I w aw bw
 have x2 : ∀(z:Fin (n+1) × Ideal R),z8 z.1 z.2 → ∀[Fintype (R⧸z.2^2)],
   let Vz:=R⧸z.2^2
   let e:=mK k (R⧸z.2)
   let Q:=fC k^e
   let Gz:=Finset.univ.filter (x0 z)
   0 < Gz.card ∧
   (z≠w → ¬I z.1≤z.2→1 - (Gz.card:ℝ) / ((fC Vz:ℝ)^2)≤2 / ((Q:ℝ)^(n+1))) ∧
   (z≠w → ∀(hI:I z.1≤z.2) (ch:ChartData (I z.1)),ch∈chX z.1→ch.s∉z.2→1 - (Gz.card:ℝ) / ((fC Vz:ℝ)^2)≤3 / ((Q:ℝ)^(ch.m+1))):=by
  intro z hz _ Vz e Q Gz
  have hzm:z.2.IsMaximal:=hz.1
  refine⟨?_,?_,?_⟩
  ·refine Finset.card_pos.mpr ?_
   by_cases hzw:z=w
   ·subst hzw
    refine⟨(aw,bw),a2.mpr ⟨sV _,?_⟩⟩
    dsimp only[x0,zZ];rw[dif_pos rfl];exact⟨rfl,rfl⟩
   ·by_cases hI:I z.1≤z.2
    ·obtain⟨_,_,_,hMbm,_,_,hrf,_,hcf,_⟩:=x9 z.1 z.2 hI
     obtain⟨a,b,ha0,hb0,hab⟩:=z1r ctx (I z.1) z.2 hI
     exact⟨(a,b),a2.mpr ⟨sV _, by
      simp only[x0,zZ,dif_neg hzw,dif_pos hI]
      exact⟨ha0,hb0,fun _ _ x y hx hy=>hab x y hx hy⟩⟩⟩
    ·obtain⟨_,_,hVcard⟩:=(x1 z.2).2
     have xh:2≤fC Vz:=by
      rw[←nF,hVcard]
      have:mF k (R⧸z.2):=ctx.maxIdeal_finite z.2
      have he1:1≤e:=BW
      exact le_trans fL
       ((Nat.le_self_pow (by omega) _).trans (Nat.le_self_pow (by omega) _))
     obtain⟨a,ha⟩:=Fintype.exists_ne_of_one_lt_card (by omega) (0:Vz)
     exact⟨(a,a),a2.mpr ⟨sV _, by
      simp[x0,zZ,dif_neg hzw,dif_neg hI,ha]⟩⟩
  ·intro hzw hnI
   obtain⟨hMbm,hrB⟩:=x5 z.2;obtain⟨_,_,hrf,hre,hcf,hcfr⟩:=hrB
   exact z1h ctx z.2 hre hcfr (x0 z)
    (fun ab=>by simp[x0,zZ,dif_neg hzw,dif_neg hnI])
  ·intro hzw hI ch hchL hsM
   obtain⟨hMbm,hrX⟩:=(hchX z.1).2.2 ch hchL z.2 hI hsM;obtain⟨_,_,hcf,hcfr,_,_⟩:=hrX
   obtain⟨hrf,hre⟩:=zG ctx (I z.1) z.2 hI
   refine z1n ctx (I z.1) z.2 hI hre hcfr (x0 z) fun ab=>?_
   simp only[x0,zZ,dif_neg hzw,dif_pos hI]
   exact⟨fun h=>⟨h.1,h.2.1,h.2.2 hzm hMbm⟩,fun h=>⟨h.1,h.2.1,fun _ _=>h.2.2⟩⟩
 have:(⊥ : Ideal R).IsPrime:=C2
 obtain⟨CB,hCB1,hCB⟩:=ctx.card_maxIdeals (p:=(⊥ : Ideal R))
  (ctx.exactDeg_hasDeg (ctx.exactDeg_bot n))
 have xe:=fun j:Fin (n+1)=>z0r ctx (I j) (x3 j)
  (chX j) (hchX j).2.1 (fun e he=>(hCB e he).1.toFinset)
  (fun e he M hM=>((hCB e he).1.mem_toFinset.mp hM).2)
 choose CX hCX using xe
 obtain⟨canonDeg,hmem_canonDeg,hcard_canonDeg⟩:=z0j
  (fun e he=>(hCB e he).1.toFinset)
  (fun e he M=>by simp only[b3];exact⟨fun h=>h.2,fun h=>⟨bot_le,h⟩⟩)
  (fun e he=>by
   have h:=(hCB e he).2
   rwa[BF,i4 _ (hCB e he).1] at h)
 obtain⟨badProb,hbp_eq⟩:=z17 (fun M _=>(x1 M).2.1) x0
 have x4 : ∀z,z8 z.1 z.2→0≤badProb z∧badProb z < 1:=fun z hz=>by
  have:z.2.IsMaximal:=hz.1
  have hFz:Nonempty (Fintype (R⧸z.2^2)):=⟨@fO _ (x1 z.2).2.1⟩
  obtain⟨_⟩:=hFz;have:Nonempty (R⧸z.2^2):=⟨0⟩
  exact z1t (x0 z) (x2 z hz).1 (hbp_eq z hz)
 obtain⟨Ctot,hdeg_sum⟩:=z0K (ew:=ew) I chX (fun j=>(hchX j).1) CX
  (fun e he=>(hCB e he).1.toFinset)
  (fun e he M h1 h2=>(hCB e he).1.mem_toFinset.mpr ⟨bot_le,h1,h2⟩)
  (fun j ch hL=>(hCX j).2 ch hL) canonDeg (fun e he z hz=>(hmem_canonDeg e he z).mp hz)
  hcard_canonDeg badProb (fun z hz=>(x4 z hz).1)
  (fun e he hew z hzc hnI=>by
   obtain⟨hcan,hfe⟩:=(hmem_canonDeg e he z).mp hzc
   have hzw:z≠w:=fun h=>by rw[h] at hfe;change ew=e at hfe;omega
   have:z.2.IsMaximal:=hcan.1
   have hFz:Nonempty (Fintype (R⧸z.2^2)):=⟨@fO _ (x1 z.2).2.1⟩
   obtain⟨_⟩:=hFz
   have h1:=(x2 z hcan).2.1 hzw hnI
   rw[hfe] at h1;rw[hbp_eq z hcan];exact_mod_cast h1)
  (fun e he hew z hzc hIz ch hL hsz=>by
   obtain⟨hcan,hfe⟩:=(hmem_canonDeg e he z).mp hzc
   have hzw:z≠w:=fun h=>by rw[h] at hfe;change ew=e at hfe;omega
   have:z.2.IsMaximal:=hcan.1
   have hFz:Nonempty (Fintype (R⧸z.2^2)):=⟨@fO _ (x1 z.2).2.1⟩
   obtain⟨_⟩:=hFz
   have h1:=(x2 z hcan).2.2 hzw hIz ch hL hsz
   rw[hfe] at h1;rwa[hbp_eq z hcan])
 exact⟨w,aw,bw,hw_can,haw0,hbw0,hawM,hbwM,hw_onX,z03 ctx hn I x6 xf
   (fun M _=>⟨(x1 M).1,(x1 M).2.1,(x1 M).2.2.1⟩)
   x0 badProb (fun z hz _ _=>hbp_eq z hz) x4 canonDeg hmem_canonDeg ew Ctot hdeg_sum⟩
private lemma z0c {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {n d:ℕ} {M:Ideal (MP (Fin n) k)} [hMm:M.IsMaximal]
  (hMb:(M.map (qM (⊥ : Ideal (MP (Fin n) k)))).IsMaximal)
  (hgt:d / (n+1) < mK k (MP (Fin n) k⧸M))
  {p q:MP (Fin n) k} (hnb : ¬zD ctx ⊥ d p q) :
  p∉M^2∧q∉M^2:=by
 let _:=hMb
 let P:=lP (M.map (qM (⊥ : Ideal (MP (Fin n) k))))
 have hg:ctx.IsGoodLocalPair P (qM _ (algebraMap _ P p))
   (qM _ (algebraMap _ P q)) :=
  eB fun h=>hnb ⟨M,hMm,hMb,bot_le,hgt,h⟩
 obtain⟨h1,h2,_⟩:=(ctx.isGoodLocalPair_def P _ _).mp hg
 have x0 : ∀{x},x∈M^2→qM (mI P^2) (algebraMap _ P x)=0 :=
  fun hx=>by
   change zv ⊥ M bot_le (qM (M^2) _)=0
   rw[a3.mpr hx,map_zero]
 exact⟨fun hm=>h1 (x0 hm),fun hm=>h2 (x0 hm)⟩
private lemma yp {k:Type u} [Field k] [Fintype k] (ctx:AllCtx k)
  {n:ℕ} {J M:Ideal (MP (Fin n) k)} [CN (M.map (qM J))]
  {p q:MP (Fin n) k}
  (hg:ctx.IsGoodLocalPair (lP (M.map (qM J)))
   (qM _ (algebraMap _ _ p)) (qM _ (algebraMap _ _ q))) :
  p∉J∧q∉J:=by
 let P:=lP (M.map (qM J))
 obtain⟨h1,h2,_⟩:=(ctx.isGoodLocalPair_def P _ _).mp hg
 have hz : ∀{x},x∈J→algebraMap (MP (Fin n) k) P x=0:=fun {x} hx=>by
  change algebraMap (MP (Fin n) k⧸J) P (qM J x)=0
  rw[a3.mpr hx,map_zero]
 exact⟨fun h=>h1 (by rw[hz h,map_zero]),fun h=>h2 (by rw[hz h,map_zero])⟩
private theorem z0i {k:Type u} [Field k] [Fintype k]
  (ctx:AllCtx k) {n:ℕ} (hn:2≤n)
  (I:Fin (n+1)→Ideal (MP (Fin n) k))
  (x2 : ∀j,aS k (MP (Fin n) k⧸I j))
  (x1 : ∀j,I j = ⊤ ∨ (I j).IsPrime)
  (x7 : ∀(j₁ j₂:Fin (n+1)) (g:MP (Fin n) k),g∈I j₁→zf j₁ j₂ g ∈
    (I j₂).map (algebraMap (MP (Fin n) k)
     (lA (z0 (k:=k) j₂ (X j₁)))))
  (x8 : ∃j₀:Fin (n+1),I j₀ ≠ ⊤) :
  ∃(d:ℕ) (f g:MP (Fin (n+1)) k),1≤d∧f.IsHomogeneous d∧g.IsHomogeneous d∧f≠0∧g≠0∧(∃(jw:Fin (n+1)) (Mw:Ideal (MP (Fin n) k)),Mw.IsMaximal∧z0 jw f∈Mw∧z0 jw g∉Mw)∧(∃jS:Fin (n+1),z0 jS f∉I jS)∧(∃jT:Fin (n+1),z0 jT g∉I jT)∧(∀j:Fin (n+1),aS k (MP (Fin n) k⧸iS {z0 j f})∧aS k (MP (Fin n) k⧸iS {z0 j g})∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f}))∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j g}))∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f,z0 j g})))∧(∀(j:Fin (n+1)) (M:Ideal (MP (Fin n) k)) (u:MP (Fin n) k),M.IsMaximal→I j≤M→z0 j f∈M→z0 j g∈M→u∉M→u*z0 j g∉I j⊔iS {z0 j f}):=by
 let R:=MP (Fin n) k
 have xg : ∀j,IsReduced (R⧸I j):=fun j=>(x1 j).elim
  (fun h=>by have:=b9.mpr h;infer_instance)
  (fun _=>by have:=qD (I j);infer_instance)
 have:aS k R:=⟨inferInstance,inferInstance⟩
 have:aS k (R⧸(⊥ : Ideal R)):=Algebra.Smooth.of_equiv (BB k R).symm
 have:IsReduced (R⧸(⊥ : Ideal R)):=by
  have:(⊥ : Ideal R).IsPrime:=C2
  have:=qD (⊥ : Ideal R);infer_instance
 obtain⟨chB,hcovB,_,hlocB⟩:=ctx.chart_cover (⊥ : Ideal R)
 have x6 : ∀(M:Ideal R) [M.IsMaximal],∃_:(M.map (qM (⊥ : Ideal R))).IsMaximal,mE (lP (M.map (qM (⊥ : Ideal R))))
     Ω[lP (M.map (qM (⊥ : Ideal R)))⁄k] ∧
    mF (lP (M.map (qM (⊥ : Ideal R))))
     Ω[lP (M.map (qM (⊥ : Ideal R)))⁄k] ∧
    mF k
     (rF (lP (M.map (qM (⊥ : Ideal R))))) :=
  fun M hMm=>by
   obtain⟨ch,hL,hs⟩:=hcovB M hMm.isPrime bot_le
   obtain⟨hb,hr⟩:=hlocB ch hL M bot_le hs
   exact⟨hb,hr.1,hr.2.1,(zG ctx ⊥ M bot_le).1⟩
 have x3 : ∀(j:Fin (n+1)) (M:Ideal R) [M.IsMaximal],I j≤M → ∃_:(M.map (qM (I j))).IsMaximal,mE (lP (M.map (qM (I j))))
     Ω[lP (M.map (qM (I j)))⁄k] ∧
    mF (lP (M.map (qM (I j))))
     Ω[lP (M.map (qM (I j)))⁄k] ∧
    mF k
     (rF (lP (M.map (qM (I j))))) :=
  fun j M hMm hIM=>by
   let _:=x2 j;let _:=xg j
   obtain⟨chX,hcX,_,hlX⟩:=ctx.chart_cover (I j)
   obtain⟨ch,hL,hs⟩:=hcX M hMm.isPrime hIM
   obtain⟨hb,hr⟩:=hlX ch hL M hIM hs
   exact⟨hb,hr.1,hr.2.1,(zG ctx (I j) M hIM).1⟩
 have x4 : ∀(j₂:Fin (n+1)) (M₂:Ideal R) [M₂.IsMaximal],∃(j₁:Fin (n+1)) (M₁:Ideal R),z8 j₁ M₁ ∧ ∃(_:M₁.IsMaximal) (e:lP M₁≃ₐ[k] lP M₂)
     (u:(lP M₂)ˣ),
     (∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(u:lP M₂)^d*e (algebraMap _ _ (z0 j₁ f))=algebraMap _ _ (z0 j₂ f)) ∧
     mK k (R⧸M₁)=mK k (R⧸M₂) ∧
     (I j₁≤M₁↔I j₂≤M₂) ∧
     (I j₂≤M₂ → ∀(_:(M₁.map (qM (I j₁))).IsMaximal)
      (_:(M₂.map (qM (I j₂))).IsMaximal),
      ∃(eQ:lP (M₁.map (qM (I j₁)))≃ₐ[k]
         lP (M₂.map (qM (I j₂))))
       (uQ:(lP (M₂.map (qM (I j₂))))ˣ),
       ∀(d:ℕ) (f:MP (Fin (n+1)) k),f.IsHomogeneous d→(uQ:lP (M₂.map (qM (I j₂))))^d*eQ (algebraMap _ _ (z0 j₁ f))=algebraMap _ _ (z0 j₂ f)):=fun j₂ M₂ hM₂m=>by
  obtain⟨j₁,hj₁,hmin⟩:=z0E (fun j'=>z0 j₂ (X j')∉M₂)
   ⟨j₂,fun hm=>hM₂m.ne_top (iE M₂
    (z1 (k:=k) j₂▸hm) isUnit_one)⟩
  obtain⟨M₁,hM₁m,e,u,_,hde,hXj,hfr,hIi,hQ⟩:=ye ctx I x7 j₁ j₂ M₂ hj₁
  exact⟨j₁,M₁,⟨hM₁m,fun j' hj'=>(hXj j').mpr
   (eB fun h=>hmin j' hj' h)⟩,hM₁m,e,u,hde,hfr,hIi,hQ⟩
 obtain⟨jX,hj₀ne⟩:=x8
 obtain⟨MX,hMXm,hIMX⟩:=iX (I jX) hj₀ne
 obtain⟨w,aw,bw,hw_can,haw0,hbw0,hawM,hbwM,hw_onX,d,f,g,hd1,hew_le,hcanon_good,hhigh_bot,hhigh_X⟩:=yW ctx hn I x2 x1 x7
 have hwm:w.2.IsMaximal:=hw_can.1
 obtain⟨hfw_eq,hgw_eq⟩:qM (w.2^2) (z0 w.1 f.1)=aw∧qM (w.2^2) (z0 w.1 g.1)=bw:=by
  simpa only[zZ,↓reduceDIte] using hcanon_good w hw_can hew_le
 have xf:z0 w.1 f.1∈w.2:=hawM _ hfw_eq
 have xc:z0 w.1 g.1∉w.2:=hbwM _ hgw_eq
 have xe:f.1≠0:=fun h0=>haw0 (by rw[←hfw_eq,h0,map_zero,map_zero])
 have xd:g.1≠0:=fun h0=>xc (by rw[h0,map_zero];exact w.2.zero_mem)
 have x9 : ∀(j:Fin (n+1)) (M:Ideal R) [M.IsMaximal],z0 j f.1∉M^2∧z0 j g.1∉M^2:=fun j M hMm=>by
  by_cases hle:mK k (R⧸M)≤d / (n+1)
  ·obtain⟨j₁,M₁,hcan₁,hM₁m,e,u,hde,hfr,_,_⟩:=x4 j M
   have hjg:=hcanon_good (j₁,M₁) hcan₁ (show mK k (R⧸M₁)≤d / (n+1) by omega)
   have hnz₁:qM (M₁^2) (z0 j₁ f.1)≠0∧qM (M₁^2) (z0 j₁ g.1)≠0:=by
    dsimp only[zZ] at hjg
    by_cases hzw:(j₁,M₁)=w
    ·subst hzw;exact⟨hfw_eq.symm▸haw0,hgw_eq.symm▸hbw0⟩
    ·rw[dif_neg hzw] at hjg
     by_cases hI:I j₁≤M₁
     ·rw[dif_pos hI] at hjg;exact⟨hjg.1,hjg.2.1⟩
     ·rw[dif_neg hI] at hjg;exact hjg
   exact⟨yc e.toRingEquiv (u^d)
     (by rw[Units.val_pow_eq_pow_val];exact(hde d f.1 f.2).symm) hnz₁.1,
    yc e.toRingEquiv (u^d)
     (by rw[Units.val_pow_eq_pow_val];exact(hde d g.1 g.2).symm) hnz₁.2⟩
  ·
   obtain⟨hMbm,_⟩:=x6 M
   exact z0c ctx hMbm (not_le.mp hle) (hhigh_bot j)
 have x0 : ∀(j:Fin (n+1)) (M:Ideal R) [M.IsMaximal],I j≤M → ∀(_:(M.map (qM (I j))).IsMaximal),ctx.IsGoodLocalPair (lP (M.map (qM (I j))))
     (qM _ (algebraMap R _ (z0 j f.1)))
     (qM _ (algebraMap R _ (z0 j g.1))):=fun j M hMm hIM hMbm=>by
  by_cases hle:mK k (R⧸M)≤d / (n+1)
  ·obtain⟨j₁,M₁,hcan₁,hM₁m,_,_,_,hfr,hIiff,hQ⟩:=x4 j M
   have x5:I j₁≤M₁:=hIiff.mpr hIM
   obtain⟨hMb₁,_⟩:=x3 j₁ M₁ x5
   obtain⟨eQ,uQ,hdeQ⟩:=hQ hIM hMb₁ hMbm
   have hjg:=hcanon_good (j₁,M₁) hcan₁ (show mK k (R⧸M₁)≤d / (n+1) by omega)
   have hg₁:ctx.IsGoodLocalPair (lP (M₁.map (qM (I j₁))))
     (qM _ (algebraMap R _ (z0 j₁ f.1)))
     (qM _ (algebraMap R _ (z0 j₁ g.1))):=by
    by_cases hzw:(j₁,M₁)=w
    ·subst hzw
     exact(hw_onX x5).2 hMb₁ _ _ hfw_eq hgw_eq
    ·simp only[zZ,dif_neg hzw,dif_pos x5] at hjg
     exact hjg.2.2 hM₁m hMb₁ _ _ rfl rfl
   exact(yM ctx eQ.toRingEquiv (uQ^d)
    (by rw[Units.val_pow_eq_pow_val];exact hdeQ d f.1 f.2)
    (by rw[Units.val_pow_eq_pow_val];exact hdeQ d g.1 g.2)).mp hg₁
  ·exact eB fun h=>hhigh_X j ⟨M,hMm,hMbm,hIM,not_le.mp hle,h⟩
 have xa : ∃jS,z0 jS f.1∉I jS:=by
  by_cases hIw:I w.1≤w.2
  ·exact⟨w.1,(hw_onX hIw).1 _ hfw_eq⟩
  ·obtain⟨hMbX,_⟩:=x3 jX MX hIMX
   exact⟨jX,(yp ctx (x0 jX MX hIMX hMbX)).1⟩
 have xb : ∃jT,z0 jT g.1∉I jT:=by
  by_cases hIw:I w.1≤w.2
  ·exact⟨w.1,fun hgI=>xc (hIw hgI)⟩
  ·obtain⟨hMbX,_⟩:=x3 jX MX hIMX
   exact⟨jX,(yp ctx (x0 jX MX hIMX hMbX)).2⟩
 refine⟨d,f.1,g.1,hd1,f.2,g.2,xe,xd,⟨w.1,w.2,hwm,xf,xc⟩,xa,xb,z0z ctx I f.1 g.1 x2
   x6
   x3
   x9 x0,
  fun j M u _ hIM hfM hgM huM =>
   let ⟨hMbm,_⟩:=x3 j M hIM
   z0P ctx hIM hfM hgM huM (x0 j M hIM hMbm)⟩
end N5
private noncomputable def z1R (k:Type u) [Field k] [Fintype k]:N5.AllCtx k where
 IsGoodLocalPair:=N2.IsGoodLocalPair
 isGoodLocalPair_def _ _ _ _ _:=Iff.rfl
 quotDim:=N1.quotDim
 quotDim_def _ _:=rfl
 HasDeg:=N1.HasDeg
 ExactDeg c I:=N3.ExactDeg (yQ k) c I
 exactDeg_hasDeg:=fun h j hj=>h.1 j hj
 exactDeg_not_zero:=fun h h0=>h.2 0 (CQ _) fun j hj=>h0 j hj
 exactDeg_unique:=fun h1 h2=>N3.exactDeg_unique (yQ k) h1 h2
 exactDeg_bot:=fun n=>N3.exactDeg_bot (yQ k) n
 hdegQ:=N1.hdegQ
 hdegQ_nonneg:=fun h=>N1.hdegQ_nonneg h
 isMaximal_of_hasDeg_zero:=fun {_ _} _ h=>N1.isMaximal_of_hasDeg_zero h
 quotDim_ge_of_not_zero:=fun {_ _} _ h=>N1.zu h
 hasDeg_slice:=fun {_ _ _ _} _ h {_} hD hp=>N1.hasDeg_slice h hD hp
 hdegQ_sum_incomparable:=fun h F h1 h2 h3=>N1.hdegQ_sum_incomparable h F h1 h2 h3
 exactDeg_slice_min:=fun {_ _ _} _ hp {_} hu {_} hq =>
  N3.zB (yQ k) hp hu hq
 restrict_mk_surj:=fun {_} J _ {_} hd=>N1.y5 J hd
 restrict_finite:=N4.zm
 maxIdeal_finite:=fun M _=>N3.zt M
 card_maxIdeals:=fun {_ _ _} _ h=>N3.y3 (yQ k) h
 formallySmooth_single:=N2.yt
 formallySmooth_pair:=N2.yU
 smooth_of_forall_max:=N2.y4
 card_good_bounds:=N2.y0
 card_offX_bounds:=N2.z0t
 exists_witness:=N2.yV
 chart_cover:=by
  intro n I _ _
  have:PerfectField k:=inferInstance
  obtain⟨ecs,hcov⟩:=N3.z07 I
  let x0:N3.EtaleChart I→N5.ChartData I:=fun ec =>
   ⟨ec.s,ec.m,ec.coord,ec.chartNum,ec.degBound,ec.totalDegree_chartNum_le,fun l h₀ g g₀=>ec.chartNum_frobenius l h₀ g g₀⟩
  refine⟨ecs.map x0,fun q hqp hIq=>?_,fun ch hch p hp hs=>?_,fun ch hch M _ hIM hs=>?_⟩
  ·obtain⟨ec,hec,hs⟩:=hcov q hqp hIq
   exact⟨x0 ec,List.mem_map.mpr ⟨ec,hec,rfl⟩,hs⟩
  ·obtain⟨ec,_,rfl⟩:=List.mem_map.mp hch
   exact ec.exactDeg_minimalPrime (yQ k) hp hs
  ·obtain⟨ec,_,rfl⟩:=List.mem_map.mp hch
   exact ec.local_criteria (yQ k) hIM hs
 frob_bound:=fun {_} _ hp {_ _ _ _ _} hd hD _ coord Q₀ hQ₀ {_} hB₀ hBsum s' L hLd hLf =>
  N4.z0p (z1I k) hp hd hD coord Q₀ hQ₀ hB₀ hBsum s' L hLd hLf
 exp_decay:=fun C hC m K hK {_} hε =>
  N4.yE fL C hC m K hK hε
namespace N6
open scoped BigOperators TensorProduct
open AlgebraicGeometry CategoryTheory Limits MvPolynomial IsLocalRing OMA.S_mo_242320 N5
private structure P5Ctx.{v}:Prop where
  not_mem_sq : ∀{K:Type v} [Field K] (P:Type v) [CommRing P] [IsLocalRing P] [Algebra K P]
    [IsDomain P] [aF K P] [mE P Ω[P⁄K]] [mF P Ω[P⁄K]]
    (a:P),a≠0→aF K (P⧸iS {a})→a∉mI P^2
  exists_pair : ∀{k:Type v} [Field k] [Fintype k] {n:ℕ},2≤n → ∀(I:Fin (n+1)→Ideal (MP (Fin n) k)),(∀j,aS k (MP (Fin n) k⧸I j))→(∀j,I j = ⊤ ∨ (I j).IsPrime)→(∀(j₁ j₂:Fin (n+1)) (g:MP (Fin n) k),g∈I j₁→zf j₁ j₂ g∈(I j₂).map (algebraMap (MP (Fin n) k)
          (lA (z0 (k:=k) j₂ (X j₁))))) →
      (∃j₀:Fin (n+1),I j₀ ≠ ⊤) →
      ∃(d:ℕ) (f g:MP (Fin (n+1)) k),1≤d∧f.IsHomogeneous d∧g.IsHomogeneous d∧f≠0∧g≠0∧(∃(jw:Fin (n+1)) (Mw:Ideal (MP (Fin n) k)),Mw.IsMaximal∧z0 jw f∈Mw∧z0 jw g∉Mw)∧(∃jS:Fin (n+1),z0 jS f∉I jS)∧(∃jT:Fin (n+1),z0 jT g∉I jT)∧(∀j:Fin (n+1),aS k (MP (Fin n) k⧸iS {z0 j f})∧aS k (MP (Fin n) k⧸iS {z0 j g})∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f}))∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j g}))∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f,z0 j g})))∧(∀(j:Fin (n+1)) (M:Ideal (MP (Fin n) k)) (u:MP (Fin n) k),M.IsMaximal→I j≤M→z0 j f∈M→z0 j g∈M→u∉M→u*z0 j g∉I j⊔iS {z0 j f})
private noncomputable def z2 (F:Type u) [Field F] (n:ℕ) (j:Fin (n+1)):letI:GradedAlgebra (coordGrading F n):=a8
    oA (coordGrading F n) (X j)≃+* MP (Fin n) F:=by
  letI:GradedAlgebra (coordGrading F n):=a8
  let 𝒜:=coordGrading F n
  have hxj:(X j:MP (Fin (n+1)) F)∈𝒜 1:=Ct F j
  have hux:IsUnit (z0 (k:=F) j (X j)):=by rw[z1];exact isUnit_one
  let x2:lA (X j:MP (Fin (n+1)) F)→+* MP (Fin n) F:=f8 (X j) hux
  let fwd:oA 𝒜 (X j)→+* MP (Fin n) F :=
    { toFun:=fun z=>x2 z.val
      map_one':=by rw[oO,map_one]
      map_mul':=fun a b=>by rw[oU,map_mul]
      map_zero':=by rw[oZ,map_zero]
      map_add':=fun a b=>by rw[oD,map_add]}
  have x0 : ∀(d:ℕ) (f:MP (Fin (n+1)) F) (hf:f∈𝒜 (d • 1)),fwd (oM 𝒜 hxj d f hf)=z0 j f:=fun d f hf=>by
    let den:a5 (X j:MP (Fin (n+1)) F):=⟨X j^d,d,rfl⟩
    change x2 (lM f den)=z0 j f
    rw[lE]
    refine(jL (M:=a5 (X j))
      (S:=lA (X j)) _ f (z0 j f) den).mpr ?_
    change z0 j f=z0 j (X j^d)*z0 j f
    rw[map_pow,z1,one_pow,one_mul]
  let x3:F→+* oA 𝒜 (X j):=(Ab 𝒜 (a5 (X j))).comp (algebraMap F (𝒜 0))
  have x5 : ∀c:F,(x3 c).val=algebraMap _ _ (C c):=fun c=>by
    exact Localization.mk_one_eq_algebraMap (C c)
  have hxr : ∀r:Fin n,X (j.succAbove r)∈𝒜 (1 • 1):=fun r=>by
    change (X (j.succAbove r)).IsHomogeneous (1 • 1)
    rw[smul_eq_mul,mul_one];exact Ct F (j.succAbove r)
  let bwd:MP (Fin n) F→+* oA 𝒜 (X j):=eval₂Hom x3 fun r=>oM 𝒜 hxj 1 (X (j.succAbove r)) (hxr r)
  have hri:fwd.comp bwd=RingHom.id _:=ringHom_ext' (CZ fun c=>by
        change x2 (bwd (C c)).val=C c
        rw[eval₂Hom_C,x5,f7];exact(z0 j).commutes c)
      fun r=>by
        change fwd (bwd (X r))=X r
        rw[eval₂Hom_X',x0 1 _ (hxr r),zh]
  refine⟨⟨fwd.toFun,bwd.toFun,fun z=>?_,fun p=>rG hri p⟩,fwd.map_mul',fwd.map_add'⟩
  obtain⟨d,f,hf,rfl⟩:=oS 𝒜 hxj z
  have hfd:f.IsHomogeneous d:=by change f.IsHomogeneous (d • 1) at hf;rwa[smul_eq_mul,mul_one] at hf
  change bwd (fwd (oM 𝒜 hxj d f hf))=_
  rw[x0];apply oV (a5 (X j:MP (Fin (n+1)) F))
  let ι:=algebraMap (MP (Fin (n+1)) F) (lA (X j:MP (Fin (n+1)) F))
  have hxu:IsUnit (ι (X j)):=@jW (MP (Fin (n+1)) F) _
    (a5 (X j)) (lA (X j)) _ _ _ ⟨X j,1,pow_one _⟩
  refine(hxu.pow d).mul_left_cancel ?_
  have x7:ι (X j)^d*(oM 𝒜 hxj d f hf).val=ι f:=by
    let den:a5 (X j:MP (Fin (n+1)) F):=⟨X j^d,d,rfl⟩
    rw[←map_pow];change ι (X j^d)*lM f den=ι f
    rw[lE];exact jK _ f den
  let vH:oA 𝒜 (X j)→+* lA (X j:MP (Fin (n+1)) F) :=
    { toFun:=fun w=>w.val
      map_one':=oO
      map_mul':=fun _ _=>oU _ _
      map_zero':=oZ
      map_add':=fun _ _=>oD _ _}
  rw[x7,←map_pow];conv_rhs=>rw[f.as_sum]
  conv_lhs=>rw[f.as_sum]
  change ι (X j^d)*vH (bwd ((z0 j) (∑ x∈f.support,mO x (coeff x f))))=_
  simp only[map_sum,f9]
  refine sC rfl fun e he=>?_
  have hed:(e.sum fun _ m=>m)=d:=by
    simpa[dW,dM] using hfd (b2.mp he)
  let b:=zg j e
  have hbs:(b.sum fun _ m=>m)≤d:=by
    have hs:=yo j e;rw[hed] at hs;change (b.sum fun _ m=>m)+e j=d at hs;omega
  rw[zC,show bwd (mO b (coeff e f))=x3 (coeff e f)*b.prod (fun r m=>bwd (X r)^m) by
        dsimp only[bwd];rw[coe_eval₂Hom,eval₂_monomial];simp only[eval₂_X],
    map_mul,show vH (x3 (coeff e f))=(x3 (coeff e f)).val from rfl,x5]
  let d1b:a5 (X j:MP (Fin (n+1)) F):=⟨X j,1,pow_one _⟩
  have x1:vH (b.prod fun r m=>bwd (X r)^m) = ∏ r:Fin n,(lM (X (j.succAbove r)) d1b:lA (X j))^b r:=by
    rw[i6 b (g7 _) _ (fun _ _=>pow_zero _)]
    change vH (∏ r:Fin n,(bwd (X r))^b r)=_
    simp only[map_prod,map_pow]
    refine sP rfl fun r _=>congrArg (· ^ b r) ?_
    dsimp only[vH,bwd];rw[eval₂Hom_X']
    let d1a:a5 (X j:MP (Fin (n+1)) F):=⟨X j^1,1,rfl⟩
    change lM (X (j.succAbove r)) d1a=lM (X (j.succAbove r)) d1b
    congr 1;exact eU (pow_one _)
  rw[x1]
  have x4:ι (X j^(b.sum fun _ m=>m)) * ∏ r:Fin n,(lM (X (j.succAbove r)) d1b:lA (X j))^b r=ι (∏ r:Fin n,X (j.succAbove r)^b r):=by
    rw[Finsupp.sum_of_support_subset b (g7 _) _ (fun _ _=>rfl),←Finset.prod_pow_eq_pow_sum,map_prod,←Finset.prod_mul_distrib,map_prod]
    refine sP rfl fun r _=>?_
    rw[map_pow,←mul_pow,map_pow];congr 1
    change lM (X j) 1*lM (X (j.succAbove r)) d1b=lM (X (j.succAbove r)) 1
    rw[Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    exact⟨1, by simp only[d1b,OneMemClass.coe_one,one_mul]⟩
  have x6:(X j:MP (Fin (n+1)) F)^d=X j^(d - (b.sum fun _ m=>m))*X j^(b.sum fun _ m=>m):=by
    rw[←pow_add,BU hbs]
  let pr:=∏ r:Fin n,(lM (X (j.succAbove r)) d1b:lA (X j))^b r
  calc ι (X j^d)*(ι (C (coeff e f))*pr)
      = ι (C (coeff e f))*ι (X j^(d - (b.sum fun _ m=>m)))*(ι (X j^(b.sum fun _ m=>m))*pr):=by rw[x6,map_mul];ring
    _=ι (C (coeff e f)*X j^(d - (b.sum fun _ m=>m)) * ∏ r:Fin n,X (j.succAbove r)^b r):=by rw[x4,map_mul,map_mul]
    _=ι (mO e (coeff e f)):=by
        congr 1
        have hmon:mO (y1 j d b) (coeff e f)=C (coeff e f)*X j^(d - (b.sum fun _ m=>m)) * ∏ r:Fin n,X (j.succAbove r)^b r:=by
          dsimp only[y1]
          rw[add_comm (dG j _) _,monomial_add_single,monomial_eq,Finsupp.prod_mapDomain_index (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _),i6 b (g7 _) _ (fun _ _=>pow_zero _)]
          ring
        rw[←hmon,zQ j hed]
private lemma zw (F:Type u) [Field F] (n d:ℕ) (j:Fin (n+1))
  (f:MP (Fin (n+1)) F) (hf:f∈coordGrading F n (d • 1)) :
  letI:GradedAlgebra (coordGrading F n):=a8
  z2 F n j
   (oM (coordGrading F n) (Ct F j) d f hf) =
   z0 j f:=by
 let:GradedAlgebra (coordGrading F n):=a8
 have hux:IsUnit (z0 (k:=F) j (X j)):=by rw[z1];exact isUnit_one
 let den:a5 (X j:MP (Fin (n+1)) F):=⟨X j^d,d,rfl⟩
 have hxj:(X j:MP (Fin (n+1)) F)∈coordGrading F n 1:=Ct F j
 dsimp only[z2,RingEquiv.coe_mk,Equiv.coe_fn_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
 change f8 (X j) hux (lM f den)=z0 j f
 rw[lE]
 refine(jL (M:=a5 (X j))
  (S:=lA (X j)) _ f (z0 j f) den).mpr ?_
 change z0 j f=z0 j (X j^d)*z0 j f
 rw[map_pow,z1,one_pow,one_mul]
private lemma z02 (F:Type u) [Field F] (n:ℕ) (j:Fin (n+1)) (c:F):letI:GradedAlgebra (coordGrading F n):=a8
  z2 F n j
   (Ab (coordGrading F n)
    (a5 (X j)) (algebraMap F (coordGrading F n 0) c))=C c:=by
 let:GradedAlgebra (coordGrading F n):=a8
 have hux:IsUnit (z0 (k:=F) j (X j)):=by rw[z1];exact isUnit_one
 have hv:((Ab (coordGrading F n)
   (a5 (X j))) (algebraMap F (coordGrading F n 0) c)).val =
   algebraMap _ (lA (X j)) (C c):=Localization.mk_one_eq_algebraMap (C c)
 dsimp only[z2,RingEquiv.coe_mk,Equiv.coe_fn_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]
 rw[hv,f7];exact(z0 j).commutes c
private noncomputable def z3 (F:Type u) [Field F] (n:ℕ) (j:Fin (n+1)):Γ(projectiveSpace F n,(coordChart F n j).1)≃+* MP (Fin n) F:=letI:GradedAlgebra (coordGrading F n):=a8
 (Bd (coordGrading F n) (X j) (Ct F j)
  nO).symm.commRingCatIsoToRingEquiv.trans (z2 F n j)
private lemma zi (F:Type u) [Field F] (n d:ℕ)
  (f:MP (Fin (n+1)) F) (hf:f.IsHomogeneous d) (j:Fin (n+1)) :
  z3 F n j (chartSection F n d f hf j)=z0 j f:=by
 let:GradedAlgebra (coordGrading F n):=a8
 let 𝒜:=coordGrading F n
 let iso:=Bd 𝒜 (X j) (Ct F j) nO
 have hf':f∈𝒜 (d • 1):=(smul_eq_mul d 1).trans (Nat.mul_one d) |>.symm▸(hf:f∈𝒜 d)
 change z2 F n j (iso.inv (iso.hom (oM 𝒜 _ d f hf')))=_
 rw[Iso.hom_inv_id_apply];exact zw F n d j f hf'
private lemma z0g (F:Type u) [Field F] (n:ℕ):(⨆ j:Fin (n+1),(coordChart F n j).1) = ⊤:=by
 let:GradedAlgebra (coordGrading F n):=a8
 refine Proj.iSup_basicOpen_eq_top (coordGrading F n) X fun p hp=>?_
 have hp0:coeff 0 p=0:=by
  have h0:homogeneousComponent 0 p=0:=by
   have:=(HomogeneousIdeal.mem_irrelevant_iff (coordGrading F n) p).mp hp
   rw[GradedRing.proj_apply] at this
   exact(decomposition.decompose'_apply p 0).symm.trans this
  simpa[coeff_homogeneousComponent] using congrArg (coeff 0) h0
 rw[p.as_sum];refine iN _ fun e he=>?_
 have he0:e≠0:=fun h=>(b2.mp he) (h▸hp0)
 have ⟨j,hj⟩ : ∃j:Fin (n+1),e j≠0:=by
  by_contra hall;push Not at hall;exact he0 (Finsupp.ext hall)
 have x0:mO e (coeff e p)=X j*mO (e - dG j 1) (coeff e p):=by
  rw[X,monomial_mul,one_mul,add_tsub_cancel_of_le
   (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hj))]
 rw[x0];exact iR _ _ (iB (Set.mem_range_self j))
private noncomputable def zb (F:Type u) [Field F] (n:ℕ) (j₁ j₂:Fin (n+1)):(projectiveSpace F n).affineOpens:=letI:GradedAlgebra (coordGrading F n):=a8
 ⟨Proj.basicOpen (coordGrading F n) (X j₁*X j₂),Proj.isAffineOpen_basicOpen (coordGrading F n) (X j₁*X j₂)
   (show(X j₁*X j₂).IsHomogeneous (1+1) from(Ct F j₁).mul (Ct F j₂)) (by omega)⟩
private lemma z7 (F:Type u) [Field F] (n:ℕ) (j₁ j₂:Fin (n+1)):(zb F n j₁ j₂).1=(coordChart F n j₁).1⊓(coordChart F n j₂).1 :=
 let:GradedAlgebra (coordGrading F n):=a8
 ProjectiveSpectrum.basicOpen_mul (coordGrading F n) (X j₁) (X j₂)
private lemma zS (F:Type u) [Field F] (n:ℕ) (j₁ j₂:Fin (n+1)) : ∃e:Γ(projectiveSpace F n,(zb F n j₁ j₂).1)≃+* lA (z0 (k:=F) j₂ (X j₁)),(∀x:Γ(projectiveSpace F n,(coordChart F n j₁).1),e ((projectiveSpace F n).presheaf.map
          (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_left)).op x) =
          zf j₁ j₂ (z3 F n j₁ x)) ∧
      (∀y:Γ(projectiveSpace F n,(coordChart F n j₂).1),e ((projectiveSpace F n).presheaf.map
          (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_right)).op y) =
          algebraMap _ _ (z3 F n j₂ y)):=by
  let:GradedAlgebra (coordGrading F n):=a8
  let 𝒜:=coordGrading F n
  let R:=MP (Fin n) F
  let u:=z0 (k:=F) j₂ (X j₁)
  let L:=lA u
  have hx₁:(X j₁:MP (Fin (n+1)) F)∈𝒜 1:=Ct F j₁
  have x1:(X j₂:MP (Fin (n+1)) F)∈𝒜 1:=Ct F j₂
  have x2:(X j₁*X j₂:MP (Fin (n+1)) F)∈𝒜 2:=hx₁.mul x1
  let toL:MP (Fin (n+1)) F→+* L:=(algebraMap R L).comp (z0 (k:=F) j₂).toRingHom
  have huL:IsUnit (toL (X j₁*X j₂)):=by
    change IsUnit (algebraMap R L (z0 j₂ (X j₁*X j₂)))
    rw[map_mul,z1,mul_one];exact @jW R _ (a5 u) L _ _ _ ⟨u,1,pow_one u⟩
  have xc : ∀y:a5 (X j₁*X j₂:MP (Fin (n+1)) F),IsUnit (toL y.1) :=
    fun ⟨_,m,hm⟩=>by dsimp only at hm ⊢;rw[←hm,map_pow];exact huL.pow m
  let x0:lA (X j₁*X j₂:MP (Fin (n+1)) F)→+* L:=a7 (M:=a5 (X j₁*X j₂:MP (Fin (n+1)) F))
      (g:=toL) xc
  let fwd:oA 𝒜 (X j₁*X j₂)→+* L :=
    { toFun:=fun z=>x0 z.val
      map_one':=by rw[oO,map_one]
      map_mul':=fun a b=>by rw[oU,map_mul]
      map_zero':=by rw[oZ,map_zero]
      map_add':=fun a b=>by rw[oD,map_add]}
  let am₁:oA 𝒜 (X j₁)→+* oA 𝒜 (X j₁*X j₂):=oW 𝒜 x1 rfl
  let am₂:oA 𝒜 (X j₂)→+* oA 𝒜 (X j₁*X j₂):=oW 𝒜 hx₁ (mul_comm (X j₁) (X j₂))
  let g₂:R→+* oA 𝒜 (X j₁*X j₂):=am₂.comp (z2 F n j₂).symm.toRingHom
  have x6 : ∀d (f:MP (Fin (n+1)) F) (hf:f∈𝒜 (d • 1)),fwd (am₂ (oM 𝒜 x1 d f hf))=algebraMap R L (z0 j₂ f) :=
    fun d f hf=>by
      let den:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^d,d,rfl⟩
      have xa:(am₂ (oM 𝒜 x1 d f hf)).val=lM (f*X j₁^d) den:=by
        dsimp only[am₂];rw[oK];rfl
      change x0 (am₂ (oM 𝒜 x1 d f hf)).val=_
      rw[xa,lE]
      refine(jL (M:=a5 (X j₁*X j₂))
        (S:=lA (X j₁*X j₂)) _ _ _ den).mpr ?_
      have x8 : ∀q,toL q=algebraMap R L (z0 j₂ q):=fun _=>rfl
      change toL (f*X j₁^d)=toL ((X j₁*X j₂)^d)*algebraMap R L (z0 j₂ f)
      simp only[x8,map_mul,map_pow,z1,mul_one];ring
  have x3 : ∀d (f:MP (Fin (n+1)) F) (hf:f∈𝒜 (d • 1)),fwd (am₁ (oM 𝒜 hx₁ d f hf))=jI u^d*algebraMap R L (z0 j₂ f) :=
    fun d f hf=>by
      have x8 : ∀q,toL q=algebraMap R L (z0 j₂ q):=fun _=>rfl
      let den:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^d,d,rfl⟩
      have xa:(am₁ (oM 𝒜 hx₁ d f hf)).val=lM (f*X j₂^d) den:=by
        dsimp only[am₁];rw[oK];rfl
      change x0 (am₁ (oM 𝒜 hx₁ d f hf)).val=_
      rw[xa,lE]
      refine(jL (M:=a5 (X j₁*X j₂))
        (S:=lA (X j₁*X j₂)) _ _ _ den).mpr ?_
      change toL (f*X j₂^d)=toL ((X j₁*X j₂)^d)*_
      simp only[x8,map_mul,map_pow,z1,mul_one,one_pow]
      rw[←mul_assoc,←mul_pow,show algebraMap R L (z0 j₂ (X j₁))=algebraMap R L u from rfl,jV u,one_pow,one_mul]
  have x5:fwd.comp g₂=algebraMap R L:=CZ fun p=>by
    obtain⟨d,f,hf,hmk⟩:=oS 𝒜 x1
      ((z2 F n j₂).symm p)
    have hp:z0 j₂ f=p:=by
      rw[←zw F n d j₂ f hf,hmk,rE]
    change fwd (am₂ ((z2 F n j₂).symm p))=algebraMap R L p
    rw[←hmk,x6,hp]
  have x7:fwd.comp (am₁.comp (z2 F n j₁).symm.toRingHom)=(zf j₁ j₂).toRingHom:=ringHom_ext' (CZ fun c=>by
      have hmk:(z2 F n j₁).symm (C c)=oM 𝒜 hx₁ 0 (C c)
            (show(C c:MP (Fin (n+1)) F)∈𝒜 (0 • 1) by
              change (C c).IsHomogeneous (0 • 1);simpa using isHomogeneous_C _ c) :=
        (z2 F n j₁).injective (by
          rw[rE,zw];exact((z0 j₁).commutes c).symm)
      change fwd (am₁ ((z2 F n j₁).symm (C c)))=zf j₁ j₂ (C c)
      rw[hmk,x3,pow_zero,one_mul]
      exact(congrArg (algebraMap R L) ((z0 j₂).commutes c)).trans
        ((zf j₁ j₂).commutes c).symm)
    fun r=>by
      have hmk:(z2 F n j₁).symm (X r)=oM 𝒜 hx₁ 1 (X (j₁.succAbove r))
            (show(X (j₁.succAbove r):MP (Fin (n+1)) F)∈𝒜 (1 • 1) by
              change (X (j₁.succAbove r)).IsHomogeneous (1 • 1)
              simpa using Ct F (j₁.succAbove r)) :=
        (z2 F n j₁).injective (by
          rw[rE,zw,zh])
      change fwd (am₁ ((z2 F n j₁).symm (X r)))=zf j₁ j₂ (X r)
      rw[hmk,x3,pow_one];simp[zf];rfl
  have xb:(z2 F n j₂).symm u=oM 𝒜 x1 1 (X j₁)
        (show(X j₁:MP (Fin (n+1)) F)∈𝒜 (1 • 1) by
          simpa using hx₁) :=
    (z2 F n j₂).injective (by rw[rE,zw])
  have hg₂_u:IsUnit (g₂ u):=by
    let x9:oA 𝒜 (X j₁*X j₂):=oM 𝒜 x2 1 (X j₂^2)
        (show(X j₂^2:MP (Fin (n+1)) F)∈𝒜 (1 • 2) by
          have h1:(X j₂:MP (Fin (n+1)) F).IsHomogeneous 1:=x1
          change (X j₂^2).IsHomogeneous (1 • 2);simpa[sq] using h1.mul h1)
    refine IsUnit.of_mul_eq_one x9 ?_
    change am₂ ((z2 F n j₂).symm u)*x9=1
    rw[xb]
    apply oV
      (a5 (X j₁*X j₂:MP (Fin (n+1)) F))
    rw[oU,oO]
    dsimp only[am₂];rw[oK]
    let d1:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^1,1,rfl⟩
    have hv1:(1:lA (X j₁*X j₂:MP (Fin (n+1)) F))=lM 1 (1:a5 (X j₁*X j₂:MP (Fin (n+1)) F)):=Localization.mk_one.symm
    rw[hv1]
    change lM (X j₁*X j₁^1) d1*lM (X j₂^2) d1=lM 1 1
    rw[Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    exact⟨1, by simp only[d1,OneMemClass.coe_one,one_mul,mul_one,Submonoid.coe_mul];ring⟩
  have x4 : ∀y:a5 u,IsUnit (g₂ y):=by
    rintro⟨_,k,rfl⟩;rw[map_pow];exact hg₂_u.pow k
  let bwd:L→+* oA 𝒜 (X j₁*X j₂):=a7 (M:=a5 u) (g:=g₂) x4
  have hfb:fwd.comp bwd=RingHom.id L:=IsLocalization.ringHom_ext (a5 u)<|RingHom.ext fun p=>by
      change fwd (bwd (algebraMap R L p))=algebraMap R L p
      rw[jF (M:=a5 u) x4];exact rG x5 p
  have hbf : ∀z,bwd (fwd z)=z:=fun z=>by
    obtain⟨m,f,hf,rfl⟩:=oS 𝒜 x2 z
    have hfm:f.IsHomogeneous (2*m):=by
      change f.IsHomogeneous (m • 2) at hf;simpa[smul_eq_mul,mul_comm] using hf
    have hfz:fwd (oM 𝒜 x2 m f hf)=jI u^m*algebraMap R L (z0 j₂ f):=by
      let dm:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^m,m,rfl⟩
      change x0 (lM f dm)=_
      rw[lE]
      refine(jL (M:=a5 (X j₁*X j₂))
        (S:=lA (X j₁*X j₂)) _ f _ dm).mpr ?_
      have x8 : ∀q,toL q=algebraMap R L (z0 j₂ q):=fun _=>rfl
      change toL f=toL ((X j₁*X j₂)^m)*_
      simp only[x8,map_pow,map_mul,z1,mul_one]
      rw[←mul_assoc,←mul_pow,show algebraMap R L (z0 j₂ (X j₁))=algebraMap R L u from rfl,jV u,one_pow,one_mul]
    refine(hg₂_u.pow m).mul_left_cancel ?_
    have hbl : ∀p:R,bwd (algebraMap R L p)=g₂ p:=jF (M:=a5 u) (S:=L) x4
    rw[hfz,map_mul,map_pow,hbl,←mul_assoc,←mul_pow]
    have hcan:g₂ u*bwd (jI u)=1:=by
      rw[←hbl u,←map_mul,jV,map_one]
    rw[hcan,one_pow,one_mul]
    have xd:(z2 F n j₂).symm (z0 j₂ f)=oM 𝒜 x1 (2*m) f
          (show f∈𝒜 ((2*m) • 1) by
            change f.IsHomogeneous ((2*m) • 1);simpa using hfm) :=
      (z2 F n j₂).injective (by rw[rE,zw])
    change am₂ ((z2 F n j₂).symm (z0 j₂ f))=am₂ ((z2 F n j₂).symm u)^m*_
    rw[xd,xb]
    apply oV
      (a5 (X j₁*X j₂:MP (Fin (n+1)) F))
    rw[oU,HomogeneousLocalization.val_pow]
    dsimp only[am₂];rw[oK,oK]
    let d2m:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^(2*m),2*m,rfl⟩
    let d1:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^1,1,rfl⟩
    let dm:a5 (X j₁*X j₂:MP (Fin (n+1)) F):=⟨(X j₁*X j₂)^m,m,rfl⟩
    change lM (f*X j₁^(2*m)) d2m=lM (X j₁*X j₁^1) d1^m*lM f dm
    rw[Localization.mk_pow,Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    exact⟨1, by
      simp only[d2m,d1,dm,OneMemClass.coe_one,one_mul,Submonoid.coe_mul,SubmonoidClass.coe_pow]
      ring⟩
  let eAw:oA 𝒜 (X j₁*X j₂)≃+* L :=
    { fwd with invFun:=bwd,left_inv:=hbf,right_inv:=rG hfb}
  let iso₁₂:=Bd 𝒜 (X j₁*X j₂) x2 (by omega)
  refine⟨iso₁₂.symm.commRingCatIsoToRingEquiv.trans eAw,fun x=>?_,fun y=>?_⟩
  · let iso₁:=Bd 𝒜 (X j₁) hx₁ nO
    obtain⟨a,rfl⟩ : ∃a,iso₁.hom a=x:=⟨iso₁.inv x,Iso.inv_hom_id_apply iso₁ x⟩
    have hres:=ConcreteCategory.congr_hom
      (Proj.awayMap_awayToSection 𝒜 (f:=X j₁) x1 (x:=X j₁*X j₂) rfl) a
    refine(congrArg (fun t=>eAw (iso₁₂.inv t)) hres.symm).trans ?_
    change fwd (iso₁₂.inv (iso₁₂.hom (am₁ a)))=zf j₁ j₂ (z2 F n j₁ (iso₁.inv (iso₁.hom a)))
    rw[Iso.hom_inv_id_apply,Iso.hom_inv_id_apply]
    have h1:=rG x7 (z2 F n j₁ a)
    change fwd (am₁ ((z2 F n j₁).symm (z2 F n j₁ a)))=zf j₁ j₂ (z2 F n j₁ a) at h1
    rwa[rY] at h1
  · let iso₂:=Bd 𝒜 (X j₂) x1 nO
    obtain⟨a,rfl⟩ : ∃a,iso₂.hom a=y:=⟨iso₂.inv y,Iso.inv_hom_id_apply iso₂ y⟩
    have hres:=ConcreteCategory.congr_hom
      (Proj.awayMap_awayToSection 𝒜 (f:=X j₂) hx₁ (x:=X j₁*X j₂) (mul_comm _ _)) a
    refine(congrArg (fun t=>eAw (iso₁₂.inv t)) hres.symm).trans ?_
    change fwd (iso₁₂.inv (iso₁₂.hom (am₂ a)))=algebraMap R L (z2 F n j₂ (iso₂.inv (iso₂.hom a)))
    rw[Iso.hom_inv_id_apply,Iso.hom_inv_id_apply]
    have h2:=rG x5 (z2 F n j₂ a)
    change fwd (am₂ ((z2 F n j₂).symm (z2 F n j₂ a)))=algebraMap R L (z2 F n j₂ a) at h2
    rwa[rY] at h2
private noncomputable def z6 {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  Ideal (MP (Fin n) F) :=
 (J.ideal (coordChart F n j)).map (z3 F n j).toRingHom
private lemma zK {F:Type u} [Field F] {n:ℕ}
  (J₁ J₂:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  z6 (J₁⊔J₂) j=z6 J₁ j⊔z6 J₂ j :=
 Ideal.map_sup _ _ _
private lemma z19 {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j₁ j₂:Fin (n+1))
  (g:MP (Fin n) F) (hg:g∈z6 J j₁) :
  zf j₁ j₂ g∈(z6 J j₂).map
   (algebraMap (MP (Fin n) F)
    (lA (z0 (k:=F) j₂ (X j₁)))):=by
 obtain⟨e,he₁,he₂⟩:=zS F n j₁ j₂
 have h1:=J.map_ideal (U:=zb F n j₁ j₂) (V:=coordChart F n j₁)
  ((z7 F n j₁ j₂).trans_le inf_le_left)
 have h2:=J.map_ideal (U:=zb F n j₁ j₂) (V:=coordChart F n j₂)
  ((z7 F n j₁ j₂).trans_le inf_le_right)
 obtain⟨x,hx,rfl⟩:=(iO _ (z3 F n j₁).surjective).mp hg
 rw[←he₁ x]
 have hmem:(projectiveSpace F n).presheaf.map
   (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_left)).op x ∈
   J.ideal (zb F n j₁ j₂):=h1▸iM _ hx
 rw[←h2] at hmem
 have x0:e ((projectiveSpace F n).presheaf.map
    (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_left)).op x) ∈
   (J.ideal (coordChart F n j₂)).map
    (e.toRingHom.comp ((projectiveSpace F n).presheaf.map
     (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_right)).op).hom):=by
  rw[←Ideal.map_map];exact iM e.toRingHom hmem
 have x1:e.toRingHom.comp ((projectiveSpace F n).presheaf.map
   (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_right)).op).hom =
   (algebraMap (MP (Fin n) F) _).comp (z3 F n j₂).toRingHom :=
  CZ he₂
 rw[x1,←Ideal.map_map] at x0;exact x0
private local instance quasiCompact_coordChart_ι (F:Type u) [Field F] (n:ℕ) (j₁:Fin (n+1)):QuasiCompact (coordChart F n j₁).1.ι:=by
 let:GradedAlgebra (coordGrading F n):=a8
 have:IsAffine (coordChart F n j₁).1:=(coordChart F n j₁).2
 have:Scheme.IsSeparated (projectiveSpace F n):=by unfold projectiveSpace;infer_instance
 infer_instance
private lemma yJ (F:Type u) [Field F] (n d:ℕ) (hd:0 < d)
    (f:MP (Fin (n+1)) F) (hf:f.IsHomogeneous d) (hf0:f≠0) :
    ∃(J:(projectiveSpace F n).IdealSheafData),(∀j:Fin (n+1),J.ideal (coordChart F n j)=iS {chartSection F n d f hf j})∧(∀j:Fin (n+1),z6 J j=iS {z0 j f})∧IsHypersurfaceOfDegree F n d J.subschemeι:=by
  let P:=projectiveSpace F n
  let U:=coordChart F n
  let s:=chartSection F n d f hf
  let Jpart:Fin (n+1)→P.IdealSheafData:=fun j =>
    (Scheme.IdealSheafData.ofIdealTop (iS {((U j).1.topIso).inv (s j)})).map (U j).1.ι
  let J:P.IdealSheafData:=⨅ j:Fin (n+1),Jpart j
  have x2 : ∀j₁ j₂:Fin (n+1),iS {s j₂}≤(Jpart j₁).ideal (U j₂)∧(j₁=j₂→(Jpart j₁).ideal (U j₂) ≤ iS {s j₂}):=fun j₁ j₂=>by
    let Vpre:TopologicalSpace.Opens (U j₁).1:=(U j₁).1.ι ⁻¹ᵁ (U j₂).1
    have himg:(U j₁).1.ι ''ᵁ Vpre=(zb F n j₁ j₂).1:=by
      rw[Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,z7]
    have x4:IsAffineOpen Vpre:=((U j₁).1.ι.isAffineOpen_iff_of_isOpenImmersion).mp (himg▸(zb F n j₁ j₂).2)
    rw[Scheme.IdealSheafData.ideal_map _ (U j₁).1.ι (U j₂) x4,Scheme.IdealSheafData.ofIdealTop_ideal,CH,BP]
    let rIso:Γ(↑(U j₁).1,Vpre)≅Γ(P,(zb F n j₁ j₂).1):=((U j₁).1.ι.appIso Vpre).symm≪≫P.presheaf.mapIso (eqToIso himg.symm).op
    have hgen:rIso.hom (((U j₁).1:Scheme.{u}).presheaf.map (homOfLE le_top).op
        (((U j₁).1.topIso).inv (s j₁))) =
        P.presheaf.map (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_left)).op (s j₁):=by
      apply rIso.commRingCatIsoToRingEquiv.symm.injective
      change rIso.inv (rIso.hom _)=rIso.inv _;rw[rIso.hom_inv_id_apply]
      dsimp[rIso,Scheme.Opens.topIso]
      simp only[←CommRingCat.comp_apply,Scheme.Opens.ι_appIso,←Functor.map_comp];rfl
    have x5 : ∀y:Γ(P,(U j₂).1),rIso.hom (((U j₁).1.ι.app (U j₂).1) y)=P.presheaf.map (homOfLE ((z7 F n j₁ j₂).trans_le inf_le_right)).op y :=
      fun y=>by
        apply rIso.commRingCatIsoToRingEquiv.symm.injective
        change rIso.inv (rIso.hom _)=rIso.inv _;rw[rIso.hom_inv_id_apply]
        dsimp[rIso]
        simp only[←CommRingCat.comp_apply,Scheme.Opens.ι_appIso,←Functor.map_comp];rfl
    obtain⟨e,he₁,he₂⟩:=zS F n j₁ j₂
    let eTot:=rIso.commRingCatIsoToRingEquiv.trans e
    have x1:iS {eTot (((U j₁).1:Scheme.{u}).presheaf.map (homOfLE le_top).op
        (((U j₁).1.topIso).inv (s j₁)))} =
        iS {algebraMap (MP (Fin n) F)
          (lA (z0 j₂ (X j₁))) (z0 j₂ f)}:=by
      change iS {e (rIso.hom _)}=_
      rw[hgen,he₁,zi]
      have hrel:=zW j₁ j₂ hf
      let u₁:MP (Fin n) F:=z0 j₂ (X j₁)
      have hu:IsUnit ((algebraMap (MP (Fin n) F)
          (lA u₁) u₁)^d) :=
        (jW (lA u₁)
          (⟨u₁,Submonoid.mem_powers u₁⟩:a5 u₁)).pow d
      let au:=(algebraMap (MP (Fin n) F) (lA u₁) u₁)^d
      let af:=algebraMap (MP (Fin n) F) (lA u₁) (z0 j₂ f)
      have hrel':au*zf j₁ j₂ (z0 j₁ f)=af:=hrel
      refine le_antisymm (d7.mpr (i7.mpr
          (b8.mpr ⟨↑hu.unit⁻¹,hu.mul_left_cancel<|by
            calc au*zf j₁ j₂ (z0 j₁ f)
                = af:=hrel'
              _=af*1:=(mul_one _).symm
              _=af*(au*↑hu.unit⁻¹):=by rw[hu.mul_val_inv]
              _=au*(af*↑hu.unit⁻¹):=by ring⟩)))
        (d7.mpr (i7.mpr
          (b8.mpr ⟨au,hrel'.symm.trans (mul_comm _ _)⟩)))
    have x0 : ∀y:Γ(P,(U j₂).1),((U j₁).1.ι.app (U j₂).1) y∈iS
          {((U j₁).1:Scheme.{u}).presheaf.map (homOfLE le_top).op (((U j₁).1.topIso).inv (s j₁))} ↔
          algebraMap _ _ (z3 F n j₂ y) ∈
            iS {algebraMap _ (lA (z0 j₂ (X j₁))) (z0 j₂ f)} :=
      fun y=>by
        have hy:eTot (((U j₁).1.ι.app (U j₂).1) y)=algebraMap _ _ (z3 F n j₂ y):=(congrArg e (x5 y)).trans (he₂ y)
        rw[←x1,←hy]
        have hsp:=(CH eTot.toRingHom
          {((U j₁).1:Scheme.{u}).presheaf.map (homOfLE le_top).op
            (((U j₁).1.topIso).inv (s j₁))}).trans (by rw[BP])
        change _↔eTot.toRingHom _∈iS {eTot.toRingHom _}
        rw[←hsp]
        exact⟨fun h=>iM _ h,fun h=>by
          obtain⟨z,hz,hzy⟩:=(iO _ eTot.surjective).mp h
          exact eTot.injective hzy▸hz⟩
    refine⟨d7.mpr (i7.mpr ?_),fun heq y hy=>?_⟩
    · exact(Ideal.mem_comap.mpr ((x0 (s j₂)).mpr
        (by rw[zi];exact iB rfl)))
    · subst heq
      obtain⟨z,hz⟩:=b8.mp ((x0 y).mp hy)
      have hu1:IsUnit (z0 (k:=F) j₁ (X j₁)):=by
        rw[z1];exact isUnit_one
      let u1:=z0 (k:=F) j₁ (X j₁)
      have x6 : ∀y:a5 u1,IsUnit (RingHom.id (MP (Fin n) F) y.1) :=
        fun ⟨_,m,hm⟩=>by dsimp only at hm ⊢;rw[←hm,map_pow];exact hu1.pow m
      let x3:lA u1→+* MP (Fin n) F:=@a7 _ _ (a5 u1) (lA u1) _ _ _ _ _
          (RingHom.id _) x6
      have hb:=congrArg x3 hz
      rw[map_mul,jF (M:=a5 u1),jF (M:=a5 u1)] at hb
      change z3 F n j₁ y=z0 j₁ f*x3 z at hb
      rw[←zi F n d f hf j₁] at hb
      exact b8.mpr ⟨(z3 F n j₁).symm (x3 z),(z3 F n j₁).injective (by rw[map_mul,rE];exact hb)⟩
  have hJ : ∀j:Fin (n+1),J.ideal (U j)=iS {s j}:=fun j=>by
    change (⨅ j₁,Jpart j₁).ideal (U j)=_
    rw[Scheme.IdealSheafData.ideal_iInf]
    exact le_antisymm
      ((iInf_le (fun j₁=>(Jpart j₁).ideal (U j)) j).trans ((x2 j j).2 rfl) |> fun h=>by
        simpa only[iInf_apply] using h)
      (by simpa only[iInf_apply] using le_iInf fun j₁=>(x2 j₁ j).1)
  refine⟨J,hJ,fun j=>by
      rw[z6,hJ j,CH,BP]
      exact congrArg (fun z=>iS {z}) (zi F n d f hf j),
    hd,inferInstance,f,hf,hf0,fun j=>by rw[J.ker_subschemeι,hJ j]⟩
private lemma zP {Y Z₁ Z₂:Scheme.{u}}
  (α:Z₁⟶Y) (β:Z₂⟶Y) [cI α] [cI β] :
  (CO α β≫α).ker=α.ker⊔β.ker:=by
 refine le_antisymm ?_ (sup_le (Scheme.Hom.le_ker_comp _ _)
  (pullback.condition (f:=α) (g:=β)▸Scheme.Hom.le_ker_comp _ _))
 rw[←Scheme.IdealSheafData.map_ker,Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
 let x0:(α.ker⊔β.ker).subscheme⟶α.ker.subscheme:=Scheme.IdealSheafData.inclusion le_sup_left
 let e:Z₁≅α.ker.subscheme:=asIso α.toImage
 have x1:e.inv≫α=α.ker.subschemeι:=(Iso.inv_comp_eq e).mpr α.toImage_imageι.symm
 have hmap:(x0≫e.inv).ker.map α=α.ker⊔β.ker:=by
  rw[Scheme.IdealSheafData.map_ker,cL,x1,Scheme.IdealSheafData.inclusion_subschemeι,Scheme.IdealSheafData.ker_subschemeι]
 have hle:β.ker.comap α≤(x0≫e.inv).ker:=Scheme.IdealSheafData.le_map_iff_comap_le.mp (hmap.symm▸le_sup_right)
 exact(Scheme.IdealSheafData.map_mono α hle).trans_eq hmap
private noncomputable def zk {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  (Γ(projectiveSpace F n,(coordChart F n j).1)⧸J.ideal (coordChart F n j))≃+* (MP (Fin n) F⧸z6 J j) :=
 Bm
  (b1 (J.ideal (coordChart F n j))
   ((qM (z6 J j)).comp (z3 F n j).toRingHom)
   (fun _ hx=>a3.mpr (iM _ hx)))
  ⟨fun q₁ q₂ h=>by
    obtain⟨a₁,rfl⟩:=qS q₁
    obtain⟨a₂,rfl⟩:=qS q₂
    have hm:z3 F n j (a₁ - a₂)∈z6 J j:=a3.mp (by rw[map_sub,map_sub,sub_eq_zero];exact h)
    obtain⟨b,hb,hbe⟩:=(iO _ (z3 F n j).surjective).mp hm
    exact d5.mpr ((z3 F n j).injective hbe.symm▸hb),
   fun q=>by
    obtain⟨p,rfl⟩:=qS q
    exact⟨qM _ ((z3 F n j).symm p), by
     change qM _ (z3 F n j ((z3 F n j).symm p))=_
     rw[rE]⟩⟩
private noncomputable def subschemeChartι {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  Spec (.of (MP (Fin n) F⧸z6 J j))⟶J.subscheme :=
 k4 (zk J j).toCommRingCatIso.hom≫J.subschemeCover.f (coordChart F n j)
private local instance isOpenImmersion_subschemeChartι {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  IsOpenImmersion (subschemeChartι J j):=by
 let f₁:=k4 (zk J j).toCommRingCatIso.hom
 have:IsIso f₁:=⟨k4 (zk J j).toCommRingCatIso.inv,
  by rw[←k5,(zk J j).toCommRingCatIso.inv_hom_id,Spec.map_id],
  by rw[←k5,(zk J j).toCommRingCatIso.hom_inv_id,Spec.map_id]⟩
 have:IsOpenImmersion f₁:=inferInstance
 exact @IsOpenImmersion.comp _ _ _ f₁ (J.subschemeCover.f (coordChart F n j)) inferInstance
  (J.subschemeCover.map_prop (coordChart F n j))
private lemma opensRange_subschemeChartι {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  (subschemeChartι J j).opensRange=J.subschemeι ⁻¹ᵁ (coordChart F n j).1:=by
 let f₁:=k4 (zk J j).toCommRingCatIso.hom
 have:IsIso f₁:=⟨k4 (zk J j).toCommRingCatIso.inv,
  by rw[←k5,(zk J j).toCommRingCatIso.inv_hom_id,Spec.map_id],
  by rw[←k5,(zk J j).toCommRingCatIso.hom_inv_id,Spec.map_id]⟩
 exact(@Scheme.Hom.opensRange_comp_of_isIso _ _ _ f₁ (J.subschemeCover.f (coordChart F n j))
  inferInstance (J.subschemeCover.map_prop (coordChart F n j))).trans
  (J.opensRange_subschemeCover_map (coordChart F n j))
private lemma iSup_opensRange_subschemeChartι {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) :
  (⨆ j:Fin (n+1),(subschemeChartι J j).opensRange) = ⊤:=by
 refine top_le_iff.mp fun x _=>?_
 have hx:J.subschemeι x∈(⨆ j:Fin (n+1),(coordChart F n j).1):=by
  rw[z0g];trivial
 obtain⟨j,hj⟩:=TopologicalSpace.Opens.mem_iSup.mp hx
 exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by rw[opensRange_subschemeChartι];exact hj⟩
private lemma subschemeChartι_toBase {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  subschemeChartι J j≫J.subschemeι≫toBase F n=k4 (cH (algebraMap F (MP (Fin n) F⧸z6 J j))):=by
 let:GradedAlgebra (coordGrading F n):=a8
 let U:=coordChart F n j
 have hU:U.1.ι≫toBase F n=U.1.toSpecΓ≫(k4 (z3 F n j).toCommRingCatIso.inv≫k4 (cH (algebraMap F (MP (Fin n) F)))):=by
  let isoS:=Proj.basicOpenIsoSpec (coordGrading F n) (X j) (Ct F j) nO
  let isoA:=Bd (coordGrading F n) (X j) (Ct F j) nO
  have h1:isoS.inv≫(U.1.ι≫toBase F n)=k4 (cH ((Ab (coordGrading F n)
     (a5 (X j))).comp (algebraMap F (coordGrading F n 0)))):=by
   have hbi:isoS.inv≫U.1.ι=Proj.awayι (coordGrading F n) (X j)
     (Ct F j) nO:=Proj.basicOpenIsoSpec_inv_ι _ _ _ _
   have ha:=Proj.awayι_toSpecZero (coordGrading F n) (X j) (Ct F j) nO
   exact((cL _ _ _).symm.trans (congrArg (· ≫ toBase F n) hbi)).trans
    ((cL _ _ _).symm.trans
     ((congrArg (· ≫ k4 (cH (algebraMap F (coordGrading F n 0)))) ha).trans
      (k5 _ _).symm))
  have h2:isoS.inv≫U.1.toSpecΓ=k4 isoA.inv:=isoS.inv_comp_eq.mpr (by
   have hid:k4 isoA.hom≫k4 isoA.inv = 𝟙 _:=(k5 isoA.inv isoA.hom).symm.trans
     ((congrArg k4 isoA.inv_hom_id).trans (Spec.map_id _))
   exact((Category.comp_id _).symm.trans (congrArg (U.1.toSpecΓ ≫ ·) hid.symm)).trans
    (cL U.1.toSpecΓ (k4 isoA.hom) (k4 isoA.inv)).symm)
  refine(cancel_epi isoS.inv).mp (h1.trans (Eq.symm ?_))
  refine((cL _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans
   ((congrArg (k4 isoA.inv ≫ ·) (k5 _ _).symm).trans
    ((k5 _ _).symm.trans ?_))
  congr 1;apply CommRingCat.hom_ext;refine CZ fun c=>?_
  apply(z2 F n j).injective
  change z3 F n j ((z3 F n j).symm (C c))=_
  rw[rE];exact(z02 F n j c).symm
 unfold subschemeChartι
 have hcov:=J.subschemeCover_map_subschemeι U
 have hgl:J.glueDataObjι U≫U.1.toSpecΓ=k4 (cH (qM (J.ideal U))):=by
  change (k4 (cH (qM (J.ideal U)))≫U.2.isoSpec.inv)≫U.2.isoSpec.hom=_
  rw[cL,Iso.inv_hom_id,Category.comp_id]
 have x0:(J.subschemeCover.f U≫J.subschemeι)≫toBase F n=k4 (cH (qM (J.ideal U)))≫(k4 (z3 F n j).toCommRingCatIso.inv≫k4 (cH (algebraMap F (MP (Fin n) F)))):=((congrArg (· ≫ toBase F n) hcov).trans (cL _ _ _)).trans
   ((congrArg (J.glueDataObjι U ≫ ·) hU).trans
    ((cL _ _ _).symm.trans (congrArg (· ≫ _) hgl)))
 refine((cL _ _ _).trans
  (congrArg (k4 (zk J j).toCommRingCatIso.hom ≫ ·)
   ((cL _ _ _).symm.trans x0))).trans
  ((congrArg _ (congrArg _ (k5 _ _).symm)).trans
   ((congrArg _ (k5 _ _).symm).trans ((k5 _ _).symm.trans ?_)))
 congr 1;apply CommRingCat.hom_ext;refine CZ fun c=>?_
 change zk J j
  (qM (J.ideal U) ((z3 F n j).symm (C c))) =
  qM (z6 J j) (C c)
 change qM (z6 J j)
  (z3 F n j ((z3 F n j).symm (C c)))=_
 rw[rE]
private lemma subschemeChartι_subschemeι {F:Type u} [Field F] {n:ℕ}
  (J:(projectiveSpace F n).IdealSheafData) (j:Fin (n+1)) :
  subschemeChartι J j≫J.subschemeι=(k4 (cH ((qM (z6 J j)).comp
    (z3 F n j).toRingHom))≫(coordChart F n j).2.isoSpec.inv) ≫
    (coordChart F n j).1.ι:=by
 refine((cL _ _ _).trans
  (congrArg _ (J.subschemeCover_map_subschemeι (coordChart F n j)))).trans
  (((cL _ _ _).symm.trans
   (congrArg (· ≫ (coordChart F n j).1.ι) ((cL _ _ _).symm.trans
    (congrArg (· ≫ (coordChart F n j).2.isoSpec.inv) (k5 _ _).symm)))).trans ?_)
 congr 2
private lemma zz {F:Type u} [Field F] {n:ℕ} {Z:Scheme.{u}}
    (α:Z⟶projectiveSpace F n) [cI α] :
    Smooth (α≫toBase F n) ↔ ∀j:Fin (n+1),aS F (MP (Fin n) F⧸z6 α.ker j):=by
  let J:=α.ker
  have x1:Smooth (α≫toBase F n)↔Smooth (J.subschemeι≫toBase F n):=by
    refine⟨fun h=>?_,fun h=>?_⟩
    · have:Smooth (inv α.toImage≫(α≫toBase F n)):=inferInstance
      have x2:inv α.toImage≫α=J.subschemeι:=(asIso α.toImage).inv_comp_eq.mpr α.toImage_imageι.symm
      rwa[←cL,x2] at this
    · rw[← α.toImage_imageι,cL];infer_instance
  rw[x1]
  have x0 : ∀j:Fin (n+1),Smooth (subschemeChartι J j≫J.subschemeι≫toBase F n)↔aS F (MP (Fin n) F⧸z6 J j):=fun j=>by
    rw[subschemeChartι_toBase,HasRingHomProperty.Spec_iff (P:=@Smooth.{u}),CommRingCat.hom_ofHom,RingHom.smooth_algebraMap]
  refine⟨fun _ j=>(x0 j).mp inferInstance,fun hall=>?_⟩
  let 𝒰:J.subscheme.OpenCover :=
    { I₀:=Fin (n+1)
      X:=fun j=>Spec (.of (MP (Fin n) F⧸z6 J j))
      f:=subschemeChartι J
      mem₀:=(Scheme.presieve₀_mem_precoverage_iff _).mpr
        ⟨fun x=>TopologicalSpace.Opens.mem_iSup.mp
          (show x ∈ ⨆ j,(subschemeChartι J j).opensRange by
            rw[iSup_opensRange_subschemeChartι];trivial),
         fun _=>inferInstance⟩}
  exact(HasRingHomProperty.iff_of_source_openCover (P:=@Smooth) 𝒰).mpr fun j =>
    (HasRingHomProperty.iff_of_isAffine (P:=@Smooth)).mp ((x0 j).mpr (hall j))
private lemma y6 {F:Type u} [Field F] {n:ℕ} {X H:Scheme.{u}}
  (i:X⟶projectiveSpace F n) (ι:H⟶projectiveSpace F n)
  [cI i] [cI ι] {j:Fin (n+1)} {g:MP (Fin n) F}
  (hgH:g∈z6 ι.ker j) (hgX:g∉z6 i.ker j) :
  ¬IsIso (CO i ι):=fun _=>by
 have heq:i.ker⊔ι.ker=i.ker:=by
  rw[←zP i ι,Scheme.Hom.ker_comp_of_isIso]
 have hle:z6 ι.ker j≤z6 i.ker j:=le_sup_right.trans (by rw[←zK,heq])
 exact hgX (hle hgH)
private lemma yb {F:Type u} [Field F] {n:ℕ} {Z:Scheme.{u}}
  (α:Z⟶projectiveSpace F n) [cI α]
  (htop : ∀j:Fin (n+1),z6 α.ker j = ⊤):IsEmpty Z:=⟨fun z=>by
 have hx:α.toImage z∈(⨆ j:Fin (n+1),(subschemeChartι α.ker j).opensRange):=by
  rw[iSup_opensRange_subschemeChartι];trivial
 obtain⟨j,p,_⟩:=TopologicalSpace.Opens.mem_iSup.mp hx
 have:Subsingleton (MP (Fin n) F⧸z6 α.ker j):=b9.mpr (htop j)
 exact p.isPrime.ne_top (f3 _ _)⟩
private lemma yH {K:Type u} [Field K] {σ:Type*}
    (P Q:MP σ K) (m:ℕ) :
    homogeneousComponent m (P*Q) = ∑ ij∈BK m,homogeneousComponent ij.1 P*homogeneousComponent ij.2 Q:=by
  classical
  ext e;simp only[coeff_homogeneousComponent,coeff_mul,coeff_sum]
  by_cases he:e0 e=m
  · rw[if_pos he];symm
    calc ∑ ij∈BK m,∑ uv∈BK e,(if e0 uv.1=ij.1 then coeff uv.1 P else 0)*(if e0 uv.2=ij.2 then coeff uv.2 Q else 0)
        = ∑ uv∈BK e,∑ ij∈BK m,(if e0 uv.1=ij.1∧e0 uv.2=ij.2
             then coeff uv.1 P*coeff uv.2 Q else 0):=by
          rw[Cw];refine sC rfl fun _ _ =>
            sC rfl fun _ _=>by split_ifs <;> simp_all
      _ = ∑ uv∈BK e,coeff uv.1 P*coeff uv.2 Q:=sC rfl fun uv huv=>by
            have hs:e0 uv.1+e0 uv.2=m:=by
              rw[←map_add,AU.mp huv,he]
            rw[Bt (e0 uv.1,e0 uv.2)
              (fun ij _ hne=>if_neg fun ⟨h1,h2⟩=>hne (Prod.ext h1.symm h2.symm))
              (fun h=>absurd (AU.mpr hs) h),if_pos ⟨rfl,rfl⟩]
  · rw[if_neg he];symm;refine sZ fun ij hij =>
      sZ fun uv huv=>?_
    split_ifs with h1 h2
    · exact absurd ((congrArg e0 (AU.mp huv)).symm.trans
        ((map_add e0 uv.1 uv.2).trans
          ((by rw[h1,h2]:_=ij.1+ij.2).trans (AU.mp hij)))) he
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
private lemma yi {K:Type u} [Field K] {σ:Type*}
  (P Q:MP σ K) (a b:ℕ)
  (x0 : ∀i∈P.support.image e0,∀j∈Q.support.image e0,i+j=a+b→i=a∧j=b) :
  homogeneousComponent (a+b) (P*Q)=homogeneousComponent a P*homogeneousComponent b Q:=by
 have hz : ∀{h:MP σ K} {m:ℕ},m∉h.support.image e0→homogeneousComponent m h=0:=fun hm=>by
  ext e;rw[coeff_homogeneousComponent,coeff_zero];split_ifs with he
  ·exact eB fun hc =>
    hm (i9.mpr ⟨e,b2.mpr hc,he⟩)
  ·rfl
 rw[yH]
 refine Bt (a,b) (fun ⟨i,j⟩ hij hne=>?_)
  (fun h=>absurd (AU.mpr (rfl:a+b=a+b)) h)
 by_cases hi:i∈P.support.image e0
 ·by_cases hj:j∈Q.support.image e0
  ·obtain⟨rfl,rfl⟩:=x0 i hi j hj (AU.mp hij);exact absurd rfl hne
  ·rw[hz hj,mul_zero]
 ·rw[hz hi,zero_mul]
private lemma zL {K:Type u} [Field K] {σ:Type*}
  {d:ℕ} {P Q:MP σ K} (hP0:P≠0) (hQ0:Q≠0)
  (hPQ:(P*Q).IsHomogeneous d) :
  ∃d₁ d₂:ℕ,P.IsHomogeneous d₁∧Q.IsHomogeneous d₂∧d₁+d₂=d:=by
 let x0:MP σ K→Finset ℕ:=fun h=>h.support.image e0
 have x1 : ∀{h:MP σ K} {m:ℕ},m∈x0 h→homogeneousComponent m h≠0:=fun hm h0=>by
  obtain⟨e,he,rfl⟩:=i9.mp hm
  have:=congrArg (coeff e) h0
  rw[coeff_homogeneousComponent,if_pos rfl,coeff_zero] at this
  exact b2.mp he this
 have hex : ∀(a b:ℕ),a∈x0 P→b∈x0 Q→(∀i∈x0 P,∀j∈x0 Q,i+j=a+b→i=a∧j=b)→a+b=d :=
  fun a b ha hb hu=>eB fun hne =>
   mul_ne_zero (x1 ha) (x1 hb)<|by
    rw[←yi P Q a b hu,homogeneousComponent_of_mem hPQ,if_neg hne]
 have hPn:(x0 P).Nonempty:=(support_nonempty.mpr hP0).image _
 have hQn:(x0 Q).Nonempty:=(support_nonempty.mpr hQ0).image _
 let x4:=(x0 P).min' hPn;let x6:=(x0 P).max' hPn
 let x3:=(x0 Q).min' hQn;let x5:=(x0 Q).max' hQn
 have h1:=hex x4 x3 (Finset.min'_mem _ _) (Finset.min'_mem _ _) fun i hi j hj _=>by
  have:=CE _ i hi;have:=CE _ j hj;omega
 have h2:=hex x6 x5 (Finset.max'_mem _ _) (Finset.max'_mem _ _) fun i hi j hj _=>by
  have:=Finset.le_max' _ i hi;have:=Finset.le_max' _ j hj;omega
 have ha:x4≤x6:=CE _ _ (Finset.max'_mem _ _)
 have hb:x3≤x5:=CE _ _ (Finset.max'_mem _ _)
 have x2 : ∀e:σ →₀ ℕ,(Finsupp.weight 1) e=e0 e:=fun e=>by
  simp only[dW,Finsupp.degree_apply,dM,Pi.one_apply,smul_eq_mul,mul_one]
 refine⟨x4,x3,fun e he=>?_,fun e he=>?_,h1⟩
 ·have hm:e0 e∈x0 P:=i9.mpr ⟨e,b2.mpr he,rfl⟩
  have:=CE _ _ hm;have:=Finset.le_max' _ _ hm;rw[x2];omega
 ·have hm:e0 e∈x0 Q:=i9.mpr ⟨e,b2.mpr he,rfl⟩
  have:=CE _ _ hm;have:=Finset.le_max' _ _ hm;rw[x2];omega
private lemma zn {K:Type u} [Field K] {σ:Type*}
  {f:MP σ K} (hf:f.IsHomogeneous 0):f=C (coeff 0 f):=by
 classical
 ext e;rw[coeff_C];split_ifs with he
 ·subst he;rfl
 ·by_contra hc
  have h0 : ∑ j∈e.support,e j=0:=by
   simpa[dW,dM] using hf hc
  refine he (Finsupp.ext fun i=>?_)
  symm;show e i=0
  exact eB fun hi=>hi<|Nat.eq_zero_of_le_zero
   ((Bu (f:=fun j=>e j) (fun _ _=>CV _)
    (dS.mpr hi)).trans_eq h0)
private lemma zM {K:Type u} [Field K] {σ:Type*}
  {f:MP σ K} (hf:f.totalDegree=0):f=C (coeff 0 f) :=
 zn fun e he=>by
  have:(e.sum fun _ r=>r)=0:=B9
   ((g1 (f:=fun s:σ →₀ ℕ=>s.sum fun _ r=>r)
    (b2.mpr he)).trans_eq hf)
  simpa[dW,dM] using this
private lemma yq {K R:Type u} [Field K] [CommRing R] [Algebra K R]
    (g:R) (M:Ideal R) [M.IsPrime] (hgM:g∈M)
    [aF K (R⧸iS {g})] :
    aF K
      (lP M⧸iS {algebraMap R (lP M) g}):=by
  let A:=lP M
  let a:A:=algebraMap R A g
  let If:Ideal R:=iS {g}
  have x2:If≤M:=d7.mpr (i7.mpr hgM)
  let Mbar:Ideal (R⧸If):=M.map (qM If)
  have hcom:Mbar.comap (qM If)=M:=(iC _ qS M).trans
      (by rw[←rK,qK];exact sup_eq_left.mpr x2)
  have:Mbar.IsPrime:=iP qS
    (by rw[qK];exact x2)
  let Lq:=lP Mbar
  have:aF K Lq:=aC K (R⧸If) Lq
  let f₀:R⧸If→ₐ[K] A⧸iS {a}:=Br If ((qA K _).comp (aT K R A))
      (fun _ hx=>by
        obtain⟨q,rfl⟩:=b8.mp hx
        have x3:qM (iS {a}) a=0:=a3.mpr (iB rfl)
        change qM (iS {a}) (algebraMap R A (g*q))=0
        rw[map_mul,map_mul,x3,zero_mul])
  have x1 : ∀s:Mbar.primeCompl,IsUnit (f₀.toRingHom s.1):=fun ⟨b,hb⟩=>by
    obtain⟨s,rfl⟩:=qS b
    exact(jW A (⟨s,fun hm=>hb (iM _ hm)⟩:M.primeCompl)).map (qM _)
  let fwdQ:Lq→ₐ[K] A⧸iS {a} :=
    { a7 (M:=Mbar.primeCompl) (g:=f₀.toRingHom) x1 with
      commutes':=fun c=>(jF (M:=Mbar.primeCompl) x1
        (algebraMap K (R⧸If) c)).trans (f₀.commutes c)}
  let g₀:R→ₐ[K] Lq:=(aT K _ Lq).comp (qA K If)
  have x0 : ∀s:M.primeCompl,IsUnit (g₀.toRingHom s.1):=fun sv =>
    jW Lq (⟨qM If sv.1,fun hm=>sv.2 ((SetLike.ext_iff.mp hcom sv.1).mp hm)⟩:Mbar.primeCompl)
  let gA:A→ₐ[K] Lq :=
    { a7 (M:=M.primeCompl) (g:=g₀.toRingHom) x0 with
      commutes':=fun c=>(jF (M:=M.primeCompl) x0
        (algebraMap K R c)).trans (g₀.commutes c)}
  let bwdQ:A⧸iS {a}→ₐ[K] Lq:=Br _ gA (fun _ hx=>by
    obtain⟨q,rfl⟩:=b8.mp hx
    have x4:qM If g=0:=a3.mpr (iB rfl)
    have hga:gA a=0:=by
      change a7 (M:=M.primeCompl) x0 (algebraMap R A g)=0
      rw[jF (M:=M.primeCompl)]
      change algebraMap _ Lq (qM If g)=0;rw[x4,map_zero]
    rw[map_mul,hga,zero_mul])
  have hfL : ∀x v (s:Mbar.primeCompl),fwdQ (jM Lq x s)=v↔f₀ x=f₀ s.1*v:=fun x v s =>
    jL (M:=Mbar.primeCompl) (S:=Lq) (g:=f₀.toRingHom) x1 x v s
  have hgL : ∀x v (s:M.primeCompl),gA (jM A x s)=v↔g₀ x=g₀ s.1*v:=fun x v s =>
    jL (M:=M.primeCompl) (S:=A) (g:=g₀.toRingHom) x0 x v s
  let eQL:Lq≃ₐ[K] A⧸iS {a}:=C8 fwdQ bwdQ
    (D0 fun q=>by
      obtain⟨z,rfl⟩:=qS q
      obtain⟨⟨r,s⟩,rfl⟩:=Ap M.primeCompl z
      let sb:Mbar.primeCompl:=⟨qM If s.1,fun hm=>s.2 ((SetLike.ext_iff.mp hcom s.1).mp hm)⟩
      have h1:bwdQ (qM _ (jM A r s))=jM Lq (qM If r) sb:=(hgL r _ s).mpr (jK Lq (qM If r) sb).symm
      change fwdQ (bwdQ (qM _ (jM A r s)))=_
      rw[h1];refine(hfL _ _ sb).mpr ?_
      change qM (iS {a}) (algebraMap R A r)=qM (iS {a}) (algebraMap R A s.1)*qM (iS {a}) (jM A r s)
      rw[←map_mul,jK])
    (D0 fun q=>by
      obtain⟨⟨rb,sb⟩,rfl⟩:=Ap Mbar.primeCompl q
      rcases sb with ⟨sbv,hsb⟩
      obtain⟨r,rfl⟩:=qS rb
      obtain⟨s,rfl⟩:=qS sbv
      have hs:s∉M:=fun hm=>hsb (iM _ hm)
      let sm:M.primeCompl:=⟨s,hs⟩
      let sb':Mbar.primeCompl:=⟨qM If s,hsb⟩
      have h1:fwdQ (jM Lq (qM If r) sb')=qM (iS {a}) (jM A r sm):=(hfL _ _ sb').mpr (by
          change qM (iS {a}) (algebraMap R A r)=qM (iS {a}) (algebraMap R A s)*qM (iS {a}) (jM A r sm)
          rw[←map_mul];exact congrArg (qM _) (jK A r sm).symm)
      change bwdQ (fwdQ (jM Lq (qM If r) sb'))=_
      rw[h1];exact(hgL r _ sm).mpr
        (jK Lq (qM If r) sb').symm)
  let _:CommRing (A⧸iS {a}):=Ideal.Quotient.commRing _
  exact @Am K _ Lq (A⧸iS {a}) _ _ _ _ this eQL
private lemma yP (ctx:P5Ctx.{u}) {K:Type u} [Field K] {n:ℕ}
  {g:MP (Fin n) K} (hg0:g≠0)
  (hsm:aS K (MP (Fin n) K⧸iS {g}))
  {M:Ideal (MP (Fin n) K)} [M.IsMaximal]:g∉M^2:=fun hg2=>by
 let A:=lP M
 have:IsDomain A:=IsLocalization.isDomain_of_le_nonZeroDivisors _ M.primeCompl_le_nonZeroDivisors
 let a:A:=algebraMap _ A g
 have ha0:a≠0:=fun h0=>hg0<|by
  obtain⟨s,hs⟩:=(jZ M.primeCompl A g).mp h0
  exact(mul_eq_zero.mp hs).resolve_left (nonZeroDivisors.ne_zero (M.primeCompl_le_nonZeroDivisors s.2))
 have ha2:a∈mI A^2:=by
  rw[sq] at hg2 ⊢
  refine(AL.mpr ?_) (iM (algebraMap _ A) hg2)
  exact Submodule.mul_le.mpr fun x hx y hy=>by
   change algebraMap _ A (x*y)∈mI A*mI A;rw[map_mul]
   exact iU ((A6 A M x).mpr hx)
    ((A6 A M y).mpr hy)
 have:aF K A:=aC K (MP (Fin n) K) A
 have:aE K A:=Algebra.EssFiniteType.comp K (MP (Fin n) K) A
 have:mE A Ω[A⁄K]:=Module.free_of_flat_of_isLocalRing
 exact ctx.not_mem_sq A a ha0
  (yq (K:=K) g M (e6 (by norm_num) hg2)) ha2
private lemma yA (ctx:P5Ctx.{u}) {K:Type u} [Field K] {n d:ℕ}
    (hn:2≤n) (hd:1≤d) {f:MP (Fin (n+1)) K}
    (hf:f.IsHomogeneous d) (hf0:f≠0)
    (hsm : ∀j:Fin (n+1),aS K (MP (Fin n) K⧸iS {z0 j f})) :
    Irreducible f:=by
  have hpos : ∀{m:ℕ} {h:MP (Fin (n+1)) K},h≠0 → ¬IsUnit h→h.IsHomogeneous m→1≤m:=fun {m h} hh hnu hhm=>by
    by_contra hm0;have h0:m=0:=by omega
    have hfc:=zn (h0▸hhm)
    have hc0:coeff 0 h≠0:=fun hc=>hh (by rw[hfc,hc,map_zero])
    rw[hfc] at hnu;exact hnu (hc0.isUnit.map C)
  have hnu : ¬IsUnit f:=fun hu=>by
    obtain⟨g,hfg⟩:=hu.exists_right_inv
    have hg0:g≠0:=fun h =>
      (one_ne_zero (α:=MP (Fin (n+1)) K)) (by rw[h,mul_zero] at hfg;exact hfg.symm)
    have h1:(f*g).IsHomogeneous 0:=by rw[hfg];exact isHomogeneous_one _ _
    obtain⟨d₁,d₂,hf1,_,hsum⟩:=zL hf0 hg0 h1
    obtain⟨e,he⟩:=support_nonempty.mpr hf0
    have:=(hf (b2.mp he)).symm.trans (hf1 (b2.mp he));omega
  refine⟨hnu,fun P Q hPQ=>?_⟩
  by_contra hboth;push Not at hboth;obtain⟨hPu,hQu⟩:=hboth
  have hP0:P≠0:=fun h=>hf0 (by rw[hPQ,h,zero_mul])
  have hQ0:Q≠0:=fun h=>hf0 (by rw[hPQ,h,mul_zero])
  obtain⟨d₁,d₂,hPh,hQh,_⟩:=zL hP0 hQ0 (show(P*Q).IsHomogeneous d by rwa[←hPQ])
  let Imax:Ideal (MP (Fin (n+1)) K):=iS (tR X)
  have x0 : ∀{m:ℕ} {h:MP (Fin (n+1)) K},1≤m→h.IsHomogeneous m→h∈Imax:=fun {m h} hm hhm=>by
    classical
    rw[h.as_sum];refine iN _ fun e he=>?_
    have hdeg : ∑ i∈e.support,e i=m:=by
      simpa[dW,dM] using hhm (b2.mp he)
    obtain⟨i,hi⟩ : ∃i,e i≠0:=by
      by_contra hall;push Not at hall
      simp[hall] at hdeg;omega
    have x6:mO e (coeff e h)=X i*mO (e - dG i 1) (coeff e h):=by
      rw[X,monomial_mul,one_mul,add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))]
    rw[x6];exact iR _ _ (iB ⟨i,rfl⟩)
  have x5:Imax ≠ ⊤:=fun htop=>(one_ne_zero (α:=K))<|by
    have:(eval (0:Fin (n+1)→K)) 1=0:=(d7 (I:=rH (eval (0:Fin (n+1)→K))).mpr
        (by rintro _ ⟨i,rfl⟩;change eval (0:Fin (n+1)→K) (X i)=0;simp))
        (show(1:MP (Fin (n+1)) K)∈Imax by rw[htop];trivial)
    simp at this
  have hPQ_le:iS ({P,Q}:Set _)≤Imax:=d7.mpr fun g hg=>by
    rcases hg with rfl | rfl
    · exact x0 (hpos hP0 hPu hPh) hPh
    · exact x0 (hpos hQ0 hQu hQh) hQh
  obtain⟨Mmax,hMmax,hIM⟩:=iX Imax x5
  have:=hMmax.isPrime
  obtain⟨𝔭,h𝔭min,_⟩:=iV (J:=Mmax) (hPQ_le.trans hIM)
  have:𝔭.IsPrime:=h𝔭min.1.1
  have x9:𝔭.height≤2:=by
    classical
    have hfin:iS ({P,Q}:Set _)=iS ({P,Q}:Finset _):=by simp
    exact(Ideal.height_le_card_of_mem_minimalPrimes_span_finset (hfin▸h𝔭min)).trans
      (by exact_mod_cast Finset.card_le_two)
  have ⟨j,hxj⟩ : ∃j:Fin (n+1),X j∉𝔭:=by
    by_contra hall;push Not at hall
    have xa:Imax≤𝔭:=d7.mpr (by rintro _ ⟨j,rfl⟩;exact hall j)
    let pk:Fin 4→Ideal (MP (Fin (n+1)) K):=fun r =>
      iS (X '' {t:Fin (n+1) | t.1 < r.1})
    have x1 : ∀r:Fin 4,(pk r).IsPrime:=fun r=>by
      let ev:MP (Fin (n+1)) K→ₐ[K] MP (Fin (n+1)) K:=aeval fun t=>if r.1≤t.1 then X t else 0
      have hker:rH ev.toRingHom=pk r:=le_antisymm
        (fun g hg=>by
          classical
          rw[g.as_sum];refine iN _ fun e he=>?_
          by_cases hall' : ∀t:Fin (n+1),r.1≤t.1∨e t=0
          · exfalso
            have x8 : ∀q:MP (Fin (n+1)) K,coeff e (ev q)=coeff e q:=fun q=>by
              rw[q.as_sum,map_sum,coeff_sum,coeff_sum];refine sC rfl fun e' _=>?_
              rw[aeval_monomial,algebraMap_eq]
              by_cases hbad : ∃t,t.1 < r.1∧e' t≠0
              · obtain⟨t,htr,het⟩:=hbad
                have h0:e'.prod (fun i m=>(if r.1 ≤ i.1 then X i else (0:MP _ K))^m)=0:=Finset.prod_eq_zero (dS.mpr het)
                    (by dsimp only;rw[if_neg (not_le.mpr htr),zero_pow het])
                have hne:e'≠e:=fun h=>by subst h;exact(hall' t).elim (not_le.mpr htr) het
                rw[h0,mul_zero,coeff_zero,coeff_monomial,if_neg hne]
              · push Not at hbad
                have hpr:e'.prod (fun i m=>(if r.1 ≤ i.1 then X i else (0:MP _ K))^m)=mO e' 1:=by
                  have hcg:e'.prod (fun i m=>(if r.1 ≤ i.1 then X i else (0:MP _ K))^m)=e'.prod (fun i m=>(X i:MP (Fin (n+1)) K)^m):=sP rfl fun i _=>by
                      dsimp only
                      by_cases hri:r.1 ≤ i.1
                      · rw[if_pos hri]
                      · rw[if_neg hri,hbad i (lt_of_not_ge hri),pow_zero,pow_zero]
                  rw[hcg];exact prod_X_pow_eq_monomial
                rw[hpr,C_mul_monomial,mul_one]
            have hg0:ev g=0:=hg
            exact b2.mp he (by rw[←x8 g,hg0,coeff_zero])
          · push Not at hall';obtain⟨t,htr,het⟩:=hall'
            have x6:mO e (coeff e g)=X t*mO (e - dG t 1) (coeff e g):=by
              rw[X,monomial_mul,one_mul,add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero het))]
            rw[x6];exact iR _ _ (iB ⟨t,htr,rfl⟩))
        (d7.mpr (by
          rintro _ ⟨t,ht,rfl⟩;have hlt:t.1 < r.1:=ht
          change ev (X t)=0;simp[ev,not_le.mpr hlt]))
      rw[←hker];exact RingHom.ker_isPrime _
    have hlt : ∀m (hm:m < 3),pk ⟨m, by omega⟩ < pk ⟨m+1, by omega⟩:=fun m hm=>by
      refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono fun t (ht:t.1 < m) =>
        show t.1 < m+1 by omega)) fun heq=>?_
      let tm:Fin (n+1):=⟨m, by omega⟩
      have hmem:(X tm:MP (Fin (n+1)) K)∈pk ⟨m, by omega⟩:=heq▸iB ⟨tm,show m < m+1 by omega,rfl⟩
      classical
      let evm:MP (Fin (n+1)) K→ₐ[K] K:=aeval fun t=>if t=tm then 1 else 0
      have h0:evm (X tm)=0:=(d7.mpr (by
        rintro _ ⟨t,ht,rfl⟩;have hne:t≠tm:=fun h=>by subst h;exact lt_irrefl m ht
        show X t∈rH evm.toRingHom;change evm (X t)=0;simp[evm,hne])) hmem
      simp[evm] at h0
    have h01:=@A9 _ _ _ _ (x1 0) (x1 1) (hlt 0 (by omega))
    have h12:=@A9 _ _ _ _ (x1 1) (x1 2) (hlt 1 (by omega))
    have h23:=@A9 _ _ _ _ (x1 2) (x1 3) (hlt 2 (by omega))
    have h3𝔭:(pk 3).height≤𝔭.height:=Ideal.height_mono (d7.mpr (by rintro _ ⟨t,_,rfl⟩;exact xa (iB ⟨t,rfl⟩)))
    have xd:(3:ℕ∞)≤2:=(calc (3:ℕ∞)=0+1+1+1:=rfl
        _≤(pk 0).height+1+1+1:=add_le_add (add_le_add (add_le_add (zero_le:(0:ℕ∞)≤(pk 0).height) le_rfl) le_rfl) le_rfl
        _≤(pk 1).height+1+1:=add_le_add (add_le_add h01 le_rfl) le_rfl
        _≤(pk 2).height+1:=add_le_add h12 le_rfl
        _≤(pk 3).height:=h23).trans (h3𝔭.trans x9)
    exact absurd xd (by norm_num)
  let:GradedAlgebra (coordGrading K n):=a8
  let x7:MP (Fin n) K→+* lA (X j:MP (Fin (n+1)) K) :=
    { toFun:=fun g=>((z2 K n j).symm g).val
      map_one':=by rw[map_one,oO]
      map_mul':=fun a b=>by rw[map_mul,oU]
      map_zero':=by rw[map_zero,oZ]
      map_add':=fun a b=>by rw[map_add,oD]}
  let 𝔭L:Ideal (lA (X j:MP (Fin (n+1)) K)):=𝔭.map (algebraMap (MP (Fin (n+1)) K) _)
  have x3:𝔭L ≠ ⊤:=(IsLocalization.isPrime_of_isPrime_disjoint
      (a5 (X j:MP (Fin (n+1)) K))
      (lA (X j:MP (Fin (n+1)) K)) 𝔭 h𝔭min.1.1
      (Set.disjoint_left.mpr fun _ ⟨m,hm⟩ h=>by
        dsimp only at hm;exact hxj (h𝔭min.1.1.mem_of_pow_mem m (hm.symm▸h)))).ne_top
  let J₀:Ideal (MP (Fin n) K):=𝔭L.comap x7
  have x4:J₀ ≠ ⊤:=fun htop=>x3 (iE _
    (show(1:MP (Fin n) K)∈J₀ by rw[htop];trivial)
    (by rw[map_one];exact isUnit_one))
  have x2 : ∀{m:ℕ} {h:MP (Fin (n+1)) K},h.IsHomogeneous m→h∈𝔭→z0 j h∈J₀:=fun {m h} hhm hh=>by
    have xe:h∈coordGrading K n (m • 1):=by
      change h.IsHomogeneous (m • 1);rwa[smul_eq_mul,mul_one]
    have xc:(z2 K n j).symm (z0 j h)=oM (coordGrading K n) (Ct K j) m h xe:=(z2 K n j).injective (by rw[rE,zw])
    change ((z2 K n j).symm (z0 j h)).val∈𝔭L
    let den:a5 (X j:MP (Fin (n+1)) K):=⟨X j^m,m,rfl⟩
    rw[xc];change lM h den∈𝔭L
    rw[lE,IsLocalization.mk'_eq_mul_mk'_one,mul_comm]
    exact 𝔭L.mul_mem_left _ (iM _ hh)
  obtain⟨M,hMm,hJ₀M⟩:=iX J₀ x4
  have xb:z0 j f∈M^2:=by
    rw[hPQ,map_mul,sq]
    exact iU (hJ₀M (x2 hPh (h𝔭min.1.2 (iB (by simp)))))
      (hJ₀M (x2 hQh (h𝔭min.1.2 (iB (by simp)))))
  have xf:z0 j f≠0:=fun h0=>hf0 (congrArg CU
    ((z4 (k:=K) n j d).injective (a₁:=⟨f,hf⟩) (a₂:=0) (eU h0)))
  exact yP ctx xf (hsm j) xb
private lemma yK {K:Type u} [Field K] {n d:ℕ}
    (hn:1≤n) (hd:1≤d) {f:MP (Fin (n+1)) K}
    (hf:f.IsHomogeneous d) (hirr:Irreducible f) :
    (∀j:Fin (n+1),IsUnit (z0 j f)∨Irreducible (z0 j f)) ∧
    (∃j₀:Fin (n+1),¬IsUnit (z0 j₀ f)) ∧
    (∀j₁ j₂:Fin (n+1),¬IsUnit (z0 j₁ f) → ¬IsUnit (z0 j₂ f)→z0 j₁ (X j₂)∉iS {z0 j₁ f}):=by
  have hf0:f≠0:=hirr.ne_zero
  have x1 : ∀(j:Fin (n+1)) (g:MP (Fin n) K) (m:ℕ)
      (hg:g∈rD (Fin n) K m),
      ((z4 (k:=K) n j m).symm ⟨g,hg⟩).1.IsHomogeneous m ∧
      z0 j ((z4 (k:=K) n j m).symm ⟨g,hg⟩).1=g:=fun j g m hg =>
    ⟨((z4 (k:=K) n j m).symm ⟨g,hg⟩).2,congrArg CU ((z4 (k:=K) n j m).apply_symm_apply ⟨g,hg⟩)⟩
  have x2 : ∀{g:MP (Fin n) K},g≠0→g.totalDegree=0→IsUnit g :=
    fun {g} hg0 h0=>by
      have hgc:g=C (coeff 0 g):=zM h0
      have hc0:coeff 0 g≠0:=fun h=>hg0 (by rw[hgc,h,map_zero])
      rw[hgc];exact(Ne.isUnit hc0).map C
  have x0 : ∀j:Fin (n+1),¬IsUnit (X j:MP (Fin (n+1)) K) :=
    fun j hu=>not_isUnit_zero<|by
      have:=hu.map (eval (0:Fin (n+1)→K));rw[eval_X] at this;exact this
  have x3 : ∀j:Fin (n+1),IsUnit (z0 j f)∨Irreducible (z0 j f) :=
    fun j=>by
      by_cases hu:IsUnit (z0 j f)
      · exact Or.inl hu
      · refine Or.inr ⟨hu,fun a b hab=>?_⟩
        have x6:z0 j f≠0:=fun h0=>hf0<|congrArg CU
          ((z4 (k:=K) n j d).injective (eU h0):(⟨f,hf⟩:Bs _ K d)=0)
        have ha0:a≠0:=fun h=>x6 (by simp[hab,h])
        have hb0:b≠0:=fun h=>x6 (by simp[hab,h])
        have xb:a.totalDegree+b.totalDegree≤d:=by
          rw[←totalDegree_mul_of_isDomain ha0 hb0,←hab]
          exact(@rM (Fin n) K _ d _).mp
            ((z4 (k:=K) n j d) ⟨f,hf⟩).2
        have x5:a∈rD (Fin n) K a.totalDegree:=(@rM (Fin n) K _ _ _).mpr le_rfl
        have x4:b∈rD (Fin n) K b.totalDegree:=(@rM (Fin n) K _ _ _).mpr le_rfl
        let A:=((z4 (k:=K) n j a.totalDegree).symm ⟨a,x5⟩).1
        let B:=((z4 (k:=K) n j b.totalDegree).symm ⟨b,x4⟩).1
        let e:=d - (a.totalDegree+b.totalDegree)
        have hfh:(A*(B*X j^e)).IsHomogeneous d:=by
          have h1:=(x1 j a _ x5).1.mul
            ((x1 j b _ x4).1.mul ((Ct K j).pow e))
          rwa[show a.totalDegree+(b.totalDegree+1*e)=d by omega] at h1
        have x8:f=A*(B*X j^e):=congrArg CU<|(z4 (k:=K) n j d).injective (a₁:=⟨f,hf⟩) (a₂:=⟨_,hfh⟩)<|Subtype.ext<|by
            change z0 j f=z0 j (A*(B*X j^e))
            simp only[map_mul,map_pow,z1,one_pow,mul_one]
            rw[(x1 j a _ x5).2,(x1 j b _ x4).2,hab]
        rcases hirr.isUnit_or_isUnit x8 with hAu | hBu
        · left;have:=hAu.map (z0 j);rwa[(x1 j a _ x5).2] at this
        · right;have:=hBu.map (z0 j)
          rwa[map_mul,map_pow,z1,one_pow,mul_one,(x1 j b _ x4).2]
            at this
  refine⟨x3,?_,fun j₁ j₂ hnu₁ hnu₂ hmem=>?_⟩
  · by_cases h0 : ¬IsUnit (z0 (0:Fin (n+1)) f)
    · exact⟨0,h0⟩
    · push Not at h0
      obtain⟨v,hv⟩:=h0.exists_right_inv
      have x6:z0 0 f≠0:=fun h=>by simp[h] at hv
      have x9:(z0 0 f).totalDegree=0:=by
        have hv0:v≠0:=fun h=>one_ne_zero (by rw[h,mul_zero] at hv;exact hv.symm)
        have htm:=totalDegree_mul_of_isDomain x6 hv0
        rw[hv,totalDegree_one] at htm;omega
      have hfc:z0 0 f=C (coeff 0 (z0 0 f)):=zM x9
      let c:=coeff 0 (z0 0 f)
      have hph:(C c*(X (0:Fin (n+1)))^d).IsHomogeneous d:=by
        have h1:=(isHomogeneous_C (Fin (n+1)) c).mul ((Ct K (0:Fin (n+1))).pow d)
        rwa[zero_add,one_mul] at h1
      have hpow:f=C c*X 0^d:=congrArg CU<|(z4 (k:=K) n 0 d).injective (a₁:=⟨f,hf⟩) (a₂:=⟨_,hph⟩)<|Subtype.ext<|by
          change z0 0 f=z0 0 (C c*X 0^d)
          rw[map_mul,map_pow,z1,one_pow,mul_one,show z0 0 (C c)=C c from(z0 0).commutes c,hfc]
      have hd1:d=1:=by
        by_contra hne
        have hsp:f=(C c*X 0)*X 0^(d - 1):=by
          rw[hpow,mul_assoc,←pow_succ',BU (by omega)]
        rcases hirr.isUnit_or_isUnit hsp with h1 | h2
        · exact x0 0 (isUnit_of_mul_isUnit_right h1)
        · rw[show d - 1=(d - 2)+1 by omega,pow_succ] at h2
          exact x0 0 (isUnit_of_mul_isUnit_right h2)
      let j₁:Fin (n+1):=⟨1, by omega⟩
      have h01:(0:Fin (n+1))≠j₁:=fun h=>Nat.zero_ne_one (congrArg Fin.val h)
      refine⟨j₁,fun hu₁=>@not_isUnit_zero K _ _ ?_⟩
      rw[hpow,hd1,pow_one,map_mul,zj j₁ 0 h01,show z0 j₁ (C c)=C c from(z0 j₁).commutes c] at hu₁
      have:=(isUnit_of_mul_isUnit_right hu₁).map (eval (0:Fin n→K))
      rwa[eval_X] at this
  · by_cases hj:j₁=j₂
    · subst hj;rw[z1] at hmem
      exact hnu₁ (isUnit_of_dvd_one (b8.mp hmem))
    · have hirr₁:=(x3 j₁).resolve_left hnu₁
      obtain⟨q,hq⟩:=b8.mp hmem
      rw[zj j₁ j₂ (Ne.symm hj)] at hq
      let r:=y2 j₁ j₂ (Ne.symm hj)
      have hq0:q≠0:=fun h=>X_ne_zero (R:=K) r (by rw[hq,h,mul_zero])
      have xc:(z0 j₁ f).totalDegree+q.totalDegree=1:=by
        rw[←totalDegree_mul_of_isDomain hirr₁.ne_zero hq0,←hq,totalDegree_X]
      have xa:q.totalDegree=0:=by
        by_cases h0:(z0 j₁ f).totalDegree=0
        · exact absurd (x2 hirr₁.ne_zero h0) hnu₁
        · omega
      have hqc:q=C (coeff 0 q):=zM xa
      have hc0:coeff 0 q≠0:=fun h=>hq0 (by rw[hqc,h,map_zero])
      let c:=(coeff 0 q)⁻¹
      have x7:z0 j₁ f=C c*X r:=by
        have h1:=congrArg (C c * ·) hq
        rw[hqc,show C c*(z0 j₁ f*C (coeff 0 q))=(C c*C (coeff 0 q))*z0 j₁ f by ring,←map_mul,inv_mul_cancel₀ hc0,map_one,one_mul] at h1
        exact h1.symm
      have hfh:((C c*X j₂)*X j₁^(d - 1)).IsHomogeneous d:=by
        have h1:=((isHomogeneous_C (Fin (n+1)) c).mul (Ct K j₂)).mul
          ((Ct K j₁).pow (d - 1))
        rwa[show 0+1+1*(d - 1)=d by omega] at h1
      have hfeq:f=(C c*X j₂)*X j₁^(d - 1):=congrArg CU<|(z4 (k:=K) n j₁ d).injective (a₁:=⟨f,hf⟩) (a₂:=⟨_,hfh⟩)<|Subtype.ext<|by
          change z0 j₁ f=z0 j₁ ((C c*X j₂)*X j₁^(d - 1))
          rw[map_mul,map_pow,z1,one_pow,mul_one,map_mul,show z0 j₁ (C c)=C c from(z0 j₁).commutes c,zj j₁ j₂ (Ne.symm hj),x7]
      have hd1:d=1:=by
        by_contra hne
        rcases hirr.isUnit_or_isUnit hfeq with h1 | h2
        · exact x0 j₂ (isUnit_of_mul_isUnit_right h1)
        · rw[show d - 1=(d - 2)+1 by omega,pow_succ] at h2
          exact x0 j₁ (isUnit_of_mul_isUnit_right h2)
      rw[hd1,Nat.sub_self,pow_zero,mul_one] at hfeq
      exact hnu₂ (by
        rw[hfeq,map_mul,z1,mul_one,show z0 j₂ (C c)=C c from(z0 j₂).commutes c]
        exact(Ne.isUnit (inv_ne_zero hc0)).map C)
private noncomputable def yB (k K:Type u) [Field k] [Field K] [Algebra k K]
    (n:ℕ) (g:MP (Fin n) k) :
    letI:Algebra K ((MP (Fin n) k⧸iS {g}) ⊗[k] K):=Ag
    (MP (Fin n) k⧸iS {g}) ⊗[k] K≃ₐ[K]
      MP (Fin n) K⧸iS {Cf (algebraMap k K) g}:=by
  letI:Algebra K ((MP (Fin n) k⧸iS {g}) ⊗[k] K):=Ag
  let RK:=MP (Fin n) K
  let IK:=iS {Cf (algebraMap k K) g}
  let QK:=RK⧸IK
  let Qk:=MP (Fin n) k⧸iS {g}
  let x3:MP (Fin n) k→ₐ[k] QK :=
    {(qM IK).comp (Cf (algebraMap k K)) with
      commutes':=fun c=>by
        change qM IK (Cf (algebraMap k K) (C c))=algebraMap k QK c
        rw[map_C];rfl}
  let x2:Qk→ₐ[k] QK:=Br (iS {g}) x3
    (fun x hx=>by
      obtain⟨q,rfl⟩:=b8.mp hx
      rw[map_mul,show x3 g=0 from a3.mpr (iB rfl),zero_mul])
  let x4:Qk ⊗[k] K→+* QK:=(k9 (R:=k) x2
      (aT k K QK) (fun _ _=>Commute.all _ _)).toRingHom
  let fwd:Qk ⊗[k] K→ₐ[K] QK :=
    { x4 with
      commutes':=fun c=>by
        change k9 x2 (aT k K QK) _
          ((1:Qk) ⊗ₜ[k] c)=algebraMap K QK c
        rw[Algebra.TensorProduct.lift_tmul,map_one,one_mul];rfl}
  let x0:RK→ₐ[K] Qk ⊗[k] K:=aeval fun r=>(qM (iS {g}) (X r)) ⊗ₜ[k] (1:K)
  have x1 : ∀p:MP (Fin n) k,x0 (Cf (algebraMap k K) p)=(qM _ p) ⊗ₜ[k] (1:K) :=
    fun p=>@AE k (Fin n) _
      (fun p=>x0 (Cf (algebraMap k K) p)=(qM (iS {g}) p) ⊗ₜ[k] (1:K)) p
      (fun c=>by
        rw[map_C,aeval_C]
        change (1:Qk) ⊗ₜ[k] algebraMap k K c=(algebraMap k Qk c) ⊗ₜ[k] (1:K)
        rw[Algebra.algebraMap_eq_smul_one (A:=K),b0,a9,Algebra.algebraMap_eq_smul_one (A:=Qk)])
      (fun _ _ h₁ h₂=>by rw[map_add,map_add,h₁,h₂,map_add,TensorProduct.add_tmul])
      (fun p r ih=>by
        rw[map_mul,map_X,map_mul,ih,aeval_X,Af,mul_one,map_mul])
  let bwd:QK→ₐ[K] Qk ⊗[k] K:=Br IK x0 (fun x hx=>by
    obtain⟨q,rfl⟩:=b8.mp hx
    have hg0:qM (iS {g}) g=0:=a3.mpr (iB rfl)
    rw[map_mul,x1,hg0,AV];exact zero_mul (x0 q))
  refine C8 fwd bwd (D0 fun q=>?_) (D0 fun z=>?_)
  · obtain⟨p,rfl⟩:=qS q
    exact @AE K (Fin n) _
      (fun p=>fwd (bwd (qM IK p))=qM IK p) p
      (fun c=>by
        show fwd (bwd (algebraMap K QK c))=algebraMap K QK c
        rw[bwd.commutes,fwd.commutes])
      (fun _ _ h₁ h₂=>by simp only[map_add,h₁,h₂])
      (fun p r ih=>by
        simp only[map_mul,ih];congr 1
        change fwd (x0 (X r))=qM IK (X r)
        rw[aeval_X];change x2 (qM _ (X r))*1=_
        rw[mul_one];change qM IK (Cf (algebraMap k K) (X r))=_
        rw[map_X])
  · refine AB z (by simp only[map_zero]) (fun q c=>?_)
      (fun _ _ h₁ h₂=>by simp only[map_add,h₁,h₂])
    obtain⟨p,rfl⟩:=qS q
    have hmul:(qM (iS {g}) p) ⊗ₜ[k] c=((qM (iS {g}) p) ⊗ₜ[k] (1:K))*((1:Qk) ⊗ₜ[k] c):=by
      rw[Af,mul_one,one_mul]
    change bwd (fwd ((qM (iS {g}) p) ⊗ₜ[k] c))=(qM (iS {g}) p) ⊗ₜ[k] c
    rw[hmul,map_mul,map_mul]
    have h1:bwd (fwd ((qM (iS {g}) p) ⊗ₜ[k] (1:K)))=(qM (iS {g}) p) ⊗ₜ[k] (1:K):=by
      have hf1:fwd ((qM (iS {g}) p) ⊗ₜ[k] (1:K))=qM IK (Cf (algebraMap k K) p):=by
        change (qM IK (Cf (algebraMap k K) p))*algebraMap K QK 1=_;rw[map_one,mul_one]
      rw[hf1];exact x1 p
    have h2:bwd (fwd ((1:Qk) ⊗ₜ[k] c))=(1:Qk) ⊗ₜ[k] c:=by
      have hf2:fwd ((1:Qk) ⊗ₜ[k] c)=algebraMap K QK c:=fwd.commutes c
      rw[hf2];exact bwd.commutes c
    rw[h1,h2]
private lemma yy (k K:Type u) [Field k] [Field K] [Algebra k K]
  (n:ℕ) (g p:MP (Fin n) k) :
  yB k K n g (qM (iS {g}) p ⊗ₜ[k] (1:K))=qM (iS {Cf (algebraMap k K) g})
    (Cf (algebraMap k K) p):=by
 let _:Algebra K ((MP (Fin n) k⧸iS {g}) ⊗[k] K):=Ag
 let IK:=iS {Cf (algebraMap k K) g}
 change (qM IK (Cf (algebraMap k K) p))*(algebraMap K (MP (Fin n) K⧸IK) (1:K))=_
 rw[map_one,mul_one]
private lemma z01 (F:Type u) [Field F] (n:ℕ) (j₁ j₀:Fin (n+1)):(projectiveSpace F n).basicOpen (chartSection F n 1 (X j₀) (Ct F j₀) j₁)=(zb F n j₁ j₀).1:=by
 let:GradedAlgebra (coordGrading F n):=a8
 let 𝒜:=coordGrading F n
 let s₀:=chartSection F n 1 (X j₀) (Ct F j₀) j₁
 obtain⟨e,he₁,_⟩:=zS F n j₁ j₀
 refine le_antisymm (fun pt hpt=>?_) (fun pt hpt=>?_)
 ·have x0:pt∈(coordChart F n j₁).1:=(projectiveSpace F n).basicOpen_le s₀ hpt
  change X j₁*X j₀∉pt.asHomogeneousIdeal.toIdeal
  intro hmul
  rcases pt.isPrime.mem_or_mem hmul with h1 | h0
  ·exact x0 h1
  ·have hpt':IsUnit ((projectiveSpace F n).presheaf.germ _ pt x0 s₀):=((projectiveSpace F n).mem_basicOpen s₀ pt x0).mp hpt
   have x1:(X j₀:MP (Fin (n+1)) F)∈𝒜 (1 • 1):=by
    change (X j₀).IsHomogeneous (1 • 1);rw[smul_eq_mul,mul_one];exact Ct F j₀
   have x5:=ConcreteCategory.congr_hom
    (ProjectiveSpectrum.Proj.awayToSection_germ 𝒜 (X j₁) pt x0)
    (oM 𝒜 (Ct F j₁) 1 (X j₀) x1)
   have:pt.asHomogeneousIdeal.toIdeal.IsPrime:=pt.isPrime
   have x4:a5 (X j₁)≤pt.asHomogeneousIdeal.toIdeal.primeCompl :=
    fun _ ⟨m,hm⟩ h=>x0 (pt.isPrime.mem_of_pow_mem m (by dsimp at hm;rwa[hm]))
   have hsu:IsUnit (Aw 𝒜 x4
     (oM 𝒜 (Ct F j₁) 1 (X j₀) x1)):=by
    have h1:=hpt'.map (Proj.stalkIso' 𝒜 pt).toRingHom
    have heq:(Proj.stalkIso' 𝒜 pt).toRingHom
      ((projectiveSpace F n).presheaf.germ _ pt x0 s₀) =
      Aw 𝒜 x4
       (oM 𝒜 (Ct F j₁) 1 (X j₀) x1):=by
     have hg1:((projectiveSpace F n).presheaf.germ _ pt x0) s₀=(Proj.stalkIso' 𝒜 pt).symm
        (Aw 𝒜 x4
         (oM 𝒜 (Ct F j₁) 1 (X j₀) x1)):=x5
     change (Proj.stalkIso' 𝒜 pt) (((projectiveSpace F n).presheaf.germ _ pt x0) s₀)=_
     rw[hg1];exact(Proj.stalkIso' 𝒜 pt).apply_symm_apply _
    exact heq▸h1
   have x2:IsUnit (lM (X j₀)
     ⟨X j₁^1,fun h=>x0 (pt.isPrime.mem_of_pow_mem 1 h)⟩ :
     lP pt.asHomogeneousIdeal.toIdeal):=by
    obtain⟨u,hu⟩:=hsu
    exact⟨⟨u.1.val,u.2.val,
      by rw[←oU,u.3,oO],
      by rw[←oU,u.4,oO]⟩,
     by change u.1.val=_;rw[hu];rfl⟩
   rw[lE,i5] at x2
   exact x2 h0
 ·let r10:=(homOfLE ((z7 F n j₁ j₀).trans_le inf_le_left)).op
  have x3:IsUnit ((projectiveSpace F n).presheaf.map r10 s₀):=by
   have heq:e ((projectiveSpace F n).presheaf.map r10 s₀)=zf j₁ j₀ (z0 j₁ (X j₀)):=by rw[he₁,zi]
   have hcu:IsUnit (zf j₁ j₀ (z0 j₁ (X j₀))):=ya (k:=F) j₁ j₀
   obtain⟨u,hu⟩:=(heq▸hcu).map e.symm
   rw[rY] at hu;exact hu▸u.isUnit
  have hbo:(zb F n j₁ j₀).1⊓(projectiveSpace F n).basicOpen s₀=(zb F n j₁ j₀).1:=by
   rw[←(projectiveSpace F n).basicOpen_res s₀
    (homOfLE ((z7 F n j₁ j₀).trans_le inf_le_left)).op]
   exact(projectiveSpace F n).basicOpen_of_isUnit x3
  exact(hbo.symm▸hpt:pt∈(zb F n j₁ j₀).1⊓_).2
private lemma zF (ctx:P5Ctx.{u}) {k:Type u} [Field k]
    {n d:ℕ} (hn:1≤n) (hd:1≤d) (hcase:2≤n∨d=1)
    {f:MP (Fin (n+1)) k} (hf:f.IsHomogeneous d) (hf0:f≠0)
    (J:(projectiveSpace k n).IdealSheafData)
    (hJ : ∀j:Fin (n+1),z6 J j=iS {z0 j f})
    (hSm:Smooth (J.subschemeι≫toBase k n)) :
    GeometricallyIntegral (J.subschemeι≫toBase k n):=by
  suffices hmain : ∀(K:Type u) [Field K] (y:Spec (.of K)⟶Spec (.of k)),IsIntegral (pullback (J.subschemeι≫toBase k n) y) from⟨fun {K} _ {y} {Z'} fst snd hpb =>
      have:=hmain K y;IsIntegral.of_isIso hpb.isoPullback.inv⟩
  intro K _ y
  let φ:k→+* K:=(Spec.preimage y).hom
  have hy:y=k4 (cH φ):=(Spec.map_preimage y).symm
  let:Algebra k K:=φ.toAlgebra
  let Z:=pullback (J.subschemeι≫toBase k n) y
  have:Smooth (cQ (J.subschemeι≫toBase k n) y):=inferInstance
  let fK:MP (Fin (n+1)) K:=Cf (algebraMap k K) f
  have hfK:fK.IsHomogeneous d:=hf.map _
  have xa:fK≠0:=fun h0=>hf0<|by
    ext e;apply(algebraMap k K).injective
    simpa[fK,coeff_map] using congrArg (coeff e) h0
  have x2 : ∀(j:Fin (n+1)) (p:MP (Fin (n+1)) k),Cf (algebraMap k K) (z0 j p)=z0 j (Cf (algebraMap k K) p):=fun j p=>by
    induction p using AE with
    | C c =>
      rw[show z0 j (C c)=C c from(z0 j).commutes c,map_C,map_C,show z0 j (C (algebraMap k K c))=C (algebraMap k K c) from(z0 j).commutes _]
    | add _ _ h1 h2=>simp only[map_add,h1,h2]
    | mul_X _ i ih =>
      simp only[map_mul,ih,map_X];congr 1
      by_cases hij:i=j
      · subst hij;rw[z1,z1,map_one]
      · rw[zj j i hij,zj j i hij,map_X]
  let Qk:Fin (n+1)→Type u:=fun j=>MP (Fin n) k⧸iS {z0 j f}
  let QK:Fin (n+1)→Type u:=fun j=>MP (Fin n) K⧸iS {z0 j fK}
  let ιk : ∀j,Spec (.of (Qk j))⟶J.subscheme:=fun j =>
    k4 (BQ (hJ j)).toCommRingCatIso.hom≫subschemeChartι J j
  have x6 : ∀j,IsIso (k4 (BQ (hJ j)).toCommRingCatIso.hom) :=
    fun j=>⟨k4 (BQ (hJ j)).toCommRingCatIso.inv,
      by rw[←k5,Iso.inv_hom_id,Spec.map_id],
      by rw[←k5,Iso.hom_inv_id,Spec.map_id]⟩
  have xc : ∀j,IsOpenImmersion (ιk j):=fun j=>by
    have:=x6 j;exact MorphismProperty.comp_mem (@IsOpenImmersion) _ _ inferInstance inferInstance
  have x1 : ∀j,(ιk j).opensRange=J.subschemeι ⁻¹ᵁ (coordChart k n j).1:=fun j=>by
    have:=x6 j
    exact(Scheme.Hom.opensRange_comp_of_isIso _ _).trans (opensRange_subschemeChartι J j)
  have x4 : ∀j,ιk j≫J.subschemeι≫toBase k n=k4 (cH (algebraMap k (Qk j))):=fun j=>by
    dsimp[ιk];rw[cL,subschemeChartι_toBase,←k5];rfl
  let x0 : ∀j,pullback (k4 (cH (algebraMap k (Qk j)))) y⟶Z:=fun j =>
    pullback.map _ _ _ _ (ιk j) (𝟙 _) (𝟙 _)
      (by rw[Category.comp_id,x4]) (by rw[Category.comp_id,Category.id_comp])
  have xd : ∀j,IsPullback (x0 j)
      (CO (k4 (cH (algebraMap k (Qk j)))) y)
      (CO (J.subschemeι≫toBase k n) y) (ιk j):=fun j=>by
    have hw:x0 j≫CO (J.subschemeι≫toBase k n) y=CO (k4 (cH (algebraMap k (Qk j)))) y≫ιk j:=pullback.lift_fst _ _ _
    have xi:x0 j≫cQ (J.subschemeι≫toBase k n) y=cQ (k4 (cH (algebraMap k (Qk j)))) y:=(pullback.lift_snd _ _ _).trans (Category.comp_id _)
    refine{ w:=hw,isLimit':=⟨Limits.PullbackCone.IsLimit.mk hw
      (fun s=>pullback.lift s.snd (s.fst≫cQ _ _) (by
        rw[cL,←pullback.condition,←cL,s.condition,cL,x4]))
      (fun s=>pullback.hom_ext
        (by rw[cL,hw,pullback.lift_fst_assoc,s.condition])
        (by rw[cL,xi,pullback.lift_snd]))
      (fun s=>pullback.lift_fst _ _ _)
      (fun s m h1 h2=>pullback.hom_ext (h2.trans (pullback.lift_fst _ _ _).symm)
        (by rw[pullback.lift_snd,←h1,cL,xi]))⟩}
  have x7 : ∀j,IsOpenImmersion (x0 j):=fun j=>by
    have:=xc j
    exact MorphismProperty.of_isPullback (P:=@IsOpenImmersion.{u}) (xd j).flip inferInstance
  let _ : ∀j,Algebra K ((Qk j) ⊗[k] K):=fun _=>Ag
  let eTK : ∀j,(Qk j) ⊗[k] K≃ₐ[K] QK j:=fun j =>
    (yB k K n (z0 j f)).trans
      { BQ (congrArg (fun z=>iS {z}) (x2 j f)) with
        commutes':=fun _=>rfl}
  let ψ : ∀j,Spec (.of (QK j))⟶Z:=fun j =>
    (Scheme.Spec.mapIso (eTK j).toCommRingCatIso.op≪≫(AlgebraicGeometry.pullbackSpecIso k (Qk j) K).symm≪≫pullback.congrHom rfl hy.symm).hom≫x0 j
  have x8 : ∀j,IsOpenImmersion (ψ j):=fun j=>by
    have:=x7 j
    exact MorphismProperty.comp_mem (@IsOpenImmersion) _ _ inferInstance inferInstance
  have xf : ∀j,ψ j≫cQ _ _=k4 (cH (algebraMap K (QK j))):=fun j=>by
    dsimp[ψ,x0]
    simp only[cL,pullback.congrHom_hom,pullback.lift_snd,Category.comp_id]
    rw[AlgebraicGeometry.pullbackSpecIso_inv_snd,←k5]
    congr 1;ext c;exact(eTK j).commutes c
  have xg : ∀j,ψ j≫CO _ _=k4 (cH ((eTK j).toRingHom.comp
        Aa))≫ιk j:=fun j=>by
    dsimp[ψ,x0]
    rw[cL,cL,pullback.lift_fst,←cL _ _ (ιk j),←cL _ _ (ιk j)]
    congr 1
    simp only[pullback.congrHom_hom,cL,pullback.lift_fst,Category.comp_id]
    rw[AlgebraicGeometry.pullbackSpecIso_inv_fst,←k5]
    rfl
  have x3 : ∀j,((ψ j).opensRange:Set Z)=(CO (J.subschemeι≫toBase k n) y) ⁻¹' ((ιk j).opensRange:Set J.subscheme) :=
    fun j=>by
      have:=x7 j
      have h1:((ψ j).opensRange:Set Z)=tR (x0 j):=congrArg SetLike.coe (Scheme.Hom.opensRange_comp_of_isIso _ (x0 j))
      rw[h1]
      have h2:=xd j
      have hrg:tR (x0 j)=tR (CO (CO (J.subschemeι≫toBase k n) y) (ιk j)):=by
        ext z;exact⟨fun ⟨w,hw⟩=>⟨h2.isoPullback.hom w, by
            rw[←hw,←Scheme.Hom.comp_apply,h2.isoPullback_hom_fst]⟩,
          fun ⟨w,hw⟩=>⟨h2.isoPullback.inv w, by
            rw[←hw,←Scheme.Hom.comp_apply,h2.isoPullback_inv_fst]⟩⟩
      rw[hrg,AlgebraicGeometry.Scheme.Pullback.range_fst];rfl
  have xb : ∀z:Z,∃j:Fin (n+1),z∈(ψ j).opensRange:=fun z=>by
    have hx:CO (J.subschemeι≫toBase k n) y z ∈
        (⨆ j:Fin (n+1),(subschemeChartι J j).opensRange):=by
      rw[iSup_opensRange_subschemeChartι];trivial
    obtain⟨j,hm⟩:=TopologicalSpace.Opens.mem_iSup.mp hx
    rw[opensRange_subschemeChartι,←x1 j] at hm
    exact⟨j, by change z∈((ψ j).opensRange:Set Z);rw[x3 j];exact hm⟩
  have xo : ∀j,aS K (QK j):=fun j=>by
    have:=x8 j
    have hs:Smooth (ψ j≫cQ _ _):=inferInstance
    rwa[xf j,HasRingHomProperty.Spec_iff (P:=@Smooth.{u}),CommRingCat.hom_ofHom,RingHom.smooth_algebraMap] at hs
  have hirr:Irreducible fK:=by
    rcases hcase with hn2 | hd1
    · exact yA ctx hn2 hd hfK xa xo
    · subst hd1
      refine⟨fun hu=>?_,fun P Q hPQ=>?_⟩
      · obtain⟨g,hfg⟩:=hu.exists_right_inv
        obtain⟨d₁,_,hf1,_,_⟩:=zL xa (fun h=>by simp[h] at hfg)
          (hfg.symm▸isHomogeneous_one _ K)
        obtain⟨e,he⟩:=support_nonempty.mpr xa
        have:=hfK (b2.mp he);have:=hf1 (b2.mp he);omega
      · obtain⟨d₁,d₂,hPh,hQh,_⟩:=zL
          (fun h=>xa (by simp[hPQ,h])) (fun h=>xa (by simp[hPQ,h])) (hPQ▸hfK)
        rcases(show d₁=0∨d₂=0 by omega) with rfl | rfl
        · left;have heq:=zn hPh
          have hc:coeff 0 P≠0:=fun h=>xa (by rw[hPQ,heq,h,map_zero,zero_mul])
          rw[heq];exact(Ne.isUnit hc).map C
        · right;have heq:=zn hQh
          have hc:coeff 0 Q≠0:=fun h=>xa (by rw[hPQ,heq,h,map_zero,mul_zero])
          rw[heq];exact(Ne.isUnit hc).map C
  obtain⟨hch_irr,⟨j₀,hnu₀⟩,hover⟩:=yK hn hd hfK hirr
  have xh : ∀j,¬IsUnit (z0 j fK)→IsDomain (QK j):=fun j hnu=>by
    have hp:Prime (z0 j fK):=UniqueFactorizationMonoid.irreducible_iff_prime.mp ((hch_irr j).resolve_left hnu)
    have:(iS {z0 j fK}).IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
    exact qD _
  have xl : ∀j,IsReduced (Spec (.of (QK j))):=fun j=>by
    by_cases hu:IsUnit (z0 j fK)
    · have:Subsingleton (QK j):=b9.mpr
        (iE _ (iB rfl) hu)
      have:IsReduced (QK j):=⟨fun _ _=>f3 _ _⟩
      infer_instance
    · have:=xh j hu;infer_instance
  have xk : ∀j₁:Fin (n+1),¬IsUnit (z0 j₁ fK)→(((ψ j₁).opensRange:Set Z) ∩ ((ψ j₀).opensRange:Set Z)).Nonempty:=fun j₁ hnu₁=>by
    have:=xh j₁ hnu₁
    have xn:qM (iS {z0 j₁ fK}) (z0 j₁ (X j₀))≠0 :=
      fun h0=>hover j₁ j₀ hnu₁ hnu₀ (a3.mp h0)
    let x9:Spec (.of (QK j₁)):=(⟨⊥,C2⟩:PrimeSpectrum (QK j₁))
    refine⟨ψ j₁ x9,⟨x9,rfl⟩,?_⟩
    rw[x3 j₀,Set.mem_preimage]
    rw[x1 j₀]
    change J.subschemeι ((CO (J.subschemeι≫toBase k n) y) (ψ j₁ x9)) ∈
      (coordChart k n j₀).1
    rw[show J.subschemeι ((CO (J.subschemeι≫toBase k n) y) (ψ j₁ x9))=(ιk j₁≫J.subschemeι) (k4 (cH ((eTK j₁).toRingHom.comp
        Aa)) x9) by
      change (ψ j₁≫CO _ _≫J.subschemeι) x9=_
      rw[←cL,xg j₁,cL];rfl]
    let qk:Spec (.of (Qk j₁)):=k4 (cH ((eTK j₁).toRingHom.comp
      Aa)) x9
    have xe:qM (iS {z0 j₁ f}) (z0 j₁ (X j₀)) ∉
        qk.asIdeal:=fun hm=>xn<|Ideal.mem_bot.mp<|by
      have hev:(eTK j₁) ((qM _ (z0 j₁ (X j₀))) ⊗ₜ[k] (1:K))=qM _ (z0 j₁ (X j₀)):=by
        dsimp only[eTK,AlgEquiv.trans_apply];rw[yy]
        change qM (iS {z0 j₁ fK})
          (Cf (algebraMap k K) (z0 j₁ (X j₀)))=_
        rw[x2,map_X]
      exact hev▸hm
    let s₀:=chartSection k n 1 (X j₀) (Ct k j₀) j₁
    suffices hbo:(ιk j₁≫J.subschemeι) qk∈(projectiveSpace k n).basicOpen s₀ by
      rw[z01,z7] at hbo;exact hbo.2
    have xm:ιk j₁≫J.subschemeι=(k4 (cH ((qM (iS {z0 j₁ f})).comp
          (z3 k n j₁).toRingHom))≫(coordChart k n j₁).2.isoSpec.inv) ≫
          (coordChart k n j₁).1.ι:=by
      dsimp[ιk];rw[cL,subschemeChartι_subschemeι,←cL,←cL]
      congr 2;rw[←k5];rfl
    rw[xm]
    let φ₁:=cH ((qM (iS {z0 j₁ f})).comp
      (z3 k n j₁).toRingHom)
    have hU:IsAffineOpen (coordChart k n j₁).1:=(coordChart k n j₁).2
    have hfs:(k4 φ₁) qk∈hU.fromSpec ⁻¹ᵁ (projectiveSpace k n).basicOpen s₀:=by
      rw[hU.fromSpec_preimage_basicOpen]
      intro hm;apply xe
      change qM _ (z3 k n j₁ s₀)∈qk.asIdeal at hm
      rwa[zi] at hm
    exact hfs
  have x5 : ∀j,¬IsUnit (z0 j fK)→IsIrreducible ((ψ j).opensRange:Set Z):=fun j hnu=>by
    have:=xh j hnu
    change IsIrreducible (tR (ψ j));rw[←Set.image_univ]
    exact(IrreducibleSpace.isIrreducible_univ (X:=Spec (.of (QK j)))).image
      (ψ j) (ψ j).continuous.continuousOn
  have hU₀_irr:=x5 j₀ hnu₀
  have xp:Nonempty Z:=hU₀_irr.1.nonempty
  have:IrreducibleSpace Z :=
    { toNonempty:=xp
      isPreirreducible_univ:=fun V₁ V₂ hV₁ hV₂ h1 h2=>by
        have xj : ∀{V:Set Z},IsOpen V→V.Nonempty→(((ψ j₀).opensRange:Set Z) ∩ V).Nonempty:=fun {V} hV ⟨z,hz⟩=>by
          obtain⟨j,hj⟩:=xb z
          have hnu : ¬IsUnit (z0 j fK):=fun hu=>by
            obtain⟨p,_⟩:=hj
            have:Subsingleton (QK j):=b9.mpr
              (iE _ (iB rfl) hu)
            exact p.isPrime.ne_top (f3 _ _)
          obtain⟨w,_,hwV,hw0⟩:=(x5 j hnu).2 V (ψ j₀).opensRange hV
            (ψ j₀).opensRange.2 ⟨z,hj,hz⟩ (xk j hnu)
          exact⟨w,hw0,hwV⟩
        obtain⟨w,_,hw1,hw2⟩:=hU₀_irr.2 V₁ V₂ hV₁ hV₂
          (xj hV₁ (by simpa using h1)) (xj hV₂ (by simpa using h2))
        exact⟨w,trivial,hw1,hw2⟩}
  let 𝒰:Z.OpenCover :=
    { I₀:=Fin (n+1),X:=fun j=>Spec (.of (QK j)),f:=ψ
      mem₀:=(Scheme.presieve₀_mem_precoverage_iff _).mpr
        ⟨fun z=>let ⟨j,p,hp⟩:=xb z;⟨j,p,hp⟩,x8⟩}
  have:IsReduced Z:=(@IsReduced.iff_of_openCover Z 𝒰).mpr xl
  exact isIntegral_of_irreducibleSpace_of_isReduced Z
private lemma z0q {k:Type u} [Field k]
    (I:Fin 2→Ideal (MP (Fin 1) k))
    (x1 : ∀j,I j = ⊤ ∨ (I j).IsPrime)
    (x9 : ∀(j₁ j₂:Fin 2) (g:MP (Fin 1) k),g∈I j₁→zf j₁ j₂ g∈(I j₂).map (algebraMap (MP (Fin 1) k)
        (lA (z0 (k:=k) j₂ (X j₁)))))
    (xh : ∃j₀:Fin 2,I j₀ ≠ ⊤)
    (xi : ¬(I 0 ≠ ⊤ ∧ I 1 ≠ ⊤ ∧ (X 0:MP (Fin 1) k)∈I 0)) :
    ∃(f g:MP (Fin 2) k),f.IsHomogeneous 1∧g.IsHomogeneous 1∧f≠0∧g≠0∧(∃jw:Fin 2,iS {z0 jw f}≠iS {z0 jw g})∧(∃jS:Fin 2,z0 jS f∉I jS)∧(∃jT:Fin 2,z0 jT g∉I jT)∧(∀j:Fin 2,aS k (MP (Fin 1) k⧸iS {z0 j f})∧aS k (MP (Fin 1) k⧸iS {z0 j g})∧aS k (MP (Fin 1) k⧸(I j⊔iS {z0 j f}))∧aS k (MP (Fin 1) k⧸(I j⊔iS {z0 j g}))∧aS k (MP (Fin 1) k⧸(I j⊔iS {z0 j f,z0 j g}))∧I j⊔iS {z0 j f,z0 j g} = ⊤):=by
  let R:=MP (Fin 1) k
  have x0 : ∀{J:Ideal R},J = ⊤ → aS k (R⧸J):=fun {J} h=>by
    have:Subsingleton (R⧸J):=b9.mpr h
    have:aF k (R⧸J):=Algebra.FormallySmooth.iff_comp_surjective.mpr fun {S} _ _ I hI f=>by
        have h10:(1:S⧸I)=0:=by
          rw[←map_one f,f3 (1:R⧸J) 0,map_zero]
        have h1S:(1:S)=0:=CM.mp<|by
          have hmem:(1:S)^2∈I^2:=C9 (a3.mp h10) 2
          rwa[hI,one_pow] at hmem
        have:Subsingleton S:=subsingleton_of_zero_eq_one h1S.symm
        exact⟨{ toFun:=0,map_one':=f3 _ _,map_mul':=fun _ _=>f3 _ _,map_zero':=f3 _ _,map_add':=fun _ _=>f3 _ _,commutes':=fun _=>f3 _ _},D0 fun _=>f3 _ _⟩
    exact⟨this,inferInstance⟩
  have xb : ∀c:k,aS k (R⧸iS {X 0+C c}):=fun c=>by
    let ev:R→ₐ[k] k:=aeval fun _=>-c
    let e1:MP (Fin 1) k≃ₐ[k] pY k:=(finSuccEquiv k 0).trans (Polynomial.mapAlgEquiv (isEmptyAlgEquiv k (Fin 0)))
    have xl : ∀a:k,e1 (C a)=pC a:=fun a=>by
      change Polynomial.map (isEmptyAlgEquiv k (Fin 0)).toRingHom (finSuccEquiv k 0 (C a))=_
      exact e1.commutes a
    have xk:e1 (X 0)=pX:=by
      change Polynomial.map (isEmptyAlgEquiv k (Fin 0)).toRingHom (finSuccEquiv k 0 (X 0))=_
      rw[finSuccEquiv_X_zero,Cr]
    have hev : ∀p:R,(e1 p).eval (-c)=ev p:=fun p=>by
      induction p using AE with
      | C a=>rw[xl,pK,aeval_C,Algebra.algebraMap_self,RingHom.id_apply]
      | add _ _ h1 h2=>rw[map_add,Polynomial.eval_add,map_add,h1,h2]
      | mul_X _ i ih =>
        fin_cases i;rw[Fin.zero_eta,map_mul,pM,ih,xk,pV,map_mul,aeval_X]
    have hker:rH ev.toRingHom=iS {X 0+C c}:=le_antisymm
      (fun p hp=>by
        obtain⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr ((hev p).trans hp)
        refine b8.mpr ⟨e1.symm q,e1.injective ?_⟩
        rw[map_mul,AlgEquiv.apply_symm_apply,hq];congr 1
        rw[map_add,xk,xl,sub_eq_add_neg,Polynomial.C_neg,neg_neg])
      (d7.mpr (i7.mpr (by
        show ev (X 0+C c)=0
        rw[map_add,aeval_X,aeval_C,Algebra.algebraMap_self,RingHom.id_apply,neg_add_cancel])))
    exact Algebra.Smooth.of_equiv (Bw
      (Br _ ev fun p hp=>show p∈rH ev.toRingHom from hker.symm▸hp)
      ⟨fun q₁ q₂ h=>by
          obtain⟨p₁,rfl⟩:=qS q₁
          obtain⟨p₂,rfl⟩:=qS q₂
          have h':ev p₁=ev p₂:=h
          exact d5.mpr (hker▸show ev (p₁ - p₂)=0 by rw[map_sub,h',sub_self]),
        fun a=>⟨qM _ (C a),show ev (C a)=a by rw[aeval_C,Algebra.algebraMap_self,RingHom.id_apply]⟩⟩).symm
  have x6:aS k (R⧸iS {(X 0:R)}):=by
    have h:=xb 0;rwa[map_zero,add_zero] at h
  have xc:aS k (R⧸iS {(X 0+1:R)}):=by
    have h:=xb 1;rwa[map_one] at h
  have xg:aS k (R⧸iS {(1+X 0:R)}):=by
    rwa[add_comm (1:R) (X 0)]
  have xf:aS k (R⧸iS {(1:R)}):=x0 (iE _ (iB rfl) isUnit_one)
  have x4:z0 (k:=k) (0:Fin 2) (X 1)=X 0:=by
    rw[zj 0 1 (by decide)];rfl
  have hd1_X0:z0 (k:=k) (1:Fin 2) (X 0)=X 0:=by
    rw[zj 1 0 (by decide)];rfl
  have xj:(X 0+X 1:MP (Fin 2) k).IsHomogeneous 1:=(Ct k 0).add (Ct k 1)
  have xe:(X 0+X 1:MP (Fin 2) k)≠0:=fun h=>one_ne_zero (α:=k)<|by
    have:=congrArg (eval (![1,0]:Fin 2→k)) h;simp at this
  have x7 : ∀c:k,iS {(1:R)}≠iS {X 0+C c}:=fun c h =>
    one_ne_zero (α:=k)<|by
      have hmem:(1:R)∈rH (eval (fun _:Fin 1=>-c)):=(d7.mpr (by
          intro q hq;rw[Bp.mp hq];change eval (fun _:Fin 1=>-c) (X 0+C c)=0;simp))
          (by rw[←h];exact iB (Set.mem_singleton 1))
      change eval (fun _:Fin 1=>-c) 1=0 at hmem;rw[map_one] at hmem;exact hmem
  have x2 : ∀{p:Ideal R},p.IsPrime→p ≠ ⊥ → p.IsMaximal:=fun {p} hp hne=>by
    let e1:MP (Fin 1) k≃ₐ[k] pY k:=(finSuccEquiv k 0).trans (Polynomial.mapAlgEquiv (isEmptyAlgEquiv k (Fin 0)))
    let pP:Ideal (pY k):=p.map e1.toRingHom
    have hpP:pP.IsPrime:=Ideal.map_isPrime_of_equiv e1.toRingEquiv
    have xm:pP ≠ ⊥:=fun h=>hne<|(Submodule.eq_bot_iff p).mpr fun g hg =>
      e1.injective (by rw[map_zero];exact CM.mp (h▸iM _ hg))
    have:pP.IsMaximal:=hpP.isMaximal xm
    refine Ah p<|(Bm
      (b1 p ((qM pP).comp e1.toRingHom)
        (fun _ h=>a3.mpr (iM _ h)))
      ⟨fun q₁ q₂ h=>by
          obtain⟨a₁,rfl⟩:=qS q₁
          obtain⟨a₂,rfl⟩:=qS q₂
          have hm:e1 (a₁ - a₂)∈pP:=a3.mp
            (by rw[map_sub,map_sub,sub_eq_zero];exact h)
          obtain⟨b,hb,hbe⟩:=(iO _ e1.surjective).mp hm
          exact d5.mpr (e1.injective hbe.symm▸hb),
        fun q=>by
          obtain⟨b,rfl⟩:=qS q
          exact⟨qM p (e1.symm b), by
            change qM pP (e1 (e1.symm b))=_;rw[AlgEquiv.apply_symm_apply]⟩⟩)
      |>.toMulEquiv.isField (g5 pP).toIsField
  have x3 : ∀(j₁ j₂:Fin 2),j₁≠j₂→(1:lA (z0 (k:=k) j₂ (X j₁)))∈(I j₂).map (algebraMap R _)→I j₂ ≠ ⊤ → (X 0:R)∈I j₂:=fun j₁ j₂ hne h1 hne2=>by
    have hp₂:=(x1 j₂).resolve_left hne2
    have hdu:z0 (k:=k) j₂ (X j₁)=X 0:=by
      rw[zj j₂ j₁ hne];exact congrArg X (f3 _ 0)
    obtain⟨⟨⟨a,ha⟩,⟨_,m,rfl⟩⟩,heq⟩:=(IsLocalization.mem_map_algebraMap_iff
      (a5 (z0 (k:=k) j₂ (X j₁))) _).mp h1
    dsimp only at heq;rw[one_mul] at heq
    obtain⟨sv,hmul⟩:=(IsLocalization.eq_iff_exists
      (a5 (z0 (k:=k) j₂ (X j₁))) _).mp heq
    rcases sv with ⟨_,r,rfl⟩
    dsimp only at hmul;rw[hdu,←pow_add] at hmul
    exact hp₂.mem_of_pow_mem (r+m) (hmul▸(I j₂).mul_mem_left _ ha)
  have x5 : ∀{J:Ideal R} {a:R},J.IsMaximal→a∉J→J⊔iS {a} = ⊤ :=
    fun hJ ha=>by
      by_contra hne
      exact ha ((hJ.eq_of_le hne le_sup_left).symm▸iW (iB rfl))
  have x8 : ∀J:Ideal R,J⊔iS {(1:R)} = ⊤:=fun J =>
    iE _ (iW (iB rfl)) isUnit_one
  by_cases h1_top:I 1 = ⊤
  · have xa:I 0 ≠ ⊤:=by rcases xh with ⟨j,hj⟩;fin_cases j;exacts [hj,absurd h1_top hj]
    have hx0:(X 0:R)∈I 0:=x3 1 0 (by decide)
      (by simpa using x9 1 0 1 (h1_top▸C4)) xa
    have hm0:=x2 ((x1 0).resolve_left xa)
      (fun hb=>X_ne_zero 0 (CM.mp (hb▸hx0)))
    have h1x:(1+X 0:R)∉I 0:=fun hm=>xa<|(BC _).mpr (by simpa using (I 0).sub_mem hm hx0)
    refine⟨X 0,X 0+X 1,Ct k 0,xj,X_ne_zero 0,xe,⟨0, by simp only[map_add,z1,x4];simpa[add_comm] using x7 1⟩,⟨0, by rw[z1];exact fun h=>xa ((BC _).mpr h)⟩,⟨0, by simp only[map_add,z1,x4];exact h1x⟩,fun j=>?_⟩
    fin_cases j
    · show aS k (R⧸iS {z0 0 (X 0)})∧aS k (R⧸iS {z0 0 (X 0+X 1)})∧aS k (R⧸(I 0⊔iS {z0 0 (X 0)}))∧aS k (R⧸(I 0⊔iS {z0 0 (X 0+X 1)}))∧aS k (R⧸(I 0⊔iS {z0 0 (X 0),z0 0 (X 0+X 1)}))∧I 0⊔iS {z0 0 (X 0),z0 0 (X 0+X 1)} = ⊤
      rw[map_add,z1,x4]
      have ht:I 0⊔iS {(1:R),1+X 0} = ⊤:=iE _ (iW (iB (by simp))) isUnit_one
      exact⟨xf,xg,x0 (x8 _),x0 (x5 hm0 h1x),x0 ht,ht⟩
    · show aS k (R⧸iS {z0 1 (X 0)})∧aS k (R⧸iS {z0 1 (X 0+X 1)})∧aS k (R⧸(I 1⊔iS {z0 1 (X 0)}))∧aS k (R⧸(I 1⊔iS {z0 1 (X 0+X 1)}))∧aS k (R⧸(I 1⊔iS {z0 1 (X 0),z0 1 (X 0+X 1)}))∧I 1⊔iS {z0 1 (X 0),z0 1 (X 0+X 1)} = ⊤
      rw[h1_top,map_add,z1,hd1_X0,top_sup_eq,top_sup_eq,top_sup_eq]
      exact⟨x6,xc,x0 rfl,x0 rfl,x0 rfl,rfl⟩
  · by_cases h0_top:I 0 = ⊤
    · have hx1:(X 0:R)∈I 1:=x3 0 1 (by decide)
        (by simpa using x9 0 1 1 (h0_top▸C4)) h1_top
      have hm1:=x2 ((x1 1).resolve_left h1_top)
        (fun hb=>X_ne_zero 0 (CM.mp (hb▸hx1)))
      have xq:(X 0+1:R)∉I 1:=fun hm=>h1_top<|(BC _).mpr (by simpa using (I 1).sub_mem hm hx1)
      refine⟨X 1,X 0+X 1,Ct k 1,xj,X_ne_zero 1,xe,⟨1, by simp only[map_add,z1,hd1_X0];simpa using x7 1⟩,⟨1, by rw[z1];exact fun h=>h1_top ((BC _).mpr h)⟩,⟨1, by simp only[map_add,z1,hd1_X0];exact xq⟩,fun j=>?_⟩
      fin_cases j
      · show aS k (R⧸iS {z0 0 (X 1)})∧aS k (R⧸iS {z0 0 (X 0+X 1)})∧aS k (R⧸(I 0⊔iS {z0 0 (X 1)}))∧aS k (R⧸(I 0⊔iS {z0 0 (X 0+X 1)}))∧aS k (R⧸(I 0⊔iS {z0 0 (X 1),z0 0 (X 0+X 1)}))∧I 0⊔iS {z0 0 (X 1),z0 0 (X 0+X 1)} = ⊤
        rw[h0_top,map_add,z1,x4,top_sup_eq,top_sup_eq,top_sup_eq]
        exact⟨x6,xg,x0 rfl,x0 rfl,x0 rfl,rfl⟩
      · show aS k (R⧸iS {z0 1 (X 1)})∧aS k (R⧸iS {z0 1 (X 0+X 1)})∧aS k (R⧸(I 1⊔iS {z0 1 (X 1)}))∧aS k (R⧸(I 1⊔iS {z0 1 (X 0+X 1)}))∧aS k (R⧸(I 1⊔iS {z0 1 (X 1),z0 1 (X 0+X 1)}))∧I 1⊔iS {z0 1 (X 1),z0 1 (X 0+X 1)} = ⊤
        rw[map_add,z1,hd1_X0]
        have ht:I 1⊔iS {(1:R),X 0+1} = ⊤:=iE _ (iW (iB (by simp))) isUnit_one
        exact⟨xf,xc,x0 (x8 _),x0 (x5 hm1 xq),x0 ht,ht⟩
    · have xn:(X 0:R)∉I 0:=fun h=>xi ⟨h0_top,h1_top,h⟩
      have xp:(X 0:R)∉I 1:=fun h=>xn<|x3 1 0 (by decide)
        (by
          exact(iE _ (x9 1 0 _ (hd1_X0.symm▸h))
            (ya (1:Fin 2) 0)) ▸
            C4) h0_top
      have xd : ∀j:Fin 2,aS k (R⧸(I j⊔iS {(X 0:R)})):=fun j=>by
        by_cases hb:I j = ⊥
        · rw[hb,bot_sup_eq];exact x6
        · have xo:I j ≠ ⊤:=by fin_cases j;exacts [h0_top,h1_top]
          have xr:(X 0:R)∉I j:=by fin_cases j;exacts [xn,xp]
          exact x0 (x5 (x2 ((x1 j).resolve_left xo) hb) xr)
      refine⟨X 0,X 1,Ct k 0,Ct k 1,X_ne_zero 0,X_ne_zero 1,⟨0, by rw[z1,x4];simpa using x7 0⟩,⟨1, by rw[hd1_X0];exact xp⟩,⟨0, by rw[x4];exact xn⟩,fun j=>?_⟩
      fin_cases j
      · show aS k (R⧸iS {z0 0 (X 0)})∧aS k (R⧸iS {z0 0 (X 1)})∧aS k (R⧸(I 0⊔iS {z0 0 (X 0)}))∧aS k (R⧸(I 0⊔iS {z0 0 (X 1)}))∧aS k (R⧸(I 0⊔iS {z0 0 (X 0),z0 0 (X 1)}))∧I 0⊔iS {z0 0 (X 0),z0 0 (X 1)} = ⊤
        rw[z1,x4]
        have ht:I 0⊔iS {(1:R),X 0} = ⊤:=iE _ (iW (iB (by simp))) isUnit_one
        exact⟨xf,x6,x0 (x8 _),xd 0,x0 ht,ht⟩
      · show aS k (R⧸iS {z0 1 (X 0)})∧aS k (R⧸iS {z0 1 (X 1)})∧aS k (R⧸(I 1⊔iS {z0 1 (X 0)}))∧aS k (R⧸(I 1⊔iS {z0 1 (X 1)}))∧aS k (R⧸(I 1⊔iS {z0 1 (X 0),z0 1 (X 1)}))∧I 1⊔iS {z0 1 (X 0),z0 1 (X 1)} = ⊤
        rw[z1,hd1_X0]
        have ht:I 1⊔iS {(X 0:R),1} = ⊤:=iE _ (iW (iB (by simp))) isUnit_one
        exact⟨x6,xf,xd 1,x0 (x8 _),x0 ht,ht⟩
private lemma yR {k B:Type u} [Field k] [CommRing B] [Algebra k B]
    [aS k B]:IsReduced B:=by
  refine⟨fun b ⟨r,hr⟩=>?_⟩
  by_contra hb0
  let ann:Ideal B :=
    { carrier := {x | x*b=0}
      add_mem':=fun {x y} hx hy=>by change (x+y)*b=0;rw[add_mul,hx,hy,add_zero]
      zero_mem':=zero_mul b
      smul_mem':=fun c {x} hx=>by change (c*x)*b=0;rw[mul_assoc,hx,mul_zero]}
  have x1:ann ≠ ⊤:=fun ht=>hb0<|by
    have h1:(1:B)∈ann:=by rw[ht];trivial
    simpa using (show(1:B)*b=0 from h1)
  obtain⟨m,hmm,hAnn⟩:=iX ann x1
  have:=hmm.isPrime
  obtain⟨s,hsm,d,_,_,_⟩:=Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R:=k) (p:=m)
  let S:=MP (Fin d) k
  let T:=lA s
  let F:=FractionRing S
  have:IsReduced (F ⊗[S] T):=Algebra.FormallyUnramified.isReduced_of_field F (F ⊗[S] T)
  have h0F:(1:F) ⊗ₜ[S] (algebraMap B T b)=0:=eq_zero_of_pow_eq_zero (n:=r) (by
      rw[Algebra.TensorProduct.tmul_pow,one_pow,←map_pow,hr,map_zero,TensorProduct.tmul_zero])
  have x0:gI
      (LinearMap.rTensor T (Algebra.linearMap S F)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (Algebra.linearMap S F)
      (AN S F)
  have x2:(1:S) ⊗ₜ[S] (algebraMap B T b)=0:=x0 (by
    rw[LinearMap.rTensor_tmul,Algebra.linearMap_apply,map_one,h0F,map_zero])
  have h0T:algebraMap B T b=0:=by
    simpa using congrArg (TensorProduct.lid S T) x2
  obtain⟨⟨_,e,rfl⟩,hkill⟩:=(jZ (a5 s) T b).mp h0T
  exact hsm (hmm.isPrime.mem_of_pow_mem e (hAnn (show s^e*b=0 from hkill)))
private theorem z1J (ctx:P5Ctx.{u}) : ∀(k:Type u) [Field k] [Fintype k] (n:ℕ),1≤n → ∀(X:Scheme.{u}) [IsIntegral X] (i:X⟶projectiveSpace k n) [cI i],Smooth (i≫toBase k n) → ∃(d:ℕ) (S T:Scheme.{u})
          (ιS:S⟶projectiveSpace k n) (ιT:T⟶projectiveSpace k n),
          IsHypersurfaceOfDegree k n d ιS ∧
          IsHypersurfaceOfDegree k n d ιT ∧
          ιS.ker≠ιT.ker ∧
          Smooth (ιS≫toBase k n) ∧
          GeometricallyIntegral (ιS≫toBase k n) ∧
          Smooth (ιT≫toBase k n) ∧
          GeometricallyIntegral (ιT≫toBase k n) ∧
          ¬IsIso (CO i ιS) ∧
          ¬IsIso (CO i ιT) ∧
          Dense (tR (CO (CO i ιS) (CO i ιT)))ᶜ ∧
          Smooth (CO i ιS≫i≫toBase k n) ∧
          Smooth (CO i ιT≫i≫toBase k n) ∧
          Smooth (CO (CO i ιS) (CO i ιT)≫CO i ιS≫i≫toBase k n):=by
  intro k _ _ n hn X _ i _ hXsm
  let I:Fin (n+1)→Ideal (MP (Fin n) k):=z6 i.ker
  have xf : ∀j,aS k (MP (Fin n) k⧸I j):=(zz i).mp hXsm
  have:IsIntegral i.ker.subscheme:=IsIntegral.of_isIso i.toImage
  have x0 : ∀j:Fin (n+1),I j = ⊤ ∨ (I j).IsPrime:=fun j=>by
    by_cases htop:I j = ⊤
    · exact Or.inl htop
    · right
      have:Nontrivial (MP (Fin n) k⧸I j):=g8.mpr htop
      have:IsIntegral (Spec (.of (MP (Fin n) k⧸I j))):=isIntegral_of_isOpenImmersion (subschemeChartι i.ker j)
      have:IsDomain (MP (Fin n) k⧸I j):=Function.Injective.isDomain (Scheme.ΓSpecIso (.of (MP (Fin n) k⧸I j))).inv.hom (Scheme.ΓSpecIso (.of _)).symm.commRingCatIsoToRingEquiv.injective
      exact(Ideal.Quotient.isDomain_iff_prime (I j)).mp inferInstance
  have xa:=z19 i.ker
  have x2 : ∃j₀:Fin (n+1),I j₀ ≠ ⊤:=by
    by_contra hall;push Not at hall
    exact(yb i hall).false (Classical.arbitrary X)
  suffices hfg : ∃(d:ℕ) (f g:MP (Fin (n+1)) k),1≤d∧(2≤n∨d=1)∧f.IsHomogeneous d∧g.IsHomogeneous d∧f≠0∧g≠0∧(∃jw,iS {z0 jw f}≠iS {z0 jw g})∧(∃jS,z0 jS f∉I jS)∧(∃jT,z0 jT g∉I jT)∧(∀j:Fin (n+1),aS k (MP (Fin n) k⧸iS {z0 j f})∧aS k (MP (Fin n) k⧸iS {z0 j g})∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f}))∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j g}))∧aS k (MP (Fin n) k⧸(I j⊔iS {z0 j f,z0 j g})))∧(∀(j:Fin (n+1)) (M:Ideal (MP (Fin n) k)) (u:MP (Fin n) k),M.IsMaximal→I j≤M→z0 j f∈M→z0 j g∈M→u∉M→u*z0 j g∉I j⊔iS {z0 j f}) by
    obtain⟨d,f,g,hd,hcase,hf,hg,hf0,hg0,⟨jw,hne_jw⟩,⟨jS,hjS⟩,⟨jT,hjT⟩,hsm5,hcut⟩:=hfg
    obtain⟨JS,_,hJSc,hShyp⟩:=yJ k n d (by omega) f hf hf0
    obtain⟨JT,_,hJTc,hThyp⟩:=yJ k n d (by omega) g hg hg0
    let ιS:=JS.subschemeι;let ιT:=JT.subschemeι
    have x7:ιS.ker=JS:=JS.ker_subschemeι
    have x8:ιT.ker=JT:=JT.ker_subschemeι
    have xq:Smooth (ιS≫toBase k n):=(zz ιS).mpr fun j=>by rw[x7,hJSc];exact(hsm5 j).1
    have xo:Smooth (ιT≫toBase k n):=(zz ιT).mpr fun j=>by rw[x8,hJTc];exact(hsm5 j).2.1
    have x1:(CO i ιS≫i).ker=i.ker⊔JS:=by rw[zP,x7]
    have x5:(CO i ιT≫i).ker=i.ker⊔JT:=by rw[zP,x8]
    have x6:(CO (CO i ιS) (CO i ιT)≫(CO i ιS≫i)).ker=i.ker⊔JS⊔JT:=by
      let p1:=CO (CO i ιS) (CO i ιT)
      let p2:=cQ (CO i ιS) (CO i ιT)
      refine le_antisymm ?_ (sup_le (sup_le ?_ ?_) ?_)
      · have hp:IsPullback p1 p2 (CO i ιS≫i) (CO i ιT≫i) :=
          { w:=by rw[←cL,pullback.condition,cL]
            isLimit':=⟨PullbackCone.IsLimit.mk _
              (fun s=>pullback.lift s.fst s.snd ((cancel_mono i).mp
                (by simpa only[cL] using s.condition)))
              (fun _=>pullback.lift_fst _ _ _) (fun _=>pullback.lift_snd _ _ _)
              (fun _ _ h1 h2=>pullback.hom_ext (h1.trans (pullback.lift_fst _ _ _).symm) (h2.trans (pullback.lift_snd _ _ _).symm))⟩}
        have xu:p1≫(CO i ιS≫i)=hp.isoPullback.hom≫(CO (CO i ιS≫i) (CO i ιT≫i)≫(CO i ιS≫i)):=by
          rw[←cL hp.isoPullback.hom,hp.isoPullback_hom_fst]
        rw[xu,Scheme.Hom.ker_comp_of_isIso,zP,x1,x5]
        exact sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      · exact(le_sup_left:i.ker ≤ i.ker⊔JS).trans (x1▸Scheme.Hom.le_ker_comp p1 _)
      · exact(le_sup_right:JS ≤ i.ker⊔JS).trans (x1▸Scheme.Hom.le_ker_comp p1 _)
      · rw[←cL,pullback.condition,cL]
        exact(le_sup_right:JT ≤ i.ker⊔JT).trans (x5▸Scheme.Hom.le_ker_comp p2 _)
    have xr:Smooth (CO i ιS≫i≫toBase k n):=by
      rw[←cL,zz]
      intro j;rw[x1,zK,hJSc];exact(hsm5 j).2.2.1
    have xs:Smooth (CO i ιT≫i≫toBase k n):=by
      rw[←cL,zz]
      intro j;rw[x5,zK,hJTc];exact(hsm5 j).2.2.2.1
    have xm:Smooth (CO (CO i ιS) (CO i ιT)≫CO i ιS≫i≫toBase k n):=by
      rw[←cL (CO i ιS),←cL,zz]
      intro j
      rw[x6,zK,zK,hJSc,hJTc,sup_assoc,←Ideal.span_union,Set.singleton_union]
      exact(hsm5 j).2.2.2.2
    have xj:Dense (tR (CO (CO i ιS) (CO i ιT)))ᶜ:=by
      let p1:=CO (CO i ιS) (CO i ιT)
      let α:=CO i ιS≫i
      rw[dense_iff_inter_open]
      intro V hV ⟨y,hyV⟩
      by_contra hemp
      have xy:V⊆tR p1:=fun z hz=>by
        by_contra hnz;exact hemp ⟨z,hz,hnz⟩
      let eY:pullback i ιS≅α.ker.subscheme:=asIso α.toImage
      have hx:eY.hom y∈(⨆ j:Fin (n+1),(subschemeChartι α.ker j).opensRange):=by
        rw[iSup_opensRange_subschemeChartι];trivial
      obtain⟨j,q₀,hq₀⟩:=TopologicalSpace.Opens.mem_iSup.mp hx
      let Bj:=MP (Fin n) k⧸z6 α.ker j
      have x4:z6 α.ker j=I j⊔iS {z0 j f}:=by
        rw[x1,zK,hJSc]
      let φj:Spec (.of Bj)⟶pullback i ιS:=subschemeChartι α.ker j≫eY.inv
      have xh:q₀∈φj ⁻¹' V:=by
        change eY.inv (subschemeChartι α.ker j q₀)∈V
        rw[hq₀];change (eY.hom≫eY.inv) y∈V;rw[eY.hom_inv_id];exact hyV
      obtain⟨_,⟨ub,rfl⟩,hq₀u,hub_sub⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
          xh (hV.preimage φj.continuous)
      obtain⟨u,rfl⟩:=qS ub
      have xn:qM (z6 α.ker j) (u*z0 j g)∈nilradical Bj:=by
        rw[nilradical,Ideal.radical_eq_sInf,Ideal.mem_sInf]
        rintro 𝔮 ⟨_,h𝔮⟩
        by_cases hu𝔮 : qM (z6 α.ker j) u ∈ 𝔮
        · rw[map_mul];exact 𝔮.mul_mem_right _ hu𝔮
        · obtain⟨w,hw⟩:=xy (hub_sub (show(⟨𝔮,h𝔮⟩:PrimeSpectrum Bj) ∈
            PrimeSpectrum.basicOpen _ from hu𝔮))
          have xk:z0 j g∈z6 (p1≫α).ker j:=by
            rw[x6,zK,hJTc];exact iW (iB rfl)
          obtain⟨sg,hsg,hsg_eq⟩:=(iO _ (z3 k n j).surjective).mp xk
          have xc:φj≫α=subschemeChartι α.ker j≫α.ker.subschemeι:=by
            have xw:eY.inv≫α=α.ker.subschemeι:=eY.inv_comp_eq.mpr α.toImage_imageι.symm
            dsimp[φj];rw[cL,xw]
          have xd:(p1≫α) w∉(projectiveSpace k n).basicOpen sg:=fun hbo=>by
            rw[Scheme.Hom.ker_apply] at hsg
            have h0:((p1≫α).app (coordChart k n j).1) sg=0:=hsg
            have hm:w∈(p1≫α) ⁻¹ᵁ (projectiveSpace k n).basicOpen sg:=hbo
            rw[Scheme.preimage_basicOpen,h0,Scheme.basicOpen_zero] at hm;exact hm
          have xt:qM (z6 α.ker j) (z0 j g) ∈ 𝔮:=by
            by_contra hng;apply xd
            have xl:(p1≫α) w=(φj≫α) ⟨𝔮,h𝔮⟩:=by
              change α (p1 w)=α (φj ⟨𝔮,h𝔮⟩);rw[hw]
            have xv:(p1≫α) w=(coordChart k n j).1.ι
                ((k4 (cH ((qM (z6 α.ker j)).comp
                  (z3 k n j).toRingHom))≫(coordChart k n j).2.isoSpec.inv)
                  ⟨𝔮,h𝔮⟩):=by
              rw[xl,xc,subschemeChartι_subschemeι];rfl
            rw[xv]
            let φg:=cH ((qM (z6 α.ker j)).comp
              (z3 k n j).toRingHom)
            have xe:(k4 φg) ⟨𝔮,h𝔮⟩ ∈
                (coordChart k n j).2.fromSpec ⁻¹ᵁ (projectiveSpace k n).basicOpen sg:=by
              have hU:IsAffineOpen (coordChart k n j).1:=(coordChart k n j).2
              change (k4 φg) ⟨𝔮,h𝔮⟩∈hU.fromSpec ⁻¹ᵁ (projectiveSpace k n).basicOpen sg
              rw[hU.fromSpec_preimage_basicOpen]
              change φg.hom sg ∉ 𝔮
              change qM (z6 α.ker j) (z3 k n j sg) ∉ 𝔮
              rwa[hsg_eq]
            exact xe
          rw[map_mul];exact 𝔮.mul_mem_left _ xt
      have:aS k Bj:=by
        change aS k (MP (Fin n) k⧸z6 α.ker j)
        rw[x4];exact(hsm5 j).2.2.1
      have:IsReduced Bj:=yR (k:=k) (B:=Bj)
      have x9:u*z0 j g∈I j⊔iS {z0 j f}:=x4▸a3.mp (by rw[nilradical_eq_zero] at xn;exact xn)
      have xp:qM (z6 α.ker j) u≠0 :=
        fun h0=>hq₀u (h0▸q₀.asIdeal.zero_mem)
      have:IsJacobsonRing Bj:=isJacobsonRing_quotient
      have xx:(⊥ : Ideal Bj).jacobson = ⊥:=(@IsJacobsonRing.out Bj _ isJacobsonRing_quotient ⊥)
          (Ideal.radical_eq_iff.mp (nilradical_eq_zero (R:=Bj)))
      have ⟨m,hmm,hum⟩ : ∃m:Ideal Bj,m.IsMaximal∧qM (z6 α.ker j) u∉m:=by
        by_contra hall;push Not at hall
        have hm:qM (z6 α.ker j) u∈(⊥ : Ideal Bj).jacobson:=Ideal.mem_sInf.mpr fun m ⟨_,hm⟩=>hall m hm
        rw[xx,CM] at hm;exact xp hm
      have:m.IsMaximal:=hmm
      let M:Ideal (MP (Fin n) k):=m.comap (qM (z6 α.ker j))
      have hMm:M.IsMaximal:=Ideal.comap_isMaximal_of_surjective _ qS
      have xg:I j⊔iS {z0 j f}≤M:=x4▸fun x hx=>by
        change qM _ x∈m
        rw[a3.mpr hx];exact m.zero_mem
      exact hcut j M u hMm (le_sup_left.trans xg)
        (le_sup_right.trans xg (iB rfl))
        ((hMm.isPrime.mem_or_mem (xg x9)).resolve_left hum) hum x9
    exact⟨d,JS.subscheme,JT.subscheme,ιS,ιT,hShyp,hThyp,fun heq=>hne_jw (by rw[←hJSc,←hJTc,←x7,←x8,heq]),xq,zF ctx hn hd hcase hf hf0 JS hJSc xq,xo,zF ctx hn hd hcase hg hg0 JT hJTc xo,y6 i ιS (by rw[x7,hJSc];exact iB rfl) hjS,y6 i ιT (by rw[x8,hJTc];exact iB rfl) hjT,xj,xr,xs,xm⟩
  by_cases hn2:2≤n
  · obtain⟨d,f,g,hd,hf,hg,hf0,hg0,⟨jw,Mw,_,hfM,hgM⟩,hjS,hjT,hsm5,hcut⟩:=ctx.exists_pair (k:=k) hn2 I xf x0 xa x2
    exact⟨d,f,g,hd,Or.inl hn2,hf,hg,hf0,hg0,⟨jw,fun heq=>hgM (d7.mpr (i7.mpr hfM) (heq▸iB rfl))⟩,hjS,hjT,hsm5,hcut⟩
  · have hn1:n=1:=by omega
    subst hn1
    have xi : ¬(I 0 ≠ ⊤ ∧ I 1 ≠ ⊤ ∧ (CI 0:MP (Fin 1) k)∈I 0):=by
      rintro⟨h0,h1,hx0⟩
      have x3 : ∀j:Fin 2,I j ≠ ⊤ → ((subschemeChartι i.ker j).opensRange:Set i.ker.subscheme).Nonempty:=fun j hj=>by
        have:Nontrivial (MP (Fin 1) k⧸I j):=g8.mpr hj
        obtain⟨p⟩:=(inferInstance:Nonempty (Spec (.of (MP (Fin 1) k⧸I j))))
        exact⟨subschemeChartι i.ker j p,p,rfl⟩
      obtain⟨z,_,hz0,hz1⟩:=(IrreducibleSpace.isIrreducible_univ (X:=i.ker.subscheme)).2 _ _
        (subschemeChartι i.ker 0).opensRange.2 (subschemeChartι i.ker 1).opensRange.2
        (by simpa using x3 0 h0) (by simpa using x3 1 h1)
      change z∈(subschemeChartι i.ker 0).opensRange at hz0
      change z∈(subschemeChartι i.ker 1).opensRange at hz1
      rw[opensRange_subschemeChartι] at hz0 hz1
      have xA:i.ker.subschemeι z∈(zb k 1 0 1).1:=(z7 k 1 0 1).symm▸⟨hz0,hz1⟩
      have xz:z0 (k:=k) (0:Fin 2) (CI 1)=CI 0:=by
        rw[zj 0 1 (by decide)];rfl
      have xb:(1:Γ(projectiveSpace k 1,(zb k 1 0 1).1)) ∈
          i.ker.ideal (zb k 1 0 1):=by
        obtain⟨e,he₁,_⟩:=zS k 1 0 1
        obtain⟨s,hs,hse⟩:=(iO _ (z3 k 1 0).surjective).mp hx0
        have hmap:=i.ker.map_ideal (U:=zb k 1 0 1) (V:=coordChart k 1 0)
          ((z7 k 1 0 1).trans_le inf_le_left)
        have hrs:(projectiveSpace k 1).presheaf.map
            (homOfLE ((z7 k 1 0 1).trans_le inf_le_left)).op s ∈
            i.ker.ideal (zb k 1 0 1):=hmap▸iM _ hs
        let r01:=(homOfLE ((z7 k 1 0 1).trans_le inf_le_left)).op
        have hcs:e ((projectiveSpace k 1).presheaf.map r01 s)=zf (0:Fin 2) 1 (z0 0 (CI 1)):=by rw[he₁,hse,xz]
        have hcu:IsUnit (e ((projectiveSpace k 1).presheaf.map r01 s)):=hcs▸ya (0:Fin 2) 1
        obtain⟨u,hu⟩:=hcu.map e.symm
        rw[rY] at hu
        exact(iE _ hrs (hu▸u.isUnit))▸C4
      rw[←i.ker.ker_subschemeι,Scheme.Hom.ker_apply] at xb
      have h10:(i.ker.subschemeι.app (zb k 1 0 1).1) 1=0:=xb
      have hm:z∈i.ker.subschemeι ⁻¹ᵁ (projectiveSpace k 1).basicOpen
          (1:Γ(projectiveSpace k 1,(zb k 1 0 1).1)):=by
        rwa[(projectiveSpace k 1).basicOpen_of_isUnit isUnit_one]
      rw[Scheme.preimage_basicOpen,h10,Scheme.basicOpen_zero] at hm;exact hm
    obtain⟨f,g,hf,hg,hf0,hg0,hne,hjS,hjT,hsm6⟩:=z0q I x0 xa x2 xi
    refine⟨1,f,g,le_rfl,Or.inr rfl,hf,hg,hf0,hg0,hne,hjS,hjT,fun j=>⟨(hsm6 j).1,(hsm6 j).2.1,(hsm6 j).2.2.1,(hsm6 j).2.2.2.1,(hsm6 j).2.2.2.2.1⟩,fun j M _ hMm hIM hfM hgM _ _=>hMm.ne_top (top_le_iff.mp<|(hsm6 j).2.2.2.2.2▸sup_le hIM (d7.mpr (by rintro _ (rfl | rfl);exacts [hfM,hgM])))⟩
end N6
private lemma z1U:N6.P5Ctx.{u}:=⟨fun {K} _ P _ _ _ _ _ _ _ a ha hsm ha2 =>
   @N2.zA K _ P _ _ _ _ _ _ _ a ha
    (e6 (by norm_num) ha2) hsm ha2,
  fun {k} _ _ {_} hn I h1 h2 h3 =>
   N5.z0i (z1R k) hn I h1 h2 h3⟩
theorem OMA.solution : type_of% @OMA.S_mo_242320.main := N6.z1J z1U
