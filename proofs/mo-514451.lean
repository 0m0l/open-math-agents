import OMAStatements.S_mo_514451
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open HomogeneousLocalization (fromZeroRingHom Away awayMap awayMap_mk val_injective_iff val_mul)
open HomogeneousLocalization.Away (val_mk)
open IsOpenImmersion (isoOfRangeEq)
open IsScalarTower (algebraMap_apply)
open MorphismProperty (of_isPullback comp_mem)
open HomogeneousIdeal (irrelevant)
open DirectSum (decompose)
open PresheafedSpace.Hom (stalkMap)
open AddSubmonoidClass (coe_finsetSum)
open Proj (awayToSection basicOpenIsoAway_hom toSpecZero)
open MvPolynomial (aeval_X coeff_monomial)
open Localization (mk_eq_mk_iff r_iff_exists)
open Finset (sum_insert sum_congr mul_sum sum_mul prod_mul_distrib sum_add_distrib)
open Ideal.Quotient (eq_zero_iff_mem)
open Scheme (preimage_basicOpen_top ΓSpecIso_inv_naturality)
open Submodule (mem_colon_singleton)
open IsZariskiLocalAtTarget (iff_of_iSup_eq_top)
open Scheme.Pullback (exists_preimage_pullback)
open Scheme.Cover (ι_glueMorphisms)
open TopCat.Sheaf (eq_of_locally_eq)
namespace Q
lemma _cA {C:Type*} [Category C] {W X Y Z:C} (f:W⟶X) (g:X⟶Y) (h:Y⟶Z):(f≫g)≫h=f≫g≫h:=Category.assoc f g h
lemma _cI {C:Type*} [Category C] {X Y:C} (f:X⟶Y):𝟙 X≫f=f:=Category.id_comp f
lemma _cC {C:Type*} [Category C] {X Y:C} (f:X⟶Y):f≫𝟙 Y=f:=Category.comp_id f
abbrev _cO (R:Type _) [CommRing R]:CommRingCat:=CommRingCat.of R
abbrev _oH {R S:Type _} [CommRing R] [CommRing S] (f:R→+*S):CommRingCat.of R⟶CommRingCat.of S:=CommRingCat.ofHom f
abbrev _sP {M:Type _} [Monoid M] (x:M):=Submonoid.powers x
lemma _sE {α:Sort _} {p:α→Prop} {a₁ a₂:Subtype p} (h:a₁.1=a₂.1):a₁=a₂:=Subtype.ext h
abbrev _iQ {R:Type _} [CommRing R] (I:Ideal R):=Ideal.Quotient.mk I
lemma _iF {X Y Z:Scheme} (f:X⟶Z) (g:Y⟶Z) [IsOpenImmersion f] [IsOpenImmersion g] (h:Set.range f=Set.range g):(IsOpenImmersion.isoOfRangeEq f g h).hom≫g=f:=IsOpenImmersion.isoOfRangeEq_hom_fac f g h
lemma _fC {C D:Type*} [Category C] [Category D] (F:C⥤D) {X Y Z:C} (f:X⟶Y) (g:Y⟶Z):F.map (f≫g)=F.map f≫F.map g:=F.map_comp f g
lemma _fU {α:Type*} [Fintype α] (x:α):x∈Finset.univ:=Finset.mem_univ x
lemma _zL:0<1:=Nat.zero_lt_one
abbrev _fJ {α β:Sort _} (f:α→β):=Function.Injective f
lemma _iH {C:Type*} [Category C] {X Y:C} (f:X⟶Y) [IsIso f]:inv f≫f=𝟙 Y:=IsIso.inv_hom_id f
lemma _hI {C:Type*} [Category C] {X Y:C} (f:X⟶Y) [IsIso f]:f≫inv f=𝟙 X:=IsIso.hom_inv_id f
lemma _sC {X Y Z:Scheme} (f:X⟶Y) (g:Y⟶Z) (U:Z.Opens):(f≫g).app U=g.app U≫f.app (g ⁻¹ᵁ U):=Scheme.Hom.comp_app f g U
lemma _sI {X:Scheme} (U:X.Opens):Set.range U.ι=(U:Set X):=Scheme.Opens.range_ι U
lemma _mR {X Y:Scheme} (f:X⟶Y) (U:Y.Opens):(f ∣_ U)≫U.ι=(f ⁻¹ᵁ U).ι≫f:=morphismRestrict_ι f U
lemma _cG {α:Sort _} {β:Sort _} {a₁ a₂:α} (f:α→β) (h:a₁=a₂):f a₁=f a₂:=congrArg f h
lemma _iB {R S:CommRingCat} (f:R⟶S):IsIso f↔Function.Bijective f:=ConcreteCategory.isIso_iff_bijective f
abbrev _cR (R:Type _):=CommRing R
abbrev _mP (σ R:Type _) [CommSemiring R]:=MvPolynomial σ R
abbrev _pF {C:Type*} [Category C] {X Y Z:C} (f:X⟶Z) (g:Y⟶Z) [Limits.HasPullback f g]:=Limits.pullback.fst f g
abbrev _pS {C:Type*} [Category C] {X Y Z:C} (f:X⟶Z) (g:Y⟶Z) [Limits.HasPullback f g]:=Limits.pullback.snd f g
abbrev _iO {X Y:Scheme} (f:X⟶Y):=IsOpenImmersion f
abbrev _qC {X Y:Scheme} (f:X⟶Y):=QuasiCompact f
abbrev _iS {X Y:Scheme} (f:X⟶Y):=IsSeparated f
abbrev _dE (α:Sort _):=DecidableEq α
lemma _cM {C:Type*} [Category C] {X Y Z:C} (f:Y⟶Z) [Mono f] {g h:X⟶Y} : g≫f=h≫f↔g=h:=cancel_mono f
lemma _cE {C:Type*} [Category C] {X Y Z:C} (f:X⟶Y) [Epi f] {g h:Y⟶Z} : f≫g=f≫h↔g=h:=cancel_epi f
lemma _sB {R A:Type*} [CommSemiring R] [Semiring A] [Algebra R A] (S:Subalgebra R A) (r:R):algebraMap R A r∈S:=S.algebraMap_mem r
lemma _cH {R S T:CommRingCat} (f:R⟶S) (g:S⟶T):(f≫g).hom=g.hom.comp f.hom:=CommRingCat.hom_comp f g
lemma _sMc {R S T:CommRingCat} (f:R⟶S) (g:S⟶T):Spec.map (f≫g)=Spec.map g≫Spec.map f:=Spec.map_comp f g
abbrev _gS (R:CommRingCat):=Scheme.ΓSpecIso R
abbrev _oL {X Y Z:Scheme} (f:X⟶Z) (g:Y⟶Z) [IsOpenImmersion f] (h:Set.range g⊆Set.range f):=IsOpenImmersion.lift f g h
lemma _oF {X Y Z:Scheme} (f:X⟶Z) (g:Y⟶Z) [IsOpenImmersion f] (h:Set.range g⊆Set.range f):IsOpenImmersion.lift f g h≫f=g:=IsOpenImmersion.lift_fac f g h
abbrev _fR (R:Type _) [CommRing R]:=FractionRing R
abbrev _lAy {R:Type _} [CommRing R] (r:R):=Localization.Away r
abbrev _lAw {R:Type _} [CommRing R] (r:R) (S:Type _) [CommRing S] [Algebra R S]:=IsLocalization.Away r S
lemma _sEl {α:Sort _} [Subsingleton α] (a b:α):a=b:=Subsingleton.elim a b
lemma _pMR {X Y:Scheme} (f:X⟶Y) (U:Y.Opens):IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f:=isPullback_morphismRestrict f U
lemma _sCT {X Y Z:Scheme} (f:X⟶Y) (g:Y⟶Z):(f≫g).appTop=g.appTop≫f.appTop:=Scheme.Hom.comp_appTop f g
lemma _iCc {X Y Z:Scheme} (f:X⟶Y) (g:Y⟶Z) [IsClosedImmersion f] [IsClosedImmersion g]:IsClosedImmersion (f≫g):=IsClosedImmersion.comp f g
abbrev _eH {C:Type*} [Category C] {X Y:C} (p:X=Y):X⟶Y:=eqToHom p
abbrev _hO {α:Type*} [Preorder α] {a b:α} (h:a≤b):a⟶b:=homOfLE h
abbrev _nE (α:Sort _):=Nonempty α
lemma _mS {X:Type*} [TopologicalSpace X] {ι:Sort*} {s:ι→Opens X} {x:X} : x∈⨆ i,s i↔∃ i,x∈s i:=Opens.mem_iSup
lemma _pL {C:Type*} [Category C] {W X Y Z:C} {f:X⟶Z} {g:Y⟶Z} [Limits.HasPullback f g] (h:W⟶X) (k:W⟶Y) (w:h≫f=k≫g):Limits.pullback.lift h k w≫Limits.pullback.fst f g=h:=Limits.pullback.lift_fst h k w
lemma _pR {C:Type*} [Category C] {W X Y Z:C} {f:X⟶Z} {g:Y⟶Z} [Limits.HasPullback f g] (h:W⟶X) (k:W⟶Y) (w:h≫f=k≫g):Limits.pullback.lift h k w≫Limits.pullback.snd f g=k:=Limits.pullback.lift_snd h k w
lemma _mSM {σ R:Type*} [CommSemiring R] {s:σ→₀ℕ} {a:R} : (MvPolynomial.monomial s a).support⊆{s}:=MvPolynomial.support_monomial_subset
end Q
open Q
namespace N0
universe u
section PrimaryDecomposition
def E3 {A:Type u} [_cR A] (I:Ideal A):Prop:=I≠⊤∧∀ J K:Ideal A,I=J⊓K→I=J∨I=K
lemma O6 {A:Type u} [_cR A] [IsNoetherianRing A]
   (I:Ideal A) :
   ∃ s:Finset (Ideal A),(∀ Q∈s,E3 Q)∧s.inf id=I:=by
 classical
 refine IsNoetherian.induction (P:=fun I:Ideal A =>
   ∃ s:Finset (Ideal A),(∀ Q∈s,E3 Q)∧s.inf id=I) ?_ I
 intro I ih
 by_cases htop:I=⊤
 · exact ⟨∅,by simp,by simp [htop]⟩
 · by_cases hirr:E3 I
   · exact ⟨{I},by simp [hirr],by simp⟩
   · rw [E3] at hirr
     push Not at hirr
     rcases hirr htop with ⟨J,K,hI,z,w⟩
     have v:I < J:=lt_of_le_of_ne (hI ▸ inf_le_left) z;have y:I < K:=lt_of_le_of_ne (hI ▸ inf_le_right) w
     rcases ih J v with ⟨s₁,hs₁,hinf₁⟩
     rcases ih K y with ⟨s₂,hs₂,hinf₂⟩
     refine ⟨s₁ ∪ s₂,?_,?_⟩
     · intro Q hQ
       rcases Finset.mem_union.mp hQ with hQ | hQ
       · exact hs₁ Q hQ
       · exact hs₂ Q hQ
     · rw [Finset.inf_union,hinf₁,hinf₂,← hI]
lemma L7 {A:Type u} [_cR A] [IsNoetherianRing A]
   {Q:Ideal A} (hQ:E3 Q):Q.IsPrimary:=by
 rw [Ideal.isPrimary_iff]
 refine ⟨hQ.1,?_⟩
 intro x y hxy
 by_contra h
 push Not at h
 rcases h with ⟨qa,v⟩
 let K:ℕ →o Ideal A :=
   { toFun:=fun n=>Q.colon {(y ^ n:A)}
     monotone':=by
       intro m n hmn z hz;rw [mem_colon_singleton] at hz ⊢
       have t:y ^ n=y ^ (n - m)*y ^ m:=by
         rw [← pow_add,Nat.sub_add_cancel hmn]
       rw [smul_eq_mul,t,mul_comm (y ^ (n - m)),← mul_assoc]
       exact Q.mul_mem_right (y ^ (n - m)) (by simpa [smul_eq_mul] using hz) }
 obtain ⟨N,hN⟩:=monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing A› K
 have j:K (N+1)=K N:=(hN (N+1) (Nat.le_succ N)).symm
 have p:Q=(Q⊔Ideal.span {y ^ N})⊓(Q⊔Ideal.span {x}):=by
   apply le_antisymm
   · exact le_inf le_sup_left le_sup_left
   · intro z ⟨hz1,hz2⟩
     change z∈Q⊔Ideal.span {y ^ N} at hz1
     change z∈Q⊔Ideal.span {x} at hz2
     rw [Submodule.mem_sup] at hz1 hz2
     rcases hz1 with ⟨q₁,hq₁,r₁,hr₁,hzq₁⟩
     rcases hz2 with ⟨q₂,hq₂,r₂,hr₂,hzq₂⟩
     rw [Ideal.mem_span_singleton] at hr₁ hr₂
     rcases hr₁ with ⟨a,rfl⟩
     rcases hr₂ with ⟨b,rfl⟩
     have qb:y*z∈Q:=by
       rw [← hzq₂,mul_add]
       refine Q.add_mem (Q.mul_mem_left y hq₂) ?_
       have:y*(x*b)=(x*y)*b:=by ring
       rw [this];exact Q.mul_mem_right b hxy
     have f:a*y ^ (N+1)∈Q:=by
       have h1:a*y ^ (N+1)=y*z - y*q₁:=by
         rw [← hzq₁];ring
       rw [h1];exact Q.sub_mem qb (Q.mul_mem_left y hq₁)
     have w:a∈K (N+1):=by
       change a∈Q.colon {y ^ (N+1)}
       rw [mem_colon_singleton,smul_eq_mul];exact f
     rw [j] at w
     change a∈Q.colon {y ^ N} at w
     rw [mem_colon_singleton,smul_eq_mul] at w;rw [← hzq₁];exact Q.add_mem hq₁ (by simpa [mul_comm] using w)
 rcases hQ.2 _ _ p with h1 | h2
 · have c:y ^ N∈Q:=by
     have:y ^ N∈Q⊔Ideal.span {y ^ N}:=Submodule.mem_sup_right (Ideal.subset_span rfl)
     rwa [← h1] at this
   exact v ⟨N,c⟩
 · have hx:x∈Q:=by
     have:x∈Q⊔Ideal.span {x}:=Submodule.mem_sup_right (Ideal.subset_span rfl)
     rwa [← h2] at this
   exact qa hx
lemma G2 {A:Type u} [_cR A] [IsNoetherianRing A]
   (I:Ideal A) :
   ∃ s:Finset (Ideal A),(∀ Q∈s,Q.IsPrimary)∧s.inf id=I:=by
 obtain ⟨s,hs,w⟩:=O6 I
 exact ⟨s,fun Q hQ=>L7 (hs Q hQ),w⟩
lemma B8 {A:Type u} [_cR A] [Nontrivial A]
   [IsNoetherianRing A] :
   ∃ (r:ℕ) (q:Fin r→Ideal A),(∀ i,(q i).IsPrimary)∧⨅ i,q i=⊥:=by
 classical
 obtain ⟨s,hs,w⟩:=G2 (⊥ : Ideal A)
 let e:Fin s.card ≃ s:=(Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
 refine ⟨s.card,fun i=>(e i).1,fun i=>hs _ (e i).2,?_⟩
 rw [← w,Finset.inf_eq_iInf];apply le_antisymm
 · rw [le_iInf_iff]
   intro Q;rw [le_iInf_iff];intro hQ;exact iInf_le_of_le (e.symm ⟨Q,hQ⟩) (by simp)
 · rw [le_iInf_iff]
   intro i;exact iInf_le_of_le (e i).1 (iInf_le_of_le (e i).2 le_rfl)
lemma B5 {A:Type u} [_cR A] {Q:Ideal A}
   (hQ:Q.IsPrimary) {s:A} (hs:s ∉ Q.radical) :
   ∀ x:A ⧸ Q,_iQ Q s*x=0→x=0:=by
 intro x hx
 obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
 rw [← map_mul,eq_zero_iff_mem] at hx;rw [eq_zero_iff_mem]
 rcases (Ideal.isPrimary_iff.mp hQ).2 (mul_comm s a ▸ hx) with ha | hs'
 · exact ha
 · exact absurd hs' hs
lemma x2 {A:Type u} [_cR A] {Q:Ideal A}
   (hQ:Q.IsPrimary) {s:A} (hs:s ∉ Q.radical) :
   _fJ (algebraMap (A ⧸ Q) (_lAy (_iQ Q s))):=by
 intro x y hxy;rw [IsLocalization.eq_iff_exists (_sP (_iQ Q s))] at hxy
 rcases hxy with ⟨⟨c,n,rfl⟩,hc⟩
 have h0:_iQ Q s ^ n*(x - y)=0:=by
   rw [mul_sub,sub_eq_zero];exact hc
 clear hc
 suffices x - y=0 from sub_eq_zero.mp this
 induction n with
 | zero=>simpa using h0
 | succ k ih =>
   apply ih;apply B5 hQ hs;rwa [← mul_assoc,← pow_succ']
end PrimaryDecomposition
section EmmyNoether
lemma X2 {k:Type u} [Field k] (p:ℕ) [Fact p.Prime] [CharP k p]
   {d:ℕ} (e:ℕ) (u:_mP (Fin d) k) :
   u ^ (p ^ e)=∑ m∈u.support,MvPolynomial.monomial ((p ^ e)•m) ((u.coeff m) ^ (p ^ e)):=by
 classical
 have w:∀ (s:Finset (Fin d →₀ ℕ)) (f:(Fin d →₀ ℕ)→_mP (Fin d) k),(∑ m∈s,f m) ^ (p ^ e)=∑ m∈s,(f m) ^ (p ^ e):=by
   intro s f
   induction s using Finset.induction_on with
   | empty=>simp [zero_pow (pow_ne_zero e (Fact.out:p.Prime).ne_zero)]
   | insert a s has ih =>
     rw [sum_insert has,add_pow_char_pow,ih,sum_insert has]
 conv_lhs=>rw [u.as_sum]
 rw [w];apply sum_congr rfl;intro m _;rw [MvPolynomial.monomial_pow]
lemma U1 {R:Type u} [_cR R] [IsDomain R] (p:ℕ) [Fact p.Prime]
   [CharP R p] (e:ℕ):_fJ (fun x:R=>x ^ (p ^ e)):=by
 intro x y hxy;have z:x ^ p ^ e=y ^ p ^ e:=hxy
 have w:(x - y) ^ (p ^ e)=0:=by
   rw [sub_pow_char_pow,z,sub_self]
 exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero w)
lemma C4 {K:Type u} [Field K] {r:ℕ} {C:Type*} [Fintype C]
   (A:Matrix (Fin r) C K)
   (hrows:LinearIndependent K (fun i:Fin r=>fun c:C=>A i c)) :
   ∃ col:Fin r→C,(Matrix.of fun i l:Fin r=>A i (col l)).det≠0:=by
 classical
 let w:C→(Fin r→K):=fun c i=>A i c
 have f:Submodule.span K (Set.range w)=⊤:=by
   by_contra hne
   have hlt:Submodule.span K (Set.range w) < ⊤:=lt_top_iff_ne_top.mpr hne
   obtain ⟨φ,hφ_ne,hφ_ker⟩:=Submodule.exists_le_ker_of_lt_top (Submodule.span K (Set.range w)) hlt
   let μ:Fin r→K:=fun i=>φ (Pi.single i 1)
   have hμ_ne:μ≠0:=by
     intro h0;apply hφ_ne;apply LinearMap.ext;intro x
     have hx:x=∑ i:Fin r,x i•Pi.single i (1:K):=by
       ext j;simp [Pi.single_apply]
     rw [hx,map_sum,LinearMap.zero_apply];apply Finset.sum_eq_zero;intro i _;rw [map_smul,show φ (Pi.single i 1)=μ i from rfl,h0,Pi.zero_apply,smul_zero]
   have qb : ∑ i:Fin r,μ i•(fun c:C=>A i c)=0:=by
     ext c;simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply];have hc:w c∈LinearMap.ker φ:=hφ_ker (Submodule.subset_span ⟨c,rfl⟩);rw [LinearMap.mem_ker] at hc
     have y:w c=∑ i:Fin r,A i c•Pi.single i (1:K):=by
       ext j;simp [w,Pi.single_apply]
     rw [y,map_sum] at hc;simpa [μ,smul_eq_mul,mul_comm] using hc
   rw [Fintype.linearIndependent_iff] at hrows;apply hμ_ne;ext i;exact hrows μ qb i
 obtain ⟨s,o,z,p⟩:=exists_linearIndependent K (Set.range w)
 rw [f] at z
 have:Finite s:=p.finite
 let b:Module.Basis s K (Fin r→K):=Module.Basis.mk p (by rw [Subtype.range_coe_subtype,Set.ofPred_mem_eq];exact le_of_eq z.symm);let _:Fintype s:=Fintype.ofFinite s
 have m:Fintype.card s=r:=by
   have h1:=Module.finrank_eq_card_basis b;rw [Module.finrank_fin_fun] at h1;exact h1.symm
 let e:Fin r ≃ s:=(Fintype.equivFinOfCardEq m).symm;have t:∀ l:Fin r,∃ c:C,w c=(e l).1:=fun l=>o (e l).2
 choose col hcol using t
 refine ⟨col,?_⟩
 let M:Matrix (Fin r) (Fin r) K:=Matrix.of fun i l=>A i (col l)
 have h:M.transpose.row=fun l:Fin r=>b (e l):=by
   ext l i;rw [Module.Basis.mk_apply,← hcol l];rfl
 have v:LinearIndependent K M.transpose.row:=by
   rw [h];exact b.linearIndependent.comp e e.injective
 have qa:M.transpose.det≠0:=by
   intro h0
   have hnot:¬ LinearIndependent K M.transpose.row:=by
     rw [Matrix.linearIndependent_rows_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero];exact not_not.mpr h0
   exact hnot v
 rwa [Matrix.det_transpose] at qa
structure w9 (k:Type u) [Field k] (p:ℕ) [Fact p.Prime] [CharP k p]
   (d e:ℕ) where
 Idx:Type u
 coord:Idx→_mP (Fin d) k→_mP (Fin d) k
 supp:_mP (Fin d) k→Finset Idx
 coord_add:∀ γ f₁ f₂,coord γ (f₁+f₂)=coord γ f₁+coord γ f₂
 coord_zero:∀ γ,coord γ 0=0
 coord_frob_mul:∀ γ u f,coord γ (u ^ (p ^ e)*f)=u*coord γ f
 eq_zero_of_coord_eq_zero:∀ f,(∀ γ,coord γ f=0)→f=0
 coord_eq_zero_of_notMem_supp:∀ f γ,γ ∉ supp f→coord γ f=0
def X3 (k:Type u) [Field k] (p:ℕ) [Fact p.Prime] [CharP k p]
   (d e:ℕ):w9 k p d e:=by
 classical
 let q:ℕ:=p ^ e;have h:0 < q:=pow_pos (Fact.out:p.Prime).pos e
 have:CharP (_mP (Fin d) k) p:=charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin d) k) p
 let qe:k →+* k :=
   { toFun:=fun t=>t ^ q
     map_one':=one_pow q
     map_mul':=fun x y=>mul_pow x y q
     map_zero':=zero_pow h.ne'
     map_add':=fun x y=>add_pow_char_pow x y p e }
 let kq:Subfield k :=
   { carrier:=Set.range qe
     mul_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨x*y,map_mul qe x y⟩
     one_mem':=⟨1,map_one qe⟩
     add_mem':=by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact ⟨x+y,map_add qe x y⟩
     zero_mem':=⟨0,map_zero qe⟩
     neg_mem':=by rintro _ ⟨x,rfl⟩;exact ⟨-x,map_neg qe x⟩
     inv_mem':=by rintro _ ⟨x,rfl⟩;exact ⟨x⁻¹,inv_pow x q⟩ }
 let qn:k →+* kq :=
   { toFun:=fun t=>⟨t ^ q,t,rfl⟩
     map_one':=_sE (one_pow q)
     map_mul':=fun x y=>_sE (mul_pow x y q)
     map_zero':=_sE (zero_pow h.ne')
     map_add':=fun x y=>_sE (add_pow_char_pow x y p e) }
 let v:k ≃+* kq :=
   RingEquiv.ofBijective qn
     ⟨fun x y hxy=>U1 p e (_cG Subtype.val hxy),fun ⟨_,x,hx⟩=>⟨x,_sE hx⟩⟩
 let bk:=Module.Basis.ofVectorSpace kq k;let Λ:=Module.Basis.ofVectorSpaceIndex kq k;let qu:=Fin d→Fin q;let c:kq→k:=v.symm;have qi:∀ x y:kq,c (x*y)=c x*c y:=map_mul v.symm;have qh:∀ x y:kq,c (x+y)=c x+c y:=map_add v.symm;have j:c 0=0:=map_zero v.symm;let z:(Fin d →₀ ℕ)→(Fin d →₀ ℕ):=fun m=>Finsupp.equivFunOnFinite.symm fun t=>m t / q;let b:(Fin d →₀ ℕ)→qu:=fun m t=>⟨m t % q,Nat.mod_lt _ h⟩;let w:(Fin d →₀ ℕ)→qu→(Fin d →₀ ℕ):=fun m' β=>Finsupp.equivFunOnFinite.symm fun t=>q*m' t+(β t:ℕ)
 have qb:∀ m' β,z (w m' β)=m':=by
   intro m' β;ext t;change (q*m' t+(β t:ℕ)) / q=m' t;rw [Nat.mul_add_div h,Nat.div_eq_of_lt (β t).2,add_zero]
 have qf:∀ m' β,b (w m' β)=β:=by
   intro m' β;ext t;change (q*m' t+(β t:ℕ)) % q=(β t:ℕ);rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (β t).2]
 have qa:∀ m,w (z m) (b m)=m:=by
   intro m;ext t;change q*(m t / q)+m t % q=m t;exact Nat.div_add_mod (m t) q
 have qk:∀ n m' β,q•n+w m' β=w (n+m') β:=by
   intro n m' β;ext t;change q*n t+(q*m' t+(β t:ℕ))=q*(n t+m' t)+(β t:ℕ);ring
 have qc:∀ (u:_mP (Fin d) k) (m:Fin d →₀ ℕ),(u ^ q).coeff m=if ∀ t,m t % q=0 then (u.coeff (z m)) ^ q else 0:=by
   intro u m;rw [X2 p e u,MvPolynomial.coeff_sum];simp only [coeff_monomial]
   by_cases hdiv:∀ t,m t % q=0
   · rw [if_pos hdiv]
     have wb:q•z m=m:=by
       ext t;change q*(m t / q)=m t
       have:=Nat.div_add_mod (m t) q
       have:=hdiv t
       omega
     by_cases hmem:z m∈u.support
     · rw [Finset.sum_eq_single (z m)]
       · rw [if_pos (show (p ^ e)•z m=m from wb)]
       · intro n _ hne
         have ql:(p ^ e)•n≠m:=by
           intro heq;apply hne;ext t;have ht:=_cG (fun g:Fin d →₀ ℕ=>g t) heq;change q*n t=m t at ht;change n t=m t / q;rw [← ht,Nat.mul_div_cancel_left _ h]
         simp [ql]
       · intro hnot;exact absurd hmem hnot
     · have wd:u.coeff (z m)=0:=MvPolynomial.notMem_support_iff.mp hmem
       rw [wd,zero_pow h.ne'];apply Finset.sum_eq_zero;intro n hn
       have ql:(p ^ e)•n≠m:=by
         intro heq
         have:n=z m:=by
           ext t;have ht:=_cG (fun g:Fin d →₀ ℕ=>g t) heq;change q*n t=m t at ht;change n t=m t / q;rw [← ht,Nat.mul_div_cancel_left _ h]
         exact hmem (this ▸ hn)
       simp [ql]
   · rw [if_neg hdiv]
     apply Finset.sum_eq_zero;intro n _
     have ql:(p ^ e)•n≠m:=by
       intro heq;apply hdiv;intro t;have ht:=_cG (fun g:Fin d →₀ ℕ=>g t) heq;change q*n t=m t at ht;rw [← ht,Nat.mul_mod_right]
     simp [ql]
 let coord:(Λ × ULift.{u} qu)→_mP (Fin d) k→_mP (Fin d) k:=fun γ f =>
   ∑ m∈f.support.filter (fun m=>b m=γ.2.down),MvPolynomial.monomial (z m) (c (bk.repr (f.coeff m) γ.1))
 have o:∀ γ f m',(coord γ f).coeff m'=c (bk.repr (f.coeff (w m' γ.2.down)) γ.1):=by
   intro γ f m';simp only [coord,MvPolynomial.coeff_sum,coeff_monomial]
   by_cases hmem:w m' γ.2.down∈f.support
   · rw [Finset.sum_eq_single (w m' γ.2.down)]
     · simp [qb]
     · intro m hm hne
       have qs:b m=γ.2.down:=(Finset.mem_filter.mp hm).2
       have qg:z m≠m':=by
         intro heq;apply hne;rw [← qa m,heq,qs]
       simp [qg]
     · intro hnot;exact absurd (Finset.mem_filter.mpr ⟨hmem,qf m' γ.2.down⟩) hnot
   · have qy:f.coeff (w m' γ.2.down)=0:=MvPolynomial.notMem_support_iff.mp hmem
     rw [qy,map_zero,Finsupp.zero_apply,j];apply Finset.sum_eq_zero;intro m hm;have qs:b m=γ.2.down:=(Finset.mem_filter.mp hm).2
     have qg:z m≠m':=by
       intro heq
       have:m=w m' γ.2.down:=by rw [← qa m,heq,qs]
       exact hmem (this ▸ (Finset.mem_filter.mp hm).1)
     simp [qg]
 let supp:_mP (Fin d) k→Finset (Λ × ULift.{u} qu):=fun f =>
   f.support.biUnion fun m =>
     (bk.repr (f.coeff m)).support.image fun α=>(α,ULift.up (b m))
 refine
   { Idx:=Λ × ULift.{u} qu
     coord:=coord
     supp:=supp
     coord_add:=fun γ f₁ f₂=>by
       ext m';simp only [MvPolynomial.coeff_add,o,map_add,Finsupp.coe_add,Pi.add_apply,qh]
     coord_zero:=fun γ=>by
       ext m';simp [o,j]
     coord_frob_mul:=fun γ u f=>by
       ext m';rw [o,MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
       set β:=γ.2.down
       have h1:(∑ y∈Finset.HasAntidiagonal.antidiagonal (w m' β),(u ^ q).coeff y.1*f.coeff y.2) =
           ∑ x∈Finset.HasAntidiagonal.antidiagonal m',(u.coeff x.1 ^ q)*f.coeff (w x.2 β):=by
         rw [← Finset.sum_filter_of_ne (p:=fun y=>∀ t,y.1 t % q=0)]
         · symm
           apply Finset.sum_bij (fun x _=>(q•x.1,w x.2 β))
           · intro x hx
             rw [Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal]
             refine ⟨?_,?_⟩
             · rw [qk,Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
             · intro t;change (q*x.1 t) % q=0;exact Nat.mul_mod_right q (x.1 t)
           · intro x₁ _ x₂ _ heq
             have wa:=_cG Prod.fst heq;have we:=_cG Prod.snd heq
             ext1
             · ext t
               have ht:=_cG (fun g:Fin d →₀ ℕ=>g t) wa;change q*x₁.1 t=q*x₂.1 t at ht;exact Nat.eq_of_mul_eq_mul_left h ht
             · have:=_cG z we
               rwa [qb,qb] at this
           · intro y hy
             rw [Finset.mem_filter,Finset.HasAntidiagonal.mem_antidiagonal] at hy
             rcases hy with ⟨qp,qm⟩
             refine ⟨(z y.1,z y.2),?_,?_⟩
             · rw [Finset.HasAntidiagonal.mem_antidiagonal]
               ext t;have ht:=_cG (fun g:Fin d →₀ ℕ=>g t) qp;change y.1 t+y.2 t=q*m' t+(β t:ℕ) at ht
               have qx:q*(y.1 t / q)=y.1 t:=by
                 have:=Nat.div_add_mod (y.1 t) q;have:=qm t;omega
               have qz:q*(y.2 t / q)+y.2 t % q=y.2 t:=Nat.div_add_mod (y.2 t) q;have qv:y.2 t % q < q:=Nat.mod_lt _ h;have qr:(β t:ℕ) < q:=(β t).2;change y.1 t / q+y.2 t / q=m' t
               have qw:q*(y.1 t / q+y.2 t / q)+y.2 t % q=q*m' t+(β t:ℕ):=by
                 linarith
               have qd:=_cG (· / q) qw;rw [Nat.mul_add_div h,Nat.div_eq_of_lt qv,add_zero,Nat.mul_add_div h,Nat.div_eq_of_lt qr,add_zero] at qd;exact qd
             · ext1
               · ext t
                 change q*(y.1 t / q)=y.1 t
                 have:=Nat.div_add_mod (y.1 t) q;have:=qm t;omega
               · ext t
                 have ht:=_cG (fun g:Fin d →₀ ℕ=>g t) qp;change y.1 t+y.2 t=q*m' t+(β t:ℕ) at ht
                 have qx:q*(y.1 t / q)=y.1 t:=by
                   have:=Nat.div_add_mod (y.1 t) q;have:=qm t;omega
                 have qz:q*(y.2 t / q)+y.2 t % q=y.2 t:=Nat.div_add_mod (y.2 t) q;have qr:(β t:ℕ) < q:=(β t).2
                 have wc:y.2 t % q=(β t:ℕ):=by
                   have hm:=_cG (· % q) ht;rw [← qx,Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt qr] at hm;exact hm
                 change q*(y.2 t / q)+(β t:ℕ)=y.2 t;omega
           · intro x _
             rw [qc,if_pos (fun t=>by change (q*x.1 t) % q=0;exact Nat.mul_mod_right _ _)]
             have qd:z (q•x.1)=x.1:=by
               ext t;change (q*x.1 t) / q=x.1 t;exact Nat.mul_div_cancel_left _ h
             rw [qd]
         · intro y _ hne t
           by_contra hnt
           apply hne;rw [qc,if_neg (fun hall=>hnt (hall t)),zero_mul]
       change c ((bk.repr (∑ y∈Finset.HasAntidiagonal.antidiagonal (w m' β),(u ^ q).coeff y.1*f.coeff y.2)) γ.1)=_;rw [h1];have qt:∀ x:(Fin d →₀ ℕ) × (Fin d →₀ ℕ),u.coeff x.1 ^ q*f.coeff (w x.2 β)=(v (u.coeff x.1))•f.coeff (w x.2 β):=fun _=>rfl
       simp_rw [qt,map_sum,map_smul,Finsupp.coe_finsetSum,Finsupp.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
       have qj:∀ (s:Finset ((Fin d →₀ ℕ) × (Fin d →₀ ℕ)))
           (φ:((Fin d →₀ ℕ) × (Fin d →₀ ℕ))→kq),
           c (∑ x∈s,φ x)=∑ x∈s,c (φ x):=fun s φ=>map_sum v.symm φ s
       rw [qj];apply sum_congr rfl;intro x _
       rw [qi,show c (v (u.coeff x.1))=u.coeff x.1 from
         v.symm_apply_apply _,o]
     eq_zero_of_coord_eq_zero:=fun f hf=>by
       ext m
       have qo:∀ α:Λ,bk.repr (f.coeff m) α=0:=by
         intro α
         have h1:c (bk.repr (f.coeff m) α)=0:=by
           have h2:=_cG (fun g:_mP (Fin d) k=>g.coeff (z m))
             (hf (α,ULift.up (b m)))
           rw [o,qa] at h2;simpa using h2
         exact v.symm.injective (h1.trans j.symm)
       have qq:bk.repr (f.coeff m)=0:=Finsupp.ext qo;exact bk.repr.injective (by simpa using qq)
     coord_eq_zero_of_notMem_supp:=fun f γ hnot=>by
       ext m';rw [o,MvPolynomial.coeff_zero]
       by_cases hmem:w m' γ.2.down∈f.support
       · have hαnot:γ.1 ∉ (bk.repr (f.coeff (w m' γ.2.down))).support:=by
           intro hα;apply hnot
           refine Finset.mem_biUnion.mpr ⟨w m' γ.2.down,hmem,?_⟩
           refine Finset.mem_image.mpr ⟨γ.1,hα,?_⟩
           ext1
           · rfl
           · exact _cG ULift.up (qf m' γ.2.down)
         rw [Finsupp.notMem_support_iff.mp hαnot,j]
       · rw [MvPolynomial.notMem_support_iff.mp hmem,map_zero,Finsupp.zero_apply,j] }
lemma _ac {k:Type u} [Field k] {p:ℕ} [Fact p.Prime] [CharP k p] {d e:ℕ}
   (fc:w9 k p d e) {γ:Type*} (s:Finset γ) (φ:γ→_mP (Fin d) k)
   (idx:fc.Idx) :
   fc.coord idx (∑ x∈s,φ x)=∑ x∈s,fc.coord idx (φ x):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [fc.coord_zero]
 | insert a s has ih =>
   rw [sum_insert has,fc.coord_add,ih,sum_insert has]
lemma v1 {P:Type u} [_cR P] [IsDomain P] {m:ℕ}
   (μ:Fin m→_fR P) :
   ∃ (v:P) (u:Fin m→P),v≠0∧∀ i,algebraMap P (_fR P) (u i)=algebraMap P (_fR P) v*μ i:=by
 classical
 have f:∀ i:Fin m,∃ (o:P) (z:nonZeroDivisors P),algebraMap P (_fR P) z*μ i=algebraMap P (_fR P) o:=by
   intro i
   obtain ⟨o,z,w,h⟩:=IsFractionRing.div_surjective (A:=P) (μ i)
   refine ⟨o,⟨z,w⟩,?_⟩
   rw [← h]
   have y:algebraMap P (_fR P) z≠0:=fun h0 =>
     nonZeroDivisors.ne_zero w ((IsFractionRing.injective P (_fR P)) (by simpa using h0))
   exact mul_div_cancel₀ _ y
 choose o z h using f
 let v:P:=∏ i:Fin m,(z i:P);have c:v≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>nonZeroDivisors.ne_zero (z i).2
 have j:∀ i:Fin m,∃ u:P,algebraMap P (_fR P) u=algebraMap P (_fR P) v*μ i:=by
   intro i
   rcases Finset.dvd_prod_of_mem (fun i'=>(z i':P)) (_fU i) with ⟨t,ht⟩
   refine ⟨t*o i,?_⟩
   have p:v=(z i:P)*t:=ht;rw [p,map_mul,map_mul,mul_comm (algebraMap P (_fR P) (z i:P)),mul_assoc,h i]
 choose u hu using j
 exact ⟨v,u,c,hu⟩
lemma S4 {k:Type u} [Field k] (p:ℕ) [Fact p.Prime] [CharP k p]
   (d e:ℕ) (L:Type u) [Field L]
   [Algebra (_fR (_mP (Fin d) k)) L]
   [Algebra (_mP (Fin d) k) L]
   [IsScalarTower (_mP (Fin d) k) (_fR (_mP (Fin d) k)) L]
   (Ksep:IntermediateField (_fR (_mP (Fin d) k)) L)
   {r M:ℕ}
   (bz:Module.Basis (Fin r) (_fR (_mP (Fin d) k)) L)
   (bw:Module.Basis (Fin M) (_fR (_mP (Fin d) k)) Ksep)
   (hbz_pow:∀ i:Fin r,(bz i) ^ (p ^ e)∈Ksep)
   (hsum_powL:∀ (s:Finset (Fin r)) (φ:Fin r→L),(∑ i∈s,φ i) ^ (p ^ e)=∑ i∈s,(φ i) ^ (p ^ e))
   (g h:_mP (Fin d) k) (hg0:g≠0) (hh0:h≠0)
   (c:Fin r→Fin M→_mP (Fin d) k)
   (hc:∀ i j,algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (c i j) =
     algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (g*h)*bw.repr ⟨(bz i) ^ (p ^ e),hbz_pow i⟩ j)
   (fc:w9 k p d e)
   (F:Finset fc.Idx)
   (hF_zero:∀ i j idx,idx ∉ F→fc.coord idx (c i j)=0) :
   LinearIndependent (_fR (_mP (Fin d) k))
     (fun i:Fin r=>fun col:Fin M × F =>
       algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k))
         (fc.coord col.2.1 (c i col.1))):=by
 classical
 let P:=_mP (Fin d) k;let K:=_fR P;let aK:Fin r→Fin M→K:=fun i j=>bw.repr ⟨(bz i) ^ (p ^ e),hbz_pow i⟩ j;rw [Fintype.linearIndependent_iff];intro μ hμ
 obtain ⟨v,u,f,hu⟩:=v1 (P:=P) μ
 have hu':∀ i:Fin r,algebraMap P K (u i)=algebraMap P K v*μ i:=hu
 have w:∀ j:Fin M,∑ i:Fin r,u i ^ (p ^ e)*c i j=0:=by
   intro j;apply fc.eq_zero_of_coord_eq_zero;intro idx;rw [_ac]
   simp_rw [fc.coord_frob_mul]
   by_cases hmem:idx∈F
   · apply IsFractionRing.injective P K
     rw [map_zero,map_sum];have hcol:=congrFun hμ (j,⟨idx,hmem⟩);simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hcol
     calc ∑ i:Fin r,algebraMap P K (u i*fc.coord idx (c i j))
         = ∑ i:Fin r,algebraMap P K v*(μ i*algebraMap P K (fc.coord idx (c i j))):=by
           apply sum_congr rfl;intro i _;rw [map_mul,hu' i,mul_assoc]
       _ = algebraMap P K v*∑ i:Fin r,μ i*algebraMap P K (fc.coord idx (c i j)):=by
           rw [mul_sum]
       _ = 0:=by rw [hcol,mul_zero]
   · apply Finset.sum_eq_zero
     intro i _;rw [hF_zero i j idx hmem,mul_zero]
 have z:∀ j:Fin M,∑ i:Fin r,(μ i) ^ (p ^ e)*aK i j=0:=by
   intro j
   have t:algebraMap P K (v ^ (p ^ e)*(g*h))≠0:=by
     intro h0;have h1:v ^ (p ^ e)*(g*h)=0:=(IsFractionRing.injective P K) (by simpa using h0)
     rcases mul_eq_zero.mp h1 with hvq | hgh
     · exact f (eq_zero_of_pow_eq_zero hvq)
     · rcases mul_eq_zero.mp hgh with hg' | hh'
       · exact hg0 hg'
       · exact hh0 hh'
   apply mul_left_cancel₀ t;rw [mul_zero,mul_sum]
   have o : ∑ i:Fin r,algebraMap P K (u i ^ (p ^ e)*c i j)=0:=by
     rw [← map_sum,w j,map_zero]
   rw [← o];apply sum_congr rfl;intro i _;rw [map_mul (algebraMap P K) (u i ^ (p ^ e)),map_pow,hu' i,hc i j];simp only [map_mul,map_pow];ring
 have m:(∑ i:Fin r,μ i•bz i) ^ (p ^ e)=0:=by
   rw [hsum_powL]
   have y:∀ i:Fin r,(bz i) ^ (p ^ e)=∑ j:Fin M,aK i j•(bw j:L):=by
     intro i;have h1:=_cG Subtype.val (bw.sum_repr ⟨(bz i) ^ (p ^ e),hbz_pow i⟩);exact h1.symm.trans (by rw [coe_finsetSum];rfl)
   simp_rw [smul_pow,y,Finset.smul_sum,smul_smul]
   rw [Finset.sum_comm];apply Finset.sum_eq_zero;intro j _;rw [← Finset.sum_smul,z j,zero_smul]
 exact Fintype.linearIndependent_iff.mp bz.linearIndependent μ (eq_zero_of_pow_eq_zero m)
lemma U3 {k:Type u} [Field k] (p:ℕ) [Fact p.Prime] [CharP k p]
   (d e:ℕ) (L:Type u) [Field L]
   [Algebra (_fR (_mP (Fin d) k)) L]
   [Algebra (_mP (Fin d) k) L]
   [IsScalarTower (_mP (Fin d) k) (_fR (_mP (Fin d) k)) L]
   (Ksep:IntermediateField (_fR (_mP (Fin d) k)) L)
   [IsScalarTower (_mP (Fin d) k) (_fR (_mP (Fin d) k)) Ksep]
   {r M:ℕ}
   (bz:Module.Basis (Fin r) (_fR (_mP (Fin d) k)) L)
   (bw:Module.Basis (Fin M) (_fR (_mP (Fin d) k)) Ksep)
   (hbz_pow:∀ i:Fin r,(bz i) ^ (p ^ e)∈Ksep)
   (hall_pow:∀ x:L,x ^ (p ^ e)∈Ksep)
   (hsum_powL:∀ (s:Finset (Fin r)) (φ:Fin r→L),(∑ i∈s,φ i) ^ (p ^ e)=∑ i∈s,(φ i) ^ (p ^ e))
   (g h:_mP (Fin d) k)
   (hg_prop:∀ u:integralClosure (_mP (Fin d) k) Ksep,∀ j:Fin M,
     ∃ p_j:_mP (Fin d) k,algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) p_j =
       algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) g*bw.repr (u:Ksep) j)
   (c:Fin r→Fin M→_mP (Fin d) k)
   (hc:∀ i j,algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (c i j) =
     algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (g*h)*bw.repr ⟨(bz i) ^ (p ^ e),hbz_pow i⟩ j)
   (fc:w9 k p d e)
   (F:Finset fc.Idx)
   (col:Fin r→Fin M × F)
   (δ:_mP (Fin d) k)
   (hδ_eq:(Matrix.of fun i l:Fin r=>fc.coord (col l).2.1 (c i (col l).1)).det=δ)
   (x:integralClosure (_mP (Fin d) k) L) :
   ∃ coeffP:Fin r→_mP (Fin d) k,∀ i:Fin r,algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (coeffP i) =
     algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) δ*bz.repr (x:L) i:=by
 classical
 let P:=_mP (Fin d) k;let K:=_fR P;let aK:Fin r→Fin M→K:=fun i j=>bw.repr ⟨(bz i) ^ (p ^ e),hbz_pow i⟩ j;let BP:Matrix (Fin r) (Fin r) P:=Matrix.of fun i l=>fc.coord (col l).2.1 (c i (col l).1);let μ:Fin r→K:=fun i=>bz.repr (x:L) i
 obtain ⟨v,u,qf,hu⟩:=v1 (P:=P) μ
 have hu':∀ i:Fin r,algebraMap P K (u i)=algebraMap P K v*μ i:=hu
 have o:IsIntegral P (⟨(x:L) ^ (p ^ e),hall_pow (x:L)⟩:Ksep):=by
   rcases IsIntegral.pow x.2 (p ^ e) with ⟨b,qe,qa⟩
   refine ⟨b,qe,?_⟩
   apply _sE
   have h1:(Ksep.val.toRingHom) (Polynomial.eval₂ (algebraMap P Ksep)
       ⟨(x:L) ^ (p ^ e),hall_pow (x:L)⟩ b) =
       Polynomial.eval₂ (algebraMap P L) ((x:L) ^ (p ^ e)) b:=by
     rw [Polynomial.hom_eval₂];rfl
   exact h1.trans qa
 let m:integralClosure P Ksep:=⟨⟨(x:L) ^ (p ^ e),hall_pow (x:L)⟩,o⟩
 choose p_j hp_j using hg_prop m
 have z:∀ j:Fin M,∑ i:Fin r,u i ^ (p ^ e)*c i j=v ^ (p ^ e)*(h*p_j j):=by
   intro j;apply IsFractionRing.injective P K
   have f:(⟨(x:L) ^ (p ^ e),hall_pow (x:L)⟩:Ksep)=∑ i:Fin r,(μ i) ^ (p ^ e)•⟨(bz i) ^ (p ^ e),hbz_pow i⟩:=by
     apply _sE;dsimp only;have qb:(x:L)=∑ i:Fin r,μ i•bz i:=(bz.sum_repr (x:L)).symm;rw [qb,hsum_powL,coe_finsetSum];apply sum_congr rfl;intro i _;rw [smul_pow];rfl
   have t:bw.repr (m:Ksep) j=∑ i:Fin r,(μ i) ^ (p ^ e)*aK i j:=by
     change bw.repr ⟨(x:L) ^ (p ^ e),hall_pow (x:L)⟩ j=_;rw [f,map_sum,Finsupp.coe_finsetSum,Finset.sum_apply];apply sum_congr rfl;intro i _;rw [map_smul,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
   rw [map_sum,map_mul,map_mul,map_pow,hp_j j,t]
   calc ∑ i:Fin r,algebraMap P K (u i ^ (p ^ e)*c i j)
       = ∑ i:Fin r,(algebraMap P K v*μ i) ^ (p ^ e)*(algebraMap P K (g*h)*aK i j):=by
         apply sum_congr rfl;intro i _;rw [map_mul,map_pow,hu' i,hc i j]
     _ = algebraMap P K v ^ (p ^ e)*(algebraMap P K h*(algebraMap P K g*∑ i:Fin r,μ i ^ (p ^ e)*aK i j)):=by
         rw [mul_sum,mul_sum,mul_sum];apply sum_congr rfl;intro i _;rw [mul_pow,map_mul];ring
 let w:Fin r→P:=fun l=>fc.coord (col l).2.1 (h*p_j (col l).1)
 have y:BP.transpose.mulVec u=v•w:=by
   funext l
   simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Pi.smul_apply,smul_eq_mul];have h1:=_cG (fc.coord (col l).2.1) (z (col l).1);rw [_ac] at h1
   simp_rw [fc.coord_frob_mul] at h1
   simpa [BP,w,mul_comm] using h1
 have qc:δ•u=v•(BP.transpose.adjugate.mulVec w):=by
   have h1:=_cG (BP.transpose.adjugate.mulVec) y;rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.det_transpose,hδ_eq,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_smul] at h1;exact h1
 refine ⟨BP.transpose.adjugate.mulVec w,?_⟩
 intro i
 have qd:algebraMap P K v≠0:=fun h0 =>
   qf ((IsFractionRing.injective P K) (h0.trans (map_zero _).symm))
 apply mul_left_cancel₀ qd;have hi:δ*u i=v*(BP.transpose.adjugate.mulVec w) i:=congrFun qc i
 calc algebraMap P K v*algebraMap P K ((BP.transpose.adjugate.mulVec w) i)
     = algebraMap P K (v*(BP.transpose.adjugate.mulVec w) i):=(map_mul _ _ _).symm
   _ = algebraMap P K (δ*u i):=by rw [← hi]
   _ = algebraMap P K δ*(algebraMap P K v*μ i):=by rw [map_mul,hu' i]
   _ = algebraMap P K v*(algebraMap P K δ*μ i):=by ring
lemma x3 {k:Type u} [Field k] (p:ℕ) [Fact p.Prime]
   [CharP k p] (d:ℕ) (L:Type u) [Field L]
   [Algebra (_fR (_mP (Fin d) k)) L]
   [Algebra (_mP (Fin d) k) L]
   [IsScalarTower (_mP (Fin d) k) (_fR (_mP (Fin d) k)) L]
   [FiniteDimensional (_fR (_mP (Fin d) k)) L] :
   Module.Finite (_mP (Fin d) k) (integralClosure (_mP (Fin d) k) L):=by
 classical
 set P:=_mP (Fin d) k
 set K:=_fR P
 have:IsIntegrallyClosed P:=UniqueFactorizationMonoid.instIsIntegrallyClosed
 have:IsNoetherianRing P:=MvPolynomial.isNoetherianRing
 have:CharP P p:=charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin d) k) p
 have:CharP K p:=charP_of_injective_algebraMap (IsFractionRing.injective P K) p
 have:CharP L p:=charP_of_injective_algebraMap (algebraMap K L).injective p
 have:ExpChar k p:=ExpChar.prime (Fact.out:p.Prime)
 have:ExpChar K p:=ExpChar.prime (Fact.out:p.Prime)
 let Ksep:=separableClosure K L
 have:CharP Ksep p:=charP_of_injective_algebraMap (algebraMap K Ksep).injective p
 have:ExpChar Ksep p:=ExpChar.prime (Fact.out:p.Prime)
 have:FiniteDimensional K Ksep:=Module.Finite.of_injective Ksep.toSubmodule.subtype Subtype.val_injective
 have:Algebra.IsSeparable K Ksep:=separableClosure.isSeparable K L
 have:Algebra.IsAlgebraic K L:=Algebra.IsAlgebraic.of_finite K L
 have:IsPurelyInseparable Ksep L:=separableClosure.isPurelyInseparable K L
 have:IsScalarTower P K Ksep :=
   IsScalarTower.of_algebraMap_eq fun x=>by
     apply _sE;change algebraMap P L x=algebraMap K L (algebraMap P K x);exact algebraMap_apply P K L x
 have b:Module.Finite P (integralClosure P Ksep):=IsIntegralClosure.finite P K Ksep (integralClosure P Ksep)
 obtain ⟨r,⟨bz⟩⟩:∃ r:ℕ,_nE (Module.Basis (Fin r) K L):=⟨Module.finrank K L,⟨Module.finBasis K L⟩⟩
 obtain ⟨M,⟨bw⟩⟩:∃ M:ℕ,_nE (Module.Basis (Fin M) K Ksep):=⟨Module.finrank K Ksep,⟨Module.finBasis K Ksep⟩⟩
 have o:∀ i:Fin r,∃ ei:ℕ,(bz i) ^ (p ^ ei)∈Ksep:=by
   intro i
   obtain ⟨ei,qi⟩:=IsPurelyInseparable.pow_mem Ksep p (bz i)
   rcases qi with ⟨y,hy⟩
   exact ⟨ei,hy ▸ y.2⟩
 choose ei qi using o
 let e:ℕ:=Finset.univ.sup ei;let q:ℕ:=p ^ e;have m:0 < q:=pow_pos (Fact.out:p.Prime).pos e
 have hsum_powL:∀ (s:Finset (Fin r)) (φ:Fin r→L),(∑ i∈s,φ i) ^ q=∑ i∈s,(φ i) ^ q:=by
   intro s φ
   induction s using Finset.induction_on with
   | empty=>simp [zero_pow m.ne']
   | insert a s has ih =>
     rw [sum_insert has,add_pow_char_pow _ _ p e,ih,sum_insert has]
 have hbz_pow:∀ i:Fin r,(bz i) ^ q∈Ksep:=by
   intro i;have hle:ei i ≤ e:=Finset.le_sup (_fU i)
   have f:q=p ^ (ei i)*p ^ (e - ei i):=by
     simp only [q];rw [← pow_add,Nat.add_sub_of_le hle]
   rw [f,pow_mul];exact pow_mem (qi i) _
 have hall_pow:∀ x:L,x ^ q∈Ksep:=by
   intro x;rw [← bz.sum_repr x,hsum_powL]
   refine sum_mem fun i _=>?_
   rw [smul_pow,Algebra.smul_def];exact mul_mem (Ksep.algebraMap_mem _) (hbz_pow i)
 have qg:∃ g:P,g≠0∧∀ u:integralClosure P Ksep,∀ j:Fin M,∃ p_j:P,algebraMap P K p_j=algebraMap P K g*bw.repr (u:Ksep) j:=by
   obtain ⟨Sgen,hSgen⟩:=Module.Finite.fg_top (R:=P) (M:=integralClosure P Ksep)
   have qk:∀ s:integralClosure P Ksep,∃ (vs:P) (us:Fin M→P),vs≠0∧∀ j,algebraMap P K (us j)=algebraMap P K vs*bw.repr (s:Ksep) j:=fun s=>v1 (fun j=>bw.repr (s:Ksep) j)
   choose vs us hvs0 hus using qk
   let g:P:=∏ s∈Sgen,vs s;have hg0:g≠0:=Finset.prod_ne_zero_iff.mpr fun s _=>hvs0 s
   refine ⟨g,hg0,?_⟩
   intro u
   have v:u∈Submodule.span P (Sgen:Set (integralClosure P Ksep)):=by
     rw [hSgen];trivial
   refine Submodule.span_induction ?_ ?_ ?_ ?_ v
   · intro s hs j
     rcases Finset.dvd_prod_of_mem vs hs with ⟨t,ht⟩
     refine ⟨t*us s j,?_⟩
     have qe:g=vs s*t:=ht;rw [qe,map_mul,map_mul,mul_comm (algebraMap P K (vs s)),mul_assoc,hus s j]
   · intro j;exact ⟨0,by simp⟩
   · intro u₁ u₂ _ _ ih₁ ih₂ j
     rcases ih₁ j with ⟨p₁,hp₁⟩;rcases ih₂ j with ⟨p₂,hp₂⟩
     refine ⟨p₁+p₂,?_⟩
     simp only [Subalgebra.coe_add,map_add,Finsupp.coe_add,Pi.add_apply,mul_add,hp₁,hp₂]
   · intro c u₁ _ ih j
     rcases ih j with ⟨p₁,hp₁⟩
     refine ⟨c*p₁,?_⟩
     have qf:((c•u₁:integralClosure P Ksep):Ksep)=(algebraMap P K c)•(u₁:Ksep):=by
       change c•(u₁:Ksep)=_;rw [algebraMap_smul]
     rw [qf,map_smul,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,map_mul,hp₁];ring
 rcases qg with ⟨g,hg0,hg_prop⟩
 let aK:Fin r→Fin M→K:=fun i j=>bw.repr ⟨(bz i) ^ q,hbz_pow i⟩ j
 have qd:∃ (h:P) (c:Fin r→Fin M→P),h≠0∧∀ i j,algebraMap P K (c i j)=algebraMap P K (g*h)*aK i j:=by
   have qk:∀ i:Fin r,∃ (vi:P) (ui:Fin M→P),vi≠0∧∀ j,algebraMap P K (ui j)=algebraMap P K vi*aK i j:=fun i=>v1 (aK i)
   choose vi ui hvi0 hui using qk
   let h:P:=∏ i:Fin r,vi i;have hh0:h≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hvi0 i
   have qj:∀ i j,∃ cij:P,algebraMap P K cij=algebraMap P K (g*h)*aK i j:=by
     intro i j
     rcases Finset.dvd_prod_of_mem vi (_fU i) with ⟨t,ht⟩
     refine ⟨g*t*ui i j,?_⟩
     have qa:h=vi i*t:=ht;rw [qa,map_mul,map_mul,map_mul,map_mul,hui i j];ring
   choose c hc using qj
   exact ⟨h,c,hh0,hc⟩
 rcases qd with ⟨h,c,hh0,hc⟩
 obtain ⟨fc⟩:_nE (w9 k p d e):=⟨X3 k p d e⟩
 let F:Finset fc.Idx:=Finset.univ.biUnion fun i:Fin r=>Finset.univ.biUnion fun j:Fin M=>fc.supp (c i j)
 have hF_zero:∀ i j idx,idx ∉ F→fc.coord idx (c i j)=0:=by
   intro i j idx hnot;apply fc.coord_eq_zero_of_notMem_supp;intro hmem;apply hnot;exact Finset.mem_biUnion.mpr ⟨i,_fU _,Finset.mem_biUnion.mpr ⟨j,_fU _,hmem⟩⟩
 let AK:Matrix (Fin r) (Fin M × F) K:=Matrix.of fun i col=>algebraMap P K (fc.coord col.2.1 (c i col.1));have w:LinearIndependent K (fun i:Fin r=>fun col:Fin M × F=>AK i col):=S4 p d e L Ksep bz bw hbz_pow hsum_powL g h hg0 hh0 c hc fc F hF_zero
 obtain ⟨col,qb⟩:=C4 AK w
 let BP:Matrix (Fin r) (Fin r) P:=Matrix.of fun i l=>fc.coord (col l).2.1 (c i (col l).1)
 obtain ⟨δ,hδ_eq,hδ0⟩:∃ δ:P,BP.det=δ∧δ≠0:=by
   refine ⟨BP.det,rfl,?_⟩
   intro h0;apply qb
   have qh:(Matrix.of fun i l:Fin r=>AK i (col l))=BP.map (algebraMap P K):=by
     ext i l;rfl
   rw [qh,show (BP.map (algebraMap P K)).det=algebraMap P K BP.det from
     (RingHom.map_det (algebraMap P K) BP).symm,h0,map_zero]
 have hδ_mem:∀ x:integralClosure P L,δ•(x:L)∈Submodule.span P (Set.range bz):=by
   intro x
   obtain ⟨coeffP,hδμ⟩:=U3 p d e L Ksep bz bw hbz_pow hall_pow hsum_powL
     g h hg_prop c hc fc F col δ hδ_eq x
   have hδx:δ•(x:L)=∑ i:Fin r,coeffP i•bz i:=by
     have qc:(x:L)=∑ i:Fin r,bz.repr (x:L) i•bz i:=(bz.sum_repr (x:L)).symm;rw [Algebra.smul_def,qc,mul_sum];apply sum_congr rfl;intro i _;rw [Algebra.smul_def,Algebra.smul_def,algebraMap_apply P K L δ,← mul_assoc,← map_mul,← hδμ i,← algebraMap_apply P K L (coeffP i)]
   rw [hδx]
   exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ (coeffP i)
     (Submodule.subset_span ⟨i,rfl⟩)
 let z:Submodule P L:=Submodule.span P (Set.range bz);have ql:Module.Finite P z:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range bz))
 let fδ:integralClosure P L →ₗ[P] z :=
   { toFun:=fun x=>⟨δ•(x:L),hδ_mem x⟩
     map_add':=fun x y=>_sE (smul_add δ (x:L) (y:L))
     map_smul':=fun c x=>_sE (by
       change δ•(c•(x:L))=c•(δ•(x:L))
       rw [smul_comm]) }
 have hfδ_inj:_fJ fδ:=by
   intro x y hxy;have h1:δ•(x:L)=δ•(y:L):=_cG Subtype.val hxy
   have hδL0:algebraMap P L δ≠0:=by
     intro h0
     have h2:algebraMap K L (algebraMap P K δ)=0:=by
       rwa [← algebraMap_apply P K L]
     have h3:algebraMap P K δ=0:=(algebraMap K L).injective (h2.trans (map_zero _).symm);exact hδ0 ((IsFractionRing.injective P K) (h3.trans (map_zero _).symm))
   rw [Algebra.smul_def,Algebra.smul_def] at h1;exact _sE (mul_left_cancel₀ hδL0 h1)
 exact Module.Finite.of_injective fδ hfδ_inj
lemma F4 {k:Type u} [Field k] (d:ℕ)
   (L:Type u) [Field L]
   [Algebra (_fR (_mP (Fin d) k)) L]
   [Algebra (_mP (Fin d) k) L]
   [IsScalarTower (_mP (Fin d) k) (_fR (_mP (Fin d) k)) L]
   [FiniteDimensional (_fR (_mP (Fin d) k)) L] :
   Module.Finite (_mP (Fin d) k) (integralClosure (_mP (Fin d) k) L):=by
 set P:=_mP (Fin d) k
 set K:=_fR P
 have:IsIntegrallyClosed P:=UniqueFactorizationMonoid.instIsIntegrallyClosed
 have:IsNoetherianRing P:=MvPolynomial.isNoetherianRing
 rcases CharP.exists' k with hchar0 | ⟨p,hp,w⟩
 · have:CharZero k:=hchar0
   have:CharZero P:=charZero_of_injective_algebraMap (MvPolynomial.C_injective (Fin d) k)
   have:CharZero K:=charZero_of_injective_algebraMap (IsFractionRing.injective P K)
   have:Algebra.IsSeparable K L:=inferInstance
   exact IsIntegralClosure.finite P K L (integralClosure P L)
 · have:Fact p.Prime:=hp
   have:CharP k p:=w
   exact x3 p d L
lemma w2
   (k:Type u) [Field k]
   (B₀:Type u) [_cR B₀] [IsDomain B₀] [Algebra k B₀] [Algebra.FiniteType k B₀] :
   Module.Finite B₀ (integralClosure B₀ (_fR B₀)):=by
 classical
 obtain ⟨d,φ,hφ_inj,hφ_fin⟩:=exists_finite_inj_algHom_of_fg k B₀
 let j:_fR (_mP (Fin d) k) →+* _fR B₀ :=
   IsLocalization.map (_fR B₀) φ.toRingHom
     (M:=nonZeroDivisors (_mP (Fin d) k)) (T:=nonZeroDivisors B₀) (by
       intro x hx;change φ x∈nonZeroDivisors B₀;rw [mem_nonZeroDivisors_iff_ne_zero] at hx ⊢;intro h0;exact hx (hφ_inj (h0.trans (map_zero φ).symm)))
 let qj:Algebra (_mP (Fin d) k) B₀:=φ.toRingHom.toAlgebra;let qg:Algebra (_fR (_mP (Fin d) k)) (_fR B₀):=j.toAlgebra;have qh:Module.Finite (_mP (Fin d) k) B₀:=RingHom.finite_algebraMap.mp hφ_fin
 have:Algebra.IsIntegral (_mP (Fin d) k) B₀:=Algebra.IsIntegral.of_finite (_mP (Fin d) k) B₀
 have:IsScalarTower (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (_fR B₀) :=
   IsScalarTower.of_algebraMap_eq fun p=>by
     change algebraMap B₀ (_fR B₀) (φ p)=j (algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) p);exact (IsLocalization.map_eq _ p).symm
 have:FiniteDimensional (_fR (_mP (Fin d) k)) (_fR B₀):=by
   obtain ⟨Sgen,hSgen⟩:=Module.Finite.fg_top (R:=_mP (Fin d) k) (M:=B₀)
   have t:∀ x:B₀,algebraMap B₀ (_fR B₀) x ∈
       Submodule.span (_fR (_mP (Fin d) k))
         ((algebraMap B₀ (_fR B₀)) '' (Sgen:Set B₀)):=by
     intro x
     have hx:x∈Submodule.span (_mP (Fin d) k) (Sgen:Set B₀):=by rw [hSgen];trivial
     refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
     · intro s hs;exact Submodule.subset_span ⟨s,hs,rfl⟩
     · simp
     · intro u v _ _ hu hv;rw [map_add];exact Submodule.add_mem _ hu hv
     · intro a u _ hu
       have h1:algebraMap B₀ (_fR B₀) (a•u)=(algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) a) •
           algebraMap B₀ (_fR B₀) u:=by
         rw [Algebra.smul_def,map_mul,← algebraMap_apply (_mP (Fin d) k) B₀ (_fR B₀),
           algebraMap_apply (_mP (Fin d) k)
             (_fR (_mP (Fin d) k)) (_fR B₀),
           Algebra.smul_def]
       rw [h1];exact Submodule.smul_mem _ _ hu
   have qf:Submodule.span (_fR (_mP (Fin d) k))
       ((algebraMap B₀ (_fR B₀)) '' (Sgen:Set B₀))=⊤:=by
     rw [eq_top_iff];intro z _
     obtain ⟨b,c,h,rfl⟩:=IsFractionRing.div_surjective (A:=B₀) z
     have hc0:c≠0:=nonZeroDivisors.ne_zero h
     have qe:∃ (k0:_fR (_mP (Fin d) k)) (d0:B₀),(algebraMap B₀ (_fR B₀) c)⁻¹=k0•algebraMap B₀ (_fR B₀) d0:=by
       have qc:IsIntegral (_mP (Fin d) k) c:=Algebra.IsIntegral.isIntegral c
       have qp:∃ n,∃ f:Polynomial (_mP (Fin d) k),f≠0∧f.natDegree=n∧Polynomial.aeval c f=0:=by
         rcases qc with ⟨f,qm,hf⟩;exact ⟨f.natDegree,f,qm.ne_zero,rfl,hf⟩
       obtain ⟨f,qr,qd,qk⟩:=Nat.find_spec qp
       have y:f.coeff 0≠0:=by
         intro h0
         rcases Polynomial.X_dvd_iff.mpr h0 with ⟨g,hg⟩
         have hg0:g≠0:=fun hgz=>qr (by rw [hgz,mul_zero] at hg;exact hg)
         have qs:Polynomial.aeval c g=0:=by
           rw [hg,map_mul,Polynomial.aeval_X] at qk;exact (mul_eq_zero.mp qk).resolve_left hc0
         exact Nat.find_min qp (by rw [← qd,hg,Polynomial.natDegree_X_mul hg0];omega)
           ⟨g,hg0,rfl,qs⟩
       obtain ⟨g,hg⟩:=Polynomial.X_dvd_iff.mpr (show (f - Polynomial.C (f.coeff 0)).coeff 0=0 by simp)
       have qq:f=Polynomial.C (f.coeff 0)+Polynomial.X*g:=eq_add_of_sub_eq' hg
       have m:algebraMap (_mP (Fin d) k) B₀ (f.coeff 0)+c*Polynomial.aeval c g=0:=by
         have:=_cG (Polynomial.aeval c) qq
         rw [qk,map_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X] at this;exact this.symm
       have qb:algebraMap B₀ (_fR B₀) c≠0:=fun h0 =>
         hc0 ((IsFractionRing.injective B₀ (_fR B₀)) (by simpa using h0))
       have qn:algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (f.coeff 0)≠0 :=
         fun h0=>y ((IsFractionRing.injective (_mP (Fin d) k)
           (_fR (_mP (Fin d) k))) (by simpa using h0))
       have ql:algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0)≠0:=by
         intro h0
         have:algebraMap (_fR (_mP (Fin d) k)) (_fR B₀)
             (algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (f.coeff 0))=0:=by
           rwa [← algebraMap_apply (_mP (Fin d) k)
             (_fR (_mP (Fin d) k)) (_fR B₀)]
         exact qn ((algebraMap (_fR (_mP (Fin d) k)) (_fR B₀)).injective
           (by simpa using this))
       refine ⟨-(algebraMap (_mP (Fin d) k) (_fR (_mP (Fin d) k)) (f.coeff 0))⁻¹,Polynomial.aeval c g,?_⟩
       have qa:algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0)+algebraMap B₀ (_fR B₀) c*algebraMap B₀ (_fR B₀) (Polynomial.aeval c g)=0:=by
         have:=_cG (algebraMap B₀ (_fR B₀)) m
         rw [map_add,map_mul,map_zero,← algebraMap_apply (_mP (Fin d) k) B₀ (_fR B₀)] at this;exact this
       apply mul_left_cancel₀ qb
       rw [mul_inv_cancel₀ qb,Algebra.smul_def,map_neg,map_inv₀,
         ← algebraMap_apply (_mP (Fin d) k)
           (_fR (_mP (Fin d) k)) (_fR B₀)]
       have h2:algebraMap B₀ (_fR B₀) c*algebraMap B₀ (_fR B₀) (Polynomial.aeval c g)=-algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0):=eq_neg_of_add_eq_zero_right qa
       calc (1:_fR B₀)
           = -(algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0))⁻¹*(-algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0)):=by
             rw [neg_mul_neg,inv_mul_cancel₀ ql]
         _ = -(algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0))⁻¹*(algebraMap B₀ (_fR B₀) c*algebraMap B₀ (_fR B₀) (Polynomial.aeval c g)):=by
             rw [h2]
         _ = algebraMap B₀ (_fR B₀) c *
             (-(algebraMap (_mP (Fin d) k) (_fR B₀) (f.coeff 0))⁻¹*algebraMap B₀ (_fR B₀) (Polynomial.aeval c g)):=by
             ring
     rcases qe with ⟨k0,d0,hd0⟩
     rw [div_eq_mul_inv,hd0,mul_smul_comm,← map_mul];exact Submodule.smul_mem _ k0 (t (b*d0))
   exact Module.finite_def.mpr ⟨Sgen.image (algebraMap B₀ (_fR B₀)),by simpa using qf⟩
 have qo:Module.Finite (_mP (Fin d) k)
     (integralClosure (_mP (Fin d) k) (_fR B₀)) :=
   F4 d (_fR B₀)
 let o:integralClosure (_mP (Fin d) k) (_fR B₀) →ₗ[_mP (Fin d) k]
     integralClosure B₀ (_fR B₀) :=
   { toFun:=fun x=>⟨x.1,IsIntegral.tower_top (R:=_mP (Fin d) k) (A:=B₀) x.2⟩
     map_add':=fun _ _=>rfl
     map_smul':=fun c x=>_sE rfl }
 have w:Function.Surjective o:=fun ⟨x,hx⟩ =>
   ⟨⟨x,isIntegral_trans (A:=B₀) x hx⟩,rfl⟩
 have qi:Module.Finite (_mP (Fin d) k) (integralClosure B₀ (_fR B₀)):=Module.Finite.of_surjective o w
 exact Module.Finite.of_restrictScalars_finite (_mP (Fin d) k) B₀
   (integralClosure B₀ (_fR B₀))
lemma B7
   (k:Type u) [Field k]
   {B:Type u} [_cR B] [Algebra k B] [Algebra.FiniteType k B]
   {R:Type u} [_cR R] [IsDomain R] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
   (hint:∀ r:R,IsIntegral B r)
   (h:B) (hh:algebraMap B R h≠0)
   (hsurj:∀ r:R,∃ (b:B) (n:ℕ),algebraMap B R h ^ n*r=algebraMap B R b) :
   Module.Finite B R:=by
 classical
 let B₀:=(algebraMap B R).range
 let _:Algebra k B₀ :=
   { smul:=fun c x=>⟨c•x.1,by
       rcases x.2 with ⟨b,hb⟩
       exact ⟨c•b,by rw [Algebra.smul_def,map_mul,hb,← algebraMap_apply k B R,← Algebra.smul_def]⟩⟩
     algebraMap :=
       { toFun:=fun c=>⟨algebraMap k R c,algebraMap k B c,by
           rw [← algebraMap_apply k B R]⟩
         map_one':=_sE (map_one _)
         map_mul':=fun x y=>_sE (map_mul _ _ _)
         map_zero':=_sE (map_zero _)
         map_add':=fun x y=>_sE (map_add _ _ _) }
     commutes':=fun c x=>_sE (mul_comm _ _)
     smul_def':=fun c x=>_sE (Algebra.smul_def c x.1) }
 have:Algebra.FiniteType k B₀:=by
   let ψ:B →ₐ[k] B₀ :=
     { toFun:=fun b=>⟨algebraMap B R b,b,rfl⟩
       map_one':=_sE (map_one _)
       map_mul':=fun x y=>_sE (map_mul _ _ _)
       map_zero':=_sE (map_zero _)
       map_add':=fun x y=>_sE (map_add _ _ _)
       commutes':=fun c=>_sE (algebraMap_apply k B R c).symm }
   have hψ:Function.Surjective ψ:=fun ⟨_,b,hb⟩=>⟨b,_sE hb⟩;exact Algebra.FiniteType.of_surjective ψ hψ
 have:IsNoetherianRing B₀:=Algebra.FiniteType.isNoetherianRing k B₀
 let h₀:B₀:=⟨algebraMap B R h,h,rfl⟩;have hh₀:h₀≠0:=fun h0=>hh (_cG Subtype.val h0)
 have z:∀ r:R,∃ q:_fR B₀,
     ∃ (b₀:B₀) (n:ℕ),(h₀:R) ^ n*r=(b₀:R)∧q=algebraMap B₀ (_fR B₀) b₀ / (algebraMap B₀ (_fR B₀) h₀) ^ n:=by
   intro r
   obtain ⟨b,n,qd⟩:=hsurj r
   let b₀:B₀:=⟨algebraMap B R b,b,rfl⟩;exact ⟨algebraMap B₀ (_fR B₀) b₀ / (algebraMap B₀ (_fR B₀) h₀) ^ n,b₀,n,qd,rfl⟩
 choose toFrac b_r n_r hbn_r hq_r using z
 have hB₀_inj:_fJ (algebraMap B₀ (_fR B₀)):=IsFractionRing.injective B₀ (_fR B₀)
 have hh₀F:algebraMap B₀ (_fR B₀) h₀≠0:=fun h0 =>
   hh₀ (hB₀_inj (h0.trans (map_zero _).symm))
 have w:∀ (r:R) (b₀:B₀) (n:ℕ),(h₀:R) ^ n*r=(b₀:R)→toFrac r=algebraMap B₀ (_fR B₀) b₀ / (algebraMap B₀ (_fR B₀) h₀) ^ n:=by
   intro r b₀ n hEq;rw [hq_r r,div_eq_div_iff (pow_ne_zero _ hh₀F) (pow_ne_zero _ hh₀F)];rw [← map_pow,← map_mul,← map_pow,← map_mul];congr 1;apply _sE;change (b_r r:R)*(h₀:R) ^ n=(b₀:R)*(h₀:R) ^ (n_r r);rw [← hbn_r r,← hEq];ring
 let φ:R →+* _fR B₀ :=
   { toFun:=toFrac
     map_one':=by
       rw [w 1 1 0 (by simp)];simp
     map_mul':=fun r₁ r₂=>by
       rw [w (r₁*r₂) (b_r r₁*b_r r₂) (n_r r₁+n_r r₂) (by
         change (h₀:R) ^ (n_r r₁+n_r r₂)*(r₁*r₂)=(b_r r₁:R)*(b_r r₂:R);rw [pow_add,← hbn_r r₁,← hbn_r r₂];ring)]
       rw [hq_r r₁,hq_r r₂,map_mul,pow_add,div_mul_div_comm]
     map_zero':=by
       rw [w 0 0 0 (by simp)];simp
     map_add':=fun r₁ r₂=>by
       rw [w (r₁+r₂) (h₀ ^ n_r r₂*b_r r₁+h₀ ^ n_r r₁*b_r r₂) (n_r r₁+n_r r₂) (by
         change (h₀:R) ^ (n_r r₁+n_r r₂)*(r₁+r₂)=(h₀:R) ^ n_r r₂*(b_r r₁:R)+(h₀:R) ^ n_r r₁*(b_r r₂:R);rw [pow_add,mul_add,← hbn_r r₁,← hbn_r r₂];ring)]
       rw [hq_r r₁,hq_r r₂,map_add,map_mul,map_mul,map_pow,map_pow,pow_add,div_add_div _ _ (pow_ne_zero _ hh₀F) (pow_ne_zero _ hh₀F)]
       ring }
 have hφ_B₀:∀ b₀:B₀,φ (b₀:R)=algebraMap B₀ (_fR B₀) b₀:=by
   intro b₀;change toFrac (b₀:R)=_;rw [w (b₀:R) b₀ 0 (by simp)];simp
 have hφ_inj:_fJ φ:=by
   intro r₁ r₂ h12
   have h0:φ (r₁ - r₂)=0:=by rw [map_sub,h12,sub_self]
   change toFrac (r₁ - r₂)=0 at h0;rw [hq_r (r₁ - r₂),div_eq_zero_iff] at h0
   rcases h0 with hb0 | hhpow
   · have qb:b_r (r₁ - r₂)=0:=hB₀_inj (hb0.trans (map_zero _).symm)
     have f:=hbn_r (r₁ - r₂);rw [qb] at f;have j:(h₀:R) ^ n_r (r₁ - r₂)*(r₁ - r₂)=0:=f;exact sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (pow_ne_zero _ hh))
   · exact absurd hhpow (pow_ne_zero _ hh₀F)
 have hφ_int:∀ r:R,IsIntegral B₀ (φ r):=by
   intro r
   rcases hint r with ⟨p,qc,t⟩
   let toB₀:B →+* B₀ :=
     { toFun:=fun b=>⟨algebraMap B R b,b,rfl⟩
       map_one':=_sE (map_one _)
       map_mul':=fun x y=>_sE (map_mul _ _ _)
       map_zero':=_sE (map_zero _)
       map_add':=fun x y=>_sE (map_add _ _ _) }
   let p₀:Polynomial B₀:=p.map toB₀
   refine ⟨p₀,qc.map _,?_⟩
   rw [Polynomial.eval₂_map]
   have o:(algebraMap B₀ (_fR B₀)).comp toB₀=φ.comp (algebraMap B R):=by
     ext b;exact (hφ_B₀ ⟨algebraMap B R b,b,rfl⟩).symm
   rw [o,← Polynomial.hom_eval₂,t,map_zero]
 have qa:Module.Finite B₀ (integralClosure B₀ (_fR B₀)):=w2 k B₀;let _instB₀R:Algebra B₀ R:=B₀.subtype.toAlgebra
 let ψ:R →ₗ[B₀] integralClosure B₀ (_fR B₀) :=
   { toFun:=fun r=>⟨φ r,hφ_int r⟩
     map_add':=fun r₁ r₂=>_sE (map_add φ r₁ r₂)
     map_smul':=fun b₀ r=>_sE (by
       dsimp only [Subalgebra.coe_smul];rw [Algebra.smul_def,Algebra.smul_def]
       exact (map_mul φ (b₀:R) r).trans (by rw [hφ_B₀];rfl)) }
 have hψ_inj:_fJ ψ:=fun r₁ r₂ h12=>hφ_inj (_cG Subtype.val h12);have hfin_B₀R:Module.Finite B₀ R:=Module.Finite.of_injective ψ hψ_inj
 obtain ⟨Sgen,hSgen⟩:=Module.Finite.fg_top (R:=B₀) (M:=R)
 refine Module.finite_def.mpr ⟨Sgen,?_⟩
 rw [eq_top_iff];intro r _
 have hr:r∈Submodule.span B₀ (Sgen:Set R):=by rw [hSgen];trivial
 refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
 · intro s hs;exact Submodule.subset_span hs
 · exact Submodule.zero_mem _
 · intro u v _ _ hu hv;exact Submodule.add_mem _ hu hv
 · intro b₀ u _ hu
   rcases b₀.2 with ⟨b,hb⟩
   have m:b₀•u=b•u:=by
     rw [Algebra.smul_def,Algebra.smul_def];change (b₀:R)*u=algebraMap B R b*u;rw [hb]
   rw [m];exact Submodule.smul_mem _ b hu
end EmmyNoether
end N0
namespace N1
open N0
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section SeparatedHelper
lemma i2
   {V Y S:Scheme.{u}} (p:V⟶Y) (g:Y⟶S)
   [UniversallyClosed p] [Surjective p] [_iS (p≫g)] :
   _iS g:=by
 have:IsPreimmersion (pullback.diagonal g):=(IsImmersion.instDiagonalScheme g).toIsPreimmersion
 refine ⟨IsClosedImmersion.of_isPreimmersion (pullback.diagonal g) ?_⟩
 let φ:pullback (p≫g) (p≫g)⟶pullback g g:=pullback.map (p≫g) (p≫g) g g p p (𝟙 S) (by simp) (by simp)
 have hφ_uc:UniversallyClosed φ:=by
   let φ₁:pullback (p≫g) (p≫g)⟶pullback (p≫g) g:=pullback.map (p≫g) (p≫g) (p≫g) g (𝟙 V) p (𝟙 S) (by simp) (by simp);let φ₂:pullback (p≫g) g⟶pullback g g:=pullback.map (p≫g) g g g p (𝟙 Y) (𝟙 S) (by simp) (by simp)
   have m:IsPullback φ₁ (_pS (p≫g) (p≫g)) (_pS (p≫g) g) p:=by
     refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback (p≫g) g)
     · have b:φ₁≫_pF (p≫g) g=_pF (p≫g) (p≫g):=by
         dsimp [φ₁,pullback.map];exact _pL _ _ _
       rw [b];exact IsPullback.of_hasPullback (p≫g) (p≫g)
     · dsimp [φ₁,pullback.map];exact _pR _ _ _
   have o:IsPullback φ₂ (_pF (p≫g) g) (_pF g g) p:=by
     refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback g g).flip
     · have j:φ₂≫_pS g g=_pS (p≫g) g:=by
         dsimp [φ₂,pullback.map];exact _pR _ _ _
       rw [j];exact (IsPullback.of_hasPullback (p≫g) g).flip
     · dsimp [φ₂,pullback.map];exact _pL _ _ _
   have c:UniversallyClosed φ₁:=of_isPullback m.flip inferInstance;have h:UniversallyClosed φ₂:=of_isPullback o.flip inferInstance
   have hfac:φ=φ₁≫φ₂:=by
     apply pullback.hom_ext
     · dsimp [φ,φ₁,φ₂,pullback.map]
       rw [_pL,_cA,_pL,← _cA,
         _pL,_cC]
     · dsimp [φ,φ₁,φ₂,pullback.map]
       rw [_pR,_cA,_pR,← _cA,
         _pR,_cC]
   rw [hfac];exact comp_mem _ _ _ c h
 have t:pullback.diagonal (p≫g)≫φ=p≫pullback.diagonal g:=by
   apply pullback.hom_ext
   · dsimp [φ,pullback.map]
     rw [_cA,_pL,← _cA,pullback.diagonal_fst,
       _cI,_cA,pullback.diagonal_fst,_cC]
   · dsimp [φ,pullback.map]
     rw [_cA,_pR,← _cA,pullback.diagonal_snd,
       _cI,_cA,pullback.diagonal_snd,_cC]
 have hrange:Set.range (pullback.diagonal g)=φ '' Set.range (pullback.diagonal (p≫g)):=by
   ext z;constructor
   · rintro ⟨y,rfl⟩
     obtain ⟨v,rfl⟩:=Surjective.surj (f:=p) y
     refine ⟨pullback.diagonal (p≫g) v,⟨v,rfl⟩,?_⟩
     change (pullback.diagonal (p≫g)≫φ) v=(p≫pullback.diagonal g) v;rw [t]
   · rintro ⟨w,⟨v,rfl⟩,rfl⟩
     refine ⟨p v,?_⟩
     change (p≫pullback.diagonal g) v=(pullback.diagonal (p≫g)≫φ) v;rw [t]
 rw [hrange];have qa:IsClosed (Set.range (pullback.diagonal (p≫g))):=(IsClosedImmersion.isClosedEmbedding (pullback.diagonal (p≫g))).isClosed_range;exact (Scheme.Hom.isClosedMap φ) _ qa
lemma K2 {X S:Scheme.{u}} (f:X⟶S)
   [_iS (X.nilradical.subschemeι≫f)]:_iS f:=by
 have:Surjective X.nilradical.subschemeι:=by
   constructor;intro x
   have hx:x∈(X.nilradical.support:Set X):=by
     rw [Scheme.support_nilradical];trivial
   rwa [← Scheme.IdealSheafData.range_subschemeι] at hx
 exact i2 X.nilradical.subschemeι f
lemma V2 (k:Type u) [Field k] (X:Scheme.{u})
   (f:X⟶Spec (_cO k)) [IsAffine X] [LocallyOfFiniteType f] :
   ∃ (Y:Scheme.{u}) (g:Y⟶Spec (_cO k)) (i:X⟶Y),
     IsIntegral Y∧_iS g∧LocallyOfFiniteType g∧_qC g∧IsClosedImmersion i∧i≫g=f:=by
 classical
 let R:=Γ(X,⊤);let φk:k →+* R:=((_gS (_cO k)).inv≫f.appTop).hom
 let:Algebra k R:=φk.toAlgebra
 have hft:Algebra.FiniteType k R:=by
   have b:LocallyOfFiniteType (Spec.map f.appTop):=by
     have qc:X.isoSpec.hom≫Spec.map f.appTop=f≫(Spec (_cO k)).isoSpec.hom:=Scheme.isoSpec_hom_naturality f;have h2:LocallyOfFiniteType (X.isoSpec.inv≫f≫(Spec (_cO k)).isoSpec.hom):=inferInstance
     have hEq:Spec.map f.appTop=X.isoSpec.inv≫f≫(Spec (_cO k)).isoSpec.hom:=by
       rw [← qc,Iso.inv_hom_id_assoc]
     rw [hEq];exact h2
   have c:RingHom.FiniteType f.appTop.hom:=(HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp b
   have y:RingHom.FiniteType (_gS (_cO k)).inv.hom:=by
     have w:LocallyOfFiniteType (Spec.map (_gS (_cO k)).inv):=inferInstance;exact (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp w
   have v:RingHom.FiniteType φk:=RingHom.FiniteType.comp c y;exact RingHom.finiteType_algebraMap.mp v
 obtain ⟨Sgen,hSgen⟩:=hft
 let n:=Sgen.card;let e:Fin n ≃ Sgen:=(Fintype.equivFinOfCardEq (Fintype.card_coe Sgen)).symm;let ψ:_mP (Fin n) k →ₐ[k] R:=MvPolynomial.aeval (fun i=>(e i:R))
 have hψ_surj:Function.Surjective ψ:=by
   rw [← AlgHom.range_eq_top,eq_top_iff,← hSgen,Algebra.adjoin_le_iff];intro r hr
   refine ⟨MvPolynomial.X (e.symm ⟨r,hr⟩),?_⟩
   simp [ψ]
 let Y:Scheme.{u}:=Spec (_cO (_mP (Fin n) k))
 let g:Y⟶Spec (_cO k):=Spec.map (_oH MvPolynomial.C);let i:X⟶Y:=X.isoSpec.hom≫Spec.map (_oH ψ.toRingHom)
 have hψ_comp:_oH MvPolynomial.C≫_oH ψ.toRingHom=(_gS (_cO k)).inv≫f.appTop:=by
   ext x;change ψ (MvPolynomial.C x)=φk x;exact ψ.commutes x
 refine ⟨Y,g,i,?_,?_,?_,?_,?_,?_⟩
 · exact (affine_isIntegral_iff (_cO (_mP (Fin n) k))).mpr inferInstance
 · exact IsSeparated.of_isAffineHom g
 · rw [HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)]
   have z:Algebra.FiniteType k (_mP (Fin n) k):=by
     let qa:Finset (_mP (Fin n) k):=Finset.univ.image (fun j:Fin n=>MvPolynomial.X j)
     have hmem:∀ P:_mP (Fin n) k,P∈Algebra.adjoin k (qa:Set (_mP (Fin n) k)):=by
       intro P
       induction P using MvPolynomial.induction_on with
       | C a=>exact _sB _ a
       | add p q hp hq=>exact Subalgebra.add_mem _ hp hq
       | mul_X p j hp =>
         exact Subalgebra.mul_mem _ hp
           (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (_fU j))))
     exact ⟨qa,eq_top_iff.mpr fun P _=>hmem P⟩
   exact RingHom.finiteType_algebraMap.mpr z
 · infer_instance
 · have h:IsClosedImmersion (Spec.map (_oH ψ.toRingHom)) :=
     IsClosedImmersion.of_surjective_of_isAffine _ (by
       have hΓ:(Spec.map (_oH ψ.toRingHom)).appTop=((_gS _).hom≫_oH ψ.toRingHom)≫(_gS _).inv:=by
         rw [← Scheme.ΓSpecIso_naturality,_cA,Iso.hom_inv_id,_cC]
       rw [hΓ];have m:Function.Surjective (_gS (_cO (_mP (Fin n) k))).hom.hom:=((_iB _).mp inferInstance).2;have o:Function.Surjective (_gS (_cO R)).inv.hom:=((_iB _).mp inferInstance).2;exact o.comp (hψ_surj.comp m))
   exact _iCc X.isoSpec.hom (Spec.map (_oH ψ.toRingHom))
 · simp only [i,g,_cA,← _sMc]
   rw [hψ_comp,_sMc];have qb:=Scheme.isoSpec_hom_naturality f;rw [← _cA,qb,_cA]
   have t:(Spec (_cO k)).isoSpec.hom≫Spec.map (_gS (_cO k)).inv=𝟙 (Spec (_cO k)):=by
     rw [Scheme.isoSpec_Spec_hom,← _sMc,Iso.inv_hom_id,Spec.map_id]
   rw [t,_cC]
end SeparatedHelper
section SegreRingDef
variable (R:Type u) [_cR R]
variable (ι:Type) [Fintype ι] [_nE ι] [_dE ι]
variable (n:ℕ)
lemma p5 {σ:Type*} {r:R} {μ:σ →₀ ℕ}
   (hμ:μ∈(MvPolynomial.C r).support):μ=0:=by
 classical
 by_contra hne
 have h0:(MvPolynomial.C r).coeff μ=0:=by
   rw [MvPolynomial.coeff_C,if_neg (Ne.symm hne)]
 exact MvPolynomial.mem_support_iff.mp hμ h0
lemma u5 {σ:Type*} {μ:σ →₀ ℕ}
   (hμ:μ∈(1:_mP σ R).support):μ=0 :=
 p5 R (by rwa [map_one])
def _s:Subalgebra R (_mP (ι × Fin (n+1)) R) where
 carrier:={P | ∀ μ∈P.support,∃ d:ℕ,∀ i:ι,∑ j:Fin (n+1),μ (i,j)=d}
 mul_mem':=by
   intro P Q hP hQ μ hμ
   rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ) with ⟨μ₁,hμ₁,μ₂,hμ₂,rfl⟩
   rcases hP μ₁ hμ₁ with ⟨d₁,hd₁⟩
   rcases hQ μ₂ hμ₂ with ⟨d₂,hd₂⟩
   refine ⟨d₁+d₂,fun i=>?_⟩
   simp only [Finsupp.coe_add,Pi.add_apply,sum_add_distrib,hd₁ i,hd₂ i]
 one_mem':=by
   intro μ hμ;have h0:μ=0:=u5 R hμ
   subst h0;exact ⟨0,fun _=>by simp⟩
 add_mem':=by
   intro P Q hP hQ μ hμ
   rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
   · exact hP μ h
   · exact hQ μ h
 zero_mem':=by intro μ hμ;simp at hμ
 algebraMap_mem':=by
   intro r μ hμ;have h0:μ=0:=p5 R hμ
   subst h0;exact ⟨0,fun _=>by simp⟩
def _b (d:ℕ):Submodule R (_s R ι n) where
 carrier:={P | ∀ μ∈P.1.support,∀ i:ι,∑ j:Fin (n+1),μ (i,j)=d}
 add_mem':=by
   intro P Q hP hQ μ hμ i
   rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h | h
   · exact hP μ h i
   · exact hQ μ h i
 zero_mem':=by intro μ hμ;simp at hμ
 smul_mem':=by
   intro r P hP μ hμ i;exact hP μ (MvPolynomial.support_smul hμ) i
def i1 (μ:(ι × Fin (n+1)) →₀ ℕ):ℕ:=∑ j:Fin (n+1),μ (Classical.arbitrary ι,j)
omit [Fintype ι] in
lemma f3 {P:_s R ι n} {μ:(ι × Fin (n+1)) →₀ ℕ}
   (hμ:μ∈P.1.support) (i:ι) :
   ∑ j:Fin (n+1),μ (i,j)=i1 ι n μ:=by
 rcases P.2 μ hμ with ⟨d,hd⟩
 rw [hd i,i1,hd (Classical.arbitrary ι)]
def D8 (P:_s R ι n) (d:ℕ):_b R ι n d :=
 ⟨⟨∑ μ∈P.1.support.filter (fun μ=>i1 ι n μ=d),MvPolynomial.monomial μ (P.1.coeff μ),by
   intro μ hμ;have hmem:=MvPolynomial.support_sum hμ;rw [Finset.mem_biUnion] at hmem
   rcases hmem with ⟨ν,hν,hμν⟩
   have hEq:μ=ν:=Finset.mem_singleton.mp (_mSM hμν);subst hEq
   exact P.2 μ (Finset.mem_filter.mp hν).1⟩,by
   intro μ hμ i;have hmem:=MvPolynomial.support_sum hμ;rw [Finset.mem_biUnion] at hmem
   rcases hmem with ⟨ν,hν,hμν⟩
   have hEq:μ=ν:=Finset.mem_singleton.mp (_mSM hμν);subst hEq
   rcases Finset.mem_filter.mp hν with ⟨hμP,w⟩
   rw [f3 R ι n hμP i,w]⟩
def a6 (P:_s R ι n) :
   DirectSum ℕ (fun d=>_b R ι n d) :=
 ∑ d∈P.1.support.image (i1 ι n),DirectSum.of (fun d=>_b R ι n d) d (D8 R ι n P d)
instance Z2:GradedAlgebra (_b R ι n) where
 one_mem:=by
   intro μ hμ i;have h0:μ=0:=u5 R hμ;subst h0;simp
 mul_mem:=by
   intro d₁ d₂ P Q hP hQ μ hμ i
   rcases Finset.mem_add.mp (MvPolynomial.support_mul P.1 Q.1 hμ) with ⟨μ₁,hμ₁,μ₂,hμ₂,rfl⟩
   simp only [Finsupp.coe_add,Pi.add_apply,sum_add_distrib,hP μ₁ hμ₁ i,hQ μ₂ hμ₂ i]
 decompose':=a6 R ι n
 left_inv:=by
   intro P;apply _sE;change (DirectSum.coeAddMonoidHom (_b R ι n) (a6 R ι n P)).1=P.1;rw [a6,map_sum];simp only [DirectSum.coeAddMonoidHom_of,coe_finsetSum]
   change ∑ d∈P.1.support.image (i1 ι n),
     ∑ μ∈P.1.support.filter (fun μ=>i1 ι n μ=d),MvPolynomial.monomial μ (P.1.coeff μ)=P.1
   rw [Finset.sum_fiberwise_of_maps_to (g:=i1 ι n) (fun _ h=>Finset.mem_image_of_mem _ h)];exact P.1.as_sum.symm
 right_inv:=by
   intro x
   induction x using DirectSum.induction_on with
   | zero =>
     simp only [map_zero,a6];change ∑ d∈(0:_mP (ι × Fin (n+1)) R).support.image (i1 ι n),_=0;simp
   | of d y =>
     simp only [DirectSum.coeAddMonoidHom_of,a6]
     by_cases hy0:(y:_s R ι n).1=0
     · have o:y=0:=_sE (_sE hy0)
       subst o;change ∑ k∈(0:_mP (ι × Fin (n+1)) R).support.image (i1 ι n),_=_;simp
     · have hne:(y:_s R ι n).1.support.Nonempty:=MvPolynomial.support_nonempty.mpr hy0
       have u:(y:_s R ι n).1.support.image (i1 ι n)={d}:=by
         ext k;simp only [Finset.mem_image,Finset.mem_singleton];constructor
         · rintro ⟨μ,hμ,rfl⟩
           exact y.2 μ hμ (Classical.arbitrary ι)
         · rintro rfl
           rcases hne with ⟨μ,hμ⟩
           exact ⟨μ,hμ,y.2 μ hμ (Classical.arbitrary ι)⟩
       rw [u,Finset.sum_singleton];congr 1;apply _sE;apply _sE;change ∑ μ∈(y:_s R ι n).1.support.filter (fun μ=>i1 ι n μ=d),MvPolynomial.monomial μ ((y:_s R ι n).1.coeff μ)=(y:_s R ι n).1;rw [Finset.filter_true_of_mem (fun μ hμ=>show i1 ι n μ=d from y.2 μ hμ (Classical.arbitrary ι))];exact (y:_s R ι n).1.as_sum.symm
   | add x₁ x₂ ih₁ ih₂ =>
     have t:∀ P Q:_s R ι n,a6 R ι n (P+Q)=a6 R ι n P+a6 R ι n Q:=by
       intro P Q;ext d:1;apply _sE;apply _sE;ext μ
       have w:∀ (S:_s R ι n),
           ((a6 R ι n S d:_s R ι n).1).coeff μ=if i1 ι n μ=d then S.1.coeff μ else 0:=by
         intro S
         have z:(a6 R ι n S d:_s R ι n).1 =
             ∑ k∈S.1.support.image (i1 ι n),(((DirectSum.of (fun d=>_b R ι n d) k (D8 R ι n S k)) d:_s R ι n).1):=by
           simp only [a6];rw [DFinsupp.finsetSum_apply,coe_finsetSum,coe_finsetSum]
         rw [z,MvPolynomial.coeff_sum]
         by_cases hd:d∈S.1.support.image (i1 ι n)
         · rw [Finset.sum_eq_single d]
           · rw [DirectSum.of_eq_same]
             change (∑ ν∈S.1.support.filter (fun ν=>i1 ι n ν=d),MvPolynomial.monomial ν (S.1.coeff ν)).coeff μ=_;rw [MvPolynomial.coeff_sum];simp only [coeff_monomial]
             by_cases hμd:i1 ι n μ=d
             · rw [if_pos hμd]
               by_cases hμS:μ∈S.1.support
               · rw [Finset.sum_eq_single μ]
                 · simp
                 · intro ν _ hne;simp [hne]
                 · intro hnot;exact absurd (Finset.mem_filter.mpr ⟨hμS,hμd⟩) hnot
               · rw [MvPolynomial.notMem_support_iff.mp hμS]
                 apply Finset.sum_eq_zero;intro ν hν;have hne:ν≠μ:=fun heq=>hμS (heq ▸ (Finset.mem_filter.mp hν).1);simp [hne]
             · rw [if_neg hμd]
               apply Finset.sum_eq_zero;intro ν hν;have hne:ν≠μ:=fun heq=>hμd (heq ▸ (Finset.mem_filter.mp hν).2);simp [hne]
           · intro k _ p
             rw [DirectSum.of_eq_of_ne _ _ _ p.symm];simp
           · intro hnot;exact absurd hd hnot
         · have v:∀ k∈S.1.support.image (i1 ι n),(((DirectSum.of (fun d=>_b R ι n d) k (D8 R ι n S k)) d:_s R ι n).1).coeff μ=0:=by
             intro k hk;have p:k≠d:=fun heq=>hd (heq ▸ hk);rw [DirectSum.of_eq_of_ne _ _ _ p.symm];simp
           rw [Finset.sum_eq_zero v]
           by_cases hμd:i1 ι n μ=d
           · rw [if_pos hμd]
             have hμS:μ ∉ S.1.support:=fun hmem =>
               hd (Finset.mem_image.mpr ⟨μ,hmem,hμd⟩)
             exact (MvPolynomial.notMem_support_iff.mp hμS).symm
           · rw [if_neg hμd]
       change ((a6 R ι n (P+Q) d:_s R ι n).1).coeff μ =
         ((a6 R ι n P d:_s R ι n).1+(a6 R ι n Q d:_s R ι n).1).coeff μ
       rw [MvPolynomial.coeff_add,w (P+Q),w P,w Q]
       split_ifs <;> simp
     rw [map_add,t,ih₁,ih₂]
def _i:R ≃+* _b R ι n 0 :=
 RingEquiv.ofBijective
   ({ toFun:=fun r=>⟨algebraMap R (_s R ι n) r,by
       intro μ hμ i;have h0:μ=0:=p5 R hμ;subst h0;simp⟩
      map_one':=_sE (map_one _)
      map_mul':=fun x y=>_sE (map_mul _ _ _)
      map_zero':=_sE (map_zero _)
      map_add':=fun x y=>_sE (map_add _ _ _) } : R →+* _b R ι n 0)
   ⟨fun x y hxy=>by
     have h1:MvPolynomial.C (σ:=ι × Fin (n+1)) x=MvPolynomial.C y :=
       _cG (fun z:_b R ι n 0=>z.1.1) hxy
     exact MvPolynomial.C_injective _ _ h1,
    fun ⟨⟨P,hP⟩,hP0⟩=>by
     refine ⟨P.coeff 0,_sE (_sE ?_)⟩
     change MvPolynomial.C (P.coeff 0)=P;ext μ;rw [MvPolynomial.coeff_C]
     by_cases hμ0:μ=0
     · subst hμ0;simp
     · rw [if_neg (Ne.symm hμ0)]
       by_contra hne
       have hmem:μ∈P.support:=MvPolynomial.mem_support_iff.mpr (Ne.symm hne);apply hμ0;ext ⟨i,j⟩;have w : ∑ j':Fin (n+1),μ (i,j')=0:=hP0 μ hmem i;exact Finset.sum_eq_zero_iff.mp w j (_fU j)⟩
omit [_nE ι] in
lemma y0 (α:ι→Fin (n+1)) :
   (∏ i:ι,(MvPolynomial.X (i,α i):_mP (ι × Fin (n+1)) R))=MvPolynomial.monomial (∑ i:ι,Finsupp.single (i,α i) 1) 1:=by
 have:∀ (s:Finset ι),(∏ i∈s,(MvPolynomial.X (i,α i):_mP (ι × Fin (n+1)) R))=MvPolynomial.monomial (∑ i∈s,Finsupp.single (i,α i) 1) 1:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>simp [MvPolynomial.monomial_zero']
   | insert a s has ih =>
     rw [Finset.prod_insert has,sum_insert has,ih,MvPolynomial.X,MvPolynomial.monomial_mul,one_mul]
 exact this Finset.univ
omit [_nE ι] in
lemma D3 (α:ι→Fin (n+1)) (i:ι) :
   ∑ j:Fin (n+1),(∑ i':ι,Finsupp.single (i',α i') (1:ℕ)) (i,j)=1:=by
 simp only [Finsupp.finsetSum_apply,Finsupp.single_apply];rw [Finset.sum_comm,Finset.sum_eq_single i]
 · rw [Finset.sum_eq_single (α i)]
   · simp
   · intro j _ hj
     have:(i,α i)≠(i,j):=fun h=>hj (_cG Prod.snd h).symm
     simp [this]
   · intro h;exact absurd (_fU _) h
 · intro i' _ hi'
   apply Finset.sum_eq_zero;intro j _
   have:(i',α i')≠(i,j):=fun h=>hi' (_cG Prod.fst h)
   simp [this]
 · intro h;exact absurd (_fU _) h
def _a (α:ι→Fin (n+1)):_s R ι n :=
 ⟨∏ i:ι,MvPolynomial.X (i,α i),by
   intro μ hμ;rw [y0] at hμ;have hEq:μ=∑ i:ι,Finsupp.single (i,α i) 1:=Finset.mem_singleton.mp (_mSM hμ);subst hEq;exact ⟨1,D3 ι n α⟩⟩
omit [_nE ι] in
lemma e9 (α:ι→Fin (n+1)) :
   (_a R ι n α).1=∏ i:ι,MvPolynomial.X (i,α i):=rfl
omit [_nE ι] in
lemma _f (α:ι→Fin (n+1)) :
   _a R ι n α∈_b R ι n 1:=by
 intro μ hμ i;change μ∈(∏ i:ι,(MvPolynomial.X (i,α i):_mP (ι × Fin (n+1)) R)).support at hμ;rw [y0] at hμ;have hEq:μ=∑ i:ι,Finsupp.single (i,α i) 1:=Finset.mem_singleton.mp (_mSM hμ);subst hEq;exact D3 ι n α i
omit [_nE ι] in
lemma D4 [Nontrivial R] (α:ι→Fin (n+1)):_a R ι n α≠0:=by
 intro h0
 have h1:(∏ i:ι,(MvPolynomial.X (i,α i):_mP (ι × Fin (n+1)) R))=0 :=
   _cG Subtype.val h0
 have w:=_cG (MvPolynomial.eval (fun _=>(1:R))) h1;simp at w
lemma q5 (α:ι→Fin (n+1)) :
   _a R ι n α∈irrelevant (_b R ι n):=by
 rw [HomogeneousIdeal.mem_irrelevant_iff];change (decompose (_b R ι n) (_a R ι n α) 0:_s R ι n)=0;rw [DirectSum.decompose_of_mem (_b R ι n) (_f R ι n α)];rw [DirectSum.of_eq_of_ne _ _ _ (by decide)];rfl
omit [_nE ι] in
lemma o1 (d:ℕ) (μ:(ι × Fin (n+1)) →₀ ℕ) (r:R)
   (hμ:∀ i:ι,∑ j:Fin (n+1),μ (i,j)=d+1) :
   ∃ (α:ι→Fin (n+1)) (μ':(ι × Fin (n+1)) →₀ ℕ),(∀ i:ι,∑ j:Fin (n+1),μ' (i,j)=d)∧MvPolynomial.monomial μ r=MvPolynomial.monomial μ' r*(_a R ι n α).1:=by
 have z:∀ i:ι,∃ j:Fin (n+1),1 ≤ μ (i,j):=by
   intro i;by_contra h;push Not at h;have h0 : ∑ j:Fin (n+1),μ (i,j)=0:=Finset.sum_eq_zero fun j _=>Nat.lt_one_iff.mp (h j)
   have:=hμ i;omega
 choose α hα using z
 let μ':(ι × Fin (n+1)) →₀ ℕ:=μ - ∑ i:ι,Finsupp.single (i,α i) 1
 have hμ_eq:μ=μ'+∑ i:ι,Finsupp.single (i,α i) 1:=by
   ext ⟨i,j⟩;simp only [μ',Finsupp.coe_add,Finsupp.coe_tsub,Pi.add_apply,Pi.sub_apply,Finsupp.finsetSum_apply,Finsupp.single_apply]
   have hs : ∑ i':ι,(if (i',α i')=(i,j) then (1:ℕ) else 0)=if j=α i then 1 else 0:=by
     rw [Finset.sum_eq_single i]
     · by_cases hj:j=α i
       · subst hj;simp
       · have hne:(i,α i)≠(i,j):=fun h=>hj (_cG Prod.snd h).symm
         simp [hj,hne]
     · intro i' _ hi'
       have hne:(i',α i')≠(i,j):=fun h=>hi' (_cG Prod.fst h);simp [hne]
     · intro h;exact absurd (_fU i) h
   rw [hs]
   by_cases hj:j=α i
   · subst hj;simp [Nat.sub_add_cancel (hα i)]
   · simp [hj]
 have hμ':∀ i:ι,∑ j:Fin (n+1),μ' (i,j)=d:=by
   intro i;have h1:=hμ i;rw [hμ_eq] at h1
   have w : ∑ j:Fin (n+1),(μ'+∑ i':ι,Finsupp.single (i',α i') (1:ℕ)) (i,j)=(∑ j:Fin (n+1),μ' (i,j))+∑ j:Fin (n+1),(∑ i':ι,Finsupp.single (i',α i') (1:ℕ)) (i,j):=by
     rw [← sum_add_distrib];rfl
   rw [w,D3 ι n α i] at h1;omega
 refine ⟨α,μ',hμ',?_⟩
 rw [e9,y0,MvPolynomial.monomial_mul,mul_one,← hμ_eq]
lemma i9 {I:Ideal (_s R ι n)}
   (hgen:∀ α:ι→Fin (n+1),_a R ι n α∈I) :
   (irrelevant (_b R ι n)).toIdeal ≤ I:=by
 intro P hP;have hP0:(decompose (_b R ι n) P 0:_s R ι n)=0:=(HomogeneousIdeal.mem_irrelevant_iff (_b R ι n) P).mp hP
 have t:P=∑ μ∈P.1.support.attach,
     (⟨MvPolynomial.monomial μ.1 (P.1.coeff μ.1),fun ν hν=>by
       have hEq:=Finset.mem_singleton.mp (_mSM hν)
       subst hEq;exact ⟨i1 ι n μ.1,f3 R ι n μ.2⟩⟩:_s R ι n):=by
   apply _sE;rw [coe_finsetSum];change P.1=∑ μ∈P.1.support.attach,MvPolynomial.monomial μ.1 (P.1.coeff μ.1);rw [Finset.sum_attach (f:=fun μ=>MvPolynomial.monomial μ (P.1.coeff μ))];exact P.1.as_sum
 rw [t]
 refine Ideal.sum_mem _ fun μ _=>?_
 have p:1 ≤ i1 ι n μ.1:=by
   by_contra hd0
   have y:i1 ι n μ.1=0:=by omega
   have hμ0:μ.1=0:=by
     ext ⟨i,j⟩
     have m : ∑ j':Fin (n+1),μ.1 (i,j')=0:=by
       rw [f3 R ι n μ.2 i,y]
     exact Finset.sum_eq_zero_iff.mp m j (_fU j)
   have w:P.1.coeff 0=0:=by
     have h:((a6 R ι n P 0:_s R ι n).1)=0 :=
       _cG (fun x:_s R ι n=>x.1) hP0
     have hc0:=_cG (fun Q:_mP (ι × Fin (n+1)) R=>Q.coeff 0) h;simp only [MvPolynomial.coeff_zero] at hc0;have v:0∈P.1.support.image (i1 ι n):=Finset.mem_image.mpr ⟨μ.1,μ.2,y⟩
     have z:(a6 R ι n P 0:_s R ι n).1 =
         ∑ k∈P.1.support.image (i1 ι n),(((DirectSum.of (fun d=>_b R ι n d) k (D8 R ι n P k)) 0:_s R ι n).1):=by
       simp only [a6];rw [DFinsupp.finsetSum_apply,coe_finsetSum,coe_finsetSum]
     rw [z,MvPolynomial.coeff_sum,Finset.sum_eq_single 0] at hc0
     · rw [DirectSum.of_eq_same] at hc0
       change (∑ ν∈P.1.support.filter (fun ν=>i1 ι n ν=0),MvPolynomial.monomial ν (P.1.coeff ν)).coeff 0=0 at hc0;rw [MvPolynomial.coeff_sum] at hc0;simp only [coeff_monomial] at hc0;rw [Finset.sum_eq_single 0] at hc0
       · simpa using hc0
       · intro ν _ hne;simp [hne]
       · intro hnot;exact absurd (Finset.mem_filter.mpr ⟨hμ0 ▸ μ.2,by simp [i1]⟩) hnot
     · intro k _ hk0;rw [DirectSum.of_eq_of_ne _ _ _ hk0.symm];simp
     · intro hnot;exact absurd v hnot
   exact MvPolynomial.mem_support_iff.mp (hμ0 ▸ μ.2) w
 obtain ⟨α,μ',hμ',o⟩:=o1 R ι n (i1 ι n μ.1 - 1) μ.1 (P.1.coeff μ.1)
   (fun i=>by rw [f3 R ι n μ.2 i];omega)
 let u:_s R ι n :=
   ⟨MvPolynomial.monomial μ' (P.1.coeff μ.1),fun ν hν=>by
     have hEq:=Finset.mem_singleton.mp (_mSM hν);subst hEq;exact ⟨i1 ι n μ.1 - 1,hμ'⟩⟩
 convert I.mul_mem_left u (hgen α)
 exact _sE o
omit [_nE ι] in
lemma J9 (d:ℕ) (μ:(ι × Fin (n+1)) →₀ ℕ) (r:R)
   (hμ:∀ i:ι,∑ j:Fin (n+1),μ (i,j)=d) :
   (⟨MvPolynomial.monomial μ r,fun ν hν=>by
     have hEq:ν=μ:=Finset.mem_singleton.mp (_mSM hν);subst hEq;exact ⟨d,hμ⟩⟩:_s R ι n) ∈
     Algebra.adjoin R (Set.range (_a R ι n)):=by
 induction d generalizing μ with
 | zero =>
   have hμ0:μ=0:=by
     ext ⟨i,j⟩;exact Finset.sum_eq_zero_iff.mp (hμ i) j (_fU j)
   subst hμ0
   convert _sB (Algebra.adjoin R (Set.range (_a R ι n))) r
   exact _sE (by simp [MvPolynomial.monomial_zero'])
 | succ d ih =>
   obtain ⟨α,μ',hμ',w⟩:=o1 R ι n d μ r hμ
   convert Subalgebra.mul_mem _ (ih μ' hμ') (Algebra.subset_adjoin ⟨α,rfl⟩)
   exact _sE w
lemma P6 :
   Algebra.adjoin R (Set.range (_a R ι n))=⊤:=by
 rw [eq_top_iff];intro P _
 have w:P=∑ μ∈P.1.support.attach,
     (⟨MvPolynomial.monomial μ.1 (P.1.coeff μ.1),fun ν hν=>by
       have hEq:=Finset.mem_singleton.mp (_mSM hν);subst hEq
       exact ⟨i1 ι n μ.1,f3 R ι n μ.2⟩⟩:_s R ι n):=by
   apply _sE;rw [coe_finsetSum];change P.1=∑ μ∈P.1.support.attach,MvPolynomial.monomial μ.1 (P.1.coeff μ.1);rw [Finset.sum_attach (f:=fun μ=>MvPolynomial.monomial μ (P.1.coeff μ))];exact P.1.as_sum
 rw [w]
 exact Subalgebra.sum_mem _ fun μ _ =>
   J9 R ι n (i1 ι n μ.1) μ.1 (P.1.coeff μ.1)
     (f3 R ι n μ.2)
instance _ag :
   Algebra.FiniteType (_b R ι n 0) (_s R ι n):=by
 classical
 refine ⟨Finset.univ.image (_a R ι n),?_⟩
 rw [eq_top_iff];intro P _
 have hP:P∈Algebra.adjoin R (Set.range (_a R ι n)):=by
   rw [P6];trivial
 have hle:∀ x∈Algebra.adjoin R (Set.range (_a R ι n)),x∈Algebra.adjoin (_b R ι n 0) (Finset.univ.image (_a R ι n):Set (_s R ι n)):=by
   intro x hx
   refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
   · rintro _ ⟨α,rfl⟩
     exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (_fU α)))
   · intro r
     exact _sB _ (_i R ι n r)
   · intro x y _ _ hx' hy';exact add_mem hx' hy'
   · intro x y _ _ hx' hy';exact mul_mem hx' hy'
 exact hle P hP
def _j (α β:ι→Fin (n+1)) :
   Away (_b R ι n) (_a R ι n α) :=
 Away.mk (_b R ι n) (_f R ι n α) 1
   (_a R ι n β) (by simpa using _f R ι n β)
lemma e4 (α β:ι→Fin (n+1)) :
   (_j R ι n α β).val =
     Localization.mk (_a R ι n β)
       (⟨_a R ι n α,⟨1,pow_one _⟩⟩:_sP (_a R ι n α)):=by
 rw [_j,val_mk];congr 1;exact _sE (pow_one _)
lemma o3 (α:ι→Fin (n+1)):_j R ι n α α=1:=by
 rw [val_injective_iff,e4,HomogeneousLocalization.val_one];exact Localization.mk_self (⟨_a R ι n α,⟨1,pow_one _⟩⟩:_sP (_a R ι n α))
omit [_nE ι] in
lemma Q6 (α β:ι→Fin (n+1)) :
   _a R ι n α*∏ i:ι,_a R ι n (Function.update α i (β i)) =
     _a R ι n α ^ Fintype.card ι*_a R ι n β:=by
 apply _sE;simp only [Subalgebra.coe_mul,SubmonoidClass.coe_pow,SubmonoidClass.coe_finsetProd,e9]
 have h1:∀ i:ι,
     (∏ j:ι,(MvPolynomial.X (j,Function.update α i (β i) j):_mP (ι × Fin (n+1)) R))*MvPolynomial.X (i,α i) =
     MvPolynomial.X (i,β i)*∏ j:ι,MvPolynomial.X (j,α j):=by
   intro i;rw [← Finset.mul_prod_erase Finset.univ (fun j=>MvPolynomial.X (j,Function.update α i (β i) j)) (_fU i)];rw [← Finset.mul_prod_erase Finset.univ (fun j=>MvPolynomial.X (j,α j)) (_fU i)];simp only [Function.update_self]
   have w:(∏ j∈Finset.univ.erase i,(MvPolynomial.X (j,Function.update α i (β i) j):_mP (ι × Fin (n+1)) R))=∏ j∈Finset.univ.erase i,MvPolynomial.X (j,α j):=by
     apply Finset.prod_congr rfl;intro j hj;rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
   rw [w];ring
 calc (∏ j:ι,MvPolynomial.X (j,α j)) *
       ∏ i:ι,∏ j:ι,MvPolynomial.X (j,Function.update α i (β i) j)
     = ∏ i:ι,((∏ j:ι,MvPolynomial.X (j,Function.update α i (β i) j))*MvPolynomial.X (i,α i)):=by
       rw [prod_mul_distrib,mul_comm]
   _ = ∏ i:ι,(MvPolynomial.X (i,β i)*∏ j:ι,MvPolynomial.X (j,α j)):=by
       apply Finset.prod_congr rfl;intro i _;exact h1 i
   _ = (∏ i:ι,MvPolynomial.X (i,β i))*(∏ j:ι,MvPolynomial.X (j,α j)) ^ Fintype.card ι:=by
       rw [prod_mul_distrib,Finset.prod_const,Finset.card_univ]
   _ = (∏ j:ι,MvPolynomial.X (j,α j)) ^ Fintype.card ι*∏ i:ι,MvPolynomial.X (i,β i):=by
       rw [mul_comm]
lemma r6 (α β:ι→Fin (n+1)) :
   ∏ i:ι,_j R ι n α (Function.update α i (β i))=_j R ι n α β:=by
 rw [val_injective_iff,e4]
 have w:∀ (s:Finset ι),(∏ i∈s,_j R ι n α (Function.update α i (β i))).val =
     Localization.mk (∏ i∈s,_a R ι n (Function.update α i (β i)))
       (⟨_a R ι n α ^ s.card,⟨s.card,rfl⟩⟩:_sP (_a R ι n α)):=by
   intro s
   induction s using Finset.induction_on with
   | empty =>
     simp only [Finset.prod_empty,Finset.card_empty,pow_zero,HomogeneousLocalization.val_one]
     have h1:(1:_lAy (_a R ι n α))=Localization.mk (1:_s R ι n) 1:=by
       rw [Localization.mk_one_eq_algebraMap,map_one]
     exact h1
   | insert a s has ih =>
     rw [Finset.prod_insert has,val_mul,ih,e4,Localization.mk_mul];congr 1
     · rw [Finset.prod_insert has]
     · apply _sE;simp [Finset.card_insert_of_notMem has,pow_succ']
 rw [w Finset.univ,mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨1,?_⟩
 simp only [Submonoid.coe_one,one_mul,Finset.card_univ];have h:=Q6 R ι n α β;simpa [mul_comm] using h
instance R0 (α:ι→Fin (n+1)) :
   Algebra R (Away (_b R ι n) (_a R ι n α)) :=
 ((fromZeroRingHom (_b R ι n)
   (_sP (_a R ι n α))).comp (_i R ι n).toRingHom).toAlgebra
def _t (α:ι→Fin (n+1)) :
   _mP {p:ι × Fin (n+1) // p.2≠α p.1} R ≃ₐ[R]
     Away (_b R ι n) (_a R ι n α):=by
 let V:={p:ι × Fin (n+1) // p.2≠α p.1}
 let m:_mP V R →ₐ[R]
     Away (_b R ι n) (_a R ι n α) :=
   MvPolynomial.aeval fun p=>_j R ι n α (Function.update α p.1.1 p.1.2)
 let evalα:_mP (ι × Fin (n+1)) R →ₐ[R] _mP V R :=
   MvPolynomial.aeval fun p =>
     if h:p.2=α p.1 then 1 else MvPolynomial.X ⟨p,h⟩
 have hevalα_gen_α:evalα (_a R ι n α).1=1:=by
   rw [e9,map_prod];apply Finset.prod_eq_one;intro i _;simp [evalα]
 let v:_s R ι n →+* _mP V R:=evalα.toRingHom.comp (_s R ι n).val.toRingHom
 have z:IsUnit (v (_a R ι n α)):=by
   change IsUnit (evalα (_a R ι n α).1);rw [hevalα_gen_α];exact isUnit_one
 let w:_lAy (_a R ι n α) →+* _mP V R:=IsLocalization.Away.lift (_a R ι n α) z
 let u:Away (_b R ι n) (_a R ι n α) →ₐ[R]
     _mP V R :=
   { toFun:=fun x=>w x.val
     map_one':=by rw [HomogeneousLocalization.val_one,map_one]
     map_mul':=fun x y=>by rw [val_mul,map_mul]
     map_zero':=by rw [HomogeneousLocalization.val_zero,map_zero]
     map_add':=fun x y=>by rw [HomogeneousLocalization.val_add,map_add]
     commutes':=fun r=>by
       change w ((fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α)) (_i R ι n r)).val)=MvPolynomial.C r
       have qm:(fromZeroRingHom (_b R ι n)
           (_sP (_a R ι n α)) (_i R ι n r)).val =
           algebraMap (_s R ι n) (_lAy (_a R ι n α))
             (_i R ι n r).1:=by
         change Localization.mk (_i R ι n r).1 1=_;exact Localization.mk_one_eq_algebraMap _
       rw [qm,IsLocalization.Away.lift_eq]
       exact evalα.commutes r }
 have c:∀ (d:ℕ) (P:_s R ι n) (hP:P∈_b R ι n (d•1)),
     u (Away.mk (_b R ι n) (_f R ι n α) d P hP)=evalα P.1:=by
   intro d P hP;change w (Away.mk (_b R ι n) (_f R ι n α) d P hP).val=_;rw [val_mk]
   have qi:w (Localization.mk P ⟨_a R ι n α ^ d,⟨d,rfl⟩⟩)*w (algebraMap (_s R ι n) _ (_a R ι n α ^ d))=w (algebraMap (_s R ι n) _ P):=by
     rw [← map_mul,Localization.mk_eq_mk',IsLocalization.mk'_spec]
   rw [IsLocalization.Away.lift_eq,IsLocalization.Away.lift_eq] at qi
   have qk:v (_a R ι n α ^ d)=1:=by
     rw [map_pow];change (evalα (_a R ι n α).1) ^ d=1;rw [hevalα_gen_α,one_pow]
   rw [qk,mul_one] at qi;exact qi
 have b:∀ P:_mP V R,u (m P)=P:=by
   have qj:u.comp m=AlgHom.id R (_mP V R):=by
     apply MvPolynomial.algHom_ext;intro p;dsimp only [AlgHom.comp_apply,AlgHom.id_apply,m];rw [aeval_X,_j,c,e9,map_prod];rw [Finset.prod_eq_single p.1.1]
     · simp [evalα,p.2]
     · intro i _ hi;simp [evalα,Function.update_of_ne hi]
     · intro h;exact absurd (_fU _) h
   intro P;exact _cG (fun f:_mP V R →ₐ[R] _mP V R=>f P) qj
 have qc:∀ β:ι→Fin (n+1),m (evalα (_a R ι n β).1)=_j R ι n α β:=by
   intro β;rw [e9,map_prod,map_prod,← r6 R ι n α β];apply Finset.prod_congr rfl;intro i _;simp only [evalα,aeval_X]
   by_cases h:β i=α i
   · rw [dif_pos h,map_one,h,Function.update_eq_self,o3]
   · rw [dif_neg h];simp [m]
 have qd:∀ x:Away (_b R ι n) (_a R ι n α),m (u x)=x:=by
   intro x
   obtain ⟨d,P,qo,rfl⟩:=Away.mk_surjective (_b R ι n)
     (_f R ι n α) x
   have qe:P∈_b R ι n d:=by simpa using qo
   rw [c d P qo]
   have qa:∀ (e:ℕ) (μ:(ι × Fin (n+1)) →₀ ℕ) (r:R)
       (hμ:∀ i:ι,∑ j:Fin (n+1),μ (i,j)=e),
       m (evalα (MvPolynomial.monomial μ r)) =
       Away.mk (_b R ι n) (_f R ι n α) e
         ⟨MvPolynomial.monomial μ r,fun ν hν=>by
           have hEq:=Finset.mem_singleton.mp (_mSM hν);subst hEq;exact ⟨e,hμ⟩⟩
         (by
           have hm:(⟨MvPolynomial.monomial μ r,fun ν hν=>by
             have hEq:=Finset.mem_singleton.mp (_mSM hν)
             subst hEq;exact ⟨e,hμ⟩⟩:_s R ι n)∈_b R ι n e:=by
             intro ν hν i;have hEq:=Finset.mem_singleton.mp (_mSM hν);subst hEq;exact hμ i
           simpa using hm):=by
     intro e
     induction e with
     | zero =>
       intro μ r hμ
       have hμ0:μ=0:=by
         ext ⟨i,j⟩;exact Finset.sum_eq_zero_iff.mp (hμ i) j (_fU j)
       subst hμ0
       have qh:m (evalα (MvPolynomial.monomial 0 r)) =
           fromZeroRingHom (_b R ι n)
             (_sP (_a R ι n α)) (_i R ι n r):=by
         rw [MvPolynomial.monomial_zero',MvPolynomial.aeval_C];exact m.commutes r
       rw [qh,val_injective_iff,val_mk];change Localization.mk (_i R ι n r).1 1=Localization.mk ⟨MvPolynomial.monomial 0 r,_⟩ ⟨_a R ι n α ^ 0,_⟩;congr 1
     | succ e ih =>
       intro μ r hμ
       obtain ⟨β,μ',hμ',o⟩:=o1 R ι n e μ r hμ
       have qh:m (evalα (MvPolynomial.monomial μ r))=m (evalα (MvPolynomial.monomial μ' r))*m (evalα (_a R ι n β).1):=by
         rw [o,map_mul,map_mul]
       rw [qh,ih μ' r hμ',qc β];rw [val_injective_iff,val_mul,val_mk,e4,val_mk,Localization.mk_mul];congr 1;apply _sE;exact o.symm
   rw [val_injective_iff,val_mk];have qn:P.1=∑ μ∈P.1.support,MvPolynomial.monomial μ (P.1.coeff μ):=P.1.as_sum
   conv_lhs=>rw [qn,map_sum,map_sum]
   have qb:∀ (s:Finset ((ι × Fin (n+1)) →₀ ℕ))
       (f:((ι × Fin (n+1)) →₀ ℕ)→Away (_b R ι n) (_a R ι n α)),
       (∑ μ∈s,f μ).val=∑ μ∈s,(f μ).val:=by
     intro s f
     induction s using Finset.induction_on with
     | empty=>simp [HomogeneousLocalization.val_zero]
     | insert a s has ih=>rw [sum_insert has,HomogeneousLocalization.val_add,ih,sum_insert has]
   rw [qb]
   have ql:∀ (μ:(ι × Fin (n+1)) →₀ ℕ) (hμ:μ∈P.1.support),(m (evalα (MvPolynomial.monomial μ (P.1.coeff μ)))).val =
       Localization.mk
         (⟨MvPolynomial.monomial μ (P.1.coeff μ),fun ν hν=>by
           have hEq:=Finset.mem_singleton.mp (_mSM hν);exact ⟨d,hEq ▸ qe μ hμ⟩⟩:_s R ι n)
         (⟨_a R ι n α ^ d,⟨d,rfl⟩⟩:_sP (_a R ι n α)):=by
     intro μ hμ;rw [qa d μ (P.1.coeff μ) (qe μ hμ),val_mk]
   rw [← Finset.sum_attach (s:=P.1.support)]
   have qg:(∑ μ∈P.1.support.attach,(m (evalα (MvPolynomial.monomial μ.1 (P.1.coeff μ.1)))).val) =
       ∑ μ∈P.1.support.attach,
         Localization.mk
           (⟨MvPolynomial.monomial μ.1 (P.1.coeff μ.1),fun ν hν=>by
             have hEq:=Finset.mem_singleton.mp (_mSM hν);exact ⟨d,hEq ▸ qe μ.1 μ.2⟩⟩:_s R ι n)
           (⟨_a R ι n α ^ d,⟨d,rfl⟩⟩:_sP (_a R ι n α)) :=
     sum_congr rfl fun μ _=>ql μ.1 μ.2
   rw [qg]
   have qf:∀ (s:Finset ((ι × Fin (n+1)) →₀ ℕ)) (g : {x // x∈s}→_s R ι n)
       (t:Finset {x // x∈s}),
       (∑ μ∈t,Localization.mk (g μ)
         (⟨_a R ι n α ^ d,⟨d,rfl⟩⟩:_sP (_a R ι n α))) =
       Localization.mk (∑ μ∈t,g μ)
         (⟨_a R ι n α ^ d,⟨d,rfl⟩⟩:_sP (_a R ι n α)):=by
     intro s g t
     induction t using Finset.induction_on with
     | empty=>simp [Localization.mk_zero]
     | insert a t hat ih =>
       rw [sum_insert hat,ih,sum_insert hat,Localization.add_mk_self]
   rw [qf P.1.support
     (fun μ=>⟨MvPolynomial.monomial μ.1 (P.1.coeff μ.1),fun ν hν=>by
       have hEq:=Finset.mem_singleton.mp (_mSM hν);exact ⟨d,hEq ▸ qe μ.1 μ.2⟩⟩) P.1.support.attach]
   congr 1;apply _sE;rw [coe_finsetSum];change ∑ μ∈P.1.support.attach,MvPolynomial.monomial μ.1 (P.1.coeff μ.1)=P.1;rw [Finset.sum_attach (f:=fun μ=>MvPolynomial.monomial μ (P.1.coeff μ))];exact P.1.as_sum.symm
 exact AlgEquiv.ofBijective m ⟨Function.LeftInverse.injective b,Function.RightInverse.surjective qd⟩
@[simp]
lemma j3 (α:ι→Fin (n+1)) (p : {p:ι × Fin (n+1) // p.2≠α p.1}) :
   _t R ι n α (MvPolynomial.X p) =
     _j R ι n α (Function.update α p.1.1 p.1.2):=by
 dsimp [_t];exact aeval_X _ p
lemma v5 (α β:ι→Fin (n+1)) :
   (_t R ι n α).symm (_j R ι n α β)=∏ i:ι,if h:β i=α i then 1 else MvPolynomial.X ⟨(i,β i),h⟩:=by
 apply (_t R ι n α).injective;rw [AlgEquiv.apply_symm_apply,map_prod,← r6 R ι n α β];apply Finset.prod_congr rfl;intro i _
 by_cases h:β i=α i
 · rw [dif_pos h,map_one,h,Function.update_eq_self,o3]
 · rw [dif_neg h,j3]
def f8 {S:Type u} [_cR S] [Algebra R S]
   (α:ι→Fin (n+1)) (c:ι→Fin (n+1)→S) :
   Away (_b R ι n) (_a R ι n α) →ₐ[R] S :=
 (MvPolynomial.aeval fun p : {p:ι × Fin (n+1) // p.2≠α p.1}=>c p.1.1 p.1.2).comp
   (_t R ι n α).symm.toAlgHom
lemma G5 {S:Type u} [_cR S] [Algebra R S]
   (α:ι→Fin (n+1)) (c:ι→Fin (n+1)→S) (hc:∀ i,c i (α i)=1)
   (β:ι→Fin (n+1)) :
   f8 R ι n α c (_j R ι n α β)=∏ i:ι,c i (β i):=by
 rw [f8,AlgHom.comp_apply]
 change (MvPolynomial.aeval fun p : {p:ι × Fin (n+1) // p.2≠α p.1}=>c p.1.1 p.1.2)
   ((_t R ι n α).symm (_j R ι n α β))=∏ i:ι,c i (β i)
 rw [v5,map_prod];apply Finset.prod_congr rfl;intro i _
 by_cases h:β i=α i
 · rw [dif_pos h,map_one,h,hc i]
 · rw [dif_neg h,aeval_X]
abbrev _L:Scheme.{u}:=Proj (_b R ι n)
def _V:_L R ι n⟶Spec (_cO R):=toSpecZero (_b R ι n)≫Spec.map (_oH (_i R ι n).toRingHom)
instance X5:IsProper (_V R ι n):=by
 let g0:_cO R⟶_cO (_b R ι n 0) :=
   _oH (_i R ι n).toRingHom
 have hg0:IsIso g0:=(_iB g0).mpr (_i R ι n).bijective
 have:IsIso (Spec.map g0):=inferInstance
 exact comp_mem _ _ _ inferInstance inferInstance
lemma f0 :
   (⨆ α:ι→Fin (n+1),Proj.basicOpen (_b R ι n) (_a R ι n α))=⊤:=by
 apply le_antisymm le_top;intro x _;rw [_mS]
 by_contra h
 push Not at h
 have hall:∀ α:ι→Fin (n+1),_a R ι n α∈x.asHomogeneousIdeal.toIdeal:=by
   intro α;have hx:¬ _a R ι n α ∉ x.asHomogeneousIdeal.toIdeal:=h α
   push Not at hx
   exact hx
 exact x.not_irrelevant_le (i9 R ι n hall)
instance _ae [IsDomain R]:IsIntegral (_L R ι n):=by
 have:IsDomain (_s R ι n):=inferInstance
 let η:_L R ι n :=
   ⟨⊥,Ideal.isPrime_bot,fun hle =>
     D4 R ι n (fun _=>0) (hle (q5 R ι n (fun _=>0)))⟩
 have hη_dense:Dense ({η} : Set (_L R ι n)):=by
   rw [dense_iff_inter_open];intro U hU hUne
   rcases hUne with ⟨x,hxU⟩
   have u:=ProjectiveSpectrum.isTopologicalBasis_basic_opens (_b R ι n)
   obtain ⟨V,⟨f,rfl⟩,hxV,hVU⟩:=u.isOpen_iff.mp hU x hxU
   refine ⟨η,hVU ?_,Set.mem_singleton η⟩
   have o:f≠0:=by
     intro h0
     have:f ∉ x.asHomogeneousIdeal:=hxV
     exact this (h0 ▸ Ideal.zero_mem _)
   change f ∉ (⊥ : Ideal (_s R ι n));simpa using o
 have:IrreducibleSpace (_L R ι n) :=
   { isPreirreducible_univ:=by
       rw [← hη_dense.closure_eq];exact isIrreducible_singleton.closure.isPreirreducible
     toNonempty:=⟨η⟩ }
 have:∀ x:_L R ι n,IsReduced ((_L R ι n).presheaf.stalk x):=by
   intro x
   have v:x∈⨆ α:ι→Fin (n+1),Proj.basicOpen (_b R ι n) (_a R ι n α):=by
     rw [f0];trivial
   rw [_mS] at v
   rcases v with ⟨α,hxα⟩
   let fα:=Proj.awayι (_b R ι n) (_a R ι n α) (_f R ι n α) _zL
   have z:x∈Set.range fα:=by
     have hr:=Proj.opensRange_awayι (_b R ι n) (_a R ι n α)
       (_f R ι n α) _zL
     exact (SetLike.ext_iff.mp hr x).mpr hxα
   rcases z with ⟨y,rfl⟩
   have p:_root_.IsReduced (Away (_b R ι n) (_a R ι n α)) :=
     ⟨fun a ⟨k,hk⟩=>(_t R ι n α).symm.injective (by
       rw [map_zero]
       exact IsReduced.eq_zero _ ⟨k,by rw [← map_pow,hk,map_zero]⟩)⟩
   have:IsReduced (Spec (_cO (Away (_b R ι n) (_a R ι n α)))):=(affine_isReduced_iff (_cO (Away (_b R ι n) (_a R ι n α)))).mpr p
   have w:IsIso (fα.stalkMap y):=inferInstance;have t:_root_.IsReduced ((Spec (_cO (Away (_b R ι n) (_a R ι n α)))).presheaf.stalk y):=inferInstance;have hinj:_fJ (fα.stalkMap y).hom:=((_iB _).mp w).1
   refine ⟨fun a ⟨k,hk⟩=>hinj ?_⟩
   rw [map_zero]
   exact t.eq_zero _ ⟨k,by rw [← map_pow,hk,map_zero]⟩
 have:IsReduced (_L R ι n):=isReduced_of_isReduced_stalk (_L R ι n)
 exact isIntegral_of_irreducibleSpace_of_isReduced (_L R ι n)
end SegreRingDef
section SegreMaps
variable {R S:Type u} [_cR R] [_cR S]
variable (ι:Type) [Fintype ι] [_nE ι] [_dE ι]
variable (n:ℕ)
def _W (φ:R →+* S) :
   _b R ι n →+*ᵍ _b S ι n where
 toFun P:=⟨MvPolynomial.map φ P.1,fun μ hμ=>P.2 μ (MvPolynomial.support_map_subset φ P.1 hμ)⟩
 map_one':=_sE (map_one _)
 map_mul' P Q:=_sE (map_mul _ _ _)
 map_zero':=_sE (map_zero _)
 map_add' P Q:=_sE (map_add _ _ _)
 map_mem:=by
   intro d P hP μ hμ i;exact hP μ (MvPolynomial.support_map_subset φ P.1 hμ) i
omit [_nE ι] in
lemma i7 (φ:R →+* S) (α:ι→Fin (n+1)) :
   _W ι n φ (_a R ι n α)=_a S ι n α:=by
 apply _sE;change MvPolynomial.map φ (_a R ι n α).1=(_a S ι n α).1;rw [e9,e9,map_prod];apply Finset.prod_congr rfl;intro i _;exact MvPolynomial.map_X φ _
lemma e6 (φ:R →+* S) :
   irrelevant (_b S ι n) ≤ HomogeneousIdeal.map (_W ι n φ) (irrelevant (_b R ι n)):=by
 apply i9 S ι n;intro α;rw [← i7 ι n φ α];exact Ideal.mem_map_of_mem _ (q5 R ι n α)
def a2 (φ:R →+* S):_L S ι n⟶_L R ι n:=Proj.map (_W ι n φ) (e6 ι n φ)
end SegreMaps
section SegrePatch
variable (R:Type u) [_cR R]
variable (ι:Type) [Fintype ι] [_nE ι] [_dE ι]
variable (n:ℕ)
def _z (i:ι) (α' : {j:ι // j≠i}→Fin (n+1)):ι→Fin (n+1):=fun j=>if h:j=i then 0 else α' ⟨j,h⟩
omit [Fintype ι] [_nE ι] in
@[simp]
lemma o4 (i:ι) (α' : {j:ι // j≠i}→Fin (n+1)) :
   _z ι n i α' i=0:=by simp [_z]
omit [Fintype ι] [_nE ι] in
@[simp]
lemma s9 (i:ι) (α' : {j:ι // j≠i}→Fin (n+1)) {j:ι} (hj:j≠i) :
   _z ι n i α' j=α' ⟨j,hj⟩:=by simp [_z,hj]
def _B (i:ι) :
   _mP (ι × Fin (n+1)) R →ₐ[R]
     _mP ({j:ι // j≠i} × Fin (n+1)) (_mP (Fin n) R) :=
 MvPolynomial.aeval fun p =>
   if h:p.1=i then
     Fin.cases 1 (fun r=>MvPolynomial.C (MvPolynomial.X r)) p.2
   else
     MvPolynomial.X (⟨p.1,h⟩,p.2)
omit [_nE ι] in
lemma o0 (i:ι) [_nE {j:ι // j≠i}]
   {d:ℕ} (μ:(ι × Fin (n+1)) →₀ ℕ) (r:R)
   (hμ:∀ l:ι,∑ s:Fin (n+1),μ (l,s)=d) :
   ∀ ν∈(_B R ι n i (MvPolynomial.monomial μ r)).support,
     ∀ l : {j:ι // j≠i},∑ s:Fin (n+1),ν (l,s)=d:=by
 let w:_mP (Fin n) R :=
   MvPolynomial.C r*∏ s:Fin (n+1),(Fin.cases (1:_mP (Fin n) R) (fun k=>MvPolynomial.X k) s) ^ (μ (i,s))
 let μ':({j:ι // j≠i} × Fin (n+1)) →₀ ℕ:=Finsupp.equivFunOnFinite.symm fun q=>μ (q.1.1,q.2)
 have o:_B R ι n i (MvPolynomial.monomial μ r)=MvPolynomial.monomial μ' w:=by
   rw [_B,MvPolynomial.aeval_monomial]
   have z:Finsupp.prod μ (fun p k =>
       (if h:p.1=i then
         Fin.cases (1:_mP ({j:ι // j≠i} × Fin (n+1)) (_mP (Fin n) R))
           (fun k'=>MvPolynomial.C (MvPolynomial.X k')) p.2
        else MvPolynomial.X ((⟨p.1,h⟩ : {j:ι // j≠i}),p.2)) ^ k) =
       ∏ p:ι × Fin (n+1),
         (if h:p.1=i then
           Fin.cases (1:_mP ({j:ι // j≠i} × Fin (n+1)) (_mP (Fin n) R))
             (fun k'=>MvPolynomial.C (MvPolynomial.X k')) p.2
          else MvPolynomial.X ((⟨p.1,h⟩ : {j:ι // j≠i}),p.2)) ^ (μ p):=by
     rw [Finsupp.prod]
     exact Finset.prod_subset (Finset.subset_univ _) fun p _ hp=>by
       rw [Finsupp.notMem_support_iff.mp hp,pow_zero]
   rw [z,Fintype.prod_prod_type];rw [← Finset.mul_prod_erase Finset.univ _ (_fU i)]
   have y:(∏ s:Fin (n+1),
       (if h:i=i then
         Fin.cases (1:_mP ({j:ι // j≠i} × Fin (n+1)) (_mP (Fin n) R))
           (fun k'=>MvPolynomial.C (MvPolynomial.X k')) s
        else MvPolynomial.X ((⟨i,h⟩ : {j:ι // j≠i}),s)) ^ μ (i,s)) =
       MvPolynomial.C (∏ s:Fin (n+1),(Fin.cases (1:_mP (Fin n) R) (fun k'=>MvPolynomial.X k') s) ^ μ (i,s)):=by
     rw [map_prod];apply Finset.prod_congr rfl;intro s _;rw [dif_pos rfl,map_pow]
     cases s using Fin.cases with
     | zero=>simp
     | succ k=>simp
   have u:(∏ j∈Finset.univ.erase i,∏ s:Fin (n+1),
       (if h:j=i then
         Fin.cases (1:_mP ({l:ι // l≠i} × Fin (n+1)) (_mP (Fin n) R))
           (fun k'=>MvPolynomial.C (MvPolynomial.X k')) s
        else MvPolynomial.X ((⟨j,h⟩ : {l:ι // l≠i}),s)) ^ μ (j,s)) =
       MvPolynomial.monomial μ' (1:_mP (Fin n) R):=by
     have t:(∏ j∈Finset.univ.erase i,∏ s:Fin (n+1),
         (if h:j=i then
           Fin.cases (1:_mP ({l:ι // l≠i} × Fin (n+1)) (_mP (Fin n) R))
             (fun k'=>MvPolynomial.C (MvPolynomial.X k')) s
          else MvPolynomial.X ((⟨j,h⟩ : {l:ι // l≠i}),s)) ^ μ (j,s)) =
         ∏ q : {j:ι // j≠i} × Fin (n+1),MvPolynomial.X q ^ μ' q:=by
       rw [Fintype.prod_prod_type]
       symm
       apply Finset.prod_bij (fun (j : {j:ι // j≠i}) _=>j.1)
       · intro j _;exact Finset.mem_erase.mpr ⟨j.2,_fU _⟩
       · intro j₁ _ j₂ _ h;exact _sE h
       · intro j hj;exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,_fU _,rfl⟩
       · intro j _
         apply Finset.prod_congr rfl;intro s _;rw [dif_neg j.2];rfl
     rw [t]
     have v:∀ (s:Finset ({j:ι // j≠i} × Fin (n+1))),
         (∏ q∈s,(MvPolynomial.X q:_mP ({j:ι // j≠i} × Fin (n+1))
           (_mP (Fin n) R)) ^ μ' q) =
         MvPolynomial.monomial (∑ q∈s,Finsupp.single q (μ' q)) 1:=by
       intro s
       induction s using Finset.induction_on with
       | empty=>simp [MvPolynomial.monomial_zero']
       | insert a s has ih =>
         rw [Finset.prod_insert has,sum_insert has,ih,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,one_mul]
     rw [v Finset.univ]
     refine _cG (fun ν=>MvPolynomial.monomial ν (1:_mP (Fin n) R)) ?_
     ext q;simp only [Finsupp.finsetSum_apply,Finsupp.single_apply];rw [Finset.sum_eq_single q]
     · simp
     · intro q' _ hq';simp [hq']
     · intro h;exact absurd (_fU q) h
   rw [y,u,← mul_assoc]
   have hC:(algebraMap R (_mP ({j:ι // j≠i} × Fin (n+1)) (_mP (Fin n) R)) r) *
       MvPolynomial.C (∏ s:Fin (n+1),(Fin.cases (1:_mP (Fin n) R) (fun k'=>MvPolynomial.X k') s) ^ μ (i,s)) =
       MvPolynomial.C w:=by
     simp only [w,map_mul];rfl
   rw [hC,MvPolynomial.C_mul_monomial,mul_one]
 intro ν hν l;rw [o] at hν;have hEq:ν=μ':=Finset.mem_singleton.mp (_mSM hν);subst hEq;exact hμ l.1
def _E (i:ι) [_nE {j:ι // j≠i}] :
   _b R ι n →+*ᵍ _b (_mP (Fin n) R) {j:ι // j≠i} n where
 toFun P:=⟨_B R ι n i P.1,by
   intro ν hν;rw [P.1.as_sum,map_sum] at hν;have hmem:=MvPolynomial.support_sum hν;rw [Finset.mem_biUnion] at hmem
   rcases hmem with ⟨μ,hμP,hνμ⟩
   rcases P.2 μ hμP with ⟨d,hd⟩
   exact ⟨d,o0 R ι n i μ (P.1.coeff μ) hd ν hνμ⟩⟩
 map_one':=_sE (map_one _)
 map_mul' P Q:=_sE (map_mul _ _ _)
 map_zero':=_sE (map_zero _)
 map_add' P Q:=_sE (map_add _ _ _)
 map_mem:=by
   intro d P hP ν hν l;change ν∈(_B R ι n i P.1).support at hν;rw [P.1.as_sum,map_sum] at hν;have hmem:=MvPolynomial.support_sum hν;rw [Finset.mem_biUnion] at hmem
   rcases hmem with ⟨μ,hμP,hνμ⟩
   exact o0 R ι n i μ (P.1.coeff μ) (hP μ hμP) ν hνμ l
omit [_nE ι] in
lemma a1 (i:ι) [_nE {j:ι // j≠i}]
   (α' : {j:ι // j≠i}→Fin (n+1)) :
   _E R ι n i (_a R ι n (_z ι n i α')) =
     _a (_mP (Fin n) R) {j:ι // j≠i} n α':=by
 apply _sE
 change _B R ι n i (∏ j:ι,MvPolynomial.X (j,_z ι n i α' j)) =
   ∏ j : {j:ι // j≠i},MvPolynomial.X (j,α' j)
 rw [map_prod,← Finset.mul_prod_erase Finset.univ _ (_fU i)]
 have hi:_B R ι n i (MvPolynomial.X (i,_z ι n i α' i))=1:=by
   simp [_B]
 rw [hi,one_mul]
 symm
 apply Finset.prod_bij (fun (j : {j:ι // j≠i}) _=>j.1)
 · intro j _;exact Finset.mem_erase.mpr ⟨j.2,_fU _⟩
 · intro j₁ _ j₂ _ h;exact _sE h
 · intro j hj;exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,_fU _,rfl⟩
 · intro j _;simp [_B,j.2]
omit [_nE ι] in
lemma k3 (i:ι) [_nE {j:ι // j≠i}]
   (α:ι→Fin (n+1)) :
   _E R ι n i (_a R ι n α) =
     algebraMap (_mP (Fin n) R) (_s (_mP (Fin n) R) {j:ι // j≠i} n)
       (Fin.cases 1 (fun r=>MvPolynomial.X r) (α i)) *
     _a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1):=by
 apply _sE
 change _B R ι n i (∏ j:ι,MvPolynomial.X (j,α j))=MvPolynomial.C (Fin.cases 1 (fun r=>MvPolynomial.X r) (α i)) *
   ∏ j : {j:ι // j≠i},MvPolynomial.X (j,α j.1)
 rw [map_prod,← Finset.mul_prod_erase Finset.univ _ (_fU i)];congr 1
 · simp only [_B,aeval_X]
   cases α i using Fin.cases with
   | zero=>simp
   | succ r=>simp
 · symm
   apply Finset.prod_bij (fun (j : {j:ι // j≠i}) _=>j.1)
   · intro j _;exact Finset.mem_erase.mpr ⟨j.2,_fU _⟩
   · intro j₁ _ j₂ _ h;exact _sE h
   · intro j hj;exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,_fU _,rfl⟩
   · intro j _;simp [_B,j.2]
lemma g3 (i:ι) [_nE {j:ι // j≠i}] :
   irrelevant (_b (_mP (Fin n) R) {j:ι // j≠i} n) ≤ HomogeneousIdeal.map (_E R ι n i) (irrelevant (_b R ι n)):=by
 apply i9;intro α';rw [← a1 R ι n i α'];exact Ideal.mem_map_of_mem _ (q5 R ι n _)
def _G (i:ι) [_nE {j:ι // j≠i}] :
   _L (_mP (Fin n) R) {j:ι // j≠i} n⟶_L R ι n :=
 Proj.map (_E R ι n i) (g3 R ι n i)
lemma x0 (i:ι) [_nE {j:ι // j≠i}]
   (α' : {j:ι // j≠i}→Fin (n+1)) :
   Function.Bijective
     (Away.map (_E R ι n i)
       (_a R ι n (_z ι n i α'))):=by
 let α:=_z ι n i α';let ψ:=_E R ι n i
 have hψα:ψ (_a R ι n α)=_a (_mP (Fin n) R) {j:ι // j≠i} n α':=a1 R ι n i α'
 let V₁:={p:ι × Fin (n+1) // p.2≠α p.1}
 let V₂:={q : {j:ι // j≠i} × Fin (n+1) // q.2≠α' q.1}
 let v:V₁ ≃ V₂ ⊕ Fin n :=
   { toFun:=fun ⟨(j,s),hs⟩ =>
       if hj:j=i then
         Sum.inr (Fin.pred s (by
           have h0:α j=0:=by rw [hj];exact o4 ι n i α'
           rwa [h0] at hs))
       else
         Sum.inl ⟨(⟨j,hj⟩,s),by dsimp only [α] at hs ⊢;rwa [s9 ι n i α' hj] at hs⟩
     invFun:=fun x =>
       match x with
       | Sum.inl ⟨(⟨j,hj⟩,s),hs⟩=>⟨(j,s),by dsimp only [α] at hs ⊢;rwa [s9 ι n i α' hj]⟩
       | Sum.inr r=>⟨(i,r.succ),by dsimp only [α];rw [o4];exact Fin.succ_ne_zero r⟩
     left_inv:=fun ⟨(j,s),hs⟩=>by
       by_cases hj:j=i
       · subst hj;simp [Fin.succ_pred]
       · simp [hj]
     right_inv:=fun x=>by
       cases x with
       | inl q =>
         rcases q with ⟨⟨⟨j,hj⟩,s⟩,hs⟩
         simp [hj]
       | inr r=>simp }
 let z:_mP V₁ R ≃ₐ[R] _mP V₂ (_mP (Fin n) R):=(MvPolynomial.renameEquiv R v).trans (MvPolynomial.sumAlgEquiv R V₂ (Fin n))
 suffices hgen:∀ (g:_s (_mP (Fin n) R) {j:ι // j≠i} n)
     (hg:ψ (_a R ι n α)=g)
     (φ:Away (_b R ι n) (_a R ι n α) →+*
       Away (_b (_mP (Fin n) R) {j:ι // j≠i} n) g),
     (∀ (m:ℕ) (P:_s R ι n) (hP:P∈_b R ι n (m•1)),φ (Away.mk (_b R ι n) (_f R ι n α) m P hP) =
       Away.mk (_b (_mP (Fin n) R) {j:ι // j≠i} n)
         (hg ▸ ψ.map_mem (_f R ι n α)) m (ψ P) (ψ.map_mem hP)) →
     g=_a (_mP (Fin n) R) {j:ι // j≠i} n α' →
     Function.Bijective φ by
   exact hgen (ψ (_a R ι n α)) rfl (Away.map ψ (_a R ι n α))
     (fun m P hP=>Away.map_mk ψ (_a R ι n α) (_f R ι n α) m P hP)
     hψα
 intro g hg φ hφ hg';subst hg'
 let w:=_t (_mP (Fin n) R) {j:ι // j≠i} n α'
 suffices hEq:(φ:_→_)=fun x=>w (z ((_t R ι n α).symm x)) by
   rw [hEq];exact w.bijective.comp (z.bijective.comp (_t R ι n α).symm.bijective)
 funext x
 obtain ⟨P,rfl⟩:=(_t R ι n α).surjective x
 rw [AlgEquiv.symm_apply_apply]
 let c:_mP V₁ R →+*
     Away (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_a (_mP (Fin n) R) {j:ι // j≠i} n α') :=
   φ.comp (_t R ι n α).toRingEquiv.toRingHom
 let f:_mP V₁ R →+*
     Away (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_a (_mP (Fin n) R) {j:ι // j≠i} n α') :=
   w.toRingEquiv.toRingHom.comp z.toRingEquiv.toRingHom
 have b:c=f:=by
   apply MvPolynomial.ringHom_ext
   · intro r
     change φ (_t R ι n α (MvPolynomial.C r))=w (z (MvPolynomial.C r))
     have u:z (MvPolynomial.C r)=MvPolynomial.C (MvPolynomial.C r):=by
       simp [z]
     rw [u]
     have y:w (MvPolynomial.C (MvPolynomial.C r)) =
         fromZeroRingHom (_b (_mP (Fin n) R) {j:ι // j≠i} n)
           (_sP (_a (_mP (Fin n) R) {j:ι // j≠i} n α'))
           (_i (_mP (Fin n) R) {j:ι // j≠i} n (MvPolynomial.C r)) :=
       w.commutes (MvPolynomial.C r)
     rw [y]
     have h0:_t R ι n α (MvPolynomial.C r) =
         Away.mk (_b R ι n) (_f R ι n α) 0
           (_i R ι n r).1 (_i R ι n r).2:=by
       have hc:_t R ι n α (MvPolynomial.C r) =
           fromZeroRingHom (_b R ι n)
             (_sP (_a R ι n α)) (_i R ι n r) :=
         (_t R ι n α).commutes r
       rw [hc,val_injective_iff,val_mk];change Localization.mk (_i R ι n r).1 1=Localization.mk (_i R ι n r).1 ⟨_a R ι n α ^ 0,_⟩;congr 1
     rw [h0,hφ 0 _ _,val_injective_iff,val_mk]
     change Localization.mk (ψ (_i R ι n r).1) ⟨_ ^ 0,_⟩ =
       Localization.mk (_i (_mP (Fin n) R) {j:ι // j≠i} n (MvPolynomial.C r)).1 1
     congr 1;apply _sE;change _B R ι n i (MvPolynomial.C r)=MvPolynomial.C (MvPolynomial.C r);simp [_B]
   · rintro ⟨⟨j,s⟩,hs⟩
     change φ (_t R ι n α (MvPolynomial.X ⟨(j,s),hs⟩))=w (z (MvPolynomial.X ⟨(j,s),hs⟩));rw [j3,_j,hφ 1 _ _]
     by_cases hj:j=i
     · subst hj
       have qc:s≠0:=by dsimp only [α] at hs;rwa [o4] at hs
       let r:=Fin.pred s qc;have qe:s=r.succ:=(Fin.succ_pred s qc).symm
       have u:z (MvPolynomial.X ⟨(j,s),hs⟩)=MvPolynomial.C (MvPolynomial.X r):=by
         simp [z,v,r]
       rw [u]
       have o:w (MvPolynomial.C (MvPolynomial.X r)) =
           fromZeroRingHom (_b (_mP (Fin n) R) {l:ι // l≠j} n)
             (_sP (_a (_mP (Fin n) R) {l:ι // l≠j} n α'))
             (_i (_mP (Fin n) R) {l:ι // l≠j} n (MvPolynomial.X r)) :=
         w.commutes (MvPolynomial.X r)
       rw [o,val_injective_iff,val_mk]
       change Localization.mk (ψ (_a R ι n (Function.update α j s)))
           ⟨_a (_mP (Fin n) R) {l:ι // l≠j} n α' ^ 1,_⟩ =
         Localization.mk (_i (_mP (Fin n) R) {l:ι // l≠j} n (MvPolynomial.X r)).1 1
       rw [mk_eq_mk_iff]
       refine r_iff_exists.mpr ⟨1,?_⟩
       simp only [Submonoid.coe_one,one_mul,pow_one];rw [k3];simp only [Function.update_self,qe,Fin.cases_succ]
       have qa:(fun l : {l:ι // l≠j}=>Function.update α j r.succ l.1)=α':=by
         ext l;simp [α,Function.update_of_ne l.2,s9 ι n j α' l.2]
       rw [qa];apply _sE
       change MvPolynomial.C (MvPolynomial.X r) *
           (_a (_mP (Fin n) R) {l:ι // l≠j} n α').1 =
         (_a (_mP (Fin n) R) {l:ι // l≠j} n α').1*MvPolynomial.C (MvPolynomial.X r)
       exact mul_comm _ _
     · have hs':s≠α' ⟨j,hj⟩:=by dsimp only [α] at hs;rwa [s9 ι n i α' hj] at hs
       have u:z (MvPolynomial.X ⟨(j,s),hs⟩)=MvPolynomial.X ⟨(⟨j,hj⟩,s),hs'⟩:=by
         simp [z,v,hj]
       rw [u,j3,_j,val_injective_iff,val_mk,val_mk,mk_eq_mk_iff]
       refine r_iff_exists.mpr ⟨1,?_⟩
       simp only [Submonoid.coe_one,one_mul,pow_one]
       have t:ψ (_a R ι n (Function.update α j s)) =
           _a (_mP (Fin n) R) {l:ι // l≠i} n (Function.update α' ⟨j,hj⟩ s):=by
         rw [k3]
         have qd:Function.update α j s i=0:=by
           rw [Function.update_of_ne (Ne.symm hj)];dsimp only [α];exact o4 ι n i α'
         rw [qd,Fin.cases_zero,map_one,one_mul];congr 1
         funext l
         by_cases hlj:l=⟨j,hj⟩
         · subst hlj;simp
         · have qb:l.1≠j:=fun h=>hlj (_sE h)
           simp [α,Function.update_of_ne qb,Function.update_of_ne hlj,s9 ι n i α' l.2]
       rw [t]
 exact _cG (fun m:_ →+* _=>m P) b
def _d (i:ι):(_L R ι n).Opens:=⨆ (α:ι→Fin (n+1)) (_:α i=0),Proj.basicOpen (_b R ι n) (_a R ι n α)
lemma l1 (i:ι) [_nE {j:ι // j≠i}]
   (α' : {j:ι // j≠i}→Fin (n+1)) :
   (_G R ι n i) ⁻¹ᵁ
       Proj.basicOpen (_b R ι n) (_a R ι n (_z ι n i α')) =
     Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):=by
 dsimp only [_G];rw [Proj.map_preimage_basicOpen,a1]
lemma g5 (i:ι) [_nE {j:ι // j≠i}]
   (α' : {j:ι // j≠i}→Fin (n+1)) :
   Proj.awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_E R ι n i (_a R ι n (_z ι n i α')))
       ((_E R ι n i).map_mem (_f R ι n _)) _zL ≫
     _G R ι n i =
   Spec.map (_oH (Away.map (_E R ι n i)
       (_a R ι n (_z ι n i α')))) ≫
     Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL :=
 Proj.awayι_comp_map (_E R ι n i) (g3 R ι n i)
   _zL (_a R ι n (_z ι n i α')) (_f R ι n _)
lemma g4 (i:ι) [_nE {j:ι // j≠i}]
   (α' : {j:ι // j≠i}→Fin (n+1)) :
   IsIso (Spec.map (_oH
     (Away.map (_E R ι n i)
       (_a R ι n (_z ι n i α'))))):=by
 have:IsIso (_oH
     (Away.map (_E R ι n i)
       (_a R ι n (_z ι n i α')))) :=
   (_iB _).mpr (x0 R ι n i α')
 infer_instance
lemma M9 (i:ι) [_nE {j:ι // j≠i}] :
   Set.range (_G R ι n i)=(_d R ι n i:Set (_L R ι n)):=by
 let f:=_G R ι n i;let ψ:=_E R ι n i;ext y;constructor
 · rintro ⟨x,rfl⟩
   have hx:x∈⨆ α',Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):=by
     rw [f0];trivial
   rw [_mS] at hx
   rcases hx with ⟨α',hxα'⟩
   rw [← l1 R ι n i α'] at hxα';change f x∈_d R ι n i;dsimp only [_d];rw [_mS]
   refine ⟨_z ι n i α',?_⟩
   rw [_mS];exact ⟨o4 ι n i α',hxα'⟩
 · intro hy
   change y∈_d R ι n i at hy;dsimp only [_d] at hy;rw [_mS] at hy
   rcases hy with ⟨α,hy⟩
   rw [_mS] at hy
   rcases hy with ⟨hαi,hyα⟩
   let α' : {j:ι // j≠i}→Fin (n+1):=fun j=>α j.1
   have hαeq:_z ι n i α'=α:=by
     funext j;by_cases hj:j=i
     · subst hj;rw [o4];exact hαi.symm
     · simp [_z,hj,α']
   rw [← hαeq] at hyα
   have w:y∈Set.range (Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL):=by
     have hr:=Proj.opensRange_awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL
     exact (SetLike.ext_iff.mp hr y).mpr hyα
   rcases w with ⟨z,rfl⟩
   have:=g4 R ι n i α'
   let s:=Spec.map (_oH
     (Away.map ψ (_a R ι n (_z ι n i α'))))
   refine ⟨Proj.awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (ψ (_a R ι n (_z ι n i α')))
       (ψ.map_mem (_f R ι n _)) _zL (inv s z),?_⟩
   have h1:f (Proj.awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (ψ (_a R ι n (_z ι n i α')))
       (ψ.map_mem (_f R ι n _)) _zL (inv s z)) =
       Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
         (_f R ι n _) _zL (s (inv s z)):=by
     change (Proj.awayι _ _ _ _≫f) (inv s z)=(s≫Proj.awayι _ _ _ _) (inv s z);rw [g5 R ι n i α']
   have h2:s (inv s z)=z:=by
     change (inv s≫s) z=z;rw [_iH];rfl
   rw [h1,h2]
lemma H1 (i:ι) [_nE {j:ι // j≠i}] :
   _fJ (_G R ι n i):=by
 let f:=_G R ι n i;let ψ:=_E R ι n i;intro x₁ x₂ h12
 have hx₁:x₁∈⨆ α',Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):=by
   rw [f0];trivial
 rw [_mS] at hx₁
 rcases hx₁ with ⟨α',hx₁⟩
 have hx₂:x₂∈Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):=by
   rw [← l1 R ι n i α'] at hx₁ ⊢;change f x₂∈Proj.basicOpen _ _;rw [← h12];exact hx₁
 have hr:=(Proj.opensRange_awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
   (ψ (_a R ι n (_z ι n i α'))) (ψ.map_mem (_f R ι n _)) _zL).trans
   (by rw [a1])
 obtain ⟨z₁,rfl⟩:=(SetLike.ext_iff.mp hr x₁).mpr hx₁
 obtain ⟨z₂,rfl⟩:=(SetLike.ext_iff.mp hr x₂).mpr hx₂
 have:=g4 R ι n i α'
 have hcomm:=g5 R ι n i α';have h1:=congrFun (_cG (fun m:_⟶_=>(m:_→_)) hcomm) z₁;have h2:=congrFun (_cG (fun m:_⟶_=>(m:_→_)) hcomm) z₂
 have h3:(Spec.map (_oH
     (Away.map ψ (_a R ι n (_z ι n i α')))) ≫
     Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL) z₁ =
     (Spec.map (_oH
     (Away.map ψ (_a R ι n (_z ι n i α')))) ≫
     Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL) z₂:=by
   rw [← h1,← h2];exact h12
 have w:_fJ (Spec.map (_oH
     (Away.map ψ (_a R ι n (_z ι n i α')))) ≫
     Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL) :=
   (PresheafedSpace.IsOpenImmersion.base_open (f:=(Spec.map (_oH
     (Away.map ψ (_a R ι n (_z ι n i α')))) ≫
     Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
       (_f R ι n _) _zL).toLRSHom.toHom)).injective
 rw [w h3]
lemma H0 (i:ι) [_nE {j:ι // j≠i}] :
   IsOpenMap (_G R ι n i):=by
 let f:=_G R ι n i;let ψ:=_E R ι n i;intro U hU
 have v:f '' U=⋃ α' : {j:ι // j≠i}→Fin (n+1),
     f '' (U ∩ (Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):Set _)):=by
   rw [← Set.image_iUnion];congr 1;ext x;simp only [Set.mem_iUnion,Set.mem_inter_iff];constructor
   · intro hxU
     have hx:x∈⨆ α',Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
         (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):=by
       rw [f0];trivial
     rw [_mS] at hx
     rcases hx with ⟨α',hxα'⟩
     exact ⟨α',hxU,hxα'⟩
   · rintro ⟨_,hxU,_⟩;exact hxU
 rw [v]
 refine isOpen_iUnion fun α'=>?_
 let gα:=Proj.awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
   (ψ (_a R ι n (_z ι n i α'))) (ψ.map_mem (_f R ι n _)) _zL
 have w:f '' (U ∩ (Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):Set _)) =
     (gα≫f) '' (gα ⁻¹' U):=by
   have hr:=(Proj.opensRange_awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (ψ (_a R ι n (_z ι n i α'))) (ψ.map_mem (_f R ι n _)) _zL).trans
     (by rw [a1])
   ext y;simp only [Set.mem_image,Set.mem_inter_iff,Set.mem_preimage];constructor
   · rintro ⟨x,⟨hxU,u⟩,rfl⟩
     obtain ⟨z,rfl⟩:=(SetLike.ext_iff.mp hr x).mpr u
     exact ⟨z,hxU,rfl⟩
   · rintro ⟨z,hz,rfl⟩
     exact ⟨gα z,⟨hz,(SetLike.ext_iff.mp hr (gα z)).mp ⟨z,rfl⟩⟩,rfl⟩
 rw [w,g5 R ι n i α']
 have:=g4 R ι n i α'
 exact (PresheafedSpace.IsOpenImmersion.base_open (f:=(Spec.map (_oH
   (Away.map ψ (_a R ι n (_z ι n i α')))) ≫
   Proj.awayι (_b R ι n) (_a R ι n (_z ι n i α'))
     (_f R ι n _) _zL).toLRSHom.toHom)).isOpenMap _ (hU.preimage gα.continuous)
lemma B2 (i:ι) [_nE {j:ι // j≠i}]
   (x:_L (_mP (Fin n) R) {j:ι // j≠i} n) :
   IsIso ((_G R ι n i).stalkMap x):=by
 let f:=_G R ι n i;let ψ:=_E R ι n i
 have hx:x∈⨆ α',Proj.basicOpen (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (_a (_mP (Fin n) R) {j:ι // j≠i} n α'):=by
   rw [f0];trivial
 rw [_mS] at hx
 rcases hx with ⟨α',hxα'⟩
 let gα:=Proj.awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
   (ψ (_a R ι n (_z ι n i α'))) (ψ.map_mem (_f R ι n _)) _zL
 have hr:=(Proj.opensRange_awayι (_b (_mP (Fin n) R) {j:ι // j≠i} n)
   (ψ (_a R ι n (_z ι n i α'))) (ψ.map_mem (_f R ι n _)) _zL).trans
   (by rw [a1])
 obtain ⟨z,rfl⟩:=(SetLike.ext_iff.mp hr x).mpr hxα'
 have:=g4 R ι n i α'
 have w:_iO (gα≫f):=by
   rw [g5 R ι n i α'];infer_instance
 have v:IsIso (f.stalkMap (gα z)≫gα.stalkMap z):=by
   have h:IsIso ((gα≫f).stalkMap z):=inferInstance;rwa [Scheme.Hom.stalkMap_comp] at h
 exact IsIso.of_isIso_comp_right (f.stalkMap (gα z)) (gα.stalkMap z)
instance W8 (i:ι) [_nE {j:ι // j≠i}] :
   _iO (_G R ι n i):=by
 have w:Topology.IsOpenEmbedding (_G R ι n i) :=
   Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
     (_G R ι n i).continuous
     (H1 R ι n i)
     (H0 R ι n i)
 have:∀ x,IsIso ((_G R ι n i).toLRSHom.stalkMap x):=B2 R ι n i
 exact LocallyRingedSpace.IsOpenImmersion.of_stalk_iso (_G R ι n i).toLRSHom w
lemma g6 (i:ι) [_nE {j:ι // j≠i}] :
   (_G R ι n i).opensRange=_d R ι n i:=by
 ext y;exact Set.ext_iff.mp (M9 R ι n i) y
lemma I5 {A B σ τ:Type u} [_cR A] [_cR B]
   [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
   {𝒜:ℕ→σ} {ℬ:ℕ→τ} [GradedRing 𝒜] [GradedRing ℬ]
   (f:𝒜 →+*ᵍ ℬ)
   (hf:irrelevant ℬ ≤ HomogeneousIdeal.map f (irrelevant 𝒜)) :
   let f₀:𝒜 0 →+* ℬ 0 :=
     { toFun:=fun x=>⟨f x.1,f.map_mem x.2⟩
       map_one':=_sE (map_one f)
       map_mul':=fun x y=>_sE (map_mul f x.1 y.1)
       map_zero':=_sE (map_zero f)
       map_add':=fun x y=>_sE (map_add f x.1 y.1) }
   Proj.map f hf≫toSpecZero 𝒜=toSpecZero ℬ≫Spec.map (_oH f₀):=by
 intro f₀;apply (Proj.mapAffineOpenCover f hf).cover.hom_ext;intro j;let k:Σ d:ℕ+,𝒜 d:=j
 have hEq:Proj.awayι ℬ (f (k.2:A)) (f.map_mem k.2.2) (PNat.pos k.1)≫(Proj.map f hf≫toSpecZero 𝒜) =
     Proj.awayι ℬ (f (k.2:A)) (f.map_mem k.2.2) (PNat.pos k.1)≫(toSpecZero ℬ≫Spec.map (_oH f₀)):=by
   rw [← _cA,Proj.awayι_comp_map f hf (PNat.pos k.1) (k.2:A) k.2.2,
     _cA,Proj.awayι_toSpecZero,← _cA,Proj.awayι_toSpecZero,
     ← _sMc,← _sMc]
   congr 1;apply CommRingCat.hom_ext;apply RingHom.ext;intro x;simp only [_cH,RingHom.comp_apply,CommRingCat.hom_ofHom]
   have w:fromZeroRingHom 𝒜 (_sP (k.2:A)) x=Away.mk 𝒜 k.2.2 0 x.1 (by simp [x.2]):=by
     rw [val_injective_iff,val_mk];change Localization.mk x.1 1=Localization.mk x.1 ⟨(k.2:A) ^ 0,_⟩;congr 1;exact _sE (pow_zero _).symm
   rw [w,Away.map_mk f (k.2:A) k.2.2,val_injective_iff,val_mk];change Localization.mk (f x.1) ⟨(f (k.2:A)) ^ 0,_⟩=Localization.mk (f x.1) 1;congr 1;exact _sE (pow_zero _)
 exact hEq
lemma I9 {S:Type u} [_cR S] (φ:R →+* S) :
   a2 ι n φ≫_V R ι n =
     _V S ι n≫Spec.map (_oH φ):=by
 simp only [a2,_V,← _cA];rw [I5];simp only [_cA,← _sMc];congr 2;apply CommRingCat.hom_ext;apply RingHom.ext;intro r;simp only [_cH,RingHom.comp_apply,CommRingCat.hom_ofHom];apply _sE;apply _sE;change MvPolynomial.map φ (MvPolynomial.C r)=MvPolynomial.C (φ r);exact MvPolynomial.map_C φ r
lemma f9 (i:ι) [_nE {j:ι // j≠i}] :
   _G R ι n i≫_V R ι n =
     _V (_mP (Fin n) R) {j:ι // j≠i} n≫Spec.map (_oH MvPolynomial.C):=by
 simp only [_G,_V,← _cA];rw [I5];simp only [_cA,← _sMc];congr 2;apply CommRingCat.hom_ext;apply RingHom.ext;intro r;simp only [_cH,RingHom.comp_apply,CommRingCat.hom_ofHom];apply _sE;apply _sE;change _B R ι n i (MvPolynomial.C r)=MvPolynomial.C (MvPolynomial.C r);simp [_B]
end SegrePatch
end N1
namespace N2
open N0 N1
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section Helpers
def _5 {R S:Type u} [_cR R] [_cR S]
   (h:Spec (_cO R)⟶Spec (_cO S)):S →+* R :=
 ((_gS (_cO S)).inv≫h.appTop≫(_gS (_cO R)).hom).hom
lemma h8 {R S:Type u} [_cR R] [_cR S]
   (h:Spec (_cO R)⟶Spec (_cO S)) :
   Spec.map (_oH (_5 h))=h:=by
 have w:=Scheme.isoSpec_hom_naturality h;rw [Scheme.isoSpec_Spec_hom,Scheme.isoSpec_Spec_hom] at w
 have h1:_oH (_5 h) =
     (_gS (_cO S)).inv≫h.appTop≫(_gS (_cO R)).hom:=rfl
 rw [h1,_sMc,_sMc];rw [w,_cA,← _sMc,Iso.inv_hom_id,Spec.map_id,_cC]
lemma o8 {R S:Type u} [_cR R] [_cR S] (φ:S →+* R) :
   _5 (Spec.map (_oH φ))=φ:=by
 unfold _5
 have z:=Scheme.ΓSpecIso_naturality (_oH φ)
 have w:(_gS (_cO S)).inv≫(Spec.map (_oH φ)).appTop≫(_gS (_cO R)).hom =
     _oH φ:=by
   rw [z,Iso.inv_hom_id_assoc]
 rw [w];rfl
lemma Y6 {R:Type u} [_cR R] :
   _5 (𝟙 (Spec (_cO R)))=RingHom.id R:=by
 have h:Spec.map (_oH (RingHom.id R))=𝟙 (Spec (_cO R)):=by
   change Spec.map (𝟙 (_cO R))=𝟙 _;exact Spec.map_id _
 rw [← h,o8]
lemma M4 {R S T:Type u} [_cR R] [_cR S] [_cR T]
   (h₁:Spec (_cO R)⟶Spec (_cO S))
   (h₂:Spec (_cO S)⟶Spec (_cO T)) :
   _5 (h₁≫h₂)=(_5 h₁).comp (_5 h₂):=by
 have h:Spec.map (_oH (_5 (h₁≫h₂)))=Spec.map (_oH ((_5 h₁).comp (_5 h₂))):=by
   rw [h8];change h₁≫h₂=Spec.map (_oH (_5 h₂)≫_oH (_5 h₁));rw [_sMc,h8,h8]
 have h':=_cG _5 h;simpa only [o8] using h'
lemma j2 {R S:Type u} [_cR R] [_cR S]
   (φ:S →+* R) (hφ:Function.Surjective φ) :
   IsClosedImmersion (Spec.map (_oH φ)):=by
 refine IsClosedImmersion.of_surjective_of_isAffine _ ?_
 have hΓ:(Spec.map (_oH φ)).appTop=((_gS _).hom≫_oH φ)≫(_gS _).inv:=by
   rw [← Scheme.ΓSpecIso_naturality,_cA,Iso.hom_inv_id,_cC]
 rw [hΓ];have h1:Function.Surjective (_gS (_cO S)).hom.hom:=((_iB _).mp inferInstance).2;have h2:Function.Surjective (_gS (_cO R)).inv.hom:=((_iB _).mp inferInstance).2;exact h2.comp (hφ.comp h1)
lemma b1 {X Y:Scheme.{u}} (f:X⟶Y)
   [_iO f] (hsurj:Function.Surjective f):IsIso f:=by
 let e:X≅Y:=isoOfRangeEq f (𝟙 Y) (by
   rw [hsurj.range_eq];exact (Set.range_id (α:=Y)).symm)
 have he:e.hom=f:=by
   have h:=_iF f (𝟙 Y) (by
     rw [hsurj.range_eq];exact (Set.range_id (α:=Y)).symm)
   simpa using h
 rw [← he];infer_instance
def _q {X:Scheme.{u}} {U V:X.Opens} (h:U=V) :
   U.toScheme≅V.toScheme :=
 isoOfRangeEq U.ι V.ι (by rw [_sI,_sI,h])
lemma _x {X:Scheme.{u}} {U V:X.Opens} (h:U=V) :
   (_q h).hom≫V.ι=U.ι :=
 _iF _ _ _
lemma g7 {R:Type u} [_cR R] {q:Ideal R} (hq:q.IsPrimary) :
   q.radical.IsPrime:=by
 refine ⟨fun htop=>hq.1 ?_,fun {a b} hab=>?_⟩
 · have h1:(1:R)∈q.radical:=htop ▸ Submodule.mem_top
   rcases h1 with ⟨n,hn⟩
   rw [one_pow] at hn;exact Ideal.eq_top_of_isUnit_mem q hn isUnit_one
 · rcases hab with ⟨k,hk⟩
   rw [mul_pow] at hk
   rcases hq.2 hk with hb | ⟨m,hm⟩
   · exact Or.inr ⟨k,hb⟩
   · refine Or.inl ⟨k*m,?_⟩
     rw [pow_mul];have h1:(a ^ k) ^ m•(1:R)∈q:=hm (Submodule.smul_mem_pointwise_smul (1:R) ((a ^ k) ^ m) (⊤ : Ideal R) Submodule.mem_top);simpa using h1
lemma j4 {C:Type*} [Category C]
   {X₁ Y₁ Y₂ S:C} {f₁:X₁⟶S} {g₂:Y₂⟶S}
   (u:Y₁⟶Y₂) [HasPullback f₁ (u≫g₂)] [HasPullback f₁ g₂] :
   IsPullback
     (pullback.map f₁ (u≫g₂) f₁ g₂ (𝟙 X₁) u (𝟙 S) (by simp) (by simp))
     (_pS f₁ (u≫g₂)) (_pS f₁ g₂) u:=by
 refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback f₁ g₂)
 · have w:pullback.map f₁ (u≫g₂) f₁ g₂ (𝟙 X₁) u (𝟙 S) (by simp) (by simp) ≫
       _pF f₁ g₂=_pF f₁ (u≫g₂):=by
     dsimp [pullback.map];rw [_pL,_cC]
   rw [w];exact IsPullback.of_hasPullback f₁ (u≫g₂)
 · dsimp [pullback.map];exact _pR _ _ _
lemma q6 {C:Type*} [Category C]
   {X₁ X₂ Y₂ S:C} {f₂:X₂⟶S} {g₂:Y₂⟶S}
   (u:X₁⟶X₂) [HasPullback (u≫f₂) g₂] [HasPullback f₂ g₂] :
   IsPullback
     (pullback.map (u≫f₂) g₂ f₂ g₂ u (𝟙 Y₂) (𝟙 S) (by simp) (by simp))
     (_pF (u≫f₂) g₂) (_pF f₂ g₂) u:=by
 refine IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback f₂ g₂).flip
 · have w:pullback.map (u≫f₂) g₂ f₂ g₂ u (𝟙 Y₂) (𝟙 S) (by simp) (by simp) ≫
       _pS f₂ g₂=_pS (u≫f₂) g₂:=by
     dsimp [pullback.map];rw [_pR,_cC]
   rw [w];exact (IsPullback.of_hasPullback (u≫f₂) g₂).flip
 · dsimp [pullback.map];exact _pL _ _ _
lemma u6 {U V A S:Scheme.{u}}
   (e:U⟶A) (π:V⟶A) (qA:A⟶S) [_iS qA] :
   IsClosedImmersion (pullback.lift (_pF e π) (_pS e π)
     (by rw [← _cA,← _cA,pullback.condition]) :
     pullback e π⟶pullback (e≫qA) (π≫qA)):=by
 let h:pullback e π⟶pullback (e≫qA) (π≫qA) :=
   pullback.lift (_pF e π) (_pS e π)
     (by rw [← _cA,← _cA,pullback.condition])
 let m:pullback (e≫qA) (π≫qA)⟶pullback qA qA:=pullback.map (e≫qA) (π≫qA) qA qA e π (𝟙 S) (by simp) (by simp)
 have v:IsPullback h (_pF e π≫e) m (pullback.diagonal qA):=by
   refine ⟨⟨?_⟩,⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
   · apply pullback.hom_ext
     · dsimp [h,m,pullback.map]
       rw [_cA,_pL,← _cA,_pL,
         _cA,pullback.diagonal_fst,_cC]
     · dsimp [h,m,pullback.map]
       rw [_cA,_pR,← _cA,_pR,
         _cA,pullback.diagonal_snd,_cC,pullback.condition]
   · intro s
     refine pullback.lift (s.fst≫_pF (e≫qA) (π≫qA))
       (s.fst≫_pS (e≫qA) (π≫qA)) ?_
     have h1:s.fst≫_pF (e≫qA) (π≫qA)≫e=s.snd:=by
       have hc:s.fst≫m≫_pF qA qA=s.snd≫pullback.diagonal qA≫_pF qA qA:=by
         rw [← _cA,← _cA,s.condition]
       have w:m≫_pF qA qA=_pF (e≫qA) (π≫qA)≫e:=by
         dsimp [m,pullback.map];exact _pL _ _ _
       rw [w,pullback.diagonal_fst,_cC] at hc;exact hc
     have h2:s.fst≫_pS (e≫qA) (π≫qA)≫π=s.snd:=by
       have hc:s.fst≫m≫_pS qA qA=s.snd≫pullback.diagonal qA≫_pS qA qA:=by
         rw [← _cA,← _cA,s.condition]
       have z:m≫_pS qA qA=_pS (e≫qA) (π≫qA)≫π:=by
         dsimp [m,pullback.map];exact _pR _ _ _
       rw [z,pullback.diagonal_snd,_cC] at hc;exact hc
     rw [_cA,h1,_cA,h2]
   · intro s
     have y:h≫_pF (e≫qA) (π≫qA)=_pF e π:=_pL _ _ _;have t:h≫_pS (e≫qA) (π≫qA)=_pS e π:=_pR _ _ _;apply pullback.hom_ext
     · rw [_cA,y];exact _pL _ _ _
     · rw [_cA,t];exact _pR _ _ _
   · intro s
     have hc:s.fst≫m≫_pF qA qA=s.snd≫pullback.diagonal qA≫_pF qA qA:=by
       rw [← _cA,← _cA,s.condition]
     have w:m≫_pF qA qA=_pF (e≫qA) (π≫qA)≫e:=by
       dsimp [m,pullback.map];exact _pL _ _ _
     rw [w,pullback.diagonal_fst,_cC] at hc;rw [← _cA,_pL,_cA,hc]
   · intro s k hk₁ _
     apply pullback.hom_ext
     · rw [_pL,← hk₁,_cA];dsimp [h];rw [_pL]
     · rw [_pR,← hk₁,_cA];dsimp [h];rw [_pR]
 exact of_isPullback v.flip inferInstance
lemma t4 {G T:Scheme.{u}} (f:G⟶T) [_qC f] (O:T.Opens) :
   (f.imageι ∣_ O).ker=(f ∣_ O).ker:=by
 have:_qC f.imageι:=inferInstance
 apply Scheme.IdealSheafData.ext
 funext V
 rw [Scheme.ker_morphismRestrict_ideal f.imageι O V,Scheme.ker_morphismRestrict_ideal f O V];change (f.ker.subschemeι.ker.ideal _)=f.ker.ideal _;rw [Scheme.IdealSheafData.ker_subschemeι]
lemma l2 {I:Type u} (F:I→Scheme.{u}) {T P:Scheme.{u}}
   (f:(∐ F)⟶T) [_qC f] (O:T.Opens)
   (κ:P⟶O.toScheme) [IsClosedImmersion κ]
   (hfactor:∀ idx:I,Disjoint (Set.range (Sigma.ι F idx≫f)) (O:Set T)∨∃ τ:F idx⟶P,τ≫κ≫O.ι=Sigma.ι F idx≫f) :
   κ.ker ≤ (f ∣_ O).ker:=by
 have:_qC (f ∣_ O):=inferInstance
 rw [Scheme.IdealSheafData.le_def];intro V x hx;rw [Scheme.Hom.ker_apply (f ∣_ O) V,RingHom.mem_ker]
 refine TopCat.Presheaf.section_ext ((f ⁻¹ᵁ O).toScheme).sheaf ((f ∣_ O) ⁻¹ᵁ V.1) _ _ fun y hy=>?_
 change ((f ⁻¹ᵁ O).toScheme).presheaf.germ ((f ∣_ O) ⁻¹ᵁ V.1) y hy ((f ∣_ O).app V.1 x)=((f ⁻¹ᵁ O).toScheme).presheaf.germ ((f ∣_ O) ⁻¹ᵁ V.1) y hy 0;rw [map_zero];let idx:I:=(sigmaOpenCover F).idx y.1
 have qc:y.1∈Set.range (Sigma.ι F idx):=by
   have h:=(sigmaOpenCover F).covers y.1
   erw [sigmaOpenCover_f] at h
   exact h
 rcases qc with ⟨(z:F idx),hz⟩
 have qg:f (Sigma.ι F idx z)∈(O:Set T):=by rw [hz];exact y.2
 rcases hfactor idx with hdisj | ⟨τ,hτ⟩
 · exact absurd qg (Set.disjoint_left.mp hdisj ⟨z,rfl⟩)
 · have p:Set.range (Sigma.ι F idx)⊆Set.range (f ⁻¹ᵁ O).ι:=by
     rw [_sI];rintro _ ⟨w,rfl⟩;change f (Sigma.ι F idx w)∈(O:Set T)
     have hw:f (Sigma.ι F idx w)=O.ι (κ (τ w)):=by
       change (Sigma.ι F idx≫f) w=(τ≫κ≫O.ι) w;rw [hτ]
     rw [hw,← _sI];exact ⟨_,rfl⟩
   let u:F idx⟶(f ⁻¹ᵁ O).toScheme :=
     _oL (f ⁻¹ᵁ O).ι (Sigma.ι F idx) p
   have hu_ι:u≫(f ⁻¹ᵁ O).ι=Sigma.ι F idx:=_oF _ _ _
   have:_iO u:=by
     have:_iO (u≫(f ⁻¹ᵁ O).ι):=by rw [hu_ι];infer_instance
     exact IsOpenImmersion.of_comp u (f ⁻¹ᵁ O).ι
   have o:u≫(f ∣_ O)=τ≫κ:=by
     have:Mono O.ι:=inferInstance
     apply (_cM O.ι).mp;rw [_cA,_mR,← _cA,hu_ι,_cA,hτ]
   have qe:u z=y:=by
     apply _sE;change (u≫(f ⁻¹ᵁ O).ι) z=y.1;rw [hu_ι];exact hz
   have v:IsIso (u.stalkMap z):=inferInstance;have hinj:_fJ (u.stalkMap z).hom:=((_iB _).mp v).1
   have qb:u z∈(f ∣_ O) ⁻¹ᵁ V.1:=by rw [qe];exact hy
   have b:((f ⁻¹ᵁ O).toScheme).presheaf.germ ((f ∣_ O) ⁻¹ᵁ V.1) (u z) qb ((f ∣_ O).app V.1 x)=0:=by
     apply hinj;rw [map_zero];have qf:z∈(u≫(f ∣_ O)) ⁻¹ᵁ V.1:=qb
     have qa:(u.stalkMap z) (((f ⁻¹ᵁ O).toScheme).presheaf.germ ((f ∣_ O) ⁻¹ᵁ V.1) (u z) qb ((f ∣_ O).app V.1 x))=(F idx).presheaf.germ ((u≫(f ∣_ O)) ⁻¹ᵁ V.1) z qf ((u≫(f ∣_ O)).app V.1 x):=by
       have qd:=Scheme.Hom.germ_stalkMap u ((f ∣_ O) ⁻¹ᵁ V.1) z qb
       have h1:=_cG (fun m:Γ((f ⁻¹ᵁ O).toScheme,(f ∣_ O) ⁻¹ᵁ V.1)⟶(F idx).presheaf.stalk z =>
         m ((f ∣_ O).app V.1 x)) qd
       have happ:(u≫(f ∣_ O)).app V.1 x=u.app ((f ∣_ O) ⁻¹ᵁ V.1) ((f ∣_ O).app V.1 x):=by
         rw [_sC];rfl
       rw [happ];exact h1
     rw [qa]
     have j:κ.app V.1 x=0:=by
       rw [Scheme.Hom.ker_apply κ V,RingHom.mem_ker] at hx;exact hx
     have t:(u≫(f ∣_ O)).app V.1 x=0:=by
       rw [o,_sC];change τ.app (κ ⁻¹ᵁ V.1) (κ.app V.1 x)=0;rw [j,map_zero]
     rw [t,map_zero]
   have c:∀ (y':(f ⁻¹ᵁ O).toScheme) (hy':y'∈(f ∣_ O) ⁻¹ᵁ V.1),u z=y'→((f ⁻¹ᵁ O).toScheme).presheaf.germ ((f ∣_ O) ⁻¹ᵁ V.1) y' hy' ((f ∣_ O).app V.1 x)=0:=by
     rintro _ hy' rfl;exact b
   exact c y hy qe
end Helpers
section CoverExtraction
structure i8 (k:Type u) [Field k] (X:Scheme.{u})
   (f:X⟶Spec (_cO k)) where
 m:ℕ
 hm:2 ≤ m
 n:ℕ
 hn:1 ≤ n
 U:Fin m→X.affineOpens
 hU_cov:(⨆ i:Fin m,(U i:X.Opens))=⊤
 hU_ne:∀ i:Fin m,((U i:X.Opens):Set X).Nonempty
 e:∀ i:Fin m,(U i:X.Opens).toScheme⟶Spec (_cO (_mP (Fin n) k))
 he_cl:∀ i:Fin m,IsClosedImmersion (e i)
 he_comp:∀ i:Fin m,e i≫Spec.map (_oH MvPolynomial.C)=(U i:X.Opens).ι≫f
 hNoeth:∀ i:Fin m,IsNoetherianRing Γ(X,(U i:X.Opens))
lemma y5 (k:Type u) [Field k] (X:Scheme.{u})
   (f:X⟶Spec (_cO k)) [LocallyOfFiniteType f] [_qC f] [_nE X] :
   IsAffine X∨_nE (i8 k X f):=by
 classical
 have b:IsCompact (Set.univ:Set X):=by
   have qe:IsCompact (Set.univ:Set (Spec (_cO k))):=isCompact_univ;simpa using QuasiCompact.isCompact_preimage (f:=f) Set.univ isOpen_univ qe
 let 𝒰:=X.affineCover
 have qd:(Set.univ:Set X)⊆⋃ j:𝒰.I₀,((𝒰.f j).opensRange:Set X):=by
   intro x _;rw [Set.mem_iUnion];exact ⟨𝒰.idx x,𝒰.covers x⟩
 obtain ⟨t,ht⟩:=b.elim_finite_subcover (fun j=>((𝒰.f j).opensRange:Set X))
   (fun j=>((𝒰.f j).opensRange).isOpen) qd
 let t':Finset 𝒰.I₀:=t.filter (fun j=>((𝒰.f j).opensRange:Set X).Nonempty)
 have o:(Set.univ:Set X)⊆⋃ j∈t',((𝒰.f j).opensRange:Set X):=by
   intro x _;have hx:=ht (Set.mem_univ x);simp only [Set.mem_iUnion] at hx ⊢
   rcases hx with ⟨j,hj,qp⟩
   exact ⟨j,Finset.mem_filter.mpr ⟨hj,⟨x,qp⟩⟩,qp⟩
 by_cases htop:∃ j∈t',(𝒰.f j).opensRange=⊤
 · left
   rcases htop with ⟨j,_,qm⟩
   have p:IsAffineOpen ((𝒰.f j).opensRange):=isAffineOpen_opensRange (𝒰.f j);rw [qm] at p
   have:IsAffine ((⊤ : X.Opens).toScheme):=p
   exact IsAffine.of_isIso (Scheme.topIso X).inv
 · right
   push Not at htop
   have qk:2 ≤ t'.card:=by
     by_contra hlt
     have qq:t'.card ≤ 1:=by omega
     rcases Nat.le_one_iff_eq_zero_or_eq_one.mp qq with h0 | h1
     · have hempty:t'=∅:=Finset.card_eq_zero.mp h0
       obtain ⟨x₀⟩:=‹_nE X›
       have hx:=o (Set.mem_univ x₀);simp [hempty] at hx
     · obtain ⟨j₀,hj₀eq⟩:=Finset.card_eq_one.mp h1
       have hj₀mem:j₀∈t':=hj₀eq ▸ Finset.mem_singleton_self j₀;apply htop j₀ hj₀mem;apply le_antisymm le_top;intro x _;have hx:=o (Set.mem_univ x);simp [hj₀eq] at hx;exact hx
   let m:=t'.card;let w:Fin m ≃ t':=(Fintype.equivFinOfCardEq (Fintype.card_coe t')).symm
   let U:Fin m→X.affineOpens:=fun i =>
     ⟨(𝒰.f (w i).1).opensRange,isAffineOpen_opensRange (𝒰.f (w i).1)⟩
   have hU_cov:(⨆ i:Fin m,(U i:X.Opens))=⊤:=by
     apply le_antisymm le_top;intro x _;rw [_mS];have hx:=o (Set.mem_univ x);simp only [Set.mem_iUnion] at hx
     rcases hx with ⟨j,hj,qp⟩
     refine ⟨w.symm ⟨j,hj⟩,?_⟩
     change x∈(𝒰.f (w (w.symm ⟨j,hj⟩)).1).opensRange;rw [Equiv.apply_symm_apply];exact qp
   have hU_ne:∀ i:Fin m,((U i:X.Opens):Set X).Nonempty:=fun i =>
     (Finset.mem_filter.mp (w i).2).2
   have qi:∀ i:Fin m,
       ∃ (Sgen:Finset Γ((U i:X.Opens).toScheme,⊤)),
         let φk:k →+* Γ((U i:X.Opens).toScheme,⊤):=((_gS (_cO k)).inv≫((U i:X.Opens).ι≫f).appTop).hom
         @Algebra.adjoin k Γ((U i:X.Opens).toScheme,⊤) _ _ φk.toAlgebra (Sgen:Set _)=⊤:=by
     intro i
     have:IsAffine ((U i:X.Opens).toScheme):=(U i).2
     let fi:(U i:X.Opens).toScheme⟶Spec (_cO k):=(U i:X.Opens).ι≫f
     have:LocallyOfFiniteType fi:=inferInstance
     let φk:k →+* Γ((U i:X.Opens).toScheme,⊤):=((_gS (_cO k)).inv≫fi.appTop).hom
     let:Algebra k Γ((U i:X.Opens).toScheme,⊤):=φk.toAlgebra
     have qe:LocallyOfFiniteType (Spec.map fi.appTop):=by
       have qs:=Scheme.isoSpec_hom_naturality fi;have h2:LocallyOfFiniteType (((U i:X.Opens).toScheme).isoSpec.inv≫fi≫(Spec (_cO k)).isoSpec.hom):=inferInstance
       have hEq:Spec.map fi.appTop=((U i:X.Opens).toScheme).isoSpec.inv≫fi≫(Spec (_cO k)).isoSpec.hom:=by
         rw [← qs,Iso.inv_hom_id_assoc]
       rw [hEq];exact h2
     have qo:RingHom.FiniteType fi.appTop.hom:=(HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp qe
     have qj:RingHom.FiniteType (_gS (_cO k)).inv.hom :=
       (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mp
         (inferInstance:LocallyOfFiniteType (Spec.map (_gS (_cO k)).inv))
     have qh:RingHom.FiniteType φk:=RingHom.FiniteType.comp qo qj;exact (RingHom.finiteType_algebraMap.mp qh).out
   choose Sgen hSgen using qi
   let n:=max 1 (Finset.univ.sup (fun i:Fin m=>(Sgen i).card));have hn:1 ≤ n:=le_max_left _ _
   have qg:∀ i:Fin m,(Sgen i).card ≤ n:=fun i =>
     (Finset.le_sup (f:=fun j:Fin m=>(Sgen j).card) (_fU i)).trans (le_max_right _ _)
   let v:∀ i:Fin m,Fin n→Γ((U i:X.Opens).toScheme,⊤):=fun i r =>
     if h:r.1 < (Sgen i).card then
       ((Fintype.equivFinOfCardEq (Fintype.card_coe (Sgen i))).symm ⟨r.1,h⟩).1
     else 0
   let ψ:∀ i:Fin m,_mP (Fin n) k →+* Γ((U i:X.Opens).toScheme,⊤):=fun i =>
     let φk:k →+* Γ((U i:X.Opens).toScheme,⊤):=((_gS (_cO k)).inv≫((U i:X.Opens).ι≫f).appTop).hom
     letI:Algebra k Γ((U i:X.Opens).toScheme,⊤):=φk.toAlgebra
     (MvPolynomial.aeval (v i)).toRingHom
   have hψ_surj:∀ i:Fin m,Function.Surjective (ψ i):=by
     intro i;let φk:k →+* Γ((U i:X.Opens).toScheme,⊤):=((_gS (_cO k)).inv≫((U i:X.Opens).ι≫f).appTop).hom
     let:Algebra k Γ((U i:X.Opens).toScheme,⊤):=φk.toAlgebra
     change Function.Surjective (MvPolynomial.aeval (v i));rw [← AlgHom.range_eq_top,eq_top_iff,← hSgen i,Algebra.adjoin_le_iff];intro r hr;let qb:=Fintype.equivFinOfCardEq (Fintype.card_coe (Sgen i)) ⟨r,hr⟩;let ql:Fin n:=⟨qb.1,lt_of_lt_of_le qb.2 (qg i)⟩
     refine ⟨MvPolynomial.X ql,?_⟩
     change MvPolynomial.aeval (v i) (MvPolynomial.X ql)=r;rw [aeval_X];dsimp only [v,ql];rw [dif_pos qb.2];have hk:(⟨qb.1,qb.2⟩:Fin (Sgen i).card)=qb:=rfl;rw [hk,Equiv.symm_apply_apply]
   let z:∀ i:Fin m,IsAffine ((U i:X.Opens).toScheme):=fun i=>(U i).2;let e:∀ i:Fin m,(U i:X.Opens).toScheme⟶Spec (_cO (_mP (Fin n) k)):=fun i=>(@Scheme.isoSpec _ (z i)).hom≫Spec.map (_oH (ψ i))
   have he_cl:∀ i:Fin m,IsClosedImmersion (e i):=fun i=>by
     have:IsAffine ((U i:X.Opens).toScheme):=z i
     have qf:IsClosedImmersion (Spec.map (_oH (ψ i))):=j2 (ψ i) (hψ_surj i)
     exact @IsClosedImmersion.comp _ _ _ (@Scheme.isoSpec _ (z i)).hom
       (Spec.map (_oH (ψ i))) inferInstance qf
   have he_comp:∀ i:Fin m,e i≫Spec.map (_oH MvPolynomial.C)=(U i:X.Opens).ι≫f:=by
     intro i
     have:IsAffine ((U i:X.Opens).toScheme):=z i
     have hψc:_oH MvPolynomial.C≫_oH (ψ i)=(_gS (_cO k)).inv≫((U i:X.Opens).ι≫f).appTop:=by
       apply CommRingCat.hom_ext;apply RingHom.ext;intro c;simp only [_cH,RingHom.comp_apply,CommRingCat.hom_ofHom,ψ];let φk:k →+* Γ((U i:X.Opens).toScheme,⊤):=((_gS (_cO k)).inv≫((U i:X.Opens).ι≫f).appTop).hom
       let:Algebra k Γ((U i:X.Opens).toScheme,⊤):=φk.toAlgebra
       exact MvPolynomial.aeval_C (v i) c
     have qt:Spec.map (_oH (ψ i))≫Spec.map (_oH MvPolynomial.C)=Spec.map ((U i:X.Opens).ι≫f).appTop≫Spec.map (_gS (_cO k)).inv:=by
       rw [← _sMc,hψc,_sMc]
     have qn:e i≫Spec.map (_oH MvPolynomial.C) =
         (@Scheme.isoSpec _ (z i)).hom≫(Spec.map ((U i:X.Opens).ι≫f).appTop≫Spec.map (_gS (_cO k)).inv):=by
       dsimp only [e];exact (_cA _ _ _).trans (_cG ((@Scheme.isoSpec _ (z i)).hom≫·) qt)
     refine qn.trans ?_
     rw [← _cA];have qr:=@Scheme.isoSpec_hom_naturality _ _ (z i) _ ((U i:X.Opens).ι≫f);rw [qr,_cA,Scheme.isoSpec_Spec_hom,← _sMc,Iso.inv_hom_id,Spec.map_id,_cC]
   have hNoeth:∀ i:Fin m,IsNoetherianRing Γ(X,(U i:X.Opens)):=fun i=>by
     let qc:Spec (_cO Γ(X,(U i:X.Opens))) ≅
         Spec (_cO Γ((U i:X.Opens).toScheme,⊤)) :=
       (U i).2.isoSpec.symm.trans (@Scheme.isoSpec _ (z i))
     have qa:Function.Surjective (_5 qc.hom):=by
       intro y
       refine ⟨_5 qc.inv y,?_⟩
       have h1:(_5 qc.hom).comp (_5 qc.inv)=RingHom.id _:=by
         rw [← M4,qc.hom_inv_id,Y6]
       exact RingHom.congr_fun h1 y
     have:IsNoetherianRing (_mP (Fin n) k):=MvPolynomial.isNoetherianRing
     exact isNoetherianRing_of_surjective _ _ ((_5 qc.hom).comp (ψ i))
       (qa.comp (hψ_surj i))
   exact ⟨⟨m,qk,n,hn,U,hU_cov,hU_ne,e,he_cl,he_comp,hNoeth⟩⟩
end CoverExtraction
section GraphConstruction
variable {k:Type u} [Field k] {X:Scheme.{u}} {f:X⟶Spec (_cO k)}
variable (D:i8 k X f)
instance _aC:_nE (Fin D.m):=⟨⟨0,by have:=D.hm;omega⟩⟩
instance Z1 (i:Fin D.m):_nE {j:Fin D.m // j≠i}:=by
 by_cases h:i.1=0
 · refine ⟨⟨⟨1,by have:=D.hm;omega⟩,fun heq=>?_⟩⟩
   have h1:=_cG Fin.val heq;dsimp at h1;omega
 · refine ⟨⟨⟨0,by have:=D.hm;omega⟩,fun heq=>?_⟩⟩
   have h0:=_cG Fin.val heq;dsimp at h0;omega
abbrev W:Scheme.{u}:=_L k (Fin D.m) D.n
abbrev pW:W D⟶Spec (_cO k):=_V k (Fin D.m) D.n
abbrev V9 (i:Fin D.m):Scheme.{u} :=
 _L (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n
abbrev ιW (i:Fin D.m):V9 D i⟶W D :=
 _G k (Fin D.m) D.n i
abbrev πW (i:Fin D.m) :
   V9 D i⟶Spec (_cO (_mP (Fin D.n) k)) :=
 _V (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n
def v4:(W D).Opens:=⨆ i:Fin D.m,_d k (Fin D.m) D.n i
def y7 (i:Fin D.m) :
   V9 D i≅(_d k (Fin D.m) D.n i).toScheme :=
 isoOfRangeEq (ιW D i) (_d k (Fin D.m) D.n i).ι (by
   have h:=_cG (fun O:(W D).Opens=>(O:Set (W D))) (g6 k (Fin D.m) D.n i);simpa [Scheme.Hom.opensRange,_sI] using h)
lemma F8 (i:Fin D.m) :
   (y7 D i).hom≫(_d k (Fin D.m) D.n i).ι=ιW D i :=
 _iF _ _ _
structure _ao (D:i8 k X f) where
 l:Fin D.m
 q:Ideal Γ(X,(D.U l).1)
 hq:q.IsPrimary
 g:Γ(X,(D.U l).1)
 hg_basic:∀ i:Fin D.m,
   (D.U l).2.fromSpec ⟨q.radical,g7 hq⟩∈(D.U i).1→X.basicOpen g ≤ (D.U i).1
 B:Type u
 instRing:_cR B
 φ:Γ(X,(D.U l).1) →+* B
 hker:RingHom.ker φ=q
 hunit:IsUnit (φ g)
instance _az (P:_ao D):_cR P.B:=P.instRing
section SinglePiece
variable {D}
variable (P:_ao D)
def S8:PrimeSpectrum Γ(X,(D.U P.l).1):=⟨P.q.radical,g7 P.hq⟩
def e2:X:=(D.U P.l).2.fromSpec (S8 P)
def f4:Spec (_cO P.B)⟶X:=Spec.map (_oH P.φ)≫(D.U P.l).2.fromSpec
lemma C1 :
   Set.range (f4 P)⊆(X.basicOpen P.g:Set X):=by
 let w:IsAffineOpen (D.U P.l).1:=(D.U P.l).2;rintro _ ⟨Q,rfl⟩;rw [← w.fromSpec_image_basicOpen P.g]
 refine ⟨Spec.map (_oH P.φ) Q,?_,rfl⟩
 change P.φ P.g ∉ Q.asIdeal;intro hmem;exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q.asIdeal hmem P.hunit)
lemma O3 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   Set.range (f4 P)⊆((D.U i).1:Set X) :=
 (C1 P).trans (P.hg_basic i hi)
lemma R6 (i:Fin D.m) (hi:e2 P ∉ (D.U i).1) :
   Disjoint (Set.range (f4 P)) ((D.U i).1:Set X):=by
 rw [Set.disjoint_left];rintro _ ⟨Q,rfl⟩ hmem
 have hle:S8 P ≤ Spec.map (_oH P.φ) Q:=by
   intro a ⟨n,hn⟩
   have v:P.q ≤ Ideal.comap P.φ Q.asIdeal:=by
     intro x hx;change P.φ x∈Q.asIdeal
     have h0:P.φ x=0:=by rw [← RingHom.mem_ker,P.hker];exact hx
     rw [h0];exact Ideal.zero_mem _
   exact Q.isPrime.mem_of_pow_mem n (by
     change (P.φ a) ^ n∈Q.asIdeal;rw [← map_pow];exact v hn)
 have z:S8 P ⤳ Spec.map (_oH P.φ) Q:=(PrimeSpectrum.le_iff_specializes _ _).mp hle;have w:e2 P ⤳ f4 P Q:=z.map (D.U P.l).2.fromSpec.continuous;have u:IsClosed (((D.U i).1:Set X)ᶜ):=(D.U i).1.isOpen.isClosed_compl;exact w.mem_closed u hi hmem
def w3 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   Spec (_cO P.B)⟶(D.U i).1.toScheme :=
 _oL (D.U i).1.ι (f4 P) (by
   rw [_sI];exact O3 P i hi)
lemma F6 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   w3 P i hi≫(D.U i).1.ι=f4 P :=
 _oF _ _ _
def b0:Fin D.m→Fin (D.n+1) :=
 fun i =>
   haveI:=Classical.propDecidable (e2 P∈(D.U i).1)
   if e2 P∈(D.U i).1 then 0 else ⟨1,by have:=D.hn;omega⟩
def f5 (i:Fin D.m):Fin (D.n+1)→P.B:=haveI:=Classical.propDecidable (e2 P∈(D.U i).1)
 if hi:e2 P∈(D.U i).1 then
   Fin.cases 1 (fun r=>_5 (w3 P i hi≫D.e i) (MvPolynomial.X r))
 else
   fun s=>if s=⟨1,by have:=D.hn;omega⟩ then 1 else 0
lemma F7 (i:Fin D.m):f5 P i (b0 P i)=1:=by
 classical
 dsimp only [f5,b0]
 split_ifs with h <;> simp
def q2:Spec (_cO P.B)⟶W D:=letI:Algebra k P.B:=(_5 (f4 P≫f)).toAlgebra
 Spec.map (_oH (f8 k (Fin D.m) D.n (b0 P) (f5 P)).toRingHom) ≫
   Proj.awayι (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n (b0 P))
     (_f k (Fin D.m) D.n _) _zL
lemma M6:q2 P≫pW D=f4 P≫f:=by
 let:Algebra k P.B:=(_5 (f4 P≫f)).toAlgebra
 dsimp only [q2,pW,_V];rw [_cA,← _cA (Proj.awayι _ _ _ _),Proj.awayι_toSpecZero,← _sMc,← _sMc]
 conv_rhs=>rw [← h8 (f4 P≫f)]
 congr 1;apply CommRingCat.hom_ext;apply RingHom.ext;intro c;simp only [_cH,RingHom.comp_apply,CommRingCat.hom_ofHom]
 have h1:fromZeroRingHom (_b k (Fin D.m) D.n)
     (_sP (_a k (Fin D.m) D.n (b0 P)))
     (_i k (Fin D.m) D.n c) =
     @algebraMap k (Away (_b k (Fin D.m) D.n)
       (_a k (Fin D.m) D.n (b0 P))) _ _
       (R0 k (Fin D.m) D.n (b0 P)) c:=rfl
 have h2:=(f8 k (Fin D.m) D.n (b0 P) (f5 P)).commutes c;have h3:(algebraMap k P.B) c=_5 (f4 P≫f) c:=rfl
 simpa only [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,RingEquiv.toRingHom_eq_coe] using
   ((_cG (f8 k (Fin D.m) D.n (b0 P) (f5 P)) h1).trans h2).trans h3
lemma H4 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   Set.range (q2 P)⊆(_d k (Fin D.m) D.n i:Set (W D)):=by
 rintro _ ⟨Q,rfl⟩;change q2 P Q∈_d k (Fin D.m) D.n i;dsimp only [_d];rw [_mS]
 refine ⟨b0 P,?_⟩
 rw [_mS]
 refine ⟨by classical simp [b0,hi],?_⟩
 have hr:=Proj.opensRange_awayι (_b k (Fin D.m) D.n)
   (_a k (Fin D.m) D.n (b0 P)) (_f k (Fin D.m) D.n _) _zL
 exact (SetLike.ext_iff.mp hr _).mp ⟨_,rfl⟩
lemma O4 (i:Fin D.m) (hi:e2 P ∉ (D.U i).1) :
   Disjoint (Set.range (q2 P)) (_d k (Fin D.m) D.n i:Set (W D)):=by
 let:Algebra k P.B:=(_5 (f4 P≫f)).toAlgebra
 rw [Set.disjoint_left];rintro _ ⟨Q,rfl⟩ hmem;change q2 P Q∈_d k (Fin D.m) D.n i at hmem;dsimp only [_d] at hmem;rw [_mS] at hmem
 rcases hmem with ⟨β,hmem⟩
 rw [_mS] at hmem
 rcases hmem with ⟨hβi,hmemβ⟩
 have hpre:=Proj.awayι_preimage_basicOpen (_b k (Fin D.m) D.n)
   (_f k (Fin D.m) D.n (b0 P)) _zL
   (_f k (Fin D.m) D.n β) _zL
 have v:Away.isLocalizationElem
     (_f k (Fin D.m) D.n (b0 P))
     (_f k (Fin D.m) D.n β) =
     _j k (Fin D.m) D.n (b0 P) β:=by
   rw [val_injective_iff,e4]
   change Localization.mk (_a k (Fin D.m) D.n β ^ 1)
     ⟨_a k (Fin D.m) D.n (b0 P) ^ 1,_⟩ =
     Localization.mk (_a k (Fin D.m) D.n β) ⟨_a k (Fin D.m) D.n (b0 P),_⟩
   congr 1
   · exact pow_one _
   · exact _sE (pow_one _)
 rw [v] at hpre
 have w:Spec.map (_oH
     (f8 k (Fin D.m) D.n (b0 P) (f5 P)).toRingHom) Q ∈
     PrimeSpectrum.basicOpen (_j k (Fin D.m) D.n (b0 P) β):=by
   rw [← hpre];exact hmemβ
 change f8 k (Fin D.m) D.n (b0 P) (f5 P)
     (_j k (Fin D.m) D.n (b0 P) β) ∉ Q.asIdeal at w
 rw [G5 k (Fin D.m) D.n (b0 P) (f5 P)
   (F7 P) β] at w
 have u:f5 P i (β i)=0:=by
   classical
   dsimp only [f5];rw [dif_neg hi,hβi]
   have hne:(0:Fin (D.n+1))≠⟨1,by have:=D.hn;omega⟩:=by
     intro h;have:=_cG Fin.val h;simp at this
   rw [if_neg hne]
 have z:(∏ j:Fin D.m,f5 P j (β j))=0:=Finset.prod_eq_zero (_fU i) u;rw [z] at w;exact w (Ideal.zero_mem _)
def i3 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   Spec (_cO P.B)⟶V9 D i :=
 _oL (ιW D i) (q2 P) (by
   have hr:=_cG (fun O:(W D).Opens=>(O:Set (W D)))
     (g6 k (Fin D.m) D.n i)
   change Set.range (q2 P)⊆((ιW D i).opensRange:Set (W D));rw [hr];exact H4 P i hi)
lemma n6 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   i3 P i hi≫ιW D i=q2 P :=
 _oF _ _ _
lemma H2 (i:Fin D.m) (α' : {j:Fin D.m // j≠i}→Fin (D.n+1))
   (r:Fin D.n) :
   Away.map (_E k (Fin D.m) D.n i)
       (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α'))
       (_j k (Fin D.m) D.n (_z (Fin D.m) D.n i α')
         (Function.update (_z (Fin D.m) D.n i α') i r.succ)) =
     fromZeroRingHom
       (_b (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n)
       (_sP (_E k (Fin D.m) D.n i
         (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α'))))
       (_i (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n (MvPolynomial.X r)):=by
 let ψ:=_E k (Fin D.m) D.n i;dsimp only [_j];rw [Away.map_mk ψ _ (_f k (Fin D.m) D.n _) 1 _ _];rw [val_injective_iff,val_mk]
 change Localization.mk (ψ (_a k (Fin D.m) D.n
     (Function.update (_z (Fin D.m) D.n i α') i r.succ)))
     ⟨ψ (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α')) ^ 1,_⟩ =
   Localization.mk (_i (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n
     (MvPolynomial.X r)).1 1
 rw [mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨1,?_⟩
 simp only [Submonoid.coe_one,one_mul,pow_one,ψ];rw [k3,a1];simp only [Function.update_self,Fin.cases_succ]
 have w:(fun l : {l:Fin D.m // l≠i} =>
     Function.update (_z (Fin D.m) D.n i α') i r.succ l.1)=α':=by
   funext l;simp [Function.update_of_ne l.2,s9 (Fin D.m) D.n i α' l.2]
 rw [w];apply _sE
 change MvPolynomial.C (MvPolynomial.X r) *
     (_a (_mP (Fin D.n) k) {l:Fin D.m // l≠i} D.n α').1 =
   (_a (_mP (Fin D.n) k) {l:Fin D.m // l≠i} D.n α').1*MvPolynomial.C (MvPolynomial.X r)
 exact mul_comm _ _
lemma B9 {R B:Type u} [_cR R] [_cR B]
   {ι:Type} [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   {x:_s R ι n} (hx:x∈_b R ι n 1)
   (φ:Away (_b R ι n) x →+* B) (p:R) :
   _5 (Spec.map (_oH φ)≫Proj.awayι (_b R ι n) x hx _zL ≫
     _V R ι n) p =
     φ (fromZeroRingHom (_b R ι n) (_sP x)
       (_i R ι n p)):=by
 dsimp only [_V];rw [← _cA (Proj.awayι _ _ _ _),Proj.awayι_toSpecZero,← _sMc,← _sMc]
 have h:∀ (g:_cO R⟶_cO B),
     _5 (Spec.map g) p=g p:=fun g=>by
   have hg:g=_oH g.hom:=rfl;rw [hg,o8];rfl
 rw [h];rfl
lemma O5 (i:Fin D.m) (hi:e2 P∈(D.U i).1)
   (r:Fin D.n) :
   _5 (i3 P i hi≫πW D i) (MvPolynomial.X r) =
     _5 (w3 P i hi≫D.e i) (MvPolynomial.X r):=by
 let:Algebra k P.B:=(_5 (f4 P≫f)).toAlgebra
 let α' : {j:Fin D.m // j≠i}→Fin (D.n+1):=fun j=>b0 P j.1
 have hαeq:_z (Fin D.m) D.n i α'=b0 P:=by
   funext j
   by_cases hj:j=i
   · subst hj;classical simp [_z,b0,hi]
   · simp [_z,hj,α']
 let ψ:=_E k (Fin D.m) D.n i;let w:=Away.map ψ (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α'));have c:Function.Bijective w:=x0 k (Fin D.m) D.n i α';let z:=RingEquiv.ofBijective w c
 let p:Away (_b (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n)
     (ψ (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α'))) →+*
     Away (_b k (Fin D.m) D.n)
       (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α')) :=
   { toFun:=z.symm
     map_one':=map_one z.symm
     map_mul':=map_mul z.symm
     map_zero':=map_zero z.symm
     map_add':=map_add z.symm }
 let φ_W:=(f8 k (Fin D.m) D.n (_z (Fin D.m) D.n i α') (f5 P)).toRingHom;let φ_Wi:=φ_W.comp p
 let o:=Proj.awayι (_b k (Fin D.m) D.n)
   (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α'))
   (_f k (Fin D.m) D.n _) _zL
 let y:=Proj.awayι (_b (_mP (Fin D.n) k) {j:Fin D.m // j≠i} D.n)
   (ψ (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α')))
   (ψ.map_mem (_f k (Fin D.m) D.n _)) _zL
 have v:y≫ιW D i=Spec.map (_oH w)≫o :=
   Proj.awayι_comp_map ψ (g3 k (Fin D.m) D.n i) _zL
     (_a k (Fin D.m) D.n (_z (Fin D.m) D.n i α')) (_f k (Fin D.m) D.n _)
 have u:q2 P=Spec.map (_oH φ_W)≫o:=by
   have m:∀ (α β:Fin D.m→Fin (D.n+1)),α=β →
       Spec.map (_oH (f8 k (Fin D.m) D.n β (f5 P)).toRingHom) ≫
         Proj.awayι (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n β)
           (_f k (Fin D.m) D.n β) _zL =
       Spec.map (_oH (f8 k (Fin D.m) D.n α (f5 P)).toRingHom) ≫
         Proj.awayι (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)
           (_f k (Fin D.m) D.n α) _zL:=by
     intro α β h;subst h;rfl
   exact m _ _ hαeq
 have hfactor:i3 P i hi=Spec.map (_oH φ_Wi)≫y:=by
   have:Mono (ιW D i):=inferInstance
   apply (_cM (ιW D i)).mp;rw [n6,u,_cA,v,← _cA,← _sMc];congr 2;apply CommRingCat.hom_ext;apply RingHom.ext;intro x;simp only [_cH,RingHom.comp_apply,CommRingCat.hom_ofHom,φ_Wi];exact _cG φ_W (z.symm_apply_apply x).symm
 rw [hfactor,_cA];dsimp only [y,πW]
 refine (B9 D.n (ψ.map_mem (_f k (Fin D.m) D.n _)) φ_Wi (MvPolynomial.X r)).trans ?_
 refine (_cG φ_Wi (H2 i α' r).symm).trans ?_
 dsimp only [φ_Wi,RingHom.comp_apply]
 have t:p (w (_j k (Fin D.m) D.n
     (_z (Fin D.m) D.n i α')
     (Function.update (_z (Fin D.m) D.n i α') i r.succ))) =
     _j k (Fin D.m) D.n (_z (Fin D.m) D.n i α')
       (Function.update (_z (Fin D.m) D.n i α') i r.succ):=by
   exact z.symm_apply_apply (_j k (Fin D.m) D.n
     (_z (Fin D.m) D.n i α')
     (Function.update (_z (Fin D.m) D.n i α') i r.succ))
 rw [t]
 change f8 k (Fin D.m) D.n (_z (Fin D.m) D.n i α') (f5 P)
     (_j k (Fin D.m) D.n (_z (Fin D.m) D.n i α')
       (Function.update (_z (Fin D.m) D.n i α') i r.succ))=_
 rw [G5 k (Fin D.m) D.n _ _ (fun j=>by rw [hαeq];exact F7 P j)]
 rw [Finset.prod_eq_single i]
 · simp only [Function.update_self]
   classical
   dsimp only [f5];rw [dif_pos hi,Fin.cases_succ]
 · intro j _ hj
   rw [Function.update_of_ne hj,hαeq];exact F7 P j
 · intro h;exact absurd (_fU i) h
lemma C8 (i:Fin D.m) (hi:e2 P∈(D.U i).1) :
   i3 P i hi≫πW D i=w3 P i hi≫D.e i:=by
 rw [← h8 (i3 P i hi≫πW D i),← h8 (w3 P i hi≫D.e i)];congr 2;apply MvPolynomial.ringHom_ext
 · intro c
   have h1:(i3 P i hi≫πW D i)≫Spec.map (_oH MvPolynomial.C)=f4 P≫f:=by
     rw [_cA,← f9 k (Fin D.m) D.n i,← _cA,n6,M6]
   have h2:(w3 P i hi≫D.e i)≫Spec.map (_oH MvPolynomial.C)=f4 P≫f:=by
     rw [_cA,D.he_comp i,← _cA,F6]
   have h12:=_cG (fun m=>_5 m c) (h1.trans h2.symm);simpa only [M4,RingHom.comp_apply,o8] using h12
 · intro r
   exact O5 P i hi r
def m2:Spec (_cO P.B)⟶pullback f (pW D):=pullback.lift (f4 P) (q2 P) (M6 P).symm
end SinglePiece
lemma t2 (l:Fin D.m) (q:Ideal Γ(X,(D.U l).1)) (hq:q.IsPrimary) :
   ∃ g:Γ(X,(D.U l).1),g ∉ q.radical ∧
     ∀ i:Fin D.m,(D.U l).2.fromSpec ⟨q.radical,g7 hq⟩∈(D.U i).1→X.basicOpen g ≤ (D.U i).1:=by
 classical
 let p:IsAffineOpen (D.U l).1:=(D.U l).2;let ξ':PrimeSpectrum Γ(X,(D.U l).1):=⟨q.radical,g7 hq⟩;let ξ:X:=p.fromSpec ξ';have hξ_mem:ξ∈(D.U l).1:=(SetLike.ext_iff.mp p.opensRange_fromSpec ξ).mp ⟨ξ',rfl⟩;let v:Set X:=((D.U l).1:Set X) ∩ ⋂ (i:Fin D.m) (_:ξ∈(D.U i).1),((D.U i).1:Set X)
 have u:IsOpen v:=by
   refine (D.U l).1.isOpen.inter (isOpen_iInter_of_finite fun i=>?_)
   by_cases hi:ξ∈(D.U i).1
   · simpa [hi] using (D.U i).1.isOpen
   · simp [hi]
 have hξ_O:ξ∈v:=⟨hξ_mem,by simp⟩
 have w:IsOpen (p.fromSpec ⁻¹' v):=u.preimage p.fromSpec.continuous;have t:=PrimeSpectrum.isTopologicalBasis_basic_opens (R:=Γ(X,(D.U l).1))
 obtain ⟨V,⟨g,rfl⟩,hg_mem,hVsub⟩:=t.isOpen_iff.mp w ξ' hξ_O
 refine ⟨g,hg_mem,fun i hi y hy=>?_⟩
 have hy':y∈(p.fromSpec ''ᵁ PrimeSpectrum.basicOpen g:Set X):=by
   rw [p.fromSpec_image_basicOpen g];exact hy
 rcases hy' with ⟨z,hz,rfl⟩
 have j:p.fromSpec z∈v:=hVsub hz;have o:=Set.mem_iInter.mp j.2 i;exact (Set.mem_iInter.mp o hi)
def _aK (l:Fin D.m) (q:Ideal Γ(X,(D.U l).1)) (hq:q.IsPrimary) :
   _ao D :=
 let g:=Classical.choose (t2 D l q hq);let B:=_lAy (_iQ q g);let φ:Γ(X,(D.U l).1) →+* B:=(algebraMap (Γ(X,(D.U l).1) ⧸ q) B).comp (_iQ q)
 { l:=l
   q:=q
   hq:=hq
   g:=g
   hg_basic:=(Classical.choose_spec (t2 D l q hq)).2
   B:=B
   instRing:=inferInstance
   φ:=φ
   hker:=by
     have w:=Classical.choose_spec (t2 D l q hq);ext x;simp only [RingHom.mem_ker,φ,RingHom.comp_apply];have hinj:=x2 hq w.1;constructor
     · intro h0
       exact eq_zero_iff_mem.mp (hinj (by rw [map_zero];exact h0))
     · intro hx
       rw [eq_zero_iff_mem.mpr hx,map_zero]
   hunit:=IsLocalization.Away.algebraMap_isUnit (_iQ q g) }
def k9 (l:Fin D.m) :
   Σ r:ℕ,{ q:Fin r→Ideal Γ(X,(D.U l).1) // (∀ s,(q s).IsPrimary)∧(⨅ s,q s)=⊥ }:=by
 haveI:=D.hNoeth l
 haveI:Nontrivial Γ(X,(D.U l).1):=by
   obtain ⟨x,hx⟩:=D.hU_ne l
   let Q:PrimeSpectrum Γ(X,(D.U l).1):=(D.U l).2.isoSpec.hom ⟨x,hx⟩
   exact ⟨⟨0,1,fun h=>Q.isPrime.ne_top
     (Ideal.eq_top_of_isUnit_mem Q.asIdeal (h ▸ Ideal.zero_mem _) isUnit_one)⟩⟩
 have w:=B8 (A:=Γ(X,(D.U l).1));let r:=Classical.choose w;have hr:=Classical.choose_spec w;exact ⟨r,Classical.choose hr,Classical.choose_spec hr⟩
def w5:Type u:=ULift.{u} (Σ l:Fin D.m,Fin (k9 D l).1)
instance _ar:Fintype (w5 D) :=
 inferInstanceAs (Fintype (ULift.{u} (Σ l:Fin D.m,Fin (k9 D l).1)))
def z8 (idx:w5 D):_ao D :=
 _aK D idx.down.1 ((k9 D idx.down.1).2.1 idx.down.2)
   ((k9 D idx.down.1).2.2.1 idx.down.2)
abbrev _aJ:Scheme.{u}:=∐ (fun idx:w5 D=>Spec (_cO (z8 D idx).B))
instance W2:IsAffine (_aJ D):=instIsAffineSigmaObjScheme _
def k1:_aJ D⟶pullback f (pW D):=Sigma.desc (fun idx=>m2 (z8 D idx))
instance p4 [_iS f]:_qC (k1 D):=by
 have:QuasiSeparated (_pF f (pW D)≫f):=inferInstance
 have:IsAffine (_aJ D):=W2 D
 have:_qC (k1 D≫_pF f (pW D)≫f):=inferInstance
 exact QuasiCompact.of_comp (k1 D) (_pF f (pW D)≫f)
abbrev Z:Scheme.{u}:=(k1 D).image
abbrev p6:Z D⟶pullback f (pW D):=(k1 D).imageι
def qZ:Z D⟶X:=p6 D≫_pF f (pW D)
def pZ:Z D⟶W D:=p6 D≫_pS f (pW D)
instance _aG:IsProper (qZ D):=by
 dsimp only [qZ]
 have:IsProper (_pF f (pW D)):=of_isPullback (IsPullback.of_hasPullback f (pW D)).flip inferInstance
 exact comp_mem _ _ _ inferInstance inferInstance
instance _aw [_qC f] [_iS f]:_qC (pZ D):=by
 dsimp only [pZ]
 have:_qC (_pS f (pW D)):=of_isPullback (IsPullback.of_hasPullback f (pW D)) inferInstance
 exact comp_mem _ _ _ inferInstance inferInstance
lemma J5 (P:_ao D) (x:Γ(X,(D.U P.l).1))
   (h0:(f4 P).app (D.U P.l).1 x=0):x∈P.q:=by
 let j:IsAffineOpen (D.U P.l).1:=(D.U P.l).2
 have v:(j.fromSpec.app (D.U P.l).1≫(Spec.map (_oH P.φ)).app (j.fromSpec ⁻¹ᵁ (D.U P.l).1)) x=0:=by
   rw [f4,_sC] at h0;exact h0
 rw [j.fromSpec_app_self] at v
 have w:j.fromSpec ⁻¹ᵁ (D.U P.l).1=⊤:=by
   ext z;exact ⟨fun _=>trivial,fun _=>(SetLike.ext_iff.mp j.opensRange_fromSpec _).mp ⟨z,rfl⟩⟩
 have y:=(Spec.map (_oH P.φ)).naturality (_eH w).op
 have u:IsIso ((Spec (_cO P.B)).presheaf.map
     ((Opens.map (Spec.map (_oH P.φ)).base).map
       (_eH w).op.unop).op):=inferInstance
 have hinj:=((_iB _).mp u).1
 have h:((_gS (_cO Γ(X,(D.U P.l).1))).inv≫(Spec.map (_oH P.φ)).app ⊤) x=0:=by
   apply hinj;rw [map_zero];rw [_cA] at v
   have p:(Spec Γ(X,(D.U P.l).1)).presheaf.map (_eH w).op≫(Spec.map (_oH P.φ)).app (j.fromSpec ⁻¹ᵁ (D.U P.l).1)=(Spec.map (_oH P.φ)).app ⊤ ≫
       (Spec (_cO P.B)).presheaf.map
         ((Opens.map (Spec.map (_oH P.φ)).base).map
           (_eH w).op.unop).op:=y
   rw [p,← _cA] at v;exact v
 have o:((_gS (_cO Γ(X,(D.U P.l).1))).inv≫(Spec.map (_oH P.φ)).appTop) x=0:=h
 have hφx:P.φ x=0:=by
   have hcomm:=Scheme.ΓSpecIso_naturality (_oH P.φ)
   have h1:((_gS (_cO Γ(X,(D.U P.l).1))).inv≫(Spec.map (_oH P.φ)).appTop)≫(_gS (_cO P.B)).hom =
       _oH P.φ:=by
     rw [_cA,hcomm,Iso.inv_hom_id_assoc]
   have h2:(_oH P.φ) x =
       (_gS (_cO P.B)).hom
         (((_gS (_cO Γ(X,(D.U P.l).1))).inv≫(Spec.map (_oH P.φ)).appTop) x):=by
     exact _cG (fun m=>m x) h1.symm
   change (_oH P.φ) x=0;rw [h2,o,map_zero]
 have t:x∈RingHom.ker P.φ:=hφx;rwa [P.hker] at t
lemma o9 [_iS f] :
   IsSchemeTheoreticallyDominant (qZ D):=by
 rw [isSchemeTheoreticallyDominant_iff]
 have hker:(qZ D).ker=(k1 D≫_pF f (pW D)).ker:=by
   dsimp only [qZ,p6];rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.ker_subschemeι,← Scheme.Hom.ker_comp]
 rw [hker];let gX:_aJ D⟶X:=k1 D≫_pF f (pW D)
 have:_qC gX:=by
   have:_qC (k1 D):=p4 D
   have:_qC (_pF f (pW D)):=of_isPullback (IsPullback.of_hasPullback f (pW D)).flip inferInstance
   exact comp_mem _ _ _ inferInstance inferInstance
 apply Scheme.IdealSheafData.ext_of_iSup_eq_top D.U D.hU_cov;intro l;rw [Scheme.Hom.ker_apply gX (D.U l),Scheme.IdealSheafData.ideal_bot];simp only [Pi.bot_apply,eq_bot_iff];intro x hx;rw [Ideal.mem_bot];have v:=(k9 D l).2.2.2
 have w:x∈⨅ s:Fin (k9 D l).1,(k9 D l).2.1 s:=by
   rw [Ideal.mem_iInf];intro s;let idx:w5 D:=ULift.up ⟨l,s⟩;let P:=z8 D idx
   have z:Sigma.ι (fun j:w5 D=>Spec (_cO (z8 D j).B)) idx≫gX=f4 P:=by
     dsimp only [gX,k1];rw [← _cA,Sigma.ι_desc];dsimp only [m2];exact _pL _ _ _
   have h0:(f4 P).app (D.U l).1 x=0:=by
     rw [← z,_sC];have u:gX.app (D.U l).1 x=0:=hx
     change (Sigma.ι (fun j:w5 D=>Spec (_cO (z8 D j).B)) idx).app
         (gX ⁻¹ᵁ (D.U l).1) (gX.app (D.U l).1 x)=0
     rw [u,map_zero]
   exact J5 D P x h0
 rwa [v,Ideal.mem_bot] at w
abbrev j8 (i:Fin D.m):Scheme.{u}:=pullback (D.e i) (πW D i)
def _Y (i:Fin D.m) :
   j8 D i⟶pullback ((D.U i).1.ι≫f) (pW D) :=
 pullback.lift (_pF (D.e i) (πW D i))
   (_pS (D.e i) (πW D i)≫ιW D i)
   (by
     rw [_cA (_pS _ _),f9 k (Fin D.m) D.n i];rw [← _cA (_pS _ _),← pullback.condition,_cA,D.he_comp i])
lemma g1 (i:Fin D.m) :
   IsClosedImmersion (_Y D i):=by
 let κ:=_Y D i;let qA:Spec (_cO (_mP (Fin D.n) k))⟶Spec (_cO k):=Spec.map (_oH MvPolynomial.C)
 have:_iS qA:=IsSeparated.of_isAffineHom qA
 let κ₁:j8 D i⟶pullback (D.e i≫qA) (πW D i≫qA) :=
   pullback.lift (_pF (D.e i) (πW D i)) (_pS (D.e i) (πW D i))
     (by rw [← _cA,← _cA,pullback.condition])
 have:IsClosedImmersion κ₁:=u6 (D.e i) (πW D i) qA
 let w:pullback (D.e i≫qA) (πW D i≫qA)≅pullback ((D.U i).1.ι≫f) (ιW D i≫pW D):=pullback.congrHom (D.he_comp i) (f9 k (Fin D.m) D.n i).symm
 let κ₂:pullback ((D.U i).1.ι≫f) (ιW D i≫pW D)⟶pullback ((D.U i).1.ι≫f) (pW D) :=
   pullback.map ((D.U i).1.ι≫f) (ιW D i≫pW D) ((D.U i).1.ι≫f) (pW D)
     (𝟙 _) (ιW D i) (𝟙 _) (by simp) (by simp)
 have hpb_κ₂:IsPullback κ₂ (_pS _ _) (_pS _ _) (ιW D i):=j4 (ιW D i)
 have:_iO κ₂:=of_isPullback hpb_κ₂.flip inferInstance
 have hfac:κ=κ₁≫w.hom≫κ₂:=by
   have hκf:κ≫_pF _ _=_pF (D.e i) (πW D i):=_pL _ _ _;have hκs:κ≫_pS _ _=_pS (D.e i) (πW D i)≫ιW D i:=_pR _ _ _;have j:κ₁≫_pF _ _=_pF (D.e i) (πW D i):=_pL _ _ _;have y:κ₁≫_pS _ _=_pS (D.e i) (πW D i):=_pR _ _ _
   have o:w.hom≫_pF _ _=_pF _ _:=by
     dsimp [w,pullback.congrHom];rw [_pL,_cC]
   have u:w.hom≫_pS _ _=_pS _ _:=by
     dsimp [w,pullback.congrHom];rw [_pR,_cC]
   have t:κ₂≫_pF _ _=_pF _ _:=by
     dsimp [κ₂,pullback.map];rw [_pL,_cC]
   have v:κ₂≫_pS _ _=_pS _ _≫ιW D i:=by
     dsimp [κ₂,pullback.map];exact _pR _ _ _
   apply pullback.hom_ext
   · rw [hκf,_cA,_cA,t,o,j]
   · rw [hκs,_cA,_cA,v,← _cA w.hom,u,← _cA κ₁,y]
 have:IsPreimmersion κ:=by
   rw [hfac]
   have:IsPreimmersion (w.hom≫κ₂):=IsPreimmersion.comp _ _
   exact IsPreimmersion.comp _ _
 have z:IsProper (κ≫_pF ((D.U i).1.ι≫f) (pW D)):=by
   have heq:κ≫_pF ((D.U i).1.ι≫f) (pW D)=_pF (D.e i) (πW D i) :=
     _pL _ _ _
   rw [heq];exact of_isPullback (IsPullback.of_hasPullback (D.e i) (πW D i)).flip inferInstance
 have:_iS (_pF ((D.U i).1.ι≫f) (pW D)):=of_isPullback (IsPullback.of_hasPullback ((D.U i).1.ι≫f) (pW D)).flip inferInstance
 have:IsProper κ:=IsProper.of_comp κ (_pF ((D.U i).1.ι≫f) (pW D))
 have p:IsClosed (Set.range κ):=by
   have h:=(Scheme.Hom.isClosedMap κ) Set.univ isClosed_univ;simpa [Set.image_univ] using h
 exact IsClosedImmersion.of_isPreimmersion κ p
def _y (i:Fin D.m) :
   j8 D i⟶pullback f (ιW D i≫pW D) :=
 pullback.lift (_pF (D.e i) (πW D i)≫(D.U i).1.ι)
   (_pS (D.e i) (πW D i))
   (by
     rw [_cA,← D.he_comp i,← _cA,pullback.condition,
       _cA,f9 k (Fin D.m) D.n i])
lemma c7 [_iS f] (i:Fin D.m) :
   IsClosedImmersion (_y D i):=by
 have:IsClosedImmersion (D.e i):=D.he_cl i
 have w:IsClosedImmersion (_y D i≫_pS f (ιW D i≫pW D)):=by
   have heq:_y D i≫_pS f (ιW D i≫pW D) =
       _pS (D.e i) (πW D i):=_pR _ _ _
   rw [heq];exact of_isPullback (IsPullback.of_hasPullback (D.e i) (πW D i)) inferInstance
 have:_iS (_pS f (ιW D i≫pW D)):=of_isPullback (IsPullback.of_hasPullback f (ιW D i≫pW D)) inferInstance
 exact IsClosedImmersion.of_comp (_y D i) (_pS f (ιW D i≫pW D))
def g9 (i:Fin D.m):(pullback f (pW D)).Opens:=(_pF f (pW D)) ⁻¹ᵁ (D.U i).1
def c1 (i:Fin D.m):(pullback f (pW D)).Opens:=(_pS f (pW D)) ⁻¹ᵁ _d k (Fin D.m) D.n i
def b5 (i:Fin D.m) :
   pullback ((D.U i).1.ι≫f) (pW D)⟶pullback f (pW D) :=
 pullback.map ((D.U i).1.ι≫f) (pW D) f (pW D) (D.U i).1.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
instance V8 (i:Fin D.m):_iO (b5 D i):=of_isPullback (q6 (D.U i).1.ι).flip inferInstance
lemma T5 (i:Fin D.m) :
   Set.range (b5 D i)=(g9 D i:Set ↥(pullback f (pW D))):=by
 have t:IsPullback (b5 D i) (_pF ((D.U i).1.ι≫f) (pW D))
     (_pF f (pW D)) (D.U i).1.ι :=
   q6 (D.U i).1.ι
 ext y;constructor
 · rintro ⟨z,rfl⟩
   change _pF f (pW D) (b5 D i z)∈(D.U i).1
   have h:_pF f (pW D) (b5 D i z)=(D.U i).1.ι (_pF ((D.U i).1.ι≫f) (pW D) z):=by
     change (b5 D i≫_pF f (pW D)) z=_;rw [t.w];rfl
   rw [h];rw [← SetLike.mem_coe,← _sI];exact ⟨_,rfl⟩
 · intro hy
   have u:=_pMR (_pF f (pW D)) (D.U i).1;let w:=t.isoPullback.trans u.flip.isoPullback.symm
   have v:w.inv≫b5 D i=(g9 D i).ι:=by
     dsimp [w];rw [_cA,IsPullback.isoPullback_inv_fst,IsPullback.isoPullback_hom_fst];rfl
   refine ⟨w.inv ⟨y,hy⟩,?_⟩
   change (w.inv≫b5 D i) ⟨y,hy⟩=y;rw [v];rfl
def E0 (i:Fin D.m) :
   pullback ((D.U i).1.ι≫f) (pW D)≅(g9 D i).toScheme :=
 isoOfRangeEq (b5 D i) (g9 D i).ι (by
   rw [T5,_sI])
def _4 (i:Fin D.m) :
   pullback f (ιW D i≫pW D)⟶pullback f (pW D) :=
 pullback.map f (ιW D i≫pW D) f (pW D) (𝟙 _) (ιW D i) (𝟙 _) (by simp) (by simp)
instance V7 (i:Fin D.m):_iO (_4 D i):=of_isPullback (j4 (ιW D i)).flip inferInstance
lemma T4 (i:Fin D.m) :
   Set.range (_4 D i)=(c1 D i:Set ↥(pullback f (pW D))):=by
 have p:IsPullback (_4 D i) (_pS f (ιW D i≫pW D))
     (_pS f (pW D)) (ιW D i) :=
   j4 (ιW D i)
 have w:IsPullback (_4 D i)
     (_pS f (ιW D i≫pW D)≫(y7 D i).hom)
     (_pS f (pW D)) (_d k (Fin D.m) D.n i).ι:=by
   refine IsPullback.of_iso p (Iso.refl _) (Iso.refl _) (y7 D i) (Iso.refl _)
     (by simp) (by simp) (by simp) (by simp [F8])
 ext y;constructor
 · rintro ⟨z,rfl⟩
   change _pS f (pW D) (_4 D i z)∈_d k (Fin D.m) D.n i
   have h:_pS f (pW D) (_4 D i z)=(_d k (Fin D.m) D.n i).ι ((y7 D i).hom (_pS f (ιW D i≫pW D) z)):=by
     change (_4 D i≫_pS f (pW D)) z=_;rw [w.w];rfl
   rw [h];rw [← SetLike.mem_coe,← _sI];exact ⟨_,rfl⟩
 · intro hy
   have t:=_pMR (_pS f (pW D)) (_d k (Fin D.m) D.n i);let v:=w.isoPullback.trans t.flip.isoPullback.symm
   have u:v.inv≫_4 D i=(c1 D i).ι:=by
     dsimp [v];rw [_cA,IsPullback.isoPullback_inv_fst,IsPullback.isoPullback_hom_fst];rfl
   refine ⟨v.inv ⟨y,hy⟩,?_⟩
   change (v.inv≫_4 D i) ⟨y,hy⟩=y;rw [u];rfl
def q3 (i:Fin D.m) :
   pullback f (ιW D i≫pW D)≅(c1 D i).toScheme :=
 isoOfRangeEq (_4 D i) (c1 D i).ι (by
   rw [T4,_sI])
lemma P2 [_iS f] (i:Fin D.m) :
   (_Y D i≫(E0 D i).hom).ker ≤ (p6 D ∣_ g9 D i).ker:=by
 let κ:j8 D i⟶(g9 D i).toScheme :=
   _Y D i≫(E0 D i).hom
 have:IsClosedImmersion (_Y D i):=g1 D i
 have:IsClosedImmersion κ:=_iCc _ _
 have:_qC (k1 D):=p4 D
 rw [t4 (k1 D) (g9 D i)]
 refine l2
   (fun j:w5 D=>Spec (_cO (z8 D j).B))
   (k1 D) (g9 D i) κ (fun idx=>?_)
 let P:=z8 D idx;have w:Sigma.ι (fun j:w5 D=>Spec (_cO (z8 D j).B)) idx≫k1 D=m2 P:=Sigma.ι_desc _ _;rw [w]
 by_cases hi:e2 P∈(D.U i).1
 · right
   let τ:Spec (_cO P.B)⟶j8 D i :=
     pullback.lift (w3 P i hi) (i3 P i hi)
       (C8 P i hi).symm
   refine ⟨τ,?_⟩
   dsimp only [κ]
   rw [_cA,
     show (E0 D i).hom≫(g9 D i).ι=b5 D i from
       _iF _ _ _]
   have hτf:τ≫_pF (D.e i) (πW D i)=w3 P i hi:=_pL _ _ _;have hτs:τ≫_pS (D.e i) (πW D i)=i3 P i hi:=_pR _ _ _
   have u:_Y D i≫_pF _ _=_pF (D.e i) (πW D i) :=
     _pL _ _ _
   have y:_Y D i≫_pS _ _=_pS (D.e i) (πW D i)≫ιW D i :=
     _pR _ _ _
   have t:b5 D i≫_pF f (pW D)=_pF _ _≫(D.U i).1.ι:=by
     dsimp [b5,pullback.map];exact _pL _ _ _
   have v:b5 D i≫_pS f (pW D)=_pS _ _:=by
     dsimp [b5,pullback.map];rw [_pR,_cC]
   apply pullback.hom_ext
   · rw [_cA,_cA,t,← _cA (_Y D i),u,← _cA τ,hτf,F6]
     exact (_pL _ _ _).symm
   · rw [_cA,_cA,v,y,← _cA τ,hτs,n6]
     exact (_pR _ _ _).symm
 · left
   rw [Set.disjoint_left];rintro _ ⟨Q,rfl⟩ hmem;change _pF f (pW D) (m2 P Q)∈(D.U i).1 at hmem
   have z:_pF f (pW D) (m2 P Q)=f4 P Q:=by
     have h1:m2 P≫_pF f (pW D)=f4 P:=_pL _ _ _;exact _cG (fun m=>m Q) h1
   rw [z] at hmem;exact Set.disjoint_left.mp (R6 P i hi) ⟨Q,rfl⟩ hmem
def D1 [_iS f] (i:Fin D.m) :
   (p6 D ⁻¹ᵁ g9 D i).toScheme⟶j8 D i :=
 haveI:IsClosedImmersion (_Y D i):=g1 D i
 haveI:IsClosedImmersion (_Y D i≫(E0 D i).hom) :=
   _iCc _ _
 IsClosedImmersion.lift (_Y D i≫(E0 D i).hom)
   (p6 D ∣_ g9 D i) (P2 D i)
lemma Y3 [_iS f] (i:Fin D.m) :
   D1 D i≫_Y D i≫(E0 D i).hom=p6 D ∣_ g9 D i:=by
 have:IsClosedImmersion (_Y D i):=g1 D i
 have:IsClosedImmersion (_Y D i≫(E0 D i).hom) :=
   _iCc _ _
 exact IsClosedImmersion.lift_fac _ _ _
lemma P1 [_iS f] (i:Fin D.m) :
   (_y D i≫(q3 D i).hom).ker ≤ (p6 D ∣_ c1 D i).ker:=by
 let κ:j8 D i⟶(c1 D i).toScheme :=
   _y D i≫(q3 D i).hom
 have:IsClosedImmersion (_y D i):=c7 D i
 have:IsClosedImmersion κ:=_iCc _ _
 have:_qC (k1 D):=p4 D
 rw [t4 (k1 D) (c1 D i)]
 refine l2
   (fun j:w5 D=>Spec (_cO (z8 D j).B))
   (k1 D) (c1 D i) κ (fun idx=>?_)
 let P:=z8 D idx;have w:Sigma.ι (fun j:w5 D=>Spec (_cO (z8 D j).B)) idx≫k1 D=m2 P:=Sigma.ι_desc _ _;rw [w]
 by_cases hi:e2 P∈(D.U i).1
 · right
   let τ:Spec (_cO P.B)⟶j8 D i :=
     pullback.lift (w3 P i hi) (i3 P i hi)
       (C8 P i hi).symm
   refine ⟨τ,?_⟩
   dsimp only [κ]
   rw [_cA,
     show (q3 D i).hom≫(c1 D i).ι=_4 D i from
       _iF _ _ _]
   have hτf:τ≫_pF (D.e i) (πW D i)=w3 P i hi:=_pL _ _ _;have hτs:τ≫_pS (D.e i) (πW D i)=i3 P i hi:=_pR _ _ _
   have u:_y D i≫_pF _ _=_pF (D.e i) (πW D i)≫(D.U i).1.ι :=
     _pL _ _ _
   have y:_y D i≫_pS _ _=_pS (D.e i) (πW D i) :=
     _pR _ _ _
   have t:_4 D i≫_pF f (pW D)=_pF _ _:=by
     dsimp [_4,pullback.map];rw [_pL,_cC]
   have v:_4 D i≫_pS f (pW D)=_pS _ _≫ιW D i:=by
     dsimp [_4,pullback.map];exact _pR _ _ _
   apply pullback.hom_ext
   · rw [_cA,_cA,t,u,← _cA τ,hτf,F6]
     exact (_pL _ _ _).symm
   · rw [_cA,_cA,v,← _cA (_y D i),y,← _cA τ,hτs,n6]
     exact (_pR _ _ _).symm
 · left
   rw [Set.disjoint_left];rintro _ ⟨Q,rfl⟩ hmem;change _pS f (pW D) (m2 P Q)∈_d k (Fin D.m) D.n i at hmem
   have z:_pS f (pW D) (m2 P Q)=q2 P Q:=by
     have h1:m2 P≫_pS f (pW D)=q2 P:=_pR _ _ _;exact _cG (fun m=>m Q) h1
   rw [z] at hmem;exact Set.disjoint_left.mp (O4 P i hi) ⟨Q,rfl⟩ hmem
def d6 [_iS f] (i:Fin D.m) :
   (p6 D ⁻¹ᵁ c1 D i).toScheme⟶j8 D i :=
 haveI:IsClosedImmersion (_y D i):=c7 D i
 haveI:IsClosedImmersion (_y D i≫(q3 D i).hom) :=
   _iCc _ _
 IsClosedImmersion.lift (_y D i≫(q3 D i).hom)
   (p6 D ∣_ c1 D i) (P1 D i)
lemma A2 [_iS f] (i:Fin D.m) :
   d6 D i≫_y D i≫(q3 D i).hom=p6 D ∣_ c1 D i:=by
 have:IsClosedImmersion (_y D i):=c7 D i
 have:IsClosedImmersion (_y D i≫(q3 D i).hom) :=
   _iCc _ _
 exact IsClosedImmersion.lift_fac _ _ _
lemma _M [_iS f] (i:Fin D.m) :
   qZ D ⁻¹ᵁ (D.U i).1=pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i:=by
 ext z;constructor
 · intro hz
   have y:z∈p6 D ⁻¹ᵁ g9 D i:=hz;have hfac:=Y3 D i
   have v:D1 D i≫_Y D i≫b5 D i=(p6 D ⁻¹ᵁ g9 D i).ι≫p6 D:=by
     have h1:(E0 D i).hom≫(g9 D i).ι=b5 D i :=
       _iF _ _ _
     rw [← h1,← _cA (_Y D i),← _cA (D1 D i),hfac,_mR]
   have u:D1 D i≫_pS (D.e i) (πW D i)≫ιW D i=(p6 D ⁻¹ᵁ g9 D i).ι≫pZ D:=by
     have h2:_Y D i≫b5 D i≫_pS f (pW D) =
         _pS (D.e i) (πW D i)≫ιW D i:=by
       dsimp [_Y,b5,pullback.map];rw [_pR,_cC,_pR]
     rw [← h2,← _cA (_Y D i),← _cA (D1 D i),v,_cA];rfl
   have t:=_cG (fun m:(p6 D ⁻¹ᵁ g9 D i).toScheme⟶W D=>m ⟨z,y⟩) u;change pZ D z∈_d k (Fin D.m) D.n i;have o:pZ D z=(D1 D i≫_pS (D.e i) (πW D i)≫ιW D i) ⟨z,y⟩:=t.symm;rw [o];have hr:=g6 k (Fin D.m) D.n i;exact (SetLike.ext_iff.mp hr _).mp ⟨_,rfl⟩
 · intro hz
   have y:z∈p6 D ⁻¹ᵁ c1 D i:=hz;have hfac:=A2 D i
   have v:d6 D i≫_y D i≫_4 D i=(p6 D ⁻¹ᵁ c1 D i).ι≫p6 D:=by
     have h1:(q3 D i).hom≫(c1 D i).ι=_4 D i :=
       _iF _ _ _
     rw [← h1,← _cA (_y D i),← _cA (d6 D i),hfac,_mR]
   have w:d6 D i≫_pF (D.e i) (πW D i)≫(D.U i).1.ι=(p6 D ⁻¹ᵁ c1 D i).ι≫qZ D:=by
     have h2:_y D i≫_4 D i≫_pF f (pW D) =
         _pF (D.e i) (πW D i)≫(D.U i).1.ι:=by
       dsimp [_y,_4,pullback.map];rw [_pL,_cC,_pL]
     rw [← h2,← _cA (_y D i),← _cA (d6 D i),v,_cA];rfl
   have p:=_cG (fun m:(p6 D ⁻¹ᵁ c1 D i).toScheme⟶X=>m ⟨z,y⟩) w;change qZ D z∈(D.U i).1;have j:qZ D z=(d6 D i≫_pF (D.e i) (πW D i)≫(D.U i).1.ι) ⟨z,y⟩:=p.symm;rw [j,← SetLike.mem_coe,← _sI];exact ⟨_,rfl⟩
lemma C9 [_iS f] :
   Set.range (pZ D)⊆(v4 D:Set (W D)):=by
 rintro _ ⟨z,rfl⟩
 have hz:qZ D z∈⨆ i:Fin D.m,(D.U i).1:=by rw [D.hU_cov];trivial
 rw [_mS] at hz
 rcases hz with ⟨i,v⟩
 have w:z∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i:=by
   rw [← _M D i];exact v
 change pZ D z∈v4 D;dsimp only [v4];rw [_mS];exact ⟨i,w⟩
def Q2 [_iS f]:Z D⟶(v4 D).toScheme :=
 _oL (v4 D).ι (pZ D) (by
   rw [_sI];exact C9 D)
lemma L1 [_iS f]:Q2 D≫(v4 D).ι=pZ D :=
 _oF _ _ _
lemma t1 [_iS f] (i:Fin D.m) :
   pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i=p6 D ⁻¹ᵁ c1 D i:=rfl
def r0 [_iS f] (i:Fin D.m) :
   (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme⟶V9 D i :=
 (_q (t1 D i)).hom≫d6 D i≫_pS (D.e i) (πW D i)
lemma r7 [_iS f] (i:Fin D.m) :
   r0 D i≫(y7 D i).hom=pZ D ∣_ _d k (Fin D.m) D.n i:=by
 have:Mono (_d k (Fin D.m) D.n i).ι:=inferInstance
 apply (_cM (_d k (Fin D.m) D.n i).ι).mp;rw [_cA,F8,_mR];dsimp only [r0]
 have h1:(q3 D i).hom≫(c1 D i).ι=_4 D i :=
   _iF _ _ _
 have w:d6 D i≫_y D i≫_4 D i=(p6 D ⁻¹ᵁ c1 D i).ι≫p6 D:=by
   rw [← h1,← _cA (_y D i),← _cA (d6 D i),A2 D i,_mR]
 have z:_y D i≫_4 D i≫_pS f (pW D) =
     _pS (D.e i) (πW D i)≫ιW D i:=by
   dsimp [_y,_4,pullback.map];rw [_pR,← _cA,_pR]
 rw [_cA,_cA,← z,← _cA (_y D i),← _cA (d6 D i),w,← _cA (_q _).hom,← _cA (_q _).hom,
   _x,_cA]
 rfl
lemma w0 [_iS f] (i:Fin D.m) :
   IsClosedImmersion (r0 D i):=by
 have:IsClosedImmersion (_y D i):=c7 D i
 have:IsClosedImmersion (_y D i≫(q3 D i).hom) :=
   _iCc _ _
 have:IsClosedImmersion (p6 D ∣_ c1 D i):=of_isPullback (_pMR (p6 D) (c1 D i)).flip inferInstance
 have:IsClosedImmersion (d6 D i):=by
   have:IsClosedImmersion (d6 D i≫_y D i≫(q3 D i).hom):=by
     rw [A2 D i];infer_instance
   exact IsClosedImmersion.of_comp (d6 D i) (_y D i≫(q3 D i).hom)
 have:IsClosedImmersion (D.e i):=D.he_cl i
 have:IsClosedImmersion (_pS (D.e i) (πW D i)):=of_isPullback (IsPullback.of_hasPullback (D.e i) (πW D i)) inferInstance
 have:IsClosedImmersion (d6 D i≫_pS (D.e i) (πW D i)) :=
   _iCc _ _
 exact _iCc (_q (t1 D i)).hom _
lemma L9 [_iS f]:IsClosedImmersion (Q2 D):=by
 let V:Fin D.m→(v4 D).toScheme.Opens:=fun i =>
   (v4 D).ι ⁻¹ᵁ _d k (Fin D.m) D.n i
 have v:(⨆ i:Fin D.m,V i)=⊤:=by
   apply le_antisymm le_top;intro x _;rw [_mS];have hx:x.1∈v4 D:=x.2;dsimp only [v4] at hx;rw [_mS] at hx;exact hx
 rw [(iff_of_iSup_eq_top (P:=@IsClosedImmersion) V v)];intro i;have t:=_pMR (v4 D).ι (_d k (Fin D.m) D.n i)
 have z:Q2 D ⁻¹ᵁ V i=pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i:=by
   dsimp only [V];rw [← L1 D];rfl
 have u:IsClosedImmersion (pZ D ∣_ _d k (Fin D.m) D.n i):=by
   rw [← r7 D i]
   have:=w0 D i
   exact _iCc _ _
 have p:IsIso ((v4 D).ι ∣_ _d k (Fin D.m) D.n i):=by
   have:_iO ((v4 D).ι ∣_ _d k (Fin D.m) D.n i):=of_isPullback t.flip inferInstance
   refine b1 _ ?_
   intro y
   have hyW:y.1∈v4 D:=by
     dsimp only [v4];rw [_mS];exact ⟨i,y.2⟩
   refine ⟨⟨⟨y.1,hyW⟩,y.2⟩,?_⟩
   apply _sE;change (((v4 D).ι ∣_ _d k (Fin D.m) D.n i)≫(_d k (Fin D.m) D.n i).ι) ⟨⟨y.1,hyW⟩,y.2⟩=y.1;rw [_mR];rfl
 have w:(Q2 D ∣_ V i)≫((v4 D).ι ∣_ _d k (Fin D.m) D.n i)=(_q z).hom≫(pZ D ∣_ _d k (Fin D.m) D.n i):=by
   have:Mono (_d k (Fin D.m) D.n i).ι:=inferInstance
   apply (_cM (_d k (Fin D.m) D.n i).ι).mp;rw [_cA,_mR,← _cA,_mR,_cA,L1,_cA,_mR,← _cA,_x]
 have:IsClosedImmersion ((Q2 D ∣_ V i)≫((v4 D).ι ∣_ _d k (Fin D.m) D.n i)):=by
   rw [w];exact _iCc _ _
 exact IsClosedImmersion.of_comp (Q2 D ∣_ V i) ((v4 D).ι ∣_ _d k (Fin D.m) D.n i)
lemma X1 [_iS f] (i:Fin D.m) :
   r0 D i≫πW D i =
     (_q (_M D i).symm).hom≫(qZ D ∣_ (D.U i).1)≫D.e i:=by
 dsimp only [r0];rw [_cA,_cA,← pullback.condition,← _cA (d6 D i),← _cA (_q (t1 D i)).hom,← _cA (_q (_M D i).symm).hom]
 refine _cG (·≫D.e i) ?_
 have:Mono (D.U i).1.ι:=inferInstance
 apply (_cM (D.U i).1.ι).mp
 have h1:(q3 D i).hom≫(c1 D i).ι=_4 D i :=
   _iF _ _ _
 have w:d6 D i≫_y D i≫_4 D i=(p6 D ⁻¹ᵁ c1 D i).ι≫p6 D:=by
   rw [← h1,← _cA (_y D i),← _cA (d6 D i),A2 D i,_mR]
 have z:_y D i≫_4 D i≫_pF f (pW D) =
     _pF (D.e i) (πW D i)≫(D.U i).1.ι:=by
   dsimp [_y,_4,pullback.map];rw [_pL,_cC,_pL]
 rw [_cA,_cA,← z,← _cA (_y D i),← _cA (d6 D i),w,← _cA (_q _).hom,← _cA (_q _).hom,
   _x,_cA,
   _cA (_q _).hom,_mR,
   ← _cA (_q _).hom,_x]
 rfl
end GraphConstruction
end N2
namespace N3
open N0 N1 N2
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section SegreDehom
variable (R:Type u) [_cR R] (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
def _o (α:ι→Fin (n+1)):(_L R ι n).affineOpens :=
 ⟨Proj.basicOpen (_b R ι n) (_a R ι n α),
   Proj.isAffineOpen_basicOpen (_b R ι n) (_a R ι n α)
     (_f R ι n α) _zL⟩
lemma e7 :
   (⨆ α:ι→Fin (n+1),(_o R ι n α:(_L R ι n).Opens))=⊤ :=
 f0 R ι n
def _m (α:ι→Fin (n+1)) :
   _cO (Away (_b R ι n) (_a R ι n α)) ≅
     Γ(_L R ι n,(_o R ι n α:(_L R ι n).Opens)) :=
 Proj.basicOpenIsoAway (_b R ι n) (_a R ι n α) (_f R ι n α) _zL
def _l (α:ι→Fin (n+1)) (d:ℕ) (P:_s R ι n)
   (hP:P∈_b R ι n d) :
   Away (_b R ι n) (_a R ι n α) :=
 Away.mk (_b R ι n) (_f R ι n α) d P (by simpa using hP)
lemma _Q (α:ι→Fin (n+1)) (d:ℕ) (P:_s R ι n)
   (hP:P∈_b R ι n d) :
   (_l R ι n α d P hP).val=Localization.mk P (⟨_a R ι n α ^ d,⟨d,rfl⟩⟩:_sP (_a R ι n α)) :=
 val_mk _ _ _ _ _
lemma k8 (α:ι→Fin (n+1)) (d:ℕ) :
   _l R ι n α d 0 (zero_mem _)=0:=by
 rw [val_injective_iff,_Q,HomogeneousLocalization.val_zero];exact Localization.mk_zero _
lemma A4 (α:ι→Fin (n+1)) (d:ℕ) {P Q:_s R ι n}
   (hP:P∈_b R ι n d) (hQ:Q∈_b R ι n d) :
   _l R ι n α d (P+Q) (add_mem hP hQ) =
     _l R ι n α d P hP+_l R ι n α d Q hQ:=by
 rw [val_injective_iff,HomogeneousLocalization.val_add,
   _Q,_Q,_Q,Localization.add_mk_self]
lemma u0 (α:ι→Fin (n+1)) {d₁ d₂:ℕ} {P₁ P₂:_s R ι n}
   (hP₁:P₁∈_b R ι n d₁) (hP₂:P₂∈_b R ι n d₂) :
   _l R ι n α (d₁+d₂) (P₁*P₂) (SetLike.GradedMul.mul_mem hP₁ hP₂) =
     _l R ι n α d₁ P₁ hP₁*_l R ι n α d₂ P₂ hP₂:=by
 rw [val_injective_iff,val_mul,
   _Q,_Q,_Q,Localization.mk_mul]
 congr 1;exact _sE (pow_add _ _ _)
lemma A3 (α β:ι→Fin (n+1)) :
   _l R ι n α 1 (_a R ι n β) (_f R ι n β) =
     _j R ι n α β:=by
 rw [val_injective_iff,_Q,e4];congr 1;exact _sE (pow_one _)
lemma h7 (α:ι→Fin (n+1)) (k:ℕ) :
   _a R ι n α ^ k∈_b R ι n k:=by
 induction k with
 | zero=>simpa using (SetLike.GradedOne.one_mem:(1:_s R ι n)∈_b R ι n 0)
 | succ k ih =>
   rw [pow_succ];exact SetLike.GradedMul.mul_mem ih (_f R ι n α)
lemma g8 (α β:ι→Fin (n+1)) (k:ℕ) :
   _l R ι n α k (_a R ι n β ^ k) (h7 R ι n β k)=(_j R ι n α β) ^ k:=by
 induction k with
 | zero =>
   rw [val_injective_iff,HomogeneousLocalization.val_pow]
   conv_rhs=>rw [pow_zero]
   rw [_Q]
   have h1:(1:_lAy (_a R ι n α))=Localization.mk 1 1:=by
     rw [Localization.mk_one_eq_algebraMap,map_one]
   rw [h1]
   exact mk_eq_mk_iff.mpr (r_iff_exists.mpr ⟨1,by simp⟩)
 | succ k ih =>
   rw [val_injective_iff,HomogeneousLocalization.val_pow]
   conv_rhs=>rw [pow_succ]
   rw [← HomogeneousLocalization.val_pow,← ih,_Q,_Q,e4,Localization.mk_mul]
   exact mk_eq_mk_iff.mpr (r_iff_exists.mpr ⟨1,by
     simp [pow_succ,Submonoid.coe_mul]⟩)
lemma A9 (α β:ι→Fin (n+1)) (k d:ℕ) (P:_s R ι n)
   (hP:P∈_b R ι n d) :
   _l R ι n β (k+d) (_a R ι n α ^ k*P)
     (SetLike.GradedMul.mul_mem (h7 R ι n α k) hP) =
     (_j R ι n β α) ^ k*_l R ι n β d P hP:=by
 rw [u0 R ι n β (h7 R ι n α k) hP,g8]
lemma O0 (α:ι→Fin (n+1)) (k d:ℕ) (P:_s R ι n)
   (hP:P∈_b R ι n d) :
   _l R ι n α (k+d) (_a R ι n α ^ k*P)
     (SetLike.GradedMul.mul_mem (h7 R ι n α k) hP) =
     _l R ι n α d P hP:=by
 rw [A9 R ι n α α k d P hP,o3];rw [val_injective_iff,val_mul,HomogeneousLocalization.val_pow,HomogeneousLocalization.val_one,one_pow,one_mul]
lemma o2 (α β:ι→Fin (n+1)) :
   IsUnit (awayMap (_b R ι n) (_f R ι n β)
     (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
     (_j R ι n α β)):=by
 let fL:=awayMap (_b R ι n) (_f R ι n β)
   (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
 let fR:=awayMap (_b R ι n) (_f R ι n α)
   (mul_comm (_a R ι n α) (_a R ι n β))
 have w:fL (_j R ι n α β)*fR (_j R ι n β α)=1:=by
   rw [val_injective_iff,val_mul,HomogeneousLocalization.val_one];dsimp only [fL,fR,_j];rw [awayMap_mk,awayMap_mk,val_mk,val_mk,Localization.mk_mul]
   have h1:(1:_lAy (_a R ι n α*_a R ι n β))=Localization.mk 1 1:=by
     rw [Localization.mk_one_eq_algebraMap,map_one]
   rw [h1,mk_eq_mk_iff]
   refine r_iff_exists.mpr ⟨1,?_⟩
   simp only [Submonoid.coe_one,Submonoid.coe_mul,one_mul,pow_one];ring
 exact ⟨⟨fL (_j R ι n α β),fR (_j R ι n β α),w,by rw [mul_comm (fR _),w]⟩,rfl⟩
lemma n3 (α β:ι→Fin (n+1)) (d:ℕ) (P:_s R ι n)
   (hP:P∈_b R ι n d) :
   awayMap (_b R ι n) (_f R ι n β)
       (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
       (_l R ι n α d P hP) =
     (awayMap (_b R ι n) (_f R ι n β)
       (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
       (_j R ι n α β)) ^ d *
     awayMap (_b R ι n) (_f R ι n α)
       (mul_comm (_a R ι n α) (_a R ι n β))
       (_l R ι n β d P hP):=by
 let fL:=awayMap (_b R ι n) (_f R ι n β)
   (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
 let fR:=awayMap (_b R ι n) (_f R ι n α)
   (mul_comm (_a R ι n α) (_a R ι n β))
 change fL (_l R ι n α d P hP)=(fL (_j R ι n α β)) ^ d*fR (_l R ι n β d P hP);have w:(fL (_j R ι n α β)) ^ d=fL ((_j R ι n α β) ^ d):=(map_pow fL (_j R ι n α β) d).symm;rw [w,← g8 R ι n α β d];rw [val_injective_iff,val_mul];dsimp only [fL,fR,_l];rw [awayMap_mk,awayMap_mk,awayMap_mk,val_mk,val_mk,val_mk,Localization.mk_mul,mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨1,?_⟩
 simp only [Submonoid.coe_one,Submonoid.coe_mul,one_mul];ring
end SegreDehom
section IdealSheafOfCover
def m0 {Y:Scheme.{u}} {K:Type*} [Fintype K]
   (U:K→Y.affineOpens) (hqc:∀ α:K,_qC (U α).1.ι)
   (I:∀ α:K,Ideal Γ(Y,(U α).1)) :
   Y.IdealSheafData :=
 ⨅ α:K,haveI:_qC (U α).1.ι:=hqc α
   (Scheme.IdealSheafData.ofIdealTop
     (Ideal.map ((U α).1.ι.app (U α).1≫((U α).1.toScheme).presheaf.map (_eH (Scheme.Opens.ι_preimage_self (U α).1).symm).op).hom
       (I α))).map (U α).1.ι
lemma w1 {Y:Scheme.{u}} (U V:Y.Opens)
   (haff:IsAffineOpen (U⊓V)):IsAffineOpen (U.ι ⁻¹ᵁ V):=by
 have hpre:U.ι ⁻¹ᵁ (U⊓V)=U.ι ⁻¹ᵁ V:=by
   ext z
   have v:U.ι z∈(U:Set Y):=by rw [← _sI];exact ⟨z,rfl⟩
   exact ⟨fun h=>h.2,fun h=>⟨v,h⟩⟩
 have:_iO (U.ι ∣_ (U⊓V)):=of_isPullback (_pMR U.ι (U⊓V)).flip inferInstance
 have:IsIso (U.ι ∣_ (U⊓V)):=b1 _ (fun y=>by
   have hyU:y.1∈Set.range U.ι:=by rw [_sI];exact y.2.1
   rcases hyU with ⟨z,hz⟩
   refine ⟨⟨z,by change U.ι z∈U⊓V;rw [hz];exact y.2⟩,?_⟩
   apply _sE;change ((U.ι ∣_ (U⊓V))≫(U⊓V).ι) ⟨z,_⟩=y.1;rw [_mR];exact hz)
 have:IsAffine ((U⊓V).toScheme):=haff
 have w:IsAffine ((U.ι ⁻¹ᵁ (U⊓V)).toScheme):=IsAffine.of_isIso (U.ι ∣_ (U⊓V));exact hpre ▸ w
lemma z4 {Y:Scheme.{u}} {K:Type*} [Fintype K]
   (U:K→Y.affineOpens) (hqc:∀ α:K,_qC (U α).1.ι)
   (hinter_aff:∀ α β:K,IsAffineOpen ((U α).1⊓(U β).1))
   (I:∀ α:K,Ideal Γ(Y,(U α).1))
   (hcompat:∀ α β:K,Ideal.map (Y.presheaf.map (_hO (inf_le_left:(U α).1⊓(U β).1 ≤ (U α).1)).op).hom (I α)=Ideal.map (Y.presheaf.map (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op).hom (I β))
   (β:K) :
   (m0 U hqc I).ideal (U β)=I β:=by
 dsimp only [m0];rw [Scheme.IdealSheafData.ideal_iInf,iInf_apply];apply le_antisymm
 · refine iInf_le_of_le β ?_
   have:_qC (U β).1.ι:=hqc β
   have w:IsAffineOpen ((U β).1.ι ⁻¹ᵁ (U β).1):=w1 (U β).1 (U β).1 (by simpa using hinter_aff β β);rw [Scheme.IdealSheafData.ideal_map _ (U β).1.ι (U β) w,Scheme.IdealSheafData.ofIdealTop_ideal];rw [Ideal.map_map]
   have qa:((U β).1.ι.app (U β).1≫((U β).1.toScheme).presheaf.map (_eH (Scheme.Opens.ι_preimage_self (U β).1).symm).op)≫((U β).1.toScheme).presheaf.map (_hO le_top:(U β).1.ι ⁻¹ᵁ (U β).1⟶⊤).op=(U β).1.ι.app (U β).1:=by
     rw [_cA,← Functor.map_comp]
     have c:(_eH (Scheme.Opens.ι_preimage_self (U β).1).symm).op≫(_hO le_top:(U β).1.ι ⁻¹ᵁ (U β).1⟶⊤).op=𝟙 _ :=
       _sEl _ _
     rw [c,CategoryTheory.Functor.map_id,_cC]
   have p:(((U β).1.toScheme).presheaf.map (_hO le_top:(U β).1.ι ⁻¹ᵁ (U β).1⟶⊤).op).hom.comp
       (((U β).1.ι.app (U β).1≫((U β).1.toScheme).presheaf.map (_eH (Scheme.Opens.ι_preimage_self (U β).1).symm).op).hom) =
       ((U β).1.ι.app (U β).1).hom:=_cG CommRingCat.Hom.hom qa
   rw [p]
   have o:IsIso ((U β).1.ι.app (U β).1):=by
     have t:(U β).1.ι ''ᵁ ((U β).1.ι ⁻¹ᵁ (U β).1)=(U β).1:=by
       ext x;constructor
       · rintro ⟨y,hy,rfl⟩;exact hy
       · intro hx
         have hx':x∈Set.range (U β).1.ι:=by rw [_sI];exact hx
         rcases hx' with ⟨y,rfl⟩;exact ⟨y,hx,rfl⟩
     have h1:(U β).1.ι.app (U β).1=Y.presheaf.map (_eH t).op:=by
       have h2:(U β).1.ι.app (U β).1=Y.presheaf.map (_hO t.le).op:=by
         simp only [Scheme.Opens.ι_app];congr 1
       rw [h2,_sEl (_hO t.le) (_eH t)]
     rw [h1];exact CategoryTheory.Functor.map_isIso Y.presheaf (_eH t).op
   have b:=(_iB ((U β).1.ι.app (U β).1)).mp o;intro x hx;rw [Ideal.mem_comap] at hx
   rcases (Ideal.mem_map_iff_of_surjective _ b.2).mp hx with ⟨y,hy,qc⟩
   exact b.1 qc ▸ hy
 · refine le_iInf fun α=>?_
   have:_qC (U α).1.ι:=hqc α
   have w:IsAffineOpen ((U α).1.ι ⁻¹ᵁ (U β).1):=w1 (U α).1 (U β).1 (hinter_aff α β);rw [Scheme.IdealSheafData.ideal_map _ (U α).1.ι (U β) w,Scheme.IdealSheafData.ofIdealTop_ideal,Ideal.map_map]
   have v:(U α).1.ι ⁻¹ᵁ ((U α).1⊓(U β).1)=(U α).1.ι ⁻¹ᵁ (U β).1:=by
     ext z
     have qd:(U α).1.ι z∈((U α).1:Set Y):=by
       rw [← _sI];exact ⟨z,rfl⟩
     exact ⟨fun h=>h.2,fun h=>⟨qd,h⟩⟩
   let ψ:Γ(Y,(U α).1⊓(U β).1)⟶Γ((U α).1.toScheme,(U α).1.ι ⁻¹ᵁ (U β).1):=(U α).1.ι.app ((U α).1⊓(U β).1)≫((U α).1.toScheme).presheaf.map (_eH v.symm).op
   have qb:((U α).1.ι.app (U α).1≫((U α).1.toScheme).presheaf.map (_eH (Scheme.Opens.ι_preimage_self (U α).1).symm).op)≫((U α).1.toScheme).presheaf.map (_hO le_top:(U α).1.ι ⁻¹ᵁ (U β).1⟶⊤).op=Y.presheaf.map (_hO (inf_le_left:(U α).1⊓(U β).1 ≤ (U α).1)).op≫ψ:=by
     dsimp only [ψ]
     rw [_cA,← Functor.map_comp,← _cA,(U α).1.ι.naturality (_hO (inf_le_left:(U α).1⊓(U β).1 ≤ (U α).1)).op,
       _cA,← Functor.map_comp]
     congr 2
   have f:(U α).1.ι.app (U β).1=Y.presheaf.map (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op≫ψ:=by
     dsimp only [ψ]
     rw [← _cA,(U α).1.ι.naturality (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op,
       _cA,← Functor.map_comp]
     have c:((Opens.map (U α).1.ι.base).map
           (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op.unop).op ≫
         (_eH v.symm).op=𝟙 _ :=
       _sEl _ _
     rw [c,CategoryTheory.Functor.map_id,_cC]
   have m:(((U α).1.toScheme).presheaf.map (_hO le_top:(U α).1.ι ⁻¹ᵁ (U β).1⟶⊤).op).hom.comp
       (((U α).1.ι.app (U α).1≫((U α).1.toScheme).presheaf.map (_eH (Scheme.Opens.ι_preimage_self (U α).1).symm).op).hom) =
       ψ.hom.comp (Y.presheaf.map (_hO (inf_le_left:(U α).1⊓(U β).1 ≤ (U α).1)).op).hom :=
     _cG CommRingCat.Hom.hom qb
   have j:((U α).1.ι.app (U β).1).hom=ψ.hom.comp (Y.presheaf.map (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op).hom :=
     _cG CommRingCat.Hom.hom f
   rw [m,← Ideal.map_map,hcompat α β,Ideal.map_map,← j];exact Ideal.le_comap_map
lemma K7 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (α:ι→Fin (n+1)) :
   _qC (_o R ι n α).1.ι:=by
 have:IsAffine ((_o R ι n α).1.toScheme):=(_o R ι n α).2
 have:_qC ((_o R ι n α).1.ι≫_V R ι n):=inferInstance
 have:QuasiSeparated (_V R ι n):=inferInstance
 exact QuasiCompact.of_comp (_o R ι n α).1.ι (_V R ι n)
lemma O9 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (α β:ι→Fin (n+1)) :
   IsAffineOpen ((_o R ι n α).1⊓(_o R ι n β).1):=by
 have w:(_o R ι n α).1⊓(_o R ι n β).1=Proj.basicOpen (_b R ι n) (_a R ι n α*_a R ι n β):=(Proj.basicOpen_mul (_b R ι n) (_a R ι n α) (_a R ι n β)).symm;rw [w]
 exact Proj.isAffineOpen_basicOpen (_b R ι n) (_a R ι n α*_a R ι n β)
   (SetLike.GradedMul.mul_mem (_f R ι n α) (_f R ι n β))
   (by norm_num)
lemma H3 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   {J:Type*} (d:J→ℕ) (G:J→_s R ι n)
   (hG:∀ j:J,G j∈_b R ι n (d j)) (α β:ι→Fin (n+1)) :
   Ideal.map ((_L R ι n).presheaf.map (_hO (inf_le_left :
       (_o R ι n α).1⊓(_o R ι n β).1 ≤ (_o R ι n α).1)).op).hom
     (Ideal.map (_m R ι n α).hom.hom
       (Ideal.span (Set.range fun j:J=>_l R ι n α (d j) (G j) (hG j)))) =
   Ideal.map ((_L R ι n).presheaf.map (_hO (inf_le_right :
       (_o R ι n α).1⊓(_o R ι n β).1 ≤ (_o R ι n β).1)).op).hom
     (Ideal.map (_m R ι n β).hom.hom
       (Ideal.span (Set.range fun j:J=>_l R ι n β (d j) (G j) (hG j)))):=by
 let U:=_o R ι n;have t:Proj.basicOpen (_b R ι n) (_a R ι n α*_a R ι n β)=(U α).1⊓(U β).1:=Proj.basicOpen_mul (_b R ι n) (_a R ι n α) (_a R ι n β)
 let fL:=awayMap (_b R ι n) (_f R ι n β)
   (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
 let fR:=awayMap (_b R ι n) (_f R ι n α)
   (mul_comm (_a R ι n α) (_a R ι n β))
 let w:_cO (Away (_b R ι n)
       (_a R ι n α*_a R ι n β))⟶Γ(_L R ι n,(U α).1⊓(U β).1) :=
   awayToSection (_b R ι n) (_a R ι n α*_a R ι n β)≫(_L R ι n).presheaf.map (_eH t.symm).op
 have hL:(_m R ι n α).hom≫(_L R ι n).presheaf.map (_hO (inf_le_left:(U α).1⊓(U β).1 ≤ (U α).1)).op =
     _oH fL≫w:=by
   dsimp only [_m,w]
   rw [basicOpenIsoAway_hom,← _cA,Proj.awayMap_awayToSection (_b R ι n) (_f R ι n β) rfl,
     _cA,← Functor.map_comp]
   congr 2
 have hR:(_m R ι n β).hom≫(_L R ι n).presheaf.map (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op =
     _oH fR≫w:=by
   dsimp only [_m,w]
   rw [basicOpenIsoAway_hom,← _cA,Proj.awayMap_awayToSection (_b R ι n) (_f R ι n α) (mul_comm _ _),
     _cA,← Functor.map_comp]
   congr 2
 have v:((_L R ι n).presheaf.map (_hO (inf_le_left:(U α).1⊓(U β).1 ≤ (U α).1)).op).hom.comp
     (_m R ι n α).hom.hom=w.hom.comp fL :=
   _cG CommRingCat.Hom.hom hL
 have z:((_L R ι n).presheaf.map (_hO (inf_le_right:(U α).1⊓(U β).1 ≤ (U β).1)).op).hom.comp
     (_m R ι n β).hom.hom=w.hom.comp fR :=
   _cG CommRingCat.Hom.hom hR
 rw [Ideal.map_map,Ideal.map_map,v,z,← Ideal.map_map,← Ideal.map_map];congr 1;rw [Ideal.map_span,Ideal.map_span];have hu:IsUnit (fL (_j R ι n α β)):=o2 R ι n α β;apply le_antisymm
 · rw [Ideal.span_le]
   rintro _ ⟨_,⟨j,rfl⟩,rfl⟩;rw [n3 R ι n α β (d j) (G j) (hG j)];exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_,⟨j,rfl⟩,rfl⟩)
 · rw [Ideal.span_le]
   rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
   rcases hu.pow (d j) with ⟨u,y⟩
   have h1:fR (_l R ι n β (d j) (G j) (hG j)) =
       (↑u⁻¹:Away (_b R ι n) (_a R ι n α*_a R ι n β))*fL (_l R ι n α (d j) (G j) (hG j)):=by
     have p:=n3 R ι n α β (d j) (G j) (hG j);rw [← y] at p
     exact (Units.inv_mul_cancel_left u (fR (_l R ι n β (d j) (G j) (hG j)))).symm.trans
       (_cG ((u⁻¹:Units _).val*·) p.symm)
   rw [h1];exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_,⟨j,rfl⟩,rfl⟩)
def n7 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   {J:Type*} (d:J→ℕ) (G:J→_s R ι n)
   (hG:∀ j:J,G j∈_b R ι n (d j)) :
   (_L R ι n).IdealSheafData :=
 m0 (_o R ι n) (K7 R ι n)
   (fun α=>Ideal.map (_m R ι n α).hom.hom
     (Ideal.span (Set.range fun j:J=>_l R ι n α (d j) (G j) (hG j))))
lemma t5 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   {J:Type*} (d:J→ℕ) (G:J→_s R ι n)
   (hG:∀ j:J,G j∈_b R ι n (d j)) (α:ι→Fin (n+1)) :
   (n7 R ι n d G hG).ideal (_o R ι n α) =
     Ideal.map (_m R ι n α).hom.hom
       (Ideal.span (Set.range fun j:J=>_l R ι n α (d j) (G j) (hG j))) :=
 z4 (_o R ι n) (K7 R ι n)
   (O9 R ι n) _ (H3 R ι n d G hG) α
end IdealSheafOfCover
section HomogEquationsOfZ
variable {k:Type u} [Field k] {X:Scheme.{u}} {f:X⟶Spec (_cO k)}
variable (D:i8 k X f)
lemma J7:IsNoetherianRing (_s k (Fin D.m) D.n):=by
 let e0:k ≃+* _b k (Fin D.m) D.n 0:=_i k (Fin D.m) D.n
 have:IsNoetherianRing (_b k (Fin D.m) D.n 0):=isNoetherianRing_of_surjective k (_b k (Fin D.m) D.n 0) e0.toRingHom e0.surjective
 exact Algebra.FiniteType.isNoetherianRing (_b k (Fin D.m) D.n 0)
   (_s k (Fin D.m) D.n)
def a9 [_qC f] [_iS f] (α:Fin D.m→Fin (D.n+1)) :
   Ideal (Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)) :=
 Ideal.comap (_m k (Fin D.m) D.n α).hom.hom
   ((pZ D).ker.ideal (_o k (Fin D.m) D.n α))
lemma w7 [_qC f] [_iS f] (α:Fin D.m→Fin (D.n+1)) :
   Ideal.map (_m k (Fin D.m) D.n α).hom.hom (a9 D α)=(pZ D).ker.ideal (_o k (Fin D.m) D.n α):=by
 have w:=(_iB (_m k (Fin D.m) D.n α).hom).mp
   inferInstance
 exact Ideal.map_comap_of_surjective _ w.2 _
def _u (d:ℕ) (P:_s k (Fin D.m) D.n):_s k (Fin D.m) D.n:=(decompose (_b k (Fin D.m) D.n) P d).1
lemma _O (d:ℕ) (P:_s k (Fin D.m) D.n) :
   _u D d P∈_b k (Fin D.m) D.n d :=
 (decompose (_b k (Fin D.m) D.n) P d).2
lemma A5 (d:ℕ):_u D d 0=0:=by
 dsimp only [_u];simp
lemma D9 (d:ℕ) (P Q:_s k (Fin D.m) D.n) :
   _u D d (P+Q)=_u D d P+_u D d Q:=by
 dsimp only [_u];simp
lemma m5 {d e:ℕ} {P:_s k (Fin D.m) D.n}
   (hP:P∈_b k (Fin D.m) D.n e) :
   _u D d P=if e=d then P else 0:=by
 dsimp only [_u];rw [DirectSum.decompose_of_mem (_b k (Fin D.m) D.n) hP]
 split_ifs with h
 · subst h;simp
 · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)];rfl
lemma q0 {e d:ℕ} {r:_s k (Fin D.m) D.n}
   (hr:r∈_b k (Fin D.m) D.n e) (P:_s k (Fin D.m) D.n) :
   _u D d (r*P)=if e ≤ d then r*_u D (d - e) P else 0:=by
 classical
 have v:P=∑ i∈(decompose (_b k (Fin D.m) D.n) P).support,(decompose (_b k (Fin D.m) D.n) P i).1:=(DirectSum.sum_support_decompose (_b k (Fin D.m) D.n) P).symm
 conv_lhs=>rw [v,mul_sum]
 have w:∀ (s:Finset ℕ) (g:ℕ→_s k (Fin D.m) D.n),
     _u D d (∑ i∈s,g i)=∑ i∈s,_u D d (g i):=by
   intro s g
   induction s using Finset.induction_on with
   | empty=>simp [A5]
   | insert a s has ih=>rw [sum_insert has,D9,ih,sum_insert has]
 rw [w]
 have z:∀ i,_u D d (r*(decompose (_b k (Fin D.m) D.n) P i).1)=if e+i=d then r*(decompose (_b k (Fin D.m) D.n) P i).1 else 0:=fun i =>
   m5 D (SetLike.GradedMul.mul_mem hr (decompose (_b k (Fin D.m) D.n) P i).2)
 simp_rw [z]
 split_ifs with h
 · by_cases hmem:d - e∈(decompose (_b k (Fin D.m) D.n) P).support
   · rw [Finset.sum_eq_single (d - e)]
     · rw [if_pos (Nat.add_sub_cancel' h)];rfl
     · intro i _ hne
       rw [if_neg (by omega)]
     · intro hn;exact absurd hmem hn
   · have h0:_u D (d - e) P=0:=by
       dsimp only [_u];have h':(decompose (_b k (Fin D.m) D.n) P) (d - e)=0:=DFinsupp.notMem_support_iff.mp hmem;rw [h'];rfl
     rw [h0,mul_zero];apply Finset.sum_eq_zero;intro i hi;rw [if_neg];intro heq
     have:i=d - e:=by omega
     subst this;exact hmem hi
 · apply Finset.sum_eq_zero
   intro i _;rw [if_neg (by omega)]
def h6 [_qC f] [_iS f] :
   Ideal (_s k (Fin D.m) D.n) where
 carrier:={P | ∀ (d:ℕ) (α:Fin D.m→Fin (D.n+1)),
   _l k (Fin D.m) D.n α d (_u D d P) (_O D d P)∈a9 D α}
 zero_mem' d α:=by
   have h0:_l k (Fin D.m) D.n α d (_u D d 0) (_O D d 0)=0:=by
     have:_u D d 0=0:=A5 D d
     convert k8 k (Fin D.m) D.n α d
   rw [h0];exact Ideal.zero_mem _
 add_mem' {P Q} hP hQ d α:=by
   have j:_l k (Fin D.m) D.n α d (_u D d (P+Q)) (_O D d (P+Q)) =
       _l k (Fin D.m) D.n α d (_u D d P) (_O D d P) +
       _l k (Fin D.m) D.n α d (_u D d Q) (_O D d Q):=by
     have h1:_u D d (P+Q)=_u D d P+_u D d Q:=D9 D d P Q;rw [← A4 k (Fin D.m) D.n α d (_O D d P) (_O D d Q)];congr 1
   rw [j];exact Ideal.add_mem _ (hP d α) (hQ d α)
 smul_mem' r {P} hP d α:=by
   classical
   change _l k (Fin D.m) D.n α d (_u D d (r*P)) (_O D d (r*P)) ∈
     a9 D α
   have m:r=∑ e∈(decompose (_b k (Fin D.m) D.n) r).support,(decompose (_b k (Fin D.m) D.n) r e).1:=(DirectSum.sum_support_decompose (_b k (Fin D.m) D.n) r).symm
   have o:∀ (e:ℕ) (c:_s k (Fin D.m) D.n) (hc:c∈_b k (Fin D.m) D.n e),
       _l k (Fin D.m) D.n α d (_u D d (c*P)) (_O D d (c*P)) ∈
         a9 D α:=by
     intro e c hc
     by_cases hle:e ≤ d
     · have heq:_u D d (c*P)=c*_u D (d - e) P:=by
         rw [q0 D hc P,if_pos hle]
       have t:e+(d - e)=d:=Nat.add_sub_cancel' hle
       have u:_l k (Fin D.m) D.n α d (_u D d (c*P)) (_O D d (c*P)) =
           _l k (Fin D.m) D.n α e c hc *
             _l k (Fin D.m) D.n α (d - e) (_u D (d - e) P) (_O D (d - e) P):=by
         rw [← u0 k (Fin D.m) D.n α hc (_O D (d - e) P)];rw [val_injective_iff,_Q,_Q]
         exact mk_eq_mk_iff.mpr (r_iff_exists.mpr ⟨1,by
           simp only [Submonoid.coe_one,one_mul,heq,t]⟩)
       rw [u];exact Ideal.mul_mem_left _ _ (hP (d - e) α)
     · have h0:_u D d (c*P)=0:=by rw [q0 D hc P,if_neg hle]
       have hd0:_l k (Fin D.m) D.n α d (_u D d (c*P)) (_O D d (c*P))=0:=by
         convert k8 k (Fin D.m) D.n α d
       rw [hd0];exact Ideal.zero_mem _
   have z:∀ (s:Finset ℕ),
       _l k (Fin D.m) D.n α d
         (_u D d ((∑ e∈s,(decompose (_b k (Fin D.m) D.n) r e).1)*P))
         (_O D d _)∈a9 D α:=by
     intro s
     induction s using Finset.induction_on with
     | empty =>
       have h0:_u D d ((∑ e∈(∅ : Finset ℕ),(decompose (_b k (Fin D.m) D.n) r e).1)*P)=0:=by
         simp [A5]
       have hd0:_l k (Fin D.m) D.n α d
           (_u D d ((∑ e∈(∅ : Finset ℕ),(decompose (_b k (Fin D.m) D.n) r e).1)*P))
           (_O D d _)=0:=by
         rw [val_injective_iff,_Q,h0,HomogeneousLocalization.val_zero];exact Localization.mk_zero _
       rw [hd0];exact Ideal.zero_mem _
     | insert a s has ih =>
       have y:(∑ e∈insert a s,(decompose (_b k (Fin D.m) D.n) r e).1)*P=(decompose (_b k (Fin D.m) D.n) r a).1*P+(∑ e∈s,(decompose (_b k (Fin D.m) D.n) r e).1)*P:=by
         rw [sum_insert has,add_mul]
       have v:_u D d ((∑ e∈insert a s,(decompose (_b k (Fin D.m) D.n) r e).1)*P) =
           _u D d ((decompose (_b k (Fin D.m) D.n) r a).1*P) +
           _u D d ((∑ e∈s,(decompose (_b k (Fin D.m) D.n) r e).1)*P):=by
         rw [y,D9]
       have w:_l k (Fin D.m) D.n α d
             (_u D d ((∑ e∈insert a s,(decompose (_b k (Fin D.m) D.n) r e).1)*P))
             (_O D d _) =
           _l k (Fin D.m) D.n α d
             (_u D d ((decompose (_b k (Fin D.m) D.n) r a).1*P))
             (_O D d _) +
           _l k (Fin D.m) D.n α d
             (_u D d ((∑ e∈s,(decompose (_b k (Fin D.m) D.n) r e).1)*P))
             (_O D d _):=by
         rw [← A4];simp only [v]
       rw [w];exact Ideal.add_mem _ (o a _ (decompose (_b k (Fin D.m) D.n) r a).2) ih
   have p:=z (decompose (_b k (Fin D.m) D.n) r).support;rw [m];exact p
lemma q1 [_qC f] [_iS f] (P:_s k (Fin D.m) D.n) :
   P∈h6 D↔∀ (d:ℕ) (α:Fin D.m→Fin (D.n+1)),
     _l k (Fin D.m) D.n α d (_u D d P) (_O D d P)∈a9 D α :=
 Iff.rfl
lemma K0 [_qC f] [_iS f]
   {P:_s k (Fin D.m) D.n} (hP:P∈h6 D) (e:ℕ) :
   _u D e P∈h6 D:=by
 rw [q1] at hP ⊢;intro d α;have h1:_u D d (_u D e P)=if e=d then _u D e P else 0:=m5 D (_O D e P)
 by_cases h:e=d
 · subst h
   have h2:_u D e (_u D e P)=_u D e P:=by simpa using h1
   have heq:_l k (Fin D.m) D.n α e (_u D e (_u D e P)) (_O D e _) =
       _l k (Fin D.m) D.n α e (_u D e P) (_O D e P):=by
     rw [val_injective_iff,_Q,_Q,h2]
   rw [heq];exact hP e α
 · have h2:_u D d (_u D e P)=0:=by rw [h1,if_neg h]
   have hd0:_l k (Fin D.m) D.n α d (_u D d (_u D e P))
       (_O D d _)=0:=by
     convert k8 k (Fin D.m) D.n α d
   rw [hd0];exact Ideal.zero_mem _
lemma L5 [_qC f] [_iS f]
   {d:ℕ} {P:_s k (Fin D.m) D.n} (hP:P∈_b k (Fin D.m) D.n d)
   (hvan:∀ α:Fin D.m→Fin (D.n+1),_l k (Fin D.m) D.n α d P hP∈a9 D α) :
   P∈h6 D:=by
 rw [q1];intro e α;have h1:_u D e P=if d=e then P else 0:=m5 D hP
 by_cases h:d=e
 · subst h
   have h2:_u D d P=P:=by simpa using h1
   have heq:_l k (Fin D.m) D.n α d (_u D d P) (_O D d P) =
       _l k (Fin D.m) D.n α d P hP:=by
     rw [val_injective_iff,_Q,_Q,h2]
   rw [heq];exact hvan α
 · have h2:_u D e P=0:=by rw [h1,if_neg h]
   have hd0:_l k (Fin D.m) D.n α e (_u D e P) (_O D e P)=0:=by
     convert k8 k (Fin D.m) D.n α e
   rw [hd0];exact Ideal.zero_mem _
lemma K5 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α β:ι→Fin (n+1))
   (y:Away (_b R ι n) (_a R ι n α*_a R ι n β)) :
   ∃ (M:ℕ) (b:Away (_b R ι n) (_a R ι n β)),
     (awayMap (_b R ι n) (_f R ι n α)
       (mul_comm (_a R ι n α) (_a R ι n β)) (_j R ι n β α)) ^ M*y =
     awayMap (_b R ι n) (_f R ι n α)
       (mul_comm (_a R ι n α) (_a R ι n β)) b:=by
 let fR:=awayMap (_b R ι n) (_f R ι n α)
   (mul_comm (_a R ι n α) (_a R ι n β))
 have w:_a R ι n α*_a R ι n β∈_b R ι n 2:=SetLike.GradedMul.mul_mem (_f R ι n α) (_f R ι n β)
 obtain ⟨e,Q,hQ,rfl⟩:=Away.mk_surjective (_b R ι n) w y
 have v:Q∈_b R ι n (2*e):=by simpa [smul_eq_mul,mul_comm] using hQ
 refine ⟨e,_l R ι n β (2*e) Q v,?_⟩
 change (fR (_j R ι n β α)) ^ e*_=fR (_l R ι n β (2*e) Q v);have z:(fR (_j R ι n β α)) ^ e=fR ((_j R ι n β α) ^ e):=(map_pow fR (_j R ι n β α) e).symm;rw [z,← g8 R ι n β α e];rw [val_injective_iff,val_mul];dsimp only [fR,_l];rw [awayMap_mk,awayMap_mk,val_mk,val_mk,val_mk,Localization.mk_mul,mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨1,?_⟩
 simp only [Submonoid.coe_one,Submonoid.coe_mul,one_mul];ring
lemma S6 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α β:ι→Fin (n+1))
   (z:Away (_b R ι n) (_a R ι n β))
   (hz:awayMap (_b R ι n) (_f R ι n α)
     (mul_comm (_a R ι n α) (_a R ι n β)) z=0) :
   ∃ K:ℕ,(_j R ι n β α) ^ K*z=0:=by
 obtain ⟨k,P,hP,rfl⟩:=Away.mk_surjective
   (_b R ι n) (_f R ι n β) z
 have v:P∈_b R ι n k:=by simpa using hP
 rw [awayMap_mk,val_injective_iff,val_mk,HomogeneousLocalization.val_zero,← Localization.mk_zero (1:_sP (_a R ι n α*_a R ι n β)),mk_eq_mk_iff] at hz
 obtain ⟨⟨c,N,hN⟩,hc⟩:=r_iff_exists.mp hz
 simp only [Submonoid.coe_one,one_mul,mul_zero] at hc
 refine ⟨N+k,?_⟩
 rw [← g8 R ι n β α (N+k),val_injective_iff,val_mul,_Q,val_mk,HomogeneousLocalization.val_zero,Localization.mk_mul,← Localization.mk_zero (1:_sP (_a R ι n β)),mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨⟨_a R ι n β ^ N,⟨N,rfl⟩⟩,?_⟩
 simp only [Submonoid.coe_one,one_mul,mul_zero]
 have w:_a R ι n β ^ N*(_a R ι n α ^ (N+k)*P)=c*(P*_a R ι n α ^ k):=by
   rw [← hN];ring
 rw [w,hc]
lemma z5 {A B:Type*} [_cR A] [_cR B]
   (f:A →+* B) (s:A) (J:Ideal A)
   (hsurj:∀ y:B,∃ (M:ℕ) (b:A),(f s) ^ M*y=f b)
   (hker:∀ a:A,f a=0→∃ K:ℕ,s ^ K*a=0)
   {z:A} (hz:f z∈Ideal.map f J) :
   ∃ N:ℕ,s ^ N*z∈J:=by
 classical
 rw [Ideal.map,Ideal.span,Submodule.mem_span_set] at hz
 rcases hz with ⟨c,t,j⟩
 choose M b hMb using fun (y:c.support)=>hsurj (c y.1)
 have m:∀ y:c.support,∃ a∈J,f a=y.1:=fun y =>
   t (Finset.mem_coe.mpr y.2)
 choose aJ haJ_mem haJ_eq using m
 let v:=c.support.attach.sup M;let w:A:=∑ y∈c.support.attach,s ^ (v - M y)*b y*aJ y;have p:w∈J:=Ideal.sum_mem _ fun y _=>Ideal.mul_mem_left _ _ (haJ_mem y)
 have u:f (s ^ v*z)=f w:=by
   rw [map_mul,map_pow,← j,Finsupp.sum,mul_sum,map_sum,← Finset.sum_attach (s:=c.support)];apply sum_congr rfl;intro y _;have hle:M y ≤ v:=Finset.le_sup (Finset.mem_attach _ y);change (f s) ^ v*(c y.1*y.1)=f (s ^ (v - M y)*b y*aJ y);rw [map_mul,map_mul,map_pow,← hMb y,haJ_eq y]
   calc (f s) ^ v*(c y.1*y.1)
     _ = ((f s) ^ (v - M y)*(f s) ^ M y)*(c y.1*y.1):=by
         rw [← pow_add,Nat.sub_add_cancel hle]
     _ = (f s) ^ (v - M y)*((f s) ^ M y*c y.1)*y.1:=by ring
 have o:f (s ^ v*z - w)=0:=by
   rw [map_sub,u,sub_self]
 obtain ⟨K,hK⟩:=hker (s ^ v*z - w) o
 refine ⟨K+v,?_⟩
 have heq:s ^ (K+v)*z=s ^ K*w:=by
   rw [pow_add,mul_assoc];exact sub_eq_zero.mp (by rw [← mul_sub];exact hK)
 rw [heq];exact Ideal.mul_mem_left _ _ p
lemma v3 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α β:ι→Fin (n+1))
   (J:Ideal (Away (_b R ι n) (_a R ι n β)))
   (z:Away (_b R ι n) (_a R ι n β))
   (hz:awayMap (_b R ι n) (_f R ι n α)
       (mul_comm (_a R ι n α) (_a R ι n β)) z ∈
     Ideal.map (awayMap (_b R ι n) (_f R ι n α)
       (mul_comm (_a R ι n α) (_a R ι n β))) J) :
   ∃ N:ℕ,(_j R ι n β α) ^ N*z∈J :=
 z5
   (awayMap (_b R ι n) (_f R ι n α)
     (mul_comm (_a R ι n α) (_a R ι n β)))
   (_j R ι n β α) J
   (K5 R ι n α β)
   (S6 R ι n α β) hz
lemma u7 [_qC f] [_iS f]
   (α:Fin D.m→Fin (D.n+1))
   {x:Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)}
   (hx:x∈a9 D α) :
   ∃ (d:ℕ) (P:_s k (Fin D.m) D.n) (hP:P∈_b k (Fin D.m) D.n d),P∈h6 D∧_l k (Fin D.m) D.n α d P hP=x:=by
 obtain ⟨d₀,P₀,hP₀',qe⟩:=Away.mk_surjective
   (_b k (Fin D.m) D.n) (_f k (Fin D.m) D.n α) x
 have hP₀:P₀∈_b k (Fin D.m) D.n d₀:=by simpa using hP₀'
 have t:_l k (Fin D.m) D.n α d₀ P₀ hP₀=x:=qe
 have b:∀ β:Fin D.m→Fin (D.n+1),
     ∃ N:ℕ,(_j k (Fin D.m) D.n β α) ^ N*_l k (Fin D.m) D.n β d₀ P₀ hP₀ ∈
       a9 D β:=by
   intro β;let Uα:=_o k (Fin D.m) D.n α;let Uβ:=_o k (Fin D.m) D.n β
   have qg:Proj.basicOpen (_b k (Fin D.m) D.n)
       (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β)=Uα.1⊓Uβ.1 :=
     Proj.basicOpen_mul (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α) (_a k (Fin D.m) D.n β)
   have o:IsAffineOpen (Uα.1⊓Uβ.1):=by
     rw [← qg]
     exact Proj.isAffineOpen_basicOpen (_b k (Fin D.m) D.n)
       (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β)
       (SetLike.GradedMul.mul_mem (_f k (Fin D.m) D.n α)
         (_f k (Fin D.m) D.n β)) (by norm_num)
   let Uαβ:(W D).affineOpens:=⟨Uα.1⊓Uβ.1,o⟩
   let fL:=awayMap (_b k (Fin D.m) D.n) (_f k (Fin D.m) D.n β)
     (rfl:_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β =
       _a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β)
   let fR:=awayMap (_b k (Fin D.m) D.n) (_f k (Fin D.m) D.n α)
     (mul_comm (_a k (Fin D.m) D.n α) (_a k (Fin D.m) D.n β))
   let w:_cO (Away (_b k (Fin D.m) D.n)
         (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β))⟶Γ(W D,Uαβ.1) :=
     awayToSection (_b k (Fin D.m) D.n)
       (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β) ≫
       (W D).presheaf.map (_eH qg.symm).op
   have p:IsIso w:=by
     have h1:awayToSection (_b k (Fin D.m) D.n)
         (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β) =
         (Proj.basicOpenIsoAway (_b k (Fin D.m) D.n)
           (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β)
           (SetLike.GradedMul.mul_mem (_f k (Fin D.m) D.n α)
             (_f k (Fin D.m) D.n β)) (by omega)).hom :=
       (basicOpenIsoAway_hom _ _ _ _).symm
     dsimp only [w];rw [h1];infer_instance
   have hL:(_m k (Fin D.m) D.n α).hom≫(W D).presheaf.map (_hO (inf_le_left:Uαβ.1 ≤ Uα.1)).op =
       _oH fL≫w:=by
     dsimp only [_m,w]
     rw [basicOpenIsoAway_hom,← _cA,Proj.awayMap_awayToSection (_b k (Fin D.m) D.n) (_f k (Fin D.m) D.n β) rfl,
       _cA,← Functor.map_comp]
     congr 2
   have hR:(_m k (Fin D.m) D.n β).hom≫(W D).presheaf.map (_hO (inf_le_right:Uαβ.1 ≤ Uβ.1)).op =
       _oH fR≫w:=by
     dsimp only [_m,w]
     rw [basicOpenIsoAway_hom,← _cA,
       Proj.awayMap_awayToSection (_b k (Fin D.m) D.n) (_f k (Fin D.m) D.n α)
         (mul_comm _ _),
       _cA,← Functor.map_comp]
     congr 2
   have h:Ideal.map fL (a9 D α)=Ideal.map fR (a9 D β):=by
     have m:=(_iB w).mp p
     have h1:Ideal.map w.hom (Ideal.map fL (a9 D α))=Ideal.map w.hom (Ideal.map fR (a9 D β)):=by
       rw [Ideal.map_map,Ideal.map_map]
       have qc:w.hom.comp fL =
           ((W D).presheaf.map (_hO (inf_le_left:Uαβ.1 ≤ Uα.1)).op).hom.comp
             (_m k (Fin D.m) D.n α).hom.hom :=
         (_cG CommRingCat.Hom.hom hL).symm
       have qb:w.hom.comp fR =
           ((W D).presheaf.map (_hO (inf_le_right:Uαβ.1 ≤ Uβ.1)).op).hom.comp
             (_m k (Fin D.m) D.n β).hom.hom :=
         (_cG CommRingCat.Hom.hom hR).symm
       rw [qc,qb,← Ideal.map_map,← Ideal.map_map,w7 D α,w7 D β];have qh:Uαβ ≤ Uα:=show Uαβ.1 ≤ Uα.1 from inf_le_left;have qj:Uαβ ≤ Uβ:=show Uαβ.1 ≤ Uβ.1 from inf_le_right
       exact (Scheme.IdealSheafData.map_ideal (pZ D).ker qh).trans
         (Scheme.IdealSheafData.map_ideal (pZ D).ker qj).symm
     ext y;constructor
     · intro hy
       have hy':=Ideal.mem_map_of_mem w.hom hy;rw [h1] at hy'
       rcases (Ideal.mem_map_iff_of_surjective _ m.2).mp hy' with ⟨z,hz,qi⟩
       exact m.1 qi ▸ hz
     · intro hy
       have hy':=Ideal.mem_map_of_mem w.hom hy;rw [← h1] at hy'
       rcases (Ideal.mem_map_iff_of_surjective _ m.2).mp hy' with ⟨z,hz,qi⟩
       exact m.1 qi ▸ hz
   have c:fL (_l k (Fin D.m) D.n α d₀ P₀ hP₀)∈Ideal.map fR (a9 D β):=by
     rw [← h];exact Ideal.mem_map_of_mem fL (t.symm ▸ hx)
   have qa:fR (_l k (Fin D.m) D.n β d₀ P₀ hP₀)∈Ideal.map fR (a9 D β):=by
     rcases (o2 k (Fin D.m) D.n α β).pow d₀ with ⟨u,qd⟩
     have h1:fR (_l k (Fin D.m) D.n β d₀ P₀ hP₀) =
         (↑u⁻¹:Away (_b k (Fin D.m) D.n)
           (_a k (Fin D.m) D.n α*_a k (Fin D.m) D.n β)) *
           fL (_l k (Fin D.m) D.n α d₀ P₀ hP₀):=by
       have qk:=n3 k (Fin D.m) D.n α β d₀ P₀ hP₀;rw [← qd] at qk
       exact (Units.inv_mul_cancel_left u (fR (_l k (Fin D.m) D.n β d₀ P₀ hP₀))).symm.trans
         (_cG ((u⁻¹:Units _).val*·) qk.symm)
     rw [h1];exact Ideal.mul_mem_left _ _ c
   exact v3 k (Fin D.m) D.n α β (a9 D β) _ qa
 choose N hN using b
 let v:=Finset.univ.sup N;have j:_a k (Fin D.m) D.n α ^ v*P₀∈_b k (Fin D.m) D.n (v+d₀):=SetLike.GradedMul.mul_mem (h7 k (Fin D.m) D.n α v) hP₀
 refine ⟨v+d₀,_a k (Fin D.m) D.n α ^ v*P₀,j,?_,?_⟩
 · refine L5 D j fun β=>?_
   rw [A9 k (Fin D.m) D.n α β v d₀ P₀ hP₀];have hle:N β ≤ v:=Finset.le_sup (_fU β)
   have qf:(_j k (Fin D.m) D.n β α) ^ v*_l k (Fin D.m) D.n β d₀ P₀ hP₀ =
       (_j k (Fin D.m) D.n β α) ^ (v - N β)*((_j k (Fin D.m) D.n β α) ^ N β*_l k (Fin D.m) D.n β d₀ P₀ hP₀):=by
     rw [val_injective_iff];simp only [val_mul,HomogeneousLocalization.val_pow];rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hle]
   rw [qf];exact Ideal.mul_mem_left _ _ (hN β)
 · rw [O0 k (Fin D.m) D.n α v d₀ P₀ hP₀,t]
lemma _au [_iS f]:_nE (Z D):=by
 let i0:Fin D.m:=⟨0,by have:=D.hm;omega⟩
 have w:=D.hU_ne i0
 have hnt:Nontrivial Γ(X,(D.U i0).1):=by
   obtain ⟨x,hx⟩:=w
   let Q:PrimeSpectrum Γ(X,(D.U i0).1):=(D.U i0).2.isoSpec.hom ⟨x,hx⟩
   exact ⟨⟨0,1,fun h=>Q.isPrime.ne_top
     (Ideal.eq_top_of_isUnit_mem Q.asIdeal (h ▸ Ideal.zero_mem _) isUnit_one)⟩⟩
 have u:=o9 D;rw [isSchemeTheoreticallyDominant_iff] at u
 have v:RingHom.ker ((qZ D).app (D.U i0).1).hom=⊥:=by
   have h1:=_cG (fun I:X.IdealSheafData=>I.ideal (D.U i0)) u;rwa [Scheme.Hom.ker_apply (qZ D) (D.U i0),Scheme.IdealSheafData.ideal_bot] at h1
 have hinj:_fJ ((qZ D).app (D.U i0).1).hom:=(RingHom.injective_iff_ker_eq_bot _).mpr v
 by_contra hempty
 rw [not_nonempty_iff] at hempty
 have y:((qZ D).app (D.U i0).1).hom 0=((qZ D).app (D.U i0).1).hom 1 :=
   TopCat.Presheaf.section_ext (Z D).sheaf (qZ D ⁻¹ᵁ (D.U i0).1) _ _ fun z _ =>
     False.elim (hempty.false z)
 exact zero_ne_one (hinj y)
lemma C2 [_qC f] [_iS f]
   {P:_s k (Fin D.m) D.n} (hP0:P∈_b k (Fin D.m) D.n 0) (hne:P≠0) :
   P ∉ h6 D:=by
 intro hmem;let e0:=_i k (Fin D.m) D.n;let c:k:=e0.symm ⟨P,hP0⟩
 have h:c≠0:=by
   intro hc0;apply hne;have h1:(⟨P,hP0⟩:_b k (Fin D.m) D.n 0)=e0 c:=(e0.apply_symm_apply _).symm;rw [hc0,map_zero] at h1;exact _cG Subtype.val h1
 have u:IsUnit P:=by
   have qa:P*(e0 c⁻¹).1=1:=by
     have h1:(⟨P,hP0⟩:_b k (Fin D.m) D.n 0)*e0 c⁻¹=1:=by
       have h2:(⟨P,hP0⟩:_b k (Fin D.m) D.n 0)=e0 c:=(e0.apply_symm_apply _).symm;rw [h2,← map_mul,mul_inv_cancel₀ h,map_one]
     exact _cG Subtype.val h1
   exact isUnit_iff_exists_inv.mpr ⟨(e0 c⁻¹).1,qa⟩
 have p:(1:_s k (Fin D.m) D.n)∈h6 D:=Ideal.eq_top_of_isUnit_mem _ hmem u ▸ Submodule.mem_top
 obtain ⟨z⟩:=_au D
 have v:pZ D z∈⨆ α:Fin D.m→Fin (D.n+1),(_o k (Fin D.m) D.n α:(W D).Opens):=by
   rw [e7];trivial
 rw [_mS] at v
 rcases v with ⟨α,hα⟩
 have o:(1:Away (_b k (Fin D.m) D.n)
     (_a k (Fin D.m) D.n α))∈a9 D α:=by
   have j:(1:_s k (Fin D.m) D.n)∈_b k (Fin D.m) D.n 0:=SetLike.GradedOne.one_mem
   have t:_u D 0 1=1:=by
     rw [m5 D j];simp
   have y:_l k (Fin D.m) D.n α 0 (_u D 0 1) (_O D 0 1)=1:=by
     rw [val_injective_iff,_Q,HomogeneousLocalization.val_one,t,← map_one (algebraMap (_s k (Fin D.m) D.n) (_lAy (_a k (Fin D.m) D.n α))),← Localization.mk_one_eq_algebraMap]
     exact mk_eq_mk_iff.mpr (r_iff_exists.mpr ⟨1,by simp⟩)
   rw [← y];exact (q1 D 1).mp p 0 α
 have m:((pZ D).app (_o k (Fin D.m) D.n α).1) 1=0:=by
   have b:(1:Γ(W D,(_o k (Fin D.m) D.n α).1)) ∈
       (pZ D).ker.ideal (_o k (Fin D.m) D.n α):=by
     have hm:=Ideal.mem_map_of_mem (_m k (Fin D.m) D.n α).hom.hom o;rwa [map_one,w7 D α] at hm
   rwa [Scheme.Hom.ker_apply (pZ D) (_o k (Fin D.m) D.n α),RingHom.mem_ker] at b
 have qb:(1:Γ(Z D,pZ D ⁻¹ᵁ (_o k (Fin D.m) D.n α).1))=0:=by
   rw [← map_one ((pZ D).app (_o k (Fin D.m) D.n α).1).hom];exact m
 have w:(Z D).presheaf.germ (pZ D ⁻¹ᵁ (_o k (Fin D.m) D.n α).1) z hα 1=(Z D).presheaf.germ (pZ D ⁻¹ᵁ (_o k (Fin D.m) D.n α).1) z hα 0:=by
   rw [qb]
 rw [map_one,map_zero] at w;exact one_ne_zero w
structure Q3 [_qC f] [_iS f] where
 r:ℕ
 d:Fin r→ℕ
 hd:∀ a:Fin r,1 ≤ d a
 F:Fin r→_s k (Fin D.m) D.n
 hF_deg:∀ a:Fin r,F a∈_b k (Fin D.m) D.n (d a)
 hF_mem:∀ a:Fin r,F a∈h6 D
 hF_span:∀ α:Fin D.m→Fin (D.n+1),
   Ideal.span (Set.range fun a:Fin r=>_l k (Fin D.m) D.n α (d a) (F a) (hF_deg a))=a9 D α
 hF_ideal:n7 k (Fin D.m) D.n d F hF_deg=(pZ D).ker
lemma X4 [_qC f] [_iS f]:_nE (Q3 D):=by
 classical
 have:IsNoetherianRing (_s k (Fin D.m) D.n):=J7 D
 have qt:(h6 D).FG:=IsNoetherian.noetherian (h6 D)
 obtain ⟨s,g,o⟩:=Submodule.fg_iff_exists_fin_generating_family.mp qt
 have hg_mem:∀ j:Fin s,g j∈h6 D:=fun j=>by
   rw [← o];exact Submodule.subset_span ⟨j,rfl⟩
 let w:Finset (Fin s × ℕ) :=
   Finset.univ.biUnion fun j =>
     ((decompose (_b k (Fin D.m) D.n) (g j)).support).image (fun e=>(j,e))
 let r:=w.card;let v:Fin r ≃ w:=(Fintype.equivFinOfCardEq (Fintype.card_coe w)).symm;let d:Fin r→ℕ:=fun a=>(v a).1.2;let F:Fin r→_s k (Fin D.m) D.n:=fun a=>_u D (d a) (g (v a).1.1);have hF_deg:∀ a:Fin r,F a∈_b k (Fin D.m) D.n (d a):=fun a=>_O D _ _
 have hF_mem:∀ a:Fin r,F a∈h6 D:=fun a =>
   K0 D (hg_mem (v a).1.1) (d a)
 have ql:∀ a:Fin r,F a≠0:=by
   intro a;have hmem:(v a).1∈w:=(v a).2;simp only [w,Finset.mem_biUnion,_fU,true_and,Finset.mem_image] at hmem
   rcases hmem with ⟨j,e,qa,qr⟩
   have hj:j=(v a).1.1:=_cG Prod.fst qr;have he:e=(v a).1.2:=_cG Prod.snd qr;subst hj;subst he;intro h0;have qm:=DFinsupp.mem_support_iff.mp qa;apply qm;exact _sE h0
 have hd:∀ a:Fin r,1 ≤ d a:=by
   intro a
   by_contra hlt
   have hd0:d a=0:=by omega
   have qi:F a∈_b k (Fin D.m) D.n 0:=hd0 ▸ hF_deg a;exact C2 D qi (ql a) (hF_mem a)
 have z:Ideal.span (Set.range F)=h6 D:=by
   apply le_antisymm
   · rw [Ideal.span_le]
     rintro _ ⟨a,rfl⟩;exact hF_mem a
   · rw [← o,Submodule.span_le]
     rintro _ ⟨j,rfl⟩
     have qp:g j=∑ e∈(decompose (_b k (Fin D.m) D.n) (g j)).support,
         _u D e (g j) :=
       (DirectSum.sum_support_decompose (_b k (Fin D.m) D.n) (g j)).symm
     rw [qp]
     refine Ideal.sum_mem _ fun e he=>?_
     have qh:(j,e)∈w:=by
       simp only [w,Finset.mem_biUnion,_fU,true_and,Finset.mem_image];exact ⟨j,e,he,rfl⟩
     let a:=v.symm ⟨(j,e),qh⟩
     have qs:F a=_u D e (g j):=by
       dsimp only [F,d,a];rw [Equiv.apply_symm_apply]
     rw [← qs];exact Ideal.subset_span ⟨a,rfl⟩
 have hF_span:∀ α:Fin D.m→Fin (D.n+1),
     Ideal.span (Set.range fun a:Fin r=>_l k (Fin D.m) D.n α (d a) (F a) (hF_deg a))=a9 D α:=by
   intro α;apply le_antisymm
   · rw [Ideal.span_le]
     rintro _ ⟨a,rfl⟩
     have qd:_u D (d a) (F a)=F a:=by
       rw [m5 D (hF_deg a)];simp
     have h1:=(q1 D (F a)).mp (hF_mem a) (d a) α
     have qe:_l k (Fin D.m) D.n α (d a) (F a) (hF_deg a) =
         _l k (Fin D.m) D.n α (d a) (_u D (d a) (F a)) (_O D (d a) (F a)):=by
       rw [val_injective_iff,_Q,_Q,qd]
     dsimp only;rwa [qe]
   · intro x hx
     obtain ⟨e,P,qn,qb,rfl⟩:=u7 D α hx
     rw [← z,Ideal.span,Submodule.mem_span_range_iff_exists_fun] at qb
     rcases qb with ⟨Q,qg⟩
     have qo:P=∑ a:Fin r,_u D e (Q a*F a):=by
       have m:∀ (t:Finset (Fin r)) (u:Fin r→_s k (Fin D.m) D.n),
           _u D e (∑ a∈t,u a)=∑ a∈t,_u D e (u a):=by
         intro t u
         induction t using Finset.induction_on with
         | empty=>simp [A5]
         | insert a t hat ih=>rw [sum_insert hat,D9,ih,sum_insert hat]
       have h1:_u D e P=P:=by rw [m5 D qn];simp
       rw [← h1,← qg];simpa [smul_eq_mul] using m Finset.univ (fun a=>Q a*F a)
     have p:∀ (t:Finset (Fin r)) (u:Fin r→_s k (Fin D.m) D.n)
         (hu:∀ a∈t,u a∈_b k (Fin D.m) D.n e),
         _l k (Fin D.m) D.n α e (∑ a∈t,u a) (sum_mem hu)=∑ a∈t.attach,_l k (Fin D.m) D.n α e (u a.1) (hu a.1 a.2):=by
       intro t
       induction t using Finset.induction_on with
       | empty =>
         intro u hu;simp [k8]
       | insert a t hat ih =>
         intro u hu;have h1:(∑ b∈insert a t,u b)=u a+∑ b∈t,u b:=sum_insert hat;have qj:(∑ b∈t,u b)∈_b k (Fin D.m) D.n e:=sum_mem fun b hb=>hu b (Finset.mem_insert_of_mem hb)
         have h2:_l k (Fin D.m) D.n α e (∑ b∈insert a t,u b) (sum_mem hu) =
             _l k (Fin D.m) D.n α e (u a) (hu a (Finset.mem_insert_self a t)) +
             _l k (Fin D.m) D.n α e (∑ b∈t,u b) qj:=by
           rw [← A4];congr 1
         rw [h2,ih u (fun b hb=>hu b (Finset.mem_insert_of_mem hb))];rw [Finset.attach_insert,sum_insert (by simp [hat]),Finset.sum_image (fun x _ y _ hxy=>_sE (Subtype.mk.inj hxy))]
     have h:_l k (Fin D.m) D.n α e P qn =
         ∑ a:Fin r,_l k (Fin D.m) D.n α e (_u D e (Q a*F a))
           (_O D e _):=by
       have c:(∑ a:Fin r,_u D e (Q a*F a))∈_b k (Fin D.m) D.n e:=sum_mem fun a _=>_O D e _
       have h1:_l k (Fin D.m) D.n α e P qn =
           _l k (Fin D.m) D.n α e (∑ a:Fin r,_u D e (Q a*F a)) c:=by
         rw [val_injective_iff,_Q,_Q];congr 1
       rw [h1,p Finset.univ (fun a=>_u D e (Q a*F a))
         (fun a _=>_O D e _)]
       exact Finset.sum_attach (s:=Finset.univ)
         (f:=fun a=>_l k (Fin D.m) D.n α e (_u D e (Q a*F a))
           (_O D e _))
     rw [h]
     refine Ideal.sum_mem _ fun a _=>?_
     rw [mul_comm (Q a) (F a)]
     by_cases hle:d a ≤ e
     · have qc:_u D e (F a*Q a)=F a*_u D (e - d a) (Q a):=by
         rw [q0 D (hF_deg a) (Q a),if_pos hle]
       have qk:d a+(e - d a)=e:=Nat.add_sub_cancel' hle
       have qf:_l k (Fin D.m) D.n α e (_u D e (F a*Q a))
           (_O D e _) =
           _l k (Fin D.m) D.n α (d a) (F a) (hF_deg a) *
             _l k (Fin D.m) D.n α (e - d a) (_u D (e - d a) (Q a))
               (_O D _ _):=by
         rw [← u0 k (Fin D.m) D.n α (hF_deg a) (_O D _ _)];rw [val_injective_iff,_Q,_Q];congr 1
         · exact _sE (by rw [qk])
       rw [qf];exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a,rfl⟩)
     · have qq:_u D e (F a*Q a)=0:=by
         rw [q0 D (hF_deg a) (Q a),if_neg hle]
       have hd0:_l k (Fin D.m) D.n α e (_u D e (F a*Q a))
           (_O D e _)=0:=by
         convert k8 k (Fin D.m) D.n α e
       rw [hd0];exact Ideal.zero_mem _
 have hF_ideal:n7 k (Fin D.m) D.n d F hF_deg=(pZ D).ker:=by
   apply Scheme.IdealSheafData.ext_of_iSup_eq_top (_o k (Fin D.m) D.n)
     (e7 k (Fin D.m) D.n)
   intro α;rw [t5,hF_span α,w7 D α]
 exact ⟨⟨r,d,hd,F,hF_deg,hF_mem,hF_span,hF_ideal⟩⟩
end HomogEquationsOfZ
end N3
namespace N4
open N0 N1 N2 N3
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section ProjAppHelpers
lemma Z8 {X Y:Scheme.{u}} {f g:X⟶Y} (h:f=g) (U:Y.Opens) :
   f.app U≫X.presheaf.map (_eH (by rw [h]:g ⁻¹ᵁ U=f ⁻¹ᵁ U)).op=g.app U:=by
 subst h;simp
lemma U9 {R S:CommRingCat.{u}} {a b:R⟶S} (h:Spec.map a=Spec.map b) :
   a=b:=by
 have h1:=_cG (fun m=>(_gS R).inv≫m.appTop≫(_gS S).hom) h;simpa only [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc] using h1
lemma X0 (R:CommRingCat.{u}) :
   (Spec R).toSpecΓ=Spec.map (_gS R).hom :=
 Scheme.isoSpec_Spec_hom R
lemma p3 {Y:Scheme.{u}} (U:Y.Opens) :
   U.ι.app U≫U.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self U).symm).op=U.topIso.inv:=by
 change Y.presheaf.map _≫Y.presheaf.map _=Y.presheaf.map _;exact (Y.presheaf.map_comp _ _).symm.trans (_cG Y.presheaf.map (_sEl _ _))
lemma L3 {X Y:Scheme.{u}} (f:X⟶Y) (U:Y.Opens)
   (V:X.Opens) (hpre:f ⁻¹ᵁ U=V) :
   ((_q hpre.symm).hom≫(f ∣_ U))≫U.toSpecΓ=V.toSpecΓ≫Spec.map (f.app U≫X.presheaf.map (_eH hpre.symm).op):=by
 let g:V.toScheme⟶U.toScheme:=(_q hpre.symm).hom≫(f ∣_ U)
 have hgι:g≫U.ι=V.ι≫f:=by
   dsimp only [g];rw [_cA,_mR,← _cA,_x]
 change g≫U.toScheme.toSpecΓ≫Spec.map U.topIso.inv =
   (V.toScheme.toSpecΓ≫Spec.map V.topIso.inv)≫Spec.map (f.app U≫X.presheaf.map (_eH hpre.symm).op)
 rw [← _cA,Scheme.toSpecΓ_naturality g,_cA,_cA,← _sMc,← _sMc];congr 2;have h1:=p3 U;have h2:=p3 V;have h3:(V.ι≫f).app U=f.app U≫V.ι.app (f ⁻¹ᵁ U):=_sC V.ι f U;have h4:(g≫U.ι).app U=U.ι.app U≫g.app (U.ι ⁻¹ᵁ U):=_sC g U.ι U;have h5:(g≫U.ι).app U≫V.toScheme.presheaf.map (_eH (by rw [hgι])).op=(V.ι≫f).app U:=Z8 hgι U
 have w:(g≫U.ι) ⁻¹ᵁ U=⊤:=by
   ext x;change U.ι (g x)∈U↔True;have o:U.ι (g x)=f (V.ι x):=_cG (fun m:V.toScheme⟶Y=>m x) hgι;rw [o];exact iff_true_intro ((SetLike.ext_iff.mp hpre (V.ι x)).mpr x.2)
 have v:g ⁻¹ᵁ (U.ι ⁻¹ᵁ U)=⊤:=w
 have t:U.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self U).symm).op≫g.appTop=g.app (U.ι ⁻¹ᵁ U)≫V.toScheme.presheaf.map (_eH v.symm).op:=by
   have:=g.naturality (_eH (Scheme.Opens.ι_preimage_self U).symm).op
   exact this.trans (by congr 2)
 have p:X.presheaf.map (_eH hpre.symm).op≫V.ι.app V =
     V.ι.app (f ⁻¹ᵁ U)≫V.toScheme.presheaf.map
       (_eH (show V.ι ⁻¹ᵁ (f ⁻¹ᵁ U)=V.ι ⁻¹ᵁ V from by rw [hpre]).symm).op:=by
   have:=V.ι.naturality (_eH hpre.symm).op
   exact this.trans (by congr 2)
 have y:U.topIso.inv≫g.appTop=(g≫U.ι).app U≫V.toScheme.presheaf.map (_eH w.symm).op:=by
   rw [← h1,_cA,t,← _cA];exact _cG (·≫V.toScheme.presheaf.map (_eH w.symm).op) h4.symm
 have z:V.toScheme.presheaf.map (_eH w.symm).op=V.toScheme.presheaf.map (_eH (by rw [hgι]:(V.ι≫f) ⁻¹ᵁ U=(g≫U.ι) ⁻¹ᵁ U)).op ≫
     V.toScheme.presheaf.map (_eH (show (V.ι≫f) ⁻¹ᵁ U=V.ι ⁻¹ᵁ V from by
       change V.ι ⁻¹ᵁ (f ⁻¹ᵁ U)=V.ι ⁻¹ᵁ V;rw [hpre]).symm).op ≫
     V.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self V).symm).op:=by
   rw [← V.toScheme.presheaf.map_comp,← V.toScheme.presheaf.map_comp];exact _cG V.toScheme.presheaf.map (_sEl _ _)
 rw [y,z,← _cA ((g≫U.ι).app U),h5,h3]
 erw [_cA (f.app U),← _cA (V.ι.app (f ⁻¹ᵁ U)),← p,
   _cA (X.presheaf.map _),h2,_cA]
lemma v8 {A B σ τ:Type u} [_cR A] [_cR B]
   [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
   {𝒜:ℕ→σ} {ℬ:ℕ→τ} [GradedRing 𝒜] [GradedRing ℬ]
   (f:𝒜 →+*ᵍ ℬ)
   (hf:irrelevant ℬ ≤ HomogeneousIdeal.map f (irrelevant 𝒜))
   {d:ℕ} (hd:0 < d) (s:A) (hs:s∈𝒜 d) :
   awayToSection 𝒜 s≫(Proj.map f hf).app (Proj.basicOpen 𝒜 s)≫(Proj ℬ).presheaf.map (_eH (Proj.map_preimage_basicOpen f hf s).symm).op =
     _oH (Away.map f s)≫awayToSection ℬ (f s):=by
 let U:=Proj.basicOpen 𝒜 s;let V:=Proj.basicOpen ℬ (f s);have hpre:Proj.map f hf ⁻¹ᵁ U=V:=Proj.map_preimage_basicOpen f hf s;let g:V.toScheme⟶U.toScheme:=(_q hpre.symm).hom≫(Proj.map f hf ∣_ U)
 have hgι:g≫U.ι=V.ι≫Proj.map f hf:=by
   dsimp only [g];rw [_cA,_mR,← _cA,_x]
 let eU:=Proj.basicOpenIsoSpec 𝒜 s hs hd;let eV:=Proj.basicOpenIsoSpec ℬ (f s) (f.map_mem hs) hd
 have hcomm:eV.inv≫g=Spec.map (_oH (Away.map f s))≫eU.inv:=by
   have:Mono U.ι:=inferInstance
   apply (_cM U.ι).mp;rw [_cA,hgι,← _cA];change Proj.awayι ℬ (f s) (f.map_mem hs) hd≫Proj.map f hf=Spec.map (_oH (Away.map f s))≫Proj.awayι 𝒜 s hs hd;exact Proj.awayι_comp_map f hf hd s hs
 have w:g≫eU.hom=eV.hom≫Spec.map (_oH (Away.map f s)):=by
   rw [← Iso.inv_comp_eq,← _cA,hcomm,_cA,Iso.inv_hom_id,_cC]
 have t:eU.hom=U.toSpecΓ≫Spec.map (awayToSection 𝒜 s):=Proj.basicOpenIsoSpec_hom 𝒜 s hs hd;have y:eV.hom=V.toSpecΓ≫Spec.map (awayToSection ℬ (f s)):=Proj.basicOpenIsoSpec_hom ℬ (f s) (f.map_mem hs) hd
 rw [t,y,← _cA g,L3 (Proj.map f hf) U V hpre,
   _cA,_cA,← _sMc,← _sMc] at w
 have hiso_toSpecΓ:IsIso V.toSpecΓ:=by
   have v:IsIso (awayToSection ℬ (f s)):=by
     have:=(Proj.basicOpenIsoAway ℬ (f s) (f.map_mem hs) hd).isIso_hom
     rwa [basicOpenIsoAway_hom] at this
   have:IsIso (Spec.map (awayToSection ℬ (f s))):=inferInstance
   have:IsIso (V.toSpecΓ≫Spec.map (awayToSection ℬ (f s))):=by
     rw [← y];infer_instance
   exact IsIso.of_isIso_comp_right V.toSpecΓ (Spec.map (awayToSection ℬ (f s)))
 have z:Spec.map (awayToSection 𝒜 s≫((Proj.map f hf).app U≫(Proj ℬ).presheaf.map (_eH hpre.symm).op)) =
     Spec.map (_oH (Away.map f s)≫awayToSection ℬ (f s)) :=
   (_cE V.toSpecΓ).mp w
 simpa only [_cA] using U9 z
lemma B4 {A σ:Type u} [_cR A]
   [SetLike σ A] [AddSubgroupClass σ A] {𝒜:ℕ→σ} [GradedRing 𝒜]
   {d:ℕ} (hd:0 < d) (s:A) (hs:s∈𝒜 d) :
   (_gS (_cO (𝒜 0))).inv≫(toSpecZero 𝒜).appTop≫(Proj 𝒜).presheaf.map (_hO le_top:Proj.basicOpen 𝒜 s⟶⊤).op =
     _oH (fromZeroRingHom 𝒜 (_sP s))≫awayToSection 𝒜 s:=by
 let U:=Proj.basicOpen 𝒜 s;let R₀:=_cO (𝒜 0);let eU:=Proj.basicOpenIsoSpec 𝒜 s hs hd
 have hcomm:U.ι≫toSpecZero 𝒜=eU.hom≫Spec.map (_oH (fromZeroRingHom 𝒜 (_sP s))):=by
   rw [← Iso.inv_comp_eq];exact Proj.awayι_toSpecZero 𝒜 s hs hd
 have t:eU.hom=U.toSpecΓ≫Spec.map (awayToSection 𝒜 s):=Proj.basicOpenIsoSpec_hom 𝒜 s hs hd;rw [t,_cA,← _sMc] at hcomm
 have z:U.ι≫toSpecZero 𝒜 =
     U.toSpecΓ≫Spec.map ((_gS R₀).inv≫(toSpecZero 𝒜).appTop≫(Proj 𝒜).presheaf.map (_hO le_top:U⟶⊤).op):=by
   have y:=Scheme.toSpecΓ_naturality (U.ι≫toSpecZero 𝒜)
   have h1:(U.ι≫toSpecZero 𝒜)≫Spec.map (_gS R₀).hom=U.toScheme.toSpecΓ≫Spec.map (U.ι≫toSpecZero 𝒜).appTop:=by
     rw [← X0 R₀];exact y
   have h2:U.ι≫toSpecZero 𝒜=U.toScheme.toSpecΓ≫Spec.map ((_gS R₀).inv≫(U.ι≫toSpecZero 𝒜).appTop):=by
     have h':=_cG (·≫Spec.map (_gS R₀).inv) h1;rw [_cA,_cA,_cA,← _sMc,← _sMc,Iso.inv_hom_id,Spec.map_id,_cC] at h';exact h'
   rw [h2];change _=(U.toScheme.toSpecΓ≫Spec.map U.topIso.inv)≫_;rw [_cA,← _sMc]
   refine _cG (U.toScheme.toSpecΓ≫Spec.map ·) ?_
   rw [_sCT,_cA,_cA];congr 2
 rw [z] at hcomm
 have hiso_toSpecΓ:IsIso U.toSpecΓ:=by
   have v:IsIso (awayToSection 𝒜 s):=by
     have:=(Proj.basicOpenIsoAway 𝒜 s hs hd).isIso_hom
     rwa [basicOpenIsoAway_hom] at this
   have:IsIso (Spec.map (awayToSection 𝒜 s)):=inferInstance
   have:IsIso (U.toSpecΓ≫Spec.map (awayToSection 𝒜 s)):=by
     rw [← t];infer_instance
   exact IsIso.of_isIso_comp_right U.toSpecΓ (Spec.map (awayToSection 𝒜 s))
 have w:Spec.map ((_gS R₀).inv≫(toSpecZero 𝒜).appTop≫(Proj 𝒜).presheaf.map (_hO le_top:U⟶⊤).op) =
     Spec.map (_oH (fromZeroRingHom 𝒜 (_sP s))≫awayToSection 𝒜 s) :=
   (_cE U.toSpecΓ).mp hcomm
 exact U9 w
lemma M0 {X Y:CommRingCat.{u}} (φ:X⟶Y) :
   (_gS X).inv≫(Spec.map φ).appTop=φ≫(_gS Y).inv :=
 (ΓSpecIso_inv_naturality φ).symm
lemma E8 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (α:ι→Fin (n+1)) :
   (_gS (_cO R)).inv≫(_V R ι n).appTop ≫
       (_L R ι n).presheaf.map
         (_hO le_top:(_o R ι n α).1⟶⊤).op =
     _oH
         ((fromZeroRingHom (_b R ι n)
           (_sP (_a R ι n α))).comp (_i R ι n).toRingHom) ≫
       (_m R ι n α).hom:=by
 dsimp only [_V,_m];rw [basicOpenIsoAway_hom]
 let g0:_cO R⟶_cO (_b R ι n 0) :=
   _oH (_i R ι n).toRingHom
 have h1:=M0 g0;have h2:=B4 _zL (_a R ι n α) (_f R ι n α)
 have s1:(_gS (_cO R)).inv≫(toSpecZero (_b R ι n)≫Spec.map g0).appTop≫(_L R ι n).presheaf.map (_hO le_top:(_o R ι n α).1⟶⊤).op =
     ((_gS (_cO R)).inv≫(Spec.map g0).appTop) ≫
       ((toSpecZero (_b R ι n)).appTop≫(_L R ι n).presheaf.map (_hO le_top:(_o R ι n α).1⟶⊤).op):=by
   rw [_sCT,_cA,_cA]
 have s2:((_gS (_cO R)).inv≫(Spec.map g0).appTop) ≫
       ((toSpecZero (_b R ι n)).appTop≫(_L R ι n).presheaf.map (_hO le_top:(_o R ι n α).1⟶⊤).op) =
     g0≫((_gS (_cO (_b R ι n 0))).inv≫(toSpecZero (_b R ι n)).appTop≫(_L R ι n).presheaf.map (_hO le_top:(_o R ι n α).1⟶⊤).op):=by
   rw [h1,_cA]
 have s3:g0≫((_gS (_cO (_b R ι n 0))).inv≫(toSpecZero (_b R ι n)).appTop≫(_L R ι n).presheaf.map (_hO le_top:(_o R ι n α).1⟶⊤).op) =
     g0≫(_oH (fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α))) ≫
       awayToSection (_b R ι n) (_a R ι n α)) :=
   _cG (g0≫·) h2
 have s4:g0≫(_oH (fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α))) ≫
       awayToSection (_b R ι n) (_a R ι n α)) =
     _oH
         ((fromZeroRingHom (_b R ι n)
           (_sP (_a R ι n α))).comp (_i R ι n).toRingHom) ≫
       awayToSection (_b R ι n) (_a R ι n α):=by
   rw [← _cA]
   exact _cG (·≫awayToSection (_b R ι n) (_a R ι n α))
     (CommRingCat.hom_ext (RingHom.ext fun _=>rfl))
 exact s1.trans (s2.trans (s3.trans s4))
lemma y3 {A B:Type u} [_cR A] [_cR B]
   (f:A →+* B) (s:A)
   (hu:IsUnit (f s))
   (hsurj:∀ z:B,∃ (k:ℕ) (a:A),z*(f s) ^ k=f a)
   (hker:∀ x y:A,f x=f y→∃ k:ℕ,s ^ k*x=s ^ k*y)
   (p:PrimeSpectrum A) :
   p∈Set.range (Spec.map (_oH f))↔s ∉ p.asIdeal:=by
 let w:Algebra A B:=f.toAlgebra
 have t:_lAw s B:=by
   refine ⟨?_,?_,?_⟩
   · rintro ⟨_,k,rfl⟩
     change IsUnit (f (s ^ k));rw [map_pow];exact hu.pow k
   · intro z
     obtain ⟨k,a,v⟩:=hsurj z
     refine ⟨⟨a,⟨s ^ k,⟨k,rfl⟩⟩⟩,?_⟩
     change z*f (s ^ k)=f a;rw [map_pow];exact v
   · intro x y hxy
     obtain ⟨k,hk⟩:=hker x y hxy
     exact ⟨⟨s ^ k,⟨k,rfl⟩⟩,hk⟩
 have hr:=PrimeSpectrum.localization_away_comap_range B s;exact Set.ext_iff.mp hr p
lemma z3 {A σ:Type u} [_cR A]
   [SetLike σ A] [AddSubgroupClass σ A] {𝒜:ℕ→σ} [GradedRing 𝒜]
   {d:ℕ} (hd:0 < d) (s:A) (hs:s∈𝒜 d)
   (hle:Proj.awayι 𝒜 s hs hd ⁻¹ᵁ Proj.basicOpen 𝒜 s=⊤) :
   awayToSection 𝒜 s≫(Proj.awayι 𝒜 s hs hd).app (Proj.basicOpen 𝒜 s)≫(Spec (_cO (Away 𝒜 s))).presheaf.map (_eH hle.symm).op=(_gS (_cO (Away 𝒜 s))).inv:=by
 let U:=Proj.basicOpen 𝒜 s;let eU:=Proj.basicOpenIsoSpec 𝒜 s hs hd;have w:eU.hom=U.toSpecΓ≫Spec.map (awayToSection 𝒜 s):=Proj.basicOpenIsoSpec_hom 𝒜 s hs hd;have h1:eU.inv≫eU.hom=𝟙 _:=eU.inv_hom_id;have h2:=_cG (fun m=>m.appTop) h1;rw [_sCT] at h2
 have h3:eU.hom.appTop=(_gS _).hom≫awayToSection 𝒜 s≫U.topIso.inv:=by
   have v:eU.hom=U.toScheme.toSpecΓ≫Spec.map (awayToSection 𝒜 s≫U.topIso.inv):=by
     rw [w];change (U.toScheme.toSpecΓ≫Spec.map U.topIso.inv)≫_=_;rw [_cA,← _sMc]
   rw [v,_sCT,Scheme.toSpecΓ_appTop];simpa only [_cA] using Scheme.ΓSpecIso_naturality (awayToSection 𝒜 s≫U.topIso.inv)
 have h4:U.topIso.inv≫eU.inv.appTop=(Proj.awayι 𝒜 s hs hd).app U≫(Spec _).presheaf.map (_eH hle.symm).op:=by
   rw [← p3 U,_cA]
   have z:U.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self U).symm).op≫eU.inv.appTop=eU.inv.app (U.ι ⁻¹ᵁ U)≫(Spec _).presheaf.map (_eH hle.symm).op:=by
     have:=eU.inv.naturality (_eH (Scheme.Opens.ι_preimage_self U).symm).op
     exact this.trans (by congr 2)
   rw [z,← _cA]
   exact _cG (·≫(Spec _).presheaf.map (_eH hle.symm).op)
     (_sC eU.inv U.ι U).symm
 rw [← h4,← _cA (awayToSection 𝒜 s)];have h5:=_cG ((_gS _).inv≫·) h2
 have y:Scheme.Hom.appTop (𝟙 (Spec (_cO (Away 𝒜 s))))=𝟙 _:=by
   simp [Scheme.Hom.appTop]
 rw [h3,y,_cA,_cA,Iso.inv_hom_id_assoc,_cC] at h5;rwa [_cA]
lemma p7 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (α β:ι→Fin (n+1)) :
   (_L R ι n).basicOpen ((_m R ι n α).hom (_j R ι n α β))=(_o R ι n α).1⊓(_o R ι n β).1:=by
 let U:(Proj (_b R ι n)).Opens:=Proj.basicOpen (_b R ι n) (_a R ι n α);let V:(Proj (_b R ι n)).Opens:=Proj.basicOpen (_b R ι n) (_a R ι n β)
 let awayι_α:=Proj.awayι (_b R ι n) (_a R ι n α)
   (_f R ι n α) _zL
 have hrange_α:Set.range awayι_α=(U:Set (_L R ι n)):=by
   have hr:=Proj.opensRange_awayι (_b R ι n) (_a R ι n α)
     (_f R ι n α) _zL
   exact _cG (fun O:(_L R ι n).Opens=>(O:Set (_L R ι n))) hr
 let fL:=awayMap (_b R ι n) (_f R ι n β)
   (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
 have w:awayι_α ⁻¹ᵁ (_L R ι n).basicOpen
     ((_m R ι n α).hom (_j R ι n α β)) =
     PrimeSpectrum.basicOpen (_j R ι n α β):=by
   rw [Scheme.preimage_basicOpen]
   have hle:awayι_α ⁻¹ᵁ U=⊤:=by
     ext z;change awayι_α z∈(U:Set (_L R ι n))↔True;rw [← hrange_α];exact iff_true_intro ⟨z,rfl⟩
   have happ:(_m R ι n α).hom≫awayι_α.app U≫(Spec _).presheaf.map (_eH hle.symm).op=(_gS (_cO _)).inv:=by
     dsimp only [_m];rw [basicOpenIsoAway_hom]
     exact z3 _zL (_a R ι n α)
       (_f R ι n α) hle
   have b:(Spec _).basicOpen (((Spec _).presheaf.map (_eH hle.symm).op)
         ((awayι_α.app U) ((_m R ι n α).hom (_j R ι n α β)))) =
       (Spec _).basicOpen ((_gS _).inv (_j R ι n α β)) :=
     _cG (fun m=>(Spec _).basicOpen (m (_j R ι n α β))) happ
   have t:(Spec _).basicOpen (((Spec _).presheaf.map (_eH hle.symm).op)
         ((awayι_α.app U) ((_m R ι n α).hom (_j R ι n α β)))) =
       (Spec _).basicOpen ((awayι_α.app U) ((_m R ι n α).hom (_j R ι n α β))):=by
     rw [Scheme.basicOpen_res];exact inf_eq_right.mpr le_top
   change (Spec _).basicOpen ((awayι_α.app U) ((_m R ι n α).hom (_j R ι n α β)))=_;rw [← t,b]
   exact basicOpen_eq_of_affine
     (R:=_cO (Away (_b R ι n) (_a R ι n α)))
     (_j R ι n α β)
 have v:awayι_α ⁻¹ᵁ (U⊓V)=PrimeSpectrum.basicOpen (_j R ι n α β):=by
   have qd:U⊓V=Proj.basicOpen (_b R ι n) (_a R ι n α*_a R ι n β):=(Proj.basicOpen_mul (_b R ι n) (_a R ι n α) (_a R ι n β)).symm
   let awayι_αβ:=Proj.awayι (_b R ι n) (_a R ι n α*_a R ι n β)
     (SetLike.GradedMul.mul_mem (_f R ι n α) (_f R ι n β)) (by norm_num)
   have qb:=Proj.SpecMap_awayMap_awayι (_b R ι n)
     (_f R ι n α) _zL (_f R ι n β)
     (rfl:_a R ι n α*_a R ι n β=_a R ι n α*_a R ι n β)
   have hrange_αβ:Set.range awayι_αβ=((U⊓V:(_L R ι n).Opens):Set (_L R ι n)):=by
     rw [qd]
     have hr:=Proj.opensRange_awayι (_b R ι n) (_a R ι n α*_a R ι n β)
       (SetLike.GradedMul.mul_mem (_f R ι n α) (_f R ι n β)) (by norm_num)
     exact _cG (fun O:(_L R ι n).Opens=>(O:Set (_L R ι n))) hr
   have hinj:_fJ awayι_α:=(PresheafedSpace.IsOpenImmersion.base_open (f:=awayι_α.toLRSHom.toHom)).injective
   have h:∀ z:Away (_b R ι n) (_a R ι n α*_a R ι n β),
       ∃ (k:ℕ) (a:Away (_b R ι n) (_a R ι n α)),z*(fL (_j R ι n α β)) ^ k=fL a:=by
     intro z;have j:_a R ι n α*_a R ι n β∈_b R ι n 2:=SetLike.GradedMul.mul_mem (_f R ι n α) (_f R ι n β)
     obtain ⟨e,Q,hQ,rfl⟩:=Away.mk_surjective (_b R ι n) j z
     have qg:Q∈_b R ι n (2*e):=by simpa [smul_eq_mul,mul_comm] using hQ
     refine ⟨e,_l R ι n α (2*e) Q qg,?_⟩
     have qc:(fL (_j R ι n α β)) ^ e=fL ((_j R ι n α β) ^ e):=(map_pow fL (_j R ι n α β) e).symm;rw [qc,← g8 R ι n α β e];rw [val_injective_iff,val_mul];dsimp only [fL,_l];rw [awayMap_mk,awayMap_mk,val_mk,val_mk,val_mk,Localization.mk_mul,mk_eq_mk_iff]
     refine r_iff_exists.mpr ⟨1,?_⟩
     simp only [Submonoid.coe_one,Submonoid.coe_mul,one_mul];ring
   have qa:∀ x y:Away (_b R ι n) (_a R ι n α),fL x=fL y→∃ k:ℕ,(_j R ι n α β) ^ k*x=(_j R ι n α β) ^ k*y:=by
     intro x y hxy
     obtain ⟨k₁,P₁,hP₁,rfl⟩:=Away.mk_surjective
       (_b R ι n) (_f R ι n α) x
     obtain ⟨k₂,P₂,hP₂,rfl⟩:=Away.mk_surjective
       (_b R ι n) (_f R ι n α) y
     dsimp only [fL] at hxy;rw [awayMap_mk,awayMap_mk,val_injective_iff,val_mk,val_mk,mk_eq_mk_iff] at hxy
     obtain ⟨⟨c,N,hN⟩,hc⟩:=r_iff_exists.mp hxy
     refine ⟨N+k₁+k₂,?_⟩
     rw [← g8 R ι n α β (N+k₁+k₂),val_injective_iff,val_mul,val_mul,
       _Q,val_mk,val_mk,
       Localization.mk_mul,Localization.mk_mul,mk_eq_mk_iff]
     refine r_iff_exists.mpr ⟨⟨_a R ι n α ^ N,⟨N,rfl⟩⟩,?_⟩
     simp only [Submonoid.coe_mul]
     have qe:_a R ι n α ^ N *
         ((_a R ι n α ^ (N+k₁+k₂)*_a R ι n α ^ k₂)*(_a R ι n β ^ (N+k₁+k₂)*P₁)) =
         _a R ι n α ^ (N+k₁+k₂)*(c*((_a R ι n α*_a R ι n β) ^ k₂*(P₁*_a R ι n β ^ k₁))):=by
       rw [← hN];ring
     have qf:_a R ι n α ^ N *
         ((_a R ι n α ^ (N+k₁+k₂)*_a R ι n α ^ k₁)*(_a R ι n β ^ (N+k₁+k₂)*P₂)) =
         _a R ι n α ^ (N+k₁+k₂)*(c*((_a R ι n α*_a R ι n β) ^ k₁*(P₂*_a R ι n β ^ k₂))):=by
       rw [← hN];ring
     rw [qe,qf,hc]
   ext p
   have o:=y3 fL (_j R ι n α β)
     (o2 R ι n α β) h qa p
   change awayι_α p∈((U⊓V:(_L R ι n).Opens):Set (_L R ι n)) ↔
     _j R ι n α β ∉ p.asIdeal
   rw [← o,← hrange_αβ];constructor
   · rintro ⟨q,hq⟩
     refine ⟨q,hinj ?_⟩
     change (Spec.map (_oH fL)≫awayι_α) q=awayι_α p;rw [qb];exact hq
   · rintro ⟨q,rfl⟩
     refine ⟨q,?_⟩
     change awayι_αβ q=(Spec.map (_oH fL)≫awayι_α) q;rw [qb]
 ext x;constructor
 · intro hx
   have hxU:x∈(U:Set (_L R ι n)):=Scheme.basicOpen_le _ _ hx;rw [← hrange_α] at hxU
   rcases hxU with ⟨p,rfl⟩
   have hp:p∈awayι_α ⁻¹ᵁ (_L R ι n).basicOpen
       ((_m R ι n α).hom (_j R ι n α β)):=hx
   rw [w,← v] at hp;exact hp
 · intro hx
   have hxU:x∈(U:Set (_L R ι n)):=hx.1;rw [← hrange_α] at hxU
   rcases hxU with ⟨p,rfl⟩
   have hp:p∈awayι_α ⁻¹ᵁ (U⊓V):=hx;rw [v,← w] at hp;exact hp
lemma m6 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (hφ:Function.Surjective φ) :
   IsClosedImmersion (a2 ι n φ):=by
 let σ:=a2 ι n φ;let ψ:=_W ι n φ
 rw [iff_of_iSup_eq_top (P:=@IsClosedImmersion)
   (fun α=>(_o R ι n α).1) (e7 R ι n)]
 intro α;let U:=(_o R ι n α).1;let V:=Proj.basicOpen (_b S ι n) (ψ (_a R ι n α));have hpre:σ ⁻¹ᵁ U=V:=Proj.map_preimage_basicOpen ψ (e6 ι n φ) _
 let eU:=Proj.basicOpenIsoSpec (_b R ι n) (_a R ι n α)
   (_f R ι n α) _zL
 let eV:=Proj.basicOpenIsoSpec (_b S ι n) (ψ (_a R ι n α))
   (ψ.map_mem (_f R ι n α)) _zL
 have hcomm:eV.inv≫(_q hpre.symm).hom≫(σ ∣_ U)=Spec.map (_oH (Away.map ψ (_a R ι n α)))≫eU.inv:=by
   have:Mono U.ι:=inferInstance
   apply (_cM U.ι).mp
   rw [_cA,_cA,_mR,← _cA (_q _).hom,
     _x,← _cA]
   exact Proj.awayι_comp_map ψ (e6 ι n φ) _zL
     (_a R ι n α) (_f R ι n α)
 have z:Function.Surjective (Away.map ψ (_a R ι n α)):=by
   intro y
   obtain ⟨d,Q,hQ,rfl⟩:=Away.mk_surjective
     (_b S ι n) (ψ.map_mem (_f R ι n α)) y
   have c:Q∈_b S ι n d:=by simpa using hQ
   classical
   choose lift hlift using hφ
   let w:_mP (ι × Fin (n+1)) R:=∑ μ∈Q.1.support,MvPolynomial.monomial μ (lift (Q.1.coeff μ))
   have v:w.support⊆Q.1.support:=by
     intro μ hμ
     by_contra hnot
     have hc0:w.coeff μ=0:=by
       dsimp only [w];rw [MvPolynomial.coeff_sum];apply Finset.sum_eq_zero;intro ν hν;rw [coeff_monomial,if_neg (fun (h:ν=μ)=>hnot (h ▸ hν))]
     exact (MvPolynomial.mem_support_iff.mp hμ) hc0
   let P:_s R ι n:=⟨w,fun μ hμ=>⟨d,c μ (v hμ)⟩⟩;have j:P∈_b R ι n d:=fun μ hμ=>c μ (v hμ)
   have hψP:ψ P=Q:=by
     apply _sE;change MvPolynomial.map φ w=Q.1;dsimp only [w];rw [map_sum]
     conv_rhs=>rw [Q.1.as_sum]
     apply sum_congr rfl;intro μ _;rw [MvPolynomial.map_monomial,hlift]
   refine ⟨Away.mk (_b R ι n) (_f R ι n α) d P
     (by simpa using j),?_⟩
   rw [Away.map_mk];simp only [hψP]
 have t:IsClosedImmersion
     (Spec.map (_oH (Away.map ψ (_a R ι n α)))) :=
   j2 _ z
 have o:IsClosedImmersion eU.inv:=inferInstance;have m:IsClosedImmersion eV.hom:=inferInstance;have f:IsClosedImmersion (_q hpre.symm).inv:=inferInstance
 have p:IsClosedImmersion (eV.inv≫(_q hpre.symm).hom≫(σ ∣_ U)):=by
   rw [hcomm];exact @IsClosedImmersion.comp _ _ _ _ _ t o
 have heq_σ:σ ∣_ U=(_q hpre.symm).inv≫eV.hom≫(eV.inv≫(_q hpre.symm).hom≫(σ ∣_ U)):=by
   rw [← _cA eV.hom,Iso.hom_inv_id,_cI,← _cA (_q _).inv,Iso.inv_hom_id,_cI]
 rw [heq_σ];exact @IsClosedImmersion.comp _ _ _ _ _ f (@IsClosedImmersion.comp _ _ _ _ _ m p)
end ProjAppHelpers
section SegrePolyChart
def g2 (R:Type u) [_cR R] (σ τ:Type*) :
   _mP σ (_mP τ R) ≃+* _mP τ (_mP σ R) :=
 let w:_mP σ (_mP τ R) →+* _mP τ (_mP σ R) :=
   MvPolynomial.eval₂Hom
     (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (fun t=>MvPolynomial.X t))
     (fun s=>MvPolynomial.C (MvPolynomial.X s))
 let z:_mP τ (_mP σ R) →+* _mP σ (_mP τ R) :=
   MvPolynomial.eval₂Hom
     (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) (fun s=>MvPolynomial.X s))
     (fun t=>MvPolynomial.C (MvPolynomial.X t))
 have y:z.comp w=RingHom.id _:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     induction p using MvPolynomial.induction_on with
     | C r=>simp [w,z]
     | add p q hp hq=>simp only [map_add,hp,hq]
     | mul_X p t hp=>simp only [map_mul,hp,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.id_apply,w,z]
   · intro s;simp [w,z]
 have v:w.comp z=RingHom.id _:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     induction p using MvPolynomial.induction_on with
     | C r=>simp [w,z]
     | add p q hp hq=>simp only [map_add,hp,hq]
     | mul_X p s hp=>simp only [map_mul,hp,RingHom.comp_apply,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.id_apply,w,z]
   · intro t;simp [w,z]
 RingEquiv.mk ⟨w,z,fun x=>RingHom.congr_fun y x,fun x=>RingHom.congr_fun v x⟩
   (map_mul w) (map_add w)
@[simp]
lemma R8 (R:Type u) [_cR R] (σ τ:Type*) (r:R) :
   g2 R σ τ (MvPolynomial.C (MvPolynomial.C r))=MvPolynomial.C (MvPolynomial.C r):=by
 simp [g2]
@[simp]
lemma R7 (R:Type u) [_cR R] (σ τ:Type*) (t:τ) :
   g2 R σ τ (MvPolynomial.C (MvPolynomial.X t))=MvPolynomial.X t:=by
 simp [g2]
@[simp]
lemma V5 (R:Type u) [_cR R] (σ τ:Type*) (s:σ) :
   g2 R σ τ (MvPolynomial.X s)=MvPolynomial.C (MvPolynomial.X s):=by
 simp [g2]
def d2 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (r:R) :
   _s R ι n :=
 (_i R ι n r).1
lemma d5 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (r:R) :
   d2 R ι n r∈_b R ι n 0 :=
 (_i R ι n r).2
lemma d8 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α:ι→Fin (n+1)) (r:R) :
   _l R ι n α 0 (d2 R ι n r) (d5 R ι n r) =
     fromZeroRingHom (_b R ι n)
       (_sP (_a R ι n α)) (_i R ι n r):=by
 rw [val_injective_iff,_Q];change Localization.mk (_i R ι n r).1 ⟨_a R ι n α ^ 0,_⟩=Localization.mk (_i R ι n r).1 1;congr 1
def _K (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α:ι→Fin (n+1)) :
   Away (_b (_mP τ R) ι n)
     (_a (_mP τ R) ι n α) ≃+*
   _mP τ
     (Away (_b R ι n) (_a R ι n α)) :=
 ((_t (_mP τ R) ι n α).symm.toRingEquiv.trans
   (g2 R {p:ι × Fin (n+1) // p.2≠α p.1} τ)).trans
   (MvPolynomial.mapEquiv τ (_t R ι n α).toRingEquiv)
lemma l8 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α:ι→Fin (n+1)) (p:_mP τ R) :
   _K R ι n τ α
       (fromZeroRingHom (_b (_mP τ R) ι n)
         (_sP (_a (_mP τ R) ι n α))
         (_i (_mP τ R) ι n p)) =
     MvPolynomial.map
       ((fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α))).comp (_i R ι n).toRingHom) p:=by
 have h1:(_t (_mP τ R) ι n α).symm
     (fromZeroRingHom (_b (_mP τ R) ι n)
       (_sP (_a (_mP τ R) ι n α))
       (_i (_mP τ R) ι n p))=MvPolynomial.C p:=by
   apply (_t (_mP τ R) ι n α).injective;rw [AlgEquiv.apply_symm_apply];exact ((_t (_mP τ R) ι n α).commutes p).symm
 change MvPolynomial.map (_t R ι n α).toRingHom
     (g2 R _ τ ((_t (_mP τ R) ι n α).symm _))=_
 rw [h1]
 clear h1
 induction p using MvPolynomial.induction_on with
 | C r =>
   rw [R8,MvPolynomial.map_C,MvPolynomial.map_C];congr 1;exact (_t R ι n α).commutes r
 | add p₁ p₂ h₁ h₂=>simp only [map_add,h₁,h₂]
 | mul_X p t hp =>
   rw [map_mul,map_mul,map_mul,map_mul,R7,MvPolynomial.map_X,MvPolynomial.map_X,hp]
lemma b7 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α:ι→Fin (n+1)) (t:τ) :
   _K R ι n τ α
       (fromZeroRingHom (_b (_mP τ R) ι n)
         (_sP (_a (_mP τ R) ι n α))
         (_i (_mP τ R) ι n (MvPolynomial.X t))) =
     MvPolynomial.X t:=by
 rw [l8,MvPolynomial.map_X]
lemma d4 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α β:ι→Fin (n+1)) :
   _K R ι n τ α (_j (_mP τ R) ι n α β)=MvPolynomial.C (_j R ι n α β):=by
 change MvPolynomial.map (_t R ι n α).toRingHom
     (g2 R _ τ ((_t (_mP τ R) ι n α).symm
       (_j (_mP τ R) ι n α β)))=MvPolynomial.C (_j R ι n α β)
 rw [v5,map_prod,map_prod,← r6 R ι n α β,map_prod];apply Finset.prod_congr rfl;intro i _
 by_cases h:β i=α i
 · rw [dif_pos h,map_one,map_one,h,Function.update_eq_self,o3,map_one]
 · rw [dif_neg h,V5,MvPolynomial.map_C]
   exact _cG MvPolynomial.C (j3 R ι n α ⟨(i,β i),h⟩)
def w4 {A σ:Type u} [_cR A] [SetLike σ A] [AddSubgroupClass σ A]
   (𝒜:ℕ→σ) [GradedRing 𝒜] {f g:A} (h:f=g) :
   Away 𝒜 f ≃+* Away 𝒜 g :=
 h ▸ RingEquiv.refl _
def _C {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (α:ι→Fin (n+1)) :
   Away (_b R ι n) (_a R ι n α) →+*
   Away (_b S ι n) (_a S ι n α) :=
 (w4 (_b S ι n) (i7 ι n φ α)).toRingHom.comp
   (Away.map (_W ι n φ) (_a R ι n α))
lemma r5 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (α:ι→Fin (n+1)) (d:ℕ) (P:_s R ι n) (hP:P∈_b R ι n d) :
   _C ι n φ α (_l R ι n α d P hP) =
     _l S ι n α d (_W ι n φ P) ((_W ι n φ).map_mem hP):=by
 dsimp only [_C,RingHom.comp_apply,_l];rw [Away.map_mk]
 have w:∀ (g:_s S ι n) (hg:g=_a S ι n α) (hg1:g∈_b S ι n 1)
     (Q:_s S ι n) (hQd:Q∈_b S ι n (d•1)),
     w4 (_b S ι n) hg (Away.mk (_b S ι n) hg1 d Q hQd)=Away.mk (_b S ι n) (_f S ι n α) d Q hQd:=by
   intro g hg;subst hg;intro _ _ _;rfl
 exact w _ (i7 ι n φ α) _ _ _
lemma B0 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (α β:ι→Fin (n+1)) :
   _C ι n φ α (_j R ι n α β)=_j S ι n α β:=by
 have h1:=r5 ι n φ α 1 (_a R ι n β) (_f R ι n β);rw [A3] at h1;rw [h1,← A3 S ι n α β];simp only [i7]
lemma v6 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (α:ι→Fin (n+1)) (r:R) :
   _C ι n φ α
       (fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α)) (_i R ι n r)) =
     fromZeroRingHom (_b S ι n)
       (_sP (_a S ι n α)) (_i S ι n (φ r)):=by
 rw [← d8 R ι n α r,r5,← d8 S ι n α (φ r)]
 have w:_W ι n φ (d2 R ι n r)=d2 S ι n (φ r):=by
   apply _sE;change MvPolynomial.map φ (MvPolynomial.C r)=MvPolynomial.C (φ r);exact MvPolynomial.map_C φ r
 simp only [w]
lemma _2 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (α:ι→Fin (n+1)) :
   a2 ι n φ ⁻¹ᵁ (_o R ι n α).1=(_o S ι n α).1:=by
 dsimp only [a2,_o];rw [Proj.map_preimage_basicOpen,i7]
lemma n9 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (α:ι→Fin (n+1)) :
   (_m R ι n α).hom≫(a2 ι n φ).app (_o R ι n α).1 ≫
       (_L S ι n).presheaf.map
         (_eH (_2 ι n φ α).symm).op =
     _oH (_C ι n φ α)≫(_m S ι n α).hom:=by
 dsimp only [_m,a2,_C];rw [basicOpenIsoAway_hom,basicOpenIsoAway_hom]
 have h1:=v8 (_W ι n φ)
   (e6 ι n φ) _zL (_a R ι n α) (_f R ι n α)
 have hgen:=i7 ι n φ α
 have w:∀ (g:_s S ι n) (hg:g=_a S ι n α),
     awayToSection (_b S ι n) g ≫
         (_L S ι n).presheaf.map (_eH (by rw [hg]:Proj.basicOpen (_b S ι n) g=Proj.basicOpen (_b S ι n) (_a S ι n α)).symm).op =
       _oH (w4 (_b S ι n) hg).toRingHom≫awayToSection (_b S ι n) (_a S ι n α):=by
   intro g hg;subst hg;simp [w4]
 have h2:=_cG (·≫(_L S ι n).presheaf.map
   (_eH (by rw [hgen]:Proj.basicOpen (_b S ι n) (_W ι n φ (_a R ι n α))=Proj.basicOpen (_b S ι n) (_a S ι n α)).symm).op) h1
 rw [_cA,_cA,← _fC,_cA,w _ hgen,← _cA (_oH _),← CommRingCat.ofHom_comp] at h2
 have z:(_eH (Proj.map_preimage_basicOpen (_W ι n φ)
       (e6 ι n φ) (_a R ι n α)).symm).op ≫
     (_eH (by rw [hgen]:Proj.basicOpen (_b S ι n) (_W ι n φ (_a R ι n α))=Proj.basicOpen (_b S ι n) (_a S ι n α)).symm).op =
     (_eH (_2 ι n φ α).symm).op :=
   _sEl _ _
 rw [z] at h2;exact h2
lemma z2 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α:ι→Fin (n+1)) :
   (_K R ι n τ α).toRingHom.comp
       (_C ι n (MvPolynomial.C:R →+* _mP τ R) α) =
     MvPolynomial.C:=by
 have w:((_K R ι n τ α).toRingHom.comp
       (_C ι n (MvPolynomial.C:R →+* _mP τ R) α)).comp
       (_t R ι n α).toRingHom =
     MvPolynomial.C.comp (_t R ι n α).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro r
     change _K R ι n τ α (_C ι n MvPolynomial.C α
       ((_t R ι n α) (algebraMap R _ r))) =
       MvPolynomial.C ((_t R ι n α) (algebraMap R _ r))
     rw [(_t R ι n α).commutes r]
     change _K R ι n τ α (_C ι n MvPolynomial.C α
       (fromZeroRingHom (_b R ι n) _ (_i R ι n r)))=_
     rw [v6,l8,MvPolynomial.map_C];rfl
   · intro p
     change _K R ι n τ α (_C ι n MvPolynomial.C α
       (_t R ι n α (MvPolynomial.X p))) =
       MvPolynomial.C (_t R ι n α (MvPolynomial.X p))
     rw [j3,B0,d4]
 apply RingHom.ext;intro x;change _K R ι n τ α (_C ι n MvPolynomial.C α x)=MvPolynomial.C x;have hx:=RingHom.congr_fun w ((_t R ι n α).symm x)
 change _K R ι n τ α (_C ι n MvPolynomial.C α
     ((_t R ι n α) ((_t R ι n α).symm x))) =
   MvPolynomial.C ((_t R ι n α) ((_t R ι n α).symm x)) at hx
 rwa [AlgEquiv.apply_symm_apply] at hx
lemma E9 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α:ι→Fin (n+1)) (d:ℕ) (P:_s R ι n) (hP:P∈_b R ι n d) :
   _K R ι n τ α
       (_l (_mP τ R) ι n α d (_W ι n MvPolynomial.C P)
         ((_W ι n MvPolynomial.C).map_mem hP)) =
     MvPolynomial.C (_l R ι n α d P hP):=by
 rw [← r5 ι n (MvPolynomial.C:R →+* _mP τ R) α d P hP];exact RingHom.congr_fun (z2 R ι n τ α) _
lemma p0 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (τ:Type)
   (α:ι→Fin (n+1)) :
   (MvPolynomial.eval₂Hom (RingHom.id _) (fun _:τ=>(0:_))).comp
       (_K R ι n τ α).toRingHom =
     _C ι n (MvPolynomial.eval₂Hom (RingHom.id R) (fun _:τ=>(0:R))) α:=by
 let w:_mP τ R →+* R:=MvPolynomial.eval₂Hom (RingHom.id R) (fun _=>0)
 have z:((MvPolynomial.eval₂Hom (RingHom.id _) (fun _:τ=>(0:_))).comp
       (_K R ι n τ α).toRingHom).comp
       (_t (_mP τ R) ι n α).toRingHom =
     (_C ι n w α).comp
       (_t (_mP τ R) ι n α).toRingHom:=by
   apply MvPolynomial.ringHom_ext
   · intro p
     change MvPolynomial.eval₂Hom (RingHom.id _) (fun _=>0)
       (_K R ι n τ α ((_t (_mP τ R) ι n α)
         (algebraMap (_mP τ R) _ p))) =
       _C ι n w α ((_t (_mP τ R) ι n α)
         (algebraMap (_mP τ R) _ p))
     rw [(_t (_mP τ R) ι n α).commutes p]
     change MvPolynomial.eval₂Hom (RingHom.id _) (fun _=>0)
       (_K R ι n τ α (fromZeroRingHom _ _
         (_i (_mP τ R) ι n p))) =
       _C ι n w α (fromZeroRingHom _ _
         (_i (_mP τ R) ι n p))
     rw [l8,v6]
     induction p using MvPolynomial.induction_on with
     | C r=>simp [w]
     | add p₁ p₂ h₁ h₂=>simp only [map_add,h₁,h₂]
     | mul_X p t hp=>simp [w]
   · intro p
     change MvPolynomial.eval₂Hom (RingHom.id _) (fun _=>0)
       (_K R ι n τ α (_t (_mP τ R) ι n α (MvPolynomial.X p))) =
       _C ι n w α (_t (_mP τ R) ι n α (MvPolynomial.X p))
     rw [j3,d4,B0,MvPolynomial.eval₂Hom_C,RingHom.id_apply]
 apply RingHom.ext;intro x
 change MvPolynomial.eval₂Hom (RingHom.id _) (fun _=>0) (_K R ι n τ α x) =
   _C ι n w α x
 have hx:=RingHom.congr_fun z ((_t (_mP τ R) ι n α).symm x)
 change MvPolynomial.eval₂Hom (RingHom.id _) (fun _=>0) (_K R ι n τ α
     ((_t (_mP τ R) ι n α) ((_t (_mP τ R) ι n α).symm x))) =
   _C ι n w α ((_t (_mP τ R) ι n α)
     ((_t (_mP τ R) ι n α).symm x)) at hx
 rwa [AlgEquiv.apply_symm_apply] at hx
lemma O8 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) (α γ:ι→Fin (n+1)) (hγ:γ i=0) :
   _j R ι n γ α =
     _j R ι n γ (Function.update α i 0)*_j R ι n γ (Function.update γ i (α i)):=by
 rw [val_injective_iff,val_mul,e4,e4,e4,Localization.mk_mul,mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨1,?_⟩
 simp only [Submonoid.coe_one,Submonoid.coe_mul,one_mul];apply _sE;simp only [MulMemClass.coe_mul]
 suffices h:(_a R ι n α).1*(_a R ι n γ).1=(_a R ι n (Function.update α i 0)).1*(_a R ι n (Function.update γ i (α i))).1 by
   calc (_a R ι n γ).1*(_a R ι n γ).1*(_a R ι n α).1
     _ = (_a R ι n γ).1*((_a R ι n α).1*(_a R ι n γ).1):=by ring
     _ = (_a R ι n γ).1 *
           ((_a R ι n (Function.update α i 0)).1*(_a R ι n (Function.update γ i (α i))).1):=by rw [h]
 rw [e9,e9,e9,e9,← prod_mul_distrib,← prod_mul_distrib];apply Finset.prod_congr rfl;intro j _
 by_cases hj:j=i
 · subst hj
   simp only [Function.update_self,hγ];ring
 · simp only [Function.update_of_ne hj]
lemma s0 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) :
   _E R ι n i (_a R ι n α) =
     d2 (_mP (Fin n) R) {j:ι // j≠i} n
         (Fin.cases 1 (fun r=>MvPolynomial.X r) (α i)) *
       _a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1):=by
 apply _sE
 change _B R ι n i (_a R ι n α).1 =
   MvPolynomial.C (Fin.cases 1 (fun r=>MvPolynomial.X r) (α i)) *
     (_a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1)).1
 rw [e9,e9,map_prod,← Finset.mul_prod_erase Finset.univ _ (_fU i)];congr 1
 · simp only [_B,aeval_X]
   cases α i using Fin.cases with
   | zero=>simp
   | succ r=>simp
 · symm
   apply Finset.prod_bij (fun (j : {j:ι // j≠i}) _=>j.1)
   · intro j _;exact Finset.mem_erase.mpr ⟨j.2,_fU _⟩
   · intro j₁ _ j₂ _ h;exact _sE h
   · intro j hj;exact ⟨⟨j,(Finset.mem_erase.mp hj).1⟩,_fU _,rfl⟩
   · intro j _
     simp only [_B,aeval_X,dif_neg j.2]
lemma e5 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) (hα:α i=0) :
   _E R ι n i (_a R ι n α) =
     _a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1):=by
 have h1:=s0 R ι n i α;rw [hα] at h1;simpa [d2] using h1
def i4 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) (hα:α i=0) :
   Away (_b R ι n) (_a R ι n α) →+*
   Away (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (_a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1)) :=
 (w4 (_b (_mP (Fin n) R) {j:ι // j≠i} n)
     (e5 R ι n i α hα)).toRingHom.comp
   (Away.map (_E R ι n i) (_a R ι n α))
lemma J0 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) (hα:α i=0) (r:R) :
   i4 R ι n i α hα
       (fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α)) (_i R ι n r)) =
     fromZeroRingHom (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_sP (_a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1)))
       (_i (_mP (Fin n) R) {j:ι // j≠i} n (MvPolynomial.C r)):=by
 rw [← d8 R ι n α r,← d8 _ _ _ _ (MvPolynomial.C r)];dsimp only [i4,RingHom.comp_apply,_l];rw [Away.map_mk]
 have w:∀ (g:_s (_mP (Fin n) R) {j:ι // j≠i} n)
     (hg:g=_a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1))
     (hg1:g∈_b (_mP (Fin n) R) {j:ι // j≠i} n 1)
     (Q:_s (_mP (Fin n) R) {j:ι // j≠i} n)
     (hQd:Q∈_b (_mP (Fin n) R) {j:ι // j≠i} n (0•1)),
     w4 (_b (_mP (Fin n) R) {j:ι // j≠i} n) hg
         (Away.mk _ hg1 0 Q hQd) =
       Away.mk _ (_f _ _ _ _) 0 Q hQd:=by
   intro g hg;subst hg;intro _ _ _;rfl
 change w4 _ _ _=_;rw [w _ (e5 R ι n i α hα)]
 have z:_E R ι n i (d2 R ι n r) =
     d2 (_mP (Fin n) R) {j:ι // j≠i} n (MvPolynomial.C r):=by
   apply _sE;change _B R ι n i (MvPolynomial.C r)=MvPolynomial.C (MvPolynomial.C r);simp [_B]
 rw [val_injective_iff,val_mk,val_mk];congr 1
lemma y2 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) :
   i4 R ι n i (Function.update α i 0) (Function.update_self i 0 α)
       (_j R ι n (Function.update α i 0) α) =
     fromZeroRingHom
       (_b (_mP (Fin n) R) {j:ι // j≠i} n)
       (_sP (_a (_mP (Fin n) R) {j:ι // j≠i} n
         (fun j=>Function.update α i 0 j.1)))
       (_i (_mP (Fin n) R) {j:ι // j≠i} n
         (Fin.cases 1 (fun r=>MvPolynomial.X r) (α i))):=by
 let α₀:=Function.update α i 0;have hα₀:α₀ i=0:=Function.update_self i 0 α
 have hgenα:_E R ι n i (_a R ι n α) =
     d2 (_mP (Fin n) R) {j:ι // j≠i} n
         (Fin.cases 1 (fun r=>MvPolynomial.X r) (α i)) *
       _a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α₀ j.1):=by
   have h1:=s0 R ι n i α
   have z:(fun j : {j:ι // j≠i}=>α j.1)=(fun j : {j:ι // j≠i}=>α₀ j.1):=by
     funext j;exact (Function.update_of_ne j.2 0 α).symm
   rwa [z] at h1
 rw [← A3 R ι n α₀ α,← d8 _ _ _ _ _];dsimp only [i4,RingHom.comp_apply,_l];rw [Away.map_mk]
 have w:∀ (g:_s (_mP (Fin n) R) {j:ι // j≠i} n)
     (hg:g=_a (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α₀ j.1))
     (hg1:g∈_b (_mP (Fin n) R) {j:ι // j≠i} n 1)
     (Q:_s (_mP (Fin n) R) {j:ι // j≠i} n)
     (hQd:Q∈_b (_mP (Fin n) R) {j:ι // j≠i} n (1•1)),
     w4 (_b (_mP (Fin n) R) {j:ι // j≠i} n) hg
         (Away.mk _ hg1 1 Q hQd) =
       Away.mk _ (_f _ _ _ _) 1 Q hQd:=by
   intro g hg;subst hg;intro _ _ _;rfl
 change w4 _ _ _=_;rw [w _ (e5 R ι n i α₀ hα₀)];rw [val_injective_iff,val_mk,val_mk,hgenα,mk_eq_mk_iff]
 refine r_iff_exists.mpr ⟨1,?_⟩
 simp only [Submonoid.coe_one,one_mul,pow_zero,pow_one];exact mul_comm _ _
lemma e1 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) (hα:α i=0) :
   _G R ι n i ⁻¹ᵁ (_o R ι n α).1 =
     (_o (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1)).1:=by
 dsimp only [_G,_o];rw [Proj.map_preimage_basicOpen,e5 R ι n i α hα]
lemma D6 {A B σ τ:Type u} [_cR A] [_cR B]
   [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
   {𝒜:ℕ→σ} {ℬ:ℕ→τ} [GradedRing 𝒜] [GradedRing ℬ]
   (f:𝒜 →+*ᵍ ℬ)
   (hf:irrelevant ℬ ≤ HomogeneousIdeal.map f (irrelevant 𝒜))
   {d:ℕ} (hd:0 < d) (s:A) (hs:s∈𝒜 d) (t:B) (hft:f s=t)
   (hpre:Proj.map f hf ⁻¹ᵁ Proj.basicOpen 𝒜 s=Proj.basicOpen ℬ t) :
   awayToSection 𝒜 s≫(Proj.map f hf).app (Proj.basicOpen 𝒜 s)≫(Proj ℬ).presheaf.map (_eH hpre.symm).op =
     _oH ((w4 ℬ hft).toRingHom.comp (Away.map f s))≫awayToSection ℬ t:=by
 subst hft;exact v8 f hf hd s hs
lemma C0 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (i:ι) [_nE {j:ι // j≠i}] (α:ι→Fin (n+1)) (hα:α i=0) :
   (_m R ι n α).hom≫(_G R ι n i).app (_o R ι n α).1 ≫
       (_L (_mP (Fin n) R) {j:ι // j≠i} n).presheaf.map
         (_eH (e1 R ι n i α hα).symm).op =
     _oH (i4 R ι n i α hα) ≫
       (_m (_mP (Fin n) R) {j:ι // j≠i} n (fun j=>α j.1)).hom:=by
 dsimp only [_m,_G,i4];rw [basicOpenIsoAway_hom,basicOpenIsoAway_hom]
 exact D6 (_E R ι n i)
   (g3 R ι n i) _zL (_a R ι n α)
   (_f R ι n α) _ (e5 R ι n i α hα)
   (e1 R ι n i α hα)
lemma Y7 {A B σ τ:Type u} [_cR A] [_cR B]
   [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
   {𝒜:ℕ→σ} {ℬ:ℕ→τ} [GradedRing 𝒜] [GradedRing ℬ]
   {f₁ f₂:𝒜 →+*ᵍ ℬ} (h:f₁=f₂)
   (hf₁:irrelevant ℬ ≤ HomogeneousIdeal.map f₁ (irrelevant 𝒜))
   (hf₂:irrelevant ℬ ≤ HomogeneousIdeal.map f₂ (irrelevant 𝒜)) :
   Proj.map f₁ hf₁=Proj.map f₂ hf₂:=by
 subst h;rfl
lemma z1 {R S:Type u} [_cR R] [_cR S]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (φ:R →+* S) (i:ι) [_nE {j:ι // j≠i}] :
   _G S ι n i≫a2 ι n φ =
     a2 {j:ι // j≠i} n (MvPolynomial.map φ)≫_G R ι n i:=by
 have w :
     (_E S ι n i).comp (_W ι n φ) =
     (_W {j:ι // j≠i} n (MvPolynomial.map φ)).comp (_E R ι n i):=by
   apply GradedRingHom.ext;intro P;apply _sE;change _B S ι n i (MvPolynomial.map φ P.1)=MvPolynomial.map (MvPolynomial.map φ) (_B R ι n i P.1)
   have z:((_B S ι n i).toRingHom.comp (MvPolynomial.map φ))=((MvPolynomial.map (MvPolynomial.map φ)).comp (_B R ι n i).toRingHom):=by
     apply MvPolynomial.ringHom_ext
     · intro r
       simp [_B]
     · intro p
       simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,MvPolynomial.map_X,_B,aeval_X]
       by_cases hp:p.1=i
       · rw [dif_pos hp,dif_pos hp]
         cases p.2 using Fin.cases with
         | zero=>simp
         | succ s=>simp
       · rw [dif_neg hp,dif_neg hp,MvPolynomial.map_X]
   exact RingHom.congr_fun z P.1
 dsimp only [_G,a2]
 exact (Proj.map_comp (_W ι n φ) (_E S ι n i) _ _).symm.trans
   ((Y7 w _ _).trans
     (Proj.map_comp (_E R ι n i) (_W {j:ι // j≠i} n (MvPolynomial.map φ)) _ _))
end SegrePolyChart
end N4
namespace N5
open N0 N1 N2 N3 N4
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section PolyElim
variable {A:Type u} [_cR A] {S R:Type} [Fintype S] [_dE S] [_dE R]
abbrev M3 (S R:Type):=(R × S) ⊕ Unit
abbrev p9 (S R:Type):=M3 S R × S
abbrev w6 (S R:Type) (α:S):={c:M3 S R // ∀ a:R,c≠Sum.inl (a,α)}
abbrev Y0 (S R:Type):=(M3 S R × S × S) ⊕ R
def r1 (rVal:S→A) (dVal:R→ℕ) (fVal:R→A) :
   Y0 S R→_mP (p9 S R) A
 | Sum.inl (c,β,γ) =>
     MvPolynomial.C (rVal γ)*MvPolynomial.X (c,β) -
     MvPolynomial.C (rVal β)*MvPolynomial.X (c,γ)
 | Sum.inr a =>
     (∑ β:S,MvPolynomial.C (rVal β ^ dVal a)*MvPolynomial.X (Sum.inl (a,β),β)) -
     MvPolynomial.C (fVal a)
def m4 (rVal:S→A) (dVal:R→ℕ) (fVal:R→A) :
   Ideal (_mP (p9 S R) A) :=
 Ideal.span (Set.range (r1 rVal dVal fVal))
def e3 (α:S) (rVal:S→A) (dVal:R→ℕ) (fVal:R→A) :
   M3 S R→_mP (w6 S R α) A
 | Sum.inl (a,β₀) =>
     if h:β₀=α then
       MvPolynomial.C (fVal a) -
         ∑ γ : {γ:S // γ≠α},
           MvPolynomial.C (rVal γ.1 ^ (dVal a+1)) *
             MvPolynomial.X ⟨Sum.inl (a,γ.1),fun _ heq =>
               γ.2 (_cG Prod.snd (Sum.inl.inj heq))⟩
     else
       MvPolynomial.X ⟨Sum.inl (a,β₀),fun _ heq =>
         h (_cG Prod.snd (Sum.inl.inj heq))⟩
 | Sum.inr () =>
     MvPolynomial.X ⟨Sum.inr (),fun _ heq=>nomatch heq⟩
def D2 (α:S) (rVal:S→A) (dVal:R→ℕ) (fVal:R→A)
   (v:p9 S R):_mP (w6 S R α) A :=
 MvPolynomial.C (rVal v.2)*e3 α rVal dVal fVal v.1
def t3 (α:S) (rVal:S→A) (dVal:R→ℕ) (fVal:R→A) :
   _mP (p9 S R) A →ₐ[A] _mP (w6 S R α) A :=
 MvPolynomial.aeval (D2 α rVal dVal fVal)
def G9 (α:S) :
   _mP (w6 S R α) A →ₐ[A] _mP (p9 S R) A :=
 MvPolynomial.aeval (fun c:w6 S R α=>MvPolynomial.X (c.1,α))
omit [_dE R] in
lemma W3 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) :
   (t3 α rVal dVal fVal).comp (G9 (A:=A) α)=AlgHom.id A _:=by
 apply MvPolynomial.algHom_ext;intro c;simp only [AlgHom.comp_apply,AlgHom.id_apply,G9,t3,aeval_X,D2,hrα,map_one,one_mul]
 rcases c with ⟨⟨a,β₀⟩ | ⟨⟩,hc⟩
 · have hne:β₀≠α:=fun h=>hc a (by subst h;rfl)
   simp [e3,hne]
 · simp [e3]
omit [_dE R] in
lemma U2 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) :
   Function.Surjective (t3 α rVal dVal fVal):=by
 intro p
 refine ⟨G9 α p,?_⟩
 have h:=AlgHom.congr_fun (W3 α rVal hrα dVal fVal) p;simpa using h
omit [_dE R] in
lemma M1 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) :
   m4 rVal dVal fVal ≤ RingHom.ker (t3 α rVal dVal fVal).toRingHom:=by
 rw [m4,Ideal.span_le];rintro _ ⟨j,rfl⟩;rw [SetLike.mem_coe,RingHom.mem_ker];change t3 α rVal dVal fVal (r1 rVal dVal fVal j)=0
 rcases j with ⟨c,β,γ⟩ | a
 · simp only [r1,t3,map_sub,map_mul,MvPolynomial.aeval_C,aeval_X,D2]
   change MvPolynomial.C (rVal γ)*(MvPolynomial.C (rVal β)*e3 α rVal dVal fVal c) -
     MvPolynomial.C (rVal β)*(MvPolynomial.C (rVal γ)*e3 α rVal dVal fVal c)=0
   ring
 · simp only [r1,t3,map_sub,map_sum,map_mul,MvPolynomial.aeval_C,aeval_X,D2]
   rw [← Finset.add_sum_erase Finset.univ _ (_fU α)]
   have hα_term:(MvPolynomial.C (rVal α ^ dVal a))*(MvPolynomial.C (rVal α)*e3 α rVal dVal fVal (Sum.inl (a,α))) =
       MvPolynomial.C (fVal a) -
         ∑ γ : {γ:S // γ≠α},MvPolynomial.C (rVal γ.1 ^ (dVal a+1)) *
           MvPolynomial.X ⟨Sum.inl (a,γ.1),fun _ heq =>
             γ.2 (_cG Prod.snd (Sum.inl.inj heq))⟩:=by
     simp [e3,hrα]
   have w:(∑ β∈Finset.univ.erase α,
       (algebraMap A (_mP (w6 S R α) A)) (rVal β ^ dVal a)*(MvPolynomial.C (rVal β)*e3 α rVal dVal fVal (Sum.inl (a,β)))) =
       ∑ γ : {γ:S // γ≠α},MvPolynomial.C (rVal γ.1 ^ (dVal a+1)) *
         MvPolynomial.X ⟨Sum.inl (a,γ.1),fun _ heq =>
           γ.2 (_cG Prod.snd (Sum.inl.inj heq))⟩:=by
     symm
     apply Finset.sum_bij (fun (γ : {γ:S // γ≠α}) _=>γ.1)
     · intro γ _;exact Finset.mem_erase.mpr ⟨γ.2,_fU _⟩
     · intro γ₁ _ γ₂ _ h;exact _sE h
     · intro β hβ;exact ⟨⟨β,(Finset.mem_erase.mp hβ).1⟩,_fU _,rfl⟩
     · intro γ _
       simp only [e3,dif_neg γ.2,MvPolynomial.algebraMap_eq,pow_succ,map_mul];ring
   change (MvPolynomial.C (rVal α ^ dVal a))*(MvPolynomial.C (rVal α)*e3 α rVal dVal fVal (Sum.inl (a,α))) +
     (∑ β∈Finset.univ.erase α,
       (algebraMap A (_mP (w6 S R α) A)) (rVal β ^ dVal a)*(MvPolynomial.C (rVal β)*e3 α rVal dVal fVal (Sum.inl (a,β)))) -
     MvPolynomial.C (fVal a)=0
   rw [hα_term,w];ring
omit [_dE R] in
lemma L6 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) :
   RingHom.ker (t3 α rVal dVal fVal).toRingHom=m4 rVal dVal fVal:=by
 apply le_antisymm _ (M1 α rVal hrα dVal fVal);let I:=m4 rVal dVal fVal;let q:_mP (p9 S R) A →ₐ[A] (_mP (p9 S R) A ⧸ I):=Ideal.Quotient.mkₐ A I
 have u:q.comp ((G9 (A:=A) α).comp (t3 α rVal dVal fVal))=q:=by
   apply MvPolynomial.algHom_ext;intro ⟨c,β⟩
   have w:∀ (c':M3 S R) (γ:S),q (MvPolynomial.X (c',γ))=q (MvPolynomial.C (rVal γ)*MvPolynomial.X (c',α)):=by
     intro c' γ;have hmem:r1 rVal dVal fVal (Sum.inl (c',γ,α))∈I:=Ideal.subset_span ⟨Sum.inl (c',γ,α),rfl⟩;have h0:q (r1 rVal dVal fVal (Sum.inl (c',γ,α)))=0:=eq_zero_iff_mem.mpr hmem;simp only [r1,hrα,map_one,one_mul,map_sub] at h0;exact sub_eq_zero.mp h0
   simp only [AlgHom.comp_apply,t3,aeval_X,D2,map_mul];rw [w c β,map_mul]
   have hC:q (G9 α (MvPolynomial.C (rVal β)))=q (MvPolynomial.C (rVal β)):=by
     simp [G9]
   rw [hC];congr 1
   rcases c with ⟨a,β₀⟩ | ⟨⟩
   · by_cases hβα:β₀=α
     · subst β₀
       simp only [e3,dif_pos trivial,G9,map_sub,map_sum,map_mul,MvPolynomial.aeval_C,aeval_X];have z:r1 rVal dVal fVal (Sum.inr a)∈I:=Ideal.subset_span ⟨Sum.inr a,rfl⟩;have h0:q (r1 rVal dVal fVal (Sum.inr a))=0:=eq_zero_iff_mem.mpr z;simp only [r1,map_sub,map_sum,map_mul] at h0;rw [← Finset.add_sum_erase Finset.univ _ (_fU α)] at h0
       have hα0:q (MvPolynomial.C (rVal α ^ dVal a))*q (MvPolynomial.X (Sum.inl (a,α),α))=q (MvPolynomial.X (Sum.inl (a,α),α)):=by
         simp [hrα]
       rw [hα0] at h0
       have v:(∑ γ∈Finset.univ.erase α,q (MvPolynomial.C (rVal γ ^ dVal a))*q (MvPolynomial.X (Sum.inl (a,γ),γ))) =
           ∑ γ : {γ:S // γ≠α},
             q ((algebraMap A (_mP (p9 S R) A)) (rVal γ.1 ^ (dVal a+1)))*q (MvPolynomial.X (Sum.inl (a,γ.1),α)):=by
         symm
         apply Finset.sum_bij (fun (γ : {γ:S // γ≠α}) _=>γ.1)
         · intro γ _;exact Finset.mem_erase.mpr ⟨γ.2,_fU _⟩
         · intro γ₁ _ γ₂ _ h;exact _sE h
         · intro γ hγ;exact ⟨⟨γ,(Finset.mem_erase.mp hγ).1⟩,_fU _,rfl⟩
         · intro γ _
           rw [w (Sum.inl (a,γ.1)) γ.1,map_mul,MvPolynomial.algebraMap_eq,pow_succ,map_mul,map_mul];ring
       rw [v] at h0;exact (eq_sub_of_add_eq (sub_eq_zero.mp h0)).symm
     · simp [e3,hβα,G9]
   · simp [e3,G9]
 intro p hp;rw [RingHom.mem_ker] at hp;have y:t3 α rVal dVal fVal p=0:=hp
 have hq:q p=0:=by
   have h1:=AlgHom.congr_fun u p;simp only [AlgHom.comp_apply,y,map_zero] at h1;exact h1.symm
 exact eq_zero_iff_mem.mp hq
def s7 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) :
   (_mP (p9 S R) A ⧸ m4 rVal dVal fVal) ≃+*
     _mP (w6 S R α) A :=
 (Ideal.quotEquivOfEq (L6 α rVal hrα dVal fVal).symm).trans
   (RingHom.quotientKerEquivOfSurjective (U2 α rVal hrα dVal fVal))
omit [_dE R] in
lemma M5 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) (p:_mP (p9 S R) A) :
   s7 α rVal hrα dVal fVal (_iQ _ p)=t3 α rVal dVal fVal p:=rfl
omit [_dE R] in
lemma T6 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) (a:A) :
   s7 α rVal hrα dVal fVal (_iQ _ (MvPolynomial.C a))=MvPolynomial.C a:=by
 rw [M5,t3,MvPolynomial.aeval_C];rfl
omit [_dE R] in
lemma Q0 (α:S) (rVal:S→A) (hrα:rVal α=1)
   (dVal:R→ℕ) (fVal:R→A) :
   s7 α rVal hrα dVal fVal (_iQ _ (MvPolynomial.X (Sum.inr (),α)))=MvPolynomial.X ⟨Sum.inr (),fun _ heq=>nomatch heq⟩:=by
 rw [M5,t3,aeval_X,D2,e3,hrα,map_one,one_mul]
omit [_dE S] [_dE R] in
lemma E7 (rVal:S→A) (dVal:R→ℕ) (fVal:R→A) :
   m4 rVal dVal fVal⊔Ideal.span (Set.range (MvPolynomial.X:p9 S R→_)) =
     Ideal.comap (MvPolynomial.eval₂Hom (RingHom.id A) (fun _:p9 S R=>(0:A)))
       (Ideal.span (Set.range fVal)):=by
 let z:_mP (p9 S R) A →+* A:=MvPolynomial.eval₂Hom (RingHom.id A) (fun _=>0);let m:Ideal (_mP (p9 S R) A):=Ideal.span (Set.range MvPolynomial.X);apply le_antisymm
 · refine sup_le ?_ ?_
   · rw [m4,Ideal.span_le]
     rintro _ ⟨j,rfl⟩;rw [SetLike.mem_coe,Ideal.mem_comap]
     rcases j with ⟨c,β,γ⟩ | a
     · simp [r1]
     · simp only [r1,map_sub,map_sum,map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',RingHom.id_apply,mul_zero,Finset.sum_const_zero,zero_sub]
       exact Submodule.neg_mem _ (Ideal.subset_span ⟨a,rfl⟩)
   · rw [Ideal.span_le]
     rintro _ ⟨v,rfl⟩;rw [SetLike.mem_coe,Ideal.mem_comap];simp
 · have w:∀ p:_mP (p9 S R) A,p - MvPolynomial.C (z p)∈m:=by
     intro p
     induction p using MvPolynomial.induction_on with
     | C a=>simp [z]
     | add p₁ p₂ h₁ h₂ =>
       have h:(p₁+p₂) - MvPolynomial.C (z (p₁+p₂))=(p₁ - MvPolynomial.C (z p₁))+(p₂ - MvPolynomial.C (z p₂)):=by
         rw [map_add,map_add];ring
       rw [h];exact Ideal.add_mem _ h₁ h₂
     | mul_X p v _ =>
       have h0:z (p*MvPolynomial.X v)=0:=by simp [z]
       rw [h0,map_zero,sub_zero];exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v,rfl⟩)
   intro p hp;rw [Ideal.mem_comap] at hp;have o:p - MvPolynomial.C (z p)∈m:=w p
   have y:MvPolynomial.C (z p)∈m4 rVal dVal fVal⊔m:=by
     have f:Ideal.map MvPolynomial.C (Ideal.span (Set.range fVal)) ≤ m4 rVal dVal fVal⊔m:=by
       rw [Ideal.map_span,Ideal.span_le];rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
       have u:MvPolynomial.C (fVal a)=(∑ β:S,MvPolynomial.C (rVal β ^ dVal a)*MvPolynomial.X (Sum.inl (a,β),β)) -
           r1 rVal dVal fVal (Sum.inr a):=by
         simp [r1]
       rw [u]
       refine Ideal.sub_mem _ ?_ (Ideal.mem_sup_left (Ideal.subset_span ⟨Sum.inr a,rfl⟩))
       exact Ideal.mem_sup_right (Ideal.sum_mem _ fun β _ =>
         Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(Sum.inl (a,β),β),rfl⟩))
     exact f (Ideal.mem_map_of_mem MvPolynomial.C hp)
   have t:p=(p - MvPolynomial.C (z p))+MvPolynomial.C (z p):=by ring
   rw [t];exact Ideal.add_mem _ (Ideal.mem_sup_right o) y
lemma D7 {B Q M_B M_Q:Type u}
   [_cR B] [_cR Q] [_cR M_B] [_cR M_Q]
   [Algebra B M_B] [Algebra Q M_Q]
   (ψ:B →+* Q) (h₀:B) (fLoc:M_B →+* M_Q)
   [_lAw h₀ M_B] [_lAw (ψ h₀) M_Q]
   (hcomm:∀ b:B,fLoc (algebraMap B M_B b)=algebraMap Q M_Q (ψ b))
   (hclear:∀ q:Q,∃ (N:ℕ) (b:B),(ψ h₀) ^ N*q=ψ b) :
   Function.Surjective fLoc:=by
 intro z
 obtain ⟨⟨q,⟨_,k,rfl⟩⟩,hzq⟩:=IsLocalization.surj (_sP (ψ h₀)) z
 obtain ⟨N,b,o⟩:=hclear q
 let s:_sP h₀:=⟨h₀ ^ (N+k),⟨N+k,rfl⟩⟩
 refine ⟨IsLocalization.mk' M_B b s,?_⟩
 have hu:IsUnit (algebraMap Q M_Q ((ψ h₀) ^ (N+k))):=IsLocalization.map_units M_Q (⟨(ψ h₀) ^ (N+k),N+k,rfl⟩:_sP (ψ h₀));apply hu.mul_left_cancel
 have t:algebraMap Q M_Q ((ψ h₀) ^ (N+k))*fLoc (IsLocalization.mk' M_B b s)=algebraMap Q M_Q (ψ b):=by
   have w:fLoc (algebraMap B M_B (h₀ ^ (N+k))*IsLocalization.mk' M_B b s)=fLoc (algebraMap B M_B b):=by
     congr 1;have y:=IsLocalization.mk'_spec' M_B b s;simpa only [mul_comm,s] using y
   rw [map_mul,hcomm,hcomm,map_pow] at w;exact w
 have p:algebraMap Q M_Q ((ψ h₀) ^ (N+k))*z=algebraMap Q M_Q (ψ b):=by
   have v:z*algebraMap Q M_Q ((ψ h₀) ^ k)=algebraMap Q M_Q q:=hzq
   calc algebraMap Q M_Q ((ψ h₀) ^ (N+k))*z
     _ = algebraMap Q M_Q ((ψ h₀) ^ N)*(z*algebraMap Q M_Q ((ψ h₀) ^ k)):=by
         rw [pow_add,map_mul];ring
     _ = algebraMap Q M_Q ((ψ h₀) ^ N)*algebraMap Q M_Q q:=by rw [v]
     _ = algebraMap Q M_Q ((ψ h₀) ^ N*q):=(map_mul _ _ _).symm
     _ = algebraMap Q M_Q (ψ b):=by rw [o]
 exact t.trans p.symm
end PolyElim
section BundleConstruction
variable {k:Type u} [Field k] {X:Scheme.{u}} {f:X⟶Spec (_cO k)}
variable (D:i8 k X f) [_qC f] [_iS f]
variable (E:Q3 D)
abbrev d1:=Fin D.m→Fin (D.n+1)
abbrev Y1:=M3 (d1 D) (Fin E.r)
abbrev _R:=p9 (d1 D) (Fin E.r)
abbrev _c:=_mP (_R D E) k
abbrev x4:Scheme.{u}:=_L (_c D E) (Fin D.m) D.n
abbrev _g:=_mP (Fin D.n) (_c D E)
def n5:k →+* _c D E:=MvPolynomial.C
def _v:_c D E →+* k:=MvPolynomial.eval₂Hom (RingHom.id k) (fun _=>0)
lemma K4:Function.Surjective (_v D E):=fun c =>
 ⟨MvPolynomial.C c,by simp [_v]⟩
def b3 (c:Y1 D E) (β:d1 D):_c D E:=MvPolynomial.X (c,β)
abbrev A0:=Y0 (d1 D) (Fin E.r)
def j6:A0 D E→ℕ
 | Sum.inl _=>1
 | Sum.inr a=>E.d a
def k5:A0 D E→_s (_c D E) (Fin D.m) D.n
 | Sum.inl (c,β,γ) =>
     _a (_c D E) (Fin D.m) D.n γ*d2 (_c D E) (Fin D.m) D.n (b3 D E c β) -
     _a (_c D E) (Fin D.m) D.n β*d2 (_c D E) (Fin D.m) D.n (b3 D E c γ)
 | Sum.inr a =>
     (∑ β:d1 D,
       (_a (_c D E) (Fin D.m) D.n β) ^ (E.d a)*d2 (_c D E) (Fin D.m) D.n (b3 D E (Sum.inl (a,β)) β)) -
     _W (Fin D.m) D.n (n5 D E) (E.F a)
lemma j7 (j:A0 D E) :
   k5 D E j∈_b (_c D E) (Fin D.m) D.n (j6 D E j):=by
 rcases j with ⟨c,β,γ⟩ | a
 · dsimp only [j6,k5]
   refine sub_mem ?_ ?_
   · simpa only [add_zero] using SetLike.GradedMul.mul_mem
       (_f (_c D E) (Fin D.m) D.n γ)
       (d5 (_c D E) (Fin D.m) D.n (b3 D E c β))
   · simpa only [add_zero] using SetLike.GradedMul.mul_mem
       (_f (_c D E) (Fin D.m) D.n β)
       (d5 (_c D E) (Fin D.m) D.n (b3 D E c γ))
 · dsimp only [j6,k5]
   refine sub_mem ?_ ?_
   · refine sum_mem fun β _=>?_
     simpa only [add_zero] using SetLike.GradedMul.mul_mem
       (h7 (_c D E) (Fin D.m) D.n β (E.d a))
       (d5 (_c D E) (Fin D.m) D.n (b3 D E (Sum.inl (a,β)) β))
   · exact (_W (Fin D.m) D.n (n5 D E)).map_mem (E.hF_deg a)
def m9:(x4 D E).IdealSheafData :=
 n7 (_c D E) (Fin D.m) D.n
   (j6 D E) (k5 D E) (j7 D E)
abbrev p8:Scheme.{u}:=(m9 D E).subscheme
abbrev _S:p8 D E⟶x4 D E:=(m9 D E).subschemeι
def _A (α:d1 D) :
   Ideal (Away (_b (_c D E) (Fin D.m) D.n)
     (_a (_c D E) (Fin D.m) D.n α)) :=
 Ideal.span (Set.range fun j:A0 D E =>
   _l (_c D E) (Fin D.m) D.n α (j6 D E j) (k5 D E j)
     (j7 D E j))
lemma E6 (α:d1 D) :
   (m9 D E).ideal (_o (_c D E) (Fin D.m) D.n α) =
     Ideal.map (_m (_c D E) (Fin D.m) D.n α).hom.hom
       (_A D E α) :=
 t5 (_c D E) (Fin D.m) D.n
   (j6 D E) (k5 D E) (j7 D E) α
lemma x9 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α:ι→Fin (n+1)) (d:ℕ) {P Q:_s R ι n}
   (hP:P∈_b R ι n d) (hQ:Q∈_b R ι n d) :
   _l R ι n α d (P - Q) (sub_mem hP hQ) =
     _l R ι n α d P hP - _l R ι n α d Q hQ:=by
 rw [val_injective_iff,HomogeneousLocalization.val_sub,
   _Q,_Q,_Q]
 have h1:Localization.mk (P - Q)
       (⟨_a R ι n α ^ d,d,rfl⟩:_sP (_a R ι n α)) +
     Localization.mk Q
       (⟨_a R ι n α ^ d,d,rfl⟩:_sP (_a R ι n α)) =
     Localization.mk P
       (⟨_a R ι n α ^ d,d,rfl⟩:_sP (_a R ι n α)):=by
   rw [Localization.add_mk_self,sub_add_cancel]
 exact eq_sub_of_add_eq h1
lemma l7 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (β:ι→Fin (n+1)) (c:R) :
   _a R ι n β*d2 R ι n c∈_b R ι n 1:=by
 simpa only [add_zero] using SetLike.GradedMul.mul_mem
   (_f R ι n β) (d5 R ι n c)
lemma J1 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (β:ι→Fin (n+1)) (d:ℕ) (c:R) :
   _a R ι n β ^ d*d2 R ι n c∈_b R ι n d:=by
 simpa only [add_zero] using SetLike.GradedMul.mul_mem
   (h7 R ι n β d) (d5 R ι n c)
lemma j9 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α β:ι→Fin (n+1)) (c:R)
   (hmem:_a R ι n β*d2 R ι n c∈_b R ι n 1) :
   _l R ι n α 1 (_a R ι n β*d2 R ι n c) hmem =
     _j R ι n α β *
       fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α)) (_i R ι n c):=by
 have h:=u0 R ι n α (_f R ι n β) (d5 R ι n c);rw [A3,d8] at h;exact h
lemma F9 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α β:ι→Fin (n+1)) (d:ℕ) (c:R)
   (hmem:_a R ι n β ^ d*d2 R ι n c∈_b R ι n d) :
   _l R ι n α d (_a R ι n β ^ d*d2 R ι n c) hmem =
     _j R ι n α β ^ d *
       fromZeroRingHom (_b R ι n)
         (_sP (_a R ι n α)) (_i R ι n c):=by
 have h:=u0 R ι n α (h7 R ι n β d) (d5 R ι n c);rw [g8,d8] at h;exact h
lemma T3 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ)
   (α:ι→Fin (n+1)) (d:ℕ) {K:Type*} (s:Finset K)
   (u:K→_s R ι n) (hu:∀ b∈s,u b∈_b R ι n d) :
   _l R ι n α d (∑ b∈s,u b) (sum_mem hu)=∑ b∈s.attach,_l R ι n α d (u b.1) (hu b.1 b.2):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [k8]
 | insert a s has ih =>
   have v:(∑ b∈s,u b)∈_b R ι n d:=sum_mem fun b hb=>hu b (Finset.mem_insert_of_mem hb);have z:(∑ b∈insert a s,u b)=u a+∑ b∈s,u b:=sum_insert has
   have w:_l R ι n α d (∑ b∈insert a s,u b) (sum_mem hu) =
       _l R ι n α d (u a) (hu a (Finset.mem_insert_self a s)) +
       _l R ι n α d (∑ b∈s,u b) v:=by
     rw [← A4];simp only [z]
   rw [w,ih (fun b hb=>hu b (Finset.mem_insert_of_mem hb)),Finset.attach_insert,sum_insert (by simp [has]),Finset.sum_image (fun x _ y _ hxy=>_sE (Subtype.mk.inj hxy))]
lemma V3 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (α:ι→Fin (n+1))
   (x:Away (_b R ι n) (_a R ι n α)) :
   (1:Away (_b R ι n) (_a R ι n α))*x=x:=by
 rw [val_injective_iff,val_mul,HomogeneousLocalization.val_one,one_mul]
lemma R4 (R:Type u) [_cR R]
   (ι:Type) [Fintype ι] [_nE ι] [_dE ι] (n:ℕ) (α:ι→Fin (n+1))
   (a b c:Away (_b R ι n) (_a R ι n α)) :
   a*b*c=a*(b*c):=by
 rw [val_injective_iff,val_mul,val_mul,val_mul,val_mul,mul_assoc]
lemma Y9 {A:Type u} [_cR A] (I J:Ideal A):I⊔J=J⊔I:=sup_comm I J
lemma K3 {R S:Type u} [_cR R] [_cR S] (f:R →+* S)
   (hf:Function.Bijective f) {I J:Ideal R} (h:Ideal.map f I=Ideal.map f J):I=J:=by
 rw [← Ideal.comap_map_of_bijective f hf (I:=I),h,Ideal.comap_map_of_bijective f hf]
lemma j0 (α:d1 D) :
   Ideal.map (_K k (Fin D.m) D.n (_R D E) α).toRingHom (_A D E α) =
     m4 (_j k (Fin D.m) D.n α) E.d
       (fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a)):=by
 let eH:Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α) →+*
     _mP (_R D E)
       (Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)) :=
   (_K k (Fin D.m) D.n (_R D E) α).toRingHom
 dsimp only [_A,m4];rw [Ideal.map_span];congr 1
 have z:∀ j:A0 D E,
     eH (_l (_c D E) (Fin D.m) D.n α (j6 D E j) (k5 D E j)
       (j7 D E j)) =
     r1 (_j k (Fin D.m) D.n α) E.d
       (fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a)) j:=by
   intro j
   rcases j with ⟨c,β,γ⟩ | a
   · have h1:_l (_c D E) (Fin D.m) D.n α 1 (k5 D E (Sum.inl (c,β,γ)))
         (j7 D E (Sum.inl (c,β,γ))) =
         _j (_c D E) (Fin D.m) D.n α γ *
           fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n α))
             (_i (_c D E) (Fin D.m) D.n (b3 D E c β)) -
         _j (_c D E) (Fin D.m) D.n α β *
           fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n α))
             (_i (_c D E) (Fin D.m) D.n (b3 D E c γ)):=by
       dsimp only [k5]
       rw [x9 (_c D E) (Fin D.m) D.n α 1
         (l7 (_c D E) (Fin D.m) D.n γ (b3 D E c β))
         (l7 (_c D E) (Fin D.m) D.n β (b3 D E c γ))]
       exact congrArg₂ (· - ·)
         (j9 (_c D E) (Fin D.m) D.n α γ (b3 D E c β) _)
         (j9 (_c D E) (Fin D.m) D.n α β (b3 D E c γ) _)
     dsimp only [j6,b3];rw [h1,map_sub eH,map_mul eH,map_mul eH]
     exact congrArg₂ (· - ·)
       (congrArg₂ (·*·)
         (d4 k (Fin D.m) D.n (_R D E) α γ)
         (b7 k (Fin D.m) D.n (_R D E) α (c,β)))
       (congrArg₂ (·*·)
         (d4 k (Fin D.m) D.n (_R D E) α β)
         (b7 k (Fin D.m) D.n (_R D E) α (c,γ)))
   · have h1:_l (_c D E) (Fin D.m) D.n α (E.d a) (k5 D E (Sum.inr a))
         (j7 D E (Sum.inr a)) =
         (∑ β:d1 D,(_j (_c D E) (Fin D.m) D.n α β) ^ (E.d a) *
           fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n α))
             (_i (_c D E) (Fin D.m) D.n (b3 D E (Sum.inl (a,β)) β))) -
         _l (_c D E) (Fin D.m) D.n α (E.d a)
           (_W (Fin D.m) D.n (n5 D E) (E.F a))
           ((_W (Fin D.m) D.n (n5 D E)).map_mem (E.hF_deg a)):=by
       have w:∀ β∈(Finset.univ:Finset (d1 D)),
           _a (_c D E) (Fin D.m) D.n β ^ (E.d a)*d2 (_c D E) (Fin D.m) D.n (b3 D E (Sum.inl (a,β)) β) ∈
           _b (_c D E) (Fin D.m) D.n (E.d a):=fun β _ =>
         J1 (_c D E) (Fin D.m) D.n β (E.d a)
           (b3 D E (Sum.inl (a,β)) β)
       have v:=x9 (_c D E) (Fin D.m) D.n α (E.d a) (sum_mem w)
         ((_W (Fin D.m) D.n (n5 D E)).map_mem (E.hF_deg a))
       refine v.trans (_cG (· - _) ?_)
       rw [T3 (_c D E) (Fin D.m) D.n α (E.d a) _ _ w,← Finset.sum_attach (s:=Finset.univ)];apply sum_congr rfl;intro β _
       exact F9 (_c D E) (Fin D.m) D.n α β (E.d a)
         (b3 D E (Sum.inl (a,β)) β) _
     dsimp only [j6];rw [h1,map_sub eH,map_sum eH]
     have hF:eH (_l (_c D E) (Fin D.m) D.n α (E.d a)
           (_W (Fin D.m) D.n (n5 D E) (E.F a))
           ((_W (Fin D.m) D.n (n5 D E)).map_mem (E.hF_deg a))) =
         MvPolynomial.C (_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a)) :=
       E9 k (Fin D.m) D.n (_R D E) α (E.d a) (E.F a) (E.hF_deg a)
     rw [hF];congr 1;apply sum_congr rfl;intro β _;rw [map_mul eH,map_pow eH]
     exact congrArg₂ (·*·)
       ((_cG (· ^ E.d a) (d4 k (Fin D.m) D.n (_R D E) α β)).trans
         (map_pow MvPolynomial.C _ _).symm)
       (b7 k (Fin D.m) D.n (_R D E) α (Sum.inl (a,β),β))
 ext x;simp only [Set.mem_image,Set.mem_range,exists_exists_eq_and];exact ⟨fun ⟨j,hj⟩=>⟨j,(z j).symm.trans hj⟩,fun ⟨j,hj⟩=>⟨j,(z j).trans hj⟩⟩
lemma I7 (α:d1 D) (c:Y1 D E) (β γ:d1 D) :
   _iQ (_A D E α)
       (_j (_c D E) (Fin D.m) D.n α γ *
         fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α))
           (_i (_c D E) (Fin D.m) D.n (b3 D E c β))) =
     _iQ (_A D E α)
       (_j (_c D E) (Fin D.m) D.n α β *
         fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α))
           (_i (_c D E) (Fin D.m) D.n (b3 D E c γ))):=by
 have hmem:_l (_c D E) (Fin D.m) D.n α 1
     (k5 D E (Sum.inl (c,β,γ))) (j7 D E (Sum.inl (c,β,γ))) ∈
     _A D E α :=
   Ideal.subset_span ⟨Sum.inl (c,β,γ),rfl⟩
 have w:_l (_c D E) (Fin D.m) D.n α 1
     (k5 D E (Sum.inl (c,β,γ))) (j7 D E (Sum.inl (c,β,γ))) =
     _j (_c D E) (Fin D.m) D.n α γ *
       fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α))
         (_i (_c D E) (Fin D.m) D.n (b3 D E c β)) -
     _j (_c D E) (Fin D.m) D.n α β *
       fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α))
         (_i (_c D E) (Fin D.m) D.n (b3 D E c γ)):=by
   dsimp only [k5]
   rw [x9 (_c D E) (Fin D.m) D.n α 1
     (l7 (_c D E) (Fin D.m) D.n γ (b3 D E c β))
     (l7 (_c D E) (Fin D.m) D.n β (b3 D E c γ))]
   exact congrArg₂ (· - ·)
     (j9 (_c D E) (Fin D.m) D.n α γ (b3 D E c β) _)
     (j9 (_c D E) (Fin D.m) D.n α β (b3 D E c γ) _)
 rw [w] at hmem;exact sub_eq_zero.mp (eq_zero_iff_mem.mpr hmem)
lemma t7 (α:d1 D) :
   Ideal.comap (_C (Fin D.m) D.n (_v D E) α) (a9 D α) =
     _A D E α⊔Ideal.span (Set.range fun m:_R D E =>
       fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α))
         (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m))):=by
 let v:=_K k (Fin D.m) D.n (_R D E) α
 let w:Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α) →+*
     _mP (_R D E)
       (Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)) :=
   v.toRingHom
 have z:Function.Bijective w:=⟨fun x y h=>v.injective h,fun y=>⟨v.symm y,v.apply_symm_apply y⟩⟩
 have t:Ideal.map w
       (Ideal.comap (_C (Fin D.m) D.n (_v D E) α) (a9 D α)) =
     Ideal.map w
       (_A D E α⊔Ideal.span (Set.range fun m:_R D E =>
         fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α))
           (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m)))):=by
   rw [Ideal.map_sup,j0 D E α]
   have o:Ideal.map w (Ideal.span (Set.range fun m:_R D E =>
         fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α))
           (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m)))) =
       Ideal.span (Set.range (MvPolynomial.X:_R D E→_)):=by
     rw [Ideal.map_span];congr 1;ext p;simp only [Set.mem_image,Set.mem_range,exists_exists_eq_and]
     constructor <;> (rintro ⟨m,rfl⟩;refine ⟨m,?_⟩)
     · exact (b7 k (Fin D.m) D.n (_R D E) α m).symm
     · exact b7 k (Fin D.m) D.n (_R D E) α m
   rw [o,E7,E.hF_span α];have hev:=p0 k (Fin D.m) D.n (_R D E) α
   have u:Ideal.comap (_C (Fin D.m) D.n (_v D E) α) (a9 D α) =
       Ideal.comap w
         (Ideal.comap (MvPolynomial.eval₂Hom (RingHom.id _) (fun _:_R D E=>(0:_)))
           (a9 D α)):=by
     rw [Ideal.comap_comap];exact _cG (fun f=>Ideal.comap f (a9 D α)) hev.symm
   rw [u];exact Ideal.map_comap_of_surjective w z.2 _
 exact K3 w z t
def m8 (α:d1 D) :
   (Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α) ⧸ _A D E α) ≃+*
     _mP (w6 (d1 D) (Fin E.r) α)
       (Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)) :=
 (Ideal.quotientEquiv (_A D E α)
     (m4 (_j k (Fin D.m) D.n α) E.d
       (fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a)))
     (_K k (Fin D.m) D.n (_R D E) α)
     (j0 D E α).symm).trans
   (s7 α (_j k (Fin D.m) D.n α) (o3 k (Fin D.m) D.n α)
     E.d (fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a)))
omit [_qC f] [_iS f] in
lemma P8 (α:d1 D) :
   IsDomain (Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α)) :=
 (_t k (Fin D.m) D.n α).symm.toRingEquiv.toMulEquiv.isDomain _
lemma L8 {σ:Type} {R:Type u} [_cR R] (h:IsDomain R) :
   IsDomain (_mP σ R):=inferInstance
lemma T8 (α:d1 D) :
   IsDomain (Away (_b (_c D E) (Fin D.m) D.n)
     (_a (_c D E) (Fin D.m) D.n α) ⧸ _A D E α):=by
 have:IsDomain (_mP (w6 (d1 D) (Fin E.r) α)
     (Away (_b k (Fin D.m) D.n) (_a k (Fin D.m) D.n α))) :=
   L8 (P8 D α)
 exact (m8 D E α).toMulEquiv.isDomain _
abbrev _U (α:d1 D):(p8 D E).Opens :=
 _S D E ⁻¹ᵁ (_o (_c D E) (Fin D.m) D.n α).1
lemma n0 (α:d1 D):IsAffineOpen (_U D E α):=(_o (_c D E) (Fin D.m) D.n α).2.preimage (_S D E)
lemma t0:(⨆ α:d1 D,_U D E α)=⊤:=by
 apply le_antisymm le_top;intro x _;rw [_mS]
 have hx:_S D E x∈⨆ α:d1 D,(_o (_c D E) (Fin D.m) D.n α).1:=by
   rw [e7];trivial
 rw [_mS] at hx;exact hx
def n1 (α:d1 D) :
   (Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α) ⧸ _A D E α) ≃+*
     Γ(p8 D E,_U D E α):=by
 let U:=_o (_c D E) (Fin D.m) D.n α
 let φ:Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α) →+* Γ(p8 D E,_U D E α) :=
   ((_m (_c D E) (Fin D.m) D.n α).hom≫(_S D E).app U.1).hom
 have hsurj:Function.Surjective φ:=by
   have h1:=Scheme.IdealSheafData.subschemeι_app_surjective (m9 D E) U;have h2:Function.Surjective (_m (_c D E) (Fin D.m) D.n α).hom.hom:=((_iB _).mp inferInstance).2;exact h1.comp h2
 have hker:RingHom.ker φ=_A D E α:=by
   have h1:RingHom.ker ((_S D E).app U.1).hom=(m9 D E).ideal U:=Scheme.IdealSheafData.ker_subschemeι_app (m9 D E) U
   have w:=(_iB
     (_m (_c D E) (Fin D.m) D.n α).hom).mp inferInstance
   change Ideal.comap (_m (_c D E) (Fin D.m) D.n α).hom.hom
     (RingHom.ker ((_S D E).app U.1).hom)=_A D E α
   rw [h1,E6 D E α];exact Ideal.comap_map_of_bijective _ w
 exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
lemma r4 (α:d1 D):IsDomain Γ(p8 D E,_U D E α):=by
 have:=T8 D E α
 exact (n1 D E α).symm.toMulEquiv.isDomain _
lemma I6 (α:d1 D):(_U D E α:Set (p8 D E)).Nonempty:=by
 have haff:=n0 D E α
 have:=r4 D E α
 have hne:_nE (Spec Γ(p8 D E,_U D E α)):=⟨⟨⊥,Ideal.isPrime_bot⟩⟩
 rcases hne with ⟨p⟩
 refine ⟨haff.fromSpec p,?_⟩
 have hr:=haff.range_fromSpec;rw [← hr];exact ⟨p,rfl⟩
lemma u4 (α:d1 D) :
   IsPreirreducible (_U D E α:Set (p8 D E)):=by
 have haff:=n0 D E α
 have:=r4 D E α
 have:IrreducibleSpace (PrimeSpectrum Γ(p8 D E,_U D E α)):=inferInstance
 have hirr:IsIrreducible (Set.univ:Set (Spec Γ(p8 D E,_U D E α))):=IrreducibleSpace.isIrreducible_univ _;have w:Set.range haff.fromSpec=(_U D E α:Set (p8 D E)):=haff.range_fromSpec;rw [← w,← Set.image_univ];exact hirr.image haff.fromSpec haff.fromSpec.continuous.continuousOn |>.isPreirreducible
lemma L4 (α β:d1 D) :
   ((_U D E α:Set (p8 D E)) ∩ (_U D E β:Set (p8 D E))).Nonempty:=by
 let rW:=(_m (_c D E) (Fin D.m) D.n α).hom
   (_j (_c D E) (Fin D.m) D.n α β)
 let rV:Γ(p8 D E,_U D E α):=(_S D E).app (_o (_c D E) (Fin D.m) D.n α).1 rW
 have z:_U D E α⊓_U D E β=(p8 D E).basicOpen rV:=by
   dsimp only [_U,rV,rW];rw [← Scheme.preimage_basicOpen (_S D E) rW,p7 (_c D E) (Fin D.m) D.n α β];rfl
 change ((_U D E α⊓_U D E β:(p8 D E).Opens):Set (p8 D E)).Nonempty;rw [z]
 have p:rV≠0:=by
   intro h0
   have o:m8 D E α (_iQ _ (_j (_c D E) (Fin D.m) D.n α β))=0:=by
     have h1:n1 D E α (_iQ _ (_j (_c D E) (Fin D.m) D.n α β))=0:=h0;have h2:_iQ (_A D E α) (_j (_c D E) (Fin D.m) D.n α β)=0:=(n1 D E α).injective (h1.trans (map_zero _).symm);rw [h2,map_zero]
   have v:m8 D E α (_iQ _ (_j (_c D E) (Fin D.m) D.n α β))=MvPolynomial.C (_j k (Fin D.m) D.n α β):=by
     dsimp only [m8,RingEquiv.trans_apply]
     change s7 α _ _ _ _ (_iQ _
       (_K k (Fin D.m) D.n (_R D E) α
         (_j (_c D E) (Fin D.m) D.n α β)))=_
     rw [d4,T6]
   rw [v] at o;have u:_j k (Fin D.m) D.n α β=0:=MvPolynomial.C_injective _ _ (o.trans (map_zero _).symm)
   have w:(_j k (Fin D.m) D.n α β).val=0:=by
     rw [u,HomogeneousLocalization.val_zero]
   rw [e4,← Localization.mk_zero (1:_sP (_a k (Fin D.m) D.n α)),mk_eq_mk_iff] at w
   obtain ⟨⟨c,N,hN⟩,hc⟩:=r_iff_exists.mp w
   simp only [Submonoid.coe_one,one_mul,mul_zero] at hc
   have y:_a k (Fin D.m) D.n α ^ N*_a k (Fin D.m) D.n β=0:=by
     dsimp only at hN;rwa [← hN] at hc
   have:IsDomain (_s k (Fin D.m) D.n):=inferInstance
   rcases mul_eq_zero.mp y with hα0 | hβ0
   · exact D4 k (Fin D.m) D.n α (eq_zero_of_pow_eq_zero hα0)
   · exact D4 k (Fin D.m) D.n β hβ0
 have haff:=n0 D E α
 have:=r4 D E α
 have t:(⟨⊥,Ideal.isPrime_bot⟩:PrimeSpectrum Γ(p8 D E,_U D E α)) ∈
     PrimeSpectrum.basicOpen rV:=by
   change rV ∉ (⊥ : Ideal _);simpa using p
 rw [← haff.fromSpec_preimage_basicOpen rV] at t;exact ⟨haff.fromSpec ⟨⊥,Ideal.isPrime_bot⟩,t⟩
instance _ay:IsIntegral (p8 D E):=by
 have:_nE (p8 D E):=let ⟨x,_⟩:=I6 D E (fun _=>0);⟨x⟩
 have:IrreducibleSpace (p8 D E) :=
   { isPreirreducible_univ:=by
       intro O₁ O₂ hO₁ hO₂ ⟨x₁,_,hx₁⟩ ⟨x₂,_,hx₂⟩
       have hx₁_cov:x₁∈⨆ α,_U D E α:=by rw [t0];trivial
       have hx₂_cov:x₂∈⨆ α,_U D E α:=by rw [t0];trivial
       rw [_mS] at hx₁_cov hx₂_cov
       rcases hx₁_cov with ⟨α,hx₁α⟩
       rcases hx₂_cov with ⟨β,hx₂β⟩
       have h1:(_U D E α:Set (p8 D E)) ∩ (O₁ ∩ (_U D E β:Set (p8 D E))) |>.Nonempty:=by
         have h:=u4 D E α O₁ (_U D E β) hO₁ (_U D E β).2
           ⟨x₁,hx₁α,hx₁⟩ (L4 D E α β)
         exact h
       rcases h1 with ⟨y,hyα,hyO₁,hyβ⟩
       have h2:=u4 D E β O₁ O₂ hO₁ hO₂ ⟨y,hyβ,hyO₁⟩ ⟨x₂,hx₂β,hx₂⟩
       rcases h2 with ⟨z,_,hzO₁,hzO₂⟩
       exact ⟨z,trivial,hzO₁,hzO₂⟩
     toNonempty:=inferInstance }
 have t:∀ x:p8 D E,_root_.IsReduced ((p8 D E).presheaf.stalk x):=by
   intro x
   have v:x∈⨆ α,_U D E α:=by rw [t0];trivial
   rw [_mS] at v
   rcases v with ⟨α,hxα⟩
   have haff:=n0 D E α
   have:=r4 D E α
   have u:x∈Set.range haff.fromSpec:=by rw [haff.range_fromSpec];exact hxα
   rcases u with ⟨p,rfl⟩
   have:IsReduced (Spec Γ(p8 D E,_U D E α)):=(affine_isReduced_iff _).mpr inferInstance
   have w:IsIso (haff.fromSpec.stalkMap p):=inferInstance;have hinj:_fJ (haff.fromSpec.stalkMap p).hom:=((_iB _).mp w).1
   refine ⟨fun a ⟨m,hm⟩=>hinj ?_⟩
   rw [map_zero]
   exact IsReduced.eq_zero _ ⟨m,by rw [← map_pow,hm,map_zero]⟩
 have:IsReduced (p8 D E):=isReduced_of_isReduced_stalk (p8 D E)
 exact isIntegral_of_irreducibleSpace_of_isReduced (p8 D E)
def p1:(x4 D E).Opens:=⨆ i:Fin D.m,_d (_c D E) (Fin D.m) D.n i
abbrev _aF:(p8 D E).Opens:=_S D E ⁻¹ᵁ p1 D E
abbrev V:Scheme.{u}:=(_aF D E).toScheme
abbrev h9:V D E⟶p8 D E:=(_aF D E).ι
abbrev U6 (i:Fin D.m):(p8 D E).Opens :=
 _S D E ⁻¹ᵁ _d (_c D E) (Fin D.m) D.n i
abbrev _p (i:Fin D.m):Scheme.{u}:=(U6 D E i).toScheme
abbrev b2 (i:Fin D.m):_p D E i⟶p8 D E:=(U6 D E i).ι
lemma Z0 (i:Fin D.m):U6 D E i ≤ _aF D E:=by
 intro x hx;change _S D E x∈p1 D E;dsimp only [p1];rw [_mS];exact ⟨i,hx⟩
def _D (i:Fin D.m):_p D E i⟶V D E :=
 _oL (h9 D E) (b2 D E i) (by
   rw [_sI,_sI];exact Z0 D E i)
lemma f6 (i:Fin D.m):_D D E i≫h9 D E=b2 D E i :=
 _oF _ _ _
instance _ad (i:Fin D.m):_iO (_D D E i):=by
 have:_iO (_D D E i≫h9 D E):=by
   rw [f6];infer_instance
 exact IsOpenImmersion.of_comp (_D D E i) (h9 D E)
def b9 (i:Fin D.m):(V D E).Opens:=h9 D E ⁻¹ᵁ U6 D E i
lemma a3 (i:Fin D.m):(_D D E i).opensRange=b9 D E i:=by
 ext x;constructor
 · rintro ⟨y,rfl⟩
   change h9 D E (_D D E i y)∈U6 D E i
   have h:h9 D E (_D D E i y)=b2 D E i y :=
     _cG (fun m:_p D E i⟶p8 D E=>m y) (f6 D E i)
   rw [h];exact y.2
 · intro hx
   refine ⟨⟨x.1,hx⟩,?_⟩
   apply _sE;exact _cG (fun m:_p D E i⟶p8 D E=>m ⟨x.1,hx⟩) (f6 D E i)
lemma M8:(⨆ i:Fin D.m,b9 D E i)=⊤:=by
 apply le_antisymm le_top;intro x _;rw [_mS];have hx:_S D E (h9 D E x)∈p1 D E:=x.2;dsimp only [p1] at hx;rw [_mS] at hx;exact hx
lemma x8 (i:Fin D.m) (α:d1 D) (hα:α i=0) :
   _U D E α ≤ U6 D E i:=by
 intro x hx;change _S D E x∈_d (_c D E) (Fin D.m) D.n i;dsimp only [_d];rw [_mS]
 refine ⟨α,?_⟩
 rw [_mS];exact ⟨hα,hx⟩
instance T9 (i:Fin D.m):_nE (_p D E i):=by
 obtain ⟨x,hx⟩:=I6 D E (fun _=>0)
 exact ⟨⟨x,x8 D E i (fun _=>0) rfl hx⟩⟩
instance _aH:_nE (V D E):=by
 have i0:Fin D.m:=⟨0,by have:=D.hm;omega⟩
 obtain ⟨x⟩:=T9 D E i0
 exact ⟨_D D E i0 x⟩
instance _aq (i:Fin D.m):IsIntegral (_p D E i):=isIntegral_of_isOpenImmersion (b2 D E i)
instance _aD:IsIntegral (V D E):=isIntegral_of_isOpenImmersion (h9 D E)
def G8:V D E⟶Spec (_cO k) :=
 h9 D E≫_S D E≫_V (_c D E) (Fin D.m) D.n≫Spec.map (_oH (n5 D E))
instance P4:_iS (G8 D E):=by
 dsimp only [G8]
 have:_iS (Spec.map (_oH (n5 D E))):=IsSeparated.of_isAffineHom _
 have:_iS (_V (_c D E) (Fin D.m) D.n):=inferInstance
 have:_iS (_S D E):=inferInstance
 have:_iS (h9 D E):=inferInstance
 exact comp_mem _ _ _ inferInstance
   (comp_mem _ _ _ inferInstance
     (comp_mem _ _ _ inferInstance inferInstance))
end BundleConstruction
section ZeroSectionAndBMap
variable {k:Type u} [Field k] {X:Scheme.{u}} {f:X⟶Spec (_cO k)}
variable (D:i8 k X f) [_qC f] [_iS f]
variable (E:Q3 D)
def σ₀:W D⟶x4 D E:=a2 (Fin D.m) D.n (_v D E)
instance X6:IsClosedImmersion (σ₀ D E) :=
 m6 (Fin D.m) D.n
   (_v D E) (K4 D E)
lemma d7 (i:Fin D.m) :
   σ₀ D E ⁻¹ᵁ _d (_c D E) (Fin D.m) D.n i =
     _d k (Fin D.m) D.n i:=by
 ext w;change σ₀ D E w∈_d (_c D E) (Fin D.m) D.n i↔w∈_d k (Fin D.m) D.n i;dsimp only [_d];simp only [_mS]
 constructor <;> (rintro ⟨α,hα,hw⟩;refine ⟨α,hα,?_⟩)
 · have hpre:=_2 (Fin D.m) D.n (_v D E) α
   exact (SetLike.ext_iff.mp hpre w).mp hw
 · have hpre:=_2 (Fin D.m) D.n (_v D E) α
   exact (SetLike.ext_iff.mp hpre w).mpr hw
lemma x6:σ₀ D E ⁻¹ᵁ p1 D E=v4 D:=by
 ext w;change σ₀ D E w∈p1 D E↔w∈v4 D;dsimp only [p1,v4];simp only [_mS]
 constructor <;> (rintro ⟨i,hw⟩;refine ⟨i,?_⟩)
 · exact (SetLike.ext_iff.mp (d7 D E i) w).mp hw
 · exact (SetLike.ext_iff.mp (d7 D E i) w).mpr hw
lemma B6 :
   m9 D E ≤ (pZ D≫σ₀ D E).ker:=by
 have:_qC (pZ D≫σ₀ D E):=inferInstance
 rw [← sup_eq_right]
 apply Scheme.IdealSheafData.ext_of_iSup_eq_top
   (_o (_c D E) (Fin D.m) D.n)
   (e7 (_c D E) (Fin D.m) D.n)
 intro α;rw [Scheme.IdealSheafData.ideal_sup,Pi.sup_apply,sup_eq_right];let UM:=_o (_c D E) (Fin D.m) D.n α;let Uk:=_o k (Fin D.m) D.n α;rw [E6 D E α,Scheme.Hom.ker_apply (pZ D≫σ₀ D E) UM,Ideal.map_le_iff_le_comap];rw [_A,Ideal.span_le];rintro _ ⟨j,rfl⟩;rw [SetLike.mem_coe,Ideal.mem_comap,RingHom.mem_ker]
 have hpre:σ₀ D E ⁻¹ᵁ UM.1=Uk.1 :=
   _2 (Fin D.m) D.n (_v D E) α
 have hσ_app:=n9 (Fin D.m) D.n (_v D E) α
 have t:(W D).presheaf.map (_eH hpre.symm).op≫(pZ D).app Uk.1 =
     (pZ D).app (σ₀ D E ⁻¹ᵁ UM.1)≫(Z D).presheaf.map
       (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ UM.1)=pZ D ⁻¹ᵁ Uk.1 from by rw [hpre]).symm).op:=by
   have:=(pZ D).naturality (_eH hpre.symm).op
   exact this.trans (by congr 2)
 let x:=_l (_c D E) (Fin D.m) D.n α (j6 D E j)
   (k5 D E j) (j7 D E j)
 suffices h0:(Z D).presheaf.map
     (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ UM.1)=pZ D ⁻¹ᵁ Uk.1 from by rw [hpre]).symm).op
     ((pZ D).app (σ₀ D E ⁻¹ᵁ UM.1) ((σ₀ D E).app UM.1
       ((_m (_c D E) (Fin D.m) D.n α).hom x)))=0 by
   have h:IsIso ((Z D).presheaf.map
     (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ UM.1)=pZ D ⁻¹ᵁ Uk.1 from by rw [hpre]).symm).op) :=
     CategoryTheory.Functor.map_isIso _ _
   have z:((pZ D≫σ₀ D E).app UM.1) ((_m (_c D E) (Fin D.m) D.n α).hom x) =
       (pZ D).app (σ₀ D E ⁻¹ᵁ UM.1) ((σ₀ D E).app UM.1
         ((_m (_c D E) (Fin D.m) D.n α).hom x)):=by
     rw [_sC];rfl
   rw [z];exact ((_iB _).mp h).1 (h0.trans (map_zero _).symm)
 have v:(_m (_c D E) (Fin D.m) D.n α).hom≫(σ₀ D E).app UM.1≫(pZ D).app (σ₀ D E ⁻¹ᵁ UM.1)≫(Z D).presheaf.map (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ UM.1)=pZ D ⁻¹ᵁ Uk.1 from by rw [hpre]).symm).op =
     _oH (_C (Fin D.m) D.n (_v D E) α) ≫
     (_m k (Fin D.m) D.n α).hom≫(pZ D).app Uk.1:=by
   rw [← t,← _cA ((σ₀ D E).app UM.1),← _cA (_m _ _ _ α).hom];dsimp only [σ₀,UM,Uk];rw [hσ_app,_cA]
 have p:=_cG (fun m=>m x) v
 change (Z D).presheaf.map _ ((pZ D).app (σ₀ D E ⁻¹ᵁ UM.1) ((σ₀ D E).app UM.1
     ((_m _ _ _ α).hom x))) =
   ((pZ D).app Uk.1) ((_m k (Fin D.m) D.n α).hom
     (_C (Fin D.m) D.n (_v D E) α x)) at p
 rw [p]
 have u:_C (Fin D.m) D.n (_v D E) α x∈a9 D α:=by
   have hev:=RingHom.congr_fun (p0 k (Fin D.m) D.n (_R D E) α) x;dsimp only [_v];rw [← hev]
   have o:_K k (Fin D.m) D.n (_R D E) α x ∈
       m4 (_j k (Fin D.m) D.n α) E.d
         (fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a)):=by
     rw [← j0 D E α];exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j,rfl⟩)
   have f:=E7 (_j k (Fin D.m) D.n α) E.d
     (fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a))
   have w:_K k (Fin D.m) D.n (_R D E) α x ∈
       Ideal.comap (MvPolynomial.eval₂Hom (RingHom.id _) (fun _=>0))
         (Ideal.span (Set.range fun a=>_l k (Fin D.m) D.n α (E.d a) (E.F a) (E.hF_deg a))):=by
     rw [← f];exact Ideal.mem_sup_left o
   rw [Ideal.mem_comap,E.hF_span α] at w;exact w
 have y:(_m k (Fin D.m) D.n α).hom
     (_C (Fin D.m) D.n (_v D E) α x) ∈
     RingHom.ker ((pZ D).app Uk.1).hom:=by
   rw [← Scheme.Hom.ker_apply (pZ D) Uk,← w7 D α];exact Ideal.mem_map_of_mem _ u
 exact y
def G7:Z D⟶p8 D E :=
 IsClosedImmersion.lift (_S D E) (pZ D≫σ₀ D E)
   (by
     rw [Scheme.IdealSheafData.ker_subschemeι];exact B6 D E)
lemma c2:G7 D E≫_S D E=pZ D≫σ₀ D E:=IsClosedImmersion.lift_fac _ _ _
def m7:Z D⟶V D E :=
 _oL (h9 D E) (G7 D E) (by
   rw [_sI];rintro _ ⟨z,rfl⟩;change _S D E (G7 D E z)∈p1 D E
   have h:_S D E (G7 D E z)=σ₀ D E (pZ D z) :=
     _cG (fun m:Z D⟶x4 D E=>m z) (c2 D E)
   rw [h];change pZ D z∈σ₀ D E ⁻¹ᵁ p1 D E;rw [x6 D E];exact C9 D ⟨z,rfl⟩)
lemma A6:m7 D E≫h9 D E=G7 D E :=
 _oF _ _ _
instance Z3:IsClosedImmersion (m7 D E):=by
 have h1:m7 D E≫(_S D E ∣_ p1 D E)=Q2 D≫(_q (x6 D E).symm).hom≫(σ₀ D E ∣_ p1 D E):=by
   have:Mono (p1 D E).ι:=inferInstance
   apply (_cM (p1 D E).ι).mp
   rw [_cA,_mR,← _cA,A6,c2,
     _cA,_cA,_mR,← _cA (_q _).hom,
     _x,← _cA,L1]
 have:IsClosedImmersion (Q2 D):=L9 D
 have:IsClosedImmersion (σ₀ D E ∣_ p1 D E):=of_isPullback (_pMR (σ₀ D E) (p1 D E)).flip inferInstance
 have:IsClosedImmersion (_S D E ∣_ p1 D E):=of_isPullback (_pMR (_S D E) (p1 D E)).flip inferInstance
 have:IsClosedImmersion (m7 D E≫(_S D E ∣_ p1 D E)):=by
   rw [h1]
   have:IsClosedImmersion ((_q (x6 D E).symm).hom≫(σ₀ D E ∣_ p1 D E)) :=
     _iCc _ _
   exact _iCc _ _
 exact IsClosedImmersion.of_comp (m7 D E) (_S D E ∣_ p1 D E)
def _n (i:Fin D.m) :
   (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme⟶_p D E i :=
 _oL (b2 D E i) ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι≫G7 D E) (by
   rw [_sI];rintro _ ⟨z,rfl⟩;change _S D E (G7 D E z.1)∈_d (_c D E) (Fin D.m) D.n i
   have h:_S D E (G7 D E z.1)=σ₀ D E (pZ D z.1) :=
     _cG (fun m:Z D⟶x4 D E=>m z.1) (c2 D E)
   rw [h];change pZ D z.1∈σ₀ D E ⁻¹ᵁ _d (_c D E) (Fin D.m) D.n i;rw [d7 D E i];exact z.2)
lemma i6 (i:Fin D.m) :
   _n D E i≫b2 D E i=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι≫G7 D E :=
 _oF _ _ _
lemma _7 (i:Fin D.m) :
   _n D E i≫_D D E i=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι≫m7 D E:=by
 have:Mono (h9 D E):=inferInstance
 apply (_cM (h9 D E)).mp;rw [_cA,f6,i6,_cA,A6]
lemma x7 (i:Fin D.m) :
   m7 D E ⁻¹ᵁ b9 D E i=pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i:=by
 ext z;change _S D E (h9 D E (m7 D E z))∈_d (_c D E) (Fin D.m) D.n i↔_
 have h:_S D E (h9 D E (m7 D E z))=σ₀ D E (pZ D z):=by
   have hc:m7 D E≫h9 D E≫_S D E=pZ D≫σ₀ D E:=by
     rw [← _cA,A6,c2]
   exact _cG (fun m:Z D⟶x4 D E=>m z) hc
 rw [h];exact SetLike.ext_iff.mp (d7 D E i) (pZ D z)
instance W5 (i:Fin D.m):IsClosedImmersion (_n D E i):=by
 have h1:_n D E i≫(_S D E ∣_ _d (_c D E) (Fin D.m) D.n i) =
     r0 D i≫(y7 D i).hom≫(_q (d7 D E i).symm).hom≫(σ₀ D E ∣_ _d (_c D E) (Fin D.m) D.n i):=by
   have:Mono (_d (_c D E) (Fin D.m) D.n i).ι:=inferInstance
   apply (_cM (_d (_c D E) (Fin D.m) D.n i).ι).mp
   rw [_cA,_mR,← _cA,i6,
     _cA,c2,
     _cA,_cA,_cA,_mR,
     ← _cA (_q _).hom,_x,
     ← _cA (y7 D i).hom,← _cA (r0 D i),
     ← _cA (r0 D i),r7 D i,_mR,
     _cA]
 have:IsClosedImmersion (r0 D i):=w0 D i
 have:IsClosedImmersion (σ₀ D E ∣_ _d (_c D E) (Fin D.m) D.n i) :=
   of_isPullback
     (_pMR (σ₀ D E)
       (_d (_c D E) (Fin D.m) D.n i)).flip inferInstance
 have:IsClosedImmersion (_S D E ∣_ _d (_c D E) (Fin D.m) D.n i) :=
   of_isPullback
     (_pMR (_S D E)
       (_d (_c D E) (Fin D.m) D.n i)).flip inferInstance
 have:IsClosedImmersion
     (_n D E i≫(_S D E ∣_ _d (_c D E) (Fin D.m) D.n i)):=by
   rw [h1]
   have hA:IsClosedImmersion
       ((_q (d7 D E i).symm).hom≫(σ₀ D E ∣_ _d (_c D E) (Fin D.m) D.n i)) :=
     _iCc _ _
   have hB:IsClosedImmersion
       ((y7 D i).hom≫(_q (d7 D E i).symm).hom≫(σ₀ D E ∣_ _d (_c D E) (Fin D.m) D.n i)) :=
     _iCc _ _
   exact _iCc _ _
 exact IsClosedImmersion.of_comp (_n D E i)
   (_S D E ∣_ _d (_c D E) (Fin D.m) D.n i)
abbrev R3 (i:Fin D.m):Scheme.{u} :=
 _L (_g D E) {j:Fin D.m // j≠i} D.n
abbrev Z4 (i:Fin D.m):R3 D E i⟶x4 D E :=
 _G (_c D E) (Fin D.m) D.n i
def k7 (i:Fin D.m) :
   R3 D E i≅(_d (_c D E) (Fin D.m) D.n i).toScheme :=
 isoOfRangeEq (Z4 D E i)
   (_d (_c D E) (Fin D.m) D.n i).ι (by
     have h:=_cG (fun O:(x4 D E).Opens=>(O:Set (x4 D E)))
       (g6 (_c D E) (Fin D.m) D.n i)
     simpa [Scheme.Hom.opensRange,_sI] using h)
lemma v2 (i:Fin D.m) :
   (k7 D E i).hom≫(_d (_c D E) (Fin D.m) D.n i).ι=Z4 D E i :=
 _iF _ _ _
def d9 (i:Fin D.m) :
   _p D E i⟶Spec (_cO (_g D E)) :=
 (_S D E ∣_ _d (_c D E) (Fin D.m) D.n i)≫(k7 D E i).inv ≫
   _V (_g D E) {j:Fin D.m // j≠i} D.n
instance W1 (i:Fin D.m):IsProper (d9 D E i):=by
 dsimp only [d9]
 have:IsClosedImmersion (_S D E ∣_ _d (_c D E) (Fin D.m) D.n i) :=
   of_isPullback
     (_pMR (_S D E)
       (_d (_c D E) (Fin D.m) D.n i)).flip inferInstance
 have:IsProper (_S D E ∣_ _d (_c D E) (Fin D.m) D.n i):=inferInstance
 have:IsProper (k7 D E i).inv:=inferInstance
 have:IsProper (_V (_g D E) {j:Fin D.m // j≠i} D.n):=inferInstance
 exact comp_mem _ _ _ inferInstance
   (comp_mem _ _ _ inferInstance inferInstance)
lemma Z9 (i:Fin D.m) :
   d9 D E i≫Spec.map (_oH (MvPolynomial.C.comp (n5 D E))) =
     _D D E i≫G8 D E:=by
 dsimp only [d9,G8];rw [← _cA (_D D E i),f6]
 have hC:_oH (MvPolynomial.C.comp (n5 D E)) =
     _oH (n5 D E) ≫
     _oH (MvPolynomial.C:_c D E →+* _g D E):=rfl
 rw [hC,_sMc,_cA,_cA,← _cA (_V _ _ _) (Spec.map (_oH MvPolynomial.C)),← f9 (_c D E) (Fin D.m) D.n i,
   show _G (_c D E) (Fin D.m) D.n i=(k7 D E i).hom≫(_d (_c D E) (Fin D.m) D.n i).ι from
     (v2 D E i).symm,
   _cA (k7 D E i).hom,_cA (k7 D E i).hom,
   ← _cA (k7 D E i).inv (k7 D E i).hom,
   Iso.inv_hom_id,_cI,← _cA (_S D E ∣_ _),
   ← _cA (_S D E ∣_ _),_mR,_cA,_cA]
lemma G3 (i:Fin D.m) :
   _n D E i≫d9 D E i =
     r0 D i≫πW D i≫Spec.map (_oH (MvPolynomial.map (_v D E))):=by
 let σ_i:V9 D i⟶R3 D E i :=
   a2 {j:Fin D.m // j≠i} D.n (MvPolynomial.map (_v D E))
 have w:_n D E i≫(_S D E ∣_ _d (_c D E) (Fin D.m) D.n i)≫(k7 D E i).inv=r0 D i≫σ_i:=by
   have:Mono (Z4 D E i):=inferInstance
   apply (_cM (Z4 D E i)).mp
   rw [_cA,_cA,_cA,← v2 D E i,← _cA (k7 D E i).inv,Iso.inv_hom_id,_cI,← _cA (_n D E i),_cA (_n D E i),
     _mR,← _cA (_n D E i),i6,
     _cA,c2,← _cA,
     ← _mR (pZ D) (_d k (Fin D.m) D.n i),
     ← r7 D i,_cA (r0 D i),
     F8 D i,_cA (r0 D i)]
   congr 1;rw [v2 D E i];exact z1 (Fin D.m) D.n (_v D E) i
 dsimp only [d9];rw [← _cA (_S D E ∣_ _),← _cA (_n D E i),w,_cA];congr 1
 exact I9 (_g D E) {j:Fin D.m // j≠i} D.n
   (MvPolynomial.map (_v D E))
def c8 (i:Fin D.m) (m:_R D E):Γ(_p D E i,⊤) :=
 (d9 D E i).appTop ((_gS (_cO (_g D E))).inv
   (MvPolynomial.C (MvPolynomial.X m)))
lemma n2 (i:Fin D.m) (m:_R D E) :
   (_n D E i).appTop (c8 D E i m)=0:=by
 dsimp only [c8]
 change ((d9 D E i).appTop≫(_n D E i).appTop)
   ((_gS (_cO (_g D E))).inv (MvPolynomial.C (MvPolynomial.X m)))=0
 rw [← _sCT,G3 D E i,_sCT,
   _sCT]
 have w:=ΓSpecIso_inv_naturality
   (_oH (MvPolynomial.map (σ:=Fin D.n) (_v D E)))
 have h1:(Spec.map (_oH (MvPolynomial.map (_v D E)))).appTop
     ((_gS (_cO (_g D E))).inv (MvPolynomial.C (MvPolynomial.X m))) =
     (_gS (_cO (_mP (Fin D.n) k))).inv
       (MvPolynomial.map (_v D E) (MvPolynomial.C (MvPolynomial.X m))):=by
   exact _cG (fun f=>f (MvPolynomial.C (MvPolynomial.X m))) w.symm
 have h0:MvPolynomial.map (σ:=Fin D.n) (_v D E)
     (MvPolynomial.C (MvPolynomial.X m))=(0:_mP (Fin D.n) k):=by
   rw [MvPolynomial.map_C];simp [_v]
 change (r0 D i).appTop ((πW D i).appTop
   ((Spec.map (_oH (MvPolynomial.map (_v D E)))).appTop _))=0
 rw [h1,h0,map_zero,map_zero,map_zero]
abbrev _1 (i:Fin D.m) (α:d1 D):(_p D E i).Opens:=b2 D E i ⁻¹ᵁ _U D E α
lemma V6 (i:Fin D.m) (α:d1 D) (hα:α i=0) :
   IsIso ((b2 D E i).app (_U D E α)):=by
 have hle:_U D E α ≤ U6 D E i:=x8 D E i α hα
 have w:b2 D E i ''ᵁ _1 D E i α=_U D E α:=by
   ext x;constructor
   · rintro ⟨y,hy,rfl⟩;exact hy
   · intro hx;exact ⟨⟨x,hle hx⟩,hx,rfl⟩
 have h1:(b2 D E i).app (_U D E α)=(p8 D E).presheaf.map (_eH w).op:=by
   have h2:(b2 D E i).app (_U D E α)=(p8 D E).presheaf.map (_hO w.le).op:=by
     simp only [b2,Scheme.Opens.ι_app];congr 1
   rw [h2,_sEl (_hO w.le) (_eH w)]
 rw [h1];exact CategoryTheory.Functor.map_isIso (p8 D E).presheaf (_eH w).op
lemma y1 (i:Fin D.m) (α:d1 D) (hα:α i=0) :
   IsAffineOpen (_1 D E i α):=by
 have hle:_U D E α ≤ U6 D E i:=x8 D E i α hα
 have:_iO (b2 D E i ∣_ _U D E α) :=
   of_isPullback
     (_pMR (b2 D E i) (_U D E α)).flip inferInstance
 have w:IsIso (b2 D E i ∣_ _U D E α):=b1 _ (fun y=>by
   refine ⟨⟨⟨y.1,hle y.2⟩,y.2⟩,?_⟩
   apply _sE;change ((b2 D E i ∣_ _U D E α)≫(_U D E α).ι) ⟨⟨y.1,hle y.2⟩,y.2⟩=y.1;rw [_mR];rfl)
 have haff:IsAffine ((_U D E α).toScheme):=n0 D E α;exact @IsAffine.of_isIso _ _ (b2 D E i ∣_ _U D E α) w haff
def _6 (i:Fin D.m) (α:d1 D) (hα:α i=0) :
   (Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α) ⧸ _A D E α) ≃+*
     Γ(_p D E i,_1 D E i α) :=
 RingEquiv.ofBijective
   (((b2 D E i).app (_U D E α)).hom.comp (n1 D E α).toRingHom)
   (((_iB ((b2 D E i).app (_U D E α))).mp
     (V6 D E i α hα)).comp (n1 D E α).bijective)
lemma I8 (i:Fin D.m) (α:d1 D) (hα:α i=0)
   (x:Away (_b (_c D E) (Fin D.m) D.n)
     (_a (_c D E) (Fin D.m) D.n α)) :
   _6 D E i α hα (_iQ _ x) =
     ((b2 D E i).app (_U D E α))
       ((_S D E).app (_o (_c D E) (Fin D.m) D.n α).1
         ((_m (_c D E) (Fin D.m) D.n α).hom x)):=rfl
lemma u9 {S T:Scheme.{u}} {g₁ g₂:S⟶T} (h:g₁=g₂) (U:T.Opens) :
   g₁.app U≫S.presheaf.map (_eH (by rw [h]:g₂ ⁻¹ᵁ U=g₁ ⁻¹ᵁ U)).op=g₂.app U:=by
 subst h;simp
lemma _X {A B₁ B₂ C:Scheme.{u}}
   (f₁:A⟶B₁) (g₁:B₁⟶C) (f₂:A⟶B₂) (g₂:B₂⟶C)
   (h:f₁≫g₁=f₂≫g₂) (U:C.Opens)
   (hpre:f₂ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)=f₁ ⁻¹ᵁ (g₁ ⁻¹ᵁ U)) :
   g₁.app U≫f₁.app (g₁ ⁻¹ᵁ U)≫A.presheaf.map (_eH hpre).op=g₂.app U≫f₂.app (g₂ ⁻¹ᵁ U):=by
 have h1:g₁.app U≫f₁.app (g₁ ⁻¹ᵁ U)=(f₁≫g₁).app U:=(_sC f₁ g₁ U).symm;have h2:g₂.app U≫f₂.app (g₂ ⁻¹ᵁ U)=(f₂≫g₂).app U:=(_sC f₂ g₂ U).symm;rw [← _cA,h1,h2];exact u9 h U
lemma K1 {A B₁ C₁ B₂ C₂ D:Scheme.{u}}
   (f₁:A⟶B₁) (f₂:B₁⟶C₁) (f₃:C₁⟶D)
   (g₁:A⟶B₂) (g₂:B₂⟶C₂) (g₃:C₂⟶D)
   (h:f₁≫f₂≫f₃=g₁≫g₂≫g₃) (U:D.Opens)
   (hpre:g₁ ⁻¹ᵁ (g₂ ⁻¹ᵁ (g₃ ⁻¹ᵁ U))=f₁ ⁻¹ᵁ (f₂ ⁻¹ᵁ (f₃ ⁻¹ᵁ U))) :
   f₃.app U≫f₂.app (f₃ ⁻¹ᵁ U)≫f₁.app (f₂ ⁻¹ᵁ (f₃ ⁻¹ᵁ U))≫A.presheaf.map (_eH hpre).op=g₃.app U≫g₂.app (g₃ ⁻¹ᵁ U)≫g₁.app (g₂ ⁻¹ᵁ (g₃ ⁻¹ᵁ U)):=by
 have hL:f₃.app U≫f₂.app (f₃ ⁻¹ᵁ U)≫f₁.app (f₂ ⁻¹ᵁ (f₃ ⁻¹ᵁ U))=(f₁≫f₂≫f₃).app U:=by
   rw [← _cA]
   exact (_cG (·≫f₁.app ((f₂≫f₃) ⁻¹ᵁ U)) (_sC f₂ f₃ U).symm).trans
     (_sC f₁ (f₂≫f₃) U).symm
 have hR:g₃.app U≫g₂.app (g₃ ⁻¹ᵁ U)≫g₁.app (g₂ ⁻¹ᵁ (g₃ ⁻¹ᵁ U))=(g₁≫g₂≫g₃).app U:=by
   rw [← _cA]
   exact (_cG (·≫g₁.app ((g₂≫g₃) ⁻¹ᵁ U)) (_sC g₂ g₃ U).symm).trans
     (_sC g₁ (g₂≫g₃) U).symm
 rw [← _cA (f₂.app _),← _cA (f₃.app _),hL,hR];exact u9 h U
lemma R5 {E WC WA VB S:Scheme.{u}}
   (q:E⟶WC) (π:WC⟶S) (bM:E⟶S) (ιC:WC⟶WA) (eV:E⟶VB) (vI:VB⟶WA)
   (hqπ:q≫π=bM) (hqι:q≫ιC=eV≫vI)
   (UW:WA.Opens) (UC:WC.Opens) (UE:E.Opens)
   (hpreW:ιC ⁻¹ᵁ UW=UC) (hpreq:q ⁻¹ᵁ UC=UE) (hpreE:UE=eV ⁻¹ᵁ (vI ⁻¹ᵁ UW))
   (s:Γ(S,⊤)) (t:Γ(WA,UW))
   (hUC:WC.presheaf.map (_hO le_top:UC⟶⊤).op (π.appTop s)=WC.presheaf.map (_eH hpreW.symm).op (ιC.app UW t)) :
   E.presheaf.map (_hO le_top:UE⟶⊤).op (bM.appTop s)=E.presheaf.map (_eH hpreE).op (eV.app (vI ⁻¹ᵁ UW) (vI.app UW t)):=by
 subst hpreE;have happ:=_cG (fun u=>E.presheaf.map (_eH hpreq.symm).op (q.app UC u)) hUC
 have p:E.presheaf.map (_eH hpreq.symm).op
     (q.app UC (WC.presheaf.map (_hO le_top:UC⟶⊤).op (π.appTop s))) =
     E.presheaf.map (_hO le_top:eV ⁻¹ᵁ (vI ⁻¹ᵁ UW)⟶⊤).op (bM.appTop s):=by
   have v:=q.naturality (_hO le_top:UC⟶⊤).op
   have z:WC.presheaf.map (_hO le_top:UC⟶⊤).op≫q.app UC≫E.presheaf.map (_eH hpreq.symm).op=q.appTop≫E.presheaf.map (_hO le_top:eV ⁻¹ᵁ (vI ⁻¹ᵁ UW)⟶⊤).op:=by
     rw [← _cA,v,_cA,← _fC];change q.app ⊤≫_=q.app ⊤≫_;congr 2
   have hb:bM.appTop=π.appTop≫q.appTop:=by rw [← hqπ,_sCT]
   rw [hb];exact _cG (fun m=>m (π.appTop s)) z
 have o:E.presheaf.map (_eH hpreq.symm).op
     (q.app UC (WC.presheaf.map (_eH hpreW.symm).op (ιC.app UW t))) =
     E.presheaf.map (_eH rfl).op (eV.app (vI ⁻¹ᵁ UW) (vI.app UW t)):=by
   have v:=q.naturality (_eH hpreW.symm).op
   have w:eV ⁻¹ᵁ (vI ⁻¹ᵁ UW)=q ⁻¹ᵁ (ιC ⁻¹ᵁ UW):=by rw [hpreW,hpreq]
   have z:ιC.app UW≫WC.presheaf.map (_eH hpreW.symm).op≫q.app UC≫E.presheaf.map (_eH hpreq.symm).op=vI.app UW≫eV.app (vI ⁻¹ᵁ UW):=by
     rw [← _cA (WC.presheaf.map _),v,_cA (q.app _),← _fC];have y:((Opens.map q.base).map (_eH hpreW.symm).op.unop).op≫(_eH hpreq.symm).op=(_eH w).op:=_sEl _ _;rw [y];exact _X q ιC eV vI hqι UW w
   simp only [eqToHom_refl,op_id,CategoryTheory.Functor.map_id,CommRingCat.hom_id,RingHom.id_apply];exact _cG (fun m=>m t) z
 rw [← p,← o];exact happ
lemma B3 {E:Scheme.{u}} {U:E.Opens}
   (h:U=U) (s:Γ(E,U)):E.presheaf.map (_eH h).op s=s:=by
 simp only [eqToHom_refl,op_id,CategoryTheory.Functor.map_id,CommRingCat.hom_id,RingHom.id_apply]
lemma t6 (i:Fin D.m) (α:d1 D) (hα:α i=0)
   (b:_g D E)
   (x:Away (_b (_c D E) (Fin D.m) D.n)
     (_a (_c D E) (Fin D.m) D.n α))
   (hx:i4 (_c D E) (Fin D.m) D.n i α hα x =
     fromZeroRingHom
       (_b (_g D E) {j:Fin D.m // j≠i} D.n)
       (_sP (_a (_g D E) {j:Fin D.m // j≠i} D.n (fun j=>α j.1)))
       (_i (_g D E) {j:Fin D.m // j≠i} D.n b)) :
   ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op)
       ((d9 D E i).appTop ((_gS (_cO (_g D E))).inv b)) =
     _6 D E i α hα (_iQ _ x):=by
 let z:_p D E i⟶R3 D E i:=(_S D E ∣_ _d (_c D E) (Fin D.m) D.n i)≫(k7 D E i).inv
 have v:z≫_V (_g D E) {j:Fin D.m // j≠i} D.n=d9 D E i:=by
   dsimp only [z,d9];rw [_cA]
 have hq_ι:z≫Z4 D E i=b2 D E i≫_S D E:=by
   dsimp only [z];rw [_cA,← v2 D E i,← _cA (k7 D E i).inv,Iso.inv_hom_id,_cI,_mR]
 let o:=(_o (_c D E) (Fin D.m) D.n α).1
 let p:=(_o (_g D E) {j:Fin D.m // j≠i} D.n (fun j=>α j.1)).1
 have w:Z4 D E i ⁻¹ᵁ o=p:=e1 (_c D E) (Fin D.m) D.n i α hα
 have t:z ⁻¹ᵁ p=_1 D E i α:=by
   ext y;change z y∈p↔b2 D E i y∈_U D E α;rw [← w];change Z4 D E i (z y)∈o↔_S D E (b2 D E i y)∈o
   have f:Z4 D E i (z y)=_S D E (b2 D E i y) :=
     _cG (fun m:_p D E i⟶x4 D E=>m y) hq_ι
   rw [f]
 have u:((R3 D E i).presheaf.map (_hO le_top:p⟶⊤).op)
     ((_V (_g D E) {j:Fin D.m // j≠i} D.n).appTop
       ((_gS (_cO (_g D E))).inv b)) =
     ((R3 D E i).presheaf.map (_eH w.symm).op)
       ((Z4 D E i).app o ((_m (_c D E) (Fin D.m) D.n α).hom x)):=by
   have h1:=_cG (fun m=>m b)
     (E8 (_g D E) {j:Fin D.m // j≠i} D.n (fun j=>α j.1))
   have h2:=_cG (fun m=>m x)
     (C0 (_c D E) (Fin D.m) D.n i α hα)
   exact h1.trans ((_cG (_m (_g D E) {j:Fin D.m // j≠i} D.n
     (fun j=>α j.1)).hom hx.symm).trans h2.symm)
 have h:=R5 z (_V (_g D E) {j:Fin D.m // j≠i} D.n)
   (d9 D E i) (Z4 D E i) (b2 D E i) (_S D E) v hq_ι
   o p (_1 D E i α) w t rfl
   ((_gS (_cO (_g D E))).inv b)
   ((_m (_c D E) (Fin D.m) D.n α).hom x) u
 rw [I8];exact h.trans (B3 _ _)
lemma S9 (i:Fin D.m) (α:d1 D) (hα:α i=0) (p:_c D E) :
   ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op)
       ((d9 D E i).appTop ((_gS (_cO (_g D E))).inv (MvPolynomial.C p))) =
     _6 D E i α hα (_iQ _
       (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α))
         (_i (_c D E) (Fin D.m) D.n p))) :=
 t6 D E i α hα (MvPolynomial.C p) _
   (J0 (_c D E) (Fin D.m) D.n i α hα p)
lemma I2 (i:Fin D.m) (α:d1 D) (hα:α i=0) (m:_R D E) :
   ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m) =
     _6 D E i α hα (_iQ _
       (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α))
         (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m)))) :=
 S9 D E i α hα (MvPolynomial.X m)
lemma _av (i:Fin D.m) (γ:d1 D) :
   ((_p D E i).presheaf.map
       (_hO le_top:_1 D E i (Function.update γ i 0)⟶⊤).op)
       ((d9 D E i).appTop ((_gS (_cO (_g D E))).inv
         (Fin.cases 1 (fun r=>MvPolynomial.X r) (γ i)))) =
     _6 D E i (Function.update γ i 0) (Function.update_self i 0 γ)
       (_iQ _ (_j (_c D E) (Fin D.m) D.n (Function.update γ i 0) γ)) :=
 t6 D E i (Function.update γ i 0) (Function.update_self i 0 γ) _ _
   (y2 (_c D E) (Fin D.m) D.n i γ)
lemma Q5 (i:Fin D.m) :
   c8 D E i (Sum.inr (),fun _=>0)≠0:=by
 intro h0;let α₀:d1 D:=fun _=>0;have hres:=_cG ((_p D E i).presheaf.map (_hO le_top:_1 D E i α₀⟶⊤).op) h0;rw [map_zero,I2 D E i α₀ rfl (Sum.inr (),α₀)] at hres
 have z:_iQ (_A D E α₀)
     (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
       (_sP (_a (_c D E) (Fin D.m) D.n α₀))
       (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X (Sum.inr (),α₀))))=0 :=
   (_6 D E i α₀ rfl).injective (hres.trans (map_zero _).symm)
 have v:m8 D E α₀ (_iQ (_A D E α₀)
     (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
       (_sP (_a (_c D E) (Fin D.m) D.n α₀))
       (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X (Sum.inr (),α₀)))))=0:=by
   rw [z,map_zero]
 have w:m8 D E α₀ (_iQ (_A D E α₀)
     (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
       (_sP (_a (_c D E) (Fin D.m) D.n α₀))
       (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X (Sum.inr (),α₀))))) =
     MvPolynomial.X ⟨Sum.inr (),fun _ heq=>nomatch heq⟩:=by
   dsimp only [m8,RingEquiv.trans_apply]
   change s7 α₀ _ _ _ _ (_iQ _
     (_K k (Fin D.m) D.n (_R D E) α₀ _))=_
   rw [b7,Q0]
 rw [w] at v
 have:Nontrivial (Away (_b k (Fin D.m) D.n)
     (_a k (Fin D.m) D.n α₀)):=by
   have:=P8 D α₀
   infer_instance
 exact MvPolynomial.X_ne_zero _ v
def H8 {Z' E':Scheme.{u}} (g:Z'⟶E')
   [IsClosedImmersion g]:g.ker.subscheme≅Z' where
 hom:=IsClosedImmersion.lift g g.ker.subschemeι (by rw [Scheme.IdealSheafData.ker_subschemeι])
 inv:=IsClosedImmersion.lift g.ker.subschemeι g (by rw [Scheme.IdealSheafData.ker_subschemeι])
 hom_inv_id:=by
   have:Mono g.ker.subschemeι:=inferInstance
   apply (_cM g.ker.subschemeι).mp;rw [_cA,IsClosedImmersion.lift_fac,IsClosedImmersion.lift_fac,_cI]
 inv_hom_id:=by
   have:Mono g:=inferInstance
   apply (_cM g).mp;rw [_cA,IsClosedImmersion.lift_fac,IsClosedImmersion.lift_fac,_cI]
lemma c0 {R R' S S':Type u}
   [_cR R] [_cR R'] [_cR S] [_cR S']
   [Algebra R S] [Algebra R' S'] (r:R) [_lAw r S]
   (eR:R ≃+* R') (eS:S ≃+* S')
   (hcomm:∀ x:R,eS (algebraMap R S x)=algebraMap R' S' (eR x)) :
   _lAw (eR r) S':=by
 refine ⟨?_,?_,?_⟩
 · rintro ⟨_,k,rfl⟩
   change IsUnit (algebraMap R' S' (eR r ^ k));rw [← map_pow,← hcomm];have hu:IsUnit (algebraMap R S (r ^ k)):=IsLocalization.map_units S (⟨r ^ k,k,rfl⟩:_sP r);exact hu.map eS.toRingHom
 · intro z'
   obtain ⟨⟨x,⟨_,k,rfl⟩⟩,hx⟩:=IsLocalization.surj (_sP r) (eS.symm z')
   refine ⟨⟨eR x,⟨eR r ^ k,k,rfl⟩⟩,?_⟩
   have hx':=_cG eS hx;simp only [map_mul,RingEquiv.apply_symm_apply,hcomm,map_pow] at hx';change z'*algebraMap R' S' (eR r ^ k)=algebraMap R' S' (eR x);rwa [map_pow]
 · intro x' y' hxy
   have w:algebraMap R S (eR.symm x')=algebraMap R S (eR.symm y'):=by
     apply eS.injective;rw [hcomm,hcomm,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply];exact hxy
   obtain ⟨⟨_,k,rfl⟩,hk⟩:=IsLocalization.exists_of_eq (M:=_sP r) (S:=S) w
   refine ⟨⟨eR r ^ k,⟨k,rfl⟩⟩,?_⟩
   have z:=_cG eR hk;simp only [map_mul,map_pow,RingEquiv.apply_symm_apply] at z;exact z
lemma q7 {Z' E':Scheme.{u}} (g:Z'⟶E')
   [IsClosedImmersion g] (Ua:E'.affineOpens) :
   Function.Surjective (g.app Ua.1).hom:=by
 let e:=H8 g;have hfac:e.inv≫g.ker.subschemeι=g:=IsClosedImmersion.lift_fac _ _ _;have h1:=Scheme.IdealSheafData.subschemeι_app_surjective g.ker Ua
 have y:g.ker.subschemeι.app Ua.1≫e.inv.app (g.ker.subschemeι ⁻¹ᵁ Ua.1)≫Z'.presheaf.map (_eH (by rw [hfac]:g ⁻¹ᵁ Ua.1=(e.inv≫g.ker.subschemeι) ⁻¹ᵁ Ua.1)).op=g.app Ua.1:=by
   have h0:=u9 hfac Ua.1;rw [_sC] at h0;rw [← _cA];exact h0
 have t:IsIso (e.inv.app (g.ker.subschemeι ⁻¹ᵁ Ua.1)):=inferInstance
 have v:IsIso (Z'.presheaf.map
     (_eH (by rw [hfac]:g ⁻¹ᵁ Ua.1=(e.inv≫g.ker.subschemeι) ⁻¹ᵁ Ua.1)).op) :=
   CategoryTheory.Functor.map_isIso _ _
 have z:=((_iB _).mp t).2;have w:=((_iB _).mp v).2;rw [← y];exact w.comp (z.comp h1)
lemma r9 {Z' E':Scheme.{u}} (g:Z'⟶E')
   [IsClosedImmersion g] (Ua:E'.affineOpens) {x:E'} (hxU:x∈Ua.1)
   (hx_zero:x∈E'.zeroLocus (RingHom.ker (g.app Ua.1).hom:Set Γ(E',Ua.1))) :
   x∈Set.range g:=by
 have qd:∃ p:PrimeSpectrum Γ(E',Ua.1),Ua.2.fromSpec p=x:=by
   have hr:=Ua.2.range_fromSpec;have qi:x∈(Ua.1:Set E'):=hxU;rw [← hr] at qi;exact qi
 rcases qd with ⟨p,rfl⟩
 have b:RingHom.ker (g.app Ua.1).hom ≤ p.asIdeal:=by
   intro s hs
   by_contra hnot
   have qa:p∈PrimeSpectrum.basicOpen s:=hnot;rw [← Ua.2.fromSpec_preimage_basicOpen s] at qa;have c:Ua.2.fromSpec p ∉ E'.basicOpen s:=(Scheme.mem_zeroLocus_iff E' _ _).mp hx_zero s hs;exact c qa
 have v:Function.Surjective (g.app Ua.1).hom:=q7 g Ua;have z:IsAffineOpen (g ⁻¹ᵁ Ua.1):=Ua.2.preimage g;let q:PrimeSpectrum Γ(Z',g ⁻¹ᵁ Ua.1):=⟨Ideal.map (g.app Ua.1).hom p.asIdeal,Ideal.map_isPrime_of_surjective v b⟩
 have f:PrimeSpectrum.comap (g.app Ua.1).hom q=p:=by
   apply PrimeSpectrum.ext;change Ideal.comap (g.app Ua.1).hom (Ideal.map (g.app Ua.1).hom p.asIdeal)=p.asIdeal;rw [Ideal.comap_map_of_surjective _ v,← RingHom.ker_eq_comap_bot,sup_eq_left.mpr b]
 have j:z.fromSpec≫g=Spec.map (g.app Ua.1)≫Ua.2.fromSpec:=by
   have qk:(g ∣_ Ua.1)≫Ua.1.toSpecΓ=(g ⁻¹ᵁ Ua.1).toSpecΓ≫Spec.map (g.app Ua.1):=by
     have qh:Ua.1.toSpecΓ=Ua.1.toScheme.toSpecΓ≫Spec.map Ua.1.topIso.inv:=rfl;have qb:(g ⁻¹ᵁ Ua.1).toSpecΓ=(g ⁻¹ᵁ Ua.1).toScheme.toSpecΓ≫Spec.map (g ⁻¹ᵁ Ua.1).topIso.inv:=rfl
     rw [qh,qb,← _cA,Scheme.toSpecΓ_naturality (g ∣_ Ua.1),
       _cA,_cA,← _sMc,← _sMc]
     congr 2
     have qf:Ua.1.ι.app Ua.1≫Ua.1.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self Ua.1).symm).op=Ua.1.topIso.inv:=by
       change E'.presheaf.map _≫E'.presheaf.map _=E'.presheaf.map _;exact (E'.presheaf.map_comp _ _).symm.trans (_cG E'.presheaf.map (_sEl _ _))
     have qe:(g ⁻¹ᵁ Ua.1).ι.app (g ⁻¹ᵁ Ua.1)≫(g ⁻¹ᵁ Ua.1).toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self (g ⁻¹ᵁ Ua.1)).symm).op=(g ⁻¹ᵁ Ua.1).topIso.inv:=by
       change Z'.presheaf.map _≫Z'.presheaf.map _=Z'.presheaf.map _;exact (Z'.presheaf.map_comp _ _).symm.trans (_cG Z'.presheaf.map (_sEl _ _))
     have w:(g ∣_ Ua.1) ⁻¹ᵁ (Ua.1.ι ⁻¹ᵁ Ua.1)=⊤:=by
       ext y;constructor
       · intro _;trivial
       · intro _
         change Ua.1.ι ((g ∣_ Ua.1) y)∈Ua.1
         have ql:Ua.1.ι ((g ∣_ Ua.1) y)=g ((g ⁻¹ᵁ Ua.1).ι y) :=
           _cG (fun m:_⟶E'=>m y) (_mR g Ua.1)
         rw [ql];exact y.2
     have qc:Ua.1.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self Ua.1).symm).op≫(g ∣_ Ua.1).appTop =
         (g ∣_ Ua.1).app (Ua.1.ι ⁻¹ᵁ Ua.1)≫(g ⁻¹ᵁ Ua.1).toScheme.presheaf.map (_eH w.symm).op:=by
       have:=(g ∣_ Ua.1).naturality (_eH (Scheme.Opens.ι_preimage_self Ua.1).symm).op
       exact this.trans (by congr 2)
     have h:(g ⁻¹ᵁ Ua.1).ι ⁻¹ᵁ (g ⁻¹ᵁ Ua.1)=(g ∣_ Ua.1) ⁻¹ᵁ (Ua.1.ι ⁻¹ᵁ Ua.1):=by
       rw [Scheme.Opens.ι_preimage_self,w]
     have qg:=_X (g ∣_ Ua.1) Ua.1.ι (g ⁻¹ᵁ Ua.1).ι g
       (_mR g Ua.1) Ua.1 h
     rw [← qf,_cA,qc]
     have qj:(_eH w.symm).op=(_eH h).op≫(_eH (Scheme.Opens.ι_preimage_self (g ⁻¹ᵁ Ua.1)).symm).op :=
       _sEl _ _
     rw [qj,_fC,← _cA ((g ∣_ Ua.1).app _),← _cA (Ua.1.ι.app Ua.1),qg,_cA,qe]
   have t:Ua.2.fromSpec=Ua.2.isoSpec.inv≫Ua.1.ι:=rfl;have o:z.fromSpec=z.isoSpec.inv≫(g ⁻¹ᵁ Ua.1).ι:=rfl;rw [o,t,_cA,← _mR g Ua.1,← _cA z.isoSpec.inv,← _cA (Spec.map _)]
   refine _cG (·≫Ua.1.ι) ?_
   rw [Iso.inv_comp_eq,← _cA,Iso.eq_comp_inv];exact qk
 refine ⟨z.fromSpec q,?_⟩
 change (z.fromSpec≫g) q=Ua.2.fromSpec p;rw [j];exact _cG Ua.2.fromSpec f
lemma m3 (i:Fin D.m) :
   Set.range (_n D E i) =
     ⋂ m:_R D E,(_p D E i).zeroLocus {c8 D E i m}:=by
 ext x;simp only [Set.mem_iInter];constructor
 · rintro ⟨z,rfl⟩ m
   rw [Scheme.zeroLocus_singleton];intro hmem;have hz:z∈_n D E i ⁻¹ᵁ (_p D E i).basicOpen (c8 D E i m):=hmem;rw [preimage_basicOpen_top,n2 D E i m] at hz
   have qo:((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).basicOpen
       (0:Γ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme,⊤))=⊥ :=
     Scheme.basicOpen_zero _ ⊤
   rw [qo] at hz;exact hz
 · intro hx
   have v:_S D E (b2 D E i x)∈_d (_c D E) (Fin D.m) D.n i:=x.2;dsimp only [_d] at v;rw [_mS] at v
   rcases v with ⟨α,v⟩
   rw [_mS] at v
   rcases v with ⟨hα,hxα⟩
   have hxU:x∈_1 D E i α:=hxα;have haff:=y1 D E i α hα
   have qb:RingHom.ker ((_n D E i).app (_1 D E i α)).hom =
       Ideal.span (Set.range fun m:_R D E =>
         ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m)):=by
     let t:=_o (_c D E) (Fin D.m) D.n α;let u:=_o k (Fin D.m) D.n α;let eR:=_6 D E i α hα
     let φ:Away (_b (_c D E) (Fin D.m) D.n)
           (_a (_c D E) (Fin D.m) D.n α) →+*
         Γ(_p D E i,_1 D E i α) :=
       eR.toRingHom.comp (_iQ (_A D E α))
     have hφ_surj:Function.Surjective φ:=eR.surjective.comp Ideal.Quotient.mk_surjective
     suffices hcomap:Ideal.comap φ (RingHom.ker ((_n D E i).app (_1 D E i α)).hom) =
         Ideal.comap φ (Ideal.span (Set.range fun m:_R D E =>
           ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m))) by
       rw [← Ideal.map_comap_of_surjective φ hφ_surj (RingHom.ker _),← Ideal.map_comap_of_surjective φ hφ_surj (Ideal.span _),hcomap]
     have w:_n D E i ⁻¹ᵁ _1 D E i α=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι ⁻¹ᵁ (pZ D ⁻¹ᵁ u.1):=by
       ext z;change _S D E (b2 D E i (_n D E i z))∈t.1↔pZ D z.1∈u.1
       have qp:_S D E (b2 D E i (_n D E i z))=σ₀ D E (pZ D z.1):=by
         have hc:_n D E i≫b2 D E i≫_S D E=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι≫pZ D≫σ₀ D E:=by
           rw [← _cA,i6,_cA,c2]
         exact _cG (fun m:_⟶x4 D E=>m z) hc
       rw [qp]
       exact SetLike.ext_iff.mp (_2 (Fin D.m) D.n (_v D E) α)
         (pZ D z.1)
     have qd:pZ D ⁻¹ᵁ u.1 ≤ pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i:=by
       intro z hz;change pZ D z∈_d k (Fin D.m) D.n i;dsimp only [_d];rw [_mS];refine ⟨α,?_⟩;rw [_mS];exact ⟨hα,hz⟩
     have hιZ_iso:IsIso ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1)):=by
       have qa:(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι ''ᵁ
           ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι ⁻¹ᵁ (pZ D ⁻¹ᵁ u.1))=pZ D ⁻¹ᵁ u.1:=by
         ext z;constructor
         · rintro ⟨y,hy,rfl⟩;exact hy
         · intro hz;exact ⟨⟨z,qd hz⟩,hz,rfl⟩
       have h1:(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1)=(Z D).presheaf.map (_eH qa).op:=by
         have h2:(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1)=(Z D).presheaf.map (_hO qa.le).op:=by
           simp only [Scheme.Opens.ι_app];congr 1
         rw [h2,_sEl (_hO qa.le) (_eH qa)]
       rw [h1];exact CategoryTheory.Functor.map_isIso (Z D).presheaf (_eH qa).op
     have qk:Ideal.comap φ (RingHom.ker ((_n D E i).app (_1 D E i α)).hom)=Ideal.comap (_C (Fin D.m) D.n (_v D E) α) (a9 D α):=by
       ext a;simp only [Ideal.mem_comap,RingHom.mem_ker]
       have hpre_σ:σ₀ D E ⁻¹ᵁ t.1=u.1 :=
         _2 (Fin D.m) D.n (_v D E) α
       have hc:_n D E i≫b2 D E i≫_S D E=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι≫pZ D≫σ₀ D E:=by
         rw [← _cA,i6,_cA,c2]
       have j:(_m (_c D E) (Fin D.m) D.n α).hom≫(_S D E).app t.1≫(b2 D E i).app (_U D E α)≫(_n D E i).app (_1 D E i α) ≫
           ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
             (_eH w.symm).op =
           _oH (_C (Fin D.m) D.n (_v D E) α) ≫
           (_m k (Fin D.m) D.n α).hom≫(pZ D).app u.1 ≫
           (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1):=by
         have hσ:=n9 (Fin D.m) D.n (_v D E) α
         have qc:(W D).presheaf.map (_eH hpre_σ.symm).op≫(pZ D).app u.1 =
             (pZ D).app (σ₀ D E ⁻¹ᵁ t.1)≫(Z D).presheaf.map
               (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)=pZ D ⁻¹ᵁ u.1 from by rw [hpre_σ]).symm).op:=by
           have:=(pZ D).naturality (_eH hpre_σ.symm).op
           exact this.trans (by congr 2)
         have hnat_ιZ:(Z D).presheaf.map
             (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)=pZ D ⁻¹ᵁ u.1 from by rw [hpre_σ]).symm).op ≫
             (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1) =
             (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)) ≫
             ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
               (_eH (show _=_ from by rw [hpre_σ]).symm).op:=by
           have:=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.naturality
             (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)=pZ D ⁻¹ᵁ u.1 from by rw [hpre_σ]).symm).op
           exact this.trans (by congr 2)
         have o:(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι ⁻¹ᵁ (pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)) =
             _n D E i ⁻¹ᵁ (b2 D E i ⁻¹ᵁ (_S D E ⁻¹ᵁ t.1)):=by
           rw [hpre_σ,← w]
         have p:(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι ⁻¹ᵁ (pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1))=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι ⁻¹ᵁ (pZ D ⁻¹ᵁ u.1):=by
           rw [hpre_σ]
         have qe:=K1 (_n D E i) (b2 D E i) (_S D E)
           (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι (pZ D) (σ₀ D E) hc t.1 o
         have b:((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
               (_eH w.symm).op =
             ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map (_eH o).op ≫
             ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map (_eH p.symm).op :=
           (_cG _ (_sEl _ _)).trans (_fC _ _ _)
         have qm:(_S D E).app t.1≫(b2 D E i).app (_U D E α)≫(_n D E i).app (_1 D E i α)≫((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map (_eH w.symm).op =
             (σ₀ D E).app t.1≫(pZ D).app (σ₀ D E ⁻¹ᵁ t.1)≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)) ≫
               ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
                 (_eH p.symm).op:=by
           rw [b,← _cA ((_n D E i).app _),← _cA ((b2 D E i).app _),← _cA ((_S D E).app t.1),qe,_cA,_cA]
         have hnat_ιZ':(Z D).presheaf.map
             (_eH (show pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)=pZ D ⁻¹ᵁ u.1 from by rw [hpre_σ]).symm).op ≫
             (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1) =
             (pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ (σ₀ D E ⁻¹ᵁ t.1)) ≫
             ((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
               (_eH p.symm).op:=hnat_ιZ
         rw [qm,← hnat_ιZ',← _cA ((pZ D).app _),← qc,
           _cA ((W D).presheaf.map _),← _cA ((σ₀ D E).app _),
           ← _cA ((_m _ _ _ α).hom)]
         dsimp only [σ₀,t,u];rw [hσ,_cA]
       have qf:=_cG (fun m=>m a) j
       have qg:IsIso (((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
           (_eH w.symm).op):=CategoryTheory.Functor.map_isIso _ _
       have qh:=((_iB _).mp qg).1;have qi:=((_iB _).mp hιZ_iso).1
       change ((_n D E i).app (_1 D E i α)) (φ a)=0 ↔
         _C (Fin D.m) D.n (_v D E) α a∈a9 D α
       have c:_C (Fin D.m) D.n (_v D E) α a∈a9 D α ↔
           ((pZ D).app u.1) ((_m k (Fin D.m) D.n α).hom
             (_C (Fin D.m) D.n (_v D E) α a))=0:=by
         dsimp only [a9];rw [Ideal.mem_comap,Scheme.Hom.ker_apply (pZ D) u,RingHom.mem_ker]
       rw [c];constructor
       · intro h0
         have h1:(((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
             (_eH w.symm).op) (((_n D E i).app (_1 D E i α)) (φ a))=0:=by
           rw [h0,map_zero]
         have h2:((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1))
             (((pZ D).app u.1) ((_m k (Fin D.m) D.n α).hom
               (_C (Fin D.m) D.n (_v D E) α a)))=0 :=
           qf.symm.trans h1
         exact qi (h2.trans (map_zero _).symm)
       · intro h0
         have h1:((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι.app (pZ D ⁻¹ᵁ u.1))
             (((pZ D).app u.1) ((_m k (Fin D.m) D.n α).hom
               (_C (Fin D.m) D.n (_v D E) α a)))=0:=by
           rw [h0,map_zero]
         have h2:(((pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme).presheaf.map
             (_eH w.symm).op) (((_n D E i).app (_1 D E i α)) (φ a))=0 :=
           qf.trans h1
         exact qh (h2.trans (map_zero _).symm)
     have ql:Ideal.comap φ (Ideal.span (Set.range fun m:_R D E =>
           ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m))) =
         _A D E α⊔Ideal.span (Set.range fun m:_R D E =>
           fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n α))
             (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m))):=by
       have hker_φ:RingHom.ker φ=_A D E α:=by
         ext a;simp only [RingHom.mem_ker,φ,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom];rw [map_eq_zero_iff _ eR.injective,eq_zero_iff_mem]
       have f:Ideal.span (Set.range fun m:_R D E =>
             ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m)) =
           Ideal.map φ (Ideal.span (Set.range fun m:_R D E =>
             fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
               (_sP (_a (_c D E) (Fin D.m) D.n α))
               (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m)))):=by
         rw [Ideal.map_span];congr 1;ext s;simp only [Set.mem_range,Set.mem_image,exists_exists_eq_and]
         constructor <;> (rintro ⟨m,rfl⟩;refine ⟨m,?_⟩)
         · exact (I2 D E i α hα m).symm
         · exact I2 D E i α hα m
       rw [f,Ideal.comap_map_of_surjective φ hφ_surj,← RingHom.ker_eq_comap_bot,hker_φ];exact Y9 _ _
     exact qk.trans ((t7 D E α).trans ql.symm)
   have hx_zero:x∈(_p D E i).zeroLocus
       (RingHom.ker ((_n D E i).app (_1 D E i α)).hom :
         Set Γ(_p D E i,_1 D E i α)):=by
     rw [qb]
     let qj:Set Γ(_p D E i,_1 D E i α) :=
       Set.range fun m:_R D E =>
         ((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m)
     have qn:(_p D E i).zeroLocus (Ideal.span qj:Set Γ(_p D E i,_1 D E i α))=(_p D E i).zeroLocus qj:=Scheme.zeroLocus_span (_p D E i) qj;rw [qn];rw [Scheme.mem_zeroLocus_iff];rintro s ⟨m,rfl⟩
     have qq:x ∉ (_p D E i).basicOpen (c8 D E i m):=by
       have:=hx m;rwa [Scheme.zeroLocus_singleton] at this
     change x ∉ (_p D E i).basicOpen
       (((_p D E i).presheaf.map (_hO le_top:_1 D E i α⟶⊤).op) (c8 D E i m))
     rw [Scheme.basicOpen_res];exact fun h=>qq h.2
   exact r9 (_n D E i)
     ⟨_1 D E i α,haff⟩ hxU hx_zero
lemma d3 (i:Fin D.m) (m:_R D E) :
   d9 D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E) ≤
     _1 D E i (Function.update m.2 i 0):=by
 intro x hx
 have y:x∈(_p D E i).basicOpen (c8 D E i m):=by
   have hpre:d9 D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E)=(_p D E i).basicOpen (c8 D E i m):=by
     rw [← basicOpen_eq_of_affine (R:=_cO (_g D E)) (MvPolynomial.C (MvPolynomial.X m)),preimage_basicOpen_top];rfl
   exact (SetLike.ext_iff.mp hpre x).mp hx
 have w:_S D E (b2 D E i x)∈_d (_c D E) (Fin D.m) D.n i:=x.2;dsimp only [_d] at w;rw [_mS] at w
 rcases w with ⟨γ,w⟩
 rw [_mS] at w
 rcases w with ⟨hγ,hxγ⟩
 have hxUγ:x∈_1 D E i γ:=hxγ
 have z:x∈(_p D E i).basicOpen
     (((_p D E i).presheaf.map (_hO le_top:_1 D E i γ⟶⊤).op) (c8 D E i m)):=by
   rw [Scheme.basicOpen_res];exact ⟨hxUγ,y⟩
 rw [I2 D E i γ hγ m] at z;let α₀:=Function.update m.2 i 0;let γ':=Function.update γ i (m.2 i)
 have hfactor:_iQ (_A D E γ)
       (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n γ))
         (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m))) =
     _iQ (_A D E γ) (_j (_c D E) (Fin D.m) D.n γ α₀) *
     _iQ (_A D E γ)
       (_j (_c D E) (Fin D.m) D.n γ γ' *
         fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n γ))
           (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 γ))):=by
   have t:=I7 D E γ m.1 m.2 γ
   have o:_j (_c D E) (Fin D.m) D.n γ γ *
       fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n γ))
         (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 m.2)) =
       fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n γ))
         (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 m.2)):=by
     rw [o3];exact V3 (_c D E) (Fin D.m) D.n γ _
   rw [o] at t;have p:=O8 (_c D E) (Fin D.m) D.n i m.2 γ hγ
   have j:_j (_c D E) (Fin D.m) D.n γ m.2 *
         fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n γ))
           (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 γ)) =
       _j (_c D E) (Fin D.m) D.n γ α₀ *
         (_j (_c D E) (Fin D.m) D.n γ γ' *
           fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n γ))
             (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 γ))):=by
     rw [p];exact R4 (_c D E) (Fin D.m) D.n γ _ _ _
   change _iQ (_A D E γ)
       (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n γ))
         (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 m.2)))=_
   rw [t,j,map_mul]
 rw [hfactor,map_mul,Scheme.basicOpen_mul] at z
 have v:x∈(_p D E i).basicOpen
     (_6 D E i γ hγ (_iQ _ (_j (_c D E) (Fin D.m) D.n γ α₀))) :=
   z.1
 rw [I8] at v
 have u:(_p D E i).basicOpen
     (((b2 D E i).app (_U D E γ))
       ((_S D E).app (_o (_c D E) (Fin D.m) D.n γ).1
         ((_m (_c D E) (Fin D.m) D.n γ).hom
           (_j (_c D E) (Fin D.m) D.n γ α₀)))) =
     _1 D E i γ⊓_1 D E i α₀:=by
   rw [← Scheme.preimage_basicOpen (b2 D E i),← Scheme.preimage_basicOpen (_S D E),p7 (_c D E) (Fin D.m) D.n γ α₀];rfl
 rw [u] at v;exact v.2
lemma y6 (i:Fin D.m) (m:_R D E) :
   IsAffineOpen (d9 D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E)):=by
 let α₀:=Function.update m.2 i 0;have hα₀:α₀ i=0:=Function.update_self i 0 m.2;have hle:=d3 D E i m
 have hpre:d9 D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E) =
     (_p D E i).basicOpen
       (((_p D E i).presheaf.map (_hO le_top:_1 D E i α₀⟶⊤).op) (c8 D E i m)):=by
   rw [Scheme.basicOpen_res]
   have htop:d9 D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E)=(_p D E i).basicOpen (c8 D E i m):=by
     rw [← basicOpen_eq_of_affine (R:=_cO (_g D E)) (MvPolynomial.C (MvPolynomial.X m)),preimage_basicOpen_top];rfl
   rw [← htop];exact (inf_eq_right.mpr hle).symm
 rw [hpre];exact (y1 D E i α₀ hα₀).basicOpen _
lemma H5 {σ:Type} {A B C:Type u}
   [_cR A] [_cR B] [_cR C]
   (e:_mP σ A →+* B) (f:B →+* C) (S:Subring C)
   (hC:∀ a:A,f (e (MvPolynomial.C a))∈S)
   (hX:∀ p:σ,f (e (MvPolynomial.X p))∈S)
   (P:_mP σ A):f (e P)∈S:=by
 induction P using MvPolynomial.induction_on with
 | C a=>exact hC a
 | add P₁ P₂ h₁ h₂=>rw [map_add,map_add];exact S.add_mem h₁ h₂
 | mul_X P p hP=>rw [map_mul,map_mul];exact S.mul_mem hP (hX p)
lemma S5 (i:Fin D.m) (m:_R D E) (β:d1 D) :
   let α₀:=Function.update m.2 i 0;let hα₀:α₀ i=0:=Function.update_self i 0 m.2;let U₀:=_1 D E i α₀
   let ψ:_g D E →+* Γ(_p D E i,U₀) :=
     ((_gS (_cO (_g D E))).inv≫(d9 D E i).appTop≫(_p D E i).presheaf.map (_hO le_top:U₀⟶⊤).op).hom
   ∃ (N:ℕ) (b:_g D E),
     (ψ (MvPolynomial.C (MvPolynomial.X m))) ^ N *
       (_6 D E i α₀ hα₀).toRingHom
         (_iQ (_A D E α₀)
           (_j (_c D E) (Fin D.m) D.n α₀ β))=ψ b:=by
 intro α₀ hα₀ U₀ ψ;let h₀:_g D E:=MvPolynomial.C (MvPolynomial.X m);let y:Γ(_p D E i,U₀):=((_p D E i).presheaf.map (_hO le_top:U₀⟶⊤).op) (c8 D E i m);have hψ_h₀:ψ h₀=y:=rfl;let w:_g D E:=Fin.cases 1 (fun r=>MvPolynomial.X r) (m.2 i)
 refine ⟨1,w*MvPolynomial.C (b3 D E m.1 β),?_⟩
 have v:ψ h₀ ^ 1*(_6 D E i α₀ hα₀).toRingHom
       (_iQ (_A D E α₀)
         (_j (_c D E) (Fin D.m) D.n α₀ β)) =
     (_6 D E i α₀ hα₀).toRingHom
       (_iQ (_A D E α₀)
         (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α₀))
           (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m))) *
         _iQ (_A D E α₀)
           (_j (_c D E) (Fin D.m) D.n α₀ β)):=by
   rw [pow_one,hψ_h₀]
   have h1:y=(_6 D E i α₀ hα₀).toRingHom
       (_iQ (_A D E α₀)
         (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α₀))
           (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m)))) :=
     I2 D E i α₀ hα₀ m
   exact (_cG (·*_) h1).trans
     (map_mul (_6 D E i α₀ hα₀).toRingHom _ _).symm
 have u:ψ (w*MvPolynomial.C (b3 D E m.1 β)) =
     (_6 D E i α₀ hα₀).toRingHom
       (_iQ (_A D E α₀)
         (_j (_c D E) (Fin D.m) D.n α₀ m.2) *
         _iQ (_A D E α₀)
           (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n α₀))
             (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 β)))):=by
   have ht:ψ w=(_6 D E i α₀ hα₀).toRingHom
       (_iQ (_A D E α₀)
         (_j (_c D E) (Fin D.m) D.n α₀ m.2)) :=
     _av D E i m.2
   have hbβ:ψ (MvPolynomial.C (b3 D E m.1 β)) =
       (_6 D E i α₀ hα₀).toRingHom
         (_iQ (_A D E α₀)
           (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
             (_sP (_a (_c D E) (Fin D.m) D.n α₀))
             (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 β)))) :=
     S9 D E i α₀ hα₀ (b3 D E m.1 β)
   exact (map_mul ψ w _).trans ((congrArg₂ (·*·) ht hbβ).trans
     (map_mul (_6 D E i α₀ hα₀).toRingHom _ _).symm)
 have z:_iQ (_A D E α₀)
       (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α₀))
         (_i (_c D E) (Fin D.m) D.n (MvPolynomial.X m))) *
       _iQ (_A D E α₀)
         (_j (_c D E) (Fin D.m) D.n α₀ β) =
     _iQ (_A D E α₀)
       (_j (_c D E) (Fin D.m) D.n α₀ m.2) *
       _iQ (_A D E α₀)
         (fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
           (_sP (_a (_c D E) (Fin D.m) D.n α₀))
           (_i (_c D E) (Fin D.m) D.n (b3 D E m.1 β))):=by
   have hq:=I7 D E α₀ m.1 β m.2;exact (mul_comm _ _).trans hq.symm
 exact v.trans ((_cG (_6 D E i α₀ hα₀).toRingHom z).trans u.symm)
lemma P5 (i:Fin D.m) (m:_R D E) :
   let h₀:_g D E:=MvPolynomial.C (MvPolynomial.X m);let U₀:=_1 D E i (Function.update m.2 i 0)
   let ψ:_g D E →+* Γ(_p D E i,U₀) :=
     ((_gS (_cO (_g D E))).inv≫(d9 D E i).appTop≫(_p D E i).presheaf.map (_hO le_top:U₀⟶⊤).op).hom
   ∀ q:Γ(_p D E i,U₀),∃ (N:ℕ) (b:_g D E),(ψ h₀) ^ N*q=ψ b:=by
 intro h₀ U₀ ψ;let α₀:=Function.update m.2 i 0;have hα₀:α₀ i=0:=Function.update_self i 0 m.2
 let S:Subring Γ(_p D E i,U₀) :=
   { carrier:={q | ∃ (N:ℕ) (b:_g D E),(ψ h₀) ^ N*q=ψ b}
     mul_mem':=by
       rintro q₁ q₂ ⟨N₁,b₁,h₁⟩ ⟨N₂,b₂,h₂⟩
       refine ⟨N₁+N₂,b₁*b₂,?_⟩
       rw [pow_add,map_mul,← h₁,← h₂];ring
     one_mem':=⟨0,1,by simp⟩
     add_mem':=by
       rintro q₁ q₂ ⟨N₁,b₁,h₁⟩ ⟨N₂,b₂,h₂⟩
       refine ⟨N₁+N₂,h₀ ^ N₂*b₁+h₀ ^ N₁*b₂,?_⟩
       rw [map_add,map_mul,map_mul,map_pow,map_pow,pow_add,mul_add,← h₁,← h₂];ring
     zero_mem':=⟨0,0,by simp⟩
     neg_mem':=by
       rintro q ⟨N,b,hb⟩
       exact ⟨N,-b,by rw [mul_neg,map_neg,hb]⟩ }
 let eC:=(_6 D E i α₀ hα₀).toRingHom
 let eA:_mP {p:Fin D.m × Fin (D.n+1) // p.2≠α₀ p.1} (_c D E) →+*
     Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α₀) :=
   (_t (_c D E) (Fin D.m) D.n α₀).toAlgHom.toRingHom
 let fQ:Away (_b (_c D E) (Fin D.m) D.n)
       (_a (_c D E) (Fin D.m) D.n α₀) →+* Γ(_p D E i,U₀) :=
   eC.comp (_iQ (_A D E α₀))
 have w:∀ p:_c D E,fQ (eA (MvPolynomial.C p))∈S:=by
   intro p
   have hc:eA (MvPolynomial.C p) =
       fromZeroRingHom (_b (_c D E) (Fin D.m) D.n)
         (_sP (_a (_c D E) (Fin D.m) D.n α₀))
         (_i (_c D E) (Fin D.m) D.n p) :=
     (_t (_c D E) (Fin D.m) D.n α₀).commutes p
   refine ⟨0,MvPolynomial.C p,?_⟩
   rw [pow_zero,one_mul];exact (_cG fQ hc).trans (S9 D E i α₀ hα₀ p).symm
 have z:∀ p : {p:Fin D.m × Fin (D.n+1) // p.2≠α₀ p.1},fQ (eA (MvPolynomial.X p))∈S:=by
   intro p
   have hX:eA (MvPolynomial.X p) =
       _j (_c D E) (Fin D.m) D.n α₀ (Function.update α₀ p.1.1 p.1.2) :=
     j3 (_c D E) (Fin D.m) D.n α₀ p
   obtain ⟨N,b,u⟩:=S5 D E i m (Function.update α₀ p.1.1 p.1.2)
   refine ⟨N,b,?_⟩
   exact (_cG (fun x=>ψ h₀ ^ N*fQ x) hX).trans u
 intro q
 obtain ⟨a,ha⟩:=(_6 D E i α₀ hα₀).surjective q
 obtain ⟨x,hx⟩:=Ideal.Quotient.mk_surjective a
 let P:=(_t (_c D E) (Fin D.m) D.n α₀).symm x;have y:x=eA P:=(AlgEquiv.apply_symm_apply _ x).symm
 have v:q=fQ (eA P):=by
   rw [← ha,← hx,← y];rfl
 rw [v];exact H5 eA fQ S w z P
lemma C5 (i:Fin D.m) (m:_R D E) :
   Function.Surjective ((d9 D E i).app
     (PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E))).hom:=by
 let h₀:_g D E:=MvPolynomial.C (MvPolynomial.X m);let α₀:=Function.update m.2 i 0;have hα₀:α₀ i=0:=Function.update_self i 0 m.2;let U₀:=_1 D E i α₀;let hU₀_aff:IsAffineOpen U₀:=y1 D E i α₀ hα₀;let w:(Spec (_cO (_g D E))).Opens:=PrimeSpectrum.basicOpen h₀;let u:Γ(_p D E i,U₀):=((_p D E i).presheaf.map (_hO le_top:U₀⟶⊤).op) (c8 D E i m)
 have v:d9 D E i ⁻¹ᵁ w=(_p D E i).basicOpen u:=by
   rw [Scheme.basicOpen_res]
   have htop:d9 D E i ⁻¹ᵁ w=(_p D E i).basicOpen (c8 D E i m):=by
     dsimp only [w];rw [← basicOpen_eq_of_affine (R:=_cO (_g D E)) h₀,preimage_basicOpen_top];rfl
   rw [← htop];exact (inf_eq_right.mpr (d3 D E i m)).symm
 let ψ:_g D E →+* Γ(_p D E i,U₀) :=
   ((_gS (_cO (_g D E))).inv≫(d9 D E i).appTop≫(_p D E i).presheaf.map (_hO le_top:U₀⟶⊤).op).hom
 have hψ_h₀:ψ h₀=u:=rfl
 let o:_g D E →+* Γ(Spec (_cO (_g D E)),w) :=
   ((_gS (_cO (_g D E))).inv≫(Spec (_cO (_g D E))).presheaf.map (_hO le_top:w⟶⊤).op).hom
 let j:Γ(_p D E i,U₀) →+* Γ(_p D E i,d9 D E i ⁻¹ᵁ w) :=
   ((_p D E i).presheaf.map
     (_hO (d3 D E i m):d9 D E i ⁻¹ᵁ w⟶U₀).op).hom
 let:Algebra (_g D E) Γ(Spec (_cO (_g D E)),w):=o.toAlgebra
 let:Algebra Γ(_p D E i,U₀) Γ(_p D E i,d9 D E i ⁻¹ᵁ w):=j.toAlgebra
 have c:_lAw h₀ Γ(Spec (_cO (_g D E)),w):=by
   let h₀Γ:Γ(Spec (_cO (_g D E)),⊤):=(_gS (_cO (_g D E))).inv h₀
   have:_lAw h₀Γ Γ(Spec (_cO (_g D E)),(Spec (_cO (_g D E))).basicOpen h₀Γ):=(isAffineOpen_top (Spec (_cO (_g D E)))).isLocalization_basicOpen h₀Γ
   have z:(Spec (_cO (_g D E))).basicOpen h₀Γ=w:=basicOpen_eq_of_affine (R:=_cO (_g D E)) h₀
   let eR:Γ(Spec (_cO (_g D E)),⊤) ≃+* _g D E :=
     RingEquiv.ofBijective (_gS (_cO (_g D E))).hom.hom
       ((_iB _).mp inferInstance)
   let eS:Γ(Spec (_cO (_g D E)),(Spec (_cO (_g D E))).basicOpen h₀Γ) ≃+* Γ(Spec (_cO (_g D E)),w) :=
     RingEquiv.ofBijective
       ((Spec (_cO (_g D E))).presheaf.map (_eH z.symm).op).hom
       ((_iB _).mp (CategoryTheory.Functor.map_isIso _ _))
   have heR_h₀:eR h₀Γ=h₀ :=
     _cG (fun f=>f h₀) (_gS (_cO (_g D E))).inv_hom_id
   rw [← heR_h₀]
   refine c0 h₀Γ eR eS fun x=>?_
   change ((Spec _).presheaf.map (_eH z.symm).op)
       (((Spec _).presheaf.map (_hO le_top).op) x) =
     ((Spec _).presheaf.map (_hO le_top).op)
       ((_gS _).inv ((_gS _).hom x))
   have y:(_gS (_cO (_g D E))).inv
       ((_gS (_cO (_g D E))).hom x)=x :=
     _cG (fun f=>f x) (_gS (_cO (_g D E))).hom_inv_id
   rw [y]
   have t:(Spec (_cO (_g D E))).presheaf.map
       (_hO le_top:(Spec (_cO (_g D E))).basicOpen h₀Γ⟶⊤).op ≫
       (Spec (_cO (_g D E))).presheaf.map (_eH z.symm).op =
       (Spec (_cO (_g D E))).presheaf.map (_hO le_top:w⟶⊤).op:=by
     rw [← _fC];congr 1
   exact _cG (fun f=>f x) t
 have qa:_lAw (ψ h₀) Γ(_p D E i,d9 D E i ⁻¹ᵁ w):=by
   have:_lAw u Γ(_p D E i,(_p D E i).basicOpen u):=hU₀_aff.isLocalization_basicOpen u
   let eS:Γ(_p D E i,(_p D E i).basicOpen u) ≃+* Γ(_p D E i,d9 D E i ⁻¹ᵁ w) :=
     RingEquiv.ofBijective
       ((_p D E i).presheaf.map (_eH v).op).hom
       ((_iB _).mp (CategoryTheory.Functor.map_isIso _ _))
   rw [hψ_h₀]
   refine c0 u (RingEquiv.refl _) eS fun x=>?_
   have t:(_p D E i).presheaf.map (_hO (Scheme.basicOpen_le _ u) :
         (_p D E i).basicOpen u⟶U₀).op ≫
       (_p D E i).presheaf.map (_eH v).op =
       (_p D E i).presheaf.map
         (_hO (d3 D E i m):d9 D E i ⁻¹ᵁ w⟶U₀).op:=by
     rw [← _fC];congr 1
   exact _cG (fun f=>f x) t
 have hcomm:∀ b:_g D E,
     ((d9 D E i).app w).hom (algebraMap (_g D E) _ b)=algebraMap Γ(_p D E i,U₀) _ (ψ b):=by
   intro b;have h:=(d9 D E i).naturality (_hO le_top:w⟶⊤).op
   have p:(_gS (_cO (_g D E))).inv≫(Spec (_cO (_g D E))).presheaf.map (_hO le_top:w⟶⊤).op≫(d9 D E i).app w=(_gS (_cO (_g D E))).inv≫(d9 D E i).appTop≫(_p D E i).presheaf.map (_hO le_top:U₀⟶⊤).op ≫
       (_p D E i).presheaf.map
         (_hO (d3 D E i m):d9 D E i ⁻¹ᵁ w⟶U₀).op:=by
     rw [h,← _fC];change (_gS (_cO (_g D E))).inv≫(d9 D E i).app ⊤≫_=(_gS (_cO (_g D E))).inv≫(d9 D E i).app ⊤≫_;congr 3
   exact _cG (fun f=>f b) p
 exact D7 ψ h₀ ((d9 D E i).app w).hom hcomm
   (P5 D E i m)
lemma R2 (i:Fin D.m) (m:_R D E) :
   ∀ r:Γ(_p D E i,⊤),∃ (b:_g D E) (N:ℕ),
     (c8 D E i m) ^ N*r=(d9 D E i).appTop ((_gS (_cO (_g D E))).inv b):=by
 let h₀:_g D E:=MvPolynomial.C (MvPolynomial.X m);let t:(Spec (_cO (_g D E))).Opens:=PrimeSpectrum.basicOpen h₀
 have hpre:d9 D E i ⁻¹ᵁ t=(_p D E i).basicOpen (c8 D E i m):=by
   dsimp only [t];rw [← basicOpen_eq_of_affine (R:=_cO (_g D E)) h₀,preimage_basicOpen_top];rfl
 have:_qC (d9 D E i):=inferInstance
 have:QuasiSeparated (d9 D E i):=inferInstance
 have:CompactSpace (_p D E i):=QuasiCompact.compactSpace_of_compactSpace (d9 D E i)
 have:QuasiSeparatedSpace (_p D E i):=quasiSeparatedSpace_of_quasiSeparated (d9 D E i)
 have qc:IsCompact (⊤ : (_p D E i).Opens).carrier:=isCompact_univ;have hqs:IsQuasiSeparated (⊤ : (_p D E i).Opens).carrier:=isQuasiSeparated_univ;have qf:_lAw (c8 D E i m) Γ(_p D E i,(_p D E i).basicOpen (c8 D E i m)):=isLocalization_basicOpen_of_qcqs qc hqs (c8 D E i m);intro r;let qa:Γ(_p D E i,d9 D E i ⁻¹ᵁ t):=((_p D E i).presheaf.map (_hO le_top:d9 D E i ⁻¹ᵁ t⟶⊤).op) r
 obtain ⟨y,hy⟩:=C5 D E i m qa
 have qg:=(isAffineOpen_top (Spec (_cO (_g D E)))).isLocalization_basicOpen
   ((_gS (_cO (_g D E))).inv h₀)
 have w:(Spec (_cO (_g D E))).basicOpen
     ((_gS (_cO (_g D E))).inv h₀)=t :=
   basicOpen_eq_of_affine (R:=_cO (_g D E)) h₀
 let y':Γ(Spec (_cO (_g D E)),
     (Spec (_cO (_g D E))).basicOpen
       ((_gS (_cO (_g D E))).inv h₀)) :=
   ((Spec (_cO (_g D E))).presheaf.map (_eH w).op) y
 obtain ⟨⟨a,⟨_,K,rfl⟩⟩,hya⟩:=IsLocalization.surj
   (_sP ((_gS (_cO (_g D E))).inv h₀)) y'
 let b:_g D E:=(_gS (_cO (_g D E))).hom a
 have qb:a=(_gS (_cO (_g D E))).inv b:=by
   dsimp only [b];exact (_cG (fun f=>f a) (_gS (_cO (_g D E))).hom_inv_id).symm
 have o:((_p D E i).presheaf.map
     (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op)
     ((c8 D E i m) ^ K*r) =
   ((_p D E i).presheaf.map
     (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op)
     ((d9 D E i).appTop ((_gS (_cO (_g D E))).inv b)):=by
   let φPush:Γ(Spec (_cO (_g D E)),
         (Spec (_cO (_g D E))).basicOpen
           ((_gS (_cO (_g D E))).inv h₀)) ⟶
       Γ(_p D E i,(_p D E i).basicOpen (c8 D E i m)) :=
     (Spec (_cO (_g D E))).presheaf.map (_eH w.symm).op≫(d9 D E i).app t≫(_p D E i).presheaf.map (_eH hpre.symm).op
   have z:(Spec (_cO (_g D E))).presheaf.map
         (_hO le_top:(Spec (_cO (_g D E))).basicOpen
           ((_gS (_cO (_g D E))).inv h₀)⟶⊤).op≫φPush =
       (d9 D E i).appTop≫(_p D E i).presheaf.map
         (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op:=by
     dsimp only [φPush];rw [← _cA,← _cA,← _fC]
     have qd:(_hO le_top:(Spec (_cO (_g D E))).basicOpen
           ((_gS (_cO (_g D E))).inv h₀)⟶⊤).op ≫
         (_eH w.symm).op=(_hO le_top:t⟶⊤).op:=_sEl _ _
     rw [qd];have qe:=(d9 D E i).naturality (_hO le_top:t⟶⊤).op;rw [qe,_cA,← _fC];change (d9 D E i).app ⊤≫_=(d9 D E i).app ⊤≫_;congr 2
   have j:φPush y'=((_p D E i).presheaf.map
       (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op) r:=by
     dsimp only [φPush,y']
     have qh:(Spec (_cO (_g D E))).presheaf.map (_eH w).op≫(Spec (_cO (_g D E))).presheaf.map (_eH w.symm).op=𝟙 _:=by
       rw [← _fC]
       have:(_eH w).op≫(_eH w.symm).op=𝟙 _:=_sEl _ _
       rw [this,CategoryTheory.Functor.map_id]
     have h:((Spec _).presheaf.map (_eH w.symm).op)
         (((Spec _).presheaf.map (_eH w).op) y)=y :=
       _cG (fun f=>f y) qh
     change ((_p D E i).presheaf.map (_eH hpre.symm).op)
       (((d9 D E i).app t) (((Spec _).presheaf.map (_eH w.symm).op)
         (((Spec _).presheaf.map (_eH w).op) y)))=_
     rw [h,hy];dsimp only [qa]
     have v:(_p D E i).presheaf.map (_hO le_top:d9 D E i ⁻¹ᵁ t⟶⊤).op≫(_p D E i).presheaf.map (_eH hpre.symm).op =
         (_p D E i).presheaf.map
           (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op:=by
       rw [← _fC];congr 1
     exact _cG (fun f=>f r) v
   dsimp only at hya;have u:=_cG φPush hya;rw [map_mul] at u
   have c:φPush (algebraMap Γ(Spec (_cO (_g D E)),⊤) _ a) =
       ((_p D E i).presheaf.map
         (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op)
         ((d9 D E i).appTop ((_gS (_cO (_g D E))).inv b)):=by
     rw [← qb];exact _cG (fun f=>f a) z
   have p:φPush (algebraMap Γ(Spec (_cO (_g D E)),⊤) _
         (((_gS (_cO (_g D E))).inv h₀) ^ K)) =
       ((_p D E i).presheaf.map
         (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op)
         ((c8 D E i m) ^ K):=by
     have h1:=_cG (fun f=>f (((_gS (_cO (_g D E))).inv h₀) ^ K)) z
     change φPush (algebraMap Γ(Spec (_cO (_g D E)),⊤) _
         (((_gS (_cO (_g D E))).inv h₀) ^ K)) =
       ((_p D E i).presheaf.map
         (_hO le_top:(_p D E i).basicOpen (c8 D E i m)⟶⊤).op)
         ((d9 D E i).appTop (((_gS (_cO (_g D E))).inv h₀) ^ K)) at h1
     rw [h1,map_pow];rfl
   rw [j,p,c] at u;rw [map_mul,mul_comm];exact u
 obtain ⟨⟨_,L,rfl⟩,hL⟩:=IsLocalization.exists_of_eq (M:=_sP (c8 D E i m))
   (S:=Γ(_p D E i,(_p D E i).basicOpen (c8 D E i m))) o
 refine ⟨h₀ ^ L*b,L+K,?_⟩
 rw [map_mul,map_pow,map_mul,map_pow,pow_add,mul_assoc];exact hL
end ZeroSectionAndBMap
end N5
namespace N6
open N0 N1 N2 N3 N4 N5
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section FiberAlgebra
variable {R A T:Type u} [_cR R] [_cR A] [_cR T]
def j5 (res:R →+* T) (q:A →+* T):Subring R where
 carrier:={r | ∃ a:A,res r=q a}
 mul_mem':=by
   rintro r₁ r₂ ⟨a₁,h₁⟩ ⟨a₂,h₂⟩
   exact ⟨a₁*a₂,by rw [map_mul,map_mul,h₁,h₂]⟩
 one_mem':=⟨1,by rw [map_one,map_one]⟩
 add_mem':=by
   rintro r₁ r₂ ⟨a₁,h₁⟩ ⟨a₂,h₂⟩
   exact ⟨a₁+a₂,by rw [map_add,map_add,h₁,h₂]⟩
 zero_mem':=⟨0,by rw [map_zero,map_zero]⟩
 neg_mem':=by
   rintro r ⟨a,ha⟩
   exact ⟨-a,by rw [map_neg,map_neg,ha]⟩
def I0 (res:R →+* T) (q:A →+* T) (hq:_fJ q) :
   j5 res q →+* A where
 toFun c:=Classical.choose c.2
 map_one':=hq (by rw [← Classical.choose_spec (1:j5 res q).2,map_one];exact map_one res)
 map_mul' c₁ c₂:=hq (by
   rw [map_mul,← Classical.choose_spec c₁.2,← Classical.choose_spec c₂.2,← Classical.choose_spec (c₁*c₂).2];exact map_mul res c₁.1 c₂.1)
 map_zero':=hq (by rw [← Classical.choose_spec (0:j5 res q).2,map_zero];exact map_zero res)
 map_add' c₁ c₂:=hq (by
   rw [map_add,← Classical.choose_spec c₁.2,← Classical.choose_spec c₂.2,← Classical.choose_spec (c₁+c₂).2];exact map_add res c₁.1 c₂.1)
lemma x5 (res:R →+* T) (q:A →+* T) (hq:_fJ q)
   (c:j5 res q):q (I0 res q hq c)=res c.1 :=
 (Classical.choose_spec c.2).symm
lemma G6 (res:R →+* T) (q:A →+* T) (hq:_fJ q)
   (c:j5 res q) (a:A) (h:res c.1=q a) :
   I0 res q hq c=a :=
 hq ((x5 res q hq c).trans h)
lemma G1 (res:R →+* T) (q:A →+* T) (hq:_fJ q)
   (g:j5 res q)
   {Cg Rg Ag Tg:Type u} [_cR Cg] [_cR Rg] [_cR Ag] [_cR Tg]
   [Algebra (j5 res q) Cg] [Algebra R Rg] [Algebra A Ag] [Algebra T Tg]
   [_lAw g Cg] [_lAw g.1 Rg]
   [_lAw (I0 res q hq g) Ag] [_lAw (res g.1) Tg]
   (pg:Cg →+* Rg) (resg:Rg →+* Tg) (qg:Ag →+* Tg)
   (hp:∀ c:j5 res q,pg (algebraMap _ Cg c)=algebraMap R Rg c.1)
   (hres:∀ r:R,resg (algebraMap R Rg r)=algebraMap T Tg (res r))
   (hqg:∀ a:A,qg (algebraMap A Ag a)=algebraMap T Tg (q a)) :
   _fJ pg∧∀ x:Rg,(∃ y:Cg,pg y=x)↔(∃ a:Ag,resg x=qg a):=by
 let C:=j5 res q;let π:=I0 res q hq;have hπg:q (π g)=res g.1:=x5 res q hq g
 have p:∀ n:ℕ,IsUnit (algebraMap R Rg (g.1 ^ n)):=fun n =>
   IsLocalization.map_units Rg (⟨g.1 ^ n,n,rfl⟩:_sP g.1)
 have t:∀ n:ℕ,IsUnit (algebraMap T Tg (res g.1 ^ n)):=fun n =>
   IsLocalization.map_units Tg (⟨res g.1 ^ n,n,rfl⟩:_sP (res g.1))
 have z:∀ (c:C) (n:ℕ),
     pg (IsLocalization.mk' Cg c (⟨g ^ n,n,rfl⟩:_sP g))*algebraMap R Rg (g.1 ^ n)=algebraMap R Rg c.1:=by
   intro c n;have h1:=IsLocalization.mk'_spec' Cg c (⟨g ^ n,n,rfl⟩:_sP g);have h2:=_cG pg h1;rw [map_mul,hp,hp] at h2;exact (mul_comm _ _).trans h2
 have v:∀ (r:R) (n:ℕ),
     resg (IsLocalization.mk' Rg r (⟨g.1 ^ n,n,rfl⟩:_sP g.1))*algebraMap T Tg (res g.1 ^ n)=algebraMap T Tg (res r):=by
   intro r n;have h1:=IsLocalization.mk'_spec' Rg r (⟨g.1 ^ n,n,rfl⟩:_sP g.1);have h2:=_cG resg h1;rw [map_mul,hres,hres,map_pow] at h2;exact (mul_comm _ _).trans h2
 have w:∀ (a:A) (n:ℕ),
     qg (IsLocalization.mk' Ag a (⟨π g ^ n,n,rfl⟩:_sP (π g)))*algebraMap T Tg (res g.1 ^ n)=algebraMap T Tg (q a):=by
   intro a n;have h1:=IsLocalization.mk'_spec' Ag a (⟨π g ^ n,n,rfl⟩:_sP (π g));have h2:=_cG qg h1;rw [map_mul,hqg,hqg,map_pow,hπg] at h2;exact (mul_comm _ _).trans h2
 refine ⟨?_,?_⟩
 · intro y₁ y₂ hy
   have hy0:pg (y₁ - y₂)=0:=by rw [map_sub,hy,sub_self]
   obtain ⟨⟨c,⟨_,n,rfl⟩⟩,hc⟩:=IsLocalization.surj (_sP g) (y₁ - y₂)
   have h0:algebraMap R Rg c.1=0:=by
     have h1:=_cG pg hc;rw [map_mul,hy0,zero_mul,hp] at h1;exact h1.symm
   have qd:algebraMap R Rg c.1=algebraMap R Rg 0:=h0.trans (map_zero _).symm
   obtain ⟨⟨_,k,rfl⟩,hk⟩:=IsLocalization.exists_of_eq (M:=_sP g.1) (S:=Rg) qd
   have qc:g ^ k*c=0:=_sE (by
     change g.1 ^ k*c.1=0;simpa using hk)
   have h:(y₁ - y₂)*algebraMap C Cg (g ^ (k+n))=0:=by
     rw [pow_add,map_mul,mul_comm (algebraMap C Cg (g ^ k)),← mul_assoc,hc,← map_mul,mul_comm c,qc,map_zero]
   have o:y₁ - y₂=0:=by
     have hu:=IsLocalization.map_units Cg (⟨g ^ (k+n),k+n,rfl⟩:_sP g);exact hu.mul_left_cancel (by rw [mul_comm,h,mul_zero])
   exact sub_eq_zero.mp o
 · intro x
   constructor
   · rintro ⟨y,rfl⟩
     obtain ⟨c,⟨_,n,rfl⟩,rfl⟩:=IsLocalization.exists_mk'_eq (_sP g) y
     refine ⟨IsLocalization.mk' Ag (π c) (⟨π g ^ n,n,rfl⟩:_sP (π g)),?_⟩
     apply (t n).mul_left_cancel;rw [mul_comm (algebraMap T Tg (res g.1 ^ n)),mul_comm (algebraMap T Tg (res g.1 ^ n))];rw [w (π c) n,x5 res q hq c];have h1:=_cG resg (z c n);rw [map_mul,hres,hres,map_pow] at h1;exact h1
   · rintro ⟨a,qb⟩
     obtain ⟨r,sr,rfl⟩:=IsLocalization.exists_mk'_eq (_sP g.1) x
     obtain ⟨m,hm⟩:=sr.2
     obtain ⟨a₀,sa,rfl⟩:=IsLocalization.exists_mk'_eq (_sP (π g)) a
     obtain ⟨n,hn⟩:=sa.2
     have qf:sr=⟨g.1 ^ m,m,rfl⟩:=_sE hm.symm;have qa:sa=⟨π g ^ n,n,rfl⟩:=_sE hn.symm;subst qf;subst qa
     have j:algebraMap T Tg (res g.1 ^ n*res r)=algebraMap T Tg (res g.1 ^ m*q a₀):=by
       have h1:=_cG (·*(algebraMap T Tg (res g.1 ^ m)*algebraMap T Tg (res g.1 ^ n))) qb
       have f:resg (IsLocalization.mk' Rg r (⟨g.1 ^ m,m,rfl⟩:_sP g.1))*(algebraMap T Tg (res g.1 ^ m)*algebraMap T Tg (res g.1 ^ n))=algebraMap T Tg (res g.1 ^ n*res r):=by
         rw [← mul_assoc,v r m,mul_comm,← map_mul]
       have b:qg (IsLocalization.mk' Ag a₀ (⟨π g ^ n,n,rfl⟩:_sP (π g)))*(algebraMap T Tg (res g.1 ^ m)*algebraMap T Tg (res g.1 ^ n))=algebraMap T Tg (res g.1 ^ m*q a₀):=by
         rw [mul_comm (algebraMap T Tg (res g.1 ^ m)),← mul_assoc,w a₀ n,mul_comm,← map_mul]
       rw [f,b] at h1;exact h1
     obtain ⟨⟨_,k,rfl⟩,hk⟩:=IsLocalization.exists_of_eq (M:=_sP (res g.1))
       (S:=Tg) j
     have hmem:g.1 ^ (k+n)*r∈C:=by
       refine ⟨π g ^ (k+m)*a₀,?_⟩
       rw [map_mul,map_pow,map_mul,map_pow,hπg,pow_add,pow_add,mul_assoc,mul_assoc];exact hk
     let c:C:=⟨g.1 ^ (k+n)*r,hmem⟩
     refine ⟨IsLocalization.mk' Cg c (⟨g ^ (k+n+m),k+n+m,rfl⟩:_sP g),?_⟩
     apply (p (k+n+m)).mul_left_cancel;rw [mul_comm (algebraMap R Rg (g.1 ^ (k+n+m))),mul_comm (algebraMap R Rg (g.1 ^ (k+n+m))),z c (k+n+m)];have qe:IsLocalization.mk' Rg r (⟨g.1 ^ m,m,rfl⟩:_sP g.1)*algebraMap R Rg (g.1 ^ m)=algebraMap R Rg r:=(mul_comm _ _).trans (IsLocalization.mk'_spec' Rg r (⟨g.1 ^ m,m,rfl⟩:_sP g.1))
     calc algebraMap R Rg c.1
       _ = algebraMap R Rg (g.1 ^ (k+n))*algebraMap R Rg r:=by
           change algebraMap R Rg (g.1 ^ (k+n)*r)=_;rw [map_mul]
       _ = algebraMap R Rg (g.1 ^ (k+n)) *
             (IsLocalization.mk' Rg r (⟨g.1 ^ m,m,rfl⟩:_sP g.1)*algebraMap R Rg (g.1 ^ m)):=by rw [qe]
       _ = IsLocalization.mk' Rg r (⟨g.1 ^ m,m,rfl⟩:_sP g.1)*algebraMap R Rg (g.1 ^ (k+n+m)):=by
           rw [pow_add (g.1) (k+n) m,map_mul];ring
lemma J6 (C:Subring R) (h:C) (hcond:∀ r:R,h.1*r∈C)
   {Ch Rh:Type u} [_cR Ch] [_cR Rh] [Algebra C Ch] [Algebra R Rh]
   [_lAw h Ch] [_lAw h.1 Rh]
   (ph:Ch →+* Rh) (hp:∀ c:C,ph (algebraMap C Ch c)=algebraMap R Rh c.1) :
   Function.Bijective ph:=by
 constructor
 · intro y₁ y₂ hy
   have hy0:ph (y₁ - y₂)=0:=by rw [map_sub,hy,sub_self]
   obtain ⟨⟨c,⟨_,n,rfl⟩⟩,hc⟩:=IsLocalization.surj (_sP h) (y₁ - y₂)
   have z:algebraMap R Rh c.1=algebraMap R Rh 0:=by
     have h1:=_cG ph hc;rw [map_mul,hy0,zero_mul,hp] at h1;exact h1.symm.trans (map_zero _).symm
   obtain ⟨⟨_,k,rfl⟩,hk⟩:=IsLocalization.exists_of_eq (M:=_sP h.1) (S:=Rh) z
   have v:h ^ k*c=0:=_sE (by change h.1 ^ k*c.1=0;simpa using hk)
   have w:(y₁ - y₂)*algebraMap C Ch (h ^ (k+n))=0:=by
     rw [pow_add,map_mul,mul_comm (algebraMap C Ch (h ^ k)),← mul_assoc,hc,← map_mul,mul_comm c,v,map_zero]
   have hu:=IsLocalization.map_units Ch (⟨h ^ (k+n),k+n,rfl⟩:_sP h);exact sub_eq_zero.mp (hu.mul_left_cancel (by rw [mul_comm,w,mul_zero]))
 · intro x
   obtain ⟨r,sr,rfl⟩:=IsLocalization.exists_mk'_eq (_sP h.1) x
   obtain ⟨m,hm⟩:=sr.2
   have y:sr=⟨h.1 ^ m,m,rfl⟩:=_sE hm.symm;subst y;let c:C:=⟨h.1*r,hcond r⟩
   refine ⟨IsLocalization.mk' Ch c (⟨h ^ (m+1),m+1,rfl⟩:_sP h),?_⟩
   have hu:=IsLocalization.map_units Rh (⟨h.1 ^ (m+1),m+1,rfl⟩:_sP h.1);apply hu.mul_left_cancel;rw [mul_comm (algebraMap R Rh (h.1 ^ (m+1))),mul_comm (algebraMap R Rh (h.1 ^ (m+1)))]
   have h1:ph (IsLocalization.mk' Ch c (⟨h ^ (m+1),m+1,rfl⟩:_sP h))*algebraMap R Rh (h.1 ^ (m+1))=algebraMap R Rh c.1:=by
     have h0:=_cG ph (IsLocalization.mk'_spec' Ch c (⟨h ^ (m+1),m+1,rfl⟩:_sP h));rw [map_mul,hp,hp] at h0;exact (mul_comm _ _).trans h0
   rw [h1];have h2:IsLocalization.mk' Rh r (⟨h.1 ^ m,m,rfl⟩:_sP h.1)*algebraMap R Rh (h.1 ^ m)=algebraMap R Rh r:=(mul_comm _ _).trans (IsLocalization.mk'_spec' Rh r (⟨h.1 ^ m,m,rfl⟩:_sP h.1))
   calc algebraMap R Rh c.1
     _ = algebraMap R Rh h.1*algebraMap R Rh r:=by
         change algebraMap R Rh (h.1*r)=_;rw [map_mul]
     _ = algebraMap R Rh h.1 *
           (IsLocalization.mk' Rh r (⟨h.1 ^ m,m,rfl⟩:_sP h.1)*algebraMap R Rh (h.1 ^ m)):=by rw [h2]
     _ = IsLocalization.mk' Rh r (⟨h.1 ^ m,m,rfl⟩:_sP h.1)*algebraMap R Rh (h.1 ^ (m+1)):=by
         rw [pow_succ,map_mul];ring
end FiberAlgebra
section SheafHelpers
lemma y4 {X Y:Scheme.{u}} [IsAffine X] [IsAffine Y]
   (f:X⟶Y) (hf:Function.Bijective f.appTop.hom):IsIso f:=by
 have:IsIso f.appTop:=(_iB f.appTop).mpr hf
 have w:f≫Y.isoSpec.hom=X.isoSpec.hom≫Spec.map f.appTop:=(Scheme.isoSpec_hom_naturality f).symm
 have hfac:f=X.isoSpec.hom≫Spec.map f.appTop≫Y.isoSpec.inv:=by
   rw [← _cA,← w,_cA,Iso.hom_inv_id,_cC]
 rw [hfac];infer_instance
lemma U4 {C:CommRingCat.{u}} (W:(Spec C).Opens) :
   (⨆ j : {g:C // PrimeSpectrum.basicOpen g ≤ W},(PrimeSpectrum.basicOpen j.1:(Spec C).Opens))=W:=by
 apply le_antisymm
 · exact iSup_le fun j=>j.2
 · intro x hx
   rw [_mS]
   obtain ⟨U,⟨g,rfl⟩,hxU,hUW⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx W.isOpen
   exact ⟨⟨g,hUW⟩,hxU⟩
lemma _Z {A B₁ B₂ C:Scheme.{u}}
   (f₁:A⟶B₁) (g₁:B₁⟶C) (f₂:A⟶B₂) (g₂:B₂⟶C)
   (h:f₁≫g₁=f₂≫g₂) (U:C.Opens) :
   f₂ ⁻¹ᵁ (g₂ ⁻¹ᵁ U)=f₁ ⁻¹ᵁ (g₁ ⁻¹ᵁ U):=by
 ext x;change (f₂≫g₂) x∈U↔(f₁≫g₁) x∈U;rw [h]
lemma _0 {S T:Scheme.{u}} (f:S⟶T) {U V:T.Opens} (h:U ≤ V) :
   f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V:=fun _ hx=>h hx
lemma J8 {C:CommRingCat.{u}} {E U Z:Scheme.{u}}
   (p:E⟶Spec C) (ι:U⟶Spec C) (z:Z⟶E) (q:Z⟶U) (hcomm:z≫p=q≫ι)
   (hinj:∀ g:C,_fJ (p.app (PrimeSpectrum.basicOpen g)).hom)
   (hrange:∀ (g:C) (r:Γ(E,p ⁻¹ᵁ PrimeSpectrum.basicOpen g)),
     (∃ c:Γ(Spec C,PrimeSpectrum.basicOpen g),p.app (PrimeSpectrum.basicOpen g) c=r) ↔
       (∃ a:Γ(U,ι ⁻¹ᵁ PrimeSpectrum.basicOpen g),
         Z.presheaf.map (_eH (_Z z p q ι hcomm
           (PrimeSpectrum.basicOpen g))).op
           (z.app (p ⁻¹ᵁ PrimeSpectrum.basicOpen g) r) =
           q.app (ι ⁻¹ᵁ PrimeSpectrum.basicOpen g) a))
   (W:(Spec C).Opens) :
   _fJ (p.app W).hom ∧
     ∀ r:Γ(E,p ⁻¹ᵁ W),
       (∃ c:Γ(Spec C,W),p.app W c=r) ↔
         (∃ a:Γ(U,ι ⁻¹ᵁ W),
           Z.presheaf.map (_eH (_Z z p q ι hcomm W)).op
             (z.app (p ⁻¹ᵁ W) r)=q.app (ι ⁻¹ᵁ W) a):=by
 let I:={g:C // PrimeSpectrum.basicOpen g ≤ W}
 let B:I→(Spec C).Opens:=fun j=>PrimeSpectrum.basicOpen j.1;have y:(⨆ j:I,B j)=W:=U4 W
 have hp_inj:_fJ (p.app W).hom:=by
   intro c₁ c₂ hEq;let s₁:=(Spec C).presheaf.map (_eH y).op c₁;let s₂:=(Spec C).presheaf.map (_eH y).op c₂
   suffices hs:s₁=s₂ by
     have m:IsIso ((Spec C).presheaf.map (_eH y).op):=((Spec C).presheaf.mapIso (eqToIso y).op).isIso_hom;exact ((_iB _).mp m).1 hs
   refine eq_of_locally_eq (Spec C).sheaf B s₁ s₂ fun j=>?_
   apply hinj j.1;have o:=p.naturality (_hO j.2:B j⟶W).op
   have hres:∀ c:Γ(Spec C,W),
       (Spec C).presheaf.map (Opens.leSupr B j).op
         ((Spec C).presheaf.map (_eH y).op c) =
       (Spec C).presheaf.map (_hO j.2:B j⟶W).op c:=fun c=>by
     have hm:(Spec C).presheaf.map (_eH y).op≫(Spec C).presheaf.map (Opens.leSupr B j).op=(Spec C).presheaf.map (_hO j.2:B j⟶W).op:=by
       rw [← _fC];congr 1
     exact _cG (fun f=>f c) hm
   change p.app (B j) (((Spec C).presheaf.map (Opens.leSupr B j).op) s₁)=p.app (B j) (((Spec C).presheaf.map (Opens.leSupr B j).op) s₂);rw [hres c₁,hres c₂];have h1:=_cG (fun f=>f c₁) o;have h2:=_cG (fun f=>f c₂) o;change p.app (B j) (((Spec C).presheaf.map (_hO j.2:B j⟶W).op) c₁)=E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op (p.app W c₁) at h1;change p.app (B j) (((Spec C).presheaf.map (_hO j.2:B j⟶W).op) c₂)=E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op (p.app W c₂) at h2;rw [h1,h2,hEq]
 refine ⟨hp_inj,fun r=>⟨?_,?_⟩⟩
 · rintro ⟨c,rfl⟩
   refine ⟨ι.app W c,?_⟩
   have qg:=_X z p q ι hcomm W (_Z z p q ι hcomm W);exact _cG (fun f=>f c) qg
 · rintro ⟨a,qj⟩
   have qh:∀ j:I,∃ c:Γ(Spec C,B j),p.app (B j) c=E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op r:=by
     intro j;rw [hrange j.1]
     refine ⟨U.presheaf.map (_hO (_0 ι j.2):ι ⁻¹ᵁ B j⟶ι ⁻¹ᵁ W).op a,?_⟩
     have qd:=q.naturality (_hO (_0 ι j.2):ι ⁻¹ᵁ B j⟶ι ⁻¹ᵁ W).op;have qf:=z.naturality (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op
     have qb:q.app (ι ⁻¹ᵁ B j)
         (U.presheaf.map (_hO (_0 ι j.2):ι ⁻¹ᵁ B j⟶ι ⁻¹ᵁ W).op a) =
         Z.presheaf.map (_hO (_0 q (_0 ι j.2)) :
           q ⁻¹ᵁ (ι ⁻¹ᵁ B j)⟶q ⁻¹ᵁ (ι ⁻¹ᵁ W)).op (q.app (ι ⁻¹ᵁ W) a) :=
       _cG (fun f=>f a) qd
     rw [qb,← qj]
     have qa:z.app (p ⁻¹ᵁ B j)
         (E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op r) =
         Z.presheaf.map (_hO (_0 z (_0 p j.2)) :
           z ⁻¹ᵁ (p ⁻¹ᵁ B j)⟶z ⁻¹ᵁ (p ⁻¹ᵁ W)).op (z.app (p ⁻¹ᵁ W) r) :=
       _cG (fun f=>f r) qf
     rw [qa]
     have hm:Z.presheaf.map (_hO (_0 z (_0 p j.2)) :
           z ⁻¹ᵁ (p ⁻¹ᵁ B j)⟶z ⁻¹ᵁ (p ⁻¹ᵁ W)).op ≫
         Z.presheaf.map (_eH (_Z z p q ι hcomm (B j))).op =
         Z.presheaf.map (_eH (_Z z p q ι hcomm W)).op ≫
         Z.presheaf.map (_hO (_0 q (_0 ι j.2)) :
           q ⁻¹ᵁ (ι ⁻¹ᵁ B j)⟶q ⁻¹ᵁ (ι ⁻¹ᵁ W)).op:=by
       rw [← _fC,← _fC];congr 1
     exact _cG (fun f=>f (z.app (p ⁻¹ᵁ W) r)) hm
   choose sf hsf using qh
   have hcompat:TopCat.Presheaf.IsCompatible (Spec C).presheaf B sf:=by
     intro j₁ j₂;have w:B j₁⊓B j₂=PrimeSpectrum.basicOpen (j₁.1*j₂.1):=(PrimeSpectrum.basicOpen_mul j₁.1 j₂.1).symm;have m:IsIso ((Spec C).presheaf.map (_eH w.symm).op):=((Spec C).presheaf.mapIso (eqToIso w.symm).op).isIso_hom;apply ((_iB _).mp m).1;apply hinj (j₁.1*j₂.1)
     have t:∀ (j:I) (hle:B j₁⊓B j₂ ≤ B j),
         p.app (PrimeSpectrum.basicOpen (j₁.1*j₂.1))
           ((Spec C).presheaf.map (_eH w.symm).op
             ((Spec C).presheaf.map (_hO hle:B j₁⊓B j₂⟶B j).op (sf j))) =
         E.presheaf.map (_hO (_0 p (w.symm.le.trans (hle.trans j.2))) :
           p ⁻¹ᵁ PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶p ⁻¹ᵁ W).op r:=by
       intro j hle
       have qe:(Spec C).presheaf.map (_hO hle:B j₁⊓B j₂⟶B j).op≫(Spec C).presheaf.map (_eH w.symm).op =
           (Spec C).presheaf.map (_hO (w.symm.le.trans hle) :
             PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶B j).op:=by
         rw [← _fC];congr 1
       have h1:(Spec C).presheaf.map (_eH w.symm).op
           ((Spec C).presheaf.map (_hO hle:B j₁⊓B j₂⟶B j).op (sf j)) =
           (Spec C).presheaf.map (_hO (w.symm.le.trans hle) :
             PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶B j).op (sf j) :=
         _cG (fun f=>f (sf j)) qe
       rw [h1]
       have o:=p.naturality (_hO (w.symm.le.trans hle) :
         PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶B j).op
       have h2:p.app (PrimeSpectrum.basicOpen (j₁.1*j₂.1))
           ((Spec C).presheaf.map (_hO (w.symm.le.trans hle) :
             PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶B j).op (sf j)) =
         E.presheaf.map (_hO (_0 p (w.symm.le.trans hle)) :
           p ⁻¹ᵁ PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶p ⁻¹ᵁ B j).op (p.app (B j) (sf j)) :=
         _cG (fun f=>f (sf j)) o
       rw [h2,hsf j]
       have qc:E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op ≫
           E.presheaf.map (_hO (_0 p (w.symm.le.trans hle)) :
             p ⁻¹ᵁ PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶p ⁻¹ᵁ B j).op =
           E.presheaf.map (_hO (_0 p (w.symm.le.trans (hle.trans j.2))) :
             p ⁻¹ᵁ PrimeSpectrum.basicOpen (j₁.1*j₂.1)⟶p ⁻¹ᵁ W).op:=by
         rw [← _fC];congr 1
       exact _cG (fun f=>f r) qc
     exact (t j₁ inf_le_left).trans (t j₂ inf_le_right).symm
   obtain ⟨s,h,_⟩:=TopCat.Sheaf.existsUnique_gluing (Spec C).sheaf B sf hcompat
   let c:Γ(Spec C,W):=(Spec C).presheaf.map (_eH y.symm).op s
   refine ⟨c,?_⟩
   have v:(⨆ j:I,p ⁻¹ᵁ B j)=p ⁻¹ᵁ W:=by
     ext e;constructor
     · intro he
       change e∈⨆ j:I,p ⁻¹ᵁ B j at he;rw [_mS] at he
       rcases he with ⟨j,hj⟩
       exact j.2 hj
     · intro he
       have he':p e∈⨆ j:I,B j:=by rw [y];exact he
       rw [_mS] at he'
       rcases he' with ⟨j,hj⟩
       change e∈⨆ j:I,p ⁻¹ᵁ B j;rw [_mS];exact ⟨j,hj⟩
   suffices hEq:E.presheaf.map (_eH v).op (p.app W c)=E.presheaf.map (_eH v).op r by
     have m:IsIso (E.presheaf.map (_eH v).op):=(E.presheaf.mapIso (eqToIso v).op).isIso_hom;exact ((_iB _).mp m).1 hEq
   refine eq_of_locally_eq E.sheaf (fun j:I=>p ⁻¹ᵁ B j) _ _ fun j=>?_
   have b:∀ x:Γ(E,p ⁻¹ᵁ W),
       E.presheaf.map (Opens.leSupr (fun j:I=>p ⁻¹ᵁ B j) j).op
         (E.presheaf.map (_eH v).op x) =
       E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op x:=fun x=>by
     have hm:E.presheaf.map (_eH v).op≫E.presheaf.map (Opens.leSupr (fun j:I=>p ⁻¹ᵁ B j) j).op=E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op:=by
       rw [← _fC];congr 1
     exact _cG (fun f=>f x) hm
   change E.presheaf.map (Opens.leSupr (fun j:I=>p ⁻¹ᵁ B j) j).op
       (E.presheaf.map (_eH v).op (p.app W c)) =
     E.presheaf.map (Opens.leSupr (fun j:I=>p ⁻¹ᵁ B j) j).op
       (E.presheaf.map (_eH v).op r)
   rw [b (p.app W c),b r];have o:=p.naturality (_hO j.2:B j⟶W).op;have h1:=_cG (fun f=>f c) o.symm;change E.presheaf.map (_hO (_0 p j.2):p ⁻¹ᵁ B j⟶p ⁻¹ᵁ W).op (p.app W c)=p.app (B j) ((Spec C).presheaf.map (_hO j.2:B j⟶W).op c) at h1;rw [h1]
   have qi:(Spec C).presheaf.map (_hO j.2:B j⟶W).op c=sf j:=by
     dsimp only [c]
     have hm:(Spec C).presheaf.map (_eH y.symm).op≫(Spec C).presheaf.map (_hO j.2:B j⟶W).op=(Spec C).presheaf.map (Opens.leSupr B j).op:=by
       rw [← _fC];congr 1
     exact (_cG (fun f=>f s) hm).trans (h j)
   rw [qi,hsf j]
end SheafHelpers
section ChartContraction
variable {k:Type u} [Field k] {X:Scheme.{u}} {f:X⟶Spec (_cO k)}
variable (D:i8 k X f) [_qC f] [_iS f]
variable (E:Q3 D)
abbrev _H (i:Fin D.m):Scheme.{u}:=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).toScheme
def _r (i:Fin D.m):_H D i⟶(D.U i).1.toScheme:=(_q (_M D i).symm).hom≫(qZ D ∣_ (D.U i).1)
omit [_qC f] in
lemma _9 (i:Fin D.m) :
   _r D i≫(D.U i).1.ι=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι≫qZ D:=by
 dsimp only [_r];rw [_cA,_mR,← _cA,_x]
lemma q8 (i:Fin D.m) :
   _n D E i≫d9 D E i =
     _r D i≫D.e i≫Spec.map (_oH (MvPolynomial.map (_v D E))):=by
 rw [G3 D E i,← _cA (r0 D i),X1 D i];dsimp only [_r];simp only [_cA]
omit [_qC f] in
lemma c5 (i:Fin D.m) :
   _fJ (_r D i).appTop.hom:=by
 have qb:IsSchemeTheoreticallyDominant (qZ D):=o9 D
 have u:RingHom.ker ((qZ D).app (D.U i).1).hom=⊥:=by
   rw [← Scheme.Hom.ker_apply (qZ D) (D.U i),qb.ker_eq_bot,Scheme.IdealSheafData.ideal_bot];rfl
 have t:_fJ ((qZ D).app (D.U i).1).hom:=(RingHom.injective_iff_ker_eq_bot _).mpr u
 have o:(D.U i).1.ι.app (D.U i).1≫(D.U i).1.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self (D.U i).1).symm).op=(D.U i).1.topIso.inv:=by
   change X.presheaf.map _≫X.presheaf.map _=X.presheaf.map _;exact (X.presheaf.map_comp _ _).symm.trans (_cG X.presheaf.map (_sEl _ _))
 have j:(qZ D ⁻¹ᵁ (D.U i).1).ι.app (qZ D ⁻¹ᵁ (D.U i).1) ≫
     (qZ D ⁻¹ᵁ (D.U i).1).toScheme.presheaf.map
       (_eH (Scheme.Opens.ι_preimage_self (qZ D ⁻¹ᵁ (D.U i).1)).symm).op =
     (qZ D ⁻¹ᵁ (D.U i).1).topIso.inv:=by
   change (Z D).presheaf.map _≫(Z D).presheaf.map _=(Z D).presheaf.map _
   exact ((Z D).presheaf.map_comp _ _).symm.trans
     (_cG (Z D).presheaf.map (_sEl _ _))
 have w:(qZ D ∣_ (D.U i).1) ⁻¹ᵁ ((D.U i).1.ι ⁻¹ᵁ (D.U i).1)=⊤:=by
   ext z;refine ⟨fun _=>trivial,fun _=>?_⟩;change (D.U i).1.ι ((qZ D ∣_ (D.U i).1) z)∈(D.U i).1
   have qd:(D.U i).1.ι ((qZ D ∣_ (D.U i).1) z)=qZ D ((qZ D ⁻¹ᵁ (D.U i).1).ι z) :=
     _cG (fun m:_⟶X=>m z) (_mR (qZ D) (D.U i).1)
   rw [qd];exact z.2
 have h:(D.U i).1.toScheme.presheaf.map
       (_eH (Scheme.Opens.ι_preimage_self (D.U i).1).symm).op≫(qZ D ∣_ (D.U i).1).appTop =
     (qZ D ∣_ (D.U i).1).app ((D.U i).1.ι ⁻¹ᵁ (D.U i).1)≫(qZ D ⁻¹ᵁ (D.U i).1).toScheme.presheaf.map (_eH w.symm).op:=by
   have:=(qZ D ∣_ (D.U i).1).naturality (_eH (Scheme.Opens.ι_preimage_self (D.U i).1).symm).op
   exact this.trans (by congr 2)
 have v:(qZ D ⁻¹ᵁ (D.U i).1).ι ⁻¹ᵁ (qZ D ⁻¹ᵁ (D.U i).1)=(qZ D ∣_ (D.U i).1) ⁻¹ᵁ ((D.U i).1.ι ⁻¹ᵁ (D.U i).1):=by
   rw [Scheme.Opens.ι_preimage_self,w]
 have f:=_X (qZ D ∣_ (D.U i).1) (D.U i).1.ι
   (qZ D ⁻¹ᵁ (D.U i).1).ι (qZ D) (_mR (qZ D) (D.U i).1) (D.U i).1 v
 have qc:(D.U i).1.topIso.inv≫(qZ D ∣_ (D.U i).1).appTop=(qZ D).app (D.U i).1≫(qZ D ⁻¹ᵁ (D.U i).1).topIso.inv:=by
   rw [← o,_cA,h]
   have c:(_eH w.symm).op=(_eH v).op≫(_eH (Scheme.Opens.ι_preimage_self (qZ D ⁻¹ᵁ (D.U i).1)).symm).op :=
     _sEl _ _
   rw [c,_fC,← _cA ((qZ D ∣_ _).app _),← _cA ((D.U i).1.ι.app _),f,_cA,j]
 have y:_fJ (qZ D ∣_ (D.U i).1).appTop.hom:=by
   have h1:_fJ ((D.U i).1.topIso.inv≫(qZ D ∣_ (D.U i).1).appTop).hom:=by
     rw [qc]
     exact (((_iB (qZ D ⁻¹ᵁ (D.U i).1).topIso.inv).mp
       inferInstance).1).comp t
   intro a b hab;have hsurj:=((_iB (D.U i).1.topIso.inv).mp inferInstance).2
   obtain ⟨a',rfl⟩:=hsurj a
   obtain ⟨b',rfl⟩:=hsurj b
   exact _cG (D.U i).1.topIso.inv (h1 hab)
 dsimp only [_r];rw [_sCT];let qa:=_q (_M D i).symm
 have p:IsIso qa.hom.appTop :=
   ⟨⟨qa.inv.appTop,by rw [← _sCT,Iso.inv_hom_id,Scheme.Hom.id_appTop],by rw [← _sCT,Iso.hom_inv_id,Scheme.Hom.id_appTop]⟩⟩
 exact (((_iB qa.hom.appTop).mp p).1).comp y
abbrev _F (i:Fin D.m):Subring Γ(_p D E i,⊤):=j5 (_n D E i).appTop.hom (_r D i).appTop.hom
abbrev πA (i:Fin D.m):_F D E i →+* Γ((D.U i).1.toScheme,⊤):=I0 (_n D E i).appTop.hom (_r D i).appTop.hom (c5 D i)
def _aI (i:Fin D.m):_g D E →+* Γ(_p D E i,⊤):=((_gS (_cO (_g D E))).inv≫(d9 D E i).appTop).hom
def Z5 (i:Fin D.m):(D.U i).1.toScheme⟶Spec (_cO (_g D E)):=D.e i≫Spec.map (_oH (MvPolynomial.map (_v D E)))
def _aE (i:Fin D.m):_g D E →+* Γ((D.U i).1.toScheme,⊤):=((_gS (_cO (_g D E))).inv≫(Z5 D E i).appTop).hom
lemma U5 (i:Fin D.m) (b:_g D E) :
   _aI D E i b∈_F D E i:=by
 refine ⟨_aE D E i b,?_⟩
 change ((_gS (_cO (_g D E))).inv≫(d9 D E i).appTop≫(_n D E i).appTop) b =
   ((_gS (_cO (_g D E))).inv≫(Z5 D E i).appTop≫(_r D i).appTop) b
 rw [← _sCT,← _sCT,q8 D E i];rfl
def _ah (i:Fin D.m):_g D E →+* _F D E i where
 toFun b:=⟨_aI D E i b,U5 D E i b⟩
 map_one':=_sE (map_one _)
 map_mul' _ _:=_sE (map_mul _ _ _)
 map_zero':=_sE (map_zero _)
 map_add' _ _:=_sE (map_add _ _ _)
lemma U8 (i:Fin D.m) (b:_g D E) :
   πA D E i (_ah D E i b)=_aE D E i b:=by
 refine G6 _ _ (c5 D i) (_ah D E i b) (_aE D E i b) ?_
 change ((_gS (_cO (_g D E))).inv≫(d9 D E i).appTop≫(_n D E i).appTop) b =
   ((_gS (_cO (_g D E))).inv≫(Z5 D E i).appTop≫(_r D i).appTop) b
 rw [← _sCT,← _sCT,q8 D E i];rfl
lemma Z6 (i:Fin D.m):Function.Surjective (πA D E i):=by
 have v:Function.Surjective (MvPolynomial.map (σ:=Fin D.n) (_v D E)):=by
   intro p
   refine ⟨MvPolynomial.map (n5 D E) p,?_⟩
   rw [MvPolynomial.map_map]
   have j:(_v D E).comp (n5 D E)=RingHom.id k:=by
     ext c;simp [_v,n5]
   rw [j,MvPolynomial.map_id]
 have w:Function.Surjective
     (Spec.map (_oH (MvPolynomial.map (σ:=Fin D.n) (_v D E)))).appTop.hom:=by
   have m:=ΓSpecIso_inv_naturality
     (_oH (MvPolynomial.map (σ:=Fin D.n) (_v D E)))
   have h1:(Spec.map (_oH (MvPolynomial.map (σ:=Fin D.n) (_v D E)))).appTop=(_gS (_cO (_g D E))).hom ≫
       _oH (MvPolynomial.map (σ:=Fin D.n) (_v D E)) ≫
       (_gS (_cO (_mP (Fin D.n) k))).inv:=by
     dsimp only [_g];rw [m,← _cA,Iso.hom_inv_id,_cI]
   rw [h1]
   have t:=((_iB _).mp
     (inferInstance:IsIso (_gS (_cO (_g D E))).hom)).2
   have y:=((_iB _).mp
     (inferInstance:IsIso (_gS (_cO (_mP (Fin D.n) k))).inv)).2
   exact y.comp (v.comp t)
 have:IsClosedImmersion (D.e i):=D.he_cl i
 have u:Function.Surjective (D.e i).appTop.hom:=q7 (D.e i) ⟨⊤,isAffineOpen_top _⟩
 have z:Function.Surjective (_aE D E i):=by
   dsimp only [_aE,Z5];rw [_sCT]
   have o:=((_iB _).mp
     (inferInstance:IsIso (_gS (_cO (_g D E))).inv)).2
   exact u.comp (w.comp o)
 intro a
 obtain ⟨b,rfl⟩:=z a
 exact ⟨_ah D E i b,U8 D E i b⟩
def t8 (i:Fin D.m) (m:_R D E):_F D E i :=
 _ah D E i (MvPolynomial.C (MvPolynomial.X m))
lemma I1 (i:Fin D.m) (m:_R D E) :
   (t8 D E i m:Γ(_p D E i,⊤))=c8 D E i m:=rfl
lemma V0 (i:Fin D.m) (m:_R D E) :
   πA D E i (t8 D E i m)=0:=by
 refine G6 _ _ (c5 D i) (t8 D E i m) 0 ?_
 rw [I1,n2 D E i m,map_zero]
lemma W4 (i:Fin D.m) (m:_R D E) (r:Γ(_p D E i,⊤)) :
   (t8 D E i m:Γ(_p D E i,⊤))*r∈_F D E i:=by
 refine ⟨0,?_⟩
 rw [map_mul,I1,n2 D E i m,zero_mul,map_zero]
instance _an (i:Fin D.m):IsDomain (_F D E i):=inferInstance
def w8:k →+* _g D E:=MvPolynomial.C.comp (n5 D E)
def r2 (i:Fin D.m):k →+* _F D E i:=(_ah D E i).comp (w8 D E)
lemma R1 (i:Fin D.m) :
   RingHom.FiniteType (r2 D E i):=by
 let qf:Algebra k (_g D E):=(w8 D E).toAlgebra;let qb:Algebra (_g D E) Γ(_p D E i,⊤):=(_aI D E i).toAlgebra;let qa:Algebra k Γ(_p D E i,⊤):=((_aI D E i).comp (w8 D E)).toAlgebra;let qd:Algebra (_g D E) (_F D E i):=(_ah D E i).toAlgebra;let c:Algebra k (_F D E i):=(r2 D E i).toAlgebra
 have:IsScalarTower k (_g D E) Γ(_p D E i,⊤):=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
 have:IsScalarTower k (_g D E) (_F D E i):=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
 have w:Algebra.FiniteType k (_c D E):=inferInstance
 have j:Algebra.FiniteType k (_g D E):=by
   have:IsScalarTower k (_c D E) (_g D E):=IsScalarTower.of_algebraMap_eq (fun _=>rfl)
   have y:Algebra.FiniteType (_c D E) (_g D E):=inferInstance;exact Algebra.FiniteType.trans w y
 have f:IsNoetherianRing (_g D E):=Algebra.FiniteType.isNoetherianRing k (_g D E)
 have t:∀ r:Γ(_p D E i,⊤),IsIntegral (_g D E) r:=by
   have z:=isIntegral_appTop_of_universallyClosed (d9 D E i);intro r;have hr:=z r
   rcases hr with ⟨p,qg,m⟩
   refine ⟨p.map (_gS (_cO (_g D E))).hom.hom,qg.map _,?_⟩
   rw [Polynomial.eval₂_map]
   have h:(algebraMap (_g D E) Γ(_p D E i,⊤)).comp
       (_gS (_cO (_g D E))).hom.hom =
       (d9 D E i).appTop.hom:=by
     ext x
     change (d9 D E i).appTop ((_gS (_cO (_g D E))).inv
       ((_gS (_cO (_g D E))).hom x))=(d9 D E i).appTop x
     have hx:(_gS (_cO (_g D E))).inv
         ((_gS (_cO (_g D E))).hom x)=x :=
       _cG (fun g=>g x) (_gS (_cO (_g D E))).hom_inv_id
     rw [hx]
   rw [h];exact m
 let m₀:_R D E:=(Sum.inr (),fun _=>0)
 have qc:Module.Finite (_g D E) Γ(_p D E i,⊤) :=
   B7 k t (MvPolynomial.C (MvPolynomial.X m₀))
     (Q5 D E i) (R2 D E i m₀)
 let qh:_F D E i →ₗ[_g D E] Γ(_p D E i,⊤) :=
   { toFun:=Subtype.val
     map_add':=fun _ _=>rfl
     map_smul':=fun _ _=>rfl }
 have qe:Module.Finite (_g D E) (_F D E i):=Module.Finite.of_injective qh Subtype.val_injective
 have o:Algebra.FiniteType (_g D E) (_F D E i):=by
   obtain ⟨S,hS⟩:=Module.Finite.fg_top (R:=_g D E) (M:=_F D E i)
   refine ⟨⟨S,eq_top_iff.mpr fun x _=>?_⟩⟩
   have hx:x∈Submodule.span (_g D E) (S:Set (_F D E i)):=by rw [hS];trivial
   refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
   · intro s hs;exact Algebra.subset_adjoin hs
   · exact zero_mem _
   · intro u v _ _ hu hv;exact add_mem hu hv
   · intro b u _ hu;rw [Algebra.smul_def];exact mul_mem (_sB _ b) hu
 exact Algebra.FiniteType.trans j o
abbrev _N (i:Fin D.m):Scheme.{u}:=Spec (_cO (_F D E i))
instance _ap (i:Fin D.m):IsIntegral (_N D E i):=inferInstance
def z9 (i:Fin D.m) :
   _N D E i⟶Spec (_cO (_g D E)) :=
 Spec.map (_oH (_ah D E i))
def o5 (i:Fin D.m) :
   _N D E i⟶Spec (_cO k) :=
 Spec.map (_oH (r2 D E i))
lemma P7 (i:Fin D.m) :
   z9 D E i≫Spec.map (_oH (w8 D E))=o5 D E i:=by
 dsimp only [z9,o5,r2];rw [← _sMc];rfl
def _h (i:Fin D.m):_p D E i⟶_N D E i :=
 (_p D E i).toSpecΓ ≫
   Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ(_p D E i,⊤)) (_F D E i).subtype)
lemma r8 (i:Fin D.m) (c:_F D E i) :
   (_h D E i).appTop ((_gS (_cO (_F D E i))).inv c)=c.1:=by
 dsimp only [_h];rw [_sCT]
 have w:=ΓSpecIso_inv_naturality
   (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ(_p D E i,⊤)) (_F D E i).subtype)
 have h1:(Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
       (S:=Γ(_p D E i,⊤)) (_F D E i).subtype)).appTop
     ((_gS (_cO (_F D E i))).inv c) =
     (_gS Γ(_p D E i,⊤)).inv c.1 :=
   _cG (fun g=>g c) w.symm
 change (_p D E i).toSpecΓ.appTop
   ((Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ(_p D E i,⊤)) (_F D E i).subtype)).appTop _)=c.1
 rw [h1,Scheme.toSpecΓ_appTop];exact _cG (fun g=>g c.1) (_gS Γ(_p D E i,⊤)).inv_hom_id
lemma n8 (R:CommRingCat.{u}) :
   (Spec R).toSpecΓ≫Spec.map (_gS R).inv=𝟙 (Spec R):=by
 have:Mono (Spec R).isoSpec.hom:=inferInstance
 apply (_cM (Spec R).isoSpec.hom).mp;rw [_cI,← Scheme.isoSpec_hom_naturality ((Spec R).toSpecΓ≫Spec.map (_gS R).inv)]
 suffices h:((Spec R).toSpecΓ≫Spec.map (_gS R).inv).appTop=𝟙 _ by
   rw [h,Spec.map_id,_cC]
 rw [_sCT,Scheme.toSpecΓ_appTop];have w:=ΓSpecIso_inv_naturality (_gS R).inv
 have h1:(Spec.map (_gS R).inv).appTop=(_gS R).hom≫(_gS R).inv≫(_gS Γ(Spec R,⊤)).inv:=by
   rw [w,← _cA,Iso.hom_inv_id,_cI]
 rw [h1,← _cA (_gS R).hom,Iso.hom_inv_id,_cI,Iso.inv_hom_id]
lemma E5 (i:Fin D.m) :
   _h D E i≫z9 D E i=d9 D E i:=by
 dsimp only [_h,z9];rw [_cA,← _sMc]
 have w:_oH (_ah D E i) ≫
     CommRingCat.ofHom (R:=_cO (_F D E i))
       (S:=Γ(_p D E i,⊤)) (_F D E i).subtype =
     (_gS (_cO (_g D E))).inv≫(d9 D E i).appTop:=rfl
 rw [w,_sMc,← _cA,← Scheme.toSpecΓ_naturality (d9 D E i),
   _cA,n8,_cC]
lemma u1 (i:Fin D.m) :
   _h D E i≫o5 D E i=_D D E i≫G8 D E:=by
 rw [← P7 D E i,← _cA,E5 D E i];exact Z9 D E i
instance _ax (i:Fin D.m):IsProper (_h D E i):=by
 have:IsProper (_h D E i≫z9 D E i):=by
   rw [E5 D E i];exact W1 D E i
 have:_iS (z9 D E i):=IsSeparated.of_isAffineHom _
 exact IsProper.of_comp (_h D E i) (z9 D E i)
def ιU (i:Fin D.m):(D.U i).1.toScheme⟶_N D E i :=
 ((D.U i).1.toScheme).isoSpec.hom ≫
   Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i))
instance _af (i:Fin D.m):IsClosedImmersion (ιU D E i):=by
 dsimp only [ιU]
 have:IsClosedImmersion (Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i))) :=
   IsClosedImmersion.spec_of_surjective _ (Z6 D E i)
 exact _iCc _ _
lemma T0 (i:Fin D.m) (c:_F D E i) :
   (ιU D E i).appTop ((_gS (_cO (_F D E i))).inv c)=πA D E i c:=by
 dsimp only [ιU];rw [_sCT]
 have w:=ΓSpecIso_inv_naturality
   (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i))
 have h1:(Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
       (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i))).appTop
     ((_gS (_cO (_F D E i))).inv c) =
     (_gS Γ((D.U i).1.toScheme,⊤)).inv (πA D E i c) :=
   _cG (fun g=>g c) w.symm
 change ((D.U i).1.toScheme).isoSpec.hom.appTop
   ((Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
     (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i))).appTop _)=πA D E i c
 rw [h1]
 change ((D.U i).1.toScheme).toSpecΓ.appTop
   ((_gS Γ((D.U i).1.toScheme,⊤)).inv (πA D E i c))=πA D E i c
 rw [Scheme.toSpecΓ_appTop];exact _cG (fun g=>g (πA D E i c)) (_gS Γ((D.U i).1.toScheme,⊤)).inv_hom_id
lemma W0 (i:Fin D.m) :
   ιU D E i≫o5 D E i=(D.U i).1.ι≫f:=by
 have h1:ιU D E i≫z9 D E i=Z5 D E i:=by
   dsimp only [ιU,z9];rw [_cA,← _sMc]
   have w:_oH (_ah D E i) ≫
       CommRingCat.ofHom (R:=_cO (_F D E i))
         (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i) =
       (_gS (_cO (_g D E))).inv≫(Z5 D E i).appTop :=
     CommRingCat.hom_ext (RingHom.ext fun b=>U8 D E i b)
   rw [w,_sMc,← _cA];change ((D.U i).1.toScheme).toSpecΓ≫Spec.map (Z5 D E i).appTop≫Spec.map (_gS (_cO (_g D E))).inv=Z5 D E i;rw [← _cA,← Scheme.toSpecΓ_naturality (Z5 D E i),_cA,n8,_cC]
 rw [← P7 D E i,← _cA,h1];dsimp only [Z5,w8];rw [_cA,← _sMc]
 have w:_oH (MvPolynomial.C.comp (n5 D E)) ≫
     _oH (MvPolynomial.map (σ:=Fin D.n) (_v D E)) =
     _oH (MvPolynomial.C:k →+* _mP (Fin D.n) k):=by
   ext c;simp [n5,_v]
 rw [w];exact D.he_comp i
lemma _I (i:Fin D.m) :
   _n D E i≫_h D E i=_r D i≫ιU D E i:=by
 dsimp only [_h,ιU]
 change _n D E i≫(_p D E i).toSpecΓ ≫
     Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
       (S:=Γ(_p D E i,⊤)) (_F D E i).subtype) =
   _r D i≫((D.U i).1.toScheme).toSpecΓ ≫
     Spec.map (CommRingCat.ofHom (R:=_cO (_F D E i))
       (S:=Γ((D.U i).1.toScheme,⊤)) (πA D E i))
 rw [← _cA (_n D E i),Scheme.toSpecΓ_naturality (_n D E i),
   _cA,← _sMc,← _cA (_r D i),
   Scheme.toSpecΓ_naturality (_r D i),_cA,← _sMc]
 congr 2;ext c;exact (x5 _ _ (c5 D i) c).symm
lemma W7 (i:Fin D.m) :
   CompactSpace (_p D E i)∧QuasiSeparatedSpace (_p D E i):=by
 have:_qC (d9 D E i):=inferInstance
 have:QuasiSeparated (d9 D E i):=inferInstance
 exact ⟨QuasiCompact.compactSpace_of_compactSpace (d9 D E i),quasiSeparatedSpace_of_quasiSeparated (d9 D E i)⟩
omit [_qC f] in
lemma Q4 (i:Fin D.m) :
   CompactSpace (_H D i)∧QuasiSeparatedSpace (_H D i):=by
 have:IsProper (qZ D ∣_ (D.U i).1):=of_isPullback (_pMR (qZ D) (D.U i).1).flip inferInstance
 have:IsProper (_r D i):=by
   dsimp only [_r];exact comp_mem _ _ _ inferInstance inferInstance
 have:_qC (_r D i):=inferInstance
 have:QuasiSeparated (_r D i):=inferInstance
 exact ⟨QuasiCompact.compactSpace_of_compactSpace (_r D i),quasiSeparatedSpace_of_quasiSeparated (_r D i)⟩
lemma c9 (i:Fin D.m) (c:_F D E i) :
   _h D E i ⁻¹ᵁ PrimeSpectrum.basicOpen c=(_p D E i).basicOpen c.1:=by
 rw [← basicOpen_eq_of_affine (R:=_cO (_F D E i)) c,preimage_basicOpen_top,r8 D E i c]
lemma C6 (i:Fin D.m) (c:_F D E i) :
   ιU D E i ⁻¹ᵁ PrimeSpectrum.basicOpen c=((D.U i).1.toScheme).basicOpen (πA D E i c):=by
 rw [← basicOpen_eq_of_affine (R:=_cO (_F D E i)) c,preimage_basicOpen_top,T0 D E i c]
lemma n4 {C:CommRingCat.{u}} (g:C) :
   let alg:C →+* Γ(Spec C,PrimeSpectrum.basicOpen g):=((_gS C).inv≫(Spec C).presheaf.map (_hO le_top).op).hom
   @IsLocalization.Away C _ g Γ(Spec C,PrimeSpectrum.basicOpen g) _ alg.toAlgebra:=by
 intro alg
 let:Algebra C Γ(Spec C,PrimeSpectrum.basicOpen g):=alg.toAlgebra
 let gΓ:Γ(Spec C,⊤):=(_gS C).inv g
 have:_lAw gΓ Γ(Spec C,(Spec C).basicOpen gΓ):=(isAffineOpen_top (Spec C)).isLocalization_basicOpen gΓ
 have hU:(Spec C).basicOpen gΓ=PrimeSpectrum.basicOpen g:=basicOpen_eq_of_affine g
 let eR:Γ(Spec C,⊤) ≃+* C:=RingEquiv.ofBijective (_gS C).hom.hom
   ((_iB _).mp inferInstance)
 let eS:Γ(Spec C,(Spec C).basicOpen gΓ) ≃+* Γ(Spec C,PrimeSpectrum.basicOpen g) :=
   RingEquiv.ofBijective ((Spec C).presheaf.map (_eH hU.symm).op).hom
     ((_iB _).mp
       (((Spec C).presheaf.mapIso (eqToIso hU.symm).op).isIso_hom))
 have z:eR gΓ=g:=_cG (fun f=>f g) (_gS C).inv_hom_id
 have w : @IsLocalization.Away C _ (eR gΓ) Γ(Spec C,PrimeSpectrum.basicOpen g) _ alg.toAlgebra:=by
   refine c0 gΓ eR eS fun x=>?_
   have hx:(_gS C).inv ((_gS C).hom x)=x :=
     _cG (fun f=>f x) (_gS C).hom_inv_id
   change (Spec C).presheaf.map (_eH hU.symm).op ((Spec C).presheaf.map (_hO le_top).op x)=(Spec C).presheaf.map (_hO le_top).op ((_gS C).inv ((_gS C).hom x));rw [hx]
   have hm:(Spec C).presheaf.map (_hO le_top:(Spec C).basicOpen gΓ⟶⊤).op≫(Spec C).presheaf.map (_eH hU.symm).op=(Spec C).presheaf.map (_hO le_top:PrimeSpectrum.basicOpen g⟶⊤).op:=by
     rw [← _fC];congr 1
   exact _cG (fun f=>f x) hm
 rwa [z] at w
lemma c6 {S:Scheme.{u}}
   (hc:IsCompact (⊤ : S.Opens).carrier) (hqs:IsQuasiSeparated (⊤ : S.Opens).carrier)
   (s:Γ(S,⊤)) {V:S.Opens} (hV:V=S.basicOpen s) :
   let alg:Γ(S,⊤) →+* Γ(S,V):=(S.presheaf.map (_hO le_top:V⟶⊤).op).hom
   @IsLocalization.Away Γ(S,⊤) _ s Γ(S,V) _ alg.toAlgebra:=by
 intro alg
 let:Algebra Γ(S,⊤) Γ(S,V):=alg.toAlgebra
 have:_lAw s Γ(S,S.basicOpen s):=isLocalization_basicOpen_of_qcqs hc hqs s
 let eS:Γ(S,S.basicOpen s) ≃+* Γ(S,V) :=
   RingEquiv.ofBijective (S.presheaf.map (_eH hV).op).hom
     ((_iB _).mp
       ((S.presheaf.mapIso (eqToIso hV).op).isIso_hom))
 refine c0 s (RingEquiv.refl _) eS fun x=>?_
 have hm:S.presheaf.map (_hO le_top:S.basicOpen s⟶⊤).op≫S.presheaf.map (_eH hV).op=S.presheaf.map (_hO le_top:V⟶⊤).op:=by
   rw [← _fC];congr 1
 exact _cG (fun f=>f x) hm
lemma k4 (i:Fin D.m) (m:_R D E) :
   IsIso (_h D E i ∣_ PrimeSpectrum.basicOpen (t8 D E i m)):=by
 let h:=t8 D E i m;let Dh:(_N D E i).Opens:=PrimeSpectrum.basicOpen h
 have p:_h D E i ⁻¹ᵁ Dh=d9 D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.C (MvPolynomial.X m):_g D E):=by
   rw [c9 D E i h,I1,← basicOpen_eq_of_affine (R:=_cO (_g D E)) (MvPolynomial.C (MvPolynomial.X m)),preimage_basicOpen_top];rfl
 have qd:IsAffineOpen (_h D E i ⁻¹ᵁ Dh):=by
   rw [p];exact y6 D E i m
 have:IsAffine (_h D E i ⁻¹ᵁ Dh).toScheme:=qd
 have:IsAffine Dh.toScheme:=(isAffineOpen_top (_N D E i)).basicOpen _ |> fun hA=>by
   have hEq:(_N D E i).basicOpen ((_gS (_cO (_F D E i))).inv h)=Dh:=basicOpen_eq_of_affine (R:=_cO (_F D E i)) h;rw [← hEq];exact hA
 apply y4
 have qa:Dh.ι.app Dh≫Dh.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self Dh).symm).op=Dh.topIso.inv:=by
   change (_N D E i).presheaf.map _≫(_N D E i).presheaf.map _=(_N D E i).presheaf.map _
   exact ((_N D E i).presheaf.map_comp _ _).symm.trans
     (_cG (_N D E i).presheaf.map (_sEl _ _))
 have f:(_h D E i ⁻¹ᵁ Dh).ι.app (_h D E i ⁻¹ᵁ Dh) ≫
     (_h D E i ⁻¹ᵁ Dh).toScheme.presheaf.map
       (_eH (Scheme.Opens.ι_preimage_self (_h D E i ⁻¹ᵁ Dh)).symm).op =
     (_h D E i ⁻¹ᵁ Dh).topIso.inv:=by
   change (_p D E i).presheaf.map _≫(_p D E i).presheaf.map _=(_p D E i).presheaf.map _
   exact ((_p D E i).presheaf.map_comp _ _).symm.trans
     (_cG (_p D E i).presheaf.map (_sEl _ _))
 have w:(_h D E i ∣_ Dh) ⁻¹ᵁ (Dh.ι ⁻¹ᵁ Dh)=⊤:=by
   ext e;refine ⟨fun _=>trivial,fun _=>?_⟩;change Dh.ι ((_h D E i ∣_ Dh) e)∈Dh
   have qi:Dh.ι ((_h D E i ∣_ Dh) e)=_h D E i ((_h D E i ⁻¹ᵁ Dh).ι e) :=
     _cG (fun g:_⟶_N D E i=>g e) (_mR (_h D E i) Dh)
   rw [qi];exact e.2
 have j:Dh.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self Dh).symm).op≫(_h D E i ∣_ Dh).appTop =
     (_h D E i ∣_ Dh).app (Dh.ι ⁻¹ᵁ Dh)≫(_h D E i ⁻¹ᵁ Dh).toScheme.presheaf.map (_eH w.symm).op:=by
   have:=(_h D E i ∣_ Dh).naturality (_eH (Scheme.Opens.ι_preimage_self Dh).symm).op
   exact this.trans (by congr 2)
 have v:(_h D E i ⁻¹ᵁ Dh).ι ⁻¹ᵁ (_h D E i ⁻¹ᵁ Dh)=(_h D E i ∣_ Dh) ⁻¹ᵁ (Dh.ι ⁻¹ᵁ Dh):=by
   rw [Scheme.Opens.ι_preimage_self,w]
 have qb:=_X (_h D E i ∣_ Dh) Dh.ι
   (_h D E i ⁻¹ᵁ Dh).ι (_h D E i) (_mR (_h D E i) Dh) Dh v
 have qh:Dh.topIso.inv≫(_h D E i ∣_ Dh).appTop=(_h D E i).app Dh≫(_h D E i ⁻¹ᵁ Dh).topIso.inv:=by
   rw [← qa,_cA,j]
   have qf:(_eH w.symm).op=(_eH v).op≫(_eH (Scheme.Opens.ι_preimage_self (_h D E i ⁻¹ᵁ Dh)).symm).op :=
     _sEl _ _
   rw [qf,_fC,← _cA ((_h D E i ∣_ Dh).app _),← _cA (Dh.ι.app _),qb,_cA,f]
 have u:Function.Bijective ((_h D E i).app Dh).hom:=by
   have ⟨_,_⟩:=W7 D E i
   let qc:_F D E i →+* Γ(_N D E i,Dh) :=
     ((_gS (_cO (_F D E i))).inv≫(_N D E i).presheaf.map (_hO le_top:Dh⟶⊤).op).hom
   let o:Γ(_p D E i,⊤) →+* Γ(_p D E i,_h D E i ⁻¹ᵁ Dh):=((_p D E i).presheaf.map (_hO le_top:_h D E i ⁻¹ᵁ Dh⟶⊤).op).hom
   let:Algebra (_F D E i) Γ(_N D E i,Dh):=qc.toAlgebra
   let:Algebra Γ(_p D E i,⊤) Γ(_p D E i,_h D E i ⁻¹ᵁ Dh):=o.toAlgebra
   have:_lAw h Γ(_N D E i,Dh):=n4 (C:=_cO (_F D E i)) h
   have:_lAw h.1 Γ(_p D E i,_h D E i ⁻¹ᵁ Dh) :=
     c6 isCompact_univ isQuasiSeparated_univ h.1
       (c9 D E i h)
   refine J6 (_F D E i) h (W4 D E i m)
     ((_h D E i).app Dh).hom fun c=>?_
   have qg:=(_h D E i).naturality (_hO le_top:Dh⟶⊤).op
   have h1:=_cG (fun g=>g ((_gS (_cO (_F D E i))).inv c))
     qg
   change ((_h D E i).app Dh) (qc c)=o ((_h D E i).appTop ((_gS (_cO (_F D E i))).inv c)) at h1;change ((_h D E i).app Dh) (qc c)=o c.1;rw [h1,r8 D E i c]
 have t:=(_iB Dh.topIso.inv).mp inferInstance;have qe:=(_iB (_h D E i ⁻¹ᵁ Dh).topIso.inv).mp inferInstance
 have z:Function.Bijective (Dh.topIso.inv≫(_h D E i ∣_ Dh).appTop).hom:=by
   rw [qh];exact qe.comp u
 refine ⟨fun a b hab=>?_,fun y=>?_⟩
 · obtain ⟨a',rfl⟩:=t.2 a
   obtain ⟨b',rfl⟩:=t.2 b
   exact _cG Dh.topIso.inv (z.1 hab)
 · obtain ⟨x,hx⟩:=z.2 y
   exact ⟨Dh.topIso.inv x,hx⟩
lemma k6 (i:Fin D.m):Function.Surjective (_h D E i):=by
 have m:IsClosed (Set.range (_h D E i)):=by
   have h:=(Scheme.Hom.isClosedMap (_h D E i)) Set.univ isClosed_univ;simpa [Set.image_univ] using h
 let m₀:_R D E:=(Sum.inr (),fun _=>0);let h:=t8 D E i m₀;let Dh:(_N D E i).Opens:=PrimeSpectrum.basicOpen h;have p:h≠0:=fun h0=>Q5 D E i (_cG Subtype.val h0)
 have v:(Dh:Set (_N D E i))⊆Set.range (_h D E i):=by
   intro y hy
   have:IsIso (_h D E i ∣_ Dh):=k4 D E i m₀
   let e:=(inv (_h D E i ∣_ Dh)) ⟨y,hy⟩
   refine ⟨(_h D E i ⁻¹ᵁ Dh).ι e,?_⟩
   have f:_h D E i ((_h D E i ⁻¹ᵁ Dh).ι e)=Dh.ι ((_h D E i ∣_ Dh) e):=(_cG (fun g:_⟶_N D E i=>g e) (_mR (_h D E i) Dh)).symm;rw [f]
   have he:(_h D E i ∣_ Dh) e=⟨y,hy⟩ :=
     _cG (fun g:Dh.toScheme⟶Dh.toScheme=>g ⟨y,hy⟩) (_iH (_h D E i ∣_ Dh))
   rw [he];rfl
 have w:(Dh:Set (_N D E i)).Nonempty:=⟨⟨⊥,Ideal.isPrime_bot⟩,by change h ∉ (⊥ : Ideal (_F D E i));rwa [Ideal.mem_bot]⟩
 have u:Dense (Dh:Set (_N D E i)):=by
   intro y;rw [mem_closure_iff];intro U hU hyU
   have hpre:=(IrreducibleSpace.isIrreducible_univ (_N D E i)).isPreirreducible U Dh hU Dh.isOpen
     ⟨y,Set.mem_univ _,hyU⟩ (by rcases w with ⟨z,hz⟩;exact ⟨z,Set.mem_univ _,hz⟩)
   rcases hpre with ⟨z,_,o,j⟩
   exact ⟨z,o,j⟩
 have t:(Set.univ:Set (_N D E i))⊆Set.range (_h D E i):=by
   rw [← u.closure_eq];exact m.closure_subset_iff.mpr v
 intro y;exact t (Set.mem_univ y)
lemma f7 (i:Fin D.m) :
   (∀ y:_N D E i,y ∉ Set.range (ιU D E i)↔∃ m:_R D E,y∈(PrimeSpectrum.basicOpen (t8 D E i m):(_N D E i).Opens)) ∧
   _h D E i ⁻¹' Set.range (ιU D E i)=Set.range (_n D E i):=by
 have w:∀ (m:_R D E) (y:_N D E i),y∈(PrimeSpectrum.basicOpen (t8 D E i m):(_N D E i).Opens)→y ∉ Set.range (ιU D E i):=by
   rintro m _ hy ⟨u,rfl⟩;have hu:u∈ιU D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (t8 D E i m):=hy;rw [C6 D E i (t8 D E i m),V0 D E i m,Scheme.basicOpen_zero _ ⊤] at hu;exact hu
 have v:_h D E i ⁻¹' Set.range (ιU D E i)=Set.range (_n D E i):=by
   ext e;constructor
   · intro he
     rw [m3 D E i,Set.mem_iInter];intro m;rw [Scheme.zeroLocus_singleton];intro hmem
     have hy:_h D E i e∈(PrimeSpectrum.basicOpen (t8 D E i m):(_N D E i).Opens):=by
       change e∈_h D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (t8 D E i m);rw [c9 D E i (t8 D E i m),I1];exact hmem
     exact w m (_h D E i e) hy he
   · rintro ⟨z,rfl⟩
     refine ⟨_r D i z,?_⟩
     exact (_cG (fun g:_H D i⟶_N D E i=>g z)
       (_I D E i)).symm
 refine ⟨fun y=>?_,v⟩
 constructor
 · intro hy
   by_contra hnone
   push Not at hnone
   obtain ⟨e,rfl⟩:=k6 D E i y
   have t:e∈Set.range (_n D E i):=by
     rw [m3 D E i,Set.mem_iInter];intro m;rw [Scheme.zeroLocus_singleton];intro hmem;apply hnone m;change e∈_h D E i ⁻¹ᵁ PrimeSpectrum.basicOpen (t8 D E i m);rw [c9 D E i (t8 D E i m),I1];exact hmem
   rw [← v] at t;exact hy t
 · rintro ⟨m,hm⟩
   exact w m y hm
lemma D5 (i:Fin D.m) (W:(_N D E i).Opens) :
   _fJ ((_h D E i).app W).hom ∧
     ∀ r:Γ(_p D E i,_h D E i ⁻¹ᵁ W),
       (∃ c:Γ(_N D E i,W),(_h D E i).app W c=r) ↔
         (∃ a:Γ((D.U i).1.toScheme,ιU D E i ⁻¹ᵁ W),
           (_H D i).presheaf.map (_eH (_Z
             (_n D E i) (_h D E i) (_r D i) (ιU D E i)
             (_I D E i) W)).op
             ((_n D E i).app (_h D E i ⁻¹ᵁ W) r) =
             (_r D i).app (ιU D E i ⁻¹ᵁ W) a):=by
 have u:∀ g:_F D E i,
     _fJ ((_h D E i).app (PrimeSpectrum.basicOpen g)).hom ∧
     ∀ r:Γ(_p D E i,_h D E i ⁻¹ᵁ PrimeSpectrum.basicOpen g),
       (∃ c:Γ(_N D E i,PrimeSpectrum.basicOpen g),(_h D E i).app (PrimeSpectrum.basicOpen g) c=r) ↔
         (∃ a:Γ((D.U i).1.toScheme,ιU D E i ⁻¹ᵁ PrimeSpectrum.basicOpen g),
           (_H D i).presheaf.map (_eH (_Z
             (_n D E i) (_h D E i) (_r D i) (ιU D E i)
             (_I D E i) (PrimeSpectrum.basicOpen g))).op
             ((_n D E i).app (_h D E i ⁻¹ᵁ PrimeSpectrum.basicOpen g) r) =
             (_r D i).app (ιU D E i ⁻¹ᵁ PrimeSpectrum.basicOpen g) a):=by
   intro g;let Dg:(_N D E i).Opens:=PrimeSpectrum.basicOpen g
   have ⟨_,_⟩:=W7 D E i
   have ⟨_,_⟩:=Q4 D i
   have z:_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)=_n D E i ⁻¹ᵁ (_h D E i ⁻¹ᵁ Dg) :=
     _Z (_n D E i) (_h D E i) (_r D i) (ιU D E i)
       (_I D E i) Dg
   have w:_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)=(_H D i).basicOpen ((_n D E i).appTop g.1):=by
     rw [z,c9 D E i g,preimage_basicOpen_top]
   let t:_F D E i →+* Γ(_N D E i,Dg) :=
     ((_gS (_cO (_F D E i))).inv≫(_N D E i).presheaf.map (_hO le_top:Dg⟶⊤).op).hom
   let y:Γ(_p D E i,⊤) →+* Γ(_p D E i,_h D E i ⁻¹ᵁ Dg):=((_p D E i).presheaf.map (_hO le_top:_h D E i ⁻¹ᵁ Dg⟶⊤).op).hom;let j:Γ((D.U i).1.toScheme,⊤) →+* Γ((D.U i).1.toScheme,ιU D E i ⁻¹ᵁ Dg):=(((D.U i).1.toScheme).presheaf.map (_hO le_top:ιU D E i ⁻¹ᵁ Dg⟶⊤).op).hom;let o:Γ(_H D i,⊤) →+* Γ(_H D i,_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)):=((_H D i).presheaf.map (_hO le_top:_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)⟶⊤).op).hom
   let:Algebra (_F D E i) Γ(_N D E i,Dg):=t.toAlgebra
   let:Algebra Γ(_p D E i,⊤) Γ(_p D E i,_h D E i ⁻¹ᵁ Dg):=y.toAlgebra
   let:Algebra Γ((D.U i).1.toScheme,⊤) Γ((D.U i).1.toScheme,ιU D E i ⁻¹ᵁ Dg):=j.toAlgebra
   let:Algebra Γ(_H D i,⊤) Γ(_H D i,_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)):=o.toAlgebra
   have:_lAw g Γ(_N D E i,Dg):=n4 (C:=_cO (_F D E i)) g
   have:_lAw g.1 Γ(_p D E i,_h D E i ⁻¹ᵁ Dg) :=
     c6 isCompact_univ isQuasiSeparated_univ g.1
       (c9 D E i g)
   have:_lAw (πA D E i g) Γ((D.U i).1.toScheme,ιU D E i ⁻¹ᵁ Dg) :=
     c6 isCompact_univ isQuasiSeparated_univ (πA D E i g)
       (C6 D E i g)
   have:_lAw ((_n D E i).appTop g.1)
       Γ(_H D i,_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)) :=
     c6 isCompact_univ isQuasiSeparated_univ
       ((_n D E i).appTop g.1) w
   let resg:Γ(_p D E i,_h D E i ⁻¹ᵁ Dg) →+* Γ(_H D i,_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)) :=
     ((_n D E i).app (_h D E i ⁻¹ᵁ Dg)≫(_H D i).presheaf.map (_eH z).op).hom
   refine G1 (_n D E i).appTop.hom (_r D i).appTop.hom
     (c5 D i) g ((_h D E i).app Dg).hom resg
     ((_r D i).app (ιU D E i ⁻¹ᵁ Dg)).hom ?_ ?_ ?_
   · intro c
     have v:=(_h D E i).naturality (_hO le_top:Dg⟶⊤).op
     have h1:=_cG (fun f=>f ((_gS (_cO (_F D E i))).inv c))
       v
     change ((_h D E i).app Dg) (t c)=y ((_h D E i).appTop ((_gS (_cO (_F D E i))).inv c)) at h1;change ((_h D E i).app Dg) (t c)=y c.1;rw [h1,r8 D E i c]
   · intro r
     have v:=(_n D E i).naturality (_hO le_top:_h D E i ⁻¹ᵁ Dg⟶⊤).op
     have p:(_p D E i).presheaf.map (_hO le_top:_h D E i ⁻¹ᵁ Dg⟶⊤).op≫(_n D E i).app (_h D E i ⁻¹ᵁ Dg)≫(_H D i).presheaf.map (_eH z).op=(_n D E i).appTop≫(_H D i).presheaf.map (_hO le_top:_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Dg)⟶⊤).op:=by
       rw [← _cA,v,_cA,← _fC];change (_n D E i).app ⊤≫_=(_n D E i).app ⊤≫_;congr 2
     exact _cG (fun f=>f r) p
   · intro a
     have v:=(_r D i).naturality (_hO le_top:ιU D E i ⁻¹ᵁ Dg⟶⊤).op;exact _cG (fun f=>f a) v
 exact J8 (_h D E i) (ιU D E i) (_n D E i) (_r D i)
   (_I D E i) (fun g=>(u g).1) (fun g=>(u g).2) W
end ChartContraction
end N6
namespace N7
open N0 N1 N2 N3 N4 N5 N6
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
section SchemeGluingHelpers
lemma J4 {A B:Scheme.{u}} (f:A⟶B) (U:B.Opens) :
   U.topIso.inv≫(f ∣_ U).appTop=f.app U≫(f ⁻¹ᵁ U).topIso.inv:=by
 have v:U.ι.app U≫U.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self U).symm).op=U.topIso.inv:=by
   change B.presheaf.map _≫B.presheaf.map _=B.presheaf.map _;exact (B.presheaf.map_comp _ _).symm.trans (_cG B.presheaf.map (_sEl _ _))
 have t:(f ⁻¹ᵁ U).ι.app (f ⁻¹ᵁ U)≫(f ⁻¹ᵁ U).toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self (f ⁻¹ᵁ U)).symm).op=(f ⁻¹ᵁ U).topIso.inv:=by
   change A.presheaf.map _≫A.presheaf.map _=A.presheaf.map _;exact (A.presheaf.map_comp _ _).symm.trans (_cG A.presheaf.map (_sEl _ _))
 have w:(f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U)=⊤:=by
   ext a;refine ⟨fun _=>trivial,fun _=>?_⟩;change U.ι ((f ∣_ U) a)∈U
   have j:U.ι ((f ∣_ U) a)=f ((f ⁻¹ᵁ U).ι a) :=
     _cG (fun g:_⟶B=>g a) (_mR f U)
   rw [j];exact a.2
 have o:U.toScheme.presheaf.map (_eH (Scheme.Opens.ι_preimage_self U).symm).op≫(f ∣_ U).appTop=(f ∣_ U).app (U.ι ⁻¹ᵁ U)≫(f ⁻¹ᵁ U).toScheme.presheaf.map (_eH w.symm).op:=by
   have:=(f ∣_ U).naturality (_eH (Scheme.Opens.ι_preimage_self U).symm).op
   exact this.trans (by congr 2)
 have z:(f ⁻¹ᵁ U).ι ⁻¹ᵁ (f ⁻¹ᵁ U)=(f ∣_ U) ⁻¹ᵁ (U.ι ⁻¹ᵁ U):=by
   rw [Scheme.Opens.ι_preimage_self,w]
 have y:=_X (f ∣_ U) U.ι (f ⁻¹ᵁ U).ι f
   (_mR f U) U z
 rw [← v,_cA,o]
 have p:(_eH w.symm).op=(_eH z).op≫(_eH (Scheme.Opens.ι_preimage_self (f ⁻¹ᵁ U)).symm).op :=
   _sEl _ _
 rw [p,_fC,← _cA ((f ∣_ U).app _),← _cA (U.ι.app _),y,_cA,t]
lemma _P {S:Scheme.{u}} {U V W:S.Opens} (h₁:V=U) (h₂:W=V)
   (x:Γ(S,U)) :
   S.presheaf.map (_eH h₂).op (S.presheaf.map (_eH h₁).op x)=S.presheaf.map (_eH (h₂.trans h₁)).op x :=
 _cG (fun g=>g x) (S.presheaf.map_comp (_eH h₁).op (_eH h₂).op).symm
lemma l9 {S:Scheme.{u}} {U V:S.Opens} (h:V=U) (x:Γ(S,U)) :
   S.presheaf.map (_eH h.symm).op (S.presheaf.map (_eH h).op x)=x:=by
 rw [_P];simp
lemma _J {A B:Scheme.{u}} (e:A⟶B) [_iO e]
   {W:B.Opens} (hW:W ≤ e.opensRange):IsIso (e.app W):=by
 have:_iO (e ∣_ W):=of_isPullback (_pMR e W).flip inferInstance
 have z:IsIso (e ∣_ W):=b1 (e ∣_ W) fun y=>by
   obtain ⟨a,ha⟩:=hW y.2
   have t:a∈e ⁻¹ᵁ W:=by change e a∈W;rw [ha];exact y.2
   let a':(e ⁻¹ᵁ W).toScheme:=⟨a,t⟩
   refine ⟨a',_sE ?_⟩
   have p:W.ι ((e ∣_ W) a')=e a :=
     _cG (fun g:(e ⁻¹ᵁ W).toScheme⟶B=>g a') (_mR e W)
   exact p.trans ha
 have w:IsIso (e ∣_ W).appTop :=
   ⟨⟨(inv (e ∣_ W)).appTop,by rw [← _sCT,_iH,Scheme.Hom.id_appTop],by rw [← _sCT,_hI,Scheme.Hom.id_appTop]⟩⟩
 have v:=J4 e W
 have heq:e.app W=W.topIso.inv≫(e ∣_ W).appTop≫(e ⁻¹ᵁ W).topIso.hom:=by
   rw [← _cA,v,_cA,Iso.inv_hom_id,_cC]
 rw [heq];infer_instance
lemma R9 {R S:CommRingCat.{u}} (φ:R⟶S) [IsIso φ] :
   IsLocalHom φ.hom:=by
 constructor;intro a ha
 have w:=(_iB φ).mp inferInstance
 rcases ha with ⟨u,hu⟩
 obtain ⟨b,hb⟩:=w.2 (u⁻¹:Sˣ).val
 have hab:a*b=1:=w.1 (by rw [map_mul,map_one,← hu,hb,Units.mul_inv]);exact isUnit_iff_exists_inv.mpr ⟨b,hab⟩
lemma b8 {S:Scheme.{u}} (U:S.Opens) (x:U.toScheme):U.ι x=x.1:=rfl
lemma _8 {S T U:Scheme.{u}} (f:S⟶T) (g:T⟶U) (x:S) :
   (f≫g) x=g (f x):=rfl
lemma c4 {S:Scheme.{u}} (U:S.Opens) (W:U.toScheme.Opens) (x:S) :
   x∈U.ι ''ᵁ W↔∃ y:U.toScheme,y∈W∧y.1=x:=by
 constructor
 · rintro ⟨y,hy,rfl⟩;exact ⟨y,hy,(b8 U y).symm⟩
 · rintro ⟨y,hy,rfl⟩;exact ⟨y,hy,b8 U y⟩
lemma C3 {S T:Scheme.{u}} (p:T⟶S)
   {O1:S.Opens} {S2:Scheme.{u}} {O2:S2.Opens}
   (t:O1→O2) (U:Set O2) (e:T) :
   e∈p ⁻¹' (Subtype.val '' (t ⁻¹' U)) ↔
   ∃ y:O1,t y∈U∧y.1=p e:=Iff.rfl
lemma a5 {S T U:Scheme.{u}} (f:S⟶T) [_iO f]
   (p:S⟶U) (W:U.Opens) (x:T) :
   x∈f ''ᵁ (p ⁻¹ᵁ W)↔∃ e:S,p e∈W∧f e=x:=Iff.rfl
lemma B1 {S T:Scheme.{u}} (f:S⟶T) (W:T.Opens) (x:S) :
   x∈f ⁻¹ᵁ W↔f x∈W:=Iff.rfl
lemma a0 {S T:Scheme.{u}} (f:S⟶T) (W:T.Opens) (x:S) :
   x∈(f ⁻¹ᵁ W:Set S)↔f x∈W:=Iff.rfl
lemma Q8 {S T:Scheme.{u}} {O1:S.Opens} {O2:T.Opens}
   (t:O1→O2) (ht:Continuous t) (W:O2.toScheme.Opens) (y:O1.toScheme) :
   y∈(Opens.map (TopCat.ofHom (X:=O1.toScheme.toTopCat) (Y:=O2.toScheme.toTopCat) ⟨t,ht⟩)).obj W↔t y∈W:=Iff.rfl
lemma k2 {S:Scheme.{u}} {O:S.Opens} {x y:O.toScheme} :
   x=y↔x.1=y.1 :=
 ⟨_cG Subtype.val,_sE⟩
lemma M7 {S:Scheme.{u}} (U:S.Opens) {W₁ W₂:U.toScheme.Opens}
   (h:W₁ ≤ W₂):U.ι ''ᵁ W₁ ≤ U.ι ''ᵁ W₂:=by
 rintro _ ⟨x,hx,rfl⟩;exact ⟨x,h hx,rfl⟩
lemma F1 {S T U:Scheme.{u}} (f:S⟶T) [_iO f]
   (p:S⟶U) {W₁ W₂:U.Opens} (h:W₁ ≤ W₂) :
   f ''ᵁ (p ⁻¹ᵁ W₁) ≤ f ''ᵁ (p ⁻¹ᵁ W₂):=by
 rintro _ ⟨x,hx,rfl⟩;exact ⟨x,h hx,rfl⟩
lemma Y8 {X Y:TopCat.{u}} (f:X⟶Y) {W₁ W₂:Opens Y}
   (h:W₁ ≤ W₂):(Opens.map f).obj W₁ ≤ (Opens.map f).obj W₂ :=
 leOfHom ((Opens.map f).map (_hO h))
lemma J3 {S:Scheme.{u}} (U:S.Opens)
   {W₁ W₂:U.toScheme.Opens} (h:W₁=W₂) (hle:U.ι ''ᵁ W₂ ≤ U.ι ''ᵁ W₁) :
   U.toScheme.presheaf.map (_eH h.symm).op=S.presheaf.map (_hO hle).op:=by
 subst h;simp;rfl
lemma V4 {S:Scheme.{u}} (U:S.Opens) (W:U.toScheme.Opens)
   (hpre:U.ι ⁻¹ᵁ (U.ι ''ᵁ W)=W) :
   U.ι.app (U.ι ''ᵁ W)=U.toScheme.presheaf.map (_eH hpre).op:=by
 change S.presheaf.map _=S.presheaf.map _;congr 1
lemma j1 {S:Scheme.{u}} {U:S.Opens} (h:U=U) (x:Γ(S,U)) :
   S.presheaf.map (_eH h).op x=x:=by
 simp
lemma v7 {E' Y' V:Scheme.{u}}
   {EO:E'.Opens} {YO:Y'.Opens}
   (p':E'⟶Y') (pO:EO.toScheme⟶YO.toScheme) (_D:E'⟶V)
   (hp:pO≫YO.ι=EO.ι≫p')
   {W:YO.toScheme.Opens} {WV:V.Opens}
   (hW':YO.ι ⁻¹ᵁ (YO.ι ''ᵁ W)=W)
   (hpreE:_D ⁻¹ᵁ WV=p' ⁻¹ᵁ (YO.ι ''ᵁ W))
   (hWV:(EO.ι≫_D) ⁻¹ᵁ WV=pO ⁻¹ᵁ W)
   (s:Γ(YO.toScheme,W)) (v:Γ(V,WV))
   (hev:_D.app WV v=E'.presheaf.map (_eH hpreE).op (p'.app (YO.ι ''ᵁ W) s)) :
   pO.app W s=EO.toScheme.presheaf.map (_eH hWV.symm).op ((EO.ι≫_D).app WV v):=by
 have z:EO.ι ⁻¹ᵁ (p' ⁻¹ᵁ (YO.ι ''ᵁ W))=pO ⁻¹ᵁ (YO.ι ⁻¹ᵁ (YO.ι ''ᵁ W)):=by
   change (EO.ι≫p') ⁻¹ᵁ (YO.ι ''ᵁ W)=(pO≫YO.ι) ⁻¹ᵁ (YO.ι ''ᵁ W);rw [hp]
 have w:=_X pO YO.ι EO.ι p' hp (YO.ι ''ᵁ W) z;have h1:=_cG (fun g=>g s) w
 change EO.toScheme.presheaf.map (_eH z).op
     (pO.app (YO.ι ⁻¹ᵁ (YO.ι ''ᵁ W)) (YO.ι.app (YO.ι ''ᵁ W) s)) =
   EO.ι.app (p' ⁻¹ᵁ (YO.ι ''ᵁ W)) (p'.app (YO.ι ''ᵁ W) s) at h1
 rw [_sC EO.ι _D]
 change _=EO.toScheme.presheaf.map (_eH hWV.symm).op
   (EO.ι.app (_D ⁻¹ᵁ WV) (_D.app WV v))
 rw [hev];have h2:=_cG (fun g=>g (p'.app (YO.ι ''ᵁ W) s)) (EO.ι.naturality (_eH hpreE).op)
 change EO.ι.app (_D ⁻¹ᵁ WV) (E'.presheaf.map (_eH hpreE).op (p'.app (YO.ι ''ᵁ W) s)) =
   EO.toScheme.presheaf.map (_eH (show (EO.ι≫_D) ⁻¹ᵁ WV=EO.ι ⁻¹ᵁ (p' ⁻¹ᵁ (YO.ι ''ᵁ W)) from by
     change EO.ι ⁻¹ᵁ (_D ⁻¹ᵁ WV)=_;rw [hpreE])).op
     (EO.ι.app (p' ⁻¹ᵁ (YO.ι ''ᵁ W)) (p'.app (YO.ι ''ᵁ W) s)) at h2
 rw [h2,← h1]
 have hιY:YO.ι.app (YO.ι ''ᵁ W) s=YO.toScheme.presheaf.map (_eH hW').op s :=
   _cG (fun g=>g s) (V4 YO W hW')
 rw [hιY];have h3:=_cG (fun g=>g s) (pO.naturality (_eH hW').op)
 change pO.app (YO.ι ⁻¹ᵁ (YO.ι ''ᵁ W)) (YO.toScheme.presheaf.map (_eH hW').op s) =
   EO.toScheme.presheaf.map (_eH (by rw [hW'] :
     pO ⁻¹ᵁ (YO.ι ⁻¹ᵁ (YO.ι ''ᵁ W))=pO ⁻¹ᵁ W)).op (pO.app W s) at h3
 rw [h3,_P,_P,
   _P,j1]
lemma G0 {E1 E2 Y2 V:Scheme.{u}}
   (eFlip:E1⟶E2) (p2:E2⟶Y2) (f1:E1⟶V) (f2:E2⟶V)
   (hfac:eFlip≫f2=f1)
   {W:Y2.Opens} {WV:V.Opens}
   (hWV2:f2 ⁻¹ᵁ WV=p2 ⁻¹ᵁ W)
   (hWV1:(eFlip≫p2) ⁻¹ᵁ W=f1 ⁻¹ᵁ WV)
   (s:Γ(Y2,W)) (v:Γ(V,WV))
   (hp2:p2.app W s=E2.presheaf.map (_eH hWV2.symm).op (f2.app WV v)) :
   (eFlip≫p2).app W s=E1.presheaf.map (_eH hWV1).op (f1.app WV v):=by
 have z:f1 ⁻¹ᵁ WV=eFlip ⁻¹ᵁ (f2 ⁻¹ᵁ WV):=by
   change f1 ⁻¹ᵁ WV=(eFlip≫f2) ⁻¹ᵁ WV;rw [hfac]
 have w:=_X eFlip f2 (𝟙 E1) f1
   (by rw [_cI];exact hfac) WV z
 rw [_sC eFlip p2];change eFlip.app (p2 ⁻¹ᵁ W) (p2.app W s)=_;rw [hp2];have h4:=_cG (fun g=>g (f2.app WV v)) (eFlip.naturality (_eH hWV2.symm).op)
 change eFlip.app (p2 ⁻¹ᵁ W) (E2.presheaf.map (_eH hWV2.symm).op (f2.app WV v)) =
   E1.presheaf.map (_eH (show (eFlip≫p2) ⁻¹ᵁ W=eFlip ⁻¹ᵁ (f2 ⁻¹ᵁ WV) from by
     change eFlip ⁻¹ᵁ (p2 ⁻¹ᵁ W)=_;rw [hWV2])).op
     (eFlip.app (f2 ⁻¹ᵁ WV) (f2.app WV v)) at h4
 have h5:E1.presheaf.map (_eH z).op (eFlip.app (f2 ⁻¹ᵁ WV) (f2.app WV v))=f1.app WV v :=
   _cG (fun g=>g v) w
 rw [h4,← h5,_P]
lemma s8 {S:Scheme.{u}} (U:S.Opens) (W:U.toScheme.Opens) (x:S) :
   x∈U.ι ''ᵁ W↔∃ y:U.toScheme,y∈W∧U.ι y=x:=Iff.rfl
lemma o7 {S:Scheme.{u}} {U:S.Opens} {x y:U.toScheme}
   (h:U.ι x=U.ι y):x=y :=
 _sE h
lemma E4 {S T U:Scheme.{u}} (f:S⟶T) (g:T⟶U) (W:U.Opens) :
   (f≫g) ⁻¹ᵁ W=f ⁻¹ᵁ (g ⁻¹ᵁ W):=rfl
lemma x1 {E Y:Scheme.{u}} (p:E⟶Y)
   {EO:E.Opens} {YO:Y.Opens} (heq:p ⁻¹ᵁ YO=EO) (e:EO.toScheme) :
   YO.ι (((_q heq.symm).hom≫(p ∣_ YO)) e)=p (EO.ι e):=by
 have h1:((_q heq.symm).hom≫(p ∣_ YO))≫YO.ι=EO.ι≫p:=by
   rw [_cA,_mR,← _cA,_x]
 exact _cG (fun g:EO.toScheme⟶Y=>g e) h1
lemma L2 {S T U:Scheme.{u}} (f:S⟶T) (g:T⟶U)
   (W:U.Opens) {W':T.Opens} (hpre:g ⁻¹ᵁ W=W')
   (c:Γ(U,W)) (c':Γ(T,W'))
   (happ:T.presheaf.map (_eH hpre.symm).op (g.app W c)=c') :
   (f≫g).app W c =
     S.presheaf.map (_eH (show (f≫g) ⁻¹ᵁ W=f ⁻¹ᵁ W' from by
       rw [E4,hpre])).op (f.app W' c'):=by
 subst hpre;subst happ;rw [_sC f g];change f.app (g ⁻¹ᵁ W) (g.app W c)=_;rw [j1];exact (j1 _ _).symm
lemma D0 {G:Scheme.GlueData.{u}} {i j:G.J}
   (x:G.U i) (y:G.U j) (h:G.ι i x=G.ι j y) :
   ∃ z:G.V (i,j),G.f i j z=x:=by
 have v:=G.vPullbackConeIsLimit i j;let ePb:=Limits.IsLimit.conePointUniqueUpToIso v (limit.isLimit _)
 rcases exists_preimage_pullback (f:=G.ι i) (g:=G.ι j) x y h with ⟨w,hw1,_⟩
 refine ⟨ePb.inv w,?_⟩
 have h1:ePb.inv≫(G.vPullbackCone i j).π.app Limits.WalkingCospan.left=(limit.cone (cospan (G.ι i) (G.ι j))).π.app Limits.WalkingCospan.left:=by
   rw [Iso.inv_comp_eq];exact (Limits.IsLimit.conePointUniqueUpToIso_hom_comp v (limit.isLimit _) Limits.WalkingCospan.left).symm
 exact (_cG (fun g:_⟶G.U i=>g w) h1).trans hw1
lemma J2 {S T:PresheafedSpace CommRingCat.{u}}
   (α:S⟶T) (β:T⟶S)
   (hbase:∀ x:S,β.base (α.base x)=x)
   (happ:∀ (W:Opens S) (x:S.presheaf.obj (Opposite.op W)),
     S.presheaf.map (_eH (show (Opens.map α.base).obj
       ((Opens.map β.base).obj W)=W from by
         ext y;change β.base (α.base y)∈W↔y∈W;rw [hbase y]).symm).op
       (α.c.app (Opposite.op ((Opens.map β.base).obj W))
         (β.c.app (Opposite.op W) x))=x) :
   α≫β=𝟙 S:=by
 let w:S⟶S:=𝟙 S
 have hb:(α≫β).base=w.base:=by ext x;exact hbase x
 apply PresheafedSpace.Hom.ext (α≫β) w hb;apply NatTrans.ext
 funext W
 ext x
 change S.presheaf.map _
     (α.c.app (Opposite.op ((Opens.map β.base).obj W.unop))
       (β.c.app W x))=x
 exact (_cG (fun φ=>S.presheaf.map φ
   (α.c.app (Opposite.op ((Opens.map β.base).obj W.unop))
     (β.c.app W x))) (_sEl _ _)).trans (happ W.unop x)
def S3 {R S:CommRingCat.{u}} (f:R→S)
   (h1:f 1=1) (hm:∀ a b,f (a*b)=f a*f b)
   (h0:f 0=0) (ha:∀ a b,f (a+b)=f a+f b):R⟶S :=
 _oH { toFun:=f,map_one':=h1,map_mul':=hm,map_zero':=h0,map_add':=ha }
lemma V1 {S T:PresheafedSpace CommRingCat.{u}} {α β:S⟶T}
   (h:α=β) (x:S) :
   stalkMap α x =
     _eH (by rw [h])≫stalkMap β x:=by
 subst h;simp
lemma G4 {S T:PresheafedSpace CommRingCat.{u}}
   (α:S⟶T) (β:T⟶S) (h:α≫β=𝟙 S) (x:S)
   (hbx:β.base (α.base x)=x) :
   stalkMap β (α.base x)≫stalkMap α x =
     _eH (by rw [hbx]):=by
 have h1:=V1 h x
 have h2:stalkMap β (α.base x)≫stalkMap α x =
     _eH (by rw [hbx];rfl)≫stalkMap (𝟙 S) x :=
   (PresheafedSpace.stalkMap.comp α β x).symm.trans h1
 rw [h2]
 have w:stalkMap (𝟙 S) x =
     _eH (show S.presheaf.stalk ((PresheafedSpace.Hom.base (𝟙 S)) x)=S.presheaf.stalk x from rfl):=by
   rw [PresheafedSpace.stalkMap.id];rfl
 rw [w,eqToHom_trans]
def P0 {S T:Scheme.{u}}
   (α:S.toPresheafedSpace⟶T.toPresheafedSpace)
   (β:T.toPresheafedSpace⟶S.toPresheafedSpace)
   (hαβ:α≫β=𝟙 S.toPresheafedSpace)
   (hβα:β≫α=𝟙 T.toPresheafedSpace):S⟶T :=
 Scheme.Hom.mk (LocallyRingedSpace.Hom.mk α fun x=>by
   have hbx:β.base (α.base x)=x :=
     _cG (fun f:S.toTopCat⟶S.toTopCat=>f x) (_cG PresheafedSpace.Hom.base hαβ)
   have t:α.base (β.base (α.base x))=α.base x:=_cG α.base hbx
   have y:stalkMap β (α.base x)≫stalkMap α x =
       _eH (by rw [hbx]):=G4 α β hαβ x hbx
   have v:stalkMap α (β.base (α.base x))≫stalkMap β (α.base x)=_eH (by rw [t]):=G4 β α hβα (α.base x) t
   have z:∀ {a b:S} (h:a=b),
       stalkMap α b =
         _eH (by rw [h])≫stalkMap α a≫_eH (by rw [h]):=by
     intro a b h;subst h;simp
   have hα_iso:IsIso (stalkMap α x):=by
     let w:S.presheaf.stalk x⟶T.presheaf.stalk (α.base x) :=
       _eH (by rw [hbx])≫stalkMap β (α.base x)
     refine ⟨⟨w,?_,?_⟩⟩
     · dsimp only [w]
       rw [← _cA]
       have h1:stalkMap α x≫_eH (by rw [hbx]) =
           _eH (by rw [t])≫stalkMap α (β.base (α.base x)):=by
         have:=z hbx.symm
         rw [this];simp
       rw [h1,_cA,v];simp
     · dsimp only [w]
       rw [_cA,y];simp
   exact R9 (stalkMap α x))
lemma u2 {S T:Scheme.{u}} {f g:S⟶T}
   (hbase:∀ x:S,f x=g x)
   (happ:∀ U:T.Opens,f.app U ≫
     S.presheaf.map (_eH (show g ⁻¹ᵁ U=f ⁻¹ᵁ U from by
       ext x;change g x∈U↔f x∈U;rw [hbase x])).op=g.app U) :
   f=g:=by
 apply Scheme.Hom.ext';apply LocallyRingedSpace.Hom.ext'
 have w:f.toLRSHom.toHom.base=g.toLRSHom.toHom.base:=by ext x;exact hbase x
 apply PresheafedSpace.Hom.ext f.toLRSHom.toHom g.toLRSHom.toHom w;apply NatTrans.ext
 funext U
 simpa using happ U.unop
lemma s5 {S Y T:Scheme.{u}} (p:S⟶Y)
   (hp_surj:Function.Surjective p)
   (hp_inj:∀ W:Y.Opens,_fJ (p.app W).hom)
   (U:Y.Opens) {α β:U.toScheme⟶T}
   (h:(p ∣_ U)≫α=(p ∣_ U)≫β):α=β:=by
 have hbase:∀ y:U,α y=β y:=by
   intro y
   obtain ⟨e,he⟩:=hp_surj y.1
   have qa:e∈p ⁻¹ᵁ U:=by change p e∈U;rw [he];exact y.2
   let e':(p ⁻¹ᵁ U).toScheme:=⟨e,qa⟩
   have hp:(p ∣_ U) e'=y :=
     _sE ((_cG (fun g:(p ⁻¹ᵁ U).toScheme⟶Y=>g e')
       (_mR p U)).trans he)
   rw [← hp];exact _cG (fun g:(p ⁻¹ᵁ U).toScheme⟶T=>g e') h
 apply u2 hbase;intro W;ext s;let Wi:Y.Opens:=U.ι ''ᵁ (β ⁻¹ᵁ W);apply hp_inj Wi
 have z:β ⁻¹ᵁ W=α ⁻¹ᵁ W:=by ext y;change β y∈W↔α y∈W;rw [hbase y]
 have happ:=u9 h W;have h1:=_cG (fun g=>g s) happ;rw [_sC,_sC] at h1;let w:=p ∣_ U
 have o:w ⁻¹ᵁ (β ⁻¹ᵁ W)=(p ⁻¹ᵁ U).ι ⁻¹ᵁ (p ⁻¹ᵁ Wi):=by
   ext e;change w e∈β ⁻¹ᵁ W↔p e.1∈Wi
   have b:(w e).1=p e.1 :=
     _cG (fun g:(p ⁻¹ᵁ U).toScheme⟶Y=>g e) (_mR p U)
   rw [← b];constructor
   · intro hb;exact ⟨w e,hb,rfl⟩
   · rintro ⟨y,hy,c⟩;rwa [← _sE c]
 have j:=_X w U.ι (p ⁻¹ᵁ U).ι p
   (_mR p U) Wi (by
     ext e
     have b:(w e).1=p e.1 :=
       _cG (fun g:(p ⁻¹ᵁ U).toScheme⟶Y=>g e) (_mR p U)
     change p e.1∈Wi↔(w e).1∈Wi;rw [b])
 have f:p ⁻¹ᵁ Wi ≤ (p ⁻¹ᵁ U).ι.opensRange:=by
   rw [Scheme.Opens.opensRange_ι];rintro e ⟨y,_,hy⟩;change p e∈U;rw [← hy];exact y.2
 have:IsIso ((p ⁻¹ᵁ U).ι.app (p ⁻¹ᵁ Wi)) :=
   _J _ f
 apply ((_iB _).mp this).1
 have v:U.ι ⁻¹ᵁ Wi=β ⁻¹ᵁ W:=by
   ext y;constructor
   · rintro ⟨y',hy',hEq⟩;rwa [← _sE hEq]
   · intro hy;exact ⟨y,hy,rfl⟩
 have m:∀ x:Γ(U.toScheme,β ⁻¹ᵁ W),
     (p ⁻¹ᵁ U).ι.app (p ⁻¹ᵁ Wi) (p.app Wi x)=(p ⁻¹ᵁ U).toScheme.presheaf.map (_eH o.symm).op (w.app (β ⁻¹ᵁ W) x):=by
   intro x;have hc:=_cG (fun g=>g x) j.symm;change (p ⁻¹ᵁ U).ι.app (p ⁻¹ᵁ Wi) (p.app Wi x)=(p ⁻¹ᵁ U).toScheme.presheaf.map (_eH _).op (w.app (U.ι ⁻¹ᵁ Wi) (U.ι.app Wi x)) at hc;rw [hc]
   have hιY:U.ι.app Wi x=U.toScheme.presheaf.map (_eH v).op x:=by
     change Y.presheaf.map _ _=Y.presheaf.map _ _;congr 2
   rw [hιY];have t:=w.naturality (_eH v).op;have h2:=_cG (fun g=>g x) t
   change w.app (U.ι ⁻¹ᵁ Wi) (U.toScheme.presheaf.map (_eH v).op x) =
     (p ⁻¹ᵁ U).toScheme.presheaf.map (_eH (by rw [v] :
       w ⁻¹ᵁ (U.ι ⁻¹ᵁ Wi)=w ⁻¹ᵁ (β ⁻¹ᵁ W))).op (w.app (β ⁻¹ᵁ W) x) at h2
   rw [h2,_P]
 change (p ⁻¹ᵁ U).ι.app (p ⁻¹ᵁ Wi) (p.app Wi (U.toScheme.presheaf.map (_eH z).op (α.app W s)))=(p ⁻¹ᵁ U).ι.app (p ⁻¹ᵁ Wi) (p.app Wi (β.app W s));rw [m,m];have t:=w.naturality (_eH z).op;have h3:=_cG (fun g=>g (α.app W s)) t
 change w.app (β ⁻¹ᵁ W) (U.toScheme.presheaf.map (_eH z).op (α.app W s)) =
   (p ⁻¹ᵁ U).toScheme.presheaf.map (_eH (by rw [z] :
     w ⁻¹ᵁ (β ⁻¹ᵁ W)=w ⁻¹ᵁ (α ⁻¹ᵁ W))).op (w.app (α ⁻¹ᵁ W) (α.app W s)) at h3
 rw [h3];exact _cG ((p ⁻¹ᵁ U).toScheme.presheaf.map (_eH o.symm).op) h1
end SchemeGluingHelpers
section GlobalGluing
variable {k:Type u} [Field k] {X:Scheme.{u}} {f:X⟶Spec (_cO k)}
variable (D:i8 k X f) [_qC f] [_iS f]
variable (E:Q3 D)
omit [_qC f] in
lemma A7 (i:Fin D.m):Function.Surjective (_r D i):=by
 have:IsProper (qZ D ∣_ (D.U i).1):=of_isPullback (_pMR (qZ D) (D.U i).1).flip inferInstance
 have:IsProper (_r D i):=by
   dsimp only [_r];exact comp_mem _ _ _ inferInstance inferInstance
 have qc:IsClosed (Set.range (_r D i)):=by
   have h:=(Scheme.Hom.isClosedMap (_r D i)) Set.univ isClosed_univ;simpa [Set.image_univ] using h
 intro u
 by_contra hu
 let y:=(D.U i).1.toScheme;let w:=y.isoSpec;have f:IsOpen (Set.range (_r D i))ᶜ:=qc.isOpen_compl
 have hu':w.hom u∈(w.inv ⁻¹' (Set.range (_r D i))ᶜ):=by
   change w.inv (w.hom u) ∉ Set.range (_r D i)
   have m:w.inv (w.hom u)=u :=
     _cG (fun g:y⟶y=>g u) w.hom_inv_id
   rw [m];exact hu
 have j:IsOpen (w.inv ⁻¹' (Set.range (_r D i))ᶜ):=f.preimage w.inv.continuous
 obtain ⟨B,⟨s,rfl⟩,huB,hBsub⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hu' j
 have t:u∈y.basicOpen s:=by
   have hpre:w.hom ⁻¹ᵁ PrimeSpectrum.basicOpen s=y.basicOpen s:=by
     rw [← basicOpen_eq_of_affine (R:=Γ(y,⊤)) s,preimage_basicOpen_top];change y.basicOpen (y.toSpecΓ.appTop ((_gS Γ(y,⊤)).inv s))=y.basicOpen s;rw [Scheme.toSpecΓ_appTop]
     have hs:(_gS Γ(y,⊤)).hom ((_gS Γ(y,⊤)).inv s)=s :=
       _cG (fun g=>g s) (_gS Γ(y,⊤)).inv_hom_id
     rw [hs]
   rw [← hpre];exact huB
 have hdisj:(y.basicOpen s:Set y)⊆(Set.range (_r D i))ᶜ:=by
   intro v hv
   have qb:w.hom v∈PrimeSpectrum.basicOpen s:=by
     have hpre:w.hom ⁻¹ᵁ PrimeSpectrum.basicOpen s=y.basicOpen s:=by
       rw [← basicOpen_eq_of_affine (R:=Γ(y,⊤)) s,preimage_basicOpen_top];change y.basicOpen (y.toSpecΓ.appTop ((_gS Γ(y,⊤)).inv s))=y.basicOpen s;rw [Scheme.toSpecΓ_appTop]
       have hs:(_gS Γ(y,⊤)).hom ((_gS Γ(y,⊤)).inv s)=s :=
         _cG (fun g=>g s) (_gS Γ(y,⊤)).inv_hom_id
       rw [hs]
     rw [← hpre] at hv;exact hv
   have o:=hBsub qb;change w.inv (w.hom v) ∉ Set.range (_r D i) at o
   have m:w.inv (w.hom v)=v :=
     _cG (fun g:y⟶y=>g v) w.hom_inv_id
   rwa [m] at o
 have b:(_H D i).basicOpen ((_r D i).appTop s)=⊥:=by
   ext z;constructor
   · intro hz
     have hq:_r D i z∈y.basicOpen s:=by
       change z∈_r D i ⁻¹ᵁ y.basicOpen s;rwa [preimage_basicOpen_top]
     exact False.elim (hdisj hq ⟨z,rfl⟩)
   · intro h;exact False.elim h
 have ⟨_,_⟩:=Q4 D i
 have qg:_lAw ((_r D i).appTop s)
     Γ(_H D i,(_H D i).basicOpen ((_r D i).appTop s)) :=
   isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ ((_r D i).appTop s)
 have qf:Subsingleton Γ(_H D i,(_H D i).basicOpen ((_r D i).appTop s)):=by
   rw [b];infer_instance
 have qd:algebraMap Γ(_H D i,⊤) Γ(_H D i,(_H D i).basicOpen ((_r D i).appTop s)) 1=algebraMap Γ(_H D i,⊤) _ 0:=_sEl _ _
 obtain ⟨⟨_,N,rfl⟩,hN⟩:=IsLocalization.exists_of_eq
   (M:=_sP ((_r D i).appTop s))
   (S:=Γ(_H D i,(_H D i).basicOpen ((_r D i).appTop s))) qd
 have c:(_r D i).appTop (s ^ N)=0:=by
   rw [map_pow];simpa using hN
 have qa:s ^ N=0:=c5 D i (c.trans (map_zero _).symm)
 have p:y.basicOpen s=⊥:=by
   cases N with
   | zero =>
     rw [pow_zero] at qa
     have:Subsingleton Γ(y,⊤):=subsingleton_of_zero_eq_one qa.symm
     have qe:s=0:=_sEl _ _;rw [qe,Scheme.basicOpen_zero]
   | succ k =>
     rw [← Scheme.basicOpen_pow y s (Nat.succ_pos k),qa,Scheme.basicOpen_zero]
 rw [p] at t;exact t
omit [_qC f] in
lemma Q7 (i:Fin D.m) (W:((D.U i).1.toScheme).Opens) :
   _fJ ((_r D i).app W).hom:=by
 let w:=(D.U i).1.toScheme
 let I:={s:Γ(w,⊤) // w.basicOpen s ≤ W}
 let B:I→w.Opens:=fun j=>w.basicOpen j.1
 have t:(⨆ j:I,B j)=W:=by
   apply le_antisymm (iSup_le fun j=>j.2);intro u hu;rw [_mS];let z:=w.isoSpec
   have hu':z.hom u∈z.inv ⁻¹' (W:Set w):=by
     change z.inv (z.hom u)∈W
     have o:z.inv (z.hom u)=u :=
       _cG (fun g:w⟶w=>g u) z.hom_inv_id
     rw [o];exact hu
   obtain ⟨O,⟨s,rfl⟩,huO,hOW⟩:=PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
     hu' (W.isOpen.preimage z.inv.continuous)
   have hpre:z.hom ⁻¹ᵁ PrimeSpectrum.basicOpen s=w.basicOpen s:=by
     rw [← basicOpen_eq_of_affine (R:=Γ(w,⊤)) s,preimage_basicOpen_top];change w.basicOpen (w.toSpecΓ.appTop ((_gS Γ(w,⊤)).inv s))=w.basicOpen s;rw [Scheme.toSpecΓ_appTop]
     have hs:(_gS Γ(w,⊤)).hom ((_gS Γ(w,⊤)).inv s)=s :=
       _cG (fun g=>g s) (_gS Γ(w,⊤)).inv_hom_id
     rw [hs]
   have c:u∈w.basicOpen s:=by rw [← hpre];exact huO
   refine ⟨⟨s,fun v hv=>?_⟩,c⟩
   have qe:z.hom v∈PrimeSpectrum.basicOpen s:=by rw [← hpre] at hv;exact hv
   have qb:=hOW qe;change z.inv (z.hom v)∈W at qb
   have o:z.inv (z.hom v)=v :=
     _cG (fun g:w⟶w=>g v) z.hom_inv_id
   rwa [o] at qb
 have y:∀ s:Γ(w,⊤),_fJ ((_r D i).app (w.basicOpen s)).hom:=by
   intro s
   have ⟨_,_⟩:=Q4 D i
   have qc:_lAw s Γ(w,w.basicOpen s):=(isAffineOpen_top w).isLocalization_basicOpen s;have hpre:_r D i ⁻¹ᵁ w.basicOpen s=(_H D i).basicOpen ((_r D i).appTop s):=preimage_basicOpen_top (_r D i) s;let h:Γ(_H D i,⊤) →+* Γ(_H D i,_r D i ⁻¹ᵁ w.basicOpen s):=((_H D i).presheaf.map (_hO le_top:_r D i ⁻¹ᵁ w.basicOpen s⟶⊤).op).hom
   let:Algebra Γ(_H D i,⊤) Γ(_H D i,_r D i ⁻¹ᵁ w.basicOpen s):=h.toAlgebra
   have:_lAw ((_r D i).appTop s) Γ(_H D i,_r D i ⁻¹ᵁ w.basicOpen s):=by
     have:_lAw ((_r D i).appTop s)
         Γ(_H D i,(_H D i).basicOpen ((_r D i).appTop s)) :=
       isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ ((_r D i).appTop s)
     let eS:Γ(_H D i,(_H D i).basicOpen ((_r D i).appTop s)) ≃+* Γ(_H D i,_r D i ⁻¹ᵁ w.basicOpen s) :=
       RingEquiv.ofBijective ((_H D i).presheaf.map (_eH hpre).op).hom
         ((_iB _).mp
           (((_H D i).presheaf.mapIso (eqToIso hpre).op).isIso_hom))
     refine c0 ((_r D i).appTop s) (RingEquiv.refl _) eS fun x=>?_
     have hm:(_H D i).presheaf.map (_hO le_top :
           (_H D i).basicOpen ((_r D i).appTop s)⟶⊤).op ≫
         (_H D i).presheaf.map (_eH hpre).op =
         (_H D i).presheaf.map (_hO le_top:_r D i ⁻¹ᵁ w.basicOpen s⟶⊤).op:=by
       rw [← _fC];congr 1
     exact _cG (fun g=>g x) hm
   intro x₁ x₂ hx
   have qd:((_r D i).app (w.basicOpen s)) (x₁ - x₂)=0:=by rw [map_sub,hx,sub_self]
   obtain ⟨⟨a,⟨_,n,rfl⟩⟩,ha⟩:=IsLocalization.surj (_sP s) (x₁ - x₂)
   have p:=(_r D i).naturality (_hO le_top:w.basicOpen s⟶⊤).op
   have hcomm:∀ b:Γ(w,⊤),
       ((_r D i).app (w.basicOpen s)) (algebraMap Γ(w,⊤) Γ(w,w.basicOpen s) b)=h ((_r D i).appTop b):=fun b=>_cG (fun g=>g b) p
   have qf:algebraMap Γ(_H D i,⊤) Γ(_H D i,_r D i ⁻¹ᵁ w.basicOpen s)
       ((_r D i).appTop a)=algebraMap Γ(_H D i,⊤) _ 0:=by
     have h1:=_cG ((_r D i).app (w.basicOpen s)) ha;rw [map_mul,qd,zero_mul,hcomm a] at h1;exact h1.symm.trans (map_zero _).symm
   obtain ⟨⟨_,k,rfl⟩,hk⟩:=IsLocalization.exists_of_eq
     (M:=_sP ((_r D i).appTop s))
     (S:=Γ(_H D i,_r D i ⁻¹ᵁ w.basicOpen s)) qf
   have m:s ^ k*a=0:=c5 D i (by
     rw [map_mul,map_pow,map_zero];simpa using hk)
   have f:(x₁ - x₂)*algebraMap Γ(w,⊤) Γ(w,w.basicOpen s) (s ^ (k+n))=0:=by
     rw [pow_add,map_mul,mul_comm (algebraMap _ _ (s ^ k)),← mul_assoc,ha,← map_mul,mul_comm a,m,map_zero]
   have hu:=IsLocalization.map_units Γ(w,w.basicOpen s)
     (⟨s ^ (k+n),k+n,rfl⟩:_sP s)
   exact sub_eq_zero.mp (hu.mul_left_cancel (by rw [mul_comm,f,mul_zero]))
 intro a₁ a₂ ha;let s₁:=w.presheaf.map (_eH t).op a₁;let s₂:=w.presheaf.map (_eH t).op a₂
 suffices hs:s₁=s₂ by
   have qa:IsIso (w.presheaf.map (_eH t).op):=(w.presheaf.mapIso (eqToIso t).op).isIso_hom;exact ((_iB _).mp qa).1 hs
 refine eq_of_locally_eq w.sheaf B s₁ s₂ fun j=>?_
 apply y j.1
 have hres:∀ a:Γ(w,W),
     w.presheaf.map (Opens.leSupr B j).op
       (w.presheaf.map (_eH t).op a) =
     w.presheaf.map (_hO j.2:B j⟶W).op a:=fun a=>by
   have hm:w.presheaf.map (_eH t).op≫w.presheaf.map (Opens.leSupr B j).op=w.presheaf.map (_hO j.2:B j⟶W).op:=by
     rw [← _fC];congr 1
   exact _cG (fun g=>g a) hm
 change ((_r D i).app (B j)) (w.presheaf.map (Opens.leSupr B j).op s₁)=((_r D i).app (B j)) (w.presheaf.map (Opens.leSupr B j).op s₂);rw [hres a₁,hres a₂];have p:=(_r D i).naturality (_hO j.2:B j⟶W).op
 have h1:((_r D i).app (B j)) (w.presheaf.map (_hO j.2:B j⟶W).op a₁) =
     (_H D i).presheaf.map (_hO (_0 (_r D i) j.2) :
       _r D i ⁻¹ᵁ B j⟶_r D i ⁻¹ᵁ W).op (((_r D i).app W) a₁) :=
   _cG (fun g=>g a₁) p
 have h2:((_r D i).app (B j)) (w.presheaf.map (_hO j.2:B j⟶W).op a₂) =
     (_H D i).presheaf.map (_hO (_0 (_r D i) j.2) :
       _r D i ⁻¹ᵁ B j⟶_r D i ⁻¹ᵁ W).op (((_r D i).app W) a₂) :=
   _cG (fun g=>g a₂) p
 rw [h1,h2,ha]
abbrev _k (i j:Fin D.m):(_p D E i).Opens :=
 _D D E i ⁻¹ᵁ b9 D E j
abbrev _T (i j:Fin D.m):((D.U i).1.toScheme).Opens:=(D.U i).1.ι ⁻¹ᵁ (D.U j).1
lemma b4 (i:Fin D.m):_fJ (_D D E i):=(_D D E i).isOpenEmbedding.injective
def c3 (i j:Fin D.m) (e:_p D E i) (he:e∈_k D E i j) :
   _p D E j :=
 ⟨e.1,by
   change h9 D E (_D D E i e)∈U6 D E j at he
   have w:h9 D E (_D D E i e)=e.1 :=
     _cG (fun g:_p D E i⟶p8 D E=>g e) (f6 D E i)
   rwa [w] at he⟩
lemma b6 (i j:Fin D.m) (e:_p D E i) (he:e∈_k D E i j) :
   _D D E j (c3 D E i j e he)=_D D E i e:=by
 have hinj:_fJ (h9 D E):=(h9 D E).isOpenEmbedding.injective;apply hinj
 have h1:h9 D E (_D D E j (c3 D E i j e he))=e.1 :=
   _cG (fun g:_p D E j⟶p8 D E=>g (c3 D E i j e he)) (f6 D E j)
 have h2:h9 D E (_D D E i e)=e.1 :=
   _cG (fun g:_p D E i⟶p8 D E=>g e) (f6 D E i)
 exact h1.trans h2.symm
lemma t9 (i j:Fin D.m) (e:_p D E i) (he:e∈_k D E i j) :
   c3 D E i j e he∈_k D E j i:=by
 change _D D E j (c3 D E i j e he)∈b9 D E i;rw [b6 D E i j e he];rw [← a3 D E i];exact ⟨e,rfl⟩
lemma y9 (i:Fin D.m) {e₁ e₂:_p D E i}
   (hp:_h D E i e₁=_h D E i e₂)
   (hnot:_h D E i e₁ ∉ Set.range (ιU D E i)):e₁=e₂:=by
 obtain ⟨m,hm⟩:=((f7 D E i).1 (_h D E i e₁)).mp hnot
 let Dh:(_N D E i).Opens:=PrimeSpectrum.basicOpen (t8 D E i m);have he₁:e₁∈_h D E i ⁻¹ᵁ Dh:=hm
 have he₂:e₂∈_h D E i ⁻¹ᵁ Dh:=by change _h D E i e₂∈Dh;rwa [← hp]
 have v:IsIso (_h D E i ∣_ Dh):=k4 D E i m;let x₁:(_h D E i ⁻¹ᵁ Dh).toScheme:=⟨e₁,he₁⟩;let x₂:(_h D E i ⁻¹ᵁ Dh).toScheme:=⟨e₂,he₂⟩
 have hEq:(_h D E i ∣_ Dh) x₁=(_h D E i ∣_ Dh) x₂:=by
   apply _sE
   have h1:Dh.ι ((_h D E i ∣_ Dh) x₁)=_h D E i e₁ :=
     _cG (fun g:(_h D E i ⁻¹ᵁ Dh).toScheme⟶_N D E i=>g x₁)
       (_mR (_h D E i) Dh)
   have h2:Dh.ι ((_h D E i ∣_ Dh) x₂)=_h D E i e₂ :=
     _cG (fun g:(_h D E i ⁻¹ᵁ Dh).toScheme⟶_N D E i=>g x₂)
       (_mR (_h D E i) Dh)
   exact h1.trans (hp.trans h2.symm)
 have w:x₁=x₂:=by
   have h1:=_cG (inv (_h D E i ∣_ Dh)) hEq
   have z:∀ x:(_h D E i ⁻¹ᵁ Dh).toScheme,inv (_h D E i ∣_ Dh) ((_h D E i ∣_ Dh) x)=x :=
     fun x=>_cG (fun g:(_h D E i ⁻¹ᵁ Dh).toScheme⟶(_h D E i ⁻¹ᵁ Dh).toScheme=>g x)
       (_hI (_h D E i ∣_ Dh))
   rwa [z,z] at h1
 exact _cG Subtype.val w
lemma a8 (i j:Fin D.m) (z:_H D i) :
   _n D E i z∈_k D E i j↔qZ D z.1∈(D.U j).1:=by
 have w:_D D E i (_n D E i z)=m7 D E z.1 :=
   _cG (fun g:_H D i⟶V D E=>g z) (_7 D E i)
 change _D D E i (_n D E i z)∈b9 D E j↔_;rw [w];change z.1∈m7 D E ⁻¹ᵁ b9 D E j↔z.1∈qZ D ⁻¹ᵁ (D.U j).1;rw [x7 D E j,_M D j]
lemma u3 (i j:Fin D.m) {e₁ e₂:_p D E i}
   (hp:_h D E i e₁=_h D E i e₂) (he₁:e₁∈_k D E i j) :
   e₂∈_k D E i j:=by
 by_cases hmem:_h D E i e₁∈Set.range (ιU D E i)
 · have he₁Z:e₁∈Set.range (_n D E i):=by
     rw [← (f7 D E i).2];exact hmem
   have he₂Z:e₂∈Set.range (_n D E i):=by
     rw [← (f7 D E i).2];change _h D E i e₂∈Set.range (ιU D E i);rwa [← hp]
   rcases he₁Z with ⟨z₁,rfl⟩
   rcases he₂Z with ⟨z₂,rfl⟩
   have hι:ιU D E i (_r D i z₁)=ιU D E i (_r D i z₂):=by
     have h1:_h D E i (_n D E i z₁)=ιU D E i (_r D i z₁) :=
       _cG (fun g:_H D i⟶_N D E i=>g z₁) (_I D E i)
     have h2:_h D E i (_n D E i z₂)=ιU D E i (_r D i z₂) :=
       _cG (fun g:_H D i⟶_N D E i=>g z₂) (_I D E i)
     exact h1.symm.trans (hp.trans h2)
   have z:_r D i z₁=_r D i z₂:=(IsClosedImmersion.isClosedEmbedding (ιU D E i)).injective hι
   have w:qZ D z₁.1=qZ D z₂.1:=by
     have h1:(D.U i).1.ι (_r D i z₁)=qZ D z₁.1 :=
       _cG (fun g:_H D i⟶X=>g z₁) (_9 D i)
     have h2:(D.U i).1.ι (_r D i z₂)=qZ D z₂.1 :=
       _cG (fun g:_H D i⟶X=>g z₂) (_9 D i)
     exact h1.symm.trans ((_cG (D.U i).1.ι z).trans h2)
   rw [a8 D E i j z₂,← w,← a8 D E i j z₁];exact he₁
 · rw [← y9 D E i hp hmem]
   exact he₁
def _e (i j:Fin D.m):(_N D E i).Opens where
 carrier:=_h D E i '' (_k D E i j:Set (_p D E i))
 is_open':=by
   rw [← isClosed_compl_iff]
   have w:(_h D E i '' (_k D E i j:Set (_p D E i)))ᶜ =
       _h D E i '' (_k D E i j:Set (_p D E i))ᶜ:=by
     ext y;constructor
     · intro hy
       obtain ⟨e,rfl⟩:=k6 D E i y
       exact ⟨e,fun he=>hy ⟨e,he,rfl⟩,rfl⟩
     · rintro ⟨e,he,rfl⟩ ⟨e',he',hp⟩
       exact he (u3 D E i j hp he')
   rw [w];exact (Scheme.Hom.isClosedMap (_h D E i)) _ (_k D E i j).isOpen.isClosed_compl
lemma _w (i j:Fin D.m) :
   _h D E i ⁻¹ᵁ _e D E i j=_k D E i j:=by
 ext e;constructor
 · rintro ⟨e',he',hp⟩
   exact u3 D E i j hp he'
 · intro he
   exact ⟨e,he,rfl⟩
lemma a7 (i j:Fin D.m) :
   ιU D E i ⁻¹ᵁ _e D E i j=_T D i j:=by
 ext u;constructor
 · rintro ⟨e,he,hp⟩
   have y:e∈Set.range (_n D E i):=by
     rw [← (f7 D E i).2];exact ⟨u,hp.symm⟩
   rcases y with ⟨z,rfl⟩
   have hι:ιU D E i (_r D i z)=ιU D E i u:=(_cG (fun g:_H D i⟶_N D E i=>g z) (_I D E i)).symm.trans hp;have w:_r D i z=u:=(IsClosedImmersion.isClosedEmbedding (ιU D E i)).injective hι
   have v:(D.U i).1.ι u=qZ D z.1:=by
     rw [← w];exact _cG (fun g:_H D i⟶X=>g z) (_9 D i)
   change (D.U i).1.ι u∈(D.U j).1;rw [v,← a8 D E i j z];exact he
 · intro hu
   obtain ⟨z,hz⟩:=A7 D i u
   have v:qZ D z.1=(D.U i).1.ι u:=by
     rw [← hz];exact (_cG (fun g:_H D i⟶X=>g z) (_9 D i)).symm
   have he:_n D E i z∈_k D E i j:=by
     rw [a8 D E i j z,v];exact hu
   refine ⟨_n D E i z,he,?_⟩
   rw [← hz];exact _cG (fun g:_H D i⟶_N D E i=>g z) (_I D E i)
lemma _aa (i:Fin D.m):_e D E i i=⊤:=by
 apply le_antisymm le_top;intro y _
 obtain ⟨e,rfl⟩:=k6 D E i y
 refine ⟨e,?_,rfl⟩
 change _D D E i e∈b9 D E i;rw [← a3 D E i];exact ⟨e,rfl⟩
def z6 (i j:Fin D.m) (y:_e D E i j):_e D E j i:=let e:=Classical.choose y.2
 let he:e∈_k D E i j:=(Classical.choose_spec y.2).1
 ⟨_h D E j (c3 D E i j e he),⟨c3 D E i j e he,t9 D E i j e he,rfl⟩⟩
lemma s6 (i j:Fin D.m) (e:_p D E i) (he:e∈_k D E i j) :
   (z6 D E i j ⟨_h D E i e,⟨e,he,rfl⟩⟩).1 =
     _h D E j (c3 D E i j e he):=by
 let y:_e D E i j:=⟨_h D E i e,⟨e,he,rfl⟩⟩;let e':=Classical.choose y.2;have he':e'∈_k D E i j:=(Classical.choose_spec y.2).1;have hp:_h D E i e'=_h D E i e:=(Classical.choose_spec y.2).2;change _h D E j (c3 D E i j e' he')=_h D E j (c3 D E i j e he)
 by_cases hmem:_h D E i e'∈Set.range (ιU D E i)
 · have v:e'∈Set.range (_n D E i):=by
     rw [← (f7 D E i).2];exact hmem
   have p:e∈Set.range (_n D E i):=by
     rw [← (f7 D E i).2];change _h D E i e∈Set.range (ιU D E i);rwa [← hp]
   rcases v with ⟨z₁,hz₁⟩
   rcases p with ⟨z₂,hz₂⟩
   have hι:ιU D E i (_r D i z₁)=ιU D E i (_r D i z₂):=by
     have h1:_h D E i e'=ιU D E i (_r D i z₁):=by
       rw [← hz₁];exact _cG (fun g:_H D i⟶_N D E i=>g z₁) (_I D E i)
     have h2:_h D E i e=ιU D E i (_r D i z₂):=by
       rw [← hz₂];exact _cG (fun g:_H D i⟶_N D E i=>g z₂) (_I D E i)
     exact h1.symm.trans (hp.trans h2)
   have w:qZ D z₁.1=qZ D z₂.1:=by
     have z:=(IsClosedImmersion.isClosedEmbedding (ιU D E i)).injective hι
     have h1:(D.U i).1.ι (_r D i z₁)=qZ D z₁.1 :=
       _cG (fun g:_H D i⟶X=>g z₁) (_9 D i)
     have h2:(D.U i).1.ι (_r D i z₂)=qZ D z₂.1 :=
       _cG (fun g:_H D i⟶X=>g z₂) (_9 D i)
     exact h1.symm.trans ((_cG (D.U i).1.ι z).trans h2)
   have hz₁j:z₁.1∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j:=by
     rw [← _M D j]
     have:_n D E i z₁∈_k D E i j:=by rwa [hz₁]
     rwa [a8 D E i j z₁] at this
   have hz₂j:z₂.1∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j:=by
     rw [← _M D j];change qZ D z₂.1∈(D.U j).1;rw [← w]
     have:_n D E i z₁∈_k D E i j:=by rwa [hz₁]
     rwa [a8 D E i j z₁] at this
   let w₁:_H D j:=⟨z₁.1,hz₁j⟩;let w₂:_H D j:=⟨z₂.1,hz₂j⟩
   have hw₁:_n D E j w₁=c3 D E i j e' he':=by
     apply b4 D E j;rw [b6 D E i j e' he',← hz₁]
     have h1:_D D E j (_n D E j w₁)=m7 D E z₁.1 :=
       _cG (fun g:_H D j⟶V D E=>g w₁) (_7 D E j)
     have h2:_D D E i (_n D E i z₁)=m7 D E z₁.1 :=
       _cG (fun g:_H D i⟶V D E=>g z₁) (_7 D E i)
     exact h1.trans h2.symm
   have hw₂:_n D E j w₂=c3 D E i j e he:=by
     apply b4 D E j;rw [b6 D E i j e he,← hz₂]
     have h1:_D D E j (_n D E j w₂)=m7 D E z₂.1 :=
       _cG (fun g:_H D j⟶V D E=>g w₂) (_7 D E j)
     have h2:_D D E i (_n D E i z₂)=m7 D E z₂.1 :=
       _cG (fun g:_H D i⟶V D E=>g z₂) (_7 D E i)
     exact h1.trans h2.symm
   rw [← hw₁,← hw₂]
   have hp₁:_h D E j (_n D E j w₁)=ιU D E j (_r D j w₁) :=
     _cG (fun g:_H D j⟶_N D E j=>g w₁) (_I D E j)
   have hp₂:_h D E j (_n D E j w₂)=ιU D E j (_r D j w₂) :=
     _cG (fun g:_H D j⟶_N D E j=>g w₂) (_I D E j)
   rw [hp₁,hp₂];congr 1;apply (D.U j).1.ι.isOpenEmbedding.injective
   have h1:(D.U j).1.ι (_r D j w₁)=qZ D z₁.1 :=
     _cG (fun g:_H D j⟶X=>g w₁) (_9 D j)
   have h2:(D.U j).1.ι (_r D j w₂)=qZ D z₂.1 :=
     _cG (fun g:_H D j⟶X=>g w₂) (_9 D j)
   exact h1.trans (w.trans h2.symm)
 · have u:e'=e:=y9 D E i hp hmem
   have t:c3 D E i j e' he'=c3 D E i j e he :=
     b4 D E j ((b6 D E i j e' he').trans
       ((_cG (_D D E i) u).trans (b6 D E i j e he).symm))
   rw [t]
lemma _ab (i:Fin D.m) (y:_e D E i i):z6 D E i i y=y:=by
 rcases y with ⟨_,⟨e,he,rfl⟩⟩
 apply _sE;rw [s6 D E i i e he];rfl
lemma U7 (i j:Fin D.m) (y:_e D E i j) :
   z6 D E j i (z6 D E i j y)=y:=by
 rcases y with ⟨_,⟨e,he,rfl⟩⟩
 apply _sE
 have h1:z6 D E i j ⟨_h D E i e,⟨e,he,rfl⟩⟩=⟨_h D E j (c3 D E i j e he),⟨c3 D E i j e he,t9 D E i j e he,rfl⟩⟩ :=
   _sE (s6 D E i j e he)
 rw [h1,s6 D E j i (c3 D E i j e he) (t9 D E i j e he)];rfl
lemma _aA (i j:Fin D.m) (u:(D.U i).1.toScheme) (hu:u∈_T D i j) :
   (z6 D E i j ⟨ιU D E i u,(SetLike.ext_iff.mp (a7 D E i j) u).mpr hu⟩).1=ιU D E j ⟨u.1,hu⟩:=by
 obtain ⟨z,rfl⟩:=A7 D i u
 have v:qZ D z.1=(_r D i z).1:=(_cG (fun g:_H D i⟶X=>g z) (_9 D i)).symm
 have he:_n D E i z∈_k D E i j:=by
   rw [a8 D E i j z,v];exact hu
 have hp:_h D E i (_n D E i z)=ιU D E i (_r D i z) :=
   _cG (fun g:_H D i⟶_N D E i=>g z) (_I D E i)
 have hy:(⟨ιU D E i (_r D i z),(SetLike.ext_iff.mp (a7 D E i j) _).mpr hu⟩ :
     _e D E i j)=⟨_h D E i (_n D E i z),⟨_n D E i z,he,rfl⟩⟩ :=
   _sE hp.symm
 rw [hy,s6 D E i j (_n D E i z) he]
 have t:z.1∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j:=by
   rw [← _M D j];change qZ D z.1∈(D.U j).1;rw [v];exact hu
 let w:_H D j:=⟨z.1,t⟩
 have hw:_n D E j w=c3 D E i j (_n D E i z) he:=by
   apply b4 D E j;rw [b6]
   have h1:_D D E j (_n D E j w)=m7 D E z.1 :=
     _cG (fun g:_H D j⟶V D E=>g w) (_7 D E j)
   have h2:_D D E i (_n D E i z)=m7 D E z.1 :=
     _cG (fun g:_H D i⟶V D E=>g z) (_7 D E i)
   exact h1.trans h2.symm
 rw [← hw]
 have y:_h D E j (_n D E j w)=ιU D E j (_r D j w) :=
   _cG (fun g:_H D j⟶_N D E j=>g w) (_I D E j)
 rw [y];congr 1;apply _sE
 have h1:(D.U j).1.ι (_r D j w)=qZ D z.1 :=
   _cG (fun g:_H D j⟶X=>g w) (_9 D j)
 exact h1.trans v
lemma l0 (i j:Fin D.m)
   (e:_p D E i) (y:_e D E i j) (hye:y.1=_h D E i e) :
   e∈_k D E i j:=by
 rw [← _w D E i j];change _h D E i e∈_e D E i j;rw [← hye];exact y.2
lemma S0 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens)
   (e:_p D E i) (he:e∈_k D E i j)
   (y:_e D E i j) (hyW:z6 D E i j y∈W) (hye:y.1=_h D E i e) :
   e∈_D D E i ⁻¹ᵁ (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W))):=by
 have w:y=⟨_h D E i e,⟨e,he,rfl⟩⟩:=_sE hye;rw [w] at hyW
 refine ⟨c3 D E i j e he,?_,b6 D E i j e he⟩
 change _h D E j (c3 D E i j e he)∈(_e D E j i).ι ''ᵁ W;rw [c4];exact ⟨z6 D E i j ⟨_h D E i e,⟨e,he,rfl⟩⟩,hyW,s6 D E i j e he⟩
lemma S1 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens)
   (e:_p D E i) (e':_p D E j)
   (he'j:e'∈_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W))
   (he':_D D E j e'=_D D E i e) :
   ∃ he:e∈_k D E i j,z6 D E i j ⟨_h D E i e,⟨e,he,rfl⟩⟩∈W:=by
 have he:e∈_k D E i j:=by
   change _D D E i e∈b9 D E j;rw [← he',← a3 D E j];exact ⟨e',rfl⟩
 have z:c3 D E i j e he=e':=b4 D E j ((b6 D E i j e he).trans he'.symm);have w:_h D E j e'∈(_e D E j i).ι ''ᵁ W:=he'j;rw [c4] at w
 rcases w with ⟨y',u,v⟩
 refine ⟨he,?_⟩
 have ht:z6 D E i j ⟨_h D E i e,⟨e,he,rfl⟩⟩=y' :=
   _sE ((s6 D E i j e he).trans ((_cG (_h D E j) z).trans v.symm))
 rw [ht];exact u
lemma M2 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   _h D E i ⁻¹' (Subtype.val '' (z6 D E i j ⁻¹' (W:Set (_e D E j i)))) =
     ((_D D E i ⁻¹ᵁ (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W)))) :
       Set (_p D E i)):=by
 ext e;rw [C3 (_h D E i) (z6 D E i j) (W:Set (_e D E j i)) e];change (∃ y:_e D E i j,z6 D E i j y∈W∧y.1=_h D E i e)↔e∈_D D E i ⁻¹ᵁ (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W)));rw [B1,a5];constructor
 · rintro ⟨y,hyW,hye⟩
   have hmem:=S0 D E i j W e
     (l0 D E i j e y hye) y hyW hye
   rw [B1,a5] at hmem;exact hmem
 · rintro ⟨e',he'j,he'⟩
   obtain ⟨he,hmem⟩:=S1 D E i j W e e' he'j he'
   exact ⟨⟨_h D E i e,⟨e,he,rfl⟩⟩,hmem,rfl⟩
lemma P9 (i j:Fin D.m):Continuous (z6 D E i j):=by
 rw [continuous_def];intro U hU;let W:(_e D E j i).toScheme.Opens:=⟨U,hU⟩
 let Ei:(_p D E i).Opens :=
   _D D E i ⁻¹ᵁ (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W)))
 have hpre:_h D E i ⁻¹' (Subtype.val '' (z6 D E i j ⁻¹' U))=(Ei:Set (_p D E i)):=M2 D E i j W
 have w:IsOpen (Subtype.val '' (z6 D E i j ⁻¹' U):Set (_N D E i)):=by
   rw [← isClosed_compl_iff]
   have z:(Subtype.val '' (z6 D E i j ⁻¹' U):Set (_N D E i))ᶜ =
       _h D E i '' (Ei:Set (_p D E i))ᶜ:=by
     ext y;constructor
     · intro hy
       obtain ⟨e,rfl⟩:=k6 D E i y
       refine ⟨e,fun he=>hy ?_,rfl⟩
       rw [← hpre] at he;exact he
     · rintro ⟨e,he,rfl⟩ hy
       apply he;rw [← hpre];exact hy
   rw [z];exact (Scheme.Hom.isClosedMap (_h D E i)) _ Ei.isOpen.isClosed_compl
 have heq:z6 D E i j ⁻¹' U=Subtype.val ⁻¹' (Subtype.val '' (z6 D E i j ⁻¹' U)):=(Set.preimage_image_eq _ Subtype.val_injective).symm;rw [heq];exact w.preimage continuous_subtype_val
def m1 (i j:Fin D.m) :
   (_e D E i j).toScheme.toTopCat⟶(_e D E j i).toScheme.toTopCat :=
 TopCat.ofHom ⟨z6 D E i j,P9 D E i j⟩
lemma i5 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens)
   (y:(_e D E i j).toScheme) :
   y∈(Opens.map (m1 D E i j)).obj W↔z6 D E i j y∈W :=
 Q8 (z6 D E i j) (P9 D E i j) W y
lemma _at (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   _D D E i ''ᵁ (_h D E i ⁻¹ᵁ
     ((_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W))) =
     _D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W)):=by
 ext v;change v∈_D D E i ''ᵁ (_h D E i ⁻¹ᵁ _)↔v∈_D D E j ''ᵁ (_h D E j ⁻¹ᵁ _);rw [a5,a5];constructor
 · rintro ⟨ei,y,rfl⟩
   rw [c4] at y
   rcases y with ⟨yi,m,w⟩
   rw [i5] at m;have f:ei∈_k D E i j:=l0 D E i j ei yi w;have o:yi=⟨_h D E i ei,⟨ei,f,rfl⟩⟩:=k2.mpr w;rw [o] at m
   refine ⟨c3 D E i j ei f,?_,b6 D E i j ei f⟩
   rw [c4];exact ⟨z6 D E i j ⟨_h D E i ei,⟨ei,f,rfl⟩⟩,m,s6 D E i j ei f⟩
 · rintro ⟨ej,t,rfl⟩
   rw [c4] at t
   rcases t with ⟨yj,h,u⟩
   have c:ej∈_k D E j i:=l0 D E j i ej yj u;have z:_h D E j ej∈_e D E j i:=⟨ej,c,rfl⟩;have p:yj=⟨_h D E j ej,z⟩:=k2.mpr u;rw [p] at h
   refine ⟨c3 D E j i ej c,?_,b6 D E j i ej c⟩
   rw [c4]
   refine ⟨z6 D E j i ⟨_h D E j ej,z⟩,?_,s6 D E j i ej c⟩
   exact (i5 D E i j W _).mpr (by rw [U7 D E j i];exact h)
lemma _as (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   (D.U i).1.ι ''ᵁ (ιU D E i ⁻¹ᵁ
     ((_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W))) =
     (D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W)):=by
 ext x;change x∈(D.U i).1.ι ''ᵁ (ιU D E i ⁻¹ᵁ _)↔x∈(D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ _);rw [a5,a5];constructor
 · rintro ⟨ui,v,rfl⟩
   rw [c4] at v
   rcases v with ⟨yi,m,w⟩
   rw [i5] at m
   have hui:ui∈_T D i j:=by
     rw [← a7 D E i j];change ιU D E i ui∈_e D E i j;rw [← w];exact yi.2
   have y:ιU D E i ui∈_e D E i j:=(SetLike.ext_iff.mp (a7 D E i j) ui).mpr hui;have o:yi=⟨ιU D E i ui,y⟩:=k2.mpr w;rw [o] at m
   refine ⟨⟨ui.1,hui⟩,?_,(b8 (D.U j).1 ⟨ui.1,hui⟩).trans (b8 (D.U i).1 ui).symm⟩
   rw [c4];exact ⟨z6 D E i j ⟨ιU D E i ui,y⟩,m,_aA D E i j ui hui⟩
 · rintro ⟨uj,t,rfl⟩
   rw [c4] at t
   rcases t with ⟨yj,h,u⟩
   have f:uj∈_T D j i:=by
     rw [← a7 D E j i];change ιU D E j uj∈_e D E j i;rw [← u];exact yj.2
   have z:ιU D E j uj∈_e D E j i:=(SetLike.ext_iff.mp (a7 D E j i) uj).mpr f;have p:yj=⟨ιU D E j uj,z⟩:=k2.mpr u;rw [p] at h
   refine ⟨⟨uj.1,f⟩,?_,(b8 (D.U i).1 ⟨uj.1,f⟩).trans (b8 (D.U j).1 uj).symm⟩
   rw [c4]
   refine ⟨z6 D E j i ⟨ιU D E j uj,z⟩,?_,_aA D E j i uj f⟩
   exact (i5 D E i j W _).mpr (by rw [U7 D E j i];exact h)
lemma _3 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   let Wj:(_N D E j).Opens:=(_e D E j i).ι ''ᵁ W;let Wi:(_N D E i).Opens:=(_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W)
   (_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi)=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj)) ∧
   ((D.U i).1.ι ''ᵁ (ιU D E i ⁻¹ᵁ Wi)=(D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ Wj)) ∧
   (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj) ≤ b9 D E i) ∧
   (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj) ≤ b9 D E j) ∧
   ((D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ Wj) ≤ (D.U i).1) ∧
   ((D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ Wj) ≤ (D.U j).1):=by
 intro Wj Wi
 have z:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi)=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj) :=
   _at D E i j W
 have w:(D.U i).1.ι ''ᵁ (ιU D E i ⁻¹ᵁ Wi)=(D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ Wj) :=
   _as D E i j W
 refine ⟨z,w,?_,?_,?_,?_⟩
 · rw [← z,← a3 D E i];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 · rw [← a3 D E j];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 · rw [← w];intro x hx;rw [c4] at hx;rcases hx with ⟨u,_,rfl⟩;exact u.2
 · intro x hx;rw [c4] at hx;rcases hx with ⟨u,_,rfl⟩;exact u.2
def a4 (i:Fin D.m) (W:(_N D E i).Opens)
   (WV:(V D E).Opens) (hWV:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ W)=WV) :
   Γ(_N D E i,W)⟶Γ(V D E,WV) :=
 have hle:WV ≤ (_D D E i).opensRange:=by
   rw [← hWV];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 have hpre:_D D E i ⁻¹ᵁ WV=_h D E i ⁻¹ᵁ W:=by
   ext e;constructor
   · intro h;rw [← hWV] at h;rcases h with ⟨e',he',hEq⟩
     rwa [← b4 D E i hEq]
   · intro h;rw [← hWV];exact ⟨e,h,rfl⟩
 haveI:IsIso ((_D D E i).app WV):=_J (_D D E i) hle
 (_h D E i).app W≫(_p D E i).presheaf.map (_eH hpre).op≫inv ((_D D E i).app WV)
lemma o6 (i:Fin D.m) (W:(_N D E i).Opens)
   (WV:(V D E).Opens) (hWV:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ W)=WV) :
   _fJ (a4 D E i W WV hWV).hom:=by
 dsimp only [a4]
 have hle:WV ≤ (_D D E i).opensRange:=by
   rw [← hWV];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 have:IsIso ((_D D E i).app WV):=_J (_D D E i) hle
 have hpre:_D D E i ⁻¹ᵁ WV=_h D E i ⁻¹ᵁ W:=by
   ext e;constructor
   · intro h;rw [← hWV] at h;rcases h with ⟨e',he',hEq⟩
     rwa [← b4 D E i hEq]
   · intro h;rw [← hWV];exact ⟨e,h,rfl⟩
 have z:IsIso ((_p D E i).presheaf.map (_eH hpre).op):=((_p D E i).presheaf.mapIso (eqToIso hpre).op).isIso_hom;have w:=(D5 D E i W).1;have v:=((_iB _).mp z).1;have u:=((_iB (inv ((_D D E i).app WV))).mp inferInstance).1;exact u.comp (v.comp w)
lemma A8 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   let Wj:(_N D E j).Opens:=(_e D E j i).ι ''ᵁ W;let Wi:(_N D E i).Opens:=(_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W);let WV:(V D E).Opens:=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj);have hV:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi)=WV:=(_3 D E i j W).1
   ∀ c:Γ(_N D E j,Wj),
     ∃! c':Γ(_N D E i,Wi),a4 D E i Wi WV hV c'=a4 D E j Wj WV rfl c:=by
 intro Wj Wi WV hV c;have b:=_3 D E i j W;let WX:X.Opens:=(D.U j).1.ι ''ᵁ (ιU D E j ⁻¹ᵁ Wj);have hX:(D.U i).1.ι ''ᵁ (ιU D E i ⁻¹ᵁ Wi)=WX:=b.2.1
 have qu:WV ≤ (_D D E i).opensRange:=by rw [a3];exact b.2.2.1
 have qt:WV ≤ (_D D E j).opensRange:=by rw [a3];exact b.2.2.2.1
 have qm:WX ≤ (D.U i).1.ι.opensRange:=by
   rw [Scheme.Opens.opensRange_ι];exact b.2.2.2.2.1
 have qr:WX ≤ (D.U j).1.ι.opensRange:=by
   rw [Scheme.Opens.opensRange_ι];exact b.2.2.2.2.2
 have:IsIso ((_D D E i).app WV):=_J (_D D E i) qu
 have:IsIso ((_D D E j).app WV):=_J (_D D E j) qt
 have:IsIso ((D.U i).1.ι.app WX):=_J (D.U i).1.ι qm
 have:IsIso ((D.U j).1.ι.app WX):=_J (D.U j).1.ι qr
 have qc:_D D E i ⁻¹ᵁ WV=_h D E i ⁻¹ᵁ Wi:=by
   ext e;constructor
   · intro h;rw [← hV] at h;rcases h with ⟨e',he',hEq⟩
     rwa [← b4 D E i hEq]
   · intro h;rw [← hV];exact ⟨e,h,rfl⟩
 have m:_D D E j ⁻¹ᵁ WV=_h D E j ⁻¹ᵁ Wj:=by
   ext e;constructor
   · rintro ⟨e',he',hEq⟩;rwa [← b4 D E j hEq]
   · intro h;exact ⟨e,h,rfl⟩
 have qd:(D.U i).1.ι ⁻¹ᵁ WX=ιU D E i ⁻¹ᵁ Wi:=by
   ext u;constructor
   · intro h;rw [← hX] at h;rcases h with ⟨u',hu',hEq⟩
     rwa [← (D.U i).1.ι.isOpenEmbedding.injective hEq]
   · intro h;rw [← hX];exact ⟨u,h,rfl⟩
 have y:(D.U j).1.ι ⁻¹ᵁ WX=ιU D E j ⁻¹ᵁ Wj:=by
   ext u;constructor
   · rintro ⟨u',hu',hEq⟩;rwa [← (D.U j).1.ι.isOpenEmbedding.injective hEq]
   · intro h;exact ⟨u,h,rfl⟩
 let w:Γ(V D E,WV):=a4 D E j Wj WV rfl c
 let o:Γ(X,WX):=inv ((D.U j).1.ι.app WX)
   (((D.U j).1.toScheme).presheaf.map (_eH y).op ((ιU D E j).app Wj c))
 let ri:Γ(_p D E i,_h D E i ⁻¹ᵁ Wi):=(_p D E i).presheaf.map (_eH qc.symm).op ((_D D E i).app WV w);let ai:Γ((D.U i).1.toScheme,ιU D E i ⁻¹ᵁ Wi):=((D.U i).1.toScheme).presheaf.map (_eH qd.symm).op ((D.U i).1.ι.app WX o)
 have p:qZ D ⁻¹ᵁ WX=m7 D E ⁻¹ᵁ WV:=by
   ext z;constructor
   · rintro ⟨uj,wf,wd⟩
     have qz:z∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j:=by
       rw [← _M D j];change qZ D z∈(D.U j).1;rw [← wd];exact uj.2
     let zj:_H D j:=⟨z,qz⟩
     have qx:_r D j zj=uj:=by
       apply (D.U j).1.ι.isOpenEmbedding.injective;exact (_cG (fun g:_H D j⟶X=>g zj) (_9 D j)).trans wd.symm
     refine ⟨_n D E j zj,?_,?_⟩
     · change _h D E j (_n D E j zj)∈Wj
       have h1:_h D E j (_n D E j zj)=ιU D E j uj:=by
         rw [← qx];exact _cG (fun g:_H D j⟶_N D E j=>g zj) (_I D E j)
       rw [h1];exact wf
     · exact _cG (fun g:_H D j⟶V D E=>g zj) (_7 D E j)
   · rintro ⟨ej,wg,wc⟩
     have qz:z∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j:=by
       rw [← x7 D E j];change m7 D E z∈b9 D E j;rw [← wc,← a3 D E j];exact ⟨ej,rfl⟩
     let zj:_H D j:=⟨z,qz⟩
     have qn:_n D E j zj=ej:=by
       apply b4 D E j;exact (_cG (fun g:_H D j⟶V D E=>g zj) (_7 D E j)).trans wc.symm
     refine ⟨_r D j zj,?_,?_⟩
     · change ιU D E j (_r D j zj)∈Wj
       have h1:ιU D E j (_r D j zj)=_h D E j ej:=by
         rw [← qn];exact (_cG (fun g:_H D j⟶_N D E j=>g zj) (_I D E j)).symm
       rw [h1];exact wg
     · exact _cG (fun g:_H D j⟶X=>g zj) (_9 D j)
 have qq:∀ l:Fin D.m,(WV ≤ b9 D E l)→m7 D E ⁻¹ᵁ WV ≤ pZ D ⁻¹ᵁ _d k (Fin D.m) D.n l:=by
   intro l hle z hz;rw [← x7 D E l];exact hle hz
 have qs:(Z D).presheaf.map (_eH p).op ((m7 D E).app WV w)=(qZ D).app WX o:=by
   let ιZj:=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j).ι
   have qo:qZ D ⁻¹ᵁ WX ≤ ιZj.opensRange:=by
     rw [Scheme.Opens.opensRange_ι,p];exact qq j b.2.2.2.1
   have:IsIso (ιZj.app (qZ D ⁻¹ᵁ WX)):=_J ιZj qo
   apply ((_iB (ιZj.app (qZ D ⁻¹ᵁ WX))).mp inferInstance).1
   have t:ιZj ⁻¹ᵁ (m7 D E ⁻¹ᵁ WV)=_n D E j ⁻¹ᵁ (_D D E j ⁻¹ᵁ WV) :=
     _Z (_n D E j) (_D D E j) ιZj (m7 D E)
       (_7 D E j) WV
   have v:ιZj ⁻¹ᵁ (qZ D ⁻¹ᵁ WX)=_r D j ⁻¹ᵁ ((D.U j).1.ι ⁻¹ᵁ WX) :=
     _Z (_r D j) (D.U j).1.ι ιZj (qZ D) (_9 D j) WX
   have f:_r D j ⁻¹ᵁ (ιU D E j ⁻¹ᵁ Wj)=_n D E j ⁻¹ᵁ (_h D E j ⁻¹ᵁ Wj) :=
     _Z (_n D E j) (_h D E j) (_r D j) (ιU D E j)
       (_I D E j) Wj
   have hnat_ιZ:=ιZj.naturality (_eH p).op
   have qb:=_X (_n D E j) (_D D E j) ιZj (m7 D E)
     (_7 D E j) WV t
   have qa:=_X (_r D j) (D.U j).1.ι ιZj (qZ D)
     (_9 D j) WX v
   have qh:=_X (_n D E j) (_h D E j) (_r D j) (ιU D E j)
     (_I D E j) Wj f
   have qy:ιZj.app (qZ D ⁻¹ᵁ WX) ((Z D).presheaf.map (_eH p).op ((m7 D E).app WV w)) =
       (_H D j).presheaf.map (_eH (by rw [v,y,f] :
         ιZj ⁻¹ᵁ (qZ D ⁻¹ᵁ WX)=_n D E j ⁻¹ᵁ (_h D E j ⁻¹ᵁ Wj))).op
         ((_n D E j).app (_h D E j ⁻¹ᵁ Wj) ((_h D E j).app Wj c)):=by
     have h1:ιZj.app (qZ D ⁻¹ᵁ WX) ((Z D).presheaf.map (_eH p).op ((m7 D E).app WV w)) =
         (_H D j).presheaf.map (_eH (by rw [p] :
           ιZj ⁻¹ᵁ (qZ D ⁻¹ᵁ WX)=ιZj ⁻¹ᵁ (m7 D E ⁻¹ᵁ WV))).op
           (ιZj.app (m7 D E ⁻¹ᵁ WV) ((m7 D E).app WV w)) :=
       _cG (fun g=>g ((m7 D E).app WV w)) hnat_ιZ
     rw [h1];have h2:=_cG (fun g=>g w) qb.symm
     change ιZj.app (m7 D E ⁻¹ᵁ WV) ((m7 D E).app WV w) =
       (_H D j).presheaf.map (_eH t).op
         ((_n D E j).app (_D D E j ⁻¹ᵁ WV) ((_D D E j).app WV w)) at h2
     rw [h2]
     have ql:(_D D E j).app WV w=(_p D E j).presheaf.map (_eH m).op ((_h D E j).app Wj c):=by
       dsimp only [w,a4]
       exact _cG (fun g=>g ((_p D E j).presheaf.map (_eH m).op ((_h D E j).app Wj c)))
         (_iH ((_D D E j).app WV))
     rw [ql];have qe:=(_n D E j).naturality (_eH m).op;have h3:=_cG (fun g=>g ((_h D E j).app Wj c)) qe
     change (_n D E j).app (_D D E j ⁻¹ᵁ WV)
         ((_p D E j).presheaf.map (_eH m).op ((_h D E j).app Wj c)) =
       (_H D j).presheaf.map (_eH (by rw [m] :
         _n D E j ⁻¹ᵁ (_D D E j ⁻¹ᵁ WV)=_n D E j ⁻¹ᵁ (_h D E j ⁻¹ᵁ Wj))).op
         ((_n D E j).app (_h D E j ⁻¹ᵁ Wj) ((_h D E j).app Wj c)) at h3
     rw [h3,_P,_P]
   have wa:ιZj.app (qZ D ⁻¹ᵁ WX) ((qZ D).app WX o) =
       (_H D j).presheaf.map (_eH (by rw [v,y] :
         ιZj ⁻¹ᵁ (qZ D ⁻¹ᵁ WX)=_r D j ⁻¹ᵁ (ιU D E j ⁻¹ᵁ Wj))).op
         ((_r D j).app (ιU D E j ⁻¹ᵁ Wj) ((ιU D E j).app Wj c)):=by
     have h2:=_cG (fun g=>g o) qa.symm
     change ιZj.app (qZ D ⁻¹ᵁ WX) ((qZ D).app WX o) =
       (_H D j).presheaf.map (_eH v).op
         ((_r D j).app ((D.U j).1.ι ⁻¹ᵁ WX) ((D.U j).1.ι.app WX o)) at h2
     rw [h2]
     have qp:(D.U j).1.ι.app WX o=((D.U j).1.toScheme).presheaf.map (_eH y).op ((ιU D E j).app Wj c) :=
       _cG (fun g=>g (((D.U j).1.toScheme).presheaf.map (_eH y).op ((ιU D E j).app Wj c)))
         (_iH ((D.U j).1.ι.app WX))
     rw [qp];have qf:=(_r D j).naturality (_eH y).op;have h3:=_cG (fun g=>g ((ιU D E j).app Wj c)) qf
     change (_r D j).app ((D.U j).1.ι ⁻¹ᵁ WX)
         (((D.U j).1.toScheme).presheaf.map (_eH y).op ((ιU D E j).app Wj c)) =
       (_H D j).presheaf.map (_eH (by rw [y] :
         _r D j ⁻¹ᵁ ((D.U j).1.ι ⁻¹ᵁ WX)=_r D j ⁻¹ᵁ (ιU D E j ⁻¹ᵁ Wj))).op
         ((_r D j).app (ιU D E j ⁻¹ᵁ Wj) ((ιU D E j).app Wj c)) at h3
     rw [h3,_P]
   rw [qy,wa];have we:=_cG (fun g=>g c) qh
   change (_H D j).presheaf.map (_eH f).op
       ((_n D E j).app (_h D E j ⁻¹ᵁ Wj) ((_h D E j).app Wj c)) =
     (_r D j).app (ιU D E j ⁻¹ᵁ Wj) ((ιU D E j).app Wj c) at we
   rw [← we,_P]
 have qg:∃ c':Γ(_N D E i,Wi),(_h D E i).app Wi c'=ri:=by
   rw [(D5 D E i Wi).2 ri]
   refine ⟨ai,?_⟩
   let ιZi:=(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι
   have t:ιZi ⁻¹ᵁ (m7 D E ⁻¹ᵁ WV)=_n D E i ⁻¹ᵁ (_D D E i ⁻¹ᵁ WV) :=
     _Z (_n D E i) (_D D E i) ιZi (m7 D E)
       (_7 D E i) WV
   have v:ιZi ⁻¹ᵁ (qZ D ⁻¹ᵁ WX)=_r D i ⁻¹ᵁ ((D.U i).1.ι ⁻¹ᵁ WX) :=
     _Z (_r D i) (D.U i).1.ι ιZi (qZ D) (_9 D i) WX
   have qv:_r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Wi)=_n D E i ⁻¹ᵁ (_h D E i ⁻¹ᵁ Wi) :=
     _Z (_n D E i) (_h D E i) (_r D i) (ιU D E i)
       (_I D E i) Wi
   have qb:=_X (_n D E i) (_D D E i) ιZi (m7 D E)
     (_7 D E i) WV t
   have qa:=_X (_r D i) (D.U i).1.ι ιZi (qZ D)
     (_9 D i) WX v
   have hnat_ιZ:=ιZi.naturality (_eH p).op;have qe:=(_n D E i).naturality (_eH qc.symm).op;have qf:=(_r D i).naturality (_eH qd.symm).op
   have qi:(_n D E i).app (_h D E i ⁻¹ᵁ Wi) ri =
       (_H D i).presheaf.map (_eH (by rw [qc] :
         _n D E i ⁻¹ᵁ (_h D E i ⁻¹ᵁ Wi)=_n D E i ⁻¹ᵁ (_D D E i ⁻¹ᵁ WV))).op
         ((_n D E i).app (_D D E i ⁻¹ᵁ WV) ((_D D E i).app WV w)) :=
     _cG (fun g=>g ((_D D E i).app WV w)) qe
   have qj:(_r D i).app (ιU D E i ⁻¹ᵁ Wi) ai =
       (_H D i).presheaf.map (_eH (by rw [qd] :
         _r D i ⁻¹ᵁ (ιU D E i ⁻¹ᵁ Wi)=_r D i ⁻¹ᵁ ((D.U i).1.ι ⁻¹ᵁ WX))).op
         ((_r D i).app ((D.U i).1.ι ⁻¹ᵁ WX) ((D.U i).1.ι.app WX o)) :=
     _cG (fun g=>g ((D.U i).1.ι.app WX o)) qf
   rw [qi,qj]
   have wb:(_n D E i).app (_D D E i ⁻¹ᵁ WV) ((_D D E i).app WV w)=(_H D i).presheaf.map (_eH t.symm).op (ιZi.app (m7 D E ⁻¹ᵁ WV) ((m7 D E).app WV w)):=by
     have h1:=_cG (fun g=>g w) qb
     change (_H D i).presheaf.map (_eH t).op
         ((_n D E i).app (_D D E i ⁻¹ᵁ WV) ((_D D E i).app WV w)) =
       ιZi.app (m7 D E ⁻¹ᵁ WV) ((m7 D E).app WV w) at h1
     rw [← h1,l9]
   have qw:(_r D i).app ((D.U i).1.ι ⁻¹ᵁ WX) ((D.U i).1.ι.app WX o)=(_H D i).presheaf.map (_eH v.symm).op (ιZi.app (qZ D ⁻¹ᵁ WX) ((qZ D).app WX o)):=by
     have h1:=_cG (fun g=>g o) qa
     change (_H D i).presheaf.map (_eH v).op
         ((_r D i).app ((D.U i).1.ι ⁻¹ᵁ WX) ((D.U i).1.ι.app WX o)) =
       ιZi.app (qZ D ⁻¹ᵁ WX) ((qZ D).app WX o) at h1
     rw [← h1,l9]
   rw [wb,qw,← qs]
   have hιZ_v:ιZi.app (qZ D ⁻¹ᵁ WX) ((Z D).presheaf.map (_eH p).op ((m7 D E).app WV w)) =
       (_H D i).presheaf.map (_eH (by rw [p] :
         ιZi ⁻¹ᵁ (qZ D ⁻¹ᵁ WX)=ιZi ⁻¹ᵁ (m7 D E ⁻¹ᵁ WV))).op
         (ιZi.app (m7 D E ⁻¹ᵁ WV) ((m7 D E).app WV w)) :=
     _cG (fun g=>g ((m7 D E).app WV w)) hnat_ιZ
   rw [hιZ_v,_P,_P,
     _P,_P]
 obtain ⟨c',hc'⟩:=qg
 have qk:a4 D E i Wi WV hV c'=w:=by
   dsimp only [a4]
   change inv ((_D D E i).app WV)
     ((_p D E i).presheaf.map (_eH qc).op ((_h D E i).app Wi c'))=w
   rw [hc'];dsimp only [ri];rw [l9];exact _cG (fun g=>g w) (_hI ((_D D E i).app WV))
 exact ⟨c',qk,fun c'' hc''=>o6 D E i Wi WV hV (hc''.trans qk.symm)⟩
def z7 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   Γ((_e D E j i).toScheme,W) ⟶
     Γ((_e D E i j).toScheme,(Opens.map (m1 D E i j)).obj W) :=
 let Wj:(_N D E j).Opens:=(_e D E j i).ι ''ᵁ W;let Wi:(_N D E i).Opens:=(_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W);let WV:(V D E).Opens:=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj);have hV:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi)=WV:=(_3 D E i j W).1;let f:Γ(_N D E j,Wj)→Γ(_N D E i,Wi):=fun c=>Classical.choose (A8 D E i j W c).exists;have hf:∀ c,a4 D E i Wi WV hV (f c)=a4 D E j Wj WV rfl c:=fun c=>Classical.choose_spec (A8 D E i j W c).exists;have hinj:=o6 D E i Wi WV hV
 S3 (R:=Γ(_N D E j,Wj)) (S:=Γ(_N D E i,Wi)) f
   (hinj ((hf 1).trans (by rw [map_one,map_one])))
   (fun a b=>hinj ((hf (a*b)).trans (by rw [map_mul,map_mul,← hf a,← hf b])))
   (hinj ((hf 0).trans (by rw [map_zero,map_zero])))
   (fun a b=>hinj ((hf (a+b)).trans (by rw [map_add,map_add,← hf a,← hf b])))
lemma H9 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens)
   (c:Γ((_e D E j i).toScheme,W)) :
   a4 D E i ((_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W))
       (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W)))
       (_3 D E i j W).1 (z7 D E i j W c) =
     a4 D E j ((_e D E j i).ι ''ᵁ W)
       (_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W))) rfl c :=
 Classical.choose_spec (A8 D E i j W c).exists
lemma C7 (i:Fin D.m) (W:(_N D E i).Opens)
   (WV:(V D E).Opens) (hWV:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ W)=WV)
   (hpre:_D D E i ⁻¹ᵁ WV=_h D E i ⁻¹ᵁ W) :
   a4 D E i W WV hWV≫(_D D E i).app WV=(_h D E i).app W≫(_p D E i).presheaf.map (_eH hpre).op:=by
 dsimp only [a4]
 have hle:WV ≤ (_D D E i).opensRange:=by
   rw [← hWV];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 have:IsIso ((_D D E i).app WV):=_J (_D D E i) hle
 rw [_cA,_cA,_iH,_cC]
lemma _al (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens)
   (WV:(V D E).Opens)
   (hVj:_D D E j ''ᵁ (_h D E j ⁻¹ᵁ ((_e D E j i).ι ''ᵁ W))=WV)
   (hVi:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ ((_e D E i j).ι ''ᵁ
     ((Opens.map (m1 D E i j)).obj W)))=WV)
   (c:Γ((_e D E j i).toScheme,W)) :
   a4 D E i ((_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W))
       WV hVi (z7 D E i j W c) =
     a4 D E j ((_e D E j i).ι ''ᵁ W) WV hVj c:=by
 subst hVj;exact H9 D E i j W c
lemma r3 (i:Fin D.m) {W₁ W₂:(_N D E i).Opens} (hW:W₁ ≤ W₂)
   {WV₁ WV₂:(V D E).Opens} (hWV₁:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ W₁)=WV₁)
   (hWV₂:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ W₂)=WV₂) (hWV:WV₁ ≤ WV₂) :
   (_N D E i).presheaf.map (_hO hW).op≫a4 D E i W₁ WV₁ hWV₁=a4 D E i W₂ WV₂ hWV₂≫(V D E).presheaf.map (_hO hWV).op:=by
 have hle₁:WV₁ ≤ (_D D E i).opensRange:=by
   rw [← hWV₁];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 have hle₂:WV₂ ≤ (_D D E i).opensRange:=by
   rw [← hWV₂];rintro _ ⟨e,_,rfl⟩;exact ⟨e,rfl⟩
 have:IsIso ((_D D E i).app WV₁):=_J (_D D E i) hle₁
 have:IsIso ((_D D E i).app WV₂):=_J (_D D E i) hle₂
 have:Mono ((_D D E i).app WV₁):=inferInstance
 apply (_cM ((_D D E i).app WV₁)).mp;dsimp only [a4];rw [_cA,_cA,_cA,_iH,_cC];have z:=(_D D E i).naturality (_hO hWV).op;rw [_cA,_cA,_cA,z,← _cA (inv ((_D D E i).app WV₂)),_iH,_cI];have w:=(_h D E i).naturality (_hO hW).op;rw [← _cA,w,_cA,← _fC,← _fC];congr 2
def u8 (i j:Fin D.m) :
   (_e D E i j).toScheme.toPresheafedSpace⟶(_e D E j i).toScheme.toPresheafedSpace where
 base:=m1 D E i j
 c :=
   { app:=fun W=>z7 D E i j W.unop
     naturality:=fun {W₂ W₁} h=>by
       let W₁':=W₁.unop;let W₂':=W₂.unop;have hle:W₁' ≤ W₂':=leOfHom h.unop;let Wj₁:=(_e D E j i).ι ''ᵁ W₁';let Wj₂:=(_e D E j i).ι ''ᵁ W₂';let Wi₁:=(_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W₁');let Wi₂:=(_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W₂');let WV₁:=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj₁);let WV₂:=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj₂);have hVj:Wj₁ ≤ Wj₂:=M7 (_e D E j i) hle;have hVi:Wi₁ ≤ Wi₂:=M7 (_e D E i j) (Y8 (m1 D E i j) hle);have hWV:WV₁ ≤ WV₂:=F1 (_D D E j) (_h D E j) hVj;ext c;apply o6 D E i Wi₁ WV₁ (_3 D E i j W₁').1
       change a4 D E i Wi₁ WV₁ (_3 D E i j W₁').1 (z7 D E i j W₁'
           ((_N D E j).presheaf.map (_hO hVj).op c)) =
         a4 D E i Wi₁ WV₁ (_3 D E i j W₁').1
           ((_N D E i).presheaf.map (_hO hVi).op (z7 D E i j W₂' c))
       have u:a4 D E i Wi₁ WV₁ (_3 D E i j W₁').1
           (z7 D E i j W₁' ((_N D E j).presheaf.map (_hO hVj).op c)) =
           a4 D E j Wj₁ WV₁ rfl ((_N D E j).presheaf.map (_hO hVj).op c) :=
         H9 D E i j W₁' ((_N D E j).presheaf.map (_hO hVj).op c)
       have v:a4 D E i Wi₂ WV₂ (_3 D E i j W₂').1 (z7 D E i j W₂' c)=a4 D E j Wj₂ WV₂ rfl c:=H9 D E i j W₂' c;rw [u];have w:=_cG (fun g=>g c) (r3 D E j hVj rfl rfl hWV)
       have z:=_cG (fun g=>g (z7 D E i j W₂' c))
         (r3 D E i hVi (_3 D E i j W₁').1
           (_3 D E i j W₂').1 hWV)
       change a4 D E j Wj₁ WV₁ rfl ((_N D E j).presheaf.map (_hO hVj).op c)=(V D E).presheaf.map (_hO hWV).op (a4 D E j Wj₂ WV₂ rfl c) at w
       change a4 D E i Wi₁ WV₁ (_3 D E i j W₁').1
           ((_N D E i).presheaf.map (_hO hVi).op (z7 D E i j W₂' c)) =
         (V D E).presheaf.map (_hO hWV).op
           (a4 D E i Wi₂ WV₂ (_3 D E i j W₂').1 (z7 D E i j W₂' c)) at z
       rw [w,z,v] }
lemma Y4 (i:Fin D.m) :
   u8 D E i i=𝟙 (_e D E i i).toScheme.toPresheafedSpace:=by
 let t:(_e D E i i).toScheme.toPresheafedSpace ⟶
     (_e D E i i).toScheme.toPresheafedSpace:=𝟙 _
 have hbase:(u8 D E i i).base=t.base:=by
   ext y;exact _ab D E i y
 apply PresheafedSpace.Hom.ext (u8 D E i i) t hbase;apply NatTrans.ext;ext W x;let W':=W.unop;let Wi:=(_e D E i i).ι ''ᵁ W';let WV:=_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi)
 have v:(Opens.map (m1 D E i i)).obj W'=W':=by
   ext y;change y∈(Opens.map (m1 D E i i)).obj W'↔y∈W';rw [i5,_ab D E i y];exact Iff.rfl
 apply o6 D E i Wi WV rfl
 have z:Wi ≤ (_e D E i i).ι ''ᵁ ((Opens.map (m1 D E i i)).obj W'):=by
   rw [v]
 have w:=_cG (fun g=>g (z7 D E i i W' x))
   (r3 D E i z rfl (_3 D E i i W').1 le_rfl)
 change a4 D E i Wi WV rfl _=(V D E).presheaf.map (_hO le_rfl).op _ at w
 have u:(V D E).presheaf.map (_hO (le_refl WV)).op=𝟙 _:=by
   exact CategoryTheory.Functor.map_id _ _
 rw [u] at w;exact w.trans (H9 D E i i W' x)
lemma S7 (i j:Fin D.m) :
   u8 D E i j≫u8 D E j i=𝟙 (_e D E i j).toScheme.toPresheafedSpace:=by
 refine J2 (u8 D E i j) (u8 D E j i)
   (fun y=>U7 D E i j y) fun W' x=>?_
 let Wi:=(_e D E i j).ι ''ᵁ W';let Wj:=(_e D E j i).ι ''ᵁ ((Opens.map (m1 D E j i)).obj W');let WV:=_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi);have p:_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj)=WV:=(_3 D E j i W').1
 have z:(Opens.map (m1 D E i j)).obj
     ((Opens.map (m1 D E j i)).obj W')=W':=by
   ext y
   exact (i5 D E i j _ y).trans
     ((i5 D E j i W' (z6 D E i j y)).trans (by rw [U7 D E i j y];exact Iff.rfl))
 have u:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ ((_e D E i j).ι ''ᵁ
     ((Opens.map (m1 D E i j)).obj
       ((Opens.map (m1 D E j i)).obj W'))))=WV:=by
   rw [z]
 have c:=H9 D E j i W' x
 have m:=_al D E i j ((Opens.map (m1 D E j i)).obj W')
   WV p u (z7 D E j i W' x)
 have w:Wi ≤ (_e D E i j).ι ''ᵁ
     ((Opens.map (m1 D E i j)).obj
       ((Opens.map (m1 D E j i)).obj W')):=by
   rw [z]
 have o:a4 D E i Wi WV rfl
     ((_e D E i j).toScheme.presheaf.map (_eH z.symm).op
       (z7 D E i j ((Opens.map (m1 D E j i)).obj W') (z7 D E j i W' x))) =
     a4 D E i Wi WV rfl x:=by
   have v:=_cG (fun g=>g (z7 D E i j _ (z7 D E j i W' x)))
     (r3 D E i w rfl u le_rfl)
   change a4 D E i Wi WV rfl ((_N D E i).presheaf.map (_hO w).op _)=(V D E).presheaf.map (_hO le_rfl).op _ at v
   have h:(V D E).presheaf.map (_hO (le_refl WV)).op=𝟙 _:=by
     exact CategoryTheory.Functor.map_id _ _
   rw [h] at v;have t:(_e D E i j).toScheme.presheaf.map (_eH z.symm).op=(_N D E i).presheaf.map (_hO w).op:=J3 (_e D E i j) z w
   have f:(_e D E i j).toScheme.presheaf.map (_eH z.symm).op
         (z7 D E i j ((Opens.map (m1 D E j i)).obj W') (z7 D E j i W' x)) =
       (_N D E i).presheaf.map (_hO w).op
         (z7 D E i j ((Opens.map (m1 D E j i)).obj W') (z7 D E j i W' x)) :=
     _cG (fun g=>g (z7 D E i j _ (z7 D E j i W' x))) t
   exact (_cG (a4 D E i Wi WV rfl) f).trans
     (v.trans (by change a4 D E i _ WV u _=_;rw [m,c]))
 exact o6 D E i Wi WV rfl o
def z0 (i j:Fin D.m) :
   (_e D E i j).toScheme⟶(_e D E j i).toScheme :=
 P0 (u8 D E i j) (u8 D E j i)
   (S7 D E i j) (S7 D E j i)
lemma X9 (i j:Fin D.m) (y:(_e D E i j).toScheme) :
   z0 D E i j y=z6 D E i j y:=rfl
lemma L0 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens) :
   z0 D E i j ⁻¹ᵁ W=(Opens.map (m1 D E i j)).obj W:=rfl
lemma Y5 (i j:Fin D.m) (W:(_e D E j i).toScheme.Opens)
   (c:Γ((_e D E j i).toScheme,W)) :
   (_e D E i j).toScheme.presheaf.map (_eH (L0 D E i j W).symm).op
     ((z0 D E i j).app W c)=z7 D E i j W c :=
 j1 _ _
lemma _ak (i j:Fin D.m) (e:(_k D E i j).toScheme)
   (y:(_e D E i j).toScheme)
   (hy:(_e D E i j).ι y=_h D E i ((_k D E i j).ι e)) :
   (_e D E j i).ι (z0 D E i j y) =
     _h D E j (c3 D E i j ((_k D E i j).ι e) e.2):=by
 have hy':y=⟨_h D E i e.1,⟨e.1,e.2,rfl⟩⟩:=_sE hy;rw [X9,hy'];exact (b8 (_e D E j i) _).trans (s6 D E i j e.1 e.2)
lemma _aB (i:Fin D.m):z0 D E i i=𝟙 (_e D E i i).toScheme:=by
 apply Scheme.Hom.ext';apply LocallyRingedSpace.Hom.ext';exact Y4 D E i
def l6 (i j:Fin D.m) :
   (_k D E i j).toScheme≅(_k D E j i).toScheme :=
 isoOfRangeEq ((_k D E i j).ι≫_D D E i)
   ((_k D E j i).ι≫_D D E j) (by
     ext v;constructor
     · rintro ⟨e,rfl⟩
       exact ⟨⟨c3 D E i j e.1 e.2,t9 D E i j e.1 e.2⟩,b6 D E i j e.1 e.2⟩
     · rintro ⟨e,rfl⟩
       exact ⟨⟨c3 D E j i e.1 e.2,t9 D E j i e.1 e.2⟩,b6 D E j i e.1 e.2⟩)
def O7 (i j:Fin D.m) :
   (_T D i j).toScheme≅(_T D j i).toScheme :=
 isoOfRangeEq ((_T D i j).ι≫(D.U i).1.ι)
   ((_T D j i).ι≫(D.U j).1.ι) (by
     ext x;constructor
     · rintro ⟨u,rfl⟩;exact ⟨⟨⟨u.1.1,u.2⟩,u.1.2⟩,rfl⟩
     · rintro ⟨u,rfl⟩;exact ⟨⟨⟨u.1.1,u.2⟩,u.1.2⟩,rfl⟩)
lemma v0 (i j:Fin D.m) :
   let p_ij:(_k D E i j).toScheme⟶(_e D E i j).toScheme:=(_q (_w D E i j).symm).hom≫(_h D E i ∣_ _e D E i j);let z:(_k D E j i).toScheme⟶(_e D E j i).toScheme:=(_q (_w D E j i).symm).hom≫(_h D E j ∣_ _e D E j i)
   p_ij≫z0 D E i j=(l6 D E i j).hom≫z:=by
 intro p_ij z;let eFlip:=l6 D E i j
 have b:∀ e:(_k D E i j).toScheme,(_k D E j i).ι (eFlip.hom e)=c3 D E i j ((_k D E i j).ι e) e.2:=by
   intro e;apply b4 D E j
   have hfac:eFlip.hom≫(_k D E j i).ι≫_D D E j=(_k D E i j).ι≫_D D E i :=
     _iF _ _ _
   have h1:=_cG (fun g:(_k D E i j).toScheme⟶V D E=>g e) hfac
   rw [_8 eFlip.hom ((_k D E j i).ι≫_D D E j),
     _8 (_k D E j i).ι (_D D E j),
     _8 (_k D E i j).ι (_D D E i)] at h1
   exact h1.trans (b6 D E i j e.1 e.2).symm
 have p:∀ e:(_k D E i j).toScheme,(_e D E i j).ι (p_ij e)=_h D E i ((_k D E i j).ι e):=fun e=>x1 (_h D E i) (_w D E i j) e;have u:∀ e:(_k D E j i).toScheme,(_e D E j i).ι (z e)=_h D E j ((_k D E j i).ι e):=fun e=>x1 (_h D E j) (_w D E j i) e
 have hbase:∀ e:(_k D E i j).toScheme,(p_ij≫z0 D E i j) e=(eFlip.hom≫z) e:=by
   intro e;apply o7
   rw [_8 p_ij (z0 D E i j),_8 eFlip.hom z,
     _ak D E i j e (p_ij e) (p e),u (eFlip.hom e),b e]
 apply u2 hbase;intro W;let Wj:(_N D E j).Opens:=(_e D E j i).ι ''ᵁ W;let Wi:(_N D E i).Opens:=(_e D E i j).ι ''ᵁ ((Opens.map (m1 D E i j)).obj W);let WV:(V D E).Opens:=_D D E j ''ᵁ (_h D E j ⁻¹ᵁ Wj);have hV:_D D E i ''ᵁ (_h D E i ⁻¹ᵁ Wi)=WV:=(_3 D E i j W).1
 have qg:WV ≤ (_D D E i).opensRange:=by
   rw [a3];exact (_3 D E i j W).2.2.1
 have qf:WV ≤ (_D D E j).opensRange:=by
   rw [a3];exact (_3 D E i j W).2.2.2.1
 have:IsIso ((_D D E i).app WV):=_J (_D D E i) qg
 have:IsIso ((_D D E j).app WV):=_J (_D D E j) qf
 ext c;have qk:a4 D E i Wi WV hV (z7 D E i j W c)=a4 D E j Wj WV rfl c:=H9 D E i j W c
 have qd:eFlip.hom≫(_k D E j i).ι≫_D D E j=(_k D E i j).ι≫_D D E i :=
   _iF _ _ _
 have hp_ij_ι:p_ij≫(_e D E i j).ι=(_k D E i j).ι≫_h D E i:=by
   dsimp only [p_ij];rw [_cA,_mR,← _cA,_x]
 have hp_ji_ι:z≫(_e D E j i).ι=(_k D E j i).ι≫_h D E j:=by
   dsimp only [z];rw [_cA,_mR,← _cA,_x]
 have t:((_k D E i j).ι≫_D D E i) ⁻¹ᵁ WV=p_ij ⁻¹ᵁ ((Opens.map (m1 D E i j)).obj W):=by
   ext e
   rw [a0,a0,
     _8 (_k D E i j).ι (_D D E i),
     ← hV,a5]
   constructor
   · rintro ⟨e',he',hEq⟩
     have qa:e'=(_k D E i j).ι e:=b4 D E i hEq;rw [qa] at he';rw [s8] at he'
     rcases he' with ⟨y,hy,hye⟩
     have qh:p_ij e=y:=o7 ((p e).trans hye.symm);rw [qh];exact hy
   · intro h
     refine ⟨(_k D E i j).ι e,?_,rfl⟩
     rw [s8];exact ⟨p_ij e,h,p e⟩
 have v:((_k D E j i).ι≫_D D E j) ⁻¹ᵁ WV=z ⁻¹ᵁ W:=by
   ext e
   rw [a0,a0,
     _8 (_k D E j i).ι (_D D E j)]
   dsimp only [WV];rw [a5];constructor
   · rintro ⟨e',he',hEq⟩
     have qa:e'=(_k D E j i).ι e:=b4 D E j hEq;rw [qa] at he';rw [s8] at he'
     rcases he' with ⟨y,hy,hye⟩
     have qh:z e=y:=o7 ((u e).trans hye.symm);rw [qh];exact hy
   · intro h
     refine ⟨(_k D E j i).ι e,?_,rfl⟩
     rw [s8];exact ⟨z e,h,u e⟩
 have f:_D D E i ⁻¹ᵁ WV=_h D E i ⁻¹ᵁ Wi:=by
   ext e;rw [a0,a0,← hV,a5];constructor
   · rintro ⟨e',he',hEq⟩;rwa [← b4 D E i hEq]
   · intro h;exact ⟨e,h,rfl⟩
 have m:_D D E j ⁻¹ᵁ WV=_h D E j ⁻¹ᵁ Wj:=by
   ext e;rw [a0,a0];dsimp only [WV];rw [a5];constructor
   · rintro ⟨e',he',hEq⟩;rwa [← b4 D E j hEq]
   · intro h;exact ⟨e,h,rfl⟩
 have qb:(_e D E i j).ι ⁻¹ᵁ Wi=(Opens.map (m1 D E i j)).obj W:=by
   ext y;rw [a0,s8];constructor
   · rintro ⟨y',hy',hEq⟩;rwa [← o7 hEq]
   · intro h;exact ⟨y,h,rfl⟩
 have qc:(_e D E j i).ι ⁻¹ᵁ Wj=W:=by
   ext y;rw [a0,s8];constructor
   · rintro ⟨y',hy',hEq⟩;rwa [← o7 hEq]
   · intro h;exact ⟨y,h,rfl⟩
 have w:((_k D E i j).ι≫_D D E i) ⁻¹ᵁ WV=(p_ij≫z0 D E i j) ⁻¹ᵁ W:=by
   rw [E4 p_ij (z0 D E i j),L0];exact t
 have qj:(p_ij≫z0 D E i j).app W c =
     (_k D E i j).toScheme.presheaf.map (_eH w.symm).op
       (((_k D E i j).ι≫_D D E i).app WV (a4 D E i Wi WV hV (z7 D E i j W c))):=by
   rw [L2 p_ij (z0 D E i j) W (L0 D E i j W) c (z7 D E i j W c)
     (Y5 D E i j W c)]
   rw [v7 (_h D E i) p_ij (_D D E i) hp_ij_ι
     qb f t (z7 D E i j W c) (a4 D E i Wi WV hV (z7 D E i j W c))
     (_cG (fun g=>g (z7 D E i j W c)) (C7 D E i Wi WV hV f))]
   exact _P t.symm _ _
 have o:(eFlip.hom≫z) ⁻¹ᵁ W=((_k D E i j).ι≫_D D E i) ⁻¹ᵁ WV:=by
   rw [w];ext e;rw [a0,a0,← hbase e]
 have qe:z.app W c =
     (_k D E j i).toScheme.presheaf.map (_eH v.symm).op
       (((_k D E j i).ι≫_D D E j).app WV (a4 D E j Wj WV rfl c)) :=
   v7 (_h D E j) z (_D D E j) hp_ji_ι
     qc m v c (a4 D E j Wj WV rfl c)
     (_cG (fun g=>g c) (C7 D E j Wj WV rfl m))
 have qi:(eFlip.hom≫z).app W c =
     (_k D E i j).toScheme.presheaf.map (_eH o).op
       (((_k D E i j).ι≫_D D E i).app WV (a4 D E j Wj WV rfl c)) :=
   G0 eFlip.hom z
     ((_k D E i j).ι≫_D D E i) ((_k D E j i).ι≫_D D E j)
     qd v o c (a4 D E j Wj WV rfl c) qe
 change (_k D E i j).toScheme.presheaf.map (_eH _).op ((p_ij≫z0 D E i j).app W c)=(eFlip.hom≫z).app W c;rw [qj,qi,qk];exact _P w.symm _ _
lemma y8 {T:Scheme.{u}} {i:Fin D.m} {U:(_N D E i).Opens}
   {α β:U.toScheme⟶T}
   (h:(_h D E i ∣_ U)≫α=(_h D E i ∣_ U)≫β):α=β :=
 s5 (_h D E i) (k6 D E i)
   (fun W=>(D5 D E i W).1) U h
lemma T1 (i j:Fin D.m) :
   z0 D E i j≫(_e D E j i).ι≫o5 D E j=(_e D E i j).ι≫o5 D E i:=by
 apply y8 D E;have hp:=v0 D E i j;dsimp only at hp;let w:=_q (_w D E i j).symm
 have:Epi w.hom:=inferInstance
 apply (_cE w.hom).mp
 have h1:w.hom≫(_h D E i ∣_ _e D E i j)≫(_e D E i j).ι=(_k D E i j).ι≫_h D E i:=by
   rw [_mR,← _cA,_x]
 have h2:(_q (_w D E j i).symm).hom≫(_h D E j ∣_ _e D E j i)≫(_e D E j i).ι=(_k D E j i).ι≫_h D E j:=by
   rw [_mR,← _cA,_x]
 let eFlip:=l6 D E i j
 have hfac:eFlip.hom≫((_k D E j i).ι≫_D D E j)=(_k D E i j).ι≫_D D E i :=
   _iF _ _ _
 calc w.hom≫(_h D E i ∣_ _e D E i j) ≫
       z0 D E i j≫(_e D E j i).ι≫o5 D E j
   _ = ((w.hom≫(_h D E i ∣_ _e D E i j))≫z0 D E i j)≫(_e D E j i).ι≫o5 D E j:=by simp only [_cA]
   _ = (l6 D E i j).hom ≫
         ((_q (_w D E j i).symm).hom≫(_h D E j ∣_ _e D E j i)≫(_e D E j i).ι)≫o5 D E j:=by
       dsimp only [w];rw [hp];simp only [_cA]
   _ = ((l6 D E i j).hom≫((_k D E j i).ι≫_D D E j))≫G8 D E:=by
       rw [h2,_cA (_k D E j i).ι,u1];simp only [_cA]
   _ = (_k D E i j).ι≫_D D E i≫G8 D E:=by
       rw [hfac];simp only [_cA]
   _ = w.hom≫(_h D E i ∣_ _e D E i j)≫(_e D E i j).ι≫o5 D E i:=by
       rw [← u1,← _cA (_k D E i j).ι,← h1];simp only [_cA]
lemma I4 (i j:Fin D.m) :
   _n D E i ⁻¹ᵁ _k D E i j=_r D i ⁻¹ᵁ _T D i j:=by
 ext z;change _n D E i z∈_k D E i j↔(D.U i).1.ι (_r D i z)∈(D.U j).1;rw [a8 D E i j z]
 have hq:(D.U i).1.ι (_r D i z)=qZ D z.1 :=
   _cG (fun g:_H D i⟶X=>g z) (_9 D i)
 rw [hq]
def _aj (i j:Fin D.m) :
   (_r D i ⁻¹ᵁ _T D i j).toScheme≅(_r D j ⁻¹ᵁ _T D j i).toScheme :=
 isoOfRangeEq
   ((_r D i ⁻¹ᵁ _T D i j).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι)
   ((_r D j ⁻¹ᵁ _T D j i).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j).ι) (by
     ext z;constructor
     · rintro ⟨w,rfl⟩
       have y:qZ D w.1.1∈(D.U j).1:=by
         have h1:(D.U i).1.ι (_r D i w.1)=qZ D w.1.1 :=
           _cG (fun g:_H D i⟶X=>g w.1) (_9 D i)
         rw [← h1];exact w.2
       have u:w.1.1∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j:=by
         rw [← _M D j];exact y
       refine ⟨⟨⟨w.1.1,u⟩,?_⟩,rfl⟩
       change (D.U j).1.ι (_r D j ⟨w.1.1,u⟩)∈(D.U i).1
       have h2:(D.U j).1.ι (_r D j ⟨w.1.1,u⟩)=qZ D w.1.1 :=
         _cG (fun g:_H D j⟶X=>g ⟨w.1.1,u⟩) (_9 D j)
       rw [h2];change w.1.1∈qZ D ⁻¹ᵁ (D.U i).1;rw [_M D i];exact w.1.2
     · rintro ⟨w,rfl⟩
       have y:qZ D w.1.1∈(D.U i).1:=by
         have h1:(D.U j).1.ι (_r D j w.1)=qZ D w.1.1 :=
           _cG (fun g:_H D j⟶X=>g w.1) (_9 D j)
         rw [← h1];exact w.2
       have v:w.1.1∈pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i:=by
         rw [← _M D i];exact y
       refine ⟨⟨⟨w.1.1,v⟩,?_⟩,rfl⟩
       change (D.U i).1.ι (_r D i ⟨w.1.1,v⟩)∈(D.U j).1
       have h2:(D.U i).1.ι (_r D i ⟨w.1.1,v⟩)=qZ D w.1.1 :=
         _cG (fun g:_H D i⟶X=>g ⟨w.1.1,v⟩) (_9 D i)
       rw [h2];change w.1.1∈qZ D ⁻¹ᵁ (D.U j).1;rw [_M D j];exact w.1.2)
lemma _ai (i j:Fin D.m) :
   let ι_ij:(_T D i j).toScheme⟶(_e D E i j).toScheme:=(_q (a7 D E i j).symm).hom≫(ιU D E i ∣_ _e D E i j);let ι_ji:(_T D j i).toScheme⟶(_e D E j i).toScheme:=(_q (a7 D E j i).symm).hom≫(ιU D E j ∣_ _e D E j i)
   ι_ij≫z0 D E i j=(O7 D i j).hom≫ι_ji:=by
 intro ι_ij ι_ji;let y:=O7 D i j
 let u:(_r D i ⁻¹ᵁ _T D i j).toScheme⟶(_T D i j).toScheme :=
   _r D i ∣_ _T D i j
 have o:=I4 D E i j;have p:=I4 D E j i
 have t:u≫ι_ij≫z0 D E i j=u≫y.hom≫ι_ji:=by
   let p_ij:(_k D E i j).toScheme⟶(_e D E i j).toScheme:=(_q (_w D E i j).symm).hom≫(_h D E i ∣_ _e D E i j);let m:(_k D E j i).toScheme⟶(_e D E j i).toScheme:=(_q (_w D E j i).symm).hom≫(_h D E j ∣_ _e D E j i);let eFlip:=l6 D E i j;let z:(_r D i ⁻¹ᵁ _T D i j).toScheme⟶(_k D E i j).toScheme:=(_q o.symm).hom≫(_n D E i ∣_ _k D E i j);let v:(_r D j ⁻¹ᵁ _T D j i).toScheme⟶(_k D E j i).toScheme:=(_q p.symm).hom≫(_n D E j ∣_ _k D E j i);let w:=_aj D i j
   have f:u≫ι_ij=z≫p_ij:=by
     have:Mono (_e D E i j).ι:=inferInstance
     apply (_cM (_e D E i j).ι).mp
     have h1:ι_ij≫(_e D E i j).ι=(_T D i j).ι≫ιU D E i:=by
       dsimp only [ι_ij];rw [_cA,_mR,← _cA,_x]
     have h2:p_ij≫(_e D E i j).ι=(_k D E i j).ι≫_h D E i:=by
       dsimp only [p_ij];rw [_cA,_mR,← _cA,_x]
     have h3:z≫(_k D E i j).ι=(_r D i ⁻¹ᵁ _T D i j).ι≫_n D E i:=by
       dsimp only [z];rw [_cA,_mR,← _cA,_x]
     rw [_cA,h1,← _cA,_mR,_cA,← _I,_cA,h2,← _cA z,h3,_cA]
   have h:(_r D j ∣_ _T D j i)≫ι_ji=v≫m:=by
     have:Mono (_e D E j i).ι:=inferInstance
     apply (_cM (_e D E j i).ι).mp
     have h1:ι_ji≫(_e D E j i).ι=(_T D j i).ι≫ιU D E j:=by
       dsimp only [ι_ji];rw [_cA,_mR,← _cA,_x]
     have h2:m≫(_e D E j i).ι=(_k D E j i).ι≫_h D E j:=by
       dsimp only [m];rw [_cA,_mR,← _cA,_x]
     have h3:v≫(_k D E j i).ι=(_r D j ⁻¹ᵁ _T D j i).ι≫_n D E j:=by
       dsimp only [v];rw [_cA,_mR,← _cA,_x]
     rw [_cA,h1,← _cA,_mR,_cA,← _I,_cA,h2,← _cA v,h3,_cA]
   have b:z≫eFlip.hom=w.hom≫v:=by
     have:Mono ((_k D E j i).ι≫_D D E j):=inferInstance
     apply (_cM ((_k D E j i).ι≫_D D E j)).mp
     have qc:z≫(_k D E i j).ι=(_r D i ⁻¹ᵁ _T D i j).ι≫_n D E i:=by
       dsimp only [z];rw [_cA,_mR,← _cA,_x]
     have qe:v≫(_k D E j i).ι=(_r D j ⁻¹ᵁ _T D j i).ι≫_n D E j:=by
       dsimp only [v];rw [_cA,_mR,← _cA,_x]
     have qa:eFlip.hom≫(_k D E j i).ι≫_D D E j=(_k D E i j).ι≫_D D E i :=
       _iF _ _ _
     have c:w.hom≫(_r D j ⁻¹ᵁ _T D j i).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j).ι=(_r D i ⁻¹ᵁ _T D i j).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι :=
       _iF _ _ _
     calc (z≫eFlip.hom)≫(_k D E j i).ι≫_D D E j
       _ = (z≫(_k D E i j).ι)≫_D D E i:=by
           rw [_cA,qa,← _cA]
       _ = ((_r D i ⁻¹ᵁ _T D i j).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι)≫m7 D E:=by
           rw [qc,_cA,_7];simp only [_cA]
       _ = w.hom≫((_r D j ⁻¹ᵁ _T D j i).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j).ι)≫m7 D E:=by
           rw [← c];simp only [_cA]
       _ = (w.hom≫v)≫(_k D E j i).ι≫_D D E j:=by
           rw [_cA w.hom,← _cA v,qe];simp only [_cA,_7]
   have qb:u≫y.hom=w.hom≫(_r D j ∣_ _T D j i):=by
     have:Mono ((_T D j i).ι≫(D.U j).1.ι):=inferInstance
     apply (_cM ((_T D j i).ι≫(D.U j).1.ι)).mp
     have qd:y.hom≫(_T D j i).ι≫(D.U j).1.ι=(_T D i j).ι≫(D.U i).1.ι :=
       _iF _ _ _
     have c:w.hom≫(_r D j ⁻¹ᵁ _T D j i).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j).ι=(_r D i ⁻¹ᵁ _T D i j).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι :=
       _iF _ _ _
     calc (u≫y.hom)≫(_T D j i).ι≫(D.U j).1.ι
       _ = (u≫(_T D i j).ι)≫(D.U i).1.ι:=by
           rw [_cA,qd,← _cA]
       _ = ((_r D i ⁻¹ᵁ _T D i j).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n i).ι)≫qZ D:=by
           dsimp only [u];rw [_mR,_cA,_9];simp only [_cA]
       _ = w.hom≫((_r D j ⁻¹ᵁ _T D j i).ι≫(pZ D ⁻¹ᵁ _d k (Fin D.m) D.n j).ι)≫qZ D:=by
           rw [← c];simp only [_cA]
       _ = (w.hom≫(_r D j ∣_ _T D j i))≫(_T D j i).ι≫(D.U j).1.ι:=by
           rw [_cA w.hom,← _cA (_r D j ∣_ _),_mR];simp only [_cA,_9]
   rw [← _cA u,f,_cA,v0 D E i j,← _cA z,b,_cA,← h,← _cA w.hom,← qb,
     _cA]
 exact s5 (_r D i) (A7 D i)
   (Q7 D i) (_T D i j) t
lemma Z7 (i j k:Fin D.m) :
   Set.range (_pF (_e D E i j).ι (_e D E i k).ι≫z0 D E i j≫(_e D E j i).ι)⊆Set.range (_e D E j k).ι:=by
 rw [_sI];rintro _ ⟨w,rfl⟩;let yj:=(_pF (_e D E i j).ι (_e D E i k).ι) w;let yk:=(_pS (_e D E i j).ι (_e D E i k).ι) w
 have v:yj.1=yk.1 :=
   _cG (fun g:_⟶_N D E i=>g w)
     (pullback.condition (f:=(_e D E i j).ι) (g:=(_e D E i k).ι))
 obtain ⟨e,u,y⟩:=yj.2
 have z:yj=⟨_h D E i e,⟨e,u,rfl⟩⟩:=k2.mpr y.symm
 have t:e∈_k D E i k:=by
   rw [← _w D E i k];change _h D E i e∈_e D E i k;rw [y,v];exact yk.2
 have p:(_pF (_e D E i j).ι (_e D E i k).ι≫z0 D E i j≫(_e D E j i).ι) w=(z6 D E i j yj).1:=by
   rw [_8,_8,b8,X9]
 rw [p,z,s6 D E i j e u]
 refine ⟨c3 D E i j e u,?_,rfl⟩
 change _D D E j (c3 D E i j e u)∈b9 D E k;rw [b6];exact t
def l4 (i j k:Fin D.m) :
   pullback (_e D E i j).ι (_e D E i k).ι ⟶
     pullback (_e D E j k).ι (_e D E j i).ι :=
 pullback.lift
   (_oL (_e D E j k).ι
     (_pF (_e D E i j).ι (_e D E i k).ι≫z0 D E i j≫(_e D E j i).ι)
     (Z7 D E i j k))
   (_pF (_e D E i j).ι (_e D E i k).ι≫z0 D E i j)
   ((_oF _ _ _).trans (_cA _ _ _).symm)
lemma W6 (i j k:Fin D.m) :
   l4 D E i j k≫_pS (_e D E j k).ι (_e D E j i).ι =
     _pF (_e D E i j).ι (_e D E i k).ι≫z0 D E i j:=by
 dsimp only [l4];exact _pR _ _ _
lemma W9 (i j k:Fin D.m) :
   l4 D E i j k≫l4 D E j k i≫l4 D E k i j=𝟙 (pullback (_e D E i j).ι (_e D E i k).ι):=by
 let P:=pullback (_e D E i j).ι (_e D E i k).ι;let ιP:P⟶_N D E i:=_pF (_e D E i j).ι (_e D E i k).ι≫(_e D E i j).ι
 have:_iO ιP:=inferInstance
 have:Mono ιP:=inferInstance
 apply (_cM ιP).mp;rw [_cI];let p:(_N D E i).Opens:=_e D E i j⊓_e D E i k
 have hrange:Set.range ιP=(p:Set (_N D E i)):=by
   ext y;constructor
   · rintro ⟨w,rfl⟩
     refine ⟨(_pF (_e D E i j).ι (_e D E i k).ι w).2,?_⟩
     have hc:=_cG (fun g:P⟶_N D E i=>g w)
       (pullback.condition (f:=(_e D E i j).ι) (g:=(_e D E i k).ι))
     rw [_8,_8,b8,b8] at hc;change ιP w∈_e D E i k;dsimp only [ιP];rw [_8,b8,hc];exact (_pS (_e D E i j).ι (_e D E i k).ι w).2
   · rintro ⟨wf,wb⟩
     have qj:=exists_preimage_pullback
       (f:=(_e D E i j).ι) (g:=(_e D E i k).ι) ⟨y,wf⟩ ⟨y,wb⟩ rfl
     rcases qj with ⟨w,hw1,_⟩
     refine ⟨w,?_⟩
     dsimp only [ιP];rw [_8,b8,hw1]
 let eP:p.toScheme≅P:=isoOfRangeEq p.ι ιP (by
   rw [_sI];exact hrange.symm)
 have:Epi eP.hom:=inferInstance
 apply (_cE eP.hom).mp;apply y8 D E;let qb:(_p D E i).Opens:=_k D E i j⊓_k D E i k
 have z:_h D E i ⁻¹ᵁ p=qb:=by
   ext e;change e∈_h D E i ⁻¹ᵁ _e D E i j∧e∈_h D E i ⁻¹ᵁ _e D E i k↔_;rw [_w,_w];rfl
 let qu:(_p D E j).Opens:=_k D E j k⊓_k D E j i;let qw:(_p D E k).Opens:=_k D E k i⊓_k D E k j
 have h:∀ (a b c:Fin D.m)
     (ePa:(_e D E a b⊓_e D E a c).toScheme ≅
       pullback (_e D E a b).ι (_e D E a c).ι)
     (hePa:ePa.hom≫_pF _ _≫(_e D E a b).ι=(_e D E a b⊓_e D E a c).ι)
     (ePb:(_e D E b c⊓_e D E b a).toScheme ≅
       pullback (_e D E b c).ι (_e D E b a).ι)
     (hePb:ePb.hom≫_pF _ _≫(_e D E b c).ι=(_e D E b c⊓_e D E b a).ι)
     (eab:(_k D E a b⊓_k D E a c).toScheme ≅
       (_k D E b c⊓_k D E b a).toScheme)
     (heab:eab.hom≫(_k D E b c⊓_k D E b a).ι≫_D D E b=(_k D E a b⊓_k D E a c).ι≫_D D E a)
     (hpa:_h D E a ⁻¹ᵁ (_e D E a b⊓_e D E a c) =
       _k D E a b⊓_k D E a c)
     (qj:_h D E b ⁻¹ᵁ (_e D E b c⊓_e D E b a) =
       _k D E b c⊓_k D E b a),
     (_q hpa.symm).hom≫(_h D E a ∣_ (_e D E a b⊓_e D E a c))≫ePa.hom≫l4 D E a b c =
       eab.hom≫(_q qj.symm).hom≫(_h D E b ∣_ (_e D E b c⊓_e D E b a))≫ePb.hom:=by
   intro a b c ePa hePa ePb hePb eab heab hpa qj;let Ea:=_k D E a b⊓_k D E a c;let Eb:=_k D E b c⊓_k D E b a;let Ua:=_e D E a b⊓_e D E a c;let Ub:=_e D E b c⊓_e D E b a
   have:Mono (_pS (_e D E b c).ι (_e D E b a).ι):=inferInstance
   apply (_cM (_pS (_e D E b c).ι (_e D E b a).ι)).mp
   rw [_cA,_cA,_cA,_cA,_cA,
     _cA,W6]
   let o:Ea.toScheme⟶(_k D E a b).toScheme :=
     _oL (_k D E a b).ι Ea.ι
       (by rw [_sI,_sI];exact inf_le_left)
   let m:Eb.toScheme⟶(_k D E b a).toScheme :=
     _oL (_k D E b a).ι Eb.ι
       (by rw [_sI,_sI];exact inf_le_right)
   have qh:(_q hpa.symm).hom≫(_h D E a ∣_ Ua)≫ePa.hom ≫
       _pF (_e D E a b).ι (_e D E a c).ι =
       o≫(_q (_w D E a b).symm).hom≫(_h D E a ∣_ _e D E a b):=by
     have:Mono (_e D E a b).ι:=inferInstance
     apply (_cM (_e D E a b).ι).mp
     rw [_cA,_cA,_cA,hePa,
       _mR,← _cA,_x,
       _cA,_cA,_mR,
       ← _cA (_q _).hom,_x,← _cA,
       _oF]
   have qg:(_q qj.symm).hom≫(_h D E b ∣_ Ub)≫ePb.hom ≫
       _pS (_e D E b c).ι (_e D E b a).ι =
       m≫(_q (_w D E b a).symm).hom≫(_h D E b ∣_ _e D E b a):=by
     have:Mono (_e D E b a).ι:=inferInstance
     apply (_cM (_e D E b a).ι).mp
     rw [_cA,_cA,_cA,← pullback.condition,hePb,
       _mR,← _cA,_x,
       _cA,_cA,_mR,
       ← _cA (_q _).hom,_x,← _cA,
       _oF]
   calc (_q hpa.symm).hom≫(_h D E a ∣_ Ua)≫ePa.hom ≫
         _pF (_e D E a b).ι (_e D E a c).ι≫z0 D E a b
     _ = ((_q hpa.symm).hom≫(_h D E a ∣_ Ua)≫ePa.hom ≫
           _pF (_e D E a b).ι (_e D E a c).ι)≫z0 D E a b:=by
         simp only [_cA]
     _ = o≫((_q (_w D E a b).symm).hom≫(_h D E a ∣_ _e D E a b))≫z0 D E a b:=by
         rw [qh];simp only [_cA]
     _ = (o≫(l6 D E a b).hom)≫(_q (_w D E b a).symm).hom≫(_h D E b ∣_ _e D E b a):=by
         rw [v0 D E a b];simp only [_cA]
     _ = (eab.hom≫m)≫(_q (_w D E b a).symm).hom≫(_h D E b ∣_ _e D E b a):=by
         refine _cG (·≫_) ?_
         have:Mono ((_k D E b a).ι≫_D D E b):=inferInstance
         apply (_cM ((_k D E b a).ι≫_D D E b)).mp;have qz:(l6 D E a b).hom≫(_k D E b a).ι≫_D D E b=(_k D E a b).ι≫_D D E a:=_iF _ _ _
         rw [_cA,qz,← _cA o,
           _oF,_cA eab.hom,← _cA m,
           _oF,heab]
     _ = eab.hom≫(_q qj.symm).hom≫(_h D E b ∣_ Ub)≫ePb.hom ≫
           _pS (_e D E b c).ι (_e D E b a).ι:=by
         rw [_cA eab.hom,← qg]
 let qd:(_N D E j).Opens:=_e D E j k⊓_e D E j i;let qe:(_N D E k).Opens:=_e D E k i⊓_e D E k j
 have u:_h D E j ⁻¹ᵁ qd=qu:=by
   ext e;change e∈_h D E j ⁻¹ᵁ _e D E j k∧e∈_h D E j ⁻¹ᵁ _e D E j i↔_;rw [_w,_w];rfl
 have t:_h D E k ⁻¹ᵁ qe=qw:=by
   ext e;change e∈_h D E k ⁻¹ᵁ _e D E k i∧e∈_h D E k ⁻¹ᵁ _e D E k j↔_;rw [_w,_w];rfl
 have qa:∀ (a b c:Fin D.m),
     ∃ eQ:(_e D E a b⊓_e D E a c).toScheme ≅
         pullback (_e D E a b).ι (_e D E a c).ι,
       eQ.hom≫_pF _ _≫(_e D E a b).ι=(_e D E a b⊓_e D E a c).ι:=by
   intro a b c;let ιQ:=_pF (_e D E a b).ι (_e D E a c).ι≫(_e D E a b).ι
   have:_iO ιQ:=inferInstance
   have hr:Set.range (_e D E a b⊓_e D E a c).ι=Set.range ιQ:=by
     rw [_sI];ext y;constructor
     · rintro ⟨wd,wc⟩
       rcases exists_preimage_pullback
         (f:=(_e D E a b).ι) (g:=(_e D E a c).ι) ⟨y,wd⟩ ⟨y,wc⟩ rfl with ⟨w,hw1,_⟩
       exact ⟨w,by dsimp only [ιQ];rw [_8,b8,hw1]⟩
     · rintro ⟨w,rfl⟩
       refine ⟨(_pF (_e D E a b).ι (_e D E a c).ι w).2,?_⟩
       have hc:=_cG (fun g:_⟶_N D E a=>g w)
         (pullback.condition (f:=(_e D E a b).ι) (g:=(_e D E a c).ι))
       rw [_8,_8,b8,b8] at hc;change ιQ w∈_e D E a c;dsimp only [ιQ];rw [_8,b8,hc];exact (_pS (_e D E a b).ι (_e D E a c).ι w).2
   exact ⟨isoOfRangeEq _ ιQ hr,_iF _ _ _⟩
 obtain ⟨qk,qq⟩:=qa j k i
 obtain ⟨qr,qm⟩:=qa k i j
 have qf:∀ (a b c:Fin D.m),
     ∃ eab:(_k D E a b⊓_k D E a c).toScheme ≅
         (_k D E b c⊓_k D E b a).toScheme,
       eab.hom≫(_k D E b c⊓_k D E b a).ι≫_D D E b=(_k D E a b⊓_k D E a c).ι≫_D D E a:=by
   intro a b c
   have hr:Set.range ((_k D E a b⊓_k D E a c).ι≫_D D E a)=Set.range ((_k D E b c⊓_k D E b a).ι≫_D D E b):=by
     ext v;constructor
     · rintro ⟨e,rfl⟩
       refine ⟨⟨c3 D E a b e.1 e.2.1,?_,t9 D E a b e.1 e.2.1⟩,b6 D E a b e.1 e.2.1⟩
       change _D D E b (c3 D E a b e.1 e.2.1)∈b9 D E c;rw [b6];exact e.2.2
     · rintro ⟨e,rfl⟩
       refine ⟨⟨c3 D E b a e.1 e.2.2,t9 D E b a e.1 e.2.2,?_⟩,b6 D E b a e.1 e.2.2⟩
       change _D D E a (c3 D E b a e.1 e.2.2)∈b9 D E c;rw [b6];exact e.2.1
   exact ⟨isoOfRangeEq _ _ hr,_iF _ _ _⟩
 obtain ⟨qi,qo⟩:=qf i j k
 obtain ⟨ql,qp⟩:=qf j k i
 obtain ⟨qs,qn⟩:=qf k i j
 have qy:eP.hom≫ιP=p.ι:=_iF _ _ _;have wa:=h i j k eP qy qk qq qi qo z u;have we:=h j k i qk qq qr qm ql qp u t;have wg:=h k i j qr qm eP qy qs qn t z
 have qc:qi.hom≫ql.hom≫qs.hom=𝟙 qb.toScheme:=by
   have:Mono (qb.ι≫_D D E i):=inferInstance
   apply (_cM (qb.ι≫_D D E i)).mp;rw [_cI,_cA,_cA,qn,qp,qo]
 have:Epi (_q z.symm).hom:=inferInstance
 apply (_cE (_q z.symm).hom).mp;have qt:(_q z.symm).hom≫(_h D E i ∣_ p)≫eP.hom≫l4 D E i j k=qi.hom≫(_q u.symm).hom≫(_h D E j ∣_ qd)≫qk.hom:=wa;have qv:(_q u.symm).hom≫(_h D E j ∣_ qd)≫qk.hom≫l4 D E j k i=ql.hom≫(_q t.symm).hom≫(_h D E k ∣_ qe)≫qr.hom:=we;have qx:(_q t.symm).hom≫(_h D E k ∣_ qe)≫qr.hom≫l4 D E k i j=qs.hom≫(_q z.symm).hom≫(_h D E i ∣_ p)≫eP.hom:=wg
 calc (_q z.symm).hom≫(_h D E i ∣_ p)≫eP.hom ≫
       (l4 D E i j k≫l4 D E j k i≫l4 D E k i j)≫ιP
   _ = ((_q z.symm).hom≫(_h D E i ∣_ p)≫eP.hom≫l4 D E i j k)≫l4 D E j k i≫l4 D E k i j≫ιP:=by
       simp only [_cA]
   _ = qi.hom≫((_q u.symm).hom≫(_h D E j ∣_ qd)≫qk.hom≫l4 D E j k i)≫l4 D E k i j≫ιP:=by
       rw [qt];simp only [_cA]
   _ = qi.hom≫ql.hom≫((_q t.symm).hom≫(_h D E k ∣_ qe)≫qr.hom≫l4 D E k i j)≫ιP:=by
       rw [qv];simp only [_cA]
   _ = (qi.hom≫ql.hom≫qs.hom)≫(_q z.symm).hom≫(_h D E i ∣_ p)≫eP.hom≫ιP:=by
       rw [qx];simp only [_cA]
   _ = (_q z.symm).hom≫(_h D E i ∣_ p)≫eP.hom≫ιP:=by
       rw [qc,_cI]
def e8:Scheme.GlueData.{u} where
 J:=ULift.{u} (Fin D.m)
 U i:=_N D E i.down
 V ij:=(_e D E ij.1.down ij.2.down).toScheme
 f i j:=(_e D E i.down j.down).ι
 f_id i:=by
   refine b1 (_e D E i.down i.down).ι fun y=>?_
   exact ⟨⟨y,by rw [_aa];trivial⟩,rfl⟩
 t i j:=z0 D E i.down j.down
 t_id i:=_aB D E i.down
 t' i j k:=l4 D E i.down j.down k.down
 t_fac i j k:=W6 D E i.down j.down k.down
 cocycle i j k:=W9 D E i.down j.down k.down
 f_open i j:=inferInstance
abbrev l3:Scheme.{u}:=(e8 D E).glued
abbrev ιY (i:Fin D.m):_N D E i⟶l3 D E:=(e8 D E).ι (ULift.up i)
instance _am (i:Fin D.m):_iO (ιY D E i):=(e8 D E).openCover.map_prop (ULift.up i)
lemma K6 (i j:Fin D.m) :
   z0 D E i j≫(_e D E j i).ι≫ιY D E j=(_e D E i j).ι≫ιY D E i :=
 (e8 D E).glue_condition (ULift.up i) (ULift.up j)
lemma v9:(⨆ i:Fin D.m,(ιY D E i).opensRange)=⊤:=by
 apply le_antisymm le_top;intro y _;rw [_mS]
 obtain ⟨j,z,hz⟩:=(e8 D E).ι_jointly_surjective y
 exact ⟨j.down,z,hz⟩
def F5:l3 D E⟶Spec (_cO k) :=
 Multicoequalizer.desc (e8 D E).diagram (Spec (_cO k))
   (fun i=>o5 D E i.down) fun ij=>by
     dsimp only [e8,GlueData.diagram];exact (T1 D E ij.1.down ij.2.down).symm
lemma I3 (i:Fin D.m):ιY D E i≫F5 D E=o5 D E i:=Multicoequalizer.π_desc (e8 D E).diagram _ _ _ (ULift.up i)
lemma F2:LocallyOfFiniteType (F5 D E):=by
 have:∀ i:(e8 D E).openCover.I₀,IsAffine ((e8 D E).openCover.X i):=fun i=>show IsAffine (_N D E i.down) from inferInstance
 refine HasRingHomProperty.of_source_openCover (P:=@LocallyOfFiniteType)
   (e8 D E).openCover fun j=>?_
 change RingHom.FiniteType (ιY D E j.down≫F5 D E).appTop.hom;rw [I3];have v:=ΓSpecIso_inv_naturality (_oH (r2 D E j.down))
 have h1:(o5 D E j.down).appTop=(_gS (_cO k)).hom ≫
     _oH (r2 D E j.down) ≫
     (_gS (_cO (_F D E j.down))).inv:=by
   dsimp only [o5];rw [v,← _cA,Iso.hom_inv_id,_cI]
 rw [h1];have u:RingHom.FiniteType (r2 D E j.down):=R1 D E j.down;have z:RingHom.FiniteType (_gS (_cO k)).hom.hom:=RingHom.FiniteType.of_surjective _ ((_iB _).mp inferInstance).2;have w:RingHom.FiniteType (_gS (_cO (_F D E j.down))).inv.hom:=RingHom.FiniteType.of_surjective _ ((_iB _).mp inferInstance).2;exact RingHom.FiniteType.comp (RingHom.FiniteType.comp w u) z
lemma P3:_qC (F5 D E):=by
 have:Finite (e8 D E).openCover.I₀ :=
   show Finite (ULift.{u} (Fin D.m)) from inferInstance
 have:∀ i:(e8 D E).openCover.I₀,CompactSpace ((e8 D E).openCover.X i):=fun i=>show CompactSpace (_N D E i.down) from inferInstance
 have w:CompactSpace (l3 D E):=(e8 D E).openCover.compactSpace;constructor;intro U _ _
 have:Subsingleton (Spec (_cO k)):=by
   change Subsingleton (PrimeSpectrum k)
   exact ⟨fun p q=>PrimeSpectrum.ext (by
     rw [(Ideal.eq_bot_or_top p.asIdeal).resolve_right p.isPrime.ne_top,(Ideal.eq_bot_or_top q.asIdeal).resolve_right q.isPrime.ne_top])⟩
 rcases Set.eq_empty_or_nonempty U with rfl | ⟨x,hx⟩
 · simp
 · have hU:U=Set.univ:=Set.eq_univ_of_forall fun y=>by
     rwa [_sEl y x]
   rw [hU,Set.preimage_univ];exact isCompact_univ
abbrev X7:X.OpenCover:=Scheme.openCoverOfIsOpenCover X (fun j=>(D.U j).1) D.hU_cov
abbrev X8:(V D E).OpenCover:=Scheme.openCoverOfIsOpenCover (V D E) (b9 D E) (M8 D E)
def l5 (j:Fin D.m):(b9 D E j).toScheme≅_p D E j :=
 isoOfRangeEq (b9 D E j).ι (_D D E j) (by
   rw [_sI];have h:=_cG (fun O:(V D E).Opens=>(O:Set (V D E))) (a3 D E j);simpa [Scheme.Hom.opensRange] using h.symm)
def K9:X⟶l3 D E :=
 (X7 D).glueMorphisms (fun j=>ιU D E j≫ιY D E j) fun (i j:Fin D.m)=>by
   let 𝒰X:=X7 D
   have:_iO (𝒰X.f i):=𝒰X.map_prop i
   have:_iO (𝒰X.f j):=𝒰X.map_prop j
   let P:=pullback (𝒰X.f i) (𝒰X.f j);let ιP:P⟶X:=_pF (𝒰X.f i) (𝒰X.f j)≫𝒰X.f i
   have:_iO ιP:=inferInstance
   let eP:(_T D i j).toScheme≅P:=isoOfRangeEq
     ((_T D i j).ι≫(D.U i).1.ι) ιP (by
       ext x;constructor
       · rintro ⟨u,rfl⟩
         rcases exists_preimage_pullback
           (f:=𝒰X.f i) (g:=𝒰X.f j) u.1 ⟨u.1.1,u.2⟩ rfl with ⟨w,hw1,_⟩
         exact ⟨w,by
           change (D.U i).1.ι (_pF (𝒰X.f i) (𝒰X.f j) w)=(D.U i).1.ι ((_T D i j).ι u);rw [hw1];rfl⟩
       · rintro ⟨w,rfl⟩
         have hc:(D.U i).1.ι (_pF (𝒰X.f i) (𝒰X.f j) w)=(D.U j).1.ι (_pS (𝒰X.f i) (𝒰X.f j) w) :=
           _cG (fun g:P⟶X=>g w) pullback.condition
         refine ⟨⟨_pF (𝒰X.f i) (𝒰X.f j) w,?_⟩,rfl⟩
         change (D.U i).1.ι (_pF (𝒰X.f i) (𝒰X.f j) w)∈(D.U j).1;rw [hc];exact (_pS (𝒰X.f i) (𝒰X.f j) w).2)
   have:Epi eP.hom:=inferInstance
   apply (_cE eP.hom).mp
   have v:eP.hom≫_pF (𝒰X.f i) (𝒰X.f j)=(_T D i j).ι:=by
     have:Mono (𝒰X.f i):=inferInstance
     apply (_cM (𝒰X.f i)).mp;rw [_cA];exact _iF _ _ _
   let z:=O7 D i j
   have y:eP.hom≫_pS (𝒰X.f i) (𝒰X.f j)=z.hom≫(_T D j i).ι:=by
     have:Mono (𝒰X.f j):=inferInstance
     apply (_cM (𝒰X.f j)).mp;rw [_cA,← pullback.condition,← _cA,v];change (_T D i j).ι≫(D.U i).1.ι=(z.hom≫(_T D j i).ι)≫(D.U j).1.ι
     have t:z.hom≫(_T D j i).ι≫(D.U j).1.ι=(_T D i j).ι≫(D.U i).1.ι :=
       _iF _ _ _
     rw [_cA,t]
   rw [← _cA eP.hom,v,← _cA eP.hom,y];let ι_ij:=(_q (a7 D E i j).symm).hom≫(ιU D E i ∣_ _e D E i j);let ι_ji:=(_q (a7 D E j i).symm).hom≫(ιU D E j ∣_ _e D E j i)
   have h1:(_T D i j).ι≫ιU D E i=ι_ij≫(_e D E i j).ι:=by
     dsimp only [ι_ij];rw [_cA,_mR,← _cA,_x]
   have h2:(_T D j i).ι≫ιU D E j=ι_ji≫(_e D E j i).ι:=by
     dsimp only [ι_ji];rw [_cA,_mR,← _cA,_x]
   calc (_T D i j).ι≫ιU D E i≫ιY D E i
     _ = ((_T D i j).ι≫ιU D E i)≫ιY D E i:=(_cA _ _ _).symm
     _ = ι_ij≫(_e D E i j).ι≫ιY D E i:=by rw [h1,_cA]
     _ = (ι_ij≫z0 D E i j)≫(_e D E j i).ι≫ιY D E j:=by
         rw [← K6 D E i j,← _cA]
     _ = z.hom≫(ι_ji≫(_e D E j i).ι)≫ιY D E j:=by
         dsimp only [ι_ij,ι_ji,z];rw [_ai D E i j];simp only [_cA]
     _ = (z.hom≫(_T D j i).ι)≫ιU D E j≫ιY D E j:=by
         rw [← h2];simp only [_cA]
lemma A1 (i:Fin D.m):(D.U i).1.ι≫K9 D E=ιU D E i≫ιY D E i:=by
 change (X7 D).f i≫K9 D E=_;dsimp only [K9];exact ι_glueMorphisms (X7 D) _ _ i
lemma U0:K9 D E≫F5 D E=f:=by
 apply (X7 D).hom_ext;intro (i:Fin D.m);change (D.U i).1.ι≫K9 D E≫F5 D E=(D.U i).1.ι≫f;rw [← _cA,A1,_cA,I3,W0]
def q9:V D E⟶l3 D E :=
 (X8 D E).glueMorphisms (fun j=>(l5 D E j).hom≫_h D E j≫ιY D E j) fun (i j:Fin D.m)=>by
   change _pF (b9 D E i).ι (b9 D E j).ι≫((l5 D E i).hom≫_h D E i≫ιY D E i) =
     _pS (b9 D E i).ι (b9 D E j).ι≫((l5 D E j).hom≫_h D E j≫ιY D E j)
   let P:=pullback (b9 D E i).ι (b9 D E j).ι;let ιP:P⟶V D E:=_pF (b9 D E i).ι (b9 D E j).ι≫(b9 D E i).ι
   have:_iO ιP:=inferInstance
   let eP:(_k D E i j).toScheme≅P:=isoOfRangeEq
     ((_k D E i j).ι≫_D D E i) ιP (by
       ext v;constructor
       · rintro ⟨e,rfl⟩
         have y:_D D E i e.1∈b9 D E i:=by
           rw [← a3 D E i];exact ⟨e.1,rfl⟩
         rcases exists_preimage_pullback
           (f:=(b9 D E i).ι) (g:=(b9 D E j).ι) ⟨_D D E i e.1,y⟩ ⟨_D D E i e.1,e.2⟩ rfl with ⟨w,hw1,_⟩
         exact ⟨w,by
           change (b9 D E i).ι (_pF (b9 D E i).ι (b9 D E j).ι w)=_D D E i ((_k D E i j).ι e);rw [hw1];rfl⟩
       · rintro ⟨w,rfl⟩
         have y:(b9 D E i).ι (_pF (b9 D E i).ι (b9 D E j).ι w)∈(_D D E i).opensRange:=by
           rw [a3];exact (_pF (b9 D E i).ι (b9 D E j).ι w).2
         rcases y with ⟨e,he⟩
         have hc:(b9 D E i).ι (_pF (b9 D E i).ι (b9 D E j).ι w)=(b9 D E j).ι (_pS (b9 D E i).ι (b9 D E j).ι w) :=
           _cG (fun g:P⟶V D E=>g w) pullback.condition
         refine ⟨⟨e,?_⟩,he⟩
         change _D D E i e∈b9 D E j;rw [he,hc];exact (_pS (b9 D E i).ι (b9 D E j).ι w).2)
   have:Epi eP.hom:=inferInstance
   apply (_cE eP.hom).mp
   have t:eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(l5 D E i).hom=(_k D E i j).ι:=by
     have:Mono (_D D E i):=inferInstance
     apply (_cM (_D D E i)).mp
     have h1:(l5 D E i).hom≫_D D E i=(b9 D E i).ι :=
       _iF _ _ _
     have h2:eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(b9 D E i).ι=(_k D E i j).ι≫_D D E i :=
       _iF _ _ _
     calc (eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(l5 D E i).hom)≫_D D E i
       _ = eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫((l5 D E i).hom≫_D D E i):=by
           simp only [_cA]
       _ = eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(b9 D E i).ι:=by rw [h1]
       _ = (_k D E i j).ι≫_D D E i:=h2
   let eFlip:=l6 D E i j
   have u:eP.hom≫_pS (b9 D E i).ι (b9 D E j).ι≫(l5 D E j).hom=eFlip.hom≫(_k D E j i).ι:=by
     have:Mono (_D D E j):=inferInstance
     apply (_cM (_D D E j)).mp
     have h1:(l5 D E j).hom≫_D D E j=(b9 D E j).ι :=
       _iF _ _ _
     have h2:eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(b9 D E i).ι=(_k D E i j).ι≫_D D E i :=
       _iF _ _ _
     have p:eFlip.hom≫(_k D E j i).ι≫_D D E j=(_k D E i j).ι≫_D D E i :=
       _iF _ _ _
     calc (eP.hom≫_pS (b9 D E i).ι (b9 D E j).ι≫(l5 D E j).hom)≫_D D E j
       _ = eP.hom≫_pS (b9 D E i).ι (b9 D E j).ι≫((l5 D E j).hom≫_D D E j):=by
           simp only [_cA]
       _ = eP.hom≫_pS (b9 D E i).ι (b9 D E j).ι≫(b9 D E j).ι:=by rw [h1]
       _ = eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(b9 D E i).ι:=by rw [← pullback.condition]
       _ = (_k D E i j).ι≫_D D E i:=h2
       _ = (eFlip.hom≫(_k D E j i).ι)≫_D D E j:=by rw [_cA,p]
   let p_ij:=(_q (_w D E i j).symm).hom≫(_h D E i ∣_ _e D E i j);let z:=(_q (_w D E j i).symm).hom≫(_h D E j ∣_ _e D E j i)
   have h1:(_k D E i j).ι≫_h D E i=p_ij≫(_e D E i j).ι:=by
     dsimp only [p_ij];rw [_cA,_mR,← _cA,_x]
   have h2:(_k D E j i).ι≫_h D E j=z≫(_e D E j i).ι:=by
     dsimp only [z];rw [_cA,_mR,← _cA,_x]
   calc eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(l5 D E i).hom≫_h D E i≫ιY D E i
     _ = (eP.hom≫_pF (b9 D E i).ι (b9 D E j).ι≫(l5 D E i).hom)≫_h D E i≫ιY D E i:=by
         simp only [_cA]
     _ = ((_k D E i j).ι≫_h D E i)≫ιY D E i:=by rw [t,_cA]
     _ = p_ij≫(_e D E i j).ι≫ιY D E i:=by rw [h1,_cA]
     _ = (p_ij≫z0 D E i j)≫(_e D E j i).ι≫ιY D E j:=by
         rw [← K6 D E i j,← _cA]
     _ = eFlip.hom≫(z≫(_e D E j i).ι)≫ιY D E j:=by
         dsimp only [p_ij,z,eFlip];rw [v0 D E i j];simp only [_cA]
     _ = (eFlip.hom≫(_k D E j i).ι)≫_h D E j≫ιY D E j:=by
         rw [← h2];simp only [_cA]
     _ = eP.hom≫_pS (b9 D E i).ι (b9 D E j).ι≫(l5 D E j).hom≫_h D E j≫ιY D E j:=by
         rw [← u];simp only [_cA]
lemma q4 (i:Fin D.m):_D D E i≫q9 D E=_h D E i≫ιY D E i:=by
 have h1:(X8 D E).f i≫q9 D E=(l5 D E i).hom≫_h D E i≫ιY D E i:=by
   dsimp only [q9];exact ι_glueMorphisms (X8 D E) _ _ i
 have:Epi (l5 D E i).hom:=inferInstance
 apply (_cE (l5 D E i).hom).mp
 have hfac:(l5 D E i).hom≫_D D E i=(X8 D E).f i :=
   _iF _ _ _
 rw [← _cA,hfac];exact h1
lemma T7:q9 D E≫F5 D E=G8 D E:=by
 apply (X8 D E).hom_ext;intro (i:Fin D.m);change (b9 D E i).ι≫q9 D E≫F5 D E=(b9 D E i).ι≫G8 D E;have hι:(b9 D E i).ι=(l5 D E i).hom≫_D D E i:=(_iF (b9 D E i).ι (_D D E i) _).symm;rw [hι];simp only [_cA];rw [← _cA (_D D E i),q4,_cA,I3,u1]
lemma K8:Function.Surjective (q9 D E):=by
 intro y
 obtain ⟨j,z,hz⟩:=(e8 D E).ι_jointly_surjective y
 obtain ⟨e,he⟩:=k6 D E j.down z
 refine ⟨_D D E j.down e,?_⟩
 have w:q9 D E (_D D E j.down e)=ιY D E j.down (_h D E j.down e) :=
   _cG (fun g:_p D E j.down⟶l3 D E=>g e) (q4 D E j.down)
 rw [w,he];exact hz
lemma F0 (j:Fin D.m) :
   q9 D E ⁻¹ᵁ (ιY D E j).opensRange=b9 D E j:=by
 ext v;constructor
 · rintro ⟨yj,o⟩
   have hv:v∈⨆ i:Fin D.m,b9 D E i:=by rw [M8];trivial
   rw [_mS] at hv
   rcases hv with ⟨i,m⟩
   have u:v∈(_D D E i).opensRange:=by rwa [a3]
   rcases u with ⟨e,rfl⟩
   have p:ιY D E i (_h D E i e)=ιY D E j yj:=(_cG (fun g:_p D E i⟶l3 D E=>g e) (q4 D E i)).symm.trans o.symm
   obtain ⟨w',y⟩:=D0 (G:=e8 D E)
     (i:=ULift.up i) (j:=ULift.up j) (_h D E i e) yj p
   have w:_h D E i e∈_e D E i j:=by rw [← y];exact w'.2
   have z:e∈_k D E i j:=by rw [← _w];exact w
   exact z
 · intro hv
   have t:v∈(_D D E j).opensRange:=by rwa [a3]
   rcases t with ⟨e,rfl⟩
   refine ⟨_h D E j e,?_⟩
   exact (_cG (fun g:_p D E j⟶l3 D E=>g e) (q4 D E j)).symm
lemma F3 (j:Fin D.m) :
   K9 D E ⁻¹ᵁ (ιY D E j).opensRange=(D.U j).1:=by
 ext x;constructor
 · rintro ⟨yj,u⟩
   have hx:x∈⨆ i:Fin D.m,(D.U i).1:=by rw [D.hU_cov];trivial
   rw [_mS] at hx
   rcases hx with ⟨i,v⟩
   let ui:(D.U i).1.toScheme:=⟨x,v⟩;have y:ιY D E i (ιU D E i ui)=ιY D E j yj:=(_cG (fun g:(D.U i).1.toScheme⟶l3 D E=>g ui) (A1 D E i)).symm.trans u.symm
   obtain ⟨w',z⟩:=D0 (G:=e8 D E)
     (i:=ULift.up i) (j:=ULift.up j) (ιU D E i ui) yj y
   have hι_mem:ιU D E i ui∈_e D E i j:=by rw [← z];exact w'.2
   have w:ui∈_T D i j:=by rw [← a7];exact hι_mem
   exact w
 · intro hx
   refine ⟨ιU D E j ⟨x,hx⟩,?_⟩
   exact (_cG (fun g:(D.U j).1.toScheme⟶l3 D E=>g ⟨x,hx⟩) (A1 D E j)).symm
lemma H7:IsClosedImmersion (K9 D E):=by
 rw [iff_of_iSup_eq_top (P:=@IsClosedImmersion)
   (fun j:Fin D.m=>(ιY D E j).opensRange) (v9 D E)]
 intro j
 let eY:_N D E j≅((ιY D E j).opensRange).toScheme :=
   isoOfRangeEq (ιY D E j) (ιY D E j).opensRange.ι (by
     rw [_sI];rfl)
 let eX:(K9 D E ⁻¹ᵁ (ιY D E j).opensRange).toScheme≅(D.U j).1.toScheme :=
   _q (F3 D E j)
 have hfac:K9 D E ∣_ (ιY D E j).opensRange=eX.hom≫ιU D E j≫eY.hom:=by
   have:Mono (ιY D E j).opensRange.ι:=inferInstance
   apply (_cM (ιY D E j).opensRange.ι).mp
   rw [_mR,_cA,_cA,
     _iF,← A1,
     ← _cA,_x]
 rw [hfac]
 have:IsClosedImmersion (ιU D E j≫eY.hom):=_iCc _ _
 exact _iCc _ _
lemma H6:UniversallyClosed (q9 D E):=by
 rw [iff_of_iSup_eq_top (P:=@UniversallyClosed)
   (fun j:Fin D.m=>(ιY D E j).opensRange) (v9 D E)]
 intro j
 let eY:_N D E j≅((ιY D E j).opensRange).toScheme :=
   isoOfRangeEq (ιY D E j) (ιY D E j).opensRange.ι (by
     rw [_sI];rfl)
 let eE:(q9 D E ⁻¹ᵁ (ιY D E j).opensRange).toScheme≅_p D E j :=
   (_q (F0 D E j)).trans
     (isoOfRangeEq (b9 D E j).ι (_D D E j) (by
       rw [_sI];have h:=_cG (fun O:(V D E).Opens=>(O:Set (V D E))) (a3 D E j);simpa [Scheme.Hom.opensRange] using h.symm))
 have hfac:q9 D E ∣_ (ιY D E j).opensRange=eE.hom≫_h D E j≫eY.hom:=by
   have:Mono (ιY D E j).opensRange.ι:=inferInstance
   apply (_cM (ιY D E j).opensRange.ι).mp
   have hE:eE.hom≫_D D E j=(q9 D E ⁻¹ᵁ (ιY D E j).opensRange).ι:=by
     dsimp only [eE];rw [Iso.trans_hom,_cA,_iF,_x]
   rw [_mR,_cA,_cA,
     _iF,← q4,← _cA,hE]
 rw [hfac]
 have:UniversallyClosed (_h D E j):=inferInstance
 have:UniversallyClosed (_h D E j≫eY.hom):=comp_mem _ _ _ inferInstance inferInstance
 exact comp_mem _ _ _ inferInstance inferInstance
lemma Q9:IsIntegral (l3 D E):=by
 have p:AlgebraicGeometry.IsReduced (l3 D E):=by
   constructor;intro W
   constructor;intro s hs
   let U:Fin D.m→(l3 D E).Opens:=fun j=>W⊓(ιY D E j).opensRange
   have w:(⨆ j:Fin D.m,U j)=W:=by
     apply le_antisymm (iSup_le fun j=>inf_le_left);intro y hy;rw [_mS]
     obtain ⟨j,z,hz⟩:=(e8 D E).ι_jointly_surjective y
     exact ⟨j.down,hy,z,hz⟩
   let s':=(l3 D E).presheaf.map (_eH w).op s
   suffices hs':s'=0 by
     have v:IsIso ((l3 D E).presheaf.map (_eH w).op):=((l3 D E).presheaf.mapIso (eqToIso w).op).isIso_hom;exact ((_iB _).mp v).1 (hs'.trans (map_zero _).symm)
   refine eq_of_locally_eq (l3 D E).sheaf U s' 0 fun j=>?_
   change (l3 D E).presheaf.map (Opens.leSupr U j).op s'=(l3 D E).presheaf.map (Opens.leSupr U j).op 0;rw [map_zero];have hle:U j ≤ (ιY D E j).opensRange:=inf_le_right
   have:IsIso ((ιY D E j).app (U j)):=_J (ιY D E j) hle
   apply ((_iB ((ιY D E j).app (U j))).mp inferInstance).1;have h0:(ιY D E j).app (U j) 0=0:=map_zero _;rw [h0]
   have t:IsNilpotent ((ιY D E j).app (U j)
       ((l3 D E).presheaf.map (Opens.leSupr U j).op s')):=by
     rcases hs with ⟨n,hn⟩
     refine ⟨n,?_⟩
     rw [← map_pow,← map_pow];dsimp only [s'];rw [← map_pow,hn,map_zero,map_zero,map_zero]
   exact IsReduced.eq_zero _ t
 have hirr:IrreducibleSpace (l3 D E):=by
   have:IrreducibleSpace (V D E):=inferInstance
   have hV:IsIrreducible (Set.univ:Set (V D E)):=IrreducibleSpace.isIrreducible_univ (V D E)
   have hY:IsIrreducible (Set.univ:Set (l3 D E)):=by
     have u:q9 D E '' (Set.univ:Set (V D E))=Set.univ:=by
       rw [Set.image_univ];exact (K8 D E).range_eq
     rw [← u];exact hV.image (q9 D E) (q9 D E).continuous.continuousOn
   exact @IrreducibleSpace.mk _ _ ⟨hY.isPreirreducible⟩ ⟨hY.nonempty.some⟩
 exact isIntegral_of_irreducibleSpace_of_isReduced (l3 D E)
lemma Q1:_iS (F5 D E):=by
 have:UniversallyClosed (q9 D E):=H6 D E
 have:Surjective (q9 D E):=⟨K8 D E⟩
 have:_iS (q9 D E≫F5 D E):=by
   rw [T7 D E];exact P4 D E
 exact i2 (q9 D E) (F5 D E)
include D E in
lemma T2 :
   ∃ (Y:Scheme.{u}) (g:Y⟶Spec (_cO k)) (i:X⟶Y),
     IsIntegral Y∧_iS g∧LocallyOfFiniteType g∧_qC g∧IsClosedImmersion i∧i≫g=f :=
 ⟨l3 D E,F5 D E,K9 D E,Q9 D E,Q1 D E,F2 D E,P3 D E,H7 D E,U0 D E⟩
end GlobalGluing
end N7
namespace N8
open N0 N1 N2 N3 N4 N5 N6 N7
open AlgebraicGeometry CategoryTheory
universe u
lemma main_proof :
   ∀ (k:Type u) [Field k] (X:Scheme.{u})
     (f:X⟶Spec (_cO k)),
     LocallyOfFiniteType f→_qC f→¬ IsReduced X →
     IsIntegral X.nilradical.subscheme→_iS (X.nilradical.subschemeι≫f) →
     ∃ (Y:Scheme.{u}) (g:Y⟶Spec (_cO k)) (i:X⟶Y),
       IsIntegral Y∧_iS g∧LocallyOfFiniteType g∧_qC g∧IsClosedImmersion i∧i≫g=f:=by
 intro k _ X f hft hqc _ hint hsep_red
 have:LocallyOfFiniteType f:=hft
 have:_qC f:=hqc
 have:IsIntegral X.nilradical.subscheme:=hint
 have:_iS (X.nilradical.subschemeι≫f):=hsep_red
 have:_iS f:=K2 f
 have:_nE X:=⟨X.nilradical.subschemeι (Nonempty.some inferInstance)⟩
 rcases y5 k X f with haff | hD
 · have:IsAffine X:=haff
   exact V2 k X f
 · rcases hD with ⟨D⟩
   obtain ⟨E⟩:=X4 D
   exact T2 D E
end N8
theorem OMA.solution:type_of% @OMA.S_mo_514451.main:=N8.main_proof
