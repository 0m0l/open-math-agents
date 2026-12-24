import OMAStatements.S_mo_253944
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open CategoryTheory
open scoped BigOperators

namespace Qaa
open OMA.S_mo_253944
open Function (Injective Surjective Bijective)
open Module (finrank Projective Basis)
open Ring (jacobson)
open Ideal (IsTwoSided)
open Finset (univ)
lemma zL1 {a n:ℕ} (h:a < n-1):a < n:=Nat.lt_of_lt_of_le h (Nat.sub_le n 1)
lemma zL3 {a n:ℕ} (h:a < n-1):a+1 < n:=by omega
abbrev ZSF (K:Type) [CommRing K] (n:ℕ):=SchurFiniteBlockAlgebra K n
abbrev ZHN (A:Type) [Ring A] (n:ℕ):=HasNSimpleModules A n
abbrev ZHI (A:Type) [Ring A] (J:Ideal A) [J.IsTwoSided]:=IsHeredityIdeal A J
abbrev ZBG:=SchurBlockGen
abbrev ZBR (K:Type) [CommRing K] (n:ℕ):=SchurBlockRel K n
abbrev ZME (R A B:Type*) [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] :=
  IsMoritaEquivalent R A B
abbrev ZAG (M:Type*):=AddCommGroup M
abbrev ZSg (M:Type*):=Subsingleton M
abbrev ZNe (α : Sort*):=Nonempty α
abbrev ZSb (R M:Type*) [Semiring R] [AddCommMonoid M] [Module R M]:=Submodule R M
abbrev ZLI {ι:Type*} (R:Type*) {M:Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (v : ι → M):=LinearIndependent R v
noncomputable abbrev zCh {α : Sort*} {p : α → Prop} (h:∃ x,p x):=Classical.choose h
abbrev zQA (R:Type*) {A:Type*} [CommSemiring R] [Ring A] [Algebra R A]
  (I:Ideal A) [I.IsTwoSided]:=Ideal.Quotient.mkₐ R I
abbrev zFI (R:Type*) [CommSemiring R] {X:Type*}:=FreeAlgebra.ι R (X:=X)
abbrev zMO (R:Type) [Ring R] (X:Type) [AddCommGroup X] [Module R X]:=ModuleCat.of R X
abbrev zMH {R:Type} [Ring R] {X Y:Type} [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] (f:X →ₗ[R] Y):=ModuleCat.ofHom f
noncomputable abbrev zLB {R M N:Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N] (f:M →ₗ[R] N) (h:Function.Bijective f) :=
  LinearEquiv.ofBijective f h
alias zQS:=Ideal.Quotient.mk_surjective
alias zQ0:=Ideal.Quotient.eq_zero_iff_mem
alias zS0:=Submodule.Quotient.mk_eq_zero
alias zSS:=Submodule.Quotient.mk_smul
alias zSA:=Submodule.Quotient.mk_add
alias zMS:=Submodule.mkQ_surjective
alias zEF:=Submodule.eq_top_of_finrank_eq
alias zBI:=Submodule.subtype_injective
alias zMM:=Submodule.smul_mem_smul
alias zKM:=Submodule.ker_mkQ
alias zMT:=Submodule.mem_top
alias zAM:=Submodule.add_mem
alias zUM:=Submodule.sum_mem
alias zC2:=Submodule.coe_add
alias zRS:=Submodule.range_subtype
alias zMb:=Submodule.mem_bot
alias zCS:=Classical.choose_spec
alias zPS:=Module.Projective.of_split
alias zFS:=Module.finrank_zero_of_subsingleton
alias zNF:=Module.nontrivial_of_finrank_pos
alias zFE:=Module.Finite.equiv
alias zMK:=LinearMap.mem_ker
alias zKB:=LinearMap.ker_eq_bot
alias zRT:=LinearMap.range_eq_top
alias zLE:=LinearMap.ext
alias zCM:=LinearMap.coe_mk
alias zIA:=LinearMap.id_apply
alias zRK:=LinearMap.finrank_range_add_finrank_ker
alias zCp:=LinearMap.comp_apply
alias zLF:=LinearEquiv.finrank_eq
alias zAH:=AddHom.coe_mk
alias zVS:=SetLike.val_smul
alias zSE:=Subtype.ext
alias zVI:=Subtype.val_injective
alias zEl:=Subsingleton.elim
alias zME:=ModuleCat.hom_ext
alias zFL:=FreeAlgebra.lift_ι_apply
alias zF1:=Finset.sum_eq_single
alias zFZ:=Finset.sum_eq_zero
alias zFC:=Finset.sum_congr
alias zMU:=Finset.mem_univ
alias zMr:=Finset.mem_erase
alias zNE:=Finset.ne_of_mem_erase
alias zAE:=Finset.add_sum_erase
alias zSD:=Finset.sum_add_distrib
alias zFm:=Finset.mul_sum
alias zFs:=Finset.sum_mul
alias zSs:=Finset.smul_sum
alias zSm:=Finset.sum_smul
alias zCU:=Finset.card_univ
alias zCt:=Finset.card_filter
alias zCE:=Finset.card_erase_of_mem
alias zSc:=Finset.sum_const
alias zSz:=Finset.sum_const_zero
alias zMF:=Finset.mem_filter
alias zCF:=Fintype.card_fin
alias zFP:=Fintype.sum_prod_type
alias zF3:=finrank_span_singleton
alias zCB:=coe_basisOfLinearIndependentOfCardEqFinrank
alias zM0:=Matrix.cons_val_zero
alias zM2:=Matrix.cons_val_one
alias zF2:=Fin.sum_univ_two
alias zMR:=Ideal.mul_mem_right
alias zML:=Ideal.mul_mem_left
alias zPN:=Pi.single_eq_of_ne
alias zP1:=Pi.single_eq_same
alias zPA:=Pi.add_apply
alias zPM:=Pi.smul_apply
alias zAC:=Algebra.commutes
alias zAS:=Algebra.smul_def
alias zHC:=AlgHom.commutes
alias zEc:=AlgEquiv.commutes
alias zMI:=Units.mul_inv
alias zIM:=Units.inv_mul
alias zNL:=Nat.add_left_cancel
alias zLL:=Nat.lt_of_lt_of_le
alias zIC:=inv_mul_cancel₀
alias zMA:=smul_mul_assoc
alias zSC:=mul_smul_comm
alias zEM:=smul_eq_mul
alias zSZ:=sub_eq_zero
alias z10:=one_ne_zero
alias zMN:=mul_ne_zero
alias zEA:=eq_add_of_sub_eq
alias zCA:=congrArg
alias zCf:=congrFun
alias zsf:=sub_self
alias zb0:=sub_zero
alias zeb:=eq_bot_iff
alias zet:=eq_top_iff
alias zAs:=mul_assoc
alias zMs:=map_smul
alias zMa:=map_add
alias zMm:=map_mul
alias zM3:=map_sub
alias zMz:=map_zero
alias z0m:=zero_mul
alias zm0:=mul_zero
alias z1m:=one_mul
alias zm1:=mul_one
alias za0:=add_zero
alias z0a:=zero_add
alias z0s:=zero_smul
alias zs0:=smul_zero
alias zss:=smul_smul
alias zas:=add_smul
alias zsa:=smul_add
alias zma:=mul_add
alias zam:=add_mul
alias zmb:=mul_sub
alias zbm:=sub_mul
alias zac:=add_comm
alias zaa:=add_assoc
alias zmc:=mul_comm
lemma qfr (K A:Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsArtinianRing A :=
  isArtinian_of_tower K inferInstance
lemma qcl (A:Type) [Ring A] :
    jacobson A=Ideal.jacobson (⊥ : Ideal A):=by
  ext x;simp [jacobson,Module.jacobson,Ideal.jacobson,Ideal.isMaximal_def]
lemma qa3 {A:Type} [Ring A] (I:Ideal A):I ^ 2=I*I:=by show (1*I)*I=I*I;rw [Ideal.one_eq_top,Ideal.top_mul]
lemma qc3 {A:Type} [Ring A] {x:A} :
    x∈jacobson A↔∀ y:A,IsUnit (1+y*x):=by
  rw [qcl]
  refine ⟨fun hx y => ?_,fun h=>Ideal.mem_sInf.mpr fun M ⟨_,hM⟩ => ?_⟩
  · have hli:∃ z:A,z*(1+y*x)=1:=by
      by_contra hno
      have hne:Ideal.span ({1+y*x}:Set A) ≠ ⊤:=fun ht=>by
        have h1:(1:A)∈Ideal.span ({1+y*x}:Set A):=ht ▸ zMT
        rw [Ideal.mem_span_singleton'] at h1;exact hno h1
      obtain ⟨M,hM,hle⟩:=Ideal.exists_le_maximal _ hne
      have hxM:x∈M:=Ideal.mem_sInf.mp hx ⟨bot_le,hM⟩
      have h1M:(1:A)∈M:=by
        have:=M.sub_mem (hle (Ideal.subset_span rfl)) (M.mul_mem_left y hxM)
        rwa [add_sub_cancel_right] at this
      exact hM.ne_top (eq_top_iff.mpr fun a _=>by simpa using M.mul_mem_left a h1M)
    obtain ⟨z,hz⟩:=hli
    have hzy:∃ w:A,w*(1+(-z*y)*x)=1:=by
      have hzyx:z=1-z*y*x:=by have:=hz;rw [zma,zm1,← zAs] at this;exact eq_sub_of_add_eq this
      by_contra hno
      have hne:Ideal.span ({1+(-z*y)*x}:Set A) ≠ ⊤:=fun ht =>
        hno ((Ideal.mem_span_singleton').mp (ht ▸ zMT))
      obtain ⟨M,hM,hle⟩:=Ideal.exists_le_maximal _ hne
      have h1M:=M.sub_mem (hle (Ideal.subset_span rfl))
        (M.mul_mem_left (-z*y) (Ideal.mem_sInf.mp hx ⟨bot_le,hM⟩))
      rw [add_sub_cancel_right] at h1M
      exact hM.ne_top (eq_top_iff.mpr fun a _=>by simpa using M.mul_mem_left a h1M)
    obtain ⟨w,hw⟩:=hzy
    have hzx:z=1+(-z*y)*x:=by
      have h1:=hz;rw [zma,zm1,← zAs] at h1
      rw [neg_mul,neg_mul,← sub_eq_add_neg];exact eq_sub_of_add_eq h1
    rw [← hzx] at hw
    have hw1:w=1+y*x:=by
      calc w = w * (z * (1 + y * x)) := by rw [hz, zm1]
        _ = (w*z)*(1+y*x):=(zAs _ _ _).symm
        _ = 1+y*x:=by rw [hw,z1m]
    rw [hw1] at hw;exact ⟨⟨1+y*x,z,hw,hz⟩,rfl⟩
  · by_contra hxM
    have vbf:M ⊔ Ideal.span ({x}:Set A) = ⊤ :=
(hM.1.2 _ (lt_of_le_of_ne le_sup_left fun heq =>
        hxM (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))))
    have h1:(1:A)∈M ⊔ Ideal.span ({x}:Set A):=vbf ▸ zMT;rw [Submodule.mem_sup] at h1
    obtain ⟨m,hm,z,hz,hmz⟩:=h1
    obtain ⟨y,rfl⟩:=Ideal.mem_span_singleton'.mp hz
    obtain ⟨u,hu⟩:=h (-y)
    have hum:(u:A)=m:=by rw [hu,neg_mul,← sub_eq_add_neg];exact (eq_sub_of_add_eq hmz).symm
    exact hM.ne_top (eq_top_iff.mpr fun a _=>by
      have:=M.mul_mem_left (a * ↑u⁻¹) (hum ▸ hm)
      rwa [zAs,zIM,zm1] at this)
lemma qa9 {A:Type} [Ring A] (a b:A) (h:IsUnit (1+a*b)) :
    IsUnit (1+b*a):=by
  obtain ⟨u,hu⟩:=h
  let inv:A:=1-b * ↑u⁻¹ * a
  have hr:(1+b*a)*inv=1:=by
    calc (1 + b * a) * (1 - b * ↑u⁻¹ * a)
        = 1+b*a-b*((1+a*b) * ↑u⁻¹)*a:=by noncomm_ring
      _ = 1:=by rw [← hu,zMI,zm1,add_sub_cancel_right]
  have hl:inv*(1+b*a)=1:=by
    calc (1 - b * ↑u⁻¹ * a) * (1 + b * a)
        = 1+b*a-b*(↑u⁻¹ * (1+a*b))*a:=by noncomm_ring
      _ = 1:=by rw [← hu,zIM,zm1,add_sub_cancel_right]
  exact ⟨⟨1+b*a,inv,hr,hl⟩,rfl⟩
lemma qy {A:Type} [Ring A] {x:A} :
    x∈jacobson A↔∀ y:A,IsUnit (1+x*y):=by
  rw [qc3]
  exact ⟨fun h y=>qa9 y x (h y),
    fun h y=>qa9 x y (h y)⟩
lemma qce (K A:Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] :
    IsNilpotent (jacobson A):=by
  have:=qfr K A
  rw [qcl];exact IsArtinianRing.isNilpotent_jacobson_bot
lemma qc8 {K A:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {x:A} (hx:x∈jacobson A):IsNilpotent x:=by
  obtain ⟨m,hm⟩:=qce K A
  have vbd:jacobson A ^ m = ⊥ := hm;exact ⟨m,(zMb A).mp (vbd ▸ Ideal.pow_mem_pow hx m)⟩
lemma qa0 {K A:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e:A} (he:e*e=e) (hne:e≠0) :
    e ∉ jacobson A:=by
  intro vai
  obtain ⟨m,hm⟩:=qc8 (K:=K) vai
  have vdz:∀ k:ℕ,1 ≤ k → e ^ k=e:=fun k hk=>by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [pow_succ,ih (by omega),he]
  rcases m with _ | m
  · rw [pow_zero] at hm;exact hne (by rw [← zm1 e,hm,zm0])
  · exact hne (by rw [← vdz (m+1) (by omega),hm])
lemma qbw {A:Type} [Ring A] {I J L:Ideal A} :
    I*J ≤ L↔∀ x∈I,∀ y∈J,x*y∈L:=Ideal.mul_le
lemma qn {A:Type} [Ring A] {I J L:Ideal A} :
    I*J*L = ⊥ ↔ ∀ x∈I,∀ y∈J,∀ z∈L,x*y*z=0:=by
  rw [zeb,qbw]
  refine ⟨fun h x hx y hy z hz =>
    (zMb A).mp (h (x*y) (Ideal.mul_mem_mul hx hy) z hz),?_⟩
  intro h u hu z hz;rw [zMb]
  exact Submodule.mul_induction_on hu (fun x hx y hy=>h x hx y hy z hz)
    (fun a b ha hb=>by rw [zam,ha,hb,za0])
lemma qq {A B:Type} [Ring A] [Ring B] (φ : A →+* B)
    (vaj:Surjective φ) {x:A} (hx:x∈jacobson A) :
    φ x∈jacobson B:=by
  rw [qy]
  intro yb
  obtain ⟨y,rfl⟩:=vaj yb;simpa using (qy.mp hx y).map φ
lemma qcw {A:Type} [Ring A] {I:Ideal A} [I.IsTwoSided]
    (hnil:IsNilpotent I) (hss:jacobson (A⧸I) = ⊥) :
    jacobson A=I:=by
  refine le_antisymm (fun x hx => ?_) (fun x hx => ?_)
  · have hmk:=qq (Ideal.Quotient.mk I)
      zQS hx
    rw [hss,zMb] at hmk;exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · rw [qy]
    intro y
    obtain ⟨m,hm⟩:=hnil
    have vbd:I ^ m = ⊥ := hm
    have hxy:x*y∈I:=zMR y I hx
    have hnp:IsNilpotent (-(x*y)) :=
      IsNilpotent.neg ⟨m,(zMb A).mp (vbd ▸ Ideal.pow_mem_pow hxy m)⟩
    simpa [sub_eq_add_neg] using hnp.isUnit_one_sub
lemma qfb {K:Type} [Field K] (n:ℕ) :
    jacobson (Fin n → K) = ⊥:=by
  rw [zeb]
  intro f hf;rw [zMb]
  ext i
  change f i=0
  by_contra hfi
  classical
  let g:Fin n → K:=fun j=>if j=i then -(f i)⁻¹ else 0
  obtain ⟨u,hu⟩:=qy.mp hf g
  have h0:(1+f*g) i=0:=by simp [g,mul_neg,mul_inv_cancel₀ hfi]
  have h1:((1+f*g) * ↑u⁻¹) i=1:=by rw [← hu,zMI];rfl
  rw [Pi.mul_apply,h0,z0m] at h1;exact zero_ne_one h1
lemma q3 {K A M:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [ZAG M] [Module A M]
    (h:jacobson A•(⊤ : ZSb A M) = ⊤) :
    ZSg M:=by
  obtain ⟨m,hm⟩:=qce K A
  have hone:∀ N:ZSb A M,(1:Ideal A)•N=N:=fun N =>
    le_antisymm (Submodule.smul_le.mpr fun _ _ _ hn=>N.smul_mem _ hn)
      fun x hx=>by rw [← one_smul A x];exact zMM (by rw [Ideal.one_eq_top];trivial) hx
  have vds:∀ (I J:Ideal A) (N:ZSb A M),(I*J)•N=I•(J•N):=fun I J N =>
    le_antisymm
      (Submodule.smul_le.mpr fun _ hij x hx=>Submodule.mul_induction_on hij
        (fun a ha b hb=>by rw [mul_smul];exact zMM ha (zMM hb hx))
        (fun a b ha hb=>by rw [zas];exact zAM _ ha hb))
      (Submodule.smul_le.mpr fun a ha _ hy=>Submodule.smul_induction_on hy
        (fun b hb x hx=>by rw [← mul_smul];exact zMM (Ideal.mul_mem_mul ha hb) hx)
        (fun u v hu hv=>by rw [zsa];exact zAM _ hu hv))
  have vdz:∀ k:ℕ,(jacobson A ^ k)•(⊤ : ZSb A M) = ⊤:=fun k=>by
    induction k with
    | zero => exact hone ⊤
    | succ k ih =>
      change (jacobson A ^ k*jacobson A)•(⊤ : ZSb A M) = ⊤;rw [vds,h,ih]
  have vbd:(⊤ : ZSb A M) = ⊥:=by rw [← vdz m,show jacobson A ^ m = ⊥ from hm,Submodule.bot_smul]
  exact ⟨fun x y=>by
    have hx:x=0:=(zMb A).mp (vbd ▸ zMT)
    have hy:y=0:=(zMb A).mp (vbd ▸ zMT);rw [hx,hy]⟩
lemma qas {K A M:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [ZAG M] [Module A M] {x:M} (hx:x≠0) :
    ∃ y∈Submodule.span A ({x}:Set M),y≠0∧∀ r∈jacobson A,r•y=0:=by
  obtain ⟨m,hm⟩:=qce K A
  let S:ℕ → ZSb A M:=fun k=>(jacobson A ^ k)•Submodule.span A ({x}:Set M)
  have hS0:S 0=Submodule.span A ({x}:Set M) :=
    le_antisymm (Submodule.smul_le.mpr fun _ _ _ hn=>Submodule.smul_mem _ _ hn)
      fun z hz=>by rw [← one_smul A z];exact zMM (show (1:A)∈(1:Ideal A) by rw [Ideal.one_eq_top];trivial) hz
  have h0:S 0 ≠ ⊥:=fun hb=>hx ((zMb A).mp (by
    have vai:x∈S 0:=hS0.symm ▸ Submodule.subset_span rfl;rwa [hb] at vai))
  have hm0:S m = ⊥:=by simp only [S,show jacobson A ^ m = ⊥ from hm,Submodule.bot_smul]
  have hex:∃ k,S (k+1) = ⊥:=by
    rcases m with _ | m
    · exact absurd hm0 h0
    · exact ⟨m,hm0⟩
  classical
  let k:=Nat.find hex
  have hk1:S (k+1) = ⊥ := Nat.find_spec hex
  have hk0:S k ≠ ⊥:=by
    rcases hk_eq:k with _ | k'
    · exact h0
    · refine Nat.find_min hex ?_;omega
  obtain ⟨y,hyS,hyne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hk0
  have hyle:S k ≤ Submodule.span A ({x}:Set M):=by
    rcases k with _ | k'
    · rw [hS0]
    · exact Submodule.smul_le.mpr fun r _ _ hz=>Submodule.smul_mem _ r hz
  refine ⟨y,hyle hyS,hyne,fun r hr=>(zMb A).mp (hk1 ▸ ?_)⟩
  have hp:jacobson A ^ (k+1)=jacobson A*jacobson A ^ k:=by
    induction k with
    | zero =>
      show (1:Ideal A)*jacobson A=jacobson A*(1:Ideal A)
      rw [Ideal.one_eq_top,Ideal.top_mul,Ideal.mul_top]
    | succ t iht =>
      change jacobson A ^ (t+1)*jacobson A =
        jacobson A*(jacobson A ^ t*jacobson A)
      rw [iht,zAs]
  show r•y∈(jacobson A ^ (k+1))•Submodule.span A ({x}:Set M);rw [hp]
  exact Submodule.smul_induction_on hyS
    (fun b hb z hz=>by rw [← mul_smul];exact zMM (Ideal.mul_mem_mul hr hb) hz)
    (fun u v hu hv=>by rw [zsa];exact zAM _ hu hv)
def Qm (A:Type) [Ring A] (e:A):Type :=
  { x:A // e*x=x∧x*e=x }
namespace Qm
variable {A:Type} [Ring A] {e:A}
instance instAddCommGroup:ZAG (Qm A e) where
  zero:=⟨0,zm0 e,z0m e⟩
  add x y:=⟨x.1+y.1,by rw [zma,x.2.1,y.2.1],by rw [zam,x.2.2,y.2.2]⟩
  neg x:=⟨-x.1,by rw [mul_neg,x.2.1],by rw [neg_mul,x.2.2]⟩
  sub x y:=⟨x.1-y.1,by rw [zmb,x.2.1,y.2.1],by rw [zbm,x.2.2,y.2.2]⟩
  nsmul n x:=⟨n•x.1,by rw [zSC,x.2.1],by rw [zMA,x.2.2]⟩
  zsmul n x:=⟨n•x.1,by rw [zSC,x.2.1],by rw [zMA,x.2.2]⟩
  add_assoc a b c:=zSE (zaa a.1 b.1 c.1)
  zero_add a:=zSE (z0a a.1)
  add_zero a:=zSE (za0 a.1)
  add_comm a b:=zSE (zac a.1 b.1)
  neg_add_cancel a:=zSE (neg_add_cancel a.1)
  sub_eq_add_neg a b:=zSE (sub_eq_add_neg a.1 b.1)
  nsmul_zero a:=zSE (z0s ℕ a.1)
  nsmul_succ n a:=zSE (succ_nsmul a.1 n)
  zsmul_zero' a:=zSE (z0s ℤ a.1)
  zsmul_succ' n a:=zSE (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a:=zSE (SubNegMonoid.zsmul_neg' n a.1)
lemma qex {ι:Type} (s:Finset ι) (g : ι → Qm A e) :
    (∑ i∈s,g i).1=∑ i∈s,(g i).1:=by
  classical
  refine Finset.induction_on s rfl fun a s ha ih => ?_
  rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA ((g a).1 + ·) ih
def qb4 (he:e*e=e) (x:A):Qm A e :=
  ⟨e*x*e,by rw [← zAs,← zAs,he],by rw [zAs,he]⟩
instance instRing [he:Fact (e*e=e)]:Ring (Qm A e) :=
  { (inferInstance:ZAG (Qm A e)) with
    one:=⟨e,he.out,he.out⟩
    mul:=fun x y=>⟨x.1*y.1,by rw [← zAs,x.2.1],by rw [zAs,y.2.2]⟩
    mul_assoc:=fun a b c=>zSE (zAs a.1 b.1 c.1)
    one_mul:=fun a=>zSE a.2.1
    mul_one:=fun a=>zSE a.2.2
    left_distrib:=fun a b c=>zSE (zma a.1 b.1 c.1)
    right_distrib:=fun a b c=>zSE (zam a.1 b.1 c.1)
    zero_mul:=fun a=>zSE (z0m a.1)
    mul_zero:=fun a=>zSE (zm0 a.1)
    natCast:=fun n=>⟨(n:A)*e,
      by rw [← zAs,← (Nat.cast_commute n e).eq,zAs,he.out],
      by rw [zAs,he.out]⟩
    natCast_zero:=zSE (by show (0:ℕ)*e=(0:A);simp)
    natCast_succ:=fun n=>zSE (by
      show ((n+1:ℕ):A)*e=(n:A)*e+e;push_cast;rw [zam,z1m])
    intCast:=fun n=>⟨(n:A)*e,
      by rw [← zAs,← (Int.cast_commute n e).eq,zAs,he.out],
      by rw [zAs,he.out]⟩
    intCast_ofNat:=fun n=>zSE (by show ((n:ℕ) : ℤ)*e=(n:A)*e;simp)
    intCast_negSucc:=fun n=>zSE (by
      show (Int.negSucc n:A)*e = -(((n+1:ℕ):A)*e);rw [Int.cast_negSucc,neg_mul]) }
instance qf5 (K:Type) [CommRing K] [Algebra K A]:Module K (Qm A e) where
  smul c x:=⟨c•x.1,by rw [zSC,x.2.1],by rw [zMA,x.2.2]⟩
  one_smul x:=zSE (one_smul K x.1)
  mul_smul c d x:=zSE (mul_smul c d x.1)
  smul_zero c:=zSE (zs0 c)
  smul_add c x y:=zSE (zsa c x.1 y.1)
  add_smul c d x:=zSE (zas c d x.1)
  zero_smul x:=zSE (z0s K x.1)
instance instAlgebra (K:Type) [CommRing K] [Algebra K A] [he:Fact (e*e=e)] :
    Algebra K (Qm A e) :=
  Algebra.ofModule
    (fun c x y=>zSE (zMA c x.1 y.1))
    (fun c x y=>zSE (zSC c x.1 y.1))
instance instFD (K:Type) [Field K] [Algebra K A] [FiniteDimensional K A] :
    FiniteDimensional K (Qm A e) :=
  FiniteDimensional.of_injective
    (
     { toFun:=Subtype.val,map_add':=fun _ _ => rfl,
       map_smul':=fun _ _ => rfl }:Qm A e →ₗ[K] A)
    zVI
end Qm
def Qx {A:Type} [Ring A] (e:A):Prop :=
  e≠0∧e*e=e ∧
    ∀ f:A,e*f=f → f*e=f → f*f=f → f=0∨f=e
lemma qdz {K A:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (e:A) (he:e*e=e) :
    ∃ (m:ℕ) (f:Fin m → A),
      (∀ a,Qx (f a)) ∧
      (∀ a b,a≠b → f a*f b=0) ∧
      (∑ a:Fin m,f a)=e:=by
  let rSub:A → ZSb K A:=fun u =>
    { carrier:={ x:A | u*x=x }
      add_mem':=fun {x y} hx hy=>by show u*(x+y)=x+y;rw [zma,hx,hy]
      zero_mem':=zm0 u
      smul_mem':=fun c {x} hx=>by show u*(c•x)=c•x;rw [zSC,hx] }
  suffices h:∀ d:ℕ,∀ u:A,u*u=u → finrank K (rSub u)=d →
      ∃ (m:ℕ) (f:Fin m → A),
        (∀ a,Qx (f a))∧(∀ a b,a≠b → f a*f b=0)∧(∑ a:Fin m,f a)=u by
    exact h _ e he rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro u hu hdim
    by_cases hu0:u=0
    · exact ⟨0,Fin.elim0,fun a=>Fin.elim0 a,fun a=>Fin.elim0 a,by simp [hu0]⟩
    by_cases hprim:Qx u
    · exact ⟨1,fun _ => u,fun _ => hprim,fun a b hab=>absurd (zEl a b) hab,
        by simp⟩
    have vhy:∃ g:A,u*g=g∧g*u=g∧g*g=g∧g≠0∧g≠u:=by
      by_contra vap;apply hprim;refine ⟨hu0,hu,fun g h1 h2 h3 => ?_⟩
      by_contra hno;exact vap ⟨g,h1,h2,h3,fun h=>hno (Or.inl h),fun h=>hno (Or.inr h)⟩
    obtain ⟨g,hgu,hug,hgg,hg0,hgnu⟩:=vhy
    let g':A:=u-g
    have vdj:g'≠0:=sub_ne_zero.mpr (Ne.symm hgnu)
    have vgs:g'*g'=g':=by simp only [g',zbm,zmb,hu,hgu,hug,hgg];abel
    have vib:g*g'=0:=by simp only [g',zmb,hug,hgg,zsf]
    have viu:g'*g=0:=by simp only [g',zbm,hgu,hgg,zsf]
    have hlt1:finrank K (rSub g) < d:=by
      rw [← hdim]
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (fun x hx=>by show u*x=x;rw [← hx,← zAs,hgu]) fun heq=>vdj ?_)
      have vai:g'∈rSub u:=by show u*g'=g';simp [g',mul_sub,hu,hgu]
      rw [← heq] at vai
      have:g*g'=g':=vai
      rwa [vib,eq_comm] at this
    have hlt2:finrank K (rSub g') < d:=by
      rw [← hdim]
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
        (fun x hx=>by show u*x=x;rw [← hx,← zAs];simp [g',mul_sub,hu,hgu])
        fun heq=>hg0 ?_)
      have vai:g∈rSub u:=hgu;rw [← heq] at vai
      have:g'*g=g:=vai
      rwa [viu,eq_comm] at this
    obtain ⟨m1,f1,hp1,ho1,hs1⟩:=ih _ hlt1 g hgg rfl
    obtain ⟨m2,f2,hp2,ho2,hs2⟩:=ih _ hlt2 g' vgs rfl
    have hf1g:∀ a,f1 a*g=f1 a:=fun a=>by
      rw [← hs1,zFm,zF1 a
        (fun b _ hba=>ho1 a b (Ne.symm hba)) (fun ha=>absurd (zMU a) ha),
        (hp1 a).2.1]
    have hgf1:∀ a,g*f1 a=f1 a:=fun a=>by
      rw [← hs1,zFs,zF1 a
        (fun b _ hba=>ho1 b a hba) (fun ha=>absurd (zMU a) ha),(hp1 a).2.1]
    have vgy:∀ b,f2 b*g'=f2 b:=fun b=>by
      rw [← hs2,zFm,zF1 b
        (fun c _ hcb=>ho2 b c (Ne.symm hcb)) (fun hb=>absurd (zMU b) hb),
        (hp2 b).2.1]
    have vg2:∀ b,g'*f2 b=f2 b:=fun b=>by
      rw [← hs2,zFs,zF1 b
        (fun c _ hcb=>ho2 c b hcb) (fun hb=>absurd (zMU b) hb),(hp2 b).2.1]
    refine ⟨m1+m2,Fin.append f1 f2,
      fun i=>Fin.addCases (fun a=>by simpa using hp1 a) (fun b=>by simpa using hp2 b) i,
      fun i j hij => ?_,?_⟩
    · revert hij;refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · refine Fin.addCases (fun a' hij => ?_) (fun b' _ => ?_) j
        · simp only [Fin.append_left];exact ho1 a a' fun h=>hij (zCA (Fin.castAdd _) h)
        · simp only [Fin.append_left,Fin.append_right]
          rw [← hf1g a,← vg2 b',zAs,← zAs g g',vib,z0m,zm0]
      · refine Fin.addCases (fun a' _ => ?_) (fun b' hij => ?_) j
        · simp only [Fin.append_left,Fin.append_right]
          rw [← vgy b,← hgf1 a',zAs,← zAs g' g,viu,z0m,zm0]
        · simp only [Fin.append_right];exact ho2 b b' fun h=>hij (zCA (Fin.natAdd _) h)
    · rw [Fin.sum_univ_add];simp [hs1,hs2,g']
lemma qbn {K R:Type} [Field K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] [Nontrivial R]
    (hno:∀ f:R,f*f=f → f=0∨f=1) (x:R) :
    IsUnit x∨IsNilpotent x:=by
  let S:=Algebra.adjoin K ({x}:Set R)
  let xs:S:=⟨x,Algebra.subset_adjoin rfl⟩
  have vbx:∀ a b:S,a*b=b*a:=fun a b=>zSE (by
    obtain ⟨pa,hpa⟩:=(SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval K x) a.1).mp a.2
    obtain ⟨pb,hpb⟩:=(SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval K x) b.1).mp b.2
    show a.1*b.1=b.1*a.1;rw [← hpa,← hpb,← zMm,zmc pa pb,zMm])
  let L:S →ₗ[K] S:=LinearMap.mulLeft K xs
  have vgn:Antitone (fun m:ℕ=>LinearMap.range (L ^ m)):=fun a b hab _ ⟨z,hz⟩ =>
    ⟨(L ^ (b-a)) z,by rw [← hz,← Module.End.mul_apply,← pow_add,Nat.add_sub_of_le hab]⟩
  have vhw:∃ k:ℕ,1 ≤ k∧LinearMap.range (L ^ (2*k))=LinearMap.range (L ^ k):=by
    by_contra vee
    push Not at vee
    have hlt:∀ k:ℕ,1 ≤ k →
        finrank K (LinearMap.range (L ^ (2*k))) <
          finrank K (LinearMap.range (L ^ k)):=fun k hk =>
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vgn (by omega)) (vee k hk))
    have hbd:∀ t:ℕ,finrank K (LinearMap.range (L ^ (2 ^ t)))+t ≤
        finrank K (LinearMap.range (L ^ 1)):=fun t=>by
      induction t with
      | zero => simp
      | succ t ih =>
        have h1:2 ^ (t+1)=2*2 ^ t:=by ring
        have h2:=hlt (2 ^ t) (Nat.one_le_pow t 2 (by omega));rw [← h1] at h2;omega
    have:=hbd (finrank K (LinearMap.range (L ^ 1))+1)
    omega
  obtain ⟨k,hk,vdq⟩:=vhw
  have vdz:∀ m (z:S),(L ^ m) z=xs ^ m*z:=fun m=>by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z;rw [pow_succ',Module.End.mul_apply,ih];simp [L,pow_succ',mul_assoc]
  have vai:xs ^ k∈LinearMap.range (L ^ (2*k)):=by rw [vdq];exact ⟨1,by rw [vdz,zm1]⟩
  obtain ⟨ys,hys⟩:=vai;rw [vdz] at hys
  let fs:S:=xs ^ k*ys
  have hfs:fs*fs=fs:=by
    calc fs * fs = xs ^ k * (ys * xs ^ k) * ys := by simp [fs, mul_assoc]
      _ = xs ^ k*(xs ^ k*ys)*ys:=by rw [vbx ys (xs ^ k)]
      _ = (xs ^ (2*k)*ys)*ys:=by rw [← zAs,← pow_add,two_mul,zAs]
      _ = fs:=by rw [hys]
  rcases hno fs.1 (zCA Subtype.val hfs) with hf0 | hf1
  · right
    refine ⟨k,?_⟩
    have h0:xs ^ k=0:=by
      rw [← hys,two_mul,pow_add,zAs]
      exact zSE (show x ^ k*fs.1=0 by rw [hf0,zm0])
    exact zCA Subtype.val h0
  · left
    let inv:S:=xs ^ (k-1)*ys
    have vds:xs*inv=1:=zSE (by
      have:xs*inv=fs:=by simp only [inv,fs,← zAs,← pow_succ',Nat.sub_add_cancel hk]
      exact (zCA Subtype.val this).trans hf1)
    have vgv:inv*xs=1:=(vbx inv xs).trans vds
    exact ⟨⟨x,inv.1,zCA Subtype.val vds,zCA Subtype.val vgv⟩,rfl⟩
lemma qec {K R:Type} [Field K] [IsAlgClosed K] [Ring R] [Algebra K R]
    [FiniteDimensional K R] [Nontrivial R]
    (hno:∀ f:R,f*f=f → f=0∨f=1) :
    (∀ x:R,¬ IsUnit x↔x∈jacobson R) ∧
    (∀ x:R,∃ c:K,x-algebraMap K R c∈jacobson R):=by
  have vgf:∀ x:R,¬ IsUnit x↔x∈jacobson R:=fun x=>by
    refine ⟨fun hnu=>qy.mpr fun y => ?_,fun hx ⟨u,hu⟩ => ?_⟩
    · have hnxy:¬ IsUnit (-(x*y)):=fun hu=>by
        obtain ⟨u,hu_eq⟩:=hu.neg;rw [neg_neg] at hu_eq
        have h1:x*(y * ↑u⁻¹)=1:=by rw [← zAs,← hu_eq,zMI]
        rcases qbn (K:=K) hno x with hx | ⟨m,hm⟩
        · exact hnu hx
        · have vdz:∀ t,x ^ t*(y * ↑u⁻¹) ^ t=1:=fun t=>by
            induction t with
            | zero => simp
            | succ t ih =>
              calc x ^ (t + 1) * (y * ↑u⁻¹) ^ (t + 1)
                  = x ^ t*(x*(y * ↑u⁻¹))*(y * ↑u⁻¹) ^ t:=by rw [pow_succ,pow_succ'];simp [mul_assoc]
                _ = 1:=by rw [h1,zm1,ih]
          have h0:=vdz m;rw [hm,z0m] at h0;exact zero_ne_one h0
      exact ((qbn (K:=K) hno (-(x*y))).resolve_left
        hnxy).isUnit_one_sub |> fun h=>by simpa [sub_eq_add_neg] using h
    · subst hu
      have vai:=zMR (↑u⁻¹) (jacobson R) hx;rw [zMI] at vai
      exact qa0 (K:=K) (z1m 1) z10 vai
  refine ⟨vgf,fun x => ?_⟩
  have hint:IsIntegral K x:=Algebra.IsIntegral.isIntegral x
  let p:=minpoly K x
  obtain ⟨c,hc⟩:=IsAlgClosed.exists_root p (by
    rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact ne_of_gt (WithBot.coe_pos.mpr (minpoly.natDegree_pos hint)))
  refine ⟨c,(vgf _).mp fun ⟨u,hu⟩ => ?_⟩
  obtain ⟨q,hq⟩:=Polynomial.dvd_iff_isRoot.mpr hc
  have hq0:q≠0:=fun h=>minpoly.ne_zero hint (hq.trans (by rw [h,zm0]))
  have vfb:(Polynomial.aeval x) p=0:=minpoly.aeval K x
  rw [hq,zMm,show (Polynomial.aeval x) (Polynomial.X-Polynomial.C c) =
    x-algebraMap K R c by simp,← hu] at vfb
  have vf2:(Polynomial.aeval x) q=0:=by rw [← z1m ((Polynomial.aeval x) q),← zIM u,zAs,vfb,zm0]
  have hlt:q.natDegree < p.natDegree:=by
    rw [hq,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq0,
      Polynomial.natDegree_X_sub_C];omega
  have hmon:q.Monic:=by
    exact Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C c) (hq ▸ minpoly.monic hint)
  exact not_le_of_gt (by
    rw [Polynomial.degree_eq_natDegree hq0,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero hint)]
    exact WithBot.coe_lt_coe.mpr hlt) (minpoly.degree_le_of_ne_zero K x hq0 vf2)
lemma qcm {A:Type} [Ring A] {e a:A}
    (_ : e*e=e) (hea:e*a=a) (hu:IsUnit (1+a*e)) :
    IsUnit (1+a):=by
  obtain ⟨w,hw⟩:=hu
  let z:A:=a*(1-e)
  have vb9:1+a=(1+a*e)+z:=by simp [z,mul_sub,mul_one]
  have h1e:(1-e)*a=0:=by rw [zbm,z1m,hea,zsf]
  have h1ew:(1-e)*(↑w⁻¹ : A)=1-e:=by
    calc (1 - e) * (↑w⁻¹ : A)
        = (1-e)*(1+a*e) * ↑w⁻¹:=by rw [zma,zm1,← zAs (1-e) a,h1e,z0m,za0]
      _ = 1-e:=by rw [zAs,← hw,zMI,zm1]
  have hzw:z * ↑w⁻¹ = z:=by simp only [z,zAs];rw [h1ew]
  have hza:z*a=0:=by
    calc z * a = a * ((1 - e) * a) := by simp [z, mul_assoc]
      _ = 0:=by rw [h1e,zm0]
  have hz2:z*z=0:=by simp only [z];rw [← zAs z a,hza,z0m]
  let inv:A := ↑w⁻¹ * (1-z)
  refine ⟨⟨1+a,inv,?_,?_⟩,rfl⟩
  · calc (1 + a) * inv = ((1 + a * e) * ↑w⁻¹ + z * ↑w⁻¹) * (1 - z) := by
          simp only [inv];rw [← zAs,vb9,zam]
      _ = (1+z)*(1-z):=by rw [← hw,zMI,hzw]
      _ = 1-z*z:=by noncomm_ring
      _ = 1:=by rw [hz2,zb0]
  · have vb7:(1-z)*(1+a)=1+a*e:=by
      calc (1 - z) * (1 + a) = 1 + a - z - z * a := by noncomm_ring
        _ = 1+a*e:=by rw [hza,zb0,vb9,add_sub_cancel_right]
    calc inv * (1 + a) = ↑w⁻¹ * ((1 - z) * (1 + a)) := by simp [inv, mul_assoc]
      _ = 1:=by rw [vb7,← hw,zIM]
lemma qai {A:Type} [Ring A] {e:A} (he:e*e=e) (x:Qm A e) :
    let _ : Fact (e*e=e):=⟨he⟩
    x∈jacobson (Qm A e)↔x.1∈jacobson A:=by
  let _ : Fact (e*e=e):=⟨he⟩
  constructor
  · intro hx
    rw [qy]
    intro y
    obtain ⟨u,hu⟩:=qy.mp hx (Qm.qb4 he y)
    have vda:(u:Qm A e).1=e+x.1*y*e:=by
      have:=zCA Subtype.val hu
      change (u:Qm A e).1=e+x.1*(e*y*e) at this;rwa [← zAs x.1 (e*y) e,← zAs x.1 e y,x.2.2] at this
    let w:A:=((u⁻¹ : (Qm A e)ˣ):Qm A e).1
    have hwe:=((u⁻¹ : (Qm A e)ˣ):Qm A e).2
    have huw:(e+x.1*y*e)*w=e:=by rw [← vda];exact zCA Subtype.val (zMI u)
    have hwu:w*(e+x.1*y*e)=e:=by rw [← vda];exact zCA Subtype.val (zIM u)
    have vh0:IsUnit (1+x.1*y*e):=by
      have h11:(1-e)*(1-e)=1-e:=by simp [sub_mul,mul_sub,he]
      have h1w:(1-e)*w=0:=by rw [zbm,z1m,hwe.1,zsf]
      have hw1:w*(1-e)=0:=by rw [zmb,zm1,hwe.2,zsf]
      have h1x:(1-e)*(e+x.1*y*e)=0:=by
        rw [zma,zbm,z1m,he,zsf,z0a,← zAs,← zAs,
          zbm,z1m,x.2.1,zsf,z0m,z0m]
      have hx1:(e+x.1*y*e)*(1-e)=0:=by simp [add_mul,mul_sub,mul_assoc,he]
      refine ⟨⟨1+x.1*y*e,1-e+w,?_,?_⟩,rfl⟩
      · calc (1 + x.1 * y * e) * (1 - e + w)
            = ((1-e)+(e+x.1*y*e))*((1-e)+w):=by congr 1;abel
          _ = (1-e)*(1-e)+(1-e)*w+(e+x.1*y*e)*(1-e) +
                (e+x.1*y*e)*w:=by noncomm_ring
          _ = 1:=by rw [h11,h1w,hx1,huw];abel
      · calc (1 - e + w) * (1 + x.1 * y * e)
            = ((1-e)+w)*((1-e)+(e+x.1*y*e)):=by congr 1;abel
          _ = (1-e)*(1-e)+(1-e)*(e+x.1*y*e)+w*(1-e) +
                w*(e+x.1*y*e):=by noncomm_ring
          _ = 1:=by rw [h11,h1x,hw1,hwu];abel
    exact qcm he (by rw [← zAs,x.2.1]) vh0
  · intro hx
    rw [qy]
    intro y
    obtain ⟨u,hu⟩:=qy.mp hx y.1
    let inv:Qm A e:=Qm.qb4 he (↑u⁻¹)
    refine ⟨⟨1+x*y,inv,zSE ?_,zSE ?_⟩,rfl⟩
    · show (e+x.1*y.1)*(e * ↑u⁻¹ * e)=e
      have vbx:(e+x.1*y.1)*e=e*(1+x.1*y.1):=by rw [zam,zma,he,zm1,zAs,y.2.2,← zAs,x.2.1]
      rw [← zAs,← zAs,vbx,zAs e,← hu,zMI,zm1,he]
    · show (e * ↑u⁻¹ * e)*(e+x.1*y.1)=e
      have vbx:e*(e+x.1*y.1)=(1+x.1*y.1)*e:=by rw [zma,zam,he,z1m,← zAs,x.2.1,zAs,y.2.2]
      rw [zAs (e * ↑u⁻¹) e,vbx,← zAs (e * ↑u⁻¹),zAs e (↑u⁻¹),← hu,zIM,
        zm1,he]
lemma qcf {K A:Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e:A} (he:Qx e) :
    (∀ x:A,∃ c:K,e*x*e-algebraMap K A c*e∈jacobson A) ∧
    (∀ x:A,e*x*e ∉ jacobson A →
      ∃ w:A,e*w=w∧w*e=w∧(e*x*e)*w=e∧w*(e*x*e)=e):=by
  let _ : Fact (e*e=e):=⟨he.2.1⟩
  have:Nontrivial (Qm A e) :=
    ⟨⟨e,he.2.1,he.2.1⟩,⟨0,zm0 e,z0m e⟩,fun h=>he.1 (zCA Subtype.val h)⟩
  have hno:∀ f:Qm A e,f*f=f → f=0∨f=1:=fun f hff =>
    (he.2.2 f.1 f.2.1 f.2.2 (zCA Subtype.val hff)).imp zSE zSE
  obtain ⟨vgf,hdec⟩:=qec (K:=K) (R:=Qm A e) hno
  refine ⟨fun x => ?_,fun x hx => ?_⟩
  · obtain ⟨c,hc⟩:=hdec (Qm.qb4 he.2.1 x)
    have vai:=(qai he.2.1 _).mp hc
    have vda:(Qm.qb4 he.2.1 x-algebraMap K (Qm A e) c).1 =
        e*x*e-algebraMap K A c*e:=by
      show e*x*e-c•e = _;rw [zAS]
    rw [vda] at vai;exact ⟨c,vai⟩
  · have hnu:IsUnit (Qm.qb4 he.2.1 x):=by
      by_contra h;exact hx ((qai he.2.1 _).mp ((vgf _).mp h))
    obtain ⟨u,hu⟩:=hnu
    let wi:Qm A e := ↑u⁻¹
    refine ⟨wi.1,wi.2.1,wi.2.2,?_,?_⟩
    · have:=zCA Subtype.val (zMI u);rwa [hu] at this
    · have:=zCA Subtype.val (zIM u);rwa [hu] at this
lemma qdj {K A:Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e f:A} (he:Qx e) (hf:Qx f) :
    (∃ u v:A,e*u=u∧u*f=u∧f*v=v∧v*e=v∧u*v=e∧v*u=f) ∨
    (∀ x:A,e*x*f∈jacobson A):=by
  by_cases vap:∀ x:A,e*x*f∈jacobson A
  · exact Or.inr vap
  · left
    push Not at vap
    obtain ⟨x,hx⟩:=vap
    have hny:∃ y:A,e*(x*f*y)*e ∉ jacobson A:=by
      by_contra h;push Not at h
      refine hx (qy.mpr fun y => ?_)
      have hu:IsUnit (1+(e*x*f*y)*e):=by simpa [mul_assoc] using qy.mp (h y) 1
      exact qcm he.2.1 (by simp [← mul_assoc,he.2.1]) hu
    obtain ⟨y,hy⟩:=hny
    obtain ⟨w,_,hwe,hxw,_⟩:=(qcf (K:=K) he).2 (x*f*y) hy
    let u:A:=e*x*f
    let v:A:=f*y*e*w
    have huv:u*v=e:=by
      calc (e * x * f) * (f * y * e * w) = e * (x * (f * f) * y) * e * w := by simp only [zAs]
        _ = (e*(x*f*y)*e)*w:=by rw [hf.2.1]
        _ = e:=hxw
    have hvu:(v*u)*(v*u)=v*u:=by
      calc v * u * (v * u) = v * (u * v) * u := by simp [mul_assoc]
        _ = v*u:=by rw [huv];simp [v,mul_assoc,hwe]
    rcases hf.2.2 (v*u) (by simp [v,← mul_assoc,hf.2.1])
      (by simp [u,mul_assoc,hf.2.1]) hvu with h0 | h1
    · refine absurd (?_ : e=0) he.1
      calc e = u * (v * u) * v := by
            rw [← zAs u v u,huv,zAs,huv,he.2.1]
        _ = 0:=by rw [h0,zm0,z0m]
    · exact ⟨u,v,by simp [u,← mul_assoc,he.2.1],by simp [u,mul_assoc,hf.2.1],
        by simp [v,← mul_assoc,hf.2.1],by simp [v,mul_assoc,hwe],huv,h1⟩
abbrev Q2 (A:Type) [Ring A] (e:A):Type :=
  (Ideal.span ({e}:Set A)) ⧸
    Submodule.comap (Submodule.subtype (Ideal.span ({e}:Set A):ZSb A A))
      (jacobson A:ZSb A A)
lemma qcu {A P:Type} [Ring A] [ZAG P] [Module A P]
    (N:ZSb A P):IsSimpleModule A (P⧸N)↔IsCoatom N:=by
  constructor
  · intro h
    have hnt:Nontrivial (P⧸N):=IsSimpleModule.nontrivial A (P⧸N)
    refine ⟨fun ht => ?_,fun M hNM => ?_⟩
    · obtain ⟨q,hq⟩:=exists_ne (0:P⧸N)
      obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective N q;exact hq ((zS0 N).mpr (ht ▸ zMT))
    · obtain ⟨x,hxM,hxN⟩:=SetLike.exists_of_lt hNM
      have hne:M.map N.mkQ ≠ ⊥:=fun hb =>
        hxN ((zS0 N).mp
          ((zMb A).mp (hb ▸ ⟨x,hxM,rfl⟩)))
      have vbf:M.map N.mkQ = ⊤ := (eq_bot_or_eq_top _).resolve_left hne;rw [zet];intro y _
      obtain ⟨z,hzM,hzy⟩:=(vbf ▸ zMT:N.mkQ y∈M.map N.mkQ)
      have hyz:y-z∈N:=(zS0 N).mp (by
        change N.mkQ (y-z)=0;rw [zM3,hzy,zsf])
      simpa using M.add_mem (lt_iff_le_and_ne.mp hNM |>.1 hyz) hzM
  · intro hco
    have:Nontrivial (ZSb A (P⧸N)):=⟨⟨⊥,⊤,fun hbt=>hco.1 (eq_top_iff.mpr fun x _ =>
      (zS0 N).mp
        ((zMb A).mp (hbt.symm ▸ zMT)))⟩⟩
    have:IsSimpleOrder (ZSb A (P⧸N)):=⟨fun L=>by
    by_cases hL:L = ⊥
    · exact Or.inl hL
    · right
      obtain ⟨q,hqL,hq0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hL
      obtain ⟨x,rfl⟩:=Submodule.Quotient.mk_surjective N q
      have hxN:x ∉ N:=fun h=>hq0 ((zS0 N).mpr h)
      have hlt:N < L.comap N.mkQ:=lt_of_le_of_ne
        (fun z hz=>by
          show N.mkQ z∈L;rw [show N.mkQ z=0 from (zS0 N).mpr hz]
          exact L.zero_mem)
        (fun heq=>hxN (heq ▸ hqL))
      have vbf:=hco.2 _ hlt
      exact eq_top_iff.mpr fun r _=>by obtain ⟨y,rfl⟩:=Submodule.Quotient.mk_surjective N r;show y∈L.comap N.mkQ;rw [vbf];trivial⟩
    exact ⟨⟩
lemma qba {A:Type} [Ring A] {e x:A} (he:e*e=e)
    (hx:x∈Ideal.span ({e}:Set A)):x*e=x :=
  Submodule.span_induction (fun y hy=>by rcases hy with rfl;exact he)
    (z0m e) (fun a b _ _ ha hb=>by rw [zam,ha,hb])
    (fun a b _ hb=>by show (a*b)*e=a*b;rw [zAs,hb]) hx
lemma qdh {K A:Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e:A} (he:Qx e) :
    IsSimpleModule A (Q2 A e):=by
  let P:=Ideal.span ({e}:Set A)
  let N:ZSb A P:=Submodule.comap (Submodule.subtype (P:ZSb A A)) (jacobson A:ZSb A A)
  have heP:e∈P:=Ideal.subset_span rfl
  have heN:(⟨e,heP⟩:P) ∉ N:=qa0 (K:=K) he.2.1 he.1
  refine (qcu N).mpr
    ⟨fun vbf=>heN (vbf ▸ zMT),fun M hNM => ?_⟩
  obtain ⟨⟨x,hxP⟩,hxM,hxN⟩:=SetLike.exists_of_lt hNM
  have hxe:x*e=x:=qba he.2.1 hxP
  have hny:∃ y:A,e*(y*x)*e ∉ jacobson A:=by
    by_contra h;push Not at h
    refine hxN (qc3.mpr fun y => ?_)
    have hu:IsUnit (1+(e*(y*x)*e)*1):=qy.mp (h y) 1
    have hu':IsUnit (1+(e*y)*x):=by simpa [mul_one,mul_assoc,hxe] using hu
    have hu2:IsUnit (1+x*(e*y)):=qa9 (e*y) x hu';rw [← zAs,hxe] at hu2
    exact qa9 x y hu2
  obtain ⟨y,hy⟩:=hny
  obtain ⟨w,_,hwe,_,hwx⟩:=(qcf (K:=K) he).2 (y*x) hy
  have heM:(⟨e,heP⟩:P)∈M:=by
    have:(w*e*y)•(⟨x,hxP⟩:P)=⟨e,heP⟩:=zSE (by
      show w*e*y*x=e
      calc w * e * y * x = w * e * y * (x * e) := by rw [hxe]
        _ = w*(e*(y*x)*e):=by simp only [zAs]
        _ = e:=hwx)
    rw [← this];exact M.smul_mem _ hxM
  rw [zet]
  rintro ⟨z,hzP⟩ _
  have:z•(⟨e,heP⟩:P)=⟨z,hzP⟩:=zSE (qba he.2.1 hzP)
  rw [← this];exact M.smul_mem z heM
lemma qdn {K A:Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {e f:A} (he:Qx e) (hf:Qx f) :
    ZNe (Q2 A e ≃ₗ[A] Q2 A f) ↔
      ∃ u v:A,e*u=u∧u*f=u∧f*v=v∧v*e=v∧u*v=e∧v*u=f:=by
  let Pe:=Ideal.span ({e}:Set A)
  let Ne:ZSb A Pe:=Submodule.comap (Submodule.subtype (Pe:ZSb A A)) (jacobson A:ZSb A A)
  let Pf:=Ideal.span ({f}:Set A)
  let Nf:ZSb A Pf:=Submodule.comap (Submodule.subtype (Pf:ZSb A A)) (jacobson A:ZSb A A)
  constructor
  · rintro ⟨φ⟩
    refine (qdj (K:=K) he hf).resolve_right fun vap => ?_
    let xe:Q2 A e:=Submodule.Quotient.mk ⟨e,Ideal.subset_span rfl⟩
    have hxe:e•xe=xe :=
      zCA Submodule.Quotient.mk (zSE (show e*e=e from he.2.1))
    obtain ⟨⟨z,hzPf⟩,vev⟩:=Submodule.Quotient.mk_surjective Nf (φ xe)
    have hez:e*z∈jacobson A:=by rw [← qba hf.2.1 hzPf,← zAs];exact vap z
    have h0 : φ xe=0:=by
      rw [← φ.map_smul e xe |> fun h=>h.symm.trans (zCA φ hxe),← vev];exact (zS0 Nf).mpr hez
    exact qa0 (K:=K) he.2.1 he.1
      ((zS0 Ne).mp (φ.injective (h0.trans (zMz φ).symm)))
  · rintro ⟨u,v,_,huf,_,hve,huv,hvu⟩
    have vea:∀ {b w:A},w*b=w → ∀ z:A,z*w∈Ideal.span ({b}:Set A) :=
      fun {b w} hwb z=>by rw [← hwb,← zAs];exact zML _ _ (Ideal.subset_span rfl)
    let eqP:Pe ≃ₗ[A] Pf:=LinearEquiv.ofLinearMap
      { toFun:=fun x=>⟨x.1*u,vea huf x.1⟩
        map_add':=fun x y=>zSE (zam x.1 y.1 u)
        map_smul':=fun r x=>zSE (zAs r x.1 u) }
      { toFun:=fun x=>⟨x.1*v,vea hve x.1⟩
        map_add':=fun x y=>zSE (zam x.1 y.1 v)
        map_smul':=fun r x=>zSE (zAs r x.1 v) }
      (zLE fun x=>zSE (by
        show x.1*v*u=x.1;rw [zAs,hvu,qba hf.2.1 x.2]))
      (zLE fun x=>zSE (by
        show x.1*u*v=x.1;rw [zAs,huv,qba he.2.1 x.2]))
    refine ⟨Submodule.Quotient.equiv Ne Nf eqP ?_⟩
    ext ⟨x,hx⟩
    simp only [Submodule.mem_map]
    refine ⟨fun ⟨⟨y,_⟩,hyJ,hyx⟩ => ?_,fun hxJ => ?_⟩
    · have h1:y*u=x:=zCA Subtype.val hyx
      change x∈jacobson A;rw [← h1];exact zMR u _ hyJ
    · refine ⟨⟨x*v,vea hve x⟩,show x*v∈jacobson A from zMR v _ hxJ,zSE ?_⟩
      show x*v*u=x;rw [zAs,hvu,qba hf.2.1 hx]
lemma qdp {K A:Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {m:ℕ} {f:Fin m → A}
    (hp:∀ a,Qx (f a)) (hs:(∑ a:Fin m,f a)=1)
    (M:Type) [ZAG M] [Module A M] [IsSimpleModule A M] :
    ∃ a:Fin m,ZNe (M ≃ₗ[A] Q2 A (f a)):=by
  have:Nontrivial M:=IsSimpleModule.nontrivial A M
  obtain ⟨x,hx⟩:=exists_ne (0:M)
  have hex:∃ a:Fin m,f a•x≠0:=by
    by_contra h;push Not at h
    exact hx (by rw [← one_smul A x,← hs,zSm];simp [h])
  obtain ⟨a,ha⟩:=hex
  let Pa:=Ideal.span ({f a}:Set A)
  let Na:ZSb A Pa:=Submodule.comap (Submodule.subtype (Pa:ZSb A A)) (jacobson A:ZSb A A)
  let φ : Pa →ₗ[A] M :=
    { toFun:=fun z=>z.1•x
      map_add':=fun u v=>zas u.1 v.1 x
      map_smul':=fun r u=>mul_smul r u.1 x }
  have vaj:Surjective φ:=by
    rw [← zRT]
    exact (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun hb =>
      ha ((zMb A).mp (hb ▸ (⟨⟨f a,Ideal.subset_span rfl⟩,rfl⟩:f a•x∈LinearMap.range φ)))
  have hJM:jacobson A•(⊤ : ZSb A M) = ⊥ :=
    (eq_bot_or_eq_top _).resolve_right fun ht =>
      hx (@Subsingleton.elim M (q3 (K:=K) ht) x 0)
  have vfm:Na ≤ LinearMap.ker φ:=fun w hw =>
    (zMb _).mp (hJM ▸ zMM hw zMT)
  have:=qdh (K:=K) (hp a)
  have hco:IsCoatom Na:=(qcu Na).mp inferInstance
  have veh:LinearMap.ker φ ≠ ⊤:=fun ht =>
    ha (LinearMap.mem_ker.mp (ht ▸ (zMT:(⟨f a,Ideal.subset_span rfl⟩:Pa) ∈ ⊤)))
  have heq:Na=LinearMap.ker φ :=
    (lt_or_eq_of_le vfm).resolve_left fun hlt=>veh (hco.2 _ hlt)
  exact ⟨a,⟨((Submodule.quotEquivOfEq Na (LinearMap.ker φ) heq).trans
    (φ.quotKerEquivOfSurjective vaj)).symm⟩⟩
structure Qb (K A:Type) [Field K] [Ring A] [Algebra K A] (n:ℕ) where
  e:Fin n → A
  e_ne:∀ i,e i≠0
  e_idem:∀ i,e i*e i=e i
  e_orth:∀ {i j},i≠j → e i*e j=0
  sum_e:(∑ i:Fin n,e i)=1
  diag:∀ i x,∃ c:K,e i*x*e i-algebraMap K A c*e i∈jacobson A
  off:∀ {i j},i≠j → ∀ x,e i*x*e j∈jacobson A
structure Qt (K A:Type) [Field K] [Ring A] [Algebra K A] (n:ℕ) where
  m:ℕ
  f:Fin m → A
  f_idem:∀ a,f a*f a=f a
  f_orth:∀ {a b},a≠b → f a*f b=0
  sum_f:(∑ a:Fin m,f a)=1
  rep:Fin n → Fin m
  cls:Fin m → Fin n
  cls_rep:∀ i,cls (rep i)=i
  u:Fin m → A
  v:Fin m → A
  u_left:∀ a,f (rep (cls a))*u a=u a
  u_right:∀ a,u a*f a=u a
  v_left:∀ a,f a*v a=v a
  v_right:∀ a,v a*f (rep (cls a))=v a
  uv:∀ a,u a*v a=f (rep (cls a))
  vu:∀ a,v a*u a=f a
  u_rep:∀ i,u (rep i)=f (rep i)
  v_rep:∀ i,v (rep i)=f (rep i)
  f_ne:∀ i,f (rep i)≠0
  f_diag:∀ i x,∃ c:K,f (rep i)*x*f (rep i)-algebraMap K A c*f (rep i)∈jacobson A
  f_off:∀ {i j},i≠j → ∀ x,f (rep i)*x*f (rep j)∈jacobson A
lemma qc4 {K A:Type} [Field K] [IsAlgClosed K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {n:ℕ} (vb2:ZHN A n) :
    ZNe (Qt K A n):=by
  classical
  obtain ⟨m,f,hp,ho,hs⟩:=qdz (K:=K) (1:A) (z1m 1)
  obtain ⟨S,hgrp,hmod,hS_simp,hS_inj,hS_all⟩:=vb2
  let _ := hgrp;let _ := hmod
  have vil:∀ a:Fin m,∃ i:Fin n,ZNe (Q2 A (f a) ≃ₗ[A] S i):=fun a =>
    hS_all (Q2 A (f a)) (qdh (K:=K) (hp a))
  let cls:Fin m → Fin n:=fun a=>zCh (vil a)
  have vau:∀ a,ZNe (Q2 A (f a) ≃ₗ[A] S (cls a)) :=
    fun a=>zCS (vil a)
  have vie:∀ i:Fin n,∃ a:Fin m,cls a=i:=fun i=>by
    have:=hS_simp i
    obtain ⟨a,⟨φ⟩⟩:=qdp (K:=K) hp hs (S i)
    obtain ⟨ψ⟩:=vau a;exact ⟨a,hS_inj (cls a) i ⟨ψ.symm.trans φ.symm⟩⟩
  let rep:Fin n → Fin m:=fun i=>zCh (vie i)
  have vaw:∀ i,cls (rep i)=i:=fun i=>zCS (vie i)
  have vcr:∀ a:Fin m,∃ u v:A,
      f (rep (cls a))*u=u∧u*f a=u∧f a*v=v∧v*f (rep (cls a))=v ∧
      u*v=f (rep (cls a))∧v*u=f a:=fun a=>by
    obtain ⟨φ1⟩:=vau (rep (cls a))
    obtain ⟨φ2⟩:=vau a;rw [vaw (cls a)] at φ1
    exact (qdn (K:=K) (hp (rep (cls a))) (hp a)).mp ⟨φ1.trans φ2.symm⟩
  let u:Fin m → A:=fun a=>if a=rep (cls a) then f a else zCh (vcr a)
  let v:Fin m → A:=fun a =>
    if a=rep (cls a) then f a else zCh (zCS (vcr a))
  have va9:∀ a,
      f (rep (cls a))*u a=u a∧u a*f a=u a∧f a*v a=v a ∧
      v a*f (rep (cls a))=v a∧u a*v a=f (rep (cls a))∧v a*u a=f a:=fun a=>by
    by_cases h:a=rep (cls a)
    · dsimp only [u,v];rw [if_pos h,if_pos h]
      have hid:=(hp a).2.1;exact ⟨h ▸ hid,hid,hid,h ▸ hid,h ▸ hid,h ▸ hid⟩
    · dsimp only [u,v];rw [if_neg h,if_neg h]
      exact zCS (zCS (vcr a))
  exact ⟨{
    m:=m,f:=f
    f_idem:=fun a=>(hp a).2.1
    f_orth:=fun hab=>ho _ _ hab
    sum_f:=hs,rep:=rep,cls:=cls,cls_rep:=vaw
    u:=u,v:=v
    u_left:=fun a=>(va9 a).1
    u_right:=fun a=>(va9 a).2.1
    v_left:=fun a=>(va9 a).2.2.1
    v_right:=fun a=>(va9 a).2.2.2.1
    uv:=fun a=>(va9 a).2.2.2.2.1
    vu:=fun a=>(va9 a).2.2.2.2.2
    u_rep:=fun i=>if_pos (zCA rep (vaw i)).symm
    v_rep:=fun i=>if_pos (zCA rep (vaw i)).symm
    f_ne:=fun i=>(hp (rep i)).1
    f_diag:=fun i=>(qcf (K:=K) (hp (rep i))).1
    f_off:=fun {i j} hij=>(qdj (K:=K) (hp (rep i)) (hp (rep j))).resolve_left
      fun h=>by
        obtain ⟨φ⟩:=(qdn (K:=K) (hp (rep i)) (hp (rep j))).mpr h
        obtain ⟨ψi⟩:=vau (rep i);rw [vaw i] at ψi
        obtain ⟨ψj⟩:=vau (rep j);rw [vaw j] at ψj
        exact hij (hS_inj i j ⟨ψi.symm.trans (φ.trans ψj)⟩) }⟩
lemma qp {R1 R2:Type} [Ring R1] [Ring R2]
    (e12:R1 ≃+* R2) (h2:IsQuasiHereditary R2):IsQuasiHereditary R1:=by
  induction h2 generalizing R1 with
  | trivial R2 =>
    have:ZSg R1:=e12.toEquiv.subsingleton
    exact IsQuasiHereditary.trivial R1
  | step R2 I2 hne2 hher2 _ ih2 =>
    let I1:Ideal R1:=I2.comap e12.toRingHom
    have:I1.IsTwoSided:=⟨fun {x r} hx=>by show e12 (x*r)∈I2;rw [zMm];exact zMR _ I2 hx⟩
    have vf9:I1 ≠ ⊥:=fun hb=>hne2 (by
      rw [zeb];intro y hy
      have vai:e12.symm y∈I1:=by show e12 (e12.symm y)∈I2;rwa [e12.apply_symm_apply]
      rw [hb] at vai
      have h0:e12.symm y=0:=(zMb R1).mp vai
      rw [← e12.apply_symm_apply y,h0,zMz];exact Submodule.zero_mem ⊥)
    have h1:I1 ^ 2=I1:=le_antisymm
      (by rw [qa3,qbw];exact fun x _ y hy=>I1.mul_mem_left x hy)
      (fun x hx=>by
        rw [qa3]
        have hx2:e12 x∈I2*I2:=by rw [← qa3,hher2.1];exact hx
        have vhn:∀ z∈I2*I2,e12.symm z∈I1*I1:=fun z hz =>
          Submodule.mul_induction_on hz
            (fun a ha b hb=>by
              rw [RingEquiv.map_mul]
              exact Ideal.mul_mem_mul (by show e12 (e12.symm a)∈I2;rwa [e12.apply_symm_apply])
                (by show e12 (e12.symm b)∈I2;rwa [e12.apply_symm_apply]))
            (fun a b ha hb=>by rw [RingEquiv.map_add];exact zAM _ ha hb)
        simpa using vhn (e12 x) hx2)
    have h2':I1*jacobson R1*I1 = ⊥ := qn.mpr
      fun x hx r hr y hy=>e12.injective (by
        rw [zMz,zMm,zMm]
        exact (qn.mp hher2.2.1) (e12 x) hx (e12 r)
          (qq e12.toRingHom e12.surjective hr) (e12 y) hy)
    have h3:Projective R1 I1:=by
      have:=hher2.2.2
      refine Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hg => ?_
      let mE:Module R2 E:=Module.compHom E e12.symm.toRingHom
      let mF:Module R2 F:=Module.compHom F e12.symm.toRingHom
      let f2 : @LinearMap R2 R2 _ _ (RingHom.id R2) E F _ _ mE mF :=
        { toFun:=f,map_add':=zMa f,map_smul':=fun r z=>zMs f (e12.symm r) z }
      let toI1:I2 → I1:=fun y=>⟨e12.symm y.1,by show e12 (e12.symm y.1)∈I2;rw [e12.apply_symm_apply];exact y.2⟩
      let g2 : @LinearMap R2 R2 _ _ (RingHom.id R2) I2 F _ _ inferInstance mF :=
        { toFun:=fun y=>g (toI1 y)
          map_add':=fun a b=>by
            have:toI1 (a+b)=toI1 a+toI1 b:=zSE (zMa e12.symm a.1 b.1)
            rw [this,zMa]
          map_smul':=fun r y=>by
            show g (toI1 (r•y))=e12.symm r•g (toI1 y)
            rw [← zMs];congr 1;exact zSE (zMm e12.symm r y.1) }
      obtain ⟨hl,hhl⟩ := @Module.projective_lifting_property R2 _ I2 _ _ E _ mE F _ mF hher2.2.2 f2 g2 hg
      refine ⟨
              { toFun:=fun x=>hl ⟨e12 x.1,x.2⟩
                map_add':=fun a b=>by exact (zCA hl (zSE (zMa e12 a.1 b.1))).trans (zMa hl _ _)
                map_smul':=fun r x =>
                  (zCA hl (zSE (zMm e12 r x.1))).trans
                    ((hl.map_smul (e12 r) ⟨e12 x.1,x.2⟩).trans
                      (show e12.symm (e12 r)•hl ⟨e12 x.1,x.2⟩=r•hl ⟨e12 x.1,x.2⟩ by
                        rw [e12.symm_apply_apply])) },
        zLE fun x =>
          (LinearMap.congr_fun hhl ⟨e12 x.1,x.2⟩).trans
            (zCA g (zSE (e12.symm_apply_apply x.1)))⟩
    exact IsQuasiHereditary.step R1 I1 vf9 ⟨h1,h2',h3⟩
      (ih2 (Ideal.quotientEquiv I1 I2 e12 (by
        ext y;symm
        exact (Ideal.mem_map_iff_of_surjective (e12:R1 →+* R2) e12.surjective).trans
          ⟨fun ⟨x,hx,hxy⟩=>hxy ▸ (hx:e12 x∈I2),
           fun hy=>⟨e12.symm y,show e12 (e12.symm y)∈I2 by rwa [e12.apply_symm_apply],
             e12.apply_symm_apply y⟩⟩)))
namespace Qt
variable {K A:Type} [Field K] [Ring A] [Algebra K A] {n:ℕ} (R:Qt K A n)
lemma qda:Injective R.rep:=fun i j h=>by rw [← R.cls_rep i,← R.cls_rep j,h]
def qd:A:=∑ i:Fin n,R.f (R.rep i)
lemma qbd (i:Fin n):R.f (R.rep i)*R.qd=R.f (R.rep i):=by
  rw [qd,zFm,zF1 i
    (fun j _ hji=>R.f_orth fun h=>hji (R.qda h).symm)
    (fun h=>absurd (zMU i) h),R.f_idem]
lemma qck (i:Fin n):R.qd*R.f (R.rep i)=R.f (R.rep i):=by
  rw [qd,zFs,zF1 i
    (fun j _ hji=>R.f_orth fun h=>hji (R.qda h))
    (fun h=>absurd (zMU i) h),R.f_idem]
lemma q4:R.qd*R.qd=R.qd:=by
  simp only [qd,zFs];exact zFC rfl fun i _ => R.qbd i
abbrev Qg:Type:=Qm A R.qd
instance qgq:Fact (R.qd*R.qd=R.qd):=⟨R.q4⟩
def qa4 (i:Fin n):R.Qg :=
  ⟨R.f (R.rep i),R.qck i,R.qbd i⟩
def qg:Qb K R.Qg n where
  e:=R.qa4
  e_ne:=fun i h=>R.f_ne i (zCA Subtype.val h)
  e_idem:=fun i=>zSE (R.f_idem (R.rep i))
  e_orth:=fun hij=>zSE (R.f_orth fun h=>hij (R.qda h))
  sum_e:=zSE ((Qm.qex univ R.qa4).trans rfl)
  diag:=fun i x=>by
    obtain ⟨c,hc⟩:=R.f_diag i x.1
    refine ⟨c,(qai R.q4 _).mpr ?_⟩
    change R.f (R.rep i)*x.1*R.f (R.rep i) -
      (c•R.qd)*R.f (R.rep i)∈jacobson A
    rwa [zMA,R.qck,zAS]
  off:=fun hij x=>(qai R.q4 _).mpr (R.f_off hij x.1)
lemma qe9 (a:Fin R.m):R.qd*R.u a=R.u a:=by rw [← R.u_left a,← zAs,R.qck]
lemma qgh (a:Fin R.m):R.v a*R.qd=R.v a:=by rw [← R.v_right a,zAs,R.qbd]
lemma qer:(∑ a:Fin R.m,R.v a*R.u a)=1:=by simp_rw [R.vu];exact R.sum_f
lemma qee (a b:Fin R.m) [Decidable (a=b)] :
    R.u a*R.v b=if a=b then R.f (R.rep (R.cls a)) else 0:=by
  split_ifs with h
  · subst h;exact R.uv a
  · rw [← R.u_right a,← R.v_left b,zAs (R.u a),← zAs (R.f a),R.f_orth h,
      z0m,zm0]
def qz (a b:Fin R.m) (x:A):R.Qg :=
  ⟨R.u a*x*R.v b,by rw [← zAs,← zAs,R.qe9],
    by rw [zAs,R.qgh]⟩
def Q4 (M:Type) [ZAG M] [Module A M]:Type :=
  { z:M // R.qd•z=z }
instance qgo (M:Type) [ZAG M] [Module A M] :
    ZAG (R.Q4 M) where
  zero:=⟨0,zs0 _⟩
  add x y:=⟨x.1+y.1,by rw [zsa,x.2,y.2]⟩
  neg x:=⟨-x.1,by rw [smul_neg,x.2]⟩
  sub x y:=⟨x.1-y.1,by rw [smul_sub,x.2,y.2]⟩
  nsmul k x:=⟨k•x.1,by rw [smul_comm,x.2]⟩
  zsmul k x:=⟨k•x.1,by rw [smul_comm,x.2]⟩
  add_assoc a b c:=zSE (zaa a.1 b.1 c.1)
  zero_add a:=zSE (z0a a.1)
  add_zero a:=zSE (za0 a.1)
  add_comm a b:=zSE (zac a.1 b.1)
  neg_add_cancel a:=zSE (neg_add_cancel a.1)
  sub_eq_add_neg a b:=zSE (sub_eq_add_neg a.1 b.1)
  nsmul_zero a:=zSE (z0s ℕ a.1)
  nsmul_succ k a:=zSE (succ_nsmul a.1 k)
  zsmul_zero' a:=zSE (z0s ℤ a.1)
  zsmul_succ' k a:=zSE (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a:=zSE (SubNegMonoid.zsmul_neg' k a.1)
instance qgk (M:Type) [ZAG M] [Module A M] :
    Module R.Qg (R.Q4 M) where
  smul r x:=⟨r.1•x.1,by rw [← mul_smul,r.2.1]⟩
  one_smul x:=zSE x.2
  mul_smul r s x:=zSE (mul_smul r.1 s.1 x.1)
  smul_zero r:=zSE (zs0 r.1)
  smul_add r x y:=zSE (zsa r.1 x.1 y.1)
  add_smul r s x:=zSE (zas r.1 s.1 x.1)
  zero_smul x:=zSE (z0s A x.1)
def Q6 (N:Type) [ZAG N] [Module R.Qg N]:Type :=
  { w:Fin R.m → N // ∀ a,R.qa4 (R.cls a)•w a=w a }
instance qgu (N:Type) [ZAG N] [Module R.Qg N] :
    ZAG (R.Q6 N) where
  zero:=⟨0,fun _ => zs0 _⟩
  add x y:=⟨x.1+y.1,fun a=>by simp [smul_add,x.2 a,y.2 a]⟩
  neg x:=⟨-x.1,fun a=>by simp [smul_neg,x.2 a]⟩
  sub x y:=⟨x.1-y.1,fun a=>by simp [smul_sub,x.2 a,y.2 a]⟩
  nsmul k x:=⟨k•x.1,fun a=>by simp [smul_comm _ k,x.2 a]⟩
  zsmul k x:=⟨k•x.1,fun a=>by simp [smul_comm _ k,x.2 a]⟩
  add_assoc a b c:=zSE (zaa a.1 b.1 c.1)
  zero_add a:=zSE (z0a a.1)
  add_zero a:=zSE (za0 a.1)
  add_comm a b:=zSE (zac a.1 b.1)
  neg_add_cancel a:=zSE (neg_add_cancel a.1)
  sub_eq_add_neg a b:=zSE (sub_eq_add_neg a.1 b.1)
  nsmul_zero a:=zSE (z0s ℕ a.1)
  nsmul_succ k a:=zSE (succ_nsmul a.1 k)
  zsmul_zero' a:=zSE (z0s ℤ a.1)
  zsmul_succ' k a:=zSE (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a:=zSE (SubNegMonoid.zsmul_neg' k a.1)
lemma qb5 (a c:Fin R.m) (x y:A) :
    R.qz a c (x*y)=∑ b:Fin R.m,R.qz a b x*R.qz b c y:=by
  apply zSE
  rw [Qm.qex]
  show R.u a*(x*y)*R.v c=∑ b:Fin R.m,(R.u a*x*R.v b)*(R.u b*y*R.v c)
  calc R.u a * (x * y) * R.v c
      = R.u a*x*(∑ b,R.v b*R.u b)*(y*R.v c):=by rw [R.qer,zm1];simp [mul_assoc]
    _ = _:=by
          rw [zFm,zFs];exact zFC rfl fun _ _=>by simp [mul_assoc]
instance qgr (N:Type) [ZAG N] [Module R.Qg N] :
    Module A (R.Q6 N) where
  smul x w:=⟨fun a=>∑ b:Fin R.m,R.qz a b x•w.1 b,fun a=>by
    rw [zSs]
    refine zFC rfl fun b _ => ?_
    rw [← mul_smul];congr 1
    exact zSE (by
      show R.f (R.rep (R.cls a))*(R.u a*x*R.v b)=R.u a*x*R.v b;rw [← zAs,← zAs,R.u_left])⟩
  one_smul w:=zSE (funext fun a=>by
    classical
    change (∑ b,R.qz a b 1•w.1 b)=w.1 a;rw [zF1 a]
    · have:R.qz a a 1=R.qa4 (R.cls a):=zSE (by simp [qz,R.uv];rfl)
      rw [this,w.2 a]
    · intro b _ hba
      have:R.qz a b 1=0:=zSE (by
        show R.u a*1*R.v b=0;rw [zm1,R.qee,if_neg (Ne.symm hba)])
      rw [this,z0s]
    · intro h;exact absurd (zMU a) h)
  mul_smul x y w:=zSE (funext fun a=>by
    change (∑ c,R.qz a c (x*y)•w.1 c) =
      ∑ b,R.qz a b x•∑ c,R.qz b c y•w.1 c
    simp_rw [R.qb5,zSm,zSs,mul_smul]
    exact Finset.sum_comm)
  smul_zero x:=zSE (funext fun a=>by change (∑ b,R.qz a b x•(0:N))=0;simp)
  smul_add x w1 w2:=zSE (funext fun a=>by
    change (∑ b,R.qz a b x•(w1.1 b+w2.1 b)) =
      (∑ b,R.qz a b x•w1.1 b)+∑ b,R.qz a b x•w2.1 b
    simp [smul_add,Finset.sum_add_distrib])
  add_smul x y w:=zSE (funext fun a=>by
    change (∑ b,R.qz a b (x+y)•w.1 b) =
      (∑ b,R.qz a b x•w.1 b)+∑ b,R.qz a b y•w.1 b
    rw [← zSD]
    refine zFC rfl fun b _ => ?_
    rw [← zas];congr 1;exact zSE (by show R.u a*(x+y)*R.v b=R.u a*x*R.v b+R.u a*y*R.v b;rw [zma,zam]))
  zero_smul w:=zSE (funext fun a=>by
    change (∑ b,R.qz a b 0•w.1 b)=0
    refine zFZ fun b _ => ?_
    have:R.qz a b 0=0:=zSE (by show R.u a*0*R.v b=0;rw [zm0,z0m])
    rw [this,z0s])
def qd4:ModuleCat.{0} A ⥤ ModuleCat.{0} R.Qg where
  obj M:=zMO R.Qg (R.Q4 M)
  map f:=zMH
    { toFun:=fun x=>⟨f.hom x.1,by rw [← zMs,x.2]⟩
      map_add':=fun x y=>zSE (zMa f.hom x.1 y.1)
      map_smul':=fun r x=>zSE (zMs f.hom r.1 x.1) }
def qf9:ModuleCat.{0} R.Qg ⥤ ModuleCat.{0} A where
  obj N:=zMO A (R.Q6 N)
  map g:=zMH
    { toFun:=fun w=>⟨fun a=>g.hom (w.1 a),fun a=>by rw [← zMs,w.2 a]⟩
      map_add':=fun _ _ => zSE (funext fun _ => zMa g.hom _ _)
      map_smul':=fun x w=>zSE (funext fun a=>by
        show g.hom (∑ b,R.qz a b x•w.1 b)=∑ b,R.qz a b x•g.hom (w.1 b);simp [map_sum,map_smul]) }
lemma qb9 {a:Fin R.m} (ha:¬ ∃ i,R.rep i=a) (b:Fin R.m) :
    R.qz a b R.qd=0:=zSE (by
  show R.u a*R.qd*R.v b=0
  have hfa:R.f a*R.qd=0:=by
    rw [qd,zFm];exact zFZ fun i _ => R.f_orth fun h=>ha ⟨i,h.symm⟩
  rw [← R.u_right a,zAs (R.u a),hfa,zm0,z0m])
noncomputable def qbf:ModuleCat.{0} A ≌ ModuleCat.{0} R.Qg where
  functor:=R.qd4
  inverse:=R.qf9
  unitIso:=NatIso.ofComponents
    (fun M=>LinearEquiv.toModuleIso
      { toFun:=fun z=>⟨fun a=>⟨R.u a•z,by rw [← mul_smul,R.qe9]⟩,
          fun a=>zSE (by
                                   show R.f (R.rep (R.cls a))•(R.u a•z)=R.u a•z
                                   rw [← mul_smul,R.u_left])⟩
        invFun:=fun w=>∑ a:Fin R.m,R.v a•(w.1 a).1
        map_add':=fun _ _ => zSE (funext fun _ => zSE (zsa _ _ _))
        map_smul':=fun x z=>zSE (funext fun a=>zSE (by
          let uz:Fin R.m → R.Q4 M:=fun b=>⟨R.u b•z,by rw [← mul_smul,R.qe9]⟩
          have vbe:∀ s:Finset (Fin R.m),
              (∑ b∈s,R.qz a b x•uz b).1=∑ b∈s,(R.u a*x*R.v b)•(R.u b•z):=by
            classical
            intro s;exact
            Finset.induction_on s rfl fun d s hd ih=>by
              rw [Finset.sum_insert hd,Finset.sum_insert hd];exact zCA (_ + ·) ih
          change R.u a•(x•z)=(∑ b,R.qz a b x•uz b).1
          rw [vbe];simp_rw [← mul_smul];rw [← zSm];congr 1
          calc R.u a * x = R.u a * x * (∑ b, R.v b * R.u b) := by rw [R.qer, zm1]
            _ = _:=by rw [zFm];exact zFC rfl fun _ _=>by simp [mul_assoc]))
        left_inv:=fun z=>by simp_rw [← mul_smul];rw [← zSm,R.qer,one_smul]
        right_inv:=fun w=>zSE (funext fun a=>zSE (by
          classical
          show R.u a•(∑ b,R.v b•(w.1 b).1)=(w.1 a).1;rw [zSs,zF1 a]
          · rw [← mul_smul,R.uv];exact zCA Subtype.val (w.2 a)
          · intro b _ hba;rw [← mul_smul,R.qee,if_neg (Ne.symm hba),z0s]
          · intro h;exact absurd (zMU a) h)) })
    (fun f=>zME (zLE fun z=>zSE (funext fun a=>zSE (zMs f.hom (R.u a) z).symm)))
  counitIso:=NatIso.ofComponents
    (fun N=>by
      classical
      exact LinearEquiv.toModuleIso
        { toFun:=fun w=>∑ i:Fin n,w.1.1 (R.rep i)
          invFun:=fun z =>
            ⟨⟨fun a=>if ∃ i,R.rep i=a then R.qa4 (R.cls a)•z else 0,
              fun a=>by
                by_cases h:∃ i,R.rep i=a
                · change R.qa4 (R.cls a)•(if ∃ i,R.rep i=a then R.qa4 (R.cls a)•z else 0) =
                    if ∃ i,R.rep i=a then R.qa4 (R.cls a)•z else 0
                  rw [if_pos h,← mul_smul,show R.qa4 (R.cls a)*R.qa4 (R.cls a)=R.qa4 (R.cls a) from R.qg.e_idem (R.cls a)]
                · change R.qa4 (R.cls a)•(if ∃ i,R.rep i=a then R.qa4 (R.cls a)•z else 0) =
                    if ∃ i,R.rep i=a then R.qa4 (R.cls a)•z else 0
                  rw [if_neg h,zs0]⟩,
              zSE (funext fun a=>by
                change (∑ b,R.qz a b R.qd •
                  (if ∃ i,R.rep i=b then R.qa4 (R.cls b)•z else 0)) =
                  (if ∃ i,R.rep i=a then R.qa4 (R.cls a)•z else 0)
                by_cases ha:∃ i,R.rep i=a <;> simp only [ha,↓reduceIte]
                · obtain ⟨i,rfl⟩:=ha
                  rw [zF1 (R.rep i)]
                  · simp only [exists_apply_eq_apply,↓reduceIte,R.cls_rep]
                    rw [← mul_smul]
                    congr 1;apply zSE
                    show R.u (R.rep i)*R.qd*R.v (R.rep i)*R.f (R.rep i) = _
                    rw [R.u_rep,R.v_rep,R.qbd,R.f_idem,R.f_idem];rfl
                  · intro b _ hbi
                    split_ifs with hb
                    · obtain ⟨j,rfl⟩:=hb
                      have h0:R.qz (R.rep i) (R.rep j) R.qd=0:=zSE (by
                        show R.u (R.rep i)*R.qd*R.v (R.rep j)=0
                        rw [R.u_rep,R.v_rep,R.qbd,
                          R.f_orth fun h=>hbi h.symm])
                      rw [h0,z0s]
                    · exact zs0 _
                  · intro h;exact absurd (zMU _) h
                · exact zFZ fun b _=>by
                    have h0:R.qz a b R.qd=0:=R.qb9 ha b
                    change R.qz a b R.qd • _ = 0;rw [h0,z0s])⟩
          map_add':=fun _ _ => zSD
          map_smul':=fun r w=>by
            show (∑ i:Fin n,∑ b,R.qz (R.rep i) b r.1•w.1.1 b) =
              r•∑ i:Fin n,w.1.1 (R.rep i)
            have hw0:∀ b:Fin R.m,(¬ ∃ i,R.rep i=b) → w.1.1 b=0:=fun b hb=>by
              have hwb:(∑ c,R.qz b c R.qd•w.1.1 c)=w.1.1 b:=zCf (zCA Subtype.val w.2) b;rw [← hwb]
              exact zFZ fun c _=>by show R.qz b c R.qd•w.1.1 c=0;rw [R.qb9 hb c,z0s]
            rw [zSs,Finset.sum_comm]
            calc (∑ b, ∑ i, R.qz (R.rep i) b r.1 • w.1.1 b)
                = ∑ j:Fin n,∑ i:Fin n,R.qz (R.rep i) (R.rep j) r.1•w.1.1 (R.rep j) :=
                    by
                      let Im:Finset (Fin R.m):=Finset.univ.image R.rep
                      rw [← Finset.sum_subset (Finset.subset_univ Im) fun b _ hb =>
                        zFZ fun i _=>by
                          rw [hw0 b fun ⟨j,hj⟩=>hb (Finset.mem_image.mpr ⟨j,zMU _,hj⟩),
                            zs0]]
                      exact Finset.sum_image (f:=fun b=>∑ i:Fin n,R.qz (R.rep i) b r.1•w.1.1 b)
                        fun _ _ _ _ h=>R.qda h
              _ = ∑ j:Fin n,r•w.1.1 (R.rep j):=zFC rfl fun j _=>by
                    rw [← zSm]
                    have hwj:w.1.1 (R.rep j)=R.qa4 j•w.1.1 (R.rep j):=by
                      have:=(w.1.2 (R.rep j)).symm;rwa [R.cls_rep] at this
                    rw [hwj,← mul_smul,← mul_smul];congr 1;apply zSE
                    show (∑ i,R.qz (R.rep i) (R.rep j) r.1).1*R.f (R.rep j) =
                      r.1*R.f (R.rep j)
                    rw [Qm.qex];simp only [qz,R.u_rep,R.v_rep,← zFs]
                    change R.qd*r.1*R.f (R.rep j)*R.f (R.rep j) = _;rw [r.2.1,zAs,R.f_idem]
          left_inv:=fun w=>zSE (zSE (funext fun a=>by
            show (if ∃ i,R.rep i=a then R.qa4 (R.cls a)•∑ j,w.1.1 (R.rep j) else 0) =
              w.1.1 a
            split_ifs with ha
            · obtain ⟨i,rfl⟩:=ha
              rw [R.cls_rep,zSs,zF1 i]
              · have:=w.1.2 (R.rep i);rwa [R.cls_rep] at this
              · intro j _ hji
                have hwj:=(w.1.2 (R.rep j)).symm;rw [R.cls_rep] at hwj
                rw [hwj,← mul_smul,show R.qa4 i*R.qa4 j=0 from R.qg.e_orth hji.symm,z0s]
              · intro h;exact absurd (zMU i) h
            · symm
              have hwa:(∑ c,R.qz a c R.qd•w.1.1 c)=w.1.1 a:=zCf (zCA Subtype.val w.2) a;rw [← hwa]
              exact zFZ fun c _=>by show R.qz a c R.qd•w.1.1 c=0;rw [R.qb9 ha c,z0s]))
          right_inv:=fun z=>by
            show (∑ i:Fin n,if ∃ j,R.rep j=R.rep i then R.qa4 (R.cls (R.rep i))•z else 0)=z
            have h1:∀ i:Fin n,
                (if ∃ j,R.rep j=R.rep i then R.qa4 (R.cls (R.rep i))•z else 0)=R.qa4 i•z :=
              fun i=>by rw [if_pos ⟨i,rfl⟩,R.cls_rep]
            simp_rw [h1];rw [← zSm,show (∑ i,R.qa4 i)=1 from R.qg.sum_e,one_smul] })
    (fun g=>zME (zLE fun w=>by
      change (∑ i:Fin n,g.hom (w.1.1 (R.rep i)))=g.hom (∑ i:Fin n,w.1.1 (R.rep i))
      exact (map_sum g.hom _ _).symm))
  functor_unitIso_comp M:=zME (zLE fun z=>zSE (by
    let g:Fin n → R.Q4 M:=fun i=>⟨R.u (R.rep i)•z.1,by rw [← mul_smul,R.qe9]⟩
    have h1:(∑ i:Fin n,g i).1=∑ i:Fin n,(g i).1:=by
      classical
      exact Finset.induction_on univ rfl fun i s hi ih=>by
        rw [Finset.sum_insert hi,Finset.sum_insert hi];exact zCA ((g i).1 + ·) ih
    change (∑ i:Fin n,g i).1=z.1;rw [h1];dsimp only [g];simp_rw [R.u_rep];rw [← zSm];exact z.2))
instance qfx:R.qd4.Additive where
  map_add:=by intros;rfl
instance qet:R.qd4.Linear K where
  map_smul {X _} f c:=zME (zLE fun y=>zSE (by
    have vh6:(algebraMap K R.Qg c).1=algebraMap K A c*R.qd :=
      zAS c R.qd
    have hy:R.qd•y.1=y.1:=y.2
    exact (zCA (fun z=>algebraMap K A c•f.hom z) hy.symm).trans
      (by rw [f.hom.map_smul,← mul_smul,← vh6];rfl)))
lemma qdu:ZME K A R.Qg :=
  let _ : R.qbf.functor.Additive:={ map_add:=by intros;rfl }
  ⟨⟨
    { eqv:=R.qbf
      linear:={ map_smul:=fun f c=>R.qet.map_smul f c } }⟩⟩
noncomputable def qbp (J:Ideal A) [J.IsTwoSided] :
    Σ k':ℕ,Qt K (A⧸J) k':=by
  classical
  let mk:A →ₐ[K] A⧸J:=zQA K J
  let Sset:Finset (Fin n):=Finset.univ.filter fun i=>mk (R.f (R.rep i))≠0
  let Mset:Finset (Fin R.m):=Finset.univ.filter fun a=>R.cls a∈Sset
  let eS:Fin Sset.card ≃ { i // i∈Sset } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sset)).symm
  let eM:Fin Mset.card ≃ { a // a∈Mset } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Mset)).symm
  refine ⟨Sset.card,{
    m:=Mset.card
    f:=fun a=>mk (R.f (eM a).1)
    f_idem:=fun a=>by rw [← zMm,R.f_idem]
    f_orth:=fun hab=>by rw [← zMm,R.f_orth (fun h=>hab (eM.injective (zSE h))),zMz]
    sum_f:=by
      rw [show (1:A⧸J)=∑ a:Fin R.m,mk (R.f a) by rw [← map_sum,R.sum_f,map_one]]
      rw [Equiv.sum_comp eM (fun x=>mk (R.f x.1)),Finset.sum_coe_sort Mset (fun a=>mk (R.f a))]
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      simp only [Mset,Sset,zMF,zMU,true_and,not_not] at ha
      rw [← R.vu a,← R.u_left a,zMm,zMm,ha,z0m,zm0]
    rep:=fun i=>eM.symm ⟨R.rep (eS i).1,
      Finset.mem_filter.mpr ⟨zMU _,by rw [R.cls_rep];exact (eS i).2⟩⟩
    cls:=fun a=>eS.symm ⟨R.cls (eM a).1,(Finset.mem_filter.mp (eM a).2).2⟩
    cls_rep:=fun i=>eS.injective (zSE (by simp [R.cls_rep]))
    u:=fun a=>mk (R.u (eM a).1)
    v:=fun a=>mk (R.v (eM a).1)
    u_left:=fun a=>by simp [← map_mul,R.u_left]
    u_right:=fun a=>by simp [← map_mul,R.u_right]
    v_left:=fun a=>by simp [← map_mul,R.v_left]
    v_right:=fun a=>by simp [← map_mul,R.v_right]
    uv:=fun a=>by simp [← map_mul,R.uv]
    vu:=fun a=>by simp [← map_mul,R.vu]
    u_rep:=fun i=>by simp [R.u_rep]
    v_rep:=fun i=>by simp [R.v_rep]
    f_ne:=fun i=>by simpa using (Finset.mem_filter.mp (eS i).2).2
    f_diag:=fun i xb=>by
      obtain ⟨x,rfl⟩:=zQS xb
      obtain ⟨c,hc⟩:=R.f_diag (eS i).1 x
      exact ⟨c,by simpa [mk,map_sub,map_mul,AlgHom.commutes] using qq (Ideal.Quotient.mk J) zQS hc⟩
    f_off:=fun {i j} hij xb=>by
      obtain ⟨x,rfl⟩:=zQS xb
      simpa [mk, map_mul] using
        qq (Ideal.Quotient.mk J) zQS
          (R.f_off (i:=(eS i).1) (j:=(eS j).1) (fun h=>hij (eS.injective (zSE h))) x) }⟩
lemma qeb (J:Ideal A) [J.IsTwoSided] :
    (R.qbp J).2.qd=Ideal.Quotient.mk J R.qd:=by
  classical
  let mk:A →ₐ[K] A⧸J:=zQA K J
  let Sset:Finset (Fin n):=Finset.univ.filter fun i=>mk (R.f (R.rep i))≠0
  let Mset:Finset (Fin R.m):=Finset.univ.filter fun a=>R.cls a∈Sset
  let eS:Fin Sset.card ≃ { i // i∈Sset } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Sset)).symm
  let eM:Fin Mset.card ≃ { a // a∈Mset } :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe Mset)).symm
  have lhs:(R.qbp J).2.qd=∑ i:Fin Sset.card,mk (R.f (R.rep (eS i).1)):=by
    refine zFC rfl fun i _ => ?_
    change mk (R.f (eM (eM.symm ⟨R.rep (eS i).1,_⟩)).1)=mk (R.f (R.rep (eS i).1))
    rw [Equiv.apply_symm_apply]
  rw [lhs,show Ideal.Quotient.mk J R.qd=∑ i:Fin n,mk (R.f (R.rep i)) from
    map_sum (Ideal.Quotient.mk J) _ _]
  rw [Equiv.sum_comp eS (fun x=>mk (R.f (R.rep x.1))),
    Finset.sum_coe_sort Sset (fun i=>mk (R.f (R.rep i)))]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  simpa [Sset] using hi
noncomputable def qew (J:Ideal A) [J.IsTwoSided] :
    let J0:Ideal R.Qg :=
      { carrier:={ x:R.Qg | x.1∈J }
        add_mem':=fun hx hy=>J.add_mem hx hy
        zero_mem':=J.zero_mem
        smul_mem':=fun r {_} hx=>J.mul_mem_left r.1 hx }
    have:J0.IsTwoSided:=⟨fun {_ r} hx=>zMR r.1 J hx⟩
    (R.Qg⧸J0) ≃+* (R.qbp J).2.Qg:=by
  intro J0 _
  have hid:=R.qeb J
  let φ : R.Qg →+* (R.qbp J).2.Qg :=
    { toFun:=fun x=>⟨Ideal.Quotient.mk J x.1,
        by rw [hid,← zMm,x.2.1],by rw [hid,← zMm,x.2.2]⟩
      map_one':=zSE hid.symm
      map_mul':=fun x y=>zSE (zMm _ x.1 y.1)
      map_zero':=zSE (zMz _)
      map_add':=fun x y=>zSE (zMa _ x.1 y.1) }
  have vaj:Surjective φ:=fun y=>by
    obtain ⟨x,hx⟩:=zQS y.1
    exact ⟨Qm.qb4 R.q4 x,zSE (by
      show Ideal.Quotient.mk J (R.qd*x*R.qd)=y.1;rw [zMm,zMm,hx,← hid,y.2.1,y.2.2])⟩
  have vas:RingHom.ker φ = J0:=by ext x;exact (Subtype.ext_iff.trans zQ0)
  exact (Ideal.quotEquivOfEq vas.symm).trans (RingHom.quotientKerEquivOfSurjective vaj)
end Qt
lemma qdy {A B:Type} [Ring A] [Ring B] (e:ModuleCat.{0} A ≌ ModuleCat.{0} B)
    {X Y:ModuleCat.{0} B} (f:X ⟶ Y) :
    e.functor.map (e.inverse.map f) ≫ (e.counitIso.app Y).hom=(e.counitIso.app X).hom ≫ f :=
  e.counitIso.hom.naturality f
lemma qbu {A B:Type} [Ring A] [Ring B] (e:ModuleCat.{0} A ≌ ModuleCat.{0} B)
    {X Y:ModuleCat.{0} B} (f:X ⟶ Y) :
    (e.counitIso.app X).inv ≫ e.functor.map (e.inverse.map f)=f ≫ (e.counitIso.app Y).inv :=
  (e.counitIso.inv.naturality f).symm
lemma qe8 {A B:Type} [Ring A] [Ring B] (e:ModuleCat.{0} A ≌ ModuleCat.{0} B)
    {X Y:ModuleCat.{0} A} (f:X ⟶ Y) :
    (e.unitIso.app X).hom ≫ e.inverse.map (e.functor.map f)=f ≫ (e.unitIso.app Y).hom :=
  (e.unitIso.hom.naturality f).symm
lemma qa2 {A B:Type} [Ring A] [Ring B]
    (e:ModuleCat.{0} A ≌ ModuleCat.{0} B) [e.functor.Additive]
    (P:ModuleCat.{0} A) [Projective A P] :
    Projective B (e.functor.obj P):=by
  refine Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hg => ?_
  have:Epi (zMH f):=(ModuleCat.epi_iff_surjective _).mpr hg
  have vaj:=(ModuleCat.epi_iff_surjective (e.inverse.map (zMH f))).mp inferInstance
  let g':P ⟶ e.inverse.obj (zMO B F) :=
    (e.unitIso.app P).hom ≫ e.inverse.map (zMH g)
  obtain ⟨h',hh'⟩:=Module.projective_lifting_property _ g'.hom vaj
  let h0:e.functor.obj P ⟶ zMO B E :=
    e.functor.map (zMH h') ≫ (e.counitIso.app (zMO B E)).hom
  have vcy:h0 ≫ zMH f=zMH g:=by
    have h1:zMH h' ≫ e.inverse.map (zMH f)=g':=zME hh'
    calc h0 ≫ zMH f
        = e.functor.map (zMH h') ≫
            (e.functor.map (e.inverse.map (zMH f)) ≫ (e.counitIso.app _).hom):=by
              simp only [h0,Category.assoc];rw [qdy e (zMH f)]
      _ = e.functor.map g' ≫ (e.counitIso.app _).hom:=by rw [← Category.assoc,← e.functor.map_comp,h1]
      _ = zMH g:=by
              simp only [g',e.functor.map_comp,Category.assoc]
              rw [qdy e (zMH g),← Category.assoc,
                show e.functor.map (e.unitIso.app P).hom ≫ (e.counitIso.app _).hom = 𝟙 (e.functor.obj P) from e.functor_unitIso_comp P,Category.id_comp]
  exact ⟨h0.hom,zCA ModuleCat.Hom.hom vcy⟩
lemma qev {A B:Type} [Ring A] [Ring B]
    (e:ModuleCat.{0} A ≌ ModuleCat.{0} B) [e.functor.Additive]
    (Q:ModuleCat.{0} A) [Module.Injective A Q] :
    Module.Injective B (e.functor.obj Q):=by
  refine { out:=fun X Y _ _ _ _ f hf g => ?_ }
  have:Mono (zMH f):=(ModuleCat.mono_iff_injective _).mpr hf
  have vh4:=(ModuleCat.mono_iff_injective (e.inverse.map (zMH f))).mp inferInstance
  let g':e.inverse.obj (zMO B X) ⟶ Q :=
    e.inverse.map (zMH g) ≫ (e.unitIso.app Q).inv
  obtain ⟨h',hh'⟩:=Module.Injective.out (e.inverse.map (zMH f)).hom vh4 g'.hom
  let h0:zMO B Y ⟶ e.functor.obj Q :=
    (e.counitIso.app (zMO B Y)).inv ≫ e.functor.map (zMH h') ≫
      e.functor.map (e.unitIso.app Q).hom ≫ (e.counitIso.app (e.functor.obj Q)).hom
  have vcy:zMH f ≫ h0=zMH g:=by
    have h1:e.inverse.map (zMH f) ≫ zMH h'=g' :=
      zME (zLE hh')
    calc zMH f ≫ h0
        = (e.counitIso.app _).inv ≫
            (e.functor.map (e.inverse.map (zMH f)) ≫
              e.functor.map (zMH h')) ≫
            e.functor.map (e.unitIso.app Q).hom ≫ (e.counitIso.app _).hom:=by
              simp only [h0];simp only [← Category.assoc];rw [← qbu e (zMH f)]
      _ = (e.counitIso.app _).inv ≫ e.functor.map g' ≫
            e.functor.map (e.unitIso.app Q).hom ≫ (e.counitIso.app _).hom:=by rw [← e.functor.map_comp,h1]
      _ = zMH g:=by
              simp only [g',e.functor.map_comp,Category.assoc,← e.functor.map_comp_assoc,
                Iso.inv_hom_id,e.functor.map_id,Category.id_comp]
              rw [← Category.assoc,qbu e (zMH g),Category.assoc,Iso.inv_hom_id,Category.comp_id]
  exact ⟨h0.hom,fun x=>zCA (fun k=>k.hom x) vcy⟩
lemma qd8 {K A:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {n:ℕ}
    (R:Qt K A n) (hqh:IsQuasiHereditary A) :
    IsQuasiHereditary R.Qg:=by
  suffices vej:∀ (d:ℕ) (B:Type) [Ring B] [Algebra K B] [FiniteDimensional K B]
      {k:ℕ} (Q:Qt K B k),
      finrank K B=d → IsQuasiHereditary B → IsQuasiHereditary Q.Qg from
    vej _ A R rfl hqh
  intro d;refine Nat.strong_induction_on d fun d ih B _ _ _ k Q hd hB => ?_
  cases hB with
  | trivial _ =>
      have:ZSg Q.Qg:=⟨fun x y=>zSE (zEl x.1 y.1)⟩
      exact IsQuasiHereditary.trivial Q.Qg
  | step _ J hne hher hq =>
      let J0:Ideal Q.Qg :=
        { carrier:={ x:Q.Qg | x.1∈J }
          add_mem':=fun hx hy=>J.add_mem hx hy
          zero_mem':=J.zero_mem
          smul_mem':=fun r {_} hx=>J.mul_mem_left r.1 hx }
      have:J0.IsTwoSided:=⟨fun {_ r} hx=>zMR r.1 J hx⟩
      have vf1:J0 ≠ ⊥:=fun vbd=>hne (by
        rw [zeb];intro x hx;rw [zMb B]
        rw [show x=(∑ a,Q.v a*Q.u a)*x*(∑ b,Q.v b*Q.u b) by
          rw [Q.qer,z1m,zm1],zFs,zFs]
        refine zFZ fun a _ => ?_
        rw [zFm]
        refine zFZ fun b _ => ?_
        have h0:Q.u a*x*Q.v b=0:=by
          let eab:Q.Qg:=Q.qz a b x
          have h1:eab∈J0:=zMR (Q.v b) J (J.mul_mem_left (Q.u a) hx);rw [vbd] at h1
          exact zCA Subtype.val (show eab=0 from h1)
        calc Q.v a * Q.u a * x * (Q.v b * Q.u b)
            = Q.v a*(Q.u a*x*Q.v b)*Q.u b:=by simp [mul_assoc]
          _ = 0:=by rw [h0,zm0,z0m])
      have vdd:J0 ^ 2=J0:=le_antisymm
        (by rw [qa3,qbw];exact fun x _ y hy=>J0.mul_mem_left x hy)
        (fun x hx=>by
          have hx2:x.1∈J*J:=by rw [← qa3,hher.1];exact hx
          rw [qa3]
          have vai:∀ z∈J*J,Qm.qb4 Q.q4 z∈J0*J0:=fun z hz =>
            Submodule.mul_induction_on hz
              (fun p hp q hq=>by
                let lp:Fin Q.m → Q.Qg:=fun a =>
                  ⟨Q.qd*p*Q.v a,by rw [← zAs,← zAs,Q.q4],
                    by rw [zAs,Q.qgh]⟩
                let rq:Fin Q.m → Q.Qg:=fun a =>
                  ⟨Q.u a*q*Q.qd,by rw [← zAs,← zAs,Q.qe9],
                    by rw [zAs,Q.q4]⟩
                have hsp:Qm.qb4 Q.q4 (p*q)=∑ a,lp a*rq a:=by
                  apply zSE;rw [Qm.qex]
                  show Q.qd*(p*q)*Q.qd =
                    ∑ a,(Q.qd*p*Q.v a)*(Q.u a*q*Q.qd)
                  calc Q.qd * (p * q) * Q.qd
                      = Q.qd*p*(∑ a,Q.v a*Q.u a)*(q*Q.qd):=by rw [Q.qer,zm1];simp [mul_assoc]
                    _ = _:=by
                          rw [zFm,zFs];exact zFC rfl fun _ _=>by simp [mul_assoc]
                rw [hsp]
                exact zUM _ fun a _ => Ideal.mul_mem_mul
                  (zMR _ J (J.mul_mem_left _ hp))
                  (zMR _ J (J.mul_mem_left _ hq)))
              (fun p q hp hq=>by
                have:Qm.qb4 Q.q4 (p+q) =
                    Qm.qb4 Q.q4 p+Qm.qb4 Q.q4 q :=
                  zSE (by show Q.qd*(p+q)*Q.qd=Q.qd*p*Q.qd+Q.qd*q*Q.qd;rw [zma,zam])
                rw [this];exact zAM _ hp hq)
          have veu:Qm.qb4 Q.q4 x.1=x :=
            zSE (by show Q.qd*x.1*Q.qd=x.1;rw [x.2.1,x.2.2])
          simpa [veu] using vai x.1 hx2)
      have ve1:J0*jacobson Q.Qg*J0 = ⊥ := qn.mpr
        fun x hx r hr y hy=>zSE ((qn.mp hher.2.1) x.1 hx r.1
          ((qai Q.q4 r).mp hr) y.1 hy)
      have vdl:Projective Q.Qg J0:=by
        have:Projective B J:=hher.2.2
        have:Q.qbf.functor.Additive :=
          Functor.additive_of_preserves_binary_products Q.qbf.functor
        have:Projective Q.Qg (Q.Q4 J) :=
          qa2 Q.qbf (zMO B J)
        let ιJ:J0 →ₗ[Q.Qg] Q.Q4 J :=
          { toFun:=fun x=>⟨⟨x.1.1,x.2⟩,zSE x.1.2.1⟩
            map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl }
        let πJ:Q.Q4 J →ₗ[Q.Qg] J0 :=
          { toFun:=fun y=>⟨⟨y.1.1*Q.qd,
              by rw [← zAs,show Q.qd*y.1.1=y.1.1 from zCA Subtype.val y.2],
              by rw [zAs,Q.q4]⟩,zMR Q.qd J y.1.2⟩
            map_add':=fun x y=>zSE (zSE (zam x.1.1 y.1.1 _))
            map_smul':=fun r x=>zSE (zSE (zAs r.1 x.1.1 _)) }
        exact zPS ιJ πJ (zLE fun x=>zSE (zSE (show x.1.1*Q.qd=x.1.1 from x.1.2.2)))
      have hlt:finrank K (B⧸J) < d:=by
        rw [← hd]
        have vam:=Submodule.finrank_quotient_add_finrank (J.restrictScalars K)
        obtain ⟨z,hz,hzne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
        have:Nontrivial (J.restrictScalars K) :=
          ⟨⟨z,hz⟩,⟨0,J.zero_mem⟩,fun h=>hzne (zCA Subtype.val h)⟩
        have veg:0 < finrank K (J.restrictScalars K):=Module.finrank_pos
        change finrank K (B⧸J.restrictScalars K) < finrank K B;omega
      exact IsQuasiHereditary.step Q.Qg J0 vf1 ⟨vdd,ve1,vdl⟩
        (qp (Q.qew J)
          (ih _ hlt (B⧸J) (Q.qbp J).2 rfl hq))
lemma qd5 {K A:Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] {n:ℕ} (R:Qt K A n)
    (hqh:IsQuasiHereditary R.Qg):IsQuasiHereditary A:=by
  suffices vej:∀ (d:ℕ) (B:Type) [Ring B] [Algebra K B] [FiniteDimensional K B]
      {k:ℕ} (Q:Qt K B k),
      finrank K B=d → IsQuasiHereditary Q.Qg → IsQuasiHereditary B by
    exact vej _ A R rfl hqh
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro B _ _ _ k Q hdim hQ
    cases hQ with
    | trivial _ =>
      have:ZSg B:=⟨fun x y=>by
        have hz:∀ z:B,z=0:=fun z=>by
          rw [show z=(∑ a,Q.v a*Q.u a)*z*(∑ b,Q.v b*Q.u b) by
            rw [Q.qer,z1m,zm1],zFs,zFs]
          refine zFZ fun a _ => ?_
          rw [zFm]
          refine zFZ fun b _ => ?_
          have h0:Q.u a*z*Q.v b=0 :=
            zCA Subtype.val (zEl (Q.qz a b z) 0)
          calc Q.v a * Q.u a * z * (Q.v b * Q.u b)
              = Q.v a*(Q.u a*z*Q.v b)*Q.u b:=by simp [mul_assoc]
            _ = 0:=by rw [h0,zm0,z0m]
        rw [hz x,hz y]⟩
      exact IsQuasiHereditary.trivial B
    | step _ J0 vdy hher0 hquot0 =>
      let J:Ideal B :=
        { carrier:={ x:B | ∀ a b:Fin Q.m,Q.qz a b x∈J0 }
          add_mem':=fun {x y} hx hy a b=>by
            have:Q.qz a b (x+y)=Q.qz a b x+Q.qz a b y :=
              zSE (by show Q.u a*(x+y)*Q.v b=Q.u a*x*Q.v b+Q.u a*y*Q.v b;rw [zma,zam])
            rw [this];exact J0.add_mem (hx a b) (hy a b)
          zero_mem':=fun a b=>by
            have:Q.qz a b 0=0:=zSE (by show Q.u a*0*Q.v b=0;rw [zm0,z0m])
            rw [this];exact J0.zero_mem
          smul_mem':=fun r {_} hx a b=>by
            change Q.qz a b (r * _)∈J0;rw [Q.qb5]
            exact zUM _ fun c _ => J0.mul_mem_left _ (hx c b) }
      have:J.IsTwoSided:=⟨fun {_ r} hx a b=>by
        rw [Q.qb5];exact zUM _ fun c _ => zMR _ J0 (hx a c)⟩
      have van:∀ z:Q.Qg,z∈J0 → z.1∈J:=fun z hz a b=>by
        by_cases ha:∃ i,Q.rep i=a
        · by_cases hb:∃ j,Q.rep j=b
          · obtain ⟨i,rfl⟩:=ha;obtain ⟨j,rfl⟩:=hb
            have heq:Q.qz (Q.rep i) (Q.rep j) z.1=Q.qa4 i*z*Q.qa4 j :=
              zSE (by show Q.u (Q.rep i)*z.1*Q.v (Q.rep j) = _;rw [Q.u_rep,Q.v_rep];rfl)
            rw [heq];exact zMR _ J0 (J0.mul_mem_left _ hz)
          · have h0:Q.qz a b z.1=0:=zSE (by
              show Q.u a*z.1*Q.v b=0
              have hbv:Q.qd*Q.v b=0:=by
                show (∑ j,Q.f (Q.rep j))*Q.v b=0;rw [zFs]
                exact zFZ fun j _=>by rw [← Q.v_left b,← zAs,Q.f_orth (fun h=>hb ⟨j,h⟩),z0m]
              rw [← z.2.2,zAs (Q.u a),zAs z.1,hbv,zm0,zm0])
            rw [h0];exact J0.zero_mem
        · have h0:Q.qz a b z.1=0:=zSE (by
            show Q.u a*z.1*Q.v b=0
            rw [← z.2.1,← zAs (Q.u a),
              show Q.u a*Q.qd=0 from by
                show Q.u a*∑ i,Q.f (Q.rep i)=0;rw [zFm]
                exact zFZ fun i _=>by rw [← Q.u_right a,zAs,Q.f_orth (fun h=>ha ⟨i,h.symm⟩),zm0],
              z0m,z0m])
          rw [h0];exact J0.zero_mem
      have vb8:∀ x:B,x=∑ a,∑ b,Q.v a*(Q.qz a b x).1*Q.u b:=fun x=>by
        calc x = (∑ a, Q.v a * Q.u a) * x * (∑ b, Q.v b * Q.u b) := by
              rw [Q.qer,z1m,zm1]
          _ = _:=by
              rw [zFs,zFs]
              refine zFC rfl fun _ _ => ?_
              rw [zFm];exact zFC rfl fun _ _=>by simp [Qt.qz,mul_assoc]
      have vdp:J ≠ ⊥:=by
        obtain ⟨z,hz,hzne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot vdy
        exact fun hb=>hzne (zSE ((zMb _).mp (hb ▸ van z hz)))
      have vb4:J ^ 2=J:=le_antisymm
        (by rw [qa3];exact Ideal.mul_le.mpr fun x _ y hy=>J.mul_mem_left x hy)
        (fun x hx=>by
          change x∈J ^ 2;rw [vb8 x,qa3]
          refine zUM _ fun a _ => zUM _ fun b _ => ?_
          have vai:Q.qz a b x∈J0*J0:=by rw [← qa3,hher0.1];exact hx a b
          refine Submodule.mul_induction_on vai (fun p hp q hq => ?_) (fun p q hp hq => ?_)
          · show Q.v a*(p.1*q.1)*Q.u b∈J*J
            rw [show Q.v a*(p.1*q.1)*Q.u b=(Q.v a*p.1)*(q.1*Q.u b) by simp [mul_assoc]]
            exact Ideal.mul_mem_mul (J.mul_mem_left _ (van p hp))
              (zMR _ J (van q hq))
          · show Q.v a*(p.1+q.1)*Q.u b∈J*J
            rw [zma,zam];exact zAM _ hp hq)
      have vc1:J*jacobson B*J = ⊥ := qn.mpr
        fun x hx r hr y hy=>by
          rw [vb8 (x*r*y)]
          refine zFZ fun a _ => zFZ fun b _ => ?_
          have h0:Q.qz a b (x*r*y)=0:=by
            rw [Q.qb5]
            refine zFZ fun t _ => ?_
            rw [Q.qb5,zFs]
            refine zFZ fun c _ =>
              (qn.mp hher0.2.1) _ (hx a c) _
                ((qai Q.q4 _).mpr
                  (zMR _ _ (zML _ _ hr))) _ (hy t b)
          have h0v:(Q.qz a b (x*r*y)).1=0:=zCA Subtype.val h0;rw [h0v,zm0,z0m]
      have vb6:Projective B J:=by
        let M0:=Fin Q.m → J0
        have:Projective Q.Qg J0:=hher0.2.2
        have:Projective Q.Qg M0:=Module.Projective.of_lifting_property
          fun {E F} _ _ _ _ f g hf=>by
            have hl:∀ a:Fin Q.m,∃ la:J0 →ₗ[Q.Qg] E,
                f.comp la=g.comp (LinearMap.single Q.Qg (fun _:Fin Q.m=>J0) a) :=
              fun a=>Module.projective_lifting_property f _ hf
            refine ⟨∑ a:Fin Q.m,(zCh (hl a)).comp
              (LinearMap.proj (R:=Q.Qg) (φ:=fun _:Fin Q.m=>J0) a),
              zLE fun w => ?_⟩
            simp only [zCp,LinearMap.sum_apply,map_sum]
            have hcs:∀ a,f (zCh (hl a) (w a)) =
                g (LinearMap.single Q.Qg (fun _:Fin Q.m=>J0) a (w a)) :=
              fun a=>LinearMap.congr_fun (zCS (hl a)) (w a)
            have ver:(∑ a:Fin Q.m,f (zCh (hl a) (w a))) =
                ∑ a:Fin Q.m,g (LinearMap.single Q.Qg (fun _:Fin Q.m=>J0) a (w a)) :=
              zFC rfl fun a _ => hcs a
            exact (ver.trans (map_sum g _ _).symm).trans (zCA g (funext fun b=>by
              rw [Finset.sum_apply,zF1 b]
              · exact zP1 (M:=fun _:Fin Q.m=>J0) b (w b)
              · intro a _ hab;exact Pi.single_eq_of_ne' (M:=fun _:Fin Q.m=>J0) hab (w a)
              · intro h;exact absurd (zMU b) h))
        have:Q.qbf.functor.Additive :=
          Functor.additive_of_preserves_binary_products Q.qbf.functor
        have:Q.qbf.symm.functor.Additive:=Q.qbf.inverse_additive
        have:Projective B (Q.Q6 M0) :=
          qa2 Q.qbf.symm (zMO Q.Qg M0)
        let ι : J →ₗ[B] Q.Q6 M0 :=
          { toFun:=fun x=>⟨fun a b=>⟨Q.qz a b x.1,x.2 a b⟩,fun a =>
              funext fun b=>zSE (zSE (by
                show Q.f (Q.rep (Q.cls a))*(Q.u a*x.1*Q.v b)=Q.u a*x.1*Q.v b
                rw [← zAs,← zAs,Q.u_left]))⟩
            map_add':=fun x y=>zSE (funext fun a=>funext fun b =>
              zSE (zSE (by
                show Q.u a*(x.1+y.1)*Q.v b=Q.u a*x.1*Q.v b+Q.u a*y.1*Q.v b;rw [zma,zam])))
            map_smul':=fun r x=>zSE (funext fun a=>funext fun b =>
              zSE (by
                have hs:∀ s:Finset (Fin Q.m),
                    ((∑ c∈s,Q.qz a c r•(fun t=>(⟨Q.qz c t x.1,x.2 c t⟩:J0))) b).1 =
                      ∑ c∈s,Q.qz a c r*Q.qz c b x.1:=by
                  classical
                  intro s;refine Finset.induction_on s rfl fun t s ht ihs=>by
                    rw [Finset.sum_insert ht,Finset.sum_insert ht];exact zCA (_ + ·) ihs
                exact (Q.qb5 a b r x.1).trans (hs univ).symm)) }
        let π : Q.Q6 M0 →ₗ[B] J :=
          { toFun:=fun w=>⟨∑ a,∑ b,Q.v a*(w.1 a b).1.1*Q.u b,fun c t=>by
              classical
              have heq:Q.qz c t (∑ a,∑ b,Q.v a*(w.1 a b).1.1*Q.u b) =
                  (w.1 c t).1*Q.qa4 (Q.cls t):=zSE (by
                show Q.u c*(∑ a,∑ b,Q.v a*(w.1 a b).1.1*Q.u b)*Q.v t = _;simp only [zFm,zFs]
                rw [zF1 c]
                · rw [zF1 t]
                  · have hwc:Q.f (Q.rep (Q.cls c))*(w.1 c t).1.1=(w.1 c t).1.1 :=
                      zCA (fun k=>(k t).1.1) (w.2 c)
                    calc Q.u c * (Q.v c * (w.1 c t).1.1 * Q.u t) * Q.v t
                        = (Q.u c*Q.v c)*(w.1 c t).1.1*(Q.u t*Q.v t):=by simp [mul_assoc]
                      _ = (w.1 c t).1.1*Q.f (Q.rep (Q.cls t)):=by rw [Q.uv,Q.uv,hwc]
                  · intro b _ hbt
                    have h0:Q.u b*Q.v t=0:=by rw [Q.qee,if_neg hbt]
                    calc Q.u c * (Q.v c * (w.1 c b).1.1 * Q.u b) * Q.v t
                        = Q.u c*Q.v c*(w.1 c b).1.1*(Q.u b*Q.v t):=by simp [mul_assoc]
                      _ = 0:=by rw [h0,zm0]
                  · intro h;exact absurd (zMU t) h
                · intro a _ hac
                  refine zFZ fun b _ => ?_
                  have h0:Q.u c*Q.v a=0:=by rw [Q.qee,if_neg (Ne.symm hac)]
                  calc Q.u c * (Q.v a * (w.1 a b).1.1 * Q.u b) * Q.v t
                      = (Q.u c*Q.v a)*((w.1 a b).1.1*Q.u b*Q.v t):=by simp [mul_assoc]
                    _ = 0:=by rw [h0,z0m]
                · intro h;exact absurd (zMU c) h)
              rw [heq];exact zMR _ J0 (w.1 c t).2⟩
            map_add':=fun w1 w2=>zSE (by
              show (∑ a,∑ b,Q.v a*((w1.1 a b).1.1+(w2.1 a b).1.1)*Q.u b) = _
              simp [mul_add,add_mul,Finset.sum_add_distrib])
            map_smul':=fun r w=>zSE (by
              have hs:∀ a b,((∑ c:Fin Q.m,Q.qz a c r•w.1 c) b).1.1 =
                  ∑ c:Fin Q.m,(Q.u a*r*Q.v c)*(w.1 c b).1.1:=fun a b=>by
                have:∀ s:Finset (Fin Q.m),
                    ((∑ c∈s,Q.qz a c r•w.1 c) b).1.1 =
                      ∑ c∈s,(Q.u a*r*Q.v c)*(w.1 c b).1.1:=by
                  classical
                  intro s;refine Finset.induction_on s rfl fun t s ht ihs=>by
                    rw [Finset.sum_insert ht,Finset.sum_insert ht];exact zCA (_ + ·) ihs
                exact this univ
              show (∑ a,∑ b,Q.v a*((∑ c,Q.qz a c r•w.1 c) b).1.1*Q.u b) =
                r*∑ c,∑ b,Q.v c*(w.1 c b).1.1*Q.u b
              simp_rw [hs,zFm,zFs]
              rw [Finset.sum_comm]
              conv_lhs=>arg 2;ext b;rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine zFC rfl fun c _ => zFC rfl fun b _ => ?_
              calc (∑ a, Q.v a * (Q.u a * r * Q.v c * (w.1 c b).1.1) * Q.u b)
                  = (∑ a,Q.v a*Q.u a)*(r*Q.v c*(w.1 c b).1.1*Q.u b):=by
                      rw [zFs];exact zFC rfl fun _ _=>by simp [mul_assoc]
                _ = _:=by rw [Q.qer,z1m];simp [mul_assoc]) }
        exact zPS ι π
          (zLE fun x=>zSE (vb8 x.1).symm)
      have:FiniteDimensional K (B⧸J):=Module.Finite.of_surjective
        (zQA K J).toLinearMap zQS
      have hlt:finrank K (B⧸J) < d:=by
        rw [← hdim]
        have vam:=Submodule.finrank_quotient_add_finrank (J.restrictScalars K)
        obtain ⟨z,hz,hzne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot vdp
        have:Nontrivial (J.restrictScalars K) :=
          ⟨⟨z,hz⟩,⟨0,J.zero_mem⟩,fun h=>hzne (zCA Subtype.val h)⟩
        have veg:0 < finrank K (J.restrictScalars K):=Module.finrank_pos
        change finrank K (B⧸J.restrictScalars K) < finrank K B;omega
      let J0':Ideal Q.Qg :=
        { carrier:={ x:Q.Qg | x.1∈J }
          add_mem':=fun hx hy=>J.add_mem hx hy
          zero_mem':=J.zero_mem
          smul_mem':=fun r {_} hx=>J.mul_mem_left r.1 hx }
      have vfw:J0'=J0:=by
        ext x;refine ⟨fun hx => ?_,van x⟩
        have vbe:x=∑ i:Fin k,∑ j:Fin k,Q.qz (Q.rep i) (Q.rep j) x.1:=by
          apply zSE;rw [Qm.qex]
          simp_rw [Qm.qex,Qt.qz,Q.u_rep,Q.v_rep,← zFm,
            ← zFs]
          exact (x.2.2.symm.trans (zCA (· * Q.qd) x.2.1.symm))
        rw [vbe];exact zUM _ fun i _ => zUM _ fun j _ => hx _ _
      have:J0'.IsTwoSided:=⟨fun {_ r} hx=>zMR r.1 J hx⟩
      have hq':IsQuasiHereditary (Q.qbp J).2.Qg :=
        qp
          ((Ideal.quotEquivOfEq vfw).symm.trans (Q.qew J)).symm hquot0
      exact IsQuasiHereditary.step B J vdp ⟨vb4,vc1,vb6⟩
        (ih _ hlt (B⧸J) (Q.qbp J).2 rfl hq')
structure Qk (R M:Type) where
  val:M
lemma qby {K A B:Type} [Field K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] (φ : A ≃ₐ[K] B):ZME K A B:=by
  let gB:∀ M [ZAG M],ZAG (Qk B M):=fun M _ =>
    { zero:=⟨0⟩,add:=fun x y=>⟨x.1+y.1⟩,neg:=fun x=>⟨-x.1⟩,
      sub:=fun x y=>⟨x.1-y.1⟩,nsmul:=fun n x=>⟨n•x.1⟩,zsmul:=fun n x=>⟨n•x.1⟩,
      add_assoc:=fun a b c=>zCA Qk.mk (zaa a.1 b.1 c.1),
      zero_add:=fun a=>zCA Qk.mk (z0a a.1),
      add_zero:=fun a=>zCA Qk.mk (za0 a.1),
      nsmul_zero:=fun a=>zCA Qk.mk (zero_nsmul a.1),
      nsmul_succ:=fun n a=>zCA Qk.mk (succ_nsmul a.1 n),
      sub_eq_add_neg:=fun a b=>zCA Qk.mk (sub_eq_add_neg a.1 b.1),
      zsmul_zero':=fun a=>zCA Qk.mk (zero_zsmul a.1),
      zsmul_succ':=fun n a=>zCA Qk.mk (SubNegMonoid.zsmul_succ' n a.1),
      zsmul_neg':=fun n a=>zCA Qk.mk (SubNegMonoid.zsmul_neg' n a.1),
      neg_add_cancel:=fun a=>zCA Qk.mk (neg_add_cancel a.1),
      add_comm:=fun a b=>zCA Qk.mk (zac a.1 b.1) }
  let mB:∀ M [ZAG M] [Module A M],@Module B (Qk B M) _ (gB M).toAddCommMonoid:=fun M _ _ =>
    letI:=gB M
    { smul:=fun b x=>⟨φ.symm b•x.1⟩
      one_smul:=fun x=>zCA Qk.mk (by show φ.symm 1•x.1=x.1;rw [map_one,one_smul])
      mul_smul:=fun a b x=>zCA Qk.mk (by show φ.symm (a*b)•x.1 = φ.symm a•(φ.symm b•x.1);rw [zMm,mul_smul])
      smul_zero:=fun b=>zCA Qk.mk (zs0 _)
      smul_add:=fun b x y=>zCA Qk.mk (zsa _ x.1 y.1)
      add_smul:=fun a b x=>zCA Qk.mk (by show φ.symm (a+b)•x.1 = φ.symm a•x.1 + φ.symm b•x.1;rw [zMa,zas])
      zero_smul:=fun x=>zCA Qk.mk (by show φ.symm 0•x.1=0;rw [zMz,z0s]) }
  let gA:∀ N [ZAG N],ZAG (Qk A N):=fun N _ =>
    { zero:=⟨0⟩,add:=fun x y=>⟨x.1+y.1⟩,neg:=fun x=>⟨-x.1⟩,
      sub:=fun x y=>⟨x.1-y.1⟩,nsmul:=fun n x=>⟨n•x.1⟩,zsmul:=fun n x=>⟨n•x.1⟩,
      add_assoc:=fun a b c=>zCA Qk.mk (zaa a.1 b.1 c.1),
      zero_add:=fun a=>zCA Qk.mk (z0a a.1),
      add_zero:=fun a=>zCA Qk.mk (za0 a.1),
      nsmul_zero:=fun a=>zCA Qk.mk (zero_nsmul a.1),
      nsmul_succ:=fun n a=>zCA Qk.mk (succ_nsmul a.1 n),
      sub_eq_add_neg:=fun a b=>zCA Qk.mk (sub_eq_add_neg a.1 b.1),
      zsmul_zero':=fun a=>zCA Qk.mk (zero_zsmul a.1),
      zsmul_succ':=fun n a=>zCA Qk.mk (SubNegMonoid.zsmul_succ' n a.1),
      zsmul_neg':=fun n a=>zCA Qk.mk (SubNegMonoid.zsmul_neg' n a.1),
      neg_add_cancel:=fun a=>zCA Qk.mk (neg_add_cancel a.1),
      add_comm:=fun a b=>zCA Qk.mk (zac a.1 b.1) }
  let mA:∀ N [ZAG N] [Module B N],@Module A (Qk A N) _ (gA N).toAddCommMonoid:=fun N _ _ =>
    letI:=gA N
    { smul:=fun a x=>⟨φ a•x.1⟩
      one_smul:=fun x=>zCA Qk.mk (by show φ 1•x.1=x.1;rw [map_one,one_smul])
      mul_smul:=fun a b x=>zCA Qk.mk (by show φ (a*b)•x.1 = φ a•(φ b•x.1);rw [zMm,mul_smul])
      smul_zero:=fun a=>zCA Qk.mk (zs0 _)
      smul_add:=fun a x y=>zCA Qk.mk (zsa _ x.1 y.1)
      add_smul:=fun a b x=>zCA Qk.mk (by show φ (a+b)•x.1 = φ a•x.1 + φ b•x.1;rw [zMa,zas])
      zero_smul:=fun x=>zCA Qk.mk (by show φ 0•x.1=0;rw [zMz,z0s]) }
  let F:ModuleCat.{0} A ⥤ ModuleCat.{0} B :=
    { obj:=fun M=>letI:=gB M;letI:=mB M;zMO B (Qk B M)
      map:=fun {M N} f =>
        letI:=gB M;letI:=mB M;letI:=gB N;letI:=mB N
        zMH
                        { toFun:=fun x=>⟨f.hom x.1⟩
                          map_add':=fun x y=>zCA Qk.mk (zMa f.hom x.1 y.1)
                          map_smul':=fun b x=>zCA Qk.mk (zMs f.hom (φ.symm b) x.1) } }
  let G:ModuleCat.{0} B ⥤ ModuleCat.{0} A :=
    { obj:=fun N=>letI:=gA N;letI:=mA N;zMO A (Qk A N)
      map:=fun {M N} g =>
        letI:=gA M;letI:=mA M;letI:=gA N;letI:=mA N
        zMH
                        { toFun:=fun x=>⟨g.hom x.1⟩
                          map_add':=fun x y=>zCA Qk.mk (zMa g.hom x.1 y.1)
                          map_smul':=fun a x=>zCA Qk.mk (zMs g.hom (φ a) x.1) } }
  let eqv:ModuleCat.{0} A ≌ ModuleCat.{0} B :=
    { functor:=F,inverse:=G
      unitIso:=NatIso.ofComponents
        (fun M =>
          letI:=gB M;letI:=mB M;letI:=gA (F.obj M);letI:=mA (F.obj M)
          LinearEquiv.toModuleIso
            { toFun:=fun m=>⟨⟨m⟩⟩,invFun:=fun x=>x.1.1
              map_add':=fun _ _ => rfl
              map_smul':=fun a m=>zCA (fun z=>Qk.mk (Qk.mk z))
                (by show a•m = φ.symm (φ a)•m;rw [φ.symm_apply_apply])
              left_inv:=fun _ => rfl,right_inv:=fun _ => rfl })
        (fun _ => rfl)
      counitIso:=NatIso.ofComponents
        (fun N =>
          letI:=gA N;letI:=mA N;letI:=gB (G.obj N);letI:=mB (G.obj N)
          LinearEquiv.toModuleIso
            { toFun:=fun x=>x.1.1,invFun:=fun m=>⟨⟨m⟩⟩
              map_add':=fun _ _ => rfl
              map_smul':=fun b x=>by show φ (φ.symm b)•x.1.1=b•x.1.1;rw [φ.apply_symm_apply]
              left_inv:=fun _ => rfl,right_inv:=fun _ => rfl })
        (fun _ => rfl)
      functor_unitIso_comp:=fun _ => rfl }
  have:eqv.functor.Additive:={ map_add:=by intros;rfl }
  exact ⟨⟨
          { eqv:=eqv
            linear:={ map_smul:=fun f c=>zME (zLE fun x =>
              zCA Qk.mk (by
                change algebraMap K A c•f.hom x.1 = φ.symm (algebraMap K B c)•f.hom x.1
                rw [← zEc φ.symm c])) } }⟩⟩
lemma qct {A B:Type} [Ring A] [Ring B]
    (e:ModuleCat.{0} A ≌ ModuleCat.{0} B) [e.functor.Additive]
    (M:ModuleCat.{0} A) (hM:IsSimpleModule A M) :
    IsSimpleModule B (e.functor.obj M):=by
  have:=hM
  have hne:(𝟙 M:M ⟶ M)≠0:=fun h=>by
    have:Nontrivial M:=IsSimpleModule.nontrivial A M
    obtain ⟨x,hx⟩:=exists_ne (0:M);exact hx (zCA (fun k=>k.hom x) h)
  have hf0:e.functor.map (𝟙 M)≠0:=fun h =>
    hne (e.functor.map_injective (h.trans (e.functor.map_zero M M).symm))
  have hex:∃ y:e.functor.obj M,y≠0:=by
    by_contra h;push Not at h
    exact hf0 (by ext y;exact h _)
  obtain ⟨y0,hy0⟩:=hex
  have:Nontrivial (e.functor.obj M):=⟨y0,0,hy0⟩
  have:Nontrivial (ZSb B (e.functor.obj M)) :=
    ⟨⟨⊥,⊤,fun hbt=>hy0 ((zMb _).mp (hbt.symm ▸ zMT))⟩⟩
  have:IsSimpleOrder (ZSb B (e.functor.obj M)):=⟨fun N=>by
  by_cases hN:N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨z,hzN,hz0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN
    let g:zMO B N ⟶ e.functor.obj M:=zMH N.subtype
    have hg0:g≠0:=fun h=>hz0 (zCA (fun k=>k.hom ⟨z,hzN⟩) h)
    let g':e.inverse.obj (zMO B N) ⟶ M:=e.inverse.map g ≫ (e.unitIso.app M).inv
    have vdj:g'≠0:=fun h=>hg0 (by
      have h1:e.inverse.map g=0:=by simpa [g'] using h =≫ (e.unitIso.app M).hom
      exact e.inverse.map_injective (h1.trans (e.inverse.map_zero _ _).symm))
    have vfv:Surjective g'.hom:=by
      rw [← zRT]
      exact (eq_bot_or_eq_top (g'.hom.range)).resolve_left fun hb =>
        vdj (by ext w;exact (zMb A).mp (hb ▸ LinearMap.mem_range_self g'.hom w))
    have:Epi g':=(ModuleCat.epi_iff_surjective g').mpr vfv
    have vhv:g=(e.counitIso.app _).inv ≫ e.functor.map g' ≫
        e.functor.map (e.unitIso.app M).hom ≫ (e.counitIso.app _).hom:=by
      simp only [g',e.functor.map_comp,Category.assoc,← e.functor.map_comp_assoc,
        Iso.inv_hom_id,e.functor.map_id,Category.id_comp]
      rw [← Category.assoc,qbu e g,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    have:Epi g:=vhv ▸ epi_comp _ _
    have vaj:=(ModuleCat.epi_iff_surjective g).mp inferInstance
    rw [zet];intro w _;obtain ⟨⟨v,hv⟩,rfl⟩:=vaj w;exact hv⟩
  exact ⟨⟩
lemma qd6 {K A B:Type} [CommRing K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] (h:ZME K A B) (n:ℕ) :
    ZHN A n↔ZHN B n:=by
  have vd2:∀ {R1 R2:Type} [Ring R1] [Algebra K R1] [Ring R2] [Algebra K R2],
      ZME K R1 R2 → ZHN R1 n → ZHN R2 n:=by
    intro R1 R2 _ _ _ _ hme ⟨S,hgrp,hmod,hS,vh4,vap⟩
    obtain ⟨⟨me⟩⟩:=hme;let e:=me.eqv;let _ := hgrp;let _ := hmod
    have:=me.linear;have:e.functor.Additive:=Functor.additive_of_preserves_binary_products e.functor;have:=e.inverse_additive
    refine ⟨fun i=>e.functor.obj (zMO R1 (S i)),inferInstance,inferInstance,
      fun i=>qct e (zMO R1 (S i)) (hS i),
      fun i j ⟨φ⟩=>vh4 i j ⟨(((e.unitIso.app (zMO R1 (S i))).trans
        (e.inverse.mapIso φ.toModuleIso)).trans (e.unitIso.app (zMO R1 (S j))).symm).toLinearEquiv⟩,
      fun M _ _ hM => ?_⟩
    obtain ⟨i,⟨φ⟩⟩:=vap (e.inverse.obj (zMO R2 M))
      (by
          have:e.symm.functor.Additive:=e.inverse_additive
          exact qct e.symm (zMO R2 M) hM)
    exact ⟨i,⟨((e.counitIso.app (zMO R2 M)).symm.trans
      (e.functor.mapIso φ.toModuleIso)).toLinearEquiv⟩⟩
  exact ⟨vd2 h,vd2 h.symm⟩
lemma qbo {R ι:Type} [Ring R] [Fintype ι] (P : ι → Type)
    [∀ i,ZAG (P i)] [∀ i,Module R (P i)] [hp:∀ i,Projective R (P i)] :
    Projective R (∀ i,P i) :=
  Module.Projective.of_lifting_property fun {E F} _ _ _ _ f g hf=>by
    classical
    have hl:∀ i,∃ li:P i →ₗ[R] E,f.comp li=g.comp (LinearMap.single R P i) :=
      fun i=>let _ := hp i;Module.projective_lifting_property f _ hf
    refine ⟨∑ i : ι,(zCh (hl i)).comp (LinearMap.proj i),zLE fun w => ?_⟩
    simp only [zCp,LinearMap.sum_apply,map_sum]
    have h1:(∑ i : ι,f (zCh (hl i) (w i))) =
        ∑ i : ι,g (LinearMap.single R P i (w i)) :=
      zFC rfl fun i _ => LinearMap.congr_fun (zCS (hl i)) (w i)
    change (∑ i : ι,f (zCh (hl i) (w i)))=g w;rw [h1,← map_sum];congr 1;funext j
    rw [Finset.sum_apply,zF1 j]
    · exact zP1 j (w j)
    · intro i _ hij;exact Pi.single_eq_of_ne' hij (w i)
    · intro h;exact absurd (zMU j) h
lemma qfo {A E1 E2:Type} [Ring A] [ZAG E1] [Module A E1]
    [ZAG E2] [Module A E2] (h1:Module.Injective A E1) (h2:Module.Injective A E2) :
    Module.Injective A (E1 × E2) :=
  { out:=fun _ _ _ _ _ _ ι hι k=>by
      have:=h1;have:=h2
      obtain ⟨l1,hl1⟩:=Module.Injective.out ι hι ((LinearMap.fst A E1 E2).comp k)
      obtain ⟨l2,hl2⟩:=Module.Injective.out ι hι ((LinearMap.snd A E1 E2).comp k)
      exact ⟨l1.prod l2,fun x=>Prod.ext (hl1 x) (hl2 x)⟩ }
lemma qfc {A ι:Type} [Ring A] (E : ι → Type) [∀ i,ZAG (E i)]
    [∀ i,Module A (E i)] (h:∀ i,Module.Injective A (E i)) :
    Module.Injective A (∀ i,E i) :=
  { out:=fun _ _ _ _ _ _ f hf g=>by
      have hex:∀ i,∃ l : _ →ₗ[A] E i,∀ x,l (f x)=g x i:=fun i=>by
        have:=h i
        exact Module.Injective.out f hf ((LinearMap.proj i).comp g)
      choose l hl using hex
      exact ⟨LinearMap.pi l,fun x=>funext fun i=>hl i x⟩ }
lemma qb0 {A E Q:Type} [Ring A] [ZAG E] [Module A E]
    [ZAG Q] [Module A Q] (ι : Q →ₗ[A] E) (π : E →ₗ[A] Q)
    (hret:∀ x,π (ι x)=x) (hE:Module.Injective A E) :
    Module.Injective A Q :=
  { out:=fun _ _ _ _ _ _ f hf g=>by
      have:=hE
      obtain ⟨l,hl⟩:=Module.Injective.out f hf (ι.comp g)
      exact ⟨π.comp l,fun x=>by simp [hl x,hret]⟩ }
lemma qbq {A:Type} [Ring A] :
    ∀ {d:ℕ} {M:Type} [ZAG M] [Module A M],
      ModuleDomDimAtLeast A (d+1) M → ModuleDomDimAtLeast A d M
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, ⟨E, g, m, hp, hi, f, hf, hd⟩ =>
      let _ := g;let _ := m
      ⟨E,g,m,hp,hi,f,hf,qbq hd⟩
lemma qc2 {A M:Type} [Ring A] [ZAG M] [Module A M]
    {d1 d2:ℕ} (h:d1 ≤ d2) (hd:ModuleDomDimAtLeast A d2 M) :
    ModuleDomDimAtLeast A d1 M:=by
  induction h with
  | refl => exact hd
  | @step k _ ih => exact ih (qbq hd)
lemma qm {A M N:Type} [Ring A] [ZAG M] [Module A M]
    [ZAG N] [Module A N] (φ : M ≃ₗ[A] N) (d:ℕ) :
    ModuleDomDimAtLeast A d M↔ModuleDomDimAtLeast A d N:=by
  have vd2:∀ {X Y:Type} [ZAG X] [Module A X] [ZAG Y] [Module A Y],
      (X ≃ₗ[A] Y) → ModuleDomDimAtLeast A d X → ModuleDomDimAtLeast A d Y:=by
    cases d with
    | zero => intros; trivial
    | succ d =>
      intro X Y _ _ _ _ ψ ⟨E,g,m,hp,hi,f,hf,hd⟩
      let _ := g;let _ := m
      refine ⟨E,g,m,hp,hi,f.comp ψ.symm.toLinearMap,hf.comp ψ.symm.injective,?_⟩
      have vdq:LinearMap.range (f.comp ψ.symm.toLinearMap)=f.range:=by
        ext z;simp only [LinearMap.mem_range,LinearMap.coe_comp,Function.comp_apply]
        exact ⟨fun ⟨y,hy⟩=>⟨ψ.symm y,hy⟩,fun ⟨x,hx⟩=>⟨ψ x,by simpa using hx⟩⟩
      rwa [vdq]
  exact ⟨vd2 φ,vd2 φ.symm⟩
lemma qa1 {A M:Type} [Ring A] [ZAG M] [Module A M]
    [ZSg M]:∀ d:ℕ,ModuleDomDimAtLeast A d M
  | 0 => trivial
  | d + 1 => by
    have hp:Projective A M:=Module.Projective.of_lifting_property
      fun {E F} _ _ _ _ _ g _ => ⟨0,zLE fun x=>by rw [zCp,LinearMap.zero_apply,zMz,zEl x 0,zMz]⟩
    have hi:Module.Injective A M :=
      { out:=fun _ _ _ _ _ _ _ _ _ => ⟨0,fun _ => zEl _ _⟩ }
    exact ⟨M,inferInstance,inferInstance,hp,hi,LinearMap.id,Function.injective_id,
      qa1 d⟩
lemma qde {A P:Type} [Ring A] [ZAG P] [Module A P]
    (hp:Projective A P) (hi:Module.Injective A P) (d:ℕ) :
    ModuleDomDimAtLeast A d P:=by
  cases d with
  | zero => trivial
  | succ d =>
    refine ⟨P,inferInstance,inferInstance,hp,hi,LinearMap.id,Function.injective_id,?_⟩
    have:ZSg (P⧸LinearMap.range (LinearMap.id:P →ₗ[A] P)):=by rw [LinearMap.range_id];infer_instance
    exact qa1 d
lemma qbj {A:Type} [Ring A] :
    ∀ (d:ℕ) {M1 M2 M3:Type} [ZAG M1] [Module A M1]
      [ZAG M2] [Module A M2] [ZAG M3] [Module A M3]
      (ι : M1 →ₗ[A] M2) (π : M2 →ₗ[A] M3),
      Injective ι → Surjective π → LinearMap.ker π = LinearMap.range ι →
      ModuleDomDimAtLeast A d M1 → ModuleDomDimAtLeast A d M3 →
      ModuleDomDimAtLeast A d M2
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | d + 1, M1, M2, M3, _, _, _, _, _, _, ι, π, hι, hπ, hex,
    ⟨E1,g1,m1,hp1,hi1,f1,hf1,hd1⟩,⟨E3,g3,m3,hp3,hi3,f3,hf3,hd3⟩=>by
    let _ := g1;let _ := m1;let _ := g3;let _ := m3
    have:=hp1;have:=hi1;have:=hp3;have:=hi3
    obtain ⟨l1,hl1⟩:=Module.Injective.out ι hι f1
    let f2:M2 →ₗ[A] E1 × E3:=l1.prod (f3.comp π)
    have hf2:Injective f2:=fun x y hxy=>by
      have h3 : π x = π y:=hf3 (zCA Prod.snd hxy)
      have vas:x-y∈LinearMap.ker π:=by rw [zMK,zM3,h3,zsf]
      rw [hex] at vas;obtain ⟨z,hz⟩:=vas
      have hz0:z=0:=hf1 (by
        rw [← hl1 z,hz,zM3,show l1 x=l1 y from zCA Prod.fst hxy,zsf,zMz])
      rw [hz0,zMz] at hz;exact sub_eq_zero.mp hz.symm
    let ι':(E1⧸f1.range) →ₗ[A] ((E1 × E3)⧸f2.range) :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp (LinearMap.inl A E1 E3)) (by
        rintro _ ⟨z,rfl⟩
        rw [zMK,LinearMap.coe_comp,Function.comp_apply,
          Submodule.mkQ_apply,zS0]
        refine ⟨ι z,Prod.ext (hl1 z) ?_⟩
        have h0 : π (ι z)=0:=LinearMap.mem_ker.mp (hex ▸ ⟨z,rfl⟩)
        show f3 (π (ι z))=0;rw [h0,zMz])
    let π':((E1 × E3)⧸f2.range) →ₗ[A] (E3⧸f3.range) :=
      Submodule.liftQ _ ((Submodule.mkQ _).comp (LinearMap.snd A E1 E3)) (by
        rintro _ ⟨w,rfl⟩
        rw [zMK,LinearMap.coe_comp,Function.comp_apply,
          Submodule.mkQ_apply,zS0]
        exact ⟨π w,rfl⟩)
    have hι':Injective ι':=fun a b hab=>by
      rw [← zSZ] at hab ⊢;rw [← zM3] at hab
      obtain ⟨e1,he1⟩:=Submodule.Quotient.mk_surjective _ (a-b);rw [← he1] at hab ⊢
      change Submodule.Quotient.mk (e1,(0:E3))=0 at hab;rw [zS0] at hab ⊢
      obtain ⟨w,hw⟩:=hab
      have hpw : π w=0:=hf3 ((zCA Prod.snd hw).trans (zMz f3).symm)
      obtain ⟨z,rfl⟩:=hex ▸ LinearMap.mem_ker.mpr hpw;exact ⟨z,(hl1 z).symm.trans (zCA Prod.fst hw)⟩
    have hπ':Surjective π':=fun c=>by
      obtain ⟨e3,rfl⟩:=zMS _ c;exact ⟨Submodule.Quotient.mk (0,e3),rfl⟩
    have hex':LinearMap.ker π'=LinearMap.range ι':=by
      ext q;obtain ⟨⟨e1,e3⟩,hq⟩:=Submodule.Quotient.mk_surjective _ q;rw [← hq]
      simp only [zMK]
      constructor
      · intro h
        change Submodule.Quotient.mk e3=(0:E3⧸f3.range) at h;rw [zS0] at h
        obtain ⟨m3,hm3⟩:=h
        obtain ⟨w,rfl⟩:=hπ m3
        refine ⟨Submodule.Quotient.mk (e1-l1 w),?_⟩
        change Submodule.Quotient.mk (e1-l1 w,(0:E3))=Submodule.Quotient.mk (e1,e3)
        rw [← zSZ,← Submodule.Quotient.mk_sub,zS0]
        exact ⟨-w,Prod.ext (by simp [f2]) (by simp [f2,hm3])⟩
      · intro h;obtain ⟨a,ha⟩:=h;rw [← ha]
        obtain ⟨u,hu⟩:=Submodule.Quotient.mk_surjective _ a;rw [← hu];rfl
    exact ⟨E1 × E3,inferInstance,inferInstance,inferInstance,qfo hi1 hi3,
      f2,hf2,qbj d ι' π' hι' hπ' hex' hd1 hd3⟩
lemma qae {A:Type} [Ring A] :
    ∀ (d:ℕ) {M N:Type} [ZAG M] [Module A M] [ZAG N] [Module A N],
      ModuleDomDimAtLeast A d (M × N) ↔
        ModuleDomDimAtLeast A d M∧ModuleDomDimAtLeast A d N
  | 0, _, _, _, _, _, _ => by simp [ModuleDomDimAtLeast]
  | d + 1, M, N, _, _, _, _ => by
    constructor
    · intro h
      have viq:ModuleDomDimAtLeast A d M∧ModuleDomDimAtLeast A d N :=
        (qae d).mp (qbq h)
      have vf5:∀ {X Y:Type} [ZAG X] [Module A X] [ZAG Y] [Module A Y],
          ModuleDomDimAtLeast A (d+1) (X × Y) → ModuleDomDimAtLeast A d Y →
          ModuleDomDimAtLeast A (d+1) X:=by
        intro X Y _ _ _ _ ⟨E,g,m,hp,hi,f,hf,hd⟩ hYd
        let _ := g;let _ := m
        let f1:X →ₗ[A] E:=f.comp (LinearMap.inl A X Y)
        have hf1:Injective f1:=hf.comp fun _ _ h'=>zCA Prod.fst h'
        let ι : Y →ₗ[A] E⧸f1.range :=
          (Submodule.mkQ _).comp (f.comp (LinearMap.inr A X Y))
        let π : (E⧸f1.range) →ₗ[A] (E⧸f.range) :=
          Submodule.factor fun _ ⟨x,hx⟩=>⟨(x,0),hx⟩
        have hι : Injective ι:=fun y1 y2 hy=>by
          rw [← zSZ,← zM3] at hy
          change Submodule.Quotient.mk (f (0,y1-y2))=0 at hy;rw [zS0] at hy
          obtain ⟨x,hx⟩:=hy;exact eq_of_sub_eq_zero (zCA Prod.snd (hf hx)).symm
        have hπ : Surjective π:=fun q=>by
          obtain ⟨z,rfl⟩:=zMS _ q;exact ⟨Submodule.Quotient.mk z,rfl⟩
        have hex:LinearMap.ker π = LinearMap.range ι:=by
          ext q;obtain ⟨z,rfl⟩:=zMS _ q
          constructor
          · intro hz
            change Submodule.Quotient.mk z=(0:E⧸f.range) at hz;rw [zS0] at hz
            obtain ⟨⟨x,y⟩,rfl⟩:=hz
            refine ⟨y,?_⟩
            change Submodule.Quotient.mk (f (0,y))=Submodule.Quotient.mk (f (x,y))
            rw [← zSZ,← Submodule.Quotient.mk_sub,zS0]
            exact ⟨-x,by change f (-x,0)=f (0,y)-f (x,y);rw [← zM3];congr 1;exact Prod.ext (by simp) (by simp)⟩
          · intro hz;obtain ⟨y,hy⟩:=hz;rw [← hy]
            change Submodule.Quotient.mk (f (0,y))=(0:E⧸f.range);exact (zS0 _).mpr ⟨(0,y),rfl⟩
        exact ⟨E,g,m,hp,hi,f1,hf1,qbj d ι π hι hπ hex hYd hd⟩
      exact ⟨vf5 h viq.2,vf5
        ((qm (LinearEquiv.prodComm A M N) (d+1)).mp h) viq.1⟩
    · rintro ⟨hM,hN⟩
      exact qbj (d+1) (LinearMap.inl A M N) (LinearMap.snd A M N)
        (fun _ _ h=>zCA Prod.fst h) (fun y=>⟨(0,y),rfl⟩)
        (by ext ⟨x,y⟩;refine ⟨fun hy=>⟨x,Prod.ext rfl hy.symm⟩,fun ⟨a,h⟩=>(zCA Prod.snd h).symm⟩) hM hN
lemma qbi {A:Type} [Ring A] (d:ℕ) :
    ∀ {r:ℕ} (M:Fin r → Type) [∀ i,ZAG (M i)] [∀ i,Module A (M i)],
      (∀ i,ModuleDomDimAtLeast A d (M i)) → ModuleDomDimAtLeast A d (∀ i,M i)
  | 0, M, _, _, _ => qa1 d
  | r + 1, M, _, _, h => by
    let eqv:(M 0 × (∀ i:Fin r,M i.succ)) ≃ₗ[A] (∀ i:Fin (r+1),M i) :=
      { toFun:=fun p=>Fin.cons p.1 p.2
        invFun:=fun f=>(f 0,fun i=>f i.succ)
        map_add':=fun p q=>funext fun i=>Fin.cases rfl (fun _ => rfl) i
        map_smul':=fun a p=>funext fun i=>Fin.cases rfl (fun _ => rfl) i
        left_inv:=fun _ => rfl
        right_inv:=fun f=>funext fun i=>Fin.cases rfl (fun _ => rfl) i }
    exact (qm eqv d).mp
      ((qae d).mpr
        ⟨h 0,qbi d (fun i=>M i.succ) (fun i=>h i.succ)⟩)
lemma qb8 {A B:Type} [Ring A] [Ring B]
    (e:ModuleCat.{0} A ≌ ModuleCat.{0} B) [e.functor.Additive] :
    ∀ (d:ℕ) (M:ModuleCat.{0} A),
      ModuleDomDimAtLeast A d M → ModuleDomDimAtLeast B d (e.functor.obj M)
  | 0, _, _ => trivial
  | d + 1, M, ⟨E, g, m, hp, hi, f, hf, hd⟩ => by
    let _ := g;let _ := m;have:=hp;have:=hi
    let EM:ModuleCat.{0} A:=zMO A E
    let fM:M ⟶ EM:=zMH f
    have:Mono fM:=(ModuleCat.mono_iff_injective fM).mpr hf
    have hfB:Injective (e.functor.map fM).hom :=
      (ModuleCat.mono_iff_injective (e.functor.map fM)).mp inferInstance
    let QM:ModuleCat.{0} A:=zMO A (E⧸f.range)
    let πM:EM ⟶ QM:=zMH (Submodule.mkQ (f.range))
    have:Epi πM:=(ModuleCat.epi_iff_surjective πM).mpr (zMS _)
    have hπB:Surjective (e.functor.map πM).hom :=
      (ModuleCat.epi_iff_surjective (e.functor.map πM)).mp inferInstance
    have vg4:LinearMap.ker (e.functor.map πM).hom =
        LinearMap.range (e.functor.map fM).hom:=by
      refine le_antisymm (fun y hy => ?_) ?_
      · let kB:zMO B B ⟶ e.functor.obj EM:=zMH
          { toFun:=fun b=>b•y,map_add':=fun a b=>zas a b y,
            map_smul':=fun a b=>mul_smul a b y }
        have hk0:kB ≫ e.functor.map πM=0:=zME (zLE fun b=>by
          show (e.functor.map πM).hom (b•y)=0;rw [zMs,LinearMap.mem_ker.mp hy,zs0])
        let kA:e.inverse.obj (zMO B B) ⟶ EM :=
          e.inverse.map kB ≫ (e.unitIso.app EM).inv
        have hkA0:kA ≫ πM=0:=by
          have h1:e.inverse.map kB ≫ e.inverse.map (e.functor.map πM)=0:=by
            rw [← e.inverse.map_comp,hk0,e.inverse.map_zero]
          have h2:(e.unitIso.app EM).inv ≫ πM =
              e.inverse.map (e.functor.map πM) ≫ (e.unitIso.app QM).inv:=by
            rw [Iso.inv_comp_eq,← Category.assoc,Iso.eq_comp_inv]
            exact (e.unitIso.hom.naturality πM)
          rw [show kA ≫ πM=e.inverse.map kB ≫ ((e.unitIso.app EM).inv ≫ πM) from Category.assoc _ _ _,
            h2,← Category.assoc,h1,Limits.zero_comp]
        have var:∀ z,∃ x:M,fM.hom x=kA.hom z:=fun z =>
          zS0 _ |>.mp (zCA (fun l=>l.hom z) hkA0)
        let lA:e.inverse.obj (zMO B B) ⟶ M:=zMH
          { toFun:=fun z=>zCh (var z)
            map_add':=fun a b=>hf (by
              have ha:f (zCh (var a))=kA.hom a:=zCS (var a)
              have hb:f (zCh (var b))=kA.hom b:=zCS (var b)
              have hab:f (zCh (var (a+b)))=kA.hom (a+b) :=
                zCS (var (a+b))
              rw [hab,zMa,zMa,ha,hb])
            map_smul':=fun r a=>hf (by
              have ha:f (zCh (var a))=kA.hom a:=zCS (var a)
              have hra:f (zCh (var (r•a)))=kA.hom (r•a) :=
                zCS (var (r•a))
              dsimp only [RingHom.id_apply];rw [hra,zMs,zMs,ha]) }
        have hlA:lA ≫ fM=kA:=zME (zLE fun z =>
          zCS (var z))
        let lB:zMO B B ⟶ e.functor.obj M :=
          (e.counitIso.app _).inv ≫ e.functor.map lA ≫
            e.functor.map (e.unitIso.app EM |> fun _ => (e.unitIso.app M).hom) ≫
            (e.counitIso.app _).hom
        have hlB:lB ≫ e.functor.map fM=kB:=by
          have hnat:(e.unitIso.app M).hom ≫ e.inverse.map (e.functor.map fM) =
              fM ≫ (e.unitIso.app EM).hom:=(e.unitIso.hom.naturality fM).symm
          calc lB ≫ e.functor.map fM
              = (e.counitIso.app _).inv ≫ e.functor.map lA ≫
                  e.functor.map ((e.unitIso.app M).hom ≫ e.inverse.map (e.functor.map fM)) ≫
                  (e.counitIso.app _).hom:=by
                    simp only [lB,Category.assoc,e.functor.map_comp];rw [← qdy e (e.functor.map fM)]
            _ = (e.counitIso.app _).inv ≫ e.functor.map (kA ≫ (e.unitIso.app EM).hom) ≫
                  (e.counitIso.app _).hom:=by rw [hnat,← hlA];simp [Category.assoc,e.functor.map_comp]
            _ = kB:=by
                    simp only [kA,Category.assoc,Iso.inv_hom_id,Category.comp_id]
                    rw [← Category.assoc,qbu e kB,Category.assoc,Iso.inv_hom_id,Category.comp_id]
        refine ⟨lB.hom 1,?_⟩
        have:=zCA (fun l=>l.hom (1:B)) hlB
        exact this.trans (one_smul B y)
      · rintro _ ⟨x,rfl⟩
        have h0:fM ≫ πM=0:=by ext z;exact zS0 _ |>.mpr ⟨z,rfl⟩
        have h0B:e.functor.map fM ≫ e.functor.map πM=0:=by rw [← e.functor.map_comp,h0,e.functor.map_zero]
        exact zCA (fun l=>l.hom x) h0B
    let eqv:(e.functor.obj EM⧸LinearMap.range (e.functor.map fM).hom) ≃ₗ[B] e.functor.obj QM :=
      (Submodule.quotEquivOfEq _ _ vg4.symm).trans
        ((e.functor.map πM).hom.quotKerEquivOfSurjective hπB)
    exact ⟨e.functor.obj EM,inferInstance,inferInstance,
      qa2 e EM,qev e EM,
      (e.functor.map fM).hom,hfB,
      (qm eqv.symm d).mp (qb8 e d QM hd)⟩
lemma qdx {K A B:Type} [CommRing K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] (h:ZME K A B) :
    dominantDim A=dominantDim B:=by
  have vd2:∀ {R1 R2:Type} [Ring R1] [Algebra K R1] [Ring R2] [Algebra K R2],
      ZME K R1 R2 → ∀ d:ℕ,
        ModuleDomDimAtLeast R1 d R1 → ModuleDomDimAtLeast R2 d R2:=by
    intro R1 R2 _ _ _ _ hme d hd
    obtain ⟨⟨me⟩⟩:=hme;let e:=me.eqv;have:=me.linear;have:e.functor.Additive:=Functor.additive_of_preserves_binary_products e.functor
    let Q:ModuleCat.{0} R1:=e.inverse.obj (zMO R2 R2)
    let FreeQ:ModuleCat.{0} R1:=zMO R1 (Q →₀ R1)
    let pA:FreeQ ⟶ Q:=zMH (Finsupp.linearCombination R1 id)
    have hpA:Surjective pA.hom:=fun q =>
      ⟨Finsupp.single q 1,by show (Finsupp.linearCombination R1 id) (Finsupp.single q 1)=q;simp⟩
    have:Epi pA:=(ModuleCat.epi_iff_surjective pA).mpr hpA
    let pB:e.functor.obj FreeQ ⟶ zMO R2 R2 :=
      e.functor.map pA ≫ (e.counitIso.app (zMO R2 R2)).hom
    have hpB:Surjective pB.hom :=
      (ModuleCat.epi_iff_surjective pB).mp (epi_comp _ _)
    obtain ⟨z,hz⟩:=hpB 1
    let FA:ModuleCat.{0} R2:=e.functor.obj (zMO R1 R1)
    let ιq:Q → (zMO R1 R1 ⟶ FreeQ):=fun q =>
      zMH (Finsupp.lsingle q)
    let Θ : zMO R2 (Q →₀ FA) ⟶ e.functor.obj FreeQ:=zMH
      { toFun:=fun w=>w.sum fun q y=>(e.functor.map (ιq q)).hom y
        map_add':=fun w1 w2=>Finsupp.sum_add_index' (fun _ => zMz _) (fun _ => zMa _)
        map_smul':=fun b w=>by
          dsimp only [RingHom.id_apply]
          rw [Finsupp.sum_smul_index' (fun _ => zMz _),Finsupp.smul_sum]
          exact zFC rfl fun q _ => zMs _ b _ }
    have hΘ_epi:Epi (e.inverse.map Θ):=by
      rw [ModuleCat.epi_iff_surjective]
      intro w
      let w0:Q →₀ R1:=(e.unitIso.app FreeQ).inv.hom w
      have hw:w=∑ q∈w0.support,
          ((ιq q ≫ (e.unitIso.app FreeQ).hom).hom (w0 q)):=by
        apply (e.unitIso.app FreeQ).toLinearEquiv.symm.injective
        rw [map_sum];change w0=∑ q∈w0.support,(e.unitIso.app FreeQ).inv.hom ((ιq q ≫ (e.unitIso.app FreeQ).hom).hom (w0 q))
        have:∀ q∈w0.support,
            (e.unitIso.app FreeQ).inv.hom ((ιq q ≫ (e.unitIso.app FreeQ).hom).hom (w0 q)) =
              Finsupp.single q (w0 q):=fun q _=>by
          change ((ιq q ≫ (e.unitIso.app FreeQ).hom ≫ (e.unitIso.app FreeQ).inv).hom) (w0 q) = _
          rw [Iso.hom_inv_id,Category.comp_id];rfl
        rw [zFC rfl this];exact (Finsupp.sum_single w0).symm
      have vcv:∀ q:Q,∀ r:R1,∃ v:e.inverse.obj (zMO R2 (Q →₀ FA)),
          (e.inverse.map Θ).hom v=(ιq q ≫ (e.unitIso.app FreeQ).hom).hom r:=fun q r=>by
        let jq:FA ⟶ zMO R2 (Q →₀ FA):=zMH (Finsupp.lsingle q)
        have hjΘ : jq ≫ Θ = e.functor.map (ιq q):=zME (zLE fun y =>
          Finsupp.sum_single_index (zMz _))
        refine ⟨((e.unitIso.app (zMO R1 R1)).hom ≫ e.inverse.map jq).hom r,?_⟩
        change (((e.unitIso.app _).hom ≫ e.inverse.map jq ≫ e.inverse.map Θ).hom) r = _
        rw [← e.inverse.map_comp,hjΘ,qe8 e (ιq q)]
      choose vf hvf using vcv
      exact ⟨∑ q∈w0.support,vf q (w0 q),by
        rw [map_sum,hw];exact zFC rfl fun q _ => hvf q (w0 q)⟩
    have hΘ_surj:Surjective Θ.hom:=by
      have h1 : Θ = (e.counitIso.app _).inv ≫ e.functor.map (e.inverse.map Θ) ≫
          (e.counitIso.app _).hom:=by
        rw [← Category.assoc,qbu e Θ,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      have:Epi Θ := h1 ▸ epi_comp _ _
      exact (ModuleCat.epi_iff_surjective Θ).mp inferInstance
    obtain ⟨w,hw⟩:=hΘ_surj z
    classical
    let k:=w.support.card
    let eqS:Fin k ≃ { q // q∈w.support } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe w.support)).symm
    let ψ : (Fin k → FA) →ₗ[R2] R2 :=
      { toFun:=fun g=>pB.hom (∑ i:Fin k,(e.functor.map (ιq (eqS i).1)).hom (g i))
        map_add':=fun g1 g2=>by simp [Finset.sum_add_distrib]
        map_smul':=fun b g=>by dsimp only [RingHom.id_apply];rw [← zMs,zSs];congr 1;exact zFC rfl fun i _ => zMs _ b (g i) }
    let σ : R2 →ₗ[R2] (Fin k → FA) :=
      { toFun:=fun b i=>b•w (eqS i).1
        map_add':=fun a b=>funext fun i=>zas a b _
        map_smul':=fun a b=>funext fun i=>mul_smul a b _ }
    have hσψ : ∀ b:R2,ψ (σ b)=b:=fun b=>by
      have vbe:(∑ i:Fin k,(e.functor.map (ιq (eqS i).1)).hom (w (eqS i).1))=z:=by
        rw [← hw]
        show (∑ i:Fin k,(e.functor.map (ιq (eqS i).1)).hom (w (eqS i).1)) =
          ∑ q∈w.support,(e.functor.map (ιq q)).hom (w q)
        rw [Equiv.sum_comp eqS (fun x=>(e.functor.map (ιq x.1)).hom (w x.1)),
          Finset.sum_coe_sort w.support (fun q=>(e.functor.map (ιq q)).hom (w q))]
      simp only [ψ,σ,zCM,zAH,zMs,← zSs,vbe,hz,
        zEM,zm1]
    have hFA:ModuleDomDimAtLeast R2 d FA :=
      qb8 e d (zMO R1 R1) hd
    have hPi:ModuleDomDimAtLeast R2 d (Fin k → FA) :=
      qbi d (fun _ => FA) (fun _ => hFA)
    let splitEqv:(R2 × LinearMap.ker ψ) ≃ₗ[R2] (Fin k → FA) :=
      { toFun:=fun p => σ p.1+p.2.1
        invFun:=fun g=>(ψ g,⟨g - σ (ψ g),by rw [zMK,zM3,hσψ,zsf]⟩)
        map_add':=fun p q=>by simp;abel
        map_smul':=fun b p=>by show σ (b•p.1)+b•p.2.1=b•(σ p.1+p.2.1);rw [zMs,zsa]
        left_inv:=fun p=>Prod.ext
          (by show ψ (σ p.1+p.2.1)=p.1;rw [zMa,hσψ,LinearMap.mem_ker.mp p.2.2,za0])
          (zSE (by
            show (σ p.1+p.2.1) - σ (ψ (σ p.1+p.2.1))=p.2.1
            rw [zMa,hσψ,LinearMap.mem_ker.mp p.2.2,za0,add_sub_cancel_left]))
        right_inv:=fun g=>by simp }
    exact ((qae d).mp
      ((qm splitEqv.symm d).mp hPi)).1
  have hiff:∀ d:ℕ,ModuleDomDimAtLeast A d A↔ModuleDomDimAtLeast B d B :=
    fun d=>⟨vd2 h d,vd2 h.symm d⟩
  simp only [dominantDim,hiff]
lemma qc0 {A:Type} [Ring A] (m:ℕ) :
    dominantDim A=(m:ℕ∞) ↔
      ModuleDomDimAtLeast A m A∧¬ ModuleDomDimAtLeast A (m+1) A:=by
  let S:Set ℕ∞ := { x:ℕ∞ | ∃ d:ℕ,x=(d:ℕ∞)∧ModuleDomDimAtLeast A d A }
  constructor
  · intro heq
    have hm:ModuleDomDimAtLeast A m A:=by
      by_contra hnm
      have hub:sSup S ≤ ((m-1:ℕ):ℕ∞):=by
        rcases m with _ | m'
        · exact absurd (trivial:ModuleDomDimAtLeast A 0 A) hnm
        · refine sSup_le fun x ⟨d,hx,hd⟩ => ?_
          subst hx
          have hdm:d ≤ m':=by
            by_contra hgt
            exact hnm (qc2 (by omega) hd)
          exact Nat.cast_le.mpr (by simpa using hdm)
      rw [show sSup S=dominantDim A from rfl,heq] at hub
      rcases m with _ | m'
      · exact hnm trivial
      · have:m'+1 ≤ m':=Nat.cast_le.mp (by simpa using hub)
        omega
    have hm1:¬ ModuleDomDimAtLeast A (m+1) A:=fun h1=>by
      have hle:((m+1:ℕ):ℕ∞) ≤ sSup S:=le_sSup ⟨m+1,rfl,h1⟩
      rw [show sSup S=dominantDim A from rfl,heq] at hle
      have:m+1 ≤ m:=Nat.cast_le.mp hle
      omega
    exact ⟨hm,hm1⟩
  · rintro ⟨hm,hnm1⟩
    refine le_antisymm (sSup_le fun x ⟨d,hx,hd⟩ => ?_) (le_sSup ⟨m,rfl,hm⟩)
    subst hx
    refine Nat.cast_le.mpr ?_
    by_contra hgt
    exact hnm1 (qc2 (by omega) hd)
namespace Qb
variable {K A:Type} [Field K] [Ring A] [Algebra K A] {n:ℕ}
lemma qfv [FiniteDimensional K A] (S:Qb K A n) (i:Fin n) :
    S.e i ∉ jacobson A :=
  qa0 (K:=K) (S.e_idem i) (S.e_ne i)
lemma qdr [FiniteDimensional K A] (S:Qb K A n) (i:Fin n) (c:K) :
    algebraMap K A c*S.e i∈jacobson A↔c=0:=by
  refine ⟨fun h => ?_,fun h=>by rw [h,zMz,z0m];exact Submodule.zero_mem _⟩
  by_contra hc
  have h1:=zML (jacobson A) (algebraMap K A c⁻¹) h;rw [← zAs,← zMm,zIC hc,map_one,z1m] at h1
  exact S.qfv i h1
noncomputable def qaz (S:Qb K A n) (i:Fin n) (x:A):K :=
  zCh (S.diag i x)
lemma qbl (S:Qb K A n) (i:Fin n) (x:A) :
    S.e i*x*S.e i-algebraMap K A (S.qaz i x)*S.e i∈jacobson A :=
  zCS (S.diag i x)
lemma qa7 [FiniteDimensional K A] (S:Qb K A n) (i:Fin n) (x:A) (c:K)
    (h:S.e i*x*S.e i-algebraMap K A c*S.e i∈jacobson A) :
    S.qaz i x=c:=by
  have van:=(jacobson A).sub_mem h (S.qbl i x)
  have heq:S.e i*x*S.e i-algebraMap K A c*S.e i -
      (S.e i*x*S.e i-algebraMap K A (S.qaz i x)*S.e i) =
      algebraMap K A (S.qaz i x-c)*S.e i:=by
    rw [zM3,zbm];abel
  rw [heq,S.qdr] at van;exact sub_eq_zero.mp van
noncomputable def coord [FiniteDimensional K A] (S:Qb K A n) (i:Fin n):A →ₐ[K] K where
  toFun:=S.qaz i
  map_one':=S.qa7 i 1 1 (by rw [zm1,S.e_idem,map_one,z1m,zsf];exact Submodule.zero_mem _)
  map_mul' x y:=S.qa7 i (x*y) (S.qaz i x*S.qaz i y) (by
    have hexp:S.e i*(x*y)*S.e i =
        ∑ t:Fin n,(S.e i*x*S.e t)*(S.e t*y*S.e i):=by
      calc S.e i * (x * y) * S.e i
          = S.e i*x*(∑ t,S.e t)*(y*S.e i):=by rw [S.sum_e,zm1];simp [mul_assoc]
        _ = _:=by
            rw [zFm,zFs]
            refine zFC rfl fun t _ => ?_
            calc S.e i * x * S.e t * (y * S.e i)
                = S.e i*x*(S.e t*S.e t)*(y*S.e i):=by rw [S.e_idem]
              _ = (S.e i*x*S.e t)*(S.e t*y*S.e i):=by simp [mul_assoc]
    rw [hexp,← zAE _ _ (zMU i),add_sub_right_comm]
    refine zAM _ ?_ (zUM _ fun t ht => ?_)
    · let rx:=S.e i*x*S.e i-algebraMap K A (S.qaz i x)*S.e i
      let ry:=S.e i*y*S.e i-algebraMap K A (S.qaz i y)*S.e i
      have vhg:(S.e i*x*S.e i)*(S.e i*y*S.e i) -
          algebraMap K A (S.qaz i x*S.qaz i y)*S.e i =
          rx*(S.e i*y*S.e i)+(algebraMap K A (S.qaz i x)*S.e i)*ry:=by
        simp only [rx,ry,zbm,zmb,zMm]
        have vbx:algebraMap K A (S.qaz i x)*S.e i *
            (algebraMap K A (S.qaz i y)*S.e i) =
            algebraMap K A (S.qaz i x)*algebraMap K A (S.qaz i y)*S.e i:=by
          rw [zAs (algebraMap K A (S.qaz i x)),
            ← zAs (S.e i),← zAC,zAs,S.e_idem,← zAs]
        rw [vbx];abel
      rw [vhg]
      exact zAM _ (zMR _ _ (S.qbl i x))
        (zML _ _ (S.qbl i y))
    · have hti:t≠i:=zNE ht
      exact zMR _ _ (S.off hti.symm x))
  map_zero':=S.qa7 i 0 0 (by simp)
  map_add' x y:=S.qa7 i (x+y) (S.qaz i x+S.qaz i y) (by
    have vhg:S.e i*(x+y)*S.e i-algebraMap K A (S.qaz i x+S.qaz i y)*S.e i =
        (S.e i*x*S.e i-algebraMap K A (S.qaz i x)*S.e i) +
        (S.e i*y*S.e i-algebraMap K A (S.qaz i y)*S.e i):=by
      rw [zMa,zma,zam,zam];abel
    rw [vhg];exact zAM _ (S.qbl i x) (S.qbl i y))
  commutes' c:=S.qa7 i (algebraMap K A c) c (by
    rw [← zAC,zAs,S.e_idem,zsf];exact Submodule.zero_mem _)
lemma qaj [FiniteDimensional K A] (S:Qb K A n) (i j:Fin n) [Decidable (j=i)] :
    S.coord i (S.e j)=if j=i then 1 else 0:=by
  apply S.qa7
  split_ifs with h
  · subst h;rw [S.e_idem,S.e_idem,map_one,z1m,zsf];exact Submodule.zero_mem _
  · rw [S.e_orth (Ne.symm h),z0m,zMz,z0m,zsf];exact Submodule.zero_mem _
lemma qal [FiniteDimensional K A] (S:Qb K A n) (i:Fin n)
    {x:A} (hx:x∈jacobson A):S.coord i x=0 :=
  S.qa7 i x 0 (by
    rw [zMz,z0m,zb0];exact zMR _ _ (zML _ _ hx))
lemma qaf [FiniteDimensional K A] (S:Qb K A n) (x:A) :
    x-∑ i:Fin n,algebraMap K A (S.coord i x)*S.e i∈jacobson A:=by
  have hx:x=∑ i:Fin n,∑ j:Fin n,S.e i*x*S.e j:=by
    calc x = (∑ i, S.e i) * x * (∑ j, S.e j) := by rw [S.sum_e, z1m, zm1]
      _ = _:=by
          rw [zFs,zFs];exact zFC rfl fun _ _ => zFm _ _ _
  have van:x-∑ i,algebraMap K A (S.coord i x)*S.e i =
      ∑ i,((∑ j,S.e i*x*S.e j)-algebraMap K A (S.coord i x)*S.e i):=by
    rw [Finset.sum_sub_distrib,← hx]
  rw [van]
  refine zUM _ fun i _ => ?_
  rw [← zAE _ _ (zMU i),add_sub_right_comm]
  exact zAM _ (S.qbl i x)
    (zUM _ fun j hj=>S.off (zNE hj).symm x)
lemma qc1 [FiniteDimensional K A] (S:Qb K A n) (x:A) :
    x∈jacobson A↔∀ i,S.coord i x=0:=by
  refine ⟨fun hx i=>S.qal i hx,fun h => ?_⟩
  have hm:=S.qaf x;simp only [h,zMz,z0m,zSz,zb0] at hm
  exact hm
def reindex (S:Qb K A n) (τ:Fin n ≃ Fin n):Qb K A n where
  e i:=S.e (τ i)
  e_ne i:=S.e_ne (τ i)
  e_idem i:=S.e_idem (τ i)
  e_orth hij:=S.e_orth fun h=>hij (τ.injective h)
  sum_e:=(Equiv.sum_comp τ S.e).trans S.sum_e
  diag i:=S.diag (τ i)
  off hij:=S.off fun h=>hij (τ.injective h)
structure Qf [FiniteDimensional K A] (S:Qb K A n) (i:Fin n):Type where
  val:K
section Modules
variable [FiniteDimensional K A] (S:Qb K A n)
instance simpGroup (i:Fin n):ZAG (S.Qf i) where
  zero:=⟨0⟩
  add x y:=⟨x.val+y.val⟩
  neg x:=⟨-x.val⟩
  sub x y:=⟨x.val-y.val⟩
  nsmul k x:=⟨k•x.val⟩
  zsmul k x:=⟨k•x.val⟩
  add_assoc a b c:=zCA Qf.mk (zaa a.val b.val c.val)
  zero_add a:=zCA Qf.mk (z0a a.val)
  add_zero a:=zCA Qf.mk (za0 a.val)
  add_comm a b:=zCA Qf.mk (zac a.val b.val)
  neg_add_cancel a:=zCA Qf.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b:=zCA Qf.mk (sub_eq_add_neg a.val b.val)
  nsmul_zero a:=zCA Qf.mk (z0s ℕ a.val)
  nsmul_succ k a:=zCA Qf.mk (succ_nsmul a.val k)
  zsmul_zero' a:=zCA Qf.mk (z0s ℤ a.val)
  zsmul_succ' k a:=zCA Qf.mk (SubNegMonoid.zsmul_succ' k a.val)
  zsmul_neg' k a:=zCA Qf.mk (SubNegMonoid.zsmul_neg' k a.val)
noncomputable instance qgw (i:Fin n):Module A (S.Qf i) where
  smul a x:=⟨S.coord i a*x.val⟩
  one_smul x:=zCA Qf.mk (by rw [map_one,z1m])
  mul_smul a b x:=zCA Qf.mk (by show S.coord i (a*b)*x.val=S.coord i a*(S.coord i b*x.val);rw [zMm,zAs])
  smul_zero a:=zCA Qf.mk (zm0 _)
  smul_add a x y:=zCA Qf.mk (zma _ _ _)
  add_smul a b x:=zCA Qf.mk (by show S.coord i (a+b)*x.val=S.coord i a*x.val+S.coord i b*x.val;rw [zMa,zam])
  zero_smul x:=zCA Qf.mk (by rw [zMz,z0m])
noncomputable instance qgz (i:Fin n):Module K (S.Qf i) :=
  Module.compHom (S.Qf i) (algebraMap K A)
instance simpTower (i:Fin n):IsScalarTower K A (S.Qf i) :=
  ⟨fun c a x=>zCA Qf.mk (by
    show S.coord i (c•a)*x.val=S.coord i (algebraMap K A c)*(S.coord i a*x.val);rw [zAS,zMm,zAs])⟩
instance simpFD (i:Fin n):FiniteDimensional K (S.Qf i) :=
  FiniteDimensional.of_injective
    (
     { toFun:=Qf.val,map_add':=fun _ _ => rfl,
       map_smul':=fun c x=>by
         show S.coord i (algebraMap K A c)*x.val=c*x.val;rw [zHC];rfl }:S.Qf i →ₗ[K] K)
    fun a b h=>by cases a;cases b;exact zCA Qf.mk h
lemma qe2 (i:Fin n):IsSimpleModule A (S.Qf i):=by
  have:Nontrivial (S.Qf i):=⟨⟨1⟩,⟨0⟩,fun h=>z10 (zCA Qf.val h)⟩
  have:Nontrivial (ZSb A (S.Qf i)):=⟨⟨⊥,⊤,fun hbt=>z10 (zCA Qf.val
    ((zMb A).mp (hbt.symm ▸ (zMT:(⟨1⟩:S.Qf i) ∈ ⊤))))⟩⟩
  have:IsSimpleOrder (ZSb A (S.Qf i)):=⟨fun N=>by
  by_cases hN:N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨⟨v⟩,hvN,hv0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN
    have hv:v≠0:=fun h=>hv0 (zCA Qf.mk h);rw [zet];rintro ⟨w⟩ _
    have:algebraMap K A (w*v⁻¹)•(⟨v⟩:S.Qf i)=⟨w⟩:=zCA Qf.mk (by
      show S.coord i (algebraMap K A (w*v⁻¹))*v=w;rw [zHC];exact inv_mul_cancel_right₀ hv w)
    rw [← this];exact N.smul_mem _ hvN⟩
  exact ⟨⟩
lemma qfz {i j:Fin n} (h:ZNe (S.Qf i ≃ₗ[A] S.Qf j)):i=j:=by
  classical
  obtain ⟨φ⟩:=h
  by_contra hij
  have h1:S.e i•(⟨1⟩:S.Qf i)=⟨1⟩:=zCA Qf.mk (by
    show S.coord i (S.e i)*1=1;rw [S.qaj,if_pos rfl,zm1])
  have h2:S.e i • φ ⟨1⟩=0:=zCA Qf.mk (by
    show S.coord j (S.e i)*(φ ⟨1⟩).val=0;rw [S.qaj,if_neg hij,z0m])
  have h3 : φ ⟨1⟩=0:=by rw [← h1,zMs,h2]
  exact z10 (zCA Qf.val (φ.injective (h3.trans (zMz φ).symm)))
lemma qax {M:Type} [ZAG M] [Module A M] {y:M}
    (hyJ:∀ r∈jacobson A,r•y=0) {i:Fin n} (hyi:S.e i•y≠0) :
    ∃ f:S.Qf i →ₗ[A] M,Injective f∧f ⟨1⟩=S.e i•y:=by
  let z:=S.e i•y
  have hzJ:∀ r∈jacobson A,r•z=0:=fun r hr =>
    hyJ (r*S.e i) (zMR _ _ hr) |> fun h=>by rwa [mul_smul] at h
  have hze:∀ j:Fin n,S.e j•z=if j=i then z else 0:=by
    classical
    intro j;split_ifs with h
    · subst h;show S.e j•(S.e j•y)=S.e j•y;rw [← mul_smul,S.e_idem]
    · show S.e j•(S.e i•y)=0;rw [← mul_smul,S.e_orth h,z0s]
  let f:S.Qf i →ₗ[A] M :=
    { toFun:=fun v=>algebraMap K A v.val•z
      map_add':=fun u v=>by
                                show algebraMap K A (u.val+v.val)•z = _;rw [zMa,zas]
      map_smul':=fun a v=>by
        classical
        show algebraMap K A (S.coord i a*v.val)•z=a•(algebraMap K A v.val•z)
        have haz:a•z=algebraMap K A (S.coord i a)•z:=by
          have h0:=hzJ _ (S.qaf a);rw [sub_smul,zSZ,zSm] at h0
          rw [h0,zF1 i]
          · rw [mul_smul,hze i,if_pos rfl]
          · intro j _ hji;rw [mul_smul,hze j,if_neg hji,zs0]
          · intro h;exact absurd (zMU i) h
        change algebraMap K A (S.coord i a * _)•z=a•(algebraMap K A _ • z)
        rw [zMm,mul_smul,← mul_smul,zAC,mul_smul,← haz,← mul_smul,zAC,mul_smul] }
  refine ⟨f,fun u v huv => ?_,by show algebraMap K A 1•z=z;rw [map_one,one_smul]⟩
  by_contra hne
  have hd:u.val-v.val≠0:=fun h=>hne (by cases u;cases v;exact zCA Qf.mk (sub_eq_zero.mp h))
  have h0:algebraMap K A (u.val-v.val)•z=0:=by rw [zM3,sub_smul];exact sub_eq_zero.mpr huv
  apply hyi
  have:=zCA (algebraMap K A (u.val-v.val)⁻¹ • ·) h0
  rwa [zs0,← mul_smul,← zMm,zIC hd,map_one,one_smul] at this
lemma qe6 (S:Qb K A n):ZHN A n:=by
  refine ⟨S.Qf,inferInstance,inferInstance,S.qe2,fun _ _ => S.qfz,
    fun M _ _ hM => ?_⟩
  have:Nontrivial M:=IsSimpleModule.nontrivial A M
  obtain ⟨x,hx⟩:=exists_ne (0:M)
  obtain ⟨y,_,hy0,hyJ⟩:=qas (K:=K) (A:=A) hx
  have hex:∃ i:Fin n,S.e i•y≠0:=by
    by_contra h;push Not at h
    exact hy0 (by rw [← one_smul A y,← S.sum_e,zSm];simp [h])
  obtain ⟨i,hi⟩:=hex
  obtain ⟨f,hfinj,hf1⟩:=S.qax hyJ hi
  have vaj:Surjective f:=by
    rw [← zRT]
    exact (eq_bot_or_eq_top (f.range)).resolve_left fun hb =>
      hi ((zMb A).mp (hb ▸ ⟨⟨1⟩,hf1⟩))
  exact ⟨i,⟨(zLB f ⟨hfinj,vaj⟩).symm⟩⟩
def Qo (i:Fin n) (M:Type) [ZAG M] [Module A M] :
    @Submodule K M _ _ (Module.compHom M (algebraMap K A)) :=
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  { carrier:={ z:M | S.e i•z=z }
    add_mem':=fun {a b} ha hb=>by show S.e i•(a+b)=a+b;rw [zsa,ha,hb]
    zero_mem':=zs0 (S.e i)
    smul_mem':=fun c {a} ha=>by
      show S.e i•(algebraMap K A c•a)=algebraMap K A c•a;rw [← mul_smul,← zAC,mul_smul,ha] }
noncomputable def mult (i:Fin n) (M:Type) [ZAG M] [Module A M]:ℕ :=
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  finrank K (S.Qo i M)
abbrev Qi (_ : Qb K A n) (M:Type) [ZAG M] [Module A M]:Prop :=
  @Module.Finite K M _ _ (Module.compHom M (algebraMap K A))
noncomputable def qea (_ : Qb K A n) (M:Type) [ZAG M] [Module A M]:ℕ :=
  @Module.finrank K M _ _ (Module.compHom M (algebraMap K A))
omit [FiniteDimensional K A] in
lemma qa8 (S:Qb K A n) (M:Type) [ZAG M] [Module A M] (hM:S.Qi M) :
    S.qea M=∑ i:Fin n,S.mult i M:=by
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  have:FiniteDimensional K M:=hM
  let eqv:M ≃ₗ[K] (∀ i:Fin n,S.Qo i M) :=
    { toFun:=fun z i=>⟨S.e i•z,by show S.e i•(S.e i•z) = _;rw [← mul_smul,S.e_idem]⟩
      invFun:=fun g=>∑ i:Fin n,(g i).1
      map_add':=fun a b=>funext fun i=>zSE (zsa _ a b)
      map_smul':=fun c a=>funext fun i=>zSE (by
        show S.e i•(algebraMap K A c•a)=algebraMap K A c•(S.e i•a);rw [← mul_smul,← zAC,mul_smul])
      left_inv:=fun z=>by change (∑ i,S.e i•z)=z;rw [← zSm,S.sum_e,one_smul]
      right_inv:=fun g=>funext fun i=>zSE (by
        show S.e i•(∑ j,(g j).1)=(g i).1;rw [zSs,zF1 i]
        · exact (g i).2
        · intro j _ hji
          rw [← show S.e j•(g j).1=(g j).1 from (g j).2,zss,
            show S.e i*S.e j=0 from S.e_orth hji.symm,z0s]
        · intro h;exact absurd (zMU i) h) }
  exact (zLF eqv).trans (Module.finrank_pi_fintype K)
omit [FiniteDimensional K A] in
lemma qw (M:Type) [ZAG M] [Module A M] (hM:S.Qi M) :
    ZSg M↔∀ i,S.mult i M=0:=by
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  have:FiniteDimensional K M:=hM
  have h1:ZSg M↔S.qea M=0 :=
    ⟨fun _ => zFS,
     fun h=>Module.finrank_zero_iff.mp h⟩
  rw [h1,S.qa8 M hM,Finset.sum_eq_zero_iff];exact ⟨fun h i=>h i (zMU i),fun h i _ => h i⟩
omit [FiniteDimensional K A] in
lemma qb1 (S:Qb K A n) {M N:Type} [ZAG M] [Module A M] [ZAG N] [Module A N]
    (φ : M ≃ₗ[A] N) (i:Fin n):S.mult i M=S.mult i N:=by
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  let _ : Module K N:=Module.compHom N (algebraMap K A)
  exact zLF
    { toFun:=fun x=>⟨φ x.1,by show S.e i • φ x.1 = φ x.1;rw [← zMs,x.2]⟩
      invFun := fun y => ⟨φ.symm y.1, by show S.e i • φ.symm y.1 = _; rw [← zMs, y.2]⟩
      map_add':=fun a b=>zSE (zMa φ a.1 b.1)
      map_smul':=fun c a=>zSE (zMs φ (algebraMap K A c) a.1)
      left_inv:=fun x=>zSE (φ.symm_apply_apply x.1)
      right_inv:=fun y=>zSE (φ.apply_symm_apply y.1) }
omit [FiniteDimensional K A] in
lemma qcd (S:Qb K A n) {M1 M2 M3:Type} [ZAG M1] [Module A M1]
    [ZAG M2] [Module A M2] [ZAG M3] [Module A M3]
    (h2:S.Qi M2) (ι : M1 →ₗ[A] M2) (π : M2 →ₗ[A] M3)
    (hι : Injective ι) (hπ : Surjective π)
    (hex:LinearMap.ker π = LinearMap.range ι) (i:Fin n) :
    S.mult i M2=S.mult i M1+S.mult i M3:=by
  let _ : Module K M1:=Module.compHom M1 (algebraMap K A)
  let _ : Module K M2:=Module.compHom M2 (algebraMap K A)
  let _ : Module K M3:=Module.compHom M3 (algebraMap K A)
  have:FiniteDimensional K M2:=h2
  let ιP:S.Qo i M1 →ₗ[K] S.Qo i M2 :=
    { toFun:=fun x=>⟨ι x.1,by show S.e i • ι x.1 = ι x.1;rw [← zMs,x.2]⟩
      map_add':=fun a b=>zSE (zMa ι a.1 b.1)
      map_smul':=fun c a=>zSE (zMs ι (algebraMap K A c) a.1) }
  let πP:S.Qo i M2 →ₗ[K] S.Qo i M3 :=
    { toFun:=fun x=>⟨π x.1,by show S.e i • π x.1 = π x.1;rw [← zMs,x.2]⟩
      map_add':=fun a b=>zSE (zMa π a.1 b.1)
      map_smul':=fun c a=>zSE (zMs π (algebraMap K A c) a.1) }
  have hιP:Injective ιP:=fun a b h=>zSE (hι (zCA Subtype.val h))
  have hπP:Surjective πP:=fun z=>by
    obtain ⟨y,hy⟩:=hπ z.1
    exact ⟨⟨S.e i•y,by show S.e i•(S.e i•y) = _;rw [← mul_smul,S.e_idem]⟩,
      zSE (by show π (S.e i•y)=z.1;rw [zMs,hy,z.2])⟩
  have vas:LinearMap.ker πP=LinearMap.range ιP:=by
    ext y;refine ⟨fun hy => ?_,fun ⟨x,hx⟩=>zSE (by
      rw [← hx];exact LinearMap.mem_ker.mp (hex ▸ ⟨x.1,rfl⟩))⟩
    obtain ⟨x,hx⟩:=(SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (zCA Subtype.val hy)
    refine ⟨⟨S.e i•x,by show S.e i•(S.e i•x) = _;rw [← mul_smul,S.e_idem]⟩,
      zSE (by show ι (S.e i•x)=y.1;rw [zMs,hx,y.2])⟩
  have:FiniteDimensional K (S.Qo i M1):=FiniteDimensional.of_injective ιP hιP
  have hrk:=zRK πP
  rw [LinearMap.range_eq_top.mpr hπP,finrank_top,vas,
    LinearMap.finrank_range_of_inj hιP,zac] at hrk
  exact hrk.symm
omit [FiniteDimensional K A] in
lemma qf3 (S:Qb K A n) {r:ℕ} (M:Fin r → Type) [∀ a,ZAG (M a)] [∀ a,Module A (M a)]
    (hM:∀ a,S.Qi (M a)) (i:Fin n) :
    S.mult i (∀ a,M a)=∑ a:Fin r,S.mult i (M a):=by
  let _ : ∀ a,Module K (M a):=fun a=>Module.compHom (M a) (algebraMap K A)
  let _ : Module K (∀ a,M a):=Module.compHom (∀ a,M a) (algebraMap K A)
  have:∀ a,FiniteDimensional K (M a):=hM
  let eqv:S.Qo i (∀ a,M a) ≃ₗ[K] (∀ a:Fin r,S.Qo i (M a)) :=
    { toFun:=fun f a=>⟨f.1 a,zCf f.2 a⟩
      invFun:=fun g=>⟨fun a=>(g a).1,funext fun a=>(g a).2⟩
      map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl
      left_inv:=fun _ => rfl,right_inv:=fun _ => rfl }
  exact (zLF eqv).trans (Module.finrank_pi_fintype K)
lemma qbh (i j:Fin n) [Decidable (i=j)] :
    S.mult i (S.Qf j)=if i=j then 1 else 0:=by
  let _ : Module K (S.Qf j):=Module.compHom (S.Qf j) (algebraMap K A)
  split_ifs with h
  · subst h
    let eqv:K ≃ₗ[K] S.Qo i (S.Qf i) :=
      { toFun:=fun c=>⟨⟨c⟩,zCA Qf.mk (by
          show S.coord i (S.e i)*c=c;rw [S.qaj,if_pos rfl,z1m])⟩
        invFun:=fun x=>x.1.val
        map_add':=fun _ _ => rfl
        map_smul':=fun c d=>zSE (zCA Qf.mk (by
          show c*d=S.coord i (algebraMap K A c)*d;rw [zHC];rfl))
        left_inv:=fun _ => rfl,right_inv:=fun _ => rfl }
    exact eqv.finrank_eq.symm.trans (Module.finrank_self K)
  · have:ZSg (S.Qo i (S.Qf j)):=⟨fun a b=>zSE (by
      have ha:a.1=0:=by
        rw [← a.2];exact zCA Qf.mk (by
          show S.coord j (S.e i)*a.1.val=0;rw [S.qaj,if_neg h,z0m])
      have hb:b.1=0:=by
        rw [← b.2];exact zCA Qf.mk (by
          show S.coord j (S.e i)*b.1.val=0;rw [S.qaj,if_neg h,z0m])
      rw [ha,hb])⟩
    exact zFS
omit [FiniteDimensional K A] in
lemma qf (S:Qb K A n) {M N:Type} [ZAG M] [Module A M]
    [ZAG N] [Module A N] (f:M →ₗ[A] N) (hf:Injective f) (hN:S.Qi N) :
    S.Qi M:=by
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  let _ : Module K N:=Module.compHom N (algebraMap K A)
  have:FiniteDimensional K N:=hN
  exact FiniteDimensional.of_injective
    (
     { toFun:=f,map_add':=zMa f,
       map_smul':=fun c x=>zMs f (algebraMap K A c) x }:M →ₗ[K] N) hf
omit [FiniteDimensional K A] in
lemma qh (S:Qb K A n) {M N:Type} [ZAG M] [Module A M]
    [ZAG N] [Module A N] (f:M →ₗ[A] N) (hf:Surjective f) (hM:S.Qi M) :
    S.Qi N:=by
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  let _ : Module K N:=Module.compHom N (algebraMap K A)
  have:FiniteDimensional K M:=hM
  exact Module.Finite.of_surjective
    (
     { toFun:=f,map_add':=zMa f,
       map_smul':=fun c x=>zMs f (algebraMap K A c) x }:M →ₗ[K] N) hf
omit [FiniteDimensional K A] in
lemma qbx (S:Qb K A n) {r:ℕ} (M:Fin r → Type) [∀ a,ZAG (M a)] [∀ a,Module A (M a)]
    (hM:∀ a,S.Qi (M a)):S.Qi (∀ a,M a):=by
  let _ : ∀ a,Module K (M a):=fun a=>Module.compHom (M a) (algebraMap K A)
  have:∀ a,FiniteDimensional K (M a):=hM
  exact (inferInstance:Module.Finite K (∀ a,M a))
lemma qak (i:Fin n):S.Qi (S.Qf i):=S.simpFD i
lemma qbb (P:∀ (M:Type) [ZAG M] [Module A M],Prop)
    (vdn:∀ (M:Type) [ZAG M] [Module A M],ZSg M → P M)
    (hses:∀ {M1 M2 M3:Type} [ZAG M1] [Module A M1]
      [ZAG M2] [Module A M2] [ZAG M3] [Module A M3],
      S.Qi M1 → S.Qi M2 → S.Qi M3 →
      ∀ (ι : M1 →ₗ[A] M2) (π : M2 →ₗ[A] M3),
        Injective ι → Surjective π → LinearMap.ker π = LinearMap.range ι →
        P M1 → P M3 → P M2)
    {M:Type} [ZAG M] [Module A M] (hM:S.Qi M)
    (vb2:∀ i:Fin n,S.mult i M≠0 → P (S.Qf i)):P M:=by
  suffices h:∀ d:ℕ,∀ (X:Type) [ZAG X] [Module A X],
      S.Qi X → S.qea X=d →
      (∀ i,S.mult i X≠0 → P (S.Qf i)) → P X from h _ M hM rfl vb2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro X _ _ hX hdim hXs
    by_cases van:ZSg X
    · exact vdn X van
    have ⟨x,hx⟩:∃ x:X,x≠0:=by
      by_contra vap;push Not at vap
      exact van ⟨fun a b=>by rw [vap a,vap b]⟩
    obtain ⟨y,_,hy0,hyJ⟩:=qas (K:=K) (A:=A) hx
    have ⟨i,hi⟩:∃ i:Fin n,S.e i•y≠0:=by
      by_contra h;push Not at h
      exact hy0 (by rw [← one_smul A y,← S.sum_e,zSm];simp [h])
    obtain ⟨f,hfinj,_⟩:=S.qax hyJ hi
    let Q:=X⧸f.range
    have hQ:S.Qi Q:=S.qh (Submodule.mkQ _) (zMS _) hX
    have vez:∀ j,S.mult j X=S.mult j (S.Qf i)+S.mult j Q:=fun j =>
      S.qcd hX f (Submodule.mkQ _) hfinj (zMS _)
        (zKM _) j
    have hmi:S.mult i X≠0:=by
      classical
      rw [vez i,S.qbh,if_pos rfl];omega
    have hlt:S.qea Q < d:=by
      classical
      rw [← hdim,S.qa8 X hX,S.qa8 Q hQ];simp_rw [vez];rw [zSD]
      have veg:0 < ∑ j:Fin n,S.mult j (S.Qf i):=by
        rw [zF1 i (fun j _ hji=>by rw [S.qbh,if_neg hji])
          (fun h=>absurd (zMU i) h),S.qbh,if_pos rfl];omega
      omega
    exact hses (S.qak i) hX hQ f (Submodule.mkQ _) hfinj (zMS _)
      (zKM _) (hXs i hmi)
      (ih _ hlt Q hQ rfl fun j hj=>hXs j (by rw [vez j];omega))
def Qe (s i:Fin n):ZSb K A where
  carrier:={ x:A | S.e s*x=x∧x*S.e i=x }
  add_mem':=fun {a b} ha hb=>⟨by rw [zma,ha.1,hb.1],by rw [zam,ha.2,hb.2]⟩
  zero_mem':=⟨zm0 _,z0m _⟩
  smul_mem':=fun c {a} ha =>
    ⟨by rw [zSC,ha.1],by rw [zMA,ha.2]⟩
def Qh (i:Fin n):ZSb A A where
  carrier:={ x:A | x*S.e i=x }
  add_mem':=fun {a b} ha hb=>by show (a+b)*S.e i=a+b;rw [zam,ha,hb]
  zero_mem':=z0m _
  smul_mem':=fun r {a} ha=>by show (r*a)*S.e i=r*a;rw [zAs,ha]
instance qgn (i:Fin n):Projective A (S.Qh i) :=
  zPS (S.Qh i).subtype
    { toFun:=fun x=>⟨x*S.e i,by show x*S.e i*S.e i = _;rw [zAs,S.e_idem]⟩
      map_add':=fun a b=>zSE (zam a b _)
      map_smul':=fun r a=>zSE (zAs r a _) }
    (zLE fun x=>zSE x.2)
lemma q7 (i:Fin n):S.Qi (S.Qh i) :=
  S.qf (S.Qh i).subtype zVI
    (by convert (inferInstance:FiniteDimensional K A);ext c x;exact (zAS c x).symm)
lemma qbc:S.Qi A:=by
  convert (inferInstance:FiniteDimensional K A)
  ext c x;exact (zAS c x).symm
omit [FiniteDimensional K A] in
lemma qfe (s i:Fin n):S.mult s (S.Qh i)=finrank K (S.Qe s i):=by
  let _ : Module K (S.Qh i):=Module.compHom (S.Qh i) (algebraMap K A)
  exact zLF
    { toFun:=fun x=>⟨x.1.1,zCA Subtype.val x.2,x.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, zSE y.2.1⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun c x=>zSE (zAS c x.1.1).symm
      left_inv:=fun _ => rfl,right_inv:=fun _ => rfl }
def qaa:A ≃ₗ[A] (∀ i:Fin n,S.Qh i) where
  toFun x i:=⟨x*S.e i,by show x*S.e i*S.e i = _;rw [zAs,S.e_idem]⟩
  invFun g:=∑ i:Fin n,(g i).1
  map_add' a b:=funext fun i=>zSE (zam a b _)
  map_smul' r a:=funext fun i=>zSE (zAs r a _)
  left_inv x:=by show (∑ i,x*S.e i)=x;rw [← zFm,S.sum_e,zm1]
  right_inv g:=funext fun i=>zSE (by
    show (∑ j,(g j).1)*S.e i=(g i).1;rw [zFs,zF1 i]
    · exact (g i).2
    · intro j _ hji;rw [← (g j).2,zAs,S.e_orth hji,zm0]
    · intro h;exact absurd (zMU i) h)
noncomputable def qey (i:Fin n):S.Qh i →ₗ[A] S.Qf i where
  toFun x:=⟨S.coord i x.1⟩
  map_add' a b:=zCA Qf.mk (zMa (S.coord i) a.1 b.1)
  map_smul' r a:=zCA Qf.mk (zMm (S.coord i) r a.1)
lemma qf2 (i:Fin n):Surjective (S.qey i):=fun ⟨c⟩ =>
  ⟨⟨algebraMap K A c*S.e i,by show _ * S.e i = _;rw [zAs,S.e_idem]⟩,
    zCA Qf.mk (by
      classical
      show S.coord i (algebraMap K A c*S.e i)=c;rw [zMm,zHC,S.qaj,if_pos rfl,zm1];rfl)⟩
lemma qeo (i:Fin n) :
    LinearMap.ker (S.qey i)=jacobson A•(⊤ : ZSb A (S.Qh i)):=by
  classical
  refine le_antisymm (fun x hx => ?_) (Submodule.smul_le.mpr fun r hr y _ => ?_)
  · have hc0:S.coord i x.1=0:=zCA Qf.val hx
    have hxJ:x.1∈jacobson A:=(S.qc1 x.1).mpr fun j=>by
      by_cases hji:j=i
      · subst hji;exact hc0
      · rw [← x.2,zMm,S.qaj,if_neg (Ne.symm hji),zm0]
    have veu:x=x.1•⟨S.e i,S.e_idem i⟩:=zSE x.2.symm;rw [veu];exact zMM hxJ zMT
  · exact zCA Qf.mk (by
      show S.coord i (r*y.1)=0;rw [zMm,S.qal i hr,z0m])
abbrev Qr (_ : Qb K A n) (M:Type) [ZAG M] [Module A M]:Type :=
  M⧸(jacobson A•(⊤ : ZSb A M))
noncomputable def qad (i:Fin n) (M:Type) [ZAG M] [Module A M]:ℕ :=
  S.mult i (S.Qr M)
abbrev Qz (M:Type) [ZAG M] [Module A M]:Type :=
  ∀ i:Fin n,Fin (S.qad i M) → S.Qh i
instance coverProj (M:Type) [ZAG M] [Module A M]:Projective A (S.Qz M) :=
  @qbo A (Fin n) _ _ _ _ _ fun i =>
    @qbo A (Fin (S.qad i M)) _ _ _ _ _ fun _ => inferInstance
lemma qd3 (M:Type) [ZAG M] [Module A M]:S.Qi (S.Qz M) :=
  S.qbx _ fun i=>S.qbx _ fun _ => S.q7 i
noncomputable def qah (M:Type) [ZAG M] [Module A M] (hM:S.Qi M) :
    S.Qz M →ₗ[A] M:=by
  let _ : Module K (S.Qr M):=Module.compHom (S.Qr M) (algebraMap K A)
  have:FiniteDimensional K (S.Qr M) :=
    S.qh (Submodule.mkQ _) (zMS _) hM
  let b:∀ i:Fin n,Basis (Fin (S.qad i M)) K (S.Qo i (S.Qr M)) :=
    fun i=>Module.finBasis K (S.Qo i (S.Qr M))
  let lift:∀ (i:Fin n) (t:Fin (S.qad i M)),M:=fun i t =>
    S.e i•zCh (zMS _ (b i t).1)
  exact
    { toFun:=fun g=>∑ i:Fin n,∑ t:Fin (S.qad i M),(g i t).1•lift i t
      map_add':=fun g1 g2=>by simp [add_smul,Finset.sum_add_distrib]
      map_smul':=fun r g=>by simp [Finset.smul_sum,mul_smul] }
lemma q9 {M:Type} [ZAG M] [Module A M] (hM:S.Qi M) :
    Surjective (S.qah M hM) ∧
      LinearMap.ker (S.qah M hM) ≤ jacobson A•(⊤ : ZSb A (S.Qz M)):=by
  let J:=jacobson A
  let JM:ZSb A M:=J • ⊤
  let _ : Module K (S.Qr M):=Module.compHom (S.Qr M) (algebraMap K A)
  have hTM:FiniteDimensional K (S.Qr M) :=
    S.qh JM.mkQ (zMS _) hM
  let b:∀ i:Fin n,Basis (Fin (S.qad i M)) K (S.Qo i (S.Qr M)) :=
    fun i=>Module.finBasis K (S.Qo i (S.Qr M))
  let lift:∀ i t,M:=fun i t =>
    S.e i•zCh (zMS JM (b i t).1)
  have vfc:∀ i t,JM.mkQ (lift i t)=(b i t).1:=fun i t=>by
    simp only [lift,zMs,zCS (zMS JM (b i t).1)];exact (b i t).2
  have vc8:Surjective (JM.mkQ.comp (S.qah M hM)):=fun q=>by
    have hq:q=∑ i:Fin n,S.e i•q:=by rw [← zSm,S.sum_e,one_smul]
    let qi:∀ i,S.Qo i (S.Qr M):=fun i =>
      ⟨S.e i•q,by show S.e i•(S.e i•q) = _;rw [← mul_smul,S.e_idem]⟩
    let c:∀ i,Fin (S.qad i M) → K:=fun i t=>(b i).repr (qi i) t
    let g:S.Qz M:=fun i t =>
      ⟨algebraMap K A (c i t)*S.e i,by show _ * S.e i = _;rw [zAs,S.e_idem]⟩
    refine ⟨g,?_⟩
    change JM.mkQ (∑ i,∑ t,(algebraMap K A (c i t)*S.e i)•lift i t)=q
    simp only [map_sum,mul_smul,zMs,vfc]
    conv_rhs=>rw [hq]
    refine zFC rfl fun i _ => ?_
    have vbe:=(b i).sum_repr (qi i)
    have vda:=zCA Subtype.val vbe
    have vgu:(∑ t,(b i).repr (qi i) t•b i t).1 =
        ∑ t,algebraMap K A (c i t)•(b i t).1 :=
      Submodule.coe_sum (S.Qo i (S.Qr M)) _ _
    change (∑ x,algebraMap K A (c i x)•(S.e i•(b i x).1))=(qi i).1;rw [← vda,vgu]
    refine zFC rfl fun t _ => ?_
    have hb2:S.e i•(b i t).1=(b i t).1:=(b i t).2;rw [hb2]
  have vaj:Surjective (S.qah M hM):=by
    let R:=LinearMap.range (S.qah M hM)
    have hsup:∀ x:M,∃ y∈R,x-y∈JM:=fun x=>by
      obtain ⟨g,hg⟩:=vc8 (JM.mkQ x)
      exact ⟨S.qah M hM g,⟨g,rfl⟩,
        (zS0 JM).mp (by
          change JM.mkQ (x-S.qah M hM g)=0;rw [zM3,zSZ];exact hg.symm)⟩
    have hJQ:J•(⊤ : ZSb A (M⧸R)) = ⊤ := eq_top_iff.mpr fun q _=>by
      obtain ⟨x,rfl⟩:=zMS R q
      obtain ⟨y,hyR,hxy⟩:=hsup x
      have hqeq:R.mkQ x=R.mkQ (x-y):=by rw [zM3,show R.mkQ y=0 from (zS0 R).mpr hyR,zb0]
      rw [hqeq]
      exact Submodule.smul_induction_on hxy
        (fun r hr z _=>by rw [zMs];exact zMM hr zMT)
        (fun u v hu hv=>by rw [zMa];exact zAM _ hu hv)
    have van:ZSg (M⧸R):=q3 (K:=K) hJQ
    intro x;exact (zS0 R).mp (zEl (R.mkQ x) 0)
  refine ⟨vaj,fun g hg => ?_⟩
  classical
  have vd8:∀ i (t:Fin (S.qad i M)),S.coord i (g i t).1=0:=by
    have h0:JM.mkQ (S.qah M hM g)=0:=by rw [LinearMap.mem_ker.mp hg,zMz]
    change JM.mkQ (∑ i,∑ t,(g i t).1•lift i t)=0 at h0;rw [map_sum] at h0
    have vcv:∀ i (t:Fin (S.qad i M)),
        JM.mkQ ((g i t).1•lift i t) =
          algebraMap K A (S.coord i (g i t).1)•(b i t).1:=fun i t=>by
      rw [zMs,vfc]
      have hJ0:∀ r∈J,r•(b i t).1=0:=fun r hr=>by
        obtain ⟨z,hz⟩:=zMS JM (b i t).1;rw [← hz,← zMs]
        exact (zS0 JM).mpr (zMM hr zMT)
      have van:=hJ0 _ (S.qaf (g i t).1);rw [sub_smul,zSZ,zSm] at van
      rw [van,zF1 i]
      · rw [mul_smul,show S.e i•(b i t).1=(b i t).1 from (b i t).2]
      · intro j _ hji
        rw [mul_smul,← show S.e i•(b i t).1=(b i t).1 from (b i t).2,
          zss (S.e j) (S.e i),show S.e j*S.e i=0 from S.e_orth hji,z0s,zs0]
      · intro h;exact absurd (zMU i) h
    intro i
    have hi:S.e i•JM.mkQ (∑ j,∑ t,(g j t).1•lift j t)=0:=by rw [map_sum];exact (zCA (S.e i • ·) h0).trans (zs0 _)
    simp only [map_sum,vcv,zSs] at hi;rw [zF1 i] at hi
    · have hci:∑ t,S.coord i (g i t).1•b i t=0:=zSE (by
        rw [AddSubmonoidClass.coe_finsetSum]
        refine (zFC rfl fun t _ => ?_).trans hi
        show algebraMap K A (S.coord i (g i t).1)•(b i t).1 =
          S.e i•(algebraMap K A (S.coord i (g i t).1)•(b i t).1)
        rw [← mul_smul,← zAC,mul_smul,
          show S.e i•(b i t).1=(b i t).1 from (b i t).2])
      exact fun t=>Fintype.linearIndependent_iff.mp (b i).linearIndependent _ hci t
    · intro j _ hji
      refine zFZ fun t _ => ?_
      rw [← mul_smul,← zAC,mul_smul,
        ← show S.e j•(b j t).1=(b j t).1 from (b j t).2,
        ← mul_smul (S.e i) (S.e j),show S.e i*S.e j=0 from S.e_orth hji.symm,z0s,zs0]
    · intro h;exact absurd (zMU i) h
  have vai:∀ i t,(g i t).1∈J:=fun i t =>
    (S.qc1 _).mpr fun j=>by
      by_cases hji:j=i
      · subst hji;exact vd8 j t
      · rw [← (g i t).2,zMm,S.qaj,if_neg (Ne.symm hji),zm0]
  have hgeq:g=∑ i:Fin n,∑ t:Fin (S.qad i M),
      (g i t).1•(fun i' t' =>
        if h:i'=i then if h ▸ t'=t then ⟨S.e i',S.e_idem i'⟩ else 0 else 0):=by
    ext i' t'
    have vda:∀ {α:Type} (s:Finset α) (F : α → S.Qz M),
        ((∑ a∈s,F a) i' t').1=∑ a∈s,(F a i' t').1:=fun s F =>
      Finset.induction_on s rfl fun a s ha ih=>by
        rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA (_ + ·) ih
    rw [vda,zF1 i']
    · rw [vda,zF1 t']
      · simp;exact ((g i' t').2).symm
      · intro t _ htt';simp [Ne.symm htt']
      · intro h;exact absurd (zMU t') h
    · intro i _ hii';rw [vda];refine zFZ fun t _ => ?_
      have:i'≠i:=Ne.symm hii';simp [this]
    · intro h;exact absurd (zMU i') h
  rw [hgeq]
  exact zUM _ fun i _ => zUM _ fun t _ =>
    zMM (vai i t) zMT
noncomputable def qdo (P:Type) [ZAG P] [Module A P]
    [Projective A P] (hP:S.Qi P):S.Qz P ≃ₗ[A] P:=by
  obtain ⟨vaj,vas⟩:=S.q9 hP
  have vdf:Bijective (S.qah P hP):=by
    obtain ⟨σ,hσ⟩:=Module.projective_lifting_property (S.qah P hP) LinearMap.id vaj
    exact ⟨fun x y hxy=>by
    rw [← zSZ]
    let Ksub:=LinearMap.ker (S.qah P hP)
    let πK:S.Qz P →ₗ[A] Ksub :=
      { toFun:=fun g=>⟨g - σ (S.qah P hP g),by
          rw [zMK,zM3]
          have:=zCA (fun k=>k (S.qah P hP g)) hσ
          simp only [LinearMap.coe_comp,Function.comp_apply,zIA] at this;rw [this,zsf]⟩
        map_add':=fun a b=>zSE (by simp;abel)
        map_smul':=fun r a=>zSE (by show r•a - σ (S.qah P hP (r•a))=r•(a - σ (S.qah P hP a));rw [zMs,zMs,smul_sub]) }
    have hπK:∀ z:Ksub,πK z.1=z:=fun z=>zSE (by
      show z.1 - σ (S.qah P hP z.1)=z.1;rw [LinearMap.mem_ker.mp z.2,zMz,zb0])
    have hJK:jacobson A•(⊤ : ZSb A Ksub) = ⊤ := eq_top_iff.mpr fun z _=>by
      rw [← hπK z]
      exact Submodule.smul_induction_on (vas z.2)
        (fun r hr w _=>by rw [zMs];exact zMM hr zMT)
        (fun u v hu hv=>by rw [zMa];exact zAM _ hu hv)
    have van:ZSg Ksub:=q3 (K:=K) hJK
    have vai:x-y∈Ksub:=by rw [zMK,zM3,hxy,zsf]
    exact zCA Subtype.val (zEl (⟨x-y,vai⟩:Ksub) 0),vaj⟩
  exact zLB (S.qah P hP) vdf
lemma qdm (i j:Fin n) [Decidable (i=j)] :
    S.qad i (S.Qh j)=if i=j then 1 else 0:=by
  have heqv:S.Qr (S.Qh j) ≃ₗ[A] S.Qf j :=
    (Submodule.quotEquivOfEq _ _ (S.qeo j).symm).trans
      ((S.qey j).quotKerEquivOfSurjective (S.qf2 j))
  exact (S.qb1 heqv i).trans (S.qbh i j)
lemma qfy {i j:Fin n} (h:ZNe (S.Qh i ≃ₗ[A] S.Qh j)):i=j:=by
  classical
  obtain ⟨φ⟩:=h
  have heq:S.qad i (S.Qh i)=S.qad i (S.Qh j) :=
    S.qb1 (Submodule.Quotient.equiv _ _ φ (by
      ext x;simp only [Submodule.mem_map]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact Submodule.smul_induction_on hy
          (fun r hr z _=>by rw [zMs];exact zMM hr zMT)
          (fun u v hu hv=>by rw [zMa];exact zAM _ hu hv)
      · intro hx
        refine ⟨φ.symm x,?_,φ.apply_symm_apply x⟩
        exact Submodule.smul_induction_on hx
          (fun r hr z _=>by rw [zMs];exact zMM hr zMT)
          (fun u v hu hv=>by rw [zMa];exact zAM _ hu hv))) i
  rw [S.qdm,if_pos rfl,S.qdm] at heq
  by_contra hij;rw [if_neg hij] at heq;exact z10 heq
lemma qfd (i:Fin n) :
    Nontrivial (S.Qh i) ∧
      ∀ (X Y:Type) [ZAG X] [Module A X] [ZAG Y] [Module A Y],
        ZNe (S.Qh i ≃ₗ[A] X × Y) → ZSg X∨ZSg Y:=by
  refine ⟨⟨⟨S.e i,S.e_idem i⟩,0,fun h=>S.e_ne i (zCA Subtype.val h)⟩,
    fun X Y _ _ _ _ ⟨φ⟩ => ?_⟩
  have vbf:∀ (U V:Type) [ZAG U] [Module A U] [ZAG V] [Module A V],
      ZNe (S.Qr (U × V) ≃ₗ[A] S.Qr U × S.Qr V):=fun U V _ _ _ _=>by
    let q:U × V →ₗ[A] S.Qr U × S.Qr V:=(Submodule.mkQ _).prodMap (Submodule.mkQ _)
    have hqs:Surjective q:=fun ⟨a,b⟩=>by
      obtain ⟨u,rfl⟩:=zMS _ a
      obtain ⟨v,rfl⟩:=zMS _ b;exact ⟨(u,v),rfl⟩
    have hqk:q.ker=jacobson A • ⊤:=by
      refine le_antisymm (fun ⟨u,v⟩ h => ?_) (Submodule.smul_le.mpr fun r hr ⟨u,v⟩ _ =>
        Prod.ext ((zS0 _).mpr (zMM hr zMT))
          ((zS0 _).mpr (zMM hr zMT)))
      have hu:u∈jacobson A•(⊤ : ZSb A U) :=
        (zS0 _).mp (zCA Prod.fst h)
      have hv:v∈jacobson A•(⊤ : ZSb A V) :=
        (zS0 _).mp (zCA Prod.snd h)
      have h1:(u,(0:V))∈jacobson A•(⊤ : ZSb A (U × V)) :=
        Submodule.smul_induction_on hu
          (fun r hr z _ => zMM hr (zMT:(z,(0:V)) ∈ ⊤) |>
            fun hm=>by simpa using hm)
          (fun a b ha hb=>by
            have:(a+b,(0:V))=(a,0)+(b,0):=by simp
            rw [this];exact zAM _ ha hb)
      have h2:((0:U),v)∈jacobson A•(⊤ : ZSb A (U × V)) :=
        Submodule.smul_induction_on hv
          (fun r hr z _ => zMM hr (zMT:((0:U),z) ∈ ⊤) |>
            fun hm=>by simpa using hm)
          (fun a b ha hb=>by
            have:((0:U),a+b)=(0,a)+(0,b):=by simp
            rw [this];exact zAM _ ha hb)
      simpa using zAM _ h1 h2
    exact ⟨(Submodule.quotEquivOfEq _ _ hqk.symm).trans (q.quotKerEquivOfSurjective hqs)⟩
  obtain ⟨ψ⟩:=vbf X Y
  have hφT:S.Qr (S.Qh i) ≃ₗ[A] S.Qr (X × Y) :=
    Submodule.Quotient.equiv _ _ φ (by
      ext z;simp only [Submodule.mem_map]
      exact ⟨fun ⟨y,hy,hyz⟩=>hyz ▸ Submodule.smul_induction_on hy
          (fun r hr w _=>by rw [zMs];exact zMM hr zMT)
          (fun a b ha hb=>by rw [zMa];exact zAM _ ha hb),
        fun hz=>⟨φ.symm z,Submodule.smul_induction_on hz
          (fun r hr w _=>by rw [zMs];exact zMM hr zMT)
          (fun a b ha hb=>by rw [zMa];exact zAM _ ha hb),
          φ.apply_symm_apply z⟩⟩)
  have vhq:S.Qi (S.Qr X × S.Qr Y) :=
    S.qh (hφT.trans ψ).toLinearMap (hφT.trans ψ).surjective
      (S.qh (Submodule.mkQ _) (zMS _) (S.q7 i))
  have vbe:∀ j,S.qad j (S.Qh i)=S.qad j X+S.qad j Y:=fun j =>
    (S.qb1 (hφT.trans ψ) j).trans
      (S.qcd vhq (LinearMap.inl A _ _) (LinearMap.snd A _ _)
        (fun _ _ h=>zCA Prod.fst h) (fun y=>⟨(0,y),rfl⟩)
        (by ext ⟨a,b⟩;exact ⟨fun h=>⟨a,Prod.ext rfl h.symm⟩,fun ⟨_,h⟩=>(zCA Prod.snd h).symm⟩) j)
  classical
  have hi:=vbe i;rw [S.qdm,if_pos rfl] at hi
  have vd7:∀ j,j≠i → S.qad j X=0∧S.qad j Y=0:=fun j hj=>by have:=vbe j;rw [S.qdm,if_neg hj] at this;omega
  have vc3:∀ (U:Type) [ZAG U] [Module A U],S.Qi (S.Qr U) →
      (∀ j,S.qad j U=0) → ZSg U:=fun U _ _ hU h0=>by
    have hT:ZSg (S.Qr U):=(S.qw _ hU).mpr h0
    refine q3 (K:=K) (A:=A) (eq_top_iff.mpr fun u _ =>
      (zS0 _).mp (zEl (Submodule.Quotient.mk u) 0))
  have hTX:S.Qi (S.Qr X):=S.qf (LinearMap.inl A _ _)
    (fun _ _ h=>zCA Prod.fst h) vhq
  have hTY:S.Qi (S.Qr Y):=S.qf (LinearMap.inr A _ _)
    (fun _ _ h=>zCA Prod.snd h) vhq
  rcases (show S.qad i X=0∨S.qad i Y=0 by omega) with hX0 | hY0
  · exact Or.inl (vc3 X hTX fun j=>if h:j=i then h ▸ hX0 else (vd7 j h).1)
  · exact Or.inr (vc3 Y hTY fun j=>if h:j=i then h ▸ hY0 else (vd7 j h).2)
lemma qdi (P:Type) [ZAG P] [Module A P] [Projective A P]
    (hP:S.Qi P) (hnt:Nontrivial P)
    (hind:∀ (X Y:Type) [ZAG X] [Module A X] [ZAG Y] [Module A Y],
      ZNe (P ≃ₗ[A] X × Y) → ZSg X∨ZSg Y) :
    ∃ i:Fin n,ZNe (P ≃ₗ[A] S.Qh i):=by
  classical
  let eqv:=(S.qdo P hP).symm
  have hex:∃ i,0 < S.qad i P:=by
    by_contra h;push Not at h
    have h0:∀ i,S.qad i P=0:=fun i=>Nat.eq_zero_of_le_zero (h i)
    have:ZSg (S.Qz P):=⟨fun f g=>funext fun i=>funext fun t =>
      Fin.elim0 (h0 i ▸ t)⟩
    obtain ⟨a,b,hab⟩:=hnt;exact hab (eqv.injective (zEl _ _))
  obtain ⟨i,hi⟩:=hex
  let t0:Fin (S.qad i P):=⟨0,hi⟩
  let Rest:={ p : Σ j:Fin n,Fin (S.qad j P) // p≠⟨i,t0⟩ }
  let split:S.Qz P ≃ₗ[A] S.Qh i × (∀ r:Rest,S.Qh r.1.1) :=
    { toFun:=fun g=>(g i t0,fun r=>g r.1.1 r.1.2)
      invFun:=fun p j t =>
        if h:(⟨j,t⟩ : Σ j,Fin (S.qad j P))=⟨i,t0⟩ then
          cast (zCA (fun q=>↥(S.Qh q.1)) h.symm) p.1
        else p.2 ⟨⟨j,t⟩,h⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun r p=>rfl
      left_inv:=fun g=>funext fun j=>funext fun t=>by
        dsimp
        split_ifs with h
        · cases h;rfl
        · rfl
      right_inv:=fun ⟨x,f⟩=>Prod.ext (by simp only [↓reduceDIte];rfl) (funext fun ⟨⟨j,t⟩,hne⟩=>dif_neg hne) }
  have hsubR:ZSg (∀ r:Rest,S.Qh r.1.1) :=
    (hind _ _ ⟨eqv.trans split⟩).resolve_left (not_subsingleton_iff_nontrivial.mpr (S.qfd i).1)
  exact ⟨i,⟨(eqv.trans split).trans
    { toFun:=Prod.fst,invFun:=fun x=>(x,0),
      map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl,
      left_inv:=fun ⟨_,y⟩=>Prod.ext rfl (zEl 0 y),
      right_inv:=fun _ => rfl }⟩⟩
lemma qe4 (S:Qb K A n) {B:Type} [Ring B] [Algebra K B] [FiniteDimensional K B]
    (SB:Qb K B n) (h:ZME K A B) :
    ZNe (A ≃ₐ[K] B):=by
  obtain ⟨⟨me⟩⟩:=h
  let e:=me.eqv;have:=me.linear
  have:e.functor.Additive:=Functor.additive_of_preserves_binary_products e.functor
  have:=e.inverse_additive
  have vfx:∀ {M N:ModuleCat.{0} A} (c:K) (f g:M ⟶ N),
      (∀ m:M,g.hom m=algebraMap K A c•f.hom m) →
      ∀ y:e.functor.obj M,(e.functor.map g).hom y=algebraMap K B c•(e.functor.map f).hom y :=
    fun {M N} c f g hfg y=>by
      have hg:g=c•f:=zME (zLE fun m=>hfg m);rw [hg,Functor.map_smul];rfl
  have vg3:∀ i:Fin n,SB.Qi (e.functor.obj (zMO A (S.Qh i))):=fun i=>by
    let Q:ModuleCat.{0} B:=e.functor.obj (zMO A (S.Qh i))
    have:Projective B Q:=qa2 e (zMO A (S.Qh i))
    let FQ:ModuleCat.{0} B:=zMO B (Q →₀ B)
    let pB:FQ ⟶ Q:=zMH (Finsupp.linearCombination B id)
    obtain ⟨σB,hσB⟩:=Module.projective_lifting_property pB.hom LinearMap.id
      (fun q=>⟨Finsupp.single q 1,by show (Finsupp.linearCombination B id) (Finsupp.single q 1)=q;simp⟩)
    let ιq:Q → (zMO B B ⟶ FQ):=fun q=>zMH (Finsupp.lsingle q)
    let GB:ModuleCat.{0} A:=e.inverse.obj (zMO B B)
    let Θ : zMO A (Q →₀ GB) ⟶ e.inverse.obj FQ:=zMH
      { toFun:=fun w=>w.sum fun q y=>(e.inverse.map (ιq q)).hom y
        map_add':=fun w1 w2=>Finsupp.sum_add_index' (fun _ => zMz _) (fun _ => zMa _)
        map_smul':=fun a w=>by
          dsimp only [RingHom.id_apply]
          rw [Finsupp.sum_smul_index' (fun _ => zMz _),Finsupp.smul_sum]
          exact zFC rfl fun q _ => zMs _ a _ }
    have hΘ_surj:Surjective Θ.hom:=by
      have hFΘ : Epi (e.functor.map Θ):=(ModuleCat.epi_iff_surjective _).mpr fun w=>by
        let w0:Q →₀ B:=(e.counitIso.app FQ).hom.hom w
        have hw:w=∑ q∈w0.support,((ιq q ≫ (e.counitIso.app FQ).inv).hom (w0 q)):=by
          apply (e.counitIso.app FQ).toLinearEquiv.injective
          change w0=(e.counitIso.app FQ).hom.hom (∑ q∈w0.support,_);rw [map_sum]
          have:∀ q∈w0.support,
              (e.counitIso.app FQ).hom.hom ((ιq q ≫ (e.counitIso.app FQ).inv).hom (w0 q)) =
                Finsupp.single q (w0 q):=fun q _=>by
            change ((ιq q ≫ (e.counitIso.app FQ).inv ≫ (e.counitIso.app FQ).hom).hom) (w0 q) = _
            rw [Iso.inv_hom_id,Category.comp_id];rfl
          rw [zFC rfl this];exact (Finsupp.sum_single w0).symm
        have ht:∀ q (b:B),∃ v,(e.functor.map Θ).hom v =
            (ιq q ≫ (e.counitIso.app FQ).inv).hom b:=fun q b=>by
          let jq:GB ⟶ zMO A (Q →₀ GB):=zMH (Finsupp.lsingle q)
          have hj:jq ≫ Θ = e.inverse.map (ιq q):=zME (zLE fun _ => Finsupp.sum_single_index (zMz _))
          refine ⟨((e.counitIso.app (zMO B B)).inv ≫ e.functor.map jq).hom b,?_⟩
          change (((e.counitIso.app _).inv ≫ e.functor.map jq ≫ e.functor.map Θ).hom) b = _
          rw [← e.functor.map_comp,hj,qbu e (ιq q)]
        choose vf hvf using ht
        exact ⟨∑ q∈w0.support,vf q (w0 q),by
          rw [map_sum,hw];exact zFC rfl fun q _ => hvf q (w0 q)⟩
      have h1 : Θ = (e.unitIso.app _).hom ≫ e.inverse.map (e.functor.map Θ) ≫
          (e.unitIso.app _).inv:=by
        rw [← Category.assoc,qe8 e Θ,Category.assoc,Iso.hom_inv_id,Category.comp_id]
      have:Epi Θ := h1 ▸ epi_comp _ _
      exact (ModuleCat.epi_iff_surjective Θ).mp inferInstance
    let x0:S.Qh i:=⟨S.e i,S.e_idem i⟩
    let y0:e.inverse.obj FQ :=
      ((e.unitIso.app (zMO A (S.Qh i))).hom ≫ e.inverse.map (zMH σB)).hom x0
    obtain ⟨w,hw⟩:=hΘ_surj y0
    classical
    let k:=w.support.card
    let eqS:Fin k ≃ { q // q∈w.support } :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe w.support)).symm
    let pFinA:zMO A (Fin k → GB) ⟶ zMO A (S.Qh i) :=
      zMH
        { toFun:=fun g=>∑ t:Fin k,
            (e.inverse.map (ιq (eqS t).1 ≫ pB) ≫ (e.unitIso.app _).inv).hom (g t)
          map_add':=fun g1 g2=>by simp [Finset.sum_add_distrib]
          map_smul':=fun r g=>by dsimp only [RingHom.id_apply];rw [zSs];exact zFC rfl fun t _ => zMs ((e.inverse.map (ιq (eqS t).1 ≫ pB) ≫ (e.unitIso.app _).inv).hom) r (g t) }
    have vfs:Surjective pFinA.hom:=fun x=>by
      refine ⟨fun t=>x.1•w (eqS t).1,?_⟩
      have hsm:∀ t:Fin k,(e.inverse.map (ιq (eqS t).1 ≫ pB) ≫ (e.unitIso.app _).inv).hom (x.1•w (eqS t).1)=x.1•(e.inverse.map (ιq (eqS t).1 ≫ pB) ≫ (e.unitIso.app _).inv).hom (w (eqS t).1):=fun t=>zMs _ _ _
      dsimp only [pFinA,ModuleCat.hom_ofHom,LinearMap.coe_mk,AddHom.coe_mk]
      rw [zFC rfl fun t _ => hsm t,← zSs]
      have hx0:pFinA.hom (fun t=>w (eqS t).1)=x0:=by
        have vbe:(∑ t:Fin k,(e.inverse.map (ιq (eqS t).1)).hom (w (eqS t).1))=y0:=by
          rw [← hw];change _ = w.sum fun q v=>(e.inverse.map (ιq q)).hom v
          unfold Finsupp.sum
          exact Finset.sum_nbij (fun t=>(eqS t).1) (fun t _ => (eqS t).2)
            (fun a b _ _ h=>eqS.injective (zSE h))
            (fun q hq=>⟨eqS.symm ⟨q,hq⟩,zMU _,by simp⟩) (fun _ _ => rfl)
        have:pFinA.hom (fun t=>w (eqS t).1) =
            (e.inverse.map pB ≫ (e.unitIso.app (zMO A (S.Qh i))).inv).hom y0:=by
          rw [← vbe,map_sum]
          change (∑ t:Fin k,(e.inverse.map (ιq (eqS t).1 ≫ pB) ≫ (e.unitIso.app _).inv).hom (w (eqS t).1)) = _
          exact zFC rfl fun t _=>by rw [e.inverse.map_comp];rfl
        rw [this]
        have vgg:(e.unitIso.app (zMO A (S.Qh i))).hom ≫
            (e.inverse.map (zMH σB) ≫ e.inverse.map pB) ≫
            (e.unitIso.app (zMO A (S.Qh i))).inv = 𝟙 _:=by
          have hidQ:e.inverse.map (zMH σB) ≫ e.inverse.map pB = 𝟙 _:=by
            rw [← e.inverse.map_comp,show (zMH σB:Q ⟶ FQ) ≫ pB = 𝟙 Q from zME hσB,e.inverse.map_id]
          rw [hidQ];change (e.unitIso.app _).hom ≫ (𝟙 ((e.functor ⋙ e.inverse).obj _) ≫ (e.unitIso.app _).inv) = _
          rw [Category.id_comp,Iso.hom_inv_id]
        exact zCA (fun f:zMO A (S.Qh i) ⟶ zMO A (S.Qh i)=>f.hom x0) vgg
      change x.1•pFinA.hom (fun t=>w (eqS t).1)=x;rw [hx0];exact zSE x.2
    have:Epi pFinA:=(ModuleCat.epi_iff_surjective pFinA).mpr vfs
    have vgd:Surjective (e.functor.map pFinA).hom :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    let πt:Fin k → (zMO A (Fin k → GB) ⟶ GB):=fun t =>
      zMH (LinearMap.proj t)
    let j_t:Fin k → (GB ⟶ zMO A (Fin k → GB)):=fun t =>
      zMH (LinearMap.single A (fun _ => GB) t)
    let Φ : (Fin k → B) →ₗ[B] Q :=
      { toFun:=fun g=>(e.functor.map pFinA).hom
          (∑ t:Fin k,((e.counitIso.app (zMO B B)).inv ≫ e.functor.map (j_t t)).hom (g t))
        map_add':=fun g1 g2=>by simp [Finset.sum_add_distrib]
        map_smul':=fun b g=>by dsimp only [RingHom.id_apply];rw [← zMs,zSs];exact zCA (e.functor.map pFinA).hom (zFC rfl fun t _ => zMs (((e.counitIso.app (zMO B B)).inv ≫ e.functor.map (j_t t)).hom) b (g t)) }
    have hΦ : Surjective Φ:=fun q=>by
      obtain ⟨u,rfl⟩:=vgd q
      refine ⟨fun t=>(e.functor.map (πt t) ≫ (e.counitIso.app _).hom).hom u,?_⟩
      have vdt:(∑ t:Fin k,(e.functor.map (j_t t)).hom
          ((e.counitIso.app _).inv.hom ((e.functor.map (πt t) ≫ (e.counitIso.app _).hom).hom u))) =
          (∑ t:Fin k,e.functor.map (πt t) ≫ e.functor.map (j_t t)).hom u:=by
        have hv:∀ s:Finset (Fin k),(∑ t∈s,e.functor.map (πt t) ≫ e.functor.map (j_t t)).hom u =
            ∑ t∈s,(e.functor.map (πt t) ≫ e.functor.map (j_t t)).hom u:=by
          classical
          exact fun s=>Finset.induction_on s rfl fun a s ha ih=>by rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA (_ + ·) ih
        rw [hv];refine zFC rfl fun t _ => ?_
        change ((e.functor.map (πt t) ≫ ((e.counitIso.app _).hom ≫ (e.counitIso.app _).inv) ≫ e.functor.map (j_t t)).hom) u = _
        simp only [Category.assoc,Iso.hom_inv_id_assoc]
      exact (zCA (e.functor.map pFinA).hom vdt).trans (by
      have hid:(∑ t:Fin k,πt t ≫ j_t t) = 𝟙 _:=by
        refine zME (zLE fun g=>funext fun t' => ?_)
        have hv:∀ s:Finset (Fin k),
            ((∑ t∈s,πt t ≫ j_t t).hom g) t'=∑ t∈s,((πt t ≫ j_t t).hom g) t':=fun s =>
          Finset.induction_on s rfl fun a s ha ih=>by
            rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA (_ + ·) ih
        rw [hv,zF1 t']
        · simp [πt,j_t]
        · intro t _ htt';simp [πt,j_t,htt']
        · intro h;exact absurd (zMU t') h
      simp_rw [← e.functor.map_comp]
      rw [← Functor.map_sum,hid,e.functor.map_id];rfl)
    exact SB.qh Φ hΦ (SB.qbx _ fun _ => SB.qbc)
  have vip:∀ i:Fin n,∃ j:Fin n,
      ZNe (e.functor.obj (zMO A (S.Qh i)) ≃ₗ[B] SB.Qh j):=fun i=>by
    let Q:=e.functor.obj (zMO A (S.Qh i))
    have:Projective B Q:=qa2 e (zMO A (S.Qh i))
    obtain ⟨hnt_i,hind_i⟩:=S.qfd i
    have hne:(𝟙 (zMO A (S.Qh i)))≠0:=fun h=>by
      obtain ⟨a,b,hab⟩:=hnt_i
      exact hab (by
        have ha:a=0:=zCA (fun k=>k.hom a) h
        have hb:b=0:=zCA (fun k=>k.hom b) h;rw [ha,hb])
    have hntQ:Nontrivial Q:=by
      by_contra h;rw [not_nontrivial_iff_subsingleton] at h
      exact hne (e.functor.map_injective (by ext y;exact zEl _ _))
    have vgz:∀ (X Y:Type) [ZAG X] [Module B X] [ZAG Y] [Module B Y],
        ZNe (Q ≃ₗ[B] X × Y) → ZSg X∨ZSg Y:=fun X Y _ _ _ _ ⟨φ⟩=>by
      let XM:=zMO B X;let YM:=zMO B Y
      let PM:=zMO B (X × Y)
      let i1:XM ⟶ PM:=zMH (LinearMap.inl B X Y)
      let i2:YM ⟶ PM:=zMH (LinearMap.inr B X Y)
      let p1:PM ⟶ XM:=zMH (LinearMap.fst B X Y)
      let p2:PM ⟶ YM:=zMH (LinearMap.snd B X Y)
      let prodEqv:↥(e.inverse.obj PM) ≃ₗ[A]
          ↥(e.inverse.obj XM) × ↥(e.inverse.obj YM) :=
        { toFun:=fun z=>((e.inverse.map p1).hom z,(e.inverse.map p2).hom z)
          invFun:=fun q=>(e.inverse.map i1).hom q.1+(e.inverse.map i2).hom q.2
          map_add':=fun a b=>Prod.ext (zMa _ a b) (zMa _ a b)
          map_smul':=fun r a=>Prod.ext (zMs _ r a) (zMs _ r a)
          left_inv:=fun z=>by
            change ((e.inverse.map p1 ≫ e.inverse.map i1) +
              (e.inverse.map p2 ≫ e.inverse.map i2)).hom z=z
            rw [← e.inverse.map_comp,← e.inverse.map_comp,← e.inverse.map_add,
              show p1 ≫ i1+p2 ≫ i2 = 𝟙 PM from zME (zLE fun p=>Prod.ext (za0 p.1) (z0a p.2)),
              e.inverse.map_id];rfl
          right_inv:=fun ⟨a,b⟩=>Prod.ext
            (by
              change (e.inverse.map p1).hom ((e.inverse.map i1).hom a+(e.inverse.map i2).hom b)=a
              rw [zMa]
              change (e.inverse.map i1 ≫ e.inverse.map p1).hom a +
                (e.inverse.map i2 ≫ e.inverse.map p1).hom b=a
              rw [← e.inverse.map_comp,← e.inverse.map_comp,
                show i1 ≫ p1 = 𝟙 XM from rfl,show i2 ≫ p1=0 from rfl,
                e.inverse.map_id,e.inverse.map_zero];exact za0 a)
            (by
              change (e.inverse.map p2).hom ((e.inverse.map i1).hom a+(e.inverse.map i2).hom b)=b
              rw [zMa]
              change (e.inverse.map i1 ≫ e.inverse.map p2).hom a +
                (e.inverse.map i2 ≫ e.inverse.map p2).hom b=b
              rw [← e.inverse.map_comp,← e.inverse.map_comp,
                show i1 ≫ p2=0 from rfl,show i2 ≫ p2 = 𝟙 YM from rfl,
                e.inverse.map_id,e.inverse.map_zero];exact z0a b) }
      let isoP:S.Qh i ≃ₗ[A] ↥(e.inverse.obj XM) × ↥(e.inverse.obj YM) :=
        ((e.unitIso.app (zMO A (S.Qh i))).trans
          (e.inverse.mapIso φ.toModuleIso)).toLinearEquiv.trans prodEqv
      exact (hind_i _ _ ⟨isoP⟩).imp
        (fun hs=>⟨fun a b=>by
          have:ZSg (e.functor.obj (e.inverse.obj XM)) :=
            ⟨fun u v=>by
              have h0 : 𝟙 (e.inverse.obj XM)=0:=zME (zLE fun _ => hs.elim _ _)
              have h1 : 𝟙 (e.functor.obj (e.inverse.obj XM))=0:=by rw [← e.functor.map_id,h0,e.functor.map_zero]
              exact (zCA (fun k=>k.hom u) h1).trans (zCA (fun k=>k.hom v) h1).symm⟩
          exact (e.counitIso.app XM).toLinearEquiv.symm.injective (this.elim _ _)⟩)
        (fun hs=>⟨fun a b=>by
          have:ZSg (e.functor.obj (e.inverse.obj YM)) :=
            ⟨fun u v=>by
              have h0 : 𝟙 (e.inverse.obj YM)=0:=zME (zLE fun _ => hs.elim _ _)
              have h1 : 𝟙 (e.functor.obj (e.inverse.obj YM))=0:=by rw [← e.functor.map_id,h0,e.functor.map_zero]
              exact (zCA (fun k=>k.hom u) h1).trans (zCA (fun k=>k.hom v) h1).symm⟩
          exact (e.counitIso.app YM).toLinearEquiv.symm.injective (this.elim _ _)⟩)
    exact SB.qdi Q (vg3 i) hntQ vgz
  let τ:Fin n → Fin n:=fun i=>zCh (vip i)
  have hτ_spec:∀ i,ZNe (e.functor.obj (zMO A (S.Qh i)) ≃ₗ[B] SB.Qh (τ i)) :=
    fun i=>zCS (vip i)
  have hτ_inj:Injective τ:=fun i j hij=>by
    obtain ⟨φi⟩:=hτ_spec i;obtain ⟨φj⟩:=hτ_spec j
    have isoB:e.functor.obj (zMO A (S.Qh i)) ≃ₗ[B]
        e.functor.obj (zMO A (S.Qh j)) :=
      φi.trans ((show SB.Qh (τ i) ≃ₗ[B] SB.Qh (τ j) from hij ▸ LinearEquiv.refl B (SB.Qh (τ i))).trans φj.symm)
    exact S.qfy ⟨(((e.unitIso.app _).trans (e.inverse.mapIso isoB.toModuleIso)).trans
      (e.unitIso.app _).symm).toLinearEquiv⟩
  let τEq:Fin n ≃ Fin n:=Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  let AM:=zMO A A
  let PM:Fin n → ModuleCat.{0} A:=fun i=>zMO A (S.Qh i)
  let πi:∀ i,AM ⟶ PM i:=fun i=>zMH
    ((LinearMap.proj i).comp S.qaa.toLinearMap)
  let ji:∀ i,PM i ⟶ AM:=fun i=>zMH
    (S.qaa.symm.toLinearMap.comp (LinearMap.single A (fun j=>S.Qh j) i))
  have veb:(∑ i:Fin n,πi i ≫ ji i) = 𝟙 AM:=by
    refine zME (zLE fun x => ?_)
    have hv:∀ s:Finset (Fin n),
        (∑ i∈s,πi i ≫ ji i).hom x=∑ i∈s,(πi i ≫ ji i).hom x:=by
      classical
      intro s;refine Finset.induction_on s rfl fun a s ha ih=>by
        rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA (_ + ·) ih
    rw [hv]
    change (∑ i,S.qaa.symm (Pi.single i (S.qaa x i)))=x
    rw [← map_sum,Finset.univ_sum_single,LinearEquiv.symm_apply_apply]
  let φi:∀ i,(e.functor.obj (PM i):Type) ≃ₗ[B] SB.Qh (τ i) :=
    fun i=>Classical.choice (hτ_spec i)
  let isoFA:(e.functor.obj AM:Type) ≃ₗ[B] B :=
    (
     { toFun:=fun y i => φi i ((e.functor.map (πi i)).hom y)
       invFun:=fun g=>∑ i:Fin n,(e.functor.map (ji i)).hom ((φi i).symm (g i))
       map_add':=fun a b=>funext fun i=>by simp
       map_smul':=fun r a=>funext fun i=>by simp
       left_inv:=fun y=>by
         simp only [LinearEquiv.symm_apply_apply]
         change (∑ i,(e.functor.map (πi i) ≫ e.functor.map (ji i)).hom y)=y
         have hv:∀ s:Finset (Fin n),
             ∑ i∈s,(e.functor.map (πi i) ≫ e.functor.map (ji i)).hom y =
               (∑ i∈s,e.functor.map (πi i) ≫ e.functor.map (ji i)).hom y:=by
           classical
           intro s;refine Finset.induction_on s rfl fun a s ha ih=>by
             rw [Finset.sum_insert ha,Finset.sum_insert ha,ih];rfl
         rw [hv];simp_rw [← e.functor.map_comp];rw [← Functor.map_sum,veb,e.functor.map_id];rfl
       right_inv:=fun g=>funext fun k=>by
         classical
         change (φi k) ((e.functor.map (πi k)).hom (∑ i:Fin n,(e.functor.map (ji i)).hom ((φi i).symm (g i))))=g k
         rw [map_sum,map_sum,zF1 k]
         · change φi k ((e.functor.map (ji k) ≫ e.functor.map (πi k)).hom ((φi k).symm (g k)))=g k
           rw [← e.functor.map_comp,show ji k ≫ πi k = 𝟙 (PM k) from zME (zLE fun z=>by show (S.qaa (S.qaa.symm (Pi.single k z))) k=z;rw [LinearEquiv.apply_symm_apply,zP1]),
             e.functor.map_id];exact (φi k).apply_symm_apply (g k)
         · intro i _ hik
           change φi k ((e.functor.map (ji i) ≫ e.functor.map (πi k)).hom ((φi i).symm (g i)))=0
           rw [← e.functor.map_comp,
             show ji i ≫ πi k=0 from zME (zLE fun z=>by show (S.qaa (S.qaa.symm (Pi.single i z))) k=0;rw [LinearEquiv.apply_symm_apply,zPN hik.symm]),
             e.functor.map_zero];exact zMz (φi k)
         · intro h;exact absurd (zMU k) h } :
      (e.functor.obj AM:Type) ≃ₗ[B] (∀ i,SB.Qh (τ i))).trans
    ((
      { toFun:=fun g j=>cast (zCA (fun k=>↥(SB.Qh k)) (τEq.apply_symm_apply j)) (g (τEq.symm j))
        invFun:=fun h i=>h (τEq i)
        map_add':=fun g1 g2=>funext fun j=>by
          have hv:∀ {a b:Fin n} (h:a=b) (u v:SB.Qh a),
              cast (zCA (fun k=>↥(SB.Qh k)) h) (u+v) =
                cast (zCA (fun k=>↥(SB.Qh k)) h) u+cast (zCA (fun k=>↥(SB.Qh k)) h) v :=
            fun h _ _=>by cases h;rfl
          exact hv (τEq.apply_symm_apply j) (g1 (τEq.symm j)) (g2 (τEq.symm j))
        map_smul':=fun r g=>funext fun j=>by
          have hv:∀ {a b:Fin n} (h:a=b) (u:SB.Qh a),
              cast (zCA (fun k=>↥(SB.Qh k)) h) (r•u) =
                r•cast (zCA (fun k=>↥(SB.Qh k)) h) u:=fun h _=>by cases h;rfl
          exact hv (τEq.apply_symm_apply j) (g (τEq.symm j))
        left_inv:=fun g=>funext fun i=>zSE (by
          have hv:∀ {a b:Fin n} (h:a=b) (u:SB.Qh a),
              (cast (zCA (fun k=>↥(SB.Qh k)) h) u).1=u.1:=fun h _=>by cases h;rfl
          exact (hv (τEq.apply_symm_apply (τEq i)) (g (τEq.symm (τEq i)))).trans
            (zCA (fun k=>(g k).1) (τEq.symm_apply_apply i)))
        right_inv:=fun h=>funext fun j=>zSE (by
          have hv:∀ {a b:Fin n} (h:a=b) (u:SB.Qh a),
              (cast (zCA (fun k=>↥(SB.Qh k)) h) u).1=u.1:=fun h _=>by cases h;rfl
          exact (hv (τEq.apply_symm_apply j) (h (τEq (τEq.symm j)))).trans
            (zCA (fun k=>(h k).1) (τEq.apply_symm_apply j))) } :
      (∀ i,SB.Qh (τ i)) ≃ₗ[B] (∀ j,SB.Qh j)).trans SB.qaa.symm)
  let rMul:A → (AM ⟶ AM):=fun a=>zMH
    { toFun:=fun x=>x*a,map_add':=fun x y=>zam x y a,
      map_smul':=fun r x=>zAs r x a }
  let toB:A → B:=fun a=>isoFA ((e.functor.map (rMul a)).hom (isoFA.symm 1))
  have vfp:∀ (a:A) (b:B),
      isoFA ((e.functor.map (rMul a)).hom (isoFA.symm b))=b*toB a:=fun a b=>by
    have:isoFA.symm b=b•isoFA.symm 1:=by rw [← zMs,zEM,zm1]
    rw [this,zMs,zMs];rfl
  let invA:B → A:=fun b =>
    let fB:e.functor.obj AM ⟶ e.functor.obj AM:=zMH
      { toFun:=fun y=>isoFA.symm (isoFA y*b)
        map_add':=fun u v=>by rw [zMa,zam,zMa]
        map_smul':=fun r u=>by dsimp only [RingHom.id_apply];rw [zMs,zEM,zAs,← zEM,zMs] }
    (e.functor.preimage fB).hom 1
  have vdh:∀ f:AM ⟶ AM,rMul (f.hom 1)=f:=fun f=>zME (zLE fun x=>by
    show x*f.hom 1=f.hom x
    have:=f.hom.map_smul x 1;rw [zEM,zm1] at this;exact this.symm)
  refine ⟨{
    toFun:=toB
    invFun:=invA
    left_inv:=fun a=>by
      have hf:(zMH
          { toFun:=fun y=>isoFA.symm (isoFA y*toB a)
            map_add':=fun u v=>by rw [zMa,zam,zMa]
            map_smul':=fun r u=>by dsimp only [RingHom.id_apply];rw [zMs,zEM,zAs,← zEM,zMs] } :
          e.functor.obj AM ⟶ e.functor.obj AM)=e.functor.map (rMul a):=by
        refine zME (zLE fun y=>isoFA.injective ?_)
        change isoFA (isoFA.symm (isoFA y*toB a))=isoFA ((e.functor.map (rMul a)).hom y)
        rw [isoFA.apply_symm_apply,← vfp a (isoFA y),isoFA.symm_apply_apply]
      dsimp only [invA];rw [hf,e.functor.preimage_map];exact z1m a
    right_inv:=fun b=>by
      dsimp only [toB,invA];rw [vdh,e.functor.map_preimage]
      show isoFA (isoFA.symm (isoFA (isoFA.symm 1)*b))=b
      rw [isoFA.apply_symm_apply,isoFA.apply_symm_apply,z1m]
    map_mul':=fun a1 a2=>by
      have hrm:rMul (a1*a2)=rMul a1 ≫ rMul a2:=zME (zLE fun x=>(zAs x a1 a2).symm)
      dsimp only [toB];rw [hrm,e.functor.map_comp]
      change isoFA ((e.functor.map (rMul a2)).hom ((e.functor.map (rMul a1)).hom (isoFA.symm 1))) = _
      have h1:=vfp a2 (toB a1);rw [isoFA.symm_apply_apply] at h1;exact h1
    map_add':=fun a1 a2=>by
      have hra:rMul (a1+a2)=rMul a1+rMul a2:=zME (zLE fun x=>zma x a1 a2)
      dsimp only [toB];rw [hra,e.functor.map_add];exact zMa isoFA _ _
    commutes':=fun c=>by
      have h1:=vfx c (𝟙 AM) (rMul (algebraMap K A c)) (fun x=>by
        show x*algebraMap K A c=algebraMap K A c•x;rw [← zAC,zEM]) (isoFA.symm 1)
      dsimp only [toB];rw [h1,e.functor.map_id,zMs]
      change algebraMap K B c•isoFA (isoFA.symm 1)=algebraMap K B c
      rw [isoFA.apply_symm_apply,zEM,zm1] }⟩
end Modules
end Qb
namespace Qb
section Homological
variable {K A:Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n:ℕ}
variable (S:Qb K A n)
def Qn (i:Fin n):ZSb K A where
  carrier:={ x:A | S.e i*x=x }
  add_mem':=fun {a b} ha hb=>by show S.e i*(a+b)=a+b;rw [zma,ha,hb]
  zero_mem':=zm0 _
  smul_mem':=fun c {a} ha=>by show S.e i*(c•a)=c•a;rw [zSC,ha]
abbrev Qab (K A:Type) [Field K] [Ring A] [Algebra K A]:Type:=A →ₗ[K] K
instance coindGroup:ZAG (Qab K A) :=
  (inferInstance:ZAG (A →ₗ[K] K))
instance qgx:Module A (Qab K A) where
  smul a φ :=
    { toFun:=fun x => φ (x*a)
      map_add':=fun x y=>by rw [zam,zMa]
      map_smul':=fun c x=>by dsimp only [RingHom.id_apply];rw [zMA,zMs] }
  one_smul φ := zLE fun x=>by show φ (x*1) = φ x;rw [zm1]
  mul_smul a b φ := zLE fun x=>by show φ (x*(a*b)) = φ (x*a*b);rw [zAs]
  smul_zero a:=zLE fun _ => rfl
  smul_add a φ ψ := zLE fun _ => rfl
  add_smul a b φ := zLE fun x=>by show φ (x*(a+b)) = φ (x*a) + φ (x*b);rw [zma,zMa]
  zero_smul φ := zLE fun x=>by show φ (x*0)=0;rw [zm0,zMz]
lemma qfj {K A:Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]:Module.Injective A (Qab K A) :=
  { out:=fun X Y _ _ _ _ ι hι g=>by
      let _ : Module K X:=Module.compHom X (algebraMap K A)
      let _ : Module K Y:=Module.compHom Y (algebraMap K A)
      let ιK:X →ₗ[K] Y :=
        { toFun := ι,map_add':=zMa ι,
          map_smul':=fun c x=>zMs ι (algebraMap K A c) x }
      obtain ⟨ret,hret⟩ := ιK.exists_leftInverse_of_injective
        (by rw [zKB];exact hι)
      let g0:X →ₗ[K] K :=
        { toFun:=fun x=>(g x) 1
          map_add':=fun a b=>by show (g (a+b)) 1 = _;rw [zMa];rfl
          map_smul':=fun c a=>by
            show (g (algebraMap K A c•a)) 1=c•(g a) 1;rw [zMs]
            change (g a) (1*algebraMap K A c) = _;rw [z1m,Algebra.algebraMap_eq_smul_one,zMs] }
      refine ⟨{ toFun:=fun y =>
                  { toFun:=fun a=>g0 (ret (a•y))
                    map_add':=fun a b=>by rw [zas,zMa,zMa]
                    map_smul':=fun c a=>by
                      rw [zAS,mul_smul]
                      dsimp only [RingHom.id_apply];rw [← zMs g0 c,← zMs ret c];rfl }
                map_add':=fun y1 y2=>zLE fun a=>by
                  show g0 (ret (a•(y1+y2)))=g0 (ret (a•y1))+g0 (ret (a•y2));rw [zsa,zMa,zMa]
                map_smul':=fun b y=>zLE fun a=>by show g0 (ret (a•(b•y)))=g0 (ret ((a*b)•y));rw [mul_smul] },
        fun x=>zLE fun a=>by
          show g0 (ret (a • ι x))=(g x) a
          have hr:ret (ιK (a•x))=a•x:=zCA (fun k=>k (a•x)) hret
          rw [← zMs ι a x,show ret (ι (a•x))=a•x from hr]
          show (g (a•x)) 1=(g x) a;rw [zMs];change (g x) (1*a)=(g x) a;rw [z1m]⟩ }
abbrev Inj (i:Fin n):Type:=S.Qn i →ₗ[K] K
instance injGroup (i:Fin n):ZAG (S.Inj i) :=
  (inferInstance:ZAG (S.Qn i →ₗ[K] K))
instance injModule (i:Fin n):Module A (S.Inj i) where
  smul a φ :=
    { toFun:=fun x => φ ⟨x.1*a,by show S.e i*(x.1*a) = _;rw [← zAs,x.2]⟩
      map_add':=fun x y=>by
        have:(⟨(x+y).1*a,by show S.e i * _ = _;rw [← zAs,(x+y).2]⟩:S.Qn i) =
          ⟨x.1*a,by show S.e i * _ = _;rw [← zAs,x.2]⟩ +
          ⟨y.1*a,by show S.e i * _ = _;rw [← zAs,y.2]⟩ :=
          zSE (zam x.1 y.1 a)
        rw [this,zMa]
      map_smul':=fun c x=>by
        dsimp only [RingHom.id_apply]
        have:(⟨(c•x).1*a,by show S.e i * _ = _;rw [← zAs,(c•x).2]⟩:S.Qn i) =
          c•⟨x.1*a,by show S.e i * _ = _;rw [← zAs,x.2]⟩ :=
          zSE (zMA c x.1 a)
        rw [this,zMs] }
  one_smul φ := zLE fun x=>zCA φ (zSE (zm1 x.1))
  mul_smul a b φ := zLE fun x=>zCA φ (zSE (zAs x.1 a b).symm)
  smul_zero _ := zLE fun _ => rfl
  smul_add _ _ _ := zLE fun _ => rfl
  add_smul a b φ := zLE fun x=>by
    show φ ⟨x.1*(a+b),_⟩ = φ ⟨x.1*a,_⟩ + φ ⟨x.1*b,_⟩;rw [← zMa];exact zCA φ (zSE (zma x.1 a b))
  zero_smul φ := zLE fun x=>by exact (zCA φ (zSE (zm0 x.1))).trans (zMz φ)
lemma qa5 (i:Fin n):Module.Injective A (S.Inj i) :=
  qb0
    { toFun:=fun φ =>
        { toFun:=fun x => φ ⟨S.e i*x,by show S.e i*(S.e i*x) = _;rw [← zAs,S.e_idem]⟩
          map_add':=fun x y=>by rw [← zMa];exact zCA φ (zSE (zma _ x y))
          map_smul':=fun c x=>by dsimp only [RingHom.id_apply];rw [← zMs];exact zCA φ (zSE (zSC c (S.e i) x)) }
      map_add':=fun _ _ => zLE fun _ => rfl
      map_smul':=fun a φ => zLE fun x=>zCA φ (zSE (zAs (S.e i) x a)) }
    { toFun:=fun ψ => ψ.comp (S.Qn i).subtype
      map_add':=fun _ _ => zLE fun _ => rfl
      map_smul':=fun _ _ => zLE fun _ => rfl }
    (fun φ => zLE fun x=>zCA φ (zSE (show S.e i*x.1=x.1 from x.2)))
    qfj
lemma qan (i:Fin n):S.Qi (S.Inj i):=by
  let _ : Module K (S.Inj i):=Module.compHom (S.Inj i) (algebraMap K A)
  have:FiniteDimensional K (S.Qn i):=inferInstance
  let m0:Module K (S.Qn i →ₗ[K] K):=LinearMap.module
  let m1:Module K (S.Qn i →ₗ[K] K):=Module.compHom (S.Inj i) (algebraMap K A)
  have hfd : @Module.Finite K (S.Qn i →ₗ[K] K) _ _ m0:=Module.Finite.linearMap K K (S.Qn i) K
  have heq:m1=m0:=Module.ext' m1 m0 fun c φ => zLE fun x=>by
    change ((algebraMap K A c • φ : S.Inj i):S.Qn i →ₗ[K] K) x=c * φ x
    have hx:(⟨x.1*algebraMap K A c,by show S.e i * _ = _;rw [← zAs,x.2]⟩:S.Qn i) =
        c•x:=zSE (by
                                 show x.1*algebraMap K A c=c•x.1;rw [← zAC,zAS])
    exact (zCA φ hx).trans (by rw [zMs];rfl)
  change @Module.Finite K (S.Qn i →ₗ[K] K) _ _ m1;rwa [heq]
omit [FiniteDimensional K A] in
lemma qgm (s i:Fin n):S.mult s (S.Inj i)=finrank K (S.Qe i s):=by
  let _ : Module K (S.Inj i):=Module.compHom (S.Inj i) (algebraMap K A)
  let eqv:S.Qo s (S.Inj i) ≃ₗ[K] (S.Qe i s →ₗ[K] K) :=
    { toFun:=fun φ =>
        { toFun:=fun x => φ.1 ⟨x.1,x.2.1⟩
          map_add':=fun a b=>zMa φ.1 ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩
          map_smul':=fun c a=>zMs φ.1 c ⟨a.1,a.2.1⟩ }
      invFun:=fun ψ =>
        ⟨{ toFun:=fun x => ψ ⟨x.1*S.e s,
             ⟨by rw [← zAs,x.2],by rw [zAs,S.e_idem]⟩⟩
           map_add':=fun a b=>by rw [← zMa];exact zCA ψ (zSE (zam a.1 b.1 _))
           map_smul':=fun c a=>by rw [← zMs];exact zCA ψ (zSE (zMA c a.1 _)) },
         zLE fun x=>zCA ψ (zSE (by simp [mul_assoc,S.e_idem]))⟩
      map_add':=fun _ _ => zLE fun _ => rfl
      map_smul':=fun c φ => zLE fun x=>by
        show φ.1 ⟨x.1*algebraMap K A c,_⟩=c * φ.1 ⟨x.1,x.2.1⟩
        have:(⟨x.1*algebraMap K A c,by show S.e i * _ = _;rw [← zAs,x.2.1]⟩ :
            S.Qn i)=c•⟨x.1,x.2.1⟩ :=
          zSE (by
                          show x.1*algebraMap K A c=c•x.1;rw [← zAC,zAS])
        rw [this,zMs];rfl
      left_inv:=fun φ => zSE (zLE fun x=>by have:=zCA (fun k=>k x) φ.2;exact this)
      right_inv:=fun ψ => zLE fun x=>zCA ψ (zSE x.2.2) }
  exact (zLF eqv).trans (Subspace.dual_finrank_eq)
def qeu (i:Fin n) (M:Type) [ZAG M] [Module A M] :
    let _ : Module K M:=Module.compHom M (algebraMap K A)
    (M →ₗ[A] S.Inj i) ≃ (S.Qo i M →ₗ[K] K) :=
  let _ : Module K M:=Module.compHom M (algebraMap K A)
  { toFun:=fun f =>
      { toFun:=fun z=>(f z.1) ⟨S.e i,S.e_idem i⟩
        map_add':=fun a b=>by show (f (a.1+b.1)) _ = _;rw [zMa];rfl
        map_smul':=fun c a=>by
          show (f (algebraMap K A c•a.1)) _ = c*(f a.1) _;rw [zMs]
          change (f a.1) ⟨S.e i*algebraMap K A c,_⟩ = _
          have:(⟨S.e i*algebraMap K A c,by
              show S.e i * _ = _;rw [← zAs,S.e_idem]⟩:S.Qn i) =
              c•⟨S.e i,S.e_idem i⟩ :=
            zSE (by
                            show S.e i*algebraMap K A c=c•S.e i;rw [← zAC,zAS])
          rw [this,zMs];rfl }
    invFun:=fun lm =>
      { toFun:=fun z =>
          { toFun:=fun x=>lm ⟨x.1•z,by show S.e i•(x.1•z) = _;rw [← mul_smul,x.2]⟩
            map_add':=fun a b=>by rw [← zMa];exact zCA lm (zSE (zas a.1 b.1 z))
            map_smul':=fun c a=>by
              rw [← zMs];exact zCA lm (zSE (by
                show (c•a.1)•z=algebraMap K A c•(a.1•z);rw [zAS,mul_smul])) }
        map_add':=fun z1 z2=>zLE fun x=>by
          show lm ⟨x.1•(z1+z2),_⟩=lm ⟨x.1•z1,_⟩+lm ⟨x.1•z2,_⟩;rw [← zMa];exact zCA lm (zSE (zsa x.1 z1 z2))
        map_smul':=fun a z=>zLE fun x =>
          zCA lm (zSE (mul_smul x.1 a z).symm) }
    left_inv:=fun f=>zLE fun z=>zLE fun x=>by
      show (f (x.1•z)) ⟨S.e i,S.e_idem i⟩=(f z) x
      have h1:=zCA (fun ψ => ψ ⟨S.e i,S.e_idem i⟩) (f.map_smul x.1 z)
      exact h1.trans (zCA (f z) (zSE (show S.e i*x.1=x.1 from x.2)))
    right_inv:=fun lm=>zLE fun z=>zCA lm (zSE z.2) }
lemma qbm {i j:Fin n} (hij:i≠j) (f:S.Qf i →ₗ[A] S.Inj j):f=0:=by
  let _ : Module K (S.Qf i):=Module.compHom (S.Qf i) (algebraMap K A)
  have van:ZSg (S.Qo j (S.Qf i)):=by
    classical
    have h0:finrank K (S.Qo j (S.Qf i))=0:=by change S.mult j (S.Qf i)=0;rw [S.qbh,if_neg hij.symm]
    exact Module.finrank_zero_iff.mp h0
  apply (S.qeu j (S.Qf i)).injective
  exact zLE fun z=>by rw [zEl z 0,zMz,zMz]
noncomputable def qcn (i:Fin n):S.Qf i →ₗ[A] S.Inj i where
  toFun v :=
    { toFun:=fun x=>S.coord i x.1*v.val
      map_add':=fun a b=>by show S.coord i (a.1+b.1)*v.val = _;rw [zMa,zam]
      map_smul':=fun c a=>by
        show S.coord i (c•a.1)*v.val=c*(S.coord i a.1*v.val);rw [zMs,zEM,zAs] }
  map_add' u v:=zLE fun x=>zma _ u.val v.val
  map_smul' a v:=zLE fun x=>by
    show S.coord i x.1*(S.coord i a*v.val)=S.coord i (x.1*a)*v.val;rw [zMm,zAs]
lemma qcp (i:Fin n) (f:S.Qf i →ₗ[A] S.Inj i) :
    ∃ c:K,∀ v:S.Qf i,f v=S.qcn i ⟨c*v.val⟩:=by
  refine ⟨(f ⟨1⟩) ⟨S.e i,S.e_idem i⟩,fun v => ?_⟩
  let g:S.Qf i →ₗ[A] S.Inj i :=
    { toFun:=fun u=>S.qcn i ⟨(f ⟨1⟩) ⟨S.e i,S.e_idem i⟩*u.val⟩
      map_add':=fun a b=>by
        show S.qcn i ⟨_ * (a.val+b.val)⟩ = _;rw [zma];exact zMa (S.qcn i) _ _
      map_smul':=fun a u=>zLE fun x=>by
        show S.coord i x.1*(_ * (S.coord i a*u.val)) =
          S.coord i (x.1*a)*(_ * u.val)
        rw [zMm];ring }
  have heq:f=g:=(S.qeu i (S.Qf i)).injective (zLE fun z=>by
    classical
    show (f z.1) ⟨S.e i,S.e_idem i⟩=S.coord i (S.e i)*(((f ⟨1⟩) ⟨S.e i,S.e_idem i⟩)*z.1.val)
    rw [S.qaj,if_pos rfl,z1m]
    have hz:z.1=algebraMap K A z.1.val•(⟨1⟩:S.Qf i):=zCA Qf.mk (by
      show z.1.val=S.coord i (algebraMap K A z.1.val)*1;rw [zHC,zm1];rfl)
    conv_lhs=>rw [hz,zMs]
    change (f ⟨1⟩) ⟨S.e i*algebraMap K A z.1.val,_⟩ = _
    have:(⟨S.e i*algebraMap K A z.1.val,by
        show S.e i * _ = _;rw [← zAs,S.e_idem]⟩:S.Qn i) =
        z.1.val•⟨S.e i,S.e_idem i⟩ :=
      zSE (by
                      show S.e i*algebraMap K A z.1.val=z.1.val•S.e i;rw [← zAC,zAS])
    rw [this,zMs,zEM,zmc])
  exact zCA (fun k=>k v) heq
lemma qe7 (i:Fin n):Injective (S.qcn i):=fun u v h=>by
  classical
  have:=zCA (fun φ => φ ⟨S.e i,S.e_idem i⟩) h
  change S.coord i (S.e i)*u.val=S.coord i (S.e i)*v.val at this
  rw [S.qaj,if_pos rfl,z1m,z1m] at this
  cases u;cases v;exact zCA Qf.mk this
lemma qf8 {i j:Fin n} (h:ZNe (S.Inj i ≃ₗ[A] S.Inj j)):i=j:=by
  obtain ⟨φ⟩:=h
  by_contra hij
  have h0:=S.qbm hij (φ.toLinearMap.comp (S.qcn i))
  have:=zCA (fun k=>k ⟨1⟩) h0
  have h1 : φ (S.qcn i ⟨1⟩) = φ (S.qcn i 0):=by rw [zMz,zMz];exact this
  exact z10 (zCA Qf.val (S.qe7 i (φ.injective h1)))
lemma qf6 (i:Fin n) :
    Nontrivial (S.Inj i) ∧
      ∀ (X Y:Type) [ZAG X] [Module A X] [ZAG Y] [Module A Y],
        ZNe (S.Inj i ≃ₗ[A] X × Y) → ZSg X∨ZSg Y:=by
  refine ⟨⟨S.qcn i ⟨1⟩,0,fun h=>z10 (zCA Qf.val
    (S.qe7 i (h.trans (zMz _).symm)))⟩,fun X Y _ _ _ _ ⟨φ⟩ => ?_⟩
  by_contra hboth
  have hntX:Nontrivial X:=not_subsingleton_iff_nontrivial.mp fun h=>hboth (Or.inl h)
  have hntY:Nontrivial Y:=not_subsingleton_iff_nontrivial.mp fun h=>hboth (Or.inr h)
  obtain ⟨x,hx⟩:=exists_ne (0:X)
  obtain ⟨y,hy⟩:=exists_ne (0:Y)
  obtain ⟨x',_,hx'0,hx'J⟩:=qas (K:=K) (A:=A) hx
  obtain ⟨y',_,hy'0,hy'J⟩:=qas (K:=K) (A:=A) hy
  have ⟨ix,hix⟩:∃ j,S.e j•x'≠0:=by
    by_contra h;push Not at h
    exact hx'0 (by rw [← one_smul A x',← S.sum_e,zSm];simp [h])
  have ⟨iy,hiy⟩:∃ j,S.e j•y'≠0:=by
    by_contra h;push Not at h
    exact hy'0 (by rw [← one_smul A y',← S.sum_e,zSm];simp [h])
  obtain ⟨fx,hfx,_⟩:=S.qax hx'J hix
  obtain ⟨fy,hfy,_⟩:=S.qax hy'J hiy
  let gx:S.Qf ix →ₗ[A] S.Inj i := φ.symm.toLinearMap.comp ((LinearMap.inl A X Y).comp fx)
  let gy:S.Qf iy →ₗ[A] S.Inj i := φ.symm.toLinearMap.comp ((LinearMap.inr A X Y).comp fy)
  have vik:gx ⟨1⟩≠0:=fun h=>z10 (zCA Qf.val (hfx (by
    have:=zCA φ h;rw [zMz] at this
    have h1:(fx ⟨1⟩,(0:Y))=0:=(φ.apply_symm_apply (fx ⟨1⟩,0)).symm.trans this
    exact (zCA Prod.fst h1).trans (zMz fx).symm)))
  have vix:gy ⟨1⟩≠0:=fun h=>z10 (zCA Qf.val (hfy (by
    have:=zCA φ h;rw [zMz] at this
    have h1:((0:X),fy ⟨1⟩)=0:=(φ.apply_symm_apply (0,fy ⟨1⟩)).symm.trans this
    exact (zCA Prod.snd h1).trans (zMz fy).symm)))
  have hixi:ix=i:=by by_contra h;exact vik (by rw [S.qbm h gx];rfl)
  have hiyi:iy=i:=by by_contra h;exact vix (by rw [S.qbm h gy];rfl)
  subst ix;subst iy
  obtain ⟨cx,hcx⟩:=S.qcp i gx
  obtain ⟨cy,hcy⟩:=S.qcp i gy
  have hcx0:cx≠0:=fun h=>vik (by rw [hcx ⟨1⟩,h,z0m];exact zMz _)
  have hcy0:cy≠0:=fun h=>vix (by rw [hcy ⟨1⟩,h,z0m];exact zMz _)
  have heq:gx ⟨cy⟩=gy ⟨cx⟩:=by rw [hcx ⟨cy⟩,hcy ⟨cx⟩,zmc]
  have vhk := φ.symm.injective heq
  have:fx ⟨cy⟩=0:=zCA Prod.fst vhk
  exact hcy0 (zCA Qf.val (hfx (this.trans (zMz fx).symm)))
def Soc (_ : Qb K A n) (M:Type) [ZAG M] [Module A M]:ZSb A M where
  carrier:={ z:M | ∀ r∈jacobson A,r•z=0 }
  add_mem':=fun {a b} ha hb r hr=>by rw [zsa,ha r hr,hb r hr,za0]
  zero_mem':=fun r _ => zs0 r
  smul_mem':=fun a {z} hz r hr=>by show r•(a•z)=0;rw [← mul_smul];exact hz (r*a) (zMR a _ hr)
noncomputable def qb6 (i:Fin n) (M:Type) [ZAG M] [Module A M]:ℕ :=
  S.mult i (S.Soc M)
abbrev Q5 (M:Type) [ZAG M] [Module A M]:Type :=
  ∀ i:Fin n,Fin (S.qb6 i M) → S.Inj i
lemma qbt (M:Type) [ZAG M] [Module A M] :
    Module.Injective A (S.Q5 M) :=
  qfc _ fun i=>qfc _ fun _ => S.qa5 i
lemma qgc (M:Type) [ZAG M] [Module A M]:S.Qi (S.Q5 M) :=
  S.qbx _ fun i=>S.qbx _ fun _ => S.qan i
lemma qdv (M:Type) [ZAG M] [Module A M] (hM:S.Qi M) :
    ∃ f:M →ₗ[A] S.Q5 M,Injective f ∧
      (∀ (N:ZSb A (S.Q5 M)),N ≠ ⊥ → N ⊓ f.range ≠ ⊥):=by
  let _ : Module K (S.Soc M):=Module.compHom (S.Soc M) (algebraMap K A)
  have hSoc:FiniteDimensional K (S.Soc M) :=
    S.qf (S.Soc M).subtype zVI hM
  let b:∀ i:Fin n,Basis (Fin (S.qb6 i M)) K (S.Qo i (S.Soc M)) :=
    fun i=>Module.finBasis K (S.Qo i (S.Soc M))
  let f0:S.Soc M →ₗ[A] S.Q5 M :=
    { toFun:=fun z i t =>
        (S.qeu i (S.Soc M)).symm ((b i).coord t) z
      map_add':=fun u v=>funext fun i=>funext fun t=>zMa _ u v
      map_smul':=fun r u=>funext fun i=>funext fun t=>zMs _ r u }
  have:=S.qbt M
  obtain ⟨f,hf⟩:=Module.Injective.out (S.Soc M).subtype zVI f0
  have ves:Injective f0:=fun z1 z2 hz=>by
    rw [← zSZ];let z:=z1-z2
    have hz0:f0 z=0:=by rw [zM3,hz,zsf]
    have hzi:∀ i:Fin n,S.e i•z=0:=fun i=>by
      let zi:S.Qo i (S.Soc M) :=
        ⟨S.e i•z,by show S.e i•(S.e i•z) = _;rw [← mul_smul,S.e_idem]⟩
      have vfi:∀ t,(b i).repr zi t=0:=fun t=>by
        have:=zCA (fun φ => φ ⟨S.e i,S.e_idem i⟩)
          (zCf (zCf hz0 i) t)
        exact this
      have hiz:zi=0:=(b i).repr.injective (Finsupp.ext fun t=>(vfi t).trans (by simp))
      exact zCA Subtype.val hiz
    change z=0;rw [← one_smul A z,← S.sum_e,zSm];simp [hzi]
  have ve7:Injective f:=fun x1 x2 hx=>by
    by_contra hne
    obtain ⟨y,hy_sp,hy0,hyJ⟩:=qas (K:=K) (A:=A) (sub_ne_zero.mpr hne)
    have hfy:f y=0:=Submodule.span_induction
      (fun w hw=>by rcases hw with rfl;rw [zM3,hx,zsf])
      (zMz f) (fun a b _ _ ha hb=>by rw [zMa,ha,hb,za0])
      (fun r a _ ha=>by rw [zMs,ha,zs0]) hy_sp
    have hf0y:f0 ⟨y,hyJ⟩=0:=(hf ⟨y,hyJ⟩).symm.trans hfy
    exact hy0 (zCA Subtype.val (ves (hf0y.trans (zMz f0).symm)))
  refine ⟨f,ve7,fun N hN => ?_⟩
  classical
  obtain ⟨w,hwN,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hN
  obtain ⟨g,hg_sp,hg0,hgJ⟩:=qas (K:=K) (A:=A) hw0
  have hgN:g∈N:=Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwN) hg_sp
  have ⟨i,t,hgt⟩:∃ i t,g i t≠0:=by
    by_contra h;push Not at h
    exact hg0 (funext fun i=>funext fun t=>h i t)
  have vg7:∀ j s,g j s=S.qcn j ⟨(g j s) ⟨S.e j,S.e_idem j⟩⟩:=fun j s=>by
    ext x
    have hxJ:=S.qaf x.1
    have h0:(g j s) ⟨S.e j*(x.1-∑ k,algebraMap K A (S.coord k x.1)*S.e k),
        by show S.e j * _ = _;rw [← zAs,S.e_idem]⟩=0:=by
      have:=zCA (fun φ => φ ⟨S.e j,S.e_idem j⟩)
        (zCf (zCf (hgJ _ hxJ) j) s)
      exact this
    have van:(⟨S.e j*(x.1-∑ k,algebraMap K A (S.coord k x.1)*S.e k),
        by show S.e j * _ = _;rw [← zAs,S.e_idem]⟩:S.Qn j) =
        x-S.coord j x.1•⟨S.e j,S.e_idem j⟩:=zSE (by
      show S.e j*(x.1-∑ k,algebraMap K A (S.coord k x.1)*S.e k) =
        x.1-S.coord j x.1•S.e j
      rw [zmb,x.2,zFm,zF1 j]
      · rw [← zAs,← zAC,zAs,S.e_idem,zAS]
      · intro k _ hkj;rw [← zAs,← zAC,zAs,S.e_orth hkj.symm,zm0]
      · intro h;exact absurd (zMU j) h)
    rw [van,zM3,zMs,zEM,zSZ] at h0;exact h0
  let z:S.Soc M:=∑ j:Fin n,∑ s:Fin (S.qb6 j M),
    ((g j s) ⟨S.e j,S.e_idem j⟩•b j s).1
  have hfz:f0 z=g:=by
    refine funext fun j=>funext fun s=>zLE fun (x:S.Qn j) => ?_
    have hfj:=zCA (fun (l:S.Qn j →ₗ[K] K)=>l x) (vg7 j s)
    change (f0 z j s) x=(g j s) x;rw [hfj]
    change ((b j).coord s) ⟨x.1•z,_⟩=S.coord j x.1*(g j s) ⟨S.e j,S.e_idem j⟩
    have hxz:x.1•z=algebraMap K A (S.coord j x.1) •
        ∑ s',((g j s') ⟨S.e j,S.e_idem j⟩•b j s').1:=by
      have h1:=z.2 _ (S.qaf x.1)
      have hz1:x.1•z=∑ k,(algebraMap K A (S.coord k x.1)*S.e k)•z:=by
        apply zSE
        have h1':=h1;rw [sub_smul] at h1'
        exact (sub_eq_zero.mp h1').trans (by
          rw [zSm]
          exact (AddSubmonoidClass.coe_finsetSum (fun k:Fin n=>(algebraMap K A (S.coord k x.1)*S.e k)•z) univ).symm)
      rw [hz1,zF1 j]
      · rw [mul_smul];congr 1
        simp only [z,zSs];rw [zF1 j]
        · exact zFC rfl fun s' _ => ((g j s') ⟨S.e j,S.e_idem j⟩•b j s').2
        · intro k _ hkj
          refine zFZ fun s' _ => ?_
          have hk:S.e k•((g k s') ⟨S.e k,S.e_idem k⟩•b k s').1 = _ :=
            ((g k s') ⟨S.e k,S.e_idem k⟩•b k s').2
          rw [← hk,← mul_smul,S.e_orth hkj.symm,z0s]
        · intro h;exact absurd (zMU j) h
      · intro k _ hkj
        have hc0:S.coord k x.1=0:=by rw [← x.2,zMm,S.qaj,if_neg hkj.symm,z0m]
        rw [hc0,zMz,z0m,z0s]
      · intro h;exact absurd (zMU j) h
    have vep:(⟨x.1•z,by show S.e j•(x.1•z) = _;rw [← mul_smul,x.2]⟩ :
        S.Qo j (S.Soc M)) =
        S.coord j x.1•∑ s',(g j s') ⟨S.e j,S.e_idem j⟩•b j s' :=
      zSE (hxz.trans (zCA (algebraMap K A (S.coord j x.1) • ·)
        (AddSubmonoidClass.coe_finsetSum _ _).symm))
    rw [vep,zMs,zEM,map_sum,zF1 s]
    · simp [Module.Basis.coord_apply]
    · intro s' _ hs's;simp [Module.Basis.coord_apply,hs's]
    · intro h;exact absurd (zMU s) h
  intro vbd;exact hg0 ((zMb A).mp (vbd ▸ ⟨hgN,z.1,(hf z).trans hfz⟩))
noncomputable def qac (M:Type) [ZAG M] [Module A M]:M →ₗ[A] S.Q5 M :=
  by classical exact if h:S.Qi M then zCh (S.qdv M h) else 0
lemma qcs {M:Type} [ZAG M] [Module A M] (hM:S.Qi M) :
    Injective (S.qac M):=by
  classical
  unfold qac;rw [dif_pos hM];exact (zCS (S.qdv M hM)).1
lemma qcy {M:Type} [ZAG M] [Module A M] (hM:S.Qi M)
    {N:ZSb A (S.Q5 M)} (hN:N ≠ ⊥) :
    N ⊓ LinearMap.range (S.qac M) ≠ ⊥:=by
  classical
  unfold qac;rw [dif_pos hM];exact (zCS (S.qdv M hM)).2 N hN
abbrev Qv (M:Type) [ZAG M] [Module A M]:Type :=
  S.Q5 M⧸LinearMap.range (S.qac M)
lemma qay {M:Type} [ZAG M] [Module A M]:S.Qi (S.Qv M) :=
  S.qh (Submodule.mkQ _) (zMS _) (S.qgc M)
noncomputable def Q7 (S:Qb K A n) :
    ℕ → (M:Type) → (g:ZAG M) → (@Module A M _ g.toAddCommMonoid) →
      Σ X:Type,Σ gx:ZAG X,@Module A X _ gx.toAddCommMonoid
  | 0, M, g, m => ⟨M, g, m⟩
  | k + 1, M, g, m =>
      letI:ZAG M:=g
      letI:Module A M:=m
      S.Q7 k (S.Qv M) inferInstance inferInstance
abbrev Qp (S:Qb K A n) (k:ℕ) (M:Type) [g:ZAG M]
    [m:Module A M]:Type :=
  (S.Q7 k M g m).1
noncomputable instance qgp (S:Qb K A n) (k:ℕ) (M:Type)
    [g:ZAG M] [m:Module A M]:ZAG (S.Qp k M) :=
  (S.Q7 k M g m).2.1
noncomputable instance qgl (S:Qb K A n) (k:ℕ) (M:Type)
    [g:ZAG M] [m:Module A M]:Module A (S.Qp k M) :=
  (S.Q7 k M g m).2.2
lemma qel (S:Qb K A n):∀ (k:ℕ) {M:Type} [ZAG M] [Module A M],
    S.Qi M → S.Qi (S.Qp k M)
  | 0, _, _, _, hM => hM
  | k + 1, M, _, _, _ => S.qel k (M := S.Qv M) S.qay
lemma qe3 (S:Qb K A n) {M:Type} [ZAG M] [Module A M]
    (h0:∀ s,S.qb6 s M=0):ZSg (S.Qv M):=by
  have:ZSg (S.Q5 M) :=
    ⟨fun a b=>funext fun s=>funext fun t=>Fin.elim0 (h0 s ▸ t)⟩
  exact ⟨fun a b=>by
    obtain ⟨u,rfl⟩:=Submodule.Quotient.mk_surjective _ a
    obtain ⟨v,rfl⟩:=Submodule.Quotient.mk_surjective _ b;exact zCA Submodule.Quotient.mk (zEl u v)⟩
lemma qb3 (S:Qb K A n) :
    ∀ (k:ℕ) {M:Type} [ZAG M] [Module A M],
      (∀ s,S.qb6 s (S.Qp k M)=0) → ZSg (S.Qp (k+1) M)
  | 0, M, _, _, h0 => S.qe3 (M := M) h0
  | k + 1, M, _, _, h0 => S.qb3 k (M := S.Qv M) h0
lemma qbe (S:Qb K A n) :
    ∀ (d:ℕ) {M:Type} [ZAG M] [Module A M],S.Qi M →
      (ModuleDomDimAtLeast A d M ↔
        ∀ k < d,Projective A (S.Q5 (S.Qp k M))):=by
  intro d;induction d with
  | zero => intro _; simp [ModuleDomDimAtLeast]
  | succ d ih =>
    intro M _ _ hM
    constructor
    · rintro ⟨E,gE,mE,hpE,hiE,f,hf,hd⟩
      let _ := gE;let _ := mE;have:=hpE;have:=hiE
      obtain ⟨α,hα⟩:=Module.Injective.out (S.qac M) (S.qcs hM) f
      have hα_inj:Injective α:=by
        rw [← zKB]
        by_contra hne
        obtain ⟨y,⟨hyk,x,rfl⟩,hy0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (S.qcy hM hne)
        have hfx:f x=0:=(hα x).symm.trans hyk;exact hy0 (by rw [hf (hfx.trans (zMz f).symm),zMz])
      have:=S.qbt M
      obtain ⟨β,hβ⟩:=Module.Injective.out α hα_inj LinearMap.id
      have vf8:Projective A (S.Q5 M) :=
        zPS α β (zLE hβ)
      let Q:=LinearMap.ker β
      have vh8:(S.Q5 M × Q) ≃ₗ[A] E :=
        { toFun:=fun p => α p.1+p.2.1
          invFun:=fun z=>(β z,⟨z - α (β z),by rw [zMK,zM3,show β (α (β z)) = β z from hβ (β z),zsf]⟩)
          map_add':=fun p q=>by simp;abel
          map_smul':=fun r p=>by simp [smul_add]
          left_inv:=fun p=>Prod.ext
            (by show β (α p.1+p.2.1)=p.1;rw [zMa,hβ p.1,LinearMap.mem_ker.mp p.2.2,za0];rfl)
            (zSE (by show α p.1+p.2.1 - α (β (α p.1+p.2.1))=p.2.1;rw [zMa,hβ p.1,LinearMap.mem_ker.mp p.2.2,za0];exact add_sub_cancel_left _ _))
          right_inv:=fun z=>by simp }
      let qMap:E →ₗ[A] S.Qv M × Q :=
        { toFun:=fun z=>(Submodule.mkQ _ (β z),
            ⟨z - α (β z),by rw [zMK,zM3,hβ,zIA,zsf]⟩)
          map_add':=fun a b=>Prod.ext (by simp) (zSE (by simp;abel))
          map_smul':=fun r a=>Prod.ext (by show Submodule.mkQ _ (β (r•a))=r•Submodule.mkQ _ (β a);rw [zMs,zMs]) (zSE (by show r•a - α (β (r•a))=r•(a - α (β a));rw [zMs,zMs,smul_sub])) }
      have vf3:Surjective qMap:=fun ⟨c,v⟩=>by
        obtain ⟨u,rfl⟩:=zMS _ c
        exact ⟨α u+v.1,Prod.ext
          (by
              show Submodule.mkQ _ (β (α u+v.1)) = _
              rw [zMa,show β (α u)=u from hβ u,LinearMap.mem_ker.mp v.2,za0])
          (zSE (by
                           show α u+v.1 - α (β (α u+v.1))=v.1
                           rw [zMa,show β (α u)=u from hβ u,LinearMap.mem_ker.mp v.2,za0,add_sub_cancel_left]))⟩
      have vhl:qMap.ker=f.range:=by
        ext z;refine ⟨fun hz => ?_,fun ⟨x,hx⟩ => ?_⟩
        · obtain ⟨x,hx⟩:=(zS0 _).mp (zCA Prod.fst hz)
          have hzv:z = α (β z):=sub_eq_zero.mp (zCA (fun p=>p.2.1) hz)
          exact ⟨x,by rw [hzv,← hx,hα x]⟩
        · subst hx
          have hβf : β (f x)=S.qac M x:=by rw [← hα x];exact hβ _
          exact Prod.ext
            (by
                show Submodule.mkQ _ (β (f x))=0;rw [hβf];exact (zS0 _).mpr ⟨x,rfl⟩)
            (zSE (by show f x - α (β (f x))=0;rw [hβf,hα x,zsf]))
      let qEqv:(E⧸f.range) ≃ₗ[A] S.Qv M × Q :=
        (Submodule.quotEquivOfEq _ _ vhl.symm).trans (qMap.quotKerEquivOfSurjective vf3)
      have hdC:ModuleDomDimAtLeast A d (S.Qv M) :=
        ((qae d).mp ((qm qEqv d).mp hd)).1
      have hih:=(ih S.qay).mp hdC
      intro k hk
      rcases k with _ | k
      · exact vf8
      · exact hih k (by omega)
    · intro vap
      refine ⟨S.Q5 M,inferInstance,inferInstance,vap 0 (by omega),S.qbt M,
        S.qac M,S.qcs hM,
        (ih S.qay).mpr fun k hk=>vap (k+1) (by omega)⟩
def Q3 (S:Qb K A n):ℕ → ∀ (M N:Type) [ZAG M] [Module A M] [ZAG N] [Module A N],Prop
  | 0, M, N, _, _, _, _ => ∀ f : M →ₗ[A] N, f = 0
  | 1, M, N, _, _, _, _ =>
      ∀ g:M →ₗ[A] S.Qv N,∃ h:M →ₗ[A] S.Q5 N,(Submodule.mkQ _).comp h=g
  | k + 2, M, N, _, _, _, _ => S.Q3 (k + 1) M (S.Qv N)
lemma qf4 (S:Qb K A n) (k:ℕ) (M N:Type) [ZAG M] [Module A M]
    [ZAG N] [Module A N] :
    S.Q3 (k+2) M N↔S.Q3 (k+1) M (S.Qv N):=Iff.rfl
lemma qes (S:Qb K A n):∀ (k:ℕ) (P N:Type) [ZAG P] [Module A P]
    [Projective A P] [ZAG N] [Module A N],S.Q3 (k+1) P N
  | 0, _, _, _, _, _, _, _ => fun g =>
      Module.projective_lifting_property (Submodule.mkQ _) g (zMS _)
  | k + 1, P, N, _, _, _, _, _ => S.qes k P (S.Qv N)
lemma qx (S:Qb K A n):∀ (k:ℕ) (M N:Type) [ZAG M] [Module A M]
    [ZAG N] [Module A N] [ZSg N],S.Qi N → S.Q3 k M N
  | 0, _, _, _, _, _, _, _, _ => fun f => zLE fun _ => zEl _ _
  | 1, _, N, _, _, _, _, _, _ => fun g => by
      have:ZSg (S.Soc N):=inferInstance
      have h0:∀ i,S.qb6 i N=0:=fun i=>by
        let _ : Module K (S.Soc N):=Module.compHom (S.Soc N) (algebraMap K A);exact zFS
      have:ZSg (S.Q5 N):=⟨fun a b=>funext fun i=>funext fun t =>
        Fin.elim0 (h0 i ▸ t)⟩
      have:ZSg (S.Qv N):=inferInstance
      exact ⟨0,zLE fun _ => zEl _ _⟩
  | k + 2, M, N, _, _, _, _, _, _ => by
      have:ZSg (S.Soc N):=inferInstance
      have h0:∀ i,S.qb6 i N=0:=fun i=>by
        let _ : Module K (S.Soc N):=Module.compHom (S.Soc N) (algebraMap K A);exact zFS
      have:ZSg (S.Q5 N):=⟨fun a b=>funext fun i=>funext fun t =>
        Fin.elim0 (h0 i ▸ t)⟩
      have:ZSg (S.Qv N):=inferInstance
      exact S.qx (k+1) M (S.Qv N) S.qay
lemma qfs (k:ℕ) (M Q:Type) [ZAG M] [Module A M]
    [ZAG Q] [Module A Q] (hQi:Module.Injective A Q) (hQ:S.Qi Q) :
    S.Q3 (k+1) M Q:=by
  have:=hQi
  obtain ⟨r,hr⟩:=Module.Injective.out (S.qac Q) (S.qcs hQ) LinearMap.id
  have vem:r.ker = ⊥:=by
    by_contra hne
    obtain ⟨y,⟨hyk,x,rfl⟩,hy0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (S.qcy hQ hne)
    exact hy0 (by rw [show x=0 from (hr x).symm.trans hyk,zMz])
  have vaj:Surjective (S.qac Q):=fun y =>
    ⟨r y,by
      have vgb:S.qac Q (r y)-y∈r.ker:=by rw [zMK,zM3,show r (S.qac Q (r y))=r y from hr (r y),zsf]
      rw [vem] at vgb;exact sub_eq_zero.mp vgb⟩
  have:ZSg (S.Qv Q):=⟨fun a b=>by
    obtain ⟨u,rfl⟩:=zMS _ a
    obtain ⟨v,rfl⟩:=zMS _ b
    obtain ⟨x,rfl⟩:=vaj u;obtain ⟨y,rfl⟩:=vaj v
    have h1:(Submodule.mkQ (LinearMap.range (S.qac Q))) (S.qac Q x)=0 :=
      (zS0 _).mpr ⟨x,rfl⟩
    have h2:(Submodule.mkQ (LinearMap.range (S.qac Q))) (S.qac Q y)=0 :=
      (zS0 _).mpr ⟨y,rfl⟩
    rw [h1,h2]⟩
  cases k with
  | zero => exact fun g => ⟨0, zLE fun _ => zEl _ _⟩
  | succ k => exact S.qx (k + 1) M (S.Qv Q) S.qay
lemma qk {L P M N:Type} [ZAG L] [Module A L]
    [ZAG P] [Module A P] [Projective A P]
    [ZAG M] [Module A M] [ZAG N] [Module A N] (hN:S.Qi N)
    (ι : L →ₗ[A] P) (q:P →ₗ[A] M) (hι : Injective ι) (hq:Surjective q)
    (hex:q.ker=LinearMap.range ι) :
    S.Q3 1 M N↔∀ φ : L →ₗ[A] N,∃ ψ : P →ₗ[A] N,ψ.comp ι = φ:=by
  let jN:=S.qac N
  have hjN:=S.qcs hN
  let πN:=Submodule.mkQ (jN.range)
  have:=S.qbt N
  constructor
  · intro h1 φ
    obtain ⟨α,hα⟩:=Module.Injective.out ι hι (jN.comp φ)
    let g:M →ₗ[A] S.Qv N :=
      { toFun:=fun m => πN (α (zCh (hq m)))
        map_add':=fun m1 m2=>by
          have hd:zCh (hq (m1+m2)) -
              (zCh (hq m1)+zCh (hq m2))∈q.ker:=by
            rw [zMK,zM3,zMa,zCS (hq (m1+m2)),
              zCS (hq m1),zCS (hq m2),zsf]
          obtain ⟨l,hl⟩:=hex ▸ hd
          have h0 : πN (α (ι l))=0:=by rw [hα l];exact (zS0 _).mpr ⟨φ l,rfl⟩
          rw [hl,zM3,zM3,zSZ,zMa,zMa] at h0;exact h0
        map_smul':=fun r m=>by
          have hd:zCh (hq (r•m))-r•zCh (hq m) ∈
              q.ker:=by
            rw [zMK,zM3,zMs,zCS (hq (r•m)),
              zCS (hq m),zsf]
          obtain ⟨l,hl⟩:=hex ▸ hd
          have h0 : πN (α (ι l))=0:=by rw [hα l];exact (zS0 _).mpr ⟨φ l,rfl⟩
          rw [hl,zM3,zM3,zSZ,zMs,zMs] at h0;exact h0 }
    have hgq:∀ p:P,g (q p) = πN (α p):=fun p=>by
      obtain ⟨l,hl⟩:=hex ▸ (show zCh (hq (q p))-p∈q.ker by
        rw [zMK,zM3,zCS (hq (q p)),zsf])
      have h0 : πN (α (ι l))=0:=by rw [hα l];exact (zS0 _).mpr ⟨φ l,rfl⟩
      rw [hl,zM3,zM3,zSZ] at h0;exact h0
    obtain ⟨h,hh⟩:=h1 g
    have hin:∀ p:P,∃ z:N,jN z = α p-h (q p):=fun p =>
      (zS0 _).mp (by
        change πN (α p-h (q p))=0
        rw [zM3,show πN (h (q p))=g (q p) from zCA (fun k=>k (q p)) hh,
          hgq p,zsf])
    refine ⟨
            { toFun:=fun p=>zCh (hin p)
              map_add':=fun a b=>hjN (by
                have hc1:=zCS (hin (a+b))
                have hc2:=zCS (hin a)
                have hc3:=zCS (hin b);rw [hc1];simp only [zMa];rw [hc2,hc3];abel)
              map_smul':=fun r a=>hjN (by
                have hc1:=zCS (hin (r•a))
                have hc2:=zCS (hin a)
                dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs];rw [hc2,smul_sub]) },
      zLE fun l=>hjN (by
        change jN (zCh (hin (ι l)))=jN (φ l)
        rw [zCS (hin (ι l)),hα l,
          show q (ι l)=0 from LinearMap.mem_ker.mp (hex ▸ ⟨l,rfl⟩),zMz,zb0];rfl)⟩
  · intro hext g
    obtain ⟨α,hα⟩:=Module.projective_lifting_property πN (g.comp q)
      (zMS _)
    have hin:∀ l:L,∃ z:N,jN z = α (ι l):=fun l=>by
      have:=zCA (fun k=>k (ι l)) hα
      have hq0:q (ι l)=0:=LinearMap.mem_ker.mp (hex ▸ ⟨l,rfl⟩)
      change Submodule.Quotient.mk (α (ι l))=g (q (ι l)) at this;rw [hq0,zMz] at this
      exact LinearMap.mem_range.mp ((zS0 _).mp this)
    let φ : L →ₗ[A] N :=
      { toFun:=fun l=>zCh (hin l)
        map_add':=fun a b=>hjN (by
          have hc1:=zCS (hin (a+b))
          have hc2:=zCS (hin a)
          have hc3:=zCS (hin b)
          refine hc1.trans ((by rw [zMa,zMa] : α (ι (a+b)) = α (ι a) + α (ι b)).trans ?_)
          symm;exact (zMa jN _ _).trans (congrArg₂ (· + ·) hc2 hc3))
        map_smul':=fun r a=>hjN (by
          have hc1:=zCS (hin (r•a))
          have hc2:=zCS (hin a)
          dsimp only [RingHom.id_apply]
          refine hc1.trans ((by rw [zMs,zMs] : α (ι (r•a))=r • α (ι a)).trans ?_)
          symm;exact (zMs jN r _).trans (zCA (r • ·) hc2)) }
    obtain ⟨ψ,hψ⟩:=hext φ
    let β : P →ₗ[A] S.Q5 N := α - jN.comp ψ
    have hβ0:∀ l:L,β (ι l)=0:=fun l=>by
      simp only [β,LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply]
      rw [show ψ (ι l) = φ l from zCA (fun k=>k l) hψ,
        show jN (φ l) = α (ι l) from zCS (hin l),zsf]
    let h:M →ₗ[A] S.Q5 N :=
      { toFun:=fun m => β (zCh (hq m))
        map_add':=fun m1 m2=>by
          obtain ⟨l,hl⟩:=hex ▸ (show zCh (hq (m1+m2)) -
              (zCh (hq m1)+zCh (hq m2))∈q.ker by
            rw [zMK,zM3,zMa,zCS (hq (m1+m2)),
              zCS (hq m1),zCS (hq m2),zsf])
          have:=hβ0 l;rw [hl,zM3,zSZ,zMa] at this;exact this
        map_smul':=fun r m=>by
          obtain ⟨l,hl⟩:=hex ▸ (show zCh (hq (r•m)) -
              r•zCh (hq m)∈q.ker by
            rw [zMK,zM3,zMs,zCS (hq (r•m)),
              zCS (hq m),zsf])
          have:=hβ0 l;rw [hl,zM3,zSZ,zMs] at this;exact this }
    refine ⟨h,zLE fun m => ?_⟩
    let p:=zCh (hq m)
    have hp:q p=m:=zCS (hq m)
    show πN (α p-jN (ψ p))=g m
    rw [zM3,show πN (jN (ψ p))=0 from (zS0 _).mpr ⟨ψ p,rfl⟩,
      zb0]
    have:=zCA (fun k=>k p) hα
    simpa [hp] using this
lemma qu (S:Qb K A n):∀ (k:ℕ) {L P M N:Type} [ZAG L] [Module A L]
    [ZAG P] [Module A P] [Projective A P]
    [ZAG M] [Module A M] [ZAG N] [Module A N]
    (ι : L →ₗ[A] P) (q:P →ₗ[A] M),
    Injective ι → Surjective q → q.ker=LinearMap.range ι →
    S.Qi N → (S.Q3 (k+2) M N↔S.Q3 (k+1) L N)
  | 0, L, P, M, N, _, _, _, _, _, _, _, _, _, ι, q, hι, hq, hex, _ => by
    rw [qf4,S.qk S.qay ι q hι hq hex]
    let πN:=Submodule.mkQ (LinearMap.range (S.qac N))
    have:=S.qbt N
    constructor
    · intro hext g
      obtain ⟨ψ,hψ⟩:=hext g
      obtain ⟨α,hα⟩:=Module.projective_lifting_property πN ψ (zMS _)
      exact ⟨α.comp ι,zLE fun l=>by
        have h1:=zCA (fun k=>k (ι l)) hα
        have h2:=zCA (fun k=>k l) hψ;exact h1.trans h2⟩
    · intro hL φ
      obtain ⟨h,hh⟩:=hL φ
      obtain ⟨α,hα⟩:=Module.Injective.out ι hι h
      exact ⟨πN.comp α,zLE fun l=>by show πN (α (ι l)) = φ l;rw [hα l];exact zCA (fun k=>k l) hh⟩
  | k + 1, L, P, M, N, _, _, _, _, _, _, _, _, _, ι, q, hι, hq, hex, _ =>
    S.qu k ι q hι hq hex S.qay
lemma qcg (S:Qb K A n):∀ (k:ℕ) {M N1 N2 N3:Type} [ZAG M] [Module A M]
    [ZAG N1] [Module A N1] [ZAG N2] [Module A N2] [ZAG N3] [Module A N3],
    S.Qi M → S.Qi N1 → S.Qi N2 → S.Qi N3 →
    ∀ (ι : N1 →ₗ[A] N2) (π : N2 →ₗ[A] N3),
    Injective ι → Surjective π → LinearMap.ker π = LinearMap.range ι →
    (S.Q3 k M N1 → S.Q3 k M N3 → S.Q3 k M N2) ∧
    (S.Q3 (k+1) M N2 → S.Q3 k M N3 → S.Q3 (k+1) M N1) ∧
    (S.Q3 k M N2 → S.Q3 (k+1) M N1 → S.Q3 k M N3)
  | 0, M, N1, N2, N3, _, _, _, _, _, _, _, _, hM, h1, h2, h3, ι, π, hι, hπ, hex => by
    let q:=S.qah M hM
    have hq:=(S.q9 hM).1
    let L:=q.ker
    let j:L →ₗ[A] S.Qz M:=L.subtype
    have hj:Injective j:=zVI
    have vas:q.ker=j.range:=(zRS L).symm
    refine ⟨fun h01 h03 f=>zLE fun m => ?_,
      fun h12 h03=>(S.qk h1 j q hj hq vas).mpr fun φ => ?_,
      fun h02 h11 f=>zLE fun m => ?_⟩
    · have h0 : π.comp f=0:=h03 _
      have hin:∀ x,∃ y:N1,ι y=f x:=fun x =>
        (SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (zCA (fun k=>k x) h0)
      let f1:M →ₗ[A] N1 :=
        { toFun:=fun x=>zCh (hin x)
          map_add':=fun a b=>hι (by
            have hc1:=zCS (hin (a+b))
            have hc2:=zCS (hin a)
            have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
          map_smul':=fun r a=>hι (by
            have hc1:=zCS (hin (r•a))
            have hc2:=zCS (hin a)
            dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) }
      have hf1m : ι (f1 m)=f m:=zCS (hin m)
      rw [← hf1m,show f1 m=0 from zCA (fun k=>k m) (h01 f1),
        zMz];rfl
    · obtain ⟨ψ,hψ⟩:=(S.qk h2 j q hj hq vas).mp h12 (ι.comp φ)
      have hπ0:∀ l:L,π (ψ (j l))=0:=fun l=>by
        rw [show ψ (j l) = ι (φ l) from zCA (fun k=>k l) hψ]
        exact LinearMap.mem_ker.mp (hex ▸ ⟨φ l,rfl⟩)
      let g3:M →ₗ[A] N3 :=
        { toFun:=fun m => π (ψ (zCh (hq m)))
          map_add':=fun a b=>by
            let d:L:=⟨zCh (hq (a+b)) -
                (zCh (hq a)+zCh (hq b)),by
              have hc1:=zCS (hq (a+b))
              have hc2:=zCS (hq a)
              have hc3:=zCS (hq b)
              rw [zMK,zM3,hc1,zMa,
                hc2,hc3,zsf]⟩
            have:=hπ0 d;simp only [d,j,Submodule.coe_subtype,zM3,zMa,
              zSZ] at this;exact this
          map_smul':=fun r a=>by
            let d:L:=⟨zCh (hq (r•a))-r•zCh (hq a),by
              have hc1:=zCS (hq (r•a))
              have hc2:=zCS (hq a)
              rw [zMK,zM3,hc1,zMs,
                hc2,zsf]⟩
            have:=hπ0 d;simp only [d,j,Submodule.coe_subtype,zM3,zMs,
              zSZ] at this;exact this }
      have hg30:=h03 g3
      have hin:∀ p,∃ y:N1,ι y = ψ p:=fun p=>(SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (by
        let d:L:=⟨p-zCh (hq (q p)),by
          rw [zMK,zM3,zCS (hq (q p)),zsf]⟩
        have hd:=hπ0 d;simp only [d,j,Submodule.coe_subtype,zM3,zSZ] at hd
        rw [hd];exact zCA (fun k=>k (q p)) hg30)
      exact ⟨
             { toFun:=fun p=>zCh (hin p)
               map_add':=fun a b=>hι (by
                 have hc1:=zCS (hin (a+b))
                 have hc2:=zCS (hin a)
                 have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
               map_smul':=fun r a=>hι (by
                 have hc1:=zCS (hin (r•a))
                 have hc2:=zCS (hin a)
                 dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) },
        zLE fun l=>hι (by
          change ι (zCh (hin (j l))) = ι (φ l);rw [zCS (hin (j l))];exact zCA (fun k=>k l) hψ)⟩
    · obtain ⟨α,hα⟩:=Module.projective_lifting_property π (f.comp q) hπ
      have hin:∀ l:L,∃ y:N1,ι y = α (j l):=fun l=>(SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (by
        have:=zCA (fun k=>k (j l)) hα
        simpa [show q (j l)=0 from l.2] using this)
      let φ : L →ₗ[A] N1 :=
        { toFun:=fun l=>zCh (hin l)
          map_add':=fun a b=>hι (by
            have hc1:=zCS (hin (a+b))
            have hc2:=zCS (hin a)
            have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
          map_smul':=fun r a=>hι (by
            have hc1:=zCS (hin (r•a))
            have hc2:=zCS (hin a)
            dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) }
      obtain ⟨β,hβ⟩:=(S.qk h1 j q hj hq vas).mp h11 φ
      let γ : S.Qz M →ₗ[A] N2 := α - ι.comp β
      have hγ0:∀ l:L,γ (j l)=0:=fun l=>by
        simp only [γ,LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply]
        rw [show β (j l) = φ l from zCA (fun k=>k l) hβ,
          show ι (φ l) = α (j l) from zCS (hin l),zsf]
      let g2:M →ₗ[A] N2 :=
        { toFun:=fun x => γ (zCh (hq x))
          map_add':=fun a b=>by
            let d:L:=⟨zCh (hq (a+b)) -
                (zCh (hq a)+zCh (hq b)),by
              have hc1:=zCS (hq (a+b))
              have hc2:=zCS (hq a)
              have hc3:=zCS (hq b)
              rw [zMK,zM3,hc1,zMa,
                hc2,hc3,zsf]⟩
            have:=hγ0 d;simp only [d,j,Submodule.coe_subtype,zM3,zMa,
              zSZ] at this;exact this
          map_smul':=fun r a=>by
            let d:L:=⟨zCh (hq (r•a))-r•zCh (hq a),by
              have hc1:=zCS (hq (r•a))
              have hc2:=zCS (hq a)
              rw [zMK,zM3,hc1,zMs,
                hc2,zsf]⟩
            have:=hγ0 d;simp only [d,j,Submodule.coe_subtype,zM3,zMs,
              zSZ] at this;exact this }
      have hg20:=zCA (fun k=>k m) (h02 g2)
      let p:=zCh (hq m)
      have hαβ : α p = ι (β p):=sub_eq_zero.mp hg20
      have hfm : π (α p)=f m:=by
        have:=zCA (fun k=>k p) hα
        simpa [show q p=m from Classical.choose_spec (hq m)] using this
      rw [← hfm,hαβ];exact LinearMap.mem_ker.mp (hex ▸ ⟨β p,rfl⟩)
  | 1, M, N1, N2, N3, _, _, _, _, _, _, _, _, hM, h1, h2, h3, ι, π, hι, hπ, hex => by
    let q:=S.qah M hM
    have hq:=(S.q9 hM).1
    let L:=q.ker
    let j:L →ₗ[A] S.Qz M:=L.subtype
    have hj:Injective j:=zVI
    have vas:q.ker=j.range:=(zRS L).symm
    have hL:S.Qi L:=S.qf j hj (S.qd3 M)
    obtain ⟨_,r2,r3⟩:=S.qcg 0 hL h1 h2 h3 ι π hι hπ hex
    refine ⟨fun h11 h13=>(S.qk h2 j q hj hq vas).mpr fun φ => ?_,
      fun h22 h13 => ?_,
      fun h12 h21=>(S.qk h3 j q hj hq vas).mpr fun φ => ?_⟩
    · obtain ⟨ψ3,hψ3⟩:=(S.qk h3 j q hj hq vas).mp h13 (π.comp φ)
      obtain ⟨α,hα⟩:=Module.projective_lifting_property π ψ3 hπ
      have hin:∀ l:L,∃ y:N1,ι y = φ l - α (j l):=fun l=>(SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (by
        rw [zM3,show π (α (j l)) = ψ3 (j l) from zCA (fun k=>k (j l)) hα,
          show ψ3 (j l) = π (φ l) from zCA (fun k=>k l) hψ3,zsf])
      let φ1:L →ₗ[A] N1 :=
        { toFun:=fun l=>zCh (hin l)
          map_add':=fun a b=>hι (by
            have hc1:=zCS (hin (a+b))
            have hc2:=zCS (hin a)
            have hc3:=zCS (hin b);rw [hc1,zMa,zMa,zMa,zMa,hc2,hc3];abel)
          map_smul':=fun r a=>hι (by
            have hc1:=zCS (hin (r•a))
            have hc2:=zCS (hin a)
            dsimp only [RingHom.id_apply];rw [hc1,zMs,zMs,zMs,zMs,hc2,smul_sub]) }
      obtain ⟨β,hβ⟩:=(S.qk h1 j q hj hq vas).mp h11 φ1
      exact ⟨α + ι.comp β,zLE fun l=>by
        simp only [LinearMap.add_apply,LinearMap.coe_comp,Function.comp_apply]
        rw [show β (j l) = φ1 l from zCA (fun k=>k l) hβ]
        change α (j l) + ι (zCh (hin l)) = φ l;rw [zCS (hin l),add_sub_cancel]⟩
    · rw [S.qu 0 j q hj hq vas h1]
      have hL2:S.Q3 1 L N2:=(S.qu 0 j q hj hq vas h2).mp h22
      have h13':=(S.qk h3 j q hj hq vas).mp h13
      let qL:=S.qah L hL
      have hqL:=(S.q9 hL).1
      let LL:=qL.ker
      let jL:LL →ₗ[A] S.Qz L:=LL.subtype
      have hjL:Injective jL:=zVI
      have vdu:qL.ker=jL.range:=(zRS LL).symm;rw [S.qk h1 jL qL hjL hqL vdu]
      intro φ
      obtain ⟨ψ,hψ⟩:=(S.qk h2 jL qL hjL hqL vdu).mp hL2 (ι.comp φ)
      have hπ0:∀ u:LL,π (ψ (jL u))=0:=fun u=>by
        rw [show ψ (jL u) = ι (φ u) from zCA (fun k=>k u) hψ]
        exact LinearMap.mem_ker.mp (hex ▸ ⟨φ u,rfl⟩)
      let g3:L →ₗ[A] N3 :=
        { toFun:=fun l => π (ψ (zCh (hqL l)))
          map_add':=fun a b=>by
            let d:LL:=⟨zCh (hqL (a+b)) -
                (zCh (hqL a)+zCh (hqL b)),by
              have hc1:=zCS (hqL (a+b))
              have hc2:=zCS (hqL a)
              have hc3:=zCS (hqL b)
              rw [zMK,zM3,hc1,zMa,
                hc2,hc3,zsf]⟩
            have:=hπ0 d;simp only [d,jL,Submodule.coe_subtype,zM3,zMa,
              zSZ] at this;exact this
          map_smul':=fun r a=>by
            let d:LL:=⟨zCh (hqL (r•a))-r•zCh (hqL a),by
              have hc1:=zCS (hqL (r•a))
              have hc2:=zCS (hqL a)
              rw [zMK,zM3,hc1,zMs,
                hc2,zsf]⟩
            have:=hπ0 d;simp only [d,jL,Submodule.coe_subtype,zM3,zMs,
              zSZ] at this;exact this }
      obtain ⟨θ3,hθ3⟩:=h13' g3
      obtain ⟨θ2,hθ2⟩:=Module.projective_lifting_property π θ3 hπ
      let ψ':S.Qz L →ₗ[A] N2 := ψ - θ2.comp (j.comp qL)
      have hin:∀ p,∃ y:N1,ι y = ψ' p:=fun p=>(SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (by
        simp only [ψ',LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply]
        rw [zM3,show π (θ2 (j (qL p))) = θ3 (j (qL p)) from LinearMap.congr_fun hθ2 (j (qL p)),
          show θ3 (j (qL p))=g3 (qL p) from zCA (fun k=>k (qL p)) hθ3]
        let d:LL:=⟨p-zCh (hqL (qL p)),by
          rw [zMK,zM3,zCS (hqL (qL p)),zsf]⟩
        have:=hπ0 d;simp only [d,jL,Submodule.coe_subtype,zM3] at this;exact this)
      exact ⟨
             { toFun:=fun p=>zCh (hin p)
               map_add':=fun a b=>hι (by
                 have hc1:=zCS (hin (a+b))
                 have hc2:=zCS (hin a)
                 have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
               map_smul':=fun r a=>hι (by
                 have hc1:=zCS (hin (r•a))
                 have hc2:=zCS (hin a)
                 dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) },
        zLE fun u=>hι (by
          change ι (zCh (hin (jL u))) = ι (φ u);rw [zCS (hin (jL u))]
          simp only [ψ',LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply,
            show qL (jL u)=0 from u.2,zMz,zb0]
          exact zCA (fun k=>k u) hψ)⟩
    · have hL1:S.Q3 1 L N1:=(S.qu 0 j q hj hq vas h1).mp h21
      have h12':=(S.qk h2 j q hj hq vas).mp h12
      let qL:=S.qah L hL
      have hqL:=(S.q9 hL).1
      let LL:=qL.ker
      let jL:LL →ₗ[A] S.Qz L:=LL.subtype
      have hjL:Injective jL:=zVI
      have vdu:qL.ker=jL.range:=(zRS LL).symm
      obtain ⟨αP,hαP⟩:=Module.projective_lifting_property π (φ.comp qL) hπ
      have hin:∀ u:LL,∃ y:N1,ι y = αP (jL u):=fun u=>(SetLike.ext_iff.mp hex _).mp <| LinearMap.mem_ker.mpr (by
        have:=zCA (fun k=>k (jL u)) hαP
        simpa [show qL (jL u)=0 from u.2] using this)
      let φ1:LL →ₗ[A] N1 :=
        { toFun:=fun u=>zCh (hin u)
          map_add':=fun a b=>hι (by
            have hc1:=zCS (hin (a+b))
            have hc2:=zCS (hin a)
            have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
          map_smul':=fun r a=>hι (by
            have hc1:=zCS (hin (r•a))
            have hc2:=zCS (hin a)
            dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) }
      obtain ⟨β,hβ⟩:=(S.qk h1 jL qL hjL hqL vdu).mp hL1 φ1
      let γ : S.Qz L →ₗ[A] N2 := αP - ι.comp β
      have hγ0:∀ u:LL,γ (jL u)=0:=fun u=>by
        simp only [γ,LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply]
        rw [show β (jL u) = φ1 u from zCA (fun k=>k u) hβ]
        change αP (jL u) - ι (zCh (hin u))=0;rw [zCS (hin u),zsf]
      let g2:L →ₗ[A] N2 :=
        { toFun:=fun l => γ (zCh (hqL l))
          map_add':=fun a b=>by
            let d:LL:=⟨zCh (hqL (a+b)) -
                (zCh (hqL a)+zCh (hqL b)),by
              have hc1:=zCS (hqL (a+b))
              have hc2:=zCS (hqL a)
              have hc3:=zCS (hqL b)
              rw [zMK,zM3,hc1,zMa,
                hc2,hc3,zsf]⟩
            have:=hγ0 d;simp only [d,jL,Submodule.coe_subtype,zM3,zMa,
              zSZ] at this;exact this
          map_smul':=fun r a=>by
            let d:LL:=⟨zCh (hqL (r•a))-r•zCh (hqL a),by
              have hc1:=zCS (hqL (r•a))
              have hc2:=zCS (hqL a)
              rw [zMK,zM3,hc1,zMs,
                hc2,zsf]⟩
            have:=hγ0 d;simp only [d,jL,Submodule.coe_subtype,zM3,zMs,
              zSZ] at this;exact this }
      obtain ⟨ψ2,hψ2⟩:=h12' g2
      exact ⟨π.comp ψ2,zLE fun l=>by
        show π (ψ2 (j l)) = φ l;rw [show ψ2 (j l)=g2 l from zCA (fun k=>k l) hψ2]
        let p:=zCh (hqL l)
        show π (αP p - ι (β p)) = φ l
        rw [zM3,show π (ι (β p))=0 from LinearMap.mem_ker.mp (hex ▸ ⟨β p,rfl⟩),zb0]
        have:=zCA (fun k=>k p) hαP
        simpa [show qL p=l from Classical.choose_spec (hqL l)] using this⟩
  | k + 2, M, N1, N2, N3, _, _, _, _, _, _, _, _, hM, h1, h2, h3, ι, π, hι, hπ, hex => by
    let q:=S.qah M hM
    have hq:=(S.q9 hM).1
    let L:=q.ker
    let j:L →ₗ[A] S.Qz M:=L.subtype
    have hj:Injective j:=zVI
    have vas:q.ker=j.range:=(zRS L).symm
    have hL:S.Qi L:=S.qf j hj (S.qd3 M)
    obtain ⟨r1,r2,r3⟩:=S.qcg (k+1) hL h1 h2 h3 ι π hι hπ hex
    exact ⟨fun a b=>(S.qu k j q hj hq vas h2).mpr
        (r1 ((S.qu k j q hj hq vas h1).mp a)
          ((S.qu k j q hj hq vas h3).mp b)),
      fun a b=>(S.qu (k+1) j q hj hq vas h1).mpr
        (r2 ((S.qu (k+1) j q hj hq vas h2).mp a)
          ((S.qu k j q hj hq vas h3).mp b)),
      fun a b=>(S.qu k j q hj hq vas h3).mpr
        (r3 ((S.qu k j q hj hq vas h2).mp a)
          ((S.qu (k+1) j q hj hq vas h1).mp b))⟩
lemma qdb (S:Qb K A n):∀ (k:ℕ) {M1 M2 M3 N:Type} [ZAG M1] [Module A M1]
    [ZAG M2] [Module A M2] [ZAG M3] [Module A M3] [ZAG N] [Module A N]
    (_ : S.Qi N) (ι : M1 →ₗ[A] M2) (π : M2 →ₗ[A] M3),
    Injective ι → Surjective π → LinearMap.ker π = LinearMap.range ι →
    (S.Q3 k M1 N → S.Q3 k M3 N → S.Q3 k M2 N) ∧
    (S.Q3 (k+1) M2 N → S.Q3 k M1 N → S.Q3 (k+1) M3 N)
  | 0, M1, M2, M3, N, _, _, _, _, _, _, _, _, hN, ι, π, hι, hπ, hex => by
    refine ⟨fun h1 h3 f=>zLE fun x => ?_,fun h12 h01 g => ?_⟩
    · have hf0:∀ y,f (ι y)=0:=fun y=>zCA (fun k=>k y) (h1 (f.comp ι))
      let g3:M3 →ₗ[A] N :=
        { toFun:=fun z=>f (zCh (hπ z))
          map_add':=fun a b=>by
            obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (a+b)) -
                (zCh (hπ a)+zCh (hπ b))∈LinearMap.ker π by
              have hc1:=zCS (hπ (a+b))
              have hc2:=zCS (hπ a)
              have hc3:=zCS (hπ b)
              rw [zMK,zM3,hc1,zMa,
                hc2,hc3,zsf])
            have:=hf0 y;rw [hy,zM3,zSZ,zMa] at this;exact this
          map_smul':=fun r a=>by
            obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (r•a)) -
                r•zCh (hπ a)∈LinearMap.ker π by
              have hc1:=zCS (hπ (r•a))
              have hc2:=zCS (hπ a)
              rw [zMK,zM3,hc1,zMs,
                hc2,zsf])
            have:=hf0 y;rw [hy,zM3,zSZ,zMs] at this;exact this }
      obtain ⟨y,hy⟩:=hex ▸ (show x-zCh (hπ (π x))∈LinearMap.ker π by
        rw [zMK,zM3,zCS (hπ (π x)),zsf])
      have hfg:f x=g3 (π x):=by have:=hf0 y;rw [hy,zM3,zSZ] at this;exact this
      rw [hfg];exact zCA (fun k=>k (π x)) (h3 g3)
    · obtain ⟨h,hh⟩:=h12 (g.comp π)
      have hin:∀ y:M1,∃ z:N,S.qac N z=h (ι y):=fun y=>by
        have:=zCA (fun k=>k (ι y)) hh
        have hπ0 : π (ι y)=0:=LinearMap.mem_ker.mp (hex ▸ ⟨y,rfl⟩)
        change Submodule.Quotient.mk (h (ι y))=g (π (ι y)) at this;rw [hπ0,zMz] at this
        exact LinearMap.mem_range.mp ((zS0 _).mp this)
      have hjN:=S.qcs hN
      let φ : M1 →ₗ[A] N :=
        { toFun:=fun y=>zCh (hin y)
          map_add':=fun a b=>hjN (by
            have hc1:=zCS (hin (a+b))
            have hc2:=zCS (hin a)
            have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
          map_smul':=fun r a=>hjN (by
            have hc1:=zCS (hin (r•a))
            have hc2:=zCS (hin a)
            dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) }
      have hφ0:=h01 φ
      have hh0:∀ y,h (ι y)=0:=fun y=>by
        rw [← show S.qac N (φ y)=h (ι y) from zCS (hin y),
          show φ y=0 from zCA (fun k=>k y) hφ0,zMz]
      refine ⟨
              { toFun:=fun z=>h (zCh (hπ z))
                map_add':=fun a b=>by
                  obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (a+b)) -
                      (zCh (hπ a)+zCh (hπ b))∈LinearMap.ker π by
                    have hc1:=zCS (hπ (a+b))
                    have hc2:=zCS (hπ a)
                    have hc3:=zCS (hπ b)
                    rw [zMK,zM3,hc1,zMa,
                      hc2,hc3,zsf])
                  have:=hh0 y;rw [hy,zM3,zSZ,zMa] at this;exact this
                map_smul':=fun r a=>by
                  obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (r•a)) -
                      r•zCh (hπ a)∈LinearMap.ker π by
                    have hc1:=zCS (hπ (r•a))
                    have hc2:=zCS (hπ a)
                    rw [zMK,zM3,hc1,zMs,
                      hc2,zsf])
                  have:=hh0 y;rw [hy,zM3,zSZ,zMs] at this;exact this },
        zLE fun z=>by
          have:=zCA (fun k=>k (zCh (hπ z))) hh
          simpa [Classical.choose_spec (hπ z)] using this⟩
  | 1, M1, M2, M3, N, _, _, _, _, _, _, _, _, hN, ι, π, hι, hπ, hex => by
    have:=S.qbt N
    have ⟨_,s2⟩:=S.qdb 0 (N:=S.Qv N) S.qay ι π hι hπ hex
    refine ⟨fun h1 h3 g => ?_,fun h22 h11 g => ?_⟩
    · obtain ⟨h1l,hh1l⟩:=h1 (g.comp ι)
      obtain ⟨α,hα⟩:=Module.Injective.out ι hι h1l
      let g':M2 →ₗ[A] S.Qv N:=g-(Submodule.mkQ _).comp α
      have vdj:∀ y,g' (ι y)=0:=fun y=>by
        simp only [g',LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply]
        rw [hα y,show Submodule.mkQ _ (h1l y)=g (ι y) from zCA (fun k=>k y) hh1l,
          zsf]
      let g3:M3 →ₗ[A] S.Qv N :=
        { toFun:=fun z=>g' (zCh (hπ z))
          map_add':=fun a b=>by
            obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (a+b)) -
                (zCh (hπ a)+zCh (hπ b))∈LinearMap.ker π by
              have hc1:=zCS (hπ (a+b))
              have hc2:=zCS (hπ a)
              have hc3:=zCS (hπ b)
              rw [zMK,zM3,hc1,zMa,
                hc2,hc3,zsf])
            have:=vdj y;rw [hy,zM3,zSZ,zMa] at this;exact this
          map_smul':=fun r a=>by
            obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (r•a)) -
                r•zCh (hπ a)∈LinearMap.ker π by
              have hc1:=zCS (hπ (r•a))
              have hc2:=zCS (hπ a)
              rw [zMK,zM3,hc1,zMs,
                hc2,zsf])
            have:=vdj y;rw [hy,zM3,zSZ,zMs] at this;exact this }
      obtain ⟨h3l,hh3l⟩:=h3 g3
      refine ⟨α + h3l.comp π,zLE fun x => ?_⟩
      simp only [LinearMap.coe_comp,Function.comp_apply,zMa,LinearMap.add_apply]
      rw [show Submodule.mkQ _ (h3l (π x))=g3 (π x) from zCA (fun k=>k (π x)) hh3l]
      obtain ⟨y,hy⟩:=hex ▸ (show x-zCh (hπ (π x))∈LinearMap.ker π by
        rw [zMK,zM3,zCS (hπ (π x)),zsf])
      have hg'x:g' x=g3 (π x):=by have:=vdj y;rw [hy,zM3,zSZ] at this;exact this
      rw [← hg'x];simp [g']
    · obtain ⟨h,hh⟩:=h22 (g.comp π)
      have hin:∀ y:M1,∃ w:S.Qv N,S.qac (S.Qv N) w=h (ι y):=fun y =>
        by
          have:=zCA (fun k=>k (ι y)) hh
          have hπ0 : π (ι y)=0:=LinearMap.mem_ker.mp (hex ▸ ⟨y,rfl⟩)
          change Submodule.mkQ _ (h (ι y))=g (π (ι y)) at this;rw [hπ0,zMz] at this
          exact LinearMap.mem_range.mp ((zS0 _).mp this)
      have hjC:=S.qcs (S.qay (M:=N))
      let φ : M1 →ₗ[A] S.Qv N :=
        { toFun:=fun y=>zCh (hin y)
          map_add':=fun a b=>hjC (by
            have hc1:=zCS (hin (a+b))
            have hc2:=zCS (hin a)
            have hc3:=zCS (hin b);rw [hc1];simp only [zMa,hc2,hc3])
          map_smul':=fun r a=>hjC (by
            have hc1:=zCS (hin (r•a))
            have hc2:=zCS (hin a)
            dsimp only [RingHom.id_apply];rw [hc1];simp only [zMs,hc2]) }
      obtain ⟨θ1,hθ1⟩:=h11 φ
      obtain ⟨θ2,hθ2⟩:=Module.Injective.out ι hι θ1
      let h':M2 →ₗ[A] S.Q5 (S.Qv N) :=
        h-(S.qac (S.Qv N)).comp ((Submodule.mkQ _).comp θ2)
      have viv:∀ y,h' (ι y)=0:=fun y=>by
        simp only [h',LinearMap.sub_apply,LinearMap.coe_comp,Function.comp_apply]
        rw [hθ2 y,show Submodule.mkQ _ (θ1 y) = φ y from zCA (fun k=>k y) hθ1,
          show S.qac (S.Qv N) (φ y)=h (ι y) from zCS (hin y),zsf]
      refine ⟨
              { toFun:=fun z=>h' (zCh (hπ z))
                map_add':=fun a b=>by
                  obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (a+b)) -
                      (zCh (hπ a)+zCh (hπ b))∈LinearMap.ker π by
                    have hc1:=zCS (hπ (a+b))
                    have hc2:=zCS (hπ a)
                    have hc3:=zCS (hπ b)
                    rw [zMK,zM3,hc1,zMa,
                      hc2,hc3,zsf])
                  have:=viv y;rw [hy,zM3,zSZ,zMa] at this;exact this
                map_smul':=fun r a=>by
                  obtain ⟨y,hy⟩:=hex ▸ (show zCh (hπ (r•a)) -
                      r•zCh (hπ a)∈LinearMap.ker π by
                    have hc1:=zCS (hπ (r•a))
                    have hc2:=zCS (hπ a)
                    rw [zMK,zM3,hc1,zMs,
                      hc2,zsf])
                  have:=viv y;rw [hy,zM3,zSZ,zMs] at this;exact this },
        zLE fun z=>by
          let x:=zCh (hπ z)
          have hz0:(LinearMap.range (S.qac (S.Qv N))).mkQ
              (S.qac (S.Qv N) ((LinearMap.range (S.qac N)).mkQ (θ2 x)))=0 :=
            (zS0 _).mpr (LinearMap.mem_range_self _ _)
          change (LinearMap.range (S.qac (S.Qv N))).mkQ
            (h x-S.qac (S.Qv N) ((LinearMap.range (S.qac N)).mkQ (θ2 x)))=g z
          rw [zM3,hz0,zb0];exact (zCA (fun k=>k x) hh).trans (zCA g (zCS (hπ z)))⟩
  | k + 2, M1, M2, M3, N, _, _, _, _, _, _, _, _, _, ι, π, hι, hπ, hex =>
    S.qdb (k+1) S.qay ι π hι hπ hex
lemma qa6 (S:Qb K A n) :
    ∀ (k:ℕ) (s:Fin n) {N:Type} [ZAG N] [Module A N],S.Qi N →
      (S.Q3 k (S.Qf s) N↔S.qb6 s (S.Qp k N)=0)
  | 0, s, N, _, _, hN => by
    let _ : Module K (S.Soc N):=Module.compHom (S.Soc N) (algebraMap K A)
    have:FiniteDimensional K (S.Soc N) :=
      S.qf (S.Soc N).subtype zVI hN
    constructor
    · intro h0
      by_contra hne
      have veg:0 < S.qb6 s N:=Nat.pos_of_ne_zero hne
      have:Nontrivial (S.Qo s (S.Soc N)):=zNF veg
      obtain ⟨⟨⟨y,hyJ⟩,hyi⟩,vdy⟩:=exists_ne (0:S.Qo s (S.Soc N))
      have hy0:S.e s•y≠0:=by
        have heq:S.e s•y=y:=zCA Subtype.val hyi;rw [heq];exact fun h=>vdy (zSE (zSE h))
      obtain ⟨f,hfi,_⟩:=S.qax hyJ hy0;exact z10 (zCA Qf.val (hfi (by rw [h0 f];rfl)))
    · intro h0 f
      have van:ZSg (S.Qo s (S.Soc N)):=Module.finrank_zero_iff.mp (show finrank K (S.Qo s (S.Soc N))=0 from h0)
      ext ⟨c⟩
      have hfJ:∀ r∈jacobson A,r•f ⟨c⟩=0:=fun r hr=>by
        rw [← zMs];change f ⟨S.coord s r*c⟩=0;rw [S.qal s hr,z0m];exact zMz f
      have hfe:S.e s•f ⟨c⟩=f ⟨c⟩:=by
        classical
        rw [← zMs];change f ⟨S.coord s (S.e s)*c⟩=f ⟨c⟩;rw [S.qaj,if_pos rfl,z1m]
      let p:S.Qo s (S.Soc N):=⟨⟨f ⟨c⟩,hfJ⟩,zSE hfe⟩;exact zCA (fun q=>q.1.1) (zEl p 0)
  | 1, s, N, _, _, hN => by
    have vb0:∀ h:S.Qf s →ₗ[A] S.Q5 N,(Submodule.mkQ _).comp h=0:=fun h=>by
      by_cases hh:h.range = ⊥
      · refine zLE fun v => ?_
        have hv0:h v=0:=(zMb A).mp (hh ▸ LinearMap.mem_range_self h v)
        show Submodule.mkQ _ (h v)=0;rw [hv0,zMz]
      · have vh5:=S.qcy hN hh
        have:IsSimpleModule A (S.Qf s):=S.qe2 s
        have hle:h.range ≤ LinearMap.range (S.qac N):=by
          obtain ⟨y,⟨⟨v,rfl⟩,hyr⟩,hy0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot vh5
          have vbf:h.ker = ⊥ := (eq_bot_or_eq_top _).resolve_right fun ht =>
            hy0 (LinearMap.mem_ker.mp (ht ▸ zMT))
          have vew:(LinearMap.range (S.qac N)).comap h ≠ ⊥:=fun hb =>
            hy0 (by have hv0:v=0:=(zMb A).mp (hb ▸ hyr);rw [hv0,zMz])
          have vdm:=(eq_bot_or_eq_top _).resolve_left vew
          rintro _ ⟨u,rfl⟩;show u∈Submodule.comap h (LinearMap.range (S.qac N));rw [vdm];trivial
        ext v;exact (zS0 _).mpr (hle ⟨v,rfl⟩)
    refine Iff.trans ?_ (S.qa6 0 s (N:=S.Qv N) S.qay)
    exact ⟨fun h1 g=>by obtain ⟨h,hh⟩:=h1 g;rw [← hh,vb0 h],
      fun h0 g=>⟨0,by rw [h0 g];rfl⟩⟩
  | k + 2, s, N, _, _, _ => S.qa6 (k + 1) s S.qay
def qao (d:ℕ) (M:Type) [ZAG M] [Module A M]:Prop :=
  ∀ (N:Type) [ZAG N] [Module A N],S.Qi N → S.Q3 (d+1) M N
def qs (d:ℕ) (N:Type) [ZAG N] [Module A N]:Prop :=
  ∀ s:Fin n,S.Q3 (d+1) (S.Qf s) N
lemma qd1 {P:Type} [ZAG P] [Module A P] [Projective A P] (d:ℕ) :
    S.qao d P:=fun N _ _ _ => S.qes d P N
lemma qbs {M:Type} [ZAG M] [Module A M] [ZSg M] (d:ℕ) :
    S.qao d M:=by
  have:Projective A M:=Module.Projective.of_lifting_property
    fun {E F} _ _ _ _ _ g _ => ⟨0,zLE fun x=>by rw [zCp,LinearMap.zero_apply,zMz,zEl x 0,zMz]⟩
  exact S.qd1 d
lemma qd0 {d1 d2:ℕ} (h:d1 ≤ d2) {M:Type} [ZAG M] [Module A M]
    (hd:S.qao d1 M):S.qao d2 M:=by
  induction h with
  | refl => exact hd
  | @step k _ ih => exact fun N _ _ _ => ih (S.Qv N) S.qay
lemma qch {M1 M2:Type} [ZAG M1] [Module A M1]
    [ZAG M2] [Module A M2] (φ : M1 ≃ₗ[A] M2) (d:ℕ) :
    S.qao d M1↔S.qao d M2:=by
  have hE:∀ (k:ℕ) {X Y N:Type} [ZAG X] [Module A X]
      [ZAG Y] [Module A Y] [ZAG N] [Module A N],
      (X ≃ₗ[A] Y) → S.Q3 k X N → S.Q3 k Y N:=fun k=>by
    induction k with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ ψ h f
      refine zLE fun y => ?_
      have h0:=LinearMap.congr_fun (h (f.comp ψ.toLinearMap)) (ψ.symm y)
      simp only [LinearMap.coe_comp,Function.comp_apply,LinearMap.zero_apply] at h0
      change f (ψ (ψ.symm y))=0 at h0;rw [ψ.apply_symm_apply] at h0;exact h0
    | succ k ihk =>
      rcases k with _ | k
      · intro _ _ _ _ _ _ _ _ _ ψ h g
        obtain ⟨l,hl⟩:=h (g.comp ψ.toLinearMap)
        refine ⟨l.comp ψ.symm.toLinearMap,zLE fun y => ?_⟩
        have h0:=LinearMap.congr_fun hl (ψ.symm y);simpa using h0
      · intro _ _ _ _ _ _ _ _ _ ψ h;exact ihk ψ h
  exact ⟨fun h N _ _ hN=>hE (d+1) φ (h N hN),fun h N _ _ hN=>hE (d+1) φ.symm (h N hN)⟩
lemma qe5 {d:ℕ} {M1 M2 M3:Type} [ZAG M1] [Module A M1]
    [ZAG M2] [Module A M2] [ZAG M3] [Module A M3]
    (ι : M1 →ₗ[A] M2) (π : M2 →ₗ[A] M3)
    (hι : Injective ι) (hπ : Surjective π)
    (hex:LinearMap.ker π = LinearMap.range ι)
    (h1:S.qao d M1) (h3:S.qao d M3):S.qao d M2 :=
  fun N _ _ hN=>(S.qdb (d+1) hN ι π hι hπ hex).1 (h1 N hN) (h3 N hN)
lemma qff {d:ℕ} {M1 M2 M3:Type} [ZAG M1] [Module A M1]
    [ZAG M2] [Module A M2] [ZAG M3] [Module A M3]
    (ι : M1 →ₗ[A] M2) (π : M2 →ₗ[A] M3)
    (hι : Injective ι) (hπ : Surjective π)
    (hex:LinearMap.ker π = LinearMap.range ι)
    (h1:S.qao d M1) (h2:S.qao (d+1) M2):S.qao (d+1) M3 :=
  fun N _ _ hN=>(S.qdb (d+1) hN ι π hι hπ hex).2 (h2 N hN) (h1 N hN)
lemma qgj {d r:ℕ} (M:Fin r → Type) [∀ a,ZAG (M a)] [∀ a,Module A (M a)]
    (h:∀ a,S.qao d (M a)):S.qao d (∀ a,M a):=by
  induction r with
  | zero => exact S.qbs d
  | succ r ih =>
    let eqv:(M 0 × (∀ a:Fin r,M a.succ)) ≃ₗ[A] (∀ a:Fin (r+1),M a) :=
      { toFun:=fun p=>Fin.cons p.1 p.2
        invFun:=fun g=>(g 0,fun a=>g a.succ)
        map_add':=fun _ _ => funext fun a=>Fin.cases rfl (fun _ => rfl) a
        map_smul':=fun _ _ => funext fun a=>Fin.cases rfl (fun _ => rfl) a
        left_inv:=fun _ => rfl
        right_inv:=fun _ => funext fun a=>Fin.cases rfl (fun _ => rfl) a }
    exact (S.qch eqv d).mp
      (S.qe5 (LinearMap.inl A _ _) (LinearMap.snd A _ _)
        (fun _ _ h'=>zCA Prod.fst h') (fun y=>⟨(0,y),rfl⟩)
        (by ext ⟨a,b⟩;exact ⟨fun h'=>⟨a,Prod.ext rfl h'.symm⟩,fun ⟨_,h'⟩=>(zCA Prod.snd h').symm⟩)
        (h 0) (ih (fun a=>M a.succ) fun a=>h a.succ))
lemma qep :
    ∀ (d:ℕ) {M:Type} [ZAG M] [Module A M],
      S.Qi M → Nontrivial M → S.qao d M → ∃ r ≤ d,¬ S.Q3 r M A:=by
  have vdn:∀ {M:Type} [ZAG M] [Module A M],
      S.Qi M → S.qao 0 M → Projective A M:=fun {M} _ _ hM h0=>by
    let q:=S.qah M hM
    have hq:=(S.q9 hM).1
    let L:=q.ker
    have hL:S.Qi L:=S.qf L.subtype zVI (S.qd3 M)
    obtain ⟨ψ,hψ⟩:=(S.qk hL L.subtype q zVI hq
      (zRS L).symm).mp (h0 L hL) LinearMap.id
    let σ : M →ₗ[A] S.Qz M :=
      { toFun:=fun m=>let p:=zCh (hq m);p-(ψ p).1
        map_add':=fun a b=>by
          let d:L:=⟨zCh (hq (a+b)) -
              (zCh (hq a)+zCh (hq b)),by
            have hc1:=zCS (hq (a+b))
            have hc2:=zCS (hq a)
            have hc3:=zCS (hq b)
            rw [zMK,zM3,hc1,zMa,
              hc2,hc3,zsf]⟩
          have hd:(ψ d.1).1=d.1:=zCA Subtype.val (zCA (fun k=>k d) hψ)
          simp only [d,zM3,zMa,AddSubgroupClass.coe_sub,zC2] at hd
          have vh7:(ψ (zCh (hq (a+b)))).1 =
              (zCh (hq (a+b))-(zCh (hq a)+zCh (hq b))) +
              ((ψ (zCh (hq a))).1+(ψ (zCh (hq b))).1) :=
            zEA hd
          show zCh (hq (a+b))-(ψ (zCh (hq (a+b)))).1=(zCh (hq a)-(ψ (zCh (hq a))).1)+(zCh (hq b)-(ψ (zCh (hq b))).1)
          rw [vh7];abel
        map_smul':=fun r a=>by
          let d:L:=⟨zCh (hq (r•a))-r•zCh (hq a),by
            have hc1:=zCS (hq (r•a))
            have hc2:=zCS (hq a)
            rw [zMK,zM3,hc1,zMs,
              hc2,zsf]⟩
          have hd:(ψ (d:S.Qz M)).1=(d:S.Qz M) :=
            zCA Subtype.val (zCA (fun k=>k d) hψ)
          simp only [d,zM3,zMs,AddSubgroupClass.coe_sub,zVS] at hd
          have vh7:(ψ (zCh (hq (r•a)))).1 =
              (zCh (hq (r•a))-r•zCh (hq a)) +
              r•(ψ (zCh (hq a))).1:=zEA hd
          dsimp only [RingHom.id_apply]
          show zCh (hq (r•a))-(ψ (zCh (hq (r•a)))).1 =
            r•(zCh (hq a)-(ψ (zCh (hq a))).1)
          rw [vh7,smul_sub];abel }
    exact zPS σ q (zLE fun m=>by
      dsimp [σ];rw [zM3,zCS (hq m),(ψ _).2,zb0])
  have vca:∀ {P:Type} [ZAG P] [Module A P] [Projective A P],
      S.Qi P → Nontrivial P → ∃ φ : P →ₗ[A] A,∃ x:P,φ x ∉ jacobson A:=by
    intro P _ _ _ hP hnt
    let eqv:=(S.qdo P hP).symm
    have ⟨i,hi⟩:∃ i,0 < S.qad i P:=by
      by_contra h;push Not at h
      have:ZSg (S.Qz P):=⟨fun a b=>funext fun i=>funext fun t =>
        Fin.elim0 (Nat.eq_zero_of_le_zero (h i) ▸ t)⟩
      obtain ⟨a,b,hab⟩:=hnt;exact hab (eqv.injective (zEl _ _))
    let t0:Fin (S.qad i P):=⟨0,hi⟩
    refine ⟨
            { toFun:=fun x=>(eqv x i t0).1
              map_add':=fun a b=>by simp
              map_smul':=fun r a=>by simp },
      eqv.symm (by classical exact fun j s =>
        if h:j=i then if h ▸ s=t0 then ⟨S.e j,S.e_idem j⟩ else 0 else 0),?_⟩
    classical
    simp only [zCM,zAH,LinearEquiv.apply_symm_apply,↓reduceDIte,
      ↓reduceIte]
    exact S.qfv i
  have hmin:∀ (m:ℕ) {M:Type} [ZAG M] [Module A M],
      S.Qi M → Nontrivial M → S.qao m M →
      (∀ k < m,¬ S.qao k M) → ¬ S.Q3 m M A:=by
    intro m
    induction m with
    | zero =>
      intro M _ _ hM hnt h0 _ hext
      have:=vdn hM h0
      obtain ⟨φ,x,hx⟩:=vca hM hnt;rw [hext φ] at hx;exact hx (Submodule.zero_mem _)
    | succ m ih =>
      intro M _ _ hM _ hsm hlt hext
      let q:=S.qah M hM
      obtain ⟨hq,hkerJ⟩:=S.q9 hM
      let L:=q.ker
      have hL:S.Qi L:=S.qf L.subtype zVI (S.qd3 M)
      have hpL:S.qao m L:=fun N _ _ hN =>
        (S.qu m L.subtype q zVI hq
          (zRS L).symm hN).mp (hsm N hN)
      have vio:Nontrivial L:=by
        by_contra h;rw [not_nontrivial_iff_subsingleton] at h
        have vdf:Bijective q:=⟨fun a b hab=>by
          have hm:a-b∈L:=by rw [zMK,zM3,hab,zsf]
          exact sub_eq_zero.mp (zCA Subtype.val (zEl (⟨a-b,hm⟩:L) 0)),hq⟩
        exact hlt 0 (by omega)
          ((S.qch (zLB q vdf) 0).mp (S.qd1 0))
      rcases m with _ | m'
      · have:=vdn hL hpL
        obtain ⟨φ,l,hl⟩:=vca hL vio
        obtain ⟨ψ,hψ⟩:=(S.qk S.qbc L.subtype q
          zVI hq (zRS L).symm).mp hext φ
        have vai : ψ l.1∈jacobson A:=Submodule.smul_induction_on (hkerJ l.2)
          (fun r hr w _=>by rw [zMs];exact zMR _ _ hr)
          (fun a b ha hb=>by rw [zMa];exact zAM _ ha hb)
        rw [show ψ l.1 = φ l from zCA (fun k=>k l) hψ] at vai;exact hl vai
      · refine ih hL vio hpL (fun k hk hpk=>hlt (k+1) (by omega) fun N _ _ hN =>
          (S.qu k L.subtype q zVI hq
            (zRS L).symm hN).mpr (hpk N hN)) ?_
        exact (S.qu m' L.subtype q zVI hq
          (zRS L).symm S.qbc).mp hext
  intro d M _ _ hM hnt hd
  classical
  have hex:∃ m,S.qao m M:=⟨d,hd⟩
  let m:=Nat.find hex
  exact ⟨m,Nat.find_min' hex hd,hmin m hM hnt (Nat.find_spec hex) fun k hk=>Nat.find_min hex hk⟩
lemma qcq {Q:Type} [ZAG Q] [Module A Q] (hQi:Module.Injective A Q)
    (hQ:S.Qi Q) (d:ℕ):S.qs d Q :=
  fun s=>S.qfs d (S.Qf s) Q hQi hQ
lemma qap {N:Type} [ZAG N] [Module A N] [ZSg N]
    (hN:S.Qi N) (d:ℕ):S.qs d N :=
  fun s=>S.qx (d+1) (S.Qf s) N hN
lemma qat {d1 d2:ℕ} (h:d1 ≤ d2) {N:Type} [ZAG N] [Module A N]
    (hN:S.Qi N) (hd:S.qs d1 N):S.qs d2 N:=by
  induction h with
  | refl => exact hd
  | @step k _ ih =>
    have van:ZSg (S.Qp (k+1) N):=by
      by_contra hnt;rw [not_subsingleton_iff_nontrivial] at hnt
      obtain ⟨x,hx⟩:=exists_ne (0:S.Qp (k+1) N)
      obtain ⟨y,_,hy0,hyJ⟩:=qas (K:=K) (A:=A) hx
      have ⟨s,hs⟩:∃ s,S.e s•y≠0:=by
        by_contra vap;push Not at vap
        exact hy0 (by rw [← one_smul A y,← S.sum_e,zSm];simp [vap])
      obtain ⟨f,hfi,_⟩:=S.qax hyJ hs
      have hf0:=(S.qa6 0 s (S.qel (k+1) hN)).mpr
        ((S.qa6 (k+1) s hN).mp (ih s)) f
      exact z10 (zCA Qf.val (hfi (by rw [hf0];rfl)))
    have h0:∀ s,S.qb6 s (S.Qp (k+1) N)=0:=fun s =>
      (S.qa6 (k+1) s hN).mp (ih s)
    have:ZSg (S.Qp (k+2) N):=S.qb3 (k+1) h0
    intro s;rw [S.qa6 (k+2) s hN]
    let _ : Module K (S.Soc (S.Qp (k+2) N)) :=
      Module.compHom (S.Soc (S.Qp (k+2) N)) (algebraMap K A)
    exact zFS
lemma qbz {d:ℕ} {N1 N2 N3:Type} [ZAG N1] [Module A N1]
    [ZAG N2] [Module A N2] [ZAG N3] [Module A N3]
    (h1:S.Qi N1) (h2:S.Qi N2) (h3:S.Qi N3)
    (ι : N1 →ₗ[A] N2) (π : N2 →ₗ[A] N3)
    (hι : Injective ι) (hπ : Surjective π)
    (hex:LinearMap.ker π = LinearMap.range ι)
    (hd1:S.qs d N1) (hd3:S.qs d N3):S.qs d N2 :=
  fun s=>(S.qcg (d+1) (S.qak s) h1 h2 h3 ι π hι hπ hex).1 (hd1 s) (hd3 s)
lemma qcr {d:ℕ} {N1 N2 N3:Type} [ZAG N1] [Module A N1]
    [ZAG N2] [Module A N2] [ZAG N3] [Module A N3]
    (h1:S.Qi N1) (h2:S.Qi N2) (h3:S.Qi N3)
    (ι : N1 →ₗ[A] N2) (π : N2 →ₗ[A] N3)
    (hι : Injective ι) (hπ : Surjective π)
    (hex:LinearMap.ker π = LinearMap.range ι)
    (hd2:S.qs (d+1) N2) (hd3:S.qs d N3):S.qs (d+1) N1 :=
  fun s=>(S.qcg (d+1) (S.qak s) h1 h2 h3 ι π hι hπ hex).2.1 (hd2 s) (hd3 s)
lemma qfh {d:ℕ} {N1 N2 N3:Type} [ZAG N1] [Module A N1]
    [ZAG N2] [Module A N2] [ZAG N3] [Module A N3]
    (h1:S.Qi N1) (h2:S.Qi N2) (h3:S.Qi N3)
    (ι : N1 →ₗ[A] N2) (π : N2 →ₗ[A] N3)
    (hι : Injective ι) (hπ : Surjective π)
    (hex:LinearMap.ker π = LinearMap.range ι)
    (hd1:S.qs (d+1) N1) (hd2:S.qs d N2):S.qs d N3 :=
  fun s=>(S.qcg (d+1) (S.qak s) h1 h2 h3 ι π hι hπ hex).2.2 (hd2 s) (hd1 s)
lemma qag {N1 N2:Type} [ZAG N1] [Module A N1]
    [ZAG N2] [Module A N2] (h1:S.Qi N1) (h2:S.Qi N2)
    (φ : N1 ≃ₗ[A] N2) (d:ℕ):S.qs d N1↔S.qs d N2 :=
  ⟨fun h=>S.qfh (S.qf (0:PUnit →ₗ[A] N1) (fun _ _ _ => rfl) h1) h1 h2
      (0:PUnit →ₗ[A] N1) φ.toLinearMap (fun _ _ _ => rfl) φ.surjective
      (by ext x;simp) (S.qap (S.qf (0:PUnit →ₗ[A] N1)
        (fun _ _ _ => rfl) h1) (d+1)) h,
   fun h=>S.qfh
      (S.qf (0:PUnit →ₗ[A] N2) (fun _ _ _ => rfl) h2) h2 h1
      (0:PUnit →ₗ[A] N2) φ.symm.toLinearMap (fun _ _ _ => rfl) φ.symm.surjective
      (by ext x;simp) (S.qap (S.qf (0:PUnit →ₗ[A] N2)
        (fun _ _ _ => rfl) h2) (d+1)) h⟩
lemma qez {d r:ℕ} (N:Fin r → Type) [∀ a,ZAG (N a)] [∀ a,Module A (N a)]
    (hfd:∀ a,S.Qi (N a)) (h:∀ a,S.qs d (N a)):S.qs d (∀ a,N a):=by
  induction r with
  | zero => exact S.qap (S.qbx N hfd) d
  | succ r ih =>
    let eqv:(N 0 × (∀ a:Fin r,N a.succ)) ≃ₗ[A] (∀ a:Fin (r+1),N a) :=
      { toFun:=fun p=>Fin.cons p.1 p.2
        invFun:=fun g=>(g 0,fun a=>g a.succ)
        map_add':=fun _ _ => funext fun a=>Fin.cases rfl (fun _ => rfl) a
        map_smul':=fun _ _ => funext fun a=>Fin.cases rfl (fun _ => rfl) a
        left_inv:=fun _ => rfl
        right_inv:=fun _ => funext fun a=>Fin.cases rfl (fun _ => rfl) a }
    have hpi:=S.qbx (fun a:Fin r=>N a.succ) (fun a=>hfd a.succ)
    have hpr:S.Qi (N 0 × (∀ a:Fin r,N a.succ)) :=
      S.qf eqv.toLinearMap eqv.injective (S.qbx N hfd)
    exact (S.qag hpr (S.qbx N hfd) eqv d).mp
      (S.qbz (hfd 0) hpr hpi (LinearMap.inl A _ _) (LinearMap.snd A _ _)
        (fun _ _ h'=>zCA Prod.fst h') (fun y=>⟨(0,y),rfl⟩)
        (by ext ⟨a,b⟩;exact ⟨fun h'=>⟨a,Prod.ext rfl h'.symm⟩,fun ⟨_,h'⟩=>(zCA Prod.snd h').symm⟩)
        (h 0) (ih (fun a=>N a.succ) (fun a=>hfd a.succ) fun a=>h a.succ))
end Homological
end Qb
noncomputable def qfu {R:Type} [Ring R] (I0 I:Ideal R)
    [I0.IsTwoSided] [I.IsTwoSided] (hle:I0 ≤ I) :
    ((R⧸I0)⧸Ideal.map (Ideal.Quotient.mk I0) I) ≃+* (R⧸I) :=
  let mk0:=Ideal.Quotient.mk I0
  let mkI:=Ideal.Quotient.mk I
  let f0:R⧸I0 →+* R⧸I:=Ideal.Quotient.lift I0 mkI fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle hx)
  let f:(R⧸I0)⧸Ideal.map mk0 I →+* R⧸I :=
    Ideal.Quotient.lift (Ideal.map mk0 I) f0 fun _ hx =>
      Submodule.span_induction
        (fun _ hz=>by obtain ⟨a,ha,rfl⟩:=hz;exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
        (zMz f0) (fun _ _ _ _ ha hb=>by rw [zMa,ha,hb,za0])
        (fun r _ _ ha=>by
                            obtain ⟨s,rfl⟩:=zQS r
                            change f0 (mk0 s * _)=0;rw [zMm,ha,zm0]) hx
  let g:R⧸I →+* (R⧸I0)⧸Ideal.map mk0 I :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map mk0 I)).comp mk0) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem mk0 ha)
  { f with
    invFun:=g
    left_inv:=fun q=>by
      obtain ⟨qb,rfl⟩:=zQS q
      obtain ⟨a,rfl⟩:=zQS qb;rfl
    right_inv:=fun q=>by obtain ⟨a,rfl⟩:=zQS q;rfl }
namespace Qb
variable {K A:Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n:ℕ}
def ql (S:Qb K A n) (k:Fin n):Ideal A :=
  Ideal.span (Set.range fun p:A × A=>p.1*S.e k*p.2)
instance qgg (S:Qb K A n) (k:Fin n):(S.ql k).IsTwoSided :=
  ⟨fun {x r} hx=>Submodule.span_induction
    (fun _ ⟨⟨a,b⟩,h⟩=>h ▸ Ideal.subset_span ⟨(a,b*r),by simp [mul_assoc]⟩)
    (by rw [z0m];exact Submodule.zero_mem _)
    (fun a b _ _ ha hb=>by rw [zam];exact zAM _ ha hb)
    (fun a b _ hb=>by rw [zEM,zAs];exact Submodule.smul_mem _ a hb) hx⟩
omit [FiniteDimensional K A] in
lemma qek (S:Qb K A n) (k:Fin n):S.e k∈S.ql k :=
  Ideal.subset_span ⟨(1,1),by simp⟩
omit [FiniteDimensional K A] in
lemma qo (S:Qb K A n) (k:Fin n) (a b:A) :
    a*S.e k*b∈S.ql k :=
  Ideal.subset_span ⟨(a,b),rfl⟩
lemma qcj (S:Qb K A n) {i k:Fin n} (hik:i≠k) :
    S.e i ∉ S.ql k:=by
  intro vai
  have h0:S.coord i (S.e i)=0:=Submodule.span_induction
    (fun _ ⟨⟨a,b⟩,h⟩=>by
      classical
      rw [← h,zMm,zMm,S.qaj,if_neg hik.symm,zm0,z0m])
    (zMz _)
    (fun a b _ _ ha hb=>by rw [zMa,ha,hb,za0])
    (fun a b _ hb=>by rw [zEM,zMm,hb,zm0]) vai
  classical
  rw [S.qaj,if_pos rfl] at h0;exact z10 h0
lemma qd2 {α M:Type} [DecidableEq α] [AddCommMonoid M]
    (T:Finset α) {k0 : α} (hk0:k0∈T) (F : α → M) :
    F k0+(∑ k:{x // x∈T.erase k0},F k.1)=∑ k:{x // x∈T},F k.1:=by
  rw [Finset.univ_eq_attach,Finset.univ_eq_attach,Finset.sum_attach (T.erase k0) F,
    Finset.sum_attach T F,zAE T F hk0]
omit [FiniteDimensional K A] in
lemma qd9 (S:Qb K A n)
    (I:Ideal A) [I.IsTwoSided]
    (T:Finset (Fin n)) (hT_sub:∀ k∈T,S.e k∈I)
    (vce:∀ k∈T,∀ k'∈T,k≠k' → ∀ x:A,S.e k*x*S.e k'=0)
    (bk:∀ k:Fin n,Basis (Fin (finrank K (S.Qn k))) K (S.Qn k))
    (μ : (∀ k:T,Fin (finrank K (S.Qn k.1)) → S.Qh k.1) →ₗ[A] I)
    (hμ_def:∀ g,(μ g).1=∑ k:T,∑ t,(g k t).1*(bk k.1 t).1)
    (hμ_inj:Injective μ) (hμ_surj:Surjective μ)
    (k0:Fin n) (hk0:k0∈T)
    (μ0:(Fin (finrank K (S.Qn k0)) → S.Qh k0) →ₗ[A] S.ql k0)
    (hμ0_def:∀ g,(μ0 g).1=∑ t,(g t).1*(bk k0 t).1)
    (hμ0_surj:Surjective μ0)
    :
    Projective (A⧸S.ql k0) (Ideal.map (Ideal.Quotient.mk (S.ql k0)) I):=by
  classical
  let I0:Ideal A:=S.ql k0
  let T':Finset (Fin n):=T.erase k0
  let mk:A →+* A⧸I0:=Ideal.Quotient.mk I0
  let Ibar:Ideal (A⧸I0):=Ideal.map mk I
  let FreeT:=∀ k:T,Fin (finrank K (S.Qn k.1)) → S.Qh k.1
  have vf6:∀ k∈T',∀ x∈I0,x*S.e k=0:=fun k hk x hx =>
    Submodule.span_induction
      (fun _ ⟨⟨a,b⟩,h⟩=>by
        subst h
        have hkT:k∈T:=Finset.mem_of_mem_erase hk
        have vbg:k0≠k:=(zNE hk).symm
        calc a * S.e k0 * b * S.e k = a * (S.e k0 * b * S.e k) := by rw [zAs a (S.e k0) b, zAs a, zAs (S.e k0)]
          _ = 0:=by rw [vce k0 hk0 k hkT vbg b,zm0])
      (z0m _) (fun a b _ _ ha hb=>by rw [zam,ha,hb,za0])
      (fun a b _ hb=>by rw [zEM,zAs,hb,zm0]) hx
  let BProj:Fin n → ZSb (A⧸I0) (A⧸I0):=fun k =>
    { carrier:={ xb | xb*mk (S.e k)=xb }
      add_mem':=fun {a b} ha hb=>by show (a+b) * _ = _;rw [zam,ha,hb]
      zero_mem':=z0m _
      smul_mem':=fun r {a} ha=>by change (r*a)*mk (S.e k)=r*a;change a*mk (S.e k)=a at ha;rw [zAs,ha] }
  have vel:∀ k:Fin n,Projective (A⧸I0) (BProj k):=fun k =>
    zPS (BProj k).subtype
      { toFun:=fun xb=>⟨xb*mk (S.e k),by
          show xb*mk (S.e k)*mk (S.e k) = _;rw [zAs,← zMm,S.e_idem]⟩
        map_add':=fun a b=>zSE (zam a b _)
        map_smul':=fun r a=>zSE (by dsimp only [RingHom.id_apply];show (r*a)*mk (S.e k)=r*(a*mk (S.e k));exact zAs r a _) }
      (zLE fun x=>zSE x.2)
  let FreeT':=∀ k:T',Fin (finrank K (S.Qn k.1)) → BProj k.1
  have:Projective (A⧸I0) FreeT':=by
    have:∀ k:T',Projective (A⧸I0) (Fin (finrank K (S.Qn k.1)) → BProj k.1) :=
      fun _ => qbo _
    exact qbo _
  let μ':FreeT' →ₗ[A⧸I0] Ibar :=
    { toFun:=fun g=>⟨∑ k:T',∑ t,(g k t).1*mk (bk k.1 t).1,
        zUM _ fun k _ => zUM _ fun t _=>by
          obtain ⟨x,hx⟩:=zQS (g k t).1
          have veu:(g k t).1=mk (x*S.e k.1):=by rw [zMm,hx,(g k t).2]
          rw [veu,← zMm]
          exact Ideal.mem_map_of_mem mk (zMR _ I
            (I.mul_mem_left x (hT_sub k.1 (Finset.mem_of_mem_erase k.2))))⟩
      map_add':=fun a b=>zSE (by
        change (∑ k:T',∑ t,((a k t).1+(b k t).1)*mk (bk k.1 t).1) =
          (∑ k:T',∑ t,(a k t).1*mk (bk k.1 t).1)+∑ k:T',∑ t,(b k t).1*mk (bk k.1 t).1
        simp_rw [zam,zSD])
      map_smul':=fun r a=>zSE (by
        change (∑ k:T',∑ t,(r*(a k t).1)*mk (bk k.1 t).1) =
          r*∑ k:T',∑ t,(a k t).1*mk (bk k.1 t).1
        rw [zFm];exact zFC rfl fun _ _=>by rw [zFm];exact zFC rfl fun _ _ => zAs _ _ _) }
  let liftB:∀ k:T',BProj k.1 → S.Qh k.1:=fun k xb =>
    ⟨zCh (zQS xb.1)*S.e k.1,
      by show _ * S.e k.1 = _;rw [zAs,S.e_idem]⟩
  have vbc:∀ (k:T') (xb:BProj k.1),mk (liftB k xb).1=xb.1:=fun k xb=>by
    change mk (zCh (zQS xb.1)*S.e k.1)=xb.1;rw [zMm,zCS (zQS xb.1)];exact xb.2
  have ve5:∀ (k:T') (xb:BProj k.1),xb.1=0 → liftB k xb=0 :=
    fun k xb h0=>zSE (by
      have hI:(liftB k xb).1∈I0:=Ideal.Quotient.eq_zero_iff_mem.mp
        ((vbc k xb).trans h0)
      rw [← (liftB k xb).2];exact vf6 k.1 k.2 _ hI)
  have hμ'_inj:Injective μ':=fun g1 g2 h12=>by
    rw [← zSZ];let g:=g1-g2
    have hg0:(μ' g).1=0:=zCA Subtype.val (show μ' g=0 by rw [zM3,h12,zsf])
    have vek:∑ k:T',∑ t,(liftB k (g k t)).1*(bk k.1 t).1∈I0 :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by
        have:mk (∑ k:T',∑ t,(liftB k (g k t)).1*(bk k.1 t).1)=(μ' g).1:=by
          rw [map_sum];exact zFC rfl fun k _=>by rw [map_sum];exact zFC rfl fun t _=>by rw [zMm,vbc]
        exact this.trans hg0)
    obtain ⟨g0,hg0_eq⟩:=hμ0_surj ⟨_,vek⟩
    let gFull:FreeT:=fun k t =>
      if hk:k.1=k0 then hk ▸ (-g0 (hk ▸ t))
      else liftB ⟨k.1,Finset.mem_erase.mpr ⟨hk,k.2⟩⟩ (g ⟨k.1,Finset.mem_erase.mpr ⟨hk,k.2⟩⟩ t)
    have hμF : μ gFull=0:=zSE (by
      let F1:Fin n → A:=fun j =>
        if hj:j∈T then ∑ t,(gFull ⟨j,hj⟩ t).1*(bk j t).1 else 0
      rw [hμ_def]
      have hF1:∀ k:T,(∑ t,(gFull k t).1*(bk k.1 t).1)=F1 k.1:=fun k=>by dsimp only [F1];rw [dif_pos k.2]
      rw [zFC rfl fun k _ => hF1 k,← qd2 T hk0 F1]
      have vfz:F1 k0 = -(μ0 g0).1:=by
        dsimp only [F1];rw [dif_pos hk0,hμ0_def,← Finset.sum_neg_distrib]
        refine zFC rfl fun t _ => ?_
        have hgF:gFull ⟨k0,hk0⟩ t = -g0 t:=dif_pos rfl;rw [hgF,Submodule.coe_neg,neg_mul]
      have vc6:(∑ k:T',F1 k.1)=∑ k:T',∑ t,(liftB k (g k t)).1*(bk k.1 t).1 :=
        zFC rfl fun k _=>by
          dsimp only [F1];rw [dif_pos (Finset.mem_of_mem_erase k.2)]
          exact zFC rfl fun t _=>by
            rw [show gFull ⟨k.1,Finset.mem_of_mem_erase k.2⟩ t=liftB k (g k t) from
              dif_neg (zNE k.2)]
      rw [vfz,vc6,zCA Subtype.val hg0_eq,neg_add_cancel];rfl)
    have hF0:gFull=0:=hμ_inj (hμF.trans (zMz μ).symm)
    refine funext fun k=>funext fun t=>zSE ?_
    have vh3:k.1≠k0:=zNE k.2
    have h1:(gFull ⟨k.1,Finset.mem_of_mem_erase k.2⟩ t).1=0 :=
      zCA Subtype.val (zCf (zCf hF0 ⟨k.1,Finset.mem_of_mem_erase k.2⟩) t)
    have h2:gFull ⟨k.1,Finset.mem_of_mem_erase k.2⟩ t=liftB k (g k t):=dif_neg vh3;rw [h2] at h1
    change (g k t).1=0;rw [← vbc k (g k t),h1,zMz]
  have hμ'_surj:Surjective μ':=fun ⟨xb,hxb⟩=>by
      obtain ⟨x,hxI,rfl⟩:=(Ideal.mem_map_iff_of_surjective mk
        zQS).mp hxb
      obtain ⟨g,hg⟩:=hμ_surj ⟨x,hxI⟩
      let g':FreeT':=fun k t =>
        let u:=g ⟨k.1,Finset.mem_of_mem_erase k.2⟩ t
        ⟨mk u.1,by change mk u.1*mk (S.e k.1)=mk u.1;rw [← zMm,u.2]⟩
      refine ⟨g',zSE ?_⟩
      have vhh:x=∑ k:T,∑ t,(g k t).1*(bk k.1 t).1:=(zCA Subtype.val hg).symm.trans (hμ_def g)
      change (∑ k:T',∑ t,mk (g ⟨k.1,Finset.mem_of_mem_erase k.2⟩ t).1*mk (bk k.1 t).1)=mk x;rw [vhh]
      let F0:Fin n → A⧸I0:=fun j =>
        if hj:j∈T then ∑ t,mk (g ⟨j,hj⟩ t).1*mk (bk j t).1 else 0
      have hR1:mk (∑ k:T,∑ t,(g k t).1*(bk k.1 t).1)=∑ k:T,F0 k.1:=by
        rw [map_sum];refine zFC rfl fun k _ => ?_
        dsimp only [F0];rw [dif_pos k.2,map_sum];exact zFC rfl fun t _ => zMm mk _ _
      have h0:F0 k0=0:=by
        dsimp only [F0];rw [dif_pos hk0]
        refine zFZ fun t _ => ?_
        rw [← zMm];exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (by rw [← (g ⟨k0,hk0⟩ t).2];exact S.qo k0 _ _)
      have hL1:(∑ k:T',∑ t,mk (g ⟨k.1,Finset.mem_of_mem_erase k.2⟩ t).1*mk (bk k.1 t).1) =
          ∑ k:T',F0 k.1:=zFC rfl fun k _=>by
        dsimp only [F0];rw [dif_pos (Finset.mem_of_mem_erase k.2)]
      have vh1:(∑ k:T',F0 k.1)=∑ k:T,F0 k.1:=by have hs:=qd2 T hk0 F0;rw [h0,z0a] at hs;exact hs
      exact hL1.trans (vh1.trans hR1.symm)
  have va6:Projective (A⧸I0) Ibar :=
    let e:=zLB μ' ⟨hμ'_inj,hμ'_surj⟩
    Module.Projective.of_lifting_property fun {M N} _ _ _ _ f g hf=>by
      obtain ⟨h,hh⟩:=Module.projective_lifting_property f (g.comp e.toLinearMap) hf
      exact ⟨h.comp e.symm.toLinearMap,zLE fun y=>by
        have hy:=zCA (fun k=>k (e.symm y)) hh
        change f (h (e.symm y))=g (e (e.symm y)) at hy;rw [e.apply_symm_apply] at hy;exact hy⟩
  exact va6
lemma qdk (S:Qb K A n) (I:Ideal A) [I.IsTwoSided]
    (hne:I ≠ ⊥) (hher:ZHI A I) (hquot:IsQuasiHereditary (A⧸I)) :
    ∃ k0:Fin n,
      (∀ x:A,S.e k0*x*S.e k0=algebraMap K A (S.coord k0 x)*S.e k0) ∧
      ZHI A (S.ql k0) ∧
      (∀ i:Fin n,
        ZNe (↥(Submodule.comap (S.Qh i).subtype (S.ql k0)) ≃ₗ[A]
          (Fin (finrank K (S.Qe k0 i)) → S.Qh k0))) ∧
      IsQuasiHereditary (A⧸S.ql k0):=by
  classical
  let J:=jacobson A
  let T:Finset (Fin n):=Finset.univ.filter fun k=>S.e k∈I
  have vby:∀ k∈T,∀ x:A,
      S.e k*x*S.e k=algebraMap K A (S.coord k x)*S.e k:=fun k hk x=>by
    have hek:S.e k∈I:=(Finset.mem_filter.mp hk).2
    have hr:=S.qbl k x
    have h0:=(qn.mp hher.2.1) (S.e k) hek _ hr (S.e k) hek
    have vb2:S.e k*(S.e k*x*S.e k-algebraMap K A (S.coord k x)*S.e k)*S.e k =
        S.e k*x*S.e k-algebraMap K A (S.coord k x)*S.e k:=by
      simp only [zmb,zbm,← zAs,S.e_idem]
      congr 1
      · simp [mul_assoc,S.e_idem]
      · rw [← zAC,zAs,S.e_idem,zAs,S.e_idem]
    exact sub_eq_zero.mp (vb2 ▸ h0)
  have vce:∀ k∈T,∀ k'∈T,k≠k' → ∀ x:A,S.e k*x*S.e k'=0 :=
    fun k hk k' hk' vbg x=>by
      have hek:S.e k∈I:=(Finset.mem_filter.mp hk).2
      have hek':S.e k'∈I:=(Finset.mem_filter.mp hk').2
      have h0:=(qn.mp hher.2.1) (S.e k) hek _ (S.off vbg x) (S.e k') hek'
      have:S.e k*(S.e k*x*S.e k')*S.e k'=S.e k*x*S.e k':=by
        rw [← zAs (S.e k),← zAs (S.e k),S.e_idem,zAs,zAs,S.e_idem,← zAs]
      rwa [this] at h0
  have:=hher.2.2
  have vgo:S.Qi I:=S.qf I.subtype zVI S.qbc
  let eqvI:S.Qz I ≃ₗ[A] I:=S.qdo I vgo
  have vcw:∀ k:Fin n,0 < S.qad k I → k∈T:=fun k hk=>by
    refine Finset.mem_filter.mpr ⟨zMU k,?_⟩
    let t0:Fin (S.qad k I):=⟨0,hk⟩
    let g0:S.Qz I:=fun j s =>
      if h:j=k then if h ▸ s=t0 then ⟨S.e j,S.e_idem j⟩ else 0 else 0
    let y:I:=eqvI g0
    have hy2:y.1∈I*I:=by rw [← qa3,hher.1];exact y.2
    let πk:I →ₗ[A] A :=
      { toFun:=fun z=>(eqvI.symm z k t0).1
        map_add':=fun a b=>by simp
        map_smul':=fun r a=>by simp }
    have hπy : πk y=S.e k:=by simp [πk,y,g0]
    have hle:I*I ≤ I:=by rw [← qa3,hher.1]
    let Sub:Ideal A :=
      { carrier:={ z:A | ∃ hz:z∈I,πk ⟨z,hz⟩∈I }
        add_mem':=fun {a b} ⟨ha,hpa⟩ ⟨hb,hpb⟩ =>
          ⟨I.add_mem ha hb,by
            have:(⟨a+b,I.add_mem ha hb⟩:I)=⟨a,ha⟩+⟨b,hb⟩:=rfl
            rw [this,zMa];exact I.add_mem hpa hpb⟩
        zero_mem':=⟨I.zero_mem,by
          have:(⟨0,I.zero_mem⟩:I)=0:=rfl;rw [this,zMz];exact I.zero_mem⟩
        smul_mem':=fun r {a} ⟨ha,hpa⟩ =>
          ⟨I.mul_mem_left r ha,by
            change πk (r•⟨a,ha⟩)∈I;rw [zMs];exact I.mul_mem_left r hpa⟩ }
    have hSub:I*I ≤ Sub:=Ideal.mul_le.mpr fun a ha b hb =>
      ⟨I.mul_mem_left a hb,by
        have:(⟨a*b,I.mul_mem_left a hb⟩:I)=a•⟨b,hb⟩:=rfl
        rw [this,zMs];exact zMR _ I ha⟩
    obtain ⟨_,hpy⟩:=hSub hy2;rwa [hπy] at hpy
  have vck:I=∑ k∈T,S.ql k:=by
    refine le_antisymm (fun x hx => ?_) (Finset.sum_induction _ (fun J:Ideal A=>J ≤ I) (fun _ _ ha hb=>sup_le ha hb) bot_le fun k hk =>
      Submodule.span_le.mpr fun _ ⟨⟨a,b⟩,h⟩ =>
        h ▸ zMR b I (I.mul_mem_left a (Finset.mem_filter.mp hk).2))
    let g:=eqvI.symm ⟨x,hx⟩
    have hg:(eqvI g).1=x:=zCA Subtype.val (eqvI.apply_symm_apply ⟨x,hx⟩)
    have vbe:g=∑ k:Fin n,∑ t:Fin (S.qad k I),
        (g k t).1•(fun j s =>
          if h:j=k then if h ▸ s=t then ⟨S.e j,S.e_idem j⟩ else 0 else 0):=by
      ext j s
      have hv:∀ {α:Type} (u:Finset α) (F : α → S.Qz I),
          ((∑ a∈u,F a) j s).1=∑ a∈u,(F a j s).1:=fun u F =>
        Finset.induction_on u rfl fun a u ha ih=>by
          rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA (_ + ·) ih
      rw [hv,zF1 j]
      · rw [hv,zF1 s]
        · simp;exact ((g j s).2).symm
        · intro t _ hts;simp [Ne.symm hts]
        · intro h;exact absurd (zMU s) h
      · intro k _ hkj;rw [hv];exact zFZ fun _ _=>by simp [Ne.symm hkj]
      · intro h;exact absurd (zMU j) h
    rw [← hg,vbe,map_sum,AddSubmonoidClass.coe_finsetSum]
    refine zUM _ fun k _ => ?_
    rw [map_sum,AddSubmonoidClass.coe_finsetSum]
    refine zUM _ fun t _ => ?_
    have hkT:k∈T:=vcw k (Nat.zero_lt_of_lt t.2);rw [zMs,zVS,zEM,← (g k t).2]
    exact (Finset.single_le_sum (f:=fun j=>S.ql j) (fun _ _ => bot_le) hkT)
        (S.qo k (g k t).1 _)
  have vhu:T.Nonempty:=by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.sum_empty] at vck;exact hne vck
  let bk:∀ k:Fin n,Basis (Fin (finrank K (S.Qn k))) K (S.Qn k) :=
    fun k=>Module.finBasis K (S.Qn k)
  let FreeT:=∀ k:T,Fin (finrank K (S.Qn k.1)) → S.Qh k.1
  let μ : FreeT →ₗ[A] I :=
    { toFun:=fun g=>⟨∑ k:T,∑ t,(g k t).1*(bk k.1 t).1,by
        rw [vck]
        refine zUM _ fun k _ => zUM _ fun t _ => ?_
        refine (Finset.single_le_sum (f:=fun j=>S.ql j) (fun _ _ => bot_le) k.2) ?_
        rw [← (g k t).2];exact S.qo k.1 (g k t).1 (bk k.1 t).1⟩
      map_add':=fun g1 g2=>zSE (by
        change (∑ k:T,∑ t,((g1 k t).1+(g2 k t).1)*(bk k.1 t).1)=(∑ k:T,∑ t,(g1 k t).1*(bk k.1 t).1)+∑ k:T,∑ t,(g2 k t).1*(bk k.1 t).1
        simp_rw [zam,zSD])
      map_smul':=fun r g=>zSE (by
        change (∑ k:T,∑ t,(r*(g k t).1)*(bk k.1 t).1)=r*∑ k:T,∑ t,(g k t).1*(bk k.1 t).1
        simp_rw [zFm,zAs]) }
  have hμ_surj:Surjective μ:=fun ⟨x,hx⟩=>by
    have vai:x∈LinearMap.range (I.subtype.comp μ):=by
      rw [vck] at hx
      have vg0:∀ k∈T,S.ql k ≤ LinearMap.range (I.subtype.comp μ):=fun k hk =>
        Submodule.span_le.mpr fun _ ⟨⟨a,b⟩,h⟩=>by
          subst h
          let rb:S.Qn k:=⟨S.e k*b,by show S.e k * _ = _;rw [← zAs,S.e_idem]⟩
          let g:FreeT:=fun k' t =>
            if hkk:k'.1=k then
              ⟨(bk k'.1).repr (hkk ▸ rb) t•(a*S.e k'.1),
                by show _ * S.e k'.1 = _;rw [zMA,zAs,S.e_idem]⟩
            else 0
          refine ⟨g,?_⟩
          change (∑ k':T,∑ t,(g k' t).1*(bk k'.1 t).1)=a*S.e k*b;rw [zF1 ⟨k,hk⟩]
          · simp only [g,↓reduceDIte]
            have:(∑ t,((bk k).repr rb t•(a*S.e k))*(bk k t).1) =
                a*S.e k*(∑ t,(bk k).repr rb t•bk k t).1:=by
              rw [AddSubmonoidClass.coe_finsetSum,zFm];exact zFC rfl fun t _=>by rw [zMA,← zSC];rfl
            rw [this,(bk k).sum_repr,show rb.1=S.e k*b from rfl,← zAs,zAs a,S.e_idem]
          · rintro ⟨k',hk'⟩ _ vbg
            have hkk:k'≠k:=fun h=>vbg (zSE h);simp [g,hkk]
          · intro h;exact absurd (zMU _) h
      have vd9:(∑ k∈T,S.ql k) ≤ LinearMap.range (I.subtype.comp μ) :=
        Finset.sum_induction _ (fun J:Ideal A=>J ≤ LinearMap.range (I.subtype.comp μ)) (fun _ _ ha hb=>sup_le ha hb) bot_le vg0
      exact vd9 hx
    obtain ⟨g,hg⟩:=vai;exact ⟨g,zSE hg⟩
  obtain ⟨σ,hσ⟩:=Module.projective_lifting_property μ LinearMap.id hμ_surj
  have hμ_inj:Injective μ:=by
    have vfj:∀ g:FreeT,μ g=0 → ∀ k:T,∀ t,S.e k.1*(g k t).1=0 :=
      fun g hg k=>by
        have h0:S.e k.1*(μ g).1=0:=by rw [hg];exact zm0 _
        change S.e k.1*(∑ k':T,∑ t,(g k' t).1*(bk k'.1 t).1)=0 at h0;rw [zFm,zF1 k] at h0
        · have vcv:∀ t,S.e k.1*((g k t).1*(bk k.1 t).1) =
              (S.coord k.1 (g k t).1•bk k.1 t).1:=fun t=>by
            rw [← (g k t).2,← zAs,← zAs,vby k.1 k.2 (g k t).1,
              zAs,(bk k.1 t).2,← zAS,(g k t).2];rfl
          simp_rw [zFm,vcv] at h0
          have vfx:∑ t,S.coord k.1 (g k t).1•bk k.1 t=0 :=
            zSE ((AddSubmonoidClass.coe_finsetSum _ _).trans h0)
          intro t
          have hc0:=Fintype.linearIndependent_iff.mp (bk k.1).linearIndependent _ vfx t
          rw [← (g k t).2,← zAs,vby k.1 k.2 (g k t).1,hc0,zMz,z0m]
        · intro k' _ hk'k
          rw [zFm]
          refine zFZ fun t _ => ?_
          rw [← (g k' t).2,← zAs,← zAs,
            vce k.1 k.2 k'.1 k'.2 (fun h=>hk'k (zSE h).symm),z0m]
        · intro h;exact absurd (zMU k) h
    let Ksub:=LinearMap.ker μ
    have hKJ:∀ w:Ksub,w.1∈J•(⊤ : ZSb A FreeT):=fun w=>by
      have vai:∀ k:T,∀ t,(w.1 k t).1∈J:=fun k t =>
        (S.qc1 _).mpr fun j=>by
          by_cases hjk:j=k.1
          · have h0:=zCA (S.coord j) (vfj w.1 w.2 k t)
            rwa [zMz,zMm,S.qaj,if_pos hjk.symm,z1m] at h0
          · rw [← (w.1 k t).2,zMm,S.qaj,if_neg (Ne.symm hjk),zm0]
      have hw:w.1=∑ k:T,∑ t,(w.1 k t).1•(fun k' s =>
          if h:k'=k then if h ▸ s=t then ⟨S.e k'.1,S.e_idem k'.1⟩ else 0 else 0):=by
        ext k' s
        have hv:∀ {α:Type} (u:Finset α) (F : α → FreeT),
            ((∑ a∈u,F a) k' s).1=∑ a∈u,(F a k' s).1:=fun u F =>
          Finset.induction_on u rfl fun a u ha ih=>by
            rw [Finset.sum_insert ha,Finset.sum_insert ha];exact zCA (_ + ·) ih
        rw [hv,zF1 k']
        · rw [hv,zF1 s]
          · simp;exact ((w.1 k' s).2).symm
          · intro t _ hts;simp [Ne.symm hts]
          · intro h;exact absurd (zMU s) h
        · intro k _ hkk';rw [hv];exact zFZ fun _ _=>by simp [Ne.symm hkk']
        · intro h;exact absurd (zMU k') h
      rw [hw]
      exact zUM _ fun k _ => zUM _ fun t _ =>
        zMM (vai k t) zMT
    have hJK:J•(⊤ : ZSb A Ksub) = ⊤ := eq_top_iff.mpr fun w _=>by
      let qK:FreeT →ₗ[A] Ksub :=
        { toFun:=fun z=>⟨z - σ (μ z),by
            rw [zMK,zM3,
              show μ (σ (μ z)) = μ z from zCA (fun l=>l (μ z)) hσ,zsf]⟩
          map_add':=fun a b=>zSE (by simp;abel)
          map_smul':=fun r a=>zSE (by simp [smul_sub]) }
      have hqw:qK w.1=w:=zSE (by
        show w.1 - σ (μ w.1)=w.1;rw [LinearMap.mem_ker.mp w.2,zMz,zb0])
      rw [← hqw]
      exact Submodule.smul_induction_on (hKJ w)
        (fun r hr z _=>by rw [zMs];exact zMM hr zMT)
        (fun a b ha hb=>by rw [zMa];exact zAM _ ha hb)
    have van:ZSg Ksub:=q3 (K:=K) (A:=A) hJK
    exact LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun g hg0 =>
      zCA Subtype.val (zEl (⟨g,hg0⟩:Ksub) 0))
  obtain ⟨k0,hk0⟩:=vhu
  let I0:=S.ql k0
  have vct:I0 ≤ I:=by rw [vck];exact Finset.single_le_sum (f:=fun j=>S.ql j) (fun _ _ => bot_le) hk0
  let μ0:(Fin (finrank K (S.Qn k0)) → S.Qh k0) →ₗ[A] I0 :=
    { toFun:=fun g=>⟨∑ t,(g t).1*(bk k0 t).1,
        zUM _ fun t _=>by rw [← (g t).2];exact S.qo k0 (g t).1 (bk k0 t).1⟩
      map_add':=fun a b=>zSE (by simp [add_mul,Finset.sum_add_distrib])
      map_smul':=fun r a=>zSE (by simp [Finset.mul_sum,mul_assoc]) }
  have hμ0_inj:Injective μ0:=fun g1 g2 h=>by
    let emb:(Fin (finrank K (S.Qn k0)) → S.Qh k0) → FreeT :=
      fun g k t=>if hk:k.1=k0 then hk ▸ g (hk ▸ t) else 0
    have hμe:∀ g,(μ (emb g)).1=(μ0 g).1:=fun g=>by
      change (∑ k:T,∑ t,(emb g k t).1*(bk k.1 t).1) = _;rw [zF1 ⟨k0,hk0⟩]
      · simp [emb];rfl
      · rintro ⟨k,hk⟩ _ vbg;have hkk:k≠k0:=fun h'=>vbg (zSE h');simp [emb,hkk]
      · intro h';exact absurd (zMU _) h'
    have heq:=hμ_inj (zSE ((hμe g1).trans ((zCA Subtype.val h).trans (hμe g2).symm)))
    ext t
    have:=zCf (zCf heq ⟨k0,hk0⟩) t
    simpa [emb] using this
  have hμ0_surj:Surjective μ0:=fun ⟨x,hx⟩=>by
    have hle:I0 ≤ LinearMap.range (I0.subtype.comp μ0):=Submodule.span_le.mpr
      fun _ ⟨⟨a,b⟩,h⟩=>by
        subst h
        let rb:S.Qn k0:=⟨S.e k0*b,by show S.e k0 * _ = _;rw [← zAs,S.e_idem]⟩
        refine ⟨fun t=>⟨(bk k0).repr rb t•(a*S.e k0),
          by show _ * S.e k0 = _;rw [zMA,zAs,S.e_idem]⟩,?_⟩
        change (∑ t,((bk k0).repr rb t•(a*S.e k0))*(bk k0 t).1)=a*S.e k0*b
        have:(∑ t,((bk k0).repr rb t•(a*S.e k0))*(bk k0 t).1) =
            a*S.e k0*(∑ t,(bk k0).repr rb t•bk k0 t).1:=by
          rw [AddSubmonoidClass.coe_finsetSum,zFm];exact zFC rfl fun t _=>by rw [zMA,← zSC];rfl
        rw [this,(bk k0).sum_repr,show rb.1=S.e k0*b from rfl,← zAs,zAs a,S.e_idem]
    obtain ⟨g,hg⟩:=hle hx;exact ⟨g,zSE hg⟩
  have veq:ZHI A I0:=by
    refine ⟨le_antisymm (by rw [qa3,qbw];exact fun x _ y hy=>I0.mul_mem_left x hy)
      (Submodule.span_le.mpr fun _ ⟨⟨a,b⟩,h⟩=>by
        rw [← h,qa3]
        show a*S.e k0*b∈I0*I0
        have:a*S.e k0*b=(a*S.e k0*1)*(1*S.e k0*b):=by simp [mul_assoc,← mul_assoc (S.e k0),S.e_idem]
        rw [this]
        exact Ideal.mul_mem_mul (S.qo k0 a 1)
          (S.qo k0 1 b)),
      qn.mpr fun x hx r hr y hy =>
        (qn.mp hher.2.1) x (vct hx) r hr y (vct hy),?_⟩
    have:Projective A (Fin (finrank K (S.Qn k0)) → S.Qh k0) :=
      qbo _
    let eqv0:=zLB μ0 ⟨hμ0_inj,hμ0_surj⟩
    exact zPS eqv0.symm.toLinearMap eqv0.toLinearMap
      (zLE eqv0.apply_symm_apply)
  have vf0:∀ i:Fin n,
      ZNe (↥(Submodule.comap (S.Qh i).subtype I0) ≃ₗ[A]
        (Fin (finrank K (S.Qe k0 i)) → S.Qh k0)):=fun i=>by
    let bi:=Module.finBasis K (S.Qe k0 i)
    let ψ : (Fin (finrank K (S.Qe k0 i)) → S.Qh k0) →ₗ[A]
        ↥(Submodule.comap (S.Qh i).subtype I0) :=
      { toFun:=fun g=>⟨⟨∑ t,(g t).1*(bi t).1,by
          show (∑ t,(g t).1*(bi t).1)*S.e i = _;rw [zFs]
          exact zFC rfl fun t _=>by rw [zAs,(bi t).2.2]⟩,
          show ∑ t,(g t).1*(bi t).1∈I0 from zUM I0 fun t _=>by rw [← (g t).2];exact S.qo k0 (g t).1 (bi t).1⟩
        map_add':=fun a b=>zSE (zSE (by simp [add_mul,Finset.sum_add_distrib]))
        map_smul':=fun r a=>zSE (zSE (by simp [Finset.mul_sum,mul_assoc])) }
    have hψ_surj:Surjective ψ:=fun ⟨⟨x,hxi⟩,hxI⟩=>by
      have vej:∀ z∈I0,∃ g,(ψ g).1.1=z*S.e i:=fun z hz =>
        Submodule.span_induction
          (fun _ ⟨⟨a,b⟩,h⟩=>by
            subst h
            let p:S.Qe k0 i:=⟨S.e k0*b*S.e i,
              by rw [← zAs,← zAs,S.e_idem],
              by rw [zAs (S.e k0*b),S.e_idem]⟩
            refine ⟨fun t=>⟨bi.repr p t•(a*S.e k0),
              by show _ * S.e k0 = _;rw [zMA,zAs,S.e_idem]⟩,?_⟩
            change (∑ t,(bi.repr p t•(a*S.e k0))*(bi t).1)=a*S.e k0*b*S.e i
            have:(∑ t,(bi.repr p t•(a*S.e k0))*(bi t).1) =
                a*S.e k0*(∑ t,bi.repr p t•bi t).1:=by
              rw [AddSubmonoidClass.coe_finsetSum,zFm];exact zFC rfl fun t _=>by rw [zMA,← zSC];rfl
            rw [this,bi.sum_repr]
            show a*S.e k0*(S.e k0*b*S.e i)=a*S.e k0*b*S.e i;rw [← zAs,← zAs,zAs a,S.e_idem])
          ⟨0,by simp [ψ]⟩
          (fun u v _ _ ⟨gu,hgu⟩ ⟨gv,hgv⟩ =>
            ⟨gu+gv,(zCA (fun q=>q.1.1) (zMa ψ gu gv)).trans (by change (ψ gu).1.1+(ψ gv).1.1 = _;rw [hgu,hgv,zam])⟩)
          (fun r u _ ⟨gu,hgu⟩ =>
            ⟨r•gu,(zCA (fun q=>q.1.1) (zMs ψ r gu)).trans (by change r*(ψ gu).1.1 = _;rw [hgu,zEM,zAs])⟩) hz
      obtain ⟨g,hg⟩:=vej x hxI;exact ⟨g,zSE (zSE (hg.trans hxi))⟩
    have hψ_inj:Injective ψ:=fun g1 g2 h=>by
      rw [← zSZ];let g:=g1-g2
      have hg0:(ψ g).1.1=0:=by
        have:=zCA (fun q=>q.1.1) (show ψ g=0 by rw [zM3,h,zsf]);exact this
      let g':Fin (finrank K (S.Qn k0)) → S.Qh k0:=fun s =>
        ⟨∑ t,(bk k0).repr ⟨(bi t).1,(bi t).2.1⟩ s•(g t).1,by
          show (∑ t,_)*S.e k0 = _;rw [zFs];exact zFC rfl fun t _=>by rw [zMA,(g t).2]⟩
      have hμg' : μ0 g'=0:=zSE (by
        show (∑ s,(∑ t,(bk k0).repr ⟨(bi t).1,(bi t).2.1⟩ s•(g t).1)*(bk k0 s).1)=0
        simp_rw [zFs,zMA]
        rw [Finset.sum_comm]
        have:∀ t,(∑ s,(bk k0).repr ⟨(bi t).1,(bi t).2.1⟩ s•((g t).1*(bk k0 s).1)) =
            (g t).1*(bi t).1:=fun t=>by
          have hs:(∑ s,(bk k0).repr ⟨(bi t).1,(bi t).2.1⟩ s•(bk k0 s)).1=(bi t).1 :=
            zCA Subtype.val ((bk k0).sum_repr ⟨(bi t).1,(bi t).2.1⟩)
          refine (zFC rfl fun s _ => (zSC _ _ _).symm).trans ?_
          rw [← zFm]
          have hcs:(∑ s,(bk k0).repr ⟨(bi t).1,(bi t).2.1⟩ s•bk k0 s).1 =
              ∑ s,(bk k0).repr ⟨(bi t).1,(bi t).2.1⟩ s•(bk k0 s).1:=AddSubmonoidClass.coe_finsetSum _ _
          exact zCA ((g t).1 * ·) (hcs.symm.trans hs)
        simp_rw [this];exact hg0)
      have vdj:g'=0:=hμ0_inj (hμg'.trans (zMz μ0).symm)
      refine funext fun t => ?_
      have hgt:∀ φ : A →ₗ[K] K,φ (g t).1=0:=fun φ=>by
        have vfx:∑ t',φ (g t').1•(⟨(bi t').1,(bi t').2.1⟩:S.Qn k0)=0 :=
          (bk k0).repr.injective (Finsupp.ext fun s=>by
            simp only [map_sum,zMs,Finsupp.coe_finsetSum,Finsupp.coe_smul,
              Finset.sum_apply,zPM,zEM,zMz,Finsupp.coe_zero,
              Pi.zero_apply]
            have hs0:∑ t',(bk k0).repr ⟨(bi t').1,(bi t').2.1⟩ s•(g t').1=0 :=
              zCA Subtype.val (zCf vdj s)
            have:=zCA φ hs0
            simp only [map_sum,zMs,zEM,zMz] at this;rw [← this];exact zFC rfl fun _ _ => zmc _ _)
        have vhp:∑ t',φ (g t').1•bi t'=0:=zSE (by
          have h1:(∑ t',φ (g t').1•bi t').1=∑ t',φ (g t').1•(bi t').1 :=
            AddSubmonoidClass.coe_finsetSum _ _
          have h2:(∑ t',φ (g t').1•(⟨(bi t').1,(bi t').2.1⟩:S.Qn k0)).1 =
              ∑ t',φ (g t').1•(bi t').1:=AddSubmonoidClass.coe_finsetSum _ _
          exact h1.trans (h2.symm.trans (zCA Subtype.val vfx)))
        exact Fintype.linearIndependent_iff.mp bi.linearIndependent _ vhp t
      refine zSE ?_
      let bA:=Module.finBasis K A
      exact bA.repr.injective (Finsupp.ext fun r=>(hgt (bA.coord r)).trans (by simp))
    exact ⟨(zLB ψ ⟨hψ_inj,hψ_surj⟩).symm⟩
  have vf7:IsQuasiHereditary (A⧸I0):=by
    let T':Finset (Fin n):=T.erase k0
    by_cases hT':T' = ∅
    · have hTeq:T={k0}:=by
        ext j;simp only [Finset.mem_singleton]
        exact ⟨fun hj=>by_contra fun hjk =>
          Finset.notMem_empty j (hT' ▸ Finset.mem_erase.mpr ⟨hjk,hj⟩),
          fun hj=>hj ▸ hk0⟩
      have vhc:I0=I:=by rw [vck,hTeq,Finset.sum_singleton]
      exact qp (Ideal.quotEquivOfEq vhc) hquot
    ·
      let mk:A →+* A⧸I0:=Ideal.Quotient.mk I0
      let Ibar:Ideal (A⧸I0):=I.map mk
      have:Ibar.IsTwoSided:=⟨fun {y r} hy=>by
        obtain ⟨s,rfl⟩:=zQS r
        exact Submodule.span_induction
          (fun _ ⟨a,ha,h⟩=>h ▸ by rw [← zMm];exact Ideal.mem_map_of_mem mk (zMR s I ha))
          (by rw [z0m];exact Submodule.zero_mem _)
          (fun a b _ _ ha hb=>by rw [zam];exact zAM _ ha hb)
          (fun a b _ hb=>by rw [zEM,zAs];exact Submodule.smul_mem _ a hb) hy⟩
      obtain ⟨k1,hk1⟩:=Finset.nonempty_iff_ne_empty.mpr hT'
      have hk1T:k1∈T:=Finset.mem_of_mem_erase hk1
      have vfe:k1≠k0:=zNE hk1
      have vdx:Ibar ≠ ⊥:=fun hb=>S.qcj vfe <| by
        have hm:mk (S.e k1)∈Ibar:=Ideal.mem_map_of_mem mk (Finset.mem_filter.mp hk1T).2
        rw [hb] at hm;exact Ideal.Quotient.eq_zero_iff_mem.mp ((zMb _).mp hm)
      have vbq:∀ (J1 J2:Ideal A) [J1.IsTwoSided],
          (J1*J2).map mk=J1.map mk*J2.map mk:=fun J1 J2 _ =>
        le_antisymm (Ideal.map_le_iff_le_comap.mpr (Ideal.mul_le.mpr fun a ha b hb=>by
            refine Ideal.mem_comap.mpr ?_;rw [zMm]
            exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem mk ha) (Ideal.mem_map_of_mem mk hb)))
          (Ideal.mul_le.mpr fun yb hy zb hz=>by
            obtain ⟨a,ha,rfl⟩:=(Ideal.mem_map_iff_of_surjective mk zQS).mp hy
            obtain ⟨b,hb,rfl⟩:=(Ideal.mem_map_iff_of_surjective mk zQS).mp hz
            rw [← zMm];exact Ideal.mem_map_of_mem mk (Ideal.mul_mem_mul ha hb))
      have vcp:Ibar ^ 2=Ibar:=by rw [qa3,← vbq I I,← qa3,hher.1]
      have vh9:jacobson (A⧸I0)=J.map mk:=by
        refine le_antisymm (fun xb hxb => ?_) (Ideal.map_le_iff_le_comap.mpr fun r hr =>
          qq mk zQS hr)
        obtain ⟨x,rfl⟩:=zQS xb
        have van:=S.qaf x
        have hc0:∀ i:Fin n,i≠k0 → S.coord i x=0:=fun i hi=>by
          have vas:I0 ≤ RingHom.ker (S.coord i).toRingHom:=Submodule.span_le.mpr
            fun _ ⟨⟨a,b⟩,h⟩=>by
              subst h;show S.coord i (a*S.e k0*b)=0;rw [zMm,zMm,S.qaj,if_neg hi.symm,zm0,z0m]
          let φi:(A⧸I0) →+* K:=Ideal.Quotient.lift I0 (S.coord i).toRingHom vas
          have vai:=qq φi
            (fun c=>⟨mk (algebraMap K A c),by
                                                 show S.coord i (algebraMap K A c)=c
                                                 exact zHC (S.coord i) c⟩) hxb
          have hJK:jacobson K = ⊥:=by
            rw [zeb];intro c hc;rw [zMb]
            by_contra hc0'
            obtain ⟨u,hu⟩:=qy.mp hc (-c⁻¹)
            have:(1+c*(-c⁻¹)) * ↑u⁻¹ = 1:=by rw [← hu,zMI]
            simp [mul_inv_cancel₀ hc0'] at this
          rw [hJK,zMb] at vai;exact vai
        have vb9:x=(x-∑ i,algebraMap K A (S.coord i x)*S.e i) +
            algebraMap K A (S.coord k0 x)*S.e k0:=by
          have:(∑ i,algebraMap K A (S.coord i x)*S.e i) =
              algebraMap K A (S.coord k0 x)*S.e k0 :=
            zF1 k0 (fun i _ hi=>by rw [hc0 i hi,zMz,z0m])
              (fun h=>absurd (zMU k0) h)
          rw [this,sub_add_cancel]
        rw [vb9,zMa,show mk (algebraMap K A (S.coord k0 x)*S.e k0)=0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (I0.mul_mem_left _ (S.qek k0)),za0]
        exact Ideal.mem_map_of_mem mk van
      have vc0:Ibar*jacobson (A⧸I0)*Ibar = ⊥:=by
        have:(I*J).IsTwoSided:=inferInstance
        rw [vh9,← vbq I J,← vbq (I*J) I,hher.2.1,Ideal.map_bot]
      have va6:=S.qd9 I T (fun k hk=>(Finset.mem_filter.mp hk).2)
        vce bk μ (fun _ => rfl) hμ_inj hμ_surj k0 hk0 μ0 (fun _ => rfl) hμ0_surj
      exact IsQuasiHereditary.step (A⧸I0) Ibar vdx ⟨vcp,vc0,va6⟩
        (qp (qfu I0 I vct) hquot)
  exact ⟨k0,vby k0 hk0,veq,vf0,vf7⟩
def qga (S:Qb K A (n+1)) :
    Qb K (A⧸S.ql (Fin.last n)) n :=
  let mk:A →ₐ[K] A⧸S.ql (Fin.last n) :=
    zQA K (S.ql (Fin.last n))
  { e:=fun i=>mk (S.e i.castSucc)
    e_ne:=fun i h=>S.qcj (Fin.castSucc_ne_last i)
      (Ideal.Quotient.eq_zero_iff_mem.mp h)
    e_idem:=fun i=>by rw [← zMm,S.e_idem]
    e_orth:=fun hij=>by rw [← zMm,S.e_orth (fun h=>hij (Fin.castSucc_injective n h)),zMz]
    sum_e:=by
      have h1:mk (∑ i:Fin (n+1),S.e i)=1:=by rw [S.sum_e,map_one]
      rw [Fin.sum_univ_castSucc,zMa,map_sum,
        show mk (S.e (Fin.last n))=0 from
          Ideal.Quotient.eq_zero_iff_mem.mpr (S.qek (Fin.last n)),za0] at h1
      exact h1
    diag:=fun i xb=>by
      obtain ⟨x,rfl⟩:=zQS xb
      obtain ⟨c,hc⟩:=S.diag i.castSucc x
      refine ⟨c,?_⟩
      have hm:=qq (Ideal.Quotient.mk (S.ql (Fin.last n)))
        zQS hc
      rwa [zM3,zMm,zMm,zMm] at hm
    off:=fun {i j} hij xb=>by
      obtain ⟨x,rfl⟩:=zQS xb
      have hm:=qq (Ideal.Quotient.mk (S.ql (Fin.last n)))
        zQS (S.off (fun h=>hij (Fin.castSucc_injective n h)) x)
      rwa [zMm,zMm] at hm }
def qc (S:Qb K A n) (k:ℕ):Ideal A :=
  Ideal.span { z:A | ∃ (j:Fin n) (a b:A),k ≤ j.1∧z=a*S.e j*b }
instance qge (S:Qb K A n) (k:ℕ):(S.qc k).IsTwoSided :=
  ⟨fun {x r} hx=>Submodule.span_induction
    (fun _ ⟨j,a,b,hj,h⟩=>h ▸ Ideal.subset_span ⟨j,a,b*r,hj,by simp [mul_assoc]⟩)
    (by rw [z0m];exact Submodule.zero_mem _)
    (fun a b _ _ ha hb=>by rw [zam];exact zAM _ ha hb)
    (fun a b _ hb=>by rw [zEM,zAs];exact Submodule.smul_mem _ a hb) hx⟩
omit [FiniteDimensional K A] in
lemma qau (S:Qb K A n) {k1 k2:ℕ} (h:k1 ≤ k2) :
    S.qc k2 ≤ S.qc k1 :=
  Submodule.span_mono fun _ ⟨j,a,b,hj,hz⟩=>⟨j,a,b,le_trans h hj,hz⟩
omit [FiniteDimensional K A] in
lemma qdw (S:Qb K A n):S.qc n = ⊥ := eq_bot_iff.mpr
  (Submodule.span_le.mpr fun _ ⟨j,_,_,hj,_⟩=>absurd j.2 (not_lt_of_ge hj))
abbrev Qs (S:Qb K A n) (j:Fin n):Type:=A⧸S.qc (j.1+1)
def qa (S:Qb K A n) (j:Fin n):A →ₐ[K] S.Qs j :=
  zQA K (S.qc (j.1+1))
def Qq (S:Qb K A n) (j:Fin n):Type :=
  { xb:S.Qs j // xb*S.qa j (S.e j)=xb }
instance deltaGroup (S:Qb K A n) (j:Fin n):ZAG (S.Qq j) where
  zero:=⟨0,z0m _⟩
  add a b:=⟨a.1+b.1,by rw [zam,a.2,b.2]⟩
  neg a:=⟨-a.1,by rw [neg_mul,a.2]⟩
  sub a b:=⟨a.1-b.1,by rw [zbm,a.2,b.2]⟩
  nsmul k a:=⟨k•a.1,by rw [zMA,a.2]⟩
  zsmul k a:=⟨k•a.1,by rw [zMA,a.2]⟩
  add_assoc a b c:=zSE (zaa a.1 b.1 c.1)
  zero_add a:=zSE (z0a a.1)
  add_zero a:=zSE (za0 a.1)
  add_comm a b:=zSE (zac a.1 b.1)
  neg_add_cancel a:=zSE (neg_add_cancel a.1)
  sub_eq_add_neg a b:=zSE (sub_eq_add_neg a.1 b.1)
  nsmul_zero a:=zSE (z0s ℕ a.1)
  nsmul_succ k a:=zSE (succ_nsmul a.1 k)
  zsmul_zero' a:=zSE (z0s ℤ a.1)
  zsmul_succ' k a:=zSE (SubNegMonoid.zsmul_succ' k a.1)
  zsmul_neg' k a:=zSE (SubNegMonoid.zsmul_neg' k a.1)
instance qgv (S:Qb K A n) (j:Fin n):Module A (S.Qq j) where
  smul r a:=⟨S.qa j r*a.1,by rw [zAs,a.2]⟩
  one_smul a:=zSE (by show S.qa j 1*a.1=a.1;rw [map_one,z1m])
  mul_smul r s a:=zSE (by show S.qa j (r*s)*a.1=S.qa j r*(S.qa j s*a.1);rw [zMm,zAs])
  smul_zero _ := zSE (zm0 _)
  smul_add _ a b:=zSE (zma _ a.1 b.1)
  add_smul r s a:=zSE (by show S.qa j (r+s)*a.1=S.qa j r*a.1+S.qa j s*a.1;rw [zMa,zam])
  zero_smul a:=zSE (by show S.qa j 0*a.1=0;rw [zMz,z0m])
def Qw (S:Qb K A n) (j:Fin n):ZSb K (S.Qs j) where
  carrier:={ xb | S.qa j (S.e j)*xb=xb }
  add_mem':=fun {a b} ha hb=>by show _ * (a+b) = _;rw [zma,ha,hb]
  zero_mem':=zm0 _
  smul_mem':=fun c {a} ha=>by show _ * (c•a) = _;rw [zSC,ha]
def Ql (S:Qb K A n) (j:Fin n):Type:=S.Qw j →ₗ[K] K
instance nablaGroup (S:Qb K A n) (j:Fin n):ZAG (S.Ql j) :=
  (inferInstance:ZAG (S.Qw j →ₗ[K] K))
instance qgt (S:Qb K A n) (j:Fin n):FunLike (S.Ql j) (S.Qw j) K :=
  LinearMap.instFunLike
instance qgb (S:Qb K A n) (j:Fin n) :
    LinearMapClass (S.Ql j) K (S.Qw j) K :=
  LinearMap.semilinearMapClass
def qfw (S:Qb K A n) (j:Fin n) (x:S.Qw j) (r:A):S.Qw j :=
  ⟨x.1*S.qa j r,by show _ * (x.1 * _) = _;rw [← zAs,x.2]⟩
instance qg0 (S:Qb K A n) (j:Fin n):Module A (S.Ql j) where
  smul r (φ : S.Qw j →ₗ[K] K) :=
    { toFun:=fun x => φ (S.qfw j x r)
      map_add':=fun a b=>(zCA φ (zSE (zam a.1 b.1 _))).trans (zMa φ _ _)
      map_smul':=fun c a=>(zCA φ (zSE (zMA c a.1 _))).trans (zMs φ c _) }
  one_smul (φ : S.Qw j →ₗ[K] K):=zLE fun x =>
    zCA φ (zSE (by show x.1*S.qa j 1=x.1;rw [map_one,zm1]))
  mul_smul r s (φ : S.Qw j →ₗ[K] K):=zLE fun x =>
    zCA φ (zSE (by show x.1*S.qa j (r*s)=x.1*S.qa j r*S.qa j s;rw [zMm,zAs]))
  smul_zero _ := zLE fun _ => rfl
  smul_add _ _ _ := zLE fun _ => rfl
  add_smul r s (φ : S.Qw j →ₗ[K] K):=zLE fun x =>
    (zCA φ (zSE (by show x.1*S.qa j (r+s)=x.1*S.qa j r+x.1*S.qa j s;rw [zMa,zma]))).trans (zMa φ _ _)
  zero_smul (φ : S.Qw j →ₗ[K] K):=zLE fun x =>
    (zCA φ (zSE (by show x.1*S.qa j 0=0;rw [zMz,zm0]))).trans (zMz φ)
def Qu (S:Qb K A n) (j s i:Fin n):ZSb K (S.Qs j) where
  carrier:={ xb | S.qa j (S.e s)*xb=xb∧xb*S.qa j (S.e i)=xb }
  add_mem':=fun {a b} ha hb=>⟨by rw [zma,ha.1,hb.1],by rw [zam,ha.2,hb.2]⟩
  zero_mem':=⟨zm0 _,z0m _⟩
  smul_mem':=fun c {a} ha=>⟨by rw [zSC,ha.1],by rw [zMA,ha.2]⟩
noncomputable def qam (S:Qb K A n) (i j:Fin n):ℕ :=
  finrank K (S.Qu j j i)
noncomputable def q8 (S:Qb K A n) (j s:Fin n):ℕ :=
  finrank K (S.Qu j s j)
noncomputable def qfk (S:Qb K A n) (j:Fin n)
    (vbd:S.qc (j.1+1) = ⊥):A ≃ₐ[K] S.Qs j :=
  { S.qa j with
    invFun:=Ideal.Quotient.lift (S.qc (j.1+1)) (RingHom.id A)
      (fun _ hx=>(zMb A).mp (vbd ▸ hx))
    left_inv:=fun _ => rfl
    right_inv:=fun xb=>by obtain ⟨x,rfl⟩:=zQS xb;rfl }
def Qc (S:Qb K A n) (i:Fin n) (k:ℕ):ZSb A (S.Qh i) :=
  Submodule.comap (S.Qh i).subtype (S.qc k)
def Qd (S:Qb K A n) (s:Fin n) (k:ℕ):ZSb A (S.Inj s) where
  carrier:={ φ | ∀ x:S.Qn s,x.1∈S.qc k → φ x=0 }
  add_mem':=fun {φ ψ} hφ hψ x hx=>by show φ x + ψ x=0;rw [hφ x hx,hψ x hx,za0]
  zero_mem':=fun _ _ => rfl
  smul_mem':=fun r {φ} hφ x hx=>hφ ⟨x.1*r,by show S.e s * _ = _;rw [← zAs,x.2]⟩
    (zMR r _ hx)
noncomputable def qgi (S:Qb K A n) (j s:Fin n)
    (qB:A ≃ₐ[K] S.Qs j) (hqB:∀ x,qB.symm (S.qa j x)=x)
    (l:ℕ) (b:Fin l → A) (hb:∀ t,S.e s*b t=b t) :
    S.Qd s (j.1+1) →ₗ[A] (Fin l → S.Ql j) where
  toFun φ t :=
    { toFun:=fun y => φ.1 ⟨b t*qB.symm y.1,by show S.e s * _ = _;rw [← zAs,hb t]⟩
      map_add':=fun u v=>(zCA φ.1 (zSE (by show b t*qB.symm (u.1+v.1)=b t*qB.symm u.1+b t*qB.symm v.1;rw [zMa,zma]))).trans (zMa φ.1 _ _)
      map_smul':=fun c u=>(zCA φ.1 (zSE (by show b t*qB.symm (c•u.1)=c•(b t*qB.symm u.1);rw [zMs,zSC]))).trans (zMs φ.1 c _) }
  map_add' _ _ := funext fun _ => zLE fun _ => rfl
  map_smul' r φ := funext fun t=>zLE fun y =>
    zCA φ.1 (zSE (by
      show b t*qB.symm y.1*r=b t*qB.symm (y.1*S.qa j r);rw [zMm,hqB,zAs]))
def Qj (S:Qb K A n):Prop :=
  ∀ j:Fin n,
    S.qam j j=1 ∧
    (∀ i:Fin n,
      ZNe ((S.Qc i j.1⧸(S.Qc i (j.1+1)).comap (S.Qc i j.1).subtype) ≃ₗ[A]
        (Fin (S.qam i j) → S.Qq j))) ∧
    (∀ s:Fin n,
      ZNe ((S.Qd s (j.1+1)⧸(S.Qd s j.1).comap (S.Qd s (j.1+1)).subtype) ≃ₗ[A]
        (Fin (S.q8 j s) → S.Ql j)))
noncomputable def qeq {m:ℕ} {B:Type} [Ring B] [Algebra K B]
    (S2:Qb K B (m+1)) (I1:Ideal B) [I1.IsTwoSided]
    (S':Qb K (B⧸I1) m)
    (hS'e:∀ c:Fin m,zQA K I1 (S2.e c.castSucc)=S'.e c)
    (vad:S2.qc m=I1)
    (vab:∀ k ≤ m,(S'.qc k).comap (zQA K I1).toRingHom =
      S2.qc k)
    (s0:Fin m) {k:ℕ} (hk:k ≤ m) (φ : S2.Qd s0.castSucc k) :
    S'.Qd s0 k :=
  let mk1:B →ₐ[K] B⧸I1:=zQA K I1
  ⟨{ toFun:=fun xb =>
       let x:=zCh (zQS xb.1)
       φ.1 ⟨S2.e s0.castSucc*x,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩
     map_add':=fun a b=>by
       let xa:=zCh (zQS a.1)
       let xb:=zCh (zQS b.1)
       let xab:=zCh (zQS (a.1+b.1))
       have hd:S2.e s0.castSucc*(xab-(xa+xb))∈S2.qc k :=
         S2.qau hk (vad.symm ▸ zML _ _
           (Ideal.Quotient.eq_zero_iff_mem.mp (by
             change mk1 _ = 0
             rw [zM3,zMa,
               show mk1 (zCh (zQS (a.1+b.1)))=(a.1+b.1) from zCS (zQS (a.1+b.1)),
               show mk1 (zCh (zQS a.1))=a.1 from zCS (zQS a.1),
               show mk1 (zCh (zQS b.1))=b.1 from zCS (zQS b.1),zsf])))
       have h0 := φ.2 ⟨_,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩ hd
       have hsp:(⟨S2.e s0.castSucc*(xab-(xa+xb)),
           by show _ * _ = _;rw [← zAs,S2.e_idem]⟩:S2.Qn s0.castSucc) =
         ⟨S2.e s0.castSucc*xab,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩ -
         (⟨S2.e s0.castSucc*xa,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩ +
          ⟨S2.e s0.castSucc*xb,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩) :=
         zSE (by simp [mul_sub,mul_add])
       rw [hsp,zM3,zMa,zSZ] at h0;exact h0
     map_smul':=fun c a=>by
       let xa:=zCh (zQS a.1)
       let xca:=zCh (zQS (c•a.1))
       have hd:S2.e s0.castSucc*(xca-c•xa)∈S2.qc k :=
         S2.qau hk (vad.symm ▸ zML _ _
           (Ideal.Quotient.eq_zero_iff_mem.mp (by
             change mk1 _ = 0
             rw [zM3,zMs,
               show mk1 (zCh (zQS (c•a.1)))=(c•a.1) from zCS (zQS (c•a.1)),
               show mk1 (zCh (zQS a.1))=a.1 from zCS (zQS a.1),zsf])))
       have h0 := φ.2 ⟨_,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩ hd
       have hsp:(⟨S2.e s0.castSucc*(xca-c•xa),
           by show _ * _ = _;rw [← zAs,S2.e_idem]⟩:S2.Qn s0.castSucc) =
         ⟨S2.e s0.castSucc*xca,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩ -
         c•⟨S2.e s0.castSucc*xa,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩ :=
         zSE (by change S2.e s0.castSucc*(xca-c•xa)=S2.e s0.castSucc*xca-c•(S2.e s0.castSucc*xa);rw [zmb,zSC])
       rw [hsp,zM3,zMs,zSZ] at h0;exact h0 },
   fun xb hxb => φ.2 _ (by
     rw [← vab k hk]
     change mk1 (S2.e s0.castSucc * _)∈S'.qc k
     rw [zMm,show mk1 (zCh (zQS xb.1))=xb.1 from zCS (zQS xb.1)]
     have:mk1 (S2.e s0.castSucc)*xb.1=xb.1:=by rw [hS'e];exact xb.2
     rwa [this])⟩
lemma qej {m:ℕ} {B:Type} [Ring B] [Algebra K B]
    (S2:Qb K B (m+1)) (I1:Ideal B) [I1.IsTwoSided]
    (S':Qb K (B⧸I1) m)
    (hS'e:∀ c:Fin m,zQA K I1 (S2.e c.castSucc)=S'.e c)
    (vad:S2.qc m=I1)
    (vab:∀ k ≤ m,(S'.qc k).comap (zQA K I1).toRingHom =
      S2.qc k)
    (s0:Fin m) {k:ℕ} (hk:k ≤ m) (φ : S2.Qd s0.castSucc k)
    (x:S2.Qn s0.castSucc) :
    (qeq S2 I1 S' hS'e vad vab s0 hk φ).1
      ⟨zQA K I1 x.1,by
        show S'.e s0*zQA K I1 x.1 = _;rw [← hS'e,← zMm,x.2]⟩ = φ.1 x:=by
  let mk1:B →ₐ[K] B⧸I1:=zQA K I1
  let y:=zCh (zQS (mk1 x.1))
  have hd:S2.e s0.castSucc*y-x.1∈S2.qc k :=
    S2.qau hk (vad.symm ▸ Ideal.Quotient.eq_zero_iff_mem.mp (by
      change mk1 (S2.e s0.castSucc*y-x.1)=0
      rw [zM3,zMm,
        show mk1 (zCh (zQS (mk1 x.1)))=(mk1 x.1) from zCS (zQS (mk1 x.1)),
        ← zMm,x.2,zsf]))
  have h0 := φ.2 ⟨S2.e s0.castSucc*y-x.1,by
    show _ * _ = _;rw [zmb,← zAs,S2.e_idem,x.2]⟩ hd
  have hsp:(⟨S2.e s0.castSucc*y-x.1,by
      show _ * _ = _;rw [zmb,← zAs,S2.e_idem,x.2]⟩:S2.Qn s0.castSucc) =
    ⟨S2.e s0.castSucc*y,by show _ * _ = _;rw [← zAs,S2.e_idem]⟩-x:=rfl
  rw [hsp,zM3,zSZ] at h0;exact h0
noncomputable def qfp {m:ℕ} {B:Type} [Ring B] [Algebra K B]
    (S2:Qb K B (m+1)) (I1:Ideal B) [I1.IsTwoSided]
    (S':Qb K (B⧸I1) m)
    (hS'e:∀ c:Fin m,zQA K I1 (S2.e c.castSucc)=S'.e c)
    (vad:S2.qc m=I1)
    (vab:∀ k ≤ m,(S'.qc k).comap (zQA K I1).toRingHom =
      S2.qc k)
    (j0 s0:Fin m) (vaf:j0.1+1 ≤ m)
    (vbw:(S'.qc j0.1).comap (zQA K I1).toRingHom=S2.qc j0.1)
    (αj:S2.Qs j0.castSucc ≃ₐ[K] S'.Qs j0)
    (hα_mk:∀ x:B,αj (S2.qa j0.castSucc x)=S'.qa j0 ((zQA K I1) x))
    (hleq:S2.q8 j0.castSucc s0.castSucc=S'.q8 j0 s0)
    (ψ : (S'.Qd s0 (j0.1+1) ⧸
      (S'.Qd s0 j0.1).comap (S'.Qd s0 (j0.1+1)).subtype) ≃ₗ[B⧸I1]
        (Fin (S'.q8 j0 s0) → S'.Ql j0)) :
 (S2.Qd s0.castSucc (j0.1+1) ⧸
      (S2.Qd s0.castSucc j0.1).comap (S2.Qd s0.castSucc (j0.1+1)).subtype) →ₗ[B]
      (Fin (S2.q8 j0.castSucc s0.castSucc) → S2.Ql j0.castSucc) :=
  let mk1:B →ₐ[K] B⧸I1:=zQA K I1
  let toI':∀ {k:ℕ},k ≤ m → S2.Qd s0.castSucc k → S'.Qd s0 k :=
    fun {_} hk φ => qeq S2 I1 S' hS'e vad vab s0 hk φ
  have va3:∀ {k:ℕ} (hk:k ≤ m) (φ : S2.Qd s0.castSucc k)
      (x:S2.Qn s0.castSucc),
      (toI' hk φ).1 ⟨mk1 x.1,by show S'.e s0*mk1 x.1 = _;rw [← hS'e,← zMm,x.2]⟩ =
        φ.1 x :=
    fun {_} hk φ x=>qej S2 I1 S' hS'e vad vab s0 hk φ x
  Submodule.liftQ _
    { toFun:=fun φ t =>
        let nb := ψ (Submodule.Quotient.mk (toI' vaf φ)) (finCongr hleq t)
        { toFun:=fun y=>nb ⟨αj y.1,by
            show S'.qa j0 (S'.e j0) * αj y.1 = αj y.1
            have hy2:=zCA αj y.2;rwa [zMm,hα_mk,hS'e] at hy2⟩
          map_add':=fun a b =>
            (zCA nb (zSE (zMa αj a.1 b.1))).trans (zMa nb _ _)
          map_smul':=fun c a =>
            (zCA nb (zSE (zMs αj c a.1))).trans (zMs nb c _) }
      map_add':=fun a b=>funext fun t=>zLE fun y=>by
        have h1:toI' vaf (a+b)=toI' vaf a+toI' vaf b :=
          zSE (zLE fun _ => rfl)
        change (ψ (Submodule.Quotient.mk (toI' vaf (a+b))) (finCongr hleq t)) _ =
          (ψ (Submodule.Quotient.mk (toI' vaf a)) (finCongr hleq t)) _ +
          (ψ (Submodule.Quotient.mk (toI' vaf b)) (finCongr hleq t)) _
        rw [h1,zSA,zMa];rfl
      map_smul':=fun r a=>funext fun t=>zLE fun y=>by
        have hsm:toI' vaf (r•a)=mk1 r•toI' vaf a :=
          zSE (zLE fun xb=>by
            obtain ⟨x,hx⟩:=zQS xb.1
            have hxbm:mk1 (S2.e s0.castSucc*x)∈S'.Qn s0:=by
              show S'.e s0*mk1 _ = mk1 _;rw [← hS'e,← zMm,← zAs,S2.e_idem]
            have hxb:xb=⟨mk1 (S2.e s0.castSucc*x),hxbm⟩:=zSE (by
              change xb.1=mk1 (S2.e s0.castSucc*x)
              rw [zMm,hS'e,show mk1 x=xb.1 from hx];exact xb.2.symm)
            rw [hxb]
            have h1:=va3 vaf (r•a) ⟨S2.e s0.castSucc*x,
              by show _ * _ = _;rw [← zAs,S2.e_idem]⟩
            have h2:=va3 vaf a ⟨S2.e s0.castSucc*x*r,
              by show _ * _ = _;rw [← zAs,← zAs,S2.e_idem]⟩
            exact h1.trans h2.symm)
        rw [hsm,zSS,zMs]
        exact zCA (ψ (Submodule.Quotient.mk (toI' vaf a)) (finCongr hleq t))
          (zSE (by
                           show αj y.1*S'.qa j0 (mk1 r) = αj (y.1 * _);rw [zMm,hα_mk];rfl)) }
    (fun φ hφ => funext fun t=>zLE fun y=>by
      let subI':ZSb (B⧸I1) (S'.Qd s0 (j0.1+1)) :=
        (S'.Qd s0 j0.1).comap (S'.Qd s0 (j0.1+1)).subtype
      have vai:toI' vaf φ ∈ subI':=fun xb hxb=>by
        refine hφ _ ?_
        show S2.e s0.castSucc * _ ∈ S2.qc j0.1;rw [← vbw]
        change mk1 (S2.e s0.castSucc * _)∈S'.qc j0.1
        rw [zMm,show mk1 (zCh (zQS xb.1))=xb.1
          from zCS (zQS xb.1)]
        have h1x:mk1 (S2.e s0.castSucc)*xb.1=xb.1:=by rw [hS'e];exact xb.2
        rwa [h1x]
      have h0:(Submodule.Quotient.mk (toI' vaf φ):S'.Qd s0 (j0.1+1)⧸subI')=0 :=
        (zS0 subI').mpr vai
      change (ψ (Submodule.Quotient.mk (toI' vaf φ)) (finCongr hleq t)) _ = 0;rw [h0,zMz];rfl)
lemma qdg {m:ℕ} {B:Type} [Ring B] [Algebra K B]
    [FiniteDimensional K B] (S2:Qb K B (m+1))
    (I1:Ideal B) [I1.IsTwoSided] (S':Qb K (B⧸I1) m)
    (hS'e:∀ c:Fin m,(zQA K I1) (S2.e c.castSucc)=S'.e c)
    (vad:S2.qc m=I1)
    (vab:∀ k ≤ m,(S'.qc k).comap (zQA K I1).toRingHom=S2.qc k)
    (j0 s0:Fin m) (vaf:j0.1+1 ≤ m)
    (vbw:(S'.qc j0.1).comap (zQA K I1).toRingHom=S2.qc j0.1)
    (αj:S2.Qs j0.castSucc ≃ₐ[K] S'.Qs j0)
    (hα_mk:∀ x:B,αj (S2.qa j0.castSucc x)=S'.qa j0 ((zQA K I1) x))
    (hleq:S2.q8 j0.castSucc s0.castSucc=S'.q8 j0 s0)
    (hIj:ZNe ((S'.Qd s0 (j0.1+1) ⧸
      (S'.Qd s0 j0.1).comap (S'.Qd s0 (j0.1+1)).subtype) ≃ₗ[B⧸I1]
        (Fin (S'.q8 j0 s0) → S'.Ql j0))) :
    ZNe ((S2.Qd s0.castSucc (j0.castSucc.1+1) ⧸
      (S2.Qd s0.castSucc j0.castSucc.1).comap
        (S2.Qd s0.castSucc (j0.castSucc.1+1)).subtype) ≃ₗ[B]
          (Fin (S2.q8 j0.castSucc s0.castSucc) → S2.Ql j0.castSucc)):=by
  let mk1:B →ₐ[K] B⧸I1:=zQA K I1
  obtain ⟨ψ⟩:=hIj
  let toI':∀ {k:ℕ},k ≤ m → S2.Qd s0.castSucc k → S'.Qd s0 k :=
    fun {_} hk φ => qeq S2 I1 S' hS'e vad vab s0 hk φ
  have va3:∀ {k:ℕ} (hk:k ≤ m) (φ : S2.Qd s0.castSucc k)
      (x:S2.Qn s0.castSucc),
      (toI' hk φ).1 ⟨mk1 x.1,by show S'.e s0*mk1 x.1 = _;rw [← hS'e,← zMm,x.2]⟩ =
        φ.1 x :=
    fun {_} hk φ x=>qej S2 I1 S' hS'e vad vab s0 hk φ x
  let Φi:=qfp S2 I1 S' hS'e vad vab j0 s0 vaf vbw αj hα_mk hleq ψ
  have hΦi_inj:Injective Φi:=fun a b h=>by
    let subI':ZSb (B⧸I1) (S'.Qd s0 (j0.1+1)) :=
      (S'.Qd s0 j0.1).comap (S'.Qd s0 (j0.1+1)).subtype
    rw [← zSZ] at h ⊢;rw [← zM3] at h
    obtain ⟨φ,hφab⟩:=zMS _ (a-b);rw [← hφab] at h ⊢
    have hψ0 : ψ (Submodule.Quotient.mk (toI' vaf φ))=0 :=
      funext fun t=>zLE fun z=>by
        have hz:S'.qa j0 (S'.e j0)*z.1=z.1:=z.2
        let yz:S2.Qw j0.castSucc:=⟨αj.symm z.1,by
          apply αj.injective;rw [zMm,hα_mk,αj.apply_symm_apply,hS'e];exact hz⟩
        have h1:(Φi (Submodule.mkQ _ φ) (finCongr hleq.symm t)) yz=0:=by rw [h];rfl
        have h2:(ψ (Submodule.Quotient.mk (toI' vaf φ))
            (finCongr hleq (finCongr hleq.symm t)))
            ⟨αj yz.1,by
                         show S'.qa j0 (S'.e j0) * αj yz.1 = αj yz.1
                         have hy2:=zCA αj yz.2;rwa [zMm,hα_mk,hS'e] at hy2⟩=0:=h1
        have ht:finCongr hleq (finCongr hleq.symm t)=t:=Fin.ext rfl
        have vev:(⟨αj yz.1,by
            show S'.qa j0 (S'.e j0) * αj yz.1 = αj yz.1
            have hy2:=zCA αj yz.2;rwa [zMm,hα_mk,hS'e] at hy2⟩:S'.Qw j0)=z :=
          zSE (αj.apply_symm_apply z.1)
        rw [ht,vev] at h2;exact h2
    have vai:toI' vaf φ ∈ subI' :=
      (zS0 subI').mp (ψ.injective (hψ0.trans (zMz ψ).symm))
    exact (zS0 _).mpr fun x hx =>
      (va3 vaf φ x).symm.trans
        (vai _ (by
                    change mk1 x.1∈S'.qc j0.1
                    change x.1∈(S'.qc j0.1).comap mk1.toRingHom;rwa [vbw]))
  have hΦi_surj:Surjective Φi:=fun g=>by
    let g':Fin (S'.q8 j0 s0) → S'.Ql j0:=fun t =>
      let nb:=g (finCongr hleq.symm t)
      { toFun:=fun z=>nb ⟨αj.symm z.1,by
          have hz:S'.qa j0 (S'.e j0)*z.1=z.1:=z.2
          apply αj.injective;rw [zMm,hα_mk,αj.apply_symm_apply,hS'e];exact hz⟩
        map_add':=fun a b =>
          (zCA nb (zSE (zMa αj.symm a.1 b.1))).trans (zMa nb _ _)
        map_smul':=fun c a =>
          (zCA nb (zSE (zMs αj.symm c a.1))).trans (zMs nb c _) }
    obtain ⟨ψ0,hψ0⟩:=zMS _ (ψ.symm g')
    have vcl:=vab (j0.1+1) vaf
    let φ : S2.Qd s0.castSucc (j0.1+1) :=
      ⟨{ toFun:=fun x => ψ0.1 ⟨mk1 x.1,by
           show S'.e s0*mk1 x.1=mk1 x.1;rw [← hS'e,← zMm,x.2]⟩
         map_add':=fun a b =>
           (zCA ψ0.1 (zSE (zMa mk1 a.1 b.1))).trans (zMa ψ0.1 _ _)
         map_smul':=fun c a =>
           (zCA ψ0.1 (zSE (zMs mk1 c a.1))).trans (zMs ψ0.1 _ _) },
       fun x hx => ψ0.2 _ (by
         change x.1∈(S'.qc (j0.1+1)).comap mk1.toRingHom;rwa [vcl])⟩
    have hto:toI' vaf φ = ψ0:=zSE (zLE fun xb=>by
      change ψ0.1 ⟨mk1 (S2.e s0.castSucc * _),_⟩ = ψ0.1 xb
      congr 1;apply zSE
      show mk1 (S2.e s0.castSucc * _)=xb.1
      rw [zMm,hS'e,show mk1 (zCh (zQS xb.1))=xb.1
        from zCS (zQS xb.1)]
      exact xb.2)
    refine ⟨Submodule.Quotient.mk φ,funext fun t=>zLE fun y => ?_⟩
    change (ψ (Submodule.Quotient.mk (toI' vaf φ)) (finCongr hleq t)) ⟨αj y.1,_⟩=g t y
    have hψ0':Submodule.Quotient.mk ψ0 = ψ.symm g':=hψ0;rw [hto,hψ0',ψ.apply_symm_apply]
    change g (finCongr hleq.symm (finCongr hleq t)) ⟨αj.symm (αj y.1),_⟩=g t y
    have ht:finCongr hleq.symm (finCongr hleq t)=t:=Fin.ext rfl
    rw [ht];exact zCA (g t) (zSE (αj.symm_apply_apply y.1))
  exact ⟨zLB Φi ⟨hΦi_inj,hΦi_surj⟩⟩
lemma qd7 {m:ℕ} {B:Type} [Ring B] [Algebra K B]
    [FiniteDimensional K B] (S2:Qb K B (m+1))
    (I1:Ideal B) [I1.IsTwoSided]
    (S':Qb K (B⧸I1) m)
    (hS'e:∀ c:Fin m,(zQA K I1) (S2.e c.castSucc)=S'.e c)
    (vad:S2.qc m=I1)
    (vab:∀ k ≤ m,(S'.qc k).comap (zQA K I1).toRingHom=S2.qc k)
    (vcs:S'.Qj) (j0:Fin m) :
    S2.qam j0.castSucc j0.castSucc=1 ∧
    (∀ i:Fin (m+1),ZNe ((S2.Qc i j0.castSucc.1 ⧸
      (S2.Qc i (j0.castSucc.1+1)).comap (S2.Qc i j0.castSucc.1).subtype) ≃ₗ[B]
        (Fin (S2.qam i j0.castSucc) → S2.Qq j0.castSucc))) ∧
    (∀ s:Fin (m+1),ZNe ((S2.Qd s (j0.castSucc.1+1) ⧸
      (S2.Qd s j0.castSucc.1).comap (S2.Qd s (j0.castSucc.1+1)).subtype) ≃ₗ[B]
        (Fin (S2.q8 j0.castSucc s) → S2.Ql j0.castSucc))):=by
  let mk1:B →ₐ[K] B⧸I1:=zQA K I1
  have vgj:∀ x:B,mk1 x=0↔x∈S2.qc m:=fun x =>
    Ideal.Quotient.eq_zero_iff_mem.trans (by rw [vad])
  have vaf:j0.1+1 ≤ m:=j0.2
  have vcl:=vab (j0.1+1) vaf
  have vbw:=vab j0.1 (by omega)
  let αj_hom:S2.Qs j0.castSucc →ₐ[K] S'.Qs j0 :=
    Ideal.Quotient.liftₐ (S2.qc (j0.1+1)) ((S'.qa j0).comp mk1)
      (fun x hx=>by
        show S'.qa j0 (mk1 x)=0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp (vcl.symm ▸ hx)))
  have hαj_bij:Bijective αj_hom:=⟨fun a b h=>by
    obtain ⟨x,rfl⟩:=zQS a
    obtain ⟨y,rfl⟩:=zQS b
    change S2.qa j0.castSucc x=S2.qa j0.castSucc y;rw [← zSZ,← zM3]
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    change x-y∈S2.qc (j0.1+1);rw [← vcl]
    have h' : αj_hom (S2.qa j0.castSucc x) = αj_hom (S2.qa j0.castSucc y):=h
    have vim : αj_hom (S2.qa j0.castSucc (x-y))=0:=by rw [zM3,zM3,h',zsf]
    change Ideal.Quotient.mk (S'.qc (j0.1+1)) (mk1 (x-y))=0 at vim
    show mk1 (x-y)∈S'.qc (j0.1+1);exact Ideal.Quotient.eq_zero_iff_mem.mp vim,
    fun z=>by
      obtain ⟨yb,rfl⟩:=zQS z
      obtain ⟨y,rfl⟩:=zQS yb;exact ⟨Ideal.Quotient.mk _ y,rfl⟩⟩
  let αj:S2.Qs j0.castSucc ≃ₐ[K] S'.Qs j0 :=
    AlgEquiv.ofBijective αj_hom hαj_bij
  have hα_mk:∀ x:B,αj (S2.qa j0.castSucc x)=S'.qa j0 (mk1 x):=fun _ => rfl
  have va8:∀ a b:Fin m,
      finrank K (S2.Qu j0.castSucc a.castSucc b.castSucc) =
        finrank K (S'.Qu j0 a b):=fun a b =>
    zLF
      { toFun:=fun x=>⟨αj x.1,
          by
             show S'.qa j0 (S'.e a) * αj x.1 = αj x.1
             have h:=zCA αj x.2.1;rw [zMm,hα_mk,hS'e] at h;exact h,
          by
             show αj x.1*S'.qa j0 (S'.e b) = αj x.1
             have h:=zCA αj x.2.2;rw [zMm,hα_mk,hS'e] at h;exact h⟩
        invFun := fun y => ⟨αj.symm y.1,
          by
             apply αj.injective;show αj (S2.qa j0.castSucc (S2.e a.castSucc) * αj.symm y.1) = αj (αj.symm y.1)
             rw [zMm,hα_mk,hS'e,αj.apply_symm_apply];exact y.2.1,
          by
             apply αj.injective;show αj (αj.symm y.1*S2.qa j0.castSucc (S2.e b.castSucc)) = αj (αj.symm y.1)
             rw [zMm,hα_mk,hS'e,αj.apply_symm_apply];exact y.2.2⟩
        map_add':=fun u v=>zSE (zMa αj u.1 v.1)
        map_smul':=fun c u=>zSE (zMs αj c u.1)
        left_inv:=fun x=>zSE (αj.symm_apply_apply x.1)
        right_inv:=fun y=>zSE (αj.apply_symm_apply y.1) }
  have vax:S2.qa j0.castSucc (S2.e (Fin.last m))=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨Fin.last m,1,1,vaf,by simp⟩)
  obtain ⟨hmjj,hPj,hIj⟩:=vcs j0
  refine ⟨(va8 j0 j0).trans hmjj,Fin.lastCases ?_ (fun i0 => ?_),
    Fin.lastCases ?_ (fun s0 => ?_)⟩
  ·
    have hm0:S2.qam (Fin.last m) j0.castSucc=0:=by
      have:ZSg (S2.Qu j0.castSucc j0.castSucc (Fin.last m)) :=
        ⟨fun a b=>zSE (by
          have ha:a.1=0:=by rw [← a.2.2,vax,zm0]
          have hb:b.1=0:=by rw [← b.2.2,vax,zm0]
          rw [ha,hb])⟩
      exact zFS
    have van:ZSg (S2.Qc (Fin.last m) j0.1 ⧸
        (S2.Qc (Fin.last m) (j0.1+1)).comap
          (S2.Qc (Fin.last m) j0.1).subtype):=⟨fun a b=>by
      have vap:∀ x:S2.Qc (Fin.last m) j0.1,x.1.1∈S2.qc (j0.1+1) :=
        fun x=>by
          rw [← x.1.2];exact Ideal.subset_span ⟨Fin.last m,x.1.1,1,vaf,by simp⟩
      obtain ⟨u,rfl⟩:=zMS _ a
      obtain ⟨v,rfl⟩:=zMS _ b
      have hu:(Submodule.Quotient.mk u:S2.Qc (Fin.last m) j0.1 ⧸
          (S2.Qc (Fin.last m) (j0.1+1)).comap (S2.Qc (Fin.last m) j0.1).subtype)=0 :=
        (zS0 _).mpr (vap u)
      have hv:(Submodule.Quotient.mk v:S2.Qc (Fin.last m) j0.1 ⧸
          (S2.Qc (Fin.last m) (j0.1+1)).comap (S2.Qc (Fin.last m) j0.1).subtype)=0 :=
        (zS0 _).mpr (vap v)
      exact hu.trans hv.symm⟩
    have:ZSg (Fin (S2.qam (Fin.last m) j0.castSucc) → S2.Qq j0.castSucc) :=
      ⟨fun f g=>funext fun t=>Fin.elim0 (hm0 ▸ t)⟩
    exact ⟨
           { toFun:=fun _ => 0,invFun:=fun _ => 0,
             map_add':=fun _ _ => (za0 0).symm,
             map_smul':=fun r _ => (zs0 r).symm,
             left_inv:=fun x => @Subsingleton.elim _ van 0 x,
             right_inv:=fun x=>zEl 0 x }⟩
  ·
    obtain ⟨ψ⟩:=hPj i0
    have vdw:S2.qam i0.castSucc j0.castSucc=S'.qam i0 j0:=va8 j0 i0
    let toQ':S2.Qc i0.castSucc j0.1 →
        (S'.Qc i0 j0.1⧸(S'.Qc i0 (j0.1+1)).comap (S'.Qc i0 j0.1).subtype) :=
      fun x=>Submodule.Quotient.mk
        ⟨⟨mk1 x.1.1,by show mk1 x.1.1*S'.e i0=mk1 x.1.1;rw [← hS'e,← zMm,x.1.2]⟩,
         show x.1.1∈(S'.qc j0.1).comap mk1.toRingHom by rw [vbw];exact x.2⟩
    let Φp:(S2.Qc i0.castSucc j0.1 ⧸
        (S2.Qc i0.castSucc (j0.1+1)).comap (S2.Qc i0.castSucc j0.1).subtype) →ₗ[B]
        (Fin (S2.qam i0.castSucc j0.castSucc) → S2.Qq j0.castSucc) :=
      Submodule.liftQ _
        { toFun:=fun x t =>
            let d := ψ (toQ' x) (finCongr vdw t)
            ⟨αj.symm d.1,by
              apply αj.injective;rw [zMm,αj.apply_symm_apply,hα_mk,hS'e];exact d.2⟩
          map_add':=fun a b=>funext fun t=>zSE (by
            have:toQ' (a+b)=toQ' a+toQ' b:=rfl
            rw [this,zMa];exact zMa αj.symm _ _)
          map_smul':=fun r a=>funext fun t=>zSE (by
            have:toQ' (r•a)=mk1 r•toQ' a:=rfl
            rw [this,zMs]
            change αj.symm (S'.qa j0 (mk1 r) * _)=S2.qa j0.castSucc r * αj.symm _
            apply αj.injective;rw [αj.apply_symm_apply,zMm,hα_mk,αj.apply_symm_apply]) }
        (fun x hx=>funext fun t=>zSE (by
          have h0:toQ' x=0:=(zS0 _).mpr
            (show x.1.1∈(S'.qc (j0.1+1)).comap mk1.toRingHom by rw [vcl];exact hx)
          change αj.symm (ψ (toQ' x) (finCongr vdw t)).1=0;rw [h0,zMz];exact zMz αj.symm))
    have hΦp_inj:Injective Φp:=fun a b h=>by
      rw [← zSZ] at h ⊢;rw [← zM3] at h
      obtain ⟨x,hx⟩:=zMS _ (a-b);rw [← hx] at h ⊢
      have hψ0 : ψ (toQ' x)=0:=funext fun t=>zSE (by
        have ht : αj (αj.symm (ψ (toQ' x) (finCongr vdw (finCongr vdw.symm t))).1) = αj 0 :=
          zCA (fun d => αj d.1) (zCf h (finCongr vdw.symm t))
        rw [αj.apply_symm_apply,zMz] at ht
        have hfc:finCongr vdw (finCongr vdw.symm t)=t:=Fin.ext rfl;rwa [hfc] at ht)
      have h0:toQ' x=0 := ψ.injective (hψ0.trans (zMz ψ).symm)
      have vek:=(zS0 _).mp h0
      have vai:x.1.1∈(S'.qc (j0.1+1)).comap mk1.toRingHom:=vek;rw [vcl] at vai
      exact (zS0 _).mpr vai
    have hΦp_surj:Surjective Φp:=fun g=>by
      let g':Fin (S'.qam i0 j0) → S'.Qq j0:=fun t =>
        let d:=g (finCongr vdw.symm t)
        ⟨αj d.1,by
                    show αj d.1*S'.qa j0 (S'.e j0) = αj d.1
                    have hd2:=zCA αj d.2;rwa [zMm,hα_mk,hS'e] at hd2⟩
      obtain ⟨u,hu⟩:=zMS _ (ψ.symm g')
      obtain ⟨y,hy⟩:=zQS u.1.1
      let x:S2.Qc i0.castSucc j0.1 :=
        ⟨⟨y*S2.e i0.castSucc,by show _ * _ = _;rw [zAs,S2.e_idem]⟩,by
          show y*S2.e i0.castSucc∈S2.qc j0.1;rw [← vbw]
          change mk1 (y*S2.e i0.castSucc)∈S'.qc j0.1
          rw [zMm,show mk1 y=u.1.1 from hy,hS'e,u.1.2];exact u.2⟩
      refine ⟨Submodule.Quotient.mk x,funext fun t=>zSE ?_⟩
      have htu:toQ' x = ψ.symm g':=by
        rw [← hu];refine zCA Submodule.Quotient.mk (zSE (zSE ?_))
        show mk1 (y*S2.e i0.castSucc)=u.1.1;rw [zMm,show mk1 y=u.1.1 from hy,hS'e];exact u.1.2
      change αj.symm (ψ (toQ' x) (finCongr vdw t)).1=(g t).1;rw [htu,ψ.apply_symm_apply]
      simp [g']
    exact ⟨zLB Φp ⟨hΦp_inj,hΦp_surj⟩⟩
  ·
    have hl0:S2.q8 j0.castSucc (Fin.last m)=0:=by
      have:ZSg (S2.Qu j0.castSucc (Fin.last m) j0.castSucc) :=
        ⟨fun a b=>zSE (by
          have ha:a.1=0:=by rw [← a.2.1,vax,z0m]
          have hb:b.1=0:=by rw [← b.2.1,vax,z0m]
          rw [ha,hb])⟩
      exact zFS
    have van:ZSg (S2.Qd (Fin.last m) (j0.1+1) ⧸
        (S2.Qd (Fin.last m) j0.1).comap
          (S2.Qd (Fin.last m) (j0.1+1)).subtype):=⟨fun a b=>by
      have vap:∀ φ : S2.Qd (Fin.last m) (j0.1+1),
          φ.1∈S2.Qd (Fin.last m) j0.1:=fun φ x _ =>
        φ.2 x (by rw [← x.2];exact Ideal.subset_span ⟨Fin.last m,1,x.1,vaf,by simp⟩)
      obtain ⟨u,rfl⟩:=zMS _ a
      obtain ⟨v,rfl⟩:=zMS _ b
      have hu:(Submodule.Quotient.mk u:S2.Qd (Fin.last m) (j0.1+1) ⧸
          (S2.Qd (Fin.last m) j0.1).comap (S2.Qd (Fin.last m) (j0.1+1)).subtype)=0 :=
        (zS0 _).mpr (vap u)
      have hv:(Submodule.Quotient.mk v:S2.Qd (Fin.last m) (j0.1+1) ⧸
          (S2.Qd (Fin.last m) j0.1).comap (S2.Qd (Fin.last m) (j0.1+1)).subtype)=0 :=
        (zS0 _).mpr (vap v)
      exact hu.trans hv.symm⟩
    have:ZSg (Fin (S2.q8 j0.castSucc (Fin.last m)) → S2.Ql j0.castSucc) :=
      ⟨fun f g=>funext fun t=>Fin.elim0 (hl0 ▸ t)⟩
    exact ⟨
           { toFun:=fun _ => 0,invFun:=fun _ => 0,
             map_add':=fun _ _ => (za0 0).symm,
             map_smul':=fun r _ => (zs0 r).symm,
             left_inv:=fun x => @Subsingleton.elim _ van 0 x,
             right_inv:=fun x=>zEl 0 x }⟩
  · exact qdg S2 I1 S' hS'e vad vab j0 s0 vaf vbw αj hα_mk (va8 s0 j0) (hIj s0)
lemma qcx :
    ∀ {m:ℕ} {B:Type} [Ring B] [Algebra K B] [FiniteDimensional K B]
      (S:Qb K B m),IsQuasiHereditary B →
      ∃ τ:Fin m ≃ Fin m,(S.reindex τ).Qj
  | 0, _, _, _, _, _, _ => ⟨Equiv.refl _, fun j => Fin.elim0 j⟩
  | m + 1, B, _, _, _, S, hqh => by
    cases hqh with
    | trivial _ => exact absurd (zEl (S.e 0) 0) (S.e_ne 0)
    | step _ I hne hher hquot =>
      obtain ⟨k0,hdiag0,_,hpi0,vfd⟩:=S.qdk I hne hher hquot
      classical
      let σ1:Fin (m+1) ≃ Fin (m+1):=Equiv.swap k0 (Fin.last m)
      let S1:Qb K B (m+1):=S.reindex σ1
      have vcb:S1.e (Fin.last m)=S.e k0:=by show S.e (Equiv.swap k0 (Fin.last m) (Fin.last m))=S.e k0;simp
      have vbi:S1.ql (Fin.last m)=S.ql k0:=by simp only [ql,vcb]
      have hqh1:IsQuasiHereditary (B⧸S1.ql (Fin.last m)) :=
        qp (Ideal.quotEquivOfEq vbi) vfd
      have:FiniteDimensional K (B⧸S1.ql (Fin.last m)) :=
        Module.Finite.of_surjective (zQA K _).toLinearMap
          zQS
      obtain ⟨τ0,hτ0⟩:=qcx S1.qga hqh1
      let σ2:Fin (m+1) ≃ Fin (m+1) :=
        { toFun:=Fin.lastCases (Fin.last m) (fun i=>(τ0 i).castSucc)
          invFun:=Fin.lastCases (Fin.last m) (fun i=>(τ0.symm i).castSucc)
          left_inv:=Fin.lastCases (by simp) (fun i=>by simp)
          right_inv:=Fin.lastCases (by simp) (fun i=>by simp) }
      let τ:Fin (m+1) ≃ Fin (m+1) := σ2.trans σ1
      let S2:Qb K B (m+1):=S.reindex τ
      have vig:S2=S1.reindex σ2:=rfl
      have vag:S2.e (Fin.last m)=S.e k0:=by show S1.e (σ2 (Fin.last m))=S.e k0;simp [σ2,vcb]
      have vbj:∀ i:Fin m,S2.e i.castSucc=S1.e (τ0 i).castSucc:=fun i=>by show S1.e (σ2 i.castSucc) = _;simp [σ2]
      let B':=B⧸S1.ql (Fin.last m)
      let S':Qb K B' m:=S1.qga.reindex τ0
      have vcs:S'.Qj:=hτ0
      have vad:S2.qc m=S.ql k0:=by
        refine le_antisymm (Submodule.span_le.mpr fun _ ⟨j,a,b,hj,hz⟩ => ?_)
          (Submodule.span_le.mpr fun _ ⟨⟨a,b⟩,hz⟩ =>
            hz ▸ Ideal.subset_span ⟨Fin.last m,a,b,le_refl m,by rw [vag]⟩)
        have hjl:j=Fin.last m:=Fin.ext (by have:=j.2;show j.1=m;omega)
        rw [hz,hjl,vag];exact S.qo k0 a b
      have va5:S2.qc (m+1) = ⊥ := S2.qdw
      let mk1:B →ₐ[K] B':=zQA K (S1.ql (Fin.last m))
      have vab:∀ k ≤ m,(S'.qc k).comap mk1.toRingHom=S2.qc k :=
        fun k hk=>by
          refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr fun _ ⟨j,a,b,hj,hz⟩ => ?_)
          · change mk1 x∈S'.qc k at hx
            have vai:∀ yb∈S'.qc k,∀ y:B,mk1 y=yb → y∈S2.qc k :=
              fun yb hyb=>Submodule.span_induction
                (fun _ ⟨j,ab,bb,hj,h⟩ y hy=>by
                  obtain ⟨a,rfl⟩:=zQS ab
                  obtain ⟨b,rfl⟩:=zQS bb
                  have vhx:y-a*S2.e j.castSucc*b∈S1.ql (Fin.last m) :=
                    Ideal.Quotient.eq_zero_iff_mem.mp (by
                      have hSe:S'.e j=mk1 (S2.e j.castSucc):=by change mk1 (S1.e (τ0 j).castSucc) = _;rw [vbj]
                      change mk1 _ = 0;rw [zM3,hy,h,hSe,zMm,zMm];exact zsf _)
                  have hd2:y-a*S2.e j.castSucc*b∈S2.qc k :=
                    S2.qau hk (vad.symm ▸ vbi ▸ vhx)
                  have ha2:a*S2.e j.castSucc*b∈S2.qc k :=
                    Ideal.subset_span ⟨j.castSucc,a,b,hj,rfl⟩
                  simpa using zAM _ hd2 ha2)
                (fun y hy=>S2.qau hk
                  (vad.symm ▸ vbi ▸ Ideal.Quotient.eq_zero_iff_mem.mp hy))
                (fun u v _ _ hu hv y hy=>by
                  obtain ⟨yu,rfl⟩:=zQS u
                  have h1:=hu yu rfl
                  have h2:=hv (y-yu) (by rw [zM3,hy];exact add_sub_cancel_left (mk1 yu) v)
                  simpa using zAM _ h1 h2)
                (fun r u _ hu y hy=>by
                  obtain ⟨rr,rfl⟩:=zQS r
                  obtain ⟨yu,rfl⟩:=zQS u
                  have h1:rr*yu∈S2.qc k:=zML _ rr (hu yu rfl)
                  have h2:y-rr*yu∈S2.qc k:=S2.qau hk
                    (vad.symm ▸ vbi ▸ Ideal.Quotient.eq_zero_iff_mem.mp (by
                      change mk1 _ = 0;rw [zM3,hy,zMm];exact zsf _))
                  simpa using zAM _ h2 h1) hyb
            exact vai (mk1 x) hx x rfl
          · subst hz
            show mk1 (a*S2.e j*b)∈S'.qc k
            by_cases hjl:j=Fin.last m
            · subst hjl
              have:mk1 (a*S2.e (Fin.last m)*b)=0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr (by
                  rw [vbi,vag];exact S.qo k0 a b)
              rw [this];exact Submodule.zero_mem _
            · let j0:Fin m:=⟨j.1,by have:=j.2;have:j.1≠m:=fun h=>hjl (Fin.ext h);omega⟩
              have vgq:j=j0.castSucc:=rfl;rw [vgq,zMm,zMm]
              have hSe:mk1 (S2.e j0.castSucc)=S'.e j0:=by rw [vbj];rfl
              rw [hSe];exact Ideal.subset_span ⟨j0,mk1 a,mk1 b,hj,rfl⟩
      let qB:B ≃ₐ[K] S2.Qs (Fin.last m):=S2.qfk (Fin.last m) va5
      have vbb:∀ x:B,qB.symm (S2.qa (Fin.last m) x)=x:=fun x=>qB.symm_apply_apply x
      have vdv:∀ s:Fin (m+1),
          ZNe ((S2.Qd s (m+1) ⧸
            (S2.Qd s m).comap (S2.Qd s (m+1)).subtype) ≃ₗ[B]
            (Fin (S2.q8 (Fin.last m) s) → S2.Ql (Fin.last m))):=by
        have vdg:∀ x:B,qB.symm (S2.qa (Fin.last m) x)=x:=qB.symm_apply_apply
        intro s
        let bs:=Module.finBasis K (S.Qe (τ s) k0)
        have vdr:S2.e s=S.e (τ s):=rfl
        have vbm:S2.q8 (Fin.last m) s=finrank K (S.Qe (τ s) k0) :=
          zLF
            { toFun:=fun x=>⟨qB.symm x.1,by
                have h1:=zCA qB.symm x.2.1;rwa [zMm,vbb] at h1,by
                have h2:=zCA qB.symm x.2.2;rwa [zMm,vbb,vag] at h2⟩
              invFun := fun y => ⟨qB y.1, by
                show qB (S2.e s)*qB y.1=qB y.1;rw [← zMm,vdr,y.2.1],by
                show qB y.1*qB (S2.e (Fin.last m))=qB y.1;rw [← zMm,vag,y.2.2]⟩
              map_add':=fun a b=>zSE (zMa qB.symm a.1 b.1)
              map_smul':=fun c a=>zSE (zMs qB.symm c a.1)
              left_inv:=fun x=>zSE (qB.apply_symm_apply x.1)
              right_inv:=fun y=>zSE (qB.symm_apply_apply y.1) }
        let bs':Basis (Fin (S2.q8 (Fin.last m) s)) K (S.Qe (τ s) k0) :=
          bs.reindex (finCongr vbm.symm)
        let Φ : S2.Qd s (m+1) →ₗ[B] (Fin (S2.q8 (Fin.last m) s) → S2.Ql (Fin.last m)) :=
          S2.qgi (Fin.last m) s qB vdg (S2.q8 (Fin.last m) s)
            (fun t=>(bs' t).1) (fun t=>by rw [vdr];exact (bs' t).2.1)
        let μR:(Fin (S2.q8 (Fin.last m) s) → S2.Qw (Fin.last m)) →ₗ[K] S2.Qn s :=
          { toFun:=fun g=>⟨∑ t,(bs' t).1*qB.symm (g t).1,
              zUM (S2.Qn s) fun t _=>by show S2.e s * _ = _;rw [← zAs,vdr,(bs' t).2.1]⟩
            map_add':=fun a b=>zSE (by simp [map_add,mul_add,Finset.sum_add_distrib])
            map_smul':=fun c a=>zSE (by change (∑ t,(bs' t).1*qB.symm (c•(a t).1))=c•∑ t,(bs' t).1*qB.symm (a t).1;simp_rw [zMs,zSC,zSs]) }
        have hμR_rng:LinearMap.range μR =
            { x:S2.Qn s | x.1∈S2.qc m }:=by
          ext x;refine ⟨fun ⟨g,hg⟩ => ?_,fun hx => ?_⟩
          · rw [← hg,vad]
            show ∑ t,(bs' t).1*qB.symm (g t).1∈S.ql k0
            exact zUM (S.ql k0) fun t _=>by rw [← (bs' t).2.2];exact S.qo k0 (bs' t).1 _
          · rw [vad] at hx
            have vh2:∀ z∈S.ql k0,∀ r:B,∃ g,(μR g).1=S.e (τ s)*(r*z) :=
              fun z hz=>Submodule.span_induction
                (fun _ ⟨⟨a,b⟩,h⟩ r=>by
                  subst h
                  let p:S.Qe (τ s) k0:=⟨S.e (τ s)*(r*a)*S.e k0,
                    by rw [← zAs,← zAs,S.e_idem],
                    by rw [zAs (S.e (τ s)*(r*a)),S.e_idem]⟩
                  refine ⟨fun t=>⟨bs'.repr p t•qB (S.e k0*b),by
                    show qB (S2.e (Fin.last m)) * _ = _;rw [zSC,← zMm,vag,← zAs,S.e_idem]⟩,?_⟩
                  have vhj:(∑ t,(bs' t).1*qB.symm (bs'.repr p t•qB (S.e k0*b))) =
                      (∑ t,bs'.repr p t•bs' t).1*(S.e k0*b):=by
                    rw [AddSubmonoidClass.coe_finsetSum,zFs]
                    exact zFC rfl fun t _=>by rw [zMs,qB.symm_apply_apply,zSC,← zMA];rfl
                  change (∑ t,(bs' t).1*qB.symm (bs'.repr p t•qB (S.e k0*b)))=S.e (τ s)*(r*(a*S.e k0*b))
                  rw [vhj,bs'.sum_repr]
                  show (S.e (τ s)*(r*a)*S.e k0)*(S.e k0*b) = _
                  simp [mul_assoc,← mul_assoc (S.e k0),S.e_idem])
                (fun _ => ⟨0,by simp [μR]⟩)
                (fun a b _ _ ha hb r=>by
                  obtain ⟨ga,hga⟩:=ha r;obtain ⟨gb,hgb⟩:=hb r
                  exact ⟨ga+gb,(zCA Subtype.val (zMa μR ga gb)).trans
                    (by change (μR ga).1+(μR gb).1 = _;rw [hga,hgb,← zma,← zma])⟩)
                (fun r' a _ ha r=>by obtain ⟨ga,hga⟩:=ha (r*r');exact ⟨ga,by rwa [zAs] at hga⟩) hz
            obtain ⟨g,hg⟩:=vh2 x.1 hx 1;rw [z1m,← vdr,x.2] at hg
            exact ⟨g,zSE hg⟩
        have hμR_inj:Injective μR:=by
          have vdk:finrank K
              (Fin (S2.q8 (Fin.last m) s) → S2.Qw (Fin.last m)) =
              S2.q8 (Fin.last m) s*finrank K (S.Qn k0):=by
            rw [Module.finrank_pi_fintype,zSc,zCU,zCF,
              zEM]
            congr 1
            exact zLF
              { toFun:=fun y=>⟨qB.symm y.1,by
                  have:=zCA qB.symm y.2;rwa [zMm,vbb,vag] at this⟩
                invFun:=fun z=>⟨qB z.1,by
                  show qB (S2.e (Fin.last m))*qB z.1=qB z.1;rw [← zMm,vag,z.2]⟩
                map_add':=fun a b=>zSE (zMa qB.symm a.1 b.1)
                map_smul':=fun c a=>zSE (zMs qB.symm c a.1)
                left_inv:=fun y=>zSE (qB.apply_symm_apply y.1)
                right_inv:=fun z=>zSE (qB.symm_apply_apply z.1) }
          have vdi:finrank K (LinearMap.range μR) =
              S2.q8 (Fin.last m) s*finrank K (S.Qn k0):=by
            let Mi:Fin (m+1) → ZSb K B:=fun i =>
              { carrier:={ y | S.e (τ s)*y=y∧y*S.e i=y∧y∈S.ql k0 }
                add_mem':=fun {a b} ha hb=>⟨by rw [zma,ha.1,hb.1],
                  by rw [zam,ha.2.1,hb.2.1],zAM _ ha.2.2 hb.2.2⟩
                zero_mem':=⟨zm0 _,z0m _,Submodule.zero_mem _⟩
                smul_mem':=fun c {a} ha=>⟨by rw [zSC,ha.1],
                  by rw [zMA,ha.2.1],by rw [zAS];exact zML _ _ ha.2.2⟩ }
            let eqP:LinearMap.range μR ≃ₗ[K] (∀ i:Fin (m+1),Mi i) :=
              { toFun:=fun x i=>⟨x.1.1*S.e i,
                  by rw [← zAs,← vdr,x.1.2],
                  by rw [zAs,S.e_idem],
                  zMR _ _ (vad ▸ (Set.ext_iff.mp hμR_rng x.1).mp x.2)⟩
                invFun:=fun g=>⟨⟨∑ i,(g i).1,
                  by
                     show S2.e s * _ = _;rw [vdr,zFm];exact zFC rfl fun i _ => (g i).2.1⟩,
                  (Set.ext_iff.mp hμR_rng _).mpr (by
                    show (∑ i,(g i).1)∈S2.qc m;rw [vad];exact zUM _ fun i _ => (g i).2.2.2)⟩
                map_add':=fun a b=>funext fun i=>zSE (zam a.1.1 b.1.1 _)
                map_smul':=fun c a=>funext fun i=>zSE (zMA c a.1.1 _)
                left_inv:=fun x=>zSE (zSE (by
                  show (∑ i,x.1.1*S.e i)=x.1.1;rw [← zFm,S.sum_e,zm1]))
                right_inv:=fun g=>funext fun i=>zSE (by
                  show (∑ i',(g i').1)*S.e i=(g i).1;rw [zFs,zF1 i]
                  · exact (g i).2.2.1
                  · intro i' _ hne;rw [← (g i').2.2.1,zAs,S.e_orth hne,zm0]
                  · intro h;exact absurd (zMU i) h) }
            have hMi:∀ i:Fin (m+1),finrank K (Mi i) =
                finrank K (S.Qe k0 i)*finrank K (S.Qe (τ s) k0):=fun i=>by
              obtain ⟨ψi⟩:=hpi0 i
              have h1:finrank K (Mi i) =
                  S.mult (τ s) ↥(Submodule.comap (S.Qh i).subtype (S.ql k0)):=by
                let _ : Module K ↥(Submodule.comap (S.Qh i).subtype (S.ql k0)) :=
                  Module.compHom _ (algebraMap K B)
                exact zLF
                  { toFun:=fun y=>⟨⟨⟨y.1,y.2.2.1⟩,y.2.2.2⟩,
                      zSE (zSE (by show S.e (τ s)*y.1=y.1;exact y.2.1))⟩
                    invFun:=fun z=>⟨z.1.1.1,zCA (fun w=>w.1.1) z.2,z.1.1.2,z.1.2⟩
                    map_add':=fun _ _ => rfl
                    map_smul':=fun c y=>zSE (zSE (zSE (zAS c y.1)))
                    left_inv:=fun _ => rfl
                    right_inv:=fun _ => rfl }
              rw [h1,S.qb1 ψi,S.qf3 _ (fun _ => S.q7 k0),S.qfe,
                zSc,zCU,zCF,zEM]
            have hR0:finrank K (S.Qn k0)=∑ i:Fin (m+1),finrank K (S.Qe k0 i):=by
              have h1:=zLF
                ({ toFun:=fun x (i:Fin (m+1))=>⟨x.1*S.e i,
                     by rw [← zAs,x.2],by rw [zAs,S.e_idem]⟩
                   invFun:=fun g=>⟨∑ i,(g i).1,by
                     show S.e k0 * _ = _;rw [zFm];exact zFC rfl fun i _ => (g i).2.1⟩
                   map_add':=fun a b=>funext fun i=>zSE (zam a.1 b.1 _)
                   map_smul':=fun c a=>funext fun i=>zSE (zMA c a.1 _)
                   left_inv:=fun x=>zSE (by
                     show (∑ i,x.1*S.e i)=x.1;rw [← zFm,S.sum_e,zm1])
                   right_inv:=fun g=>funext fun i=>zSE (by
                     show (∑ i',(g i').1)*S.e i=(g i).1;rw [zFs,zF1 i]
                     · exact (g i).2.2
                     · intro i' _ hne;rw [← (g i').2.2,zAs,S.e_orth hne,zm0]
                     · intro h;exact absurd (zMU i) h) } :
                  S.Qn k0 ≃ₗ[K] ∀ i:Fin (m+1),S.Qe k0 i)
              rw [h1,Module.finrank_pi_fintype]
            rw [zLF eqP,Module.finrank_pi_fintype];simp_rw [hMi];rw [← zFs,← hR0,← vbm,zmc]
          have hrk:=zRK μR;rw [vdk,vdi] at hrk
          have hk0':finrank K (LinearMap.ker μR)=0:=by omega
          have:ZSg (LinearMap.ker μR):=Module.finrank_zero_iff.mp hk0'
          exact LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz =>
            zCA Subtype.val (zEl (⟨z,hz⟩:LinearMap.ker μR) 0))
        have hΦ_surj:Surjective Φ:=fun ψ=>by
          obtain ⟨ret,hret⟩ := μR.exists_leftInverse_of_injective
            (LinearMap.ker_eq_bot.mpr hμR_inj)
          let lam0:(Fin (S2.q8 (Fin.last m) s) → S2.Qw (Fin.last m)) →ₗ[K] K :=
            { toFun:=fun g=>∑ t,ψ t (g t)
              map_add':=fun a b=>by simp [Finset.sum_add_distrib]
              map_smul':=fun c a=>by simp [Finset.mul_sum] }
          refine ⟨⟨lam0.comp ret,fun x hx=>by
            rw [va5] at hx;rw [show x=0 from zSE ((zMb B).mp hx),
              zMz]⟩,funext fun t=>zLE fun y => ?_⟩
          let g:Fin (S2.q8 (Fin.last m) s) → S2.Qw (Fin.last m):=Pi.single t y
          have hμg : μR g=⟨(bs' t).1*qB.symm y.1,by
              show S2.e s * _ = _;rw [← zAs,vdr,(bs' t).2.1]⟩:=zSE (by
            change (∑ t',(bs' t').1*qB.symm (g t').1) = _;rw [zF1 t]
            · simp [g]
            · intro t' _ ht't;simp [g,Pi.single_eq_of_ne ht't]
            · intro h;exact absurd (zMU t) h)
          refine (zCA (fun z=>lam0 (ret z)) hμg.symm).trans ?_
          rw [show ret (μR g)=g from zCA (fun k=>k g) hret]
          change (∑ t',ψ t' (g t')) = ψ t y
          rw [zF1 t (fun t' _ ht'=>by simp [g,Pi.single_eq_of_ne ht'])
            (fun h=>absurd (zMU t) h)]
          exact zCA (ψ t) (by simp only [g,zP1])
        have hΦ_ker:LinearMap.ker Φ = (S2.Qd s m).comap (S2.Qd s (m+1)).subtype:=by
          ext φ;refine ⟨fun hφ x hx => ?_,fun hφ => funext fun t=>zLE fun y =>
            hφ ⟨(bs' t).1*qB.symm y.1,by show S2.e s * _ = _;rw [← zAs,vdr,(bs' t).2.1]⟩
              (by show (bs' t).1*qB.symm y.1∈S2.qc m;rw [vad,← (bs' t).2.2];exact S.qo k0 _ _)⟩
          obtain ⟨g,hg⟩:=(Set.ext_iff.mp hμR_rng x).mpr (by exact hx);rw [← hg]
          let term:Fin (S2.q8 (Fin.last m) s) → S2.Qn s:=fun t =>
            ⟨(bs' t).1*qB.symm (g t).1,by show S2.e s * _ = _;rw [← zAs,vdr,(bs' t).2.1]⟩
          have hμsum : μR g=∑ t,term t :=
            zSE (AddSubmonoidClass.coe_finsetSum term univ).symm
          change φ.1 (μR g)=0;rw [hμsum];rw [map_sum]
          exact zFZ fun t _ => zCA (fun l=>l (g t)) (zCf hφ t)
        exact ⟨(Submodule.quotEquivOfEq _ _ hΦ_ker.symm).trans (Φ.quotKerEquivOfSurjective hΦ_surj)⟩
      refine ⟨τ,Fin.lastCases ?_ fun j0 => ?_⟩
      ·
        refine ⟨?_,fun i => ?_,vdv⟩
        ·
          let eq1:K ≃ₗ[K] S2.Qu (Fin.last m) (Fin.last m) (Fin.last m) :=
            { toFun:=fun c=>⟨qB (algebraMap K B c*S.e k0),
                by
                   show qB (S2.e (Fin.last m)) * _ = _;rw [← zMm,vag,← zAs,← zAC,zAs,S.e_idem],
                by
                   show _ * qB (S2.e (Fin.last m)) = _;rw [← zMm,vag,zAs,S.e_idem]⟩
              invFun:=fun x=>S.coord k0 (qB.symm x.1)
              map_add':=fun a b=>zSE (by show qB (algebraMap K B (a+b)*S.e k0)=qB _ + qB _;rw [zMa,zam,zMa])
              map_smul':=fun c a=>zSE (by
                show qB (algebraMap K B (c*a)*S.e k0)=c•qB (algebraMap K B a*S.e k0)
                rw [← zMs,zAS,← zAs,← zMm])
              left_inv:=fun c=>by
                classical
                show S.coord k0 (qB.symm (qB (algebraMap K B c*S.e k0)))=c
                rw [qB.symm_apply_apply,zMm,zHC,Algebra.algebraMap_self,RingHom.id_apply,S.qaj,if_pos rfl,zm1]
              right_inv:=fun x=>zSE (by
                apply qB.symm.injective;rw [qB.symm_apply_apply,← hdiag0 (qB.symm x.1)]
                have h1:=zCA qB.symm x.2.1;rw [zMm,vbb,vag] at h1
                have h2:=zCA qB.symm x.2.2;rw [zMm,vbb,vag] at h2;rw [zAs,h2,h1]) }
          rw [qam,← zLF eq1,Module.finrank_self]
        ·
          obtain ⟨ψi⟩:=hpi0 (τ i)
          have vfk:finrank K (S.Qe k0 (τ i))=S2.qam i (Fin.last m) :=
            zLF
              { toFun:=fun y=>⟨qB y.1,
                  by show qB (S2.e (Fin.last m))*qB y.1 = _;rw [← zMm,vag,y.2.1],
                  by show qB y.1*qB (S2.e i)=qB y.1;rw [← zMm];exact zCA qB y.2.2⟩
                invFun:=fun x=>⟨qB.symm x.1,
                  by have:=zCA qB.symm x.2.1;rwa [zMm,vbb,vag] at this,
                  by have:=zCA qB.symm x.2.2;rwa [zMm,vbb] at this⟩
                map_add':=fun a b=>zSE (zMa qB a.1 b.1)
                map_smul':=fun c a=>zSE (zMs qB c a.1)
                left_inv:=fun y=>zSE (qB.symm_apply_apply y.1)
                right_inv:=fun x=>zSE (qB.apply_symm_apply x.1) }
          let eqD:S.Qh k0 ≃ₗ[B] S2.Qq (Fin.last m) :=
            { toFun:=fun x=>⟨qB x.1,by show qB x.1*qB _ = _;rw [← zMm,vag,x.2]⟩
              invFun := fun y => ⟨qB.symm y.1, by
                show qB.symm y.1*S.e k0=qB.symm y.1
                have hy2:qB.symm (y.1*qB (S2.e (Fin.last m)))=qB.symm y.1:=zCA qB.symm y.2
                rw [zMm,qB.symm_apply_apply] at hy2;exact vag ▸ hy2⟩
              map_add':=fun a b=>zSE (zMa qB a.1 b.1)
              map_smul':=fun r a=>zSE (zMm qB r a.1)
              left_inv:=fun x=>zSE (qB.symm_apply_apply x.1)
              right_inv:=fun y=>zSE (qB.apply_symm_apply y.1) }
          have vbd:(S2.Qc i (m+1)).comap (S2.Qc i m).subtype = ⊥ :=
            eq_bot_iff.mpr fun x hx=>zSE (zSE
              ((zMb B).mp (va5 ▸ hx)))
          let eqQ:(S2.Qc i m⧸(S2.Qc i (m+1)).comap (S2.Qc i m).subtype) ≃ₗ[B]
              ↥(Submodule.comap (S.Qh (τ i)).subtype (S.ql k0)) :=
            { toFun:=fun q =>
                let z:=((Submodule.quotEquivOfEq _ _ vbd).trans
                  (Submodule.quotEquivOfEqBot _ rfl)) q
                ⟨z.1,vad ▸ z.2⟩
              invFun:=fun z=>Submodule.Quotient.mk ⟨z.1,by show z.1.1∈S2.qc m;rw [vad];exact z.2⟩
              map_add':=fun a b=>by
                obtain ⟨u,rfl⟩:=zMS _ a
                obtain ⟨v,rfl⟩:=zMS _ b;rfl
              map_smul':=fun r a=>by obtain ⟨u,rfl⟩:=zMS _ a;rfl
              left_inv:=fun q=>by obtain ⟨u,rfl⟩:=zMS _ q;rfl
              right_inv:=fun _ => rfl }
          exact ⟨(eqQ.trans ψi).trans
            { toFun:=fun g t=>eqD (g (finCongr vfk.symm t))
              invFun:=fun g t=>eqD.symm (g (finCongr vfk t))
              map_add':=fun a b=>funext fun t=>zMa eqD _ _
              map_smul':=fun r a=>funext fun t=>zMs eqD r _
              left_inv:=fun g=>funext fun t=>by simp
              right_inv:=fun g=>funext fun t=>by simp }⟩
      · exact qd7 S2 (S1.ql (Fin.last m))
          S' (fun c=>zCA mk1 (vbj c)) (vad.trans vbi.symm) vab vcs j0
end Qb
namespace Qb
variable {K A:Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n:ℕ}
variable (S:Qb K A n)
lemma qar (j:Fin n):S.Qi (S.Qq j):=by
  let _ : Module K (S.Qq j):=Module.compHom (S.Qq j) (algebraMap K A)
  have:FiniteDimensional K (S.Qs j) :=
    Module.Finite.of_surjective (S.qa j).toLinearMap zQS
  exact FiniteDimensional.of_injective
    (
     { toFun:=Subtype.val,map_add':=fun _ _ => rfl,
       map_smul':=fun c x=>by
         show S.qa j (algebraMap K A c)*x.1=c•x.1;rw [zHC,zAS] }:S.Qq j →ₗ[K] S.Qs j)
    zVI
lemma qj (j:Fin n):S.Qi (S.Ql j):=by
  have:FiniteDimensional K (S.Qs j) :=
    Module.Finite.of_surjective (S.qa j).toLinearMap zQS
  let m0:Module K (S.Qw j →ₗ[K] K):=LinearMap.module
  let m1:Module K (S.Qw j →ₗ[K] K):=Module.compHom (S.Ql j) (algebraMap K A)
  have hfd : @Module.Finite K (S.Qw j →ₗ[K] K) _ _ m0:=Module.Finite.linearMap K K (S.Qw j) K
  have heq:m1=m0:=Module.ext' m1 m0 fun c (φ : S.Ql j)=>zLE fun x=>by
    have hx:S.qfw j x (algebraMap K A c)=c•x :=
      zSE (by show x.1 * _ = c•x.1;rw [zHC,← zAC,zAS])
    exact (zCA (fun y => φ y) hx).trans (by rw [zMs];rfl)
  change @Module.Finite K (S.Qw j →ₗ[K] K) _ _ m1;rwa [heq]
lemma qb7 (j s:Fin n):S.mult s (S.Qq j)=S.q8 j s:=by
  let _ : Module K (S.Qq j):=Module.compHom (S.Qq j) (algebraMap K A)
  have:FiniteDimensional K (S.Qs j) :=
    Module.Finite.of_surjective (S.qa j).toLinearMap zQS
  exact zLF
    { toFun:=fun x=>⟨x.1.1,zCA Subtype.val x.2,x.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, zSE y.2.1⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun c x=>zSE (by
        show S.qa j (algebraMap K A c)*x.1.1=c•x.1.1;rw [zHC,zAS])
      left_inv:=fun _ => rfl,right_inv:=fun _ => rfl }
lemma qc7 (j i:Fin n):S.mult i (S.Ql j)=S.qam i j:=by
  let _ : Module K (S.Ql j):=Module.compHom (S.Ql j) (algebraMap K A)
  have:FiniteDimensional K (S.Qs j) :=
    Module.Finite.of_surjective (S.qa j).toLinearMap zQS
  let eqv:S.Qo i (S.Ql j) ≃ₗ[K] (S.Qu j j i →ₗ[K] K) :=
    { toFun:=fun φ =>
        { toFun:=fun x => φ.1 ⟨x.1,x.2.1⟩
          map_add':=fun a b=>zMa φ.1 ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩
          map_smul':=fun c a=>zMs φ.1 c ⟨a.1,a.2.1⟩ }
      invFun:=fun ψ =>
        ⟨{ toFun:=fun x => ψ ⟨x.1*S.qa j (S.e i),
             by rw [← zAs,x.2],by rw [zAs,← zMm,S.e_idem]⟩
           map_add':=fun a b=>by rw [← zMa];exact zCA ψ (zSE (zam a.1 b.1 _))
           map_smul':=fun c a=>by rw [← zMs];exact zCA ψ (zSE (zMA c a.1 _)) },
         zLE fun x=>zCA ψ (zSE (by show x.1*S.qa j (S.e i)*S.qa j (S.e i)=x.1*S.qa j (S.e i);rw [zAs,← zMm,S.e_idem]))⟩
      map_add':=fun _ _ => zLE fun _ => rfl
      map_smul':=fun c φ => zLE fun x=>by
        show φ.1 ⟨x.1*S.qa j (algebraMap K A c),_⟩=c * φ.1 ⟨x.1,x.2.1⟩
        have:(⟨x.1*S.qa j (algebraMap K A c),
            by show _ * _ = _;rw [← zAs,x.2.1]⟩:S.Qw j)=c•⟨x.1,x.2.1⟩ :=
          zSE (by
                          show x.1 * _ = c•x.1;rw [zHC,← zAC,zAS])
        rw [this,zMs];rfl
      left_inv:=fun φ => zSE (zLE fun x=>zCA (fun k=>k x) φ.2)
      right_inv:=fun ψ => zLE fun x=>zCA ψ (zSE x.2.2) }
  exact (zLF eqv).trans Subspace.dual_finrank_eq
omit [FiniteDimensional K A] in
lemma qdq (j:Fin n):S.q8 j j=S.qam j j:=rfl
lemma qbg {i j:Fin n} (h:j.1 < i.1):S.qam i j=0:=by
  have:FiniteDimensional K (S.Qs j) :=
    Module.Finite.of_surjective (S.qa j).toLinearMap zQS
  have hz:S.qa j (S.e i)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,1,1,by omega,by simp⟩)
  have:ZSg (S.Qu j j i):=⟨fun a b=>zSE (by
    rw [← a.2.2,← b.2.2,hz,zm0,zm0])⟩
  exact zFS
lemma qc5 {j s:Fin n} (h:j.1 < s.1):S.q8 j s=0:=by
  have:FiniteDimensional K (S.Qs j) :=
    Module.Finite.of_surjective (S.qa j).toLinearMap zQS
  have hz:S.qa j (S.e s)=0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s,1,1,by omega,by simp⟩)
  have:ZSg (S.Qu j s j):=⟨fun a b=>zSE (by
    rw [← a.2.1,← b.2.1,hz,z0m,z0m])⟩
  exact zFS
omit [FiniteDimensional K A] in
lemma qei {i:Fin n} {k:ℕ} (h:k ≤ i.1):S.Qc i k = ⊤ :=
  eq_top_iff.mpr fun x _=>by show x.1∈S.qc k;rw [← x.2];exact Ideal.subset_span ⟨i,x.1,1,h,by simp⟩
omit [FiniteDimensional K A] in
lemma qbr (i:Fin n):S.Qc i n = ⊥ :=
  eq_bot_iff.mpr fun _ hx=>zSE ((zMb A).mp (S.qdw ▸ hx))
omit [FiniteDimensional K A] in
lemma qdl (s:Fin n):S.Qd s n = ⊤ :=
  eq_top_iff.mpr fun φ _ x hx=>by rw [show x=0 from zSE ((zMb A).mp (S.qdw ▸ hx)),zMz]
def qcv (j:Fin n):S.Qh j →ₗ[A] S.Qq j where
  toFun x:=⟨S.qa j x.1,by show S.qa j x.1 * _ = _;rw [← zMm,x.2]⟩
  map_add' a b:=zSE (zMa (S.qa j) a.1 b.1)
  map_smul' r a:=zSE (zMm (S.qa j) r a.1)
omit [FiniteDimensional K A] in
lemma qci (j:Fin n):Surjective (S.qcv j):=fun y=>by
  obtain ⟨x,hx⟩:=zQS y.1
  exact ⟨⟨x*S.e j,by show _ * _ = _;rw [zAs,S.e_idem]⟩,
    zSE (by show S.qa j (x*S.e j)=y.1;rw [zMm,show S.qa j x=y.1 from hx,y.2])⟩
omit [FiniteDimensional K A] in
lemma qco (j:Fin n):LinearMap.ker (S.qcv j)=S.Qc j (j.1+1):=by
  ext x;exact ⟨fun h=>Ideal.Quotient.eq_zero_iff_mem.mp (zCA Subtype.val h),
    fun h=>zSE (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩
noncomputable def qb2 (j:Fin n):S.Qs j →ₐ[K] K :=
  Ideal.Quotient.liftₐ (S.qc (j.1+1)) (S.coord j) fun x hx =>
    Submodule.span_induction
      (fun _ ⟨k,a,b,hk,h⟩=>by
        classical
        rw [h,zMm,zMm,S.qaj,if_neg (by intro hkj;subst hkj;omega),zm0,z0m])
      (zMz _) (fun _ _ _ _ ha hb=>by rw [zMa,ha,hb,za0])
      (fun a _ _ hb=>by rw [zEM,zMm,hb,zm0]) hx
noncomputable def qdc (j:Fin n):S.Qq j →ₗ[A] S.Qf j where
  toFun y:=⟨S.qb2 j y.1⟩
  map_add' a b:=zCA Qf.mk (zMa (S.qb2 j) a.1 b.1)
  map_smul' r a:=zCA Qf.mk (zMm (S.qb2 j) (S.qa j r) a.1)
lemma qc6 (j:Fin n):Surjective (S.qdc j):=fun ⟨c⟩=>by
  classical
  refine ⟨⟨S.qa j (algebraMap K A c*S.e j),
    by show S.qa j _ * _ = _;rw [← zMm,zAs,S.e_idem]⟩,zCA Qf.mk ?_⟩
  change S.coord j (algebraMap K A c*S.e j)=c
  rw [zMm,zHC,Algebra.algebraMap_self,RingHom.id_apply,S.qaj,if_pos rfl,zm1]
noncomputable def qt (j:Fin n):S.Qf j →ₗ[A] S.Ql j where
  toFun v :=
    { toFun:=fun x=>S.qb2 j x.1*v.val
      map_add':=fun a b=>by show S.qb2 j (a.1+b.1) * _ = _;rw [zMa,zam]
      map_smul':=fun c a=>by
        show S.qb2 j (c•a.1)*v.val=c*(S.qb2 j a.1*v.val);rw [zMs,zEM,zAs] }
  map_add' u v:=zLE fun _ => zma _ u.val v.val
  map_smul' r v:=zLE fun x=>by
    change S.qb2 j x.1*(S.coord j r*v.val)=S.qb2 j (x.1*S.qa j r)*v.val;rw [zMm,zAs];rfl
lemma qab (j:Fin n):Injective (S.qt j):=fun u v h=>by
  classical
  have h0:S.coord j (S.e j)*u.val=S.coord j (S.e j)*v.val :=
    zCA (fun (φ : S.Ql j) => φ ⟨S.qa j (S.e j),
      by show S.qa j _ * _ = _;rw [← zMm,S.e_idem]⟩) h
  rw [S.qaj,if_pos rfl,z1m,z1m] at h0
  cases u;cases v;exact zCA Qf.mk h0
def qcb (j:Fin n):S.Ql j →ₗ[A] S.Inj j where
  toFun φ :=
    { toFun:=fun x => φ ⟨S.qa j x.1,by show S.qa j _ * _ = _;rw [← zMm,x.2]⟩
      map_add':=fun a b=>by rw [← zMa];exact zCA φ (zSE (zMa (S.qa j) a.1 b.1))
      map_smul':=fun c a=>by rw [← zMs];exact zCA φ (zSE (zMs (S.qa j) c a.1)) }
  map_add' _ _ := zLE fun _ => rfl
  map_smul' r φ := zLE fun x=>zCA φ (zSE (zMm (S.qa j) x.1 r))
omit [FiniteDimensional K A] in
lemma qcc (j:Fin n):Injective (S.qcb j):=fun φ ψ h =>
  zLE fun y=>by
    obtain ⟨x,hx⟩:=zQS y.1
    have hxy:y=⟨S.qa j (S.e j*x),
        by show S.qa j _ * _ = _;rw [← zMm,← zAs,S.e_idem]⟩ :=
      zSE (by show y.1=S.qa j (S.e j*x);rw [zMm,show S.qa j x=y.1 from hx,y.2])
    rw [hxy];exact zCA (fun f=>f ⟨S.e j*x,by show _ * _ = _;rw [← zAs,S.e_idem]⟩) h
omit [FiniteDimensional K A] in
lemma qbv (j:Fin n) :
    LinearMap.range (S.qcb j)=S.Qd j (j.1+1):=by
  refine le_antisymm ?_ (fun φ hφ => ?_)
  · rintro _ ⟨φ,rfl⟩ x hx
    change φ ⟨S.qa j x.1,_⟩=0
    have h0:S.qa j x.1=0:=Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have:(⟨S.qa j x.1,by show S.qa j _ * _ = _;rw [← zMm,x.2]⟩:S.Qw j)=0 :=
      zSE h0
    rw [this,zMz]
  · refine ⟨{ toFun:=fun y =>
                let x:=zCh (zQS y.1)
                φ ⟨S.e j*x,by show _ * _ = _;rw [← zAs,S.e_idem]⟩
              map_add':=fun a b=>by
                let xa:=zCh (zQS a.1)
                let xb:=zCh (zQS b.1)
                let xab:=zCh (zQS (a.1+b.1))
                have h0:=hφ ⟨S.e j*(xab-(xa+xb)),
                  by show _ * _ = _;rw [← zAs,S.e_idem]⟩
                  (zML _ _ (Ideal.Quotient.eq_zero_iff_mem.mp (by
                    rw [zM3,zMa,
                      zCS (zQS (a.1+b.1)),
                      zCS (zQS a.1),
                      zCS (zQS b.1),zsf])))
                have hsp:(⟨S.e j*(xab-(xa+xb)),by show _ * _ = _;rw [← zAs,S.e_idem]⟩ :
                    S.Qn j) =
                  ⟨S.e j*xab,by show _ * _ = _;rw [← zAs,S.e_idem]⟩ -
                  (⟨S.e j*xa,by show _ * _ = _;rw [← zAs,S.e_idem]⟩ +
                   ⟨S.e j*xb,by show _ * _ = _;rw [← zAs,S.e_idem]⟩) :=
                  zSE (by simp [mul_sub,mul_add])
                rw [hsp,zM3,zMa,zSZ] at h0;exact h0
              map_smul':=fun c a=>by
                let xa:=zCh (zQS a.1)
                let xca:=zCh (zQS (c•a.1))
                have h0:=hφ ⟨S.e j*(xca-c•xa),
                  by show _ * _ = _;rw [← zAs,S.e_idem]⟩
                  (zML _ _ (Ideal.Quotient.eq_zero_iff_mem.mp (by
                    change S.qa j (xca-c•xa)=0
                    rw [zM3,zMs];change Ideal.Quotient.mk _ xca-c•Ideal.Quotient.mk _ xa=0;rw [
                      zCS (zQS (c•a.1)),
                      zCS (zQS a.1),zsf])))
                have hsp:(⟨S.e j*(xca-c•xa),by show _ * _ = _;rw [← zAs,S.e_idem]⟩ :
                    S.Qn j) =
                  ⟨S.e j*xca,by show _ * _ = _;rw [← zAs,S.e_idem]⟩ -
                  c•⟨S.e j*xa,by show _ * _ = _;rw [← zAs,S.e_idem]⟩ :=
                  zSE (by show S.e j*(xca-c•xa)=S.e j*xca-c•(S.e j*xa);rw [zmb,zSC])
                rw [hsp,zM3,zMs,zSZ] at h0;exact h0 },
      zLE fun x=>by
        let y:=zCh (zQS (S.qa j x.1))
        have h0:=hφ ⟨S.e j*y-x.1,by show _ * _ = _;rw [zmb,← zAs,S.e_idem,x.2]⟩
          (Ideal.Quotient.eq_zero_iff_mem.mp (by
            change S.qa j (S.e j*y-x.1)=0
            have hy:S.qa j y=S.qa j x.1 :=
              zCS (zQS (S.qa j x.1))
            rw [zM3,zMm,hy,← zMm,x.2,zsf]))
        have hsp:(⟨S.e j*y-x.1,by show _ * _ = _;rw [zmb,← zAs,S.e_idem,x.2]⟩ :
            S.Qn j)=⟨S.e j*y,by show _ * _ = _;rw [← zAs,S.e_idem]⟩-x:=rfl
        rw [hsp,zM3,zSZ] at h0;exact h0⟩
lemma qfi (had:S.Qj) (i:Fin n) {d:ℕ} :
    ∀ (k:ℕ),k ≤ n → (∀ j:Fin n,k ≤ j.1 → S.qam i j≠0 → S.qao d (S.Qq j)) →
      S.qao d (S.Qc i k):=by
  intro k hk
  obtain ⟨r,rfl⟩:∃ r,k=n-r:=⟨n-k,by omega⟩
  induction r with
  | zero =>
    intro _;simp only [Nat.sub_zero]
    have:ZSg (S.Qc i n):=by rw [S.qbr];infer_instance
    exact S.qbs d
  | succ r ih =>
    intro vap
    by_cases hr:r < n
    · let j:Fin n:=⟨n-(r+1),by omega⟩
      have van:n-r=j.1+1:=by show n-r=n-(r+1)+1;omega
      have hih:S.qao d (S.Qc i (j.1+1)) :=
        van ▸ ih (by omega) fun j' hj'=>vap j' (by omega)
      let Nsub:ZSb A (S.Qc i j.1):=(S.Qc i (j.1+1)).comap (S.Qc i j.1).subtype
      have hN:S.qao d Nsub:=(S.qch
        { toFun:=fun x=>⟨x.1.1,x.2⟩
          invFun := fun y => ⟨⟨y.1, S.qau (Nat.le_succ j.1) y.2⟩, y.2⟩
          map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl
          left_inv:=fun _ => rfl,right_inv:=fun _ => rfl } d).mpr hih
      obtain ⟨eqQ⟩:=(had j).2.1 i
      have hQ:S.qao d (S.Qc i j.1⧸Nsub):=(S.qch eqQ d).mpr
        (if hm:S.qam i j=0 then by
          have:ZSg (Fin (S.qam i j) → S.Qq j) :=
            ⟨fun a b=>funext fun t=>Fin.elim0 (hm ▸ t)⟩
          exact S.qbs d
        else S.qgj _ fun _ => vap j (le_refl _) hm)
      exact S.qe5 Nsub.subtype Nsub.mkQ zVI
        (zMS Nsub) ((zKM Nsub).trans (zRS Nsub).symm) hN hQ
    · have heq:n-(r+1)=n-r:=by omega
      rw [heq];exact ih (by omega) fun j' hj'=>vap j' (by omega)
lemma qfl (had:S.Qj) (i:Fin n) {d:ℕ} :
    ∀ (k:ℕ),k ≤ n → (∀ j:Fin n,k ≤ j.1 → S.qam i j≠0 → S.qs d (S.Qq j)) →
      S.qs d (S.Qc i k):=by
  intro k hk
  obtain ⟨r,rfl⟩:∃ r,k=n-r:=⟨n-k,by omega⟩
  induction r with
  | zero =>
    intro _;simp only [Nat.sub_zero]
    have:ZSg (S.Qc i n):=by rw [S.qbr];infer_instance
    exact S.qap
      (S.qf (S.Qc i n).subtype zVI (S.q7 i)) d
  | succ r ih =>
    intro vap
    by_cases hr:r < n
    · let j:Fin n:=⟨n-(r+1),by omega⟩
      have van:n-r=j.1+1:=by show n-r=n-(r+1)+1;omega
      have hih:S.qs d (S.Qc i (j.1+1)) :=
        van ▸ ih (by omega) fun j' hj'=>vap j' (by omega)
      let Nsub:ZSb A (S.Qc i j.1):=(S.Qc i (j.1+1)).comap (S.Qc i j.1).subtype
      have vgl:=S.qf (S.Qc i (j.1+1)).subtype
        zVI (S.q7 i)
      have vhd:=S.qf (S.Qc i j.1).subtype
        zVI (S.q7 i)
      have viw:S.Qi Nsub:=S.qf Nsub.subtype (fun _ _ h=>zSE h) vhd
      have vcn:=S.qh Nsub.mkQ (zMS _) vhd
      have hN:S.qs d Nsub:=(S.qag viw vgl
        { toFun:=fun x=>⟨x.1.1,x.2⟩
          invFun := fun y => ⟨⟨y.1, S.qau (Nat.le_succ j.1) y.2⟩, y.2⟩
          map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl
          left_inv:=fun _ => rfl,right_inv:=fun _ => rfl } d).mpr hih
      obtain ⟨eqQ⟩:=(had j).2.1 i
      have vc5:=S.qbx (fun _:Fin (S.qam i j)=>S.Qq j)
        (fun _ => S.qar j)
      have hQ:S.qs d (S.Qc i j.1⧸Nsub) :=
        (S.qag vcn vc5 eqQ d).mpr
          (if hm:S.qam i j=0 then by
            have:ZSg (Fin (S.qam i j) → S.Qq j) :=
              ⟨fun a b=>funext fun t=>Fin.elim0 (hm ▸ t)⟩
            exact S.qap vc5 d
          else S.qez _ (fun _ => S.qar j) fun _ => vap j (le_refl _) hm)
      exact S.qbz viw vhd vcn Nsub.subtype Nsub.mkQ (fun _ _ h=>zSE h)
        (zMS Nsub) ((zKM Nsub).trans (zRS Nsub).symm) hN hQ
    · have heq:n-(r+1)=n-r:=by omega
      rw [heq];exact ih (by omega) fun j' hj'=>vap j' (by omega)
lemma qdt (had:S.Qj) (s:Fin n) {d:ℕ} :
    ∀ (k:ℕ),k ≤ n → (∀ j:Fin n,k ≤ j.1 → S.q8 j s≠0 → S.qs d (S.Ql j)) →
      S.qs d (S.Inj s⧸S.Qd s k):=by
  intro k hk
  obtain ⟨r,rfl⟩:∃ r,k=n-r:=⟨n-k,by omega⟩
  induction r with
  | zero =>
    intro _;simp only [Nat.sub_zero]
    have:ZSg (S.Inj s⧸S.Qd s n):=by rw [S.qdl];infer_instance
    exact S.qap
      (S.qh (Submodule.mkQ _) (zMS _) (S.qan s)) d
  | succ r ih =>
    intro vap
    by_cases hr:r < n
    · let j:Fin n:=⟨n-(r+1),by omega⟩
      have van:n-r=j.1+1:=by show n-r=n-(r+1)+1;omega
      have hih:S.qs d (S.Inj s⧸S.Qd s (j.1+1)) :=
        van ▸ ih (by omega) fun j' hj'=>vap j' (by omega)
      have hle:S.Qd s j.1 ≤ S.Qd s (j.1+1) :=
        fun φ hφ x hx=>hφ x (S.qau (Nat.le_succ j.1) hx)
      let Sub:=S.Qd s (j.1+1)⧸(S.Qd s j.1).comap (S.Qd s (j.1+1)).subtype
      let ι : Sub →ₗ[A] (S.Inj s⧸S.Qd s j.1) :=
        Submodule.liftQ _ ((S.Qd s j.1).mkQ.comp (S.Qd s (j.1+1)).subtype)
          (fun x hx=>(zS0 _).mpr hx)
      let π : (S.Inj s⧸S.Qd s j.1) →ₗ[A] (S.Inj s⧸S.Qd s (j.1+1)) :=
        Submodule.factor hle
      have hι : Injective ι:=fun a b hab=>by
        rw [← zSZ] at hab ⊢;rw [← zM3] at hab
        obtain ⟨x,hx⟩:=zMS _ (a-b);rw [← hx] at hab ⊢;exact (zS0 _).mpr ((zS0 (S.Qd s j.1)).mp hab)
      have hπ : Surjective π:=fun q=>by
        obtain ⟨x,rfl⟩:=zMS _ q;exact ⟨Submodule.Quotient.mk x,rfl⟩
      have hex:LinearMap.ker π = LinearMap.range ι:=by
        ext q;obtain ⟨x,rfl⟩:=zMS _ q
        exact ⟨fun hx=>⟨Submodule.Quotient.mk ⟨x,(zS0 _).mp hx⟩,rfl⟩,
          fun ⟨a,ha⟩=>by
            obtain ⟨y,rfl⟩:=zMS _ a;rw [← ha];exact (zS0 _).mpr y.2⟩
      have vho:=S.qh (S.Qd s j.1).mkQ (zMS _) (S.qan s)
      have vgl:=S.qf ι hι vho
      have hfd3:=S.qh π hπ vho
      obtain ⟨eqS⟩:=(had j).2.2 s
      have vc5:=S.qbx (fun _:Fin (S.q8 j s)=>S.Ql j) (fun _ => S.qj j)
      have h1:S.qs d Sub:=(S.qag vgl vc5 eqS d).mpr
        (if hl:S.q8 j s=0 then by
          have:ZSg (Fin (S.q8 j s) → S.Ql j) :=
            ⟨fun a b=>funext fun t=>Fin.elim0 (hl ▸ t)⟩
          exact S.qap vc5 d
        else S.qez _ (fun _ => S.qj j) fun _ => vap j (le_refl _) hl)
      exact S.qbz vgl vho hfd3 ι π hι hπ hex h1 hih
    · have heq:n-(r+1)=n-r:=by omega
      rw [heq];exact ih (by omega) fun j' hj'=>vap j' (by omega)
lemma qcz (had:S.Qj) (j:Fin n) :
    S.qao (n-1-j.1) (S.Qq j):=by
  obtain ⟨r,hr⟩:∃ r,n-1-j.1=r:=⟨_,rfl⟩
  induction r using Nat.strong_induction_on generalizing j with
  | h r ih =>
    rcases r with _ | r'
    · have hjn:j.1+1=n:=by omega
      have vbd:S.Qc j (j.1+1) = ⊥:=by rw [hjn];exact S.qbr j
      have vdf:Bijective (S.qcv j) :=
        ⟨LinearMap.ker_eq_bot.mp ((S.qco j).trans vbd),S.qci j⟩
      rw [hr];exact (S.qch (zLB _ vdf) 0).mp (S.qd1 0)
    · have hK:S.qao r' (S.Qc j (j.1+1)) :=
        S.qfi had j (j.1+1) j.2 fun j' hj' _ =>
          S.qd0 (by omega) (ih (n-1-j'.1) (by omega) j' rfl)
      rw [hr];exact S.qff (S.Qc j (j.1+1)).subtype (S.qcv j)
        zVI (S.qci j)
        ((S.qco j).trans (zRS _).symm)
        hK (S.qd1 (r'+1))
lemma q6 (had:S.Qj) (j:Fin n) :
    S.qs (n-1-j.1) (S.Ql j):=by
  obtain ⟨r,hr⟩:∃ r,n-1-j.1=r:=⟨_,rfl⟩
  induction r using Nat.strong_induction_on generalizing j with
  | h r ih =>
    rcases r with _ | r'
    · have hjn:j.1+1=n:=by omega
      have vbf:LinearMap.range (S.qcb j) = ⊤:=by rw [S.qbv,hjn];exact S.qdl j
      let eqv:=zLB (S.qcb j)
        ⟨S.qcc j,LinearMap.range_eq_top.mp vbf⟩
      rw [hr];exact (S.qag (S.qj j) (S.qan j) eqv 0).mpr
        (S.qcq (S.qa5 j) (S.qan j) 0)
    · have hQ:S.qs r' (S.Inj j⧸S.Qd j (j.1+1)) :=
        S.qdt had j (j.1+1) j.2 fun j' hj' _ =>
          S.qat (by omega) (S.qj j') (ih (n-1-j'.1) (by omega) j' rfl)
      rw [hr];exact S.qcr (S.qj j) (S.qan j)
        (S.qh (Submodule.mkQ _) (zMS _) (S.qan j))
        (S.qcb j) (S.Qd j (j.1+1)).mkQ (S.qcc j)
        (zMS _)
        ((zKM _).trans (S.qbv j).symm)
        (S.qcq (S.qa5 j) (S.qan j) (r'+1)) hQ
lemma qem (had:S.Qj) (_ : 2 ≤ n) (i:Fin n) :
    S.qao (n-1+i.1) (S.Qf i):=by
  obtain ⟨k,hk⟩:∃ k,i.1=k:=⟨i.1,rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    let Ksub:=LinearMap.ker (S.qdc i)
    have vd3:∀ s:Fin n,S.mult s Ksub≠0 → s.1 < i.1:=fun s hs=>by
      classical
      have vam:=S.qcd (S.qar i) Ksub.subtype (S.qdc i)
        zVI (S.qc6 i) (zRS Ksub).symm s
      rw [S.qb7,S.qbh] at vam
      by_cases hsi:s=i
      · subst hsi;rw [if_pos rfl,S.qdq,(had s).1] at vam;omega
      · rw [if_neg hsi] at vam
        by_contra hge
        have hgt:i.1 < s.1:=lt_of_le_of_ne (by omega) (fun h=>hsi (Fin.ext h.symm))
        rw [S.qc5 hgt] at vam;omega
    have vit:=S.qf Ksub.subtype zVI (S.qar i)
    rcases k with _ | k'
    · rw [hk,za0]
      have hsubK:ZSg Ksub:=(S.qw Ksub vit).mpr fun s=>by by_contra hs;have:=vd3 s hs;omega
      have vdf:Bijective (S.qdc i):=⟨fun a b h =>
        sub_eq_zero.mp (zCA Subtype.val (zEl
          (⟨a-b,by rw [zMK,zM3,h,zsf]⟩:Ksub) 0)),
        S.qc6 i⟩
      have hd:=S.qcz had i;rw [hk,Nat.sub_zero] at hd
      exact (S.qch (zLB _ vdf) (n-1)).mp hd
    · rw [hk]
      let d0:ℕ:=n-1+(k'+1)
      have vhr:1 ≤ d0:=by omega
      have hKp:S.qao (d0-1) Ksub :=
        S.qbb (fun X _ _ => S.qao (d0-1) X)
          (fun X _ _ _ => S.qbs _)
          (fun _ _ _ ι π hι hπ hex=>S.qe5 ι π hι hπ hex)
          vit fun s hs=>by
            have hlt:=vd3 s hs
            have hih:=ih s.1 (by omega) s rfl;exact S.qd0 (by show n-1+s.1 ≤ n-1+(k'+1)-1;omega) hih
      have hDp:S.qao d0 (S.Qq i) :=
        S.qd0 (by show n-1-i.1 ≤ n-1+(k'+1);omega) (S.qcz had i)
      have vbr:d0-1+1=d0:=by show n-1+(k'+1)-1+1=n-1+(k'+1);omega
      change S.qao d0 (S.Qf i);rw [← vbr]
      exact S.qff Ksub.subtype (S.qdc i) zVI
        (S.qc6 i) (zRS Ksub).symm hKp (vbr.symm ▸ hDp)
lemma qbk (had:S.Qj) (_ : 2 ≤ n) (i:Fin n) :
    S.qs (n-1+i.1) (S.Qf i):=by
  obtain ⟨k,hk⟩:∃ k,i.1=k:=⟨i.1,rfl⟩
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    let Q:=S.Ql i⧸LinearMap.range (S.qt i)
    have vcn:=S.qh (LinearMap.range (S.qt i)).mkQ (zMS _) (S.qj i)
    have vbs:∀ s:Fin n,S.mult s Q≠0 → s.1 < i.1:=fun s hs=>by
      classical
      have vam:=S.qcd (S.qj i) (S.qt i) (Submodule.mkQ _)
        (S.qab i) (zMS _) (zKM _) s
      rw [S.qc7,S.qbh] at vam
      by_cases hsi:s=i
      · subst hsi;rw [if_pos rfl,(had s).1] at vam
        exact False.elim (hs (zNL (vam.symm.trans (za0 1).symm)))
      · rw [if_neg hsi] at vam
        by_contra hge
        have hgt:i.1 < s.1:=lt_of_le_of_ne (not_lt.mp hge) (fun h=>hsi (Fin.ext h.symm))
        rw [S.qbg hgt,z0a] at vam;exact hs vam.symm
    rcases k with _ | k'
    · rw [hk,za0]
      have vgw:ZSg Q:=(S.qw Q vcn).mpr fun s=>by by_contra hs;have:=vbs s hs;omega
      have vdf:Bijective (S.qt i):=⟨S.qab i,fun y =>
        LinearMap.mem_range.mp ((zS0 (LinearMap.range (S.qt i))).mp
          (zEl (Submodule.Quotient.mk y) 0))⟩
      have hd:=S.q6 had i;rw [hk,Nat.sub_zero] at hd
      exact (S.qag (S.qak i) (S.qj i)
        (zLB _ vdf) (n-1)).mpr hd
    · rw [hk]
      let d0:ℕ:=n-1+(k'+1)
      have hQi:S.qs (d0-1) Q :=
        S.qbb (fun X _ _ => S.qs (d0-1) X)
          (fun X _ _ _=>by
            exact fun s=>S.qx _ (S.Qf s) X
              (by let _ : Module K X:=Module.compHom X (algebraMap K A);infer_instance))
          (fun h1 h2 h3 ι π hι hπ hex=>S.qbz h1 h2 h3 ι π hι hπ hex)
          vcn fun s hs=>by
            have hlt:=vbs s hs
            have hih:=ih s.1 (by omega) s rfl
            exact S.qat (by show n-1+s.1 ≤ n-1+(k'+1)-1;omega) (S.qak s) hih
      have hNi:S.qs d0 (S.Ql i) :=
        S.qat (by show n-1-i.1 ≤ n-1+(k'+1);omega) (S.qj i) (S.q6 had i)
      have vbr:d0-1+1=d0:=by show n-1+(k'+1)-1+1=n-1+(k'+1);omega
      change S.qs d0 (S.Qf i);rw [← vbr]
      exact S.qcr (S.qak i) (S.qj i) vcn
        (S.qt i) (Submodule.mkQ _) (S.qab i) (zMS _)
        (zKM _) (vbr.symm ▸ hNi) hQi
lemma qfn (hn:2 ≤ n) (had:S.Qj)
    (hdd:dominantDim A=((2*n-2:ℕ):ℕ∞)) :
    (∀ i j:Fin n,S.qam i j=if j.1=i.1∨j.1=i.1+1 then 1 else 0) ∧
    (∀ j s:Fin n,S.q8 j s=if j.1=s.1∨j.1=s.1+1 then 1 else 0) ∧
    (∀ q:Fin (n-1),ZNe
      (S.Qh ⟨q.1,zL1 q.2⟩ ≃ₗ[A] S.Inj ⟨q.1,zL1 q.2⟩)) ∧
    (∀ s i:Fin n,finrank K (S.Qe s i) =
      if s=i then (if i.1 < n-1 then 2 else 1)
      else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0):=by
  obtain ⟨hdd_ge,hdd_not⟩:=(qc0 (2*n-2)).mp hdd
  have vba:∀ k < 2*n-2,Projective A (S.Q5 (S.Qp k A)) :=
    (S.qbe (2*n-2) S.qbc).mp hdd_ge
  have vcx:∀ s:Fin n,s.1 < n-1 → Projective A (S.Inj s):=fun s hs=>by
    have hpd:S.qao (2*n-3) (S.Qf s):=by
      have hp:=S.qem had hn s;exact S.qd0 (by show n-1+s.1 ≤ 2*n-3;omega) hp
    have hnt:Nontrivial (S.Qf s):=⟨⟨1⟩,⟨0⟩,fun h=>z10 (zCA Qf.val h)⟩
    obtain ⟨r,hr,hnext⟩:=S.qep (2*n-3) (S.qak s) hnt hpd
    have hsoc:0 < S.qb6 s (S.Qp r A):=by have hne:=mt (S.qa6 r s S.qbc).mpr hnext;omega
    have:=vba r (by omega)
    let t0:Fin (S.qb6 s (S.Qp r A)):=⟨0,hsoc⟩
    classical
    let emb:S.Inj s →ₗ[A] S.Q5 (S.Qp r A) :=
      { toFun:=fun φ j t=>if h:j=s then if h ▸ t=t0 then h ▸ φ else 0 else 0
        map_add':=fun a b=>funext fun j=>funext fun t=>by
          simp only [zPA]
          by_cases h1:j=s
          · subst h1;simp only [↓reduceDIte];split_ifs <;> simp
          · simp [h1]
        map_smul':=fun x a=>funext fun j=>funext fun t=>by
          simp only [RingHom.id_apply,zPM]
          by_cases h1:j=s
          · subst h1;simp only [↓reduceDIte];split_ifs <;> simp
          · simp [h1] }
    exact zPS emb
      { toFun:=fun g=>g s t0
        map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl }
      (zLE fun φ=>by simp [emb])
  let lastN:Fin n:=⟨n-1,by omega⟩
  have vb1:¬ Module.Injective A (S.Qh lastN):=fun hPni=>by
    have vgc:S.qs 0 (S.Qq lastN):=by
      have vbd:S.Qc lastN (lastN.1+1) = ⊥:=by
        have:lastN.1+1=n:=by show n-1+1=n;omega
        rw [this];exact S.qbr lastN
      let eqv:=zLB (S.qcv lastN)
        ⟨LinearMap.ker_eq_bot.mp ((S.qco lastN).trans vbd),S.qci lastN⟩
      exact (S.qag (S.q7 lastN) (S.qar lastN) eqv 0).mp
        (S.qcq hPni (S.q7 lastN) 0)
    have vgp:∀ j:Fin n,S.qs (2*n-3) (S.Qq j):=fun j=>by
      by_cases hjl:j=lastN
      · subst hjl;exact S.qat (by omega) (S.qar lastN) vgc
      · have hjlt:j.1 < n-1:=by
          have:=j.2;have:j.1≠n-1:=fun h=>hjl (Fin.ext h);omega
        exact S.qbb (fun X _ _ => S.qs (2*n-3) X)
          (fun X _ _ _ s=>S.qx _ (S.Qf s) X
            (by let _ : Module K X:=Module.compHom X (algebraMap K A);infer_instance))
          (fun h1 h2 h3 ι π' hι hπ' hex=>S.qbz h1 h2 h3 ι π' hι hπ' hex)
          (S.qar j) fun s hs=>by
            have vgh:s.1 ≤ j.1:=by by_contra hgt;exact hs (by rw [S.qb7,S.qc5 (by omega)])
            have hd:=S.qbk had hn s;exact S.qat (by show n-1+s.1 ≤ _;omega) (S.qak s) hd
    have vec:∀ i:Fin n,S.qs (2*n-3) (S.Qh i):=fun i=>by
      have hf:=S.qfl had i 0 (Nat.zero_le n) fun j _ _ => vgp j
      have vbf:S.Qc i 0 = ⊤ := S.qei (Nat.zero_le _)
      let eqv:S.Qc i 0 ≃ₗ[A] S.Qh i :=
        { toFun:=Subtype.val,invFun:=fun x=>⟨x,vbf ▸ zMT⟩,
          map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl,
          left_inv:=fun _ => rfl,right_inv:=fun _ => rfl }
      exact (S.qag (S.qf (S.Qc i 0).subtype (zBI _) (S.q7 i))
        (S.q7 i) eqv _).mp hf
    have hA:S.qs (2*n-3) A :=
      (S.qag S.qbc (S.qbx _ S.q7) S.qaa _).mpr
        (S.qez _ S.q7 vec)
    have h0:∀ s,S.qb6 s (S.Qp (2*n-2) A)=0:=fun s=>by
      have heq:2*n-3+1=2*n-2:=by omega
      exact (S.qa6 (2*n-2) s S.qbc).mp (heq ▸ hA s)
    have:ZSg (S.Q5 (S.Qp (2*n-2) A)) :=
      ⟨fun a b=>funext fun s=>funext fun t=>Fin.elim0 (h0 s ▸ t)⟩
    have vb3:Projective A (S.Q5 (S.Qp (2*n-2) A)) :=
      Module.Projective.of_lifting_property fun _ g _ =>
        ⟨0,zLE fun x=>by rw [zCp,LinearMap.zero_apply,zEl x 0,zMz,zMz]⟩
    exact hdd_not ((S.qbe (2*n-2+1) S.qbc).mpr fun k hk =>
      if hlt:k < 2*n-2 then vba k hlt
      else (show k=2*n-2 by omega) ▸ vb3)
  have vd6:∀ q:Fin (n-1),∃ p:Fin (n-1),
      ZNe (S.Inj ⟨q.1,zL1 q.2⟩ ≃ₗ[A] S.Qh ⟨p.1,zL1 p.2⟩):=fun q=>by
    let q':Fin n:=⟨q.1,zL1 q.2⟩
    have:=vcx q' q.2
    obtain ⟨hnt,hind⟩:=S.qf6 q'
    obtain ⟨p',⟨φ⟩⟩:=S.qdi (S.Inj q') (S.qan q') hnt hind
    have hplt:p'.1 < n-1:=by
      by_contra hge
      have heq:p'=lastN:=Fin.ext (show p'.1=n-1 by have:=p'.2;omega)
      subst heq
      exact vb1 (qb0 φ.symm.toLinearMap φ.toLinearMap
        φ.apply_symm_apply (S.qa5 q'))
    exact ⟨⟨p'.1,hplt⟩,⟨φ⟩⟩
  let σ:Fin (n-1) → Fin (n-1):=fun q=>zCh (vd6 q)
  have hσ_spec:∀ q:Fin (n-1),
      ZNe (S.Inj ⟨q.1,zL1 q.2⟩ ≃ₗ[A] S.Qh ⟨(σ q).1,by have:=(σ q).2;omega⟩) :=
    fun q=>zCS (vd6 q)
  have hσ_inj:Injective σ:=fun q1 q2 h=>by
    obtain ⟨φ1⟩:=hσ_spec q1;obtain ⟨φ2⟩:=hσ_spec q2
    have vgx:(⟨(σ q1).1,by have:=(σ q1).2;omega⟩:Fin n)=⟨(σ q2).1,by have:=(σ q2).2;omega⟩ :=
      Fin.ext (show (σ q1).1=(σ q2).1 from zCA Fin.val h)
    let eP:S.Qh ⟨(σ q1).1,by have:=(σ q1).2;omega⟩ ≃ₗ[A] S.Qh ⟨(σ q2).1,by have:=(σ q2).2;omega⟩ :=
      vgx ▸ LinearEquiv.refl A _
    exact Fin.ext (Fin.mk.inj (S.qf8 ⟨φ1.trans (eP.trans φ2.symm)⟩))
  let π:Fin (n-1) ≃ Fin (n-1) :=
    (Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)).symm
  have hπ_iso:∀ p:Fin (n-1),
      ZNe (S.Qh ⟨p.1,zL1 p.2⟩ ≃ₗ[A] S.Inj ⟨(π p).1,by have:=(π p).2;omega⟩):=fun p=>by
    obtain ⟨φ⟩:=hσ_spec (π p)
    have heq : σ (π p)=p := π.symm_apply_apply p
    have vgx:(⟨(σ (π p)).1,by have:=(σ (π p)).2;omega⟩:Fin n)=⟨p.1,zL1 p.2⟩ :=
      Fin.ext (show (σ (π p)).1=p.1 from zCA Fin.val heq)
    let eP:S.Qh ⟨(σ (π p)).1,by have:=(σ (π p)).2;omega⟩ ≃ₗ[A] S.Qh ⟨p.1,zL1 p.2⟩:=vgx ▸ LinearEquiv.refl A _
    exact ⟨eP.symm.trans φ.symm⟩
  have vey:∀ p:Fin n,p.1 < n-1 → Module.Injective A (S.Qh p):=fun p hp=>by
    obtain ⟨φ⟩:=hπ_iso ⟨p.1,hp⟩
    exact qb0 φ.toLinearMap φ.symm.toLinearMap φ.symm_apply_apply
      (S.qa5 _)
  have vbv:¬ S.qs (2*n-3) (S.Qh lastN):=fun hle=>by
    have vec:∀ i:Fin n,S.qs (2*n-3) (S.Qh i):=fun i =>
      if hi:i.1 < n-1 then S.qcq (vey i hi) (S.q7 i) _
      else (show i=lastN from Fin.ext (show i.1=n-1 by have:=i.2;omega)) ▸ hle
    have hA:S.qs (2*n-3) A :=
      (S.qag S.qbc (S.qbx _ S.q7) S.qaa _).mpr
        (S.qez _ S.q7 vec)
    have h0:∀ s,S.qb6 s (S.Qp (2*n-2) A)=0:=fun s =>
      (S.qa6 (2*n-2) s S.qbc).mp (by have h1:=hA s;change S.Q3 (2*n-3+1) _ _ at h1;rwa [show 2*n-3+1=2*n-2 by omega] at h1)
    have:ZSg (S.Q5 (S.Qp (2*n-2) A)) :=
      ⟨fun a b=>funext fun s=>funext fun t=>Fin.elim0 (h0 s ▸ t)⟩
    have vb3:Projective A (S.Q5 (S.Qp (2*n-2) A)) :=
      Module.Projective.of_lifting_property fun _ g _ =>
        ⟨0,zLE fun x=>by rw [zCp,LinearMap.zero_apply,zEl x 0,zMz,zMz]⟩
    exact hdd_not ((S.qbe (2*n-2+1) S.qbc).mpr fun k hk =>
      if hlt:k < 2*n-2 then vba k hlt
      else (show k=2*n-2 by omega) ▸ vb3)
  have vbu:¬ S.qs (2*n-3) (S.Qf lastN):=fun hSn=>vbv (by
    have vbd:S.Qc lastN (lastN.1+1) = ⊥ :=
      by rw [show lastN.1+1=n by show n-1+1=n;omega];exact S.qbr lastN
    let eqv:=zLB (S.qcv lastN)
      ⟨LinearMap.ker_eq_bot.mp ((S.qco lastN).trans vbd),S.qci lastN⟩
    refine (S.qag (S.q7 lastN) (S.qar lastN) eqv _).mpr ?_
    exact S.qbb (fun X _ _ => S.qs (2*n-3) X)
      (fun X _ _ _ s=>S.qx _ (S.Qf s) X
        (by let _ : Module K X:=Module.compHom X (algebraMap K A);infer_instance))
      (fun h1 h2 h3 ι π' hι hπ' hex=>S.qbz h1 h2 h3 ι π' hι hπ' hex)
      (S.qar lastN) fun s _ =>
        if hsl:s=lastN then hsl ▸ hSn
        else by
          have:s.1 < n-1:=by have:=s.2;have:s.1≠n-1:=fun h=>hsl (Fin.ext h);omega
          have hd:=S.qbk had hn s;exact S.qat (by show n-1+s.1 ≤ _;omega) (S.qak s) hd)
  have vcu:∀ r:ℕ,r ≤ n-2 →
      ¬ S.qs (2*n-3-r) (S.Qf ⟨n-1-r,by omega⟩):=by
    intro r hr
    induction r with
    | zero => simpa using vbu
    | succ r ih =>
      have hih:=ih (by omega)
      let i:Fin n:=⟨n-1-r,by omega⟩
      let im1:Fin n:=⟨n-1-(r+1),by omega⟩
      intro him1
      apply hih
      let Q:=S.Ql i⧸LinearMap.range (S.qt i)
      have vcn:=S.qh (LinearMap.range (S.qt i)).mkQ (zMS _) (S.qj i)
      have hdQ:S.qs (2*n-3-(r+1)) Q :=
        S.qbb (fun X _ _ => S.qs (2*n-3-(r+1)) X)
          (fun X _ _ _ s=>S.qx _ (S.Qf s) X
            (by let _ : Module K X:=Module.compHom X (algebraMap K A);infer_instance))
          (fun h1 h2 h3 ι π' hι hπ' hex=>S.qbz h1 h2 h3 ι π' hι hπ' hex)
          vcn fun s hs=>by
            classical
            have vam:=S.qcd (S.qj i) (S.qt i) (Submodule.mkQ _)
              (S.qab i) (zMS _) (zKM _) s
            rw [S.qc7,S.qbh] at vam
            have vgh:s.1 < i.1:=by
              by_cases hsi:s=i
              · rw [hsi,if_pos rfl,(had i).1] at vam;rw [hsi] at hs;exact False.elim (hs (zNL (vam.symm.trans (za0 1).symm)))
              · rw [if_neg hsi] at vam
                by_contra hge
                have vg6:i.1 < s.1:=lt_of_le_of_ne (by omega) (fun h=>hsi (Fin.ext h.symm))
                rw [S.qbg vg6,z0a] at vam;exact hs vam.symm
            by_cases hsm:s=im1
            · subst hsm;exact him1
            · have hslt2:s.1 < n-1-(r+1):=by
                have vf9:s.1≠n-1-(r+1):=fun h=>hsm (Fin.ext h)
                have hslt1:s.1 < n-1-r:=vgh;omega
              have hd:=S.qbk had hn s;exact S.qat (by show n-1+s.1 ≤ _;omega) (S.qak s) hd
      have hNi:S.qs (2*n-3-r) (S.Ql i) :=
        S.qat (by show n-1-(n-1-r) ≤ 2*n-3-r;omega) (S.qj i)
          (S.q6 had i)
      have vbr:2*n-3-(r+1)+1=2*n-3-r:=by omega
      rw [← vbr]
      exact S.qcr (S.qak i) (S.qj i) vcn
        (S.qt i) (Submodule.mkQ _) (S.qab i) (zMS _)
        (zKM _) (vbr.symm ▸ hNi) hdQ
  have vcm:∀ p:Fin (n-1),
      1 ≤ S.qam ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩:=fun p=>by
    by_contra h0
    have hm0:S.qam ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩=0:=by omega
    let i:Fin n:=⟨p.1+1,zL3 p.2⟩
    let r:ℕ:=n-2-p.1
    have vee:=vcu r (by omega)
    have hieq:(⟨n-1-r,by omega⟩:Fin n)=i:=Fin.ext (by show n-1-r=p.1+1;omega);rw [hieq] at vee
    apply vee
    let Q:=S.Ql i⧸LinearMap.range (S.qt i)
    have vcn:=S.qh (LinearMap.range (S.qt i)).mkQ (zMS _) (S.qj i)
    have vbs:∀ s:Fin n,S.mult s Q≠0 → s.1 < p.1:=fun s hs=>by
      classical
      have vam:=S.qcd (S.qj i) (S.qt i) (Submodule.mkQ _)
        (S.qab i) (zMS _) (zKM _) s
      rw [S.qc7,S.qbh] at vam
      by_cases hsi:s=i
      · rw [hsi,if_pos rfl,(had i).1] at vam;rw [hsi] at hs;exact False.elim (hs (zNL (vam.symm.trans (za0 1).symm)))
      · rw [if_neg hsi] at vam
        have vgh:s.1 < p.1+1:=by
          by_contra hge
          have vg6:i.1 < s.1:=lt_of_le_of_ne (not_lt.mp hge) (fun h=>hsi (Fin.ext h.symm))
          rw [S.qbg vg6,z0a] at vam;exact hs vam.symm
        have vin:s.1≠p.1:=fun hsp=>by
          have vij:s=⟨p.1,zL1 p.2⟩:=Fin.ext hsp
          rw [vij,hm0,z0a] at vam;rw [vij] at hs;exact hs vam.symm
        omega
    by_cases hp0:p.1=0
    · have vgw:ZSg Q:=(S.qw Q vcn).mpr fun s=>by
        by_contra hs;have:=vbs s hs;omega
      let eqv:=zLB (S.qt i) ⟨S.qab i,fun y =>
        LinearMap.mem_range.mp ((zS0 _).mp (zEl (Submodule.Quotient.mk y) 0))⟩
      exact (S.qag (S.qak i) (S.qj i) eqv _).mpr
        (S.qat (by change n-1-(p.1+1) ≤ 2*n-3-r;omega) (S.qj i)
          (S.q6 had i))
    · have hdQ:S.qs (2*n-3-r-1) Q :=
        S.qbb (fun X _ _ => S.qs (2*n-3-r-1) X)
          (fun X _ _ _ s=>S.qx _ (S.Qf s) X
            (by let _ : Module K X:=Module.compHom X (algebraMap K A);infer_instance))
          (fun h1 h2 h3 ι π' hι hπ' hex=>S.qbz h1 h2 h3 ι π' hι hπ' hex)
          vcn fun s hs=>by
            have vgh:=vbs s hs
            have hd:=S.qbk had hn s
            have hr_eq:r=n-2-p.1:=rfl
            have:=p.2
            exact S.qat (by show n-1+s.1 ≤ _;omega) (S.qak s) hd
      have hNi:S.qs (2*n-3-r) (S.Ql i) :=
        S.qat (by change n-1-(p.1+1) ≤ 2*n-3-r;omega) (S.qj i)
          (S.q6 had i)
      have vbr:2*n-3-r-1+1=2*n-3-r:=by omega
      rw [← vbr]
      exact S.qcr (S.qak i) (S.qj i) vcn
        (S.qt i) (Submodule.mkQ _) (S.qab i) (zMS _)
        (zKM _) (vbr.symm ▸ hNi) hdQ
  have ved:¬ S.qs (n-2) (S.Ql ⟨0,by omega⟩):=fun hN0=>by
    have vft:=vcu (n-2) (le_refl _)
    have h1eq:(⟨n-1-(n-2),by omega⟩:Fin n)=⟨1,by omega⟩:=Fin.ext (show n-1-(n-2)=1 by omega)
    have hdeq:2*n-3-(n-2)=n-1:=by omega
    rw [h1eq,hdeq] at vft
    let z0:Fin n:=⟨0,by omega⟩
    let Q0:=S.Ql z0⧸LinearMap.range (S.qt z0)
    have vht:=S.qh (LinearMap.range (S.qt z0)).mkQ (zMS _) (S.qj z0)
    have:ZSg Q0:=(S.qw Q0 vht).mpr fun s=>by
      classical
      have vam:=S.qcd (S.qj z0) (S.qt z0) (Submodule.mkQ _)
        (S.qab z0) (zMS _) (zKM _) s
      rw [S.qc7,S.qbh] at vam
      by_cases hs0:s=z0
      · rw [hs0,if_pos rfl,(had z0).1] at vam;rw [hs0];exact zNL (vam.symm.trans (za0 1).symm)
      · have veg:z0.1 < s.1:=Nat.pos_of_ne_zero fun h=>hs0 (Fin.ext h)
        rw [if_neg hs0,S.qbg veg,z0a] at vam;exact vam.symm
    have hS0:S.qs (n-2) (S.Qf z0) :=
      (S.qag (S.qak z0) (S.qj z0)
        (zLB (S.qt z0) ⟨S.qab z0,fun y =>
          LinearMap.mem_range.mp ((zS0 _).mp (zEl (Submodule.Quotient.mk y) 0))⟩) _).mpr hN0
    let z1:Fin n:=⟨1,by omega⟩
    let Q1:=S.Ql z1⧸LinearMap.range (S.qt z1)
    have vfo:=S.qh (LinearMap.range (S.qt z1)).mkQ (zMS _) (S.qj z1)
    have hQ1:S.qs (n-2) Q1 :=
      S.qbb (fun X _ _ => S.qs (n-2) X)
        (fun X _ _ _ s=>S.qx _ (S.Qf s) X
          (by let _ : Module K X:=Module.compHom X (algebraMap K A);infer_instance))
        (fun h1 h2 h3 ι π' hι hπ' hex=>S.qbz h1 h2 h3 ι π' hι hπ' hex)
        vfo fun s hs=>by
          classical
          have vam:=S.qcd (S.qj z1) (S.qt z1) (Submodule.mkQ _)
            (S.qab z1) (zMS _) (zKM _) s
          rw [S.qc7,S.qbh] at vam
          have hsz0:s=z0:=by
            by_cases hs1:s=z1
            · rw [hs1,if_pos rfl,(had z1).1] at vam;rw [hs1] at hs
              exact absurd (zNL (vam.symm.trans (za0 1).symm)) hs
            · rw [if_neg hs1] at vam
              by_contra vdy
              have h1s:z1.1 < s.1:=by
                have:s.1≠0:=fun h=>vdy (Fin.ext h)
                have:s.1≠1:=fun h=>hs1 (Fin.ext h);show 1 < s.1;omega
              rw [S.qbg h1s,z0a] at vam;exact absurd vam.symm hs
          exact hsz0 ▸ hS0
    have hN1:S.qs (n-1) (S.Ql z1) :=
      S.qat (by change n-1-1 ≤ n-1;omega) (S.qj z1)
        (S.q6 had z1)
    have vbr:n-2+1=n-1:=by omega
    have hS1:S.qs (n-2+1) (S.Qf z1) :=
      S.qcr (S.qak z1) (S.qj z1) vfo
        (S.qt z1) (LinearMap.range (S.qt z1)).mkQ
        (S.qab z1) (zMS _)
        (zKM _) (vbr.symm ▸ hN1) hQ1
    exact vft (vbr ▸ hS1)
  have ve0:∀ j:ℕ,(hj:j < n-1) →
      ¬ S.qs (n-2-j) (S.Ql ⟨j,by omega⟩):=by
    intro j
    induction j with
    | zero => intro _; simpa using ved
    | succ j ih =>
      intro hj hNj1
      apply ih (by omega)
      let j0:Fin n:=⟨j,by omega⟩
      have hQ:S.qs (n-2-(j+1)) (S.Inj j0⧸S.Qd j0 (j+1)) :=
        S.qdt had j0 (j+1) (by omega) fun k hk _ =>
          if hkj:k.1=j+1 then (show k=⟨j+1,by omega⟩ from Fin.ext hkj) ▸ hNj1
          else S.qat (by omega) (S.qj k) (S.q6 had k)
      have vbr:n-2-(j+1)+1=n-2-j:=by omega
      rw [← vbr]
      exact S.qcr (S.qj j0) (S.qan j0)
        (S.qh (Submodule.mkQ _) (zMS _) (S.qan j0))
        (S.qcb j0) (S.Qd j0 (j+1)).mkQ (S.qcc j0)
        (zMS _) ((zKM _).trans (S.qbv j0).symm)
        (S.qcq (S.qa5 j0) (S.qan j0) _) hQ
  have vco:∀ q:Fin (n-1),
      1 ≤ S.q8 ⟨q.1+1,zL3 q.2⟩ ⟨q.1,zL1 q.2⟩:=fun q=>by
    by_contra h0
    have hl0:S.q8 ⟨q.1+1,zL3 q.2⟩ ⟨q.1,zL1 q.2⟩=0:=by omega
    apply ve0 q.1 q.2
    let q0:Fin n:=⟨q.1,zL1 q.2⟩
    by_cases hql:q.1=n-2
    ·
      obtain ⟨eqS⟩:=(had lastN).2.2 q0
      have hln0:S.q8 lastN q0=0:=by
        have:lastN=⟨q.1+1,zL3 q.2⟩:=Fin.ext (by show n-1=q.1+1;omega)
        rw [this];exact hl0
      have:ZSg (Fin (S.q8 lastN q0) → S.Ql lastN) :=
        ⟨fun a b=>funext fun t=>Fin.elim0 (hln0 ▸ t)⟩
      have vbf:S.Qd q0 (q.1+1) = ⊤ := eq_top_iff.mpr fun φ _=>by
        have hln:q.1+1=lastN.1:=by show q.1+1=n-1;omega
        have hln1:lastN.1+1=n:=by show n-1+1=n;omega
        have vai : φ ∈ S.Qd q0 (lastN.1+1):=by rw [hln1,S.qdl];trivial
        have hq0:Submodule.Quotient.mk (⟨φ,vai⟩:S.Qd q0 (lastN.1+1)) =
            (0:S.Qd q0 (lastN.1+1) ⧸
              (S.Qd q0 lastN.1).comap (S.Qd q0 (lastN.1+1)).subtype) :=
          eqS.injective (zEl _ _)
        rw [hln];exact (zS0 (Submodule.comap (S.Qd q0 (lastN.1+1)).subtype (S.Qd q0 lastN.1))).mp hq0
      let eqv:=zLB (S.qcb q0)
        ⟨S.qcc q0,LinearMap.range_eq_top.mp ((S.qbv q0).trans vbf)⟩
      exact (S.qag (S.qj q0) (S.qan q0) eqv _).mpr
        (S.qcq (S.qa5 q0) (S.qan q0) _)
    · have hQ:S.qs (n-2-q.1-1) (S.Inj q0⧸S.Qd q0 (q.1+1)) :=
        S.qdt had q0 (q.1+1) (by omega) fun k hk hlk=>by
          have hkgt:q.1+1 < k.1:=by
            have:k.1≠q.1+1:=fun h=>hlk ((show k=⟨q.1+1,zL3 q.2⟩ from Fin.ext h) ▸ hl0)
            omega
          exact S.qat (by omega) (S.qj k) (S.q6 had k)
      have vbr:n-2-q.1-1+1=n-2-q.1:=by omega
      rw [← vbr]
      exact S.qcr (S.qj q0) (S.qan q0)
        (S.qh (Submodule.mkQ _) (zMS _) (S.qan q0))
        (S.qcb q0) (S.Qd q0 (q.1+1)).mkQ (S.qcc q0)
        (zMS _) ((zKM _).trans (S.qbv q0).symm)
        (S.qcq (S.qa5 q0) (S.qan q0) _) hQ
  classical
  have vd5:∀ p:Fin (n-1),
      ∃ j:Fin n,p.1+1 ≤ j.1∧S.qam ⟨p.1,zL1 p.2⟩ j=1 ∧
        (∀ j':Fin n,j.1 < j'.1 → S.qam ⟨p.1,zL1 p.2⟩ j'=0) ∧
        (∀ t:Fin n,(∃ f:S.Qf t →ₗ[A] S.Qq j,Injective f) ↔
          t=⟨(π p).1,by have:=(π p).2;omega⟩):=fun p=>by
    let p':Fin n:=⟨p.1,zL1 p.2⟩
    let Sset:Finset (Fin n):=Finset.univ.filter fun j=>p.1+1 ≤ j.1∧1 ≤ S.qam p' j
    have hne:Sset.Nonempty:=⟨⟨p.1+1,zL3 p.2⟩,
      Finset.mem_filter.mpr ⟨zMU _,le_refl _,vcm p⟩⟩
    let j:Fin n:=Sset.max' hne
    have vc4:=Finset.mem_filter.mp (Finset.max'_mem Sset hne)
    have vcj:∀ j':Fin n,j.1 < j'.1 → S.qam p' j'=0:=fun j' hj'=>by
      by_contra vdy
      have vai:j'∈Sset:=Finset.mem_filter.mpr ⟨zMU _,by omega,by omega⟩
      exact not_le_of_gt hj' (Finset.le_max' Sset j' vai)
    have vbd:S.Qc p' (j.1+1) = ⊥:=by
      have vb7:∀ r:ℕ,j.1+1 ≤ n-r → S.Qc p' (n-r) = ⊥:=fun r=>by
        induction r with
        | zero => intro _; simpa using S.qbr p'
        | succ r ih =>
          intro hr
          let j':Fin n:=⟨n-(r+1),by omega⟩
          have h1:S.Qc p' (j'.1+1) = ⊥:=by
            have:j'.1+1=n-r:=by show n-(r+1)+1=n-r;omega
            rw [this];exact ih (by omega)
          obtain ⟨eqQ⟩:=(had j').2.1 p'
          have hm0:S.qam p' j'=0:=vcj j' (by show j.1 < n-(r+1);omega)
          have:ZSg (Fin (S.qam p' j') → S.Qq j') :=
            ⟨fun a b=>funext fun t=>Fin.elim0 (hm0 ▸ t)⟩
          rw [zeb];intro x hx
          have hq0:Submodule.Quotient.mk (⟨x,hx⟩:S.Qc p' j'.1) =
              (0:S.Qc p' j'.1 ⧸ _):=eqQ.injective (zEl _ _)
          have vai:x∈S.Qc p' (j'.1+1):=(zS0 (Submodule.comap (S.Qc p' j'.1).subtype (S.Qc p' (j'.1+1)))).mp hq0
          rwa [h1] at vai
      have:j.1+1=n-(n-(j.1+1)):=by omega
      rw [this];exact vb7 (n-(j.1+1)) (by omega)
    obtain ⟨eqQ⟩:=(had j).2.1 p'
    obtain ⟨φπ⟩:=hπ_iso p
    have vci:(S.Qc p' (j.1+1)).comap (S.Qc p' j.1).subtype = ⊥ :=
      eq_bot_iff.mpr fun x hx=>zSE ((zMb A).mp (vbd ▸ hx))
    let emb:(Fin (S.qam p' j) → S.Qq j) →ₗ[A] S.Inj ⟨(π p).1,by have:=(π p).2;omega⟩ :=
      φπ.toLinearMap.comp ((S.Qc p' j.1).subtype.comp
        (((Submodule.quotEquivOfEq _ _ vci).trans
          (Submodule.quotEquivOfEqBot _ rfl)).toLinearMap.comp eqQ.symm.toLinearMap))
    have vbp:Injective emb :=
      φπ.injective.comp (Subtype.val_injective.comp
        (((Submodule.quotEquivOfEq _ _ vci).trans
          (Submodule.quotEquivOfEqBot _ rfl)).injective.comp eqQ.symm.injective))
    have vfu:∃ x:S.Qq j,x≠0:=by
      by_contra vap;push Not at vap
      have:ZSg (S.Qq j):=⟨fun a b=>by rw [vap a,vap b]⟩
      have h0:=(S.qw _ (S.qar j)).mp inferInstance j;rw [S.qb7,S.qdq,(had j).1] at h0;exact z10 h0
    obtain ⟨xd,hxd⟩:=vfu
    obtain ⟨yd,_,hyd0,hydJ⟩:=qas (K:=K) (A:=A) hxd
    obtain ⟨t0,ht0⟩:∃ t,S.e t•yd≠0:=by
      by_contra h;push Not at h
      exact hyd0 (by rw [← one_smul A yd,← S.sum_e,zSm];simp [h])
    obtain ⟨ft0,hft0,_⟩:=S.qax hydJ ht0
    let q':Fin n:=⟨(π p).1,by have:=(π p).2;omega⟩
    have va1:∀ t:Fin n,(∃ f:S.Qf t →ₗ[A] S.Qq j,Injective f) →
        t=q':=fun t ⟨f,hf⟩=>by
      let idx0:Fin (S.qam p' j):=⟨0,vc4.2.2⟩
      let g:S.Qf t →ₗ[A] S.Inj q':=emb.comp
        { toFun:=fun v=>Pi.single idx0 (f v)
          map_add':=fun a b=>by rw [zMa,Pi.single_add]
          map_smul':=fun r a=>by rw [RingHom.id_apply,zMs,Pi.single_smul] }
      by_contra vbg
      have hg0:=zCA (fun k=>k ⟨1⟩) (S.qbm vbg g)
      have hf0:f ⟨1⟩=0:=by
        have:=zCf (vbp (hg0.trans (zMz emb).symm)) idx0
        simpa using this
      exact z10 (zCA Qf.val (hf (hf0.trans (zMz f).symm)))
    have vbh:t0=q':=va1 t0 ⟨ft0,hft0⟩
    have hm1:S.qam p' j=1:=by
      by_contra vf9
      have vis:1 ≤ S.qam p' j:=vc4.2.2
      let i0:Fin (S.qam p' j):=⟨0,zLL Nat.zero_lt_one vis⟩
      let i1:Fin (S.qam p' j):=⟨1,lt_of_le_of_ne vis (Ne.symm vf9)⟩
      have ⟨ft,hft⟩:∃ ft:S.Qf q' →ₗ[A] S.Qq j,Injective ft :=
        vbh ▸ (⟨ft0,hft0⟩:∃ f:S.Qf t0 →ₗ[A] S.Qq j,Injective f)
      let g0:S.Qf q' →ₗ[A] S.Inj q':=emb.comp
        { toFun:=fun v=>Pi.single i0 (ft v),
          map_add':=fun a b=>by rw [zMa,Pi.single_add],
          map_smul':=fun r a=>by rw [RingHom.id_apply,zMs,Pi.single_smul] }
      let g1:S.Qf q' →ₗ[A] S.Inj q':=emb.comp
        { toFun:=fun v=>Pi.single i1 (ft v),
          map_add':=fun a b=>by rw [zMa,Pi.single_add],
          map_smul':=fun r a=>by rw [RingHom.id_apply,zMs,Pi.single_smul] }
      obtain ⟨c0,hc0⟩:=S.qcp q' g0
      obtain ⟨c1,hc1⟩:=S.qcp q' g1
      have hc10:c1≠0:=fun h=>by
        have hg10:g1 ⟨1⟩=0:=by rw [hc1 ⟨1⟩,h,z0m];exact zMz _
        have:=zCf (vbp (hg10.trans (zMz emb).symm)) i1
        change (Pi.single i1 (ft ⟨1⟩):Fin (S.qam p' j) → S.Qq j) i1=0 at this;rw [zP1] at this
        exact z10 (zCA Qf.val (hft (this.trans (zMz ft).symm)))
      have heq:g0 ⟨c1⟩=g1 ⟨c0⟩:=by rw [hc0 ⟨c1⟩,hc1 ⟨c0⟩];simp [mul_comm]
      have hfn:=zCf (vbp heq) i0
      have hi01:i1≠i0:=fun h=>z10 (zCA Fin.val h)
      change (Pi.single i0 (ft ⟨c1⟩):Fin (S.qam p' j) → S.Qq j) i0 =
        (Pi.single i1 (ft ⟨c0⟩):Fin (S.qam p' j) → S.Qq j) i0 at hfn
      rw [zP1,zPN hi01.symm] at hfn;exact hc10 (zCA Qf.val (hft (hfn.trans (zMz ft).symm)))
    exact ⟨j,vc4.2.1,hm1,vcj,fun t =>
      ⟨va1 t,fun ht=>by subst ht;subst vbh;exact ⟨ft0,hft0⟩⟩⟩
  let jmax:Fin (n-1) → Fin n:=fun p=>zCh (vd5 p)
  have vak:=fun p=>zCS (vd5 p)
  have vcz:Injective jmax:=fun p1 p2 h=>by
    have h1:(∃ f:S.Qf ⟨(π p1).1,by have:=(π p1).2;omega⟩ →ₗ[A] S.Qq (jmax p1),Injective f) :=
      ((vak p1).2.2.2 _).mpr rfl
    rw [h] at h1
    have heq:(⟨(π p1).1,by have:=(π p1).2;omega⟩:Fin n)=⟨(π p2).1,by have:=(π p2).2;omega⟩ :=
      ((vak p2).2.2.2 _).mp h1
    exact π.injective (Fin.ext (Fin.mk.inj heq))
  have va4:∀ p:Fin (n-1),(jmax p).1=p.1+1:=by
    have ve6:∀ r:ℕ,(hr:r < n-1) → (jmax ⟨n-2-r,by omega⟩).1=n-1-r:=by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr
        let p:Fin (n-1):=⟨n-2-r,by omega⟩
        have hge:n-1-r ≤ (jmax p).1:=by have h0:n-2-r+1 ≤ (jmax p).1:=(vak p).1;omega
        have hup:=(jmax p).2
        by_contra vbg
        have hgt_j:n-1-r < (jmax p).1:=lt_of_le_of_ne hge (Ne.symm vbg)
        let r':ℕ:=n-1-(jmax p).1;have ve8:r'=n-1-(jmax p).1:=rfl
        have via:r' < r:=by omega
        have hih:=ih r' via (by omega)
        have heq:=vcz (Fin.ext (show (jmax ⟨n-2-r',by omega⟩).1=(jmax p).1 by omega))
        have hve:n-2-r'=n-2-r:=zCA Fin.val heq;omega
    intro p
    have:=p.2;have h1:=ve6 (n-2-p.1) (by omega)
    have hp:(⟨n-2-(n-2-p.1),by omega⟩:Fin (n-1))=p:=Fin.ext (show n-2-(n-2-p.1)=p.1 by omega)
    rw [hp] at h1;omega
  have vao:∀ i j:Fin n,
      S.qam i j=if j.1=i.1∨j.1=i.1+1 then 1 else 0:=fun i j=>by
    by_cases hlt:j.1 < i.1
    · rw [if_neg (by omega)];exact S.qbg hlt
    by_cases heq:j.1=i.1
    · rw [if_pos (Or.inl heq),show i=j from Fin.ext heq.symm];exact (had j).1
    have hip:i.1 < n-1:=by have:=j.2;omega
    let p:Fin (n-1):=⟨i.1,hip⟩
    have vir:jmax p=⟨i.1+1,by omega⟩:=Fin.ext (va4 p)
    by_cases h1:j.1=i.1+1
    · rw [if_pos (Or.inr h1),show j=jmax p from Fin.ext (h1.trans (va4 p).symm)]
      exact (vak p).2.1
    · rw [if_neg (by omega)]
      exact (vak p).2.2.1 j (by rw [va4 p];change i.1+1 < j.1;omega)
  have vd1:∀ q:Fin (n-1),
      ∃ k:Fin n,q.1+1 ≤ k.1∧S.q8 k ⟨q.1,zL1 q.2⟩=1 ∧
        (∀ k':Fin n,k.1 < k'.1 → S.q8 k' ⟨q.1,zL1 q.2⟩=0) ∧
        (∀ t:Fin n,(∃ f:S.Ql k →ₗ[A] S.Qf t,Surjective f) ↔
          t=⟨(π.symm q).1,by have:=(π.symm q).2;omega⟩):=fun q=>by
    let q':Fin n:=⟨q.1,zL1 q.2⟩
    let Sset:Finset (Fin n):=Finset.univ.filter fun k=>q.1+1 ≤ k.1∧1 ≤ S.q8 k q'
    have hne:Sset.Nonempty:=⟨⟨q.1+1,zL3 q.2⟩,
      Finset.mem_filter.mpr ⟨zMU _,le_refl _,vco q⟩⟩
    let k:Fin n:=Sset.max' hne
    have vcq:=Finset.mem_filter.mp (Finset.max'_mem Sset hne)
    have vcc:∀ k':Fin n,k.1 < k'.1 → S.q8 k' q'=0:=fun k' hk'=>by
      by_contra vdy
      exact not_le_of_gt hk' (Finset.le_max' Sset k'
        (Finset.mem_filter.mpr ⟨zMU _,by omega,by omega⟩))
    have vbf:S.Qd q' (k.1+1) = ⊤:=by
      have vb7:∀ r:ℕ,k.1+1 ≤ n-r → S.Qd q' (n-r) = ⊤:=fun r=>by
        induction r with
        | zero => intro _; simpa using S.qdl q'
        | succ r ih =>
          intro hr
          let k':Fin n:=⟨n-(r+1),by omega⟩
          have h1:S.Qd q' (k'.1+1) = ⊤ :=
            (show k'.1+1=n-r by show n-(r+1)+1=n-r;omega) ▸ ih (by omega)
          obtain ⟨eqS⟩:=(had k').2.2 q'
          have hl0:S.q8 k' q'=0:=vcc k' (by show k.1 < n-(r+1);omega)
          have:ZSg (Fin (S.q8 k' q') → S.Ql k') :=
            ⟨fun a b=>funext fun t=>Fin.elim0 (hl0 ▸ t)⟩
          rw [zet];intro φ _
          have vai : φ ∈ S.Qd q' (k'.1+1):=h1 ▸ zMT
          have hq0:Submodule.Quotient.mk (⟨φ,vai⟩:S.Qd q' (k'.1+1)) =
              (0:S.Qd q' (k'.1+1) ⧸ _):=eqS.injective (zEl _ _)
          exact (zS0 (Submodule.comap (S.Qd q' (k'.1+1)).subtype (S.Qd q' k'.1))).mp hq0
      rw [show k.1+1=n-(n-(k.1+1)) by omega]
      exact vb7 (n-(k.1+1)) (by omega)
    let p:Fin (n-1) := π.symm q
    let p':Fin n:=⟨p.1,zL1 p.2⟩
    obtain ⟨φp⟩:=hπ_iso p
    have hpq:(⟨(π p).1,by have:=(π p).2;omega⟩:Fin n)=q' :=
      Fin.ext (show (π p).1=q.1 from zCA Fin.val (π.apply_symm_apply q))
    let eI:S.Inj ⟨(π p).1,by have:=(π p).2;omega⟩ ≃ₗ[A] S.Inj q':=hpq ▸ LinearEquiv.refl A _
    let φpq:S.Qh p' ≃ₗ[A] S.Inj q' := φp.trans eI
    obtain ⟨eqS⟩:=(had k).2.2 q'
    let surj:S.Qh p' →ₗ[A] (Fin (S.q8 k q') → S.Ql k) :=
      let toTop:S.Qh p' →ₗ[A] S.Qd q' (k.1+1) :=
        { toFun:=fun x=>⟨φpq x,by rw [vbf];trivial⟩
          map_add':=fun a b=>zSE (zMa φpq a b)
          map_smul':=fun r a=>zSE (zMs φpq r a) }
      eqS.toLinearMap.comp ((Submodule.mkQ _).comp toTop)
    have vaj:Surjective surj :=
      eqS.surjective.comp fun y=>by
        obtain ⟨⟨φ,_⟩,rfl⟩:=zMS _ y;exact ⟨φpq.symm φ,by simp⟩
    have va7:∀ (t:Fin n) (g:S.Qh p' →ₗ[A] S.Qf t),
        g≠0 → t=p'∧∃ c:K,c≠0∧∀ x,g x=⟨c*(S.qey p' x).val⟩:=fun t g hg=>by
      have hgJ:∀ x∈jacobson A•(⊤ : ZSb A (S.Qh p')),g x=0:=fun x hx =>
        Submodule.smul_induction_on hx
          (fun r hr y _=>by
            rw [zMs];exact zCA Qf.mk (by
              show S.coord t r*(g y).val=0;rw [S.qal t hr,z0m]))
          (fun a b ha hb=>by rw [zMa,ha,hb,za0])
      let ep:S.Qh p':=⟨S.e p',S.e_idem p'⟩
      have vih:g ep≠0:=fun h0=>hg (zLE fun x=>by
        have van:x-algebraMap K A (S.coord p' x.1)•ep∈LinearMap.ker (S.qey p') :=
          zCA Qf.mk (by
            show S.coord p' (x.1-algebraMap K A (S.coord p' x.1)*S.e p')=0
            rw [zM3,zMm,zHC,S.qaj,if_pos rfl,zm1,Algebra.algebraMap_self,
              RingHom.id_apply,zsf])
        rw [S.qeo p'] at van
        have:=hgJ _ van
        rwa [zM3,zMs,h0,zs0,zb0] at this)
      have htp:t=p':=by
        by_contra vbg
        have:S.e p'•g ep=g ep:=by rw [← zMs];congr 1;exact zSE (S.e_idem p')
        have h0:S.e p'•g ep=0:=zCA Qf.mk (by
          show S.coord t (S.e p')*(g ep).val=0;rw [S.qaj,if_neg (Ne.symm vbg),z0m])
        exact vih (this.symm.trans h0)
      cases htp
      refine ⟨rfl,(g ep).val,fun h=>vih (match g ep,h with | ⟨_⟩,rfl=>rfl),fun x => ?_⟩
      have van:x-algebraMap K A (S.coord p' x.1)•ep ∈
          jacobson A•(⊤ : ZSb A (S.Qh p')):=by
        rw [← S.qeo p']
        exact zCA Qf.mk (by
          show S.coord p' (x.1-algebraMap K A (S.coord p' x.1)*S.e p')=0
          rw [zM3,zMm,zHC,S.qaj,if_pos rfl,zm1];simp)
      have:=hgJ _ van
      rw [zM3,zSZ,zMs] at this
      rw [this];exact zCA Qf.mk (by
        show S.coord p' (algebraMap K A (S.coord p' x.1))*(g ep).val=(g ep).val*S.coord p' x.1
        rw [zHC];change S.coord p' x.1 * _ = _;rw [zmc])
    have vex:∃ t0:Fin n,∃ f:S.Ql k →ₗ[A] S.Qf t0,Surjective f:=by
      have hntT:∃ y:S.Qr (S.Ql k),y≠0:=by
        by_contra h;push Not at h
        have:jacobson A•(⊤ : ZSb A (S.Ql k)) = ⊤ := eq_top_iff.mpr fun x _ =>
          (zS0 _).mp (h (Submodule.mkQ _ x))
        have:ZSg (S.Ql k):=q3 (K:=K) (A:=A) this
        have h0:=(S.qw _ (S.qj k)).mp inferInstance k;rw [S.qc7,(had k).1] at h0;exact z10 h0
      obtain ⟨y,hy⟩:=hntT
      have ⟨t0,ht0⟩:∃ t,S.e t•y≠0:=by
        by_contra h;push Not at h
        exact hy (by rw [← one_smul A y,← S.sum_e,zSm];simp [h])
      let _ : Module K (S.Qr (S.Ql k)) :=
        Module.compHom (S.Qr (S.Ql k)) (algebraMap K A)
      let yt:S.Qo t0 (S.Qr (S.Ql k)) :=
        ⟨S.e t0•y,by show S.e t0•(S.e t0•y) = _;rw [← mul_smul,S.e_idem]⟩
      have hyt:yt≠0:=fun h=>ht0 (zCA Subtype.val h)
      obtain ⟨lam0,hlam0⟩ :
          ∃ f:S.Qo t0 (S.Qr (S.Ql k)) →ₗ[K] K,f yt=1:=by
        let b:=Module.Basis.ofVectorSpace K (S.Qo t0 (S.Qr (S.Ql k)))
        have vdy:b.repr yt≠0:=fun h=>hyt (b.repr.injective (h.trans (zMz _).symm))
        obtain ⟨idx,hidx⟩:∃ idx,b.repr yt idx≠0:=by by_contra vap;push Not at vap;exact vdy (Finsupp.ext vap)
        exact ⟨(b.repr yt idx)⁻¹ • b.coord idx,zIC hidx⟩
      let JtopN:ZSb A (S.Ql k):=jacobson A • ⊤
      let f:S.Ql k →ₗ[A] S.Qf t0 :=
        { toFun:=fun z=>⟨lam0 ⟨S.e t0•JtopN.mkQ z,
            by show S.e t0 • _ = _;rw [← mul_smul,S.e_idem]⟩⟩
          map_add':=fun a b=>zCA Qf.mk
            ((zCA lam0 (zSE (by
              show S.e t0•JtopN.mkQ (a+b) =
                S.e t0•JtopN.mkQ a+S.e t0•JtopN.mkQ b
              rw [zMa,zsa]))).trans (zMa lam0 _ _))
          map_smul':=fun r a=>zCA Qf.mk (by
            have hJ0:∀ w∈jacobson A,w•JtopN.mkQ a =
                (0:S.Qr (S.Ql k)):=fun w hw=>by
              rw [← zMs];exact (zS0 _).mpr (zMM hw zMT)
            have van:=hJ0 _ (S.qaf r);rw [sub_smul,zSZ,zSm] at van
            have he:S.e t0•JtopN.mkQ (r•a) =
                algebraMap K A (S.coord t0 r)•(S.e t0•JtopN.mkQ a):=by
              rw [zMs,van,zSs,zF1 t0]
              · rw [← mul_smul,← zAs,← zAC,zAs,S.e_idem,mul_smul]
              · intro j _ hj;rw [← mul_smul,← zAs,← zAC,zAs,
                  S.e_orth hj.symm,zm0,z0s]
              · intro h;exact absurd (zMU t0) h
            have hpt:(⟨S.e t0•JtopN.mkQ (r•a),
                by show S.e t0 • _ = _;rw [← mul_smul,S.e_idem]⟩ :
                S.Qo t0 (S.Qr (S.Ql k))) =
                S.coord t0 r•⟨S.e t0•JtopN.mkQ a,
                  by show S.e t0 • _ = _;rw [← mul_smul,S.e_idem]⟩:=zSE he
            let Jtop:ZSb A (S.Ql k):=jacobson A • ⊤
            have vhs:lam0 ⟨S.e t0•Jtop.mkQ (r•a),
                by show S.e t0 • _ = _;rw [← mul_smul,S.e_idem]⟩ =
                S.coord t0 r*lam0 ⟨S.e t0•Jtop.mkQ a,
                  by show S.e t0 • _ = _;rw [← mul_smul,S.e_idem]⟩:=by
              rw [hpt,zMs,zEM]
            exact vhs) }
      refine ⟨t0,f,fun ⟨c⟩ => ?_⟩
      obtain ⟨z,hz⟩:=zMS JtopN y
      refine ⟨algebraMap K A c•z,zCA Qf.mk ?_⟩
      have hpt:(⟨S.e t0•JtopN.mkQ (algebraMap K A c•z),
          by show S.e t0 • _ = _;rw [← mul_smul,S.e_idem]⟩ :
          S.Qo t0 (S.Qr (S.Ql k)))=c•yt:=zSE (by
        show S.e t0 • _ = algebraMap K A c•(S.e t0•y);rw [zMs,hz,← mul_smul,← zAC,mul_smul])
      show lam0 _ = c;rw [hpt,zMs,hlam0,zEM,zm1]
    obtain ⟨t0,ft0,hft0⟩:=vex
    have va1:∀ t:Fin n,(∃ f:S.Ql k →ₗ[A] S.Qf t,Surjective f) →
        t=p':=fun t ⟨f,hf⟩=>by
      let i0:Fin (S.q8 k q'):=⟨0,vcq.2.2⟩
      let g:S.Qh p' →ₗ[A] S.Qf t:=f.comp ((LinearMap.proj i0).comp surj)
      have hg:g≠0:=fun h0=>by
        obtain ⟨z,hz⟩:=hf ⟨1⟩
        obtain ⟨x,hx⟩:=vaj (Pi.single i0 z)
        have:g x=⟨1⟩:=by simp [g,hx,hz]
        rw [h0] at this;exact z10 (zCA Qf.val this.symm)
      exact (va7 t g hg).1
    have vbh:t0=p':=va1 t0 ⟨ft0,hft0⟩
    have hl1:S.q8 k q'=1:=by
      by_contra vf9
      have vgr:0 < S.q8 k q':=vcq.2.2
      have hge2:2 ≤ S.q8 k q':=by omega
      let i0:Fin (S.q8 k q'):=⟨0,by omega⟩
      let i1:Fin (S.q8 k q'):=⟨1,by omega⟩
      let ft:S.Ql k →ₗ[A] S.Qf p':=vbh ▸ ft0
      have hft:Surjective ft:=by cases vbh;exact hft0
      obtain ⟨z1,hz1⟩:=hft ⟨1⟩
      let g0:S.Qh p' →ₗ[A] S.Qf p':=ft.comp ((LinearMap.proj i0).comp surj)
      let g1:S.Qh p' →ₗ[A] S.Qf p':=ft.comp ((LinearMap.proj i1).comp surj)
      have hg0:g0≠0:=fun h0=>by
        obtain ⟨x,hx⟩:=vaj (Pi.single i0 z1)
        have:g0 x=⟨1⟩:=by simp [g0,hx,hz1]
        rw [h0] at this;exact z10 (zCA Qf.val this.symm)
      obtain ⟨_,c0,hc0,hc0_eq⟩:=va7 p' g0 hg0
      obtain ⟨x1,hx1⟩:=vaj (Pi.single i1 z1)
      have hi10:i1≠i0:=fun h=>Nat.one_ne_zero (zCA Fin.val h)
      have hg0x:g0 x1=0:=by simp [g0,hx1,Pi.single_eq_of_ne hi10.symm]
      have vhe:g1 x1=⟨1⟩:=by simp [g1,hx1,hz1]
      have hg1:g1≠0:=fun h0=>by rw [h0] at vhe;exact z10 (zCA Qf.val vhe.symm)
      obtain ⟨_,c1,_,hc1_eq⟩:=va7 p' g1 hg1
      have hpt0:(S.qey p' x1).val=0 :=
        (mul_eq_zero.mp (zCA Qf.val ((hc0_eq x1).symm.trans hg0x))).resolve_left hc0
      have h10:=zCA Qf.val ((hc1_eq x1).symm.trans vhe);rw [hpt0,zm0] at h10;exact zero_ne_one h10
    exact ⟨k,vcq.2.1,hl1,vcc,fun t =>
      ⟨va1 t,fun ht=>by subst ht;subst vbh;exact ⟨ft0,hft0⟩⟩⟩
  let kmax:Fin (n-1) → Fin n:=fun q=>zCh (vd1 q)
  have vaq:=fun q=>zCS (vd1 q)
  have vc9:Injective kmax:=fun q1 q2 h=>by
    have h1:(∃ f:S.Ql (kmax q1) →ₗ[A] S.Qf ⟨(π.symm q1).1,by have:=(π.symm q1).2;omega⟩,Surjective f) :=
      ((vaq q1).2.2.2 _).mpr rfl
    rw [h] at h1
    have heq:(⟨(π.symm q1).1,by have:=(π.symm q1).2;omega⟩:Fin n)=⟨(π.symm q2).1,by have:=(π.symm q2).2;omega⟩ :=
      ((vaq q2).2.2.2 _).mp h1
    exact π.symm.injective (Fin.ext (Fin.mk.inj heq))
  have vbt:∀ q:Fin (n-1),(kmax q).1=q.1+1:=by
    have ve6:∀ r:ℕ,(hr:r < n-1) → (kmax ⟨n-2-r,by omega⟩).1=n-1-r:=by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ih =>
        intro hr
        let q:Fin (n-1):=⟨n-2-r,by omega⟩
        have hge:n-1-r ≤ (kmax q).1:=by have h0:n-2-r+1 ≤ (kmax q).1:=(vaq q).1;omega
        have hup:=(kmax q).2
        by_contra vbg
        have hgt_k:n-1-r < (kmax q).1:=lt_of_le_of_ne hge (Ne.symm vbg)
        let r':ℕ:=n-1-(kmax q).1;have ve8:r'=n-1-(kmax q).1:=rfl
        have hih:=ih r' (by omega) (by omega)
        have heq:=vc9 (Fin.ext (show (kmax ⟨n-2-r',by omega⟩).1=(kmax q).1 by omega))
        have hve:n-2-r'=n-2-r:=zCA Fin.val heq;omega
    intro q
    have:=q.2;have h1:=ve6 (n-2-q.1) (by omega)
    have hq:(⟨n-2-(n-2-q.1),by omega⟩:Fin (n-1))=q:=Fin.ext (show n-2-(n-2-q.1)=q.1 by omega)
    rw [hq] at h1;omega
  have vah:∀ j s:Fin n,
      S.q8 j s=if j.1=s.1∨j.1=s.1+1 then 1 else 0:=fun j s=>by
    by_cases hlt:j.1 < s.1
    · rw [if_neg (by omega)];exact S.qc5 hlt
    by_cases heq:j.1=s.1
    · rw [if_pos (Or.inl heq),show s=j from Fin.ext heq.symm,S.qdq];exact (had j).1
    have hsq:s.1 < n-1:=by have:=j.2;omega
    let q:Fin (n-1):=⟨s.1,hsq⟩
    by_cases h1:j.1=s.1+1
    · rw [if_pos (Or.inr h1),show j=kmax q from Fin.ext (h1.trans (vbt q).symm)]
      exact (vaq q).2.1
    · rw [if_neg (by omega)]
      exact (vaq q).2.2.1 j (by rw [vbt q];change s.1+1 < j.1;omega)
  have hπ_id:∀ p:Fin (n-1),π p=p:=fun p=>by
    have h1:(∃ f:S.Qf ⟨(π p).1,by have:=(π p).2;omega⟩ →ₗ[A] S.Qq (jmax p),Injective f) :=
      ((vak p).2.2.2 _).mpr rfl
    have vir:jmax p=⟨p.1+1,zL3 p.2⟩:=Fin.ext (va4 p);rw [vir] at h1;obtain ⟨f,hf⟩:=h1
    let p1:Fin n:=⟨p.1+1,zL3 p.2⟩
    let q':Fin n:=⟨(π p).1,by have:=(π p).2;omega⟩
    have hmq:1 ≤ S.q8 p1 q':=by
      rw [← S.qb7]
      have vam:=S.qcd (S.qar p1) f (Submodule.mkQ _) hf
        (zMS _) (zKM _) q'
      rw [S.qbh,if_pos rfl] at vam;omega
    rw [vah] at hmq
    have hor:p.1+1=(π p).1∨p.1+1=(π p).1+1:=by by_contra h;rw [if_neg h] at hmq;omega
    rcases hor with hbad | hgood
    · exfalso
      have hqp:q'=p1:=Fin.ext hbad.symm
      have ⟨f1,hf1⟩:∃ g:S.Qf p1 →ₗ[A] S.Qq p1,Injective g :=
        hqp ▸ (⟨f,hf⟩:∃ g:S.Qf q' →ₗ[A] S.Qq p1,Injective g)
      let dp1:S.Qq p1:=⟨S.qa p1 (S.e p1),
        by show S.qa p1 _ * _ = _;rw [← zMm,S.e_idem]⟩
      have vej:∀ y:S.Qq p1,∃ a:A,a•dp1=y:=fun y=>by
        obtain ⟨x,hx⟩:=zQS y.1
        exact ⟨x,zSE (by show S.qa p1 x * _ = y.1;rw [show S.qa p1 x=y.1 from hx,y.2])⟩
      have vdb:finrank K (S.Qo p1 (S.Qq p1))=1:=by change S.mult p1 (S.Qq p1)=1;rw [S.qb7,vah,if_pos (Or.inl rfl)]
      let _ : Module K (S.Qq p1):=Module.compHom (S.Qq p1) (algebraMap K A)
      have:FiniteDimensional K (S.Qq p1):=S.qar p1
      let v1:S.Qo p1 (S.Qq p1):=⟨f1 ⟨1⟩,by
        show S.e p1•f1 ⟨1⟩=f1 ⟨1⟩;rw [← zMs]
        exact zCA f1 (zCA Qf.mk (by
          show S.coord p1 (S.e p1)*1=1;rw [S.qaj,if_pos rfl,zm1]))⟩
      have hv1:v1≠0:=fun h=>z10 (zCA Qf.val
        (hf1 ((zCA Subtype.val h).trans (zMz f1).symm)))
      let vd:S.Qo p1 (S.Qq p1):=⟨dp1,zSE (by
        show S.qa p1 (S.e p1)*S.qa p1 (S.e p1) = _;rw [← zMm,S.e_idem])⟩
      have vg5:Submodule.span K ({v1}:Set (S.Qo p1 (S.Qq p1))) = ⊤ :=
        zEF ((zF3 hv1).trans vdb.symm)
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (vg5 ▸ zMT (x:=vd))
      have hdp:dp1=f1 ⟨c⟩:=by
        refine (zCA Subtype.val hc).symm.trans ?_
        show algebraMap K A c•f1 ⟨1⟩=f1 ⟨c⟩;rw [← zMs]
        exact zCA f1 (zCA Qf.mk (by
          show S.coord p1 (algebraMap K A c)*1=c;rw [zHC,zm1];rfl))
      have vfr:Surjective f1:=fun y=>by obtain ⟨a,rfl⟩:=vej y;rw [hdp,← zMs];exact ⟨a•⟨c⟩,rfl⟩
      have hmp:=S.qb1 (zLB f1 ⟨hf1,vfr⟩) ⟨p.1,zL1 p.2⟩
      rw [S.qbh,if_neg (fun h=>by have:=zCA Fin.val h;dsimp [p1] at this;omega),
        S.qb7,vah,if_pos (Or.inr rfl)] at hmp
      exact zero_ne_one hmp
    · exact Fin.ext (by omega)
  have veo:∀ s i:Fin n,
      finrank K (S.Qe s i)=∑ j:Fin n,S.qam i j*S.q8 j s:=fun s i=>by
    rw [← S.qfe]
    have vb7:∀ r:ℕ,r ≤ n →
        S.mult s (S.Qc i (n-r)) =
          ∑ j∈Finset.univ.filter (fun j:Fin n=>n-r ≤ j.1),
            S.qam i j*S.q8 j s:=fun r=>by
      induction r with
      | zero =>
        intro _;simp only [Nat.sub_zero]
        have:ZSg (S.Qc i n):=by rw [S.qbr];infer_instance
        have h0:S.mult s (S.Qc i n)=0 :=
          (S.qw _ (S.qf (S.Qc i n).subtype zVI
            (S.q7 i))).mp inferInstance s
        have hem:(Finset.univ.filter fun j:Fin n=>n ≤ j.1) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ => not_le_of_gt j.2
        rw [h0,hem,Finset.sum_empty]
      | succ r ih =>
        intro hr
        let j:Fin n:=⟨n-(r+1),by omega⟩
        let Nsub:ZSb A (S.Qc i j.1):=(S.Qc i (j.1+1)).comap (S.Qc i j.1).subtype
        have vam:=S.qcd
          (S.qf (S.Qc i j.1).subtype zVI (S.q7 i))
          (M1:=Nsub) Nsub.subtype Nsub.mkQ (zBI Nsub)
          (zMS Nsub)
          ((zKM Nsub).trans (zRS Nsub).symm) s
        have hN:S.mult s Nsub=S.mult s (S.Qc i (n-r)) :=
          S.qb1
            { toFun:=fun x=>⟨x.1.1,(show j.1+1=n-r by show n-(r+1)+1=n-r;omega) ▸ x.2⟩
              invFun:=fun (y:S.Qc i (n-r)) =>
                have hy:y.1∈S.Qc i (j.1+1) :=
                  (show n-r=j.1+1 by show n-r=n-(r+1)+1;omega) ▸ y.2
                ⟨⟨y.1,S.qau (Nat.le_succ j.1) hy⟩,hy⟩
              map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl
              left_inv:=fun _ => rfl,right_inv:=fun _ => rfl } s
        obtain ⟨eqQ⟩:=(had j).2.1 i
        have hQ:S.mult s (S.Qc i j.1⧸Nsub)=S.qam i j*S.q8 j s:=by
          rw [S.qb1 eqQ,S.qf3 _ (fun _ => S.qar j),zSc,
            zCU,zCF,zEM,S.qb7]
        have vhb:(Finset.univ.filter fun j':Fin n=>n-(r+1) ≤ j'.1) =
            insert j (Finset.univ.filter fun j':Fin n=>n-r ≤ j'.1):=by
          ext j';simp only [zMF,zMU,true_and,Finset.mem_insert]
          exact ⟨fun h=>if he:j'.1=n-(r+1) then Or.inl (Fin.ext he) else Or.inr (by omega),
            fun h=>h.elim (fun he=>by rw [he]) (fun _=>by omega)⟩
        have hnj:j ∉ Finset.univ.filter (fun j':Fin n=>n-r ≤ j'.1):=by
          simp only [zMF,zMU,true_and];change ¬ n-r ≤ n-(r+1);omega
        change S.mult s (S.Qc i j.1) = _;rw [vam,hN,ih (by omega),hQ,vhb,Finset.sum_insert hnj,zac]
    have h0:=vb7 n (le_refl n);simp only [Nat.sub_self] at h0
    have vgt:(Finset.univ.filter fun j:Fin n=>0 ≤ j.1)=univ :=
      Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
    rw [vgt] at h0
    have vbf:=S.qei (i:=i) (Nat.zero_le _)
    refine (S.qb1
      (
       { toFun:=fun x=>⟨x,vbf ▸ zMT⟩,invFun:=Subtype.val,
         map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl,
         left_inv:=fun _ => rfl,right_inv:=fun _ => rfl } :
        S.Qh i ≃ₗ[A] S.Qc i 0) s).trans (by rw [Nat.sub_self] at h0;exact h0)
  have vaa:∀ s i:Fin n,
      finrank K (S.Qe s i) =
        if s=i then (if i.1 < n-1 then 2 else 1)
        else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0:=fun s i=>by
    rw [veo];simp_rw [vao,vah]
    split_ifs with h1 h2 h3
    · subst h1
      let s1:Fin n:=⟨s.1+1,by omega⟩
      have vin:s≠s1:=fun h=>by have:=zCA Fin.val h;dsimp [s1] at this;omega
      rw [← zAE _ _ (zMU s),
        ← zAE _ _ (Finset.mem_erase.mpr ⟨vin.symm,zMU s1⟩)]
      have vfa:(if s.1=s.1∨s.1=s.1+1 then 1 else 0) *
          (if s.1=s.1∨s.1=s.1+1 then 1 else 0)=1:=by simp
      have vga:(if s1.1=s.1∨s1.1=s.1+1 then 1 else 0) *
          (if s1.1=s.1∨s1.1=s.1+1 then 1 else 0)=1:=by dsimp [s1];simp
      have vc6:∑ j∈(Finset.univ.erase s).erase s1,
          (if j.1=s.1∨j.1=s.1+1 then 1 else 0) *
          (if j.1=s.1∨j.1=s.1+1 then 1 else 0)=0 :=
        zFZ fun j hj=>by
          have hj1:j≠s1:=zNE hj
          have hj0:j≠s:=zNE (Finset.mem_of_mem_erase hj)
          have vee:¬ (j.1=s.1∨j.1=s.1+1):=fun h =>
            h.elim (fun h=>hj0 (Fin.ext h)) (fun h=>hj1 (Fin.ext h))
          rw [if_neg vee,z0m]
      rw [vfa,vga,vc6,za0]
    · subst h1
      rw [zF1 s]
      · simp
      · intro j _ hjs
        have:¬ (j.1=s.1∨j.1=s.1+1):=by have:=s.2;have:=j.2;have:j.1≠s.1:=fun h=>hjs (Fin.ext h);omega
        rw [if_neg this,z0m]
      · intro h;exact absurd (zMU s) h
    · rcases h3 with hsi | his
      · rw [zF1 i]
        · simp [hsi]
        · intro j _ hji
          by_cases h1':j.1=i.1∨j.1=i.1+1
          · have:¬ (j.1=s.1∨j.1=s.1+1):=by
              have:j.1≠i.1:=fun h=>hji (Fin.ext h);omega
            rw [if_neg this,zm0]
          · rw [if_neg h1',z0m]
        · intro h;exact absurd (zMU i) h
      · rw [zF1 s]
        · simp [his]
        · intro j _ hjs
          by_cases h1':j.1=i.1∨j.1=i.1+1
          · have:¬ (j.1=s.1∨j.1=s.1+1):=by
              have:j.1≠s.1:=fun h=>hjs (Fin.ext h);omega
            rw [if_neg this,zm0]
          · rw [if_neg h1',z0m]
        · intro h;exact absurd (zMU s) h
    · refine zFZ fun j _ => ?_
      have vbg:s.1≠i.1:=fun h=>h1 (Fin.ext h)
      by_cases h1':j.1=i.1∨j.1=i.1+1
      · rw [if_neg (show ¬ (j.1=s.1∨j.1=s.1+1) by omega),zm0]
      · rw [if_neg h1',z0m]
  refine ⟨vao,vah,fun q => ?_,vaa⟩
  obtain ⟨φq⟩:=hπ_iso q
  have hπq:(⟨(π q).1,by have:=(π q).2;omega⟩:Fin n)=⟨q.1,zL1 q.2⟩ :=
    Fin.ext (show (π q).1=q.1 from zCA Fin.val (hπ_id q))
  exact ⟨hπq ▸ φq⟩
end Qb
structure Qa (K:Type) (n:ℕ):Type where
  fe:Fin n → K
  fa:Fin (n-1) → K
  fb:Fin (n-1) → K
  fc:Fin (n-1) → K
namespace Qa
variable {K:Type} [Field K] {n:ℕ}
omit [Field K] in
lemma ext_iff' (x y:Qa K n) :
    x=y↔x.fe=y.fe∧x.fa=y.fa∧x.fb=y.fb∧x.fc=y.fc:=by
  cases x;cases y;simp
instance instGroup:ZAG (Qa K n) where
  zero:=⟨0,0,0,0⟩
  add x y:=⟨x.fe+y.fe,x.fa+y.fa,x.fb+y.fb,x.fc+y.fc⟩
  neg x:=⟨-x.fe,-x.fa,-x.fb,-x.fc⟩
  sub x y:=⟨x.fe-y.fe,x.fa-y.fa,x.fb-y.fb,x.fc-y.fc⟩
  nsmul k x:=⟨k•x.fe,k•x.fa,k•x.fb,k•x.fc⟩
  zsmul k x:=⟨k•x.fe,k•x.fa,k•x.fb,k•x.fc⟩
  add_assoc a b c:=by rw [ext_iff'];exact ⟨zaa _ _ _,zaa _ _ _,zaa _ _ _,zaa _ _ _⟩
  zero_add a:=by rw [ext_iff'];exact ⟨z0a _,z0a _,z0a _,z0a _⟩
  add_zero a:=by rw [ext_iff'];exact ⟨za0 _,za0 _,za0 _,za0 _⟩
  add_comm a b:=by rw [ext_iff'];exact ⟨zac _ _,zac _ _,zac _ _,zac _ _⟩
  neg_add_cancel a:=by rw [ext_iff'];exact ⟨neg_add_cancel _,neg_add_cancel _,neg_add_cancel _,neg_add_cancel _⟩
  sub_eq_add_neg a b:=by rw [ext_iff'];exact ⟨sub_eq_add_neg _ _,sub_eq_add_neg _ _,sub_eq_add_neg _ _,sub_eq_add_neg _ _⟩
  nsmul_zero a:=by rw [ext_iff'];exact ⟨z0s ℕ _,z0s ℕ _,z0s ℕ _,z0s ℕ _⟩
  nsmul_succ k a:=by rw [ext_iff'];exact ⟨succ_nsmul _ _,succ_nsmul _ _,succ_nsmul _ _,succ_nsmul _ _⟩
  zsmul_zero' a:=by rw [ext_iff'];exact ⟨z0s ℤ _,z0s ℤ _,z0s ℤ _,z0s ℤ _⟩
  zsmul_succ' k a:=by rw [ext_iff'];exact ⟨SubNegMonoid.zsmul_succ' _ _,SubNegMonoid.zsmul_succ' _ _,SubNegMonoid.zsmul_succ' _ _,SubNegMonoid.zsmul_succ' _ _⟩
  zsmul_neg' k a:=by rw [ext_iff'];exact ⟨SubNegMonoid.zsmul_neg' _ _,SubNegMonoid.zsmul_neg' _ _,SubNegMonoid.zsmul_neg' _ _,SubNegMonoid.zsmul_neg' _ _⟩
def qe (x y:Qa K n):Qa K n where
  fe i:=x.fe i*y.fe i
  fa p:=x.fe ⟨p.1,zL1 p.2⟩*y.fa p +
          x.fa p*y.fe ⟨p.1+1,zL3 p.2⟩
  fb p:=x.fe ⟨p.1+1,zL3 p.2⟩*y.fb p +
          x.fb p*y.fe ⟨p.1,zL1 p.2⟩
  fc p:=x.fe ⟨p.1,zL1 p.2⟩*y.fc p +
          x.fc p*y.fe ⟨p.1,zL1 p.2⟩ +
          x.fa p*y.fb p +
          (if hp:0 < p.1 then x.fb ⟨p.1-1,by have:=p.2;omega⟩ *
            y.fa ⟨p.1-1,by have:=p.2;omega⟩ else 0)
lemma qf7:(0:Qa K n).fe=0∧(0:Qa K n).fa=0 ∧
    (0:Qa K n).fb=0∧(0:Qa K n).fc=0:=⟨rfl,rfl,rfl,rfl⟩
lemma qed:(0:Qa K n).fe=0:=rfl
lemma qeg:(0:Qa K n).fa=0:=rfl
lemma qeh:(0:Qa K n).fb=0:=rfl
lemma qef:(0:Qa K n).fc=0:=rfl
lemma qaq (x y:Qa K n):(x+y).fe=x.fe+y.fe∧(x+y).fa=x.fa+y.fa ∧
    (x+y).fb=x.fb+y.fb∧(x+y).fc=x.fc+y.fc:=⟨rfl,rfl,rfl,rfl⟩
lemma qgd (x y z:Qa K n):qe (qe x y) z=qe x (qe y z):=by
  rw [ext_iff']
  refine ⟨funext fun _ => zAs _ _ _,funext fun _=>by dsimp only [qe];ring,
    funext fun _=>by dsimp only [qe];ring,funext fun p => ?_⟩
  dsimp only [qe];split_ifs with hp
  · have heq:(⟨p.1-1+1,by have:=p.2;omega⟩:Fin n)=⟨p.1,zL1 p.2⟩ :=
      Fin.ext (show p.1-1+1=p.1 by omega)
    rw [heq];ring
  · ring
instance instRing:Ring (Qa K n) :=
  { (inferInstance:ZAG (Qa K n)) with
    one:=⟨fun _ => 1,0,0,0⟩
    mul:=qe
    mul_assoc:=qgd
    one_mul:=fun x=>by rw [ext_iff'];refine ⟨funext fun _ => z1m _,
      funext fun _=>by show 1 * _ + 0 * _ = _;ring,
      funext fun _=>by show 1 * _ + 0 * _ = _;ring,
      funext fun p=>by show (1:K)*x.fc p+0 * _ + 0 * _ + (if hp:0 < p.1 then 0 * _ else 0)=x.fc p;split_ifs <;> ring⟩
    mul_one:=fun x=>by rw [ext_iff'];refine ⟨funext fun _ => zm1 _,
      funext fun _=>by show _ * 0 + _ * 1 = _;ring,
      funext fun _=>by show _ * 0 + _ * 1 = _;ring,
      funext fun p=>by show _ * (0:K)+x.fc p*1 + _ * 0+(if hp:0 < p.1 then _ * 0 else 0)=x.fc p;split_ifs <;> ring⟩
    left_distrib:=fun x y z=>by rw [ext_iff'];refine ⟨funext fun _ => zma _ _ _,
      funext fun _=>by show (qe x (y+z)).fa _ = (qe x y).fa _ + (qe x z).fa _;dsimp only [qe];simp only [qaq,zPA];ring,
      funext fun _=>by show (qe x (y+z)).fb _ = (qe x y).fb _ + (qe x z).fb _;dsimp only [qe];simp only [qaq,zPA];ring,
      funext fun _=>by show (qe x (y+z)).fc _ = (qe x y).fc _ + (qe x z).fc _;dsimp only [qe];simp only [qaq,zPA];split_ifs <;> ring⟩
    right_distrib:=fun x y z=>by rw [ext_iff'];refine ⟨funext fun _ => zam _ _ _,
      funext fun _=>by show (qe (x+y) z).fa _ = (qe x z).fa _ + (qe y z).fa _;dsimp only [qe];simp only [qaq,zPA];ring,
      funext fun _=>by show (qe (x+y) z).fb _ = (qe x z).fb _ + (qe y z).fb _;dsimp only [qe];simp only [qaq,zPA];ring,
      funext fun _=>by show (qe (x+y) z).fc _ = (qe x z).fc _ + (qe y z).fc _;dsimp only [qe];simp only [qaq,zPA];split_ifs <;> ring⟩
    zero_mul:=fun x=>by rw [ext_iff'];refine ⟨funext fun _ => z0m _,
      funext fun _=>by show 0 * _ + 0 * _ = 0;ring,
      funext fun _=>by show 0 * _ + 0 * _ = 0;ring,
      funext fun p=>by show (0:K) * _ + 0 * _ + 0 * _ + (if hp:0 < p.1 then 0 * _ else 0)=0;split_ifs <;> ring⟩
    mul_zero:=fun x=>by rw [ext_iff'];refine ⟨funext fun _ => zm0 _,
      funext fun _=>by show _ * 0 + _ * 0=0;ring,
      funext fun _=>by show _ * 0 + _ * 0=0;ring,
      funext fun p=>by show _ * (0:K) + _ * 0 + _ * 0+(if hp:0 < p.1 then _ * 0 else 0)=0;split_ifs <;> ring⟩
    natCast:=fun k=>⟨fun _ => (k:K),0,0,0⟩
    natCast_zero:=by rw [ext_iff'];exact ⟨funext fun _ => Nat.cast_zero,rfl,rfl,rfl⟩
    natCast_succ:=fun k=>by rw [ext_iff'];exact ⟨funext fun _ => Nat.cast_succ k,(za0 0).symm,(za0 0).symm,(za0 0).symm⟩
    intCast:=fun k=>⟨fun _ => (k:K),0,0,0⟩
    intCast_ofNat:=fun k=>by rw [ext_iff'];exact ⟨funext fun _ => Int.cast_natCast k,rfl,rfl,rfl⟩
    intCast_negSucc:=fun k=>by rw [ext_iff'];exact ⟨funext fun _ => Int.cast_negSucc k,neg_zero.symm,neg_zero.symm,neg_zero.symm⟩ }
lemma mul_def (x y:Qa K n):x*y=qe x y:=rfl
instance qf5:Module K (Qa K n) where
  smul c x:=⟨c•x.fe,c•x.fa,c•x.fb,c•x.fc⟩
  one_smul _:=by rw [ext_iff'];exact ⟨one_smul _ _,one_smul _ _,one_smul _ _,one_smul _ _⟩
  mul_smul _ _ _:=by rw [ext_iff'];exact ⟨mul_smul _ _ _,mul_smul _ _ _,mul_smul _ _ _,mul_smul _ _ _⟩
  smul_zero c:=by rw [ext_iff'];exact ⟨zs0 c,zs0 c,zs0 c,zs0 c⟩
  smul_add c _ _:=by rw [ext_iff'];exact ⟨zsa c _ _,zsa c _ _,zsa c _ _,zsa c _ _⟩
  add_smul _ _ _:=by rw [ext_iff'];exact ⟨zas _ _ _,zas _ _ _,zas _ _ _,zas _ _ _⟩
  zero_smul _:=by rw [ext_iff'];exact ⟨z0s K _,z0s K _,z0s K _,z0s K _⟩
lemma q5 (c:K) (x:Qa K n):(c•x).fe=c•x.fe∧(c•x).fa=c•x.fa ∧
    (c•x).fb=c•x.fb∧(c•x).fc=c•x.fc:=⟨rfl,rfl,rfl,rfl⟩
lemma qf1 (c:K) (x:Qa K n):(c•x).fe=c•x.fe:=rfl
lemma qgf (c:K) (x:Qa K n):(c•x).fa=c•x.fa:=rfl
lemma qgs (c:K) (x:Qa K n):(c•x).fb=c•x.fb:=rfl
instance instAlgebra:Algebra K (Qa K n) :=
  Algebra.ofModule
    (fun c x y=>by rw [ext_iff'];refine ⟨funext fun _ => zAs c _ _,
      funext fun _=>by simp only [mul_def,qe,q5,zPM,zEM];ring,
      funext fun _=>by simp only [mul_def,qe,q5,zPM,zEM];ring,
      funext fun _=>by simp only [mul_def,qe,q5,zPM,zEM];split_ifs <;> ring⟩)
    (fun c x y=>by rw [ext_iff'];refine ⟨funext fun _ => mul_left_comm _ c _,
      funext fun _=>by simp only [mul_def,qe,q5,zPM,zEM];ring,
      funext fun _=>by simp only [mul_def,qe,q5,zPM,zEM];ring,
      funext fun _=>by simp only [mul_def,qe,q5,zPM,zEM];split_ifs <;> ring⟩)
def qds:Qa K n →ₗ[K]
    (Fin n → K) × (Fin (n-1) → K) × (Fin (n-1) → K) × (Fin (n-1) → K) where
  toFun x:=(x.fe,x.fa,x.fb,x.fc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
instance instFD:FiniteDimensional K (Qa K n) :=
  FiniteDimensional.of_injective qds fun x y h=>by cases x;cases y;cases h;rfl
lemma finrank_eq:finrank K (Qa K n)=n+3*(n-1):=by
  have heq:=zLF
    (
     { qds (K:=K) (n:=n) with
       invFun:=fun t=>⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩
       left_inv:=fun x=>by cases x;rfl
       right_inv:=fun _ => rfl } :
      Qa K n ≃ₗ[K] (Fin n → K) × (Fin (n-1) → K) × (Fin (n-1) → K) × (Fin (n-1) → K))
  rw [heq,Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,
    Module.finrank_fin_fun,Module.finrank_fin_fun];omega
def mkE (i:Fin n):Qa K n:=by classical exact ⟨Pi.single i 1,0,0,0⟩
def mkA (p:Fin (n-1)):Qa K n:=by classical exact ⟨0,Pi.single p 1,0,0⟩
def mkB (p:Fin (n-1)):Qa K n:=by classical exact ⟨0,0,Pi.single p 1,0⟩
def mkC (p:Fin (n-1)):Qa K n:=by classical exact ⟨0,0,0,Pi.single p 1⟩
lemma qdd (p:Fin (n-1)):(mkA p:Qa K n)*mkB p=mkC p:=by
  classical
  rw [ext_iff'];refine ⟨funext fun _=>by simp [mul_def,mkA,mkB,mkC,qe],
    funext fun _=>by simp [mul_def,mkA,mkB,mkC,qe],
    funext fun _=>by simp [mul_def,mkA,mkB,mkC,qe],funext fun q => ?_⟩
  change (0:K)*0+0*0+(Pi.single p (1:K):Fin (n-1) → K) q *
    (Pi.single p (1:K):Fin (n-1) → K) q+(if hp:0 < q.1 then 0*0 else 0) =
    (Pi.single p (1:K):Fin (n-1) → K) q
  split_ifs <;> by_cases h:q=p <;> simp [h]
lemma qc9 (x:Qa K n) :
    x=(∑ i,x.fe i•mkE i)+(∑ p,x.fa p•mkA p) +
        (∑ p,x.fb p•mkB p)+(∑ p,x.fc p•mkC p):=by
  classical
  have ht:qds x=qds ((∑ i,x.fe i•mkE i)+(∑ p,x.fa p•mkA p) +
      (∑ p,x.fb p•mkB p)+(∑ p,x.fc p•mkC p)):=by
    simp only [zMa,map_sum,zMs,qds,mkE,mkA,mkB,mkC,
      zCM,zAH]
    refine Prod.ext (funext fun i=>by simp [Prod.fst_sum,Finset.sum_apply,Pi.single_apply])
      (Prod.ext (funext fun p=>by simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply])
      (Prod.ext (funext fun p=>by simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply])
                (funext fun p=>by simp [Prod.snd_sum,Finset.sum_apply,Pi.single_apply])))
  cases x;injection ht with h1 h2;injection h2 with h2 h3;injection h3 with h3 h4
  rw [ext_iff'];exact ⟨h1,h2,h3,h4⟩
noncomputable def qfm (hn:2 ≤ n) :
    ZSF K n ≃ₐ[K] Qa K n:=by
  classical
  let gMap:ZBG n → Qa K n
    | .e i => mkE i
    | .a p => mkA p
    | .b p => mkB p
  let fHom:FreeAlgebra K (ZBG n) →ₐ[K] Qa K n:=FreeAlgebra.lift K gMap
  have ve4:∀ x y,ZBR K n x y → fHom x=fHom y:=by
    intro x y hr
    cases hr with
    | sum_e =>
      simp only [fHom,map_sum,zFL,gMap,map_one]
      have:=(qc9 (1:Qa K n)).symm
      simpa [show (1:Qa K n).fe=fun _ => 1 from rfl,
        qed,qeg,qeh,qef,show (1:Qa K n).fa=0 from rfl,show (1:Qa K n).fb=0 from rfl,
        show (1:Qa K n).fc=0 from rfl] using this
    | e_mul_self i =>
      simp only [fHom,zMm,zFL,gMap]
      rw [ext_iff'];refine ⟨funext fun j=>by by_cases h:j=i <;> simp [mul_def,mkE,qe,h],
        funext fun _=>by simp [mul_def,mkE,qe],funext fun _=>by simp [mul_def,mkE,qe],
        funext fun _=>by simp only [mul_def,mkE,qe];split_ifs <;> simp⟩
    | e_mul_ne i j hij =>
      simp only [fHom,zMm,zFL,gMap,zMz]
      rw [ext_iff',qed,qeg,qeh,qef];refine ⟨funext fun k=>by
          by_cases h1:k=i
          · subst h1;simp [mul_def,mkE,qe,hij]
          · simp [mul_def,mkE,qe,h1],
        funext fun _=>by simp [mul_def,mkE,qe],funext fun _=>by simp [mul_def,mkE,qe],
        funext fun _=>by simp only [mul_def,mkE,qe];split_ifs <;> simp⟩
    | e_mul_a p hp =>
      simp only [fHom,zMm,zFL,gMap]
      rw [ext_iff'];refine ⟨funext fun _=>by simp [mul_def,mkE,mkA,qe],
        funext fun q=>by by_cases h:q=p <;> simp [mul_def,mkE,mkA,qe,h],
        funext fun _=>by simp [mul_def,mkE,mkA,qe],
        funext fun _=>by simp only [mul_def,mkE,mkA,qe];split_ifs <;> simp⟩
    | a_mul_e p hp =>
      simp only [fHom,zMm,zFL,gMap]
      rw [ext_iff'];refine ⟨funext fun _=>by simp [mul_def,mkE,mkA,qe],
        funext fun q=>by by_cases h:q=p <;> simp [mul_def,mkE,mkA,qe,h],
        funext fun _=>by simp [mul_def,mkE,mkA,qe],
        funext fun _=>by simp only [mul_def,mkE,mkA,qe];split_ifs <;> simp⟩
    | e_mul_b p hp =>
      simp only [fHom,zMm,zFL,gMap]
      rw [ext_iff'];refine ⟨funext fun _=>by simp [mul_def,mkE,mkB,qe],
        funext fun _=>by simp [mul_def,mkE,mkB,qe],
        funext fun q=>by by_cases h:q=p <;> simp [mul_def,mkE,mkB,qe,h],
        funext fun _=>by simp only [mul_def,mkE,mkB,qe];split_ifs <;> simp⟩
    | b_mul_e p hp =>
      simp only [fHom,zMm,zFL,gMap]
      rw [ext_iff'];refine ⟨funext fun _=>by simp [mul_def,mkE,mkB,qe],
        funext fun _=>by simp [mul_def,mkE,mkB,qe],
        funext fun q=>by by_cases h:q=p <;> simp [mul_def,mkE,mkB,qe,h],
        funext fun _=>by simp only [mul_def,mkE,mkB,qe];split_ifs <;> simp⟩
    | a_mul_a p q _ =>
      simp only [fHom,zMm,zFL,gMap,zMz]
      rw [ext_iff',qed,qeg,qeh,qef];refine ⟨by ext;simp [mul_def,mkA,qe],by ext;simp [mul_def,mkA,qe],
        by ext;simp [mul_def,mkA,qe],funext fun _=>by simp only [mul_def,mkA,qe];split_ifs <;> simp⟩
    | b_mul_b p q _ =>
      simp only [fHom,zMm,zFL,gMap,zMz]
      rw [ext_iff',qed,qeg,qeh,qef];refine ⟨by ext;simp [mul_def,mkB,qe],by ext;simp [mul_def,mkB,qe],
        by ext;simp [mul_def,mkB,qe],funext fun _=>by simp only [mul_def,mkB,qe];split_ifs <;> simp⟩
    | mesh p q hpq =>
      simp only [fHom,zMm,zFL,gMap,qdd]
      rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkB,mkC,qe],
        by ext;simp [mul_def,mkA,mkB,mkC,qe],by ext;simp [mul_def,mkA,mkB,mkC,qe],
        funext fun r => ?_⟩
      change (0:K)*0+0*0+0*0 +
        (if hr:0 < r.1 then (Pi.single p (1:K):Fin (n-1) → K) ⟨r.1-1,by omega⟩ *
          (Pi.single p (1:K):Fin (n-1) → K) ⟨r.1-1,by omega⟩ else 0) =
        (Pi.single q (1:K):Fin (n-1) → K) r
      split_ifs with hr
      · by_cases hrq:r=q
        · subst hrq
          have:(⟨r.1-1,by omega⟩:Fin (n-1))=p:=Fin.ext (show r.1-1=p.1 by omega)
          simp [this]
        · have:(⟨r.1-1,by omega⟩:Fin (n-1))≠p:=fun h =>
            hrq (Fin.ext (by have:=zCA Fin.val h;dsimp at this;omega))
          simp [hrq,this]
      · have hrq:r≠q:=fun h=>hr (by rw [h];omega)
        simp [hrq]
    | last_cycle p hp =>
      simp only [fHom,zMm,zFL,gMap,zMz]
      rw [ext_iff',qed,qeg,qeh,qef];refine ⟨by ext;simp [mul_def,mkA,mkB,qe],by ext;simp [mul_def,mkA,mkB,qe],
        by ext;simp [mul_def,mkA,mkB,qe],funext fun r => ?_⟩
      change (0:K)*0+0*0+0*0 +
        (if hr:0 < r.1 then (Pi.single p (1:K):Fin (n-1) → K) ⟨r.1-1,by omega⟩ *
          (Pi.single p (1:K):Fin (n-1) → K) ⟨r.1-1,by omega⟩ else 0)=0
      split_ifs with hr
      · have hne:(⟨r.1-1,by omega⟩:Fin (n-1))≠p:=fun h=>by
          have hv:r.1-1=p.1:=zCA Fin.val h;have:=r.2;omega
        simp [hne]
      · simp
  let Φ : ZSF K n →ₐ[K] Qa K n :=
    RingQuot.liftAlgHom K ⟨fHom,ve4⟩
  have hΦ_surj:Surjective Φ:=fun x=>by
    let R:=AlgHom.range Φ
    suffices x∈R by obtain ⟨w,hw⟩:=this;exact ⟨w,hw⟩
    have hg:∀ g,gMap g∈R:=fun g =>
      ⟨RingQuot.mkAlgHom K _ (zFI K g),by
        change (RingQuot.liftAlgHom K ⟨fHom,ve4⟩) _ = _
        rw [RingQuot.liftAlgHom_mkAlgHom_apply];exact zFL gMap g⟩
    rw [qc9 x]
    refine R.add_mem (R.add_mem (R.add_mem ?_ ?_) ?_) ?_
    · exact Subalgebra.sum_mem R fun i _ => R.smul_mem (hg (.e i)) _
    · exact Subalgebra.sum_mem R fun p _ => R.smul_mem (hg (.a p)) _
    · exact Subalgebra.sum_mem R fun p _ => R.smul_mem (hg (.b p)) _
    · exact Subalgebra.sum_mem R fun p _ =>
        R.smul_mem (qdd (K:=K) p ▸ R.mul_mem (hg (.a p)) (hg (.b p))) _
  let mkg:ZBG n → ZSF K n :=
    fun g=>RingQuot.mkAlgHom K _ (zFI K g)
  let Ψ : Qa K n →ₗ[K] ZSF K n :=
    { toFun:=fun x =>
        (∑ i,x.fe i•mkg (.e i))+(∑ p,x.fa p•mkg (.a p)) +
        (∑ p,x.fb p•mkg (.b p))+(∑ p,x.fc p•(mkg (.a p)*mkg (.b p)))
      map_add':=fun x y=>by simp only [qaq,zPA,zas,zSD];abel
      map_smul':=fun c x=>by simp only [q5,zPM,zEM,zSs,zsa,mul_smul];abel }
  have vay:∀ x y,ZBR K n x y →
      RingQuot.mkAlgHom K (ZBR K n) x=RingQuot.mkAlgHom K (ZBR K n) y :=
    fun _ _ h=>RingQuot.mkAlgHom_rel K h
  have hΨ_one : Ψ 1=1:=by
    have hs:(∑ i,mkg (.e i))=1:=by simpa [mkg,map_sum] using vay _ _ SchurBlockRel.sum_e
    change (∑ i,(1:K)•mkg (.e i))+(∑ p,(0:K)•mkg (.a p)) +
      (∑ p,(0:K)•mkg (.b p))+(∑ p,(0:K) • _)=1
    simp [hs]
  have hΦΨ : ∀ x,Φ (Ψ x)=x:=fun x=>by
    have hg:∀ g,Φ (mkg g)=gMap g:=fun g=>by
      change (RingQuot.liftAlgHom K ⟨fHom,ve4⟩) _ = _
      rw [RingQuot.liftAlgHom_mkAlgHom_apply];exact zFL gMap g
    simp only [Ψ,zCM,zAH,zMa,map_sum,zMs,zMm,hg,
      gMap,qdd]
    exact (qc9 x).symm
  have hΨ_mul:∀ x y:Qa K n,Ψ (x*y) = Ψ x * Ψ y:=by
    have hea:∀ (i:Fin n) (p:Fin (n-1)),
        mkg (.e i)*mkg (.a p)=if i.1=p.1 then mkg (.a p) else 0:=fun i p=>by
      have h1:mkg (.e ⟨p.1,zL1 p.2⟩)*mkg (.a p)=mkg (.a p):=by
        simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_a p (by omega))
      split_ifs with h
      · rwa [show i=⟨p.1,zL1 p.2⟩ from Fin.ext h]
      · have h0:mkg (.e i)*mkg (.e ⟨p.1,zL1 p.2⟩)=0:=by
          simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_ne _ _ fun he=>h (zCA Fin.val he))
        rw [← h1,← zAs,h0,z0m]
    have hae:∀ (p:Fin (n-1)) (i:Fin n),
        mkg (.a p)*mkg (.e i)=if i.1=p.1+1 then mkg (.a p) else 0:=fun p i=>by
      have h1:mkg (.a p)*mkg (.e ⟨p.1+1,zL3 p.2⟩)=mkg (.a p):=by
        simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.a_mul_e p (by omega))
      split_ifs with h
      · rwa [show i=⟨p.1+1,zL3 p.2⟩ from Fin.ext h]
      · have h0:mkg (.e ⟨p.1+1,zL3 p.2⟩)*mkg (.e i)=0:=by
          simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_ne _ _ fun he=>h (zCA Fin.val he).symm)
        rw [← h1,zAs,h0,zm0]
    have heb:∀ (i:Fin n) (p:Fin (n-1)),
        mkg (.e i)*mkg (.b p)=if i.1=p.1+1 then mkg (.b p) else 0:=fun i p=>by
      have h1:mkg (.e ⟨p.1+1,zL3 p.2⟩)*mkg (.b p)=mkg (.b p):=by
        simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_b p (by omega))
      split_ifs with h
      · rwa [show i=⟨p.1+1,zL3 p.2⟩ from Fin.ext h]
      · have h0:mkg (.e i)*mkg (.e ⟨p.1+1,zL3 p.2⟩)=0:=by
          simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_ne _ _ fun he=>h (zCA Fin.val he))
        rw [← h1,← zAs,h0,z0m]
    have hbe:∀ (p:Fin (n-1)) (i:Fin n),
        mkg (.b p)*mkg (.e i)=if i.1=p.1 then mkg (.b p) else 0:=fun p i=>by
      have h1:mkg (.b p)*mkg (.e ⟨p.1,zL1 p.2⟩)=mkg (.b p):=by
        simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.b_mul_e p (by omega))
      split_ifs with h
      · rwa [show i=⟨p.1,zL1 p.2⟩ from Fin.ext h]
      · have h0:mkg (.e ⟨p.1,zL1 p.2⟩)*mkg (.e i)=0:=by
          simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_ne _ _ fun he=>h (zCA Fin.val he).symm)
        rw [← h1,zAs,h0,zm0]
    have hee:∀ i j:Fin n,mkg (.e i)*mkg (.e j)=if i=j then mkg (.e i) else 0:=fun i j=>by
      split_ifs with h
      · subst h;simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_self i)
      · simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.e_mul_ne i j h)
    have haa:∀ p q,mkg (.a p)*mkg (.a q)=0:=fun p q=>by
      by_cases h:q.1=p.1+1
      · simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.a_mul_a p q h)
      · rw [← (hae p ⟨p.1+1,Nat.succ_lt_of_lt_pred p.2⟩).trans (if_pos rfl),
          zAs,hea,if_neg (Ne.symm h),zm0]
    have hbb:∀ p q,mkg (.b q)*mkg (.b p)=0:=fun p q=>by
      by_cases h:q.1=p.1+1
      · simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.b_mul_b p q h)
      · rw [← (hbe q ⟨q.1,Nat.lt_of_lt_pred q.2⟩).trans (if_pos rfl),
          zAs,heb,if_neg h,zm0]
    have hab:∀ p q,mkg (.a p)*mkg (.b q)=if p=q then mkg (.a p)*mkg (.b p) else 0 :=
      fun p q=>by
        split_ifs with h
        · subst h;rfl
        · rw [← (hae p ⟨p.1+1,Nat.succ_lt_of_lt_pred p.2⟩).trans (if_pos rfl),
            zAs,heb,if_neg (fun he=>h (Fin.ext (by change p.1+1=q.1+1 at he;omega))),zm0]
    have hba:∀ p q,mkg (.b p)*mkg (.a q) =
        if p=q then (if h:p.1+1 < n-1 then mkg (.a ⟨p.1+1,h⟩)*mkg (.b ⟨p.1+1,h⟩) else 0)
        else 0:=fun p q=>by
      split_ifs with h1 h2
      · subst h1;simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.mesh p ⟨p.1+1,h2⟩ rfl)
      · subst h1;simpa [mkg,map_mul] using vay _ _ (SchurBlockRel.last_cycle p (by omega))
      · rw [← (hbe p ⟨p.1,Nat.lt_of_lt_pred p.2⟩).trans (if_pos rfl),
          zAs,hea,if_neg (fun he=>h1 (Fin.ext he)),zm0]
    have hbc:∀ p q,mkg (.b p)*(mkg (.a q)*mkg (.b q))=0:=fun p q=>by
      rw [← zAs,hba]
      split_ifs with h1 h2
      · subst h1;rw [zAs,hbb,zm0]
      · exact z0m _
      · exact z0m _
    intro x y
    change _ = ((∑ i,x.fe i•mkg (.e i))+(∑ p,x.fa p•mkg (.a p)) +
      (∑ p,x.fb p•mkg (.b p))+(∑ p,x.fc p•(mkg (.a p)*mkg (.b p)))) *
      ((∑ j,y.fe j•mkg (.e j))+(∑ q,y.fa q•mkg (.a q)) +
       (∑ q,y.fb q•mkg (.b q))+(∑ q,y.fc q•(mkg (.a q)*mkg (.b q))))
    simp only [zam,zma,zFs,zFm,zMA,zSC]
    simp only [hee,hea,heb,hae,haa,hbe,hba,hbb,hbc,
      show ∀ i q,mkg (.e i)*(mkg (.a q)*mkg (.b q)) =
        if i.1=q.1 then mkg (.a q)*mkg (.b q) else 0 from fun i q=>by rw [← zAs,hea];split_ifs <;> simp,
      show ∀ p j,mkg (.a p)*mkg (.b p)*mkg (.e j) =
        if j.1=p.1 then mkg (.a p)*mkg (.b p) else 0 from fun p j=>by rw [zAs,hbe];split_ifs <;> simp,
      show ∀ p q,mkg (.a p)*(mkg (.a q)*mkg (.b q))=0 from fun p q=>by rw [← zAs,haa,z0m],
      show ∀ p q,mkg (.a p)*mkg (.b p)*mkg (.a q)=0 from fun p q=>by
        rw [zAs,hba];split_ifs with h1 h2
        · rw [← zAs,haa,z0m]
        · exact zm0 _
        · exact zm0 _,
      show ∀ p q,mkg (.a p)*mkg (.b p)*mkg (.b q)=0 from fun p q=>by rw [zAs,hbb,zm0],
      show ∀ p q,mkg (.a p)*mkg (.b p)*(mkg (.a q)*mkg (.b q))=0 from fun p q=>by rw [zAs,hbc,zm0],
      zs0,zSz,za0,zsa,zSs,zss,
      zSD]
    simp only [zmc (y.fe _) _,zmc (y.fa _) _,zmc (y.fb _) _,zmc (y.fc _) _]
    have hs1:(∑ i,∑ j,(x.fe i*y.fe j)•if i=j then mkg (.e i) else 0) =
        ∑ i,(x.fe i*y.fe i)•mkg (.e i) :=
      zFC rfl fun i _=>by rw [zF1 i (fun j _ h=>by simp [Ne.symm h]) (fun h=>absurd (zMU i) h)];simp
    have hs2:(∑ i,∑ q:Fin (n-1),(x.fe i*y.fa q)•if i.1=q.1 then mkg (.a q) else 0) =
        ∑ q:Fin (n-1),(x.fe ⟨q.1,zL1 q.2⟩*y.fa q)•mkg (.a q):=by
      rw [Finset.sum_comm];refine zFC rfl fun q _ => ?_
      rw [zF1 ⟨q.1,zL1 q.2⟩ (fun i _ h=>by
        rw [if_neg (fun he=>h (Fin.ext he)),zs0]) (fun h=>absurd (zMU _) h)];simp
    have hs3:(∑ p:Fin (n-1),∑ j,(x.fa p*y.fe j)•if j.1=p.1+1 then mkg (.a p) else 0) =
        ∑ p:Fin (n-1),(x.fa p*y.fe ⟨p.1+1,zL3 p.2⟩)•mkg (.a p) :=
      zFC rfl fun p _=>by
        rw [zF1 ⟨p.1+1,zL3 p.2⟩ (fun j _ h=>by
          rw [if_neg (fun he=>h (Fin.ext he)),zs0]) (fun h=>absurd (zMU _) h)];simp
    have hs4:(∑ i,∑ q:Fin (n-1),(x.fe i*y.fb q)•if i.1=q.1+1 then mkg (.b q) else 0) =
        ∑ q:Fin (n-1),(x.fe ⟨q.1+1,zL3 q.2⟩*y.fb q)•mkg (.b q):=by
      rw [Finset.sum_comm];refine zFC rfl fun q _ => ?_
      rw [zF1 ⟨q.1+1,zL3 q.2⟩ (fun i _ h=>by
        rw [if_neg (fun he=>h (Fin.ext he)),zs0]) (fun h=>absurd (zMU _) h)];simp
    have hs5:(∑ p:Fin (n-1),∑ j,(x.fb p*y.fe j)•if j.1=p.1 then mkg (.b p) else 0) =
        ∑ p:Fin (n-1),(x.fb p*y.fe ⟨p.1,zL1 p.2⟩)•mkg (.b p) :=
      zFC rfl fun p _=>by
        rw [zF1 ⟨p.1,zL1 p.2⟩ (fun j _ h=>by
          rw [if_neg (fun he=>h (Fin.ext he)),zs0]) (fun h=>absurd (zMU _) h)];simp
    have hs6:(∑ i,∑ q:Fin (n-1),(x.fe i*y.fc q) •
          if i.1=q.1 then mkg (.a q)*mkg (.b q) else 0) =
        ∑ q:Fin (n-1),(x.fe ⟨q.1,zL1 q.2⟩*y.fc q)•(mkg (.a q)*mkg (.b q)):=by
      rw [Finset.sum_comm];refine zFC rfl fun q _ => ?_
      rw [zF1 ⟨q.1,zL1 q.2⟩ (fun i _ h=>by
        rw [if_neg (fun he=>h (Fin.ext he)),zs0]) (fun h=>absurd (zMU _) h)];simp
    have hs7:(∑ p:Fin (n-1),∑ j,(x.fc p*y.fe j) •
          if j.1=p.1 then mkg (.a p)*mkg (.b p) else 0) =
        ∑ p:Fin (n-1),(x.fc p*y.fe ⟨p.1,zL1 p.2⟩)•(mkg (.a p)*mkg (.b p)) :=
      zFC rfl fun p _=>by
        rw [zF1 ⟨p.1,zL1 p.2⟩ (fun j _ h=>by
          rw [if_neg (fun he=>h (Fin.ext he)),zs0]) (fun h=>absurd (zMU _) h)];simp
    have hs8:(∑ p:Fin (n-1),∑ q:Fin (n-1),(x.fa p*y.fb q) •
          if p=q then mkg (.a p)*mkg (.b p) else 0) =
        ∑ p:Fin (n-1),(x.fa p*y.fb p)•(mkg (.a p)*mkg (.b p)) :=
      zFC rfl fun p _=>by rw [zF1 p (fun q _ h=>by simp [Ne.symm h]) (fun h=>absurd (zMU p) h)];simp
    have hs9:(∑ p:Fin (n-1),∑ q:Fin (n-1),(x.fb p*y.fa q) •
          if p=q then (if h:p.1+1 < n-1 then mkg (.a ⟨p.1+1,h⟩)*mkg (.b ⟨p.1+1,h⟩) else 0)
          else 0) =
        ∑ r:Fin (n-1),(if hr:0 < r.1 then x.fb ⟨r.1-1,by omega⟩*y.fa ⟨r.1-1,by omega⟩ else 0) •
          (mkg (.a r)*mkg (.b r)):=by
      have vg8:(∑ p:Fin (n-1),∑ q:Fin (n-1),(x.fb p*y.fa q) •
          if p=q then (if h:p.1+1 < n-1 then mkg (.a ⟨p.1+1,h⟩)*mkg (.b ⟨p.1+1,h⟩) else 0)
          else 0)=∑ p:Fin (n-1),
            if h:p.1+1 < n-1 then (x.fb p*y.fa p)•(mkg (.a ⟨p.1+1,h⟩)*mkg (.b ⟨p.1+1,h⟩))
            else 0:=zFC rfl fun p _=>by
        rw [zF1 p (fun q _ h=>by simp [Ne.symm h]) (fun h=>absurd (zMU p) h)]
        by_cases h:p.1+1 < n-1 <;> simp [h]
      rw [vg8]
      let sp:Finset (Fin (n-1)):=Finset.univ.filter fun p=>p.1+1 < n-1
      let sr:Finset (Fin (n-1)):=Finset.univ.filter fun r=>0 < r.1
      let fp:Fin (n-1) → ZSF K n:=fun p =>
        if h:p.1+1 < n-1 then (x.fb p*y.fa p)•(mkg (.a ⟨p.1+1,h⟩)*mkg (.b ⟨p.1+1,h⟩)) else 0
      have hL:(∑ p:Fin (n-1),fp p) =
          ∑ p∈sp.attach,(x.fb p.1*y.fa p.1) •
            (mkg (.a ⟨p.1.1+1,(Finset.mem_filter.mp p.2).2⟩) *
             mkg (.b ⟨p.1.1+1,(Finset.mem_filter.mp p.2).2⟩)):=by
        have h1:(∑ p:Fin (n-1),fp p)=∑ p∈sp,fp p:=by
          rw [Finset.sum_filter];exact zFC rfl fun p _=>by dsimp only [fp];split_ifs <;> rfl
        rw [h1,← Finset.sum_attach sp];exact zFC rfl fun p _ => dif_pos (Finset.mem_filter.mp p.2).2
      have hR:(∑ r:Fin (n-1),(if hr:0 < r.1 then x.fb ⟨r.1-1,by have:=r.2;omega⟩*y.fa ⟨r.1-1,by have:=r.2;omega⟩ else 0) •
          (mkg (.a r)*mkg (.b r))) =
          ∑ r∈sr,(x.fb ⟨r.1-1,by have:=r.2;omega⟩*y.fa ⟨r.1-1,by have:=r.2;omega⟩)•(mkg (.a r)*mkg (.b r)):=by
        rw [Finset.sum_filter];exact zFC rfl fun r _=>by split_ifs <;> simp
      rw [hL,hR];symm
      exact Finset.sum_bij (fun r hr=>(⟨⟨r.1-1,by have:=r.2;omega⟩,
          Finset.mem_filter.mpr ⟨zMU _,by have:0 < r.1:=(Finset.mem_filter.mp hr).2;show r.1-1+1 < n-1;have:=r.2;omega⟩⟩:{p // p∈sp}))
        (fun _ _ => Finset.mem_attach _ _)
        (fun r1 hr1 r2 hr2 h=>Fin.ext (by have:=(Finset.mem_filter.mp hr1).2;have:=(Finset.mem_filter.mp hr2).2;have hv:r1.1-1=r2.1-1:=zCA (fun z=>z.1.1) h;omega))
        (fun p _ => ⟨⟨p.1.1+1,(Finset.mem_filter.mp p.2).2⟩,Finset.mem_filter.mpr ⟨zMU _,Nat.succ_pos _⟩,zSE (Fin.ext rfl)⟩)
        (fun r hr=>by
          have veg:0 < r.1:=(Finset.mem_filter.mp hr).2
          have heq:(⟨r.1-1+1,by have:=r.2;omega⟩:Fin (n-1))=r:=Fin.ext (show r.1-1+1=r.1 by omega)
          dsimp only;rw [heq])
    have hsc:∀ {α β:Type} [Fintype α] [Fintype β]
        (F : α → β → ZSF K n) (R:ZSF K n),
        (∑ b,∑ a,F a b)=R → (∑ a,∑ b,F a b)=R:=fun _ _ h=>Finset.sum_comm.trans h
    have hs8':(∑ q:Fin (n-1),∑ p:Fin (n-1),(x.fa p*y.fb q)•(mkg (.a p)*mkg (.b q))) =
        ∑ p:Fin (n-1),(x.fa p*y.fb p)•(mkg (.a p)*mkg (.b p)) :=
      (Finset.sum_comm.trans (zFC rfl fun p _ =>
        zFC rfl fun q _ => zCA ((x.fa p*y.fb q) • ·) (hab p q))).trans hs8
    rw [hsc _ _ hs1,hsc _ _ hs3,hsc _ _ hs5,hsc _ _ hs7,hsc _ _ hs2,
        hsc _ _ hs9,hsc _ _ hs4,hs8',hsc _ _ hs6]
    simp only [Ψ,zCM,zAH]
    change (∑ i,(x.fe i*y.fe i)•mkg (.e i)) +
      (∑ p,(_ + _)•mkg (.a p))+(∑ p,(_ + _)•mkg (.b p)) +
      (∑ p,(_ + _ + _ + _)•(mkg (.a p)*mkg (.b p))) = _
    simp only [zas,zSD];abel
  let Ψalg:Qa K n →ₐ[K] ZSF K n :=
    { toFun := Ψ,map_one':=hΨ_one,map_mul':=hΨ_mul,
      map_zero':=zMz Ψ,map_add':=zMa Ψ,
      commutes':=fun c=>by rw [Algebra.algebraMap_eq_smul_one,zMs,hΨ_one,Algebra.algebraMap_eq_smul_one] }
  have hΨΦ : ∀ z,Ψalg (Φ z)=z:=by
    have vcy:(Ψalg.comp Φ).comp (RingQuot.mkAlgHom K (ZBR K n)) =
        RingQuot.mkAlgHom K (ZBR K n):=by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      show Ψ (Φ (mkg g))=mkg g
      have hfg : Φ (mkg g)=gMap g:=by simp [Φ,mkg,fHom]
      rw [hfg]
      classical
      cases g with
      | e i => simp [Ψ, gMap, mkE, Pi.single_apply]
      | a p => simp [Ψ, gMap, mkA, Pi.single_apply]
      | b p => simp [Ψ, gMap, mkB, Pi.single_apply]
    intro z;obtain ⟨w,rfl⟩:=RingQuot.mkAlgHom_surjective K (ZBR K n) z;exact zCA (fun k=>k w) vcy
  exact AlgEquiv.ofAlgHom Φ Ψalg (AlgHom.ext hΦΨ) (AlgHom.ext hΨΦ)
def qav (K:Type) [Field K] (n:ℕ):Ideal (Qa K n) where
  carrier:={ x | x.fe=0 }
  add_mem':=fun {x y} hx hy=>by show x.fe+y.fe=0;rw [hx,hy,za0]
  zero_mem':=rfl
  smul_mem':=fun r {x} hx=>funext fun i=>by show r.fe i*x.fe i=0;have h0:x.fe i=0:=zCf hx i;rw [h0,zm0]
instance qgy:(qav K n).IsTwoSided :=
  ⟨fun {x r} hx=>funext fun i=>by show x.fe i*r.fe i=0;have h0:x.fe i=0:=zCf hx i;rw [h0,z0m]⟩
lemma qaw:jacobson (Qa K n)=qav K n:=by
  refine qcw ⟨3,?_⟩ ?_
  · have vha:∀ x∈qav K n,∀ y∈qav K n,∀ z∈qav K n,x*y*z=0 :=
      fun x hx y hy z hz=>by
        have hxy:(x*y).fe=0∧(x*y).fa=0∧(x*y).fb=0 :=
          ⟨funext fun i=>by show x.fe i*y.fe i=0;rw [hx];simp,
           funext fun p=>by show x.fe _ * y.fa p+x.fa p*y.fe _ = 0;rw [hx,hy];simp,
           funext fun p=>by show x.fe _ * y.fb p+x.fb p*y.fe _ = 0;rw [hx,hy];simp⟩
        rw [ext_iff'];refine ⟨funext fun i=>by show (x*y).fe i * _ = 0;rw [hxy.1];simp,
          funext fun p=>by show (x*y).fe _ * _ + (x*y).fa p * _ = 0;rw [hxy.1,hxy.2.1];simp,
          funext fun p=>by show (x*y).fe _ * _ + (x*y).fb p * _ = 0;rw [hxy.1,hxy.2.2];simp,
          funext fun p=>by
            show (x*y).fe _ * _ + (x*y).fc p*z.fe _ + (x*y).fa p * _ + _ = 0
            rw [hxy.1,hxy.2.1,hxy.2.2,hz];split_ifs <;> simp⟩
    change qav K n ^ 3 = ⊥
    have h3:qav K n ^ 3=qav K n*qav K n*qav K n:=by
      change npowRec 3 (qav K n) = _;change npowRec 2 (qav K n)*qav K n = _
      change npowRec 1 (qav K n)*qav K n*qav K n = _
      change (1*qav K n)*qav K n*qav K n = _;rw [Ideal.one_eq_top,Ideal.top_mul]
    rw [h3,qn];exact vha
  · let feHom:Qa K n →+* (Fin n → K) :=
      { toFun:=Qa.fe,map_one':=rfl,map_mul':=fun _ _ => rfl,
        map_zero':=rfl,map_add':=fun _ _ => rfl }
    have vaj:Surjective feHom:=fun f=>⟨⟨f,0,0,0⟩,rfl⟩
    have vas:RingHom.ker feHom=qav K n:=rfl
    let eqv:(Qa K n⧸qav K n) ≃+* (Fin n → K) :=
      (Ideal.quotEquivOfEq vas.symm).trans (RingHom.quotientKerEquivOfSurjective vaj)
    rw [zeb];intro xb hxb;rw [zMb]
    apply eqv.injective;rw [zMz]
    have hm:=qq eqv.toRingHom eqv.surjective hxb;rwa [qfb,zMb] at hm
def qg (K:Type) [Field K] (n:ℕ):Qb K (Qa K n) n where
  e:=mkE
  e_ne i h:=by
    classical
    have:=zCf (zCA Qa.fe h) i;simp [mkE,qf7] at this
  e_idem i:=by
    classical
    rw [ext_iff'];refine ⟨funext fun j=>by by_cases h:j=i <;> simp [mul_def,mkE,qe,h],
      by ext;simp [mul_def,mkE,qe],by ext;simp [mul_def,mkE,qe],
      funext fun _=>by simp only [mul_def,mkE,qe];split_ifs <;> simp⟩
  e_orth {i j} hij:=by
    classical
    rw [ext_iff',qed,qeg,qeh,qef];refine ⟨funext fun k=>by
        by_cases h : k = i; · subst h; simp [mul_def, mkE, qe, hij]
        · simp [mul_def,mkE,qe,h],
      by ext;simp [mul_def,mkE,qe],by ext;simp [mul_def,mkE,qe],
      funext fun _=>by simp only [mul_def,mkE,qe];split_ifs <;> simp⟩
  sum_e:=by
    have:=(qc9 (1:Qa K n)).symm
    simpa [show (1:Qa K n).fe=fun _ => 1 from rfl,
      qed,qeg,qeh,qef,show (1:Qa K n).fa=0 from rfl,show (1:Qa K n).fb=0 from rfl,
      show (1:Qa K n).fc=0 from rfl] using this
  diag i x:=⟨x.fe i,by
    classical
    rw [qaw]
    ext j
    show (mkE i).fe j*x.fe j*(mkE i).fe j-(algebraMap K (Qa K n) (x.fe i)).fe j*(mkE i).fe j=0
    have vh6:(algebraMap K (Qa K n) (x.fe i)).fe j=x.fe i:=by
      rw [Algebra.algebraMap_eq_smul_one];change x.fe i*1 = _;exact zm1 _
    rw [vh6];by_cases h:j=i <;> simp [mkE,h]⟩
  off {i j} hij x:=by
    classical
    rw [qaw];ext k
    show (mkE i).fe k*x.fe k*(mkE j).fe k=0
    by_cases h : k = i; · subst h; simp [mkE, hij]
    · simp [mkE,h]
lemma qfa:∀ (n:ℕ),1 ≤ n → IsQuasiHereditary (Qa K n):=by
  intro n hn
  obtain ⟨m,rfl⟩:∃ m,n=m+1:=⟨n-1,by omega⟩
  clear hn
  induction m with
  | zero =>
    let eqv:Qa K 1 ≃+* K :=
      { toFun:=fun x=>x.fe 0
        invFun:=fun c=>⟨fun _ => c,0,0,0⟩
        left_inv:=fun x=>by
          rw [ext_iff'];refine ⟨funext fun i=>by rw [zEl i 0],
            funext fun p=>Fin.elim0 p,funext fun p=>Fin.elim0 p,funext fun p=>Fin.elim0 p⟩
        right_inv:=fun _ => rfl
        map_mul':=fun _ _ => rfl
        map_add':=fun _ _ => rfl }
    have hK:IsQuasiHereditary K:=by
      have hne:(⊤ : Ideal K) ≠ ⊥ := top_ne_bot
      have hJ:jacobson K = ⊥:=by
        rw [zeb];intro c hc;rw [zMb];by_contra hc0
        obtain ⟨u,hu⟩:=qy.mp hc (-c⁻¹)
        have:(1+c*(-c⁻¹)) * ↑u⁻¹ = 1:=by rw [← hu,zMI]
        simp [mul_inv_cancel₀ hc0] at this
      have vhf:Projective K (⊤ : Ideal K) :=
        zPS (⊤ : Ideal K).subtype
          { toFun:=fun c=>⟨c,trivial⟩,map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl }
          (zLE fun _ => rfl)
      exact IsQuasiHereditary.step K ⊤ hne
        ⟨by rw [qa3,Ideal.top_mul],by rw [hJ];simp,vhf⟩
        (IsQuasiHereditary.trivial (K⧸(⊤ : Ideal K)))
    exact qp eqv hK
  | succ m ih =>
    let N:=m+2
    let pL:Fin (N-1):=⟨m,by omega⟩
    let iL:Fin N:=⟨m+1,by omega⟩
    let J:Ideal (Qa K N) :=
      { carrier:={ x | (∀ i:Fin N,i≠iL → x.fe i=0) ∧
                         (∀ p:Fin (N-1),p≠pL → x.fa p=0∧x.fb p=0∧x.fc p=0) }
        add_mem':=fun {x y} hx hy =>
          ⟨fun i hi=>by show x.fe i+y.fe i=0;rw [hx.1 i hi,hy.1 i hi,za0],
           fun p hp=>⟨by show x.fa p+y.fa p=0;rw [(hx.2 p hp).1,(hy.2 p hp).1,za0],
             by show x.fb p+y.fb p=0;rw [(hx.2 p hp).2.1,(hy.2 p hp).2.1,za0],
             by show x.fc p+y.fc p=0;rw [(hx.2 p hp).2.2,(hy.2 p hp).2.2,za0]⟩⟩
        zero_mem':=⟨fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
        smul_mem':=fun r {x} hx =>
          ⟨fun i hi=>by show r.fe i*x.fe i=0;rw [hx.1 i hi,zm0],
           fun p hp=>by
             have hxp:=hx.2 p hp
             have hpl:p.1 < m:=by have:=p.2;have:p.1≠m:=fun h=>hp (Fin.ext h);omega
             have hi1:(⟨p.1+1,zL3 p.2⟩:Fin N)≠iL:=fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega
             refine ⟨by
                        show r.fe _ * x.fa p+r.fa p*x.fe _ = 0;rw [hxp.1,hx.1 _ hi1];ring,
               by
                  show r.fe _ * x.fb p+r.fb p*x.fe _ = 0
                  rw [hxp.2.1,hx.1 _ (fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega)];ring,
               by
                  show r.fe _ * x.fc p+r.fc p*x.fe _ + r.fa p*x.fb p + _ = 0
                  rw [hxp.2.2,hxp.2.1,hx.1 _ (fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega)]
                  split_ifs with h0
                  · rw [(hx.2 ⟨p.1-1,by omega⟩ (fun h=>by have hv:p.1-1=m:=zCA Fin.val h;omega)).1];ring
                  · ring⟩⟩ }
    have:J.IsTwoSided:=⟨fun {x r} hx =>
      ⟨fun i hi=>by show x.fe i*r.fe i=0;rw [hx.1 i hi,z0m],
       fun p hp=>by
         have hxp:=hx.2 p hp
         have hpl:p.1 < m:=by have:=p.2;have:p.1≠m:=fun h=>hp (Fin.ext h);omega
         refine ⟨by
                    show x.fe _ * r.fa p+x.fa p*r.fe _ = 0
                    rw [hxp.1,hx.1 _ (fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega)];ring,
           by
              show x.fe _ * r.fb p+x.fb p*r.fe _ = 0
              rw [hxp.2.1,hx.1 _ (fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega)];ring,
           by
              show x.fe _ * r.fc p+x.fc p*r.fe _ + x.fa p*r.fb p + _ = 0
              rw [hxp.2.2,hxp.1,hx.1 _ (fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega)]
              split_ifs with h0
              · rw [(hx.2 ⟨p.1-1,by omega⟩ (fun h=>by have hv:p.1-1=m:=zCA Fin.val h;omega)).2.1];ring
              · ring⟩⟩⟩
    have heL:(mkE iL:Qa K N)∈J:=by
      classical
      exact ⟨fun i hi=>by simp [mkE,hi],fun _ _ => ⟨rfl,rfl,rfl⟩⟩
    have haL:(mkA pL:Qa K N)∈J:=by
      classical
      exact ⟨fun _ _ => rfl,fun p hp=>⟨by simp [mkA,hp],rfl,rfl⟩⟩
    have hbL:(mkB pL:Qa K N)∈J:=by
      classical
      exact ⟨fun _ _ => rfl,fun p hp=>⟨rfl,by simp [mkB,hp],rfl⟩⟩
    have vdp:J ≠ ⊥:=fun hb =>
      (qg K N).e_ne iL ((zMb _).mp (hb ▸ heL))
    have vb4:J ^ 2=J:=le_antisymm
      (by rw [qa3,qbw];exact fun x _ y hy=>J.mul_mem_left x hy)
      (fun x hx=>by
        classical
        have veu:x=x.fe iL•(mkE iL*mkE iL)+x.fa pL•(mkA pL*mkE iL) +
            x.fb pL•(mkE iL*mkB pL)+x.fc pL•(mkA pL*mkB pL):=by
          have h1:(mkE iL:Qa K N)*mkE iL=mkE iL:=(qg K N).e_idem iL
          have h2:(mkA pL:Qa K N)*mkE iL=mkA pL:=by
            rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkE,qe],
              funext fun q=>by by_cases h:q=pL <;> simp [mul_def,mkA,mkE,qe,h,iL,pL],
              by ext;simp [mul_def,mkA,mkE,qe],funext fun _=>by simp only [mul_def,mkA,mkE,qe];split_ifs <;> simp⟩
          have h3:(mkE iL:Qa K N)*mkB pL=mkB pL:=by
            rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkB,mkE,qe],by ext;simp [mul_def,mkB,mkE,qe],
              funext fun q=>by by_cases h:q=pL <;> simp [mul_def,mkB,mkE,qe,h,iL,pL],
              funext fun _=>by simp only [mul_def,mkB,mkE,qe];split_ifs <;> simp⟩
          rw [h1,h2,h3,qdd]
          conv_lhs=>rw [qc9 x]
          congr 3
          · exact zF1 iL (fun i _ hi=>by rw [hx.1 i hi,z0s])
              (fun h=>absurd (zMU _) h)
          · exact zF1 pL (fun p _ hp=>by rw [(hx.2 p hp).1,z0s])
              (fun h=>absurd (zMU _) h)
          · exact zF1 pL (fun p _ hp=>by rw [(hx.2 p hp).2.1,z0s])
              (fun h=>absurd (zMU _) h)
          · exact zF1 pL (fun p _ hp=>by rw [(hx.2 p hp).2.2,z0s])
              (fun h=>absurd (zMU _) h)
        rw [qa3,veu]
        have hsm:∀ (c:K) {u v:Qa K N},u∈J → v∈J → c•(u*v)∈J*J :=
          fun c {u v} hu hv=>by
            have hcu:c•u∈J:=by rw [zAS];exact J.mul_mem_left _ hu
            rw [← zMA];exact Ideal.mul_mem_mul hcu hv
        exact zAM _ (zAM _ (zAM _
          (hsm _ heL heL) (hsm _ haL heL)) (hsm _ heL hbL)) (hsm _ haL hbL))
    have vc1:J*jacobson (Qa K N)*J = ⊥:=by
      rw [qaw,qn]
      intro x hx r hr y hy
      have hr0:r.fe=0:=hr
      have vgi:(x*r).fe=0:=funext fun i=>by show x.fe i*r.fe i=0;rw [hr0];simp
      have vii:(x*r).fa=0:=funext fun p=>by
        show x.fe ⟨p.1,_⟩*r.fa p+x.fa p*r.fe _ = 0
        rw [hr0,hx.1 _ (fun h=>by have hv:p.1=m+1:=zCA Fin.val h;have hp2:p.1 < N-1:=p.2;omega)];simp
      have hfb0:∀ p,p≠pL → (x*r).fb p=0:=fun p hp=>by
        show x.fe ⟨p.1+1,_⟩*r.fb p+x.fb p*r.fe _ = 0
        have:p.1 < m:=by have:=p.2;have:p.1≠m:=fun h=>hp (Fin.ext h);omega
        rw [hr0,hx.1 _ (fun h=>by have hv:=zCA Fin.val h;simp only [iL] at hv;omega)];simp
      rw [ext_iff'];refine ⟨funext fun i=>by show (x*r).fe i * _ = 0;rw [vgi];simp,
        funext fun p=>by show (x*r).fe _ * _ + (x*r).fa p * _ = 0;rw [vgi,vii];simp,
        funext fun p=>by
          show (x*r).fe _ * _ + (x*r).fb p*y.fe ⟨p.1,_⟩=0
          rw [vgi,hy.1 _ (fun h=>by have hv:p.1=m+1:=zCA Fin.val h;have hp2:p.1 < N-1:=p.2;omega)];simp,
        funext fun p=>by
          show (x*r).fe _ * _ + (x*r).fc p*y.fe ⟨p.1,_⟩+(x*r).fa p * _ + _ = 0
          rw [vgi,vii,hy.1 _ (fun h=>by have hv:p.1=m+1:=zCA Fin.val h;have hp2:p.1 < N-1:=p.2;omega)]
          split_ifs with h0
          · have hne:(⟨p.1-1,by omega⟩:Fin (N-1))≠pL:=fun h=>by
              have hv:p.1-1=m:=zCA Fin.val h;have hp2:p.1 < N-1:=p.2;omega
            rw [hfb0 _ hne];simp
          · simp⟩
    have vb6:Projective (Qa K N) J:=by
      let PL:=(qg K N).Qh iL
      have hPL:∀ u:PL,(∀ i,i≠iL → u.1.fe i=0) ∧
          (∀ p,p≠pL → u.1.fa p=0)∧u.1.fb=0∧u.1.fc=0:=fun u=>by
        classical
        have hu:=(ext_iff' _ _).mp u.2
        refine ⟨fun i hi=>by
            have:=(zCf hu.1 i).symm;simp [qg,mul_def,qe,mkE,hi] at this;exact this,
          fun p hp=>by
            have:=(zCf hu.2.1 p).symm
            have hne:(⟨p.1+1,zL3 p.2⟩:Fin N)≠iL:=fun h =>
              hp (Fin.ext (by have:=zCA Fin.val h;change p.1+1=m+1 at this;change p.1=m;omega))
            simp [qg,mul_def,qe,mkE,hne] at this;exact this,
          funext fun p=>by
            have:=(zCf hu.2.2.1 p).symm
            have hne:(⟨p.1,zL1 p.2⟩:Fin N)≠iL:=fun h=>by
              have hv:p.1=m+1:=zCA Fin.val h;have hp2:p.1 < N-1:=p.2;omega
            simp [qg,mul_def,qe,mkE,hne] at this;exact this,
          funext fun p=>by
            have:=(zCf hu.2.2.2 p).symm
            have hne:(⟨p.1,zL1 p.2⟩:Fin N)≠iL:=fun h=>by
              have hv:p.1=m+1:=zCA Fin.val h;have hp2:p.1 < N-1:=p.2;omega
            simp only [qg,mul_def,qe,mkE] at this;split_ifs at this <;> simp [hne] at this <;> exact this⟩
      let eqv:(PL × PL) ≃ₗ[Qa K N] J :=
        { toFun:=fun q=>⟨q.1.1+q.2.1*mkB pL,J.add_mem
            ⟨(hPL q.1).1,fun p hp=>⟨(hPL q.1).2.1 p hp,zCf (hPL q.1).2.2.1 p,
              zCf (hPL q.1).2.2.2 p⟩⟩
            (J.mul_mem_left q.2.1 hbL)⟩
          invFun:=fun x=>by
            classical
            exact (⟨x.1.fe iL•mkE iL+x.1.fa pL•mkA pL,by
                show (x.1.fe iL•mkE iL+x.1.fa pL•mkA pL)*mkE iL = _
                rw [zam,zMA,zMA,show (mkE iL:Qa K N)*mkE iL=mkE iL from (qg K N).e_idem iL]
                congr 2;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkE,qe],
                  funext fun q=>by by_cases h:q=pL <;> simp [mul_def,mkA,mkE,qe,h,iL,pL],
                  by ext;simp [mul_def,mkA,mkE,qe],
                  funext fun _=>by simp only [mul_def,mkA,mkE,qe];split_ifs <;> simp⟩⟩,
              ⟨x.1.fb pL•mkE iL+x.1.fc pL•mkA pL,by
                show (x.1.fb pL•mkE iL+x.1.fc pL•mkA pL)*mkE iL = _
                rw [zam,zMA,zMA,show (mkE iL:Qa K N)*mkE iL=mkE iL from (qg K N).e_idem iL]
                congr 2;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkE,qe],
                  funext fun q=>by by_cases h:q=pL <;> simp [mul_def,mkA,mkE,qe,h,iL,pL],
                  by ext;simp [mul_def,mkA,mkE,qe],
                  funext fun _=>by simp only [mul_def,mkA,mkE,qe];split_ifs <;> simp⟩⟩)
          map_add':=fun q1 q2=>zSE (by
            change (q1.1.1+q2.1.1)+(q1.2.1+q2.2.1)*mkB pL=(q1.1.1+q1.2.1*mkB pL)+(q2.1.1+q2.2.1*mkB pL)
            rw [zam];abel)
          map_smul':=fun r q=>zSE (by
            show r*q.1.1+r*q.2.1*mkB pL=r*(q.1.1+q.2.1*mkB pL);rw [zma,zAs])
          left_inv:=fun ⟨u,v⟩=>by
            classical
            have hu:=hPL u;have hv:=hPL v
            have vds:∀ w:PL,(w.1*mkB pL).fe=0∧(w.1*mkB pL).fa=0 ∧
                (w.1*mkB pL).fb pL=w.1.fe iL∧(w.1*mkB pL).fc pL=w.1.fa pL:=fun w =>
              ⟨by ext;simp [mul_def,mkB,qe],by ext;simp [mul_def,mkB,qe],
               by
                  show w.1.fe iL*(mkB pL).fb pL+w.1.fb pL*0=w.1.fe iL
                  rw [zCf (hPL w).2.2.1 pL];simp [mkB],
               by
                  show w.1.fe _ * 0+w.1.fc pL*0+w.1.fa pL*(mkB pL).fb pL + _ = w.1.fa pL
                  dsimp [mkB];split_ifs <;> simp⟩
            have ve6:∀ w:PL,w.1.fe iL•mkE iL+w.1.fa pL•mkA pL=w.1:=fun w=>by
              have hw:=hPL w
              conv_rhs=>rw [qc9 w.1]
              rw [zF1 iL (fun i _ hi=>by rw [hw.1 i hi,z0s])
                    (fun h=>absurd (zMU _) h),
                  zF1 pL (fun p _ hp=>by rw [hw.2.1 p hp,z0s])
                    (fun h=>absurd (zMU _) h),
                  hw.2.2.1,hw.2.2.2];simp
            refine Prod.ext (zSE ?_) (zSE ?_)
            · change (u.1.fe iL+(v.1*mkB pL).fe iL)•mkE iL +
                (u.1.fa pL+(v.1*mkB pL).fa pL)•mkA pL=u.1
              rw [(vds v).1,(vds v).2.1];simpa using ve6 u
            · change (u.1.fb pL+(v.1*mkB pL).fb pL)•mkE iL +
                (u.1.fc pL+(v.1*mkB pL).fc pL)•mkA pL=v.1
              rw [hu.2.2.1,hu.2.2.2,(vds v).2.2.1,(vds v).2.2.2];simpa using ve6 v
          right_inv:=fun x=>zSE (by
            classical
            have heB:(mkE iL:Qa K N)*mkB pL=mkB pL:=by
              rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkE,mkB,qe],by ext;simp [mul_def,mkE,mkB,qe],
                funext fun q=>by by_cases h:q=pL <;> simp [mul_def,mkE,mkB,qe,h,iL,pL],
                funext fun _=>by simp only [mul_def,mkE,mkB,qe];split_ifs <;> simp⟩
            show (x.1.fe iL•mkE iL+x.1.fa pL•mkA pL) +
              (x.1.fb pL•mkE iL+x.1.fc pL•mkA pL)*mkB pL=x.1
            rw [zam,zMA,zMA,heB,qdd]
            conv_rhs=>rw [qc9 x.1]
            rw [zF1 iL (fun i _ hi=>by rw [x.2.1 i hi,z0s])
                  (fun h=>absurd (zMU _) h),
                zF1 pL (fun p _ hp=>by rw [(x.2.2 p hp).1,z0s])
                  (fun h=>absurd (zMU _) h),
                zF1 pL (fun p _ hp=>by rw [(x.2.2 p hp).2.1,z0s])
                  (fun h=>absurd (zMU _) h),
                zF1 pL (fun p _ hp=>by rw [(x.2.2 p hp).2.2,z0s])
                  (fun h=>absurd (zMU _) h)];abel) }
      exact zPS eqv.symm.toLinearMap eqv.toLinearMap
        (zLE eqv.apply_symm_apply)
    let πQ:Qa K N →+* Qa K (m+1) :=
      { toFun:=fun x =>
          ⟨fun i=>x.fe i.castSucc,
           fun p=>x.fa ⟨p.1,zL1 p.2⟩,
           fun p=>x.fb ⟨p.1,zL1 p.2⟩,
           fun p=>x.fc ⟨p.1,zL1 p.2⟩⟩
        map_one':=rfl
        map_mul':=fun x y=>by
          rw [ext_iff'];refine ⟨rfl,rfl,rfl,funext fun p => ?_⟩
          simp only [mul_def,qe];split_ifs <;> rfl
        map_zero':=rfl
        map_add':=fun _ _ => rfl }
    have hπQ_surj:Surjective πQ:=fun y =>
      ⟨⟨Fin.snoc y.fe 0,
        fun p=>if h:p.1 < m then y.fa ⟨p.1,h⟩ else 0,
        fun p=>if h:p.1 < m then y.fb ⟨p.1,h⟩ else 0,
        fun p=>if h:p.1 < m then y.fc ⟨p.1,h⟩ else 0⟩,by
        rw [ext_iff'];refine ⟨funext fun i => @Fin.snoc_castSucc (m+1) (fun _ => K) 0 y.fe i,
          funext fun p=>dif_pos p.2,funext fun p=>dif_pos p.2,funext fun p=>dif_pos p.2⟩⟩
    have hπQ_ker:RingHom.ker πQ=J:=by
      ext x;change πQ x=0↔x∈J;rw [ext_iff']
      refine ⟨fun ⟨h1,h2,h3,h4⟩ =>
        ⟨fun i hi=>by
           have hlt:i.1 < m+1:=by have:=i.2;have:i.1≠m+1:=fun h=>hi (Fin.ext h);omega
           exact zCf h1 ⟨i.1,hlt⟩,
         fun p hp=>by
           have hlt:p.1 < m:=by have:=p.2;have:p.1≠m:=fun h=>hp (Fin.ext h);omega
           exact ⟨zCf h2 ⟨p.1,hlt⟩,zCf h3 ⟨p.1,hlt⟩,zCf h4 ⟨p.1,hlt⟩⟩⟩,
        fun ⟨h1,h2⟩ =>
          ⟨funext fun i=>h1 i.castSucc (Fin.castSucc_ne_last i),
           funext fun p=>(h2 ⟨p.1,zL1 p.2⟩ fun h=>by have hv:p.1=m:=zCA Fin.val h;have hp2:p.1 < m:=p.2;omega).1,
           funext fun p=>(h2 ⟨p.1,zL1 p.2⟩ fun h=>by have hv:p.1=m:=zCA Fin.val h;have hp2:p.1 < m:=p.2;omega).2.1,
           funext fun p=>(h2 ⟨p.1,zL1 p.2⟩ fun h=>by
             have hv:p.1=m:=zCA Fin.val h;have hp2:p.1 < m:=p.2;omega).2.2⟩⟩
    let qEqv:(Qa K N⧸J) ≃+* Qa K (m+1) :=
      (Ideal.quotEquivOfEq hπQ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπQ_surj)
    exact IsQuasiHereditary.step (Qa K N) J vdp ⟨vb4,vc1,vb6⟩
      (qp qEqv ih)
lemma qca (hn:2 ≤ n) (p:Fin (n-1)) :
    Module.Injective (Qa K n) ((qg K n).Qh ⟨p.1,zL1 p.2⟩):=by
  let S:=qg K n
  let ip:Fin n:=⟨p.1,zL1 p.2⟩
  let τ : Qa K n →ₗ[K] K :=
    { toFun:=fun x=>∑ q:Fin (n-1),x.fc q
      map_add':=fun x y=>zSD
      map_smul':=fun c x=>by change (∑ q,c*x.fc q)=c*∑ q,x.fc q;rw [zFm] }
  let Φ : S.Qh ip →ₗ[Qa K n] S.Inj ip :=
    { toFun:=fun y =>
        { toFun:=fun x => τ (x.1*y.1)
          map_add':=fun a b=>by show τ ((a.1+b.1)*y.1) = _;rw [zam,zMa]
          map_smul':=fun c a=>by change τ (c•a.1*y.1)=c • τ (a.1*y.1);rw [zMA,zMs] }
      map_add':=fun u v=>zLE fun x=>by change τ (x.1*(u.1+v.1)) = τ (x.1*u.1) + τ (x.1*v.1);rw [zma,zMa]
      map_smul':=fun r u=>zLE fun x =>
        zCA τ (zAs x.1 r u.1).symm }
  have hΦ_inj:Injective Φ:=fun u v h=>by
    classical
    rw [← zSZ];let y:=u-v
    have hy0:∀ x:S.Qn ip,τ (x.1*y.1)=0:=fun x =>
      zCA (fun f=>f x) (show Φ y=0 by rw [zM3,h,zsf])
    have hye:=(ext_iff' _ _).mp y.2
    have vgm:∀ i,i≠ip → y.1.fe i=0:=fun i hi=>by
      have:=(zCf hye.1 i).symm;simp [S,qg,mul_def,qe,mkE,hi] at this;exact this
    have vhz:∀ q,q≠p → y.1.fc q=0:=fun q hq=>by
      have:=(zCf hye.2.2.2 q).symm
      have hne:(⟨q.1,zL1 q.2⟩:Fin n)≠ip:=fun h'=>hq (Fin.ext (by have hv:=zCA Fin.val h';dsimp [ip] at hv;exact hv))
      simp only [S,qg,mul_def,qe,mkE] at this;split_ifs at this <;> simp [hne] at this <;> exact this
    have vg1:∀ q,q≠p → y.1.fb q=0:=fun q hq=>by
      have:=(zCf hye.2.2.1 q).symm
      have hne:(⟨q.1,zL1 q.2⟩:Fin n)≠ip:=fun h'=>hq (Fin.ext (by have hv:=zCA Fin.val h';dsimp [ip] at hv;exact hv))
      simp [S,qg,mul_def,qe,mkE,hne] at this;exact this
    have vhm:∀ q:Fin (n-1),q.1+1≠p.1 → y.1.fa q=0:=fun q hq=>by
      have:=(zCf hye.2.1 q).symm
      have hne:(⟨q.1+1,zL3 q.2⟩:Fin n)≠ip:=fun h'=>hq (zCA Fin.val h')
      simp [S,qg,mul_def,qe,mkE,hne] at this;exact this
    have ven:y.1.fe ip=0:=by
      have h1:=hy0 ⟨mkC p,by
        show mkE ip*mkC p=mkC p;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkE,mkC,qe],by ext;simp [mul_def,mkE,mkC,qe],
          by ext;simp [mul_def,mkE,mkC,qe],funext fun q=>by
            simp only [mul_def,mkE,mkC,qe];split_ifs <;> by_cases hq:q=p <;> simp [hq,ip]⟩⟩
      change (∑ q:Fin (n-1),(mkC p*y.1).fc q)=0 at h1;rw [zF1 p] at h1
      · simp only [mul_def,qe,mkC] at h1;split_ifs at h1 <;> simpa [ip] using h1
      · intro q _ hqp;simp only [mul_def,qe,mkC];split_ifs <;> simp [hqp]
      · intro h';exact absurd (zMU p) h'
    have vhi:y.1.fc p=0:=by
      have h1:=hy0 ⟨mkE ip,S.e_idem ip⟩
      have vfh:(mkE ip*y.1).fc=fun q=>if q=p then y.1.fc p else 0 :=
        funext fun q=>by
          simp only [mul_def,qe,mkE];split_ifs with h0 hq hq
          · subst hq;simp [ip]
          · have hne:(⟨q.1,zL1 q.2⟩:Fin n)≠ip:=fun h'=>hq (Fin.ext (by have hv:=zCA Fin.val h';dsimp [ip] at hv;exact hv))
            simp [hne]
          · subst hq;simp [ip]
          · have hne:(⟨q.1,zL1 q.2⟩:Fin n)≠ip:=fun h'=>hq (Fin.ext (by have hv:=zCA Fin.val h';dsimp [ip] at hv;exact hv))
            simp [hne]
      change (∑ q,(mkE ip*y.1).fc q)=0 at h1;rw [vfh] at h1;simpa using h1
    have vet:y.1.fb p=0:=by
      have h1:=hy0 ⟨mkA p,by
        show mkE ip*mkA p=mkA p;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkE,mkA,qe],
          funext fun q=>by by_cases hq:q=p <;> simp [mul_def,mkE,mkA,qe,hq,ip],
          by ext;simp [mul_def,mkE,mkA,qe],funext fun _=>by simp only [mul_def,mkE,mkA,qe];split_ifs <;> simp⟩⟩
      change (∑ q,(mkA p*y.1).fc q)=0 at h1;rw [zF1 p] at h1
      · simp only [mul_def,qe,mkA] at h1;split_ifs at h1 <;> simpa using h1
      · intro q _ hqp;simp only [mul_def,qe,mkA];split_ifs <;> simp [hqp]
      · intro h';exact absurd (zMU p) h'
    have vb5:∀ q:Fin (n-1),y.1.fa q=0:=fun q=>by
      by_cases hqp:q.1+1=p.1
      · have h1:=hy0 ⟨mkB q,by
          show mkE ip*mkB q=mkB q;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkE,mkB,qe],by ext;simp [mul_def,mkE,mkB,qe],
            funext fun r=>by
              by_cases hr:r=q
              · subst hr;have:(⟨r.1+1,by omega⟩:Fin n)=ip:=Fin.ext hqp;simp [mul_def,mkE,mkB,qe,this]
              · simp [mul_def,mkE,mkB,qe,hr],
            funext fun _=>by simp only [mul_def,mkE,mkB,qe];split_ifs <;> simp⟩⟩
        change (∑ r,(mkB q*y.1).fc r)=0 at h1;rw [zF1 p] at h1
        · have hp0:0 < p.1:=by omega
          have hpq:(⟨p.1-1,by omega⟩:Fin (n-1))=q:=Fin.ext (by dsimp;omega)
          simp only [mul_def,qe,mkB] at h1;rw [dif_pos hp0,hpq] at h1;simpa using h1
        · intro r _ hrp
          simp only [mul_def,qe,mkB];split_ifs with hr0
          · have hne:(⟨r.1-1,by omega⟩:Fin (n-1))≠q:=fun h' =>
              hrp (Fin.ext (by have:=zCA Fin.val h';dsimp at this;omega))
            simp [hne]
          · simp
        · intro h';exact absurd (zMU p) h'
      · exact vhm q hqp
    exact zSE ((ext_iff' y.1 0).mpr
      ⟨funext fun i=>if hi:i=ip then hi ▸ ven else vgm i hi,
       funext vb5,
       funext fun q=>if hq:q=p then hq ▸ vet else vg1 q hq,
       funext fun q=>if hq:q=p then hq ▸ vhi else vhz q hq⟩)
  have vbm:S.qea (S.Qh ip)=S.qea (S.Inj ip):=by
    rw [S.qa8 _ (S.q7 ip),S.qa8 _ (S.qan ip)]
    refine zFC rfl fun s _ => ?_
    rw [S.qfe,S.qgm]
    exact zLF
      { toFun:=fun x=>⟨⟨x.1.fe,x.1.fb,x.1.fa,x.1.fc⟩,by
          have h2:=(ext_iff' _ _).mp x.2.2
          rw [ext_iff'];refine ⟨funext fun j=>by
              have:=zCf h2.1 j;simp only [mul_def,qe] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h2.2.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h2.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h2.2.2.2 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢
              split_ifs at this ⊢ <;> (simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc])⟩,by
          have h1:=(ext_iff' _ _).mp x.2.1
          rw [ext_iff'];refine ⟨funext fun j=>by
              have:=zCf h1.1 j;simp only [mul_def,qe] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h1.2.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h1.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h1.2.2.2 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢
              split_ifs at this ⊢ <;> (simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc])⟩⟩
        invFun:=fun x=>⟨⟨x.1.fe,x.1.fb,x.1.fa,x.1.fc⟩,by
          have h2:=(ext_iff' _ _).mp x.2.2
          rw [ext_iff'];refine ⟨funext fun j=>by
              have:=zCf h2.1 j;simp only [mul_def,qe] at this ⊢;rwa [zmc],
            funext fun q=>by have:=zCf h2.2.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by have:=zCf h2.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h2.2.2.2 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢
              split_ifs at this ⊢ <;> (simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc])⟩,by
          have h1:=(ext_iff' _ _).mp x.2.1
          rw [ext_iff'];refine ⟨funext fun j=>by
              have:=zCf h1.1 j;simp only [mul_def,qe] at this ⊢;rwa [zmc],
            funext fun q=>by have:=zCf h1.2.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by have:=zCf h1.2.1 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢;simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc],
            funext fun q=>by
              have:=zCf h1.2.2.2 q;simp only [S,qg,mul_def,qe,mkE] at this ⊢
              split_ifs at this ⊢ <;> (simp only [Pi.zero_apply,zm0,z0m,za0,z0a] at this ⊢;rwa [zmc])⟩⟩
        map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl
        left_inv:=fun _ => rfl,right_inv:=fun _ => rfl }
  have hΦ_surj:Surjective Φ:=by
    let _ : Module K (S.Qh ip):=Module.compHom (S.Qh ip) (algebraMap K (Qa K n))
    let _ : Module K (S.Inj ip):=Module.compHom (S.Inj ip) (algebraMap K (Qa K n))
    have:FiniteDimensional K (S.Qh ip):=S.q7 ip
    have:FiniteDimensional K (S.Inj ip):=S.qan ip
    let ΦK:S.Qh ip →ₗ[K] S.Inj ip :=
      { toFun := Φ,map_add':=zMa Φ,map_smul':=fun c x=>zMs Φ (algebraMap K _ c) x }
    have hrk:=zRK ΦK
    have hk0:finrank K (LinearMap.ker ΦK)=0:=by
      rw [LinearMap.ker_eq_bot.mpr (show Injective ΦK from hΦ_inj)];exact finrank_bot K _
    have hfr:finrank K (LinearMap.range ΦK)=finrank K (S.Inj ip):=by
      have hd:finrank K (S.Qh ip)=finrank K (S.Inj ip):=vbm;omega
    change Surjective ΦK;rw [← zRT];exact zEF hfr
  let eqv:=zLB Φ ⟨hΦ_inj,hΦ_surj⟩
  exact qb0 eqv.toLinearMap eqv.symm.toLinearMap eqv.symm_apply_apply
    (S.qa5 ip)
structure Qy (K:Type):Type where
  top:K
  bot:K
lemma qr {K:Type} {x y:Qy K} (h1:x.top=y.top) (h2:x.bot=y.bot) :
    x=y:=by cases x;cases y;cases h1;cases h2;rfl
instance qfg:ZAG (Qy K) where
  zero:=⟨0,0⟩
  add x y:=⟨x.top+y.top,x.bot+y.bot⟩
  neg x:=⟨-x.top,-x.bot⟩
  sub x y:=⟨x.top-y.top,x.bot-y.bot⟩
  nsmul k x:=⟨k•x.top,k•x.bot⟩
  zsmul k x:=⟨k•x.top,k•x.bot⟩
  add_assoc _ _ _ := qr (zaa _ _ _) (zaa _ _ _)
  zero_add _ := qr (z0a _) (z0a _)
  add_zero _ := qr (za0 _) (za0 _)
  add_comm _ _ := qr (zac _ _) (zac _ _)
  neg_add_cancel _ := qr (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := qr (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := qr (z0s ℕ _) (z0s ℕ _)
  nsmul_succ _ _ := qr (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := qr (z0s ℤ _) (z0s ℤ _)
  zsmul_succ' _ _ := qr (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := qr (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
def Q9 (K:Type) (n:ℕ) (_:Fin (n-1)):Type:=Qy K
instance dModGroup (p:Fin (n-1)):ZAG (Q9 K n p):=qfg
instance dModModule (p:Fin (n-1)):Module (Qa K n) (Q9 K n p) where
  smul r x:=⟨r.fe ⟨p.1+1,zL3 p.2⟩*x.top,
               r.fe ⟨p.1,zL1 p.2⟩*x.bot+r.fa p*x.top⟩
  one_smul x:=qr (z1m _) (by show 1*x.bot+0*x.top=x.bot;ring)
  mul_smul r s x:=qr (zAs _ _ _) (by
    show (r.fe ⟨p.1,zL1 p.2⟩*s.fe ⟨p.1,zL1 p.2⟩)*x.bot+(r.fe ⟨p.1,zL1 p.2⟩*s.fa p+r.fa p*s.fe ⟨p.1+1,zL3 p.2⟩)*x.top =
      r.fe ⟨p.1,zL1 p.2⟩*(s.fe ⟨p.1,zL1 p.2⟩*x.bot+s.fa p*x.top)+r.fa p*(s.fe ⟨p.1+1,zL3 p.2⟩*x.top);ring)
  smul_zero r:=qr (zm0 _) (by show r.fe _ * 0+r.fa p*0=0;ring)
  smul_add r x y:=qr (zma _ _ _) (by
    show r.fe _ * (x.bot+y.bot)+r.fa p*(x.top+y.top) =
      (r.fe _ * x.bot+r.fa p*x.top)+(r.fe _ * y.bot+r.fa p*y.top);ring)
  add_smul r s x:=qr (zam _ _ _) (by
    show (r.fe _ + s.fe _)*x.bot+(r.fa p+s.fa p)*x.top =
      (r.fe _ * x.bot+r.fa p*x.top)+(s.fe _ * x.bot+s.fa p*x.top);ring)
  zero_smul x:=qr (z0m _) (by show 0*x.bot+0*x.top=0;ring)
def Q8 (K:Type) (n:ℕ) (_:Fin (n-1)):Type:=Qy K
instance uModGroup (p:Fin (n-1)):ZAG (Q8 K n p):=qfg
instance uModModule (p:Fin (n-1)):Module (Qa K n) (Q8 K n p) where
  smul r x:=⟨r.fe ⟨p.1,zL1 p.2⟩*x.top,
               r.fe ⟨p.1+1,zL3 p.2⟩*x.bot+r.fb p*x.top⟩
  one_smul x:=qr (z1m _) (by show 1*x.bot+0*x.top=x.bot;ring)
  mul_smul r s x:=qr (zAs _ _ _) (by
    show (r.fe ⟨p.1+1,zL3 p.2⟩*s.fe ⟨p.1+1,zL3 p.2⟩)*x.bot+(r.fe ⟨p.1+1,zL3 p.2⟩*s.fb p+r.fb p*s.fe ⟨p.1,zL1 p.2⟩)*x.top =
      r.fe ⟨p.1+1,zL3 p.2⟩*(s.fe ⟨p.1+1,zL3 p.2⟩*x.bot+s.fb p*x.top)+r.fb p*(s.fe ⟨p.1,zL1 p.2⟩*x.top);ring)
  smul_zero r:=qr (zm0 _) (by show r.fe _ * 0+r.fb p*0=0;ring)
  smul_add r x y:=qr (zma _ _ _) (by
    show r.fe _ * (x.bot+y.bot)+r.fb p*(x.top+y.top) =
      (r.fe _ * x.bot+r.fb p*x.top)+(r.fe _ * y.bot+r.fb p*y.top);ring)
  add_smul r s x:=qr (zam _ _ _) (by
    show (r.fe _ + s.fe _)*x.bot+(r.fb p+s.fb p)*x.top =
      (r.fe _ * x.bot+r.fb p*x.top)+(s.fe _ * x.bot+s.fb p*x.top);ring)
  zero_smul x:=qr (z0m _) (by show 0*x.bot+0*x.top=0;ring)
lemma qfq (hn:2 ≤ n) :
    dominantDim (Qa K n)=((2*n-2:ℕ):ℕ∞):=by
  classical
  let S:=qg K n
  have vcf:∀ {M P Q:Type} [ZAG M] [Module (Qa K n) M]
      [ZAG P] [Module (Qa K n) P] [ZAG Q] [Module (Qa K n) Q]
      [Projective (Qa K n) P] (hPi:Module.Injective (Qa K n) P)
      (f:M →ₗ[Qa K n] P) (π : P →ₗ[Qa K n] Q),
      Injective f → Surjective π → LinearMap.ker π = f.range →
      (∀ z:P,z≠0 → (∀ r:Qa K n,r.fe=0 → r•z=0) → z∈f.range) →
      ∀ d:ℕ,ModuleDomDimAtLeast (Qa K n) (d+1) M ↔
        ModuleDomDimAtLeast (Qa K n) d Q:=by
    intro M P Q _ _ _ _ _ _ _ hPi f π hf hπ hex hess d
    let qEqv:(P⧸f.range) ≃ₗ[Qa K n] Q :=
      (Submodule.quotEquivOfEq _ _ hex.symm).trans (π.quotKerEquivOfSurjective hπ)
    refine ⟨?_,fun hd=>⟨P,inferInstance,inferInstance,inferInstance,hPi,f,hf,
      (qm qEqv d).mpr hd⟩⟩
    rintro ⟨E,gE,mE,hpE,hiE,g,hg,hdE⟩
    let _ := gE;let _ := mE;have:=hpE;have:=hiE;have:=hPi
    obtain ⟨α,hα⟩:=Module.Injective.out f hf g
    have hα_inj:Injective α:=fun a b hab=>by
      by_contra hne
      obtain ⟨z,hz_sp,hz0,hzJ⟩:∃ z∈Submodule.span (Qa K n) {a-b},
          z≠0∧∀ r∈jacobson (Qa K n),r•z=0:=by
        classical
        let w0:P:=a-b
        have hw0:w0∈Submodule.span (Qa K n) {a-b}:=Submodule.subset_span rfl
        have vfn:w0≠0:=sub_ne_zero.mpr hne
        by_cases h1:∀ r:Qa K n,r.fe=0 → r•w0=0
        · exact ⟨w0,hw0,vfn,fun r hr=>h1 r (by rwa [qaw] at hr)⟩
        · push Not at h1;obtain ⟨r1,hr1,hw1_ne⟩:=h1
          have hw1:r1•w0∈Submodule.span (Qa K n) {a-b}:=Submodule.smul_mem _ r1 hw0
          by_cases h2:∀ r:Qa K n,r.fe=0 → r•(r1•w0)=0
          · exact ⟨r1•w0,hw1,hw1_ne,fun r hr=>h2 r (by rwa [qaw] at hr)⟩
          · push Not at h2;obtain ⟨r2,hr2,hw2_ne⟩:=h2
            refine ⟨r2•(r1•w0),Submodule.smul_mem _ r2 hw1,hw2_ne,fun r3 hr3 => ?_⟩
            rw [qaw] at hr3;rw [← mul_smul,← mul_smul]
            have h0:r3*r2*r1=0:=by
              have h32:(r3*r2).fe=0∧(r3*r2).fa=0∧(r3*r2).fb=0 :=
                ⟨funext fun i=>by show r3.fe i*r2.fe i=0;rw [hr3];simp,
                 funext fun q=>by show r3.fe _ * r2.fa q+r3.fa q*r2.fe _ = 0;rw [hr3,hr2];simp,
                 funext fun q=>by show r3.fe _ * r2.fb q+r3.fb q*r2.fe _ = 0;rw [hr3,hr2];simp⟩
              rw [ext_iff'];refine ⟨funext fun i=>by show (r3*r2).fe i * _ = 0;rw [h32.1];simp,
                funext fun q=>by show (r3*r2).fe _ * _ + (r3*r2).fa q * _ = 0;rw [h32.1,h32.2.1];simp,
                funext fun q=>by show (r3*r2).fe _ * _ + (r3*r2).fb q * _ = 0;rw [h32.1,h32.2.2];simp,
                funext fun q=>by show (r3*r2).fe _ * _ + (r3*r2).fc q*r1.fe _ + (r3*r2).fa q * _ + _ = 0;rw [h32.1,h32.2.1,h32.2.2,hr1];split_ifs <;> simp⟩
            rw [h0,z0s]
      have hαz : α z=0:=Submodule.span_induction
        (fun w hw=>by rcases hw with rfl;rw [zM3,hab,zsf])
        (zMz α) (fun u v _ _ hu hv=>by rw [zMa,hu,hv,za0])
        (fun r u _ hu=>by rw [zMs,hu,zs0]) hz_sp
      obtain ⟨m,rfl⟩:=hess z hz0 fun r hr=>hzJ r (by rw [qaw];exact hr)
      exact hz0 (by rw [hg ((hα m).symm.trans hαz |>.trans (zMz g).symm),zMz])
    obtain ⟨β,hβ⟩:=Module.Injective.out α hα_inj LinearMap.id
    let Kβ := LinearMap.ker β
    let qMap:E →ₗ[Qa K n] Q × Kβ :=
      { toFun:=fun e=>(π (β e),⟨e - α (β e),by rw [zMK,zM3,hβ,zIA,zsf]⟩)
        map_add':=fun a b=>Prod.ext (by simp) (zSE (by simp;abel))
        map_smul':=fun r a=>Prod.ext (by simp) (zSE (by simp [smul_sub])) }
    have hqS:Surjective qMap:=fun ⟨q,v⟩=>by
      obtain ⟨p,rfl⟩:=hπ q
      exact ⟨α p+v.1,Prod.ext
        (by show π (β (α p+v.1)) = π p;rw [zMa,hβ,zIA,LinearMap.mem_ker.mp v.2,za0])
        (zSE (by
                         show α p+v.1 - α (β (α p+v.1))=v.1
                         rw [zMa,hβ,zIA,LinearMap.mem_ker.mp v.2,za0,add_sub_cancel_left]))⟩
    have hqK:qMap.ker=g.range:=by
      ext e;refine ⟨fun he => ?_,fun ⟨m,hm⟩ => ?_⟩
      · obtain ⟨m,hm⟩:=hex ▸ LinearMap.mem_ker.mpr (zCA Prod.fst he)
        have hev:e = α (β e):=sub_eq_zero.mp (zCA (fun p=>p.2.1) he);exact ⟨m,by rw [hev,← hm,hα m]⟩
      · subst hm;have hβg : β (g m)=f m:=by rw [← hα m,hβ,zIA]
        exact Prod.ext (by show π (β (g m))=0;rw [hβg];exact LinearMap.mem_ker.mp (hex ▸ ⟨m,rfl⟩))
          (zSE (by show g m - α (β (g m))=0;rw [hβg,hα m,zsf]))
    let eEqv:(E⧸g.range) ≃ₗ[Qa K n] Q × Kβ :=
      (Submodule.quotEquivOfEq _ _ hqK.symm).trans (qMap.quotKerEquivOfSurjective hqS)
    exact ((qae d).mp ((qm eEqv d).mp hdE)).1
  have vbo:∀ (j:Fin n) (z:S.Qh j),
      (∀ i,i≠j → z.1.fe i=0) ∧
      (∀ q:Fin (n-1),q.1+1≠j.1 → z.1.fa q=0) ∧
      (∀ q:Fin (n-1),q.1≠j.1 → z.1.fb q=0) ∧
      (∀ q:Fin (n-1),q.1≠j.1 → z.1.fc q=0):=fun j z=>by
    have hz:=(ext_iff' _ _).mp z.2
    have h0:∀ i:Fin n,i≠j → (S.e j).fe i=0:=fun i hi =>
      zPN (M:=fun _:Fin n=>K) hi 1
    refine ⟨fun i hi=>by
        have h:=(zCf hz.1 i).symm;change z.1.fe i=z.1.fe i*(S.e j).fe i at h
        rw [h0 i hi,zm0] at h;exact h,
      fun q hq=>by
        have h:=(zCf hz.2.1 q).symm
        change z.1.fa q=z.1.fe _ * 0+z.1.fa q*(S.e j).fe _ at h
        rw [h0 _ (fun e=>hq (zCA Fin.val e)),zm0,zm0,za0] at h;exact h,
      fun q hq=>by
        have h:=(zCf hz.2.2.1 q).symm
        change z.1.fb q=z.1.fe _ * 0+z.1.fb q*(S.e j).fe _ at h
        rw [h0 _ (fun e=>hq (zCA Fin.val e)),zm0,zm0,za0] at h;exact h,
      fun q hq=>by
        have h:=(zCf hz.2.2.2 q).symm
        change z.1.fc q=z.1.fe _ * 0+z.1.fc q*(S.e j).fe _ + z.1.fa q*0 +
          (if hq0:0 < q.1 then z.1.fb _ * 0 else 0) at h
        rw [h0 _ (fun e=>hq (zCA Fin.val e))] at h;split_ifs at h <;> simpa using h⟩
  have vc7:∀ j:Fin n,(mkE j:Qa K n)*mkE j=mkE j:=(qg K n).e_idem
  have vat:∀ (p:Fin (n-1)) (z:S.Qh ⟨p.1,zL1 p.2⟩),
      (∀ r:Qa K n,r.fe=0 → r•z=0) → z.1=z.1.fc p•mkC p:=fun p z hz=>by
    let ip:Fin n:=⟨p.1,zL1 p.2⟩
    have hze:=(ext_iff' _ _).mp z.2
    have ven:z.1.fe ip=0:=by
      have:=zCf (zCA (fun w=>w.1.fb) (hz (mkB p) rfl)) p
      change (mkB p*z.1).fb p=0 at this;simpa [mul_def,qe,mkB] using this
    have vet:z.1.fb p=0:=by
      have h:=zCf (zCA (fun w=>w.1.fc) (hz (mkA p) rfl)) p
      change (0:K) * _ + 0 * _ + (mkA p).fa p*z.1.fb p+(if h0:0 < p.1 then (0:K) * _ else 0)=0 at h
      rw [show (mkA p:Qa K n).fa p=1 from zP1 p 1] at h
      split_ifs at h <;> simpa using h
    have vb5:∀ q:Fin (n-1),z.1.fa q=0:=fun q=>by
      by_cases hqp:q.1+1=p.1
      · have:=zCf (zCA (fun w=>w.1.fc) (hz (mkB q) rfl)) p
        have hp0:0 < p.1:=by omega
        have hpq:(⟨p.1-1,by omega⟩:Fin (n-1))=q:=Fin.ext (by dsimp;omega)
        change (0:K) * _ + 0 * _ + 0 * _ + (if h0:0 < p.1 then (mkB q).fb ⟨p.1-1,by omega⟩*z.1.fa ⟨p.1-1,by omega⟩ else 0)=0 at this
        rw [dif_pos hp0,hpq,show (mkB q:Qa K n).fb q=1 from zP1 q 1] at this;simpa using this
      · have:=(zCf hze.2.1 q).symm
        have hne:(⟨q.1+1,zL3 q.2⟩:Fin n)≠ip:=fun h=>hqp (by have hv:=zCA Fin.val h;dsimp [ip] at hv;exact hv)
        simp only [mul_def,qe] at this;dsimp only [S,qg,mkE] at this;rw [zPN hne] at this;simpa using this
    rw [ext_iff'];refine ⟨funext fun i=>by
        simp only [qf1,mkC,zPM,Pi.zero_apply,zs0]
        by_cases hi : i = ip; · exact hi ▸ ven
        · have:=(zCf hze.1 i).symm
          have hs:(S.e ip).fe i=0:=zPN (M:=fun _:Fin n=>K) hi 1
          simp only [mul_def,qe] at this;rw [hs,zm0] at this;exact this,
      funext fun q=>by simp only [qgf,mkC,zPM,Pi.zero_apply,zs0];exact vb5 q,
      funext fun q=>by
        simp only [qgs,mkC,zPM,Pi.zero_apply,zs0]
        by_cases hq : q = p; · exact hq ▸ vet
        · have:=(zCf hze.2.2.1 q).symm
          have hne:(⟨q.1,zL1 q.2⟩:Fin n)≠ip:=fun h=>hq (Fin.ext (by have hv:=zCA Fin.val h;dsimp [ip] at hv;exact hv))
          simp only [mul_def,qe] at this;dsimp only [S,qg,mkE] at this;rw [zPN hne] at this;simpa using this,
      funext fun q=>by
        change z.1.fc q=z.1.fc p*(Pi.single p (1:K):Fin (n-1) → K) q
        by_cases hq : q = p; · subst hq; simp
        · simp only [zPN hq,zm0]
          have:=(zCf hze.2.2.2 q).symm
          have hne:(⟨q.1,zL1 q.2⟩:Fin n)≠ip:=fun h=>hq (Fin.ext (by have hv:=zCA Fin.val h;dsimp [ip] at hv;exact hv))
          simp only [mul_def,qe] at this;dsimp only [S,qg,mkE] at this
          split_ifs at this <;> (rw [zPN hne] at this;simpa using this)⟩
  have vch:∀ p:Fin (n-1),
      ∃ f:Q9 K n p →ₗ[Qa K n] S.Qh ⟨p.1,zLL p.2 (Nat.sub_le n 1)⟩,
        Injective f ∧
        (∀ z:S.Qh ⟨p.1,zLL p.2 (Nat.sub_le n 1)⟩,z∈f.range ↔
          z.1.fe ⟨p.1,zLL p.2 (Nat.sub_le n 1)⟩=0 ∧
            ∀ q:Fin (n-1),q.1+1=p.1 → z.1.fa q=0) :=
    fun p=>by
      let ip:Fin n:=⟨p.1,zL1 p.2⟩
      have hbP:(mkB p:Qa K n)*mkE ip=mkB p:=by
        rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkB,mkE,qe],by ext;simp [mul_def,mkB,mkE,qe],
          funext fun q=>by by_cases h:q=p <;> simp [mul_def,mkB,mkE,qe,h,ip],
          funext fun _=>by simp only [mul_def,mkB,mkE,qe];split_ifs <;> simp⟩
      have hcP:(mkC p:Qa K n)*mkE ip=mkC p:=by
        rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkC,mkE,qe],by ext;simp [mul_def,mkC,mkE,qe],
          by ext;simp [mul_def,mkC,mkE,qe],
          funext fun q=>by simp only [mul_def,mkC,mkE,qe];split_ifs <;> by_cases h:q=p <;> simp [h,ip]⟩
      let f:Q9 K n p →ₗ[Qa K n] S.Qh ip :=
        { toFun:=fun x=>⟨x.top•mkB p+x.bot•mkC p,by
            show _ * mkE ip = _;rw [zam,zMA,zMA,hbP,hcP]⟩
          map_add':=fun a b=>zSE (by
            show (a.top+b.top) • _ + (a.bot+b.bot) • _ =
              (a.top • _ + a.bot • _)+(b.top • _ + b.bot • _)
            rw [zas,zas];abel)
          map_smul':=fun r x=>zSE (by
            show (r.fe _ * x.top)•mkB p+(r.fe ip*x.bot+r.fa p*x.top)•mkC p =
              r*(x.top•mkB p+x.bot•mkC p)
            rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkB,mkC,qe,q5,qaq],by ext;simp [mul_def,mkB,mkC,qe,q5,qaq],
              funext fun q=>by
                simp only [mul_def,qe,qaq,q5,zPA,zPM,zEM]
                by_cases h:q=p <;> simp [mkB,mkC,h],
              funext fun q=>by
                simp only [mul_def,qe,qaq,q5,zPA,zPM,zEM]
                split_ifs <;> (by_cases h : q = p; · subst h; simp [mkB, mkC, ip]
                               · simp [mkB,mkC,h])⟩) }
      refine ⟨f,fun a b h => ?_,fun z=>⟨fun ⟨x,hx⟩ => ?_,fun ⟨h1,h2⟩ => ?_⟩⟩
      · have hfb:=zCf (zCA (fun w=>w.1.fb) h) p
        have hfc:=zCf (zCA (fun w=>w.1.fc) h) p
        simp only [f,zCM,zAH,qaq,q5,mkB,mkC,zPA,zPM,zEM] at hfb hfc
        have ht:a.top=b.top:=by simpa using hfb
        have hb:a.bot=b.bot:=by simpa using hfc
        cases a;cases b;exact congrArg₂ Qy.mk ht hb
      · rw [← hx];exact ⟨by change x.top*0+x.bot*0=0;ring,fun _ _=>by change x.top*0+x.bot*0=0;ring⟩
      · refine ⟨⟨z.1.fb p,z.1.fc p⟩,zSE ?_⟩
        have hpc:=vbo ip z
        change z.1.fb p•mkB p+z.1.fc p•mkC p=z.1;rw [ext_iff']
        refine ⟨funext fun i=>(by change z.1.fb p*0+z.1.fc p*0=0;ring : _ = (0:K)).trans
            (if hi:i=ip then by rw [hi];exact h1 else hpc.1 i hi).symm,
          funext fun q=>(by change z.1.fb p*0+z.1.fc p*0=0;ring : _ = (0:K)).trans
            (if hq:q.1+1=p.1 then h2 q hq else hpc.2.1 q hq).symm,
          funext fun q=>by
            change z.1.fb p*(mkB p).fb q+z.1.fc p*0=z.1.fb q
            by_cases hq : q = p; · subst hq; simp [mkB]
            · rw [hpc.2.2.1 q (fun e=>hq (Fin.ext e))];simp [mkB,hq],
          funext fun q=>by
            change z.1.fb p*0+z.1.fc p*(mkC p).fc q=z.1.fc q
            by_cases hq : q = p; · subst hq; simp [mkC]
            · rw [hpc.2.2.2 q (fun e=>hq (Fin.ext e))];simp [mkC,hq]⟩
  have vf4:∀ (k:ℕ) (hk:k < n-1) (d:ℕ),
      ModuleDomDimAtLeast (Qa K n) (k+1+d) (Q9 K n ⟨k,hk⟩) ↔
        ModuleDomDimAtLeast (Qa K n) d (S.Qf ⟨0,by omega⟩):=by
    intro k
    induction k with
    | zero =>
      intro hk d
      let p0:Fin (n-1):=⟨0,hk⟩
      let i0:Fin n:=⟨0,by omega⟩
      obtain ⟨f,hf,vdq⟩:=vch p0
      let π : S.Qh i0 →ₗ[Qa K n] S.Qf i0 :=
        { toFun:=fun z=>⟨z.1.fe i0⟩
          map_add':=fun _ _ => rfl
          map_smul':=fun r z=>zCA Qb.Qf.mk (by
            show r.fe i0*z.1.fe i0=S.coord i0 r*z.1.fe i0
            have hc:S.coord i0 r=r.fe i0:=S.qa7 i0 r (r.fe i0) (by
              rw [qaw];ext j
              show (mkE i0).fe j*r.fe j*(mkE i0).fe j-(r.fe i0*1)*(mkE i0).fe j=0
              by_cases h:j=i0 <;> simp [mkE,h])
            rw [hc]) }
      rw [show 0+1+d=d+1 by omega]
      exact vcf (qca hn p0) f π hf
        (fun ⟨c⟩=>⟨⟨c•mkE i0,by
                                     show (c•mkE i0)*mkE i0 = _
                                     have vbk:(mkE i0:Qa K n)*mkE i0=mkE i0:=(qg K n).e_idem i0;rw [zMA,vbk]⟩,
          zCA Qb.Qf.mk (by show c*(mkE i0).fe i0=c;simp [mkE])⟩)
        (by ext z;rw [vdq];exact ⟨fun h=>⟨zCA Qb.Qf.val h,fun q hq=>by change q.1+1=0 at hq;omega⟩,
          fun ⟨h,_⟩=>zCA Qb.Qf.mk h⟩)
        (fun z _ hz=>(vdq z).mpr ⟨by rw [vat p0 z hz];simp [qf1,mkC],fun q hq=>by change q.1+1=0 at hq;omega⟩) d
    | succ k ih =>
      intro hk d
      let pk:Fin (n-1):=⟨k+1,hk⟩
      let pm:Fin (n-1):=⟨k,by omega⟩
      let ik:Fin n:=⟨k+1,by omega⟩
      obtain ⟨f,hf,vdq⟩:=vch pk
      let π : S.Qh ik →ₗ[Qa K n] Q9 K n pm :=
        { toFun:=fun z=>⟨z.1.fe ik,z.1.fa pm⟩
          map_add':=fun _ _ => rfl
          map_smul':=fun _ _ => rfl }
      have hπ : Surjective π:=fun ⟨t,b⟩ =>
        ⟨⟨t•mkE ik+b•mkA pm,by
          show (t•mkE ik+b•mkA pm)*mkE ik = _
          have vbk:∀ j:Fin n,(mkE j:Qa K n)*mkE j=mkE j:=(qg K n).e_idem;rw [zam,zMA,zMA,vbk]
          congr 2;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkE,qe],
            funext fun q=>by by_cases h:q=pm <;> simp [mul_def,mkA,mkE,qe,h,pm,ik],
            by ext;simp [mul_def,mkA,mkE,qe],funext fun _=>by simp only [mul_def,mkA,mkE,qe];split_ifs <;> simp⟩⟩,
         by exact qr (by change t*(mkE ik).fe ik+b*0=t;simp [mkE]) (by change t*0+b*(mkA pm).fa pm=b;simp [mkA])⟩
      rw [show k+1+1+d=(k+1+d)+1 by omega]
      exact (vcf (qca hn pk) f π hf hπ
        (by
            ext z;rw [vdq];exact ⟨fun h=>⟨zCA Qy.top h,fun q hq=>by
            have:q=pm:=Fin.ext (show q.1=k by change q.1+1=k+1 at hq;omega);subst this;exact zCA Qy.bot h⟩,
          fun ⟨h1,h2⟩=>by show Qy.mk _ _ = Qy.mk 0 0;rw [h1,h2 pm rfl]⟩)
        (fun z _ hz=>(vdq z).mpr ⟨by rw [vat pk z hz];simp [qf1,mkC],
          fun q _=>by rw [vat pk z hz];simp [qgf,mkC]⟩) _).trans (ih (by omega) d)
  have vgg:∀ d:ℕ,
      ModuleDomDimAtLeast (Qa K n) (d+1) (S.Qf ⟨0,by omega⟩) ↔
        ModuleDomDimAtLeast (Qa K n) d (Q8 K n ⟨0,by omega⟩):=fun d=>by
    let p0:Fin (n-1):=⟨0,by omega⟩
    let i0:Fin n:=⟨0,by omega⟩
    have hcP:(mkC p0:Qa K n)*mkE i0=mkC p0:=by
      rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkC,mkE,qe],by ext;simp [mul_def,mkC,mkE,qe],
        by ext;simp [mul_def,mkC,mkE,qe],
        funext fun q=>by simp only [mul_def,mkC,mkE,qe];split_ifs <;> by_cases h:q=p0 <;> simp [h,i0,p0]⟩
    let f:S.Qf i0 →ₗ[Qa K n] S.Qh i0 :=
      { toFun:=fun v=>⟨v.val•mkC p0,by show _ * mkE i0 = _;rw [zMA,hcP]⟩
        map_add':=fun a b=>zSE (zas a.val b.val _)
        map_smul':=fun r v=>zSE (by
          have hc:S.coord i0 r=r.fe i0:=S.qa7 i0 r (r.fe i0) (by
            rw [qaw];ext j
            show (mkE i0).fe j*r.fe j*(mkE i0).fe j-(r.fe i0*1)*(mkE i0).fe j=0
            by_cases h:j=i0 <;> simp [mkE,h])
          show (S.coord i0 r*v.val)•mkC p0=r*(v.val•mkC p0)
          rw [hc,ext_iff'];refine ⟨by ext;simp [mul_def,mkC,qe,q5],by ext;simp [mul_def,mkC,qe,q5],
            by ext;simp [mul_def,mkC,qe,q5],funext fun q=>by
              simp only [mul_def,qe,q5,zPM,zEM]
              dsimp [mkC]; split_ifs <;> (by_cases h : q = p0; · subst h; simp [i0, p0]
                                          · simp [h])⟩) }
    let π : S.Qh i0 →ₗ[Qa K n] Q8 K n p0 :=
      { toFun:=fun z=>⟨z.1.fe i0,z.1.fb p0⟩
        map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl }
    have hπ : Surjective π:=fun ⟨t,b⟩ =>
      ⟨⟨t•mkE i0+b•mkB p0,by
        show (t•mkE i0+b•mkB p0)*mkE i0 = _
        have vbk:∀ j:Fin n,(mkE j:Qa K n)*mkE j=mkE j:=(qg K n).e_idem;rw [zam,zMA,zMA,vbk]
        congr 2;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkB,mkE,qe],by ext;simp [mul_def,mkB,mkE,qe],
          funext fun q=>by by_cases h:q=p0 <;> simp [mul_def,mkB,mkE,qe,h,p0,i0],
          funext fun _=>by simp only [mul_def,mkB,mkE,qe];split_ifs <;> simp⟩⟩,
       by exact qr (by change t*(mkE _).fe _ + b*0=t;simp [mkE]) (by change t*0+b*(mkB _).fb _ = b;simp [mkB])⟩
    exact vcf (qca hn p0) f π
      (fun a b h=>by
        have h1:a.val*(mkC p0).fc p0=b.val*(mkC p0).fc p0:=zCf (zCA (fun w=>w.1.fc) h) p0
        cases a;cases b;exact zCA Qb.Qf.mk (by simpa [mkC] using h1))
      hπ
      (by ext z;refine ⟨fun h=>⟨⟨z.1.fc p0⟩,zSE ?_⟩,fun ⟨v,hv⟩=>by
            rw [← hv];exact qr (zm0 v.val) (zm0 v.val)⟩
          have h1:z.1.fe i0=0:=zCA Qy.top h
          have h2:z.1.fb p0=0:=zCA Qy.bot h
          have hpc:=vbo i0 z
          change z.1.fc p0•mkC p0=z.1;rw [ext_iff']
          refine ⟨funext fun i=>(zm0 _).trans (if hi:i=i0 then by rw [hi];exact h1 else hpc.1 i hi).symm,
            funext fun q=>(zm0 _).trans (hpc.2.1 q (by change q.1+1≠0;omega)).symm,
            funext fun q=>(zm0 _).trans (if hq:q=p0 then by rw [hq];exact h2 else hpc.2.2.1 q (fun e=>hq (Fin.ext e))).symm,
            funext fun q=>by
              show z.1.fc p0*(mkC p0).fc q=z.1.fc q
              by_cases hq : q = p0; · subst hq; simp [mkC]
              · rw [hpc.2.2.2 q (fun e=>hq (Fin.ext e))];simp [mkC,hq]⟩)
      (fun z _ hz=>⟨⟨z.1.fc p0⟩,zSE (vat p0 z hz).symm⟩) d
  have vic:∀ (r:ℕ) (hr:r ≤ n-2) (d:ℕ),
      ModuleDomDimAtLeast (Qa K n) (r+d) (Q8 K n ⟨n-2-r,by omega⟩) ↔
        ModuleDomDimAtLeast (Qa K n) d (Q8 K n ⟨n-2,by omega⟩):=by
    intro r
    induction r with
    | zero => intro _ d; simp
    | succ r ih =>
      intro hr d
      let p:Fin (n-1):=⟨n-2-(r+1),by omega⟩
      let q:Fin (n-1):=⟨n-2-r,by omega⟩
      have hqp:q.1=p.1+1:=by dsimp [p,q];omega
      let iq:Fin n:=⟨q.1,zL1 q.2⟩
      have haQ:(mkA p:Qa K n)*mkE iq=mkA p:=by
        rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkE,qe],
          funext fun s=>by
            by_cases hs:s=p
            · subst hs;have:(⟨p.1+1,by omega⟩:Fin n)=iq:=Fin.ext hqp.symm
              simp [mul_def,mkA,mkE,qe,this]
            · simp [mul_def,mkA,mkE,qe,hs],
          by ext;simp [mul_def,mkA,mkE,qe],funext fun _=>by simp only [mul_def,mkA,mkE,qe];split_ifs <;> simp⟩
      have hcQ:(mkC q:Qa K n)*mkE iq=mkC q:=by
        rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkC,mkE,qe],by ext;simp [mul_def,mkC,mkE,qe],
          by ext;simp [mul_def,mkC,mkE,qe],
          funext fun s=>by simp only [mul_def,mkC,mkE,qe];split_ifs <;> by_cases h:s=q <;> simp [h,iq]⟩
      let f:Q8 K n p →ₗ[Qa K n] S.Qh iq :=
        { toFun:=fun x=>⟨x.top•mkA p+x.bot•mkC q,by
            show _ * mkE iq = _;rw [zam,zMA,zMA,haQ,hcQ]⟩
          map_add':=fun a b=>zSE (by
            show (a.top+b.top) • _ + (a.bot+b.bot) • _ =
              (a.top • _ + a.bot • _)+(b.top • _ + b.bot • _)
            rw [zas,zas];abel)
          map_smul':=fun u x=>zSE (by
            show (u.fe _ * x.top)•mkA p+(u.fe _ * x.bot+u.fb p*x.top)•mkC q =
              u*(x.top•mkA p+x.bot•mkC q)
            rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkC,qe,q5,qaq],
              funext fun s=>by
                simp only [mul_def,qe,qaq,q5,zPA,zPM,zEM]
                by_cases h:s=p <;> simp [mkA,mkC,h],
              by ext;simp [mul_def,mkA,mkC,qe,q5,qaq],
              funext fun s=>by
                simp only [mul_def,qe,qaq,q5,zPA,zPM,zEM]
                by_cases hsq:s=q
                · subst hsq
                  have hq0:0 < q.1:=by omega
                  have hqm:(⟨q.1-1,by omega⟩:Fin (n-1))=p:=Fin.ext (show q.1-1=p.1 by omega)
                  have hie:(⟨p.1+1,zL3 p.2⟩:Fin n)=⟨q.1,zL1 q.2⟩:=Fin.ext hqp.symm
                  rw [dif_pos hq0,hqm,hie];simp [mkC,mkA]
                · simp only [mkC,zPN hsq,zm0,za0]
                  split_ifs with hs
                  · have hne:(⟨s.1-1,by omega⟩:Fin (n-1))≠p:=fun h =>
                      hsq (Fin.ext (by have:=zCA Fin.val h;dsimp at this;omega))
                    simp [mkA,hne]
                  · simp [mkA]⟩) }
      let π : S.Qh iq →ₗ[Qa K n] Q8 K n q :=
        { toFun:=fun z=>⟨z.1.fe iq,z.1.fb q⟩
          map_add':=fun _ _ => rfl,map_smul':=fun _ _ => rfl }
      have hπ : Surjective π:=fun ⟨t,b⟩ =>
        ⟨⟨t•mkE iq+b•mkB q,by
          show (t•mkE iq+b•mkB q)*mkE iq = _
          have vbk:∀ j:Fin n,(mkE j:Qa K n)*mkE j=mkE j:=(qg K n).e_idem;rw [zam,zMA,zMA,vbk]
          congr 2;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkB,mkE,qe],by ext;simp [mul_def,mkB,mkE,qe],
            funext fun s=>by by_cases h:s=q <;> simp [mul_def,mkB,mkE,qe,h,iq],
            funext fun _=>by simp only [mul_def,mkB,mkE,qe];split_ifs <;> simp⟩⟩,
         by exact qr (by change t*(mkE _).fe _ + b*0=t;simp [mkE]) (by change t*0+b*(mkB _).fb _ = b;simp [mkB])⟩
      rw [show r+1+d=(r+d)+1 by omega]
      exact (vcf (qca hn q) f π
        (fun a b h=>by
          have h1:a.top*(mkA p).fa p+a.bot*0=b.top*(mkA p).fa p+b.bot*0:=zCf (zCA (fun w=>w.1.fa) h) p
          have h2:a.top*0+a.bot*(mkC q).fc q=b.top*0+b.bot*(mkC q).fc q:=zCf (zCA (fun w=>w.1.fc) h) q
          cases a;cases b;exact congrArg₂ Qy.mk (by simpa [mkA] using h1) (by simpa [mkC] using h2))
        hπ
        (by ext z;refine ⟨fun h=>⟨⟨z.1.fa p,z.1.fc q⟩,zSE ?_⟩,fun ⟨x,hx⟩=>by
              rw [← hx];exact qr (by change x.top*0+x.bot*0=0;ring) (by change x.top*0+x.bot*0=0;ring)⟩
            have h1:z.1.fe iq=0:=zCA Qy.top h
            have h2:z.1.fb q=0:=zCA Qy.bot h
            have hpc:=vbo iq z
            change z.1.fa p•mkA p+z.1.fc q•mkC q=z.1;rw [ext_iff']
            refine ⟨funext fun i=>(by change z.1.fa p*0+z.1.fc q*0=0;ring : _ = (0:K)).trans
                (if hi:i=iq then by rw [hi];exact h1 else hpc.1 i hi).symm,
              funext fun s=>by
                change z.1.fa p*(mkA p).fa s+z.1.fc q*0=z.1.fa s
                by_cases hs : s = p; · subst hs; simp [mkA]
                · rw [hpc.2.1 s (fun e=>hs (Fin.ext (by change s.1+1=q.1 at e;omega)))];simp [mkA,hs],
              funext fun s=>(by change z.1.fa p*0+z.1.fc q*0=0;ring : _ = (0:K)).trans
                (if hs:s=q then by rw [hs];exact h2 else hpc.2.2.1 s (fun e=>hs (Fin.ext e))).symm,
              funext fun s=>by
                change z.1.fa p*0+z.1.fc q*(mkC q).fc s=z.1.fc s
                by_cases hs : s = q; · subst hs; simp [mkC]
                · rw [hpc.2.2.2 s (fun e=>hs (Fin.ext e))];simp [mkC,hs]⟩)
        (fun z _ hz=>⟨⟨0,z.1.fc q⟩,zSE (by
          show (0:K)•mkA p+z.1.fc q•mkC q=z.1
          rw [z0s,z0a];exact (vat q z hz).symm)⟩) _).trans (ih (by omega) d)
  have vdc:¬ ModuleDomDimAtLeast (Qa K n) 1 (Q8 K n ⟨n-2,by omega⟩):=by
    rintro ⟨E,gE,mE,hpE,_,g,hg,_⟩
    let _ := gE;let _ := mE;have:=hpE
    obtain ⟨φ,hφ⟩:=Module.projective_lifting_property
      (Finsupp.linearCombination (Qa K n) (id:E → E)) LinearMap.id
      (fun e=>⟨Finsupp.single e 1,by simp⟩)
    let pL:Fin (n-1):=⟨n-2,by omega⟩
    let iL:Fin n:=⟨n-1,by omega⟩
    let v:Q8 K n pL:=⟨0,1⟩
    have hv0:v≠0:=fun h=>z10 (zCA Qy.bot h)
    have hve:(mkE iL:Qa K n)•v=v:=by
      have:(⟨pL.1+1,by omega⟩:Fin n)=iL:=Fin.ext (by dsimp [pL,iL];omega)
      show Qy.mk ((mkE iL).fe _ * 0) ((mkE iL).fe _ * 1+(mkE iL).fb pL*0)=Qy.mk 0 1
      rw [this];simp [mkE]
    have hva:(mkA pL:Qa K n)•v=0:=by
      show Qy.mk ((mkA pL).fe _ * 0) ((mkA pL).fe _ * 1+(mkA pL).fb pL*0)=Qy.mk 0 0;simp [mkA]
    have vb0:∀ w:Qa K n,mkE iL*w=w → mkA pL*w=0 → w=0:=fun w hw1 hw2=>by
      have h1:=(ext_iff' _ _).mp hw1
      have h2:=(ext_iff' _ _).mp hw2
      have h0e:∀ i:Fin n,i≠iL → (mkE iL:Qa K n).fe i=0 :=
        fun i hi=>zPN (M:=fun _:Fin n=>K) hi 1
      have ha1:(mkA pL:Qa K n).fa pL=1:=zP1 pL 1
      rw [ext_iff'];refine ⟨funext fun i=>by
          by_cases hi:i=iL
          · subst hi;have h:=zCf h2.2.1 pL
            change (0:K)*w.fa pL+(mkA pL).fa pL*w.fe ⟨pL.1+1,_⟩=0 at h
            have hie:(⟨pL.1+1,zL3 pL.2⟩:Fin n)=iL:=Fin.ext (by show n-2+1=n-1;omega)
            rw [ha1,hie,z0m,z1m,z0a] at h;exact h
          · have h:=(zCf h1.1 i).symm;change w.fe i=(mkE iL).fe i*w.fe i at h
            rw [h0e i hi,z0m] at h;exact h,
        funext fun q=>by
          have h:=(zCf h1.2.1 q).symm;change w.fa q=(mkE iL).fe _ * w.fa q+0 * _ at h
          rw [h0e _ (fun e=>by have hv:q.1=n-1:=zCA Fin.val e;have hq2:q.1 < n-1:=q.2;omega),
            z0m,z0m,za0] at h
          exact h,
        funext fun q=>by
          by_cases hq:q=pL
          · subst hq;have h:=zCf h2.2.2.2 pL
            change (0:K) * _ + 0 * _ + (mkA pL).fa pL*w.fb pL+(if h0:0 < pL.1 then (0:K) * _ else 0)=0 at h
            rw [ha1] at h;split_ifs at h <;> (simp only [z0m,z1m,z0a,za0] at h;exact h)
          · have h:=(zCf h1.2.2.1 q).symm;change w.fb q=(mkE iL).fe _ * w.fb q+0 * _ at h
            rw [h0e _ (fun e=>hq (Fin.ext (by have hv:q.1+1=n-1:=zCA Fin.val e;show q.1=n-2;omega))),
              z0m,z0m,za0] at h
            exact h,
        funext fun q=>by
          have h:=(zCf h1.2.2.2 q).symm
          change w.fc q=(mkE iL).fe _ * w.fc q+0 * _ + 0 * _ + (if h0:0 < q.1 then (0:K) * _ else 0) at h
          rw [h0e _ (fun e=>by have hv:q.1=n-1:=zCA Fin.val e;have hq2:q.1 < n-1:=q.2;omega)] at h
          split_ifs at h <;> (simp only [z0m,za0] at h;exact h)⟩
    have hφ0 : φ (g v)=0:=Finsupp.ext fun e=>vb0 (φ (g v) e)
      (by
          have:=zCA (fun f=>f e) (φ.map_smul (mkE iL) (g v))
          rw [← g.map_smul,hve] at this;exact this.symm)
      (by
          have:=zCA (fun f=>f e) (φ.map_smul (mkA pL) (g v))
          rw [← g.map_smul,hva,zMz,zMz] at this;exact this.symm)
    have hgv0:g v=0:=by
      have:=zCA (fun k=>k (g v)) hφ
      simp only [LinearMap.coe_comp,Function.comp_apply,zIA,hφ0,zMz] at this;exact this.symm
    exact hv0 (hg (hgv0.trans (zMz g).symm))
  let pL:Fin (n-1):=⟨n-2,by omega⟩
  let iL:Fin n:=⟨n-1,by omega⟩
  have vc2:S.Qh iL ≃ₗ[Qa K n] Q9 K n pL :=
    { toFun:=fun z=>⟨z.1.fe iL,z.1.fa pL⟩
      invFun:=fun x=>⟨x.top•mkE iL+x.bot•mkA pL,by
        show (x.top•mkE iL+x.bot•mkA pL)*mkE iL = _
        have vbk:∀ j:Fin n,(mkE j:Qa K n)*mkE j=mkE j:=(qg K n).e_idem;rw [zam,zMA,zMA,vbk]
        congr 2;rw [ext_iff'];refine ⟨by ext;simp [mul_def,mkA,mkE,qe],
          funext fun q=>by
            by_cases h:q=pL
            · subst h;have:(⟨pL.1+1,zL3 pL.2⟩:Fin n)=iL:=Fin.ext (by dsimp [pL,iL];omega)
              simp [mul_def,mkA,mkE,qe,this]
            · simp [mul_def,mkA,mkE,qe,h],
          by ext;simp [mul_def,mkA,mkE,qe],funext fun _=>by simp only [mul_def,mkA,mkE,qe];split_ifs <;> simp⟩⟩
      map_add':=fun _ _ => rfl
      map_smul':=fun r z=>by
        have hie:(⟨pL.1+1,by omega⟩:Fin n)=iL:=Fin.ext (by dsimp [pL,iL];omega)
        exact qr (by show (r*z.1).fe iL=r.fe ⟨pL.1+1,_⟩*z.1.fe iL;rw [hie];rfl)
          (by
              show (r*z.1).fa pL=r.fe ⟨pL.1,_⟩*z.1.fa pL+r.fa pL*z.1.fe iL
              change r.fe _ * z.1.fa pL+r.fa pL*z.1.fe ⟨pL.1+1,_⟩ = _;rw [hie])
      left_inv:=fun z=>zSE (by
        have hpc:=vbo iL z
        change z.1.fe iL•mkE iL+z.1.fa pL•mkA pL=z.1;rw [ext_iff']
        refine ⟨funext fun i=>by
            change z.1.fe iL*(mkE iL).fe i+z.1.fa pL*0=z.1.fe i
            by_cases hi : i = iL; · subst hi; simp [mkE]
            · rw [hpc.1 i hi];simp [mkE,hi],
          funext fun q=>by
            change z.1.fe iL*0+z.1.fa pL*(mkA pL).fa q=z.1.fa q
            by_cases hq : q = pL; · subst hq; simp [mkA]
            · rw [hpc.2.1 q (fun e=>hq (Fin.ext (by change q.1+1=n-1 at e;dsimp [pL];omega)))];simp [mkA,hq],
          funext fun q=>(by change z.1.fe iL*0+z.1.fa pL*0=0;ring : _ = (0:K)).trans
            (hpc.2.2.1 q (by have:=q.2;change q.1≠n-1;omega)).symm,
          funext fun q=>(by change z.1.fe iL*0+z.1.fa pL*0=0;ring : _ = (0:K)).trans
            (hpc.2.2.2 q (by have:=q.2;change q.1≠n-1;omega)).symm⟩)
      right_inv:=fun x=>qr (by change x.top*(mkE iL).fe iL+x.bot*0=x.top;simp [mkE])
        (by change x.top*0+x.bot*(mkA pL).fa pL=x.bot;simp [mkA]) }
  have vef:ModuleDomDimAtLeast (Qa K n) (2*n-2) (S.Qh iL):=by
    rw [qm vc2,
      show 2*n-2=(n-2)+1+((n-2)+1) by omega,
      vf4 (n-2) (by omega),vgg,show n-2=(n-2)+0 by omega]
    have h0:=(vic (n-2) (le_refl _) 0).mpr trivial
    have heq:(⟨n-2-(n-2),by omega⟩:Fin (n-1))=⟨0,by omega⟩:=Fin.ext (Nat.sub_self _);rwa [heq] at h0
  have vei:¬ ModuleDomDimAtLeast (Qa K n) (2*n-2+1) (S.Qh iL):=by
    rw [qm vc2,
      show 2*n-2+1=(n-2)+1+((n-2+1)+1) by omega,
      vf4 (n-2) (by omega),vgg]
    have heq:(⟨0,by omega⟩:Fin (n-1))=⟨n-2-(n-2),by omega⟩:=Fin.ext (Nat.sub_self _).symm
    rw [heq,vic (n-2) (le_refl _) 1];exact vdc
  rw [qc0]
  refine ⟨(qm S.qaa.symm _).mp
    (qbi _ (fun i=>S.Qh i) fun i =>
      if hi:i.1 < n-1 then
        qde inferInstance (qca hn ⟨i.1,hi⟩) _
      else (show i=iL from Fin.ext (show i.1=n-1 by have:=i.2;omega)) ▸ vef),
    fun hge=>vei ?_⟩
  let Qcomp:ZSb (Qa K n) (Qa K n) :=
    { carrier:={ x | x*(1-mkE iL)=x }
      add_mem':=fun {a b} ha hb=>by show (a+b) * _ = a+b;rw [zam,ha,hb]
      zero_mem':=z0m _
      smul_mem':=fun r {a} ha=>by show (r*a) * _ = r*a;rw [zAs,ha] }
  let splitL:(S.Qh iL × Qcomp) ≃ₗ[Qa K n] Qa K n :=
    { toFun:=fun q=>q.1.1+q.2.1
      invFun:=fun x=>(⟨x*mkE iL,by show _ * mkE iL = _;rw [zAs,vc7 iL]⟩,
        ⟨x*(1-mkE iL),by
          show _ * (1-mkE iL) = _
          rw [zAs,show ((1:Qa K n)-mkE iL)*(1-mkE iL)=1-mkE iL by rw [zmb,zm1,zbm,z1m,vc7 iL,zsf,zb0]]⟩)
      map_add':=fun a b=>by show (a.1.1+b.1.1)+(a.2.1+b.2.1) = _;abel
      map_smul':=fun r a=>by show r*a.1.1+r*a.2.1=r*(a.1.1+a.2.1);rw [zma]
      left_inv:=fun ⟨u,v⟩=>Prod.ext
        (zSE (by
          show (u.1+v.1)*mkE iL=u.1
          have hv0:v.1*mkE iL=0:=by
            calc v.1 * mkE iL = v.1 - v.1 * (1 - mkE iL) := by rw [zmb, zm1, sub_sub_cancel]
                _ = 0:=by rw [(show v.1*(1-mkE iL)=v.1 from v.2),zsf]
          rw [zam,(show u.1*mkE iL=u.1 from u.2),hv0,za0]))
        (zSE (by
          show (u.1+v.1)*(1-mkE iL)=v.1
          rw [zam,zmb,zm1,(show u.1*mkE iL=u.1 from u.2),zsf,z0a,(show v.1*(1-mkE iL)=v.1 from v.2)]))
      right_inv:=fun x=>by show x*mkE iL+x*(1-mkE iL)=x;rw [zmb,zm1,add_sub_cancel] }
  exact ((qae _).mp ((qm splitL.symm _).mp hge)).1
end Qa
namespace Qb
variable {K A:Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n:ℕ}
lemma qf0 (S:Qb K A n) (hn:2 ≤ n)
    (vaa:∀ s i:Fin n,finrank K (S.Qe s i) =
      if s=i then (if i.1 < n-1 then 2 else 1)
      else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0) :
    finrank K A=n+3*(n-1):=by
  have ve2:finrank K A=n+3*(n-1):=by
    have vbe:finrank K A=∑ s:Fin n,∑ i:Fin n,finrank K (S.Qe s i):=by
      have h1:=zLF
        ({ toFun:=fun x (p:Fin n × Fin n)=>⟨S.e p.1*x*S.e p.2,
             by rw [← zAs,← zAs,S.e_idem],by rw [zAs,S.e_idem]⟩
           invFun:=fun g=>∑ p:Fin n × Fin n,(g p).1
           map_add':=fun u v=>funext fun p=>zSE (by simp [mul_add,add_mul])
           map_smul':=fun c u=>funext fun p=>zSE (by simp)
           left_inv:=fun x=>by
             dsimp only;rw [zFP]
             calc (∑ s, ∑ i, S.e s * x * S.e i) = (∑ s, S.e s) * x * (∑ i, S.e i) := by
                   rw [zFs,zFs];exact zFC rfl fun _ _ => (zFm _ _ _).symm
               _ = x:=by rw [S.sum_e,z1m,zm1]
           right_inv:=fun g=>funext fun ⟨s,i⟩=>zSE (by
             show S.e s*(∑ p:Fin n × Fin n,(g p).1)*S.e i=(g (s,i)).1;rw [zFm,zFs,zF1 (s,i)]
             · have h1:S.e s*(g (s,i)).1=(g (s,i)).1:=(g (s,i)).2.1
               have h2:(g (s,i)).1*S.e i=(g (s,i)).1:=(g (s,i)).2.2;rw [h1,h2]
             · rintro ⟨s',i'⟩ _ vbg
               by_cases hs:s=s'
               · subst hs
                 have hi:i'≠i:=fun h=>vbg (Prod.ext rfl h)
                 have h2:(g (s,i')).1*S.e i'=(g (s,i')).1:=(g (s,i')).2.2
                 rw [← h2,zAs (S.e s),zAs (g (s,i')).1,S.e_orth hi,zm0,zm0]
               · have h1:S.e s'*(g (s',i')).1=(g (s',i')).1:=(g (s',i')).2.1
                 rw [← h1,← zAs (S.e s),S.e_orth hs,z0m,z0m]
             · intro h;exact absurd (zMU _) h) } :
          A ≃ₗ[K] ∀ p:Fin n × Fin n,S.Qe p.1 p.2)
      rw [h1,Module.finrank_pi_fintype,zFP]
    rw [vbe]
    have hrow:∀ s:Fin n,(∑ i:Fin n,finrank K (S.Qe s i)) =
        (if s.1 < n-1 then 2 else 1)+(if s.1 < n-1 then 1 else 0) +
        (if 0 < s.1 then 1 else 0):=fun s=>by
      simp_rw [vaa]
      rw [← zAE _ _ (zMU s)];simp only [↓reduceIte]
      have vc6:(∑ i∈Finset.univ.erase s,
          if s=i then if i.1 < n-1 then 2 else 1
          else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0) =
          (if s.1 < n-1 then 1 else 0)+(if 0 < s.1 then 1 else 0):=by
        have vdo:∀ i∈Finset.univ.erase s,
            (if s=i then if i.1 < n-1 then 2 else 1
             else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0) =
            (if s.1+1=i.1 then 1 else 0)+(if i.1+1=s.1 then 1 else 0):=fun i hi=>by
          have vbg:s≠i:=(zNE hi).symm;rw [if_neg vbg];split_ifs <;> omega
        have h1:∑ i∈Finset.univ.erase s,
            (if s=i then if i.1 < n-1 then 2 else 1
             else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0) =
            (∑ i∈Finset.univ.erase s,if s.1+1=i.1 then 1 else 0) +
            (∑ i∈Finset.univ.erase s,if i.1+1=s.1 then 1 else 0):=by
          rw [← zSD];exact zFC rfl vdo
        have ha1:(∑ i∈Finset.univ.erase s,if s.1+1=i.1 then 1 else 0) =
            if s.1 < n-1 then 1 else 0:=by
          split_ifs with hs
          · let sp:Fin n:=⟨s.1+1,by omega⟩
            rw [zF1 sp (fun i _ h=>if_neg fun he=>h (Fin.ext he.symm))
              (fun h=>absurd (Finset.mem_erase.mpr ⟨fun he=>by
                have:=zCA Fin.val he;dsimp [sp] at this;omega,zMU _⟩) h)]
            simp [sp]
          · exact zFZ fun i _ => if_neg (by have:=i.2;omega)
        have ha2:(∑ i∈Finset.univ.erase s,if i.1+1=s.1 then 1 else 0) =
            if 0 < s.1 then 1 else 0:=by
          split_ifs with hs
          · let sm:Fin n:=⟨s.1-1,by omega⟩
            rw [zF1 sm (fun i _ h=>if_neg fun he=>h (Fin.ext (by dsimp [sm];omega)))
              (fun h=>absurd (Finset.mem_erase.mpr ⟨fun he=>by
                have:=zCA Fin.val he;dsimp [sm] at this;omega,zMU _⟩) h)]
            exact if_pos (by dsimp [sm];omega)
          · exact zFZ fun i _ => if_neg (by omega)
        exact h1.trans (congrArg₂ (· + ·) ha1 ha2)
      have vfg:(∑ i∈Finset.univ.erase s,
          if s=i then if i.1 < n-1 then 2 else 1
          else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0) =
          (if s.1 < n-1 then 1 else 0)+(if 0 < s.1 then 1 else 0):=by
        convert vc6 using 2
      rw [vfg,zaa]
    simp_rw [hrow,zSD]
    have hc1:(∑ s:Fin n,if s.1 < n-1 then 1 else 0)=n-1:=by
      have:(Finset.univ.filter fun s:Fin n=>s.1 < n-1)=Finset.univ.erase (⟨n-1,by omega⟩:Fin n):=by
        ext s;simp only [zMF,zMU,true_and,zMr,ne_eq,and_true]
        exact ⟨fun h he=>by rw [he] at h;change n-1 < n-1 at h;omega,
          fun h=>by have:=s.2;have:s.1≠n-1:=fun he=>h (Fin.ext he);omega⟩
      rw [← zCt,this,zCE (zMU _),
        zCU,zCF]
    have hc2:(∑ s:Fin n,if 0 < s.1 then 1 else 0)=n-1:=by
      have:(Finset.univ.filter fun s:Fin n=>0 < s.1)=Finset.univ.erase ⟨0,by omega⟩:=by
        ext s;simp only [zMF,zMU,true_and,zMr,ne_eq,and_true]
        exact ⟨fun h he=>by rw [he] at h;simp at h,
          fun h=>by have:s.1≠0:=fun he=>h (Fin.ext he);omega⟩
      rw [← zCt,this,zCE (zMU _),
        zCU,zCF]
    have hc0:(∑ s:Fin n,if s.1 < n-1 then 2 else 1)=n+(n-1):=by
      have:∀ s:Fin n,(if s.1 < n-1 then 2 else 1)=1+(if s.1 < n-1 then 1 else 0) :=
        fun s=>by split_ifs <;> rfl
      simp_rw [this,zSD,zSc,zCU,zCF,
        zEM,zm1,hc1]
    rw [hc0,hc1,hc2];omega
  exact ve2
lemma qe0 (S:Qb K A n) (hn:2 ≤ n)
    (vaa:∀ s i:Fin n,finrank K (S.Qe s i) =
      if s=i then (if i.1 < n-1 then 2 else 1)
      else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0)
    (vac:∀ {s i:Fin n},s≠i → s.1+1≠i.1 → i.1+1≠s.1 →
      ∀ x:A,S.e s*x=x → x*S.e i=x → x=0)
    (vae:∀ {s i:Fin n},finrank K (S.Qe s i)=1 →
      ∀ {v:S.Qe s i},v.1≠0 → ∀ w:S.Qe s i,∃ c:K,w.1=c•v.1)
    (a0:∀ p:Fin (n-1),S.Qe ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩)
    (b0:∀ p:Fin (n-1),S.Qe ⟨p.1+1,zL3 p.2⟩ ⟨p.1,zL1 p.2⟩)
    (va0:∀ p,(a0 p).1≠0) (va2:∀ p,(b0 p).1≠0)
    (_ : ∀ p,(a0 p).1*(b0 p).1≠0)
    (vav:∀ (p:Fin (n-1)) (x:A),
      S.e ⟨p.1,zL1 p.2⟩*x=x → x*S.e ⟨p.1,zL1 p.2⟩=x → x∈jacobson A →
      ∃ c:K,x=c•((a0 p).1*(b0 p).1))
    (vaz:∀ (p q:Fin (n-1)),q.1=p.1+1 →
      ∃ c:K,c≠0∧(b0 p).1*(a0 p).1=c•((a0 q).1*(b0 q).1))
    (vbl:∀ (p:Fin (n-1)),p.1+2=n → (b0 p).1*(a0 p).1=0) :
    ZNe (ZSF K n ≃ₐ[K] A):=by
  let stepLam:∀ k:ℕ,k+1 < n-1 → K:=fun k hk =>
    zCh (vaz ⟨k,by omega⟩ ⟨k+1,hk⟩ rfl)
  let muFn:ℕ → K:=fun k=>Nat.rec 1 (fun m acc =>
    if hm:m+1 < n-1 then acc*stepLam m hm else 1) k
  have vd4:∀ (k:ℕ),k < n-1 → muFn k≠0:=fun k=>by
    induction k with
    | zero => intro _; exact (z10 : (1 : K) ≠ 0)
    | succ k ih =>
      intro hk
      change (if hm:k+1 < n-1 then muFn k*stepLam k hm else 1)≠0;rw [dif_pos hk]
      exact zMN (ih (by omega))
        (zCS (vaz ⟨k,by omega⟩ ⟨k+1,hk⟩ rfl)).1
  let a:Fin (n-1) → A:=fun p=>muFn p.1•(a0 p).1
  let b:Fin (n-1) → A:=fun p=>(b0 p).1
  have vde:∀ (p q:Fin (n-1)) (_ : q.1=p.1+1),b p*a p=a q*b q:=by
    rintro p ⟨qv,hqv⟩ (h:qv=p.1+1)
    subst h
    have vg9:=(zCS (vaz p ⟨p.1+1,hqv⟩ rfl)).2
    have hms:muFn (p.1+1)=muFn p.1*stepLam p.1 hqv:=dif_pos hqv
    change (b0 p).1*(muFn p.1•(a0 p).1)=(muFn (p.1+1)•(a0 ⟨p.1+1,hqv⟩).1)*(b0 ⟨p.1+1,hqv⟩).1
    rw [zSC,vg9,zss,hms,zMA]
  let genMap:ZBG n → A
    | .e i => S.e i
    | .a p => a p
    | .b p => b p
  let freeHom:FreeAlgebra K (ZBG n) →ₐ[K] A:=FreeAlgebra.lift K genMap
  have ve4:∀ x y,ZBR K n x y → freeHom x=freeHom y:=by
    intro x y hr
    cases hr with
    | sum_e =>
      simp only [freeHom,map_sum,zFL,genMap,S.sum_e,map_one]
    | e_mul_self i =>
      simp only [freeHom,zMm,zFL,genMap,S.e_idem]
    | e_mul_ne i j hij =>
      simp only [freeHom,zMm,zFL,genMap,S.e_orth hij,zMz]
    | e_mul_a p hp =>
      simp only [freeHom,zMm,zFL,genMap,a,zSC,(a0 p).2.1]
    | a_mul_e p hp =>
      simp only [freeHom,zMm,zFL,genMap,a,zMA,(a0 p).2.2]
    | e_mul_b p hp =>
      simp only [freeHom,zMm,zFL,genMap,b,(b0 p).2.1]
    | b_mul_e p hp =>
      simp only [freeHom,zMm,zFL,genMap,b,(b0 p).2.2]
    | a_mul_a p q hpq =>
      simp only [freeHom,zMm,zFL,genMap,zMz]
      exact vac (s:=⟨p.1,zL1 p.2⟩) (i:=⟨q.1+1,zL3 q.2⟩)
        (fun h=>by have:=zCA Fin.val h;dsimp at this;omega)
        (by dsimp;omega) (by dsimp;omega) (a p*a q)
        (by simp [a,← mul_assoc,(a0 p).2.1])
        (by simp [a,mul_assoc,(a0 q).2.2])
    | b_mul_b p q hpq =>
      simp only [freeHom,zMm,zFL,genMap,zMz]
      exact vac (s:=⟨q.1+1,zL3 q.2⟩) (i:=⟨p.1,zL1 p.2⟩)
        (fun h=>by have:=zCA Fin.val h;dsimp at this;omega)
        (by dsimp;omega) (by dsimp;omega) (b q*b p)
        (by simp [b,← mul_assoc,(b0 q).2.1]) (by simp [b,mul_assoc,(b0 p).2.2])
    | mesh p q hpq =>
      simp only [freeHom,zMm,zFL,genMap,vde p q hpq]
    | last_cycle p hp =>
      simp only [freeHom,zMm,zFL,genMap,zMz,a,b,
        zSC,vbl p hp,zs0]
  let Φ : ZSF K n →ₐ[K] A:=RingQuot.liftAlgHom K ⟨freeHom,ve4⟩
  have hΦ_gen:∀ g,Φ (RingQuot.mkAlgHom K _ (zFI K g))=genMap g:=fun g=>by
    change (RingQuot.liftAlgHom K ⟨freeHom,ve4⟩) (RingQuot.mkAlgHom K _ (zFI K g)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply];exact zFL genMap g
  have hΦ_surj:Surjective Φ:=fun x=>by
    let R:=AlgHom.range Φ
    suffices x∈R by obtain ⟨w,hw⟩:=this;exact ⟨w,hw⟩
    have hx:x=∑ s:Fin n,∑ i:Fin n,S.e s*x*S.e i:=by
      calc x = (∑ s, S.e s) * x * (∑ i, S.e i) := by rw [S.sum_e, z1m, zm1]
        _ = _:=by rw [zFs,zFs];exact zFC rfl fun _ _ => zFm _ _ _
    have heR:∀ i,S.e i∈R:=fun i=>⟨_,hΦ_gen (.e i)⟩
    have haR:∀ p,a p∈R:=fun p=>⟨_,hΦ_gen (.a p)⟩
    have hbR:∀ p,b p∈R:=fun p=>⟨_,hΦ_gen (.b p)⟩;rw [hx]
    refine Subalgebra.sum_mem R fun s _ => Subalgebra.sum_mem R fun i _ => ?_
    let y:=S.e s*x*S.e i
    have hy1:S.e s*y=y:=by simp [y,← mul_assoc,S.e_idem]
    have hy2:y*S.e i=y:=by simp [y,mul_assoc,S.e_idem]
    by_cases hsi:s=i
    · subst hsi
      by_cases hlt:s.1 < n-1
      · let p:Fin (n-1):=⟨s.1,hlt⟩
        have hcy:S.coord s y=S.qaz s x:=by
          change S.coord s (S.e s*x*S.e s)=S.coord s x;rw [zMm,zMm,S.qaj,if_pos rfl,z1m,zm1]
        have hrJ:y-algebraMap K A (S.coord s y)*S.e s∈jacobson A:=by rw [hcy];exact S.qbl s x
        obtain ⟨c,hc⟩:=vav p (y-algebraMap K A (S.coord s y)*S.e s)
          (by rw [zmb,hy1,← zAs,← zAC,zAs,S.e_idem])
          (by rw [zbm,hy2,zAs,S.e_idem]) hrJ
        have ve9:c•((a0 p).1*(b0 p).1)=(c*(muFn p.1)⁻¹)•(a p*b p):=by
          change c•((a0 p).1*(b0 p).1)=(c*(muFn p.1)⁻¹)•((muFn p.1•(a0 p).1)*(b0 p).1)
          rw [zMA,zss,zAs,zIC (vd4 p.1 p.2),zm1]
        have hyeq:y=S.coord s y•S.e s+(c*(muFn p.1)⁻¹)•(a p*b p):=by rw [← ve9,zAS,zac];exact zEA hc
        change y∈R;rw [hyeq]
        exact R.add_mem (R.smul_mem (heR s) _) (R.smul_mem (R.mul_mem (haR p) (hbR p)) _)
      · let lastN:Fin n:=⟨n-1,by omega⟩
        have hsL:s=lastN:=Fin.ext (by show s.1=n-1;have:=s.2;omega)
        have hd1:finrank K (S.Qe lastN lastN)=1:=by
          rw [vaa,if_pos rfl,if_neg (show ¬ lastN.1 < n-1 by change ¬ n-1 < n-1;omega)]
        obtain ⟨c,hc⟩:=vae hd1 (show (⟨S.e lastN,S.e_idem _,S.e_idem _⟩ :
            S.Qe lastN lastN).1≠0 from S.e_ne lastN) ⟨y,hsL ▸ hy1,hsL ▸ hy2⟩
        change y=c•S.e lastN at hc;change y∈R;rw [hc];exact R.smul_mem (heR lastN) c
    · by_cases h1:s.1+1=i.1
      · let p:Fin (n-1):=⟨s.1,by have:=i.2;omega⟩
        let ip:Fin n:=⟨p.1+1,zL3 p.2⟩
        have hip:i=ip:=Fin.ext h1.symm
        have hd1:finrank K (S.Qe s ip)=1:=by rw [vaa,if_neg (hip ▸ hsi),if_pos (Or.inl rfl)]
        obtain ⟨c,hc⟩:=vae hd1 (va0 p) ⟨y,hy1,hip ▸ hy2⟩
        change y=c•(a0 p).1 at hc
        have hy_a:y=(c*(muFn p.1)⁻¹)•a p:=by
          change y=(c*(muFn p.1)⁻¹)•(muFn p.1•(a0 p).1);rw [hc,zss,zAs,zIC (vd4 p.1 p.2),zm1]
        change y∈R;rw [hy_a];exact R.smul_mem (haR p) _
      · by_cases h2:i.1+1=s.1
        · let p:Fin (n-1):=⟨i.1,by have:=s.2;omega⟩
          let sp:Fin n:=⟨p.1+1,zL3 p.2⟩
          have hsp:s=sp:=Fin.ext h2.symm
          have hd1:finrank K (S.Qe sp i)=1:=by rw [vaa,if_neg (hsp ▸ hsi),if_pos (Or.inr rfl)]
          obtain ⟨c,hc⟩:=vae hd1 (va2 p) ⟨y,hsp ▸ hy1,hy2⟩
          change y=c•b p at hc;change y∈R;rw [hc];exact R.smul_mem (hbR p) c
        · change y∈R;rw [vac hsi h1 h2 y hy1 hy2];exact R.zero_mem
  have ve2:finrank K A=n+3*(n-1):=S.qf0 hn vaa
  let eCB:=(Qa.qfm (K:=K) hn).symm.toLinearEquiv
  have:FiniteDimensional K (ZSF K n):=zFE eCB
  have vgk:finrank K (ZSF K n) ≤ n+3*(n-1) :=
    le_of_eq (eCB.finrank_eq.symm.trans (Qa.finrank_eq (K:=K) (n:=n)))
  have hrk:=zRK Φ.toLinearMap;rw [LinearMap.range_eq_top.mpr hΦ_surj,finrank_top,ve2] at hrk
  have vem:finrank K (LinearMap.ker Φ.toLinearMap)=0:=by omega
  have:ZSg (LinearMap.ker Φ.toLinearMap):=Module.finrank_zero_iff.mp vem
  have hΦ_inj:Injective Φ := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz =>
    zCA Subtype.val (zEl (⟨z,hz⟩:LinearMap.ker Φ.toLinearMap) 0))
  exact ⟨AlgEquiv.ofBijective Φ ⟨hΦ_inj,hΦ_surj⟩⟩
lemma qe1 (S:Qb K A n) (hn:2 ≤ n)
    (hproj_inj:∀ q:Fin (n-1),ZNe
      (S.Qh ⟨q.1,zL1 q.2⟩ ≃ₗ[A] S.Inj ⟨q.1,zL1 q.2⟩))
    (vaa:∀ s i:Fin n,finrank K (S.Qe s i) =
      if s=i then (if i.1 < n-1 then 2 else 1)
      else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0)
    (vac:∀ {s i:Fin n},s≠i → s.1+1≠i.1 → i.1+1≠s.1 →
      ∀ x:A,S.e s*x=x → x*S.e i=x → x=0)
    (vae:∀ {s i:Fin n},finrank K (S.Qe s i)=1 →
      ∀ {v:S.Qe s i},v.1≠0 → ∀ w:S.Qe s i,∃ c:K,w.1=c•v.1)
    (a0:∀ p:Fin (n-1),S.Qe ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩)
    (b0:∀ p:Fin (n-1),S.Qe ⟨p.1+1,zL3 p.2⟩ ⟨p.1,zL1 p.2⟩)
    (va0:∀ p,(a0 p).1≠0) (va2:∀ p,(b0 p).1≠0)
    (vbz:∀ p,(a0 p).1∈jacobson A)
    (vbn:∀ p,(b0 p).1∈jacobson A)
    (vcd:∀ p,(a0 p).1*(b0 p).1≠0) :
    ZNe (ZSF K n ≃ₐ[K] A):=by
  have vav:∀ (p:Fin (n-1)) (x:A),
      S.e ⟨p.1,zL1 p.2⟩*x=x → x*S.e ⟨p.1,zL1 p.2⟩=x → x∈jacobson A →
      ∃ c:K,x=c•((a0 p).1*(b0 p).1):=fun p x hx1 hx2 hxJ=>by
    let u:Fin n:=⟨p.1,zL1 p.2⟩
    have hd2:finrank K (S.Qe u u)=2:=by rw [vaa,if_pos rfl,if_pos p.2]
    let eu:S.Qe u u:=⟨S.e u,S.e_idem u,S.e_idem u⟩
    let cu:S.Qe u u:=⟨(a0 p).1*(b0 p).1,
      by rw [← zAs,(a0 p).2.1],by rw [zAs,(b0 p).2.2]⟩
    have vid:cu.1∈jacobson A:=zMR _ _ (vbz p)
    have hli:ZLI K ![eu,cu]:=Fintype.linearIndependent_iff.mpr fun f hf=>by
      have hfv:f 0•S.e u+f 1•cu.1=0:=by simpa [Fin.sum_univ_two,eu] using zCA Subtype.val hf
      have hf0:f 0=0:=by
        have:=zCA (S.coord u) hfv
        rw [zMz,zMa,zMs,zMs,S.qaj,if_pos rfl,
          S.qal u vid,zEM,zm1,zEM,zm0,za0] at this
        exact this
      rw [hf0,z0s,z0a] at hfv
      have hf1:f 1=0:=(smul_eq_zero.mp hfv).resolve_right (vcd p)
      intro t;match t with | ⟨0,_⟩=>exact hf0 | ⟨1,_⟩=>exact hf1 | ⟨t+2,ht⟩=>omega
    let bas:=basisOfLinearIndependentOfCardEqFinrank hli (by rw [zCF,hd2])
    let xp:S.Qe u u:=⟨x,hx1,hx2⟩
    have vbe:=zCA Subtype.val (bas.sum_repr xp)
    simp only [zF2,zC2,zVS,bas,
      zCB,zM0,
      zM2,eu,cu,xp] at vbe
    have hc0:bas.repr xp 0=0:=by
      have:=zCA (S.coord u) vbe
      rw [zMa,zMs,zMs,S.qaj,if_pos rfl,S.qal u vid,
        S.qal u hxJ,zEM,zm1,zEM,zm0,za0] at this
      exact this
    rw [hc0,z0s,z0a] at vbe;exact ⟨bas.repr xp 1,vbe.symm⟩
  have vaz:∀ (p q:Fin (n-1)),q.1=p.1+1 →
      ∃ c:K,c≠0∧(b0 p).1*(a0 p).1=c•((a0 q).1*(b0 q).1) :=
    fun p q hpq=>by
      let u:Fin n:=⟨p.1,zL1 p.2⟩
      let v:Fin n:=⟨q.1,zL1 q.2⟩
      have hvu:v=⟨p.1+1,zL3 p.2⟩:=Fin.ext hpq
      have hba1:S.e v*((b0 p).1*(a0 p).1)=(b0 p).1*(a0 p).1:=by rw [← zAs,hvu,(b0 p).2.1]
      have hba2:(b0 p).1*(a0 p).1*S.e v=(b0 p).1*(a0 p).1:=by rw [zAs,hvu,(a0 p).2.2]
      obtain ⟨lam,hlam⟩:=vav q ((b0 p).1*(a0 p).1) hba1 hba2
        (zMR _ _ (vbn p))
      refine ⟨lam,fun hl0 => ?_,hlam⟩
      have vif:(b0 p).1*(a0 p).1=0:=by rw [hlam,hl0,z0s]
      let y:S.Qh v:=⟨(a0 p).1,by show (a0 p).1*S.e v=(a0 p).1;rw [hvu,(a0 p).2.2]⟩
      have hyJ:∀ r∈jacobson A,r•y=0:=fun r hr=>zSE (by
        show r*(a0 p).1=0
        have vfy:r*(a0 p).1=∑ s:Fin n,(S.e s*r*S.e u)*(a0 p).1:=by
          conv_lhs=>rw [← (a0 p).2.1,← zAs r,← z1m r,← S.sum_e,
            zFs,zFs,zFs]
        rw [vfy]
        refine zFZ fun s _ => ?_
        by_cases hsu:s=u
        · subst hsu
          obtain ⟨c,hc⟩:=vav p (S.e u*r*S.e u)
            (by rw [← zAs,← zAs,S.e_idem])
            (by rw [zAs,S.e_idem])
            (zMR _ _ (zML _ _ hr))
          rw [hc,zMA,zAs,vif,zm0,zs0]
        · by_cases hsv:s=v
          · subst hsv
            have hd1:finrank K (S.Qe v u)=1:=by
              rw [vaa,if_neg (fun h=>hsu h),
                if_pos (Or.inr (by show u.1+1=v.1;dsimp [u,v];omega))]
            have hb0v:S.e v*(b0 p).1=(b0 p).1:=by rw [hvu];exact (b0 p).2.1
            obtain ⟨c,hc⟩:=vae hd1
              (show (⟨(b0 p).1,hb0v,(b0 p).2.2⟩:S.Qe v u).1≠0 from va2 p)
              ⟨S.e v*r*S.e u,by rw [← zAs,← zAs,S.e_idem],
               by rw [zAs,S.e_idem]⟩
            change S.e v*r*S.e u=c•(b0 p).1 at hc;rw [hc,zMA,vif,zs0]
          · by_cases hsu1:s.1+1=u.1
            · exact vac (s:=s) (i:=v)
                (fun h=>hsv h) (by dsimp [u,v] at hsu1 ⊢;omega)
                (by dsimp [u,v] at hsu1 ⊢;omega) _
                (by rw [← zAs,← zAs,← zAs,S.e_idem])
                (by rw [zAs,hvu,(a0 p).2.2])
            · have hsr:S.e s*r*S.e u=0:=vac (s:=s) (i:=u) hsu hsu1
                (by have:s.1≠v.1:=fun h=>hsv (Fin.ext h);dsimp [u,v] at *;omega) _
                (by rw [← zAs,← zAs,S.e_idem]) (by rw [zAs,S.e_idem])
              rw [hsr,z0m])
      have hyu:S.e u•y≠0:=fun h=>va0 p (by
        have:=zCA Subtype.val h;change S.e u*(a0 p).1=0 at this
        rwa [(a0 p).2.1] at this)
      obtain ⟨f,hfi,_⟩:=S.qax hyJ hyu
      obtain ⟨φqv⟩:=hproj_inj q
      have huv:u≠v:=fun h=>by have:=zCA Fin.val h;dsimp [u,v] at this;omega
      have h0 : φqv (f ⟨1⟩)=0 :=
        zCA (fun k=>k ⟨1⟩) (S.qbm huv (φqv.toLinearMap.comp f))
      have hf10:f ⟨1⟩=f 0 :=
        (φqv.injective (h0.trans (zMz φqv).symm)).trans (zMz f).symm
      exact z10 (zCA Qf.val (hfi hf10))
  have vbl:∀ (p:Fin (n-1)),p.1+2=n → (b0 p).1*(a0 p).1=0:=fun p hp=>by
    let lastN:Fin n:=⟨n-1,by omega⟩
    have hvl:(⟨p.1+1,zL3 p.2⟩:Fin n)=lastN :=
      Fin.ext (by show p.1+1=n-1;omega)
    have hd1:finrank K (S.Qe lastN lastN)=1:=by
      rw [vaa,if_pos rfl,
        if_neg (show ¬ lastN.1 < n-1 by change ¬ n-1 < n-1;omega)]
    obtain ⟨c,hc⟩:=vae hd1 (show (⟨S.e lastN,S.e_idem _,S.e_idem _⟩ :
        S.Qe lastN lastN).1≠0 from S.e_ne lastN)
      ⟨(b0 p).1*(a0 p).1,by rw [← zAs,← hvl,(b0 p).2.1],
       by rw [zAs,← hvl,(a0 p).2.2]⟩
    change (b0 p).1*(a0 p).1=c•S.e lastN at hc
    have hJ:c•S.e lastN∈jacobson A:=hc ▸ zMR _ _ (vbn p);rw [zAS,S.qdr] at hJ
    rw [hc,hJ,z0s]
  exact S.qe0 hn vaa vac vae a0 b0 va0 va2
    vcd vav vaz vbl
lemma qen (S:Qb K A n) (had:S.Qj)
    (vao:∀ i j:Fin n,S.qam i j=if j.1=i.1∨j.1=i.1+1 then 1 else 0)
    (vah:∀ j s:Fin n,S.q8 j s=if j.1=s.1∨j.1=s.1+1 then 1 else 0)
    (p:Fin (n-1))
    (vb0:∀ z∈S.qc (p.1+1),
      S.e ⟨p.1,zL1 p.2⟩*z*S.e ⟨p.1,zL1 p.2⟩=0):False:=by
  let u:Fin n:=⟨p.1,zL1 p.2⟩
  let v:Fin n:=⟨p.1+1,zL3 p.2⟩
  obtain ⟨eqQ⟩:=(had v).2.1 u
  have hmu1:S.qam u v=1:=by rw [vao,if_pos (Or.inr rfl)]
  have hmv:S.mult u (S.Qc u v.1 ⧸
      (S.Qc u (v.1+1)).comap (S.Qc u v.1).subtype)=1:=by
    rw [S.qb1 eqQ,S.qf3 _ (fun _ => S.qar v),zSc,
      zCU,zCF,zEM,hmu1,z1m,S.qb7,
      vah,if_pos (Or.inr rfl)]
  have van:ZSg (S.Qo u (S.Qc u v.1)):=⟨fun x y=>zSE
    (zSE (zSE (by
      have h0z:∀ w:S.Qo u (S.Qc u v.1),w.1.1.1=0:=fun w=>by
        have h1:S.e u*w.1.1.1=w.1.1.1:=zCA (fun q=>q.1.1) w.2
        have h2:w.1.1.1*S.e u=w.1.1.1:=w.1.1.2;rw [← h2,← h1];exact vb0 w.1.1.1 w.1.2
      rw [h0z x,h0z y])))⟩
  have hmu0:S.mult u (S.Qc u v.1)=0:=by
    let _ : Module K (S.Qc u v.1):=Module.compHom _ (algebraMap K A)
    exact @Module.finrank_zero_of_subsingleton K (S.Qo u (S.Qc u v.1)) _ _ _ _ van
  let subP:ZSb A (S.Qc u v.1) :=
    (S.Qc u (v.1+1)).comap (S.Qc u v.1).subtype
  have hexP:subP.mkQ.ker=subP.subtype.range :=
    (zKM subP).trans (zRS subP).symm
  have vam:=S.qcd
    (S.qf (S.Qc u v.1).subtype zVI (S.q7 u))
    (M1:=subP) subP.subtype subP.mkQ (zBI subP) (zMS subP) hexP u
  rw [hmu0,hmv] at vam;omega
lemma qft (S:Qb K A n) (had:S.Qj)
    (vao:∀ i j:Fin n,S.qam i j=if j.1=i.1∨j.1=i.1+1 then 1 else 0)
    (vah:∀ j s:Fin n,S.q8 j s=if j.1=s.1∨j.1=s.1+1 then 1 else 0)
    (vaa:∀ s i:Fin n,finrank K (S.Qe s i) =
      if s=i then (if i.1 < n-1 then 2 else 1)
      else if s.1+1=i.1∨i.1+1=s.1 then 1 else 0)
    (vac:∀ {s i:Fin n},s≠i → s.1+1≠i.1 → i.1+1≠s.1 →
      ∀ x:A,S.e s*x=x → x*S.e i=x → x=0)
    (vae:∀ {s i:Fin n},finrank K (S.Qe s i)=1 →
      ∀ {g:S.Qe s i},g.1≠0 → ∀ x:S.Qe s i,∃ c:K,x.1=c•g.1)
    (a0:∀ p:Fin (n-1),S.Qe ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩)
    (b0:∀ p:Fin (n-1),S.Qe ⟨p.1+1,zL3 p.2⟩ ⟨p.1,zL1 p.2⟩)
    (va0:∀ p,(a0 p).1≠0) (va2:∀ p,(b0 p).1≠0)
    (p:Fin (n-1)):(a0 p).1*(b0 p).1≠0:=by
  classical
  intro h0
  let u:Fin n:=⟨p.1,zL1 p.2⟩;let v:Fin n:=⟨p.1+1,zL3 p.2⟩
  have vb0:∀ z∈S.qc (p.1+1),S.e u*z*S.e u=0:=fun z hz=>by
    have vge:∀ z∈S.qc (p.1+1),∀ l:A,S.e u*(l*z)*S.e u=0 :=
      fun z hz=>Submodule.span_induction
        (fun _ ⟨j,x,y,hj,h⟩ l=>by
          subst h
          by_cases hjp:j.1=p.1+1
          · have hjv:j=v:=Fin.ext hjp;subst hjv
            have hd1:finrank K (S.Qe u v)=1:=by
              rw [vaa,if_neg (fun h=>by have:=zCA Fin.val h;dsimp [u,v] at this;omega),
                if_pos (Or.inl rfl)]
            have hd2:finrank K (S.Qe v u)=1:=by
              rw [vaa,if_neg (fun h=>by have:=zCA Fin.val h;dsimp [u,v] at this;omega),
                if_pos (Or.inr rfl)]
            obtain ⟨c1,hc1⟩:=vae hd1 (va0 p) ⟨S.e u*(l*x)*S.e v,
              by rw [← zAs,← zAs,S.e_idem],by rw [zAs,S.e_idem]⟩
            obtain ⟨c2,hc2⟩:=vae hd2 (va2 p) ⟨S.e v*y*S.e u,
              by rw [← zAs,← zAs,S.e_idem],by rw [zAs,S.e_idem]⟩
            calc S.e u * (l * (x * S.e v * y)) * S.e u
                = (S.e u*(l*x)*S.e v)*(S.e v*y*S.e u):=by
                    have hv2:S.e v*S.e v=S.e v:=S.e_idem v
                    calc S.e u * (l * (x * S.e v * y)) * S.e u
                        = S.e u*(l*x)*(S.e v*S.e v)*y*S.e u:=by rw [hv2];simp only [zAs]
                      _ = (S.e u*(l*x)*S.e v)*(S.e v*y*S.e u):=by simp only [zAs]
              _ = (c1*c2)•((a0 p).1*(b0 p).1):=by
                    have hc1':S.e u*(l*x)*S.e v=c1•(a0 p).1:=hc1
                    have hc2':S.e v*y*S.e u=c2•(b0 p).1:=hc2;rw [hc1',hc2',zMA,zSC,zss]
              _ = 0:=by rw [h0,zs0]
          · have hux:S.e u*(l*x)*S.e j=0:=vac (s:=u) (i:=j)
              (fun h=>by have hv:p.1=j.1:=zCA Fin.val h;omega)
              (show p.1+1≠j.1 by omega) (show j.1+1≠p.1 by omega) _
              (by rw [← zAs,← zAs,S.e_idem]) (by rw [zAs (S.e u*(l*x)),S.e_idem])
            calc S.e u * (l * (x * S.e j * y)) * S.e u = (S.e u * (l * x) * S.e j) * y * S.e u := by
                  simp [mul_assoc]
              _ = 0:=by rw [hux,z0m,z0m])
        (fun _=>by simp)
        (fun x y _ _ hx hy l=>by rw [zma,zma,zam,hx l,hy l,za0])
        (fun r x _ hx l=>by rw [zEM,← zAs l r x];exact hx (l*r)) hz
    simpa using vge z hz 1
  exact S.qen had vao vah p vb0
lemma qdf (S:Qb K A n) (hn:2 ≤ n) (had:S.Qj)
    (hdd:dominantDim A=((2*n-2:ℕ):ℕ∞)) :
    ZNe (ZSF K n ≃ₐ[K] A):=by
  classical
  obtain ⟨vao,vah,hproj_inj,vaa⟩:=S.qfn hn had hdd
  have vac:∀ {s i:Fin n},s≠i → s.1+1≠i.1 → i.1+1≠s.1 →
      ∀ x:A,S.e s*x=x → x*S.e i=x → x=0:=fun {s i} h1 h2 h3 x hx1 hx2=>by
    have hd0:finrank K (S.Qe s i)=0:=by rw [vaa,if_neg h1,if_neg (fun h=>h.elim h2 h3)]
    have:ZSg (S.Qe s i):=Module.finrank_zero_iff.mp hd0
    exact zCA Subtype.val (zEl (⟨x,hx1,hx2⟩:S.Qe s i) 0)
  have vcg:∀ p:Fin (n-1),
      (∃ a:S.Qe ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩,a.1≠0) ∧
      (∃ b:S.Qe ⟨p.1+1,zL3 p.2⟩ ⟨p.1,zL1 p.2⟩,b.1≠0):=fun p=>by
    let u:Fin n:=⟨p.1,zL1 p.2⟩;let v:Fin n:=⟨p.1+1,zL3 p.2⟩
    have huv:u≠v:=fun h=>by have:=zCA Fin.val h;dsimp [u,v] at this;omega
    have h1:finrank K (S.Qe u v)=1:=by rw [vaa,if_neg huv,if_pos (Or.inl rfl)]
    have h2:finrank K (S.Qe v u)=1:=by rw [vaa,if_neg huv.symm,if_pos (Or.inr rfl)]
    obtain ⟨a,ha⟩ := @exists_ne _ (zNF (h1 ▸ Nat.zero_lt_one)) 0
    obtain ⟨b,hb⟩ := @exists_ne _ (zNF (h2 ▸ Nat.zero_lt_one)) 0
    exact ⟨⟨a,fun h=>ha (zSE h)⟩,⟨b,fun h=>hb (zSE h)⟩⟩
  let a0:∀ p:Fin (n-1),S.Qe ⟨p.1,zL1 p.2⟩ ⟨p.1+1,zL3 p.2⟩ :=
    fun p=>zCh (vcg p).1
  let b0:∀ p:Fin (n-1),S.Qe ⟨p.1+1,zL3 p.2⟩ ⟨p.1,zL1 p.2⟩ :=
    fun p=>zCh (vcg p).2
  have va0:∀ p,(a0 p).1≠0:=fun p=>zCS (vcg p).1
  have va2:∀ p,(b0 p).1≠0:=fun p=>zCS (vcg p).2
  have vbz:∀ p,(a0 p).1∈jacobson A:=fun p=>by
    have:=S.off (i:=⟨p.1,zL1 p.2⟩) (j:=⟨p.1+1,zL3 p.2⟩)
      (fun h=>by have:=zCA Fin.val h;dsimp at this;omega) (a0 p).1
    rwa [(a0 p).2.1,(a0 p).2.2] at this
  have vbn:∀ p,(b0 p).1∈jacobson A:=fun p=>by
    have:=S.off (i:=⟨p.1+1,zL3 p.2⟩) (j:=⟨p.1,zL1 p.2⟩)
      (fun h=>by have:=zCA Fin.val h;dsimp at this;omega) (b0 p).1
    rwa [(b0 p).2.1,(b0 p).2.2] at this
  have vae:∀ {s i:Fin n},finrank K (S.Qe s i)=1 →
      ∀ {g:S.Qe s i},g.1≠0 → ∀ x:S.Qe s i,∃ c:K,x.1=c•g.1 :=
    fun {s i} hd {g} hg x=>by
      have hsp:Submodule.span K ({g}:Set (S.Qe s i)) = ⊤ :=
        zEF ((zF3 fun h=>hg (zCA Subtype.val h)).trans hd.symm)
      obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp (hsp ▸ zMT (x:=x))
      exact ⟨c,(zCA Subtype.val hc).symm⟩
  have vcd:∀ p:Fin (n-1),(a0 p).1*(b0 p).1≠0 :=
    S.qft had vao vah vaa vac vae a0 b0 va0 va2
  exact S.qe1 hn hproj_inj vaa vac vae
    a0 b0 va0 va2 vbz vbn vcd
end Qb
theorem main_proof :
    ∀ (K:Type) [Field K] [IsAlgClosed K] (n:ℕ),2 ≤ n →
      ∀ (A:Type) [Ring A] [Algebra K A] [FiniteDimensional K A],
        (IsQuasiHereditary A∧ZHN A n ∧
            dominantDim A=((2*n-2:ℕ):ℕ∞)) ↔
          ZME K A (ZSF K n):=by
  intro K _ _ n hn A _ _ _
  constructor
  ·
    rintro ⟨hqh,vb2,hdd⟩
    obtain ⟨R⟩:=qc4 (K:=K) (A:=A) vb2
    have vfq:ZME K A R.Qg:=R.qdu
    have vfd:IsQuasiHereditary R.Qg:=qd8 R hqh
    have hdd0:dominantDim R.Qg=((2*n-2:ℕ):ℕ∞) :=
      (qdx vfq).symm.trans hdd
    obtain ⟨τ,had⟩:=Qb.qcx R.qg vfd
    obtain ⟨φ⟩:=(R.qg.reindex τ).qdf hn had hdd0;exact IsMoritaEquivalent.trans K vfq (qby φ.symm)
  ·
    intro hmor
    let eqB:ZSF K n ≃ₐ[K] Qa K n:=Qa.qfm (K:=K) hn
    have ve3:ZME K A (Qa K n) :=
      IsMoritaEquivalent.trans K hmor (qby eqB)
    have vff:ZHN (Qa K n) n :=
      (Qa.qg K n).qe6
    have vd0:ZHN A n:=(qd6 ve3 n).mpr vff
    have hddA:dominantDim A=((2*n-2:ℕ):ℕ∞) :=
      (qdx ve3).trans (Qa.qfq (K:=K) hn)
    obtain ⟨R⟩:=qc4 (K:=K) (A:=A) vd0
    have vfl:ZME K R.Qg (Qa K n) :=
      IsMoritaEquivalent.trans K R.qdu.symm ve3
    obtain ⟨ψ⟩:=R.qg.qe4 (Qa.qg K n) vfl
    have vfd:IsQuasiHereditary R.Qg :=
      qp ψ.toRingEquiv (Qa.qfa (K:=K) n (by omega))
    exact ⟨qd5 R vfd,vd0,hddA⟩
end Qaa

theorem OMA.solution : type_of% @OMA.S_mo_253944.main := Qaa.main_proof
