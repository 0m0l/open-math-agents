/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/

/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan, Yongle Hu
-/

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
Generic ingredient by Shawn Krisman/@telaviv, StrongSix/M2/BridgeLow.lean,
commit1625bdf3c0a7d9222bacd876d738d7540109bea6.
Only the namespace is changed. This is not our original theorem or target.
-/

/- Generic depth/CM/socle ingredients: Guan, Hu, Krisman; Apache-2.0.
Uses: #52742 (canonical statement). Detailed source credits are in the PR body.
The actual signed-Cramer/colon and mixed-invariant word argument is our own. -/
import OMAStatements.S_arxiv_2406_19715
import Mathlib
abbrev D5P (R:Type*):=_root_.PowerSeries R
namespace D5P
export _root_.PowerSeries (C X coeff coeff_C coeff_C_mul coeff_X_pow_mul' coeff_map coeff_mk coeff_mul coeff_mul_C coeff_one coeff_smul coeff_succ_X_mul coeff_zero_C coeff_zero_eq_constantCoeff_apply coeff_zero_one constantCoeff ext map mapAlgHom mapAlgHom_apply map_C map_X mk)
end D5P
namespace D5a
export _root_.Algebra.TensorProduct (algebraMap_apply lift map map_tmul tmul_mul_tmul tmul_pow)
end D5a
section Zgy
section Zft
open IsLocalRing LinearMap Module
universe v u
open RingTheory.Sequence Ideal CategoryTheory Abelian Limits Pointwise ModuleCat IsSMulRegular
variable {R:Type u} [CommRing R] [Small.{v} R]
section depth
noncomputable def ModuleCat.depth (N M:ModuleCat.{v} R):ℕ∞:=
 sSup {n:ℕ∞ | ∀i:ℕ,i < n→Subsingleton (Ext N M i)}
noncomputable def Ideal.depth (I:Ideal R) (M:ModuleCat.{v} R):ℕ∞:=
 ModuleCat.depth (ModuleCat.of R (Shrink.{v} (R⧸I))) M
noncomputable def IsLocalRing.depth [IsLocalRing R] (M:ModuleCat.{v} R):ℕ∞:=
 (IsLocalRing.maximalIdeal R).depth M
namespace ModuleCat
open Classical in
private lemma depth_eq_find (N M:ModuleCat.{v} R) (h:∃n,Nontrivial (Ext N M n)):
   N.depth M=Nat.find h:=by
 apply le_antisymm
 · simp only [depth,sSup_le_iff,Set.mem_ofPred_eq]
   intro n hn
   by_contra gt
   absurd Nat.find_spec h
   exact not_nontrivial_iff_subsingleton.mpr (hn (Nat.find h) (not_le.mp gt))
 · simp only [depth]
   apply le_sSup
   simpa using fun i hi ↦ not_nontrivial_iff_subsingleton.mp (hi i (le_refl i))
lemma Zjz (N M:ModuleCat.{v} R):
   N.depth M=⊤↔∀i,Subsingleton (Ext N M i):=by
 refine ⟨fun h ↦ ?_,fun h ↦ csSup_eq_top_of_top_mem (fun i _ ↦ h i)⟩
 by_contra! exist
 simp [depth_eq_find N M exist] at h
lemma Zbk {N M:ModuleCat.{v} R} {i:ℕ}
   (lt:i < N.depth M):Subsingleton (Ext N M i):=by
 by_cases lttop:N.depth M < ⊤
 · have : Nonempty {n : ℕ∞ | ∀ (i : ℕ), i < n → Subsingleton (Ext N M i)} := ⟨⟨(0 : ℕ∞), by simp⟩⟩
   exact ENat.sSup_mem_of_nonempty_of_lt_top lttop i lt
 · simp only [not_lt,top_le_iff,Zjz] at lttop
   exact lttop i
lemma ZfN (N M:ModuleCat.{v} R):N.depth M=
   sSup {n:ℕ∞ | n < ⊤∧∀i:ℕ,i < n→Subsingleton (Ext N M i)}:=by
 simp only [depth]
 by_cases h:⊤∈{n:ℕ∞ | ∀(i:ℕ),i < n→Subsingleton (Ext N M i)}
 · rw [csSup_eq_top_of_top_mem h,eq_comm,ENat.eq_top_iff_forall_ge]
   refine fun m ↦ le_sSup ?_
   simpa using fun i _ ↦ h i
 · congr
   ext n
   exact ⟨fun mem ↦ ⟨top_notMem_iff.mp h n mem,mem⟩,fun mem ↦ mem.2⟩
lemma ZaW [IsNoetherianRing R] (I:Ideal R)
   (N M:ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
   [Nontrivial N] (smul_lt:I•(⊤:Submodule R M) < ⊤)
   (hsupp:Module.support R N=PrimeSpectrum.zeroLocus I):
   N.depth M=I.depth M:=by
 have (n:ℕ):(∀i < n,Subsingleton (Ext N M i))↔
   (∀i < n,Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R⧸I))) M i)):=by
   refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
   · apply ((exists_isRegular_tfae I n M smul_lt).out 1 2).mpr
     use N
   · have rees:=((exists_isRegular_tfae I n M smul_lt).out 0 1).mpr h
     exact rees N ‹_› ‹_› (le_of_eq hsupp)
 simp only [ZfN,Ideal.depth]
 congr
 ext n
 induction n with
 | top => simp
 | coe n => simpa using this n
lemma ZfM (M:ModuleCat.{v} R) {N N':ModuleCat.{v} R} (e:N ≅ N'):
   N.depth M=N'.depth M:=by
 simp only [depth]
 congr
 ext n
 exact forall₂_congr fun i _ ↦
   (((extFunctor.{v} i).mapIso e.symm.op).app M).addCommGroupIsoToAddEquiv.subsingleton_congr
lemma ZeF (N:ModuleCat.{v} R) {M M':ModuleCat.{v} R} (e:M ≅ M'):
   N.depth M=N.depth M':=by
 simp only [depth]
 congr
 ext n
 exact forall₂_congr fun i _ ↦
   ((extFunctorObj N i).mapIso e).addCommGroupIsoToAddEquiv.subsingleton_congr
lemma Zz (N M:ModuleCat.{v} R):
   N.depth M=0↔Nontrivial (N→ₗ[R] M):=by
 refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
 · simp only [depth] at h
   have:1∉{n:ℕ∞ | ∀(i:ℕ),i < n→Subsingleton (Ext N M i)}:=by
     by_contra mem
     absurd le_sSup mem
     simp [h]
   simpa [not_subsingleton_iff_nontrivial,Ext.addEquiv₀.nontrivial_congr,
     (ModuleCat.homLinearEquiv (S:=R)).nontrivial_congr] using this
 · apply nonpos_iff_eq_zero.mp (sSup_le (fun n mem ↦ ?_))
   by_contra pos
   absurd mem 0 (lt_of_not_ge pos)
   simpa [not_subsingleton_iff_nontrivial,Ext.addEquiv₀.nontrivial_congr,
     (ModuleCat.homLinearEquiv (S:=R)).nontrivial_congr] using h
lemma Zaz
   (S:ShortComplex (ModuleCat.{v} R)) (hS:S.ShortExact) (N:ModuleCat.{v} R):
   S.X₁.depth N⊓S.X₃.depth N≤S.X₂.depth N:=by
 apply le_sSup
 simp only [Set.mem_ofPred_eq,lt_inf_iff,and_imp]
 intro i hi1 hi3
 have zero1:IsZero (AddCommGrpCat.of (Ext S.X₁ N i)):=
   AddCommGrpCat.isZero_of_iff_subsingleton.mpr (Zbk hi1)
 have zero3:IsZero (AddCommGrpCat.of (Ext S.X₃ N i)):=
   AddCommGrpCat.isZero_of_iff_subsingleton.mpr (Zbk hi3)
 exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
   (Ext.contravariant_sequence_exact₂' hS N i)
   (zero3.eq_zero_of_src _) (zero1.eq_zero_of_tgt _)
lemma Zap [IsNoetherianRing R] (I:Ideal R)
   (N M:ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
   [Nontrivial N] (smul_lt:I•(⊤:Submodule R M) < ⊤)
   (hsupp:Module.support R N=PrimeSpectrum.zeroLocus I):
   N.depth M=sSup {(List.length rs:ℕ∞) | (rs:List R)
     (_:RingTheory.Sequence.IsRegular M rs) (_:∀r∈rs,r∈I)}:=by
 rw [ZfN]
 congr
 ext m
 simp only [exists_prop]
 refine ⟨fun ⟨lt_top,h⟩ ↦ ?_,fun ⟨rs,reg,mem,len⟩ ↦ ?_⟩
 · rcases ENat.ne_top_iff_exists.mp lt_top.ne with ⟨n,hn⟩
   simp only [← hn,Nat.cast_lt,Nat.cast_inj] at h ⊢
   rcases ((exists_isRegular_tfae I n M smul_lt).out 2 3).mp (by use N) with ⟨rs,len,mem,reg⟩
   use rs
 · simp only [← len,ENat.natCast_lt_top,Nat.cast_lt,true_and]
   have rees:=((exists_isRegular_tfae I rs.length M smul_lt).out 3 0).mp (by use rs)
   exact rees N ‹_› ‹_› (le_of_eq hsupp)
end ModuleCat
lemma Ideal.Zap [IsNoetherianRing R] (I:Ideal R)
   (M:ModuleCat.{v} R) [Module.Finite R M] (smul_lt:I•(⊤:Submodule R M) < ⊤):
   I.depth M=sSup {(List.length rs:ℕ∞) | (rs:List R)
     (_:IsRegular M rs) (_:∀r∈rs,r∈I)}:=by
 have:Nontrivial (R⧸I):=by
   apply Submodule.Quotient.nontrivial_iff.mpr
   by_contra eq
   simp [eq] at smul_lt
 apply ModuleCat.Zap I (ModuleCat.of R (Shrink.{v} (R⧸I))) M smul_lt
 rw [(Shrink.linearEquiv R (R⧸I)).support_eq,Module.support_eq_zeroLocus,
   Ideal.annihilator_quotient]
lemma IsLocalRing.ideal_depth_eq_sSup_length_isRegular [IsLocalRing R] [IsNoetherianRing R]
   (I:Ideal R) (netop:I≠⊤) (M:ModuleCat.{v} R) [Module.Finite R M]
   [Nontrivial M]:I.depth M=sSup {(List.length rs:ℕ∞) | (rs:List R)
     (_:IsRegular M rs) (_:∀r∈rs,r∈I)}:=
 Ideal.Zap I M (lt_of_le_of_lt
   (Submodule.smul_mono (le_maximalIdeal netop) (le_refl _))
     (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
       (IsLocalRing.maximalIdeal_le_jacobson _)).lt_top')
lemma IsLocalRing.Zap [IsLocalRing R] [IsNoetherianRing R]
   (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]:
   IsLocalRing.depth M=sSup {(List.length rs:ℕ∞) | (rs:List R)
     (_:RingTheory.Sequence.IsRegular M rs) (_:∀r∈rs,r∈maximalIdeal R)}:=
 IsLocalRing.ideal_depth_eq_sSup_length_isRegular (maximalIdeal R) IsPrime.ne_top' M
lemma IsLocalRing.ideal_depth_le_depth [IsLocalRing R] [IsNoetherianRing R]
   (I:Ideal R) (netop:I≠⊤) (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]:
   I.depth M≤IsLocalRing.depth M:=by
 rw [ideal_depth_eq_sSup_length_isRegular I netop,Zap]
 apply sSup_le (fun n hn ↦ le_sSup ?_)
 rcases hn with ⟨rs,reg,mem,len⟩
 have:∀r∈rs,r∈maximalIdeal R:=fun r a ↦ (le_maximalIdeal netop) (mem r a)
 use rs
section
universe w
variable [Small.{w} R] {N M:Type v} {N' M':Type w}
 [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
 [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
end
end depth
end Zft
section Zkf
universe w v u
open IsLocalRing LinearMap
open RingTheory.Sequence Ideal CategoryTheory Abelian Limits
variable {R:Type u} [CommRing R] [Small.{v} R]
open Pointwise ModuleCat IsSMulRegular
lemma ZR {N M:ModuleCat.{v} R} {i:ℕ}
   (lt:i < _root_.ModuleCat.depth N M):Subsingleton (Ext N M i):=
 ModuleCat.Zbk lt
lemma Zai [IsNoetherianRing R] (I:Ideal R)
   (N M:ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
   [Nontrivial M] [Nontrivial N] (smul_lt:I•(⊤:Submodule R M) < ⊤)
   (hsupp:Module.support R N=PrimeSpectrum.zeroLocus I):
   _root_.ModuleCat.depth N M=I.depth M:=
 ModuleCat.ZaW I N M smul_lt hsupp
lemma Zcg (M:ModuleCat.{v} R) {N N':ModuleCat.{v} R} (e:N ≅ N'):
 _root_.ModuleCat.depth N M=_root_.ModuleCat.depth N' M:=ModuleCat.ZfM M e
lemma Zch (N:ModuleCat.{v} R) {M M':ModuleCat.{v} R} (e:M ≅ M'):
 _root_.ModuleCat.depth N M=_root_.ModuleCat.depth N M':=ModuleCat.ZeF N e
lemma ZE (N M:ModuleCat.{v} R):
 _root_.ModuleCat.depth N M=0↔Nontrivial (N→ₗ[R] M):=ModuleCat.Zz N M
lemma Zv
   (S:ShortComplex (ModuleCat.{v} R)) (hS:S.ShortExact)
   (N:ModuleCat.{v} R):_root_.ModuleCat.depth S.X₂ N≥_root_.ModuleCat.depth S.X₁ N⊓_root_.ModuleCat.depth S.X₃ N:=
 ModuleCat.Zaz S hS N
lemma ZT [IsNoetherianRing R] (I:Ideal R)
   (N M:ModuleCat.{v} R) [Module.Finite R M] [Module.Finite R N]
   [Nontrivial M] [Nontrivial N] (smul_lt:I•(⊤:Submodule R M) < ⊤)
   (hsupp:Module.support R N=PrimeSpectrum.zeroLocus I):
   _root_.ModuleCat.depth N M=sSup {(List.length rs:ℕ∞) | (rs:List R)
   (_:RingTheory.Sequence.IsRegular M rs) (_:∀r∈rs,r∈I)}:=
 ModuleCat.Zap I N M smul_lt hsupp
lemma IsLocalRing.depth_eq_sSup_length_regular [IsLocalRing R] [IsNoetherianRing R]
   (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]:
   IsLocalRing.depth M=sSup {(List.length rs:ℕ∞) | (rs:List R)
   (_:RingTheory.Sequence.IsRegular M rs) (_:∀r∈rs,r∈maximalIdeal R)}:=
 IsLocalRing.Zap M
section depth
lemma Zt (N M:ModuleCat.{v} R) (x:R)
   (reg:IsSMulRegular M x) (mem:x∈Module.annihilator R N):
   _root_.ModuleCat.depth N (ModuleCat.of R (QuotSMulTop x M))+1=_root_.ModuleCat.depth N M:=by
 simp only [ModuleCat.depth,add_comm]
 have iff (i:ℕ):Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i)↔
   (Subsingleton (Ext N M i)∧Subsingleton (Ext N M (i+1))):=by
   refine ⟨fun h ↦ ?_,fun ⟨h1,h3⟩ ↦ ?_⟩
   · constructor
     · exact @Function.Injective.subsingleton _ _ _ ((AddCommGrpCat.mono_iff_injective _).mp
         (ShortComplex.Exact.mono_g
         (Ext.covariant_sequence_exact₂' N reg.smulShortComplex_shortExact i)
         (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator mem i))) h
     · exact @Function.Surjective.subsingleton _ _ _ h ((AddCommGrpCat.epi_iff_surjective _).mp
         (ShortComplex.Exact.epi_f
         (Ext.covariant_sequence_exact₁' N reg.smulShortComplex_shortExact i (i+1) rfl)
         (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator mem (i+1))))
   · exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
       (Ext.covariant_sequence_exact₃' N reg.smulShortComplex_shortExact i (i+1) rfl)
       ((@AddCommGrpCat.isZero_of_subsingleton _ h1).eq_zero_of_src _)
       ((@AddCommGrpCat.isZero_of_subsingleton _ h3).eq_zero_of_tgt _)
 apply le_antisymm
 · rw [ENat.add_sSup ⟨0, by simp⟩]
   apply iSup_le (fun n ↦ iSup_le (fun hn ↦ ?_))
   apply le_sSup
   intro i hi
   by_cases eq0:i=0
   · rw [eq0,Ext.addEquiv₀.subsingleton_congr,ModuleCat.homAddEquiv.subsingleton_congr]
     exact linearMap_subsingleton_of_mem_annihilator reg mem
   · have eq:i-1+1=i:=Nat.sub_one_add_one eq0
     have:i-1 < n:=by
       enat_to_nat
       omega
     have:=((iff (i-1)).mp (hn (i-1) this)).2
     simpa only [eq] using this
 · apply sSup_le (fun n hn ↦ ?_)
   by_cases eq0:n=0
   · simp [eq0]
   · have:n-1+1=n:=by
       enat_to_nat
       omega
     rw [add_comm,← this]
     apply add_le_add_left
     apply le_sSup
     intro i hi
     have lt2:i+1 < n:=by
       enat_to_nat
       omega
     have lt1:i < n:=lt_of_le_of_lt (self_le_add_right _ _) lt2
     exact (iff i).mpr ⟨hn i lt1,hn (i+1) lt2⟩
lemma Ideal.depth_quotSMulTop_succ_eq_moduleDepth (I:Ideal R) (M:ModuleCat.{v} R) (x:R)
   (reg:IsSMulRegular M x) (mem:x∈I):
   I.depth (ModuleCat.of R (QuotSMulTop x M))+1=I.depth M:=by
 apply Zt _ M x reg
 simpa [LinearEquiv.annihilator_eq (Shrink.linearEquiv R (R⧸I)),Ideal.annihilator_quotient]
lemma IsLocalRing.depth_quotSMulTop_succ_eq_moduleDepth [IsLocalRing R] (M:ModuleCat.{v} R)
   (x:R) (reg:IsSMulRegular M x) (mem:x∈maximalIdeal R):
   IsLocalRing.depth (ModuleCat.of R (QuotSMulTop x M))+1=IsLocalRing.depth M:=
 (maximalIdeal R).depth_quotSMulTop_succ_eq_moduleDepth M x reg mem
lemma Zd (N M:ModuleCat.{v} R)
   (rs:List R) (reg:IsWeaklyRegular M rs) (h:∀r∈rs,r∈Module.annihilator R N):
   _root_.ModuleCat.depth N (ModuleCat.of R (M⧸(Ideal.ofList rs)•(⊤:Submodule R M)))+rs.length=
   _root_.ModuleCat.depth N M:=by
 generalize len:rs.length=n
 induction n generalizing M rs
 · rw [List.length_eq_zero_iff.mp len,Ideal.ofList_nil,Submodule.bot_smul]
   simpa using Zch N (Submodule.quotEquivOfEqBot ⊥ rfl).toModuleIso
 · rename_i n hn
   match rs with
   | [] => simp at len
   | x :: rs' =>
     simp only [Nat.cast_add,Nat.cast_one]
     simp only [List.length_cons,Nat.add_right_cancel_iff] at len
     have:IsSMulRegular M x:=((isWeaklyRegular_cons_iff M _ _).mp reg).1
     rw [Zch N
       (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x rs').toModuleIso,
       ← Zt N M x this (h x List.mem_cons_self),
       ← hn (ModuleCat.of R (QuotSMulTop x M)) rs' ((isWeaklyRegular_cons_iff M _ _).mp reg).2
       (fun r hr ↦ h r (List.mem_cons_of_mem x hr)) len,add_assoc]
lemma Zc (I:Ideal R)
   (M:ModuleCat.{v} R) (rs:List R) (reg:IsWeaklyRegular M rs)
   (h:∀r∈rs,r∈I):
   I.depth (ModuleCat.of R (M⧸(Ideal.ofList rs)•(⊤:Submodule R M)))+rs.length=
   I.depth M:=by
 apply Zd _ M rs reg
 convert h
 rw [LinearEquiv.annihilator_eq (Shrink.linearEquiv R (R⧸I)),Ideal.annihilator_quotient]
lemma Zj [IsLocalRing R]
   (M:ModuleCat.{v} R) (rs:List R)
   (reg:IsRegular M rs):
   IsLocalRing.depth (ModuleCat.of R (M⧸(Ideal.ofList rs)•(⊤:Submodule R M)))+rs.length=
   IsLocalRing.depth M:=by
 apply Zc _ M rs reg.toIsWeaklyRegular
 intro r hr
 simp only [mem_maximalIdeal,mem_nonunits_iff]
 by_contra isu
 absurd reg.2
 simp [eq_top_of_isUnit_mem (ofList rs) (Ideal.subset_span hr) isu]
section ring
local instance (R:Type*) [CommRing R] (I:Ideal R) [IsNoetherianRing R]:
   IsNoetherianRing (R⧸I):=
 isNoetherianRing_of_surjective R _ (Ideal.Quotient.mk I)
   Ideal.Quotient.mk_surjective
lemma IsLocalRing.depth_eq_of_ringEquiv {R R':Type*} [CommRing R] [CommRing R']
   [IsLocalRing R] [IsNoetherianRing R] [IsLocalRing R'] [IsNoetherianRing R'] (e:R ≃+*R'):
   IsLocalRing.depth (ModuleCat.of R R)=IsLocalRing.depth (ModuleCat.of R' R'):=by
 let _:RingHomInvPair e.toRingHom e.symm.toRingHom:=RingHomInvPair.of_ringEquiv e
 let _:RingHomInvPair e.symm.toRingHom e.toRingHom:=RingHomInvPair.symm _ _
 let e':R ≃ₛₗ[e.toRingHom] R':={
   __:=e
   map_smul' a b:=by simp}
 simp only [depth_eq_sSup_length_regular]
 congr!
 rename_i n
 refine ⟨fun ⟨rs,reg,mem,len⟩ ↦ ?_,fun ⟨rs,reg,mem,len⟩ ↦ ?_⟩
 · use List.map e.toRingHom rs,(LinearEquiv.isRegular_congr' e' rs).mp reg
   simpa [len]
 · use List.map e.symm.toRingHom rs,(LinearEquiv.isRegular_congr' e'.symm rs).mp reg
   simpa [len]
lemma IsLocalRing.depth_eq_of_algebraMap_surjective [IsLocalRing R] [IsNoetherianRing R]
   {S:Type u} [CommRing S] [IsLocalRing S] [Algebra R S] [Small.{v} S] [IsNoetherianRing S]
   (M:Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M]
   [IsScalarTower R S M] [Nontrivial M] (surj:Function.Surjective (algebraMap R S)):
   IsLocalRing.depth (ModuleCat.of R M)=IsLocalRing.depth (ModuleCat.of S M):=by
 have:Module.Finite S M:=Module.Finite.of_restrictScalars_finite R S M
 have loc_hom:IsLocalHom (algebraMap R S):=
   Function.Surjective.isLocalHom (algebraMap R S) surj
 simp only [depth_eq_sSup_length_regular]
 congr!
 rename_i n
 refine ⟨fun ⟨rs,reg,mem,len⟩ ↦ ?_,fun ⟨rs,reg,mem,len⟩ ↦ ?_⟩
 · have mem':∀r∈rs.map (algebraMap R S),r∈maximalIdeal S:=by
     intro r hr
     simp only [List.mem_map] at hr
     rcases hr with ⟨r',hr',eq⟩
     simpa [← eq] using mem r' hr'
   have reg':RingTheory.Sequence.IsRegular M (rs.map (algebraMap R S)):=by
     refine ⟨(RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S M rs).mpr reg.1,?_⟩
     apply (ne_top_of_le_ne_top (Ne.symm _) (Submodule.smul_mono_left (span_le.mpr mem'))).symm
     apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
     exact IsLocalRing.maximalIdeal_le_jacobson _
   use rs.map (algebraMap R S),reg',mem'
   simpa
 · rcases List.map_surjective_iff.mpr surj rs with ⟨rs',hrs'⟩
   have mem':∀r∈rs',r∈maximalIdeal R:=by
     intro r hr
     have:algebraMap R S r∈maximalIdeal S:=by
       apply mem
       simp only [← hrs',List.mem_map]
       use r
     simpa using this
   have reg':RingTheory.Sequence.IsRegular M rs':=by
     refine ⟨(RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff S M rs').mp
       (by simpa [hrs'] using reg.1),?_⟩
     apply (ne_top_of_le_ne_top (Ne.symm _) (Submodule.smul_mono_left (span_le.mpr mem'))).symm
     apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
     exact IsLocalRing.maximalIdeal_le_jacobson _
   use rs',reg',mem'
   simpa [← hrs'] using len
omit [Small.{v,u} R] in
lemma IsLocalRing.depth_quotient_regular_succ_eq_depth [IsLocalRing R] [IsNoetherianRing R] (x:R)
   (reg:IsSMulRegular R x) (mem:x∈maximalIdeal R):
   letI:IsLocalRing (R⧸x•(⊤:Ideal R)):=
     have:Nontrivial (R⧸x•(⊤:Ideal R)):=
       Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
     have:IsLocalHom (Ideal.Quotient.mk (x•(⊤:Ideal R))):=
       IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
     IsLocalRing.of_surjective (Ideal.Quotient.mk (x•(⊤:Ideal R))) Ideal.Quotient.mk_surjective
   IsLocalRing.depth (ModuleCat.of (R⧸x•(⊤:Ideal R)) (R⧸x•(⊤:Ideal R)))+1=
   IsLocalRing.depth (ModuleCat.of R R):=by
 have:Nontrivial (R⧸x•(⊤:Ideal R)):=
       Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
 have loc_hom:IsLocalHom (Ideal.Quotient.mk (x•(⊤:Ideal R))):=
     IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
 have:IsLocalRing (R⧸x•(⊤:Ideal R)):=
   IsLocalRing.of_surjective (Ideal.Quotient.mk (x•(⊤:Ideal R))) Ideal.Quotient.mk_surjective
 rw [← IsLocalRing.depth_quotSMulTop_succ_eq_moduleDepth (ModuleCat.of R R) x reg mem,eq_comm]
 congr 1
 apply depth_eq_of_algebraMap_surjective _
 simpa only [Quotient.algebraMap_eq] using Ideal.Quotient.mk_surjective
omit [Small.{v,u} R] in
lemma IsLocalRing.Zj [IsLocalRing R]
   [IsNoetherianRing R] (rs:List R) (reg:RingTheory.Sequence.IsWeaklyRegular R rs)
   (mem:∀r∈rs,r∈maximalIdeal R):
   letI:IsLocalRing (R⧸Ideal.ofList rs):=
     have:Nontrivial (R⧸Ideal.ofList rs):=Submodule.Quotient.nontrivial_iff.mpr
       (ne_top_of_le_ne_top IsPrime.ne_top' (span_le.mpr mem))
     have:IsLocalHom (Ideal.Quotient.mk (Ideal.ofList rs)):=
       IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
     IsLocalRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
   IsLocalRing.depth (ModuleCat.of (R⧸Ideal.ofList rs)
     (R⧸Ideal.ofList rs))+rs.length=
   IsLocalRing.depth (ModuleCat.of R R):=by
 generalize len:rs.length=n
 induction n generalizing R rs
 · let e:R⧸ofList rs ≃+*R:=
     (RingEquiv.ofBijective _ ((Ideal.Quotient.mk_bijective_iff_eq_bot (Ideal.ofList rs)).mpr
       (by simp [List.length_eq_zero_iff.mp len]))).symm
   have:IsLocalRing (R⧸ofList rs):=RingEquiv.isLocalRing e.symm
   have:IsNoetherianRing (R⧸ofList rs):=isNoetherianRing_of_ringEquiv R e.symm
   simpa using IsLocalRing.depth_eq_of_ringEquiv e
 · rename_i n hn _ _ _
   match rs with
   | [] => simp at len
   | x :: rs' =>
     let _:IsLocalRing (R⧸Ideal.ofList (x :: rs')):=
       have:Nontrivial (R⧸Ideal.ofList (x :: rs')):=
         Submodule.Quotient.nontrivial_iff.mpr
         (ne_top_of_le_ne_top IsPrime.ne_top' (span_le.mpr mem))
       have:IsLocalHom (Ideal.Quotient.mk (Ideal.ofList (x :: rs'))):=
         IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
       IsLocalRing.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
     simp only [List.length_cons,Nat.add_right_cancel_iff] at len
     simp only [List.mem_cons,forall_eq_or_imp] at mem
     simp only [Nat.cast_add,Nat.cast_one,← add_assoc,
      ← depth_quotient_regular_succ_eq_depth x ((isWeaklyRegular_cons_iff _ x rs').mp reg).1 mem.1]
     have:Nontrivial (R⧸x•(⊤:Ideal R)):=
       Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul] using mem.1)
     have loc_hom:IsLocalHom (Ideal.Quotient.mk (x•(⊤:Ideal R))):=
       IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
     have:IsLocalRing (R⧸x•(⊤:Ideal R)):=
       IsLocalRing.of_surjective (Ideal.Quotient.mk (x•(⊤:Ideal R)))
         Ideal.Quotient.mk_surjective
     have mem':∀r∈List.map (Ideal.Quotient.mk (x•(⊤:Ideal R))) rs',
       r∈maximalIdeal (R⧸x•(⊤:Ideal R)):=by
       intro r hr
       rcases List.mem_map.mp hr with ⟨r',hr',eq⟩
       simpa [← eq] using mem.2 r' hr'
     simp [← hn (rs'.map (Ideal.Quotient.mk (x•(⊤:Ideal R))))
       ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R⧸x•(⊤:Ideal R))
         (R⧸x•(⊤:Ideal R)) rs').mpr ((isWeaklyRegular_cons_iff _ x rs').mp reg).2) mem'
         (by simpa using len)]
     let f:=(Ideal.Quotient.mk (ofList (rs'.map (Ideal.Quotient.mk (x•(⊤:Ideal R)))))).comp
       (Ideal.Quotient.mk (x•(⊤:Ideal R)))
     have surj:Function.Surjective f:=by
       simp only [RingHom.coe_comp,f]
       exact Function.Surjective.comp Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective
     have eq:RingHom.ker f=ofList (x :: rs'):=by
       have hs:=Submodule.ideal_span_singleton_smul x (⊤:Ideal R)
       simp only [smul_eq_mul,mul_top] at hs
       change RingHom.ker ((Ideal.Quotient.mk
         (ofList (rs'.map (Ideal.Quotient.mk (x•(⊤:Ideal R)))))).comp
         (Ideal.Quotient.mk (x•(⊤:Ideal R))))=_
       rw [← RingHom.comap_ker,mk_ker,← Ideal.map_ofList,
         Ideal.comap_map_of_surjective' (Ideal.Quotient.mk (x•(⊤:Ideal R)))
           Ideal.Quotient.mk_surjective,mk_ker,ofList_cons,← hs]
       exact sup_comm (Ideal.ofList rs') (Ideal.span {x})
     let e:R⧸ofList (x :: rs') ≃+*((R⧸x•(⊤:Ideal R))⧸
       ofList (rs'.map (Ideal.Quotient.mk (x•(⊤:Ideal R))))):=
       (Ideal.quotientEquivAlgOfEq R eq).symm.toRingEquiv.trans
       (RingHom.quotientKerEquivOfSurjective surj)
     let _:=RingEquiv.isLocalRing e
     let _:=isNoetherianRing_of_ringEquiv _ e
     exact IsLocalRing.depth_eq_of_ringEquiv e
end ring
end depth
section PolyHeight
open Polynomial
variable (R:Type*) [CommRing R]
open IsLocalRing
lemma Zp [IsLocalRing R] (I:Ideal R)
   (mem:maximalIdeal R∈I.minimalPrimes):maximalIdeal R=I.radical:=by
 have eq:I.minimalPrimes={maximalIdeal R}:=by
   ext p
   refine ⟨fun h ↦ Set.mem_singleton_iff.mpr ?_,fun h ↦ by simpa [Set.mem_singleton_iff.mp h]⟩
   let _:p.IsPrime:=h.1.1
   exact Minimal.eq_of_le mem.out h.1 (le_maximalIdeal_of_isPrime p)
 simpa [eq] using Ideal.sInf_minimalPrimes (I:=I)
namespace Polynomial
variable [IsNoetherianRing R]
lemma Zdi [IsLocalRing R]:
   ((maximalIdeal R).map C).height=(maximalIdeal R).height:=by
 let:(Ideal.map C (maximalIdeal R)).IsPrime:=inferInstance
 apply le_antisymm
 · rcases (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing with ⟨s,min,card⟩
   have eq:=Zp R _ min
   have eqrad:Ideal.map C (maximalIdeal R)=((Ideal.span s).map C).radical:=by
     apply le_antisymm _ ((Ideal.IsPrime.radical_le_iff ‹_›).mpr (Ideal.map_mono min.1.2))
     simpa [Zp R _ min] using Ideal.map_radical_le _
   let _:((Ideal.span (s:Set R)).map C).radical.IsPrime:=by simpa [← eqrad]
   have:Ideal.map C (maximalIdeal R)∈((Ideal.span s).map C).minimalPrimes:=by
     rw [eqrad]
     refine ⟨?_,fun p ⟨prime,Ile⟩ _ ↦ (Ideal.IsPrime.radical_le_iff prime).mpr Ile⟩
     simpa [Ideal.radical_le_radical_iff.mp (le_refl _)]
   apply le_trans (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ this)
   have fg:(Ideal.map C (Ideal.span (s:Set R))).FG:=
     (isNoetherianRing_iff_ideal_fg R[X]).mp inferInstance _
   simp only [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr fg,map_natCast,← card,Nat.cast_le]
   rw [Ideal.map_span,← Set.ncard_coe_finset s]
   apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _))
     (Set.ncard_image_le s.finite_toSet)
 ·
   let map':PrimeSpectrum R→PrimeSpectrum R[X]:=fun p ↦
     ⟨p.1.map C,(have:=p.2; inferInstance)⟩
   have hmono:StrictMono map':=by
     intro p q lt
     simp only [← PrimeSpectrum.asIdeal_lt_asIdeal,map']
     apply (Set.ssubset_iff_of_subset (Ideal.map_mono (le_of_lt lt))).mpr
     rcases (Set.ssubset_iff_of_subset (le_of_lt lt)).mp lt with ⟨x,hx⟩
     use C x
     simp only [SetLike.mem_coe,Ideal.mem_map_of_mem _ hx.1,Ideal.mem_map_C_iff,not_forall,
       true_and]
     use 0
     simpa using hx.2
   have h:=Order.height_le_height_apply_of_strictMono map' hmono
     (⟨maximalIdeal R,inferInstance⟩:PrimeSpectrum R)
   rw [← PrimeSpectrum.height_eq_orderHeight,← PrimeSpectrum.height_eq_orderHeight] at h
   exact h
lemma Zag [IsLocalRing R] (m:Ideal R[X]) [h:m.IsPrime]
   (eqm:m.comap C=maximalIdeal R):m.height≤(maximalIdeal R).height+1:=by
 let:(Ideal.map C (maximalIdeal R)).IsPrime:=inferInstance
 have maple:(maximalIdeal R).map C≤ m:=by simp [Ideal.map_le_iff_le_comap,eqm]
 let _:IsPrincipalIdealRing (IsLocalRing.ResidueField R)[X]:=inferInstance
 rcases IsPrincipalIdealRing.principal (Ideal.map (mapRingHom (residue R)) m) with ⟨x,hx⟩
 rcases map_surjective (residue R) residue_surjective x with ⟨y,hy⟩
 have eqsup:m=(maximalIdeal R).map C⊔Ideal.span {y}:=by
   calc
     m=m⊔RingHom.ker (mapRingHom (residue R)):=by
       simpa only [ker_mapRingHom,left_eq_sup,ker_residue] using maple
     _=((Ideal.span {y}).map (mapRingHom (residue R))).comap (mapRingHom (residue R)):=by
       simp [← Ideal.comap_map_of_surjective' (mapRingHom (residue R))
         (map_surjective (residue R) residue_surjective),hx,Ideal.map_span,hy]
     _=_:=by
       simp only [Ideal.comap_map_of_surjective' (mapRingHom (residue R))
         (map_surjective (residue R) residue_surjective),sup_comm,ker_mapRingHom,ker_residue]
 rcases (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing with ⟨s,min,card⟩
 have eq:=Zp R _ min
 have eqrad:Ideal.map C (maximalIdeal R)=((Ideal.span s).map C).radical:=by
   apply le_antisymm _ ((Ideal.IsPrime.radical_le_iff ‹_›).mpr (Ideal.map_mono min.1.2))
   simpa [Zp R _ min] using Ideal.map_radical_le _
 have:m∈(((Ideal.span s).map C)⊔Ideal.span {y}).minimalPrimes:=by
   refine ⟨?_,fun p ⟨prime,le⟩ _ ↦ by
     simpa [eqsup,eqrad,Ideal.IsPrime.radical_le_iff prime] using le⟩
   simp only [h,sup_le_iff,true_and]
   simpa only [eqsup,le_sup_right,and_true] using le_sup_of_le_left (Ideal.map_mono min.1.2)
 rw [Ideal.map_span,← Ideal.span_union] at this
 apply le_trans (Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ this)
 have fg:(Ideal.span (⇑C '' ↑s∪{y})).FG:=
   (isNoetherianRing_iff_ideal_fg R[X]).mp inferInstance _
 simp only [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr fg,map_natCast,← card]
 rw [← ENat.natCast_one,← ENat.natCast_add,ENat.natCast_le_natCast,← Set.ncard_coe_finset s]
 apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _))
 apply le_trans (Set.ncard_union_le _ _)
 simpa only [Set.ncard_singleton,add_le_add_iff_right] using (Set.ncard_image_le s.finite_toSet)
end Polynomial
end PolyHeight
section PrimeHeight
variable {R:Type*} [CommRing R]
noncomputable def Ideal.primeHeight (I:Ideal R) [hI:I.IsPrime]:ℕ∞:=
 Order.height (⟨I,hI⟩:PrimeSpectrum R)
lemma Ideal.height_eq_primeHeight (I:Ideal R) [I.IsPrime]:I.height=I.primeHeight:=
 PrimeSpectrum.height_eq_orderHeight ⟨I,inferInstance⟩
lemma Ideal.primeHeight_add_one_le_of_lt {I J:Ideal R} [I.IsPrime] [J.IsPrime] (h:I < J):
   I.primeHeight+1≤J.primeHeight:=by
 rw [← I.height_eq_primeHeight,← J.height_eq_primeHeight]
 exact Ideal.height_add_one_le_of_lt_of_isPrime h
end PrimeHeight
end Zkf
section Zkg
open IsLocalRing LinearMap ModuleCat Pointwise
open RingTheory.Sequence Ideal CategoryTheory Abelian Limits
universe u v
variable {R:Type u} [CommRing R]
lemma Zep [IsLocalRing R] {x:R} (mem:x∈maximalIdeal R)
   (L:Type*) [AddCommGroup L] [Module R L] [Module.Finite R L] [Nontrivial L]:
   Nontrivial (QuotSMulTop x L):=by
 apply Submodule.Quotient.nontrivial_iff.mpr (Ne.symm _)
 apply Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator
 exact IsLocalRing.maximalIdeal_le_jacobson _ mem
theorem Zbe [IsNoetherianRing R] [IsLocalRing R] (M N:ModuleCat.{v} R)
   [Module.Finite R M] [Nfin:Module.Finite R N] [Nontrivial M] [Nntr:Nontrivial N]
   [Small.{v} R]:_root_.ModuleCat.depth N M≥IsLocalRing.depth M-
   (Module.supportDim R N).unbot (Module.supportDim_ne_bot_of_nontrivial R N):=by
 generalize dim:
   ((Module.supportDim R N).unbot (Module.supportDim_ne_bot_of_nontrivial R N)).toNat=r
 induction r using Nat.strong_induction_on generalizing N
 rename_i r ihr
 by_cases eq0:r=0
 · by_cases eqtop:(Module.supportDim R N).unbot (Module.supportDim_ne_bot_of_nontrivial R N)=⊤
   · simp [eqtop]
   · rw [← ENat.coe_toNat eqtop,dim]
     show _root_.ModuleCat.depth N M≥IsLocalRing.depth M-r
     simp only [eq0,ENat.toNat_eq_zero,WithBot.unbot_eq_iff,WithBot.coe_zero,eqtop,
       or_false] at dim
     have smul_lt:(maximalIdeal R)•(⊤:Submodule R M) < (⊤:Submodule R M):=
       Ne.lt_top' (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
         (IsLocalRing.maximalIdeal_le_jacobson (Module.annihilator R M)))
     simp [eq0,IsLocalRing.depth,Zai (maximalIdeal R) N M smul_lt
       <| support_of_supportDim_eq_zero R N dim]
 · have eqr (n:ℕ∞):n.toNat=r→n=r:=by
     let _:NeZero r:=⟨eq0⟩
     simp
   refine (IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime
     (motive:=fun L ↦ (∀(Lntr:Nontrivial L),
       (((Module.supportDim R L).unbot (Module.supportDim_ne_bot_of_nontrivial R L))).toNat=r→
       (_root_.ModuleCat.depth (ModuleCat.of R L) M≥IsLocalRing.depth M-
       (Module.supportDim R L).unbot (Module.supportDim_ne_bot_of_nontrivial R L)))) R Nfin)
       ?_ ?_ ?_ Nntr dim
   · intro L _ _ _ Ltr Lntr
     absurd Ltr
     exact (not_subsingleton_iff_nontrivial.mpr Lntr)
   · intro L _ _ _ p e Lntr dim_eq
     rw [eqr _ dim_eq]
     obtain ⟨x,hx⟩:((maximalIdeal R:Set R) \ (p.asIdeal:Set R)).Nonempty:=by
       rw [Set.diff_nonempty]
       by_contra sub
       have:=Ideal.IsMaximal.eq_of_le (maximalIdeal.isMaximal R) IsPrime.ne_top' sub
       have:Module.supportDim R (R⧸p.asIdeal)=0:=by
         let _:Field (R⧸maximalIdeal R):=Quotient.field (maximalIdeal R)
         rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator,← this,
           Ideal.annihilator_quotient,ringKrullDim_eq_zero_of_field]
       absurd eqr _ dim_eq
       simpa only [Module.supportDim_eq_of_equiv e,this,WithBot.unbot_zero,
         ← ENat.coe_zero,ENat.coe_inj,eq_comm] using eq0
     let S:=(ModuleCat.of R L).smulShortComplex x
     have reg':Function.Injective (x•(LinearMap.id (R:=R) (M:=L))):=by
       rw [← LinearMap.ker_eq_bot]
       ext l
       simp only [mem_ker,LinearMap.smul_apply,id_coe,id_eq,Submodule.mem_bot]
       refine ⟨fun h ↦ ?_,fun h ↦ smul_eq_zero_of_right x h⟩
       apply e.injective
       have:(Ideal.Quotient.mk p.asIdeal x)*e l=0:=by
         have:(Ideal.Quotient.mk p.asIdeal x)*e l=x•e l:=rfl
         rw [this,← map_smul,h,map_zero]
       rcases mul_eq_zero.mp this with xzero|zero
       · absurd xzero
         exact Ideal.Quotient.eq_zero_iff_mem.not.mpr (Set.notMem_of_mem_diff hx)
       · rw [zero,map_zero]
     have reg:IsSMulRegular (ModuleCat.of R L) x:=reg'
     have hS:=reg.smulShortComplex_shortExact
     apply le_sSup
     intro i hi
     have:Subsingleton (Ext (ModuleCat.of R (QuotSMulTop x L)) M (i+1)):=by
       have ntr:Nontrivial (QuotSMulTop x L):=Zep (Set.mem_of_mem_diff hx) L
       have dimlt':(Module.supportDim R (QuotSMulTop x L)).unbot
         (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L)) < r:=by
         have:(Module.supportDim R (QuotSMulTop x L))+1≤Module.supportDim R L:=by
           simp only [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
           rw [LinearEquiv.annihilator_eq e,Ideal.annihilator_quotient]
           have ple:p.asIdeal≤Module.annihilator R (QuotSMulTop x L):=by
             rw [← Ideal.annihilator_quotient (I:=p.asIdeal),← LinearEquiv.annihilator_eq e]
             exact LinearMap.annihilator_le_of_surjective (R:=R) _ (Submodule.mkQ_surjective _)
           let f:=Quotient.factor ple
           have mem_ann:x∈Module.annihilator R (QuotSMulTop x L):=by
             apply Module.mem_annihilator.mpr (fun l ↦ ?_)
             induction l using Submodule.Quotient.induction_on
             rename_i l
             simpa [← Submodule.Quotient.mk_smul] using
               Submodule.smul_mem_pointwise_smul l x ⊤ trivial
           have:Ideal.Quotient.mk p.asIdeal x∈nonZeroDivisors (R⧸p.asIdeal):=by
             simpa [Ideal.Quotient.eq_zero_iff_mem] using Set.notMem_of_mem_diff hx
           exact ringKrullDim_succ_le_of_surjective (Quotient.factor ple)
             (Quotient.factor_surjective ple) this
             (by simpa [Quotient.eq_zero_iff_mem] using mem_ann)
         have succle:(Module.supportDim R (QuotSMulTop x L)).unbot
           (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L))+1≤r:=by
           simpa [← eqr _ dim_eq,WithBot.le_unbot_iff] using this
         have:(Module.supportDim R (QuotSMulTop x L)).unbot
           (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L))≠⊤:=by
           by_contra h
           simp [h] at succle
         exact (ENat.add_one_le_iff this).mp succle
       have dimlt:((Module.supportDim R (QuotSMulTop x L)).unbot
         (Module.supportDim_ne_bot_of_nontrivial R (QuotSMulTop x L))).toNat < r:=by
         rw [← ENat.coe_lt_coe,ENat.coe_toNat (ne_top_of_lt dimlt')]
         exact dimlt'
       apply ZR
       refine lt_of_lt_of_le ?_ (ihr _ dimlt (ModuleCat.of R (QuotSMulTop x L)) rfl)
       rcases ENat.ne_top_iff_exists.mp (ne_top_of_lt dimlt') with ⟨m,hm⟩
       by_cases eqtop:IsLocalRing.depth M=⊤
       · simp only [Nat.cast_add,eqtop,← hm,ENat.top_sub_coe,ENat.add_lt_top,
           ENat.coe_lt_top,true_and]
       · rcases ENat.ne_top_iff_exists.mp eqtop with ⟨k,hk⟩
         have:(i+1:ℕ)≤IsLocalRing.depth M-r:=by
           simpa [ENat.add_one_le_iff (ENat.coe_ne_top i)] using hi
         apply lt_of_le_of_lt this
         have le:r≤k:=by
           simp only [← hk,← ENat.coe_sub,Nat.cast_lt] at hi
           omega
         simp only [← hk,← ENat.coe_sub,← hm,Nat.cast_lt]
         simp only [← hm,Nat.cast_lt] at dimlt'
         omega
     have zero:IsZero
       (AddCommGrpCat.of (Ext (ModuleCat.of R (QuotSMulTop x L)) M (i+1))):=
       @AddCommGrpCat.isZero_of_subsingleton _ this
     have epi':Function.Surjective
       ⇑(x•LinearMap.id (R:=R) (M:=(Ext (of R L) M i))):=by
       convert (AddCommGrpCat.epi_iff_surjective _).mp <| ShortComplex.Exact.epi_f
         (Ext.contravariant_sequence_exact₁' hS M i (i+1) (Nat.add_comm 1 i))
         (zero.eq_zero_of_tgt _)
       all_goals try rfl
       apply heq_of_eq
       ext a
       simp only [LinearMap.smul_apply,id_coe,id_eq,smulShortComplex_f_eq_smul_id,
         AddCommGrpCat.hom_ofHom,Ext.bilinearComp_apply_apply]
       nth_rw 1 [← Ext.mk₀_id_comp a,← Ext.smul_comp,← Ext.mk₀_smul]
       congr
     have range:LinearMap.range (x•LinearMap.id)=
       x•(⊤:Submodule R (Ext (of R L) M i)):=by
       ext y
       simp only [mem_range,LinearMap.smul_apply,id_coe,id_eq,Submodule.mem_smul_pointwise_iff_exists,
         Submodule.mem_top,true_and]
     by_contra ntr
     rw [not_subsingleton_iff_nontrivial] at ntr
     have mem:x∈(Module.annihilator R (Ext (of R L) M i)).jacobson:=
       IsLocalRing.maximalIdeal_le_jacobson _ (Set.mem_of_mem_diff hx)
     absurd Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator mem
     nth_rw 1 [← LinearMap.range_eq_top_of_surjective _ epi',← range]
   · intro L1 _ _ _ L2 _ _ _ L3 _ _ _ f g inj surj exac ih1' ih3' L2ntr dim_eq
     rw [eqr _ dim_eq]
     by_cases ntr:Nontrivial L1∧Nontrivial L3
     · let _:=ntr.1
       let _:=ntr.2
       have dimle1':((Module.supportDim R L1).unbot
         (Module.supportDim_ne_bot_of_nontrivial R L1))≤r:=by
         rw [← (eqr _ dim_eq),← WithBot.coe_le_coe,WithBot.coe_unbot,WithBot.coe_unbot]
         exact Module.supportDim_le_of_injective f inj
       have dimle3':((Module.supportDim R L3).unbot
         (Module.supportDim_ne_bot_of_nontrivial R L3))≤r:=by
         rw [← (eqr _ dim_eq),← WithBot.coe_le_coe,WithBot.coe_unbot,WithBot.coe_unbot]
         exact Module.supportDim_le_of_surjective g surj
       have ge1:_root_.ModuleCat.depth (of R L1) M≥IsLocalRing.depth M-((Module.supportDim R L1).unbot
         (Module.supportDim_ne_bot_of_nontrivial R L1)):=by
         rcases lt_or_eq_of_le (ENat.toNat_le_of_le_coe dimle1') with lt|eq
         · exact ihr _ lt (ModuleCat.of.{v} R L1) rfl
         · exact ih1' ntr.1 eq
       have ge3:_root_.ModuleCat.depth (of R L3) M≥IsLocalRing.depth M-((Module.supportDim R L3).unbot
         (Module.supportDim_ne_bot_of_nontrivial R L3)):=by
         rcases lt_or_eq_of_le (ENat.toNat_le_of_le_coe dimle3') with lt|eq
         · exact ihr _ lt (ModuleCat.of.{v} R L3) rfl
         · exact ih3' ntr.2 eq
       let S:ShortComplex (ModuleCat.{v} R):={
         X₁:=ModuleCat.of R L1
         X₂:=ModuleCat.of R L2
         X₃:=ModuleCat.of R L3
         f:=ModuleCat.ofHom f
         g:=ModuleCat.ofHom g
         zero:=by
           ext
           simp [Function.Exact.apply_apply_eq_zero exac]}
       have hS:S.ShortExact:={
         exact:=(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr exac
         mono_f:=(ModuleCat.mono_iff_injective S.f).mpr inj
         epi_g:=(ModuleCat.epi_iff_surjective S.g).mpr surj}
       exact ge_trans (Zv S hS M) (le_inf_iff.mpr
         ⟨le_trans (tsub_le_tsub_left dimle1' _) ge1,le_trans (tsub_le_tsub_left dimle3' _) ge3⟩)
     · have:Subsingleton L1∨Subsingleton L3:=by
         simpa [← not_nontrivial_iff_subsingleton] using Classical.not_and_iff_not_or_not.mp ntr
       rcases this with sub1|sub3
       · have:Function.Injective g:=by
           rw [← ker_eq_bot,exact_iff.mp exac,range_eq_bot,Subsingleton.eq_zero f]
         let eg:L2 ≃ₗ[R] L3:=LinearEquiv.ofBijective g ⟨this,surj⟩
         let L3ntr:Nontrivial L3:=Function.Injective.nontrivial this
         have dimeq3:(((Module.supportDim R L3).unbot
           (Module.supportDim_ne_bot_of_nontrivial R L3))).toNat=r:=by
           rw [← dim_eq]
           congr 2
           exact (Module.supportDim_eq_of_equiv eg).symm
         rw [Zcg M eg.toModuleIso,← eqr _ dimeq3]
         exact ih3' L3ntr dimeq3
       · have:Function.Surjective f:=by
           rw [← range_eq_top,← exact_iff.mp exac,ker_eq_top,Subsingleton.eq_zero g]
         let ef:L1 ≃ₗ[R] L2:=LinearEquiv.ofBijective f ⟨inj,this⟩
         let L1ntr:Nontrivial L1:=Function.Surjective.nontrivial this
         have dimeq1:(((Module.supportDim R L1).unbot
           (Module.supportDim_ne_bot_of_nontrivial R L1))).toNat=r:=by
           rw [← dim_eq]
           congr 2
           exact Module.supportDim_eq_of_equiv ef
         rw [← Zcg M ef.toModuleIso,← eqr _ dimeq1]
         exact ih1' L1ntr dimeq1
lemma ZW {P:Ideal R} (prime:P.IsPrime):
   ringKrullDim (R⧸P)≠⊥:=
 ne_bot_of_le_ne_bot WithBot.zero_ne_bot
   (@ringKrullDim_nonneg_of_nontrivial _ _ (Quotient.nontrivial_iff.mpr prime.ne_top'))
theorem ZB [IsNoetherianRing R] [IsLocalRing R]
   [Small.{v} R] (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M] (P:Ideal R)
   (ass:P∈associatedPrimes R M):IsLocalRing.depth M≤(ringKrullDim (R⧸P)).unbot
     (ZW ass.1):=by
 let _:=Quotient.nontrivial_iff.mpr ass.1.ne_top'
 let _:Module.Finite R (Shrink.{v} (R⧸P)):=
   Module.Finite.equiv (Shrink.linearEquiv R (R⧸P)).symm
 let _:Nontrivial (Shrink.{v} (R⧸P)):=
   (Shrink.linearEquiv R (R⧸P)).nontrivial
 have dep0:_root_.ModuleCat.depth (of R (Shrink.{v} (R⧸P))) M=0:=by
   rw [ZE,
     (LinearEquiv.congrLeft M R (Shrink.linearEquiv R (R⧸P))).nontrivial_congr]
   rcases ((isAssociatedPrime_iff_exists_injective_linearMap P M).mp
     (AssociatedPrimes.mem_iff.mp ass)).2 with ⟨f,hf⟩
   exact nontrivial_of_ne f 0 (ne_zero_of_injective hf)
 have:=Zbe M (ModuleCat.of R (Shrink.{v} (R⧸P)))
 simp only [dep0,ge_iff_le,nonpos_iff_eq_zero,tsub_eq_zero_iff_le] at this
 rw [WithBot.le_unbot_iff] at this ⊢
 rw [Module.supportDim_eq_of_equiv (Shrink.linearEquiv R (R⧸P)),
   Module.supportDim_quotient_eq_ringKrullDim] at this
 exact this
theorem ZgS [IsNoetherianRing R] [IsLocalRing R] [Small.{v,u} R]
   (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]:
   IsLocalRing.depth M≤Module.supportDim R M:=by
 rcases associatedPrimes.nonempty R M with ⟨p,hp⟩
 have:=ZB M p hp
 rw [← WithBot.coe_le_coe,WithBot.coe_unbot] at this
 rw [Module.supportDim_eq_ringKrullDim_quotient_annihilator]
 exact this.trans (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
   (le_of_eq_of_le Submodule.annihilator_top.symm hp.annihilator_le)))
theorem ZeG [IsNoetherianRing R] [IsLocalRing R] [Small.{v,u} R]
   (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]:
   IsLocalRing.depth M≤ringKrullDim R:=
 (ZgS M).trans (Module.supportDim_le_ringKrullDim R M)
theorem depth_ne_top [IsNoetherianRing R] [IsLocalRing R] [Small.{v,u} R]
   (M:ModuleCat.{v} R) [Module.Finite R M] [Nontrivial M]:
   IsLocalRing.depth M≠⊤:=by
 have:=lt_of_le_of_lt (ZeG M) ringKrullDim_lt_top
 simp only [← WithBot.coe_top,WithBot.coe_lt_coe] at this
 exact this.ne_top
end Zkg
section Zkh
universe v' v u' u
variable {R:Type u} [CommRing R]
open RingTheory.Sequence IsLocalRing ModuleCat
class ModuleCat.D5MC [IsLocalRing R] [Small.{v} R] (M:ModuleCat.{v} R):Prop where
 depth_eq_dim:Subsingleton M∨Module.supportDim R M=IsLocalRing.depth M
lemma ModuleCat.isCohenMacaulay_iff [IsLocalRing R] [Small.{v} R] (M:ModuleCat.{v} R):
   M.D5MC↔Subsingleton M∨Module.supportDim R M=IsLocalRing.depth M:=
 ⟨fun ⟨h⟩ ↦ h,fun h ↦ ⟨h⟩⟩
lemma ModuleCat.depth_eq_supportDim_of_cohenMacaulay [IsLocalRing R] [Small.{v} R]
   (M:ModuleCat.{v} R) [cm:M.D5MC] [ntr:Nontrivial M]:
   Module.supportDim R M=IsLocalRing.depth M:=by
 have:¬ Subsingleton M:=not_subsingleton_iff_nontrivial.mpr ntr
 have:=M.isCohenMacaulay_iff.mp cm
 tauto
lemma ModuleCat.depth_eq_supportDim_unbot_of_cohenMacaulay [IsLocalRing R] [Small.{v} R]
   (M:ModuleCat.{v} R) [cm:M.D5MC] [ntr:Nontrivial M]:
   (Module.supportDim R M).unbot
   (Module.supportDim_ne_bot_of_nontrivial R M)=IsLocalRing.depth M:=by
 simp [M.depth_eq_supportDim_of_cohenMacaulay]
section IsLocalization
variable [IsLocalRing R] [IsNoetherianRing R] (p:Ideal R) [Small.{v} R]
lemma Zf (M:ModuleCat.{v} R)
   [M.D5MC] [Module.Finite R M] [Nontrivial M]
   (mem:p∈associatedPrimes R M):
   IsLocalRing.depth M=(ringKrullDim (R⧸p)).unbot
   (ZW mem.1):=by
 apply le_antisymm (ZB M p mem)
 rw [← M.depth_eq_supportDim_unbot_of_cohenMacaulay]
 rw [← WithBot.coe_le_coe,WithBot.coe_unbot,WithBot.coe_unbot,
   Module.supportDim_eq_ringKrullDim_quotient_annihilator]
 exact ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective
   (le_of_eq_of_le Submodule.annihilator_top.symm (AssociatedPrimes.mem_iff.mp mem).annihilator_le))
lemma Zs (M:ModuleCat.{v} R)
   [M.D5MC] [Module.Finite R M] [Nontrivial M]
   (mem:p∈associatedPrimes R M):p∈(Module.annihilator R M).minimalPrimes:=by
 have eq:=Eq.trans M.depth_eq_supportDim_unbot_of_cohenMacaulay
   (Zf p M mem)
 rw [← WithBot.coe_inj,WithBot.coe_unbot,WithBot.coe_unbot,ringKrullDim_quotient,
   Module.supportDim_eq_ringKrullDim_quotient_annihilator,ringKrullDim_quotient] at eq
 have:p.IsPrime:=mem.1
 have ann_le:Module.annihilator R M≤p:=(le_of_eq_of_le Submodule.annihilator_top.symm
   (AssociatedPrimes.mem_iff.mp mem).annihilator_le)
 rcases Ideal.exists_minimalPrimes_le ann_le with ⟨p',hp',le⟩
 rcases lt_or_eq_of_le le with lt|eq
 · classical
   let f:WithBot (PrimeSpectrum.zeroLocus (p:Set R))→
       (PrimeSpectrum.zeroLocus ((Module.annihilator R M):Set R)):=fun I ↦ by
       by_cases eqbot:I=⊥
       · exact ⟨⟨p',hp'.1.1⟩,hp'.1.2⟩
       · exact ⟨(I.unbot eqbot).1,PrimeSpectrum.zeroLocus_anti_mono ann_le (I.unbot eqbot).2⟩
   have f_mono:StrictMono f:=by
     intro a b alt
     by_cases eqbot:a=⊥
     · simp only [eqbot,↓reduceDIte,alt.ne_bot,Subtype.mk_lt_mk,f]
       apply lt_of_lt_of_le lt (b.unbot alt.ne_bot).2
     · simp only [eqbot,↓reduceDIte,alt.ne_bot,Subtype.mk_lt_mk,Subtype.coe_lt_coe,f]
       rw [← WithBot.coe_lt_coe,WithBot.coe_unbot,WithBot.coe_unbot]
       exact alt
   have dim_le:=Order.krullDim_le_of_strictMono f f_mono
   have:Nonempty (PrimeSpectrum.zeroLocus (p:Set R)):=Nonempty.intro ⟨⟨p,mem.1⟩,le_refl p⟩
   rw [Order.krullDim_withBot,eq,← ringKrullDim_quotient] at dim_le
   have nebot:ringKrullDim (R⧸p)≠⊥:=ZW mem.1
   have netop:(ringKrullDim (R⧸p)).unbot nebot≠⊤:=by
     have:FiniteRingKrullDim R:=inferInstance
     have:ringKrullDim (R⧸p)≠⊤:=
       ne_top_of_le_ne_top ringKrullDim_ne_top
        (ringKrullDim_le_of_surjective (Ideal.Quotient.mk p) (Ideal.Quotient.mk_surjective))
     simpa [← WithBot.coe_inj.not]
   rcases ENat.ne_top_iff_exists.mp netop with ⟨m,hm⟩
   have:(ringKrullDim (R⧸p)).unbot nebot+1≤(ringKrullDim (R⧸p)).unbot nebot:=by
     rw [← WithBot.coe_le_coe]
     simpa using dim_le
   absurd this
   rw [← hm,not_le,← ENat.coe_one,← ENat.coe_add,ENat.coe_lt_coe]
   exact lt_add_one m
 · simpa [← eq] using hp'
lemma Zm (M:ModuleCat.{v} R)
   [M.D5MC] [Module.Finite R M] [Nontrivial M]:
   associatedPrimes R M=(Module.annihilator R M).minimalPrimes:=
 le_antisymm (fun p hp ↦ Zs p M hp)
   (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M)
lemma Zo (M:ModuleCat.{v} R) [Module.Finite R M]
   (r:R) (reg:IsSMulRegular M r) (mem:r∈maximalIdeal R):
    M.D5MC↔(ModuleCat.of R (QuotSMulTop r M)).D5MC:=by
 simp only [ModuleCat.isCohenMacaulay_iff]
 by_cases ntr:Subsingleton M
 · have:Subsingleton (QuotSMulTop r M):=Function.Surjective.subsingleton
     (Submodule.mkQ_surjective _)
   simp [ntr,this]
 · have ntr1:Nontrivial M:=not_subsingleton_iff_nontrivial.mp ntr
   have ntr2:Nontrivial (QuotSMulTop r M):=Zep mem M
   simp only [not_subsingleton_iff_nontrivial.mpr ntr2,false_or,ntr]
   rw [← Module.supportDim_quotSMulTop_succ_eq_supportDim reg mem,
     ← IsLocalRing.depth_quotSMulTop_succ_eq_moduleDepth M r reg mem,WithBot.coe_add]
   exact ENat.WithBot.add_natCast_cancel (c:=1)
lemma Zi
   (M:ModuleCat.{v} R) [Module.Finite R M] (rs:List R) (reg:IsRegular M rs):
   M.D5MC↔
   (ModuleCat.of R (M⧸Ideal.ofList rs•(⊤:Submodule R M))).D5MC:=by
 have ntr2:Nontrivial (M⧸Ideal.ofList rs•(⊤:Submodule R M)):=
   (IsRegular.quot_ofList_smul_nontrivial reg ⊤)
 have ntr1:Nontrivial M:=Function.Surjective.nontrivial (Submodule.mkQ_surjective
   (Ideal.ofList rs•(⊤:Submodule R M)))
 simp only [isCohenMacaulay_iff,← not_nontrivial_iff_subsingleton,ntr1,not_true_eq_false,
   false_or,ntr2]
 rw [← Module.supportDim_add_length_eq_supportDim_of_isRegular rs reg,
   ← Zj M rs reg,WithBot.coe_add]
 exact ENat.WithBot.add_natCast_cancel (c:=rs.length)
variable [p.IsPrime] {Rₚ:Type u'} [CommRing Rₚ] [Algebra R Rₚ] [IsLocalization.AtPrime Rₚ p]
abbrev ZM {R A:Type*} [CommRing R] [CommRing A] [Algebra R A]
   {M N:Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module A N]
   [IsScalarTower R A N] (f:M→ₗ[R] N):M→ₛₗ[algebraMap R A] N where
 __:=f
 map_smul' m r:=by simp
abbrev ZL {R A:Type*} [CommRing R] [CommRing A] [Algebra R A]
   {M N:Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [Module A N]
   [IsScalarTower R A N] (f:M→ₛₗ[algebraMap R A] N):M→ₗ[R] N where
 __:=f
 map_smul' m r:=by simp
variable (Rₚ) in
abbrev Zaa (x:R) (M:Type*) [AddCommGroup M] [Module R M]
   (Mₚ:Type*) [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ]
   (f:M→ₗ[R] Mₚ):
   QuotSMulTop x M→ₗ[R] QuotSMulTop ((algebraMap R Rₚ) x) Mₚ:=
 ZL (Submodule.mapQ _ _
   (ZM f)
   (fun m hm ↦ by
     rw [← Submodule.ideal_span_singleton_smul] at hm
     simp only [Submodule.mem_comap,LinearMap.coe_mk,LinearMap.coe_toAddHom]
     refine Submodule.smul_induction_on hm (fun r hr m hm ↦ ?_)
       (fun m1 m2 hm1 hm2 ↦ by simpa using Submodule.add_mem _ hm1 hm2)
     rcases Ideal.mem_span_singleton'.mp hr with ⟨r',hr'⟩
     simpa only [← hr',map_smul,mul_comm r' x,← smul_smul,
       algebra_compatible_smul Rₚ x (r'•f m)]
       using Submodule.smul_mem_pointwise_smul (r'•f m) ((algebraMap R Rₚ) x) ⊤ hm))
variable (Rₚ) in
omit [IsLocalRing R] [IsNoetherianRing R] [Small.{v,u} R] in
lemma Zk (x:R)
   (M:Type*) [AddCommGroup M] [Module R M] (Mₚ:Type*) [AddCommGroup Mₚ] [Module R Mₚ]
   [Module Rₚ Mₚ] [IsScalarTower R Rₚ Mₚ] (f:M→ₗ[R] Mₚ) [IsLocalizedModule.AtPrime p f]:
   IsLocalizedModule.AtPrime p (Zaa Rₚ x M Mₚ f) where
 map_units r:=by
   let alg:=(Algebra.algHom R Rₚ (Module.End Rₚ (QuotSMulTop ((algebraMap R Rₚ) x) Mₚ)))
   rcases isUnit_iff_exists.mp (IsUnit.algebraMap_of_algebraMap (r:=r.1) alg.toLinearMap
     (map_one alg) (IsLocalization.map_units Rₚ r)) with ⟨s,hs1,hs2⟩
   exact isUnit_iff_exists.mpr ⟨LinearMap.restrictScalars R s,
     ⟨LinearMap.ext (fun x ↦ by simpa using DFunLike.congr hs1 (Eq.refl x)),
       LinearMap.ext (fun x ↦ by simpa using DFunLike.congr hs2 (Eq.refl x))⟩⟩
 surj y:=by
   induction y using Submodule.Quotient.induction_on
   rename_i y
   rcases IsLocalizedModule.surj (S:=p.primeCompl) (f:=f) y with ⟨z,hz⟩
   use (Submodule.Quotient.mk z.1,z.2)
   simp [← hz]
 exists_of_eq {y1 y2} h:=by
   induction y1 using Submodule.Quotient.induction_on
   induction y2 using Submodule.Quotient.induction_on
   rename_i y1 y2
   simp only [LinearMap.coe_mk,LinearMap.coe_toAddHom,Submodule.mapQ_apply] at h
   have h:=(Submodule.Quotient.mk_eq_zero _).mp (sub_eq_zero_of_eq h)
   rcases (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h with ⟨m,_,hm⟩
   rcases IsLocalizedModule.surj p.primeCompl f m with ⟨⟨z,s⟩,hz⟩
   have eq:f (s•(y1-y2))=f (x•z):=by simp [← hm,← hz,smul_comm s x m]
   rcases IsLocalizedModule.exists_of_eq (S:=p.primeCompl) eq with ⟨c,hc⟩
   use c*s
   apply sub_eq_zero.mp
   have hxz:(Submodule.Quotient.mk (x•z):QuotSMulTop x M)=0:=
     (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul z x ⊤ Submodule.mem_top)
   have h:(0:QuotSMulTop x M)=Submodule.Quotient.mk (c•s•(y1-y2)):=by
     rw [hc,Submodule.Quotient.mk_smul,hxz,smul_zero]
   simp [h,smul_sub,mul_smul]
variable [Small.{v'} Rₚ] [IsNoetherianRing Rₚ]
 (M:ModuleCat.{v} R) (Mₚ:ModuleCat.{v'} Rₚ) [Module R Mₚ] [IsScalarTower R Rₚ Mₚ]
 (f:M→ₗ[R] Mₚ) [IsLocalizedModule.AtPrime p f]
include p f
lemma Zq [IsLocalRing Rₚ] [Module.Finite R M]
   [ntr:Nontrivial Mₚ]:p.depth M≤IsLocalRing.depth Mₚ:=by
 have:Module.Finite Rₚ Mₚ:=Module.Finite.of_isLocalizedModule p.primeCompl f
 have:Nontrivial M:=by
   by_contra h
   absurd not_subsingleton_iff_nontrivial.mpr ntr
   rw [IsLocalizedModule.subsingleton_iff_ker_eq_top p.primeCompl f]
   have:=(Submodule.subsingleton_iff R).mpr (not_nontrivial_iff_subsingleton.mp h)
   apply Subsingleton.elim
 simp only [IsLocalRing.depth_eq_sSup_length_regular,Ideal.depth]
 have:Module.Finite R (Shrink.{v,u} (R⧸p)):=
   Module.Finite.equiv (Shrink.linearEquiv R (R⧸p)).symm
 have smul_lt:p•(⊤:Submodule R M) < ⊤:=
   Ne.lt_top' (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
     ((IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top')).trans
     (IsLocalRing.maximalIdeal_le_jacobson _)))
 have h_supp:Module.support R (of R (Shrink.{v,u} (R⧸p)))=PrimeSpectrum.zeroLocus p:=by
   rw [(Shrink.linearEquiv R (R⧸p)).support_eq,Module.support_eq_zeroLocus,
     Ideal.annihilator_quotient]
 rw [ZT p _ _ smul_lt h_supp]
 apply sSup_le (fun n hn ↦ le_sSup ?_)
 rcases hn with ⟨rs,reg,mem,len⟩
 refine ⟨rs.map (algebraMap R Rₚ),reg.isRegular_of_isLocalizedModule_of_mem Rₚ p f mem,
   fun _ hr ↦ ?_,by simpa using len⟩
 rcases List.mem_map.mp hr with ⟨r,hr,eq⟩
 simpa only [← eq,IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p] using mem r hr
omit [Small.{v',u'} Rₚ] in
lemma Zg
   [Module.Finite R M] [M.D5MC] [ntr:Nontrivial Mₚ]:
   Module.supportDim Rₚ Mₚ=p.depth M:=by
 have:IsLocalRing Rₚ:=IsLocalization.AtPrime.isLocalRing Rₚ p
 have:Module.Finite Rₚ Mₚ:=Module.Finite.of_isLocalizedModule p.primeCompl f
 have:Nontrivial M:=by
   by_contra h
   absurd not_subsingleton_iff_nontrivial.mpr ntr
   rw [IsLocalizedModule.subsingleton_iff_ker_eq_top p.primeCompl f]
   have:=(Submodule.subsingleton_iff R).mpr (not_nontrivial_iff_subsingleton.mp h)
   apply Subsingleton.elim
 have:p.depth M≠⊤:=
   ne_top_of_le_ne_top (depth_ne_top M) (ideal_depth_le_depth p Ideal.IsPrime.ne_top' M)
 rcases ENat.ne_top_iff_exists.mp this with ⟨n,hn⟩
 induction n generalizing M Mₚ
 · simp only [← hn,CharP.cast_eq_zero,WithBot.coe_zero]
   have min:p∈(Module.annihilator R M).minimalPrimes:=by
     simp only [CharP.cast_eq_zero,Ideal.depth] at hn
     rw [Eq.comm,ZE,
       ((Shrink.linearEquiv R (R⧸p)).congrLeft M R).nontrivial_congr] at hn
     obtain ⟨g,hg⟩:∃g:R⧸p→ₗ[R] M,g≠0:=exists_ne 0
     have:g 1≠0:=by
       by_contra eq0
       absurd hg
       apply LinearMap.ext (fun r ↦ ?_)
       induction r using Submodule.Quotient.induction_on
       rename_i r
       nth_rw 1 [← mul_one r,← smul_eq_mul,Submodule.Quotient.mk_smul,map_smul]
       simp [eq0]
     have le:p≤LinearMap.ker (LinearMap.toSpanSingleton R M (g 1)):=by
       intro r hr
       rw [LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,← map_smul,
         ← map_one (Ideal.Quotient.mk p),← Ideal.Quotient.mk_eq_mk,← Submodule.Quotient.mk_smul]
       simp [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
     rcases exists_le_isAssociatedPrime_of_isNoetherianRing R (g 1) this with ⟨p',ass,hp'⟩
     let P:PrimeSpectrum R:=⟨p,‹_›⟩
     have ntr:Nontrivial (LocalizedModule P.asIdeal.primeCompl M):=
       (IsLocalizedModule.linearEquiv p.primeCompl
         (LocalizedModule.mkLinearMap p.primeCompl M) f).nontrivial
     have mem_supp:=Module.mem_support_iff.mpr ntr
     simp only [Module.support_eq_zeroLocus,PrimeSpectrum.mem_zeroLocus,
       SetLike.coe_subset_coe,P] at mem_supp
     have min:=Zs p' M ass
     convert min
     simp only [Ideal.minimalPrimes,Set.mem_setOf_eq] at min
     have hk:LinearMap.ker (LinearMap.toSpanSingleton R M (g 1))≤(⊥:Submodule R M).colon {g 1}:=
       fun r hr => Submodule.mem_colon.mpr fun y hy => by
         rw [Set.mem_singleton_iff.mp hy]; exact hr
     exact min.eq_of_le ⟨‹_›,mem_supp⟩ (le.trans (hk.trans hp'))
   have:Module.support Rₚ Mₚ={closedPoint Rₚ}:=by
     apply le_antisymm
     · intro I hI
       simp only [Module.support_eq_zeroLocus,PrimeSpectrum.mem_zeroLocus,
         SetLike.coe_subset_coe] at hI
       have le:(Module.annihilator R M).map (algebraMap R Rₚ)≤Module.annihilator Rₚ Mₚ:=by
         apply Ideal.map_le_iff_le_comap.mpr (fun r hr ↦ ?_)
         simp only [Ideal.mem_comap,Module.mem_annihilator,algebraMap_smul]
         intro m
         rcases (IsLocalizedModule.mk'_surjective p.primeCompl f) m with ⟨⟨l,s⟩,h⟩
         simp [← h,Function.uncurry_apply_pair,← IsLocalizedModule.mk'_smul,
           Module.mem_annihilator.mp hr l]
       have:maximalIdeal Rₚ∈
         ((Module.annihilator R M).map (algebraMap R Rₚ)).minimalPrimes:=by
         simpa [IsLocalization.minimalPrimes_map p.primeCompl,
           IsLocalization.AtPrime.comap_maximalIdeal Rₚ p] using min
       simp only [Ideal.minimalPrimes,Set.mem_setOf_eq] at this
       exact PrimeSpectrum.ext (this.eq_of_le ⟨I.2,le.trans hI⟩ (le_maximalIdeal_of_isPrime I.1))
     · simpa using IsLocalRing.closedPoint_mem_support Rₚ Mₚ
   have:Unique (Module.support Rₚ Mₚ):=by simpa [this] using Set.uniqueSingleton _
   exact Order.krullDim_eq_zero_of_unique
 · rename_i n ih _ _ _ _ _ _ _
   have:Subsingleton ((ModuleCat.of R (Shrink.{v} (R⧸p)))→ₗ[R] M):=by
     by_contra ntr
     rw [not_subsingleton_iff_nontrivial,← ZE] at ntr
     simp [Ideal.depth,ntr] at hn
   rcases IsSMulRegular.subsingleton_linearMap_iff.mp
     (((Shrink.linearEquiv R (R⧸p)).congrLeft M R).symm.subsingleton) with ⟨a,mem,reg⟩
   rw [Ideal.annihilator_quotient] at mem
   let M':=ModuleCat.of R (QuotSMulTop a M)
   have:Nontrivial M':=Zep (le_maximalIdeal_of_isPrime p mem) M
   have:M'.D5MC:=(Zo M a reg
     (le_maximalIdeal_of_isPrime p mem)).mp ‹_›
   have netop':p.depth M'≠⊤:=
     ne_top_of_le_ne_top (depth_ne_top M') (ideal_depth_le_depth p Ideal.IsPrime.ne_top' M')
   have depth_eq:p.depth M'=n:=by
     simp only [Nat.cast_add,← p.depth_quotSMulTop_succ_eq_moduleDepth M a reg mem] at hn
     exact (WithTop.add_right_inj (ENat.coe_ne_top 1)).mp hn.symm
   let M'ₚ:=ModuleCat.of Rₚ (QuotSMulTop ((algebraMap R Rₚ) a) Mₚ)
   have map_mem:(algebraMap R Rₚ) a∈maximalIdeal Rₚ:=
     ((IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p a _).mpr mem)
   have:Nontrivial M'ₚ:=Zep map_mem Mₚ
   have eq_succ:Module.supportDim Rₚ M'ₚ+1=Module.supportDim Rₚ Mₚ:=
     Module.supportDim_quotSMulTop_succ_eq_supportDim
       (reg.of_isLocalizedModule Rₚ p.primeCompl f) map_mem
   have:=Zk p Rₚ a M Mₚ f
   simp [← eq_succ,← hn,depth_eq,ih M' M'ₚ (Zaa Rₚ a M Mₚ f)
     inferInstance ‹_› netop' depth_eq.symm]
lemma Zh [IsLocalRing Rₚ] [Module.Finite R M]
   [M.D5MC]:Mₚ.D5MC:=by
 have:Module.Finite Rₚ Mₚ:=Module.Finite.of_isLocalizedModule p.primeCompl f
 simp only [ModuleCat.isCohenMacaulay_iff]
 by_cases ntr:Subsingleton Mₚ
 · simp [ntr]
 · simp only [ntr,false_or]
   have ntr2:Nontrivial Mₚ:=not_subsingleton_iff_nontrivial.mp ntr
   apply le_antisymm _ (ZgS Mₚ)
   rw [Zg p M Mₚ f]
   exact WithBot.coe_le_coe.mpr (Zq p M Mₚ f)
end IsLocalization
variable (R)
class D5LC:Prop extends IsLocalRing R where
 depth_eq_dim:ringKrullDim R=IsLocalRing.depth (ModuleCat.of R R)
lemma ZaY [IsLocalRing R]:D5LC R↔
   ringKrullDim R=IsLocalRing.depth (ModuleCat.of R R):=
 ⟨fun ⟨h⟩ ↦ h,fun h ↦ ⟨h⟩⟩
lemma Zn [IsLocalRing R] [IsNoetherianRing R]
   (le:ringKrullDim R≤IsLocalRing.depth (ModuleCat.of R R)):D5LC R:=
 (ZaY _).mpr (le_antisymm le (ZeG _))
lemma ZD {R R':Type*} [CommRing R] [CommRing R']
   [IsNoetherianRing R] (e:R ≃+*R') [CM:D5LC R]:
   D5LC R':=by
 have:=e.isLocalRing
 have:IsNoetherianRing R':=isNoetherianRing_of_ringEquiv R e
 simp only [ZaY] at CM ⊢
 rw [← ringKrullDim_eq_of_ringEquiv e,← IsLocalRing.depth_eq_of_ringEquiv e,CM]
lemma ZaZ [IsLocalRing R]:
   D5LC R↔(ModuleCat.of R R).D5MC:=by
 simp [ZaY,isCohenMacaulay_iff,
   not_subsingleton_iff_nontrivial.mpr inferInstance,Module.supportDim_self_eq_ringKrullDim]
instance [D5LC R]:(ModuleCat.of R R).D5MC:=
 (ZaZ R).mp ‹_›
lemma Zx [D5LC R] [IsNoetherianRing R]:
   associatedPrimes R R=minimalPrimes R:=by
 have:Module.annihilator R R=⊥:=Module.annihilator_eq_bot.mpr inferInstance
 simp [Zm (ModuleCat.of R R),this,minimalPrimes]
class ZgF:Prop where
 CM_localize:∀p:Ideal R,∀(_:p.IsPrime),D5LC (Localization.AtPrime p)
lemma Zdk:ZgF R↔
   ∀p:Ideal R,∀(_:p.IsPrime),D5LC (Localization.AtPrime p):=
 ⟨fun ⟨h⟩ ↦ h,fun h ↦ ⟨h⟩⟩
lemma Zdl [IsNoetherianRing R]:ZgF R↔
   ∀m:Ideal R,∀(_:m.IsMaximal),D5LC (Localization.AtPrime m):=by
 refine ⟨fun ⟨h⟩ ↦ fun m hm ↦ h m (Ideal.IsMaximal.isPrime hm),fun h ↦ ⟨fun p hp ↦ ?_⟩⟩
 rcases Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top hp) with ⟨m,hm,le⟩
 have:=(ZaZ _).mp (h m hm)
 let Rₘ:=Localization.AtPrime m
 let Rₚ:=Localization.AtPrime p
 have disj:=(Set.disjoint_compl_left_iff_subset.mpr le)
 have:(p.map (algebraMap R Rₘ)).IsPrime:=
   IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Rₘ p hp disj
 have le':m.primeCompl≤p.primeCompl:=by simpa [Ideal.primeCompl] using le
 let:Algebra Rₘ Rₚ:=IsLocalization.localizationAlgebraOfSubmonoidLe Rₘ Rₚ _ _ le'
 have:=IsLocalization.localization_isScalarTower_of_submonoid_le Rₘ Rₚ _ _ le'
 have:IsLocalization.AtPrime (Localization.AtPrime (Ideal.map (algebraMap R Rₘ) p)) p:=by
   convert IsLocalization.isLocalization_atPrime_localization_atPrime m.primeCompl
     (p.map (algebraMap R Rₘ))
   exact (IsLocalization.under_map_of_isPrime_disjoint m.primeCompl Rₘ hp disj).symm
 let e':=(IsLocalization.algEquiv p.primeCompl Rₚ
     (Localization.AtPrime (Ideal.map (algebraMap R Rₘ) p)))
 let e:Rₚ ≃ₐ[Rₘ] Localization.AtPrime (Ideal.map (algebraMap R Rₘ) p):=
   AlgEquiv.ofLinearEquiv (LinearEquiv.extendScalarsOfIsLocalization m.primeCompl Rₘ e')
     (map_one e') (map_mul e')
 have:IsLocalization.AtPrime Rₚ (Ideal.map (algebraMap R Rₘ) p):=
   IsLocalization.isLocalization_of_algEquiv (Ideal.map (algebraMap R Rₘ) p).primeCompl e.symm
 exact (ZaZ _).mpr
   (Zh (p.map (algebraMap R Rₘ))
   (ModuleCat.of Rₘ Rₘ) (ModuleCat.of Rₚ Rₚ) (Algebra.linearMap Rₘ Rₚ))
lemma Zac {R R':Type*} [CommRing R] [CommRing R']
   [IsNoetherianRing R] (e:R ≃+*R') [CM:ZgF R]:
   ZgF R':=by
 apply (Zdk R').mpr (fun p' hp' ↦ ?_)
 let p:=p'.comap e
 have:Submonoid.map e.toMonoidHom p.primeCompl=p'.primeCompl:=by
   ext x
   have : (∃ y, e y ∉ p' ∧ e y = x) ↔ x ∉ p' := ⟨fun ⟨y, hy, eq⟩ ↦ by simpa [← eq],
     fun h ↦ ⟨e.symm x,by simpa,RingEquiv.apply_symm_apply e x⟩⟩
   simpa only [Ideal.primeCompl,p]
 let _:=(Zdk R).mp ‹_› p (Ideal.comap_isPrime e p')
 exact ZD
   (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime p) (Localization.AtPrime p') e this)
lemma ZgF.of_isCohenMacaulayLocalRing [D5LC R]
   [IsNoetherianRing R]:ZgF R:=by
 apply (Zdl R).mpr (fun m hm ↦ ?_)
 let _:=IsLocalization.of_le_isUnit (S:=m.primeCompl) (fun x hx ↦ by simpa [eq_maximalIdeal hm,IsUnit.mem_submonoid_iff] using hx)
 let e:=(IsLocalization.algEquiv m.primeCompl R (Localization.AtPrime m)).toRingEquiv
 exact ZD e
open Ideal
open Pointwise in
lemma Ze [IsLocalRing R]
   [IsNoetherianRing R] (x:R) (reg:IsSMulRegular R x) (mem:x∈maximalIdeal R):
   D5LC R↔D5LC (R⧸x•(⊤:Ideal R)):=by
 have:IsLocalRing (R⧸x•(⊤:Ideal R)):=
   have:Nontrivial (R⧸x•(⊤:Ideal R)):=
     Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
   have:IsLocalHom (Ideal.Quotient.mk (x•(⊤:Ideal R))):=
     IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
   IsLocalRing.of_surjective (Ideal.Quotient.mk (x•(⊤:Ideal R))) Ideal.Quotient.mk_surjective
 have:ringKrullDim R=ringKrullDim (R⧸x•(⊤:Ideal R))+1:=by
   rw [← Module.supportDim_quotient_eq_ringKrullDim,← Module.supportDim_self_eq_ringKrullDim]
   exact (Module.supportDim_quotSMulTop_succ_eq_supportDim reg mem).symm
 simp only [ZaY,this,← depth_quotient_regular_succ_eq_depth x reg mem,
   WithBot.coe_add,WithBot.coe_one]
 exact ENat.WithBot.add_natCast_cancel (c:=1)
end Zkh
section Zki
universe u
variable {R:Type u} [CommRing R] [IsNoetherianRing R]
open RingTheory.Sequence IsLocalRing Ideal
omit [IsNoetherianRing R] in
lemma Ideal.ofList_spanFinrank_le_length (rs:List R):
 Submodule.spanFinrank (ofList rs)≤rs.length:=by
 classical
 simp only [Ideal.ofList,← List.coe_toFinset]
 apply le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet rs.toFinset))
 rw [Set.ncard_coe_finset]
 apply List.toFinset_card_le
lemma Ideal.ofList_height_le_length (rs:List R) (h:Ideal.ofList rs≠⊤):
   (Ideal.ofList rs).height≤rs.length:=by
 apply le_trans (Ideal.height_le_spanFinrank _ h)
 exact (Nat.cast_le.mpr (ofList_spanFinrank_le_length rs))
lemma IsLocalRing.Ideal.ofList_height_le_length' [IsLocalRing R] (rs:List R)
   (mem:∀r∈rs,r∈maximalIdeal R):(Ideal.ofList rs).height≤rs.length:=
 Ideal.ofList_height_le_length rs (lt_of_le_of_lt (span_le.mpr mem) IsPrime.ne_top'.lt_top).ne_top
lemma Ideal.ofList_height_eq_length_of_isWeaklyRegular (rs:List R) (reg:IsWeaklyRegular R rs)
   (h:Ideal.ofList rs≠⊤):(Ideal.ofList rs).height=rs.length:=by
 apply le_antisymm (Ideal.ofList_height_le_length rs h)
 generalize len:rs.length=n
 induction n generalizing rs
 · simp
 · rename_i n hn
   simp only [Nat.cast_add,Nat.cast_one,height,le_iInf_iff]
   intro p hp
   let _:=hp.1.1
   have:Ideal.ofList (rs.take n)≤p:=
     le_trans (Ideal.span_mono (fun r hr ↦ List.mem_of_mem_take hr)) hp.1.2
   rcases Ideal.exists_minimalPrimes_le this with ⟨q,hq,lep⟩
   have len':(List.take n rs).length=n:=by simp [len]
   have reg':IsWeaklyRegular R (List.take n rs):=by
     apply (isWeaklyRegular_iff R (List.take n rs)).mpr fun i hi ↦ ?_
     have:(rs.take n).take i=rs.take i:=by
       rw [len'] at hi
       simp [List.take_take,le_of_lt hi]
     rw [List.getElem_take,this]
     exact reg.1 i (lt_of_lt_of_le hi (rs.length_take_le' n))
   let _:=hq.1.1
   have le:=le_trans (hn (rs.take n) reg' (ne_top_of_le_ne_top h (Ideal.span_mono
     (fun r hr ↦ List.mem_of_mem_take hr))) len') (Ideal.height_mono hq.1.2)
   rw [Ideal.height_eq_primeHeight] at le
   apply le_trans (add_le_add_left le 1) (Ideal.primeHeight_add_one_le_of_lt (lep.lt_of_ne _))
   by_contra eq
   have p_min:p∈(Module.annihilator R
     (R⧸Ideal.ofList (rs.take n)•(⊤:Ideal R))).minimalPrimes:=by
     simpa [← eq,Ideal.annihilator_quotient] using hq
   absurd IsSMulRegular.notMem_of_mem_minimalPrimes (reg.1 n (by simp [len])) p_min
   apply hp.1.2 (Ideal.subset_span _)
   simp
omit [IsNoetherianRing R] in
lemma IsLocalRing.height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes [IsLocalRing R]
   (I:Ideal R) (mem:maximalIdeal R∈I.minimalPrimes):
   I.height=(maximalIdeal R).height:=by
 have:I.minimalPrimes={maximalIdeal R}:=by
   ext J
   refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
   · simp [Minimal.eq_of_le mem.out ⟨h.1.1,h.1.2⟩ (IsLocalRing.le_maximalIdeal h.1.1.ne_top)]
   · simpa [Set.mem_singleton_iff.mp h] using mem
 rw [Ideal.height_eq_inf_minimalPrimes,this]
 simp
lemma Za [IsLocalRing R]
   (rs:List R) (mem:∀r∈rs,r∈maximalIdeal R) (ht:(Ideal.ofList rs).height=rs.length):
   ∃rs':List R,maximalIdeal R∈(Ideal.ofList (rs++rs')).minimalPrimes∧
   rs.length+rs'.length=ringKrullDim R:=by
 have ne:ringKrullDim R≠⊥∧ringKrullDim R≠⊤:=
   finiteRingKrullDim_iff_ne_bot_and_top.mp inferInstance
 obtain ⟨d,hd⟩:∃d:ℕ,ringKrullDim R=d:=by
   have:(ringKrullDim R).unbot ne.1≠⊤:=by
     rw [ne_eq,← WithBot.coe_inj]
     simpa using ne.2
   rcases ENat.ne_top_iff_exists.mp this with ⟨d,hd⟩
   use d
   rw [← WithBot.coe_inj,WithBot.coe_unbot] at hd
   exact hd.symm
 generalize len:d-rs.length=k
 induction k generalizing rs
 · have:Ideal.ofList rs≤ maximalIdeal R:=(span_le.mpr mem)
   have netop:Ideal.ofList rs≠⊤:=(lt_of_le_of_lt this IsPrime.ne_top'.lt_top).ne_top
   have coe_eq:(d:WithBot ℕ∞)=(d:ℕ∞):=rfl
   have le:rs.length≤d:=by
     have h:=Ideal.height_le_ringKrullDim_of_ne_top netop
     rw [ht,hd] at h
     exact_mod_cast h
   rw [Nat.sub_eq_zero_iff_le] at len
   use []
   simp only [List.append_nil,le_antisymm le len,List.length_nil,CharP.cast_eq_zero,add_zero,
     hd,and_true]
   apply Ideal.mem_minimalPrimes_of_height_eq this
   rw [ht,le_antisymm le len,← WithBot.coe_le_coe]
   rw [← coe_eq,← hd]
   exact Ideal.height_le_ringKrullDim_of_ne_top IsPrime.ne_top'
 · rename_i k hk
   classical
   have:Ideal.ofList rs≤ maximalIdeal R:=(span_le.mpr mem)
   have netop:Ideal.ofList rs≠⊤:=(lt_of_le_of_lt this IsPrime.ne_top'.lt_top).ne_top
   have coe_eq:(d:WithBot ℕ∞)=(d:ℕ∞):=rfl
   have le:rs.length≤d:=by
     have h:=Ideal.height_le_ringKrullDim_of_ne_top netop
     rw [ht,hd] at h
     exact_mod_cast h
   obtain ⟨x,hx,nmem⟩:∃x∈maximalIdeal R,∀p∈(Ideal.ofList rs).minimalPrimes,x∉p:=by
     have:¬ (maximalIdeal R:Set R) ⊆ ⋃ p∈(Ideal.ofList rs).minimalPrimes,p:=by
       by_contra subset
       rcases (Ideal.subset_union_prime_finite
         (Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.ofList rs)) ⊤ ⊤
         (fun p mem _ _ ↦ mem.1.1)).mp subset with ⟨p,hp,le⟩
       let _:=hp.1.1
       have eq:=Ideal.IsMaximal.eq_of_le inferInstance IsPrime.ne_top' le
       rw [← eq] at hp
       rw [IsLocalRing.height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes _ hp,
         ← WithBot.coe_inj,IsLocalRing.maximalIdeal_height_eq_ringKrullDim,hd] at ht
       simp only [coe_eq,WithBot.coe_inj,Nat.cast_inj] at ht
       simp [ht] at len
     rcases Set.not_subset.mp this with ⟨x,hx1,hx2⟩
     simp at hx2
     use x
     tauto
   have mem':∀r∈rs++[x],r∈maximalIdeal R:=by
     simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
     intro r hr
     rcases hr with mem_rs|eqx
     · exact mem r mem_rs
     · simpa [eqx] using hx
   have ht':(ofList (rs++[x])).height=(rs++[x]).length:=by
     apply le_antisymm (Ideal.ofList_height_le_length' _ mem')
     simp only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.cast_add,
       Nat.cast_one,height,ofList_append,ofList_cons,ofList_nil,bot_le,sup_of_le_left,
       le_iInf_iff]
     intro p hp
     let _:=hp.1.1
     rcases Ideal.exists_minimalPrimes_le (sup_le_iff.mp hp.1.2).1 with ⟨q,hq,qle⟩
     let _:=hq.1.1
     have lt:q < p:=lt_of_le_of_ne qle (ne_of_mem_of_not_mem'
         ((sup_le_iff.mp hp.1.2).2 (mem_span_singleton_self x)) (nmem q hq)).symm
     apply le_trans _ (Ideal.primeHeight_add_one_le_of_lt lt)
     simpa only [← ht,← height_eq_primeHeight] using add_le_add_left (Ideal.height_mono hq.1.2) 1
   have len':d-(rs++[x]).length=k:=by
     simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
     omega
   rcases hk (rs++[x]) mem' ht' len' with ⟨rs',hrs',hlen⟩
   use x :: rs'
   rw [List.append_cons]
   refine ⟨hrs',?_⟩
   simp only [List.length_cons,Nat.cast_add,Nat.cast_one,← hlen,List.length_append,
     List.length_nil,zero_add]
   abel
lemma Zr {R S:Type*} [CommRing R] [CommRing S]
   [IsLocalRing R] [IsLocalRing S] (f:R→+*S) (h:Function.Surjective f) {I:Ideal R}
   {J:Ideal S} (le:I≤J.comap f) (min:maximalIdeal R∈I.minimalPrimes) (ne:J≠⊤):
   maximalIdeal S∈J.minimalPrimes:=by
 refine ⟨⟨Ideal.IsMaximal.isPrime' _,le_maximalIdeal ne⟩,fun q ⟨hq,Jle⟩ _ ↦ ?_⟩
 have eq_map:maximalIdeal S=Ideal.map f (maximalIdeal R):=by
   have:=((local_hom_TFAE f).out 0 4).mp (Function.Surjective.isLocalHom f h)
   rw [← Ideal.map_comap_of_surjective f h (maximalIdeal S),this]
 rw [eq_map,Ideal.map_le_iff_le_comap]
 exact min.2 ⟨q.comap_isPrime f,le_trans le (Ideal.comap_mono Jle)⟩
   (le_maximalIdeal_of_isPrime (q.comap f))
open Pointwise in
lemma Zl
   [D5LC R] (rs:List R)
   (mem:maximalIdeal R∈(Ideal.ofList rs).minimalPrimes)
   (dim:rs.length=ringKrullDim R):IsRegular R rs:=by
 refine ⟨?_,by simpa using (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' mem.1.2).symm⟩
 generalize len:rs.length=n
 induction n generalizing R rs
 · simp [List.length_eq_zero_iff.mp len]
 · rename_i n hn _ _ _
   match rs with
   | [] => simp at len
   | x :: rs' =>
     simp only [List.length_cons,Nat.add_right_cancel_iff] at len
     have xmem:x∈maximalIdeal R:=mem.1.2 (Ideal.subset_span (by simp))
     let R':=R⧸x•(⊤:Ideal R)
     have:Nontrivial R':=
       Ideal.Quotient.nontrivial_iff.mpr (by simpa [← Submodule.ideal_span_singleton_smul])
     have:IsLocalHom (Ideal.Quotient.mk (x•(⊤:Ideal R))):=
       IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
     let _:IsLocalRing R':=IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
     have xreg:IsSMulRegular R x:=by
       by_contra nreg
       have mem_ass:x∈{r:R | IsSMulRegular R r}ᶜ:=nreg
       simp only [← biUnion_associatedPrimes_eq_compl_regular,Set.mem_iUnion,SetLike.mem_coe,
         exists_prop] at mem_ass
       rcases mem_ass with ⟨p,ass,xmem⟩
       let _:=(ZaZ R).mp (by assumption)
       have eq:=ModuleCat.depth_eq_supportDim_of_cohenMacaulay (ModuleCat.of R R)
       rw [Zf p (ModuleCat.of R R) ass,
         Module.supportDim_self_eq_ringKrullDim,WithBot.coe_unbot] at eq
       have:Nontrivial (R⧸p):=Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top ass.1)
       have:IsLocalHom (Ideal.Quotient.mk p):=
         IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
       let _:IsLocalRing (R⧸p):=
         IsLocalRing.of_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
       have mem_max:∀r∈rs'.map (algebraMap R (R⧸p)),r∈maximalIdeal (R⧸p):=by
         simp only [Ideal.Quotient.algebraMap_eq,List.mem_map,
           forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
         intro r hr
         exact map_nonunit (Ideal.Quotient.mk p) r (mem.1.2 (Ideal.subset_span (by simp [hr])))
       have netop:Ideal.ofList (rs'.map (algebraMap R (R⧸p)))≠⊤:=
         ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr mem_max)
       have le:Ideal.ofList (x :: rs')≤
         (Ideal.ofList (rs'.map (algebraMap R (R⧸p)))).comap (Ideal.Quotient.mk p):=by
         rw [Ideal.span_le]
         intro r hr
         rcases List.mem_cons.mp hr with eqx|mem_rs'
         · apply Ideal.ker_le_comap
           simpa [eqx] using xmem
         · apply Ideal.subset_span
           simp only [Ideal.Quotient.algebraMap_eq,List.mem_map,Set.mem_setOf_eq]
           use r
       have max_mem:=Zr (Ideal.Quotient.mk p)
         Ideal.Quotient.mk_surjective le mem netop
       have:=Ideal.ofList_height_le_length' (rs'.map (algebraMap R (R⧸p))) mem_max
       have coe_eq:((rs'.length+1:ℕ):WithBot ℕ∞)=((rs'.length+1:ℕ):ℕ∞):=rfl
       rw [height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes _ max_mem,
         ← WithBot.coe_le_coe,List.length_map,maximalIdeal_height_eq_ringKrullDim,
         ← eq,← dim,List.length_cons,coe_eq,WithBot.coe_le_coe,ENat.coe_le_coe] at this
       simp at this
     simp only [isWeaklyRegular_cons_iff,xreg,true_and]
     have min:maximalIdeal R'∈(Ideal.ofList (rs'.map (algebraMap R R'))).minimalPrimes:=by
       have le:Ideal.ofList (x :: rs')≤
         (Ideal.ofList (rs'.map (algebraMap R R'))).comap (algebraMap R R'):=by
         rw [Ideal.span_le]
         intro r hr
         rcases List.mem_cons.mp hr with eqx|mem_rs'
         · apply Ideal.ker_le_comap
           simpa [R',eqx,← Submodule.ideal_span_singleton_smul x] using
             Ideal.mem_span_singleton_self x
         · apply Ideal.subset_span
           simp only [List.mem_map,Set.mem_setOf_eq]
           use r
       apply Zr (algebraMap R R')
         Ideal.Quotient.mk_surjective le mem
       have mem_max:∀r∈rs'.map (algebraMap R R'),r∈maximalIdeal R':=by
         intro r hr
         rcases List.mem_map.mp hr with ⟨r',hr',rfl⟩
         exact map_nonunit (Ideal.Quotient.mk (x•(⊤:Ideal R))) r'
           (mem.1.2 (Ideal.subset_span (by simp [hr'])))
       exact ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (Ideal.span_le.mpr mem_max)
     let _:=(Ze R x xreg xmem).mp
         (by assumption)
     rw [← RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff R' R' rs']
     apply hn (rs'.map (algebraMap R R')) min _ (by simpa using len)
     have:ringKrullDim (QuotSMulTop x R)+1=ringKrullDim R:=by
       rw [← Module.supportDim_quotient_eq_ringKrullDim,← Module.supportDim_self_eq_ringKrullDim]
       exact Module.supportDim_quotSMulTop_succ_eq_supportDim xreg xmem
     simp only [List.length_cons,Nat.cast_add,Nat.cast_one,← this] at dim
     simpa [List.length_map] using (ENat.WithBot.add_natCast_cancel (c:=1)).mp dim
lemma Zb [D5LC R]
   (rs:List R) (mem:∀r∈rs,r∈maximalIdeal R) (ht:(Ideal.ofList rs).height=rs.length):
   IsRegular R rs:=by
 refine ⟨⟨fun i hi ↦ ?_⟩,?_⟩
 · rcases Za rs mem ht with
     ⟨rs',min,len⟩
   rw [← Nat.cast_add,← List.length_append] at len
   have:=(Zl _ min len).1.1 i
     (lt_of_lt_of_eq (Nat.lt_add_right rs'.length hi) List.length_append.symm)
   rw [List.take_append_of_le_length (le_of_lt hi)] at this
   simpa [List.getElem_append_left' hi rs'] using this
 · simpa using (show (⊤:Ideal R)≠Ideal.ofList rs from
     (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (span_le.mpr mem)).symm)
end Zki
section Zkj
universe u
variable (R:Type u) [CommRing R]
section Polynomial
open RingTheory.Sequence IsLocalRing Polynomial Ideal
lemma Polynomial.exist_monic_mem {F:Type u} [Field F] {I:Ideal F[X]} (ne:I≠⊥):
   ∃f∈I,f.Monic:=by
 obtain ⟨g,gmem,gne⟩:∃g∈I,g≠0:=by
   by_contra!
   exact ne ((Submodule.eq_bot_iff I).mpr this)
 use C g.leadingCoeff⁻¹*g
 refine ⟨mul_mem_left I (C g.leadingCoeff⁻¹) gmem,?_⟩
 simpa [Monic] using inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr gne)
lemma Polynomial.localization_at_comap_maximal_isCM_isCM [IsNoetherianRing R]
   [D5LC R] (p:Ideal R[X]) [p.IsPrime] (max:p.comap C=maximalIdeal R):
   D5LC (Localization.AtPrime p):=by
 apply Zn
 let q:=(maximalIdeal R).map C
 have qle:q≤p:=by simpa [q,← max] using map_comap_le
 have ker:RingHom.ker (Polynomial.mapRingHom (IsLocalRing.residue R))=q:=by
   rw [Polynomial.ker_mapRingHom,IsLocalRing.ker_residue]
 have cm:=(ZaY R).mp ‹_›
 have ne:=(depth_ne_top (ModuleCat.of R R)).lt_top
 rw [depth_eq_sSup_length_regular] at cm ne ⊢
 rcases @ENat.sSup_mem_of_nonempty_of_lt_top _ (by
   use 0,[]
   simpa using IsRegular.nil _ _) ne with ⟨rs,reg,mem,len⟩
 rw [← len] at cm
 simp only [← maximalIdeal_height_eq_ringKrullDim,WithBot.coe_inj] at cm
 have mem':∀a∈(rs.map (algebraMap R (Localization.AtPrime p))),
   a∈maximalIdeal (Localization.AtPrime p):=by
   simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
   intro r hr
   rw [IsScalarTower.algebraMap_eq R R[X],RingHom.comp_apply]
   apply Ideal.mem_comap.mp
   rw [show comap (algebraMap R[X] (Localization.AtPrime p)) (maximalIdeal (Localization.AtPrime p))
       =p from IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime p) p,
     ← Ideal.mem_comap,Polynomial.algebraMap_eq,max]
   exact mem r hr
 let _:Module.Free R R[X]:=inferInstance
 let _:Module.Flat R (Localization.AtPrime p):=Module.Flat.trans R R[X] _
 rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,WithBot.coe_le_coe]
 by_cases eq0:p.map (Polynomial.mapRingHom (IsLocalRing.residue R))=⊥
 · have reg:IsRegular (Localization.AtPrime p)
     (rs.map (algebraMap R (Localization.AtPrime p))):=by
     refine ⟨IsWeaklyRegular.of_flat reg.1,?_⟩
     simp only [smul_eq_mul,mul_top]
     apply (ne_top_of_le_ne_top (b:=maximalIdeal _) IsPrime.ne_top' _).symm
     exact Ideal.span_le.mpr fun a ha => mem' a ha
   have eq:p=q:=le_antisymm (by simpa [← ker,← Ideal.map_eq_bot_iff_le_ker]) qle
   have ht1:p.height≤(maximalIdeal R).height:=by
     simpa [eq] using le_of_eq (Zdi R)
   apply le_trans ht1 (le_sSup _)
   use (rs.map (algebraMap R (Localization.AtPrime p))),reg
   simpa [cm] using mem'
 · rcases exist_monic_mem eq0 with ⟨g,gmem,mong⟩
   have:g∈lifts (IsLocalRing.residue R):=map_surjective _ IsLocalRing.residue_surjective _
   rcases Polynomial.lifts_and_natDegree_eq_and_monic this mong with ⟨f,hf,deg,monf⟩
   have fmem:f∈p:=by
     simp only [← hf,← coe_mapRingHom,← mem_comap] at gmem
     rw [comap_map_of_surjective' _ (map_surjective _ IsLocalRing.residue_surjective),
       sup_of_le_left (by simpa [ker_mapRingHom,ker_residue] using qle)] at gmem
     exact gmem
   have reg'':IsWeaklyRegular R[X] (rs.map (algebraMap R R[X])):=IsWeaklyRegular.of_flat reg.1
   have reg':IsWeaklyRegular R[X] ((rs.map (algebraMap R R[X]))++[f]):=by
     refine ⟨fun i hi ↦ ?_⟩
     simp only [List.length_append,List.length_cons,List.length_nil,zero_add,
       Nat.lt_succ_iff] at hi
     rw [List.take_append_of_le_length hi]
     rcases lt_or_eq_of_le hi with lt|eq
     · simpa only [← List.getElem_append_left' lt [f]] using reg''.1 i lt
     · rw [List.getElem_concat_length eq,List.take_of_length_le (ge_of_eq eq),smul_eq_mul,
         mul_top,← map_ofList,algebraMap_eq]
       let _:Algebra R[X] (R⧸ofList rs)[X]:=RingHom.toAlgebra
         (Polynomial.mapRingHom (Ideal.Quotient.mk _))
       apply (Equiv.isSMulRegular_congr (r:=f) (s:=f)
         (e:=(Ideal.polynomialQuotientEquivQuotientPolynomial (ofList rs)).toEquiv)
         (fun x ↦ by
           simp [Algebra.smul_def]
           all_goals
             induction (ofList rs).polynomialQuotientEquivQuotientPolynomial x using
               Submodule.Quotient.induction_on with
             | H z => rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Ideal.Quotient.mk_eq_mk,
                 Ideal.Quotient.mk_eq_mk,map_mul])).mp
       apply IsSMulRegular.of_right_eq_zero_of_smul
       simpa [Algebra.smul_def,algebraMap_def,Quotient.algebraMap_eq,coe_mapRingHom]
         using (mem_nonZeroDivisors_iff.mp
           (monf.map (Ideal.Quotient.mk (ofList rs))).mem_nonZeroDivisors).1
   have mem'':∀r∈(((rs.map (algebraMap R R[X]))++[f]).map
     (algebraMap R[X] (Localization.AtPrime p))),r∈maximalIdeal (Localization.AtPrime p):=by
     intro r hr
     simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,List.mem_append,
       List.mem_map,Function.comp_apply,List.mem_cons,List.not_mem_nil,or_false,
       ← RingHom.comp_apply,← IsScalarTower.algebraMap_eq] at hr
     rcases hr with isrs|isf
     · exact mem' _ (List.mem_map.mpr isrs)
     · simpa only [isf,← mem_comap,IsLocalization.AtPrime.comap_maximalIdeal _ p]
   have reg:IsRegular (Localization.AtPrime p)
     (((rs.map (algebraMap R R[X]))++[f]).map (algebraMap R[X] (Localization.AtPrime p))):=by
     refine ⟨IsWeaklyRegular.of_flat reg',?_⟩
     simp only [smul_eq_mul,mul_top]
     apply (ne_top_of_le_ne_top (b:=maximalIdeal _) IsPrime.ne_top' _).symm
     exact Ideal.span_le.mpr fun a ha => mem'' a ha
   have ht2:p.height≤(maximalIdeal R).height+1:=Zag R p max
   apply le_trans ht2 (le_sSup _)
   use ((rs.map (algebraMap R R[X]))++[f]).map (algebraMap R[X] (Localization.AtPrime p)),reg
   simpa [cm] using mem''
theorem Polynomial.isCM_of_isCM [IsNoetherianRing R] [ZgF R]:
   ZgF R[X]:=by
 apply (Zdk _).mpr (fun p hp ↦ ?_)
 let q:=p.comap C
 let S:=(Localization.AtPrime q)[X]
 let pc:=Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
 let _:Algebra R[X] S:=algebra R (Localization.AtPrime q)
 have _:IsLocalization pc S:={
   map_units x:=by
     rcases x.2 with ⟨y,mem,eq⟩
     apply IsUnit.of_mul_eq_one (C (Localization.mk 1 ⟨y,mem⟩))
     simp [← eq,S,← map_mul,← Localization.mk_one_eq_algebraMap,Localization.mk_mul]
   surj z:=by
     induction z using Polynomial.induction_on'
     · rename_i f g hf hg
       rcases hf with ⟨⟨x1,y1⟩,h1⟩
       rcases hg with ⟨⟨x2,y2⟩,h2⟩
       use (x2*y1.1+x1*y2.1,y1*y2)
       simp only [Submonoid.coe_mul,map_mul,add_mul,map_add]
       nth_rw 4 [mul_comm]
       simp [← mul_assoc,h1,h2,add_comm]
     · rename_i n a
       rcases Localization.mkHom_surjective a with ⟨⟨x,y⟩,h⟩
       have:y.1∉q:=y.2
       use ((monomial n) x,⟨C y.1,by simpa [pc]⟩)
       simp only [← h,Localization.mkHom_apply,algebraMap_def,coe_mapRingHom,map_C,←
         Localization.mk_one_eq_algebraMap,monomial_mul_C,map_monomial,S,Localization.mk_mul]
       congr 1
       apply Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq ?_)
       simp [mul_comm]
   exists_of_eq {x y} eq:=by
     have eq' (n:ℕ):(algebraMap R (Localization.AtPrime q)) (Polynomial.coeff x n)=
       (algebraMap R (Localization.AtPrime q)) (Polynomial.coeff y n):=by
       simp only [algebraMap_def,coe_mapRingHom,S] at eq
       rw [← Polynomial.coeff_map,← Polynomial.coeff_map,eq]
     let g:ℕ→q.primeCompl:=fun n ↦ Classical.choose (IsLocalization.exists_of_eq (eq' n))
     have g_spec (n:ℕ):=Classical.choose_spec
       (IsLocalization.exists_of_eq (M:=q.primeCompl) (eq' n))
     let s:=∏n∈x.support∪y.support,g n
     have:s.1∉q:=s.2
     use ⟨C s.1,by simpa [pc]⟩
     ext n
     simp only [coeff_C_mul,s]
     by_cases mem:n∈x.support∪y.support
     · rcases Finset.dvd_prod_of_mem g mem with ⟨t,ht⟩
       simp only [ht,Submonoid.coe_mul,mul_comm _ t.1,mul_assoc]
       rw [g_spec n]
     · simp only [Finset.mem_union,Polynomial.mem_support_iff,ne_eq,not_or,not_not] at mem
       simp [mem]}
 let pS:=p.map (algebraMap R[X] S)
 have disj:Disjoint (pc:Set R[X]) (p:Set R[X]):=by
   rw [Set.disjoint_left]
   rintro a ⟨b,hb,rfl⟩ hap
   exact hb hap
 have:pS.IsPrime:=IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
 have:IsLocalization.AtPrime (Localization.AtPrime pS) p:=by
   convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
     (Localization.AtPrime pS) pS
   exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
 let _:=(Zdk R).mp ‹_› q (comap_isPrime C p)
 have:comap C pS=maximalIdeal (Localization.AtPrime q):=by
   rw [← IsLocalization.map_comap q.primeCompl _ (comap C pS),
     ← IsLocalization.map_comap q.primeCompl _ (maximalIdeal (Localization.AtPrime q))]
   simp only [comap_comap,S,pS]
   rw [← Polynomial.algebraMap_eq (R:=Localization.AtPrime q),
     ← IsScalarTower.algebraMap_eq R (Localization.AtPrime q) (Localization.AtPrime q)[X],
     IsScalarTower.algebraMap_eq R R[X] (Localization.AtPrime q)[X],← comap_comap,
     show comap (algebraMap R[X] S) (Ideal.map (algebraMap R[X] S) p)=p from
       IsLocalization.under_map_of_isPrime_disjoint pc S ‹_› disj,
     IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
   rfl
 let _:=localization_at_comap_maximal_isCM_isCM (Localization.AtPrime q) pS this
 exact ZD (R:=Localization.AtPrime pS)
   (IsLocalization.algEquiv p.primeCompl
   (Localization.AtPrime pS) (Localization.AtPrime p)).toRingEquiv
theorem MvPolynomial.isCM_of_isCM [IsNoetherianRing R] [ZgF R] (n:ℕ):
   ZgF (MvPolynomial (Fin n) R):=by
 induction n
 · exact Zac (isEmptyRingEquiv R (Fin 0)).symm
 · rename_i n ih
   let _:=Polynomial.isCM_of_isCM (MvPolynomial (Fin n) R)
   exact Zac (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm
end Polynomial
end Zkj
section Zkk
universe u
variable {R:Type u} [CommRing R]
open RingTheory.Sequence IsLocalRing Module.associatedPrimes
class Ideal.IsUnmixed (I:Ideal R):Prop where
 height_eq:∀{p:Ideal R},p∈associatedPrimes R (R⧸I)→p.height=I.height
variable [IsNoetherianRing R]
lemma Zat
   (unmix:∀(l:List R),(Ideal.ofList l).height=l.length→(Ideal.ofList l).IsUnmixed):
   ZgF R:=by
 apply (Zdk R).mpr (fun p hp ↦ (ZaY _).mpr ?_)
 have netop:p.height≠⊤:=by
   have:=p.finiteHeight_of_isNoetherianRing.1
   have:=Ideal.IsPrime.ne_top hp
   tauto
 have {i:ℕ}:i≤p.height→∃rs:List R,(∀r∈rs,r∈p)∧IsWeaklyRegular R rs∧
   rs.length=i:=by
   induction i
   · intro _
     use []
     simp
   · rename_i i hi
     intro le
     have lt:i < p.height:=lt_of_lt_of_le (ENat.coe_lt_coe.mpr (lt_add_one i)) le
     rcases hi (le_of_lt lt) with ⟨rs,mem,reg,len⟩
     have netop:Ideal.ofList rs≠⊤:=ne_top_of_le_ne_top (Ideal.IsPrime.ne_top hp)
       (Ideal.span_le.mpr mem)
     have ht:=(Ideal.ofList_height_eq_length_of_isWeaklyRegular rs reg netop)
     let _:=Ideal.Quotient.nontrivial_iff.mpr netop
     obtain ⟨r,rmem,hr⟩:∃r∈p,IsSMulRegular (R⧸Ideal.ofList rs) r:=by
       by_contra! h
       obtain ⟨q,qass,le⟩:∃q∈associatedPrimes R (R⧸Ideal.ofList rs),p≤q:=by
         rcases associatedPrimes.nonempty R (R⧸Ideal.ofList rs) with ⟨Ia,hIa⟩
         apply (Ideal.subset_union_prime_finite (associatedPrimes.finite R _) Ia Ia _).mp
         · rw [biUnion_associatedPrimes_eq_compl_regular R (R⧸Ideal.ofList rs)]
           exact fun r hr ↦ h r hr
         · exact fun I hin _ _ ↦ IsAssociatedPrime.isPrime hin
       have:=Ideal.height_mono le
       rw [(unmix rs ht).1 qass,ht,len] at this
       exact this.not_gt lt
     use rs.concat r
     simp only [List.concat_eq_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
       List.length_append,len,List.length_cons,List.length_nil,zero_add,and_true]
     refine ⟨fun s ↦ or_imp.mpr ⟨fun h ↦ mem s h,fun eq ↦ by simpa [eq]⟩,⟨fun i hi ↦ ?_⟩⟩
     simp only [List.length_append,List.length_cons,List.length_nil,zero_add,
       Nat.lt_succ_iff] at hi
     rw [List.take_append_of_le_length hi]
     rcases lt_or_eq_of_le hi with lt|eq
     · simpa [← List.getElem_append_left' lt [r]] using reg.1 i lt
     · rw [List.getElem_concat_length eq,Ideal.smul_eq_mul,Ideal.mul_top,
         List.take_of_length_le (ge_of_eq eq)]
       exact hr
 apply le_antisymm _ (ZeG _)
 rw [IsLocalization.AtPrime.ringKrullDim_eq_height p,IsLocalRing.depth_eq_sSup_length_regular,
   WithBot.coe_le_coe]
 apply le_sSup
 rcases this p.height.coe_toNat_le_self with ⟨rs,mem,reg,len⟩
 use List.map (algebraMap R (Localization.AtPrime p)) rs
 simp only [List.length_map,len,ENat.coe_toNat_eq_self,ne_eq,netop,not_false_eq_true,
   List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,exists_prop,and_true]
 have:∀a∈rs,(algebraMap R (Localization.AtPrime p)) a∈
   IsLocalRing.maximalIdeal (Localization.AtPrime p):=by
   intro a ha
   simpa [← Ideal.mem_comap,Localization.AtPrime.comap_maximalIdeal] using mem a ha
 refine ⟨⟨IsWeaklyRegular.of_flat reg,?_⟩,this⟩
 rw [Ideal.smul_eq_mul,Ideal.mul_top,ne_comm]
 apply ne_top_of_le_ne_top (b:=maximalIdeal (Localization.AtPrime p)) Ideal.IsPrime.ne_top'
 apply Ideal.span_le.mpr
 intro b hb
 rcases List.mem_map.mp hb with ⟨a,mem,rfl⟩
 exact this a mem
omit [IsNoetherianRing R] in
lemma IsLocalization.height_le_height_map (S:Submonoid R) {A:Type*} [CommRing A] [Algebra R A]
   [IsLocalization S A] (J:Ideal R):J.height≤(Ideal.map (algebraMap R A) J).height:=by
 rw [Ideal.height_eq_inf_minimalPrimes (Ideal.map (algebraMap R A) J)]
 apply le_iInf_iff.mpr (fun p ↦ (le_iInf_iff.mpr fun hp ↦ ?_))
 let _:=hp.1.1
 rw [← IsLocalization.height_comap S p]
 exact Ideal.height_mono (Ideal.le_comap_of_map_le hp.1.2)
theorem Zah:ZgF R↔
   ∀(l:List R),(Ideal.ofList l).height=l.length→(Ideal.ofList l).IsUnmixed:=by
 refine ⟨fun ⟨cm⟩ l ht ↦ ⟨fun {p} hp ↦ ?_⟩,fun h ↦ Zat h⟩
 have netop:Ideal.ofList l≠⊤:=by
   by_contra eq
   simp [eq] at ht
 let _:=hp.1
 have le:Ideal.ofList l≤p:=by
   convert IsAssociatedPrime.annihilator_le hp
   rw [Submodule.annihilator_top,Ideal.annihilator_quotient]
 have ht_eq:(maximalIdeal (Localization.AtPrime p)).height=p.height:=by
   rw [← IsLocalization.height_comap p.primeCompl,Localization.AtPrime.comap_maximalIdeal]
 have mem:∀r∈List.map (algebraMap R (Localization.AtPrime p)) l,
   r∈maximalIdeal (Localization.AtPrime p):=by
   simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
     ← Ideal.mem_comap,Localization.AtPrime.comap_maximalIdeal]
   intro a ha
   apply le (Ideal.subset_span ha)
 have ht_eq_len:(Ideal.ofList (l.map (algebraMap R (Localization.AtPrime p)))).height=
   (List.map (⇑(algebraMap R (Localization.AtPrime p))) l).length:=by
   apply le_antisymm (Ideal.ofList_height_le_length' _ mem)
   simpa only [List.length_map,← ht,← Ideal.map_ofList]
     using IsLocalization.height_le_height_map p.primeCompl _
 let _:=cm p hp.1
 have reg:=
   Zb _ mem ht_eq_len
 have CM:=(Zi
   (ModuleCat.of (Localization.AtPrime p) (Localization.AtPrime p))
   (l.map (algebraMap R (Localization.AtPrime p))) reg).mp
   ((ZaZ _).mp (cm p hp.1))
 let _:=IsRegular.quot_ofList_smul_nontrivial reg ⊤
 let S:=((Localization.AtPrime p)⧸Ideal.ofList
   (l.map (algebraMap R (Localization.AtPrime p)))•(⊤:Ideal (Localization.AtPrime p)))
 have ann:Module.annihilator (Localization.AtPrime p) S=
   Ideal.ofList (l.map (algebraMap R (Localization.AtPrime p))):=by
   simp [S,Ideal.annihilator_quotient]
 have eqmin:associatedPrimes (Localization.AtPrime p) S=
   (Module.annihilator (Localization.AtPrime p) S).minimalPrimes:=
   Zm (ModuleCat.of (Localization.AtPrime p) S)
 have:maximalIdeal (Localization.AtPrime p)∈associatedPrimes (Localization.AtPrime p) S:=by
   have:=mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp
   have hI:Ideal.ofList (l.map (algebraMap R (Localization.AtPrime p)))•
       (⊤:Ideal (Localization.AtPrime p))=
       Ideal.map (algebraMap R (Localization.AtPrime p)) (Ideal.ofList l):=by
     rw [smul_eq_mul,Ideal.mul_top,Ideal.map_ofList]
   show _∈associatedPrimes (Localization.AtPrime p) (Localization.AtPrime p⧸_)
   rw [LinearEquiv.AssociatedPrimes.eq (Submodule.quotEquivOfEq _ _ hI)]
   convert this using 2
   rw [← Ideal.localized'_eq_map (Localization.AtPrime p) p.primeCompl]
   let f:=Submodule.toLocalizedQuotient' (Localization.AtPrime p) p.primeCompl
     (Algebra.linearMap R (Localization.AtPrime p)) (Ideal.ofList l)
   exact LinearEquiv.AssociatedPrimes.eq (IsLocalizedModule.mapEquiv p.primeCompl f
     (LocalizedModule.mkLinearMap p.primeCompl (R⧸Ideal.ofList l)) (Localization.AtPrime p)
     (LinearEquiv.refl R _))
 rw [eqmin,ann] at this
 simp [← ht_eq,← height_eq_height_maximalIdeal_of_maximalIdeal_mem_minimalPrimes _ this,ht,
   ht_eq_len]
end Zkk
section Zkl
open IsLocalRing
instance isCohenMacaulayLocalRing_of_field (K:Type*) [Field K]:D5LC K:=
 Zn K (by
   rw [ringKrullDim_eq_zero_of_field]
   exact WithBot.coe_le_coe.mpr bot_le)
instance isCohenMacaulayRing_of_field (K:Type*) [Field K]:ZgF K:=
 ZgF.of_isCohenMacaulayLocalRing K
theorem MvPolynomial.ofList_isUnmixed (K:Type*) [Field K] (n:ℕ)
   (l:List (MvPolynomial (Fin n) K)) (h:(Ideal.ofList l).height=l.length):
   (Ideal.ofList l).IsUnmixed:=
 (Zah.mp (MvPolynomial.isCM_of_isCM K n)) l h
end Zkl
end Zgy
section Zbl
namespace ZcP
open scoped BigOperators
open MvPolynomial
variable {K ι:Type*} [CommRing K] [Fintype ι]
theorem Zlp (d:ι→MvPolynomial ι K)
   (hz:∑i,X i*d i=0) (j:ι):
   d j+ ∑i,X i*pderiv j (d i)=0:=by
 classical
 have h:=congrArg (pderiv j) hz
 simpa [map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,
   Pi.single_apply,add_comm] using h
theorem scaled (d:ι→MvPolynomial ι K) (k:ℕ)
   (hh:∀j,(d j).IsHomogeneous k) (hz:∑i,X i*d i=0) (j:ι):
   ∑i,X i*(pderiv i (d j)-pderiv j (d i))=(k+1)•d j:=by
 have hd:∑i,X i*pderiv j (d i)=-(d j):=
   eq_neg_of_add_eq_zero_right (Zlp d hz j)
 simp only [mul_sub,Finset.sum_sub_distrib]
 rw [(hh j).sum_X_mul_pderiv,hd,sub_neg_eq_add,add_nsmul,one_nsmul]
end ZcP
namespace Zkn
open scoped BigOperators
open Matrix
variable {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
theorem Zkz (M:Matrix ι ι R) (r:ι) (v:ι→R) (i:ι):
   (M.updateRow r v).adjugate i r=M.adjugate i r:=by
 simp only [Matrix.adjugate_apply,Matrix.updateRow_idem]
noncomputable def rowForm (M:Matrix ι ι R) (r:ι):(ι→R)→ₗ[R] R where
 toFun v:=(M.updateRow r v).det
 map_add' u v:=Matrix.det_updateRow_add M r u v
 map_smul' c v:=by simpa only [smul_eq_mul,RingHom.id_apply] using Matrix.det_updateRow_smul M r c v
noncomputable def koszul (x:ι→R) (i j:ι):ι→R:=
 x i•Pi.single j 1-x j•Pi.single i 1
theorem ZhM (I:Ideal R) (M:Matrix ι ι R) (r:ι) (x:ι→R)
   (hI:∀k,k≠r→(M*ᵥ x) k∈I) (i j:ι):
   x i*M.adjugate j r-x j*M.adjugate i r∈I:=by
 let W:=M.updateRow r (Pi.single i 1)
 have hid:W.adjugate*ᵥ (W*ᵥ x)=W.det•x:=by
   rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have heq:=congrFun hid j
 change (∑k,W.adjugate j k*(W*ᵥ x) k)=W.det*x j at heq
 rw [← Finset.add_sum_erase Finset.univ (fun k => W.adjugate j k*(W*ᵥ x) k) (Finset.mem_univ r)] at heq
 have hrow:(W*ᵥ x) r=x i:=by
   change (M.updateRow r (Pi.single i 1) r) ⬝ᵥ x=x i
   rw [Matrix.updateRow_self]
   simp [dotProduct,Pi.single_apply,eq_comm]
 have hdet:W.det=M.adjugate i r:=(Matrix.adjugate_apply M i r).symm
 have hadj:W.adjugate j r=M.adjugate j r:=Zkz M r _ j
 rw [hrow,hdet,hadj] at heq
 have hsum:(∑k∈Finset.univ.erase r,W.adjugate j k*(W*ᵥ x) k)∈I:=by
   apply I.sum_mem
   intro k hk
   have hkr:=(Finset.mem_erase.mp hk).1
   have hkrow:(W*ᵥ x) k=(M*ᵥ x) k:=by
     change (M.updateRow r (Pi.single i 1) k) ⬝ᵥ x=(M k) ⬝ᵥ x
     rw [Matrix.updateRow_ne hkr]
   rw [hkrow]
   exact I.mul_mem_left _ (hI k hkr)
 have hrel:x i*M.adjugate j r-x j*M.adjugate i r=
     -(∑k∈Finset.univ.erase r,W.adjugate j k*(W*ᵥ x) k):=by
   linear_combination heq
 rw [hrel]
 exact I.neg_mem hsum
theorem ZlE (I:Ideal R) (M:Matrix ι ι R) (r:ι) (x:ι→R)
   (hI:∀k,k≠r→(M*ᵥ x) k∈I) (i j:ι):rowForm M r (koszul x i j)∈I:=by
 have hf:rowForm M r (koszul x i j)=x i*M.adjugate j r-x j*M.adjugate i r:=by
   rw [koszul,map_sub,map_smul,map_smul]
   change x i*(M.updateRow r (Pi.single j 1)).det-
     x j*(M.updateRow r (Pi.single i 1)).det=_
   rw [← Matrix.adjugate_apply,← Matrix.adjugate_apply]
 rw [hf]
 exact ZhM I M r x hI i j
end Zkn
namespace ZcP
open scoped BigOperators
open MvPolynomial
variable {K ι:Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
lemma ZfZ (d:ι→MvPolynomial ι K) (k:ℕ)
   (hh:∀j,(d j).IsHomogeneous k) (hz:∑i,X i*d i=0):
   (∑i,∑j,(pderiv i (d j))•Zkn.koszul (fun i => X i) i j)=(k+1)•d:=by
 funext a
 have hfirst:(∑i,∑j,pderiv i (d j)*(X i*(Pi.single j (1:MvPolynomial ι K):ι→MvPolynomial ι K) a))=
     ∑i,X i*pderiv i (d a):=by
   apply Finset.sum_congr rfl
   intro i hi
   simp [Pi.single_apply,eq_comm,mul_comm]
 have hsecond:(∑i,∑j,pderiv i (d j)*(X j*(Pi.single i (1:MvPolynomial ι K):ι→MvPolynomial ι K) a))=
     ∑i,X i*pderiv a (d i):=by
   rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro j hj
   simp [Pi.single_apply,eq_comm,mul_comm]
 simp only [Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,
   Zkn.koszul,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
 rw [hfirst,hsecond]
 simpa only [mul_sub,Finset.sum_sub_distrib] using scaled d k hh hz a
end ZcP
namespace Zkn
open scoped BigOperators
open MvPolynomial Matrix
variable {K ι:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
lemma ZbG (I:Ideal (MvPolynomial ι K))
   (M:Matrix ι ι (MvPolynomial ι K)) (r:ι)
   (hI:∀k,k≠r→(M*ᵥ (fun i => X i)) k∈I)
   (d:ι→MvPolynomial ι K) (k:ℕ)
   (hh:∀j,(d j).IsHomogeneous k) (hz:∑i,X i*d i=0):rowForm M r d∈I:=by
 have hsum:rowForm M r ((k+1)•d)∈I:=by
   rw [← ZcP.ZfZ d k hh hz,map_sum]
   apply I.sum_mem
   intro i hi
   rw [map_sum]
   apply I.sum_mem
   intro j hj
   rw [map_smul,smul_eq_mul]
   exact I.mul_mem_left _ (ZlE I M r (fun i => X i) hI i j)
 rw [map_nsmul] at hsum
 have hn:(k+1:K)≠0:=by exact_mod_cast Nat.succ_ne_zero k
 have hu:IsUnit ((k+1:ℕ):MvPolynomial ι K):=by
   simpa using (isUnit_iff_ne_zero.mpr hn).map (MvPolynomial.C:K→+*MvPolynomial ι K)
 apply (I.unit_mul_mem_iff_mem hu).mp
 simpa only [nsmul_eq_mul] using hsum
end Zkn
namespace ZcR
open Set Set.powersetCard
variable {R M ι:Type*} [CommRing R] [AddCommGroup M] [Module R M]
 [LinearOrder ι] (b:Module.Basis ι R M)
end ZcR
namespace Znb
open Finset Colex
variable {ι:Type*} [LinearOrder ι] [DecidableEq ι]
lemma Zfq (s t:Finset ι) (j:ι) (hjt:j∈t) (hjs:j∉s)
   (hsmall:∀a∈s,a∉t→a< j):toColex s< toColex t:=by
 apply Finset.Colex.toColex_lt_toColex.mpr
 refine ⟨?_,fun a ha hat => ⟨j,hjt,hjs,(hsmall a ha hat).le⟩⟩
 intro he
 exact hjs (he.symm ▸ hjt)
lemma Zim (s t w:Finset ι) (hsw:Disjoint s w) (htw:Disjoint t w)
   (hst:toColex s< toColex t):toColex (s∪w)< toColex (t∪w):=by
 apply (Finset.Colex.toColex_sdiff_lt_toColex_sdiff
   (s:=s∪w) (t:=t∪w) (u:=w) Finset.subset_union_right Finset.subset_union_right).mp
 simpa only [Finset.union_sdiff_right,Finset.sdiff_eq_self_of_disjoint hsw,
   Finset.sdiff_eq_self_of_disjoint htw] using hst
end Znb
namespace ZcX
open Set Colex
variable {R A ι:Type*} [CommRing R] [Ring A] [Algebra R A]
 [LinearOrder ι] [DecidableEq ι]
noncomputable def higher (b:Module.Basis (Finset ι) R A) (s:Finset ι):Submodule R A:=
 Submodule.span R ((fun t => b t) '' {t | toColex s< toColex t})
noncomputable def leadingIdeal (I:Submodule R A) (b:Module.Basis (Finset ι) R A)
   (s:Finset ι):Ideal R:=
 (I⊔higher b s).comap (LinearMap.toSpanSingleton R A (b s))
lemma Zmp (b:Module.Basis (Finset ι) R A)
   (hzero:∀s t:Finset ι,¬Disjoint s t→b s*b t=0)
   (hprod:∀s t:Finset ι,b s*b t∈Submodule.span R {b (s∪t)})
   (s w:Finset ι) (hsw:Disjoint s w):
   ∀a∈higher b s,a*b w∈higher b (s∪w):=by
 have hle:higher b s≤(higher b (s∪w)).comap (LinearMap.mulRight R (b w)):=by
   apply Submodule.span_le.mpr
   rintro a ⟨t,hst,rfl⟩
   change b t*b w∈higher b (s∪w)
   by_cases htw:Disjoint t w
   · apply (Submodule.span_le.mpr ?_:Submodule.span R {b (t∪w)}≤higher b (s∪w)) (hprod t w)
     rintro a (rfl:a=b (t∪w))
     apply Submodule.subset_span
     exact ⟨t∪w,Znb.Zim s t w hsw htw hst,rfl⟩
   · rw [hzero t w htw]
     exact Submodule.zero_mem _
 exact hle
end ZcX
namespace Zev
variable {K B E:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup E] [Module B E] [Module K E] [IsScalarTower K B E]
noncomputable def ZjU (S:Submodule B E) (v:E):B→ₗ[B] E⧸S:=
 S.mkQ.comp (LinearMap.toSpanSingleton B E v)
lemma range_scalar (S:Submodule B E) (v:E):
   LinearMap.range (ZjU S v)=(Submodule.span B {v}).map S.mkQ:=by
 rw [ZjU,LinearMap.range_comp,LinearMap.range_toSpanSingleton]
noncomputable def ZjV (S:Submodule B E) (v:E):
   (B⧸LinearMap.ker (ZjU S v)) ≃ₗ[K]
     LinearMap.range (ZjU S v):=
 (ZjU S v).quotKerEquivRange.restrictScalars K
noncomputable def ZiU (S:Submodule B E) (v:E):
   ((E⧸S)⧸LinearMap.range (ZjU S v)) ≃ₗ[K]
     E⧸(S⊔Submodule.span B {v}):=by
 rw [range_scalar]
 exact (Submodule.quotientQuotientEquivQuotientSup S (Submodule.span B {v})).restrictScalars K
set_option maxHeartbeats 40000 in
lemma finite_step (S:Submodule B E) (v:E)
   [Module.Finite K (B⧸LinearMap.ker (ZjU S v))]
   [Module.Finite K (E⧸(S⊔Submodule.span B {v}))]:Module.Finite K (E⧸S):=by
 let U:=LinearMap.range (ZjU S v)
 letI:Module.Finite K U:=Module.Finite.equiv (ZjV (K:=K) S v)
 let eU:=(Submodule.restrictScalarsEquiv K B (E⧸S) U).restrictScalars K
 letI:Module.Finite K (U.restrictScalars K):=Module.Finite.equiv eU.symm
 let e:=(Submodule.Quotient.restrictScalarsEquiv K U).trans (ZiU S v)
 letI:Module.Finite K ((E⧸S)⧸U.restrictScalars K):=Module.Finite.equiv e.symm
 exact Module.Finite.of_submodule_quotient (U.restrictScalars K)
set_option maxHeartbeats 40000 in
lemma finrank_step (S:Submodule B E) (v:E)
   [Module.Finite K (B⧸LinearMap.ker (ZjU S v))]
   [Module.Finite K (E⧸(S⊔Submodule.span B {v}))]:
   Module.finrank K (E⧸S)=Module.finrank K (E⧸(S⊔Submodule.span B {v}))+
     Module.finrank K (B⧸LinearMap.ker (ZjU S v)):=by
 haveI:Module.Finite K (E⧸S):=finite_step (K:=K) S v
 let U:=LinearMap.range (ZjU S v)
 let e:=(Submodule.Quotient.restrictScalarsEquiv K U).trans (ZiU S v)
 have h:=(U.restrictScalars K).finrank_quotient_add_finrank
 let eU:=(Submodule.restrictScalarsEquiv K B (E⧸S) U).restrictScalars K
 exact h.symm.trans (congrArg₂ (fun a b : ℕ => a+b) e.finrank_eq
   (eU.finrank_eq.trans (ZjV (K:=K) S v).finrank_eq.symm))
end Zev
namespace ZcV
open MvPolynomial
variable {K ι:Type*} [Field K] [IsAlgClosed K] [Fintype ι]
lemma ZdY (J:Ideal (MvPolynomial ι K))
   (hzero:∀x∈zeroLocus K J,x=0) (i:ι):X i∈J.radical:=by
 rw [←vanishingIdeal_zeroLocus_eq_radical (K:=K) J]
 intro x hx
 rw [hzero x hx]
 simp
lemma ZfK (J:Ideal (MvPolynomial ι K))
   (hzero:∀x∈zeroLocus K J,x=0) (i:ι):
   IsNilpotent (Ideal.Quotient.mk J (X i)):=by
 obtain ⟨m,hm⟩:=(ZdY J hzero i)
 refine ⟨m,?_⟩
 rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
 exact hm
lemma ZgO (J:Ideal (MvPolynomial ι K))
   (hzero:∀x∈zeroLocus K J,x=0) (i:ι):
   IsIntegral K (Ideal.Quotient.mk J (X i)):=by
 obtain ⟨m,hm⟩:=ZfK J hzero i
 exact ⟨Polynomial.X^m,Polynomial.monic_X_pow m,by simpa only [Polynomial.eval₂_pow,Polynomial.eval₂_X] using hm⟩
lemma ZkF (J:Ideal (MvPolynomial ι K))
   (hzero:∀x∈zeroLocus K J,x=0):Module.Finite K (MvPolynomial ι K⧸J):=by
 letI:Algebra.IsIntegral K (MvPolynomial ι K⧸J):=by
   constructor
   intro q
   obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective q
   induction p using MvPolynomial.induction_on with
   | C c => exact isIntegral_algebraMap (R:=K) (A:=MvPolynomial ι K⧸J)
   | add p q hp hq => simpa only [map_add] using hp.add hq
   | mul_X p i hp => simpa only [map_mul] using hp.mul (ZgO J hzero i)
 exact Algebra.IsIntegral.finite
lemma Zjd (J:Ideal (MvPolynomial ι K))
   (hzero:∀x∈zeroLocus K J,x=0) (horg:(0:ι→K)∈zeroLocus K J):
   J.radical=vanishingIdeal K {(0:ι→K)}:=by
 rw [←vanishingIdeal_zeroLocus_eq_radical (K:=K) J]
 congr 1
 ext x
 exact ⟨fun hx => hzero x hx,fun hx => hx.symm ▸ horg⟩
lemma ZlB (J:Ideal (MvPolynomial ι K)):J.radical.height=J.height:=by
 rw [Ideal.height_eq_inf_minimalPrimes,Ideal.height_eq_inf_minimalPrimes J,
   Ideal.radical_minimalPrimes]
end ZcV
namespace Zkm
open MvPolynomial Module Submodule IsLocalRing
theorem ZfW (K:Type*) [Field K]:
   ∀(n:ℕ) (m:Ideal (MvPolynomial (Fin n) K)),m.IsMaximal→m.height=n
 | 0, m, hm => by
   apply le_antisymm _ bot_le
   have h1:=Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top
   rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,ringKrullDim_eq_zero_of_field]
     at h1
   simpa using h1
 | n + 1, m, hm => by
   let e:=(MvPolynomial.finSuccEquiv K n).toRingEquiv
   let M:=m.map e
   have hM:M.IsMaximal:=Ideal.map_isMaximal_of_equiv e
   let p:=M.comap (Polynomial.C:MvPolynomial (Fin n) K→+*Polynomial (MvPolynomial (Fin n) K))
   have hp:p.IsMaximal:=Polynomial.isMaximal_comap_C_of_isJacobsonRing (P:=M)
   haveI:M.LiesOver p:=⟨rfl⟩
   rw [← RingEquiv.height_map e m,Polynomial.height_eq_height_add_one p M,
     ZfW K n p hp]
   push_cast
   rfl
theorem ZjF {σ:Type*} [Fintype σ] (K:Type*) [Field K]
   (m:Ideal (MvPolynomial σ K)) [hm:m.IsMaximal]:m.height=Fintype.card σ:=by
 let e:=(renameEquiv K (Fintype.equivFin σ)).toRingEquiv
 rw [← RingEquiv.height_map e m]
 exact ZfW K _ _ (Ideal.map_isMaximal_of_equiv e)
end Zkm
namespace ZcV
open MvPolynomial
variable {K ι:Type*} [Field K] [IsAlgClosed K] [Fintype ι]
lemma ZlA (J:Ideal (MvPolynomial ι K))
   (hzero:∀x∈zeroLocus K J,x=0) (horg:(0:ι→K)∈zeroLocus K J):
   J.height=Fintype.card ι:=by
 rw [←ZlB J,Zjd J hzero horg]
 exact Zkm.ZjF K _
end ZcV
namespace ZcU
variable {R:Type*} [CommRing R] [IsLocalRing R]
noncomputable def multColon (I:Ideal R) (f:R):Ideal R:=
 Submodule.comap (LinearMap.mulLeft R f) I
end ZcU
namespace Ziq
variable {K B A:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup A] [Module K A] [Module B A] [IsScalarTower K B A]
 [SMulCommClass B K A]
noncomputable def cyclicMap (l:Module.Dual K A):B→ₗ[K] Module.Dual K A where
 toFun q:=l.comp (Algebra.lsmul K K A q)
 map_add' p q:=by
   ext a
   change l ((p+q)•a)=l (p•a)+l (q•a)
   rw [add_smul,map_add]
 map_smul' c q:=by
   ext a
   change l ((c•q)•a)=c•l (q•a)
   rw [smul_assoc,map_smul]
noncomputable def annihilator (l:Module.Dual K A):Ideal B where
 carrier:={q | ∀a,l (q•a)=0}
 zero_mem':=by intro a; rw [zero_smul,map_zero]
 add_mem':=by
   intro p q hp hq a
   rw [add_smul,map_add,hp,hq,zero_add]
 smul_mem':=by
   intro p q hq a
   change l ((p*q)•a)=0
   rw [mul_comm p q,mul_smul]
   exact hq (p•a)
end Ziq
namespace ZbT
open MvPolynomial Module Submodule
variable {K ι:Type*} [Field K] [Fintype ι]
abbrev P:=MvPolynomial ι K
abbrev grade (k:ℕ):Submodule K (P (K:=K) (ι:=ι)):=homogeneousSubmodule ι K k
def HomIdeal (J:Ideal (P (K:=K) (ι:=ι))):Prop:=
 ∀p∈J,∀k,homogeneousComponent k p∈J
instance grade_finite (k:ℕ):FiniteDimensional K (grade (K:=K) (ι:=ι) k):=
 Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (σ:=ι) (R:=K) k)
noncomputable def idealGrade (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):Submodule K (P (K:=K) (ι:=ι)):=
 J.restrictScalars K⊓grade k
instance idealGrade_finite (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):
 FiniteDimensional K (idealGrade J k):=Submodule.finiteDimensional_of_le inf_le_right
noncomputable def hilbert (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):ℕ:=
 finrank K (grade (K:=K) (ι:=ι) k)-finrank K (idealGrade J k)
noncomputable def colon (J:Ideal (P (K:=K) (ι:=ι))) (f:P (K:=K) (ι:=ι)):Ideal (P (K:=K) (ι:=ι)):=
 Submodule.comap (LinearMap.mulLeft (P (K:=K) (ι:=ι)) f) J
noncomputable def mulLinear (f:P (K:=K) (ι:=ι)):P (K:=K) (ι:=ι)→ₗ[K] P (K:=K) (ι:=ι):=
 LinearMap.mulLeft K f
lemma ZaU (D:DirectSum.Decomposition (homogeneousSubmodule ι K))
   (q:P (K:=K) (ι:=ι)) (k:ℕ):(D.decompose' q k:P (K:=K) (ι:=ι))=homogeneousComponent k q:=by
 rw [show D=MvPolynomial.decomposition from Subsingleton.elim _ _]
 exact MvPolynomial.decomposition.decompose'_apply q k
lemma ZiE {f:P (K:=K) (ι:=ι)} {e:ℕ} (hf:f.IsHomogeneous e)
   (q:P (K:=K) (ι:=ι)) (k:ℕ):
   homogeneousComponent (e+k) (f*q)=f*homogeneousComponent k q:=by
 letI:GradedAlgebra (homogeneousSubmodule ι K):=MvPolynomial.gradedAlgebra
 have h:=DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule ι K) (j:=k) (b:=q) hf
 have hp (q:P (K:=K) (ι:=ι)) (k:ℕ):
     (DirectSum.decompose (homogeneousSubmodule ι K) q k:P (K:=K) (ι:=ι))=homogeneousComponent k q:=
   ZaU inferInstance q k
 simpa only [hp] using h
lemma ZgN {f:P (K:=K) (ι:=ι)} {e k:ℕ} (hf:f.IsHomogeneous e)
   (q:P (K:=K) (ι:=ι)) (hk:k< e):homogeneousComponent k (f*q)=0:=by
 letI:GradedAlgebra (homogeneousSubmodule ι K):=MvPolynomial.gradedAlgebra
 have h:=DirectSum.coe_decompose_mul_of_left_mem_of_not_le (homogeneousSubmodule ι K)
   (b:=q) hf (Nat.not_le.mpr hk)
 have hp (q:P (K:=K) (ι:=ι)) (k:ℕ):
     (DirectSum.decompose (homogeneousSubmodule ι K) q k:P (K:=K) (ι:=ι))=homogeneousComponent k q:=
   ZaU inferInstance q k
 simpa only [hp] using h
lemma grade_mul {f a:P (K:=K) (ι:=ι)} {e k:ℕ}
 (hf:f.IsHomogeneous e) (ha:a∈grade k):f*a∈grade (e+k):=hf.mul ha
lemma ZlD {J:Ideal (P (K:=K) (ι:=ι))} (hJ:HomIdeal J)
   {f:P (K:=K) (ι:=ι)} {e:ℕ} (hf:f.IsHomogeneous e) (k:ℕ):
   idealGrade (J⊔Ideal.span {f}) (e+k)=idealGrade J (e+k)⊔(grade k).map (mulLinear f):=by
 apply le_antisymm
 · rintro p ⟨hp,hpk⟩
   obtain ⟨j,hj,r,hr,hsum⟩:=Submodule.mem_sup.mp hp
   obtain ⟨q,rfl⟩:=Ideal.mem_span_singleton'.mp hr
   have hpe:p=homogeneousComponent (e+k) p:=(homogeneousComponent_of_mem hpk).trans (by simp) |>.symm
   rw [hpe,←hsum,map_add,mul_comm q,ZiE hf]
   refine Submodule.add_mem_sup ⟨hJ j hj (e+k),homogeneousComponent_isHomogeneous _ _⟩ ?_
   exact ⟨_,homogeneousComponent_isHomogeneous _ _,rfl⟩
 · refine sup_le (inf_le_inf_right _ (Submodule.restrictScalars_mono _ le_sup_left)) ?_
   rintro _ ⟨a,ha,rfl⟩
   exact ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a,mul_comm _ _⟩),grade_mul hf ha⟩
lemma ZlC {J:Ideal (P (K:=K) (ι:=ι))} {f:P (K:=K) (ι:=ι)} {e:ℕ}
   (hf:f.IsHomogeneous e) (k:ℕ):
   idealGrade J (e+k)⊓(grade k).map (mulLinear f)=
     (idealGrade (colon J f) k).map (mulLinear f):=by
 apply le_antisymm
 · rintro p ⟨⟨hpJ,-⟩,a,ha,rfl⟩
   exact ⟨a,⟨hpJ,ha⟩,rfl⟩
 · rintro _ ⟨a,⟨haJ,ha⟩,rfl⟩
   exact ⟨⟨haJ,grade_mul hf ha⟩,a,ha,rfl⟩
lemma ZkG {f:P (K:=K) (ι:=ι)} (hf:f≠0) (U:Submodule K (P (K:=K) (ι:=ι)))
   [FiniteDimensional K U]:finrank K (U.map (mulLinear f))=finrank K U:=by
 have hinj:Function.Injective (mulLinear f):=fun a b h => mul_left_cancel₀ hf h
 exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U).symm
lemma ZeL (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):
   finrank K (idealGrade J k)≤finrank K (grade (K:=K) (ι:=ι) k):=
 Submodule.finrank_mono inf_le_right
lemma Zms {J:Ideal (P (K:=K) (ι:=ι))} (hJ:HomIdeal J)
   {f:P (K:=K) (ι:=ι)} {e:ℕ} (hf:f.IsHomogeneous e) (hf0:f≠0) (k:ℕ):
   hilbert J (e+k)=hilbert (J⊔Ideal.span {f}) (e+k)+hilbert (colon J f) k:=by
 unfold hilbert
 have h1:=Submodule.finrank_sup_add_finrank_inf_eq
   (idealGrade J (e+k)) ((grade (K:=K) (ι:=ι) k).map (mulLinear f))
 rw [←ZlD hJ hf k,ZlC hf k,ZkG hf0,ZkG hf0] at h1
 have h2:=ZeL (J⊔Ideal.span {f}) (e+k)
 have h3:=ZeL (colon J f) k
 have h4:=ZeL J (e+k)
 omega
lemma ZgM (J:Ideal (P (K:=K) (ι:=ι))) (f:P (K:=K) (ι:=ι))
   (hreg:∀q,f*q∈J→q∈J):colon J f=J:=by
 ext q
 exact ⟨hreg q,fun h => J.mul_mem_left f h⟩
lemma ZkO {J:Ideal (P (K:=K) (ι:=ι))} (hJ:HomIdeal J)
   {f:P (K:=K) (ι:=ι)} {e:ℕ} (hf:f.IsHomogeneous e) (hf0:f≠0)
   (hreg:∀q,f*q∈J→q∈J) (k:ℕ):
   hilbert J (e+k)=hilbert (J⊔Ideal.span {f}) (e+k)+hilbert J k:=by
 simpa only [ZgM J f hreg] using Zms hJ hf hf0 k
lemma Zmt {κ:Type*} (f:κ→P (K:=K) (ι:=ι))
   (hf:∀i,∃d,(f i).IsHomogeneous d):HomIdeal (Ideal.span (Set.range f)):=by
 letI:GradedAlgebra (homogeneousSubmodule ι K):=MvPolynomial.gradedAlgebra
 have hstock:(Ideal.span (Set.range f)).IsHomogeneous (homogeneousSubmodule ι K):=by
   apply Ideal.homogeneous_span
   rintro p ⟨i,rfl⟩
   exact hf i
 intro p hp k
 exact MvPolynomial.homogeneousComponent_mem_of_mem hstock hp k
lemma ZaG (J:Ideal (P (K:=K) (ι:=ι))) (hJ:HomIdeal J)
   (u p:P (K:=K) (ι:=ι)) (hu:MvPolynomial.coeff 0 u≠0) (hup:u*p∈J):p∈J:=by
 classical
 have hU:u=homogeneousComponent 0 u+
     ∑e∈(Finset.range (u.totalDegree+1)).erase 0,homogeneousComponent e u:=by
   symm
   exact (Finset.add_sum_erase (Finset.range (u.totalDegree+1))
     (fun e => homogeneousComponent e u) (Finset.mem_range.mpr (Nat.succ_pos _))).trans
       (sum_homogeneousComponent u)
 have hgrades:∀n,homogeneousComponent n p∈J:=by
   intro n
   induction n using Nat.strong_induction_on with
   | h n ih =>
     have heq:=congrArg (fun q:P (K:=K) (ι:=ι) => homogeneousComponent n (q*p)) hU
     simp only [add_mul,Finset.sum_mul,map_add,map_sum,
       homogeneousComponent_zero,homogeneousComponent_C_mul] at heq
     have hsum:(∑e∈(Finset.range (u.totalDegree+1)).erase 0,
         homogeneousComponent n (homogeneousComponent e u*p))∈J:=by
       apply J.sum_mem
       intro e he
       have he0:e≠0:=(Finset.mem_erase.mp he).1
       by_cases hen:e≤n
       · have hid:=ZiE (homogeneousComponent_isHomogeneous e u) p (n-e)
         rw [show e+(n-e)=n by omega] at hid
         rw [hid]
         exact J.mul_mem_left _ (ih (n-e) (by omega))
       · rw [ZgN (homogeneousComponent_isHomogeneous e u) p (Nat.lt_of_not_ge hen)]
         exact J.zero_mem
     have hprod:C (MvPolynomial.coeff 0 u)*homogeneousComponent n p∈J:=by
       apply (J.add_mem_iff_left hsum).mp
       rw [←heq]
       exact hJ (u*p) hup n
     have hunit:IsUnit (C (MvPolynomial.coeff 0 u):P (K:=K) (ι:=ι)):=
       (isUnit_iff_ne_zero.mpr hu).map (MvPolynomial.C:K→+*P (K:=K) (ι:=ι))
     exact (J.unit_mul_mem_iff_mem hunit).mp hprod
 rw [←sum_homogeneousComponent p]
 exact J.sum_mem (fun n _ => hgrades n)
end ZbT
namespace ZbT
open MvPolynomial
variable {K ι:Type*} [Field K] [Fintype ι]
lemma ZcD (M:Submonoid (P (K:=K) (ι:=ι)))
   (hM:∀u∈M,MvPolynomial.coeff 0 u≠0) (S:Type*) [CommRing S]
   [Algebra (P (K:=K) (ι:=ι)) S] [IsLocalization M S]
   (J:Ideal (P (K:=K) (ι:=ι))) (hJ:HomIdeal J) (p:P (K:=K) (ι:=ι)):
   algebraMap (P (K:=K) (ι:=ι)) S p∈J.map (algebraMap (P (K:=K) (ι:=ι)) S)↔p∈J:=by
 rw [IsLocalization.algebraMap_mem_map_algebraMap_iff M S]
 exact ⟨fun ⟨u,hu,hup⟩ => ZaG J hJ u p (hM u hu) hup,
   fun hp => ⟨1,M.one_mem,by simpa only [one_mul] using hp⟩⟩
lemma ZjR (M:Submonoid (P (K:=K) (ι:=ι)))
   (hM:∀u∈M,MvPolynomial.coeff 0 u≠0) (S:Type*) [CommRing S]
   [Algebra (P (K:=K) (ι:=ι)) S] [IsLocalization M S]
   (J:Ideal (P (K:=K) (ι:=ι))) (hJ:HomIdeal J) (f:P (K:=K) (ι:=ι))
   (hreg:∀q:S,algebraMap (P (K:=K) (ι:=ι)) S f*q∈
     J.map (algebraMap (P (K:=K) (ι:=ι)) S)→
     q∈J.map (algebraMap (P (K:=K) (ι:=ι)) S)):∀q,f*q∈J→q∈J:=by
 intro q hq
 apply (ZcD M hM S J hJ q).mp
 apply hreg
 rw [←map_mul]
 exact Ideal.mem_map_of_mem _ hq
end ZbT
namespace Zew
open scoped BigOperators
lemma Zka:∀(n:ℕ) (f:Fin n→ℕ),StrictMono f→∀i,i.val≤f i
 | 0,f,hf,i => Fin.elim0 i
 | n+1,f,hf,i => by
   let g:Fin n→ℕ:=fun j => f j.succ-1
   have hpos (j:Fin n):0< f j.succ:=
     lt_of_le_of_lt (Nat.zero_le (f 0)) (hf (by simp))
   have hg:StrictMono g:=by
     intro a b hab
     have ht:=hf (Fin.succ_lt_succ_iff.mpr hab)
     have hp:=hpos a
     dsimp [g]
     omega
   refine Fin.cases (Nat.zero_le _) (fun j => ?_) i
   have h:=Zka n g hg j
   have hp:=hpos j
   dsimp [g] at h
   change j.val+1≤f j.succ
   omega
lemma sum_odds (n:ℕ):(∑i:Fin n,(2*i.val+1))=n*n:=by
 induction n with
 | zero => simp
 | succ n ih =>
   simp only [Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,ih]
   ring
lemma ZjA (n:ℕ) (b:Fin n→ℕ) (hb:Function.Injective b):
   n*n≤∑i:Fin n,(2*b i+1):=by
 classical
 let S:=Finset.univ.image b
 have hS:S.card=n:=by
   simpa only [S,Finset.card_univ,Fintype.card_fin] using
     (Finset.card_image_of_injective Finset.univ hb)
 let e:=S.orderIsoOfFin hS
 let eb:Fin n ≃ S:=Equiv.ofBijective
   (fun i => ⟨b i,Finset.mem_image_of_mem b (Finset.mem_univ i)⟩)
   ⟨fun i j hij => hb (congrArg Subtype.val hij),by
     intro x
     obtain ⟨i,hi,hix⟩:=Finset.mem_image.mp x.property
     exact ⟨i,Subtype.ext hix⟩⟩
 have hmono : StrictMono (fun i : Fin n => (e i : ℕ)) :=
   (show StrictMono (fun x:S => (x:ℕ)) from fun _ _ h => h).comp e.strictMono
 have hsum:(∑i:Fin n,(2*(e i:ℕ)+1))=∑i:Fin n,(2*b i+1):=by
   exact (Equiv.sum_comp e.toEquiv (fun x : S => 2*(x:ℕ)+1)).trans
     (Equiv.sum_comp eb (fun x:S => 2*(x:ℕ)+1)).symm
 calc
   n*n=∑i:Fin n,(2*i.val+1):=(sum_odds n).symm
   _ ≤ ∑ i : Fin n,(2*(e i : ℕ)+1) := Finset.sum_le_sum (fun i _ => by
     have h:=Zka n (fun i => (e i:ℕ)) hmono i
     omega)
   _=_:=hsum
end Zew
namespace ZaM
open Matrix
variable {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
lemma Zhh (A W:Matrix ι ι R) (u v:ι→R) (a:R) (p:ι)
   (hp:v p=1) (hA:∀i j,A i j=u i*v j+a*W i j):
   a^(Fintype.card ι-1)∣A.det:=by
 let W':Matrix ι ι R:=fun i j => W i j-v j*W i p
 let B:Matrix ι ι R:=(a•W').updateCol p (fun i => A i p)
 let c:ι→R:=fun j => if j=p then 0 else v j
 have hc:c p=0:=by simp only [c,if_pos rfl]
 have hcol (j:ι):B j p=A j p:=by
   simp only [B,Matrix.updateCol_self]
 have hrows:∀i j,A.transpose i j=B.transpose i j+c i*B.transpose p j:=by
   intro i j
   change A j i=B j i+c i*B j p
   by_cases hi:i=p
   · subst i
     rw [hcol,hc,zero_mul,add_zero]
   · have hb:B j i=a*(W j i-v i*W j p):=by
       dsimp only [B]
       rw [Matrix.updateCol_apply,if_neg hi]
       rfl
     have hci:c i=v i:=if_neg hi
     rw [hb,hcol,hci,hA j i,hA j p,hp]
     ring
 have hdet:A.det=B.det:=by
   simpa only [Matrix.det_transpose] using
     (Matrix.det_eq_of_forall_row_eq_smul_add_const c p hc hrows)
 refine ⟨(W'.updateCol p (fun i => A i p)).det,?_⟩
 rw [hdet]
 exact Matrix.det_updateCol_smul_left W' p a (fun i => A i p)
end ZaM
open scoped BigOperators
namespace Zan
open MvPolynomial
variable {K ι:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
noncomputable def scaleVars (s:ι→K):MvPolynomial ι K→ₐ[K] MvPolynomial ι K:=
 MvPolynomial.aeval (fun i => C (s i)*X i)
lemma Zmc (s:ι→K) (d:ι→₀ ℕ) (r:K):
   scaleVars s (monomial d r)=monomial d (r*∏i,s i^(d i)):=by
 classical
 rw [scaleVars,aeval_monomial,monomial_eq,
   Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
   Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
 change C r*(∏i,(C (s i)*X i)^d i)=C (r*∏i,s i^d i)*(∏i,X i^d i)
 simp_rw [mul_pow,←map_pow]
 rw [Finset.prod_mul_distrib,←map_prod,C_mul]
 ring
lemma coeff_scale (s:ι→K) (p:MvPolynomial ι K) (d:ι→₀ ℕ):
   coeff d (scaleVars s p)=coeff d p*(∏i,s i^(d i)):=by
 classical
 induction p using MvPolynomial.induction_on' with
 | monomial e r =>
   rw [Zmc]
   by_cases h:e=d
   · subst e
     simp only [coeff_monomial,ite_true]
   · simp [coeff_monomial,h]
 | add p q hp hq => simp only [map_add,coeff_add,hp,hq,add_mul]
noncomputable def flip (i:ι):MvPolynomial ι K→ₐ[K] MvPolynomial ι K:=
 scaleVars (fun j => if j=i then-1 else 1)
lemma coeff_flip (p:MvPolynomial ι K) (d:ι→₀ ℕ) (i:ι):
   coeff d (flip i p)=coeff d p*(-1)^(d i):=by
 classical
 rw [flip,coeff_scale]
 congr 1
 rw [Finset.prod_eq_single i]
 · simp
 · intro j hj hji
   simp [hji]
 · simp
lemma odd_of_flip (p:MvPolynomial ι K) (d:ι→₀ ℕ)
   (hflip:∀i,flip i p=-p) (hd:coeff d p≠0) (i:ι):Odd (d i):=by
 have h:=congrArg (coeff d) (hflip i)
 rw [coeff_flip,coeff_neg] at h
 have hpow:(-1:K)^(d i)=-1:=by
   apply (mul_left_cancel₀ hd)
   simpa only [mul_neg_one] using h
 exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).mp hpow
lemma Zed (d:ι→₀ ℕ) (i j:ι) (hij:d i=d j):
   d.mapDomain (Equiv.swap i j)=d:=by
 ext k
 obtain ⟨l,rfl⟩:=(Equiv.swap i j).surjective k
 rw [Finsupp.mapDomain_apply (Equiv.swap i j).injective]
 by_cases hli:l=i
 · subst l
   simp [hij]
 · by_cases hlj:l=j
   · subst l
     simp [hij]
   · simp [Equiv.swap_apply_of_ne_of_ne hli hlj]
lemma ZjB (p:MvPolynomial ι K) (d:ι→₀ ℕ)
   (hswap:∀i j,i≠j→ rename (Equiv.swap i j) p=-p) (hd:coeff d p≠0):
   Function.Injective d:=by
 intro i j hij
 by_contra hne
 have h:=congrArg (coeff d) (hswap i j hne)
 have hc:coeff d (rename (Equiv.swap i j) p)=coeff d p:=by
   simpa only [Zed d i j hij] using
     (coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective p d)
 rw [hc,coeff_neg] at h
 apply hd
 have ht:(2:K)*coeff d p=0:=by linear_combination h
 exact (mul_eq_zero.mp ht).resolve_left (by norm_num)
lemma degree_lower (n:ℕ) (p:MvPolynomial (Fin n) K) (d:Fin n→₀ ℕ)
   (hflip:∀i,flip i p=-p)
   (hswap:∀i j,i≠j→ rename (Equiv.swap i j) p=-p)
   (hd:coeff d p≠0):n*n≤d.sum (fun _ e => e):=by
 classical
 have hodds:=fun i => odd_of_flip p d hflip hd i
 choose b hb using hodds
 have hbinj:Function.Injective b:=by
   intro i j hij
   apply ZjB p d hswap hd
   rw [hb i,hb j,hij]
 have hsum:=Zew.ZjA n b hbinj
 rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
 simpa only [hb] using hsum
end Zan
namespace Zfw
open scoped BigOperators
variable {K M G:Type*} [CommRing K] [AddCommGroup M] [Module K M] [Fintype G]
lemma Zlr (a:G→K) (v:G→M) (D:M→ₗ[K] M) (e:G ≃ G)
   (hD:∀g,D (v g)=v (e g)) (ha:∀g,a (e g)=-(a g)):
   D (∑g,a g•v g)=-(∑g,a g•v g):=by
 simp only [map_sum,map_smul,hD]
 calc
   (∑g,a g•v (e g))=∑g,-(a (e g)•v (e g)):=by
     apply Finset.sum_congr rfl
     intro g hg
     rw [ha,neg_smul,neg_neg]
   _=-(∑g,a g•v g):=by
     rw [Finset.sum_neg_distrib]
     exact congrArg (fun x:M => -x) (Equiv.sum_comp e (fun g => a g•v g))
end Zfw
namespace Zan
open MvPolynomial
open scoped BigOperators
variable {K ι:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
noncomputable def ZmU (s:ι→ℤˣ):K:=∏i,((s i:ℤ):K)
noncomputable def unitAction (s:ι→ℤˣ):MvPolynomial ι K→ₐ[K] MvPolynomial ι K:=
 scaleVars (fun i => ((s i:ℤ):K))
noncomputable def signAlt (p:MvPolynomial ι K):MvPolynomial ι K:=
 ∑s:ι→ℤˣ,ZmU (K:=K) s•unitAction (K:=K) s p
lemma Zjh (s t:ι→ℤˣ):
   ZmU (K:=K) (s*t)=ZmU (K:=K) s*ZmU (K:=K) t:=by
 simp only [ZmU,Pi.mul_apply,Units.val_mul,Int.cast_mul,Finset.prod_mul_distrib]
lemma Zgv (i:ι):
   ZmU (K:=K) (Pi.mulSingle i (-1:ℤˣ))=-1:=by
 classical
 unfold ZmU
 rw [Finset.prod_eq_single i]
 · simp
 · intro j hj hji
   simp [Pi.mulSingle_apply,hji]
 · simp
lemma ZkJ (i:ι) (s:ι→ℤˣ) (p:MvPolynomial ι K):
   flip i (unitAction s p)=unitAction (Pi.mulSingle i (-1:ℤˣ)*s) p:=by
 classical
 have h:(flip (K:=K) i).comp (unitAction (K:=K) s)=
     unitAction (K:=K) (Pi.mulSingle i (-1:ℤˣ)*s):=by
   ext j
   by_cases hji:j=i
   · subst j
     simp [flip,unitAction,scaleVars,Pi.mulSingle_apply]
   · simp [flip,unitAction,scaleVars,Pi.mulSingle_apply,hji]
 exact congrArg (fun F:MvPolynomial ι K→ₐ[K] MvPolynomial ι K => F p) h
lemma flip_signAlt (i:ι) (p:MvPolynomial ι K):flip i (signAlt p)=-(signAlt p):=by
 classical
 unfold signAlt
 apply Zfw.Zlr (ZmU (K:=K))
   (fun s:ι→ℤˣ => unitAction s p) (flip i).toLinearMap
   (Equiv.mulLeft (Pi.mulSingle i (-1:ℤˣ)))
 · intro s
   exact ZkJ i s p
 · intro s
   change ZmU (K:=K) (Pi.mulSingle i (-1:ℤˣ)*s)=-(ZmU s)
   rw [Zjh,Zgv,neg_one_mul]
noncomputable def ZmG (s:Equiv.Perm ι):K:=((s.sign:ℤ):K)
noncomputable def permAlt (p:MvPolynomial ι K):MvPolynomial ι K:=
 ∑s:Equiv.Perm ι,ZmG (K:=K) s•rename s p
noncomputable def alternant (p:MvPolynomial ι K):MvPolynomial ι K:=permAlt (signAlt p)
lemma swap_permAlt (i j:ι) (hij:i≠j) (p:MvPolynomial ι K):
   rename (Equiv.swap i j) (permAlt p)=-(permAlt p):=by
 classical
 unfold permAlt
 apply Zfw.Zlr (ZmG (K:=K))
   (fun s:Equiv.Perm ι => rename s p) (rename (Equiv.swap i j)).toLinearMap
   (Equiv.mulLeft (Equiv.swap i j))
 · intro s
   change rename (Equiv.swap i j) (rename s p)=rename ((Equiv.swap i j)*s) p
   simpa only [Equiv.Perm.coe_mul] using
     (MvPolynomial.rename_rename s (Equiv.swap i j) p)
 · intro s
   change ZmG (K:=K) ((Equiv.swap i j)*s)=-(ZmG (K:=K) s)
   simp only [ZmG,Equiv.Perm.sign_mul,
     Equiv.Perm.sign_swap hij,Units.val_mul,Units.val_neg,Units.val_one,
     Int.cast_mul,Int.cast_neg,Int.cast_one,neg_one_mul]
lemma flip_rename (i:ι) (s:Equiv.Perm ι) (p:MvPolynomial ι K):
   flip i (rename s p)=rename s (flip (s.symm i) p):=by
 classical
 have h:(flip (K:=K) i).comp (rename (R:=K) s)=
     (rename (R:=K) s).comp (flip (K:=K) (s.symm i)):=by
   ext j
   by_cases hj:j=s.symm i
   · subst j
     simp [flip,scaleVars]
   · have hs:s j≠i:=by
       intro he
       exact hj (by simpa only [s.symm_apply_apply] using congrArg s.symm he)
     simp [flip,scaleVars,hj,hs]
 exact congrArg (fun F:MvPolynomial ι K→ₐ[K] MvPolynomial ι K => F p) h
lemma Zlv (i:ι) (p:MvPolynomial ι K):
   flip i (alternant p)=-(alternant p):=by
 simp only [alternant,permAlt,map_sum,map_smul,flip_rename,flip_signAlt,
   map_neg,smul_neg,Finset.sum_neg_distrib]
lemma Zmd (i j:ι) (hij:i≠j) (p:MvPolynomial ι K):
   rename (Equiv.swap i j) (alternant p)=-(alternant p):=
 swap_permAlt i j hij _
lemma Zfo (f p:MvPolynomial ι K)
   (hf:∀s:ι→ℤˣ,unitAction s f=f):signAlt (f*p)=f*signAlt p:=by
 simp only [signAlt,map_mul,hf,Finset.mul_sum,mul_smul_comm]
lemma Zff (f p:MvPolynomial ι K)
   (hf:∀s:Equiv.Perm ι,rename s f=f):permAlt (f*p)=f*permAlt p:=by
 simp only [permAlt,map_mul,hf,Finset.mul_sum,mul_smul_comm]
lemma Zdc (f p:MvPolynomial ι K)
   (hs:∀s:ι→ℤˣ,unitAction s f=f)
   (hp:∀s:Equiv.Perm ι,rename s f=f):alternant (f*p)=f*alternant p:=by
 rw [alternant,Zfo f p hs,Zff f _ hp]
 rfl
lemma ZdS (n:ℕ) (p:MvPolynomial (Fin n) K) (d:Fin n→₀ ℕ)
   (hd:coeff d (alternant p)≠0):n*n≤d.sum (fun _ e => e):=
 degree_lower n (alternant p) d (fun i => Zlv i p)
   (fun i j hij => Zmd i j hij p) hd
end Zan
namespace Zan
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma Zy (n:ℕ)
   (beta:Fin n→₀ ℕ) (hbeta:(∑i,beta i)=n*n)
   (f p:MvPolynomial (Fin n) K) (hf:coeff 0 f=0)
   (hs:∀s:Fin n→ℤˣ,unitAction s f=f)
   (hp:∀s:Equiv.Perm (Fin n),rename s f=f):
   coeff beta (alternant (f*p))=0:=by
 classical
 rw [Zdc f p hs hp,coeff_mul]
 apply Finset.sum_eq_zero
 intro uv huv
 rcases uv with ⟨u,v⟩
 have huv':u+v=beta:=Finset.HasAntidiagonal.mem_antidiagonal.mp huv
 by_cases hv:coeff v (alternant p)=0
 · rw [hv,mul_zero]
 · have hvdeg:n*n≤∑i,v i:=by
     have h:=ZdS n p v hv
     rw [Finsupp.sum_fintype v (fun (_:Fin n) (e:ℕ) => e) (fun _ => rfl)] at h
     exact h
   have hsum:(∑i,u i)+(∑i,v i)=n*n:=by
     rw [←Finset.sum_add_distrib]
     have he:=congrArg (fun d:Fin n→₀ ℕ => ∑i,d i) huv'
     simpa only [Finsupp.add_apply,hbeta] using he
   have hu:(∑i,u i)=0:=by omega
   have hu0:u=0:=by
     ext i
     have hle:u i≤∑j,u j:=Finset.single_le_sum
       (fun j _ => Nat.zero_le (u j)) (Finset.mem_univ i)
     change u i=0
     omega
   rw [hu0,hf,zero_mul]
noncomputable def ZmS {ι:Type*} [Fintype ι] [DecidableEq ι]:
   MvPolynomial ι K→ₗ[K] MvPolynomial ι K:=
 ∑s:ι→ℤˣ,ZmU (K:=K) s•(unitAction (K:=K) s).toLinearMap
noncomputable def ZmE {ι:Type*} [Fintype ι] [DecidableEq ι]:
   MvPolynomial ι K→ₗ[K] MvPolynomial ι K:=
 ∑s:Equiv.Perm ι,ZmG (K:=K) s•(rename (R:=K) s).toLinearMap
noncomputable def Zkt {ι:Type*} [Fintype ι] [DecidableEq ι]:
   MvPolynomial ι K→ₗ[K] MvPolynomial ι K:=
 ZmE.comp ZmS
@[simp] lemma alternantLinear_apply {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:MvPolynomial ι K):Zkt p=alternant p:=by
 simp only [Zkt,LinearMap.comp_apply,ZmS,ZmE,
   LinearMap.sum_apply,LinearMap.smul_apply,alternant,permAlt,signAlt,
   AlgHom.toLinearMap_apply]
end Zan
namespace ZcS
open scoped BigOperators
variable {K B E:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup E] [Module B E] [Module K E] [IsScalarTower K B E]
variable {m:ℕ}
noncomputable def stage (I:Submodule B E) (b:Module.Basis (Fin m) B E) (k:ℕ):Submodule B E:=
 I⊔Submodule.span B (b '' {j:Fin m | k≤j.val})
lemma stage_zero (I:Submodule B E) (b:Module.Basis (Fin m) B E):stage I b 0=⊤:=by
 rw [stage,show b '' {j:Fin m | 0≤j.val}=Set.range b by
   ext x; simp only [Set.mem_image,Set.mem_setOf_eq,Set.mem_range,Nat.zero_le,true_and]]
 rw [b.span_eq,sup_top_eq]
lemma stage_last (I:Submodule B E) (b:Module.Basis (Fin m) B E):stage I b m=I:=by
 have hs:{j:Fin m | m≤j.val}=∅:=by
   ext j
   simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_le]
   exact j.isLt
 rw [stage,hs,Set.image_empty,Submodule.span_empty,sup_bot_eq]
lemma stage_step (I:Submodule B E) (b:Module.Basis (Fin m) B E)
   (k:ℕ) (hk:k< m):
   stage I b k=stage I b (k+1)⊔Submodule.span B {b ⟨k,hk⟩}:=by
 apply le_antisymm
 · refine sup_le (le_trans le_sup_left le_sup_left) (Submodule.span_le.mpr ?_)
   rintro x ⟨j,hj,rfl⟩
   change k≤j.val at hj
   by_cases he:j.val=k
   · have hje:j=⟨k,hk⟩:=Fin.ext he
     rw [hje]
     exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
   · apply Submodule.mem_sup_left
     apply Submodule.mem_sup_right
     exact Submodule.subset_span ⟨j,by change k+1≤j.val;omega,rfl⟩
 · refine sup_le ?_ ?_
   · exact sup_le le_sup_left (Submodule.span_le.mpr (by
       rintro x ⟨j,hj,rfl⟩
       change k+1≤j.val at hj
       exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,by change k≤j.val;omega,rfl⟩)))
   · apply Submodule.span_le.mpr
     intro x hx
     rcases Set.mem_singleton_iff.mp hx with rfl
     exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k,hk⟩,by change k≤k;exact le_rfl,rfl⟩)
noncomputable def sectorDim (I:Submodule B E) (b:Module.Basis (Fin m) B E) (k:ℕ):ℕ:=
 if hk:k< m then Module.finrank K (B⧸LinearMap.ker
   (Zev.ZjU (stage I b (k+1)) (b ⟨k,hk⟩))) else 0
lemma ZhU (I:Submodule B E) (b:Module.Basis (Fin m) B E)
   (hf:∀(k:ℕ) (hk:k< m),Module.Finite K (B⧸LinearMap.ker
     (Zev.ZjU (stage I b (k+1)) (b ⟨k,hk⟩)))):
   Module.Finite K (E⧸I)∧
     Module.finrank K (E⧸I)=∑k∈Finset.range m,sectorDim (K:=K) I b k:=by
 classical
 have h:∀k,k≤ m→Module.Finite K (E⧸stage I b k)∧
     Module.finrank K (E⧸stage I b k)=∑j∈Finset.range k,sectorDim (K:=K) I b j:=by
   intro k
   induction k with
   | zero =>
     intro hk
     rw [stage_zero]
     exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩
   | succ k ih =>
     intro hk
     have hkm:k< m:=Nat.lt_of_succ_le hk
     obtain ⟨hprev,hprevdim⟩:=ih (Nat.le_of_succ_le hk)
     let S:=stage I b (k+1)
     let v:=b ⟨k,hkm⟩
     have he:S⊔Submodule.span B {v}=stage I b k:=(stage_step I b k hkm).symm
     letI:Module.Finite K (E⧸(S⊔Submodule.span B {v})):=by rw [he];exact hprev
     letI:Module.Finite K (B⧸LinearMap.ker (Zev.ZjU S v)):=hf k hkm
     have hnext:=Zev.finite_step (K:=K) S v
     refine ⟨hnext,?_⟩
     calc
       Module.finrank K (E⧸stage I b (k+1))=
           Module.finrank K (E⧸(S⊔Submodule.span B {v}))+Module.finrank K
             (B⧸LinearMap.ker (Zev.ZjU S v)):=
         Zev.finrank_step (K:=K) S v
       _=Module.finrank K (E⧸stage I b k)+sectorDim (K:=K) I b k:=by
         rw [he,sectorDim,dif_pos hkm]
       _=(∑j∈Finset.range k,sectorDim (K:=K) I b j)+sectorDim (K:=K) I b k:=by rw [hprevdim]
       _=∑j∈Finset.range (k+1),sectorDim (K:=K) I b j:=(Finset.sum_range_succ _ _).symm
 have hm:=h m le_rfl
 rw [stage_last I b] at hm
 exact hm
end ZcS
namespace Znb
open Finset Colex
variable {ι:Type*} [LinearOrder ι] [DecidableEq ι]
lemma ZjI (U S:Finset ι) (k j:ι)
   (hUS:toColex U≤toColex S) (hS:∀a∈S,a< k) (hjk:j≤k):
   toColex (insert j U)≤toColex (insert k S):=by
 have hU:=Finset.Colex.forall_lt_mono hUS hS
 have hkU:k∉U:=fun h => (lt_irrefl k) (hU k h)
 have hkS:k∉S:=fun h => (lt_irrefl k) (hS k h)
 rcases hjk.lt_or_eq with hjk|hejk
 · apply le_of_lt
   apply Zfq (insert j U) (insert k S) k (by simp)
     (by simp only [Finset.mem_insert,not_or];exact ⟨hjk.ne.symm,hkU⟩)
   intro a ha hat
   rcases Finset.mem_insert.mp ha with rfl|ha
   · exact hjk
   · exact hU a ha
 · subst j
   rcases hUS.lt_or_eq with hlt|heq
   · have h:=Zim U S {k} (Finset.disjoint_singleton_right.mpr hkU)
       (Finset.disjoint_singleton_right.mpr hkS) hlt
     simpa only [Finset.union_singleton] using h.le
   · have he:=toColex.injective heq
     rw [he]
lemma ZaA (S W:Finset ι) (k j:ι)
   (hS:∀a∈S,a< k) (hjk:j≤k) (hjW:j∈W)
   (hW:toColex (insert k S)< toColex W):
   toColex S< toColex (W.erase j):=by
 by_contra hn
 have h:=ZjI (W.erase j) S k j (le_of_not_gt hn) hS hjk
 rw [Finset.insert_erase hjW] at h
 exact (not_le_of_gt hW) h
lemma Zdg (S:Finset ι) (k j:ι)
   (hS:∀a∈S,a< k) (hjk:j< k):
   toColex S< toColex ((insert k S).erase j):=by
 apply Zfq S ((insert k S).erase j) k
   (Finset.mem_erase.mpr ⟨hjk.ne.symm,Finset.mem_insert_self k S⟩)
   (fun h => (lt_irrefl k) (hS k h))
 intro a ha hat
 exact hS a ha
end Znb
end Zbl
section ZdH
universe u v
variable {R:Type u} [CommRing R]
open CategoryTheory Abelian RingTheory.Sequence IsLocalRing
open scoped Pointwise
section Zgz
variable [Small.{v} R]
lemma Zbi (M N:ModuleCat.{v} R) (x:R) (reg:IsSMulRegular M x)
   (mem:x∈Module.annihilator R N) {a b:ℕ} (h:a+1=b):
   Function.Surjective (reg.smulShortComplex_shortExact.extClass.postcomp N h):=by
 have epi:=(Ext.covariant_sequence_exact₁' N reg.smulShortComplex_shortExact a b h).epi_f
   (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator mem b)
 exact (AddCommGrpCat.epi_iff_surjective _).mp epi
lemma ZH (M N:ModuleCat.{v} R) {rs:List R}
   (reg:IsWeaklyRegular M rs) (mem:∀r∈rs,r∈Module.annihilator R N)
   (n:ℕ) (hn:n < rs.length):Subsingleton (Ext N M n):=by
 induction n generalizing M rs with
 | zero =>
   match rs with
   | [] => simp at hn
   | a :: rs' =>
     simp only [List.mem_cons,forall_eq_or_imp] at mem
     rw [Ext.homEquiv₀.subsingleton_congr,ModuleCat.homEquiv.subsingleton_congr]
     exact IsSMulRegular.linearMap_subsingleton_of_mem_annihilator
       ((isWeaklyRegular_cons_iff _ _ _).mp reg).1 mem.1
 | succ n ih =>
   match rs with
   | [] => simp at hn
   | a :: rs' =>
     simp only [List.length_cons,add_lt_add_iff_right] at hn
     have reg':=(isWeaklyRegular_cons_iff _ _ _).mp reg
     have mem':=mem
     simp only [List.mem_cons,forall_eq_or_imp] at mem'
     have:Subsingleton (Ext N (M.smulShortComplex a).X₃ n):=
       ih (ModuleCat.of R (QuotSMulTop a M)) reg'.2 mem'.2 hn
     exact (Zbi M N a reg'.1 mem'.1 (rfl:n+1=n+1)).subsingleton
lemma ZZ (M N:ModuleCat.{v} R) (x:R) (reg:IsSMulRegular M x)
   (mem:x∈Module.annihilator R N) {a b:ℕ} (h:a+1=b)
   {rs:List R} (reg':IsWeaklyRegular M rs) (mem':∀r∈rs,r∈Module.annihilator R N)
   (ltlen:a < rs.length):
   Function.Bijective (reg.smulShortComplex_shortExact.extClass.postcomp N h):=by
 refine ⟨?_,Zbi M N x reg mem h⟩
 have:Subsingleton (Ext N (M.smulShortComplex x).X₂ a):=
   ZH M N reg' mem' a ltlen
 have mono:=(Ext.covariant_sequence_exact₃' N reg.smulShortComplex_shortExact a b h).mono_g
   (Limits.IsZero.eq_zero_of_src (AddCommGrpCat.isZero_of_subsingleton _) _)
 exact (AddCommGrpCat.mono_iff_injective _).mp mono
noncomputable def ZaN (M N:ModuleCat.{v} R) {rs:List R}
   (reg:IsWeaklyRegular M rs) (mem:∀r∈rs,r∈Module.annihilator R N):
   (N→ₗ[R] M⧸(Ideal.ofList rs•⊤:Submodule R M))→ₗ[R] Ext N M rs.length:=
 match rs with
 | [] => List.length_nil ▸
   ((Submodule.quotEquivOfEqBot (Ideal.ofList [] • ⊤ : Submodule R M) (by simp)).congrRight.trans
     (ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm)).toLinearMap
 | a :: rs' =>
   (((isWeaklyRegular_cons_iff _ a rs').mp
     reg).1.smulShortComplex_shortExact.extClass.postcompOfLinear R N
     (rs'.length_cons.symm)).comp
     ((ZaN (ModuleCat.of R (QuotSMulTop a M)) N
     ((isWeaklyRegular_cons_iff _ a rs').mp reg).2
     (fun r hr ↦ mem r (List.mem_cons_of_mem a hr))).comp
     (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M a rs').congrRight.toLinearMap)
lemma ZA (M N:ModuleCat.{v} R) {rs:List R}
   (reg:IsWeaklyRegular M rs) (mem:∀r∈rs,r∈Module.annihilator R N):
   Function.Bijective (ZaN M N reg mem):=by
 match rs with
 | [] =>
   exact LinearEquiv.bijective _
 | a :: rs' =>
   simp only [List.length_cons,ZaN,ModuleCat.smulShortComplex,
     LinearMap.coe_comp]
   have reg':=(isWeaklyRegular_cons_iff _ _ _).mp reg
   have mem':=mem
   simp only [List.mem_cons,forall_eq_or_imp] at mem'
   exact (ZZ M N a reg'.1 mem'.1
       (rs'.length_cons (a:=a)).symm reg mem (by simp)).comp
     ((ZA
       (ModuleCat.of R (QuotSMulTop a M)) N reg'.2 mem'.2).comp
         (LinearEquiv.bijective _))
noncomputable def Zad (M N:ModuleCat.{v} R) {rs:List R}
   (reg:IsWeaklyRegular M rs) (mem:∀r∈rs,r∈Module.annihilator R N):
   Ext N M rs.length ≃ₗ[R] (N→ₗ[R] M⧸(Ideal.ofList rs•⊤:Submodule R M)):=
 (LinearEquiv.ofBijective (ZaN M N reg mem)
   (ZA M N reg mem)).symm
end Zgz
section ZgA
variable [Small.{v} R]
class Ideal.isIrreducible (I:Ideal R):Prop where
 irr:∀{J₁ J₂:Ideal R},J₁⊓J₂=I→(J₁=I∨J₂=I)
lemma Ideal.irreducible_iff_bot_irreducible (J:Ideal R):
   J.isIrreducible↔(⊥:Ideal (R⧸J)).isIrreducible:=by
 refine ⟨fun h ↦ ⟨fun {I₁ I₂} eq ↦ ?_⟩,fun h ↦ ⟨fun {I₁ I₂} eq ↦ ?_⟩⟩
 · have:I₁.comap (Ideal.Quotient.mk J)⊓I₂.comap (Ideal.Quotient.mk J)=J:=by
     rw [← Ideal.comap_inf,eq,← RingHom.ker_eq_comap_bot,mk_ker]
   rcases h.irr this with eq1|eq2
   · left
     rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective I₁,
       eq1,map_quotient_self]
   · right
     rw [← Ideal.map_comap_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective I₂,
       eq2,map_quotient_self]
 · have:I₁.map (Ideal.Quotient.mk J)⊓I₂.map (Ideal.Quotient.mk J)=⊥:=by
     apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
     rw [Ideal.comap_inf,Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
       Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,← RingHom.ker_eq_comap_bot,
       mk_ker]
     simp [← eq]
   rcases h.irr this with eq'|eq'
   <;> simp only [map_eq_bot_iff_le_ker,mk_ker] at eq'
   <;> simp [le_antisymm eq' (by simp [← eq])]
variable [IsLocalRing R]
variable (R) in
lemma Zal [IsArtinianRing R]:
   Nontrivial (R⧸maximalIdeal R→ₗ[R] R):=by
 have:maximalIdeal R∈associatedPrimes R R:=by
   apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
   rw [Module.annihilator_eq_bot.mpr inferInstance]
   exact (maximalIdeal R).mem_minimalPrimes_of_krullDimLE_zero
 rcases (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp this with ⟨_,f,hf⟩
 exact nontrivial_of_ne f 0 (LinearMap.ne_zero_of_injective hf)
lemma ZQ [IsArtinianRing R] {I:Ideal R} (ne:I≠⊥):
   ∃(f:(R⧸maximalIdeal R→ₗ[R] R)),Function.Injective f∧LinearMap.range f≤I:=by
 have:maximalIdeal R∈associatedPrimes R I:=by
   apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
   apply Ring.KrullDimLE.mem_minimalPrimes_iff_le_of_isPrime.mpr (IsLocalRing.le_maximalIdeal ?_)
   simp [Module.annihilator_eq_top_iff,Submodule.subsingleton_iff_eq_bot,ne]
 rcases (isAssociatedPrime_iff_exists_injective_linearMap _ _).mp this with ⟨_,f,hf⟩
 use I.subtype.comp f
 simpa [hf] using (le_of_le_of_eq (LinearMap.range_comp_le_range _ _) I.range_subtype)
lemma Ideal.bot_isIrreducible_iff_isPrincipal [IsArtinianRing R]:
   (⊥:Ideal R).isIrreducible↔(⊤:Submodule R (R⧸maximalIdeal R→ₗ[R] R)).IsPrincipal:=by
 have:=Zal R
 let:Field (R⧸maximalIdeal R):=Quotient.field (maximalIdeal R)
 refine ⟨fun irr ↦ ?_,fun ⟨f,hf⟩ ↦ ⟨fun {I₁ I₂} infI ↦ ?_⟩⟩
 · obtain ⟨f,fne0⟩:∃(f:(R⧸maximalIdeal R→ₗ[R] R)),f≠0:=exists_ne 0
   use f
   apply le_antisymm _ le_top
   intro g _
   rw [Submodule.mem_span_singleton]
   by_cases geq0:g=0
   · use 0
     simp [geq0]
   · obtain ⟨x,hx,xne0⟩:∃x∈LinearMap.range f⊓LinearMap.range g,x≠0:=by
       apply Submodule.exists_mem_ne_zero_of_ne_bot (irr.irr.mt ?_)
       simp [LinearMap.range_eq_bot,fne0,geq0]
     rcases Submodule.mem_inf.mp hx with ⟨⟨y,hy⟩,⟨z,hz⟩⟩
     have zne0:z≠0:=by
       by_contra eq0
       absurd xne0
       simp [← hz,eq0]
     rcases Ideal.Quotient.mk_surjective y with ⟨y',hy'⟩
     rcases Ideal.Quotient.mk_surjective z⁻¹ with ⟨z',hz'⟩
     use z' *y'
     ext
     simp only [LinearMap.coe_comp,Function.comp_apply,Submodule.mkQ_apply,Quotient.mk_eq_mk,
       map_one,LinearMap.smul_apply,← smul_smul]
     rw [← map_smul,Algebra.smul_def y',Ideal.Quotient.algebraMap_eq,hy',mul_one,hy,← hz,
       ← map_smul,Algebra.smul_def z',Ideal.Quotient.algebraMap_eq,hz',inv_mul_cancel₀ zne0]
 · by_contra! nebot
   rcases ZQ nebot.1 with ⟨f₁,inj1,hf₁⟩
   rcases ZQ nebot.2 with ⟨f₂,inj2,hf₂⟩
   have mem1:f₁∈Submodule.span R {f}:=by simp [← hf]
   have mem2:f₂∈Submodule.span R {f}:=by simp [← hf]
   rcases Submodule.mem_span_singleton.mp mem1 with ⟨a₁,ha₁⟩
   have ne01:(Quotient.mk (maximalIdeal R)) a₁≠0:=by
     by_contra eq0
     absurd LinearMap.ne_zero_of_injective inj1
     apply LinearMap.ext (fun z ↦ ?_)
     rw [← ha₁,LinearMap.smul_apply,← map_smul,Algebra.smul_def,
       Ideal.Quotient.algebraMap_eq,eq0,zero_mul,map_zero,LinearMap.zero_apply]
   rcases Submodule.mem_span_singleton.mp mem2 with ⟨a₂,ha₂⟩
   have ne02:(Quotient.mk (maximalIdeal R)) a₂≠0:=by
     by_contra eq0
     absurd LinearMap.ne_zero_of_injective inj2
     apply LinearMap.ext (fun z ↦ ?_)
     rw [← ha₂,LinearMap.smul_apply,← map_smul,Algebra.smul_def,
       Ideal.Quotient.algebraMap_eq,eq0,zero_mul,map_zero,LinearMap.zero_apply]
   have le1:LinearMap.range f≤I₁:=by
     apply le_trans (fun x hx ↦ ?_) hf₁
     rcases hx with ⟨y,hy⟩
     have:x=f₁ ((Ideal.Quotient.mk (maximalIdeal R) a₁)⁻¹*y):=by
       rw [← ha₁,LinearMap.smul_apply,← map_smul,Algebra.smul_def,Ideal.Quotient.algebraMap_eq]
       simp [ne01,hy]
     simp [this]
   have le2:LinearMap.range f≤I₂:=by
     apply le_trans (fun x hx ↦ ?_) hf₂
     rcases hx with ⟨y,hy⟩
     have:x=f₂ ((Ideal.Quotient.mk (maximalIdeal R) a₂)⁻¹*y):=by
       rw [← ha₂,LinearMap.smul_apply,← map_smul,Algebra.smul_def,Ideal.Quotient.algebraMap_eq]
       simp [ne02,hy]
     simp [this]
   have:=le_of_le_of_eq (le_inf le1 le2) infI
   simp only [le_bot_iff,LinearMap.range_eq_bot] at this
   absurd hf
   simp [this]
end ZgA
section ZgB
variable [Small.{v} R] [IsLocalRing R]
lemma ZgU [IsLocalRing R] (rs:List R) (reg:IsRegular R rs)
   (mem:∀x∈rs,x∈maximalIdeal R):
   (⊤:Submodule R (Ext.{u} (ModuleCat.of R (R⧸maximalIdeal R)) (ModuleCat.of R R)
     rs.length)).IsPrincipal↔
   (⊤:Submodule R ((R⧸maximalIdeal R)→ₗ[R] R⧸Ideal.ofList rs)).IsPrincipal:=by
 let e':=(Zad (ModuleCat.of R R)
   (ModuleCat.of R (R⧸maximalIdeal R)) reg.1 (by simpa [Ideal.annihilator_quotient] using mem))
 let e:=e'.trans
   (Submodule.quotEquivOfEq _ (Ideal.ofList rs) (by rw [smul_eq_mul,Ideal.mul_top])).congrRight
 exact ⟨fun h ↦ @Submodule.IsPrincipal.of_comap _ _ _ _ _ _ _ _ e.toLinearMap e.surjective ⊤
   (by simpa using h),fun h ↦ @Submodule.IsPrincipal.of_comap _ _ _ _ _ _ _ _
   e.symm.toLinearMap e.symm.surjective ⊤ (by simpa using h)⟩
end ZgB
section ZgC
variable [Small.{v} R] [IsLocalRing R]
lemma Zcf (J:Ideal R) (hJ:J≠⊤):
   letI:IsLocalRing (R⧸J):=
     have:Nontrivial (R⧸J):=Ideal.Quotient.nontrivial_iff.mpr hJ
     IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
   (⊤:Submodule R (R⧸maximalIdeal R→ₗ[R] R⧸J)).IsPrincipal↔
   (⊤:Submodule (R⧸J) ((R⧸J)⧸maximalIdeal (R⧸J)→ₗ[R⧸J] R⧸J)).IsPrincipal:=by
 have:Nontrivial (R⧸J):=Ideal.Quotient.nontrivial_iff.mpr hJ
 have:IsLocalHom (Ideal.Quotient.mk J):=
   IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
 have:IsLocalRing (R⧸J):=
   IsLocalRing.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
 let e:(R⧸maximalIdeal R) ≃ₗ[R] (R⧸J)⧸maximalIdeal (R⧸J):=
   (DoubleQuot.quotQuotEquivQuotOfLEₐ R (le_maximalIdeal hJ)).symm.trans
     (Ideal.quotientEquivAlgOfEq R (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective))
 refine ⟨fun ⟨f,hf⟩ ↦ ?_,fun ⟨f,hf⟩ ↦ ?_⟩
 · use (f.comp e.symm.toLinearMap).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
   apply ((Submodule.span_singleton_eq_top_iff _ _).mpr fun g ↦ ?_).symm
   have:(g.restrictScalars R).comp e.toLinearMap∈Submodule.span R {f}:=by simp [← hf]
   rcases Submodule.mem_span_singleton.mp this with ⟨r,hr⟩
   use Ideal.Quotient.mk J r
   apply LinearMap.ext (fun x ↦ ?_)
   change (r•f) (e.symm x)=_
   simp [hr]
 · use (f.restrictScalars R).comp e.toLinearMap
   apply ((Submodule.span_singleton_eq_top_iff _ _).mpr fun g ↦ ?_).symm
   have:(g.comp e.symm.toLinearMap).extendScalarsOfSurjective (S:=R⧸J)
     Ideal.Quotient.mk_surjective∈Submodule.span (R⧸J) {f}:=by simp [← hf]
   rcases Submodule.mem_span_singleton.mp this with ⟨r,hr⟩
   rcases Ideal.Quotient.mk_surjective r with ⟨r',hr'⟩
   use r'
   apply LinearMap.ext (fun x ↦ ?_)
   change ((Ideal.Quotient.mk J) r'•f) (e x)=_
   simp [hr',hr]
end ZgC
namespace Zex
open IsLocalRing RingTheory.Sequence
universe w
variable {R:Type w} [CommRing R]
lemma ZdA {M N:Type*} [AddCommGroup M] [AddCommGroup N]
   [Module R M] [Module R N] (e:M ≃ₗ[R] N)
   (h:(⊤:Submodule R M).IsPrincipal):(⊤:Submodule R N).IsPrincipal:=by
 obtain ⟨a,ha⟩:=h
 refine ⟨e a,?_⟩
 apply ((Submodule.span_singleton_eq_top_iff _ _).mpr (fun b => ?_)).symm
 have hb:e.symm b∈Submodule.span R {a}:=by simp only [←ha,Submodule.mem_top]
 obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hb
 refine ⟨c,?_⟩
 rw [←map_smul,hc,e.apply_symm_apply]
lemma Zeq (J:Ideal R):
   (⊤:Submodule R ((R⧸J)→ₗ[R] (R⧸J))).IsPrincipal:=by
 refine ⟨LinearMap.id,?_⟩
 apply ((Submodule.span_singleton_eq_top_iff _ _).mpr (fun f => ?_)).symm
 obtain ⟨r,hr⟩:=Ideal.Quotient.mk_surjective (f 1)
 refine ⟨r,?_⟩
 apply LinearMap.ext
 intro x
 obtain ⟨s,rfl⟩:=Ideal.Quotient.mk_surjective x
 have hs:(Ideal.Quotient.mk J s:R⧸J)=s•(1:R⧸J):=by
   simp only [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,mul_one]
 calc
   (r•(LinearMap.id:(R⧸J)→ₗ[R] (R⧸J))) (Ideal.Quotient.mk J s)=
     Ideal.Quotient.mk J r*Ideal.Quotient.mk J s:=by
       change r•(Ideal.Quotient.mk J s:R⧸J)=_
       rfl
   _=Ideal.Quotient.mk J s*Ideal.Quotient.mk J r:=mul_comm _ _
   _=Ideal.Quotient.mk J s*f 1:=by rw [hr]
   _=f (Ideal.Quotient.mk J s):=by
     rw [hs,map_smul]
     simp only [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,mul_one]
lemma Zas [IsLocalRing R]
   (xs rs:List R) (hxs:Ideal.ofList xs=maximalIdeal R)
   (hregx:IsRegular R xs) (hregr:IsRegular R rs) (hlen:xs.length=rs.length)
   [IsArtinianRing (R⧸Ideal.ofList rs)]:(Ideal.ofList rs).isIrreducible:=by
 have hxmem:∀x∈xs,x∈maximalIdeal R:=by
   intro x hx
   rw [←hxs]
   exact Ideal.subset_span hx
 have hJ:Ideal.ofList rs≠⊤:=by
   have h:=hregr.top_ne_smul
   rw [Ideal.smul_eq_mul,Ideal.mul_top] at h
   exact h.symm
 have hrmem:∀r∈rs,r∈maximalIdeal R:=fun r hr =>
   IsLocalRing.le_maximalIdeal hJ (Ideal.subset_span hr)
 let e:((R⧸maximalIdeal R)→ₗ[R] (R⧸maximalIdeal R)) ≃ₗ[R]
     ((R⧸maximalIdeal R)→ₗ[R] (R⧸Ideal.ofList xs)):=
   (Submodule.quotEquivOfEq (Ideal.ofList xs) (maximalIdeal R) hxs).symm.congrRight
 have hHomx:(⊤:Submodule R ((R⧸maximalIdeal R)→ₗ[R] R⧸Ideal.ofList xs)).IsPrincipal:=
   ZdA e (Zeq _)
 have hExt:=(ZgU.{w,w} xs hregx hxmem).mpr hHomx
 rw [hlen] at hExt
 have hHomr:=(ZgU.{w,w} rs hregr hrmem).mp hExt
 letI:Nontrivial (R⧸Ideal.ofList rs):=Ideal.Quotient.nontrivial_iff.mpr hJ
 letI:IsLocalRing (R⧸Ideal.ofList rs):=
   IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.ofList rs)) Ideal.Quotient.mk_surjective
 apply (Ideal.irreducible_iff_bot_irreducible.{w,w} _).mpr
 apply (Ideal.bot_isIrreducible_iff_isPrincipal.{w,w}).mpr
 exact (Zcf.{w,w} (Ideal.ofList rs) hJ).mp hHomr
end Zex
end ZdH
namespace ZaL
open MvPolynomial IsLocalRing RingTheory.Sequence
variable {K:Type*} [Field K] [IsAlgClosed K]
lemma Zia {ι:Type*} [Fintype ι]
   (rs:List (MvPolynomial ι K))
   (hh:∀p∈rs,∃d,p.IsHomogeneous d):
   ZbT.HomIdeal (Ideal.ofList rs):=by
 letI:GradedAlgebra (homogeneousSubmodule ι K):=MvPolynomial.gradedAlgebra
 have hs:(Ideal.ofList rs).IsHomogeneous (homogeneousSubmodule ι K):=by
   apply Ideal.homogeneous_span
   intro p hp
   exact hh p hp
 intro p hp k
 exact homogeneousComponent_mem_of_mem hs hp k
lemma Zer (n:ℕ) (rs:List (MvPolynomial (Fin n) K))
   (hlen:rs.length=n)
   (hh:∀p∈rs,∃d,p.IsHomogeneous d)
   (hzero:∀x∈zeroLocus K (Ideal.ofList rs),x=0)
   (horg:(0:Fin n→K)∈zeroLocus K (Ideal.ofList rs)):
   IsRegular (MvPolynomial (Fin n) K) rs:=by
 classical
 let P:=MvPolynomial (Fin n) K
 let m:Ideal P:=vanishingIdeal K {(0:Fin n→K)}
 haveI:m.IsMaximal:=by dsimp [m];infer_instance
 let S:=Localization.AtPrime m
 letI:ZgF P:=MvPolynomial.isCM_of_isCM K n
 letI:D5LC S:=
   (Zdk P).mp inferInstance m inferInstance
 have hle:Ideal.ofList rs≤ m:=by
   intro p hp
   exact (mem_vanishingIdeal_singleton_iff _ p).mpr (horg p hp)
 have hmem:∀r∈rs.map (algebraMap P S),r∈maximalIdeal S:=by
   intro r hr
   obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
   exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S m p).mpr
     (hle (Ideal.subset_span hp))
 have ht:(Ideal.ofList (rs.map (algebraMap P S))).height=
     (rs.map (algebraMap P S)).length:=by
   apply le_antisymm (Ideal.ofList_height_le_length' _ hmem)
   have hg:=ZcV.ZlA (Ideal.ofList rs) hzero horg
   have hl:=IsLocalization.height_le_height_map m.primeCompl (A:=S) (Ideal.ofList rs)
   rw [Ideal.map_ofList] at hl
   have hheight:(n:ℕ∞)=(Ideal.ofList rs).height:=by
     simpa only [Fintype.card_fin] using hg.symm
   simpa only [List.length_map,hlen] using hheight.le.trans hl
 have hlocal:IsRegular S (rs.map (algebraMap P S)):=
   Zb _ hmem ht
 have hden:∀u∈m.primeCompl,MvPolynomial.coeff 0 u≠0:=by
   intro u hu hz
   apply hu
   apply (mem_vanishingIdeal_singleton_iff _ u).mpr
   change aeval (fun _:Fin n => (0:K)) u=0
   rw [aeval_zero',Algebra.algebraMap_self,constantCoeff_eq]
   exact hz
 refine ⟨⟨fun i hi => ?_⟩,?_⟩
 · rw [Ideal.smul_eq_mul,Ideal.mul_top]
   apply (isSMulRegular_on_quot_iff_lsmul_comap_le _ _).mpr
   intro q hq
   have hprefix:ZbT.HomIdeal (Ideal.ofList (rs.take i)):=
     Zia _ (fun p hp => hh p (List.mem_of_mem_take hp))
   apply ZbT.ZjR m.primeCompl hden S
     (Ideal.ofList (rs.take i)) hprefix rs[i]
   · intro z hz
     have hr:=hlocal.toIsWeaklyRegular.regular_mod_prev i
       (by simpa only [List.length_map] using hi)
     have hrle:=(isSMulRegular_on_quot_iff_lsmul_comap_le _ _).mp hr
     have he:(rs.map (algebraMap P S)).take i=(rs.take i).map (algebraMap P S):=
       (List.map_take (f:=algebraMap P S) (l:=rs) (i:=i)).symm
     have hI:Ideal.ofList ((rs.map (algebraMap P S)).take i)•(⊤:Ideal S)=
         Ideal.map (algebraMap P S) (Ideal.ofList (rs.take i)):=by
       rw [he,←Ideal.map_ofList,Ideal.smul_eq_mul,Ideal.mul_top]
     rw [hI] at hrle
     apply hrle
     simpa only [Submodule.mem_comap,LinearMap.lsmul_apply,smul_eq_mul,List.getElem_map] using hz
   · simpa only [Submodule.mem_comap,LinearMap.lsmul_apply,smul_eq_mul] using hq
 · rw [Ideal.smul_eq_mul,Ideal.mul_top]
   exact (ne_top_of_le_ne_top (show m≠⊤ from Ideal.IsMaximal.ne_top inferInstance) hle).symm
end ZaL
namespace Zex
open IsLocalRing
variable {R:Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
lemma ZI (J:Ideal R)
   (hJrad:J.radical=maximalIdeal R):IsArtinianRing (R⧸J):=by
 have hle:J≤ maximalIdeal R:=by rw [←hJrad];exact Ideal.le_radical
 have hJ:J≠⊤:=ne_top_of_le_ne_top
   (show maximalIdeal R≠⊤ from Ideal.IsMaximal.ne_top inferInstance) hle
 letI:Nontrivial (R⧸J):=Ideal.Quotient.nontrivial_iff.mpr hJ
 letI:IsLocalRing (R⧸J):=
   IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
 have hker:RingHom.ker (Ideal.Quotient.mk J)≤J:=by rw [Ideal.mk_ker]
 have hn:nilradical (R⧸J)=maximalIdeal (R⧸J):=by
   rw [nilradical,Ideal.zero_eq_bot,←Ideal.map_quotient_self J,
     ←Ideal.map_radical_of_surjective Ideal.Quotient.mk_surjective hker,hJrad,
     IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
 letI:(nilradical (R⧸J)).IsMaximal:=by rw [hn];infer_instance
 letI:Ring.KrullDimLE 0 (R⧸J):=Ring.KrullDimLE.of_isMaximal_nilradical (R⧸J)
 exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
end Zex
namespace ZhB
open scoped BigOperators
variable {K:Type*} [CommRing K]
def moment (n i:ℕ) (y q:ℕ→K) (r:ℕ):K:=
 ∑k∈Finset.Ico i n,y k^(r+1)*q k
lemma moment_split {n i:ℕ} (hi:i<n) (y q:ℕ→K) (r:ℕ):
   moment n i y q r=y i^(r+1)*q i+moment n (i+1) y q r:=by
 exact Finset.sum_eq_sum_Ico_succ_bot hi _
lemma moment_up {n i:ℕ} (hi:i<n) (y q q':ℕ→K)
   (hq:∀k,q' k=(y i-y k)*q k) (r:ℕ):
   moment n (i+1) y q' r=y i*moment n i y q r-moment n i y q (r+1):=by
 calc
   moment n (i+1) y q' r=
       ∑k∈Finset.Ico (i+1) n,(y i*(y k^(r+1)*q k)-y k^(r+1+1)*q k):=by
     apply Finset.sum_congr rfl
     intro k hk
     rw [hq,pow_succ]
     ring
   _=y i*moment n (i+1) y q r-moment n (i+1) y q (r+1):=by
     simp only [moment,Finset.sum_sub_distrib,Finset.mul_sum]
   _=y i*moment n i y q r-moment n i y q (r+1):=by
     rw [moment_split hi y q r,moment_split hi y q (r+1),pow_succ]
     ring
lemma moment_down {n i:ℕ} (hi:i<n) (y q q':ℕ→K)
   (hq:∀k,q k=(y k-y i)*q' k) (r:ℕ):
   moment n i y q r=moment n (i+1) y q' (r+1)-y i*moment n (i+1) y q' r:=by
 rw [moment_split hi,hq i]
 simp only [sub_self,zero_mul,mul_zero,zero_add]
 calc
   moment n (i+1) y q r=
       ∑k∈Finset.Ico (i+1) n,(y k^(r+1+1)*q' k-y i*(y k^(r+1)*q' k)):=by
     apply Finset.sum_congr rfl
     intro k hk
     rw [hq,pow_succ]
     ring
   _=_:=by simp only [moment,Finset.sum_sub_distrib,Finset.mul_sum]
lemma moment_level {n i:ℕ} (hi:i<n) (y q q':ℕ→K)
   (hq:q'=q) (hz:y i*q i=0) (r:ℕ):
   moment n i y q r=moment n (i+1) y q' r:=by
 rw [hq,moment_split hi,pow_succ,mul_assoc,hz,mul_zero,zero_add]
lemma elimination (n:ℕ) (y:ℕ→K) (q:ℕ→ℕ→K) (c:ℕ→Fin 3)
   (hup:∀i,i<n→c i=0→(∀k,q (i+1) k=(y i-y k)*q i k)∧moment n i y (q i) 0=0)
   (hlevel:∀i,i<n→c i=1→q (i+1)=q i∧y i*q i i=0)
   (hdown:∀i,i<n→c i=2→∀k,q i k=(y k-y i)*q (i+1) k):
   ∀r,moment n 0 y (q 0) r=0:=by
 refine Nat.decreasingInduction (motive := fun i _ => ∀ r, moment n i y (q i) r=0)
   ?_ ?_ (Nat.zero_le n)
 · intro i hi hnext
   have hc:c i=0∨c i=1∨c i=2:=by omega
   rcases hc with hc | hc | hc
   · obtain ⟨hrel,hzero⟩:=hup i hi hc
     intro r
     induction r with
     | zero => exact hzero
     | succ r ihr =>
       have h:=moment_up hi y (q i) (q (i+1)) hrel r
       rw [hnext r,ihr,mul_zero,zero_sub] at h
       exact neg_eq_zero.mp h.symm
   · obtain ⟨hrel,hzero⟩:=hlevel i hi hc
     intro r
     rw [moment_level hi y (q i) (q (i+1)) hrel hzero,hnext r]
   · intro r
     rw [moment_down hi y (q i) (q (i+1)) (hdown i hi hc),hnext (r+1),hnext r,
       mul_zero,sub_self]
 · intro r
   simp [moment]
end ZhB
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
noncomputable def geom (y:R):D5P R:=D5P.mk (fun k => y^k)
noncomputable def linear (y:R):D5P R:=1-D5P.C y*D5P.X
lemma linear_geom (y:R):linear y*geom y=1:=by
 ext k
 rw [linear,sub_mul,one_mul,mul_assoc]
 cases k with
 | zero => simp [geom,D5P.coeff_C_mul]
 | succ k =>
   simp only [map_sub,D5P.coeff_mk,D5P.coeff_C_mul,
     D5P.coeff_succ_X_mul,D5P.coeff_one,geom]
   simp [D5P.coeff_mk,pow_succ,mul_comm]
lemma ZiQ (y:R) (a:D5P R):
   D5P.coeff 0 (linear y*a)=D5P.coeff 0 a:=by
 simp [linear,sub_mul,mul_assoc,D5P.coeff_C_mul]
lemma ZiP (y:R) (a:D5P R) (h:ℕ):
   D5P.coeff (h+1) (linear y*a)=
     D5P.coeff (h+1) a-y*D5P.coeff h a:=by
 simp only [linear,sub_mul,one_mul,mul_assoc,map_sub,
   D5P.coeff_C_mul,D5P.coeff_succ_X_mul]
end ZdJ
namespace Zfx
open scoped BigOperators
open ZdJ
variable {R:Type*} [CommRing R]
lemma ZkN (f:D5P R) (y:R) (r:ℕ):
   D5P.coeff (r+1) (f*geom y)=
     y*D5P.coeff r (f*geom y)+D5P.coeff (r+1) f:=by
 have he:linear y*(f*geom y)=f:=by
   calc
     linear y*(f*geom y)=f*(linear y*geom y):=by ring
     _=f:=by rw [linear_geom,mul_one]
 have h:=congrArg (D5P.coeff (r+1)) he
 rw [ZiP] at h
 exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
lemma cutoff_down (f:D5P R) (y:R) (h:ℕ)
   (hcut:∀r,h<r→D5P.coeff r f=0)
   (hz:D5P.coeff h (f*geom y)=0):
   ∀r,h≤r→D5P.coeff r (f*geom y)=0:=by
 intro r hr
 obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hr
 induction k with
 | zero => simpa only [Nat.add_zero] using hz
 | succ k ih =>
   rw [show h+(k+1)=(h+k)+1 by omega,ZkN,ih (by omega),hcut _ (by omega)]
   simp only [mul_zero,add_zero]
lemma cutoff_up (f:D5P R) (y:R) (h:ℕ)
   (hcut:∀r,h<r→D5P.coeff r f=0):
   ∀r,h+1<r→D5P.coeff r (linear y*f)=0:=by
 intro r hr
 cases r with
 | zero => omega
 | succ r => rw [ZiP,hcut _ (by omega),hcut _ (by omega),mul_zero,sub_zero]
lemma ZmV (f:D5P R) (x y:R) (h:ℕ)
   (hcut:D5P.coeff (h+1) f=0):
   D5P.coeff (h+1) ((linear x*f)*geom y)=
     (y-x)*D5P.coeff h (f*geom y):=by
 rw [mul_assoc,ZiP,ZkN,hcut,add_zero]
 ring
lemma ZkB (f g:D5P R) (x y:R) (h:ℕ)
   (he:f=linear x*g) (hcut:D5P.coeff (h+1) g=0):
   D5P.coeff (h+1) (f*geom y)=
     (y-x)*D5P.coeff h (g*geom y):=by
 rw [he]
 exact ZmV g x y h hcut
noncomputable def series (c:ℕ→Fin 3) (y:ℕ→R):ℕ→D5P R
 | 0 => 1
 | i+1 => if c i=0 then linear (y i)*series c y i
   else if c i=2 then series c y i*geom (y i) else series c y i
noncomputable def evaluation (c:ℕ→Fin 3) (y:ℕ→R)
   (h:ℕ→ℕ) (i k:ℕ):R:=
 D5P.coeff (h i) (series c y i*geom (y k))
lemma down_cutoff (n:ℕ) (c:ℕ→Fin 3) (y:ℕ→R) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1)
   (hroot:∀i,i<n→c i=2→evaluation c y h i i=0):
   ∀i,i≤n→∀r,h i<r→D5P.coeff r (series c y i)=0:=by
 intro i hi
 induction i with
 | zero =>
   intro r hr
   have hr0:r≠0:=by omega
   simp only [series,D5P.coeff_one,if_neg hr0]
 | succ i ih =>
   have hin:i<n:=by omega
   have hs:=hstep i hin
   have hc:c i=0∨c i=1∨c i=2:=by omega
   have hp:=ih (by omega)
   rcases hc with hc | hc | hc
   · have hh : h (i+1)=h i+1 := by simpa only [hc,Fin.val_zero,Nat.add_zero] using hs
     intro r hr
     simp only [series,hc,if_pos rfl]
     exact cutoff_up _ _ _ hp r (by omega)
   · have hh : h (i+1)=h i := by simp only [hc] at hs;omega
     intro r hr
     have hc0:c i≠0:=by omega
     have hc2:c i≠2:=by omega
     simp only [series,hc0,hc2,if_false]
     exact hp r (by omega)
   · have hh : h (i+1)+1=h i := by simp only [hc] at hs;omega
     intro r hr
     have hc0:c i≠0:=by omega
     simp only [series,hc0,hc,if_false,if_pos rfl]
     exact cutoff_down _ _ _ hp (hroot i hin hc) r (by omega)
noncomputable def signPrefix (c:ℕ→Fin 3):ℕ→R
 | 0 => 1
 | i+1 => if c i=0 then-signPrefix c i else signPrefix c i
noncomputable def ZjY (c:ℕ→Fin 3) (y:ℕ→R)
 (h:ℕ→ℕ) (i k:ℕ):R:=signPrefix c i*evaluation c y h i k
lemma signed_up (n:ℕ) (c:ℕ→Fin 3) (y:ℕ→R) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1)
   (hroot:∀i,i<n→c i=2→evaluation c y h i i=0)
   (i:ℕ) (hi:i<n) (hc:c i=0) (k:ℕ):
   ZjY c y h (i+1) k=(y i-y k)*ZjY c y h i k:=by
 have hs:=hstep i hi
 have hh:h (i+1)=h i+1:=by simpa only [hc,Fin.val_zero,Nat.add_zero] using hs
 have hp:=down_cutoff n c y h h0 hstep hroot i (by omega) (h i+1) (by omega)
 simp only [ZjY,signPrefix,hc,evaluation,series,hh,if_true]
 rw [ZmV _ _ _ _ hp]
 ring
lemma signed_down (n:ℕ) (c:ℕ→Fin 3) (y:ℕ→R) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1)
   (hroot:∀i,i<n→c i=2→evaluation c y h i i=0)
   (i:ℕ) (hi:i<n) (hc:c i=2) (k:ℕ):
   ZjY c y h i k=(y k-y i)*ZjY c y h (i+1) k:=by
 have hs:=hstep i hi
 have hh:h i=h (i+1)+1:=by simp only [hc] at hs;omega
 have hc0:c i≠0:=by omega
 have hp:=down_cutoff n c y h h0 hstep hroot (i+1) (by omega) (h (i+1)+1) (by omega)
 have he:series c y i=linear (y i)*series c y (i+1):=by
   simp only [series,hc0,hc,if_false,if_true,show (2:Fin 3)≠0 by decide]
   calc
     series c y i=series c y i*(linear (y i)*geom (y i)):=by rw [linear_geom,mul_one]
     _=_:=by ring
 unfold ZjY evaluation
 rw [hh,ZkB _ _ _ _ _ he hp]
 simp only [signPrefix,hc0,if_false]
 ring
lemma signed_level (c:ℕ→Fin 3) (y:ℕ→R) (h:ℕ→ℕ)
   (i:ℕ) (hc:c i=1) (hh:h (i+1)=h i):
   ZjY c y h (i+1)=ZjY c y h i:=by
 have hc0:c i≠0:=by omega
 have hc2:c i≠2:=by omega
 funext k
 simp only [ZjY,signPrefix,evaluation,series,hc0,hc2,if_false,hh]
lemma moments (n:ℕ) (c:ℕ→Fin 3) (y:ℕ→R) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1)
   (hup:∀i,i<n→c i=0→ZhB.moment n i y
     (ZjY c y h i) 0=0)
   (hlevel:∀i,i<n→c i=1→y i*ZjY c y h i i=0)
   (hroot:∀i,i<n→c i=2→evaluation c y h i i=0):
   ∀r,∑k∈Finset.range n,y k^(r+1)=0:=by
 have hm:=ZhB.elimination n y (ZjY c y h) c ?_ ?_ ?_
 · intro r
   simpa only [ZhB.moment,ZjY,signPrefix,evaluation,
     series,h0,one_mul,D5P.coeff_zero_one,
     geom,D5P.coeff_mk,pow_zero,mul_one,Nat.Ico_zero_eq_range] using hm r
 · intro i hi hc
   exact ⟨signed_up n c y h h0 hstep hroot i hi hc,hup i hi hc⟩
 · intro i hi hc
   have hh:h (i+1)=h i:=by have hs:=hstep i hi;simp only [hc] at hs;omega
   exact ⟨signed_level c y h i hc hh,hlevel i hi hc⟩
 · intro i hi hc
   exact signed_down n c y h h0 hstep hroot i hi hc
end Zfx
namespace Zfx
open scoped BigOperators
open ZdJ
variable {R S:Type*} [CommRing R] [CommRing S]
lemma map_geom (f:R→+*S) (y:R):
   D5P.map f (geom y)=geom (f y):=by
 ext k
 simp only [D5P.coeff_map,geom,D5P.coeff_mk,map_pow]
lemma map_linear (f:R→+*S) (y:R):
   D5P.map f (linear y)=linear (f y):=by
 simp only [linear,map_sub,map_one,map_mul,D5P.map_C,D5P.map_X]
lemma map_series (f:R→+*S) (c:ℕ→Fin 3) (y:ℕ→R) (i:ℕ):
   D5P.map f (series c y i)=series c (fun j => f (y j)) i:=by
 induction i with
 | zero => simp only [series,map_one]
 | succ i ih =>
   simp only [series]
   split_ifs <;> simp only [map_mul,map_linear,map_geom,ih]
lemma ZlF (f:R→+*S) (c:ℕ→Fin 3) (y:ℕ→R)
   (h:ℕ→ℕ) (i k:ℕ):
   f (evaluation c y h i k)=evaluation c (fun j => f (y j)) h i k:=by
 unfold evaluation
 rw [←D5P.coeff_map,map_mul,map_series,map_geom]
noncomputable def generator (n:ℕ) (c:ℕ→Fin 3) (y x:ℕ→R)
   (h:ℕ→ℕ) (i:ℕ):R:=
 if c i=0 then ∑k∈Finset.Ico i n,y k*evaluation c y h i k
 else if c i=1 then x i*evaluation c y h i i else evaluation c y h i i
lemma Zmu (f:R→+*S) (n:ℕ) (c:ℕ→Fin 3)
   (y x:ℕ→R) (h:ℕ→ℕ) (i:ℕ):
   f (generator n c y x h i)=
     generator n c (fun j => f (y j)) (fun j => f (x j)) h i:=by
 unfold generator
 split_ifs <;> simp only [map_sum,map_mul,ZlF]
noncomputable def Zlx (n:ℕ) (c:ℕ→Fin 3) (y x:ℕ→R)
   (h:ℕ→ℕ):Ideal R:=
 Ideal.span (Set.range (fun i:Fin n => generator n c y x h i))
lemma Zmn (n:ℕ) (c:ℕ→Fin 3) (y x:ℕ→R)
   (h:ℕ→ℕ) (i:ℕ) (hi:i<n):
   generator n c y x h i∈Zlx n c y x h:=
 Ideal.subset_span ⟨⟨i,hi⟩,rfl⟩
lemma Zgu (n i:ℕ) (c:ℕ→Fin 3) (y:ℕ→R)
   (h:ℕ→ℕ):
   ZhB.moment n i y (ZjY c y h i) 0=
     signPrefix c i*(∑k∈Finset.Ico i n,y k*evaluation c y h i k):=by
 simp only [ZhB.moment,ZjY,pow_one,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro k hk
 ring
lemma ZmJ (n:ℕ) (c:ℕ→Fin 3) (y x:ℕ→R) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1)
   (hy:∀i,i<n→y i=x i^2) (r:ℕ):
   (∑k∈Finset.range n,y k^(r+1))∈Zlx n c y x h:=by
 let I:=Zlx n c y x h
 let f:R→+*R⧸I:=Ideal.Quotient.mk I
 let yq:ℕ→R⧸I:=fun j => f (y j)
 let xq:ℕ→R⧸I:=fun j => f (x j)
 have hz:∀i,i<n→ generator n c yq xq h i=0:=by
   intro i hi
   rw [←Zmu f]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (Zmn n c y x h i hi)
 have hm:=moments n c yq h h0 hstep ?_ ?_ ?_ r
 · apply Ideal.Quotient.eq_zero_iff_mem.mp
   change f (∑k∈Finset.range n,y k^(r+1))=0
   simpa only [map_sum,map_pow,yq] using hm
 · intro i hi hc
   rw [Zgu]
   have hg:=hz i hi
   simp only [generator,hc,if_true] at hg
   rw [hg,mul_zero]
 · intro i hi hc
   have hc0:c i≠0:=by omega
   have hg:=hz i hi
   simp only [generator,if_neg hc0,if_pos hc] at hg
   have hxy:yq i=xq i^2:=by dsimp [yq,xq];rw [hy i hi,map_pow]
   unfold ZjY
   rw [hxy]
   calc
     xq i^2*(signPrefix c i*evaluation c yq h i i)=
       (xq i*signPrefix c i)*(xq i*evaluation c yq h i i):=by ring
     _=0:=by rw [hg,mul_zero]
 · intro i hi hc
   have hc0:c i≠0:=by omega
   have hc1:c i≠1:=by omega
   have hg:=hz i hi
   simpa only [generator,hc0,hc1,if_false] using hg
end Zfx
namespace Zfx
open scoped BigOperators
open MvPolynomial ZdJ
variable {K ι:Type*} [CommRing K]
noncomputable def EvenSeries (f:D5P (MvPolynomial ι K)):Prop:=
 ∀r,(D5P.coeff r f).IsHomogeneous (2*r)
lemma even_one:EvenSeries (1:D5P (MvPolynomial ι K)):=by
 intro r
 cases r with
 | zero => simpa only [D5P.coeff_zero_one,mul_zero] using
     (MvPolynomial.isHomogeneous_one ι K)
 | succ r =>
   rw [D5P.coeff_one,if_neg (by omega)]
   exact MvPolynomial.isHomogeneous_zero _ _ _
lemma even_geom (p:MvPolynomial ι K) (hp:p.IsHomogeneous 2):EvenSeries (geom p):=by
 intro r
 simpa only [geom,D5P.coeff_mk] using hp.pow r
lemma even_mul (f g:D5P (MvPolynomial ι K)) (hf:EvenSeries f) (hg:EvenSeries g):
   EvenSeries (f*g):=by
 intro r
 rw [D5P.coeff_mul]
 apply MvPolynomial.IsHomogeneous.sum
 intro a ha
 have he:a.1+a.2=r:=Finset.HasAntidiagonal.mem_antidiagonal.mp ha
 have hh:=(hf a.1).mul (hg a.2)
 simpa only [←Nat.mul_add,he] using hh
lemma ZkD (p:MvPolynomial ι K) (hp:p.IsHomogeneous 2)
   (f:D5P (MvPolynomial ι K)) (hf:EvenSeries f):EvenSeries (linear p*f):=by
 intro r
 cases r with
 | zero => simpa only [ZiQ] using hf 0
 | succ r =>
   rw [ZiP]
   have hh:(p*D5P.coeff r f).IsHomogeneous (2*(r+1)):=by
     simpa only [Nat.mul_add,Nat.mul_one,Nat.add_comm] using hp.mul (hf r)
   exact (hf (r+1)).sub hh
lemma even_series (c:ℕ→Fin 3) (y:ℕ→MvPolynomial ι K)
   (hy:∀i,(y i).IsHomogeneous 2) (i:ℕ):EvenSeries (series c y i):=by
 induction i with
 | zero => exact even_one
 | succ i ih =>
   rw [series]
   split_ifs
   · exact ZkD _ (hy i) _ ih
   · exact even_mul _ _ ih (even_geom _ (hy i))
   · exact ih
lemma Zec (c:ℕ→Fin 3) (y:ℕ→MvPolynomial ι K)
   (hy:∀i,(y i).IsHomogeneous 2) (h:ℕ→ℕ) (i k:ℕ):
   (evaluation c y h i k).IsHomogeneous (2*h i):=
 even_mul _ _ (even_series c y hy i) (even_geom _ (hy k)) (h i)
lemma ZeO (n:ℕ) (c:ℕ→Fin 3) (y x:ℕ→MvPolynomial ι K)
   (hy:∀i,(y i).IsHomogeneous 2) (hx:∀i,(x i).IsHomogeneous 1)
   (h:ℕ→ℕ) (i:ℕ):
   (generator n c y x h i).IsHomogeneous (2*h i+2-(c i).val):=by
 have he:=Zec c y hy h i
 have hc:c i=0∨c i=1∨c i=2:=by omega
 rcases hc with hc|hc|hc
 · simp only [generator,hc,if_true,Fin.val_zero,Nat.sub_zero]
   apply MvPolynomial.IsHomogeneous.sum
   intro k hk
   simpa only [Nat.add_comm] using (hy k).mul (he k)
 · have hc0 : c i≠0 := by omega
   have hd:2*h i+2-(c i).val=1+2*h i:=by simp only [hc];omega
   rw [hd]
   simpa only [generator,if_neg hc0,if_pos hc] using (hx i).mul (he i)
 · have hc0 : c i≠0 := by omega
   have hc1:c i≠1:=by omega
   simp only [generator,hc0,hc1,if_false]
   convert he i using 1 <;> simp [hc]
end Zfx
namespace Znc
open scoped BigOperators
lemma ZdD {m:ℕ} (t w:Fin m→ℂ)
   (ht:Function.Injective t)
   (hmom:∀r:Fin m,∑j:Fin m,w j*t j^(r.val+1)=0):
   ∀j,w j*t j=0:=by
 have h : (fun j => w j * t j) = (0 : Fin m → ℂ) := by
   apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ht
   intro r
   convert hmom r using 1
   apply Finset.sum_congr rfl
   intro j hj
   rw [pow_succ]
   ring
 intro j
 exact congrFun h j
lemma Zam {ι:Type*} [Fintype ι]
   (t w:ι→ℂ) (ht:Function.Injective t)
   (hmom:∀r:Fin (Fintype.card ι),∑j:ι,w j*t j^(r.val+1)=0):
   ∀j,w j*t j=0:=by
 classical
 let e:Fin (Fintype.card ι) ≃ ι:=(Fintype.equivFin ι).symm
 have h := ZdD (fun j => t (e j)) (fun j => w (e j))
   (ht.comp e.injective) (fun r => ?_)
 · intro j
   simpa using h (e.symm j)
 · rw [e.sum_comp (fun j => w j * t j ^ (r.val + 1))]
   exact hmom r
lemma ZY {ι:Type*} [Fintype ι]
   (t:ι→ℂ) (k:ℕ)
   (hcard:(Finset.univ.image t).card≤k)
   (hmom:∀r:ℕ,1≤r→ r≤k→∑i:ι,t i^r=0):
   ∀i,t i=0:=by
 classical
 let T:Finset ℂ:=Finset.univ.image t
 let w:T→ℂ:=fun z => ((Finset.univ.filter fun i:ι => t i=z.val).card:ℂ)
 have hgroup (r:ℕ):
     ∑z:T,w z*z.val^r=∑i:ι,t i^r:=by
   dsimp only [w]
   rw [Finset.sum_coe_sort T (fun z:ℂ =>
     ((Finset.univ.filter fun i:ι => t i=z).card:ℂ)*z^r)]
   have h:=Finset.sum_fiberwise_of_maps_to'
     (s:=Finset.univ) (t:=T) (g:=t)
     (fun i hi => Finset.mem_image_of_mem t hi) (fun z:ℂ => z^r)
   simpa [w,nsmul_eq_mul] using h
 have hweights:∀z:T,w z*z.val=0:=by
   apply Zam (fun z:T => z.val) w Subtype.val_injective
   intro r
   rw [hgroup]
   apply hmom (r.val+1) (by omega)
   have hc:Fintype.card T≤k:=by
     simpa only [Fintype.card_coe,T] using hcard
   exact Nat.succ_le_of_lt (lt_of_lt_of_le r.isLt hc)
 intro i
 let z:T:=⟨t i,Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
 have hwpos : 0 < (Finset.univ.filter fun j : ι => t j = z.val).card := by
   apply Finset.card_pos.mpr
   exact ⟨i,by simp [z]⟩
 have hwne:w z≠0:=by
   dsimp only [w]
   exact_mod_cast (Nat.ne_of_gt hwpos)
 exact (mul_eq_zero.mp (hweights z)).resolve_left hwne
end Znc
namespace Zfx
open scoped BigOperators
open MvPolynomial
noncomputable def coordinate (n i:ℕ):MvPolynomial (Fin n) ℂ:=
 if hi:i<n then X ⟨i,hi⟩ else 0
lemma ZdX (n i:ℕ):(coordinate n i).IsHomogeneous 1:=by
 unfold coordinate
 split_ifs
 · exact MvPolynomial.isHomogeneous_X _ _
 · exact MvPolynomial.isHomogeneous_zero _ _ _
lemma ZfV (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1) (i:ℕ) (hi:i<n):
   0<2*h i+2-(c i).val:=by
 have hs:=hstep i hi
 have hc:=(c i).isLt
 omega
noncomputable def ZlT (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ):
   Ideal (MvPolynomial (Fin n) ℂ):=
 Zlx n c (fun i => coordinate n i^2) (coordinate n) h
lemma Zen (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1)
   (p:Fin n→ℂ) (hp:p∈zeroLocus ℂ (ZlT n c h)):p=0:=by
 classical
 have hm (r:ℕ):∑i:Fin n,(p i^2)^(r+1)=0:=by
   calc
     ∑i:Fin n,(p i^2)^(r+1)=
         ∑i:Fin n,aeval p ((coordinate n i^2)^(r+1)):=by
       apply Finset.sum_congr rfl
       intro i hi
       simp only [map_pow,coordinate,dif_pos i.isLt,aeval_X]
     _=∑k∈Finset.range n,aeval p ((coordinate n k^2)^(r+1)):=
       Fin.sum_univ_eq_sum_range (fun k:ℕ => aeval p ((coordinate n k^2)^(r+1))) n
     _=aeval p (∑k∈Finset.range n,(coordinate n k^2)^(r+1)):=(map_sum _ _ _).symm
     _ = 0 := hp _ (ZmJ n c (fun i => coordinate n i^2) (coordinate n) h
       h0 hstep (fun i hi => rfl) r)
 have hz:∀i:Fin n,p i^2=0:=by
   apply Znc.ZY (fun i:Fin n => p i^2) n
   · calc
       (Finset.univ.image (fun i : Fin n => p i^2)).card≤(Finset.univ : Finset (Fin n)).card :=
         Finset.card_image_le
       _=n:=by simp
   · intro r hr hrn
     simpa only [Nat.sub_add_cancel hr] using hm (r-1)
 funext i
 exact eq_zero_of_pow_eq_zero (hz i)
lemma ZcF (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1):
   (0:Fin n→ℂ)∈zeroLocus ℂ (ZlT n c h):=by
 rw [ZlT,Zlx,zeroLocus_span]
 rintro p ⟨i,rfl⟩
 have hh := ZeO n c (fun j => coordinate n j^2) (coordinate n)
   (fun j => by simpa only [one_mul] using (ZdX n j).pow 2)
   (ZdX n) h i
 have hd:=ZfV n c h hstep i i.isLt
 change aeval (fun _ : Fin n => (0 : ℂ))
   (generator n c (fun j => coordinate n j^2) (coordinate n) h i)=0
 rw [aeval_zero',Algebra.algebraMap_self,constantCoeff_eq]
 exact hh.coeff_eq_zero (by simp only [map_zero];omega)
lemma ZiX (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1):
   Module.Finite ℂ (MvPolynomial (Fin n) ℂ⧸ZlT n c h):=
 ZcV.ZkF _ (Zen n c h h0 hstep)
end Zfx
namespace Zfx
open MvPolynomial RingTheory.Sequence
noncomputable def ZmC (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ):
   List (MvPolynomial (Fin n) ℂ):=
 List.ofFn (fun i:Fin n => generator n c (fun j => coordinate n j^2) (coordinate n) h i)
lemma Zgl (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ):
 (ZmC n c h).length=n:=by simp only [ZmC,List.length_ofFn]
lemma Zhk (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ):
   Ideal.ofList (ZmC n c h)=ZlT n c h:=by
 classical
 unfold ZmC ZlT Zlx Ideal.ofList
 congr 1
 ext p
 simp only [Set.mem_setOf_eq,List.mem_ofFn,Set.mem_range]
lemma Zcl (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (p:MvPolynomial (Fin n) ℂ) (hp:p∈ZmC n c h):∃d,p.IsHomogeneous d:=by
 obtain ⟨i,rfl⟩:=(List.mem_ofFn.mp hp)
 exact ⟨_,ZeO n c (fun j => coordinate n j^2) (coordinate n)
   (fun j => by simpa only [one_mul] using (ZdX n j).pow 2)
   (ZdX n) h i⟩
lemma Zfc (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1):
   IsRegular (MvPolynomial (Fin n) ℂ) (ZmC n c h):=by
 apply ZaL.Zer n _
   (Zgl n c h) (Zcl n c h)
 · rw [Zhk]
   exact Zen n c h h0 hstep
 · rw [Zhk]
   exact ZcF n c h hstep
end Zfx
namespace ZbT
open MvPolynomial Module Submodule
open scoped BigOperators
variable {K ι:Type*} [Field K] [Fintype ι]
noncomputable def ZmN (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):
   Submodule K (P (K:=K) (ι:=ι)⧸J):=
 (grade k).map (Ideal.Quotient.mkₐ K J).toLinearMap
instance quotientGrade_finite (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):
 Module.Finite K (ZmN J k):=Module.Finite.map _ _
noncomputable def Zmo (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):
   LinearMap.ker ((Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict (grade k)) ≃ₗ[K]
     idealGrade J k where
 toFun x:=⟨x.val.val,⟨Ideal.Quotient.eq_zero_iff_mem.mp x.property,x.val.property⟩⟩
 invFun x:=⟨⟨x.val,x.property.2⟩,Ideal.Quotient.eq_zero_iff_mem.mpr x.property.1⟩
 left_inv x:=rfl
 right_inv x:=rfl
 map_add' x y:=rfl
 map_smul' c x:=rfl
lemma ZeM (J:Ideal (P (K:=K) (ι:=ι))) (k:ℕ):
   finrank K (ZmN J k)=hilbert J k:=by
 change finrank K ((grade k).map (Ideal.Quotient.mkₐ K J).toLinearMap)=
   finrank K (grade k)-finrank K (idealGrade J k)
 let f:=(Ideal.Quotient.mkₐ K J).toLinearMap.domRestrict (grade k)
 have hr:finrank K ((grade k).map (Ideal.Quotient.mkₐ K J).toLinearMap)=
     finrank K (LinearMap.range f):=
   congrArg (fun T : Submodule K (P (K:=K) (ι:=ι) ⧸ J) => finrank K T)
     (LinearMap.range_domRestrict (grade k) (Ideal.Quotient.mkₐ K J).toLinearMap).symm
 have hk:finrank K (idealGrade J k)=finrank K (LinearMap.ker f):=
   (Zmo J k).finrank_eq.symm
 have h:=LinearMap.finrank_range_add_finrank_ker f
 exact Nat.eq_sub_of_add_eq ((congrArg₂ Nat.add hr hk).trans h)
noncomputable def Zlu (J:Ideal (P (K:=K) (ι:=ι))) (D:ℕ):
   ((i:Fin (D+1))→ZmN J i.val)→ₗ[K] (P (K:=K) (ι:=ι)⧸J):=
 ∑i:Fin (D+1),(ZmN J i.val).subtype.comp (LinearMap.proj i)
@[simp] lemma finiteGradeSum_apply (J:Ideal (P (K:=K) (ι:=ι))) (D:ℕ)
   (v:(i:Fin (D+1))→ZmN J i.val):
   Zlu J D v=∑i:Fin (D+1),(v i:P (K:=K) (ι:=ι)⧸J):=by
 simp only [Zlu,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply,
   Submodule.subtype_apply]
lemma ZcB (J:Ideal (P (K:=K) (ι:=ι))) (hJ:HomIdeal J) (D:ℕ):
   Function.Injective (Zlu J D):=by
 classical
 apply LinearMap.ker_eq_bot.mp
 apply LinearMap.ker_eq_bot'.mpr
 intro v hz
 have hx:∀i:Fin (D+1),∃p:P (K:=K) (ι:=ι),
     p∈grade i.val∧(Ideal.Quotient.mkₐ K J) p=(v i:P (K:=K) (ι:=ι)⧸J):=by
   intro i
   exact (v i).property
 choose p hp hpeq using hx
 have hs:∑i,p i∈J:=by
   apply Ideal.Quotient.eq_zero_iff_mem.mp
   change (Ideal.Quotient.mkₐ K J) (∑i,p i)=0
   rw [map_sum]
   simpa only [hpeq,finiteGradeSum_apply] using hz
 funext i
 apply Subtype.ext
 change (v i:P (K:=K) (ι:=ι)⧸J)=0
 rw [←hpeq i]
 apply Ideal.Quotient.eq_zero_iff_mem.mpr
 have hcomponent:homogeneousComponent i.val (∑j,p j)=p i:=by
   rw [map_sum,Finset.sum_eq_single i]
   · exact homogeneousComponent_eq_self (hp i)
   · intro j hj hji
     have hne:i.val≠j.val:=fun h => hji (Fin.ext h.symm)
     simpa only [if_neg hne] using homogeneousComponent_of_mem (m:=i.val) (hp j)
   · simp
 rw [←hcomponent]
 exact hJ _ hs _
lemma Zce (J:Ideal (P (K:=K) (ι:=ι))) (D:ℕ)
   (hcut:∀k,D<k→ZmN J k=⊥):Function.Surjective (Zlu J D):=by
 classical
 apply LinearMap.range_eq_top.mp
 apply top_unique
 intro z hz
 obtain ⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
 have hgrades:∀k,(Ideal.Quotient.mkₐ K J) (homogeneousComponent k p)∈
     LinearMap.range (Zlu J D):=by
   intro k
   have hmem:(Ideal.Quotient.mkₐ K J) (homogeneousComponent k p)∈ZmN J k:=
     ⟨_,homogeneousComponent_isHomogeneous k p,rfl⟩
   by_cases hk:k≤D
   · let i:Fin (D+1):=⟨k,Nat.lt_succ_of_le hk⟩
     let a:ZmN J i.val:=⟨_,hmem⟩
     refine ⟨Pi.single i a,?_⟩
     rw [finiteGradeSum_apply,Finset.sum_eq_single i]
     · simp only [Pi.single_eq_same];rfl
     · intro j hj hji;simp [Pi.single_apply,hji]
     · simp
   · rw [hcut k (lt_of_not_ge hk)] at hmem
     rw [Submodule.mem_bot] at hmem
     rw [hmem]
     exact Submodule.zero_mem _
 rw [←sum_homogeneousComponent p,map_sum]
 apply (LinearMap.range (Zlu J D)).sum_mem
 intro k hk
 simpa only [Ideal.Quotient.mkₐ_eq_mk] using hgrades k
lemma ZS (J:Ideal (P (K:=K) (ι:=ι))) (hJ:HomIdeal J) (D:ℕ)
   (hcut:∀k,D<k→ZmN J k=⊥):
   Module.Finite K (P (K:=K) (ι:=ι)⧸J)∧
     finrank K (P (K:=K) (ι:=ι)⧸J)=∑i:Fin (D+1),hilbert J i.val:=by
 let e:=LinearEquiv.ofBijective (Zlu J D)
   ⟨ZcB J hJ D,Zce J D hcut⟩
 refine ⟨Module.Finite.of_surjective _ e.surjective,?_⟩
 rw [←e.finrank_eq,Module.finrank_pi_fintype]
 exact Finset.sum_congr rfl (fun i hi => ZeM J i.val)
end ZbT
namespace ZbT
open MvPolynomial Module Submodule
variable {K ι:Type*} [Field K] [Fintype ι]
lemma ZjH {J:Ideal (P (K:=K) (ι:=ι))} (hJ:HomIdeal J)
   {f:P (K:=K) (ι:=ι)} {e k:ℕ} (hf:f.IsHomogeneous e) (hk:k<e):
   idealGrade (J⊔Ideal.span {f}) k=idealGrade J k:=by
 apply le_antisymm
 · rintro p ⟨hp,hpk⟩
   refine ⟨?_,hpk⟩
   obtain ⟨j,hj,r,hr,hsum⟩:=Submodule.mem_sup.mp hp
   obtain ⟨q,rfl⟩:=Ideal.mem_span_singleton'.mp hr
   have hpe:homogeneousComponent k p=p:=by
     exact homogeneousComponent_eq_self hpk
   rw [←hpe,←hsum,map_add,mul_comm q,ZgN hf q hk,add_zero]
   exact hJ j hj k
 · exact inf_le_inf_right _ (Submodule.restrictScalars_mono _ le_sup_left)
lemma Zmr {J:Ideal (P (K:=K) (ι:=ι))} (hJ:HomIdeal J)
   {f:P (K:=K) (ι:=ι)} {e k:ℕ} (hf:f.IsHomogeneous e) (hk:k<e):
   hilbert (J⊔Ideal.span {f}) k=hilbert J k:=by
 unfold hilbert
 rw [ZjH hJ hf hk]
noncomputable def Zmq (J:Ideal (P (K:=K) (ι:=ι))):D5P ℤ:=
 D5P.mk (fun k => (hilbert J k:ℤ))
lemma ZeR {J:Ideal (P (K:=K) (ι:=ι))} (hJ:HomIdeal J)
   {f:P (K:=K) (ι:=ι)} {e:ℕ} (hf:f.IsHomogeneous e) (hf0:f≠0)
   (hreg:∀q,f*q∈J→q∈J):
   Zmq (J⊔Ideal.span {f})=(1-D5P.X^e)*Zmq J:=by
 apply D5P.ext
 intro k
 rw [sub_mul,one_mul,map_sub,D5P.coeff_X_pow_mul']
 simp only [Zmq,D5P.coeff_mk]
 split_ifs with he
 · have h:=ZkO hJ hf hf0 hreg (k-e)
   have heq:e+(k-e)=k:=by omega
   rw [heq] at h
   have hcast:(hilbert J k:ℤ)=
       (hilbert (J⊔Ideal.span {f}) k:ℤ)+(hilbert J (k-e):ℤ):=by exact_mod_cast h
   omega
 · rw [Zmr hJ hf (lt_of_not_ge he),sub_zero]
end ZbT
namespace ZbT
open MvPolynomial Module RingTheory.Sequence
open scoped BigOperators
variable {K ι:Type*} [Field K] [Fintype ι]
lemma ZkP (rs:List (P (K:=K) (ι:=ι)))
   (hh:∀p∈rs,∃d,p.IsHomogeneous d):HomIdeal (Ideal.ofList rs):=by
 letI:GradedAlgebra (homogeneousSubmodule ι K):=MvPolynomial.gradedAlgebra
 have hs:(Ideal.ofList rs).IsHomogeneous (homogeneousSubmodule ι K):=by
   apply Ideal.homogeneous_span
   intro p hp
   exact hh p hp
 intro p hp k
 exact homogeneousComponent_mem_of_mem hs hp k
lemma Zfm (rs:List (P (K:=K) (ι:=ι)))
   (hr:IsRegular (P (K:=K) (ι:=ι)) rs) (k:ℕ) (hk:k<rs.length):
   ∀q,rs[k]*q∈Ideal.ofList (rs.take k)→q∈Ideal.ofList (rs.take k):=by
 have h:=hr.toIsWeaklyRegular.regular_mod_prev k hk
 rw [Ideal.smul_eq_mul,Ideal.mul_top] at h
 have hc:=(isSMulRegular_on_quot_iff_lsmul_comap_le _ _).mp h
 intro q hq
 apply hc
 simpa only [Submodule.mem_comap,LinearMap.lsmul_apply,smul_eq_mul] using hq
lemma Zgp (rs:List (P (K:=K) (ι:=ι)))
   (hr:IsRegular (P (K:=K) (ι:=ι)) rs) (k:ℕ) (hk:k<rs.length):rs[k]≠0:=by
 intro hz
 have h1:=Zfm rs hr k hk 1 (by rw [hz,zero_mul];exact Ideal.zero_mem _)
 have hle:Ideal.ofList (rs.take k)≤Ideal.ofList rs:=
   Ideal.span_mono (fun p hp => List.mem_of_mem_take hp)
 have htop:=hr.top_ne_smul
 rw [Ideal.smul_eq_mul,Ideal.mul_top] at htop
 exact htop (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one).symm
lemma ZaC (rs:List (P (K:=K) (ι:=ι))) (d:ℕ→ℕ)
   (hh:∀k (hk:k<rs.length),(rs[k]).IsHomogeneous (d k))
   (hr:IsRegular (P (K:=K) (ι:=ι)) rs):
   Zmq (Ideal.ofList rs)=
     (∏k∈Finset.range rs.length,(1-(D5P.X:D5P ℤ)^(d k)))*Zmq (⊥:Ideal (P (K:=K) (ι:=ι))):=by
 have hhom:∀p∈rs,∃e,p.IsHomogeneous e:=by
   intro p hp
   obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hp
   exact ⟨d k,hh k hk⟩
 have h:∀k,k≤rs.length→Zmq (Ideal.ofList (rs.take k))=
     (∏i∈Finset.range k,(1-(D5P.X:D5P ℤ)^(d i)))*
       Zmq (⊥:Ideal (P (K:=K) (ι:=ι))):=by
   intro k
   induction k with
   | zero => intro hk;simp only [List.take_zero,Ideal.ofList_nil,Finset.range_zero,Finset.prod_empty,one_mul]
   | succ k ih =>
     intro hk
     have hlt:k<rs.length:=Nat.lt_of_succ_le hk
     have he:Ideal.ofList (rs.take (k+1))=
         Ideal.ofList (rs.take k)⊔Ideal.span {rs[k]}:=by
       rw [List.take_succ_eq_append_getElem hlt,Ideal.ofList_append,Ideal.ofList_singleton]
     rw [he,ZeR (ZkP _ (fun p hp => hhom p (List.mem_of_mem_take hp)))
       (hh k hlt) (Zgp rs hr k hlt) (Zfm rs hr k hlt),
       ih (Nat.le_of_succ_le hk),Finset.prod_range_succ]
     ring
 simpa only [List.take_length] using h rs.length le_rfl
end ZbT
namespace ZbT
open MvPolynomial Module
variable {K ι:Type*} [Field K] [Fintype ι]
noncomputable def originIdeal:Ideal (P (K:=K) (ι:=ι)):=
 RingHom.ker (MvPolynomial.constantCoeff:P (K:=K) (ι:=ι)→+*K)
noncomputable def Zlz:K ≃ₗ[K] grade (K:=K) (ι:=ι) 0 where
 toFun c:=⟨C c,MvPolynomial.isHomogeneous_C ι c⟩
 invFun p:=MvPolynomial.coeff 0 p.val
 left_inv c:=by simp
 right_inv p:=by
   apply Subtype.ext
   have hd:p.val.totalDegree=0:=(MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr p.property
   exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd).symm
 map_add' c d:=by apply Subtype.ext;exact map_add _ _ _
 map_smul' c d:=by
   apply Subtype.ext
   change C (c*d)=c•C d
   rw [MvPolynomial.smul_eq_C_mul,map_mul]
lemma Zef:idealGrade (originIdeal (K:=K) (ι:=ι)) 0=⊥:=by
 apply eq_bot_iff.mpr
 intro p hp
 change p=0
 have hc:MvPolynomial.coeff 0 p=0:=hp.1
 have hd:=(MvPolynomial.totalDegree_zero_iff_isHomogeneous ι).mpr hp.2
 have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
 rw [he,hc,map_zero]
lemma ZeS (k:ℕ) (hk:0<k):
   idealGrade (originIdeal (K:=K) (ι:=ι)) k=grade k:=by
 apply inf_eq_right.mpr
 intro p hp
 change MvPolynomial.coeff 0 p=0
 apply hp.coeff_eq_zero
 simpa only [map_zero] using hk.ne
lemma ZgW:hilbert (originIdeal (K:=K) (ι:=ι)) 0=1:=by
 rw [hilbert,Zef,finrank_bot,Nat.sub_zero]
 rw [←(Zlz (K:=K) (ι:=ι)).finrank_eq,Module.finrank_self]
lemma ZhZ (k:ℕ) (hk:0<k):
   hilbert (originIdeal (K:=K) (ι:=ι)) k=0:=by
 rw [hilbert,ZeS k hk,Nat.sub_self]
lemma ZfX:Zmq (originIdeal (K:=K) (ι:=ι))=1:=by
 apply D5P.ext
 intro k
 rw [Zmq,D5P.coeff_mk]
 by_cases hk:k=0
 · subst k
   rw [ZgW]
   simp
 · rw [ZhZ k (Nat.pos_of_ne_zero hk)]
   simp [D5P.coeff_one,hk]
lemma ZiH (n:ℕ):
   Ideal.ofList (List.ofFn (fun i : Fin n => (X i : MvPolynomial (Fin n) K)))=
     originIdeal (K:=K) (ι:=Fin n):=by
 classical
 have hr : {p : MvPolynomial (Fin n) K | p∈List.ofFn (fun i : Fin n => (X i : MvPolynomial (Fin n) K))}=
     X '' (Set.univ:Set (Fin n)):=by
   ext p
   simp only [Set.mem_setOf_eq,List.mem_ofFn,Set.mem_image,Set.mem_univ,true_and]
 rw [Ideal.ofList,hr]
 ext p
 rw [MvPolynomial.mem_ideal_span_X_image]
 constructor
 · intro hp
   change MvPolynomial.coeff 0 p=0
   by_contra hc
   obtain ⟨i,hi,hne⟩:=hp 0 (MvPolynomial.mem_support_iff.mpr hc)
   exact hne rfl
 · intro hp d hd
   change MvPolynomial.coeff 0 p=0 at hp
   by_contra hn
   have hdz:d=0:=by
     apply Finsupp.ext
     intro i
     by_contra hi
     exact hn ⟨i,Set.mem_univ i,hi⟩
   subst d
   exact (MvPolynomial.mem_support_iff.mp hd) hp
end ZbT
namespace ZbT
open MvPolynomial Module
open scoped BigOperators
variable {K ι:Type*} [Field K] [Fintype ι]
lemma ZC (J:Ideal (P (K:=K) (ι:=ι)))
   (hJ:HomIdeal J) (Q:Polynomial ℤ) (hQ:Zmq J=(Q:D5P ℤ)):
   Module.Finite K (P (K:=K) (ι:=ι)⧸J)∧
     (finrank K (P (K:=K) (ι:=ι)⧸J):ℤ)=Q.eval 1:=by
 classical
 have hc (k:ℕ):(hilbert J k:ℤ)=Q.coeff k:=by
   have h:=congrArg (D5P.coeff k) hQ
   simpa only [Zmq,D5P.coeff_mk,Polynomial.coeff_coe] using h
 have hcut:∀k,Q.natDegree<k→ZmN J k=⊥:=by
   intro k hk
   have h:=hc k
   rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk] at h
   have hzero:hilbert J k=0:=by exact_mod_cast h
   have hg:finrank K (ZmN J k)=0:=(ZeM J k).trans hzero
   haveI:Subsingleton (ZmN J k):=Module.finrank_zero_iff.mp hg
   exact Submodule.subsingleton_iff_eq_bot.mp inferInstance
 obtain ⟨hf,hr⟩:=ZS J hJ Q.natDegree hcut
 refine ⟨hf,?_⟩
 calc
   (finrank K (P (K:=K) (ι:=ι)⧸J):ℤ)=
       ∑i:Fin (Q.natDegree+1),(hilbert J i.val:ℤ):=by exact_mod_cast hr
   _=∑i:Fin (Q.natDegree+1),Q.coeff i.val:=Finset.sum_congr rfl (fun i hi => hc i.val)
   _=∑k∈Finset.range (Q.natDegree+1),Q.coeff k:=Fin.sum_univ_eq_sum_range _ _
   _=Q.eval 1:=by simp only [Polynomial.eval_eq_sum_range,one_pow,mul_one]
noncomputable def Zly (e:ℕ):Polynomial ℤ:=∑k∈Finset.range e,Polynomial.X^k
noncomputable def geomProduct (d:ℕ→ℕ) (n:ℕ):Polynomial ℤ:=
 ∏k∈Finset.range n,Zly (d k)
lemma Zih {α:Type*} (s:Finset α) (f:α→Polynomial ℤ):
   ((∑a∈s,f a:Polynomial ℤ):D5P ℤ)=∑a∈s,(f a:D5P ℤ):=
 map_sum Polynomial.coeToPowerSeries.ringHom f s
lemma Zhm {α:Type*} (s:Finset α) (f:α→Polynomial ℤ):
   ((∏a∈s,f a:Polynomial ℤ):D5P ℤ)=∏a∈s,(f a:D5P ℤ):=
 map_prod Polynomial.coeToPowerSeries.ringHom f s
lemma ZeQ (e:ℕ):
   (1-(D5P.X:D5P ℤ))*(Zly e:D5P ℤ)=
     1-D5P.X^e:=by
 simpa only [Zly,Zih,Polynomial.coe_pow,Polynomial.coe_X] using
   mul_neg_geom_sum (D5P.X:D5P ℤ) e
lemma ZhY (d:ℕ→ℕ) (n:ℕ):
   (∏k∈Finset.range n,(1-(D5P.X:D5P ℤ)^(d k)))=
     (1-D5P.X)^n*(geomProduct d n:D5P ℤ):=by
 simp_rw [←ZeQ]
 rw [Finset.prod_mul_distrib]
 simp only [Finset.prod_const,Finset.card_range,geomProduct,Zhm]
lemma ZjE (d:ℕ→ℕ) (n:ℕ):
   (geomProduct d n).eval 1=((∏k∈Finset.range n,d k:ℕ):ℤ):=by
 simp only [geomProduct,Zly,Polynomial.eval_prod,Polynomial.eval_finsetSum,
   Polynomial.eval_pow,Polynomial.eval_X,one_pow,Finset.sum_const,Finset.card_range,
   nsmul_eq_mul,mul_one,Nat.cast_prod]
lemma ZK (rs:List (P (K:=K) (ι:=ι))) (d:ℕ→ℕ)
   (hh:∀k (hk:k<rs.length),(rs[k]).IsHomogeneous (d k))
   (hr:RingTheory.Sequence.IsRegular (P (K:=K) (ι:=ι)) rs)
   (hcoord:(1-(D5P.X:D5P ℤ))^rs.length*
     Zmq (⊥:Ideal (P (K:=K) (ι:=ι)))=1):
   Zmq (Ideal.ofList rs)=(geomProduct d rs.length:D5P ℤ):=by
 rw [ZaC rs d hh hr,ZhY]
 calc
   (1-D5P.X)^rs.length*(geomProduct d rs.length:D5P ℤ)*Zmq (⊥:Ideal (P (K:=K) (ι:=ι)))=
       (geomProduct d rs.length:D5P ℤ)*
         ((1-D5P.X)^rs.length*Zmq (⊥:Ideal (P (K:=K) (ι:=ι)))):=by ring
   _=_:=by rw [hcoord,mul_one]
lemma Zba (rs:List (P (K:=K) (ι:=ι))) (d:ℕ→ℕ)
   (hh:∀k (hk:k<rs.length),(rs[k]).IsHomogeneous (d k))
   (hr:RingTheory.Sequence.IsRegular (P (K:=K) (ι:=ι)) rs)
   (hcoord:(1-(D5P.X:D5P ℤ))^rs.length*
     Zmq (⊥:Ideal (P (K:=K) (ι:=ι)))=1):
   Module.Finite K (P (K:=K) (ι:=ι)⧸Ideal.ofList rs)∧
     finrank K (P (K:=K) (ι:=ι)⧸Ideal.ofList rs)=∏k∈Finset.range rs.length,d k:=by
 have hhom:HomIdeal (Ideal.ofList rs):=ZkP rs (by
   intro p hp
   obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hp
   exact ⟨d k,hh k hk⟩)
 obtain ⟨hf,hnum⟩:=ZC (Ideal.ofList rs) hhom
   (geomProduct d rs.length) (ZK rs d hh hr hcoord)
 refine ⟨hf,?_⟩
 rw [ZjE] at hnum
 exact_mod_cast hnum
end ZbT
namespace Zfx
open MvPolynomial RingTheory.Sequence
open scoped BigOperators
lemma ZdW (n:ℕ):
   IsRegular (MvPolynomial (Fin n) ℂ) (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) ℂ))):=by
 apply ZaL.Zer n _ (by simp)
 · intro p hp
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
   exact ⟨1,MvPolynomial.isHomogeneous_X _ _⟩
 · intro p hp
   funext i
   have hx:(X i:MvPolynomial (Fin n) ℂ)∈Ideal.ofList
       (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) ℂ))):=
     Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩)
   simpa only [aeval_X,Pi.zero_apply] using hp _ hx
 · rw [Ideal.ofList,zeroLocus_span]
   intro p hp
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
   simp only [aeval_X,Pi.zero_apply]
lemma ZhN (n:ℕ):
   (1-(D5P.X:D5P ℤ))^n*
     ZbT.Zmq (⊥:Ideal (MvPolynomial (Fin n) ℂ))=1:=by
 have hh : ∀k (hk : k<(List.ofFn (fun i : Fin n => (X i : MvPolynomial (Fin n) ℂ))).length),
     (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) ℂ)))[k].IsHomogeneous 1:=by
   intro k hk
   simp only [List.getElem_ofFn]
   exact MvPolynomial.isHomogeneous_X _ _
 have he:=ZbT.ZaC
   (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) ℂ))) (fun _ => 1)
   hh (ZdW n)
 rw [ZbT.ZiH,
   ZbT.ZfX] at he
 simpa only [List.length_ofFn,pow_one,Finset.prod_const,Finset.card_range] using he.symm
lemma Zfd (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (k:ℕ) (hk:k<(ZmC n c h).length):
   (ZmC n c h)[k].IsHomogeneous (2*h k+2-(c k).val):=by
 simp only [ZmC,List.getElem_ofFn]
 exact ZeO n c (fun j => coordinate n j^2) (coordinate n)
   (fun j => by simpa only [one_mul] using (ZdX n j).pow 2)
   (ZdX n) h k
lemma ZjO (n:ℕ) (c:ℕ→Fin 3) (h:ℕ→ℕ)
   (h0:h 0=0) (hstep:∀i,i<n→h (i+1)+(c i).val=h i+1):
   Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸ZlT n c h)=
     ∏k∈Finset.range n,(2*h k+2-(c k).val):=by
 have he:=ZbT.Zba (ZmC n c h)
   (fun k => 2*h k+2-(c k).val) (Zfd n c h)
   (Zfc n c h h0 hstep) ?_
 · have hl:=he.2
   change Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸Ideal.ofList (ZmC n c h))=
     ∏k∈Finset.range (ZmC n c h).length,(2*h k+2-(c k).val) at hl
   rw [Zhk,Zgl] at hl
   exact hl
 · simpa only [Zgl] using ZhN n
end Zfx
namespace ZbT
open MvPolynomial
variable {K ι:Type*} [Field K] [Fintype ι]
lemma ZfY (M:Submonoid (P (K:=K) (ι:=ι)))
   (hM:∀u∈M,MvPolynomial.coeff 0 u≠0) (S:Type*) [CommRing S]
   [Algebra (P (K:=K) (ι:=ι)) S] [IsLocalization M S]
   (J:Ideal (P (K:=K) (ι:=ι))) (hJ:HomIdeal J)
   (hirr:∀L N:Ideal S,L⊓N=J.map (algebraMap (P (K:=K) (ι:=ι)) S)→
     L=J.map (algebraMap (P (K:=K) (ι:=ι)) S)∨
     N=J.map (algebraMap (P (K:=K) (ι:=ι)) S)):
   ∀L N:Ideal (P (K:=K) (ι:=ι)),L⊓N=J→L=J∨N=J:=by
 intro L N hLN
 have he:L.map (algebraMap (P (K:=K) (ι:=ι)) S)⊓
     N.map (algebraMap (P (K:=K) (ι:=ι)) S)=
     J.map (algebraMap (P (K:=K) (ι:=ι)) S):=by
   rw [←IsLocalization.map_inf M S,hLN]
 rcases hirr _ _ he with hL|hN
 · left
   apply le_antisymm ?_ (by rw [←hLN];exact inf_le_left)
   intro p hp
   apply (ZcD M hM S J hJ p).mp
   rw [←hL]
   exact Ideal.mem_map_of_mem _ hp
 · right
   apply le_antisymm ?_ (by rw [←hLN];exact inf_le_right)
   intro p hp
   apply (ZcD M hM S J hJ p).mp
   rw [←hN]
   exact Ideal.mem_map_of_mem _ hp
end ZbT
namespace Zaw
open MvPolynomial
variable {K:Type*} [Field K]
lemma Zdm (n:ℕ):
   RingHom.ker (MvPolynomial.constantCoeff:MvPolynomial (Fin n) K→+*K)=
     vanishingIdeal K {(0:Fin n→K)}:=by
 ext p
 rw [RingHom.mem_ker,mem_vanishingIdeal_singleton_iff]
 change MvPolynomial.constantCoeff p=0↔aeval (fun _:Fin n => (0:K)) p=0
 rw [aeval_zero',Algebra.algebraMap_self]
 rfl
end Zaw
namespace ZaL
open MvPolynomial IsLocalRing RingTheory.Sequence
variable {K:Type*} [Field K] [IsAlgClosed K]
lemma Zbb (n:ℕ) (rs:List (MvPolynomial (Fin n) K))
   (hlen:rs.length=n)
   (hzero:∀x∈zeroLocus K (Ideal.ofList rs),x=0)
   (horg:(0:Fin n→K)∈zeroLocus K (Ideal.ofList rs)):
   IsRegular (Localization.AtPrime (vanishingIdeal K {(0:Fin n→K)}))
     (rs.map (algebraMap (MvPolynomial (Fin n) K)
       (Localization.AtPrime (vanishingIdeal K {(0:Fin n→K)})))):=by
 classical
 let P:=MvPolynomial (Fin n) K
 let m:Ideal P:=vanishingIdeal K {(0:Fin n→K)}
 haveI:m.IsMaximal:=by dsimp [m];infer_instance
 let S:=Localization.AtPrime m
 letI:ZgF P:=MvPolynomial.isCM_of_isCM K n
 letI:D5LC S:=
   (Zdk P).mp inferInstance m inferInstance
 have hle:Ideal.ofList rs≤ m:=by
   intro p hp
   exact (mem_vanishingIdeal_singleton_iff _ p).mpr (horg p hp)
 have hmem:∀r∈rs.map (algebraMap P S),r∈maximalIdeal S:=by
   intro r hr
   obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
   exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S m p).mpr
     (hle (Ideal.subset_span hp))
 have ht:(Ideal.ofList (rs.map (algebraMap P S))).height=(rs.map (algebraMap P S)).length:=by
   apply le_antisymm (Ideal.ofList_height_le_length' _ hmem)
   have hg:=ZcV.ZlA (Ideal.ofList rs) hzero horg
   have hl:=IsLocalization.height_le_height_map m.primeCompl (A:=S) (Ideal.ofList rs)
   rw [Ideal.map_ofList] at hl
   have hheight:(n:ℕ∞)=(Ideal.ofList rs).height:=by
     simpa only [Fintype.card_fin] using hg.symm
   simpa only [List.length_map,hlen] using hheight.le.trans hl
 exact Zb _ hmem ht
lemma ZeE (n:ℕ):
   ∀x∈zeroLocus K (Ideal.ofList (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) K)))),x=0:=by
 intro x hx
 funext i
 have hm:(X i:MvPolynomial (Fin n) K)∈Ideal.ofList
     (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) K))):=
   Ideal.subset_span (List.mem_ofFn.mpr ⟨i,rfl⟩)
 simpa only [aeval_X,Pi.zero_apply] using hx _ hm
lemma ZbY (n:ℕ):
   (0:Fin n→K)∈zeroLocus K (Ideal.ofList (List.ofFn (fun i:Fin n => (X i:MvPolynomial (Fin n) K)))):=by
 rw [Ideal.ofList,zeroLocus_span]
 intro p hp
 obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
 simp only [aeval_X,Pi.zero_apply]
lemma ZbH (n:ℕ) (rs:List (MvPolynomial (Fin n) K))
   (hlen:rs.length=n) (hh:∀p∈rs,∃d,p.IsHomogeneous d)
   (hzero:∀x∈zeroLocus K (Ideal.ofList rs),x=0)
   (horg:(0:Fin n→K)∈zeroLocus K (Ideal.ofList rs)):
   ∀L N:Ideal (MvPolynomial (Fin n) K),L⊓N=Ideal.ofList rs→L=Ideal.ofList rs∨N=Ideal.ofList rs:=by
 classical
 let P:=MvPolynomial (Fin n) K
 let m:Ideal P:=vanishingIdeal K {(0:Fin n→K)}
 haveI:m.IsMaximal:=by dsimp [m];infer_instance
 let S:=Localization.AtPrime m
 let f:=algebraMap P S
 let xs:List P:=List.ofFn (fun i:Fin n => (X i:P))
 have hxs:Ideal.ofList xs=m:=by
   calc
     Ideal.ofList xs=ZbT.originIdeal (K:=K) (ι:=Fin n):=
       ZbT.ZiH (K:=K) n
     _=m:=by
       simpa only [ZbT.originIdeal,m] using
         Zaw.Zdm (K:=K) n
 have hmax:Ideal.map f m=maximalIdeal S:=IsLocalization.AtPrime.map_eq_maximalIdeal m S
 have hle:Ideal.ofList rs≤ m:=by
   intro p hp
   exact (mem_vanishingIdeal_singleton_iff _ p).mpr (horg p hp)
 have hlocle:Ideal.map f (Ideal.ofList rs)≤ maximalIdeal S:=by
   rw [←hmax]
   exact Ideal.map_mono hle
 have hrad:(Ideal.map f (Ideal.ofList rs)).radical=maximalIdeal S:=by
   apply le_antisymm
   · exact ((inferInstance:(maximalIdeal S).IsPrime).radical_le_iff).mpr hlocle
   · have he:(Ideal.ofList rs).radical=m:=
       ZcV.Zjd (Ideal.ofList rs) hzero horg
     calc
       maximalIdeal S=Ideal.map f m:=hmax.symm
       _=Ideal.map f (Ideal.ofList rs).radical:=congrArg (Ideal.map f) he.symm
       _≤(Ideal.map f (Ideal.ofList rs)).radical:=Ideal.map_radical_le f
 have hrad':(Ideal.ofList (rs.map f)).radical=maximalIdeal S:=by
   rw [←Ideal.map_ofList]
   exact hrad
 letI:IsArtinianRing (S⧸Ideal.ofList (rs.map f)):=
   Zex.ZI _ hrad'
 have hregx:IsRegular S (xs.map f):=
   Zbb n xs (by simp [xs]) (ZeE n) (ZbY n)
 have hregr:IsRegular S (rs.map f):=Zbb n rs hlen hzero horg
 have hxs':Ideal.ofList (xs.map f)=maximalIdeal S:=by
   rw [←Ideal.map_ofList,hxs]
   exact hmax
 have hirr:(Ideal.ofList (rs.map f)).isIrreducible:=
   Zex.Zas (xs.map f) (rs.map f)
     hxs' hregx hregr (by simp [xs,hlen])
 have hden:∀u∈m.primeCompl,MvPolynomial.coeff 0 u≠0:=by
   intro u hu hz
   apply hu
   apply (mem_vanishingIdeal_singleton_iff _ u).mpr
   change aeval (fun _:Fin n => (0:K)) u=0
   rw [aeval_zero',Algebra.algebraMap_self,constantCoeff_eq]
   exact hz
 apply ZbT.ZfY m.primeCompl hden S (Ideal.ofList rs)
   (Zia rs hh)
 intro L N hLN
 rw [Ideal.map_ofList] at hLN ⊢
 exact hirr.irr hLN
end ZaL
namespace Zmh
open MvPolynomial RingTheory.Sequence
open scoped BigOperators
noncomputable def powerList (n:ℕ):List (MvPolynomial (Fin n) ℂ):=
 List.ofFn (fun i:Fin n => ∑j:Fin n,(X j:MvPolynomial (Fin n) ℂ)^(2*i.val+2))
noncomputable def baseIdeal (n:ℕ):Ideal (MvPolynomial (Fin n) ℂ):=Ideal.ofList (powerList n)
lemma power_mem (n:ℕ) (k:ℕ) (hk:1≤k∧k≤n):
   (∑j:Fin n,(X j:MvPolynomial (Fin n) ℂ)^(2*k))∈baseIdeal n:=by
 have hi:k-1 < n:=by omega
 apply Ideal.subset_span
 apply List.mem_ofFn.mpr
 refine ⟨⟨k-1,hi⟩,?_⟩
 congr 1
 funext j
 congr 1
 change 2*(k-1)+2=2*k
 omega
lemma origin_only (n:ℕ):∀x∈zeroLocus ℂ (baseIdeal n),x=0:=by
 intro x hx
 have he := Znc.ZY (fun i : Fin n => x i^2) n
   (by simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_image_le (s:=Finset.univ) (f:=fun i:Fin n => x i^2))
   (fun r hr1 hrn => ?_)
 · funext i
   have hsq:=he i
   exact (pow_eq_zero_iff (by decide:(2:ℕ)≠0)).mp hsq
 · have hm:=hx _ (power_mem n r ⟨hr1,hrn⟩)
   simpa only [map_sum,map_pow,aeval_X,pow_mul,Pi.zero_apply] using hm
lemma Zja (n k:ℕ) (hk:k < (powerList n).length):
   ((powerList n)[k]).IsHomogeneous (2*k+2):=by
 simp only [powerList,List.getElem_ofFn]
 apply MvPolynomial.IsHomogeneous.sum
 intro j hj
 simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℂ j).pow (2*k+2)
lemma homogeneous (n:ℕ) (p:MvPolynomial (Fin n) ℂ) (hp:p∈powerList n):
   ∃d,p.IsHomogeneous d:=by
 obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hp
 exact ⟨_,Zja n k hk⟩
lemma ZmW (n:ℕ):(0:Fin n→ℂ)∈zeroLocus ℂ (baseIdeal n):=by
 rw [baseIdeal,Ideal.ofList,zeroLocus_span]
 intro p hp
 obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
 simp only [map_sum,map_pow,aeval_X,Pi.zero_apply,zero_pow (by omega:2*i.val+2≠0),Finset.sum_const_zero]
lemma regular (n:ℕ):IsRegular (MvPolynomial (Fin n) ℂ) (powerList n):=
 ZaL.Zer n _ (by simp [powerList])
   (homogeneous n) (origin_only n) (ZmW n)
lemma length (n:ℕ):
   Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸baseIdeal n)=∏k∈Finset.range n,(2*k+2):=by
 have he := ZbT.Zba (powerList n) (fun k => 2*k+2)
   (Zja n) (regular n) (by simpa only [powerList,List.length_ofFn] using Zfx.ZhN n)
 have hl:=he.2
 change Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸Ideal.ofList (powerList n))=
   ∏k∈Finset.range (powerList n).length,(2*k+2) at hl
 rw [show (powerList n).length=n by simp only [powerList,List.length_ofFn]] at hl
 exact hl
lemma irreducible (n:ℕ):
   ∀L N:Ideal (MvPolynomial (Fin n) ℂ),L⊓N=baseIdeal n→L=baseIdeal n∨N=baseIdeal n:=
 ZaL.ZbH n _ (by simp [powerList])
   (homogeneous n) (origin_only n) (ZmW n)
end Zmh
namespace ZdK
open MvPolynomial
variable {K ι:Type*} [Field K] [DecidableEq ι]
noncomputable def shearHom (i j:ι) (c:K):MvPolynomial ι K→ₐ[K] MvPolynomial ι K:=
 aeval (fun k => if k=i then X i+C c*X j else X k)
lemma shearHom_X (i j k:ι) (c:K):
 shearHom i j c (X k)=if k=i then X i+C c*X j else X k:=by simp [shearHom]
lemma shear_comp (i j:ι) (hij:i≠j) (c d:K):
   (shearHom i j c).comp (shearHom i j d)=shearHom i j (c+d):=by
 apply MvPolynomial.algHom_ext
 intro k
 by_cases hk:k=i
 · subst k
   simp [AlgHom.comp_apply,shearHom,hij.symm,map_add] <;> ring
 · simp [shearHom,hk]
lemma shear_zero (i j:ι):shearHom (K:=K) i j 0=AlgHom.id K (MvPolynomial ι K):=by
 apply MvPolynomial.algHom_ext
 intro k
 by_cases hk:k=i
 · subst k;simp [shearHom]
 · simp [shearHom,hk]
noncomputable def shear (i j:ι) (hij:i≠j) (c:K):
   MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K:=
 AlgEquiv.ofAlgHom (shearHom i j c) (shearHom i j (-c))
   (by rw [shear_comp i j hij,add_neg_cancel,shear_zero])
   (by rw [shear_comp i j hij,neg_add_cancel,shear_zero])
lemma Zfi (i j:ι) (hij:i≠j) (c:K):
   Prime (X i+C c*X j:MvPolynomial ι K):=by
 have h:Prime (shear i j hij c (X i)):=
   (MulEquiv.prime_iff (shear i j hij c)).mpr (MvPolynomial.X_prime (R:=K) (i:=i))
 change Prime (shearHom i j c (X i)) at h
 rw [shearHom_X,if_pos rfl] at h
 exact h
lemma ZjQ (i j:ι) (hij:i≠j):
   Prime (X i-X j:MvPolynomial ι K):=by
 simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using Zfi (K:=K) i j hij (-1)
lemma prime_sum (i j:ι) (hij:i≠j):Prime (X i+X j:MvPolynomial ι K):=by
 simpa only [map_one,one_mul] using Zfi (K:=K) i j hij 1
end ZdK
namespace ZdK
variable {R:Type*} [CommRing R]
lemma Zel (a xi xj eps bi bj:R) (hp:Prime a)
   (ha:a=xi-eps*xj) (hn:¬a∣xj) (he:a∣xi*bi+xj*bj):a∣bj+eps*bi:=by
 have hmul:a∣xj*(bj+eps*bi):=by
   have h:=he.sub (dvd_mul_right a bi)
   convert h using 1 <;> rw [ha] <;> ring
 exact (hp.dvd_mul.mp hmul).resolve_left hn
end ZdK
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K ι:Type*} [Field K] [Fintype ι] [DecidableEq ι]
noncomputable def ZjK (v:ι→K):MvPolynomial ι K:=∑i,C (v i)*X i
lemma eval_linear (v w:ι→K):aeval w (ZjK v)=∑i,v i*w i:=by
 simp only [ZjK,map_sum,map_mul,aeval_C,aeval_X,Algebra.algebraMap_self,RingHom.id_apply]
lemma ZhS (v:ι→K) (i:ι) (a:K):
   aeval (Pi.single i a) (ZjK v)=v i*a:=by
 rw [eval_linear]
 simp [Pi.single_apply]
lemma ZkC (v u w:ι→K):
   aeval (u-w) (ZjK v)=aeval u (ZjK v)-aeval w (ZjK v):=by
 simp only [eval_linear,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma ZjC (v w:ι→K) (a:K):
   aeval (a•w) (ZjK v)=a*aeval w (ZjK v):=by
 simp only [eval_linear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 ring
lemma Zdo (v w:ι→K) (p:ι) (hp:v p=1)
   (hdiv:ZjK v∣ZjK w):∀q,w q=w p*v q:=by
 intro q
 let z:ι→K:=Pi.single q 1-v q•Pi.single p 1
 have hv:aeval z (ZjK v)=0:=by
   simp only [z,ZkC,ZhS,ZjC,hp,mul_one,mul_one,sub_self]
 have h:aeval z (ZjK v)∣aeval z (ZjK w):=
   map_dvd (aeval z:MvPolynomial ι K→ₐ[K] K) hdiv
 rw [hv,zero_dvd_iff] at h
 simp only [z,ZkC,ZhS,ZjC,mul_one] at h
 have he:=sub_eq_zero.mp h
 exact he.trans (mul_comm _ _)
end ZdK
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K]
abbrev OrderedPair (n:ℕ):={p:Fin n×Fin n//p.1<p.2}
abbrev RootForm (n:ℕ):=Fin n ⊕ (OrderedPair n×Bool)
def owner {n:ℕ}:RootForm n→Fin n
 | .inl i => i
 | .inr (p,b) => p.val.1
noncomputable def normal {n:ℕ}:RootForm n→Fin n→K
 | .inl i => Pi.single i 1
 | .inr (p,b) => Pi.single p.val.1 1+(if b then (1:K) else-1)•Pi.single p.val.2 1
noncomputable def Zmb {n:ℕ}:RootForm n→MvPolynomial (Fin n) K
 | .inl i => X i
 | .inr (p,b) => X p.val.1+(if b then 1 else-1)*X p.val.2
lemma Zdn {ι:Type*} [Fintype ι] [DecidableEq ι] (i:ι) (a:K):
   ZjK (Pi.single i a)=C a*X i:=by
 rw [ZjK,Finset.sum_eq_single i]
 · simp [Pi.single_apply]
 · intro j hj hji
   simp [Pi.single_apply,hji]
 · simp
lemma Zga {ι:Type*} [Fintype ι] [DecidableEq ι] (v w:ι→K):
   ZjK (v+w)=ZjK v+ZjK w:=by
 simp only [ZjK,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
lemma ZeU {ι:Type*} [Fintype ι] [DecidableEq ι] (a:K) (v:ι→K):
   ZjK (a•v)=C a*ZjK v:=by
 simp only [ZjK,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum,mul_assoc]
lemma Zgb {ι:Type*} [Fintype ι] [DecidableEq ι] (v:ι→K):
   ZjK (-v)=-ZjK v:=by
 simp only [ZjK,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib]
lemma ZcI {n:ℕ} (r:RootForm n):
   Zmb (K:=K) r=ZjK (normal (K:=K) r):=by
 rcases r with i|⟨p,b⟩
 · simp only [Zmb,normal,Zdn,map_one,one_mul]
 · cases b <;>
     simp [Zmb,normal,Zga,ZeU,Zdn,Zgb]
lemma normal_owner {n:ℕ} (r:RootForm n):normal (K:=K) r (owner r)=1:=by
 rcases r with i|⟨p,b⟩
 · simp [normal,owner,Pi.single_apply]
 · cases b <;> simp [normal,owner,Pi.single_apply,p.property.ne]
lemma normal_below {n:ℕ} (r:RootForm n) (k:Fin n) (hk:k<owner r):
   normal (K:=K) r k=0:=by
 rcases r with i|⟨p,b⟩
 · simp only [owner] at hk
   simp [normal,Pi.single_apply,hk.ne]
 · simp only [owner] at hk
   have hj:k≠p.val.2:=(hk.trans p.property).ne
   cases b <;> simp [normal,Pi.single_apply,hk.ne,hj]
lemma Zgq {n:ℕ} (r:RootForm n):Prime (Zmb (K:=K) r):=by
 rcases r with i|⟨p,b⟩
 · exact MvPolynomial.X_prime
 · cases b
   · simpa [Zmb,sub_eq_add_neg] using
       ZjQ (K:=K) p.val.1 p.val.2 p.property.ne
   · simpa [Zmb] using
       prime_sum (K:=K) p.val.1 p.val.2 p.property.ne
lemma Zgi {n:ℕ} (r s:RootForm n)
   (hd:Zmb (K:=K) r∣Zmb (K:=K) s):owner r=owner s:=by
 have hc:=Zdo (normal (K:=K) r) (normal (K:=K) s) (owner r)
   (normal_owner r) (by simpa only [←ZcI] using hd)
 by_contra hn
 rcases lt_or_gt_of_ne hn with h|h
 · have he:=hc (owner s)
   rw [normal_owner,normal_below s (owner r) h,zero_mul] at he
   exact one_ne_zero he
 · have he:=hc (owner s)
   rw [normal_owner,normal_below r (owner s) h,mul_zero] at he
   exact one_ne_zero he
lemma ZeX {n:ℕ} (r s:RootForm n)
   (hd:Zmb (K:=K) r∣Zmb (K:=K) s):normal (K:=K) s=normal (K:=K) r:=by
 have ho:=Zgi r s hd
 have hc:=Zdo (normal (K:=K) r) (normal (K:=K) s) (owner r)
   (normal_owner r) (by simpa only [←ZcI] using hd)
 have he:normal (K:=K) s (owner r)=1:=by rw [ho];exact normal_owner s
 funext k
 simpa only [he,one_mul] using hc k
noncomputable def Zmv {n:ℕ} (c:Fin n→Fin 3):Finset (RootForm n):=
 Finset.univ.filter (fun r => c (owner r)=2)
noncomputable def ZmI {n:ℕ} (c:Fin n→Fin 3):Finset (RootForm n):=
 Finset.univ.filter (fun r => c (owner r)=0)
noncomputable def ZhK {n:ℕ} (c:Fin n→Fin 3):MvPolynomial (Fin n) K:=
 ∏r∈Zmv c,Zmb (K:=K) r
lemma ZbC {n:ℕ} (c:Fin n→Fin 3):ZhK (K:=K) c≠0:=by
 classical
 apply Finset.prod_ne_zero_iff.mpr
 intro r hr
 exact (Zgq r).ne_zero
lemma ZdB {n:ℕ} (c:Fin n→Fin 3) (r:RootForm n)
   (hr:c (owner r)=2):Zmb (K:=K) r∣ZhK (K:=K) c:=by
 classical
 apply Finset.dvd_prod_of_mem
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ r,hr⟩
lemma Zhc {α:Type*} [LinearOrder α] [DecidableEq α]
   (N:Finset α) (k a b:α) (hN:∀v∈N,v<k)
   (ha:a∈insert k N) (hb:b∈insert k N) (hab:a≠b):min a b∈N:=by
 rcases Finset.mem_insert.mp ha with hak|haN
 · subst a
   rcases Finset.mem_insert.mp hb with hbk|hbN
   · subst b
     exact False.elim (hab rfl)
   · rw [min_eq_right (hN b hbN).le]
     exact hbN
 · rcases Finset.mem_insert.mp hb with hbk|hbN
   · subst b
     rw [min_eq_left (hN a haN).le]
     exact haN
   · rcases le_total a b with h|h
     · rw [min_eq_left h]
       exact haN
     · rw [min_eq_right h]
       exact hbN
end ZdK
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma ZdC {n:ℕ} (r s:RootForm n)
   (ho:owner r=owner s) (hn:normal (K:=K) r=normal (K:=K) s):r=s:=by
 rcases r with i|⟨p,b⟩ <;> rcases s with j|⟨q,d⟩
 · exact congrArg Sum.inl ho
 · change i=q.val.1 at ho
   subst i
   have he:=congrFun hn q.val.2
   cases d <;> simp [normal,Pi.single_apply,q.property.ne,q.property.ne.symm] at he
 · change p.val.1=j at ho
   subst j
   have he:=congrFun hn p.val.2
   cases b <;> simp [normal,Pi.single_apply,p.property.ne,p.property.ne.symm] at he
 · change p.val.1=q.val.1 at ho
   have htwo:p.val.2=q.val.2:=by
     by_contra htwo
     have hfirst:p.val.2≠q.val.1:=by rw [←ho];exact p.property.ne.symm
     have he:=congrFun hn p.val.2
     cases b <;> cases d <;>
       simp [normal,Pi.single_apply,p.property.ne,p.property.ne.symm,hfirst,htwo] at he
   have hpq:p=q:=Subtype.ext (Prod.ext ho htwo)
   subst q
   have he:=congrFun hn p.val.2
   cases b <;> cases d <;> try rfl
   all_goals
     norm_num [normal,Pi.single_apply,p.property.ne,p.property.ne.symm] at he
   all_goals
     have hz:(2:K)=0:=by
       calc
         (2:K)=1+1:=by ring
         _=0:=by first | exact neg_eq_iff_add_eq_zero.mp he | exact eq_neg_iff_add_eq_zero.mp he
     exact False.elim (two_ne_zero hz)
lemma ZkZ {n:ℕ} (r s:RootForm n):
   Zmb (K:=K) r∣Zmb (K:=K) s↔r=s:=by
 refine ⟨fun h => ?_,fun h => h ▸ dvd_refl _⟩
 exact ZdC r s (Zgi r s h)
   (ZeX r s h).symm
end ZdK
namespace Zeu
open scoped BigOperators
variable {R α:Type*} [CommRing R] [IsDomain R] [DecidableEq α]
lemma Zjb (S:Finset α) (f:α→R) (z:R)
   (hp:∀a∈S,Prime (f a))
   (hd:∀a∈S,∀b∈S,a≠b→¬f a∣f b)
   (hz:∀a∈S,f a∣z):(∏a∈S,f a)∣z:=by
 classical
 induction S using Finset.induction_on generalizing z with
 | empty => simp
 | @insert a S ha ih =>
   have hpa:=hp a (Finset.mem_insert_self a S)
   obtain ⟨w,hw⟩:=hz a (Finset.mem_insert_self a S)
   have hs:(∏b∈S,f b)∣w:=by
     apply ih
     · exact fun b hb => hp b (Finset.mem_insert_of_mem hb)
     · exact fun b hb c hc hbc => hd b (Finset.mem_insert_of_mem hb)
         c (Finset.mem_insert_of_mem hc) hbc
     · intro b hb
       have hpb:=hp b (Finset.mem_insert_of_mem hb)
       have hba:¬f b∣f a:=hd b (Finset.mem_insert_of_mem hb) a
         (Finset.mem_insert_self a S) (by intro h;subst b;exact ha hb)
       exact (hpb.dvd_mul.mp (hw ▸ hz b (Finset.mem_insert_of_mem hb))).resolve_left hba
   rw [hw,Finset.prod_insert ha]
   exact mul_dvd_mul_left (f a) hs
end Zeu
namespace Zeu
open scoped BigOperators
variable {R α:Type*} [CommRing R] [IsDomain R] [DecidableEq α]
lemma Zfj (S:Finset α) (f:α→R) (e:α→ℕ) (z:R)
   (hp:∀a∈S,Prime (f a))
   (hd:∀a∈S,∀b∈S,a≠b→¬f a∣f b)
   (hz:∀a∈S,f a^(e a)∣z):(∏a∈S,f a^(e a))∣z:=by
 classical
 induction S using Finset.induction_on generalizing z with
 | empty => simp
 | @insert a S ha ih =>
   obtain ⟨w,hw⟩:=hz a (Finset.mem_insert_self a S)
   have hs:(∏b∈S,f b^(e b))∣w:=by
     apply ih
     · exact fun b hb => hp b (Finset.mem_insert_of_mem hb)
     · exact fun b hb c hc hbc => hd b (Finset.mem_insert_of_mem hb)
         c (Finset.mem_insert_of_mem hc) hbc
     · intro b hb
       have hpb:=hp b (Finset.mem_insert_of_mem hb)
       have hba:¬f b∣f a:=hd b (Finset.mem_insert_of_mem hb) a
         (Finset.mem_insert_self a S) (by intro h;subst b;exact ha hb)
       have hpow:¬f b∣f a^(e a):=fun h => hba (hpb.dvd_of_dvd_pow h)
       exact hpb.pow_dvd_of_dvd_mul_left (e b) hpow
         (hw ▸ hz b (Finset.mem_insert_of_mem hb))
   rw [hw,Finset.prod_insert ha]
   exact mul_dvd_mul_left _ hs
end Zeu
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
noncomputable def pairForm {n:ℕ} (a b:Fin n) (t:Bool):RootForm n:=
 if h:a=b then .inl a else .inr (⟨(min a b,max a b),min_lt_max.mpr h⟩,t)
def endpointSum {n:ℕ}:RootForm n→ℕ
 | .inl a => 2*a.val
 | .inr (p,t) => p.val.1.val+p.val.2.val
lemma ZfS {n:ℕ} (a b:Fin n) (hab:a≠b) (t:Bool):
   endpointSum (pairForm a b t)=a.val+b.val:=by
 rcases le_total a b with h|h
 · simp only [pairForm,dif_neg hab,endpointSum,min_eq_left h,max_eq_right h]
 · simp only [pairForm,dif_neg hab,endpointSum,min_eq_right h,max_eq_left h,Nat.add_comm]
lemma ZcE {n:ℕ} (a b d:Fin n) (hab:a≠b) (had:a≠d)
   (s t:Bool) (he:pairForm a b s=pairForm a d t):b=d∧s=t:=by
 have hv:=congrArg endpointSum he
 rw [ZfS a b hab,ZfS a d had] at hv
 have hbd:b=d:=Fin.ext (Nat.add_left_cancel hv)
 subst d
 refine ⟨rfl,?_⟩
 simpa only [pairForm,dif_neg hab,Sum.inr.injEq,Prod.mk.injEq,true_and] using he
lemma Zek {n:ℕ} (a b k:Fin n) (hab:a≠b) (t:Bool):
   pairForm a b t≠Sum.inl k:=by
 rw [pairForm,dif_neg hab]
 intro h
 cases h
lemma ZlQ {n:ℕ} (a b:Fin n) (hab:a≠b) (t:Bool):
 owner (pairForm a b t)=min a b:=by simp only [pairForm,dif_neg hab,owner]
lemma ZmM {n:ℕ} (a b:Fin n) (hab:a≠b):
   (X a^2-X b^2:MvPolynomial (Fin n) K)=
     (if a<b then 1 else-1)*Zmb (K:=K) (pairForm a b false)*
       Zmb (K:=K) (pairForm a b true):=by
 by_cases h:a<b
 · simp only [pairForm,dif_neg hab,if_pos h,Zmb,Bool.false_eq_true,↓reduceIte,
     min_eq_left h.le,max_eq_right h.le]
   ring
 · have hba:b<a:=lt_of_le_of_ne (le_of_not_gt h) hab.symm
   simp only [pairForm,dif_neg hab,if_neg h,Zmb,Bool.false_eq_true,↓reduceIte,
     min_eq_right hba.le,max_eq_left hba.le]
   ring
noncomputable def Zmw {n:ℕ} (S:Finset (Fin n)) (a:Fin n):Finset (RootForm n):=
 (S.erase a).biUnion (fun b => {pairForm a b false,pairForm a b true})
lemma Zej {n:ℕ} (S:Finset (Fin n)) (a:Fin n):
   (↑(S.erase a):Set (Fin n)).Pairwise (fun b d =>
     Disjoint ({pairForm a b false,pairForm a b true}:Finset (RootForm n))
       {pairForm a d false,pairForm a d true}):=by
 classical
 intro b hb d hd hbd
 have hab:a≠b:=(Finset.mem_erase.mp hb).1.symm
 have had:a≠d:=(Finset.mem_erase.mp hd).1.symm
 apply Finset.disjoint_left.mpr
 intro r hr hs
 simp only [Finset.mem_insert,Finset.mem_singleton] at hr hs
 rcases hr with rfl|rfl <;> rcases hs with hs|hs
 all_goals exact hbd (ZcE a b d hab had _ _ hs).1
lemma Zie {n:ℕ} (S:Finset (Fin n)) (a:Fin n):
   (∏b∈S.erase a,(X a^2-X b^2:MvPolynomial (Fin n) K))=
     (∏b∈S.erase a,(if a<b then (1:MvPolynomial (Fin n) K) else-1))*
       ∏r∈Zmw S a,Zmb (K:=K) r:=by
 classical
 rw [Zmw,Finset.prod_biUnion (Zej S a)]
 rw [←Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro b hb
 have hab:a≠b:=(Finset.mem_erase.mp hb).1.symm
 have hforms:pairForm a b false≠pairForm a b true:=by
   intro h
   have ht:=(ZcE a b b hab hab false true h).2
   cases ht
 rw [Finset.prod_pair hforms]
 simpa only [mul_assoc] using ZmM (K:=K) a b hab
lemma ZaF {n:ℕ} (c:Fin n→Fin 3)
   (N:Finset (Fin n)) (k a:Fin n) (ha:a∈insert k N)
   (hNk:∀v∈N,v<k) (hNc:∀v∈N,c v=2):
   Zmw (insert k N) a⊆Zmv c:=by
 classical
 intro r hr
 obtain ⟨b,hb,hr⟩:=Finset.mem_biUnion.mp hr
 have hab:a≠b:=(Finset.mem_erase.mp hb).1.symm
 have hbS:=(Finset.mem_erase.mp hb).2
 have hm:=Zhc N k a b hNk ha hbS hab
 simp only [Finset.mem_insert,Finset.mem_singleton] at hr
 rcases hr with rfl|rfl
 all_goals
   apply Finset.mem_filter.mpr
   refine ⟨Finset.mem_univ _,?_⟩
   rw [ZlQ a b hab]
   exact hNc _ hm
lemma ZaV {n:ℕ} (S:Finset (Fin n)) (a k:Fin n):
   Sum.inl k∉Zmw S a:=by
 classical
 intro hr
 obtain ⟨b,hb,hr⟩:=Finset.mem_biUnion.mp hr
 have hab:a≠b:=(Finset.mem_erase.mp hb).1.symm
 simp only [Finset.mem_insert,Finset.mem_singleton] at hr
 rcases hr with hr|hr
 all_goals exact Zek a b k hab _ hr.symm
lemma ZU {n:ℕ} (c:Fin n→Fin 3)
   (N:Finset (Fin n)) (k a:Fin n) (ha:a∈insert k N)
   (hNk:∀v∈N,v<k) (hNc:∀v∈N,c v=2):
   (∏b∈(insert k N).erase a,(X a^2-X b^2:MvPolynomial (Fin n) K))∣
     ZhK (K:=K) c:=by
 classical
 rw [Zie]
 have hu:IsUnit (∏b∈(insert k N).erase a,
     (if a<b then (1:MvPolynomial (Fin n) K) else-1)):=by
   apply IsUnit.prod_iff.mpr
   intro b hb
   split_ifs <;> simp
 have hd:(∏r∈Zmw (insert k N) a,Zmb (K:=K) r)∣
     ZhK (K:=K) c:=
   Finset.prod_dvd_prod_of_subset _ _ _ (ZaF c N k a ha hNk hNc)
 simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp hu) hd
end ZdK
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma Zau {n:ℕ} (c:Fin n→Fin 3)
   (N:Finset (Fin n)) (k a:Fin n) (ha:a∈insert k N)
   (hNk:∀v∈N,v<k) (hNc:∀v∈N,c v=2) (hca:c a=2):
   (X a*(∏b∈(insert k N).erase a,(X a^2-X b^2:MvPolynomial (Fin n) K)))∣
     ZhK (K:=K) c:=by
 classical
 let U:=Zmw (insert k N) a
 let e:MvPolynomial (Fin n) K:=∏b∈(insert k N).erase a,if a<b then 1 else-1
 have he:IsUnit e:=by
   apply IsUnit.prod_iff.mpr
   intro b hb
   split_ifs <;> simp
 have hi:(Sum.inl a:RootForm n)∉U:=ZaV _ _ _
 have hsub:insert (Sum.inl a) U⊆Zmv c:=by
   apply Finset.insert_subset_iff.mpr
   refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hca⟩,?_⟩
   exact ZaF c N k a ha hNk hNc
 have hd:(∏r∈insert (Sum.inl a) U,Zmb (K:=K) r)∣
     ZhK (K:=K) c:=Finset.prod_dvd_prod_of_subset _ _ _ hsub
 have hfac:X a*(∏b∈(insert k N).erase a,(X a^2-X b^2:MvPolynomial (Fin n) K))=
     e*(∏r∈insert (Sum.inl a) U,Zmb (K:=K) r):=by
   rw [Zie,Finset.prod_insert hi]
   change X a*(e*(∏r∈U,Zmb (K:=K) r))=
     e*(X a*(∏r∈U,Zmb (K:=K) r))
   ring
 rw [hfac]
 simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp he) hd
lemma Zbf {n:ℕ} (c:Fin n→Fin 3)
   (N:Finset (Fin n)) (k a:Fin n) (ha:a∈insert k N)
   (hNk:∀v∈N,v<k) (hNc:∀v∈N,c v=2) (w:MvPolynomial (Fin n) K)
   (hw:c a=2∨X a∣w):
   (X a*(∏b∈(insert k N).erase a,(X a^2-X b^2:MvPolynomial (Fin n) K)))∣
     ZhK (K:=K) c*w:=by
 rcases hw with hc|hw
 · exact (Zau c N k a ha hNk hNc hc).trans
     (dvd_mul_right _ _)
 · have hp:=ZU (K:=K) c N k a ha hNk hNc
   simpa only [mul_comm] using mul_dvd_mul hw hp
end ZdK
namespace ZcT
open scoped BigOperators
variable {R F ι:Type*} [CommRing R] [Field F]
lemma ZeK (f:R→+*F) (hinj:Function.Injective f)
   (D w p d:R) (hd:d≠0) (hdiv:d∣D*w):
   ∃q:R,f q=f D*(f w*f p/f d):=by
 obtain ⟨q,hq⟩:=hdiv
 have hdf:f d≠0:=fun hz => hd (hinj (hz.trans (map_zero f).symm))
 have he:f D*f w=f d*f q:=by rw [←map_mul,←map_mul,hq]
 refine ⟨q*p,?_⟩
 rw [←mul_div_assoc]
 apply (eq_div_iff hdf).mpr
 simp only [map_mul]
 calc
   (f q*f p)*f d=(f d*f q)*f p:=by ring
   _=(f D*f w)*f p:=congrArg (fun z:F => z*f p) he.symm
   _=f D*(f w*f p):=by ring
lemma ZeJ (f:R→+*F) (S:Finset ι) (z:ι→F)
   (hz:∀i∈S,∃p:R,f p=z i):∃p:R,f p=∑i∈S,z i:=by
 classical
 have he:∀i,∃p:R,f p=if i∈S then z i else 0:=by
   intro i
   by_cases hi:i∈S
   · simpa only [if_pos hi] using hz i hi
   · exact ⟨0,by rw [if_neg hi,map_zero]⟩
 choose p hp using he
 refine ⟨∑i∈S,p i,?_⟩
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 simpa only [if_pos hi] using hp i
end ZcT
namespace ZgD
variable {R ι:Type*} [CommRing R]
lemma ZlW (a:R) (S:Finset ι) (F G:ι→R)
   (h:∀i∈S,a∣F i-G i):a∣(∏i∈S,F i)-(∏i∈S,G i):=by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert i S hi ih =>
   rw [Finset.prod_insert hi,Finset.prod_insert hi]
   have h1:=(h i (Finset.mem_insert_self i S)).mul_right (∏j∈S,F j)
   have h2:=(ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).mul_left (G i)
   convert h1.add h2 using 1 <;> ring
lemma Zkw {a g h z:R} (hp:Prime a) (hg:¬a∣g) (hh:¬a∣h)
   (hd:a∣(g*h)*z):a∣z:=by
 rcases hp.dvd_mul.mp hd with hgh|hz
 · rcases hp.dvd_mul.mp hgh with h|h
   · exact (hg h).elim
   · exact (hh h).elim
 · exact hz
lemma Zjx {a c d g h:R} (hc:a∣c-d) (hg:a∣g-h):a∣c*h-d*g:=by
 have hs:=(hc.mul_right h).sub (hg.mul_left d)
 convert hs using 1 <;> ring
lemma normal_euler {a xp xq gp gq cp cq b w ap aq:R}
   (hp:Prime a) (hgp:¬a∣gp) (hgq:¬a∣gq)
   (hc:a∣cp-cq) (hg:a∣gp-gq)
   (hep:xp*gp*ap=b*w*cp) (heq:xq*gq*aq=-(b*w*cq)):
   a∣xp*ap+xq*aq:=by
 have hx:a∣(gp*gq)*(xp*ap+xq*aq):=by
   have hd:=(Zjx hc hg).mul_left (b*w)
   convert hd using 1
   calc
     gp*gq*(xp*ap+xq*aq)=(xp*gp*ap)*gq+(xq*gq*aq)*gp:=by ring
     _=b*w*(cp*gq-cq*gp):=by rw [hep,heq];ring
 exact Zkw hp hgp hgq hx
lemma tangent {a xp xq eps gp gq cp cq b ap aq:R}
   (hp:Prime a) (hgp:¬a∣gp) (hgq:¬a∣gq)
   (hcoord:a∣xp-eps*xq) (hc:a∣cp-cq) (hg:a∣gp-gq)
   (hep:gp*ap=b*xp*cp) (heq:gq*aq=b*xq*cq):a∣ap-eps*aq:=by
 have hd:a∣xp*cp*gq-eps*xq*cq*gp:=by
   have h1:=(hcoord.mul_right cp).mul_right gq
   have h2:=(Zjx hc hg).mul_left (eps*xq)
   convert h1.add h2 using 1 <;> ring
 have hx:a∣(gp*gq)*(ap-eps*aq):=by
   have hh:=hd.mul_left b
   convert hh using 1
   calc
     gp*gq*(ap-eps*aq)=(gp*ap)*gq-eps*(gq*aq)*gp:=by ring
     _=b*(xp*cp*gq-eps*xq*cq*gp):=by rw [hep,heq];ring
 exact Zkw hp hgp hgq hx
lemma vanishes {a d b w c v:R} (hp:Prime a) (ha:a∣b) (hd:¬a∣d)
   (he:d*v=b*w*c):a∣v:=by
 have hv:a∣d*v:=by rw [he];exact (ha.mul_right w).mul_right c
 exact (hp.dvd_mul.mp hv).resolve_left hd
end ZgD
namespace Zmi
open scoped BigOperators
lemma ZiT {K:Type*} [CommRing K] {n:ℕ}
   (neg:Fin n→Bool) (A:Matrix (Fin n) (Fin n) K)
   (hneg:∀i j,neg i=true→A i j≠0→neg j=true∧j.val≤ i.val)
   (hpos:∀i j,neg i=false→A i j≠0→neg j=true∨i.val≤j.val):
   A.det=∏i,A i i:=by
 let p:Fin n→Prop:=fun i => neg i=true
 have hblock:∀i,p i→∀j,¬ p j→A i j=0:=by
   intro i hi j hj
   by_contra h
   exact hj (hneg i j hi h).1
 have hntri:(A.toSquareBlockProp p).IsLowerTriangular:=by
   intro i j hij
   by_contra h
   have hh:=(hneg i.val j.val i.property h).2
   change i.val.val < j.val.val at hij
   omega
 have hptri : (A.toSquareBlockProp (fun i => ¬ p i)).IsUpperTriangular := by
   intro i j hij
   by_contra h
   have hi:neg i.val=false:=Bool.eq_false_iff.mpr i.property
   rcases hpos i.val j.val hi h with hj | hj
   · exact j.property hj
   · change j.val.val < i.val.val at hij
     omega
 rw [Matrix.twoBlockTriangular_det' A p hblock,
   Matrix.det_of_isLowerTriangular _ hntri,Matrix.det_of_isUpperTriangular hptri]
 exact Fintype.prod_subtype_mul_prod_subtype p (fun i => A i i)
variable {K:Type*} [Field K] {n:ℕ}
def ZlI (c:Fin n→Fin 3) (i:Fin n):Finset (Fin n):=
 Finset.univ.filter fun j => j.val < i.val∧c j=2
def nodeSet (c:Fin n→Fin 3) (i k:Fin n):Finset (Fin n):=
 insert k (ZlI c i)
def ZjJ (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i k a:Fin n):K:=
 if a∈nodeSet c i k then
   C i (x a^2)/(x a* ∏b∈(nodeSet c i k).erase a,(x a^2-x b^2))
 else 0
def signedMatrix (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K):Matrix (Fin n) (Fin n) K:=fun i a =>
 if c i=2 then ZjJ c x C i i a
 else if c i=1 then x i*ZjJ c x C i i a
 else ∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val ≤ k.val),
   x k^2*ZjJ c x C i k a
lemma ZcC (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i k a:Fin n)
   (h:a≠k) (hn:¬ (a.val < i.val∧c a=2)):
   ZjJ c x C i k a=0:=by
 have hmem:a∉nodeSet c i k:=by
   intro ha
   rcases Finset.mem_insert.mp ha with ha | ha
   · exact h ha
   · exact hn (Finset.mem_filter.mp ha).2
 simp only [ZjJ,if_neg hmem]
lemma ZaI (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i a:Fin n) (hi:c i=2)
   (h:signedMatrix c x C i a≠0):c a=2∧a.val≤ i.val:=by
 by_cases hai:a=i
 · subst a
   exact ⟨hi,le_rfl⟩
 have hn:a.val < i.val∧c a=2:=by
   by_contra hn
   exact h (by simp [signedMatrix,hi,ZcC c x C i i a hai hn])
 exact ⟨hn.2,Nat.le_of_lt hn.1⟩
lemma ZbP (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i a:Fin n) (hi:c i≠2)
   (h:signedMatrix c x C i a≠0):c a=2∨i.val≤a.val:=by
 by_contra hn
 have ha:c a≠2:=fun hc => hn (Or.inl hc)
 have hai:a.val < i.val:=Nat.lt_of_not_ge (fun hc => hn (Or.inr hc))
 have hz (k:Fin n) (hk:i.val≤k.val):ZjJ c x C i k a=0:=by
   apply ZcC
   · intro he
     subst k
     omega
   · exact fun hm => ha hm.2
 have hz':=hz i (le_refl _)
 apply h
 unfold signedMatrix
 split_ifs with hc
 · exact (hi hc).elim
 · rw [hz',mul_zero]
 · apply Finset.sum_eq_zero
   intro k hk
   rw [hz k (Finset.mem_filter.mp hk).2,mul_zero]
lemma ZjZ (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K):
   (signedMatrix c x C).det=∏i,signedMatrix c x C i i:=by
 apply ZiT (fun i => decide (c i=2))
 · intro i j hi h
   have hh:=ZaI c x C i j (of_decide_eq_true hi) h
   exact ⟨by simpa using hh.1,hh.2⟩
 · intro i j hi h
   have hh:=ZbP c x C i j (of_decide_eq_false hi) h
   rcases hh with hh | hh
   · exact Or.inl (by simpa using hh)
   · exact Or.inr hh
lemma Zea (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i:Fin n):
   ZjJ c x C i i i=
     C i (x i^2)/(x i* ∏b∈ZlI c i,(x i^2-x b^2)):=by
 have hi:i∉ZlI c i:=by simp [ZlI]
 simp [ZjJ,nodeSet,hi]
lemma Zfp (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i:Fin n):
   signedMatrix c x C i i=
     (if c i=2 then 1 else if c i=1 then x i else x i^2)*
     (C i (x i^2)/(x i* ∏b∈ZlI c i,(x i^2-x b^2))):=by
 unfold signedMatrix
 split_ifs with h2 h1
 · simp [Zea]
 · rw [Zea]
 · have hsum : (∑ k ∈ Finset.univ.filter (fun k : Fin n => i.val ≤ k.val),
       x k^2*ZjJ c x C i k i)=
       x i^2*ZjJ c x C i i i:=by
     apply Finset.sum_eq_single i
     · intro k hk hki
       have hz:=ZcC c x C i k i (Ne.symm hki)
         (by simp)
       rw [hz,mul_zero]
     · intro h
       exact (h (by simp)).elim
   rw [hsum,Zea]
def ZkY (c:Fin n→Fin 3) (x:Fin n→K) (i:Fin n) (t:K):K:=
 ∏j∈Finset.univ.filter (fun j:Fin n => j.val < i.val∧c j=0),(x j^2-t)
lemma Zaj (c:Fin n→Fin 3) (x:Fin n→K)
   (hinj:Function.Injective (fun i => x i^2)) (i:Fin n):
   ZkY c x i (x i^2)≠0:=by
 apply Finset.prod_ne_zero_iff.mpr
 intro j hj
 have hjlt:j.val < i.val:=(Finset.mem_filter.mp hj).2.1
 apply sub_ne_zero.mpr
 intro he
 have hji:=hinj he
 subst j
 exact (Nat.lt_irrefl _) hjlt
lemma ZaH (c:Fin n→Fin 3) (x:Fin n→K)
   (hx:∀i,x i≠0) (hinj:Function.Injective (fun i => x i^2)) (i:Fin n):
   signedMatrix c x (ZkY c x) i i≠0:=by
 rw [Zfp]
 apply mul_ne_zero
 · split_ifs
   · exact one_ne_zero
   · exact hx i
   · exact pow_ne_zero _ (hx i)
 · apply div_ne_zero (Zaj c x hinj i)
   apply mul_ne_zero (hx i)
   apply Finset.prod_ne_zero_iff.mpr
   intro j hj
   have hjlt:j.val < i.val:=(Finset.mem_filter.mp hj).2.1
   apply sub_ne_zero.mpr
   intro he
   have hij:=hinj he
   subst j
   exact (Nat.lt_irrefl _) hjlt
lemma ZcL (c:Fin n→Fin 3) (x:Fin n→K)
   (hx:∀i,x i≠0) (hinj:Function.Injective (fun i => x i^2)):
   (signedMatrix c x (ZkY c x)).det≠0:=by
 rw [ZjZ]
 exact Finset.prod_ne_zero_iff.mpr (fun i _ => ZaH c x hx hinj i)
end Zmi
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
noncomputable def nodeDen {n:ℕ} (S:Finset (Fin n)) (a:Fin n):MvPolynomial (Fin n) K:=
 X a*(∏b∈S.erase a,(X a^2-X b^2))
lemma quad_ne_zero {n:ℕ} (a b:Fin n) (hab:a≠b):
   (X a^2-X b^2:MvPolynomial (Fin n) K)≠0:=by
 intro h
 have he:=congrArg (aeval (Pi.single a (1:K))) h
 simpa [Pi.single_apply,hab,hab.symm] using he
lemma ZkT {n:ℕ} (S:Finset (Fin n)) (a:Fin n):nodeDen (K:=K) S a≠0:=by
 apply mul_ne_zero (MvPolynomial.X_ne_zero _)
 apply Finset.prod_ne_zero_iff.mpr
 intro b hb
 exact quad_ne_zero a b (Finset.mem_erase.mp hb).1.symm
lemma ZfT {n:ℕ} (f:MvPolynomial (Fin n) K→+*F)
   (hinj:Function.Injective f) (c:Fin n→Fin 3) (i k a:Fin n)
   (hik:i≤k) (w:MvPolynomial (Fin n) K) (hw:c k=2∨X k∣w):
   ∃p:MvPolynomial (Fin n) K,
     f p=f (ZdK.ZhK c)*
       (f w*Zmi.ZjJ c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i k a):=by
 classical
 by_cases ha:a∈Zmi.nodeSet c i k
 · have hNk:∀b∈Zmi.ZlI c i,b<k:=by
     intro b hb
     have hbi:b.val < i.val:=(Finset.mem_filter.mp hb).2.1
     exact hbi.trans_le hik
   have hNc:∀b∈Zmi.ZlI c i,c b=2:=
     fun b hb => (Finset.mem_filter.mp hb).2.2
   have hca:c a=2∨X a∣w:=by
     rcases Finset.mem_insert.mp ha with rfl|ha
     · exact hw
     · exact Or.inl (hNc a ha)
   have hdiv:=ZdK.Zbf (K:=K)
     c (Zmi.ZlI c i) k a ha hNk hNc w hca
   obtain ⟨p,hp⟩:=ZcT.ZeK (R:=MvPolynomial (Fin n) K) (F:=F) f hinj
     (ZdK.ZhK c) w
     (∏j∈Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ c j=0),
       ((X j:MvPolynomial (Fin n) K)^2-X a^2))
     (nodeDen (K:=K) (Zmi.nodeSet c i k) a)
     (ZkT (K:=K) _ _) hdiv
   refine ⟨p,?_⟩
   simpa only [Zmi.ZjJ,if_pos ha,nodeDen,Zmi.ZkY,
     map_mul,map_prod,map_pow,map_sub,mul_div_assoc] using hp
 · refine ⟨0,?_⟩
   simp only [Zmi.ZjJ,if_neg ha,mul_zero,map_zero]
lemma ZeH {n:ℕ} (f:MvPolynomial (Fin n) K→+*F)
   (hinj:Function.Injective f) (c:Fin n→Fin 3):
   ∃A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K),∀i a,
     f (A i a)=f (ZdK.ZhK c)*
       Zmi.signedMatrix c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i a:=by
 classical
 have he:∀i a,∃p:MvPolynomial (Fin n) K,
     f p=f (ZdK.ZhK c)*
       Zmi.signedMatrix c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i a:=by
   intro i a
   by_cases hc2:c i=2
   · obtain ⟨p,hp⟩:=ZfT f hinj c i i a le_rfl 1 (Or.inl hc2)
     refine ⟨p,?_⟩
     simpa only [Zmi.signedMatrix,if_pos hc2,map_one,one_mul] using hp
   · by_cases hc1:c i=1
     · obtain ⟨p,hp⟩:=ZfT f hinj c i i a le_rfl (X i) (Or.inr (dvd_refl _))
       refine ⟨p,?_⟩
       simpa only [Zmi.signedMatrix,if_neg hc2,if_pos hc1] using hp
     · have hz : ∀k∈Finset.univ.filter (fun k : Fin n => i.val≤k.val),
           ∃p:MvPolynomial (Fin n) K,
             f p=f (ZdK.ZhK c)*
               (f (X k)^2*Zmi.ZjJ c (fun j => f (X j))
                 (Zmi.ZkY c (fun j => f (X j))) i k a):=by
         intro k hk
         obtain ⟨p,hp⟩:=ZfT f hinj c i k a (Finset.mem_filter.mp hk).2
           (X k^2) (Or.inr ⟨X k,by rw [pow_two]⟩)
         exact ⟨p,by simpa only [map_pow] using hp⟩
       obtain ⟨p,hp⟩:=ZcT.ZeJ f _ _ hz
       refine ⟨p,?_⟩
       simpa only [Zmi.signedMatrix,if_neg hc2,if_neg hc1,Finset.mul_sum] using hp
 choose A hA using he
 exact ⟨A,hA⟩
end Zct
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma ZbB {n:ℕ} (f:MvPolynomial (Fin n) K→+*F)
   (hinj:Function.Injective f) (c:Fin n→Fin 3)
   (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a):A.det≠0:=by
 classical
 have hx:∀i:Fin n,f (X i)≠0:=by
   intro i hz
   exact MvPolynomial.X_ne_zero i (hinj (hz.trans (map_zero f).symm))
 have hsq : Function.Injective (fun i : Fin n => f (X i)^2) := by
   intro i j he
   by_contra hij
   apply quad_ne_zero (K:=K) i j hij
   apply hinj
   simpa only [map_sub,map_pow,sub_self,map_zero] using
     (show f (X i)^2-f (X j)^2=0 from sub_eq_zero.mpr he)
 have hd:f (ZdK.ZhK c)≠0:=by
   intro hz
   exact ZdK.ZbC c
     (hinj (hz.trans (map_zero f).symm))
 have he:A.map f=f (ZdK.ZhK c)•
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))):=by
   ext i a
   exact hA i a
 have hdet:f A.det≠0:=by
   rw [f.map_det]
   change (A.map f).det≠0
   rw [he,Matrix.det_smul]
   exact mul_ne_zero (pow_ne_zero _ hd) (Zmi.ZcL c _ hx hsq)
 intro hz
 exact hdet (by rw [hz,map_zero])
noncomputable def nodeNum {n:ℕ} (c:Fin n→Fin 3) (i a:Fin n):MvPolynomial (Fin n) K:=
 ∏j∈Finset.univ.filter (fun j:Fin n => j.val < i.val∧c j=0),(X j^2-X a^2)
lemma ZdQ {n:ℕ} (f:MvPolynomial (Fin n) K→+*F)
   (hinj:Function.Injective f) (c:Fin n→Fin 3) (i k a:Fin n)
   (ha:a∈Zmi.nodeSet c i k) (w v:MvPolynomial (Fin n) K)
   (hv:f v=f (ZdK.ZhK c)*
     (f w*Zmi.ZjJ c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i k a)):
   nodeDen (K:=K) (Zmi.nodeSet c i k) a*v=
     ZdK.ZhK c*w*nodeNum (K:=K) c i a:=by
 have hd:f (nodeDen (K:=K) (Zmi.nodeSet c i k) a)≠0:=by
   intro hz
   exact ZkT _ _ (hinj (hz.trans (map_zero f).symm))
 have hv':f v=f (ZdK.ZhK c)*
     (f w*f (nodeNum (K:=K) c i a)/f (nodeDen (K:=K) (Zmi.nodeSet c i k) a)):=by
   simpa only [Zmi.ZjJ,if_pos ha,Zmi.ZkY,
     nodeNum,nodeDen,map_mul,map_prod,map_sub,map_pow,mul_div_assoc] using hv
 apply hinj
 simp only [map_mul,hv']
 field_simp [hd] <;> ring
lemma ZbD {n:ℕ} (S:Finset (Fin n)) (p a:Fin n) (hpa:p≠a):
   ¬(X p:MvPolynomial (Fin n) K)∣nodeDen (K:=K) S a:=by
 classical
 intro hd
 have he:=map_dvd (aeval (Pi.single a (1:K)):MvPolynomial (Fin n) K→ₐ[K] K) hd
 have hden:aeval (Pi.single a (1:K)) (nodeDen (K:=K) S a)=1:=by
   simp only [nodeDen,map_mul,map_prod,map_sub,map_pow,aeval_X]
   rw [Pi.single_eq_same,one_mul]
   apply Finset.prod_eq_one
   intro b hb
   have hba:=(Finset.mem_erase.mp hb).1
   simp only [Pi.single_apply,if_neg hba,zero_pow (by decide:2≠0),one_pow,sub_zero]
 rw [aeval_X,Pi.single_eq_of_ne hpa,hden,zero_dvd_iff] at he
 exact one_ne_zero he
lemma Zu {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (i k p a:Fin n) (hik:i≤k)
   (hp:c p=2) (hpa:p≠a) (w:MvPolynomial (Fin n) K) (hw:c k=2∨X k∣w):
   ∃v:MvPolynomial (Fin n) K,(X p∣v)∧
     f v=f (ZdK.ZhK c)*
       (f w*Zmi.ZjJ c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i k a):=by
 classical
 obtain ⟨v,hv⟩:=ZfT f hinj c i k a hik w hw
 refine ⟨v,?_,hv⟩
 by_cases ha:a∈Zmi.nodeSet c i k
 · have he:=ZdQ f hinj c i k a ha w v hv
   apply ZgD.vanishes (MvPolynomial.X_prime (R:=K) (i:=p))
     (ZdK.ZdB c (Sum.inl p) hp)
     (ZbD _ p a hpa) he
 · have hz:f v=0:=by
     simpa only [Zmi.ZjJ,if_neg ha,mul_zero] using hv
   have hv0:v=0:=hinj (hz.trans (map_zero f).symm)
   rw [hv0]
   exact dvd_zero _
lemma ZO {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (p:Fin n) (hp:c p=2) (i a:Fin n) (hpa:p≠a):X p∣A i a:=by
 classical
 by_cases hc2:c i=2
 · obtain ⟨v,hdiv,hv⟩:=Zu f hinj c i i p a le_rfl
     hp hpa 1 (Or.inl hc2)
   have he:A i a=v:=hinj (by
     rw [hA,hv]
     simp only [Zmi.signedMatrix,if_pos hc2,map_one,one_mul])
   rw [he]
   exact hdiv
 · by_cases hc1:c i=1
   · obtain ⟨v,hdiv,hv⟩:=Zu f hinj c i i p a le_rfl
       hp hpa (X i) (Or.inr (dvd_refl _))
     have he:A i a=v:=hinj (by
       rw [hA,hv]
       simp only [Zmi.signedMatrix,if_neg hc2,if_pos hc1])
     rw [he]
     exact hdiv
   · let S := Finset.univ.filter (fun k : Fin n => i.val≤k.val)
     have hex:∀k∈S,∃v:MvPolynomial (Fin n) K,(X p∣v)∧
         f v=f (ZdK.ZhK c)*
           (f (X k)^2*Zmi.ZjJ c (fun j => f (X j))
             (Zmi.ZkY c (fun j => f (X j))) i k a):=by
       intro k hk
       obtain ⟨v,hdiv,hv⟩:=Zu f hinj c i k p a
         (Finset.mem_filter.mp hk).2 hp hpa (X k^2) (Or.inr ⟨X k,by rw [pow_two]⟩)
       exact ⟨v,hdiv,by simpa only [map_pow] using hv⟩
     have hex':∀k,∃v:MvPolynomial (Fin n) K,k∈S→X p∣v∧
         f v=f (ZdK.ZhK c)*
           (f (X k)^2*Zmi.ZjJ c (fun j => f (X j))
             (Zmi.ZkY c (fun j => f (X j))) i k a):=by
       intro k
       by_cases hk:k∈S
       · obtain ⟨v,hv⟩:=hex k hk
         exact ⟨v,fun _ => hv⟩
       · exact ⟨0,fun h => (hk h).elim⟩
     choose v hv using hex'
     have he:A i a=∑k∈S,v k:=by
       apply hinj
       rw [hA]
       simp only [Zmi.signedMatrix,if_neg hc2,if_neg hc1,Finset.mul_sum]
       rw [map_sum]
       apply Finset.sum_congr rfl
       intro k hk
       exact (hv k hk).2.symm
     rw [he]
     exact Finset.dvd_sum (fun k hk => (hv k hk).1)
end Zct
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
noncomputable def ZlS {n:ℕ} (p q:Fin n) (eps:K):MvPolynomial (Fin n) K:=
 X p-C eps*X q
noncomputable def pairPoint {n:ℕ} (p q:Fin n) (eps:K):Fin n→K:=
 fun a => if a=p then eps else if a=q then 1 else 0
lemma Zgj {n:ℕ} (p q:Fin n) (hpq:p≠q) (eps:K):
   Prime (ZlS p q eps):=by
 simpa only [ZlS,map_neg,neg_mul,sub_eq_add_neg] using
   ZdK.Zfi (K:=K) p q hpq (-eps)
lemma Zfa {n:ℕ} (p q:Fin n) (hpq:p≠q) (eps:K):
   aeval (pairPoint p q eps) (ZlS p q eps)=0:=by
 simp [ZlS,pairPoint,hpq,hpq.symm]
lemma Zdv {n:ℕ} (p q:Fin n) (eps:K) (heps:eps^2=1):
   ZlS p q eps∣(X p^2-X q^2:MvPolynomial (Fin n) K):=by
 refine ⟨X p+C eps*X q,?_⟩
 have he:(C eps:MvPolynomial (Fin n) K)^2=1:=by rw [←map_pow,heps,map_one]
 dsimp [ZlS]
 calc
   X p^2-X q^2=X p^2-(C eps)^2*X q^2:=by rw [he,one_mul]
   _=(X p-C eps*X q)*(X p+C eps*X q):=by ring
noncomputable def nodeCofactor {n:ℕ} (S:Finset (Fin n)) (p q a:Fin n):MvPolynomial (Fin n) K:=
 ∏b∈(S.erase p).erase q,(X a^2-X b^2)
lemma Zfb {n:ℕ} (S:Finset (Fin n))
   (p q a:Fin n) (hpq:p≠q) (eps:K) (heps:eps^2=1) (ha:a=p∨a=q):
   ¬ZlS p q eps∣nodeCofactor (K:=K) S p q a:=by
 classical
 intro hd
 have he:=map_dvd (aeval (pairPoint p q eps):MvPolynomial (Fin n) K→ₐ[K] K) hd
 have hden:aeval (pairPoint p q eps) (nodeCofactor (K:=K) S p q a)=1:=by
   simp only [nodeCofactor,map_prod,map_sub,map_pow,aeval_X]
   apply Finset.prod_eq_one
   intro b hb
   have hbq:b≠q:=(Finset.mem_erase.mp hb).1
   have hbp:b≠p:=(Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
   have hb0:pairPoint p q eps b=0:=by simp only [pairPoint,if_neg hbp,if_neg hbq]
   rw [hb0,zero_pow (by decide:2≠0),sub_zero]
   rcases ha with rfl|rfl <;> simp [pairPoint,hpq,hpq.symm,heps]
 rw [Zfa p q hpq eps,hden,zero_dvd_iff] at he
 exact one_ne_zero he
lemma Zcj {n:ℕ} (p q:Fin n) (hpq:p≠q) (eps:K):
   ¬ZlS p q eps∣(X q:MvPolynomial (Fin n) K):=by
 intro hd
 have he:=map_dvd (aeval (pairPoint p q eps):MvPolynomial (Fin n) K→ₐ[K] K) hd
 rw [Zfa p q hpq eps,aeval_X,zero_dvd_iff] at he
 have hx:pairPoint p q eps q=1:=by simp [pairPoint,hpq.symm]
 rw [hx] at he
 exact one_ne_zero he
lemma Zid {n:ℕ} (c:Fin n→Fin 3) (i p q:Fin n)
   (eps:K) (heps:eps^2=1):
   ZlS p q eps∣nodeNum (K:=K) c i p-nodeNum (K:=K) c i q:=by
 apply ZgD.ZlW
 intro j hj
 have hd:=(Zdv (K:=K) p q eps heps).neg_right
 convert hd using 1 <;> ring
lemma Zdt {n:ℕ} (S:Finset (Fin n)) (p q:Fin n)
   (eps:K) (heps:eps^2=1):
   ZlS p q eps∣nodeCofactor (K:=K) S p q p-nodeCofactor (K:=K) S p q q:=by
 apply ZgD.ZlW
 intro j hj
 convert Zdv (K:=K) p q eps heps using 1 <;> ring
lemma Zhf {n:ℕ} (S:Finset (Fin n)) (p q:Fin n)
   (hpq:p≠q) (hq:q∈S):
   nodeDen (K:=K) S p=X p*(X p^2-X q^2)*nodeCofactor (K:=K) S p q p:=by
 classical
 have hq':q∈S.erase p:=Finset.mem_erase.mpr ⟨hpq.symm,hq⟩
 rw [nodeDen,←Finset.insert_erase hq',Finset.prod_insert (Finset.notMem_erase _ _)]
 dsimp [nodeCofactor]
 ring
lemma Zcy {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (i k p q:Fin n) (hik:i≤k)
   (hpq:p≠q) (hp:p∈Zmi.nodeSet c i k) (hq:q∈Zmi.nodeSet c i k)
   (eps:K) (heps:eps^2=1) (w:MvPolynomial (Fin n) K)
   (v:Fin n→MvPolynomial (Fin n) K)
   (hv:∀a,f (v a)=f (ZdK.ZhK c)*
     (f w*Zmi.ZjJ c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i k a)):
   ZlS p q eps∣v q+C eps*v p:=by
 classical
 let S:=Zmi.nodeSet c i k
 let D:MvPolynomial (Fin n) K:=ZdK.ZhK c
 let delta:MvPolynomial (Fin n) K:=X p^2-X q^2
 let gp:=nodeCofactor (K:=K) S p q p
 let gq:=nodeCofactor (K:=K) S p q q
 have hNlt:∀b∈Zmi.ZlI c i,b < k:=by
   intro b hb
   exact ((Finset.mem_filter.mp hb).2.1).trans_le hik
 have hNc:∀b∈Zmi.ZlI c i,c b=2:=
   fun b hb => (Finset.mem_filter.mp hb).2.2
 have hd:delta∣D:=by
   apply dvd_trans (Finset.dvd_prod_of_mem (fun b => (X p^2-X b^2 : MvPolynomial (Fin n) K))
     (Finset.mem_erase.mpr ⟨hpq.symm,hq⟩))
   exact ZdK.ZU c
     (Zmi.ZlI c i) k p hp hNlt hNc
 obtain ⟨b,hD⟩:=hd
 have hdelta:delta≠0:=quad_ne_zero p q hpq
 have hep:=ZdQ f hinj c i k p hp w (v p) (hv p)
 have heq:=ZdQ f hinj c i k q hq w (v q) (hv q)
 have hdenp:nodeDen (K:=K) S p=X p*delta*gp:=Zhf S p q hpq hq
 have hdenq:nodeDen (K:=K) S q=-(X q*delta*gq):=by
   rw [Zhf S q p hpq.symm hp]
   dsimp [delta,gq,nodeCofactor]
   rw [Finset.erase_right_comm]
   ring
 have hpp:X p*gp*v p=b*w*nodeNum (K:=K) c i p:=by
   apply mul_left_cancel₀ hdelta
   calc
     delta*(X p*gp*v p)=nodeDen (K:=K) S p*v p:=by rw [hdenp];ring
     _=D*w*nodeNum (K:=K) c i p:=hep
     _=delta*(b*w*nodeNum (K:=K) c i p):=by rw [hD];ring
 have hqq:X q*gq*v q=-(b*w*nodeNum (K:=K) c i q):=by
   apply mul_left_cancel₀ hdelta
   calc
     delta*(X q*gq*v q)=-(nodeDen (K:=K) S q*v q):=by rw [hdenq];ring
     _=-(D*w*nodeNum (K:=K) c i q):=congrArg Neg.neg heq
     _=delta*(-(b*w*nodeNum (K:=K) c i q)):=by rw [hD];ring
 have hprime:=Zgj (K:=K) p q hpq eps
 have heuler:=ZgD.normal_euler hprime
   (Zfb S p q p hpq eps heps (Or.inl rfl))
   (Zfb S p q q hpq eps heps (Or.inr rfl))
   (Zid c i p q eps heps) (Zdt S p q eps heps) hpp hqq
 exact ZdK.Zel _ (X p) (X q) (C eps) (v p) (v q)
   hprime rfl (Zcj p q hpq eps) heuler
end Zct
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma ZbL {n:ℕ} (S:Finset (Fin n)) (p q a:Fin n)
   (hpa:p≠a) (hqa:q≠a) (eps:K):
   ¬ZlS p q eps∣nodeDen (K:=K) S a:=by
 classical
 intro hd
 have he:=map_dvd (aeval (Pi.single a (1:K)):MvPolynomial (Fin n) K→ₐ[K] K) hd
 have halpha:aeval (Pi.single a (1:K)) (ZlS p q eps)=0:=by
   simp only [ZlS,map_sub,map_mul,aeval_X,aeval_C,Pi.single_eq_of_ne hpa,
     Pi.single_eq_of_ne hqa,mul_zero,sub_self]
 have hden:aeval (Pi.single a (1:K)) (nodeDen (K:=K) S a)=1:=by
   simp only [nodeDen,map_mul,map_prod,map_sub,map_pow,aeval_X]
   rw [Pi.single_eq_same,one_mul]
   apply Finset.prod_eq_one
   intro b hb
   simp only [Pi.single_apply,if_neg (Finset.mem_erase.mp hb).1,
     zero_pow (by decide:2≠0),one_pow,sub_zero]
 rw [halpha,hden,zero_dvd_iff] at he
 exact one_ne_zero he
lemma Zck {n:ℕ} (S:Finset (Fin n)) (p q:Fin n)
   (hpq:p≠q) (eps:K) (heps:eps^2=1) (hq:q∉S):
   ¬ZlS p q eps∣nodeDen (K:=K) S p:=by
 classical
 intro hd
 have he:=map_dvd (aeval (pairPoint p q eps):MvPolynomial (Fin n) K→ₐ[K] K) hd
 have hden:aeval (pairPoint p q eps) (nodeDen (K:=K) S p)=eps:=by
   simp only [nodeDen,map_mul,map_prod,map_sub,map_pow,aeval_X]
   have hprod:(∏b∈S.erase p,(pairPoint p q eps p^2-pairPoint p q eps b^2))=1:=by
     apply Finset.prod_eq_one
     intro b hb
     have hbp:b≠p:=(Finset.mem_erase.mp hb).1
     have hbq:b≠q:=by intro h;subst b;exact hq (Finset.mem_erase.mp hb).2
     simp only [pairPoint,if_pos rfl,if_true,if_neg hbp,if_neg hbq,
       zero_pow (by decide:2≠0),sub_zero,heps]
   rw [hprod,mul_one]
   simp only [pairPoint,if_pos rfl,if_true]
 rw [Zfa p q hpq eps,hden,zero_dvd_iff] at he
 rw [he,zero_pow (by decide:2≠0)] at heps
 exact zero_ne_one heps
lemma ZbM {n:ℕ} (S:Finset (Fin n)) (p q:Fin n)
   (hpq:p≠q) (eps:K) (heps:eps^2=1) (hp:p∉S):
   ¬ZlS p q eps∣nodeDen (K:=K) S q:=by
 classical
 intro hd
 have he:=map_dvd (aeval (pairPoint p q eps):MvPolynomial (Fin n) K→ₐ[K] K) hd
 have hden:aeval (pairPoint p q eps) (nodeDen (K:=K) S q)=1:=by
   simp only [nodeDen,map_mul,map_prod,map_sub,map_pow,aeval_X]
   have hprod:(∏b∈S.erase q,(pairPoint p q eps q^2-pairPoint p q eps b^2))=1:=by
     apply Finset.prod_eq_one
     intro b hb
     have hbq:b≠q:=(Finset.mem_erase.mp hb).1
     have hbp:b≠p:=by intro h;subst b;exact hp (Finset.mem_erase.mp hb).2
     simp only [pairPoint,if_neg hpq.symm,if_pos rfl,if_true,if_neg hbp,if_neg hbq,
       zero_pow (by decide:2≠0),one_pow,sub_zero]
   rw [hprod,mul_one]
   simp only [pairPoint,if_neg hpq.symm,if_pos rfl,if_true]
 rw [Zfa p q hpq eps,hden,zero_dvd_iff] at he
 exact one_ne_zero he
lemma Zcz {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (i k p q a:Fin n) (hpq:p≠q)
   (eps:K) (w v:MvPolynomial (Fin n) K)
   (hd:ZlS p q eps∣ZdK.ZhK c)
   (hden:¬ZlS p q eps∣nodeDen (K:=K) (Zmi.nodeSet c i k) a)
   (hv:f v=f (ZdK.ZhK c)*
     (f w*Zmi.ZjJ c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i k a)):
   ZlS p q eps∣v:=by
 classical
 by_cases ha:a∈Zmi.nodeSet c i k
 · exact ZgD.vanishes (Zgj p q hpq eps) hd hden
     (ZdQ f hinj c i k a ha w v hv)
 · have hz : f v=0 := by simpa only [Zmi.ZjJ,if_neg ha,mul_zero] using hv
   rw [hinj (hz.trans (map_zero f).symm)]
   exact dvd_zero _
noncomputable def ZjN {n:ℕ} (p q:Fin n) (eps:K):
   Submodule (MvPolynomial (Fin n) K) (Fin n→MvPolynomial (Fin n) K) where
 carrier:={v | ZlS p q eps∣v q+C eps*v p∧
   ∀a,p≠a→q≠a→ZlS p q eps∣v a}
 zero_mem':=by simp
 add_mem':=by
   intro v w hv hw
   refine ⟨?_,fun a hpa hqa => (hv.2 a hpa hqa).add (hw.2 a hpa hqa)⟩
   convert hv.1.add hw.1 using 1 <;> simp only [Pi.add_apply] <;> ring
 smul_mem':=by
   intro r v hv
   refine ⟨?_,fun a hpa hqa => (hv.2 a hpa hqa).mul_left r⟩
   convert hv.1.mul_left r using 1 <;> simp only [Pi.smul_apply,smul_eq_mul] <;> ring
lemma Zbn {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (i k p q:Fin n) (hik:i≤k) (hpq:p≠q)
   (eps:K) (heps:eps^2=1) (w:MvPolynomial (Fin n) K)
   (v:Fin n→MvPolynomial (Fin n) K)
   (hd:ZlS p q eps∣ZdK.ZhK c)
   (hv:∀a,f (v a)=f (ZdK.ZhK c)*
     (f w*Zmi.ZjJ c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i k a)):
   v∈ZjN (K:=K) p q eps:=by
 classical
 constructor
 · by_cases hp:p∈Zmi.nodeSet c i k
   · by_cases hq:q∈Zmi.nodeSet c i k
     · exact Zcy f hinj c i k p q hik hpq hp hq eps heps w v hv
     · have hqp:ZlS p q eps∣v p:=Zcz f hinj c i k p q p hpq
         eps w (v p) hd (Zck _ p q hpq eps heps hq) (hv p)
       have hqq:v q=0:=by
         apply hinj
         simpa only [Zmi.ZjJ,if_neg hq,mul_zero,map_zero] using hv q
       rw [hqq,zero_add]
       exact hqp.mul_left _
   · have hpp:v p=0:=by
       apply hinj
       simpa only [Zmi.ZjJ,if_neg hp,mul_zero,map_zero] using hv p
     rw [hpp,mul_zero,add_zero]
     exact Zcz f hinj c i k p q q hpq eps w (v q) hd
       (ZbM _ p q hpq eps heps hp) (hv q)
 · intro a hpa hqa
   exact Zcz f hinj c i k p q a hpq eps w (v a) hd
     (ZbL _ p q a hpa hqa eps) (hv a)
lemma ZeI {n:ℕ} (f:MvPolynomial (Fin n) K→+*F)
   (hinj:Function.Injective f) (c:Fin n→Fin 3) (i k:Fin n) (hik:i≤k)
   (w:MvPolynomial (Fin n) K) (hw:c k=2∨X k∣w):
   ∃v:Fin n→MvPolynomial (Fin n) K,∀a,
     f (v a)=f (ZdK.ZhK c)*
       (f w*Zmi.ZjJ c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i k a):=by
 classical
 have he:∀a,∃v:MvPolynomial (Fin n) K,
     f v=f (ZdK.ZhK c)*
       (f w*Zmi.ZjJ c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i k a):=
   fun a => ZfT f hinj c i k a hik w hw
 choose v hv using he
 exact ⟨v,hv⟩
lemma ZdR {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (i:Fin n) (U:Submodule (MvPolynomial (Fin n) K) (Fin n→MvPolynomial (Fin n) K))
   (hU:∀k,i≤k→∀w:MvPolynomial (Fin n) K,(c k=2∨X k∣w)→
     ∀v:Fin n→MvPolynomial (Fin n) K,
     (∀a,f (v a)=f (ZdK.ZhK c)*
       (f w*Zmi.ZjJ c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i k a))→v∈U):A i∈U:=by
 classical
 by_cases hc2:c i=2
 · obtain ⟨v,hv⟩:=ZeI f hinj c i i le_rfl 1 (Or.inl hc2)
   have he:A i=v:=by
     funext a
     apply hinj
     rw [hA,hv]
     simp only [Zmi.signedMatrix,if_pos hc2,map_one,one_mul]
   rw [he]
   exact hU i le_rfl 1 (Or.inl hc2) v hv
 · by_cases hc1:c i=1
   · obtain ⟨v,hv⟩:=ZeI f hinj c i i le_rfl (X i) (Or.inr (dvd_refl _))
     have he:A i=v:=by
       funext a
       apply hinj
       rw [hA,hv]
       simp only [Zmi.signedMatrix,if_neg hc2,if_pos hc1]
     rw [he]
     exact hU i le_rfl (X i) (Or.inr (dvd_refl _)) v hv
   · let S := Finset.univ.filter (fun k : Fin n => i.val≤k.val)
     have hex:∀k,∃v:Fin n→MvPolynomial (Fin n) K,k∈S→
         ∀a,f (v a)=f (ZdK.ZhK c)*
           (f (X k^2)*Zmi.ZjJ c (fun j => f (X j))
             (Zmi.ZkY c (fun j => f (X j))) i k a):=by
       intro k
       by_cases hk:k∈S
       · obtain ⟨v,hv⟩:=ZeI f hinj c i k (Finset.mem_filter.mp hk).2
           (X k^2) (Or.inr ⟨X k,by rw [pow_two]⟩)
         exact ⟨v,fun _ => hv⟩
       · exact ⟨0,fun h => (hk h).elim⟩
     choose v hv using hex
     have he:A i=∑k∈S,v k:=by
       funext a
       apply hinj
       rw [hA]
       simp only [Zmi.signedMatrix,if_neg hc2,if_neg hc1,Finset.mul_sum,
         Finset.sum_apply,map_sum]
       apply Finset.sum_congr rfl
       intro k hk
       simpa only [map_pow] using (hv k hk a).symm
     rw [he]
     apply U.sum_mem
     intro k hk
     exact hU k (Finset.mem_filter.mp hk).2 (X k^2) (Or.inr ⟨X k,by rw [pow_two]⟩) (v k) (hv k hk)
lemma ZaP {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (p q:Fin n) (hpq:p≠q) (eps:K) (heps:eps^2=1)
   (hd:ZlS p q eps∣ZdK.ZhK c) (i:Fin n):
   A i∈ZjN (K:=K) p q eps:=by
 apply ZdR f hinj c A hA i
 intro k hik w hw v hv
 exact Zbn f hinj c i k p q hik hpq eps heps w v hd hv
end Zct
namespace Zmi
open scoped BigOperators
variable {K:Type*} [Field K] {n:ℕ}
lemma ZbO (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i a:Fin n) (hai:a < i) (ha:c a≠2):
   signedMatrix c x C i a=0:=by
 by_contra hn
 by_cases hi:c i=2
 · exact ha (ZaI c x C i a hi hn).1
 · rcases ZbP c x C i a hi hn with h|h
   · exact ha h
   · exact (not_le_of_gt hai) h
lemma Zgt (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i a:Fin n) (hi:c i=0) (hai:i≤a):
   signedMatrix c x C i a=x a^2*ZjJ c x C i a a:=by
 classical
 have h2:c i≠2:=by rw [hi];decide
 have h1:c i≠1:=by rw [hi];decide
 simp only [signedMatrix,if_neg h2,if_neg h1]
 apply Finset.sum_eq_single a
 · intro k hk hka
   rw [ZcC c x C i k a hka.symm
     (fun h => (not_lt_of_ge hai) h.1),mul_zero]
 · intro h
   exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hai⟩)).elim
end Zmi
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma ZF {n:ℕ} (p b:Fin n) (hpb:p≠b):
   ¬(X p:MvPolynomial (Fin n) K)∣X p^2-X b^2:=by
 classical
 intro hd
 have he:=map_dvd (aeval (Pi.single b (1:K)):MvPolynomial (Fin n) K→ₐ[K] K) hd
 simp only [map_sub,map_pow,aeval_X,Pi.single_eq_of_ne hpb,Pi.single_eq_same,
   zero_pow (by decide:2≠0),one_pow,zero_sub,zero_dvd_iff] at he
 exact neg_ne_zero.mpr one_ne_zero he
lemma Zaf {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (i a:Fin n) (hi:c i=0) (hai:i≤a):
   (∏b∈Zmi.ZlI c i,(X a^2-X b^2))*A i a=
     ZdK.ZhK c*X a*nodeNum (K:=K) c i a:=by
 classical
 have hnot:a∉Zmi.ZlI c i:=by
   intro ha
   exact (not_lt_of_ge hai) (Finset.mem_filter.mp ha).2.1
 have he:=ZdQ f hinj c i a a (Finset.mem_insert_self _ _)
   (X a^2) (A i a) (by
     rw [hA,Zmi.Zgt c _ _ i a hi hai,map_pow])
 have hden:nodeDen (K:=K) (Zmi.nodeSet c i a) a=
     X a*(∏b∈Zmi.ZlI c i,(X a^2-X b^2)):=by
   simp only [nodeDen,Zmi.nodeSet,Finset.erase_insert hnot]
 rw [hden] at he
 apply mul_left_cancel₀ (MvPolynomial.X_ne_zero a)
 calc
   X a*((∏b∈Zmi.ZlI c i,(X a^2-X b^2))*A i a)=
       (X a*(∏b∈Zmi.ZlI c i,(X a^2-X b^2)))*A i a:=by ring
   _=ZdK.ZhK c*X a^2*nodeNum (K:=K) c i a:=he
   _=X a*(ZdK.ZhK c*X a*nodeNum (K:=K) c i a):=by ring
lemma ZP {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (p:Fin n) (hp:c p=0) (i:Fin n):X p∣A i p:=by
 classical
 by_cases hpi:p < i
 · have hz:f (A i p)=0:=by
     rw [hA,Zmi.ZbO c _ _ i p hpi
       (by rw [hp];decide),mul_zero]
   have he:A i p=0:=hinj (hz.trans (map_zero f).symm)
   rw [he]
   exact dvd_zero _
 · have hip:i≤p:=le_of_not_gt hpi
   by_cases hi:c i=0
   · have he:=Zaf f hinj c A hA i p hi hip
     have hn:¬(X p:MvPolynomial (Fin n) K)∣
         ∏b∈Zmi.ZlI c i,(X p^2-X b^2):=by
       rw [(MvPolynomial.X_prime (R:=K) (i:=p)).dvd_finsetProd_iff]
       rintro ⟨b,hb,hd⟩
       have hbp:b≠p:=by
         intro h
         subst b
         exact (not_lt_of_ge hip) (Finset.mem_filter.mp hb).2.1
       exact ZF p b hbp.symm hd
     apply ((MvPolynomial.X_prime (R:=K) (i:=p)).dvd_mul.mp ?_).resolve_left hn
     rw [he]
     exact (dvd_mul_left (X p) (ZdK.ZhK c)).mul_right _
   · have hne : p≠i := by intro h;subst p;exact hi hp
     have hz := Zmi.ZcC c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i i p hne
       (by intro h;rw [hp] at h;exact (by decide:(0:Fin 3)≠2) h.2)
     have hz' : Zmi.signedMatrix c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j))) i p=0:=by
       by_cases hi2:c i=2
       · simp only [Zmi.signedMatrix,if_pos hi2,hz]
       · have hi1 : c i=1 := by omega
         simp only [Zmi.signedMatrix,if_neg hi2,if_pos hi1,hz,mul_zero]
     have he:A i p=0:=hinj (by rw [hA,hz',mul_zero,map_zero])
     rw [he]
     exact dvd_zero _
end Zct
namespace Zmi
variable {K:Type*} [Field K] {n:ℕ}
lemma Zbj (c:Fin n→Fin 3) (x:Fin n→K)
   (C:Fin n→K→K) (i a:Fin n) (hi:c i≠0) (hai:i < a):
   signedMatrix c x C i a=0:=by
 have hz:=ZcC c x C i i a hai.ne.symm
   (fun h => (not_lt_of_gt hai) h.1)
 by_cases hi2:c i=2
 · simp only [signedMatrix,if_pos hi2,hz]
 · have hi1 : c i=1 := by omega
   simp only [signedMatrix,if_neg hi2,if_pos hi1,hz,mul_zero]
end Zmi
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
noncomputable def ZiW {n:ℕ} (p q:Fin n) (eps:K):
   Submodule (MvPolynomial (Fin n) K) (Fin n→MvPolynomial (Fin n) K) where
 carrier:={v | ZlS p q eps∣v p-C eps*v q}
 zero_mem':=by simp
 add_mem':=by
   intro v w hv hw
   change ZlS p q eps∣v p-C eps*v q at hv
   change ZlS p q eps∣w p-C eps*w q at hw
   change ZlS p q eps∣(v p+w p)-C eps*(v q+w q)
   convert hv.add hw using 1 <;> ring
 smul_mem':=by
   intro r v hv
   change ZlS p q eps∣v p-C eps*v q at hv
   change ZlS p q eps∣r*v p-C eps*(r*v q)
   convert hv.mul_left r using 1 <;> ring
lemma ZbJ {n:ℕ} (c:Fin n→Fin 3) (i p q:Fin n)
   (hpi:p < i) (hp:c p=0) (eps:K) (heps:eps^2=1):
   ZlS p q eps∣nodeNum (K:=K) c i q:=by
 apply dvd_trans (Zdv p q eps heps)
 exact Finset.dvd_prod_of_mem (fun j => (X j^2-X q^2 : MvPolynomial (Fin n) K))
   (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpi,hp⟩)
lemma ZJ {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (i k p q:Fin n) (hik:i≤k) (hpq:p≠q)
   (hpi:p < i) (hp:c p=0) (eps:K) (heps:eps^2=1)
   (w:MvPolynomial (Fin n) K) (v:Fin n→MvPolynomial (Fin n) K)
   (hv:∀a,f (v a)=f (ZdK.ZhK c)*
     (f w*Zmi.ZjJ c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i k a)):
   v∈ZiW (K:=K) p q eps:=by
 classical
 have hpnot:p∉Zmi.nodeSet c i k:=by
   intro hm
   rcases Finset.mem_insert.mp hm with hpk|hpn
   · exact (not_le_of_gt hpi) (hpk ▸ hik)
   · have hc:=(Finset.mem_filter.mp hpn).2.2
     rw [hp] at hc
     exact (by decide:(0:Fin 3)≠2) hc
 have hvp:v p=0:=by
   apply hinj
   simpa only [Zmi.ZjJ,if_neg hpnot,mul_zero,map_zero] using hv p
 have hvq:ZlS p q eps∣v q:=by
   by_cases hq:q∈Zmi.nodeSet c i k
   · have he:=ZdQ f hinj c i k q hq w (v q) (hv q)
     have hd:ZlS p q eps∣nodeDen (K:=K) (Zmi.nodeSet c i k) q*v q:=by
       rw [he]
       exact (ZbJ c i p q hpi hp eps heps).mul_left _
     exact ((Zgj p q hpq eps).dvd_mul.mp hd).resolve_left
       (ZbM _ p q hpq eps heps hpnot)
   · have hzero:v q=0:=by
       apply hinj
       simpa only [Zmi.ZjJ,if_neg hq,mul_zero,map_zero] using hv q
     rw [hzero]
     exact dvd_zero _
 change ZlS p q eps∣v p-C eps*v q
 rw [hvp,zero_sub]
 exact (hvq.mul_left _).neg_right
lemma Zhj {n:ℕ} (c:Fin n→Fin 3) (i p q a:Fin n)
   (hip:i≤p) (hpq:p < q) (eps:K) (heps:eps^2=1) (ha:a=p∨a=q):
   ¬ZlS p q eps∣∏b∈Zmi.ZlI c i,(X a^2-X b^2:MvPolynomial (Fin n) K):=by
 have hpn:p∉Zmi.ZlI c i:=by
   intro h
   exact (not_lt_of_ge hip) (Finset.mem_filter.mp h).2.1
 have hqn:q∉Zmi.ZlI c i:=by
   intro h
   exact (not_lt_of_ge (hip.trans hpq.le)) (Finset.mem_filter.mp h).2.1
 simpa only [nodeCofactor,Finset.erase_eq_of_notMem hpn,Finset.erase_eq_of_notMem hqn] using
   Zfb (Zmi.ZlI c i) p q a hpq.ne eps heps ha
lemma ZaQ {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (p q:Fin n) (hpq:p < q) (hp:c p=0) (eps:K) (heps:eps^2=1) (i:Fin n):
   A i∈ZiW (K:=K) p q eps:=by
 classical
 by_cases hpi:p < i
 · apply ZdR f hinj c A hA i
   intro k hik w hw v hv
   exact ZJ f hinj c i k p q hik hpq.ne hpi hp eps heps w v hv
 · have hip:i≤p:=le_of_not_gt hpi
   by_cases hi:c i=0
   · change ZlS p q eps∣A i p-C eps*A i q
     have hgp:=Zhj c i p q p hip hpq eps heps (Or.inl rfl)
     have hgq:=Zhj c i p q q hip hpq eps heps (Or.inr rfl)
     have hG:ZlS p q eps∣
         (∏b∈Zmi.ZlI c i,(X p^2-X b^2:MvPolynomial (Fin n) K))-
         ∏b∈Zmi.ZlI c i,(X q^2-X b^2:MvPolynomial (Fin n) K):=by
       apply ZgD.ZlW
       intro b hb
       convert Zdv (K:=K) p q eps heps using 1 <;> ring
     exact ZgD.tangent (Zgj p q hpq.ne eps) hgp hgq
       (dvd_refl _) (Zid c i p q eps heps) hG
       (Zaf f hinj c A hA i p hi hip)
       (Zaf f hinj c A hA i q hi (hip.trans hpq.le))
   · have hneq : i≠p := by intro h;subst i;exact hi hp
     have hip':i < p:=lt_of_le_of_ne hip hneq
     have hip0:A i p=0:=by
       apply hinj
       rw [hA,Zmi.Zbj c _ _ i p hi hip',mul_zero,map_zero]
     have hiq0:A i q=0:=by
       apply hinj
       rw [hA,Zmi.Zbj c _ _ i q hi (hip'.trans hpq),mul_zero,map_zero]
     change ZlS p q eps∣A i p-C eps*A i q
     rw [hip0,hiq0,mul_zero,sub_self]
     exact dvd_zero _
end Zct
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] {n:ℕ}
lemma ZjS (r:RootForm n) (v:Fin n→MvPolynomial (Fin n) K):
   aeval v (Zmb (K:=K) r)=∑a,v a*C (normal (K:=K) r a):=by
 rw [ZcI]
 simp only [ZjK,map_sum,map_mul,aeval_C,aeval_X]
 apply Finset.sum_congr rfl
 intro a ha
 exact mul_comm _ _
end ZdK
namespace Zct
open MvPolynomial Matrix
open ZdK
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma ZaR {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (r:RootForm n) (hr:c (owner r)=2) (i a:Fin n):
   Zmb (K:=K) r∣A i a-A i (owner r)*C (normal (K:=K) r a):=by
 classical
 by_cases ha:a=owner r
 · subst a
   rw [normal_owner,map_one,mul_one,sub_self]
   exact dvd_zero _
 · rcases r with p|⟨pq,b⟩
   · have hap:a≠p:=ha
     simpa only [Zmb,owner,normal,Pi.single_eq_of_ne hap,map_zero,mul_zero,sub_zero] using
       ZO f hinj c A hA p hr i a hap.symm
   · let eps:K:=if b then-1 else 1
     have hpq:pq.val.1≠pq.val.2:=pq.property.ne
     have heps:eps^2=1:=by cases b <;> simp [eps]
     have hroot:Zmb (K:=K) (Sum.inr (pq,b))=ZlS pq.val.1 pq.val.2 eps:=by
       cases b <;> simp [Zmb,ZlS,eps,sub_eq_add_neg]
     have hd:ZlS pq.val.1 pq.val.2 eps∣ZhK (K:=K) c:=by
       rw [←hroot]
       exact ZdB c _ hr
     have hm:=ZaP f hinj c A hA pq.val.1 pq.val.2 hpq eps heps hd i
     change ZlS pq.val.1 pq.val.2 eps∣A i pq.val.2+C eps*A i pq.val.1∧
       ∀j,pq.val.1≠j→pq.val.2≠j→ZlS pq.val.1 pq.val.2 eps∣A i j at hm
     have hap:a≠pq.val.1:=ha
     by_cases haq:a=pq.val.2
     · subst a
       have hcoef:C (normal (K:=K) (Sum.inr (pq,b)) pq.val.2)=-(C eps:MvPolynomial (Fin n) K):=by
         cases b <;> simp [normal,eps,Pi.single_apply,hpq,hpq.symm]
       rw [hroot,hcoef,mul_neg,sub_neg_eq_add]
       simpa only [owner,mul_comm] using hm.1
     · have hcoef:C (normal (K:=K) (Sum.inr (pq,b)) a)=(0:MvPolynomial (Fin n) K):=by
         cases b <;> simp [normal,Pi.single_apply,hap,haq]
       rw [hroot,hcoef,mul_zero,sub_zero]
       exact hm.2 a hap.symm (Ne.symm haq)
lemma ZaS {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (r:RootForm n) (hr:c (owner r)=0) (i:Fin n):
   Zmb (K:=K) r∣∑a,A i a*C (normal (K:=K) r a):=by
 rw [←ZjS]
 rcases r with p|⟨pq,b⟩
 · simpa only [Zmb,aeval_X] using ZP f hinj c A hA p hr i
 · let eps:K:=if b then-1 else 1
   have heps:eps^2=1:=by cases b <;> simp [eps]
   have hm:=ZaQ f hinj c A hA pq.val.1 pq.val.2 pq.property hr eps heps i
   change ZlS pq.val.1 pq.val.2 eps∣A i pq.val.1-C eps*A i pq.val.2 at hm
   cases b <;> simpa [Zmb,ZlS,eps,map_add,map_mul,map_neg,sub_eq_add_neg] using hm
lemma Zfn {n:ℕ} (r:RootForm n) (v:Fin n→MvPolynomial (Fin n) K)
   (hn:∀a,Zmb (K:=K) r∣v a-v (owner r)*C (normal (K:=K) r a)):
   Zmb (K:=K) r∣∑a,v a*X a:=by
 classical
 have hs:Zmb (K:=K) r∣∑a,(v a-v (owner r)*C (normal (K:=K) r a))*X a:=
   Finset.dvd_sum (fun a ha => (hn a).mul_right _)
 have he:(∑a,v a*X a)=(∑a,(v a-v (owner r)*C (normal (K:=K) r a))*X a)+
     v (owner r)*Zmb (K:=K) r:=by
   rw [ZcI]
   simp only [ZjK,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum]
   ring
 rw [he]
 exact hs.add (dvd_mul_left _ _)
lemma ZhL {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a) (i:Fin n):
   ZhK (K:=K) c∣∑a,A i a*X a:=by
 classical
 apply Zeu.Zjb
 · intro r hr
   exact Zgq r
 · intro r hr s hs hne hd
   exact hne ((ZkZ r s).mp hd)
 · intro r hr
   apply Zfn
   intro a
   exact ZaR f hinj c A hA r (Finset.mem_filter.mp hr).2 i a
lemma Zdh {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a):
   ∃g:Fin n→MvPolynomial (Fin n) K,A*ᵥ (fun a => X a)=ZhK (K:=K) c•g:=by
 classical
 have hd:∀i,∃g:MvPolynomial (Fin n) K,(∑a,A i a*X a)=ZhK (K:=K) c*g:=
   fun i => ZhL f hinj c A hA i
 choose g hg using hd
 exact ⟨g,funext hg⟩
end Zct
namespace ZaM
open Matrix
variable {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
lemma ZlL (A:Matrix ι ι R) (v:ι→R) (a:R) (p:ι) (hp:v p=1)
   (h:∀i j,a∣A i j-A i p*v j):a^(Fintype.card ι-1)∣A.det:=by
 classical
 choose W hW using h
 apply Zhh A W (fun i => A i p) v a p hp
 intro i j
 rw [←hW]
 ring
lemma Zlc (A:Matrix ι ι R) (v:ι→R) (a:R) (p:ι) (hp:v p=1)
   (h:∀i,a∣(A*ᵥ v) i):a∣A.det:=by
 classical
 choose b hb using h
 have he:A*ᵥ v=a•b:=funext hb
 have hident:(A.adjugate*ᵥ (A*ᵥ v)) p=A.det*v p:=by
   rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
   rfl
 refine ⟨(A.adjugate*ᵥ b) p,?_⟩
 calc
   A.det=A.det*v p:=by rw [hp,mul_one]
   _=(A.adjugate*ᵥ (A*ᵥ v)) p:=hident.symm
   _=a*(A.adjugate*ᵥ b) p:=by
     rw [he,Matrix.mulVec_smul]
     rfl
end ZaM
namespace ZcQ
open Matrix
open scoped BigOperators
variable {R ι:Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
lemma ZiL (A M:Matrix ι ι R) (D:R) (hdet:A.det≠0)
   (hdiv:∀i j,A.det∣((D•M)*A.adjugate) i j):
   ∃V:Matrix ι ι R,V*A=D•M:=by
 classical
 let V:Matrix ι ι R:=fun i j => (hdiv i j).choose
 have hV (i j:ι):((D•M)*A.adjugate) i j=A.det*V i j:=(hdiv i j).choose_spec
 have he:A.det•V=(D•M)*A.adjugate:=by
   ext i j
   exact (hV i j).symm
 have hm:A.det•(V*A)=A.det•(D•M):=by
   calc
     A.det•(V*A)=(A.det•V)*A:=by simp only [Matrix.smul_mul]
     _=((D•M)*A.adjugate)*A:=by rw [he]
     _=(D•M)*(A.adjugate*A):=Matrix.mul_assoc _ _ _
     _=(D•M)*(A.det•(1:Matrix ι ι R)):=by rw [Matrix.adjugate_mul]
     _=A.det•(D•M):=by rw [Matrix.mul_smul,Matrix.mul_one]
 refine ⟨V,?_⟩
 ext i j
 have h:=congrArg (fun N:Matrix ι ι R => N i j) hm
 change A.det*(V*A) i j=A.det*(D•M) i j at h
 exact mul_left_cancel₀ hdet h
lemma ZdZ (A M V:Matrix ι ι R) (D f:R)
   (hdet:A.det≠0) (hV:V*A=D•M)
   (hfactor:D^(Fintype.card ι)*M.det=A.det*f):V.det=f:=by
 have h:=congrArg Matrix.det hV
 rw [Matrix.det_mul,Matrix.det_smul,hfactor] at h
 apply mul_right_cancel₀ hdet
 simpa only [mul_comm] using h
lemma ZdV (A M V:Matrix ι ι R) (D:R) (g x:ι→R)
   (hD:D≠0) (hA:A*ᵥ x=D•g) (hV:V*A=D•M):V*ᵥ g=M*ᵥ x:=by
 have he:=congrArg (fun N:Matrix ι ι R => N*ᵥ x) hV
 rw [←Matrix.mulVec_mulVec,hA,Matrix.mulVec_smul,Matrix.smul_mulVec] at he
 funext i
 have h:=congrArg (fun v:ι→R => v i) he
 exact mul_left_cancel₀ hD h
lemma Zcb (I:Ideal R) (V:Matrix ι ι R) (g p:ι→R)
   (hV:V*ᵥ g=p) (hp:∀i,p i∈I) (i:ι):V.det*g i∈I:=by
 have h:=congrArg (fun v:ι→R => (V.adjugate*ᵥ v) i) hV
 rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at h
 change V.det*g i=(V.adjugate*ᵥ p) i at h
 rw [h]
 exact I.sum_mem (fun j hj => I.mul_mem_left _ (hp j))
end ZcQ
namespace Zct
open MvPolynomial Matrix ZdK
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K] {n:ℕ}
noncomputable def Zlj (c:Fin n→Fin 3)
   (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)):Prop:=
 (∀r:RootForm n,c (owner r)=2→∀i a,
   Zmb (K:=K) r∣A i a-A i (owner r)*C (normal (K:=K) r a))∧
 (∀r:RootForm n,c (owner r)=0→∀i,
   Zmb (K:=K) r∣∑a,A i a*C (normal (K:=K) r a))
noncomputable def Zma (c:Fin n→Fin 3):MvPolynomial (Fin n) K:=
 ZhK (K:=K) c^(n-1)*∏r∈ZmI c,Zmb (K:=K) r
lemma ZcJ (c:Fin n→Fin 3):
   (∏r:RootForm n,(Zmb (K:=K) r)^
     (if c (owner r)=2 then n-1 else if c (owner r)=0 then 1 else 0))=
     Zma (K:=K) c:=by
 classical
 have hi (r:RootForm n):(Zmb (K:=K) r)^
     (if c (owner r)=2 then n-1 else if c (owner r)=0 then 1 else 0)=
     (if c (owner r)=2 then (Zmb (K:=K) r)^(n-1) else 1)*
     (if c (owner r)=0 then Zmb (K:=K) r else 1):=by
   by_cases h2:c (owner r)=2
   · have h0 : c (owner r)≠0 := by rw [h2];decide
     simp only [if_pos h2,if_neg h0,mul_one]
   · by_cases h0:c (owner r)=0
     · simp only [if_neg h2,if_pos h0,pow_one,one_mul]
     · simp only [if_neg h2,if_neg h0,pow_zero,one_mul]
 simp_rw [hi]
 rw [Finset.prod_mul_distrib]
 simp only [Zma,ZhK,Zmv,ZmI,←Finset.prod_filter,Finset.prod_pow]
lemma ZdU (c:Fin n→Fin 3)
   (B:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)) (hB:Zlj c B):
   Zma (K:=K) c∣B.det:=by
 classical
 rw [←ZcJ]
 apply Zeu.Zfj
 · intro r hr
   exact Zgq r
 · intro r hr s hs hne hd
   exact hne ((ZkZ r s).mp hd)
 · intro r hr
   by_cases h2:c (owner r)=2
   · rw [if_pos h2]
     have he := ZaM.ZlL B (fun a => C (normal (K:=K) r a))
       (Zmb (K:=K) r) (owner r) (by rw [normal_owner,map_one]) (hB.1 r h2)
     simpa only [Fintype.card_fin] using he
   · rw [if_neg h2]
     by_cases h0:c (owner r)=0
     · rw [if_pos h0,pow_one]
       apply ZaM.Zlc B (fun a => C (normal (K:=K) r a))
         (Zmb (K:=K) r) (owner r) (by rw [normal_owner,map_one])
       intro i
       exact hB.2 r h0 i
     · rw [if_neg h0,pow_zero]
       exact one_dvd _
lemma Zet (c:Fin n→Fin 3)
   (M:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hM:∀r:RootForm n,∀i,Zmb (K:=K) r∣∑a,M i a*C (normal (K:=K) r a)):
   Zlj c (ZhK (K:=K) c•M):=by
 constructor
 · intro r hr i a
   have hd:=ZdB (K:=K) c r hr
   change Zmb (K:=K) r∣ZhK (K:=K) c*M i a-
     ZhK (K:=K) c*M i (owner r)*C (normal (K:=K) r a)
   convert hd.mul_right (M i a-M i (owner r)*C (normal (K:=K) r a)) using 1 <;> ring
 · intro r hr i
   have hd:=(hM r i).mul_left (ZhK (K:=K) c)
   change Zmb (K:=K) r∣∑a,(ZhK (K:=K) c*M i a)*C (normal (K:=K) r a)
   simpa only [Finset.mul_sum,mul_assoc] using hd
lemma ZfI (c:Fin n→Fin 3)
   (A B:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:Zlj c A) (hB:Zlj c B) (i j:Fin n):
   Zlj c (A.updateRow j (B i)):=by
 constructor
 · intro r hr k a
   by_cases hk:k=j
   · subst k
     simpa only [Matrix.updateRow_self] using hB.1 r hr i a
   · simpa only [Matrix.updateRow_ne hk] using hA.1 r hr k a
 · intro r hr k
   by_cases hk:k=j
   · subst k
     simpa only [Matrix.updateRow_self] using hB.2 r hr i
   · simpa only [Matrix.updateRow_ne hk] using hA.2 r hr k
lemma ZbQ
   (A B:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)) (i j:Fin n):
   (A.updateRow j (B i)).det=(B*A.adjugate) i j:=by
 calc
   (A.updateRow j (B i)).det=Matrix.cramer A.transpose (B i) j:=
     (Matrix.cramer_transpose_apply A (B i) j).symm
   _=(A.transpose.adjugate*ᵥ B i) j:=
     congrArg (fun v : Fin n → MvPolynomial (Fin n) K => v j)
       (Matrix.cramer_eq_adjugate_mulVec A.transpose (B i))
   _=(B*A.adjugate) i j:=by
     change (∑k:Fin n,A.transpose.adjugate j k*B i k)=∑k:Fin n,B i k*A.adjugate k j
     apply Finset.sum_congr rfl
     intro k hk
     have ht:A.transpose.adjugate j k=A.adjugate k j:=by
       exact congrArg (fun N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K) => N j k)
         (Matrix.adjugate_transpose A).symm
     rw [ht]
     exact mul_comm (A.adjugate k j) (B i k)
lemma Zab (c:Fin n→Fin 3)
   (A M:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:Zlj c A) (hM:∀r:RootForm n,∀i,
     Zmb (K:=K) r∣∑a,M i a*C (normal (K:=K) r a))
   (u:MvPolynomial (Fin n) K) (hu:IsUnit u)
   (hdet:A.det=u*Zma (K:=K) c) (hnz:A.det≠0):
   ∃V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K),V*A=ZhK (K:=K) c•M:=by
 apply ZcQ.ZiL A M (ZhK (K:=K) c) hnz
 intro i j
 have hd:=ZdU c (A.updateRow j ((ZhK (K:=K) c•M) i))
   (ZfI c A (ZhK (K:=K) c•M) hA (Zet c M hM) i j)
 rw [ZbQ] at hd
 have hunit:A.det∣Zma (K:=K) c:=by
   rw [hdet]
   simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp hu) (dvd_refl (Zma (K:=K) c))
 exact hunit.trans hd
end Zct
namespace Zmi
open scoped BigOperators
variable {K:Type*} [Field K] {n:ℕ}
lemma ZkI (F:Fin n→Fin n→K) (q:Fin n→Prop) [DecidablePred q]:
   (∏i,∏j∈Finset.univ.filter (fun j : Fin n => j < i ∧ q j),F j i)=
     ∏j∈Finset.univ.filter q,∏i∈Finset.univ.filter (fun i:Fin n => j < i),F j i:=by
 classical
 simp only [Finset.prod_filter]
 rw [Finset.prod_comm]
 apply Finset.prod_congr rfl
 intro j hj
 by_cases hq:q j
 · simp only [hq,and_true,if_true]
 · simp only [hq,and_false,if_false,Finset.prod_const_one]
noncomputable def flagFactor {R:Type*} [CommRing R] (x:Fin n→R) (i:Fin n):R:=
 x i*∏j∈Finset.univ.filter (fun j:Fin n => i < j),(x i^2-x j^2)
noncomputable def flagProduct {R:Type*} [CommRing R]
   (c:Fin n→Fin 3) (x:Fin n→R) (t:Fin 3):R:=
 ∏i∈Finset.univ.filter (fun i:Fin n => c i=t),flagFactor x i
noncomputable def ZkW {R:Type*} [CommRing R] (c:Fin n→Fin 3):R:=
 ∏i∈Finset.univ.filter (fun i : Fin n => c i=2),
   (-1:R)^(Finset.univ.filter (fun j:Fin n => i < j)).card
lemma Zig {R:Type*} [CommRing R] (c:Fin n→Fin 3):
   (ZkW (R:=R) c)^2=1:=by
 rw [ZkW,←Finset.prod_pow]
 apply Finset.prod_eq_one
 intro i hi
 rw [←pow_mul,Nat.mul_comm _ 2,pow_mul]
 simp only [neg_one_sq,one_pow]
lemma ZdE (c:Fin n→Fin 3) (x:Fin n→K)
   (hx:∀i,x i≠0) (hinj:Function.Injective (fun i => x i^2)):
   (signedMatrix c x (ZkY c x)).det*flagProduct c x 2=
     ZkW (R:=K) c*flagProduct c x 0:=by
 classical
 let U:=Finset.univ.filter (fun i:Fin n => c i=0)
 let D:=Finset.univ.filter (fun i:Fin n => c i=2)
 let C0:=∏i:Fin n,x i
 let CU:=∏i∈U,x i
 let CD:=∏i∈D,x i
 let QU:=∏i∈U,∏j∈Finset.univ.filter (fun j:Fin n => i < j),(x i^2-x j^2)
 let QD:=∏i∈D,∏j∈Finset.univ.filter (fun j:Fin n => i < j),(x i^2-x j^2)
 let e:K:=∏i∈D,(-1:K)^(Finset.univ.filter (fun j:Fin n => i < j)).card
 let w:Fin n→K:=fun i => if c i=2 then 1 else if c i=1 then x i else x i^2
 have hC0:C0≠0:=Finset.prod_ne_zero_iff.mpr (fun i hi => hx i)
 have he0:e≠0:=by
   apply Finset.prod_ne_zero_iff.mpr
   intro i hi
   exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
 have hweights:(∏i,w i)*CD=C0*CU:=by
   have hi (i:Fin n):w i*(if c i=2 then x i else 1)=x i*(if c i=0 then x i else 1):=by
     have hc:c i=0∨c i=1∨c i=2:=by omega
     rcases hc with hc|hc|hc <;> simp [w,hc,pow_two]
   have he:=congrArg (fun z:Fin n→K => ∏i,z i) (funext hi)
   simpa only [Finset.prod_mul_distrib,←Finset.prod_filter] using he
 have hpos:(∏i,ZkY c x i (x i^2))=QU:=by
   exact ZkI (fun j i => x j^2-x i^2) (fun j => c j=0)
 have hneg:(∏i,∏j∈ZlI c i,(x i^2-x j^2))=e*QD:=by
   have hs:=ZkI (fun j i => x i^2-x j^2) (fun j => c j=2)
   change (∏i,∏j∈Finset.univ.filter (fun j : Fin n => j < i ∧ c j=2),
     (x i^2-x j^2))=e*QD
   rw [hs]
   change (∏i∈D,∏j∈Finset.univ.filter (fun j:Fin n => i < j),(x j^2-x i^2))=e*QD
   have hi (i : Fin n) : (∏j∈Finset.univ.filter (fun j : Fin n => i < j),(x j^2-x i^2))=
       (-1 : K)^(Finset.univ.filter (fun j : Fin n => i < j)).card*
         ∏j∈Finset.univ.filter (fun j:Fin n => i < j),(x i^2-x j^2):=by
     rw [←Finset.prod_const,←Finset.prod_mul_distrib]
     apply Finset.prod_congr rfl
     intro j hj
     ring
   simp_rw [hi]
   exact Finset.prod_mul_distrib
 have hdiag (i:Fin n):signedMatrix c x (ZkY c x) i i*
     (x i*(∏j∈ZlI c i,(x i^2-x j^2)))=w i*ZkY c x i (x i^2):=by
   have hd:x i*(∏j∈ZlI c i,(x i^2-x j^2))≠0:=by
     apply mul_ne_zero (hx i)
     apply Finset.prod_ne_zero_iff.mpr
     intro j hj
     apply sub_ne_zero.mpr
     intro he
     have hji:=hinj he
     subst j
     exact (lt_irrefl i.val) (Finset.mem_filter.mp hj).2.1
   rw [Zfp]
   change (w i*(ZkY c x i (x i^2)/(x i*∏j∈ZlI c i,(x i^2-x j^2))))*
     (x i*∏j∈ZlI c i,(x i^2-x j^2))=_
   rw [mul_assoc,div_mul_cancel₀ _ hd]
 have hh:=congrArg (fun z:Fin n→K => ∏i,z i) (funext hdiag)
 simp only [Finset.prod_mul_distrib,←ZjZ,hpos,hneg] at hh
 have hmain:(signedMatrix c x (ZkY c x)).det*e*(CD*QD)=CU*QU:=by
   apply mul_left_cancel₀ hC0
   calc
     C0*((signedMatrix c x (ZkY c x)).det*e*(CD*QD))=
         ((signedMatrix c x (ZkY c x)).det*(C0*(e*QD)))*CD:=by ring
     _=((∏i,w i)*QU)*CD:=by rw [hh]
     _=((∏i,w i)*CD)*QU:=by ring
     _=C0*(CU*QU):=by rw [hweights];ring
 have hD:flagProduct c x 2=CD*QD:=Finset.prod_mul_distrib
 have hU:flagProduct c x 0=CU*QU:=Finset.prod_mul_distrib
 have he2:e^2=1:=Zig c
 change (signedMatrix c x (ZkY c x)).det*flagProduct c x 2=e*flagProduct c x 0
 rw [hD,hU]
 apply mul_left_cancel₀ he0
 calc
   e*((signedMatrix c x (ZkY c x)).det*(CD*QD))=
       (signedMatrix c x (ZkY c x)).det*e*(CD*QD):=by ring
   _=CU*QU:=hmain
   _=e*(e*(CU*QU)):=by rw [←mul_assoc,←pow_two,he2,one_mul]
end Zmi
namespace Zmi
open scoped BigOperators
lemma ZkR {R S:Type*} [CommRing R] [CommRing S] {n:ℕ}
   (f:R→+*S) (c:Fin n→Fin 3) (x:Fin n→R) (t:Fin 3):
   f (flagProduct c x t)=flagProduct c (fun i => f (x i)) t:=by
 simp only [flagProduct,flagFactor,map_prod,map_mul,map_sub,map_pow]
lemma Zhb {R S:Type*} [CommRing R] [CommRing S] {n:ℕ}
   (f:R→+*S) (c:Fin n→Fin 3):
   f (ZkW (R:=R) c)=ZkW (R:=S) c:=by
 simp only [ZkW,map_prod,map_pow,map_neg,map_one]
end Zmi
namespace ZdK
open MvPolynomial
open scoped BigOperators
variable {K:Type*} [Field K] {n:ℕ}
lemma ZcK (w:Fin n→ℕ):
   (∏r:RootForm n,(Zmb (K:=K) r)^(w (owner r)))=
     ∏i:Fin n,(Zmi.flagFactor (fun j => (X j:MvPolynomial (Fin n) K)) i)^(w i):=by
 classical
 have hbool (p:OrderedPair n):
     (∏b:Bool,(Zmb (K:=K) (Sum.inr (p,b)))^(w (owner (Sum.inr (p,b)))))=
       (X p.val.1^2-X p.val.2^2:MvPolynomial (Fin n) K)^(w p.val.1):=by
   rw [Fintype.prod_bool]
   simp only [owner]
   rw [show Zmb (K:=K) (Sum.inr (p,true))=X p.val.1+X p.val.2 by simp [Zmb],
     show Zmb (K:=K) (Sum.inr (p,false))=X p.val.1-X p.val.2 by simp [Zmb,sub_eq_add_neg]]
   rw [←mul_pow]
   congr 1
   ring
 have hsub := Finset.prod_subtype (F:=inferInstance) (p:=fun a : Fin n×Fin n => a.1 < a.2)
   (Finset.univ.filter (fun a:Fin n×Fin n => a.1 < a.2))
   (by intro a;simp) (fun a : Fin n×Fin n =>
     (X a.1^2-X a.2^2:MvPolynomial (Fin n) K)^(w a.1))
 have hpairs:(∏p:OrderedPair n,(X p.val.1^2-X p.val.2^2:MvPolynomial (Fin n) K)^(w p.val.1))=
     ∏i : Fin n,∏j∈Finset.univ.filter (fun j : Fin n => i < j),
       (X i^2-X j^2:MvPolynomial (Fin n) K)^(w i):=by
   rw [←hsub,Finset.prod_filter,Fintype.prod_prod_type]
   simp only [Finset.prod_filter]
 calc
   (∏r:RootForm n,(Zmb (K:=K) r)^(w (owner r)))=
       (∏i:Fin n,(X i:MvPolynomial (Fin n) K)^(w i))*
         ∏p:OrderedPair n,(X p.val.1^2-X p.val.2^2:MvPolynomial (Fin n) K)^(w p.val.1):=by
     rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
     apply congrArg (fun z:MvPolynomial (Fin n) K => (∏i:Fin n,(X i:MvPolynomial (Fin n) K)^(w i))*z)
     exact Finset.prod_congr rfl (fun p hp => hbool p)
   _=_:=by
     rw [hpairs,←Finset.prod_mul_distrib]
     apply Finset.prod_congr rfl
     intro i hi
     simp only [Zmi.flagFactor,mul_pow,Finset.prod_pow]
lemma ZbN (c:Fin n→Fin 3) (t:Fin 3):
   (∏r∈Finset.univ.filter (fun r : RootForm n => c (owner r)=t),Zmb (K:=K) r)=
     Zmi.flagProduct c (fun j => (X j:MvPolynomial (Fin n) K)) t:=by
 have he:=ZcK (K:=K) (fun i => if c i=t then 1 else 0)
 simpa only [Zmi.flagProduct,Finset.prod_filter,pow_ite,pow_one,pow_zero] using he
lemma Zde (c:Fin n→Fin 3):
   ZhK (K:=K) c=
     Zmi.flagProduct c (fun j => (X j:MvPolynomial (Fin n) K)) 2:=
 ZbN c 2
lemma Zdy (c:Fin n→Fin 3):
   (∏r∈ZmI c,Zmb (K:=K) r)=
     Zmi.flagProduct c (fun j => (X j:MvPolynomial (Fin n) K)) 0:=
 ZbN c 0
end ZdK
namespace Zct
open MvPolynomial
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma ZbV {n:ℕ} (hn:0 < n)
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZdK.ZhK c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a):
   A.det=C (Zmi.ZkW (R:=K) c)*
     (ZdK.ZhK c)^(n-1)*
       (∏r∈ZdK.ZmI c,ZdK.Zmb (K:=K) r):=by
 classical
 have hx:∀i:Fin n,f (X i)≠0:=by
   intro i hz
   exact MvPolynomial.X_ne_zero i (hinj (hz.trans (map_zero f).symm))
 have hsq : Function.Injective (fun i : Fin n => f (X i)^2) := by
   intro i j he
   by_contra hij
   apply quad_ne_zero (K:=K) i j hij
   apply hinj
   simpa only [map_sub,map_pow,sub_self,map_zero] using
     (show f (X i)^2-f (X j)^2=0 from sub_eq_zero.mpr he)
 let D:=ZdK.ZhK (K:=K) c
 let Q:=∏r∈ZdK.ZmI c,ZdK.Zmb (K:=K) r
 let e:K:=Zmi.ZkW (R:=K) c
 have hD:f D≠0:=by
   intro hz
   exact ZdK.ZbC c (hinj (hz.trans (map_zero f).symm))
 have hmat : A.map f=f D •Zmi.signedMatrix c (fun j => f (X j))
     (Zmi.ZkY c (fun j => f (X j))):=by ext i a;exact hA i a
 have hsign:Zmi.ZkW (R:=F) c=f (C e):=by
   simpa only [RingHom.comp_apply] using (Zmi.Zhb (f.comp C) c).symm
 have hflagD : Zmi.flagProduct c (fun j => f (X j)) 2=f D := by
   dsimp [D]
   rw [ZdK.Zde,Zmi.ZkR]
 have hflagQ : Zmi.flagProduct c (fun j => f (X j)) 0=f Q := by
   dsimp [Q]
   rw [ZdK.Zdy,Zmi.ZkR]
 have hdet:=Zmi.ZdE c (fun j => f (X j)) hx hsq
 rw [hflagD,hflagQ,hsign] at hdet
 apply hinj
 simp only [map_mul,map_pow]
 have hdetA : f A.det=(f D)^n*(Zmi.signedMatrix c (fun j => f (X j))
     (Zmi.ZkY c (fun j => f (X j)))).det:=by
   rw [f.map_det]
   change (A.map f).det=_
   rw [hmat,Matrix.det_smul,Fintype.card_fin]
 change f A.det=f (C e)*(f D)^(n-1)*f Q
 rw [hdetA]
 have hpow:(f D)^n=(f D)^(n-1)*f D:=by
   simpa only [Nat.sub_add_cancel (by omega:1≤n)] using pow_succ (f D) (n-1)
 rw [hpow]
 calc
   (f D)^(n-1)*f D*(Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j)))).det=
       (f D)^(n-1)*((Zmi.signedMatrix c (fun j => f (X j))
         (Zmi.ZkY c (fun j => f (X j)))).det*f D):=by ring
   _=(f D)^(n-1)*(f (C e)*f Q):=by rw [hdet]
   _=_:=by ring
end Zct
namespace Zct
open MvPolynomial Matrix ZdK
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma ZdM {n:ℕ} (f:MvPolynomial (Fin n) K→+*F)
   (hinj:Function.Injective f) (c:Fin n→Fin 3)
   (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a):Zlj c A:=by
 exact ⟨fun r hr i a => ZaR f hinj c A hA r hr i a,
   fun r hr i => ZaS f hinj c A hA r hr i⟩
lemma ZaO {n:ℕ} (hn:0 < n)
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A M:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (hM:∀r:RootForm n,∀i,Zmb (K:=K) r∣∑a,M i a*C (normal (K:=K) r a)):
   ∃V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K),V*A=ZhK (K:=K) c•M:=by
 let e:K:=Zmi.ZkW (R:=K) c
 have he:IsUnit (C e:MvPolynomial (Fin n) K):=by
   have henz:e≠0:=by
     intro hz
     have hs:e^2=1:=Zmi.Zig c
     rw [hz,zero_pow (by decide:2≠0)] at hs
     exact zero_ne_one hs
   exact (isUnit_iff_ne_zero.mpr henz).map C
 apply Zab c A M (ZdM f hinj c A hA) hM (C e) he
 · simpa only [Zma,mul_assoc] using ZbV hn f hinj c A hA
 · exact ZbB f hinj c A hA
noncomputable def Zhi (n:ℕ):Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K):=
 fun i a => X a^(2*i.val+1)
lemma Zbt (n:ℕ) (r:RootForm n) (i:Fin n):
   Zmb (K:=K) r∣∑a,Zhi (K:=K) n i a*C (normal (K:=K) r a):=by
 rw [←ZjS]
 rcases r with p|⟨pq,b⟩
 · simp only [Zmb,aeval_X,Zhi]
   refine ⟨X p^(2*i.val),?_⟩
   exact pow_succ' _ _
 · cases b
   · simpa [Zmb,Zhi,map_add,map_mul,map_neg,sub_eq_add_neg] using
       sub_dvd_pow_sub_pow (X pq.val.1:MvPolynomial (Fin n) K) (X pq.val.2) (2*i.val+1)
   · have ho:Odd (2*i.val+1):=⟨i.val,rfl⟩
     have h:=sub_dvd_pow_sub_pow (X pq.val.1:MvPolynomial (Fin n) K) (-X pq.val.2) (2*i.val+1)
     rw [neg_pow,ho.neg_one_pow,neg_one_mul] at h
     simpa [Zmb,Zhi,map_add,map_mul,map_neg,sub_eq_add_neg] using h
lemma Zbh (n:ℕ):
   Zhi (K:=K) n *ᵥ (fun a => X a)=
     fun i => ∑a:Fin n,(X a:MvPolynomial (Fin n) K)^(2*i.val+2):=by
 funext i
 rw [Matrix.mulVec_apply_eq_sum]
 apply Finset.sum_congr rfl
 intro a ha
 exact (pow_succ _ _).symm
lemma Zax {n:ℕ} (hn:0 < n)
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a):
   ∃g:Fin n→MvPolynomial (Fin n) K,
     ∃V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K),
     A*ᵥ (fun a => X a)=ZhK (K:=K) c•g∧
     V*A=ZhK (K:=K) c•Zhi (K:=K) n∧
     V*ᵥ g=(fun i => ∑a:Fin n,(X a:MvPolynomial (Fin n) K)^(2*i.val+2)):=by
 obtain ⟨g,hg⟩:=Zdh f hinj c A hA
 obtain ⟨V,hV⟩:=ZaO hn f hinj c A (Zhi (K:=K) n) hA
   (Zbt n)
 refine ⟨g,V,hg,hV,?_⟩
 rw [←Zbh]
 exact ZcQ.ZdV A (Zhi (K:=K) n) V
   (ZhK (K:=K) c) g (fun a => X a) (ZbC c) hg hV
end Zct
namespace Zcu
open MvPolynomial
variable {K ι:Type*} [Field K] [Fintype ι]
lemma ZaU (D:DirectSum.Decomposition (homogeneousSubmodule ι K))
   (q:MvPolynomial ι K) (k:ℕ):
   (D.decompose' q k:MvPolynomial ι K)=homogeneousComponent k q:=by
 rw [show D=MvPolynomial.decomposition from Subsingleton.elim _ _]
 exact MvPolynomial.decomposition.decompose'_apply q k
lemma ZiE {f:MvPolynomial ι K} {e:ℕ} (hf:f.IsHomogeneous e)
   (q:MvPolynomial ι K) (k:ℕ):
   homogeneousComponent (e+k) (f*q)=f*homogeneousComponent k q:=by
 letI:GradedAlgebra (homogeneousSubmodule ι K):=MvPolynomial.gradedAlgebra
 have h:=DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule ι K) (j:=k) (b:=q) hf
 have hp (q:MvPolynomial ι K) (k:ℕ):
     (DirectSum.decompose (homogeneousSubmodule ι K) q k:MvPolynomial ι K)=homogeneousComponent k q:=
   ZaU inferInstance q k
 simpa only [hp] using h
lemma Zib {f g:MvPolynomial ι K} {a b:ℕ}
   (hf:f.IsHomogeneous a) (hf0:f≠0) (hfg:(f*g).IsHomogeneous (a+b)):
   g.IsHomogeneous b:=by
 have h:f*homogeneousComponent b g=f*g:=
   (ZiE hf g b).symm.trans (homogeneousComponent_eq_self hfg)
 have he:homogeneousComponent b g=g:=mul_left_cancel₀ hf0 h
 rw [←he]
 exact homogeneousComponent_isHomogeneous b g
end Zcu
namespace Zct
open MvPolynomial Matrix ZdK
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
noncomputable def Zln {n:ℕ} (c:Fin n→Fin 3):ℕ:=(Zmv c).card
noncomputable def ZmH {n:ℕ} (c:Fin n→Fin 3) (i:Fin n):ℕ:=
 (Finset.univ.filter (fun j:Fin n => j.val < i.val∧c j=0)).card
lemma ZjT {n:ℕ} (r:RootForm n):
   (Zmb (K:=K) r).IsHomogeneous 1:=by
 rcases r with i|⟨pq,b⟩
 · exact MvPolynomial.isHomogeneous_X K i
 · cases b
   · simpa [Zmb,sub_eq_add_neg] using
       (MvPolynomial.isHomogeneous_X K pq.val.1).sub (MvPolynomial.isHomogeneous_X K pq.val.2)
   · simpa [Zmb] using
       (MvPolynomial.isHomogeneous_X K pq.val.1).add (MvPolynomial.isHomogeneous_X K pq.val.2)
lemma ZfH {n:ℕ} (c:Fin n→Fin 3):
   (ZhK (K:=K) c).IsHomogeneous (Zln c):=by
 simpa only [ZhK,Zln,Finset.sum_const_nat,Nat.mul_one] using
   MvPolynomial.IsHomogeneous.prod (Zmv c) (Zmb (K:=K)) (fun _ => 1)
     (fun r hr => ZjT r)
lemma ZaJ {n:ℕ} (a b:Fin n):
   (X a^2-X b^2:MvPolynomial (Fin n) K).IsHomogeneous 2:=by
 simpa only [one_mul] using
   ((MvPolynomial.isHomogeneous_X K a).pow 2).sub ((MvPolynomial.isHomogeneous_X K b).pow 2)
lemma Zhg {n:ℕ} (c:Fin n→Fin 3) (i a:Fin n):
   (nodeNum (K:=K) c i a).IsHomogeneous (2*ZmH c i):=by
 simpa only [nodeNum,ZmH,Finset.sum_const_nat,Nat.mul_comm] using
   MvPolynomial.IsHomogeneous.prod (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ c j=0))
     (fun j => (X j^2-X a^2:MvPolynomial (Fin n) K)) (fun _ => 2)
     (fun j hj => ZaJ j a)
lemma Zhe {n:ℕ} (S:Finset (Fin n)) (a:Fin n):
   (nodeDen (K:=K) S a).IsHomogeneous (1+2*(S.erase a).card):=by
 have hp:(∏b∈S.erase a,(X a^2-X b^2:MvPolynomial (Fin n) K)).IsHomogeneous (2*(S.erase a).card):=by
   simpa only [Finset.sum_const_nat,Nat.mul_comm] using
     MvPolynomial.IsHomogeneous.prod (S.erase a) (fun b => (X a^2-X b^2 : MvPolynomial (Fin n) K))
       (fun _ => 2) (fun b hb => ZaJ a b)
 exact (MvPolynomial.isHomogeneous_X K a).mul hp
lemma Zcx {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (i k a:Fin n) (hik:i≤k)
   (w v:MvPolynomial (Fin n) K) (d beta:ℕ) (hw:w.IsHomogeneous d)
   (hdegree:beta+1+2*(Zmi.ZlI c i).card=d+2*ZmH c i)
   (hv:f v=f (ZhK (K:=K) c)*
     (f w*Zmi.ZjJ c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i k a)):
   v.IsHomogeneous (Zln c+beta):=by
 classical
 by_cases ha:a∈Zmi.nodeSet c i k
 · have hknot:k∉Zmi.ZlI c i:=by
     intro hk
     exact (not_lt_of_ge hik) (Finset.mem_filter.mp hk).2.1
   have hcard:((Zmi.nodeSet c i k).erase a).card=(Zmi.ZlI c i).card:=by
     rw [Finset.card_erase_of_mem ha,Zmi.nodeSet,Finset.card_insert_of_notMem hknot]
     omega
   have hden:(nodeDen (K:=K) (Zmi.nodeSet c i k) a).IsHomogeneous
       (1+2*(Zmi.ZlI c i).card):=by
     simpa only [hcard] using Zhe (K:=K) (Zmi.nodeSet c i k) a
   apply Zcu.Zib hden (ZkT _ _)
   rw [ZdQ f hinj c i k a ha w v hv]
   convert ((ZfH (K:=K) c).mul hw).mul (Zhg (K:=K) c i a) using 1 <;> omega
 · have hz:v=0:=by
     apply hinj
     simpa only [Zmi.ZjJ,if_neg ha,mul_zero,map_zero] using hv
   rw [hz]
   exact MvPolynomial.isHomogeneous_zero _ _ _
lemma ZdN {n:ℕ}
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (i:Fin n) (beta:ℕ)
   (hdegree:beta+1+2*(Zmi.ZlI c i).card=
     2-(c i).val+2*ZmH c i):
   ∀a,(A i a).IsHomogeneous (Zln c+beta):=by
 classical
 intro a
 by_cases hc2:c i=2
 · apply Zcx f hinj c i i a le_rfl 1 (A i a) 0 beta (MvPolynomial.isHomogeneous_one _ _)
   · simpa only [hc2,show (2:Fin 3).val=2 by rfl,Nat.sub_self,zero_add] using hdegree
   · simpa only [Zmi.signedMatrix,if_pos hc2,map_one,one_mul] using hA i a
 · by_cases hc1:c i=1
   · apply Zcx f hinj c i i a le_rfl (X i) (A i a) 1 beta (MvPolynomial.isHomogeneous_X K i)
     · simpa only [hc1,show (1:Fin 3).val=1 by rfl,show (2:ℕ)-1=1 by rfl] using hdegree
     · simpa only [Zmi.signedMatrix,if_neg hc2,if_pos hc1] using hA i a
   · have hc0 : c i=0 := by omega
     let S:=Finset.univ.filter (fun k:Fin n => i.val≤k.val)
     have hex:∀k,∃v:Fin n→MvPolynomial (Fin n) K,k∈S→
         ∀a,f (v a)=f (ZhK (K:=K) c)*
           (f (X k^2)*Zmi.ZjJ c (fun j => f (X j))
             (Zmi.ZkY c (fun j => f (X j))) i k a):=by
       intro k
       by_cases hk:k∈S
       · obtain ⟨v,hv⟩:=ZeI f hinj c i k (Finset.mem_filter.mp hk).2
           (X k^2) (Or.inr ⟨X k,by rw [pow_two]⟩)
         exact ⟨v,fun _ => hv⟩
       · exact ⟨0,fun h => (hk h).elim⟩
     choose v hv using hex
     have he:A i a=∑k∈S,v k a:=by
       apply hinj
       rw [hA]
       simp only [Zmi.signedMatrix,if_neg hc2,if_neg hc1,Finset.mul_sum,map_sum]
       apply Finset.sum_congr rfl
       intro k hk
       simpa only [map_pow] using (hv k hk a).symm
     rw [he]
     apply MvPolynomial.IsHomogeneous.sum
     intro k hk
     apply Zcx f hinj c i k a (Finset.mem_filter.mp hk).2 (X k^2) (v k a) 2 beta
     · simpa only [one_mul] using (MvPolynomial.isHomogeneous_X K k).pow 2
     · simpa only [hc0,Fin.val_zero,Nat.sub_zero] using hdegree
     · exact hv k hk a
lemma Zbo {n:ℕ} (c:Fin n→Fin 3)
   (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K)) (g:Fin n→MvPolynomial (Fin n) K)
   (i:Fin n) (beta:ℕ) (hrow:∀a,(A i a).IsHomogeneous (Zln c+beta))
   (hg:(A*ᵥ (fun a => X a)) i=ZhK (K:=K) c*g i):
   (g i).IsHomogeneous (beta+1):=by
 apply Zcu.Zib (ZfH (K:=K) c) (ZbC c)
 rw [←hg,Matrix.mulVec_apply_eq_sum]
 apply MvPolynomial.IsHomogeneous.sum
 intro a ha
 simpa only [Nat.add_assoc] using (hrow a).mul (MvPolynomial.isHomogeneous_X K a)
end Zct
namespace Zfu
open MvPolynomial Matrix RingTheory.Sequence
open Zct ZdK
open scoped BigOperators
noncomputable def eulerIdeal {n:ℕ} (g:Fin n→MvPolynomial (Fin n) ℂ):Ideal (MvPolynomial (Fin n) ℂ):=
 Ideal.span (Set.range g)
lemma list_ideal {n:ℕ} (g:Fin n→MvPolynomial (Fin n) ℂ):
   Ideal.ofList (List.ofFn g)=eulerIdeal g:=by
 unfold Ideal.ofList eulerIdeal
 congr 1
 ext p
 simp only [Set.mem_setOf_eq,List.mem_ofFn,Set.mem_range]
lemma powers_le {n:ℕ} (g:Fin n→MvPolynomial (Fin n) ℂ)
   (V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
   (hV:V*ᵥ g=fun i => ∑a:Fin n,(X a:MvPolynomial (Fin n) ℂ)^(2*i.val+2)):
   Zmh.baseIdeal n≤eulerIdeal g:=by
 rw [Zmh.baseIdeal,Ideal.ofList]
 apply Ideal.span_le.mpr
 intro p hp
 obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
 rw [←congrFun hV i,Matrix.mulVec_apply_eq_sum]
 exact (eulerIdeal g).sum_mem (fun a ha => (eulerIdeal g).mul_mem_left _ (Ideal.subset_span ⟨a,rfl⟩))
lemma origin_only {n:ℕ} (g:Fin n→MvPolynomial (Fin n) ℂ)
   (V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
   (hV:V*ᵥ g=fun i => ∑a:Fin n,(X a:MvPolynomial (Fin n) ℂ)^(2*i.val+2)):
   ∀x∈zeroLocus ℂ (eulerIdeal g),x=0:=by
 intro x hx
 apply Zmh.origin_only n x
 intro p hp
 exact hx p (powers_le g V hV hp)
lemma Zks {F:Type*} [Field F] {n:ℕ} (hn:0 < n)
   (f:MvPolynomial (Fin n) ℂ→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
   (hA:∀i a,f (A i a)=f (ZhK (K:=ℂ) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (beta:ℕ→ℕ)
   (hdegree:∀i:Fin n,beta i.val+1+2*(Zmi.ZlI c i).card=
     2-(c i).val+2*ZmH c i):
   ∃g:Fin n→MvPolynomial (Fin n) ℂ,
     ∃V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ),
     A*ᵥ (fun a => X a)=ZhK (K:=ℂ) c•g∧
     V*A=ZhK (K:=ℂ) c•Zhi (K:=ℂ) n∧
     V*ᵥ g=(fun i => ∑a:Fin n,(X a:MvPolynomial (Fin n) ℂ)^(2*i.val+2))∧
     (∀i,(g i).IsHomogeneous (beta i.val+1))∧
     IsRegular (MvPolynomial (Fin n) ℂ) (List.ofFn g)∧
     (∀L N:Ideal (MvPolynomial (Fin n) ℂ),L⊓N=eulerIdeal g→L=eulerIdeal g∨N=eulerIdeal g)∧
     Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸eulerIdeal g)=∏k∈Finset.range n,(beta k+1):=by
 classical
 obtain ⟨g,V,hg,hV,hp⟩:=Zax hn f hinj c A hA
 have hhom:∀i,(g i).IsHomogeneous (beta i.val+1):=by
   intro i
   exact Zbo c A g i (beta i.val)
     (ZdN f hinj c A hA i (beta i.val) (hdegree i)) (congrFun hg i)
 have hzero:∀x∈zeroLocus ℂ (Ideal.ofList (List.ofFn g)),x=0:=by
   rw [list_ideal]
   exact origin_only g V hp
 have horg:(0:Fin n→ℂ)∈zeroLocus ℂ (Ideal.ofList (List.ofFn g)):=by
   rw [Ideal.ofList,zeroLocus_span]
   intro p hp'
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp'
   change aeval (fun _:Fin n => (0:ℂ)) (g i)=0
   rw [aeval_zero',Algebra.algebraMap_self,constantCoeff_eq]
   exact (hhom i).coeff_eq_zero (by simp only [map_zero];omega)
 have hh:∀p∈List.ofFn g,∃d,p.IsHomogeneous d:=by
   intro p hp'
   obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp'
   exact ⟨_,hhom i⟩
 have hreg:IsRegular (MvPolynomial (Fin n) ℂ) (List.ofFn g):=
   ZaL.Zer n _ (by simp) hh hzero horg
 have hirr:∀L N:Ideal (MvPolynomial (Fin n) ℂ),L⊓N=eulerIdeal g→L=eulerIdeal g∨N=eulerIdeal g:=by
   simpa only [list_ideal] using
     ZaL.ZbH n (List.ofFn g) (by simp) hh hzero horg
 refine ⟨g,V,hg,hV,hp,hhom,hreg,hirr,?_⟩
 have hdeg:∀k (hk:k<(List.ofFn g).length),((List.ofFn g)[k]).IsHomogeneous (beta k+1):=by
   intro k hk
   simpa only [List.getElem_ofFn] using hhom ⟨k,by simpa only [List.length_ofFn] using hk⟩
 have hl := (ZbT.Zba (List.ofFn g) (fun k => beta k+1)
   hdeg hreg (by simpa only [List.length_ofFn] using Zfx.ZhN n)).2
 change Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸Ideal.ofList (List.ofFn g))=
   ∏k∈Finset.range (List.ofFn g).length,(beta k+1) at hl
 rw [list_ideal g,List.length_ofFn] at hl
 exact hl
end Zfu
namespace Zir
open Matrix MvPolynomial
open scoped BigOperators
variable {R:Type*} [CommRing R]
noncomputable def oddMatrix {n:ℕ} (x:Fin n→R):Matrix (Fin n) (Fin n) R:=
 fun i j => x j^(2*i.val+1)
noncomputable def profile {n:ℕ} (c:Fin n→Fin 3) (x:Fin n→R):R:=
 ∏i,Zmi.flagFactor x i^(c i).val
lemma Zmz {n:ℕ} (x:Fin n→R):
   (oddMatrix x).det=Zmi.ZkW (R:=R) (fun _ : Fin n => (2 : Fin 3))*
     ∏i,Zmi.flagFactor x i:=by
 classical
 have hmat : (oddMatrix x).transpose=Matrix.diagonal x*Matrix.vandermonde (fun i => x i^2) := by
   ext i j
   simp only [oddMatrix,Matrix.transpose_apply,Matrix.diagonal_mul,Matrix.vandermonde_apply]
   rw [←pow_mul,pow_succ]
   ring
 have hneg (i:Fin n):
     (∏j∈Finset.Ioi i,(x j^2-x i^2))=
       (-1 : R)^(Finset.univ.filter (fun j : Fin n => i < j)).card*
         ∏j∈Finset.univ.filter (fun j:Fin n => i < j),(x i^2-x j^2):=by
   have hset:Finset.Ioi i=Finset.univ.filter (fun j:Fin n => i < j):=by ext j;simp
   rw [hset]
   have he (j:Fin n):x j^2-x i^2=-(x i^2-x j^2):=by ring
   simp only [he,Finset.prod_neg]
 rw [←Matrix.det_transpose (oddMatrix x),hmat,Matrix.det_mul,Matrix.det_diagonal,
   Matrix.det_vandermonde]
 simp only [hneg]
 have hsign : Zmi.ZkW (R:=R) (fun _ : Fin n => (2 : Fin 3))=
     ∏i:Fin n,(-1:R)^(Finset.univ.filter (fun j:Fin n => i < j)).card:=by
   simp [Zmi.ZkW]
 rw [hsign,Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
 simp only [Zmi.flagFactor,Finset.prod_mul_distrib]
 ring
lemma flag_balance {n:ℕ} (c:Fin n→Fin 3) (x:Fin n→R):
   Zmi.flagProduct c x 2*(∏i,Zmi.flagFactor x i)=
     Zmi.flagProduct c x 0*profile c x:=by
 classical
 simp only [Zmi.flagProduct,Finset.prod_filter,profile,←Finset.prod_mul_distrib]
 apply Finset.prod_congr rfl
 intro i hi
 have hc:=(c i).isLt
 by_cases h0:c i=0
 · simp [h0,show (0:Fin 3)≠2 by decide]
 · by_cases h2:c i=2
   · simp [h2,show (2:Fin 3)≠0 by decide,pow_two]
   · have h1:c i=1:=by
       apply Fin.ext
       have h0':(c i).val≠0:=fun h => h0 (Fin.ext h)
       have h2':(c i).val≠2:=fun h => h2 (Fin.ext h)
       omega
     simp [h1,show (1:Fin 3)≠0 by decide,show (1:Fin 3)≠2 by decide]
end Zir
namespace Zct
open Matrix MvPolynomial ZdK
open scoped BigOperators
variable {K F:Type*} [Field K] [CharZero K] [Field F]
lemma Zay {n:ℕ} (hn:0 < n)
   (f:MvPolynomial (Fin n) K→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hA:∀i a,f (A i a)=f (ZhK (K:=K) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (hV:V*A=ZhK (K:=K) c•Zhi (K:=K) n):
   V.det=C (Zmi.ZkW (R:=K) c*
     Zmi.ZkW (R:=K) (fun _ : Fin n => (2 : Fin 3)))*
       Zir.profile c (fun j => (X j:MvPolynomial (Fin n) K)):=by
 classical
 let D:=ZhK (K:=K) c
 let Q:=∏r∈ZmI c,Zmb (K:=K) r
 let W:=∏i,Zmi.flagFactor (fun j => (X j:MvPolynomial (Fin n) K)) i
 let Fc:=Zir.profile c (fun j => (X j:MvPolynomial (Fin n) K))
 let ec:MvPolynomial (Fin n) K:=C (Zmi.ZkW (R:=K) c)
 let e0:MvPolynomial (Fin n) K:=C (Zmi.ZkW (R:=K) (fun _:Fin n => (2:Fin 3)))
 have hec:ec^2=1:=by
   dsimp [ec]
   rw [←map_pow,Zmi.Zig,map_one]
 have hm:(Zhi (K:=K) n).det=e0*W:=by
   change (Zir.oddMatrix (fun j => (X j:MvPolynomial (Fin n) K))).det=e0*W
   rw [Zir.Zmz]
   have he:=Zmi.Zhb (C:K→+*MvPolynomial (Fin n) K)
     (fun _:Fin n => (2:Fin 3))
   exact congrArg (fun e:MvPolynomial (Fin n) K => e*W) he.symm
 have hb:D*W=Q*Fc:=by
   dsimp [D,Q,W,Fc]
   rw [Zde,Zdy]
   exact Zir.flag_balance c _
 have ha:A.det=ec*D^(n-1)*Q:=ZbV hn f hinj c A hA
 rw [map_mul]
 change V.det=ec*e0*Fc
 apply ZcQ.ZdZ A (Zhi (K:=K) n) V D (ec*e0*Fc)
   (ZbB f hinj c A hA) hV
 rw [Fintype.card_fin,ha,hm]
 have hpow:D^n=D^(n-1)*D:=by
   simpa only [Nat.sub_add_cancel (by omega:1≤n)] using pow_succ D (n-1)
 calc
   D^n*(e0*W)=D^(n-1)*e0*(D*W):=by rw [hpow];ring
   _=D^(n-1)*e0*(Q*Fc):=by rw [hb]
   _=(ec*ec)*(D^(n-1)*e0*Q*Fc):=by rw [←pow_two,hec];ring
   _=ec*D^(n-1)*Q*(ec*e0*Fc):=by ring
end Zct
open scoped BigOperators
namespace Zkn
open MvPolynomial Matrix
open scoped BigOperators
variable {K ι:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
lemma Zhr (p:MvPolynomial ι K) (D:ℕ) (hD:p.totalDegree≤D):
   (∑k∈Finset.range (D+1),homogeneousComponent k p)=p:=by
 have hsub:Finset.range (p.totalDegree+1)⊆Finset.range (D+1):=
   Finset.range_mono (Nat.succ_le_succ hD)
 have h:=Finset.sum_subset hsub (fun k hk hkn =>
   homogeneousComponent_eq_zero k p (by
     have hlow:p.totalDegree+1≤k:=Nat.le_of_not_gt (fun he => hkn (Finset.mem_range.mpr he))
     omega))
 exact h.symm.trans (sum_homogeneousComponent p)
lemma Zee (I:Ideal (MvPolynomial ι K))
   (M:Matrix ι ι (MvPolynomial ι K)) (r:ι)
   (hI:∀k,k≠r→(M*ᵥ (fun i => X i)) k∈I)
   (d:ι→MvPolynomial ι K) (hz:∑i,X i*d i=0):rowForm M r d∈I:=by
 classical
 let D:=Finset.univ.sup (fun i:ι => (d i).totalDegree)
 have hd : d=∑k∈Finset.range (D+1),(fun i => homogeneousComponent k (d i)) := by
   funext i
   symm
   simp only [Finset.sum_apply]
   apply Zhr
   exact Finset.le_sup (f:=fun j:ι => (d j).totalDegree) (Finset.mem_univ i)
 rw [hd,map_sum]
 apply I.sum_mem
 intro k hk
 apply ZbG I M r hI (fun i => homogeneousComponent k (d i)) k
   (fun i => homogeneousComponent_isHomogeneous k (d i))
 have h:=congrArg (homogeneousComponent (1+k)) hz
 have hc (i:ι):homogeneousComponent (1+k) (X i*d i)=X i*homogeneousComponent k (d i):=
   ZbT.ZiE (MvPolynomial.isHomogeneous_X K i) (d i) k
 simpa only [map_sum,hc,map_zero] using h
lemma ZG (I:Ideal (MvPolynomial ι K))
   (M:Matrix ι ι (MvPolynomial ι K)) (r:ι)
   (hI:∀k,k≠r→(M*ᵥ (fun i => X i)) k∈I)
   (d:ι→MvPolynomial ι K) (hz:∑i,X i*d i=0):
   (M.updateRow r (M r+d)).det-M.det∈I:=by
 rw [Matrix.det_updateRow_add,Matrix.updateRow_eq_self,add_sub_cancel_left]
 exact Zee I M r hI d hz
lemma Zw (I:Ideal (MvPolynomial ι K))
   (A B:Matrix ι ι (MvPolynomial ι K))
   (hcon:∀i,(A*ᵥ (fun j => X j)) i=(B*ᵥ (fun j => X j)) i)
   (hI:∀i,(B*ᵥ (fun j => X j)) i∈I):A.det-B.det∈I:=by
 classical
 let C (S:Finset ι):Matrix ι ι (MvPolynomial ι K):=fun i => if i∈S then A i else B i
 have hC (S:Finset ι) (i:ι):
     (C S*ᵥ (fun j => X j)) i=(B*ᵥ (fun j => X j)) i:=by
   by_cases hi:i∈S
   · simpa only [Matrix.mulVec,C,if_pos hi] using hcon i
   · simp only [Matrix.mulVec,C,if_neg hi]
 have h:∀S:Finset ι,(C S).det-B.det∈I:=by
   intro S
   induction S using Finset.induction_on with
   | empty => simpa [C] using I.zero_mem
   | @insert r S hr ih =>
     have hz:(∑j,X j*(A r-B r) j)=0:=by
       have hc:=hcon r
       change (∑j,A r j*X j)=(∑j,B r j*X j) at hc
       simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
       simpa only [mul_comm] using sub_eq_zero.mpr hc
     have hup:(C S).updateRow r ((C S) r+(A r-B r))=C (insert r S):=by
       funext i j
       rw [Matrix.updateRow_apply]
       by_cases hi:i=r
       · subst i
         simp only [if_pos rfl,C,if_neg hr,Finset.mem_insert_self,if_true,
           Pi.add_apply,Pi.sub_apply]
         ring
       · simp only [if_neg hi,C,Finset.mem_insert,hi,false_or,if_false]
     have hstep:=ZG I (C S) r
       (fun k hk => by rw [hC];exact hI k) (A r-B r) hz
     rw [hup] at hstep
     convert I.add_mem hstep ih using 1 <;> ring
 simpa only [C,Finset.mem_univ,if_true] using h Finset.univ
end Zkn
namespace Zez
open Finset Colex
open scoped BigOperators
variable {K B E ι:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup E] [Module B E] [Module K E] [IsScalarTower K B E]
 [LinearOrder ι] [DecidableEq ι]
noncomputable def Supported (b:Module.Basis (Finset ι) B E) (S:Finset ι)
   (F:Module.Dual K E):Prop:=
 ∀W:Finset ι,toColex S<toColex W→∀p:B,F (p•b W)=0
lemma Ziw (b:Module.Basis (Finset ι) B E)
   (D:ι→E→ₗ[K] E) (w:ι→ι→Finset ι→B)
   (hD:∀k W p,D k (p•b W)=∑j∈W,(w k j W*p)•b (W.erase j))
   (hw:∀k j W,k<j→w k j W=0)
   (F:Module.Dual K E) (S:Finset ι) (k:ι)
   (hF:Supported b S F) (hS:∀a∈S,a<k):
   Supported b (insert k S) (F.comp (D k)):=by
 intro W hW p
 change F (D k (p•b W))=0
 rw [hD,map_sum]
 apply Finset.sum_eq_zero
 intro j hj
 by_cases hjk:j≤k
 · exact hF (W.erase j)
     (Znb.ZaA S W k j hS hjk hj hW) _
 · rw [hw k j W (lt_of_not_ge hjk),zero_mul,zero_smul,map_zero]
lemma Zjq (b:Module.Basis (Finset ι) B E)
   (D:ι→E→ₗ[K] E) (w:ι→ι→Finset ι→B)
   (hD:∀k W p,D k (p•b W)=∑j∈W,(w k j W*p)•b (W.erase j))
   (hw:∀k j W,k<j→w k j W=0)
   (F:Module.Dual K E) (S:Finset ι) (k:ι)
   (hF:Supported b S F) (hS:∀a∈S,a<k) (p:B):
   (F.comp (D k)) (p•b (insert k S))=F ((w k k (insert k S)*p)•b S):=by
 have hkS:k∉S:=fun h => (lt_irrefl k) (hS k h)
 change F (D k (p•b (insert k S)))=_
 rw [hD,map_sum,Finset.sum_eq_single k]
 · simp only [Finset.erase_insert hkS]
 · intro j hj hne
   by_cases hjk:j≤k
   · have hjlt:j<k:=lt_of_le_of_ne hjk hne
     exact hF ((insert k S).erase j)
       (Znb.Zdg S k j hS hjlt) _
   · rw [hw k j (insert k S) (lt_of_not_ge hjk),zero_mul,zero_smul,map_zero]
 · simp only [Finset.mem_insert_self,not_true_eq_false,false_implies]
lemma ZgG (I:Submodule B E) (D:E→ₗ[K] E)
   (hD:∀z∈I,D z∈I) (F:Module.Dual K E) (hF:∀z∈I,F z=0):
   ∀z∈I,(F.comp D) z=0:=by
 intro z hz
 exact hF (D z) (hD z hz)
end Zez
namespace Zez
open Finset Colex
open scoped BigOperators
variable {K B E ι:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup E] [Module B E] [Module K E] [IsScalarTower K B E]
 [LinearOrder ι] [DecidableEq ι]
lemma ZiK (b:Module.Basis (Finset ι) B E) (I:Submodule B E)
   (D:ι→E→ₗ[K] E) (w:ι→ι→Finset ι→B) (f:ι→B)
   (delta:ι→Finset ι→Bˣ)
   (hD:∀k W p,D k (p•b W)=∑j∈W,(w k j W*p)•b (W.erase j))
   (hw:∀k j W,k<j→w k j W=0)
   (hdiag:∀k W,w k k W=(delta k W:B)*f k)
   (hstable:∀k z,z∈I→D k z∈I)
   (seed:Module.Dual K E) (lam:Module.Dual K B)
   (hseedI:∀z∈I,seed z=0) (hseedS:Supported b ∅ seed)
   (hseedD:∀p,seed (p•b ∅)=lam p) (S:Finset ι):
   ∃(F:Module.Dual K E) (u:Bˣ),
     (∀z∈I,F z=0)∧Supported b S F∧
     ∀p,F (p•b S)=lam ((u:B)*(∏k∈S,f k)*p):=by
 classical
 induction S using Finset.induction_on_max with
 | empty =>
   refine ⟨seed,1,hseedI,hseedS,?_⟩
   simpa only [Finset.prod_empty,Units.val_one,one_mul] using hseedD
 | insert k S hS ih =>
   obtain ⟨F,u,hFI,hFS,hFD⟩:=ih
   have hkS:k∉S:=fun h => (lt_irrefl k) (hS k h)
   refine ⟨F.comp (D k),u*delta k (insert k S),
     ZgG I (D k) (hstable k) F hFI,
     Ziw b D w hD hw F S k hFS hS,?_⟩
   intro p
   rw [Zjq b D w hD hw F S k hFS hS p,hFD,hdiag]
   congr 1
   simp only [Finset.prod_insert hkS,Units.val_mul]
   ring
end Zez
namespace Zez
open Finset Colex
variable {K B E ι:Type*} [Field K] [CommRing B] [Algebra K B]
 [Ring E] [Algebra B E] [Module K E] [IsScalarTower K B E]
 [LinearOrder ι] [DecidableEq ι]
lemma Zle (b:Module.Basis (Finset ι) B E) (S:Finset ι)
   (F:Module.Dual K E) (hF:Supported b S F):
   ∀z∈ZcX.higher b S,∀q:B,F (q•z)=0:=by
 intro z hz
 induction hz using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨W,hW,rfl⟩:=hx
   exact hF W hW
 | zero => intro q;rw [smul_zero,map_zero]
 | add x y hx hy ihx ihy =>
   intro q
   rw [smul_add,map_add,ihx,ihy,add_zero]
 | smul r x hx ih =>
   intro q
   rw [smul_smul]
   exact ih (q*r)
lemma ZgZ (b:Module.Basis (Finset ι) B E) (I:Submodule B E)
   (S:Finset ι) (F:Module.Dual K E) (lam:Module.Dual K B) (g:B)
   (hFI:∀z∈I,F z=0) (hFS:Supported b S F)
   (hFD:∀p,F (p•b S)=lam (g*p)) (p:B)
   (hp:p∈ZcX.leadingIdeal I b S):
   ∀q:B,lam ((g*p)*q)=0:=by
 intro q
 have hpe:p•b S∈I⊔ZcX.higher b S:=hp
 obtain ⟨a,ha,h,hh,he⟩:=Submodule.mem_sup.mp hpe
 have hz:F (q•(p•b S))=0:=by
   rw [←he,smul_add,map_add,hFI _ (I.smul_mem q ha),Zle b S F hFS h hh q,add_zero]
 rw [smul_smul,hFD] at hz
 convert hz using 1 <;> congr 1 <;> ring
end Zez
namespace ZhA
variable {K R:Type*} [Field K] [CommRing R] [Algebra K R]
lemma ZhR (eps:R→ₐ[K] K) (I J:Ideal R) (f d:R)
   (hirr:∀L M:Ideal R,L⊓M=J→L=J∨M=J)
   (hann:∀a∈J,f*a∈I)
   (hsocle:∀a∈RingHom.ker eps.toRingHom,a*d∈J)
   (hfd:f*d∉I):ZcU.multColon I f=J:=by
 classical
 let L:=ZcU.multColon I f
 have hJL:J≤L:=fun a ha => hann a ha
 have hdL:d∉L:=hfd
 have hinter:L⊓(J⊔Ideal.span {d})=J:=by
   apply le_antisymm
   · rintro x ⟨hxL,hxM⟩
     obtain ⟨j,hj,z,hz,rfl⟩:=Submodule.mem_sup.mp hxM
     obtain ⟨a,rfl⟩:=Ideal.mem_span_singleton'.mp hz
     have hadL:a*d∈L:=(L.add_mem_iff_right (hJL hj)).mp hxL
     by_cases ha:eps a=0
     · exact J.add_mem hj (hsocle a ha)
     · have hres:a-algebraMap K R (eps a)∈RingHom.ker eps.toRingHom:=by
         change eps (a-algebraMap K R (eps a))=0
         simp only [map_sub,AlgHom.commutes,Algebra.algebraMap_self,RingHom.id_apply,sub_self]
       have hlow:(a-algebraMap K R (eps a))*d∈L:=hJL (hsocle _ hres)
       have hcd:algebraMap K R (eps a)*d∈L:=by
         convert L.sub_mem hadL hlow using 1 <;> ring
       have hu:IsUnit (algebraMap K R (eps a)):=
         (isUnit_iff_ne_zero.mpr ha).map (algebraMap K R)
       exact False.elim (hdL ((L.unit_mul_mem_iff_mem hu).mp hcd))
   · exact le_inf hJL le_sup_left
 rcases hirr L (J⊔Ideal.span {d}) hinter with hL|hM
 · exact hL
 · have hdJ:d∈J:=hM ▸
     (Submodule.mem_sup_right (Ideal.mem_span_singleton_self d):d∈J⊔Ideal.span {d})
   exact False.elim (hfd (hann d hdJ))
end ZhA
namespace ZbT
open MvPolynomial
variable {K ι:Type*} [Field K] [Fintype ι]
end ZbT
namespace Zhz
universe u v
variable {R:Type u} [CommRing R]
variable {M:Type v} [AddCommGroup M] [Module R M]
theorem contract_mul (Q:QuadraticForm R M) (d:Module.Dual R M)
   (a b:CliffordAlgebra Q):
   CliffordAlgebra.contractLeft d (a*b)=
     CliffordAlgebra.contractLeft d a*b+
       CliffordAlgebra.involute a*CliffordAlgebra.contractLeft d b:=by
 induction a using CliffordAlgebra.left_induction with
 | algebraMap r =>
   simp only [CliffordAlgebra.contractLeft_algebraMap_mul,
     CliffordAlgebra.contractLeft_algebraMap,AlgHom.commutes,zero_mul,zero_add]
 | add a a' ha ha' =>
   simp only [add_mul,map_add,ha,ha',mul_add]
   abel
 | ι_mul v a ha =>
   rw [mul_assoc,CliffordAlgebra.contractLeft_ι_mul,ha,
     CliffordAlgebra.contractLeft_ι_mul,map_mul,CliffordAlgebra.involute_ι]
   simp only [smul_mul_assoc,mul_add,sub_mul,neg_mul,mul_assoc]
   noncomm_ring
theorem contract_map (f:M→ₗ[R] M) (d:Module.Dual R M)
   (w:ExteriorAlgebra R M):
   CliffordAlgebra.contractLeft d (ExteriorAlgebra.map f w)=
     ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (d.comp f) w):=by
 induction w using CliffordAlgebra.left_induction with
 | algebraMap r =>
   simp only [AlgHom.commutes,CliffordAlgebra.contractLeft_algebraMap,map_zero]
 | add a b ha hb =>
   simp only [map_add,ha,hb]
 | ι_mul v w hw =>
   rw [map_mul,ExteriorAlgebra.map_apply_ι,CliffordAlgebra.contractLeft_ι_mul,
     CliffordAlgebra.contractLeft_ι_mul,map_sub,map_smul,map_mul,
     ExteriorAlgebra.map_apply_ι,hw]
   rfl
theorem map_involute (f:M→ₗ[R] M) (w:ExteriorAlgebra R M):
   ExteriorAlgebra.map f (CliffordAlgebra.involute w)=
     CliffordAlgebra.involute (ExteriorAlgebra.map f w):=by
 induction w using CliffordAlgebra.left_induction with
 | algebraMap r => simp only [AlgHom.commutes]
 | add a b ha hb => simp only [map_add,ha,hb]
 | ι_mul v w hw =>
   simp only [map_mul,CliffordAlgebra.involute_ι,map_neg,
     ExteriorAlgebra.map_apply_ι,hw]
end Zhz
namespace Zjo
open scoped TensorProduct
universe u v w
variable {R:Type u} [CommRing R]
variable {B:Type v} [CommRing B] [Algebra R B]
variable {M:Type w} [AddCommGroup M] [Module R M]
noncomputable def parity:B ⊗[R] ExteriorAlgebra R M→ₐ[R] B ⊗[R] ExteriorAlgebra R M:=
 D5a.map (AlgHom.id R B) CliffordAlgebra.involute
noncomputable def weighted (b:B) (d:Module.Dual R M):
   B ⊗[R] ExteriorAlgebra R M→ₗ[R] B ⊗[R] ExteriorAlgebra R M:=
 TensorProduct.map (LinearMap.mulLeft R b) (CliffordAlgebra.contractLeft d)
@[simp] theorem weighted_tmul (b p:B) (d:Module.Dual R M) (a:ExteriorAlgebra R M):
 weighted b d (p ⊗ₜ[R] a)=(b*p) ⊗ₜ[R] CliffordAlgebra.contractLeft d a:=rfl
@[simp] theorem parity_tmul (p:B) (a:ExteriorAlgebra R M):
 parity (p ⊗ₜ[R] a)=p ⊗ₜ[R] CliffordAlgebra.involute a:=rfl
theorem weighted_mul (b:B) (d:Module.Dual R M)
   (a a':B ⊗[R] ExteriorAlgebra R M):
   weighted b d (a*a')=weighted b d a*a' +parity a*weighted b d a':=by
 induction a using TensorProduct.induction_on with
 | zero => simp
 | add a a' ha ha' =>
   simp only [add_mul,map_add,ha,ha',mul_add]
   abel
 | tmul p w =>
   induction a' using TensorProduct.induction_on with
   | zero => simp
   | add a a' ha ha' =>
     simp only [mul_add,map_add,ha,ha',add_mul]
     abel
   | tmul q v =>
     simp only [D5a.tmul_mul_tmul,weighted_tmul,parity_tmul,
       Zhz.contract_mul,TensorProduct.tmul_add]
     congr 1
     · congr 1; ring
     · congr 1; ring
end Zjo
namespace Zjo
open scoped TensorProduct BigOperators
universe u v w
variable {R:Type u} [CommRing R]
variable {B:Type v} [CommRing B] [Algebra R B]
variable {M:Type w} [AddCommGroup M] [Module R M]
noncomputable def action (phi:B→ₐ[R] B) (f:M→ₗ[R] M):
   B ⊗[R] ExteriorAlgebra R M→ₐ[R] B ⊗[R] ExteriorAlgebra R M:=
 D5a.map phi (ExteriorAlgebra.map f)
theorem Zhx (phi:B→ₐ[R] B) (f:M→ₗ[R] M)
   (b b':B) (d d':Module.Dual R M) (r:R)
   (hb:phi b=r•b') (hd:d'.comp f=r•d)
   (z:B ⊗[R] ExteriorAlgebra R M):
   weighted b' d' (action phi f z)=action phi f (weighted b d z):=by
 induction z using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp only [map_add,ha,hb]
 | tmul p a =>
   simp only [action,D5a.map_tmul,weighted_tmul,
     Zhz.contract_map,hd,map_smul,LinearMap.smul_apply,
     map_mul,hb]
   rw [smul_mul_assoc]
   exact (TensorProduct.smul_tmul r (b'*phi p)
     (ExteriorAlgebra.map f (CliffordAlgebra.contractLeft d a))).symm
theorem ZiY (phi:B→ₐ[R] B) (f:M→ₗ[R] M)
   (z:B ⊗[R] ExteriorAlgebra R M):
   action phi f (parity z)=parity (action phi f z):=by
 induction z using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp only [map_add,ha,hb]
 | tmul p a =>
   simp only [parity_tmul,action,D5a.map_tmul,
     Zhz.map_involute]
noncomputable def augmentation (p0:B→ₐ[R] R):B ⊗[R] ExteriorAlgebra R M→ₐ[R] R:=
 D5a.lift p0 ExteriorAlgebra.algebraMapInv
   (fun p a => mul_comm (p0 p) (ExteriorAlgebra.algebraMapInv a))
@[simp] theorem augmentation_tmul (p0:B→ₐ[R] R) (p:B) (a:ExteriorAlgebra R M):
 augmentation p0 (p ⊗ₜ[R] a)=p0 p*ExteriorAlgebra.algebraMapInv a:=rfl
@[simp] theorem exterior_augmentation_vector (v:M):
   (ExteriorAlgebra.algebraMapInv:ExteriorAlgebra R M→ₐ[R] R)
     (ExteriorAlgebra.ι R v)=0:=by
 simp [ExteriorAlgebra.algebraMapInv]
theorem ZaX (a:ExteriorAlgebra R M):
   ExteriorAlgebra.algebraMapInv (CliffordAlgebra.involute a)=
     (ExteriorAlgebra.algebraMapInv a:R):=by
 induction a using CliffordAlgebra.left_induction with
 | algebraMap r => simp only [AlgHom.commutes]
 | add a b ha hb => simp only [map_add,ha,hb]
 | ι_mul a v ha =>
   simp only [map_mul,CliffordAlgebra.involute_ι,map_neg,
     exterior_augmentation_vector,neg_zero,zero_mul]
theorem ZgI (p0:B→ₐ[R] R)
   (z:B ⊗[R] ExteriorAlgebra R M):
   augmentation p0 (parity z)=augmentation p0 z:=by
 induction z using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp only [map_add,ha,hb]
 | tmul p a =>
   simp only [parity_tmul,augmentation_tmul,
     ZaX]
theorem ZeB (p0:B→ₐ[R] R) (b:B) (hb:p0 b=0)
   (d:Module.Dual R M) (z:B ⊗[R] ExteriorAlgebra R M):
   augmentation p0 (weighted b d z)=0:=by
 induction z using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp only [map_add,ha,hb,add_zero]
 | tmul p a =>
   simp only [weighted_tmul,augmentation_tmul,
     map_mul,hb,zero_mul]
end Zjo
namespace Zkp
universe u v w z
variable {R:Type u} [CommRing R]
variable {A:Type v} [Ring A] [Algebra R A]
variable {G:Type w} {H:Type z}
def relations (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A):Submodule R A:=
 Submodule.span R {x | ∃a b f:A,
   aug f=0∧(∀g h,act g h f=f)∧x=a*f*b}
theorem Zmn (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A)
   (a b f:A) (hf:aug f=0) (hi:∀g h,act g h f=f):
   a*f*b∈relations aug act:=
 Submodule.subset_span ⟨a,b,f,hf,hi,rfl⟩
theorem stable (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A)
   (parity:A→ₐ[R] A) (D:A→ₗ[R] A)
   (leibniz:∀a b,D (a*b)=D a*b+parity a*D b)
   (aug_parity:∀f,aug (parity f)=aug f)
   (aug_D:∀f,aug (D f)=0)
   (parity_equivariant:∀g h f,act g h (parity f)=parity (act g h f))
   (D_equivariant:∀g h f,act g h (D f)=D (act g h f)):
   ∀f∈relations aug act,D f∈relations aug act:=by
 have hle:relations aug act≤(relations aug act).comap D:=by
   apply Submodule.span_le.mpr
   intro f hf
   rcases hf with ⟨a,b,q,hq,hi,rfl⟩
   change D (a*q*b)∈relations aug act
   have hDq:∀g h,act g h (D q)=D q:=by
     intro g h
     rw [D_equivariant,hi]
   have hPq:∀g h,act g h (parity q)=parity q:=by
     intro g h
     rw [parity_equivariant,hi]
   have h1:D a*q*b∈relations aug act:=
     Zmn aug act (D a) b q hq hi
   have h2:parity a*D q*b∈relations aug act:=
     Zmn aug act (parity a) b (D q) (aug_D q) hDq
   have h3:parity a*parity q*D b∈relations aug act:=
     Zmn aug act (parity a) (D b) (parity q)
       ((aug_parity q).trans hq) hPq
   rw [leibniz,leibniz,map_mul,add_mul]
   exact (relations aug act).add_mem ((relations aug act).add_mem h1 h2) h3
 intro f hf
 exact hle hf
end Zkp
namespace Zko
open scoped TensorProduct BigOperators
universe u
variable {R:Type u} [CommRing R]
abbrev B (n:ℕ):=MvPolynomial (Fin n) R
abbrev V (n:ℕ):=Fin n × Fin 2→R
abbrev A (n:ℕ):=B (R:=R) n ⊗[R] ExteriorAlgebra R (V (R:=R) n)
noncomputable def sign (b:Bool):R:=if b then-1 else 1
noncomputable def boson {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool):
   B (R:=R) n→ₐ[R] B (R:=R) n:=
 MvPolynomial.aeval (fun i => MvPolynomial.C (sign (R:=R) (s i))*MvPolynomial.X (sigma i))
noncomputable def fermion {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool):
   V (R:=R) n→ₗ[R] V (R:=R) n:=
 LinearMap.pi fun j:Fin n × Fin 2 =>
   sign (R:=R) (s (sigma.symm j.1))•LinearMap.proj (sigma.symm j.1,j.2)
noncomputable def signedAction {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool):
   A (R:=R) n→ₐ[R] A (R:=R) n:=
 Zjo.action (boson (R:=R) sigma s) (fermion (R:=R) sigma s)
noncomputable def constantTerm (n:ℕ):A (R:=R) n→ₐ[R] R:=
 Zjo.augmentation (MvPolynomial.aeval (fun _:Fin n => (0:R)))
noncomputable def relations (n:ℕ):Submodule R (A (R:=R) n):=
 Zkp.relations (constantTerm (R:=R) n) (fun sigma s => signedAction (R:=R) sigma s)
noncomputable def odd (n:ℕ) (t:Fin 2):A (R:=R) n→ₗ[R] A (R:=R) n:=
 ∑i:Fin n,Zjo.weighted (MvPolynomial.X i:B (R:=R) n)
   (LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R)
lemma ZcH {n:ℕ} (sigma:Equiv.Perm (Fin n))
   (s:Fin n→Bool) (i:Fin n) (t:Fin 2):
   (LinearMap.proj (sigma i,t):V (R:=R) n→ₗ[R] R).comp (fermion (R:=R) sigma s)=
     sign (R:=R) (s i)•(LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R):=by
 refine LinearMap.ext (fun v => ?_)
 change sign (R:=R) (s (sigma.symm (sigma i)))*v (sigma.symm (sigma i),t)=
   sign (R:=R) (s i)*v (i,t)
 rw [sigma.symm_apply_apply]
lemma boson_X {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool) (i:Fin n):
   boson (R:=R) sigma s (MvPolynomial.X i)=sign (R:=R) (s i)•MvPolynomial.X (sigma i):=by
 simp [boson,Algebra.smul_def]
lemma ZkV {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool)
   (t:Fin 2) (z:A (R:=R) n):
   odd (R:=R) n t (signedAction (R:=R) sigma s z)=signedAction (R:=R) sigma s (odd (R:=R) n t z):=by
 let F (i:Fin n):=Zjo.weighted (MvPolynomial.X i:B (R:=R) n)
   (LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R) (signedAction (R:=R) sigma s z)
 calc
   odd (R:=R) n t (signedAction (R:=R) sigma s z)=∑i,F (sigma i):=by
     simpa only [odd,LinearMap.sum_apply] using (Equiv.sum_comp sigma F).symm
   _=∑i:Fin n,signedAction (R:=R) sigma s
       (Zjo.weighted (MvPolynomial.X i:B (R:=R) n)
         (LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R) z):=by
     apply Finset.sum_congr rfl
     intro i hi
     exact Zjo.Zhx (boson (R:=R) sigma s) (fermion (R:=R) sigma s)
       (MvPolynomial.X i:B (R:=R) n) (MvPolynomial.X (sigma i)) _ _ (sign (R:=R) (s i))
       (boson_X sigma s i) (ZcH (R:=R) sigma s i t) z
   _=signedAction (R:=R) sigma s (odd (R:=R) n t z):=by simp only [odd,LinearMap.sum_apply,map_sum]
lemma odd_mul (n:ℕ) (t:Fin 2) (a b:A (R:=R) n):
   odd (R:=R) n t (a*b)=odd (R:=R) n t a*b+Zjo.parity a*odd (R:=R) n t b:=by
 simp only [odd,LinearMap.sum_apply,Zjo.weighted_mul,
   Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
lemma constant_odd (n:ℕ) (t:Fin 2) (z:A (R:=R) n):
   constantTerm (R:=R) n (odd (R:=R) n t z)=0:=by
 simp only [odd,LinearMap.sum_apply,map_sum]
 apply Finset.sum_eq_zero
 intro i hi
 apply Zjo.ZeB
 simp
lemma Zdu (n:ℕ) (t:Fin 2):
   ∀z∈relations (R:=R) n,odd (R:=R) n t z∈relations (R:=R) n:=by
 apply Zkp.stable (constantTerm (R:=R) n) (fun sigma s => signedAction (R:=R) sigma s)
   Zjo.parity (odd (R:=R) n t)
 · exact odd_mul n t
 · exact Zjo.ZgI _
 · exact constant_odd (R:=R) n t
 · intro sigma s z
   exact Zjo.ZiY (boson (R:=R) sigma s) (fermion (R:=R) sigma s) z
 · intro sigma s z
   exact (ZkV sigma s t z).symm
end Zko
namespace Zis
open scoped BigOperators
variable {R:Type*} [CommRing R]
theorem add_pow (a b:R) (ha:a^2=0) (k:ℕ):
   (a+b)^(k+1)=b^(k+1)+(k+1:R)*a*b^k:=by
 induction k with
 | zero => simp [add_comm]
 | succ k ih =>
   calc
     (a+b)^(k+1+1)=(b^(k+1)+(k+1:R)*a*b^k)*(a+b):=by
       rw [pow_succ,ih]
     _=b^(k+1+1)+(k+1+1:R)*a*b^(k+1)+(k+1:R)*a^2*b^k:=by
       push_cast
       ring
     _=_:=by rw [ha]; simp
theorem powers {ι:Type*} (s:Finset ι) (d:ι→R)
   (hd:∀i∈s,d i^2=0):
   (∑i∈s,d i)^s.card=(s.card.factorial:R)*∏i∈s,d i∧
   (∑i∈s,d i)^(s.card+1)=0:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | @insert a s ha ih =>
   obtain ⟨htop,hzero⟩:=ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
   have hda:=hd a (Finset.mem_insert_self a s)
   rw [Finset.card_insert_of_notMem ha,Finset.sum_insert ha,Finset.prod_insert ha]
   constructor
   · rw [add_pow _ _ hda,hzero,htop,zero_add,Nat.factorial_succ,Nat.cast_mul]
     push_cast
     ring
   · rw [add_pow _ _ hda]
     have hzero2:(∑i∈s,d i)^(s.card+1+1)=0:=by rw [pow_succ,hzero,zero_mul]
     rw [hzero2,hzero,mul_zero,add_zero]
end Zis
namespace Zis
open scoped BigOperators
open Polynomial
variable {R:Type*} [CommRing R]
variable {ι:Type*}
noncomputable def generating (s:Finset ι) (d:ι→R):R[X]:=
 ∏i∈s,(1+C (d i)*X)
lemma ZkM (s:Finset ι) (d:ι→R):
   (generating s d).coeff 0=1:=by
 classical
 simp [generating,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_prod]
lemma ZeN (s:Finset ι) (d:ι→R)
   (hd:∀i∈s,d i^2=0):
   (generating s d).derivative=C (∑i∈s,d i)*generating s d:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [generating]
 | @insert a s ha ih =>
   have hds:∀i∈s,d i^2=0:=fun i hi => hd i (Finset.mem_insert_of_mem hi)
   have hda:(C (d a):R[X])^2=0:=by
     rw [← map_pow,hd a (Finset.mem_insert_self a s),map_zero]
   have hgen:generating (insert a s) d=(1+C (d a)*X)*generating s d:=by
     simp only [generating,Finset.prod_insert ha]
   rw [hgen,derivative_mul]
   rw [show (1+C (d a)*X:R[X]).derivative=C (d a) by simp]
   rw [ih hds,Finset.sum_insert ha,map_add]
   calc
     C (d a)*generating s d+(1+C (d a)*X)*(C (∑i∈s,d i)*generating s d)=
         (C (d a)+C (∑i∈s,d i))*((1+C (d a)*X)*generating s d)
           -C (d a)^2*X*generating s d:=by ring
     _=_:=by rw [hda]; simp
lemma ZbF (s:Finset ι) (d:ι→R)
   (hd:∀i∈s,d i^2=0) (k:ℕ):
   (∑i∈s,d i)^k=(k.factorial:R)*(generating s d).coeff k:=by
 induction k with
 | zero => simp [ZkM]
 | succ k ih =>
   have hc:=congrArg (fun p:R[X] => p.coeff k) (ZeN s d hd)
   simp only [coeff_derivative,coeff_C_mul] at hc
   calc
     (∑i∈s,d i)^(k+1)=(k.factorial:R)*(generating s d).coeff k*(∑i∈s,d i):=by
       rw [pow_succ,ih]
     _=(k.factorial:R)*((generating s d).coeff k*(∑i∈s,d i)):=by ring
     _=(k.factorial:R)*((generating s d).coeff (k+1)*(k+1)):=by
       rw [mul_comm ((generating s d).coeff k),← hc]
     _=_:=by rw [Nat.factorial_succ]; push_cast; ring
end Zis
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
noncomputable def numerator (s:Finset ι) (y d:ι→R):Polynomial (D5P R):=
 ∏i∈s,(Polynomial.C (linear (y i))+Polynomial.C (D5P.C (d i))*Polynomial.X)
lemma ZeZ [DecidableEq ι] (s:Finset ι) (y d:ι→R)
   (a:ι) (ha:a∉s):
   (numerator (insert a s) y d).coeff 0=linear (y a)*(numerator s y d).coeff 0:=by
 simp only [numerator,Finset.prod_insert ha,add_mul,mul_assoc,
   Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul_zero,mul_zero,add_zero]
lemma ZeY [DecidableEq ι] (s:Finset ι) (y d:ι→R)
   (a:ι) (ha:a∉s) (k:ℕ):
   (numerator (insert a s) y d).coeff (k+1)=
     linear (y a)*(numerator s y d).coeff (k+1)+
       D5P.C (d a)*(numerator s y d).coeff k:=by
 simp only [numerator,Finset.prod_insert ha,add_mul,mul_assoc,
   Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_mul]
lemma ZjL (s:Finset ι) (y d:ι→R):
   ∀h k:ℕ,s.card<h+k→
     D5P.coeff h ((numerator s y d).coeff k)=0:=by
 classical
 induction s using Finset.induction_on with
 | empty =>
   intro h k hk
   cases k with
   | zero =>
     have hh:h≠0:=by omega
     simp [numerator,Polynomial.coeff_one,D5P.coeff_one,hh]
   | succ k => simp [numerator,Polynomial.coeff_one,Nat.succ_ne_zero]
 | @insert a s ha ih =>
   intro h k hk
   rw [Finset.card_insert_of_notMem ha] at hk
   cases k with
   | zero =>
     rw [ZeZ s y d a ha]
     cases h with
     | zero => omega
     | succ h =>
       rw [ZiP,ih (h+1) 0 (by omega),ih h 0 (by omega)]
       simp
   | succ k =>
     rw [ZeY s y d a ha,map_add,D5P.coeff_C_mul,
       ih h k (by omega),mul_zero,add_zero]
     cases h with
     | zero =>
       rw [ZiQ]
       apply ih
       omega
     | succ h =>
       rw [ZiP,ih (h+1) (k+1) (by omega),ih h (k+1) (by omega)]
       simp
end ZdJ
namespace Zjn
variable {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
lemma swap (u v:M):
   ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v=
     -(ExteriorAlgebra.ι R v*ExteriorAlgebra.ι R u):=
 eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap u v)
lemma Zgk (u v w:M):
   Commute (ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v) (ExteriorAlgebra.ι R w):=by
 change (ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v)*ExteriorAlgebra.ι R w=
   ExteriorAlgebra.ι R w*(ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v)
 rw [mul_assoc,swap v w,mul_neg,← mul_assoc,swap u w,neg_mul,neg_neg,mul_assoc]
lemma ZmB (u v:M) (a:ExteriorAlgebra R M):
   Commute (ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v) a:=by
 induction a using CliffordAlgebra.left_induction with
 | algebraMap r => exact (Algebra.commutes r _).symm
 | add a b ha hb => exact ha.add_right hb
 | ι_mul a w ha => exact (Zgk u v w).mul_right ha
lemma pair_sq_zero (u v:M):
   (ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v)^2=0:=by
 calc
   (ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v)^2=
       ((ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v)*ExteriorAlgebra.ι R u)*
         ExteriorAlgebra.ι R v:=by simp only [pow_two,mul_assoc]
   _=(ExteriorAlgebra.ι R u*(ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v))*
         ExteriorAlgebra.ι R v:=by rw [(Zgk u v u).eq]
   _=0:=by rw [← mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul,zero_mul]
noncomputable def centralPair (u v:M):Subalgebra.center R (ExteriorAlgebra R M):=
 ⟨ExteriorAlgebra.ι R u*ExteriorAlgebra.ι R v,
   Subalgebra.mem_center_iff.mpr (fun a => (ZmB u v a).eq.symm)⟩
end Zjn
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
noncomputable def denominator (s:Finset ι) (y:ι→R):D5P R:=
 ∏i∈s,linear (y i)
noncomputable def weighted (y d:ι→R) (i:ι):D5P R:=
 D5P.C (d i)*geom (y i)
lemma Zlg (y d:ι→R) (i:ι) (hd:d i^2=0):
   weighted y d i^2=0:=by
 rw [weighted,mul_pow,← map_pow,hd,map_zero,zero_mul]
lemma ZkQ (y d:ι→R) (i:ι):
   linear (y i)*weighted y d i=D5P.C (d i):=by
 calc
   linear (y i)*weighted y d i=D5P.C (d i)*(linear (y i)*geom (y i)):=by
     unfold weighted
     ring
   _=_:=by rw [linear_geom,mul_one]
lemma ZhJ (s:Finset ι) (y d:ι→R):
   Polynomial.C (denominator s y)*Zis.generating s (weighted y d)=
     numerator s y d:=by
 classical
 induction s using Finset.induction_on with
 | empty => simp [denominator,Zis.generating,numerator]
 | @insert a s ha ih =>
   have hstep:Polynomial.C (linear (y a))*
       (1+Polynomial.C (weighted y d a)*Polynomial.X)=
       Polynomial.C (linear (y a))+Polynomial.C (D5P.C (d a))*Polynomial.X:=by
     calc
       Polynomial.C (linear (y a))*(1+Polynomial.C (weighted y d a)*Polynomial.X)=
           Polynomial.C (linear (y a))+
             Polynomial.C (linear (y a)*weighted y d a)*Polynomial.X:=by
         rw [map_mul]
         ring
       _=_:=by rw [ZkQ]
   have hd:denominator (insert a s) y=linear (y a)*denominator s y:=by
     simp only [denominator,Finset.prod_insert ha]
   have hg:Zis.generating (insert a s) (weighted y d)=
       (1+Polynomial.C (weighted y d a)*Polynomial.X)*Zis.generating s (weighted y d):=by
     simp only [Zis.generating,Finset.prod_insert ha]
   rw [hd,hg,map_mul]
   calc
     Polynomial.C (linear (y a))*Polynomial.C (denominator s y)*
         ((1+Polynomial.C (weighted y d a)*Polynomial.X)*Zis.generating s (weighted y d))=
       (Polynomial.C (linear (y a))*(1+Polynomial.C (weighted y d a)*Polynomial.X))*
         (Polynomial.C (denominator s y)*Zis.generating s (weighted y d)):=by ring
     _=numerator (insert a s) y d:=by
       rw [hstep,ih]
       simp only [numerator,Finset.prod_insert ha]
lemma ZfG (s:Finset ι) (y d:ι→R)
   (hd:∀i∈s,d i^2=0) (h k:ℕ) (hh:s.card<h+k):
   D5P.coeff h (denominator s y*(∑i∈s,weighted y d i)^k)=0:=by
 have hs:∀i∈s,weighted y d i^2=0:=fun i hi => Zlg y d i (hd i hi)
 have hp:=Zis.ZbF s (weighted y d) hs k
 have hc:=congrArg (fun p:Polynomial (D5P R) => p.coeff k) (ZhJ s y d)
 simp only [Polynomial.coeff_C_mul] at hc
 calc
   D5P.coeff h (denominator s y*(∑i∈s,weighted y d i)^k)=
       D5P.coeff h ((k.factorial:D5P R)*(numerator s y d).coeff k):=by
     rw [hp,← hc]
     congr 1
     ring
   _=0:=by
     rw [← nsmul_eq_mul,map_nsmul,ZjL s y d h k hh,nsmul_zero]
end ZdJ
namespace Zkp
universe u v w z
variable {R:Type u} [CommRing R]
variable {A:Type v} [Ring A] [Algebra R A]
variable {G:Type w} {H:Type z}
lemma left_mul_mem (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A)
   (a q:A) (hq:q∈relations aug act):a*q∈relations aug act:=by
 have hle:relations aug act≤(relations aug act).comap (LinearMap.mulLeft R a):=by
   apply Submodule.span_le.mpr
   intro z hz
   rcases hz with ⟨u,v,f,hf,hi,rfl⟩
   change a*(u*f*v)∈relations aug act
   simpa only [mul_assoc] using Zmn aug act (a*u) v f hf hi
 exact hle hq
noncomputable def Zjw (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A)
   (headWord:A):Ideal (Subalgebra.center R A) where
 carrier:={c | (c:A)*headWord∈relations aug act}
 zero_mem':=by simp only [Set.mem_setOf_eq,ZeroMemClass.coe_zero,zero_mul]; exact (relations aug act).zero_mem
 add_mem':=by
   intro a b ha hb
   change ((a:A)+(b:A))*headWord∈relations aug act
   rw [add_mul]
   exact (relations aug act).add_mem ha hb
 smul_mem':=by
   intro a b hb
   change ((a:A)*(b:A))*headWord∈relations aug act
   rw [mul_assoc]
   exact left_mul_mem aug act (a:A) ((b:A)*headWord) hb
@[simp] lemma mem_coefficientIdeal (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A)
 (headWord:A) (c:Subalgebra.center R A):
 c∈Zjw aug act headWord↔(c:A)*headWord∈relations aug act:=Iff.rfl
lemma Zar (aug:A→ₐ[R] R)
   (act:G→H→A→ₐ[R] A) (headWord:A) (f:Subalgebra.center R A)
   (hf:aug (f:A)=0) (hi:∀g h,act g h (f:A)=f):
   f∈Zjw aug act headWord:=by
 simpa only [mem_coefficientIdeal,one_mul] using Zmn aug act 1 headWord (f:A) hf hi
end Zkp
namespace Zko
open scoped TensorProduct BigOperators
universe u
variable {R:Type u} [CommRing R]
noncomputable def vector {n:ℕ} (i:Fin n) (t:Fin 2):V (R:=R) n:=
 Pi.single (i,t) 1
lemma Zlt {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool)
   (i:Fin n) (t:Fin 2):
   fermion (R:=R) sigma s (vector i t)=sign (R:=R) (s i)•vector (sigma i) t:=by
 classical
 ext j
 by_cases hj:j=(sigma i,t)
 · subst j
   simp [fermion,vector]
 · have hpre:(sigma.symm j.1,j.2)≠(i,t):=by
     intro he
     apply hj
     simpa using congrArg (fun k:Fin n × Fin 2 => (sigma k.1,k.2)) he
   simp [fermion,vector,Pi.single_apply,hj,Ne.symm hj,hpre,Ne.symm hpre]
lemma sign_sq (b:Bool):sign (R:=R) b^2=1:=by
 cases b <;> simp [sign]
lemma sign_even (b:Bool) (r:ℕ):sign (R:=R) b^(2*r)=1:=by
 rw [pow_mul,sign_sq,one_pow]
lemma boson_even_X {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool)
   (i:Fin n) (r:ℕ):
   boson (R:=R) sigma s ((MvPolynomial.X i)^(2*r))=(MvPolynomial.X (sigma i))^(2*r):=by
 rw [map_pow,boson_X,smul_pow,sign_even,one_smul]
noncomputable def pair {n:ℕ} (i:Fin n):ExteriorAlgebra R (V (R:=R) n):=
 ExteriorAlgebra.ι R (vector i 0)*ExteriorAlgebra.ι R (vector i 1)
lemma fermion_pair {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool)
   (i:Fin n):ExteriorAlgebra.map (fermion (R:=R) sigma s) (pair i)=pair (sigma i):=by
 rw [pair,map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,
   Zlt,Zlt,map_smul,map_smul,smul_mul_smul_comm,← pow_two,sign_sq,one_smul]
 rfl
noncomputable def gamma (n r:ℕ):A (R:=R) n:=
 ∑i:Fin n,((MvPolynomial.X i:B (R:=R) n)^(2*r)) ⊗ₜ[R] pair (R:=R) i
lemma ZkL {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool) (r:ℕ):
   signedAction (R:=R) sigma s (gamma (R:=R) n r)=gamma (R:=R) n r:=by
 calc
   signedAction (R:=R) sigma s (gamma (R:=R) n r)=
       ∑i:Fin n,((MvPolynomial.X (sigma i):B (R:=R) n)^(2*r)) ⊗ₜ[R] pair (R:=R) (sigma i):=by
     simp only [gamma,map_sum,signedAction,Zjo.action,
       D5a.map_tmul,boson_even_X,fermion_pair]
   _=gamma (R:=R) n r:=by
     simpa only [gamma] using (Equiv.sum_comp sigma (fun i:Fin n =>
       ((MvPolynomial.X i:B (R:=R) n)^(2*r)) ⊗ₜ[R] pair (R:=R) i))
lemma Zlw (n r:ℕ):constantTerm (R:=R) n (gamma (R:=R) n r)=0:=by
 simp only [gamma,map_sum,constantTerm,Zjo.augmentation_tmul,
   pair,map_mul,Zjo.exterior_augmentation_vector,mul_zero,Finset.sum_const_zero]
lemma gamma_mem (n r:ℕ):gamma (R:=R) n r∈relations (R:=R) n:=by
 simpa only [relations,one_mul,mul_one] using Zkp.Zmn
   (constantTerm (R:=R) n) (fun sigma s => signedAction (R:=R) sigma s)
   1 1 (gamma (R:=R) n r) (Zlw n r) (fun sigma s => ZkL sigma s r)
end Zko
namespace ZdL
open Polynomial
noncomputable def step (p:Polynomial ℕ):Polynomial ℕ:=
 C 2*(1+X)*((1+X)*p.derivative+p)
noncomputable def mass:ℕ→Polynomial ℕ
 | 0 => 1
 | n+1 => step (mass n)
lemma euler (n:ℕ):
   (1+X:Polynomial ℕ)*((1+X)^n).derivative=C n*(1+X)^n:=by
 cases n with
 | zero => simp
 | succ n =>
   simp only [derivative_pow,derivative_add,derivative_one,derivative_X,zero_add]
   simp only [Nat.succ_sub_one,mul_one,pow_succ,Nat.cast_id]
   ring
lemma closed (n:ℕ):mass n=C (2^n*n.factorial)*(1+X)^n:=by
 induction n with
 | zero => simp [mass]
 | succ n ih =>
   let a:=2^n*n.factorial
   have hd:(1+X:Polynomial ℕ)*(C a*(1+X)^n).derivative=
       C a*C n*(1+X)^n:=by
     simp only [derivative_mul,derivative_C,zero_mul,zero_add]
     calc
       (1+X:Polynomial ℕ)*(C a*((1+X)^n).derivative)=
           C a*((1+X)*((1+X)^n).derivative):=by ring
       _=_:=by rw [euler]; ring
   have hc:2^(n+1)*(n+1).factorial=2*a*(n+1):=by
     dsimp [a]
     rw [pow_succ,Nat.factorial_succ]
     ring
   change step (mass n)=_
   rw [ih]
   change C 2*(1+X)*((1+X)*(C a*(1+X)^n).derivative+C a*(1+X)^n)=_
   rw [hd,hc]
   simp only [map_mul,map_add,map_one,pow_succ]
   ring
lemma total (n:ℕ):(mass n).eval 1=4^n*n.factorial:=by
 rw [closed]
 simp only [eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X]
 change (2^n*n.factorial)*2^n=4^n*n.factorial
 rw [show (4:ℕ)=2*2 by rfl,mul_pow]
 ring
end ZdL
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
noncomputable def gammaSeries (s:Finset ι) (y d:ι→R):D5P R:=
 ∑i∈s,weighted y d i
noncomputable def moment (s:Finset ι) (y d:ι→R) (r:ℕ):R:=
 ∑i∈s,y i^r*d i
lemma ZiN (s:Finset ι) (y d:ι→R) (r:ℕ):
   D5P.coeff r (gammaSeries s y d)=moment s y d r:=by
 simp only [gammaSeries,moment,weighted,map_sum,D5P.coeff_C_mul,
   geom,D5P.coeff_mk]
 apply Finset.sum_congr rfl
 intro i hi
 ring
lemma ZjP (I:Ideal R) (D P L:Finset ι) (y d:ι→R)
   (hd:∀i∈P,d i^2=0)
   (hm:∀r,moment D y d r+moment P y d r+moment L y d r∈I)
   (h k:ℕ) (hcut:P.card<h+k):
   D5P.coeff h
     (denominator P y*gammaSeries D y d^k-
       (-1:D5P R)^k*denominator P y*
         ((gammaSeries P y d+gammaSeries L y d)^k-gammaSeries P y d^k))∈I:=by
 let F:=D5P.map (Ideal.Quotient.mk I)
 have htot:F (gammaSeries D y d+gammaSeries P y d+gammaSeries L y d)=0:=by
   ext r
   have hc:D5P.coeff r (gammaSeries D y d+gammaSeries P y d+gammaSeries L y d)=
       moment D y d r+moment P y d r+moment L y d r:=by
     simp only [map_add,ZiN]
   change D5P.coeff r (D5P.map (Ideal.Quotient.mk I) _)=_
   rw [D5P.coeff_map,hc]
   simpa only [map_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr (hm r))
 have hF:F (gammaSeries D y d)=-(F (gammaSeries P y d)+F (gammaSeries L y d)):=by
   apply eq_neg_of_add_eq_zero_left
   simpa only [map_add,add_assoc] using htot
 have hp:F (gammaSeries D y d)^k=
     (-1:D5P (R⧸I))^k*(F (gammaSeries P y d)+F (gammaSeries L y d))^k:=by
   rw [hF,neg_pow]
 have hid:F (denominator P y*gammaSeries D y d^k-
       (-1:D5P R)^k*denominator P y*
         ((gammaSeries P y d+gammaSeries L y d)^k-gammaSeries P y d^k))=
     F ((-1:D5P R)^k*(denominator P y*gammaSeries P y d^k)):=by
   simp only [map_sub,map_mul,map_pow,map_add,map_neg,map_one]
   rw [hp]
   ring
 have hv:D5P.coeff h (denominator P y*gammaSeries P y d^k)=0:=by
   simpa only [gammaSeries] using ZfG P y d hd h k hcut
 have hc:(-1:D5P R)^k=D5P.C ((-1:R)^k):=by
   simp only [map_pow,map_neg,map_one]
 have heq:=congrArg (fun f:D5P (R⧸I) => D5P.coeff h f) hid
 simp only [F,D5P.coeff_map] at heq
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 rw [heq,hc,D5P.coeff_C_mul,hv,mul_zero,map_zero]
lemma ZkK (D:Finset ι) (y d:ι→R) (hd:∀i∈D,d i^2=0):
   gammaSeries D y d^D.card=(D.card.factorial:D5P R)*
     D5P.C (∏i∈D,d i)*(∏i∈D,geom (y i)):=by
 have hs:∀i∈D,weighted y d i^2=0:=fun i hi => Zlg y d i (hd i hi)
 have hp:=(Zis.powers D (weighted y d) hs).1
 change (∑i∈D,weighted y d i)^D.card=_
 rw [hp]
 simp only [weighted,Finset.prod_mul_distrib,← map_prod]
 ring
end ZdJ
namespace ZgE
open scoped TensorProduct
variable {R B E:Type*} [CommRing R] [CommRing B] [Algebra R B]
 [Ring E] [Algebra R E]
noncomputable def tmul (p:B) (e:Subalgebra.center R E):
   Subalgebra.center R (B ⊗[R] E):=
 ⟨p ⊗ₜ[R] (e:E),Subalgebra.mem_center_iff.mpr (by
   intro a
   induction a using TensorProduct.induction_on with
   | zero => simp only [zero_mul,mul_zero]
   | add a b ha hb => simp only [add_mul,mul_add,ha,hb]
   | tmul q w =>
     simp only [D5a.tmul_mul_tmul]
     rw [mul_comm q p,Subalgebra.mem_center_iff.mp e.property w])⟩
lemma tmul_mul (p q:B) (e f:Subalgebra.center R E):
   tmul p e*tmul q f=tmul (p*q) (e*f):=by
 apply Subtype.ext
 exact D5a.tmul_mul_tmul p q (e:E) (f:E)
end ZgE
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def centralY {n:ℕ} (i:Fin n):Subalgebra.center R (A (R:=R) n):=
 ZgE.tmul ((MvPolynomial.X i:B (R:=R) n)^2) 1
noncomputable def centralDelta {n:ℕ} (i:Fin n):Subalgebra.center R (A (R:=R) n):=
 ZgE.tmul (1:B (R:=R) n)
   (Zjn.centralPair (R:=R) (vector i 0) (vector i 1))
lemma ZfF {n:ℕ} (i:Fin n):centralDelta (R:=R) i^2=0:=by
 apply Subtype.ext
 change ((1:B (R:=R) n) ⊗ₜ[R] pair (R:=R) i)^2=0
 rw [D5a.tmul_pow,one_pow,pair,Zjn.pair_sq_zero,TensorProduct.tmul_zero]
lemma moment_coe (n r:ℕ):
   ((ZdJ.moment Finset.univ (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)=gamma (R:=R) n r:=by
 change (Subalgebra.center R (A (R:=R) n)).val
   (ZdJ.moment Finset.univ (centralY (R:=R)) (centralDelta (R:=R)) r)=_
 simp only [ZdJ.moment,map_sum,map_mul,map_pow,gamma]
 apply Finset.sum_congr rfl
 intro i hi
 change (((MvPolynomial.X i:B (R:=R) n)^2) ⊗ₜ[R]
     (1:ExteriorAlgebra R (V (R:=R) n)))^r*
     ((1:B (R:=R) n) ⊗ₜ[R] pair (R:=R) i)=_
 rw [D5a.tmul_pow,one_pow,D5a.tmul_mul_tmul,
   mul_one,one_mul,pow_mul]
noncomputable def ZdO (n:ℕ) (headWord:A (R:=R) n):
   Ideal (Subalgebra.center R (A (R:=R) n)):=
 Zkp.Zjw (constantTerm (R:=R) n)
   (fun sigma s => signedAction (R:=R) sigma s) headWord
lemma Zbs (n r:ℕ) (headWord:A (R:=R) n):
   ZdJ.moment Finset.univ (centralY (R:=R)) (centralDelta (R:=R)) r∈
     ZdO n headWord:=by
 apply Zkp.Zar
 · rw [moment_coe]
   exact Zlw n r
 · intro sigma s
   rw [moment_coe]
   exact ZkL sigma s r
end Zko
namespace Zjn
variable {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
end Zjn
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
lemma moment_union [DecidableEq ι] (s t:Finset ι) (hst:Disjoint s t)
   (y d:ι→R) (r:ℕ):
   moment (s∪t) y d r=moment s y d r+moment t y d r:=by
 exact Finset.sum_union hst
end ZdJ
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
set_option maxHeartbeats 1600000 in
lemma Zhl {n:ℕ} (headWord:A (R:=R) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=R) i:A (R:=R) n)*headWord=0) (r:ℕ):
   ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r+
       ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r∈
     ZdO n headWord:=by
 let I:Ideal (Subalgebra.center R (A (R:=R) n)):=ZdO (R:=R) n headWord
 have hfull:ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment Z (centralY (R:=R)) (centralDelta (R:=R)) r∈I:=by
   rw [← ZdJ.moment_union D P hDP,
     ← ZdJ.moment_union (D∪P) L hL,
     ← ZdJ.moment_union (D∪P∪L) Z hZ,hcover]
   exact Zbs n r headWord
 have hzero:ZdJ.moment Z (centralY (R:=R)) (centralDelta (R:=R)) r∈I:=by
   apply I.sum_mem
   intro i hi
   apply I.mul_mem_left
   change (centralDelta (R:=R) i:A (R:=R) n)*headWord∈relations (R:=R) n
   rw [hneutral i hi]
   exact (relations (R:=R) n).zero_mem
 exact (@Ideal.add_mem_iff_left (Subalgebra.center R (A (R:=R) n)) inferInstance I
   (ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r)
   (ZdJ.moment Z (centralY (R:=R)) (centralDelta (R:=R)) r) hzero).mp hfull
set_option maxHeartbeats 1600000 in
lemma ZbU {n:ℕ} (headWord:A (R:=R) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=R) i:A (R:=R) n)*headWord=0)
   (h k:ℕ) (hcut:P.card<h+k):
   ((D5P.coeff h
     (ZdJ.denominator P (centralY (R:=R))*
       ZdJ.gammaSeries D (centralY (R:=R)) (centralDelta (R:=R))^k-
     (-1:D5P (Subalgebra.center R (A (R:=R) n)))^k*
       ZdJ.denominator P (centralY (R:=R))*
       ((ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))+
         ZdJ.gammaSeries L (centralY (R:=R)) (centralDelta (R:=R)))^k-
         ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^k)):
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*headWord∈relations (R:=R) n:=by
 exact ZdJ.ZjP (ZdO n headWord) D P L
   (centralY (R:=R)) (centralDelta (R:=R)) (fun i _ => ZfF i)
   (fun r => Zhl headWord D P L Z hDP hL hZ hcover hneutral r) h k hcut
end Zko
namespace Zko
open scoped TensorProduct
variable {R:Type*} [CommRing R]
noncomputable def fermionBasis (n:ℕ):
   Module.Basis (Finset (Fin (n*2))) R (ExteriorAlgebra R (V (R:=R) n)):=
 ((Pi.basisFun R (Fin n×Fin 2)).reindex finProdFinEquiv).ExteriorAlgebra
noncomputable def superBasis (n:ℕ):
   Module.Basis (Finset (Fin (n*2))) (B (R:=R) n) (A (R:=R) n):=
 (fermionBasis (R:=R) n).baseChange (B (R:=R) n)
lemma Zkb (n:ℕ) (s:Finset (Fin (n*2))):
   superBasis (R:=R) n s=(1:B (R:=R) n) ⊗ₜ[R] fermionBasis (R:=R) n s:=by
 exact Module.Basis.baseChange_apply _ _ s
lemma Zmk (n:ℕ) (p:B (R:=R) n) (a:A (R:=R) n):
   p•a=((p:B (R:=R) n) ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n)))*a:=by
 induction a using TensorProduct.induction_on with
 | zero => simp only [smul_zero,mul_zero]
 | add a b ha hb => simp only [smul_add,mul_add,ha,hb]
 | tmul q w =>
   simpa only [TensorProduct.smul_tmul',one_mul,smul_eq_mul] using
     (D5a.tmul_mul_tmul p q (1:ExteriorAlgebra R (V (R:=R) n)) w).symm
noncomputable def Zjs (n:ℕ):Submodule (B (R:=R) n) (A (R:=R) n) where
 carrier:={a | a∈relations (R:=R) n}
 zero_mem':=(relations (R:=R) n).zero_mem
 add_mem':=(relations (R:=R) n).add_mem
 smul_mem':=by
   intro p a ha
   change p•a∈relations (R:=R) n
   rw [Zmk]
   exact Zkp.left_mul_mem (constantTerm (R:=R) n)
     (fun sigma s => signedAction (R:=R) sigma s) (p ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n))) a ha
noncomputable def ZfE (n:ℕ):
   (A (R:=R) n⧸Zjs (R:=R) n) ≃ₗ[R]
     (A (R:=R) n⧸relations (R:=R) n):=
 (Submodule.Quotient.restrictScalarsEquiv R (Zjs (R:=R) n)).symm
end Zko
namespace Zjo
variable {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
lemma Zcd (f:M→ₗ[R] M) (w:ExteriorAlgebra R M):
   ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map f w)=
     (ExteriorAlgebra.algebraMapInv w:R):=by
 induction w using CliffordAlgebra.left_induction with
 | algebraMap r => simp only [AlgHom.commutes]
 | add a b ha hb => simp only [map_add,ha,hb]
 | ι_mul a v ha =>
   simp only [map_mul,ExteriorAlgebra.map_apply_ι,
     exterior_augmentation_vector,zero_mul]
end Zjo
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def ZiB (n:ℕ):A (R:=R) n→ₐ[R] B (R:=R) n:=
 D5a.lift (AlgHom.id R (B (R:=R) n))
   ((Algebra.ofId R (B (R:=R) n)).comp ExteriorAlgebra.algebraMapInv)
   (fun p q => mul_comm _ _)
@[simp] lemma bosonicProjection_tmul (n:ℕ) (p:B (R:=R) n)
 (w:ExteriorAlgebra R (V (R:=R) n)):
 ZiB (R:=R) n (p ⊗ₜ[R] w)=p*MvPolynomial.C (ExteriorAlgebra.algebraMapInv w):=rfl
lemma Zcw {n:ℕ} (sigma:Equiv.Perm (Fin n))
   (s:Fin n→Bool) (z:A (R:=R) n):
   ZiB (R:=R) n (signedAction (R:=R) sigma s z)=boson (R:=R) sigma s (ZiB (R:=R) n z):=by
 induction z using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp only [map_add,ha,hb]
 | tmul p w =>
   simp only [signedAction,Zjo.action,D5a.map_tmul,
     bosonicProjection_tmul,Zjo.Zcd,map_mul]
   simp [boson]
lemma Zbz (n:ℕ) (z:A (R:=R) n):
   MvPolynomial.coeff 0 (ZiB (R:=R) n z)=constantTerm (R:=R) n z:=by
 induction z using TensorProduct.induction_on with
 | zero => simp
 | add a b ha hb => simp only [map_add,MvPolynomial.coeff_add,ha,hb]
 | tmul p w =>
   rw [bosonicProjection_tmul]
   change MvPolynomial.coeff 0 (p*MvPolynomial.C (ExteriorAlgebra.algebraMapInv w))=
     (MvPolynomial.aeval (fun _:Fin n => (0:R))) p*ExteriorAlgebra.algebraMapInv w
   rw [mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.aeval_zero']
   simp only [MvPolynomial.constantCoeff_eq]
   exact mul_comm _ _
lemma ZiA {n:ℕ} (sigma:Equiv.Perm (Fin n)):
   boson (R:=R) sigma (fun _ => false)=MvPolynomial.rename sigma:=by
 ext i
 simp [boson,sign]
end Zko
namespace Zko
open MvPolynomial
open scoped TensorProduct BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma boson_units {n:ℕ} (s:Fin n→ℤˣ):
   ∃b:Fin n→Bool,boson (R:=K) (Equiv.refl _) b=
     Zan.unitAction s:=by
 classical
 let b:Fin n→Bool:=fun i => decide (s i=-1)
 have hb (i:Fin n):sign (R:=K) (b i)=((s i:ℤ):K):=by
   rcases Int.units_eq_one_or (s i) with h|h
   · simp [b,h,sign]
   · simp [b,h,sign]
 refine ⟨b,?_⟩
 ext i
 simp [boson,Zan.unitAction,
   Zan.scaleVars,hb]
lemma Zcn {n:ℕ} (f:A (R:=K) n)
   (hf:∀sigma s,signedAction (R:=K) sigma s f=f) (s:Fin n→ℤˣ):
   Zan.unitAction s (ZiB (R:=K) n f)=ZiB (R:=K) n f:=by
 obtain ⟨b,hb⟩:=boson_units (K:=K) s
 rw [←hb,←Zcw,hf]
lemma Zak {n:ℕ} (f:A (R:=K) n)
   (hf:∀sigma s,signedAction (R:=K) sigma s f=f) (sigma:Equiv.Perm (Fin n)):
   rename sigma (ZiB (R:=K) n f)=ZiB (R:=K) n f:=by
 rw [←ZiA,←Zcw,hf]
noncomputable def dualSeed (n:ℕ) (beta:Fin n→₀ ℕ):A (R:=K) n→ₗ[K] K:=
 (MvPolynomial.lcoeff K beta).comp
   (Zan.Zkt.comp (ZiB (R:=K) n).toLinearMap)
@[simp] lemma dualSeed_apply (n:ℕ) (beta:Fin n→₀ ℕ) (z:A (R:=K) n):
   dualSeed (K:=K) n beta z=MvPolynomial.coeff beta
     (Zan.alternant (ZiB (R:=K) n z)):=by
 simp only [dualSeed,LinearMap.comp_apply,MvPolynomial.lcoeff_apply,
   Zan.alternantLinear_apply,AlgHom.toLinearMap_apply]
lemma ZfP (n:ℕ) (beta:Fin n→₀ ℕ)
   (hbeta:(∑i,beta i)=n*n):
   ∀z∈relations (R:=K) n,dualSeed (K:=K) n beta z=0:=by
 have hle:relations (R:=K) n≤LinearMap.ker (dualSeed (K:=K) n beta):=by
   apply Submodule.span_le.mpr
   intro z hz
   rcases hz with ⟨a,b,f,hconst,hinv,rfl⟩
   change dualSeed (K:=K) n beta (a*f*b)=0
   rw [dualSeed_apply,map_mul,map_mul]
   have hc:MvPolynomial.coeff 0 (ZiB (R:=K) n f)=0:=
     (Zbz n f).trans hconst
   rw [mul_comm (ZiB (R:=K) n a) (ZiB (R:=K) n f),mul_assoc]
   exact Zan.Zy
     n beta hbeta (ZiB (R:=K) n f) (ZiB (R:=K) n a*ZiB (R:=K) n b)
     hc (Zcn f hinv) (Zak f hinv)
 intro z hz
 exact hle hz
end Zko
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
lemma sign_odd (b:Bool) (r:ℕ):sign (R:=R) b^(2*r+1)=sign (R:=R) b:=by
 rw [pow_add,sign_even,pow_one,one_mul]
lemma boson_odd_X {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool)
   (i:Fin n) (r:ℕ):
   boson (R:=R) sigma s ((MvPolynomial.X i)^(2*r+1))=
     sign (R:=R) (s i)•(MvPolynomial.X (sigma i))^(2*r+1):=by
 rw [map_pow,boson_X,smul_pow,sign_odd]
noncomputable def oddPower (n r:ℕ) (t:Fin 2):A (R:=R) n→ₗ[R] A (R:=R) n:=
 ∑i:Fin n,Zjo.weighted ((MvPolynomial.X i:B (R:=R) n)^(2*r+1))
   (LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R)
lemma Zgh {n:ℕ} (sigma:Equiv.Perm (Fin n)) (s:Fin n→Bool)
   (r:ℕ) (t:Fin 2) (z:A (R:=R) n):
   oddPower (R:=R) n r t (signedAction (R:=R) sigma s z)=signedAction (R:=R) sigma s (oddPower (R:=R) n r t z):=by
 let F (i:Fin n):=Zjo.weighted ((MvPolynomial.X i:B (R:=R) n)^(2*r+1))
   (LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R) (signedAction (R:=R) sigma s z)
 calc
   oddPower (R:=R) n r t (signedAction (R:=R) sigma s z)=∑i,F (sigma i):=by
     simpa only [oddPower,LinearMap.sum_apply] using (Equiv.sum_comp sigma F).symm
   _=∑i:Fin n,signedAction (R:=R) sigma s
       (Zjo.weighted ((MvPolynomial.X i:B (R:=R) n)^(2*r+1))
         (LinearMap.proj (i,t):V (R:=R) n→ₗ[R] R) z):=by
     apply Finset.sum_congr rfl
     intro i hi
     exact Zjo.Zhx (boson (R:=R) sigma s) (fermion (R:=R) sigma s)
       ((MvPolynomial.X i:B (R:=R) n)^(2*r+1))
       ((MvPolynomial.X (sigma i))^(2*r+1)) _ _ (sign (R:=R) (s i))
       (boson_odd_X sigma s i r) (ZcH (R:=R) sigma s i t) z
   _=signedAction (R:=R) sigma s (oddPower (R:=R) n r t z):=by
     simp only [oddPower,LinearMap.sum_apply,map_sum]
lemma oddPower_mul (n r:ℕ) (t:Fin 2) (a b:A (R:=R) n):
   oddPower (R:=R) n r t (a*b)=oddPower (R:=R) n r t a*b+
     Zjo.parity a*oddPower (R:=R) n r t b:=by
 simp only [oddPower,LinearMap.sum_apply,Zjo.weighted_mul,
   Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
lemma ZiF (n r:ℕ) (t:Fin 2) (z:A (R:=R) n):
   constantTerm (R:=R) n (oddPower (R:=R) n r t z)=0:=by
 simp only [oddPower,LinearMap.sum_apply,map_sum]
 apply Finset.sum_eq_zero
 intro i hi
 apply Zjo.ZeB
 simp
lemma Zbg (n r:ℕ) (t:Fin 2):
   ∀z∈relations (R:=R) n,oddPower (R:=R) n r t z∈relations (R:=R) n:=by
 apply Zkp.stable (constantTerm (R:=R) n) (fun sigma s => signedAction (R:=R) sigma s)
   Zjo.parity (oddPower (R:=R) n r t)
 · exact oddPower_mul n r t
 · exact Zjo.ZgI _
 · exact ZiF (R:=R) n r t
 · intro sigma s z
   exact Zjo.ZiY (boson (R:=R) sigma s) (fermion (R:=R) sigma s) z
 · intro sigma s z
   exact (Zgh sigma s r t z).symm
end Zko
namespace Zbx
open ExteriorAlgebra Module Set Set.powersetCard
variable {R M I:Type*} [CommRing R] [AddCommGroup M] [Module R M]
 [LinearOrder I] [DecidableEq I]
lemma ZbW (d:M→ₗ[R] R):
   ∀(n:ℕ) (v:Fin n→M),(∀i,d (v i)=0)→
     CliffordAlgebra.contractLeft d (ExteriorAlgebra.ιMulti R n v)=0
 | 0,v,h => by simp only [ExteriorAlgebra.ιMulti_zero_apply,CliffordAlgebra.contractLeft_one]
 | n+1,v,h => by
     rw [ExteriorAlgebra.ιMulti_succ_apply,CliffordAlgebra.contractLeft_ι_mul,h 0,
       zero_smul,ZbW d n (Matrix.vecTail v) (fun i => h i.succ),
       mul_zero,sub_self]
lemma ZgK (b:Basis I R M) (s:Finset I) (j:I) (hj:j∉s):
   CliffordAlgebra.contractLeft (b.coord j) (b.ExteriorAlgebra s)=0:=by
 classical
 let t:powersetCard I s.card:=⟨s,rfl⟩
 rw [ExteriorAlgebra.basis_apply_ofCard b (rfl:s.card=s.card)]
 apply ZbW
 intro k
 let a:=(ofFinEmbEquiv.symm t) k
 have ha:a∈s:=(mem_range_ofFinEmbEquiv_symm_iff_mem t a).mp ⟨k,rfl⟩
 have haj:a≠j:=fun h => hj (h ▸ ha)
 change b.coord j (b a)=0
 simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,haj]
lemma Zku (b:Basis I R M) (j:I):
   b.ExteriorAlgebra {j}=ExteriorAlgebra.ι R (b j):=by
 classical
 let t:powersetCard I 1:=⟨{j},Finset.card_singleton j⟩
 rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_singleton j)]
 change ExteriorAlgebra.ιMulti R 1 (b ∘ ofFinEmbEquiv.symm t)=_
 rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]
 have h:=(mem_range_ofFinEmbEquiv_symm_iff_mem t ((ofFinEmbEquiv.symm t) 0)).mp ⟨0,rfl⟩
 have he:(ofFinEmbEquiv.symm t) 0=j:=Finset.mem_singleton.mp h
 simp only [Function.comp_apply,he]
lemma basis_factor (b:Basis I R M) (s:Finset I) (j:I) (hj:j∈s):
   ∃u:ℤˣ,b.ExteriorAlgebra s=u•(ExteriorAlgebra.ι R (b j)*b.ExteriorAlgebra (s.erase j)):=by
 classical
 have hd:Disjoint ({j}:Finset I) (s.erase j):=by simp
 let t:powersetCard I 1:=⟨{j},Finset.card_singleton j⟩
 let v:powersetCard I (s.erase j).card:=⟨s.erase j,rfl⟩
 let e:ℤˣ:=(permOfDisjoint (s:=t) (t:=v) hd).sign
 have h:=ExteriorAlgebra.basis_mul_of_disjoint b t v hd
 change b.ExteriorAlgebra {j}*b.ExteriorAlgebra (s.erase j)=
   e•b.ExteriorAlgebra (({j}:Finset I).disjUnion (s.erase j) hd) at h
 rw [Finset.disjUnion_eq_union,Finset.singleton_union,Finset.insert_erase hj,
   Zku] at h
 refine ⟨e⁻¹,?_⟩
 rw [h,inv_smul_smul]
lemma ZgJ (b:Basis I R M) (s:Finset I) (j:I) (hj:j∈s):
   ∃u:ℤˣ,CliffordAlgebra.contractLeft (b.coord j) (b.ExteriorAlgebra s)=
     u•b.ExteriorAlgebra (s.erase j):=by
 obtain ⟨u,hu⟩:=basis_factor b s j hj
 refine ⟨u,?_⟩
 rw [hu,Units.smul_def,map_zsmul,CliffordAlgebra.contractLeft_ι_mul,
   ZgK b (s.erase j) j (by simp:j∉s.erase j)]
 simp [Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,Units.smul_def]
end Zbx
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def Zme {n:ℕ} (i:Fin n):Polynomial (B (R:=R) n):=
 ∏k∈Finset.univ.filter (fun k : Fin n => i<k),
   (Polynomial.X-Polynomial.C ((MvPolynomial.X k:B (R:=R) n)^2))
noncomputable def flagWeight {n:ℕ} (i j:Fin n):B (R:=R) n:=
 MvPolynomial.X j*(Zme (R:=R) i).eval ((MvPolynomial.X j)^2)
lemma ZhV {n:ℕ} (i j:Fin n):
   flagWeight (R:=R) i j=MvPolynomial.X j*
     ∏k∈Finset.univ.filter (fun k : Fin n => i<k),
       ((MvPolynomial.X j:B (R:=R) n)^2-(MvPolynomial.X k)^2):=by
 simp only [flagWeight,Zme,Polynomial.eval_prod,Polynomial.eval_sub,
   Polynomial.eval_X,Polynomial.eval_C]
lemma ZkH {n:ℕ} (i j:Fin n) (hij:i<j):flagWeight (R:=R) i j=0:=by
 classical
 rw [ZhV]
 have h : (∏k∈Finset.univ.filter (fun k : Fin n => i<k),
     ((MvPolynomial.X j:B (R:=R) n)^2-(MvPolynomial.X k)^2))=0:=by
   apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩)
   exact sub_self _
 rw [h,mul_zero]
noncomputable def flagOdd {n:ℕ} (i:Fin n) (t:Fin 2):A (R:=R) n→ₗ[R] A (R:=R) n:=
 ∑r∈(Zme (R:=R) i).support,
   (Zme (R:=R) i).coeff r•oddPower (R:=R) n r t
lemma Zii {B:Type*} [CommRing B] (P:Polynomial B) (x p:B):
   (∑r∈P.support,P.coeff r*(x^(2*r+1)*p))=x*P.eval (x^2)*p:=by
 rw [Polynomial.eval_eq_sum,Polynomial.sum]
 simp only [Finset.mul_sum,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro r hr
 rw [pow_add,pow_one,pow_mul]
 ring
lemma flagOdd_tmul {n:ℕ} (i:Fin n) (t:Fin 2) (p:B (R:=R) n)
   (w:ExteriorAlgebra R (V (R:=R) n)):
   flagOdd (R:=R) i t (p ⊗ₜ[R] w)=∑j:Fin n,(flagWeight (R:=R) i j*p) ⊗ₜ[R]
     CliffordAlgebra.contractLeft (LinearMap.proj (j,t):V (R:=R) n→ₗ[R] R) w:=by
 simp only [flagOdd,LinearMap.sum_apply,LinearMap.smul_apply,oddPower,
   Zjo.weighted_tmul,Finset.smul_sum,TensorProduct.smul_tmul',smul_eq_mul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro j hj
 rw [←TensorProduct.sum_tmul,Zii]
 rfl
lemma Zbq {n:ℕ} (i:Fin n) (t:Fin 2):
   ∀z∈relations (R:=R) n,flagOdd (R:=R) i t z∈relations (R:=R) n:=by
 intro z hz
 change flagOdd (R:=R) i t z∈Zjs (R:=R) n
 simp only [flagOdd,LinearMap.sum_apply,LinearMap.smul_apply]
 apply (Zjs (R:=R) n).sum_mem
 intro r hr
 exact (Zjs (R:=R) n).smul_mem _ (Zbg (R:=R) n r t z hz)
end Zko
namespace Zan
open MvPolynomial
open scoped BigOperators
variable {K ι:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
lemma Zgw (s:ι→ℤˣ):ZmU (K:=K) s^2=1:=by
 unfold ZmU
 rw [←Finset.prod_pow]
 apply Finset.prod_eq_one
 intro i hi
 rcases Int.units_eq_one_or (s i) with h|h <;> simp [h]
lemma ZdF (d:ι→₀ ℕ) (hd:∀i,Odd (d i)) (s:ι→ℤˣ):
   unitAction (K:=K) s (monomial d 1)=ZmU (K:=K) s•monomial d 1:=by
 have hp:(∏i,(((s i:ℤ):K))^(d i))=ZmU (K:=K) s:=by
   unfold ZmU
   apply Finset.prod_congr rfl
   intro i hi
   rcases Int.units_eq_one_or (s i) with h|h
   · simp [h]
   · simpa only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one] using (show (-1:K)^(d i)=-1 from (hd i).neg_one_pow)
 rw [unitAction,Zmc,hp]
 simp only [one_mul,smul_monomial,smul_eq_mul,mul_one]
lemma Zgs (d:ι→₀ ℕ) (hd:∀i,Odd (d i)):
   signAlt (monomial d (1:K))=(2^Fintype.card ι:ℕ)•monomial d (1:K):=by
 unfold signAlt
 simp_rw [ZdF d hd,smul_smul,←pow_two,Zgw,one_smul]
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_units_int]
lemma Zha (d:ι→₀ ℕ) (hd:Function.Injective d) (s:Equiv.Perm ι):
   d.mapDomain s=d↔s=1:=by
 constructor
 · intro h
   apply Equiv.ext
   intro i
   apply hd
   have he:=congrArg (fun v:ι→₀ ℕ => v (s i)) h
   rw [Finsupp.mapDomain_apply s.injective] at he
   exact he.symm
 · intro h
   subst s
   simp
lemma ZdT (d:ι→₀ ℕ) (hd:Function.Injective d):
   coeff d (permAlt (monomial d (1:K)))=1:=by
 classical
 rw [permAlt,coeff_sum]
 rw [Finset.sum_eq_single (1:Equiv.Perm ι)]
 · simp [ZmG]
 · intro s hs hne
   have hmap:d.mapDomain s≠d:=fun h => hne ((Zha d hd s).mp h)
   simp only [coeff_smul,rename_monomial,coeff_monomial,if_neg hmap,smul_zero]
 · simp
@[simp] lemma permAltLinear_apply (p:MvPolynomial ι K):ZmE p=permAlt p:=by
 simp only [ZmE,LinearMap.sum_apply,LinearMap.smul_apply,AlgHom.toLinearMap_apply,permAlt]
noncomputable def beta (n:ℕ):Fin n→₀ ℕ:=Finsupp.equivFunOnFinite.symm (fun i => 2*i.val+1)
@[simp] lemma beta_apply (n:ℕ) (i:Fin n):beta n i=2*i.val+1:=by simp [beta]
lemma Zll (n:ℕ):Function.Injective (beta n):=by
 intro i j h
 apply Fin.ext
 simp only [beta_apply] at h
 omega
lemma beta_odd (n:ℕ) (i:Fin n):Odd (beta n i):=by
 rw [beta_apply]
 exact ⟨i.val,rfl⟩
lemma beta_sum (n:ℕ):(∑i,beta n i)=n*n:=by
 simpa only [beta_apply] using Zew.sum_odds n
end Zan
namespace Zko
open scoped TensorProduct
open MvPolynomial Zan
variable {K:Type*} [Field K] [CharZero K]
end Zko
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def vectorBasis (n:ℕ):Module.Basis (Fin (n*2)) R (V (R:=R) n):=
 (Pi.basisFun R (Fin n×Fin 2)).reindex finProdFinEquiv
lemma Zjj (n:ℕ) (j:Fin (n*2)):
   (vectorBasis (R:=R) n).coord j=
     (LinearMap.proj (finProdFinEquiv.symm j):V (R:=R) n→ₗ[R] R):=by
 apply LinearMap.ext
 intro v
 simp only [Module.Basis.coord_apply,vectorBasis,Module.Basis.repr_reindex_apply,Pi.basisFun_repr,
   LinearMap.proj_apply]
noncomputable def ZhF (n:ℕ) (W:Finset (Fin (n*2))) (j:Fin (n*2)):ℤˣ:=
 if h:j∈W then (Zbx.ZgJ (vectorBasis (R:=R) n) W j h).choose else 1
lemma ZhH (n:ℕ) (W:Finset (Fin (n*2))) (j:Fin (n*2)) (hj:j∈W):
   CliffordAlgebra.contractLeft
     (LinearMap.proj (finProdFinEquiv.symm j):V (R:=R) n→ₗ[R] R) (fermionBasis (R:=R) n W)=
       ZhF (R:=R) n W j•fermionBasis (R:=R) n (W.erase j):=by
 rw [←Zjj]
 simpa only [vectorBasis,fermionBasis,ZhF,dif_pos hj] using
   (Zbx.ZgJ (vectorBasis (R:=R) n) W j hj).choose_spec
lemma ZfC (n:ℕ) (W:Finset (Fin (n*2))) (j:Fin (n*2)) (hj:j∉W):
   CliffordAlgebra.contractLeft
     (LinearMap.proj (finProdFinEquiv.symm j):V (R:=R) n→ₗ[R] R) (fermionBasis (R:=R) n W)=0:=by
 rw [←Zjj]
 exact Zbx.ZgK (vectorBasis (R:=R) n) W j hj
lemma Zaq (n:ℕ) (W:Finset (Fin (n*2))) (hW:W.Nonempty):
   ExteriorAlgebra.algebraMapInv (fermionBasis (R:=R) n W)=0:=by
 obtain ⟨j,hj⟩:=hW
 obtain ⟨u,hu⟩:=Zbx.basis_factor (vectorBasis (R:=R) n) W j hj
 change ExteriorAlgebra.algebraMapInv ((vectorBasis (R:=R) n).ExteriorAlgebra W)=0
 rw [hu,Units.smul_def,map_zsmul,map_mul]
 simp [ExteriorAlgebra.algebraMapInv]
lemma ZgT {K:Type*} [Field K] [CharZero K] (n:ℕ)
   (beta:Fin n→₀ ℕ) (W:Finset (Fin (n*2))) (hW:W.Nonempty) (p:B (R:=K) n):
   dualSeed (K:=K) n beta (p ⊗ₜ[K] fermionBasis (R:=K) n W)=0:=by
 rw [dualSeed_apply,bosonicProjection_tmul,Zaq n W hW]
 simp only [MvPolynomial.C_0,mul_zero]
 rw [←Zan.alternantLinear_apply,map_zero,MvPolynomial.coeff_zero]
lemma Zje {n:ℕ} (i j:Fin n) (t:Fin 2) (h:j≤ i):
   finProdFinEquiv (j,t)≤finProdFinEquiv (i,t):=by
 change t.val+2*j.val≤t.val+2*i.val
 omega
lemma ZeT {n:ℕ} (k j:Fin (n*2))
   (hcolor:(finProdFinEquiv.symm k).2=(finProdFinEquiv.symm j).2) (hkj:k<j):
   flagWeight (R:=R) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1=0:=by
 apply ZkH
 by_contra h
 have he:finProdFinEquiv ((finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2)≤
     finProdFinEquiv ((finProdFinEquiv.symm k).1,(finProdFinEquiv.symm k).2):=by
   rw [←hcolor]
   exact Zje (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1
     (finProdFinEquiv.symm k).2 (le_of_not_gt h)
 have he':j≤k:=by simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using he
 exact (not_le_of_gt hkj) he'
end Zko
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def bitOdd {n:ℕ} (k:Fin (n*2)):A (R:=R) n→ₗ[R] A (R:=R) n:=
 flagOdd (R:=R) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
noncomputable def bitWeight {n:ℕ} (k j:Fin (n*2)) (W:Finset (Fin (n*2))):B (R:=R) n:=
 if (finProdFinEquiv.symm j).2=(finProdFinEquiv.symm k).2 then
   ((ZhF (R:=R) n W j:ℤ)•
     flagWeight (R:=R) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1) else 0
noncomputable def bitUnit {n:ℕ} (k:Fin (n*2)) (W:Finset (Fin (n*2))):(B (R:=R) n)ˣ:=
 Units.map (Int.castRingHom (B (R:=R) n)).toMonoidHom (ZhF (R:=R) n W k)
lemma ZhG {n:ℕ} (k:Fin (n*2)) (W:Finset (Fin (n*2))):
   bitWeight (R:=R) k k W=(bitUnit (R:=R) k W:B (R:=R) n)*
     flagWeight (R:=R) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).1:=by
 simp only [bitWeight,if_pos rfl,if_true,bitUnit,Units.coe_map,MonoidHom.coe_coe,Int.coe_castRingHom,zsmul_eq_mul]
 rfl
lemma ZfB {n:ℕ} (k j:Fin (n*2)) (W:Finset (Fin (n*2)))
   (h:k<j):bitWeight (R:=R) k j W=0:=by
 unfold bitWeight
 split_ifs with hc
 · rw [ZeT k j hc.symm h,smul_zero]
 · rfl
lemma Zil {n:ℕ} (p:B (R:=R) n)
   (w:ExteriorAlgebra R (V (R:=R) n)) (u:ℤˣ):
   p ⊗ₜ[R] (u•w)=((u:ℤ)•p) ⊗ₜ[R] w:=by
 rw [Units.smul_def,←Int.cast_smul_eq_zsmul R,TensorProduct.tmul_smul,
   TensorProduct.smul_tmul',Int.cast_smul_eq_zsmul]
lemma bitOdd_tmul {n:ℕ} (k:Fin (n*2)) (p:B (R:=R) n)
   (w:ExteriorAlgebra R (V (R:=R) n)):
   bitOdd (R:=R) k (p ⊗ₜ[R] w)=∑j:Fin (n*2),
     if (finProdFinEquiv.symm j).2=(finProdFinEquiv.symm k).2 then
       (flagWeight (R:=R) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1*p) ⊗ₜ[R]
         CliffordAlgebra.contractLeft
           (LinearMap.proj (finProdFinEquiv.symm j):V (R:=R) n→ₗ[R] R) w else 0:=by
 let i:=(finProdFinEquiv.symm k).1
 let t:=(finProdFinEquiv.symm k).2
 let F (j:Fin (n*2)):A (R:=R) n:=
   if (finProdFinEquiv.symm j).2=t then
     (flagWeight (R:=R) i (finProdFinEquiv.symm j).1*p) ⊗ₜ[R]
       CliffordAlgebra.contractLeft
         (LinearMap.proj (finProdFinEquiv.symm j):V (R:=R) n→ₗ[R] R) w else 0
 calc
   bitOdd (R:=R) k (p ⊗ₜ[R] w)=∑j:Fin n,(flagWeight (R:=R) i j*p) ⊗ₜ[R]
       CliffordAlgebra.contractLeft (LinearMap.proj (j,t):V (R:=R) n→ₗ[R] R) w:=flagOdd_tmul i t p w
   _=∑j:Fin n×Fin 2,F (finProdFinEquiv j):=by
     simp only [F,Equiv.symm_apply_apply,Fintype.sum_prod_type]
     apply Finset.sum_congr rfl
     intro j hj
     simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
   _=∑j:Fin (n*2),F j:=Equiv.sum_comp finProdFinEquiv F
lemma bitOdd_basis {n:ℕ} (k:Fin (n*2)) (W:Finset (Fin (n*2))) (p:B (R:=R) n):
   bitOdd (R:=R) k (p•superBasis (R:=R) n W)=
     ∑j∈W,(bitWeight (R:=R) k j W*p)•superBasis (R:=R) n (W.erase j):=by
 classical
 rw [Zkb,TensorProduct.smul_tmul',smul_eq_mul,mul_one,bitOdd_tmul]
 let F (j:Fin (n*2)):A (R:=R) n:=
   if (finProdFinEquiv.symm j).2=(finProdFinEquiv.symm k).2 then
     (flagWeight (R:=R) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1*p) ⊗ₜ[R]
       CliffordAlgebra.contractLeft
         (LinearMap.proj (finProdFinEquiv.symm j):V (R:=R) n→ₗ[R] R)
         (fermionBasis (R:=R) n W) else 0
 change (∑j,F j)=_
 calc
   (∑j,F j)=∑j∈W,F j:=by
     symm
     apply Finset.sum_subset (Finset.subset_univ W)
     intro j hj hjW
     simp only [F,ZfC n W j hjW,TensorProduct.tmul_zero,ite_self]
   _=∑j∈W,(bitWeight (R:=R) k j W*p)•superBasis (R:=R) n (W.erase j):=by
     apply Finset.sum_congr rfl
     intro j hj
     rw [Zkb,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
     by_cases hc:(finProdFinEquiv.symm j).2=(finProdFinEquiv.symm k).2
     · simp only [F,bitWeight,if_pos hc,ZhH n W j hj,Zil]
       congr 1
       simp only [zsmul_eq_mul]
       ring
     · simp only [F,bitWeight,if_neg hc,zero_mul,TensorProduct.zero_tmul]
lemma Zby {n:ℕ} (k:Fin (n*2)):
   ∀z∈relations (R:=R) n,bitOdd (R:=R) k z∈relations (R:=R) n:=
 Zbq _ _
end Zko
open scoped TensorProduct
namespace ZdG
abbrev Commuting (n:ℕ):=MvPolynomial (Fin n) ℂ
abbrev FermionSpace (n:ℕ):=Fin n × Fin 2→ℂ
abbrev Zmg (n:ℕ):=ExteriorAlgebra ℂ (FermionSpace n)
abbrev Zkr (n:ℕ):=Commuting n ⊗[ℂ] Zmg n
noncomputable def sign (b:Bool):ℂ:=if b then-1 else 1
noncomputable def signedAction {n:ℕ} (σ:Equiv.Perm (Fin n)) (s:Fin n→Bool):
   Zkr n→ₐ[ℂ] Zkr n:=
 let boson:Commuting n→ₐ[ℂ] Commuting n:=
   MvPolynomial.aeval (fun i => MvPolynomial.C (sign (s i))*MvPolynomial.X (σ i))
 let fermions:FermionSpace n→ₗ[ℂ] FermionSpace n:=
   LinearMap.pi fun j:Fin n × Fin 2 =>
     sign (s (σ.symm j.1))•LinearMap.proj (σ.symm j.1,j.2)
 D5a.map boson (ExteriorAlgebra.map fermions)
end ZdG
namespace Zko
end Zko
namespace Zko
open scoped TensorProduct BigOperators
open MvPolynomial
variable {K:Type*} [Field K] [CharZero K]
noncomputable def bosonicSeed (n:ℕ):B (R:=K) n→ₗ[K] K:=
 (MvPolynomial.lcoeff K (Zan.beta n)).comp
   Zan.Zkt
@[simp] lemma bosonicSeed_apply (n:ℕ) (p:B (R:=K) n):bosonicSeed (K:=K) n p=
   MvPolynomial.coeff (Zan.beta n)
     (Zan.alternant p):=by
 simp only [bosonicSeed,LinearMap.comp_apply,MvPolynomial.lcoeff_apply,
   Zan.alternantLinear_apply]
lemma ZhT (n:ℕ):
   fermionBasis (R:=K) n (∅:Finset (Fin (n*2)))=1:=by
 rw [fermionBasis,ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty:
   (∅:Finset (Fin (n*2))).card=0)]
 change ExteriorAlgebra.ιMulti K 0 _=1
 rw [ExteriorAlgebra.ιMulti_zero_apply]
lemma ZfQ (n:ℕ) (p:B (R:=K) n):
   dualSeed (K:=K) n (Zan.beta n) (p•superBasis (R:=K) n ∅)=
     bosonicSeed (K:=K) n p:=by
 rw [Zkb,TensorProduct.smul_tmul',smul_eq_mul,mul_one,ZhT,
   dualSeed_apply,bosonicProjection_tmul,map_one,MvPolynomial.C_1,mul_one,bosonicSeed_apply]
lemma ZcA (n:ℕ):
   Zez.Supported (superBasis (R:=K) n) ∅
     (dualSeed (K:=K) n (Zan.beta n)):=by
 intro W hW p
 have hne:W≠∅:=by
   intro he
   rw [he] at hW
   exact (lt_irrefl _) hW
 rw [Zkb,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
 exact ZgT n _ W (Finset.nonempty_iff_ne_empty.mpr hne) p
noncomputable def Zjc {n:ℕ} (S:Finset (Fin (n*2))):B (R:=K) n:=
 ∏k∈S,flagWeight (R:=K) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).1
lemma Zgc (n:ℕ) (z:A (R:=K) n):
 z∈Zjs (R:=K) n↔z∈relations (R:=K) n:=Iff.rfl
lemma ZaB (n:ℕ) (S:Finset (Fin (n*2))):
   ∃(F:Module.Dual K (A (R:=K) n)) (u:(B (R:=K) n)ˣ),
     (∀z∈relations (R:=K) n,F z=0)∧
     Zez.Supported (superBasis (R:=K) n) S F∧
     ∀p,F (p•superBasis (R:=K) n S)=bosonicSeed (K:=K) n ((u:B (R:=K) n)*Zjc (K:=K) S*p):=by
 simpa only [Zjc,Zgc] using
   (Zez.ZiK (superBasis (R:=K) n) (Zjs (R:=K) n)
     (bitOdd (R:=K) (n:=n)) (bitWeight (R:=K) (n:=n))
     (fun k => flagWeight (R:=K) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).1)
     (bitUnit (R:=K) (n:=n)) (bitOdd_basis (R:=K) (n:=n))
     (ZfB (R:=K) (n:=n)) (ZhG (R:=K) (n:=n))
     (fun k z hz => Zby (R:=K) k z hz)
     (dualSeed (K:=K) n (Zan.beta n)) (bosonicSeed (K:=K) n)
     (ZfP n _ (Zan.beta_sum n))
     (ZcA n) (ZfQ n) S)
end Zko
namespace ZbS
open ExteriorAlgebra Module
variable {R M ι:Type*} [CommRing R] [AddCommGroup M] [Module R M]
 [LinearOrder ι] [DecidableEq ι]
noncomputable def ZfJ (b:Basis ι R M) (T:Finset ι):M→ₗ[R] M:=
 b.constr R (fun j => if j∈T then b j else 0)
noncomputable def project (b:Basis ι R M) (T:Finset ι):
   ExteriorAlgebra R M→ₐ[R] ExteriorAlgebra R M:=
 ExteriorAlgebra.map (ZfJ b T)
lemma ZlX (b:Basis ι R M) (T:Finset ι) (j:ι):
   project b T (ExteriorAlgebra.ι R (b j))=
     if j∈T then ExteriorAlgebra.ι R (b j) else 0:=by
 rw [project,ExteriorAlgebra.map_apply_ι,ZfJ,Basis.constr_basis]
 split_ifs <;> simp
lemma basis_empty (b:Basis ι R M):b.ExteriorAlgebra (∅:Finset ι)=1:=by
 rw [ExteriorAlgebra.basis_apply_ofCard b (Finset.card_empty:(∅:Finset ι).card=0)]
 change ExteriorAlgebra.ιMulti R 0 _=1
 rw [ExteriorAlgebra.ιMulti_zero_apply]
lemma ZmL (b:Basis ι R M) (T U:Finset ι):
   project b T (b.ExteriorAlgebra U)=if U⊆T then b.ExteriorAlgebra U else 0:=by
 classical
 induction U using Finset.induction_on with
 | empty => simp only [basis_empty,map_one,Finset.empty_subset,if_true]
 | @insert j U hj ih =>
   obtain ⟨u,hu⟩:=Zbx.basis_factor b (insert j U) j
     (Finset.mem_insert_self j U)
   rw [Finset.erase_insert hj] at hu
   rw [hu,Units.smul_def,map_zsmul,map_mul,ZlX,ih]
   by_cases hjT:j∈T <;> by_cases hUT:U⊆T <;>
     simp [hjT,hUT,Finset.insert_subset_iff,Units.smul_def]
end ZbS
namespace ZcX
open Set Colex
variable {R A ι:Type*} [CommRing R] [Ring A] [Algebra R A]
 [LinearOrder ι] [DecidableEq ι]
end ZcX
namespace Zkp
variable {R A G H:Type*} [CommRing R] [Ring A] [Algebra R A]
lemma ZmP (aug:A→ₐ[R] R) (act:G→H→A→ₐ[R] A)
   (q a:A) (hq:q∈relations aug act):q*a∈relations aug act:=by
 have hle:relations aug act≤(relations aug act).comap (LinearMap.mulRight R a):=by
   apply Submodule.span_le.mpr
   rintro z ⟨u,v,f,hf,hi,rfl⟩
   change (u*f*v)*a∈relations aug act
   simpa only [mul_assoc] using Zmn aug act u (v*a) f hf hi
 exact hle hq
end Zkp
namespace Zko
open scoped TensorProduct
variable {R:Type*} [CommRing R]
noncomputable def superProject (n:ℕ) (T:Finset (Fin (n*2))):
   A (R:=R) n→ₐ[B (R:=R) n] A (R:=R) n:=
 {(D5a.map (AlgHom.id R (B (R:=R) n))
     (ZbS.project (vectorBasis (R:=R) n) T)).toRingHom with
   commutes':=by
     intro p
     change D5a.map (AlgHom.id R (B (R:=R) n))
       (ZbS.project (vectorBasis (R:=R) n) T)
       (algebraMap (B (R:=R) n) (A (R:=R) n) p)=algebraMap (B (R:=R) n) (A (R:=R) n) p
     simp only [D5a.algebraMap_apply,D5a.map_tmul,
       AlgHom.id_apply,map_one,Algebra.algebraMap_self,RingHom.id_apply]}
lemma Zjg (n:ℕ) (T:Finset (Fin (n*2))) (p:B (R:=R) n)
   (w:ExteriorAlgebra R (V (R:=R) n)):
   superProject (R:=R) n T (p ⊗ₜ[R] w)=
     p ⊗ₜ[R] ZbS.project (vectorBasis (R:=R) n) T w:=by
 rfl
set_option maxHeartbeats 800000 in
lemma Zik (n:ℕ) (T U:Finset (Fin (n*2))):
   superProject (R:=R) n T (superBasis (R:=R) n U)=
     if U⊆T then superBasis (R:=R) n U else 0:=by
 have he:=ZbS.ZmL (vectorBasis (R:=R) n) T U
 change ZbS.project (vectorBasis (R:=R) n) T
   (fermionBasis (R:=R) n U)=if U⊆T then fermionBasis (R:=R) n U else 0 at he
 rw [Zkb,Zjg,he]
 split_ifs <;> simp only [Zkb,TensorProduct.tmul_zero]
lemma Zhu (n:ℕ) (S T:Finset (Fin (n*2))) (hST:¬Disjoint S T):
   superBasis (R:=R) n S*superBasis (R:=R) n T=0:=by
 have he:fermionBasis (R:=R) n S*fermionBasis (R:=R) n T=0:=
   ExteriorAlgebra.basis_mul_of_not_disjoint (vectorBasis (R:=R) n) ⟨S,rfl⟩ ⟨T,rfl⟩ hST
 rw [Zkb,Zkb,D5a.tmul_mul_tmul,one_mul,he,
   TensorProduct.tmul_zero]
lemma Zhs (n:ℕ) (S T:Finset (Fin (n*2))):
   superBasis (R:=R) n S*superBasis (R:=R) n T∈
     Submodule.span (B (R:=R) n) {superBasis (R:=R) n (S∪T)}:=by
 classical
 by_cases hST:Disjoint S T
 · let ss:Set.powersetCard (Fin (n*2)) S.card:=⟨S,rfl⟩
   let tt:Set.powersetCard (Fin (n*2)) T.card:=⟨T,rfl⟩
   let u:ℤˣ:=(Set.powersetCard.permOfDisjoint (s:=ss) (t:=tt) hST).sign
   have he:=ExteriorAlgebra.basis_mul_of_disjoint (vectorBasis (R:=R) n) ss tt hST
   change fermionBasis (R:=R) n S*fermionBasis (R:=R) n T=
     u•fermionBasis (R:=R) n (S.disjUnion T hST) at he
   rw [Finset.disjUnion_eq_union] at he
   have hs:superBasis (R:=R) n S*superBasis (R:=R) n T=
       (u:ℤ)•superBasis (R:=R) n (S∪T):=by
     rw [Zkb,Zkb,D5a.tmul_mul_tmul,one_mul,
       he,Zkb,Units.smul_def]
     exact map_zsmul (TensorProduct.mk R (B (R:=R) n) (ExteriorAlgebra R (V (R:=R) n)) 1) _ _
   rw [hs]
   exact (Submodule.span (B (R:=R) n) {superBasis (R:=R) n (S∪T)}).toAddSubgroup.zsmul_mem
     (Submodule.subset_span (Set.mem_singleton _)) _
 · rw [Zhu n S T hST]
   exact Submodule.zero_mem _
end Zko
namespace Zey
variable {R A B:Type*} [CommRing R] [Ring A] [Algebra R A]
 [Ring B] [Algebra R B]
structure Data where
 parity:A→ₐ[R] A
 parity_sq:∀a,parity (parity a)=a
 theta:A→ₗ[R] A
 psi:A→ₗ[R] A
 theta_mul:∀a b,theta (a*b)=theta a*b+parity a*theta b
 psi_mul:∀a b,psi (a*b)=psi a*b+parity a*psi b
 theta_parity:∀a,theta (parity a)=-parity (theta a)
 project:A→ₐ[R] B
 targetParity:B→ₐ[R] B
 parity_project:∀a,project (parity a)=targetParity (project a)
namespace Data
variable (d:Data (R:=R) (A:=A) (B:=B))
def ZeroJet (a:A):Prop:=
 d.project a=0∧d.project (d.theta a)=0∧d.project (d.psi a)=0
noncomputable def mixed:A→ₗ[R] B:=
 d.project.toLinearMap.comp (d.theta.comp d.psi)
lemma mixed_mul (a b:A):
   d.mixed (a*b)=d.mixed a*d.project b+
     d.targetParity (d.project (d.psi a))*d.project (d.theta b)-
     d.targetParity (d.project (d.theta a))*d.project (d.psi b)+
     d.project a*d.mixed b:=by
 change d.project (d.theta (d.psi (a*b)))=_
 rw [d.psi_mul,map_add,d.theta_mul,d.theta_mul,d.theta_parity,d.parity_sq]
 simp only [map_add,map_sub,map_mul,map_neg,d.parity_project,neg_mul,
   mixed,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
 abel
lemma zeroJet_zero:d.ZeroJet 0:=by
 simp only [ZeroJet,map_zero,and_self]
lemma zeroJet_add {a b:A} (ha:d.ZeroJet a) (hb:d.ZeroJet b):d.ZeroJet (a+b):=by
 rcases ha with ⟨ha,haT,haP⟩
 rcases hb with ⟨hb,hbT,hbP⟩
 simp only [ZeroJet,map_add,ha,hb,haT,hbT,haP,hbP,zero_add,and_self]
lemma Zke {a:A} (ha:d.ZeroJet a) (b:A):d.ZeroJet (a*b):=by
 rcases ha with ⟨ha,haT,haP⟩
 constructor
 · simp only [map_mul,ha,zero_mul]
 constructor
 · rw [d.theta_mul]
   simp only [map_add,map_mul,d.parity_project,ha,haT,map_zero,zero_mul,zero_add]
 · rw [d.psi_mul]
   simp only [map_add,map_mul,d.parity_project,ha,haP,map_zero,zero_mul,zero_add]
lemma Zjm {b:A} (hb:d.ZeroJet b) (a:A):d.ZeroJet (a*b):=by
 rcases hb with ⟨hb,hbT,hbP⟩
 constructor
 · simp only [map_mul,hb,mul_zero]
 constructor
 · rw [d.theta_mul]
   simp only [map_add,map_mul,hb,hbT,mul_zero,zero_add]
 · rw [d.psi_mul]
   simp only [map_add,map_mul,hb,hbP,mul_zero,zero_add]
lemma ZlG {a:A} (ha:d.ZeroJet a) (b:A):
   d.mixed (a*b)=d.mixed a*d.project b:=by
 rw [d.mixed_mul]
 rcases ha with ⟨ha,haT,haP⟩
 simp only [ha,haT,haP,map_zero,zero_mul,add_zero,sub_zero]
lemma ZkS {b:A} (hb:d.ZeroJet b) (a:A):
   d.mixed (a*b)=d.project a*d.mixed b:=by
 rw [d.mixed_mul]
 rcases hb with ⟨hb,hbT,hbP⟩
 simp only [hb,hbT,hbP,mul_zero,zero_add,sub_zero]
lemma Zfg (u v:A) (k:ℕ):
   (u+v)^(k+1)-u^(k+1)=((u+v)^k-u^k)*(u+v)+u^k*v:=by
 rw [pow_succ,pow_succ]
 noncomm_ring
lemma ZcO (u v:A) (hv:d.ZeroJet v) (k:ℕ):
   d.ZeroJet ((u+v)^k-u^k):=by
 induction k with
 | zero => simpa only [pow_zero,sub_self] using d.zeroJet_zero
 | succ k ih =>
   rw [Zfg]
   exact d.zeroJet_add (d.Zke ih (u+v)) (d.Zjm hv (u^k))
lemma Zbr (u v:A) (hv:d.ZeroJet v) (k:ℕ):
   d.mixed ((u+v)^(k+1)-u^(k+1))=
     d.mixed ((u+v)^k-u^k)*d.project u+d.project u^k*d.mixed v:=by
 rw [Zfg,map_add,
   d.ZlG (d.ZcO u v hv k),d.ZkS hv]
 rw [map_add,hv.1,add_zero,map_pow]
lemma ZbI (u v:A):
   d.mixed ((u+v)^1-u^1)=d.mixed v:=by
 simp only [pow_one,add_sub_cancel_left]
lemma Zeh (u v:A) (hv:d.ZeroJet v)
   (hc:Commute (d.mixed v) (d.project u)) (k:ℕ):
   d.mixed ((u+v)^(k+1)-u^(k+1))=(k+1)•(d.project u^k*d.mixed v):=by
 induction k with
 | zero =>
   simpa only [Nat.zero_add,pow_zero,one_mul,one_nsmul] using d.ZbI u v
 | succ k ih =>
   rw [d.Zbr u v hv (k+1),ih]
   simp only [nsmul_eq_mul]
   have hh:(d.project u^k*d.mixed v)*d.project u=
       d.project u^(k+1)*d.mixed v:=by
     rw [mul_assoc,hc.eq,pow_succ,mul_assoc]
   rw [mul_assoc ((k+1:ℕ):B),hh]
   simp only [Nat.cast_add,Nat.cast_one]
   noncomm_ring
lemma ZaD (u v h:A) (hv:d.ZeroJet v)
   (hc:Commute (d.mixed v) (d.project u)) (k:ℕ):
   d.mixed (((u+v)^(k+1)-u^(k+1))*h)=
     (k+1)•(d.project u^k*d.mixed v*d.project h):=by
 rw [d.ZlG (d.ZcO u v hv (k+1)),
   d.Zeh u v hv hc k]
 simp only [nsmul_eq_mul,mul_assoc]
end Data
end Zey
namespace Zey
variable {R A B:Type*} [CommRing R] [Ring A] [Algebra R A]
 [Ring B] [Algebra R B]
noncomputable def seriesLinear (L:A→ₗ[R] B):D5P A→ₗ[R] D5P B where
 toFun f:=D5P.mk (fun k => L (D5P.coeff k f))
 map_add' f g:=by ext k; simp only [D5P.coeff_mk,map_add]
 map_smul' r f:=by ext k; simp only [D5P.coeff_mk,D5P.coeff_smul,map_smul,RingHom.id_apply]
@[simp] lemma seriesLinear_coeff (L:A→ₗ[R] B) (f:D5P A) (k:ℕ):
   D5P.coeff k (seriesLinear L f)=L (D5P.coeff k f):=
 by
   change D5P.coeff k (D5P.mk (fun j => L (D5P.coeff j f)))=_
   exact D5P.coeff_mk k _
@[simp] lemma mapAlgHom_coeff (f:A→ₐ[R] B) (p:D5P A) (k:ℕ):
   D5P.coeff k (D5P.mapAlgHom f p)=f (D5P.coeff k p):=by
 rw [D5P.mapAlgHom_apply,D5P.coeff_map]
 rfl
noncomputable def Data.series (d:Data (R:=R) (A:=A) (B:=B)):
   Data (R:=R) (A:=D5P A) (B:=D5P B) where
 parity:=D5P.mapAlgHom d.parity
 parity_sq a:=by
   ext k
   simp only [mapAlgHom_coeff,d.parity_sq]
 theta:=seriesLinear d.theta
 psi:=seriesLinear d.psi
 theta_mul a b:=by
   ext k
   simp only [seriesLinear_coeff,D5P.coeff_mul,map_add,map_sum,d.theta_mul,
     mapAlgHom_coeff,Finset.sum_add_distrib]
 psi_mul a b:=by
   ext k
   simp only [seriesLinear_coeff,D5P.coeff_mul,map_add,map_sum,d.psi_mul,
     mapAlgHom_coeff,Finset.sum_add_distrib]
 theta_parity a:=by
   ext k
   simp only [seriesLinear_coeff,mapAlgHom_coeff,map_neg,d.theta_parity]
 project:=D5P.mapAlgHom d.project
 targetParity:=D5P.mapAlgHom d.targetParity
 parity_project a:=by
   ext k
   simp only [mapAlgHom_coeff,d.parity_project]
lemma Zic (d:Data (R:=R) (A:=A) (B:=B))
   (f:D5P A) (k:ℕ):
   D5P.coeff k (d.series.mixed f)=d.mixed (D5P.coeff k f):=by
 simp only [Data.mixed,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Data.series,
   mapAlgHom_coeff,seriesLinear_coeff]
end Zey
namespace Zhz
variable {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
lemma ZiG (d:Module.Dual R M) (a:ExteriorAlgebra R M):
   CliffordAlgebra.contractLeft d (CliffordAlgebra.involute a)=
     -CliffordAlgebra.involute (CliffordAlgebra.contractLeft d a):=by
 induction a using CliffordAlgebra.left_induction with
 | algebraMap r => simp only [AlgHom.commutes,CliffordAlgebra.contractLeft_algebraMap,map_zero,neg_zero]
 | add a b ha hb => simp only [map_add,ha,hb,neg_add]
 | ι_mul v a ih =>
   simp only [map_mul,CliffordAlgebra.involute_ι,neg_mul,map_neg,
     CliffordAlgebra.contractLeft_ι_mul,ih,map_sub,map_smul,mul_neg,neg_neg]
end Zhz
namespace Zjo
open scoped TensorProduct
variable {R B M:Type*} [CommRing R] [CommRing B] [Algebra R B]
 [AddCommGroup M] [Module R M]
lemma ZmD (a:B ⊗[R] ExteriorAlgebra R M):parity (parity a)=a:=by
 induction a using TensorProduct.induction_on with
 | zero => simp only [map_zero]
 | add a b ha hb => simp only [map_add,ha,hb]
 | tmul p a => simp only [parity_tmul,CliffordAlgebra.involute_involute]
lemma Zlf (b:B) (d:Module.Dual R M)
   (a:B ⊗[R] ExteriorAlgebra R M):
   weighted b d (parity a)=-parity (weighted b d a):=by
 induction a using TensorProduct.induction_on with
 | zero => simp only [map_zero,neg_zero]
 | add a b ha hb => simp only [map_add,ha,hb,neg_add]
 | tmul p a =>
   simp only [parity_tmul,weighted_tmul,Zhz.ZiG,
     TensorProduct.tmul_neg]
end Zjo
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
lemma odd_parity (n:ℕ) (t:Fin 2) (a:A (R:=R) n):
   odd (R:=R) n t (Zjo.parity a)=
     -Zjo.parity (odd (R:=R) n t a):=by
 simp only [odd,LinearMap.sum_apply,Zjo.Zlf,
   map_sum,Finset.sum_neg_distrib]
lemma Zhv (n:ℕ) (T:Finset (Fin (n*2))) (a:A (R:=R) n):
   superProject (R:=R) n T (Zjo.parity a)=
     Zjo.parity (superProject (R:=R) n T a):=by
 induction a using TensorProduct.induction_on with
 | zero => simp only [map_zero]
 | add a b ha hb => simp only [map_add,ha,hb]
 | tmul p a =>
   simp only [Zjo.parity_tmul,Zjg,
     ZbS.project,Zhz.map_involute]
noncomputable def ZlY (n:ℕ) (T:Finset (Fin (n*2))):
   Zey.Data (R:=R) (A:=A (R:=R) n) (B:=A (R:=R) n) where
 parity:=Zjo.parity
 parity_sq:=Zjo.ZmD
 theta:=odd n 0
 psi:=odd n 1
 theta_mul:=odd_mul n 0
 psi_mul:=odd_mul n 1
 theta_parity:=odd_parity n 0
 project:=(superProject (R:=R) n T).restrictScalars R
 targetParity:=Zjo.parity
 parity_project:=Zhv n T
end Zko
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def atom (n:ℕ) (i:Fin n) (t:Fin 2):A (R:=R) n:=
 (1:B (R:=R) n) ⊗ₜ[R] ExteriorAlgebra.ι R (vector i t)
lemma odd_atom (n:ℕ) (i:Fin n) (t u:Fin 2):
   odd (R:=R) n t (atom (R:=R) n i u)=
     if t=u then (MvPolynomial.X i:B (R:=R) n) ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n)) else 0:=by
 classical
 have he (j:Fin n):
     CliffordAlgebra.contractLeft (LinearMap.proj (j,t):V (R:=R) n→ₗ[R] R)
       (ExteriorAlgebra.ι R (vector (R:=R) i u))=
         if j=i∧t=u then 1 else 0:=by
   rw [CliffordAlgebra.contractLeft_ι]
   simp [vector,LinearMap.proj_apply,Pi.single_apply,Prod.mk.injEq,eq_comm]
 simp only [odd,LinearMap.sum_apply,atom,Zjo.weighted_tmul,one_mul,he]
 by_cases htu:t=u
 · rw [if_pos htu,Finset.sum_eq_single i]
   · simp only [htu,and_self,if_true,mul_one]
   · intro j hj hji
     simp only [hji,false_and,if_false,TensorProduct.tmul_zero]
   · simp
 · rw [if_neg htu]
   apply Finset.sum_eq_zero
   intro j hj
   simp only [htu,and_false,if_false,TensorProduct.tmul_zero]
lemma Zhw (n:ℕ) (b p:B (R:=R) n)
   (d:Module.Dual R (V (R:=R) n)) (a:A (R:=R) n):
   Zjo.weighted b d (p•a)=p•Zjo.weighted b d a:=by
 induction a using TensorProduct.induction_on with
 | zero => simp only [smul_zero,map_zero]
 | add a a' ha ha' => simp only [smul_add,map_add,ha,ha']
 | tmul q w =>
   simp only [TensorProduct.smul_tmul',Zjo.weighted_tmul,smul_eq_mul]
   congr 1
   ring
lemma ZlO (n:ℕ) (t:Fin 2) (p:B (R:=R) n) (a:A (R:=R) n):
   odd (R:=R) n t (p•a)=p•odd (R:=R) n t a:=by
 simp only [odd,LinearMap.sum_apply,Zhw,Finset.smul_sum]
lemma parity_atom (n:ℕ) (i:Fin n) (t:Fin 2):
   Zjo.parity (atom (R:=R) n i t)=-atom (R:=R) n i t:=by
 simp only [atom,Zjo.parity_tmul,CliffordAlgebra.involute_ι,
   TensorProduct.tmul_neg]
lemma ZiD (n:ℕ) (i:Fin n):
   (centralDelta (R:=R) i:A (R:=R) n)=atom (R:=R) n i 0*atom (R:=R) n i 1:=by
 simp only [atom,D5a.tmul_mul_tmul,one_mul]
 rfl
lemma ZkU (n:ℕ) (i:Fin n):
   odd (R:=R) n 0 (centralDelta (R:=R) i:A (R:=R) n)=
     (MvPolynomial.X i:B (R:=R) n)•atom (R:=R) n i 1:=by
 rw [ZiD,odd_mul,odd_atom,odd_atom]
 simp only [show (0:Fin 2)≠1 by decide,if_false,mul_zero,add_zero,if_pos rfl,if_true]
 rw [Zmk]
lemma ZmA (n:ℕ) (i:Fin n):
   odd (R:=R) n 1 (centralDelta (R:=R) i:A (R:=R) n)=
     -(MvPolynomial.X i:B (R:=R) n)•atom (R:=R) n i 0:=by
 rw [ZiD,odd_mul,odd_atom,odd_atom,parity_atom]
 simp only [show (1:Fin 2)≠0 by decide,if_false,zero_mul,zero_add,if_pos rfl,if_true]
 simp only [atom,D5a.tmul_mul_tmul,one_mul,mul_one,neg_mul,
   TensorProduct.smul_tmul',smul_eq_mul,neg_smul,TensorProduct.neg_tmul]
lemma mixed_delta (n:ℕ) (i:Fin n):
   odd (R:=R) n 0 (odd (R:=R) n 1 (centralDelta (R:=R) i:A (R:=R) n))=
     -(((MvPolynomial.X i:B (R:=R) n)^2) ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n))):=by
 rw [ZmA,ZlO,odd_atom]
 simp only [if_pos rfl,if_true,TensorProduct.smul_tmul',smul_eq_mul,neg_mul,←pow_two,
   TensorProduct.neg_tmul]
lemma Zfs (n:ℕ) (i:Fin n) (t:Fin 2):
   vector (R:=R) i t=vectorBasis (R:=R) n (finProdFinEquiv (i,t)):=by
 simp only [vectorBasis,Module.Basis.reindex_apply,Equiv.symm_apply_apply,
   Pi.basisFun_apply,vector]
lemma Zjf (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n) (t:Fin 2):
   superProject (R:=R) n T (atom (R:=R) n i t)=
     if finProdFinEquiv (i,t)∈T then atom (R:=R) n i t else 0:=by
 rw [atom,Zjg,Zfs,
   ZbS.ZlX]
 split_ifs <;> simp only [atom,Zfs,TensorProduct.tmul_zero]
lemma Zna (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T)
   (hp:finProdFinEquiv (i,(1:Fin 2))∉T):
   (ZlY (R:=R) n T).ZeroJet (centralDelta (R:=R) i:A (R:=R) n):=by
 change superProject (R:=R) n T (centralDelta (R:=R) i:A (R:=R) n)=0∧
   superProject (R:=R) n T (odd (R:=R) n 0 (centralDelta (R:=R) i:A (R:=R) n))=0∧
   superProject (R:=R) n T (odd (R:=R) n 1 (centralDelta (R:=R) i:A (R:=R) n))=0
 constructor
 · rw [ZiD,map_mul,Zjf,if_neg ht,zero_mul]
 constructor
 · rw [ZkU,map_smul,Zjf,if_neg hp,smul_zero]
 · rw [ZmA,map_smul,Zjf,if_neg ht,smul_zero]
lemma Zfl (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n):
   (ZlY (R:=R) n T).mixed (centralDelta (R:=R) i:A (R:=R) n)=
     -(((MvPolynomial.X i:B (R:=R) n)^2) ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n))):=by
 change superProject (R:=R) n T (odd (R:=R) n 0
   (odd (R:=R) n 1 (centralDelta (R:=R) i:A (R:=R) n)))=_
 rw [mixed_delta,map_neg,Zjg,map_one]
end Zko
namespace Zey.Data
variable {R A B:Type*} [CommRing R] [Ring A] [Algebra R A]
 [Ring B] [Algebra R B] (d:Zey.Data (R:=R) (A:=A) (B:=B))
lemma zeroJet_sum {ι:Type*} (S:Finset ι) (f:ι→A)
   (hf:∀i∈S,d.ZeroJet (f i)):d.ZeroJet (∑i∈S,f i):=by
 classical
 induction S using Finset.induction_on with
 | empty => simpa only [Finset.sum_empty] using d.zeroJet_zero
 | @insert i S hi ih =>
   rw [Finset.sum_insert hi]
   exact d.zeroJet_add (hf i (Finset.mem_insert_self i S))
     (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
lemma Zip (f:D5P A):
   d.series.ZeroJet f↔∀k,d.ZeroJet (D5P.coeff k f):=by
 constructor
 · rintro ⟨h0,hT,hP⟩ k
   refine ⟨?_,?_,?_⟩
   · have h:=congrArg (D5P.coeff k) h0
     simpa only [Zey.mapAlgHom_coeff,map_zero,Data.series] using h
   · have h:=congrArg (D5P.coeff k) hT
     simpa only [Zey.mapAlgHom_coeff,
       Zey.seriesLinear_coeff,map_zero,Data.series] using h
   · have h:=congrArg (D5P.coeff k) hP
     simpa only [Zey.mapAlgHom_coeff,
       Zey.seriesLinear_coeff,map_zero,Data.series] using h
 · intro h
   refine ⟨?_,?_,?_⟩ <;> apply D5P.ext <;> intro k
   · simpa only [Data.series,Zey.mapAlgHom_coeff,map_zero] using (h k).1
   · simpa only [Data.series,Zey.mapAlgHom_coeff,
       Zey.seriesLinear_coeff,map_zero] using (h k).2.1
   · simpa only [Data.series,Zey.mapAlgHom_coeff,
       Zey.seriesLinear_coeff,map_zero] using (h k).2.2
end Zey.Data
namespace Zko
open scoped BigOperators TensorProduct
variable {R:Type*} [CommRing R]
lemma Zco (n:ℕ) (T:Finset (Fin (n*2)))
   (p:B (R:=R) n) (a:A (R:=R) n):
   (ZlY (R:=R) n T).mixed (p•a)=
     p•(ZlY (R:=R) n T).mixed a:=by
 change superProject (R:=R) n T (odd (R:=R) n 0 (odd (R:=R) n 1 (p•a)))=_
 rw [ZlO,ZlO,map_smul]
 rfl
lemma zeroJet_smul (n:ℕ) (T:Finset (Fin (n*2)))
   (p:B (R:=R) n) (a:A (R:=R) n)
   (ha:(ZlY (R:=R) n T).ZeroJet a):
   (ZlY (R:=R) n T).ZeroJet (p•a):=by
 change superProject (R:=R) n T a=0∧
   superProject (R:=R) n T (odd (R:=R) n 0 a)=0∧
   superProject (R:=R) n T (odd (R:=R) n 1 a)=0 at ha
 change superProject (R:=R) n T (p•a)=0∧
   superProject (R:=R) n T (odd (R:=R) n 0 (p•a))=0∧
   superProject (R:=R) n T (odd (R:=R) n 1 (p•a))=0
 refine ⟨?_,?_,?_⟩
 · rw [map_smul,ha.1,smul_zero]
 · rw [ZlO,map_smul,ha.2.1,smul_zero]
 · rw [ZlO,map_smul,ha.2.2,smul_zero]
noncomputable def Zkx (n:ℕ):
   D5P (Subalgebra.center R (A (R:=R) n))→+*D5P (A (R:=R) n):=
 D5P.map (Subalgebra.center R (A (R:=R) n)).val.toRingHom
noncomputable def Zit (n:ℕ) (S:Finset (Fin n)):
   D5P (A (R:=R) n):=
 Zkx (R:=R) n (ZdJ.gammaSeries S
   (centralY (R:=R)) (centralDelta (R:=R)))
lemma ZhI (n:ℕ) (i:Fin n) (r:ℕ) (a:A (R:=R) n):
   ((centralY (R:=R) i:A (R:=R) n)^r)*a=
     ((MvPolynomial.X i:B (R:=R) n)^2)^r•a:=by
 change (((MvPolynomial.X i:B (R:=R) n)^2) ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n)))^r*a=_
 rw [D5a.tmul_pow,one_pow,←Zmk]
lemma ZcY (n:ℕ) (S:Finset (Fin n)) (r:ℕ):
   D5P.coeff r (Zit (R:=R) n S)=
     ∑i∈S,((MvPolynomial.X i:B (R:=R) n)^2)^r•
       (centralDelta (R:=R) i:A (R:=R) n):=by
 change (Subalgebra.center R (A (R:=R) n)).val.toRingHom
   (D5P.coeff r (ZdJ.gammaSeries S
     (centralY (R:=R)) (centralDelta (R:=R))))=_
 have he:=ZdJ.ZiN
   (R:=Subalgebra.center R (A (R:=R) n)) S
   (centralY (R:=R)) (centralDelta (R:=R)) r
 have he':=congrArg (Subalgebra.center R (A (R:=R) n)).val.toRingHom he
 refine he'.trans ?_
 unfold ZdJ.moment
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 change ((centralY (R:=R) i:A (R:=R) n)^r)*
   (centralDelta (R:=R) i:A (R:=R) n)=_
 exact ZhI n i r _
lemma Zcr (n:ℕ) (T:Finset (Fin (n*2)))
   (L:Finset (Fin n))
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T):
   (ZlY (R:=R) n T).series.ZeroJet (Zit (R:=R) n L):=by
 rw [Zey.Data.Zip]
 intro k
 rw [ZcY]
 apply Zey.Data.zeroJet_sum
 intro i hi
 exact zeroJet_smul n T _ _ (Zna n T i (hL i hi 0) (hL i hi 1))
lemma ZcM (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n)
   (ht:finProdFinEquiv (i,(0:Fin 2))∈T)
   (hp:finProdFinEquiv (i,(1:Fin 2))∈T):
   superProject (R:=R) n T (centralDelta (R:=R) i:A (R:=R) n)=centralDelta (R:=R) i:=by
 rw [ZiD,map_mul,Zjf,Zjf,if_pos ht,if_pos hp]
lemma Zcm (n:ℕ) (T:Finset (Fin (n*2)))
   (P:Finset (Fin n))
   (hP:∀i∈P,∀t:Fin 2,finProdFinEquiv (i,t)∈T):
   (ZlY (R:=R) n T).series.project (Zit (R:=R) n P)=
     Zit (R:=R) n P:=by
 apply D5P.ext
 intro k
 change superProject (R:=R) n T
   (D5P.coeff k (Zit (R:=R) n P))=_
 rw [ZcY,map_sum]
 apply Finset.sum_congr rfl
 intro i hi
 change superProject (R:=R) n T (_•_)=_
 rw [map_smul,ZcM n T i (hP i hi 0) (hP i hi 1)]
noncomputable def Zlb (n:ℕ) (L:Finset (Fin n)):
   D5P (Subalgebra.center R (A (R:=R) n)):=
 ∑i∈L,D5P.C (centralY (R:=R) i)*
   ZdJ.geom (centralY (R:=R) i)
lemma Zdq (n:ℕ) (T:Finset (Fin (n*2))) (L:Finset (Fin n)):
   (ZlY (R:=R) n T).series.mixed (Zit (R:=R) n L)=
     -(Zkx (R:=R) n (Zlb (R:=R) n L)):=by
 apply D5P.ext
 intro k
 have ht:D5P.coeff k (Zlb (R:=R) n L)=
     ∑i∈L,centralY (R:=R) i^(k+1):=by
   simp only [Zlb,map_sum,D5P.coeff_C_mul,
     ZdJ.geom,D5P.coeff_mk]
   apply Finset.sum_congr rfl
   intro i hi
   exact (pow_succ' _ _).symm
 rw [Zey.Zic,ZcY,map_sum]
 simp only [Zco,Zfl,smul_neg,
   Finset.sum_neg_distrib]
 rw [map_neg]
 change-(∑i∈L,((MvPolynomial.X i:B (R:=R) n)^2)^k•
   (((MvPolynomial.X i:B (R:=R) n)^2) ⊗ₜ[R] (1:ExteriorAlgebra R (V (R:=R) n))))=
   -((Subalgebra.center R (A (R:=R) n)).val.toRingHom
     (D5P.coeff k (Zlb (R:=R) n L)))
 rw [ht,map_sum]
 apply congrArg Neg.neg
 apply Finset.sum_congr rfl
 intro i hi
 change _=((centralY (R:=R) i:A (R:=R) n)^(k+1))
 exact (ZhI (R:=R) n i k
   (centralY (R:=R) i:A (R:=R) n)).symm.trans (pow_succ _ _).symm
lemma Zhd (n:ℕ) (T:Finset (Fin (n*2)))
   (P L:Finset (Fin n))
   (hP:∀i∈P,∀t:Fin 2,finProdFinEquiv (i,t)∈T):
   Commute ((ZlY (R:=R) n T).series.mixed (Zit (R:=R) n L))
     ((ZlY (R:=R) n T).series.project (Zit (R:=R) n P)):=by
 rw [Zdq,Zcm n T P hP]
 unfold Zit
 change Commute (-(Zkx (R:=R) n _)) (Zkx (R:=R) n _)
 have hc:Commute
     (Zkx (R:=R) n (Zlb (R:=R) n L))
     (Zkx (R:=R) n (ZdJ.gammaSeries P
       (centralY (R:=R)) (centralDelta (R:=R)))):=by
   show _*_=_*_
   rw [←map_mul,←map_mul,mul_comm]
 exact hc.neg_left
lemma ZcZ (n:ℕ) (T:Finset (Fin (n*2)))
   (P L:Finset (Fin n))
   (hP:∀i∈P,∀t:Fin 2,finProdFinEquiv (i,t)∈T)
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (H:D5P (A (R:=R) n)) (k:ℕ):
   (ZlY (R:=R) n T).series.mixed
     (((Zit (R:=R) n P+Zit (R:=R) n L)^(k+1)-
       Zit (R:=R) n P^(k+1))*H)=
     (k+1)•(Zit (R:=R) n P^k*
       (-(Zkx (R:=R) n (Zlb (R:=R) n L)))*
       (ZlY (R:=R) n T).series.project H):=by
 have he:=Zey.Data.ZaD
   (R:=R) (A:=D5P (A (R:=R) n)) (B:=D5P (A (R:=R) n))
   (ZlY (R:=R) n T).series
   (Zit (R:=R) n P) (Zit (R:=R) n L) H
   (Zcr (R:=R) n T L hL)
   (Zhd (R:=R) n T P L hP) k
 simpa only [Zcm (R:=R) n T P hP,
   Zdq (R:=R) n T L] using he
end Zko
namespace ZcX
open Set Colex
variable {R A ι:Type*} [CommRing R] [Ring A] [Algebra R A]
 [LinearOrder ι] [DecidableEq ι]
lemma Zca (b:Module.Basis (Finset ι) R A)
   (pi:A→ₗ[R] A) (T:Finset ι)
   (hpi:∀U,pi (b U)=if U⊆T then b U else 0)
   (S:Finset ι) (hcut:∀a∈S,∀j,j∉T→a<j) (z:A):
   z-pi z∈higher b S:=by
 classical
 have hz:z∈Submodule.span R (Set.range b):=by rw [b.span_eq];trivial
 induction hz using Submodule.span_induction with
 | mem x hx =>
   obtain ⟨U,rfl⟩:=hx
   rw [hpi]
   by_cases hU:U⊆T
   · rw [if_pos hU,sub_self]
     exact Submodule.zero_mem _
   · rw [if_neg hU,sub_zero]
     obtain ⟨j,hjU,hjT⟩:=Finset.not_subset.mp hU
     have hjS:j∉S:=fun h => (lt_irrefl j) (hcut j h j hjT)
     have hlt:=Znb.Zfq S U j hjU hjS
       (fun a ha hau => hcut a ha j hjT)
     exact Submodule.subset_span ⟨U,hlt,rfl⟩
 | zero => simp only [map_zero,sub_zero];exact Submodule.zero_mem _
 | add x y hx hy ihx ihy =>
   rw [map_add,add_sub_add_comm]
   exact Submodule.add_mem _ ihx ihy
 | smul r x hx ih =>
   rw [map_smul,←smul_sub]
   exact Submodule.smul_mem _ r ih
end ZcX
namespace Zko
variable {R:Type*} [CommRing R]
lemma ZgP (n:ℕ) (T P W:Finset (Fin (n*2)))
   (hcut:∀a∈P,∀j,j∉T→a<j) (hPW:Disjoint P W)
   (z:A (R:=R) n) (hz:z∈relations (R:=R) n):
   superProject (R:=R) n T z*superBasis (R:=R) n W∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) (P∪W):=by
 have hd:=ZcX.Zca (superBasis (R:=R) n)
   (superProject (R:=R) n T).toLinearMap T (Zik (R:=R) n T) P hcut z
 have hs:=ZcX.Zmp (superBasis (R:=R) n)
   (Zhu (R:=R) n) (Zhs (R:=R) n) P W hPW _ hd
 have hzW:z*superBasis (R:=R) n W∈Zjs (R:=R) n:=
   Zkp.ZmP (constantTerm (R:=R) n)
     (fun sigma s => signedAction (R:=R) sigma s) _ _ hz
 have he:superProject (R:=R) n T z*superBasis (R:=R) n W=
     z*superBasis (R:=R) n W-(z-superProject (R:=R) n T z)*superBasis (R:=R) n W:=by
   rw [sub_mul]
   abel
 rw [he]
 exact Submodule.sub_mem _ (Submodule.mem_sup_left hzW) (Submodule.mem_sup_right hs)
lemma ZbZ (n:ℕ) (T P W:Finset (Fin (n*2)))
   (hcut:∀a∈P,∀j,j∉T→a<j) (hPW:Disjoint P W)
   (z:A (R:=R) n) (hz:z∈relations (R:=R) n):
   (ZlY (R:=R) n T).mixed z*superBasis (R:=R) n W∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) (P∪W):=by
 exact ZgP (R:=R) n T P W hcut hPW
   (odd (R:=R) n 0 (odd (R:=R) n 1 z))
   (Zdu (R:=R) n 0 _ (Zdu (R:=R) n 1 _ hz))
end Zko
namespace ZcX
open Set Colex
variable {R A ι:Type*} [CommRing R] [Ring A] [Algebra R A]
 [LinearOrder ι] [DecidableEq ι]
lemma ZjG (b:Module.Basis (Finset ι) R A)
   (hprod:∀s t:Finset ι,b s*b t∈Submodule.span R {b (s∪t)})
   (S W:Finset ι) (z:A) (hz:z∈higher b S):z*b W∈higher b S:=by
 have hle:higher b S≤(higher b S).comap (LinearMap.mulRight R (b W)):=by
   apply Submodule.span_le.mpr
   rintro a ⟨U,hSU,rfl⟩
   change b U*b W∈higher b S
   apply (Submodule.span_le.mpr ?_:Submodule.span R {b (U∪W)}≤higher b S) (hprod U W)
   rintro a (rfl:a=b (U∪W))
   apply Submodule.subset_span
   have hlt:toColex S<toColex (U∪W):=lt_of_lt_of_le hSU
     (Finset.Colex.toColex_le_toColex_of_subset (s:=U) (t:=U∪W) Finset.subset_union_left)
   exact ⟨U∪W,hlt,rfl⟩
 exact hle hz
lemma Zjr (b:Module.Basis (Finset ι) R A)
   (hprod:∀s t:Finset ι,b s*b t∈Submodule.span R {b (s∪t)})
   (S W:Finset ι) (z:A) (hz:z∈higher b S):b W*z∈higher b S:=by
 have hle:higher b S≤(higher b S).comap (LinearMap.mulLeft R (b W)):=by
   apply Submodule.span_le.mpr
   rintro a ⟨U,hSU,rfl⟩
   change b W*b U∈higher b S
   apply (Submodule.span_le.mpr ?_:Submodule.span R {b (W∪U)}≤higher b S) (hprod W U)
   rintro a (rfl:a=b (W∪U))
   apply Submodule.subset_span
   have hlt:toColex S<toColex (W∪U):=lt_of_lt_of_le hSU
     (Finset.Colex.toColex_le_toColex_of_subset (s:=U) (t:=W∪U) Finset.subset_union_right)
   exact ⟨W∪U,hlt,rfl⟩
 exact hle hz
lemma higher_mul (b:Module.Basis (Finset ι) R A)
   (hprod:∀s t:Finset ι,b s*b t∈Submodule.span R {b (s∪t)})
   (S:Finset ι) (z:A) (hz:z∈higher b S) (a:A):z*a∈higher b S:=by
 have ha:a∈Submodule.span R (Set.range b):=by rw [b.span_eq];trivial
 induction ha using Submodule.span_induction with
 | mem x hx => obtain ⟨W,rfl⟩:=hx;exact ZjG b hprod S W z hz
 | zero => rw [mul_zero];exact Submodule.zero_mem _
 | add x y hx hy ihx ihy => rw [mul_add];exact Submodule.add_mem _ ihx ihy
 | smul r x hx ih => rw [mul_smul_comm];exact Submodule.smul_mem _ r ih
lemma mul_higher (b:Module.Basis (Finset ι) R A)
   (hprod:∀s t:Finset ι,b s*b t∈Submodule.span R {b (s∪t)})
   (S:Finset ι) (z:A) (hz:z∈higher b S) (a:A):a*z∈higher b S:=by
 have ha:a∈Submodule.span R (Set.range b):=by rw [b.span_eq];trivial
 induction ha using Submodule.span_induction with
 | mem x hx => obtain ⟨W,rfl⟩:=hx;exact Zjr b hprod S W z hz
 | zero => rw [zero_mul];exact Submodule.zero_mem _
 | add x y hx hy ihx ihy => rw [add_mul];exact Submodule.add_mem _ ihx ihy
 | smul r x hx ih => rw [smul_mul_assoc];exact Submodule.smul_mem _ r ih
end ZcX
namespace Zko
variable {R:Type*} [CommRing R]
lemma ZiM (n:ℕ) (S:Finset (Fin (n*2))) (z:A (R:=R) n)
   (hz:z∈Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S)
   (a:A (R:=R) n):
   a*z∈Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S:=by
 obtain ⟨u,hu,v,hv,rfl⟩:=Submodule.mem_sup.mp hz
 rw [mul_add]
 exact Submodule.add_mem _
   (Submodule.mem_sup_left (Zkp.left_mul_mem (constantTerm (R:=R) n)
     (fun sigma s => signedAction (R:=R) sigma s) _ _ hu))
   (Submodule.mem_sup_right (ZcX.mul_higher (superBasis (R:=R) n)
     (Zhs (R:=R) n) S v hv a))
noncomputable def ZgV (n:ℕ) (S:Finset (Fin (n*2))) (H:A (R:=R) n):
   Ideal (Subalgebra.center R (A (R:=R) n)) where
 carrier:={c | (c:A (R:=R) n)*H∈Zjs (R:=R) n⊔
   ZcX.higher (superBasis (R:=R) n) S}
 zero_mem':=by
   change (0:A (R:=R) n)*H∈(Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S)
   rw [zero_mul]
   exact Submodule.zero_mem _
 add_mem':=by
   intro c d hc hd
   change ((c:A (R:=R) n)+(d:A (R:=R) n))*H∈(Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S)
   rw [add_mul]
   exact Submodule.add_mem _ hc hd
 smul_mem':=by
   intro c d hd
   change ((c:A (R:=R) n)*(d:A (R:=R) n))*H∈(Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S)
   rw [mul_assoc]
   exact ZiM (R:=R) n S _ hd (c:A (R:=R) n)
end Zko
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
lemma Zbm (n:ℕ) (S:Finset (Fin n)) (r:ℕ):
   D5P.coeff r (Zit (R:=R) n S)=
     (ZdJ.moment S (centralY (R:=R)) (centralDelta (R:=R)) r:
       Subalgebra.center R (A (R:=R) n)):=by
 change (Subalgebra.center R (A (R:=R) n)).val.toRingHom
   (D5P.coeff r (ZdJ.gammaSeries S
     (centralY (R:=R)) (centralDelta (R:=R))))=_
 exact congrArg (Subalgebra.center R (A (R:=R) n)).val.toRingHom
   (ZdJ.ZiN
     (R:=Subalgebra.center R (A (R:=R) n)) S (centralY (R:=R)) (centralDelta (R:=R)) r)
lemma ZN (n:ℕ) (S:Finset (Fin (n*2)))
   (H:A (R:=R) n):
   ZdO (R:=R) n H≤ZgV (R:=R) n S H:=by
 intro a ha
 exact Submodule.mem_sup_left ha
lemma ZcN (n:ℕ) (T S:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a<j) (L:Finset (Fin n))
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (H:A (R:=R) n) (r:ℕ):
   ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r∈
     ZgV (R:=R) n S H:=by
 have hp:superProject (R:=R) n T
     (ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r:
       Subalgebra.center R (A (R:=R) n))=0:=by
   have he:=congrArg (D5P.coeff r) (Zcr (R:=R) n T L hL).1
   change superProject (R:=R) n T
     (D5P.coeff r (Zit (R:=R) n L))=D5P.coeff r 0 at he
   simpa only [Zbm,map_zero] using he
 let z:A (R:=R) n:=
   (ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n))*H
 have hz:superProject (R:=R) n T z=0:=by
   dsimp [z]
   rw [map_mul,hp,zero_mul]
 have hd:=ZcX.Zca (superBasis (R:=R) n)
   (superProject (R:=R) n T).toLinearMap T (Zik (R:=R) n T) S hcut z
 change z∈Zjs (R:=R) n⊔_
 change z-superProject (R:=R) n T z∈ZcX.higher (superBasis (R:=R) n) S at hd
 rw [hz,sub_zero] at hd
 exact Submodule.mem_sup_right hd
lemma Zeb {n:ℕ} (T S:Finset (Fin (n*2)))
   (hseg:∀a∈S,∀j,j∉T→a<j) (H:A (R:=R) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=R) i:A (R:=R) n)*H=0)
   (hLater:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (h:ℕ) (hbound:P.card<h+D.card):
   D5P.coeff h (ZdJ.denominator P (centralY (R:=R))*
     ZdJ.gammaSeries D (centralY (R:=R)) (centralDelta (R:=R))^D.card)∈
     ZgV (R:=R) n S H:=by
 let I:=ZgV (R:=R) n S H
 have hm (r:ℕ):
     ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r∈I:=by
   have hf:=ZN (R:=R) n S H
     (Zhl (R:=R) H D P L Z hDP hL hZ hcover hneutral r)
   have ht:=ZcN (R:=R) n T S hseg L hLater H r
   let M:=Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S
   change (((ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*H)∈M at hf
   change ((ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*H∈M at ht
   change (((ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*H)∈M
   have hs:=M.sub_mem hf ht
   simpa only [Subalgebra.coe_add,add_mul,add_sub_cancel_right] using hs
 have he:=ZdJ.ZjP I D P ∅
   (centralY (R:=R)) (centralDelta (R:=R))
   (fun i hi => ZfF (R:=R) i)
   (fun r => by simpa only [ZdJ.moment,Finset.sum_empty,add_zero] using hm r)
   h D.card hbound
 have hE:ZdJ.gammaSeries (∅:Finset (Fin n))
     (centralY (R:=R)) (centralDelta (R:=R))=0:=Finset.sum_empty
 rw [hE,add_zero,sub_self,mul_zero] at he
 have hz:=congrArg (D5P.coeff h)
   (sub_zero (ZdJ.denominator P (centralY (R:=R))*
     ZdJ.gammaSeries D (centralY (R:=R)) (centralDelta (R:=R))^D.card))
 exact hz ▸ he
end Zko
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
lemma Zcq (I:Ideal R) (D P:Finset ι) (y d:ι→R)
   (hd:∀i∈D,d i^2=0) (h:ℕ) (hu:IsUnit (D.card.factorial:R)):
   D5P.coeff h (denominator P y*gammaSeries D y d^D.card)∈I↔
     (D5P.coeff h (denominator P y*(∏i∈D,geom (y i)))*(∏i∈D,d i))∈I:=by
 have he:denominator P y*gammaSeries D y d^D.card=
     D5P.C (D.card.factorial:R)*D5P.C (∏i∈D,d i)*
       (denominator P y*(∏i∈D,geom (y i))):=by
   rw [ZkK D y d hd]
   simp only [map_natCast]
   ring
 rw [he,mul_assoc,D5P.coeff_C_mul,D5P.coeff_C_mul,
   I.unit_mul_mem_iff_mem hu,mul_comm]
end ZdJ
namespace Zko
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma ZdP (n k:ℕ):
   IsUnit (k.factorial:Subalgebra.center K (A (R:=K) n)):=by
 have h:IsUnit (k.factorial:K):=isUnit_iff_ne_zero.mpr
   (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
 simpa only [map_natCast] using h.map
   (algebraMap K (Subalgebra.center K (A (R:=K) n)))
lemma Zcc {n:ℕ} (T S:Finset (Fin (n*2)))
   (hseg:∀a∈S,∀j,j∉T→a<j) (H:A (R:=K) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=K) i:A (R:=K) n)*H=0)
   (hLater:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (h:ℕ) (hbound:P.card<h+D.card):
   (Subalgebra.center K (A (R:=K) n)).val
     (D5P.coeff h (ZdJ.denominator P (centralY (R:=K))*
       (∏i∈D,ZdJ.geom (centralY (R:=K) i))))*
     ((Subalgebra.center K (A (R:=K) n)).val (∏i∈D,centralDelta (R:=K) i)*H)∈
     Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S:=by
 have he:=Zeb (R:=K) T S hseg H D P L Z
   hDP hL hZ hcover hneutral hLater h hbound
 have hg:=(ZdJ.Zcq
   (ZgV (R:=K) n S H) D P (centralY (R:=K)) (centralDelta (R:=K))
   (fun i hi => ZfF (R:=K) i) h (ZdP n D.card)).mp he
 change (Subalgebra.center K (A (R:=K) n)).val
   (D5P.coeff h (ZdJ.denominator P (centralY (R:=K))*
     (∏i∈D,ZdJ.geom (centralY (R:=K) i)))*(∏i∈D,centralDelta (R:=K) i))*H∈
       (Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S) at hg
 simpa only [map_mul,mul_assoc] using hg
end Zko
namespace ZdJ
variable {R S:Type*} [CommRing R] [CommRing S]
lemma geom_map (f:R→+*S) (y:R):D5P.map f (geom y)=geom (f y):=by
 ext k
 simp only [D5P.coeff_map,geom,D5P.coeff_mk,map_pow]
lemma linear_map (f:R→+*S) (y:R):D5P.map f (linear y)=linear (f y):=by
 simp only [linear,map_sub,map_one,map_mul,D5P.map_C,D5P.map_X]
lemma ZkA {ι:Type*} (f:R→+*S) (P:Finset ι) (y:ι→R):
   D5P.map f (denominator P y)=denominator P (fun i => f (y i)):=by
 simp only [denominator,map_prod,linear_map]
end ZdJ
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
noncomputable def bosonCenter (n:ℕ):B (R:=R) n→+*Subalgebra.center R (A (R:=R) n) where
 toFun p:=ZgE.tmul p 1
 map_one':=by apply Subtype.ext;rfl
 map_zero':=by apply Subtype.ext;exact TensorProduct.zero_tmul (B (R:=R) n) (1:ExteriorAlgebra R (V (R:=R) n))
 map_add' p q:=by apply Subtype.ext;exact TensorProduct.add_tmul p q _
 map_mul' p q:=by rw [ZgE.tmul_mul,one_mul]
lemma Zmj (n:ℕ) (i:Fin n):
 bosonCenter (R:=R) n ((MvPolynomial.X i:B (R:=R) n)^2)=centralY (R:=R) i:=rfl
lemma Zkv (n:ℕ) (p:B (R:=R) n) (a:A (R:=R) n):
 (bosonCenter (R:=R) n p:A (R:=R) n)*a=p•a:=(Zmk n p a).symm
lemma ZgL (n:ℕ) (D P:Finset (Fin n)):
   D5P.map (bosonCenter (R:=R) n)
     (ZdJ.denominator P (fun i => (MvPolynomial.X i : B (R:=R) n)^2)*
       (∏i∈D,ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2)))=
     ZdJ.denominator P (centralY (R:=R))*
       (∏i∈D,ZdJ.geom (centralY (R:=R) i)):=by
 have hd:D5P.map (bosonCenter (R:=R) n)
     (ZdJ.denominator P (fun i => (MvPolynomial.X i:B (R:=R) n)^2))=
     ZdJ.denominator P (centralY (R:=R)):=by
   exact ZdJ.ZkA (R:=B (R:=R) n)
     (S:=Subalgebra.center R (A (R:=R) n)) (bosonCenter (R:=R) n) P
     (fun i => (MvPolynomial.X i:B (R:=R) n)^2)
 have hg:D5P.map (bosonCenter (R:=R) n)
     (∏i∈D,ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2))=
     ∏i∈D,ZdJ.geom (centralY (R:=R) i):=by
   rw [map_prod]
   apply Finset.prod_congr rfl
   intro i hi
   exact ZdJ.geom_map (R:=B (R:=R) n)
     (S:=Subalgebra.center R (A (R:=R) n)) (bosonCenter (R:=R) n) _
 exact (map_mul (D5P.map (bosonCenter (R:=R) n)) _ _).trans
   (congrArg₂ (fun a b:D5P (Subalgebra.center R (A (R:=R) n)) => a*b) hd hg)
lemma ZeD (n:ℕ) (D P:Finset (Fin n)) (h:ℕ):
   D5P.coeff h (ZdJ.denominator P (centralY (R:=R))*
     (∏i∈D,ZdJ.geom (centralY (R:=R) i)))=
   bosonCenter (R:=R) n (D5P.coeff h
     (ZdJ.denominator P (fun i => (MvPolynomial.X i : B (R:=R) n)^2)*
       (∏i∈D,ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2)))):=by
 have he:=congrArg (D5P.coeff h) (ZgL (R:=R) n D P)
 rw [D5P.coeff_map] at he
 exact he.symm
end Zko
namespace Zko
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma ZfO {n:ℕ} (T S:Finset (Fin (n*2)))
   (hseg:∀a∈S,∀j,j∉T→a<j) (H:A (R:=K) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=K) i:A (R:=K) n)*H=0)
   (hLater:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (h:ℕ) (hbound:P.card<h+D.card):
   (D5P.coeff h (ZdJ.denominator P
     (fun i => (MvPolynomial.X i:B (R:=K) n)^2)*
     (∏i∈D,ZdJ.geom ((MvPolynomial.X i:B (R:=K) n)^2))))•
     ((Subalgebra.center K (A (R:=K) n)).val (∏i∈D,centralDelta (R:=K) i)*H)∈
     Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S:=by
 have he:=Zcc (K:=K) T S hseg H D P L Z
   hDP hL hZ hcover hneutral hLater h hbound
 rw [ZeD] at he
 change (bosonCenter (R:=K) n (D5P.coeff h
   (ZdJ.denominator P (fun i => (MvPolynomial.X i : B (R:=K) n)^2)*
     (∏i∈D,ZdJ.geom ((MvPolynomial.X i:B (R:=K) n)^2)))):A (R:=K) n)*
   ((Subalgebra.center K (A (R:=K) n)).val (∏i∈D,centralDelta (R:=K) i)*H)∈
     (Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S) at he
 simpa only [Zkv] using he
end Zko
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
noncomputable def ZmO (n:ℕ) (D P:Finset (Fin n)) (k:ℕ):D5P (A (R:=R) n):=
 Zkx (R:=R) n (ZdJ.denominator P (centralY (R:=R))*
   ZdJ.gammaSeries D (centralY (R:=R)) (centralDelta (R:=R))^k)
noncomputable def ZlZ (n:ℕ) (P L:Finset (Fin n)) (k:ℕ):D5P (A (R:=R) n):=
 Zkx (R:=R) n
   ((-1:D5P (Subalgebra.center R (A (R:=R) n)))^k*
     ZdJ.denominator P (centralY (R:=R))*
     ((ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))+
       ZdJ.gammaSeries L (centralY (R:=R)) (centralDelta (R:=R)))^k-
       ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^k))
lemma Zbw (n:ℕ) (T:Finset (Fin (n*2)))
   (P L:Finset (Fin n))
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T) (k:ℕ) (H:A (R:=R) n):
   (ZlY (R:=R) n T).series.ZeroJet (ZlZ (R:=R) n P L k*D5P.C H):=by
 let d:=(ZlY (R:=R) n T).series
 have hz:=d.ZcO (Zit (R:=R) n P)
   (Zit (R:=R) n L) (Zcr (R:=R) n T L hL) k
 have he:ZlZ (R:=R) n P L k=
     (Zkx (R:=R) n
       ((-1:D5P (Subalgebra.center R (A (R:=R) n)))^k)*
       Zkx (R:=R) n (ZdJ.denominator P (centralY (R:=R))))*
       ((Zit (R:=R) n P+Zit (R:=R) n L)^k-
         Zit (R:=R) n P^k):=by
   simp only [ZlZ,Zit,map_mul,map_sub,map_pow,map_add]
 rw [he]
 exact d.Zke (d.Zjm hz _) _
lemma Zcp {n:ℕ} (H:A (R:=R) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=R) i:A (R:=R) n)*H=0)
   (h k:ℕ) (hbound:P.card<h+k):
   D5P.coeff h ((ZmO (R:=R) n D P k-ZlZ (R:=R) n P L k)*
     D5P.C H)∈relations (R:=R) n:=by
 rw [D5P.coeff_mul_C]
 have he:ZmO (R:=R) n D P k-ZlZ (R:=R) n P L k=
     Zkx (R:=R) n
       (ZdJ.denominator P (centralY (R:=R))*
         ZdJ.gammaSeries D (centralY (R:=R)) (centralDelta (R:=R))^k-
       (-1:D5P (Subalgebra.center R (A (R:=R) n)))^k*
         ZdJ.denominator P (centralY (R:=R))*
         ((ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))+
           ZdJ.gammaSeries L (centralY (R:=R)) (centralDelta (R:=R)))^k-
           ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^k)):=by
   exact (map_sub (Zkx (R:=R) n) _ _).symm
 rw [he]
 exact ZbU (R:=R) H D P L Z hDP hL hZ hcover hneutral h k hbound
lemma Zbp (n:ℕ) (T S W:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a<j) (hSW:Disjoint S W)
   (F G:D5P (A (R:=R) n)) (h:ℕ)
   (he:D5P.coeff h (F-G)∈relations (R:=R) n)
   (hG:(ZlY (R:=R) n T).series.ZeroJet G) (t:Fin 2):
   superProject (R:=R) n T (odd (R:=R) n t (D5P.coeff h F))*superBasis (R:=R) n W∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) (S∪W):=by
 have hg:=(Zey.Data.Zip (ZlY (R:=R) n T) G).mp hG h
 have hz:superProject (R:=R) n T (odd (R:=R) n t (D5P.coeff h G))=0:=by
   have ht:t=0∨t=1:=by omega
   rcases ht with rfl|rfl
   · exact hg.2.1
   · exact hg.2.2
 have hm:=ZgP (R:=R) n T S W hcut hSW
   (odd (R:=R) n t (D5P.coeff h (F-G)))
   (Zdu (R:=R) n t _ he)
 simpa only [map_sub,hz,sub_zero] using hm
end Zko
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
lemma ZfA (n:ℕ) (i:Fin n) (t:Fin 2):
   atom (R:=R) n i t=superBasis (R:=R) n {finProdFinEquiv (i,t)}:=by
 rw [Zkb]
 change (1:B (R:=R) n) ⊗ₜ[R] ExteriorAlgebra.ι R (vector (R:=R) i t)=
   (1:B (R:=R) n) ⊗ₜ[R] (vectorBasis (R:=R) n).ExteriorAlgebra {finProdFinEquiv (i,t)}
 rw [Zbx.Zku]
 have he:vectorBasis (R:=R) n (finProdFinEquiv (i,t))=vector (R:=R) i t:=by
   simp [vectorBasis,vector]
 rw [he]
lemma parity_delta (n:ℕ) (i:Fin n):
   Zjo.parity (centralDelta (R:=R) i:A (R:=R) n)=centralDelta (R:=R) i:=by
 rw [ZiD,map_mul,parity_atom,parity_atom,neg_mul_neg]
lemma Zjy (n:ℕ) (i:Fin n) (S:Finset (Fin (n*2))) (t:Fin 2)
   (hj:finProdFinEquiv (i,t)∉S)
   (hS:∀a∈S,a∉({finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}:
     Finset (Fin (n*2)))→a<finProdFinEquiv (i,t)):
   (centralDelta (R:=R) i:A (R:=R) n)∈ZcX.higher (superBasis (R:=R) n) S:=by
 classical
 let U:Finset (Fin (n*2)):={finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}
 have hjU:finProdFinEquiv (i,t)∈U:=by
   have ht:t=0∨t=1:=by omega
   rcases ht with rfl|rfl <;> simp [U]
 have hlt:=Znb.Zfq S U (finProdFinEquiv (i,t)) hjU hj hS
 have hle:Submodule.span (B (R:=R) n) {superBasis (R:=R) n U}≤
     ZcX.higher (superBasis (R:=R) n) S:=by
   apply Submodule.span_le.mpr
   rintro z (rfl:z=superBasis (R:=R) n U)
   exact Submodule.subset_span ⟨U,hlt,rfl⟩
 apply hle
 rw [ZiD,ZfA,ZfA]
 simpa only [Finset.singleton_union] using Zhs (R:=R) n
   {finProdFinEquiv (i,(0:Fin 2))} {finProdFinEquiv (i,(1:Fin 2))}
lemma Zgo (n:ℕ) (T S:Finset (Fin (n*2))) (i:Fin n)
   (ht:finProdFinEquiv (i,(0:Fin 2))∈T) (hp:finProdFinEquiv (i,(1:Fin 2))∈T)
   (hdelta:(centralDelta (R:=R) i:A (R:=R) n)∈
     ZcX.higher (superBasis (R:=R) n) S)
   (q:B (R:=R) n) (a:A (R:=R) n) (t:Fin 2):
   superProject (R:=R) n T (odd (R:=R) n t (q•((centralDelta (R:=R) i:A (R:=R) n)*a)))-
     q•(superProject (R:=R) n T (odd (R:=R) n t (centralDelta (R:=R) i:A (R:=R) n))*
       superProject (R:=R) n T a)∈ZcX.higher (superBasis (R:=R) n) S:=by
 rw [ZlO,map_smul,odd_mul,map_add,map_mul,map_mul,parity_delta,
   ZcM (R:=R) n T i ht hp]
 simp only [smul_add,add_sub_cancel_left]
 apply Submodule.smul_mem
 exact ZcX.higher_mul (superBasis (R:=R) n)
   (Zhs (R:=R) n) S _ hdelta _
end Zko
namespace ZdJ
variable {R:Type*} [CommRing R]
lemma ZaT (I:Ideal R) (F G U:D5P R)
   (hFG:∀r,D5P.coeff r (F+G)∈I) (k h:ℕ):
   D5P.coeff h (U*(F^k-(-G)^k))∈I:=by
 let Q:=D5P.map (Ideal.Quotient.mk I)
 have hz:Q (F+G)=0:=by
   ext r
   change D5P.coeff r (D5P.map (Ideal.Quotient.mk I) (F+G))=D5P.coeff r 0
   rw [D5P.coeff_map,map_zero]
   exact Ideal.Quotient.eq_zero_iff_mem.mpr (hFG r)
 have he:Q F=-Q G:=by
   apply eq_neg_of_add_eq_zero_left
   simpa only [map_add] using hz
 have hq:Q (U*(F^k-(-G)^k))=0:=by
   simp only [map_mul,map_sub,map_pow,map_neg,he,sub_self,mul_zero]
 apply Ideal.Quotient.eq_zero_iff_mem.mp
 have hc:=congrArg (D5P.coeff h) hq
 simpa only [Q,D5P.coeff_map,map_zero] using hc
end ZdJ
namespace Zko
open scoped BigOperators TensorProduct
variable {R:Type*} [CommRing R]
lemma Zkc (n:ℕ):superBasis (R:=R) n ∅=1:=by
 rw [Zkb]
 have hf:fermionBasis (R:=R) n (∅:Finset (Fin (n*2)))=1:=by
   rw [fermionBasis,ExteriorAlgebra.basis_apply_ofCard _ (Finset.card_empty:
     (∅:Finset (Fin (n*2))).card=0)]
   change ExteriorAlgebra.ιMulti R 0 _=1
   rw [ExteriorAlgebra.ιMulti_zero_apply]
 rw [hf]
 rfl
lemma Zav (n:ℕ) (D P:Finset (Fin n))
   (h:ℕ) (H:A (R:=R) n):
   D5P.coeff h (ZmO (R:=R) n D P D.card*D5P.C H)=
     D.card.factorial•((D5P.coeff h
       (ZdJ.denominator P (fun i => (MvPolynomial.X i : B (R:=R) n)^2)*
         ∏i∈D,ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2)))•
       ((Subalgebra.center R (A (R:=R) n)).val (∏i∈D,centralDelta (R:=R) i)*H)):=by
 have he:ZdJ.denominator P (centralY (R:=R))*
     ZdJ.gammaSeries D (centralY (R:=R)) (centralDelta (R:=R))^D.card=
     D5P.C (D.card.factorial:Subalgebra.center R (A (R:=R) n))*
       (ZdJ.denominator P (centralY (R:=R))*
         ∏i∈D,ZdJ.geom (centralY (R:=R) i))*
       D5P.C (∏i∈D,centralDelta (R:=R) i):=by
   rw [ZdJ.ZkK D _ _ (fun i hi => ZfF (R:=R) i)]
   simp only [map_natCast]
   ring
 rw [D5P.coeff_mul_C,ZmO]
 change ((Subalgebra.center R (A (R:=R) n)).val.toRingHom
   (D5P.coeff h (_)))*H=_
 rw [he,D5P.coeff_mul_C,D5P.coeff_C_mul,ZeD]
 simp only [map_mul,map_natCast]
 rw [nsmul_eq_mul]
 simp only [mul_assoc]
 congr 1
 exact Zkv (R:=R) n _ _
lemma ZfU (n:ℕ) (T S:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a<j)
   (F G:D5P (A (R:=R) n)) (h:ℕ)
   (he:D5P.coeff h (F-G)∈relations (R:=R) n)
   (hG:(ZlY (R:=R) n T).series.ZeroJet G) (t:Fin 2):
   superProject (R:=R) n T (odd (R:=R) n t (D5P.coeff h F))∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S:=by
 have hm := Zbp (R:=R) n T S ∅ hcut (by simp)
   F G h he hG t
 simpa only [Zkc,mul_one,Finset.union_empty] using hm
end Zko
namespace Zko
open scoped BigOperators TensorProduct
variable {K:Type*} [Field K] [CharZero K]
lemma Zds {n:ℕ} (T S:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a<j) (H:A (R:=K) n)
   (i:Fin n) (N P L Z:Finset (Fin n)) (hi:i∉N)
   (hDP:Disjoint (insert i N) P) (hL:Disjoint (insert i N∪P) L)
   (hZ:Disjoint (insert i N∪P∪L) Z)
   (hcover:insert i N∪P∪L∪Z=Finset.univ)
   (hneutral:∀j∈Z,(centralDelta (R:=K) j:A (R:=K) n)*H=0)
   (hLater:∀j∈L,∀t:Fin 2,finProdFinEquiv (j,t)∉T)
   (ht:finProdFinEquiv (i,(0:Fin 2))∈T)
   (hp:finProdFinEquiv (i,(1:Fin 2))∈T)
   (hdelta:(centralDelta (R:=K) i:A (R:=K) n)∈
     ZcX.higher (superBasis (R:=K) n) S)
   (h:ℕ) (hbound:P.card<h+(insert i N).card) (t:Fin 2):
   (D5P.coeff h (ZdJ.denominator P
     (fun j => (MvPolynomial.X j : B (R:=K) n)^2)*
       ∏j∈insert i N,ZdJ.geom ((MvPolynomial.X j:B (R:=K) n)^2)))•
     (superProject (R:=K) n T (odd (R:=K) n t (centralDelta (R:=K) i:A (R:=K) n))*
       superProject (R:=K) n T
         ((Subalgebra.center K (A (R:=K) n)).val (∏j∈N,centralDelta (R:=K) j)*H))∈
     Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S:=by
 classical
 let D:=insert i N
 let q:=D5P.coeff h (ZdJ.denominator P
   (fun j => (MvPolynomial.X j : B (R:=K) n)^2)*
     ∏j∈D,ZdJ.geom ((MvPolynomial.X j:B (R:=K) n)^2))
 let a:A (R:=K) n:=(Subalgebra.center K (A (R:=K) n)).val (∏j∈N,centralDelta (R:=K) j)*H
 let M:=Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S
 have hrel:=Zcp (R:=K) H D P L Z hDP hL hZ hcover hneutral h D.card hbound
 have hm:=ZfU (R:=K) n T S hcut
   (ZmO (R:=K) n D P D.card*D5P.C H)
   (ZlZ (R:=K) n P L D.card*D5P.C H) h
   (by simpa only [sub_mul] using hrel)
   (Zbw (R:=K) n T P L hLater D.card H) t
 have htop:D5P.coeff h (ZmO (R:=K) n D P D.card*D5P.C H)=
     D.card.factorial•(q•((centralDelta (R:=K) i:A (R:=K) n)*a)):=by
   have hdprod:(Subalgebra.center K (A (R:=K) n)).val (∏j∈D,centralDelta (R:=K) j)=
       (centralDelta (R:=K) i:A (R:=K) n)*
         (Subalgebra.center K (A (R:=K) n)).val (∏j∈N,centralDelta (R:=K) j):=by
     dsimp [D]
     rw [Finset.prod_insert hi]
     exact map_mul (Subalgebra.center K (A (R:=K) n)).val.toRingHom _ _
   rw [Zav,hdprod,mul_assoc]
 rw [htop,map_nsmul,map_nsmul] at hm
 have hu:IsUnit (D.card.factorial:B (R:=K) n):=by
   simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr
     (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D.card)):IsUnit (D.card.factorial:K)).map
       (algebraMap K (B (R:=K) n))
 have hm':superProject (R:=K) n T (odd (R:=K) n t (q•((centralDelta (R:=K) i:A (R:=K) n)*a)))∈M:=by
   apply (M.smul_mem_iff_of_isUnit hu).mp
   simpa only [Nat.cast_smul_eq_nsmul] using hm
 have herr:=Zgo (R:=K) n T S i ht hp hdelta q a t
 have hs:=M.sub_mem hm' (Submodule.mem_sup_right herr)
 simpa only [sub_sub_cancel] using hs
end Zko
namespace Zko
open scoped BigOperators TensorProduct
variable {R:Type*} [CommRing R]
lemma Zgd (n:ℕ) (T S:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a<j)
   (F G:D5P (A (R:=R) n)) (h:ℕ)
   (he:D5P.coeff h (F-G)∈relations (R:=R) n):
   (ZlY (R:=R) n T).mixed (D5P.coeff h F)-
     (ZlY (R:=R) n T).mixed (D5P.coeff h G)∈
       Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S:=by
 have hm := ZbZ (R:=R) n T S ∅ hcut (by simp)
   (D5P.coeff h (F-G)) he
 simpa only [Zkc,mul_one,Finset.union_empty,map_sub] using hm
lemma ZiS (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T)
   (hp:finProdFinEquiv (i,(1:Fin 2))∉T) (a:A (R:=R) n):
   (ZlY (R:=R) n T).mixed ((centralDelta (R:=R) i:A (R:=R) n)*a)=
     -((MvPolynomial.X i:B (R:=R) n)^2•superProject (R:=R) n T a):=by
 rw [(ZlY (R:=R) n T).ZlG (Zna (R:=R) n T i ht hp),
   Zfl]
 exact (neg_mul (((MvPolynomial.X i:B (R:=R) n)^2) ⊗ₜ[R]
     (1:ExteriorAlgebra R (V (R:=R) n))) (superProject (R:=R) n T a)).trans
   (congrArg (fun z : A (R:=R) n => -z)
     (Zmk n ((MvPolynomial.X i:B (R:=R) n)^2) (superProject (R:=R) n T a)).symm)
lemma ZiR (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T)
   (hp:finProdFinEquiv (i,(1:Fin 2))∉T) (p:B (R:=R) n) (a:A (R:=R) n):
   (ZlY (R:=R) n T).mixed (p•((centralDelta (R:=R) i:A (R:=R) n)*a))=
     -((p*(MvPolynomial.X i:B (R:=R) n)^2)•superProject (R:=R) n T a):=by
 rw [Zco,ZiS n T i ht hp,smul_neg,smul_smul]
noncomputable def Zlm (n:ℕ):D5P (B (R:=R) n)→+*D5P (A (R:=R) n):=
 D5P.map ((Subalgebra.center R (A (R:=R) n)).val.toRingHom.comp (bosonCenter (R:=R) n))
lemma Zeg (n:ℕ) (T:Finset (Fin (n*2)))
   (F:D5P (B (R:=R) n)) (G:D5P (A (R:=R) n)):
   (ZlY (R:=R) n T).series.mixed (Zlm (R:=R) n F*G)=
     Zlm (R:=R) n F*(ZlY (R:=R) n T).series.mixed G:=by
 ext h
 rw [Zey.Zic,D5P.coeff_mul,D5P.coeff_mul]
 simp only [map_sum]
 apply Finset.sum_congr rfl
 intro ab hab
 simp only [Zlm,D5P.coeff_map,RingHom.comp_apply,
   Zey.Zic]
 change (ZlY (R:=R) n T).mixed
   ((bosonCenter (R:=R) n (D5P.coeff ab.1 F):A (R:=R) n)*D5P.coeff ab.2 G)=
     (bosonCenter (R:=R) n (D5P.coeff ab.1 F):A (R:=R) n)*
       (ZlY (R:=R) n T).mixed (D5P.coeff ab.2 G)
 rw [Zkv,Zco,Zkv]
lemma Zae (n:ℕ) (P:Finset (Fin n)):
   Zkx (R:=R) n (ZdJ.denominator P (centralY (R:=R)))=
     Zlm (R:=R) n
       (ZdJ.denominator P (fun i => (MvPolynomial.X i:B (R:=R) n)^2)):=by
 have he:=ZdJ.ZkA (R:=B (R:=R) n)
   (S:=Subalgebra.center R (A (R:=R) n)) (bosonCenter (R:=R) n) P
     (fun i => (MvPolynomial.X i:B (R:=R) n)^2)
 ext h
 have hc:=congrArg (D5P.coeff h) he
 rw [D5P.coeff_map] at hc
 simp only [Zkx,Zlm,D5P.coeff_map,RingHom.comp_apply]
 have hc':bosonCenter (R:=R) n (D5P.coeff h
     (ZdJ.denominator P (fun i => (MvPolynomial.X i:B (R:=R) n)^2)))=
     D5P.coeff h (ZdJ.denominator P (centralY (R:=R))):=by
   simpa only [Zmj] using hc
 rw [←hc']
lemma Zes (n:ℕ) (P L:Finset (Fin n)) (k:ℕ):
   ZlZ (R:=R) n P L k=
     Zlm (R:=R) n
       ((-1:D5P (B (R:=R) n))^k*
         ZdJ.denominator P (fun i => (MvPolynomial.X i:B (R:=R) n)^2))*
     ((Zit (R:=R) n P+Zit (R:=R) n L)^k-
       Zit (R:=R) n P^k):=by
 simp only [ZlZ,Zit,map_mul,map_pow,map_sub,map_add,map_neg,map_one]
 rw [Zae]
lemma ZeV (n:ℕ) (T:Finset (Fin (n*2)))
   (P L:Finset (Fin n))
   (hP:∀i∈P,∀t:Fin 2,finProdFinEquiv (i,t)∈T)
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (H:D5P (A (R:=R) n)) (k:ℕ):
   (ZlY (R:=R) n T).series.mixed (ZlZ (R:=R) n P L (k+1)*H)=
     (k+1)•(Zlm (R:=R) n
       ((-1:D5P (B (R:=R) n))^(k+1)*
         ZdJ.denominator P (fun i => (MvPolynomial.X i:B (R:=R) n)^2))*
       (Zit (R:=R) n P^k*
         (-(Zkx (R:=R) n (Zlb (R:=R) n L)))*
         (ZlY (R:=R) n T).series.project H)):=by
 rw [Zes,mul_assoc,Zeg,
   ZcZ n T P L hP hL H k]
 rw [mul_smul_comm]
end Zko
namespace Zan
open MvPolynomial
open scoped BigOperators
variable {K ι:Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
lemma ZiZ (s t:Equiv.Perm ι):
   ZmG (K:=K) (s*t)=ZmG (K:=K) s*ZmG (K:=K) t:=by
 simp only [ZmG,Equiv.Perm.sign_mul,Units.val_mul,Int.cast_mul]
lemma Zgm (s:Equiv.Perm ι):ZmG (K:=K) s^2=1:=by
 rcases Int.units_eq_one_or s.sign with h|h <;> simp [ZmG,h]
lemma ZlU (s:Equiv.Perm ι) (p:MvPolynomial ι K):
   permAlt (rename s p)=ZmG (K:=K) s•permAlt p:=by
 classical
 have hr (t:Equiv.Perm ι):rename t (rename s p)=rename (t*s) p:=by
   simpa only [Equiv.Perm.coe_mul] using MvPolynomial.rename_rename s t p
 have hc (t:Equiv.Perm ι):
     ZmG (K:=K) s*ZmG (K:=K) (t*s)=ZmG (K:=K) t:=by
   rw [ZiZ]
   calc
     ZmG (K:=K) s*(ZmG (K:=K) t*ZmG (K:=K) s)=
         ZmG (K:=K) t*ZmG (K:=K) s^2:=by ring
     _=_:=by rw [Zgm,mul_one]
 calc
   permAlt (rename s p)=∑t:Equiv.Perm ι,
       ZmG (K:=K) t•rename (t*s) p:=by simp only [permAlt,hr]
   _=∑t:Equiv.Perm ι,ZmG (K:=K) s•
       (ZmG (K:=K) (t*s)•rename (t*s) p):=by
     apply Finset.sum_congr rfl
     intro t ht
     rw [smul_smul,hc]
   _=_:=by
     rw [←Finset.smul_sum]
     congr 1
     exact Equiv.sum_comp (Equiv.mulRight s) (fun t => ZmG (K:=K) t•rename t p)
lemma ZmF (p:MvPolynomial ι K):
   permAlt (permAlt p)=Fintype.card (Equiv.Perm ι)•permAlt p:=by
 rw [←permAltLinear_apply (permAlt p),permAlt,map_sum]
 simp_rw [map_smul,permAltLinear_apply,ZlU,smul_smul,
   ←pow_two,Zgm,one_smul]
 exact Finset.sum_const _
@[simp] lemma signAltLinear_apply (p:MvPolynomial ι K):ZmS p=signAlt p:=by
 simp only [ZmS,LinearMap.sum_apply,LinearMap.smul_apply,
   AlgHom.toLinearMap_apply,signAlt]
lemma Zhq (d:ι→₀ ℕ) (hd:∀i,Odd (d i)):
   signAlt (permAlt (monomial d (1:K)))=
     (2^Fintype.card ι:ℕ)•permAlt (monomial d (1:K)):=by
 classical
 have hh (s:Equiv.Perm ι):signAlt (rename s (monomial d (1:K)))=
     (2^Fintype.card ι:ℕ)•rename s (monomial d (1:K)):=by
   rw [rename_monomial]
   apply Zgs
   intro i
   simpa only [Finsupp.mapDomain_equiv_apply] using hd (s.symm i)
 rw [←signAltLinear_apply (permAlt _),permAlt,map_sum]
 simp_rw [map_smul,signAltLinear_apply,hh]
 rw [Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro s hs
 exact smul_comm _ _ _
lemma Zdf (d:ι→₀ ℕ) (hd:∀i,Odd (d i))
   (hinj:Function.Injective d):
   coeff d (alternant (permAlt (monomial d (1:K))))=
     ((2^Fintype.card ι*Fintype.card (Equiv.Perm ι):ℕ):K):=by
 rw [alternant,Zhq d hd,←permAltLinear_apply,
   map_nsmul,permAltLinear_apply,ZmF]
 change (lcoeff K d) ((2^Fintype.card ι:ℕ)•
   Fintype.card (Equiv.Perm ι)•permAlt (monomial d 1))=_
 rw [map_nsmul,map_nsmul]
 rw [show (lcoeff K d) (permAlt (monomial d 1))=1 from ZdT d hinj]
 simp only [nsmul_eq_mul,mul_one,Nat.cast_mul]
lemma Zhp (d:ι→₀ ℕ) (s:Equiv.Perm ι):
   rename s (monomial d (1:K))=∏i,(X (s i):MvPolynomial ι K)^(d i):=by
 rw [monomial_eq,map_one,one_mul,
   Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
 simp only [map_prod,map_pow,rename_X]
noncomputable def ZlP (n:ℕ):Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K):=
 fun i j => X j^(2*i.val+1)
lemma Zif (n:ℕ):
   (ZlP (K:=K) n).det=permAlt (monomial (beta n) (1:K)):=by
 classical
 rw [←Matrix.det_transpose (ZlP (K:=K) n),Matrix.det_apply',permAlt]
 apply Finset.sum_congr rfl
 intro s hs
 rw [Zhp,smul_eq_C_mul]
 simp only [ZlP,Matrix.transpose_apply,beta_apply,ZmG,map_intCast]
lemma ZbK (n:ℕ):
   coeff (beta n) (alternant ((ZlP (K:=K) n).det))=
     ((2^n*n.factorial:ℕ):K):=by
 rw [Zif]
 simpa only [Fintype.card_fin,Fintype.card_perm] using
   Zdf (K:=K) (beta n) (beta_odd n) (Zll n)
lemma ZV (n:ℕ):
   coeff (beta n) (alternant ((ZlP (K:=K) n).det))≠0:=by
 rw [ZbK]
 exact_mod_cast Nat.mul_ne_zero (pow_ne_zero n (by decide : (2:ℕ)≠0))
   (Nat.factorial_ne_zero n)
end Zan
namespace Zko
open scoped BigOperators TensorProduct
variable {R:Type*} [CommRing R]
lemma ZhW (n r:ℕ):
   gamma (R:=R) n r=∑i:Fin n,(MvPolynomial.X i:B (R:=R) n)^(2*r)•
     (centralDelta (R:=R) i:A (R:=R) n):=by
 rw [gamma]
 apply Finset.sum_congr rfl
 intro i hi
 change ((MvPolynomial.X i:B (R:=R) n)^(2*r)) ⊗ₜ[R] pair (R:=R) i=
   (MvPolynomial.X i:B (R:=R) n)^(2*r)•
     ((1:B (R:=R) n) ⊗ₜ[R] pair (R:=R) i)
 rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
lemma mixed_gamma (n r:ℕ):
   odd (R:=R) n 0 (odd (R:=R) n 1 (gamma (R:=R) n r))=
     -((∑i:Fin n,(MvPolynomial.X i:B (R:=R) n)^(2*r+2)) ⊗ₜ[R]
       (1:ExteriorAlgebra R (V (R:=R) n))):=by
 rw [ZhW]
 simp only [map_sum,ZlO,mixed_delta,smul_neg,Finset.sum_neg_distrib]
 apply congrArg Neg.neg
 rw [TensorProduct.sum_tmul]
 apply Finset.sum_congr rfl
 intro i hi
 rw [TensorProduct.smul_tmul',smul_eq_mul,←pow_add]
lemma ZiC (n r:ℕ):
   ((∑i:Fin n,(MvPolynomial.X i:B (R:=R) n)^(2*r+2)) ⊗ₜ[R]
     (1:ExteriorAlgebra R (V (R:=R) n)))∈relations (R:=R) n:=by
 have hm:=Zdu (R:=R) n 0 _
   (Zdu (R:=R) n 1 _ (gamma_mem (R:=R) n r))
 rw [mixed_gamma] at hm
 simpa only [neg_neg] using (relations (R:=R) n).neg_mem hm
end Zko
namespace Zko
open scoped BigOperators TensorProduct
variable {K:Type*} [Field K] [CharZero K]
lemma ZbA (n r:ℕ) (q:B (R:=K) n):
   bosonicSeed (K:=K) n ((∑i:Fin n,(MvPolynomial.X i:B (R:=K) n)^(2*r+2))*q)=0:=by
 let p:B (R:=K) n:=∑i:Fin n,(MvPolynomial.X i:B (R:=K) n)^(2*r+2)
 have hp:(p ⊗ₜ[K] (1:ExteriorAlgebra K (V (R:=K) n)))∈Zjs (R:=K) n:=
   ZiC (R:=K) n r
 have hq:=(Zjs (R:=K) n).smul_mem q hp
 change q•(p ⊗ₜ[K] (1:ExteriorAlgebra K (V (R:=K) n)))∈relations (R:=K) n at hq
 have hz:((p*q) ⊗ₜ[K] (1:ExteriorAlgebra K (V (R:=K) n)))∈relations (R:=K) n:=by
   simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_comm] using hq
 have hs:=ZfP (K:=K) n (Zan.beta n)
   (Zan.beta_sum n) _ hz
 simpa only [bosonicSeed_apply,dualSeed_apply,bosonicProjection_tmul,map_one,
   MvPolynomial.C_1,mul_one] using hs
end Zko
namespace Zfv
open MvPolynomial Matrix
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K] {n:ℕ}
noncomputable def generated (g:Fin n→MvPolynomial (Fin n) K):Ideal (MvPolynomial (Fin n) K):=
 Ideal.span (Set.range g)
noncomputable def augmentation (n:ℕ):MvPolynomial (Fin n) K→ₐ[K] K:=
 MvPolynomial.aeval (fun _:Fin n => (0:K))
lemma ZgH (n:ℕ):
   RingHom.ker (augmentation (K:=K) n).toRingHom=
     Ideal.span (Set.range (fun i:Fin n => (X i:MvPolynomial (Fin n) K))):=by
 have ho : Ideal.ofList (List.ofFn (fun i : Fin n => (X i : MvPolynomial (Fin n) K)))=
     Ideal.span (Set.range (fun i:Fin n => (X i:MvPolynomial (Fin n) K))):=by
   unfold Ideal.ofList
   congr 1
   ext p
   simp only [Set.mem_setOf_eq,List.mem_ofFn,Set.mem_range]
 rw [←ho,ZbT.ZiH]
 ext p
 change aeval (fun _:Fin n => (0:K)) p=0↔constantCoeff p=0
 rw [aeval_zero',Algebra.algebraMap_self]
 rfl
lemma ZbX (g:Fin n→MvPolynomial (Fin n) K)
   (hg:∀i,augmentation n (g i)=0):
   ∃C:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K),C*ᵥ (fun i => X i)=g:=by
 classical
 have hm (i : Fin n) : g i∈Ideal.span (Set.range (fun j : Fin n => (X j : MvPolynomial (Fin n) K))) := by
   rw [←ZgH]
   exact hg i
 choose C hC using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hm i)
 exact ⟨C,funext fun i => hC i⟩
lemma ZiI (I:Ideal (MvPolynomial (Fin n) K))
   (M:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hM:∀i,(M*ᵥ (fun j => X j)) i∈I):
   ∀a∈RingHom.ker (augmentation (K:=K) n).toRingHom,a*M.det∈I:=by
 have hs : Ideal.span (Set.range (fun i : Fin n => (X i : MvPolynomial (Fin n) K)))≤
     ZcU.multColon I M.det:=by
   apply Ideal.span_le.mpr
   rintro x ⟨i,rfl⟩
   exact ZcQ.Zcb I M (fun j => X j)
     (M*ᵥ (fun j => X j)) rfl hM i
 intro a ha
 rw [ZgH] at ha
 have hma:M.det*a∈I:=hs ha
 simpa only [mul_comm] using hma
lemma ZjW (p:Fin n→MvPolynomial (Fin n) K)
   (M:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hM:M*ᵥ (fun j => X j)=p)
   (hirr:∀L N:Ideal (MvPolynomial (Fin n) K),L⊓N=generated p→L=generated p∨N=generated p)
   (lambda:Module.Dual K (MvPolynomial (Fin n) K))
   (hzero:generated p≤Ziq.annihilator lambda)
   (hdet:lambda M.det≠0):Ziq.annihilator lambda=generated p:=by
 let I:Ideal (MvPolynomial (Fin n) K):=Ziq.annihilator lambda
 have hd:M.det∉I:=by
   intro hd
   have hz:=hd 1
   exact hdet (by simpa only [smul_eq_mul,mul_one] using hz)
 have he:=ZhA.ZhR (augmentation (K:=K) n) I (generated p) 1 M.det hirr
   (fun a ha => by simpa only [one_mul] using hzero ha)
   (ZiI (generated p) M (fun i => by rw [hM];exact Ideal.subset_span ⟨i,rfl⟩))
   (by simpa only [one_mul] using hd)
 have hI:ZcU.multColon I 1=I:=by
   ext a
   change 1*a∈I↔a∈I
   rw [one_mul]
 exact hI.symm.trans he
lemma cramer_colon (p g:Fin n→MvPolynomial (Fin n) K)
   (M C V:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) K))
   (hM:M*ᵥ (fun j => X j)=p) (hC:C*ᵥ (fun j => X j)=g) (hV:V*ᵥ g=p)
   (hirr:∀L N:Ideal (MvPolynomial (Fin n) K),L⊓N=generated g→L=generated g∨N=generated g)
   (lambda:Module.Dual K (MvPolynomial (Fin n) K))
   (hzero:generated p≤Ziq.annihilator lambda) (hdet:lambda M.det≠0):
   ZcU.multColon (generated p) V.det=generated g:=by
 let I:=generated p
 let J:=generated g
 have hpmem (i:Fin n):p i∈I:=Ideal.subset_span ⟨i,rfl⟩
 have hann:J≤ZcU.multColon I V.det:=by
   apply Ideal.span_le.mpr
   rintro x ⟨i,rfl⟩
   exact ZcQ.Zcb I V g p hV hpmem i
 have hdiff:V.det*C.det-M.det∈I:=by
   rw [←Matrix.det_mul]
   apply Zkn.Zw I (V*C) M
   · intro i
     rw [←Matrix.mulVec_mulVec,hC,hV,hM]
   · intro i
     rw [hM]
     exact hpmem i
 have hfd:V.det*C.det∉I:=by
   intro hbad
   have hm:M.det∈I:=by simpa only [sub_sub_cancel] using I.sub_mem hbad hdiff
   have hz:=hzero hm 1
   exact hdet (by simpa only [smul_eq_mul,mul_one] using hz)
 exact ZhA.ZhR (augmentation (K:=K) n) I J V.det C.det hirr hann
   (ZiI J C (fun i => by rw [hC];exact Ideal.subset_span ⟨i,rfl⟩)) hfd
end Zfv
namespace Zko
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma Zfy (n:ℕ) (S:Finset (Fin (n*2))):
   ZcX.leadingIdeal (Zjs (R:=K) n) (superBasis (R:=K) n) S≤
     Ziq.annihilator
       (Ziq.cyclicMap (bosonicSeed (K:=K) n) (Zjc (K:=K) S)):=by
 obtain ⟨F,u,hFI,hFS,hFD⟩:=ZaB (K:=K) n S
 intro p hp
 change ∀q:B (R:=K) n,bosonicSeed (K:=K) n (Zjc (K:=K) S*(p*q))=0
 intro q
 have hz:=Zez.ZgZ (superBasis (R:=K) n)
   (Zjs (R:=K) n) S F (bosonicSeed (K:=K) n)
   ((u:B (R:=K) n)*Zjc (K:=K) S) hFI hFS hFD p hp
     ((u⁻¹:(B (R:=K) n)ˣ)*q)
 have he:(((u:B (R:=K) n)*Zjc (K:=K) S)*p)*
     ((u⁻¹:(B (R:=K) n)ˣ)*q)=Zjc (K:=K) S*(p*q):=by
   calc
     (((u:B (R:=K) n)*Zjc (K:=K) S)*p)*
         ((u⁻¹:(B (R:=K) n)ˣ)*q)=
       ((u:B (R:=K) n)*(u⁻¹:(B (R:=K) n)ˣ))*(Zjc (K:=K) S*(p*q)):=by ring
     _=_:=by simp only [Units.mul_inv,one_mul]
 rwa [he] at hz
end Zko
namespace Zhy
open MvPolynomial Matrix Zko Zct ZdK
open scoped BigOperators
noncomputable def powers (n:ℕ):Fin n→MvPolynomial (Fin n) ℂ:=
 fun i => ∑a:Fin n,(X a:MvPolynomial (Fin n) ℂ)^(2*i.val+2)
lemma Zlk (n:ℕ):Zfv.generated (powers n)=Zmh.baseIdeal n:=by
 unfold Zfv.generated Zmh.baseIdeal Zmh.powerList Ideal.ofList powers
 congr 1
 ext p
 simp only [Set.mem_range,Set.mem_setOf_eq,List.mem_ofFn]
lemma Zla (n:ℕ):
   Zmh.baseIdeal n≤Ziq.annihilator (bosonicSeed (K:=ℂ) n):=by
 rw [←Zlk]
 apply Ideal.span_le.mpr
 rintro p ⟨i,rfl⟩
 intro q
 exact ZbA (K:=ℂ) n i.val q
lemma ZjX (n:ℕ):bosonicSeed (K:=ℂ) n (Zhi (K:=ℂ) n).det≠0:=by
 rw [bosonicSeed_apply]
 exact Zan.ZV n
lemma Zdb (n:ℕ):
   Ziq.annihilator (bosonicSeed (K:=ℂ) n)=Zmh.baseIdeal n:=by
 rw [←Zlk]
 apply Zfv.ZjW (powers n) (Zhi (K:=ℂ) n)
   (Zbh n)
 · rw [Zlk]
   exact Zmh.irreducible n
 · rw [Zlk]
   exact Zla n
 · exact ZjX n
lemma ZhC (n:ℕ) (f:B (R:=ℂ) n):
   Ziq.annihilator (Ziq.cyclicMap (bosonicSeed (K:=ℂ) n) f)=
     ZcU.multColon (Zmh.baseIdeal n) f:=by
 rw [←Zdb]
 ext p
 change (∀q,(bosonicSeed (K:=ℂ) n) (f*(p*q))=0)↔
   ∀q,(bosonicSeed (K:=ℂ) n) ((f*p)*q)=0
 simp only [mul_assoc]
lemma colon_unit {R:Type*} [CommRing R] (I:Ideal R) (u f:R) (hu:IsUnit u):
   ZcU.multColon I (u*f)=ZcU.multColon I f:=by
 ext p
 change (u*f)*p∈I↔f*p∈I
 rw [mul_assoc,I.unit_mul_mem_iff_mem hu]
lemma Zda {F:Type*} [Field F] {n:ℕ} (hn:0 < n)
   (f:MvPolynomial (Fin n) ℂ→+*F) (hinj:Function.Injective f)
   (c:Fin n→Fin 3) (A:Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ))
   (hA:∀i a,f (A i a)=f (ZhK (K:=ℂ) c)*
     Zmi.signedMatrix c (fun j => f (X j))
       (Zmi.ZkY c (fun j => f (X j))) i a)
   (beta:ℕ→ℕ)
   (hdegree:∀i:Fin n,beta i.val+1+2*(Zmi.ZlI c i).card=
     2-(c i).val+2*ZmH c i):
   ∃g:Fin n→MvPolynomial (Fin n) ℂ,
     Ziq.annihilator
         (Ziq.cyclicMap (bosonicSeed (K:=ℂ) n)
           (Zir.profile c (fun j => (X j:MvPolynomial (Fin n) ℂ))))=
       Zfu.eulerIdeal g∧
     Module.Finite ℂ (MvPolynomial (Fin n) ℂ⧸Zfu.eulerIdeal g)∧
     Module.finrank ℂ (MvPolynomial (Fin n) ℂ⧸Zfu.eulerIdeal g)=
       ∏k∈Finset.range n,(beta k+1):=by
 classical
 obtain ⟨g,V,hg,hV,hp,hhom,hreg,hirr,hlen⟩:=
   Zfu.Zks hn f hinj c A hA beta hdegree
 have hvan (i:Fin n):Zfv.augmentation n (g i)=0:=by
   change aeval (fun _:Fin n => (0:ℂ)) (g i)=0
   rw [aeval_zero',Algebra.algebraMap_self,constantCoeff_eq]
   exact (hhom i).coeff_eq_zero (by simp only [map_zero];omega)
 obtain ⟨G,hG⟩:=Zfv.ZbX g hvan
 have hzero:Zfv.generated (powers n)≤
     Ziq.annihilator (bosonicSeed (K:=ℂ) n):=by
   rw [Zlk]
   exact Zla n
 have hc:=Zfv.cramer_colon (powers n) g (Zhi (K:=ℂ) n) G V
   (Zbh n) hG hp hirr (bosonicSeed (K:=ℂ) n) hzero (ZjX n)
 rw [Zlk,Zay hn f hinj c A V hA hV] at hc
 have hec:Zmi.ZkW (R:=ℂ) c≠0:=by
   intro hz
   have hs:=Zmi.Zig (R:=ℂ) c
   rw [hz,zero_pow (by decide:2≠0)] at hs
   exact zero_ne_one hs
 have he0 : Zmi.ZkW (R:=ℂ) (fun _ : Fin n => (2 : Fin 3))≠0 := by
   intro hz
   have hs:=Zmi.Zig (R:=ℂ) (fun _:Fin n => (2:Fin 3))
   rw [hz,zero_pow (by decide:2≠0)] at hs
   exact zero_ne_one hs
 have hu:IsUnit (C (Zmi.ZkW (R:=ℂ) c*
     Zmi.ZkW (R:=ℂ) (fun _:Fin n => (2:Fin 3))):MvPolynomial (Fin n) ℂ):=
   (isUnit_iff_ne_zero.mpr (mul_ne_zero hec he0)).map (MvPolynomial.C:ℂ→+*MvPolynomial (Fin n) ℂ)
 rw [colon_unit _ _ _ hu] at hc
 refine ⟨g,?_,ZcV.ZkF _ (Zfu.origin_only g V hp),hlen⟩
 rw [ZhC]
 exact hc
end Zhy
open scoped BigOperators
namespace Zcs
open scoped BigOperators
variable {K B E α:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup E] [Module B E] [Module K E] [IsScalarTower K B E]
 [Fintype α] [LinearOrder α]
noncomputable def higher (b:Module.Basis α B E) (i:α):Submodule B E:=
 Submodule.span B (b '' {j | i < j})
noncomputable def leading (I:Submodule B E) (b:Module.Basis α B E) (i:α):Submodule B B:=
 (I⊔higher b i).comap (LinearMap.toSpanSingleton B E (b i))
lemma stage_eq (I:Submodule B E) (b:Module.Basis α B E)
   (e:Fin (Fintype.card α) ≃o α) (i:Fin (Fintype.card α)):
   ZcS.stage I (b.reindex e.symm.toEquiv) (i.val+1)=I⊔higher b (e i):=by
 classical
 unfold ZcS.stage higher
 congr 2
 ext z
 constructor
 · rintro ⟨j,hj,rfl⟩
   refine ⟨e j,?_,?_⟩
   · apply e.strictMono
     change i.val < j.val
     change i.val+1≤j.val at hj
     omega
   · simp only [Module.Basis.reindex_apply,OrderIso.toEquiv_symm,Equiv.symm_symm,OrderIso.coe_toEquiv]
 · rintro ⟨j,hj,rfl⟩
   refine ⟨e.symm j,?_,?_⟩
   · change i.val+1≤(e.symm j).val
     have hij:i < e.symm j:=by
       apply (e.lt_iff_lt).mp
       change e i < j at hj
       simpa only [e.apply_symm_apply] using hj
     change i.val < (e.symm j).val at hij
     omega
   · simp only [Module.Basis.reindex_apply,OrderIso.toEquiv_symm,Equiv.symm_symm,OrderIso.coe_toEquiv,OrderIso.apply_symm_apply]
lemma ZmQ (I:Submodule B E) (b:Module.Basis α B E)
   (e:Fin (Fintype.card α) ≃o α) (i:Fin (Fintype.card α)):
   LinearMap.ker (Zev.ZjU
     (ZcS.stage I (b.reindex e.symm.toEquiv) (i.val+1))
     ((b.reindex e.symm.toEquiv) i))=leading I b (e i):=by
 rw [stage_eq,Module.Basis.reindex_apply,OrderIso.toEquiv_symm,Equiv.symm_symm]
 ext p
 change (I⊔higher b (e i)).mkQ (p•b (e i))=0↔p•b (e i)∈I⊔higher b (e i)
 exact Submodule.Quotient.mk_eq_zero _
lemma ZhU (I:Submodule B E) (b:Module.Basis α B E)
   (hf:∀i,Module.Finite K (B⧸leading I b i)):
   Module.Finite K (E⧸I)∧Module.finrank K (E⧸I)=
     ∑i,Module.finrank K (B⧸leading I b i):=by
 classical
 let e:=Fintype.orderIsoFinOfCardEq α rfl
 let b':=b.reindex e.symm.toEquiv
 have hf':∀k (hk:k < Fintype.card α),Module.Finite K
     (B⧸LinearMap.ker (Zev.ZjU
       (ZcS.stage I b' (k+1)) (b' ⟨k,hk⟩))):=by
   intro k hk
   rw [ZmQ I b e ⟨k,hk⟩]
   exact hf (e ⟨k,hk⟩)
 obtain ⟨hfinite,hlen⟩:=ZcS.ZhU (K:=K) I b' hf'
 refine ⟨hfinite,hlen.trans ?_⟩
 rw [←Fin.sum_univ_eq_sum_range]
 calc
   (∑i:Fin (Fintype.card α),ZcS.sectorDim (K:=K) I b' i.val)=
       ∑i:Fin (Fintype.card α),Module.finrank K (B⧸leading I b (e i)):=by
     apply Finset.sum_congr rfl
     intro i hi
     rw [ZcS.sectorDim,dif_pos i.isLt,ZmQ I b e i]
   _=∑i,Module.finrank K (B⧸leading I b i):=e.toEquiv.sum_comp (fun i:α => Module.finrank K (B⧸leading I b i))
end Zcs
namespace ZcW
variable {K B E:Type*} [Field K] [CommRing B] [Algebra K B]
 [AddCommGroup E] [Module B E] [Module K E] [IsScalarTower K B E]
lemma ZhU (S T U:Submodule B E) (hST:S≤T) (hTU:T≤U)
   [Module.Finite K (E⧸S)] (d:ℕ)
   (hS:Module.finrank K (E⧸S)=d) (hU:Module.finrank K (E⧸U)=d):
   Module.Finite K (E⧸T)∧Module.finrank K (E⧸T)=d:=by
 let f:=(Submodule.factor hST).restrictScalars K
 have hfs:Function.Surjective f:=Submodule.factor_surjective hST
 letI:Module.Finite K (E⧸T):=Module.Finite.of_surjective f hfs
 let g:=(Submodule.factor hTU).restrictScalars K
 have hgs:Function.Surjective g:=Submodule.factor_surjective hTU
 have hlo:=LinearMap.finrank_le_finrank_of_surjective hgs
 have hhi:=LinearMap.finrank_le_finrank_of_surjective hfs
 exact ⟨inferInstance,le_antisymm (by simpa only [hS] using hhi) (by simpa only [hU] using hlo)⟩
end ZcW
namespace ZdI
open Colex
open scoped BigOperators
variable {K B E ι:Type*} [Field K] [CommRing B] [Algebra K B]
 [Ring E] [Algebra B E] [Module K E] [IsScalarTower K B E]
 [Fintype ι] [LinearOrder ι]
noncomputable local instance colexFintype:Fintype (Colex (Finset ι)):=Fintype.ofEquiv (Finset ι) toColex
lemma higher_eq (b:Module.Basis (Finset ι) B E) (S:Finset ι):
   Zcs.higher (b.reindex toColex) (toColex S)=
     ZcX.higher b S:=by
 unfold Zcs.higher ZcX.higher
 congr 1
 ext z
 constructor
 · rintro ⟨W,hW,rfl⟩
   refine ⟨ofColex W,?_,?_⟩
   · simpa only [Set.mem_setOf_eq,toColex_ofColex] using hW
   · simp only [Module.Basis.reindex_apply,toColex_symm_eq]
 · rintro ⟨W,hW,rfl⟩
   refine ⟨toColex W,hW,?_⟩
   simp only [Module.Basis.reindex_apply,toColex_symm_eq,ofColex_toColex]
lemma leading_eq (I:Submodule B E) (b:Module.Basis (Finset ι) B E) (S:Finset ι):
   Zcs.leading I (b.reindex toColex) (toColex S)=
     ZcX.leadingIdeal I b S:=by
 unfold Zcs.leading ZcX.leadingIdeal
 rw [higher_eq]
 simp only [Module.Basis.reindex_apply,toColex_symm_eq,ofColex_toColex]
lemma ZhU (I:Submodule B E) (b:Module.Basis (Finset ι) B E)
   (hf:∀S,Module.Finite K (B⧸ZcX.leadingIdeal I b S)):
   Module.Finite K (E⧸I)∧Module.finrank K (E⧸I)=
     ∑S:Finset ι,Module.finrank K (B⧸ZcX.leadingIdeal I b S):=by
 classical
 let b':=b.reindex toColex
 have hf':∀W:Colex (Finset ι),Module.Finite K (B⧸Zcs.leading I b' W):=by
   intro W
   obtain ⟨S,rfl⟩:=toColex.surjective W
   rw [leading_eq]
   exact hf S
 obtain ⟨hfinite,hlen⟩:=Zcs.ZhU (K:=K) I b' hf'
 refine ⟨hfinite,hlen.trans ?_⟩
 calc
   (∑W:Colex (Finset ι),Module.finrank K (B⧸Zcs.leading I b' W))=
       ∑S:Finset ι,Module.finrank K (B⧸Zcs.leading I b' (toColex S)):=
     (toColex.sum_comp (fun W:Colex (Finset ι) =>
       Module.finrank K (B⧸Zcs.leading I b' W))).symm
   _=∑S:Finset ι,Module.finrank K (B⧸ZcX.leadingIdeal I b S):=by
     apply Finset.sum_congr rfl
     intro S hS
     exact congrArg (fun J:Submodule B B => Module.finrank K (B⧸J)) (leading_eq I b S)
end ZdI
open scoped TensorProduct
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
lemma Zbu {n:ℕ} (T S:Finset (Fin (n*2)))
   (hseg:∀a∈S,∀j,j∉T→a < j) (H:A (R:=R) n)
   (D P L Z:Finset (Fin n)) (hDP:Disjoint D P)
   (hL:Disjoint (D∪P) L) (hZ:Disjoint (D∪P∪L) Z)
   (hcover:D∪P∪L∪Z=Finset.univ)
   (hneutral:∀i∈Z,(centralDelta (R:=R) i:A (R:=R) n)*H=0)
   (hLater:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T) (r:ℕ):
   ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r∈
       ZgV (R:=R) n S H:=by
 let I:=ZgV (R:=R) n S H
 have hm (r:ℕ):
     ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r∈I:=by
   have hf:=ZN (R:=R) n S H
     (Zhl (R:=R) H D P L Z hDP hL hZ hcover hneutral r)
   have ht:=ZcN (R:=R) n T S hseg L hLater H r
   let M:=Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S
   change (((ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*H)∈M at hf
   change ((ZdJ.moment L (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*H∈M at ht
   change (((ZdJ.moment D (centralY (R:=R)) (centralDelta (R:=R)) r+
     ZdJ.moment P (centralY (R:=R)) (centralDelta (R:=R)) r:
     Subalgebra.center R (A (R:=R) n)):A (R:=R) n)*H)∈M
   have hs:=M.sub_mem hf ht
   simpa only [Subalgebra.coe_add,add_mul,add_sub_cancel_right] using hs
 exact hm r
end Zko
namespace Zko
open scoped BigOperators TensorProduct
variable {R:Type*} [CommRing R]
lemma Zbv (n:ℕ) (T:Finset (Fin (n*2)))
   (N:Finset (Fin n)):
   (∀i∈N,∀t:Fin 2,finProdFinEquiv (i,t)∈T)→
   superProject (R:=R) n T ((Subalgebra.center R (A (R:=R) n)).val (∏i∈N,centralDelta (R:=R) i))=
     (Subalgebra.center R (A (R:=R) n)).val (∏i∈N,centralDelta (R:=R) i):=by
 classical
 induction N using Finset.induction_on with
 | empty => intro hN;simp only [Finset.prod_empty,map_one]
 | @insert i N hi ih =>
   intro hN
   have hiT:=hN i (Finset.mem_insert_self i N)
   have hNT:∀j∈N,∀t:Fin 2,finProdFinEquiv (j,t)∈T:=
     fun j hj t => hN j (Finset.mem_insert_of_mem hj) t
   simp only [Finset.prod_insert hi,map_mul]
   have hv:(Subalgebra.center R (A (R:=R) n)).val (centralDelta (R:=R) i)=
       (centralDelta (R:=R) i:A (R:=R) n):=rfl
   rw [hv,ZcM n T i (hiT 0) (hiT 1),ih hNT]
lemma Zfk (n:ℕ) (T:Finset (Fin (n*2))) (N:Finset (Fin n))
   (hN:∀i∈N,∀t:Fin 2,finProdFinEquiv (i,t)∈T) (H:A (R:=R) n):
   superProject (R:=R) n T ((Subalgebra.center R (A (R:=R) n)).val (∏i∈N,centralDelta (R:=R) i)*H)=
     (Subalgebra.center R (A (R:=R) n)).val (∏i∈N,centralDelta (R:=R) i)*superProject (R:=R) n T H:=by
 rw [map_mul,Zbv n T N hN]
lemma ZeW (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n)
   (N P:Finset (Fin n)) (hi:i∉N)
   (hN:∀j∈N,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T) (hp:finProdFinEquiv (i,(1:Fin 2))∉T)
   (H:A (R:=R) n) (hH:superProject (R:=R) n T H=H) (h:ℕ):
   (ZlY (R:=R) n T).mixed (D5P.coeff h
     (ZmO (R:=R) n (insert i N) P (insert i N).card*D5P.C H))=
     (insert i N).card.factorial•
       (-(((D5P.coeff h (ZdJ.denominator P
           (fun j => (MvPolynomial.X j : B (R:=R) n)^2)*
             ∏j∈insert i N,ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2)))*
         (MvPolynomial.X i:B (R:=R) n)^2)•
         ((Subalgebra.center R (A (R:=R) n)).val (∏j∈N,centralDelta (R:=R) j)*H))):=by
 have hd:(Subalgebra.center R (A (R:=R) n)).val (∏j∈insert i N,centralDelta (R:=R) j)=
     (centralDelta (R:=R) i:A (R:=R) n)*
       (Subalgebra.center R (A (R:=R) n)).val (∏j∈N,centralDelta (R:=R) j):=by
   rw [Finset.prod_insert hi]
   exact map_mul (Subalgebra.center R (A (R:=R) n)).val.toRingHom _ _
 rw [Zav,map_nsmul,hd,mul_assoc,ZiR n T i ht hp,
   Zfk n T N hN H,hH]
lemma Zho (n:ℕ) (T:Finset (Fin (n*2))) (H:A (R:=R) n):
   (ZlY (R:=R) n T).series.project (D5P.C H)=
     D5P.C (superProject (R:=R) n T H):=by
 ext h
 change superProject (R:=R) n T (D5P.coeff h (D5P.C H))=
   D5P.coeff h (D5P.C (superProject (R:=R) n T H))
 by_cases hh:h=0
 · subst h
   simp only [D5P.coeff_zero_C]
 · simp only [D5P.coeff_C,hh,Ne.symm hh,if_false,map_zero]
lemma Zcv (n:ℕ) (P:Finset (Fin n)) (k:ℕ):
   Zlm (R:=R) n ((-1:D5P (B (R:=R) n))^k*
     ZdJ.denominator P (fun i => (MvPolynomial.X i:B (R:=R) n)^2))=
   Zkx (R:=R) n ((-1:D5P (Subalgebra.center R (A (R:=R) n)))^k*
     ZdJ.denominator P (centralY (R:=R))):=by
 simp only [map_mul,map_pow,map_neg,map_one]
 rw [Zae]
lemma Zbc (n:ℕ) (T:Finset (Fin (n*2)))
   (P L:Finset (Fin n))
   (hP:∀i∈P,∀t:Fin 2,finProdFinEquiv (i,t)∈T)
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (H:D5P (A (R:=R) n)) (k:ℕ):
   (ZlY (R:=R) n T).series.mixed (ZlZ (R:=R) n P L (k+1)*H)=
     Zkx (R:=R) n
       (((k+1:ℕ):D5P (Subalgebra.center R (A (R:=R) n)))*
         (-1:D5P (Subalgebra.center R (A (R:=R) n)))^(k+1)*
         ZdJ.denominator P (centralY (R:=R))*
         ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^k*
         (-(Zlb (R:=R) n L)))*
       (ZlY (R:=R) n T).series.project H:=by
 rw [ZeV n T P L hP hL H k,Zcv,nsmul_eq_mul]
 simp only [Zit,map_mul,map_pow,map_neg,map_natCast,map_one,mul_assoc]
lemma ZX (n:ℕ) (T:Finset (Fin (n*2)))
   (P L:Finset (Fin n))
   (hP:∀i∈P,∀t:Fin 2,finProdFinEquiv (i,t)∈T)
   (hL:∀i∈L,∀t:Fin 2,finProdFinEquiv (i,t)∉T)
   (H:A (R:=R) n) (hH:superProject (R:=R) n T H=H) (k h:ℕ):
   (ZlY (R:=R) n T).mixed (D5P.coeff h
     (ZlZ (R:=R) n P L (k+1)*D5P.C H))=
     (Subalgebra.center R (A (R:=R) n)).val (D5P.coeff h
       (((k+1:ℕ):D5P (Subalgebra.center R (A (R:=R) n)))*
         (-1:D5P (Subalgebra.center R (A (R:=R) n)))^(k+1)*
         ZdJ.denominator P (centralY (R:=R))*
         ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^k*
         (-(Zlb (R:=R) n L))))*H:=by
 have he:=Zbc (R:=R) n T P L hP hL (D5P.C H) k
 rw [Zho,hH] at he
 have hc:=congrArg (D5P.coeff h) he
 have hv (z:Subalgebra.center R (A (R:=R) n)):
     (Subalgebra.center R (A (R:=R) n)).val.toRingHom z=
       (Subalgebra.center R (A (R:=R) n)).val z:=rfl
 simpa only [Zey.Zic,D5P.coeff_mul_C,
   Zkx,D5P.coeff_map,hv] using hc
end Zko
namespace ZdJ
open scoped BigOperators
variable {R ι:Type*} [CommRing R]
lemma Zio (I:Ideal R) (N P:Finset ι) (y d:ι→R)
   (hd:∀i∈N,d i^2=0)
   (hm:∀r,moment N y d r+moment P y d r∈I)
   (yi:R) (T:D5P R) (h:ℕ)
   (hu:IsUnit ((N.card+1).factorial:R))
   (he:D5P.coeff h
     (D5P.C ((N.card+1).factorial:R)*D5P.C (∏i∈N,d i)*
         (denominator P y*∏i∈N,geom (y i))*(D5P.C yi*geom yi)-
       ((N.card+1:ℕ):D5P R)*(-1:D5P R)^(N.card+1)*
         denominator P y*gammaSeries P y d^N.card*T)∈I):
   D5P.coeff h ((denominator P y*∏i∈N,geom (y i))*(D5P.C yi*geom yi+T))*
     (∏i∈N,d i)∈I:=by
 let A0:D5P R:=D5P.C ((N.card+1).factorial:R)*D5P.C (∏i∈N,d i)*
   (denominator P y*∏i∈N,geom (y i))*(D5P.C yi*geom yi)
 let U:D5P R:=((N.card+1:ℕ):D5P R)*(-1:D5P R)^(N.card+1)*
   denominator P y*T
 have hFG:∀r,D5P.coeff r (gammaSeries P y d+gammaSeries N y d)∈I:=by
   intro r
   simpa only [map_add,ZiN,add_comm] using hm r
 have hr:=ZaT I (gammaSeries P y d) (gammaSeries N y d) U hFG N.card h
 have hnew:D5P.coeff h (A0-U*(-gammaSeries N y d)^N.card)∈I:=by
   have hsum:=I.add_mem he hr
   have heq:A0-U*(-gammaSeries N y d)^N.card=
       (A0-((N.card+1:ℕ):D5P R)*(-1:D5P R)^(N.card+1)*
         denominator P y*gammaSeries P y d^N.card*T)+
         U*(gammaSeries P y d^N.card-(-gammaSeries N y d)^N.card):=by dsimp [U];ring
   rw [heq,map_add]
   exact hsum
 have hsign:(-1:D5P R)^(N.card+1)*(-1:D5P R)^N.card=-1:=by
   have hs:(-1:D5P R)^N.card*(-1:D5P R)^N.card=1:=by
     rw [←mul_pow]
     simp only [neg_mul_neg,one_mul,one_pow]
   calc
     (-1:D5P R)^(N.card+1)*(-1:D5P R)^N.card=
         -((-1:D5P R)^N.card*(-1:D5P R)^N.card):=by rw [pow_succ];ring
     _=-1:=congrArg Neg.neg hs
 have hfact:((N.card+1:ℕ):D5P R)*(N.card.factorial:D5P R)=
     D5P.C ((N.card+1).factorial:R):=by
   simp only [Nat.factorial_succ,map_mul,map_natCast,Nat.cast_mul]
 have hU:U*(-gammaSeries N y d)^N.card=
     -(D5P.C ((N.card+1).factorial:R)*D5P.C (∏i∈N,d i)*
       (denominator P y*∏i∈N,geom (y i))*T):=by
   calc
     U*(-gammaSeries N y d)^N.card=
         (((N.card+1:ℕ):D5P R)*(N.card.factorial:D5P R))*
           ((-1:D5P R)^(N.card+1)*(-1:D5P R)^N.card)*
           D5P.C (∏i∈N,d i)*(denominator P y*∏i∈N,geom (y i))*T:=by
       dsimp [U]
       rw [neg_pow (gammaSeries N y d) N.card,ZkK N y d hd]
       ring
     _=_:=by rw [hfact,hsign];ring
 rw [hU] at hnew
 have hnorm:A0- -(D5P.C ((N.card+1).factorial:R)*D5P.C (∏i∈N,d i)*
       (denominator P y*∏i∈N,geom (y i))*T)=
     D5P.C ((N.card+1).factorial:R)*(D5P.C (∏i∈N,d i)*
       ((denominator P y*∏i∈N,geom (y i))*(D5P.C yi*geom yi+T))):=by dsimp [A0];ring
 rw [hnorm,D5P.coeff_C_mul,D5P.coeff_C_mul,I.unit_mul_mem_iff_mem hu] at hnew
 simpa only [mul_comm] using hnew
end ZdJ
namespace ZbR
variable {R A B:Type*} [CommRing R] [Ring A] [Algebra R A]
 [CommRing B] [Module B A]
lemma ZlH (U T:D5P (Subalgebra.center R A)):U*(-T)=-(U*T):=by ring
lemma ZlM (M:Submodule B A) (F U T:D5P (Subalgebra.center R A))
   (H:A) (h:ℕ)
   (hm:-((Subalgebra.center R A).val (D5P.coeff h F)*H)-
     (Subalgebra.center R A).val (D5P.coeff h (U*(-T)))*H∈M):
   (Subalgebra.center R A).val (D5P.coeff h (F-U*T))*H∈M:=by
 rw [ZlH U T,map_neg (D5P.coeff h),map_neg (Subalgebra.center R A).val] at hm
 rw [neg_mul ((Subalgebra.center R A).val (D5P.coeff h (U*T))) H] at hm
 rw [map_sub (D5P.coeff h),map_sub (Subalgebra.center R A).val,sub_mul]
 convert M.neg_mem hm using 1
 abel
end ZbR
namespace Zko
open scoped BigOperators TensorProduct
variable {R:Type*} [CommRing R]
lemma Zbd (n:ℕ) (T:Finset (Fin (n*2))) (i:Fin n)
   (N P:Finset (Fin n)) (hi:i∉N)
   (hN:∀j∈N,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T) (hp:finProdFinEquiv (i,(1:Fin 2))∉T)
   (H:A (R:=R) n) (hH:superProject (R:=R) n T H=H) (h:ℕ):
   (ZlY (R:=R) n T).mixed (D5P.coeff h
     (ZmO (R:=R) n (insert i N) P (insert i N).card*D5P.C H))=
     -((Subalgebra.center R (A (R:=R) n)).val (D5P.coeff h
       (D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
         D5P.C (∏j∈N,centralDelta (R:=R) j)*
         (ZdJ.denominator P (centralY (R:=R))*
           ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
         (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i))))*H):=by
 classical
 let q:=D5P.coeff h (ZdJ.denominator P
   (fun j => (MvPolynomial.X j : B (R:=R) n)^2)*
     ∏j∈insert i N,ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2))
 have hc:D5P.coeff h
     (D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
       D5P.C (∏j∈N,centralDelta (R:=R) j)*
       (ZdJ.denominator P (centralY (R:=R))*
         ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
       (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i)))=
     ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
       bosonCenter (R:=R) n (q*(MvPolynomial.X i:B (R:=R) n)^2)*
       ∏j∈N,centralDelta (R:=R) j:=by
   have he:D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
       D5P.C (∏j∈N,centralDelta (R:=R) j)*
       (ZdJ.denominator P (centralY (R:=R))*
         ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
       (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i))=
     D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
       D5P.C (∏j∈N,centralDelta (R:=R) j)*D5P.C (centralY (R:=R) i)*
       (ZdJ.denominator P (centralY (R:=R))*
         ∏j∈insert i N,ZdJ.geom (centralY (R:=R) j)):=by
     rw [Finset.prod_insert hi]
     ring
   rw [he,mul_assoc,mul_assoc,D5P.coeff_C_mul,D5P.coeff_C_mul,
     D5P.coeff_C_mul,ZeD]
   rw [map_mul (bosonCenter (R:=R) n) q ((MvPolynomial.X i:B (R:=R) n)^2),Zmj]
   dsimp [q]
   ring
 have hnorm:(Subalgebra.center R (A (R:=R) n)).val (D5P.coeff h
       (D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
         D5P.C (∏j∈N,centralDelta (R:=R) j)*
         (ZdJ.denominator P (centralY (R:=R))*
           ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
         (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i))))*H=
     (N.card+1).factorial•((q*(MvPolynomial.X i:B (R:=R) n)^2)•
       ((Subalgebra.center R (A (R:=R) n)).val (∏j∈N,centralDelta (R:=R) j)*H)):=by
   rw [hc,map_mul (Subalgebra.center R (A (R:=R) n)).val,
     map_mul (Subalgebra.center R (A (R:=R) n)).val,
     map_natCast (Subalgebra.center R (A (R:=R) n)).val,mul_assoc,mul_assoc]
   rw [nsmul_eq_mul]
   congr 1
   exact Zkv (R:=R) n _ _
 rw [ZeW n T i N P hi hN ht hp H hH h,hnorm,
   Finset.card_insert_of_notMem hi,smul_neg]
lemma Zdp (n:ℕ) (S:Finset (Fin (n*2))) (H:A (R:=R) n)
 (x:Subalgebra.center R (A (R:=R) n)):
 x∈ZgV (R:=R) n S H↔
   (Subalgebra.center R (A (R:=R) n)).val x*H∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S:=Iff.rfl
lemma ZaK (n:ℕ) (T S:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a < j) (i:Fin n) (N P L Z:Finset (Fin n))
   (hi:i∉N) (hN:∀j∈N,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (hP:∀j∈P,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T) (hp:finProdFinEquiv (i,(1:Fin 2))∉T)
   (hLater:∀j∈L,∀t:Fin 2,finProdFinEquiv (j,t)∉T)
   (H:A (R:=R) n) (hH:superProject (R:=R) n T H=H)
   (hDP:Disjoint (insert i N) P) (hL:Disjoint (insert i N∪P) L)
   (hZ:Disjoint (insert i N∪P∪L) Z) (hcover:insert i N∪P∪L∪Z=Finset.univ)
   (hneutral:∀j∈Z,(centralDelta (R:=R) j:A (R:=R) n)*H=0)
   (h:ℕ) (hbound:P.card < h+(N.card+1)):
   D5P.coeff h
     (D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
       D5P.C (∏j∈N,centralDelta (R:=R) j)*
       (ZdJ.denominator P (centralY (R:=R))*
         ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
       (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i))-
     ((N.card+1:ℕ):D5P (Subalgebra.center R (A (R:=R) n)))*
       (-1:D5P (Subalgebra.center R (A (R:=R) n)))^(N.card+1)*
       ZdJ.denominator P (centralY (R:=R))*
       ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^N.card*
       Zlb (R:=R) n L)∈ZgV (R:=R) n S H:=by
 have hb:P.card < h+(insert i N).card:=by simpa only [Finset.card_insert_of_notMem hi] using hbound
 have hr:=Zcp (R:=R) H (insert i N) P L Z hDP hL hZ hcover hneutral h (insert i N).card hb
 have hm:=Zgd (R:=R) n T S hcut
   (ZmO (R:=R) n (insert i N) P (insert i N).card*D5P.C H)
   (ZlZ (R:=R) n P L (insert i N).card*D5P.C H) h
   (by simpa only [sub_mul] using hr)
 rw [Zbd n T i N P hi hN ht hp H hH h,
   Finset.card_insert_of_notMem hi,ZX n T P L hP hLater H hH N.card h] at hm
 let A0:D5P (Subalgebra.center R (A (R:=R) n)):=
   D5P.C ((N.card+1).factorial:Subalgebra.center R (A (R:=R) n))*
     D5P.C (∏j∈N,centralDelta (R:=R) j)*
     (ZdJ.denominator P (centralY (R:=R))*
       ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
     (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i))
 let U:D5P (Subalgebra.center R (A (R:=R) n)):=
   ((N.card+1:ℕ):D5P (Subalgebra.center R (A (R:=R) n)))*
     (-1:D5P (Subalgebra.center R (A (R:=R) n)))^(N.card+1)*
     ZdJ.denominator P (centralY (R:=R))*
     ZdJ.gammaSeries P (centralY (R:=R)) (centralDelta (R:=R))^N.card
 let M:=Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S
 change-((Subalgebra.center R (A (R:=R) n)).val (D5P.coeff h A0)*H)-
   (Subalgebra.center R (A (R:=R) n)).val
     (D5P.coeff h (U*(-Zlb (R:=R) n L)))*H∈M at hm
 apply (Zdp n S H _).mpr
 exact ZbR.ZlM M A0 U (Zlb (R:=R) n L) H h hm
end Zko
namespace Zko
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma Zin (n:ℕ) (T S:Finset (Fin (n*2)))
   (hcut:∀a∈S,∀j,j∉T→a < j) (i:Fin n) (N P L Z:Finset (Fin n))
   (hi:i∉N) (hN:∀j∈N,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (hP:∀j∈P,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (ht:finProdFinEquiv (i,(0:Fin 2))∉T) (hp:finProdFinEquiv (i,(1:Fin 2))∉T)
   (hLater:∀j∈L,∀t:Fin 2,finProdFinEquiv (j,t)∉T)
   (H:A (R:=K) n) (hH:superProject (R:=K) n T H=H)
   (hDP:Disjoint (insert i N) P) (hL:Disjoint (insert i N∪P) L)
   (hZ:Disjoint (insert i N∪P∪L) Z) (hcover:insert i N∪P∪L∪Z=Finset.univ)
   (hneutral:∀j∈Z,(centralDelta (R:=K) j:A (R:=K) n)*H=0)
   (hm:∀r,ZdJ.moment N (centralY (R:=K)) (centralDelta (R:=K)) r+
     ZdJ.moment P (centralY (R:=K)) (centralDelta (R:=K)) r∈
       ZgV (R:=K) n S H)
   (h:ℕ) (hbound:P.card < h+(N.card+1)):
   (Subalgebra.center K (A (R:=K) n)).val (D5P.coeff h
     ((ZdJ.denominator P (centralY (R:=K))*
       ∏j∈N,ZdJ.geom (centralY (R:=K) j))*
       (D5P.C (centralY (R:=K) i)*ZdJ.geom (centralY (R:=K) i)+
         Zlb (R:=K) n L)))*
     ((Subalgebra.center K (A (R:=K) n)).val (∏j∈N,centralDelta (R:=K) j)*H)∈
     Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) S:=by
 have he:=ZaK (R:=K) n T S hcut i N P L Z hi hN hP ht hp hLater H hH
   hDP hL hZ hcover hneutral h hbound
 have hu:=ZdJ.Zio (ZgV (R:=K) n S H)
   N P (centralY (R:=K)) (centralDelta (R:=K)) (fun j hj => ZfF (R:=K) j) hm
   (centralY (R:=K) i) (Zlb (R:=K) n L) h (ZdP n (N.card+1)) he
 rw [Zdp] at hu
 simpa only [map_mul,mul_assoc] using hu
end Zko
namespace Zko
open scoped TensorProduct BigOperators
variable {R:Type*} [CommRing R]
lemma Zht (n:ℕ) (S T:Finset (Fin (n*2))) (hST:Disjoint S T):
   ∃u:(B (R:=R) n)ˣ,superBasis (R:=R) n S*superBasis (R:=R) n T=
     (u:B (R:=R) n)•superBasis (R:=R) n (S∪T):=by
 classical
 let ss:Set.powersetCard (Fin (n*2)) S.card:=⟨S,rfl⟩
 let tt:Set.powersetCard (Fin (n*2)) T.card:=⟨T,rfl⟩
 let u:ℤˣ:=(Set.powersetCard.permOfDisjoint (s:=ss) (t:=tt) hST).sign
 have he:=ExteriorAlgebra.basis_mul_of_disjoint (vectorBasis (R:=R) n) ss tt hST
 change fermionBasis (R:=R) n S*fermionBasis (R:=R) n T=
   u•fermionBasis (R:=R) n (S.disjUnion T hST) at he
 rw [Finset.disjUnion_eq_union] at he
 refine ⟨Units.map (Int.castRingHom (B (R:=R) n)).toMonoidHom u,?_⟩
 rw [Zkb,Zkb,D5a.tmul_mul_tmul,one_mul,he,Zil]
 simp only [Zkb,TensorProduct.smul_tmul',smul_eq_mul,Units.coe_map,
   MonoidHom.coe_coe,Int.coe_castRingHom,zsmul_eq_mul,mul_one]
 rfl
noncomputable def pairBits {n:ℕ} (N:Finset (Fin n)):Finset (Fin (n*2)):=
 Finset.univ.filter (fun k => (finProdFinEquiv.symm k).1∈N)
lemma mem_pairBits {n:ℕ} (N:Finset (Fin n)) (k:Fin (n*2)):
 k∈pairBits N↔(finProdFinEquiv.symm k).1∈N:=by simp [pairBits]
lemma ZlR (n:ℕ):pairBits (∅:Finset (Fin n))=∅:=by ext k;simp [mem_pairBits]
lemma ZkX {n:ℕ} (N:Finset (Fin n)) (i:Fin n):
   pairBits (insert i N)=
     {finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}∪pairBits N:=by
 ext k
 obtain ⟨it,rfl⟩:=finProdFinEquiv.surjective k
 obtain ⟨j,t⟩:=it
 have ht:t=0∨t=1:=by omega
 rcases ht with rfl|rfl <;> simp [mem_pairBits,Equiv.apply_eq_iff_eq_symm_apply,and_comm]
lemma Zdd {n:ℕ} (i:Fin n):
   ∃u:(B (R:=R) n)ˣ,(centralDelta (R:=R) i:A (R:=R) n)=
     (u:B (R:=R) n)•superBasis (R:=R) n
       {finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}:=by
 have hne:finProdFinEquiv (i,(0:Fin 2))≠finProdFinEquiv (i,(1:Fin 2)):=by
   intro he
   have hh:=congrArg Prod.snd (finProdFinEquiv.injective he)
   exact (by decide:(0:Fin 2)≠1) hh
 have he:=Zht (R:=R) n {finProdFinEquiv (i,(0:Fin 2))}
   {finProdFinEquiv (i,(1:Fin 2))} (by simpa using hne)
 simpa only [ZiD,ZfA,Finset.singleton_union] using he
lemma Zdx {n:ℕ} (N:Finset (Fin n)):
   ∃u:(B (R:=R) n)ˣ,(Subalgebra.center R (A (R:=R) n)).val (∏i∈N,centralDelta (R:=R) i)=
     (u:B (R:=R) n)•superBasis (R:=R) n (pairBits N):=by
 classical
 induction N using Finset.induction_on with
 | empty => refine ⟨1,?_⟩;simp only [Finset.prod_empty,map_one,ZlR,Zkc,Units.val_one,one_smul]
 | @insert i N hi ih =>
   obtain ⟨u,hu⟩:=ih
   obtain ⟨v,hv⟩:=Zdd (R:=R) i
   let T:Finset (Fin (n*2)):={finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}
   have hd:Disjoint T (pairBits N):=by
     apply Finset.disjoint_left.mpr
     intro k hk hkN
     have hk':(finProdFinEquiv.symm k).1=i:=by
       rcases Finset.mem_insert.mp hk with rfl|hk
       · simp
       · have hk:=Finset.mem_singleton.mp hk
         subst k
         simp
     exact hi (hk' ▸ (mem_pairBits N k).mp hkN)
   obtain ⟨w,hw⟩:=Zht (R:=R) n T (pairBits N) hd
   refine ⟨v*u*w,?_⟩
   rw [Finset.prod_insert hi,map_mul,hu]
   have hv':(Subalgebra.center R (A (R:=R) n)).val (centralDelta (R:=R) i)=
       (v:B (R:=R) n)•superBasis (R:=R) n T:=hv
   rw [hv',smul_mul_assoc,mul_smul_comm,hw,ZkX]
   simp only [Units.val_mul,smul_smul,mul_assoc]
   rfl
lemma Zdw {n:ℕ} (N:Finset (Fin n)) (Z:Finset (Fin (n*2)))
   (hNZ:Disjoint (pairBits N) Z):
   ∃u:(B (R:=R) n)ˣ,
     (Subalgebra.center R (A (R:=R) n)).val (∏i∈N,centralDelta (R:=R) i)*superBasis (R:=R) n Z=
       (u:B (R:=R) n)•superBasis (R:=R) n (pairBits N∪Z):=by
 obtain ⟨u,hu⟩:=Zdx (R:=R) N
 obtain ⟨v,hv⟩:=Zht (R:=R) n (pairBits N) Z hNZ
 refine ⟨u*v,?_⟩
 rw [hu,smul_mul_assoc,hv,smul_smul,Units.val_mul]
end Zko
namespace Zko
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K]
lemma ZcG {n:ℕ} (S:Finset (Fin (n*2))):
   Zjc (K:=K) S=
     ∏i:Fin n,(flagWeight (R:=K) i i)^(S.filter (fun k => (finProdFinEquiv.symm k).1=i)).card:=by
 rw [Zjc,←Finset.prod_fiberwise' S
   (fun k => (finProdFinEquiv.symm k).1) (fun i => flagWeight (R:=K) i i)]
 simp only [Finset.prod_const]
end Zko
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
lemma ZkE {n:ℕ} (P W:Finset (Fin (n*2))) (hPW:Disjoint P W)
   (z:A (R:=R) n)
   (hz:z∈Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) P):
   z*superBasis (R:=R) n W∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) (P∪W):=by
 obtain ⟨a,ha,b,hb,rfl⟩:=Submodule.mem_sup.mp hz
 rw [add_mul]
 apply Submodule.add_mem
 · exact Submodule.mem_sup_left (Zkp.ZmP
     (constantTerm (R:=R) n) (fun sigma s => signedAction (R:=R) sigma s) _ _ ha)
 · exact Submodule.mem_sup_right (ZcX.Zmp (superBasis (R:=R) n)
     (Zhu (R:=R) n) (Zhs (R:=R) n) P W hPW b hb)
lemma ZmR {n:ℕ} (P W:Finset (Fin (n*2))) (hPW:Disjoint P W)
   (q:B (R:=R) n)
   (hq:q•superBasis (R:=R) n P∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) P):
   q∈ZcX.leadingIdeal (Zjs (R:=R) n)
     (superBasis (R:=R) n) (P∪W):=by
 obtain ⟨u,hu⟩:=Zht (R:=R) n P W hPW
 have hz:=ZkE (R:=R) P W hPW _ hq
 rw [smul_mul_assoc,hu] at hz
 let M:=Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) (P∪W)
 have hzu:(u:B (R:=R) n)•(q•superBasis (R:=R) n (P∪W))∈M:=by
   rw [←smul_comm q (u:B (R:=R) n)]
   exact hz
 exact (M.smul_mem_iff_of_isUnit (Units.isUnit u)).mp hzu
lemma Zkd {n:ℕ} (P:Finset (Fin (n*2))) (a:A (R:=R) n)
   (u:(B (R:=R) n)ˣ) (hu:a=(u:B (R:=R) n)•superBasis (R:=R) n P)
   (q:B (R:=R) n)
   (hq:q•a∈Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) P):
   q•superBasis (R:=R) n P∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) P:=by
 let M:=Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) P
 rw [hu,smul_comm q (u:B (R:=R) n)] at hq
 exact (M.smul_mem_iff_of_isUnit (Units.isUnit u)).mp hq
end Zko
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
lemma ZaE (n:ℕ) (T S:Finset (Fin (n*2))) (i:Fin n)
   (N:Finset (Fin n)) (q:B (R:=R) n) (H:A (R:=R) n)
   (hN:∀j∈N,∀t:Fin 2,finProdFinEquiv (j,t)∈T)
   (ht:finProdFinEquiv (i,(0:Fin 2))∈T) (hp:finProdFinEquiv (i,(1:Fin 2))∈T)
   (hH:superProject (R:=R) n T H=H) (t:Fin 2)
   (he:q•(superProject (R:=R) n T
     (odd (R:=R) n (if t=0 then 1 else 0) (centralDelta (R:=R) i:A (R:=R) n))*
       superProject (R:=R) n T ((Subalgebra.center R (A (R:=R) n)).val
         (∏j∈N,centralDelta (R:=R) j)*H))∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S):
   ((MvPolynomial.X i:B (R:=R) n)*q)•
     (atom (R:=R) n i t*((Subalgebra.center R (A (R:=R) n)).val
       (∏j∈N,centralDelta (R:=R) j)*H))∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S:=by
 let M:=Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S
 have ht':t=0∨t=1:=by omega
 rcases ht' with rfl|rfl
 · rw [if_pos rfl,ZmA,map_smul,Zjf,if_pos ht,
     Zfk n T N hN H,hH] at he
   simpa only [smul_mul_assoc,smul_smul,mul_neg,neg_smul,neg_neg,mul_comm] using M.neg_mem he
 · rw [if_neg (by decide : (1 : Fin 2)≠0),ZkU,map_smul,
     Zjf,if_pos hp,Zfk n T N hN H,hH] at he
   simpa only [smul_mul_assoc,smul_smul,mul_comm] using he
lemma ZfD (n:ℕ) (N P L:Finset (Fin n)) (i:Fin n) (h:ℕ):
   D5P.coeff h ((ZdJ.denominator P (centralY (R:=R))*
     ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
     (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i)+
       Zlb (R:=R) n L))=
   bosonCenter (R:=R) n (D5P.coeff h
     ((ZdJ.denominator P (fun j => (MvPolynomial.X j : B (R:=R) n)^2)*
       ∏j∈N,ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2))*
       (D5P.C ((MvPolynomial.X i:B (R:=R) n)^2)*
         ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2)+
         ∑j∈L,D5P.C ((MvPolynomial.X j:B (R:=R) n)^2)*
           ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2)))):=by
 have hF:=ZgL (R:=R) n N P
 have hg (j:Fin n):D5P.map (bosonCenter (R:=R) n)
     (ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2))=
       ZdJ.geom (centralY (R:=R) j):=by
   ext k
   simp only [D5P.coeff_map,ZdJ.geom,D5P.coeff_mk]
   rw [map_pow (bosonCenter (R:=R) n) ((MvPolynomial.X j:B (R:=R) n)^2) k,
     Zmj]
 have hG:D5P.map (bosonCenter (R:=R) n)
     (D5P.C ((MvPolynomial.X i:B (R:=R) n)^2)*
         ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2)+
       ∑j∈L,D5P.C ((MvPolynomial.X j:B (R:=R) n)^2)*
         ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2))=
     D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i)+
       Zlb (R:=R) n L:=by
   simp only [map_add,map_mul,map_sum,D5P.map_C,
     hg,Zmj,Zlb]
 have he:=congrArg (D5P.coeff h)
   (congrArg₂ (fun F G:D5P (Subalgebra.center R (A (R:=R) n)) => F*G) hF hG)
 rw [←map_mul (D5P.map (bosonCenter (R:=R) n)),D5P.coeff_map] at he
 exact he.symm
lemma Zfr (n:ℕ) (S:Finset (Fin (n*2))) (N P L:Finset (Fin n))
   (i:Fin n) (h:ℕ) (H:A (R:=R) n)
   (he:(Subalgebra.center R (A (R:=R) n)).val (D5P.coeff h
     ((ZdJ.denominator P (centralY (R:=R))*
       ∏j∈N,ZdJ.geom (centralY (R:=R) j))*
       (D5P.C (centralY (R:=R) i)*ZdJ.geom (centralY (R:=R) i)+
         Zlb (R:=R) n L)))*
     ((Subalgebra.center R (A (R:=R) n)).val (∏j∈N,centralDelta (R:=R) j)*H)∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S):
   (D5P.coeff h
     ((ZdJ.denominator P (fun j => (MvPolynomial.X j : B (R:=R) n)^2)*
       ∏j∈N,ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2))*
       (D5P.C ((MvPolynomial.X i:B (R:=R) n)^2)*
         ZdJ.geom ((MvPolynomial.X i:B (R:=R) n)^2)+
         ∑j∈L,D5P.C ((MvPolynomial.X j:B (R:=R) n)^2)*
           ZdJ.geom ((MvPolynomial.X j:B (R:=R) n)^2))))•
     ((Subalgebra.center R (A (R:=R) n)).val (∏j∈N,centralDelta (R:=R) j)*H)∈
     Zjs (R:=R) n⊔ZcX.higher (superBasis (R:=R) n) S:=by
 rw [ZfD] at he
 have hv (p:B (R:=R) n) (a:A (R:=R) n):
     (Subalgebra.center R (A (R:=R) n)).val (bosonCenter (R:=R) n p)*a=p•a:=
   Zkv (R:=R) n p a
 simpa only [hv] using he
end Zko
namespace Zjp
open Polynomial
open scoped BigOperators
abbrev Word (n:ℕ):=Fin n→Fin 4
def nextHeight (h:ℕ) (a:Fin 4):ℕ:=if a=0 then h+1 else if a=3 then h-1 else h
def stepWeight (h:ℕ) (a:Fin 4):ℕ:=if a=0 then 2*(h+1) else if a=3 then 2*h else 2*h+1
def data:(n:ℕ)→Word n→ℕ × ℕ
 | 0,w => (0,1)
 | n+1,w =>
   let pa:=Fin.succFunEquiv (Fin 4) n w
   let d:=data n pa.1
   (nextHeight d.1 pa.2,d.2*stepWeight d.1 pa.2)
noncomputable def wordMass (n:ℕ):Polynomial ℕ:=∑w:Word n,monomial (data n w).1 (data n w).2
noncomputable def stepAdd:Polynomial ℕ→+Polynomial ℕ where
 toFun:=ZdL.step
 map_zero':=by simp [ZdL.step]
 map_add' p q:=by
   simp only [ZdL.step,map_add]
   ring
lemma ZmT (h w:ℕ):
   ZdL.step (monomial h w)=
     ∑a:Fin 4,monomial (nextHeight h a) (w*stepWeight h a):=by
 cases h with
 | zero =>
   simp [ZdL.step,Polynomial.derivative_monomial,
     nextHeight,stepWeight,Fin.sum_univ_succ,←Polynomial.C_mul_X_pow_eq_monomial,
     map_mul,map_add]
   ring
 | succ h =>
   rw [ZdL.step,Polynomial.derivative_monomial_succ,Fin.sum_univ_four]
   change _=monomial (h+2) (w*(2*(h+2)))+
     monomial (h+1) (w*(2*(h+1)+1))+
     monomial (h+1) (w*(2*(h+1)+1))+monomial h (w*(2*(h+1)))
   simp only [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_add,map_one,pow_succ]
   simp only [Polynomial.C_ofNat,Nat.cast_id]
   ring
lemma ZmZ (n:ℕ):wordMass (n+1)=ZdL.step (wordMass n):=by
 classical
 have h:=(Equiv.sum_comp (Fin.succFunEquiv (Fin 4) n).symm
   (fun w:Word (n+1) => monomial (data (n+1) w).1 (data (n+1) w).2)).symm
 change wordMass (n+1)=_ at h
 simp only [data,Equiv.apply_symm_apply] at h
 rw [Fintype.sum_prod_type] at h
 rw [h]
 simp_rw [←ZmT]
 exact (map_sum stepAdd (fun w:Word n => monomial (data n w).1 (data n w).2) Finset.univ).symm
lemma wordMass_eq (n:ℕ):wordMass n=ZdL.mass n:=by
 induction n with
 | zero => simp [wordMass,data,ZdL.mass]
 | succ n ih => rw [ZmZ,ih];rfl
lemma total (n:ℕ):(∑w:Word n,(data n w).2)=4^n*n.factorial:=by
 have h:=ZdL.total n
 rw [←wordMass_eq] at h
 simpa only [wordMass,Polynomial.eval_finsetSum,Polynomial.eval_monomial,one_pow,mul_one] using h
end Zjp
namespace Zjp
open scoped BigOperators
def letterBits (a:Fin 4):Finset (Fin 2):=
 if a=0 then ∅ else if a=1 then {0} else if a=2 then {1} else Finset.univ
noncomputable def letterEquiv:Fin 4 ≃ Finset (Fin 2):=
 Equiv.ofBijective letterBits (by decide+kernel)
@[simp] lemma letterEquiv_apply (a:Fin 4):letterEquiv a=letterBits a:=rfl
noncomputable def wordBits {n:ℕ} (w:Word n):Finset (Fin (n*2)):=
 Finset.univ.filter (fun k => (finProdFinEquiv.symm k).2∈letterBits (w (finProdFinEquiv.symm k).1))
noncomputable def bitsWord {n:ℕ} (S:Finset (Fin (n*2))):Word n:=fun i =>
 letterEquiv.symm (Finset.univ.filter (fun t:Fin 2 => finProdFinEquiv (i,t)∈S))
lemma Zjk {n:ℕ} (S:Finset (Fin (n*2))):wordBits (bitsWord S)=S:=by
 ext k
 simp only [wordBits,Finset.mem_filter,Finset.mem_univ,true_and,bitsWord,←letterEquiv_apply,
   Equiv.apply_symm_apply,Finset.mem_filter,Finset.mem_univ,true_and,
   Prod.mk.eta,Equiv.apply_symm_apply]
lemma Ziz {n:ℕ} (w:Word n):bitsWord (wordBits w)=w:=by
 funext i
 apply letterEquiv.injective
 ext t
 simp only [bitsWord,Equiv.apply_symm_apply,Finset.mem_filter,Finset.mem_univ,true_and,
   wordBits,Equiv.symm_apply_apply,letterEquiv_apply]
noncomputable def ZmY (n:ℕ):Word n ≃ Finset (Fin (n*2)) where
 toFun:=wordBits
 invFun:=bitsWord
 left_inv:=Ziz
 right_inv:=Zjk
lemma sum_bits {A:Type*} [AddCommMonoid A] (n:ℕ) (f:Finset (Fin (n*2))→A):
   (∑w:Word n,f (wordBits w))=∑S:Finset (Fin (n*2)),f S:=
 Equiv.sum_comp (ZmY n) f
end Zjp
namespace Zjp
lemma letter_mem (a:Fin 4) (t:Fin 2):
   t∈letterBits a↔a=3∨(a=1∧t=0)∨(a=2∧t=1):=by
 have hh:∀a:Fin 4,∀t:Fin 2,
     t∈letterBits a↔a=3∨(a=1∧t=0)∨(a=2∧t=1):=by decide+kernel
 exact hh a t
end Zjp
namespace Zkq
open Zjp
open scoped BigOperators
variable {n:ℕ}
noncomputable def before (w:Word n) (i:Fin n) (a:Fin 4):Finset (Fin n):=
 Finset.univ.filter (fun j => j < i∧w j=a)
noncomputable def later (i:Fin n):Finset (Fin n):=Finset.univ.filter (fun j => i < j)
noncomputable def neutralSites (w:Word n) (i:Fin n):Finset (Fin n):=before w i 1∪before w i 2
noncomputable def neutralBits (w:Word n) (i:Fin n):Finset (Fin (n*2)):=
 (wordBits w).filter (fun k => (finProdFinEquiv.symm k).1 < i ∧
   (w (finProdFinEquiv.symm k).1=1∨w (finProdFinEquiv.symm k).1=2))
noncomputable def prefixBits (w:Word n) (i:Fin n):Finset (Fin (n*2)):=
 (wordBits w).filter (fun k => (finProdFinEquiv.symm k).1≤ i)
noncomputable def earlierBits (w:Word n) (i:Fin n):Finset (Fin (n*2)):=
 (wordBits w).filter (fun k => (finProdFinEquiv.symm k).1 < i)
noncomputable def suffixBits (w:Word n) (i:Fin n):Finset (Fin (n*2)):=
 (wordBits w).filter (fun k => i < (finProdFinEquiv.symm k).1)
noncomputable def cutBefore (i:Fin n):Finset (Fin (n*2)):=
 Finset.univ.filter (fun k => (finProdFinEquiv.symm k).1 < i)
noncomputable def cutThrough (i:Fin n):Finset (Fin (n*2)):=
 Finset.univ.filter (fun k => (finProdFinEquiv.symm k).1≤ i)
lemma ZmK (w:Word n) (i:Fin n):
   Disjoint (prefixBits w i) (suffixBits w i)∧prefixBits w i∪suffixBits w i=wordBits w:=by
 constructor
 · apply Finset.disjoint_left.mpr
   intro k hk hl
   have hk:=(Finset.mem_filter.mp hk).2
   have hl:=(Finset.mem_filter.mp hl).2
   exact (not_lt_of_ge hk) hl
 · ext k
   by_cases hk:k∈wordBits w <;> simp [prefixBits,suffixBits,hk,le_or_gt]
lemma ZhP (w:Word n) (i:Fin n) (a:Fin 4):i∉before w i a:=by simp [before]
lemma partition (w:Word n) (i:Fin n):
   Disjoint (insert i (before w i 3)) (before w i 0)∧
   Disjoint (insert i (before w i 3)∪before w i 0) (later i)∧
   Disjoint (insert i (before w i 3)∪before w i 0∪later i) (neutralSites w i)∧
   insert i (before w i 3)∪before w i 0∪later i∪neutralSites w i=Finset.univ:=by
 constructor
 · apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only [Finset.mem_insert,before,Finset.mem_filter,Finset.mem_univ,true_and] at hj hk
   omega
 constructor
 · apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only [Finset.mem_union,Finset.mem_insert,before,later,Finset.mem_filter,Finset.mem_univ,true_and] at hj hk
   omega
 constructor
 · apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only [Finset.mem_union,Finset.mem_insert,before,later,neutralSites,
     Finset.mem_filter,Finset.mem_univ,true_and] at hj hk
   omega
 · ext j
   simp only [Finset.mem_union,Finset.mem_insert,before,later,neutralSites,
     Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
   omega
lemma ZfR (w:Word n) (i:Fin n):
   earlierBits w i=Zko.pairBits (before w i 3)∪neutralBits w i:=by
 ext k
 obtain ⟨⟨j,t⟩,rfl⟩:=finProdFinEquiv.surjective k
 simp only [earlierBits,neutralBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
   Equiv.symm_apply_apply,Zko.mem_pairBits,Finset.mem_union,before,letter_mem]
 omega
lemma Zml (w:Word n) (i:Fin n) (hi:w i=3):
   prefixBits w i=Zko.pairBits (insert i (before w i 3))∪neutralBits w i:=by
 ext k
 obtain ⟨⟨j,t⟩,rfl⟩:=finProdFinEquiv.surjective k
 by_cases hji:j=i
 · subst j
   simp only [prefixBits,neutralBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
     Equiv.symm_apply_apply,Zko.mem_pairBits,Finset.mem_union,Finset.mem_insert]
   simp [hi,letterBits]
 · simp only [prefixBits,neutralBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
     Equiv.symm_apply_apply,Zko.mem_pairBits,Finset.mem_union,before,
     Finset.mem_insert,hji,false_or,letter_mem]
   omega
lemma empty_prefix (w:Word n) (i:Fin n) (hi:w i=0):prefixBits w i=earlierBits w i:=by
 ext k
 obtain ⟨⟨j,t⟩,rfl⟩:=finProdFinEquiv.surjective k
 by_cases hji:j=i
 · subst j
   simp only [prefixBits,earlierBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
     Equiv.symm_apply_apply]
   simp [hi,letterBits]
 · simp only [prefixBits,earlierBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
     Equiv.symm_apply_apply,letter_mem]
   omega
lemma ZlK (w:Word n) (i:Fin n) (t:Fin 2)
   (hi:w i=if t=0 then 1 else 2):
   prefixBits w i=insert (finProdFinEquiv (i,t)) (earlierBits w i):=by
 ext k
 obtain ⟨⟨j,u⟩,rfl⟩:=finProdFinEquiv.surjective k
 have he:finProdFinEquiv (j,u)=finProdFinEquiv (i,t)↔j=i∧u=t:=by
   rw [Equiv.apply_eq_iff_eq]
   constructor
   · intro hh
     exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
   · rintro ⟨rfl,rfl⟩
     rfl
 by_cases hji:j=i
 · subst j
   have ht:t=0∨t=1:=by omega
   rcases ht with rfl|rfl
   · simp only [prefixBits,earlierBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
       Equiv.symm_apply_apply,Finset.mem_insert,he]
     simp [hi,letterBits]
   · simp only [prefixBits,earlierBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
       Equiv.symm_apply_apply,Finset.mem_insert,he]
     simp [hi,letterBits]
 · simp only [prefixBits,earlierBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,
     Equiv.symm_apply_apply,Finset.mem_insert,he,hji,false_and,false_or,letter_mem]
   omega
lemma Zem (w:Word n) (i:Fin n):
   Disjoint (Zko.pairBits (before w i 3)) (neutralBits w i):=by
 apply Finset.disjoint_left.mpr
 intro k hk hl
 have hk:=(Zko.mem_pairBits (before w i 3) k).mp hk
 simp only [before,Finset.mem_filter,Finset.mem_univ,true_and] at hk
 have hl:=(Finset.mem_filter.mp hl).2
 omega
lemma Zao (w:Word n) (i:Fin n):
   Disjoint (Zko.pairBits (insert i (before w i 3))) (neutralBits w i):=by
 apply Finset.disjoint_left.mpr
 intro k hk hl
 have hk:=(Zko.mem_pairBits (insert i (before w i 3)) k).mp hk
 simp only [Finset.mem_insert,before,Finset.mem_filter,Finset.mem_univ,true_and] at hk
 have hl:=(Finset.mem_filter.mp hl).2
 omega
lemma Zci (w:Word n) (i:Fin n):neutralBits w i⊆cutBefore i:=by
 intro k hk
 have hk:=(Finset.mem_filter.mp hk).2.1
 simpa only [cutBefore,Finset.mem_filter,Finset.mem_univ,true_and] using hk
lemma ZeC (i:Fin n):cutBefore i⊆cutThrough i:=by
 intro k hk
 have hk:=(Finset.mem_filter.mp hk).2
 exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk.le⟩
lemma Ziy (i j:Fin n) (t u:Fin 2) (hij:i < j):
   finProdFinEquiv (i,t) < finProdFinEquiv (j,u):=by
 change t.val+2*i.val < u.val+2*j.val
 have ht:=t.isLt
 have hu:=u.isLt
 change i.val < j.val at hij
 omega
lemma prefix_cut (w:Word n) (i:Fin n):
   ∀a∈prefixBits w i,∀j,j∉cutThrough i→a < j:=by
 intro a ha j hj
 have ha:=(Finset.mem_filter.mp ha).2
 have hj':i < (finProdFinEquiv.symm j).1:=by
   have hj:¬(finProdFinEquiv.symm j).1≤ i:=by simpa [cutThrough] using hj
   exact lt_of_not_ge hj
 have hh:=Ziy (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).1
   (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm j).2 (ha.trans_lt hj')
 simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using hh
lemma earlier_cut (w:Word n) (i:Fin n):
   ∀a∈earlierBits w i,∀j,j∉cutBefore i→a < j:=by
 intro a ha j hj
 have ha:=(Finset.mem_filter.mp ha).2
 have hj':i≤(finProdFinEquiv.symm j).1:=by
   have hj:¬(finProdFinEquiv.symm j).1 < i:=by simpa [cutBefore] using hj
   exact le_of_not_gt hj
 have hh:=Ziy (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm j).1
   (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm j).2 (ha.trans_le hj')
 simpa only [Prod.mk.eta,Equiv.apply_symm_apply] using hh
end Zkq
namespace Zko
open scoped BigOperators
variable {R:Type*} [CommRing R]
lemma ZfL (n:ℕ) (i:Fin n) (U:Finset (Fin (n*2)))
   (t:Fin 2) (ht:finProdFinEquiv (i,t)∈U):
   (centralDelta (R:=R) i:A (R:=R) n)*superBasis (R:=R) n U=0:=by
 obtain ⟨u,hu⟩:=Zdd (R:=R) i
 have hpair:finProdFinEquiv (i,t)∈
     ({finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}:Finset (Fin (n*2))):=by
   have htt:t=0∨t=1:=by omega
   rcases htt with rfl|rfl <;> simp
 have hd:¬Disjoint
     ({finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}:Finset (Fin (n*2))) U:=by
   intro hd
   exact (Finset.disjoint_left.mp hd) hpair ht
 rw [hu,smul_mul_assoc,Zhu n _ _ hd,smul_zero]
lemma Zhn (n:ℕ) (T U:Finset (Fin (n*2))) (hU:U⊆T):
   superProject (R:=R) n T (superBasis (R:=R) n U)=superBasis (R:=R) n U:=by
 rw [Zik,if_pos hU]
end Zko
namespace Zkq
open Zjp Zko
variable {R:Type*} [CommRing R] {n:ℕ}
lemma ZlJ (w:Word n) (i:Fin n):
   ∀j∈neutralSites w i,(centralDelta (R:=R) j:A (R:=R) n)*
     superBasis (R:=R) n (neutralBits w i)=0:=by
 intro j hj
 simp only [neutralSites,before,Finset.mem_union,Finset.mem_filter,
   Finset.mem_univ,true_and] at hj
 rcases hj with hj|hj
 · apply ZfL n j _ 0
   simp only [neutralBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
   simp [hj.1,hj.2,letterBits]
 · apply ZfL n j _ 1
   simp only [neutralBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
   simp [hj.1,hj.2,letterBits]
lemma Zei (w:Word n) (i:Fin n):
   superProject (R:=R) n (cutBefore i) (superBasis (R:=R) n (neutralBits w i))=
     superBasis (R:=R) n (neutralBits w i):=
 Zhn n _ _ (Zci w i)
lemma Zdr (w:Word n) (i:Fin n):
   superProject (R:=R) n (cutThrough i) (superBasis (R:=R) n (neutralBits w i))=
     superBasis (R:=R) n (neutralBits w i):=
 Zhn n _ _ ((Zci w i).trans (ZeC i))
end Zkq
namespace Zkq
open Zjp Zko
variable {R:Type*} [CommRing R] {n:ℕ}
lemma Zix (w:Word n) (i:Fin n) (a:Fin 4):
   ∀j∈before w i a,∀t:Fin 2,finProdFinEquiv (j,t)∈cutBefore i:=by
 intro j hj t
 have hj:=(Finset.mem_filter.mp hj).2.1
 simpa only [cutBefore,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply] using hj
lemma ZhD (w:Word n) (i:Fin n) (a:Fin 4):
   ∀j∈before w i a,∀t:Fin 2,finProdFinEquiv (j,t)∈cutThrough i:=by
 intro j hj t
 exact ZeC i (Zix w i a j hj t)
lemma ZhO (i:Fin n) (t:Fin 2):finProdFinEquiv (i,t)∈cutThrough i:=by
 simp only [cutThrough,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply,le_refl]
lemma ZhQ (i:Fin n) (t:Fin 2):finProdFinEquiv (i,t)∉cutBefore i:=by
 simp only [cutBefore,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply,lt_irrefl,not_false_eq_true]
lemma ZiO (i:Fin n):
   ∀j∈later i,∀t:Fin 2,finProdFinEquiv (j,t)∉cutThrough i:=by
 intro j hj t
 have hj:=(Finset.mem_filter.mp hj).2
 simpa only [cutThrough,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply] using not_le_of_gt hj
lemma Zdj (i:Fin n):
   ∀j∈insert i (later i),∀t:Fin 2,finProdFinEquiv (j,t)∉cutBefore i:=by
 intro j hj t
 rcases Finset.mem_insert.mp hj with rfl|hj
 · exact ZhQ _ t
 · have hj:=(Finset.mem_filter.mp hj).2
   simpa only [cutBefore,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply] using not_lt_of_ge hj.le
lemma Zeo (w:Word n) (i:Fin n) (t:Fin 2):
   ∀a∈prefixBits w i,a∉({finProdFinEquiv (i,(0:Fin 2)),finProdFinEquiv (i,(1:Fin 2))}:
     Finset (Fin (n*2)))→a < finProdFinEquiv (i,t):=by
 intro a ha han
 obtain ⟨⟨j,u⟩,rfl⟩:=finProdFinEquiv.surjective a
 have hji:j≤ i:=by
   simpa only [prefixBits,Finset.mem_filter,Equiv.symm_apply_apply] using (Finset.mem_filter.mp ha).2
 by_cases he:j=i
 · subst j
   have hu:u=0∨u=1:=by omega
   rcases hu with rfl|rfl <;> simp at han
 · exact Ziy j i u t (lt_of_le_of_ne hji he)
lemma Zgf (w:Word n) (i:Fin n) (t:Fin 2)
   (hi:w i=if t=0 then 1 else 2):
   (centralDelta (R:=R) i:A (R:=R) n)∈
     ZcX.higher (superBasis (R:=R) n) (prefixBits w i):=by
 have ht:t=0∨t=1:=by omega
 rcases ht with rfl|rfl
 · apply Zjy n i (prefixBits w i) 1
   · simp only [prefixBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
     simp [hi,letterBits]
   · exact Zeo w i 1
 · apply Zjy n i (prefixBits w i) 0
   · simp only [prefixBits,wordBits,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
     simp [hi,letterBits]
   · exact Zeo w i 0
lemma Zdz (w:Word n) (i:Fin n):
   Disjoint (before w i 3) (before w i 0)∧
   Disjoint (before w i 3∪before w i 0) (insert i (later i))∧
   Disjoint (before w i 3∪before w i 0∪insert i (later i)) (neutralSites w i)∧
   before w i 3∪before w i 0∪insert i (later i)∪neutralSites w i=Finset.univ:=by
 constructor
 · apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only [before,Finset.mem_filter,Finset.mem_univ,true_and] at hj hk
   omega
 constructor
 · apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only [Finset.mem_union,Finset.mem_insert,before,later,Finset.mem_filter,Finset.mem_univ,true_and] at hj hk
   omega
 constructor
 · apply Finset.disjoint_left.mpr
   intro j hj hk
   simp only [Finset.mem_union,Finset.mem_insert,before,later,neutralSites,
     Finset.mem_filter,Finset.mem_univ,true_and] at hj hk
   omega
 · ext j
   simp only [Finset.mem_union,Finset.mem_insert,before,later,neutralSites,
     Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
   omega
end Zkq
namespace Zkq
open MvPolynomial Zko Zjp
open scoped BigOperators
variable {R:Type*} [CommRing R] {n:ℕ}
noncomputable def rawSeries (w:Word n) (i:Fin n):D5P (B (R:=R) n):=
 ZdJ.denominator (before w i 0) (fun j => (X j : B (R:=R) n)^2)*
   ∏j∈before w i 3,ZdJ.geom ((X j:B (R:=R) n)^2)
noncomputable def rawQ (w:Word n) (i:Fin n) (h:ℕ) (k:Fin n):B (R:=R) n:=
 D5P.coeff h (rawSeries (R:=R) w i*ZdJ.geom ((X k:B (R:=R) n)^2))
noncomputable def rawUp (w:Word n) (i:Fin n) (h:ℕ):B (R:=R) n:=
 D5P.coeff h (rawSeries (R:=R) w i*
   (D5P.C ((X i:B (R:=R) n)^2)*ZdJ.geom ((X i:B (R:=R) n)^2)+
     ∑j∈later i,D5P.C ((X j:B (R:=R) n)^2)*
       ZdJ.geom ((X j:B (R:=R) n)^2)))
lemma rawQ_insert (w:Word n) (i:Fin n) (h:ℕ):
   rawQ (R:=R) w i h i=D5P.coeff h
     (ZdJ.denominator (before w i 0) (fun j => (X j : B (R:=R) n)^2)*
       ∏j∈insert i (before w i 3),ZdJ.geom ((X j:B (R:=R) n)^2)):=by
 unfold rawQ rawSeries
 congr 1
 rw [Finset.prod_insert (ZhP w i 3)]
 ring
end Zkq
namespace Zkq
open MvPolynomial Zko Zjp
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K] {n:ℕ}
lemma ZiJ (w:Word n) (i:Fin n) (hi:w i=3) (h:ℕ)
   (hb:(before w i 0).card < h+(before w i 3).card+1):
   rawQ (R:=K) w i h i∈ZcX.leadingIdeal (Zjs (R:=K) n)
     (superBasis (R:=K) n) (wordBits w):=by
 obtain ⟨hDP,hL,hZ,hcover⟩:=partition w i
 have hbound:(before w i 0).card < h+(insert i (before w i 3)).card:=by
   rw [Finset.card_insert_of_notMem (ZhP w i 3)]
   omega
 have hr:=ZfO (K:=K) (cutThrough i) (prefixBits w i) (prefix_cut w i)
   (superBasis (R:=K) n (neutralBits w i)) (insert i (before w i 3)) (before w i 0) (later i)
   (neutralSites w i) hDP hL hZ hcover (ZlJ (R:=K) w i)
   (ZiO i) h hbound
 rw [←rawQ_insert w i h] at hr
 obtain ⟨u,hu⟩:=Zdw (R:=K) (insert i (before w i 3)) (neutralBits w i)
   (Zao w i)
 have hu':(Subalgebra.center K (A (R:=K) n)).val
     (∏j∈insert i (before w i 3),centralDelta (R:=K) j)*superBasis (R:=K) n (neutralBits w i)=
     (u:B (R:=K) n)•superBasis (R:=K) n (prefixBits w i):=by
   rw [Zml w i hi]
   exact hu
 have hq:=Zkd (R:=K) (prefixBits w i) _ u hu' (rawQ (R:=K) w i h i) hr
 have hs:=ZmR (R:=K) (prefixBits w i) (suffixBits w i) (ZmK w i).1 _ hq
 rwa [(ZmK w i).2] at hs
lemma Zld (w:Word n) (i:Fin n) (hi:w i=0) (h:ℕ)
   (hb:(before w i 0).card < h+(before w i 3).card+1):
   rawUp (R:=K) w i h∈ZcX.leadingIdeal (Zjs (R:=K) n)
     (superBasis (R:=K) n) (wordBits w):=by
 obtain ⟨hDP,hL,hZ,hcover⟩:=partition w i
 obtain ⟨hNP,hNL,hNZ,hNcover⟩:=Zdz w i
 have hm:=Zbu (R:=K) (cutBefore i) (earlierBits w i) (earlier_cut w i)
   (superBasis (R:=K) n (neutralBits w i)) (before w i 3) (before w i 0) (insert i (later i))
   (neutralSites w i) hNP hNL hNZ hNcover (ZlJ (R:=K) w i) (Zdj i)
 have hr:=Zin (K:=K) n (cutBefore i) (earlierBits w i) (earlier_cut w i) i
   (before w i 3) (before w i 0) (later i) (neutralSites w i) (ZhP w i 3)
   (Zix w i 3) (Zix w i 0) (ZhQ i 0) (ZhQ i 1)
   (fun j hj t => (Zdj i) j (Finset.mem_insert_of_mem hj) t)
   (superBasis (R:=K) n (neutralBits w i)) (Zei (R:=K) w i)
   hDP hL hZ hcover (ZlJ (R:=K) w i) hm h (by omega)
 have hraw:=Zfr (R:=K) n (earlierBits w i) (before w i 3) (before w i 0)
   (later i) i h (superBasis (R:=K) n (neutralBits w i)) hr
 obtain ⟨u,hu⟩:=Zdw (R:=K) (before w i 3) (neutralBits w i) (Zem w i)
 have hu':(Subalgebra.center K (A (R:=K) n)).val
     (∏j∈before w i 3,centralDelta (R:=K) j)*superBasis (R:=K) n (neutralBits w i)=
     (u:B (R:=K) n)•superBasis (R:=K) n (earlierBits w i):=by
   rw [ZfR]
   exact hu
 have hq:=Zkd (R:=K) (earlierBits w i) _ u hu' (rawUp (R:=K) w i h) hraw
 have hqp:rawUp (R:=K) w i h•superBasis (R:=K) n (prefixBits w i)∈
     Zjs (R:=K) n⊔ZcX.higher (superBasis (R:=K) n) (prefixBits w i):=by
   rw [empty_prefix w i hi]
   exact hq
 have hs:=ZmR (R:=K) (prefixBits w i) (suffixBits w i) (ZmK w i).1 _ hqp
 rwa [(ZmK w i).2] at hs
end Zkq
namespace Zkq
open MvPolynomial Zko Zjp
open scoped BigOperators
variable {K:Type*} [Field K] [CharZero K] {n:ℕ}
lemma Zgg (w:Word n) (i:Fin n) (t:Fin 2)
   (hi:w i=if t=0 then 1 else 2) (h:ℕ)
   (hb:(before w i 0).card < h+(before w i 3).card+1):
   ((X i:B (R:=K) n)*rawQ (R:=K) w i h i)∈
     ZcX.leadingIdeal (Zjs (R:=K) n) (superBasis (R:=K) n) (wordBits w):=by
 obtain ⟨hDP,hL,hZ,hcover⟩:=partition w i
 have hbound:(before w i 0).card < h+(insert i (before w i 3)).card:=by
   rw [Finset.card_insert_of_notMem (ZhP w i 3)]
   omega
 have hr:=Zds (K:=K) (cutThrough i) (prefixBits w i) (prefix_cut w i)
   (superBasis (R:=K) n (neutralBits w i)) i (before w i 3) (before w i 0) (later i)
   (neutralSites w i) (ZhP w i 3) hDP hL hZ hcover (ZlJ (R:=K) w i)
   (ZiO i) (ZhO i 0) (ZhO i 1)
   (Zgf (R:=K) w i t hi) h hbound (if t=0 then 1 else 0)
 rw [←rawQ_insert w i h] at hr
 have hraw:=ZaE (R:=K) n (cutThrough i) (prefixBits w i) i
   (before w i 3) (rawQ (R:=K) w i h i) (superBasis (R:=K) n (neutralBits w i))
   (ZhD w i 3) (ZhO i 0) (ZhO i 1)
   (Zdr (R:=K) w i) t hr
 obtain ⟨u,hu⟩:=Zdw (R:=K) (before w i 3) (neutralBits w i) (Zem w i)
 have hu':(Subalgebra.center K (A (R:=K) n)).val
     (∏j∈before w i 3,centralDelta (R:=K) j)*superBasis (R:=K) n (neutralBits w i)=
     (u:B (R:=K) n)•superBasis (R:=K) n (earlierBits w i):=by
   rw [ZfR]
   exact hu
 have hbit:finProdFinEquiv (i,t)∉earlierBits w i:=by
   simp only [earlierBits,Finset.mem_filter,Equiv.symm_apply_apply,lt_irrefl,and_false,not_false_eq_true]
 obtain ⟨v,hv⟩:=Zht (R:=K) n {finProdFinEquiv (i,t)} (earlierBits w i)
   (Finset.disjoint_singleton_left.mpr hbit)
 have ha:atom (R:=K) n i t*((Subalgebra.center K (A (R:=K) n)).val
     (∏j∈before w i 3,centralDelta (R:=K) j)*superBasis (R:=K) n (neutralBits w i))=
     ((u*v:(B (R:=K) n)ˣ):B (R:=K) n)•superBasis (R:=K) n (prefixBits w i):=by
   rw [hu',mul_smul_comm,ZfA,hv,smul_smul,Finset.singleton_union,
     ←ZlK w i t hi,Units.val_mul]
 have hq:=Zkd (R:=K) (prefixBits w i) _ (u*v) ha
   ((X i:B (R:=K) n)*rawQ (R:=K) w i h i) hraw
 have hs:=ZmR (R:=K) (prefixBits w i) (suffixBits w i) (ZmK w i).1 _ hq
 rwa [(ZmK w i).2] at hs
end Zkq
namespace Zjp
open scoped BigOperators
def occupancy (a:Fin 4):Fin 3:=if a=0 then 0 else if a=3 then 2 else 1
lemma letter_card (a:Fin 4):(letterBits a).card=(occupancy a).val:=by
 have h:∀a:Fin 4,(letterBits a).card=(occupancy a).val:=by decide+kernel
 exact h a
def head {n:ℕ} (w:Word (n+1)):Word n:=fun i => w i.castSucc
def prefixWord {n:ℕ} (w:Word n) (k:ℕ) (hk:k≤n):Word k:=
 fun i => w ⟨i.val,lt_of_lt_of_le i.isLt hk⟩
def height {n:ℕ} (w:Word n) (k:ℕ):ℕ:=
 if hk:k≤n then (data k (prefixWord w k hk)).1 else 0
lemma data_succ {n:ℕ} (w:Word (n+1)):
 data (n+1) w=(nextHeight (data n (head w)).1 (w (Fin.last n)),
   (data n (head w)).2*stepWeight (data n (head w)).1 (w (Fin.last n))):=rfl
lemma height_zero {n:ℕ} (w:Word n):height w 0=0:=by simp [height,data]
lemma height_full {n:ℕ} (w:Word n):height w n=(data n w).1:=by
 rw [height,dif_pos le_rfl]
 rfl
lemma height_head {n:ℕ} (w:Word (n+1)) (k:ℕ) (hk:k≤n):
   height (head w) k=height w k:=by
 rw [height,height,dif_pos hk,dif_pos (hk.trans (Nat.le_succ n))]
 have he:prefixWord (head w) k hk=prefixWord w k (hk.trans (Nat.le_succ n)):=by
   funext j
   rfl
 exact congrArg (fun v:Word k => (data k v).1) he
lemma height_succ {n:ℕ} (w:Word n) (k:ℕ) (hk:k < n):
   height w (k+1)=nextHeight (height w k) (w ⟨k,hk⟩):=by
 rw [height,dif_pos (Nat.succ_le.mpr hk),data_succ,height,dif_pos hk.le]
 have he:head (prefixWord w (k+1) (Nat.succ_le.mpr hk))=prefixWord w k hk.le:=by
   funext j
   rfl
 rw [he]
 rfl
lemma ZmX (h:ℕ) (a:Fin 4):stepWeight h a=2*h+2-(occupancy a).val:=by
 have ha:a=0∨a=1∨a=2∨a=3:=by omega
 rcases ha with rfl|rfl|rfl|rfl <;> simp [stepWeight,occupancy] <;> omega
lemma Zmf (h:ℕ) (a:Fin 4):stepWeight h a≠0↔¬(a=3∧h=0):=by
 have ha:a=0∨a=1∨a=2∨a=3:=by omega
 rcases ha with rfl|rfl|rfl|rfl <;> simp [stepWeight] <;> omega
lemma next_balance (h:ℕ) (a:Fin 4) (ha:stepWeight h a≠0):
   nextHeight h a+(occupancy a).val=h+1:=by
 have hs:a=0∨a=1∨a=2∨a=3:=by omega
 rcases hs with rfl|rfl|rfl|rfl <;> simp [stepWeight,nextHeight,occupancy] at* <;> omega
def Valid {n:ℕ} (w:Word n):Prop:=∀i:Fin n,stepWeight (height w i.val) (w i)≠0
lemma Zji {n:ℕ} (w:Word n) (hv:Valid w) (i:Fin n):
   height w (i.val+1)+(occupancy (w i)).val=height w i.val+1:=by
 rw [height_succ w i.val i.isLt]
 exact next_balance _ _ (hv i)
lemma ZgR {n:ℕ} (w:Word n):
   (data n w).2=∏i:Fin n,stepWeight (height w i.val) (w i):=by
 induction n with
 | zero => simp [data]
 | succ n ih =>
   rw [data_succ,Fin.prod_univ_castSucc,ih (head w)]
   have he:(∏i:Fin n,stepWeight (height (head w) i.val) (head w i))=
       ∏i:Fin n,stepWeight (height w i.castSucc.val) (w i.castSucc):=by
     apply Finset.prod_congr rfl
     intro i hi
     rw [height_head w i.val i.isLt.le]
     rfl
   rw [he,←height_full (head w),height_head w n le_rfl]
   rfl
lemma ZgQ {n:ℕ} (w:Word n):(data n w).2≠0↔Valid w:=by
 rw [ZgR,Finset.prod_ne_zero_iff]
 simp only [Finset.mem_univ,true_implies,Valid]
lemma ZgY {n:ℕ} (w:Word n) (hv:¬Valid w):(data n w).2=0:=by
 by_contra hh
 exact hv ((ZgQ w).mp hh)
lemma Zgx {n:ℕ} (w:Word n):
   (data n w).2=∏i:Fin n,(2*height w i.val+2-(occupancy (w i)).val):=by
 rw [ZgR]
 exact Finset.prod_congr rfl (fun i hi => ZmX _ _)
end Zjp
namespace Zfx
open scoped BigOperators
open ZdJ
variable {R:Type*} [CommRing R] {n:ℕ}
noncomputable def prefixSet (c:ℕ→Fin 3) (t:Fin 3) (k:ℕ):Finset (Fin n):=
 Finset.univ.filter (fun j => j.val < k∧c j.val=t)
lemma ZlV (c:ℕ→Fin 3) (t:Fin 3) (k:ℕ) (hk:k < n):
   prefixSet (n:=n) c t (k+1)=
     if c k=t then insert ⟨k,hk⟩ (prefixSet c t k) else prefixSet c t k:=by
 classical
 by_cases hct:c k=t
 · rw [if_pos hct]
   ext j
   simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
   constructor
   · rintro ⟨hj,hcj⟩
     rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
     · exact Or.inr ⟨hj,hcj⟩
     · exact Or.inl (Fin.ext hj)
   · rintro (rfl|⟨hj,hcj⟩)
     · exact ⟨Nat.lt_succ_self k,hct⟩
     · exact ⟨hj.trans (Nat.lt_succ_self k),hcj⟩
 · rw [if_neg hct]
   ext j
   simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and]
   constructor
   · rintro ⟨hj,hcj⟩
     refine ⟨?_,hcj⟩
     have hne:j.val≠k:=fun he => hct (he ▸ hcj)
     omega
   · rintro ⟨hj,hcj⟩
     exact ⟨hj.trans (Nat.lt_succ_self k),hcj⟩
lemma ZiV (c:ℕ→Fin 3) (t:Fin 3) (k:ℕ) (hk:k < n):
 (⟨k,hk⟩:Fin n)∉prefixSet c t k:=by simp [prefixSet]
lemma Zgr (c:ℕ→Fin 3) (y:ℕ→R) (k:ℕ) (hk:k≤n):
   series c y k=denominator (prefixSet (n:=n) c 0 k) (fun j => y j.val)*
     ∏j∈prefixSet (n:=n) c 2 k,geom (y j.val):=by
 classical
 induction k with
 | zero => simp [series,prefixSet,denominator]
 | succ k ih =>
   have hkn:k < n:=Nat.lt_of_succ_le hk
   have ih:=ih hkn.le
   have hc:c k=0∨c k=1∨c k=2:=by omega
   rcases hc with hc|hc|hc
   · rw [series,if_pos hc,ZlV c 0 k hkn,ZlV c 2 k hkn]
     simp only [hc,if_pos rfl,if_true,show (0 : Fin 3)≠2 by decide,if_false,
       denominator,Finset.prod_insert (ZiV c 0 k hkn),ih]
     ring
   · have hc0 : c k≠0 := by omega
     have hc2:c k≠2:=by omega
     rw [series,if_neg hc0,if_neg hc2,ZlV c 0 k hkn,ZlV c 2 k hkn,
       if_neg hc0,if_neg hc2]
     exact ih
   · have hc0 : c k≠0 := by omega
     rw [series,if_neg hc0,if_pos hc,ZlV c 0 k hkn,ZlV c 2 k hkn,
       if_neg hc0,if_pos hc,Finset.prod_insert (ZiV c 2 k hkn),ih]
     ring
end Zfx
namespace Zfx
variable {n:ℕ}
lemma Zfh (c:ℕ→Fin 3) (h:ℕ→ℕ) (h0:h 0=0)
   (k:ℕ) (hk:k≤n)
   (hstep:∀j,j < k→h (j+1)+(c j).val=h j+1):
   h k+(prefixSet (n:=n) c 2 k).card=(prefixSet (n:=n) c 0 k).card:=by
 classical
 induction k with
 | zero => simp [prefixSet,h0]
 | succ k ih =>
   have hkn:k < n:=Nat.lt_of_succ_le hk
   have hb:=ih hkn.le (fun j hj => hstep j (hj.trans (Nat.lt_succ_self k)))
   have hs:=hstep k (Nat.lt_succ_self k)
   have hc:c k=0∨c k=1∨c k=2:=by omega
   rcases hc with hc|hc|hc
   · rw [ZlV c 2 k hkn,ZlV c 0 k hkn]
     simp only [hc,show (0 : Fin 3)≠2 by decide,if_false,if_pos rfl,if_true,
       Finset.card_insert_of_notMem (ZiV c 0 k hkn)]
     simp only [hc,Fin.val_zero] at hs
     omega
   · have hc0 : c k≠0 := by omega
     have hc2:c k≠2:=by omega
     rw [ZlV c 2 k hkn,ZlV c 0 k hkn,if_neg hc2,if_neg hc0]
     have hcval:(c k).val=1:=by rw [hc];rfl
     rw [hcval] at hs
     omega
   · have hc0 : c k≠0 := by omega
     rw [ZlV c 2 k hkn,ZlV c 0 k hkn,if_pos hc,if_neg hc0,
       Finset.card_insert_of_notMem (ZiV c 2 k hkn)]
     have hcval:(c k).val=2:=by rw [hc];rfl
     rw [hcval] at hs
     omega
def beta (c:ℕ→Fin 3) (h:ℕ→ℕ) (i:ℕ):ℕ:=2*h i+1-(c i).val
lemma beta_degree (c:ℕ→Fin 3) (h:ℕ→ℕ) (i:ℕ)
   (hi:h (i+1)+(c i).val=h i+1):beta c h i+1=2*h i+2-(c i).val:=by
 have hc:=(c i).isLt
 dsimp [beta]
 omega
lemma ZhE (c:ℕ→Fin 3) (h:ℕ→ℕ) (h0:h 0=0)
   (i:ℕ) (hi:i < n) (hstep:∀j,j≤ i→h (j+1)+(c j).val=h j+1):
   beta c h i+1+2*(prefixSet (n:=n) c 2 i).card=
     2-(c i).val+2*(prefixSet (n:=n) c 0 i).card:=by
 have hb:=Zfh c h h0 i hi.le (fun j hj => hstep j hj.le)
 have hs:=hstep i le_rfl
 have hc:=(c i).isLt
 dsimp [beta]
 omega
end Zfx
namespace Zjp
lemma ZlN (a:Fin 4):occupancy a=0↔a=0:=by
 have h:∀a:Fin 4,occupancy a=0↔a=0:=by decide+kernel
 exact h a
lemma Zmy (a:Fin 4):occupancy a=2↔a=3:=by
 have h:∀a:Fin 4,occupancy a=2↔a=3:=by decide+kernel
 exact h a
lemma Zmx (a:Fin 4):occupancy a=1↔a=1∨a=2:=by
 have h:∀a:Fin 4,occupancy a=1↔a=1∨a=2:=by decide+kernel
 exact h a
lemma Zlh {n:ℕ} (w:Word n) (i:Fin n):
   ((wordBits w).filter (fun k => (finProdFinEquiv.symm k).1=i)).card=(occupancy (w i)).val:=by
 classical
 rw [←letter_card]
 apply Finset.card_bij (fun k hk => (finProdFinEquiv.symm k).2)
 · intro k hk
   have hki:=(Finset.mem_filter.mp hk).2
   have hkw:=(Finset.mem_filter.mp hk).1
   simp only [wordBits,Finset.mem_filter,Finset.mem_univ,true_and] at hkw
   simpa only [hki] using hkw
 · intro k hk l hl he
   apply finProdFinEquiv.symm.injective
   apply Prod.ext
   · exact (Finset.mem_filter.mp hk).2.trans (Finset.mem_filter.mp hl).2.symm
   · exact he
 · intro t ht
   refine ⟨finProdFinEquiv (i,t),?_,?_⟩
   · simp only [Finset.mem_filter,wordBits,Finset.mem_univ,true_and,
       Equiv.symm_apply_apply]
     exact ⟨ht,True.intro⟩
   · simp only [Equiv.symm_apply_apply]
end Zjp
namespace Zkq
open Zjp Zfx
variable {n:ℕ}
def code (w:Word n) (k:ℕ):Fin 3:=if hk:k < n then occupancy (w ⟨k,hk⟩) else 0
lemma code_fin (w:Word n) (j:Fin n):code w j.val=occupancy (w j):=by simp [code,j.isLt]
lemma Zjt (w:Word n) (hv:Valid w) (k:ℕ) (hk:k < n):
   height w (k+1)+(code w k).val=height w k+1:=by
 simpa only [code,dif_pos hk] using Zji w hv ⟨k,hk⟩
lemma Zju (w:Word n) (i:Fin n):prefixSet (n:=n) (code w) 0 i.val=before w i 0:=by
 ext j
 simp only [prefixSet,before,Finset.mem_filter,Finset.mem_univ,true_and,code_fin,ZlN]
 rfl
lemma Zky (w:Word n) (i:Fin n):prefixSet (n:=n) (code w) 2 i.val=before w i 3:=by
 ext j
 simp only [prefixSet,before,Finset.mem_filter,Finset.mem_univ,true_and,code_fin,Zmy]
 rfl
lemma ZeA (w:Word n) (i:Fin n)
   (hv:∀j:Fin n,j < i→stepWeight (height w j.val) (w j)≠0):
   height w i.val+(before w i 3).card=(before w i 0).card:=by
 have hs:∀j,j < i.val→height w (j+1)+(code w j).val=height w j+1:=by
   intro j hj
   have hjn:j < n:=hj.trans i.isLt
   rw [height_succ w j hjn]
   simpa only [code,dif_pos hjn] using next_balance _ _ (hv ⟨j,hjn⟩ hj)
 have he:=Zfh (code w) (height w) (height_zero w) i.val i.isLt.le hs
 rwa [Zky,Zju] at he
end Zkq
namespace Zjp
lemma Zmm {n:ℕ} (w:Word n) (hv:¬Valid w):
   ∃i:Fin n,w i=3∧height w i.val=0∧
     ∀j:Fin n,j < i→stepWeight (height w j.val) (w j)≠0:=by
 classical
 have hex:∃i:Fin n,stepWeight (height w i.val) (w i)=0:=by
   simpa only [Valid,not_forall,not_not] using hv
 let S:=Finset.univ.filter (fun i:Fin n => stepWeight (height w i.val) (w i)=0)
 have hS:S.Nonempty:=by
   obtain ⟨i,hi⟩:=hex
   exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
 let i:=S.min' hS
 have hiS:i∈S:=Finset.min'_mem S hS
 have hi:stepWeight (height w i.val) (w i)=0:=(Finset.mem_filter.mp hiS).2
 have hb:w i=3∧height w i.val=0:=by
   by_contra hh
   exact ((Zmf _ _).mpr hh) hi
 refine ⟨i,hb.1,hb.2,?_⟩
 intro j hj hjz
 have hjS:j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ j,hjz⟩
 exact (not_lt_of_ge (Finset.min'_le S j hjS)) hj
end Zjp
namespace Zkq
open MvPolynomial Zjp Zko Zfx
open scoped BigOperators
variable {n:ℕ}
noncomputable def ZjM (w:Word n):Fin n→Fin 3:=fun i => occupancy (w i)
lemma Zij (w:Word n):
   Zjc (K:=ℂ) (wordBits w)=Zir.profile (ZjM w)
     (fun j => (X j:MvPolynomial (Fin n) ℂ)):=by
 rw [ZcG]
 unfold Zir.profile
 apply Finset.prod_congr rfl
 intro i hi
 rw [Zlh,ZhV]
 rfl
lemma Zge (w:Word n) (i:Fin n):
   Zmi.ZlI (ZjM w) i=prefixSet (n:=n) (code w) 2 i.val:=by
 ext j
 simp [Zmi.ZlI,prefixSet,code_fin,ZjM]
lemma Zgn (w:Word n) (i:Fin n):
   Zct.ZmH (ZjM w) i=(prefixSet (n:=n) (code w) 0 i.val).card:=by
 unfold Zct.ZmH
 congr 1
 ext j
 simp [prefixSet,code_fin,ZjM]
lemma Zjl (w:Word n) (hv:Valid w):
   (∏k∈Finset.range n,(beta (code w) (height w) k+1))=(data n w).2:=by
 calc
   (∏k∈Finset.range n,(beta (code w) (height w) k+1))=
       ∏k∈Finset.range n,(2*height w k+2-(code w k).val):=by
     apply Finset.prod_congr rfl
     intro k hk
     exact beta_degree _ _ k (Zjt w hv k (Finset.mem_range.mp hk))
   _=∏i:Fin n,(2*height w i.val+2-(occupancy (w i)).val):=by
     rw [←Fin.prod_univ_eq_prod_range]
     apply Finset.prod_congr rfl
     intro i hi
     rw [code_fin]
   _=(data n w).2:=(Zgx w).symm
lemma Ziu (w:Word n) (hv:Valid w):
   ∃J:Ideal (B (R:=ℂ) n),
     ZcX.leadingIdeal (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w)≤J∧
     Module.Finite ℂ (B (R:=ℂ) n⧸J)∧Module.finrank ℂ (B (R:=ℂ) n⧸J)=(data n w).2:=by
 classical
 by_cases hn:0 < n
 · let P:=MvPolynomial (Fin n) ℂ
   let F:=FractionRing P
   let f:P→+*F:=algebraMap P F
   have hinj:Function.Injective f:=IsFractionRing.injective P F
   obtain ⟨A,hA⟩:=Zct.ZeH f hinj (ZjM w)
   have hd:∀i:Fin n,beta (code w) (height w) i.val+1+
       2*(Zmi.ZlI (ZjM w) i).card=
     2-(ZjM w i).val+2*Zct.ZmH (ZjM w) i:=by
     intro i
     rw [Zge,Zgn]
     have hb:=ZhE (code w) (height w) (height_zero w) i.val i.isLt
       (fun j hj => Zjt w hv j (hj.trans_lt i.isLt))
     simpa only [code_fin,ZjM] using hb
   obtain ⟨g,hann,hfin,hlen⟩:=Zhy.Zda hn f hinj
     (ZjM w) A hA (beta (code w) (height w)) hd
   refine ⟨Zfu.eulerIdeal g,?_,hfin,hlen.trans (Zjl w hv)⟩
   have hl:=Zfy (K:=ℂ) n (wordBits w)
   rw [Zij,hann] at hl
   exact hl
 · have hn0:n=0:=Nat.eq_zero_of_not_pos hn
   subst n
   have hbits:wordBits w=∅:=by
     ext j
     exact Fin.elim0 j
   have hprof:Zjc (K:=ℂ) (wordBits w)=1:=by rw [hbits,Zjc];simp
   have hcyc:Ziq.cyclicMap (bosonicSeed (K:=ℂ) 0) (1:B (R:=ℂ) 0)=bosonicSeed (K:=ℂ) 0:=by
     apply LinearMap.ext
     intro q
     change bosonicSeed (K:=ℂ) 0 ((1:B (R:=ℂ) 0)•q)=bosonicSeed (K:=ℂ) 0 q
     rw [one_smul]
   refine ⟨Zmh.baseIdeal 0,?_,
     ZcV.ZkF _ (Zmh.origin_only 0),?_⟩
   · have hl:=Zfy (K:=ℂ) 0 (wordBits w)
     rw [hprof,hcyc,Zhy.Zdb] at hl
     exact hl
   · simpa only [Finset.range_zero,Finset.prod_empty,data] using Zmh.length 0
end Zkq
namespace Zkq
open MvPolynomial Zko Zjp
open scoped BigOperators
variable {R:Type*} [CommRing R] {n:ℕ}
lemma rawQ_zero (w:Word n) (i:Fin n) (k:Fin n):rawQ (R:=R) w i 0 k=1:=by
 have hg (j:Fin n):D5P.constantCoeff
     (ZdJ.geom ((X j:B (R:=R) n)^2))=1:=by
   rw [←D5P.coeff_zero_eq_constantCoeff_apply]
   simp only [ZdJ.geom,D5P.coeff_mk,pow_zero]
 have hl (j:Fin n):D5P.constantCoeff
     (ZdJ.linear ((X j:B (R:=R) n)^2))=1:=by
   simp [ZdJ.linear]
 unfold rawQ rawSeries
 rw [D5P.coeff_zero_eq_constantCoeff_apply]
 simp only [ZdJ.denominator,map_mul,map_prod,hg,hl,
   Finset.prod_const_one,one_mul]
lemma Zjv (F:D5P (B (R:=R) n)) (y:B (R:=R) n) (h:ℕ):
   D5P.coeff h (F*(D5P.C y*ZdJ.geom y))=
     y*D5P.coeff h (F*ZdJ.geom y):=by
 rw [show F*(D5P.C y*ZdJ.geom y)=
     D5P.C y*(F*ZdJ.geom y) by ring,D5P.coeff_C_mul]
lemma rawUp_sum (w:Word n) (i:Fin n) (h:ℕ):
   rawUp (R:=R) w i h=∑j∈Finset.univ.filter (fun j : Fin n => i ≤ j),
     (X j:B (R:=R) n)^2*rawQ (R:=R) w i h j:=by
 classical
 have his:i∉later i:=by simp [later]
 have he : insert i (later i)=Finset.univ.filter (fun j : Fin n => i ≤ j) := by
   ext j
   simp only [Finset.mem_insert,later,Finset.mem_filter,Finset.mem_univ,true_and]
   omega
 unfold rawUp
 rw [show D5P.C ((X i:B (R:=R) n)^2)*ZdJ.geom ((X i:B (R:=R) n)^2)+
     (∑j∈later i,D5P.C ((X j:B (R:=R) n)^2)*ZdJ.geom ((X j:B (R:=R) n)^2))=
     ∑j∈insert i (later i),D5P.C ((X j:B (R:=R) n)^2)*ZdJ.geom ((X j:B (R:=R) n)^2) by
       rw [Finset.sum_insert his],Finset.mul_sum,map_sum,he]
 apply Finset.sum_congr rfl
 intro j hj
 exact Zjv _ _ _
lemma sum_Ico_fin {A:Type*} [AddCommMonoid A] (i:Fin n) (f:ℕ→A):
   (∑k∈Finset.Ico i.val n,f k)=∑j∈Finset.univ.filter (fun j:Fin n => i≤j),f j.val:=by
 classical
 have hs : Finset.Ico i.val n=(Finset.range n).filter (fun k => i.val ≤ k) := by
   ext k
   simp only [Finset.mem_Ico,Finset.mem_filter,Finset.mem_range]
   omega
 rw [hs,Finset.sum_filter,Finset.sum_filter]
 exact (Fin.sum_univ_eq_sum_range (fun k => if i.val≤k then f k else 0) n).symm
end Zkq
namespace Zkq
open MvPolynomial Zko Zjp Zfx
open scoped BigOperators
variable {n:ℕ}
lemma Zlo (j:Fin n):coordinate n j.val=(X j:MvPolynomial (Fin n) ℂ):=by
 rw [coordinate,dif_pos j.isLt]
lemma Zls (w:Word n) (i k:Fin n):
   evaluation (code w) (fun j => (coordinate n j)^2) (height w) i.val k.val=
     rawQ (R:=ℂ) w i (height w i.val) k:=by
 unfold evaluation rawQ rawSeries
 rw [Zgr (code w) (fun j => (coordinate n j)^2) i.val i.isLt.le,
   Zju,Zky]
 simp only [Zlo]
lemma ZjD (w:Word n) (i:Fin n) (hi:w i=0):
   generator n (code w) (fun j => (coordinate n j)^2) (coordinate n) (height w) i.val=
     rawUp (R:=ℂ) w i (height w i.val):=by
 have hc:code w i.val=0:=by rw [code_fin,hi];rfl
 rw [generator,if_pos hc,sum_Ico_fin i]
 rw [rawUp_sum]
 apply Finset.sum_congr rfl
 intro j hj
 rw [Zlo,Zls]
lemma ZeP (w:Word n) (i:Fin n) (hi:w i=1∨w i=2):
   generator n (code w) (fun j => (coordinate n j)^2) (coordinate n) (height w) i.val=
     (X i:B (R:=ℂ) n)*rawQ (R:=ℂ) w i (height w i.val) i:=by
 have hc:code w i.val=1:=by rw [code_fin];exact (Zmx _).mpr hi
 rw [generator,if_neg (by rw [hc];decide),if_pos hc,Zlo,Zls]
lemma ZhX (w:Word n) (i:Fin n) (hi:w i=3):
   generator n (code w) (fun j => (coordinate n j)^2) (coordinate n) (height w) i.val=
     rawQ (R:=ℂ) w i (height w i.val) i:=by
 have hc:code w i.val=2:=by rw [code_fin,hi];rfl
 rw [generator,if_neg (by rw [hc];decide),if_neg (by rw [hc];decide),Zls]
end Zkq
namespace Zkq
open MvPolynomial Zko Zjp Zfx
open scoped BigOperators
variable {n:ℕ}
lemma Ziv (w:Word n) (hv:Valid w):
   ZlT n (code w) (height w)≤ZcX.leadingIdeal
     (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w):=by
 unfold ZlT Zlx
 apply Ideal.span_le.mpr
 rintro p ⟨i,rfl⟩
 change generator n (code w) (fun j => (coordinate n j)^2) (coordinate n) (height w) i.val∈
   ZcX.leadingIdeal (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w)
 have hb:(before w i 0).card < height w i.val+(before w i 3).card+1:=by
   have he:=ZeA w i (fun j hj => hv j)
   omega
 have hc:w i=0∨w i=1∨w i=2∨w i=3:=by omega
 rcases hc with hc|hc|hc|hc
 · rw [ZjD w i hc]
   exact Zld (K:=ℂ) w i hc (height w i.val) hb
 · rw [ZeP w i (Or.inl hc)]
   exact Zgg (K:=ℂ) w i 0 (by simpa using hc) (height w i.val) hb
 · rw [ZeP w i (Or.inr hc)]
   exact Zgg (K:=ℂ) w i 1 (by simpa using hc) (height w i.val) hb
 · rw [ZhX w i hc]
   exact ZiJ (K:=ℂ) w i hc (height w i.val) hb
lemma Zfe (w:Word n) (hv:Valid w):
   Module.finrank ℂ (B (R:=ℂ) n⧸ZlT n (code w) (height w))=(data n w).2:=by
 rw [ZjO n (code w) (height w) (height_zero w) (Zjt w hv)]
 calc
   (∏k∈Finset.range n,(2*height w k+2-(code w k).val))=
       ∏i:Fin n,(2*height w i.val+2-(occupancy (w i)).val):=by
     rw [←Fin.prod_univ_eq_prod_range]
     apply Finset.prod_congr rfl
     intro i hi
     rw [code_fin]
   _=(data n w).2:=(Zgx w).symm
lemma ZgX (w:Word n) (hv:¬Valid w):
   ZcX.leadingIdeal (Zjs (R:=ℂ) n)
     (superBasis (R:=ℂ) n) (wordBits w)=⊤:=by
 obtain ⟨i,hi,hh,hprev⟩:=Zmm w hv
 have he:=ZeA w i hprev
 rw [hh] at he
 have hb:(before w i 0).card < 0+(before w i 3).card+1:=by omega
 apply (Ideal.eq_top_iff_one _).mpr
 have hr:=ZiJ (K:=ℂ) w i hi 0 hb
 rwa [rawQ_zero] at hr
lemma Zfz (w:Word n):
   Module.Finite ℂ (B (R:=ℂ) n⧸ZcX.leadingIdeal
     (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w))∧
   Module.finrank ℂ (B (R:=ℂ) n⧸ZcX.leadingIdeal
     (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w))=(data n w).2:=by
 classical
 by_cases hv:Valid w
 · obtain ⟨J,hJ,hfin,hlen⟩:=Ziu w hv
   letI:Module.Finite ℂ (B (R:=ℂ) n⧸ZlT n (code w) (height w)):=
     ZiX n (code w) (height w) (height_zero w) (Zjt w hv)
   exact ZcW.ZhU (ZlT n (code w) (height w))
     (ZcX.leadingIdeal (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w))
     J (Ziv w hv) hJ (data n w).2 (Zfe w hv) hlen
 · rw [ZgX w hv,ZgY w hv]
   exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩
end Zkq
namespace Zko
open Zjp Zkq
open scoped BigOperators
lemma ZbE (n:ℕ):
   Module.finrank ℂ (A (R:=ℂ) n⧸Zjs (R:=ℂ) n)=4^n*n.factorial:=by
 classical
 have hf:∀S:Finset (Fin (n*2)),Module.Finite ℂ
     (B (R:=ℂ) n⧸ZcX.leadingIdeal
       (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) S):=by
   intro S
   obtain ⟨w,rfl⟩:=(ZmY n).surjective S
   exact (Zfz w).1
 obtain ⟨hfinite,hlen⟩:=ZdI.ZhU (K:=ℂ)
   (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) hf
 calc
   Module.finrank ℂ (A (R:=ℂ) n⧸Zjs (R:=ℂ) n)=
     ∑S:Finset (Fin (n*2)),Module.finrank ℂ (B (R:=ℂ) n⧸
       ZcX.leadingIdeal (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) S):=hlen
   _=∑w:Word n,Module.finrank ℂ (B (R:=ℂ) n⧸
       ZcX.leadingIdeal (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) (wordBits w)):=
     (sum_bits n (fun S => Module.finrank ℂ (B (R:=ℂ) n ⧸
       ZcX.leadingIdeal (Zjs (R:=ℂ) n) (superBasis (R:=ℂ) n) S))).symm
   _=∑w:Word n,(data n w).2:=Finset.sum_congr rfl (fun w hw => (Zfz w).2)
   _=4^n*n.factorial:=total n
lemma Zlq (n:ℕ):
   Module.finrank ℂ (A (R:=ℂ) n⧸relations (R:=ℂ) n)=4^n*n.factorial:=by
 have he:(Zjs (R:=ℂ) n).restrictScalars ℂ=relations (R:=ℂ) n:=by
   ext z
   rfl
 have hr:=(Submodule.Quotient.restrictScalarsEquiv ℂ (Zjs (R:=ℂ) n)).finrank_eq
 rw [he] at hr
 exact hr.trans (ZbE n)
end Zko
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_19715.main := by
 intro n
 change Module.finrank ℂ
   (Zko.A (R:=ℂ) n⧸Zko.relations (R:=ℂ) n)=4^n*n.factorial
 exact Zko.Zlq n
