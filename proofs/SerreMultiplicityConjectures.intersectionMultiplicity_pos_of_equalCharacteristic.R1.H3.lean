import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_of_equalCharacteristic_R1
import Mathlib

/-!
The equicharacteristic Cohen structure theorem, Stacks Project, Tag 0C0S.

A residue-field section and minimal generators of the maximal ideal give a
surjection from a power-series ring. The dimension drop forced by any nonzero
kernel element makes this surjection injective.

In characteristic zero the residue field is separably generated over the
chosen subfield. In characteristic p we prove formal smoothness over the
prime field by lifting across square-zero ideals. The Frobenius map lifts
canonically. A maximal subring containing these lifts and mapping injectively
to the residue field must cover it, since a missing pth root extends the subring
by a field.
Adic completeness then lifts the residue-field identity through all powers of
the maximal ideal.
-/

-- Credit: @peters

namespace CohenDimension
open IsLocalRing

theorem one_variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  let P := PowerSeries R
  let c : P →+* R := PowerSeries.constantCoeff
  have ker : Ideal.span ({PowerSeries.X} : Set P) = RingHom.ker c := by
    ext f
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff,RingHom.mem_ker]
  have onto : Function.Surjective c := fun z => ⟨PowerSeries.C z,rfl⟩
  have eq : (P ⧸ Ideal.span ({PowerSeries.X} : Set P)) ≃+* R :=
    (Ideal.quotEquivOfEq ker).trans (RingHom.quotientKerEquivOfSurjective onto)
  have hx : PowerSeries.X ∈ maximalIdeal P := by
    change ¬ IsUnit (PowerSeries.X : PowerSeries R)
    rw [PowerSeries.isUnit_iff_constantCoeff,PowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (R := P) (x := PowerSeries.X) MvPowerSeries.X_mem_nonzeroDivisors hx
  rw [ringKrullDim_eq_of_ringEquiv eq] at h
  exact h.symm

theorem power_series_dimension (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) K) = n := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv]
    simp
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv,one_variable,ih]
    simp

theorem bijective_of_dim {K S : Type*} [Field K] [CommRing S] (n : ℕ)
    (f : MvPowerSeries (Fin n) K →+* S) (hf : Function.Surjective f)
    (dimS : ringKrullDim S=n) : Function.Bijective f := by
  refine ⟨?_,hf⟩
  apply (RingHom.injective_iff_ker_eq_bot f).2
  apply le_antisymm _ bot_le
  intro x hx
  change x=0
  by_contra ne
  have a := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_of_ne_zero ne) hx
  rw [dimS,power_series_dimension] at a
  exact (show ¬ ((n:WithBot ℕ∞)+1 ≤ n) by exact_mod_cast (Nat.not_succ_le_self n)) a

end CohenDimension

namespace CohenExtend

theorem transition {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (h : m≤n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  have cast (j : ℕ) : I^j • (⊤ : Ideal R) ≤ I^j := by simp [smul_eq_mul]
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (cast n),← AdicCompletion.factor_eval_eq_evalₐ I x (cast m)]
  have pr : AdicCompletion.transitionMap I R h ((AdicCompletion.eval I R n) x)=(AdicCompletion.eval I R m) x :=
    AdicCompletion.transitionMap_comp_eval_apply I R h x
  rw [← pr]
  generalize AdicCompletion.eval I R n x = z
  obtain ⟨r,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

theorem extend {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)
    [IsAdicComplete J S] (f : R →+* S) (incl : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* S, ∀ r, g (AdicCompletion.of I R r)=f r := by
  have inclP (n : ℕ) : I^n ≤ (J^n).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    gcongr
  let q n := Ideal.quotientMap (J^n) f (inclP n)
  let stage n := (q n).comp (AdicCompletion.evalₐ I n).toRingHom
  have compat {m n : ℕ} (h : m≤n) : (Ideal.Quotient.factorPow J h).comp (stage n)=stage m := by
    apply RingHom.ext
    intro x
    change Ideal.Quotient.factorPow J h (q n (AdicCompletion.evalₐ I n x))=q m (AdicCompletion.evalₐ I m x)
    rw [← transition I h x]
    generalize AdicCompletion.evalₐ I n x = z
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  let g := IsAdicComplete.liftRingHom J stage @compat
  have eq : (fun r => g (AdicCompletion.of I R r))=fun r => f r := by
    apply IsHausdorff.funext' J
    intro n r
    rw [IsAdicComplete.mk_liftRingHom J stage @compat]
    change q n (AdicCompletion.evalₐ I n (AdicCompletion.of I R r))=_
    rw [AdicCompletion.evalₐ_of]
    rfl
  exact ⟨g,congrFun eq⟩

end CohenExtend

namespace CohenPresentation

theorem series_map {K S : Type*} [Field K] [CommRing S] (J : Ideal S) [IsAdicComplete J S]
    (s : K →+* S) (res : Function.Surjective ((Ideal.Quotient.mk J).comp s))
    {n : ℕ} (x : Fin n → S) (span : Ideal.span (Set.range x)=J) :
    ∃ F : MvPowerSeries (Fin n) K →+* S, Function.Surjective F := by
  classical
  let P := MvPolynomial (Fin n) K
  let I : Ideal P := MvPolynomial.idealOfVars (Fin n) K
  let f : P →+* S := MvPolynomial.eval₂Hom s x
  have px (i:Fin n) : f (MvPolynomial.X i)=x i := MvPolynomial.eval₂Hom_X' s x i
  have pc (a:K) : f (MvPolynomial.C a)=s a := MvPolynomial.eval₂Hom_C s x a
  have sub : I.map f = J := by
    change (Ideal.span (Set.range MvPolynomial.X)).map f=J
    rw [Ideal.map_span,← Set.range_comp]
    simpa only [Function.comp_def,px] using span
  obtain ⟨g,hg⟩ := CohenExtend.extend I J f sub.le
  let F : MvPowerSeries (Fin n) K →+* S := g.comp (MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) K).toRingHom
  have pol (p:P) : F (p : MvPowerSeries (Fin n) K)=f p := by
    change g (MvPowerSeries.toAdicCompletion _ _ (p : MvPowerSeries (Fin n) K))=f p
    rw [MvPowerSeries.toAdicCompletion_coe]
    exact hg p
  have vars (i:Fin n) : F (MvPowerSeries.X i)=x i := by simpa only [MvPolynomial.coe_X,px] using pol (MvPolynomial.X i)
  have coeff (a:K) : F (MvPowerSeries.C a)=s a := by simpa only [MvPolynomial.coe_C,pc] using pol (MvPolynomial.C a)
  let V := Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K))
  have image : V.map F=J := by
    dsimp only [V]
    rw [Ideal.map_span,← Set.range_comp]
    simpa only [Function.comp_def,vars] using span
  have : IsHausdorff (V.map F) S := image ▸ (inferInstance : IsHausdorff J S)
  refine ⟨F,surjective_of_mk_map_comp_surjective (I:=V) F ?_⟩
  rw [image]
  intro y
  obtain ⟨a,ha⟩ := res y
  exact ⟨MvPowerSeries.C a, by simpa only [RingHom.comp_apply,coeff] using ha⟩

theorem from_coefficients (S : Type) [CommRing S] [IsRegularLocalRing S]
    [IsAdicComplete (IsLocalRing.maximalIdeal S) S] (K : Type) [Field K]
    (s : K →+* S) (surj : Function.Surjective ((IsLocalRing.residue S).comp s)) :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) K ≃+* S) := by
  classical
  let m := IsLocalRing.maximalIdeal S
  obtain ⟨b,hcard,hgen⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank (p:=m) m.fg_of_isNoetherianRing
  let e : b ≃ Fin b.card := b.equivFin
  let x (i : Fin b.card) : S := (e.symm i).val
  have range_eq : Set.range x = (b:Set S) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property
    · intro hy
      exact ⟨e ⟨y,hy⟩, by simp [x]⟩
  have gen : Ideal.span (Set.range x)=m := range_eq ▸ hgen
  have dim : ringKrullDim S = b.card := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal (R:=S) |>.symm]
    exact_mod_cast hcard.symm
  obtain ⟨F,onto⟩ := series_map m s surj x gen
  exact ⟨b.card,⟨RingEquiv.ofBijective F (CohenDimension.bijective_of_dim b.card F onto dim)⟩⟩

end CohenPresentation

namespace CohenFields
open IsLocalRing

theorem characteristic_zero_smooth (k L : Type*) [Field k] [Field L] [Algebra k L] [CharZero k] :
    Algebra.FormallySmooth k L := by
  obtain ⟨t,basis⟩ := exists_isTranscendenceBasis k L
  let E := IntermediateField.adjoin k (Set.range ((↑) : t → L))
  have : Algebra.IsAlgebraic E L := basis.isAlgebraic_field
  have : Algebra.IsSeparable E L := inferInstance
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable basis.1

theorem section_of_smooth (S : Type) [CommRing S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [Algebra k S] [Algebra.FormallySmooth k (ResidueField S)] :
    ∃ s : ResidueField S →+* S, Function.Surjective ((residue S).comp s) := by
  let m := maximalIdeal S
  let f : ResidueField S →ₐ[k] S ⧸ m := AlgHom.id k _
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨g.toRingHom,fun x => ⟨x,?_⟩⟩
  exact DFunLike.congr_fun hg x

end CohenFields

namespace CohenSmoothCases
open IsLocalRing

theorem smooth_case (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [Algebra k S] [Algebra.FormallySmooth k (ResidueField S)] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  obtain ⟨s,hs⟩ := CohenFields.section_of_smooth S k
  exact CohenPresentation.from_coefficients S (ResidueField S) s hs

theorem characteristic_zero (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (k : Type) [Field k] [CharZero k] [Algebra k S] :
    ∃ n : ℕ, Nonempty (MvPowerSeries (Fin n) (ResidueField S) ≃+* S) := by
  have := CohenFields.characteristic_zero_smooth k (ResidueField S)
  exact smooth_case S k
end CohenSmoothCases

namespace CohenFrobenius
variable {p : ℕ} [Fact p.Prime] {B K : Type*} [CommRing B] [Field K] [CharP B p] [CharP K p]

theorem base_lift (π : B →+* K) (onto : Function.Surjective π)
    (kill : ∀ b : B, π b=0 → b^p=0) :
    ∃ σ : K →+* B, (∀ b, σ (π b)=b^p) ∧ ∀ k, π (σ k)=k^p := by
  have hk : RingHom.ker π ≤ RingHom.ker (frobenius B p) := fun b hb => kill b hb
  let a := Ideal.Quotient.lift (RingHom.ker π) (frobenius B p) hk
  let σ := a.comp (RingHom.quotientKerEquivOfSurjective onto).symm.toRingHom
  have power (b:B) : σ (π b)=b^p := by
    change a ((RingHom.quotientKerEquivOfSurjective onto).symm (π b)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨σ,power,?_⟩
  intro k
  obtain ⟨b,rfl⟩ := onto k
  rw [power,map_pow]

theorem maximum_range (π : B →+* K) (σ : K →+* B) (back : ∀ k, π (σ k)=k^p) :
    ∃ E : Subring B, σ.range ≤ E ∧ Set.InjOn π E ∧
      ∀ D : Subring B, E ≤ D → Set.InjOn π D → D ≤ E := by
  classical
  let family := {D : Subring B | Set.InjOn π D}
  have good : σ.range ∈ family := by
    rintro u ⟨a,rfl⟩ v ⟨b,rfl⟩ eq
    rw [back,back] at eq
    exact congrArg σ ((frobenius_inj K p) eq)
  have chain_bound (c : Set (Subring B)) (hc : c ⊆ family) (chain : IsChain (· ≤ ·) c)
      (y : Subring B) (hy : y ∈ c) : ∃ U ∈ family, ∀ z ∈ c, z ≤ U := by
    refine ⟨sSup c,?_,fun z hz => le_sSup hz⟩
    intro u hu v hv eq
    obtain ⟨D,hD,huD⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).1 hu
    obtain ⟨F,hF,hvF⟩ := (Subring.mem_sSup_of_directedOn ⟨y,hy⟩ chain.directedOn).1 hv
    obtain ⟨G,hG,DG,FG⟩ := chain.directedOn D hD F hF
    exact (hc hG) (DG huD) (FG hvF) eq
  obtain ⟨E,hbase,maximal⟩ := zorn_le_nonempty₀ family chain_bound σ.range good
  exact ⟨E,hbase,maximal.1,fun D hD hi => maximal.2 hi hD⟩

theorem subring_field (π : B →+* K) (σ : K →+* B) (power : ∀ b, σ (π b)=b^p)
    (E : Subring B) (base : σ.range ≤ E) (inj : Set.InjOn π E) : IsField E := by
  have : Nontrivial B := π.domain_nontrivial
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro a ha
  have nonzero : π a.val ≠ 0 := by
    intro h
    apply ha
    exact Subtype.ext (inj a.property E.zero_mem (h.trans π.map_zero.symm))
  let inv : E := ⟨σ (π a.val)⁻¹,base ⟨_,rfl⟩⟩
  refine ⟨a^(p-1)*inv,?_⟩
  apply Subtype.ext
  change a.val*(a.val^(p-1)*σ (π a.val)⁻¹) = 1
  have hp := (Fact.out : p.Prime).one_le
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hp,← power,← map_mul,mul_inv_cancel₀ nonzero,map_one]

end CohenFrobenius

namespace CohenAdjoin
open Polynomial

theorem section_char_p {p : ℕ} [Fact p.Prime] {B K : Type*} [CommRing B] [Field K]
    [CharP B p] [CharP K p] (π : B →+* K) (onto : Function.Surjective π)
    (kill : ∀ b : B, π b=0 → b^p=0) :
    ∃ s : K →+* B, ∀ x, π (s x)=x := by
  classical
  obtain ⟨σ,power,back⟩ := CohenFrobenius.base_lift π onto kill
  obtain ⟨E,base,inj,maximal⟩ := CohenFrobenius.maximum_range π σ back
  letI := (CohenFrobenius.subring_field π σ power E base inj).toField
  let h : E →+* K := π.comp E.subtype
  have ontoE : Function.Surjective h := by
    intro x
    by_contra! missing
    obtain ⟨b,hb⟩ := onto x
    let c : E := ⟨σ x, base ⟨_,rfl⟩⟩
    let P : E[X] := X^p - C c
    have irreducible : Irreducible P := by
      apply (X_pow_sub_C_irreducible_iff_of_prime (Fact.out : p.Prime)).2
      intro y hy
      have he := congrArg h hy
      rw [map_pow] at he
      have hc : h c=x^p := back x
      rw [hc] at he
      exact missing y ((frobenius_inj K p) he)
    have : Fact (Irreducible P) := ⟨irreducible⟩
    have rootValue : P.eval₂ E.subtype b = 0 := by
      change (X^p-C c).eval₂ E.subtype b=0
      simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
      change b^p=σ x
      rw [← hb,power]
    let e : AdjoinRoot P →+* B := AdjoinRoot.lift E.subtype b rootValue
    have contains : E ≤ e.range := by
      intro a ha
      refine ⟨AdjoinRoot.of P ⟨a,ha⟩,?_⟩
      exact AdjoinRoot.lift_of (i:=E.subtype) (x:=⟨a,ha⟩) rootValue
    have faithful : Set.InjOn π e.range := by
      rintro a ⟨u,rfl⟩ d ⟨v,rfl⟩ eq
      exact congrArg e ((π.comp e).injective eq)
    have belongs : b ∈ E := maximal e.range contains faithful ⟨AdjoinRoot.root P,AdjoinRoot.lift_root rootValue⟩
    exact missing ⟨b,belongs⟩ hb
  let iso := RingEquiv.ofBijective h ⟨h.injective,ontoE⟩
  exact ⟨E.subtype.comp iso.symm.toRingHom,fun x => iso.apply_symm_apply x⟩

end CohenAdjoin

namespace CohenPositive

theorem formally_smooth (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :
    Algebra.FormallySmooth (ZMod p) K := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro B _ _ I square f
  rcases subsingleton_or_nontrivial B with trivial | nontrivial
  · let g : K →ₐ[ZMod p] B :=
      { toFun := fun _ => 0
        map_zero' := rfl
        map_one' := Subsingleton.elim _ _
        map_add' := fun _ _ => Subsingleton.elim _ _
        map_mul' := fun _ _ => Subsingleton.elim _ _
        commutes' := fun _ => Subsingleton.elim _ _ }
    refine ⟨g,AlgHom.ext fun _ => ?_⟩
    exact Subsingleton.elim _ _
  have : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
  let left := (Ideal.Quotient.mk I).comp (RingHom.fst B K)
  let right := f.toRingHom.comp (RingHom.snd B K)
  let A := left.eqLocus right
  have : CharP (B × K) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (B × K)).injective p
  have : CharP A p := A.subtype.charP Subtype.val_injective p
  let π : A →+* K := (RingHom.snd B K).comp A.subtype
  have relation (v:A) : Ideal.Quotient.mk I v.val.1=f v.val.2 := v.property
  have onto : Function.Surjective π := by
    intro k
    obtain ⟨b,h⟩ := Ideal.Quotient.mk_surjective (f k)
    exact ⟨⟨(b,k),h⟩,rfl⟩
  have kill (v:A) (hv : π v=0) : v^p=0 := by
    have second : v.val.2=0 := hv
    have ideal : v.val.1 ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [relation,second,map_zero]
    have powered : v.val.1^p ∈ I^p := Ideal.pow_mem_pow ideal p
    have reduced := (Ideal.pow_le_pow_right (I:=I) (Fact.out : p.Prime).two_le) powered
    rw [square] at reduced
    apply Subtype.ext
    apply Prod.ext
    · exact reduced
    · change v.val.2^p=0
      rw [second,zero_pow (Fact.out : p.Prime).ne_zero]
  obtain ⟨s,section_eq⟩ := CohenAdjoin.section_char_p π onto kill
  let gR : K →+* B := (RingHom.fst B K).comp (A.subtype.comp s)
  have coefficients : gR.comp (algebraMap (ZMod p) K)=algebraMap (ZMod p) B := Subsingleton.elim _ _
  let g : K →ₐ[ZMod p] B := { gR with commutes' := DFunLike.congr_fun coefficients }
  refine ⟨g,AlgHom.ext fun z => ?_⟩
  change Ideal.Quotient.mk I (s z).val.1=f z
  rw [relation]
  exact congrArg f (section_eq z)

end CohenPositive

open IsLocalRing

theorem OMA.solution : OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_pos_of_equalCharacteristic_R1.H3 := by
  intro S _ _ _ k _ _
  obtain ⟨p,char_k⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    letI : Algebra (ZMod p) S := ((algebraMap k S).comp (ZMod.castHom (dvd_refl p) k)).toAlgebra
    have := CohenPositive.formally_smooth p (ResidueField S)
    obtain ⟨n,e⟩ := CohenSmoothCases.smooth_case S (ZMod p)
    exact ⟨ResidueField S,inferInstance,n,e⟩
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨n,e⟩ := CohenSmoothCases.characteristic_zero S k
    exact ⟨ResidueField S,inferInstance,n,e⟩
