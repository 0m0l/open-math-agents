import OMAStatements.S_mo_300948
import Mathlib

open OMA.S_mo_300948 Module LinearMap
open scoped TensorProduct
noncomputable section

namespace Growth

variable (K : Type) [Field K] {R : Type} [Ring R] [Algebra K R] (u v : R)
  (M : Type) [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]

def act : M →ₗ[K] M where
  toFun x := u • x
  map_add' := smul_add u
  map_smul' c x := by
    change u • c • x = c • u • x
    rw [← IsScalarTower.algebraMap_smul R c x, ← IsScalarTower.algebraMap_smul R c (u • x),
      ← mul_smul, ← mul_smul, Algebra.commutes]

def J := range ((act K u M).coprod (act K v M))

def Z := range (act K (u*v) M)

lemma memJ (x : M) : x ∈ J K u v M ↔ ∃ a b : M, u • a + v • b = x := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨a,b,rfl⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨(a,b),rfl⟩

structure Pair : Prop where
  sq : u*u = 0
  sq' : v*v = 0
  comm : u*v = v*u

variable {u v}

def test (h : Pair u v) : J K u v M →ₗ[K] (Z K u v M × Z K u v M) :=
  let f := (act K u M).domRestrict (J K u v M)
  let g := (act K v M).domRestrict (J K u v M)
  (f.codRestrict _ (by
    rintro ⟨x,hx⟩
    obtain ⟨a,b,rfl⟩ := (memJ K u v M x).mp hx
    exact ⟨b, show (u*v) • b = u • (u • a + v • b) by
      rw [smul_add, ← mul_smul, h.sq, zero_smul, zero_add, mul_smul]⟩)).prod
    (g.codRestrict _ (by
      rintro ⟨x,hx⟩
      obtain ⟨a,b,rfl⟩ := (memJ K u v M x).mp hx
      exact ⟨a, show (u*v) • a = v • (u • a + v • b) by
        rw [smul_add, ← mul_smul, ← mul_smul, h.sq', zero_smul, add_zero, h.comm]⟩))

lemma test_zero (h : Pair u v) (x : J K u v M) :
    x ∈ ker (test K M h) ↔ u • (x : M) = 0 ∧ v • (x : M) = 0 := by
  rw [mem_ker, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  rfl

lemma zker (h : Pair u v) : J K u v M ≤ ker (act K (u*v) M) := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := (memJ K u v M x).mp hx
  change (u*v) • (u • a + v • b) = 0
  have ha : u*v*u = 0 := by rw [mul_assoc, ← h.comm, ← mul_assoc, h.sq, zero_mul]
  rw [smul_add, ← mul_smul, ← mul_smul, ha, mul_assoc, h.sq', mul_zero,
    zero_smul, zero_add, zero_smul]

def T (h : Pair u v) := (ker (test K M h)).map (J K u v M).subtype

lemma memT (h : Pair u v) (x : M) :
    x ∈ T K M h ↔ x ∈ J K u v M ∧ u • x = 0 ∧ v • x = 0 := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,(test_zero K M h a).mp ha⟩
  · rintro ⟨hx,hy⟩
    exact ⟨⟨x,hx⟩,(test_zero K M h _).mpr hy,rfl⟩

lemma zle (h : Pair u v) : Z K u v M ≤ T K M h := by
  rintro _ ⟨a,rfl⟩
  apply (memT K M h _).mpr
  change (u*v) • a ∈ J K u v M ∧ u • (u*v) • a = 0 ∧ v • (u*v) • a = 0
  refine ⟨(memJ K u v M _).mpr ⟨v • a,0,by rw [smul_zero,add_zero,mul_smul]⟩,?_,?_⟩
  · rw [← mul_smul, ← mul_assoc, h.sq, zero_mul, zero_smul]
  · rw [h.comm, ← mul_smul, ← mul_assoc, h.sq', zero_mul, zero_smul]

variable [Module.Finite K M]

lemma dims (h : Pair u v) :
    finrank K (J K u v M) = 2 * finrank K (Z K u v M) + finrank K (T K M h) ∧
    finrank K (Z K u v M) ≤ finrank K (T K M h) ∧
    finrank K (J K u v M) ≤ finrank K (ker (act K (u*v) M)) ∧
    finrank K (Z K u v M) + finrank K (ker (act K (u*v) M)) = finrank K M := by
  have hs : Function.Surjective (test K M h) := by
    rintro ⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩⟩
    refine ⟨⟨_,(memJ K u v M _).mpr ⟨b,a,rfl⟩⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change u • (u • b + v • a) = (u*v) • a
      rw [smul_add, ← mul_smul, h.sq, zero_smul, zero_add, mul_smul]
    · change v • (u • b + v • a) = (u*v) • b
      rw [smul_add, ← mul_smul, ← mul_smul, h.sq', zero_smul, add_zero, h.comm]
  refine ⟨?_,Submodule.finrank_mono (zle K M h),Submodule.finrank_mono (zker K M h),
    finrank_range_add_finrank_ker _⟩
  have e := (test K M h).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hs, finrank_top, Module.finrank_prod,
    (Submodule.equivMapOfInjective _ (J K u v M).subtype_injective (ker (test K M h))).finrank_eq] at e
  rw [two_mul]
  exact e.symm

variable [Module.Finite K R]

omit [Module.Finite K M] in
lemma exactness (h : Pair u v) (sz : finrank K R ≤ 4 * finrank K (Z K u v R))
    [Module.Finite R M] [Projective R M] :
    ker (act K (u*v) M) ≤ J K u v M ∧ T K M h ≤ Z K u v M := by
  obtain ⟨d,e,f,g⟩ := dims K R h
  have a := Submodule.eq_of_le_of_finrank_eq (zker K R h) (by omega)
  have b := Submodule.eq_of_le_of_finrank_eq (zle K R h) (by omega)
  obtain ⟨n,w,hw⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let p := Fintype.linearCombination R w
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective ((Fintype.range_linearCombination R w).trans hw)
  have ps (x : M) : p (s x) = x := LinearMap.congr_fun hs x
  have ev (r : R) (x : M) (i : Fin n) : r • s x i = s (r • x) i := by
    rw [map_smul]; rfl
  constructor
  · intro x hx
    change (u*v) • x = 0 at hx
    have H (i : Fin n) : ∃ c d : R, u • c + v • d = s x i := by
      rw [← memJ K, a]
      change (u*v) • s x i = 0
      rw [ev, hx, map_zero]; rfl
    choose c d he using H
    exact (memJ K u v M x).mpr ⟨p c,p d,by
      rw [← map_smul, ← map_smul, ← map_add, show u • c + v • d = s x from funext he, ps]⟩
  · intro x hx
    obtain ⟨hj,hu,hv⟩ := (memT K M h x).mp hx
    obtain ⟨c,d,rfl⟩ := (memJ K u v M x).mp hj
    have H (i : Fin n) : s (u • c + v • d) i ∈ Z K u v R := by
      rw [b, memT]
      refine ⟨(memJ K u v R _).mpr ⟨s c i,s d i,?_⟩,?_,?_⟩
      · rw [ev,ev,map_add]; rfl
      · rw [ev,hu,map_zero]; rfl
      · rw [ev,hv,map_zero]; rfl
    choose y hy using H
    exact ⟨p y,show (u*v) • p y = _ by
      rw [← map_smul, show (u*v) • y = s (u • c + v • d) from funext hy, ps]⟩

lemma rank_sub {N : Type} [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)
    (S : Submodule K M) :
    finrank K (S.map f) + finrank K (S ⊓ ker f : Submodule K M) = finrank K S := by
  have a := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict,
    (Submodule.equivMapOfInjective _ S.subtype_injective _).finrank_eq,
    Submodule.map_comap_eq, Submodule.range_subtype] at a
  exact a

variable {M} {N : Type} [AddCommGroup N] [Module R N] [Module K N] [IsScalarTower K R N]

lemma grow (h : Pair u v) (sz : finrank K R ≤ 4 * finrank K (Z K u v R))
    [Module.Finite R M] [Projective R M] [Module.Finite K N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (pos : 2 * finrank K (J K u v N) < finrank K N + 2 * finrank K (Z K u v N)) :
    2 * finrank K (J K u v (ker f)) < finrank K (ker f) + 2 * finrank K (Z K u v (ker f)) ∧
    finrank K N + 4 * finrank K (Z K u v (ker f)) <
      finrank K (ker f) + 4 * finrank K (Z K u v N) := by
  let F := f.restrictScalars K
  let i := (ker f).subtype.restrictScalars K
  have hi : Function.Injective i := (ker f).subtype_injective
  obtain ⟨a,b⟩ := exactness K M h sz
  have H := F.finrank_range_add_finrank_ker
  have g : finrank K (ker F) = finrank K (ker f) := rfl
  rw [range_eq_top.mpr (show Function.Surjective F from hf), finrank_top,g] at H
  have : Module.Finite K (ker f) := Module.Finite.of_injective i hi
  have A : (J K u v M).map F = J K u v N := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨c,d,rfl⟩ := (memJ K u v M y).mp hy
      exact (memJ K u v N _).mpr ⟨f c,f d,by simp [F]⟩
    · intro hx
      obtain ⟨c,d,rfl⟩ := (memJ K u v N x).mp hx
      obtain ⟨l,rfl⟩ := hf c
      obtain ⟨r,rfl⟩ := hf d
      exact ⟨_,(memJ K u v M _).mpr ⟨l,r,rfl⟩,by simp [F]⟩
  have B : (Z K u v M).map F = Z K u v N := by
    ext x
    constructor
    · rintro ⟨_,⟨y,rfl⟩,rfl⟩
      exact ⟨f y,(map_smul f (u*v) y).symm⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨l,rfl⟩ := hf y
      exact ⟨_,⟨l,rfl⟩,map_smul f (u*v) l⟩
  have C : J K u v M ⊓ ker F ≤ (ker (act K (u*v) (ker f))).map i := by
    rintro x ⟨hx,hf'⟩
    exact ⟨⟨x,hf'⟩,mem_ker.mpr (Subtype.ext (mem_ker.mp (zker K M h hx))),rfl⟩
  have D : (T K (ker f) h).map i ≤ Z K u v M ⊓ ker F := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hj,hu,hv⟩ := (memT K _ h x).mp hx
    obtain ⟨c,d,he⟩ := (memJ K u v _ x).mp hj
    refine ⟨b ((memT K M h _).mpr ⟨(memJ K u v M _).mpr ⟨c,d,?_⟩,?_,?_⟩),x.property⟩
    · exact congrArg i he
    · exact congrArg i hu
    · exact congrArg i hv
  have E := rank_sub K M F (J K u v M)
  have G := rank_sub K M F (Z K u v M)
  rw [A] at E
  rw [B] at G
  have L := Submodule.finrank_mono C
  have U := Submodule.finrank_mono D
  rw [← (Submodule.equivMapOfInjective i hi _).finrank_eq] at L U
  obtain ⟨j,k,l,m⟩ := dims K M h
  obtain ⟨o,_,_,p⟩ := dims K (ker f) h
  have l' := Submodule.finrank_mono a
  constructor <;> omega

lemma never (h : Pair u v) (sz : finrank K R ≤ 4 * finrank K (Z K u v R))
    [Nontrivial M] (hu : ∀ x : M, u • x = 0) (hv : ∀ x : M, v • x = 0) :
    ¬ periodic R M := by
  have aux : ∀ (n : ℕ) (X : ModuleCat.{0} R) [Module K X] [IsScalarTower K R X]
      [Module.Finite K X], steps (ModuleCat.of R M) n X →
      2 * finrank K (J K u v X) < finrank K X + 2 * finrank K (Z K u v X) →
      finrank K X + n ≤ finrank K M + 4 * finrank K (Z K u v X) := by
    intro n
    induction n with
    | zero =>
      intro X _ _ _ hs _
      rw [steps] at hs
      obtain ⟨e⟩ := hs
      have g : finrank K X = finrank K M := (e.restrictScalars K).finrank_eq
      omega
    | succ n ih =>
      intro X _ _ _ hs pos
      rw [steps] at hs
      obtain ⟨P,f,⟨hP,hpr,hf,_⟩,hs⟩ := hs
      let : Module K P := Module.compHom P (algebraMap K R)
      have ht : IsScalarTower K R P := IsScalarTower.of_compHom K R P
      have := Module.Finite.trans (R := K) R P
      have : Module.Finite K (ker f) := Module.Finite.of_injective
        ((ker f).subtype.restrictScalars K) (ker f).subtype_injective
      obtain ⟨A,B⟩ := grow K h sz f hf pos
      have C : finrank K (ker f) + n ≤ finrank K M + 4 * finrank K (Z K u v (ker f)) :=
        ih (ModuleCat.of R (ker f)) hs A
      omega
  have j : J K u v M = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨a,b,rfl⟩ := (memJ K u v M x).mp hx
    simp [hu,hv]
  have z : Z K u v M = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨a,rfl⟩
    change (u*v) • a = 0
    rw [mul_smul,hu]
  rintro ⟨n,hs⟩
  have hp : 2 * finrank K (J K u v M) < finrank K M + 2 * finrank K (Z K u v M) := by
    rw [j,z]
    simpa using finrank_pos (R := K) (M := M)
  have hc : finrank K M + (n+1) ≤ finrank K M + 4 * finrank K (Z K u v M) :=
    aux _ (ModuleCat.of R M) hs hp
  rw [z] at hc
  simp at hc

end Growth

namespace Envelope

open Growth MulOpposite TensorProduct

variable (K : Type) [Field K] {B : Type} [Ring B] [Algebra K B]

def delta (a : B) : B ⊗[K] Bᵐᵒᵖ := a ⊗ₜ[K] 1 - 1 ⊗ₜ[K] op a

lemma square [CharP K 2] (a : B) (c : K) (ha : a*a = algebraMap K B c) :
    delta K a * delta K a = 0 := by
  have H (x : B ⊗[K] Bᵐᵒᵖ) : x + x = 0 := by
    simpa [add_smul] using congrArg (fun k : K => k • x) (CharTwo.add_self_eq_zero (1 : K))
  have e : (algebraMap K B c) ⊗ₜ[K] (1 : Bᵐᵒᵖ) = (1 : B) ⊗ₜ[K] op (algebraMap K B c) :=
    (Algebra.TensorProduct.algebraMap_apply c).symm.trans
      (Algebra.TensorProduct.algebraMap_apply' c)
  simp only [delta,sub_mul,mul_sub,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,mul_one,← op_mul,ha,e]
  generalize (1 : B) ⊗ₜ[K] op (algebraMap K B c) = x
  generalize a ⊗ₜ[K] op a = y
  linear_combination (norm := abel) H x - H y

lemma away [CharP K 2] [Module.Finite K B] [Nontrivial B] (dim : finrank K B = 4)
    (a b : B) (c d : K) (ha : a*a = algebraMap K B c) (hb : b*b = algebraMap K B d)
    (hc : ∀ x y : B, x*y = y*x) (l : B →ₗ[K] K)
    (l1 : l 1 = 0) (la : l a = 0) (lb : l b = 0) (lab : l (a*b) = 1) :
    ¬ periodicAlgebra K B := by
  let R := B ⊗[K] Bᵐᵒᵖ
  have h : Pair (delta K a) (delta K b) := by
    refine ⟨square K a c ha, square K b d hb,?_⟩
    simp only [delta,sub_mul,mul_sub,Algebra.TensorProduct.tmul_mul_tmul,
      one_mul,mul_one,← op_mul,hc b a]
    abel
  let L : R →ₗ[K] B := (TensorProduct.rid K B).toLinearMap.comp
    (TensorProduct.map LinearMap.id (l.comp (opLinearEquiv K).symm.toLinearMap))
  have Lt (x : B) (y : Bᵐᵒᵖ) : L (x ⊗ₜ[K] y) = l (unop y) • x := by
    unfold L
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    rfl
  have sur : (Z K (delta K a) (delta K b) R).map L = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨_,⟨x ⊗ₜ[K] (1 : Bᵐᵒᵖ),rfl⟩,?_⟩
    change L ((delta K a * delta K b) * (x ⊗ₜ[K] (1 : Bᵐᵒᵖ))) = x
    simp [Lt,delta,sub_mul,mul_sub,Algebra.TensorProduct.tmul_mul_tmul,
      ← op_mul,hc b a,l1,la,lb,lab]
  have : Module.Finite K Bᵐᵒᵖ := Module.Finite.equiv (opLinearEquiv K (M := B))
  have sz : finrank K R ≤ 4 * finrank K (Z K (delta K a) (delta K b) R) := by
    have H := Submodule.finrank_map_le L (Z K (delta K a) (delta K b) R)
    rw [sur,finrank_top] at H
    have t : finrank K R = finrank K B * finrank K Bᵐᵒᵖ := Module.finrank_tensorProduct
    rw [t,← (opLinearEquiv K (M := B)).finrank_eq,dim]
    exact Nat.mul_le_mul_left 4 (dim ▸ H)
  rintro ⟨m,hm,hp⟩
  have ht : IsScalarTower K (B ⊗[K] Bᵐᵒᵖ) B := by
    refine IsScalarTower.of_algebraMap_smul (A := B ⊗[K] Bᵐᵒᵖ) ?_
    intro r x
    rw [Algebra.TensorProduct.algebraMap_apply]
    simpa [Algebra.smul_def] using hm (algebraMap K B r) 1 x
  have kill (y x : B) : delta K y • x = 0 := by
    unfold delta
    rw [sub_smul,show (1 : Bᵐᵒᵖ) = op 1 from rfl,hm,hm,mul_one,one_mul,hc,sub_self]
  exact never K h sz (kill a) (kill b) hp

end Envelope

namespace ExampleRing

open MulOpposite

lemma cycle {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (t : R) (ht : t ≠ 0)
    (ht2 : t*t = 0) (h : ∀ x : R, IsUnit x ∨ ∃ u : R, IsUnit u ∧ x = u*t ∨ x = 0) :
    periodic R (socle R M) := by
  let g := e.symm.toLinearMap.comp (mulRight R t)
  have eg (x : R) : e (g x) = x*t := e.apply_symm_apply _
  have small (U : Submodule R M) (hu : U ≠ ⊥) : range g ≤ U := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    have H : g 1 ∈ U := by
      have aux (r : R) (hr : r * e x = t) : g 1 ∈ U := by
        have E : g 1 = r • x := e.injective (by rw [eg,map_smul,smul_eq_mul,hr,one_mul])
        rw [E]
        exact U.smul_mem r hx
      rcases h (e x) with ⟨u,he⟩ | ⟨u,⟨⟨v,hv⟩,he⟩ | he⟩
      · exact aux (t * ↑u⁻¹) (by rw [← he,mul_assoc,Units.inv_mul,mul_one])
      · exact aux (↑v⁻¹) (by rw [he,← hv,← mul_assoc,Units.inv_mul,one_mul])
      · exact (hne (e.map_eq_zero_iff.mp he)).elim
    rintro _ ⟨r,rfl⟩
    simpa [← map_smul] using U.smul_mem r H
  have ne : range g ≠ ⊥ := by
    intro he
    have H := eg 1
    rw [range_eq_bot.mp he,LinearMap.zero_apply,map_zero,one_mul] at H
    exact ht H.symm
  have eq : socle R M = range g := by
    apply le_antisymm
    · apply sSup_le
      intro U hU
      have a : IsAtom U := hU
      exact le_of_eq (eq_of_le_of_not_lt (small U a.1) (fun hl => ne (a.2 _ hl))).symm
    · apply le_sSup
      exact show IsAtom (range g) from ⟨ne, fun U hu => by
        by_contra hn
        exact hu.not_ge (small U hn)⟩
  let f := g.codRestrict (socle R M) (fun x => eq.symm ▸ mem_range_self g x)
  have unit (x : R) (hx : x*t = t) : IsUnit x := by
    rcases h x with a | ⟨u,⟨_,rfl⟩ | rfl⟩
    · exact a
    · rw [mul_assoc,ht2,mul_zero] at hx
      exact (ht hx.symm).elim
    · rw [zero_mul] at hx
      exact (ht hx.symm).elim
  refine ⟨0,?_⟩
  rw [steps]
  refine ⟨ModuleCat.of R R,f,⟨inferInstance,inferInstance,?_,?_⟩,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := show y.val ∈ range g from eq ▸ y.property
    exact ⟨x,Subtype.ext hx⟩
  · intro U hu
    obtain ⟨x,hx,he⟩ := show f 1 ∈ U.map f from hu.symm ▸ Submodule.mem_top
    have A : e (g x) = e (g 1) := congrArg e (congrArg Subtype.val he)
    rw [eg,eg,one_mul] at A
    obtain ⟨u,rfl⟩ := unit x A
    apply top_unique
    intro y _
    simpa [smul_eq_mul,mul_assoc] using U.smul_mem (y * ↑u⁻¹) hx
  · rw [steps]
    have E : (ker f).map e.symm.toLinearMap = socle R M := by
      refine Eq.trans ?_ eq.symm
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        have a : g y = 0 := congrArg Subtype.val (mem_ker.mp hy)
        have b := eg y
        rw [a,map_zero] at b
        rcases h y with ⟨u,rfl⟩ | ⟨u,⟨_,rfl⟩ | rfl⟩
        · exact (ht (by simpa [← mul_assoc] using congrArg (fun z : R => ↑u⁻¹ * z) b.symm)).elim
        · exact ⟨u,rfl⟩
        · simp
      · rintro ⟨y,rfl⟩
        refine ⟨y*t,mem_ker.mpr (Subtype.ext (show g (y*t) = 0 from e.injective ?_)),rfl⟩
        rw [eg,map_zero,mul_assoc,ht2,mul_zero]
    exact ⟨(e.symm.submoduleMap (ker f)).trans (LinearEquiv.ofEq _ _ E)⟩

open TrivSqZeroExt

variable (K L : Type) [Field K] [Field L] [Algebra K L]

abbrev D := DualNumber L

lemma classify (x : D L) : IsUnit x ∨ ∃ u : D L, IsUnit u ∧ x = u*DualNumber.eps ∨ x = 0 := by
  by_cases a : x.fst = 0
  · by_cases b : x.snd = 0
    · exact Or.inr ⟨0,Or.inr (by ext <;> simp [a,b])⟩
    refine Or.inr ⟨inl x.snd, Or.inl ⟨by simp [isUnit_iff_isUnit_fst,b],?_⟩⟩
    ext <;> simp only [DualNumber.eps,fst_mul,snd_mul,fst_inl,snd_inl,fst_inr,snd_inr,
      smul_zero,smul_eq_mul,mul_one,mul_zero,add_zero,a]
  exact Or.inl (by simp [isUnit_iff_isUnit_fst,a])

lemma regular {A : Type} [CommRing A] [Algebra K A]
    (t : A) (hn : t ≠ 0) (hs : t*t=0)
    (h : ∀ x : A, IsUnit x ∨ ∃ u : A, IsUnit u ∧ x = u*t ∨ x = 0) :
    representatives (fun _ : Fin 1 => (1 : A)) ∧
    Nonempty (A ≃ₐ[K] End Aᵐᵒᵖ (W (fun _ : Fin 1 => (1 : A)))) := by
  have : Nontrivial A := ⟨t,0,hn⟩
  let e := fun _ : Fin 1 => (1 : A)
  have idm (x : A) (hx : x*x=x) : x = 0 ∨ x = 1 := by
    rcases h x with hu | ⟨u,⟨_,rfl⟩ | he⟩
    · exact Or.inr (hu.mul_right_cancel (hx.trans (one_mul x).symm))
    · exact Or.inl (hx.symm.trans (by rw [mul_mul_mul_comm,hs,mul_zero]))
    exact Or.inl he
  constructor
  · refine ⟨fun i => ⟨one_ne_zero,one_mul _,?_⟩,fun i j _ => Subsingleton.elim _ _,?_⟩
    · intro a b ha _ hab _ _
      rcases idm a ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simpa using hab)
    · intro p hp
      rw [(idm p hp.2.1).resolve_left hp.1]
      exact ⟨0,⟨LinearEquiv.refl _ _⟩⟩
  · have top : range (mulRight Aᵐᵒᵖ (op (1 : A))) = ⊤ := by
      exact range_eq_top.mpr (fun x => ⟨x,mul_one _⟩)
    let q : proj (1 : A) ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (LinearEquiv.ofEq _ _ top).trans Submodule.topEquiv
    have per := cycle q (op t) (by simpa using hn) (by rw [← op_mul,hs,op_zero]) (by
      intro x
      rcases h x.unop with a | ⟨u,⟨a,b⟩ | b⟩
      · exact Or.inl a.op
      · exact Or.inr ⟨op u,Or.inl ⟨a.op,by rw [← op_mul,mul_comm,← b,op_unop]⟩⟩
      · exact Or.inr ⟨0,Or.inr (unop_injective b)⟩)
    let : Unique (chosen e) := ⟨⟨⟨0,per⟩⟩,fun _ => Subsingleton.elim _ _⟩
    let E : W e ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ := (LinearEquiv.piUnique _ (fun _ : chosen e => proj (1 : A))).trans q
    exact ⟨((AlgEquiv.opOp K A).trans (AlgEquiv.moduleEndSelf K)).trans (E.conjAlgEquiv K).symm⟩

lemma transfer [CharP K 2] {A B : Type} [CommRing A] [Ring B] [Algebra K A] [Algebra K B]
    [Nontrivial A] [Module.Finite K A] (F : A ≃ₐ[K] B) (dim : finrank K A = 4)
    (a b : A) (c : K) (ha : a*a = algebraMap K A c) (hb : b*b = 0)
    (l : A →ₗ[K] K) (l1 : l 1 = 0) (la : l a = 0) (lb : l b = 0) (lab : l (a*b) = 1) :
    ¬ periodicAlgebra K B := by
  have := Module.Finite.equiv F.toLinearEquiv
  have := F.injective.nontrivial
  refine Envelope.away K (F.toLinearEquiv.finrank_eq.symm.trans dim)
    (F a) (F b) c 0 (by rw [← map_mul,ha,F.commutes]) (by rw [← map_mul,hb,map_zero,map_zero])
    ?_ (l.comp F.symm.toLinearEquiv.toLinearMap) ?_ ?_ ?_ ?_
  · intro x y
    obtain ⟨x,rfl⟩ := F.surjective x
    obtain ⟨y,rfl⟩ := F.surjective y
    rw [← map_mul,← map_mul,mul_comm]
  all_goals simp only [comp_apply,LinearEquiv.coe_coe,AlgEquiv.toLinearEquiv_apply,← map_mul,
    AlgEquiv.symm_apply_apply,map_one,l1,la,lb,lab]

lemma build [CharP K 2] [Module.Finite K L] (dim : finrank K L = 2)
    (a : L) (c : K) (ha : a*a = algebraMap K L c)
    (l : L →ₗ[K] K) (l1 : l 1 = 0) (la : l a = 1) :
    type_of% @OMA.S_mo_300948.main := by
  let t : D L := DualNumber.eps
  have hn : t ≠ 0 := fun h => one_ne_zero (α := L) (congrArg TrivSqZeroExt.snd h)
  have hs : t*t=0 := by
    ext <;> simp only [t,DualNumber.eps,fst_mul,snd_mul,fst_inr,snd_inr,zero_mul,zero_smul,
      op_zero,add_zero,fst_zero,snd_zero]
  let E : D L ≃ₗ[K] L × L :=
    { toFun := fun x => (x.fst,x.snd)
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite K (D L) := Module.Finite.equiv E.symm
  let f := l.comp ((LinearMap.snd K L L).comp E.toLinearMap)
  have ft : f (inl a * t) = 1 := by
    change l ((inl a * t : D L).snd) = 1
    simp only [t,DualNumber.eps,snd_mul,fst_inl,snd_inl,fst_inr,snd_inr,
      smul_zero,add_zero,smul_eq_mul,mul_one,la]
  obtain ⟨rep,⟨F⟩⟩ := regular K t hn hs (classify L)
  refine ⟨K,D L,inferInstance,inferInstance,inferInstance,this,1,fun _ => 1,
    ⟨f,fun x y => congrArg f (mul_comm x y),?_⟩,rep,?_⟩
  · intro x hx
    rcases classify L x with ⟨u,rfl⟩ | ⟨u,⟨⟨v,rfl⟩,rfl⟩ | he⟩
    · exact ⟨(↑u⁻¹ : D L) * (inl a * t),by
        rw [← mul_assoc,Units.mul_inv,one_mul,ft]
        exact one_ne_zero⟩
    · exact ⟨(↑v⁻¹ : D L) * inl a,by
        rw [mul_mul_mul_comm,Units.mul_inv,one_mul,mul_comm,ft]
        exact one_ne_zero⟩
    exact (hx he).elim
  · refine transfer K F (by rw [E.finrank_eq,Module.finrank_prod,dim]) (inl a) t c ?_ hs f
      (map_zero l) (map_zero l) l1 ft
    rw [← inl_mul,ha]
    rfl

end ExampleRing

theorem OMA.solution : type_of% @OMA.S_mo_300948.main := by
  let K := RatFunc (ZMod 2)
  let c : K := RatFunc.X
  have fact : Fact (∀ r : K, r^2 ≠ c + 0*r) := by
    constructor
    intro r hr
    rw [zero_mul,add_zero,sq] at hr
    have hn : r ≠ 0 := by
      intro he
      rw [he,zero_mul] at hr
      exact RatFunc.X_ne_zero hr.symm
    have h := RatFunc.intDegree_mul hn hn
    rw [hr,show c = RatFunc.X from rfl,RatFunc.intDegree_X] at h
    omega
  let L := QuadraticAlgebra K c 0
  let E : L ≃ₗ[K] K × K :=
    { toFun := fun x => (x.re,x.im)
      invFun := fun x => ⟨x.1,x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := Module.Finite.equiv E.symm
  refine ExampleRing.build K L (by rw [E.finrank_eq,Module.finrank_prod]; simp)
    ⟨0,1⟩ c ?_ ((LinearMap.snd K K K).comp E.toLinearMap) rfl rfl
  ext <;> simp [L]
