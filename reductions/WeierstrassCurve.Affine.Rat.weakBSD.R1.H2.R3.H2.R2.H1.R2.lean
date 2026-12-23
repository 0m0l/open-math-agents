import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2
import Mathlib

/-!
# Bounded two-primary Sha by visibility with exceptions

At depth e+1, every element of exact order 2^(e+1) contributes at least 2^e
distinct exceptional classes if the gluing levels all miss the full power
2^(e+1). A strictly smaller exceptional set therefore forces stabilization.
The gluings are quotients by graphs of equivariant maps on torsion, as in
Fisher, Visible 2-torsion in the Tate-Shafarevich group of an elliptic curve,
Lemma 2.1. The cochain dictionary follows ancientastronauttheorist's merged
number-field restriction argument.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1
-- Credit: @andrewleber

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R2
open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical

section Dict

universe u v


variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

-- DICT. Every class has a cycle representative.
theorem dict_iCycles_injective.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    Function.Injective (C.iCycles i) := by
  let e := Limits.IsLimit.conePointUniqueUpToIso (C.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (C.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (C.d i (i + 1))) = C.iCycles i :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp _ _ Limits.WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = C.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem dict_d_iCycles.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (z : C.cycles i) : C.d i (i + 1) (C.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (C.iCycles_d i (i + 1)) z

theorem dict_iCycles_toCycles.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (b : C.X i) : C.iCycles (i + 1) (C.toCycles i (i + 1) b) = C.d i (i + 1) b :=
  ConcreteCategory.congr_hom (C.toCycles_i i (i + 1)) b

theorem dict_homologyπ_toCycles.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (b : C.X i) : C.homologyπ (i + 1) (C.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ i (i + 1)) b
theorem dict_inv₀ (X : TopRep k G) (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem dict_inv₁ (X : TopRep k G) (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem dict_d₀_apply (X : TopRep k G) (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem dict_d₁_apply (X : TopRep k G) (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

theorem dict_cochain_eq {X : TopRep k G} (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y =
      ((homogeneousCochains X).iCycles 1 z).1 1 y -
        ((homogeneousCochains X).iCycles 1 z).1 1 x := by
  have h := dict_d_iCycles (homogeneousCochains X) 1 z
  have h2 := dict_d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  exact (sub_eq_zero.mp h2.symm)
-- DICT. The inhomogeneous cocycle of a multiple.
theorem dict_nsmul {X : TopRep k G} (n : ℕ) (z : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ =
      n • ((homogeneousCochains X).iCycles 1 z).1 1 σ := by
  rw [map_nsmul]
  rfl

-- DICT. A cycle with principal inhomogeneous cocycle has vanishing class.
theorem dict_zero_of_principal {X : TopRep k G} (z : cocycles X 1) (a : X)
    (h : ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a) : π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show ((homogeneousCochains X).iCycles 1 z).1 1 σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply dict_iCycles_injective
    rw [dict_iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [dict_cochain_eq z x y, h, h]
    refine (dict_d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact dict_homologyπ_toCycles _ 0 b

end Dict
open Set

/-- If one full-order element survives, its distinct odd multiples already
give the sharp lower bound on exceptions. -/
theorem cutoff {A : Type*} [AddCommGroup A] (n : ℕ) (bad : Finset A)
    (hcard : bad.card < 2^n)
    (hex : ∀ x : A, (2^(n+1) : ℕ) • x = 0 → x ∉ bad → (2^n : ℕ) • x = 0) :
    ∀ x : A, (2^(n+1) : ℕ) • x = 0 → (2^n : ℕ) • x = 0 := by
  classical
  intro x hx
  by_contra hn
  have ho : addOrderOf x = 2^(n+1) := addOrderOf_eq_prime_pow hn hx
  let f (i : Fin (2^n)) := (2*i.val+1) • x
  have htop (i : Fin (2^n)) : (2^(n+1) : ℕ) • f i = 0 := by
    dsimp [f]; rw [smul_comm, hx, smul_zero]
  have hlow (i : Fin (2^n)) : (2^n : ℕ) • f i ≠ 0 := by
    dsimp [f]
    rw [← mul_smul,show 2^n*(2*i.val+1) = i.val*2^(n+1)+2^n by rw [pow_succ]; ring,
      add_smul,mul_smul,hx,smul_zero,zero_add]
    exact hn
  have hm (i : Fin (2^n)) : f i ∈ bad := by
    by_contra h
    exact hlow i (hex _ (htop i) h)
  let g (i : Fin (2^n)) : bad := ⟨f i,hm i⟩
  have hlt (i : Fin (2^n)) : 2*i.val+1 < 2^(n+1) := by
    have := i.isLt; rw [pow_succ]; omega
  have hgi : Function.Injective g := by
    intro i j he
    have he' : (2*i.val+1) • x = (2*j.val+1) • x := congrArg Subtype.val he
    have hh := nsmul_eq_nsmul_iff_modEq.mp he'
    change (2*i.val+1) % addOrderOf x = (2*j.val+1) % addOrderOf x at hh
    rw [ho,Nat.mod_eq_of_lt (hlt i),Nat.mod_eq_of_lt (hlt j)] at hh
    apply Fin.ext; omega
  have hle : 2^n ≤ bad.card := by simpa using Fintype.card_le_of_injective g hgi
  omega

theorem stable_all {A : Type*} [AddCommGroup A] (e : ℕ)
    (h : ∀ x : A, (2^(e+1) : ℕ) • x = 0 → (2^e : ℕ) • x = 0)
    (m : ℕ) (x : A) (hx : (2^m : ℕ) • x = 0) : (2^e : ℕ) • x = 0 := by
  induction m generalizing x with
  | zero => simp at hx; simp [hx]
  | succ m ih =>
    apply h
    rw [pow_succ,mul_smul]
    apply ih
    rwa [← mul_smul,← pow_succ]

/-- Multiplication by the gluing level descends to the first coordinate of
the ambient quotient. Apply this to a visible cocycle. -/
theorem visible_multiple {E F : Affine ℚ} (m : ℕ)
    (a : (nsmulAddMonoidHom (α := F.galoisRepresentation) m).ker →+
      (nsmulAddMonoidHom (α := E.galoisRepresentation) m).ker)
    (z : cocycles E.galoisRepresentation 1) (P : E.galoisRepresentation) (Q : F.galoisRepresentation)
    (h : let D := (((nsmulAddMonoidHom (α := E.galoisRepresentation) m).ker.subtype.comp a).prod
          (nsmulAddMonoidHom (α := F.galoisRepresentation) m).ker.subtype).range
      ∀ g, QuotientAddGroup.mk' D
          (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g, 0) =
        QuotientAddGroup.mk' D (E.galoisRepresentation.ρ g P - P, F.galoisRepresentation.ρ g Q - Q)) :
    m • π E.galoisRepresentation 1 z = 0 := by
  let D := (((nsmulAddMonoidHom (α := E.galoisRepresentation) m).ker.subtype.comp a).prod
    (nsmulAddMonoidHom (α := F.galoisRepresentation) m).ker.subtype).range
  have hk : D ≤ ((nsmulAddMonoidHom (α := E.galoisRepresentation) m).comp
      (AddMonoidHom.fst E.galoisRepresentation F.galoisRepresentation)).ker := by
    rintro _ ⟨t,rfl⟩
    exact (a t).property
  let proj := QuotientAddGroup.lift D _ hk
  have hprin (g : Field.absoluteGaloisGroup ℚ) :
      m • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g =
        E.galoisRepresentation.ρ g (m • P) - m • P := by
    have he := congrArg proj (h g)
    change m • ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g = m • (E.galoisRepresentation.ρ g P - P) at he
    simpa only [nsmul_sub,map_nsmul] using he
  have hz := dict_zero_of_principal (m • z) (m • P)
    (fun g => (dict_nsmul _ z g).trans (hprin g))
  simpa only [map_nsmul] using hz

/-- Finiteness of the classes visible through each individual gluing. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    let T := fun (F : Affine ℚ) (m : ℕ) => (nsmulAddMonoidHom (α := F.galoisRepresentation) m).ker
    let Visible := fun (F : Affine ℚ) (m : ℕ) (a : T F m →+ T E m) =>
      let D := (((T E m).subtype.comp a).prod (T F m).subtype).range
      {x : E.tateShafarevich | ∃ z : cocycles E.galoisRepresentation 1,
        π E.galoisRepresentation 1 z = x.val ∧ ∃ (P : E.galoisRepresentation) (Q : F.galoisRepresentation),
          ∀ g, QuotientAddGroup.mk' D (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g, 0) =
            QuotientAddGroup.mk' D (E.galoisRepresentation.ρ g P - P,F.galoisRepresentation.ρ g Q - Q)}
    let Equivariant := fun (F : Affine ℚ) (m : ℕ) (a : T F m →+ T E m) =>
      ∀ (g : Field.absoluteGaloisGroup ℚ) (s t : T F m),
        F.galoisRepresentation.ρ g s.val = t.val → E.galoisRepresentation.ρ g (a s).val = (a t).val
    ∀ (F : Affine ℚ) [F.IsElliptic] (m : ℕ) (a : T F m →+ T E m),
      0 < m → Equivariant F m a → (Visible F m a).Finite

/-- At one finite layer, a finite family of lower-depth gluings covers all
but fewer than half the order of a cyclic group of maximal order. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    let T := fun (F : Affine ℚ) (m : ℕ) => (nsmulAddMonoidHom (α := F.galoisRepresentation) m).ker
    let Visible := fun (F : Affine ℚ) (m : ℕ) (a : T F m →+ T E m) =>
      let D := (((T E m).subtype.comp a).prod (T F m).subtype).range
      {x : E.tateShafarevich | ∃ z : cocycles E.galoisRepresentation 1,
        π E.galoisRepresentation 1 z = x.val ∧ ∃ (P : E.galoisRepresentation) (Q : F.galoisRepresentation),
          ∀ g, QuotientAddGroup.mk' D (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g, 0) =
            QuotientAddGroup.mk' D (E.galoisRepresentation.ρ g P - P,F.galoisRepresentation.ρ g Q - Q)}
    let Equivariant := fun (F : Affine ℚ) (m : ℕ) (a : T F m →+ T E m) =>
      ∀ (g : Field.absoluteGaloisGroup ℚ) (s t : T F m),
        F.galoisRepresentation.ρ g s.val = t.val → E.galoisRepresentation.ρ g (a s).val = (a t).val
    ∃ (e k : ℕ) (F : Fin k → Affine ℚ) (m : Fin k → ℕ) (a : ∀ i, T (F i) (m i) →+ T E (m i))
      (bad : Finset E.tateShafarevich),
      bad.card < 2^e ∧ (∀ i, (F i).IsElliptic ∧ 0 < m i ∧ ¬2^(e+1) ∣ m i ∧ Equivariant (F i) (m i) (a i)) ∧
      ∀ x : E.tateShafarevich, (2^(e+1) : ℕ) • x = 0 →
        x ∈ bad ∨ ∃ i, x ∈ Visible (F i) (m i) (a i)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H1 := by
  classical
  intro small cover E _
  obtain ⟨e,k,F,m,a,bad,hcard,hd,hcover⟩ := cover E
  let V := fun i : Fin k => {x : E.tateShafarevich |
    ∃ z : cocycles E.galoisRepresentation 1, π E.galoisRepresentation 1 z = x.val ∧
      ∃ (P : E.galoisRepresentation) (Q : (F i).galoisRepresentation),
        let D := ((((nsmulAddMonoidHom (α := E.galoisRepresentation) (m i)).ker.subtype.comp (a i))).prod
          (nsmulAddMonoidHom (α := (F i).galoisRepresentation) (m i)).ker.subtype).range
        ∀ g, QuotientAddGroup.mk' D (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 g, 0) =
          QuotientAddGroup.mk' D (E.galoisRepresentation.ρ g P - P,(F i).galoisRepresentation.ρ g Q - Q)}
  have hv (i : Fin k) : (V i).Finite := by
    let := (hd i).1
    exact small E (F i) (m i) (a i) (hd i).2.1 (hd i).2.2.2
  have hl (x : E.tateShafarevich) (hx : (2^(e+1) : ℕ) • x = 0) (hb : x ∉ bad) :
      (2^e : ℕ) • x = 0 := by
    obtain ⟨i,z,hz,P,Q,h⟩ := (hcover x hx).resolve_left hb
    have hm : m i • x = 0 := by
      apply Subtype.ext
      change m i • x.val = 0
      rw [← hz]
      exact visible_multiple (m i) (a i) z P Q h
    exact OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.smaller_exponent x hx hm (hd i).2.2.1
  have hfinite : {x : E.tateShafarevich | (2^e : ℕ) • x = 0}.Finite := by
    apply (bad.finite_toSet.union (Set.finite_iUnion hv)).subset
    intro x hx
    have hx' : (2^(e+1) : ℕ) • x = 0 := by rw [pow_succ',mul_smul,hx,smul_zero]
    exact (hcover x hx').imp_right fun ⟨i,hi⟩ => Set.mem_iUnion.mpr ⟨i,hi⟩
  exact ⟨e,hfinite.to_subtype,fun x m => stable_all e (cutoff e bad hcard hl) m x⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R2
