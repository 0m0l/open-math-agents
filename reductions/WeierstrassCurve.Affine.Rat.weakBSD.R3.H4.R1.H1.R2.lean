import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1
import Mathlib

/-!
# Odd-prime Selmer detection of rational points

Large lower bounds for odd-prime Selmer orders can be turned into binary
point detectors when locally trivial classes split on subgroups of index
coprime to the descent prime. The subgroup may depend on the individual
class. No single finite extension or fixed good odd prime is required.

The continuous-cochain dictionary and finite-index transfer are adapted
from ancientastronauttheorist's merged number-field restriction proof.
The finite-character construction is reproduced from the merged sibling
reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1.R1.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R1.H1
-- Credit: @andrewleber

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R2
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

theorem dict_surj_aux.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (e' : C.homology (i + 1) ≅ TopModuleCat.coker (C.toCycles i (i + 1)))
    (he' : CategoryStruct.comp (C.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (C.toCycles i (i + 1))) :
    Function.Surjective (C.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (C.homologyπ (i + 1) z) = e'.hom x :=
    (ConcreteCategory.congr_hom he' z).trans hz
  calc C.homologyπ (i + 1) z = e'.inv (e'.hom (C.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

theorem dict_zero_aux.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)
    (e' : C.homology (i + 1) ≅ TopModuleCat.coker (C.toCycles i (i + 1)))
    (he' : CategoryStruct.comp (C.homologyπ (i + 1)) e'.hom =
      TopModuleCat.cokerπ (C.toCycles i (i + 1)))
    (z : C.cycles (i + 1)) (h : C.homologyπ (i + 1) z = 0) :
    ∃ b : C.X i, C.toCycles i (i + 1) b = z := by
  have h1 : (C.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (C.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  have h2 : z ∈ (C.toCycles i (i + 1)).hom.range := (Submodule.Quotient.mk_eq_zero _).mp h1
  exact h2

theorem dict_homologyπ_surjective.{w} (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) :
    Function.Surjective (C.homologyπ (i + 1)) :=
  dict_surj_aux C i _
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (C.toCycles i (i + 1))) Limits.WalkingParallelPair.one)

theorem dict_exists_toCycles_of_homologyπ_eq_zero.{w}
    (C : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ) (z : C.cycles (i + 1))
    (h : C.homologyπ (i + 1) z = 0) : ∃ b : C.X i, C.toCycles i (i + 1) b = z :=
  dict_zero_aux C i _
    (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (C.homologyIsCokernel i (i + 1) (by simp))
      (TopModuleCat.isColimitCoker (C.toCycles i (i + 1))) Limits.WalkingParallelPair.one) z h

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

-- DICT. The inhomogeneous cocycle is a crossed homomorphism.
theorem dict_mul {X : TopRep k G} (z : cocycles X 1) (σ τ : G) :
    ((homogeneousCochains X).iCycles 1 z).1 1 (σ * τ) =
      ((homogeneousCochains X).iCycles 1 z).1 1 σ +
        X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ) := by
  have h1 := dict_cochain_eq z σ (σ * τ)
  have h2 := dict_inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  rw [h2]
  abel

-- DICT. The inhomogeneous cocycle of a multiple.
theorem dict_nsmul {X : TopRep k G} (n : ℕ) (z : cocycles X 1) (σ : G) :
    ((homogeneousCochains X).iCycles 1 (n • z)).1 1 σ =
      n • ((homogeneousCochains X).iCycles 1 z).1 1 σ := by
  rw [map_nsmul]
  rfl

-- DICT. A cycle with principal inhomogeneous cocycle has vanishing class.
theorem dict_principal_of_zero {X : TopRep k G} (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, ((homogeneousCochains X).iCycles 1 z).1 1 σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := dict_exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact dict_iCycles_toCycles _ 0 b
  have h2 := dict_inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  rw [h1, h2]
  exact dict_d₀_apply X b 1 σ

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

theorem index_smul_principal {G M : Type*} [Group G] [AddCommGroup M] (act : G → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (_hone : ∀ m, act 1 m = m)
    (c : G → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (S : Subgroup G) (hS : S.index ≠ 0)
    (m : M) (hm : ∀ s ∈ S, c s = act s m - m) :
    ∃ a : M, ∀ g, S.index • c g = act g a - a := by
  classical
  have hfi : S.FiniteIndex := ⟨hS⟩
  let _ : Fintype (G ⧸ S) := Fintype.ofFinite _
  obtain ⟨c', hc'def⟩ : ∃ c' : G → M, ∀ g, c' g = c g - (act g m - m) := ⟨_, fun _ ↦ rfl⟩
  have hc'mul : ∀ a b, c' (a * b) = c' a + act a (c' b) := by
    intro a b
    simp only [hc'def, hc, map_sub, hmul]
    abel
  have hc'S : ∀ s ∈ S, c' s = 0 := by
    intro s hs
    simp only [hc'def, hm s hs, sub_self]
  have hconst : ∀ g g' : G, (g : G ⧸ S) = g' → c' g' = c' g := by
    intro g g' h
    have hs : g⁻¹ * g' ∈ S := QuotientGroup.eq.mp h
    have hg : g' = g * (g⁻¹ * g') := (mul_inv_cancel_left g g').symm
    rw [hg, hc'mul, hc'S _ hs, map_zero, add_zero]
  obtain ⟨b, hb⟩ : ∃ b : M, b = ∑ q : G ⧸ S, c' q.out := ⟨_, rfl⟩
  have hcard : Fintype.card (G ⧸ S) = S.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hact : ∀ x, act x b = b - S.index • c' x := by
    intro x
    have hterm : ∀ q : G ⧸ S, act x (c' q.out) = c' (x • q).out - c' x := by
      intro q
      have h3 : c' (x * q.out) = c' (x • q).out := by
        apply hconst
        have hq : ((x * q.out : G) : G ⧸ S) = x • ((q.out : G) : G ⧸ S) := rfl
        rw [hq, QuotientGroup.out_eq', QuotientGroup.out_eq']
      rw [← h3, hc'mul]
      abel
    rw [hb, map_sum, Finset.sum_congr rfl (fun q _ ↦ hterm q), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, hcard]
    congr 1
    exact Equiv.sum_comp (MulAction.toPerm x) (fun q : G ⧸ S ↦ c' q.out)
  refine ⟨S.index • m - b, fun g ↦ ?_⟩
  have hcg : c g = c' g + (act g m - m) := by rw [hc'def, sub_add_cancel]
  rw [hcg, smul_add, map_sub, map_nsmul, hact, smul_sub]
  abel

lemma finite_int_quot_span {p : ℤ} (hp : p ≠ 0) :
    Finite (ℤ ⧸ (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ)) := by
  let φ : ℤ →+ ZMod p.natAbs := (Int.castRingHom (ZMod p.natAbs)).toAddMonoidHom
  have hne : NeZero p.natAbs := ⟨Int.natAbs_ne_zero.mpr hp⟩
  have hker : φ.ker = (Ideal.span ({p} : Set ℤ) : Submodule ℤ ℤ).toAddSubgroup := by
    ext x
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, φ,
      RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, eq_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_natAbs, abs_dvd]
  have hinj : Function.Injective (QuotientAddGroup.lift _ φ (fun x hx => by
      have : x ∈ φ.ker := hker.symm ▸ hx
      exact this)) := by
    intro a b hab
    refine QuotientAddGroup.induction_on a (fun x => QuotientAddGroup.induction_on b (fun y => ?_)) hab
    intro hxy
    simp only [QuotientAddGroup.lift_mk] at hxy
    rw [QuotientAddGroup.eq]
    have hmem : -x + y ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_add, map_neg, hxy, neg_add_cancel]
    exact hker ▸ hmem
  exact Finite.of_injective _ hinj

lemma characters_of_finite_and_rank_le {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {r : ℕ} (hrank : r ≤ Module.finrank ℤ A) :
    ∃ v : Fin r → A, ∀ i : Fin r, ∃ χ : A →+ ZMod 2,
      (∀ (P : A) (k : ℤ), k ≠ 0 → k • P = 0 → χ P = 0) ∧
      ∀ j, χ (v j) = if j = i then 1 else 0 := by
  classical
  obtain ⟨d, ι, hι, p, hp, e, ⟨eqv⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := A)
  let T := DirectSum ι (fun i => ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
  have hT_fin : Finite T := by
    have hcomp : ∀ i : ι, Finite (ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ)) :=
      fun i => finite_int_quot_span (pow_ne_zero (e i) (hp i).ne_zero)
    exact Finite.of_equiv (∀ i : ι, ℤ ⧸ (Ideal.span ({p i ^ e i} : Set ℤ) : Submodule ℤ ℤ))
      (DFinsupp.equivFunOnFintype).symm
  let eqv' : A ≃ₗ[ℤ] (Fin d → ℤ) × T :=
    eqv.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).prodCongr (LinearEquiv.refl ℤ T))
  have hfinrank : Module.finrank ℤ A = d := by
    rw [eqv'.finrank_eq]
    have hge : d ≤ Module.finrank ℤ ((Fin d → ℤ) × T) := by
      let b : Fin d → (Fin d → ℤ) × T := fun i => (Pi.single i 1, 0)
      have hb : LinearIndependent ℤ b := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h1 : (∑ j : Fin d, g j • (Pi.single j (1 : ℤ) : Fin d → ℤ)) i = 0 := by
          have := congrArg Prod.fst hg
          simp only [b, Prod.smul_fst, Prod.fst_sum, Prod.fst_zero] at this
          exact congrFun this i
        simpa [Finset.sum_apply, Pi.single_apply] using h1
      simpa [Fintype.card_fin] using hb.fintype_card_le_finrank
    have hle : Module.finrank ℤ ((Fin d → ℤ) × T) ≤ d := by
      have hcard_le : Module.rank ℤ ((Fin d → ℤ) × T) ≤ (d : Cardinal) := by
        rw [Module.rank_def]
        refine ciSup_le fun ⟨s, hs⟩ => ?_
        have hs' : LinearIndependent ℤ (fun x : s => (x.1).1) := by
          have hs_ind : LinearIndependent ℤ (fun x : s => x.1) := hs
          rw [linearIndependent_iff'] at hs_ind ⊢
          intro t g hg i hi
          let z : (Fin d → ℤ) × T := ∑ j ∈ t, g j • j.1
          have hz1 : z.1 = 0 := by simpa [z, Prod.fst_sum, Prod.smul_fst] using hg
          have hord : 0 < addOrderOf z.2 := (isOfFinAddOrder_of_finite z.2).addOrderOf_pos
          have hz0 : (addOrderOf z.2 : ℤ) • z = 0 := by
            apply Prod.ext
            · simp [hz1]
            · change (addOrderOf z.2 : ℤ) • z.2 = 0
              rw [natCast_zsmul, addOrderOf_nsmul_eq_zero]
          have hsum0 : ∑ j ∈ t, ((addOrderOf z.2 : ℤ) * g j) • j.1 = 0 := by
            simpa [z, Finset.smul_sum, mul_smul] using hz0
          have hmul0 := hs_ind t (fun j => (addOrderOf z.2 : ℤ) * g j) hsum0 i hi
          exact (mul_eq_zero.mp hmul0).resolve_left (Int.natCast_ne_zero.mpr hord.ne')
        have hle_rank := hs'.cardinal_lift_le_rank
        have hFd : Module.rank ℤ (Fin d → ℤ) = d := by rw [rank_fun', Fintype.card_fin]
        rw [hFd] at hle_rank
        simpa using hle_rank
      have hnat : Module.finrank ℤ ((Fin d → ℤ) × T) =
          Cardinal.toNat (Module.rank ℤ ((Fin d → ℤ) × T)) := rfl
      rw [hnat]
      exact (Cardinal.toNat_le_toNat hcard_le Cardinal.natCast_lt_aleph0).trans_eq
        (Cardinal.toNat_natCast d)
    exact le_antisymm hle hge
  have hrd : r ≤ d := hfinrank ▸ hrank
  let embed : Fin r → Fin d := fun j => ⟨j.1, Nat.lt_of_lt_of_le j.2 hrd⟩
  let v : Fin r → A := fun j => eqv'.symm (Pi.single (embed j) (1 : ℤ), 0)
  refine ⟨v, fun i => ?_⟩
  let g : A →+ ℤ :=
    { toFun := fun P => (eqv' P).1 (embed i)
      map_zero' := by simp
      map_add' := fun P Q => by simp }
  refine ⟨(Int.castAddHom (ZMod 2)).comp g, ?_, ?_⟩
  · intro P k hk hP
    have he : g (k • P) = 0 := by rw [hP, map_zero]
    rw [map_zsmul, zsmul_eq_mul] at he
    have hz : g P = 0 := (mul_eq_zero.mp he).resolve_left hk
    simp [hz]
  · intro j
    change ((g (v j) : ℤ) : ZMod 2) = if j = i then 1 else 0
    have hgv : g (v j) = (Pi.single (embed j) (1 : ℤ) : Fin d → ℤ) (embed i) := by
      simp [g, v]
    rw [hgv]
    by_cases hji : j = i
    · subst j
      simp
    · have hne : embed i ≠ embed j := by
        intro heq
        apply hji
        exact Fin.ext (congrArg Fin.val heq).symm
      simp [hji, Pi.single_eq_of_ne hne]


/-- Local characters can use any modulus p > 1. Full column rank detects
independence even if the chosen points have even index in their saturation.
The binary detectors supplied below may use a different set of points. -/
theorem independent_of_residue_matrix {A : Type*} [AddCommGroup A] {r : ℕ}
    {I : Type*} (p : ℕ) (hp : 1 < p) (v : Fin r → A) (χ : I → A →+ ZMod p)
    (ht : ∀ i (x : A) (k : ℤ), k ≠ 0 → k • x = 0 → χ i x = 0)
    (hmat : ∀ c : Fin r → ZMod p, (∀ i, ∑ j, c j * χ i (v j) = 0) → ∀ j, c j = 0) :
    LinearIndependent ℤ v := by
  have descent (N : ℕ) : ∀ (a : Fin r → ℤ) (k : ℤ), k ≠ 0 →
      k • (∑ j, a j • v j) = 0 → ∀ i : Fin r, (a i).natAbs = N → a i = 0 := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a k hk ha i hN
      by_contra ne
      have hc (l : I) : ∑ j, (a j : ZMod p) * χ l (v j) = 0 := by
        simpa only [map_sum, map_zsmul, zsmul_eq_mul] using ht l _ k hk ha
      have hd (j : Fin r) : (p : ℤ) ∣ a j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (hmat (fun i => (a i : ZMod p)) hc j)
      choose b hb using hd
      have scaled : (k * (p:ℤ)) • (∑ j, b j • v j) = 0 := by
        rw [mul_smul, Finset.smul_sum]
        simpa only [hb, mul_smul] using ha
      have hpos : 0 < (b i).natAbs := Int.natAbs_pos.mpr (fun z => ne (by rw [hb i,z,mul_zero]))
      have he := congrArg Int.natAbs (hb i)
      rw [Int.natAbs_mul,Int.natAbs_natCast] at he
      have hlt : (b i).natAbs < N := by rw [← hN,he]; exact lt_mul_of_one_lt_left hpos hp
      have hpn : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have hbi := ih _ hlt b _ (mul_ne_zero hk hpn) scaled i rfl
      exact ne (by rw [hb i,hbi,mul_zero])
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  exact descent _ a 1 one_ne_zero (by simp [ha]) i rfl

theorem binary_table_of_residue_matrix {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    {r : ℕ} {I : Type*} (p : ℕ) (hp : 1 < p) (v : Fin r → A) (χ : I → A →+ ZMod p)
    (ht : ∀ i (x : A) (k : ℤ), k ≠ 0 → k • x = 0 → χ i x = 0)
    (hmat : ∀ c : Fin r → ZMod p, (∀ i, ∑ j, c j * χ i (v j) = 0) → ∀ j, c j = 0) :
    ∃ w : Fin r → A, ∀ i : Fin r, ∃ l : A →+ ZMod 2,
      (∀ (x : A) (k : ℤ), k ≠ 0 → k • x = 0 → l x = 0) ∧
      ∀ j, l (w j) = if j = i then 1 else 0 := by
  apply characters_of_finite_and_rank_le
  simpa using (independent_of_residue_matrix p hp v χ ht hmat).fintype_card_le_finrank

/-- Row reduction for the coefficient tables at 7, 23, 41 on 5077.a1 and
at 17, 23, 41, 43 on 234446.a1. The finite-place rows are reproducible
by group addition on the respective good reductions. -/
theorem rank_three_table : ∀ a b c : ZMod 3,
    a + 2*b + 2*c = 0 → a+c = 0 → a+2*c = 0 → a=0 ∧ b=0 ∧ c=0 := by decide

theorem rank_four_table : ∀ a b c d : ZMod 3,
    a+b+2*c+d=0 → a+c+2*d=0 → a+b+c=0 → c+2*d=0 →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by decide

open Filter
open scoped Topology
/-- A prime-to-p splitting kills the p-torsion class, even for a nonnormal subgroup. -/
theorem kill_from_subgroup (E : Affine ℚ) (p : ℕ) (z : cocycles E.galoisRepresentation 1)
    (hp : p • π E.galoisRepresentation 1 z = 0) (S : Subgroup (Field.absoluteGaloisGroup ℚ))
    (hindex : S.index ≠ 0) (hcop : p.Coprime S.index) (P : E.galoisRepresentation)
    (hres : ∀ σ ∈ S, ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
      E.galoisRepresentation.ρ σ P - P) : π E.galoisRepresentation 1 z = 0 := by
  obtain ⟨a,ha⟩ := index_smul_principal
    (fun g => (E.galoisRepresentation.ρ g).toLinearMap.toAddMonoidHom)
    (fun g h x => by change E.galoisRepresentation.ρ (g*h) x = _; rw [map_mul]; rfl)
    (fun x => by change E.galoisRepresentation.ρ 1 x = _; rw [map_one]; rfl)
    (fun σ => ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ)
    (fun g h => dict_mul z g h) S hindex P hres
  have hz := dict_zero_of_principal (S.index • z) a (fun σ => (dict_nsmul _ z σ).trans (ha σ))
  have hq : S.index • π E.galoisRepresentation 1 z = 0 := by
    simpa only [map_nsmul] using hz
  have hdiv := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hp) (addOrderOf_dvd_of_nsmul_eq_zero hq)
  rw [hcop.gcd_eq_one] at hdiv
  simpa only [Nat.eq_one_of_dvd_one hdiv, one_nsmul] using addOrderOf_nsmul_eq_zero (π E.galoisRepresentation 1 z)

/-- Ground-field Mordell-Weil and Kummer counting at arbitrary odd primes. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    Module.Finite ℤ E.Point ∧ ∀ p : ℕ, p.Prime → 2 < p →
    let C := homogeneousCochains E.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π E.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    let Z := (E.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom p).ker)
    let S := Z ⧸ ((nsmulAddMonoidHom p).ker.map d).comap Z.subtype
    Nat.card S = p^Module.finrank ℤ E.Point * Nat.card (nsmulAddMonoidHom (α := E.Point) p).ker *
      Nat.card (nsmulAddMonoidHom (α := E.tateShafarevich) p).ker

/-- A strict Selmer-order lower bound at all sufficiently large primes. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → 2 ≤ r → meromorphicOrderAt L 1 = r →
    let C := homogeneousCochains E.galoisRepresentation
    let d := (ConcreteCategory.hom (C.toCycles 0 1)).toLinearMap.toAddMonoidHom
    let f := (ConcreteCategory.hom (π E.galoisRepresentation 1)).toLinearMap.toAddMonoidHom
    ∀ᶠ p : ℕ in atTop, p.Prime →
    let Z := (E.tateShafarevich.comap f ⊓ (nsmulAddMonoidHom p).ker)
    let S := Z ⧸ ((nsmulAddMonoidHom p).ker.map d).comap Z.subtype
    p^(r-1) * Nat.card (nsmulAddMonoidHom (α := E.Point) p).ker < Nat.card S

/-- For arbitrarily large primes, each locally trivial p-torsion class splits
on some finite-index subgroup of index prime to p. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ᶠ p : ℕ in atTop, p.Prime ∧ ∀ z : cocycles E.galoisRepresentation 1,
      π E.galoisRepresentation 1 z ∈ E.tateShafarevich →
      p • π E.galoisRepresentation 1 z = 0 →
      ∃ (S : Subgroup (Field.absoluteGaloisGroup ℚ)) (P : E.galoisRepresentation),
        S.index ≠ 0 ∧ p.Coprime S.index ∧ ∀ σ ∈ S,
        ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1 σ =
          E.galoisRepresentation.ρ σ P - P

/-- A bounded exponent for the registered Sha group suffices for the
splitting hypothesis, and only primes dividing the exponent are excluded. -/
theorem splitting_of_bounded_exponent
    (bounded : ∀ (E : Affine ℚ) [E.IsElliptic], ∃ d : ℕ, 0 < d ∧
      ∀ x : E.tateShafarevich, d • x = 0) : H3 := by
  intro E _
  obtain ⟨d,hd,hann⟩ := bounded E
  apply frequently_atTop.mpr
  intro N
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N (d+1))
  refine ⟨p,(le_max_left ..).trans hp,hprime,?_⟩
  intro z hz hkill
  have hlarge := (le_max_right N (d+1)).trans hp
  have hc : p.Coprime d := hprime.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hd h)) (by omega))
  have hz' : d • π E.galoisRepresentation 1 z = 0 :=
    congrArg Subtype.val (hann ⟨_,hz⟩)
  have hord := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hkill)
    (addOrderOf_dvd_of_nsmul_eq_zero hz')
  rw [hc.gcd_eq_one] at hord
  have zero : π E.galoisRepresentation 1 z = 0 := by
    simpa only [Nat.eq_one_of_dvd_one hord, one_nsmul] using
      addOrderOf_nsmul_eq_zero (π E.galoisRepresentation 1 z)
  obtain ⟨a,ha⟩ := dict_principal_of_zero z zero
  exact ⟨⊤,a,by simp,by simp,fun σ _ => ha σ⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1.H1 := by
  intro arithmetic analytic splitting E _ L r hL hr ho
  obtain ⟨hfinite,hcount⟩ := arithmetic E
  let := hfinite
  obtain ⟨p,⟨hprime,hsplit⟩,hlower,htwo⟩ := ((splitting E).and_eventually
    ((analytic E L r hL hr ho).and (eventually_gt_atTop 2))).exists
  have hzero (x : (nsmulAddMonoidHom (α := E.tateShafarevich) p).ker) : x = 0 := by
    obtain ⟨z,hz⟩ := dict_homologyπ_surjective (homogeneousCochains E.galoisRepresentation) 0 x.val.val
    have hz' : π E.galoisRepresentation 1 z = x.val.val := hz
    have hk : p • π E.galoisRepresentation 1 z = 0 := by
      rw [hz']; exact congrArg Subtype.val x.property
    obtain ⟨S,P,hi,hcop,hres⟩ := hsplit z (hz' ▸ x.val.property) hk
    apply Subtype.ext; apply Subtype.ext
    exact hz'.symm.trans (kill_from_subgroup E p z hk S hi hcop P hres)
  have hcard : Nat.card (nsmulAddMonoidHom (α := E.tateShafarevich) p).ker = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun x y => (hzero x).trans (hzero y).symm⟩, ⟨0⟩⟩
  have h := hlower hprime
  change _ < _ at h
  rw [hcount p hprime htwo, hcard, mul_one] at h
  apply characters_of_finite_and_rank_le
  by_contra! hsmall
  have hpow : p^Module.finrank ℤ E.Point ≤ p^(r-1) :=
    Nat.pow_le_pow_right hprime.pos (by omega)
  exact (not_lt_of_ge (Nat.mul_le_mul_right _ hpow)) h

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R1_H1_R2
