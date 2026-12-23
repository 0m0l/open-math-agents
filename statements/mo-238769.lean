import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.CategoryTheory.Yoneda
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Restriction of a global moduli functor that admits a coarse moduli space

Source: https://mathoverflow.net/questions/238769

The MathOverflow post asks two questions about a functor `F : (Sch/k)^op ⥤ Sets` admitting a
coarse moduli space `M`, a `k`-point `x ∈ M(k)` corresponding to `α ∈ F(Spec k)`, and the local
restriction functor `F_x : Art(k) ⥤ Sets` given by
`A ↦ { β ∈ F(Spec A) | β|_{Spec k} = α }`:

1. Does `F_x` necessarily admit a hull?
2. If `F_x` admits a hull `R`, must `dim R = dim \hat{O}_{M, x}`?

Both answers are negative, even when `F` is a Zariski sheaf and `k` is algebraically closed:
1. Over an algebraically closed field `k` of characteristic `3`, the Zariski sheafification of
   `S ↦ (Γ(S, O_S) / Γ(S, O_S)^3) / {±1}` has coarse moduli space `M = Spec k`, yet `F_x` fails
   Schlessinger's axiom `(H2)` on `k[ε₁, ε₂]/(ε₁, ε₂)^2` and admits no hull.
2. Over an algebraically closed field `k` of characteristic `2`, the Zariski sheafification of
   `S ↦ Γ(S, O_S) / Γ(S, O_S)^2` has coarse moduli space `M = Spec k` (so
   `dim \hat{O}_{M, x} = 0`), while `F_x` admits the hull `R = k[[X]]` of Krull dimension `1 ≠ 0`.
-/

namespace OMA.S_mo_238769

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

/-- The category `Sch / k` of schemes over a field `k`. -/
abbrev SchemeOver (k : Type) [Field k] : Type 1 :=
  Over (Scheme.Spec.obj (op (CommRingCat.of k)))

/-- View a `k`-algebra `A` as an affine `k`-scheme `Spec A ⟶ Spec k`. -/
def overSpec (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] : SchemeOver k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

/-- The induced morphism `Spec B ⟶ Spec A` over `Spec k` from a `k`-algebra homomorphism
`f : A →ₐ[k] B`. -/
def overSpecMap {k : Type} [Field k] {A B : Type} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] (f : A →ₐ[k] B) : overSpec k B ⟶ overSpec k A :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    dsimp [overSpec]
    rw [← Spec.map_comp]
    congr 1
    rw [← CommRingCat.ofHom_comp]
    congr 1
    ext x
    exact f.commutes x)

/-- A coarse moduli space `(M, π)` for a functor `F : (Sch/k)^op ⥤ Type`: `π : F ⟶ h_M` is
bijective on `Spec Ω` for every algebraically closed field `Ω / k`, and is initial among natural
transformations from `F` to representable functors `h_Z`. -/
def IsCoarseModuliSpace (k : Type) [Field k] (F : (SchemeOver k)ᵒᵖ ⥤ Type)
    (M : SchemeOver k) (π : F ⟶ CategoryTheory.yoneda.obj M) : Prop :=
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω],
    Function.Bijective (π.app (op (overSpec k Ω)))) ∧
  (∀ (Z : SchemeOver k) (φ : F ⟶ CategoryTheory.yoneda.obj Z),
    ∃! (f : M ⟶ Z), φ = π ≫ CategoryTheory.Functor.map CategoryTheory.yoneda f)

/-- A local `k`-algebra `A` has residue field `k` when `k →+* A / m_A` is surjective (hence an
isomorphism). -/
def HasResidueField (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    [IsLocalRing A] : Prop :=
  Function.Surjective ((IsLocalRing.residue A).comp (algebraMap k A))

/-- The canonical `k`-algebra augmentation `A →ₐ[k] k` of a local `k`-algebra with residue field
`k`. -/
def localAugmentation (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    [IsLocalRing A] (hA : HasResidueField k A) : A →ₐ[k] k :=
  let f₀ : k →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp (algebraMap k A)
  let e : k ≃+* IsLocalRing.ResidueField A := RingEquiv.ofBijective f₀ ⟨f₀.injective, hA⟩
  { toRingHom := e.symm.toRingHom.comp (IsLocalRing.residue A)
    commutes' := fun c => by
      change e.symm (f₀ c) = c
      exact e.symm_apply_apply c }

/-- The restriction of `F` at a `k`-point `α ∈ F(Spec k)` to a local Artinian `k`-algebra `A`
with residue field `k`: `{ β ∈ F(Spec A) | β|_{Spec k} = α }`. -/
def restrictionSet (k : Type) [Field k] (F : (SchemeOver k)ᵒᵖ ⥤ Type)
    (α : F.obj (op (overSpec k k)))
    (A : Type) [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
    (hA : HasResidueField k A) : Type :=
  { β : F.obj (op (overSpec k A)) //
    F.map (overSpecMap (localAugmentation k A hA)).op β = α }

/-- Functorial action of a `k`-algebra homomorphism `f : A →ₐ[k] B` in `Art(k)` on the
restriction functor `F_x`. -/
def restrictionMap {k : Type} [Field k] {F : (SchemeOver k)ᵒᵖ ⥤ Type}
    {α : F.obj (op (overSpec k k))}
    {A B : Type} [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
    {hA : HasResidueField k A}
    [CommRing B] [Algebra k B] [IsLocalRing B] [IsArtinianRing B]
    {hB : HasResidueField k B}
    (f : A →ₐ[k] B) :
    restrictionSet k F α A hA → restrictionSet k F α B hB :=
  fun β => ⟨F.map (overSpecMap f).op β.1, by
    have hnil : ∀ m ∈ IsLocalRing.maximalIdeal A, IsNilpotent m := by
      intro m hm
      obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
      have hmJ : m ∈ (⊥ : Ideal A).jacobson := by
        rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact hm
      have hpow : m ^ n ∈ ((⊥ : Ideal A).jacobson) ^ n := Ideal.pow_mem_pow hmJ n
      rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
      exact ⟨n, hpow⟩
    have haug_comp : (localAugmentation k B hB).comp f = localAugmentation k A hA := by
      ext a
      set c : k := localAugmentation k A hA a
      set m : A := a - algebraMap k A c
      have hm_aug : localAugmentation k A hA m = 0 := by
        simp [m, c]
      have hm_res : IsLocalRing.residue A m = 0 := by
        let f₀ : k →+* IsLocalRing.ResidueField A := (IsLocalRing.residue A).comp (algebraMap k A)
        let e : k ≃+* IsLocalRing.ResidueField A := RingEquiv.ofBijective f₀ ⟨f₀.injective, hA⟩
        have h0 : e.symm (IsLocalRing.residue A m) = 0 := hm_aug
        exact e.symm.map_eq_zero_iff.mp h0
      have hm_max : m ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalRing.residue_eq_zero_iff m).mp hm_res
      obtain ⟨n, hn⟩ := hnil m hm_max
      have hfm_pow : (localAugmentation k B hB (f m)) ^ n = 0 := by
        rw [← map_pow, ← map_pow, hn, map_zero, map_zero]
      have hfm0 : localAugmentation k B hB (f m) = 0 := eq_zero_of_pow_eq_zero hfm_pow
      have ha : a = algebraMap k A c + m := by simp [m]
      rw [ha, map_add, AlgHom.comp_apply, AlgHom.comp_apply, f.commutes,
        (localAugmentation k B hB).commutes, hfm0, add_zero]
      rfl
    have hcomp : overSpecMap (localAugmentation k B hB) ≫ overSpecMap f =
        overSpecMap (localAugmentation k A hA) := by
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom (localAugmentation k B hB).toRingHom) ≫
          Spec.map (CommRingCat.ofHom f.toRingHom) =
        Spec.map (CommRingCat.ofHom (localAugmentation k A hA).toRingHom)
      rw [← Spec.map_comp]
      congr 1
      rw [← CommRingCat.ofHom_comp]
      congr 1
      exact congrArg AlgHom.toRingHom haug_comp
    rw [← Functor.map_comp_apply, ← op_comp, hcomp]
    exact β.2⟩

/-- Local `k`-algebra homomorphisms `R →ₐ[k] A` forming `h_R(A)`. -/
def LocalAlgHom (k : Type) [Field k] (R A : Type)
    [CommRing R] [Algebra k R] [IsLocalRing R]
    [CommRing A] [Algebra k A] [IsLocalRing A] : Type :=
  { φ : R →ₐ[k] A // IsLocalHom φ.toRingHom }

/-- A complete local Noetherian `k`-algebra `R` with residue field `k` is a hull of `F_x` if there
exists a smooth natural transformation `ξ : h_R ⟶ F_x` inducing a bijection on the dual numbers
`k[ε]`. -/
def IsHull (k : Type) [Field k] (F : (SchemeOver k)ᵒᵖ ⥤ Type)
    (α : F.obj (op (overSpec k k)))
    (R : Type) [CommRing R] [Algebra k R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (_hR : HasResidueField k R) : Prop :=
  letI : IsLocalRing (DualNumber k) :=
    IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
      rcases eq_or_ne x.fst 0 with hx | hx
      · right
        rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, hx,
          sub_zero]
        exact isUnit_one
      · left
        rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
        exact hx.isUnit
  haveI : Module.Finite k (DualNumber k) := by
    let e : (k × k) ≃ₗ[k] DualNumber k :=
      { toFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        invFun := fun x => (x.fst, x.snd)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp [DualNumber]
        right_inv := fun x => x.inl_fst_add_inr_snd_eq
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun _ _ => by ext <;> simp }
    exact Module.Finite.equiv e
  letI : IsArtinianRing (DualNumber k) :=
    IsArtinianRing.of_finite k (DualNumber k)
  let hDN : HasResidueField k (DualNumber k) := fun z => by
    obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective z
    refine ⟨x.fst, ?_⟩
    rw [RingHom.comp_apply, ← hx, ← sub_eq_zero, ← map_sub]
    have hsub : algebraMap k (DualNumber k) x.fst - x = TrivSqZeroExt.inr (-x.snd) := by
      ext <;> simp [DualNumber, TrivSqZeroExt.algebraMap_eq_inl]
    rw [hsub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simp
  ∃ ξ : ∀ (A : Type) [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
      (hA : HasResidueField k A),
      LocalAlgHom k R A → restrictionSet k F α A hA,
    (∀ (A B : Type) [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
        (hA : HasResidueField k A)
        [CommRing B] [Algebra k B] [IsLocalRing B] [IsArtinianRing B]
        (hB : HasResidueField k B)
        (f : A →ₐ[k] B) (φ : LocalAlgHom k R A),
        have hf_loc : IsLocalHom f.toRingHom := ⟨fun a ha => by
          by_contra ha_nu
          have ha_max : a ∈ IsLocalRing.maximalIdeal A :=
            (IsLocalRing.mem_maximalIdeal a).mpr ha_nu
          have hres : IsLocalRing.residue A a = 0 :=
            (IsLocalRing.residue_eq_zero_iff a).mpr ha_max
          let augA := localAugmentation k A hA
          let augB := localAugmentation k B hB
          have hnil : ∀ m ∈ IsLocalRing.maximalIdeal A, IsNilpotent m := by
            intro m hm
            obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
            have hmJ : m ∈ (⊥ : Ideal A).jacobson := by
              rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
              exact hm
            have hpow : m ^ n ∈ ((⊥ : Ideal A).jacobson) ^ n := Ideal.pow_mem_pow hmJ n
            rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hpow
            exact ⟨n, hpow⟩
          have haug_comp : augB.comp f = augA := by
            ext x
            set c : k := augA x
            set m : A := x - algebraMap k A c
            have hm_aug : augA m = 0 := by simp [m, c, augA]
            have hm_res : IsLocalRing.residue A m = 0 := by
              let f₀ : k →+* IsLocalRing.ResidueField A :=
                (IsLocalRing.residue A).comp (algebraMap k A)
              let e : k ≃+* IsLocalRing.ResidueField A :=
                RingEquiv.ofBijective f₀ ⟨f₀.injective, hA⟩
              exact e.symm.map_eq_zero_iff.mp hm_aug
            obtain ⟨n, hn⟩ := hnil m ((IsLocalRing.residue_eq_zero_iff m).mp hm_res)
            have hfm0 : augB (f m) = 0 :=
              eq_zero_of_pow_eq_zero (by rw [← map_pow, ← map_pow, hn, map_zero, map_zero])
            have hx : x = algebraMap k A c + m := by simp [m]
            rw [hx, map_add, AlgHom.comp_apply, AlgHom.comp_apply, f.commutes, augB.commutes,
              hfm0, add_zero]
            rfl
          have ha_aug : augA a = 0 := by
            let f₀ : k →+* IsLocalRing.ResidueField A :=
              (IsLocalRing.residue A).comp (algebraMap k A)
            let e : k ≃+* IsLocalRing.ResidueField A := RingEquiv.ofBijective f₀ ⟨f₀.injective, hA⟩
            change e.symm (IsLocalRing.residue A a) = 0
            rw [hres, map_zero]
          have hfa_aug : augB (f a) = 0 := by
            rw [← AlgHom.comp_apply augB f a, haug_comp, ha_aug]
          have hfa_res : IsLocalRing.residue B (f a) = 0 := by
            let f₀ : k →+* IsLocalRing.ResidueField B :=
              (IsLocalRing.residue B).comp (algebraMap k B)
            let e : k ≃+* IsLocalRing.ResidueField B := RingEquiv.ofBijective f₀ ⟨f₀.injective, hB⟩
            exact e.symm.map_eq_zero_iff.mp hfa_aug
          have hfa_max : f a ∈ IsLocalRing.maximalIdeal B :=
            (IsLocalRing.residue_eq_zero_iff (f a)).mp hfa_res
          exact (IsLocalRing.mem_maximalIdeal (f a)).mp hfa_max ha⟩
        ξ B hB ⟨f.comp φ.1,
          ⟨fun r hr => φ.2.map_nonunit r (hf_loc.map_nonunit (φ.1 r) hr)⟩⟩ =
          restrictionMap f (ξ A hA φ)) ∧
    Function.Bijective (ξ (DualNumber k) hDN) ∧
    (∀ (B A : Type) [CommRing B] [Algebra k B] [IsLocalRing B] [IsArtinianRing B]
        (hB : HasResidueField k B)
        [CommRing A] [Algebra k A] [IsLocalRing A] [IsArtinianRing A]
        (hA : HasResidueField k A)
        (f : B →ₐ[k] A), Function.Surjective f →
        ∀ (u : LocalAlgHom k R A) (v : restrictionSet k F α B hB),
          ξ A hA u = restrictionMap f v →
          ∃ w : LocalAlgHom k R B,
            f.comp w.1 = u.1 ∧ ξ B hB w = v)

/-- The completed local ring `\hat{O}_{M, x}` of a `k`-scheme `M` at a `k`-point
`x : Spec k ⟶ M`. -/
def completedStalk {k : Type} [Field k] (M : SchemeOver k) (x : overSpec k k ⟶ M) : Type :=
  let pt : M.left := x.left.base (IsLocalRing.closedPoint k)
  AdicCompletion (IsLocalRing.maximalIdeal (M.left.presheaf.stalk pt)) (M.left.presheaf.stalk pt)

/-- Commutative ring structure on the completed local ring `\hat{O}_{M, x}`. -/
instance instCommRingCompletedStalk {k : Type} [Field k] (M : SchemeOver k)
    (x : overSpec k k ⟶ M) : CommRing (completedStalk M x) := by
  dsimp [completedStalk]
  infer_instance

/-- Negative resolution of both questions in MathOverflow 238769:
1. There exists a field `k`, a functor `F : (Sch/k)^op ⥤ Type` admitting a coarse moduli space
   `(M, π)` and a `k`-point `x` (corresponding to `α ∈ F(Spec k)`) such that `F_x` admits no hull.
2. There exists a field `k`, a functor `F : (Sch/k)^op ⥤ Type` admitting a coarse moduli space
   `(M, π)`, a `k`-point `x` (corresponding to `α ∈ F(Spec k)`), and a complete local Noetherian
   `k`-algebra `R` with residue field `k` that is a hull of `F_x`, yet
   `dim R ≠ dim \hat{O}_{M, x}`. -/
theorem main :
    (∃ (k : Type) (_ : Field k) (F : (SchemeOver k)ᵒᵖ ⥤ Type) (M : SchemeOver k)
        (π : F ⟶ CategoryTheory.yoneda.obj M) (x : overSpec k k ⟶ M)
        (α : F.obj (op (overSpec k k))),
        IsCoarseModuliSpace k F M π ∧
        π.app (op (overSpec k k)) α = x ∧
        ¬ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsLocalRing R)
            (_ : IsNoetherianRing R) (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
            (hR : HasResidueField k R), IsHull k F α R hR) ∧
    (∃ (k : Type) (_ : Field k) (F : (SchemeOver k)ᵒᵖ ⥤ Type) (M : SchemeOver k)
        (π : F ⟶ CategoryTheory.yoneda.obj M) (x : overSpec k k ⟶ M)
        (α : F.obj (op (overSpec k k)))
        (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : IsLocalRing R)
        (_ : IsNoetherianRing R) (_ : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
        (hR : HasResidueField k R),
        IsCoarseModuliSpace k F M π ∧
        π.app (op (overSpec k k)) α = x ∧
        IsHull k F α R hR ∧
        ringKrullDim R ≠ ringKrullDim (completedStalk M x)) := by
  sorry

end

end OMA.S_mo_238769
