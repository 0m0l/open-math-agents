import OMAStatements.S_mo_259602
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Injective
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# MathOverflow 259602: Finitistic dimension equal to the dominant dimension

Proves that for a finite-dimensional self-injective `K`-algebra `A` and a finitely
generated indecomposable non-projective `A`-module `N`, the dominant dimension
`domDimEnd A (A × N)` equals the finitistic dimension `finitisticDim (Module.End A (A × N))`.
-/

namespace OMA.MO259602

open CategoryTheory CategoryTheory.Abelian

-- ===== MO259602/ModuleAlgebra.lean =====
open OMA.S_mo_259602


section BasicFinite

/-- View an `A`-module `M` as a `K`-module via `algebraMap K A`. -/
abbrev kMod (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Module K M :=
  Module.compHom M (algebraMap K A)

lemma isScalarTower_kMod (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] :
    @IsScalarTower K A M (Algebra.toSMul) inferInstance (kMod K A M).toSMul := by
  let _ : Module K M := kMod K A M
  refine ⟨fun c a m => ?_⟩
  change (c • a) • m = algebraMap K A c • (a • m)
  rw [Algebra.smul_def, mul_smul]

/-- Any `A`-linear map is `K`-linear for `kMod K A`. -/
def toKLinearMap (K A : Type) [Field K] [Ring A] [Algebra K A]
    {M M' : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (f : M →ₗ[A] M') :
    letI : Module K M := kMod K A M
    letI : Module K M' := kMod K A M'
    M →ₗ[K] M' := by
  letI : Module K M := kMod K A M
  letI : Module K M' := kMod K A M'
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => by
        change f (algebraMap K A c • x) = algebraMap K A c • f x
        exact f.map_smul _ _ }

lemma finite_kMod (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    letI : Module K M := kMod K A M
    Module.Finite K M := by
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := isScalarTower_kMod K A M
  exact Module.Finite.trans A M

/-- `A` is left Noetherian because it is finite-dimensional over `K`. -/
lemma isNoetherianRing_of_finite_alg (K A : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] : IsNoetherianRing A := by
  rw [isNoetherianRing_iff]
  refine ⟨fun I => ?_⟩
  have hK : (I.restrictScalars K).FG := IsNoetherian.noetherian (I.restrictScalars K)
  rcases hK with ⟨s, hs⟩
  refine ⟨s, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    have : x ∈ I.restrictScalars K := hs ▸ Submodule.subset_span hx
    exact this
  · intro x hx
    have hxK : x ∈ Submodule.span K (s : Set A) := hs.symm ▸ hx
    refine Submodule.span_induction (p := fun y _ => y ∈ Submodule.span A (s : Set A))
      (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
      (fun c y _ hy => by
        rw [Algebra.smul_def]; exact Submodule.smul_mem _ _ hy) hxK

/-- The `K`-module structure on `M →ₗ[A] M'` by post-scaling by `algebraMap K A c`. -/
abbrev homKMod (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M M' : Type) [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M'] :
    Module K (M →ₗ[A] M') where
  smul c f :=
    { toFun := fun x => algebraMap K A c • f x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, f.map_smul]
        rw [smul_smul, smul_smul, Algebra.commutes] }
  one_smul f := by ext x; change algebraMap K A 1 • f x = f x; simp
  mul_smul c₁ c₂ f := by
    ext x; change algebraMap K A (c₁ * c₂) • f x = algebraMap K A c₁ • (algebraMap K A c₂ • f x)
    rw [map_mul, mul_smul]
  smul_zero c := by ext x; change algebraMap K A c • (0 : M') = 0; simp
  smul_add c f g := by ext x; exact smul_add (algebraMap K A c) (f x) (g x)
  add_smul c₁ c₂ f := by
    ext x
    change algebraMap K A (c₁ + c₂) • f x = algebraMap K A c₁ • f x + algebraMap K A c₂ • f x
    rw [map_add, add_smul]
  zero_smul f := by ext x; change algebraMap K A 0 • f x = 0; simp

lemma finite_hom_kMod (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (M M' : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup M'] [Module A M'] [Module.Finite A M'] :
    letI : Module K (M →ₗ[A] M') := homKMod K A M M'
    Module.Finite K (M →ₗ[A] M') := by
  let _ : Module K M := kMod K A M
  let _ : Module K M' := kMod K A M'
  let _ : Module K (M →ₗ[A] M') := homKMod K A M M'
  have _ : Module.Finite K M := finite_kMod K A M
  have _ : Module.Finite K M' := finite_kMod K A M'
  let emb : (M →ₗ[A] M') →ₗ[K] (M →ₗ[K] M') :=
    { toFun := toKLinearMap K A
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  have hinj : Function.Injective emb := fun f g h => by
    ext x; exact LinearMap.congr_fun h x
  exact Module.Finite.of_injective emb hinj

/-- `Module.End A M` is a finite-dimensional `K`-algebra, hence left Noetherian. -/
abbrev endKAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] : Algebra K (Module.End A M) :=
  letI : Module K (Module.End A M) := homKMod K A M M
  Algebra.ofModule (fun c f g => by ext x; rfl) (fun c f g => by
    ext x
    change f (algebraMap K A c • g x) = algebraMap K A c • f (g x)
    exact f.map_smul _ _)

lemma isNoetherianRing_end (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsNoetherianRing (Module.End A M) := by
  let _ : Algebra K (Module.End A M) := endKAlgebra K A M
  have _ : Module.Finite K (Module.End A M) := by
    change @Module.Finite K (Module.End A M) _ _ (homKMod K A M M)
    exact finite_hom_kMod K A M M
  exact isNoetherianRing_of_finite_alg K (Module.End A M)

end BasicFinite

section FittingAndLocal

/-- Fitting's lemma (with positive exponent `m ≥ 1`) for an `A`-endomorphism of a f.g. `A`-module. -/
lemma fitting_lemma (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) :
    ∃ m : ℕ, 1 ≤ m ∧ IsCompl (LinearMap.ker (f ^ m)) (LinearMap.range (f ^ m)) := by
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := isScalarTower_kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  let d := Module.finrank K M
  have hker_mono : ∀ k, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + 1)) := by
    intro k x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [pow_succ', Module.End.mul_apply, hx, map_zero]
  have hker_eq : ∀ k, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1)) →
      ∀ j, LinearMap.ker (f ^ (k + j)) = LinearMap.ker (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · intro x hx
        have hx1 : f x ∈ LinearMap.ker (f ^ (k + j)) := by
          rw [LinearMap.mem_ker] at hx ⊢
          rw [← Module.End.mul_apply, ← pow_succ, show k + j + 1 = k + (j + 1) by omega]
          exact hx
        rw [ih] at hx1
        have hx2 : x ∈ LinearMap.ker (f ^ (k + 1)) := by
          rw [LinearMap.mem_ker] at hx1 ⊢
          rw [pow_succ, Module.End.mul_apply]
          exact hx1
        rwa [← hk] at hx2
      · intro x hx
        have : ∀ n, LinearMap.ker (f ^ k) ≤ LinearMap.ker (f ^ (k + n)) := by
          intro n; induction n with
          | zero => exact le_rfl
          | succ n ihn => exact ihn.trans (hker_mono (k + n))
        exact this (j + 1) hx
  have hker_stab : ∃ m ≤ d, LinearMap.ker (f ^ m) = LinearMap.ker (f ^ (m + 1)) := by
    by_contra h
    push Not at h
    have hlt : ∀ k ≤ d + 1, k ≤ Module.finrank K ((LinearMap.ker (f ^ k)).restrictScalars K) := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hlt_sub : (LinearMap.ker (f ^ k)).restrictScalars K <
            (LinearMap.ker (f ^ (k + 1))).restrictScalars K :=
          lt_of_le_of_ne (hker_mono k)
            (fun heq => h k (by omega) (by ext x; exact SetLike.ext_iff.mp heq x))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have hle := Submodule.finrank_le ((LinearMap.ker (f ^ (d + 1))).restrictScalars K)
    have := hlt (d + 1) le_rfl
    omega
  have hrng_anti : ∀ k, LinearMap.range (f ^ (k + 1)) ≤ LinearMap.range (f ^ k) := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    refine ⟨f x, ?_⟩
    rw [pow_succ, Module.End.mul_apply]
  have hrng_eq : ∀ k, LinearMap.range (f ^ (k + 1)) = LinearMap.range (f ^ k) →
      ∀ j, LinearMap.range (f ^ (k + j)) = LinearMap.range (f ^ k) := by
    intro k hk j
    induction j with
    | zero => simp
    | succ j ih =>
      apply le_antisymm
      · have : ∀ n, LinearMap.range (f ^ (k + n)) ≤ LinearMap.range (f ^ k) := by
          intro n; induction n with
          | zero => exact le_rfl
          | succ n ihn => exact (hrng_anti (k + n)).trans ihn
        exact this (j + 1)
      · intro y hy
        rw [← hk] at hy
        rcases hy with ⟨x, rfl⟩
        have hx : (f ^ k) x ∈ LinearMap.range (f ^ (k + j)) := by rw [ih]; exact ⟨x, rfl⟩
        rcases hx with ⟨z, hz⟩
        refine ⟨z, ?_⟩
        rw [show k + (j + 1) = (k + j) + 1 by omega, pow_succ', Module.End.mul_apply, hz,
          ← Module.End.mul_apply, ← pow_succ']
  have hrng_stab : ∃ m ≤ d, LinearMap.range (f ^ (m + 1)) = LinearMap.range (f ^ m) := by
    by_contra h
    push Not at h
    have hgt : ∀ k ≤ d + 1, Module.finrank K ((LinearMap.range (f ^ k)).restrictScalars K) + k ≤ d := by
      intro k hk
      induction k with
      | zero => simpa using Submodule.finrank_le ((LinearMap.range (f ^ 0)).restrictScalars K)
      | succ k ih =>
        have hlt_sub : (LinearMap.range (f ^ (k + 1))).restrictScalars K <
            (LinearMap.range (f ^ k)).restrictScalars K :=
          lt_of_le_of_ne (hrng_anti k)
            (fun heq => h k (by omega) (by ext x; exact SetLike.ext_iff.mp heq x))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have := hgt (d + 1) le_rfl
    omega
  obtain ⟨m₁, hm₁, hkm₁⟩ := hker_stab
  obtain ⟨m₂, hm₂, hrm₂⟩ := hrng_stab
  let m := d + 1
  refine ⟨m, by omega, ?_⟩
  have hk2 : LinearMap.ker (f ^ (m + m)) = LinearMap.ker (f ^ m) := by
    have h1 := hker_eq m₁ hkm₁ (m - m₁)
    have h2 := hker_eq m₁ hkm₁ (m + m - m₁)
    rw [show m₁ + (m - m₁) = m by omega] at h1
    rw [show m₁ + (m + m - m₁) = m + m by omega] at h2
    rw [h2, h1]
  have hr2 : LinearMap.range (f ^ (m + m)) = LinearMap.range (f ^ m) := by
    have h1 := hrng_eq m₂ hrm₂ (m - m₂)
    have h2 := hrng_eq m₂ hrm₂ (m + m - m₂)
    rw [show m₂ + (m - m₂) = m by omega] at h1
    rw [show m₂ + (m + m - m₂) = m + m by omega] at h2
    rw [h2, h1]
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hxk, hxr⟩
    rcases hxr with ⟨y, rfl⟩
    have hy : y ∈ LinearMap.ker (f ^ (m + m)) := by
      change (f ^ m) y ∈ LinearMap.ker (f ^ m) at hxk
      rw [LinearMap.mem_ker] at hxk ⊢
      rw [pow_add, Module.End.mul_apply, hxk]
    rw [hk2, LinearMap.mem_ker] at hy
    simpa [Submodule.mem_bot] using hy
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hfx : (f ^ m) x ∈ LinearMap.range (f ^ (m + m)) := by
      rw [hr2]; exact ⟨x, rfl⟩
    rcases hfx with ⟨y, hy⟩
    rw [Submodule.mem_sup]
    refine ⟨x - (f ^ m) y, ?_, (f ^ m) y, ⟨y, rfl⟩, sub_add_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, ← Module.End.mul_apply, ← pow_add, hy, sub_self]

/-- An injective `A`-endomorphism of a finite-dim `A`-module is a unit in `Module.End A M`. -/
lemma isUnit_of_injective_end (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) (hinj : Function.Injective f) : IsUnit f := by
  let _ : Module K M := kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := toKLinearMap K A f)).mp hinj
  let e : M ≃ₗ[A] M := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
  refine ⟨⟨f, e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x

/-- A surjective `A`-endomorphism of a finite-dim `A`-module is a unit in `Module.End A M`. -/
lemma isUnit_of_surjective_end (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (f : Module.End A M) (hsurj : Function.Surjective f) : IsUnit f := by
  let _ : Module K M := kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective (f := toKLinearMap K A f)).mpr hsurj
  exact isUnit_of_injective_end K A f hinj

/-- If `x` is nilpotent in any ring, then `1 - x` is a unit. -/
lemma isUnit_one_sub_of_pow_eq_zero {R : Type*} [Ring R] {x : R} {m : ℕ} (hm : x ^ m = 0) :
    IsUnit (1 - x) := by
  let inv := ∑ i ∈ Finset.range m, x ^ i
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n, x ^ i - ∑ i ∈ Finset.range n, x ^ (i + 1) =
      x ^ 0 - x ^ n := by
    intro n; induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        show (∑ i ∈ Finset.range k, x ^ i + x ^ k) - (∑ i ∈ Finset.range k, x ^ (i + 1) + x ^ (k + 1)) =
          (∑ i ∈ Finset.range k, x ^ i - ∑ i ∈ Finset.range k, x ^ (i + 1)) + (x ^ k - x ^ (k + 1)) by abel,
        ih]
      abel
  have hmul1 : (1 - x) * inv = 1 := by
    rw [sub_mul, one_mul]
    change ∑ i ∈ Finset.range m, x ^ i - x * ∑ i ∈ Finset.range m, x ^ i = 1
    rw [Finset.mul_sum]
    have hshift : ∑ i ∈ Finset.range m, x * x ^ i = ∑ i ∈ Finset.range m, x ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => (pow_succ' x i).symm
    rw [hshift, htel m, pow_zero, hm, sub_zero]
  have hmul2 : inv * (1 - x) = 1 := by
    rw [mul_sub, mul_one]
    change ∑ i ∈ Finset.range m, x ^ i - (∑ i ∈ Finset.range m, x ^ i) * x = 1
    rw [Finset.sum_mul]
    have hshift : ∑ i ∈ Finset.range m, x ^ i * x = ∑ i ∈ Finset.range m, x ^ (i + 1) :=
      Finset.sum_congr rfl fun i _ => (pow_succ x i).symm
    rw [hshift, htel m, pow_zero, hm, sub_zero]
  exact ⟨⟨1 - x, inv, hmul1, hmul2⟩, rfl⟩

/-- Every endomorphism of an indecomposable f.g. `A`-module is either a unit or nilpotent. -/
lemma unit_or_nilpotent_of_isIndecomposable (K A : Type) [Field K] [Ring A] [Algebra K A]
    [Module.Finite K A] {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hind : IsIndecomposable A N) (f : Module.End A N) :
    IsUnit f ∨ ∃ m : ℕ, f ^ m = 0 := by
  obtain ⟨m, hm1, hcompl⟩ := fitting_lemma K A f
  rcases hind.2 _ _ hcompl with hk | hr
  · left
    have hfm : Function.Injective (f ^ m) := LinearMap.ker_eq_bot.mp hk
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hinj : Function.Injective f := fun x y hxy =>
      hfm (by rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, hxy])
    exact isUnit_of_injective_end K A f hinj
  · right
    refine ⟨m, ?_⟩
    ext x
    have hx : (f ^ m) x ∈ (⊥ : Submodule A N) := hr ▸ ⟨x, rfl⟩
    simpa using hx

lemma nonunit_mul_left (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : Module.End A N} (hf : ¬ IsUnit f) (h : Module.End A N) : ¬ IsUnit (h * f) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  have hinj : Function.Injective f := fun x y hxy => by
    have h1 : (h * f) x = (h * f) y := by simp [Module.End.mul_apply, hxy]
    have h2 : (u : Module.End A N) x = (u : Module.End A N) y := by rwa [hu]
    have h3 := congrArg (fun z => ((u⁻¹ : (Module.End A N)ˣ) : Module.End A N) z) h2
    simpa [← Module.End.mul_apply] using h3
  exact hf (isUnit_of_injective_end K A f hinj)

lemma nonunit_mul_right (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    {f : Module.End A N} (hf : ¬ IsUnit f) (h : Module.End A N) : ¬ IsUnit (f * h) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  have hsurj : Function.Surjective f := fun y => by
    refine ⟨h (((u⁻¹ : (Module.End A N)ˣ) : Module.End A N) y), ?_⟩
    have h1 : (f * h) (((u⁻¹ : (Module.End A N)ˣ) : Module.End A N) y) = y := by
      rw [← hu, ← Module.End.mul_apply]
      simp
    exact h1
  exact hf (isUnit_of_surjective_end K A f hsurj)

/-- Locality of `Module.End A N` for indecomposable finite-dim `N`: non-units are closed under `+`. -/
lemma nonunit_add_nonunit (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hind : IsIndecomposable A N) {f g : Module.End A N} (hf : ¬ IsUnit f) (hg : ¬ IsUnit g) :
    ¬ IsUnit (f + g) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  let uinv : Module.End A N := (u⁻¹ : (Module.End A N)ˣ)
  have hf' : ¬ IsUnit (uinv * f) := nonunit_mul_left K A hf uinv
  have hg' : ¬ IsUnit (uinv * g) := nonunit_mul_left K A hg uinv
  rcases unit_or_nilpotent_of_isIndecomposable K A hind (uinv * f) with h1 | ⟨m, hm⟩
  · exact hf' h1
  · have hsum : uinv * f + uinv * g = 1 := by
      rw [← mul_add, ← hu]; exact u.inv_mul
    have hge : uinv * g = 1 - uinv * f := eq_sub_of_add_eq' hsum
    rw [hge] at hg'
    exact hg' (isUnit_one_sub_of_pow_eq_zero hm)

/-- Nakayama nilpotency: every product of `finrank K N` non-units in `Module.End A N` vanishes. -/
lemma prod_nonunits_eq_zero (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hind : IsIndecomposable A N) :
    ∃ L : ℕ, ∀ l : List (Module.End A N), l.length = L →
      (∀ x ∈ l, ¬ IsUnit x) → l.prod = 0 := by
  classical
  let _ : Module K N := kMod K A N
  have _ : Module.Finite K N := finite_kMod K A N
  let _ : Module K (Module.End A N) := homKMod K A N N
  let J : Set (Module.End A N) := {f | ¬ IsUnit f}
  let step : Submodule K N → Submodule K N := fun W =>
    Submodule.span K {y : N | ∃ f ∈ J, ∃ x ∈ W, f x = y}
  let Nk : ℕ → Submodule K N := fun k => Nat.rec ⊤ (fun _ W => step W) k
  have hstep_le : ∀ W : Submodule K N, (∀ g : Module.End A N, ∀ x ∈ W, g x ∈ W) →
      step W ≤ W := by
    intro W hW
    rw [Submodule.span_le]
    rintro y ⟨f, _, x, hx, rfl⟩
    exact hW f x hx
  have hNk_inv : ∀ k (g : Module.End A N) (x : N), x ∈ Nk k → g x ∈ Nk k := by
    intro k
    induction k with
    | zero => intro g x _; trivial
    | succ k _ =>
      intro g x hx
      change x ∈ step (Nk k) at hx
      change g x ∈ step (Nk k)
      have hlin : (toKLinearMap K A g) x ∈ Submodule.map (toKLinearMap K A g) (step (Nk k)) :=
        Submodule.mem_map_of_mem hx
      have hsub : Submodule.map (toKLinearMap K A g) (step (Nk k)) ≤ step (Nk k) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨f, hf, z, hz, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨g * f, nonunit_mul_left K A hf g, z, hz, rfl⟩
      exact hsub hlin
  have hNk_anti : ∀ k, Nk (k + 1) ≤ Nk k := fun k => hstep_le (Nk k) (hNk_inv k)
  have hnak : ∀ W : Submodule K N, (∀ g : Module.End A N, ∀ x ∈ W, g x ∈ W) →
      step W = W → W = ⊥ := by
    intro W _ hstepW
    have hEgen : ∃ s : Finset N, (∀ v ∈ s, v ∈ W) ∧
        ∀ x ∈ W, ∃ c : N → Module.End A N, x = ∑ v ∈ s, c v v := by
      let b := Module.finBasis K W
      have hb_inj : Function.Injective (fun i => (b i : N)) :=
        Subtype.val_injective.comp b.injective
      refine ⟨Finset.univ.image (fun i => (b i : N)), ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact (b i).2
      · intro x hx
        let f0 : N → Module.End A N := fun v =>
          if h : ∃ i, (b i : N) = v then
            (b.repr ⟨x, hx⟩ h.choose) • (LinearMap.id : Module.End A N)
          else 0
        refine ⟨f0, ?_⟩
        have hsum : ∑ i, b.repr ⟨x, hx⟩ i • b i = ⟨x, hx⟩ := b.sum_repr ⟨x, hx⟩
        have hval : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : N) := by
          calc x = ((⟨x, hx⟩ : W) : N) := rfl
            _ = ((∑ i, b.repr ⟨x, hx⟩ i • b i : W) : N) := by rw [hsum]
            _ = ∑ i, b.repr ⟨x, hx⟩ i • (b i : N) := by
              rw [AddSubmonoidClass.coe_finsetSum]; rfl
        rw [hval, Finset.sum_image (fun i _ j _ h => hb_inj h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hex : ∃ j, (b j : N) = (b i : N) := ⟨i, rfl⟩
        have hch : hex.choose = i := hb_inj hex.choose_spec
        simp only [f0, dif_pos hex, hch]
        rfl
    let P : ℕ → Prop := fun m => ∃ s : Finset N, s.card = m ∧ (∀ v ∈ s, v ∈ W) ∧
      ∀ x ∈ W, ∃ c : N → Module.End A N, x = ∑ v ∈ s, c v v
    have hexP : ∃ m, P m := by
      obtain ⟨s, hs1, hs2⟩ := hEgen; exact ⟨s.card, s, rfl, hs1, hs2⟩
    let m0 := Nat.find hexP
    obtain ⟨s, hscard, hsW, hsgen⟩ := Nat.find_spec hexP
    by_cases hm0 : m0 = 0
    · rw [Finset.card_eq_zero.mp (hscard.trans hm0)] at hsgen
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨c, hc⟩ := hsgen x hx
      simpa using hc
    · have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v0, hv0⟩ := hsne
      have hv0_step : v0 ∈ step W := hstepW.symm ▸ hsW v0 hv0
      have hstep_expr : ∀ z ∈ step W, ∃ g : N → Module.End A N,
          (∀ v ∈ s, ¬ IsUnit (g v)) ∧ z = ∑ v ∈ s, g v v := by
        intro z hz
        refine Submodule.span_induction (p := fun z _ => ∃ g : N → Module.End A N,
            (∀ v ∈ s, ¬ IsUnit (g v)) ∧ z = ∑ v ∈ s, g v v) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨f, hf, x, hx, rfl⟩
          obtain ⟨c, rfl⟩ := hsgen x hx
          refine ⟨fun v => f * c v, fun v _ => nonunit_mul_right K A hf (c v), ?_⟩
          rw [map_sum]; rfl
        · refine ⟨fun _ => 0, fun _ _ => ?_, by simp⟩
          intro h
          have _ : Nontrivial N := hind.1
          rcases h with ⟨u, hu⟩
          have h01 : (0 : Module.End A N) = 1 := by
            have := u.mul_inv; rwa [hu, zero_mul] at this
          obtain ⟨x, y, hxy⟩ := exists_pair_ne N
          have hx := LinearMap.congr_fun h01 x
          have hy := LinearMap.congr_fun h01 y
          simp at hx hy
          exact hxy (hx.symm.trans hy)
        · rintro _ _ _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
          refine ⟨fun v => g₁ v + g₂ v,
            fun v hv => nonunit_add_nonunit K A hind (hg₁ v hv) (hg₂ v hv), ?_⟩
          rw [← Finset.sum_add_distrib]; rfl
        · rintro c _ _ ⟨g, hg, rfl⟩
          refine ⟨fun v => (c • (LinearMap.id : Module.End A N)) * g v,
            fun v hv => nonunit_mul_left K A (hg v hv) _, ?_⟩
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          change algebraMap K A c • g v v = algebraMap K A c • g v v
          rfl
      obtain ⟨g, hgJ, hv0eq⟩ := hstep_expr v0 hv0_step
      rcases unit_or_nilpotent_of_isIndecomposable K A hind (g v0) with hu | ⟨q, hq⟩
      · exact absurd hu (hgJ v0 hv0)
      · obtain ⟨u, hu⟩ := isUnit_one_sub_of_pow_eq_zero hq
        let uinv : Module.End A N := (u⁻¹ : (Module.End A N)ˣ)
        have hv0_comb : v0 = ∑ v ∈ s.erase v0, (uinv * g v) v := by
          have h1 : (1 - g v0) v0 = ∑ v ∈ s.erase v0, g v v := by
            rw [LinearMap.sub_apply, Module.End.one_apply]
            have h2 := Finset.add_sum_erase s (fun v => g v v) hv0
            rw [← h2] at hv0eq
            exact (eq_sub_of_add_eq' hv0eq.symm).symm
          have h2 := congrArg uinv h1
          rw [← Module.End.mul_apply, ← hu, show uinv * (u : Module.End A N) = 1 from u.inv_mul,
            Module.End.one_apply, map_sum] at h2
          exact h2
        have hlt : P (m0 - 1) := by
          refine ⟨s.erase v0, by rw [Finset.card_erase_of_mem hv0, hscard],
            fun v hv => hsW v (Finset.mem_of_mem_erase hv), ?_⟩
          intro x hx
          obtain ⟨c, rfl⟩ := hsgen x hx
          refine ⟨fun v => c v0 * (uinv * g v) + c v, ?_⟩
          rw [← Finset.add_sum_erase s (fun v => c v v) hv0]
          calc
            c v0 v0 + ∑ v ∈ s.erase v0, c v v
                = c v0 (∑ v ∈ s.erase v0, (uinv * g v) v) + ∑ v ∈ s.erase v0, c v v := by
                  rw [← hv0_comb]
            _ = ∑ v ∈ s.erase v0, c v0 ((uinv * g v) v) + ∑ v ∈ s.erase v0, c v v := by
                  rw [map_sum]
            _ = ∑ v ∈ s.erase v0, (c v0 * (uinv * g v) + c v) v := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  simp [LinearMap.add_apply, Module.End.mul_apply]
        exact absurd hlt (Nat.find_min hexP (by omega : m0 - 1 < m0))
  let L := Module.finrank K N
  have hNL : Nk L = ⊥ := Classical.byContradiction fun hne => by
    have hmono : ∀ a b, a ≤ b → Nk b ≤ Nk a := by
      intro a b hab; induction hab with
      | refl => exact le_rfl
      | step _ ihab => exact (hNk_anti _).trans ihab
    have hlt : ∀ k ≤ L, Module.finrank K (Nk k) + k ≤ L := by
      intro k hk
      induction k with
      | zero =>
        change Module.finrank K (⊤ : Submodule K N) + 0 ≤ L
        rw [add_zero, finrank_top]
      | succ k ih =>
        have hne_k : Nk k ≠ ⊥ := fun hk0 =>
          hne (le_bot_iff.mp ((hmono k L (by omega)).trans (le_of_eq hk0)))
        have hlt_sub : Nk (k + 1) < Nk k :=
          lt_of_le_of_ne (hNk_anti k) (fun heq => hne_k (hnak (Nk k) (hNk_inv k) heq))
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have h0 := hlt L le_rfl
    have hfr0 : Module.finrank K (Nk L) = 0 := by omega
    exact hne (Submodule.finrank_eq_zero.mp hfr0)
  refine ⟨L, fun l hlen hl => ?_⟩
  have hmem : ∀ (xs : List (Module.End A N)), (∀ f ∈ xs, ¬ IsUnit f) →
      ∀ x : N, xs.prod x ∈ Nk xs.length := by
    intro xs
    induction xs with
    | nil => intro _ x; trivial
    | cons f rest ih =>
      intro hfr x
      simp only [List.prod_cons, List.length_cons, Module.End.mul_apply]
      have hf : f ∈ J := hfr f (by simp)
      have hr : rest.prod x ∈ Nk rest.length := ih (fun g hg => hfr g (by simp [hg])) x
      exact Submodule.subset_span ⟨f, hf, rest.prod x, hr, rfl⟩
  ext x
  have hx : l.prod x ∈ Nk L := hlen ▸ hmem l hl x
  rw [hNL, Submodule.mem_bot] at hx
  exact hx

end FittingAndLocal

section AddMDecomp

/-- Split a direct summand off a module from maps `s : N →ₗ[A] U` and `r : U →ₗ[A] N` with `r ∘ s = id`. -/
noncomputable def splitEquivOfRetract {A U N : Type} [Ring A] [AddCommGroup U] [Module A U]
    [AddCommGroup N] [Module A N]
    (s : N →ₗ[A] U) (r : U →ₗ[A] N) (hrs : r.comp s = LinearMap.id) :
    U ≃ₗ[A] (LinearMap.ker r) × N where
  toFun u := (⟨u - s (r u), by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hrs, LinearMap.id_apply, sub_self]⟩, r u)
  invFun p := p.1.1 + s p.2
  left_inv u := by simp
  right_inv p := by
    rcases p with ⟨⟨u, hu⟩, n⟩
    rw [LinearMap.mem_ker] at hu
    have hr : r (u + s n) = n := by
      rw [map_add, hu, zero_add, ← LinearMap.comp_apply, hrs, LinearMap.id_apply]
    ext
    · simp [hr]
    · exact hr
  map_add' u₁ u₂ := by ext <;> simp [sub_add_sub_comm]
  map_smul' a u := by ext <;> simp [smul_sub]

/-- Every direct summand of `Fin r → (A × N)` (for indecomposable f.g. `N`) decomposes as
`P × (Fin b → N)` with `P` finitely generated projective over `A`. -/
lemma exists_proj_prod_fin_of_summand (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N] (hind : IsIndecomposable A N) :
    ∀ {U : Type} [AddCommGroup U] [Module A U] [Module.Finite A U]
      (r : ℕ) (ι : U →ₗ[A] (Fin r → A × N)) (π : (Fin r → A × N) →ₗ[A] U),
      π.comp ι = LinearMap.id →
      ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P),
        Module.Projective A P ∧ Module.Finite A P ∧
        ∃ b : ℕ, Nonempty (U ≃ₗ[A] P × (Fin b → N)) := by
  obtain ⟨L, hL⟩ := prod_nonunits_eq_zero K A hind
  suffices h : ∀ (d : ℕ) (U : Type) [AddCommGroup U] [Module A U] [Module.Finite A U],
      (letI : Module K U := kMod K A U; Module.finrank K U ≤ d) →
      ∀ (r : ℕ) (ι : U →ₗ[A] (Fin r → A × N)) (π : (Fin r → A × N) →ₗ[A] U),
        π.comp ι = LinearMap.id →
        ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P),
          Module.Projective A P ∧ Module.Finite A P ∧
          ∃ b : ℕ, Nonempty (U ≃ₗ[A] P × (Fin b → N)) by
    intro U _ _ _ r ι π hπι
    let _ : Module K U := kMod K A U
    exact h (Module.finrank K U) U le_rfl r ι π hπι
  intro d
  induction d with
  | zero =>
    intro U _ _ _ hd r ι π _
    let _ : Module K U := kMod K A U
    have _ : Module.Finite K U := finite_kMod K A U
    have hfr0 : Module.finrank K U = 0 := Nat.eq_zero_of_le_zero hd
    have _ : Subsingleton U := by
      have htop : (⊤ : Submodule K U) = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hfr0)
      exact ⟨fun x y => by
        have hx : x = 0 := (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
        have hy : y = 0 := (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
        rw [hx, hy]⟩
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, 0, ⟨?_⟩⟩
    exact
      { toFun := fun _ => (PUnit.unit, Fin.elim0)
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun p => by
          rcases p with ⟨⟨⟩, f⟩
          exact Prod.ext rfl (funext fun i => i.elim0)
        map_add' := fun _ _ => Prod.ext rfl (funext fun i => i.elim0)
        map_smul' := fun _ _ => Prod.ext rfl (funext fun i => i.elim0) }
  | succ d ih =>
    intro U _ _ _ hd r ι π hπι
    let ιN : Fin r → (U →ₗ[A] N) := fun j =>
      (LinearMap.snd A A N).comp ((LinearMap.proj j).comp ι)
    let πN : Fin r → (N →ₗ[A] U) := fun j =>
      π.comp ((LinearMap.single A (fun _ : Fin r => A × N) j).comp (LinearMap.inr A A N))
    let ιA : Fin r → (U →ₗ[A] A) := fun j =>
      (LinearMap.fst A A N).comp ((LinearMap.proj j).comp ι)
    let πA : Fin r → (A →ₗ[A] U) := fun j =>
      π.comp ((LinearMap.single A (fun _ : Fin r => A × N) j).comp (LinearMap.inl A A N))
    have hdecomp : (∑ j : Fin r, (πA j).comp (ιA j)) + (∑ j : Fin r, (πN j).comp (ιN j)) =
        LinearMap.id := by
      ext u
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
      rw [← Finset.sum_add_distrib]
      have hsum : ∑ j : Fin r,
          (LinearMap.single A (fun _ : Fin r => A × N) j ((ι u j).1, 0) +
           LinearMap.single A (fun _ : Fin r => A × N) j (0, (ι u j).2)) = ι u := by
        ext j
        · simp only [Finset.sum_apply, Pi.add_apply, LinearMap.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        · simp only [Finset.sum_apply, Pi.add_apply, LinearMap.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
      have h2 : ∑ j : Fin r, (πA j (ιA j u) + πN j (ιN j u)) = π (ι u) := by
        rw [← hsum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [πA, ιA, πN, ιN, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.proj_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_add]
      rw [h2]
      exact LinearMap.congr_fun hπι u
    by_cases hunit : ∃ i j : Fin r, IsUnit ((ιN i).comp (πN j))
    · obtain ⟨i, j, ⟨u, hu⟩⟩ := hunit
      let uinv : Module.End A N := (u⁻¹ : (Module.End A N)ˣ)
      let s : N →ₗ[A] U := πN j
      let rMap : U →ₗ[A] N := uinv.comp (ιN i)
      have hrs : rMap.comp s = LinearMap.id := by
        change uinv * ((ιN i).comp (πN j)) = 1
        rw [← hu]; exact u.inv_mul
      let eSplit : U ≃ₗ[A] (LinearMap.ker rMap) × N := splitEquivOfRetract s rMap hrs
      let U' := LinearMap.ker rMap
      let ι' : U' →ₗ[A] (Fin r → A × N) := ι.comp U'.subtype
      let π' : (Fin r → A × N) →ₗ[A] U' :=
        (LinearMap.fst A U' N).comp (eSplit.toLinearMap.comp π)
      have hπι' : π'.comp ι' = LinearMap.id := by
        ext ⟨u', hu'⟩
        simp only [π', ι', LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply]
        have h1 : π (ι u') = u' := LinearMap.congr_fun hπι u'
        rw [h1]
        simp only [eSplit, splitEquivOfRetract, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.fst_apply]
        rw [LinearMap.mem_ker] at hu'
        simp [hu']
      have _ : Module.Finite A U' := by
        have hsurj : Function.Surjective ((LinearMap.fst A U' N).comp eSplit.toLinearMap) :=
          (LinearMap.fst_surjective (R := A) (M := U') (M₂ := N)).comp eSplit.surjective
        exact Module.Finite.of_surjective _ hsurj
      have hdimU' : (letI : Module K U' := kMod K A U'; Module.finrank K U' ≤ d) := by
        let _ : Module K U := kMod K A U
        let _ : Module K U' := kMod K A U'
        let _ : Module K N := kMod K A N
        have _ : Module.Finite K U := finite_kMod K A U
        have _ : Module.Finite K U' := finite_kMod K A U'
        have _ : Module.Finite K N := finite_kMod K A N
        let eK : U ≃ₗ[K] U' × N :=
          { toFun := eSplit
            invFun := eSplit.symm
            left_inv := eSplit.left_inv
            right_inv := eSplit.right_inv
            map_add' := eSplit.map_add
            map_smul' := fun c x => by
              change eSplit (algebraMap K A c • x) =
                (algebraMap K A c • (eSplit x).1, algebraMap K A c • (eSplit x).2)
              exact eSplit.map_smul _ _ }
        have hfr_eq : Module.finrank K U = Module.finrank K U' + Module.finrank K N := by
          rw [eK.finrank_eq, Module.finrank_prod]
        have hNpos : 0 < Module.finrank K N := by
          have _ : Nontrivial N := hind.1
          exact Module.finrank_pos
        omega
      obtain ⟨P, _, _, hPproj, hPfin, b, ⟨eU'⟩⟩ := ih U' hdimU' r ι' π' hπι'
      refine ⟨P, inferInstance, inferInstance, hPproj, hPfin, b + 1, ⟨?_⟩⟩
      let eFin : ((Fin b → N) × N) ≃ₗ[A] (Fin (b + 1) → N) :=
        { toFun := fun p => Fin.cons p.2 p.1
          invFun := fun f => (Fin.tail f, f 0)
          left_inv := fun ⟨f, x⟩ =>
            Prod.ext (Fin.tail_cons (α := fun _ => N) x f) (Fin.cons_zero (α := fun _ => N) x f)
          right_inv := fun f => Fin.cons_self_tail f
          map_add' := fun ⟨f₁, x₁⟩ ⟨f₂, x₂⟩ => by
            ext k; refine Fin.cases ?_ ?_ k <;> simp
          map_smul' := fun a ⟨f, x⟩ => by
            ext k; refine Fin.cases ?_ ?_ k <;> simp }
      exact eSplit.trans (((eU'.prodCongr (LinearEquiv.refl A N)).trans
        (LinearEquiv.prodAssoc A P (Fin b → N) N)).trans
        ((LinearEquiv.refl A P).prodCongr eFin))
    · push Not at hunit
      let φ : Module.End A U := ∑ j : Fin r, (πN j).comp (ιN j)
      have hφ_pow : ∀ m : ℕ,
          φ ^ (m + 1) = ∑ f : Fin (m + 1) → Fin r,
            (πN (f 0)).comp
              (((List.ofFn fun t : Fin m =>
                (ιN (f t.castSucc)).comp (πN (f t.succ))).prod).comp
                (ιN (f (Fin.last m)))) := by
        intro m
        induction m with
        | zero =>
          simp only [List.ofFn_zero, List.prod_nil]
          let e1 : Fin r ≃ (Fin 1 → Fin r) :=
            { toFun := fun j _ => j
              invFun := fun f => f 0
              left_inv := fun _ => rfl
              right_inv := fun f => funext fun i => by fin_cases i; rfl }
          refine Fintype.sum_equiv e1 _ _ fun j => ?_
          ext u; rfl
        | succ m ihm =>
          rw [pow_succ', ihm, Finset.mul_sum]
          simp only [φ, Finset.sum_mul]
          rw [Finset.sum_comm]
          let eIdx : Fin r × (Fin (m + 1) → Fin r) ≃ (Fin (m + 2) → Fin r) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun g => (g 0, Fin.tail g)
              left_inv := fun ⟨j, f⟩ =>
                Prod.ext (Fin.cons_zero (α := fun _ => Fin r) j f)
                  (Fin.tail_cons (α := fun _ => Fin r) j f)
              right_inv := fun g => Fin.cons_self_tail g }
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv eIdx _ _ fun ⟨j, f⟩ => ?_
          have hlist : List.ofFn (fun t : Fin (m + 1) =>
              (ιN (Fin.cons (α := fun _ => Fin r) j f t.castSucc)).comp
                (πN (Fin.cons (α := fun _ => Fin r) j f t.succ))) =
            ((ιN j).comp (πN (f 0))) ::
            List.ofFn (fun t : Fin m => (ιN (f t.castSucc)).comp (πN (f t.succ))) := by
            rw [List.ofFn_succ]
            simp [Fin.cons_zero, Fin.cons_succ]
          have hlast : Fin.cons (α := fun _ => Fin r) j f (Fin.last (m + 1)) = f (Fin.last m) := by
            rw [← Fin.succ_last]
            exact Fin.cons_succ (α := fun _ => Fin r) j f (Fin.last m)
          change ((πN j).comp (ιN j)).comp
              ((πN (f 0)).comp
                (((List.ofFn fun t : Fin m =>
                  (ιN (f t.castSucc)).comp (πN (f t.succ))).prod).comp
                  (ιN (f (Fin.last m))))) =
            (πN (Fin.cons (α := fun _ => Fin r) j f 0)).comp
              (((List.ofFn fun t : Fin (m + 1) =>
                (ιN (Fin.cons (α := fun _ => Fin r) j f t.castSucc)).comp
                  (πN (Fin.cons (α := fun _ => Fin r) j f t.succ))).prod).comp
                (ιN (Fin.cons (α := fun _ => Fin r) j f (Fin.last (m + 1)))))
          rw [Fin.cons_zero, hlast, hlist, List.prod_cons]
          ext u; rfl
      have hφ_nil : φ ^ (L + 1) = 0 := by
        rw [hφ_pow L]
        refine Finset.sum_eq_zero fun f _ => ?_
        have hl0 : (List.ofFn fun t : Fin L =>
            (ιN (f t.castSucc)).comp (πN (f t.succ))).prod = 0 := by
          apply hL
          · simp
          · intro x hx
            rw [List.mem_ofFn] at hx
            rcases hx with ⟨t, rfl⟩
            exact hunit _ _
        simp [hl0]
      let ψ : Module.End A U := ∑ j : Fin r, (πA j).comp (ιA j)
      have hψ_eq : ψ = 1 - φ := eq_sub_of_add_eq hdecomp
      obtain ⟨u, hu⟩ := isUnit_one_sub_of_pow_eq_zero hφ_nil
      let uinv : Module.End A U := (u⁻¹ : (Module.End A U)ˣ)
      have huinv_ψ : uinv.comp ψ = LinearMap.id := by
        change uinv * ψ = 1
        rw [hψ_eq, ← hu]; exact u.inv_mul
      let ιFree : U →ₗ[A] (Fin r → A) := LinearMap.pi ιA
      let πFree : (Fin r → A) →ₗ[A] U :=
        uinv.comp (∑ j : Fin r, (πA j).comp (LinearMap.proj j))
      have hret : πFree.comp ιFree = LinearMap.id := by
        have hcomp : (∑ j : Fin r, (πA j).comp (LinearMap.proj j)).comp ιFree = ψ := by
          ext u; simp [ψ, ιFree]
        rw [show πFree.comp ιFree = uinv.comp ((∑ j : Fin r, (πA j).comp (LinearMap.proj j)).comp ιFree) by rfl,
          hcomp, huinv_ψ]
      have hUproj : Module.Projective A U :=
        Module.Projective.of_split ιFree πFree hret
      refine ⟨U, inferInstance, inferInstance, hUproj, inferInstance, 0, ⟨?_⟩⟩
      exact
        { toFun := fun u => (u, Fin.elim0)
          invFun := fun p => p.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨u, f⟩ => Prod.ext rfl (funext fun i => i.elim0)
          map_add' := fun _ _ => Prod.ext rfl (funext fun i => i.elim0)
          map_smul' := fun _ _ => Prod.ext rfl (funext fun i => i.elim0) }

end AddMDecomp

section SelfInjectiveCogenerator

/-- Transport `IsSimpleModule` along a linear equivalence. -/
lemma isSimpleModule_of_equiv {A X Y : Type} [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) (hX : IsSimpleModule A X) :
    IsSimpleModule A Y := by
  have _ : Nontrivial (Submodule A Y) := by
    have _ : Nontrivial X := hX.nontrivial
    have _ : Nontrivial Y := e.injective.nontrivial
    exact ⟨⟨⊥, ⊤, bot_ne_top⟩⟩
  have _ : IsSimpleOrder (Submodule A Y) := ⟨fun T => by
    rcases hX.eq_bot_or_eq_top (T.map e.symm.toLinearMap) with hbot | htop
    · left; rw [eq_bot_iff]; intro y hy
      have : e.symm y ∈ (⊥ : Submodule A X) := hbot ▸ ⟨y, hy, rfl⟩
      exact e.symm.injective (by simpa using this)
    · right; rw [eq_top_iff]; intro y _
      have : e.symm y ∈ T.map e.symm.toLinearMap := htop ▸ Submodule.mem_top
      rcases this with ⟨y', hy', heq⟩
      exact e.symm.injective heq ▸ hy'⟩
  exact ⟨⟩

/-- Quotient equivalence induced by a linear equivalence mapping `L` to `L.map e`. -/
noncomputable def quotMapEquiv {A X Y : Type} [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) (L : Submodule A X) :
    (X ⧸ L) ≃ₗ[A] (Y ⧸ L.map e.toLinearMap) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ L ((Submodule.mkQ (L.map e.toLinearMap)).comp e.toLinearMap) (fun x hx => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨x, hx, rfl⟩))
    ⟨fun z₁ z₂ h => by
      obtain ⟨x₁, rfl⟩ := Submodule.mkQ_surjective L z₁
      obtain ⟨x₂, rfl⟩ := Submodule.mkQ_surjective L z₂
      simp only [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe] at h ⊢
      rw [Submodule.Quotient.eq] at h ⊢
      rcases h with ⟨x, hx, heq⟩
      have hsub : e (x₁ - x₂) = e x := by rw [map_sub]; exact heq.symm
      exact e.injective hsub ▸ hx,
     fun w => by
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (L.map e.toLinearMap) w
      refine ⟨Submodule.mkQ L (e.symm y), ?_⟩
      simp⟩

/-- Every finite-dim `A`-module decomposes into a finite direct sum of indecomposable submodules. -/
lemma exists_indecomp_submodules (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A] :
    ∀ (d : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      (letI : Module K M := kMod K A M; Module.finrank K M ≤ d) →
      ∃ (m : ℕ) (P : Fin m → Submodule A M),
        (∀ i, Module.Finite A (P i) ∧ IsIndecomposable A (P i)) ∧
        Nonempty (M ≃ₗ[A] (∀ i : Fin m, P i)) := by
  intro d
  induction d with
  | zero =>
    intro M _ _ _ hd
    let _ : Module K M := kMod K A M
    have _ : Module.Finite K M := finite_kMod K A M
    have hfr0 : Module.finrank K M = 0 := Nat.eq_zero_of_le_zero hd
    have _ : Subsingleton M := by
      have htop : (⊤ : Submodule K M) = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using hfr0)
      exact ⟨fun x y => by
        have hx : x = 0 := (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
        have hy : y = 0 := (Submodule.mem_bot K).mp (htop ▸ Submodule.mem_top)
        rw [hx, hy]⟩
    refine ⟨0, Fin.elim0, fun i => i.elim0, ⟨?_⟩⟩
    exact
      { toFun := fun _ i => i.elim0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun f => funext fun i => i.elim0
        map_add' := fun _ _ => funext fun i => i.elim0
        map_smul' := fun _ _ => funext fun i => i.elim0 }
  | succ d ih =>
    intro M _ _ _ hd
    by_cases hnt : Nontrivial M
    · by_cases hind : IsIndecomposable A M
      · refine ⟨1, fun _ => (⊤ : Submodule A M), fun _ => ?_, ⟨?_⟩⟩
        · have eTop : (⊤ : Submodule A M) ≃ₗ[A] M := Submodule.topEquiv
          refine ⟨Module.Finite.equiv eTop.symm, ?_, ?_⟩
          · exact eTop.symm.injective.nontrivial
          · intro P Q hPQ
            have hPQ' : IsCompl (P.map eTop.toLinearMap) (Q.map eTop.toLinearMap) := by
              rw [isCompl_iff] at hPQ ⊢
              constructor
              · rw [disjoint_iff, eq_bot_iff]
                rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, heq⟩⟩
                have hxx : x₁ = x₂ := eTop.injective heq.symm
                subst hxx
                have : x₁ ∈ P ⊓ Q := ⟨hx₁, hx₂⟩
                rw [hPQ.1.eq_bot, Submodule.mem_bot] at this
                simp [this]
              · rw [codisjoint_iff, eq_top_iff]
                intro y _
                have hx : eTop.symm y ∈ P ⊔ Q := hPQ.2.eq_top ▸ Submodule.mem_top
                rw [Submodule.mem_sup] at hx
                rcases hx with ⟨a, ha, b, hb, hab⟩
                rw [Submodule.mem_sup]
                refine ⟨eTop a, ⟨a, ha, rfl⟩, eTop b, ⟨b, hb, rfl⟩, ?_⟩
                rw [← map_add, hab, eTop.apply_symm_apply]
            rcases hind.2 _ _ hPQ' with hP | hQ
            · left; rw [eq_bot_iff]; intro x hx
              have : eTop x ∈ (⊥ : Submodule A M) := hP ▸ ⟨x, hx, rfl⟩
              exact eTop.injective (by simpa using this)
            · right; rw [eq_bot_iff]; intro x hx
              have : eTop x ∈ (⊥ : Submodule A M) := hQ ▸ ⟨x, hx, rfl⟩
              exact eTop.injective (by simpa using this)
        · exact
            { toFun := fun x _ => ⟨x, trivial⟩
              invFun := fun f => (f 0).1
              left_inv := fun _ => rfl
              right_inv := fun f => funext fun i => by fin_cases i; rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
      · have hex : ∃ P Q : Submodule A M, IsCompl P Q ∧ P ≠ ⊥ ∧ Q ≠ ⊥ := by
          by_contra h
          push Not at h
          apply hind
          refine ⟨hnt, fun P Q hPQ => ?_⟩
          by_cases hP : P = ⊥
          · exact Or.inl hP
          · exact Or.inr (h P Q hPQ hP)
        obtain ⟨P, Q, hPQ, hPne, hQne⟩ := hex
        let eSplit : M ≃ₗ[A] P × Q := (Submodule.prodEquivOfIsCompl P Q hPQ).symm
        have _ : Module.Finite A P :=
          Module.Finite.of_surjective ((LinearMap.fst A P Q).comp eSplit.toLinearMap)
            ((LinearMap.fst_surjective (R := A) (M := P) (M₂ := Q)).comp eSplit.surjective)
        have _ : Module.Finite A Q :=
          Module.Finite.of_surjective ((LinearMap.snd A P Q).comp eSplit.toLinearMap)
            ((LinearMap.snd_surjective (R := A) (M := P) (M₂ := Q)).comp eSplit.surjective)
        have hdimPQ : (letI : Module K P := kMod K A P; Module.finrank K P ≤ d) ∧
            (letI : Module K Q := kMod K A Q; Module.finrank K Q ≤ d) := by
          let _ : Module K M := kMod K A M
          let _ : Module K P := kMod K A P
          let _ : Module K Q := kMod K A Q
          have _ : Module.Finite K M := finite_kMod K A M
          have _ : Module.Finite K P := finite_kMod K A P
          have _ : Module.Finite K Q := finite_kMod K A Q
          let eK : M ≃ₗ[K] P × Q :=
            { toFun := eSplit, invFun := eSplit.symm, left_inv := eSplit.left_inv,
              right_inv := eSplit.right_inv, map_add' := eSplit.map_add,
              map_smul' := fun c x => eSplit.map_smul (algebraMap K A c) x }
          have hfr : Module.finrank K M = Module.finrank K P + Module.finrank K Q := by
            rw [eK.finrank_eq, Module.finrank_prod]
          have hPpos : 0 < Module.finrank K P := by
            have _ : Nontrivial P := by
              obtain ⟨x, hxP, hx0⟩ : ∃ x ∈ P, x ≠ 0 := by
                by_contra h0; push Not at h0
                exact hPne (eq_bot_iff.mpr fun x hx => h0 x hx)
              exact ⟨⟨⟨x, hxP⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
            exact Module.finrank_pos
          have hQpos : 0 < Module.finrank K Q := by
            have _ : Nontrivial Q := by
              obtain ⟨x, hxQ, hx0⟩ : ∃ x ∈ Q, x ≠ 0 := by
                by_contra h0; push Not at h0
                exact hQne (eq_bot_iff.mpr fun x hx => h0 x hx)
              exact ⟨⟨⟨x, hxQ⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩⟩
            exact Module.finrank_pos
          omega
        obtain ⟨m₁, P₁, hP₁, ⟨e₁⟩⟩ := ih P hdimPQ.1
        obtain ⟨m₂, P₂, hP₂, ⟨e₂⟩⟩ := ih Q hdimPQ.2
        -- Transport submodules of P and Q to submodules of M via subtype!
        let P₁M : Fin m₁ → Submodule A M := fun a => (P₁ a).map P.subtype
        let P₂M : Fin m₂ → Submodule A M := fun b => (P₂ b).map Q.subtype
        let eP₁ : ∀ a, P₁ a ≃ₗ[A] P₁M a := fun a =>
          (LinearEquiv.ofInjective (P.subtype.comp (P₁ a).subtype)
            (Subtype.val_injective.comp Subtype.val_injective)).trans
            (LinearEquiv.ofEq _ _ (by ext y; simp [P₁M, Submodule.mem_map]))
        let eP₂ : ∀ b, P₂ b ≃ₗ[A] P₂M b := fun b =>
          (LinearEquiv.ofInjective (Q.subtype.comp (P₂ b).subtype)
            (Subtype.val_injective.comp Subtype.val_injective)).trans
            (LinearEquiv.ofEq _ _ (by ext y; simp [P₂M, Submodule.mem_map]))
        let Pcomb : Fin (m₁ + m₂) → Submodule A M := fun i =>
          if h : i.1 < m₁ then P₁M ⟨i.1, h⟩ else P₂M ⟨i.1 - m₁, by omega⟩
        have hind_equiv : ∀ {X Y : Type} [AddCommGroup X] [Module A X]
            [AddCommGroup Y] [Module A Y], (X ≃ₗ[A] Y) → IsIndecomposable A X → IsIndecomposable A Y := by
          intro X Y _ _ _ _ e hX
          have _ : Nontrivial X := hX.1
          refine ⟨e.injective.nontrivial, fun U V hUV => ?_⟩
          have hUV' : IsCompl (U.map e.symm.toLinearMap) (V.map e.symm.toLinearMap) := by
            rw [isCompl_iff] at hUV ⊢
            constructor
            · rw [disjoint_iff, eq_bot_iff]
              rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, heq⟩⟩
              have hyy : y₁ = y₂ := e.symm.injective heq.symm
              subst hyy
              have : y₁ ∈ U ⊓ V := ⟨hy₁, hy₂⟩
              rw [hUV.1.eq_bot, Submodule.mem_bot] at this
              simp [this]
            · rw [codisjoint_iff, eq_top_iff]
              intro x _
              have hy : e x ∈ U ⊔ V := hUV.2.eq_top ▸ Submodule.mem_top
              rw [Submodule.mem_sup] at hy
              rcases hy with ⟨a, ha, b, hb, hab⟩
              rw [Submodule.mem_sup]
              refine ⟨e.symm a, ⟨a, ha, rfl⟩, e.symm b, ⟨b, hb, rfl⟩, ?_⟩
              rw [← map_add, hab, e.symm_apply_apply]
          rcases hX.2 _ _ hUV' with hU | hV
          · left; rw [eq_bot_iff]; intro y hy
            have : e.symm y ∈ (⊥ : Submodule A X) := hU ▸ ⟨y, hy, rfl⟩
            exact e.symm.injective (by simpa using this)
          · right; rw [eq_bot_iff]; intro y hy
            have : e.symm y ∈ (⊥ : Submodule A X) := hV ▸ ⟨y, hy, rfl⟩
            exact e.symm.injective (by simpa using this)
        refine ⟨m₁ + m₂, Pcomb, ?_, ⟨?_⟩⟩
        · intro i
          by_cases hi : i.1 < m₁
          · let eqi : P₁M ⟨i.1, hi⟩ = Pcomb i := by simp [Pcomb, hi]
            let ei : P₁ ⟨i.1, hi⟩ ≃ₗ[A] Pcomb i :=
              (eP₁ ⟨i.1, hi⟩).trans (LinearEquiv.ofEq _ _ eqi)
            have _ := (hP₁ ⟨i.1, hi⟩).1
            exact ⟨Module.Finite.equiv ei, hind_equiv ei (hP₁ ⟨i.1, hi⟩).2⟩
          · let eqi : P₂M ⟨i.1 - m₁, by omega⟩ = Pcomb i := by simp [Pcomb, hi]
            let ei : P₂ ⟨i.1 - m₁, by omega⟩ ≃ₗ[A] Pcomb i :=
              (eP₂ ⟨i.1 - m₁, by omega⟩).trans (LinearEquiv.ofEq _ _ eqi)
            have _ := (hP₂ ⟨i.1 - m₁, by omega⟩).1
            exact ⟨Module.Finite.equiv ei, hind_equiv ei (hP₂ ⟨i.1 - m₁, by omega⟩).2⟩
        · let eApp : ((∀ a, P₁M a) × (∀ b, P₂M b)) ≃ₗ[A] (∀ i : Fin (m₁ + m₂), Pcomb i) :=
            { toFun := fun p i =>
                if hi : i.1 < m₁ then
                  ⟨(p.1 ⟨i.1, hi⟩).1, by simp only [Pcomb, dif_pos hi]; exact (p.1 ⟨i.1, hi⟩).2⟩
                else
                  ⟨(p.2 ⟨i.1 - m₁, by omega⟩).1, by
                    simp only [Pcomb, dif_neg hi]; exact (p.2 ⟨i.1 - m₁, by omega⟩).2⟩
              invFun := fun f =>
                (fun a => ⟨(f ⟨a.1, by omega⟩).1, by
                    have h := (f ⟨a.1, by omega⟩).2
                    simpa [Pcomb, a.2] using h⟩,
                 fun b => ⟨(f ⟨m₁ + b.1, by omega⟩).1, by
                    have h := (f ⟨m₁ + b.1, by omega⟩).2
                    have hnot : ¬ (m₁ + b.1 < m₁) := by omega
                    simpa [Pcomb, hnot] using h⟩)
              left_inv := fun ⟨f₁, f₂⟩ => Prod.ext
                (funext fun a => Subtype.ext (by simp [a.2]))
                (funext fun b => Subtype.ext (by
                  have hnot : ¬ (m₁ + b.1 < m₁) := by omega
                  simp only [dif_neg hnot]
                  exact congrArg (fun k => (f₂ k).1) (Fin.ext (Nat.add_sub_cancel_left m₁ b.1))))
              right_inv := fun f => funext fun i => Subtype.ext (by
                by_cases hi : i.1 < m₁
                · simp [hi]
                · simp only [dif_neg hi]
                  have heq : (⟨m₁ + (i.1 - m₁), by omega⟩ : Fin (m₁ + m₂)) = i :=
                    Fin.ext (show m₁ + (i.1 - m₁) = i.1 by omega)
                  rw [heq])
              map_add' := fun p₁ p₂ => funext fun i => Subtype.ext (by
                by_cases hi : i.1 < m₁ <;> simp [hi])
              map_smul' := fun c p => funext fun i => Subtype.ext (by
                by_cases hi : i.1 < m₁ <;> simp [hi]) }
          let e₁' : P ≃ₗ[A] (∀ a, P₁M a) := e₁.trans (LinearEquiv.piCongrRight eP₁)
          let e₂' : Q ≃ₗ[A] (∀ b, P₂M b) := e₂.trans (LinearEquiv.piCongrRight eP₂)
          exact eSplit.trans ((e₁'.prodCongr e₂').trans eApp)
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨0, Fin.elim0, fun i => i.elim0, ⟨?_⟩⟩
      exact
        { toFun := fun _ i => i.elim0
          invFun := fun _ => 0
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun f => funext fun i => i.elim0
          map_add' := fun _ _ => funext fun i => i.elim0
          map_smul' := fun _ _ => funext fun i => i.elim0 }

/-- Every nonzero f.g. `A`-module has a simple `A`-submodule. -/
lemma exists_simple_submodule (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M] :
    ∃ S : Submodule A M, IsSimpleModule A S := by
  classical
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := isScalarTower_kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  let P : ℕ → Prop := fun d => ∃ S : Submodule A M, S ≠ ⊥ ∧ Module.finrank K (S.restrictScalars K) = d
  have hex : ∃ d, P d := ⟨Module.finrank K (⊤ : Submodule K M), ⊤, top_ne_bot, rfl⟩
  let d0 := Nat.find hex
  obtain ⟨S, hSne, hSd⟩ := Nat.find_spec hex
  refine ⟨S, ?_⟩
  have _ : Nontrivial (Submodule A S) := by
    refine ⟨⟨⊥, ⊤, fun hbot => hSne ?_⟩⟩
    rw [eq_bot_iff]
    intro x hx
    have h0 : (⟨x, hx⟩ : S) = 0 := by
      have : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule A S) := hbot.symm ▸ Submodule.mem_top
      simpa using this
    exact congrArg Subtype.val h0
  have _ : IsSimpleOrder (Submodule A S) := ⟨fun T => by
    by_cases hT : T = ⊤
    · exact Or.inr hT
    · left
      rw [eq_bot_iff]
      intro x hx
      by_cases hT0 : T = ⊥
      · rw [hT0] at hx; exact hx
      · let T' : Submodule A M := T.map S.subtype
        have hT'ne : T' ≠ ⊥ := by
          intro h0; apply hT0; rw [eq_bot_iff]
          intro y hy
          have : (y : M) ∈ T' := ⟨y, hy, rfl⟩
          rw [h0, Submodule.mem_bot] at this
          exact Subtype.ext this
        have hT'lt : T'.restrictScalars K < S.restrictScalars K := by
          refine lt_of_le_of_ne (fun y hy => ?_) (fun heq => hT ?_)
          · rcases hy with ⟨z, _, rfl⟩; exact z.2
          · rw [eq_top_iff]; intro z _
            have hz : (z : M) ∈ T' := by
              have := SetLike.ext_iff.mp heq z.1
              exact this.mpr z.2
            rcases hz with ⟨w, hw, hzw⟩
            exact Subtype.ext hzw ▸ hw
        have hfl : Module.finrank K (T'.restrictScalars K) < d0 := by
          change Module.finrank K (T'.restrictScalars K) < Nat.find hex
          rw [← hSd]; exact Submodule.finrank_lt_finrank_of_lt hT'lt
        exact absurd ⟨T', hT'ne, rfl⟩ (Nat.find_min hex hfl)⟩
  exact ⟨⟩

/-- Every nonzero f.g. `A`-module has a simple quotient `M ⧸ L`. -/
lemma exists_simple_quotient (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M] :
    ∃ L : Submodule A M, IsSimpleModule A (M ⧸ L) := by
  classical
  let _ : Module K M := kMod K A M
  have _ : IsScalarTower K A M := isScalarTower_kMod K A M
  have _ : Module.Finite K M := finite_kMod K A M
  let P : ℕ → Prop := fun d => ∃ L : Submodule A M, L ≠ ⊤ ∧
    Module.finrank K M - Module.finrank K (L.restrictScalars K) = d
  have hex : ∃ d, P d := ⟨Module.finrank K M - Module.finrank K ((⊥ : Submodule A M).restrictScalars K),
    ⊥, bot_ne_top, rfl⟩
  let d0 := Nat.find hex
  obtain ⟨L, hLne, hLd⟩ := Nat.find_spec hex
  refine ⟨L, ?_⟩
  have hLco : IsCoatom L := by
    refine ⟨hLne, fun T hLT => ?_⟩
    by_contra hTtop
    have hlt_sub : L.restrictScalars K < T.restrictScalars K := hLT
    have hfl := Submodule.finrank_lt_finrank_of_lt hlt_sub
    have hle := Submodule.finrank_le (T.restrictScalars K)
    have hsmall : Module.finrank K M - Module.finrank K (T.restrictScalars K) < d0 := by omega
    exact Nat.find_min hex hsmall ⟨T, hTtop, rfl⟩
  exact isSimpleModule_iff_isCoatom.mpr hLco

/-- Over a finite-dim self-injective `K`-algebra `A`, every nonzero f.g. `A`-module admits
a nonzero `A`-linear map into `A` (`A` is an injective cogenerator). -/
lemma exists_nonzero_hom_to_ring (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    {Z : Type} [AddCommGroup Z] [Module A Z] [Module.Finite A Z] [Nontrivial Z] :
    ∃ φ : Z →ₗ[A] A, φ ≠ 0 := by
  classical
  obtain ⟨m, P, hP, ⟨eA⟩⟩ :=
    exists_indecomp_submodules K A (letI : Module K A := kMod K A A; Module.finrank K A) A le_rfl
  have hPproj : ∀ i, Module.Projective A (P i) := fun i => by
    let ι : P i →ₗ[A] A := eA.symm.toLinearMap.comp (LinearMap.single A (fun j => ↥(P j)) i)
    let π : A →ₗ[A] P i := (LinearMap.proj i).comp eA.toLinearMap
    refine Module.Projective.of_split ι π ?_
    ext x; simp [ι, π]
  have hPinj : ∀ i, Module.Injective A (P i) := fun i => by
    let ι : P i →ₗ[A] A := eA.symm.toLinearMap.comp (LinearMap.single A (fun j => ↥(P j)) i)
    let π : A →ₗ[A] P i := (LinearMap.proj i).comp eA.toLinearMap
    have hret : π.comp ι = LinearMap.id := by ext x; simp [ι, π]
    refine ⟨fun {X Y} _ _ _ _ f hf g => ?_⟩
    obtain ⟨h, hh⟩ := Module.Injective.out (R := A) (Q := A) f hf (ι.comp g)
    refine ⟨π.comp h, fun x => ?_⟩
    simp only [LinearMap.comp_apply, hh x]
    exact LinearMap.congr_fun hret (g x)
  have hS : ∀ i, ∃ S : Submodule A (P i), IsSimpleModule A S := fun i => by
    have _ := (hP i).1; have _ := (hP i).2.1
    exact exists_simple_submodule K A
  have hT : ∀ i, ∃ L : Submodule A (P i), IsSimpleModule A (P i ⧸ L) := fun i => by
    have _ := (hP i).1; have _ := (hP i).2.1
    exact exists_simple_quotient K A
  choose S hSsimple using hS
  choose L hTsimple using hT
  have hS_inj : ∀ i j, Nonempty (S i ≃ₗ[A] S j) → Nonempty (P i ≃ₗ[A] P j) := by
    intro i j ⟨eS⟩
    have _ := (hP i).1; have _ := (hP j).1
    have _ := hPinj i; have _ := hPinj j
    obtain ⟨α, hα⟩ := Module.Injective.out (R := A) (Q := P j) (S i).subtype Subtype.val_injective
      ((S j).subtype.comp eS.toLinearMap)
    obtain ⟨β, hβ⟩ := Module.Injective.out (R := A) (Q := P i) (S j).subtype Subtype.val_injective
      ((S i).subtype.comp eS.symm.toLinearMap)
    have hba_fix : ∀ x : S i, (β.comp α) x = x := fun x => by
      have h1 : α x = (eS x : P j) := hα x
      have h2 : β (eS x : P j) = (eS.symm (eS x) : P i) := hβ (eS x)
      simp [LinearMap.comp_apply, h1, h2]
    have hba_pow : ∀ k (x : S i), ((β.comp α) ^ k) x = x := by
      intro k x; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; exact hba_fix x
    have hba_unit : IsUnit (β.comp α) := by
      rcases unit_or_nilpotent_of_isIndecomposable K A (hP i).2 (β.comp α) with hu | ⟨k, hk⟩
      · exact hu
      · have _ : Nontrivial (S i) := (hSsimple i).nontrivial
        obtain ⟨x, hx0⟩ := exists_ne (0 : S i)
        have h1 := hba_pow k x
        rw [hk, LinearMap.zero_apply] at h1
        exact absurd (Subtype.ext h1.symm) hx0
    have hab_fix : ∀ y : S j, (α.comp β) y = y := fun y => by
      have h1 : β y = (eS.symm y : P i) := hβ y
      have h2 : α (eS.symm y : P i) = (eS (eS.symm y) : P j) := hα (eS.symm y)
      simp [LinearMap.comp_apply, h1, h2]
    have hab_pow : ∀ k (y : S j), ((α.comp β) ^ k) y = y := by
      intro k y; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; exact hab_fix y
    have hab_unit : IsUnit (α.comp β) := by
      rcases unit_or_nilpotent_of_isIndecomposable K A (hP j).2 (α.comp β) with hu | ⟨k, hk⟩
      · exact hu
      · have _ : Nontrivial (S j) := (hSsimple j).nontrivial
        obtain ⟨y, hy0⟩ := exists_ne (0 : S j)
        have h1 := hab_pow k y
        rw [hk, LinearMap.zero_apply] at h1
        exact absurd (Subtype.ext h1.symm) hy0
    obtain ⟨u1, hu1⟩ := hba_unit
    obtain ⟨u2, hu2⟩ := hab_unit
    have hα_inj : Function.Injective α := fun x y hxy => by
      have h1 : (β.comp α) x = (β.comp α) y := by simp [LinearMap.comp_apply, hxy]
      have h2 : (u1 : Module.End A (P i)) x = (u1 : Module.End A (P i)) y := by rwa [hu1]
      have h3 := congrArg (fun z => ((u1⁻¹ : (Module.End A (P i))ˣ) : Module.End A (P i)) z) h2
      simpa [← Module.End.mul_apply] using h3
    have hα_surj : Function.Surjective α := fun y => by
      refine ⟨β (((u2⁻¹ : (Module.End A (P j))ˣ) : Module.End A (P j)) y), ?_⟩
      change (α.comp β) (((u2⁻¹ : (Module.End A (P j))ˣ) : Module.End A (P j)) y) = y
      rw [← hu2, ← Module.End.mul_apply]
      change ((u2 : Module.End A (P j)) * (u2⁻¹ : (Module.End A (P j))ˣ)) y = y
      simp
    exact ⟨LinearEquiv.ofBijective α ⟨hα_inj, hα_surj⟩⟩
  have hT_uniq : ∀ i (M' : Submodule A (P i)), IsSimpleModule A (P i ⧸ M') → M' = L i := by
    intro i M' hM'
    have _ := (hP i).1; have _ := hPproj i
    have hM'co : IsCoatom M' := isSimpleModule_iff_isCoatom.mp hM'
    have hLico : IsCoatom (L i) := isSimpleModule_iff_isCoatom.mp (hTsimple i)
    by_contra hne
    have hsup : M' ⊔ L i = ⊤ := by
      have hgt : L i < M' ⊔ L i := lt_of_le_of_ne le_sup_right fun h => by
        have hle : M' ≤ L i := le_sup_left.trans (le_of_eq h.symm)
        have hlt : M' < L i := lt_of_le_of_ne hle hne
        exact hLico.1 (hM'co.2 (L i) hlt)
      exact hLico.2 _ hgt
    let q : L i →ₗ[A] (P i ⧸ M') := (Submodule.mkQ M').comp (L i).subtype
    have hqsurj : Function.Surjective q := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective M' z
      have hx : x ∈ M' ⊔ L i := hsup ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, b, hb, rfl⟩
      refine ⟨⟨b, hb⟩, ?_⟩
      change Submodule.mkQ M' b = Submodule.mkQ M' (a + b)
      rw [map_add]
      simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero M').mpr ha, zero_add]
    obtain ⟨g, hg⟩ := Module.projective_lifting_property q (Submodule.mkQ M') hqsurj
    let f : Module.End A (P i) := (L i).subtype.comp g
    have hf_nonunit : ¬ IsUnit f := by
      intro hu
      have hsurj : Function.Surjective f := fun y => by
        rcases hu with ⟨u, hu⟩
        refine ⟨((u⁻¹ : (Module.End A (P i))ˣ) : Module.End A (P i)) y, ?_⟩
        rw [← hu, ← Module.End.mul_apply]; simp
      apply hLico.1
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      exact (g x).2
    have h1f_nonunit : ¬ IsUnit ((1 : Module.End A (P i)) - f) := by
      intro hu
      have hsurj : Function.Surjective ((1 : Module.End A (P i)) - f) := fun y => by
        rcases hu with ⟨u, hu⟩
        refine ⟨((u⁻¹ : (Module.End A (P i))ˣ) : Module.End A (P i)) y, ?_⟩
        rw [← hu, ← Module.End.mul_apply]; simp
      apply hM'co.1
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      have hmk : Submodule.mkQ M' (((1 : Module.End A (P i)) - f) x) = 0 := by
        rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
        have hgx : Submodule.mkQ M' (f x) = Submodule.mkQ M' x := LinearMap.congr_fun hg x
        rw [hgx, sub_self]
      rw [Submodule.mkQ_apply] at hmk
      exact (Submodule.Quotient.mk_eq_zero M').mp hmk
    have hsum := nonunit_add_nonunit K A (hP i).2 hf_nonunit h1f_nonunit
    rw [add_sub_cancel] at hsum
    exact hsum isUnit_one
  have hT_inj : ∀ i j, Nonempty ((P i ⧸ L i) ≃ₗ[A] (P j ⧸ L j)) → Nonempty (P i ≃ₗ[A] P j) := by
    intro i j ⟨eT⟩
    have _ := (hP i).1; have _ := (hP j).1
    have _ := hPproj i; have _ := hPproj j
    obtain ⟨α, hα⟩ := Module.projective_lifting_property (Submodule.mkQ (L j))
      (eT.toLinearMap.comp (Submodule.mkQ (L i))) (Submodule.mkQ_surjective (L j))
    obtain ⟨β, hβ⟩ := Module.projective_lifting_property (Submodule.mkQ (L i))
      (eT.symm.toLinearMap.comp (Submodule.mkQ (L j))) (Submodule.mkQ_surjective (L i))
    have hba_mod : (Submodule.mkQ (L i)).comp (β.comp α) = Submodule.mkQ (L i) := by
      rw [← LinearMap.comp_assoc, hβ, LinearMap.comp_assoc, hα, ← LinearMap.comp_assoc]
      ext x; simp
    have hba_pow : ∀ k, (Submodule.mkQ (L i)).comp ((β.comp α) ^ k) = Submodule.mkQ (L i) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hba_mod, ih]
    have hba_unit : IsUnit (β.comp α) := by
      rcases unit_or_nilpotent_of_isIndecomposable K A (hP i).2 (β.comp α) with hu | ⟨k, hk⟩
      · exact hu
      · have h1 := hba_pow k
        rw [hk, LinearMap.comp_zero] at h1
        have _ : Nontrivial (P i ⧸ L i) := (hTsimple i).nontrivial
        obtain ⟨z, hz0⟩ := exists_ne (0 : P i ⧸ L i)
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (L i) z
        exact absurd (LinearMap.congr_fun h1 x).symm hz0
    have hab_mod : (Submodule.mkQ (L j)).comp (α.comp β) = Submodule.mkQ (L j) := by
      rw [← LinearMap.comp_assoc, hα, LinearMap.comp_assoc, hβ, ← LinearMap.comp_assoc]
      ext x; simp
    have hab_pow : ∀ k, (Submodule.mkQ (L j)).comp ((α.comp β) ^ k) = Submodule.mkQ (L j) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hab_mod, ih]
    have hab_unit : IsUnit (α.comp β) := by
      rcases unit_or_nilpotent_of_isIndecomposable K A (hP j).2 (α.comp β) with hu | ⟨k, hk⟩
      · exact hu
      · have h1 := hab_pow k
        rw [hk, LinearMap.comp_zero] at h1
        have _ : Nontrivial (P j ⧸ L j) := (hTsimple j).nontrivial
        obtain ⟨z, hz0⟩ := exists_ne (0 : P j ⧸ L j)
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (L j) z
        exact absurd (LinearMap.congr_fun h1 x).symm hz0
    obtain ⟨u1, hu1⟩ := hba_unit
    obtain ⟨u2, hu2⟩ := hab_unit
    have hα_inj : Function.Injective α := fun x y hxy => by
      have h1 : (β.comp α) x = (β.comp α) y := by simp [LinearMap.comp_apply, hxy]
      have h2 : (u1 : Module.End A (P i)) x = (u1 : Module.End A (P i)) y := by rwa [hu1]
      have h3 := congrArg (fun z => ((u1⁻¹ : (Module.End A (P i))ˣ) : Module.End A (P i)) z) h2
      simpa [← Module.End.mul_apply] using h3
    have hα_surj : Function.Surjective α := fun y => by
      refine ⟨β (((u2⁻¹ : (Module.End A (P j))ˣ) : Module.End A (P j)) y), ?_⟩
      change (α.comp β) (((u2⁻¹ : (Module.End A (P j))ˣ) : Module.End A (P j)) y) = y
      rw [← hu2, ← Module.End.mul_apply]
      change ((u2 : Module.End A (P j)) * (u2⁻¹ : (Module.End A (P j))ˣ)) y = y
      simp
    exact ⟨LinearEquiv.ofBijective α ⟨hα_inj, hα_surj⟩⟩
  have hcover : ∀ (V : Type) [AddCommGroup V] [Module A V], IsSimpleModule A V →
      ∃ i : Fin m, Nonempty (V ≃ₗ[A] (P i ⧸ L i)) := by
    intro V _ _ hV
    have _ : Nontrivial V := hV.nontrivial
    obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
    let ev : A →ₗ[A] V := LinearMap.toSpanSingleton A V v0
    have hev_ne : ev ≠ 0 := fun h => hv0 (by simpa [ev] using LinearMap.congr_fun h 1)
    have hex_i : ∃ i : Fin m,
        ev.comp (eA.symm.toLinearMap.comp (LinearMap.single A (fun j => ↥(P j)) i)) ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hev_ne
      apply LinearMap.ext; intro a
      have ha : a = ∑ i : Fin m, eA.symm (LinearMap.single A (fun j => ↥(P j)) i (eA a i)) := by
        rw [← map_sum]
        have hsum : ∑ i : Fin m, LinearMap.single A (fun j => ↥(P j)) i (eA a i) = eA a := by
          ext j; simp [Finset.sum_apply, LinearMap.single_apply]
        rw [hsum, eA.symm_apply_apply]
      rw [ha, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact LinearMap.congr_fun (h0 i) (eA a i)
    obtain ⟨i, hfi⟩ := hex_i
    let fi : P i →ₗ[A] V :=
      ev.comp (eA.symm.toLinearMap.comp (LinearMap.single A (fun j => ↥(P j)) i))
    have hsurj : Function.Surjective fi := by
      rcases hV.eq_bot_or_eq_top (LinearMap.range fi) with hbot | htop
      · exfalso; apply hfi; ext x
        have : fi x ∈ (⊥ : Submodule A V) := hbot ▸ ⟨x, rfl⟩
        exact (Submodule.mem_bot A).mp this
      · intro v; have : v ∈ LinearMap.range fi := htop ▸ Submodule.mem_top; exact this
    let eQ : (P i ⧸ LinearMap.ker fi) ≃ₗ[A] V := fi.quotKerEquivOfSurjective hsurj
    have hsimQ : IsSimpleModule A (P i ⧸ LinearMap.ker fi) :=
      isSimpleModule_of_equiv eQ.symm hV
    have hkerEq : LinearMap.ker fi = L i := hT_uniq i (LinearMap.ker fi) hsimQ
    exact ⟨i, ⟨eQ.symm.trans (Submodule.quotEquivOfEq _ _ hkerEq)⟩⟩
  let isoRel : Fin m → Fin m → Prop := fun i j => Nonempty (P i ≃ₗ[A] P j)
  have hiso_equiv : Equivalence isoRel :=
    ⟨fun i => ⟨LinearEquiv.refl A (P i)⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩
  let _ : Setoid (Fin m) := ⟨isoRel, hiso_equiv⟩
  let QCls := Quotient (inferInstance : Setoid (Fin m))
  have _ : Finite QCls := Quotient.finite _
  have hmatch : ∀ i : Fin m, ∃ j : Fin m, Nonempty (S i ≃ₗ[A] (P j ⧸ L j)) := fun i =>
    hcover (S i) (hSsimple i)
  choose idx hidx using hmatch
  have hf_wd : ∀ i₁ i₂ : Fin m, isoRel i₁ i₂ → Quotient.mk' (idx i₁) = Quotient.mk' (idx i₂) := by
    intro i₁ i₂ ⟨eP⟩
    let S' : Submodule A (P i₂) := (S i₁).map eP.toLinearMap
    have hS'simple : IsSimpleModule A S' := by
      have e1 : S i₁ ≃ₗ[A] S' := (LinearEquiv.ofInjective (eP.toLinearMap.comp (S i₁).subtype)
        (eP.injective.comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (by
          ext y; constructor
          · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
      exact isSimpleModule_of_equiv e1 (hSsimple i₁)
    have hS'eq : S' = S i₂ := by
      by_contra hne
      have hdisj : S' ⊓ S i₂ = ⊥ := by
        let sub : Submodule A S' := (S i₂).comap S'.subtype
        rcases hS'simple.eq_bot_or_eq_top sub with hbot | htop
        · rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
          have : (⟨x, hx1⟩ : S') ∈ (⊥ : Submodule A S') := hbot ▸ hx2
          exact congrArg Subtype.val ((Submodule.mem_bot A).mp this)
        · exfalso
          have hle : S' ≤ S i₂ := fun x hx => by
            have : (⟨x, hx⟩ : S') ∈ sub := htop ▸ Submodule.mem_top
            exact this
          let sub2 : Submodule A (S i₂) := S'.comap (S i₂).subtype
          rcases (hSsimple i₂).eq_bot_or_eq_top sub2 with hbot2 | htop2
          · have _ : Nontrivial S' := hS'simple.nontrivial
            obtain ⟨x, hx0⟩ := exists_ne (0 : S')
            have : (⟨x.1, hle x.2⟩ : S i₂) ∈ (⊥ : Submodule A (S i₂)) := hbot2 ▸ x.2
            have h0 : (⟨x.1, hle x.2⟩ : S i₂) = 0 := (Submodule.mem_bot A).mp this
            exact hx0 (Subtype.ext (congrArg (Subtype.val : S i₂ → P i₂) h0))
          · apply hne; apply le_antisymm hle
            intro x hx
            have : (⟨x, hx⟩ : S i₂) ∈ sub2 := htop2 ▸ Submodule.mem_top
            exact this
      let eSum : (S' × S i₂) ≃ₗ[A] ↥(S' ⊔ S i₂) :=
        { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          invFun := fun z =>
            let h := Submodule.mem_sup.mp z.2
            (⟨h.choose, h.choose_spec.1⟩, ⟨h.choose_spec.2.choose, h.choose_spec.2.choose_spec.1⟩)
          left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
            set z : ↥(S' ⊔ S i₂) := ⟨a + b, Submodule.add_mem_sup ha hb⟩
            set h := Submodule.mem_sup.mp z.2
            set a' := h.choose
            set b' := h.choose_spec.2.choose
            have ha' : a' ∈ S' := h.choose_spec.1
            have hb' : b' ∈ S i₂ := h.choose_spec.2.choose_spec.1
            have heq : a' + b' = a + b := h.choose_spec.2.choose_spec.2
            have hdiff : a' - a ∈ S' ⊓ S i₂ := ⟨Submodule.sub_mem _ ha' ha, by
              have : a' - a = b - b' := by rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
              rw [this]; exact Submodule.sub_mem _ hb hb'⟩
            rw [hdisj, Submodule.mem_bot] at hdiff
            have hae : a' = a := sub_eq_zero.mp hdiff
            have hbe : b' = b := by rw [hae] at heq; exact add_left_cancel heq
            exact Prod.ext (Subtype.ext hae) (Subtype.ext hbe)
          right_inv := fun z => by
            set h := Submodule.mem_sup.mp z.2
            exact Subtype.ext h.choose_spec.2.choose_spec.2
          map_add' := fun p₁ p₂ => Subtype.ext (by simp [add_add_add_comm])
          map_smul' := fun r p => Subtype.ext (by simp [smul_add]) }
      let g : ↥(S' ⊔ S i₂) →ₗ[A] P i₂ :=
        (S'.subtype.comp (LinearMap.fst A S' (S i₂))).comp eSum.symm.toLinearMap
      have _ := (hP i₂).1; have _ := hPinj i₂
      obtain ⟨f, hf⟩ := Module.Injective.out (R := A) (Q := P i₂) (S' ⊔ S i₂).subtype
        Subtype.val_injective g
      have hfS' : ∀ x : S', f x = x := fun x => by
        have h1 := hf ⟨x.1, Submodule.mem_sup_left x.2⟩
        have h2 : eSum.symm ⟨x.1, Submodule.mem_sup_left x.2⟩ = (x, 0) :=
          eSum.symm_apply_eq.mpr (Subtype.ext (by simp [eSum]))
        simpa [g, h2] using h1
      have hfS2 : ∀ y : S i₂, f y = 0 := fun y => by
        have h1 := hf ⟨y.1, Submodule.mem_sup_right y.2⟩
        have h2 : eSum.symm ⟨y.1, Submodule.mem_sup_right y.2⟩ = (0, y) :=
          eSum.symm_apply_eq.mpr (Subtype.ext (by simp [eSum]))
        simpa [g, h2] using h1
      have hf_pow : ∀ k (x : S'), (f ^ k) x = x := by
        intro k x; induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Module.End.mul_apply, ih]; exact hfS' x
      rcases unit_or_nilpotent_of_isIndecomposable K A (hP i₂).2 f with ⟨u, hu⟩ | ⟨k, hk⟩
      · have _ : Nontrivial (S i₂) := (hSsimple i₂).nontrivial
        obtain ⟨y, hy0⟩ := exists_ne (0 : S i₂)
        have h1 : (u : Module.End A (P i₂)) y = 0 := by rw [hu]; exact hfS2 y
        have h2 := congrArg (fun z => ((u⁻¹ : (Module.End A (P i₂))ˣ) : Module.End A (P i₂)) z) h1
        simp only [← Module.End.mul_apply, map_zero] at h2
        have h3 : (y : P i₂) = 0 := by simpa using h2
        exact hy0 (Subtype.ext h3)
      · have _ : Nontrivial S' := hS'simple.nontrivial
        obtain ⟨x, hx0⟩ := exists_ne (0 : S')
        have h1 := hf_pow k x
        rw [hk, LinearMap.zero_apply] at h1
        exact hx0 (Subtype.ext h1.symm)
    have eS12 : S i₁ ≃ₗ[A] S i₂ :=
      (LinearEquiv.ofInjective (eP.toLinearMap.comp (S i₁).subtype)
        (eP.injective.comp Subtype.val_injective)).trans
        (LinearEquiv.ofEq _ _ (by
          rw [← hS'eq]; ext y; constructor
          · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
          · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩))
    apply Quotient.sound
    exact hT_inj _ _ ⟨(hidx i₁).some.symm.trans (eS12.trans (hidx i₂).some)⟩
  let perm : QCls → QCls := Quotient.lift (fun i => Quotient.mk' (idx i)) hf_wd
  have hperm_inj : Function.Injective perm := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun i₁ i₂ h => ?_) hq
    have hPeq : Nonempty (P (idx i₁) ≃ₗ[A] P (idx i₂)) := Quotient.exact h
    obtain ⟨ePj⟩ := hPeq
    let L' : Submodule A (P (idx i₂)) := (L (idx i₁)).map ePj.toLinearMap
    have eQ1 : (P (idx i₁) ⧸ L (idx i₁)) ≃ₗ[A] (P (idx i₂) ⧸ L') :=
      quotMapEquiv ePj (L (idx i₁))
    have hL'sim : IsSimpleModule A (P (idx i₂) ⧸ L') :=
      isSimpleModule_of_equiv eQ1 (hTsimple (idx i₁))
    have hL'eq : L' = L (idx i₂) := hT_uniq (idx i₂) L' hL'sim
    have eT12 : (P (idx i₁) ⧸ L (idx i₁)) ≃ₗ[A] (P (idx i₂) ⧸ L (idx i₂)) :=
      eQ1.trans (Submodule.quotEquivOfEq _ _ hL'eq)
    apply Quotient.sound
    exact hS_inj i₁ i₂ ⟨(hidx i₁).some.trans (eT12.trans (hidx i₂).some.symm)⟩
  have hperm_surj : Function.Surjective perm := Finite.injective_iff_surjective.mp hperm_inj
  obtain ⟨V, hVsim⟩ := exists_simple_submodule K A (M := Z)
  obtain ⟨j, ⟨eVj⟩⟩ := hcover V hVsim
  obtain ⟨q, hq⟩ := hperm_surj (Quotient.mk' j)
  obtain ⟨i, rfl⟩ := Quotient.exists_rep q
  have hPj : Nonempty (P (idx i) ≃ₗ[A] P j) := Quotient.exact hq
  obtain ⟨ePj⟩ := hPj
  let L' : Submodule A (P j) := (L (idx i)).map ePj.toLinearMap
  have eQ1 : (P (idx i) ⧸ L (idx i)) ≃ₗ[A] (P j ⧸ L') :=
    quotMapEquiv ePj (L (idx i))
  have hL'sim : IsSimpleModule A (P j ⧸ L') :=
    isSimpleModule_of_equiv eQ1 (hTsimple (idx i))
  have hL'eq : L' = L j := hT_uniq j L' hL'sim
  let eVS : V ≃ₗ[A] S i :=
    eVj.trans ((eQ1.trans (Submodule.quotEquivOfEq _ _ hL'eq)).symm.trans (hidx i).some.symm)
  let embV : V →ₗ[A] A :=
    (eA.symm.toLinearMap.comp (LinearMap.single A (fun j => ↥(P j)) i)).comp
      ((S i).subtype.comp eVS.toLinearMap)
  obtain ⟨φ, hφ⟩ := Module.Injective.out (R := A) (Q := A) V.subtype Subtype.val_injective embV
  refine ⟨φ, fun h0 => ?_⟩
  have _ : Nontrivial V := hVsim.nontrivial
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  have h1 : embV v = 0 := by
    have := hφ v
    rw [h0] at this; simpa using this.symm
  have hinj : Function.Injective embV :=
    (eA.symm.injective.comp (Pi.single_injective (M := fun j => ↥(P j)) i)).comp
      (Subtype.val_injective.comp eVS.injective)
  exact hv0 (hinj (by simpa using h1))

end SelfInjectiveCogenerator

-- ===== MO259602/ExtTools.lean =====
/-!
# Homological `Ext` and Projective Dimension Helpers for MO 259602

Provides functorial pre- and post-composition, product and indexed-product equivalences,
dimension shifting, projective-resolution bounds, and finite-free resolution
construction for `CategoryTheory.Abelian.Ext.{0}` on `ModuleCat.{0}`.
-/



section BasicExt

variable {R : Type} [Ring R]

lemma ofHom_comp {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) :
    ModuleCat.ofHom (g.comp f) = ModuleCat.ofHom f ≫ ModuleCat.ofHom g := by
  rfl

lemma ofHom_id {X : Type} [AddCommGroup X] [Module R X] :
    ModuleCat.ofHom (LinearMap.id (R := R) (M := X)) = 𝟙 (ModuleCat.of R X) := by
  rfl

lemma ofHom_add {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f g : X →ₗ[R] Y) :
    ModuleCat.ofHom (f + g) = ModuleCat.ofHom f + ModuleCat.ofHom g := by
  rfl

lemma ofHom_zero {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] :
    ModuleCat.ofHom (0 : X →ₗ[R] Y) = 0 := by
  rfl

lemma ofHom_eq_zero_iff {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) :
    ModuleCat.ofHom f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext x
    exact congrArg (fun φ : ModuleCat.of R X ⟶ ModuleCat.of R Y => φ x) h
  · intro h
    subst h
    rfl

/-- Build a `ShortComplex` in `ModuleCat.{0} R` from an exact sequence
`0 → L → M → Q → 0` of `R`-linear maps. -/
noncomputable abbrev shortComplexOfExact {L M Q : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f) :
    ShortComplex (ModuleCat.{0} R) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    rw [← ofHom_comp, ofHom_eq_zero_iff]
    ext x
    change g (f x) = 0
    rw [← LinearMap.mem_ker, hker]
    exact ⟨x, rfl⟩)

lemma shortExact_of_exact {L M Q : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hker : LinearMap.ker g = LinearMap.range f) :
    (shortComplexOfExact f g hker).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hxmem : x ∈ LinearMap.range f := by
      rw [← hker, LinearMap.mem_ker]
      exact hx
    exact hxmem
  mono_f := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).2 hf
  epi_g := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).2 hg

/-- Canonical short exact sequence `0 → ker g → M → Q → 0` for a surjection `g`. -/
lemma shortExact_ker {M Q : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    (g : M →ₗ[R] Q) (hg : Function.Surjective g) :
    (shortComplexOfExact (LinearMap.ker g).subtype g
      (by rw [Submodule.range_subtype])).ShortExact :=
  shortExact_of_exact (LinearMap.ker g).subtype g Subtype.val_injective hg
    (by rw [Submodule.range_subtype])

/-- Canonical short exact sequence `0 → K → M → M ⧸ K → 0` for a submodule `K`. -/
lemma shortExact_submodule {M : Type} [AddCommGroup M] [Module R M] (K : Submodule R M) :
    (shortComplexOfExact K.subtype K.mkQ
      (by rw [Submodule.ker_mkQ, Submodule.range_subtype])).ShortExact :=
  shortExact_of_exact K.subtype K.mkQ Subtype.val_injective K.mkQ_surjective
    (by rw [Submodule.ker_mkQ, Submodule.range_subtype])

section WithHasExt

variable [HasExt.{0} (ModuleCat.{0} R)]

/-- Precomposition on `Ext.{0}` induced by an `R`-linear map `f : X →ₗ[R] Y`. -/
noncomputable def extPrecomp {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) (Z : Type) [AddCommGroup Z] [Module R Z] (n : ℕ) :
    Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n →+
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) n :=
  Ext.precomp (Ext.mk₀ (ModuleCat.ofHom f)) (ModuleCat.of R Z) (Nat.zero_add n)

/-- Postcomposition on `Ext.{0}` induced by an `R`-linear map `g : Y →ₗ[R] Z`. -/
noncomputable def extPostcomp (X : Type) [AddCommGroup X] [Module R X]
    {Y Z : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (g : Y →ₗ[R] Z) (n : ℕ) :
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n →+
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) n :=
  Ext.postcomp (Ext.mk₀ (ModuleCat.ofHom g)) (ModuleCat.of R X) (Nat.add_zero n)

lemma extPrecomp_apply {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (n : ℕ) (x : Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n) :
    extPrecomp f Z n x = (Ext.mk₀ (ModuleCat.ofHom f)).comp x (Nat.zero_add n) := rfl

lemma extPostcomp_apply {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (g : Y →ₗ[R] Z) (n : ℕ) (x : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n) :
    extPostcomp X g n x = x.comp (Ext.mk₀ (ModuleCat.ofHom g)) (Nat.add_zero n) := rfl

lemma extPrecomp_id {X Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Z] [Module R Z] (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) n) :
    extPrecomp (LinearMap.id (R := R) (M := X)) Z n x = x := by
  rw [extPrecomp_apply, ofHom_id]
  exact Ext.mk₀_id_comp x

lemma extPrecomp_comp {W X Y Z : Type} [AddCommGroup W] [Module R W]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    (f : W →ₗ[R] X) (g : X →ₗ[R] Y) (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n) :
    extPrecomp (g.comp f) Z n x = extPrecomp f Z n (extPrecomp g Z n x) := by
  rw [extPrecomp_apply, extPrecomp_apply, extPrecomp_apply, ofHom_comp, ← Ext.mk₀_comp_mk₀]
  exact Ext.comp_assoc (Ext.mk₀ (ModuleCat.ofHom f)) (Ext.mk₀ (ModuleCat.ofHom g)) x
    rfl (Nat.zero_add n) (Nat.zero_add n)

lemma extPrecomp_add {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f g : X →ₗ[R] Y) (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n) :
    extPrecomp (f + g) Z n x = extPrecomp f Z n x + extPrecomp g Z n x := by
  rw [extPrecomp_apply, extPrecomp_apply, extPrecomp_apply, ofHom_add, Ext.mk₀_add]
  exact Ext.add_comp (Ext.mk₀ (ModuleCat.ofHom f)) (Ext.mk₀ (ModuleCat.ofHom g)) x (Nat.zero_add n)

lemma extPrecomp_zero {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n) :
    extPrecomp (0 : X →ₗ[R] Y) Z n x = 0 := by
  rw [extPrecomp_apply, ofHom_zero, Ext.mk₀_zero]
  exact Ext.zero_comp (ModuleCat.of R X) 0 x n (Nat.zero_add n)

lemma extPrecomp_sum {ι X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (s : Finset ι) (f : ι → (X →ₗ[R] Y)) (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n) :
    extPrecomp (∑ i ∈ s, f i) Z n x = ∑ i ∈ s, extPrecomp (f i) Z n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [extPrecomp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, extPrecomp_add, ih, Finset.sum_insert ha]

lemma extPostcomp_id {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n) :
    extPostcomp X (LinearMap.id (R := R) (M := Y)) n x = x := by
  rw [extPostcomp_apply, ofHom_id]
  exact Ext.comp_mk₀_id x

lemma extPostcomp_comp {X Y Z W : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    [AddCommGroup W] [Module R W]
    (f : Y →ₗ[R] Z) (g : Z →ₗ[R] W) (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n) :
    extPostcomp X (g.comp f) n x = extPostcomp X g n (extPostcomp X f n x) := by
  rw [extPostcomp_apply, extPostcomp_apply, extPostcomp_apply, ofHom_comp, ← Ext.mk₀_comp_mk₀]
  exact (Ext.comp_assoc x (Ext.mk₀ (ModuleCat.ofHom f)) (Ext.mk₀ (ModuleCat.ofHom g))
    (Nat.add_zero n) rfl (Nat.add_zero n)).symm

lemma extPostcomp_add {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f g : Y →ₗ[R] Z) (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n) :
    extPostcomp X (f + g) n x = extPostcomp X f n x + extPostcomp X g n x := by
  rw [extPostcomp_apply, extPostcomp_apply, extPostcomp_apply, ofHom_add, Ext.mk₀_add]
  exact Ext.comp_add x (Ext.mk₀ (ModuleCat.ofHom f)) (Ext.mk₀ (ModuleCat.ofHom g)) (Nat.add_zero n)

lemma extPostcomp_zero {X Y Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (n : ℕ)
    (x : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n) :
    extPostcomp X (0 : Y →ₗ[R] Z) n x = 0 := by
  rw [extPostcomp_apply, ofHom_zero, Ext.mk₀_zero]
  exact Ext.comp_zero x (ModuleCat.of R Z) 0 n (Nat.add_zero n)

lemma ext_eq_zero_of_mod_projective {P Z : Type}
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Z] [Module R Z] (n : ℕ)
    (e : Ext.{0} (ModuleCat.of R P) (ModuleCat.of R Z) (n + 1)) :
    e = 0 :=
  Ext.eq_zero_of_projective e

lemma ext_subsingleton_of_mod_projective {P Z : Type}
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Z] [Module R Z] (n : ℕ) :
    Subsingleton (Ext.{0} (ModuleCat.of R P) (ModuleCat.of R Z) (n + 1)) :=
  ⟨fun a b => by rw [ext_eq_zero_of_mod_projective n a, ext_eq_zero_of_mod_projective n b]⟩

lemma ext_eq_zero_of_mod_injective {X I : Type}
    [AddCommGroup X] [Module R X]
    [AddCommGroup I] [Module R I] [Module.Injective R I] (n : ℕ)
    (e : Ext.{0} (ModuleCat.of R X) (ModuleCat.of R I) (n + 1)) :
    e = 0 := by
  have : Injective (ModuleCat.of R I) := Module.injective_object_of_injective_module R I
  exact Ext.eq_zero_of_injective e

lemma ext_subsingleton_of_mod_injective {X I : Type}
    [AddCommGroup X] [Module R X]
    [AddCommGroup I] [Module R I] [Module.Injective R I] (n : ℕ) :
    Subsingleton (Ext.{0} (ModuleCat.of R X) (ModuleCat.of R I) (n + 1)) :=
  ⟨fun a b => by rw [ext_eq_zero_of_mod_injective n a, ext_eq_zero_of_mod_injective n b]⟩

/-- Transport `Ext` along an `R`-linear equivalence in the first variable. -/
noncomputable def extEquivLeft {X Y : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y)
    (Z : Type) [AddCommGroup Z] [Module R Z] (n : ℕ) :
    Ext.{0} (ModuleCat.of R Y) (ModuleCat.of R Z) n ≃+
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) n where
  toFun := extPrecomp e.toLinearMap Z n
  invFun := extPrecomp e.symm.toLinearMap Z n
  left_inv x := by
    rw [← extPrecomp_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext y; simp
    rw [h, extPrecomp_id]
  right_inv x := by
    rw [← extPrecomp_comp]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext y; simp
    rw [h, extPrecomp_id]
  map_add' := map_add (extPrecomp e.toLinearMap Z n)

/-- Transport `Ext` along an `R`-linear equivalence in the second variable. -/
noncomputable def extEquivRight (X : Type) [AddCommGroup X] [Module R X]
    {Y Z : Type} [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (e : Y ≃ₗ[R] Z) (n : ℕ) :
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y) n ≃+
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) n where
  toFun := extPostcomp X e.toLinearMap n
  invFun := extPostcomp X e.symm.toLinearMap n
  left_inv x := by
    rw [← extPostcomp_comp]
    have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext y; simp
    rw [h, extPostcomp_id]
  right_inv x := by
    rw [← extPostcomp_comp]
    have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext y; simp
    rw [h, extPostcomp_id]
  map_add' := map_add (extPostcomp X e.toLinearMap n)

/-- Finite product decomposition of `Ext` in the first variable. -/
noncomputable def extProdLeftEquiv (X₁ X₂ Z : Type)
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Z] [Module R Z] (n : ℕ) :
    Ext.{0} (ModuleCat.of R (X₁ × X₂)) (ModuleCat.of R Z) n ≃+
    (Ext.{0} (ModuleCat.of R X₁) (ModuleCat.of R Z) n ×
     Ext.{0} (ModuleCat.of R X₂) (ModuleCat.of R Z) n) where
  toFun x := (extPrecomp (LinearMap.inl R X₁ X₂) Z n x,
              extPrecomp (LinearMap.inr R X₁ X₂) Z n x)
  invFun p := extPrecomp (LinearMap.fst R X₁ X₂) Z n p.1 +
              extPrecomp (LinearMap.snd R X₁ X₂) Z n p.2
  left_inv x := by
    dsimp only
    rw [← extPrecomp_comp, ← extPrecomp_comp, ← extPrecomp_add]
    have h : (LinearMap.inl R X₁ X₂).comp (LinearMap.fst R X₁ X₂) +
        (LinearMap.inr R X₁ X₂).comp (LinearMap.snd R X₁ X₂) = LinearMap.id := by
      ext x <;> simp
    rw [h, extPrecomp_id]
  right_inv p := by
    ext
    · change extPrecomp (LinearMap.inl R X₁ X₂) Z n
        (extPrecomp (LinearMap.fst R X₁ X₂) Z n p.1 +
         extPrecomp (LinearMap.snd R X₁ X₂) Z n p.2) = p.1
      rw [map_add, ← extPrecomp_comp, ← extPrecomp_comp]
      have h1 : (LinearMap.fst R X₁ X₂).comp (LinearMap.inl R X₁ X₂) = LinearMap.id := by
        ext a; simp
      have h2 : (LinearMap.snd R X₁ X₂).comp (LinearMap.inl R X₁ X₂) = 0 := by
        ext a; simp
      rw [h1, h2, extPrecomp_id, extPrecomp_zero, add_zero]
    · change extPrecomp (LinearMap.inr R X₁ X₂) Z n
        (extPrecomp (LinearMap.fst R X₁ X₂) Z n p.1 +
         extPrecomp (LinearMap.snd R X₁ X₂) Z n p.2) = p.2
      rw [map_add, ← extPrecomp_comp, ← extPrecomp_comp]
      have h1 : (LinearMap.fst R X₁ X₂).comp (LinearMap.inr R X₁ X₂) = 0 := by
        ext b; simp
      have h2 : (LinearMap.snd R X₁ X₂).comp (LinearMap.inr R X₁ X₂) = LinearMap.id := by
        ext b; simp
      rw [h1, h2, extPrecomp_zero, extPrecomp_id, zero_add]
  map_add' x y := by
    ext
    · exact map_add (extPrecomp (LinearMap.inl R X₁ X₂) Z n) x y
    · exact map_add (extPrecomp (LinearMap.inr R X₁ X₂) Z n) x y

/-- Finite product decomposition of `Ext` in the second variable. -/
noncomputable def extProdRightEquiv (X Y₁ Y₂ : Type)
    [AddCommGroup X] [Module R X] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup Y₂] [Module R Y₂] (n : ℕ) :
    Ext.{0} (ModuleCat.of R X) (ModuleCat.of R (Y₁ × Y₂)) n ≃+
    (Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y₁) n ×
     Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Y₂) n) where
  toFun x := (extPostcomp X (LinearMap.fst R Y₁ Y₂) n x,
              extPostcomp X (LinearMap.snd R Y₁ Y₂) n x)
  invFun p := extPostcomp X (LinearMap.inl R Y₁ Y₂) n p.1 +
              extPostcomp X (LinearMap.inr R Y₁ Y₂) n p.2
  left_inv x := by
    dsimp only
    rw [← extPostcomp_comp, ← extPostcomp_comp, ← extPostcomp_add]
    have h : (LinearMap.inl R Y₁ Y₂).comp (LinearMap.fst R Y₁ Y₂) +
        (LinearMap.inr R Y₁ Y₂).comp (LinearMap.snd R Y₁ Y₂) = LinearMap.id := by
      ext x <;> simp
    rw [h, extPostcomp_id]
  right_inv p := by
    ext
    · change extPostcomp X (LinearMap.fst R Y₁ Y₂) n
        (extPostcomp X (LinearMap.inl R Y₁ Y₂) n p.1 +
         extPostcomp X (LinearMap.inr R Y₁ Y₂) n p.2) = p.1
      rw [map_add, ← extPostcomp_comp, ← extPostcomp_comp]
      have h1 : (LinearMap.fst R Y₁ Y₂).comp (LinearMap.inl R Y₁ Y₂) = LinearMap.id := by
        ext a; simp
      have h2 : (LinearMap.fst R Y₁ Y₂).comp (LinearMap.inr R Y₁ Y₂) = 0 := by
        ext b; simp
      rw [h1, h2, extPostcomp_id, extPostcomp_zero, add_zero]
    · change extPostcomp X (LinearMap.snd R Y₁ Y₂) n
        (extPostcomp X (LinearMap.inl R Y₁ Y₂) n p.1 +
         extPostcomp X (LinearMap.inr R Y₁ Y₂) n p.2) = p.2
      rw [map_add, ← extPostcomp_comp, ← extPostcomp_comp]
      have h1 : (LinearMap.snd R Y₁ Y₂).comp (LinearMap.inl R Y₁ Y₂) = 0 := by
        ext a; simp
      have h2 : (LinearMap.snd R Y₁ Y₂).comp (LinearMap.inr R Y₁ Y₂) = LinearMap.id := by
        ext b; simp
      rw [h1, h2, extPostcomp_zero, extPostcomp_id, zero_add]
  map_add' x y := by
    ext
    · exact map_add (extPostcomp X (LinearMap.fst R Y₁ Y₂) n) x y
    · exact map_add (extPostcomp X (LinearMap.snd R Y₁ Y₂) n) x y

/-- Indexed finite product decomposition of `Ext` in the first variable. -/
noncomputable def extFinLeftEquiv {b : ℕ} (X : Type) [AddCommGroup X] [Module R X]
    (Z : Type) [AddCommGroup Z] [Module R Z] (n : ℕ) :
    Ext.{0} (ModuleCat.of R (Fin b → X)) (ModuleCat.of R Z) n ≃+
    (Fin b → Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) n) where
  toFun x i := extPrecomp (LinearMap.single R (fun _ : Fin b => X) i) Z n x
  invFun v := ∑ i : Fin b, extPrecomp (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) i) Z n (v i)
  left_inv x := by
    have hcomp : ∀ i : Fin b,
        extPrecomp (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) i) Z n
          (extPrecomp (LinearMap.single R (fun _ : Fin b => X) i) Z n x) =
        extPrecomp ((LinearMap.single R (fun _ : Fin b => X) i).comp
          (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) i)) Z n x := fun i =>
      (extPrecomp_comp _ _ n x).symm
    simp_rw [hcomp]
    rw [← extPrecomp_sum]
    have hid : ∑ i : Fin b,
        (LinearMap.single R (fun _ : Fin b => X) i).comp
          (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) i) =
        LinearMap.id := by
      ext f j
      simp [Pi.single_apply]
    rw [hid, extPrecomp_id]
  right_inv v := by
    funext j
    change extPrecomp (LinearMap.single R (fun _ : Fin b => X) j) Z n
      (∑ i : Fin b, extPrecomp (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) i) Z n (v i)) = v j
    rw [map_sum]
    rw [Finset.sum_eq_single j]
    · rw [← extPrecomp_comp]
      have hjj : (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) j).comp
          (LinearMap.single R (fun _ : Fin b => X) j) = LinearMap.id := by
        ext x; simp
      rw [hjj, extPrecomp_id]
    · intro i _ hij
      rw [← extPrecomp_comp]
      have hij0 : (LinearMap.proj (R := R) (φ := fun _ : Fin b => X) i).comp
          (LinearMap.single R (fun _ : Fin b => X) j) = 0 := by
        ext x
        simp [hij]
      rw [hij0, extPrecomp_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' x y := by
    funext i
    exact map_add (extPrecomp (LinearMap.single R (fun _ : Fin b => X) i) Z n) x y

/-- If `A` is self-injective, then for every `k ≥ 1`,
`Ext_A^k(A × N, A × N)` is nontrivial iff `Ext_A^k(N, N)` is nontrivial. -/
lemma ext_prod_self_nontrivial_iff [Module.Injective R R]
    (N : Type) [AddCommGroup N] [Module R N] {k : ℕ} (hk : 1 ≤ k) :
    Nontrivial (Ext.{0} (ModuleCat.of R (R × N)) (ModuleCat.of R (R × N)) k) ↔
    Nontrivial (Ext.{0} (ModuleCat.of R N) (ModuleCat.of R N) k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  let e1 := extProdLeftEquiv (R := R) R N (R × N) (m + 1)
  let e3 := extProdRightEquiv (R := R) N R N (m + 1)
  have : Subsingleton (Ext.{0} (ModuleCat.of R R) (ModuleCat.of R (R × N)) (m + 1)) :=
    ext_subsingleton_of_mod_projective m
  have : Subsingleton (Ext.{0} (ModuleCat.of R N) (ModuleCat.of R R) (m + 1)) :=
    ext_subsingleton_of_mod_injective m
  constructor
  · intro h
    obtain ⟨x, y, hxy⟩ := h
    have h1 : e1 x ≠ e1 y := fun heq => hxy (e1.injective heq)
    have h2 : (e1 x).2 ≠ (e1 y).2 := by
      intro h2eq
      apply h1
      exact Prod.ext (Subsingleton.elim _ _) h2eq
    have h3 : e3 (e1 x).2 ≠ e3 (e1 y).2 := fun heq => h2 (e3.injective heq)
    have h4 : (e3 (e1 x).2).2 ≠ (e3 (e1 y).2).2 := by
      intro h4eq
      apply h3
      exact Prod.ext (Subsingleton.elim _ _) h4eq
    exact ⟨⟨(e3 (e1 x).2).2, (e3 (e1 y).2).2, h4⟩⟩
  · intro h
    obtain ⟨a, b, hab⟩ := h
    refine ⟨⟨e1.symm (0, e3.symm (0, a)), e1.symm (0, e3.symm (0, b)), ?_⟩⟩
    intro heq
    apply hab
    have h1 := congrArg Prod.snd (e1.symm.injective heq)
    exact congrArg Prod.snd (e3.symm.injective h1)

/-- In a short exact sequence `0 → L → M → Q → 0`, if `Ext^n(M, Z) = 0` and
`Ext^{n+1}(Q, Z) = 0`, then `Ext^n(L, Z) = 0`. -/
lemma ext_subsingleton_left_of_shortExact {L M Q Z : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (n : ℕ)
    (hM : Subsingleton (Ext.{0} (ModuleCat.of R M) (ModuleCat.of R Z) n))
    (hQ : Subsingleton (Ext.{0} (ModuleCat.of R Q) (ModuleCat.of R Z) (n + 1))) :
    Subsingleton (Ext.{0} (ModuleCat.of R L) (ModuleCat.of R Z) n) := by
  refine ⟨fun a b => ?_⟩
  suffices hzero : ∀ x : Ext.{0} (ModuleCat.of R L) (ModuleCat.of R Z) n, x = 0 by
    rw [hzero a, hzero b]
  intro x
  have hconn : hS.extClass.comp x (Nat.add_comm 1 n) = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R Z) x
    (Nat.add_comm 1 n) hconn
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [hy0] at hy
  rw [← hy]
  exact Ext.comp_zero (Ext.mk₀ (ModuleCat.ofHom f)) (ModuleCat.of R Z) n n (Nat.zero_add n)

/-- In a short exact sequence `0 → L → M → Q → 0`, if `Ext^n(L, Z) = 0` and
`Ext^{n+1}(M, Z) = 0`, then `Ext^{n+1}(Q, Z) = 0`. -/
lemma ext_subsingleton_right_of_shortExact {L M Q Z : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (n : ℕ)
    (hL : Subsingleton (Ext.{0} (ModuleCat.of R L) (ModuleCat.of R Z) n))
    (hM : Subsingleton (Ext.{0} (ModuleCat.of R M) (ModuleCat.of R Z) (n + 1))) :
    Subsingleton (Ext.{0} (ModuleCat.of R Q) (ModuleCat.of R Z) (n + 1)) := by
  refine ⟨fun a b => ?_⟩
  suffices hzero : ∀ x : Ext.{0} (ModuleCat.of R Q) (ModuleCat.of R Z) (n + 1), x = 0 by
    rw [hzero a, hzero b]
  intro x
  have hg0 : (Ext.mk₀ (ModuleCat.ofHom g)).comp x (Nat.zero_add (n + 1)) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R Z) x hg0
    (Nat.add_comm 1 n)
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [hy0] at hy
  rw [← hy]
  exact Ext.comp_zero hS.extClass (ModuleCat.of R Z) n (n + 1) (Nat.add_comm 1 n)

/-- In a short exact sequence `0 → L → M → Q → 0`, if `f^* : Hom(M, Z) → Hom(L, Z)` is
surjective, then `g^* : Ext^1(Q, Z) → Ext^1(M, Z)` is injective. -/
lemma ext1_precomp_injective_of_hom_surjective {L M Q Z : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (hsurj : ∀ φ : L →ₗ[R] Z, ∃ ψ : M →ₗ[R] Z, ψ.comp f = φ) :
    Function.Injective (extPrecomp g Z 1) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R Z) x hx (Nat.add_zero 1)
  obtain ⟨φcat, rfl⟩ := (Ext.mk₀_bijective (ModuleCat.of R L) (ModuleCat.of R Z)).2 y
  obtain ⟨ψ, hψ⟩ := hsurj φcat.hom
  have hφeq : φcat = ModuleCat.ofHom f ≫ ModuleCat.ofHom ψ := by
    ext v
    exact (LinearMap.congr_fun hψ v).symm
  rw [← hy, hφeq, ← Ext.mk₀_comp_mk₀]
  rw [← Ext.comp_assoc hS.extClass (Ext.mk₀ (ModuleCat.ofHom f)) (Ext.mk₀ (ModuleCat.ofHom ψ))
    (Nat.add_zero 1) (Nat.zero_add 0) (Nat.add_zero 1)]
  have hzf : hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom f)) (Nat.add_zero 1) = 0 :=
    hS.extClass_comp
  rw [hzf]
  exact Ext.zero_comp (ModuleCat.of R Q) 1 (Ext.mk₀ (ModuleCat.ofHom ψ)) 1 (Nat.add_zero 1)

/-- In a short exact sequence `0 → L → M → Q → 0`, if `Ext^n(L, Z) = 0`, then
`g^* : Ext^{n+1}(Q, Z) → Ext^{n+1}(M, Z)` is injective. -/
lemma ext_precomp_injective_of_subsingleton_left {L M Q Z : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (n : ℕ)
    (hL : Subsingleton (Ext.{0} (ModuleCat.of R L) (ModuleCat.of R Z) n)) :
    Function.Injective (extPrecomp g Z (n + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hS (ModuleCat.of R Z) x hx
    (Nat.add_comm 1 n)
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [hy0] at hy
  rw [← hy]
  exact Ext.comp_zero hS.extClass (ModuleCat.of R Z) n (n + 1) (Nat.add_comm 1 n)

/-- In a short exact sequence `0 → L → M → Q → 0`, if `Ext^1(Q, Z) = 0`, then
`f^* : Hom(M, Z) → Hom(L, Z)` is surjective. -/
lemma hom_surjective_of_ext1_subsingleton {L M Q Z : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (hQ : Subsingleton (Ext.{0} (ModuleCat.of R Q) (ModuleCat.of R Z) 1)) :
    ∀ φ : L →ₗ[R] Z, ∃ ψ : M →ₗ[R] Z, ψ.comp f = φ := by
  intro φ
  have hconn : hS.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (Nat.add_zero 1) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R Z)
    (Ext.mk₀ (ModuleCat.ofHom φ)) (Nat.add_zero 1) hconn
  obtain ⟨ψcat, rfl⟩ := (Ext.mk₀_bijective (ModuleCat.of R M) (ModuleCat.of R Z)).2 y
  change (Ext.mk₀ (ModuleCat.ofHom f)).comp (Ext.mk₀ ψcat) rfl = Ext.mk₀ (ModuleCat.ofHom φ) at hy
  rw [Ext.mk₀_comp_mk₀] at hy
  have hcat : ModuleCat.ofHom f ≫ ψcat = ModuleCat.ofHom φ :=
    (Ext.mk₀_bijective (ModuleCat.of R L) (ModuleCat.of R Z)).1 hy
  refine ⟨ψcat.hom, ?_⟩
  ext x
  exact congrArg (fun h : ModuleCat.of R L ⟶ ModuleCat.of R Z => h x) hcat

/-- In a short exact sequence `0 → L → M → Q → 0`, if `Ext^n(M, Z) = 0` and
`Ext^n(L, Z)` is nontrivial, then `Ext^{n+1}(Q, Z)` is nontrivial. -/
lemma ext_nontrivial_right_of_shortExact {L M Q Z : Type}
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] [AddCommGroup Z] [Module R Z]
    (f : L →ₗ[R] M) (g : M →ₗ[R] Q)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (n : ℕ)
    (hM : Subsingleton (Ext.{0} (ModuleCat.of R M) (ModuleCat.of R Z) n))
    (hL : Nontrivial (Ext.{0} (ModuleCat.of R L) (ModuleCat.of R Z) n)) :
    Nontrivial (Ext.{0} (ModuleCat.of R Q) (ModuleCat.of R Z) (n + 1)) := by
  obtain ⟨x, hx0⟩ := exists_ne (0 : Ext.{0} (ModuleCat.of R L) (ModuleCat.of R Z) n)
  refine ⟨⟨hS.extClass.comp x (Nat.add_comm 1 n), 0, ?_⟩⟩
  intro hconn
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R Z) x
    (Nat.add_comm 1 n) hconn
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [hy0] at hy
  apply hx0
  rw [← hy]
  exact Ext.comp_zero (Ext.mk₀ (ModuleCat.ofHom f)) (ModuleCat.of R Z) n n (Nat.zero_add n)

/-- `Ext^0(X, Z)` is subsingleton iff `X →ₗ[R] Z` is subsingleton. -/
lemma ext0_subsingleton_iff {X Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Z] [Module R Z] :
    Subsingleton (Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) 0) ↔
    Subsingleton (X →ₗ[R] Z) := by
  constructor
  · intro h
    refine ⟨fun f g => ?_⟩
    have hcat : ModuleCat.ofHom f = ModuleCat.ofHom g :=
      (Ext.mk₀_bijective (ModuleCat.of R X) (ModuleCat.of R Z)).1 (Subsingleton.elim _ _)
    ext x
    exact congrArg (fun φ : ModuleCat.of R X ⟶ ModuleCat.of R Z => φ x) hcat
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective (ModuleCat.of R X) (ModuleCat.of R Z)).2 a
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective (ModuleCat.of R X) (ModuleCat.of R Z)).2 b
    congr 1
    ext x
    have hfg : f.hom = g.hom := Subsingleton.elim _ _
    exact LinearMap.congr_fun hfg x

/-- `Ext^0(X, Z)` is nontrivial iff `X →ₗ[R] Z` is nontrivial. -/
lemma ext0_nontrivial_iff {X Z : Type} [AddCommGroup X] [Module R X]
    [AddCommGroup Z] [Module R Z] :
    Nontrivial (Ext.{0} (ModuleCat.of R X) (ModuleCat.of R Z) 0) ↔
    Nontrivial (X →ₗ[R] Z) := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial]
  exact not_congr ext0_subsingleton_iff

end WithHasExt

/-! ### Projective dimension helpers matching `OMA.S_mo_259602.projDim` -/

lemma projDim_le_of_ext_subsingleton (B : Type) [Ring B] (X : ModuleCat.{0} B) (n : ℕ)
    (h : letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
         ∀ (Y : ModuleCat.{0} B) (k : ℕ), n < k → Subsingleton (Ext.{0} X Y k)) :
    OMA.S_mo_259602.projDim B X ≤ (n : ℕ∞) := by
  unfold OMA.S_mo_259602.projDim
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  refine iSup_le fun Y => iSup_le fun k => iSup_le fun hnt => ?_
  by_contra hlt
  have hnk : n < k := by
    exact_mod_cast lt_of_not_ge hlt
  exact (not_subsingleton_iff_nontrivial.2 hnt) (h Y k hnk)

lemma le_projDim_of_nontrivial_ext (B : Type) [Ring B] (X Y : ModuleCat.{0} B) (n : ℕ)
    (h : letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
         Nontrivial (Ext.{0} X Y n)) :
    (n : ℕ∞) ≤ OMA.S_mo_259602.projDim B X := by
  unfold OMA.S_mo_259602.projDim
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  exact le_iSup_of_le Y (le_iSup_of_le n (le_iSup_of_le h le_rfl))

lemma ext_subsingleton_of_projDim_le (B : Type) [Ring B] (X Y : ModuleCat.{0} B)
    (n k : ℕ) (hpd : OMA.S_mo_259602.projDim B X ≤ (n : ℕ∞)) (hnk : n < k) :
    letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
    Subsingleton (Ext.{0} X Y k) := by
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  by_contra hns
  have hnt : Nontrivial (Ext.{0} X Y k) := not_subsingleton_iff_nontrivial.1 hns
  have hle : (k : ℕ∞) ≤ (n : ℕ∞) := le_trans (le_projDim_of_nontrivial_ext B X Y k hnt) hpd
  have hkn : k ≤ n := by exact_mod_cast hle
  omega

lemma projDim_eq_zero_of_projective (B : Type) [Ring B] (P : Type)
    [AddCommGroup P] [Module B P] [Module.Projective B P] :
    OMA.S_mo_259602.projDim B (ModuleCat.of B P) = 0 := by
  apply le_antisymm _ bot_le
  apply projDim_le_of_ext_subsingleton B (ModuleCat.of B P) 0
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  intro Y k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hk)
  exact ⟨fun a b => by rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]⟩

/-- Build a surjective `R`-linear map `(Fin r → R) →ₗ[R] X` for any finitely generated module `X`. -/
lemma exists_fin_surjective (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module R X]
    [Module.Finite R X] :
    ∃ (r : ℕ) (p : (Fin r → R) →ₗ[R] X), Function.Surjective p := by
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin (R := R) (M := X)
  let p : (Fin r → R) →ₗ[R] X :=
    { toFun := fun c => ∑ i : Fin r, c i • f i
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨r, p, ?_⟩
  intro x
  have hx : x ∈ Submodule.span R (Set.range f) := by
    rw [hf]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Pi.single (M := fun _ : Fin r => R) i (1 : R), ?_⟩
    change ∑ j : Fin r, (Pi.single (M := fun _ : Fin r => R) i (1 : R) j) • f j = f i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | zero =>
    exact ⟨0, map_zero p⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨cy, rfl⟩ := ihy
    obtain ⟨cz, rfl⟩ := ihz
    exact ⟨cy + cz, map_add p cy cz⟩
  | smul a y _ ihy =>
    obtain ⟨cy, rfl⟩ := ihy
    exact ⟨a • cy, map_smul p a cy⟩

/-- If `projDim B X = 0`, then `X` is a projective `B`-module. -/
lemma module_projective_of_projDim_eq_zero (B : Type) [Ring B] (X : Type)
    [AddCommGroup X] [Module B X]
    (hpd : OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ 0) :
    Module.Projective B X := by
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  let g : (X →₀ B) →ₗ[B] X := Finsupp.linearCombination B id
  have hg : Function.Surjective g := fun x =>
    ⟨Finsupp.single x (1 : B), by simp [g]⟩
  let K := LinearMap.ker g
  have hS := shortExact_ker g hg
  have hExt1 : Subsingleton (Ext.{0} (ModuleCat.of B X) (ModuleCat.of B K) 1) :=
    ext_subsingleton_of_projDim_le B (ModuleCat.of B X) (ModuleCat.of B K) 0 1 hpd (by omega)
  obtain ⟨r, hr⟩ := hom_surjective_of_ext1_subsingleton K.subtype g
    (by rw [Submodule.range_subtype]) hS hExt1 LinearMap.id
  have hker_sub : K ≤ LinearMap.ker (LinearMap.id - K.subtype.comp r) := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    have hrv : r (K.subtype ⟨v, hv⟩) = ⟨v, hv⟩ := LinearMap.congr_fun hr ⟨v, hv⟩
    change v - (r (K.subtype ⟨v, hv⟩) : X →₀ B) = 0
    rw [hrv]
    exact sub_self v
  let qbar : ((X →₀ B) ⧸ K) →ₗ[B] (X →₀ B) :=
    Submodule.liftQ K (LinearMap.id - K.subtype.comp r) hker_sub
  let e : ((X →₀ B) ⧸ K) ≃ₗ[B] X := LinearMap.quotKerEquivOfSurjective g hg
  let s : X →ₗ[B] (X →₀ B) := qbar.comp e.symm.toLinearMap
  have hgs : g.comp s = LinearMap.id := by
    ext x
    obtain ⟨v, rfl⟩ := hg x
    have hev : e.symm (g v) = Submodule.Quotient.mk v := by
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    change g (qbar (e.symm (g v))) = g v
    rw [hev]
    change g (v - (r v : X →₀ B)) = g v
    rw [map_sub]
    have hgrv : g (r v : X →₀ B) = 0 := (r v).2
    rw [hgrv, sub_zero]
  exact Module.Projective.of_split s g hgs

/-- Short exact sequence `0 → L → P → X → 0` with `P` projective shifts `projDim` by at most 1. -/
lemma projDim_le_succ_of_shortExact_proj (B : Type) [Ring B] {L P X : Type}
    [AddCommGroup L] [Module B L] [AddCommGroup P] [Module B P] [Module.Projective B P]
    [AddCommGroup X] [Module B X]
    (f : L →ₗ[B] P) (g : P →ₗ[B] X)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (n : ℕ) (hL : OMA.S_mo_259602.projDim B (ModuleCat.of B L) ≤ (n : ℕ∞)) :
    OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ ((n + 1 : ℕ) : ℕ∞) := by
  apply projDim_le_of_ext_subsingleton B (ModuleCat.of B X) (n + 1)
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  intro Y k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hnm : n < m := by omega
  have hLm : Subsingleton (Ext.{0} (ModuleCat.of B L) Y m) :=
    ext_subsingleton_of_projDim_le B (ModuleCat.of B L) Y n m hL hnm
  have hPm : Subsingleton (Ext.{0} (ModuleCat.of B P) Y (m + 1)) :=
    ⟨fun a b => by rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]⟩
  exact ext_subsingleton_right_of_shortExact (R := B) (Z := Y) f g hker hS m hLm hPm

/-- Converse shift: in `0 → L → P → X → 0` with `P` projective,
`projDim X ≤ n + 1` implies `projDim L ≤ n`. -/
lemma projDim_le_of_succ_shortExact_proj (B : Type) [Ring B] {L P X : Type}
    [AddCommGroup L] [Module B L] [AddCommGroup P] [Module B P] [Module.Projective B P]
    [AddCommGroup X] [Module B X]
    (f : L →ₗ[B] P) (g : P →ₗ[B] X)
    (hker : LinearMap.ker g = LinearMap.range f)
    (hS : (shortComplexOfExact f g hker).ShortExact)
    (n : ℕ) (hX : OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ ((n + 1 : ℕ) : ℕ∞)) :
    OMA.S_mo_259602.projDim B (ModuleCat.of B L) ≤ (n : ℕ∞) := by
  apply projDim_le_of_ext_subsingleton B (ModuleCat.of B L) n
  let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
  intro Y k hk
  have hk1 : n + 1 < k + 1 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hPm : Subsingleton (Ext.{0} (ModuleCat.of B P) Y (m + 1)) :=
    ⟨fun a b => by rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]⟩
  have hXm : Subsingleton (Ext.{0} (ModuleCat.of B X) Y (m + 2)) :=
    ext_subsingleton_of_projDim_le B (ModuleCat.of B X) Y (n + 1) (m + 2) hX hk1
  exact ext_subsingleton_left_of_shortExact (R := B) (Z := Y) f g hker hS (m + 1) hPm hXm

/-- Exactness data for a finite projective resolution `0 → Q_n → ... → Q_0 → X → 0`. -/
structure FiniteProjResolution (B : Type) [Ring B] (n : ℕ)
    (X : Type) [AddCommGroup X] [Module B X] where
  Q : Fin (n + 1) → Type
  instAdd : ∀ i, AddCommGroup (Q i)
  instMod : ∀ i, Module B (Q i)
  instProj : ∀ i, Module.Projective B (Q i)
  instFin : ∀ i, Module.Finite B (Q i)
  aug : @LinearMap B B _ _ (RingHom.id B) (Q 0) X (instAdd 0).toAddCommMonoid _ (instMod 0) _
  aug_surj : Function.Surjective aug
  d : (i : Fin n) →
    @LinearMap B B _ _ (RingHom.id B) (Q i.succ) (Q i.castSucc)
      (instAdd i.succ).toAddCommMonoid (instAdd i.castSucc).toAddCommMonoid
      (instMod i.succ) (instMod i.castSucc)
  exact_zero : ∀ h : 0 < n, LinearMap.ker aug = LinearMap.range (d ⟨0, h⟩)
  exact_mid : ∀ (i : ℕ) (h : i + 1 < n),
    LinearMap.ker (d ⟨i, Nat.lt_of_succ_lt h⟩) = LinearMap.range (d ⟨i + 1, h⟩)
  mono_top : ∀ i : Fin n, i.1 + 1 = n → Function.Injective (d i)
  mono_zero : n = 0 → Function.Injective aug

/-- Truncate a length-`(n + 1)` finite projective resolution to the kernel of its augmentation. -/
noncomputable def FiniteProjResolution.tail {B : Type} [Ring B] {n : ℕ}
    {X : Type} [AddCommGroup X] [Module B X]
    (res : FiniteProjResolution B (n + 1) X) :
    letI := res.instAdd
    letI := res.instMod
    FiniteProjResolution B n (LinearMap.ker res.aug) :=
  letI := res.instAdd
  letI := res.instMod
  letI := res.instProj
  letI := res.instFin
  let K := LinearMap.ker res.aug
  have hrange : LinearMap.range (res.d 0) = K := (res.exact_zero (Nat.succ_pos n)).symm
  let augK : res.Q (Fin.succ 0) →ₗ[B] K := LinearMap.codRestrict K (res.d 0) (fun x => by
    rw [← hrange]; exact ⟨x, rfl⟩)
  have haugK_surj : Function.Surjective augK := fun ⟨y, hy⟩ => by
    rw [← hrange] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  { Q := fun i => res.Q i.succ
    instAdd := fun i => res.instAdd i.succ
    instMod := fun i => res.instMod i.succ
    instProj := fun i => res.instProj i.succ
    instFin := fun i => res.instFin i.succ
    aug := augK
    aug_surj := haugK_surj
    d := fun i => res.d i.succ
    exact_zero := fun h => by
      have hker_eq : LinearMap.ker augK = LinearMap.ker (res.d 0) :=
        LinearMap.ker_codRestrict K (res.d 0) _
      rw [hker_eq]
      exact res.exact_mid 0 (Nat.succ_lt_succ h)
    exact_mid := fun i hi => res.exact_mid (i + 1) (Nat.succ_lt_succ hi)
    mono_top := fun i hi => res.mono_top i.succ (by dsimp; omega)
    mono_zero := fun h => by
      subst h
      intro x y hxy
      apply res.mono_top 0 rfl
      exact congrArg Subtype.val hxy }

/-- Construct a finite projective resolution of length `n` for a finitely generated module `X`
over a left-Noetherian ring `B` with `projDim B X ≤ n`. -/
lemma exists_finiteProjResolution (B : Type) [Ring B] [IsNoetherianRing B] :
    ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module B X] [Module.Finite B X],
      OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ (n : ℕ∞) →
      Nonempty (FiniteProjResolution B n X)
  | 0, X, _, _, _, hpd => by
    have : Module.Projective B X := module_projective_of_projDim_eq_zero B X hpd
    refine ⟨{
      Q := fun _ => X
      instAdd := fun _ => inferInstance
      instMod := fun _ => inferInstance
      instProj := fun _ => inferInstance
      instFin := fun _ => inferInstance
      aug := LinearMap.id
      aug_surj := Function.surjective_id
      d := fun i => Fin.elim0 i
      exact_zero := fun h => absurd h (Nat.lt_irrefl 0)
      exact_mid := fun _ h => absurd h (Nat.not_lt_zero _)
      mono_top := fun i => Fin.elim0 i
      mono_zero := fun _ => Function.injective_id }⟩
  | n + 1, X, _, _, hfinX, hpd => by
    obtain ⟨r, p, hp⟩ := exists_fin_surjective B X
    let K := LinearMap.ker p
    have : IsNoetherian B (Fin r → B) := inferInstance
    have : Module.Finite B K := Module.Finite.iff_fg.2 (IsNoetherian.noetherian K)
    have hSK := shortExact_ker p hp
    have hpdK : OMA.S_mo_259602.projDim B (ModuleCat.of B K) ≤ (n : ℕ∞) :=
      projDim_le_of_succ_shortExact_proj B K.subtype p (by rw [Submodule.range_subtype]) hSK n hpd
    obtain ⟨resK⟩ := exists_finiteProjResolution B n K hpdK
    let := resK.instAdd
    let := resK.instMod
    let := resK.instProj
    let := resK.instFin
    refine ⟨{
      Q := fun i => match i with
        | ⟨0, _⟩ => Fin r → B
        | ⟨j + 1, hj⟩ => resK.Q ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instAdd := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => resK.instAdd ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instMod := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => resK.instMod ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instProj := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => resK.instProj ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instFin := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => resK.instFin ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      aug := p
      aug_surj := hp
      d := fun i => match i with
        | ⟨0, _⟩ => ((K.subtype.comp resK.aug) : resK.Q 0 →ₗ[B] (Fin r → B))
        | ⟨j + 1, hj⟩ => resK.d ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      exact_zero := fun _ => by
        change LinearMap.ker p = LinearMap.range (K.subtype.comp resK.aug)
        rw [LinearMap.range_comp, LinearMap.range_eq_top.2 resK.aug_surj,
          Submodule.map_top, Submodule.range_subtype]
      exact_mid := fun i hi => by
        cases i with
        | zero =>
          change LinearMap.ker (K.subtype.comp resK.aug) = LinearMap.range (resK.d ⟨0, by omega⟩)
          rw [LinearMap.ker_comp, Submodule.ker_subtype, Submodule.comap_bot]
          exact resK.exact_zero (by omega)
        | succ j =>
          exact resK.exact_mid j (by omega)
      mono_top := fun i hi => by
        rcases i with ⟨i, hlt⟩
        cases i with
        | zero =>
          have hn0 : n = 0 := by dsimp at hi; omega
          subst hn0
          change Function.Injective (K.subtype.comp resK.aug)
          exact Subtype.val_injective.comp (resK.mono_zero rfl)
        | succ j =>
          exact resK.mono_top ⟨j, Nat.lt_of_succ_lt_succ hlt⟩ (by dsimp at hi ⊢; omega)
      mono_zero := fun h => absurd h (Nat.succ_ne_zero n) }⟩

/-- If the top differential of a length-`(n + 1)` finite projective resolution splits,
then `projDim B X ≤ n`. -/
lemma projDim_le_of_top_diff_split (B : Type) [Ring B] :
    ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module B X]
      (res : FiniteProjResolution B (n + 1) X),
      (letI := res.instAdd
       letI := res.instMod
       ∃ r : res.Q (Fin.last n).castSucc →ₗ[B] res.Q (Fin.last n).succ,
         r.comp (res.d (Fin.last n)) = LinearMap.id) →
      OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ (n : ℕ∞)
  | 0, X, _, _, res, hsplit => by
    let := res.instAdd
    let := res.instMod
    let := res.instProj
    rcases hsplit with ⟨r0, hr0⟩
    let r0' : res.Q 0 →ₗ[B] res.Q (Fin.succ 0) := r0
    let d0' : res.Q (Fin.succ 0) →ₗ[B] res.Q 0 := res.d 0
    have hr0' : r0'.comp d0' = LinearMap.id := hr0
    have hker : LinearMap.ker res.aug = LinearMap.range d0' := res.exact_zero Nat.zero_lt_one
    have hsub : LinearMap.ker res.aug ≤ LinearMap.ker (LinearMap.id - d0'.comp r0') := by
      intro v hv
      rw [hker] at hv
      obtain ⟨u, rfl⟩ := hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      have hru : r0' (d0' u) = u := LinearMap.congr_fun hr0' u
      rw [hru, sub_self]
    let qbar : (res.Q 0 ⧸ LinearMap.ker res.aug) →ₗ[B] res.Q 0 :=
      Submodule.liftQ (LinearMap.ker res.aug) (LinearMap.id - d0'.comp r0') hsub
    let e := LinearMap.quotKerEquivOfSurjective res.aug res.aug_surj
    let s : X →ₗ[B] res.Q 0 := qbar.comp e.symm.toLinearMap
    have hgs : res.aug.comp s = LinearMap.id := by
      ext y
      obtain ⟨v, rfl⟩ := res.aug_surj y
      have hev : e.symm (res.aug v) = Submodule.Quotient.mk v := by
        apply e.injective
        rw [e.apply_symm_apply]
        rfl
      change res.aug (qbar (e.symm (res.aug v))) = res.aug v
      rw [hev]
      change res.aug (v - d0' (r0' v)) = res.aug v
      rw [map_sub]
      have h0 : res.aug (d0' (r0' v)) = 0 := by
        rw [← LinearMap.mem_ker, hker]
        exact ⟨r0' v, rfl⟩
      rw [h0, sub_zero]
    have : Module.Projective B X := Module.Projective.of_split s res.aug hgs
    rw [projDim_eq_zero_of_projective]
    exact bot_le
  | m + 1, X, _, _, res, hsplit => by
    let := res.instAdd
    let := res.instMod
    let := res.instProj
    let := res.instFin
    let K := LinearMap.ker res.aug
    have hpdK : OMA.S_mo_259602.projDim B (ModuleCat.of B K) ≤ (m : ℕ∞) :=
      projDim_le_of_top_diff_split B m K res.tail hsplit
    exact projDim_le_succ_of_shortExact_proj B K.subtype res.aug
      (by rw [Submodule.range_subtype]) (shortExact_ker res.aug res.aug_surj) m hpdK

/-- If `projDim B X = n + 1`, then the top differential `d_n : Q_{n+1} → Q_n` of ANY
finite projective resolution of length `n + 1` does NOT split. -/
lemma top_diff_not_split_of_projDim_eq (B : Type) [Ring B] {n : ℕ}
    {X : Type} [AddCommGroup X] [Module B X]
    (res : FiniteProjResolution B (n + 1) X)
    (hpd : OMA.S_mo_259602.projDim B (ModuleCat.of B X) = ((n + 1 : ℕ) : ℕ∞)) :
    letI := res.instAdd
    letI := res.instMod
    ¬ ∃ r : res.Q (Fin.last n).castSucc →ₗ[B] res.Q (Fin.last n).succ,
        r.comp (res.d (Fin.last n)) = LinearMap.id := by
  intro hsplit
  have hle : OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ (n : ℕ∞) :=
    projDim_le_of_top_diff_split B n X res hsplit
  rw [hpd] at hle
  have hbad : n + 1 ≤ n := by exact_mod_cast hle
  omega

/-- A length-`n` finite projective resolution implies `projDim B X ≤ n`. -/
lemma projDim_le_of_finiteProjResolution (B : Type) [Ring B] :
    ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module B X]
      (_ : FiniteProjResolution B n X),
      OMA.S_mo_259602.projDim B (ModuleCat.of B X) ≤ (n : ℕ∞)
  | 0, X, _, _, res => by
    let := res.instAdd
    let := res.instMod
    let := res.instProj
    let e : res.Q 0 ≃ₗ[B] X := LinearEquiv.ofBijective res.aug ⟨res.mono_zero rfl, res.aug_surj⟩
    have : Module.Projective B X := Module.Projective.of_equiv e
    rw [projDim_eq_zero_of_projective]
    exact bot_le
  | n + 1, X, _, _, res => by
    let := res.instAdd
    let := res.instMod
    let := res.instProj
    let := res.instFin
    let K := LinearMap.ker res.aug
    have hpdK := projDim_le_of_finiteProjResolution B n K res.tail
    exact projDim_le_succ_of_shortExact_proj B K.subtype res.aug
      (by rw [Submodule.range_subtype]) (shortExact_ker res.aug res.aug_surj) n hpdK

/-- If `0 → Q_n → ... → Q_0 → X → 0` is a finite projective resolution with
`Hom_B(Q_i, S) = 0` for `i < n` and `Nontrivial (Hom_B(Q_n, S))`,
then `Ext_B^n(X, S)` is nontrivial. -/
lemma ext_nontrivial_of_finiteProjResolution (B : Type) [Ring B]
    (S : Type) [AddCommGroup S] [Module B S] :
    letI : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
    ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module B X]
      (res : FiniteProjResolution B n X),
      (letI := res.instAdd; letI := res.instMod;
       ∀ i : Fin n, Subsingleton (res.Q i.castSucc →ₗ[B] S)) →
      (letI := res.instAdd; letI := res.instMod;
       Nontrivial (res.Q (Fin.last n) →ₗ[B] S)) →
      Nontrivial (Ext.{0} (ModuleCat.of B X) (ModuleCat.of B S) n)
  | 0, X, _, _, res, _, htop => by
    let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
    let := res.instAdd
    let := res.instMod
    let e : res.Q 0 ≃ₗ[B] X := LinearEquiv.ofBijective res.aug ⟨res.mono_zero rfl, res.aug_surj⟩
    have : Nontrivial (Ext.{0} (ModuleCat.of B (res.Q 0)) (ModuleCat.of B S) 0) :=
      ext0_nontrivial_iff.2 htop
    exact (extEquivLeft e S 0).symm.injective.nontrivial
  | n + 1, X, _, _, res, hlow, htop => by
    let : HasExt.{0} (ModuleCat.{0} B) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} B)
    let := res.instAdd
    let := res.instMod
    let := res.instProj
    let := res.instFin
    let K := LinearMap.ker res.aug
    have hK : Nontrivial (Ext.{0} (ModuleCat.of B K) (ModuleCat.of B S) n) :=
      ext_nontrivial_of_finiteProjResolution B S n K res.tail (fun i => hlow i.succ) htop
    have hQ0 : Subsingleton (Ext.{0} (ModuleCat.of B (res.Q 0)) (ModuleCat.of B S) n) := by
      cases n with
      | zero => exact ext0_subsingleton_iff.2 (hlow 0)
      | succ m => exact ext_subsingleton_of_mod_projective m
    exact ext_nontrivial_right_of_shortExact K.subtype res.aug
      (by rw [Submodule.range_subtype]) (shortExact_ker res.aug res.aug_surj) n hQ0 hK

end BasicExt

-- ===== MO259602/LowerBound.lean =====
/-!
# Lower Bound `domDimEnd A (A × N) ≤ finitisticDim (Module.End A (A × N))` for MO 259602

For `M = A × N`, `B = Module.End A M`, and any `d ≥ 1` with `Ext_A^j(N, N) = 0` for `1 ≤ j < d`,
we apply `Hom_A(-, M)` to a finite free resolution `F_d → ... → F_0 → N → 0` over the
left-Noetherian ring `A`. Walking left-to-right through the successive cokernels `Y_k`
(`0 ≤ k ≤ d`) shows that `Y_d` is a finitely generated left `B`-module with
`projDim B Y_d = d + 1`, witnessed by `Ext_B^{d+1}(Y_d, B ⧸ B e_A B) ≠ 0`.
-/



section HomBModule

/-- Left `Module.End A M`-module instance on `U →ₗ[A] M` via post-composition. -/
noncomputable abbrev homBMod (A M U : Type) [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup U] [Module A U] :
    Module (Module.End A M) (U →ₗ[A] M) where
  smul b f := b.comp f
  one_smul f := by apply LinearMap.ext; intro u; rfl
  mul_smul b₁ b₂ f := by apply LinearMap.ext; intro u; rfl
  smul_zero b := by apply LinearMap.ext; intro u; exact map_zero b
  smul_add b f g := by apply LinearMap.ext; intro u; exact map_add b (f u) (g u)
  add_smul b₁ b₂ f := by apply LinearMap.ext; intro u; rfl
  zero_smul f := by apply LinearMap.ext; intro u; rfl

/-- Contravariant action of `φ : U →ₗ[A] V` as a `Module.End A M`-linear map
`(V →ₗ[A] M) →ₗ[Module.End A M] (U →ₗ[A] M)`. -/
noncomputable def homBPrecomp (A M : Type) [Ring A] [AddCommGroup M] [Module A M]
    {U V : Type} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    (φ : U →ₗ[A] V) :
    @LinearMap (Module.End A M) (Module.End A M) _ _ (RingHom.id _)
      (V →ₗ[A] M) (U →ₗ[A] M) _ _ (homBMod A M V) (homBMod A M U) where
  toFun f := f.comp φ
  map_add' f g := by apply LinearMap.ext; intro u; rfl
  map_smul' b f := by apply LinearMap.ext; intro u; rfl

/-- `Hom_A(U₁ × U₂, M) ≃ₗ[B] Hom_A(U₁, M) × Hom_A(U₂, M)` as left `B`-modules. -/
noncomputable def homBProdEquiv (A M U₁ U₂ : Type) [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] :
    letI := homBMod A M (U₁ × U₂)
    letI := homBMod A M U₁
    letI := homBMod A M U₂
    ((U₁ × U₂) →ₗ[A] M) ≃ₗ[Module.End A M] ((U₁ →ₗ[A] M) × (U₂ →ₗ[A] M)) :=
  letI := homBMod A M (U₁ × U₂)
  letI := homBMod A M U₁
  letI := homBMod A M U₂
  { toFun := fun f => (f.comp (LinearMap.inl A U₁ U₂), f.comp (LinearMap.inr A U₁ U₂))
    invFun := fun p => p.1.comp (LinearMap.fst A U₁ U₂) + p.2.comp (LinearMap.snd A U₁ U₂)
    left_inv := fun f => by
      apply LinearMap.ext
      rintro ⟨u₁, u₂⟩
      change f (u₁, 0) + f (0, u₂) = f (u₁, u₂)
      rw [← map_add]
      simp
    right_inv := fun ⟨f₁, f₂⟩ => by
      apply Prod.ext
      · apply LinearMap.ext; intro u; change f₁ u + f₂ 0 = f₁ u; simp
      · apply LinearMap.ext; intro u; change f₁ 0 + f₂ u = f₂ u; simp
    map_add' := fun f g => by
      apply Prod.ext <;> (apply LinearMap.ext; intro u; rfl)
    map_smul' := fun b f => by
      apply Prod.ext <;> (apply LinearMap.ext; intro u; rfl) }

/-- `Hom_A(Fin r → U, M) ≃ₗ[B] (Fin r → Hom_A(U, M))` as left `B`-modules. -/
noncomputable def homBFinEquiv (A M U : Type) [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup U] [Module A U] (r : ℕ) :
    letI := homBMod A M (Fin r → U)
    letI := homBMod A M U
    ((Fin r → U) →ₗ[A] M) ≃ₗ[Module.End A M] (Fin r → (U →ₗ[A] M)) :=
  letI := homBMod A M (Fin r → U)
  letI := homBMod A M U
  { toFun := fun f i => f.comp (LinearMap.single A (fun _ : Fin r => U) i)
    invFun := fun v => ∑ i : Fin r, (v i).comp (LinearMap.proj (R := A) (φ := fun _ : Fin r => U) i)
    left_inv := fun f => by
      apply LinearMap.ext
      intro g
      dsimp only
      rw [LinearMap.sum_apply]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
      rw [← map_sum]
      congr 1
      funext j
      simp [Pi.single_apply]
    right_inv := fun v => by
      funext j
      apply LinearMap.ext
      intro u
      dsimp only
      rw [LinearMap.comp_apply, LinearMap.sum_apply]
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    map_add' := fun f g => by
      funext i; apply LinearMap.ext; intro u; rfl
    map_smul' := fun b f => by
      funext i; apply LinearMap.ext; intro u; rfl }

/-- `Hom_A(M, M) ≃ₗ[B] B` as left `B`-modules (the identity). -/
noncomputable def homBEndEquiv (A M : Type) [Ring A] [AddCommGroup M] [Module A M] :
    letI := homBMod A M M
    (M →ₗ[A] M) ≃ₗ[Module.End A M] (Module.End A M) :=
  letI := homBMod A M M
  { toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma homB_left_projective (A U₁ U₂ : Type) [Ring A]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] :
    letI := homBMod A (U₁ × U₂) U₁
    Module.Projective (Module.End A (U₁ × U₂)) (U₁ →ₗ[A] (U₁ × U₂)) := by
  let B := Module.End A (U₁ × U₂)
  let := homBMod A (U₁ × U₂) (U₁ × U₂)
  let := homBMod A (U₁ × U₂) U₁
  let := homBMod A (U₁ × U₂) U₂
  let e : ((U₁ →ₗ[A] (U₁ × U₂)) × (U₂ →ₗ[A] (U₁ × U₂))) ≃ₗ[B] B :=
    (homBProdEquiv A (U₁ × U₂) U₁ U₂).symm.trans (homBEndEquiv A (U₁ × U₂))
  let s : (U₁ →ₗ[A] (U₁ × U₂)) →ₗ[B] B := e.toLinearMap.comp (LinearMap.inl B _ _)
  let r : B →ₗ[B] (U₁ →ₗ[A] (U₁ × U₂)) := (LinearMap.fst B _ _).comp e.symm.toLinearMap
  have hrs : r.comp s = LinearMap.id := by
    apply LinearMap.ext; intro f
    change (e.symm (e (f, 0))).1 = f
    rw [e.symm_apply_apply]
  exact Module.Projective.of_split s r hrs

lemma homB_right_projective (A U₁ U₂ : Type) [Ring A]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] :
    letI := homBMod A (U₁ × U₂) U₂
    Module.Projective (Module.End A (U₁ × U₂)) (U₂ →ₗ[A] (U₁ × U₂)) := by
  let B := Module.End A (U₁ × U₂)
  let := homBMod A (U₁ × U₂) (U₁ × U₂)
  let := homBMod A (U₁ × U₂) U₁
  let := homBMod A (U₁ × U₂) U₂
  let e : ((U₁ →ₗ[A] (U₁ × U₂)) × (U₂ →ₗ[A] (U₁ × U₂))) ≃ₗ[B] B :=
    (homBProdEquiv A (U₁ × U₂) U₁ U₂).symm.trans (homBEndEquiv A (U₁ × U₂))
  let s : (U₂ →ₗ[A] (U₁ × U₂)) →ₗ[B] B := e.toLinearMap.comp (LinearMap.inr B _ _)
  let r : B →ₗ[B] (U₂ →ₗ[A] (U₁ × U₂)) := (LinearMap.snd B _ _).comp e.symm.toLinearMap
  have hrs : r.comp s = LinearMap.id := by
    apply LinearMap.ext; intro f
    change (e.symm (e (0, f))).2 = f
    rw [e.symm_apply_apply]
  exact Module.Projective.of_split s r hrs

lemma homB_left_finite (A U₁ U₂ : Type) [Ring A]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] :
    letI := homBMod A (U₁ × U₂) U₁
    Module.Finite (Module.End A (U₁ × U₂)) (U₁ →ₗ[A] (U₁ × U₂)) := by
  let B := Module.End A (U₁ × U₂)
  let := homBMod A (U₁ × U₂) (U₁ × U₂)
  let := homBMod A (U₁ × U₂) U₁
  let := homBMod A (U₁ × U₂) U₂
  let e : ((U₁ →ₗ[A] (U₁ × U₂)) × (U₂ →ₗ[A] (U₁ × U₂))) ≃ₗ[B] B :=
    (homBProdEquiv A (U₁ × U₂) U₁ U₂).symm.trans (homBEndEquiv A (U₁ × U₂))
  let r : B →ₗ[B] (U₁ →ₗ[A] (U₁ × U₂)) := (LinearMap.fst B _ _).comp e.symm.toLinearMap
  have hr : Function.Surjective r := fun f =>
    ⟨e (f, 0), by change (e.symm (e (f, 0))).1 = f; rw [e.symm_apply_apply]⟩
  exact Module.Finite.of_surjective r hr

lemma homB_right_finite (A U₁ U₂ : Type) [Ring A]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] :
    letI := homBMod A (U₁ × U₂) U₂
    Module.Finite (Module.End A (U₁ × U₂)) (U₂ →ₗ[A] (U₁ × U₂)) := by
  let B := Module.End A (U₁ × U₂)
  let := homBMod A (U₁ × U₂) (U₁ × U₂)
  let := homBMod A (U₁ × U₂) U₁
  let := homBMod A (U₁ × U₂) U₂
  let e : ((U₁ →ₗ[A] (U₁ × U₂)) × (U₂ →ₗ[A] (U₁ × U₂))) ≃ₗ[B] B :=
    (homBProdEquiv A (U₁ × U₂) U₁ U₂).symm.trans (homBEndEquiv A (U₁ × U₂))
  let r : B →ₗ[B] (U₂ →ₗ[A] (U₁ × U₂)) := (LinearMap.snd B _ _).comp e.symm.toLinearMap
  have hr : Function.Surjective r := fun f =>
    ⟨e (0, f), by change (e.symm (e (0, f))).2 = f; rw [e.symm_apply_apply]⟩
  exact Module.Finite.of_surjective r hr

lemma projective_fin_fun {R P : Type} [Ring R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] : ∀ r : ℕ, Module.Projective R (Fin r → P)
  | 0 =>
    Module.Projective.of_split (0 : (Fin 0 → P) →ₗ[R] P) (0 : P →ₗ[R] (Fin 0 → P)) (by
      apply LinearMap.ext; intro f; funext i; exact Fin.elim0 i)
  | r + 1 => by
    have : Module.Projective R (Fin r → P) := projective_fin_fun r
    let e : (P × (Fin r → P)) ≃ₗ[R] (Fin (r + 1) → P) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨a, g⟩ =>
          Prod.ext (Fin.cons_zero (α := fun _ => P) a g) (Fin.tail_cons (α := fun _ => P) a g)
        right_inv := fun f => Fin.cons_self_tail f
        map_add' := fun ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ => by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        map_smul' := fun c ⟨a, g⟩ => by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl }
    exact Module.Projective.of_equiv e

lemma homB_fin_left_projective (A U₁ U₂ : Type) [Ring A]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] (r : ℕ) :
    letI := homBMod A (U₁ × U₂) (Fin r → U₁)
    Module.Projective (Module.End A (U₁ × U₂)) ((Fin r → U₁) →ₗ[A] (U₁ × U₂)) := by
  let := homBMod A (U₁ × U₂) (Fin r → U₁)
  let := homBMod A (U₁ × U₂) U₁
  have : Module.Projective (Module.End A (U₁ × U₂)) (U₁ →ₗ[A] (U₁ × U₂)) :=
    homB_left_projective A U₁ U₂
  have : Module.Projective (Module.End A (U₁ × U₂)) (Fin r → (U₁ →ₗ[A] (U₁ × U₂))) :=
    projective_fin_fun r
  exact Module.Projective.of_equiv (homBFinEquiv A (U₁ × U₂) U₁ r).symm

lemma homB_fin_left_finite (A U₁ U₂ : Type) [Ring A]
    [AddCommGroup U₁] [Module A U₁] [AddCommGroup U₂] [Module A U₂] (r : ℕ) :
    letI := homBMod A (U₁ × U₂) (Fin r → U₁)
    Module.Finite (Module.End A (U₁ × U₂)) ((Fin r → U₁) →ₗ[A] (U₁ × U₂)) := by
  let := homBMod A (U₁ × U₂) (Fin r → U₁)
  let := homBMod A (U₁ × U₂) U₁
  have : Module.Finite (Module.End A (U₁ × U₂)) (U₁ →ₗ[A] (U₁ × U₂)) :=
    homB_left_finite A U₁ U₂
  have : Module.Finite (Module.End A (U₁ × U₂)) (Fin r → (U₁ →ₗ[A] (U₁ × U₂))) :=
    inferInstance
  exact Module.Finite.equiv (homBFinEquiv A (U₁ × U₂) U₁ r).symm

end HomBModule

section TestModule

variable (A : Type) [Ring A] (N : Type) [AddCommGroup N] [Module A N]

/-- Idempotent projecting `A × N` onto the `A` factor. -/
noncomputable def idempA : Module.End A (A × N) :=
  (LinearMap.inl A A N).comp (LinearMap.fst A A N)

/-- Idempotent projecting `A × N` onto the `N` factor. -/
noncomputable def idempN : Module.End A (A × N) :=
  (LinearMap.inr A A N).comp (LinearMap.snd A A N)

lemma idempA_add_idempN : idempA A N + idempN A N = 1 := by
  apply LinearMap.ext
  rintro ⟨a, n⟩
  simp [idempA, idempN]

/-- The left ideal `B e_A B` of `B = End_A(A × N)`. -/
noncomputable def idealA : Submodule (Module.End A (A × N)) (Module.End A (A × N)) :=
  Submodule.span (Module.End A (A × N))
    {x : Module.End A (A × N) | ∃ c : Module.End A (A × N), x = idempA A N * c}

/-- If `N` is not projective over `A`, then `1 ∉ B e_A B`. -/
lemma one_not_mem_idealA (hN : ¬ Module.Projective A N) :
    (1 : Module.End A (A × N)) ∉ idealA A N := by
  intro h1
  have hfact : ∀ x ∈ idealA A N,
      ∃ (m : ℕ) (u : (A × N) →ₗ[A] (Fin m → A)) (v : (Fin m → A) →ₗ[A] (A × N)),
        x = v.comp u := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨c, rfl⟩
      refine ⟨1,
        { toFun := fun z _ => (c z).1
          map_add' := fun z₁ z₂ => by funext _; simp
          map_smul' := fun r z => by funext _; simp },
        { toFun := fun f => (f 0, 0)
          map_add' := fun f₁ f₂ => by simp
          map_smul' := fun r f => by simp }, ?_⟩
      apply LinearMap.ext; intro z; rfl
    | zero =>
      refine ⟨0, 0, 0, ?_⟩
      apply LinearMap.ext; intro z; simp
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, u₁, v₁, rfl⟩
      rcases ih₂ with ⟨m₂, u₂, v₂, rfl⟩
      let u : (A × N) →ₗ[A] (Fin (m₁ + m₂) → A) :=
        { toFun := fun z i =>
            if h : i.1 < m₁ then u₁ z ⟨i.1, h⟩
            else u₂ z ⟨i.1 - m₁, by omega⟩
          map_add' := fun z₁ z₂ => by
            funext i
            by_cases h : i.1 < m₁ <;> simp [h]
          map_smul' := fun r z => by
            funext i
            by_cases h : i.1 < m₁ <;> simp [h] }
      let v : (Fin (m₁ + m₂) → A) →ₗ[A] (A × N) :=
        { toFun := fun f =>
            v₁ (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m₁ m₂)⟩) +
            v₂ (fun j => f ⟨m₁ + j.1, Nat.add_lt_add_left j.2 m₁⟩)
          map_add' := fun f₁ f₂ => by
            change v₁ ((fun i => f₁ ⟨i.1, _⟩) + (fun i => f₂ ⟨i.1, _⟩)) +
              v₂ ((fun j => f₁ ⟨m₁ + j.1, _⟩) + (fun j => f₂ ⟨m₁ + j.1, _⟩)) = _
            rw [map_add, map_add]
            abel
          map_smul' := fun r f => by
            change v₁ (r • fun i => f ⟨i.1, _⟩) + v₂ (r • fun j => f ⟨m₁ + j.1, _⟩) = _
            rw [map_smul, map_smul, smul_add]
            rfl }
      refine ⟨m₁ + m₂, u, v, ?_⟩
      apply LinearMap.ext
      intro z
      have h1z : (fun i : Fin m₁ => u z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m₁ m₂)⟩) =
          u₁ z := by
        funext i
        simp [u, i.2]
      have h2z : (fun j : Fin m₂ => u z ⟨m₁ + j.1, Nat.add_lt_add_left j.2 m₁⟩) = u₂ z := by
        funext j
        have hnot : ¬ (m₁ + j.1 < m₁) := by omega
        simp [u, hnot]
      change v₁ (u₁ z) + v₂ (u₂ z) =
        v₁ (fun i => u z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m₁ m₂)⟩) +
        v₂ (fun j => u z ⟨m₁ + j.1, Nat.add_lt_add_left j.2 m₁⟩)
      rw [h1z, h2z]
    | smul b y _ ih =>
      rcases ih with ⟨m, u, v, rfl⟩
      exact ⟨m, u, b.comp v, by apply LinearMap.ext; intro z; rfl⟩
  obtain ⟨m, u, v, hvu⟩ := hfact 1 h1
  let uN : N →ₗ[A] (Fin m → A) := u.comp (LinearMap.inr A A N)
  let vN : (Fin m → A) →ₗ[A] N := (LinearMap.snd A A N).comp v
  have hsplit : vN.comp uN = LinearMap.id := by
    apply LinearMap.ext
    intro n
    change (v (u (0, n))).2 = n
    have hvun : (v.comp u) (0, n) = (1 : Module.End A (A × N)) (0, n) := by rw [← hvu]
    exact congrArg Prod.snd hvun
  exact hN (Module.Projective.of_split uN vN hsplit)

/-- Every `B`-linear map `(A →ₗ[A] A × N) →ₗ[B] B ⧸ idealA` is zero. -/
lemma subsingleton_hom_left_to_quot_idealA :
    let B := Module.End A (A × N)
    letI := homBMod A (A × N) A
    Subsingleton ((A →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N)) := by
  let B := Module.End A (A × N)
  let := homBMod A (A × N) A
  refine ⟨fun φ₁ φ₂ => ?_⟩
  suffices hzero : ∀ φ : (A →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N), φ = 0 by
    rw [hzero φ₁, hzero φ₂]
  intro φ
  apply LinearMap.ext
  intro g
  let bg : B := g.comp (LinearMap.fst A A N)
  have hg : g = (bg * idempA A N) • LinearMap.inl A A N := by
    apply LinearMap.ext
    intro a
    rfl
  rw [hg, map_smul]
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective (idealA A N) (φ (LinearMap.inl A A N))
  rw [← hx]
  change Submodule.Quotient.mk ((bg * idempA A N) * x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  have heAx : idempA A N * x ∈ idealA A N := Submodule.subset_span ⟨x, rfl⟩
  rw [mul_assoc]
  exact (idealA A N).smul_mem bg heAx

/-- Every `B`-linear map `((Fin r → A) →ₗ[A] A × N) →ₗ[B] B ⧸ idealA` is zero. -/
lemma subsingleton_hom_fin_left_to_quot_idealA (r : ℕ) :
    let B := Module.End A (A × N)
    letI := homBMod A (A × N) (Fin r → A)
    Subsingleton (((Fin r → A) →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N)) := by
  let B := Module.End A (A × N)
  let := homBMod A (A × N) (Fin r → A)
  let := homBMod A (A × N) A
  have hsubA := subsingleton_hom_left_to_quot_idealA A N
  let e := homBFinEquiv A (A × N) A r
  refine ⟨fun φ₁ φ₂ => ?_⟩
  suffices hzero : ∀ φ : ((Fin r → A) →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N), φ = 0 by
    rw [hzero φ₁, hzero φ₂]
  intro φ
  apply LinearMap.ext
  intro f
  have hf : f = ∑ i : Fin r, e.symm (Pi.single i (e f i)) := by
    rw [← map_sum]
    have hsum : (∑ i : Fin r, Pi.single (M := fun _ : Fin r => (A →ₗ[A] (A × N))) i (e f i)) =
        e f := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum, e.symm_apply_apply]
  rw [hf, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  let ψi : (A →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N) :=
    φ.comp (e.symm.toLinearMap.comp (LinearMap.single B (fun _ : Fin r => (A →ₗ[A] (A × N))) i))
  have hψi0 : ψi = 0 := Subsingleton.elim ψi 0
  exact LinearMap.congr_fun hψi0 (e f i)

/-- If `N` is not projective over `A`, then `Hom_B(Hom_A(N, A × N), B ⧸ idealA)` is nontrivial. -/
lemma nontrivial_hom_right_to_quot_idealA (hN : ¬ Module.Projective A N) :
    let B := Module.End A (A × N)
    letI := homBMod A (A × N) N
    Nontrivial ((N →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N)) := by
  let B := Module.End A (A × N)
  let := homBMod A (A × N) N
  let ψ : (N →ₗ[A] (A × N)) →ₗ[B] (B ⧸ idealA A N) :=
    { toFun := fun g => Submodule.Quotient.mk (g.comp (LinearMap.snd A A N))
      map_add' := fun g₁ g₂ => by
        change Submodule.Quotient.mk ((g₁ + g₂).comp (LinearMap.snd A A N)) =
          Submodule.Quotient.mk (g₁.comp (LinearMap.snd A A N)) +
          Submodule.Quotient.mk (g₂.comp (LinearMap.snd A A N))
        rw [← Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun b g => by
        change Submodule.Quotient.mk ((b.comp g).comp (LinearMap.snd A A N)) =
          b • Submodule.Quotient.mk (g.comp (LinearMap.snd A A N))
        rfl }
  refine ⟨⟨ψ, 0, ?_⟩⟩
  intro hψ0
  have hval : ψ (LinearMap.inr A A N) = 0 := LinearMap.congr_fun hψ0 (LinearMap.inr A A N)
  change Submodule.Quotient.mk (idempN A N) = 0 at hval
  rw [Submodule.Quotient.mk_eq_zero] at hval
  have heA : idempA A N ∈ idealA A N := Submodule.subset_span ⟨1, (mul_one _).symm⟩
  have h1 : (1 : B) ∈ idealA A N := by
    rw [← idempA_add_idempN A N]
    exact (idealA A N).add_mem heA hval
  exact one_not_mem_idealA A N hN h1

end TestModule

section FreeResolutionData

variable (A : Type) [Ring A] [IsNoetherianRing A]

/-- Stepwise finite free syzygy data `0 → K_{k+1} → F_k → K_k → 0` for `k < m` starting at `K_0 = N`. -/
structure FreeSyzygyChain (m : ℕ) (N : Type) [AddCommGroup N] [Module A N] where
  K : Fin (m + 1) → Type
  instAdd : ∀ i, AddCommGroup (K i)
  instMod : ∀ i, Module A (K i)
  instFin : ∀ i, Module.Finite A (K i)
  r : Fin m → ℕ
  p : (i : Fin m) →
    @LinearMap A A _ _ (RingHom.id A) (Fin (r i) → A) (K i.castSucc)
      _ (instAdd i.castSucc).toAddCommMonoid _ (instMod i.castSucc)
  p_surj : ∀ i, Function.Surjective (p i)
  ι : (i : Fin m) →
    @LinearMap A A _ _ (RingHom.id A) (K i.succ) (Fin (r i) → A)
      (instAdd i.succ).toAddCommMonoid _ (instMod i.succ) _
  ι_inj : ∀ i, Function.Injective (ι i)
  exact_step : ∀ i, LinearMap.ker (p i) = LinearMap.range (ι i)
  headEquiv : @LinearEquiv A A _ _ (RingHom.id A) (RingHom.id A) _ _
    (K 0) N (instAdd 0).toAddCommMonoid _ (instMod 0) _

/-- Build a finite free syzygy chain of arbitrary length `m` for any f.g. module over a
left-Noetherian ring. -/
lemma exists_freeSyzygyChain :
    ∀ (m : ℕ) (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
      Nonempty (FreeSyzygyChain A m N)
  | 0, N, _, _, _ => by
    refine ⟨{
      K := fun _ => N
      instAdd := fun _ => inferInstance
      instMod := fun _ => inferInstance
      instFin := fun _ => inferInstance
      r := fun i => Fin.elim0 i
      p := fun i => Fin.elim0 i
      p_surj := fun i => Fin.elim0 i
      ι := fun i => Fin.elim0 i
      ι_inj := fun i => Fin.elim0 i
      exact_step := fun i => Fin.elim0 i
      headEquiv := LinearEquiv.refl A N }⟩
  | m + 1, N, _, _, _ => by
    obtain ⟨r0, p0, hp0⟩ := exists_fin_surjective A N
    let K1 := LinearMap.ker p0
    have : IsNoetherian A (Fin r0 → A) := inferInstance
    have : Module.Finite A K1 := Module.Finite.iff_fg.2 (IsNoetherian.noetherian K1)
    obtain ⟨ch⟩ := exists_freeSyzygyChain m K1
    let := ch.instAdd
    let := ch.instMod
    let := ch.instFin
    refine ⟨{
      K := fun i => match i with
        | ⟨0, _⟩ => N
        | ⟨j + 1, hj⟩ => ch.K ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instAdd := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => ch.instAdd ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instMod := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => ch.instMod ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      instFin := fun i => match i with
        | ⟨0, _⟩ => inferInstance
        | ⟨j + 1, hj⟩ => ch.instFin ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      r := fun i => match i with
        | ⟨0, _⟩ => r0
        | ⟨j + 1, hj⟩ => ch.r ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      p := fun i => match i with
        | ⟨0, _⟩ => (p0 : (Fin r0 → A) →ₗ[A] N)
        | ⟨j + 1, hj⟩ => ch.p ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      p_surj := fun i => match i with
        | ⟨0, _⟩ => hp0
        | ⟨j + 1, hj⟩ => ch.p_surj ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      ι := fun i => match i with
        | ⟨0, _⟩ => ((K1.subtype.comp ch.headEquiv.toLinearMap) : ch.K 0 →ₗ[A] (Fin r0 → A))
        | ⟨j + 1, hj⟩ => ch.ι ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      ι_inj := fun i => match i with
        | ⟨0, _⟩ => Subtype.val_injective.comp ch.headEquiv.injective
        | ⟨j + 1, hj⟩ => ch.ι_inj ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      exact_step := fun i => match i with
        | ⟨0, _⟩ => by
          change LinearMap.ker p0 = LinearMap.range (K1.subtype.comp ch.headEquiv.toLinearMap)
          rw [LinearMap.range_comp, LinearMap.range_eq_top.2 ch.headEquiv.surjective,
            Submodule.map_top, Submodule.range_subtype]
        | ⟨j + 1, hj⟩ => ch.exact_step ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      headEquiv := LinearEquiv.refl A N }⟩

omit [IsNoetherianRing A] in
/-- Dimension shift along a free syzygy chain:
if `Ext_A^{k + j}(N, Z) = 0` for `j ≥ 1`, then `Ext_A^j(K_k, Z) = 0`. -/
lemma ext_syzygy_subsingleton {m : ℕ} {N Z : Type}
    [AddCommGroup N] [Module A N] [AddCommGroup Z] [Module A Z]
    [HasExt.{0} (ModuleCat.{0} A)]
    (ch : FreeSyzygyChain A m N) :
    letI := ch.instAdd
    letI := ch.instMod
    ∀ (k : ℕ) (hk : k ≤ m) (j : ℕ), 1 ≤ j →
      Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A Z) (k + j)) →
      Subsingleton (Ext.{0} (ModuleCat.of A (ch.K ⟨k, Nat.lt_succ_of_le hk⟩))
        (ModuleCat.of A Z) j) := by
  let := ch.instAdd
  let := ch.instMod
  intro k
  induction k with
  | zero =>
    intro hk j _ hN
    simp only [Nat.zero_add] at hN
    have e := extEquivLeft (R := A) ch.headEquiv Z j
    exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  | succ t ih =>
    intro hk j hj hN
    have ht : t ≤ m := Nat.le_of_succ_le hk
    have hlt : t < m := hk
    have hprev : Subsingleton (Ext.{0} (ModuleCat.of A (ch.K ⟨t, Nat.lt_succ_of_le ht⟩))
        (ModuleCat.of A Z) (j + 1)) := by
      apply ih ht (j + 1) (by omega)
      have heq : t + (j + 1) = t + 1 + j := by omega
      rw [heq]
      exact hN
    have hS := shortExact_of_exact (ch.ι ⟨t, hlt⟩) (ch.p ⟨t, hlt⟩)
      (ch.ι_inj ⟨t, hlt⟩) (ch.p_surj ⟨t, hlt⟩) (ch.exact_step ⟨t, hlt⟩)
    obtain ⟨j0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj)
    have hF : Subsingleton (Ext.{0} (ModuleCat.of A (Fin (ch.r ⟨t, hlt⟩) → A))
        (ModuleCat.of A Z) (j0 + 1)) :=
      ext_subsingleton_of_mod_projective j0
    exact ext_subsingleton_left_of_shortExact (ch.ι ⟨t, hlt⟩) (ch.p ⟨t, hlt⟩)
      (ch.exact_step ⟨t, hlt⟩) hS (j0 + 1) hF hprev

end FreeResolutionData

section LowerBoundProof

/-- Main lower bound step: for any `d ≥ 1` such that `Ext_A^j(N, N) = 0` for all `1 ≤ j < d`,
there is a finitely generated left `B`-module `Y` with `projDim B Y = d + 1`, so
`(d + 1 : ℕ∞) ≤ finitisticDim B`. -/
lemma succ_le_finitisticDim_of_ext_vanishing
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : ¬ Module.Projective A N)
    (d : ℕ) (hd : 1 ≤ d)
    (hvan : letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
            ∀ j : ℕ, 1 ≤ j → j < d →
              Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) j)) :
    ((d + 1 : ℕ) : ℕ∞) ≤ OMA.S_mo_259602.finitisticDim (Module.End A (A × N)) := by
  have : IsNoetherianRing A := isNoetherianRing_of_finite_alg K A
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  let : HasExt.{0} (ModuleCat.{0} (Module.End A (A × N))) :=
    hasExt_of_enoughProjectives.{0} (ModuleCat.{0} (Module.End A (A × N)))
  let M := A × N
  let B := Module.End A M
  let S := B ⧸ idealA A N
  obtain ⟨ch⟩ := exists_freeSyzygyChain A (d + 1) N
  let := ch.instAdd
  let := ch.instMod
  let := ch.instFin
  let F : Fin (d + 1) → Type := fun i => Fin (ch.r i) → A
  let g : (i : Fin d) → (F i.succ →ₗ[A] F i.castSucc) :=
    fun i => (ch.ι i.castSucc).comp (ch.p i.succ)
  let := fun i : Fin (d + 1) => homBMod A M (F i)
  let := homBMod A M (ch.K 0)
  let := homBMod A M N
  -- Exactness of `Hom_A(-, M)` at `F 0`: `ker (g 0)^* = range (p 0)^*`.
  have hexact_F0 :
      LinearMap.ker (homBPrecomp A M (g ⟨0, hd⟩)) =
      LinearMap.range (homBPrecomp A M (ch.p ⟨0, Nat.succ_pos d⟩)) := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      have hfι : f.comp (ch.ι ⟨0, Nat.succ_pos d⟩) = 0 := by
        apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := ch.p_surj ⟨1, Nat.succ_lt_succ hd⟩ x
        exact LinearMap.congr_fun hf y
      have hsub : LinearMap.ker (ch.p ⟨0, Nat.succ_pos d⟩) ≤ LinearMap.ker f := by
        intro v hv
        rw [ch.exact_step ⟨0, Nat.succ_pos d⟩] at hv
        obtain ⟨w, rfl⟩ := hv
        exact LinearMap.congr_fun hfι w
      let e := LinearMap.quotKerEquivOfSurjective (ch.p ⟨0, Nat.succ_pos d⟩)
        (ch.p_surj ⟨0, Nat.succ_pos d⟩)
      let h : ch.K 0 →ₗ[A] M :=
        (Submodule.liftQ (LinearMap.ker (ch.p ⟨0, Nat.succ_pos d⟩)) f hsub).comp e.symm.toLinearMap
      refine ⟨h, ?_⟩
      apply LinearMap.ext; intro v
      have hev : e.symm (ch.p ⟨0, Nat.succ_pos d⟩ v) = Submodule.Quotient.mk v := by
        apply e.injective
        rw [e.apply_symm_apply]
        rfl
      change Submodule.liftQ _ f hsub (e.symm (ch.p ⟨0, Nat.succ_pos d⟩ v)) = f v
      rw [hev]
      rfl
    · rintro ⟨h, rfl⟩
      apply LinearMap.ext; intro v
      change h (ch.p ⟨0, Nat.succ_pos d⟩
        (ch.ι ⟨0, Nat.succ_pos d⟩ (ch.p ⟨1, Nat.succ_lt_succ hd⟩ v))) = 0
      have h0 : ch.p ⟨0, Nat.succ_pos d⟩
          (ch.ι ⟨0, Nat.succ_pos d⟩ (ch.p ⟨1, Nat.succ_lt_succ hd⟩ v)) = 0 := by
        rw [← LinearMap.mem_ker, ch.exact_step ⟨0, Nat.succ_pos d⟩]
        exact ⟨_, rfl⟩
      rw [h0, map_zero]
  -- Exactness of `Hom_A(-, M)` at `F (t + 1)` for `t + 1 < d`.
  have hexact_mid : ∀ (t : ℕ) (ht : t + 1 < d),
      LinearMap.ker (homBPrecomp A M (g ⟨t + 1, ht⟩)) =
      LinearMap.range (homBPrecomp A M (g ⟨t, Nat.lt_of_succ_lt ht⟩)) := by
    intro t ht
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      have hfι : f.comp (ch.ι ⟨t + 1, Nat.lt_succ_of_lt ht⟩) = 0 := by
        apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := ch.p_surj ⟨t + 2, Nat.succ_lt_succ ht⟩ x
        exact LinearMap.congr_fun hf y
      have hsub : LinearMap.ker (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩) ≤ LinearMap.ker f := by
        intro v hv
        rw [ch.exact_step ⟨t + 1, Nat.lt_succ_of_lt ht⟩] at hv
        obtain ⟨w, rfl⟩ := hv
        exact LinearMap.congr_fun hfι w
      let e := LinearMap.quotKerEquivOfSurjective (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩)
        (ch.p_surj ⟨t + 1, Nat.lt_succ_of_lt ht⟩)
      let h : ch.K ⟨t + 1, by omega⟩ →ₗ[A] M :=
        (Submodule.liftQ (LinearMap.ker (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩)) f hsub).comp
          e.symm.toLinearMap
      have hhp : h.comp (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩) = f := by
        apply LinearMap.ext; intro v
        have hev : e.symm (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩ v) = Submodule.Quotient.mk v := by
          apply e.injective
          rw [e.apply_symm_apply]
          rfl
        change Submodule.liftQ _ f hsub (e.symm (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩ v)) = f v
        rw [hev]
        rfl
      have hExt1N : Subsingleton (Ext.{0} (ModuleCat.of A (ch.K ⟨t, by omega⟩))
          (ModuleCat.of A N) 1) :=
        ext_syzygy_subsingleton A ch t (by omega) 1 le_rfl (hvan (t + 1) (by omega) ht)
      have hExt1A : Subsingleton (Ext.{0} (ModuleCat.of A (ch.K ⟨t, by omega⟩))
          (ModuleCat.of A A) 1) :=
        ext_subsingleton_of_mod_injective 0
      have hExt1M : Subsingleton (Ext.{0} (ModuleCat.of A (ch.K ⟨t, by omega⟩))
          (ModuleCat.of A M) 1) := by
        let eR := extProdRightEquiv (R := A) (ch.K ⟨t, by omega⟩) A N 1
        exact ⟨fun a b => eR.injective (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
      have hSt := shortExact_of_exact (ch.ι ⟨t, by omega⟩) (ch.p ⟨t, by omega⟩)
        (ch.ι_inj ⟨t, by omega⟩) (ch.p_surj ⟨t, by omega⟩) (ch.exact_step ⟨t, by omega⟩)
      obtain ⟨φ, hφ⟩ := hom_surjective_of_ext1_subsingleton (ch.ι ⟨t, by omega⟩)
        (ch.p ⟨t, by omega⟩) (ch.exact_step ⟨t, by omega⟩) hSt hExt1M h
      refine ⟨φ, ?_⟩
      change φ.comp ((ch.ι ⟨t, by omega⟩).comp (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩)) = f
      rw [← LinearMap.comp_assoc, hφ, hhp]
    · rintro ⟨φ, rfl⟩
      apply LinearMap.ext; intro v
      change φ (ch.ι ⟨t, by omega⟩ (ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩
        (ch.ι ⟨t + 1, Nat.lt_succ_of_lt ht⟩ (ch.p ⟨t + 2, Nat.succ_lt_succ ht⟩ v)))) = 0
      have h0 : ch.p ⟨t + 1, Nat.lt_succ_of_lt ht⟩
          (ch.ι ⟨t + 1, Nat.lt_succ_of_lt ht⟩ (ch.p ⟨t + 2, Nat.succ_lt_succ ht⟩ v)) = 0 := by
        rw [← LinearMap.mem_ker, ch.exact_step ⟨t + 1, Nat.lt_succ_of_lt ht⟩]
        exact ⟨_, rfl⟩
      rw [h0, map_zero, map_zero]
  -- Walk left-to-right by induction on `k ≤ d`:
  -- For `k = 0`: `Y_0 := (F 0 →ₗ[A] M) ⧸ range (p 0)^*`.
  -- For `k = t + 1 ≤ d`: `Y_{t+1} := (F (t + 1) →ₗ[A] M) ⧸ range (g t)^*`.
  -- Inductively prove that for every `k ≤ d`, the quotient `Y_k` has:
  -- (a) `Module.Finite B Y_k`,
  -- (b) `projDim B Y_k ≤ k + 1`,
  -- (c) `Nontrivial (Ext_B^{k+1}(Y_k, S))`.
  have hstep : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ (Y : Type) (hAdd : AddCommGroup Y) (hMod : Module B Y),
        Module.Finite B Y ∧
        OMA.S_mo_259602.projDim B (ModuleCat.of B Y) ≤ ((k + 1 : ℕ) : ℕ∞) ∧
        Nontrivial (Ext.{0} (ModuleCat.of B Y) (ModuleCat.of B S) (k + 1)) ∧
        (∀ hlt : k < d,
          ∃ emb : Y →ₗ[B] (F ⟨k + 1, Nat.succ_lt_succ hlt⟩ →ₗ[A] M),
            Function.Injective emb ∧
            LinearMap.range emb = LinearMap.range (homBPrecomp A M (g ⟨k, hlt⟩))) := by
    intro k
    induction k with
    | zero =>
      intro _
      let p0Star : (ch.K 0 →ₗ[A] M) →ₗ[B] (F ⟨0, Nat.succ_pos d⟩ →ₗ[A] M) :=
        homBPrecomp A M (ch.p ⟨0, Nat.succ_pos d⟩)
      have hp0_inj : Function.Injective p0Star := by
        intro f₁ f₂ hfeq
        apply LinearMap.ext; intro x
        obtain ⟨y, rfl⟩ := ch.p_surj ⟨0, Nat.succ_pos d⟩ x
        exact LinearMap.congr_fun hfeq y
      let Y0 := (F ⟨0, Nat.succ_pos d⟩ →ₗ[A] M) ⧸ LinearMap.range p0Star
      have hF0_proj : Module.Projective B (F ⟨0, Nat.succ_pos d⟩ →ₗ[A] M) :=
        homB_fin_left_projective A A N (ch.r ⟨0, Nat.succ_pos d⟩)
      have hF0_fin : Module.Finite B (F ⟨0, Nat.succ_pos d⟩ →ₗ[A] M) :=
        homB_fin_left_finite A A N (ch.r ⟨0, Nat.succ_pos d⟩)
      have hY0_fin : Module.Finite B Y0 :=
        Module.Finite.of_surjective (LinearMap.range p0Star).mkQ (Submodule.mkQ_surjective _)
      have hK0_proj : Module.Projective B (ch.K 0 →ₗ[A] M) := by
        have : Module.Projective B (N →ₗ[A] M) := homB_right_projective A A N
        let eK : (ch.K 0 →ₗ[A] M) ≃ₗ[B] (N →ₗ[A] M) :=
          { toFun := fun f => f.comp ch.headEquiv.symm.toLinearMap
            invFun := fun f => f.comp ch.headEquiv.toLinearMap
            left_inv := fun f => by apply LinearMap.ext; intro x; simp
            right_inv := fun f => by apply LinearMap.ext; intro x; simp
            map_add' := fun f g => by apply LinearMap.ext; intro x; rfl
            map_smul' := fun b f => by apply LinearMap.ext; intro x; rfl }
        exact Module.Projective.of_equiv eK.symm
      have hS0 := shortExact_of_exact p0Star (LinearMap.range p0Star).mkQ hp0_inj
        (Submodule.mkQ_surjective _) (Submodule.ker_mkQ _)
      have hpd0 : OMA.S_mo_259602.projDim B (ModuleCat.of B Y0) ≤ ((1 : ℕ) : ℕ∞) := by
        have hpdK0 : OMA.S_mo_259602.projDim B (ModuleCat.of B (ch.K 0 →ₗ[A] M)) ≤ (0 : ℕ∞) := by
          rw [projDim_eq_zero_of_projective]
        exact projDim_le_succ_of_shortExact_proj B p0Star (LinearMap.range p0Star).mkQ
          (Submodule.ker_mkQ _) hS0 0 hpdK0
      have hF0_sub : Subsingleton (Ext.{0} (ModuleCat.of B (F ⟨0, Nat.succ_pos d⟩ →ₗ[A] M))
          (ModuleCat.of B S) 0) :=
        ext0_subsingleton_iff.2 (subsingleton_hom_fin_left_to_quot_idealA A N _)
      have hK0_nt : Nontrivial (Ext.{0} (ModuleCat.of B (ch.K 0 →ₗ[A] M)) (ModuleCat.of B S) 0) := by
        rw [ext0_nontrivial_iff]
        have hnt := nontrivial_hom_right_to_quot_idealA A N hN
        let eK : (ch.K 0 →ₗ[A] M) ≃ₗ[B] (N →ₗ[A] M) :=
          { toFun := fun f => f.comp ch.headEquiv.symm.toLinearMap
            invFun := fun f => f.comp ch.headEquiv.toLinearMap
            left_inv := fun f => by apply LinearMap.ext; intro x; simp
            right_inv := fun f => by apply LinearMap.ext; intro x; simp
            map_add' := fun f g => by apply LinearMap.ext; intro x; rfl
            map_smul' := fun b f => by apply LinearMap.ext; intro x; rfl }
        obtain ⟨ψ₁, ψ₂, hne⟩ := hnt
        refine ⟨⟨ψ₁.comp eK.toLinearMap, ψ₂.comp eK.toLinearMap, ?_⟩⟩
        intro heq
        apply hne
        apply LinearMap.ext; intro y
        have hy := LinearMap.congr_fun heq (eK.symm y)
        simpa using hy
      have hExt1 : Nontrivial (Ext.{0} (ModuleCat.of B Y0) (ModuleCat.of B S) 1) :=
        ext_nontrivial_right_of_shortExact p0Star (LinearMap.range p0Star).mkQ
          (Submodule.ker_mkQ _) hS0 0 hF0_sub hK0_nt
      refine ⟨Y0, inferInstance, inferInstance, hY0_fin, hpd0, hExt1, ?_⟩
      intro hlt
      let g0Star := homBPrecomp A M (g ⟨0, hlt⟩)
      have hker0 : LinearMap.range p0Star ≤ LinearMap.ker g0Star := le_of_eq hexact_F0.symm
      let emb : Y0 →ₗ[B] (F ⟨1, Nat.succ_lt_succ hlt⟩ →ₗ[A] M) :=
        Submodule.liftQ (LinearMap.range p0Star) g0Star hker0
      refine ⟨emb, ?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change g0Star f = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero]
        change f ∈ LinearMap.range (homBPrecomp A M (ch.p ⟨0, Nat.succ_pos d⟩))
        rw [← hexact_F0]
        exact hq
      · exact Submodule.range_liftQ (LinearMap.range p0Star) g0Star hker0
    | succ t ih =>
      intro hk
      have ht_lt : t < d := hk
      obtain ⟨Yt, hAddt, hModt, _, hpdt, hExtt, hemb⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨emb, hemb_inj, hemb_range⟩ := hemb ht_lt
      let idx : Fin d := ⟨t, ht_lt⟩
      let gtStar := homBPrecomp A M (g idx)
      let Ynext := (F idx.succ →ₗ[A] M) ⧸ LinearMap.range gtStar
      have hF_proj : Module.Projective B (F ⟨t + 1, Nat.succ_lt_succ ht_lt⟩ →ₗ[A] M) :=
        homB_fin_left_projective A A N (ch.r ⟨t + 1, Nat.succ_lt_succ ht_lt⟩)
      have hF_proj' : Module.Projective B (F idx.succ →ₗ[A] M) :=
        homB_fin_left_projective A A N (ch.r idx.succ)
      have hF_fin : Module.Finite B (F idx.succ →ₗ[A] M) :=
        homB_fin_left_finite A A N (ch.r idx.succ)
      have hYnext_fin : Module.Finite B Ynext :=
        Module.Finite.of_surjective (LinearMap.range gtStar).mkQ (Submodule.mkQ_surjective _)
      have hker_eq : LinearMap.ker (LinearMap.range gtStar).mkQ = LinearMap.range emb := by
        rw [Submodule.ker_mkQ, hemb_range]
      have hSnext := shortExact_of_exact emb (LinearMap.range gtStar).mkQ hemb_inj
        (Submodule.mkQ_surjective _) hker_eq
      have hpd_next : OMA.S_mo_259602.projDim B (ModuleCat.of B Ynext) ≤ ((t + 2 : ℕ) : ℕ∞) :=
        projDim_le_succ_of_shortExact_proj B emb (LinearMap.range gtStar).mkQ
          hker_eq hSnext (t + 1) hpdt
      have hF_sub : Subsingleton (Ext.{0} (ModuleCat.of B (F idx.succ →ₗ[A] M))
          (ModuleCat.of B S) (t + 1)) :=
        ext_subsingleton_of_mod_projective t
      have hExt_next : Nontrivial (Ext.{0} (ModuleCat.of B Ynext) (ModuleCat.of B S) (t + 2)) :=
        ext_nontrivial_right_of_shortExact emb (LinearMap.range gtStar).mkQ
          hker_eq hSnext (t + 1) hF_sub hExtt
      refine ⟨Ynext, inferInstance, inferInstance, hYnext_fin, hpd_next, hExt_next, ?_⟩
      intro hlt_next
      let gNextStar := homBPrecomp A M (g ⟨t + 1, hlt_next⟩)
      have hker_next : LinearMap.range gtStar ≤ LinearMap.ker gNextStar :=
        le_of_eq (hexact_mid t hlt_next).symm
      let embNext : Ynext →ₗ[B] (F ⟨t + 2, Nat.succ_lt_succ hlt_next⟩ →ₗ[A] M) :=
        Submodule.liftQ (LinearMap.range gtStar) gNextStar hker_next
      refine ⟨embNext, ?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change gNextStar f = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero]
        change f ∈ LinearMap.range (homBPrecomp A M (g idx))
        rw [← hexact_mid t hlt_next]
        exact hq
      · exact Submodule.range_liftQ (LinearMap.range gtStar) gNextStar hker_next
  -- Specialize `hstep` to `k = d`!
  obtain ⟨Yd, hAddd, hModd, hfind, hpd_le, hExtd, _⟩ := hstep d le_rfl
  have hpd_lt_top : OMA.S_mo_259602.projDim B (ModuleCat.of B Yd) < ⊤ :=
    lt_of_le_of_lt hpd_le (WithTop.coe_lt_top (d + 1))
  have hpd_ge : ((d + 1 : ℕ) : ℕ∞) ≤ OMA.S_mo_259602.projDim B (ModuleCat.of B Yd) :=
    le_projDim_of_nontrivial_ext B (ModuleCat.of B Yd) (ModuleCat.of B S) (d + 1) hExtd
  refine le_trans hpd_ge ?_
  unfold OMA.S_mo_259602.finitisticDim
  exact le_iSup_of_le Yd
    (le_iSup_of_le hAddd
      (le_iSup_of_le hModd
        (le_iSup_of_le hfind
          (le_iSup_of_le hpd_lt_top le_rfl))))

/-- Complete lower bound: `domDimEnd A (A × N) ≤ finitisticDim (Module.End A (A × N))`. -/
theorem domDimEnd_le_finitisticDim
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hN : ¬ Module.Projective A N) :
    OMA.S_mo_259602.domDimEnd A (A × N) ≤
    OMA.S_mo_259602.finitisticDim (Module.End A (A × N)) := by
  classical
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  let S : Set ℕ∞ := {i : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ i = (k : ℕ∞) ∧
    Nontrivial (Ext.{0} (ModuleCat.of A (A × N)) (ModuleCat.of A (A × N)) k)}
  change sInf S + 1 ≤ OMA.S_mo_259602.finitisticDim (Module.End A (A × N))
  let P : ℕ → Prop := fun k =>
    1 ≤ k ∧ Nontrivial (Ext.{0} (ModuleCat.of A (A × N)) (ModuleCat.of A (A × N)) k)
  by_cases hex : ∃ k : ℕ, P k
  · let d := Nat.find hex
    have hdP : P d := Nat.find_spec hex
    have hsInf_le : sInf S ≤ (d : ℕ∞) := sInf_le ⟨d, hdP.1, rfl, hdP.2⟩
    have hvan : ∀ j : ℕ, 1 ≤ j → j < d →
        Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) j) := by
      intro j hj1 hjd
      have hnotP : ¬ P j := Nat.find_min hex hjd
      rw [← not_nontrivial_iff_subsingleton]
      intro hntN
      apply hnotP
      exact ⟨hj1, (ext_prod_self_nontrivial_iff (R := A) N hj1).2 hntN⟩
    have hbound := succ_le_finitisticDim_of_ext_vanishing K A N hN d hdP.1 hvan
    have hstep : sInf S + 1 ≤ ((d + 1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add hsInf_le le_rfl
    exact le_trans hstep hbound
  · have hSempty : S = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk1, rfl, hnt⟩
      exact hex ⟨k, hk1, hnt⟩
    rw [hSempty, sInf_empty, top_add, top_le_iff]
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    have hvan : ∀ j : ℕ, 1 ≤ j → j < m + 1 →
        Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) j) := by
      intro j hj1 _
      rw [← not_nontrivial_iff_subsingleton]
      intro hntN
      exact hex ⟨j, hj1, (ext_prod_self_nontrivial_iff (R := A) N hj1).2 hntN⟩
    have hbound := succ_le_finitisticDim_of_ext_vanishing K A N hN (m + 1) (by omega) hvan
    rw [← hm] at hbound
    have hbad : m + 2 ≤ m := by exact_mod_cast hbound
    omega

end LowerBoundProof

-- ===== MO259602/UpperBound.lean =====
/-!
# Upper Bound `finitisticDim (Module.End A (A × N)) ≤ domDimEnd A (A × N)` for MO 259602

Let `M = A × N`, `B = Module.End A M`. When `domDimEnd A M = d + 1 < ⊤` (`d ≥ 1`,
`Ext_A^j(N, N) = 0` for `1 ≤ j < d`, `Ext_A^d(N, N) ≠ 0`), we show no finitely generated
left `B`-module `X` can have finite projective dimension `k ≥ d + 2`:
1. Yoneda equivalence `Hom_A(-, M) : add(M)^{op} ≃ proj(B)` lifts a length-`k` f.g. projective
   resolution `0 → Q_k → ... → Q_0 → X → 0` (with non-split `Q_k → Q_{k-1}`) to a sequence
   `M_0 --f_0--> M_1 --> ... --f_{k-1}--> M_k → 0` in `add(M)` with non-split `f_{k-1}`.
2. Because `A` is a self-injective cogenerator, exactness of `Hom_A(-, M)` forces exactness
   of `M_0 → M_1 → ... → M_k → 0` in `mod-A`.
3. Dimension shifting along `0 → im(f_{i-1}) → M_i → im(f_i) → 0` using `k ≥ d + 2` proves
   `extPrecomp f_{k-1} N d` is injective.
4. Decomposing `M_k ≃ P × (Fin b → N)` and inducting on `b` using radical nilpotency
   `prod_nonunits_eq_zero` and commuting idempotents forces `f_{k-1}` to split, contradiction!
-/



section Yoneda

variable (A M : Type) [Ring A] [AddCommGroup M] [Module A M]

/-- Every `B`-linear map `Hom_A(Fin s → M, M) →ₗ[B] Hom_A(U, M)` is `homBPrecomp A M f`
for some `A`-linear map `f : U →ₗ[A] (Fin s → M)`. -/
lemma yoneda_lift_fin {U : Type} [AddCommGroup U] [Module A U] (s : ℕ)
    (Φ : @LinearMap (Module.End A M) (Module.End A M) _ _ (RingHom.id _)
      ((Fin s → M) →ₗ[A] M) (U →ₗ[A] M) _ _ (homBMod A M (Fin s → M)) (homBMod A M U)) :
    ∃ f : U →ₗ[A] (Fin s → M), Φ = homBPrecomp A M f := by
  let f : U →ₗ[A] (Fin s → M) :=
    { toFun := fun u i => Φ (LinearMap.proj (R := A) (φ := fun _ : Fin s => M) i) u
      map_add' := fun u₁ u₂ => by funext i; exact map_add _ u₁ u₂
      map_smul' := fun a u => by funext i; exact map_smul _ a u }
  refine ⟨f, ?_⟩
  let := homBMod A M (Fin s → M)
  let := homBMod A M U
  apply LinearMap.ext
  intro g
  have hg : g = ∑ i : Fin s,
      (g.comp (LinearMap.single A (fun _ : Fin s => M) i)) •
        LinearMap.proj (R := A) (φ := fun _ : Fin s => M) i := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    have hterm : ∀ i : Fin s,
        ((g.comp (LinearMap.single A (fun _ : Fin s => M) i)) •
          LinearMap.proj (R := A) (φ := fun _ : Fin s => M) i) x =
        g (Pi.single i (x i)) := fun i => rfl
    simp_rw [hterm]
    rw [← map_sum]
    congr 1
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hg]
  rw [map_sum]
  apply LinearMap.ext
  intro u
  rw [LinearMap.sum_apply]
  have hterm2 : ∀ i : Fin s,
      (Φ ((g.comp (LinearMap.single A (fun _ : Fin s => M) i)) •
        LinearMap.proj (R := A) (φ := fun _ : Fin s => M) i)) u =
      g (Pi.single i (f u i)) := by
    intro i
    rw [map_smul]
    rfl
  simp_rw [hterm2]
  rw [← map_sum]
  change g (∑ i : Fin s, Pi.single i (f u i)) = g (f u)
  congr 1
  funext j
  simp [Pi.single_apply]

/-- Uniqueness for `homBPrecomp A M` when the target `V` embeds into `Fin s → M`. -/
lemma yoneda_hom_unique {U V : Type} [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V]
    {s : ℕ} (ιV : V →ₗ[A] (Fin s → M)) (hιV : Function.Injective ιV)
    {f₁ f₂ : U →ₗ[A] V}
    (heq : homBPrecomp A M f₁ = homBPrecomp A M f₂) :
    f₁ = f₂ := by
  apply LinearMap.ext
  intro u
  apply hιV
  funext i
  let h : V →ₗ[A] M := (LinearMap.proj (R := A) (φ := fun _ : Fin s => M) i).comp ιV
  have hh := LinearMap.congr_fun heq h
  exact LinearMap.congr_fun hh u

/-- Fullness of `Hom_A(-, M)` whenever `V` is a direct summand of `Fin s → M`. -/
lemma yoneda_lift_summand {U V : Type} [AddCommGroup U] [Module A U]
    [AddCommGroup V] [Module A V]
    {s : ℕ} (ιV : V →ₗ[A] (Fin s → M)) (πV : (Fin s → M) →ₗ[A] V)
    (hsplit : πV.comp ιV = LinearMap.id)
    (Φ : @LinearMap (Module.End A M) (Module.End A M) _ _ (RingHom.id _)
      (V →ₗ[A] M) (U →ₗ[A] M) _ _ (homBMod A M V) (homBMod A M U)) :
    ∃ f : U →ₗ[A] V, Φ = homBPrecomp A M f := by
  let := homBMod A M (Fin s → M)
  let := homBMod A M V
  let := homBMod A M U
  let Φ' : ((Fin s → M) →ₗ[A] M) →ₗ[Module.End A M] (U →ₗ[A] M) :=
    Φ.comp (homBPrecomp A M ιV)
  obtain ⟨f', hf'⟩ := yoneda_lift_fin A M s Φ'
  refine ⟨πV.comp f', ?_⟩
  apply LinearMap.ext
  intro h
  have hcomp : (h.comp πV).comp ιV = h := by
    rw [LinearMap.comp_assoc, hsplit, LinearMap.comp_id]
  have h1 : Φ h = Φ' (h.comp πV) := by
    change Φ h = Φ ((h.comp πV).comp ιV)
    rw [hcomp]
  rw [h1, hf']
  apply LinearMap.ext
  intro u
  rfl

/-- Essential surjectivity: every finitely generated projective left `B`-module `Q` is
isomorphic to `Hom_A(U, M)` for a direct summand `U` of some `Fin r → M`. -/
lemma yoneda_lift_proj {Q : Type} [AddCommGroup Q] [Module (Module.End A M) Q]
    [Module.Projective (Module.End A M) Q] [Module.Finite (Module.End A M) Q] :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module A U) (r : ℕ)
      (ιU : U →ₗ[A] (Fin r → M)) (πU : (Fin r → M) →ₗ[A] U),
      πU.comp ιU = LinearMap.id ∧
      Nonempty (@LinearEquiv (Module.End A M) (Module.End A M) _ _ (RingHom.id _) (RingHom.id _) _ _
        Q (U →ₗ[A] M) _ _ _ (homBMod A M U)) := by
  let B := Module.End A M
  obtain ⟨r, π, hπ⟩ := exists_fin_surjective B Q
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hπσ : π.comp σ = LinearMap.id := hσ
  let := homBMod A M (Fin r → M)
  let := homBMod A M M
  let eFin : ((Fin r → M) →ₗ[A] M) ≃ₗ[B] (Fin r → B) := homBFinEquiv A M M r
  let E : Module.End B (Fin r → B) := σ.comp π
  have hEE : E.comp E = E := by
    apply LinearMap.ext; intro x
    change σ (π (σ (π x))) = σ (π x)
    have hpx : π (σ (π x)) = π x := LinearMap.congr_fun hπσ (π x)
    rw [hpx]
  let E' : ((Fin r → M) →ₗ[A] M) →ₗ[B] ((Fin r → M) →ₗ[A] M) :=
    eFin.symm.toLinearMap.comp (E.comp eFin.toLinearMap)
  have hE'E' : E'.comp E' = E' := by
    apply LinearMap.ext; intro f
    change eFin.symm (E (eFin (eFin.symm (E (eFin f))))) = eFin.symm (E (eFin f))
    rw [eFin.apply_symm_apply]
    have hEf : E (E (eFin f)) = E (eFin f) := LinearMap.congr_fun hEE (eFin f)
    rw [hEf]
  obtain ⟨e, he⟩ := yoneda_lift_fin A M r E'
  have hee : e.comp e = e := by
    apply yoneda_hom_unique A M LinearMap.id Function.injective_id
    have hcomp : homBPrecomp A M (e.comp e) = (homBPrecomp A M e).comp (homBPrecomp A M e) := by
      apply LinearMap.ext; intro g; apply LinearMap.ext; intro x; rfl
    rw [hcomp, ← he, hE'E']
  let U := LinearMap.range e
  let ιU : U →ₗ[A] (Fin r → M) := U.subtype
  let πU : (Fin r → M) →ₗ[A] U := LinearMap.codRestrict U e (fun x => ⟨x, rfl⟩)
  have hsplit : πU.comp ιU = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨y, x, rfl⟩
    apply Subtype.ext
    exact LinearMap.congr_fun hee x
  have hιπ : ιU.comp πU = e := by
    apply LinearMap.ext; intro x; rfl
  let := homBMod A M U
  let fwd : Q →ₗ[B] (U →ₗ[A] M) :=
    (homBPrecomp A M ιU).comp (eFin.symm.toLinearMap.comp σ)
  let bwd : (U →ₗ[A] M) →ₗ[B] Q :=
    π.comp (eFin.toLinearMap.comp (homBPrecomp A M πU))
  refine ⟨U, inferInstance, inferInstance, r, ιU, πU, hsplit, ⟨{
    toFun := fwd
    invFun := bwd
    left_inv := fun q => by
      change π (eFin (((eFin.symm (σ q)).comp ιU).comp πU)) = q
      rw [LinearMap.comp_assoc, hιπ]
      have h1 : (eFin.symm (σ q)).comp e = E' (eFin.symm (σ q)) := by
        exact (LinearMap.congr_fun he (eFin.symm (σ q))).symm
      rw [h1]
      change π (eFin (eFin.symm (σ (π (eFin (eFin.symm (σ q))))))) = q
      rw [eFin.apply_symm_apply, eFin.apply_symm_apply]
      have h2 : π (σ q) = q := LinearMap.congr_fun hπσ q
      rw [h2, h2]
    right_inv := fun h => by
      change (eFin.symm (σ (π (eFin (h.comp πU))))).comp ιU = h
      have h1 : eFin.symm (σ (π (eFin (h.comp πU)))) = E' (h.comp πU) := rfl
      rw [h1, he]
      change ((h.comp πU).comp e).comp ιU = h
      rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
      have h2 : e.comp ιU = ιU := by
        apply LinearMap.ext
        rintro ⟨y, x, rfl⟩
        exact LinearMap.congr_fun hee x
      rw [h2, hsplit, LinearMap.comp_id]
    map_add' := map_add fwd
    map_smul' := map_smul fwd }⟩⟩

end Yoneda

section CogeneratorExactness

/-- If `Hom_A(f, A × N)` is injective, then `f : U →ₗ[A] V` is surjective (for f.g. `V`). -/
lemma surjective_of_homBPrecomp_injective
    (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A] [Module.Injective A A]
    {N U V : Type} [AddCommGroup N] [Module A N]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V] [Module.Finite A V]
    (f : U →ₗ[A] V)
    (hinj : Function.Injective (homBPrecomp A (A × N) f)) :
    Function.Surjective f := by
  by_contra hnsurj
  have hne_top : LinearMap.range f ≠ ⊤ := by
    intro htop
    apply hnsurj
    intro v
    have hv : v ∈ LinearMap.range f := by rw [htop]; trivial
    exact hv
  let Q := V ⧸ LinearMap.range f
  have : Nontrivial Q := Submodule.Quotient.nontrivial_iff.2 hne_top
  have : Module.Finite A Q :=
    Module.Finite.of_surjective (LinearMap.range f).mkQ (Submodule.mkQ_surjective _)
  obtain ⟨φ, hφ⟩ := exists_nonzero_hom_to_ring K A (Z := Q)
  let ψ : V →ₗ[A] (A × N) := (LinearMap.inl A A N).comp (φ.comp (LinearMap.range f).mkQ)
  have hψf : homBPrecomp A (A × N) f ψ = homBPrecomp A (A × N) f 0 := by
    apply LinearMap.ext; intro u
    change (φ ((LinearMap.range f).mkQ (f u)), 0) = (0, 0)
    have hmk : (LinearMap.range f).mkQ (f u) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨u, rfl⟩
    rw [hmk, map_zero]
  have hψ0 : ψ = 0 := hinj hψf
  apply hφ
  apply LinearMap.ext; intro q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hv0 : ψ v = 0 := LinearMap.congr_fun hψ0 v
  exact congrArg Prod.fst hv0

/-- If `ker (f_1^*) = range (f_2^*)` on `Hom_A(-, A × N)` and `f_2 ∘ f_1 = 0`, then
`ker f_2 = range f_1` (for f.g. `V`). -/
lemma exact_of_homBPrecomp_exact
    (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A] [Module.Injective A A]
    {N U V W : Type} [AddCommGroup N] [Module A N]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V] [Module.Finite A V]
    [AddCommGroup W] [Module A W]
    (f₁ : U →ₗ[A] V) (f₂ : V →ₗ[A] W)
    (hcomp : f₂.comp f₁ = 0)
    (hexact : LinearMap.ker (homBPrecomp A (A × N) f₁) =
              LinearMap.range (homBPrecomp A (A × N) f₂)) :
    LinearMap.ker f₂ = LinearMap.range f₁ := by
  have : IsNoetherianRing A := isNoetherianRing_of_finite_alg K A
  apply le_antisymm
  · by_contra hnot
    let Ksub := LinearMap.ker f₂
    let Rsub := LinearMap.range f₁
    have hRleK : Rsub ≤ Ksub := by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hcomp u
    let Rcomap : Submodule A Ksub := Rsub.comap Ksub.subtype
    have hRne : Rcomap ≠ ⊤ := by
      intro htop
      apply hnot
      intro v hv
      have hmem : (⟨v, hv⟩ : Ksub) ∈ Rcomap := by rw [htop]; trivial
      exact hmem
    let H := Ksub ⧸ Rcomap
    have : Nontrivial H := Submodule.Quotient.nontrivial_iff.2 hRne
    have : IsNoetherian A V := isNoetherian_of_isNoetherianRing_of_finite A V
    have : Module.Finite A Ksub := Module.Finite.iff_fg.2 (IsNoetherian.noetherian Ksub)
    have : Module.Finite A H := Module.Finite.of_surjective Rcomap.mkQ (Submodule.mkQ_surjective _)
    obtain ⟨φ₀, hφ₀⟩ := exists_nonzero_hom_to_ring K A (Z := H)
    let φ₁ : Ksub →ₗ[A] A := φ₀.comp Rcomap.mkQ
    obtain ⟨φ, hφ⟩ := Module.Injective.out Ksub.subtype Subtype.val_injective φ₁
    let ψ : V →ₗ[A] (A × N) := (LinearMap.inl A A N).comp φ
    have hψker : ψ ∈ LinearMap.ker (homBPrecomp A (A × N) f₁) := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro u
      change (φ (f₁ u), 0) = (0, 0)
      have hfuK : f₁ u ∈ Ksub := hRleK ⟨u, rfl⟩
      have h1 : φ (Ksub.subtype ⟨f₁ u, hfuK⟩) = φ₁ ⟨f₁ u, hfuK⟩ := hφ ⟨f₁ u, hfuK⟩
      have h2 : Rcomap.mkQ ⟨f₁ u, hfuK⟩ = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨u, rfl⟩
      change (φ (Ksub.subtype ⟨f₁ u, hfuK⟩), 0) = (0, 0)
      rw [h1]
      change (φ₀ (Rcomap.mkQ ⟨f₁ u, hfuK⟩), 0) = (0, 0)
      rw [h2, map_zero]
    rw [hexact] at hψker
    obtain ⟨η, hη⟩ := hψker
    apply hφ₀
    apply LinearMap.ext; intro q
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hψv : ψ v = η (f₂ v) := (LinearMap.congr_fun hη v).symm
    have hv0 : f₂ v = 0 := hv
    rw [hv0, map_zero] at hψv
    have hφv : φ v = 0 := congrArg Prod.fst hψv
    have h1 : φ (Ksub.subtype ⟨v, hv⟩) = φ₁ ⟨v, hv⟩ := hφ ⟨v, hv⟩
    exact h1.symm.trans hφv
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun hcomp u

end CogeneratorExactness

section SplittingCriterion

/-- If `U` is a direct summand of `Fin r → A × N`, `P₂` is projective, `g : U → P₂ × (Fin b → N)`
is surjective, and `extPrecomp g N d` is injective (`d ≥ 1`, `Ext_A^d(N, N)` nontrivial, `N`
indecomposable), then `g` splits. -/
lemma split_of_surj_and_ext_inj
    (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    {N : Type} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hInd : OMA.S_mo_259602.IsIndecomposable A N)
    [HasExt.{0} (ModuleCat.{0} A)]
    (d : ℕ) (hd : 1 ≤ d)
    (hExtN : Nontrivial (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) d)) :
    ∀ (b : ℕ) (U : Type) [AddCommGroup U] [Module A U]
      (r : ℕ) (ιU : U →ₗ[A] (Fin r → A × N)) (πU : (Fin r → A × N) →ₗ[A] U),
      πU.comp ιU = LinearMap.id →
      ∀ (P₂ : Type) [AddCommGroup P₂] [Module A P₂] [Module.Projective A P₂]
        (g : U →ₗ[A] (P₂ × (Fin b → N))),
        Function.Surjective g →
        Function.Injective (extPrecomp g N d) →
        ∃ s : (P₂ × (Fin b → N)) →ₗ[A] U, g.comp s = LinearMap.id := by
  classical
  intro b
  induction b with
  | zero =>
    intro U _ _ _ _ _ _ P₂ _ _ _ g hgsurj _
    have hFin0 : Module.Projective A (Fin 0 → N) :=
      Module.Projective.of_split (0 : (Fin 0 → N) →ₗ[A] A) (0 : A →ₗ[A] (Fin 0 → N)) (by
        apply LinearMap.ext; intro f; funext i; exact Fin.elim0 i)
    have : Module.Projective A (P₂ × (Fin 0 → N)) := inferInstance
    exact Module.projective_lifting_property g LinearMap.id hgsurj
  | succ b' ih =>
    intro U _ _ r ιU πU hsplitU P₂ _ _ _ g hgsurj hginj
    have : IsNoetherianRing A := isNoetherianRing_of_finite_alg K A
    have hπUsurj : Function.Surjective πU := fun u =>
      ⟨ιU u, LinearMap.congr_fun hsplitU u⟩
    have : Module.Finite A U := Module.Finite.of_surjective πU hπUsurj
    obtain ⟨P₁, _, _, hP₁proj, _, c, ⟨eU⟩⟩ :=
      exists_proj_prod_fin_of_summand K A hInd r ιU πU hsplitU
    let g1 : (P₁ × (Fin c → N)) →ₗ[A] (P₂ × (Fin (b' + 1) → N)) := g.comp eU.symm.toLinearMap
    let block : Fin c → Fin (b' + 1) → Module.End A N := fun i j =>
      (LinearMap.proj (R := A) (φ := fun _ : Fin (b' + 1) => N) j).comp
        ((LinearMap.snd A P₂ (Fin (b' + 1) → N)).comp
          (g1.comp ((LinearMap.inr A P₁ (Fin c → N)).comp
            (LinearMap.single A (fun _ : Fin c => N) i))))
    by_cases hunit : ∃ (i₀ : Fin c) (j₀ : Fin (b' + 1)), IsUnit (block i₀ j₀)
    · -- Subcase 2: some `(N → N)` block is an isomorphism; split off a copy of `N`!
      rcases hunit with ⟨i₀, j₀, ⟨u, hu⟩⟩
      let uInv : Module.End A N := (u⁻¹ : (Module.End A N)ˣ)
      have hu_comp : (block i₀ j₀).comp uInv = LinearMap.id := by
        apply LinearMap.ext; intro x
        rw [← hu]
        change ((u : Module.End A N) * (u⁻¹ : (Module.End A N)ˣ)) x = x
        simp
      let ι₁ : N →ₗ[A] U :=
        eU.symm.toLinearMap.comp ((LinearMap.inr A P₁ (Fin c → N)).comp
          (LinearMap.single A (fun _ : Fin c => N) i₀))
      let π₂ : (P₂ × (Fin (b' + 1) → N)) →ₗ[A] N :=
        (LinearMap.proj (R := A) (φ := fun _ : Fin (b' + 1) => N) j₀).comp
          (LinearMap.snd A P₂ (Fin (b' + 1) → N))
      have hπ₂gι₁ : π₂.comp (g.comp ι₁) = block i₀ j₀ := by
        apply LinearMap.ext; intro x; rfl
      let α : N →ₗ[A] U := ι₁.comp uInv
      have hβgα : π₂.comp (g.comp α) = LinearMap.id := by
        have h1 : π₂.comp (g.comp α) = (π₂.comp (g.comp ι₁)).comp uInv := by
          apply LinearMap.ext; intro x; rfl
        rw [h1, hπ₂gι₁, hu_comp]
      -- Commuting idempotents `p₁ = α ∘ π₂ ∘ g` on `U` and `p₂ = g ∘ α ∘ π₂` on target.
      let p₁ : Module.End A U := α.comp (π₂.comp g)
      let p₂ : Module.End A (P₂ × (Fin (b' + 1) → N)) := (g.comp α).comp π₂
      have hp₁p₁ : p₁.comp p₁ = p₁ := by
        apply LinearMap.ext; intro x
        change α (π₂ (g (α (π₂ (g x))))) = α (π₂ (g x))
        have h1 : π₂ (g (α (π₂ (g x)))) = π₂ (g x) := LinearMap.congr_fun hβgα (π₂ (g x))
        rw [h1]
      have hp₂p₂ : p₂.comp p₂ = p₂ := by
        apply LinearMap.ext; intro y
        change g (α (π₂ (g (α (π₂ y))))) = g (α (π₂ y))
        have h1 : π₂ (g (α (π₂ y))) = π₂ y := LinearMap.congr_fun hβgα (π₂ y)
        rw [h1]
      have hgp : g.comp p₁ = p₂.comp g := by
        apply LinearMap.ext; intro x; rfl
      -- `ker p₁` is a direct summand of `U`, hence of `Fin r → A × N`.
      let K₁ := LinearMap.ker p₁
      let K₂ := LinearMap.ker p₂
      let q₁ : U →ₗ[A] K₁ := LinearMap.codRestrict K₁ (LinearMap.id - p₁) (fun x => by
        rw [LinearMap.mem_ker]
        change p₁ (x - p₁ x) = 0
        rw [map_sub]
        have h1 : p₁ (p₁ x) = p₁ x := LinearMap.congr_fun hp₁p₁ x
        rw [h1, sub_self])
      have hq₁_split : q₁.comp K₁.subtype = LinearMap.id := by
        apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
        change x - p₁ x = x
        have hx0 : p₁ x = 0 := hx
        rw [hx0, sub_zero]
      let ιK₁ : K₁ →ₗ[A] (Fin r → A × N) := ιU.comp K₁.subtype
      let πK₁ : (Fin r → A × N) →ₗ[A] K₁ := q₁.comp πU
      have hsplitK₁ : πK₁.comp ιK₁ = LinearMap.id := by
        apply LinearMap.ext; intro x
        change q₁ (πU (ιU (K₁.subtype x))) = x
        have h1 : πU (ιU (K₁.subtype x)) = K₁.subtype x :=
          LinearMap.congr_fun hsplitU (K₁.subtype x)
        rw [h1]
        exact LinearMap.congr_fun hq₁_split x
      -- `K₂ = ker p₂ = ker π₂ ≃ₗ[A] P₂ × (Fin b' → N)`.
      have hK₂_eq : K₂ = LinearMap.ker π₂ := by
        ext y
        simp only [K₂, LinearMap.mem_ker]
        constructor
        · intro hy
          have h1 : π₂ (g (α (π₂ y))) = π₂ y := LinearMap.congr_fun hβgα (π₂ y)
          rw [← h1]
          have hy0 : g (α (π₂ y)) = 0 := hy
          rw [hy0, map_zero]
        · intro hy
          change g (α (π₂ y)) = 0
          rw [hy, map_zero, map_zero]
      let eK₂ : K₂ ≃ₗ[A] (P₂ × (Fin b' → N)) :=
        { toFun := fun ⟨y, _⟩ => (y.1, Fin.removeNth j₀ y.2)
          invFun := fun z =>
            ⟨(z.1, Fin.insertNth (α := fun _ : Fin (b' + 1) => N) j₀ 0 z.2), by
              rw [hK₂_eq, LinearMap.mem_ker]
              change Fin.insertNth (α := fun _ : Fin (b' + 1) => N) j₀ 0 z.2 j₀ = 0
              exact Fin.insertNth_apply_same (α := fun _ : Fin (b' + 1) => N) j₀ 0 z.2⟩
          left_inv := fun ⟨⟨x, f⟩, hf⟩ => by
            apply Subtype.ext
            dsimp only
            refine Prod.ext rfl ?_
            have hfj0 : f j₀ = 0 := by
              rw [hK₂_eq, LinearMap.mem_ker] at hf
              exact hf
            funext j
            dsimp only
            by_cases hj : j = j₀
            · subst hj
              rw [Fin.insertNth_apply_same, hfj0]
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
              rw [Fin.insertNth_apply_succAbove]
              rfl
          right_inv := fun ⟨x, h⟩ => by
            dsimp only
            refine Prod.ext rfl ?_
            funext i
            exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (b' + 1) => N) j₀ 0 h i
          map_add' := fun ⟨y₁, _⟩ ⟨y₂, _⟩ => by
            apply Prod.ext rfl
            funext i; rfl
          map_smul' := fun a ⟨y, _⟩ => by
            apply Prod.ext rfl
            funext i; rfl }
      -- Restrict `g` to `gK : K₁ →ₗ[A] K₂` and transport to `g' : K₁ →ₗ[A] P₂ × (Fin b' → N)`.
      let gK : K₁ →ₗ[A] K₂ := LinearMap.codRestrict K₂ (g.comp K₁.subtype) (fun ⟨x, hx⟩ => by
        rw [LinearMap.mem_ker]
        change p₂ (g x) = 0
        have h1 : p₂ (g x) = g (p₁ x) := (LinearMap.congr_fun hgp x).symm
        have hx0 : p₁ x = 0 := hx
        rw [h1, hx0, map_zero])
      have hgK_surj : Function.Surjective gK := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := hgsurj y
        refine ⟨q₁ x, ?_⟩
        apply Subtype.ext
        change g (x - p₁ x) = g x
        rw [map_sub]
        have h1 : g (p₁ x) = p₂ (g x) := LinearMap.congr_fun hgp x
        have hy0 : p₂ (g x) = 0 := hy
        rw [h1, hy0, sub_zero]
      -- Show `extPrecomp gK N d` is injective via direct-sum decomposition of `g`!
      have hgK_inj : Function.Injective (extPrecomp gK N d) := by
        let q₂ : (P₂ × (Fin (b' + 1) → N)) →ₗ[A] K₂ :=
          LinearMap.codRestrict K₂ (LinearMap.id - p₂) (fun y => by
            rw [LinearMap.mem_ker]
            change p₂ (y - p₂ y) = 0
            rw [map_sub]
            have h1 : p₂ (p₂ y) = p₂ y := LinearMap.congr_fun hp₂p₂ y
            rw [h1, sub_self])
        have hq₂g : q₂.comp g = gK.comp q₁ := by
          apply LinearMap.ext; intro x; apply Subtype.ext
          change g x - p₂ (g x) = g (x - p₁ x)
          rw [map_sub]
          have h1 : g (p₁ x) = p₂ (g x) := LinearMap.congr_fun hgp x
          rw [h1]
        have hq₂_split : q₂.comp K₂.subtype = LinearMap.id := by
          apply LinearMap.ext; rintro ⟨y, hy⟩; apply Subtype.ext
          change y - p₂ y = y
          have hy0 : p₂ y = 0 := hy
          rw [hy0, sub_zero]
        rw [injective_iff_map_eq_zero]
        intro ξ hξ
        have h0 : extPrecomp g N d (extPrecomp q₂ N d ξ) = 0 := by
          rw [← extPrecomp_comp, hq₂g, extPrecomp_comp, hξ, map_zero]
        have hq2ξ : extPrecomp q₂ N d ξ = 0 := hginj (h0.trans (map_zero _).symm)
        have hres : extPrecomp K₂.subtype N d (extPrecomp q₂ N d ξ) = ξ := by
          rw [← extPrecomp_comp, hq₂_split, extPrecomp_id]
        rw [← hres, hq2ξ, map_zero]
      let g' : K₁ →ₗ[A] (P₂ × (Fin b' → N)) := eK₂.toLinearMap.comp gK
      have hg'_surj : Function.Surjective g' := eK₂.surjective.comp hgK_surj
      have hg'_inj : Function.Injective (extPrecomp g' N d) := by
        intro ξ₁ ξ₂ heq
        rw [extPrecomp_comp, extPrecomp_comp] at heq
        exact (extEquivLeft eK₂ N d).injective (hgK_inj heq)
      obtain ⟨s', hs'⟩ := ih K₁ r ιK₁ πK₁ hsplitK₁ P₂ g' hg'_surj hg'_inj
      -- Assemble section `s : P₂ × (Fin (b' + 1) → N) →ₗ[A] U`!
      let q₂ : (P₂ × (Fin (b' + 1) → N)) →ₗ[A] K₂ :=
        LinearMap.codRestrict K₂ (LinearMap.id - p₂) (fun y => by
          rw [LinearMap.mem_ker]
          change p₂ (y - p₂ y) = 0
          rw [map_sub]
          have h1 : p₂ (p₂ y) = p₂ y := LinearMap.congr_fun hp₂p₂ y
          rw [h1, sub_self])
      let s : (P₂ × (Fin (b' + 1) → N)) →ₗ[A] U :=
        α.comp π₂ + K₁.subtype.comp (s'.comp (eK₂.toLinearMap.comp q₂))
      refine ⟨s, ?_⟩
      apply LinearMap.ext; intro y
      change g (α (π₂ y) + (s' (eK₂ (q₂ y)) : U)) = y
      rw [map_add]
      have hsec : g' (s' (eK₂ (q₂ y))) = eK₂ (q₂ y) := LinearMap.congr_fun hs' (eK₂ (q₂ y))
      have hsecK : gK (s' (eK₂ (q₂ y))) = q₂ y := eK₂.injective hsec
      have hsecVal : g (s' (eK₂ (q₂ y)) : U) = y - p₂ y := congrArg Subtype.val hsecK
      rw [hsecVal]
      change p₂ y + (y - p₂ y) = y
      abel
    · -- Subcase 1: EVERY `(N → N)` block is a non-unit; contradict `extPrecomp g N d` injective!
      exfalso
      push Not at hunit
      obtain ⟨L, hL⟩ := prod_nonunits_eq_zero K A hInd
      let Q : ℕ → Prop := fun m =>
        ∃ (l : List (Module.End A N)) (ξ : Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) d),
          l.length = m ∧ (∀ φ ∈ l, ¬ IsUnit φ) ∧ extPrecomp l.prod N d ξ ≠ 0
      have hQ0 : Q 0 := by
        obtain ⟨ξ, hξ⟩ := exists_ne (0 : Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) d)
        refine ⟨[], ξ, rfl, fun _ h => absurd h (List.not_mem_nil), ?_⟩
        change extPrecomp (LinearMap.id (R := A) (M := N)) N d ξ ≠ 0
        rw [extPrecomp_id]
        exact hξ
      have hnotQL : ¬ Q L := by
        rintro ⟨l, ξ, hlen, hnu, hne⟩
        apply hne
        rw [hL l hlen hnu]
        exact extPrecomp_zero d ξ
      have hexNot : ∃ m, ¬ Q m := ⟨L, hnotQL⟩
      let m₁ := Nat.find hexNot
      have hm₁_not : ¬ Q m₁ := Nat.find_spec hexNot
      have hm₁_pos : 0 < m₁ := by
        by_contra h0
        have hm0 : m₁ = 0 := by omega
        exact hm₁_not (hm0 ▸ hQ0)
      have hQprev : Q (m₁ - 1) := by
        by_contra hnot
        exact Nat.find_min hexNot (Nat.sub_lt hm₁_pos Nat.zero_lt_one) hnot
      obtain ⟨l, ξ, hlen, hnu, hne⟩ := hQprev
      let η : Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) d := extPrecomp l.prod N d ξ
      have hη_ne : η ≠ 0 := hne
      have hη_ann : ∀ φ : Module.End A N, ¬ IsUnit φ → extPrecomp φ N d η = 0 := by
        intro φ hφ
        by_contra hφne
        apply hm₁_not
        refine ⟨l ++ [φ], ξ, by simp [hlen]; omega, ?_, ?_⟩
        · intro ψ hψ
          rcases List.mem_append.1 hψ with h1 | h2
          · exact hnu ψ h1
          · rw [List.mem_singleton.1 h2]; exact hφ
        · have hprod : (l ++ [φ]).prod = l.prod.comp φ := by
            rw [List.prod_append, List.prod_singleton]
            rfl
          rw [hprod, extPrecomp_comp]
          exact hφne
      -- Construct nonzero `ζ ∈ ker (extPrecomp g N d)` supported on coordinate `0` of `Fin (b'+1) → N`.
      let π₀ : (P₂ × (Fin (b' + 1) → N)) →ₗ[A] N :=
        (LinearMap.proj (R := A) (φ := fun _ : Fin (b' + 1) => N) 0).comp
          (LinearMap.snd A P₂ (Fin (b' + 1) → N))
      let ι₀ : N →ₗ[A] (P₂ × (Fin (b' + 1) → N)) :=
        (LinearMap.inr A P₂ (Fin (b' + 1) → N)).comp
          (LinearMap.single A (fun _ : Fin (b' + 1) => N) 0)
      let ζ : Ext.{0} (ModuleCat.of A (P₂ × (Fin (b' + 1) → N))) (ModuleCat.of A N) d :=
        extPrecomp π₀ N d η
      have hζ_ne : ζ ≠ 0 := by
        intro hζ0
        apply hη_ne
        have hcomp : π₀.comp ι₀ = LinearMap.id := by
          apply LinearMap.ext; intro x; simp [π₀, ι₀]
        have h1 : extPrecomp ι₀ N d ζ = η := by
          change extPrecomp ι₀ N d (extPrecomp π₀ N d η) = η
          rw [← extPrecomp_comp, hcomp, extPrecomp_id]
        rw [← h1, hζ0, map_zero]
      have hgζ0 : extPrecomp g N d ζ = 0 := by
        apply (extEquivLeft eU.symm N d).injective
        rw [map_zero]
        change extPrecomp eU.symm.toLinearMap N d (extPrecomp g N d ζ) = 0
        rw [← extPrecomp_comp]
        change extPrecomp g1 N d ζ = 0
        apply (extProdLeftEquiv (R := A) P₁ (Fin c → N) N d).injective
        rw [map_zero]
        apply Prod.ext
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hd)
          exact ext_eq_zero_of_mod_projective d' _
        · apply (extFinLeftEquiv (R := A) N N d).injective
          rw [Prod.snd_zero, map_zero]
          funext i
          change extPrecomp (LinearMap.single A (fun _ : Fin c => N) i) N d
            (extPrecomp (LinearMap.inr A P₁ (Fin c → N)) N d
              (extPrecomp g1 N d (extPrecomp π₀ N d η))) = 0
          rw [← extPrecomp_comp, ← extPrecomp_comp, ← extPrecomp_comp]
          have hblk : π₀.comp (g1.comp ((LinearMap.inr A P₁ (Fin c → N)).comp
              (LinearMap.single A (fun _ : Fin c => N) i))) = block i 0 := by
            apply LinearMap.ext; intro x; rfl
          rw [hblk]
          exact hη_ann (block i 0) (hunit i 0)
      exact hζ_ne (hginj (hgζ0.trans (map_zero _).symm))

end SplittingCriterion

section UpperBoundProof

/-- If `domDimEnd A (A × N) = d + 1` (`d ≥ 1`, `Ext^j(N, N) = 0` for `1 ≤ j < d`,
`Ext^d(N, N) ≠ 0`), then no f.g. left `B`-module `X` has finite projective dimension `k ≥ d + 2`. -/
lemma projDim_le_of_ext_min
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hInd : OMA.S_mo_259602.IsIndecomposable A N)
    (d : ℕ) (hd : 1 ≤ d)
    (hvan : letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
            ∀ j : ℕ, 1 ≤ j → j < d →
              Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) j))
    (hExtN : letI : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
             Nontrivial (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) d))
    (X : Type) [AddCommGroup X] [Module (Module.End A (A × N)) X]
    [Module.Finite (Module.End A (A × N)) X]
    (hfin_pd : OMA.S_mo_259602.projDim (Module.End A (A × N))
      (ModuleCat.of (Module.End A (A × N)) X) < ⊤) :
    OMA.S_mo_259602.projDim (Module.End A (A × N)) (ModuleCat.of (Module.End A (A × N)) X) ≤
      ((d + 1 : ℕ) : ℕ∞) := by
  classical
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  let M := A × N
  let B := Module.End A M
  have : IsNoetherianRing A := isNoetherianRing_of_finite_alg K A
  have : IsNoetherianRing B := isNoetherianRing_end K A M
  by_contra hgt
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hfin_pd)
  have hkd : d + 2 ≤ k := by
    have hlt : ((d + 1 : ℕ) : ℕ∞) < (k : ℕ∞) := by
      rw [hk_eq]
      exact lt_of_not_ge hgt
    have hlt' : d + 1 < k := by exact_mod_cast hlt
    omega
  let m := k - 1
  have hkm : k = m + 1 := by omega
  have hmd : d + 1 ≤ m := by omega
  have hpd_eq : OMA.S_mo_259602.projDim B (ModuleCat.of B X) = ((m + 1 : ℕ) : ℕ∞) := by
    rw [← hk_eq, hkm]
  obtain ⟨res⟩ := exists_finiteProjResolution B (m + 1) X (le_of_eq hpd_eq)
  have hnot_split := top_diff_not_split_of_projDim_eq B res hpd_eq
  -- Step 1: Lift each `res.Q i` (`i : Fin (m + 2)`) via Yoneda to a direct summand `U i` of `Fin (r i) → M`.
  have hliftQ : ∀ i : Fin (m + 2),
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module A U) (r : ℕ)
        (ιU : U →ₗ[A] (Fin r → M)) (πU : (Fin r → M) →ₗ[A] U),
        πU.comp ιU = LinearMap.id ∧
        Nonempty (@LinearEquiv B B _ _ (RingHom.id B) (RingHom.id B) _ _
          (res.Q i) (U →ₗ[A] M) (res.instAdd i).toAddCommMonoid _ (res.instMod i) (homBMod A M U)) := by
    intro i
    let := res.instAdd i
    let := res.instMod i
    let := res.instProj i
    let := res.instFin i
    exact yoneda_lift_proj A M
  choose U Uadd Umod Ur ιU πU hsplitU eQ_ne using hliftQ
  let eQ : ∀ i : Fin (m + 2),
      @LinearEquiv B B _ _ (RingHom.id B) (RingHom.id B) _ _
        (res.Q i) (U i →ₗ[A] M) (res.instAdd i).toAddCommMonoid _ (res.instMod i) (homBMod A M (U i)) :=
    fun i => Classical.choice (eQ_ne i)
  let := Uadd
  let := Umod
  let := fun i => homBMod A M (U i)
  -- Each `U i` is finitely generated over `A`, and `Ext_A^j(U i, N) = 0` for `1 ≤ j < d`.
  have hU_fin : ∀ i : Fin (m + 2), Module.Finite A (U i) := by
    intro i
    have hsurj : Function.Surjective (πU i) := fun u => ⟨ιU i u, LinearMap.congr_fun (hsplitU i) u⟩
    exact Module.Finite.of_surjective (πU i) hsurj
  have hU_ext_van : ∀ (i : Fin (m + 2)) (j : ℕ), 1 ≤ j → j < d →
      Subsingleton (Ext.{0} (ModuleCat.of A (U i)) (ModuleCat.of A N) j) := by
    intro i j hj1 hjd
    have hM_van : Subsingleton (Ext.{0} (ModuleCat.of A M) (ModuleCat.of A N) j) := by
      let eL := extProdLeftEquiv (R := A) A N N j
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hj1)
      have : Subsingleton (Ext.{0} (ModuleCat.of A A) (ModuleCat.of A N) (j' + 1)) :=
        ext_subsingleton_of_mod_projective j'
      have : Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) (j' + 1)) :=
        hvan (j' + 1) hj1 hjd
      exact ⟨fun a b => eL.injective (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩
    have hFin_van : Subsingleton (Ext.{0} (ModuleCat.of A (Fin (Ur i) → M)) (ModuleCat.of A N) j) := by
      let eF := extFinLeftEquiv (R := A) (b := Ur i) M N j
      exact ⟨fun a b => eF.injective (funext fun _ => Subsingleton.elim _ _)⟩
    refine ⟨fun a b => ?_⟩
    have ha : extPrecomp (ιU i) N j (extPrecomp (πU i) N j a) = a := by
      rw [← extPrecomp_comp, hsplitU i, extPrecomp_id]
    have hb : extPrecomp (ιU i) N j (extPrecomp (πU i) N j b) = b := by
      rw [← extPrecomp_comp, hsplitU i, extPrecomp_id]
    rw [← ha, ← hb]
    congr 1
    exact Subsingleton.elim _ _
  -- Step 2: Lift each differential `res.d i : res.Q i.succ →ₗ[B] res.Q i.castSucc` to `f i : U i.castSucc →ₗ[A] U i.succ`.
  let := res.instAdd
  let := res.instMod
  have hliftD : ∀ i : Fin (m + 1),
      ∃ f : U i.castSucc →ₗ[A] U i.succ,
        (eQ i.castSucc).toLinearMap.comp ((res.d i).comp (eQ i.succ).symm.toLinearMap) =
        homBPrecomp A M f := by
    intro i
    exact yoneda_lift_summand A M (ιU i.succ) (πU i.succ) (hsplitU i.succ)
      ((eQ i.castSucc).toLinearMap.comp ((res.d i).comp (eQ i.succ).symm.toLinearMap))
  choose f hf using hliftD
  -- Exactness of `Hom_A(-, M)` on `f`:
  have hf_top_hom_inj : Function.Injective (homBPrecomp A M (f (Fin.last m))) := by
    rw [← hf (Fin.last m)]
    have hmono := res.mono_top (Fin.last m) rfl
    exact (eQ (Fin.last m).castSucc).injective.comp
      (hmono.comp (eQ (Fin.last m).succ).symm.injective)
  have hf_mid_hom_exact : ∀ (i : ℕ) (hi : i + 1 < m + 1),
      LinearMap.ker (homBPrecomp A M (f ⟨i, Nat.lt_of_succ_lt hi⟩)) =
      LinearMap.range (homBPrecomp A M (f ⟨i + 1, hi⟩)) := by
    intro i hi
    rw [← hf ⟨i, Nat.lt_of_succ_lt hi⟩, ← hf ⟨i + 1, hi⟩]
    have hres_mid := res.exact_mid i hi
    let i₀ : Fin (m + 1) := ⟨i, Nat.lt_of_succ_lt hi⟩
    let i₁ : Fin (m + 1) := ⟨i + 1, hi⟩
    have hidx : i₀.succ = i₁.castSucc := by ext; rfl
    ext g
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      have h0 : res.d i₀ ((eQ i₀.succ).symm g) = 0 :=
        (eQ i₀.castSucc).injective (hg.trans (map_zero _).symm)
      have hmem : (eQ i₀.succ).symm g ∈ LinearMap.range (res.d i₁) := by
        rw [← hres_mid]
        exact h0
      obtain ⟨q, hq⟩ := hmem
      refine ⟨eQ i₁.succ q, ?_⟩
      change eQ i₁.castSucc (res.d i₁ ((eQ i₁.succ).symm (eQ i₁.succ q))) = g
      rw [(eQ i₁.succ).symm_apply_apply]
      have hq' : eQ i₁.castSucc (res.d i₁ q) = eQ i₀.succ ((eQ i₀.succ).symm g) := by
        cases hidx
        exact congrArg (eQ i₀.succ) hq
      rw [hq', (eQ i₀.succ).apply_symm_apply]
    · rintro ⟨w, rfl⟩
      change eQ i₀.castSucc (res.d i₀ ((eQ i₀.succ).symm
        (eQ i₁.castSucc (res.d i₁ ((eQ i₁.succ).symm w))))) = 0
      have hcomp0 : res.d i₀ ((eQ i₀.succ).symm (eQ i₁.castSucc (res.d i₁ ((eQ i₁.succ).symm w)))) = 0 := by
        have heq : (eQ i₀.succ).symm (eQ i₁.castSucc (res.d i₁ ((eQ i₁.succ).symm w))) =
            res.d i₁ ((eQ i₁.succ).symm w) := by
          cases hidx
          exact (eQ i₀.succ).symm_apply_apply _
        rw [heq]
        have hmem : res.d i₁ ((eQ i₁.succ).symm w) ∈ LinearMap.ker (res.d i₀) := by
          rw [hres_mid]
          exact ⟨_, rfl⟩
        exact hmem
      rw [hcomp0, map_zero]
  -- Step 3: Exactness of `U_0 → U_1 → ... → U_{m+1} → 0` in `mod-A`!
  have hf_top_surj : Function.Surjective (f (Fin.last m)) :=
    surjective_of_homBPrecomp_injective K A (f (Fin.last m)) hf_top_hom_inj
  have hf_comp_zero : ∀ (i : ℕ) (hi : i + 1 < m + 1),
      (f ⟨i + 1, hi⟩).comp (f ⟨i, Nat.lt_of_succ_lt hi⟩) = 0 := by
    intro i hi
    have hιinj : Function.Injective (ιU (⟨i + 1, hi⟩ : Fin (m + 1)).succ) :=
      Function.LeftInverse.injective (LinearMap.congr_fun (hsplitU _))
    apply yoneda_hom_unique A M (ιU _) hιinj
    apply LinearMap.ext; intro g
    have hzero : homBPrecomp A M (0 : U (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin (m + 1)).castSucc →ₗ[A]
        U (⟨i + 1, hi⟩ : Fin (m + 1)).succ) g = 0 := by
      apply LinearMap.ext; intro x; simp [homBPrecomp]
    rw [hzero]
    have hmem : homBPrecomp A M (f ⟨i + 1, hi⟩) g ∈
        LinearMap.ker (homBPrecomp A M (f ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
      rw [hf_mid_hom_exact i hi]
      exact ⟨g, rfl⟩
    exact hmem
  have hf_mid_exact : ∀ (i : ℕ) (hi : i + 1 < m + 1),
      LinearMap.ker (f ⟨i + 1, hi⟩) = LinearMap.range (f ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi
    exact exact_of_homBPrecomp_exact K A (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩)
      (hf_comp_zero i hi) (hf_mid_hom_exact i hi)
  -- Step 4: Dimension shifting via `imF j := range (f j)` (`j : Fin (m + 1)`).
  let imF : (j : Fin (m + 1)) → Submodule A (U j.succ) := fun j => LinearMap.range (f j)
  -- For `t + 1 < m`, `imF ⟨t + 1⟩ ↪ U ⟨t + 2⟩` has surjective `Hom(-, N)`.
  have hhom_surj : ∀ (t : ℕ) (htm : t + 1 < m),
      ∀ φ : ↥(imF ⟨t + 1, Nat.lt_succ_of_lt htm⟩) →ₗ[A] N,
        ∃ ψ : U (⟨t + 1, Nat.lt_succ_of_lt htm⟩ : Fin (m + 1)).succ →ₗ[A] N,
          ψ.comp (imF ⟨t + 1, Nat.lt_succ_of_lt htm⟩).subtype = φ := by
    intro t htm φ
    let idxPrev : Fin (m + 1) := ⟨t, by omega⟩
    let idxI : Fin (m + 1) := ⟨t + 1, Nat.lt_succ_of_lt htm⟩
    let ψM : U idxPrev.succ →ₗ[A] M :=
      (LinearMap.inr A A N).comp (φ.comp (LinearMap.rangeRestrict (f idxI)))
    have hψM_ker : ψM ∈ LinearMap.ker (homBPrecomp A M (f idxPrev)) := by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro x
      have h0 : f idxI (f idxPrev x) = 0 := LinearMap.congr_fun (hf_comp_zero t (by omega)) x
      change (0, φ ⟨f idxI (f idxPrev x), ⟨f idxPrev x, rfl⟩⟩) = (0, 0)
      have hsub0 : (⟨f idxI (f idxPrev x), ⟨f idxPrev x, rfl⟩⟩ : ↥(imF idxI)) = 0 :=
        Subtype.ext h0
      rw [hsub0, map_zero]
    rw [hf_mid_hom_exact t (by omega)] at hψM_ker
    obtain ⟨η, hη⟩ := hψM_ker
    refine ⟨(LinearMap.snd A A N).comp η, ?_⟩
    apply LinearMap.ext
    rintro ⟨y, x, rfl⟩
    change (η (f idxI x)).2 = φ ⟨f idxI x, ⟨x, rfl⟩⟩
    have hηx : η (f idxI x) = ψM x := LinearMap.congr_fun hη x
    rw [hηx]
    rfl
  -- Short exact sequence `0 → imF ⟨i, _⟩ → U ⟨i+1, _⟩ → imF ⟨i+1, _⟩ → 0` for `i < m`.
  have hshort_im : ∀ (i : ℕ) (him : i < m),
      LinearMap.ker (LinearMap.rangeRestrict (f ⟨i + 1, Nat.succ_lt_succ him⟩)) =
        LinearMap.range (imF ⟨i, Nat.lt_succ_of_lt him⟩).subtype := by
    intro i him
    rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype]
    exact hf_mid_exact i (Nat.succ_lt_succ him)
  -- Show `extPrecomp (f (Fin.last m)) N d` is INJECTIVE!
  have hf_top_ext_inj : Function.Injective (extPrecomp (f (Fin.last m)) N d) := by
    let eTop : ↥(imF (Fin.last m)) ≃ₗ[A] U (Fin.last m).succ :=
      LinearEquiv.ofBijective (imF (Fin.last m)).subtype
        ⟨Subtype.val_injective, fun y => by
          obtain ⟨x, rfl⟩ := hf_top_surj y
          exact ⟨⟨f (Fin.last m) x, ⟨x, rfl⟩⟩, rfl⟩⟩
    have hf_factor : f (Fin.last m) = eTop.toLinearMap.comp (LinearMap.rangeRestrict (f (Fin.last m))) := by
      apply LinearMap.ext; intro x; rfl
    suffices hrr : Function.Injective (extPrecomp (LinearMap.rangeRestrict (f (Fin.last m))) N d) by
      intro ξ₁ ξ₂ heq
      rw [hf_factor, extPrecomp_comp, extPrecomp_comp] at heq
      exact (extEquivLeft eTop N d).injective (hrr heq)
    have hcastSub : ∀ (a b : Fin (m + 1)) (r : ℕ), a = b →
        Subsingleton (Ext.{0} (ModuleCat.of A ↥(imF a)) (ModuleCat.of A N) r) →
        Subsingleton (Ext.{0} (ModuleCat.of A ↥(imF b)) (ModuleCat.of A N) r) := by
      rintro a _ r rfl h; exact h
    have hcastInj : ∀ (a b : Fin (m + 1)) (r : ℕ), a = b →
        Function.Injective (extPrecomp (LinearMap.rangeRestrict (f a)) N r) →
        Function.Injective (extPrecomp (LinearMap.rangeRestrict (f b)) N r) := by
      rintro a _ r rfl h; exact h
    by_cases hd1 : d = 1
    · subst hd1
      have htm : (m - 2) + 1 < m := by omega
      have hker := hshort_im ((m - 2) + 1) htm
      let idx0 : Fin (m + 1) := ⟨(m - 2) + 1, Nat.lt_succ_of_lt htm⟩
      let idx1 : Fin (m + 1) := ⟨(m - 2) + 1 + 1, Nat.succ_lt_succ htm⟩
      have hS := shortExact_of_exact (imF idx0).subtype (LinearMap.rangeRestrict (f idx1))
        Subtype.val_injective (LinearMap.surjective_rangeRestrict _) hker
      have hinj1 := ext1_precomp_injective_of_hom_surjective (imF idx0).subtype
        (LinearMap.rangeRestrict (f idx1)) hker hS (hhom_surj (m - 2) htm)
      exact hcastInj idx1 (Fin.last m) 1 (by ext; dsimp [idx1]; omega) hinj1
    · -- `d ≥ 2`: prove by induction on `r` (`1 ≤ r ≤ d - 1`) that `Ext^r(imF ⟨m - d + r⟩, N) = 0`.
      have hshift : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d - 1),
          Subsingleton (Ext.{0} (ModuleCat.of A ↥(imF ⟨m - d + r, by omega⟩))
            (ModuleCat.of A N) r) := by
        intro r
        induction r with
        | zero => intro h0; omega
        | succ t ih =>
          intro _ htle
          cases t with
          | zero =>
            have htm : (m - d - 1) + 1 < m := by omega
            let idx0 : Fin (m + 1) := ⟨(m - d - 1) + 1, Nat.lt_succ_of_lt htm⟩
            let idx1 : Fin (m + 1) := ⟨(m - d - 1) + 1 + 1, Nat.succ_lt_succ htm⟩
            have hker := hshort_im ((m - d - 1) + 1) htm
            have hS := shortExact_of_exact (imF idx0).subtype (LinearMap.rangeRestrict (f idx1))
              Subtype.val_injective (LinearMap.surjective_rangeRestrict _) hker
            have hinj1 := ext1_precomp_injective_of_hom_surjective (imF idx0).subtype
              (LinearMap.rangeRestrict (f idx1)) hker hS (hhom_surj (m - d - 1) htm)
            have hU0 : Subsingleton (Ext.{0} (ModuleCat.of A (U idx0.succ)) (ModuleCat.of A N) 1) :=
              hU_ext_van idx0.succ 1 le_rfl (by omega)
            have hsub : Subsingleton (Ext.{0} (ModuleCat.of A ↥(imF idx1)) (ModuleCat.of A N) 1) :=
              ⟨fun a b => hinj1 (Subsingleton.elim _ _)⟩
            exact hcastSub idx1 ⟨m - d + 1, by omega⟩ 1 (by ext; dsimp [idx1]; omega) hsub
          | succ t' =>
            have hprev := ih (by omega) (by omega)
            have him : m - d + (t' + 1) < m := by omega
            let idx0 : Fin (m + 1) := ⟨m - d + (t' + 1), Nat.lt_succ_of_lt him⟩
            let idx1 : Fin (m + 1) := ⟨m - d + (t' + 1) + 1, Nat.succ_lt_succ him⟩
            have hker := hshort_im (m - d + (t' + 1)) him
            have hS := shortExact_of_exact (imF idx0).subtype (LinearMap.rangeRestrict (f idx1))
              Subtype.val_injective (LinearMap.surjective_rangeRestrict _) hker
            have hU0 : Subsingleton (Ext.{0} (ModuleCat.of A (U idx0.succ)) (ModuleCat.of A N)
                (t' + 2)) :=
              hU_ext_van idx0.succ (t' + 2) (by omega) (by omega)
            have hres := ext_subsingleton_right_of_shortExact (imF idx0).subtype
              (LinearMap.rangeRestrict (f idx1)) hker hS (t' + 1) hprev hU0
            exact hcastSub idx1 ⟨m - d + (t' + 2), by omega⟩ (t' + 2)
              (by ext; dsimp [idx1]; omega) hres
      have hdm1 : Subsingleton (Ext.{0} (ModuleCat.of A ↥(imF ⟨m - 1, by omega⟩))
          (ModuleCat.of A N) (d - 1)) :=
        hcastSub ⟨m - d + (d - 1), by omega⟩ ⟨m - 1, by omega⟩ (d - 1)
          (by ext; dsimp; omega) (hshift (d - 1) (by omega) le_rfl)
      have hmlt : m - 1 < m := by omega
      let idx0 : Fin (m + 1) := ⟨m - 1, Nat.lt_succ_of_lt hmlt⟩
      let idx1 : Fin (m + 1) := ⟨(m - 1) + 1, Nat.succ_lt_succ hmlt⟩
      have hker := hshort_im (m - 1) hmlt
      have hS := shortExact_of_exact (imF idx0).subtype (LinearMap.rangeRestrict (f idx1))
        Subtype.val_injective (LinearMap.surjective_rangeRestrict _) hker
      have hinj := ext_precomp_injective_of_subsingleton_left (imF idx0).subtype
        (LinearMap.rangeRestrict (f idx1)) hker hS (d - 1) hdm1
      have hd_eq : (d - 1) + 1 = d := by omega
      rw [hd_eq] at hinj
      exact hcastInj idx1 (Fin.last m) d (by ext; dsimp [idx1]; omega) hinj
  -- Step 5: Decompose `U (Fin.last m).succ ≃ P₂ × (Fin b → N)` and split `f (Fin.last m)`!
  obtain ⟨P₂, _, _, hP₂proj, _, b, ⟨eV⟩⟩ :=
    exists_proj_prod_fin_of_summand K A hInd (Ur (Fin.last m).succ)
      (ιU (Fin.last m).succ) (πU (Fin.last m).succ) (hsplitU (Fin.last m).succ)
  let gTop : U (Fin.last m).castSucc →ₗ[A] (P₂ × (Fin b → N)) :=
    eV.toLinearMap.comp (f (Fin.last m))
  have hgTop_surj : Function.Surjective gTop := eV.surjective.comp hf_top_surj
  have hgTop_inj : Function.Injective (extPrecomp gTop N d) := by
    intro ξ₁ ξ₂ heq
    rw [extPrecomp_comp, extPrecomp_comp] at heq
    exact (extEquivLeft eV N d).injective (hf_top_ext_inj heq)
  obtain ⟨sTop, hsTop⟩ :=
    split_of_surj_and_ext_inj K A hInd d hd hExtN b
      (U (Fin.last m).castSucc) (Ur (Fin.last m).castSucc)
      (ιU (Fin.last m).castSucc) (πU (Fin.last m).castSucc) (hsplitU (Fin.last m).castSucc)
      P₂ gTop hgTop_surj hgTop_inj
  let sA : U (Fin.last m).succ →ₗ[A] U (Fin.last m).castSucc := sTop.comp eV.toLinearMap
  have hfsA : (f (Fin.last m)).comp sA = LinearMap.id := by
    apply LinearMap.ext; intro v
    apply eV.injective
    exact LinearMap.congr_fun hsTop (eV v)
  -- Transport `sA` back via `homBPrecomp` to get a left inverse of `res.d (Fin.last m)`!
  apply hnot_split
  let := res.instAdd
  let := res.instMod
  let rB : res.Q (Fin.last m).castSucc →ₗ[B] res.Q (Fin.last m).succ :=
    (eQ (Fin.last m).succ).symm.toLinearMap.comp
      ((homBPrecomp A M sA).comp (eQ (Fin.last m).castSucc).toLinearMap)
  refine ⟨rB, ?_⟩
  apply LinearMap.ext; intro q
  apply (eQ (Fin.last m).succ).injective
  change eQ (Fin.last m).succ ((eQ (Fin.last m).succ).symm
    (homBPrecomp A M sA (eQ (Fin.last m).castSucc (res.d (Fin.last m) q)))) =
    eQ (Fin.last m).succ q
  rw [(eQ (Fin.last m).succ).apply_symm_apply]
  have h1 : eQ (Fin.last m).castSucc (res.d (Fin.last m) q) =
      homBPrecomp A M (f (Fin.last m)) (eQ (Fin.last m).succ q) := by
    have hcongr := LinearMap.congr_fun (hf (Fin.last m)) (eQ (Fin.last m).succ q)
    simpa [(eQ (Fin.last m).succ).symm_apply_apply] using hcongr
  rw [h1]
  apply LinearMap.ext; intro v
  change (eQ (Fin.last m).succ q) ((f (Fin.last m)) (sA v)) = (eQ (Fin.last m).succ q) v
  have hv : (f (Fin.last m)) (sA v) = v := LinearMap.congr_fun hfsA v
  rw [hv]

/-- Complete upper bound: `finitisticDim (Module.End A (A × N)) ≤ domDimEnd A (A × N)`. -/
theorem finitisticDim_le_domDimEnd
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    [Module.Injective A A]
    (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hInd : OMA.S_mo_259602.IsIndecomposable A N) :
    OMA.S_mo_259602.finitisticDim (Module.End A (A × N)) ≤
    OMA.S_mo_259602.domDimEnd A (A × N) := by
  classical
  let : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} A)
  let S : Set ℕ∞ := {i : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ i = (k : ℕ∞) ∧
    Nontrivial (Ext.{0} (ModuleCat.of A (A × N)) (ModuleCat.of A (A × N)) k)}
  change OMA.S_mo_259602.finitisticDim (Module.End A (A × N)) ≤ sInf S + 1
  let P : ℕ → Prop := fun k =>
    1 ≤ k ∧ Nontrivial (Ext.{0} (ModuleCat.of A (A × N)) (ModuleCat.of A (A × N)) k)
  by_cases hex : ∃ k : ℕ, P k
  · let d := Nat.find hex
    have hdP : P d := Nat.find_spec hex
    have hsInf_eq : sInf S = (d : ℕ∞) := by
      apply le_antisymm
      · exact sInf_le ⟨d, hdP.1, rfl, hdP.2⟩
      · apply le_sInf
        rintro i ⟨k, hk1, rfl, hnt⟩
        have hdk : d ≤ k := Nat.find_min' hex ⟨hk1, hnt⟩
        exact_mod_cast hdk
    rw [hsInf_eq]
    have hvan : ∀ j : ℕ, 1 ≤ j → j < d →
        Subsingleton (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) j) := by
      intro j hj1 hjd
      have hnotP : ¬ P j := Nat.find_min hex hjd
      rw [← not_nontrivial_iff_subsingleton]
      intro hntN
      exact hnotP ⟨hj1, (ext_prod_self_nontrivial_iff (R := A) N hj1).2 hntN⟩
    have hExtN : Nontrivial (Ext.{0} (ModuleCat.of A N) (ModuleCat.of A N) d) :=
      (ext_prod_self_nontrivial_iff (R := A) N hdP.1).1 hdP.2
    unfold OMA.S_mo_259602.finitisticDim
    refine iSup_le fun X => iSup_le fun hAdd => iSup_le fun hMod =>
      iSup_le fun hFin => iSup_le fun hpd_lt => ?_
    have hle := projDim_le_of_ext_min K A N hInd d hdP.1 hvan hExtN X hpd_lt
    simpa [Nat.cast_add, Nat.cast_one] using hle
  · have hSempty : S = ∅ := by
      ext i
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, hk1, rfl, hnt⟩
      exact hex ⟨k, hk1, hnt⟩
    rw [hSempty, sInf_empty, top_add]
    exact le_top

end UpperBoundProof

theorem main_proof :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
      [Module.Injective A A]
      (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N],
      OMA.S_mo_259602.IsIndecomposable A N →
      ¬ Module.Projective A N →
      OMA.S_mo_259602.domDimEnd A (A × N) =
        OMA.S_mo_259602.finitisticDim (Module.End A (A × N)) := by
  intro K _ A _ _ _ _ N _ _ _ hInd hN
  exact le_antisymm
    (domDimEnd_le_finitisticDim K A N hN)
    (finitisticDim_le_domDimEnd K A N hInd)

end OMA.MO259602

theorem OMA.solution : type_of% @OMA.S_mo_259602.main :=
  OMA.MO259602.main_proof
