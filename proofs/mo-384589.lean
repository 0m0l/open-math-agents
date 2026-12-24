import OMAStatements.S_mo_384589
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.PNat.Interval
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Topology.KrullDimension

/-!
# Disproof of equivalence between `lim_i Coh(Z_i)` and `Coh(X)` for space-filling curves

Source: https://mathoverflow.net/questions/384589

We show that for every prime `p`, every smooth quasi-compact variety `X` over `Spec 𝔽_p` of Krull
dimension at least `2`, and every sequence `(C_i)_{i ≥ 1}` of smooth closed curves in `X` such that
`C_i` passes through all `𝔽_{p^i}`-points of `X`, the inverse limit category `lim_i Coh(Z_i)`
(where `Z_i = ⋃_{j=1}^i C_j` is the reduced union with closed immersions `ι_i : Z_i ↪ Z_{i+1}`) is
never equivalent to `Coh(X)`:

1. Since `dim Z_i ≤ 1 < 2 ≤ dim X`, the open complement `X \ Z_i` is nonempty; by Zariski's lemma
   it contains a closed point `x` of `X` with finite residue field `κ(x)` over `𝔽_p`, which embeds
   into `𝔽_{p^m}` for a suitable `m > i`, forcing `x ∈ C_m ⊆ Z_m`. Iterating produces a sequence
   of closed points `x_n ∈ X` whose first-appearance indices `k_n = min {i | x_n ∈ Z_i}` satisfy
   `n < k_n`.
2. Setting `F_i = ⨁_{k_n ≤ i} (e_{n,i})_* 𝒪_{Spec κ(x_n)} ∈ Coh(Z_i)`, full faithfulness of
   `(ι_i)_*` gives `ι_i* ((e_{n,i+1})_* 𝒪) ≅ (e_{n,i})_* 𝒪` for `k_n ≤ i`, while disjointness of
   closed supports gives `ι_i* ((e_{n,i+1})_* 𝒪) = 0` for `k_n = i + 1`. Thus `(F_i)` defines an
   object `F ∈ lim_i Coh(Z_i)` containing the infinite strictly ascending chain of split subobjects
   `G_N` (`n < N`), whose transition maps `u_N : G_N ⟶ G_{N+1}` are never isomorphisms.
3. Conversely, `X` is covered by finitely many Noetherian affine opens `U ≅ Spec R`, on each of
   which the sections of any `E ∈ Coh(X)` form a finitely generated (hence Noetherian) `R`-module.
   Any ascending chain of split subobjects of `E` in `Coh(X)` therefore stabilizes on every `U` in
   the finite cover, forcing some `u_N` to be an isomorphism via the quasi-coherent `tilde`
   equivalence and stalkwise isomorphism descent. Because split subobject chains and non-isomorphic
   transitions are preserved by every equivalence of categories, no equivalence
   `lim_i Coh(Z_i) ≌ Coh(X)` can exist.
-/

open CategoryTheory

namespace Mo384589Proof

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_384589

/-! ### Section 1: Closed points entering `Z_i` arbitrarily late -/

private lemma isIrreducible_union_closed {α : Type*} [TopologicalSpace α] {s t₁ t₂ : Set α}
    (hs : IsIrreducible s) (ht₁ : IsClosed t₁) (ht₂ : IsClosed t₂) (hsub : s ⊆ t₁ ∪ t₂) :
    s ⊆ t₁ ∨ s ⊆ t₂ := by
  by_contra h
  have h1 : ¬ s ⊆ t₁ := fun h' => h (Or.inl h')
  have h2 : ¬ s ⊆ t₂ := fun h' => h (Or.inr h')
  obtain ⟨x₁, hx₁, hnt₁⟩ := Set.not_subset.mp h1
  obtain ⟨x₂, hx₂, hnt₂⟩ := Set.not_subset.mp h2
  obtain ⟨y, hy, hy₁, hy₂⟩ := hs.isPreirreducible t₁ᶜ t₂ᶜ ht₁.isOpen_compl ht₂.isOpen_compl
    ⟨x₁, hx₁, hnt₁⟩ ⟨x₂, hx₂, hnt₂⟩
  exact (hsub hy).elim hy₁ hy₂

private lemma irreducible_subset_finset_sup {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (J : Finset ι) (F : ι → Closeds α)
    (hsub : s ⊆ ↑(J.sup F)) : ∃ j ∈ J, s ⊆ ↑(F j) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Closeds.coe_bot, Set.subset_empty_iff] at hsub
    exact False.elim (hs.nonempty.ne_empty hsub)
  | @insert a J _ ih =>
    simp only [Finset.sup_insert, Closeds.coe_sup] at hsub
    rcases isIrreducible_union_closed hs (F a).2 (J.sup F).2 hsub with h | h
    · exact ⟨a, Finset.mem_insert_self a J, h⟩
    · rcases ih h with ⟨j, hj, hjs⟩
      exact ⟨j, Finset.mem_insert_of_mem hj, hjs⟩

private lemma ltSeries_length_le_of_closedEmbedding {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : Topology.IsClosedEmbedding f)
    (t : LTSeries (IrreducibleCloseds β)) (hlast : (t.last : Set β) ⊆ Set.range f) :
    (t.length : WithBot (WithTop ℕ)) ≤ topologicalKrullDim α := by
  have hsub : ∀ k : Fin (t.length + 1), (t k : Set β) ⊆ Set.range f := fun k =>
    Set.Subset.trans (t.monotone (Fin.le_last k)) hlast
  let g : Fin (t.length + 1) → IrreducibleCloseds α := fun k =>
    { carrier := f ⁻¹' (t k : Set β)
      isIrreducible' := by
        refine ⟨?_, ?_⟩
        · rcases (t k).isIrreducible'.nonempty with ⟨y, hy⟩
          rcases hsub k hy with ⟨x, rfl⟩
          exact ⟨x, hy⟩
        · intro u v hu hv ⟨x₁, hx₁, hxu⟩ ⟨x₂, hx₂, hxv⟩
          have hcu : IsOpen (f '' uᶜ)ᶜ := (hf.isClosedMap _ hu.isClosed_compl).isOpen_compl
          have hcv : IsOpen (f '' vᶜ)ᶜ := (hf.isClosedMap _ hv.isClosed_compl).isOpen_compl
          have h1 : f x₁ ∈ (t k : Set β) ∩ (f '' uᶜ)ᶜ :=
            ⟨hx₁, fun ⟨x', hx', heq⟩ => hx' (hf.injective heq ▸ hxu)⟩
          have h2 : f x₂ ∈ (t k : Set β) ∩ (f '' vᶜ)ᶜ :=
            ⟨hx₂, fun ⟨x', hx', heq⟩ => hx' (hf.injective heq ▸ hxv)⟩
          rcases (t k).isIrreducible'.isPreirreducible _ _ hcu hcv ⟨f x₁, h1⟩ ⟨f x₂, h2⟩ with
            ⟨y, hy, hyu, hyv⟩
          rcases hsub k hy with ⟨x, rfl⟩
          exact ⟨x, hy,
            Classical.not_not.mp fun hnu => hyu ⟨x, hnu, rfl⟩,
            Classical.not_not.mp fun hnv => hyv ⟨x, hnv, rfl⟩⟩
      isClosed' := (t k).isClosed'.preimage hf.continuous }
  let t' : LTSeries (IrreducibleCloseds α) :=
    { length := t.length
      toFun := g
      step := fun k => by
        have hlt : t k.castSucc < t k.succ := t.step k
        refine lt_of_le_of_ne (Set.preimage_mono hlt.le) fun heq => hlt.ne ?_
        apply SetLike.coe_injective
        rw [← Set.image_preimage_eq_of_subset (hsub k.castSucc),
          ← Set.image_preimage_eq_of_subset (hsub k.succ)]
        exact congrArg (fun u : Set α => f '' u) heq }
  exact le_iSup (fun s : LTSeries (IrreducibleCloseds α) => (s.length : WithBot (WithTop ℕ))) t'

private lemma unionClosed_ne_univ {p : ℕ} [Fact p.Prime] {X : Scheme.{0}} {π : X ⟶ baseSpec p}
    (hdim : 2 ≤ topologicalKrullDim X) (C : SpaceFillingCurves π) (i : ℕ+) :
    (C.unionClosed i : Set X) ≠ Set.univ := by
  intro huniv
  have hle : topologicalKrullDim X ≤ 1 := by
    refine iSup_le fun t : LTSeries (IrreducibleCloseds X) => ?_
    have hsub : (t.last : Set X) ⊆ ↑(C.unionClosed i) := huniv.symm ▸ Set.subset_univ _
    rcases irreducible_subset_finset_sup t.last.isIrreducible' (Finset.Icc 1 i)
        (fun j => (C.emb j).ker.support) hsub with ⟨j, _, hj⟩
    have : IsClosedImmersion (C.emb j) := C.closedImmersion j
    have hker : ((C.emb j).ker.support : Set X) = Set.range (C.emb j) := by
      rw [Scheme.Hom.support_ker, (C.emb j).isClosedEmbedding.isClosed_range.closure_eq]
    rw [hker] at hj
    exact (ltSeries_length_le_of_closedEmbedding (C.emb j).isClosedEmbedding t hj).trans
      (C.krullDim j).le
  exact absurd (hdim.trans hle) (by norm_num)

private lemma exists_affineOpen_subset {X : Scheme.{0}} {U : Set X} (hU : IsOpen U) {x : X}
    (hx : x ∈ U) : ∃ V : X.affineOpens, x ∈ (V.1 : Set X) ∧ (V.1 : Set X) ⊆ U := by
  let Uo : X.Opens := ⟨U, hU⟩
  have hxUo : x ∈ Uo := hx
  obtain ⟨V, hV, hxV, hVU⟩ :=
    Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hxUo
  exact ⟨⟨V, hV⟩, hxV, hVU⟩

private lemma isClosed_singleton_of_finite_spec_hom {X : Scheme.{0}} {K : Type} [Field K]
    [Finite K] (g : Spec (CommRingCat.of K) ⟶ X) (x : X) (hx : Set.range g = {x}) :
    IsClosed ({x} : Set X) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  have hyx : y ≠ x := by simpa using hy
  obtain ⟨⟨W, hWaff⟩, hyW, -⟩ := exists_affineOpen_subset isOpen_univ (Set.mem_univ y)
  by_cases hxW : x ∈ (W : Set X)
  · have hrange : Set.range g ⊆ Set.range W.ι := by
      rw [hx, Scheme.Opens.range_ι]; exact Set.singleton_subset_iff.mpr hxW
    let gW : Spec (CommRingCat.of K) ⟶ W := IsOpenImmersion.lift W.ι g hrange
    have hgW : gW ≫ W.ι = g := IsOpenImmersion.lift_fac W.ι g hrange
    let gS : Spec (CommRingCat.of K) ⟶ Spec Γ(X, W) := gW ≫ hWaff.isoSpec.hom
    obtain ⟨φ, hφ⟩ := Spec.map_surjective gS
    let p₀ : Spec (CommRingCat.of K) := default
    have hp₀ : g p₀ = x := hx.subset ⟨p₀, rfl⟩
    let qx : PrimeSpectrum Γ(X, W) := gS p₀
    have hbot : (p₀ : PrimeSpectrum K).asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top (p₀ : PrimeSpectrum K).asIdeal).resolve_right p₀.isPrime.ne_top
    have hker : qx.asIdeal = RingHom.ker φ.hom := by
      ext r
      have heq : gS p₀ = Spec.map φ p₀ := by rw [← hφ]
      change r ∈ (gS p₀).asIdeal ↔ φ.hom r = 0
      rw [heq]
      change φ.hom r ∈ (p₀ : PrimeSpectrum K).asIdeal ↔ φ.hom r = 0
      rw [hbot, Ideal.mem_bot]
    have hmax : qx.asIdeal.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      let ψ := Ideal.Quotient.lift qx.asIdeal φ.hom (fun r hr => by
        rw [hker] at hr; exact hr)
      have hinj : Function.Injective ψ := by
        intro a b hab
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        apply Ideal.Quotient.eq.mpr
        rw [hker, RingHom.mem_ker, map_sub, sub_eq_zero]
        exact hab
      have : Finite (Γ(X, W) ⧸ qx.asIdeal) := Finite.of_injective ψ hinj
      exact Finite.isField_of_domain (Γ(X, W) ⧸ qx.asIdeal)
    have hclS : IsClosed ({qx} : Set (Spec Γ(X, W))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal qx).mpr hmax
    have hclW : IsClosed ({gW p₀} : Set W) := by
      have hpre : hWaff.isoSpec.hom ⁻¹' ({qx} : Set (Spec Γ(X, W))) = {gW p₀} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun hz => ?_, fun hz => hz ▸ rfl⟩
        have h1 := congrArg hWaff.isoSpec.inv hz
        change (hWaff.isoSpec.hom ≫ hWaff.isoSpec.inv) z =
          (gW ≫ hWaff.isoSpec.hom ≫ hWaff.isoSpec.inv) p₀ at h1
        simpa using h1
      rw [← hpre]
      exact hclS.preimage hWaff.isoSpec.hom.continuous
    refine ⟨W.ι '' ({gW p₀} : Set W)ᶜ, ?_, W.ι.isOpenEmbedding.isOpenMap _ hclW.isOpen_compl, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hzx
      apply hz
      rw [Set.mem_singleton_iff]
      apply W.ι.isOpenEmbedding.injective
      have : (gW ≫ W.ι) p₀ = x := by rw [hgW, hp₀]
      rw [Set.mem_singleton_iff.mp hzx, ← this]; rfl
    · refine ⟨⟨y, hyW⟩, fun heq => hyx ?_, rfl⟩
      have h1 : W.ι ⟨y, hyW⟩ = (gW ≫ W.ι) p₀ := by
        change W.ι ⟨y, hyW⟩ = W.ι (gW p₀); rw [Set.mem_singleton_iff.mp heq]
      rw [hgW, hp₀] at h1; exact h1
  · exact ⟨(W : Set X), fun z hz hzx => hxW (Set.mem_singleton_iff.mp hzx ▸ hz), W.2, hyW⟩

private lemma finiteType_and_noetherian_of_affine {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (π : X ⟶ baseSpec p) [LocallyOfFiniteType π] (V : X.affineOpens) :
    ∃ f : ZMod p →+* Γ(X, V.1), f.FiniteType ∧ IsNoetherianRing Γ(X, V.1) := by
  have : IsAffine (V.1 : Scheme.{0}) := V.2
  have : IsAffine (baseSpec p) := inferInstanceAs (IsAffine (Spec (CommRingCat.of (ZMod p))))
  have h1 : ((V.1.ι ≫ π).appTop.hom).FiniteType :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (V.1.ι ≫ π) inferInstance
  let e0 := Scheme.ΓSpecIso (CommRingCat.of (ZMod p))
  have h2 : e0.inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso e0.inv).2
  have h3 : V.1.topIso.hom.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso V.1.topIso.hom).2
  let f : ZMod p →+* Γ(X, V.1) :=
    V.1.topIso.hom.hom.comp ((V.1.ι ≫ π).appTop.hom.comp e0.inv.hom)
  have hf : f.FiniteType := h3.comp (h1.comp h2)
  exact ⟨f, hf, by
    let _ : Algebra (ZMod p) Γ(X, V.1) := f.toAlgebra
    have : Algebra.FiniteType (ZMod p) Γ(X, V.1) := hf
    exact Algebra.FiniteType.isNoetherianRing (ZMod p) Γ(X, V.1)⟩

private lemma exists_closed_point_aux {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) (i : ℕ+)
    (V : X.Opens) (hVaff : IsAffineOpen V) (hVU : (V : Set X) ⊆ (C.unionClosed i : Set X)ᶜ)
    [Algebra (ZMod p) Γ(X, V)] [Algebra.FiniteType (ZMod p) Γ(X, V)] [Nontrivial Γ(X, V)] :
    ∃ (m : ℕ+) (x : X), i < m ∧ IsClosed ({x} : Set X) ∧
      x ∈ C.unionClosed m ∧ x ∉ C.unionClosed i := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal Γ(X, V)
  have : Ideal.IsMaximal 𝔪 := h𝔪
  let K := Γ(X, V) ⧸ 𝔪
  let _ : Field K := Ideal.Quotient.field 𝔪
  have : Algebra.FiniteType (ZMod p) K :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom (ZMod p) Γ(X, V) K)
      Ideal.Quotient.mk_surjective
  have : Module.Finite (ZMod p) K := finite_of_finite_type_of_isJacobsonRing (ZMod p) K
  have : Finite K := Module.finite_of_finite (ZMod p)
  let d : ℕ := Module.finrank (ZMod p) K
  have hd : 0 < d := Module.finrank_pos
  let m : ℕ+ := ⟨((i : ℕ) + 1) * d, Nat.mul_pos (Nat.succ_pos _) hd⟩
  have him : i < m := by
    change (i : ℕ) < ((i : ℕ) + 1) * d
    calc (i : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_self _
      _ = ((i : ℕ) + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ ((i : ℕ) + 1) * d := Nat.mul_le_mul_left _ hd
  have hdvd : Module.finrank (ZMod p) K ∣ Module.finrank (ZMod p) (GaloisField p (m : ℕ)) := by
    rw [GaloisField.finrank p m.ne_zero]
    exact dvd_mul_left d ((i : ℕ) + 1)
  obtain ⟨σ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := K) (L := GaloisField p (m : ℕ)) hdvd
  let gK : Spec (CommRingCat.of K) ⟶ X :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)) ≫ hVaff.isoSpec.inv ≫ V.ι
  let p₀ : Spec (CommRingCat.of K) := default
  let x : X := gK p₀
  have hrange : Set.range gK = {x} := by
    ext z; refine ⟨?_, fun hz => hz.symm ▸ ⟨p₀, rfl⟩⟩
    rintro ⟨q, rfl⟩; rw [Subsingleton.elim q p₀]; rfl
  have hcl : IsClosed ({x} : Set X) := isClosed_singleton_of_finite_spec_hom gK x hrange
  have hxnot : x ∉ C.unionClosed i := hVU ((Scheme.Opens.range_ι V).subset ⟨_, rfl⟩)
  let gm : extSpec p m ⟶ X := Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ gK
  have hgm : gm ≫ π = extToBase p m := by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (gm ≫ π)
    refine hψ.symm.trans (congrArg Spec.map ?_)
    apply CommRingCat.hom_ext
    exact Subsingleton.elim ψ.hom (algebraMap (ZMod p) (GaloisField p (m : ℕ)))
  obtain ⟨y, hy⟩ := C.fills m gm hgm
  let q₀ : Spec (CommRingCat.of (GaloisField p (m : ℕ))) := default
  have hxq : gm q₀ = x := by
    change gK (Spec.map (CommRingCat.ofHom σ.toRingHom) q₀) = gK p₀
    rw [Subsingleton.elim (Spec.map (CommRingCat.ofHom σ.toRingHom) q₀) p₀]
  have hxm : x ∈ C.unionClosed m := by
    have h1 : x ∈ Set.range (C.emb m) :=
      ⟨y q₀, (congrArg (fun k : extSpec p m ⟶ X => k q₀) hy).trans hxq⟩
    have h2 : x ∈ ((C.emb m).ker.support : Set X) := (C.emb m).range_subset_ker_support h1
    exact Finset.le_sup (f := fun j => (C.emb j).ker.support)
      (Finset.mem_Icc.mpr ⟨one_le, le_rfl⟩) h2
  exact ⟨m, x, him, hcl, hxm, hxnot⟩

private lemma exists_closed_point_step {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} [LocallyOfFiniteType π] (hdim : 2 ≤ topologicalKrullDim X)
    (C : SpaceFillingCurves π) (i : ℕ+) :
    ∃ (m : ℕ+) (x : X), i < m ∧ IsClosed ({x} : Set X) ∧
      x ∈ C.unionClosed m ∧ x ∉ C.unionClosed i := by
  obtain ⟨u, hu⟩ : ((C.unionClosed i : Set X)ᶜ).Nonempty :=
    Set.nonempty_compl.mpr (unionClosed_ne_univ hdim C i)
  obtain ⟨⟨V, hVaff⟩, huV, hVU⟩ :=
    exists_affineOpen_subset (C.unionClosed i).2.isOpen_compl hu
  obtain ⟨f0, hf0, -⟩ := finiteType_and_noetherian_of_affine π ⟨V, hVaff⟩
  have hne : Nonempty (PrimeSpectrum Γ(X, V)) := ⟨hVaff.isoSpec.hom ⟨u, huV⟩⟩
  have hnt : Nontrivial Γ(X, V) := PrimeSpectrum.nonempty_iff_nontrivial.mp hne
  exact @exists_closed_point_aux p _ X π C i V hVaff hVU f0.toAlgebra hf0 hnt

private lemma exists_birth_sequence {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} [LocallyOfFiniteType π] (hdim : 2 ≤ topologicalKrullDim X)
    (C : SpaceFillingCurves π) :
    ∃ (x : ℕ → X) (k : ℕ → ℕ+),
      (∀ n, IsClosed ({x n} : Set X)) ∧
      (∀ n, x n ∈ C.unionClosed (k n)) ∧
      (∀ n (i : ℕ+), i < k n → x n ∉ C.unionClosed i) ∧
      (∀ n, n < (k n : ℕ)) := by
  classical
  let step : ℕ+ → ℕ+ × X := fun i =>
    let h := exists_closed_point_step hdim C i
    (h.choose, h.choose_spec.choose)
  have hstep : ∀ i : ℕ+, i < (step i).1 ∧ IsClosed ({(step i).2} : Set X) ∧
      (step i).2 ∈ C.unionClosed (step i).1 ∧ (step i).2 ∉ C.unionClosed i := fun i =>
    (exists_closed_point_step hdim C i).choose_spec.choose_spec
  let seq : ℕ → ℕ+ × X := Nat.rec (step 1) (fun _ prev => step prev.1)
  have hge : ∀ n, n + 1 < ((seq n).1 : ℕ) := by
    intro n; induction n with
    | zero => exact (hstep 1).1
    | succ n ih =>
      have hs : ((seq n).1 : ℕ) < ((step (seq n).1).1 : ℕ) := (hstep (seq n).1).1
      change n + 1 + 1 < ((step (seq n).1).1 : ℕ)
      omega
  let x : ℕ → X := fun n => (seq n).2
  have hcl : ∀ n, IsClosed ({x n} : Set X) := fun n => by
    cases n with
    | zero => exact (hstep 1).2.1
    | succ n => exact (hstep (seq n).1).2.1
  have hex : ∀ n, ∃ r : ℕ, ∃ hr : 0 < r, x n ∈ C.unionClosed ⟨r, hr⟩ := fun n => by
    cases n with
    | zero => exact ⟨((seq 0).1 : ℕ), (seq 0).1.2, (hstep 1).2.2.1⟩
    | succ n => exact ⟨((seq (n + 1)).1 : ℕ), (seq (n + 1)).1.2, (hstep (seq n).1).2.2.1⟩
  let k : ℕ → ℕ+ := fun n => ⟨Nat.find (hex n), (Nat.find_spec (hex n)).1⟩
  refine ⟨x, k, hcl, fun n => (Nat.find_spec (hex n)).2, ?_, ?_⟩
  · intro n i hi hmem
    exact Nat.find_min (hex n) hi ⟨i.2, hmem⟩
  · intro n
    cases n with
    | zero => exact (k 0).2
    | succ n =>
      have hnot : x (n + 1) ∉ C.unionClosed (seq n).1 := (hstep (seq n).1).2.2.2
      have hlt : ((seq n).1 : ℕ) < (k (n + 1) : ℕ) := by
        by_contra hnotlt
        have hle : k (n + 1) ≤ (seq n).1 := le_of_not_gt hnotlt
        have hmono : C.unionClosed (k (n + 1)) ≤ C.unionClosed (seq n).1 :=
          Finset.sup_mono (Finset.Icc_subset_Icc_right hle)
        exact hnot (hmono (Nat.find_spec (hex (n + 1))).2)
      exact lt_trans (hge n) hlt

/-! ### Section 2: Skyscraper sheaves, coherence, and closed-immersion pullbacks -/

private lemma liftClosedPoint_le {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) {x : X}
    (hcl : IsClosed ({x} : Set X)) {i : ℕ+} (hmem : x ∈ C.unionClosed i) :
    Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i) ≤
      (X.fromSpecResidueField x).ker := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hcl
  have hsub : (X.fromSpecResidueField x).ker.support ≤ C.unionClosed i := by
    intro z hz
    have hsup : ((X.fromSpecResidueField x).ker.support : Set X) = {x} := by
      rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hcl.closure_eq]
    change z ∈ ((X.fromSpecResidueField x).ker.support : Set X) at hz
    rw [hsup, Set.mem_singleton_iff] at hz
    exact hz ▸ hmem
  calc Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)
      ≤ Scheme.IdealSheafData.vanishingIdeal (X.fromSpecResidueField x).ker.support :=
        Scheme.IdealSheafData.vanishingIdeal_antimono hsub
    _ = (X.fromSpecResidueField x).ker.radical := Scheme.IdealSheafData.vanishingIdeal_support
    _ = (X.fromSpecResidueField x).ker :=
        le_antisymm (Scheme.IdealSheafData.le_ofIdeals_iff.mpr fun U r ⟨n, hn⟩ => by
          have h1 : ((X.fromSpecResidueField x).app U.1).hom (r ^ n) = 0 :=
            Scheme.Hom.ideal_ker_le (X.fromSpecResidueField x) U hn
          rw [map_pow] at h1
          have : IsReduced Γ(Spec (X.residueField x), (X.fromSpecResidueField x) ⁻¹ᵁ U.1) :=
            inferInstance
          exact IsNilpotent.eq_zero ⟨n, h1⟩)
          (fun _ => Ideal.le_radical)

private noncomputable def liftClosedPoint {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) {x : X}
    (hcl : IsClosed ({x} : Set X)) {i : ℕ+} (hmem : x ∈ C.unionClosed i) :
    Spec (X.residueField x) ⟶ C.unionSubscheme i :=
  (X.fromSpecResidueField x).toImage ≫
    Scheme.IdealSheafData.inclusion (liftClosedPoint_le C hcl hmem)

private lemma liftClosedPoint_ι {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) {x : X}
    (hcl : IsClosed ({x} : Set X)) {i : ℕ+} (hmem : x ∈ C.unionClosed i) :
    liftClosedPoint C hcl hmem ≫
      (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)).subschemeι =
      X.fromSpecResidueField x := by
  exact (Category.assoc (X.fromSpecResidueField x).toImage
    (Scheme.IdealSheafData.inclusion (liftClosedPoint_le C hcl hmem)) _).trans
    ((congrArg ((X.fromSpecResidueField x).toImage ≫ ·)
      (Scheme.IdealSheafData.inclusion_subschemeι (liftClosedPoint_le C hcl hmem))).trans
      (Scheme.Hom.toImage_imageι (X.fromSpecResidueField x)))

private lemma liftClosedPoint_closedImmersion {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) {x : X}
    (hcl : IsClosed ({x} : Set X)) {i : ℕ+} (hmem : x ∈ C.unionClosed i) :
    IsClosedImmersion (liftClosedPoint C hcl hmem) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hcl
  let Ii := Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)
  have hci : IsClosedImmersion Ii.subschemeι := inferInstance
  have hcomp : IsClosedImmersion (liftClosedPoint C hcl hmem ≫ Ii.subschemeι) := by
    rw [liftClosedPoint_ι]; infer_instance
  exact @IsClosedImmersion.of_comp_isClosedImmersion _ _ _ (liftClosedPoint C hcl hmem)
    Ii.subschemeι hci hcomp

private lemma liftClosedPoint_step {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} (C : SpaceFillingCurves π) {x : X}
    (hcl : IsClosed ({x} : Set X)) {i : ℕ+} (hmem : x ∈ C.unionClosed i)
    (hmem' : x ∈ C.unionClosed (i + 1)) :
    liftClosedPoint C hcl hmem ≫ C.unionStep i = liftClosedPoint C hcl hmem' := by
  have : Mono (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι :=
    inferInstance
  apply (cancel_mono (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι).mp
  exact (Category.assoc (liftClosedPoint C hcl hmem) (C.unionStep i) _).trans
    ((congrArg (liftClosedPoint C hcl hmem ≫ ·)
      (Scheme.IdealSheafData.inclusion_subschemeι _)).trans
      ((liftClosedPoint_ι C hcl hmem).trans (liftClosedPoint_ι C hcl hmem').symm))

private noncomputable def sky {Z W : Scheme.{0}} (f : W ⟶ Z) : Z.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit.{0} W.ringCatSheaf)

private lemma not_isZero_sky {X Z : Scheme.{0}} (x : X) (e : Spec (X.residueField x) ⟶ Z) :
    ¬ IsZero (sky e) := by
  intro hz
  have h0 : IsZero ((SheafOfModules.evaluation _ (op (⊤ : Z.Opens))).obj (sky e)) :=
    (SheafOfModules.evaluation _ (op (⊤ : Z.Opens))).map_isZero hz
  have hsub : Subsingleton Γ(Spec (X.residueField x), e ⁻¹ᵁ ⊤) :=
    ModuleCat.isZero_iff_subsingleton.mp h0
  have heq : (⊤ : (Spec (X.residueField x)).Opens) = e ⁻¹ᵁ ⊤ := rfl
  let iso : X.residueField x ≅ Γ(Spec (X.residueField x), e ⁻¹ᵁ ⊤) :=
    (Scheme.ΓSpecIso (X.residueField x)).symm ≪≫
      (Spec (X.residueField x)).presheaf.mapIso (eqToIso heq).op
  have hsubK : Subsingleton (X.residueField x) :=
    (ConcreteCategory.bijective_of_isIso iso.hom).1.subsingleton
  exact not_subsingleton (X.residueField x) hsubK

private lemma specPushforwardUnit_tilde {R K : CommRingCat.{0}} (φ : R ⟶ K)
    (hsurj : Function.Surjective φ.hom) :
    ∃ M : ModuleCat.{0} R,
      Module.Finite R M ∧ Nonempty (AlgebraicGeometry.tilde M ≅ sky (Spec.map φ)) := by
  let S : (Spec R).Modules := sky (Spec.map φ)
  have hiso : IsIso S.fromTildeΓ :=
    isIso_fromTildeΓ_pushforward φ (SheafOfModules.unit.{0} (Spec K).ringCatSheaf)
  let M : ModuleCat.{0} R := (moduleSpecΓFunctor (R := R)).obj S
  refine ⟨M, ?_, ⟨@asIso _ _ _ _ S.fromTildeΓ hiso⟩⟩
  let g1 : M := (1 : Γ(Spec K, (Spec.map φ) ⁻¹ᵁ ⊤))
  refine ⟨⟨{g1}, eq_top_iff.mpr fun a _ => ?_⟩⟩
  let eK : Γ(Spec K, ⊤) ≅ K := Scheme.ΓSpecIso K
  have hbijK := ConcreteCategory.bijective_of_isIso eK.hom
  obtain ⟨r, hr⟩ := hsurj (eK.hom.hom (a : Γ(Spec K, ⊤)))
  have hsm : r • g1 = a := by
    apply hbijK.1
    change eK.hom.hom (((Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)) * 1) =
      eK.hom.hom (a : Γ(Spec K, ⊤))
    rw [mul_one]
    have hnat := congrArg (fun k => k.hom ((Scheme.ΓSpecIso R).inv.hom r))
      (Scheme.ΓSpecIso_naturality φ)
    change eK.hom.hom ((Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)) =
      φ.hom ((Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r)) at hnat
    have hri : (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r) = r :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id r
    rw [hnat, hri, hr]
  rw [← hsm]
  exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_singleton_self g1))

private lemma preimage_image_openImmersion {Z U W : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j]
    (f : W ⟶ Z) (fU : W ⟶ U) (hfac : fU ≫ j = f) (V : U.Opens) :
    f ⁻¹ᵁ (j ''ᵁ V) = fU ⁻¹ᵁ V := by
  ext w; change f w ∈ j ''ᵁ V ↔ fU w ∈ V
  rw [← hfac, Scheme.Hom.comp_apply]
  exact ⟨fun ⟨u, hu, heq⟩ => j.isOpenEmbedding.injective heq ▸ hu, fun h => ⟨fU w, h, rfl⟩⟩

private noncomputable def restrictSkyIsoOfFac {Z U W : Scheme.{0}} (j : U ⟶ Z) [IsOpenImmersion j]
    (f : W ⟶ Z) (fU : W ⟶ U) (hfac : fU ≫ j = f) :
    (sky f).restrict j ≅ sky fU := by
  let homApp : ∀ V : U.Opensᵒᵖ, ((sky f).restrict j).val.obj V ⟶ (sky fU).val.obj V :=
    fun V => ModuleCat.ofHom (X := ((sky f).restrict j).val.obj V) (Y := (sky fU).val.obj V)
      { toFun := fun s => (W.presheaf.map (eqToHom
          (preimage_image_openImmersion j f fU hfac V.unop).symm).op).hom s
        map_add' := fun a b => map_add _ a b
        map_smul' := fun r s => by
          let s0 : Γ(W, f ⁻¹ᵁ (j ''ᵁ V.unop)) := s
          have hmul : (r • s : Γ(W, f ⁻¹ᵁ (j ''ᵁ V.unop))) =
              (f.app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r) * s0 := rfl
          let hEq := preimage_image_openImmersion j f fU hfac V.unop
          change (W.presheaf.map (eqToHom hEq.symm).op).hom
              (r • s : Γ(W, f ⁻¹ᵁ (j ''ᵁ V.unop))) =
            ((fU.app V.unop).hom r) * ((W.presheaf.map (eqToHom hEq.symm).op).hom s0)
          rw [hmul, map_mul]
          congr 1
          subst hfac
          have hpre : j ⁻¹ᵁ (j ''ᵁ V.unop) = V.unop := by
            ext u
            exact ⟨fun ⟨u', hu', h⟩ => j.isOpenEmbedding.injective h ▸ hu',
              fun h => ⟨u, h, rfl⟩⟩
          have h2 : (j.appIso V.unop).inv ≫ j.app (j ''ᵁ V.unop) =
              U.presheaf.map (eqToHom hpre).op := j.appIso_inv_app V.unop
          have h2' := congrArg (fun k => k.hom r) h2
          change (j.app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r) =
            (U.presheaf.map (eqToHom hpre).op).hom r at h2'
          have hca : ((fU ≫ j).app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r) =
              (fU.app (j ⁻¹ᵁ (j ''ᵁ V.unop))).hom
                ((j.app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r)) := rfl
          rw [hca, h2']
          have hnat := congrArg (fun k => k.hom r) (fU.naturality (eqToHom hpre).op)
          change (fU.app (j ⁻¹ᵁ (j ''ᵁ V.unop))).hom ((U.presheaf.map (eqToHom hpre).op).hom r) =
            (W.presheaf.map (eqToHom (congrArg (fU ⁻¹ᵁ ·) hpre)).op).hom
              ((fU.app V.unop).hom r) at hnat
          rw [hnat]
          have hpreW : (fU ≫ j) ⁻¹ᵁ (j ''ᵁ V.unop) = fU ⁻¹ᵁ V.unop :=
            congrArg (fU ⁻¹ᵁ ·) hpre
          have hmc : W.presheaf.map (eqToHom hpreW).op ≫ W.presheaf.map (eqToHom hEq.symm).op =
              𝟙 Γ(W, fU ⁻¹ᵁ V.unop) :=
            (W.presheaf.map_comp (eqToHom hpreW).op (eqToHom hEq.symm).op).symm.trans
              (by rw [← op_comp, eqToHom_trans, eqToHom_refl, op_id]; exact W.presheaf.map_id _)
          exact congrArg (fun k => k.hom ((fU.app V.unop).hom r)) hmc }
  let invApp : ∀ V : U.Opensᵒᵖ, (sky fU).val.obj V ⟶ ((sky f).restrict j).val.obj V :=
    fun V => ModuleCat.ofHom (X := (sky fU).val.obj V) (Y := ((sky f).restrict j).val.obj V)
      { toFun := fun s => (W.presheaf.map (eqToHom
          (preimage_image_openImmersion j f fU hfac V.unop)).op).hom s
        map_add' := fun a b => map_add _ a b
        map_smul' := fun r s => by
          let s0 : Γ(W, fU ⁻¹ᵁ V.unop) := s
          have hmul : (r • s : Γ(W, fU ⁻¹ᵁ V.unop)) = (fU.app V.unop).hom r * s0 := rfl
          let hEq := preimage_image_openImmersion j f fU hfac V.unop
          change (W.presheaf.map (eqToHom hEq).op).hom (r • s : Γ(W, fU ⁻¹ᵁ V.unop)) =
            (f.app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r) *
              ((W.presheaf.map (eqToHom hEq).op).hom s0)
          rw [hmul, map_mul]
          congr 1
          subst hfac
          have hpre : j ⁻¹ᵁ (j ''ᵁ V.unop) = V.unop := by
            ext u
            exact ⟨fun ⟨u', hu', h⟩ => j.isOpenEmbedding.injective h ▸ hu',
              fun h => ⟨u, h, rfl⟩⟩
          have h2 : (j.appIso V.unop).inv ≫ j.app (j ''ᵁ V.unop) =
              U.presheaf.map (eqToHom hpre).op := j.appIso_inv_app V.unop
          have h2' := congrArg (fun k => k.hom r) h2
          change (j.app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r) =
            (U.presheaf.map (eqToHom hpre).op).hom r at h2'
          have hca : ((fU ≫ j).app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r) =
              (fU.app (j ⁻¹ᵁ (j ''ᵁ V.unop))).hom
                ((j.app (j ''ᵁ V.unop)).hom ((j.appIso V.unop).inv.hom r)) := rfl
          rw [hca, h2']
          have hnat := congrArg (fun k => k.hom r) (fU.naturality (eqToHom hpre).op)
          change (fU.app (j ⁻¹ᵁ (j ''ᵁ V.unop))).hom ((U.presheaf.map (eqToHom hpre).op).hom r) =
            (W.presheaf.map (eqToHom (congrArg (fU ⁻¹ᵁ ·) hpre)).op).hom
              ((fU.app V.unop).hom r) at hnat
          exact hnat.symm }
  refine
    { hom := { val := { app := homApp, naturality := fun {V₁ V₂} i => ?_ } }
      inv := { val := { app := invApp, naturality := fun {V₁ V₂} i => ?_ } }
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · ext s
    let h1 := preimage_image_openImmersion j f fU hfac V₁.unop
    let h2 := preimage_image_openImmersion j f fU hfac V₂.unop
    have hmc : W.presheaf.map (homOfLE (fun w (hw : f w ∈ j ''ᵁ V₂.unop) =>
          leOfHom ((Scheme.Hom.opensFunctor j).map i.unop) hw)).op ≫
        W.presheaf.map (eqToHom h2.symm).op =
        W.presheaf.map (eqToHom h1.symm).op ≫
          W.presheaf.map (homOfLE (fun w (hw : fU w ∈ V₂.unop) => leOfHom i.unop hw)).op := by
      rw [← W.presheaf.map_comp, ← W.presheaf.map_comp]; rfl
    exact congrArg (fun k => k.hom s) hmc
  · ext s
    let h1 := preimage_image_openImmersion j f fU hfac V₁.unop
    let h2 := preimage_image_openImmersion j f fU hfac V₂.unop
    have hmc : W.presheaf.map (homOfLE (fun w (hw : fU w ∈ V₂.unop) =>
          leOfHom i.unop hw)).op ≫ W.presheaf.map (eqToHom h2).op =
        W.presheaf.map (eqToHom h1).op ≫
          W.presheaf.map (homOfLE (fun w (hw : f w ∈ j ''ᵁ V₂.unop) =>
            leOfHom ((Scheme.Hom.opensFunctor j).map i.unop) hw)).op := by
      rw [← W.presheaf.map_comp, ← W.presheaf.map_comp]; rfl
    exact congrArg (fun k => k.hom s) hmc
  · apply SheafOfModules.hom_ext; ext V s
    let h1 := preimage_image_openImmersion j f fU hfac V.unop
    have hmc : W.presheaf.map (eqToHom h1.symm).op ≫ W.presheaf.map (eqToHom h1).op =
        𝟙 Γ(W, f ⁻¹ᵁ (j ''ᵁ V.unop)) := by
      rw [← W.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
    exact congrArg (fun k => k.hom s) hmc
  · apply SheafOfModules.hom_ext; ext V s
    let h1 := preimage_image_openImmersion j f fU hfac V.unop
    have hmc : W.presheaf.map (eqToHom h1).op ≫ W.presheaf.map (eqToHom h1.symm).op =
        𝟙 Γ(W, fU ⁻¹ᵁ V.unop) := by
      rw [← W.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
    exact congrArg (fun k => k.hom s) hmc

private lemma isCoherent_of_affine_tilde {Z : Scheme.{0}} (M : Z.Modules)
    (h : ∀ U : Z.affineOpens, ∃ N : ModuleCat.{0} Γ(Z, U.1),
      Module.Finite Γ(Z, U.1) N ∧
      Nonempty (AlgebraicGeometry.tilde N ≅ M.restrict (U.2.isoSpec.inv ≫ U.1.ι))) :
    isCoherent Z M := by
  have hpres : ∀ U : Z.affineOpens,
      ∃ P : (M.over U.1).Presentation, Finite P.generators.I := by
    intro U
    obtain ⟨N, hNfin, ⟨eN⟩⟩ := h U
    obtain ⟨s, hs⟩ := @Module.Finite.fg_top _ _ _ _ _ hNfin
    let sSet : Set (N : Type) := (s : Set (N : Type))
    let Krel := LinearMap.ker
      (Finsupp.linearCombination (Γ(Z, U.1) : Type) (Subtype.val : sSet → (N : Type)))
    let P0 : (AlgebraicGeometry.tilde N).Presentation :=
      AlgebraicGeometry.presentationTilde N sSet hs
        (Krel : Set (sSet →₀ (Γ(Z, U.1) : Type))) (Submodule.span_eq Krel)
    let P1 : (M.restrict (U.2.isoSpec.inv ≫ U.1.ι)).Presentation :=
      @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eN.hom (Iso.isIso_hom eN) P0
    let P2 : ((M.restrict (U.2.isoSpec.inv ≫ U.1.ι)).restrict U.2.isoSpec.hom).Presentation :=
      Scheme.Modules.presentationRestrict U.2.isoSpec.hom P1
    have heq : U.2.isoSpec.hom ≫ U.2.isoSpec.inv ≫ U.1.ι = U.1.ι := by simp
    let eU : (M.restrict (U.2.isoSpec.inv ≫ U.1.ι)).restrict U.2.isoSpec.hom ≅
        M.restrict U.1.ι :=
      ((Scheme.Modules.restrictFunctorComp _ _).symm.app M) ≪≫
        (Scheme.Modules.restrictFunctorCongr heq).app M
    let P3 : (M.restrict U.1.ι).Presentation :=
      @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eU.hom (Iso.isIso_hom eU) P2
    let F := (Scheme.Modules.overEquiv U.1).inverse
    have hpcF : PreservesColimitsOfSize.{0, 0} F :=
      Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.overEquiv U.1).symm.toAdjunction
    let η : SheafOfModules.unit.{0} (Z.ringCatSheaf.over U.1) ≅
        F.obj (SheafOfModules.unit.{0} U.1.toScheme.ringCatSheaf) :=
      (Scheme.Modules.overEquiv U.1).unitIso.app
        (SheafOfModules.unit.{0} (Z.ringCatSheaf.over U.1))
    let P4 := @SheafOfModules.Presentation.map _ _ _ _ _ _ _ _ _ _ _ _ _ P3 F hpcF η
    let eOv : F.obj (M.restrict U.1.ι) ≅ M.over U.1 :=
      (F.mapIso ((Scheme.Modules.overFunctorEquiv U.1).symm.app M)) ≪≫
        ((Scheme.Modules.overEquiv U.1).unitIso.symm.app (M.over U.1))
    let P5 : (M.over U.1).Presentation :=
      @SheafOfModules.Presentation.ofIsIso _ _ _ _ _ _ _ _ eOv.hom (Iso.isIso_hom eOv) P4
    exact ⟨P5, inferInstanceAs (Finite sSet)⟩
  have hcov : (Opens.grothendieckTopology Z).CoversTop (fun U : Z.affineOpens => U.1) := by
    intro V z hzV
    obtain ⟨U, hzU, -⟩ := exists_affineOpen_subset isOpen_univ (Set.mem_univ z)
    exact ⟨U.1 ⊓ V, homOfLE inf_le_right, ⟨U, ⟨homOfLE inf_le_left⟩⟩, hzU, hzV⟩
  refine ⟨?_, ?_⟩
  · exact SheafOfModules.QuasicoherentData.isQuasicoherent
      { I := Z.affineOpens
        X := fun U => U.1
        coversTop := hcov
        presentation := fun U => (hpres U).choose }
  · exact ⟨{ I := Z.affineOpens
             X := fun U => U.1
             coversTop := hcov
             generators := fun U => (hpres U).choose.generators },
           ⟨fun U => ⟨(hpres U).choose_spec⟩⟩⟩

private lemma subsingleton_of_isTerminal_commRing {R : CommRingCat.{0}} (hT : IsTerminal R) :
    Subsingleton R := by
  have h1 : CommRingCat.of PUnit ⟶ R := hT.from (CommRingCat.of PUnit)
  have h2 : R ⟶ CommRingCat.of PUnit := CommRingCat.ofHom
    { toFun := fun _ => PUnit.unit, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hid : h2 ≫ h1 = 𝟙 R := hT.hom_ext _ _
  exact ⟨fun a b => by
    have ha := ConcreteCategory.congr_hom hid a
    have hb := ConcreteCategory.congr_hom hid b
    exact ha.symm.trans hb⟩

private lemma subsingleton_of_isTerminal_ab {A : Ab.{0}} (hT : IsTerminal A) :
    Subsingleton A := by
  let h1 : AddCommGrpCat.of PUnit ⟶ A := hT.from (AddCommGrpCat.of PUnit)
  let h2 : A ⟶ AddCommGrpCat.of PUnit := AddCommGrpCat.ofHom
    { toFun := fun _ => PUnit.unit, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hid : h2 ≫ h1 = 𝟙 A := hT.hom_ext _ _
  exact ⟨fun a b => (ConcreteCategory.congr_hom hid a).symm.trans
    (ConcreteCategory.congr_hom hid b)⟩

private lemma isCoherent_biproduct_sky {Z : Scheme.{0}} {ι : Type} [Finite ι]
    (K : ι → CommRingCat.{0}) (hK : ∀ a, IsField (K a : Type))
    (e : ∀ a, Spec (K a) ⟶ Z) (he : ∀ a, IsClosedImmersion (e a))
    [HasBiproduct (fun a : ι => sky (e a))] :
    isCoherent Z (⨁ fun a : ι => sky (e a)) := by
  refine isCoherent_of_affine_tilde _ fun U => ?_
  let j : Spec Γ(Z, U.1) ⟶ Z := U.2.isoSpec.inv ≫ U.1.ι
  have hcomp : ∀ a : ι, ∃ N : ModuleCat.{0} Γ(Z, U.1),
      Module.Finite Γ(Z, U.1) N ∧
      Nonempty (AlgebraicGeometry.tilde N ≅ (sky (e a)).restrict j) := by
    intro a
    have huniq : Unique (Spec (K a)) := by
      let _ : Field (K a) := (hK a).toField
      exact inferInstanceAs (Unique (Spec (CommRingCat.of (K a))))
    let p₀ : Spec (K a) := huniq.default
    have : IsClosedImmersion (e a) := he a
    by_cases hz : e a p₀ ∈ Set.range j
    · have hrange : Set.range (e a) ⊆ Set.range j := by
        rintro _ ⟨q, rfl⟩; rw [huniq.uniq q]; exact hz
      let eS : Spec (K a) ⟶ Spec Γ(Z, U.1) := IsOpenImmersion.lift j (e a) hrange
      have heS : eS ≫ j = e a := IsOpenImmersion.lift_fac j (e a) hrange
      have : IsClosedImmersion (eS ≫ j) := by rw [heS]; infer_instance
      have : IsPreimmersion (eS ≫ j) := inferInstance
      have : IsPreimmersion eS := IsPreimmersion.of_comp eS j
      have hclS : IsClosed (Set.range eS) := by
        have hpre : Set.range eS = j ⁻¹' Set.range (e a) := by
          ext q; constructor
          · rintro ⟨w, rfl⟩; exact ⟨w, by rw [← heS, Scheme.Hom.comp_apply]⟩
          · rintro ⟨w, hw⟩
            rw [← heS, Scheme.Hom.comp_apply] at hw
            exact ⟨w, j.isOpenEmbedding.injective hw⟩
        rw [hpre]
        exact (e a).isClosedEmbedding.isClosed_range.preimage j.continuous
      have : IsClosedImmersion eS := IsClosedImmersion.of_isPreimmersion eS hclS
      obtain ⟨φ, hφ⟩ := Spec.map_surjective eS
      have : IsClosedImmersion (Spec.map φ) := by rw [hφ]; infer_instance
      have hsurj : Function.Surjective φ.hom := by
        have hs := IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map φ)
        have hnat := Scheme.ΓSpecIso_naturality φ
        intro y
        obtain ⟨s, hs'⟩ := hs.2 ((Scheme.ΓSpecIso (K a)).inv.hom y)
        refine ⟨(Scheme.ΓSpecIso Γ(Z, U.1)).hom.hom s, ?_⟩
        have h1 := congrArg (fun k => k.hom s) hnat
        change (Scheme.ΓSpecIso (K a)).hom.hom ((Spec.map φ).appTop.hom s) =
          φ.hom ((Scheme.ΓSpecIso Γ(Z, U.1)).hom.hom s) at h1
        rw [← h1, hs']
        exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (K a)).inv_hom_id y
      obtain ⟨N, hN, ⟨eN⟩⟩ := specPushforwardUnit_tilde φ hsurj
      exact ⟨N, hN,
        ⟨eN ≪≫ (Scheme.Modules.pushforwardCongr hφ).app _ ≪≫
          (restrictSkyIsoOfFac j (e a) eS heS).symm⟩⟩
    · let N : ModuleCat.{0} Γ(Z, U.1) := ModuleCat.of Γ(Z, U.1) PUnit
      have hzN : IsZero (AlgebraicGeometry.tilde N) :=
        (AlgebraicGeometry.tilde.functor Γ(Z, U.1)).map_isZero (ModuleCat.isZero_of_subsingleton N)
      have hzS : IsZero ((sky (e a)).restrict j) := by
        rw [IsZero.iff_id_eq_zero]
        apply SheafOfModules.hom_ext
        ext W y
        have hemp : (e a) ⁻¹ᵁ (j ''ᵁ W.unop) = ⊥ := by
          ext q
          change e a q ∈ (j ''ᵁ W.unop : Set Z) ↔ False
          rw [iff_false, huniq.uniq q]
          rintro ⟨w, _, hw⟩
          exact hz ⟨w, hw⟩
        have hsub : Subsingleton Γ(Spec (K a), (e a) ⁻¹ᵁ (j ''ᵁ W.unop)) := by
          rw [hemp]
          exact subsingleton_of_isTerminal_commRing (Spec (K a)).sheaf.isTerminalOfEmpty
        exact hsub.elim _ _
      exact ⟨N, inferInstance, ⟨hzN.iso hzS⟩⟩
  let N : ι → ModuleCat.{0} Γ(Z, U.1) := fun a => (hcomp a).choose
  have hfin : ∀ a, Module.Finite Γ(Z, U.1) (N a) := fun a => (hcomp a).choose_spec.1
  let eN : ∀ a, AlgebraicGeometry.tilde (N a) ≅ (sky (e a)).restrict j :=
    fun a => (hcomp a).choose_spec.2.some
  have : HasFiniteBiproducts (ModuleCat.{0} Γ(Z, U.1)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have : HasBiproduct N := HasBiproductsOfShape.has_biproduct N
  let Mtot : ModuleCat.{0} Γ(Z, U.1) := ⨁ N
  have hMfin : Module.Finite Γ(Z, U.1) Mtot := by
    have : Fintype ι := Fintype.ofFinite ι
    let toM : (∀ a : ι, N a) →ₗ[Γ(Z, U.1)] Mtot :=
      { toFun := fun f => ∑ a : ι, (biproduct.ι N a).hom (f a)
        map_add' := fun f g => by
          simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
    have hsurj : Function.Surjective toM := fun m => by
      refine ⟨fun a => (biproduct.π N a).hom m, ?_⟩
      have htot := congrArg (fun k : Mtot ⟶ Mtot => k.hom m) (biproduct.total (f := N))
      rw [ModuleCat.hom_sum, LinearMap.sum_apply] at htot
      exact htot
    exact Module.Finite.of_surjective toM hsurj
  have : HasFiniteBiproducts (SheafOfModules.{0} (Spec Γ(Z, U.1)).ringCatSheaf) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have hshS : HasBiproductsOfShape ι (Spec Γ(Z, U.1)).Modules :=
    inferInstanceAs (HasBiproductsOfShape ι (SheafOfModules.{0} (Spec Γ(Z, U.1)).ringCatSheaf))
  have : HasBiproduct ((AlgebraicGeometry.tilde.functor Γ(Z, U.1)).obj ∘ N) :=
    @HasBiproductsOfShape.has_biproduct _ _ _ _ hshS _
  have : HasBiproduct ((Scheme.Modules.restrictFunctor j).obj ∘ fun a => sky (e a)) :=
    @HasBiproductsOfShape.has_biproduct _ _ _ _ hshS _
  have : (Scheme.Modules.restrictFunctor j).Additive :=
    { map_add := by intro _ _ _ _; apply SheafOfModules.hom_ext; rfl }
  have : Fintype ι := Fintype.ofFinite ι
  have : PreservesBiproductsOfShape ι (Scheme.Modules.restrictFunctor j) :=
    inferInstance
  let eTot : AlgebraicGeometry.tilde Mtot ≅ (⨁ fun a => sky (e a)).restrict j :=
    ((AlgebraicGeometry.tilde.functor Γ(Z, U.1)).mapBiproduct N) ≪≫
      biproduct.mapIso eN ≪≫
      ((Scheme.Modules.restrictFunctor j).mapBiproduct (fun a => sky (e a))).symm
  exact ⟨Mtot, hMfin, ⟨eTot⟩⟩

/-- For any closed immersion `ι : Z ⟶ Z'`, `pushforward ι : Z.Modules ⥤ Z'.Modules` is fully
faithful. -/
private lemma exists_preimage_open {Z Z' : Scheme.{0}} (ι : Z ⟶ Z') [IsClosedImmersion ι]
    (U : Z.Opens) : ∃ W : Z'.Opens, ι ⁻¹ᵁ W = U := by
  obtain ⟨W, hW, hWU⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.mp U.2
  exact ⟨⟨W, hW⟩, Opens.ext hWU⟩

private noncomputable def pfPreimageApp {Z Z' : Scheme.{0}} (ι : Z ⟶ Z') [IsClosedImmersion ι]
    {M T : Z.Modules} (h : (Scheme.Modules.pushforward ι).obj M ⟶
      (Scheme.Modules.pushforward ι).obj T) (U : Z.Opens) (m : M.val.obj (op U)) :
    T.val.obj (op U) :=
  (T.val.map (eqToHom (exists_preimage_open ι U).choose_spec.symm).op)
    ((h.val.app (op (exists_preimage_open ι U).choose))
      ((M.val.map (eqToHom (exists_preimage_open ι U).choose_spec).op) m))

private lemma pfPreimageApp_eq {Z Z' : Scheme.{0}} (ι : Z ⟶ Z') [IsClosedImmersion ι]
    {M T : Z.Modules} (h : (Scheme.Modules.pushforward ι).obj M ⟶
      (Scheme.Modules.pushforward ι).obj T)
    (U : Z.Opens) (W : Z'.Opens) (hW : ι ⁻¹ᵁ W = U) (m : M.val.obj (op U)) :
    pfPreimageApp ι h U m =
      (T.val.map (eqToHom hW.symm).op) ((h.val.app (op W)) ((M.val.map (eqToHom hW).op) m)) := by
  have step : ∀ (Wa Wb : Z'.Opens) (ha : ι ⁻¹ᵁ Wa = U) (hb : ι ⁻¹ᵁ Wb = U) (hle : Wb ≤ Wa),
      (T.val.map (eqToHom ha.symm).op) ((h.val.app (op Wa)) ((M.val.map (eqToHom ha).op) m)) =
        (T.val.map (eqToHom hb.symm).op)
          ((h.val.app (op Wb)) ((M.val.map (eqToHom hb).op) m)) := by
    intro Wa Wb ha hb hle
    have hn := ConcreteCategory.congr_hom (h.val.naturality (homOfLE hle).op)
      ((M.val.map (eqToHom ha).op) m)
    have hT : (T.val.map (eqToHom hb.symm).op)
        (((Scheme.Modules.pushforward ι).obj T).val.map (homOfLE hle).op
          ((h.val.app (op Wa)) ((M.val.map (eqToHom ha).op) m))) =
        (T.val.map (eqToHom ha.symm).op)
          ((h.val.app (op Wa)) ((M.val.map (eqToHom ha).op) m)) := by
      change (T.presheaf.map (homOfLE _).op ≫ T.presheaf.map (eqToHom hb.symm).op) _ =
        (T.presheaf.map (eqToHom ha.symm).op) _
      rw [← T.presheaf.map_comp]; rfl
    have hM : ((Scheme.Modules.pushforward ι).obj M).val.map (homOfLE hle).op
        ((M.val.map (eqToHom ha).op) m) = (M.val.map (eqToHom hb).op) m := by
      change (M.presheaf.map (eqToHom ha).op ≫ M.presheaf.map (homOfLE _).op) m =
        (M.presheaf.map (eqToHom hb).op) m
      rw [← M.presheaf.map_comp]; rfl
    have hn' : (((Scheme.Modules.pushforward ι).obj T).val.map (homOfLE hle).op)
        ((h.val.app (op Wa)) ((M.val.map (eqToHom ha).op) m)) =
        (h.val.app (op Wb)) (((Scheme.Modules.pushforward ι).obj M).val.map (homOfLE hle).op
          ((M.val.map (eqToHom ha).op) m)) := hn.symm
    rw [← hT, hn', hM]
  let W₀ := (exists_preimage_open ι U).choose
  have hW₀ : ι ⁻¹ᵁ W₀ = U := (exists_preimage_open ι U).choose_spec
  let W₁ : Z'.Opens := W₀ ⊓ W
  have hW₁ : ι ⁻¹ᵁ W₁ = U := by
    ext z; change ι z ∈ (W₀ : Set Z') ∧ ι z ∈ (W : Set Z') ↔ z ∈ U
    have h0 : ι z ∈ (W₀ : Set Z') ↔ z ∈ U := by rw [← hW₀]; rfl
    have h1 : ι z ∈ (W : Set Z') ↔ z ∈ U := by rw [← hW]; rfl
    rw [h0, h1, and_self]
  exact (step W₀ W₁ hW₀ hW₁ inf_le_left).trans (step W W₁ hW hW₁ inf_le_right).symm

private noncomputable def pushforwardFullyFaithfulOfClosedImmersion {Z Z' : Scheme.{0}}
    (ι : Z ⟶ Z') [IsClosedImmersion ι] :
    (Scheme.Modules.pushforward ι).FullyFaithful where
  preimage {M T} h := by
    have hnat : ∀ {U V : Z.Opens} (hle : V ≤ U) (m : M.val.obj (op U)),
        pfPreimageApp ι h V ((M.val.map (homOfLE hle).op) m) =
          (T.val.map (homOfLE hle).op) (pfPreimageApp ι h U m) := by
      intro U V hle m
      obtain ⟨WU, hWU⟩ := exists_preimage_open ι U
      obtain ⟨WV, hWV⟩ := exists_preimage_open ι V
      let WV' : Z'.Opens := WU ⊓ WV
      have hWV' : ι ⁻¹ᵁ WV' = V := by
        ext z; change ι z ∈ (WU : Set Z') ∧ ι z ∈ (WV : Set Z') ↔ z ∈ V
        have h1 : ι z ∈ (WU : Set Z') ↔ z ∈ U := by rw [← hWU]; rfl
        have h2 : ι z ∈ (WV : Set Z') ↔ z ∈ V := by rw [← hWV]; rfl
        rw [h1, h2]; exact ⟨fun h => h.2, fun h => ⟨hle h, h⟩⟩
      rw [pfPreimageApp_eq ι h U WU hWU m,
        pfPreimageApp_eq ι h V WV' hWV' ((M.val.map (homOfLE hle).op) m)]
      have hn := ConcreteCategory.congr_hom
        (h.val.naturality (homOfLE (inf_le_left : WV' ≤ WU)).op)
        ((M.val.map (eqToHom hWU).op) m)
      have hM : ((Scheme.Modules.pushforward ι).obj M).val.map
          (homOfLE (inf_le_left : WV' ≤ WU)).op ((M.val.map (eqToHom hWU).op) m) =
          (M.val.map (eqToHom hWV').op) ((M.val.map (homOfLE hle).op) m) := by
        change (M.presheaf.map (eqToHom hWU).op ≫ M.presheaf.map (homOfLE _).op) m =
          (M.presheaf.map (homOfLE hle).op ≫ M.presheaf.map (eqToHom hWV').op) m
        rw [← M.presheaf.map_comp, ← M.presheaf.map_comp]; rfl
      have hT : (T.val.map (eqToHom hWV'.symm).op)
          (((Scheme.Modules.pushforward ι).obj T).val.map
            (homOfLE (inf_le_left : WV' ≤ WU)).op
            ((h.val.app (op WU)) ((M.val.map (eqToHom hWU).op) m))) =
          (T.val.map (homOfLE hle).op)
            ((T.val.map (eqToHom hWU.symm).op)
              ((h.val.app (op WU)) ((M.val.map (eqToHom hWU).op) m))) := by
        change (T.presheaf.map (homOfLE _).op ≫ T.presheaf.map (eqToHom hWV'.symm).op) _ =
          (T.presheaf.map (eqToHom hWU.symm).op ≫ T.presheaf.map (homOfLE hle).op) _
        rw [← T.presheaf.map_comp, ← T.presheaf.map_comp]; rfl
      have hn' : (h.val.app (op WV'))
          (((Scheme.Modules.pushforward ι).obj M).val.map
            (homOfLE (inf_le_left : WV' ≤ WU)).op ((M.val.map (eqToHom hWU).op) m)) =
          (((Scheme.Modules.pushforward ι).obj T).val.map
            (homOfLE (inf_le_left : WV' ≤ WU)).op)
            ((h.val.app (op WU)) ((M.val.map (eqToHom hWU).op) m)) := hn
      rw [← hM, hn', hT]
    have hsmul : ∀ (U₀ : Z.Opens) (r : Z.ringCatSheaf.obj.obj (op U₀))
        (m : M.val.obj (op U₀)),
        pfPreimageApp ι h U₀ (r • m) = r • pfPreimageApp ι h U₀ m := by
      intro U₀ r m
      let Tsheaf : TopCat.Sheaf Ab Z := ⟨T.presheaf, T.isSheaf⟩
      apply TopCat.Presheaf.section_ext Tsheaf U₀ _ _
      intro z hzU
      obtain ⟨g', hg'⟩ := ι.stalkMap_surjective z
        (Z.presheaf.germ U₀ z hzU r)
      obtain ⟨W₁, hzW₁, s, rfl⟩ := Z'.presheaf.exists_germ_eq g'
      have heq_germ : Z.presheaf.germ (ι ⁻¹ᵁ W₁) z hzW₁ ((ι.app W₁).hom s) =
          Z.presheaf.germ U₀ z hzU r := by
        simpa [Scheme.Hom.germ_stalkMap_apply] using hg'
      obtain ⟨V₁, hzV₁, hV₁W, hV₁U, hres⟩ := Z.presheaf.germ_eq z hzW₁ hzU _ r heq_germ
      obtain ⟨WV, hWV⟩ := exists_preimage_open ι V₁
      let W₂ : Z'.Opens := W₁ ⊓ WV
      have hW₂ : ι ⁻¹ᵁ W₂ = V₁ := by
        ext y; change ι y ∈ (W₁ : Set Z') ∧ ι y ∈ (WV : Set Z') ↔ y ∈ V₁
        have h2 : ι y ∈ (WV : Set Z') ↔ y ∈ V₁ := by rw [← hWV]; rfl
        rw [h2]; exact ⟨fun hk => hk.2, fun hk => ⟨leOfHom hV₁W hk, hk⟩⟩
      let s₂ : Γ(Z', W₂) := (Z'.presheaf.map (homOfLE inf_le_left).op).hom s
      have hV₁Ule : V₁ ≤ U₀ := leOfHom hV₁U
      have hs₂ : (Z.ringCatSheaf.obj.map (eqToHom hW₂.symm).op).hom ((ι.app W₂).hom s₂) =
          (Z.ringCatSheaf.obj.map (homOfLE hV₁Ule).op).hom r := by
        have hres' : (Z.presheaf.map hV₁W.op).hom ((ι.app W₁).hom s) =
            (Z.ringCatSheaf.obj.map (homOfLE hV₁Ule).op).hom r := hres
        rw [← hres']
        have hnatι := congrArg (fun k => k.hom s)
          (ι.naturality (homOfLE (inf_le_left : W₂ ≤ W₁)).op)
        change (ι.app W₂).hom s₂ =
          (Z.presheaf.map (homOfLE _).op).hom ((ι.app W₁).hom s) at hnatι
        change (Z.presheaf.map (eqToHom hW₂.symm).op).hom ((ι.app W₂).hom s₂) = _
        rw [hnatι]
        exact congrArg (fun k => k.hom ((ι.app W₁).hom s))
          ((Z.presheaf.map_comp (homOfLE _).op (eqToHom hW₂.symm).op).symm.trans rfl)
      have hg1 := T.presheaf.germ_res_apply (homOfLE hV₁Ule) z hzV₁ (pfPreimageApp ι h U₀ (r • m))
      have hg2 := T.presheaf.germ_res_apply (homOfLE hV₁Ule) z hzV₁ (r • pfPreimageApp ι h U₀ m)
      refine hg1.symm.trans (Eq.trans ?_ hg2)
      congr 1
      change (T.val.map (homOfLE hV₁Ule).op) (pfPreimageApp ι h U₀ (r • m)) =
        (T.val.map (homOfLE hV₁Ule).op) (r • pfPreimageApp ι h U₀ m)
      rw [← hnat hV₁Ule (r • m), PresheafOfModules.map_smul, PresheafOfModules.map_smul,
        ← hnat hV₁Ule m]
      rw [← hs₂]
      let r₂ := (Z.ringCatSheaf.obj.map (eqToHom hW₂.symm).op).hom ((ι.app W₂).hom s₂)
      let m₁ := (M.val.map (homOfLE hV₁Ule).op) m
      refine (pfPreimageApp_eq ι h V₁ W₂ hW₂ (r₂ • m₁)).trans
        (Eq.trans ?_ (congrArg (r₂ • ·) (pfPreimageApp_eq ι h V₁ W₂ hW₂ m₁).symm))
      let m₂ : ((Scheme.Modules.pushforward ι).obj M).val.obj (op W₂) :=
        (M.val.map (eqToHom hW₂).op) m₁
      let s₂r : Z'.ringCatSheaf.obj.obj (op W₂) := s₂
      have hsmM : ((M.val.map (eqToHom hW₂).op) (r₂ • m₁) :
          ((Scheme.Modules.pushforward ι).obj M).val.obj (op W₂)) = s₂r • m₂ := by
        refine (PresheafOfModules.map_smul M.val (eqToHom hW₂).op r₂ m₁).trans ?_
        have hrc : (Z.ringCatSheaf.obj.map (eqToHom hW₂).op).hom r₂ =
            ((ι.app W₂).hom s₂ : Z.ringCatSheaf.obj.obj (op (ι ⁻¹ᵁ W₂))) :=
          congrArg (fun k => k.hom ((ι.app W₂).hom s₂))
            ((Z.presheaf.map_comp (eqToHom hW₂.symm).op (eqToHom hW₂).op).symm.trans
              (Z.presheaf.map_id (op (ι ⁻¹ᵁ W₂))))
        exact congrArg (fun a : Z.ringCatSheaf.obj.obj (op (ι ⁻¹ᵁ W₂)) =>
          (a • ((M.val.map (eqToHom hW₂).op) m₁ : M.val.obj (op (ι ⁻¹ᵁ W₂))))) hrc
      refine (congrArg (fun y => (T.val.map (eqToHom hW₂.symm).op) ((h.val.app (op W₂)) y))
        hsmM).trans ?_
      refine (congrArg (T.val.map (eqToHom hW₂.symm).op)
        ((h.val.app (op W₂)).hom.map_smul s₂r m₂)).trans ?_
      exact (PresheafOfModules.map_smul T.val (eqToHom hW₂.symm).op ((ι.app W₂).hom s₂) _)
    exact ⟨{ app := fun U => ModuleCat.ofHom
               { toFun := pfPreimageApp ι h U.unop
                 map_add' := fun a b => by
                   unfold pfPreimageApp
                   set hW := (exists_preimage_open ι U.unop).choose_spec
                   set W₀ := (exists_preimage_open ι U.unop).choose
                   have h1 : (M.val.map (eqToHom hW).op) (a + b) =
                       (M.val.map (eqToHom hW).op) a + (M.val.map (eqToHom hW).op) b :=
                     map_add (M.val.map (eqToHom hW).op).hom a b
                   have h2 : (h.val.app (op W₀))
                       ((M.val.map (eqToHom hW).op) a + (M.val.map (eqToHom hW).op) b) =
                       (h.val.app (op W₀)) ((M.val.map (eqToHom hW).op) a) +
                         (h.val.app (op W₀)) ((M.val.map (eqToHom hW).op) b) :=
                     map_add (h.val.app (op W₀)).hom _ _
                   have h3 : (T.val.map (eqToHom hW.symm).op)
                       ((h.val.app (op W₀)) ((M.val.map (eqToHom hW).op) a) +
                         (h.val.app (op W₀)) ((M.val.map (eqToHom hW).op) b)) =
                       (T.val.map (eqToHom hW.symm).op)
                         ((h.val.app (op W₀)) ((M.val.map (eqToHom hW).op) a)) +
                       (T.val.map (eqToHom hW.symm).op)
                         ((h.val.app (op W₀)) ((M.val.map (eqToHom hW).op) b)) :=
                     map_add (T.val.map (eqToHom hW.symm).op).hom _ _
                   exact (congrArg (fun x => (T.val.map (eqToHom hW.symm).op)
                     ((h.val.app (op W₀)) x)) h1).trans (h2 ▸ h3)
                 map_smul' := fun r m => hsmul U.unop r m }
             naturality := fun f => by
               ext m; exact hnat (leOfHom f.unop) m }⟩
  map_preimage {M T} h := by
    apply SheafOfModules.hom_ext
    ext W m
    exact (pfPreimageApp_eq ι h (ι ⁻¹ᵁ W.unop) W.unop rfl m).trans (by
    have hM0 : (M.val.map (eqToHom (rfl : ι ⁻¹ᵁ W.unop = ι ⁻¹ᵁ W.unop)).op) m = m := by
      change (M.presheaf.map (𝟙 (op (ι ⁻¹ᵁ W.unop)))) m = m
      rw [M.presheaf.map_id]; rfl
    have hT0 : ∀ y, (T.val.map (eqToHom (rfl : ι ⁻¹ᵁ W.unop = ι ⁻¹ᵁ W.unop)).op) y = y :=
      fun y => by
      change (T.presheaf.map (𝟙 (op (ι ⁻¹ᵁ W.unop)))) y = y
      rw [T.presheaf.map_id]; rfl
    rw [hM0]; exact hT0 _)
  preimage_map {M T} f := by
    apply SheafOfModules.hom_ext
    ext U m
    change pfPreimageApp ι ((Scheme.Modules.pushforward ι).map f) U.unop m = (f.val.app U) m
    unfold pfPreimageApp
    set hW := (exists_preimage_open ι U.unop).choose_spec
    have hn := ConcreteCategory.congr_hom (f.val.naturality (eqToHom hW).op) m
    change (T.val.map (eqToHom hW.symm).op)
      ((f.val.app (op (ι ⁻¹ᵁ (exists_preimage_open ι U.unop).choose)))
        ((M.val.map (eqToHom hW).op) m)) = (f.val.app U) m
    have hn' : (f.val.app (op (ι ⁻¹ᵁ (exists_preimage_open ι U.unop).choose)))
        ((M.val.map (eqToHom hW).op) m) = (T.val.map (eqToHom hW).op) ((f.val.app U) m) := hn
    rw [hn']
    change (T.presheaf.map (eqToHom hW).op ≫ T.presheaf.map (eqToHom hW.symm).op)
      ((f.val.app U) m) = _
    rw [← T.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id]; rfl


private noncomputable def pullbackSkyIso {Z Z' W : Scheme.{0}} (ι : Z ⟶ Z') [IsClosedImmersion ι]
    (e : W ⟶ Z) (e' : W ⟶ Z') (hcomp : e ≫ ι = e') :
    (Scheme.Modules.pullback ι).obj (sky e') ≅ sky e := by
  let ff := pushforwardFullyFaithfulOfClosedImmersion ι
  have : (Scheme.Modules.pushforward ι).Full := ff.full
  have : (Scheme.Modules.pushforward ι).Faithful := ff.faithful
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ι
  have : IsIso adj.counit := Adjunction.counit_isIso_of_R_fully_faithful adj
  have : IsIso (adj.counit.app (sky e)) := NatIso.isIso_app_of_isIso adj.counit (sky e)
  exact (Scheme.Modules.pullback ι).mapIso
      ((Scheme.Modules.pushforwardCongr hcomp.symm).app _ ≪≫
        ((Scheme.Modules.pushforwardComp e ι).app _).symm) ≪≫
    @asIso _ _ _ _ (adj.counit.app (sky e)) this

private lemma isZero_pullback_sky {Z Z' : Scheme.{0}} (ι : Z ⟶ Z') [IsClosedImmersion ι]
    {K : CommRingCat.{0}} (e : Spec K ⟶ Z') [IsClosedImmersion e]
    (hdisj : ∀ q : Spec K, e q ∉ Set.range ι) :
    IsZero ((Scheme.Modules.pullback ι).obj (sky e)) := by
  rw [IsZero.iff_id_eq_zero]
  let PB := (Scheme.Modules.pullback ι).obj (sky e)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ι
  apply (adj.homEquiv (sky e) PB).injective
  have h0eq : adj.homEquiv (sky e) PB 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [h0eq]
  set φ := adj.homEquiv (sky e) PB (𝟙 PB)
  let W₁ : Z'.Opens := ⟨(Set.range e)ᶜ, e.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let W₂ : Z'.Opens := ⟨(Set.range ι)ᶜ, ι.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let Tmod := (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj (sky e))
  let Tsheaf : TopCat.Sheaf Ab Z' := ⟨Tmod.presheaf, Tmod.isSheaf⟩
  apply SheafOfModules.hom_ext
  ext U m
  apply TopCat.Presheaf.section_ext Tsheaf U.unop _ _
  intro z hzU
  by_cases hze : z ∈ Set.range e
  · rcases hze with ⟨q, rfl⟩
    refine (Tsheaf.presheaf.germ_res_apply (homOfLE (inf_le_left : U.unop ⊓ W₂ ≤ U.unop)) (e q)
        ⟨hzU, hdisj q⟩ _).symm.trans
      (Eq.trans (congrArg _ ?_) (Tsheaf.presheaf.germ_res_apply
        (homOfLE (inf_le_left : U.unop ⊓ W₂ ≤ U.unop)) (e q) ⟨hzU, hdisj q⟩ _))
    have hemp : ι ⁻¹ᵁ (U.unop ⊓ W₂) = ⊥ := by
      ext y
      change ι y ∈ U.unop ∧ ι y ∉ Set.range ι ↔ False
      exact ⟨fun h => h.2 ⟨y, rfl⟩, False.elim⟩
    let PBsheaf : TopCat.Sheaf Ab Z := ⟨PB.presheaf, PB.isSheaf⟩
    have hsub : Subsingleton (Tmod.presheaf.obj (op (U.unop ⊓ W₂))) := by
      change Subsingleton (PBsheaf.obj.obj (op (ι ⁻¹ᵁ (U.unop ⊓ W₂))))
      rw [hemp]
      exact subsingleton_of_isTerminal_ab PBsheaf.isTerminalOfEmpty
    exact hsub.elim _ _
  · refine (Tsheaf.presheaf.germ_res_apply (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)) z
        ⟨hzU, hze⟩ _).symm.trans
      (Eq.trans (congrArg _ ?_) (Tsheaf.presheaf.germ_res_apply
        (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)) z ⟨hzU, hze⟩ _))
    have hemp : e ⁻¹ᵁ (U.unop ⊓ W₁) = ⊥ := by
      ext q
      change e q ∈ U.unop ∧ e q ∉ Set.range e ↔ False
      exact ⟨fun h => h.2 ⟨q, rfl⟩, False.elim⟩
    have hsub : Subsingleton Γ(Spec K, e ⁻¹ᵁ (U.unop ⊓ W₁)) := by
      rw [hemp]
      exact subsingleton_of_isTerminal_commRing (Spec K).sheaf.isTerminalOfEmpty
    have hn := ConcreteCategory.congr_hom
      (φ.val.naturality (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)).op) m
    have h0res : (Tsheaf.presheaf.map (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)).op)
        (((0 : sky e ⟶ Tmod).val.app U) m) = 0 :=
      map_zero (Tsheaf.presheaf.map (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)).op).hom
    refine Eq.trans ?_ h0res.symm
    have hn' : (Tmod.val.map (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)).op)
        ((φ.val.app U) m) =
        (φ.val.app (op (U.unop ⊓ W₁)))
          (((sky e).val.map (homOfLE (inf_le_left : U.unop ⊓ W₁ ≤ U.unop)).op) m) := hn.symm
    refine hn'.trans ?_
    rw [hsub.elim (((sky e).val.map (homOfLE inf_le_left).op) m) 0]
    exact map_zero (φ.val.app (op (U.unop ⊓ W₁))).hom

/-! ### Section 3: An infinite strict chain of split subobjects in `CohLimit` -/

lemma exists_strict_split_chain_cohLimit {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    {π : X ⟶ baseSpec p} [LocallyOfFiniteType π] (hdim : 2 ≤ topologicalKrullDim X)
    (C : SpaceFillingCurves π) :
    ∃ (F : CohLimit C.unionSubscheme C.unionStep)
      (G : ℕ → CohLimit C.unionSubscheme C.unionStep)
      (j : ∀ N, G N ⟶ F) (r : ∀ N, F ⟶ G N) (u : ∀ N, G N ⟶ G (N + 1)),
      (∀ N, j N ≫ r N = 𝟙 (G N)) ∧
      (∀ N, u N ≫ j (N + 1) = j N) ∧
      (∀ N, ¬ IsIso (u N)) := by
  classical
  obtain ⟨x, k, hcl, hxmem, hxnot, hkgt⟩ := exists_birth_sequence hdim C
  have hmem_of_le : ∀ {n : ℕ} {i : ℕ+}, k n ≤ i → x n ∈ C.unionClosed i := fun {n i} hki =>
    (Finset.sup_mono (Finset.Icc_subset_Icc_right hki) :
      C.unionClosed (k n) ≤ C.unionClosed i) (hxmem n)
  let e : ∀ (n : ℕ) (i : ℕ+), k n ≤ i → (Spec (X.residueField (x n)) ⟶ C.unionSubscheme i) :=
    fun n i hki => liftClosedPoint C (hcl n) (hmem_of_le (n := n) (i := i) hki)
  let M : ∀ (n : ℕ) (i : ℕ+), k n ≤ i → (C.unionSubscheme i).Modules :=
    fun n i hki => sky (e n i hki)
  let α : ∀ (n : ℕ) (i : ℕ+) (hki : k n ≤ i),
      (Scheme.Modules.pullback (C.unionStep i)).obj
        (M n (i + 1) (le_trans hki (Nat.le_succ (i : ℕ)))) ≅ M n i hki :=
    fun n i hki => by
      have : IsClosedImmersion (C.unionStep i) := inferInstanceAs
        (IsClosedImmersion (Scheme.IdealSheafData.inclusion _))
      exact pullbackSkyIso (C.unionStep i) (e n i hki)
        (e n (i + 1) (le_trans hki (Nat.le_succ (i : ℕ))))
        (liftClosedPoint_step C (hcl n) (hmem_of_le (n := n) (i := i) hki)
          (hmem_of_le (n := n) (i := i + 1) (le_trans hki (Nat.le_succ (i : ℕ)))))
  have hα_zero : ∀ (n : ℕ) (i : ℕ+) (hki' : k n ≤ i + 1), ¬ (k n ≤ i) →
      IsZero ((Scheme.Modules.pullback (C.unionStep i)).obj (M n (i + 1) hki')) := by
    intro n i hki' hnle
    have : IsClosedImmersion (C.unionStep i) := inferInstanceAs
      (IsClosedImmersion (Scheme.IdealSheafData.inclusion _))
    have : IsClosedImmersion (e n (i + 1) hki') :=
      liftClosedPoint_closedImmersion C (hcl n) (hmem_of_le (n := n) (i := i + 1) hki')
    refine isZero_pullback_sky (C.unionStep i) (e n (i + 1) hki') fun q hq => ?_
    rcases hq with ⟨z, hz⟩
    have hx1 : (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)).subschemeι z = x n := by
      have h1 := congrArg
        (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι hz
      change (C.unionStep i ≫
          (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι) z =
        (e n (i + 1) hki' ≫
          (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι) q at h1
      have hL : C.unionStep i ≫
          (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι =
          (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)).subschemeι :=
        Scheme.IdealSheafData.inclusion_subschemeι _
      have hR : e n (i + 1) hki' ≫
          (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed (i + 1))).subschemeι =
          X.fromSpecResidueField (x n) := liftClosedPoint_ι C (hcl n) _
      rw [hL, hR, Scheme.fromSpecResidueField_apply] at h1
      exact h1
    have hmemi : x n ∈ C.unionClosed i := by
      have h1 : x n ∈ Set.range
          (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)).subschemeι := ⟨z, hx1⟩
      rw [Scheme.IdealSheafData.range_subschemeι] at h1
      have hle : (Scheme.IdealSheafData.vanishingIdeal (C.unionClosed i)).support ≤
          C.unionClosed i :=
        Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl
      exact hle h1
    exact hxnot n i (lt_of_not_ge hnle) hmemi
  let idxSet : (ℕ → Prop) → ℕ+ → Finset ℕ := fun P i =>
    (Finset.range (i : ℕ)).filter fun n => P n ∧ k n ≤ i
  have hmem_idx : ∀ (P : ℕ → Prop) (i : ℕ+) (n : ℕ),
      n ∈ idxSet P i ↔ P n ∧ k n ≤ i := fun P i n => by
    simp only [idxSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le (hkgt n) h.2, h⟩⟩
  let fam : ∀ (P : ℕ → Prop) (i : ℕ+), idxSet P i → (C.unionSubscheme i).Modules :=
    fun P i a => M a.1 i ((hmem_idx P i a.1).mp a.2).2
  have hbip : ∀ (i : ℕ+),
      HasFiniteBiproducts (SheafOfModules.{0} (C.unionSubscheme i).ringCatSheaf) :=
    fun _ => HasFiniteBiproducts.of_hasFiniteProducts
  have hhasBip : ∀ (P : ℕ → Prop) (i : ℕ+), HasBiproduct (fam P i) := fun P i => by
    have hsh : HasBiproductsOfShape (idxSet P i) (C.unionSubscheme i).Modules :=
      inferInstanceAs (HasBiproductsOfShape (idxSet P i)
        (SheafOfModules.{0} (C.unionSubscheme i).ringCatSheaf))
    exact @HasBiproductsOfShape.has_biproduct _ _ _ _ hsh (fam P i)
  have hhasBipPB : ∀ (P : ℕ → Prop) (i : ℕ+),
      HasBiproduct ((Scheme.Modules.pullback (C.unionStep i)).obj ∘ fam P (i + 1)) := fun P i => by
    have hsh : HasBiproductsOfShape (idxSet P (i + 1)) (C.unionSubscheme i).Modules :=
      inferInstanceAs (HasBiproductsOfShape (idxSet P (i + 1))
        (SheafOfModules.{0} (C.unionSubscheme i).ringCatSheaf))
    exact @HasBiproductsOfShape.has_biproduct _ _ _ _ hsh _
  let mkObj : (ℕ → Prop) → CohLimit C.unionSubscheme C.unionStep := fun P =>
    { sheaf := fun i =>
        ⟨⨁ fam P i,
          isCoherent_biproduct_sky
            (fun a : idxSet P i => X.residueField (x a.1))
            (fun a => Field.toIsField (X.residueField (x a.1)))
            (fun a => e a.1 i ((hmem_idx P i a.1).mp a.2).2)
            (fun a => liftClosedPoint_closedImmersion C (hcl a.1) _)⟩
      iso := fun i => by
        let PB := Scheme.Modules.pullback (C.unionStep i)
        let fStep : ∀ a : idxSet P (i + 1),
            PB.obj (fam P (i + 1) a) ⟶ ⨁ fam P i := fun a =>
          if hki : k a.1 ≤ i then
            (α a.1 i hki).hom ≫
              biproduct.ι (fam P i)
                ⟨a.1, (hmem_idx P i a.1).mpr ⟨((hmem_idx P (i + 1) a.1).mp a.2).1, hki⟩⟩
          else 0
        let gStep : ∀ b : idxSet P i,
            fam P i b ⟶ ⨁ (PB.obj ∘ fam P (i + 1)) := fun b =>
          let hb := (hmem_idx P i b.1).mp b.2
          (α b.1 i hb.2).inv ≫
            biproduct.ι (PB.obj ∘ fam P (i + 1))
              ⟨b.1, (hmem_idx P (i + 1) b.1).mpr
                ⟨hb.1, le_trans hb.2 (Nat.le_succ (i : ℕ))⟩⟩
        exact PB.mapBiproduct (fam P (i + 1)) ≪≫
          { hom := biproduct.desc fStep
            inv := biproduct.desc gStep
            hom_inv_id := by
              apply biproduct.hom_ext'; intro a
              simp only [biproduct.ι_desc_assoc, Category.comp_id, fStep]
              split_ifs with hki
              · simp [gStep]
              · simp only [zero_comp]
                exact (hα_zero a.1 i ((hmem_idx P (i + 1) a.1).mp a.2).2 hki).eq_of_src _ _
            inv_hom_id := by
              apply biproduct.hom_ext'; intro b
              have hki : k b.1 ≤ i := ((hmem_idx P i b.1).mp b.2).2
              simp [gStep, fStep, hki] } }
  let mkInc : ∀ {P Q : ℕ → Prop}, (∀ n, P n → Q n) → (mkObj P ⟶ mkObj Q) := fun {P Q} hPQ =>
    ⟨fun i => ObjectProperty.homMk
        (biproduct.desc fun a : idxSet P i =>
          let ha := (hmem_idx P i a.1).mp a.2
          biproduct.ι (fam Q i) ⟨a.1, (hmem_idx Q i a.1).mpr ⟨hPQ a.1 ha.1, ha.2⟩⟩),
      fun i => by
        let PB := Scheme.Modules.pullback (C.unionStep i)
        apply (cancel_epi (PB.mapBiproduct (fam P (i + 1))).inv).mp
        apply biproduct.hom_ext'; intro a
        dsimp only [mkObj, Iso.trans_hom, ObjectProperty.homMk_hom]
        simp only [← Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc]
        simp only [Category.assoc]
        rw [← Category.assoc (PB.map (biproduct.ι _ _)), ← PB.map_comp, biproduct.ι_desc]
        have hι : ∀ c : idxSet Q (i + 1),
            PB.map (biproduct.ι (fam Q (i + 1)) c) ≫ (PB.mapBiproduct (fam Q (i + 1))).hom =
              biproduct.ι (PB.obj ∘ fam Q (i + 1)) c := fun c => by
          rw [← cancel_mono (PB.mapBiproduct (fam Q (i + 1))).inv, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Functor.mapBiproduct_inv, biproduct.ι_desc]
        rw [← Category.assoc (PB.map _), hι, biproduct.ι_desc]
        have hιP : PB.map (biproduct.ι (fam P (i + 1)) a) ≫
            (PB.mapBiproduct (fam P (i + 1))).hom =
            biproduct.ι (PB.obj ∘ fam P (i + 1)) a := by
          rw [← cancel_mono (PB.mapBiproduct (fam P (i + 1))).inv, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Functor.mapBiproduct_inv, biproduct.ι_desc]
        rw [← Category.assoc (PB.map _), hιP, biproduct.ι_desc_assoc]
        by_cases hki : k a.1 ≤ i <;> simp [hki]⟩
  let mkRet : ∀ {P Q : ℕ → Prop}, (∀ n, P n → Q n) → (mkObj Q ⟶ mkObj P) := fun {P Q} _ =>
    ⟨fun i => ObjectProperty.homMk
        (biproduct.desc fun b : idxSet Q i =>
          if hP : P b.1 then
            biproduct.ι (fam P i)
              ⟨b.1, (hmem_idx P i b.1).mpr ⟨hP, ((hmem_idx Q i b.1).mp b.2).2⟩⟩
          else 0),
      fun i => by
        let PB := Scheme.Modules.pullback (C.unionStep i)
        apply (cancel_epi (PB.mapBiproduct (fam Q (i + 1))).inv).mp
        apply biproduct.hom_ext'; intro b
        dsimp only [mkObj, Iso.trans_hom, ObjectProperty.homMk_hom]
        simp only [← Category.assoc, Functor.mapBiproduct_inv, biproduct.ι_desc]
        simp only [Category.assoc]
        rw [← Category.assoc (PB.map (biproduct.ι _ _)), ← PB.map_comp, biproduct.ι_desc]
        have hι : ∀ (S : ℕ → Prop) (c : idxSet S (i + 1)),
            PB.map (biproduct.ι (fam S (i + 1)) c) ≫ (PB.mapBiproduct (fam S (i + 1))).hom =
              biproduct.ι (PB.obj ∘ fam S (i + 1)) c := fun S c => by
          rw [← cancel_mono (PB.mapBiproduct (fam S (i + 1))).inv, Category.assoc,
            Iso.hom_inv_id, Category.comp_id, Functor.mapBiproduct_inv, biproduct.ι_desc]
        rw [← Category.assoc (PB.map (biproduct.ι (fam Q (i + 1)) b)), hι Q,
          biproduct.ι_desc_assoc]
        by_cases hP : P b.1
        · simp only [hP, ↓reduceDIte]
          rw [← Category.assoc (PB.map _), hι P, biproduct.ι_desc]
          by_cases hki : k b.1 ≤ i <;> simp [hP, hki]
        · by_cases hki : k b.1 ≤ i <;> simp [hP, hki]⟩
  refine ⟨mkObj (fun _ => True), fun N => mkObj (· < N),
    fun N => mkInc (fun _ _ => trivial),
    fun N => mkRet (fun _ _ => trivial),
    fun N => mkInc (fun _ h => Nat.lt_succ_of_lt h),
    ?_, ?_, ?_⟩
  · intro N
    apply Subtype.ext; funext i; apply ObjectProperty.hom_ext
    apply biproduct.hom_ext'; intro a
    have hP : a.1 < N := ((hmem_idx (· < N) i a.1).mp a.2).1
    change biproduct.ι (fam (· < N) i) a ≫ biproduct.desc _ ≫ biproduct.desc _ =
      biproduct.ι (fam (· < N) i) a ≫ 𝟙 _
    rw [biproduct.ι_desc_assoc, biproduct.ι_desc, dif_pos hP, Category.comp_id]
  · intro N
    apply Subtype.ext; funext i; apply ObjectProperty.hom_ext
    apply biproduct.hom_ext'; intro a
    change biproduct.ι _ a ≫ biproduct.desc _ ≫ biproduct.desc _ =
      biproduct.ι (fam (· < N) i) a ≫ biproduct.desc _
    rw [biproduct.ι_desc_assoc, biproduct.ι_desc, biproduct.ι_desc]
  · intro N hiso
    let uN := mkInc (P := (· < N)) (Q := (· < N + 1)) (fun _ h => Nat.lt_succ_of_lt h)
    have : IsIso uN := hiso
    let v := inv uN
    have hvu : v ≫ uN = 𝟙 (mkObj (· < N + 1)) := IsIso.inv_hom_id uN
    let i₀ : ℕ+ := k N
    have hcomp := congrArg (fun f => (f.1 i₀).hom) hvu
    change (v.1 i₀).hom ≫ (uN.1 i₀).hom = 𝟙 (⨁ fam (· < N + 1) i₀) at hcomp
    let bN : idxSet (· < N + 1) i₀ :=
      ⟨N, (hmem_idx (· < N + 1) i₀ N).mpr ⟨Nat.lt_succ_self N, le_rfl⟩⟩
    have hzero_π : (uN.1 i₀).hom ≫ biproduct.π (fam (· < N + 1) i₀) bN = 0 := by
      dsimp [uN, mkInc]
      apply biproduct.hom_ext'; intro a
      have hne : (⟨a.1, (hmem_idx (· < N + 1) i₀ a.1).mpr
          ⟨Nat.lt_succ_of_lt ((hmem_idx (· < N) i₀ a.1).mp a.2).1,
           ((hmem_idx (· < N) i₀ a.1).mp a.2).2⟩⟩ : idxSet (· < N + 1) i₀) ≠ bN := by
        intro heq
        exact (ne_of_lt ((hmem_idx (· < N) i₀ a.1).mp a.2).1) (congrArg Subtype.val heq)
      simp [biproduct.ι_π_ne _ hne]
    have hid_zero : 𝟙 (fam (· < N + 1) i₀ bN) = 0 := by
      calc 𝟙 (fam (· < N + 1) i₀ bN)
          = biproduct.ι _ bN ≫ 𝟙 (⨁ fam (· < N + 1) i₀) ≫ biproduct.π _ bN := by simp
        _ = biproduct.ι _ bN ≫ ((v.1 i₀).hom ≫ (uN.1 i₀).hom) ≫ biproduct.π _ bN := by
            rw [hcomp]
        _ = biproduct.ι _ bN ≫ (v.1 i₀).hom ≫ ((uN.1 i₀).hom ≫ biproduct.π _ bN) := by
            simp only [Category.assoc]
        _ = 0 := by rw [hzero_π, comp_zero, comp_zero]
    exact not_isZero_sky (x N) (e N i₀ le_rfl) ((IsZero.iff_id_eq_zero _).mpr hid_zero)

/-! ### Section 4: Noetherianity of `Coh(X)` and disproof -/

private lemma clear_denom_finsupp {R : Type} [CommRing R] {Rloc : Type} [CommRing Rloc]
    [Algebra R Rloc] (f : R) [IsLocalization.Away f Rloc]
    {M₀ M₁ N₁ : Type} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup N₁] [Module Rloc N₁] [DecidableEq M₀] {I : Type} [Fintype I] [DecidableEq I]
    (resDf : M₀ →ₗ[R] M₁) (eΓ : N₁ →+ M₁)
    (heΓ_smul : ∀ (r : R) (y : N₁), eΓ (algebraMap R Rloc r • y) = r • eΓ y)
    (ψ : (I →₀ Rloc) →ₗ[Rloc] N₁)
    (tGen : I → M₀) (sGen : I → Submonoid.powers f)
    (htGen : ∀ a : I, resDf (tGen a) = (sGen a).1 • eΓ (ψ (Finsupp.single a 1)))
    (v : I →₀ Rloc) :
    ∃ s : Submonoid.powers f,
      s.1 • eΓ (ψ v) ∈ Submodule.map resDf
        (Submodule.span R ((Finset.univ.image tGen : Finset M₀) : Set M₀)) := by
  refine Finsupp.induction v ⟨1, by rw [map_zero, map_zero, smul_zero]; exact Submodule.zero_mem _⟩
    ?_
  intro a r v' _ _ ⟨sv, hsv⟩
  obtain ⟨⟨r₀, sr⟩, hsr⟩ := IsLocalization.surj (Submonoid.powers f) r
  refine ⟨sr * sGen a * sv, ?_⟩
  rw [map_add, map_add, smul_add]
  refine Submodule.add_mem _ ?_ ?_
  · have h1 : eΓ (ψ (Finsupp.single a r)) = eΓ (r • ψ (Finsupp.single a 1)) := by
      rw [← Finsupp.smul_single_one a r, map_smul]
    have h2 : sr.1 • eΓ (r • ψ (Finsupp.single a 1)) = r₀ • eΓ (ψ (Finsupp.single a 1)) := by
      rw [← heΓ_smul, smul_smul, mul_comm, hsr, heΓ_smul]
    have hmul : (sr * sGen a * sv).1 = sv.1 * ((sGen a).1 * sr.1) := by
      change sr.1 * (sGen a).1 * sv.1 = sv.1 * ((sGen a).1 * sr.1); ring
    rw [h1, hmul, mul_smul, mul_smul, h2, smul_comm (sGen a).1 r₀, ← htGen a]
    refine ⟨(sv.1 * r₀) • tGen a,
      Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_image_of_mem tGen (Finset.mem_univ a))), ?_⟩
    rw [map_smul, mul_smul]
  · have hmul : (sr * sGen a * sv).1 = (sr.1 * (sGen a).1) * sv.1 := rfl
    rw [hmul, mul_smul]
    exact Submodule.smul_mem _ _ hsv

private lemma module_finite_of_spec_coherent {R : CommRingCat.{0}} (M : (Spec R).Modules)
    [SheafOfModules.IsQuasicoherent.{0} M] [SheafOfModules.IsFiniteType.{0} M] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  classical
  let Mmod : ModuleCat.{0} R := (moduleSpecΓFunctor (R := R)).obj M
  obtain ⟨σ, hσfin⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData (M := M)
  have hcov : ∀ q : Spec R, ∃ (i : σ.I) (f : R),
      q ∈ PrimeSpectrum.basicOpen f ∧ PrimeSpectrum.basicOpen f ≤ σ.X i := by
    intro q
    obtain ⟨W, _, ⟨i, ⟨hWi⟩⟩, hqW⟩ := σ.coversTop (⊤ : (Spec R).Opens) q trivial
    have hqi : q ∈ (σ.X i : (Spec R).Opens) := leOfHom hWi hqW
    obtain ⟨_, ⟨f, rfl⟩, hqf, hfU⟩ :=
      Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hqi
    exact ⟨i, f, hqf, hfU⟩
  choose idx fn hqfn hfnle using hcov
  let bo : Spec R → (Spec R).Opens := fun q => PrimeSpectrum.basicOpen (fn q)
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun q : Spec R => (bo q : Set (Spec R))) (fun q => (bo q).2)
    (fun q _ => Set.mem_iUnion.mpr ⟨q, hqfn q⟩)
  have hloc : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance
  have hfin_gen : ∀ q : Spec R, ∃ T : Finset Mmod,
      ∀ x : Mmod, ∃ m : ℕ, (fn q ^ m) • x ∈ Submodule.span R (T : Set Mmod) := by
    intro q
    let i := idx q
    let f := fn q
    let Df : (Spec R).Opens := PrimeSpectrum.basicOpen f
    let Ui : (Spec R).Opens := σ.X i
    let G0 : (M.over Ui).GeneratingSections := σ.generators i
    have : G0.IsFiniteType := hσfin.isFiniteType i
    have : Finite G0.I := (inferInstance : G0.IsFiniteType).1
    let Rloc := CommRingCat.of (Localization.Away f)
    let jLoc : Spec Rloc ⟶ Spec R := (basicOpenIsoSpecAway f).inv ≫ Df.ι
    let incU : Df.toScheme ⟶ Ui.toScheme :=
      IsOpenImmersion.lift Ui.ι Df.ι (by
        rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hfnle q)
    have hincU : incU ≫ Ui.ι = Df.ι := IsOpenImmersion.lift_fac _ _ _
    have hincOpen : IsOpenImmersion (incU ≫ Ui.ι) := by rw [hincU]; infer_instance
    have : IsOpenImmersion incU := @IsOpenImmersion.of_comp _ _ _ incU Ui.ι inferInstance hincOpen
    let F1 := (Scheme.Modules.overEquiv Ui).functor ⋙
      Scheme.Modules.restrictFunctor incU ⋙
      Scheme.Modules.restrictFunctor (basicOpenIsoSpecAway f).inv
    have hpcF1 : PreservesColimitsOfSize.{0, 0} F1 :=
      Adjunction.leftAdjoint_preservesColimits
        ((Scheme.Modules.overEquiv Ui).toAdjunction.comp
          ((Scheme.Modules.restrictAdjunction incU).comp
            (Scheme.Modules.restrictAdjunction (basicOpenIsoSpecAway f).inv)))
    let η0 : SheafOfModules.unit.{0} Ui.toScheme.ringCatSheaf ≅
        (Scheme.Modules.overEquiv Ui).functor.obj
          (SheafOfModules.unit.{0} ((Spec R).ringCatSheaf.over Ui)) :=
      Iso.refl _
    let η1 : SheafOfModules.unit.{0} (Spec Rloc).ringCatSheaf ≅
        F1.obj (SheafOfModules.unit.{0} ((Spec R).ringCatSheaf.over Ui)) :=
      (Scheme.Modules.restrictUnitIso (basicOpenIsoSpecAway f).inv).symm ≪≫
        (Scheme.Modules.restrictFunctor (basicOpenIsoSpecAway f).inv).mapIso
          ((Scheme.Modules.restrictUnitIso incU).symm ≪≫
            (Scheme.Modules.restrictFunctor incU).mapIso η0)
    let G1 := @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ G0 F1 hpcF1 η1
    let Nloc : (Spec Rloc).Modules := M.restrict jLoc
    have : SheafOfModules.IsQuasicoherent.{0} Nloc := inferInstance
    let eN : F1.obj (M.over Ui) ≅ Nloc :=
      (Scheme.Modules.restrictFunctor (basicOpenIsoSpecAway f).inv).mapIso
        ((Scheme.Modules.restrictFunctor incU).mapIso
          ((Scheme.Modules.overFunctorEquiv Ui).app M) ≪≫
          ((Scheme.Modules.restrictFunctorComp _ _).symm.app M) ≪≫
          (Scheme.Modules.restrictFunctorCongr hincU).app M) ≪≫
      ((Scheme.Modules.restrictFunctorComp _ _).symm.app M)
    let π1 : SheafOfModules.free.{0} G0.I ⟶ Nloc := G1.π ≫ eN.hom
    have heNiso : IsIso eN.hom := Iso.isIso_hom eN
    have heNepi : Epi eN.hom := @IsIso.epi_of_iso _ _ _ _ eN.hom heNiso
    have : Epi π1 := @epi_comp _ _ _ _ _ G1.π G1.epi eN.hom heNepi
    have hfreeQC : SheafOfModules.IsQuasicoherent.{0}
        (SheafOfModules.free.{0} (R := (Spec Rloc).ringCatSheaf) G0.I) :=
      (isQuasicoherent_iff_isIso_fromTildeΓ (R := Rloc)
        (SheafOfModules.free.{0} (R := (Spec Rloc).ringCatSheaf) G0.I)).mpr
        (isIso_fromTildeΓ_iff.mpr ⟨ModuleCat.of Rloc (G0.I →₀ Rloc),
          ⟨tildeFinsupp (R := Rloc) G0.I⟩⟩)
    have hsurjΓ : Function.Surjective ((moduleSpecΓFunctor (R := Rloc)).map π1).hom := by
      let πqc : (⟨SheafOfModules.free.{0} G0.I, hfreeQC⟩ :
          (SheafOfModules.isQuasicoherent (Spec Rloc).ringCatSheaf).FullSubcategory) ⟶
          ⟨Nloc, inferInstance⟩ := ObjectProperty.homMk π1
      have : Epi πqc := ⟨fun _ _ h =>
        ObjectProperty.hom_ext _ ((cancel_epi π1).mp (congrArg InducedCategory.Hom.hom h))⟩
      have hepi : Epi ((tildeEquiv (R := Rloc)).inverse.map πqc) := inferInstance
      exact (ModuleCat.epi_iff_surjective _).mp hepi
    let resDf := ((modulesSpecToSheaf.obj M).obj.map Df.leTop.op).hom
    have hlocf : IsLocalizedModule (Submonoid.powers f) resDf := hloc f
    have himgDf : jLoc ''ᵁ ⊤ = Df := by
      rw [Scheme.Hom.comp_image,
        show (basicOpenIsoSpecAway f).inv ''ᵁ ⊤ = ⊤ from by
          ext z; exact ⟨fun _ => trivial, fun _ =>
            ⟨(basicOpenIsoSpecAway f).hom z, trivial, by simp [← Scheme.Hom.comp_apply]⟩⟩]
      ext z; exact ⟨fun ⟨w, _, hw⟩ => hw ▸ w.2, fun hz => ⟨⟨z, hz⟩, trivial, rfl⟩⟩
    let eΓiso : Nloc.presheaf.obj (op ⊤) ≅ M.presheaf.obj (op Df) :=
      M.restrictAppIso jLoc ⊤ ≪≫ M.presheaf.mapIso (eqToIso himgDf.symm).op
    have heΓ_smul : ∀ (r : R) (y : (moduleSpecΓFunctor (R := Rloc)).obj Nloc),
        eΓiso.hom (algebraMap R Rloc r • y) =
          r • (eΓiso.hom y : (modulesSpecToSheaf.obj M).obj.obj (op Df)) := by
      intro r y
      let eRl := Scheme.ΓSpecIso Rloc
      let eR := Scheme.ΓSpecIso R
      let y0 : Nloc.val.obj (op ⊤) := y
      have hsmr := ConcreteCategory.congr_hom
        (M.smul_restrictAppIso_hom jLoc ⊤ (eRl.inv.hom (algebraMap R Rloc r))) y0
      refine (congrArg (M.presheaf.map (eqToHom himgDf.symm).op) hsmr).trans ?_
      refine (PresheafOfModules.map_smul M.val (eqToHom himgDf.symm).op _ _).trans ?_
      have hring : ((Spec R).presheaf.map (eqToHom himgDf.symm).op).hom
          ((jLoc.appIso ⊤).inv.hom (eRl.inv.hom (algebraMap R Rloc r))) =
          ((Spec R).presheaf.map Df.leTop.op).hom (eR.inv.hom r) := by
        let sR : Γ(Spec R, ⊤) := eR.inv.hom r
        have hcomp_alg : jLoc = Spec.map (CommRingCat.ofHom (algebraMap R Rloc)) :=
          @IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _ Df.ι
            (Spec.map (CommRingCat.ofHom (algebraMap R Rloc))) inferInstance inferInstance _
        have hnat := congrArg (fun k => k.hom sR)
          (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap R Rloc)))
        change eRl.hom.hom ((Spec.map (CommRingCat.ofHom (algebraMap R Rloc))).appTop.hom sR) =
          algebraMap R Rloc (eR.hom.hom sR) at hnat
        have hr0 : eR.hom.hom sR = r := ConcreteCategory.congr_hom eR.inv_hom_id r
        rw [hr0, ← hcomp_alg] at hnat
        have heq1 : eRl.inv.hom (algebraMap R Rloc r) = jLoc.appTop.hom sR := by
          rw [← hnat]; exact ConcreteCategory.congr_hom eRl.hom_inv_id _
        rw [heq1]
        have happ2 : (jLoc.appIso ⊤).inv.hom (jLoc.appTop.hom sR) =
            ((Spec R).presheaf.map (homOfLE le_top : jLoc ''ᵁ ⊤ ⟶ ⊤).op).hom sR := by
          apply (ConcreteCategory.bijective_of_isIso (jLoc.appIso ⊤).hom).1
          have hl : (jLoc.appIso ⊤).hom.hom ((jLoc.appIso ⊤).inv.hom (jLoc.appTop.hom sR)) =
              jLoc.appTop.hom sR := ConcreteCategory.congr_hom (jLoc.appIso ⊤).inv_hom_id _
          rw [hl]
          have hnatj := congrArg (fun k => k.hom sR)
            (jLoc.naturality (homOfLE le_top : jLoc ''ᵁ ⊤ ⟶ ⊤).op)
          have hr2 := congrArg (fun k => k.hom (((Spec R).presheaf.map
              (homOfLE le_top : jLoc ''ᵁ ⊤ ⟶ ⊤).op).hom sR)) (jLoc.appIso_hom ⊤)
          refine Eq.trans ?_ hr2.symm
          have hmap_id : ((Spec Rloc).presheaf.map (eqToHom (jLoc.preimage_image_eq ⊤).symm).op).hom
              ((jLoc.app (jLoc ''ᵁ ⊤)).hom
                (((Spec R).presheaf.map (homOfLE le_top : jLoc ''ᵁ ⊤ ⟶ ⊤).op).hom sR)) =
              jLoc.appTop.hom sR := by
            have hn' : (jLoc.app (jLoc ''ᵁ ⊤)).hom
                (((Spec R).presheaf.map (homOfLE le_top : jLoc ''ᵁ ⊤ ⟶ ⊤).op).hom sR) =
                ((Spec Rloc).presheaf.map (eqToHom (jLoc.preimage_image_eq ⊤)).op).hom
                  (jLoc.appTop.hom sR) := hnatj
            rw [hn']
            exact congrArg (fun k => k.hom (jLoc.appTop.hom sR))
              (((Spec Rloc).presheaf.map_comp (eqToHom (jLoc.preimage_image_eq ⊤)).op
                (eqToHom (jLoc.preimage_image_eq ⊤).symm).op).symm.trans
                ((Spec Rloc).presheaf.map_id (op (jLoc ⁻¹ᵁ ⊤))))
          exact hmap_id.symm
        rw [happ2]
        exact congrArg (fun k => k.hom sR)
          (((Spec R).presheaf.map_comp (homOfLE le_top).op (eqToHom himgDf.symm).op).symm)
      let yDf : M.val.obj (op Df) := eΓiso.hom y
      exact congrArg (fun a : (Spec R).ringCatSheaf.obj.obj (op Df) => a • yDf) hring
    let eFree : ModuleCat.of Rloc (G0.I →₀ Rloc) ≅
        (moduleSpecΓFunctor (R := Rloc)).obj (SheafOfModules.free.{0} G0.I) :=
      (tilde.toTildeΓNatIso.app _).trans
        ((moduleSpecΓFunctor (R := Rloc)).mapIso (tildeFinsupp G0.I))
    let genLoc : G0.I → ((modulesSpecToSheaf.obj M).obj.obj (op Df) : Type) := fun a =>
      eΓiso.hom (((moduleSpecΓFunctor (R := Rloc)).map π1).hom
        (eFree.hom.hom (Finsupp.single a 1)))
    have hlift : ∀ a : G0.I, ∃ (t : Mmod) (s : Submonoid.powers f),
        resDf t = s.1 • genLoc a := fun a => by
      obtain ⟨⟨t, s⟩, hts⟩ := hlocf.surj (genLoc a)
      exact ⟨t, s, hts.symm⟩
    choose tGen sGen htGen using hlift
    have : Fintype G0.I := Fintype.ofFinite G0.I
    let Tq : Finset Mmod := Finset.univ.image tGen
    refine ⟨Tq, fun x => ?_⟩
    obtain ⟨w, hw⟩ := hsurjΓ (eΓiso.inv (resDf x))
    let c : G0.I →₀ Rloc := eFree.inv.hom w
    have hc : eΓiso.hom (((moduleSpecΓFunctor (R := Rloc)).map π1).hom (eFree.hom.hom c)) =
        resDf x := by
      have h1 : eFree.hom.hom c = w :=
        ConcreteCategory.congr_hom eFree.inv_hom_id w
      rw [h1, hw]
      exact ConcreteCategory.congr_hom eΓiso.inv_hom_id (resDf x)
    have hlin : ∀ v : G0.I →₀ Rloc, ∃ s : Submonoid.powers f,
        s.1 • (eΓiso.hom (((moduleSpecΓFunctor (R := Rloc)).map π1).hom (eFree.hom.hom v)) :
          (modulesSpecToSheaf.obj M).obj.obj (op Df)) ∈
          Submodule.map resDf (Submodule.span R (Tq : Set Mmod)) := by
      intro v
      exact clear_denom_finsupp (R := R) (Rloc := Rloc) (M₀ := Mmod)
        (M₁ := (modulesSpecToSheaf.obj M).obj.obj (op Df))
        (N₁ := (moduleSpecΓFunctor (R := Rloc)).obj Nloc)
        f resDf (eΓiso.hom.hom) heΓ_smul
        (((moduleSpecΓFunctor (R := Rloc)).map π1).hom.comp eFree.hom.hom)
        tGen sGen htGen v
    obtain ⟨⟨_, m₁, rfl⟩, y, hy, hyx⟩ := hlin c
    rw [hc] at hyx
    have hyx' : resDf y = resDf ((f ^ m₁) • x) := hyx.trans (resDf.map_smul (f ^ m₁) x).symm
    obtain ⟨⟨_, m₂, rfl⟩, hm₂⟩ := hlocf.exists_of_eq hyx'
    refine ⟨m₂ + m₁, ?_⟩
    change (f ^ (m₂ + m₁)) • x ∈ _
    have hm₂' : (f ^ m₂) • y = (f ^ m₂) • ((f ^ m₁) • x) := hm₂
    rw [pow_add, mul_smul, ← hm₂']
    exact Submodule.smul_mem _ (f ^ m₂) hy
  choose Tfn hTfn using hfin_gen
  let T : Finset Mmod := S.biUnion Tfn
  refine ⟨⟨T, eq_top_iff.mpr fun x _ => ?_⟩⟩
  have hmem : ∀ q ∈ S, ∃ m : ℕ, (fn q ^ m) • x ∈ Submodule.span R (T : Set Mmod) := by
    intro q hq
    obtain ⟨m, hm⟩ := hTfn q x
    exact ⟨m, Submodule.span_mono
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem Tfn hq)) hm⟩
  choose mfn hmfn using hmem
  let Iann : Ideal R :=
    { carrier := { r : R | r • x ∈ Submodule.span R (T : Set Mmod) }
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [add_smul]; exact Submodule.add_mem _ ha hb
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, zero_smul]; exact Submodule.zero_mem _
      smul_mem' := fun c {a} ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul] at ha ⊢
        exact Submodule.smul_mem _ c ha }
  have hItop : Iann = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪max, hI𝔪⟩ := Ideal.exists_le_maximal Iann hne
    let q₀ : Spec R := ⟨𝔪, h𝔪max.isPrime⟩
    have hq₀ := hScov (Set.mem_univ q₀)
    simp only [Set.mem_iUnion] at hq₀
    obtain ⟨q, hqS, hq₀f⟩ := hq₀
    have hpow : fn q ^ mfn q hqS ∈ 𝔪 := hI𝔪 (hmfn q hqS)
    exact hq₀f (h𝔪max.isPrime.mem_of_pow_mem _ hpow)
  have h1 : (1 : R) ∈ Iann := hItop.symm ▸ Submodule.mem_top
  simpa using (show (1 : R) • x ∈ Submodule.span R (T : Set Mmod) from h1)

private lemma isFiniteType_restrict {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (M : X.Modules) [SheafOfModules.IsFiniteType.{0} M] :
    SheafOfModules.IsFiniteType.{0} (M.restrict f) := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData (M := M)
  have hgen : ∀ i : σ.I, ∃ g : ((M.restrict f).over (f ⁻¹ᵁ σ.X i)).GeneratingSections,
      g.IsFiniteType := fun i => by
    let Ui : X.Opens := σ.X i
    let V : Y.Opens := f ⁻¹ᵁ Ui
    let fV : V.toScheme ⟶ Ui.toScheme :=
      IsOpenImmersion.lift Ui.ι (V.ι ≫ f) (by
        rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]; exact q.2)
    have hfV : fV ≫ Ui.ι = V.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
    have hcompOpen : IsOpenImmersion (fV ≫ Ui.ι) := by rw [hfV]; infer_instance
    have : IsOpenImmersion fV := @IsOpenImmersion.of_comp _ _ _ fV Ui.ι inferInstance hcompOpen
    let H := (Scheme.Modules.overEquiv Ui).functor ⋙
      Scheme.Modules.restrictFunctor fV ⋙
      (Scheme.Modules.overEquiv V).inverse
    have hpcH : PreservesColimitsOfSize.{0, 0} H :=
      Adjunction.leftAdjoint_preservesColimits
        ((Scheme.Modules.overEquiv Ui).toAdjunction.comp
          ((Scheme.Modules.restrictAdjunction fV).comp
            (Scheme.Modules.overEquiv V).symm.toAdjunction))
    let η : SheafOfModules.unit.{0} (Y.ringCatSheaf.over V) ≅
        H.obj (SheafOfModules.unit.{0} (X.ringCatSheaf.over Ui)) :=
      ((Scheme.Modules.overEquiv V).unitIso.app _).trans
        ((Scheme.Modules.overEquiv V).inverse.mapIso
          (Scheme.Modules.restrictUnitIso fV).symm)
    let G0 : (M.over Ui).GeneratingSections := σ.generators i
    have hG0 : G0.IsFiniteType := hσ.isFiniteType i
    let G1 := @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _ G0 H hpcH η
    have hfin1 : Finite G1.I := hG0.1
    let eV : H.obj (M.over Ui) ≅ (M.restrict f).over V :=
      (Scheme.Modules.overEquiv V).inverse.mapIso
        ((Scheme.Modules.restrictFunctor fV).mapIso
          ((Scheme.Modules.overFunctorEquiv Ui).app M) ≪≫
          ((Scheme.Modules.restrictFunctorComp _ _).symm.app M) ≪≫
          (Scheme.Modules.restrictFunctorCongr hfV).app M ≪≫
          (Scheme.Modules.restrictFunctorComp V.ι f).app M ≪≫
          ((Scheme.Modules.overFunctorEquiv V).symm.app (M.restrict f))) ≪≫
      ((Scheme.Modules.overEquiv V).unitIso.symm.app ((M.restrict f).over V))
    have : Epi eV.hom := inferInstance
    exact ⟨G1.ofEpi eV.hom, ⟨hfin1⟩⟩
  refine ⟨{ I := σ.I
            X := fun i => f ⁻¹ᵁ σ.X i
            coversTop := by
              intro W q hqW
              obtain ⟨W', _, ⟨i, ⟨hW'i⟩⟩, hfq⟩ := σ.coversTop (⊤ : X.Opens) (f q) trivial
              have hi : q ∈ f ⁻¹ᵁ σ.X i := leOfHom hW'i hfq
              exact ⟨(f ⁻¹ᵁ σ.X i) ⊓ W, homOfLE inf_le_right,
                ⟨i, ⟨homOfLE inf_le_left⟩⟩, hi, hqW⟩
            generators := fun i => (hgen i).choose }, ⟨fun i => (hgen i).choose_spec⟩⟩

private lemma isIso_of_restrict_openCover {X : Scheme.{0}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type*} (U : ι → X.Opens) (hcov : ⨆ i, U i = ⊤)
    (hiso : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map φ)) :
    IsIso φ := by
  let sM : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let sN : TopCat.Sheaf Ab X := ⟨N.presheaf, N.isSheaf⟩
  let ψ : sM ⟶ sN := ⟨(Scheme.Modules.toPresheaf X).map φ⟩
  have hstalk : ∀ x : X, IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map ψ.hom) := by
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (show x ∈ ⨆ i, U i by rw [hcov]; trivial)
    have := hiso i
    have h0 : IsIso ((Scheme.Modules.toPresheaf (U i).toScheme).map
        ((Scheme.Modules.restrictFunctor (U i).ι).map φ)) := inferInstance
    have h1 : IsIso ((TopCat.Presheaf.stalkFunctor Ab (⟨x, hxi⟩ : (U i).toScheme)).map
        ((Scheme.Modules.toPresheaf (U i).toScheme).map
          ((Scheme.Modules.restrictFunctor (U i).ι).map φ))) := inferInstance
    exact (NatIso.isIso_map_iff
      (Scheme.Modules.restrictStalkNatIso (U i).ι ⟨x, hxi⟩) φ).mp h1
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro W
  rw [ConcreteCategory.isIso_iff_bijective]
  have : IsIso (ψ.hom.app (op W)) := TopCat.Presheaf.app_isIso_of_stalkFunctor_map_iso ψ W
  exact ConcreteCategory.bijective_of_isIso (ψ.hom.app (op W))

lemma exists_isIso_in_split_chain_coh {p : ℕ} [Fact p.Prime] {X : Scheme.{0}}
    (π : X ⟶ baseSpec p) [LocallyOfFiniteType π] [CompactSpace X]
    (E : Coh X) (G : ℕ → Coh X)
    (j : ∀ N, G N ⟶ E) (r : ∀ N, E ⟶ G N) (u : ∀ N, G N ⟶ G (N + 1))
    (hjr : ∀ N, j N ≫ r N = 𝟙 (G N)) (huj : ∀ N, u N ≫ j (N + 1) = j N) :
    ∃ N : ℕ, IsIso (u N) := by
  classical
  have hcov_pt : ∀ z : X, ∃ U : X.affineOpens, z ∈ (U.1 : Set X) := fun z =>
    let ⟨U, hz, _⟩ := exists_affineOpen_subset isOpen_univ (Set.mem_univ z)
    ⟨U, hz⟩
  choose Ufn hUfn using hcov_pt
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X => ((Ufn z).1 : Set X)) (fun z => (Ufn z).1.2)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, hUfn z⟩)
  let A : Finset X.affineOpens := S.image Ufn
  have hAcov : ⨆ U : A, U.1.1 = ⊤ := by
    rw [eq_top_iff]; intro z _
    have hz := hScov (Set.mem_univ z)
    simp only [Set.mem_iUnion] at hz
    obtain ⟨w, hwS, hzw⟩ := hz
    exact Opens.mem_iSup.mpr ⟨⟨Ufn w, Finset.mem_image_of_mem Ufn hwS⟩, hzw⟩
  have hstab : ∀ U : X.affineOpens, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      IsIso ((Scheme.Modules.restrictFunctor U.1.ι).map (u N).hom) := by
    intro U
    obtain ⟨_, _, hnoeth⟩ := finiteType_and_noetherian_of_affine π U
    let R : CommRingCat.{0} := Γ(X, U.1)
    have : IsNoetherianRing R := hnoeth
    let f0 : Spec R ⟶ X := U.2.isoSpec.inv ≫ U.1.ι
    let F : X.Modules ⥤ ModuleCat.{0} R :=
      Scheme.Modules.restrictFunctor f0 ⋙ moduleSpecΓFunctor (R := R)
    have : SheafOfModules.IsQuasicoherent.{0} E.obj := E.2.1
    have : SheafOfModules.IsFiniteType.{0} E.obj := E.2.2
    have : SheafOfModules.IsFiniteType.{0} (E.obj.restrict f0) := isFiniteType_restrict f0 E.obj
    have : Module.Finite R (F.obj E.obj) := module_finite_of_spec_coherent (E.obj.restrict f0)
    have : IsNoetherian R (F.obj E.obj) := inferInstance
    let sub : ℕ → Submodule R (F.obj E.obj) := fun N =>
      LinearMap.range (F.map (j N).hom).hom
    have hmono : Monotone sub := monotone_nat_of_le_succ fun N => by
      rintro _ ⟨y, rfl⟩
      refine ⟨(F.map (u N).hom).hom y, ?_⟩
      rw [← ModuleCat.comp_apply, ← F.map_comp]
      change (F.map ((u N ≫ j (N + 1)).hom)).hom y = _; rw [huj N]
    obtain ⟨N₀, hN₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨sub, hmono⟩
    refine ⟨N₀, fun N hN => ?_⟩
    have hrange_eq : sub N = sub (N + 1) :=
      (hN₀ N hN).symm.trans (hN₀ (N + 1) (Nat.le_succ_of_le hN))
    have hinj : ∀ m, Function.Injective (F.map (j m).hom).hom := fun m y₁ y₂ hy => by
      have h1 := congrArg (F.map (r m).hom).hom hy
      have hid : F.map (j m).hom ≫ F.map (r m).hom = 𝟙 _ := by
        rw [← F.map_comp]; change F.map ((j m ≫ r m).hom) = _; rw [hjr m]; exact F.map_id _
      simpa [← ModuleCat.comp_apply, hid] using h1
    have hcompN : (F.map (j (N + 1)).hom).hom.comp (F.map (u N).hom).hom =
        (F.map (j N).hom).hom := by
      ext y; change ((F.map (u N).hom ≫ F.map (j (N + 1)).hom).hom) y = _
      rw [← F.map_comp]; change (F.map ((u N ≫ j (N + 1)).hom)).hom y = _; rw [huj N]
    have hbij : Function.Bijective (F.map (u N).hom).hom := by
      refine ⟨fun y₁ y₂ hy => hinj N (by
          rw [← hcompN, LinearMap.comp_apply, LinearMap.comp_apply, hy]), fun z => ?_⟩
      have hz : (F.map (j (N + 1)).hom).hom z ∈ sub N := by
        rw [hrange_eq]; exact ⟨z, rfl⟩
      rcases hz with ⟨y, hy⟩
      exact ⟨y, hinj (N + 1) (by rw [← LinearMap.comp_apply, hcompN, hy])⟩
    have hisoF : IsIso (F.map (u N).hom) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    have : SheafOfModules.IsQuasicoherent.{0} (G N).obj := (G N).2.1
    have : SheafOfModules.IsQuasicoherent.{0} (G (N + 1)).obj := (G (N + 1)).2.1
    let uS := (Scheme.Modules.restrictFunctor f0).map (u N).hom
    have hisoS : IsIso uS := by
      let uqc : (⟨_, inferInstance⟩ :
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory) ⟶
          ⟨_, inferInstance⟩ := ObjectProperty.homMk uS
      have : IsIso ((tildeEquiv (R := R)).inverse.map uqc) := hisoF
      have : IsIso uqc := isIso_of_reflects_iso uqc (tildeEquiv (R := R)).inverse
      exact (ObjectProperty.ι _).map_isIso uqc
    have hisoU' : IsIso ((Scheme.Modules.restrictFunctor U.2.isoSpec.hom).map uS) :=
      inferInstance
    let natIso : Scheme.Modules.restrictFunctor f0 ⋙
        Scheme.Modules.restrictFunctor U.2.isoSpec.hom ≅
        Scheme.Modules.restrictFunctor U.1.ι :=
      (Scheme.Modules.restrictFunctorComp _ _).symm ≪≫
        Scheme.Modules.restrictFunctorCongr (by simp [f0])
    exact (NatIso.isIso_map_iff natIso (u N).hom).mp hisoU'
  choose Nfn hNfn using hstab
  let N₀ : ℕ := A.sup Nfn
  refine ⟨N₀, ?_⟩
  have : IsIso ((ObjectProperty.ι (isCoherent X)).map (u N₀)) :=
    isIso_of_restrict_openCover (u N₀).hom (fun U : A => U.1.1) hAcov
      (fun U => hNfn U.1 N₀ (Finset.le_sup U.2))
  exact isIso_of_fully_faithful (ObjectProperty.ι (isCoherent X)) (u N₀)

end Mo384589Proof

/-- For every prime `p`, every smooth variety `X` of dimension at least `2` over `Spec 𝔽_p`, and
every sequence `(C_i)_{i ≥ 1}` of smooth closed space-filling curves in `X` with
`Z_i = ⋃_{j=1}^i C_j`, the 2-categorical inverse limit `lim_i Coh(Z_i)` admits an object with an
infinite strictly ascending chain of split subobjects, whereas `Coh(X)` does not; hence the two
categories are never equivalent. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384589.main) := by
  rintro ⟨p, hp, X, π, hsm, _, hcomp, _, hdim, C, ⟨eqv⟩⟩
  obtain ⟨F, G, j, r, u, hjr, huj, hnotiso⟩ :=
    Mo384589Proof.exists_strict_split_chain_cohLimit hdim C
  obtain ⟨N, hiso⟩ := Mo384589Proof.exists_isIso_in_split_chain_coh π
    (eqv.functor.obj F) (fun N => eqv.functor.obj (G N))
    (fun N => eqv.functor.map (j N)) (fun N => eqv.functor.map (r N))
    (fun N => eqv.functor.map (u N))
    (fun N => by rw [← eqv.functor.map_comp, hjr N, eqv.functor.map_id])
    (fun N => by rw [← eqv.functor.map_comp, huj N])
  exact hnotiso N (isIso_of_reflects_iso (u N) eqv.functor)
