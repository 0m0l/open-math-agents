import Mathlib

/-!
# Ind-scheme / ind-variety structure on an infinite disjoint union of number field spectra

Source: https://mathoverflow.net/questions/293489

Given a tower `K₁ ⊂ K₂ ⊂ ...` of number fields over `ℚ` with `[Kₙ : ℚ] = 2ⁿ`, let
`X := ∐_{n ≥ 1} Spec Kₙ` as a `ℚ`-scheme. Then:
1. Such a tower genuinely exists (for example `Kₙ = ℚ(ζ_{2^{n+1}})`),
2. The structure morphism `p : X ⟶ Spec ℚ` is locally of finite type, while `X` is not
   quasi-compact (`¬ CompactSpace X` and `¬ QuasiCompact p`),
3. Defining the finite partial disjoint unions `X_N := ∐_{1 ≤ i ≤ N+1} Spec Kᵢ` over `ℚ`,
   each `X_N` is affine, quasi-compact, and locally of finite type over `ℚ` (a finite-type
   `ℚ`-scheme / 0-dimensional `ℚ`-variety), all transition morphisms `X_m ⟶ X_n` (`m ≤ n`)
   and canonical inclusions `X_N ⟶ X` are both closed immersions and open immersions,
   `X ≅ colim_N X_N` in `Over (Spec ℚ)` and in `Scheme`, and for every quasi-compact
   (in particular every affine) `ℚ`-scheme `S`,
   `Hom_ℚ(S, X) ≅ colim_N Hom_ℚ(S, X_N)` via the induced filtered colimit cocone.
   Thus `X` is naturally an ind-scheme (ind-variety) over `ℚ`.
-/

namespace OMA.S_mo_293489

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

/-- The affine spectrum `Spec (K n)` as a scheme in `Scheme.{0}`. -/
abbrev specK (K : ℕ → Type) [∀ n, Field (K n)] (n : ℕ) : Scheme.{0} :=
  Spec (.of (K n))

/-- The canonical structure morphism `Spec (K n) ⟶ Spec ℚ`. -/
abbrev specKHom (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] (n : ℕ) :
    specK K n ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (K n)))

/-- The infinite disjoint union `∐ n : ℕ, Spec (K n)`. -/
abbrev disjScheme (K : ℕ → Type) [∀ n, Field (K n)] : Scheme.{0} :=
  ∐ specK K

/-- The canonical `ℚ`-scheme structure morphism `∐ n : ℕ, Spec (K n) ⟶ Spec ℚ`. -/
abbrev structHom (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] :
    disjScheme K ⟶ Spec (.of ℚ) :=
  Sigma.desc (specKHom K)

/-- The `N`-th finite stage `∐ i : Fin (N + 1), Spec (K i)`. -/
abbrev stageScheme (K : ℕ → Type) [∀ n, Field (K n)] (N : ℕ) : Scheme.{0} :=
  ∐ fun i : Fin (N + 1) => specK K i.1

/-- The structure morphism from the `N`-th finite stage to `Spec ℚ`. -/
abbrev stageHom (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] (N : ℕ) :
    stageScheme K N ⟶ Spec (.of ℚ) :=
  Sigma.desc fun i : Fin (N + 1) => specKHom K i.1

/-- The transition morphism `stageScheme K m ⟶ stageScheme K n` for `m ≤ n`. -/
abbrev stageMap (K : ℕ → Type) [∀ n, Field (K n)] {m n : ℕ} (h : m ≤ n) :
    stageScheme K m ⟶ stageScheme K n :=
  Sigma.desc fun i : Fin (m + 1) =>
    Sigma.ι (fun j : Fin (n + 1) => specK K j.1)
      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ h)⟩

/-- The filtered diagram `ℕ ⥤ Over (Spec ℚ)` of finite partial disjoint unions `X_N`. -/
def stageDiagram (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] :
    ℕ ⥤ Over (Spec (.of ℚ)) where
  obj N := Over.mk (stageHom K N)
  map {m n} f :=
    Over.homMk (stageMap K (leOfHom f)) (by
      apply Sigma.hom_ext
      intro i
      simp)
  map_id N := by
    ext1
    apply Sigma.hom_ext
    intro i
    simp
  map_comp {m n k} f g := by
    ext1
    apply Sigma.hom_ext
    intro i
    simp

/-- The cocone over `stageDiagram K` with vertex `Over.mk (structHom K)`. -/
def disjCocone (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] :
    Cocone (stageDiagram K) where
  pt := Over.mk (structHom K)
  ι :=
    { app := fun N =>
        Over.homMk (Sigma.desc fun i : Fin (N + 1) => Sigma.ι (specK K) i.1) (by
          apply Sigma.hom_ext
          intro i
          simp [stageDiagram])
      naturality := fun {m n} f => by
        ext1
        apply Sigma.hom_ext
        intro i
        simp [stageDiagram] }

end

theorem main :
    (∃ (K₀ : ℕ → Type) (_ : ∀ n, Field (K₀ n)) (_ : ∀ n, Algebra ℚ (K₀ n))
        (_ : ∀ n, NumberField (K₀ n)),
      Nonempty (∀ n, K₀ n →ₐ[ℚ] K₀ (n + 1)) ∧
        ∀ n, Module.finrank ℚ (K₀ n) = 2 ^ (n + 1)) ∧
    (∀ (K : ℕ → Type) [∀ n, Field (K n)] [∀ n, Algebra ℚ (K n)] [∀ n, NumberField (K n)],
      (∀ n, K n →ₐ[ℚ] K (n + 1)) →
      (∀ n, Module.finrank ℚ (K n) = 2 ^ (n + 1)) →
      LocallyOfFiniteType (structHom K) ∧
      ¬ QuasiCompact (structHom K) ∧
      ¬ CompactSpace (disjScheme K) ∧
      (∀ N : ℕ,
        IsAffine (stageScheme K N) ∧
        CompactSpace (stageScheme K N) ∧
        QuasiCompact (stageHom K N) ∧
        LocallyOfFiniteType (stageHom K N)) ∧
      (∀ {m n : ℕ} (h : m ≤ n),
        IsClosedImmersion ((stageDiagram K).map (homOfLE h)).left ∧
        IsOpenImmersion ((stageDiagram K).map (homOfLE h)).left) ∧
      (∀ N : ℕ,
        IsClosedImmersion ((disjCocone K).ι.app N).left ∧
        IsOpenImmersion ((disjCocone K).ι.app N).left) ∧
      Nonempty (IsColimit (disjCocone K)) ∧
      Nonempty (IsColimit ((Over.forget (Spec (.of ℚ))).mapCocone (disjCocone K))) ∧
      ∀ (S : Over (Spec (.of ℚ))), CompactSpace S.left →
        Nonempty (IsColimit ((coyoneda.obj (Opposite.op S)).mapCocone (disjCocone K)))) := by
  sorry

end OMA.S_mo_293489
