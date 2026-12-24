import Mathlib

/-!
# Conjugation of faces in root systems

Source: https://mathoverflow.net/questions/88731

Let `(V, Φ)` be a root system of rank `n` with Weyl group `W`. For a face `F` (a facette of the
hyperplane arrangement cut out by the roots/coroots, in the sense of Bourbaki, Lie Groups and Lie
Algebras, Ch. V, section 1.2), let `V_F` be the subspace spanned by `F` and `W_F` be the stabilizer
of `V_F` in `W` (corresponding in a split reductive group `G` to the normalizer `N_G(M)` of the
Levi subgroup `M` attached to `F`). Consider the two conditions:
* (i) `0` is the only vector in `V_F` invariant under `W_F`.
* (ii) Every face `F'` spanning the same subspace `V_F` lies in the `W`-orbit of `F`.

The question asks whether `(i) → (ii)` holds for every root system (equivalently, whether for every
Levi subgroup `M` of a parabolic subgroup of a split reductive group `G`, if no proper Levi
subgroup contains `N_G(M)`, then any two parabolic subgroups with Levi `M` are conjugate in `G`).

Translation choices:
* We formalize a finite crystallographic reduced irreducible real root system using Mathlib's
  `RootPairing ι ℝ M N` equipped with `[Fintype ι]`, `[P.IsRootSystem]`, `[P.IsCrystallographic]`,
  `[P.IsReduced]`, and `[P.IsIrreducible]`. Requiring reducedness, crystallographic integrality,
  and irreducibility makes the universal claim as conservative as possible (and its disproof as
  strong as possible).
* A face (Bourbaki facette) in the root space `M` is a nonempty equivalence class of vectors having
  identical strict signs under all coroot functionals `P.coroot' i : M →ₗ[ℝ] ℝ` (equivalently, the
  signs of `⟨α_i, x⟩` for any Weyl-invariant inner product, since each coroot is a positive multiple
  of the dual of the corresponding root).
* The Weyl group `P.weylGroup` acts linearly on `M` via the canonical `DistribMulAction`. The
  stabilizer `W_F` of the spanned subspace `V_F = Submodule.span ℝ F` consists of all
  `w : P.weylGroup` satisfying `∀ u : M, w • u ∈ V_F ↔ u ∈ V_F` (matching condition (iii) in the
  source question: no proper Levi subgroup contains `N_G(M)`, since a nonzero open face always has
  a nonzero barycenter fixed by its own setwise stabilizer).
-/

namespace OMA.S_mo_88731

/-- Two points of `M` lie in the same face (facette) of the root system `P` if every coroot
functional `P.coroot' i` takes the same sign (positive, zero, or negative) at both points. -/
def SameFace {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (x y : M) : Prop :=
  ∀ i : ι, (0 < P.coroot' i x ↔ 0 < P.coroot' i y) ∧ (P.coroot' i x < 0 ↔ P.coroot' i y < 0)

/-- The face (Bourbaki facette) of `P` containing `x : M`. -/
def faceOf {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (x : M) : Set M :=
  {y : M | SameFace P x y}

/-- A subset `F ⊆ M` is a face of `P` if it is the face of some point `x : M`. -/
def IsFace {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) (F : Set M) : Prop :=
  ∃ x : M, F = faceOf P x

/-- Does condition (i) imply condition (ii) for every finite crystallographic reduced irreducible
root system and every face `F`? -/
theorem main :
    ∀ {ι M N : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
      [P.IsIrreducible] (F : Set M),
      IsFace P F →
      (∀ v ∈ Submodule.span ℝ F,
        (∀ w : P.weylGroup,
          (∀ u : M, w • u ∈ Submodule.span ℝ F ↔ u ∈ Submodule.span ℝ F) → w • v = v) →
        v = 0) →
      ∀ F' : Set M, IsFace P F' → Submodule.span ℝ F' = Submodule.span ℝ F →
        ∃ w : P.weylGroup, (fun x ↦ w • x) '' F = F' := by
  sorry

end OMA.S_mo_88731
