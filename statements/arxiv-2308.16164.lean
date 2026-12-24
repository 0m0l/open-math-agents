import Mathlib

/-!
# Hodge Structures Not Coming from Geometry: Filtration Quotients, Horizontal Codimension, and Weight Examples

Source: https://arxiv.org/abs/2308.16164
(Tobias Kreutz, "Hodge structures not coming from geometry": Section 1 (`hcodim` and the weight-1
vs. `trdeg = 0` examples), Theorem `thmHSnotgeometric` and its Griffiths-transversality remark,
Corollary `CorShimuraType`, and Section `sectionexamples` on Hodge structures of Shimura type and
of type `(n, 0, ..., 0, n)` for `n ≥ 2`.)

Conventions mapped to Mathlib:
- Given a finite-dimensional complex Lie algebra/vector space `𝔤` with decreasing Hodge
  filtration subspaces `F0 ≤ Fm1 ≤ ⊤`, we define `flagDim = finrank (𝔤 ⧸ F0)`,
  `horizDim = finrank (Fm1 ⧸ F0)` (via `F0.comap Fm1.subtype`), and `hcodim = finrank (𝔤 ⧸ Fm1)`.
- The Hodge filtration on `End_ℂ(V₁ × V₂)` for a 2-piece Hodge decomposition `V₁ ⊕ V₂` of
  bidegrees `(n, 0)` and `(0, n)` (`n ≥ 1`) is explicitly represented by
  `F_p (V₁ × V₂)` and `F^r End = {T | ∀ p, T (F_p) ⊆ F_{p + r}}`.

Not stated:
- Andre motives, motivic Galois groups, Mumford-Tate domains, variations of Hodge structure,
  the spreading-out argument in Proposition `propdescent`, the conjecture that Hodge cycles are
  motivated, and Andre's generalized Grothendieck period conjecture (their resulting transcendence
  degree bounds are taken as explicit hypotheses in Theorem `thmHSnotgeometric` and Corollary
  `CorShimuraType`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2308_16164

def twoPieceFilt (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (n : ℤ) (p : ℤ) : Submodule ℂ (V₁ × V₂) :=
  if p ≤ 0 then ⊤
  else if p ≤ n then LinearMap.range (LinearMap.inl ℂ V₁ V₂)
  else ⊥

def endFilt (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (n r : ℤ) : Submodule ℂ (Module.End ℂ (V₁ × V₂)) where
  carrier := {T | ∀ p : ℤ, ∀ v ∈ twoPieceFilt V₁ V₂ n p, T v ∈ twoPieceFilt V₁ V₂ n (p + r)}
  zero_mem' := fun _ _ _ => Submodule.zero_mem _
  add_mem' := fun ha hb p v hv => Submodule.add_mem _ (ha p v hv) (hb p v hv)
  smul_mem' := fun c _ ha p v hv => Submodule.smul_mem _ c (ha p v hv)

def MainClaim : Prop :=
  (∀ (𝔤 : Type) [AddCommGroup 𝔤] [Module ℂ 𝔤] [FiniteDimensional ℂ 𝔤]
    (F0 Fm1 : Submodule ℂ 𝔤),
    F0 ≤ Fm1 →
    let flagDim := Module.finrank ℂ (𝔤 ⧸ F0)
    let horizDim := Module.finrank ℂ (Fm1 ⧸ F0.comap Fm1.subtype)
    let hcodim := Module.finrank ℂ (𝔤 ⧸ Fm1)
    flagDim = Module.finrank ℂ 𝔤 - Module.finrank ℂ F0 ∧
    horizDim = Module.finrank ℂ Fm1 - Module.finrank ℂ F0 ∧
    hcodim = Module.finrank ℂ 𝔤 - Module.finrank ℂ Fm1 ∧
    flagDim = horizDim + hcodim ∧
    (hcodim = 0 ↔ Fm1 = ⊤) ∧
    (horizDim = 0 ↔ Fm1 = F0) ∧
    (∀ trdegH trdegK : ℕ,
      flagDim ≤ trdegH + trdegK →
      trdegK ≤ horizDim →
      hcodim ≤ trdegH) ∧
    (∀ trdegH trdegK : ℕ,
      trdegH = 0 →
      flagDim ≤ trdegH + trdegK →
      trdegK ≤ horizDim →
      Fm1 = ⊤)) ∧
  (∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂],
    endFilt V₁ V₂ 1 (-1) = ⊤ ∧
    Module.finrank ℂ (Module.End ℂ (V₁ × V₂) ⧸ endFilt V₁ V₂ 1 (-1)) = 0) ∧
  (∀ (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂] (n : ℤ)
    (Fm1 F0 : Submodule ℂ (Module.End ℂ (V₁ × V₂))),
    2 ≤ n →
    Fm1 = endFilt V₁ V₂ n (-1) →
    F0 = endFilt V₁ V₂ n 0 →
    Fm1 = F0 ∧
    F0.comap Fm1.subtype = ⊤ ∧
    (∀ (Q : Type) [AddCommGroup Q] [Module ℂ Q] (π : Fm1 →ₗ[ℂ] Q),
      Function.Surjective π →
      LinearMap.ker π = F0.comap Fm1.subtype →
      Module.finrank ℂ Q = 0) ∧
    Module.finrank ℂ (Module.End ℂ (V₁ × V₂) ⧸ Fm1) =
      Module.finrank ℂ (Module.End ℂ (V₁ × V₂) ⧸ F0))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2308_16164
