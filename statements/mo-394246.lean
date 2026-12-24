import Mathlib

/-!
# Vector-valued level-1 lift and isotypic decomposition for `Γ(N)` modular forms

Source: https://mathoverflow.net/questions/394246
("Fourier expansion of GL(n) automorphic forms for congruence subgroups",
comment [0])

## Mathematical statement formalized
Comment [0] observes a standard trick for handling congruence subgroups: the
finite quotient group `H = Γ(1) / Γ(N)` acts on the space of `Γ(N)` automorphic
forms, so a `Γ(N)` form lifts to a vector-valued form for the full group
`Γ(1) = SL(2, ℤ)` transforming under a representation of `H`, and decomposes
into irreducible/isotypic components.

For every `N ≥ 1` (`[NeZero N]`) and integer weight `k : ℤ`, writing
`Γ(N) = CongruenceSubgroup.Gamma N` and `H = SL(2, ℤ) ⧸ Γ(N)` (a finite group):
1. Normality and `H`-action: `Γ(N)` is normal of finite index in `SL(2, ℤ)`,
   and for every `f : ModularForm (↑Γ(N) : Subgroup (GL (Fin 2) ℝ)) k` and
   `γ : SL(2, ℤ)`, the slash translate `f ∣[k] γ` is again a holomorphic
   `ModularForm` of weight `k` for `Γ(N)`, depending only on the coset
   `π(γ) ∈ H`.
2. Vector-valued `SL(2, ℤ)` lift: defining `F : ℍ → (H → ℂ)` by
   `F τ h = (f ∣[k] h.out) τ`, we have `F τ (π γ) = (f ∣[k] γ) τ`, every
   component `τ ↦ F τ h` is holomorphic on `ℍ` and bounded at `∞`, and `F`
   transforms under all of `SL(2, ℤ)` via the right regular representation of
   `H`: `((fun z ↦ F z h) ∣[k] γ) τ = F τ (h * π γ)`.
3. Trace to level 1 and character isotypic projections:
   - the averaged trace `(|H|⁻¹ : ℂ) • ∑ h : H, f ∣[k] h.out` defines a genuine
     level-1 modular form `T : ModularForm 𝒮ℒ k`;
   - for any multiplicative character `χ : H →* ℂˣ`, the projection
     `P_χ f := (|H|⁻¹ : ℂ) • ∑ h : H, (χ h : ℂ)⁻¹ • (f ∣[k] h.out)` is a
     holomorphic `ModularForm` for `Γ(N)` transforming under all of `SL(2, ℤ)`
     by `(P_χ f) ∣[k] γ = (χ (π γ) : ℂ) • (P_χ f)`;
   - the character projections `P_χ` are idempotent (`P_χ (P_χ f) = P_χ f`) and
     mutually orthogonal (`χ₁ ≠ χ₂ → P_{χ₁} (P_{χ₂} f) = 0`).

## Conventions
- `CongruenceSubgroup.Gamma N` is Mathlib's principal congruence subgroup
  `Γ(N) ⊆ SL(2, ℤ)`, coerced to `Subgroup (GL (Fin 2) ℝ)`.
- `𝒮ℒ` is Mathlib's image of `SL(2, ℤ)` in `GL (Fin 2) ℝ`.
- `SlashAction.slash` (`∣[k]`) is Mathlib's weight-`k` slash operator.

## What is not formalized
We treat classical holomorphic modular forms on `GL(2)` (`SL(2, ℤ)` and `Γ(N)`)
rather than higher-rank `GL(n)` Maass/automorphic forms or their
Fourier–Whittaker expansions.

Credit: @yhay81
-/

namespace OMA.S_mo_394246

open UpperHalfPlane hiding I
open ModularForm CongruenceSubgroup
open scoped Manifold ModularForm MatrixGroups

noncomputable def gammaSlashForm {N : ℕ} {k : ℤ}
    (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) (γ : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[k] γ

noncomputable def vecLift {N : ℕ} {k : ℤ}
    (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) (τ : ℍ)
    (h : SL(2, ℤ) ⧸ Gamma N) : ℂ :=
  gammaSlashForm f h.out τ

noncomputable def charProj {N : ℕ} [NeZero N] {k : ℤ}
    (χ : letI : (Gamma N).Normal := Gamma_normal N; (SL(2, ℤ) ⧸ Gamma N) →* ℂˣ)
    (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k) : ℍ → ℂ :=
  letI : (Gamma N).Normal := Gamma_normal N
  letI : Fintype (SL(2, ℤ) ⧸ Gamma N) := Fintype.ofFinite _
  ((Nat.card (SL(2, ℤ) ⧸ Gamma N) : ℂ)⁻¹) •
    ∑ h : SL(2, ℤ) ⧸ Gamma N, (((χ h)⁻¹ : ℂˣ) : ℂ) • gammaSlashForm f h.out

theorem main :
    ∀ (N : ℕ) [NeZero N] (k : ℤ),
      letI : (Gamma N).Normal := Gamma_normal N
      Finite (SL(2, ℤ) ⧸ Gamma N) ∧
      (Gamma N).Normal ∧
      ∀ (f : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k),
        (∀ γ : SL(2, ℤ),
          ∃ g : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k,
            (g : ℍ → ℂ) = gammaSlashForm f γ) ∧
        (∀ γ₁ γ₂ : SL(2, ℤ),
          QuotientGroup.mk' (Gamma N) γ₁ = QuotientGroup.mk' (Gamma N) γ₂ →
            gammaSlashForm f γ₁ = gammaSlashForm f γ₂) ∧
        (∀ (γ : SL(2, ℤ)) (τ : ℍ),
          vecLift f τ (QuotientGroup.mk' (Gamma N) γ) = gammaSlashForm f γ τ) ∧
        (∀ h : SL(2, ℤ) ⧸ Gamma N,
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ ↦ vecLift f τ h) ∧
          IsBoundedAtImInfty (fun τ : ℍ ↦ vecLift f τ h)) ∧
        (∀ (γ : SL(2, ℤ)) (h : SL(2, ℤ) ⧸ Gamma N) (τ : ℍ),
          ((fun z : ℍ ↦ vecLift f z h) ∣[k] γ) τ =
            vecLift f τ (h * QuotientGroup.mk' (Gamma N) γ)) ∧
        (∃ T : ModularForm 𝒮ℒ k,
          (T : ℍ → ℂ) = charProj 1 f) ∧
        (∀ χ : (SL(2, ℤ) ⧸ Gamma N) →* ℂˣ,
          (∃ g : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k,
            (g : ℍ → ℂ) = charProj χ f) ∧
          (∀ γ : SL(2, ℤ),
            charProj χ f ∣[k] γ = (χ (QuotientGroup.mk' (Gamma N) γ) : ℂ) • charProj χ f)) ∧
        (∀ (χ₁ χ₂ : (SL(2, ℤ) ⧸ Gamma N) →* ℂˣ)
            (g₁ g₂ : ModularForm (↑(Gamma N) : Subgroup (GL (Fin 2) ℝ)) k),
          (g₂ : ℍ → ℂ) = charProj χ₂ f →
          (g₁ : ℍ → ℂ) = charProj χ₁ g₂ →
          (χ₁ = χ₂ → (g₁ : ℍ → ℂ) = charProj χ₂ f) ∧
          (χ₁ ≠ χ₂ → (g₁ : ℍ → ℂ) = 0)) := by sorry

end OMA.S_mo_394246
