import Mathlib

/-!
# Local Flat Example With a Lower-Dimensional Conormal Component

Source: https://mathoverflow.net/q/369164
Location: Comment [0] (4th and 5th comments on the question):
- Comparison example (4th comment): `f₁ : 𝔸⁵ → 𝔸³`,
  `(x₁, x₂, x₃, x₄, x₅) ↦ (x₁, x₂, x₁ x₃ + x₂ x₄ + x₅²)`, where the nontrivial part of
  `(f₁ × id)(df₁⁻¹(o))` has dimension `3 = dim 𝔸³`.
- Local example (5th comment, Jason Starr): `f : 𝔸³ → 𝔸²`,
  `(x, y, z) ↦ (x, x² z + y²)`, where the nontrivial part of `(f × id)(df⁻¹(o))` is a
  1-dimensional irreducible component of dimension `1 < 2 = dim 𝔸²`.

Statement:
For a differentiable map `g : (Fin m → ℂ) → (Fin n → ℂ)`, define its conormal projection
`C(g) = {(a, ω) ∈ (Fin n → ℂ) × ((Fin n → ℂ) →L[ℂ] ℂ) | ∃ p, g p = a ∧ ω.comp (fderiv ℂ g p) = 0}`
(literally `(g × id)(dg⁻¹(o))` using constant 1-forms `ω` on `ℂⁿ`).
We identify a linear functional `ω : (Fin n → ℂ) →L[ℂ] ℂ` with its coordinate vector
`v ∈ Fin n → ℂ` via `ω(u) = ∑ i, v i * u i`, and use the Zariski topology on `Fin k → ℂ`
(common zero loci of polynomials in `MvPolynomial (Fin k) ℂ`).

Part 1 (Jason Starr's local example `f(x, y, z) = (x, x² z + y²)`):
- `f` is complex-analytic (`ContDiff ℂ ω`) and surjective onto `ℂ²`;
- every fiber is 1-dimensional: for `a ≠ 0`, `f⁻¹(a, b)` is in bijection with `ℂ` via
  `y ↦ (a, y, (b - y²) / a²)`, and for `a = 0`, `f⁻¹(0, b) = {(0, y, z) | y² = b, z ∈ ℂ}`;
- `f` is a submersion (`fderiv ℂ f p` surjective) precisely on `{(x, y, z) | x ≠ 0 ∨ y ≠ 0}`;
- `C(f) = Z₀ ∪ Z₁` where `Z₀ = {(a, 0) | a ∈ ℂ²}` (the zero section, linear subspace of
  `finrank ℂ = 2`) and `Z₁ = {(0, ω) | ω(e₀) = 0}` (linear subspace of `finrank ℂ = 1 < 2`);
- in coordinates `ℂ⁴`, `Z₀` and `Z₁` are both Zariski-closed and Zariski-irreducible (no product
  of two polynomials vanishes on `Zᵢ` unless one factor does), with `Z₁ ⊈ Z₀` and `Z₀ ⊈ Z₁`, so
  `Z₁` is a distinct irreducible component of `C(f)` of dimension `1 < 2 = dim ℂ²`.

Part 2 (OP's comparison example `f₁(x₁, x₂, x₃, x₄, x₅) = (x₁, x₂, x₁ x₃ + x₂ x₄ + x₅²)`):
- `f₁` is complex-analytic (`ContDiff ℂ ω`) and surjective onto `ℂ³`;
- `C(f₁) = (Set.univ ×ˢ {0}) ∪ W` where `W = {(0, ω) | ω(e₂) ≠ 0}`;
- the coordinate image of `W` in `ℂ⁶` has Zariski closure `{(0, 0, 0)} × ℂ³` (every polynomial
  in `MvPolynomial (Fin 6) ℂ` vanishing on `W` vanishes on all of `{(0, 0, 0)} × ℂ³`), which is a
  Zariski-irreducible linear subspace of `finrank ℂ = 3 = dim ℂ³`.

What is not formalized:
The global question for a flat morphism `f : X → A` from a smooth complex projective variety `X`
to an abelian variety `A` (which remains open in the thread, and projectivizing `f` introduces
singularities). This formalizes the complete analysis of both explicit local examples in
comment [0].

Credit: @yhay81
-/

namespace OMA.S_mo_369164

theorem main :
    let f : (Fin 3 → ℂ) → (Fin 2 → ℂ) := fun p => ![p 0, p 0 ^ 2 * p 2 + p 1 ^ 2]
    let f₁ : (Fin 5 → ℂ) → (Fin 3 → ℂ) := fun p =>
      ![p 0, p 1, p 0 * p 2 + p 1 * p 3 + p 4 ^ 2]
    let conormal : ∀ {m n : ℕ}, ((Fin m → ℂ) → (Fin n → ℂ)) →
        Set ((Fin n → ℂ) × ((Fin n → ℂ) →L[ℂ] ℂ)) :=
      fun g => {q | ∃ p, g p = q.1 ∧ q.2.comp (fderiv ℂ g p) = 0}
    let zarIrred : ∀ {k : ℕ}, Set (Fin k → ℂ) → Prop :=
      fun {k} S => S.Nonempty ∧ ∀ P Q : MvPolynomial (Fin k) ℂ,
        (∀ x ∈ S, MvPolynomial.eval x (P * Q) = 0) →
          (∀ x ∈ S, MvPolynomial.eval x P = 0) ∨ (∀ x ∈ S, MvPolynomial.eval x Q = 0)
    -- Part 1: Jason Starr's local example f(x, y, z) = (x, x² z + y²)
    (ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      Function.Surjective f ∧
      (∀ (a b : ℂ), a ≠ 0 →
        Nonempty (ℂ ≃ {p : Fin 3 → ℂ // f p = ![a, b]})) ∧
      (∀ b : ℂ,
        {p : Fin 3 → ℂ | f p = ![0, b]} = {p | p 0 = 0 ∧ p 1 ^ 2 = b}) ∧
      (∀ p : Fin 3 → ℂ,
        Function.Surjective (fderiv ℂ f p) ↔ p 0 ≠ 0 ∨ p 1 ≠ 0) ∧
      (let Z₀ : Set ((Fin 2 → ℂ) × ((Fin 2 → ℂ) →L[ℂ] ℂ)) := Set.univ ×ˢ {0}
       let Z₁ : Set ((Fin 2 → ℂ) × ((Fin 2 → ℂ) →L[ℂ] ℂ)) :=
         {0} ×ˢ {ω | ω (Pi.single 0 1) = 0}
       let Z₀c : Set (Fin 4 → ℂ) := {x | x 2 = 0 ∧ x 3 = 0}
       let Z₁c : Set (Fin 4 → ℂ) := {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}
       let W₁ : Submodule ℂ (Fin 4 → ℂ) :=
         { carrier := Z₁c
           zero_mem' := by simp [Z₁c]
           add_mem' := fun ha hb => by simp [Z₁c, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
           smul_mem' := fun c _ ha => by simp [Z₁c, ha.1, ha.2.1, ha.2.2] }
       conormal f = Z₀ ∪ Z₁ ∧
       ¬ (Z₁ ⊆ Z₀) ∧
       ¬ (Z₀ ⊆ Z₁) ∧
       zarIrred Z₀c ∧
       zarIrred Z₁c ∧
       (∃ S : Set (MvPolynomial (Fin 4) ℂ),
         Z₀c = {x | ∀ P ∈ S, MvPolynomial.eval x P = 0}) ∧
       (∃ S : Set (MvPolynomial (Fin 4) ℂ),
         Z₁c = {x | ∀ P ∈ S, MvPolynomial.eval x P = 0}) ∧
       Module.finrank ℂ W₁ = 1 ∧
       Module.finrank ℂ W₁ < Module.finrank ℂ (Fin 2 → ℂ))) ∧
    -- Part 2: comparison example f₁(x₁..x₅) = (x₁, x₂, x₁ x₃ + x₂ x₄ + x₅²)
    (ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁ ∧
      Function.Surjective f₁ ∧
      (let W : Set ((Fin 3 → ℂ) × ((Fin 3 → ℂ) →L[ℂ] ℂ)) :=
         {0} ×ˢ {ω | ω (Pi.single 2 1) ≠ 0}
       let Wc : Set (Fin 6 → ℂ) := {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 5 ≠ 0}
       let Wbar : Set (Fin 6 → ℂ) := {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0}
       let Mbar : Submodule ℂ (Fin 6 → ℂ) :=
         { carrier := Wbar
           zero_mem' := by simp [Wbar]
           add_mem' := fun ha hb => by simp [Wbar, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
           smul_mem' := fun c _ ha => by simp [Wbar, ha.1, ha.2.1, ha.2.2] }
       conormal f₁ = (Set.univ ×ˢ {0}) ∪ W ∧
       (∀ P : MvPolynomial (Fin 6) ℂ,
         (∀ x ∈ Wc, MvPolynomial.eval x P = 0) ↔
           (∀ x ∈ Wbar, MvPolynomial.eval x P = 0)) ∧
       zarIrred Wbar ∧
       Module.finrank ℂ Mbar = 3 ∧
       Module.finrank ℂ Mbar = Module.finrank ℂ (Fin 3 → ℂ))) := by
  sorry

end OMA.S_mo_369164
