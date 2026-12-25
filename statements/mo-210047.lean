import Mathlib

/-!
# An estimate for the maximal C*-norm in the group algebra of a free group

Source: https://mathoverflow.net/questions/210047 (posed by Boris Tsygan)

Let `π : F →* G` be a surjective group homomorphism from a finitely generated free group
`F = FreeGroup (Fin n)` onto a group `G`, let `H = π.ker` be its kernel, and let `i : G → F` be a
set-theoretic lifting (`∀ g, π (i g) = g`). Every element of the complex group algebra `ℂ[F]` is
uniquely written as `a = ∑_{g ∈ G} a(g) i(g)` with finitely supported coefficients `a(g) ∈ ℂ[H]`.

For a nonnegative integer `p`, let `w(g)` be the partial reduced word of length `p` of `i(g)`.
The question asks whether the maximal group C*-norm satisfies an estimate
`‖a‖_max^2 ≥ C_p ∑_{g ∈ G} |χ(w(g)⁻¹(a(g)))|^2` for all `a ∈ ℂ[F]` and all unitary characters `χ`
of `H` (where `F` acts on `H` by conjugation), with `C_p` decaying at most polynomially in `p`
(i.e. `C_p ≥ (M (p + 1)^d)⁻¹` for some constants `M > 0` and `d : ℕ`; taking `a = 1` forces
`C_p ≤ 1`, and any positive polynomial lower bound `C_p = P(p) > 0` for all `p : ℕ` also satisfies
such an inverse-polynomial lower bound with `d = 0`).
-/

namespace OMA.S_mo_210047

/-- The complex group algebra element `∑_{g ∈ G} a(g) i(g) ∈ ℂ[F]` assembled from finitely
supported coefficients `a : G →₀ ℂ[ker π]` and a lifting `i : G → F`. -/
noncomputable def assemble {F G : Type} [Group F] [Group G]
    (π : F →* G) (i : G → F) (a : G →₀ MonoidAlgebra ℂ π.ker) : MonoidAlgebra ℂ F :=
  a.sum fun g b =>
    MonoidAlgebra.mapDomain π.ker.subtype b * MonoidAlgebra.single (i g) 1

/-- Conjugation action `h ↦ w * h * w⁻¹` of `w : F` on the normal subgroup `ker π`. -/
def conjKerElem {F G : Type} [Group F] [Group G] (π : F →* G) (w : F) (h : π.ker) : π.ker :=
  ⟨w * h.1 * w⁻¹, (MonoidHom.normal_ker π).conj_mem h.1 h.2 w⟩

/-- Linear extension of conjugation by `w : F` to `ℂ[ker π]`. -/
noncomputable def conjKer {F G : Type} [Group F] [Group G] (π : F →* G)
    (w : F) (b : MonoidAlgebra ℂ π.ker) : MonoidAlgebra ℂ π.ker :=
  MonoidAlgebra.mapDomain (conjKerElem π w) b

/-- Linear (and multiplicative) extension of a unitary character `χ : ker π →* Circle` to
`ℂ[ker π] →ₐ[ℂ] ℂ`. -/
noncomputable def charEval {K : Type} [Group K] (χ : K →* Circle) :
    MonoidAlgebra ℂ K →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ K (Circle.coeHom.comp χ)

/-- The partial word (reduced prefix) of length `p` of an element `x` of a free group. -/
def partialWord {α : Type} [DecidableEq α] (p : ℕ) (x : FreeGroup α) : FreeGroup α :=
  FreeGroup.mk (x.toWord.take p)

/-- Monoid homomorphism `F →* (H →L[ℂ] H)` associated with a unitary representation
`ρ : F →* (H ≃ₗᵢ[ℂ] H)` on a complex Hilbert space `H`. -/
noncomputable def unitaryToCLM {F H : Type} [Group F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : F →* (H ≃ₗᵢ[ℂ] H)) : F →* (H →L[ℂ] H) where
  toFun f := (ρ f).toLinearIsometry.toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun ξ => congr_arg (fun e : H ≃ₗᵢ[ℂ] H => e ξ) ρ.map_one
  map_mul' f₁ f₂ := ContinuousLinearMap.ext fun ξ =>
    congr_arg (fun e : H ≃ₗᵢ[ℂ] H => e ξ) (ρ.map_mul f₁ f₂)

/-- `ℂ`-algebra extension of a unitary representation `ρ` of `F` on a complex Hilbert space `H`
to `ℂ[F] →ₐ[ℂ] (H →L[ℂ] H)`. -/
noncomputable def unitaryRepEval {F H : Type} [Group F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : F →* (H ≃ₗᵢ[ℂ] H)) : MonoidAlgebra ℂ F →ₐ[ℂ] (H →L[ℂ] H) :=
  MonoidAlgebra.lift ℂ (H →L[ℂ] H) F (unitaryToCLM ρ)

/-- The maximal group C*-norm `‖x‖_max = sup_ρ ‖ρ(x)‖` on `ℂ[F]` over all unitary representations
`ρ` of `F` on complex Hilbert spaces. -/
noncomputable def maxCStarNorm {F : Type} [Group F] (x : MonoidAlgebra ℂ F) : ℝ :=
  sSup {r : ℝ | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (ρ : F →* (H ≃ₗᵢ[ℂ] H)), r = ‖unitaryRepEval ρ x‖}

/-- Does every surjective homomorphism `π : FreeGroup (Fin n) →* G` with lifting `i : G → F`
admit a polynomial-in-`p` maximal C*-norm lower bound
`‖a‖_max^2 ≥ C_p ∑_{g ∈ G} |χ(w(g)⁻¹(a(g)))|^2` for all `p : ℕ`, `a ∈ ℂ[F]`, and unitary
characters `χ` of `ker π`? -/
theorem main :
    ∀ (n : ℕ) (G : Type) [Group G] (π : FreeGroup (Fin n) →* G),
      Function.Surjective π →
      ∀ (i : G → FreeGroup (Fin n)), (∀ g : G, π (i g) = g) →
        ∃ (C : ℕ → ℝ) (d : ℕ) (M : ℝ), 0 < M ∧
          (∀ p : ℕ, (M * ((p : ℝ) + 1) ^ d)⁻¹ ≤ C p) ∧
          ∀ (p : ℕ) (a : G →₀ MonoidAlgebra ℂ π.ker) (χ : π.ker →* Circle),
            C p * (∑ g ∈ a.support,
              ‖charEval χ (conjKer π (partialWord p (i g))⁻¹ (a g))‖ ^ 2) ≤
            maxCStarNorm (assemble π i a) ^ 2 := by
  sorry

end OMA.S_mo_210047
