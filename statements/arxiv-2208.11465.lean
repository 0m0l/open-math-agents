import Mathlib

/-!
# Continuity and structure of the fractional conductivity bilinear form

Source: https://arxiv.org/abs/2208.11465
Jesse Railo and Philipp Zimmermann, "Low regularity theory for the inverse fractional
conductivity problem", Section 3, Lemma `prop: bilinear forms conductivity eq`
(Definition of bilinear forms and conductivity matrix, cf. Lemma 8.3 of RZ2022),
together with eqs. `eq:generalNonlocalOperators`, `eq: bound on fractional gradient`,
`eq: conductivity matrix`, and `eq: conductivity bilinear form` in Sections 1-2.

Conventions and honest notes:
- `ℝ^n` is modeled as `EuclideanSpace ℝ (Fin n)` with `n ≥ 1` (`NeZero n`) and Lebesgue
  measure `MeasureTheory.volume`.
- The fractional Laplacian normalization constant is
  `cNS n s = 4^s * Real.Gamma (n / 2 + s) / (Real.pi^(n / 2) * |Real.Gamma (-s)|)`.
- For `0 < s < 1`, the fractional gradient `∇^s u : ℝ^n × ℝ^n → ℝ^n` is
  `fracGrad n s u (x, y) = √(cNS n s / 2) * (u x - u y) / ‖x - y‖^(n/2 + s + 1) • (x - y)`
  (equal to `0` on the diagonal `x = y`).
- The conductivity `γ ∈ L^∞(ℝ^n)` (`MemLp γ ⊤ volume`) is assumed a.e. nonnegative
  (`0 ≤ᵐ[volume] γ`), which is implicit in writing the real square root `γ^{1/2}`
  for a physical conductivity.
- The conductivity matrix is `Θ_γ(x, y) = √(γ x) * √(γ y) • I_n` (`condMatrix`).
- `H^s(ℝ^n)` is modeled via the equivalent Gagliardo-Slobodeckij regularity predicate
  `InHs n s u := MemLp u 2 volume ∧ MemLp (fracGrad n s u) 2 (volume.prod volume)`
  with norm `hsNorm n s u = √((∫ u^2) + (∫ ‖∇^s u‖^2))`.
- The statement establishes positivity of `cNS n s`, pointwise positive semidefiniteness
  of `Θ_γ`, integrability of the bilinear integrand, equality with the nonlocal energy
  formula `eq:generalNonlocalOperators`, a.e.-congruence, symmetry, bilinearity,
  the gradient norm bound `gradL2Norm ≤ hsNorm` (`eq: bound on fractional gradient`),
  the sharp operator-norm bound `|B_γ(u,v)| ≤ ‖γ‖_{L^∞} ‖∇^s u‖_{L^2} ‖∇^s v‖_{L^2}`,
  the `H^s` bound `|B_γ(u,v)| ≤ ‖γ‖_{L^∞} ‖u‖_{H^s} ‖v‖_{H^s}`, explicit `ε`-`δ` joint
  continuity in `hsNorm`, positive semidefiniteness, coercivity under `γ ≥ γ₀ > 0` a.e.,
  and vanishing of `B_γ(u,u)` implying `u =ᵐ 0`.
- What is NOT stated: equivalence between the Bessel-potential and Gagliardo-Slobodeckij
  definitions of `H^s(ℝ^n)`, well-posedness / DN maps, Liouville reduction, and the
  inverse uniqueness theorem.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2208_11465

open MeasureTheory

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def cNS (n : ℕ) (s : ℝ) : ℝ :=
  (4 : ℝ) ^ s * Real.Gamma ((n : ℝ) / 2 + s) /
    (Real.pi ^ ((n : ℝ) / 2) * |Real.Gamma (-s)|)

noncomputable def fracGrad (n : ℕ) (s : ℝ) (u : Euc n → ℝ) (p : Euc n × Euc n) : Euc n :=
  Real.sqrt (cNS n s / 2) •
    ((u p.1 - u p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) / 2 + s + 1)) • (p.1 - p.2)

noncomputable def InHs (n : ℕ) (s : ℝ) (u : Euc n → ℝ) : Prop :=
  MemLp u 2 (volume : Measure (Euc n)) ∧
    MemLp (fracGrad n s u) 2 ((volume : Measure (Euc n)).prod (volume : Measure (Euc n)))

noncomputable def gradL2Norm (n : ℕ) (s : ℝ) (u : Euc n → ℝ) : ℝ :=
  Real.sqrt (∫ p : Euc n × Euc n, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume))

noncomputable def hsNorm (n : ℕ) (s : ℝ) (u : Euc n → ℝ) : ℝ :=
  Real.sqrt ((∫ x : Euc n, u x ^ 2) +
    ∫ p : Euc n × Euc n, ‖fracGrad n s u p‖ ^ 2 ∂(volume.prod volume))

noncomputable def condMatrix (n : ℕ) (γ : Euc n → ℝ) (p : Euc n × Euc n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (γ p.1) * Real.sqrt (γ p.2)) • (1 : Matrix (Fin n) (Fin n) ℝ)

noncomputable def condIntegrand (n : ℕ) (s : ℝ) (γ : Euc n → ℝ) (u v : Euc n → ℝ)
    (p : Euc n × Euc n) : ℝ :=
  dotProduct ((condMatrix n γ p).mulVec (fracGrad n s u p).ofLp) (fracGrad n s v p).ofLp

noncomputable def condForm (n : ℕ) (s : ℝ) (γ : Euc n → ℝ) (u v : Euc n → ℝ) : ℝ :=
  ∫ p : Euc n × Euc n, condIntegrand n s γ u v p ∂(volume.prod volume)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (s : ℝ), 0 < s → s < 1 →
    ∀ (γ : Euc n → ℝ), MemLp γ ⊤ (volume : Measure (Euc n)) → 0 ≤ᵐ[volume] γ →
      0 < cNS n s ∧
      (∀ p : Euc n × Euc n,
        (condMatrix n γ p).IsHermitian ∧
        ∀ w : Euc n, 0 ≤ dotProduct ((condMatrix n γ p).mulVec w.ofLp) w.ofLp) ∧
      (∀ u v : Euc n → ℝ, InHs n s u → InHs n s v →
        Integrable (condIntegrand n s γ u v) (volume.prod volume) ∧
        condForm n s γ u v =
          (cNS n s / 2) *
            ∫ p : Euc n × Euc n,
              (Real.sqrt (γ p.1) * Real.sqrt (γ p.2) / ‖p.1 - p.2‖ ^ ((n : ℝ) + 2 * s)) *
                ((u p.1 - u p.2) * (v p.1 - v p.2)) ∂(volume.prod volume) ∧
        condForm n s γ u v = condForm n s γ v u ∧
        gradL2Norm n s u ≤ hsNorm n s u ∧
        |condForm n s γ u v| ≤
          (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal *
            gradL2Norm n s u * gradL2Norm n s v ∧
        |condForm n s γ u v| ≤
          (eLpNorm γ ⊤ (volume : Measure (Euc n))).toReal *
            hsNorm n s u * hsNorm n s v ∧
        0 ≤ condForm n s γ u u) ∧
      (∀ u₁ u₂ v : Euc n → ℝ, InHs n s u₁ → InHs n s u₂ → InHs n s v →
        condForm n s γ (u₁ + u₂) v = condForm n s γ u₁ v + condForm n s γ u₂ v) ∧
      (∀ u v₁ v₂ : Euc n → ℝ, InHs n s u → InHs n s v₁ → InHs n s v₂ →
        condForm n s γ u (v₁ + v₂) = condForm n s γ u v₁ + condForm n s γ u v₂) ∧
      (∀ (c : ℝ) (u v : Euc n → ℝ),
        condForm n s γ (c • u) v = c * condForm n s γ u v ∧
        condForm n s γ u (c • v) = c * condForm n s γ u v) ∧
      (∀ u u' v v' : Euc n → ℝ, u =ᵐ[volume] u' → v =ᵐ[volume] v' →
        condForm n s γ u v = condForm n s γ u' v') ∧
      (∀ u v : Euc n → ℝ, InHs n s u → InHs n s v →
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ u' v' : Euc n → ℝ, InHs n s u' → InHs n s v' →
            hsNorm n s (u' - u) < δ → hsNorm n s (v' - v) < δ →
            |condForm n s γ u' v' - condForm n s γ u v| < ε) ∧
      (∀ γ₀ : ℝ, 0 < γ₀ → (fun _ : Euc n => γ₀) ≤ᵐ[volume] γ →
        ∀ u : Euc n → ℝ, InHs n s u →
          γ₀ * gradL2Norm n s u ^ 2 ≤ condForm n s γ u u ∧
          (condForm n s γ u u = 0 → u =ᵐ[volume] 0)) := by
  sorry

end OMA.S_arxiv_2208_11465
