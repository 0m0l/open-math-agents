import Mathlib

namespace OMA.S_mo_307410

/-!
# Chirality Boundary Operators for the 3D Dirac Operator at Smooth and Orthogonal-Corner Boundaries

Source: https://mathoverflow.net/questions/307410
(question body: 3D spin manifold `Omega` with Dirac operator `D` whose boundary consists of
two smooth surfaces `Sigma_1, Sigma_2` meeting orthogonally, and boundary operators
`P_+- (psi) := (id +- i gamma(N)) psi` where `N` is the outward unit normal and `gamma` is
Clifford multiplication).

Conventions mapped to Mathlib:
- Spinors lie in `Fin 2 → ℂ` and Clifford multiplication by `v : Fin 3 → ℝ` is realized by
  the 3D Pauli representation `γ(v) = -i (v0 σ1 + v1 σ2 + v2 σ3) : Matrix (Fin 2) (Fin 2) ℂ`.
- Part 1 verifies the Clifford relations `γ(v)^2 = -‖v‖^2 • 1`, `γ(v)ᴴ = -γ(v)`, and
  `γ(v) γ(w) + γ(w) γ(v) = -2 ⟨v, w⟩ • 1`, and that the flat 3D Dirac operator
  `D = ∑_k γ(e_k) ∂_k` satisfies `D^2 = -Δ` on `C^2` spinors `ℝ^3 → Fin 2 → ℂ`.
- Part 2 verifies the chirality boundary operators `P_+(N) = 1 + i γ(N)` and
  `P_-(N) = 1 - i γ(N)` for unit `N`: self-adjointness, `P_+-^2 = 2 P_+-`,
  `P_+ + P_- = 2 • 1`, `P_+ P_- = P_- P_+ = 0`, and `trace(P_+-) = 2` (so `(1/2) P_+-` are
  complementary rank-1 orthogonal projections).
- Part 3 proves the exact Lopatinskii-Shapiro ellipticity condition at every smooth boundary
  point: for unit `N` and nonzero tangent `T ⟂ N`, `ker P_+(N) ∩ ker (γ(T) + i ‖T‖ γ(N)) = {0}`
  and `ker P_-(N) ∩ ker (γ(T) + i ‖T‖ γ(N)) = {0}`.
- Part 4 proves the orthogonal-corner compatibility obstruction (`Sigma_1 ⟂ Sigma_2`):
  for orthogonal unit normals `N1 ⟂ N2`, `i γ(N1)` and `i γ(N2)` anticommute, and for ANY
  choice of signs `s1, s2 ∈ {1, -1}`, `P_{s1}(N1) ψ = 0 ∧ P_{s2}(N2) ψ = 0 → ψ = 0`.
- Part 5 proves the 1D Green's identity and boundary symmetry for `D = γ(e3) ∂_x` on `[0, L]`,
  together with uniqueness for `D ψ = 0` with `P_+(e3) ψ(L) = 0` and `P_+(-e3) ψ(0) = 0`.

What is NOT stated:
- Existence, uniqueness, and Sobolev/elliptic regularity theory for the 3D Dirac BVP on a
  general curved compact spin manifold with codimension-2 corners (the open/reference question
  in the MO thread).

Credit: @yhay81
-/

theorem main :
    let γ : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun v =>
      Matrix.of ![![-Complex.I * (v 2 : ℂ), -(v 1 : ℂ) - Complex.I * (v 0 : ℂ)],
                  ![(v 1 : ℂ) - Complex.I * (v 0 : ℂ), Complex.I * (v 2 : ℂ)]]
    let P (s : ℝ) (N : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
      1 + ((s : ℂ) * Complex.I) • γ N
    -- 1. 3D Clifford relations and Lichnerowicz D^2 = -Δ
    (∀ v w : Fin 3 → ℝ,
      γ v * γ w + γ w * γ v = ((-2 * ∑ k : Fin 3, v k * w k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      γ v * γ v = ((-(∑ k : Fin 3, (v k) ^ 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      star (γ v) = -γ v) ∧
    (∀ (ψ : (Fin 3 → ℝ) → Fin 2 → ℂ) (x : Fin 3 → ℝ),
      (∀ i : Fin 2, ContDiff ℝ 2 (fun y => (ψ y i).re) ∧ ContDiff ℝ 2 (fun y => (ψ y i).im)) →
      let pd (m : Fin 3) (f : (Fin 3 → ℝ) → Fin 2 → ℂ) (y : Fin 3 → ℝ) : Fin 2 → ℂ :=
        fun i => deriv (fun t : ℝ => f (Function.update y m t) i) (y m)
      let D (f : (Fin 3 → ℝ) → Fin 2 → ℂ) (y : Fin 3 → ℝ) : Fin 2 → ℂ :=
        ∑ k : Fin 3, (γ (Pi.single k 1)).mulVec (pd k f y)
      D (D ψ) x = -(∑ k : Fin 3, pd k (pd k ψ) x)) ∧
    -- 2. Chirality operators P_+- = 1 +- i γ(N) are twice complementary rank-1 orthogonal projections
    (∀ N : Fin 3 → ℝ, ∑ k : Fin 3, (N k) ^ 2 = 1 →
      let Pp := P 1 N
      let Pm := P (-1) N
      star Pp = Pp ∧ star Pm = Pm ∧
      Pp * Pp = (2 : ℂ) • Pp ∧ Pm * Pm = (2 : ℂ) • Pm ∧
      Pp + Pm = (2 : ℂ) • 1 ∧ Pp * Pm = 0 ∧ Pm * Pp = 0 ∧
      Pp.trace = 2 ∧ Pm.trace = 2) ∧
    -- 3. Lopatinskii-Shapiro ellipticity for P_+ and P_-
    (∀ (N T : Fin 3 → ℝ) (s : ℝ),
      (s = 1 ∨ s = -1) →
      ∑ k : Fin 3, (N k) ^ 2 = 1 →
      ∑ k : Fin 3, N k * T k = 0 →
      T ≠ 0 →
      ∀ ψ : Fin 2 → ℂ,
        (P s N).mulVec ψ = 0 →
        (γ T + ((Complex.I * (Real.sqrt (∑ k : Fin 3, (T k) ^ 2) : ℂ)) • γ N)).mulVec ψ = 0 →
        ψ = 0) ∧
    -- 4. Orthogonal corner anticommutation and forced vanishing
    (∀ (N1 N2 : Fin 3 → ℝ),
      ∑ k : Fin 3, (N1 k) ^ 2 = 1 →
      ∑ k : Fin 3, (N2 k) ^ 2 = 1 →
      ∑ k : Fin 3, N1 k * N2 k = 0 →
      (Complex.I • γ N1) * (Complex.I • γ N2) + (Complex.I • γ N2) * (Complex.I • γ N1) = 0 ∧
      ∀ (s1 s2 : ℝ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
        ∀ ψ : Fin 2 → ℂ, (P s1 N1).mulVec ψ = 0 → (P s2 N2).mulVec ψ = 0 → ψ = 0) ∧
    -- 5. 1D Dirac Green's identity and uniqueness on [0, L]
    (∀ (L : ℝ), 0 < L →
      let e3 : Fin 3 → ℝ := ![0, 0, 1]
      let hpair (u v : Fin 2 → ℂ) : ℂ := ∑ i : Fin 2, star (u i) * v i
      (∀ (ψ φ : ℝ → Fin 2 → ℂ),
        (∀ i : Fin 2, ContDiff ℝ 1 (fun t => (ψ t i).re) ∧ ContDiff ℝ 1 (fun t => (ψ t i).im)) →
        (∀ i : Fin 2, ContDiff ℝ 1 (fun t => (φ t i).re) ∧ ContDiff ℝ 1 (fun t => (φ t i).im)) →
        let dψ (t : ℝ) : Fin 2 → ℂ := fun i => deriv (fun s => ψ s i) t
        let dφ (t : ℝ) : Fin 2 → ℂ := fun i => deriv (fun s => φ s i) t
        (∫ t in (0 : ℝ)..L, (hpair ((γ e3).mulVec (dψ t)) (φ t) - hpair (ψ t) ((γ e3).mulVec (dφ t)))) =
          hpair ((γ e3).mulVec (ψ L)) (φ L) - hpair ((γ e3).mulVec (ψ 0)) (φ 0)) ∧
      (∀ (ψ : ℝ → Fin 2 → ℂ),
        (∀ i : Fin 2, ContDiff ℝ 1 (fun t => (ψ t i).re) ∧ ContDiff ℝ 1 (fun t => (ψ t i).im)) →
        (∀ t ∈ Set.Icc 0 L, deriv (fun s => ψ s 0) t = 0 ∧ deriv (fun s => ψ s 1) t = 0) →
        (P 1 e3).mulVec (ψ L) = 0 →
        (P 1 (-e3)).mulVec (ψ 0) = 0 →
        ∀ t ∈ Set.Icc 0 L, ψ t = 0)) := by
  sorry

end OMA.S_mo_307410
