import Mathlib

/-!
# Heisenberg group one-parameter subgroups, flat affine connection, and non-existence of invariant metrics with them as geodesics

Source: https://mathoverflow.net/q/390384 (question body and comments [1] and [0] on the Heisenberg group).

The question considers the 3-dimensional real Heisenberg group `H`, embedded in `ℝ³` as
`(a, b, c) ↦ [[1, a, c], [0, 1, b], [0, 0, 1]]`, and remarks that its one-parameter
subgroups are quadric curves. Comments [1] and [0] state three facts:
1. There is no bi-invariant Riemannian metric on `H`.
2. No left-invariant Riemannian metric on `H` has all one-parameter subgroups as geodesics.
3. The torsion-free affine connection `∇` on `H` whose geodesics are the left (and right)
   translates of the one-parameter subgroups is flat and complete, and is the Levi-Civita
   connection of a 6-parameter family of flat Riemannian metrics (parametrized by positive-
   definite symmetric `3 × 3` matrices `G`), none of which is left-invariant or right-invariant.

We formalize all of these facts explicitly in global coordinates `(a, b, c) ∈ Fin 3 → ℝ`:
- Group structure `heisMul` with injective matrix representation `Φ` into `Matrix (Fin 3) (Fin 3) ℝ`.
- One-parameter subgroups `γ(u, v, w)(t) = (t u, t v, t w + t² u v / 2)` coincide with the matrix
  exponential `NormedSpace.exp (t • X)` of the strictly upper-triangular Lie algebra element `X`,
  satisfy `γ(s + t) = heisMul (γ s) (γ t)`, and have degree `≤ 2` polynomial coordinates.
- No positive-definite symmetric `G` is `Ad_p`-invariant for all `p ∈ H`, and no positive-definite
  symmetric `G` makes `ad_X` skew-symmetric (`heisBracket X Y ⬝ᵥ G.mulVec X = 0` fails).
- Every left-invariant Riemannian metric `g_L(G, p) = (JL(p⁻¹))ᵀ * G * JL(p⁻¹)` (with `G`
  symmetric positive-definite) satisfies left-invariance `(JL p)ᵀ * g_L(G, p · q) * JL p = g_L(G, q)`,
  yet fails the geodesic equation at `t = 0` for at least one one-parameter subgroup `γ(u, v, w)`.
- The unique Christoffel symbols `Γ 2 0 1 = Γ 2 1 0 = -1/2` (all others `0`) are torsion-free,
  have identically zero Riemann curvature tensor (constant symbols with vanishing `Γ * Γ` contraction),
  have precisely the left and right translates of one-parameter subgroups as their complete
  geodesics, and coincide with the Levi-Civita Christoffel symbols of the pullback metric
  `g_flat(G, p) = (JΨ p)ᵀ * G * JΨ p` via the global diffeomorphism `Ψ(a, b, c) = (a, b, c - ab/2)`,
  which sends all left and right translates of one-parameter subgroups to straight lines.
- For every symmetric positive-definite `G`, `g_flat(G)` is symmetric positive-definite everywhere
  and is neither left-invariant nor right-invariant.

What is not stated: the general classification of g-algebraic manifolds, Tannery's pear,
ellipsoids, compact rank-one symmetric spaces, or the hyperboloid geodesic claim from comment [3].

Credit: @yhay81
-/

namespace OMA.S_mo_390384

open scoped Matrix

theorem main :
    let heisMul : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun p q => ![p 0 + q 0, p 1 + q 1, p 2 + q 2 + p 0 * q 1]
    let heisInv : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun p => ![-p 0, -p 1, -p 2 + p 0 * p 1]
    let heisMat : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun p => Matrix.of ![![1, p 0, p 2], ![0, 1, p 1], ![0, 0, 1]]
    let heisLie : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun v => Matrix.of ![![0, v 0, v 2], ![0, 0, v 1], ![0, 0, 0]]
    let heisBracket : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun u v => ![0, 0, u 0 * v 1 - u 1 * v 0]
    let oneParam : (Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) :=
      fun v t => ![t * v 0, t * v 1, t * v 2 + t ^ 2 * v 0 * v 1 / 2]
    let AdMat : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun p => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-p 1, p 0, 1]]
    let JL : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun p => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, p 0, 1]]
    let JR : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun p => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![p 1, 0, 1]]
    let psi : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun p => ![p 0, p 1, p 2 - p 0 * p 1 / 2]
    let psiInv : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun q => ![q 0, q 1, q 2 + q 0 * q 1 / 2]
    let Jpsi : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun p => Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-p 1 / 2, -p 0 / 2, 1]]
    let Gamma : Fin 3 → Fin 3 → Fin 3 → ℝ :=
      fun k i j => if k = 2 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then -(1 / 2 : ℝ) else 0
    let metricLeft : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun G p => (JL (heisInv p))ᵀ * G * JL (heisInv p)
    let metricFlat : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun G p => (Jpsi p)ᵀ * G * Jpsi p
    let pderiv : ((Fin 3 → ℝ) → ℝ) → Fin 3 → (Fin 3 → ℝ) → ℝ :=
      fun f i p => deriv (fun s : ℝ => f (Function.update p i s)) (p i)
    -- 1. Matrix representation is an injective homomorphism.
    (Function.Injective heisMat ∧
      heisMat 0 = 1 ∧
      (∀ p q, heisMat (heisMul p q) = heisMat p * heisMat q) ∧
      (∀ p, heisMat (heisInv p) * heisMat p = 1 ∧ heisMat p * heisMat (heisInv p) = 1)) ∧
    -- 2. One-parameter subgroups match matrix exponential and are homomorphisms.
    (∀ v s t, oneParam v (s + t) = heisMul (oneParam v s) (oneParam v t)) ∧
    (∀ v t, NormedSpace.exp (t • heisLie v) = heisMat (oneParam v t)) ∧
    -- 3. No bi-invariant Riemannian metric on H (group-level and Lie-algebra-level).
    (∀ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef →
      (∃ p, (AdMat p)ᵀ * G * AdMat p ≠ G) ∧
      (∃ X Y : Fin 3 → ℝ, heisBracket X Y ⬝ᵥ G.mulVec X ≠ 0)) ∧
    -- 4. Every left-invariant metric fails to make all 1-parameter subgroups geodesics at t = 0.
    (∀ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef →
      (∀ p, (metricLeft G p).PosDef) ∧
      (∀ p q, (JL p)ᵀ * metricLeft G (heisMul p q) * JL p = metricLeft G q) ∧
      (∃ v : Fin 3 → ℝ, ∃ k : Fin 3,
        ∑ l : Fin 3, metricLeft G 0 k l * deriv (deriv (fun t => oneParam v t l)) 0 +
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
            (pderiv (fun p => metricLeft G p j k) i 0 +
             pderiv (fun p => metricLeft G p i k) j 0 -
             pderiv (fun p => metricLeft G p i j) k 0) *
            deriv (fun t => oneParam v t i) 0 *
            deriv (fun t => oneParam v t j) 0 ≠ 0)) ∧
    -- 5. Torsion-free, flat affine connection Γ whose geodesics are left and right translates of one-parameter subgroups.
    (∀ k i j, Gamma k i j = Gamma k j i) ∧
    (∀ i j k l, ∑ m : Fin 3, (Gamma k i m * Gamma m j l - Gamma k j m * Gamma m i l) = 0) ∧
    (∀ p v : Fin 3 → ℝ, ∀ t : ℝ, ∀ k : Fin 3,
      let γL := fun s => heisMul p (oneParam v s)
      let γR := fun s => heisMul (oneParam v s) p
      (deriv (deriv (fun s => γL s k)) t +
        ∑ i : Fin 3, ∑ j : Fin 3,
          Gamma k i j * deriv (fun s => γL s i) t * deriv (fun s => γL s j) t = 0) ∧
      (deriv (deriv (fun s => γR s k)) t +
        ∑ i : Fin 3, ∑ j : Fin 3,
          Gamma k i j * deriv (fun s => γR s i) t * deriv (fun s => γR s j) t = 0)) ∧
    -- 6. Global exponential chart psi linearizes all left and right translates of one-parameter subgroups.
    ((∀ p, psiInv (psi p) = p) ∧ (∀ q, psi (psiInv q) = q)) ∧
    (∀ p v : Fin 3 → ℝ,
      (∃ w : Fin 3 → ℝ, ∀ t : ℝ, psi (heisMul p (oneParam v t)) = psi p + t • w) ∧
      (∃ w : Fin 3 → ℝ, ∀ t : ℝ, psi (heisMul (oneParam v t) p) = psi p + t • w)) ∧
    -- 7. Every G.PosDef gives a flat metric metricFlat G with Levi-Civita symbols Γ, neither left- nor right-invariant.
    (∀ G : Matrix (Fin 3) (Fin 3) ℝ, G.PosDef →
      (∀ p, (metricFlat G p).PosDef) ∧
      (∀ p i j k,
        (1 / 2 : ℝ) *
          (pderiv (fun q => metricFlat G q j k) i p +
           pderiv (fun q => metricFlat G q i k) j p -
           pderiv (fun q => metricFlat G q i j) k p) =
        ∑ l : Fin 3, metricFlat G p k l * Gamma l i j) ∧
      (∃ p q, (JL p)ᵀ * metricFlat G (heisMul p q) * JL p ≠ metricFlat G q) ∧
      (∃ p q, (JR p)ᵀ * metricFlat G (heisMul q p) * JR p ≠ metricFlat G q)) := by
  sorry

end OMA.S_mo_390384
