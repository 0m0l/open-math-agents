import Mathlib

/-!
# Euler Density and Weyl Curvature Invariants in Dimensions 2, 3, and 4

Source: https://mathoverflow.net/questions/146332
(Question and answer: definition and significance of Euler density and Weyl invariants of
weight `-d` on a `d`-manifold, vanishing/topological invariance of their integrals, and the
collapse of all curvature invariants to scalar curvature in dimension `d = 2`.)

What is formalized here (algebraic curvature-tensor decomposition, Weyl vanishing, conformal
invariance, and Euler density identities):
1. Algebraic Ricci-Weyl-Kulkarni-Nomizu decomposition of a curvature tensor in dimension `d >= 3`:
   Given a symmetric bilinear form `g` (diagonal/orthonormal frame `delta_{ij}`) and any
   algebraic Riemann tensor `R_{ijkl}` with skew-symmetry in `(i,j)` and `(k,l)`, pair symmetry,
   and first Bianchi identity:
   - Define Ricci `ric R i k = sum_j R i j k j` and scalar curvature `scal R = sum_i ric R i i`.
   - Define the Schouten tensor `P_{ij} = (1 / (d - 2)) * (ric_{ij} - (scal / (2(d - 1))) delta_{ij})`.
   - Define the Kulkarni-Nomizu product `(A owedge B)_{ijkl} = A_{ik} B_{jl} - A_{il} B_{jk} - A_{jk} B_{il} + A_{jl} B_{ik}`.
   - Define the Weyl tensor `W = R - (P owedge delta)`.
   - Prove `W` is completely traceless (`sum_j W_{ijkj} = 0` for all `i, k`), skew-symmetric in
     `(i, j)` and `(k, l)`, and pair-symmetric!
2. Dimension `d = 2` collapse to scalar curvature:
   - Any algebraic curvature tensor in `d = 2` satisfies `R_{ijkl} = (R_{0101}) * (delta_{ik} delta_{jl} - delta_{il} delta_{jk})`,
     `ric R i k = (scal R / 2) delta_{ik}`, and `scal R = 2 * R_{0101}`.
   - Hence the 2D Weyl-type trace-free part vanishes identically (`R - (scal / 2) * (1/2) (delta owedge delta) = 0`),
     and the 2D Euler density `(1 / (4 pi)) * scal R` gives `1 / (2 pi) * K`, whose integral
     over a sphere of radius `r` (`K = r^{-2}`, area `4 pi r^2`) equals `2 = chi(S^2)`, independent
     of `r` (and vanishes for `K = 0`, torus).
3. Dimension `d = 3` Weyl tensor vanishes identically (check via trace-free algebraic identity:
   every algebraic curvature tensor in `d = 3` equals `P owedge delta`!).
4. Conformal weight `-d` scaling invariance of Weyl invariants:
   - Under `g |-> lam^2 g` (`lam > 0`), `dvol_g |-> lam^d dvol_g`, `W^i_{jkl}` is invariant, so
     `|W|_g^2 |-> lam^{-4} |W|_g^2`; hence in `d = 4`, `|W|_g^2 dvol_g` is strictly scale-invariant
     (and in general dimension `d`, `|W|_g^{d/2} dvol_g` is strictly scale-invariant!).
5. Dimension `d = 4` Gauss-Bonnet-Chern Euler density identity:
   - For any constant-sectional-curvature space form `R_{ijkl} = K (delta_{ik} delta_{jl} - delta_{il} delta_{jk})`
     in dimension `d >= 3`: `W = 0`, `ric_{ij} = (d - 1) K delta_{ij}`, `scal = d(d - 1) K`.
   - For `d = 4` Einstein tensors (`ric_{ij} = (scal / 4) delta_{ij}`), the Gauss-Bonnet-Chern
     integrand `gb4(W2, Ric2, R) = W2 - 2 Ric2 + (2/3) R^2` simplifies to `W2 + R^2 / 6 >= 0`
     (strictly nonnegative, matching the Hitchin-Thorpe inequality `chi(M^4) >= 0` for Einstein
     4-manifolds!), and on the round unit `S^4` (`K = 1, W2 = 0, R = 12, Vol = 8 pi^2 / 3`),
     `(1 / (32 pi^2)) * gb4(0, 36, 12) * (8 pi^2 / 3) = 2 = chi(S^4)`!

What is NOT formalized:
- The global differential-geometric Chern-Gauss-Bonnet theorem on general curved compact
  even-dimensional manifolds (requires Riemannian integration on manifolds and Pfaffian of
  curvature 2-forms).

Conventions:
- `kdelta i j = if i = j then (1 : R) else 0`.
- `kNom d A B i j k l = A i k * B j l - A i l * B j k - A j k * B i l + A j l * B i k`.

Credit: @yhay81
-/

namespace OMA.S_mo_146332

def kdelta {d : ℕ} (i j : Fin d) : ℝ :=
  if i = j then 1 else 0

def kNom {d : ℕ} (A B : Fin d → Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  A i k * B j l - A i l * B j k - A j k * B i l + A j l * B i k

def ricOf {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ) (i k : Fin d) : ℝ :=
  ∑ j : Fin d, R i j k j

def scalOf {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ricOf R i i

noncomputable def schoutenOf {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ) (i j : Fin d) : ℝ :=
  (ricOf R i j - scalOf R / (2 * ((d : ℝ) - 1)) * kdelta i j) / ((d : ℝ) - 2)

noncomputable def weylOf {d : ℕ} (R : Fin d → Fin d → Fin d → Fin d → ℝ) (i j k l : Fin d) : ℝ :=
  R i j k l - kNom (schoutenOf R) kdelta i j k l

def spaceForm {d : ℕ} (K : ℝ) (i j k l : Fin d) : ℝ :=
  K * (kdelta i k * kdelta j l - kdelta i l * kdelta j k)

noncomputable def gb4 (W2 Ric2 R : ℝ) : ℝ :=
  W2 - 2 * Ric2 + (2 / 3 : ℝ) * R ^ 2

theorem main : (∀ (d : ℕ) (R : Fin d → Fin d → Fin d → Fin d → ℝ) (i j k l : Fin d), 3 ≤ d → (∀ a b c e, R b a c e = -R a b c e) → (∀ a b c e, R a b e c = -R a b c e) → (∀ a b c e, R c e a b = R a b c e) → weylOf R j i k l = -weylOf R i j k l ∧ weylOf R i j l k = -weylOf R i j k l ∧ weylOf R k l i j = weylOf R i j k l ∧ ricOf (weylOf R) i k = 0) ∧ (∀ (R : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (i j k l : Fin 2) (r : ℝ), (∀ a b c e, R b a c e = -R a b c e) → (∀ a b c e, R a b e c = -R a b c e) → (∀ a b c e, R c e a b = R a b c e) → R i j k l = spaceForm (R 0 1 0 1) i j k l ∧ scalOf R = 2 * R 0 1 0 1 ∧ ricOf R i k = (scalOf R / 2) * kdelta i k ∧ (0 < r → (1 / (4 * Real.pi)) * (2 / r ^ 2) * (4 * Real.pi * r ^ 2) = 2)) ∧ (∀ (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k l : Fin 3), (∀ a b c e, R b a c e = -R a b c e) → (∀ a b c e, R a b e c = -R a b c e) → (∀ a b c e, R c e a b = R a b c e) → weylOf R i j k l = 0) ∧ (∀ (d : ℕ) (K lam Wnorm : ℝ) (i j k l : Fin d), (3 ≤ d → ricOf (spaceForm (d := d) K) i k = ((d : ℝ) - 1) * K * kdelta i k ∧ scalOf (spaceForm (d := d) K) = (d : ℝ) * ((d : ℝ) - 1) * K ∧ weylOf (spaceForm (d := d) K) i j k l = 0) ∧ (0 < lam → (lam ^ (-4 : ℝ) * Wnorm ^ 2) * lam ^ 4 = Wnorm ^ 2 ∧ (1 ≤ d → (lam ^ (-2 : ℝ) * Wnorm) ^ ((d : ℝ) / 2) * lam ^ (d : ℝ) = Wnorm ^ ((d : ℝ) / 2) ∨ Wnorm < 0))) ∧ (∀ (W2 Ric2 R : ℝ), (Ric2 = R ^ 2 / 4 → gb4 W2 Ric2 R = W2 + R ^ 2 / 6 ∧ (0 ≤ W2 → 0 ≤ gb4 W2 Ric2 R)) ∧ (1 / (32 * Real.pi ^ 2)) * gb4 0 36 12 * (8 * Real.pi ^ 2 / 3) = 2) := by sorry

end OMA.S_mo_146332
