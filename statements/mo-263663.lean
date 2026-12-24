import Mathlib

/-!
# Symplectic Dehn Twist on the Cotangent Bundle of a Sphere

Source: https://mathoverflow.net/q/263663
(Question body: symplectic Dehn twist on `T*S^n`, defined via the normalized
cogeodesic flow and a radial twist profile `g(|p|)` with `g(0) = pi` and
`g(r) = 0` for large `r`.)

What is formalized here (exact geometry, symplectic invariance, exactness, and
homological reflection model of Seidel's Dehn twist on `T*S^n subset R^{n+1} x R^{n+1}`):
1. Normalized cogeodesic flow `geoFlow n t (q, p)` for `p != 0`: preserves the
   cotangent bundle equations `|q|^2 = 1`, `q . p = 0`, `|p|`, satisfies the
   one-parameter group law `geoFlow 0 = id` and `geoFlow s (geoFlow t z) = geoFlow (s + t) z`,
   obeys Hamilton's geodesic equations `dq/dt = p / |p|`, `dp/dt = -|p| q`,
   equals the antipodal map `(-q, -p)` at `t = pi`, and equals `id` at `t = 2 pi`.
2. Exact Liouville 1-form transformation: for any `C^1` curve `(q(s), p(s))` in
   `T*S^n` with `p(s) != 0` and any `C^1` angle function `theta(s)`, the transformed
   curve `(qt(s), pt(s)) = geoFlow n (theta(s)) (q(s), p(s))` satisfies
   `pt(s) . qt'(s) = p(s) . q'(s) + |p(s)| * theta'(s)`.
   Consequently, constant-time cogeodesic flow strictly preserves the Liouville
   1-form `lambda = p . dq`, and for any `C^1` radial twist profile `g`, the
   Dehn twist satisfies `tau^* lambda - lambda = d(F o |p|)` with exact primitive
   `F(r) = integral_0^r u * g'(u) du`, so `tau` is an exact symplectomorphism.
3. Generalized Dehn twist `dehnTwist n g (q, p)` (extended to `p = 0` by `(-q, 0)`):
   preserves `T*S^n`, restricts to the antipodal map on the zero section `S^n`,
   equals the identity for `|p| >= R` when `g(r) = 0` on `[R, infty)`, is an
   explicit bijection with inverse `dehnTwist n (-g)`, agrees with the smooth
   antipodal involution `(-q, -p)` near `p = 0` whenever `g(r) = pi` on `[0, delta]`,
   and its square satisfies `tau^2(q, p) = geoFlow n (2 g(|p|)) (q, p)` (and `id` on `S^n`).
4. Antipodal map orientation parity: `det(-I_{n+1}) = (-1)^{n+1}`, so the antipodal
   map on `S^n` is orientation-preserving for odd `n` and orientation-reversing for even `n`.
5. `A_1` Picard-Lefschetz reflection `plRefl n alpha v = v - 2 (v . alpha) alpha` for
   unit vectors `alpha in R^{n+1}`: involution, isometry, sends `alpha |-> -alpha`,
   fixes `alpha^perp`, and has matrix determinant `-1`.

What is NOT formalized:
- Global symplectic mapping class group computations (infinite order of `tau` in
  `pi_0(Symp_c(T*S^n))` via Floer cohomology or generating functions for `n >= 2`).

Conventions:
- `dot n u v = sum_{j : Fin (n + 1)} u j * v j`, `normSq n u = dot n u u`, `vecNorm n u = sqrt (normSq n u)`.
- `inTSphere n q p` means `normSq n q = 1 /\ dot n q p = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_263663

open MeasureTheory

noncomputable def dot (n : ℕ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), u j * v j

noncomputable def normSq (n : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  dot n u u

noncomputable def vecNorm (n : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (normSq n u)

def inTSphere (n : ℕ) (q p : Fin (n + 1) → ℝ) : Prop :=
  normSq n q = 1 ∧ dot n q p = 0

noncomputable def geoQ (n : ℕ) (t : ℝ) (q p : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j => Real.cos t * q j + Real.sin t * (p j / vecNorm n p)

noncomputable def geoP (n : ℕ) (t : ℝ) (q p : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j => -vecNorm n p * Real.sin t * q j + Real.cos t * p j

noncomputable def dehnTwist (n : ℕ) (g : ℝ → ℝ) (q p : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  if p = 0 then (-q, 0) else (geoQ n (g (vecNorm n p)) q p, geoP n (g (vecNorm n p)) q p)

noncomputable def twistPrim (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, u * deriv g u

noncomputable def plRefl (n : ℕ) (α v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun j => v j - 2 * dot n v α * α j

noncomputable def plReflMat (n : ℕ) (α : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - (2 : ℝ) • Matrix.of (fun i j => α i * α j)

theorem main : (∀ (n : ℕ) (s t : ℝ) (q p : Fin (n + 1) → ℝ), inTSphere n q p → p ≠ 0 → inTSphere n (geoQ n t q p) (geoP n t q p) ∧ vecNorm n (geoP n t q p) = vecNorm n p ∧ geoQ n 0 q p = q ∧ geoP n 0 q p = p ∧ geoQ n s (geoQ n t q p) (geoP n t q p) = geoQ n (s + t) q p ∧ geoP n s (geoQ n t q p) (geoP n t q p) = geoP n (s + t) q p ∧ (∀ j : Fin (n + 1), HasDerivAt (fun u => geoQ n u q p j) (geoP n t q p j / vecNorm n (geoP n t q p)) t ∧ HasDerivAt (fun u => geoP n u q p j) (-vecNorm n (geoP n t q p) * geoQ n t q p j) t) ∧ geoQ n Real.pi q p = -q ∧ geoP n Real.pi q p = -p ∧ geoQ n (2 * Real.pi) q p = q ∧ geoP n (2 * Real.pi) q p = p) ∧ (∀ (n : ℕ) (q p : ℝ → Fin (n + 1) → ℝ) (θ : ℝ → ℝ) (s : ℝ), (∀ u, inTSphere n (q u) (p u)) → p s ≠ 0 → (∀ j, DifferentiableAt ℝ (fun u => q u j) s) → (∀ j, DifferentiableAt ℝ (fun u => p u j) s) → DifferentiableAt ℝ θ s → dot n (geoP n (θ s) (q s) (p s)) (fun j => deriv (fun u => geoQ n (θ u) (q u) (p u) j) s) = dot n (p s) (fun j => deriv (fun u => q u j) s) + vecNorm n (p s) * deriv θ s) ∧ (∀ (n : ℕ) (g : ℝ → ℝ) (q p : ℝ → Fin (n + 1) → ℝ) (s : ℝ), ContDiff ℝ 1 g → (∀ u, inTSphere n (q u) (p u)) → p s ≠ 0 → (∀ j, DifferentiableAt ℝ (fun u => q u j) s) → (∀ j, DifferentiableAt ℝ (fun u => p u j) s) → dot n (geoP n (g (vecNorm n (p s))) (q s) (p s)) (fun j => deriv (fun u => geoQ n (g (vecNorm n (p u))) (q u) (p u) j) s) - dot n (p s) (fun j => deriv (fun u => q u j) s) = deriv (fun u => twistPrim g (vecNorm n (p u))) s) ∧ (∀ (n : ℕ) (g : ℝ → ℝ) (q p : Fin (n + 1) → ℝ) (R δ : ℝ), 0 < R → g 0 = Real.pi → (∀ r, R ≤ r → g r = 0) → inTSphere n q p → inTSphere n (dehnTwist n g q p).1 (dehnTwist n g q p).2 ∧ dehnTwist n g q 0 = (-q, 0) ∧ (R ≤ vecNorm n p → dehnTwist n g q p = (q, p)) ∧ dehnTwist n (fun r => -g r) (dehnTwist n g q p).1 (dehnTwist n g q p).2 = (q, p) ∧ dehnTwist n g (dehnTwist n g q p).1 (dehnTwist n g q p).2 = (if p = 0 then (q, 0) else (geoQ n (2 * g (vecNorm n p)) q p, geoP n (2 * g (vecNorm n p)) q p)) ∧ ((∀ r, 0 ≤ r → r < δ → g r = Real.pi) → vecNorm n p < δ → dehnTwist n g q p = (-q, -p))) ∧ (∀ (n : ℕ), Matrix.det (-(1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) = (-1 : ℝ) ^ (n + 1)) ∧ (∀ (n : ℕ) (α v : Fin (n + 1) → ℝ), normSq n α = 1 → plRefl n α (plRefl n α v) = v ∧ normSq n (plRefl n α v) = normSq n v ∧ plRefl n α α = -α ∧ (dot n v α = 0 → plRefl n α v = v) ∧ Matrix.det (plReflMat n α) = -1) := by sorry

end OMA.S_mo_263663
