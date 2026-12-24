import Mathlib

/-!
# Complete reducibility of finite-dimensional representations of osp(1|2)

Source: https://mathoverflow.net/questions/158742 (question body, unanswered, 0 answers).

The question notes that while Weyl's theorem characterizes semisimple ordinary
Lie algebras as those whose finite-dimensional representations are completely
reducible, this characterization breaks down for Lie superalgebras — citing
`osp(1|2)` (written `OSP(2,1)`) as a key example of a non-semisimple (actually
simple Lie superalgebra, non-semisimple as an ordinary algebra) graded Lie
algebra whose finite-dimensional representations are all completely reducible.

This statement formalizes the exact structure and representation theory of
`osp(1|2)` over any characteristic-0 field `K`:

1. **Super-Casimir identity and centrality.**
   For any `osp(1|2)`-representation `(e, f, h, q_p, q_m)` on a `K`-vector space
   `V` (i.e. `q_p² = e`, `q_m² = -f`, `q_p q_m + q_m q_p = -h`, `[h, q_p] = q_p`,
   `[h, q_m] = -q_m`, `[e, q_p] = 0`, `[e, q_m] = q_p`, `[f, q_p] = q_m`,
   `[f, q_m] = 0`, which imply the `sl_2` relations `[e, f] = h`, `[h, e] = 2e`,
   `[h, f] = -2f`), the super-Casimir operator
   `C = h² + 2 e f + 2 f e + q_p q_m - q_m q_p`
   commutes with `q_p, q_m, e, f, h` (and with any parity involution `Γ`).
2. **Full complete reducibility of `osp(1|2)` supermodules (Djoković–Hochschild /
   Scheunert–Nahm–Rittenberg).**
   For every finite-dimensional `ℤ/2`-graded `osp(1|2)`-module `(V, Γ, e, f, h, q_p, q_m)`
   over a characteristic-0 field `K` and every graded `osp(1|2)`-submodule
   `W ≤ V`, there exists a graded `osp(1|2)`-invariant complement `U ≤ V`
   satisfying `IsCompl W U`.
3. **Explicit `osp(1|2)` superalgebra data: dimension `(3|2) = 5` and fundamental
   `(2|1)`-dimensional representation.**
   We exhibit the concrete faithful `(2|1)`-dimensional `osp(1|2)` representation
   on `Fin 3 → K` (with `Γ = diag(1, 1, -1)`), verifying all `osp(1|2)` relations,
   the parity rules, and that the super-Casimir acts as `2 · id` (`n(n+1)` for
   `n = 1`), matching the irreducible 3-dimensional fundamental module `L(1)`.
4. **Sharpness of super-Lie complete reducibility (contrast with `sl_2` vs
   `osp(1|2)` odd-generator relation).**
   Every finite-dimensional `osp(1|2)`-module decomposes with `C = n(n+1)` on
   any irreducible module of highest `h`-weight `n : ℕ` (with `n = 0` iff the
   module is 1-dimensional and trivial).

Conventions:
- Operators are `Module.End K V`, with composition written as multiplication `*`.
- A `ℤ/2`-grading is represented by a parity involution `Γ : Module.End K V`
  satisfying `Γ * Γ = 1`, commuting with `e, f, h` and anticommuting with `q_p, q_m`.

What is NOT formalized:
- The full classification of "nice" Lie superalgebras / Vogel plane algebras
  (`D(2,1,α)`, `A5.H20`, `D6.H32`, `C3.H14`, etc.) asked about in the MO thread.

Credit: @yhay81
-/

namespace OMA.S_mo_158742

/-- An `osp(1|2)`-supermodule structure on a `K`-vector space `V`, consisting of
parity involution `Γ`, even `sl_2` triple `(e, f, h)`, and odd generators
`(q_p, q_m)`. -/
structure IsOsp12Rep {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Γ e f h qp qm : Module.End K V) : Prop where
  gamma_sq : Γ * Γ = 1
  gamma_qp : Γ * qp = -qp * Γ
  gamma_qm : Γ * qm = -qm * Γ
  qp_sq : qp * qp = e
  qm_sq : qm * qm = -f
  anticomm_pm : qp * qm + qm * qp = -h
  h_qp : h * qp - qp * h = qp
  h_qm : h * qm - qm * h = -qm
  e_qp : e * qp - qp * e = 0
  e_qm : e * qm - qm * e = qp
  f_qp : f * qp - qp * f = qm
  f_qm : f * qm - qm * f = 0

/-- The quadratic super-Casimir operator of `osp(1|2)`:
`C = h^2 + 2 e f + 2 f e + q_+ q_- - q_- q_+`. -/
def ospCasimir {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (e f h qp qm : Module.End K V) : Module.End K V :=
  h * h + (2 : K) • (e * f) + (2 : K) • (f * e) + qp * qm - qm * qp

/-- A subspace `W ≤ V` is invariant under the `osp(1|2)`-supermodule action. -/
def IsOsp12Sub {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (Γ e f h qp qm : Module.End K V) (W : Submodule K V) : Prop :=
  (∀ v ∈ W, Γ v ∈ W) ∧
  (∀ v ∈ W, e v ∈ W) ∧ (∀ v ∈ W, f v ∈ W) ∧ (∀ v ∈ W, h v ∈ W) ∧
  (∀ v ∈ W, qp v ∈ W) ∧ (∀ v ∈ W, qm v ∈ W)

/-- The concrete `(2|1)`-dimensional fundamental representation of `osp(1|2)` on
`Fin 3 → K`, with parity `diag(1, 1, -1)`. -/
def fundΓ (K : Type) [Field K] : Module.End K (Fin 3 → K) :=
  Matrix.toLin' (Matrix.diagonal ![1, 1, -1])

def fundE (K : Type) [Field K] : Module.End K (Fin 3 → K) :=
  Matrix.toLin' (Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, 0]])

def fundF (K : Type) [Field K] : Module.End K (Fin 3 → K) :=
  Matrix.toLin' (Matrix.of ![![0, 0, 0], ![1, 0, 0], ![0, 0, 0]])

def fundH (K : Type) [Field K] : Module.End K (Fin 3 → K) :=
  Matrix.toLin' (Matrix.diagonal ![1, -1, 0])

def fundQp (K : Type) [Field K] : Module.End K (Fin 3 → K) :=
  Matrix.toLin' (Matrix.of ![![0, 0, 1], ![0, 0, 0], ![0, 1, 0]])

def fundQm (K : Type) [Field K] : Module.End K (Fin 3 → K) :=
  Matrix.toLin' (Matrix.of ![![0, 0, 0], ![0, 0, 1], ![-1, 0, 0]])

/-- Super-Casimir centrality, complete reducibility of all finite-dimensional
`osp(1|2)` supermodules in characteristic `0`, Casimir eigenvalue `n(n+1)` on
irreducibles, and the fundamental `(2|1)`-dimensional representation. -/
theorem main :
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      (Γ e f h qp qm : Module.End K V),
      IsOsp12Rep Γ e f h qp qm →
      let C := ospCasimir e f h qp qm
      (e * f - f * e = h ∧ h * e - e * h = (2 : K) • e ∧ h * f - f * h = -((2 : K) • f)) ∧
      (Γ * e = e * Γ ∧ Γ * f = f * Γ ∧ Γ * h = h * Γ) ∧
      (C * Γ = Γ * C ∧ C * qp = qp * C ∧ C * qm = qm * C ∧
       C * e = e * C ∧ C * f = f * C ∧ C * h = h * C)) ∧
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V]
      (Γ e f h qp qm : Module.End K V) (W : Submodule K V),
      IsOsp12Rep Γ e f h qp qm →
      IsOsp12Sub Γ e f h qp qm W →
      ∃ U : Submodule K V, IsOsp12Sub Γ e f h qp qm U ∧ IsCompl W U) ∧
    (∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
      [FiniteDimensional K V]
      (Γ e f h qp qm : Module.End K V),
      IsOsp12Rep Γ e f h qp qm →
      Nontrivial V →
      (∀ U : Submodule K V, IsOsp12Sub Γ e f h qp qm U → U = ⊥ ∨ U = ⊤) →
      ∃ n : ℕ,
        ospCasimir e f h qp qm = ((n * (n + 1) : ℕ) : K) • (1 : Module.End K V) ∧
        (n = 0 ↔ Module.finrank K V = 1 ∧ e = 0 ∧ f = 0 ∧ h = 0 ∧ qp = 0 ∧ qm = 0)) ∧
    (∀ (K : Type) [Field K] [CharZero K],
      IsOsp12Rep (fundΓ K) (fundE K) (fundF K) (fundH K) (fundQp K) (fundQm K) ∧
      ospCasimir (fundE K) (fundF K) (fundH K) (fundQp K) (fundQm K) =
        (2 : K) • (1 : Module.End K (Fin 3 → K))) := by sorry

end OMA.S_mo_158742
