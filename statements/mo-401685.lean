import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# MO-401685: Representation-Theoretic Meaning of Semi-Invariant Rings of Quivers

For a finite quiver `Q = (V, E, src, dst)` and dimension vector `α : V → ℕ` over an infinite
field `k`, the base-change group `GL(α) = ∏ v, GL(α v, k)` acts on the representation space
`Rep(Q, α) = ∏ e, Mat(α (dst e) × α (src e), k)` by `(g · M)_e = g_{dst e} M_e g_{src e}⁻¹`.
A polynomial `f ∈ k[Rep(Q, α)]` is a semi-invariant of weight `σ : V → ℤ` if
`f(g · M) = (∏ v, det(g_v)^{σ v}) f(M)`.

We formalize the four fundamental representation-theoretic consequences of the semi-invariant ring
`SI(Q, α)` (King 1994, Schofield 1991, Sato–Kimura 1977):
1. **King's balance & `σ`-semistability**: Every nonzero semi-invariant of weight `σ` forces
   `∑ v, σ v * α v = 0`, and whenever `f(M) ≠ 0`, every subrepresentation `W ⊆ M` satisfies
   `0 ≤ ∑ v, σ v * finrank(W v)`.
2. **Schofield's determinantal semi-invariants**: Whenever the Euler form vanishes
   (`∑ v, α v * β v = ∑ e, α (dst e) * β (src e)`), every representation `N ∈ Rep(Q, β)`
   defines an explicit polynomial semi-invariant `c^N` of weight
   `σ_β(v) = (∑ e with dst e = v, β (src e)) - β v` such that `c^N(M) ≠ 0` if and only if
   `Hom_Q(N, M) = 0`.
3. **Sato–Kimura prehomogeneous uniqueness**: If `GL(α)` has a Zariski-dense orbit in
   `Rep(Q, α)`, then every weight space `SI(Q, α)_σ` has dimension at most `1`.
4. **Polynomial semi-invariant ring for `A₂`**: For the quiver `0 → 1` with `α = (n, n)` (`n ≥ 1`),
   `SI(A₂, (n, n))` is the polynomial ring `k[det]`: weight `(m, -m)` (i.e. `σ 0 = -m, σ 1 = m`)
   is spanned by `det^m`, all other weight spaces vanish, and `det(M) ≠ 0` characterizes
   the bijective (`σ`-semistable) representations.
-/

namespace OMA.S_mo_401685

universe u v

/-- Variable index type for the coordinate ring `k[Rep(Q, α)]`. -/
abbrev RepVar {V E : Type u} (src dst : E → V) (α : V → ℕ) : Type u :=
  Σ e : E, Fin (α (dst e)) × Fin (α (src e))

/-- Representation space `Rep(Q, α)` of matrices assigned to arrows of a quiver. -/
abbrev RepSpace {V E : Type u} (src dst : E → V) (α : V → ℕ) (k : Type v) : Type (max u v) :=
  ∀ e : E, Matrix (Fin (α (dst e))) (Fin (α (src e))) k

/-- Base-change group `GL(α) = ∏ v, GL(α v, k)`. -/
abbrev GLProd {V : Type u} (α : V → ℕ) (k : Type v) [CommRing k] : Type (max u v) :=
  ∀ v : V, Matrix.GeneralLinearGroup (Fin (α v)) k

/-- Base-change action `(g · M)_e = g_{dst e} M_e g_{src e}⁻¹` of `GL(α)` on `Rep(Q, α)`. -/
def glAction {V E : Type u} {src dst : E → V} {α : V → ℕ} {k : Type v} [CommRing k]
    (g : GLProd α k) (M : RepSpace src dst α k) : RepSpace src dst α k :=
  fun e => (g (dst e)).val * M e * (g (src e))⁻¹.val

/-- Evaluation of a polynomial `f ∈ k[Rep(Q, α)]` at a quiver representation `M`. -/
noncomputable def evalRep {V E : Type u} {src dst : E → V} {α : V → ℕ} {k : Type v}
    [CommSemiring k] (M : RepSpace src dst α k)
    (f : MvPolynomial (RepVar src dst α) k) : k :=
  MvPolynomial.eval (fun x => M x.1 x.2.1 x.2.2) f

/-- A polynomial `f ∈ k[Rep(Q, α)]` is a semi-invariant of weight `σ : V → ℤ`. -/
def IsSemiInvariant {V E : Type u} [Fintype V] (src dst : E → V) (α : V → ℕ)
    {k : Type v} [Field k] (σ : V → ℤ)
    (f : MvPolynomial (RepVar src dst α) k) : Prop :=
  ∀ (g : GLProd α k) (M : RepSpace src dst α k),
    evalRep (glAction g M) f = (∏ v : V, (Matrix.det (g v).val) ^ (σ v)) * evalRep M f

/-- A family of subspaces `W v ⊆ k^{α v}` is a subrepresentation of `M`. -/
def IsSubrep {V E : Type u} {src dst : E → V} {α : V → ℕ} {k : Type v} [Field k]
    (M : RepSpace src dst α k)
    (W : ∀ v : V, Submodule k (Fin (α v) → k)) : Prop :=
  ∀ (e : E) (x : Fin (α (src e)) → k), x ∈ W (src e) → (M e).mulVec x ∈ W (dst e)

/-- A family of matrices `φ v : α v × β v` is a quiver homomorphism `N → M`. -/
def IsQuiverHom {V E : Type u} {src dst : E → V} {α β : V → ℕ} {k : Type v} [CommSemiring k]
    (N : RepSpace src dst β k) (M : RepSpace src dst α k)
    (φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k) : Prop :=
  ∀ e : E, M e * φ (src e) = φ (dst e) * N e

/-- The determinant polynomial in the coordinate ring of the `A₂` quiver `0 → 1`
with dimension vector `(n, n)`. -/
noncomputable def detPolyA2 (n : ℕ) (k : Type v) [CommRing k] :
    MvPolynomial (RepVar (V := Fin 2) (E := Unit) (fun _ => 0) (fun _ => 1) (fun _ => n)) k :=
  Matrix.det (Matrix.of fun i j : Fin n => MvPolynomial.X (⟨(), i, j⟩ :
    RepVar (V := Fin 2) (E := Unit) (fun _ => 0) (fun _ => 1) (fun _ => n)))

/-- Main theorem for MO-401685: representation-theoretic properties encoded by the
semi-invariant ring `SI(Q, α)` of a finite quiver `Q` over an infinite field `k`. -/
theorem main :
    -- (1) Weight-space algebra & King's balance and σ-semistability criterion
    (∀ {V E : Type u} [Fintype V]
        (src dst : E → V) (α : V → ℕ) {k : Type v} [Field k] [Infinite k]
        (σ : V → ℤ) (f : MvPolynomial (RepVar src dst α) k),
        IsSemiInvariant src dst α σ f →
        ∀ (M : RepSpace src dst α k), evalRep M f ≠ 0 →
          (∑ v : V, σ v * (α v : ℤ) = 0) ∧
          (∀ W : ∀ v : V, Submodule k (Fin (α v) → k),
            IsSubrep M W → 0 ≤ ∑ v : V, σ v * (Module.finrank k (W v) : ℤ))) ∧
    -- (2) Schofield's determinantal semi-invariants detect Hom_Q(N, M) = 0
    (∀ {V E : Type u} [Fintype V] [DecidableEq V] [Fintype E]
        (src dst : E → V) (α β : V → ℕ) {k : Type v} [Field k]
        (hsq : ∑ v : V, α v * β v = ∑ e : E, α (dst e) * β (src e))
        (N : RepSpace src dst β k),
        ∃ cN : MvPolynomial (RepVar src dst α) k,
          IsSemiInvariant src dst α
            (fun v => (∑ e : E, if dst e = v then (β (src e) : ℤ) else 0) - (β v : ℤ)) cN ∧
          ∀ M : RepSpace src dst α k,
            evalRep M cN ≠ 0 ↔
              (∀ φ : ∀ v : V, Matrix (Fin (α v)) (Fin (β v)) k,
                IsQuiverHom N M φ → φ = 0)) ∧
    -- (3) Sato–Kimura uniqueness: a Zariski-dense orbit forces dim SI(Q, α)_σ ≤ 1
    (∀ {V E : Type u} [Fintype V] (src dst : E → V) (α : V → ℕ) {k : Type v} [Field k]
        (M₀ : RepSpace src dst α k),
        (∀ p : MvPolynomial (RepVar src dst α) k,
          (∀ g : GLProd α k, evalRep (glAction g M₀) p = 0) → p = 0) →
        ∀ (σ : V → ℤ) (f₁ f₂ : MvPolynomial (RepVar src dst α) k),
          IsSemiInvariant src dst α σ f₁ → IsSemiInvariant src dst α σ f₂ →
          ∃ c₁ c₂ : k, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
            MvPolynomial.C c₁ * f₁ + MvPolynomial.C c₂ * f₂ = 0) ∧
    -- (4) Concrete polynomial semi-invariant ring SI(A₂, (n, n)) = k[det]
    (∀ (n : ℕ), 0 < n → ∀ {k : Type v} [Field k] [Infinite k],
        let srcA2 : Unit → Fin 2 := fun _ => 0
        let dstA2 : Unit → Fin 2 := fun _ => 1
        let αA2 : Fin 2 → ℕ := fun _ => n
        let σDet : Fin 2 → ℤ := fun v => if v = 1 then 1 else -1
        IsSemiInvariant srcA2 dstA2 αA2 σDet (detPolyA2 n k) ∧
        (∀ M : RepSpace srcA2 dstA2 αA2 k,
          evalRep M (detPolyA2 n k) ≠ 0 ↔ IsUnit (M ())) ∧
        (∀ (σ : Fin 2 → ℤ) (f : MvPolynomial (RepVar srcA2 dstA2 αA2) k),
          IsSemiInvariant srcA2 dstA2 αA2 σ f →
          (σ 0 + σ 1 ≠ 0 ∨ σ 1 < 0 → f = 0) ∧
          (∀ m : ℕ, σ 1 = (m : ℤ) →
            ∃ c : k, f = (MvPolynomial.C c : MvPolynomial (RepVar srcA2 dstA2 αA2) k) * (detPolyA2 n k) ^ m))) := by
  sorry

end OMA.S_mo_401685
