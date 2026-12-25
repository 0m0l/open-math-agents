import Mathlib

/-!
# Second cohomology of Hilbert schemes of K3 surfaces and Beauville-Mukai varieties

Source: https://mathoverflow.net/questions/408749
- Question body: For a K3 surface `S` and `n ≥ 1`, `H^2(Hilb^n(S), ℚ)` is spanned by the image
  of `H^2(S, ℚ) ≃ (H^2(S, ℚ)^{⊕ n})^{S_n}` together with the exceptional divisor class `δ`.
  Beauville-Mukai varieties `Jac̄^d(S, |C|)` parametrize rank-0 sheaves with Mukai vector
  `v = (0, [C], d + 1 - g)` and are deformation equivalent to `Hilb^n(S)` (with `n = g`);
  Hodge classes orthogonal to `[C]` transfer to `H^2(Jac̄^d(S, |C|), ℚ)`.

Formalized as exact self-contained linear-algebra and Mukai-lattice theorems:
1. Symmetric-power diagonal isomorphism: for every `n ≥ 1`, every `ℚ`-vector space `V`, and
   the coordinate-permutation action of `Equiv.Perm (Fin n)` on `Fin n → V`, the diagonal
   map `v ↦ fun _ => v` is a `ℚ`-linear equivalence from `V` onto the fixed-point subspace
   `{w : Fin n → V | ∀ σ, w ∘ σ = w}` (with explicit inverse `w ↦ (1/n) • ∑ i, w i`).
2. Extending `V` by a 1-dimensional exceptional line `ℚ δ`: `dim_ℚ (V × ℚ) = dim_ℚ V + 1`
   (giving `22 + 1 = 23` for `dim_ℚ V = 22`).
3. Beauville-Bogomolov-Fujiki quadratic extension: if `q` is a quadratic form on `V` and
   `n ≥ 2`, the orthogonal sum `q_n(v, t) = q(v) - 2(n - 1) t^2` satisfies `q_n(v, 0) = q(v)`,
   `q_n(0, 1) = -2(n - 1) < 0`, and `q_n((v, t)) = q_n((v, -t))` (orthogonal decomposition).
4. Mukai pairing `⟨(r_1, c_1, s_1), (r_2, c_2, s_2)⟩ = B(c_1, c_2) - r_1 s_2 - r_2 s_1`:
   for `v = (0, c, d + 1 - g)` with `B(c, c) = 2 g - 2`, `⟨v, v⟩ = 2 g - 2` is independent of `d`,
   and the moduli dimension `⟨v, v⟩ + 2 = 2 g` matches `dim Hilb^g(S) = 2 g`.
5. For any nonzero linear functional `φ : V →ₗ[ℚ] ℚ` (pairing with `[C]`), `ker φ` has
   codimension `1` (`finrank (ker φ) + 1 = finrank V`, so `21` when `finrank V = 22`).

Not formalized: Hilbert schemes as algebraic varieties, Fourier-Mukai transforms, or Hodge
structures.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_408749

/-- Subspace of `S_n`-invariant tuples inside `V^{⊕ n}`. -/
def symInvSub (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (Fin n → V) where
  carrier := {w | ∀ σ : Equiv.Perm (Fin n), (fun i => w (σ i)) = w}
  zero_mem' := fun _ => rfl
  add_mem' ha hb σ := by funext i; exact congrArg₂ (· + ·) (congrFun (ha σ) i) (congrFun (hb σ) i)
  smul_mem' c w hw σ := by funext i; exact congrArg (c • ·) (congrFun (hw σ) i)

/-- Extended Beauville-Bogomolov-Fujiki form `q_n(v, t) = q(v) - 2(n - 1) t^2`. -/
def bbfExt (n : ℕ) {V : Type u} [AddCommGroup V] [Module ℚ V]
    (q : V → ℚ) (x : V × ℚ) : ℚ :=
  q x.1 - 2 * ((n : ℚ) - 1) * x.2 ^ 2

/-- Mukai pairing on `(r, c, s) ∈ ℤ × L × ℤ` given an intersection pairing `B` on `L`. -/
def mukaiPair {L : Type u} [AddCommGroup L] (B : L →+ L →+ ℤ)
    (v w : ℤ × L × ℤ) : ℤ :=
  B v.2.1 w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

theorem main : (∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℚ V], 1 ≤ n → Nonempty (V ≃ₗ[ℚ] symInvSub n V)) ∧ (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V], Module.finrank ℚ (V × ℚ) = Module.finrank ℚ V + 1 ∧ (Module.finrank ℚ V = 22 → Module.finrank ℚ (V × ℚ) = 23)) ∧ (∀ (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℚ V] (q : V → ℚ), 2 ≤ n → q 0 = 0 → (∀ v, bbfExt n q (v, 0) = q v) ∧ bbfExt n q (0, 1) = -2 * ((n : ℚ) - 1) ∧ bbfExt n q (0, 1) < 0 ∧ (∀ v t, bbfExt n q (v, -t) = bbfExt n q (v, t))) ∧ (∀ (L : Type u) [AddCommGroup L] (B : L →+ L →+ ℤ) (c : L) (d g : ℤ), B c c = 2 * g - 2 → mukaiPair B (0, c, d + 1 - g) (0, c, d + 1 - g) = 2 * g - 2 ∧ mukaiPair B (0, c, d + 1 - g) (0, c, d + 1 - g) + 2 = 2 * g) ∧ (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (φ : V →ₗ[ℚ] ℚ), φ ≠ 0 → Module.finrank ℚ (LinearMap.ker φ) + 1 = Module.finrank ℚ V) := by sorry

end OMA.S_mo_408749
