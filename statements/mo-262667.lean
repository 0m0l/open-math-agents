import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Cohomology Class of a Non-Torsion Point

MathOverflow 262667 considers a rational non-torsion point `x ∈ E(k)` of an elliptic
curve `E` over a finitely generated field `k` of characteristic `p > 0` and its image
under the Kummer sequence
`E(k) → lim_n E(k)/[p^n]E(k) → lim_n H^1_flat(k, E[p^n]) → H^1(Γ_k, T_p(E))`,
asking:
1. Whether the image of `x` in `lim_n H^1_flat(k, E[p^n])` is always non-zero and
   non-torsion;
2. Under what condition the composite image `φ(x)` in the Galois cohomology target
   `H^1(Γ_k, T_p(E))` is also non-zero and non-torsion;
3. Whether `φ(x)` can vanish without an additional hypothesis on the flat-to-étale
   kernel.

We formalize all three answers in complete generality for any abelian group `A` whose
non-torsion elements admit nonzero integer linear functionals (in particular, every
finitely generated Mordell-Weil group `E(k)`), any integer `p ≥ 2`, and any compatible
Kummer inverse system `κ_n : A →+ H_n` with `ker(κ_n) = p^n A`.
-/

namespace OMA.S_mo_262667

/-- An element `x` of an additive abelian group `A` is non-torsion if `m • x ≠ 0` for
every nonzero integer `m`. -/
def IsNonTorsion {A : Type*} [AddCommGroup A] (x : A) : Prop :=
  ∀ m : ℤ, m ≠ 0 → m • x ≠ 0

/-- An additive abelian group `A` has torsion-free coordinates if every non-torsion
element admits a homomorphism `A →+ ℤ` on which it is nonzero (in particular, this
holds for every finitely generated abelian group `ℤ^r ⊕ T`). -/
def HasTorsionFreeCoords (A : Type*) [AddCommGroup A] : Prop :=
  ∀ x : A, IsNonTorsion x → ∃ f : A →+ ℤ, f x ≠ 0

/-- A compatible `p`-power Kummer inverse system `(H_n, τ_n, κ_n)` for `A`: each
`κ_n : A →+ H_n` has kernel `p^n A` (embedding `A / p^n A ↪ H_n`) and commutes with
the transition maps `τ_n : H_{n+1} →+ H_n`. -/
def IsKummerSystem {A : Type*} [AddCommGroup A] (p : ℕ)
    (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
    (τ : ∀ n, H (n + 1) →+ H n) (κ : ∀ n, A →+ H n) : Prop :=
  (∀ n : ℕ, ∀ a : A, κ n a = 0 ↔ ∃ b : A, ((p ^ n : ℕ) : ℤ) • b = a) ∧
  (∀ n : ℕ, ∀ a : A, τ n (κ (n + 1) a) = κ n a)

/--
1. **Flat Kummer image is always non-zero and non-torsion**: if `A` has torsion-free
   coordinates and `p ≥ 2`, then for any Kummer system `(H_n, τ_n, κ_n)` and any
   non-torsion `x ∈ A`, the inverse-limit class `(κ_n x)_n` is non-torsion (and hence
   nonzero).
2. **Connected-étale kernel criterion**: given a compatible morphism of inverse systems
   `ψ_n : H_n →+ G_n`, if the inverse limit of kernels `lim_n ker(ψ_n)` is torsion, then
   the composite image `(ψ_n (κ_n x))_n` is also non-zero and non-torsion for every
   non-torsion `x ∈ A`.
3. **Necessity of the kernel condition**: for every `p ≥ 2`, there exists a Kummer
   system for `A` with `HasTorsionFreeCoords A`, a non-torsion `x ∈ A`, and a compatible
   system map `ψ_n : H_n →+ G_n` where `(κ_n x)_n` is non-torsion in `lim_n H_n` yet
   `ψ_n (κ_n x) = 0` for all `n`.
-/
theorem main :
    (∀ {A : Type*} [AddCommGroup A] (p : ℕ)
      (H : ℕ → Type*) [∀ n, AddCommGroup (H n)]
      (τ : ∀ n, H (n + 1) →+ H n) (κ : ∀ n, A →+ H n),
      2 ≤ p →
      HasTorsionFreeCoords A →
      IsKummerSystem p H τ κ →
      ∀ x : A, IsNonTorsion x →
        ∀ m : ℤ, m ≠ 0 → ∃ n : ℕ, m • κ n x ≠ 0) ∧
    (∀ {A : Type*} [AddCommGroup A] (p : ℕ)
      (H G : ℕ → Type*) [∀ n, AddCommGroup (H n)] [∀ n, AddCommGroup (G n)]
      (τ : ∀ n, H (n + 1) →+ H n) (σ : ∀ n, G (n + 1) →+ G n)
      (κ : ∀ n, A →+ H n) (ψ : ∀ n, H n →+ G n),
      2 ≤ p →
      HasTorsionFreeCoords A →
      IsKummerSystem p H τ κ →
      (∀ n : ℕ, ∀ h : H (n + 1), σ n (ψ (n + 1) h) = ψ n (τ n h)) →
      (∀ c : ∀ n, H n,
        (∀ n : ℕ, τ n (c (n + 1)) = c n) →
        (∀ n : ℕ, ψ n (c n) = 0) →
        ∃ k : ℤ, k ≠ 0 ∧ ∀ n : ℕ, k • c n = 0) →
      ∀ x : A, IsNonTorsion x →
        ∀ m : ℤ, m ≠ 0 → ∃ n : ℕ, m • ψ n (κ n x) ≠ 0) ∧
    (∀ p : ℕ, 2 ≤ p →
      ∃ (A : Type) (_ : AddCommGroup A) (x : A)
        (H G : ℕ → Type) (_ : ∀ n, AddCommGroup (H n)) (_ : ∀ n, AddCommGroup (G n))
        (τ : ∀ n, H (n + 1) →+ H n) (σ : ∀ n, G (n + 1) →+ G n)
        (κ : ∀ n, A →+ H n) (ψ : ∀ n, H n →+ G n),
        HasTorsionFreeCoords A ∧
        IsNonTorsion x ∧
        IsKummerSystem p H τ κ ∧
        (∀ n : ℕ, ∀ h : H (n + 1), σ n (ψ (n + 1) h) = ψ n (τ n h)) ∧
        (∀ m : ℤ, m ≠ 0 → ∃ n : ℕ, m • κ n x ≠ 0) ∧
        (∀ n : ℕ, ψ n (κ n x) = 0)) := by
  sorry

end OMA.S_mo_262667
