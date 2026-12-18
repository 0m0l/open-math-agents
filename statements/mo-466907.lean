import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# MathOverflow 466907: Nerve of a poset, coset poset `𝒞_G ℱ`, and `G`-invariant cohomology

Reference: https://mathoverflow.net/questions/466907

We formalize the simplicial nerve `N_•(P)` of a poset `P`, its cochain complex `C^•(N(P), M)` with
coefficients in an abelian group `M`, the coset poset `𝒞_G ℱ = { gH | g ∈ G, H ∈ ℱ }` ordered by
inclusion with its left `G`-action, and the `G`-invariant cochain subcomplex:
1. Simplicial identities for face maps `face i : Simplex P (n + 1) → Simplex P n` and the cochain
   complex identity `d ∘ d = 0` in all degrees `n : ℕ`.
2. Order-preserving left `G`-action on `CosetPoset G ℱ` and `G`-equivariance of the coboundary map
   `coboundary`, showing that `G`-invariant cochains form a subcomplex.
3. Conical contraction (Quillen's lemma): if `P` has a top element `t`, then every `(n + 1)`-cocycle
   on `N(P)` is a coboundary (`H^(n+1)(N(P), M) = 0` for all `n : ℕ`, in particular `H² = 0`), and
   every `0`-cocycle is globally constant (`H⁰(N(P), M) ≅ M`).
4. Application to the coset poset: whenever `(⊤ : Subgroup G) ∈ ℱ`, every `G`-invariant
   `(n + 1)`-cocycle on `𝒞_G ℱ` is the coboundary of a `G`-invariant `n`-cochain (in particular
   `H²(𝒞_G ℱ, M)^G = 0`).
-/

namespace OMA.S_mo_466907

/-- An `n`-simplex of the nerve `N(P)` of a poset `P`: a monotone chain `p₀ ≤ p₁ ≤ ⋯ ≤ pₙ`. -/
abbrev Simplex (P : Type 0) [Preorder P] (n : ℕ) : Type 0 :=
  { σ : Fin (n + 1) → P // Monotone σ }

/-- The `i`-th face map `dᵢ : N_{n+1}(P) → Nₙ(P)` deleting vertex `i`. -/
def face {P : Type 0} [Preorder P] {n : ℕ} (i : Fin (n + 2)) (σ : Simplex P (n + 1)) :
    Simplex P n :=
  ⟨σ.1 ∘ i.succAbove, σ.2.comp i.succAboveOrderEmb.monotone⟩

/-- The simplicial coboundary map `d : Cⁿ(N(P), M) → C^{n+1}(N(P), M)`. -/
def coboundary {P : Type 0} [Preorder P] {M : Type 0} [AddCommGroup M]
    (n : ℕ) (f : Simplex P n → M) (σ : Simplex P (n + 1)) : M :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f (face i σ)

/-- The coset poset `𝒞_G ℱ = { gH | g ∈ G, H ∈ ℱ }` of left cosets ordered by inclusion. -/
def CosetPoset (G : Type 0) [Group G] (ℱ : Set (Subgroup G)) : Set (Set G) :=
  { S : Set G | ∃ g : G, ∃ H ∈ ℱ, S = (fun x : G => g * x) '' (H : Set G) }

/-- Left translation of a subset of `G` by an element `g : G`. -/
def leftTranslate {G : Type 0} [Group G] (g : G) (S : Set G) : Set G :=
  (fun x : G => g * x) '' S

/-- Action of `g : G` on an `n`-simplex of the coset poset `𝒞_G ℱ`. -/
def actSimplex {G : Type 0} [Group G] {ℱ : Set (Subgroup G)} {n : ℕ}
    (g : G) (σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n) :
    Simplex { S : Set G // S ∈ CosetPoset G ℱ } n :=
  ⟨fun k =>
    ⟨leftTranslate g (σ.1 k).1, by
      rcases (σ.1 k).2 with ⟨h, H, hH, hS⟩
      refine ⟨g * h, H, hH, ?_⟩
      ext x
      simp only [leftTranslate, hS, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, hy, mul_assoc g h y⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨h * y, ⟨y, hy, rfl⟩, (mul_assoc g h y).symm⟩⟩,
   fun a b hab x ⟨y, hy, hxy⟩ => ⟨y, σ.2 hab hy, hxy⟩⟩

/-- A cochain `f : Cⁿ(𝒞_G ℱ, M)` is `G`-invariant if `f(g · σ) = f(σ)` for all `g ∈ G`. -/
def IsGInvariant {G : Type 0} [Group G] {ℱ : Set (Subgroup G)} {M : Type 0} {n : ℕ}
    (f : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n → M) : Prop :=
  ∀ (g : G) (σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n), f (actSimplex g σ) = f σ

/-- Core theorems on the nerve cohomology of posets and `G`-invariant cohomology of `𝒞_G ℱ`. -/
theorem main :
    -- (1) Simplicial face identity and cochain complex property `d ∘ d = 0` in all degrees
    (∀ (P : Type 0) [Preorder P] (M : Type 0) [AddCommGroup M] (n : ℕ),
      (∀ (i j : Fin (n + 2)) (σ : Simplex P (n + 2)),
        i ≤ j → face j (face i.castSucc σ) = face i (face j.succ σ)) ∧
      (∀ (f : Simplex P n → M) (σ : Simplex P (n + 2)),
        coboundary (n + 1) (coboundary n f) σ = 0)) ∧
    -- (2) `G`-equivariance of `coboundary` on `𝒞_G ℱ` (invariant cochains form a subcomplex)
    (∀ (G : Type 0) [Group G] (ℱ : Set (Subgroup G)) (M : Type 0) [AddCommGroup M] (n : ℕ)
      (f : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n → M),
      IsGInvariant f → IsGInvariant (coboundary n f)) ∧
    -- (3) Conical contraction: any poset with a top element has `H^(n+1) = 0` and `H⁰ ≅ M`
    (∀ (P : Type 0) [Preorder P] (M : Type 0) [AddCommGroup M] (t : P),
      (∀ p : P, p ≤ t) →
      (∀ (n : ℕ) (f : Simplex P (n + 1) → M),
        (∀ σ : Simplex P (n + 2), coboundary (n + 1) f σ = 0) →
        ∃ g : Simplex P n → M, ∀ σ : Simplex P (n + 1), coboundary n g σ = f σ) ∧
      (∀ (f : Simplex P 0 → M),
        (∀ σ : Simplex P 1, coboundary 0 f σ = 0) →
        ∀ σ : Simplex P 0, f σ = f ⟨fun _ => t, fun _ _ _ => le_refl t⟩)) ∧
    -- (4) Equivariant vanishing on `𝒞_G ℱ`: if `⊤ ∈ ℱ`, then `H^(n+1)(𝒞_G ℱ, M)^G = 0` (incl. `H²`)
    (∀ (G : Type 0) [Group G] (ℱ : Set (Subgroup G)) (M : Type 0) [AddCommGroup M],
      (∃ H ∈ ℱ, (H : Set G) = Set.univ) →
      ∀ (n : ℕ) (f : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 1) → M),
        IsGInvariant f →
        (∀ σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 2),
          coboundary (n + 1) f σ = 0) →
        ∃ g : Simplex { S : Set G // S ∈ CosetPoset G ℱ } n → M,
          IsGInvariant g ∧
          ∀ σ : Simplex { S : Set G // S ∈ CosetPoset G ℱ } (n + 1), coboundary n g σ = f σ) := by
  sorry

end OMA.S_mo_466907
