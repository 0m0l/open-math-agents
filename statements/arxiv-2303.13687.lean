import Mathlib

/-!
# AKM Tor-algebra multiplication structures and their numerical invariants (p, q, r)

Source: https://arxiv.org/abs/2303.13687 (`sampling.tex`, Introduction, table of
Avramov-Kustin-Miller multiplication structures for $\mathrm{Tor}_\bullet^R(R/I, \Bbbk)$
of grade-3 perfect ideals, citing Avramov-Kustin-Miller [AKM88, Theorem 2.1] and
Weyman [Weyman89, Theorem 4.1]).

For a grade-3 perfect ideal $I \subset R$ with minimal number of generators $m$
and type $n$, the graded algebra $A_\bullet = \mathrm{Tor}_\bullet^R(R/I, \Bbbk)$
has bases $\{e_i\}_{1 \le i \le m}$ of $A_1$, $\{f_i\}_{1 \le i \le m+n-1}$ of
$A_2$, and $\{g_i\}_{1 \le i \le n}$ of $A_3$, and belongs to one of five
families: $\mathbf{C}(3)$, $\mathbf{T}$, $\mathbf{B}$, $\mathbf{G}(r)$, or
$\mathbf{H}(p, q)$. The numerical invariants are
$$p = \mathrm{rank}(A_1 A_1), \qquad q = \mathrm{rank}(A_1 A_2), \qquad r = \mathrm{rank}(\delta),$$
where $\delta : A_2 \to \mathrm{Hom}_\Bbbk(A_1, A_3)$ sends $a$ to left
multiplication $x \mapsto x \cdot a$.

Conventions mapped to Mathlib:
- `k` is any field (all five families work in arbitrary characteristic,
  including characteristic 2, since $A_1 \times A_1 \to A_2$ is explicitly
  alternating).
- `TorSpace k m n := k × (Fin m → k) × (Fin (m + n - 1) → k) × (Fin n → k)`.
- `torMul μ₁₁ μ₁₂` extends bilinear pairings `μ₁₁ : A₁ →ₗ A₁ →ₗ A₂` and
  `μ₁₂ : A₁ →ₗ A₂ →ₗ A₃` to a unital product on `TorSpace k m n`.
- `pInv μ₁₁`, `qInv μ₁₂`, and `rInv μ₁₂` compute `Module.finrank k` of
  `span (A₁ · A₁)`, `span (A₁ · A₂)`, and `LinearMap.range (δ μ₁₂)`.
- `main` verifies for all five AKM families (`C(3)`, `T`, `B`, `G(r)`, and
  `H(p, q)`):
  1. `torMul` is unital, associative, and graded-commutative (in particular
     `μ₁₁ x x = 0`, `μ₁₁ x y = -μ₁₁ y x`, and `μ₁₂ z (μ₁₁ x y) = μ₁₂ x (μ₁₁ y z)`);
  2. the exact invariants `(pInv, qInv, rInv)` equal:
     - `(3, 1, 3)` for `C(3)` (`m = 3, n = 1`);
     - `(3, 0, 0)` for `T` (`m ≥ 3, n ≥ 1`);
     - `(1, 1, 2)` for `B` (`m ≥ 2, n ≥ 1, m + n ≥ 4`);
     - `(0, 1, r)` for `G(r)` (`2 ≤ r ≤ m, n ≥ 1`);
     - `(p, q, q)` for `H(p, q)` (`p + 1 ≤ m, q ≤ n, p + q ≤ m + n - 1`).

Not stated: the classification theorem [AKM88, Theorem 2.1] that every grade-3
perfect ideal realizes one of these five structures, nor the experimental
sampling statistics and linkage bounds discussed in later sections.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2303_13687

/-- Underlying graded vector space `k ⊕ k^m ⊕ k^(m+n-1) ⊕ k^n` of `Tor_•^R(R/I, k)`. -/
abbrev TorSpace (k : Type) (m n : ℕ) :=
  k × (Fin m → k) × (Fin (m + n - 1) → k) × (Fin n → k)

/-- Unital multiplication on `TorSpace k m n` induced by `μ₁₁ : A₁×A₁ → A₂` and `μ₁₂ : A₁×A₂ → A₃`. -/
def torMul {k : Type} [Field k] {m n : ℕ}
    (μ₁₁ : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k))
    (μ₁₂ : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k))
    (a b : TorSpace k m n) : TorSpace k m n :=
  (a.1 * b.1,
   a.1 • b.2.1 + b.1 • a.2.1,
   a.1 • b.2.2.1 + b.1 • a.2.2.1 + μ₁₁ a.2.1 b.2.1,
   a.1 • b.2.2.2 + b.1 • a.2.2.2 + μ₁₂ a.2.1 b.2.2.1 + μ₁₂ b.2.1 a.2.2.1)

/-- Canonical map `δ : A₂ → Hom_k(A₁, A₃)`, `f ↦ (x ↦ x · f)`. -/
def deltaMap {k : Type} [Field k] {m n : ℕ}
    (μ₁₂ : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) :
    (Fin (m + n - 1) → k) →ₗ[k] ((Fin m → k) →ₗ[k] (Fin n → k)) :=
  μ₁₂.flip

/-- Invariant `p = rank(A₁ · A₁)`. -/
noncomputable def pInv {k : Type} [Field k] {m n : ℕ}
    (μ₁₁ : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k)) : ℕ :=
  Module.finrank k (Submodule.span k {w | ∃ x y, μ₁₁ x y = w})

/-- Invariant `q = rank(A₁ · A₂)`. -/
noncomputable def qInv {k : Type} [Field k] {m n : ℕ}
    (μ₁₂ : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) : ℕ :=
  Module.finrank k (Submodule.span k {w | ∃ x f, μ₁₂ x f = w})

/-- Invariant `r = rank(δ)`. -/
noncomputable def rInv {k : Type} [Field k] {m n : ℕ}
    (μ₁₂ : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) : ℕ :=
  Module.finrank k (LinearMap.range (deltaMap μ₁₂))

/-- Valid graded-commutative associative Tor-algebra structure on `TorSpace k m n`. -/
def IsValidTorAlg {k : Type} [Field k] {m n : ℕ}
    (μ₁₁ : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k))
    (μ₁₂ : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) : Prop :=
  (∀ x, μ₁₁ x x = 0) ∧
  (∀ x y, μ₁₁ x y = -μ₁₁ y x) ∧
  (∀ a : TorSpace k m n, torMul μ₁₁ μ₁₂ (1, 0, 0, 0) a = a ∧ torMul μ₁₁ μ₁₂ a (1, 0, 0, 0) = a) ∧
  (∀ a b c : TorSpace k m n,
    torMul μ₁₁ μ₁₂ (torMul μ₁₁ μ₁₂ a b) c = torMul μ₁₁ μ₁₂ a (torMul μ₁₁ μ₁₂ b c))

/-- `A₁×A₁ → A₂` pairing for classes `C(3)` and `T` (`m ≥ 3, n ≥ 1`). -/
def mu11CT (k : Type) [Field k] (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) :=
  LinearMap.mk₂ k
    (fun x y t =>
      if t.val = 0 then x ⟨1, by omega⟩ * y ⟨2, by omega⟩ - x ⟨2, by omega⟩ * y ⟨1, by omega⟩
      else if t.val = 1 then x ⟨2, by omega⟩ * y ⟨0, by omega⟩ - x ⟨0, by omega⟩ * y ⟨2, by omega⟩
      else if t.val = 2 then x ⟨0, by omega⟩ * y ⟨1, by omega⟩ - x ⟨1, by omega⟩ * y ⟨0, by omega⟩
      else 0)
    (fun x₁ x₂ y => by ext t; dsimp; split_ifs <;> ring)
    (fun c x y => by ext t; dsimp; split_ifs <;> ring)
    (fun x y₁ y₂ => by ext t; dsimp; split_ifs <;> ring)
    (fun c x y => by ext t; dsimp; split_ifs <;> ring)

/-- `A₁×A₂ → A₃` pairing for class `C(3)` (`m = 3, n = 1`). -/
def mu12C (k : Type) [Field k] :
    (Fin 3 → k) →ₗ[k] (Fin (3 + 1 - 1) → k) →ₗ[k] (Fin 1 → k) :=
  LinearMap.mk₂ k
    (fun x f _ => x 0 * f 0 + x 1 * f 1 + x 2 * f 2)
    (fun x₁ x₂ f => by ext _; dsimp; ring)
    (fun c x f => by ext _; dsimp; ring)
    (fun x f₁ f₂ => by ext _; dsimp; ring)
    (fun c x f => by ext _; dsimp; ring)

/-- `A₁×A₁ → A₂` pairing for class `B` (`m ≥ 2, n ≥ 1, m + n ≥ 4`). -/
def mu11B (k : Type) [Field k] (m n : ℕ) (hm : 2 ≤ m) (_hmn : 4 ≤ m + n) :
    (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) :=
  LinearMap.mk₂ k
    (fun x y t =>
      if t.val = 2 then x ⟨0, by omega⟩ * y ⟨1, by omega⟩ - x ⟨1, by omega⟩ * y ⟨0, by omega⟩
      else 0)
    (fun x₁ x₂ y => by ext t; dsimp; split_ifs <;> ring)
    (fun c x y => by ext t; dsimp; split_ifs <;> ring)
    (fun x y₁ y₂ => by ext t; dsimp; split_ifs <;> ring)
    (fun c x y => by ext t; dsimp; split_ifs <;> ring)

/-- `A₁×A₂ → A₃` pairing for class `B` (`m ≥ 2, n ≥ 1, m + n ≥ 4`). -/
def mu12B (k : Type) [Field k] (m n : ℕ) (hm : 2 ≤ m) (hmn : 4 ≤ m + n) :
    (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k) :=
  LinearMap.mk₂ k
    (fun x f j =>
      if j.val = 0 then x ⟨0, by omega⟩ * f ⟨0, by omega⟩ + x ⟨1, by omega⟩ * f ⟨1, by omega⟩
      else 0)
    (fun x₁ x₂ f => by ext j; dsimp; split_ifs <;> ring)
    (fun c x f => by ext j; dsimp; split_ifs <;> ring)
    (fun x f₁ f₂ => by ext j; dsimp; split_ifs <;> ring)
    (fun c x f => by ext j; dsimp; split_ifs <;> ring)

/-- `A₁×A₂ → A₃` pairing for class `G(r)` (`2 ≤ r ≤ m, n ≥ 1`). -/
def mu12G (k : Type) [Field k] (m n r : ℕ) (hrm : r ≤ m) (hn : 1 ≤ n) :
    (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k) :=
  LinearMap.mk₂ k
    (fun x f j =>
      if j.val = 0 then ∑ i : Fin m, if hi : i.val < r then x i * f ⟨i.val, by omega⟩ else 0
      else 0)
    (fun x₁ x₂ f => by
      ext j; dsimp; split_ifs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      · ring)
    (fun c x f => by
      ext j; dsimp; split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      · ring)
    (fun x f₁ f₂ => by
      ext j; dsimp; split_ifs
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      · ring)
    (fun c x f => by
      ext j; dsimp; split_ifs
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      · ring)

/-- `A₁×A₁ → A₂` pairing for class `H(p, q)` (`p + 1 ≤ m, q ≤ n, p + q ≤ m + n - 1`). -/
def mu11H (k : Type) [Field k] (m n p : ℕ) (hp : p + 1 ≤ m) (hn : 1 ≤ n) :
    (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) :=
  LinearMap.mk₂ k
    (fun x y t =>
      if ht : t.val < p then
        x ⟨t.val, by omega⟩ * y ⟨p, by omega⟩ - x ⟨p, by omega⟩ * y ⟨t.val, by omega⟩
      else 0)
    (fun x₁ x₂ y => by ext t; dsimp; split_ifs <;> ring)
    (fun c x y => by ext t; dsimp; split_ifs <;> ring)
    (fun x y₁ y₂ => by ext t; dsimp; split_ifs <;> ring)
    (fun c x y => by ext t; dsimp; split_ifs <;> ring)

/-- `A₁×A₂ → A₃` pairing for class `H(p, q)` (`p + 1 ≤ m, q ≤ n, p + q ≤ m + n - 1`). -/
def mu12H (k : Type) [Field k] (m n p q : ℕ)
    (hp : p + 1 ≤ m) (hpq : p + q ≤ m + n - 1) :
    (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k) :=
  LinearMap.mk₂ k
    (fun x f j =>
      if hj : j.val < q then
        x ⟨p, by omega⟩ * f ⟨p + j.val, by omega⟩
      else 0)
    (fun x₁ x₂ f => by ext j; dsimp; split_ifs <;> ring)
    (fun c x f => by ext j; dsimp; split_ifs <;> ring)
    (fun x f₁ f₂ => by ext j; dsimp; split_ifs <;> ring)
    (fun c x f => by ext j; dsimp; split_ifs <;> ring)

theorem main :
    ∀ (k : Type) [Field k],
      (IsValidTorAlg (mu11CT k 3 1 (by omega) (by omega)) (mu12C k) ∧
       pInv (mu11CT k 3 1 (by omega) (by omega)) = 3 ∧
       qInv (mu12C k) = 1 ∧
       rInv (mu12C k) = 3) ∧
      (∀ (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n),
       IsValidTorAlg (mu11CT k m n hm hn) 0 ∧
       pInv (mu11CT k m n hm hn) = 3 ∧
       qInv (0 : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) = 0 ∧
       rInv (0 : (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k) →ₗ[k] (Fin n → k)) = 0) ∧
      (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) (hmn : 4 ≤ m + n),
       IsValidTorAlg (mu11B k m n hm hmn) (mu12B k m n hm hmn) ∧
       pInv (mu11B k m n hm hmn) = 1 ∧
       qInv (mu12B k m n hm hmn) = 1 ∧
       rInv (mu12B k m n hm hmn) = 2) ∧
      (∀ (m n r : ℕ) (hr2 : 2 ≤ r) (hrm : r ≤ m) (hn : 1 ≤ n),
       IsValidTorAlg (0 : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k))
         (mu12G k m n r hrm hn) ∧
       pInv (0 : (Fin m → k) →ₗ[k] (Fin m → k) →ₗ[k] (Fin (m + n - 1) → k)) = 0 ∧
       qInv (mu12G k m n r hrm hn) = 1 ∧
       rInv (mu12G k m n r hrm hn) = r) ∧
      (∀ (m n p q : ℕ) (hp : p + 1 ≤ m) (hn : 1 ≤ n) (hqn : q ≤ n) (hpq : p + q ≤ m + n - 1),
       IsValidTorAlg (mu11H k m n p hp hn) (mu12H k m n p q hp hpq) ∧
       pInv (mu11H k m n p hp hn) = p ∧
       qInv (mu12H k m n p q hp hpq) = q ∧
       rInv (mu12H k m n p q hp hpq) = q) := by sorry

end OMA.S_arxiv_2303_13687
