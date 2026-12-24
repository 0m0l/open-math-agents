import Mathlib

/-!
# What are the enforceable models of local Artinian rings?

Source: https://mathoverflow.net/questions/124149

In Hodges' *Model Theory* (Chapter 8, §8.1), for a countable first-order language `L`, a countable
set of witness constants `W = {w₀, w₁, …}`, and a class `K` of `L`-structures, the Robinson finite
forcing (Banach–Mazur) game `G(K)` is played between `∀` and `∃` choosing an increasing chain of
finite `K`-satisfiable sets of basic (atomic and negated atomic) `L(W)`-sentences. A structure `M`
is an *enforceable model* of `K` if `∃` has a winning strategy ensuring that the union of the play
is the complete basic diagram of a witness-generated compiled structure isomorphic to `M`.

For a countable field `k` and `l ≥ 1`, let `Art_k^l` be the `∀₂`-axiomatizable class of commutative
local Artinian `k`-algebras of length at most `l` in the language of rings with constants for `k`
(matching H. Schoutens' 1999 characterization of existentially closed models cited by the author).

Complete classification of enforceable models of `Art_k^l` (including `k = ℚ` and `k = 𝔽_q`, which
are perfect):
- For `l = 1` (any countable field `k`): the unique enforceable model up to `k`-algebra isomorphism
  is the algebraic closure `AlgebraicClosure k`.
- For `l = 2` or `l = 3` and `k` perfect: the unique enforceable model up to `k`-algebra
  isomorphism is `(AlgebraicClosure k)[X] / (X^l)`.
- For `l = 2` or `l = 3` and `k` imperfect, or for any `l ≥ 4` and any countable field `k`: there
  is no enforceable model.
-/

namespace OMA.S_mo_124149

/-- Closed terms in the language of rings expanded by constants for `k` and witnesses `wₙ`. -/
inductive RingTerm (k : Type) where
  | const (a : k) : RingTerm k
  | witness (n : ℕ) : RingTerm k
  | zero : RingTerm k
  | one : RingTerm k
  | add (t₁ t₂ : RingTerm k) : RingTerm k
  | neg (t : RingTerm k) : RingTerm k
  | mul (t₁ t₂ : RingTerm k) : RingTerm k

/-- Evaluation of a closed `L_ring(k, W)`-term in a `k`-algebra `R` under witness assignment `α`. -/
def RingTerm.eval {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R] (α : ℕ → R) :
    RingTerm k → R
  | .const a => algebraMap k R a
  | .witness n => α n
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval α + t₂.eval α
  | .neg t => -(t.eval α)
  | .mul t₁ t₂ => t₁.eval α * t₂.eval α

/-- Basic (atomic or negated atomic) sentences in `L_ring(k, W)`. -/
inductive RingLit (k : Type) where
  | eq (t₁ t₂ : RingTerm k) : RingLit k
  | ne (t₁ t₂ : RingTerm k) : RingLit k

/-- Satisfaction of a basic sentence in `(R, α)`. -/
def RingLit.Holds {k R : Type} [CommSemiring k] [CommRing R] [Algebra k R] (α : ℕ → R) :
    RingLit k → Prop
  | .eq t₁ t₂ => t₁.eval α = t₂.eval α
  | .ne t₁ t₂ => t₁.eval α ≠ t₂.eval α

/-- The class `Art_k^l` of commutative local Artinian `k`-algebras of length at most `l`. -/
def InArtKL (k : Type) [Field k] (l : ℕ) (R : Type) [CommRing R] [Algebra k R] : Prop :=
  IsLocalRing R ∧ IsArtinianRing R ∧ Module.length R R ≤ (l : ℕ∞)

/-- A condition (legal move) in Hodges' game `G(Art_k^l)`: a finite set of basic sentences
satisfiable in some model of `Art_k^l`. -/
def IsCondition (k : Type) [Field k] (l : ℕ) (p : Set (RingLit k)) : Prop :=
  p.Finite ∧
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (α : ℕ → R),
    InArtKL k l R ∧ ∀ φ ∈ p, φ.Holds α

/-- A legal finite prefix of moves in `G(Art_k^l)`. -/
def IsLegalPrefix (k : Type) [Field k] (l : ℕ) (hist : List (Set (RingLit k))) : Prop :=
  hist ≠ [] ∧ (∀ p ∈ hist, IsCondition k l p) ∧ hist.Pairwise (· ⊆ ·)

/-- A legal strategy for Player `∃` in `G(Art_k^l)` (moving at odd indices `1, 3, 5, …`). -/
def IsLegalStrategy (k : Type) [Field k] (l : ℕ)
    (σ : List (Set (RingLit k)) → Set (RingLit k)) : Prop :=
  ∀ hist, IsLegalPrefix k l hist → hist.length % 2 = 1 →
    IsCondition k l (σ hist) ∧ ∀ p ∈ hist, p ⊆ σ hist

/-- An infinite legal play in `G(Art_k^l)`. -/
def IsLegalPlay (k : Type) [Field k] (l : ℕ) (play : ℕ → Set (RingLit k)) : Prop :=
  (∀ n, IsCondition k l (play n)) ∧ (∀ n, play n ⊆ play (n + 1))

/-- A play follows Player `∃`'s strategy `σ`. -/
def FollowsExistsStrategy (k : Type) (σ : List (Set (RingLit k)) → Set (RingLit k))
    (play : ℕ → Set (RingLit k)) : Prop :=
  ∀ n, play (2 * n + 1) = σ (List.ofFn (fun i : Fin (2 * n + 1) => play i.val))

/-- A set of basic sentences `D` compiles a witness-generated `k`-algebra isomorphic to `M`. -/
def CompilesTo (k : Type) [Field k] (D : Set (RingLit k))
    (M : Type) [CommRing M] [Algebra k M] : Prop :=
  ∃ α : ℕ → M, Function.Surjective α ∧ ∀ φ : RingLit k, φ ∈ D ↔ φ.Holds α

/-- `M` is an enforceable model of `Art_k^l` in Hodges' game `G(Art_k^l)`. -/
def IsEnforceableModel (k : Type) [Field k] (l : ℕ)
    (M : Type) [CommRing M] [Algebra k M] : Prop :=
  ∃ σ, IsLegalStrategy k l σ ∧
    ∀ play, IsLegalPlay k l play → FollowsExistsStrategy k σ play →
      CompilesTo k (⋃ n, play n) M

/-- The truncated polynomial algebra `K[X] / (X^l)`. -/
abbrev TruncPoly (K : Type) [Field K] (l : ℕ) : Type :=
  Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ l}

/-- Complete classification of enforceable models of `Art_k^l` for every countable field `k`
and every `l ≥ 1`. -/
theorem main :
    ∀ (k : Type) [Field k] [Countable k] (l : ℕ), 1 ≤ l →
      ∀ (M : Type) [CommRing M] [Algebra k M],
        IsEnforceableModel k l M ↔
          (l = 1 ∧ Nonempty (M ≃ₐ[k] AlgebraicClosure k)) ∨
          (PerfectField k ∧ (l = 2 ∨ l = 3) ∧
            Nonempty (M ≃ₐ[k] TruncPoly (AlgebraicClosure k) l)) := by
  sorry

end OMA.S_mo_124149
