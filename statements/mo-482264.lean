import Mathlib

/-!
# Cone avoidance for two oracle joins

Source: https://mathoverflow.net/questions/482264 (Hello World, 2024-11-11; CC BY-SA).
Credit: @Toolbloxindex

Suppose $X \subseteq 2^{\omega}$ is nonempty and $\Pi^0_1$ relative to $a$.
Assume $c_0 \nleq_T b_0 \oplus a$ and $c_1 \nleq_T b_1 \oplus a$.
Must there exist some $y \in X$ such that $c_i \nleq_T b_i \oplus y$ for $i = 0, 1$?

Conventions: Cantor space consists of functions from zero-based natural indices to
Booleans. A join interleaves its first oracle at even indices and its second at odd
indices. An oracle-enumerable predicate is witnessed by an ordinary Mathlib
`Computable` Boolean test on an input, a finite oracle prefix, and a natural stage.
Turing reducibility means that the graph of the reduced sequence is enumerable
relative to the reducing oracle. A relative $\Pi^0_1$ class consists of the
sequences with no prefix in a relatively enumerable set of forbidden finite
binary strings. The empty string is allowed as a prefix.

Not stated here: The question's observation for $b_0 = b_1$ and the answer's
discussion of incomparable Turing degrees.
-/

namespace OMA.S_mo_482264

/-- The first `n` bits of an infinite binary sequence, listed in index order. -/
def initialSegment (a : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => a i.val)

/-- An oracle-enumerable predicate admits a computable test for positive evidence
at some stage using some finite initial segment of the oracle. -/
def OracleEnumerable {α : Type} [Primcodable α] (a : ℕ → Bool) (p : α → Prop) : Prop :=
  ∃ test : α × List Bool × ℕ → Bool,
    Computable test ∧
      ∀ x, (p x ↔ ∃ n s : ℕ, test (x, initialSegment a n, s) = true)

/-- The join of two binary oracles, using even and odd indices respectively. -/
def oracleJoin (b a : ℕ → Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then b (n / 2) else a (n / 2)

/-- A binary sequence is Turing reducible to an oracle if its graph is
enumerable relative to that oracle. -/
def TuringReducible (c a : ℕ → Bool) : Prop :=
  OracleEnumerable a (fun x : ℕ × Bool => c x.1 = x.2)

/-- An effectively closed class relative to an oracle is specified by a
relatively enumerable set of forbidden finite prefixes. -/
def Pi01Relative (a : ℕ → Bool) (X : Set (ℕ → Bool)) : Prop :=
  ∃ forbidden : List Bool → Prop,
    OracleEnumerable a forbidden ∧
      ∀ y, (y ∈ X ↔ ∀ n : ℕ, ¬ forbidden (initialSegment y n))

theorem main :
    ∀ (X : Set (ℕ → Bool)) (a c₀ b₀ c₁ b₁ : ℕ → Bool),
    (X.Nonempty →
      (Pi01Relative a X →
        (¬ TuringReducible c₀ (oracleJoin b₀ a) →
          (¬ TuringReducible c₁ (oracleJoin b₁ a) →
            ∃ y ∈ X,
              (¬ TuringReducible c₀ (oracleJoin b₀ y)) ∧
              (¬ TuringReducible c₁ (oracleJoin b₁ y)))))) := by sorry

end OMA.S_mo_482264
