import Mathlib

/-!
# Are the horn attachments in Dugger and Spivak's argument inner?

Source: https://mathoverflow.net/questions/316866

The question asks whether the argument of Dugger and Spivak for Lemma A.4 already
gives a relative cell complex using only inner horns. The proposed reading of
their argument treats the endpoint stages just like the other stages.

For n > 0, their ambient simplicial set is E¹ × Δ[n]. A simplex is a vertex word
with nondecreasing group labels in {0, …, n}. Each vertex in group i is either
aᵢ or bᵢ. A simplex belongs to Yᵐ if some group is missing or all vertices in
groups m and above are a-vertices. In particular Y⁰ is the source of the corner
product in the question and Yⁿ⁺¹ is its target.

The printed attachment rule takes a nondegenerate x in Yᵐ⁺¹ outside Yᵐ and
appends aₘ to the end of its m-group, when that gives a nondegenerate x'.
Its specified horn omits the face that deletes this appended vertex.

We formalize the claim that every attachment in this argument uses an inner
horn, including for m = 0 and m = n. This is a claim about the printed rule.
The question also cites Stevenson's separate proof of inner anodyneness.
-/

namespace OMA.S_mo_316866

/-- A d-simplex of E¹ × Δ[n], in vertex coordinates.
The first coordinate is the group and false is the a-label. -/
structure Word (n d : ℕ) where
  vertex : Fin (d + 1) → Fin (n + 1) × Bool
  ordered : Monotone fun i => (vertex i).1

/-- A word is nondegenerate precisely when adjacent vertices differ. -/
def Nondegenerate {n d : ℕ} (x : Word n d) : Prop :=
  ∀ i : Fin d, x.vertex i.castSucc ≠ x.vertex i.succ

/-- Membership in the m-th stage of Lemma A.4. -/
def InStage {n d : ℕ} (m : ℕ) (x : Word n d) : Prop :=
  (∃ g : Fin (n + 1), ∀ i, (x.vertex i).1 ≠ g) ∨
    ∀ i, m ≤ (x.vertex i).1.val → (x.vertex i).2 = false

/-- The printed rule inserts aₘ after every old vertex of group m.
Deleting index j recovers the original simplex. -/
def AppendedAt {n d : ℕ} (m : Fin (n + 1)) (x : Word n d)
    (y : Word n (d + 1)) (j : Fin (d + 2)) : Prop :=
  y.vertex j = (m, false) ∧
    (∀ k, (y.vertex k).1 = m → k ≤ j) ∧
    ∀ k, y.vertex (j.succAbove k) = x.vertex k

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (m : Fin (n + 1)) (d : ℕ)
        (x : Word n d) (y : Word n (d + 1)) (j : Fin (d + 2)),
        InStage (m.val + 1) x → ¬ InStage m.val x →
        Nondegenerate x → Nondegenerate y → AppendedAt m x y j →
        0 < j ∧ j < Fin.last (d + 1) := by
  sorry

end OMA.S_mo_316866
