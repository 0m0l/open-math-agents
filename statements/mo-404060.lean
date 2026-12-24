import Mathlib

/-!
# Weaker analogues of amenability for groups of piecewise projective homeomorphisms: H(ℚ) has no proper cubical action
Source: https://mathoverflow.net/questions/404060 (Yemon Choi, CC BY-SA)
Question (quoted): "For instance, Farley showed that $F$ acts properly on some
CAT(0)-cube-complex, which implies that it has the Haagerup property; would a
similar construction be possible for $H(A)$ for other choices of $A$?"
Proved here: `main` says that the group `H` (our model of Monod's H(ℚ), the
line version) admits no action on a set X with a subset S such that every
element moves only finitely many points across S and, for each n, only
finitely many elements move at most n points across S. In other words H(ℚ),
as a discrete group, lacks Property PW (no proper action on a CAT(0) cube
complex).
Relation to the question: this is a negative answer for one hand-picked
ring, A = ℚ, to the cubulation part of the question only. The obstruction is
soft and does not use the piecewise projective structure: H(ℚ) contains the
translations by all rationals, and an infinite-order element with roots of
every order cannot act with unbounded change sets (compare Cornulier's work
on commensurated subsets, cited below). This is consistent with the comments:
there Cornulier first said PW fails via PSL₂(ℤ[√2]), then withdrew that
remark for the line version. The obstruction is not claimed as new.
Not settled here: the Haagerup property, weak amenability, the approximation
property and Property A for H(A) for any A; Property PW for rings without this
divisibility obstruction (in particular H(ℤ)); the Lodha–Moore groups.
Modelling choices: `Allowed` = finite real fixed points of hyperbolic
elements of PSL₂(ℚ), as Monod's breakpoints (infinity is also allowed, via
diag(2,1/2), so it needs no record). `H` = strictly increasing permutations of
ℝ with a finite set of allowed breakpoints and one PSL₂(ℚ) fractional linear
formula on each complementary region (regions described by comparison with
each breakpoint); this is Monod's H(ℚ) = stabilizer of infinity in G(ℚ)
(arXiv 1209.5229), restricted to the line. `H` is recorded as a set, not as
a subgroup; the action is asked only to respect products that land in `H`,
which makes `¬ HasPW` if anything stronger. `HasPW` is the commensurated-
subset form of Property PW (Cornulier, *Group actions with commensurated
subsets, wallings and cubings*, https://www.normalesup.org/~cornulier/fw.pdf),
with X restricted to `Type` (no loss for a countable group); `changes S g`
has the size of the symmetric difference of S and its translate.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_404060

/-- Finite fixed points of hyperbolic elements of PSL₂(ℚ). -/
def Allowed (x : ℝ) : Prop :=
  ∃ a b c d : ℚ, a*d - b*c = 1 ∧ 2 < |a+d| ∧
    (c : ℝ)*x + d ≠ 0 ∧ ((a : ℝ)*x + b) / ((c : ℝ)*x + d) = x

/-- Monod's H(ℚ), recorded as a set of permutations of the real line. -/
def H : Set (Equiv.Perm ℝ) :=
  {f | StrictMono f ∧ ∃ B : Finset ℝ, (∀ x ∈ B, Allowed x) ∧
    ∀ x : ℝ, x ∉ B → ∃ a b c d : ℚ, a*d - b*c = 1 ∧
      ∀ y : ℝ, y ∉ B → (∀ z ∈ B, x < z ↔ y < z) →
        (c : ℝ)*y + d ≠ 0 ∧ f y = ((a : ℝ)*y + b) / ((c : ℝ)*y + d)}

def changes {X : Type} (S : Set X) (g : Equiv.Perm X) : Set X :=
  {x | ¬ (x ∈ S ↔ g x ∈ S)}

/-- Property PW for this discrete group. -/
def HasPW : Prop :=
  ∃ (X : Type) (ρ : H → Equiv.Perm X) (S : Set X),
    (∀ f g h : H, h.val = f.val * g.val → ρ h = ρ f * ρ g) ∧
    (∀ f, (changes S (ρ f)).Finite) ∧
    ∀ n : ℕ, {f : H | (changes S (ρ f)).ncard ≤ n}.Finite

/-- The negative answer to the cubulation question for H(ℚ). -/
theorem main : ¬ HasPW := by
  sorry

end OMA.S_mo_404060
