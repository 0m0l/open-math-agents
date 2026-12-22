import Mathlib

/-!
# The pre-metric groups of the toric code, double semion and three fermion categories

Source: https://arxiv.org/abs/2609.20153, Examples eg:Introducing TC, eg:Introducing DS,
eg:Introducing TF and the Example right after them (Sean Sanford, "On the Mext groups of
sVec_R and sVec_H").

The paper presents three pointed braided fusion categories as C((Z/2)^2, q) for a quadratic
form q on G = (Z/2)^2 with values in ℂ:
* toric code TC: q(a) = -1 for exactly one a, and q = 1 on the other three elements; Gauss sum
  τ(TC) = 2;
* double semion DS: q(σ) = i, q(σ̄) = -i, q(σσ̄) = 1 (and q(0) = 1); τ(DS) = 2;
* three fermion TF: q(a) = -1 for the three nontrivial a (and q(0) = 1); τ(TF) = -2;
and the next Example says TC has three bosons and one fermion, DS two bosons and two semions,
TF three fermions and one boson (a simple object of twist 1, -1, ±i is a boson, fermion, semion).

Stated here about these pre-metric groups (the categories are not formalized): G is
`ZMod 2 × ZMod 2`, written additively, the Gauss sum is τ = Σ_{x ∈ G} q(x), and for TC the
element with q = -1 is taken to be (1,1) (with a = 0 the form would not be a quadratic form);
for DS, σ = (1,0) and σ̄ = (0,1). For each of the three forms q:
(a) q is a nondegenerate quadratic form: q(-x) = q(x), q(0) = 1, the associated
    b(x,y) = q(x+y)/(q(x) q(y)) is multiplicative in each variable, and for every x ≠ 0 there is
    y with b(x,y) ≠ 1;
(b) the Gauss sums are 2, 2, -2;
(c) the numbers of x with q(x) = 1, with q(x) = -1, and with q(x) = ±i are (3,1,0) for TC,
    (2,0,2) for DS and (1,3,0) for TF.

Credit: @yhay81

Not stated: the abstract's question on the Mext groups of sVec_R and sVec_H, and the
equivalence between pre-metric groups and pointed braided fusion categories.
-/

namespace OMA.S_arxiv_2609_20153

/-- The toric code form. -/
noncomputable def qTC (x : ZMod 2 × ZMod 2) : ℂ := if x = (1, 1) then -1 else 1

/-- The double semion form. -/
noncomputable def qDS (x : ZMod 2 × ZMod 2) : ℂ :=
  if x = (1, 0) then Complex.I else if x = (0, 1) then -Complex.I else 1

/-- The three fermion form. -/
noncomputable def qTF (x : ZMod 2 × ZMod 2) : ℂ := if x = 0 then 1 else -1

/-- The bicharacter b(x, y) = q(x+y) / (q(x) q(y)). -/
noncomputable def bil (q : ZMod 2 × ZMod 2 → ℂ) (x y : ZMod 2 × ZMod 2) : ℂ :=
  q (x + y) / (q x * q y)

/-- q is a nondegenerate quadratic form on G with values in ℂ. -/
def IsNondegQuadratic (q : ZMod 2 × ZMod 2 → ℂ) : Prop :=
  q 0 = 1 ∧ (∀ x, q (-x) = q x) ∧
    (∀ x y z, bil q (x + y) z = bil q x z * bil q y z) ∧
    (∀ x y z, bil q x (y + z) = bil q x y * bil q x z) ∧
    (∀ x, x ≠ 0 → ∃ y, bil q x y ≠ 1)

/-- (number of bosons, number of fermions, number of semions). -/
noncomputable def counts (q : ZMod 2 × ZMod 2 → ℂ) : ℕ × ℕ × ℕ := by
  classical
  exact ((Finset.univ.filter fun x => q x = 1).card, (Finset.univ.filter fun x => q x = -1).card,
    (Finset.univ.filter fun x => q x = Complex.I ∨ q x = -Complex.I).card)

theorem main :
    (IsNondegQuadratic qTC ∧ ∑ x, qTC x = 2 ∧ counts qTC = (3, 1, 0)) ∧
    (IsNondegQuadratic qDS ∧ ∑ x, qDS x = 2 ∧ counts qDS = (2, 0, 2)) ∧
    (IsNondegQuadratic qTF ∧ ∑ x, qTF x = -2 ∧ counts qTF = (1, 3, 0)) := by
  sorry

end OMA.S_arxiv_2609_20153
