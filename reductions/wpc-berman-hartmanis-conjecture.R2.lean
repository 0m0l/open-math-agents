import OMAStatements.S_wpc_berman_hartmanis_conjecture

-- Reduction wpc-berman-hartmanis-conjecture.R2 of the Berman-Hartmanis conjecture:
-- the isomorphism theorem for one-to-one, length-increasing, p-invertible reductions,
-- plus the open core that NP-complete languages are equivalent under such reductions.

/-!
Berman and Hartmanis (1977) prove their isomorphism conjecture for paddable languages in
two steps (Theorems 3.4 and 3.2 in Agrawal's survey, The Isomorphism Conjecture for NP).
First, every many-one reduction into a paddable language is upgraded to a one-to-one,
length-increasing, p-invertible reduction. Second, two such mutual reductions are combined,
by a polynomial-time version of Myhill's back-and-forth argument, into a p-isomorphism.
Reduction R1 keeps the two steps together behind the paddability hypothesis. This
reduction separates the second step, the purely structural theorem, from the open core,
which no longer mentions padding at all.

A reduction `f` from `A` to `B` is one-to-one, length-increasing and p-invertible when `f`
is polynomial-time computable, `x ∈ A ↔ f x ∈ B`, `|x| < |f x|`, and `f` has a
polynomial-time left inverse `g` (`g (f x) = x`). This is the standard notion: the left
inverse also decides the range of `f`, since `y` lies in the range exactly when
`f (g y) = y`.

* H1 (open core): any two NP-complete languages are equivalent under one-to-one,
  length-increasing, p-invertible reductions. This is equivalent to the conjecture. If the
  conjecture holds, every NP-complete language is p-isomorphic to a paddable version of
  SAT, so it is paddable itself, and a reduction `r` from `A` to a paddable `L` gives the
  reduction `x ↦ pad (r x, x)` of the required kind, inverted by `unpad` followed by the
  second projection. In particular H1 follows from R1.H1. Like the conjecture, H1
  implies P ≠ NP: if P = NP, the singleton `{[]}` and the infinite language of strings
  starting with `true` are both NP-complete, but no one-to-one reduction sends the second
  into the first.
* H2 (known, Berman-Hartmanis 1977, Theorem 3.2 in the survey): languages which reduce to
  each other by one-to-one, length-increasing, p-invertible reductions are p-isomorphic.
  Starting from `x`, alternately apply the left inverses of `g` and `f` while the current
  string lies in the range; the lengths strictly decrease, so the chain stops after at
  most `|x|` steps, and `x` is sent by `f` or by the inverse of `g` according to whether
  the chain ends on the `A` side or on the `B` side.

main extracts the mutual reductions between two NP-complete languages from H1 and applies
H2.
-/

namespace OMA.R_wpc_berman_hartmanis_conjecture_R2

open OMA.S_wpc_berman_hartmanis_conjecture

/-- The open core: any two NP-complete languages are equivalent under one-to-one,
length-increasing reductions with a polynomial-time left inverse. -/
def H1 : Prop :=
  ∀ A B : Set Bits, NPComplete A → NPComplete B →
    ∃ f g : Bits → Bits, poly id id f ∧ poly id id g ∧ (∀ x : Bits, g (f x) = x) ∧
      (∀ x : Bits, x.length < (f x).length) ∧ ∀ x : Bits, x ∈ A ↔ f x ∈ B

/-- The isomorphism theorem of Berman and Hartmanis (1977): mutual one-to-one,
length-increasing, p-invertible reductions give a polynomial-time isomorphism. -/
def H2 : Prop :=
  ∀ A B : Set Bits,
    (∃ f g : Bits → Bits, poly id id f ∧ poly id id g ∧ (∀ x : Bits, g (f x) = x) ∧
      (∀ x : Bits, x.length < (f x).length) ∧ ∀ x : Bits, x ∈ A ↔ f x ∈ B) →
    (∃ f g : Bits → Bits, poly id id f ∧ poly id id g ∧ (∀ x : Bits, g (f x) = x) ∧
      (∀ x : Bits, x.length < (f x).length) ∧ ∀ x : Bits, x ∈ B ↔ f x ∈ A) →
    ∃ e : Bits ≃ Bits, poly id id e ∧ poly id id e.symm ∧ ∀ x : Bits, x ∈ A ↔ e x ∈ B

theorem main : H1 → H2 → type_of% @OMA.S_wpc_berman_hartmanis_conjecture.main := by
  intro h1 h2 A B hA hB
  exact h2 A B (h1 A B hA hB) (h1 B A hB hA)

end OMA.R_wpc_berman_hartmanis_conjecture_R2
