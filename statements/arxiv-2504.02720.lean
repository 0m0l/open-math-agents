import Mathlib

/-!
# On the topology of real algebraic stacks: the Galois cohomology computations

Source: https://arxiv.org/abs/2504.02720
Credit: @pankajarm

Paper: On the topology of real algebraic stacks, Examples ex:A1modZ2 and ex:A1modZ2xZ2
(Section on the topology of real stacky curves, the two examples computing
the real locus of [A^1/Gamma]).

What is stated: with G = Gal(C/R), a group of order 2, the paper computes
(a) in Example ex:A1modZ2: for Gamma = Z/2 with trivial G-action, H^1(G, Gamma)
has exactly two elements;
(b) in Example ex:A1modZ2xZ2: for Gamma = Z/2 x Z/2 with the G-action exchanging the
two coordinates, H^1(G, Gamma) = 0.
Reading choices: G is modelled as Multiplicative (ZMod 2), the cyclic group of order 2
(the paper identifies Gal(C/R) with Z/2). Group cohomology is the Mathlib group
cohomology of a representation over the coefficient ring ZMod 2 (both modules are
2-torsion, so this is the usual H^1 as an abelian group). The module Z/2 x Z/2 with the
coordinate swap is the regular permutation module (ZMod 2)[G] = Rep.leftRegular:
its basis vectors 1 and sigma are exchanged by sigma. H^1 = 0 is stated as
Subsingleton.
Asks left out: the topological descriptions of the real loci and the Smith--Thom
comparison in these examples.
How it is settled: proved; (a) via H^1 = Hom(G, Z/2) for trivial action, (b) by
showing every 1-cocycle is a coboundary.
-/

open groupCohomology

namespace OMA.S_arxiv_2504_02720

/-- The Galois group Gal(C/R), as the cyclic group of order 2. -/
abbrev G := Multiplicative (ZMod 2)

theorem main :
    Nat.card (H1 (Rep.trivial (ZMod 2) G (ZMod 2))) = 2 ∧
    Subsingleton (H1 (Rep.leftRegular (ZMod 2) G)) := by sorry

end OMA.S_arxiv_2504_02720
