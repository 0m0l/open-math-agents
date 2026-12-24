import Mathlib

/-!
# The canonical representation of the Drinfeld curve

Source: Lucas Laurent and Bernhard Koeck, The canonical representation of the Drinfeld curve,
Section 2 (the action of G = SL_2(F_q) on C) and the proof of the Lemma on local
parameters at the start of Section 3.
https://arxiv.org/abs/2108.05286
Credit: @pankajarm

Setting of the paper: F a field of characteristic p, q = p^r, and the Drinfeld curve C is the
zero locus of X Y^q - X^q Y - Z^(q+1) in the projective plane.

What is stated (two explicit facts the paper verifies):
1. (Section 2) For g = [[a, b], [c, d]] in SL_2(F_q), the map
   [x : y : z] to [a x + b y : c x + d y : z] sends points of C to points of C, so
   G = SL_2(F_q) acts on C. An element of F lies in F_q exactly when it is fixed by the
   q-th power map, which is how membership in F_q is written below.
2. (Proof of the Lemma on local parameters) For two points (x0, y0) and (x, y) of the affine curve
   x y^q - x^q y = 1 one has
   (x - x0) y0^q - x0^q (y - y0) = y (x - x0)^q - x (y - y0)^q.
Reading choices: the paper takes F algebraically closed; both identities hold over any field
of characteristic p, so no closedness is assumed (this only makes the statement more general).
Projective points are represented by any coordinate triple; the claim is checked on triples.
Asks left out: the main decomposition theorem of the canonical representation.
How it is settled: proved in the proof file, using additivity of the q-th power map.
-/

namespace OMA.S_arxiv_2108_05286

theorem main :
    (∀ (F : Type) [Field F] (p r : ℕ) [Fact p.Prime] [CharP F p] (a b c d x y z : F),
      a ^ p ^ r = a → b ^ p ^ r = b → c ^ p ^ r = c → d ^ p ^ r = d →
      a * d - b * c = 1 →
      x * y ^ p ^ r - x ^ p ^ r * y - z ^ (p ^ r + 1) = 0 →
      (a * x + b * y) * (c * x + d * y) ^ p ^ r - (a * x + b * y) ^ p ^ r * (c * x + d * y)
        - z ^ (p ^ r + 1) = 0) ∧
    (∀ (F : Type) [Field F] (p r : ℕ) [Fact p.Prime] [CharP F p] (x0 y0 x y : F),
      x0 * y0 ^ p ^ r - x0 ^ p ^ r * y0 = 1 →
      x * y ^ p ^ r - x ^ p ^ r * y = 1 →
      (x - x0) * y0 ^ p ^ r - x0 ^ p ^ r * (y - y0)
        = y * (x - x0) ^ p ^ r - x * (y - y0) ^ p ^ r) := by
  sorry

end OMA.S_arxiv_2108_05286
