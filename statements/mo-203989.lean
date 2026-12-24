import Mathlib

/-!
# First Chern class versus compactifying divisor in Ramanujam's surface

Source: https://mathoverflow.net/questions/203989
Asked by thedude54.

For the normal crossings compactification of Ramanujam's surface, does every
class A with positive intersection with the boundary have boundary intersection
strictly greater than the evaluation of the first Chern class of the surface on A?

The sentence about resolving D to obtain X' and D' is read as the standard
minimal embedded resolution with reduced boundary. For this choice of X' and D',
see Seidel and Smith, The symplectic topology of Ramanujam's surface, §5,
Figure 2, https://arxiv.org/abs/math/0411601. The cubic and conic meet with
multiplicities one and five. The first blowup is at their transverse meeting
point, giving F₁ as in the question. Its exceptional curve is outside the
boundary components. Resolving the cusp then takes three blowups, and
resolving the order-five tangency takes five.

The phrase 'classes A in H₂(X′)' is read as all integral homology classes.
We use the full blowup basis, in the order H, E, C₁, C₂, C₃, T₁, ..., T₅.
Here H is the pullback of the line class, and E, Cᵢ, Tᵢ are the total transforms
of the exceptional classes over the transverse point, the cusp, and the
tangency, respectively, in blowup order. The intersection matrix has square
one on H and minus one on each exceptional class, with all mixed entries zero.

The reduced boundary D′ consists of the strict transforms of the cubic, the
conic, and the eight exceptional curves over the cusp and the tangency.
The cubic has class 3H − E − 2C₁ − C₂ − C₃ − ∑ Tᵢ, and the conic has
class 2H − E − ∑ Tᵢ. The strict exceptional classes above the cusp are
C₁ − C₂ − C₃, C₂ − C₃, and C₃. Above the tangency they are Tᵢ − Tᵢ₊₁
for i < 5, and T₅. Their sum with the cubic and conic gives the boundary
vector below. The Poincaré dual of c₁(TX′) has line coefficient 3 and
coefficient −1 on each total exceptional class by the point blowup formula.

Numerical controls compared the boundary pairing with the sum of the
individual component pairings. For H, E, C₁, and C₃ the pairs
(A · D′, c₁(X′)[A]) were (5, 3), (2, 1), (1, 1), and (2, 1).
For each of the ten boundary components the Chern evaluation also agreed
with two plus the self-intersection, by adjunction for a smooth rational curve.
-/

namespace OMA.S_mo_203989

abbrev HomologyClass := Fin 10 → ℤ

def intersection (A B : HomologyClass) : ℤ :=
  A 0 * B 0 - ∑ i : Fin 9, A i.succ * B i.succ

def boundaryClass : HomologyClass :=
  ![5, -2, -1, -1, -2, -1, -2, -2, -2, -2]

def firstChernDual : HomologyClass :=
  ![3, -1, -1, -1, -1, -1, -1, -1, -1, -1]

theorem main : ∀ A : HomologyClass,
    0 < intersection A boundaryClass →
    intersection A boundaryClass > intersection A firstChernDual := by
  sorry

end OMA.S_mo_203989
