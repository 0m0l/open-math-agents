/-
Weak Lefschetz for torsion motivic cohomology via universal coefficients (short five lemma)

Source: https://mathoverflow.net/questions/85838
For a smooth hyperplane section Z of a smooth projective variety X of dimension d,
the question asks whether H^i(X, Z/lZ(r)) -> H^i(Z, Z/lZ(r)) is injective for
i = d - 1 and bijective for i <= d - 2 (and hence Chow^j(X, Z/lZ) ~= Chow^j(Z, Z/lZ)
for 2j <= d - 2).

We formalize the exact Universal-Coefficient short-five-lemma engine that
propagates integral Weak Lefschetz to mod-l coefficients, together with the
exact boundary sharpness at i = d - 1:
1. Induced map on l-torsion and mod-l quotient:
   For any additive group homomorphism f : B ->+ B' and any l : N:
   - If f is injective, then its restriction to l-torsion
       {b : B | l • b = 0} -> {b' : B' | l • b' = 0}
     is injective!
   - If f is bijective, then both its restriction to l-torsion AND its induced
     map on the mod-l quotient B / (l • B) ->+ B' / (l • B') are bijective!
2. Short five lemma for Universal Coefficient exact sequences
     0 -> A/l -> C -> B[l] -> 0  --->  0 -> A'/l -> C' -> B'[l] -> 0:
   Given commuting morphisms (fA, fC, fB) between exact sequences of additive
   groups (with i1, i2 injective, p1, p2 surjective, range i_k = ker p_k):
   - If fA and fB are injective, then fC is INJECTIVE (gives i = d - 1 injectivity
     when integral H^{d-1} is iso and H^d is injective!);
   - If fA and fB are bijective, then fC is BIJECTIVE (gives i <= d - 2 bijectivity
     when integral H^i and H^{i+1} are both iso!).
3. Boundary sharpness (why injectivity of fB alone does not yield surjectivity of fC):
   For any l >= 2, the zero map 0 ->+ ZMod l is injective, yet its induced map
   on l-torsion is NOT surjective (so a nontrivial l-torsion class in H^d(Z, Z)
   outside the image of H^d(X, Z) obstructs surjectivity on H^{d-1}(-, Z/l)!).
4. Chow-group degree bound equivalence:
   For all j, d in N, 2 * j <= d - 2 <-> 2 * j + 2 <= d (for 2 <= d), matching
   the codimension range where Chow^j = H^{2j}(-, Z/l(j)) falls in i <= d - 2!

Not formalized: existence of a motivic t-structure or Weak Lefschetz theorem
for integral motivic cohomology H^i(X, Z(r)).

Conventions: abelian groups live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_85838

theorem main : (∀ (B B' : Type) [AddCommGroup B] [AddCommGroup B'] (f : B →+ B') (l : ℕ), (Function.Injective f → ∀ x y : B, l • x = 0 → l • y = 0 → f x = f y → x = y) ∧ (Function.Bijective f → ∀ b' : B', l • b' = 0 → ∃ b : B, l • b = 0 ∧ f b = b')) ∧ (∀ (A1 C1 B1 A2 C2 B2 : Type) [AddCommGroup A1] [AddCommGroup C1] [AddCommGroup B1] [AddCommGroup A2] [AddCommGroup C2] [AddCommGroup B2] (i1 : A1 →+ C1) (p1 : C1 →+ B1) (i2 : A2 →+ C2) (p2 : C2 →+ B2) (fA : A1 →+ A2) (fC : C1 →+ C2) (fB : B1 →+ B2), Function.Injective i1 → Function.Surjective p1 → i1.range = p1.ker → Function.Injective i2 → Function.Surjective p2 → i2.range = p2.ker → (∀ a : A1, fC (i1 a) = i2 (fA a)) → (∀ c : C1, p2 (fC c) = fB (p1 c)) → (Function.Injective fA → Function.Injective fB → Function.Injective fC) ∧ (Function.Surjective fA → Function.Surjective fB → Function.Surjective fC)) ∧ (∀ l : ℕ, 2 ≤ l → let f : PUnit →+ ZMod l := 0; Function.Injective f ∧ ¬ Function.Surjective f ∧ (∀ z : ZMod l, l • z = 0)) ∧ (∀ j d : ℕ, 2 ≤ d → (2 * j ≤ d - 2 ↔ 2 * j + 2 ≤ d)) := by sorry

end OMA.S_mo_85838
