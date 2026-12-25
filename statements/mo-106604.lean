/-
Exceptional sheaves and rigidity of the double dual (Mukai's surface theorem vs higher dimensions)

Source: https://mathoverflow.net/questions/106604
Mukai proved that if F is a rigid (Ext^1(F, F) = 0) torsion-free sheaf on a
smooth projective surface S with |-K_S| != empty, then its double dual F^{**} is
also rigid (and simple if F is simple). The question asks whether an analogous
statement holds in higher dimension for an exceptional sheaf F
(Hom(F, F) = C, Ext^i(F, F) = 0 for all i > 0) when |-K_X| != empty.

We formalize the exact Mukai Euler-characteristic / Serre-duality mechanism on
surfaces and the exact higher-dimensional obstruction gap:
1. Mukai's surface rigidity theorem (from the exact sequence 0 -> F -> F^{**} -> T -> 0):
   On a smooth projective surface S of rank r >= 1 with 0-dimensional quotient
   T = F^{**}/F of length l = chi(T) >= 0:
   - Chern-character / Mukai-pairing shift:
       chi(F^{**}, F^{**}) = chi(F, F) + 2 * r * l
     (from v(F) = (r, c, a), v(F^{**}) = (r, c, a + l), chi(A,B) = -<v(A), v(B)>
      = 2 r a - c^2 + r^2 chi(O_S) shifted by +2 r l!).
   - Indeed, in Hirzebruch-Riemann-Roch on ANY surface S with td(S) = (1, -K_S/2, chi(O_S)),
     chi(A, B) = r_A r_B chi(O_S) - r_B c_1(A).(-K_S/2) + r_A c_1(B).(-K_S/2)
     + r_A ch_2(B) + r_B ch_2(A) - c_1(A).c_1(B), so replacing ch_2(F) by
     ch_2(F) + l shifts chi(F, F) by +2 * r * l!
   - Therefore, whenever F is simple (hom(F, F) = 1) and rigid (ext^1(F, F) = 0),
     F^{**} is simple (hom(F^{**}, F^{**}) = 1), and a nonzero section in
     H^0(S, -K_S) gives ext^2(F^{**}, F^{**}) <= ext^2(F, F) (and in fact
     ext^2(F^{**}, F^{**}) = 0 when K_S < 0, or ext^2(F^{**}, F^{**}) = 1 = ext^2(F, F)
     when K_S = 0):
       ext^1(F^{**}, F^{**}) = hom(F^{**}, F^{**}) + ext^2(F^{**}, F^{**}) - chi(F^{**}, F^{**})
                             = ext^2(F^{**}, F^{**}) - ext^2(F, F) - 2 * r * l <= 0,
     forcing ext^1(F^{**}, F^{**}) = 0 (F^{**} is rigid!) AND when K_S = 0 forcing
     l = 0 (so F is ALREADY locally free: F = F^{**}!).
2. Exceptionality implies rigidity and forces chi(F, F) = 1 on ANY dimension n:
   If hom(F, F) = 1 and ext^i(F, F) = 0 for all 1 <= i <= n, then the Euler
   characteristic sum_{i=0}^n (-1)^i ext^i(F, F) = 1.
3. Exact Mukai vector shift identity in dim 2 vs vanishing in dim 3:
   - In dim 2, ch(F^{**}) = (r, c_1, ch_2 + l) changes chi(F, F) by +2 r l
     (strictly positive whenever r >= 1 and l >= 1!).
   - In dim 3 with trivial canonical bundle (K_X = 0, Serre duality
     ext^i(E, E) = ext^{3-i}(E, E)), chi(E, E) = hom - ext^1 + ext^2 - ext^3 = 0
     AUTOMATICALLY for every sheaf E:
     (a) NO exceptional sheaf can exist on a smooth projective 3-fold with K_X = 0
         (since exceptionality gives chi(F, F) = 1 != 0!);
     (b) For a simple sheaf F with ext^1(F, F) = 0, Serre duality forces
         ext^2(F, F) = 0, ext^3(F, F) = 1, and chi(F^{**}, F^{**}) = chi(F, F) = 0
         gives only ext^1(F^{**}, F^{**}) = ext^2(F^{**}, F^{**}), NOT forcing
         ext^1(F^{**}, F^{**}) = 0!
   - Even for a smooth projective Fano/non-CY 3-fold with K_X != 0, adding a
     0-dimensional quotient T of length l (ch_3(T) = l) contributes
     r * l - r * l = 0 to the symmetric Euler characteristic
       chi(F^{**}, F^{**}) - chi(F, F) = r * l + (-1)^3 * r * l = 0,
     because in odd dimension n = 3 the dualized ch_3 term cancels!

Not formalized: existence of higher-dimensional exceptional non-locally-free
sheaves with non-rigid double dual on general varieties with |-K_X| != empty.

Conventions: sheaf ranks, lengths, and Ext dimensions are in N and Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_106604

/-- Hirzebruch-Riemann-Roch Euler characteristic chi(F, F) on a smooth surface
in terms of rank r, c1^2, ch2, and chi(O_S). -/
def hrrSurf (r c1sq ch2 chiO : ℤ) : ℤ :=
  r * r * chiO + 2 * r * ch2 - c1sq

/-- Symmetric HRR Euler characteristic chi(F, F) on a smooth 3-fold with
respect to a point-class shift ch_3 -> ch_3 + l (dual contributes (-1)^3 r l). -/
def chiShift3 (r l : ℤ) : ℤ :=
  r * l + (-1 : ℤ) ^ 3 * r * l

/-- Alternating Ext Euler characteristic sum_{i=0}^n (-1)^i e(i). -/
def extEuler (n : ℕ) (e : Fin (n + 1) → ℤ) : ℤ :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * e i

theorem main : (∀ (r c1sq ch2 chiO l : ℤ), hrrSurf r c1sq (ch2 + l) chiO = hrrSurf r c1sq ch2 chiO + 2 * r * l) ∧ (∀ (r l homF ext1F ext2F homDD ext1DD ext2DD : ℤ), 1 ≤ r → 0 ≤ l → homF = 1 → ext1F = 0 → homDD = 1 → 0 ≤ ext1DD → ext2DD ≤ ext2F → (homDD - ext1DD + ext2DD = (homF - ext1F + ext2F) + 2 * r * l) → ext1DD = 0 ∧ ext2DD = ext2F ∧ (r * l = 0 ∧ l = 0)) ∧ (∀ (n : ℕ) (e : Fin (n + 1) → ℤ), e ⟨0, by omega⟩ = 1 → (∀ i : Fin (n + 1), 1 ≤ i.val → e i = 0) → extEuler n e = 1) ∧ (∀ (e : Fin 4 → ℤ), e 0 = e 3 → e 1 = e 2 → extEuler 3 e = 0 ∧ ¬ (e 0 = 1 ∧ ∀ i : Fin 4, 1 ≤ i.val → e i = 0)) ∧ (∀ r l : ℤ, chiShift3 r l = 0 ∧ ∀ e : Fin 4 → ℤ, e 0 = 1 → e 3 = 1 → extEuler 3 e = 0 → e 1 = e 2) ∧ (∀ (r l : ℤ), 1 ≤ r → 1 ≤ l → 0 < 2 * r * l ∧ chiShift3 r l = 0) := by sorry

end OMA.S_mo_106604
