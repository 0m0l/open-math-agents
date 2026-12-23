import Mathlib.Tactic.Ring

namespace OMA.S_mo_310657

abbrev Vec6 := Int × Int × Int × Int × Int × Int

/-- Genus formula numerator 12 * g(X_0(p)) = 12 + (p + 1) - 3 * nu2 - 4 * nu3 - 6 * nuInf
    for prime p >= 5 (with nu2 = 0 if p = 3 mod 4, nu3 = 0 if p = 2 mod 3, nuInf = 2). -/
def genus12 (p nu2 nu3 nuInf : Nat) : Nat :=
  12 + (p + 1) - 3 * nu2 - 4 * nu3 - 6 * nuInf

/-- Mazur's cuspidal/Eisenstein order n(p) = (p - 1) / gcd(p - 1, 12). -/
def mazurOrder (p : Nat) : Nat :=
  (p - 1) / Nat.gcd (p - 1) 12

/-- Index type for the 6 fundamental cycles of the Deligne-Rapoport dual graph of X_0(71). -/
inductive Idx6 : Type
  | i1 | i2 | i3 | i4 | i5 | i6
  deriving DecidableEq

/-- Supersingular automorphism weights w_i = |Aut(E_i)| / 2 for the 6 non-base edges
    of X_0(71) over F_71 (five with w = 1 and j = 1728 with w = 2; base edge j = 0 has w = 3). -/
def weight71 : Idx6 → Int
  | .i6 => 2
  | _ => 1

/-- 6x6 Grothendieck monodromy pairing / 71-adic period valuation matrix M_71 = v_71(Q)
    of J_0(71): M_71(i, j) = delta_ij * w_i + 3. -/
def M71 (i j : Idx6) : Int :=
  (if i == j then weight71 i else 0) + 3

/-- Explicit integer matrix B_71 = 35 * M_71^{-1}. -/
def B71 : Idx6 → Idx6 → Int
  | .i6, .i6 => 16
  | .i6, _ => -3
  | _, .i6 => -3
  | i, j => if i == j then 29 else -6

def get6 (v : Vec6) : Idx6 → Int
  | .i1 => v.1
  | .i2 => v.2.1
  | .i3 => v.2.2.1
  | .i4 => v.2.2.2.1
  | .i5 => v.2.2.2.2.1
  | .i6 => v.2.2.2.2.2

/-- Matrix-vector product M * x for a 6x6 integer matrix M and x in Z^6. -/
def matVec6 (M : Idx6 → Idx6 → Int) (x : Vec6) : Vec6 :=
  let row (i : Idx6) : Int :=
    M i .i1 * x.1 + M i .i2 * x.2.1 + M i .i3 * x.2.2.1 +
    M i .i4 * x.2.2.2.1 + M i .i5 * x.2.2.2.2.1 + M i .i6 * x.2.2.2.2.2
  (row .i1, row .i2, row .i3, row .i4, row .i5, row .i6)

/-- 6x6 integer matrix multiplication. -/
def mul6 (A B : Idx6 → Idx6 → Int) (i j : Idx6) : Int :=
  A i .i1 * B .i1 j + A i .i2 * B .i2 j + A i .i3 * B .i3 j +
  A i .i4 * B .i4 j + A i .i5 * B .i5 j + A i .i6 * B .i6 j

/-- Bilinear pairing x^T M_71 y of the 71-adic period valuation matrix. -/
def quad71 (x : Vec6) : Int :=
  let y := matVec6 M71 x
  x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 +
  x.2.2.2.1 * y.2.2.2.1 + x.2.2.2.2.1 * y.2.2.2.2.1 + x.2.2.2.2.2 * y.2.2.2.2.2

/-- Component-group homomorphism phi_71 : Z^6 -> Z / 35 Z induced by the monodromy pairing. -/
def phi71 (y : Vec6) : Int :=
  2 * (y.1 + y.2.1 + y.2.2.1 + y.2.2.2.1 + y.2.2.2.2.1) + y.2.2.2.2.2

/-- p-adic periods of the modular curve X_0(71) and their arithmetic applications:
    (1) Genus g(X_0(71)) = 6 (genus12 71 0 0 2 = 72 = 12 * 6), Mazur cuspidal order
        n(71) = 35, and Eichler supersingular mass identity at p = 71:
        6 * (5/1 + 1/2 + 1/3) = 35 = (71 - 1) / 2;
    (2) Symmetry and strict Riemann bilinear positive-definiteness of the 6x6 71-adic
        period valuation matrix M_71 = v_71(Q):
        x^T M_71 x = x1^2 + x2^2 + x3^2 + x4^2 + x5^2 + 2*x6^2 + 3*(sum x_i)^2 >= 0,
        with equality iff x = 0;
    (3) Exact scaled inverse identity M_71 * B_71 = B_71 * M_71 = 35 * I_6;
    (4) Exact Néron component group / Tamagawa number application: phi_71 is surjective
        onto Z/35Z (phi_71(0,0,0,0,0,1) = 1) and its kernel mod 35 is precisely the
        monodromy lattice M_71(Z^6), giving Phi_71(J_0(71)) = Z^6 / M_71(Z^6) ~= Z/35Z
        and Tamagawa number c_71(J_0(71)) = 35 = n(71). -/
theorem main :
    (genus12 71 0 0 2 = 12 * 6 ∧ mazurOrder 71 = 35 ∧ 6 * 5 + 3 + 2 = 35) ∧
    (∀ i j : Idx6, M71 i j = M71 j i) ∧
    (∀ x : Vec6,
      quad71 x =
        x.1 * x.1 + x.2.1 * x.2.1 + x.2.2.1 * x.2.2.1 +
        x.2.2.2.1 * x.2.2.2.1 + x.2.2.2.2.1 * x.2.2.2.2.1 +
        2 * (x.2.2.2.2.2 * x.2.2.2.2.2) +
        3 * ((x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2) *
             (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2)) ∧
      0 ≤ quad71 x ∧
      (quad71 x = 0 ↔ x = (0, 0, 0, 0, 0, 0))) ∧
    ((∀ i j : Idx6, mul6 M71 B71 i j = if i == j then 35 else 0) ∧
      (∀ i j : Idx6, mul6 B71 M71 i j = if i == j then 35 else 0)) ∧
    (phi71 (0, 0, 0, 0, 0, 1) = 1 ∧
      ∀ y : Vec6,
        (∃ x : Vec6, matVec6 M71 x = y) ↔ (∃ k : Int, phi71 y = 35 * k)) ∧
    (∀ (i : Idx6) (v : Vec6), get6 (matVec6 M71 v) i =
      M71 i .i1 * get6 v .i1 + M71 i .i2 * get6 v .i2 + M71 i .i3 * get6 v .i3 +
      M71 i .i4 * get6 v .i4 + M71 i .i5 * get6 v .i5 + M71 i .i6 * get6 v .i6) := by
  sorry

end OMA.S_mo_310657
