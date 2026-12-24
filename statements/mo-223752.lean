import Mathlib.Init

/-!
# Ramification under the quadratic plane Cremona involution

Source: https://mathoverflow.net/questions/223752

Over C take L=X+Y+Z and C=XY+YZ+ZX. RatFun5 records exponents of
X,Y,Z,L,C in homogeneous quotients of degree zero. Substitution [YZ:XZ:XY]
takes those five forms to YZ,XZ,XY,C,XYZL, respectively. The theorem computes
the change from the three components X,Z,L to the two Y,C and back, as well
as an unchanged example. The first part treats monomial blowup charts.

The encoding uses the standard tame symbol for (f,g): restrict f^ord(g)/g^ord(f)
to the divisor (the sign is a square). Away from these five curves both entries
are units. On each rational curve a function is a square exactly when every
order is even. On X=0 the conic restricts to YZ, and similarly for Y,Z.
On L the three coordinates have distinct zeros and the conic has two more
simple zeros. On the conic each coordinate cuts out two coordinate vertices,
and L cuts out two other distinct points. These orders explain the parity
tests below. The formal calculation is in these divisor coordinates and does
not require a general factorization theorem.
-/

namespace OMA.S_mo_223752

def tameExp (a b c d p q r s : Int) : Int :=
  (a * r + b * s) * (c * p + d * q) - (c * r + d * s) * (a * p + b * q)

def TameRamified (m : Nat) (a b c d p q r s : Int) : Prop :=
  ¬ (Int.ofNat m ∣ tameExp a b c d p q r s)

def Part1TameSymbolAndBlowup : Prop :=
  (∀ a b c d p q r s : Int, p * s - q * r = 1 →
    tameExp a b c d p q r s = b * c - a * d) ∧
  (∀ (m : Nat) (c d : Int), ¬ TameRamified m 0 0 c d 1 1 0 1) ∧
  (∀ (m : Nat) (a b : Int), ¬ TameRamified m a b 0 0 1 1 0 1) ∧
  (∀ (m : Nat) (p q r s : Int), 2 ≤ m → p * s - q * r = 1 →
    TameRamified m 1 0 0 1 p q r s) ∧
  (∀ (m : Nat) (a b c d p q r s : Int), p * s - q * r = 1 →
    Int.ofNat m ∣ (a * d - b * c) → ¬ TameRamified m a b c d p q r s)

inductive P2Div where
  | LX
  | LY
  | LZ
  | Line
  | Conic
  deriving DecidableEq

def allP2Divs : List P2Div :=
  [.LX, .LY, .LZ, .Line, .Conic]

structure RatFun5 where
  eX : Int
  eY : Int
  eZ : Int
  eL : Int
  eC : Int

def RatFun5.deg (h : RatFun5) : Int :=
  h.eX + h.eY + h.eZ + h.eL + 2 * h.eC

def RatFun5.val (h : RatFun5) : P2Div → Int
  | .LX => h.eX
  | .LY => h.eY
  | .LZ => h.eZ
  | .Line => h.eL
  | .Conic => h.eC

def cremonaPullbackFun (h : RatFun5) : RatFun5 :=
  { eX := h.eY + h.eZ + h.eC
    eY := h.eX + h.eZ + h.eC
    eZ := h.eX + h.eY + h.eC
    eL := h.eC
    eC := h.eL }

structure QuatSymP2 where
  f : RatFun5
  g : RatFun5

def cremonaPullbackSym (ξ : QuatSymP2) : QuatSymP2 :=
  ⟨cremonaPullbackFun ξ.f, cremonaPullbackFun ξ.g⟩

def tameQuotientFun (ξ : QuatSymP2) (D : P2Div) : RatFun5 :=
  let vf := ξ.f.val D
  let vg := ξ.g.val D
  { eX := vg * ξ.f.eX - vf * ξ.g.eX
    eY := vg * ξ.f.eY - vf * ξ.g.eY
    eZ := vg * ξ.f.eZ - vf * ξ.g.eZ
    eL := vg * ξ.f.eL - vf * ξ.g.eL
    eC := vg * ξ.f.eC - vf * ξ.g.eC }

def isOddInt (n : Int) : Bool :=
  decide (n % 2 ≠ 0)

def symRamifiedAt (ξ : QuatSymP2) (D : P2Div) : Bool :=
  let q := tameQuotientFun ξ D
  match D with
  | .LX => isOddInt (q.eY + q.eC) || isOddInt (q.eZ + q.eC) || isOddInt q.eL
  | .LY => isOddInt (q.eX + q.eC) || isOddInt (q.eZ + q.eC) || isOddInt q.eL
  | .LZ => isOddInt (q.eX + q.eC) || isOddInt (q.eY + q.eC) || isOddInt q.eL
  | .Line => isOddInt q.eX || isOddInt q.eY || isOddInt q.eZ || isOddInt q.eC
  | .Conic => isOddInt (q.eY + q.eZ) || isOddInt (q.eX + q.eZ) ||
              isOddInt (q.eX + q.eY) || isOddInt q.eL

def symRamCount (ξ : QuatSymP2) : Nat :=
  (allP2Divs.filter (symRamifiedAt ξ)).length

def xi1 : QuatSymP2 :=
  ⟨⟨1, 0, -1, 0, 0⟩, ⟨0, 1, -1, 0, 0⟩⟩

def xi2 : QuatSymP2 :=
  ⟨⟨1, 0, -1, 0, 0⟩, ⟨0, 0, -1, 1, 0⟩⟩

def Part2CremonaRamificationChange : Prop :=

  (∀ h : RatFun5, h.deg = 0 →
    (cremonaPullbackFun h).deg = 0 ∧ cremonaPullbackFun (cremonaPullbackFun h) = h) ∧

  (xi1.f.deg = 0 ∧ xi1.g.deg = 0 ∧ xi2.f.deg = 0 ∧ xi2.g.deg = 0) ∧

  (∀ D : P2Div, symRamifiedAt xi1 D = symRamifiedAt (cremonaPullbackSym xi1) D) ∧
  (symRamCount xi1 = 3 ∧ symRamCount (cremonaPullbackSym xi1) = 3) ∧

  (symRamCount xi2 = 3 ∧
   symRamCount (cremonaPullbackSym xi2) = 2 ∧
   symRamCount (cremonaPullbackSym xi2) < symRamCount xi2) ∧
  (∀ D : P2Div, symRamifiedAt xi2 D = true ↔ (D = .LX ∨ D = .LZ ∨ D = .Line)) ∧
  (∀ D : P2Div, symRamifiedAt (cremonaPullbackSym xi2) D = true ↔ (D = .LY ∨ D = .Conic)) ∧

  (cremonaPullbackSym (cremonaPullbackSym xi2) = xi2 ∧
   symRamCount (cremonaPullbackSym xi2) < symRamCount (cremonaPullbackSym (cremonaPullbackSym xi2)))

theorem main : Part1TameSymbolAndBlowup ∧ Part2CremonaRamificationChange := by
  sorry

end OMA.S_mo_223752
