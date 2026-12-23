import Mathlib

/-!
# The discriminant-four Humbert equation over the ground field

Source: https://mathoverflow.net/questions/111479
Equation and normalization: https://www.cecm.sfu.ca/~nbruin/splitigusa/
Formalization: @manolosake

The question asks for an example over a field. We take the ground field to be
the rationals. A monic squarefree sextic gives a smooth genus-two curve with
rational points at infinity. In characteristic zero a degree-two elliptic
quotient is equivalent to a rational nonhyperelliptic involution. The deck
transformation below is written on the actual affine model, with its lift
on the y-coordinate. The trace-zero and square conditions make the
transformation have order two upstairs. The rational point gives a rational
point on the genus-one quotient.

The coefficients of a binary form are listed in increasing X-degree.
The normalized transvectants are those of Clebsch. We convert first to the
Igusa-Clebsch invariants and then to the Igusa invariants used in split2x2.m.
-/

namespace OMA.S_mo_111479

def binarySextic (f : List ℚ) (x z : ℚ) : ℚ :=
  f.getD 6 0*x^6 + f.getD 5 0*x^5*z + f.getD 4 0*x^4*z^2 +
  f.getD 3 0*x^3*z^3 + f.getD 2 0*x^2*z^4 + f.getD 1 0*x*z^5 + f.getD 0 0*z^6

/-- Coefficients of the kth normalized transvectant, for input degrees m,n. -/
def trans (m n k : ℕ) (f g : List ℚ) : List ℚ :=
  let scale : ℚ := ((m-k).factorial * (n-k).factorial : ℕ) / ((m.factorial*n.factorial : ℕ) : ℚ)
  (List.range (m+n-2*k+1)).map fun h => scale *
    ((List.range (m+1)).map fun i =>
      let j := h+k-i
      if i ≤ h+k ∧ j ≤ n then
        f.getD i 0 * g.getD j 0 * ((List.range (k+1)).map fun r =>
          (-1:ℚ)^r * k.choose r * i.descFactorial (k-r) * (m-i).descFactorial r *
          j.descFactorial r * (n-j).descFactorial (k-r)).sum
      else 0).sum

def clebsch (f : List ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let i := trans 6 6 4 f f
  let delta := trans 4 4 2 i i
  let y₁ := trans 6 4 4 f i
  let y₂ := trans 4 2 2 i y₁
  let y₃ := trans 4 2 2 i y₂
  ((trans 6 6 6 f f).getD 0 0, (trans 4 4 4 i i).getD 0 0,
   (trans 4 4 4 i delta).getD 0 0, (trans 2 2 2 y₃ y₁).getD 0 0)

def igusaOfClebsch (A B C D : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let I₂ := -120*A
  let I₄ := -720*A^2+6750*B
  let I₆ := 8640*A^3-108000*A*B+202500*C
  let I₁₀ := -62208*A^5+972000*A^3*B+1620000*A^2*C-3037500*A*B^2-6075000*B*C-4556250*D
  let J₂ := I₂/8
  let J₄ := (4*J₂^2-I₄)/96
  let J₆ := (8*J₂^3-160*J₂*J₄-I₆)/576
  (J₂, J₄, J₆, I₁₀/4096)

def humbertFour (i1 i2 i3 : ℚ) : ℚ :=
  768*i1^7 + 64*i1^6*i2 - 6912*i1^6 + 6336*i1^5*i2 + 786432*i1^5*i3 + 347328*i1^5
  + 1152*i1^4*i2^2 + 25488*i1^4*i2 + 665321472*i1^4*i3 - 1492992*i1^4 +
  48*i1^3*i2^3 + 12672*i1^3*i2^2 + 144506880*i1^3*i2*i3 + 1244160*i1^3*i2 -
  9210101760*i1^3*i3 + 35831808*i1^3 + 3672*i1^2*i2^3 + 7372800*i1^2*i2^2*i3 +
  362880*i1^2*i2^2 - 2600239104*i1^2*i2*i3 + 8957952*i1^2*i2 +
  1962934272000*i1^2*i3^2 - 8408530944*i1^2*i3 + 324*i1*i2^4 + 31104*i1*i2^3 -
  218972160*i1*i2^2*i3 + 746496*i1*i2^2 + 188743680000*i1*i2*i3^2 -
  828112896*i1*i2*i3 - 271790899200*i1*i3^2 + 9*i2^5 + 864*i2^4 - 5529600*i2^3*i3
  + 20736*i2^3 - 10616832*i2^2*i3 - 226492416000*i2*i3^2 + 1288490188800000*i3^3 -
  5283615080448*i3^2

/-- J₁₀ is the scaled sextic discriminant. This chart also requires J₂ ≠ 0. -/
def onHumbertFour (f : List ℚ) : Prop :=
  let (A,B,C,D) := clebsch f
  let (J₂,J₄,J₆,J₁₀) := igusaOfClebsch A B C D
  J₂ ≠ 0 ∧ J₁₀ ≠ 0 ∧
    humbertFour (144*J₄/J₂^2) (-1728*(J₂*J₄-3*J₆)/J₂^3) (486*J₁₀/J₂^5) = 0

/-- A nonhyperelliptic rational involution lifts x ↦ (ax+b)/(cx+d) by
y ↦ e y/(cx+d)³. The square of a nonscalar trace-zero matrix is (a²+bc)Id. -/
def hasEllipticInvolution (f : List ℚ) : Prop :=
  ∃ a b c d e : ℚ, a*d-b*c ≠ 0 ∧ (b ≠ 0 ∨ c ≠ 0 ∨ a ≠ d) ∧ a+d=0 ∧
    e^2=(a^2+b*c)^3 ∧ ∀ x z : ℚ,
      binarySextic f (a*x+b*z) (c*x+d*z) = e^2 * binarySextic f x z

theorem main : ∃ f : List ℚ, f.length=7 ∧ f.getD 6 0=1 ∧
    onHumbertFour f ∧ ¬hasEllipticInvolution f := by
  sorry

end OMA.S_mo_111479
