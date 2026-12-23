import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Comparing the Segre classes of a cone and its abelian hull

Source: https://mathoverflow.net/questions/386822
Credit: @Cameron-Lyons

We use the projective bundle presentation of the Chow calculation. The
geometric inputs and a sharpness example on a smooth scheme are explained
in the proof. The general formula is the shadow identity of Aluffi.

Write E for the vector bundle of vectors, so A¹ is its dual. For rank r
use the variable X = c₁(O(1)) on the space of lines P(E ⊕ 1). The monic
relation D has degree r+1 and coefficients 1, c₁(E), ..., cᵣ(E), 0 in
descending order. F is any polynomial representing the pushed-forward
fundamental cycle of P(C ⊕ 1). Reduction modulo D and extraction of
coefficient r are the projective bundle formula for pushforward. Thus
seg D r N F is Fulton's sum through exponent N−1, while F = 1 gives
the Segre class of the bundle. D divides X^N for sufficiently large N
by dimension. No finiteness condition is needed for the tail identity.

The refinement concerns flat hypersurface cones of degree d at least
two. In splitting variables e for E and with l the first Chern class of
the line twisting the equation, the projective completion has class
d X + l. The discriminant is computed by pushing the top class of the
first jet bundle on P(E). The extra X is the class of P(E) in P(E ⊕ 1).
We give an exact comparison for two equations, and the optimal integral
factor for vanishing discriminant classes. The last calculation takes
place in degrees zero and one modulo the universal discriminant degree.
-/

noncomputable section
namespace OMA.S_mo_386822
open Polynomial

variable {R : Type} [CommRing R]

def push (D : R[X]) (r : ℕ) (F : R[X]) : R := (F %ₘ D).coeff r

def shadow (D F : R[X]) : R := (F %ₘ D).eval 1

def seg (D : R[X]) (r N : ℕ) (F : R[X]) : R :=
  ∑ j ∈ Finset.range N, push D r (X ^ j * F)

def lin (a b : R) : R[X] := C a * X + C b

def splitPoly (a : R) (e : List R) : R[X] := (e.map (lin a)).prod

def relation (e : List R) : R[X] := X * splitPoly 1 e

def hyperSeg (D : R[X]) (r N d : ℕ) (l : R) : R := seg D r N (lin d l)

def disc (e : List R) (d : ℕ) (l : R) : R :=
  push (relation e) e.length (X * splitPoly (↑(d - 1) : R) (e.map (l - ·)))

def delta (r d : ℕ) : ℕ := r * (d - 1) ^ (r - 1)

abbrev PicModel (n : ℕ) := TrivSqZeroExt (ZMod n) (ZMod n)

def hyperplane (n : ℕ) : PicModel n := TrivSqZeroExt.inr 1

theorem main :
    (∀ (R : Type) [CommRing R] [Nontrivial R] (r N : ℕ) (D F : R[X]),
      D.Monic → D.natDegree = r + 1 →
      (D.eval 1 * seg D r N F + shadow D (X ^ N * F) = shadow D F) ∧
      (D ∣ X ^ N →
        D.eval 1 * seg D r N 1 = 1 ∧
        seg D r N F = shadow D F * seg D r N 1 ∧
        (F.natDegree ≤ r → seg D r N F = F.eval 1 * seg D r N 1))) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R] (e : List R) (d N : ℕ) (l u : R),
      2 ≤ e.length → 2 ≤ d → relation e ∣ X ^ N →
      let r := e.length
      let D := relation e
      let S := hyperSeg D r N d
      S l = ((d : R) + l) * seg D r N 1 ∧
      disc e d l = ((↑(d - 1) : R) ^ (r - 1)) * ((r : R) * l - (d : R) * e.sum) ∧
      (delta r d : R) * (S l - S u) =
        (disc e d l - disc e d u) * seg D r N 1) ∧
    (∀ r d : ℕ, 2 ≤ r → 2 ≤ d →
      let n := delta r d
      let e := List.replicate r (0 : PicModel n)
      let h := hyperplane n
      let S := hyperSeg (relation e) r (r + 1) d
      h * h = 0 ∧ disc e d h = 0 ∧ disc e d 0 = 0 ∧
        ∀ k : ℕ, (k : PicModel n) * (S h - S 0) = 0 ↔ n ∣ k) := by
  sorry

end OMA.S_mo_386822
