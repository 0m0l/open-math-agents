import Mathlib

/-!
# Reaching a weight in a Demazure module

Source: https://mathoverflow.net/questions/373361
Background: M. Kashiwara, The crystal base and Littelmann's refined
Demazure character formula, Duke Math. J. 71 (1993), 839–858.
Credit: @asieke

Use the normal highest weight crystal B(λ) for a symmetrizable
Kac–Moody algebra. Its points in grade b count the dimension in
weight λ - ∑ bᵢ αᵢ. We need only the string data below. For color
i the sum of the two endpoint coordinates is
L i b = λ(hᵢ) + ∑_{j≠i} (-Aᵢⱼ) bⱼ.
It is monotone and independent of bᵢ. Each point outside the
highest vertex can be raised in some color. For each string
stem i x is its highest vertex.

Words denote Weyl group elements by the Demazure product. Starting
from the right, left multiply by a simple reflection if it increases
length. This convention works also for unreduced words. The crystal
of the associated Demazure module is obtained by the corresponding
string saturations, starting at the highest point. Indeed on a
descent the crystal is already saturated. We use Kashiwara's string
property: the intersection with a string is empty, its highest point,
or the whole string. In particular a saturation amounts to requiring
that the stem belong to the previous set.

For a target grade b choose a color i of largest coefficient, or
indeed any i, and list all other colors with positive coefficient
in any order w. The schedule i (w i)^d suffices, where d is the sum
of all coefficients except bᵢ. Its length bounds the Coxeter length.
Outside the positive cone the weight space is already zero.

The finite calculation below tests equality for any proposed word,
in particular any reduced word of a real root reflection. It also
exhibits strict failure for regular λ. In twisted affine type A₂^(2)
use Cartan rows (2,-1), (-4,2), named X = false and Y = true, with
both highest labels 1. The positive real root β = s_X s_Y α_X has
coordinates (3,4). Its reflection has word XYXYX, reduced since
the Coxeter exponent is infinite. It gives dimension 5 in weight
λ - β. The schedule YXYXYXY gives the full dimension 6.
-/

namespace OMA.S_mo_373361
open Finset

variable {I B : Type} [Fintype I] [DecidableEq I]

abbrev Grade (I : Type) := I → ℕ

structure Crystal (L : I → Grade I → ℕ) (B : Type) where
  gr : B → Grade I
  top : B
  stem : I → B → B
  origin : gr top = 0
  finite : ∀ b, Finite {x // gr x = b}
  up : ∀ x, x ≠ top → ∃ i, stem i x ≠ x
  fixed : ∀ i x, stem i (stem i x) = stem i x
  same : ∀ i x j, j ≠ i → gr (stem i x) j = gr x j
  lower : ∀ i x, gr (stem i x) i ≤ gr x i
  upper : ∀ i x, gr x i + gr (stem i x) i ≤ L i (gr x)
  unique : ∀ i x y, stem i x = stem i y → gr x i = gr y i → x = y
  complete : ∀ i x t, gr (stem i x) i ≤ t → t + gr (stem i x) i ≤ L i (gr x) →
    ∃ y, stem i y = stem i x ∧ gr y i = t
  constant : ∀ i b c, (∀ j, j ≠ i → b j = c j) → L i b = L i c
  monotone : ∀ i, Monotone (L i)

variable {L : I → Grade I → ℕ} (K : Crystal L B)

def demazure : List I → Set B
  | [] => {K.top}
  | i::w => {x | K.stem i x ∈ demazure w}

def Strings :=
  ∀ (w : List I) (i : I) (x : B), x ∈ demazure K w →
    K.stem i x ∈ demazure K w ∧
    (K.stem i x ≠ x → ∀ y, K.stem i y = K.stem i x → y ∈ demazure K w)

noncomputable def multiplicity (w : List I) (b : Grade I) :=
  Nat.card {x // x ∈ demazure K w ∧ K.gr x = b}

noncomputable def full (b : Grade I) := Nat.card {x // K.gr x = b}

def off (i : I) (b : Grade I) := ∑ j ∈ univ.erase i, b j

def schedule (i : I) (w : List I) : ℕ → List I
  | 0 => [i]
  | d+1 => i :: (w ++ schedule i w d)

def covered (i : I) (w : List I) (b : Grade I) :=
  ∀ j, j ≠ i → 0 < b j → j ∈ w

def bound (L : I → Grade I → ℕ) : List I → Grade I
  | [] => 0
  | i::w => Function.update (bound L w) i (L i (bound L w))

def count (L : I → Grade I → ℕ) : List I → Grade I → ℕ
  | [], b => if ∀ i, b i = 0 then 1 else 0
  | i::w, b =>
    let p := L i b
    let m := min (b i) (p - b i)
    if (∀ j, b j ≤ bound L (i::w) j) ∧ b i ≤ p then
      (∑ t ∈ range (m+1), count L w (Function.update b i t)) -
        ∑ t ∈ range m, count L w (Function.update b i (p-t))
    else 0

def twisted (i : Bool) (b : Grade Bool) :=
  if i then 1 + 4 * b false else 1 + b true

def beta (i : Bool) : ℕ := if i then 4 else 3

def reflWord := [false,true,false,true,false]

theorem main :
    (∀ {I B : Type} [Fintype I] [DecidableEq I]
      {L : I → Grade I → ℕ} (K : Crystal L B), Strings K →
      (∀ w b, multiplicity K w b = count L w b) ∧
      ∀ i w b, covered i w b →
        (schedule i w (off i b)).length = (w.length + 1) * off i b + 1 ∧
        (∀ x, K.gr x = b → x ∈ demazure K (schedule i w (off i b))) ∧
        full K b = count L (schedule i w (off i b)) b) ∧
    (count twisted reflWord beta = 5 ∧
      count twisted (schedule true [false] 3) beta = 6) ∧
    (∀ {B : Type} (K : Crystal twisted B), Strings K →
      multiplicity K reflWord beta = 5 ∧ full K beta = 6) := by
  sorry

end OMA.S_mo_373361
