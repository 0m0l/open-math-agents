import Mathlib

/-!
# Convergence of all four BCH series does not imply associativity

Source: https://mathoverflow.net/questions/427087

The nonabelian factor is the complex affine Lie algebra. Coordinates are
translation and dilation, respectively. Its bracket is
`[(u,d), (v,e)] = (d*v-e*u, 0)`. We take the direct product with the abelian
Banach space of bounded complex sequences.

The matrix of a letter acts on the first two coordinates by its adjoint
action and sends the last basis vector to the letter. Thus a product of
letter matrices, applied to that basis vector, is the right-nested bracket
of the word. The coefficient of degree `n` in the `k`th power of the
exponential product minus the identity is the sum of the words with `k`
nonempty blocks and total degree `n`, with the factorial weights in the
question. Division by `n` supplies the remaining inner denominator.
For fixed `k` the block expansion is absolutely summable, by the scalar
exponential majorant from the norms of the two letter matrices. The
outer sum keeps the original order in `k`.
-/

namespace OMA.S_mo_427087

open PowerSeries

noncomputable section

abbrev Affine := ℂ × ℂ
abbrev Abelian := BoundedContinuousFunction ℕ ℂ
abbrev Banach := Affine × Abelian

/-- The commutator bracket of the two-dimensional upper triangular affine algebra. -/
def affineBracket (x y : Affine) : Affine :=
  (x.2 * y.1 - y.2 * x.1, 0)

/-- The operator implementing one letter of a right-nested bracket. -/
def letter (x : Affine) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x.2, -x.1, x.1; 0, 0, x.2; 0, 0, 0]

def scalarExp (d : ℂ) : PowerSeries ℂ :=
  rescale d (PowerSeries.exp ℂ)

def integratedExp (d : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else d ^ (n - 1) / (n.factorial : ℂ)

/-- The formal exponential of the letter operator times `X`. -/
def letterExp (x : Affine) : Matrix (Fin 3) (Fin 3) (PowerSeries ℂ) :=
  !![scalarExp x.2, -(C x.1) * integratedExp x.2, C x.1 * X;
     0, 1, C x.2 * X;
     0, 0, 1]

def delta (x y : Affine) : Matrix (Fin 3) (Fin 3) (PowerSeries ℂ) :=
  letterExp x * letterExp y - 1

def degreeTerm (x y : Affine) (k : ℕ) (i : Fin 3) (n : ℕ) : ℂ :=
  (delta x y ^ (k + 1)) i 2 |> fun p => coeff (n + 1) p / (n + 1 : ℂ)

def outerTerm (x y : Affine) (k : ℕ) (i : Fin 3) : ℂ :=
  ((-1 : ℂ) ^ k / (k + 1 : ℂ)) * ∑' n : ℕ, degreeTerm x y k i n

/-- Both bracket coordinates have all the inner sums and the outer sum. -/
def HasAffineBCH (x y z : Affine) : Prop :=
  (∀ k, Summable (degreeTerm x y k 0)) ∧
  (∀ k, Summable (degreeTerm x y k 1)) ∧
  HasSum (fun k => outerTerm x y k 0) z.1 ∧
  HasSum (fun k => outerTerm x y k 1) z.2

/-- The abelian coordinate of BCH is ordinary addition. -/
def HasBCH (x y z : Banach) : Prop :=
  HasAffineBCH x.1 y.1 z.1 ∧ z.2 = x.2 + y.2

theorem main :
    ∀ a b c ab bc lhs rhs : Banach,
      HasBCH a b ab → HasBCH b c bc →
      HasBCH ab c lhs → HasBCH a bc rhs → lhs = rhs := by
  sorry

end

end OMA.S_mo_427087
