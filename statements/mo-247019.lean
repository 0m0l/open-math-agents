import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Integer programming with binomial Gröbner bases versus rounding

Source: teller, MathOverflow 247019, "Integer programming and Groebner basis".
https://mathoverflow.net/questions/247019/integer-programming-and-groebner-basis

The question asks for complexity literature or comparisons with classical
integer programming, and singles out binomials in a follow-up. A direct
reference is Diego Cifuentes and Shmuel Onn, "On the Complexity of Toric
Ideals", https://arxiv.org/pdf/1902.01484 . Section 3, Corollary 3.5 (p. 7)
gives strong NP-hardness for computing even a non-reduced basis for the
orders studied there. Section 5, Theorem 5.2 and the procedure just after it
(pp. 11–12) treat membership and construction with structural parameters.
For the connection to test sets see Hoşten and Thomas, "Gröbner Bases and
Integer Programming", §2, doi:10.1017/CBO9780511565847.008.

Here is an independent, explicit comparison. In 4n+1 nonnegative integer
variables, maximize the shared variable y subject to
  xᵢ + zᵢ = bᵢ,   uᵢ + vᵢ = cᵢ,   xᵢ + uᵢ + m y = dᵢ.
There are 3n rows. On each fiber this objective is equivalent to minimizing
the sum of all xᵢ and uᵢ, a nonnegative monomial weight. The exponent of a
monomial is a Point. Binomials of the toric ideal correspond to distinct
points in the same fiber. Divides is ordinary monomial divisibility.

Any binomial Gröbner basis for an order refining the weight has a set of
leading exponents satisfying LeadCover. Indeed, in every relation with a
strict cost improvement the worse term is leading, hence divisible by a
basis lead. We even allow the covering leads themselves to come from ties.
We prove a lower bound of (m+1)^n distinct leads. This is sharp for strict
improvement tests: the exhibited set has this size, each member has a
strictly better partner, and all strict comparisons are covered. A full
term order may additionally require reductions between equal-cost terms.

In contrast, one Chvátal–Gomory cut y ≤ floor(dⱼ/m) from a tightest row
suffices. The theorem gives a closed formula for the solution and an exact
feasibility test for every right-hand side. It needs a minimum scan and a
coordinatewise split. Thus even with m = 1 the explicit basis output is
exponential in n. This compares explicit full-basis preprocessing with
direct optimization, and makes no lower bound claim for truncated bases or
for algorithms accessing the moves implicitly.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_247019

structure Point (n : ℕ) where
  x : Fin n → ℕ
  z : Fin n → ℕ
  u : Fin n → ℕ
  v : Fin n → ℕ
  y : ℕ

variable {n : ℕ}

def Feasible (m : ℕ) (b c d : Fin n → ℕ) (p : Point n) : Prop :=
  ∀ i, p.x i + p.z i = b i ∧ p.u i + p.v i = c i ∧
    p.x i + p.u i + m * p.y = d i

def SameFiber (m : ℕ) (p q : Point n) : Prop :=
  ∀ i, p.x i + p.z i = q.x i + q.z i ∧ p.u i + p.v i = q.u i + q.v i ∧
    p.x i + p.u i + m * p.y = q.x i + q.u i + m * q.y

def Divides (p q : Point n) : Prop :=
  p.y ≤ q.y ∧ ∀ i, p.x i ≤ q.x i ∧ p.z i ≤ q.z i ∧ p.u i ≤ q.u i ∧ p.v i ≤ q.v i

def LeadCover (m : ℕ) (G : Finset (Point n)) : Prop :=
  (∀ g ∈ G, ∃ h, SameFiber m g h ∧ g ≠ h) ∧
  ∀ p q, SameFiber m p q → p.y < q.y → ∃ g ∈ G, Divides g p

def fill (m : ℕ) (b c d : Fin n → ℕ) (k : ℕ) : Point n :=
  let r i := d i - m * k
  let x i := min (b i) (r i)
  let u i := r i - x i
  ⟨x, fun i => b i - x i, u, fun i => c i - u i, k⟩

theorem main :
    ∀ n m : ℕ, 0 < n → 0 < m →
    (∀ G : Finset (Point n), LeadCover m G → (m + 1)^n ≤ G.card) ∧
    (∃ G : Finset (Point n), LeadCover m G ∧ G.card = (m + 1)^n ∧
      ∀ g ∈ G, ∃ h, SameFiber m g h ∧ g.y < h.y) ∧
    (∀ b c d : Fin n → ℕ, ∃ j : Fin n, (∀ i, d j ≤ d i) ∧
      let k := d j / m
      (∀ p, Feasible m b c d p → p.y ≤ k) ∧
      ((∃ p, Feasible m b c d p) ↔ ∀ i, d i ≤ b i + c i + m * k) ∧
      ((∀ i, d i ≤ b i + c i + m * k) →
        Feasible m b c d (fill m b c d k) ∧ (fill m b c d k).y = k)) := by
  sorry

end OMA.S_mo_247019

