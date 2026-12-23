import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.List.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# All degrees of the circle-coefficient cohomology of E₈
Source: https://mathoverflow.net/questions/268509/cohomology-of-lie-group-e-8-e-g-hde-8-mathbbr-mathbbz
Credit: @Cameron-Lyons

We take option (i), ordinary cohomology of the compact group manifold.
The same answer applies to the complex group by deformation retraction.

We use cellular cohomology in elementary divisor coordinates. Here
are the external topological inputs, with no circle coefficients.
Duan, arXiv:2307.13904, Theorem B(v), gives the rational ranks and
the fact that all torsion is killed by 30. Duan and Zhao,
arXiv:0903.4501, §1, give the three mod-p Poincaré polynomials.

Indeed a finite free integral cellular complex splits, up to chain
homotopy, into isolated copies of ℤ and pairs ℤ → ℤ of differential
2, 3 or 5. Use Smith reduction on boundaries inside cycles, split
the free images and separate coprime factors by adding or deleting
contractible unit pairs. The singletons give the rational ranks.
Each p-pair starting in cochain degree d adds exactly one to the
mod-p ranks in degrees d and d+1 and contributes nothing over the
other fields. This is precisely the condition 'Compatible' below.

With ℝ/ℤ coefficients the cocycles are arbitrary on singletons
and incoming targets, and killed by p on outgoing p-sources.
Coboundaries come by multiplication on incoming pairs. We use the
actual quotient of these additive groups. The proof determines
the unique compatible multiplicities and gives the answer by
polynomials involving no division or subtraction of coefficients.
-/

namespace OMA.S_mo_268509

open Function Polynomial
open scoped Classical BigOperators Polynomial

noncomputable section

abbrev Poly := Polynomial ℕ
abbrev Block := ℕ × ℕ

def oddFactors : List ℕ → Poly
  | [] => 1
  | d :: ds => (1 + X ^ d) * oddFactors ds

/-- A block (w,k) means a generator of degree w and a truncated
generator of degree w+1 with allowed exponents 0 through k. -/
def ladder (w k : ℕ) : Poly := ∑ j ∈ Finset.range k, X ^ ((w+1) * j)
def rationalBlock (a : Block) : Poly := 1 + X ^ (a.1 + (a.1+1) * a.2)
def modularBlock (a : Block) : Poly := (1 + X ^ a.1) * ladder a.1 (a.2+1)
def shortBlock (a : Block) : Poly := X ^ a.1 * ladder a.1 a.2

def factors (f : Block → Poly) : List Block → Poly
  | [] => 1
  | a :: as => f a * factors f as

def peeled : List Block → Poly
  | [] => 0
  | a :: as => shortBlock a * factors rationalBlock as + modularBlock a * peeled as

structure Data where
  common : List ℕ
  blocks : List Block

def atTwo : Data := ⟨[3,15,23,27], [(5,7),(9,3),(17,1),(29,1)]⟩
def atThree : Data := ⟨[3,15,27,35,39,47], [(7,2),(19,2)]⟩
def atFive : Data := ⟨[3,15,23,27,35,39,47], [(11,4)]⟩

def betti : Poly := oddFactors [3,15,23,27,35,39,47,59]
def fieldSeries (a : Data) := oddFactors a.common * factors modularBlock a.blocks
def answer (a : Data) := oddFactors a.common * peeled a.blocks

structure Counts where
  two : Poly
  three : Poly
  five : Poly

def Compatible (m : Counts) : Prop :=
  fieldSeries atTwo = betti + (1 + X) * m.two ∧
  fieldSeries atThree = betti + (1 + X) * m.three ∧
  fieldSeries atFive = betti + (1 + X) * m.five

def solutionCounts : Counts := ⟨answer atTwo, answer atThree, answer atFive⟩

abbrev T := UnitAddCircle
abbrev Vec (G : Type) (r : ℕ) := Fin r → G
def killed (p : ℕ) : AddSubgroup T := (p • AddMonoidHom.id T).ker
abbrev Firsts (m : Counts) (d : ℕ) :=
  Vec T (betti.coeff d) × Vec ↥(killed 2) (m.two.coeff d) ×
  Vec ↥(killed 3) (m.three.coeff d) × Vec ↥(killed 5) (m.five.coeff d)

def previous (f : Poly) : ℕ → ℕ
  | 0 => 0
  | d+1 => f.coeff d
abbrev Lasts (m : Counts) (d : ℕ) :=
  Vec T (previous m.two d) × Vec T (previous m.three d) × Vec T (previous m.five d)

abbrev Cycles (m : Counts) (d : ℕ) := Firsts m d × Lasts m d

def coboundary (m : Counts) (d : ℕ) : Lasts m d →+ Cycles m d where
  toFun v := (0, (2 : ℕ) • v.1, (3 : ℕ) • v.2.1, (5 : ℕ) • v.2.2)
  map_zero' := by simp
  map_add' v w := by simp [smul_add]

abbrev Cohomology (m : Counts) (d : ℕ) := Cycles m d ⧸ (coboundary m d).range

abbrev Result (d : ℕ) :=
  Vec T (betti.coeff d) × Vec (ZMod 2) ((answer atTwo).coeff d) ×
  Vec (ZMod 3) ((answer atThree).coeff d) × Vec (ZMod 5) ((answer atFive).coeff d)

def gaps : List ℕ := [1,2,4,6,13,16,231,234,241,243,244,246,247]

theorem main :
    Compatible solutionCounts ∧
    (∀ m, Compatible m → m = solutionCounts ∧
      ∀ d, Nonempty (Cohomology m d ≃+ Result d)) ∧
    ∀ d, Nontrivial (Result d) ↔ d ≤ 248 ∧ d ∉ gaps := by
  sorry

end

end OMA.S_mo_268509
