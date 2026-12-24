import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Contrapose
import Mathlib.Tactic.Tauto

/-!
# A boundary-fixed counterexample for every nonzero Hopf class
Source: https://mathoverflow.net/questions/155489/robust-invariants-of-a-solution-of-systems-of-equations
Credit: @Cameron-Lyons

No, already for k = 6, i = 4 and d = 3. We use the product
X = S² × D⁴, A = S² × S³. The target ℝ³ is the subspace of
imaginary quaternions. In the staircase triangulation of the
product of the boundary of a tetrahedron and one 4-simplex,
every simplex of dimension at most three projects to a proper
face of the second simplex. Thus A already contains that skeleton.
The first clause checks this in barycentric coordinates.

We use explicit coordinates for all the groups involved. Orient
π₃(S²) = ℤ by the Hopf fibration u ↦ u 𝐢 u*. On a unit quaternion,
a word in the input and its conjugate represents its signed number
of letters in π₃(S³) = ℤ. This uses the ordinary group law on
pointed maps to a topological group and the Hopf fibration isomorphism.
The restriction to each relative 4-cell is given by precisely that
word followed by the Hopf map. In product cells there is one such
4-cell for every vertex of the base. The dual class is read after
projection to S² by capping this 0-cochain with its fundamental
cycle. The proof header gives the cellular identification and
relates the example to Franek and Krčál on well groups.

For the zero set we supply an actual homeomorphism from S³. We
compute second homology on the boundaries of the 4-simplex and
3-simplex using alternating integral coefficients on oriented
faces. On the target there are no 3-chains, so equal homology
classes are equal cycles. Descends allows any based map on these
homology classes, in particular the map induced by inclusion
followed by projection. The conclusion excludes every such map.
The boundary data are held fixed and the perturbation is as
small as desired in uniform norm.
-/

namespace OMA.S_mo_155489

open Set Function
open scoped Classical Quaternion BigOperators Topology

noncomputable section

abbrev S2 := {x : ℍ // x.re = 0 ∧ ‖x‖ = 1}
abbrev S3 := {x : ℍ // ‖x‖ = 1}
abbrev D4 := {x : ℍ // ‖x‖ ≤ 1}
abbrev X := S2 × D4

def axis : ℍ := ⟨0,1,0,0⟩

def word : List Bool → ℍ → ℍ
  | [], _ => 1
  | b :: w, q => (if b then q else star q) * word w q

def degree : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then 1 else -1) + degree w

def hopf (q : ℍ) := q * axis * star q

def model (w : List Bool) (q : ℍ) := hopf (word w q)

def exponent (w : List Bool) := w.length * 2

def deformation (w : List Bool) (a : ℝ) (p : X) :=
  model w p.2.val - (a * (1 - ‖p.2.val‖ ^ exponent w)) • p.1.val

def roots (F : X → ℍ) := {p | F p = 0}

def hasBoundary (w : List Bool) (F : X → ℍ) :=
  ∀ p : X, ‖p.2.val‖ = 1 → F p = hopf (word w p.2.val) ∧ ‖F p‖ = 1

def projected {n : ℕ} (v : Fin n → Fin 5) (s : Fin n → ℝ) (j : Fin 5) :=
  ∑ i, if v i = j then s i else 0

abbrev Tri (n : ℕ) := Fin n → Fin n → Fin n → ℤ
abbrev Tet (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℤ

def cycle {n : ℕ} (z : Tri n) :=
  (∀ i j k, z i j k = -z j i k) ∧ (∀ i j k, z i j k = -z i k j) ∧
  ∀ i j, (∑ a, z a i j) = 0

def oriented {n : ℕ} (u : Tet n) :=
  (∀ a b c d, u a b c d = -u b a c d) ∧ (∀ a b c d, u a b c d = -u a c b d) ∧
  ∀ a b c d, u a b c d = -u a b d c

def boundary {n : ℕ} (u : Tet n) : Tri n := fun i j k => ∑ a, u a i j k

def Descends (L : Tri 5 → Tri 4) :=
  L 0 = 0 ∧ ∀ u : Tet 5, oriented u → L (boundary u) = L 0

/-- Oriented boundary of [0,1,2,3]. -/
def fundamental : Tri 4 := fun i j k =>
  match i.val,j.val,k.val with
  | 1,2,3 | 2,3,1 | 3,1,2 | 0,3,2 | 3,2,0 | 2,0,3
  | 0,1,3 | 1,3,0 | 3,0,1 | 0,2,1 | 2,1,0 | 1,0,2 => 1
  | 1,3,2 | 3,2,1 | 2,1,3 | 0,2,3 | 2,3,0 | 3,0,2
  | 0,3,1 | 3,1,0 | 1,0,3 | 0,1,2 | 1,2,0 | 2,0,1 => -1
  | _,_,_ => 0

def cap (c : Fin 4 → ℤ) : Tri 4 := fun i j k => c i * fundamental i j k

def dual (w : List Bool) : Tri 4 := cap (fun _ => degree w)

def misses (w : List Bool) :=
  cycle (dual w) ∧ dual w ≠ 0 ∧
    ∀ L, Descends L → ∀ z : Tri 5, cycle z → L z ≠ dual w

theorem main :
    (∀ n ≤ 4, ∀ v : Fin n → Fin 5, ∃ j, ∀ s, projected v s j = 0) ∧
    (∀ z : Tri 5, cycle z → ∃ u : Tet 5, oriented u ∧ boundary u = z) ∧
    (∀ m : ℤ, m ≠ 0 → ∃ w : List Bool, degree w = m ∧ misses w ∧
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, 0 < a ∧ a < ε ∧
        Continuous (deformation w a) ∧
        (∀ p : X, (deformation w a p).re = 0 ∧
          ‖deformation w a p - model w p.2.val‖ < ε) ∧
        hasBoundary w (deformation w a) ∧
        ∃ (r : ℝ) (e : S3 ≃ₜ roots (deformation w a)), 0 < r ∧ r < 1 ∧
          ∀ u, (e u).val.2.val = r • u.val ∧ (e u).val.1.val = model w u.val) := by
  sorry

end

end OMA.S_mo_155489

