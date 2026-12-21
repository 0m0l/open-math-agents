import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Resolution width after polynomial-size definitional extensions

Source https://mathoverflow.net/questions/511155
Credit @deepqntm

A formula on $n$ variables is a finite set of clauses, each with at most three
distinct literals. Its variable indices are exactly $0,\ldots,n-1$. An extension is a list of
binary OR gates on signed literals. Each gate introduces a fresh variable and
adds the three clauses expressing equivalence to its inputs. This is the usual
extension rule of extended resolution. Signed inputs allow arbitrary Boolean
circuits to be expressed gate by gate, with a polynomial number of definitions.
References to earlier variables make each extension conservative.

Width counts literals per clause in a resolution derivation, with weakening
allowed. Derivations may be represented as trees because sharing lines does not
change the minimum width. Super-logarithmic means that, for every family of
extensions with a single polynomial bound on gate count, every positive real
multiple of $\log n$ is eventually below the refutation width.
-/

namespace OMA.S_mo_511155

open Filter

abbrev Literal := ℕ × Bool
abbrev Clause := Finset Literal
abbrev Formula := Finset Clause

def complement (l : Literal) : Literal :=
  (l.1, !l.2)

def Satisfies (valuation : ℕ → Bool) (formula : Formula) : Prop :=
  ∀ clause ∈ formula, ∃ l ∈ clause, valuation l.1 = l.2

structure Extension (n : ℕ) where
  gates : List (Literal × Literal)
  earlier : ∀ i : Fin gates.length,
    gates[i].1.1 < n + i.val ∧ gates[i].2.1 < n + i.val

def Extension.clauses {n : ℕ} (ext : Extension n) : Formula :=
  Finset.univ.biUnion fun i : Fin ext.gates.length ↦
    let a := ext.gates[i].1
    let b := ext.gates[i].2
    let output : Literal := (n + i.val, true)
    {{complement output, a, b}, {output, complement a}, {output, complement b}}

def resolvent (v : ℕ) (a b : Clause) : Clause :=
  (a.erase (v, true)) ∪ (b.erase (v, false))

inductive DerivesAtWidth (formula : Formula) (width : ℕ) : Clause → Prop where
  | input {a : Clause} (ha : a ∈ formula) (bound : a.card ≤ width) :
      DerivesAtWidth formula width a
  | resolve {a b : Clause} (v : ℕ) (pos : (v, true) ∈ a) (neg : (v, false) ∈ b)
      (ha : DerivesAtWidth formula width a) (hb : DerivesAtWidth formula width b)
      (bound : (resolvent v a b).card ≤ width) :
      DerivesAtWidth formula width (resolvent v a b)
  | weaken {a b : Clause} (ha : DerivesAtWidth formula width a)
      (subset : a ⊆ b) (bound : b.card ≤ width) :
      DerivesAtWidth formula width b

theorem main :
    ∃ F : ℕ → Formula,
      (∀ n, (∀ a ∈ F n, a.card ≤ 3 ∧ ∀ l ∈ a, l.1 < n) ∧
        (∀ v < n, ∃ a ∈ F n, ∃ l ∈ a, l.1 = v) ∧
        ¬ ∃ valuation, Satisfies valuation (F n)) ∧
      ∀ ext : (n : ℕ) → Extension n,
        (∃ c d : ℕ, ∀ n, (ext n).gates.length ≤ c * (n + 1) ^ d) →
        ∀ C : ℝ, 0 < C →
          ∀ᶠ n : ℕ in atTop, ∀ w : ℕ, (w : ℝ) ≤ C * Real.log (n : ℝ) →
            ¬ DerivesAtWidth (F n ∪ (ext n).clauses) w ∅ := by
  sorry

end OMA.S_mo_511155
