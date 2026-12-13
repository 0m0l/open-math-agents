import Mathlib

/-!
# Pieri-type rule for Schur P-functions

Source and asker: https://mathoverflow.net/questions/337891, Matt Fayers
Credit: @evnsnclr

For every strict partition λ and every r ≥ 1, apply the linear operator d_r
from the question to P_λ. The result is the sum of P_μ over strict subpartitions
obtained by removing r nodes in distinct columns. The coefficient is 2 raised
to the number of runs of removed columns beginning after the first column.

The question starts with symmetric functions and the linear extension of
s_λ ↦ s_{λ/(1^r)}. We represent symmetric functions by their compatible
polynomials in every finite alphabet X, over ℚ as in Section 3.1 of
https://arxiv.org/abs/2003.07713. To apply d_r, use r additional
variables Y and extract the Schur coefficient of s_{(1^r)} in Y. Multiplication
by the Vandermonde ∏_{i<j}(Y_i - Y_j) followed by extraction of the monomial
with exponents (r, r-1, …, 1) selects exactly that coefficient by the alternant
formula. For an input s_λ, the Schur expansion on the split alphabet gives
s_{λ/(1^r)} in X, as specified in the first paragraph of the question.

For the question's P_λ of a strict partition, we use the marked shifted
tableaux definition in Section 3.1 of https://arxiv.org/abs/2003.07713.
A true mark denotes a primed letter. Each prime precedes its unprimed letter
and the diagonal is unprimed. The tableau uses ordinary Young diagram cells
as indices and adds the zero-based row index to the column index for the
shifted tableau comparisons.
For the question's removal condition and j(λ, μ), we use the ordinary
Young diagram columns. Columns are zero-based, so a run starting at a
column greater than zero contributes to j. The empty partition and an
empty sum are allowed, as in the sum over all strict subpartitions.

Proposition 3.6 of https://arxiv.org/abs/2003.07713 proves the identity,
as recorded at https://mathoverflow.net/posts/comments/1165993.
Not stated here: the literature question asks for references, and the
Hall–Littlewood generalization is separate from this explicit identity.

Numerical controls checked all partitions of size at most 7, alphabets X of
size 0 through 3, and 1 ≤ r ≤ |λ| + 1. On ordinary Schur polynomials the
alternant extraction agreed with the distinct-row removal sum in all 1140
cases. On the strict shapes it agreed with the weighted distinct-column sum
and with single-variable extraction in all 440 cases.
-/

namespace OMA.S_mo_337891

open MvPolynomial

abbrev PolynomialFamily := (n : ℕ) → MvPolynomial (Fin n) ℚ

def IsStrict (lam : YoungDiagram) : Prop :=
  lam.rowLens.Pairwise (· > ·)

def entryOrder {n : ℕ} (a : Fin n × Bool) : ℕ :=
  2 * a.1.val + if a.2 then 0 else 1

def IsShiftedTableau {lam : YoungDiagram} {n : ℕ} (T : ↥lam.cells → Fin n × Bool) : Prop :=
  (∀ a b, a.val.1 = b.val.1 → a.val.2 < b.val.2 →
    entryOrder (T a) ≤ entryOrder (T b) ∧ (T a = T b → (T a).2 = false)) ∧
  (∀ a b, a.val.1 < b.val.1 → a.val.1 + a.val.2 = b.val.1 + b.val.2 →
    entryOrder (T a) ≤ entryOrder (T b) ∧ (T a = T b → (T a).2 = true)) ∧
  (∀ a, a.val.2 = 0 → (T a).2 = false)

noncomputable def schurP (lam : YoungDiagram) : PolynomialFamily := by
  classical
  intro n
  exact ∑ T ∈ Finset.univ.filter (IsShiftedTableau (lam := lam) (n := n)),
    ∏ a : ↥lam.cells, X (T a).1

noncomputable def d (r : ℕ) (f : PolynomialFamily) : PolynomialFamily := by
  classical
  intro n
  let split := (finSumFinEquiv (m := n) (n := r)).symm.trans (Equiv.sumComm _ _)
  let polynomial := sumRingEquiv ℚ (Fin r) (Fin n) (rename split (f (n + r)))
  let vandermonde : MvPolynomial (Fin r) (MvPolynomial (Fin n) ℚ) :=
    ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (i < ·), (X i - X j)
  exact coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin r => r - i.val))
    (vandermonde * polynomial)

noncomputable def subdiagrams (lam : YoungDiagram) : Finset YoungDiagram := by
  classical
  let isDiagram (boxes : Finset (ℕ × ℕ)) := IsLowerSet (boxes : Set (ℕ × ℕ))
  let diagrams : Finset (Finset (ℕ × ℕ)) := lam.cells.powerset.filter isDiagram
  exact diagrams.attach.image fun (candidate : ↥diagrams) =>
    ⟨candidate.val, (Finset.mem_filter.mp candidate.property).2⟩

def removedColumns (lam μ : YoungDiagram) : Finset ℕ :=
  (lam.cells \ μ.cells).image Prod.snd

def stripStarts (lam μ : YoungDiagram) : ℕ :=
  ((removedColumns lam μ).filter (fun c => 0 < c ∧ c - 1 ∉ removedColumns lam μ)).card

noncomputable def horizontalRemovals (lam : YoungDiagram) (r : ℕ) : Finset YoungDiagram := by
  classical
  exact (subdiagrams lam).filter
    (fun μ => IsStrict μ ∧ (lam.cells \ μ.cells).card = r ∧ (removedColumns lam μ).card = r)

theorem main :
    ∀ (lam : YoungDiagram), IsStrict lam → ∀ r : ℕ, 1 ≤ r →
      d r (schurP lam) = fun n =>
        ∑ μ ∈ horizontalRemovals lam r, C ((2 : ℚ) ^ stripStarts lam μ) * schurP μ n := by
  sorry

end OMA.S_mo_337891
