import Mathlib

namespace OMA.S_mo_401998

def compositions (k : ℕ) : Finset (List ℕ) := match k with
  | 0 => {[]}
  | j+1 => (Finset.range (j+1)).attach.biUnion fun t =>
      (compositions t.val).image (List.cons (j+1-t.val))
termination_by k
decreasing_by exact Finset.mem_range.mp t.property

def risingProduct (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: tail => n.ascFactorial (3*r) * risingProduct (n+3*r-1) tail

noncomputable def table (α : ℂ) (n k : ℕ) : ℂ := match k with
  | 0 => 1
  | j+1 => ∑ t ∈ (Finset.range (j+1)).attach,
      α ^ (j-t.val) * (n.ascFactorial (3*(j+1-t.val)) : ℂ) *
        table α (n+3*(j+1-t.val)-1) t.val
termination_by k
decreasing_by exact Finset.mem_range.mp t.property

theorem main : ∀ (n k : ℕ) (a : ℂ), a ≠ -1 →
    (∑ rs ∈ compositions k, (-(a/(1+a))) ^ (k-rs.length) * (risingProduct n rs : ℂ)) =
      table (-(a/(1+a))) n k := by sorry

end OMA.S_mo_401998
