import Mathlib
/-! # The action of Steenrod squares on the indeterminate in Bullett-Macdonald identities
https://mathoverflow.net/questions/180636 -/
namespace OMA.S_mo_180636
abbrev R := MvPolynomial (Fin 2) (ZMod 2)
/-- On degree n input, in output degree n+k, instability permits these inner indices. -/
def terms (n k : ℕ) := (Finset.range (k+1)).filter (fun j => j ≤ n ∧ k-j ≤ n+j)
/-- c i j is any scalar coordinate of Sq^i Sq^j(x). -/
noncomputable def bm (n k : ℕ) (c : ℕ → ℕ → ZMod 2) (a b : R) :=
  ∑ j ∈ terms n k, (a^2+a*b)^(k-j) * (b^2)^j * MvPolynomial.C (c (k-j) j)
/-- Cartan acts on the inner parameter by t ↦ t(s+t); the inner output has degree n+j. -/
noncomputable def bj (n k : ℕ) (c : ℕ → ℕ → ZMod 2) (s t : R) :=
  ∑ j ∈ terms n k, (t*(s+t))^(n-j) * s^(n+j-(k-j)) * MvPolynomial.C (c (k-j) j)
theorem main : ∀ (n k : ℕ) (c : ℕ → ℕ → ZMod 2),
 let s : R := MvPolynomial.X 0
 let t : R := MvPolynomial.X 1
 (bm n k c s t = bm n k c t s) ↔ (bj n k c s t = bj n k c t s) := by sorry
end OMA.S_mo_180636
