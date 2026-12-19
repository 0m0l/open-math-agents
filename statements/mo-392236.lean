import Mathlib

namespace OMA.S_mo_392236

def degree {n m : ℕ} (a b : Fin m → Fin n) (rev : Fin m → Bool) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => (if rev e then b e else a e) = v).card

def linearDegree {n m : ℕ} (a b : Fin m → Fin n) (z : Fin m → ℕ) (v : Fin n) : ℕ :=
  ∑ e, ((if a e = v then 1-z e else 0) + (if b e = v then z e else 0))

theorem main : ∀ (n m : ℕ) (a b : Fin m → Fin n) (r : ℕ),
    (∃ rev : Fin m → Bool, ∀ v w, degree a b rev v ≤ degree a b rev w + r) ↔
    ∃ (z : Fin m → ℕ) (lo hi : ℕ), (∀ e, z e ≤ 1) ∧ lo ≤ hi ∧ hi - lo ≤ r ∧
      ∀ v, lo ≤ linearDegree a b z v ∧ linearDegree a b z v ≤ hi := by sorry

end OMA.S_mo_392236
