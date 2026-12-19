import Mathlib

/-!
# Row-basis stabilizers of binary linear codes

Source: https://mathoverflow.net/questions/151567
Credit: @AlexxRussell

The columns of a full-row-rank generator matrix are vectors in `𝔽₂^k`.
An invertible change of coordinates gives another ordered generator basis.
For a uniformly permuted set of columns, the nonzero coordinates in an
ordered column basis give the precedence constraints for its pivot positions.
-/

namespace Mo151567

abbrev Vec (k : ℕ) := Fin k → ZMod 2
abbrev CoordinateChange (k : ℕ) := Vec k ≃ₗ[ZMod 2] Vec k

noncomputable instance (k : ℕ) : Fintype (CoordinateChange k) := by
  letI : Finite (CoordinateChange k) := Finite.of_injective
    (fun e : CoordinateChange k => (e : Vec k → Vec k))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  exact Fintype.ofFinite _

def rowAct {k : ℕ} (s : Equiv.Perm (Fin k)) (v : Vec k) : Vec k := fun i => v (s.symm i)

noncomputable def actualOrder {k n : ℕ} (M : Fin n → Vec k) : ℕ :=
  Nat.card {sq : Equiv.Perm (Fin k) × Equiv.Perm (Fin n) //
    ∀ j, M (sq.2 j) = rowAct sq.1 (M j)}

noncomputable def fiberSize {k n : ℕ} (M : Fin n → Vec k) (v : Vec k) : ℕ :=
  Nat.card {j : Fin n // M j = v}

noncomputable def columnOrder {k n : ℕ} (M : Fin n → Vec k) : ℕ :=
  (∑ s : Equiv.Perm (Fin k),
    if ∀ v, fiberSize M (rowAct s v) = fiberSize M v then 1 else 0) *
    ∏ v : Vec k, (fiberSize M v).factorial

abbrev Frame {k n : ℕ} (M : Fin n → Vec k) :=
  {b : Fin k → Fin n // LinearIndependent (ZMod 2) (M ∘ b) ∧
    Submodule.span (ZMod 2) (Set.range (M ∘ b)) = ⊤}

noncomputable instance {k n : ℕ} (M : Fin n → Vec k) : Fintype (Frame M) := Fintype.ofFinite _

noncomputable def coordinates {k n : ℕ} {M : Fin n → Vec k} (b : Frame M) :
    CoordinateChange k :=
  (Module.Basis.mk b.2.1 (le_of_eq b.2.2.symm)).equiv (Pi.basisFun (ZMod 2) (Fin k)) (Equiv.refl _)

abbrev matrixOf {k n : ℕ} (M : Fin n → Vec k) : Matrix (Fin k) (Fin n) (ZMod 2) := fun i j => M j i

noncomputable def compatible {k n : ℕ} {M : Fin n → Vec k}
    (b : Frame M) (p : Equiv.Perm (Fin n)) : Prop :=
  StrictMono (p.symm ∘ b.val) ∧
    ∀ j i, coordinates b (M j) i ≠ 0 → p.symm (b.val i) ≤ p.symm j

noncomputable def weight {k n : ℕ} {M : Fin n → Vec k} (b : Frame M) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin n) // compatible b p}

noncomputable def chartOrder {k n : ℕ} {M : Fin n → Vec k} (b : Frame M) : ℕ :=
  columnOrder (coordinates b ∘ M)

noncomputable def reducedOrder {k n : ℕ} (M : Fin n → Vec k) (p : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact ∑ e : CoordinateChange k,
    if (matrixOf (e ∘ M ∘ p)).IsReducedRowEchelon then actualOrder (e ∘ M ∘ p) else 0

end Mo151567

namespace OMA.S_mo_151567

open Mo151567

/-- The exact maximum over generator bases and the count of column permutations
for each stabilizer order. Dividing the counts and the first moment by `n!`
gives the distribution and expectation for a uniform column permutation. -/
theorem main : ∀ (k n : ℕ) (M : Fin n → Vec k),
    Submodule.span (ZMod 2) (Set.range M) = ⊤ →
    ((Finset.univ : Finset (CoordinateChange k)).sup (fun e => actualOrder (e ∘ M)) =
      (Finset.univ : Finset (CoordinateChange k)).sup (fun e => columnOrder (e ∘ M))) ∧
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).sup (reducedOrder M) =
      (Finset.univ : Finset (Frame M)).sup (fun b => if weight b = 0 then 0 else chartOrder b)) ∧
    (∀ p : Equiv.Perm (Fin n), ∃! e : CoordinateChange k,
      (matrixOf (e ∘ M ∘ p)).IsReducedRowEchelon) ∧
    (∀ r : ℕ, Nat.card {p : Equiv.Perm (Fin n) // reducedOrder M p = r} =
      ∑ b : Frame M, if chartOrder b = r then weight b else 0) ∧
    (∑ p : Equiv.Perm (Fin n), reducedOrder M p) = ∑ b : Frame M, weight b * chartOrder b := by
  sorry

end OMA.S_mo_151567
