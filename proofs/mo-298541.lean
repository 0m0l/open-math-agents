import OMAStatements.S_mo_298541
import Mathlib

open OMA.S_mo_298541 in
theorem OMA.solution : type_of% @OMA.S_mo_298541.main := by
  classical
  intro n rev
  have tms : twist n rev * twist n rev = 1 := by
    cases rev; simp [twist]; exact Equiv.ext fun i => by simp [twist, Equiv.Perm.mul_apply]
  have tiff (y : Equiv.Perm (Fin n)) : y⁻¹ = twist n rev * y * twist n rev ↔ Function.Involutive ⇑(y * twist n rev) := by
    rw [inv_eq_iff_mul_eq_one, show y * (twist n rev * y * twist n rev) = (y * twist n rev) * (y * twist n rev) by simp [mul_assoc]]
    exact ⟨fun h i => congrArg (fun p : Equiv.Perm (Fin n) => p i) h, fun h => Equiv.ext h⟩
  let sh : Twisted n rev ≃ {p : Equiv.Perm (Fin n) // Function.Involutive ⇑p} :=
    ⟨fun y => ⟨y.1 * twist n rev, (tiff _).1 y.2⟩,
     fun p => ⟨p.1 * twist n rev, (tiff _).2 (by rw [mul_assoc, tms, mul_one]; exact p.2)⟩,
     fun y => Subtype.ext (by change (y.1 * twist n rev) * twist n rev = y.1; rw [mul_assoc, tms, mul_one]),
     fun p => Subtype.ext (by change (p.1 * twist n rev) * twist n rev = p.1; rw [mul_assoc, tms, mul_one])⟩
  let mof (p : {p : Equiv.Perm (Fin n) // Function.Involutive ⇑p}) : Matching n :=
    ⟨⟨fun i j => i ≠ j ∧ p.1 i = j, ⟨fun i j hij => ⟨hij.1.symm, hij.2 ▸ p.2 i⟩⟩, ⟨fun _ h => h.1 rfl⟩⟩,
     fun _ _ _ hij hik => hij.2.symm.trans hik.2⟩
  let par (G : Matching n) (i : Fin n) : Fin n := if h : ∃ j, G.1.Adj i j then Classical.choose h else i
  have aip (G : Matching n) {i j : Fin n} : G.1.Adj i j ↔ i ≠ j ∧ par G i = j := by
    by_cases h : ∃ k, G.1.Adj i k
    · dsimp [par]; rw [dif_pos h]
      exact ⟨fun hij => ⟨hij.ne, G.2 (Classical.choose_spec h) hij⟩, fun ⟨_, e⟩ => e ▸ Classical.choose_spec h⟩
    · dsimp [par]; rw [dif_neg h]
      exact ⟨fun hij => (h ⟨j, hij⟩).elim, fun ⟨hne, heq⟩ => (hne heq).elim⟩
  have pinv (G : Matching n) : Function.Involutive (par G) := fun i => by
    by_cases h : i = par G i
    · exact (congrArg (par G) h.symm).trans h.symm
    · exact ((aip G).1 ((aip G).2 ⟨h, rfl⟩).symm).2
  let me : {p : Equiv.Perm (Fin n) // Function.Involutive ⇑p} ≃ Matching n :=
    ⟨mof, fun G => ⟨(pinv G).toPerm (par G), pinv G⟩,
     fun p => Subtype.ext <| Equiv.ext fun i => by
       change par (mof p) i = p.1 i; dsimp [par]; split
       · rename_i h; exact (Classical.choose_spec h).2.symm
       · rename_i h; by_contra hne; exact h ⟨p.1 i, hne, rfl⟩,
     fun G => Subtype.ext <| SimpleGraph.ext <| funext fun i => funext fun j => propext (aip G).symm⟩
  exact ⟨sh.trans me, fun _ _ _ => Iff.rfl⟩
