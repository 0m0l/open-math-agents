import Mathlib

/-!
# The equalizer E_2 in the free group F_2 is not finitely generated
Source: https://mathoverflow.net/questions/194247
The asker defines the face-type homomorphisms d_i : F_n -> F_{n-1} and the equalizer
E_n = {x : d_1(x) = ... = d_n(x)}, asks for a minimal generating set of E_n and guesses a
(finite, for each n) family built from iterated commutators of the generators.
Here the generators are indexed from 0, so d_i kills x_i, fixes x_r for r < i and shifts x_r to
x_{r-1} for r > i. The claim below is the case n = 2: E_2 is NOT finitely generated
(it is the kernel of a map onto Z, free of infinite rank), so no finite family of the guessed
kind, nor any finite family at all, generates E_2.
-/

namespace OMA.S_mo_194247

/-- The homomorphism d_i : F_{m+1} -> F_m (generators indexed from 0). -/
noncomputable def d {m : ℕ} (i : Fin (m + 1)) : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin m) :=
  FreeGroup.lift fun r =>
    if h : r.val < i.val then FreeGroup.of ⟨r.val, by omega⟩
    else if h2 : r.val = i.val then 1
    else FreeGroup.of ⟨r.val - 1, by omega⟩

/-- The equalizer E of all the d_i. -/
noncomputable def E (m : ℕ) : Subgroup (FreeGroup (Fin (m + 1))) :=
  ⨅ i : Fin (m + 1), MonoidHom.eqLocus (d 0) (d i)

theorem main : ¬ (E 1).FG := by
  sorry

end OMA.S_mo_194247
