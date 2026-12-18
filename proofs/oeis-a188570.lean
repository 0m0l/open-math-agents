import OMAStatements.S_oeis_a188570

namespace OMA.A188570G

open OMA.S_oeis_a188570

abbrev V := ZMod 23 × ZMod 23 × ZMod 23 × ZMod 23

def S (x : V) : V :=
  (x.1 + 2 * x.2.1 + 3 * x.2.2.1, x.1 + x.2.1 + 3 * x.2.2.2, x.1 + x.2.2.1 + 2 * x.2.2.2,
    x.2.1 + x.2.2.1 + x.2.2.2)

def r (x : ℤ × ℤ × ℤ × ℤ) : V := (x.1, x.2.1, x.2.2.1, x.2.2.2)

lemma e (n : ℕ) : r (coeffs n) = S^[n] (1, 0, 0, 0) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [coeffs, Function.iterate_succ_apply', ← ih, r, step, S]

end OMA.A188570G

open OMA.S_oeis_a188570 OMA.A188570G in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188570.main) := fun h => by
  apply (h 23 (by decide)).1
  convert Set.finite_empty
  ext n
  have h1 := congrArg (·.1) (e n)
  have hp : Function.IsPeriodicPt S 22 (1, 0, 0, 0) := by decide +kernel
  rw [← hp.iterate_mod_apply] at h1
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, a, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (r (coeffs n)).1 ≠ 0
  rw [h1]
  exact (by decide +kernel : ∀ m < 22, (S^[m] (1, 0, 0, 0)).1 ≠ 0) _ (Nat.mod_lt _ (by simp))

