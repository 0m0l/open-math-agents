import OMAReductions.R_oeis_a269420_R1
import Mathlib

/- Alexei Kourbatov, OEIS A269420. This formalizes the factorial-block
argument described in reduction R1 (site receipt #17562, merge 6fd250e97f).
The record is taken among consecutive primes in the specified residue class. -/
open OMA.S_oeis_a269420 in
theorem OMA.solution : OMA.R_oeis_a269420_R1.H1 := by
  classical
  exact Set.infinite_iff_exists_gt.2 fun B =>
    let F := (B + 4).factorial
    have : 0 < F := Nat.factorial_pos _
    have e := Nat.forall_exists_prime_gt_and_modEq (F + 3) (q := 8) (a := 3) nofun rfl
    have h := Nat.find_spec e
    have ⟨_, g, j⟩ := (Nat.findGreatest_eq_iff (P := InClass) (k := F + 3)).1 rfl
    have ex : ∃ q p, Adjacent p q ∧ B < q - p :=
      ⟨_, _, ⟨g fun _ => j (by omega) (by omega) ⟨Nat.prime_three, rfl⟩, h.2, by omega,
        fun r a b c => Nat.find_min e b ⟨not_le.1 (j a · c), c⟩⟩, by
      by_contra
      have := (Nat.dvd_prime h.2.1).1
        ((Nat.dvd_sub_iff_left (k := F) (by omega) (Nat.dvd_factorial (by omega) (by omega))).1 dvd_rfl)
      omega⟩
    have ⟨p, h⟩ := Nat.find_spec ex
    ⟨_, ⟨p, h.1, fun u v a b => not_le.1 fun _ => Nat.find_min ex a ⟨u, b, by omega⟩⟩, by omega⟩
