import OMAReductions.R_oeis_a269420_R1
import Mathlib

/- Alexei Kourbatov, OEIS A269420. This formalizes the factorial-block
argument described in reduction R1 (site receipt #17562, merge 6fd250e97f).
The record is taken among consecutive primes in the specified residue class. -/
open OMA.S_oeis_a269420

private theorem long_gap (B : ℕ) : ∃ q p, Adjacent p q ∧ B < q - p := by
  classical
  let F := (B + 4).factorial
  have hF : B + 4 ≤ F := Nat.self_le_factorial _
  let p := Nat.findGreatest InClass (F + 1)
  have hp : InClass p :=
    Nat.findGreatest_spec (m := 3) (by omega) (by norm_num [InClass] : InClass 3)
  have hple : p ≤ F + 1 := Nat.findGreatest_le (P := InClass) _
  have ex : ∃ q, F + 1 < q ∧ InClass q := by
    obtain ⟨q, hq, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
      (F + 1) (q := 8) (a := 3) (by decide) (by decide)
    exact ⟨q, hq, hprime, hmod⟩
  let q := Nat.find ex
  obtain ⟨hq, hclass⟩ : F + 1 < q ∧ InClass q := Nat.find_spec ex
  have adj : Adjacent p q := by
    refine ⟨hp, hclass, by omega, ?_⟩
    intro r hpr hrq hr
    by_cases h : r ≤ F + 1
    · exact (Nat.not_le_of_gt hpr) (Nat.le_findGreatest h hr)
    · exact Nat.find_min ex hrq ⟨by omega, hr⟩
  refine ⟨q, p, adj, ?_⟩
  by_contra! hsmall
  have hd : q - F ∣ F := Nat.dvd_factorial (by omega) (by omega : q - F ≤ B + 4)
  have hdq : q - F ∣ q := by
    simpa [Nat.add_sub_of_le (show F ≤ q by omega)] using dvd_add hd (dvd_refl (q - F))
  have := hclass.1.eq_one_or_self_of_dvd _ hdq
  omega

theorem OMA.solution : OMA.R_oeis_a269420_R1.H1 := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  let ex := long_gap B
  obtain ⟨p, adj, gap⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, ⟨p, adj, ?_⟩, by omega⟩
  intro u v hv huv
  by_contra! h
  exact Nat.find_min ex hv ⟨u, huv, lt_of_lt_of_le gap h⟩
