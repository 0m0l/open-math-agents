import OMAStatements.S_oeis_a338545
import Mathlib

namespace OMA.Aux338545

open OMA.S_oeis_a338545

/-- A nonzero periodic orbit of length seven. -/
def C : Finset ℕ :=
  {38999070, 46099053, 81198117, 152387235, 380396016, 230297067, 530494965}

lemma step_mem (x : ℕ) (hx : x ∈ C) : step x ∈ C := by
  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [C, step, rev, Nat.ofDigits_cons]

lemma orbit_mem (i : ℕ) : orbit 38999070 i ∈ C := by
  induction i with
  | zero => simp [orbit, C]
  | succ i ih => exact step_mem _ ih

lemma mem_bounds (x : ℕ) (hx : x ∈ C) : 0 < x ∧ x ≤ 530494965 := by
  simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.Aux338545

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a338545.main) := by
  intro h
  rcases h 38999070 (by norm_num) with ⟨i, hi⟩ | hB
  · have := (OMA.Aux338545.mem_bounds _ (OMA.Aux338545.orbit_mem i)).1
    omega
  · obtain ⟨i, hi⟩ := hB 530494965
    have := (OMA.Aux338545.mem_bounds _ (OMA.Aux338545.orbit_mem i)).2
    omega
