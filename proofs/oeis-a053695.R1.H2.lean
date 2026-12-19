import OMAReductions.R_oeis_a053695_R1

namespace PrimeGapRecords053695

open OMA.S_oeis_a053695

private theorem composite_interval {a b d : ℕ} (h : a = b.factorial)
    (hd : a + 2 ≤ d) (hb : d ≤ a + b) : ¬ d.Prime := by
  intro prime
  have hlo : 2 ≤ d - a := by omega
  have hhi : d - a ≤ b := by omega
  have hA : d - a ∣ a := by
    rw [h] at hlo hhi ⊢
    exact Nat.dvd_factorial (by omega) hhi
  have hdiv : d - a ∣ d := by
    have hsum : d - a ∣ a + (d - a) := Nat.dvd_add hA (dvd_refl _)
    rwa [show a + (d - a) = d by omega] at hsum
  have hpos : 0 < a := h ▸ Nat.factorial_pos b
  rcases (Nat.dvd_prime prime).mp hdiv with h1 | h2 <;> omega

theorem unbounded_gaps (B : ℕ) : ∃ k : ℕ, B < gap k := by
  classical
  let a := (B + 2).factorial
  have ha : 1 ≤ a := Nat.factorial_pos _
  have above : ∃ j : ℕ, a + 1 < Nat.nth Nat.Prime j := by
    have hN : a + 2 ≤ Nat.nth Nat.Prime (a + 2) :=
      Nat.le_nth fun hf => (Nat.infinite_setOfPred_prime hf).elim
    exact ⟨a + 2, by omega⟩
  have hupper := Nat.find_spec above
  have hnonzero : Nat.find above ≠ 0 := by
    intro hz
    rw [hz, Nat.nth_prime_zero_eq_two] at hupper
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnonzero
  have hlow : Nat.nth Nat.Prime k ≤ a + 1 :=
    Nat.le_of_not_gt (Nat.find_min above (by omega : k < Nat.find above))
  rw [hk] at hupper
  change a + 1 < Nat.nth Nat.Prime (k + 1) at hupper
  have hfar : a + (B + 2) < Nat.nth Nat.Prime (k + 1) := by
    by_contra! hle
    exact composite_interval rfl (by omega) hle
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _)
  exact ⟨k, by unfold gap; omega⟩

end PrimeGapRecords053695

theorem OMA.solution : OMA.R_oeis_a053695_R1.H2 := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro B
  have h := PrimeGapRecords053695.unbounded_gaps B
  have hlarge := Nat.find_spec h
  refine ⟨OMA.S_oeis_a053695.gap (Nat.find h), ⟨Nat.find h, ?_, rfl⟩, hlarge⟩
  intro i hi
  exact (Nat.le_of_not_gt (Nat.find_min h hi)).trans_lt hlarge
