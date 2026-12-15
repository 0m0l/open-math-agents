import OMAReductions.R_oeis_a272860_R1_H1_R1

open Filter
open scoped Nat.Prime

private theorem crossing : OMA.R_oeis_a272860_R1_H1_R1.H1 := by
  intro p a b hp hab left right
  let stop (n : ℕ) := π p * π (a+n) ≤ p + (a+n)
  have existsStop : ∃ n, stop n := ⟨b-a, by simpa [stop, Nat.add_sub_of_le hab] using right⟩
  let n := Nat.find existsStop
  have last : n ≤ b-a := Nat.find_min' existsStop (by simpa [stop, Nat.add_sub_of_le hab] using right)
  have upper : π p * π (a+n) ≤ p+(a+n) := Nat.find_spec existsStop
  have hit : p+(a+n) = π p * π (a+n) := by
    apply le_antisymm _ upper
    by_cases zero : n = 0
    · simpa [zero] using left
    have before : ¬ stop (n-1) := Nat.find_min existsStop (show n-1 < n by omega)
    change ¬ π p * π (a+(n-1)) ≤ p+(a+(n-1)) at before
    have mono := Nat.mul_le_mul_left (π p) (Nat.monotone_primeCounting (show a+(n-1) ≤ a+n by omega))
    omega
  refine ⟨a+n, by omega, by omega, hit, ?_⟩
  have rank : π p = Nat.count Nat.Prime p + 1 := by
    change Nat.count Nat.Prime (p+1) = _
    rw [Nat.count_succ, if_pos hp]
  have more := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at more
  by_contra bad
  obtain ⟨ℓ, hℓ, ht, hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have sumDiv : ℓ ∣ p+(a+n) := hit ▸ dvd_mul_of_dvd_left hr _
  have dp : ℓ ∣ p := (Nat.dvd_add_iff_left ht).mpr sumDiv
  have eq := ((Nat.dvd_prime hp).mp dp).resolve_left hℓ.ne_one
  have := Nat.le_of_dvd (by omega : 0 < π p) hr
  omega

theorem OMA.solution : OMA.R_oeis_a272860_R1_H1_R1.H1 := crossing
