import OMAStatements.S_mo_509682

open OMA.S_mo_509682

theorem OMA.solution : type_of% @OMA.S_mo_509682.main := by
  intro n
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  have hne1 : n.factorial + 1 ≠ 1 := by omega
  let q := (n.factorial + 1).minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime hne1
  have hq_le : q ≤ n.factorial + 1 := Nat.minFac_le (by omega)
  have hq_gt : n < q := by
    by_contra hle
    have hqn : q ≤ n := Nat.le_of_not_lt hle
    have hdvd1 : q ∣ n.factorial := Nat.dvd_factorial hq_prime.pos hqn
    have hdvd2 : q ∣ n.factorial + 1 := Nat.minFac_dvd (n.factorial + 1)
    have hdvd_one : q ∣ 1 := (Nat.dvd_add_right hdvd1).mp hdvd2
    exact hq_prime.not_dvd_one hdvd_one
  exact ⟨q, hq_prime, hq_gt, hq_le⟩
