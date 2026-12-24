import OMAReductions.R_oeis_a023192_R1

theorem OMA.solution : OMA.R_oeis_a023192_R1.H2 := by
  have f (k : ℕ) {m : ℕ} (h : 1 < k ∧ k < m ∧ k ∣ m) (hp : m.Prime) : False := by
    have := hp.eq_one_or_self_of_dvd k h.2.2; omega
  constructor <;> apply Set.infinite_of_forall_exists_gt <;> intro n
  · obtain ⟨p, h1, hp, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (n + 5) (q := 3) (a := 1) (by norm_num) (by norm_num)
    have h3 : p % 3 = 1 := hm
    have h2 := hp.eq_two_or_odd
    exact ⟨p, ⟨hp, f 2 (by omega), f 3 (by omega)⟩, by omega⟩
  · obtain ⟨q, h1, hq, hm⟩ := Nat.forall_exists_prime_gt_and_modEq (n + 7) (q := 3) (a := 2) (by norm_num) (by norm_num)
    have h3 : q % 3 = 2 := hm
    have h2 := hq.eq_two_or_odd
    exact ⟨q - 2, ⟨f 3 (by omega), f 2 (by omega), by rwa [show q - 2 + 2 = q by omega]⟩, by omega⟩
