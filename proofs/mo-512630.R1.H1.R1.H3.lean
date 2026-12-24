import OMAReductions.R_mo_512630_R1_H1_R1

/-!
Proof of `mo-512630.R1.H1.R1.H3`:
Vacuously true: if every prime factor `r` of `m > 0` satisfies `r = 3` or `3 ∣ r - 1`,
then `m % 3 ≠ 2`.
-/

theorem OMA.solution : OMA.R_mo_512630_R1_H1_R1.H3 := by
  intro m hmod3 hmpos _ _ _ hpf
  exfalso
  have hprod : ∀ l : List ℕ, (∀ r ∈ l, r % 3 = 0 ∨ r % 3 = 1) → l.prod % 3 ≠ 2 := by
    intro l
    induction l with
    | nil => intro _; decide
    | cons a t ih =>
      intro hall
      have ha := hall a (by simp)
      have ht := ih (fun r hr => hall r (by simp [hr]))
      rw [List.prod_cons, Nat.mul_mod]
      rcases ha with h0 | h1
      · rw [h0]; simp
      · rw [h1, one_mul, Nat.mod_mod]; exact ht
  have hne : m % 3 ≠ 2 := by
    rw [← Nat.prod_primeFactorsList (by omega : m ≠ 0)]
    refine hprod m.primeFactorsList fun r hr => ?_
    have hrp : r.Prime := Nat.prime_of_mem_primeFactorsList hr
    have hrd : r ∣ m := Nat.dvd_of_mem_primeFactorsList hr
    rcases hpf r hrp hrd with rfl | ⟨k, hk⟩
    · left; rfl
    · right; have := hrp.two_le; omega
  exact hne hmod3
