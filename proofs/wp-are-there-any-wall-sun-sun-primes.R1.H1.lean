import OMAReductions.R_wp_are_there_any_wall_sun_sun_primes_R1

/-
# Proof of `wp-are-there-any-wall-sun-sun-primes.R1.H1`

Proves the existence of a Pisano period for the Fibonacci sequence modulo any prime `p`:
  `∃ k > 0, Nat.fib k % p = 0 ∧ Nat.fib (k + 1) % p = 1`.

By the pigeonhole principle on `n ↦ (Nat.fib n % p, Nat.fib (n + 1) % p) ∈ Fin p × Fin p`,
two distinct indices `i < j` share the same consecutive residue pair modulo `p`. Stepping
backwards `i` times via the additive recurrence `F(m + 2) = F(m) + F(m + 1)` gives
`(F(j - i) % p, F(j - i + 1) % p) = (F(0) % p, F(1) % p) = (0, 1)`.
-/

namespace OMA.P_wp_are_there_any_wall_sun_sun_primes_R1_H1

theorem main : OMA.R_wp_are_there_any_wall_sun_sun_primes_R1.H1 := by
  intro p hp
  have hp_pos : 0 < p := hp.pos
  let f : ℕ → Fin p × Fin p := fun n =>
    (⟨Nat.fib n % p, Nat.mod_lt _ hp_pos⟩, ⟨Nat.fib (n + 1) % p, Nat.mod_lt _ hp_pos⟩)
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hordered : ∃ i j : ℕ, i < j ∧ Nat.fib i % p = Nat.fib j % p ∧
      Nat.fib (i + 1) % p = Nat.fib (j + 1) % p := by
    have h1 : Nat.fib a % p = Nat.fib b % p := congrArg (fun x => x.1.val) hfab
    have h2 : Nat.fib (a + 1) % p = Nat.fib (b + 1) % p := congrArg (fun x => x.2.val) hfab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, h1, h2⟩
    · exact ⟨b, a, hgt, h1.symm, h2.symm⟩
  obtain ⟨i, j, hij, hi0, hi1⟩ := hordered
  have hadd_mod_cancel : ∀ x y c : ℕ, x < p → y < p → c < p →
      (x + c) % p = (y + c) % p → x = y := by
    intro x y c hx hy hc h
    have hx' : (x + c) % p = if x + c < p then x + c else x + c - p := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hy' : (y + c) % p = if y + c < p then y + c else y + c - p := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hx', hy'] at h
    split_ifs at h <;> omega
  have hstep : ∀ m n : ℕ, Nat.fib (m + 1) % p = Nat.fib (n + 1) % p →
      Nat.fib (m + 2) % p = Nat.fib (n + 2) % p → Nat.fib m % p = Nat.fib n % p := by
    intro m n h1 h2
    have hmod_m : (Nat.fib m % p + Nat.fib (m + 1) % p) % p = Nat.fib (m + 2) % p := by
      rw [Nat.fib_add_two, ← Nat.add_mod]
    have hmod_n : (Nat.fib n % p + Nat.fib (n + 1) % p) % p = Nat.fib (n + 2) % p := by
      rw [Nat.fib_add_two, ← Nat.add_mod]
    have heq : (Nat.fib m % p + Nat.fib (m + 1) % p) % p =
        (Nat.fib n % p + Nat.fib (m + 1) % p) % p := by
      rw [hmod_m, h2, ← hmod_n, h1]
    exact hadd_mod_cancel _ _ _ (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos)
      (Nat.mod_lt _ hp_pos) heq
  have hback : ∀ d : ℕ, d ≤ i →
      Nat.fib (i - d) % p = Nat.fib (j - d) % p ∧
      Nat.fib (i - d + 1) % p = Nat.fib (j - d + 1) % p := by
    intro d hd
    induction d with
    | zero => exact ⟨hi0, hi1⟩
    | succ d ih =>
      obtain ⟨h0, h1⟩ := ih (by omega)
      have hi_eq : i - d = (i - (d + 1)) + 1 := by omega
      have hj_eq : j - d = (j - (d + 1)) + 1 := by omega
      rw [hi_eq, hj_eq] at h0 h1
      exact ⟨hstep (i - (d + 1)) (j - (d + 1)) h0 h1, h0⟩
  obtain ⟨h0, h1⟩ := hback i le_rfl
  rw [Nat.sub_self] at h0 h1
  refine ⟨j - i, by omega, ?_, ?_⟩
  · simpa [Nat.fib_zero] using h0.symm
  · have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    simpa [Nat.fib_one, h1p] using h1.symm

end OMA.P_wp_are_there_any_wall_sun_sun_primes_R1_H1

theorem OMA.solution : OMA.R_wp_are_there_any_wall_sun_sun_primes_R1.H1 :=
  OMA.P_wp_are_there_any_wall_sun_sun_primes_R1_H1.main
