import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R5_H1_R1_H1_R1

namespace G

theorem L (p a : ℕ) (f : List (ℕ × ℕ))
    (h : ∀ x ∈ f, x.1.Prime := by intro x hx; fin_cases hx <;> norm_num)
    (e : p - 1 = (f.map fun x => x.1 ^ x.2).prod := by norm_num)
    (u : (a : ZMod p) ^ (p - 1) = 1 := by norm_num; reduce_mod_char)
    (v : ∀ x ∈ f, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1 := by
      intro x hx; fin_cases hx <;> norm_num <;> reduce_mod_char <;> decide) : p.Prime := by
  refine lucas_primality p a u fun q hq hd => ?_
  rw [e] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (h x hx)).mp (hq.dvd_of_dvd_pow hqy)
  exact v x hx

end G

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R5_H1_R1_H1_R1.H2 := by
  refine ⟨0, fun n h hiff he _ _ _ _ _ hc _ _ => ?_⟩
  exfalso
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hpow =>
      hr3 ((hiff r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn0).mpr hpow⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩) (by decide) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨shift, root, unique, _⟩ := facts hP (prime_dvd_prime_pow (by norm_num) : ∀ r : ℕ, r.Prime → r ∣ 3 ^ 11 → r ∈ ({3} : Finset ℕ)) E
  have h1 := root _ (G.L 18885983617 15 [(2, 7), (3, 2), (401, 1), (40883, 1)]) (by decide) (by decide)
    ((by decide +kernel : 18885983617 ∣ 2 ^ 401 + 1).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 401) hc))
  have h2 := shift _ (G.L 304612639 7 [(2, 1), (3, 1), (11, 1), (37, 1), (124739, 1)]) (by decide) (by decide) _ h1 (by decide)
  have h3 := shift 40507 (by norm_num) (by decide) (by decide) _ h2 (by decide)
  exact absurd (unique 5 (by norm_num) (by decide) (by decide) _ h2 _ (shift 19 (by norm_num) (by decide) (by decide) _ h3 (by decide)) (by decide) (by decide)) (by decide)
