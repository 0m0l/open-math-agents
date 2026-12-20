import OMAReductions.R_oeis_a245688_R2

/-!
For A245688 with the smallest Fibonacci factor F(5) = 5, the
remaining two indices must avoid nine divisors. Divisibility of
Fibonacci numbers supplies prime divisors (or 4); none can divide
a square plus one. The common factor 5 also gives joint index
conditions modulo 5, 25 and 125.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a245688_R2_H2_R1

open OMA.S_oeis_a245688

private theorem modSq (n p : ℕ) : ((n % p) ^ 2 + 1) % p = (n ^ 2 + 1) % p := by
  calc
    _ = ((n % p) ^ 2 % p + 1 % p) % p := Nat.add_mod _ _ _
    _ = (n ^ 2 + 1) % p := by rw [← Nat.pow_mod, ← Nat.add_mod]

private theorem forbidIndex {d p n i : ℕ} (hp : 0 < p)
    (bad : ∀ x : Fin p, (x.val ^ 2 + 1) % p ≠ 0) (hd : p ∣ Nat.fib d)
    (hf : Nat.fib i ∣ n ^ 2 + 1) : ¬ d ∣ i := by
  intro hdvd
  have hz : (n ^ 2 + 1) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (hd.trans ((Nat.fib_dvd d i hdvd).trans hf))
  apply bad ⟨n % p, Nat.mod_lt n hp⟩
  change ((n % p) ^ 2 + 1) % p = 0
  rwa [modSq]

set_option maxRecDepth 4096 in
private theorem bad3 : ∀ x : Fin 3, (x.val ^ 2 + 1) % 3 ≠ 0 := by decide

private theorem fibDiv4 : 3 ∣ Nat.fib 4 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad4 : ∀ x : Fin 4, (x.val ^ 2 + 1) % 4 ≠ 0 := by decide

private theorem fibDiv6 : 4 ∣ Nat.fib 6 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad11 : ∀ x : Fin 11, (x.val ^ 2 + 1) % 11 ≠ 0 := by decide

private theorem fibDiv10 : 11 ∣ Nat.fib 10 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad19 : ∀ x : Fin 19, (x.val ^ 2 + 1) % 19 ≠ 0 := by decide

private theorem fibDiv18 : 19 ∣ Nat.fib 18 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad199 : ∀ x : Fin 199, (x.val ^ 2 + 1) % 199 ≠ 0 := by decide

private theorem fibDiv22 : 199 ∣ Nat.fib 22 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad211 : ∀ x : Fin 211, (x.val ^ 2 + 1) % 211 ≠ 0 := by decide

private theorem fibDiv42 : 211 ∣ Nat.fib 42 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad139 : ∀ x : Fin 139, (x.val ^ 2 + 1) % 139 ≠ 0 := by decide

private theorem fibDiv46 : 139 ∣ Nat.fib 46 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad59 : ∀ x : Fin 59, (x.val ^ 2 + 1) % 59 ≠ 0 := by decide

private theorem fibDiv58 : 59 ∣ Nat.fib 58 := by norm_num

set_option maxRecDepth 4096 in
private theorem bad79 : ∀ x : Fin 79, (x.val ^ 2 + 1) % 79 ≠ 0 := by decide

private theorem fibDiv78 : 79 ∣ Nat.fib 78 := by norm_num

/-- Each Fibonacci divisor of a square plus one excludes these index multiples. -/
theorem excludedRanks {n i : ℕ} (h : Nat.fib i ∣ n ^ 2 + 1) :
    ∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ i := by
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbidIndex (by decide) bad3 fibDiv4 h
  · exact forbidIndex (by decide) bad4 fibDiv6 h
  · exact forbidIndex (by decide) bad11 fibDiv10 h
  · exact forbidIndex (by decide) bad19 fibDiv18 h
  · exact forbidIndex (by decide) bad199 fibDiv22 h
  · exact forbidIndex (by decide) bad211 fibDiv42 h
  · exact forbidIndex (by decide) bad139 fibDiv46 h
  · exact forbidIndex (by decide) bad59 fibDiv58 h
  · exact forbidIndex (by decide) bad79 fibDiv78 h

private theorem fibFive {i : ℕ} (hi : 5 ∣ i) : 5 ∣ Nat.fib i :=
  (show 5 ∣ Nat.fib 5 by decide).trans (Nat.fib_dvd 5 i hi)

private theorem roots5 : ∀ x : Fin 5, (x.val ^ 2 + 1) % 5 = 0 →
    x.val = 2 ∨ x.val = 3 := by decide

private theorem roots25 : ∀ x : Fin 25, (x.val ^ 2 + 1) % 25 = 0 →
    x.val = 7 ∨ x.val = 18 := by decide

set_option maxRecDepth 4096 in
private theorem roots125 : ∀ x : Fin 125, (x.val ^ 2 + 1) % 125 = 0 →
    x.val = 57 ∨ x.val = 68 := by decide

/-- Simultaneous constraints dictated by the factors divisible by 5. -/
theorem jointFive {n j k : ℕ} (h : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k) :
    (n % 5 = 2 ∨ n % 5 = 3) ∧
    ((5 ∣ j ∨ 5 ∣ k) → n % 25 = 7 ∨ n % 25 = 18) ∧
    (5 ∣ j → 5 ∣ k → n % 125 = 57 ∨ n % 125 = 68) := by
  refine ⟨?_, ?_, ?_⟩
  · apply roots5 ⟨n % 5, Nat.mod_lt _ (by decide)⟩
    change ((n % 5) ^ 2 + 1) % 5 = 0
    rw [modSq]
    exact Nat.mod_eq_zero_of_dvd ⟨Nat.fib j * Nat.fib k, by rw [h]; ring⟩
  · intro hjk
    apply roots25 ⟨n % 25, Nat.mod_lt _ (by decide)⟩
    change ((n % 25) ^ 2 + 1) % 25 = 0
    rw [modSq]
    apply Nat.mod_eq_zero_of_dvd
    rcases hjk with hj | hk
    · obtain ⟨u, hu⟩ := fibFive hj
      exact ⟨u * Nat.fib k, by rw [h, hu]; ring⟩
    · obtain ⟨u, hu⟩ := fibFive hk
      exact ⟨Nat.fib j * u, by rw [h, hu]; ring⟩
  · intro hj hk
    apply roots125 ⟨n % 125, Nat.mod_lt _ (by decide)⟩
    change ((n % 125) ^ 2 + 1) % 125 = 0
    rw [modSq]
    obtain ⟨u, hu⟩ := fibFive hj
    obtain ⟨v, hv⟩ := fibFive hk
    exact Nat.mod_eq_zero_of_dvd ⟨u * v, by rw [h, hu, hv]; ring⟩

/-- Neither remaining Fibonacci index is divisible by five. -/
def H1 : Prop :=
  ∀ n j k : ℕ, 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (n % 5 = 2 ∨ n % 5 = 3) → ¬ 5 ∣ j → ¬ 5 ∣ k →
    ∃ m : ℕ, n = lucas (2 * m)

/-- At least one remaining Fibonacci index is divisible by five. -/
def H2 : Prop :=
  ∀ n j k : ℕ, 1000 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → n ≠ 99 → n ≠ 15075 →
    (∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k) →
    (5 ∣ j ∨ 5 ∣ k) → (n % 25 = 7 ∨ n % 25 = 18) →
    (5 ∣ j → 5 ∣ k → n % 125 = 57 ∨ n % 125 = 68) →
    ∃ m : ℕ, n = lucas (2 * m)

theorem main : H1 → H2 → OMA.R_oeis_a245688_R2.H2 := by
  intro h1 h2 n i j k hn _ hij hjk hprod hi h99 h15075
  subst i
  change 5 < Nat.fib j at hij
  change n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k at hprod
  have hj : Nat.fib j ∣ n ^ 2 + 1 := ⟨5 * Nat.fib k, by rw [hprod]; ring⟩
  have hk : Nat.fib k ∣ n ^ 2 + 1 := ⟨5 * Nat.fib j, by rw [hprod]; ring⟩
  have hr : ∀ d ∈ ({4, 6, 10, 18, 22, 42, 46, 58, 78} : Finset ℕ), ¬ d ∣ j ∧ ¬ d ∣ k :=
    fun d hd => ⟨excludedRanks hj d hd, excludedRanks hk d hd⟩
  obtain ⟨h5, h25, h125⟩ := jointFive hprod
  by_cases h : 5 ∣ j ∨ 5 ∣ k
  · exact h2 n j k hn hij hjk hprod h99 h15075 hr h (h25 h) h125
  · exact h1 n j k hn hij hjk hprod h99 h15075 hr h5
      (fun hj => h (Or.inl hj)) (fun hk => h (Or.inr hk))

end OMA.R_oeis_a245688_R2_H2_R1
