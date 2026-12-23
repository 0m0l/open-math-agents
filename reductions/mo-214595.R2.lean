import OMAStatements.S_mo_214595

-- Reduction mo-214595.R2 of Between Fermat's primes and the twin primes
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_214595_R2

/-- Euler's criterion at the four shifted primes, with the signs fixed by their
residues modulo twelve. The exponent is common to all four tests. -/
def H1 : Prop :=
  ∀ t : ℕ, let x := 12 * t + 4
    let A := (3 : ℤ) ^ (x / 2)
    (∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (x + k).Prime) →
      ((x : ℤ) + 1 ∣ A + 1) ∧ ((x : ℤ) + 3 ∣ 3 * A + 1) ∧
      ((x : ℤ) + 7 ∣ 27 * A - 1) ∧ ((x : ℤ) + 9 ∣ 81 * A - 1)

/-- Finiteness for one modular exponential test on the remaining exponent
class. This statement has no primality hypotheses. -/
def H2 : Prop :=
  Set.Finite {r : ℕ | r % 6 = 3 ∧
    let x : ℕ := 10 ^ 2 ^ r
    ((x : ℤ) + 1) * ((x : ℤ) + 3) * ((x : ℤ) + 7) * ((x : ℤ) + 9) ∣
      3888 * (3 : ℤ) ^ (x / 2) + 11 * (x : ℤ) ^ 3 + 277 * (x : ℤ) ^ 2 +
        2261 * (x : ℤ) + 5883}

-- The cover modulo 6 is adapted from the merged mo-214595.R1.H1 proof by luciusacarr.
lemma g_succ (r : ℕ) : (10 ^ 2 ^ (r + 1) % 15029) = (10 ^ 2 ^ r % 15029) ^ 2 % 15029 := by
  rw [pow_succ, pow_mul, Nat.pow_mod]

lemma g4 (t : ℕ) : (10 ^ 2 ^ (6 * t + 4) % 15029) = 5191 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show 6 * (t + 1) + 4 = 6 * t + 4 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    rw [g_succ, g_succ, g_succ, g_succ, g_succ, g_succ, ih]
    norm_num

lemma g2 : (10 ^ 2 ^ 2 % 15029) = 10000 := by norm_num
lemma g5 (t : ℕ) : (10 ^ 2 ^ (6 * t + 5) % 15029) = 14513 := by rw [g_succ, g4]; norm_num
lemma g6 (t : ℕ) : (10 ^ 2 ^ (6 * t + 6) % 15029) = 10763 := by rw [g_succ, g5]; norm_num
lemma g7 (t : ℕ) : (10 ^ 2 ^ (6 * t + 7) % 15029) = 13666 := by rw [g_succ, g6]; norm_num
lemma g8 (t : ℕ) : (10 ^ 2 ^ (6 * t + 8) % 15029) = 9202 := by rw [g_succ, g7]; norm_num

/-- If `q ∣ 15029` and `q ∣ (10 ^ 2 ^ r % 15029) + k` then `10 ^ 2 ^ r + k` is not prime. -/
lemma not_prime_of (r k q : ℕ) (hq : q ∣ 15029) (hq2 : 2 ≤ q) (hq3 : q < 10 ^ 2 ^ r)
    (h : ((10 ^ 2 ^ r % 15029) + k) % q = 0) : ¬ (10 ^ 2 ^ r + k).Prime := by
  intro hp
  have hd : q ∣ 10 ^ 2 ^ r + k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← Nat.mod_mod_of_dvd (10 ^ 2 ^ r) hq]
    rw [Nat.add_mod] at h
    rwa [Nat.mod_mod_of_dvd _ hq] at h ⊢
  exact Nat.not_prime_of_dvd_of_lt hd hq2 (by omega) hp

lemma big (r : ℕ) (hr : 2 ≤ r) : 113 < 10 ^ 2 ^ r := by
  calc 113 < 10 ^ 2 ^ 2 := by norm_num
    _ ≤ 10 ^ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)

lemma excluded_class (r : ℕ) (hr : 2 ≤ r) (h3 : r % 6 ≠ 3) :
    ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ (10 ^ 2 ^ r + k).Prime := by
  have hb := big r hr
  obtain ⟨t, c, hc, rfl⟩ : ∃ t c, c < 6 ∧ r = 6 * t + c := ⟨r / 6, r % 6, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases c
  · -- r = 6t, t ≥ 1
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine ⟨3, by simp, not_prime_of _ 3 7 (by norm_num) (by norm_num) (by omega) ?_⟩
    rw [show 6 * (s + 1) + 0 = 6 * s + 6 by ring, g6]
  · -- r = 6t + 1, t ≥ 1
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    refine ⟨7, by simp, not_prime_of _ 7 113 (by norm_num) (by norm_num) (by omega) ?_⟩
    rw [show 6 * (s + 1) + 1 = 6 * s + 7 by ring, g7]
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨3, by simp, not_prime_of _ 3 7 (by norm_num) (by norm_num) (by omega) ?_⟩
      rw [show 6 * 0 + 2 = 2 by ring, g2]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      refine ⟨3, by simp, not_prime_of _ 3 7 (by norm_num) (by norm_num) (by omega) ?_⟩
      rw [show 6 * (s + 1) + 2 = 6 * s + 8 by ring, g8]
  · omega
  · exact ⟨3, by simp, not_prime_of _ 3 7 (by norm_num) (by norm_num) (by omega) (by rw [g4])⟩
  · exact ⟨3, by simp, not_prime_of _ 3 19 (by norm_num) (by norm_num) (by omega) (by rw [g5])⟩




lemma interpolation_dvd {x A : ℕ}
    (p1 : (x + 1).Prime) (p3 : (x + 3).Prime)
    (p7 : (x + 7).Prime) (p9 : (x + 9).Prime)
    (d1 : (x : ℤ) + 1 ∣ (A : ℤ) + 1)
    (d3 : (x : ℤ) + 3 ∣ 3 * (A : ℤ) + 1)
    (d7 : (x : ℤ) + 7 ∣ 27 * (A : ℤ) - 1)
    (d9 : (x : ℤ) + 9 ∣ 81 * (A : ℤ) - 1) :
    ((x : ℤ) + 1) * ((x : ℤ) + 3) * ((x : ℤ) + 7) * ((x : ℤ) + 9) ∣
      3888 * (A : ℤ) + 11 * (x : ℤ)^3 + 277 * (x : ℤ)^2 + 2261 * (x : ℤ) + 5883 := by
  have cop (i j : ℕ) (hi : (x + i).Prime) (hj : (x + j).Prime) (hij : i ≠ j) :
      IsCoprime ((x : ℤ) + i) ((x : ℤ) + j) := by
    simpa only [Nat.cast_add] using ((Nat.coprime_primes hi hj).mpr (by omega)).isCoprime
  have h13 := cop 1 3 p1 p3 (by decide)
  have h17 := cop 1 7 p1 p7 (by decide)
  have h19 := cop 1 9 p1 p9 (by decide)
  have h37 := cop 3 7 p3 p7 (by decide)
  have h39 := cop 3 9 p3 p9 (by decide)
  have h79 := cop 7 9 p7 p9 (by decide)
  apply ((h19.mul_left h39).mul_left h79).mul_dvd
  · apply (h17.mul_left h37).mul_dvd
    · apply h13.mul_dvd
      · obtain ⟨u, hu⟩ := d1
        refine ⟨3888 * u + 11 * (x : ℤ)^2 + 266 * x + 1995, ?_⟩
        linear_combination 3888 * hu
      · obtain ⟨u, hu⟩ := d3
        refine ⟨1296 * u + 11 * (x : ℤ)^2 + 244 * x + 1529, ?_⟩
        linear_combination 1296 * hu
    · obtain ⟨u, hu⟩ := d7
      refine ⟨144 * u + 11 * (x : ℤ)^2 + 200 * x + 861, ?_⟩
      linear_combination 144 * hu
  · obtain ⟨u, hu⟩ := d9
    refine ⟨48 * u + 11 * (x : ℤ)^2 + 178 * x + 659, ?_⟩
    linear_combination 48 * hu


lemma tower_mod_twelve (s : ℕ) : 10 ^ 2 ^ (s + 1) % 12 = 4 := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [pow_succ (2 : ℕ) (s + 1), pow_mul, Nat.pow_mod, ih]

theorem main : H1 → H2 → type_of% @OMA.S_mo_214595.main := by
  intro heuler hfinite
  apply ((hfinite.insert 1).insert 0).subset
  intro r hr
  change ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime at hr
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
  by_cases hsmall : r < 2
  · omega
  right; right
  have hclass : r % 6 = 3 := by
    by_contra h
    obtain ⟨k, hk, hbad⟩ := excluded_class r (by omega) h
    exact hbad (hr k hk)
  refine ⟨hclass, ?_⟩
  let x : ℕ := 10 ^ 2 ^ r
  have hmod : x % 12 = 4 := by
    obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simpa [x, hs] using tower_mod_twelve s
  have hx : 12 * (x / 12) + 4 = x := by omega
  have h := heuler (x / 12)
  dsimp only at h
  rw [hx] at h
  obtain ⟨d1, d3, d7, d9⟩ := h hr
  exact interpolation_dvd (x := x) (A := 3 ^ (x / 2))
    (hr 1 (by simp)) (hr 3 (by simp)) (hr 7 (by simp)) (hr 9 (by simp))
    (by simpa using d1) (by simpa using d3) (by simpa using d7) (by simpa using d9)

end OMA.R_mo_214595_R2
