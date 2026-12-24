import OMAStatements.S_mo_245115

/-!
# A squarefree reduction for the Mersenne Carmichael problem

Credit: @bigdegenenergy.

The Chinese remainder formula reduces the squarefree case to a common
multiple of the shifted primes. The remaining construction asks for the
particular common multiple `⌊√n⌋!` at unbounded Mersenne exponents.
-/

namespace OMA.R_mo_245115_R1

/-- The Carmichael formula for squarefree moduli. -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m →
    Monoid.exponent (ZMod m)ˣ = m.primeFactors.lcm (fun p => p - 1)

/-- The remaining shifted-prime construction, with squarefreeness at the same witnesses. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N < n ∧ Squarefree (2 ^ n - 1 : ℕ) ∧
    ∀ p : ℕ, p.Prime → p ∣ (2 ^ n - 1 : ℕ) → p - 1 ∣ (Nat.sqrt n).factorial

/-- CRT, followed by cyclicity of the prime-field unit groups. -/
theorem squarefree_carmichael_formula : H1 := by
  intro m hm
  have hexp (p : ℕ) (hp : p.Prime) : Monoid.exponent (ZMod p)ˣ = p - 1 := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units]
  have e : ZMod m ≃+* (∀ p : m.primeFactors, ZMod (p : ℕ)) :=
    (ZMod.equivPi m hm.ne_zero).trans (RingEquiv.piCongrRight (fun p => by
      have h := Nat.factorization_eq_one_of_squarefree hm
        (Nat.prime_of_mem_primeFactors p.property) (Nat.dvd_of_mem_primeFactors p.property)
      rw [h, pow_one]))
  rw [Monoid.exponent_eq_of_mulEquiv ((Units.mapEquiv e.toMulEquiv).trans MulEquiv.piUnits),
    Monoid.exponent_pi]
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro p _
    rw [hexp _ (Nat.prime_of_mem_primeFactors p.property)]
    exact Finset.dvd_lcm p.property
  · apply Finset.lcm_dvd
    intro p hp
    let q : m.primeFactors := ⟨p, hp⟩
    rw [← hexp p (Nat.prime_of_mem_primeFactors hp)]
    exact Finset.dvd_lcm (Finset.mem_univ q)

/-- The logarithm of the square-root factorial is at most `4 n^(3/4)`. -/
private theorem factorial_sqrt_eventually (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M < n →
      ((Nat.sqrt n).factorial : ℝ) ≤ (2 : ℝ) ^ (ε * n) := by
  let δ := ε * Real.log 2
  have hδ : 0 < δ := mul_pos hε (Real.log_pos (by norm_num))
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 / δ) ^ (4 : ℕ))
  refine ⟨M, ?_⟩
  intro n hn
  have hnR : (M : ℝ) < n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  let x : ℝ := (n : ℝ) ^ ((4 : ℝ)⁻¹)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0 _
  have hx4 : x ^ (4 : ℕ) = (n : ℝ) := Real.rpow_inv_natCast_pow (n := 4) hn0 (by decide)
  have hxlarge : 4 / δ ≤ x := by
    have hc : 0 ≤ 4 / δ := by positivity
    calc
      4 / δ = ((4 / δ) ^ (4 : ℕ)) ^ ((4 : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (n := 4) hc (by decide)).symm
      _ ≤ x := Real.rpow_le_rpow (pow_nonneg hc _) ((hM.trans hnR).le) (by norm_num)
  have h4 : 4 ≤ δ * x := by
    have h := (div_le_iff₀ hδ).mp hxlarge
    simpa only [mul_comm x δ] using h
  have hsqrt : Real.sqrt (n : ℝ) = x ^ (2 : ℕ) := by
    have hh : (x ^ (2 : ℕ)) ^ (2 : ℕ) = (n : ℝ) := by rw [← pow_mul]; exact hx4
    rw [← hh, Real.sqrt_sq (sq_nonneg x)]
  let k := Nat.sqrt n
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le_self n
  have hkpow : (k.factorial : ℝ) ≤ (n : ℝ) ^ k := calc
    (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (n : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn _
  have hkpos : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hlog : Real.log (n : ℝ) ≤ 4 * x := by
    have h := Real.log_natCast_le_rpow_div n (ε := (4 : ℝ)⁻¹) (by norm_num)
    change Real.log (n : ℝ) ≤ 4 * ((n : ℝ) ^ ((4 : ℝ)⁻¹))
    simpa only [div_eq_mul_inv, inv_inv, mul_comm (4 : ℝ)] using h
  have hkx : (k : ℝ) ≤ x ^ (2 : ℕ) := hsqrt ▸ Real.nat_sqrt_le_real_sqrt
  apply Real.le_rpow_of_log_le (by norm_num)
  calc
    Real.log (k.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ k) := Real.log_le_log hkpos hkpow
    _ = k * Real.log n := Real.log_pow _ _
    _ ≤ x ^ (2 : ℕ) * (4 * x) :=
      mul_le_mul hkx hlog (Real.log_natCast_nonneg n) (sq_nonneg x)
    _ = 4 * (x ^ (2 : ℕ) * x) := by ring
    _ ≤ (δ * x) * (x ^ (2 : ℕ) * x) :=
      mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg x) hx0)
    _ = δ * x ^ (4 : ℕ) := by ring
    _ = (ε * n) * Real.log 2 := by rw [hx4]; dsimp [δ]; ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_245115.main := by
  intro h1 h2 ε hε N
  obtain ⟨M, hM⟩ := factorial_sqrt_eventually ε hε
  obtain ⟨n, hn, hs, hp⟩ := h2 (max N M)
  refine ⟨n, (le_max_left N M).trans_lt hn, ?_⟩
  have hd : Monoid.exponent (ZMod (2 ^ n - 1))ˣ ∣ (Nat.sqrt n).factorial := by
    rw [h1 _ hs]
    exact Finset.lcm_dvd fun p h => hp p (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)
  change (Monoid.exponent (ZMod (2 ^ n - 1))ˣ : ℝ) ≤ _
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _) hd)).trans
    (hM n ((le_max_right N M).trans_lt hn))

end OMA.R_mo_245115_R1
