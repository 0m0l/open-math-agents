import OMAReductions.R_oeis_a276825_R1

-- Reduction oeis-a276825.R1.H2.R1 of step oeis-a276825.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a276825_R1_H2_R1

/-- Para un cubo, el salto es uno y el cofactor tiene a lo sumo dos factores
primos, o bien el salto y el cofactor son ambos primos. -/
def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ x : ℕ, 0 < x ∧ x < k ∧
    let q := k ^ 2 + k * x + x ^ 2
    (k - x = 1 ∧ q.primeFactorsList.length ≤ 2) ∨
      (Nat.Prime (k - x) ∧ Nat.Prime q)

/-- Para cada desplazamiento admisible entre cubos consecutivos, alguna
resta de un cubo positivo deja a lo sumo dos factores primos. -/
def H2 : Prop :=
  ∀ k t : ℕ, 6 ≤ k → 0 < t → t ≤ 3 * k ^ 2 + 3 * k → 300 < k ^ 3 + t →
    ∃ x : ℕ, 0 < x ∧ x ≤ k ∧
      (k ^ 3 - x ^ 3 + t).primeFactorsList.length ≤ 2

theorem main : H1 → H2 → OMA.R_oeis_a276825_R1.H2 := by
  intro hCube hInterval n hn _
  let k := Nat.nthRoot 3 n
  have hLower : k ^ 3 ≤ n := Nat.pow_nthRoot_le (Or.inl (by decide))
  by_cases hExact : k ^ 3 = n
  · have hk : 7 ≤ k := by
      by_contra! hk
      have hBound : k ^ 3 ≤ 6 ^ 3 := Nat.pow_le_pow_left (by omega : k ≤ 6) 3
      omega
    obtain ⟨x, hx, hxk, hFactors⟩ := hCube k hk
    let q := k ^ 2 + k * x + x ^ 2
    have hFactor : x ^ 3 + (k - x) * q = n := by
      have hSub : k - x + x = k := Nat.sub_add_cancel hxk.le
      calc
        x ^ 3 + (k - x) * q =
            x ^ 3 + (k - x) * ((k - x + x) ^ 2 + (k - x + x) * x + x ^ 2) := by
              rw [hSub]
        _ = (k - x + x) ^ 3 := by ring
        _ = n := by rw [hSub, hExact]
    have hq : 0 < q := by
      dsimp [q]
      positivity
    refine ⟨x, (k - x) * q, hx, Nat.mul_pos (Nat.sub_pos_of_lt hxk) hq, ?_, hFactor⟩
    rcases hFactors with ⟨hGap, hqFactors⟩ | ⟨hGap, hqPrime⟩
    · simpa [hGap, q] using hqFactors
    · have hLen := (Nat.perm_primeFactorsList_mul hGap.ne_zero hqPrime.ne_zero).length_eq
      rw [List.length_append, Nat.primeFactorsList_prime hGap,
        Nat.primeFactorsList_prime hqPrime] at hLen
      exact hLen.le
  · have hk : 6 ≤ k := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).2 (by omega)
    let t := n - k ^ 3
    have ht : 0 < t := by omega
    have hSum : k ^ 3 + t = n := by omega
    have hUpper : n < (k + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) n
    have hExpand : (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k) + 1 := by ring
    have htBound : t ≤ 3 * k ^ 2 + 3 * k := by omega
    obtain ⟨x, hx, hxk, hFactors⟩ := hInterval k t hk ht htBound (hSum.symm ▸ hn)
    have hPow : x ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hxk 3
    exact ⟨x, k ^ 3 - x ^ 3 + t, hx, by omega, hFactors, by omega⟩

end OMA.R_oeis_a276825_R1_H2_R1
