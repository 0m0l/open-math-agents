import OMAReductions.R_oeis_a100348_R1

/-!
# More residue exclusions for A100348's odd multiples of three

Source: https://oeis.org/A100348
Credit: @kimihiro64. Uses the proper-divisor lemma of @Value-DD's R1.

Every new row records a modulus and its finite exponent range. One proper
divisor suffices, so the modulus may be used without an assumed prime-order
argument. The two outstanding branches both retain all seven new exclusions.
-/

namespace OMA.R_oeis_a100348_R1_H1_R1

private def orbit (p e : ℕ) : Finset ℕ :=
  (Finset.Icc 1 e).image (fun k => 4 ^ k % p)

private def rows : Finset (ℕ × ℕ) :=
  {(19, 9), (23, 11), (29, 14), (41, 10), (73, 9), (241, 12), (257, 8)}

private def Escapes (n : ℕ) : Prop :=
  ∀ r ∈ rows, n % r.1 ∉ orbit r.1 r.2

private def Old (n : ℕ) : Prop :=
  n % 2 = 1 ∧ n % 3 = 0 ∧
  n % 5 ∉ ({1, 4} : Finset ℕ) ∧ n % 7 ∉ ({1, 2, 4} : Finset ℕ) ∧
  n % 11 ∉ ({1, 3, 4, 5, 9} : Finset ℕ) ∧ n % 13 ∉ ({1, 3, 4, 9, 10, 12} : Finset ℕ) ∧
  n % 17 ∉ ({1, 4, 13, 16} : Finset ℕ) ∧ n % 31 ∉ ({1, 2, 4, 8, 16} : Finset ℕ) ∧
  n % 43 ∉ ({1, 4, 11, 16, 21, 35, 41} : Finset ℕ)

private def Failure (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ 4 ^ k < n ∧ ¬ (n - 4 ^ k).Prime

private lemma row_bounds (r : ℕ × ℕ) (hr : r ∈ rows) :
    2 ≤ r.1 ∧ r.1 ≤ 257 ∧ r.2 ≤ 14 := by
  simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h <;> subst r <;> norm_num

/-- One image checks each modular row, using the same strict cutoff. -/
theorem new_orbits_excluded (n : ℕ) (hn : 268435714 ≤ n)
    (good : ∀ k : ℕ, 0 < k → 4 ^ k < n → (n - 4 ^ k).Prime) : Escapes n := by
  intro r hr hx
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hx
  have hb := Finset.mem_Icc.mp hk
  obtain ⟨hp, hpm, hem⟩ := row_bounds r hr
  have hpw : 4 ^ k ≤ (4 : ℕ) ^ 14 :=
    Nat.pow_le_pow_right (by decide) (le_trans hb.2 hem)
  have hcut : 4 ^ k + r.1 < n := by
    norm_num at hpw
    omega
  exact OMA.R_oeis_a100348_R1.kill n k r.1 hb.1 hcut he.symm hp good

/-- Sizes of the seven distinct finite power-residue images. -/
theorem orbit_sizes :
    (orbit 19 9).card = 9 ∧ (orbit 23 11).card = 11 ∧
    (orbit 29 14).card = 14 ∧ (orbit 41 10).card = 10 ∧
    (orbit 73 9).card = 9 ∧ (orbit 241 12).card = 12 ∧ (orbit 257 8).card = 8 := by
  decide

/-- Large odd multiples of three and nineteen that escape both modular sieves. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Old n → Escapes n → n % 19 = 0 → Failure n

/-- Large odd multiples of three prime to nineteen that escape both modular sieves. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Old n → Escapes n → n % 19 ≠ 0 → Failure n

theorem main : H1 → H2 → OMA.R_oeis_a100348_R1.H1 := by
  classical
  rintro ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
  refine ⟨max 268435714 (max N₁ N₂), ?_⟩
  intro n hn c2 c3 c5 c7 c11 c13 c17 c31 c43
  change Failure n
  by_contra h
  have good : ∀ k : ℕ, 0 < k → 4 ^ k < n → (n - 4 ^ k).Prime := by
    intro k hk hb
    by_contra hp
    exact h ⟨k, hk, hb, hp⟩
  have hcut := le_trans (le_max_left 268435714 (max N₁ N₂)) hn
  have hN := le_trans (le_max_right 268435714 (max N₁ N₂)) hn
  have ho : Old n := ⟨c2, c3, c5, c7, c11, c13, c17, c31, c43⟩
  have hs := new_orbits_excluded n hcut good
  by_cases hn19 : n % 19 = 0
  · exact h (h₁ n (le_trans (le_max_left N₁ N₂) hN) ho hs hn19)
  · exact h (h₂ n (le_trans (le_max_right N₁ N₂) hN) ho hs hn19)

end OMA.R_oeis_a100348_R1_H1_R1

