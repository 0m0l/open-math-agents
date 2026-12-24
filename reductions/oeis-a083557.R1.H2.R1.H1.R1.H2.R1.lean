import OMAReductions.R_oeis_a083557_R1_H2_R1_H1_R1

/-! If the third iterate does not fall below the start, its cofactor in
`3*q+2` is 1 or 5. The latter case is possible only on the initial cofactor-5
branch. In that case the fourth iterate falls below the start unless
`3*r+2` itself is prime. -/
namespace OMA.R_oeis_a083557_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a083557

private lemma greatest_factor {N : ℕ} (h : 2 ≤ N) :
    (gpf N).Prime ∧ gpf N ∣ N := by
  have hm : N.minFac ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩
  have hh := Finset.sup_mem_of_nonempty (f := id) (show N.primeFactors.Nonempty from ⟨_, hm⟩)
  have hg : gpf N ∈ N.primeFactors := by simpa [gpf] using hh
  exact ⟨(Nat.mem_primeFactors.mp hg).1, (Nat.mem_primeFactors.mp hg).2.1⟩

private lemma gpf_pair {q c : ℕ} (hq : q.Prime) (hc : c.Prime) (hle : c ≤ q) :
    gpf (q*c) = q := by
  simp [gpf, Nat.primeFactors_mul hq.ne_zero hc.ne_zero, hq.primeFactors,
    hc.primeFactors, max_eq_left hle]

private lemma cofactor_cases {x y k : ℕ} (hx : x % 2 = 1)
    (eqn : 3*x+2 = y*k) (hk : k < 6) : k = 1 ∨ k = 5 := by
  interval_cases k <;> omega

/-- Outside the two prime-chain obstructions, the third or the fourth iterate
already witnesses descent. -/
theorem short_descent {m q : ℕ} (hm : 10000 ≤ m) (hp : (3*m+2).Prime)
    (hq : q.Prime) (hmq : m ≤ q) (hco : 9*m+8 = q*5 ∨ 9*m+8 = q*7)
    (hthird : ¬ (3*q+2).Prime)
    (hex : ¬ ∃ r : ℕ, 9*m+8 = q*5 ∧ r.Prime ∧ m ≤ r ∧ 3*q+2 = r*5 ∧ (3*r+2).Prime) :
    (0 < orbit m 3 ∧ orbit m 3 < m) ∨ (0 < orbit m 4 ∧ orbit m 4 < m) := by
  have o₂ : orbit m 2 = q := by
    change gpf (3 * gpf (3*m+2) + 2) = q
    rw [show gpf (3*m+2) = 3*m+2 by simp [gpf, hp.primeFactors]]
    rw [show 3*(3*m+2)+2 = 9*m+8 by omega]
    rcases hco with h | h
    · rw [h, gpf_pair (c := 5) hq (by decide) (by omega)]
    · rw [h, gpf_pair (c := 7) hq (by decide) (by omega)]
  let r := gpf (3*q+2)
  obtain ⟨hr, k, hk⟩ := greatest_factor (N := 3*q+2) (by omega)
  change 3*q+2 = r*k at hk
  change r.Prime at hr
  have o₃ : orbit m 3 = r := by change gpf (3*orbit m 2+2) = r; rw [o₂]
  by_cases hsmall : r < m
  · left
    rw [o₃]
    exact ⟨hr.pos, hsmall⟩
  have hk6 : k < 6 := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    rcases hco with h | h <;> omega
  have h5 : k = 5 := by
    rcases cofactor_cases (hq.mod_two_eq_one_iff_ne_two.mpr (by omega)) hk hk6 with h | h
    · subst k
      simp at hk
      exact (hthird (hk.symm ▸ hr)).elim
    · exact h
  subst k
  have hf : 9*m+8 = q*5 := by rcases hco with h | h <;> omega
  by_cases hfourth : (3*r+2).Prime
  · exact (hex ⟨r, hf, hr, by omega, hk, hfourth⟩).elim
  let s := gpf (3*r+2)
  obtain ⟨hs, l, hl⟩ := greatest_factor (N := 3*r+2) (by omega)
  change 3*r+2 = s*l at hl
  change s.Prime at hs
  have o₄ : orbit m 4 = s := by change gpf (3*orbit m 3+2) = s; rw [o₃]
  right
  rw [o₄]
  refine ⟨hs.pos, ?_⟩
  by_contra! hlarge
  have hl4 : l < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left s h
    omega
  rcases cofactor_cases (hr.mod_two_eq_one_iff_ne_two.mpr (by omega)) hl (by omega) with h | h
  · subst l
    simp at hl
    exact hfourth (hl.symm ▸ hs)
  · omega

/-- A prime third iterate, for either initial cofactor. -/
def H1 : Prop := ∀ m q : ℕ, 10000 ≤ m → m % 2 = 1 → (3*m+2).Prime →
    q.Prime → m ≤ q → (9*m+8 = q*5 ∨ 9*m+8 = q*7) →
    (3*q+2).Prime → ∃ i, 0 < orbit m i ∧ orbit m i < m

/-- The exceptional pair of successive cofactor-5 steps and a prime fourth iterate. -/
def H2 : Prop := ∀ m q r : ℕ, 10000 ≤ m → m % 2 = 1 → (3*m+2).Prime →
    q.Prime → m ≤ q → 9*m+8 = q*5 → r.Prime → m ≤ r →
    3*q+2 = r*5 → (3*r+2).Prime → ∃ i, 0 < orbit m i ∧ orbit m i < m

theorem main : H1 → H2 → OMA.R_oeis_a083557_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ m q hm hodd hp hq hmq hco
  change ∃ i, 0 < orbit m i ∧ orbit m i < m
  by_cases hthird : (3*q+2).Prime
  · exact h₁ m q hm hodd hp hq hmq hco hthird
  by_cases hex : ∃ r : ℕ, 9*m+8 = q*5 ∧ r.Prime ∧ m ≤ r ∧ 3*q+2 = r*5 ∧ (3*r+2).Prime
  · obtain ⟨r, hf, hr, hmr, hqr, hfourth⟩ := hex
    exact h₂ m q r hm hodd hp hq hmq hf hr hmr hqr hfourth
  · rcases short_descent hm hp hq hmq hco hthird hex with h | h
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩

end OMA.R_oeis_a083557_R1_H2_R1_H1_R1_H2_R1
