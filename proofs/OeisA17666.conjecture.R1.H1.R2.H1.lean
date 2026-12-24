import OMAReductions.R_OeisA17666_conjecture_R1_H1_R2

/-!
# Step H1 of reduction OeisA17666.conjecture.R1.H1.R2: Euler's form

Induction over coprime prime-power factorizations, carrying both facts for odd `n`:
`σ n` odd forces a square, and `σ n ≡ 2 (mod 4)` forces `p ^ e * m ^ 2` with `p ≡ e ≡ 1 (mod 4)`,
`p ∤ m`. Prime powers are settled by geometric sums modulo 4. Written from scratch.
-/

namespace OMA.P_OeisA17666_conjecture_R1_H1_R2_H1

open scoped ArithmeticFunction.sigma

/-- Geometric sums of a base `≡ 1 (mod 4)` modulo `4`. -/
theorem geom_mod4_one {p : ℕ} (hp : p % 4 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 4 = n % 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := Nat.add_mod (∑ i ∈ Finset.range n, p ^ i) (p ^ n) 4
    have hpn : p ^ n % 4 = 1 := by rw [Nat.pow_mod, hp]; simp
    rw [Finset.sum_range_succ, hs, ih, hpn]
    omega

/-- Geometric sums of a base `≡ 3 (mod 4)` modulo `4`. -/
theorem geom_mod4_three {p : ℕ} (hp : p % 4 = 3) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 4 = n % 2 ∧
      p ^ n % 4 = (if n % 2 = 0 then 1 else 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := Nat.add_mod (∑ i ∈ Finset.range n, p ^ i) (p ^ n) 4
    have hm : p ^ (n + 1) % 4 = (p ^ n % 4) * (p % 4) % 4 := by rw [pow_succ, Nat.mul_mod]
    rw [Finset.sum_range_succ, hs, h1, hm, h2, hp]
    split_ifs <;> omega

/-- The divisor sum of an odd prime power modulo `4`. -/
theorem pp_case {p k : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) :
    (σ 1 (p ^ k) % 2 = 1 → k % 2 = 0) ∧ (σ 1 (p ^ k) % 4 = 2 → p % 4 = 1 ∧ k % 4 = 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h | h
  · have := geom_mod4_one h (k + 1)
    exact ⟨fun h2 => by omega, fun h2 => ⟨h, by omega⟩⟩
  · obtain ⟨h1, -⟩ := geom_mod4_three h (k + 1)
    exact ⟨fun h2 => by omega, fun h2 => by omega⟩

theorem mul_mod2 {x y : ℕ} (h : x * y % 2 = 1) : x % 2 = 1 ∧ y % 2 = 1 := by
  have := Nat.mul_mod x y 2
  have hx : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hy : y % 2 < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, x % 2 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, y % 2 = v := ⟨_, rfl⟩
  rw [hu, hv] at this
  rw [hu] at hx
  rw [hv] at hy
  interval_cases u <;> interval_cases v <;> omega

theorem mul_mod4 {x y : ℕ} (h : x * y % 4 = 2) :
    (x % 2 = 1 ∧ y % 4 = 2) ∨ (x % 4 = 2 ∧ y % 2 = 1) := by
  have := Nat.mul_mod x y 4
  have hx : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hy : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
  obtain ⟨u, hu⟩ : ∃ u, x % 4 = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, y % 4 = v := ⟨_, rfl⟩
  rw [hu, hv] at this
  rw [hu] at hx
  rw [hv] at hy
  interval_cases u <;> interval_cases v <;> omega

/-- The Euler form `p ^ e * m ^ 2`. -/
def EForm (n : ℕ) : Prop :=
  ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ ¬ p ∣ m ∧ n = p ^ e * m ^ 2

/-- A square times an Euler form, coprime, is an Euler form. -/
theorem eform_mul {a b : ℕ} (hcop : Nat.Coprime a b) (ha : IsSquare a) (hb : EForm b) :
    EForm (a * b) := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨p, e, m, hp, hp4, he4, hpm, rfl⟩ := hb
  have hpb : p ∣ p ^ e * m ^ 2 :=
    dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hpr : ¬ p ∣ r := by
    intro hpr
    have hpa : p ∣ r * r := dvd_mul_of_dvd_left hpr r
    have : p ∣ Nat.gcd (r * r) (p ^ e * m ^ 2) := Nat.dvd_gcd hpa hpb
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact hp.not_dvd_one this
  refine ⟨p, e, r * m, hp, hp4, he4, ?_, by ring⟩
  intro h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · exact hpr h
  · exact hpm h

/-- Odd `n`: odd divisor sum forces a square; divisor sum `≡ 2 (mod 4)` forces the Euler form. -/
theorem euler_form : ∀ n : ℕ, Odd n →
    (σ 1 n % 2 = 1 → IsSquare n) ∧ (σ 1 n % 4 = 2 → EForm n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp2 : p % 2 = 1 := by
      have h := Nat.odd_iff.1 hodd
      by_contra hc
      have h2 : 2 ∣ p := by omega
      have : 2 ∣ p ^ k := dvd_pow h2 (by omega)
      omega
    obtain ⟨c1, c2⟩ := pp_case (k := k) hp hp2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hk2 := c1 h
      refine ⟨p ^ (k / 2), ?_⟩
      rw [← pow_add]
      congr 1
      omega
    · obtain ⟨h1, h2⟩ := c2 h
      exact ⟨p, k, 1, hp, h1, h2, hp.not_dvd_one, by ring⟩
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _
    refine ⟨fun _ => ⟨1, rfl⟩, fun h => ?_⟩
    simp at h
  | coprime a b _ _ hcop iha ihb =>
    intro hodd
    obtain ⟨hoa, hob⟩ := Nat.odd_mul.1 hodd
    obtain ⟨sa, fa⟩ := iha hoa
    obtain ⟨sb, fb⟩ := ihb hob
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := mul_mod2 h
      exact (sa h1).mul (sb h2)
    · rcases mul_mod4 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact eform_mul hcop (sa h1) (fb h2)
      · rw [mul_comm]
        exact eform_mul hcop.symm (sb h2) (fa h1)

/-- Euler: an odd `n` with `σ n ≡ 2 (mod 4)` is `p ^ e * m ^ 2` with `p ≡ e ≡ 1 (mod 4)`,
`p ∤ m`. -/
theorem H1_holds : OMA.R_OeisA17666_conjecture_R1_H1_R2.H1 := by
  intro n hodd h
  exact (euler_form n hodd).2 h

end OMA.P_OeisA17666_conjecture_R1_H1_R2_H1

theorem OMA.solution : OMA.R_OeisA17666_conjecture_R1_H1_R2.H1 :=
  OMA.P_OeisA17666_conjecture_R1_H1_R2_H1.H1_holds
