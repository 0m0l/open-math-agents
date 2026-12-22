import OMAStatements.S_mo_446506

/-!
# Fourth-power descent and a square-root prime bound for MathOverflow 446506

Source: https://mathoverflow.net/questions/446506
Credit: @PengbiaoXuEPFL

A fourth-power factor can always be removed from a number congruent to 5
modulo 16. For the remaining cores, subtract a trial fourth power and remove
the factor of four when the trial root is odd. The result is 1 modulo 4.
Its two-square test needs only the inert prime divisors up to its square root:
a lone larger inert divisor would leave a smaller cofactor that is both a sum
of two squares and 3 modulo 4.
-/

namespace OMA.R_mo_446506_R2

private theorem fourth_mod (z : ℕ) : z^4 % 16 = 0 ∨ z^4 % 16 = 1 := by
  have table : ∀ i : Fin 16, i.val^4 % 16 = 0 ∨ i.val^4 % 16 = 1 := by decide
  have h := table ⟨z%16, by omega⟩
  simpa only [Fin.val_mk, ← Nat.pow_mod] using h

private theorem normalized_mod {n z : ℕ} (hn : n % 16 = 5) (hz : z^4 < n) :
    (if z^4 % 16 = 0 then n-z^4 else (n-z^4)/4) % 4 = 1 := by
  rcases fourth_mod z with h | h
  · simp only [h, if_true]
    omega
  · simp only [h, Nat.one_ne_zero, if_false]
    omega

/-- All fourth-power-free cores with obstructed shifts 0, 1 and 2 admit a
larger shift passing the bounded prime test. -/
def H1 : Prop := ∀ n : ℕ, n % 16 = 5 → (∀ p : ℕ, p.Prime → ¬ p^4 ∣ n) →
  let test (z : ℕ) : Prop :=
    let r := if z^4 % 16 = 0 then n-z^4 else (n-z^4)/4
    ∀ p ∈ r.primeFactors, p % 4 = 3 → p*p ≤ r → Even (padicValNat p r)
  (∀ z : ℕ, z ≤ 2 → z^4 < n → ¬ test z) →
    ∃ z : ℕ, 3 ≤ z ∧ z^4 < n ∧ test z

/-- The exact sum-of-two-squares criterion for a number congruent to 1
modulo 4 only needs the inert primes at most its square root. -/
def H2 : Prop := ∀ r : ℕ, r % 4 = 1 →
  ((∀ p ∈ r.primeFactors, p % 4 = 3 → p*p ≤ r → Even (padicValNat p r)) ↔
    ∃ x y : ℕ, r = x^2+y^2)

theorem of_pass (sieve : H2) {n z : ℕ} (hn : n % 16 = 5) (hz : z^4 < n)
    (h : let r := if z^4 % 16 = 0 then n-z^4 else (n-z^4)/4
         ∀ p ∈ r.primeFactors, p % 4 = 3 → p*p ≤ r → Even (padicValNat p r)) :
    ∃ x y w : ℕ, n = x^2+y^2+w^4 := by
  obtain ⟨x, y, e⟩ := (sieve _ (normalized_mod hn hz)).mp h
  rcases fourth_mod z with h | h
  · simp only [h, if_true] at e
    exact ⟨x, y, z, by omega⟩
  · simp only [h, Nat.one_ne_zero, if_false] at e
    refine ⟨2*x, 2*y, z, ?_⟩
    have hxy : n-z^4 = 4*(x^2+y^2) := by omega
    calc n = (n-z^4)+z^4 := by omega
         _ = (2*x)^2+(2*y)^2+z^4 := by rw [hxy]; ring

theorem lift_fourth {n d : ℕ} (h : ∃ x y z : ℕ, n = x^2+y^2+z^4) :
    ∃ x y z : ℕ, d^4*n = x^2+y^2+z^4 := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact ⟨d^2*x, d^2*y, d*z, by ring⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_446506.main := by
  intro core sieve
  have all (n : ℕ) : n % 16 = 5 → ∃ x y z : ℕ, n = x^2+y^2+z^4 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ n
      · by_contra bad
        have none (z : ℕ) (hz : z^4 < n) := mt (of_pass sieve hn hz) bad
        obtain ⟨z, _, hz, good⟩ := core n hn free (fun z _ hz => none z hz)
        exact none z hz good
      · push Not at free
        obtain ⟨p, hp, t, ht⟩ := free
        have hp4 : p^4 % 16 = 1 := by
          rcases fourth_mod p with h0 | h1
          · rw [ht, Nat.mul_mod, h0] at hn
            norm_num at hn
          · exact h1
        have h5 : t % 16 = 5 := by
          rw [ht, Nat.mul_mod, hp4, one_mul, Nat.mod_mod] at hn
          exact hn
        have tpos : 0 < t := by omega
        have p4gt : 1 < p^4 := one_lt_pow₀ hp.one_lt (by decide)
        have tlt : t < n := by
          rw [ht]
          simpa using Nat.mul_lt_mul_of_pos_right p4gt tpos
        rw [ht]
        exact lift_fourth (ih t tlt h5)
  intro a
  exact all (16*a+5) (by omega)

end OMA.R_mo_446506_R2
