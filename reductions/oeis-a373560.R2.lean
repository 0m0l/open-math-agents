import OMAStatements.S_oeis_a373560

-- Credit: @RoaringRagnar
/-!
The forms come from A141621, desk note #2359612 and @para1lel's
construction in #2368917. Here the split is between local admissibility on
one progression and a special case of the simultaneous prime-values conjecture.
Avoiding each fixed prime is unconditional. Prime values together remain open.
-/
namespace OMA.R_oeis_a373560_R2

/-- All five factors are simultaneously units at each prime, with one common
progression for the parameter. The witness on it may depend on the prime. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (p % 8 = 1 ∨ p % 8 = 7) →
    ∃ A : ℕ, ∀ r : ℕ, r.Prime → ∃ t a b c d : ℕ,
      t ≡ A [MOD 13500*p^3] ∧ 2*t^2 = 1+p^2*a ∧
      2*t^2+1 = 9*b ∧ t^2+1 = 2*c ∧ 2*t^2+3 = 25*d ∧ ¬ r ∣ t*a*b*c*d

/-- A local-to-global prime-values problem for one linear and four quadratic
forms. This asks for a single prime tuple beyond the small exceptional factors. -/
def H2 : Prop :=
  ∀ p A : ℕ, p.Prime → 5 < p →
    (∀ r : ℕ, r.Prime → ∃ t a b c d : ℕ,
      t ≡ A [MOD 13500*p^3] ∧ 2*t^2 = 1+p^2*a ∧
      2*t^2+1 = 9*b ∧ t^2+1 = 2*c ∧ 2*t^2+3 = 25*d ∧ ¬ r ∣ t*a*b*c*d) →
    ∃ t a b c d : ℕ, t ≡ A [MOD 13500*p^3] ∧ 2*t^2 = 1+p^2*a ∧
      2*t^2+1 = 9*b ∧ t^2+1 = 2*c ∧ 2*t^2+3 = 25*d ∧
      t.Prime ∧ a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      p < min t (min a (min b (min c d)))

private lemma six {u v n : ℕ} (hu : u.Prime) (hv : v.Prime)
    (hne : u ≠ v) (hn : n = u^2*v) : n.divisors.card = 6 := by
  have hc := ((Nat.coprime_primes hu hv).mpr hne).pow_left 2
  rw [hn, hc.card_divisors_mul, Nat.divisors_prime_pow hu, hv.divisors]
  simp [hv.ne_one.symm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373560.main := by
  intro loc glob p hp h8
  have hg : 5 < p := by have := hp.two_le; omega
  obtain ⟨A,hA⟩ := loc p hp h8
  obtain ⟨t,a,b,c,d,_,ha,hb,hc,hd,ht',ha',hb',hc',hd',hgt⟩ := glob p A hp hg hA
  simp only [lt_min_iff] at hgt
  refine ⟨p^2*a, dvd_mul_right _ _, ?_⟩
  intro i hi
  interval_cases i
  · exact six hp ha' (by omega) rfl
  · apply six ht' Nat.prime_two (by omega)
    rw [mul_comm (t^2)]
    omega
  · apply six Nat.prime_three hb' (by omega)
    norm_num
    omega
  · apply six Nat.prime_two hc' (by omega)
    norm_num
    omega
  · apply six (by decide : Nat.Prime 5) hd' (by omega)
    norm_num
    omega

end OMA.R_oeis_a373560_R2
