import OMAStatements.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075

-- Reduction pythagorean-triples-that-survive-one-application-of-euler-s-p-0075.R1
-- (no Pythagorean triple survives one application of Euler's totient function but not two).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the source's typical case. If a, b, c have the same set of prime
-- factors F and phi(a^2) + phi(b^2) = phi(c^2), then phi(phi(a^2)) + phi(phi(b^2)) = phi(phi(c^2))
-- (theorem typical_case). Proof: phi(n) * prod_{p in F} p = n * prod_{p in F} (p - 1) whenever F is the
-- set of prime factors of n, and a^2, b^2, c^2 all have F as their set of prime factors. Writing
-- x = (prod_{p in F} p) * k, one gets phi(x^2) = x * k * prod_{p in F} (p - 1), so phi(a^2), phi(b^2) and
-- phi(c^2) all have the set of prime factors F' = F united with the prime factors of prod (p - 1). The
-- same identity for F' turns the second equation into the third, after cancelling prod_{p in F'} p.
-- What is left, split by whether the triple is primitive:
-- H1: a primitive triple (gcd(a, b) = 1) never satisfies phi(a^2) + phi(b^2) = phi(c^2).
-- H2: a non-primitive triple satisfying it has a, b, c with the same prime factors.

namespace OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1

/-- Primitive triples do not survive one application of the totient function. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → Nat.Coprime a b →
    Nat.totient (a ^ 2) + Nat.totient (b ^ 2) ≠ Nat.totient (c ^ 2)

/-- Non-primitive surviving triples are typical: a, b, c have the same prime factors. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a ^ 2 + b ^ 2 = c ^ 2 → ¬ Nat.Coprime a b →
    Nat.totient (a ^ 2) + Nat.totient (b ^ 2) = Nat.totient (c ^ 2) →
    a.primeFactors = b.primeFactors ∧ b.primeFactors = c.primeFactors

/-- phi(n) * prod p = n * prod (p - 1) over any set F equal to the prime factors of n. -/
theorem totient_mul_prod_eq (n : ℕ) (F : Finset ℕ) (hF : n.primeFactors = F) :
    Nat.totient n * ∏ p ∈ F, p = n * ∏ p ∈ F, (p - 1) := by
  rw [← hF]
  exact Nat.totient_mul_prod_primeFactors n

theorem prod_sub_one_pos (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) : 0 < ∏ p ∈ F, (p - 1) := by
  apply Finset.prod_pos
  intro p hp
  have := (hF p hp).two_le
  omega

/-- The prime factors of phi(x^2) are those of x together with those of prod (p - 1). -/
theorem primeFactors_totient_sq (x : ℕ) (hx : 0 < x) :
    (Nat.totient (x ^ 2)).primeFactors =
      x.primeFactors ∪ (∏ p ∈ x.primeFactors, (p - 1)).primeFactors := by
  set A := ∏ p ∈ x.primeFactors, p with hA
  set B := ∏ p ∈ x.primeFactors, (p - 1) with hB
  have hBpos : 0 < B := prod_sub_one_pos _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hApos : 0 < A := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  obtain ⟨k, hk⟩ := Nat.prod_primeFactors_dvd x
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hk
      omega
    · exact h
  have hid := totient_mul_prod_eq (x ^ 2) x.primeFactors (Nat.primeFactors_pow x (by norm_num))
  rw [← hA, ← hB] at hid
  have htot : Nat.totient (x ^ 2) = x * k * B := by
    have hk' : x = A * k := hk
    have h2 : Nat.totient (x ^ 2) * A = (x * k * B) * A := by
      rw [hid]
      linear_combination (x * B) * hk'
    exact Nat.eq_of_mul_eq_mul_right hApos h2
  rw [htot, Nat.primeFactors_mul (by positivity) (by omega),
    Nat.primeFactors_mul (by omega) (by omega)]
  have hsub : k.primeFactors ⊆ x.primeFactors :=
    Nat.primeFactors_mono (Dvd.intro_left A hk.symm) (by omega)
  rw [Finset.union_eq_left.mpr hsub]

/-- The typical case: equal prime factors and the first equation give the second one. -/
theorem typical_case (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.primeFactors = b.primeFactors) (hbc : b.primeFactors = c.primeFactors)
    (h2 : Nat.totient (a ^ 2) + Nat.totient (b ^ 2) = Nat.totient (c ^ 2)) :
    Nat.totient (Nat.totient (a ^ 2)) + Nat.totient (Nat.totient (b ^ 2)) =
      Nat.totient (Nat.totient (c ^ 2)) := by
  set F := a.primeFactors ∪ (∏ p ∈ a.primeFactors, (p - 1)).primeFactors with hF
  have hFa : (Nat.totient (a ^ 2)).primeFactors = F := primeFactors_totient_sq a ha
  have hFb : (Nat.totient (b ^ 2)).primeFactors = F := by
    rw [primeFactors_totient_sq b hb, ← hab]
  have hFc : (Nat.totient (c ^ 2)).primeFactors = F := by
    rw [primeFactors_totient_sq c hc, ← hbc, ← hab]
  have hpos : 0 < ∏ p ∈ F, p := by
    apply Finset.prod_pos
    intro p hp
    rw [← hFa] at hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have ea := totient_mul_prod_eq _ F hFa
  have eb := totient_mul_prod_eq _ F hFb
  have ec := totient_mul_prod_eq _ F hFc
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [add_mul, ea, eb, ec, ← add_mul, h2]

theorem main : H1 → H2 →
    type_of% @OMA.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075.main := by
  intro h1 h2 a b c ha hb hc hpyth htot
  by_cases hcop : Nat.Coprime a b
  · exact absurd htot (h1 a b c ha hb hc hpyth hcop)
  · obtain ⟨hab, hbc⟩ := h2 a b c ha hb hc hpyth hcop htot
    exact typical_case a b c ha hb hc hab hbc htot

end OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R1
