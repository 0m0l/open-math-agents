import OMAStatements.S_oeis_a282231

/-!
Use three translates with differences 2a, 3a and 5a. Rescale the successful
pair by 15, 10 or 6 to make the shift always 30a. Each multiplier supplies
two more distinct primes. The extra prime powers tune the divisor count.
-/

namespace OMA.R_oeis_a282231_R1

open OMA.S_oeis_a282231

/-- Passage from arbitrarily large divisor counts to least representatives. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ n : ℕ, Eligible n ∧ N < n.divisors.card) →
    {n : ℕ | Eligible n ∧
      ∀ m < n, Eligible m → signature m ≠ signature n}.Infinite

/-- The arithmetic of each of the three possible rescalings. -/
def H2 : Prop :=
  ∀ c p e x : ℕ, (c = 6 ∨ c = 10 ∨ c = 15) → p.Prime → 15 < p →
    (∃ q r : ℕ, p < q ∧ p < r ∧ q ≠ r ∧ q.Prime ∧ r.Prime ∧ x = p^e * (q*r)) →
    (c*x).divisors.card = 16*(e+1)

/-- Special case of Theorems 1 and 2 of arXiv:2003.03661.
Adjoin one prime power to each of three translates, then ask for
two products of distinct large primes after removing the powers. -/
def H3 : Prop :=
  ∀ b c p s t e : ℕ, 0 < b → b < c → 6 ∣ b → 6 ∣ c →
    c < p → p < s → s < t → p.Prime → s.Prime → t.Prime →
    let hit := fun u x : ℕ =>
      ∃ q r : ℕ, u < q ∧ u < r ∧ q ≠ r ∧ q.Prime ∧ r.Prime ∧ x = u^e * (q*r)
    ∃ x : ℕ, 0 < x ∧ ((hit p x ∧ hit s (x+b)) ∨
      (hit p x ∧ hit t (x+c)) ∨ (hit s (x+b) ∧ hit t (x+c)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282231.main := by
  intro reps count sieve
  apply reps
  intro N
  let a := 24*(N+1)
  let e := 45*N+44
  have ha : 24 ≤ a := by unfold a; omega
  have tune : 16*(e+1) = 30*a := by unfold a e; omega
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (5*a+1)
  obtain ⟨s,hs,ps⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨t,ht,pt⟩ := Nat.exists_infinite_primes (s+1)
  have six : 6 ∣ a := by unfold a; exact dvd_mul_of_dvd_left (by decide) _
  obtain ⟨x,hx,pair⟩ := sieve (2*a) (5*a) p s t e (by omega) (by omega)
    (dvd_mul_of_dvd_right six _) (dvd_mul_of_dvd_right six _)
    (by omega) (by omega) (by omega) pp ps pt
  have finish (n m : ℕ) (hn : 0 < n) (eq : n+30*a=m)
      (first : n.divisors.card = 16*(e+1)) (second : m.divisors.card = 16*(e+1)) :
      ∃ n : ℕ, Eligible n ∧ N < n.divisors.card := by
    refine ⟨n,⟨hn,?_⟩,?_⟩
    · rw [first,tune,eq,second,tune]
    · rw [first,tune]; unfold a; omega
  rcases pair with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · exact finish (15*x) (15*(x+2*a)) (by positivity) (by ring)
      (count 15 p e _ (by decide) pp (by omega) h)
      (count 15 s e _ (by decide) ps (by omega) k)
  · exact finish (6*x) (6*(x+5*a)) (by positivity) (by ring)
      (count 6 p e _ (by decide) pp (by omega) h)
      (count 6 t e _ (by decide) pt (by omega) k)
  · exact finish (10*(x+2*a)) (10*(x+5*a)) (by positivity) (by ring)
      (count 10 s e _ (by decide) ps (by omega) h)
      (count 10 t e _ (by decide) pt (by omega) k)

end OMA.R_oeis_a282231_R1
