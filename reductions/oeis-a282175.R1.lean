import OMAStatements.S_oeis_a282175

/-!
Use three linear forms as in Goldston, Graham, Panidapu, Pintz,
Schettler and Yildirim, arXiv:2003.03661, Theorems 1, 2 and 5.
For a power of two at least 16 the reduced forms have relation
coefficients 6 and 10 for the first form, and primes for the others.
All coefficients are squarefree, so we can target only simple factors.
-/

namespace OMA.R_oeis_a282175_R1

open OMA.S_oeis_a282175

/-- Finite initial segment, including the three small cases outside the sieve. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 7 → ∃ M, Good n M

/-- Multiplication by a squarefree divisor of 30 adds its prime factors. -/
def H2 : Prop :=
  ∀ c x : ℕ, c ∣ 30 → Squarefree x → x.Coprime 30 →
    Squarefree (c*x) ∧ (c*x).primeFactors.card = c.primeFactors.card + x.primeFactors.card

/-- Sieve input for three forms. Adjoin k primes to the first form,
k+1 to each other form, then obtain two semiprimes after division. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let d : ℕ := 2^(k+4)
    let hit := fun r x : ℕ => Squarefree x ∧ x.Coprime 30 ∧ x.primeFactors.card = r
    ∃ t : ℕ,
      let A := hit (k+2) (t+2^(k+3))
      let B := hit (k+3) (3*t+d)
      let C := hit (k+3) (5*t+2*d)
      (A ∧ B) ∨ (A ∧ C) ∨ (B ∧ C)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a282175.main := by
  intro small mul sieve n hn
  suffices h : ∃ M, Good n M by
    have ne : {M | Good n M}.Nonempty := h
    have good : Good n (a n) := Nat.sInf_mem ne
    exact Nat.pos_of_ne_zero good.1.ne_zero
  by_cases low : n ≤ 7
  · exact small n hn low
  obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  let d : ℕ := 2^(k+4)
  let hit := fun r x : ℕ => Squarefree x ∧ x.Coprime 30 ∧ x.primeFactors.card = r
  let ok := fun x : ℕ => Squarefree x ∧ x.primeFactors.card = k+4
  have scale (c x r : ℕ) (dc : c ∣ 30) (hc : c.primeFactors.card + r = k+4)
      (h : hit r x) : ok (c*x) := by
    obtain ⟨sf,card⟩ := mul c x dc h.1 h.2.1
    exact ⟨sf,by rw [card,h.2.2,hc]⟩
  have finish (x y : ℕ) (hx : ok x) (hy : ok y) (e : x+d=y) : ∃ M, Good (k+4) M := by
    refine ⟨x,hx.1,hx.2,?_⟩
    change ok (x+d)
    rwa [e]
  have two : (2:ℕ).primeFactors.card = 1 := by decide +kernel
  have three : (3:ℕ).primeFactors.card = 1 := by decide +kernel
  have five : (5:ℕ).primeFactors.card = 1 := by decide +kernel
  have six : (6:ℕ).primeFactors.card = 2 := by decide +kernel
  have ten : (10:ℕ).primeFactors.card = 2 := by decide +kernel
  have power : d = 2^(k+3)*2 := pow_succ _ _
  obtain ⟨t,pair⟩ := sieve k
  change (hit (k+2) (t+2^(k+3)) ∧ hit (k+3) (3*t+d)) ∨
    (hit (k+2) (t+2^(k+3)) ∧ hit (k+3) (5*t+2*d)) ∨
    (hit (k+3) (3*t+d) ∧ hit (k+3) (5*t+2*d)) at pair
  rcases pair with ⟨a,b⟩ | ⟨a,c⟩ | ⟨b,c⟩
  · exact finish _ _ (scale 2 _ _ (by decide) (by omega) b)
      (scale 6 _ _ (by decide) (by omega) a) (by omega)
  · exact finish _ _ (scale 2 _ _ (by decide) (by omega) c)
      (scale 10 _ _ (by decide) (by omega) a) (by omega)
  · exact finish _ _ (scale 5 _ _ (by decide) (by omega) b)
      (scale 3 _ _ (by decide) (by omega) c) (by omega)

end OMA.R_oeis_a282175_R1
