import OMAStatements.S_oeis_a283806

/-!
A finite cover forces one of the covering primes to be the prime
in the additive decomposition. Conversely, the residue certificate
lifts to arbitrarily large examples, where the same cover excludes
all competing decompositions.
-/

namespace OMA.R_oeis_a283806_R1

open OMA.S_oeis_a283806

/-- A common member gives a finite period and a prime offset. -/
def H1 : Prop :=
  ∀ n : ℕ, InA283806 n → InA101036 n →
    ∃ L p j : ℕ, 0 < L ∧ p.Prime ∧ p ∣ 2^L-1 ∧ j < L ∧
      ∀ i < L, ∃ q : ℕ, q.Prime ∧ q ∣ 2^L-1 ∧ p+2^j ≡ 2^i [MOD q]

/-- Every finite obstruction lifts to arbitrarily large examples
with a fixed prime offset, even in one residue class of exponents. -/
def H2 : Prop :=
  ∀ L p j : ℕ, 0 < L → p.Prime → p ∣ 2^L-1 → j < L →
    (∀ i < L, ∃ q : ℕ, q.Prime ∧ q ∣ 2^L-1 ∧ p+2^j ≡ 2^i [MOD q]) →
    ∀ B : ℕ, ∃ e : ℕ, B < e ∧ e ≡ j [MOD L] ∧
      InA283806 (p+2^e) ∧ InA101036 (p+2^e)

/-- It suffices to rule out arbitrarily large examples in each fixed
prime-offset sequence separately. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ B : ℕ, ∀ e : ℕ, B < e →
    ¬ (InA283806 (p+2^e) ∧ InA101036 (p+2^e))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a283806.main := by
  intro extract lift finite n a b
  obtain ⟨L, p, j, pos, prime, dv, small, cover⟩ := extract n a b
  obtain ⟨B, bound⟩ := finite p prime
  obtain ⟨e, gt, _, aa, bb⟩ := lift L p j pos prime dv small cover B
  exact bound e gt ⟨aa,bb⟩

theorem finite_test (extract : H1) (lift : H2) :
    (∃ n, InA283806 n ∧ InA101036 n) ↔
      ∃ L p j : ℕ, 0 < L ∧ p.Prime ∧ p ∣ 2^L-1 ∧ j < L ∧
        ∀ i < L, ∃ q : ℕ, q.Prime ∧ q ∣ 2^L-1 ∧ p+2^j ≡ 2^i [MOD q] := by
  constructor
  · rintro ⟨n,a,b⟩
    exact extract n a b
  · rintro ⟨L,p,j,pos,prime,dv,small,cover⟩
    obtain ⟨e,_,_,a,b⟩ := lift L p j pos prime dv small cover 0
    exact ⟨_,a,b⟩

end OMA.R_oeis_a283806_R1
