import FormalConjectures.Wikipedia.PrimorialPrime

/-!
# Composite Kummer numbers

A prime with the stated remainder and size bound gives a proper divisor of the Kummer number.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1

/-- Infinitely many primorials leave remainder `1` modulo a prime whose square
is at most the corresponding Kummer number. -/
def H1 : Prop :=
  {n : ℕ | ∃ p : ℕ, p.Prime ∧ p * p ≤ Nat.kthPrimorial n - 1 ∧
    Nat.kthPrimorial n % p = 1}.Infinite

/-- Every natural number with a divisor strictly between `1` and itself is composite. -/
def H2 : Prop :=
  ∀ m d : ℕ, 1 < d → d < m → d ∣ m → m.Composite

theorem main : H1 → H2 →
    type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.composite_kummer := by
  intro h1 h2
  have hpos (n : ℕ) : 0 < Nat.kthPrimorial n :=
    Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  have hmono : StrictMono (fun n : ℕ => Nat.kthPrimorial n - 1) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hgrow : Nat.kthPrimorial n < Nat.kthPrimorial (n + 1) := by
      rw [Nat.kthPrimorial_succ]
      simpa only [mul_one] using
        Nat.mul_lt_mul_of_pos_left (Nat.prime_nth_prime n).one_lt (hpos n)
    have hn := hpos n
    change Nat.kthPrimorial n - 1 < Nat.kthPrimorial (n + 1) - 1
    omega
  refine (h1.image hmono.injective.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨p, hp, hpBound, hmod⟩ := hn
  have hpSquare : p < p * p := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  have hdiv : p ∣ Nat.kthPrimorial n - 1 := by
    refine ⟨Nat.kthPrimorial n / p, ?_⟩
    have h := Nat.mod_add_div (Nat.kthPrimorial n) p
    omega
  exact ⟨h2 _ p hp.one_lt (hpSquare.trans_le hpBound) hdiv, n, Nat.sub_add_cancel (hpos n)⟩

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1
