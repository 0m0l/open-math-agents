import OMAStatements.S_oeis_a085044
import Mathlib

/-!
# A085044 by scale and unitary divisors

The small range is a finite collection of disjoint sets of primes, following
the support method of R2. The even valuations use a different family.
If t,p,q are distinct odd primes and 1 + 2^(2*(a+1))*t^2 = p^4*q, then
k = 2^(3*a+2)*t^2 is a witness at 2^a. The two counts are respectively
9*(a+1) and 10*(a+1). The certificate for H1 also proves primality in Lean.

For large powers of two we separate the positive and negative neighbors
of all the scaled prime powers 2^(d*(a+1))*t^z in the same manner.
For the remaining inputs use strong induction. On removing any nontrivial
unitary factor v, all witnesses for the smaller input must use some prime
of v on one side of the equation, or they lift back. The two remaining
hypotheses retain the original goal on the surviving cases.
-/
namespace OMA.R_oeis_a085044_R4

private lemma prime_count {p : ℕ} (h : p.Prime) (e : ℕ) : (p^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow h]

private theorem dyadic (h : ∀ a : ℕ, 64 ≤ a →
    (∀ d t z h : ℕ, 1 ≤ d → t.Prime → Nat.Coprime 2 t → 1 ≤ z → 1 ≤ h →
      Nat.Coprime 2 h →
      (1 + 2^(d*(a+1))*t^z = h → h.divisors.card ≠ (d+1)*(z+1)+1) ∧
      (1 + h = 2^(d*(a+1))*t^z → h.divisors.card+1 ≠ (d+1)*(z+1))) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^a : ℕ).divisors.card + k.divisors.card = (2^a+k).divisors.card) (a : ℕ) (ha : 64 ≤ a) :
    ∃ k : ℕ, 1 ≤ k ∧ (2^a : ℕ).divisors.card + k.divisors.card = (2^a+k).divisors.card := by
  by_contra hn
  apply hn
  apply h a ha
  intro d t z u _ ht h2 _ hu ho
  let b := a + d*(a+1)
  have hc : (2^b*t^z).divisors.card = (a+1)*((d+1)*(z+1)) := by
    rw [((h2.pow_left b).pow_right z).card_divisors_mul,
      prime_count Nat.prime_two,prime_count ht]
    dsimp [b]
    ring
  have hh := (ho.pow_left a).card_divisors_mul
  rw [prime_count Nat.prime_two] at hh
  constructor
  · intro he he'
    apply hn
    refine ⟨2^b*t^z,Nat.mul_pos (by positivity) (pow_pos ht.pos _),?_⟩
    have e : 2^a + 2^b*t^z = 2^a*u := by
      dsimp [b]
      rw [pow_add,mul_assoc,← he,mul_add _ 1,mul_one]
    rw [e,hc,hh,prime_count Nat.prime_two,he']
    ring
  · intro he he'
    apply hn
    refine ⟨2^a*u,Nat.mul_pos (by positivity) hu,?_⟩
    have e : 2^a + 2^a*u = 2^b*t^z := by
      dsimp [b]
      rw [pow_add,mul_assoc,← he,mul_add _ 1,mul_one]
    rw [e,hc,hh,prime_count Nat.prime_two,← he']
    ring

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 2^64 →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card

def H2 : Prop :=
  ∀ a : ℕ, 64 ≤ a →
    (∀ d t z h : ℕ, 1 ≤ d → t.Prime → Nat.Coprime 2 t → 1 ≤ z → 1 ≤ h →
      Nat.Coprime 2 h →
      (1 + 2^(d*(a+1))*t^z = h → h.divisors.card ≠ (d+1)*(z+1)+1) ∧
      (1 + h = 2^(d*(a+1))*t^z → h.divisors.card+1 ≠ (d+1)*(z+1))) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^a : ℕ).divisors.card + k.divisors.card = (2^a+k).divisors.card

def H3 : Prop :=
  ∀ a m : ℕ, 0 < a → Odd m → 1 < m → 2^64 ≤ 2^a*m →
    (∀ u v : ℕ, 0 < u → 1 < v → u*v = 2^a*m → Nat.Coprime u v →
      (∃ k : ℕ, 1 ≤ k ∧ u.divisors.card + k.divisors.card = (u+k).divisors.card) ∧
      ∀ k : ℕ, 1 ≤ k → u.divisors.card + k.divisors.card = (u+k).divisors.card →
        ¬ Nat.Coprime (k*(u+k)) v) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^a*m).divisors.card + k.divisors.card = (2^a*m+k).divisors.card

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a085044.main := by
  intro h1 h2 h3 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < 2^64
    · exact h1 n hn small
    obtain ⟨a,m,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show 0 < n from hn).ne'
    by_cases az : a = 0
    · subst a
      rw [pow_zero,one_mul] at hn ⊢
      refine ⟨m,hn,?_⟩
      rw [← two_mul m,(Nat.coprime_two_left.mpr ho).card_divisors_mul,
          show (2 : ℕ).divisors.card=2 by simpa using prime_count Nat.prime_two 1,two_mul]
    by_cases mo : m = 1
    · subst m
      rw [mul_one] at small ⊢
      exact dyadic h2 a (le_of_not_gt fun e => small (Nat.pow_lt_pow_right (by decide) e))
    by_contra bad
    apply bad
    apply h3 a m (Nat.pos_of_ne_zero az) ho (by have := ho.pos; omega) (le_of_not_gt small)
    intro u v hu hv eq co
    refine ⟨ih u (by rw [← eq]; nlinarith) hu,?_⟩
    intro k hk he hkv
    rw [Nat.coprime_mul_iff_left] at hkv
    apply bad
    rw [← eq]
    refine ⟨k*v,Nat.mul_pos hk (by omega),?_⟩
    rw [← add_mul,co.card_divisors_mul,hkv.1.card_divisors_mul,
        hkv.2.card_divisors_mul,← add_mul,he]

end OMA.R_oeis_a085044_R4
