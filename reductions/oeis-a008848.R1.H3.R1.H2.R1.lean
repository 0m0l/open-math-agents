import OMAReductions.R_oeis_a008848_R1_H3_R1

/-!
The odd two-step divisor chain has a joint sign obstruction modulo four.
Credit: @kimihiro64; builds on @Haruzame0's merged reduction.
-/

open scoped BigOperators
open ArithmeticFunction

namespace OMA.R_oeis_a008848_R1_H3_R1_H2_R1

private theorem geometric (z : ZMod 4) (hz : z ^ 2 = 1) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), z ^ i) = 1 + (e : ZMod 4) * (z + 1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have ha : z ^ (2 * e) = 1 := by rw [pow_mul, hz, one_pow]
    have hb : z ^ (2 * e + 1) = z := by rw [pow_succ, ha, one_mul]
    have hc : z ^ (2 * e + 1 + 1) = 1 := by
      rw [pow_succ, hb, ← pow_two, hz]
    rw [hb, hc, Nat.cast_succ]
    ring

private def bad (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p % 4 = 1 ∧ n.factorization p % 2 = 1)

private theorem localSign (p e : ℕ) (hp : Odd p) :
    (∑ i ∈ Finset.range (2 * e + 1), (p : ZMod 4) ^ i) =
      if p % 4 = 1 ∧ e % 2 = 1 then (3 : ZMod 4) else 1 := by
  have hp' : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k,hk⟩ := hp
    omega
  rcases hp' with h | h
  · have c : (p : ZMod 4) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff' p 1 4).2 (by omega)
    rw [geometric _ (by rw [c]; decide), c]
    have two : (e : ZMod 4) * ((1 : ZMod 4) + 1) = ((2 * e : ℕ) : ZMod 4) := by
      push_cast
      ring
    change 1 + (e : ZMod 4) * ((1 : ZMod 4) + 1) = _
    rw [two]
    by_cases he : e % 2 = 1
    · have h2 : ((2 * e : ℕ) : ZMod 4) = (2 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff' _ 2 4).2 (by omega)
      rw [if_pos ⟨h,he⟩, h2]
      decide
    · have h0 : ((2 * e : ℕ) : ZMod 4) = (0 : ℕ) :=
        (ZMod.natCast_eq_natCast_iff' _ 0 4).2 (by omega)
      rw [if_neg (fun h' => he h'.2), h0]
      decide
  · have c : (p : ZMod 4) = (3 : ℕ) := (ZMod.natCast_eq_natCast_iff' p 3 4).2 (by omega)
    rw [geometric _ (by rw [c]; decide), c, if_neg (by omega)]
    have zero : ((3 : ZMod 4) + 1) = 0 := by decide
    change 1 + (e : ZMod 4) * ((3 : ZMod 4) + 1) = 1
    rw [zero, mul_zero, add_zero]

private theorem signOfSigma (a : ℕ) (ha : Odd a) :
    (sigma 1 (a ^ 2) : ZMod 4) = (3 : ZMod 4) ^ (bad a).card := by
  have ha0 : a ≠ 0 := by rcases ha with ⟨k,hk⟩; omega
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ ha0),
    Nat.primeFactors_pow a (by decide), Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  calc
    _ = ∏ p ∈ a.primeFactors,
        (if p % 4 = 1 ∧ a.factorization p % 2 = 1 then (3 : ZMod 4) else 1) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
      have hodd : Odd p := by
        rcases hpa with ⟨k,hk⟩
        have hm : a % 2 = 1 := by obtain ⟨x,hx⟩ := ha; omega
        rw [hk, Nat.mul_mod] at hm
        have hpmod : p % 2 = 1 := by
          by_contra h
          have h0 : p % 2 = 0 := by omega
          simp [h0] at hm
        exact ⟨p / 2, by omega⟩
      exact localSign p (a.factorization p) hodd
    _ = _ := by
      rw [Finset.prod_ite]
      simp [bad]

private theorem signPower (n : ℕ) :
    (3 : ZMod 4) ^ n = if n % 2 = 0 then 1 else 3 := by
  have h := Nat.div_add_mod n 2
  conv_lhs => rw [← h, pow_add, pow_mul, show (3 : ZMod 4) ^ 2 = 1 by decide, one_pow, one_mul]
  have hf : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hf with h0 | h1
  · simp [h0]
  · simp [h1]

private theorem squareForces (a c : ℕ) (ha : Odd a) (h : sigma 1 (a ^ 2) = c ^ 2) :
    Odd c ∧ (bad a).card % 2 = 0 := by
  have eq := signOfSigma a ha
  rw [h, Nat.cast_pow, signPower] at eq
  have hc : (c : ZMod 4) = ((c % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod c 4).symm
  rw [hc] at eq
  have hr : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  by_cases he : (bad a).card % 2 = 0
  · rw [if_pos he] at eq
    refine ⟨⟨c / 2, ?_⟩, he⟩
    rcases hr with hc0 | hc1 | hc2 | hc3
    · rw [hc0] at eq; exfalso; exact (by decide : ¬ (((0 : ℕ) : ZMod 4) ^ 2 = 1)) eq
    · omega
    · rw [hc2] at eq; exfalso; exact (by decide : ¬ (((2 : ℕ) : ZMod 4) ^ 2 = 1)) eq
    · omega
  · rw [if_neg he] at eq
    exfalso
    rcases hr with hc0 | hc1 | hc2 | hc3
    · rw [hc0] at eq; exact (by decide : ¬ (((0 : ℕ) : ZMod 4) ^ 2 = 3)) eq
    · rw [hc1] at eq; exact (by decide : ¬ (((1 : ℕ) : ZMod 4) ^ 2 = 3)) eq
    · rw [hc2] at eq; exact (by decide : ¬ (((2 : ℕ) : ZMod 4) ^ 2 = 3)) eq
    · rw [hc3] at eq; exact (by decide : ¬ (((3 : ℕ) : ZMod 4) ^ 2 = 3)) eq

/-- Chain conditions after replacing the first equality with the shared sign screen. -/
private def Screened (a b : ℕ) : Prop :=
  2 ≤ a ∧ a < b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ sigma 1 (a ^ 2) = b ^ 2 ∧
    Odd a ∧ Odd b ∧ (bad a).card % 2 = 0 ∧ (bad b).card % 2 = 0

/-- The root has no odd-exponent prime factor that is 1 modulo four. -/
def H1 : Prop :=
  ∀ a b : ℕ, Screened a b → (bad a).card = 0 → ¬ IsSquare (sigma 1 (b ^ 2))

/-- At least two odd-exponent prime factors of the root are 1 modulo four. -/
def H2 : Prop :=
  ∀ a b : ℕ, Screened a b → 2 ≤ (bad a).card → ¬ IsSquare (sigma 1 (b ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a008848_R1_H3_R1.H2 := by
  intro hz hn a b chain ha hsq
  change 2 ≤ a ∧ a < b ∧ ¬ a.Prime ∧ ¬ b.Prime ∧ sigma 1 (a ^ 2) = b ^ 2 at chain
  obtain ⟨hb, hx⟩ := squareForces a b ha chain.2.2.2.2
  obtain ⟨c,hc⟩ := hsq
  have hc' : sigma 1 (b ^ 2) = c ^ 2 := by simpa only [pow_two] using hc
  obtain ⟨_,hy⟩ := squareForces b c hb hc'
  obtain ⟨h0,h1,h2,h3,h4⟩ := chain
  have s : Screened a b := ⟨h0,h1,h2,h3,h4,ha,hb,hx,hy⟩
  by_cases hc0 : (bad a).card = 0
  · exact hz a b s hc0 ⟨c,hc⟩
  · exact hn a b s (by omega) ⟨c,hc⟩

end OMA.R_oeis_a008848_R1_H3_R1_H2_R1

