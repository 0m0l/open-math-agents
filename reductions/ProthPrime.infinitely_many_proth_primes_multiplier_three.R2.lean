import FormalConjectures.Wikipedia.ProthPrime
import Mathlib

/-! Explicit bases for the multiplier-three Proth test via Jacobi reciprocity. -/

-- Reduction ProthPrime.infinitely_many_proth_primes_multiplier_three.R2 of Proth primes — infinitely many proth primes multiplier three
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R2


lemma reduce_symbol (a b c : ℕ) (h : a % b = c) :
    jacobiSym a b = jacobiSym c b := by
  rw [jacobiSym.mod_left (a : ℤ) b]
  have he : (a : ℤ) % b = (c : ℤ) := by exact_mod_cast h
  rw [he]

lemma small_residue {n r k p : ℕ} (h : n % k = r) (_hk : 0 < k)
    (hp : 2 ^ k % p = 1 % p) : 2 ^ n % p = 2 ^ r % p := by
  have hd : n = k * (n / k) + r := by
    rw [← h, add_comm, Nat.mod_add_div]
  have hu := Nat.ModEq.pow (n / k) (show 2 ^ k ≡ 1 [MOD p] from hp)
  rw [one_pow] at hu
  conv_lhs => rw [hd, pow_add, pow_mul]
  simpa only [Nat.ModEq, one_mul] using hu.mul_right (2 ^ r)

lemma variable_symbol {n : ℕ} (hn : 2 ≤ n) (h : n % 12 = 0) :
    jacobiSym ((2 ^ (n/2-1) + 1 : ℕ) : ℤ) (3 * 2 ^ n + 1) = -1 := by
  let a := 2 ^ (n/2-1) + 1
  let N := 3 * 2 ^ n + 1
  have h4 : N % 4 = 1 := by
    have he : 2^2 ∣ (2:ℕ)^n := pow_dvd_pow 2 hn
    dsimp [N]
    omega
  have ha : Odd a := by
    have he : 2 ∣ (2:ℕ)^(n/2-1) := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff]
    dsimp [a]
    omega
  have hc : (N : ℤ) % (a : ℤ) = 13 % (a : ℤ) := by
    have he : N = 12 * (2 ^ (n/2-1))^2 + 1 := by
      dsimp [N]
      conv_lhs => rw [show n = (n/2-1)*2+2 by omega, pow_add, pow_mul]
      ring
    change (N : ℤ) ≡ 13 [ZMOD (a : ℤ)]
    rw [Int.modEq_iff_dvd]
    refine ⟨12 * (1 - (2 : ℤ)^(n/2-1)), ?_⟩
    rw [he]
    dsimp [a]
    ring
  change jacobiSym (a : ℤ) N = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ha h4, jacobiSym.mod_left' hc]
  have h13 := jacobiSym.quadratic_reciprocity_one_mod_four (a := 13) (by decide) ha
  norm_num only [Nat.cast_ofNat] at h13
  rw [h13]
  have hr : a % 13 = 7 ∨ a % 13 = 8 := by
    have hx : (n/2-1) % 12 = 5 ∨ (n/2-1) % 12 = 11 := by omega
    dsimp [a]
    rcases hx with hx | hx <;>
      have := small_residue (p := 13) hx (by decide) (by decide) <;>
      norm_num at this <;> omega
  rcases hr with hr | hr <;> rw [reduce_symbol _ _ _ hr] <;> norm_num


lemma explicit_symbol {n : ℕ} (hn : 2 ≤ n) (hp : (3 * 2 ^ n + 1).Prime) :
    let a : ℕ := if n % 4 ≠ 0 then 5 else if n % 3 ≠ 0 then 7 else 2^(n/2-1)+1
    jacobiSym a (3 * 2 ^ n + 1) = -1 := by
  let N := 3 * 2 ^ n + 1
  have he : 2^2 ∣ (2:ℕ)^n := pow_dvd_pow 2 hn
  have h4 : N % 4 = 1 := by dsimp [N]; omega
  have hN : 7 < N := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    dsimp [N]
    omega
  have small (p : ℕ) (h : 1 < p) (h' : p < N) : N % p ≠ 0 := by
    intro hz
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    change p = 1 ∨ p = N at this
    omega
  dsimp only
  split
  · rename_i hr
    have hs := small 5 (by decide) (by omega)
    have hm : N % 5 = 2 ∨ N % 5 = 3 := by
      have he' := small_residue (n := n) (r := n % 4) (k := 4) (p := 5)
        rfl (by decide) (by decide)
      dsimp [N] at hs ⊢
      have ht : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases ht with ht | ht | ht <;> rw [ht] at he' <;> norm_num at he' <;> omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 5) h4]
    rcases hm with hm | hm <;> rw [reduce_symbol _ _ _ hm] <;> norm_num
  · rename_i hr
    split
    · rename_i hs
      have hq := small 7 (by decide) (by omega)
      have hm : N % 7 = 6 := by
        have he' := small_residue (n := n) (r := n % 3) (k := 3) (p := 7)
          rfl (by decide) (by decide)
        dsimp [N] at hq ⊢
        have ht : n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases ht with ht | ht <;> rw [ht] at he' <;> norm_num at he' <;> omega
      rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 7) h4,
        reduce_symbol _ _ _ hm]
      norm_num
    · exact variable_symbol hn (by omega)


-- The local order argument extends the proof for the same target at R1.H1.
-- Here the prime factor comes from a nonunit, so it need not be the least one.
/-- For this multiplier a single common prime factor is enough.
There is no need for vanishing modulo the whole candidate. -/
lemma nonunit_test {n : ℕ} (hn : 2 ≤ n) (a : ZMod (3 * 2 ^ n + 1))
    (h : ¬IsUnit (a ^ (3 * 2 ^ (n-1)) + 1)) : (3 * 2 ^ n + 1).Prime := by
  let N := 3 * 2 ^ n + 1
  let z : ZMod N := a ^ (3 * 2 ^ (n-1)) + 1
  have : NeZero N := ⟨by dsimp [N]; positivity⟩
  have hg : ¬ z.val.Coprime N := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact h
  obtain ⟨p, hp, hpz, hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have oddN : N % 2 = 1 := by
    have := dvd_pow_self 2 (show n ≠ 0 by omega)
    dsimp [N]
    omega
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! hh
    rw [show p = 2 by omega] at hpN
    omega
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  let f := ZMod.castHom hpN (ZMod p)
  have hf : f z = 0 := by
    have hcast : f (z.val : ZMod N) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact hpz
    rwa [ZMod.natCast_zmod_val] at hcast
  have hneg : (f a ^ 3) ^ (2 ^ (n-1)) = -1 := by
    dsimp only [z] at hf
    rw [map_add, map_one, map_pow, pow_mul] at hf
    exact eq_neg_of_add_eq_zero_left hf
  have hne : (f a ^ 3) ^ (2 ^ (n-1)) ≠ 1 := by rw [hneg]; exact ZMod.neg_one_ne_one
  have hpos : (f a ^ 3) ^ (2 ^ ((n-1)+1)) = 1 := by
    rw [pow_succ (2:ℕ), pow_mul, hneg]
    norm_num
  have horder := orderOf_eq_prime_pow hne hpos
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at horder
  have h0 : f a ^ 3 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at hpos
    exact zero_ne_one hpos
  have hd := ZMod.orderOf_dvd_card_sub_one h0
  rw [horder] at hd
  have hl := Nat.le_of_dvd (by omega : 0 < p-1) hd
  obtain ⟨k, hk⟩ := hpN
  have hl' : k < 3 := by
    by_contra! h3
    have := Nat.mul_le_mul_left p h3
    unfold N at hk
    omega
  have hk1 : k = 1 := by
    interval_cases k <;> simp at hk ⊢; omega
  change N.Prime
  rwa [hk, hk1, mul_one]

lemma half_test {n : ℕ} (hn : 2 ≤ n) (hp : (3 * 2 ^ n + 1).Prime) :
    let b : ℕ := if n % 4 ≠ 0 then 5 else if n % 3 ≠ 0 then 7 else 2^(n/2-1)+1
    (b : ZMod (3 * 2 ^ n + 1)) ^ (3 * 2 ^ (n-1)) = -1 := by
  intro b
  let N := 3 * 2 ^ n + 1
  have : Fact N.Prime := ⟨hp⟩
  have he : N / 2 = 3 * 2 ^ (n-1) := by
    have hh : 2 ^ n = 2 ^ (n-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    unfold N
    omega
  have hh := legendreSym.eq_pow N (b : ℤ)
  rw [jacobiSym.legendreSym.to_jacobiSym, he, Int.cast_natCast] at hh
  have hs : jacobiSym b N = -1 := explicit_symbol hn hp
  rw [hs, Int.cast_neg, Int.cast_one] at hh
  exact hh.symm


/-- Infinitely many ordinary Fermat hits for one explicit choice of base. -/
def H1 : Prop :=
  {n : ℕ | 2 ≤ n ∧
    let b : ℕ := if n % 4 ≠ 0 then 5 else if n % 3 ≠ 0 then 7 else 2^(n/2-1)+1
    (b : ZMod (3 * 2 ^ n + 1)) ^ (3 * 2 ^ n) = 1}.Infinite

/-- Only finitely many returns to one at the half exponent. -/
def H2 : Prop :=
  {n : ℕ | 2 ≤ n ∧
    let b : ℕ := if n % 4 ≠ 0 then 5 else if n % 3 ≠ 0 then 7 else 2^(n/2-1)+1
    (b : ZMod (3 * 2 ^ n + 1)) ^ (3 * 2 ^ (n-1)) = 1}.Finite

/-- Among full hits, the half hits are exactly the composite exceptions.
A nontrivial square root of unity different from both signs cannot occur. -/
lemma exact_test {n : ℕ} (hn : 2 ≤ n) :
    let b : ℕ := if n % 4 ≠ 0 then 5 else if n % 3 ≠ 0 then 7 else 2^(n/2-1)+1
    let x := (b : ZMod (3 * 2 ^ n + 1))
    (3 * 2 ^ n + 1).Prime ↔ x ^ (3 * 2 ^ n) = 1 ∧ x ^ (3 * 2 ^ (n-1)) ≠ 1 := by
  intro b x
  have hsq : x ^ (3 * 2 ^ n) = (x ^ (3 * 2 ^ (n-1)))^2 := by
    rw [← pow_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  constructor
  · intro hp
    have : Fact (3 * 2 ^ n + 1).Prime := ⟨hp⟩
    have : Fact (2 < 3 * 2 ^ n + 1) := ⟨by
      have h : 0 < 2 ^ n := by positivity
      omega⟩
    have hh : x ^ (3 * 2 ^ (n-1)) = -1 := half_test hn hp
    rw [hsq, hh, neg_one_sq]
    exact ⟨rfl, ZMod.neg_one_ne_one⟩
  · rintro ⟨hf, hh⟩
    rw [hsq] at hf
    apply nonunit_test hn x
    intro hu
    apply hh
    apply hu.mul_left_cancel
    rw [sq] at hf
    rw [mul_one, add_mul, one_mul]
    rw [hf]
    exact add_comm _ _

theorem main : H1 → H2 → type_of% @ProthPrime.infinitely_many_proth_primes_multiplier_three := by
  intro hf hh
  unfold H1 at hf
  unfold H2 at hh
  apply (hf.sdiff hh).mono
  intro n hn
  obtain ⟨⟨h, hc⟩, hm⟩ := hn
  exact ⟨h, (exact_test h).mpr ⟨hc, fun he => hm ⟨h, he⟩⟩⟩

end OMA.R_ProthPrime_infinitely_many_proth_primes_multiplier_three_R2
