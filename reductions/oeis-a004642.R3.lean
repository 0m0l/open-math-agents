import OMAStatements.S_oeis_a004642

-- Reduction of Sloane's ternary-zero conjecture.
-- uses note #940487
-- The desk note supplies the two-block digit shape. The obstruction modulo 480
-- and the paired family with unit part 1 modulo 6 are proved below.

namespace OMA.R_oeis_a004642_R3

-- Modulo 480, the four eventual residues of powers of two are disjoint
-- from all values allowed by a zero-free pair.
private theorem noBlockPow (n a b : ℕ) (hn : 4 ≤ n) :
    2 * 2 ^ n + 3 ^ a + 1 ≠ 2 * 3 ^ a * 3 ^ b := by
  let S : List ℕ := [32, 64, 128, 256]
  let T : List ℕ := [1, 3, 9, 27, 81, 243, 249, 267, 321]
  have cs : ∀ x ∈ S, (2 * x) % 480 ∈ S := by decide
  have ct : ∀ x ∈ T, (3 * x) % 480 ∈ T := by decide
  have hs (j : ℕ) : 2 * 2 ^ (4 + j) % 480 ∈ S := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.add_succ, pow_succ', Nat.mul_mod]
      exact cs _ ih
  have ht (j : ℕ) : 3 ^ j % 480 ∈ T := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ', Nat.mul_mod]
      exact ct _ ih
  have test : ∀ x ∈ S, ∀ y ∈ T, ∀ z ∈ T,
      (x + y + 1) % 480 ≠ (2 * y * z) % 480 := by decide
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro he
  apply test _ (hs j) _ (ht a) _ (ht b)
  have hx := Nat.mod_modEq (2 * 2 ^ (4 + j)) 480
  have ha := Nat.mod_modEq (3 ^ a) 480
  have hb := Nat.mod_modEq (3 ^ b) 480
  have hl := (hx.add ha).add_right 1
  rw [he] at hl
  exact hl.trans ((ha.mul_left 2).mul hb).symm

private theorem noZeroStep {x : ℕ} (hp : 0 < x) (hx : 0 ∉ Nat.digits 3 x) :
    x % 3 ≠ 0 ∧ 0 ∉ Nat.digits 3 (x / 3) := by
  rw [Nat.digits_def' (by decide) hp] at hx
  simpa only [List.mem_cons, not_or, ne_eq, eq_comm (a := 0)] using hx

-- With an incoming carry, every remaining digit must be two.
private theorem allTwos (x : ℕ) (hx : 0 ∉ Nat.digits 3 x)
    (hy : 0 ∉ Nat.digits 3 (2 * x + 1)) : ∃ b : ℕ, x + 1 = 3 ^ b := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0]⟩
    have ⟨hm, hx'⟩ := noZeroStep (by omega) hx
    have ⟨hm', hy'⟩ := noZeroStep (by omega) hy
    have hr : x % 3 = 2 := by omega
    have hd : (2 * x + 1) / 3 = 2 * (x / 3) + 1 := by omega
    rw [hd] at hy'
    obtain ⟨b, hb⟩ := ih (x / 3) (by omega) hx' hy'
    exact ⟨b + 1, by rw [pow_succ, ← hb]; omega⟩

-- Without an incoming carry the low ones can precede a single block of twos.
private theorem consecutiveShape (x : ℕ) (hx : 0 ∉ Nat.digits 3 x)
    (hy : 0 ∉ Nat.digits 3 (2 * x)) : ∃ a b : ℕ,
    2 * x + 3 ^ a + 1 = 2 * 3 ^ a * 3 ^ b := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h0 : x = 0
    · exact ⟨0, 0, by simp [h0]⟩
    have ⟨hm, hx'⟩ := noZeroStep (by omega) hx
    have ⟨_, hy'⟩ := noZeroStep (by omega) hy
    rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with hr | hr
    · have hd : 2 * x / 3 = 2 * (x / 3) := by omega
      rw [hd] at hy'
      obtain ⟨a, b, hab⟩ := ih (x / 3) (by omega) hx' hy'
      refine ⟨a + 1, b, ?_⟩
      rw [pow_succ]
      have hq : x = 3 * (x / 3) + 1 := by omega
      nlinarith only [hab, hq]
    · have hd : 2 * x / 3 = 2 * (x / 3) + 1 := by omega
      rw [hd] at hy'
      obtain ⟨b, hb⟩ := allTwos (x / 3) hx' hy'
      exact ⟨0, b + 1, by rw [pow_succ, ← hb]; simp; omega⟩

theorem oneOfPair (n : ℕ) (hn : 4 ≤ n) :
    0 ∈ Nat.digits 3 (2 ^ n) ∨ 0 ∈ Nat.digits 3 (2 ^ (n + 1)) := by
  by_contra! h
  rw [pow_succ'] at h
  obtain ⟨a, b, he⟩ := consecutiveShape (2 ^ n) h.1 h.2
  exact noBlockPow n a b hn he

-- Cubing lifts a terminal block by one ternary position and preserves
-- the residue of the quotient (2 ^ k + 1) / 3 ^ (v + 1) modulo three.
private theorem ternaryUnit (v h : ℕ) :
    ∃ t : ℕ, 2 ^ (3 ^ v * (6 * h + 1)) + 1 = 3 ^ (v + 1) * (3 * t + 1) := by
  induction v with
  | zero =>
    have hpow : ∃ s : ℕ, 64 ^ h = 9 * s + 1 := by
      induction h with
      | zero => exact ⟨0, by decide⟩
      | succ h ih =>
        obtain ⟨s, hs⟩ := ih
        exact ⟨64 * s + 7, by rw [pow_succ, hs]; ring⟩
    obtain ⟨s, hs⟩ := hpow
    refine ⟨2 * s, ?_⟩
    simp only [pow_zero, one_mul, pow_succ' 2 (6 * h), pow_mul, zero_add, pow_one]
    norm_num at *
    rw [hs]
    ring
  | succ v ih =>
    obtain ⟨t, ht⟩ := ih
    let x := 2 ^ (3 ^ v * (6 * h + 1))
    change x + 1 = 3 ^ (v + 1) * (3 * t + 1) at ht
    have hxmod : x % 3 = 2 := by
      have he : (x + 1) % 3 = 0 := by
        rw [ht, pow_succ, Nat.mul_right_comm]
        exact Nat.mul_mod_left _ _
      omega
    obtain ⟨s, hs⟩ : ∃ s : ℕ, x = 3 * s + 2 := ⟨x / 3, by omega⟩
    have hcube : x ^ 3 + 1 = (x + 1) * (3 * (3 * (s * s + s) + 1)) := by
      rw [hs]
      ring
    refine ⟨t + (3 * t + 1) * (s * s + s), ?_⟩
    have he : 3 ^ (v + 1) * (6 * h + 1) = (3 ^ v * (6 * h + 1)) * 3 := by rw [pow_succ]; ring
    rw [he, pow_mul]
    change x ^ 3 + 1 = _
    rw [hcube, ht, pow_succ (3 : ℕ) (v + 1)]
    ring

private theorem zeroAtTernaryBlock (w q r : ℕ) (hq : 0 < q) (hr : r < 3 ^ w) :
    0 ∈ Nat.digits 3 (3 ^ w * (3 * q) + r) := by
  let x := 3 ^ w * (3 * q) + r
  have hx : 3 ^ w ≤ x := by
    have h := Nat.mul_le_mul_left (3 ^ w) (show 1 ≤ 3 * q by omega)
    simpa [x] using h.trans (Nat.le_add_right _ r)
  have hi : w < (Nat.digits 3 x).length := by
    by_contra! h
    exact (Nat.lt_base_pow_length_digits (by decide : 1 < 3)).not_ge
      ((Nat.pow_le_pow_right (by decide) h).trans hx)
  have hz := Nat.getD_digits x w (by decide : 2 ≤ 3)
  rw [List.getD_eq_getElem _ _ hi] at hz
  have hdiv : x / 3 ^ w = 3 * q := by
    dsimp [x]
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hdiv, Nat.mul_mod_right] at hz
  exact hz ▸ List.getElem_mem hi

private theorem consecutiveZeroDigits (n w t : ℕ) (ht : 0 < t)
    (he : 2 ^ (n + 1) + 1 = 3 ^ w * (3 * t + 1)) :
    0 ∈ Nat.digits 3 (2 ^ n) ∧ 0 ∈ Nat.digits 3 (2 ^ (n + 1)) := by
  rw [pow_succ'] at he ⊢
  have hodd : Odd (3 ^ w * (3 * t + 1)) := he ▸ odd_two_mul_add_one (2 ^ n)
  obtain ⟨z, hz⟩ := (Nat.odd_mul.mp hodd).2
  obtain ⟨s, hs⟩ : Even t := ⟨t / 2, by omega⟩
  obtain ⟨d, hd⟩ : Odd ((3 : ℕ) ^ w) := (by decide : Odd (3 : ℕ)).pow
  have hspos : 0 < s := by omega
  have hsmall : d < 3 ^ w := by omega
  have hsmall' : 2 * d < 3 ^ w := by omega
  have hx : 2 ^ n = 3 ^ w * (3 * s) + d := by
    rw [hd, hs] at he
    rw [hd]
    nlinarith only [he]
  constructor
  · rw [hx]
    exact zeroAtTernaryBlock w s d hspos hsmall
  · have hx' : 2 * 2 ^ n = 3 ^ w * (3 * t) + 2 * d := by
      rw [hd] at he ⊢
      nlinarith only [he]
    rw [hx']
    exact zeroAtTernaryBlock w t (2 * d) ht hsmall'

private theorem threeTimesLePower {k : ℕ} (hk : 4 ≤ k) : 3 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem positiveCofactor (k v t : ℕ) (hk : 4 ≤ k) (hp : 3 ^ v ≤ k)
    (he : 2 ^ k + 1 = 3 ^ (v + 1) * (3 * t + 1)) : 0 < t := by
  by_contra! ht
  have ht0 : t = 0 := by omega
  rw [ht0, mul_zero, zero_add, mul_one, pow_succ] at he
  have := threeTimesLePower hk
  omega

theorem zeroPairOfUnitOne (n v h : ℕ) (hn : 15 < n)
    (hk : n + 1 = 3 ^ v * (6 * h + 1)) :
    0 ∈ Nat.digits 3 (2 ^ n) ∧ 0 ∈ Nat.digits 3 (2 ^ (n + 1)) := by
  obtain ⟨t, ht⟩ := ternaryUnit v h
  rw [← hk] at ht
  have hp : 3 ^ v ≤ n + 1 := by
    rw [hk]
    exact Nat.le_mul_of_pos_right _ (by omega)
  exact consecutiveZeroDigits n (v + 1) t (positiveCofactor _ v t (by omega) hp ht) ht

-- After removing all factors of three from the odd exponent, the unit part
-- is 1 or 5 modulo 6. Only the latter class requires a transfer in either direction.
def H1 : Prop :=
  ∀ n v h : ℕ, 15 < n → n + 1 = 3 ^ v * (6 * h + 5) →
    0 ∈ Nat.digits 3 (2 ^ n) → 0 ∈ Nat.digits 3 (2 ^ (n + 1))

def H2 : Prop :=
  ∀ n v h : ℕ, 15 < n → n + 1 = 3 ^ v * (6 * h + 5) →
    0 ∈ Nat.digits 3 (2 ^ (n + 1)) → 0 ∈ Nat.digits 3 (2 ^ n)

theorem oddPair (forward : H1) (backward : H2) (n : ℕ)
    (hn : 15 < n) (ho : Odd (n + 1)) :
    0 ∈ Nat.digits 3 (2 ^ n) ∧ 0 ∈ Nat.digits 3 (2 ^ (n + 1)) := by
  obtain ⟨v, u, hu, hk⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (show n + 1 ≠ 0 by omega) 3 (by decide)
  have hodd : Odd u := (Nat.odd_mul.mp (hk ▸ ho)).2
  have hmod : u % 3 ≠ 0 := fun e => hu (Nat.dvd_of_mod_eq_zero e)
  obtain ⟨j, hj⟩ := hodd
  have hclass : u = 6 * (u / 6) + 1 ∨ u = 6 * (u / 6) + 5 := by omega
  rcases hclass with h | h
  · exact zeroPairOfUnitOne n v (u / 6) hn (hk.trans (congrArg (fun m => 3 ^ v * m) h))
  · have hs := hk.trans (congrArg (fun m => 3 ^ v * m) h)
    rcases oneOfPair n (by omega) with hz | hz
    · exact ⟨hz, forward n v (u / 6) hn hs hz⟩
    · exact ⟨backward n v (u / 6) hn hs hz, hz⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004642.main := by
  intro forward backward n hn
  rcases Nat.even_or_odd n with he | ho
  · exact (oddPair forward backward n hn
      (Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr he))).1
  · have hk : n - 1 + 1 = n := by omega
    have hbound : 15 < n - 1 := by obtain ⟨j, hj⟩ := ho; omega
    simpa only [hk] using
      (oddPair forward backward (n - 1) hbound (hk ▸ ho)).2

end OMA.R_oeis_a004642_R3
