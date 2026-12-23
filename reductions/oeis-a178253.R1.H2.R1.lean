import OMAReductions.R_oeis_a178253_R1

-- Credit: 李金城 (@LJC0529), AI-assisted with Codex (GPT-6).
-- Based on the reduction by @DevinWatson, especially the binary block lemmas in IFam.
-- Write M(a) = 2^a - 1. For any two positive even indices a,b the product
-- M(a) M(b) has an odd-weight power with exponent at most 6. The bound is sharp.
-- The two residual steps concern odd bases outside this family.

namespace OMA.R_oeis_a178253_R1_H2_R1

open OMA.R_oeis_a178253_R1.IFam

lemma block {x y k : ℕ} (h : x < 2 ^ k) :
    (Nat.digits 2 (x + 2 ^ k * y)).sum =
      (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  rcases y with _ | y
  · simp
  · exact digits_two_add_pow_of_lt h (Nat.succ_pos _)

lemma bound (a : ℕ) : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)

lemma negBlock {a d c : ℕ} (ha : d ≤ a) (hc : 0 < c) (hd : c ≤ 2 ^ d) :
    (Nat.digits 2 (2 ^ a - c)).sum = (Nat.digits 2 (2 ^ d - c)).sum + (a - d) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ha
  have he := bound e
  have hh : 2 ^ (d + e) - c = 2 ^ d - c + 2 ^ d * (2 ^ e - 1) := by
    rw [pow_add, Nat.mul_sub, mul_one]
    have := Nat.mul_le_mul_left (2 ^ d) he
    omega
  rw [hh, block (by omega), digits_two_pow_sub_one, Nat.add_sub_cancel_left]

-- For a + 4 ≤ b ≤ 2a - 2 put d = b-a-4 and e = 2a-b-2.
-- The two borrows start at bits a+1 and 2a+b+1.
set_option maxHeartbeats 2500000 in
lemma middle (d e : ℕ)  :
    (Nat.digits 2 (((2 ^ (6 + d + e) - 1) * (2 ^ (10 + d + d + e) - 1)) ^ 2)).sum = 15 + 3 * d + 2 * e := by
  have he : ((2 ^ (6 + d + e) - 1) * (2 ^ (10 + d + d + e) - 1)) ^ 2 =
        1 + 2 ^ (7 + d + e) *
        ((2 ^ (4 + d) - 1) + 2 ^ (4 + d) *
        (0 + 2 ^ (1) *
        ((2 ^ (e) - 1) + 2 ^ (e) *
        (0 + 2 ^ (6 + d) *
        (1 + 2 ^ (2 + d) *
        (1 + 2 ^ (3 + e) *
        ((2 ^ (4 + d) - 1) + 2 ^ (4 + d) *
        (0 + 2 ^ (1) *
        ((2 ^ (4 + d + e) - 1)))))))))) := by
    zify [bound (6 + d + e), bound (10 + d + d + e), bound (4 + d), bound (e), bound (4 + d + e)]
    simp only [pow_add]
    ring
  rw [he]
  rw [block (x := 1) (k := 7 + d + e) (Nat.one_lt_two_pow (by omega))]
  rw [block (x := 2 ^ (4 + d) - 1) (k := 4 + d) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 0) (k := 1) (by positivity)]
  rw [block (x := 2 ^ (e) - 1) (k := e) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 0) (k := 6 + d) (by positivity)]
  rw [block (x := 1) (k := 2 + d) (Nat.one_lt_two_pow (by omega))]
  rw [block (x := 1) (k := 3 + e) (Nat.one_lt_two_pow (by omega))]
  rw [block (x := 2 ^ (4 + d) - 1) (k := 4 + d) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 0) (k := 1) (by positivity)]
  simp only [digits_two_pow_sub_one]
  have hw1 : (Nat.digits 2 1).sum = 1 := by decide
  have hw0 : (Nat.digits 2 0).sum = 0 := by decide
  omega

-- For b ≥ 2a + 2 the four runs no longer overlap.
set_option maxHeartbeats 2500000 in
lemma farApart (d e : ℕ)  :
    (Nat.digits 2 (((2 ^ (2 + d) - 1) * (2 ^ (6 + d + d + e) - 1)) ^ 2)).sum = 7 + 3 * d + e := by
  have he : ((2 ^ (2 + d) - 1) * (2 ^ (6 + d + d + e) - 1)) ^ 2 =
        1 + 2 ^ (3 + d) *
        ((2 ^ (1 + d) - 1) + 2 ^ (1 + d) *
        (0 + 2 ^ (3 + e) *
        ((2 ^ (3 + d) - 1) + 2 ^ (3 + d) *
        (0 + 2 ^ (1 + d) *
        ((2 ^ (1 + e) - 1) + 2 ^ (1 + e) *
        (0 + 2 ^ (3 + d) *
        ((2 ^ (1 + d) - 1)))))))) := by
    zify [bound (2 + d), bound (6 + d + d + e), bound (1 + d), bound (3 + d), bound (1 + e)]
    simp only [pow_add]
    ring
  rw [he]
  rw [block (x := 1) (k := 3 + d) (Nat.one_lt_two_pow (by omega))]
  rw [block (x := 2 ^ (1 + d) - 1) (k := 1 + d) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 0) (k := 3 + e) (by positivity)]
  rw [block (x := 2 ^ (3 + d) - 1) (k := 3 + d) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 0) (k := 1 + d) (by positivity)]
  rw [block (x := 2 ^ (1 + e) - 1) (k := 1 + e) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 0) (k := 3 + d) (by positivity)]
  simp only [digits_two_pow_sub_one]
  have hw1 : (Nat.digits 2 1).sum = 1 := by decide
  have hw0 : (Nat.digits 2 0).sum = 0 := by decide
  omega

-- When b = 2a use the cube, expanded in base 2^a.
set_option maxHeartbeats 2500000 in
lemma doubleIndex (a : ℕ) (ha : 4 ≤ a) :
    (Nat.digits 2 (((2 ^ (a) - 1) * (2 ^ (a + a) - 1)) ^ 3)).sum = 5 * a + 1 := by
  have hb : 16 ≤ 2 ^ a := (show 2 ^ _ ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha)
  have h3 : 3 ≤ 2 ^ a := by omega
  have h6 : 6 ≤ 2 ^ a := by omega
  have h7 : 7 ≤ 2 ^ a := by omega
  have he : ((2 ^ (a) - 1) * (2 ^ (a + a) - 1)) ^ 3 =
        1 + 2 ^ (a) *
        ((2 ^ (a) - 3) + 2 ^ (a) *
        ((2 ^ (a) - 1) + 2 ^ (a) *
        (7 + 2 ^ (a) *
        ((2 ^ (a) - 6) + 2 ^ (a) *
        ((2 ^ (a) - 7) + 2 ^ (a) *
        (7 + 2 ^ (a) *
        (0 + 2 ^ (a) *
        ((2 ^ (a) - 3))))))))) := by
    zify [bound (a), bound (a + a), hb, h3, h6, h7]
    simp only [pow_add]
    ring
  rw [he]
  rw [block (x := 1) (k := a) (by omega)]
  rw [block (x := 2 ^ (a) - 3) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 2 ^ (a) - 1) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 7) (k := a) (by omega)]
  rw [block (x := 2 ^ (a) - 6) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 2 ^ (a) - 7) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 7) (k := a) (by omega)]
  rw [block (x := 0) (k := a) (by omega)]
  simp only [digits_two_pow_sub_one,
    negBlock (c := 3) ha (by decide) (by decide),
    negBlock (c := 6) ha (by decide) (by decide),
    negBlock (c := 7) ha (by decide) (by decide)]
  have hw1 : (Nat.digits 2 1).sum = 1 := by decide
  have hw13 : (Nat.digits 2 (2 ^ 4 - 3)).sum = 3 := by decide
  have hw7 : (Nat.digits 2 7).sum = 3 := by decide
  have hw10 : (Nat.digits 2 (2 ^ 4 - 6)).sum = 2 := by decide
  have hw9 : (Nat.digits 2 (2 ^ 4 - 7)).sum = 2 := by decide
  have hw0 : (Nat.digits 2 0).sum = 0 := by decide
  omega

-- When b = a+2 use the fourth power of (A-1)(4A-1), A = 2^a.
set_option maxHeartbeats 2500000 in
lemma gapTwo (a : ℕ) (ha : 12 ≤ a) :
    (Nat.digits 2 (((2 ^ (a) - 1) * (2 ^ (a + 2) - 1)) ^ 4)).sum = 4 * a - 1 := by
  have hb : 4096 ≤ 2 ^ a := (show 2 ^ _ ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha)
  have h20 : 20 ≤ 2 ^ a := by omega
  have h740 : 740 ≤ 2 ^ a := by omega
  have h2960 : 2960 ≤ 2 ^ a := by omega
  have h1280 : 1280 ≤ 2 ^ a := by omega
  have he : ((2 ^ (a) - 1) * (2 ^ (a + 2) - 1)) ^ 4 =
        1 + 2 ^ (a) *
        ((2 ^ (a) - 20) + 2 ^ (a) *
        (165 + 2 ^ (a) *
        ((2 ^ (a) - 740) + 2 ^ (a) *
        (1920 + 2 ^ (a) *
        ((2 ^ (a) - 2960) + 2 ^ (a) *
        (2655 + 2 ^ (a) *
        ((2 ^ (a) - 1280) + 2 ^ (a) *
        (255)))))))) := by
    zify [bound (a), bound (a + 2), hb, h20, h740, h2960, h1280]
    simp only [pow_add]
    ring
  rw [he]
  rw [block (x := 1) (k := a) (by omega)]
  rw [block (x := 2 ^ (a) - 20) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 165) (k := a) (by omega)]
  rw [block (x := 2 ^ (a) - 740) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 1920) (k := a) (by omega)]
  rw [block (x := 2 ^ (a) - 2960) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  rw [block (x := 2655) (k := a) (by omega)]
  rw [block (x := 2 ^ (a) - 1280) (k := a) (Nat.sub_lt (by positivity) (by decide))]
  simp only [negBlock (c := 20) ha (by decide) (by decide),
    negBlock (c := 740) ha (by decide) (by decide),
    negBlock (c := 2960) ha (by decide) (by decide),
    negBlock (c := 1280) ha (by decide) (by decide)]
  have hw1 : (Nat.digits 2 1).sum = 1 := by decide
  have hw4076 : (Nat.digits 2 (2 ^ 12 - 20)).sum = 9 := by decide
  have hw165 : (Nat.digits 2 165).sum = 4 := by decide
  have hw3356 : (Nat.digits 2 (2 ^ 12 - 740)).sum = 6 := by decide
  have hw1920 : (Nat.digits 2 1920).sum = 4 := by decide
  have hw1136 : (Nat.digits 2 (2 ^ 12 - 2960)).sum = 4 := by decide
  have hw2655 : (Nat.digits 2 2655).sum = 8 := by decide
  have hw2816 : (Nat.digits 2 (2 ^ 12 - 1280)).sum = 3 := by decide
  have hw255 : (Nat.digits 2 255).sum = 8 := by decide
  omega

-- The only small gap-two indices outside the uniform base expansion are
-- 2, 4, 6, 8 and 10. The index 6 genuinely needs exponent 6.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem twoMersenne (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (ea : Even a) (eb : Even b) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 6 ∧
      Odd (Nat.digits 2 (((2 ^ a - 1) * (2 ^ b - 1)) ^ m)).sum := by
  obtain ⟨u, hu⟩ := ea
  obtain ⟨v, hv⟩ := eb
  by_cases h : b = a
  · rw [h]
    refine ⟨2, by decide, by decide, ?_⟩
    have hf := mersenne_fourth_power_popcount 0 a ha
    rw [pow_zero, one_mul] at hf
    rw [← pow_two, ← pow_mul, show 2 * 2 = 4 by decide, hf]
    exact ⟨a - 1, by omega⟩
  by_cases hgap : b = a + 2
  · subst hgap
    by_cases big : 12 ≤ a
    · refine ⟨4, by decide, by decide, ?_⟩
      rw [gapTwo a big]
      exact ⟨2 * a - 1, by omega⟩
    have casesA : a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10 := by omega
    rcases casesA with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, by decide, by decide, 5, by decide⟩
    · exact ⟨3, by decide, by decide, 5, by decide⟩
    · exact ⟨6, by decide, by decide, 16, by decide⟩
    · exact ⟨4, by decide, by decide, 18, by decide⟩
    · exact ⟨4, by decide, by decide, 19, by decide⟩
  by_cases hd : b = 2 * a
  · subst hd
    refine ⟨3, by decide, by decide, ?_⟩
    rw [show 2 * a = a + a by omega, doubleIndex a (by omega)]
    exact ⟨5 * u, by omega⟩
  refine ⟨2, by decide, by decide, ?_⟩
  by_cases hmid : b < 2 * a
  · have hs := middle (b - a - 4) (2 * a - b - 2)
    rw [show 6 + (b - a - 4) + (2 * a - b - 2) = a by omega,
        show 10 + (b - a - 4) + (b - a - 4) + (2 * a - b - 2) = b by omega] at hs
    rw [hs]
    exact ⟨u + v - 1, by omega⟩
  · have hs := farApart (a - 2) (b - 2 * a - 2)
    rw [show 2 + (a - 2) = a by omega,
        show 6 + (a - 2) + (a - 2) + (b - 2 * a - 2) = b by omega] at hs
    rw [hs]
    exact ⟨u + v - 1, by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem sharp :
    16065 = (2 ^ 6 - 1) * (2 ^ 8 - 1 : ℕ) ∧
    (Nat.digits 2 (16065 ^ 1)).sum = 8 ∧
    (Nat.digits 2 (16065 ^ 2)).sum = 12 ∧
    (Nat.digits 2 (16065 ^ 3)).sum = 18 ∧
    (Nat.digits 2 (16065 ^ 4)).sum = 28 ∧
    (Nat.digits 2 (16065 ^ 5)).sum = 32 ∧
    (Nat.digits 2 (16065 ^ 6)).sum = 33 := by decide

-- Restrict the residual problems to odd bases. Weight six is separated
-- from the unbounded weights so it can be treated with a fixed number of bits.
def H1 : Prop :=
  ∀ y : ℕ, Odd y → (Nat.digits 2 y).sum = 6 →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ y = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      y = (2 ^ a - 1) * (2 ^ b - 1)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum

def H2 : Prop :=
  ∀ y : ℕ, Odd y → 8 ≤ (Nat.digits 2 y).sum → Even (Nat.digits 2 y).sum →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ y = 2 ^ k - 1) →
    (¬ ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      y = (2 ^ a - 1) * (2 ^ b - 1)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum

lemma oddPart (x : ℕ) (hx : 0 < x) : ∃ r y : ℕ, Odd y ∧ x = 2 ^ r * y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x % 2 = 1
    · exact ⟨0, x, ⟨x / 2, by omega⟩, by simp⟩
    obtain ⟨r, y, hy, he⟩ := ih (x / 2) (by omega) (by omega)
    refine ⟨r + 1, y, hy, ?_⟩
    rw [pow_succ', mul_assoc, ← he]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1.H2 := by
  intro h6 h8 x hx hw he hM
  obtain ⟨r, y, hy, rfl⟩ := oddPart x hx
  have hpos : 0 < y := by obtain ⟨k, hk⟩ := hy; omega
  rw [digits_two_pow_mul hpos] at hw he
  have hnot : ¬ ∃ k : ℕ, 2 ≤ k ∧ y = 2 ^ k - 1 := by
    rintro ⟨k, hk, rfl⟩
    exact hM ⟨r, k, hk, rfl⟩
  suffices ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 (y ^ m)).sum by
    obtain ⟨m, hm, ho⟩ := this
    refine ⟨m, hm, ?_⟩
    rw [mul_pow, ← pow_mul, digits_two_pow_mul (pow_pos hpos m)]
    exact ho
  by_cases hf : ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ Even a ∧ Even b ∧
      y = (2 ^ a - 1) * (2 ^ b - 1)
  · obtain ⟨a, b, ha, hab, ea, eb, rfl⟩ := hf
    obtain ⟨m, hm, _, ho⟩ := twoMersenne a b ha hab ea eb
    exact ⟨m, hm, ho⟩
  by_cases six : (Nat.digits 2 y).sum = 6
  · exact h6 y hy six hnot hf
  · exact h8 y hy (by obtain ⟨k, hk⟩ := he; omega) he hnot hf

end OMA.R_oeis_a178253_R1_H2_R1
