import FormalConjectures.OEIS.«153330»

-- Reduction OeisA153330.conjecture3.R2 of Collatz step differences — conjecture3
-- Credit: @mjg397

/-!
# Collatz step differences: a 3/2 bound leaves only the value -3

For a terminating `n` with `k` steps, `U` odd steps and `E = k - U` halvings, the Collatz ratio is
`P(n) = 2^E / (3^U * n) ≥ 1`. The merged reduction `OeisA153330.conjecture3.R1` (by @mbilenko03)
derives conjecture 3 from the uniform bound `P(n) < 4/3`. This file separates what that bound is
really needed for.

* `H1` (weaker bound): `P(n) < (3/2) * (1 - 1/n)` for every terminating `n ≥ 4`, written as
  `2 * 2^E < 3 * 3^U * (n - 1)`. For `n ≥ 9` it follows from `P(n) < 4/3`, and for `4 ≤ n ≤ 8`
  it is a direct computation, so it is implied by hypothesis `H2` of `R1` and asks for less:
  the constant `3/2` instead of `4/3`.
* `H2` (the single remaining value): the step difference `a n` is never `-3`.

Why this is enough. With `(U, E)` for `n` and `(U', E')` for `n + 1`, `H1` and the lower bound
`P ≥ 1` give `2/3 < 2^(E'-E) / 3^(U'-U) < 3/2` for `n ≥ 4`. Exponent pairs in that band have
`(U'-U) + (E'-E)` equal to `3`, to `-3`, or of absolute value `5x + 8y` (lemma `band_nat`, a
finite check below 28 and the fact that every integer from 28 on is `5x + 8y`). The value `3` is
exempt in the target, the value `-3` is `H2`, and `n ≤ 3` is computed upstream. So every
excluded value other than `-3` (that is `-1`, `-6`, `±2`, `±4`, `±7`, `±9`, `±11`, `±12`, `±14`,
`±17`, `±19`, `±22`, `±27`) is ruled out by the 3/2 bound alone.

The lemmas `iter_eq_one_of_steps`, `card_succ` and `ratio_inv` are taken from `R1`.
-/

namespace OMA.R_OeisA153330_conjecture3_R2

open OeisA153330

/-- Weaker bound: for every terminating `n ≥ 4` with `k` Collatz steps of which `U` are odd,
`2 * 2^(k - U) < 3 * 3^U * (n - 1)`, i.e. the Collatz ratio stays below `(3/2) * (1 - 1/n)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n → collatzSteps n = some k →
    2 * 2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) <
      3 * (3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * (n - 1))

/-- The single remaining value: the step difference is never `-3`. -/
def H2 : Prop :=
  ∀ n : ℕ, a n ≠ some (-3)

lemma iter_eq_one_of_steps {n k : ℕ} (h : collatzSteps n = some k) :
    collatzStep^[k] n = 1 := by
  unfold collatzSteps at h
  split_ifs at h with h0 hex
  · obtain rfl := Option.some.inj h
    exact Nat.sInf_mem hex

lemma card_succ (n k : ℕ) :
    ((Finset.range (k + 1)).filter (fun i => collatzStep^[i] n % 2 = 1)).card =
      ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card +
        (if collatzStep^[k] n % 2 = 1 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma ratio_inv (n : ℕ) : ∀ k : ℕ,
    ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ k ∧
    3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n ≤
      2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) *
        collatzStep^[k] n := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hle, hineq⟩ := ih
    rw [card_succ, Function.iterate_succ_apply']
    generalize ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card = u at hle hineq ⊢
    generalize collatzStep^[k] n = x at hineq ⊢
    by_cases hx : x % 2 = 1
    · have h0 : ¬ x % 2 = 0 := by omega
      rw [if_pos hx]
      simp only [collatzStep, if_neg h0]
      refine ⟨by omega, ?_⟩
      have hk : k + 1 - (u + 1) = k - u := by omega
      rw [hk, pow_succ]
      have hp : 0 < 2 ^ (k - u) := pow_pos (by norm_num) _
      calc 3 ^ u * 3 * n = 3 * (3 ^ u * n) := by ring
        _ ≤ 3 * (2 ^ (k - u) * x) := Nat.mul_le_mul_left 3 hineq
        _ ≤ 2 ^ (k - u) * (3 * x + 1) := by nlinarith
    · have h0 : x % 2 = 0 := by omega
      rw [if_neg hx, add_zero]
      simp only [collatzStep, h0, if_true]
      refine ⟨by omega, ?_⟩
      have hk : k + 1 - u = (k - u) + 1 := by omega
      rw [hk, pow_succ]
      have hd : 2 * (x / 2) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)
      calc 3 ^ u * n ≤ 2 ^ (k - u) * x := hineq
        _ = 2 ^ (k - u) * 2 * (x / 2) := by rw [mul_assoc, hd]

/-- Every natural number from 28 on is `5x + 8y`. -/
lemma rep_ge_28 : ∀ m : ℕ, 28 ≤ m → ∃ x y : ℕ, m = 5 * x + 8 * y := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h33 : m < 33
    · have hcases : m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact ⟨4, 1, by omega⟩
      · exact ⟨1, 3, by omega⟩
      · exact ⟨6, 0, by omega⟩
      · exact ⟨3, 2, by omega⟩
      · exact ⟨0, 4, by omega⟩
    · obtain ⟨x, y, hxy⟩ := ih (m - 5) (by omega) (by omega)
      exact ⟨x + 1, y, by omega⟩

/-- The finite part of the band: exponent pairs below 28 with `2/3 < 2^v / 3^u < 3/2`. -/
lemma band_small : ∀ u : Fin 28, ∀ v : Fin 28,
    2 * 2 ^ v.1 < 3 * 3 ^ u.1 → 2 * 3 ^ u.1 < 3 * 2 ^ v.1 →
      (u.1 + v.1 = 3 ∨ ∃ x : Fin 11, ∃ y : Fin 5, u.1 + v.1 = 5 * x.1 + 8 * y.1) := by
  decide +kernel

/-- Exponent pairs with `2/3 < 2^v / 3^u < 3/2` have `u + v = 3` or `u + v = 5x + 8y`. -/
lemma band_core {u v : ℕ} (h1 : 2 * 2 ^ v < 3 * 3 ^ u) (h2 : 2 * 3 ^ u < 3 * 2 ^ v) :
    u + v = 3 ∨ ∃ x y : ℕ, u + v = 5 * x + 8 * y := by
  by_cases huv : 28 ≤ u + v
  · exact Or.inr (rep_ge_28 _ huv)
  · rcases band_small ⟨u, by omega⟩ ⟨v, by omega⟩ h1 h2 with h | ⟨x, y, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨x.1, y.1, h⟩

lemma unit_of_lt {u v : ℕ} (h : 2 * (2 ^ v * 3 ^ u) < 3) : u = 0 ∧ v = 0 := by
  have h2 : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by norm_num)
  have h3 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  constructor
  · by_contra hu
    have h3' : 3 ^ 1 ≤ 3 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm := Nat.mul_le_mul h2 h3'
    linarith
  · by_contra hv
    have h2' : 2 ^ 1 ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm := Nat.mul_le_mul h2' h3
    linarith

/-- The band in terms of the four exponents: `p, q` odd steps and halvings of `n`, and `r, s`
those of `n + 1`. The total step counts differ by `w`, with `w = 3` or `w = 5x + 8y`. -/
lemma band_nat {p q r s : ℕ}
    (hA : 2 * (2 ^ s * 3 ^ p) < 3 * (3 ^ r * 2 ^ q))
    (hB : 2 * (3 ^ r * 2 ^ q) < 3 * (2 ^ s * 3 ^ p)) :
    ∃ w : ℕ, (r + s = p + q + w ∨ p + q = r + s + w) ∧
      (w = 3 ∨ ∃ x y : ℕ, w = 5 * x + 8 * y) := by
  rcases le_total p r with hpr | hpr <;> rcases le_total q s with hqs | hqs
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
    have g1 : 2 * 2 ^ v < 3 * 3 ^ u := by
      have e1 : 2 ^ q * 3 ^ p * (2 * 2 ^ v) = 2 * (2 ^ (q + v) * 3 ^ p) := by rw [pow_add]; ring
      have e2 : 2 ^ q * 3 ^ p * (3 * 3 ^ u) = 3 * (3 ^ (p + u) * 2 ^ q) := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_left (by rw [e1, e2]; exact hA)
    have g2 : 2 * 3 ^ u < 3 * 2 ^ v := by
      have e1 : 2 ^ q * 3 ^ p * (2 * 3 ^ u) = 2 * (3 ^ (p + u) * 2 ^ q) := by rw [pow_add]; ring
      have e2 : 2 ^ q * 3 ^ p * (3 * 2 ^ v) = 3 * (2 ^ (q + v) * 3 ^ p) := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_left (by rw [e1, e2]; exact hB)
    exact ⟨u + v, Or.inl (by omega), band_core g1 g2⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
    have g : 2 * (2 ^ v * 3 ^ u) < 3 := by
      have e1 : 2 ^ s * 3 ^ p * (2 * (2 ^ v * 3 ^ u)) = 2 * (3 ^ (p + u) * 2 ^ (s + v)) := by
        rw [pow_add, pow_add]; ring
      have e2 : 2 ^ s * 3 ^ p * 3 = 3 * (2 ^ s * 3 ^ p) := by ring
      exact Nat.lt_of_mul_lt_mul_left (by rw [e1, e2]; exact hB)
    obtain ⟨rfl, rfl⟩ := unit_of_lt g
    exact ⟨0, Or.inl (by omega), Or.inr ⟨0, 0, rfl⟩⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
    have g : 2 * (2 ^ v * 3 ^ u) < 3 := by
      have e1 : 2 ^ q * 3 ^ r * (2 * (2 ^ v * 3 ^ u)) = 2 * (2 ^ (q + v) * 3 ^ (r + u)) := by
        rw [pow_add, pow_add]; ring
      have e2 : 2 ^ q * 3 ^ r * 3 = 3 * (3 ^ r * 2 ^ q) := by ring
      exact Nat.lt_of_mul_lt_mul_left (by rw [e1, e2]; exact hA)
    obtain ⟨rfl, rfl⟩ := unit_of_lt g
    exact ⟨0, Or.inl (by omega), Or.inr ⟨0, 0, rfl⟩⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
    have g1 : 2 * 2 ^ v < 3 * 3 ^ u := by
      have e1 : 2 ^ s * 3 ^ r * (2 * 2 ^ v) = 2 * (3 ^ r * 2 ^ (s + v)) := by rw [pow_add]; ring
      have e2 : 2 ^ s * 3 ^ r * (3 * 3 ^ u) = 3 * (2 ^ s * 3 ^ (r + u)) := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_left (by rw [e1, e2]; exact hB)
    have g2 : 2 * 3 ^ u < 3 * 2 ^ v := by
      have e1 : 2 ^ s * 3 ^ r * (2 * 3 ^ u) = 2 * (2 ^ s * 3 ^ (r + u)) := by rw [pow_add]; ring
      have e2 : 2 ^ s * 3 ^ r * (3 * 2 ^ v) = 3 * (3 ^ r * 2 ^ (s + v)) := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_left (by rw [e1, e2]; exact hA)
    exact ⟨u + v, Or.inr (by omega), band_core g1 g2⟩

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture3 := by
  intro h1 h2 n v hn ha hv
  by_cases hsmall : n < 4
  · interval_cases n
    · rw [a_1] at ha; cases ha; exact absurd rfl hv.1
    · rw [a_2] at ha; cases ha; exact absurd rfl hv.2.2
    · rw [a_3] at ha; cases ha; exact ⟨1, 0, rfl⟩
  replace hsmall : 4 ≤ n := by omega
  have ha0 := ha
  unfold a at ha
  rw [if_neg (by omega)] at ha
  rcases hs2 : collatzSteps (n + 1) with _ | s2 <;> rcases hs1 : collatzSteps n with _ | s1 <;>
    rw [hs2, hs1] at ha <;> simp at ha
  obtain ⟨hle1, hinv1⟩ := ratio_inv n s1
  obtain ⟨hle2, hinv2⟩ := ratio_inv (n + 1) s2
  rw [iter_eq_one_of_steps hs1, mul_one] at hinv1
  rw [iter_eq_one_of_steps hs2, mul_one] at hinv2
  have hb1 := h1 n s1 hsmall hs1
  have hb2 := h1 (n + 1) s2 (by omega) hs2
  rw [Nat.add_sub_cancel] at hb2
  set u1 := ((Finset.range s1).filter (fun i => collatzStep^[i] n % 2 = 1)).card with hu1
  set u2 := ((Finset.range s2).filter (fun i => collatzStep^[i] (n + 1) % 2 = 1)).card with hu2
  have hA : 2 * (2 ^ (s2 - u2) * 3 ^ u1) < 3 * (3 ^ u2 * 2 ^ (s1 - u1)) := by
    calc 2 * (2 ^ (s2 - u2) * 3 ^ u1) = 2 * 2 ^ (s2 - u2) * 3 ^ u1 := by ring
      _ < 3 * (3 ^ u2 * n) * 3 ^ u1 := Nat.mul_lt_mul_of_pos_right hb2 (by positivity)
      _ = 3 * 3 ^ u2 * (3 ^ u1 * n) := by ring
      _ ≤ 3 * 3 ^ u2 * 2 ^ (s1 - u1) := Nat.mul_le_mul_left _ hinv1
      _ = 3 * (3 ^ u2 * 2 ^ (s1 - u1)) := by ring
  have hB : 2 * (3 ^ u2 * 2 ^ (s1 - u1)) < 3 * (2 ^ (s2 - u2) * 3 ^ u1) := by
    calc 2 * (3 ^ u2 * 2 ^ (s1 - u1)) = 2 * 2 ^ (s1 - u1) * 3 ^ u2 := by ring
      _ < 3 * (3 ^ u1 * (n - 1)) * 3 ^ u2 := Nat.mul_lt_mul_of_pos_right hb1 (by positivity)
      _ ≤ 3 * (3 ^ u1 * (n + 1)) * 3 ^ u2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (by omega)))
      _ = 3 * 3 ^ u1 * (3 ^ u2 * (n + 1)) := by ring
      _ ≤ 3 * 3 ^ u1 * 2 ^ (s2 - u2) := Nat.mul_le_mul_left _ hinv2
      _ = 3 * (2 ^ (s2 - u2) * 3 ^ u1) := by ring
  obtain ⟨w, hw, hrep⟩ := band_nat hA hB
  have hvw : v = (w : ℤ) ∨ v = -(w : ℤ) := by
    rcases hw with h | h
    · left; omega
    · right; omega
  rcases hrep with h3 | ⟨x, y, hxy⟩
  · rcases hvw with hv' | hv'
    · exact absurd (by omega) hv.2.1
    · have hm : v = -3 := by omega
      rw [hm] at ha0
      exact absurd ha0 (h2 n)
  · refine ⟨x, y, ?_⟩
    rcases hvw with hv' | hv'
    · rw [hv', Int.natAbs_natCast]; exact hxy
    · rw [hv', Int.natAbs_neg, Int.natAbs_natCast]; exact hxy

end OMA.R_OeisA153330_conjecture3_R2
