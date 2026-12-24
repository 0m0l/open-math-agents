import OMAStatements.S_mo_21003
import Mathlib

/-!
# Homogeneous polynomial bijections and power classes

Let `d` be odd and `φ` a monic rational polynomial of degree `d`, with homogenization
`F(x, y) = ∑ φᵢ xⁱ y^(d-i)`. On the line `y = 0` one has `F(x, 0) = x^d`, and off it
`F(x, y) = y^d φ(x / y)`. Since `d` is odd, `s ↦ s^d` is injective on `ℚ` and every point of
`ℚ² \ {0}` is `(s t, s)` or `(s, 0)` for a unique `s ≠ 0`. So `F` is a bijection `ℚ² → ℚ` exactly
when `t ↦ [φ(t)]` is a bijection from `ℚ` onto the nontrivial classes of `ℚˣ / (ℚˣ)^d`.

By the classical description of `d`-th powers through `p`-adic valuations (`H1`), these classes
are read off from the valuations mod `d`. `H2` asks for a monic `φ` of odd degree `d` whose
valuation vector `(v_p(φ(t)) mod d)_p` is never zero, determines `t`, and takes every nonzero
value. Rescaling a form so that `F(1, 0) = 1` shows that, given `H1`, `H2` is equivalent to
the existence of a homogeneous polynomial bijection `ℚ² → ℚ` (an even degree form is never
injective, as `F(-x, -y) = F(x, y)`).

`main` proves: `H1 → H2 → ` the existence of a polynomial bijection `ℚ × ℚ → ℚ`.
-/

namespace OMA.R_mo_21003_R1

open Polynomial

/-- For odd `d`, a nonzero rational whose `p`-adic valuations are all divisible by `d` is a
`d`-th power. -/
def H1 : Prop :=
  ∀ d : ℕ, Odd d → ∀ q : ℚ, q ≠ 0 →
    (∀ p : ℕ, p.Prime → (d : ℤ) ∣ padicValRat p q) → ∃ s : ℚ, s ^ d = q

/-- A monic polynomial of odd degree `d` whose valuation vectors mod `d` give a bijection from
`ℚ` onto the nonzero vectors. -/
def H2 : Prop :=
  ∃ d : ℕ, Odd d ∧ ∃ φ : ℚ[X], φ.Monic ∧ φ.natDegree = d ∧
    (∀ t : ℚ, ∃ p : ℕ, p.Prime ∧ ¬ (d : ℤ) ∣ padicValRat p (φ.eval t)) ∧
    (∀ t u : ℚ, (∀ p : ℕ, p.Prime →
        (d : ℤ) ∣ padicValRat p (φ.eval t) - padicValRat p (φ.eval u)) → t = u) ∧
    (∀ c : ℚ, c ≠ 0 → (∀ p : ℕ, p.Prime → (d : ℤ) ∣ padicValRat p c) ∨
      ∃ t : ℚ, ∀ p : ℕ, p.Prime → (d : ℤ) ∣ padicValRat p c - padicValRat p (φ.eval t))

lemma eval_homog (φ : ℚ[X]) (d : ℕ) (x y : ℚ) :
    MvPolynomial.eval ![x, y]
    (∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (φ.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)) =
      ∑ i ∈ Finset.range (d + 1), φ.coeff i * x ^ i * y ^ (d - i) := by
  simp [map_sum]

lemma eval_homog_ne {φ : ℚ[X]} {d : ℕ} (hd : φ.natDegree = d) (x y : ℚ) (hy : y ≠ 0) :
    MvPolynomial.eval ![x, y] (∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (φ.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)) = y ^ d * φ.eval (x / y) := by
  rw [eval_homog, eval_eq_sum_range, hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : y ^ d = y ^ i * y ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hsplit, div_pow]
  field_simp

lemma eval_homog_zero {φ : ℚ[X]} {d : ℕ} (hm : φ.Monic) (hd : φ.natDegree = d) (x : ℚ) :
    MvPolynomial.eval ![x, 0] (∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (φ.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)) = x ^ d := by
  rw [eval_homog, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hc : φ.coeff d = 1 := by rw [← hd]; exact hm
  rw [hc, one_mul, add_eq_right]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < d := Finset.mem_range.mp hi
  rw [zero_pow (Nat.sub_ne_zero_of_lt hi'), mul_zero]

lemma val_pow_mul {d : ℕ} {s q : ℚ} (hs : s ≠ 0) (hq : q ≠ 0) (p : ℕ) [Fact p.Prime] :
    padicValRat p (s ^ d * q) = d * padicValRat p s + padicValRat p q := by
  rw [padicValRat.mul (pow_ne_zero d hs) hq, padicValRat.pow]

theorem main : H1 → H2 → type_of% @OMA.S_mo_21003.main := by
  intro h1 h2
  obtain ⟨d, hodd, φ, hm, hd, hnot, hinj, hsurj⟩ := h2
  -- `φ` has no rational root: the zero value has every valuation divisible by `d`.
  have hne : ∀ t : ℚ, φ.eval t ≠ 0 := by
    intro t ht
    obtain ⟨p, -, hp⟩ := hnot t
    exact hp (by rw [ht, padicValRat.zero]; exact dvd_zero _)
  have hd0 : d ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  -- the value at `(s t, s)` and at `(s, 0)`
  have hval : ∀ x y : ℚ, y ≠ 0 →
      MvPolynomial.eval ![x, y] (∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (φ.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)) = y ^ d * φ.eval (x / y) :=
    fun x y hy => eval_homog_ne hd x y hy
  have hval0 : ∀ x : ℚ, MvPolynomial.eval ![x, 0] (∑ i ∈ Finset.range (d + 1),
      MvPolynomial.C (φ.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i)) = x ^ d :=
    fun x => eval_homog_zero hm hd x
  refine ⟨∑ i ∈ Finset.range (d + 1),
    MvPolynomial.C (φ.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (d - i), ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    simp only at hxy
    by_cases hy : y = 0 <;> by_cases hy' : y' = 0
    · subst hy hy'
      rw [hval0, hval0] at hxy
      rw [(hodd.pow_inj).mp hxy]
    · -- `x ^ d = y' ^ d * φ(x' / y')` is impossible: `φ(x'/y')` would be a `d`-th power class
      subst hy
      rw [hval0, hval x' y' hy'] at hxy
      exfalso
      have hx : x ≠ 0 := by
        rintro rfl
        rw [zero_pow hd0] at hxy
        exact mul_ne_zero (pow_ne_zero d hy') (hne _) hxy.symm
      obtain ⟨p, hp, hnd⟩ := hnot (x' / y')
      have := Fact.mk hp
      apply hnd
      have e := congrArg (padicValRat p) hxy
      rw [padicValRat.pow, val_pow_mul hy' (hne _)] at e
      exact ⟨padicValRat p x - padicValRat p y', by rw [mul_sub]; linarith⟩
    · subst hy'
      rw [hval0, hval x y hy] at hxy
      exfalso
      have hx' : x' ≠ 0 := by
        rintro rfl
        rw [zero_pow hd0] at hxy
        exact mul_ne_zero (pow_ne_zero d hy) (hne _) hxy
      obtain ⟨p, hp, hnd⟩ := hnot (x / y)
      have := Fact.mk hp
      apply hnd
      have e := congrArg (padicValRat p) hxy
      rw [padicValRat.pow, val_pow_mul hy (hne _)] at e
      exact ⟨padicValRat p x' - padicValRat p y, by rw [mul_sub]; linarith⟩
    · rw [hval x y hy, hval x' y' hy'] at hxy
      have ht : x / y = x' / y' := by
        apply hinj
        intro p hp
        have := Fact.mk hp
        have e := congrArg (padicValRat p) hxy
        rw [val_pow_mul hy (hne _), val_pow_mul hy' (hne _)] at e
        exact ⟨padicValRat p y' - padicValRat p y, by rw [mul_sub]; linarith⟩
      rw [ht] at hxy
      have hyy : y ^ d = y' ^ d := mul_right_cancel₀ (hne _) hxy
      have hyy' : y = y' := (hodd.pow_inj).mp hyy
      subst hyy'
      have : x = x' := by
        have := congrArg (· * y) ht
        simpa [div_mul_cancel₀ _ hy] using this
      rw [this]
  · intro c
    by_cases hc : c = 0
    · refine ⟨(0, 0), ?_⟩
      simp only
      rw [hval0, zero_pow hd0, hc]
    rcases hsurj c hc with hall | ⟨t, ht⟩
    · obtain ⟨s, hs⟩ := h1 d hodd c hc hall
      exact ⟨(s, 0), by simp only; rw [hval0, hs]⟩
    · have hq : c / φ.eval t ≠ 0 := div_ne_zero hc (hne t)
      obtain ⟨s, hs⟩ := h1 d hodd (c / φ.eval t) hq (fun p hp => by
        have := Fact.mk hp
        rw [padicValRat.div hc (hne t)]
        exact ht p hp)
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [zero_pow hd0] at hs
        exact hq hs.symm
      refine ⟨(t * s, s), ?_⟩
      simp only
      rw [hval _ _ hs0, mul_div_cancel_right₀ _ hs0, hs, div_mul_cancel₀ _ (hne t)]

end OMA.R_mo_21003_R1
