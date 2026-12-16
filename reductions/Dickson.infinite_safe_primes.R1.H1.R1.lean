import OMAReductions.R_Dickson_infinite_safe_primes_R1

/-!
Two additive frequencies detect the equations q = 2p + 1 and r = 4p + 3.
The modulus 10X exceeds every value in the three prime sums, so the
orthogonality relations enforce equality in the natural numbers.

At scale X = 2^k take major frequencies a for which some multiple da,
1 ≤ d ≤ k, lies within k² of zero modulo 10X. The inputs concern the
product of the major sets and its complement. Only a one-sided estimate
is required on the latter.
-/

namespace OMA.R_Dickson_infinite_safe_primes_R1_H1_R1

open Finset

lemma orthogonal {N x y : ℕ} [NeZero N] (hx : x < N) (hy : y < N) (hne : x ≠ y) :
    (∑ a : ZMod N, ZMod.stdAddChar (((x : ZMod N) - (y : ZMod N)) * a)) = 0 := by
  have h : (x : ZMod N) - (y : ZMod N) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val (sub_eq_zero.mp he)
    rw [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] at hv
    exact hne hv
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

lemma vanish {N x y q r : ℕ} [NeZero N]
    (hx : x < N) (hy : y < N) (hq : q < N) (hr : r < N)
    (hne : ¬(x = q ∧ y = r)) :
    (∑ w : ZMod N × ZMod N,
      ZMod.stdAddChar ((x : ZMod N) * w.1 + (y : ZMod N) * w.2) *
      ZMod.stdAddChar (-(q : ZMod N) * w.1) *
      ZMod.stdAddChar (-(r : ZMod N) * w.2)) = 0 := by
  rw [Fintype.sum_prod_type]
  have e (a b : ZMod N) :
      ZMod.stdAddChar ((x : ZMod N) * a + (y : ZMod N) * b) *
      ZMod.stdAddChar (-(q : ZMod N) * a) * ZMod.stdAddChar (-(r : ZMod N) * b) =
      ZMod.stdAddChar (((x : ZMod N) - (q : ZMod N)) * a) *
      ZMod.stdAddChar (((y : ZMod N) - (r : ZMod N)) * b) := by
    simp only [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [e, ← sum_mul_sum]
  by_cases h : x = q
  · rw [orthogonal hy hr (fun h' => hne ⟨h,h'⟩), mul_zero]
  · rw [orthogonal hx hq h, zero_mul]

lemma detect {X : ℕ} [NeZero (10 * X)]
    (h : 0 < (∑ w : ZMod (10 * X) × ZMod (10 * X),
      (∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
        ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 + ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
      (∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime, ZMod.stdAddChar (-(q : ZMod (10 * X)) * w.1)) *
      (∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime, ZMod.stdAddChar (-(r : ZMod (10 * X)) * w.2))).re) :
    ∃ p ≥ X, p.Prime ∧ (2 * p + 1).Prime ∧ (4 * p + 3).Prime := by
  by_contra hn
  simp only [mul_sum, sum_mul] at h
  apply h.not_ge
  suffices (∑ w : ZMod (10 * X) × ZMod (10 * X),
      ∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime,
      ∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime,
      ∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
        ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 + ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2) *
        ZMod.stdAddChar (-(q : ZMod (10 * X)) * w.1) *
        ZMod.stdAddChar (-(r : ZMod (10 * X)) * w.2)) = 0 by
    rw [this, Complex.zero_re]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  obtain ⟨hri, hr⟩ := mem_filter.mp hr
  have hr' := (mem_Ico.mp hri).2
  rw [sum_comm]
  apply sum_eq_zero
  intro q hq
  obtain ⟨hqi, hq⟩ := mem_filter.mp hq
  have hq' := (mem_Ico.mp hqi).2
  rw [sum_comm]
  apply sum_eq_zero
  intro p hp
  obtain ⟨hpi, hp⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hpi
  apply vanish (by omega) (by omega) (by omega) (by omega)
  rintro ⟨rfl,rfl⟩
  exact hn ⟨p,hlo,hp,hq,hr⟩

/-- Major frequency pairs give a positive contribution at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let X : ℕ := 2 ^ k
    let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
      ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
        10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
    let F := fun w : ZMod (10 * X) × ZMod (10 * X) =>
      (∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
        ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 +
          ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
      (∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime,
        ZMod.stdAddChar (-(q : ZMod (10 * X)) * w.1)) *
      (∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime,
        ZMod.stdAddChar (-(r : ZMod (10 * X)) * w.2))
    2 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, F w).re

/-- Minor frequency pairs cannot cancel more than half the stated lower bound. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X : ℕ := 2 ^ k
    let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
      ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
        10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
    let F := fun w : ZMod (10 * X) × ZMod (10 * X) =>
      (∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
        ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 +
          ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
      (∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime,
        ZMod.stdAddChar (-(q : ZMod (10 * X)) * w.1)) *
      (∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime,
        ZMod.stdAddChar (-(r : ZMod (10 * X)) * w.2))
    show Prop from -((X : ℝ) ^ 3) ≤ (k : ℝ) ^ 4 * (∑ w ∈ univ \ (A ×ˢ A), F w).re

theorem main : H1 → H2 → OMA.R_Dickson_infinite_safe_primes_R1.H1 := by
  rintro major ⟨K, minor⟩
  rw [OMA.R_Dickson_infinite_safe_primes_R1.H1, Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨k, hk, hmaj⟩ := major (max K B)
  let X : ℕ := 2 ^ k
  let A := (univ : Finset (ZMod (10 * X))).filter fun a =>
    ∃ d ∈ Icc 1 k, ((d : ZMod (10 * X)) * a).val ≤ k ^ 2 ∨
      10 * X ≤ ((d : ZMod (10 * X)) * a).val + k ^ 2
  let F := fun w : ZMod (10 * X) × ZMod (10 * X) =>
    (∑ p ∈ (Ico X (2 * X)).filter Nat.Prime,
      ZMod.stdAddChar (((2 * p + 1 : ℕ) : ZMod (10 * X)) * w.1 +
        ((4 * p + 3 : ℕ) : ZMod (10 * X)) * w.2)) *
    (∑ q ∈ (Ico (2 * X) (4 * X)).filter Nat.Prime,
      ZMod.stdAddChar (-(q : ZMod (10 * X)) * w.1)) *
    (∑ r ∈ (Ico (4 * X) (8 * X)).filter Nat.Prime,
      ZMod.stdAddChar (-(r : ZMod (10 * X)) * w.2))
  change 2 * (X : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 * (∑ w ∈ A ×ˢ A, F w).re at hmaj
  have hmin : -((X : ℝ) ^ 3) ≤ (k : ℝ) ^ 4 * (∑ w ∈ univ \ (A ×ˢ A), F w).re :=
    minor k (by omega)
  have hx : k < X := Nat.lt_two_pow_self
  have hpos : 0 < (∑ w, F w).re := by
    rw [← sum_sdiff (subset_univ (A ×ˢ A)), Complex.add_re]
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (k : ℝ)^4 by positivity) h
    have hx' : 0 < (X : ℝ) ^ 3 := by positivity
    linarith
  obtain ⟨p,hp,ha,hb,hc⟩ := detect (X := X) hpos
  exact ⟨p, ⟨Nat.prime_iff.mp ha, Nat.prime_iff.mp hb, Nat.prime_iff.mp hc⟩, by omega⟩

end OMA.R_Dickson_infinite_safe_primes_R1_H1_R1
