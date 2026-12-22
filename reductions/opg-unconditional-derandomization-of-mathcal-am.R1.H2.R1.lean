import OMAReductions.R_opg_unconditional_derandomization_of_mathcal_am_R1

/-!
# Reduction opg-unconditional-derandomization-of-mathcal-am.R1.H2.R1

Perfect-completeness `AM` lies in `Σ₂` once Arthur's coins can be replaced by a polynomial-time
hitting set for the no-reply coins.

For a protocol with perfect completeness, `L x` holds iff every Arthur string `r < 2 ^ m` has a
Merlin reply. If `L x` fails, at least two thirds of the strings have no reply. Suppose a
polynomial-time bit function `G` lists `k(n)` strings `coin x i`, the `j`-th bit of `coin x i`
being `G ⟨x, i, j⟩`, and one of them has no reply whenever `x` is a no-instance. Then

  `L x ↔ ∃ Y, ∀ z, z ≥ k(n) ∨ V ⟨x, coin x z, digit_z Y⟩`,

where Merlin packs the `k(n)` replies as the base-`2 ^ m` digits of one number `Y`.
Completeness and soundness of this `Σ₂` characterization are proved here: digit packing and
extraction, the bound `Y < 2 ^ (k m + k)`, and the coin bound `coin x i < 2 ^ m`.

* `H1` (open core, a derandomization hypothesis): the
  hitting-set generator for the no-reply coins. It implies perfect-completeness `AM ⊆ NP`.
* `H2` (closure): the verifier `W` above is polynomial time whenever `V` and `G` are.
-/

namespace OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1

open Computability
open OMA.S_opg_unconditional_derandomization_of_mathcal_am

/-- Hitting sets for the no-reply coins: for every polynomial-time verifier `V` and coin length
`p`, a polynomial-time bit function `G` lists `k(n)` coin strings, and one of them has no Merlin
reply whenever at most a third of all coin strings have one. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (V : ℕ → Bool), InP V →
    ∃ (k : Polynomial ℕ) (G : ℕ → Bool), InP G ∧ ∀ x : ℕ,
      3 * goodCoins V x (p.eval (encodeNat x).length) ≤ 2 ^ p.eval (encodeNat x).length →
      ∃ i < k.eval (encodeNat x).length, ∀ y < 2 ^ p.eval (encodeNat x).length,
        V (Nat.pair x (Nat.pair (∑ j ∈ Finset.range (p.eval (encodeNat x).length),
          if G (Nat.pair x (Nat.pair i j)) = true then 2 ^ j else 0) y)) = false

/-- The packed verifier `W ⟨x, Y, z⟩ = (k(n) ≤ z) ∨ V ⟨x, coin x z, digit_z Y⟩` is polynomial
time, where `digit_z Y = Y / 2 ^ (m z) % 2 ^ m` and `m = p(n)`. -/
def H2 : Prop :=
  ∀ (k p : Polynomial ℕ) (V G : ℕ → Bool), InP V → InP G →
    InP (fun w =>
      decide (k.eval (encodeNat w.unpair.1).length ≤ w.unpair.2.unpair.2) ||
        V (Nat.pair w.unpair.1 (Nat.pair
          (∑ j ∈ Finset.range (p.eval (encodeNat w.unpair.1).length),
            if G (Nat.pair w.unpair.1 (Nat.pair w.unpair.2.unpair.2 j)) = true then 2 ^ j else 0)
          (w.unpair.2.unpair.1 / 2 ^ (p.eval (encodeNat w.unpair.1).length * w.unpair.2.unpair.2) %
            2 ^ p.eval (encodeNat w.unpair.1).length))))

lemma coin_lt (c : ℕ → Bool) : ∀ m : ℕ,
    ∑ j ∈ Finset.range m, (if c j = true then 2 ^ j else 0) < 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have := coin_lt c m
    split_ifs <;> omega

lemma digits_lt (b : ℕ) (y : ℕ → ℕ) (hy : ∀ i, y i < b) : ∀ k : ℕ,
    ∑ i ∈ Finset.range k, y i * b ^ i < b ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := digits_lt b y hy k
    have h2 : (y k + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ (hy k)
    nlinarith

lemma digits_shift (b : ℕ) (y : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), y i * b ^ i =
      b * ∑ i ∈ Finset.range k, y (i + 1) * b ^ i + y 0 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    ring
  · simp

lemma digits_get (b : ℕ) (hb : 0 < b) : ∀ (z k : ℕ) (y : ℕ → ℕ), (∀ i, y i < b) → z < k →
    (∑ i ∈ Finset.range k, y i * b ^ i) / b ^ z % b = y z
  | z, 0, _, _, hz => absurd hz (Nat.not_lt_zero z)
  | 0, k + 1, y, hy, _ => by
    rw [digits_shift, pow_zero, Nat.div_one, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (hy 0)
  | z + 1, k + 1, y, hy, hz => by
    rw [digits_shift, pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : (b * ∑ i ∈ Finset.range k, y (i + 1) * b ^ i + y 0) / b =
        ∑ i ∈ Finset.range k, y (i + 1) * b ^ i := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt (hy 0),
        Nat.zero_add]
    rw [hdiv]
    exact digits_get b hb z k (fun i => y (i + 1)) (fun i => hy (i + 1)) (by omega)

theorem main : H1 → H2 → OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1.H2 := by
  intro h1 h2 L p₁ V₁ hV₁ _ _ _ hPi hsound
  obtain ⟨k, G, hG, hhit⟩ := h1 p₁ V₁ hV₁
  refine ⟨k * p₁ + k, _, h2 k p₁ V₁ G hV₁ hG, fun x => ?_⟩
  simp only [Nat.unpair_pair]
  set n := (encodeNat x).length with hn
  set m := p₁.eval n with hm
  set K := k.eval n with hK
  have hQ : (k * p₁ + k).eval n = K * m + K := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, hK, hm]
  rw [hQ]
  have hKQ : K ≤ 2 ^ (K * m + K) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  set coin : ℕ → ℕ := fun i => ∑ j ∈ Finset.range m,
    if G (Nat.pair x (Nat.pair i j)) = true then 2 ^ j else 0 with hcoin
  have hcoin_lt : ∀ i, coin i < 2 ^ m := fun i => coin_lt _ m
  constructor
  · intro hx
    have hall := (hPi x).1 hx
    choose! yf hyf_lt hyf using fun i => hall (coin i) (hcoin_lt i)
    refine ⟨∑ i ∈ Finset.range K, yf i * (2 ^ m) ^ i, ?_, fun z _ => ?_⟩
    · calc ∑ i ∈ Finset.range K, yf i * (2 ^ m) ^ i < (2 ^ m) ^ K :=
            digits_lt (2 ^ m) yf hyf_lt K
        _ = 2 ^ (K * m) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (K * m + K) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
    · by_cases hz : K ≤ z
      · rw [Bool.or_eq_true]
        exact Or.inl (decide_eq_true hz)
      · have hdig : (∑ i ∈ Finset.range K, yf i * (2 ^ m) ^ i) / 2 ^ (m * z) % 2 ^ m = yf z := by
          rw [pow_mul]
          exact digits_get (2 ^ m) (Nat.pos_of_ne_zero (by positivity)) z K yf hyf_lt
            (by omega)
        rw [hdig, Bool.or_eq_true]
        exact Or.inr (hyf z)
  · rintro ⟨Y, _, hY⟩
    by_contra hx
    have hx' : L x = false := by simpa using hx
    obtain ⟨i, hi, hno⟩ := hhit x (hsound x hx')
    have hi' : i < K := hi
    have hW := hY i (lt_of_lt_of_le hi' hKQ)
    rw [Bool.or_eq_true, decide_eq_true_iff] at hW
    rcases hW with hW | hW
    · exact absurd hW (by omega)
    · have hlt : (Y / 2 ^ (m * i) % 2 ^ m) < 2 ^ m := Nat.mod_lt _ (by positivity)
      exact Bool.false_ne_true ((hno _ hlt).symm.trans hW)

end OMA.R_opg_unconditional_derandomization_of_mathcal_am_R1_H2_R1
