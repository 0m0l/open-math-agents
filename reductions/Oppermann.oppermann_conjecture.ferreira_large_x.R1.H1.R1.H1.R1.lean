import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dyadic rational-grid prime-occupancy decomposition for the short-interval von Mangoldt lower bound
Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H1.

1. First hypothesis isolates a pure natural-number prime-occupancy lower bound (at least r + 5
   primes) on aligned dyadic grid blocks of sub-square-root rational exponent p / q < 1 / 2.
2. Second hypothesis aligns any real-power window (x, x + floor(x^(1/2 - (q - 2p)/(4q)))] inside
   the dyadic shell [2^r, 2^(r+1)) so that it contains a full dyadic grid block of width 2^(p*r/q).
3. Third hypothesis converts prime cardinality inside any sub-collection bounded below by 2^r into
   a von Mangoldt mass lower bound on the enclosing finite set.
4. Fourth hypothesis bounds the polylogarithmic proper-prime-power threshold on [2^r, 2^(r+1))
   strictly below (r + 5) * r * Real.log 2.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1

/-- Aligned dyadic sub-intervals of sub-square-root rational exponent p / q < 1 / 2 contain at
least r + 5 primes at all sufficiently large dyadic scales r. -/
def H1 : Prop :=
  ∃ p q : ℕ, 0 < p ∧ 2 * p < q ∧ ∀ᶠ r : ℕ in Filter.atTop,
    ∀ j ∈ Finset.Icc (2 ^ (r - p * r / q)) (2 ^ (r + 1 - p * r / q)),
      r + 5 ≤ ((Finset.Ioc (j * 2 ^ (p * r / q)) ((j + 1) * 2 ^ (p * r / q))).filter Nat.Prime).card

/-- Sub-square-root real-power windows inside the dyadic shell [2^r, 2^(r+1)) contain an aligned
dyadic grid block of width 2^(p*r/q) once 8q <= r. -/
def H2 : Prop :=
  ∀ p q r x : ℕ, 0 < p → 2 * p < q → 8 * q ≤ r → 2 ^ r ≤ x → x < 2 ^ (r + 1) →
    ∃ j ∈ Finset.Icc (2 ^ (r - p * r / q)) (2 ^ (r + 1 - p * r / q)),
      Finset.Ioc (j * 2 ^ (p * r / q)) ((j + 1) * 2 ^ (p * r / q)) ⊆
        Finset.Ioc x (x + ⌊(x : ℝ) ^ (1 / (2 : ℝ) - ((q : ℝ) - 2 * (p : ℝ)) / (4 * (q : ℝ)))⌋₊)

/-- Prime occupancy inside a sub-collection bounded below by 2^r yields a von Mangoldt mass lower
bound on the enclosing finite set. -/
def H3 : Prop :=
  ∀ (r : ℕ) (T S : Finset ℕ), T ⊆ S → (∀ m ∈ T, 2 ^ r ≤ m) →
    (((T.filter Nat.Prime).card : ℝ) * (r : ℝ)) * Real.log 2 ≤
      ∑ m ∈ S, ArithmeticFunction.vonMangoldt m

/-- Dyadic shell upper bound on the polylogarithmic proper-prime-power threshold. -/
def H4 : Prop :=
  ∀ r x : ℕ, 1 ≤ r → 2 ^ r ≤ x → x < 2 ^ (r + 1) →
    (Nat.log 2 (x + x.sqrt) : ℝ) * Real.log ((x + x.sqrt : ℕ) : ℝ) <
      (((r + 5 : ℕ) : ℝ) * (r : ℝ)) * Real.log 2

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H1 := by
  rintro ⟨p, q, hp, hpq, h1⟩ h2 h3 h4
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.1 h1
  unfold OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H1
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hpq_real : 2 * (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show 2 * p + 1 ≤ q by omega)
  have hq4_pos : (0 : ℝ) < 4 * (q : ℝ) := by linarith
  set c : ℝ := ((q : ℝ) - 2 * (p : ℝ)) / (4 * (q : ℝ))
  have hc0 : 0 < c := div_pos (by linarith) hq4_pos
  have hc1 : c < 1 / (2 : ℝ) := by
    dsimp [c]
    rw [div_lt_div_iff₀ hq4_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨c, hc0, hc1, Filter.eventually_atTop.2 ⟨2 ^ (R + 8 * q + 1), fun x hx => ?_⟩⟩
  have hpow_pos : 0 < 2 ^ (R + 8 * q + 1) := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le hpow_pos hx
  set r : ℕ := Nat.log 2 x
  have hr_big : R + 8 * q + 1 ≤ r := Nat.le_log_of_pow_le (by norm_num) hx
  have h2r_le : 2 ^ r ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hx_lt : x < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  obtain ⟨j, hj_mem, hsub⟩ := h2 p q r x hp hpq (by omega) h2r_le hx_lt
  set a : ℕ := p * r / q
  set T : Finset ℕ := Finset.Ioc (j * 2 ^ a) ((j + 1) * 2 ^ a)
  set S : Finset ℕ := Finset.Ioc x (x + ⌊(x : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊)
  have ha_le : a ≤ r := by
    have hmul1 : q * a ≤ p * r := Nat.mul_div_le (p * r) q
    have hmul2 : p * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
    exact Nat.le_of_mul_le_mul_left (hmul1.trans hmul2) (by omega)
  have hj_lo : 2 ^ (r - a) ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have h2r_j : 2 ^ r ≤ j * 2 ^ a := by
    calc 2 ^ r = 2 ^ (r - a + a) := by rw [Nat.sub_add_cancel ha_le]
      _ = 2 ^ (r - a) * 2 ^ a := pow_add 2 (r - a) a
      _ ≤ j * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) hj_lo
  have hT_ge : ∀ m ∈ T, 2 ^ r ≤ m := by
    intro m hm
    have hjm : j * 2 ^ a < m := (Finset.mem_Ioc.mp hm).1
    omega
  have hcard : r + 5 ≤ (T.filter Nat.Prime).card := hR r (by omega) j hj_mem
  have hcard_real : ((r + 5 : ℕ) : ℝ) ≤ ((T.filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcard
  have hlog2_nonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmass_step :
      (((r + 5 : ℕ) : ℝ) * (r : ℝ)) * Real.log 2 ≤
        (((T.filter Nat.Prime).card : ℝ) * (r : ℝ)) * Real.log 2 := by
    apply mul_le_mul_of_nonneg_right _ hlog2_nonneg
    exact mul_le_mul_of_nonneg_right hcard_real (Nat.cast_nonneg r)
  have hmass :
      (((T.filter Nat.Prime).card : ℝ) * (r : ℝ)) * Real.log 2 ≤
        ∑ m ∈ S, ArithmeticFunction.vonMangoldt m :=
    h3 r T S hsub hT_ge
  have hpoly :
      (Nat.log 2 (x + x.sqrt) : ℝ) * Real.log ((x + x.sqrt : ℕ) : ℝ) <
        (((r + 5 : ℕ) : ℝ) * (r : ℝ)) * Real.log 2 :=
    h4 r x (by omega) h2r_le hx_lt
  exact lt_of_lt_of_le hpoly (hmass_step.trans hmass)

end OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1
