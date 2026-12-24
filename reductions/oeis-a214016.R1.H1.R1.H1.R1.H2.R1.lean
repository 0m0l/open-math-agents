import OMAReductions.R_oeis_a214016_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic

-- Reduction oeis-a214016.R1.H1.R1.H1.R1.H2.R1 of step oeis-a214016.R1.H1.R1.H1.R1.H2
-- Credit: @Pampasgras

/-!
The step is a Bombieri–Vinogradov bound at level X^0.45 (X = 2^(20k)) for the single class
2p ≡ 1 (mod d) of each odd modulus d, at the single point X. It is reduced to the two analytic
inputs of the classical proof (Davenport, Multiplicative Number Theory, ch. 28):
* H1: Siegel–Walfisz, for primitive characters of small conductor 2 ≤ q ≤ k^16;
* H2: Bombieri's large-sieve mean value theorem, for primitive characters of conductor
  k^16 < q < 2^(9k), weighted by 1/φ(q).
Since log X = 20 k log 2, powers of k are powers of log X. The glue below is the rest of the
classical argument: orthogonality of characters for the class of 2⁻¹, passage from the
characters modulo d to the primitive characters that induce them, the exchange of moduli and
conductors with Σ_{m<D} 1/φ(m) ≤ (1 + log D)², and Chebyshev's lower bound for π(X).
-/

open Finset
open scoped BigOperators

namespace OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H2_R1

/-- Siegel–Walfisz at `X = 2^(20k)`: primitive characters of conductor `2 ≤ q ≤ k^16`. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ q : ℕ, 2 ≤ q → q ≤ k ^ 16 →
  ∀ χ : DirichletCharacter ℂ q, χ.conductor = q →
    (k : ℝ) ^ 24 * ‖∑ p ∈ (range (2 ^ (20*k))).filter Nat.Prime, χ p‖ ≤ 2 ^ (20*k)

/-- Bombieri's large-sieve mean value at `X = 2^(20k)`: primitive characters of conductor
`k^16 < q < 2^(9k)`, weighted by `1/φ(q)`. -/
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  (k : ℝ) ^ 8 * ∑ q ∈ (range (2 ^ (9*k))).filter (fun q => k ^ 16 < q),
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
      ‖∑ p ∈ (range (2 ^ (20*k))).filter Nat.Prime, χ p‖) / (q.totient : ℝ) ≤ 2 ^ (20*k)

/-! Elementary bounds -/

lemma le_totient_mul_card_divisors (m : ℕ) : m ≤ m.totient * m.divisors.card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  calc m = ∑ e ∈ m.divisors, e.totient := (Nat.sum_totient m).symm
    _ ≤ ∑ e ∈ m.divisors, m.totient := by
        apply Finset.sum_le_sum
        intro e he
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hm)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors he))
    _ = m.totient * m.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma inv_totient_le (m : ℕ) : (1 : ℝ) / m.totient ≤ (m.divisors.card : ℝ) / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h2 : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 : (m : ℝ) ≤ (m.totient : ℝ) * (m.divisors.card : ℝ) := by
    exact_mod_cast le_totient_mul_card_divisors m
  rw [div_le_div_iff₀ h1 h2]
  linarith

lemma sum_multiples_le (D q : ℕ) (hq : 0 < q) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ d ∈ (range D).filter (fun d => q ∣ d), g d ≤ ∑ m ∈ range D, g (q * m) := by
  have hsub : (range D).filter (fun d => q ∣ d) ⊆ (range D).image (fun m => q * m) := by
    intro d hd
    rw [mem_filter, mem_range] at hd
    obtain ⟨hdD, m, rfl⟩ := hd
    rw [mem_image]
    refine ⟨m, mem_range.mpr ?_, rfl⟩
    have : m ≤ q * m := Nat.le_mul_of_pos_left m hq
    omega
  calc ∑ d ∈ (range D).filter (fun d => q ∣ d), g d
      ≤ ∑ d ∈ (range D).image (fun m => q * m), g d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hg n)
    _ = ∑ m ∈ range D, g (q * m) := by
        rw [Finset.sum_image]
        intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hq h

lemma sum_inv_totient_le (D : ℕ) :
    ∑ m ∈ range D, (1 : ℝ) / m.totient ≤ (∑ m ∈ range D, (1 : ℝ) / m) ^ 2 := by
  calc ∑ m ∈ range D, (1 : ℝ) / m.totient
      ≤ ∑ m ∈ range D, (m.divisors.card : ℝ) / m :=
        Finset.sum_le_sum (fun m _ => inv_totient_le m)
    _ = ∑ m ∈ range D, ∑ e ∈ m.divisors, (1 : ℝ) / m := by
        apply Finset.sum_congr rfl
        intro m _
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ = ∑ e ∈ range D, ∑ m ∈ (range D).filter (fun m => e ∣ m ∧ m ≠ 0), (1 : ℝ) / m := by
        apply Finset.sum_comm'
        intro m e
        simp only [mem_range, Nat.mem_divisors, mem_filter]
        constructor
        · rintro ⟨hm, he, hm0⟩
          exact ⟨⟨hm, he, hm0⟩, lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) he) hm⟩
        · rintro ⟨⟨hm, he, hm0⟩, _⟩
          exact ⟨hm, he, hm0⟩
    _ ≤ ∑ e ∈ range D, ∑ j ∈ range D, ((1 : ℝ) / e) * ((1 : ℝ) / j) := by
        apply Finset.sum_le_sum
        intro e _
        rcases Nat.eq_zero_or_pos e with rfl | he
        · rw [Finset.sum_eq_zero]
          · exact Finset.sum_nonneg (fun j _ => by positivity)
          · intro m hm
            simp only [mem_filter, zero_dvd_iff] at hm
            exact absurd hm.2.1 hm.2.2
        · calc ∑ m ∈ (range D).filter (fun m => e ∣ m ∧ m ≠ 0), (1 : ℝ) / m
              ≤ ∑ m ∈ (range D).filter (fun m => e ∣ m), (1 : ℝ) / m := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro m hm
                  simp only [mem_filter] at hm ⊢
                  exact ⟨hm.1, hm.2.1⟩
                · intro m _ _
                  positivity
            _ ≤ ∑ j ∈ range D, (1 : ℝ) / ((e * j : ℕ) : ℝ) :=
                sum_multiples_le D e he (fun n => (1 : ℝ) / n) (fun n => by positivity)
            _ = ∑ j ∈ range D, ((1 : ℝ) / e) * ((1 : ℝ) / j) := by
                apply Finset.sum_congr rfl
                intro j _
                push_cast
                rw [one_div_mul_one_div]
    _ = (∑ m ∈ range D, (1 : ℝ) / m) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]

lemma sum_range_inv_le (D : ℕ) : ∑ m ∈ range D, (1 : ℝ) / m ≤ 1 + Real.log D := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hh : ∑ i ∈ range n, (1 : ℝ) / ((i + 1 : ℕ) : ℝ) = (harmonic n : ℝ) := by
    simp only [harmonic]
    push_cast
    simp only [one_div]
  have h := harmonic_le_one_add_log n
  have hlog : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) = 0 := by simp
  rw [h0, add_zero, hh]
  linarith

lemma sum_inv_totient_bound (k : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ range (2 ^ (9*k)), (1 : ℝ) / m.totient ≤ 100 * (k : ℝ)^2 := by
  have h1 := sum_inv_totient_le (2 ^ (9*k))
  have h2 := sum_range_inv_le (2 ^ (9*k))
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog : Real.log ((2 ^ (9*k) : ℕ) : ℝ) ≤ 9 * k := by
    push_cast
    rw [Real.log_pow]
    have h2' : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast
    nlinarith [mul_nonneg hk0 (show (0 : ℝ) ≤ 1 - Real.log 2 by linarith)]
  have hS : ∑ m ∈ range (2 ^ (9*k)), (1 : ℝ) / m ≤ 10 * k := by linarith
  have hS0 : 0 ≤ ∑ m ∈ range (2 ^ (9*k)), (1 : ℝ) / m :=
    Finset.sum_nonneg (fun m _ => by positivity)
  calc _ ≤ (∑ m ∈ range (2 ^ (9*k)), (1 : ℝ) / m) ^ 2 := h1
    _ ≤ (10 * k) ^ 2 := by gcongr
    _ = 100 * (k : ℝ)^2 := by ring

lemma pow_four_ge (k : ℕ) (hk : 40 ≤ k) : 480 * k^3 ≤ 4^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 40 * n^2 ≤ n^3 := by
      calc 40 * n^2 ≤ n * n^2 := Nat.mul_le_mul_right _ hn
        _ = n^3 := by ring
    have h3 : 40 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h2 : 480 * (n+1)^3 ≤ 4 * (480 * n^3) := by nlinarith [h1, h3, hn]
    calc 480 * (n+1)^3 ≤ 4 * (480 * n^3) := h2
      _ ≤ 4 * 4^n := Nat.mul_le_mul_left _ ih
      _ = 4^(n+1) := by ring

/-! Chebyshev growth (copied from the parent reduction oeis-a214016.R1.H1.R1.H1.R1) -/

lemma exp_growth (k : ℕ) (hk : 1 ≤ k) :
    100 * k^4 ≤ (2 : ℕ) ^ (20*k) := by
  have ha : k ^ 4 ≤ ((2 : ℕ)^k)^4 :=
    Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _
  have hb : 100 ≤ (2 : ℕ) ^ (16*k) :=
    (show 100 ≤ (2 : ℕ)^16 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  convert Nat.mul_le_mul hb ha using 1
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

lemma prime_count_growth (k : ℕ) (hk : 1 ≤ k) :
    ((2 ^ (20*k) : ℕ) : ℝ) ≤
      40 * (k : ℝ) * (((range (2 ^ (20*k))).filter Nat.Prime).card : ℝ) := by
  let X : ℕ := 2 ^ (20*k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (100 : ℝ) * (k : ℝ)^4 ≤ X := by exact_mod_cast exp_growth k hk
  have hk4 : (k : ℝ) ≤ (k : ℝ)^4 := by
    calc
      (k : ℝ) = (k : ℝ)^1 := by ring
      _ ≤ (k : ℝ)^4 := pow_le_pow_right₀ hkR (by decide)
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (X : ℝ) = 20 * (k : ℝ) * Real.log 2 := by
    dsimp [X]
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hlogAdd : Real.log ((X : ℝ) + 1) ≤ (20 * (k : ℝ) + 1) * Real.log 2 := by
    calc
      Real.log ((X : ℝ) + 1) ≤ Real.log (2 * X) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).2 (by linarith)
      _ = _ := by
        rw [Real.log_mul (by norm_num) (by positivity), hlog]
        ring
  have hhalf : ((X : ℝ) / 2) * Real.log 2 ≤
      (X : ℝ) * Real.log 2 - Real.log ((X : ℝ) + 1) := by
    have hh : 20 * (k : ℝ) + 1 ≤ (X : ℝ) / 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right hh hlog2.le]
  have hπ := (div_le_iff₀ (show 0 < Real.log (X : ℝ) by rw [hlog]; positivity)).1
    (Chebyshev.pi_ge X)
  have hmul := hhalf.trans hπ
  rw [hlog, ← mul_assoc] at hmul
  have hn := (mul_le_mul_iff_left₀ hlog2).mp hmul
  have hnot : ¬ X.Prime :=
    Nat.Prime.not_prime_pow (by omega : 2 ≤ 20*k)
  have hcount : X.primeCounting = ((range X).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      range_add_one, filter_insert, if_neg hnot]
  change (X : ℝ) ≤ 40 * (k : ℝ) * (((range X).filter Nat.Prime).card : ℝ)
  rw [hcount] at hn
  linarith

/-! Orthogonality for the class `2p ≡ 1 (mod d)` -/

lemma orth_bound (d : ℕ) (hd : Odd d) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    |((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ) / (d.totient : ℝ)| ≤
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        ‖∑ p ∈ P, χ p‖) / (d.totient : ℝ) + ((P.filter fun p => p ∣ d).card : ℝ) := by
  obtain ⟨m, hm⟩ := hd
  have hd0 : d ≠ 0 := by omega
  have : NeZero d := ⟨hd0⟩
  have hφ : (0 : ℝ) < d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
  -- `a` is the inverse of 2 modulo d
  obtain ⟨a, ha⟩ : ∃ a : ZMod d, a = ((m + 1 : ℕ) : ZMod d) := ⟨_, rfl⟩
  have h2a : (2 : ZMod d) * a = 1 := by
    have h0 : ((2*m+1 : ℕ) : ZMod d) = 0 := by rw [← hm]; exact ZMod.natCast_self d
    rw [ha]
    push_cast at h0 ⊢
    linear_combination h0
  have hau : IsUnit a := IsUnit.of_mul_eq_one (2 : ZMod d) (by rw [mul_comm]; exact h2a)
  have hai : IsUnit a⁻¹ :=
    IsUnit.of_mul_eq_one a (by rw [mul_comm]; exact ZMod.mul_inv_of_unit a hau)
  have hkey : ∀ p ∈ P, (d ∣ 2*p-1 ↔ a = (p : ZMod d)) := by
    intro p hp
    have hp1 : 1 ≤ 2*p := by have := (hP p hp).two_le; omega
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp1]
    push_cast
    constructor
    · intro h
      have h' : (2 : ZMod d) * p = 1 := by linear_combination h
      calc a = a * ((2 : ZMod d) * p) := by rw [h', mul_one]
        _ = ((2 : ZMod d) * a) * p := by ring
        _ = p := by rw [h2a, one_mul]
    · intro h
      rw [← h]
      linear_combination h2a
  -- counting through the orthogonality relation
  have hcount : (d.totient : ℂ) * ((P.filter fun p => d ∣ 2*p-1).card : ℂ) =
      ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * ∑ p ∈ P, χ p := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau (p : ZMod d)]
    by_cases h : d ∣ 2*p-1
    · rw [if_pos h, if_pos ((hkey p hp).mp h)]
      ring
    · rw [if_neg h, if_neg (fun h' => h ((hkey p hp).mpr h'))]
      ring
  -- split off the principal character
  have hsplit : ∑ χ : DirichletCharacter ℂ d, χ a⁻¹ * ∑ p ∈ P, χ p =
      ∑ p ∈ P, (1 : DirichletCharacter ℂ d) p +
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        χ a⁻¹ * ∑ p ∈ P, χ p := by
    have h1 : (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => χ.conductor = 1) =
        {1} := by
      ext χ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact DirichletCharacter.eq_one_iff_conductor_eq_one.symm
    rw [← Finset.sum_filter_add_sum_filter_not univ
      (fun χ : DirichletCharacter ℂ d => χ.conductor = 1), h1, Finset.sum_singleton,
      MulChar.one_apply hai, one_mul]
  have hone : ‖∑ p ∈ P, (1 : DirichletCharacter ℂ d) p - (P.card : ℂ)‖ ≤
      ((P.filter fun p => p ∣ d).card : ℝ) := by
    have h1 : ∑ p ∈ P, (1 : DirichletCharacter ℂ d) p - (P.card : ℂ) =
        ∑ p ∈ P.filter (fun p => p ∣ d), ((1 : DirichletCharacter ℂ d) p - 1) := by
      rw [Finset.sum_filter, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs with h
      · simp
      · rw [MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd (hP p hp)).mpr h)]
        simp
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hp' := mem_filter.mp hp
    rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ d)
      ((ZMod.isUnit_prime_iff_not_dvd (hP p hp'.1)).not.mpr (not_not.mpr hp'.2))]
    simp
  have hmain : (d.totient : ℂ) * ((P.filter fun p => d ∣ 2*p-1).card : ℂ) - (P.card : ℂ) =
      (∑ p ∈ P, (1 : DirichletCharacter ℂ d) p - (P.card : ℂ)) +
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        χ a⁻¹ * ∑ p ∈ P, χ p := by
    rw [hcount, hsplit]
    ring
  have hnorm : ‖(d.totient : ℂ) * ((P.filter fun p => d ∣ 2*p-1).card : ℂ) - (P.card : ℂ)‖ ≤
      ((P.filter fun p => p ∣ d).card : ℝ) +
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        ‖∑ p ∈ P, χ p‖ := by
    rw [hmain]
    refine (norm_add_le _ _).trans (add_le_add hone ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have hreal : |(d.totient : ℝ) * ((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ)| ≤
      ((P.filter fun p => p ∣ d).card : ℝ) +
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        ‖∑ p ∈ P, χ p‖ := by
    have hc : ((((d.totient : ℝ) * ((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ) : ℝ))
        : ℂ) = (d.totient : ℂ) * ((P.filter fun p => d ∣ 2*p-1).card : ℂ) - (P.card : ℂ) := by
      push_cast <;> ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc]
    exact hnorm
  have hφ1 : (1 : ℝ) ≤ d.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hc0 : (0 : ℝ) ≤ ((P.filter fun p => p ∣ d).card : ℝ) := by positivity
  have heq : ((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ) / (d.totient : ℝ) =
      ((d.totient : ℝ) * ((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ)) /
        (d.totient : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ _ hφ.ne']
  rw [heq, abs_div, abs_of_pos hφ, div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
  have hcφ := mul_le_mul_of_nonneg_left hφ1 hc0
  linarith

/-! Reduction to primitive characters -/

lemma level_sum_le (d q : ℕ) [NeZero d] (hqd : q ∣ d) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (ψ : DirichletCharacter ℂ q) :
    ‖∑ p ∈ P, (DirichletCharacter.changeLevel hqd ψ) p‖ ≤
      ‖∑ p ∈ P, ψ p‖ + 2 * ((P.filter fun p => p ∣ d).card : ℝ) := by
  have hsplit : ∑ p ∈ P, (DirichletCharacter.changeLevel hqd ψ) p =
      ∑ p ∈ P, ψ p + ∑ p ∈ P.filter (fun p => p ∣ d),
        ((DirichletCharacter.changeLevel hqd ψ) p - ψ p) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs with h
    · ring
    · have hcop : IsCoprime (p : ℤ) (d : ℤ) := by
        rw [Nat.isCoprime_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd (hP p hp)).mpr h
      have h' := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hqd hcop
      simp only [Int.cast_natCast] at h'
      rw [h']
      ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ P.filter (fun p => p ∣ d), ‖(DirichletCharacter.changeLevel hqd ψ) p - ψ p‖
      ≤ ∑ p ∈ P.filter (fun p => p ∣ d), (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        calc _ ≤ ‖(DirichletCharacter.changeLevel hqd ψ) p‖ + ‖ψ p‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (DirichletCharacter.norm_le_one _ _)
              (DirichletCharacter.norm_le_one _ _)
          _ = 2 := by norm_num
    _ = 2 * ((P.filter fun p => p ∣ d).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma card_prim_le (q : ℕ) [NeZero q] :
    (((univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q)).card : ℝ)
      ≤ q.totient := by
  have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Nat.card_eq_fintype_card] at h
  have h2 : ((univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q)).card
      ≤ q.totient := by
    rw [← h, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  exact_mod_cast h2

lemma conductor_decomp (d : ℕ) [NeZero d] (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        ‖∑ p ∈ P, χ p‖ ≤
      ∑ q ∈ d.divisors.erase 1,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖
      + (d.totient : ℝ) * (2 * ((P.filter fun p => p ∣ d).card : ℝ)) := by
  have hc0 : (0 : ℝ) ≤ 2 * ((P.filter fun p => p ∣ d).card : ℝ) := by positivity
  have hmaps : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter
      (fun χ => ¬ χ.conductor = 1), χ.conductor ∈ d.divisors.erase 1 := by
    intro χ hχ
    rw [mem_filter] at hχ
    rw [mem_erase, Nat.mem_divisors]
    exact ⟨hχ.2, χ.conductor_dvd_level, NeZero.ne d⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ q ∈ d.divisors.erase 1,
      ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1)).filter
          (fun χ => χ.conductor = q), ‖∑ p ∈ P, χ p‖ ≤
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖ +
        ((((univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1)).filter
          (fun χ => χ.conductor = q)).card : ℝ) * (2 * ((P.filter fun p => p ∣ d).card : ℝ)) := by
    intro q hq
    have hqd : q ∣ d := Nat.dvd_of_mem_divisors (mem_of_mem_erase hq)
    have hq1 : q ≠ 1 := ne_of_mem_erase hq
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact NeZero.ne d (Nat.eq_zero_of_zero_dvd hqd)
    have : NeZero q := ⟨hq0⟩
    have hi : ∀ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
        DirichletCharacter.changeLevel hqd ψ ∈
          ((univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1)).filter
            (fun χ => χ.conductor = q) := by
      intro ψ hψ
      rw [mem_filter] at hψ
      rw [mem_filter, mem_filter, DirichletCharacter.conductor_changeLevel, hψ.2]
      exact ⟨⟨mem_univ _, hq1⟩, rfl⟩
    have hinj : ∀ ψ₁ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun ψ => ψ.conductor = q), ∀ ψ₂ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
        (fun ψ => ψ.conductor = q),
        DirichletCharacter.changeLevel hqd ψ₁ = DirichletCharacter.changeLevel hqd ψ₂ →
          ψ₁ = ψ₂ :=
      fun ψ₁ _ ψ₂ _ h => DirichletCharacter.changeLevel_injective hqd h
    have hsurj : ∀ χ ∈ ((univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χ => ¬ χ.conductor = 1)).filter (fun χ => χ.conductor = q),
        ∃ ψ, ∃ (_ : ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
          (fun ψ => ψ.conductor = q)), DirichletCharacter.changeLevel hqd ψ = χ := by
      intro χ hχ
      rw [mem_filter] at hχ
      have hft : χ.FactorsThrough q := by
        rw [← hχ.2]
        exact χ.factorsThrough_conductor
      refine ⟨hft.χ₀, ?_, hft.eq_changeLevel.symm⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h1 := DirichletCharacter.conductor_changeLevel hft.χ₀ hft.dvd
      rw [← hft.eq_changeLevel] at h1
      rw [← h1, hχ.2]
    have hbij : ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
          (fun ψ => ψ.conductor = q), ‖∑ p ∈ P, (DirichletCharacter.changeLevel hqd ψ) p‖ =
        ∑ χ ∈ ((univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1)).filter
          (fun χ => χ.conductor = q), ‖∑ p ∈ P, χ p‖ :=
      Finset.sum_bij (fun ψ _ => DirichletCharacter.changeLevel hqd ψ) hi hinj hsurj
        (fun ψ _ => rfl)
    have hcard : ((univ : Finset (DirichletCharacter ℂ q)).filter
          (fun ψ => ψ.conductor = q)).card =
        (((univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1)).filter
          (fun χ => χ.conductor = q)).card :=
      Finset.card_bij (fun ψ _ => DirichletCharacter.changeLevel hqd ψ) hi hinj hsurj
    rw [← hbij, ← hcard]
    calc ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, (DirichletCharacter.changeLevel hqd ψ) p‖
        ≤ ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          (‖∑ p ∈ P, ψ p‖ + 2 * ((P.filter fun p => p ∣ d).card : ℝ)) :=
          Finset.sum_le_sum fun ψ _ => level_sum_le d q hqd P hP ψ
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hcardsum : (∑ q ∈ d.divisors.erase 1,
      ((((univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1)).filter
        (fun χ => χ.conductor = q)).card : ℝ)) ≤ d.totient := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    have h2 : ((univ : Finset (DirichletCharacter ℂ d)).filter
        (fun χ => ¬ χ.conductor = 1)).card ≤ d.totient := by
      have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      rw [Nat.card_eq_fintype_card] at h
      rw [← h, ← Finset.card_univ]
      exact Finset.card_filter_le _ _
    rw [h1] at h2
    exact_mod_cast h2
  have := mul_le_mul_of_nonneg_right hcardsum hc0
  linarith

/-! Exchanging the sums over moduli and conductors -/

lemma swap_bound (D : ℕ) (P : Finset ℕ) :
    ∑ d ∈ (range D).filter Odd,
      (∑ q ∈ d.divisors.erase 1,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ) ≤
    ∑ q ∈ (range D).filter (fun q => 2 ≤ q),
      (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖) *
        ((∑ m ∈ range D, (1 : ℝ) / m.totient) / (q.totient : ℝ)) := by
  have hswap : ∑ d ∈ (range D).filter Odd,
      (∑ q ∈ d.divisors.erase 1,
        ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ) =
      ∑ q ∈ (range D).filter (fun q => 2 ≤ q), ∑ d ∈ ((range D).filter Odd).filter (fun d => q ∣ d),
        (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ) := by
    simp_rw [Finset.sum_div]
    apply Finset.sum_comm'
    intro d q
    simp only [mem_filter, mem_range, mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdD, hodd⟩, hq1, hqd, hd0⟩
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hd0 (Nat.eq_zero_of_zero_dvd hqd)
      exact ⟨⟨⟨hdD, hodd⟩, hqd⟩,
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hqd) hdD, by omega⟩
    · rintro ⟨⟨⟨hdD, hodd⟩, hqd⟩, _, hq2⟩
      have hd0 : d ≠ 0 := by
        obtain ⟨m, hm⟩ := hodd
        omega
      exact ⟨⟨hdD, hodd⟩, by omega, hqd, hd0⟩
  rw [hswap]
  apply Finset.sum_le_sum
  intro q hq
  rw [mem_filter] at hq
  have hq0 : 0 < q := by omega
  obtain ⟨G, hGeq⟩ : ∃ G : ℝ, G = ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter
      (fun ψ => ψ.conductor = q), ‖∑ p ∈ P, ψ p‖ := ⟨_, rfl⟩
  rw [← hGeq]
  have hG : 0 ≤ G := by
    rw [hGeq]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc ∑ d ∈ ((range D).filter Odd).filter (fun d => q ∣ d), G / (d.totient : ℝ)
      = G * ∑ d ∈ ((range D).filter Odd).filter (fun d => q ∣ d), (1 : ℝ) / d.totient := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [mul_one_div]
    _ ≤ G * ∑ d ∈ (range D).filter (fun d => q ∣ d), (1 : ℝ) / d.totient := by
        refine mul_le_mul_of_nonneg_left ?_ hG
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro d hd
          simp only [mem_filter] at hd ⊢
          exact ⟨hd.1.1, hd.2⟩
        · intro d _ _
          positivity
    _ ≤ G * ∑ m ∈ range D, (1 : ℝ) / (q * m).totient := by
        refine mul_le_mul_of_nonneg_left ?_ hG
        exact sum_multiples_le D q hq0 (fun n => (1 : ℝ) / n.totient) (fun n => by positivity)
    _ ≤ G * ((∑ m ∈ range D, (1 : ℝ) / m.totient) / (q.totient : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hG
        rw [Finset.sum_div]
        apply Finset.sum_le_sum
        intro m _
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        have h1 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
        have h2 : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
        have h3 : ((q.totient * m.totient : ℕ) : ℝ) ≤ ((q * m).totient : ℝ) := by
          exact_mod_cast Nat.totient_super_multiplicative q m
        have h4 : (0 : ℝ) < (q * m).totient := by
          exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos hq0 hm)
        push_cast at h3
        rw [div_div, one_div_le_one_div h4 (mul_pos h2 h1)]
        linarith [mul_comm (m.totient : ℝ) (q.totient : ℝ)]

/-! Assembly -/

theorem main : H1 → H2 → OMA.R_oeis_a214016_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨K1, hSW⟩ ⟨K2, hLS⟩
  refine ⟨max 40 (max K1 K2), fun k hk => ?_⟩
  have hk40 : 40 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : K1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk2 : K2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  dsimp only
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = (range (2 ^ (20*k))).filter Nat.Prime := ⟨_, rfl⟩
  have hgrowth := prime_count_growth k (by omega)
  rw [← hP] at hgrowth ⊢
  have hSWk : ∀ q : ℕ, 2 ≤ q → q ≤ k ^ 16 → ∀ χ : DirichletCharacter ℂ q, χ.conductor = q →
      (k : ℝ) ^ 24 * ‖∑ p ∈ P, χ p‖ ≤ 2 ^ (20*k) := by
    rw [hP]
    exact hSW k hk1
  have hLSk : (k : ℝ) ^ 8 * ∑ q ∈ (range (2 ^ (9*k))).filter (fun q => k ^ 16 < q),
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
        ‖∑ p ∈ P, χ p‖) / (q.totient : ℝ) ≤ 2 ^ (20*k) := by
    rw [hP]
    exact hLS k hk2
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    rw [hP] at hp
    exact (mem_filter.mp hp).2
  have hkR : (40 : ℝ) ≤ k := by exact_mod_cast hk40
  have hkpos : (0 : ℝ) < k := by linarith
  -- per-modulus bound
  have hd_bound : ∀ d ∈ (range (2 ^ (9*k))).filter Odd,
      |((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ) / (d.totient : ℝ)| ≤
        (∑ q ∈ d.divisors.erase 1,
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
            ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ)
        + 3 * ((P.filter fun p => p ∣ d).card : ℝ) := by
    intro d hd
    have hodd : Odd d := (mem_filter.mp hd).2
    have hd0 : d ≠ 0 := by
      obtain ⟨m, hm⟩ := hodd
      omega
    have : NeZero d := ⟨hd0⟩
    have hφ : (0 : ℝ) < d.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
    have h1 := orth_bound d hodd P hPprime
    have h2 := conductor_decomp d P hPprime
    have h3 : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => ¬ χ.conductor = 1),
        ‖∑ p ∈ P, χ p‖) / (d.totient : ℝ) ≤
        (∑ q ∈ d.divisors.erase 1,
          ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
            ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ) + 2 * ((P.filter fun p => p ∣ d).card : ℝ) := by
      rw [div_le_iff₀ hφ, add_mul, div_mul_cancel₀ _ hφ.ne']
      linarith
    linarith
  -- the prime-divisor counts
  have hcd : ∀ d ∈ (range (2 ^ (9*k))).filter Odd,
      3 * ((P.filter fun p => p ∣ d).card : ℝ) ≤ 3 * ((2 ^ (9*k) : ℕ) : ℝ) := by
    intro d hd
    rw [mem_filter, mem_range] at hd
    have hd0 : d ≠ 0 := by
      obtain ⟨m, hm⟩ := hd.2
      omega
    have hsub : P.filter (fun p => p ∣ d) ⊆ range (d + 1) := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_range]
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hp.2
      omega
    have hc : (P.filter fun p => p ∣ d).card ≤ 2 ^ (9*k) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    have hc' : ((P.filter fun p => p ∣ d).card : ℝ) ≤ ((2 ^ (9*k) : ℕ) : ℝ) := by
      exact_mod_cast hc
    linarith
  have hmod_card : (((range (2 ^ (9*k))).filter Odd).card : ℝ) ≤ ((2 ^ (9*k) : ℕ) : ℝ) := by
    have := Finset.card_filter_le (range (2 ^ (9*k))) Odd
    rw [Finset.card_range] at this
    exact_mod_cast this
  -- L
  have hLb := sum_inv_totient_bound k (by omega)
  have hL0 : (0 : ℝ) ≤ ∑ m ∈ range (2 ^ (9*k)), (1 : ℝ) / m.totient :=
    Finset.sum_nonneg (fun m _ => by positivity)
  obtain ⟨L, hLeq⟩ : ∃ L : ℝ, L = ∑ m ∈ range (2 ^ (9*k)), (1 : ℝ) / m.totient := ⟨_, rfl⟩
  rw [← hLeq] at hLb hL0
  have hswap := swap_bound (2 ^ (9*k)) P
  rw [← hLeq] at hswap
  -- totals
  obtain ⟨E, hEeq⟩ : ∃ E : ℝ, E = ∑ d ∈ (range (2 ^ (9*k))).filter Odd,
      |((P.filter fun p => d ∣ 2*p-1).card : ℝ) - (P.card : ℝ) / (d.totient : ℝ)| := ⟨_, rfl⟩
  rw [← hEeq]
  obtain ⟨Ts, hTs⟩ : ∃ Ts : ℝ, Ts = ∑ q ∈ ((range (2 ^ (9*k))).filter (fun q => 2 ≤ q)).filter
      (fun q => q ≤ k ^ 16),
      (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖) * (L / (q.totient : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Tl, hTl⟩ : ∃ Tl : ℝ, Tl = ∑ q ∈ ((range (2 ^ (9*k))).filter (fun q => 2 ≤ q)).filter
      (fun q => ¬ q ≤ k ^ 16),
      (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
          ‖∑ p ∈ P, ψ p‖) * (L / (q.totient : ℝ)) := ⟨_, rfl⟩
  have hE : E ≤ Ts + Tl + 3 * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2 := by
    rw [hEeq, hTs, hTl, Finset.sum_filter_add_sum_filter_not]
    calc _ ≤ ∑ d ∈ (range (2 ^ (9*k))).filter Odd,
          ((∑ q ∈ d.divisors.erase 1,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
              ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ)
          + 3 * ((P.filter fun p => p ∣ d).card : ℝ)) := Finset.sum_le_sum hd_bound
      _ = (∑ d ∈ (range (2 ^ (9*k))).filter Odd,
          (∑ q ∈ d.divisors.erase 1,
            ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
              ‖∑ p ∈ P, ψ p‖) / (d.totient : ℝ))
          + ∑ d ∈ (range (2 ^ (9*k))).filter Odd, 3 * ((P.filter fun p => p ∣ d).card : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ _ := by
          have h1 : ∑ d ∈ (range (2 ^ (9*k))).filter Odd, 3 * ((P.filter fun p => p ∣ d).card : ℝ)
              ≤ ∑ d ∈ (range (2 ^ (9*k))).filter Odd, 3 * ((2 ^ (9*k) : ℕ) : ℝ) :=
            Finset.sum_le_sum hcd
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have h2 : (((range (2 ^ (9*k))).filter Odd).card : ℝ) * (3 * ((2 ^ (9*k) : ℕ) : ℝ)) ≤
              ((2 ^ (9*k) : ℕ) : ℝ) * (3 * ((2 ^ (9*k) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hmod_card (by positivity)
          linarith [hswap, h1, h2]
  -- small conductors: Siegel–Walfisz
  have hsmall : Ts * (k : ℝ) ^ 24 ≤ ((k ^ 16 + 1 : ℕ) : ℝ) * (L * 2 ^ (20*k)) := by
    rw [hTs, Finset.sum_mul]
    calc ∑ q ∈ ((range (2 ^ (9*k))).filter (fun q => 2 ≤ q)).filter (fun q => q ≤ k ^ 16),
          (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
            ‖∑ p ∈ P, ψ p‖) * (L / (q.totient : ℝ)) * (k : ℝ) ^ 24
        ≤ ∑ q ∈ ((range (2 ^ (9*k))).filter (fun q => 2 ≤ q)).filter (fun q => q ≤ k ^ 16),
          L * 2 ^ (20*k) := by
          apply Finset.sum_le_sum
          intro q hq
          simp only [mem_filter, mem_range] at hq
          have : NeZero q := ⟨by omega⟩
          have hφq : (0 : ℝ) < q.totient := by
            exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
          have hGq : (k : ℝ) ^ 24 *
              (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
                ‖∑ p ∈ P, ψ p‖) ≤ (q.totient : ℝ) * 2 ^ (20*k) := by
            rw [Finset.mul_sum]
            calc ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
                  (k : ℝ) ^ 24 * ‖∑ p ∈ P, ψ p‖
                ≤ ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
                  (2 : ℝ) ^ (20*k) :=
                  Finset.sum_le_sum (fun ψ hψ => hSWk q hq.1.2 hq.2 ψ (mem_filter.mp hψ).2)
              _ = (((univ : Finset (DirichletCharacter ℂ q)).filter
                    (fun ψ => ψ.conductor = q)).card : ℝ) * 2 ^ (20*k) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (q.totient : ℝ) * 2 ^ (20*k) :=
                  mul_le_mul_of_nonneg_right (card_prim_le q) (by positivity)
          calc (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
                ‖∑ p ∈ P, ψ p‖) * (L / (q.totient : ℝ)) * (k : ℝ) ^ 24
              = L * (((k : ℝ) ^ 24 *
                (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
                  ‖∑ p ∈ P, ψ p‖)) / (q.totient : ℝ)) := by ring
            _ ≤ L * (((q.totient : ℝ) * 2 ^ (20*k)) / (q.totient : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hGq hφq.le) hL0
            _ = L * 2 ^ (20*k) := by rw [mul_div_cancel_left₀ _ hφq.ne']
      _ = ((((range (2 ^ (9*k))).filter (fun q => 2 ≤ q)).filter (fun q => q ≤ k ^ 16)).card : ℝ)
            * (L * 2 ^ (20*k)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k ^ 16 + 1 : ℕ) : ℝ) * (L * 2 ^ (20*k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hL0 (by positivity))
          have hsub : ((range (2 ^ (9*k))).filter (fun q => 2 ≤ q)).filter (fun q => q ≤ k ^ 16)
              ⊆ range (k ^ 16 + 1) := by
            intro q hq
            simp only [mem_filter, mem_range] at hq ⊢
            omega
          have := Finset.card_le_card hsub
          rw [Finset.card_range] at this
          exact_mod_cast this
  -- large conductors: the large-sieve mean value
  have hlarge : Tl * (k : ℝ) ^ 8 ≤ L * 2 ^ (20*k) := by
    have h1 : Tl ≤ L * ∑ q ∈ (range (2 ^ (9*k))).filter (fun q => k ^ 16 < q),
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          ‖∑ p ∈ P, χ p‖) / (q.totient : ℝ) := by
      rw [hTl, Finset.mul_sum]
      calc _ ≤ ∑ q ∈ (range (2 ^ (9*k))).filter (fun q => k ^ 16 < q),
            (∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun ψ => ψ.conductor = q),
              ‖∑ p ∈ P, ψ p‖) * (L / (q.totient : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro q hq
              simp only [mem_filter] at hq ⊢
              exact ⟨hq.1.1, by omega⟩
            · intro q _ _
              exact mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
                (div_nonneg hL0 (by positivity))
        _ = _ := by
            apply Finset.sum_congr rfl
            intro q _
            ring
    have h0 : (0 : ℝ) ≤ (k : ℝ) ^ 8 := by positivity
    calc Tl * (k : ℝ) ^ 8 ≤ (L * ∑ q ∈ (range (2 ^ (9*k))).filter (fun q => k ^ 16 < q),
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          ‖∑ p ∈ P, χ p‖) / (q.totient : ℝ)) * (k : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h1 h0
      _ = L * ((k : ℝ) ^ 8 * ∑ q ∈ (range (2 ^ (9*k))).filter (fun q => k ^ 16 < q),
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.conductor = q),
          ‖∑ p ∈ P, χ p‖) / (q.totient : ℝ)) := by ring
      _ ≤ L * 2 ^ (20*k) := mul_le_mul_of_nonneg_left hLSk hL0
  -- final arithmetic
  have hTs0 : 0 ≤ Ts := by
    rw [hTs]
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (div_nonneg hL0 (by positivity)))
  have hTl0 : 0 ≤ Tl := by
    rw [hTl]
    exact Finset.sum_nonneg (fun q _ => mul_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
      (div_nonneg hL0 (by positivity)))
  have hX : ((2 ^ (20*k) : ℕ) : ℝ) = (2 : ℝ) ^ (20*k) := by norm_num
  rw [hX] at hgrowth
  have hDX : (4 : ℝ) ^ k * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (20*k) := by
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have h4k : (480 : ℝ) * (k : ℝ) ^ 3 ≤ (4 : ℝ) ^ k := by
    exact_mod_cast pow_four_ge k hk40
  have hk16 : ((k ^ 16 + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 16 := by
    push_cast
    have : (1 : ℝ) ≤ (k : ℝ) ^ 16 := one_le_pow₀ (by linarith)
    linarith
  -- Ts * k^6 ≤ 200 X and Tl * k^6 ≤ 100 X
  set X : ℝ := (2 : ℝ) ^ (20*k) with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hTs6 : Ts * (k : ℝ) ^ 6 ≤ 200 * X := by
    have h1 : Ts * (k : ℝ) ^ 24 ≤ (2 * (k : ℝ) ^ 16) * (100 * (k : ℝ) ^ 2 * X) := by
      calc Ts * (k : ℝ) ^ 24 ≤ ((k ^ 16 + 1 : ℕ) : ℝ) * (L * X) := hsmall
        _ ≤ (2 * (k : ℝ) ^ 16) * (L * X) := mul_le_mul_of_nonneg_right hk16 (mul_nonneg hL0 hX0)
        _ ≤ (2 * (k : ℝ) ^ 16) * (100 * (k : ℝ) ^ 2 * X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLb hX0) (by positivity)
    have h2 : (Ts * (k : ℝ) ^ 6) * (k : ℝ) ^ 18 ≤ (200 * X) * (k : ℝ) ^ 18 := by
      calc (Ts * (k : ℝ) ^ 6) * (k : ℝ) ^ 18 = Ts * (k : ℝ) ^ 24 := by ring
        _ ≤ (2 * (k : ℝ) ^ 16) * (100 * (k : ℝ) ^ 2 * X) := h1
        _ = (200 * X) * (k : ℝ) ^ 18 := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hTl6 : Tl * (k : ℝ) ^ 6 ≤ 100 * X := by
    have h1 : Tl * (k : ℝ) ^ 8 ≤ 100 * (k : ℝ) ^ 2 * X := by
      calc Tl * (k : ℝ) ^ 8 ≤ L * X := hlarge
        _ ≤ 100 * (k : ℝ) ^ 2 * X := mul_le_mul_of_nonneg_right hLb hX0
    have h2 : (Tl * (k : ℝ) ^ 6) * (k : ℝ) ^ 2 ≤ (100 * X) * (k : ℝ) ^ 2 := by
      calc (Tl * (k : ℝ) ^ 6) * (k : ℝ) ^ 2 = Tl * (k : ℝ) ^ 8 := by ring
        _ ≤ 100 * (k : ℝ) ^ 2 * X := h1
        _ = (100 * X) * (k : ℝ) ^ 2 := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- the two halves of the final bound
  have hk3 : (48000 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have : (40 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := by gcongr
    norm_num at this
    linarith
  have hA : 2 * (k : ℝ) ^ 2 * (Ts + Tl) ≤ (P.card : ℝ) / 2 := by
    have h1 : (Ts + Tl) * (k : ℝ) ^ 6 ≤ 12000 * (k : ℝ) * (P.card : ℝ) := by
      linarith [hTs6, hTl6, hgrowth]
    have h2 : (2 * (k : ℝ) ^ 2 * (Ts + Tl)) * (k : ℝ) ^ 4 ≤ ((P.card : ℝ) / 2) * (k : ℝ) ^ 4 := by
      have hc : (0 : ℝ) ≤ (P.card : ℝ) := by positivity
      calc (2 * (k : ℝ) ^ 2 * (Ts + Tl)) * (k : ℝ) ^ 4 = 2 * ((Ts + Tl) * (k : ℝ) ^ 6) := by ring
        _ ≤ 2 * (12000 * (k : ℝ) * (P.card : ℝ)) := by linarith
        _ = 24000 * (P.card : ℝ) * (k : ℝ) := by ring
        _ ≤ ((P.card : ℝ) / 2) * (k : ℝ) ^ 3 * (k : ℝ) := by
            have h48 := mul_le_mul_of_nonneg_left hk3 hc
            have : 24000 * (P.card : ℝ) ≤ ((P.card : ℝ) / 2) * (k : ℝ) ^ 3 := by linarith
            exact mul_le_mul_of_nonneg_right this hkpos.le
        _ = ((P.card : ℝ) / 2) * (k : ℝ) ^ 4 := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hB : 2 * (k : ℝ) ^ 2 * (3 * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2) ≤ (P.card : ℝ) / 2 := by
    have hD0 : (0 : ℝ) ≤ ((2 ^ (9*k) : ℕ) : ℝ) ^ 2 := by positivity
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have h1 : (2 * (k : ℝ) ^ 2 * (3 * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2)) * (4 : ℝ) ^ k ≤
        ((P.card : ℝ) / 2) * (4 : ℝ) ^ k := by
      have hc : (0 : ℝ) ≤ (P.card : ℝ) := by positivity
      calc (2 * (k : ℝ) ^ 2 * (3 * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2)) * (4 : ℝ) ^ k
          = 6 * (k : ℝ) ^ 2 * ((4 : ℝ) ^ k * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2) := by ring
        _ = 6 * (k : ℝ) ^ 2 * X := by rw [hDX]
        _ ≤ 6 * (k : ℝ) ^ 2 * (40 * (k : ℝ) * (P.card : ℝ)) := by gcongr
        _ = 240 * (k : ℝ) ^ 3 * (P.card : ℝ) := by ring
        _ ≤ ((P.card : ℝ) / 2) * (4 : ℝ) ^ k := by
            have h48 := mul_le_mul_of_nonneg_left h4k hc
            linarith
    exact le_of_mul_le_mul_right h1 h4pos
  have hE0 : 0 ≤ E := by
    rw [hEeq]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc 2 * (k : ℝ) ^ 2 * E ≤ 2 * (k : ℝ) ^ 2 * (Ts + Tl + 3 * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2) := by
        gcongr
    _ = 2 * (k : ℝ) ^ 2 * (Ts + Tl) + 2 * (k : ℝ) ^ 2 * (3 * ((2 ^ (9*k) : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ (P.card : ℝ) / 2 + (P.card : ℝ) / 2 := add_le_add hA hB
    _ = (P.card : ℝ) := by ring

end OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H2_R1
