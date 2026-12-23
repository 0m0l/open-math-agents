import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2
import Mathlib

/-! The interval contains no squares and at most one power for each higher exponent.
The reciprocal-square weights are bounded by a telescoping sum starting at exponent three. -/

open Finset ArithmeticFunction

namespace OppermannPrimePowers

theorem powers_separated {x p q k : ℕ} (hk : 2 ≤ k) (hpq : p < q)
    (hp : x ^ 2 < p ^ k) (hq : q ^ k < x * (x + 1)) : False := by
  have hp0 : 0 < p := by
    by_contra! h
    have hpz : p = 0 := by omega
    simp [hpz, show k ≠ 0 by omega] at hp
  have hpow : p ^ k ≤ (p ^ (k - 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp0 (by omega)
  have hx : x < p ^ (k - 1) := by
    by_contra! h
    exact (not_lt_of_ge (hpow.trans (Nat.pow_le_pow_left h 2))) hp
  have hgap : p ^ k + p ^ (k - 1) ≤ q ^ k := by
    have hmul := Nat.mul_le_mul (Nat.pow_le_pow_left hpq.le (k - 1))
      (show p + 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one, ← pow_succ, ← pow_succ,
      Nat.sub_add_cancel (show 1 ≤ k by omega)] at hmul
    exact hmul
  rw [show x * (x + 1) = x ^ 2 + x by ring] at hq
  omega

theorem interval_excludes_squares {x p : ℕ} (hl : x ^ 2 < p ^ 2)
    (hu : p ^ 2 < x * (x + 1)) : False := by
  have hx : x + 1 ≤ p := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left (show p ≤ x by omega) 2)) hl
  have hs : x * (x + 1) ≤ (x + 1) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_succ x)
  exact (not_lt_of_ge (hs.trans (Nat.pow_le_pow_left hx 2))) hu

theorem sum_prime_power_weights (x : ℕ) (hx : 1000 < x) :
    (∑ n ∈ Ioo (x ^ 2) (x * (x + 1)) with ¬ n.Prime, (vonMangoldt n) ^ 2) ≤
      (Real.log (↑(x * (x + 1)) : ℝ)) ^ 2 / 2 := by
  classical
  let upper := x * (x + 1)
  let candidates := (Ioo (x ^ 2) upper).filter fun n => ¬ n.Prime
  let powers := candidates.filter IsPrimePow
  let exponent (n : ℕ) := n.factorization n.minFac
  let index (n : ℕ) := exponent n - 3
  let scale := (Real.log (upper : ℝ)) ^ 2
  let weight (j : ℕ) := scale / ((j : ℝ) + 2) - scale / ((j : ℝ) + 3)
  have info {n : ℕ} (hn : n ∈ powers) :
      x ^ 2 < n ∧ n < upper ∧ n.minFac.Prime ∧ 3 ≤ exponent n ∧
        n.minFac ^ exponent n = n := by
    rcases mem_filter.mp hn with ⟨hn, hpow⟩
    rcases mem_filter.mp hn with ⟨hn, hnotprime⟩
    rcases mem_Ioo.mp hn with ⟨hl, hu⟩
    have hx2 : 0 < x ^ 2 := pow_pos (by omega) _
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hrep : n.minFac ^ exponent n = n := hpow.minFac_pow_factorization_eq
    have h0 : exponent n ≠ 0 := by
      intro hz
      simp [hz] at hrep
      omega
    have h1 : exponent n ≠ 1 := by
      intro hz
      simp [hz] at hrep
      exact hnotprime (hrep ▸ hp)
    have h2 : exponent n ≠ 2 := by
      intro hz
      rw [hz] at hrep
      exact interval_excludes_squares (x := x) (p := n.minFac) (by rw [hrep]; exact hl)
        (by rw [hrep]; exact hu)
    exact ⟨hl, hu, hp, by omega, hrep⟩
  have unique {a b : ℕ} (ha : a ∈ powers) (hb : b ∈ powers)
      (he : index a = index b) : a = b := by
    obtain ⟨al, au, _, ak, ar⟩ := info ha
    obtain ⟨bl, bu, _, bk, br⟩ := info hb
    have ek : exponent a = exponent b := by
      dsimp [index] at he
      omega
    rw [← ar] at al au
    rw [← br, ← ek] at bl bu
    rcases lt_trichotomy a.minFac b.minFac with hab | hab | hab
    · exact (powers_separated (by omega) hab al bu).elim
    · rw [← ar, ← br, ← ek, hab]
    · exact (powers_separated (by omega) hab bl au).elim
  have scale_nonneg : 0 ≤ scale := sq_nonneg _
  have weight_nonneg (j : ℕ) : 0 ≤ weight j := by
    exact sub_nonneg.mpr (div_le_div_of_nonneg_left scale_nonneg (by positivity) (by linarith))
  have bound {n : ℕ} (hn : n ∈ powers) : (vonMangoldt n) ^ 2 ≤ weight (index n) := by
    obtain ⟨hl, hu, hp, hk, hrep⟩ := info hn
    have hkpos : 0 < (exponent n : ℝ) := by exact_mod_cast (show 0 < exponent n by omega)
    have hksub : 0 < (exponent n : ℝ) - 1 := by
      exact sub_pos.mpr (by exact_mod_cast (show 1 < exponent n by omega))
    have hlog : (exponent n : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (upper : ℝ) := calc
      _ = Real.log (n : ℝ) := by rw [← Real.log_pow, ← Nat.cast_pow, hrep]
      _ ≤ _ := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hu.le)
    have hlog0 : 0 ≤ Real.log (n.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hsq := pow_le_pow_left₀ (mul_nonneg hkpos.le hlog0) hlog 2
    rw [mul_pow] at hsq
    have hdiv : Real.log (n.minFac : ℝ) ^ 2 ≤ scale / (exponent n : ℝ) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hkpos)).2 (by simpa [scale, mul_comm] using hsq)
    have hMangoldt : vonMangoldt n = Real.log (n.minFac : ℝ) := calc
      _ = vonMangoldt (n.minFac ^ exponent n) := congrArg _ hrep.symm
      _ = _ := by rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
    have hcast : (index n : ℝ) + 3 = (exponent n : ℝ) := by
      dsimp [index]
      rw [Nat.cast_sub hk]
      norm_num
    have hcast' : (index n : ℝ) + 2 = (exponent n : ℝ) - 1 := by linarith
    calc
      (vonMangoldt n) ^ 2 = Real.log (n.minFac : ℝ) ^ 2 := by rw [hMangoldt]
      _ ≤ scale / (exponent n : ℝ) ^ 2 := hdiv
      _ ≤ scale / (((exponent n : ℝ) - 1) * (exponent n : ℝ)) :=
        div_le_div_of_nonneg_left scale_nonneg (mul_pos hksub hkpos) (by nlinarith)
      _ = weight (index n) := by
        dsimp only [weight]
        rw [hcast, hcast']
        field_simp
        ring
  have telescope (m : ℕ) :
      (∑ j ∈ range m, weight j) = scale / 2 - scale / ((m : ℝ) + 2) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      dsimp [weight]
      push_cast
      ring
  let limit := (powers.image index).sup id + 1
  have subset : powers.image index ⊆ range limit := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using (le_sup (f := id) hj)))
  change (∑ n ∈ candidates, (vonMangoldt n) ^ 2) ≤ scale / 2
  calc
    (∑ n ∈ candidates, (vonMangoldt n) ^ 2) = ∑ n ∈ powers, (vonMangoldt n) ^ 2 := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnp
      have hnPower : ¬ IsPrimePow n := fun hp => hnp (mem_filter.mpr ⟨hn, hp⟩)
      simp [vonMangoldt_eq_zero_iff.mpr hnPower]
    _ ≤ ∑ n ∈ powers, weight (index n) := sum_le_sum fun _ hn => bound hn
    _ = ∑ j ∈ powers.image index, weight j := (sum_image fun _ ha _ hb he => unique ha hb he).symm
    _ ≤ ∑ j ∈ range limit, weight j :=
      sum_le_sum_of_subset_of_nonneg subset fun j _ _ => weight_nonneg j
    _ ≤ scale / 2 := by
      rw [telescope]
      exact sub_le_self _ (div_nonneg scale_nonneg (by positivity))

end OppermannPrimePowers

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R2.H3 := by
  exact OppermannPrimePowers.sum_prime_power_weights
