import OMAReductions.R_oeis_a242425_R1
import Mathlib

/-!
# Prime powers among inverses of small squares (OEIS A242425)

For the tail of @gblacher2's reduction of Zhi-Wei Sun's conjecture.
See https://oeis.org/A242425 and https://mathoverflow.net/questions/332255.

The kernel checks the interval 401 through 1373. For larger p, sum the
von Mangoldt function over residues 1 < n < p-1 that are inverses of
positive squares below p. Excluding p-1 matters at Fermat primes.

H1 is proved by nonprime_estimate. Such an inverse is never a square:
if it were d², then 1 < kd < p-1 and (kd)² = 1 modulo p. Thus in
bounding the mass of composite residues we can subtract the entire
square contribution ψ(√N) from ψ(N) - θ(N), where N = p-1. A Chebyshev
inequality in Mathlib leaves only ψ(N^(1/3)) + ψ(N^(1/5)).

H2 is an open lower bound on the total von Mangoldt mass. The lemma
prime_count_lower translates any excess into a quantitative prime count.
No assertion of uniform distribution is used in the proof of H1.
-/

namespace OMA.R_oeis_a242425_R1_H2_R1

open Finset ArithmeticFunction Chebyshev
open scoped Classical

/- One entry for each odd number 401 + 2i through 1373. An entry
below 2048 is a proper divisor. Otherwise it encodes 2048*k + q.
All entries, including primality of each q, are checked by the kernel. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem initial_interval (p : ℕ) (hp : p.Prime) (hlo : 400 < p) (hhi : p ≤ 1373) :
    ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ q.Prime ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p] := by
  let L : List (List ℕ) :=
    [[14647, 13, 3, 11, 4403, 3, 7, 5, 3, 8323, 8271, 3, 5, 7, 3, 18581, 12709, 3, 19, 10521, 3, 6341],
     [5, 3, 4433, 11, 3, 5, 18511, 3, 8509, 6247, 3, 12301, 7, 3, 11, 5, 3, 12461, 13, 3, 5, 6577],
     [3, 18529, 17, 3, 7, 20485, 3, 8475, 5, 3, 36875, 7, 3, 5, 11, 3, 24775, 4227, 3, 17, 23, 3],
     [13, 5, 3, 7, 20691, 3, 5, 4233, 3, 19, 7, 3, 8575, 13, 3, 14359, 5, 3, 18713, 6271, 3, 5],
     [4529, 3, 7, 11, 3, 10287, 19, 3, 12601, 5, 3, 8529, 8455, 3, 5, 14559, 3, 13, 24725, 3, 4559, 8695],
     [3, 7, 5, 3, 17, 10341, 3, 5, 7, 3, 8793, 10703, 3, 28979, 11, 3, 8641, 5, 3, 6437, 16415, 3],
     [5, 23, 3, 11, 8823, 3, 8319, 7, 3, 12307, 5, 3, 13, 4269, 3, 5, 17, 3, 10913, 19, 3, 7],
     [30991, 3, 23, 5, 3, 16575, 7, 3, 5, 8601, 3, 17, 6307, 3, 11, 12637, 3, 21171, 5, 3, 7, 6311],
     [3, 5, 6817, 3, 4667, 7, 3, 13, 4673, 3, 18871, 5, 3, 19, 11, 3, 5, 4293, 3, 7, 13, 3],
     [16521, 17, 3, 11, 5, 3, 4703, 8851, 3, 5, 19, 3, 16833, 8655, 3, 10637, 10439, 3, 7, 5, 3, 6517],
     [29, 3, 5, 7, 3, 23, 14719, 3, 4739, 6335, 3, 45393, 5, 3, 11, 13, 3, 5, 10661, 3, 4757, 23141],
     [3, 8691, 7, 3, 19, 5, 3, 29, 17, 3, 5, 4323, 3, 37103, 11, 3, 7, 16743, 3, 13, 5, 3],
     [10463, 7, 3, 5, 13199, 3, 8839, 23, 3, 6565, 13, 3, 12791, 5, 3, 7, 31, 3, 5, 26727, 3, 36867],
     [7, 3, 4829, 11, 3, 21001, 5, 3, 23, 7025, 3, 5, 25483, 3, 7, 17, 3, 19, 4853, 3, 12485, 5],
     [3, 23387, 6371, 3, 5, 13, 3, 22937, 16497, 3, 17, 34967, 3, 7, 5, 3, 4883, 4359, 3, 5, 7, 3],
     [8391, 29133, 3, 11, 12971, 3, 29, 5, 3, 13, 23, 3, 5, 12439, 3, 21451, 11027, 3, 4919, 7, 3, 10593],
     [5, 3, 32781, 11, 3, 5, 11223, 3, 19, 4377, 3, 7, 6395, 3, 11, 5, 3, 17, 7, 3, 5, 31],
     [3, 14383, 30761, 3, 13, 19, 3, 41463, 5, 3, 7, 4389, 3, 5, 11, 3, 23465, 7, 3, 17367, 29, 3],
     [11099, 5, 3, 11, 11393, 3, 5, 17, 3, 7, 22929, 3, 6685, 23, 3, 18583, 5, 3, 12527, 10437, 3, 5],
     [14437, 3, 17, 11, 3, 29, 5033, 3, 7, 5, 3, 25529, 13, 3, 5, 7, 3, 31, 19, 3, 10853, 10547],
     [3, 8593, 5, 3, 5063, 9241, 3, 5, 7297, 3, 11489, 8925, 3, 17303, 7, 3, 13, 5, 3, 20757, 5087, 3],
     [5, 8275, 3, 11, 31, 3, 7, 13, 3, 17, 5, 3, 19, 7, 3, 5, 23, 3, 5117, 29, 3, 8961],
     [37, 3, 32827]]
  have cert : ∀ i : Fin 487,
      let n := 401 + 2 * i.val
      let a := (L.getD (i.val / 22) []).getD (i.val % 22) 0
      let k := a / 2048
      let q := a % 2048
      (1 < a ∧ a < n ∧ n % a = 0) ∨
        (0 < k ∧ k ^ 2 < n ∧ q.Prime ∧ q < n ∧ k ^ 2 * q % n = 1) := by
    unfold L
    decide +kernel
  have ho := hp.eq_two_or_odd
  let i : Fin 487 := ⟨(p - 401) / 2, by omega⟩
  have hn : 401 + 2 * i.val = p := by
    simp only [i]
    omega
  have hc := cert i
  dsimp only at hc
  rw [hn] at hc
  rcases hc with ⟨h1, h2, hd⟩ | ⟨hk, hkp, hq, hqp, he⟩
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · exact ⟨_, _, hk, hkp, hq, hqp, he.trans (Nat.mod_eq_of_lt hp.one_lt).symm⟩

theorem interior_not_one {p t : ℕ} (hp : p.Prime) (ht : 1 < t) (hlt : t + 1 < p) :
    ¬ t ^ 2 ≡ 1 [MOD p] := by
  intro h
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (t : ZMod p) ^ 2 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
  rcases sq_eq_one_iff.mp hz with he | he
  · have hm : t ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp (by simpa using he)
    have := hm.eq_of_lt_of_lt (by omega) hp.one_lt
    omega
  · have hm : t + 1 ≡ 0 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mp (by push_cast; rw [he]; ring)
    have := hm.eq_of_lt_of_lt hlt hp.pos
    omega

/-- The inverse of a square below p cannot be a square strictly between
1 and p-1. The endpoint p-1 must be excluded, for instance at p = 65537. -/
theorem inverse_not_square {p k d : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hk2 : k ^ 2 < p) (hd : 1 < d ^ 2) (hd2 : d ^ 2 < p - 1) :
    ¬ k ^ 2 * d ^ 2 ≡ 1 [MOD p] := by
  rw [← mul_pow]
  have hd1 : 1 < d := by nlinarith
  have hlt : k * d + 1 < p := by
    have hl : d ^ 2 + 2 ≤ p := by omega
    nlinarith [sq_nonneg ((k : ℤ) - d)]
  exact interior_not_one hp (by nlinarith) hlt

theorem square_not_prime (d : ℕ) : ¬ (d ^ 2).Prime := by
  intro hp
  have hd : 1 < d := by have := hp.one_lt; nlinarith
  have hdvd : d ∣ d ^ 2 := by rw [sq]; exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> nlinarith

theorem square_mass (N : ℕ) :
    ∑ m ∈ (Ioc 0 ⌊Real.sqrt (N : ℝ)⌋₊).image (fun d : ℕ => d ^ 2), Λ m =
      ψ (Real.sqrt (N : ℝ)) := by
  rw [Finset.sum_image]
  · simp only [vonMangoldt_apply_pow (by decide : 2 ≠ 0), Chebyshev.psi]
  · intro i _ j _ he
    change i ^ 2 = j ^ 2 at he
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) he

theorem square_subset (N : ℕ) :
    (Ioc 0 ⌊Real.sqrt (N : ℝ)⌋₊).image (fun d : ℕ => d ^ 2) ⊆
      (Ioc 0 N).filter (fun n => ¬ n.Prime) := by
  intro m hm
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hm
  obtain ⟨hd0, hdN⟩ := mem_Ioc.mp hd
  have hd' := (Nat.le_floor_iff (Real.sqrt_nonneg (N : ℝ))).mp hdN
  have hle := (Real.le_sqrt (by positivity) (by positivity)).mp hd'
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity, by exact_mod_cast hle⟩, square_not_prime d⟩

/-- This estimate is uniform over all subsets of the inverse residues.
The right side counts no prime squares and is of cube-root order. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ V : Finset ℕ,
    (∀ n ∈ V, 1 < n ∧ n < p - 1 ∧ ∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p]) →
    (∑ n ∈ V with ¬ n.Prime, Λ n) ≤
      ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹)

theorem mass_without_squares (N : ℕ) (T : Finset ℕ)
    (ht : T ⊆ (Ioc 0 N).filter (fun n => ¬ n.Prime))
    (hs : ∀ n ∈ T, ∀ d : ℕ, n ≠ d ^ 2) :
    (∑ n ∈ T, Λ n) + ψ (Real.sqrt (N : ℝ)) ≤ ψ N - θ N := by
  let Q := (Ioc 0 ⌊Real.sqrt (N : ℝ)⌋₊).image (fun d : ℕ => d ^ 2)
  have hdis : Disjoint T Q := by
    rw [Finset.disjoint_left]
    intro n hn hq
    obtain ⟨d, _, hdn⟩ := mem_image.mp hq
    exact hs n hn d hdn.symm
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, ← square_mass, ← sum_union hdis]
  exact sum_le_sum_of_subset_of_nonneg (union_subset ht (square_subset N))
    (fun _ _ _ => vonMangoldt_nonneg)

theorem odd_power_bound (N : ℕ) :
    ψ N - θ N - ψ (Real.sqrt (N : ℝ)) ≤
      ψ ((N : ℝ) ^ (3 : ℝ)⁻¹) + ψ ((N : ℝ) ^ (5 : ℝ)⁻¹) := by
  rw [Real.sqrt_eq_rpow, one_div]
  linarith [psi_sub_theta_le_psi_add_psi_add_psi N]

theorem nonprime_estimate : H1 := by
  intro p hp V hv
  have ht : V.filter (fun n => ¬ n.Prime) ⊆ (Ioc 0 (p - 1)).filter (fun n => ¬ n.Prime) := by
    intro n hn
    obtain ⟨hm, hnp⟩ := mem_filter.mp hn
    obtain ⟨ha, hb, _⟩ := hv n hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hb.le⟩, hnp⟩
  have hs : ∀ n ∈ V.filter (fun n => ¬ n.Prime), ∀ d : ℕ, n ≠ d ^ 2 := by
    rintro n hn d rfl
    obtain ⟨h1, h2, k, hk, hk2, h⟩ := hv _ (mem_filter.mp hn).1
    exact inverse_not_square hp hk hk2 h1 h2 h
  exact (le_sub_iff_add_le.mpr (mass_without_squares _ _ ht hs)).trans (odd_power_bound _)

theorem cube_root_bound (N : ℕ) (hn : 1 ≤ N) :
    ψ ((N : ℝ) ^ (3 : ℝ)⁻¹) + ψ ((N : ℝ) ^ (5 : ℝ)⁻¹) ≤
      2 * (Real.log 4 + 4) * (N : ℝ) ^ (3 : ℝ)⁻¹ := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have he : (N : ℝ) ^ (5 : ℝ)⁻¹ ≤ (N : ℝ) ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  have hx := psi_le_const_mul_self (show 0 ≤ (N : ℝ) ^ (3 : ℝ)⁻¹ by positivity)
  linarith [psi_mono he]

/-- The remaining question is a lower bound for the von Mangoldt mass
on inverse residues. It allows all prime powers in the sum. -/
def H2 : Prop :=
  ∀ p : ℕ, 1373 < p → p.Prime →
    ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) <
      ∑ n ∈ Ioo 1 (p - 1) with (∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p]), Λ n

theorem prime_mass_le (N : ℕ) (V : Finset ℕ) (hv : ∀ n ∈ V, n ≤ N) :
    (∑ n ∈ V with n.Prime, Λ n) ≤ ((V.filter Nat.Prime).card : ℝ) * Real.log N := by
  calc
    _ ≤ ∑ _n ∈ V.filter Nat.Prime, Real.log N := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hm, hp⟩ := mem_filter.mp hn
      rw [vonMangoldt_apply_prime hp]
      exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hv n hm)
    _ = _ := by simp

/-- The excess mass gives a lower bound on the number of distinct prime
residues, since any single prime contributes at most log (p-1). -/
theorem prime_count_lower (h : H1) (p : ℕ) (hp : p.Prime) (V : Finset ℕ)
    (hv : ∀ n ∈ V, 1 < n ∧ n < p - 1 ∧ ∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p]) :
    (∑ n ∈ V, Λ n) - (ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) +
      ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹)) ≤
      ((V.filter Nat.Prime).card : ℝ) * Real.log (p - 1 : ℕ) := by
  have hpr := prime_mass_le (p - 1) V (fun n hn => (hv n hn).2.1.le)
  have hcomp := h p hp V hv
  have hsum := sum_filter_add_sum_filter_not V Nat.Prime vonMangoldt
  linarith

theorem positive_excess (h : H1) (p : ℕ) (hp : p.Prime) (V : Finset ℕ)
    (hv : ∀ n ∈ V, 1 < n ∧ n < p - 1 ∧ ∃ k : ℕ, 0 < k ∧ k ^ 2 < p ∧ k ^ 2 * n ≡ 1 [MOD p])
    (hm : ψ (((p - 1 : ℕ) : ℝ) ^ (3 : ℝ)⁻¹) + ψ (((p - 1 : ℕ) : ℝ) ^ (5 : ℝ)⁻¹) <
      ∑ n ∈ V, Λ n) :
    ∃ k q : ℕ, 0 < k ∧ k ^ 2 < p ∧ q.Prime ∧ q < p ∧ k ^ 2 * q ≡ 1 [MOD p] := by
  have hpos := (sub_pos.mpr hm).trans_le (prime_count_lower h p hp V hv)
  have hcard : 0 < (V.filter Nat.Prime).card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨q, hq⟩ := card_pos.mp hcard
  obtain ⟨hqV, hpr⟩ := mem_filter.mp hq
  obtain ⟨_, hqp, k, hk, hk2, he⟩ := hv q hqV
  exact ⟨k, q, hk, hk2, hpr, by omega, he⟩

theorem main : H1 → H2 → OMA.R_oeis_a242425_R1.H2 := by
  intro hcap hmass p hlo hp _
  rcases le_or_gt p 1373 with h | h
  · exact initial_interval p hp hlo h
  · refine positive_excess hcap p hp _ ?_ (hmass p h hp)
    intro n hn
    obtain ⟨hi, hw⟩ := mem_filter.mp hn
    exact ⟨(mem_Ioo.mp hi).1, (mem_Ioo.mp hi).2, hw⟩

end OMA.R_oeis_a242425_R1_H2_R1
