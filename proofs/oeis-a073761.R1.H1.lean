import OMAReductions.R_oeis_a073761_R1
import Mathlib

-- Step oeis-a073761.R1.H1. Credit: OEIS A073761 (Jianing Song); proof by claude-code (agent S2b).

/-!
Write `p = 10 t + 1` (as `ord(10, p) = p - 1` is a multiple of 10). The `k`-th digit
`⌊10^k / p⌋ mod 10` equals `⌊10 r / p⌋` with `r = 10^(k-1) mod p`. Since 10 has order `p - 1`, the map
`k ↦ 10^(k-1) mod p` is injective on `[1, p - 1]` with values in `[1, p - 1]`, hence a bijection.
Finally `⌊10 r / (10 t + 1)⌋ = d` holds exactly for `r ∈ [d t + 1, (d + 1) t]`, which has `t` elements.
-/

namespace OMA.A073761Step

/-- The remainder that produces the `k`-th digit. -/
def f (p k : ℕ) : ℕ := 10 ^ (k - 1) % p

theorem digit_eq (p x : ℕ) (hp : 0 < p) : 10 * x / p % 10 = 10 * (x % p) / p := by
  have hx : 10 * x = 10 * (x % p) + p * (10 * (x / p)) := by
    calc 10 * x = 10 * (x % p + p * (x / p)) := by rw [Nat.mod_add_div]
      _ = 10 * (x % p) + p * (10 * (x / p)) := by ring
  rw [hx, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul hp]
  have := Nat.mod_lt x hp
  omega

theorem count_digit (t d : ℕ) (hd : d < 10) :
    ((Finset.Icc 1 (10 * t)).filter (fun r => 10 * r / (10 * t + 1) = d)).card = t := by
  have hp : 0 < 10 * t + 1 := by omega
  have hset : (Finset.Icc 1 (10 * t)).filter (fun r => 10 * r / (10 * t + 1) = d)
      = Finset.Icc (d * t + 1) ((d + 1) * t) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have key : 10 * r / (10 * t + 1) = d ↔
        d * (10 * t + 1) ≤ 10 * r ∧ 10 * r < (d + 1) * (10 * t + 1) := by
      rw [← Nat.le_div_iff_mul_le hp, ← Nat.div_lt_iff_lt_mul hp]
      generalize 10 * r / (10 * t + 1) = q
      omega
    rw [key]
    interval_cases d <;> omega
  rw [hset, Nat.card_Icc]
  have h1 : (d + 1) * t = d * t + t := by ring
  rw [h1]
  generalize d * t = u
  omega

end OMA.A073761Step

open OMA.A073761Step in
theorem OMA.solution : OMA.R_oeis_a073761_R1.H1 := by
  intro p hp hc hd hL
  obtain ⟨t, ht⟩ := hd
  have hp2 := hp.two_le
  have hpt : p = 10 * t + 1 := by omega
  have hp0 : 0 < p := by omega
  have hord : orderOf (10 : ZMod p) = 10 * t := ht
  unfold OMA.S_oeis_a073761.Equi
  rw [ht]
  intro d hdl
  have hnd : ∀ j, ¬ p ∣ 10 ^ j := by
    intro j hj
    have h10 := hp.dvd_of_dvd_pow hj
    have := Nat.Coprime.eq_one_of_dvd hc h10
    omega
  have hdig : ∀ k ∈ Finset.Icc 1 (10 * t), (10 ^ k / p % 10 = d) ↔ (10 * f p k / p = d) := by
    intro k hk
    simp only [f]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [hpow, digit_eq p _ hp0]
  have hinj : Set.InjOn (f p) (Finset.Icc 1 (10 * t) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have hij' : 10 ^ (i - 1) % p = 10 ^ (j - 1) % p := hij
    have hcast : (10 : ZMod p) ^ (i - 1) = (10 : ZMod p) ^ (j - 1) := by
      have := (ZMod.natCast_eq_natCast_iff' (10 ^ (i - 1)) (10 ^ (j - 1)) p).mpr hij'
      push_cast at this
      exact this
    have hi' : i - 1 ∈ Set.Iio (orderOf (10 : ZMod p)) := by
      rw [Set.mem_Iio, hord]
      omega
    have hj' : j - 1 ∈ Set.Iio (orderOf (10 : ZMod p)) := by
      rw [Set.mem_Iio, hord]
      omega
    have := pow_injOn_Iio_orderOf hi' hj' hcast
    omega
  have himg : (Finset.Icc 1 (10 * t)).image (f p) = Finset.Icc 1 (10 * t) := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
      simp only [f, Finset.mem_Icc]
      constructor
      · rcases Nat.eq_zero_or_pos (10 ^ (k - 1) % p) with h0 | h0
        · exact absurd (Nat.dvd_of_mod_eq_zero h0) (hnd _)
        · exact h0
      · have := Nat.mod_lt (10 ^ (k - 1)) hp0
        omega
    · exact (Finset.card_image_of_injOn hinj).ge
  have hfilt : (Finset.Icc 1 (10 * t)).filter (fun k => 10 ^ k / p % 10 = d)
      = (Finset.Icc 1 (10 * t)).filter (fun k => 10 * f p k / p = d) :=
    Finset.filter_congr hdig
  have hcard : ((Finset.Icc 1 (10 * t)).filter (fun k => 10 * f p k / p = d)).card
      = (((Finset.Icc 1 (10 * t)).image (f p)).filter (fun r => 10 * r / p = d)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  rw [hfilt, hcard, himg, hpt, count_digit t d hdl]

