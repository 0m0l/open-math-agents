import FormalConjectures.ErdosProblems.«711»
import Mathlib

namespace OMA.E711

open Erdos711 Filter

private lemma halve {n L : ℕ} (h : HasDivisibleDistinctTuple n (4 * n) L) :
    HasDivisibleDistinctTuple n n (n + (L + 1) / 2) := by
  obtain ⟨c, hc, hb⟩ := h
  have hidx (j : Fin n) (h2 : 2 * (j.1 + 1) ≤ n) : 2 * (j.1 + 1) - 1 < n := by omega
  have key (j : Fin n) (h2 : 2 * (j.1 + 1) ≤ n) :
      ∃ v, c ⟨2 * (j.1 + 1) - 1, hidx j h2⟩ = 2 * v ∧ (j.1 + 1) ∣ v ∧ 4 * n < 2 * v ∧ 2 * v < 4 * n + L := by
    obtain ⟨hlo, hhi, hdvd⟩ := hb ⟨2 * (j.1 + 1) - 1, hidx j h2⟩
    rw [show 2 * (j.1 + 1) - 1 + 1 = 2 * (j.1 + 1) by omega] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    exact ⟨(j.1 + 1) * t, by rw [ht]; ring, Dvd.intro _ rfl, by rw [← mul_assoc]; omega, by rw [← mul_assoc]; omega⟩
  refine ⟨fun j => if h2 : 2 * (j.1 + 1) ≤ n then c ⟨2 * (j.1 + 1) - 1, hidx j h2⟩ / 2 else 2 * (j.1 + 1), ?_, ?_⟩
  · intro j j' hjj; simp only at hjj
    by_cases h2 : 2 * (j.1 + 1) ≤ n <;> by_cases h2' : 2 * (j'.1 + 1) ≤ n
    · rw [dif_pos h2, dif_pos h2'] at hjj
      obtain ⟨v, hv, -, -, -⟩ := key j h2; obtain ⟨v', hv', -, -, -⟩ := key j' h2'
      have := Fin.mk.inj (hc (show c ⟨2 * (j.1 + 1) - 1, hidx j h2⟩ = c ⟨2 * (j'.1 + 1) - 1, hidx j' h2'⟩ by omega))
      exact Fin.ext (by omega)
    · rw [dif_pos h2, dif_neg h2'] at hjj; obtain ⟨v, hv, -, hlo, -⟩ := key j h2; have := j'.2; omega
    · rw [dif_neg h2, dif_pos h2'] at hjj; obtain ⟨v', hv', -, hlo, -⟩ := key j' h2'; have := j.2; omega
    · rw [dif_neg h2, dif_neg h2'] at hjj; exact Fin.ext (by omega)
  · intro j; by_cases h2 : 2 * (j.1 + 1) ≤ n
    · simp only [dif_pos h2]; obtain ⟨v, hv, hdv, hlo, hhi⟩ := key j h2
      rw [show c ⟨2 * (j.1 + 1) - 1, hidx j h2⟩ / 2 = v by omega]; exact ⟨by omega, by omega, hdv⟩
    · simp only [dif_neg h2]; obtain ⟨hlo, hhi, -⟩ := hb j; have := j.2; exact ⟨by omega, by omega, Dvd.intro_left _ rfl⟩

private lemma scale {n₀ n B : ℕ} (hn₀ : 0 < n₀) (hn : n₀ * (3 * n₀ + B) ≤ n)
    (h : HasDivisibleDistinctTuple n n (2 * n + B)) : HasDivisibleDistinctTuple n₀ n₀ (2 * n₀ + 1) := by
  obtain ⟨a, ha, hb⟩ := h
  have hd1 : 3 * n₀ + B ≤ n / n₀ := (Nat.le_div_iff_mul_le hn₀).2 (by rw [Nat.mul_comm]; exact hn)
  have hdn : n / n₀ * n₀ ≤ n := Nat.div_mul_le_self n n₀
  have hnd : n < n / n₀ * n₀ + n₀ := by have := Nat.lt_div_mul_add (a := n) hn₀; omega
  generalize n / n₀ = d at hd1 hdn hnd
  have hdpos : 0 < d := by omega
  have hidx (j : Fin n₀) : d * (j.1 + 1) - 1 < n := by
    have h1 : d * (j.1 + 1) ≤ d * n₀ := Nat.mul_le_mul_left d j.2
    have h2 : 0 < d * (j.1 + 1) := Nat.mul_pos hdpos (Nat.succ_pos _)
    omega
  have key (j : Fin n₀) : ∃ u, a ⟨d * (j.1 + 1) - 1, hidx j⟩ = d * u ∧ (j.1 + 1) ∣ u ∧ n₀ < u ∧ u < n₀ + (2 * n₀ + 1) := by
    obtain ⟨hlo, hhi, hdvd⟩ := hb ⟨d * (j.1 + 1) - 1, hidx j⟩
    have h2 : 0 < d * (j.1 + 1) := Nat.mul_pos hdpos (Nat.succ_pos _)
    rw [show d * (j.1 + 1) - 1 + 1 = d * (j.1 + 1) by omega] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨(j.1 + 1) * t, by rw [ht]; ring, Dvd.intro _ rfl,
      Nat.lt_of_mul_lt_mul_left (a := d) (by rw [← mul_assoc]; omega),
      Nat.lt_of_mul_lt_mul_left (a := d) (by rw [← mul_assoc, show d * (n₀ + (2 * n₀ + 1)) = 3 * (d * n₀) + d by ring]; omega)⟩
  refine ⟨fun j => a ⟨d * (j.1 + 1) - 1, hidx j⟩ / d, fun j j' hjj => ?_, fun j => ?_⟩
  · simp only at hjj
    obtain ⟨u, hu, -, -, -⟩ := key j; obtain ⟨u', hu', -, -, -⟩ := key j'
    rw [hu, hu', Nat.mul_div_cancel_left _ hdpos, Nat.mul_div_cancel_left _ hdpos] at hjj
    have h3 := Fin.mk.inj (ha (show a ⟨d * (j.1 + 1) - 1, hidx j⟩ = a ⟨d * (j'.1 + 1) - 1, hidx j'⟩ by rw [hu, hu', hjj]))
    have h4 : 0 < d * (j.1 + 1) := Nat.mul_pos hdpos (Nat.succ_pos j.1)
    have h5 : 0 < d * (j'.1 + 1) := Nat.mul_pos hdpos (Nat.succ_pos j'.1)
    exact Fin.ext (by have := Nat.eq_of_mul_eq_mul_left hdpos (by omega : d * (j.1 + 1) = d * (j'.1 + 1)); omega)
  · obtain ⟨u, hu, hdv, hlo, hhi⟩ := key j; simp only [hu, Nat.mul_div_cancel_left _ hdpos]; exact ⟨hlo, hhi, hdv⟩

private def certK : List ℕ := [
  2268, 2304, 2352, 2430, 2520, 2560, 2592, 2640, 2646, 2673, 2688, 2700, 2744, 2772, 2800, 2835,
  2880, 2916, 2940, 2970, 3000, 3024, 3072, 3080, 3120, 3136, 3150, 3159, 3168, 3200, 3240, 3276,
  3300, 3360, 3375, 3402, 3456, 3500, 3510, 3520, 3528, 3564, 3600, 3640, 3645, 3696, 3744, 3750,
  3780, 3840, 3888, 3900, 3920, 3960, 3969, 4000, 4032, 4050, 4116, 4158, 4160, 4200, 4212, 4224,
  4312, 4320, 4356, 4368, 4400, 4410, 4455, 4480, 4500, 4536, 4608, 4620, 4680, 4704, 4725, 4752,
  4800, 4840, 4860, 4900, 4914, 4928, 4950, 4992, 5000, 5040, 5096, 5120, 5184, 5250, 5265, 5280,
  5292, 5346, 5376, 5400, 5460, 5488, 5544, 5600, 5616, 5625, 5632, 5670, 5760, 5808, 5824, 5832,
  5850, 5880, 5940, 6000, 6048, 6075, 6144, 6160, 6174, 6237, 6240, 6272, 6300, 6318, 6336, 6400,
  6468, 6480, 6534, 6552, 6600, 6615, 6720, 6750, 6804, 6860, 6912, 6930, 7000, 7020, 7040, 7056,
  7128, 7200, 7260, 7280, 7290, 7350, 7371, 7392, 7425, 7488, 7500, 7560, 7644, 7680, 7700, 7776,
  7800, 7840, 7875, 7920, 7938, 8000, 8019, 8064, 8100, 8190, 8232, 8250, 8316, 8320, 8400, 8424,
  8448, 8505, 8624, 8640, 8712, 8736, 8748, 8750, 8775, 8800, 8820, 8910, 8960, 9000, 9072, 9100,
  9216, 9240, 9261, 9360, 9375, 9408, 9450, 9477, 9504, 9600, 9604, 9680, 9702, 9720, 9750, 9800,
  9801, 9828, 9856, 9900, 9984, 10000, 10080, 10125, 10192, 10206, 10240, 10290, 10368, 10395,
  10400, 10500, 10530, 10560, 10584, 10692, 10752, 10780, 10800, 10890, 10920, 10935, 10976,
  11000, 11025, 11088, 11200, 11232, 11250, 11264, 11340, 11466, 11520, 11550, 11616, 11648,
  11664, 11700, 11760, 11880, 11907, 12000, 12096, 12100, 12150, 12250, 12285, 12288, 12320,
  12348, 12375, 12474, 12480, 12500, 12544, 12600, 12636, 12672, 12740, 12800]

private def certN : List ℕ :=
  (certK.flatMap fun i => ((List.range (38400 / i + 1)).map (i * ·)).filter (12800 < ·)).eraseDups

private lemma cert : ¬ HasDivisibleDistinctTuple 12800 12800 25601 := by
  have hK : certK.Nodup := by decide +kernel
  have hbd : ∀ i ∈ certK, 1 ≤ i ∧ i ≤ 12800 := by decide +kernel
  have hlen : certN.length < certK.length := by decide +kernel
  rintro ⟨a, ha, hb⟩
  let g (i : ℕ) := if h : i - 1 < 12800 then a ⟨i - 1, h⟩ else 0
  have hinj : Set.InjOn g (certK.toFinset : Set ℕ) := fun i hi j hj hij => by
    have hi' := hbd i (List.mem_toFinset.1 hi); have hj' := hbd j (List.mem_toFinset.1 hj)
    have hli : i - 1 < 12800 := by omega
    have hlj : j - 1 < 12800 := by omega
    simp only [g, dif_pos hli, dif_pos hlj] at hij
    have := Fin.mk.inj (ha hij); omega
  have hsub : certK.toFinset.image g ⊆ certN.toFinset := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hiL := List.mem_toFinset.1 hi; have hi' := hbd i hiL
    have hli : i - 1 < 12800 := by omega
    simp only [g, dif_pos hli]
    obtain ⟨hlo, hhi, hdvd⟩ := hb ⟨i - 1, hli⟩
    rw [show i - 1 + 1 = i by omega] at hdvd
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, List.mem_toFinset, certN, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨i, hiL, List.mem_filter.2 ⟨List.mem_map.2 ⟨q, List.mem_range.2 ?_, rfl⟩, by simpa [hq] using hlo⟩⟩
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hK] at hc
  have := List.toFinset_card_le certN; omega

end OMA.E711

open Erdos711 Filter OMA.E711 in
theorem OMA.solution : type_of% @Erdos711.erdos_711.parts.ii := fun B => by
  classical
  have ex (n m : ℕ) : ∃ L, IsMinimalIntervalLength n m L := by
    have h : ∃ L, HasDivisibleDistinctTuple n m L :=
      ⟨(n + 1) * (m + 1) + 1, fun i => (i.1 + 1) * (m + 1),
        fun i j hij => Fin.ext (by have := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) hij; omega),
        fun i => ⟨by dsimp only; have := Nat.mul_le_mul_right (m + 1) (show 1 ≤ i.1 + 1 by omega); omega,
          by dsimp only; have := Nat.mul_le_mul_right (m + 1) (show i.1 + 1 ≤ n + 1 by have := i.2; omega); omega, Dvd.intro _ rfl⟩⟩
    exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min' h⟩
  filter_upwards [eventually_ge_atTop (12800 * (38400 + (B + 1)))] with n hn
  obtain ⟨Lm, hLm⟩ := ex n (4 * n); obtain ⟨Ln, hLn⟩ := ex n n
  refine ⟨4 * n, Lm, Ln, hLm, hLn, ?_⟩
  have h1 : Ln ≤ n + (Lm + 1) / 2 := hLn.2 _ (halve hLm.1)
  have h2 : 2 * n + (B + 1) < Ln := by
    by_contra hc
    obtain ⟨a, ha, hb⟩ := hLn.1
    exact cert (scale (by norm_num) hn ⟨a, ha, fun i => ⟨(hb i).1, lt_of_lt_of_le (hb i).2.1 (by omega), (hb i).2.2⟩⟩)
  omega
