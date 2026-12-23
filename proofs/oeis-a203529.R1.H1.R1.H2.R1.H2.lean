import OMAReductions.R_oeis_a203529_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a203529.R1.H1.R1.H2.R1.H2`

Bounds the sum of `z.1 ∈ s` and `z.2 ∈ s` pair counts in `E = {(x, y) ∈ [1, m]^2 | y < x ∧ d ∣ y + x}`
by decomposing fiberwise over `p ∈ s`: for each `p`, the two disjoint slices `y < p` and `p < x`
embed into `{q ∈ Icc 1 m | d ∣ p + q}`, whose exact size is `m / d + [d - p % d ≤ m % d]`.
-/

open Finset

private lemma card_Icc_add_dvd (m d p : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 m).filter (fun q => d ∣ p + q)).card =
      m / d + if d - p % d ≤ m % d then 1 else 0 := by
  have hd_pos : 0 < d := by omega
  have hp_lt : p % d < d := Nat.mod_lt p hd_pos
  have hm_lt : m % d < d := Nat.mod_lt m hd_pos
  have hm_eq := Nat.div_add_mod m d
  have hp_eq := Nat.div_add_mod p d
  let r₀ := d - p % d
  have hr0_lo : 1 ≤ r₀ := by dsimp only [r₀]; omega
  have hr0_hi : r₀ ≤ d := by dsimp only [r₀]; omega
  rw [← Finset.card_range (m / d + if r₀ ≤ m % d then 1 else 0)]
  refine Finset.card_bij (fun q _ => (q - 1) / d) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_Icc, mem_range] at hq ⊢
    obtain ⟨⟨hq1, hqm⟩, ⟨t, ht⟩⟩ := hq
    set k := (q - 1) / d
    set rem := (q - 1) % d
    have hq_eq : d * k + rem = q - 1 := Nat.div_add_mod (q - 1) d
    have hrem_lt : rem < d := Nat.mod_lt (q - 1) hd_pos
    have hsum : d * t = d * (p / d + k) + (p % d + rem + 1) := by
      have : d * (p / d + k) = d * (p / d) + d * k := Nat.mul_add d (p / d) k
      omega
    have hrem_eq : rem + 1 = r₀ := by
      have hge1 : 1 ≤ p % d + rem + 1 := by omega
      have hlt2d : p % d + rem + 1 < 2 * d := by omega
      have hmul_eq : t = p / d + k + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : d * t ≤ d * (p / d + k) := Nat.mul_le_mul_left d (by omega)
          omega
        · have : d * (p / d + k + 2) ≤ d * t := Nat.mul_le_mul_left d (by omega)
          have h2 : d * (p / d + k + 2) = d * (p / d + k) + 2 * d := by ring
          omega
      have h1 : d * (p / d + k + 1) = d * (p / d + k) + d := by ring
      rw [hmul_eq, h1] at hsum
      dsimp only [r₀]
      omega
    have hq_val : q = d * k + r₀ := by omega
    by_cases hlt : k < m / d
    · omega
    · have hk_le : k ≤ m / d := by
        by_contra hgt
        have : d * (m / d + 1) ≤ d * k := Nat.mul_le_mul_left d (by omega)
        have h1 : d * (m / d + 1) = d * (m / d) + d := by ring
        omega
      have hk_eq : k = m / d := by omega
      rw [hk_eq] at hq_val
      have hr0_le : r₀ ≤ m % d := by omega
      rw [if_pos hr0_le]
      omega
  · intro q₁ hq₁ q₂ hq₂ hEq
    simp only [mem_filter, mem_Icc] at hq₁ hq₂
    have hmod_eq : ∀ q : ℕ, 1 ≤ q → d ∣ p + q → (q - 1) % d + 1 = r₀ := by
      intro q hq1 ⟨t, ht⟩
      set k := (q - 1) / d
      set rem := (q - 1) % d
      have hq_eq : d * k + rem = q - 1 := Nat.div_add_mod (q - 1) d
      have hrem_lt : rem < d := Nat.mod_lt (q - 1) hd_pos
      have hsum : d * t = d * (p / d + k) + (p % d + rem + 1) := by
        have : d * (p / d + k) = d * (p / d) + d * k := Nat.mul_add d (p / d) k
        omega
      have hmul_eq : t = p / d + k + 1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : d * t ≤ d * (p / d + k) := Nat.mul_le_mul_left d (by omega)
          omega
        · have : d * (p / d + k + 2) ≤ d * t := Nat.mul_le_mul_left d (by omega)
          have h2 : d * (p / d + k + 2) = d * (p / d + k) + 2 * d := by ring
          omega
      have h1 : d * (p / d + k + 1) = d * (p / d + k) + d := by ring
      rw [hmul_eq, h1] at hsum
      dsimp only [r₀]
      omega
    have hm1 := hmod_eq q₁ hq₁.1.1 hq₁.2
    have hm2 := hmod_eq q₂ hq₂.1.1 hq₂.2
    have hd1 := Nat.div_add_mod (q₁ - 1) d
    have hd2 := Nat.div_add_mod (q₂ - 1) d
    rw [hEq] at hd1
    omega
  · intro k hk
    simp only [mem_range] at hk
    refine ⟨d * k + r₀, ?_, ?_⟩
    · simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ⟨p / d + k + 1, ?_⟩⟩
      · by_cases hlt : k < m / d
        · have : d * (k + 1) ≤ d * (m / d) := Nat.mul_le_mul_left d (by omega)
          have h1 : d * (k + 1) = d * k + d := by ring
          omega
        · split_ifs at hk with hle
          · have hk_eq : k = m / d := by omega
            rw [hk_eq]; omega
          · omega
      · have h1 : d * (p / d + k + 1) = d * (p / d) + d * k + d := by ring
        dsimp only [r₀]
        omega
    · have hsub : d * k + r₀ - 1 = d * k + (r₀ - 1) := by omega
      rw [hsub, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega), add_zero]

theorem OMA.solution : OMA.R_oeis_a203529_R1_H1_R1_H2_R1.H2 := by
  intro m d hd s hs
  dsimp only
  let u := Icc 1 m
  let E := (u ×ˢ u).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1
  have h1 : (E.filter fun z => z.1 ∈ s).card = ∑ p ∈ s, (E.filter fun z => z.1 = p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := s)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      congr 1
      ext z
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hp⟩, h.2⟩⟩
    · intro z hz
      exact (mem_filter.mp hz).2
  have h2 : (E.filter fun z => z.2 ∈ s).card = ∑ p ∈ s, (E.filter fun z => z.2 = p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := s)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      congr 1
      ext z
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hp⟩, h.2⟩⟩
    · intro z hz
      exact (mem_filter.mp hz).2
  have hfiber : ∀ p ∈ s,
      (E.filter fun z => z.1 = p).card + (E.filter fun z => z.2 = p).card ≤
        m / d + if d - p % d ≤ m % d then 1 else 0 := by
    intro p hp
    have hA : (E.filter fun z => z.1 = p).card =
        (u.filter fun q => q < p ∧ d ∣ p + q).card := by
      refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
      · intro z hz
        simp only [E, mem_filter, mem_product] at hz ⊢
        refine ⟨hz.1.1.2, hz.2 ▸ hz.1.2.1, ?_⟩
        simpa [add_comm, hz.2] using hz.1.2.2
      · intro z₁ hz₁ z₂ hz₂ hEq
        simp only [mem_filter] at hz₁ hz₂
        exact Prod.ext (hz₁.2.trans hz₂.2.symm) hEq
      · intro q hq
        simp only [mem_filter] at hq
        refine ⟨(p, q), ?_, rfl⟩
        simp only [E, mem_filter, mem_product]
        exact ⟨⟨⟨hs hp, hq.1⟩, hq.2.1, by simpa [add_comm] using hq.2.2⟩, trivial⟩
    have hB : (E.filter fun z => z.2 = p).card =
        (u.filter fun q => p < q ∧ d ∣ p + q).card := by
      refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
      · intro z hz
        simp only [E, mem_filter, mem_product] at hz ⊢
        exact ⟨hz.1.1.1, hz.2 ▸ hz.1.2.1, hz.2 ▸ hz.1.2.2⟩
      · intro z₁ hz₁ z₂ hz₂ hEq
        simp only [mem_filter] at hz₁ hz₂
        exact Prod.ext hEq (hz₁.2.trans hz₂.2.symm)
      · intro q hq
        simp only [mem_filter] at hq
        refine ⟨(q, p), ?_, rfl⟩
        simp only [E, mem_filter, mem_product]
        exact ⟨⟨⟨hq.1, hs hp⟩, hq.2.1, hq.2.2⟩, trivial⟩
    rw [hA, hB]
    have hdisj : Disjoint (u.filter fun q => q < p ∧ d ∣ p + q)
        (u.filter fun q => p < q ∧ d ∣ p + q) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [mem_filter] at hq1 hq2
      omega
    have hsub : (u.filter fun q => q < p ∧ d ∣ p + q) ∪ (u.filter fun q => p < q ∧ d ∣ p + q) ⊆
        u.filter fun q => d ∣ p + q := by
      intro q hq
      simp only [mem_union, mem_filter] at hq ⊢
      rcases hq with ⟨hu, _, hdvd⟩ | ⟨hu, _, hdvd⟩ <;> exact ⟨hu, hdvd⟩
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans_eq (card_Icc_add_dvd m d p hd)
  calc (E.filter fun z => z.1 ∈ s).card + (E.filter fun z => z.2 ∈ s).card
      = ∑ p ∈ s, ((E.filter fun z => z.1 = p).card + (E.filter fun z => z.2 = p).card) := by
          rw [h1, h2, ← Finset.sum_add_distrib]
    _ ≤ ∑ p ∈ s, (m / d + if d - p % d ≤ m % d then 1 else 0) :=
          Finset.sum_le_sum hfiber
    _ = m / d * s.card + (s.filter fun p => d - p % d ≤ m % d).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
            ← Finset.card_filter]
