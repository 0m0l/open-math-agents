import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2

/-!
# Finite digit sieve for Erdős 396

Count bad multiples by stripping their forced zero digit. A telescoping
budget then bounds the number of window starts removed by the sieve.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1

open Finset
open scoped BigOperators Classical

private theorem card_small_digits (p b k : ℕ) (hp : 1 < p) :
    ((range (b * p ^ k)).filter
      (fun m => ∀ d ∈ Nat.digits p m, 2 * d < p)).card ≤
    b * ((p + 1) / 2) ^ k := by
  induction k with
  | zero =>
      simpa only [pow_zero, mul_one, card_range] using
        (card_filter_le (range b) (fun m => ∀ d ∈ Nat.digits p m, 2 * d < p))
  | succ k ih =>
      let u := (range (b * p ^ k)).filter (fun m => ∀ d ∈ Nat.digits p m, 2 * d < p)
      have hinj :
          ((range (b * p ^ (k + 1))).filter
            (fun m => ∀ d ∈ Nat.digits p m, 2 * d < p)).card ≤
          (u ×ˢ range ((p + 1) / 2)).card := by
        apply card_le_card_of_injOn (fun m : ℕ => (m / p, m % p))
        · intro m hm
          obtain ⟨hmr, hmd⟩ := mem_filter.mp hm
          have hquot : m / p < b * p ^ k := by
            apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).2
            simpa only [pow_succ, mul_assoc] using (mem_range.mp hmr)
          have hdigit : 2 * (m % p) < p ∧
              ∀ d ∈ Nat.digits p (m / p), 2 * d < p := by
            by_cases hm0 : m = 0
            · subst m
              simp [Nat.digits_zero, show 0 < p by omega]
            · rw [Nat.digits_eq_cons_digits_div hp hm0] at hmd
              exact ⟨hmd _ (by simp), fun d hd => hmd d (List.mem_cons_of_mem _ hd)⟩
          have hrem : m % p < (p + 1) / 2 := by
            have := hdigit.1
            omega
          exact mem_product.mpr
            ⟨mem_filter.mpr ⟨mem_range.mpr hquot, hdigit.2⟩, mem_range.mpr hrem⟩
        · intro x _ y _ hxy
          have hq : x / p = y / p := congrArg Prod.fst hxy
          have hr : x % p = y % p := congrArg Prod.snd hxy
          calc
            x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
            _ = y % p + p * (y / p) := by rw [hq, hr]
            _ = y := Nat.mod_add_div y p
      calc
        _ ≤ (u ×ˢ range ((p + 1) / 2)).card := hinj
        _ = u.card * ((p + 1) / 2) := by rw [card_product, card_range]
        _ ≤ (b * ((p + 1) / 2) ^ k) * ((p + 1) / 2) :=
          Nat.mul_le_mul_right _ ih
        _ = _ := by rw [pow_succ, mul_assoc]

private theorem card_bad_multiples (M p k : ℕ) (hp : 1 < p) :
    ((range M).filter
      (fun m => p ∣ m ∧ ∀ d ∈ Nat.digits p m, 2 * d < p)).card ≤
    (M / p ^ (k + 1) + 1) * ((p + 1) / 2) ^ k := by
  let q := M / p ^ (k + 1) + 1
  have hp0 : 0 < p := by omega
  have hcover : M < q * p ^ (k + 1) :=
    (Nat.div_lt_iff_lt_mul (pow_pos hp0 (k + 1))).1 (Nat.lt_succ_self _)
  calc
    _ ≤ ((range (q * p ^ k)).filter
        (fun n => ∀ d ∈ Nat.digits p n, 2 * d < p)).card := by
      apply card_le_card_of_injOn (fun m : ℕ => m / p)
      · intro m hm
        obtain ⟨hmr, _, hmd⟩ := mem_filter.mp hm
        have hquot : m / p < q * p ^ k := by
          apply (Nat.div_lt_iff_lt_mul hp0).2
          simpa only [pow_succ, mul_assoc] using ((mem_range.mp hmr).trans hcover)
        refine mem_filter.mpr ⟨mem_range.mpr hquot, ?_⟩
        by_cases hm0 : m = 0
        · subst m
          simp [Nat.digits_zero]
        · rw [Nat.digits_eq_cons_digits_div hp hm0] at hmd
          exact fun d hd => hmd d (List.mem_cons_of_mem _ hd)
      · intro x hx y hy hxy
        change x / p = y / p at hxy
        have hx0 : x % p = 0 := Nat.mod_eq_zero_of_dvd (mem_filter.mp hx).2.1
        have hy0 : y % p = 0 := Nat.mod_eq_zero_of_dvd (mem_filter.mp hy).2.1
        calc
          x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
          _ = y % p + p * (y / p) := by rw [hx0, hy0, hxy]
          _ = y := Nat.mod_add_div y p
    _ ≤ _ := card_small_digits p q k hp

private theorem sift_windows (X w b : ℕ) (s : Finset ℕ) (hs : s ⊆ range X) :
    ∃ t : Finset ℕ, t ⊆ s ∧ s.card ≤ t.card + w * b ∧
      ∀ a ∈ t, ∀ i : ℕ, i < w → ∀ p : ℕ, 2 < p → p < X + w → p ∣ a + i →
        (∃ k : ℕ, ((X + w) / p ^ (k + 1) + 1) * ((p + 1) / 2) ^ k ≤
          b / (p + 1) - b / (p + 2)) →
        ∃ d ∈ Nat.digits p (a + i), p ≤ 2 * d := by
  let weight (p : ℕ) := b / (p + 1) - b / (p + 2)
  let eligible (p : ℕ) : Prop :=
    2 < p ∧ ∃ k : ℕ, ((X + w) / p ^ (k + 1) + 1) * ((p + 1) / 2) ^ k ≤ weight p
  let bad (p : ℕ) : Finset ℕ :=
    if eligible p then
      (range (X + w)).filter (fun m => p ∣ m ∧ ∀ d ∈ Nat.digits p m, 2 * d < p)
    else ∅
  have hbad (p : ℕ) : (bad p).card ≤ weight p := by
    by_cases he : eligible p
    · obtain ⟨hp, k, hk⟩ := he
      have helig : eligible p := ⟨hp, k, hk⟩
      simp only [bad, if_pos helig]
      exact (card_bad_multiples (X + w) p k (by omega)).trans hk
    · simp [bad, he]
  have hbudget (n : ℕ) : (∑ p ∈ range n, weight p) + b / (n + 1) = b := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [sum_range_succ]
        have hstep : b / (n + 2) ≤ b / (n + 1) := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < n + 1)).2
          exact (Nat.mul_le_mul_left (b / (n + 2)) (by omega : n + 1 ≤ n + 2)).trans
            (Nat.div_mul_le_self b (n + 2))
        change (∑ p ∈ range n, weight p) +
          (b / (n + 1) - b / (n + 2)) + b / (n + 2) = b
        omega
  let U := (range (X + w)).biUnion bad
  have hU : U.card ≤ b := by
    calc
      U.card ≤ ∑ p ∈ range (X + w), (bad p).card := by apply card_biUnion_le
      _ ≤ ∑ p ∈ range (X + w), weight p := sum_le_sum (fun p _ => hbad p)
      _ ≤ (∑ p ∈ range (X + w), weight p) + b / (X + w + 1) :=
        Nat.le_add_right _ _
      _ = b := hbudget (X + w)
  let v := (range w).biUnion (fun i => U.image (fun m => m - i))
  have hv : v.card ≤ w * b := by
    calc
      v.card ≤ ∑ i ∈ range w, (U.image (fun m => m - i)).card := by apply card_biUnion_le
      _ ≤ ∑ _i ∈ range w, b := sum_le_sum (fun _ _ => card_image_le.trans hU)
      _ = w * b := by simp
  refine ⟨s \ v, ?_, ?_, ?_⟩
  · intro a ha
    exact (mem_sdiff.mp ha).1
  · have hsub : s ⊆ (s \ v) ∪ v := by
      intro a ha
      by_cases hav : a ∈ v
      · exact mem_union.mpr (Or.inr hav)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha, hav⟩))
    calc
      s.card ≤ ((s \ v) ∪ v).card := card_le_card hsub
      _ ≤ (s \ v).card + v.card := by apply card_union_le
      _ ≤ (s \ v).card + w * b := Nat.add_le_add_left hv _
  · intro a ha i hi p hp hpX hpdiv hk
    by_contra hd
    have helig : eligible p := ⟨hp, hk⟩
    have haX := mem_range.mp (hs (mem_sdiff.mp ha).1)
    have hm : a + i ∈ bad p := by
      simp only [bad, if_pos helig]
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), hpdiv, ?_⟩
      intro d hmem
      exact lt_of_not_ge (fun hlarge => hd ⟨d, hmem, hlarge⟩)
    have hmU : a + i ∈ U := mem_biUnion.mpr ⟨p, mem_range.mpr hpX, hm⟩
    exact (mem_sdiff.mp ha).2 (mem_biUnion.mpr
      ⟨i, mem_range.mpr hi, mem_image.mpr ⟨a + i, hmU, by omega⟩⟩)

/-- Abundance of windows satisfying the quotient test for divisors
whose quotient is below the base. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ e D : ℕ, 0 < D ∧ ∀ B : ℕ, ∃ X ≥ B,
    X < (D * (Nat.log 2 (X + 2)) ^ e) *
      ((range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
        ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
          (a + i) / p < p → p ≤ 2 * ((a + i) / p))).card

/-- Relative density on a sufficiently large scale with enough
quotient-test windows, testing only the divisors outside the sieve budget. -/
def H2 : Prop :=
  ∀ w e D : ℕ, ∃ f E N : ℕ, 0 < E ∧ ∀ X ≥ N,
    let u := (range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
      ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
        (a + i) / p < p → p ≤ 2 * ((a + i) / p))
    X < (D * (Nat.log 2 (X + 2)) ^ e) * u.card →
    ∃ s : Finset ℕ, s ⊆ u ∧ u.card ≤ (E * (Nat.log 2 (X + 2)) ^ f) * s.card ∧
      let b := (s.card / 2) / (w + 1)
      ∀ a ∈ s, ∀ i : ℕ, i < w → ∀ p : ℕ, p.Prime → 2 < p →
        p ∣ a + i → p ≤ (a + i) / p →
        (¬ ∃ k : ℕ, ((X + w) / p ^ (k + 1) + 1) * ((p + 1) / 2) ^ k ≤
          b / (p + 1) - b / (p + 2)) →
        ∃ d ∈ Nat.digits p (a + i), p ≤ 2 * d

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2.H2 := by
  intro hrough hretention w
  unfold H1 at hrough
  unfold H2 at hretention
  obtain ⟨e, D, hD, hscales⟩ := hrough w
  obtain ⟨f, E, N, hE, hret⟩ := hretention w e D
  refine ⟨e + f, 2 * D * E, by positivity, ?_⟩
  intro B
  obtain ⟨X, hNX, hX⟩ := hscales (max B N)
  have hBX : B ≤ X := (le_max_left B N).trans hNX
  obtain ⟨s, hsu, hsc, hdigits⟩ := hret X ((le_max_right B N).trans hNX) hX
  let L := Nat.log 2 (X + 2)
  let u := (range X).filter (fun a => 0 < a ∧ ∀ i : ℕ, i < w →
    ∀ p : ℕ, p.Prime → 2 < p → p ∣ a + i →
      (a + i) / p < p → p ≤ 2 * ((a + i) / p))
  let C := E * L ^ f
  let b := (s.card / 2) / (w + 1)
  change s ⊆ u at hsu
  change u.card ≤ C * s.card at hsc
  have hsX : s ⊆ range X := by
    intro a ha
    exact (mem_filter.mp (hsu ha)).1
  obtain ⟨t, hts, htcard, htDigits⟩ := sift_windows X w b s hsX
  have hbudget : w * b ≤ s.card / 2 := by
    calc
      w * b ≤ (w + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ w)
      _ = b * (w + 1) := Nat.mul_comm _ _
      _ ≤ s.card / 2 := Nat.div_mul_le_self _ _
  have hhalf : s.card ≤ 2 * t.card := by omega
  refine ⟨X, hBX, t, ?_, ?_, ?_⟩
  · intro a ha
    exact hsX (hts ha)
  · calc
      X < (D * L ^ e) * u.card := hX
      _ ≤ (D * L ^ e) * (C * s.card) := Nat.mul_le_mul_left _ hsc
      _ ≤ (D * L ^ e) * (C * (2 * t.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hhalf)
      _ = _ := by
        change (D * L ^ e) * ((E * L ^ f) * (2 * t.card)) =
          ((2 * D * E) * L ^ (e + f)) * t.card
        rw [pow_add]
        ring
  · intro a ha
    obtain ⟨_, ha0, hcofactor⟩ := mem_filter.mp (hsu (hts ha))
    refine ⟨ha0, ?_⟩
    intro m ham hmaw p hp hp2 hpdiv
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = a + i := ⟨m - a, by omega⟩
    have hi : i < w := by omega
    have hm0 : 0 < a + i := by omega
    by_cases hpq : p ≤ (a + i) / p
    · by_cases hk : ∃ k : ℕ, ((X + w) / p ^ (k + 1) + 1) * ((p + 1) / 2) ^ k ≤
          b / (p + 1) - b / (p + 2)
      · have haX := mem_range.mp (hsX (hts ha))
        have hpLe := Nat.le_of_dvd hm0 hpdiv
        exact htDigits a ha i hi p hp2 (by omega) hpdiv hk
      · exact hdigits a (hts ha) i hi p hp hp2 hpdiv hpq hk
    · have hqp : (a + i) / p < p := lt_of_not_ge hpq
      have hq := hcofactor i hi p hp hp2 hpdiv hqp
      have hq0 : (a + i) / p ≠ 0 := by omega
      have hdq : (a + i) / p ∈ Nat.digits p ((a + i) / p) := by
        rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) hq0,
          Nat.mod_eq_of_lt hqp] <;> simp
      refine ⟨(a + i) / p, ?_, hq⟩
      rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) (Nat.ne_of_gt hm0)]
      exact List.mem_cons_of_mem _ hdq

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2_H2_R1
