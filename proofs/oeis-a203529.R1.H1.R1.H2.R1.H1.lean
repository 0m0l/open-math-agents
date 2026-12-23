import OMAReductions.R_oeis_a203529_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a203529.R1.H1.R1.H2.R1.H1`

Computes the exact number of pairs `(x, y)` in `{1, ..., m}^2` with `y < x` and `d ∣ y + x`
for every even modulus `d = 2 * h` (`h ≥ 1`, in particular `d = 2 ^ r` for `r ≥ 4`) by induction
on `m`, bijecting the `x = m + 1` slice with an explicit interval of multiples of `d`.
-/

open Finset

private lemma count_dvd_row (m h : ℕ) (hh : 1 ≤ h) :
    ((Icc 1 m).filter (fun y => (2 * h) ∣ y + (m + 1))).card =
      if (m + 1) % (2 * h) = 0 then (m + 1) / (2 * h) - 1
      else if (m + 1) % (2 * h) ≤ h then (m + 1) / (2 * h)
      else (m + 1) / (2 * h) + 1 := by
  set d := 2 * h
  set a := m + 1
  set q := a / d
  set rem := a % d
  have hd : 2 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hdiv_mod : d * q + rem = a := Nat.div_add_mod a d
  have hrem_lt : rem < d := Nat.mod_lt a hd_pos
  set hi := if rem = 0 then 2 * q - 1 else if rem ≤ h then 2 * q else 2 * q + 1
  have hbij : ((Icc 1 m).filter (fun y => d ∣ y + a)).card = (Icc (q + 1) hi).card := by
    refine Finset.card_bij (fun y _ => (y + a) / d) ?_ ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_Icc] at hy ⊢
      obtain ⟨⟨hy1, hym⟩, ⟨t, ht⟩⟩ := hy
      have hdiv : (y + a) / d = t := by
        rw [ht, Nat.mul_div_right _ hd_pos]
      rw [hdiv]
      constructor
      · by_contra hlt
        have htle : t ≤ q := by omega
        have hmul : d * t ≤ d * q := Nat.mul_le_mul_left d htle
        omega
      · dsimp only [hi]
        split_ifs with h0 hle
        · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun hqz => by
            rw [hqz, mul_zero, h0, add_zero] at hdiv_mod; omega)
          by_contra hgt
          have htge : 2 * q ≤ t := by omega
          have hmul : d * (2 * q) ≤ d * t := Nat.mul_le_mul_left d htge
          have h2q : d * (2 * q) = 2 * (d * q) := by ring
          omega
        · by_contra hgt
          have htge : 2 * q + 1 ≤ t := by omega
          have hmul : d * (2 * q + 1) ≤ d * t := Nat.mul_le_mul_left d htge
          have h2q : d * (2 * q + 1) = 2 * (d * q) + d := by ring
          omega
        · by_contra hgt
          have htge : 2 * q + 2 ≤ t := by omega
          have hmul : d * (2 * q + 2) ≤ d * t := Nat.mul_le_mul_left d htge
          have h2q : d * (2 * q + 2) = 2 * (d * q) + 2 * d := by ring
          omega
    · intro y₁ hy₁ y₂ hy₂ hEq
      simp only [mem_filter] at hy₁ hy₂
      have h1 := Nat.div_mul_cancel hy₁.2
      have h2 := Nat.div_mul_cancel hy₂.2
      rw [hEq] at h1
      omega
    · intro t ht
      simp only [mem_Icc] at ht
      have ht_lo : d * (q + 1) ≤ d * t := Nat.mul_le_mul_left d ht.1
      have hq1 : d * (q + 1) = d * q + d := by ring
      have ha_lt : a < d * t := by omega
      have hhi_bound : d * t ≤ 2 * a - 1 := by
        have ht_hi : d * t ≤ d * hi := Nat.mul_le_mul_left d ht.2
        dsimp only [hi] at ht_hi
        split_ifs at ht_hi with h0 hle
        · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun hqz => by
            rw [hqz, mul_zero, h0, add_zero] at hdiv_mod; omega)
          have h2q : d * (2 * q - 1) + d = 2 * (d * q) := by
            rw [← Nat.mul_add_one]
            have : 2 * q - 1 + 1 = 2 * q := by omega
            rw [this]; ring
          omega
        · have h2q : d * (2 * q) = 2 * (d * q) := by ring
          omega
        · have h2q : d * (2 * q + 1) = 2 * (d * q) + d := by ring
          omega
      refine ⟨d * t - a, ?_, ?_⟩
      · simp only [mem_filter, mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ⟨t, by omega⟩⟩
      · have heq : d * t - a + a = d * t := by omega
        rw [heq, Nat.mul_div_right _ hd_pos]
  rw [hbij, Nat.card_Icc]
  dsimp only [hi]
  split_ifs with h0 hle
  · have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (fun hqz => by
      rw [hqz, mul_zero, h0, add_zero] at hdiv_mod; omega)
    omega
  · omega
  · omega

private lemma card_pairs_even (m h : ℕ) (hh : 1 ≤ h) :
    ((Icc 1 m ×ˢ Icc 1 m).filter fun z => z.2 < z.1 ∧ (2 * h) ∣ z.2 + z.1).card =
      (∑ j ∈ range m, j / (2 * h)) + (h - 1) * (m / (2 * h)) + (m % (2 * h) - h) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hd_pos : 0 < 2 * h := by omega
    let P (k : ℕ) : Finset (ℕ × ℕ) :=
      (Icc 1 k ×ˢ Icc 1 k).filter fun z => z.2 < z.1 ∧ (2 * h) ∣ z.2 + z.1
    let R : Finset (ℕ × ℕ) :=
      ((Icc 1 m).filter fun y => (2 * h) ∣ y + (m + 1)).image (fun y => (m + 1, y))
    have hsplit : P (m + 1) = P m ∪ R := by
      ext ⟨x, y⟩
      simp only [P, R, mem_union, mem_filter, mem_product, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨⟨hx1, hxm⟩, ⟨hy1, hym⟩⟩, hlt, hdvd⟩
        by_cases hx : x = m + 1
        · subst hx
          right
          exact ⟨y, ⟨⟨hy1, by omega⟩, hdvd⟩, rfl⟩
        · left
          exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩, hlt, hdvd⟩
      · rintro (⟨⟨⟨hx1, hxm⟩, ⟨hy1, hym⟩⟩, hlt, hdvd⟩ | ⟨y', ⟨⟨hy1, hym⟩, hdvd⟩, hEq⟩)
        · exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩, hlt, hdvd⟩
        · injection hEq with h1 h2
          subst h1; subst h2
          exact ⟨⟨⟨by omega, le_rfl⟩, ⟨hy1, by omega⟩⟩, by omega, hdvd⟩
    have hdisj : Disjoint (P m) R := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [P, mem_filter, mem_product, mem_Icc] at hz1
      simp only [R, mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      omega
    have hR_card : R.card = ((Icc 1 m).filter fun y => (2 * h) ∣ y + (m + 1)).card := by
      refine Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2)
    have hP_card : (P (m + 1)).card = (P m).card + R.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    change (P (m + 1)).card = _
    rw [hP_card, ih, hR_card, count_dvd_row m h hh, Finset.sum_range_succ]
    have hrem_lt : m % (2 * h) < 2 * h := Nat.mod_lt m hd_pos
    have hdiv_mod := Nat.div_add_mod m (2 * h)
    by_cases hlast : m % (2 * h) + 1 = 2 * h
    · have hdiv_s : (m + 1) / (2 * h) = m / (2 * h) + 1 := by
        have heq : m + 1 = (2 * h) * (m / (2 * h) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq, Nat.mul_div_right _ hd_pos]
      have hmod_s : (m + 1) % (2 * h) = 0 := by
        have heq : m + 1 = (2 * h) * (m / (2 * h) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [heq, Nat.mul_mod_right]
      rw [hdiv_s, hmod_s]
      simp only [↓reduceIte]
      have hmul : (h - 1) * (m / (2 * h) + 1) = (h - 1) * (m / (2 * h)) + (h - 1) := by ring
      have hm_sub : m % (2 * h) - h = h - 1 := by omega
      have h0_sub : 0 - h = 0 := Nat.zero_sub h
      have h1_sub : m / (2 * h) + 1 - 1 = m / (2 * h) := Nat.add_sub_cancel _ 1
      rw [hmul, hm_sub, h0_sub, h1_sub]
      ring
    · have hrem_s_lt : m % (2 * h) + 1 < 2 * h := by omega
      have hdiv_s : (m + 1) / (2 * h) = m / (2 * h) := by
        have heq : m + 1 = (2 * h) * (m / (2 * h)) + (m % (2 * h) + 1) := by omega
        rw [heq, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hrem_s_lt, add_zero]
      have hmod_s : (m + 1) % (2 * h) = m % (2 * h) + 1 := by
        have heq : m + 1 = (2 * h) * (m / (2 * h)) + (m % (2 * h) + 1) := by omega
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_s_lt]
      rw [hdiv_s, hmod_s]
      have hne0 : m % (2 * h) + 1 ≠ 0 := by omega
      rw [if_neg hne0]
      split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a203529_R1_H1_R1_H2_R1.H1 := by
  intro m r hr
  have hr1 : 1 ≤ r := by omega
  let h := 2 ^ (r - 1)
  have hh : 1 ≤ h := Nat.one_le_pow _ _ (by decide)
  have hd_eq : 2 ^ r = 2 * h := by
    dsimp only [h]
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hr1]
  have hh_eq : 2 ^ r / 2 = h := by
    rw [hd_eq, Nat.mul_div_right _ (by decide : 0 < 2)]
  dsimp only
  rw [hh_eq, hd_eq]
  exact card_pairs_even m h hh
