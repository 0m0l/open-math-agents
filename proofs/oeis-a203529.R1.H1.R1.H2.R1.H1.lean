import OMAReductions.R_oeis_a203529_R1_H1_R1_H2_R1
open Finset

theorem a203_row (d m : ℕ) :
    ((Icc 1 m).filter fun b => d ∣ b + (m+1)).card = (2*m+1)/d - (m+1)/d := by
  have h1 : ((Icc 1 m).filter fun b => d ∣ b + (m+1)).card
      = ((Ioc (m+1) (2*m+1)).filter fun x => d ∣ x).card := by
    have : (Ioc (m+1) (2*m+1)).filter (fun x => d ∣ x)
        = ((Icc 1 m).filter fun b => d ∣ b + (m+1)).image (· + (m+1)) := by
      ext x; simp only [mem_filter, mem_Ioc, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨x - (m+1), ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
      · rintro ⟨b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (add_left_injective _)]
  rw [h1]
  have hu : Ioc 0 (2*m+1) = Ioc 0 (m+1) ∪ Ioc (m+1) (2*m+1) :=
    (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  have hdis : Disjoint (Ioc 0 (m+1)) (Ioc (m+1) (2*m+1)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hc := Nat.Ioc_filter_dvd_card_eq_div (2*m+1) d
  have hc2 := Nat.Ioc_filter_dvd_card_eq_div (m+1) d
  rw [hu, filter_union, card_union_of_disjoint (disjoint_filter_filter hdis)] at hc
  omega

theorem a203_step (d m : ℕ) :
    ((Icc 1 (m+1) ×ˢ Icc 1 (m+1)).filter fun z : ℕ × ℕ => z.2 < z.1 ∧ d ∣ z.2 + z.1).card
    = ((Icc 1 m ×ˢ Icc 1 m).filter fun z : ℕ × ℕ => z.2 < z.1 ∧ d ∣ z.2 + z.1).card
      + ((Icc 1 m).filter fun b => d ∣ b + (m+1)).card := by
  have : ((Icc 1 (m+1) ×ˢ Icc 1 (m+1)).filter fun z : ℕ × ℕ => z.2 < z.1 ∧ d ∣ z.2 + z.1)
      = ((Icc 1 m ×ˢ Icc 1 m).filter fun z : ℕ × ℕ => z.2 < z.1 ∧ d ∣ z.2 + z.1) ∪
        ((Icc 1 m).filter fun b => d ∣ b + (m+1)).image (fun b => (m+1, b)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product, mem_Icc, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      by_cases hx : x = m+1
      · subst hx; exact Or.inr ⟨y, ⟨⟨h3, by omega⟩, h6⟩, rfl, rfl⟩
      · exact Or.inl ⟨⟨⟨h1, by omega⟩, h3, by omega⟩, h5, h6⟩
    · rintro (⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ | ⟨b, ⟨⟨h1, h2⟩, h3⟩, rfl, rfl⟩)
      · exact ⟨⟨⟨h1, by omega⟩, h3, by omega⟩, h5, h6⟩
      · exact ⟨⟨⟨by omega, le_rfl⟩, h1, by omega⟩, by omega, h3⟩
  rw [this, card_union_of_disjoint, card_image_of_injective]
  · intro a b h; simpa using h
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [mem_filter, mem_product, mem_Icc, mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨b, _, rfl, rfl⟩ := h2
    omega

theorem a203_arith (r m d : ℕ) (hr : 4 ≤ r) (hdr : d = 2 ^ r) :
    m / d + (d/2 - 1) * ((m+1)/d) + ((m+1) % d - d/2)
      = (d/2 - 1) * (m/d) + (m % d - d/2) + ((2*m+1)/d - (m+1)/d) := by
  obtain ⟨h, hh⟩ : ∃ h, d = 2 * h ∧ 8 ≤ h := ⟨2^(r-1), by
    refine ⟨?_, ?_⟩
    · rw [hdr, ← pow_succ']; congr 1; omega
    · calc 8 = 2^3 := by norm_num
        _ ≤ 2^(r-1) := Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  obtain ⟨hd, h8⟩ := hh
  have hdpos : 0 < d := by omega
  have hd2 : d / 2 = h := by omega
  rw [hd2]
  set q := m / d with hq
  set t := m % d with ht
  have hm : m = d * q + t := (Nat.div_add_mod m d).symm
  have htd : t < d := Nat.mod_lt _ hdpos
  by_cases hc : t + 1 < d
  · have e1 : (m+1)/d = q := by
      rw [hm, show d*q+t+1 = d*q+(t+1) by ring, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hc]; simp
    have e2 : (m+1)%d = t+1 := by
      rw [hm, show d*q+t+1 = d*q+(t+1) by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
    have e3 : (2*m+1)/d = 2*q + (2*t+1)/d := by
      rw [hm, show 2*(d*q+t)+1 = d*(2*q)+(2*t+1) by ring, Nat.mul_add_div hdpos]
    rw [e1, e2, e3]
    by_cases ht2 : 2*t+1 < d
    · rw [Nat.div_eq_of_lt ht2]; omega
    · have : (2*t+1)/d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]; omega
  · have htt : t = d - 1 := by omega
    have e1 : (m+1)/d = q+1 := by
      rw [hm, show d*q+t+1 = d*(q+1) by rw [htt]; zify [show 1 ≤ d by omega]; ring, Nat.mul_div_cancel_left _ hdpos]
    have e2 : (m+1)%d = 0 := by
      rw [hm, show d*q+t+1 = d*(q+1) by rw [htt]; zify [show 1 ≤ d by omega]; ring, Nat.mul_mod_right]
    have e3 : (2*m+1)/d = 2*q+1 := by
      rw [hm, show 2*(d*q+t)+1 = d*(2*q+1) + (d-1) by rw [htt]; zify [show 1 ≤ d by omega]; ring,
        Nat.mul_add_div hdpos, Nat.div_eq_of_lt (by omega)]
    rw [e1, e2, e3, mul_add, mul_one]
    omega

theorem a203_H1 : ∀ m r : ℕ, 4 ≤ r →
    let d := 2 ^ r
    let u := Icc 1 m
    ((u ×ˢ u).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1).card =
      (∑ j ∈ range m, j / d) + (d / 2 - 1) * (m / d) + (m % d - d / 2) := by
  intro m r hr d u
  induction m with
  | zero => simp [u]
  | succ m ih =>
    have ha := a203_arith r m d hr rfl
    simp only [u] at ih ⊢
    rw [a203_step, ih, a203_row, sum_range_succ]
    have : (m+1)/d ≤ (2*m+1)/d := Nat.div_le_div_right (by omega)
    omega

theorem OMA.solution : OMA.R_oeis_a203529_R1_H1_R1_H2_R1.H1 := a203_H1
