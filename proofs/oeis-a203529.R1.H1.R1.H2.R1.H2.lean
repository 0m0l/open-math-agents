import OMAReductions.R_oeis_a203529_R1_H1_R1_H2_R1
open Finset

theorem a203b_pt (d m p : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 m).filter fun x => d ∣ x + p).card = m/d + if d - p%d ≤ m%d then 1 else 0 := by
  have h1 : ((Icc 1 m).filter fun x => d ∣ x + p).card
      = ((Ioc p (m+p)).filter fun x => d ∣ x).card := by
    have : (Ioc p (m+p)).filter (fun x => d ∣ x)
        = ((Icc 1 m).filter fun x => d ∣ x + p).image (· + p) := by
      ext x; simp only [mem_filter, mem_Ioc, mem_image, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨x - p, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩, by omega⟩
      · rintro ⟨b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, h3⟩
    rw [this, card_image_of_injective _ (add_left_injective _)]
  rw [h1]
  have hu : Ioc 0 (m+p) = Ioc 0 p ∪ Ioc p (m+p) :=
    (Ioc_union_Ioc_eq_Ioc (by omega) (by omega)).symm
  have hdis : Disjoint (Ioc 0 p) (Ioc p (m+p)) := Ioc_disjoint_Ioc_of_le le_rfl
  have hc := Nat.Ioc_filter_dvd_card_eq_div (m+p) d
  have hc2 := Nat.Ioc_filter_dvd_card_eq_div p d
  rw [hu, filter_union, card_union_of_disjoint (disjoint_filter_filter hdis)] at hc
  have ha := Nat.add_div (a := m) (b := p) (c := d) (by omega)
  have hpm : p % d < d := Nat.mod_lt _ (by omega)
  by_cases hc3 : d ≤ m % d + p % d
  · rw [if_pos hc3] at ha; rw [if_pos (by omega)]; omega
  · rw [if_neg hc3] at ha; rw [if_neg (by omega)]; omega

theorem a203b_H2 : ∀ m d : ℕ, 1 ≤ d → ∀ s : Finset ℕ, s ⊆ Icc 1 m →
    let u := Icc 1 m
    let E := (u ×ˢ u).filter fun z => z.2 < z.1 ∧ d ∣ z.2 + z.1
    (E.filter (fun z => z.1 ∈ s)).card + (E.filter (fun z => z.2 ∈ s)).card ≤
      m / d * s.card + (s.filter fun p => d - p % d ≤ m % d).card := by
  intro m d hd s _ u E
  have hp : ∀ p, (E.filter (fun z => z.1 = p)).card + (E.filter (fun z => z.2 = p)).card ≤
      m/d + if d - p%d ≤ m%d then 1 else 0 := by
    intro p
    rw [← a203b_pt d m p hd]
    have hA : (E.filter (fun z => z.1 = p)).card ≤ ((Icc 1 m).filter fun x => x < p ∧ d ∣ x + p).card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨x, y⟩ hz
        simp only [E, u, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hz ⊢
        rcases hz with ⟨⟨⟨⟨a1, a2⟩, b1, b2⟩, h5, h6⟩, rfl⟩
        exact ⟨⟨b1, b2⟩, h5, h6⟩
      · intro a ha b hb h
        simp only [E, coe_filter, Set.mem_ofPred_eq, mem_filter] at ha hb
        exact Prod.ext (ha.2.trans hb.2.symm) h
    have hB : (E.filter (fun z => z.2 = p)).card ≤ ((Icc 1 m).filter fun x => p < x ∧ d ∣ x + p).card := by
      apply card_le_card_of_injOn Prod.fst
      · rintro ⟨x, y⟩ hz
        simp only [E, u, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_Icc] at hz ⊢
        rcases hz with ⟨⟨⟨⟨a1, a2⟩, b1, b2⟩, h5, h6⟩, rfl⟩
        exact ⟨⟨a1, a2⟩, h5, by rwa [Nat.add_comm]⟩
      · intro a ha b hb h
        simp only [E, coe_filter, Set.mem_ofPred_eq, mem_filter] at ha hb
        exact Prod.ext h (ha.2.trans hb.2.symm)
    have hU : ((Icc 1 m).filter fun x => x < p ∧ d ∣ x + p) ∪ ((Icc 1 m).filter fun x => p < x ∧ d ∣ x + p)
        ⊆ (Icc 1 m).filter fun x => d ∣ x + p := by
      intro x hx; simp only [mem_union, mem_filter] at hx ⊢; tauto
    have hD : Disjoint ((Icc 1 m).filter fun x => x < p ∧ d ∣ x + p) ((Icc 1 m).filter fun x => p < x ∧ d ∣ x + p) := by
      rw [disjoint_left]; intro x h1 h2; simp only [mem_filter] at h1 h2; omega
    have := card_le_card hU
    rw [card_union_of_disjoint hD] at this
    omega
  have hf1 : (E.filter (fun z => z.1 ∈ s)).card = ∑ p ∈ s, (E.filter (fun z => z.1 = p)).card := by
    have key := card_eq_sum_card_fiberwise (s := E.filter (fun z => z.1 ∈ s)) (t := s) (f := Prod.fst)
      (fun z hz => (mem_filter.mp hz).2)
    rw [key]
    refine sum_congr rfl fun p hp => ?_
    rw [filter_filter]; congr 1; apply filter_congr; intro z _; constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hp, h⟩
  have hf2 : (E.filter (fun z => z.2 ∈ s)).card = ∑ p ∈ s, (E.filter (fun z => z.2 = p)).card := by
    have key := card_eq_sum_card_fiberwise (s := E.filter (fun z => z.2 ∈ s)) (t := s) (f := Prod.snd)
      (fun z hz => (mem_filter.mp hz).2)
    rw [key]
    refine sum_congr rfl fun p hp => ?_
    rw [filter_filter]; congr 1; apply filter_congr; intro z _; constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hp, h⟩
  rw [hf1, hf2, ← sum_add_distrib]
  calc ∑ p ∈ s, ((E.filter (fun z => z.1 = p)).card + (E.filter (fun z => z.2 = p)).card)
      ≤ ∑ p ∈ s, (m/d + if d - p%d ≤ m%d then 1 else 0) := sum_le_sum fun p _ => hp p
    _ = m / d * s.card + (s.filter fun p => d - p % d ≤ m % d).card := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id, mul_comm]

theorem OMA.solution : OMA.R_oeis_a203529_R1_H1_R1_H2_R1.H2 := a203b_H2
