import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1

/-! Finite transversal reduction via seven-edge pigeonhole. -/

open Finset

private lemma two_of_three_eq {V : Type} [DecidableEq V] {T : Finset V} (hT : T.card ≤ 2)
    {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    a = b ∨ a = c ∨ b = c := by
  by_contra! h
  have hsub : {a, b, c} ⊆ T := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [card_insert_of_notMem, card_pair h.2.2]
    simp [h.1, h.2.1]
  have := (card_le_card hsub).trans hT
  omega

private lemma pair_contradict {V : Type} [DecidableEq V] {T : Finset V} (hT : T.card ≤ 2)
    {A B C D f : Finset V} {p u v z : V}
    (hp : p ∈ T) (hpA : p ∈ A) (hpB : p ∈ B)
    (hu : u ∈ T) (huC : u ∈ C)
    (hv : v ∈ T) (hvD : v ∈ D)
    (hz : z ∈ T) (hzf : z ∈ f)
    (hABC : ∀ x, ¬ (x ∈ A ∧ x ∈ B ∧ x ∈ C))
    (hABD : ∀ x, ¬ (x ∈ A ∧ x ∈ B ∧ x ∈ D))
    (hf : ∀ x ∈ (A ∩ B) ∪ (C ∩ D), x ∉ f) : False := by
  rcases two_of_three_eq hT hp hu hv with hpu | hpv | huv
  · exact hABC p ⟨hpA, hpB, hpu.symm ▸ huC⟩
  · exact hABD p ⟨hpA, hpB, hpv.symm ▸ hvD⟩
  · rcases two_of_three_eq hT hp hu hz with hpu' | hpz | huz
    · exact hABC p ⟨hpA, hpB, hpu'.symm ▸ huC⟩
    · exact hf z (mem_union_left _ (mem_inter.mpr ⟨hpz ▸ hpA, hpz ▸ hpB⟩)) hzf
    · exact hf z (mem_union_right _ (mem_inter.mpr ⟨huz ▸ huC, (huv.symm.trans huz) ▸ hvD⟩)) hzf

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1.H2 := by
  intro V _ G q d h7 hnbhd
  by_contra hbad
  have hmiss : ∀ T : Finset V, T.card ≤ 3 * (q + d) → ∃ e ∈ G, ∀ x ∈ T, x ∉ e := by
    intro T hT
    by_contra! hall
    exact hbad ⟨T, hT, hall⟩
  have hS_ex : ∀ a : Finset V, ∃ Sa : Finset V,
      Sa.card ≤ d ∧ (a ∈ G → ∀ e ∈ G, q < (a ∩ e).card → ∃ x ∈ Sa, x ∈ e) := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨Sa, hSa, hit⟩ := hnbhd a ha
      exact ⟨Sa, hSa, fun _ e he hq => hit e ⟨he, hq⟩⟩
    · exact ⟨∅, by simp, fun ha' => absurd ha' ha⟩
  choose S hS_card hS_hit using hS_ex
  have hov : ∀ a ∈ G, ∀ e ∈ G, (∀ x ∈ S a, x ∉ e) → (a ∩ e).card ≤ q := by
    intro a ha e he hmissS
    by_contra! hlt
    obtain ⟨x, hxS, hxe⟩ := hS_hit a ha e he hlt
    exact hmissS x hxS hxe
  obtain ⟨e1, he1, _⟩ := hmiss ∅ (by simp)
  obtain ⟨e2, he2, hm2⟩ := hmiss (S e1) (by have := hS_card e1; omega)
  have h12 : (e1 ∩ e2).card ≤ q := hov e1 he1 e2 he2 hm2
  have hT3 : (S e1 ∪ S e2 ∪ (e1 ∩ e2)).card ≤ 3 * (q + d) := by
    have := card_union_le (S e1 ∪ S e2) (e1 ∩ e2)
    have := card_union_le (S e1) (S e2)
    have := hS_card e1; have := hS_card e2
    omega
  obtain ⟨e3, he3, hm3⟩ := hmiss (S e1 ∪ S e2 ∪ (e1 ∩ e2)) hT3
  have hm3_1 : ∀ x ∈ S e1, x ∉ e3 := fun x hx => hm3 x (mem_union_left _ (mem_union_left _ hx))
  have hm3_2 : ∀ x ∈ S e2, x ∉ e3 := fun x hx => hm3 x (mem_union_left _ (mem_union_right _ hx))
  have hm3_12 : ∀ x ∈ e1 ∩ e2, x ∉ e3 := fun x hx => hm3 x (mem_union_right _ hx)
  have h13 : (e1 ∩ e3).card ≤ q := hov e1 he1 e3 he3 hm3_1
  have h23 : (e2 ∩ e3).card ≤ q := hov e2 he2 e3 he3 hm3_2
  have hT4 : (S e1 ∪ S e2 ∪ S e3 ∪ (e1 ∩ e2) ∪ (e1 ∩ e3) ∪ (e2 ∩ e3)).card ≤ 3 * (q + d) := by
    have := card_union_le (S e1 ∪ S e2 ∪ S e3 ∪ (e1 ∩ e2) ∪ (e1 ∩ e3)) (e2 ∩ e3)
    have := card_union_le (S e1 ∪ S e2 ∪ S e3 ∪ (e1 ∩ e2)) (e1 ∩ e3)
    have := card_union_le (S e1 ∪ S e2 ∪ S e3) (e1 ∩ e2)
    have := card_union_le (S e1 ∪ S e2) (S e3)
    have := card_union_le (S e1) (S e2)
    have := hS_card e1; have := hS_card e2; have := hS_card e3
    omega
  obtain ⟨e4, he4, hm4⟩ := hmiss _ hT4
  have hm4_1 : ∀ x ∈ S e1, x ∉ e4 := fun x hx => hm4 x (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hx)))))
  have hm4_2 : ∀ x ∈ S e2, x ∉ e4 := fun x hx => hm4 x (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hx)))))
  have hm4_3 : ∀ x ∈ S e3, x ∉ e4 := fun x hx => hm4 x (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hx))))
  have hm4_12 : ∀ x ∈ e1 ∩ e2, x ∉ e4 := fun x hx => hm4 x (mem_union_left _ (mem_union_left _ (mem_union_right _ hx)))
  have hm4_13 : ∀ x ∈ e1 ∩ e3, x ∉ e4 := fun x hx => hm4 x (mem_union_left _ (mem_union_right _ hx))
  have hm4_23 : ∀ x ∈ e2 ∩ e3, x ∉ e4 := fun x hx => hm4 x (mem_union_right _ hx)
  have h14 : (e1 ∩ e4).card ≤ q := hov e1 he1 e4 he4 hm4_1
  have h24 : (e2 ∩ e4).card ≤ q := hov e2 he2 e4 he4 hm4_2
  have h34 : (e3 ∩ e4).card ≤ q := hov e3 he3 e4 he4 hm4_3
  obtain ⟨f1, hf1, hmf1⟩ := hmiss ((e1 ∩ e2) ∪ (e3 ∩ e4)) (by have := card_union_le (e1 ∩ e2) (e3 ∩ e4); omega)
  obtain ⟨f2, hf2, hmf2⟩ := hmiss ((e1 ∩ e3) ∪ (e2 ∩ e4)) (by have := card_union_le (e1 ∩ e3) (e2 ∩ e4); omega)
  obtain ⟨f3, hf3, hmf3⟩ := hmiss ((e1 ∩ e4) ∪ (e2 ∩ e3)) (by have := card_union_le (e1 ∩ e4) (e2 ∩ e3); omega)
  let E : Finset (Finset V) := {e1, e2, e3, e4, f1, f2, f3}
  have hEG : E ⊆ G := by
    intro e he
    simp only [E, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hE7 : E.card ≤ 7 := by
    iterate 6 (refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    simp
  obtain ⟨T, hT, hit⟩ := h7 E hEG hE7
  obtain ⟨a1, ha1, ha1e⟩ := hit e1 (by simp [E])
  obtain ⟨a2, ha2, ha2e⟩ := hit e2 (by simp [E])
  obtain ⟨a3, ha3, ha3e⟩ := hit e3 (by simp [E])
  obtain ⟨a4, ha4, ha4e⟩ := hit e4 (by simp [E])
  obtain ⟨z1, hz1, hz1f⟩ := hit f1 (by simp [E])
  obtain ⟨z2, hz2, hz2f⟩ := hit f2 (by simp [E])
  obtain ⟨z3, hz3, hz3f⟩ := hit f3 (by simp [E])
  have no123 : ∀ x, ¬ (x ∈ e1 ∧ x ∈ e2 ∧ x ∈ e3) := fun x ⟨h1, h2, h3⟩ => hm3_12 x (mem_inter.mpr ⟨h1, h2⟩) h3
  have no124 : ∀ x, ¬ (x ∈ e1 ∧ x ∈ e2 ∧ x ∈ e4) := fun x ⟨h1, h2, h4⟩ => hm4_12 x (mem_inter.mpr ⟨h1, h2⟩) h4
  have no134 : ∀ x, ¬ (x ∈ e1 ∧ x ∈ e3 ∧ x ∈ e4) := fun x ⟨h1, h3, h4⟩ => hm4_13 x (mem_inter.mpr ⟨h1, h3⟩) h4
  have no234 : ∀ x, ¬ (x ∈ e2 ∧ x ∈ e3 ∧ x ∈ e4) := fun x ⟨h2, h3, h4⟩ => hm4_23 x (mem_inter.mpr ⟨h2, h3⟩) h4
  rcases two_of_three_eq hT ha1 ha2 ha3 with h12eq | h13eq | h23eq
  · exact pair_contradict hT ha1 ha1e (h12eq.symm ▸ ha2e) ha3 ha3e ha4 ha4e hz1 hz1f no123 no124 hmf1
  · exact pair_contradict hT ha1 ha1e (h13eq.symm ▸ ha3e) ha2 ha2e ha4 ha4e hz2 hz2f
      (fun x ⟨h1, h3, h2⟩ => no123 x ⟨h1, h2, h3⟩) no134 hmf2
  · exact pair_contradict hT ha2 ha2e (h23eq.symm ▸ ha3e) ha1 ha1e ha4 ha4e hz3 hz3f
      (fun x ⟨h2, h3, h1⟩ => no123 x ⟨h1, h2, h3⟩) no234 (fun x hx => hmf3 x (mem_union.mpr (mem_union.mp hx).symm))
