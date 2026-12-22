import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2

/-!
# Proof of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R2.H1`

Six large lines that are not 5-colorable must pairwise intersect.
Using the 55-line pair budget and full 13-point support, the degree-excess
inequality `(d(p) - 1) + (6 - d(p)) * d(p) <= 8` forces a universal center `p`
with `d(p) = 6` and six 3-point lines partitioning `Fin 13 \ {p}`.
Coloring every block `a` by `sum_{x in a \ {p}} phi(x)` in `Fin 13` (where
`phi` sends `p` to `0` and the six pairs to `{2i+1, 2i+2}`) yields a proper
13-coloring immediately.
-/

namespace E19N13H4H1

open Finset
open scoped Classical

private lemma pairwise_inter_of_card6_not5
    (L3 : Finset (Finset (Fin 13)))
    (hcard : L3.card = 6)
    (hno5 : ¬ ∃ c3 : ↑L3 → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).Nonempty := by
  intro a ha b hb hab
  by_contra hdisj
  let Rest : Finset (Finset (Fin 13)) := (L3.erase a).erase b
  have hb_er : b ∈ L3.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hRest_card : Rest.card = 4 := by
    dsimp only [Rest]
    rw [card_erase_of_mem hb_er, card_erase_of_mem ha, hcard]
  let eqv : Rest ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRest_card])
  let c3 : ↑L3 → Fin 5 := fun x =>
    if hx : x.1 = a ∨ x.1 = b then (0 : Fin 5)
    else
      have hxR : x.1 ∈ Rest := mem_erase.mpr
        ⟨fun h => hx (Or.inr h), mem_erase.mpr ⟨fun h => hx (Or.inl h), x.2⟩⟩
      (eqv ⟨x.1, hxR⟩).succ
  apply hno5
  refine ⟨c3, fun A B hAB hmeet hceq => ?_⟩
  dsimp only [c3] at hceq
  by_cases hA : A.1 = a ∨ A.1 = b <;> by_cases hB : B.1 = a ∨ B.1 = b
  · rcases hA with hAa | hAb <;> rcases hB with hBa | hBb
    · exact hAB (Subtype.ext (hAa.trans hBa.symm))
    · exact hdisj (hAa ▸ hBb ▸ hmeet)
    · rw [Finset.inter_comm] at hmeet
      exact hdisj (hAb ▸ hBa ▸ hmeet)
    · exact hAB (Subtype.ext (hAb.trans hBb.symm))
  · rw [dif_pos hA, dif_neg hB] at hceq
    exact (Fin.succ_ne_zero _ hceq.symm).elim
  · rw [dif_neg hA, dif_pos hB] at hceq
    exact (Fin.succ_ne_zero _ hceq).elim
  · rw [dif_neg hA, dif_neg hB] at hceq
    have heq := eqv.injective (Fin.succ_injective _ hceq)
    exact hAB (Subtype.ext (congrArg (fun z : Rest => z.1) heq))

private lemma sum_card_L3_le_21
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hL3_card : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hle5 : ∀ b ∈ L, b.card ≤ 5) :
    ∑ a ∈ L.filter (fun b => 3 ≤ b.card), a.card ≤ 21 := by
  set L3 := L.filter (fun b => 3 ≤ b.card)
  set L2 := L.filter (fun b => b.card = 2)
  have hdeg_sum : ∑ v : Fin 13,
      ((L2.filter fun e => v ∈ e).card +
       ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1)) = 156 := by
    have hpt : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card +
        ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) = 12 := fun v =>
      E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
    simp [hpt]
  rw [Finset.sum_add_distrib] at hdeg_sum
  have hsum2 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card = 2 * L2.card := by
    have hrew : ∀ v : Fin 13,
        (L2.filter fun e => v ∈ e).card =
        ∑ e ∈ L2, if v ∈ e then 1 else 0 := fun v => by rw [Finset.card_filter]
    have h1 : ∑ v : Fin 13, (L2.filter fun e => v ∈ e).card =
        ∑ v : Fin 13, ∑ e ∈ L2, if v ∈ e then 1 else 0 := Finset.sum_congr rfl fun v _ => hrew v
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ L2, (∑ v : Fin 13, if v ∈ e then 1 else 0) = 2 := by
      intro e he
      rw [← Finset.card_filter]
      have hfe : (Finset.univ.filter fun v : Fin 13 => v ∈ e) = e := by ext v; simp
      rw [hfe]
      exact (Finset.mem_filter.mp he).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum3 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
      ∑ a ∈ L3, a.card * (a.card - 1) := by
    have h1 : ∑ v : Fin 13, ∑ a ∈ L3.filter (fun a => v ∈ a), (a.card - 1) =
        ∑ v : Fin 13, ∑ a ∈ L3, if v ∈ a then a.card - 1 else 0 :=
      Finset.sum_congr rfl fun v _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hfa : (Finset.univ.filter fun v : Fin 13 => v ∈ a) = a := by ext v; simp
    rw [hfa]
  have hL2_add_L3 : L2.card + L3.card = L.card := by
    have hdisj : Disjoint L2 L3 := by
      rw [Finset.disjoint_left]; intro a h2 h3
      have c2 := (Finset.mem_filter.mp h2).2
      have c3 := (Finset.mem_filter.mp h3).2
      omega
    have hunion : L2 ∪ L3 = L := by
      ext a; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha; have h2 := hsize a ha
        by_cases h3 : 3 ≤ a.card
        · exact Or.inr ⟨ha, h3⟩
        · exact Or.inl ⟨ha, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hquad_le : ∑ a ∈ L3, a.card * (a.card - 1) ≤ 58 := by
    rw [hsum2, hsum3] at hdeg_sum
    omega
  have hlin_bd : ∀ a ∈ L3, 6 * a.card ≤ a.card * (a.card - 1) + 12 := by
    intro a ha
    have h3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    have h5 : a.card ≤ 5 := hle5 a (Finset.mem_filter.mp ha).1
    rcases (show a.card = 3 ∨ a.card = 4 ∨ a.card = 5 by omega) with h | h | h <;> rw [h] <;> decide
  have hsum_bd : 6 * (∑ a ∈ L3, a.card) ≤ (∑ a ∈ L3, a.card * (a.card - 1)) + 72 := by
    calc 6 * (∑ a ∈ L3, a.card)
        = ∑ a ∈ L3, (6 * a.card) := by rw [Finset.mul_sum]
      _ ≤ ∑ a ∈ L3, (a.card * (a.card - 1) + 12) := Finset.sum_le_sum hlin_bd
      _ = (∑ a ∈ L3, a.card * (a.card - 1)) + ∑ _a ∈ L3, 12 := Finset.sum_add_distrib
      _ = (∑ a ∈ L3, a.card * (a.card - 1)) + 72 := by
            rw [Finset.sum_const, smul_eq_mul, hL3_card]
  omega

private lemma exists_center_of_card6
    (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_card : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hinter : ∀ a ∈ L.filter (fun b => 3 ≤ b.card),
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), a ≠ b → (a ∩ b).Nonempty)
    (hW13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    (hsum21 : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), a.card ≤ 21) :
    ∃ p : Fin 13, ∀ a ∈ L.filter (fun b => 3 ≤ b.card), p ∈ a := by
  set L3 := L.filter (fun b => 3 ≤ b.card)
  let d : Fin 13 → ℕ := fun v => (L3.filter (fun a => v ∈ a)).card
  have hW_univ : L3.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hW13)
  have hd_pos : ∀ v : Fin 13, 1 ≤ d v := by
    intro v
    have hv : v ∈ L3.biUnion id := hW_univ.symm ▸ Finset.mem_univ v
    obtain ⟨a, haL3, hva⟩ := Finset.mem_biUnion.mp hv
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haL3, hva⟩⟩
  have hsum_d : ∑ v : Fin 13, d v = ∑ a ∈ L3, a.card := by
    have h1 : ∑ v : Fin 13, d v = ∑ v : Fin 13, ∑ a ∈ L3, if v ∈ a then 1 else 0 :=
      Finset.sum_congr rfl fun v _ => by dsimp only [d]; rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.card_filter]
    have hfa : (Finset.univ.filter fun v : Fin 13 => v ∈ a) = a := by ext v; simp
    rw [hfa]
  have hsum_dm1 : ∑ v : Fin 13, (d v - 1) ≤ 8 := by
    have hadd : ∑ v : Fin 13, (d v - 1) + 13 = ∑ v : Fin 13, d v := by
      have : ∑ v : Fin 13, (d v - 1 + 1) = ∑ v : Fin 13, d v :=
        Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hd_pos v)
      rw [Finset.sum_add_distrib] at this
      simpa using this
    omega
  -- Pick two distinct blocks in L3; their intersection point p has d p >= 2.
  have htwo : 1 < L3.card := by omega
  obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨p, hp12⟩ := hinter a₁ ha₁ a₂ ha₂ hne12
  have hp1 : p ∈ a₁ := (Finset.mem_inter.mp hp12).1
  have hp2 : p ∈ a₂ := (Finset.mem_inter.mp hp12).2
  have hdp_ge2 : 2 ≤ d p := by
    have hsub : ({a₁, a₂} : Finset (Finset (Fin 13))) ⊆ L3.filter (fun a => p ∈ a) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha₁, hp1⟩
      · exact Finset.mem_filter.mpr ⟨ha₂, hp2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne12] at hle
    exact hle
  have hdp_le6 : d p ≤ 6 := (Finset.card_filter_le _ _).trans (le_of_eq hL3_card)
  -- Show (d p - 1) + (6 - d p) * d p <= sum_v (d v - 1) <= 8, forcing d p = 6.
  let Lp := L3.filter (fun a => p ∈ a)
  let Lnp := L3.filter (fun a => p ∉ a)
  have hLnp_card : Lnp.card = 6 - d p := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := L3) (p := fun a => p ∈ a)
    change d p + Lnp.card = L3.card at hsplit
    omega
  let Sp : Finset (Fin 13) := (Lp.biUnion id).erase p
  have hSp_sub : Sp ⊆ Finset.univ.erase p := fun v hv =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, Finset.mem_univ _⟩
  have hSp_dm1 : ∀ v ∈ Sp, (Lnp.filter (fun b => v ∈ b)).card ≤ d v - 1 := by
    intro v hv
    have hvU : v ∈ Lp.biUnion id := (Finset.mem_erase.mp hv).2
    obtain ⟨a₀, ha₀p, hva₀⟩ := Finset.mem_biUnion.mp hvU
    have ha₀L3 : a₀ ∈ L3 := (Finset.mem_filter.mp ha₀p).1
    have hpa₀ : p ∈ a₀ := (Finset.mem_filter.mp ha₀p).2
    have hsub : Lnp.filter (fun b => v ∈ b) ⊆ (L3.filter (fun a => v ∈ a)).erase a₀ := by
      intro b hb
      obtain ⟨hbnp, hvb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbL3, hpnb⟩ := Finset.mem_filter.mp hbnp
      refine Finset.mem_erase.mpr ⟨fun hba => hpnb (hba ▸ hpa₀), Finset.mem_filter.mpr ⟨hbL3, hvb⟩⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha₀L3, hva₀⟩)] at hle
    exact hle
  have hLnp_inter : ∀ b ∈ Lnp, d p ≤ (b ∩ Sp).card := by
    intro b hb
    obtain ⟨hbL3, hpnb⟩ := Finset.mem_filter.mp hb
    have hpick : ∀ a ∈ Lp, ∃ q ∈ b ∩ Sp, q ∈ a := by
      intro a ha
      obtain ⟨haL3, hpa⟩ := Finset.mem_filter.mp ha
      have hab : a ≠ b := fun h => hpnb (h ▸ hpa)
      obtain ⟨q, hq⟩ := hinter a haL3 b hbL3 hab
      have hqa : q ∈ a := (Finset.mem_inter.mp hq).1
      have hqb : q ∈ b := (Finset.mem_inter.mp hq).2
      have hqp : q ≠ p := fun h => hpnb (h ▸ hqb)
      have hqSp : q ∈ Sp := Finset.mem_erase.mpr ⟨hqp, Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩⟩
      exact ⟨q, Finset.mem_inter.mpr ⟨hqb, hqSp⟩, hqa⟩
    let f : Finset (Fin 13) → Fin 13 := fun a =>
      if h : a ∈ Lp then Classical.choose (hpick a h) else p
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro a ha
      have ha' : a ∈ Lp := Finset.mem_coe.mp ha
      dsimp only [f]; rw [dif_pos ha']
      exact Finset.mem_coe.mpr (Classical.choose_spec (hpick a ha')).1
    · intro a₁ h₁ a₂ h₂ heq
      have h₁' : a₁ ∈ Lp := Finset.mem_coe.mp h₁
      have h₂' : a₂ ∈ Lp := Finset.mem_coe.mp h₂
      dsimp only [f] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
      set q := Classical.choose (hpick a₁ h₁')
      have hqSp : q ∈ Sp := (Finset.mem_inter.mp (Classical.choose_spec (hpick a₁ h₁')).1).2
      have hqp : q ≠ p := (Finset.mem_erase.mp hqSp).1
      have hqa1 : q ∈ a₁ := (Classical.choose_spec (hpick a₁ h₁')).2
      have hqa2 : q ∈ a₂ := heq ▸ (Classical.choose_spec (hpick a₂ h₂')).2
      have hpa1 : p ∈ a₁ := (Finset.mem_filter.mp h₁').2
      have hpa2 : p ∈ a₂ := (Finset.mem_filter.mp h₂').2
      by_contra hne
      have hpair : ({q, p} : Finset (Fin 13)) ⊆ a₁ ∩ a₂ := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hqa1, hqa2⟩
        · exact Finset.mem_inter.mpr ⟨hpa1, hpa2⟩
      have h2 := Finset.card_le_card hpair
      rw [Finset.card_pair hqp] at h2
      have h1 := hlin a₁ (Finset.mem_filter.mp (Finset.mem_filter.mp h₁').1).1
        a₂ (Finset.mem_filter.mp (Finset.mem_filter.mp h₂').1).1 hne
      omega
  have hprod_le : (6 - d p) * d p ≤ ∑ v ∈ Sp, (d v - 1) := by
    calc (6 - d p) * d p
        = ∑ _b ∈ Lnp, d p := by rw [Finset.sum_const, smul_eq_mul, hLnp_card]
      _ ≤ ∑ b ∈ Lnp, (b ∩ Sp).card := Finset.sum_le_sum hLnp_inter
      _ = ∑ b ∈ Lnp, ∑ v ∈ Sp, if v ∈ b then 1 else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext v; simp [Finset.mem_inter, and_comm]
      _ = ∑ v ∈ Sp, ∑ b ∈ Lnp, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ Sp, (Lnp.filter (fun b => v ∈ b)).card := by
            refine Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
      _ ≤ ∑ v ∈ Sp, (d v - 1) := Finset.sum_le_sum hSp_dm1
  have htot_le : (d p - 1) + (6 - d p) * d p ≤ 8 := by
    have hsplit : (d p - 1) + ∑ v ∈ Finset.univ.erase p, (d v - 1) = ∑ v : Fin 13, (d v - 1) :=
      Finset.add_sum_erase Finset.univ (fun v => d v - 1) (Finset.mem_univ p)
    have hSp_sum : ∑ v ∈ Sp, (d v - 1) ≤ ∑ v ∈ Finset.univ.erase p, (d v - 1) :=
      Finset.sum_le_sum_of_subset hSp_sub
    omega
  have hdp6 : d p = 6 := by
    rcases (show d p = 2 ∨ d p = 3 ∨ d p = 4 ∨ d p = 5 ∨ d p = 6 by omega) with h | h | h | h | h
    · rw [h] at htot_le; omega
    · rw [h] at htot_le; omega
    · rw [h] at htot_le; omega
    · rw [h] at htot_le; omega
    · exact h
  have hLp_eq : Lp = L3 := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
    change L3.card ≤ d p; omega)
  refine ⟨p, fun a ha => ?_⟩
  rw [← hLp_eq] at ha
  exact (Finset.mem_filter.mp ha).2

private lemma color_six_triple_pencil
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_card : (L.filter fun b => 3 ≤ b.card).card = 6)
    (hW13 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 13)
    (p : Fin 13) (hp_all : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), p ∈ a) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  let L3 := L.filter (fun b => 3 ≤ b.card)
  have hW_univ : L3.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hW13)
  -- For every v != p, there is a unique a in L3 containing v.
  have hex_uniq : ∀ v : Fin 13, v ≠ p → ∃! a : Finset (Fin 13), a ∈ L3 ∧ v ∈ a := by
    intro v hvp
    have hv : v ∈ L3.biUnion id := hW_univ.symm ▸ Finset.mem_univ v
    obtain ⟨a, haL3, hva⟩ := Finset.mem_biUnion.mp hv
    refine ⟨a, ⟨haL3, hva⟩, fun b ⟨hbL3, hvb⟩ => ?_⟩
    by_contra hba
    have hpair : ({v, p} : Finset (Fin 13)) ⊆ b ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hvb, hva⟩
      · exact Finset.mem_inter.mpr ⟨hp_all b hbL3, hp_all a haL3⟩
    have h2 := Finset.card_le_card hpair
    rw [Finset.card_pair hvp] at h2
    have h1 := hlin b (Finset.mem_filter.mp hbL3).1 a (Finset.mem_filter.mp haL3).1 hba
    omega
  -- Every block in L3 has card = 3.
  have hcard3 : ∀ a ∈ L3, a.card = 3 := by
    have hdisj : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase p) := by
      intro a ha b hb hab
      rw [Function.onFun, Finset.disjoint_left]
      intro v hva hvb
      have hvp : v ≠ p := (Finset.mem_erase.mp hva).1
      obtain ⟨_, _, huniq⟩ := hex_uniq v hvp
      exact hab ((huniq a ⟨ha, (Finset.mem_erase.mp hva).2⟩).trans
        (huniq b ⟨hb, (Finset.mem_erase.mp hvb).2⟩).symm)
    have hbiu : L3.biUnion (fun a => a.erase p) = Finset.univ.erase p := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨a, _, hvp, _⟩; exact hvp
      · intro hvp
        obtain ⟨a, ⟨haL3, hva⟩, _⟩ := hex_uniq v hvp
        exact ⟨a, haL3, hvp, hva⟩
    have hsum_er : ∑ a ∈ L3, (a.card - 1) = 12 := by
      have h1 : (L3.biUnion (fun a => a.erase p)).card = ∑ a ∈ L3, (a.erase p).card :=
        Finset.card_biUnion hdisj
      rw [hbiu, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin] at h1
      change 12 = ∑ a ∈ L3, (a.erase p).card at h1
      rw [h1]
      refine Finset.sum_congr rfl fun a ha => (Finset.card_erase_of_mem (hp_all a ha)).symm
    have hge2 : ∀ a ∈ L3, 2 ≤ a.card - 1 := fun a ha => by
      have := (Finset.mem_filter.mp ha).2; omega
    intro a ha
    have hsum_other : 10 ≤ ∑ b ∈ L3.erase a, (b.card - 1) := by
      calc 10 = (L3.erase a).card * 2 := by rw [Finset.card_erase_of_mem ha, hL3_card]
        _ = ∑ _b ∈ L3.erase a, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ L3.erase a, (b.card - 1) := Finset.sum_le_sum fun b hb => hge2 b (Finset.mem_of_mem_erase hb)
    have hsp := Finset.add_sum_erase L3 (fun b => b.card - 1) ha
    have h3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    omega
  -- No 2-line in L can contain p.
  have hno2p : ∀ e ∈ L, p ∈ e → e ∈ L3 := by
    intro e heL hpe
    by_contra hnot3
    have he2 : e.card = 2 := by
      have h2 := hsize e heL
      have hlt : ¬ 3 ≤ e.card := fun h => hnot3 (Finset.mem_filter.mpr ⟨heL, h⟩)
      omega
    have her : (e.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpe, he2]
    obtain ⟨v, hveq⟩ := Finset.card_eq_one.mp her
    have hv_er : v ∈ e.erase p := hveq ▸ Finset.mem_singleton_self v
    have hvp : v ≠ p := (Finset.mem_erase.mp hv_er).1
    have hve : v ∈ e := (Finset.mem_erase.mp hv_er).2
    obtain ⟨a, ⟨haL3, hva⟩, _⟩ := hex_uniq v hvp
    have hea : e ≠ a := fun h => hnot3 (h ▸ haL3)
    have hpair : ({v, p} : Finset (Fin 13)) ⊆ e ∩ a := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hve, hva⟩
      · exact Finset.mem_inter.mpr ⟨hpe, hp_all a haL3⟩
    have h2 := Finset.card_le_card hpair
    rw [Finset.card_pair hvp] at h2
    have h1 := hlin e heL a (Finset.mem_filter.mp haL3).1 hea
    omega
  -- Every block a in L has (a.erase p).card = 2!
  have her_card2 : ∀ a ∈ L, (a.erase p).card = 2 := by
    intro a haL
    by_cases hpa : p ∈ a
    · rw [Finset.card_erase_of_mem hpa, hcard3 a (hno2p a haL hpa)]
    · rw [Finset.erase_eq_of_notMem hpa]
      have h2 := hsize a haL
      have hnot3 : ¬ 3 ≤ a.card := fun h => hpa (hp_all a (Finset.mem_filter.mpr ⟨haL, h⟩))
      omega
  -- Build injective phi : Fin 13 -> Fin 13 sending p |-> 0 and (eqv.symm i).erase p |-> {2i+1, 2i+2}.
  let eqv : L3 ≃ Fin 6 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL3_card])
  have hne_er : ∀ a : L3, (a.1.erase p).Nonempty := fun a =>
    Finset.card_pos.mp (by rw [her_card2 a.1 (Finset.mem_filter.mp a.2).1]; omega)
  let phi : Fin 13 → Fin 13 := fun v =>
    if hv : v = p then (0 : Fin 13)
    else
      let a : Finset (Fin 13) := Classical.choose (hex_uniq v hv)
      have haL3 : a ∈ L3 := (Classical.choose_spec (hex_uniq v hv)).1.1
      let i : Fin 6 := eqv ⟨a, haL3⟩
      if v = (a.erase p).min' (hne_er ⟨a, haL3⟩) then ⟨2 * i.1 + 1, by omega⟩
      else ⟨2 * i.1 + 2, by omega⟩
  have hphi_pair : ∀ (a : L3),
      ∑ x ∈ a.1.erase p, phi x = ⟨(4 * (eqv a).1 + 3) % 13, Nat.mod_lt _ (by decide)⟩ := by
    intro a
    set s := a.1.erase p
    have hs2 : s.card = 2 := her_card2 a.1 (Finset.mem_filter.mp a.2).1
    have hsne : s.Nonempty := hne_er a
    set u := s.min' hsne
    have hus : u ∈ s := Finset.min'_mem s hsne
    have her1 : (s.erase u).card = 1 := by rw [Finset.card_erase_of_mem hus, hs2]
    obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp her1
    have hws_er : w ∈ s.erase u := hweq ▸ Finset.mem_singleton_self w
    have hwu : w ≠ u := (Finset.mem_erase.mp hws_er).1
    have hws : w ∈ s := (Finset.mem_erase.mp hws_er).2
    have hseq : s = {u, w} := by rw [← Finset.insert_erase hus, hweq]
    have hup : u ≠ p := (Finset.mem_erase.mp hus).1
    have hwp : w ≠ p := (Finset.mem_erase.mp hws).1
    have hua : u ∈ a.1 := (Finset.mem_erase.mp hus).2
    have hwa : w ∈ a.1 := (Finset.mem_erase.mp hws).2
    have hch_u : Classical.choose (hex_uniq u hup) = a.1 := by
      have hsp := (Classical.choose_spec (hex_uniq u hup)).1
      have huniq := (Classical.choose_spec (hex_uniq u hup)).2
      exact (huniq a.1 ⟨a.2, hua⟩).symm
    have hch_w : Classical.choose (hex_uniq w hwp) = a.1 := by
      have hsp := (Classical.choose_spec (hex_uniq w hwp)).1
      have huniq := (Classical.choose_spec (hex_uniq w hwp)).2
      exact (huniq a.1 ⟨a.2, hwa⟩).symm
    have hphi_u : phi u = ⟨2 * (eqv a).1 + 1, by omega⟩ := by
      dsimp only [phi]
      rw [dif_neg hup]
      have hsub : (⟨Classical.choose (hex_uniq u hup), (Classical.choose_spec (hex_uniq u hup)).1.1⟩ : L3) = a :=
        Subtype.ext hch_u
      have hmin : ∀ (b : L3), b = a → u = (b.1.erase p).min' (hne_er b) := by
        rintro _ rfl; rfl
      rw [if_pos (hmin _ hsub)]
      apply Fin.ext; dsimp only; rw [hsub]
    have hphi_w : phi w = ⟨2 * (eqv a).1 + 2, by omega⟩ := by
      dsimp only [phi]
      rw [dif_neg hwp]
      have hsub : (⟨Classical.choose (hex_uniq w hwp), (Classical.choose_spec (hex_uniq w hwp)).1.1⟩ : L3) = a :=
        Subtype.ext hch_w
      have hnotmin : ∀ (b : L3), b = a → w ≠ (b.1.erase p).min' (hne_er b) := by
        rintro _ rfl; exact hwu
      rw [if_neg (hnotmin _ hsub)]
      apply Fin.ext; dsimp only; rw [hsub]
    rw [hseq, Finset.sum_pair hwu.symm, hphi_u, hphi_w]
    apply Fin.ext
    simp only [Fin.val_add]
    have hi := (eqv a).2
    omega
  have hphi_inj : Function.Injective phi := by
    have hphi_ne : ∀ v (hv : v ≠ p),
        let a : L3 := ⟨Classical.choose (hex_uniq v hv), (Classical.choose_spec (hex_uniq v hv)).1.1⟩
        (phi v).1 = if v = (a.1.erase p).min' (hne_er a) then 2 * (eqv a).1 + 1 else 2 * (eqv a).1 + 2 := by
      intro v hv
      dsimp only [phi]
      rw [dif_neg hv]
      split_ifs <;> rfl
    intro x y hxy
    by_cases hxp : x = p <;> by_cases hyp : y = p
    · exact hxp.trans hyp.symm
    · exfalso
      have h1 : (phi x).1 = 0 := by dsimp only [phi]; rw [dif_pos hxp]; rfl
      have h2 := hphi_ne y hyp
      have hv := congrArg Fin.val hxy
      rw [h1, h2] at hv
      split_ifs at hv <;> omega
    · exfalso
      have h1 := hphi_ne x hxp
      have h2 : (phi y).1 = 0 := by dsimp only [phi]; rw [dif_pos hyp]; rfl
      have hv := congrArg Fin.val hxy
      rw [h1, h2] at hv
      split_ifs at hv <;> omega
    · set ax : L3 := ⟨Classical.choose (hex_uniq x hxp), (Classical.choose_spec (hex_uniq x hxp)).1.1⟩
      set ay : L3 := ⟨Classical.choose (hex_uniq y hyp), (Classical.choose_spec (hex_uniq y hyp)).1.1⟩
      have hv := congrArg Fin.val hxy
      rw [hphi_ne x hxp, hphi_ne y hyp] at hv
      change (if x = (ax.1.erase p).min' (hne_er ax) then 2 * (eqv ax).1 + 1 else 2 * (eqv ax).1 + 2) =
        (if y = (ay.1.erase p).min' (hne_er ay) then 2 * (eqv ay).1 + 1 else 2 * (eqv ay).1 + 2) at hv
      have hix := (eqv ax).2
      have hiy := (eqv ay).2
      have hax_eq_ay : ax = ay := by
        apply eqv.injective
        apply Fin.ext
        split_ifs at hv <;> omega
      have hblock_eq : ax.1 = ay.1 := congrArg Subtype.val hax_eq_ay
      have hx_in : x ∈ ax.1.erase p :=
        Finset.mem_erase.mpr ⟨hxp, (Classical.choose_spec (hex_uniq x hxp)).1.2⟩
      have hy_in : y ∈ ax.1.erase p :=
        hblock_eq ▸ Finset.mem_erase.mpr ⟨hyp, (Classical.choose_spec (hex_uniq y hyp)).1.2⟩
      have hsub_eq : ∀ (a b : L3), a = b →
          (if y = (b.1.erase p).min' (hne_er b) then 2 * (eqv b).1 + 1 else 2 * (eqv b).1 + 2) =
          (if y = (a.1.erase p).min' (hne_er a) then 2 * (eqv a).1 + 1 else 2 * (eqv a).1 + 2) := by
        rintro a _ rfl; rfl
      rw [hsub_eq ax ay hax_eq_ay] at hv
      by_cases h1 : x = (ax.1.erase p).min' (hne_er ax) <;>
        by_cases h2 : y = (ax.1.erase p).min' (hne_er ax)
      · exact h1.trans h2.symm
      · rw [if_pos h1, if_neg h2] at hv; omega
      · rw [if_neg h1, if_pos h2] at hv; omega
      · have hs2 : (ax.1.erase p).card = 2 := her_card2 ax.1 (Finset.mem_filter.mp ax.2).1
        have her1 : ((ax.1.erase p).erase ((ax.1.erase p).min' (hne_er ax))).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ _), hs2]
        obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp her1
        have hxw : x = w := Finset.mem_singleton.mp (hweq ▸ Finset.mem_erase.mpr ⟨h1, hx_in⟩)
        have hyw : y = w := Finset.mem_singleton.mp (hweq ▸ Finset.mem_erase.mpr ⟨h2, hy_in⟩)
        exact hxw.trans hyw.symm
  -- Color every block a by sum_{x in a.erase p} phi x in Fin 13!
  let col : L → Fin 13 := fun a => ∑ x ∈ a.1.erase p, phi x
  refine ⟨col, fun A B hAB ⟨z, hzAB⟩ hceq => ?_⟩
  have hzA : z ∈ A.1 := (Finset.mem_inter.mp hzAB).1
  have hzB : z ∈ B.1 := (Finset.mem_inter.mp hzAB).2
  have hne_val : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
  by_cases hzp : z = p
  · subst hzp
    have hAL3 : A.1 ∈ L3 := hno2p A.1 A.2 hzA
    have hBL3 : B.1 ∈ L3 := hno2p B.1 B.2 hzB
    dsimp only [col] at hceq
    rw [hphi_pair ⟨A.1, hAL3⟩, hphi_pair ⟨B.1, hBL3⟩] at hceq
    have hval : (4 * (eqv ⟨A.1, hAL3⟩).1 + 3) % 13 = (4 * (eqv ⟨B.1, hBL3⟩).1 + 3) % 13 :=
      congrArg Fin.val hceq
    have hiA := (eqv ⟨A.1, hAL3⟩).2
    have hiB := (eqv ⟨B.1, hBL3⟩).2
    have heq_idx : eqv ⟨A.1, hAL3⟩ = eqv ⟨B.1, hBL3⟩ := Fin.ext (by omega)
    exact hne_val (congrArg (fun z : L3 => z.1) (eqv.injective heq_idx))
  · have hzAe : z ∈ A.1.erase p := Finset.mem_erase.mpr ⟨hzp, hzA⟩
    have hzBe : z ∈ B.1.erase p := Finset.mem_erase.mpr ⟨hzp, hzB⟩
    have hAe2 : (A.1.erase p).card = 2 := her_card2 A.1 A.2
    have hBe2 : (B.1.erase p).card = 2 := her_card2 B.1 B.2
    have hA1 : ((A.1.erase p).erase z).card = 1 := by rw [Finset.card_erase_of_mem hzAe, hAe2]
    have hB1 : ((B.1.erase p).erase z).card = 1 := by rw [Finset.card_erase_of_mem hzBe, hBe2]
    obtain ⟨wA, hwAeq⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨wB, hwBeq⟩ := Finset.card_eq_one.mp hB1
    have hwA_er : wA ∈ (A.1.erase p).erase z := hwAeq ▸ Finset.mem_singleton_self wA
    have hwB_er : wB ∈ (B.1.erase p).erase z := hwBeq ▸ Finset.mem_singleton_self wB
    have hwAz : wA ≠ z := (Finset.mem_erase.mp hwA_er).1
    have hwBz : wB ≠ z := (Finset.mem_erase.mp hwB_er).1
    have hwA_A : wA ∈ A.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hwA_er).2).2
    have hwB_B : wB ∈ B.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hwB_er).2).2
    have hApair : A.1.erase p = {z, wA} := by rw [← Finset.insert_erase hzAe, hwAeq]
    have hBpair : B.1.erase p = {z, wB} := by rw [← Finset.insert_erase hzBe, hwBeq]
    dsimp only [col] at hceq
    rw [hApair, hBpair, Finset.sum_pair hwAz.symm, Finset.sum_pair hwBz.symm] at hceq
    have hw_eq : wA = wB := hphi_inj (add_left_cancel hceq)
    have hsub : ({z, wA} : Finset (Fin 13)) ⊆ A.1 ∩ B.1 := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hzA, hzB⟩
      · exact Finset.mem_inter.mpr ⟨hwA_A, hw_eq ▸ hwB_B⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hwAz.symm] at h2
    have h1 := hlin A.1 A.2 B.1 B.2 hne_val
    omega

end E19N13H4H1

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R2.H1 := by
  intro L hsize hlin hcov h55 hL3_card hle5 hno5 hW13
  have hinter := E19N13H4H1.pairwise_inter_of_card6_not5
    (L.filter fun b => 3 ≤ b.card) hL3_card hno5
  have hsum21 := E19N13H4H1.sum_card_L3_le_21 L hsize hlin hcov h55 hL3_card hle5
  obtain ⟨p, hp_all⟩ := E19N13H4H1.exists_center_of_card6 L hlin hL3_card hinter hW13 hsum21
  exact E19N13H4H1.color_six_triple_pencil L hsize hlin hL3_card hW13 p hp_all
