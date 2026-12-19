import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1

/-! Peel low-conflict blocks and apply Fournier when the core admits compatible matchings. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1

open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev L3 (L : Space) : Space := L.filter fun b => 3 ≤ b.card

private lemma sum_choose2_L_le_66 {L : Space} (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    ∑ b ∈ L, b.card.choose 2 ≤ 66 := by
  let S := L.sigma (fun b => b.powersetCard 2)
  have hS_card : S.card = ∑ b ∈ L, b.card.choose 2 := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun b _ => Finset.card_powersetCard 2 b
  have hinj : Set.InjOn (fun x : Σ b : Block, Block => x.2) (S : Set (Σ b : Block, Block)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe, Finset.mem_sigma] at hx hy
    have hx2 : x.2 ⊆ x.1 ∧ x.2.card = 2 := Finset.mem_powersetCard.mp hx.2
    have hy2 : y.2 ⊆ y.1 ∧ y.2.card = 2 := Finset.mem_powersetCard.mp hy.2
    have hfst : x.1 = y.1 := by
      by_contra hne
      have hxy : x.2 ⊆ y.1 := by have heq' : x.2 = y.2 := heq; rw [heq']; exact hy2.1
      have hsub : x.2 ⊆ x.1 ∩ y.1 := Finset.subset_inter hx2.1 hxy
      have h2 := Finset.card_le_card hsub
      have h1 := hlin x.1 hx.1 y.1 hy.1 hne
      omega
    cases x; cases y; simp only at hfst heq; subst hfst; subst heq; rfl
  have himg : S.image (fun x => x.2) ⊆ (Finset.univ : Finset (Fin 12)).powersetCard 2 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_sigma] at hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hx.2).2⟩
  have h66 : ((Finset.univ : Finset (Fin 12)).powersetCard 2).card = 66 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  rw [← hS_card, ← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card himg).trans h66.le

private lemma sum_excess_L3_le_30 {L : Space} (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard36 : 36 ≤ L.card) :
    ∑ b ∈ L3 L, (b.card.choose 2 - 1) ≤ 30 := by
  let L2 := L.filter fun b => b.card = 2
  have hdisj : Disjoint L2 (L3 L) := by
    rw [Finset.disjoint_left]; intro b hb2 hb3
    have := (Finset.mem_filter.mp hb2).2
    have := (Finset.mem_filter.mp hb3).2
    omega
  have hunion : L2 ∪ L3 L = L := by
    ext b; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    · intro hb
      have := hsize b hb
      by_cases h2 : b.card = 2
      · exact Or.inl ⟨hb, h2⟩
      · exact Or.inr ⟨hb, by omega⟩
  have hcard_split : L2.card + (L3 L).card = L.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsum_split : ∑ b ∈ L2, b.card.choose 2 + ∑ b ∈ L3 L, b.card.choose 2 =
      ∑ b ∈ L, b.card.choose 2 := by
    rw [← Finset.sum_union hdisj, hunion]
  have hL2_sum : ∑ b ∈ L2, b.card.choose 2 = L2.card := by
    calc ∑ b ∈ L2, b.card.choose 2 = ∑ _b ∈ L2, 1 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [(Finset.mem_filter.mp hb).2]; decide
      _ = L2.card := by simp
  have hL3_sum : ∑ b ∈ L3 L, (b.card.choose 2 - 1) + (L3 L).card = ∑ b ∈ L3 L, b.card.choose 2 := by
    calc ∑ b ∈ L3 L, (b.card.choose 2 - 1) + (L3 L).card
        = ∑ b ∈ L3 L, (b.card.choose 2 - 1) + ∑ _b ∈ L3 L, 1 := by simp
      _ = ∑ b ∈ L3 L, ((b.card.choose 2 - 1) + 1) := by rw [← Finset.sum_add_distrib]
      _ = ∑ b ∈ L3 L, b.card.choose 2 := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
          have hch : 1 ≤ b.card.choose 2 := by
            calc 1 ≤ 3 := by omega
              _ = Nat.choose 3 2 := by decide
              _ ≤ b.card.choose 2 := Nat.choose_le_choose 2 hb3
          omega
  have h66 := sum_choose2_L_le_66 hlin
  omega

private lemma sum_excess_bound {L : Space} (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hmax5 : ∀ a ∈ L, a.card ≤ 5) (hcard36 : 36 ≤ L.card) (H : Space) (hH : H ⊆ L3 L) :
    2 * H.card + 3 * (H.filter fun b => b.card = 4).card +
      7 * (H.filter fun b => b.card = 5).card ≤ 30 := by
  have hsub_sum : ∑ b ∈ H, (b.card.choose 2 - 1) ≤ ∑ b ∈ L3 L, (b.card.choose 2 - 1) :=
    Finset.sum_le_sum_of_subset hH
  have hle30 : ∑ b ∈ H, (b.card.choose 2 - 1) ≤ 30 := hsub_sum.trans (sum_excess_L3_le_30 hsize hlin hcard36)
  have hterm : ∀ b ∈ H,
      2 + (if b.card = 4 then 3 else 0) + (if b.card = 5 then 7 else 0) =
        b.card.choose 2 - 1 := by
    intro b hb
    have hbL3 := hH hb
    have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp hbL3).2
    have hb5 : b.card ≤ 5 := hmax5 b (Finset.mem_filter.mp hbL3).1
    interval_cases hbc : b.card <;> decide
  have hsum_eq : ∑ b ∈ H, (2 + (if b.card = 4 then 3 else 0) + (if b.card = 5 then 7 else 0)) =
      2 * H.card + 3 * (H.filter fun b => b.card = 4).card +
        7 * (H.filter fun b => b.card = 5).card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, smul_eq_mul, Finset.sum_ite, mul_zero, add_zero]
    rw [mul_comm H.card 2, mul_comm _ 3, mul_comm _ 7]
  rw [← hsum_eq, Finset.sum_congr rfl hterm]
  exact hle30

private abbrev Pairs (M : Space) : Space := M.filter fun e => e.card = 2

private abbrev pairDegree (M : Space) (x : Point) : ℕ :=
  (M.filter fun e => e.card = 2 ∧ x ∈ e).card

private abbrev largeDegree (L : Space) (x : Point) : ℕ :=
  (L.filter fun b => 3 ≤ b.card ∧ x ∈ b).card

private abbrev Proper {k : ℕ} {M : Space} (c : M → Fin k) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

/-- A family of compatible matchings whose removal permits Fournier's theorem. -/
private abbrev CanAbsorb (M : Space) : Prop :=
  ∃ (k : ℕ) (_ : k ≤ 12) (c : ↑(L3 M) → Fin k) (N : Fin k → Space),
    Proper c ∧
    (∀ i e, e ∈ N i → e ∈ Pairs M) ∧
    (∀ i, ∀ e ∈ N i, ∀ f ∈ N i, e ≠ f → Disjoint e f) ∧
    (∀ (A : ↑(L3 M)) e, e ∈ N (c A) → Disjoint A.1 e) ∧
    (∀ v : Point, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ 12) ∧
    (∀ B : Block,
      B ⊆ univ.filter (fun v =>
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 12) →
      B.Nonempty →
      ∃ x ∈ B, (((Pairs M) \ univ.biUnion N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)

private lemma endpoint_bound {L M : Space} (hML : M ⊆ L)
    (hsize : ∀ b ∈ L, 2 ≤ b.card)
    (hcore : ∀ b ∈ M, 12 ≤ ((M.erase b).filter fun a => (b ∩ a).Nonempty).card)
    {x y : Point} (hxy : x ≠ y) (he : {x, y} ∈ M) :
    14 ≤ pairDegree M x + pairDegree M y + largeDegree L x + largeDegree L y := by
  let e : Block := {x, y}
  let D (v : Point) := (M.erase e).filter fun a => v ∈ a
  have heq : (M.erase e).filter (fun a => (e ∩ a).Nonempty) = D x ∪ D y := by
    ext a
    simp only [D, e, mem_filter, mem_union, mem_erase]
    constructor
    · rintro ⟨ha, z, hz⟩
      obtain ⟨hz, hza⟩ := mem_inter.mp hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨ha, hza⟩
      · exact Or.inr ⟨ha, hza⟩
    · rintro (⟨ha, hx⟩ | ⟨ha, hy⟩)
      · exact ⟨ha, x, mem_inter.mpr ⟨by simp, hx⟩⟩
      · exact ⟨ha, y, mem_inter.mpr ⟨by simp, hy⟩⟩
  have hsplit (v : Point) (hv : v ∈ e) :
      (D v).card + 1 ≤ pairDegree M v + largeDegree L v := by
    let P := M.filter fun a => a.card = 2 ∧ v ∈ a
    let Q := L.filter fun a => 3 ≤ a.card ∧ v ∈ a
    have hs : insert e (D v) ⊆ P ∪ Q := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_union_left Q (mem_filter.mpr ⟨he, card_pair hxy, hv⟩)
      · obtain ⟨haM, hav⟩ := mem_filter.mp ha
        have hm := (mem_erase.mp haM).2
        have hs := hsize a (hML hm)
        by_cases ha2 : a.card = 2
        · exact mem_union_left Q (mem_filter.mpr ⟨hm, ha2, hav⟩)
        · exact mem_union_right P (mem_filter.mpr ⟨hML hm, by omega, hav⟩)
    have hne : e ∉ D v := by simp [D]
    simpa only [card_insert_of_notMem hne] using (card_le_card hs).trans (card_union_le P Q)
  have hx := hsplit x (by simp [e])
  have hy := hsplit y (by simp [e])
  have hc := hcore e he
  rw [heq] at hc
  have hu := card_union_le (D x) (D y)
  omega

/-- The reduced cases only need to color a peeled core with a residual obstruction. -/
private abbrev CoreCase (L : Space) (M : Space) : Prop :=
  M ⊆ L ∧
  19 ≤ M.card ∧
  (∀ b ∈ M, 12 ≤ ((M.erase b).filter fun a => (b ∩ a).Nonempty).card) ∧
  (∀ v, pairDegree M v + 2 * largeDegree L v ≤ 11) ∧
  (∀ x y : Point, x ≠ y → ({x, y} : Block) ∈ M →
    14 ≤ pairDegree M x + pairDegree M y + largeDegree L x + largeDegree L y ∧
    6 ≤ pairDegree M x + pairDegree M y) ∧
  (∃ v, 4 ≤ pairDegree M v) ∧ ¬ CanAbsorb M

private abbrev Case (largeBlockCondition : Space → Prop) : Prop :=
  ∀ (L M : Space),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∀ b ∈ L, b.card ≤ 5) →
    (∃ b ∈ L, 4 ≤ b.card) →
    36 ≤ L.card →
    9 ≤ (L3 L).card → (L3 L).card ≤ 13 →
    ((L3 L).biUnion id).card = 12 →
    (2 * (L3 L).card + 3 * (L3 L |>.filter fun b => b.card = 4).card +
      7 * (L3 L |>.filter fun b => b.card = 5).card ≤ 30) →
    (∃ c : ↑(L3 L) → Fin 8, Proper c ∧
      ∀ γ : Fin 8, ((L3 L).attach.filter fun A => c A = γ).card ≤ 2) →
    largeBlockCondition L →
    CoreCase L M →
    ∃ c : M → Fin 12, Proper c

/-- The core of a space whose large blocks have size three or four. -/
def H1 : Prop := Case fun L => ∀ b ∈ L, b.card ≤ 4

/-- The core of a space with one pentad and at most eleven large blocks. -/
def H2 : Prop := Case fun L => (L.filter fun b => b.card = 5).card = 1 ∧ (L3 L).card ≤ 11

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 L hsize hlin hcov hmax hquad _ h36 hlo hhi hfull h8
  change 9 ≤ (L3 L).card at hlo
  change (L3 L).card ≤ 13 at hhi
  obtain ⟨M, hML, _, hdeg, hext⟩ :=
    E19H2Core.exists_maximal_peeled_core L (∅ : Space) (empty_subset _) (by simp)
  apply hext
  have hMsize : ∀ b ∈ M, 2 ≤ b.card := fun b hb => hsize b (hML hb)
  have hMlin : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb => hlin a (hML ha) b (hML hb)
  by_cases hsmall : M.card ≤ 18
  · exact E19Wave5.pair_color_of_card_le_linear_frac (r := 2) M (by decide) (by omega)
      hMsize hMlin
  by_cases habs : CanAbsorb M
  · obtain ⟨k, hk, c, N, hc, _, hm, hd, hbound, hf⟩ := habs
    exact E19H3R1Analytic.color_of_match_absorb_fournier_12 M hMsize k hk c N hc hm hd hbound hf
  obtain ⟨c, hc, _⟩ := (show _ from h8)
  let inc (A : ↑(L3 M)) : ↑(L3 L) :=
    ⟨A.val, mem_filter.mpr ⟨hML (mem_filter.mp A.property).1, (mem_filter.mp A.property).2⟩⟩
  have hproper : Proper (fun A : ↑(L3 M) => c (inc A)) := by
    intro A B hne hmeet
    exact hc (inc A) (inc B) (fun h => hne (Subtype.ext (congrArg (fun Z : ↑(L3 L) => Z.val) h))) hmeet
  have hhigh : ∃ v, 4 ≤ pairDegree M v := by
    by_contra h
    apply habs
    have hempty : (univ : Finset (Fin 8)).biUnion (fun _ => (∅ : Space)) = ∅ := by
      ext e
      simp
    refine ⟨8, by decide, fun A => c (inc A), fun _ => ∅, hproper, by simp, by simp,
      by simp, ?_, ?_⟩
    · intro v
      have hv : ¬ 4 ≤ pairDegree M v := fun hv => h ⟨v, hv⟩
      simpa [hempty] using (show 8 + pairDegree M v ≤ 12 by omega)
    · intro B hb hB
      obtain ⟨v, hv⟩ := hB
      have ht := (mem_filter.mp (hb hv)).2
      have he : 8 + pairDegree M v = 12 := by simpa [hempty] using ht
      exact (h ⟨v, by omega⟩).elim
  have hvbound (v : Point) : pairDegree M v + 2 * largeDegree L v ≤ 11 :=
    E19H4Analytic.deg2_add_two_L3_le_11 L M hML hsize hlin hcov v
  have hpack : CoreCase L M := by
    refine ⟨hML, by omega, hdeg, hvbound, ?_, hhigh, habs⟩
    intro x y hxy he
    have he' := endpoint_bound hML hsize hdeg hxy he
    have hx := hvbound x
    have hy := hvbound y
    exact ⟨he', by omega⟩
  have hbudget := sum_excess_bound hsize hlin hmax h36 (L3 L) (Subset.refl _)
  have h5eq : (L3 L |>.filter fun b => b.card = 5) = L.filter (fun b => b.card = 5) := by
    ext b
    simp only [L3, mem_filter]
    constructor
    · exact fun ⟨⟨hb, _⟩, h5⟩ => ⟨hb, h5⟩
    · exact fun ⟨hb, h5⟩ => ⟨⟨hb, by omega⟩, h5⟩
  by_cases h5 : ∃ b ∈ L, b.card = 5
  · have hpos : 0 < (L.filter fun b => b.card = 5).card := by
      obtain ⟨b, hb, he⟩ := h5
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, he⟩⟩
    have hbudget' := hbudget
    rw [h5eq] at hbudget'
    have hone : (L.filter fun b => b.card = 5).card = 1 := by omega
    have h11 : (L3 L).card ≤ 11 := by omega
    exact h2 L M hsize hlin hcov hmax hquad h36 hlo hhi hfull hbudget h8
      ⟨hone, h11⟩ hpack
  · exact h1 L M hsize hlin hcov hmax hquad h36 hlo hhi hfull hbudget h8
      (fun b hb => by have := hmax b hb; by_contra hn; exact h5 ⟨b, hb, by omega⟩) hpack

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1
