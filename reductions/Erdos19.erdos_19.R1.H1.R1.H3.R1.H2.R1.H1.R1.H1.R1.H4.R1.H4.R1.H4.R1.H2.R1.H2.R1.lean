import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1` (`n = 13`, `n_4 = 1`)

Analytically closes the entire `Δ_{L_3} ≤ 3` with `12 ≤ |L_3| ≤ 13` regime of `P.H4.R1.H2.R1.H2`
(unique 4-block `b_1`, all other blocks `≤ 3`, `11 ≤ |L_3| ≤ 13`, `hMcore`):
- `|L_3| = 13` with `Δ_{L_3} ≤ 3` is impossible by double-counting (`40 ≤ 39`);
- `|L_3| = 12` with `Δ_{L_3} ≤ 3` admits a proper 6-coloring via degree-list Brooks coloring
  (ruling out `K_7` in `L_3 \ {b_1}` and `K_6` in `N(b_1)`), followed by exact matching absorption
  on the total deficit `∑ (3 - d_{L_3}(v)) = 2`, contradicting `hMcore`.

Splits the remaining cases into four disjoint sub-leaves (all preserving `12 ≤ |W|` and `hMcore`):
- `H1`: `Δ_{L_3} = 6` (a vertex outside `b_1` has `d_{L_3}(v) = 6`);
- `H2`: `Δ_{L_3} = 5` (a vertex has `d_{L_3}(v) = 5`, and `∀ v, d_{L_3}(v) ≤ 5`);
- `H3`: `Δ_{L_3} = 4` (a vertex has `d_{L_3}(v) = 4`, and `∀ v, d_{L_3}(v) ≤ 4`);
- `H4`: `Δ_{L_3} ≤ 3` and `|L_3| = 11`.
-/

namespace E19H42OneFour

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Any `K_7` clique in `L3.erase b₁` (`|L3| = 12`, `b₁.card = 4`, rest `3`, `Δ_{L3} ≤ 3`) is impossible. -/
private lemma no_K7_in_T3 (L3 : Finset Block13) (b₁ : Block13)
    (hb₁ : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hother3 : ∀ b ∈ L3, b ≠ b₁ → b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard12 : L3.card = 12)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∀ K ⊆ L3.erase b₁, K.card = 7 → ¬ (∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) := by
  intro K hKT3 hK7 hclq
  have hKL3 : K ⊆ L3 := hKT3.trans (erase_subset _ _)
  have hb₁notK : b₁ ∉ K := fun h => (mem_erase.mp (hKT3 h)).1 rfl
  have hK3 : ∀ a ∈ K, a.card = 3 := fun a ha => hother3 a (hKL3 ha) (mem_erase.mp (hKT3 ha)).1
  let U : Finset (Fin 13) := K.biUnion id
  have hdegK_eq3 : ∀ v ∈ U, (K.filter fun b => v ∈ b).card = 3 := by
    intro v hvU
    obtain ⟨a, haK, hva⟩ := mem_biUnion.mp hvU
    dsimp only [id] at hva
    have hle : ∀ x ∈ a, (K.filter fun b => x ∈ b).card ≤ 3 := fun x _ =>
      (card_le_card (filter_subset_filter _ hKL3)).trans (hdeg3 x)
    have hsum_ge : 6 ≤ ∑ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card := by
      have hbi : K.erase a ⊆ a.biUnion (fun x => (K.erase a).filter fun b => x ∈ b) := by
        intro b hb
        obtain ⟨x, hx⟩ := hclq a haK b (mem_erase.mp hb).2
        exact mem_biUnion.mpr ⟨x, (mem_inter.mp hx).1, mem_filter.mpr ⟨hb, (mem_inter.mp hx).2⟩⟩
      have hc := (card_le_card hbi).trans card_biUnion_le
      rw [card_erase_of_mem haK, hK7] at hc
      exact hc
    have hpt : ∀ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card + 1 = (K.filter fun b => x ∈ b).card := by
      intro x hxa
      have heq : (K.erase a).filter (fun b => x ∈ b) = (K.filter fun b => x ∈ b).erase a := by
        ext b; simp only [mem_filter, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨haK, hxa⟩)]
      have hpos : 0 < (K.filter fun b => x ∈ b).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨haK, hxa⟩⟩
      omega
    have hsum_all : ∑ x ∈ a, (K.filter fun b => x ∈ b).card = 9 := by
      have h1 : (∑ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card) + 3 =
          ∑ x ∈ a, (K.filter fun b => x ∈ b).card := by
        calc _ = (∑ x ∈ a, ((K.erase a).filter fun b => x ∈ b).card) + ∑ _x ∈ a, 1 := by
                rw [sum_const, smul_eq_mul, mul_one, hK3 a haK]
          _ = ∑ x ∈ a, (((K.erase a).filter fun b => x ∈ b).card + 1) := sum_add_distrib.symm
          _ = ∑ x ∈ a, (K.filter fun b => x ∈ b).card := sum_congr rfl hpt
      have h2 : ∑ x ∈ a, (K.filter fun b => x ∈ b).card ≤ 9 := by
        calc _ ≤ ∑ _x ∈ a, 3 := sum_le_sum hle
          _ = 9 := by rw [sum_const, smul_eq_mul, hK3 a haK]
      omega
    have hle_v := hle v hva
    by_contra hne3
    have hlt3 : (K.filter fun b => v ∈ b).card ≤ 2 := by omega
    have hlt_sum : ∑ x ∈ a, (K.filter fun b => x ∈ b).card < 9 := by
      rw [← add_sum_erase a (fun x => (K.filter fun b => x ∈ b).card) hva]
      have hrest : ∑ x ∈ a.erase v, (K.filter fun b => x ∈ b).card ≤ 6 := by
        calc _ ≤ ∑ _x ∈ a.erase v, 3 := sum_le_sum fun x hx => hle x (mem_of_mem_erase hx)
          _ = 6 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hva, hK3 a haK]
      omega
    omega
  have hU_card : U.card = 7 := by
    have hcnt : ∑ v ∈ U, (K.filter fun b => v ∈ b).card = 21 := by
      calc ∑ v ∈ U, (K.filter fun b => v ∈ b).card
          = ∑ v ∈ U, ∑ b ∈ K, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ b ∈ K, ∑ v ∈ U, if v ∈ b then 1 else 0 := sum_comm
        _ = ∑ b ∈ K, b.card := sum_congr rfl fun b hbK => by
              rw [← card_filter]
              have heq : U.filter (fun v => v ∈ b) = b := by
                ext v; simp only [mem_filter, and_iff_right_iff_imp]
                exact fun hvb => mem_biUnion.mpr ⟨b, hbK, hvb⟩
              rw [heq]
        _ = ∑ _b ∈ K, 3 := sum_congr rfl hK3
        _ = 21 := by rw [sum_const, smul_eq_mul, hK7]
    have h3U : ∑ v ∈ U, (K.filter fun b => v ∈ b).card = 3 * U.card := by
      calc _ = ∑ _v ∈ U, 3 := sum_congr rfl hdegK_eq3
        _ = 3 * U.card := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  let R : Finset (Fin 13) := univ \ U
  have hR_card : R.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
  have hsubR : ∀ b ∈ L3 \ K, b ⊆ R := by
    intro b hb v hvb
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvU => ?_⟩
    have hbL3 : b ∈ L3 := (mem_sdiff.mp hb).1
    have hbnotK : b ∉ K := (mem_sdiff.mp hb).2
    have hsub : insert b (K.filter fun a => v ∈ a) ⊆ L3.filter fun a => v ∈ a := by
      intro a ha
      rcases mem_insert.mp ha with rfl | haK
      · exact mem_filter.mpr ⟨hbL3, hvb⟩
      · exact mem_filter.mpr ⟨hKL3 (mem_filter.mp haK).1, (mem_filter.mp haK).2⟩
    have hnotmem : b ∉ K.filter (fun a => v ∈ a) := fun h => hbnotK (mem_filter.mp h).1
    have hc := (card_le_card hsub).trans (hdeg3 v)
    rw [card_insert_of_notMem hnotmem, hdegK_eq3 v hvU] at hc
    omega
  have hb₁R : b₁ ⊆ R := hsubR b₁ (mem_sdiff.mpr ⟨hb₁, hb₁notK⟩)
  let R2 : Finset (Fin 13) := R \ b₁
  have hR2_card : R2.card = 2 := by rw [card_sdiff_of_subset hb₁R, hR_card, hb₁4]
  let rem := (L3 \ K).erase b₁
  have hrem_card : rem.card = 4 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hb₁, hb₁notK⟩), card_sdiff_of_subset hKL3, hcard12, hK7]
  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp (by omega : 1 < rem.card)
  have hR2_sub : ∀ a ∈ rem, R2 ⊆ a := by
    intro a ha
    have haL3 : a ∈ L3 := (mem_sdiff.mp (mem_of_mem_erase ha)).1
    have hane : a ≠ b₁ := (mem_erase.mp ha).1
    have haR : a ⊆ R := hsubR a (mem_of_mem_erase ha)
    have ha3 : a.card = 3 := hother3 a haL3 hane
    have hinter1 : (a ∩ b₁).card ≤ 1 := hlin a haL3 b₁ hb₁ hane
    have hsdiff_sub : a \ b₁ ⊆ R2 := sdiff_subset_sdiff haR Subset.rfl
    have hsd_card : 2 ≤ (a \ b₁).card := by
      have := card_sdiff_add_card_inter a b₁; omega
    have heq : a \ b₁ = R2 := eq_of_subset_of_card_le hsdiff_sub (by omega)
    exact heq ▸ sdiff_subset
  have hsub12 : R2 ⊆ a₁ ∩ a₂ := subset_inter (hR2_sub a₁ ha₁) (hR2_sub a₂ ha₂)
  have hle := (card_le_card hsub12).trans
    (hlin a₁ (mem_sdiff.mp (mem_of_mem_erase ha₁)).1 a₂ (mem_sdiff.mp (mem_of_mem_erase ha₂)).1 ha12)
  omega

/-- Any `K_6` clique inside `N(b₁)` (`|L3| = 12`, `b₁.card = 4`, rest `3`, `Δ_{L3} ≤ 3`) is impossible. -/
private lemma no_K6_in_Nb1 (L3 : Finset Block13) (b₁ : Block13)
    (hb₁ : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hother3 : ∀ b ∈ L3, b ≠ b₁ → b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard12 : L3.card = 12)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∀ K ⊆ (L3.erase b₁).filter (fun a => (a ∩ b₁).Nonempty), K.card = 6 →
      ¬ (∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) := by
  intro K hKN hK6 hclq
  have hKT3 : K ⊆ L3.erase b₁ := hKN.trans (filter_subset _ _)
  have hKL3 : K ⊆ L3 := hKT3.trans (erase_subset _ _)
  have hb₁notK : b₁ ∉ K := fun h => (mem_erase.mp (hKT3 h)).1 rfl
  have hK3 : ∀ a ∈ K, a.card = 3 := fun a ha => hother3 a (hKL3 ha) (mem_erase.mp (hKT3 ha)).1
  have hK_hit1 : ∀ a ∈ K, ∃ x ∈ b₁, a ∩ b₁ = {x} := by
    intro a ha
    obtain ⟨x, hx⟩ := (mem_filter.mp (hKN ha)).2
    have hle := hlin a (hKL3 ha) b₁ hb₁ (mem_erase.mp (hKT3 ha)).1
    have heq : a ∩ b₁ = {x} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by rw [card_singleton]; exact hle)).symm
    exact ⟨x, (mem_inter.mp hx).2, heq⟩
  let Kx (x : Fin 13) : Finset Block13 := K.filter fun a => x ∈ a
  have hKx_le2 : ∀ x ∈ b₁, (Kx x).card ≤ 2 := by
    intro x hxb₁
    have hsub : Kx x ⊆ (L3.filter fun a => x ∈ a).erase b₁ := fun a ha =>
      mem_erase.mpr ⟨(mem_erase.mp (hKT3 (mem_filter.mp ha).1)).1,
        mem_filter.mpr ⟨hKL3 (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁, hxb₁⟩)] at hc
    have := hdeg3 x; omega
  have hKx_pw : (b₁ : Set (Fin 13)).PairwiseDisjoint Kx := by
    intro x hxb y hyb hne
    refine disjoint_left.mpr fun a hax hay => ?_
    have haK : a ∈ K := (mem_filter.mp hax).1
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ a ∩ b₁ :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp hax).2, hxb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp hay).2, hyb⟩))
    have hle := (card_le_card hsub).trans (hlin a (hKL3 haK) b₁ hb₁ (mem_erase.mp (hKT3 haK)).1)
    rw [card_pair hne] at hle; omega
  have hKx_cov : b₁.biUnion Kx = K := by
    ext a; simp only [mem_biUnion, Kx, mem_filter]
    constructor
    · rintro ⟨_, _, haK, _⟩; exact haK
    · intro haK; obtain ⟨x, hxb, hax⟩ := hK_hit1 a haK
      have hxa : x ∈ a := (mem_inter.mp (hax ▸ mem_singleton_self x)).1
      exact ⟨x, hxb, haK, hxa⟩
  have hKx_sum : ∑ x ∈ b₁, (Kx x).card = 6 := by
    rw [← card_biUnion hKx_pw, hKx_cov, hK6]
  let B2 := b₁.filter fun x => (Kx x).card = 2
  have hB2_ge2 : 2 ≤ B2.card := by
    by_contra hlt
    have hle1 : B2.card ≤ 1 := by omega
    have hsum_le : ∑ x ∈ b₁, (Kx x).card ≤ 2 * B2.card + (b₁ \ B2).card := by
      have hu : b₁ = B2 ∪ (b₁ \ B2) := (union_sdiff_of_subset (filter_subset _ _)).symm
      have hsplit : ∑ x ∈ b₁, (Kx x).card = (∑ x ∈ B2, (Kx x).card) + ∑ x ∈ b₁ \ B2, (Kx x).card := by
        conv_lhs => rw [hu]
        exact sum_union disjoint_sdiff_self_right
      rw [hsplit]
      refine Nat.add_le_add ?_ ?_
      · exact le_of_eq (by
          calc ∑ x ∈ B2, (Kx x).card = ∑ _x ∈ B2, 2 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
            _ = 2 * B2.card := by rw [sum_const, smul_eq_mul, mul_comm])
      · calc ∑ x ∈ b₁ \ B2, (Kx x).card ≤ ∑ _x ∈ b₁ \ B2, 1 := sum_le_sum fun x hx => by
              have hxb := (mem_sdiff.mp hx).1
              have hne2 : (Kx x).card ≠ 2 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxb, h⟩)
              have := hKx_le2 x hxb; omega
          _ = (b₁ \ B2).card := by simp
    have hsd : (b₁ \ B2).card = 4 - B2.card := by rw [card_sdiff_of_subset (filter_subset _ _), hb₁4]
    omega
  obtain ⟨x₁, hx₁B, x₂, hx₂B, hx12⟩ := one_lt_card.mp (by omega : 1 < B2.card)
  have hx₁b : x₁ ∈ b₁ := (mem_filter.mp hx₁B).1
  have hx₂b : x₂ ∈ b₁ := (mem_filter.mp hx₂B).1
  have hKx₁2 : (Kx x₁).card = 2 := (mem_filter.mp hx₁B).2
  have hKx₂2 : (Kx x₂).card = 2 := (mem_filter.mp hx₂B).2
  obtain ⟨A₁, A₂, hA12, hKx₁_eq⟩ := card_eq_two.mp hKx₁2
  obtain ⟨B₁, B₂, hB12, hKx₂_eq⟩ := card_eq_two.mp hKx₂2
  have hA₁_Kx : A₁ ∈ Kx x₁ := hKx₁_eq ▸ mem_insert_self A₁ {A₂}
  have hA₂_Kx : A₂ ∈ Kx x₁ := hKx₁_eq ▸ mem_insert_of_mem (mem_singleton_self A₂)
  have hB₁_Kx : B₁ ∈ Kx x₂ := hKx₂_eq ▸ mem_insert_self B₁ {B₂}
  have hB₂_Kx : B₂ ∈ Kx x₂ := hKx₂_eq ▸ mem_insert_of_mem (mem_singleton_self B₂)
  have hA₁K : A₁ ∈ K := (mem_filter.mp hA₁_Kx).1
  have hA₂K : A₂ ∈ K := (mem_filter.mp hA₂_Kx).1
  have hB₁K : B₁ ∈ K := (mem_filter.mp hB₁_Kx).1
  have hB₂K : B₂ ∈ K := (mem_filter.mp hB₂_Kx).1
  have hx₁A₁ : x₁ ∈ A₁ := (mem_filter.mp hA₁_Kx).2
  have hx₁A₂ : x₁ ∈ A₂ := (mem_filter.mp hA₂_Kx).2
  have hx₂B₁ : x₂ ∈ B₁ := (mem_filter.mp hB₁_Kx).2
  have hx₂B₂ : x₂ ∈ B₂ := (mem_filter.mp hB₂_Kx).2
  -- Helper: any block in K hitting x ∈ b₁ has its erase x disjoint from b₁ and of card 2
  have her_prop : ∀ a ∈ K, ∀ x ∈ b₁, x ∈ a → (a.erase x).card = 2 ∧ Disjoint (a.erase x) b₁ := by
    intro a ha x hxb hxa
    refine ⟨by rw [card_erase_of_mem hxa, hK3 a ha], disjoint_left.mpr fun v hv hvb => ?_⟩
    have hsub : ({x, v} : Finset (Fin 13)) ⊆ a ∩ b₁ :=
      insert_subset (mem_inter.mpr ⟨hxa, hxb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hv).2, hvb⟩))
    have hle := (card_le_card hsub).trans (hlin a (hKL3 ha) b₁ hb₁ (mem_erase.mp (hKT3 ha)).1)
    rw [card_pair (mem_erase.mp hv).1.symm] at hle; omega
  -- Helper: two distinct blocks in K sharing x ∈ b₁ have disjoint erases
  have her_disj : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ x, x ∈ a → x ∈ b → Disjoint (a.erase x) (b.erase x) := by
    intro a ha b hb hne x hxa hxb
    refine disjoint_left.mpr fun v hva hvb => ?_
    have hsub : ({x, v} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨hxa, hxb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hva).2, (mem_erase.mp hvb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (hKL3 ha) b (hKL3 hb) hne)
    rw [card_pair (mem_erase.mp hva).1.symm] at hle; omega
  -- Helper: two blocks in K hitting DIFFERENT vertices of b₁ have intersecting erases
  have her_hit : ∀ a ∈ K, ∀ b ∈ K, ∀ x ∈ b₁, ∀ y ∈ b₁, x ∈ a → y ∈ b → x ≠ y →
      ((a.erase x) ∩ (b.erase y)).Nonempty := by
    intro a ha b hb x hxb y hyb hxa hyb' hxy
    obtain ⟨v, hv⟩ := hclq a ha b hb
    have hva : v ∈ a := (mem_inter.mp hv).1
    have hvb : v ∈ b := (mem_inter.mp hv).2
    have hvx : v ≠ x := fun h => by
      subst h
      have := (her_prop b hb y hyb hyb').2
      exact disjoint_left.mp this (mem_erase.mpr ⟨hxy, hvb⟩) hxb
    have hvy : v ≠ y := fun h => by
      subst h
      have := (her_prop a ha x hxb hxa).2
      exact disjoint_left.mp this (mem_erase.mpr ⟨hxy.symm, hva⟩) hyb
    exact ⟨v, mem_inter.mpr ⟨mem_erase.mpr ⟨hvx, hva⟩, mem_erase.mpr ⟨hvy, hvb⟩⟩⟩
  let e₁ := A₁.erase x₁
  let e₂ := A₂.erase x₁
  let f₁ := B₁.erase x₂
  let f₂ := B₂.erase x₂
  have he₁2 : e₁.card = 2 := (her_prop A₁ hA₁K x₁ hx₁b hx₁A₁).1
  have he₂2 : e₂.card = 2 := (her_prop A₂ hA₂K x₁ hx₁b hx₁A₂).1
  have hf₁2 : f₁.card = 2 := (her_prop B₁ hB₁K x₂ hx₂b hx₂B₁).1
  have hf₂2 : f₂.card = 2 := (her_prop B₂ hB₂K x₂ hx₂b hx₂B₂).1
  have he12_disj : Disjoint e₁ e₂ := her_disj A₁ hA₁K A₂ hA₂K hA12 x₁ hx₁A₁ hx₁A₂
  have hf12_disj : Disjoint f₁ f₂ := her_disj B₁ hB₁K B₂ hB₂K hB12 x₂ hx₂B₁ hx₂B₂
  let U₄ := e₁ ∪ e₂
  have hU₄_card : U₄.card = 4 := by rw [card_union_of_disjoint he12_disj, he₁2, he₂2]
  have hU₄_disj : Disjoint U₄ b₁ :=
    disjoint_union_left.mpr ⟨(her_prop A₁ hA₁K x₁ hx₁b hx₁A₁).2, (her_prop A₂ hA₂K x₁ hx₁b hx₁A₂).2⟩
  -- Any pair hitting both e₁ and e₂ (disjoint) is a subset of U₄
  have hpair_sub_U₄ : ∀ p : Finset (Fin 13), p.card = 2 → (p ∩ e₁).Nonempty → (p ∩ e₂).Nonempty → p ⊆ U₄ := by
    intro p hp2 ⟨u, hu⟩ ⟨v, hv⟩
    have huv : u ≠ v := fun h => disjoint_left.mp he12_disj (mem_inter.mp hu).2 (h ▸ (mem_inter.mp hv).2)
    have hp_eq : ({u, v} : Finset (Fin 13)) = p :=
      eq_of_subset_of_card_le (insert_subset (mem_inter.mp hu).1 (singleton_subset_iff.mpr (mem_inter.mp hv).1))
        (by rw [card_pair huv, hp2])
    rw [← hp_eq]
    exact insert_subset (mem_union_left _ (mem_inter.mp hu).2)
      (singleton_subset_iff.mpr (mem_union_right _ (mem_inter.mp hv).2))
  have hf₁_sub : f₁ ⊆ U₄ := hpair_sub_U₄ f₁ hf₁2
    (by rw [inter_comm]; exact her_hit A₁ hA₁K B₁ hB₁K x₁ hx₁b x₂ hx₂b hx₁A₁ hx₂B₁ hx12)
    (by rw [inter_comm]; exact her_hit A₂ hA₂K B₁ hB₁K x₁ hx₁b x₂ hx₂b hx₁A₂ hx₂B₁ hx12)
  have hf₂_sub : f₂ ⊆ U₄ := hpair_sub_U₄ f₂ hf₂2
    (by rw [inter_comm]; exact her_hit A₁ hA₁K B₂ hB₂K x₁ hx₁b x₂ hx₂b hx₁A₁ hx₂B₂ hx12)
    (by rw [inter_comm]; exact her_hit A₂ hA₂K B₂ hB₂K x₁ hx₁b x₂ hx₂b hx₁A₂ hx₂B₂ hx12)
  have hf_union : f₁ ∪ f₂ = U₄ :=
    eq_of_subset_of_card_le (union_subset hf₁_sub hf₂_sub) (by rw [card_union_of_disjoint hf12_disj, hf₁2, hf₂2, hU₄_card])
  -- Remaining two blocks in K \ (Kx x₁ ∪ Kx x₂)
  let Krest := K \ (Kx x₁ ∪ Kx x₂)
  have hK12_sub : Kx x₁ ∪ Kx x₂ ⊆ K := union_subset (filter_subset _ _) (filter_subset _ _)
  have hK12_disj : Disjoint (Kx x₁) (Kx x₂) := hKx_pw hx₁b hx₂b hx12
  have hKrest_card : Krest.card = 2 := by
    rw [card_sdiff_of_subset hK12_sub, card_union_of_disjoint hK12_disj, hK6, hKx₁2, hKx₂2]
  obtain ⟨C₁, C₂, hC12, hKrest_eq⟩ := card_eq_two.mp hKrest_card
  have hC₁_mem : C₁ ∈ Krest := hKrest_eq ▸ mem_insert_self C₁ {C₂}
  have hC₂_mem : C₂ ∈ Krest := hKrest_eq ▸ mem_insert_of_mem (mem_singleton_self C₂)
  have hC₁K : C₁ ∈ K := (mem_sdiff.mp hC₁_mem).1
  have hC₂K : C₂ ∈ K := (mem_sdiff.mp hC₂_mem).1
  obtain ⟨y₁, hy₁b, hC₁_hit⟩ := hK_hit1 C₁ hC₁K
  obtain ⟨y₂, hy₂b, hC₂_hit⟩ := hK_hit1 C₂ hC₂K
  have hy₁C₁ : y₁ ∈ C₁ := (mem_inter.mp (hC₁_hit ▸ mem_singleton_self y₁)).1
  have hy₂C₂ : y₂ ∈ C₂ := (mem_inter.mp (hC₂_hit ▸ mem_singleton_self y₂)).1
  have hy₁_ne1 : y₁ ≠ x₁ := fun h => (mem_sdiff.mp hC₁_mem).2 (mem_union_left _ (mem_filter.mpr ⟨hC₁K, h ▸ hy₁C₁⟩))
  have hy₁_ne2 : y₁ ≠ x₂ := fun h => (mem_sdiff.mp hC₁_mem).2 (mem_union_right _ (mem_filter.mpr ⟨hC₁K, h ▸ hy₁C₁⟩))
  have hy₂_ne1 : y₂ ≠ x₁ := fun h => (mem_sdiff.mp hC₂_mem).2 (mem_union_left _ (mem_filter.mpr ⟨hC₂K, h ▸ hy₂C₂⟩))
  have hy₂_ne2 : y₂ ≠ x₂ := fun h => (mem_sdiff.mp hC₂_mem).2 (mem_union_right _ (mem_filter.mpr ⟨hC₂K, h ▸ hy₂C₂⟩))
  let g₁ := C₁.erase y₁
  let g₂ := C₂.erase y₂
  have hg₁2 : g₁.card = 2 := (her_prop C₁ hC₁K y₁ hy₁b hy₁C₁).1
  have hg₂2 : g₂.card = 2 := (her_prop C₂ hC₂K y₂ hy₂b hy₂C₂).1
  have hg₁_sub : g₁ ⊆ U₄ := hpair_sub_U₄ g₁ hg₁2
    (by rw [inter_comm]; exact her_hit A₁ hA₁K C₁ hC₁K x₁ hx₁b y₁ hy₁b hx₁A₁ hy₁C₁ hy₁_ne1.symm)
    (by rw [inter_comm]; exact her_hit A₂ hA₂K C₁ hC₁K x₁ hx₁b y₁ hy₁b hx₁A₂ hy₁C₁ hy₁_ne1.symm)
  have hg₂_sub : g₂ ⊆ U₄ := hpair_sub_U₄ g₂ hg₂2
    (by rw [inter_comm]; exact her_hit A₁ hA₁K C₂ hC₂K x₁ hx₁b y₂ hy₂b hx₁A₁ hy₂C₂ hy₂_ne1.symm)
    (by rw [inter_comm]; exact her_hit A₂ hA₂K C₂ hC₂K x₁ hx₁b y₂ hy₂b hx₁A₂ hy₂C₂ hy₂_ne1.symm)
  -- Helper: two distinct blocks in K cannot have the same erase-pair
  have her_ne : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → ∀ x y, a.erase x ≠ b.erase y := by
    intro a ha b hb hne x y heq
    have hsub : a.erase x ⊆ a ∩ b := subset_inter (erase_subset _ _) (heq ▸ erase_subset _ _)
    have hle := (card_le_card hsub).trans (hlin a (hKL3 ha) b (hKL3 hb) hne)
    by_cases hxa : x ∈ a
    · rw [card_erase_of_mem hxa, hK3 a ha] at hle; omega
    · rw [erase_eq_of_notMem hxa, hK3 a ha] at hle; omega
  have hC₁_ne : C₁ ≠ A₁ ∧ C₁ ≠ A₂ ∧ C₁ ≠ B₁ ∧ C₁ ≠ B₂ := ⟨
    fun h => (mem_sdiff.mp hC₁_mem).2 (mem_union_left _ (h ▸ (hKx₁_eq ▸ mem_insert_self A₁ {A₂}))),
    fun h => (mem_sdiff.mp hC₁_mem).2 (mem_union_left _ (h ▸ (hKx₁_eq ▸ mem_insert_of_mem (mem_singleton_self A₂)))),
    fun h => (mem_sdiff.mp hC₁_mem).2 (mem_union_right _ (h ▸ (hKx₂_eq ▸ mem_insert_self B₁ {B₂}))),
    fun h => (mem_sdiff.mp hC₁_mem).2 (mem_union_right _ (h ▸ (hKx₂_eq ▸ mem_insert_of_mem (mem_singleton_self B₂))))⟩
  have hC₂_ne : C₂ ≠ A₁ ∧ C₂ ≠ A₂ ∧ C₂ ≠ B₁ ∧ C₂ ≠ B₂ := ⟨
    fun h => (mem_sdiff.mp hC₂_mem).2 (mem_union_left _ (h ▸ (hKx₁_eq ▸ mem_insert_self A₁ {A₂}))),
    fun h => (mem_sdiff.mp hC₂_mem).2 (mem_union_left _ (h ▸ (hKx₁_eq ▸ mem_insert_of_mem (mem_singleton_self A₂)))),
    fun h => (mem_sdiff.mp hC₂_mem).2 (mem_union_right _ (h ▸ (hKx₂_eq ▸ mem_insert_self B₁ {B₂}))),
    fun h => (mem_sdiff.mp hC₂_mem).2 (mem_union_right _ (h ▸ (hKx₂_eq ▸ mem_insert_of_mem (mem_singleton_self B₂))))⟩
  have hA_ne_B : A₁ ≠ B₁ ∧ A₁ ≠ B₂ ∧ A₂ ≠ B₁ ∧ A₂ ≠ B₂ := ⟨
    fun h => disjoint_left.mp hK12_disj (hKx₁_eq ▸ mem_insert_self A₁ {A₂}) (h ▸ (hKx₂_eq ▸ mem_insert_self B₁ {B₂})),
    fun h => disjoint_left.mp hK12_disj (hKx₁_eq ▸ mem_insert_self A₁ {A₂}) (h ▸ (hKx₂_eq ▸ mem_insert_of_mem (mem_singleton_self B₂))),
    fun h => disjoint_left.mp hK12_disj (hKx₁_eq ▸ mem_insert_of_mem (mem_singleton_self A₂)) (h ▸ (hKx₂_eq ▸ mem_insert_self B₁ {B₂})),
    fun h => disjoint_left.mp hK12_disj (hKx₁_eq ▸ mem_insert_of_mem (mem_singleton_self A₂)) (h ▸ (hKx₂_eq ▸ mem_insert_of_mem (mem_singleton_self B₂)))⟩
  -- Prove Disjoint g₁ g₂!
  have hg12_disj : Disjoint g₁ g₂ := by
    refine disjoint_left.mpr fun a ha1 ha2 => ?_
    have haU : a ∈ U₄ := hg₁_sub ha1
    -- Extract the partner of a in e₁/e₂, f₁/f₂, g₁, g₂
    have hex_part : ∀ p : Finset (Fin 13), p.card = 2 → a ∈ p → ∃ q ∈ p, q ≠ a ∧ p = {a, q} := by
      intro p hp2 hap
      obtain ⟨q, hq_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hap, hp2] : (p.erase a).card = 1)
      have hqm : q ∈ p.erase a := hq_eq ▸ mem_singleton_self q
      refine ⟨q, (mem_erase.mp hqm).2, (mem_erase.mp hqm).1, ?_⟩
      ext z; simp only [mem_insert, mem_singleton]
      constructor
      · intro hzp
        by_cases hza : z = a; exact Or.inl hza
        exact Or.inr (mem_singleton.mp (hq_eq ▸ mem_erase.mpr ⟨hza, hzp⟩))
      · rintro (rfl | rfl); exact hap; exact (mem_erase.mp hqm).2
    obtain ⟨r₁, hr₁g, hr₁a, hg₁_eq⟩ := hex_part g₁ hg₁2 ha1
    obtain ⟨r₂, hr₂g, hr₂a, hg₂_eq⟩ := hex_part g₂ hg₂2 ha2
    have hget_e : ∃ p ∈ U₄, p ≠ a ∧ (({a, p} : Finset (Fin 13)) = e₁ ∨ ({a, p} : Finset (Fin 13)) = e₂) := by
      rcases mem_union.mp haU with hae1 | hae2
      · obtain ⟨p, hpe, hpa, heq⟩ := hex_part e₁ he₁2 hae1
        exact ⟨p, mem_union_left _ hpe, hpa, Or.inl heq.symm⟩
      · obtain ⟨p, hpe, hpa, heq⟩ := hex_part e₂ he₂2 hae2
        exact ⟨p, mem_union_right _ hpe, hpa, Or.inr heq.symm⟩
    have hget_f : ∃ q ∈ U₄, q ≠ a ∧ (({a, q} : Finset (Fin 13)) = f₁ ∨ ({a, q} : Finset (Fin 13)) = f₂) := by
      rcases mem_union.mp (hf_union.symm ▸ haU) with haf1 | haf2
      · obtain ⟨q, hqf, hqa, heq⟩ := hex_part f₁ hf₁2 haf1
        exact ⟨q, hf₁_sub hqf, hqa, Or.inl heq.symm⟩
      · obtain ⟨q, hqf, hqa, heq⟩ := hex_part f₂ hf₂2 haf2
        exact ⟨q, hf₂_sub hqf, hqa, Or.inr heq.symm⟩
    obtain ⟨p, hpU, hpa, hp_ef⟩ := hget_e
    obtain ⟨q, hqU, hqa, hq_ef⟩ := hget_f
    have hpq : p ≠ q := by
      intro h; subst h
      rcases hp_ef with h1 | h1 <;> rcases hq_ef with h2 | h2
      · exact her_ne A₁ hA₁K B₁ hB₁K hA_ne_B.1 x₁ x₂ (h1.symm.trans h2)
      · exact her_ne A₁ hA₁K B₂ hB₂K hA_ne_B.2.1 x₁ x₂ (h1.symm.trans h2)
      · exact her_ne A₂ hA₂K B₁ hB₁K hA_ne_B.2.2.1 x₁ x₂ (h1.symm.trans h2)
      · exact her_ne A₂ hA₂K B₂ hB₂K hA_ne_B.2.2.2 x₁ x₂ (h1.symm.trans h2)
    have hr1_ne_p : r₁ ≠ p := fun h => by
      subst h; rcases hp_ef with h1 | h1
      · exact her_ne C₁ hC₁K A₁ hA₁K hC₁_ne.1 y₁ x₁ (hg₁_eq.trans h1)
      · exact her_ne C₁ hC₁K A₂ hA₂K hC₁_ne.2.1 y₁ x₁ (hg₁_eq.trans h1)
    have hr1_ne_q : r₁ ≠ q := fun h => by
      subst h; rcases hq_ef with h1 | h1
      · exact her_ne C₁ hC₁K B₁ hB₁K hC₁_ne.2.2.1 y₁ x₂ (hg₁_eq.trans h1)
      · exact her_ne C₁ hC₁K B₂ hB₂K hC₁_ne.2.2.2 y₁ x₂ (hg₁_eq.trans h1)
    have hr2_ne_p : r₂ ≠ p := fun h => by
      subst h; rcases hp_ef with h1 | h1
      · exact her_ne C₂ hC₂K A₁ hA₁K hC₂_ne.1 y₂ x₁ (hg₂_eq.trans h1)
      · exact her_ne C₂ hC₂K A₂ hA₂K hC₂_ne.2.1 y₂ x₁ (hg₂_eq.trans h1)
    have hr2_ne_q : r₂ ≠ q := fun h => by
      subst h; rcases hq_ef with h1 | h1
      · exact her_ne C₂ hC₂K B₁ hB₁K hC₂_ne.2.2.1 y₂ x₂ (hg₂_eq.trans h1)
      · exact her_ne C₂ hC₂K B₂ hB₂K hC₂_ne.2.2.2 y₂ x₂ (hg₂_eq.trans h1)
    have hr12 : r₁ = r₂ := by
      let S3 : Finset (Fin 13) := {a, p, q}
      have hS3_sub : S3 ⊆ U₄ := insert_subset haU (insert_subset hpU (singleton_subset_iff.mpr hqU))
      have hS3_card : S3.card = 3 := by
        rw [card_insert_of_notMem (by simp [hpa.symm, hqa.symm]), card_pair hpq]
      have hdiff1 : (U₄ \ S3).card = 1 := by rw [card_sdiff_of_subset hS3_sub, hU₄_card, hS3_card]
      obtain ⟨r0, hr0⟩ := card_eq_one.mp hdiff1
      have h1 : r₁ ∈ U₄ \ S3 := mem_sdiff.mpr ⟨hg₁_sub hr₁g, by simp [S3, hr₁a, hr1_ne_p, hr1_ne_q]⟩
      have h2 : r₂ ∈ U₄ \ S3 := mem_sdiff.mpr ⟨hg₂_sub hr₂g, by simp [S3, hr₂a, hr2_ne_p, hr2_ne_q]⟩
      rw [hr0, mem_singleton] at h1 h2; exact h1.trans h2.symm
    exact her_ne C₁ hC₁K C₂ hC₂K hC12 y₁ y₂ (hg₁_eq.trans (hr12 ▸ hg₂_eq.symm))
  have hg_union : g₁ ∪ g₂ = U₄ :=
    eq_of_subset_of_card_le (union_subset hg₁_sub hg₂_sub) (by rw [card_union_of_disjoint hg12_disj, hg₁2, hg₂2, hU₄_card])
  -- Since C₁, C₂ intersect and g₁, g₂ are disjoint, y₁ = y₂!
  have hy12 : y₁ = y₂ := by
    by_contra hne
    obtain ⟨v, hv⟩ := her_hit C₁ hC₁K C₂ hC₂K y₁ hy₁b y₂ hy₂b hy₁C₁ hy₂C₂ hne
    exact disjoint_left.mp hg12_disj (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have hy₁C₂ : y₁ ∈ C₂ := hy12 ▸ hy₂C₂
  -- Now all 7 vertices of W₇ = {x₁, x₂, y₁} ∪ U₄ have degree 3 in K ∪ {b₁}!
  let Kb := insert b₁ K
  have hKb_sub : Kb ⊆ L3 := insert_subset hb₁ hKL3
  have hKb_card : Kb.card = 7 := by rw [card_insert_of_notMem hb₁notK, hK6]
  let W₇ : Finset (Fin 13) := ({x₁, x₂, y₁} : Finset (Fin 13)) ∪ U₄
  have h3_card : ({x₁, x₂, y₁} : Finset (Fin 13)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hx12, hy₁_ne1.symm]), card_pair hy₁_ne2.symm]
  have h3_disj_U₄ : Disjoint ({x₁, x₂, y₁} : Finset (Fin 13)) U₄ := by
    refine disjoint_left.mpr fun v hv hvU => disjoint_right.mp hU₄_disj ?_ hvU
    rcases mem_insert.mp hv with rfl | h1
    · exact hx₁b
    · rcases mem_insert.mp h1 with rfl | h2
      · exact hx₂b
      · rw [mem_singleton.mp h2]; exact hy₁b
  have hW₇_card : W₇.card = 7 := by rw [card_union_of_disjoint h3_disj_U₄, h3_card, hU₄_card]
  have hdeg_W₇ : ∀ v ∈ W₇, 3 ≤ (Kb.filter fun b => v ∈ b).card := by
    intro v hv
    rcases mem_union.mp hv with h3 | hvU
    · rcases mem_insert.mp h3 with rfl | h2
      · have hsub : ({b₁, A₁, A₂} : Finset Block13) ⊆ Kb.filter fun b => v ∈ b := by
          intro b hb; rcases mem_insert.mp hb with rfl | h
          · exact mem_filter.mpr ⟨mem_insert_self _ _, hx₁b⟩
          · rcases mem_insert.mp h with rfl | h'
            · exact mem_filter.mpr ⟨mem_insert_of_mem hA₁K, hx₁A₁⟩
            · rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_insert_of_mem hA₂K, hx₁A₂⟩
        have hc3 : ({b₁, A₁, A₂} : Finset Block13).card = 3 := by
          rw [card_insert_of_notMem (by
            intro h; rcases mem_insert.mp h with h1 | h2
            · exact hb₁notK (h1 ▸ hA₁K)
            · exact hb₁notK (mem_singleton.mp h2 ▸ hA₂K)), card_pair hA12]
        exact hc3 ▸ card_le_card hsub
      · rcases mem_insert.mp h2 with rfl | h1
        · have hsub : ({b₁, B₁, B₂} : Finset Block13) ⊆ Kb.filter fun b => v ∈ b := by
            intro b hb; rcases mem_insert.mp hb with rfl | h
            · exact mem_filter.mpr ⟨mem_insert_self _ _, hx₂b⟩
            · rcases mem_insert.mp h with rfl | h'
              · exact mem_filter.mpr ⟨mem_insert_of_mem hB₁K, hx₂B₁⟩
              · rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_insert_of_mem hB₂K, hx₂B₂⟩
          have hc3 : ({b₁, B₁, B₂} : Finset Block13).card = 3 := by
            rw [card_insert_of_notMem (by
              intro h; rcases mem_insert.mp h with h1 | h2
              · exact hb₁notK (h1 ▸ hB₁K)
              · exact hb₁notK (mem_singleton.mp h2 ▸ hB₂K)), card_pair hB12]
          exact hc3 ▸ card_le_card hsub
        · rw [mem_singleton.mp h1]
          have hsub : ({b₁, C₁, C₂} : Finset Block13) ⊆ Kb.filter fun b => y₁ ∈ b := by
            intro b hb; rcases mem_insert.mp hb with rfl | h
            · exact mem_filter.mpr ⟨mem_insert_self _ _, hy₁b⟩
            · rcases mem_insert.mp h with rfl | h'
              · exact mem_filter.mpr ⟨mem_insert_of_mem hC₁K, hy₁C₁⟩
              · rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_insert_of_mem hC₂K, hy₁C₂⟩
          have hc3 : ({b₁, C₁, C₂} : Finset Block13).card = 3 := by
            rw [card_insert_of_notMem (by
              intro h; rcases mem_insert.mp h with h1 | h2
              · exact hb₁notK (h1 ▸ hC₁K)
              · exact hb₁notK (mem_singleton.mp h2 ▸ hC₂K)), card_pair hC12]
          exact hc3 ▸ card_le_card hsub
    · obtain ⟨a, ha1, hva⟩ : ∃ a ∈ Kx x₁, v ∈ a := by
        rcases mem_union.mp hvU with hv1 | hv2
        · exact ⟨A₁, hKx₁_eq ▸ mem_insert_self A₁ {A₂}, (mem_erase.mp hv1).2⟩
        · exact ⟨A₂, hKx₁_eq ▸ mem_insert_of_mem (mem_singleton_self A₂), (mem_erase.mp hv2).2⟩
      obtain ⟨b, hb2, hvb⟩ : ∃ b ∈ Kx x₂, v ∈ b := by
        rcases mem_union.mp (hf_union.symm ▸ hvU) with hv1 | hv2
        · exact ⟨B₁, hKx₂_eq ▸ mem_insert_self B₁ {B₂}, (mem_erase.mp hv1).2⟩
        · exact ⟨B₂, hKx₂_eq ▸ mem_insert_of_mem (mem_singleton_self B₂), (mem_erase.mp hv2).2⟩
      obtain ⟨c, hc3, hvc⟩ : ∃ c ∈ Krest, v ∈ c := by
        rcases mem_union.mp (hg_union.symm ▸ hvU) with hv1 | hv2
        · exact ⟨C₁, hC₁_mem, (mem_erase.mp hv1).2⟩
        · exact ⟨C₂, hC₂_mem, (mem_erase.mp hv2).2⟩
      have hab : a ≠ b := fun h => disjoint_left.mp hK12_disj ha1 (h ▸ hb2)
      have hac : a ≠ c := fun h => (mem_sdiff.mp hc3).2 (mem_union_left _ (h ▸ ha1))
      have hbc : b ≠ c := fun h => (mem_sdiff.mp hc3).2 (mem_union_right _ (h ▸ hb2))
      have hsub : ({a, b, c} : Finset Block13) ⊆ Kb.filter fun d => v ∈ d := by
        intro d hd; rcases mem_insert.mp hd with rfl | h
        · exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp ha1).1, hva⟩
        · rcases mem_insert.mp h with rfl | h'
          · exact mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hb2).1, hvb⟩
          · rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hc3).1, hvc⟩
      have hc3' : ({a, b, c} : Finset Block13).card = 3 := by
        rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
      exact hc3' ▸ card_le_card hsub
  let R₆ : Finset (Fin 13) := univ \ W₇
  have hR₆_card : R₆.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ W₇), card_univ, Fintype.card_fin, hW₇_card]
  let rem := L3 \ Kb
  have hrem_card : rem.card = 5 := by rw [card_sdiff_of_subset hKb_sub, hcard12, hKb_card]
  have hrem3 : ∀ b ∈ rem, b.card = 3 := fun b hb =>
    hother3 b (mem_sdiff.mp hb).1 (fun h => (mem_sdiff.mp hb).2 (h ▸ mem_insert_self b₁ K))
  have hrem_sub : ∀ b ∈ rem, b ⊆ R₆ := by
    intro b hb v hvb
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvW => ?_⟩
    have hbL3 : b ∈ L3 := (mem_sdiff.mp hb).1
    have hbnot : b ∉ Kb := (mem_sdiff.mp hb).2
    have hsub : insert b (Kb.filter fun a => v ∈ a) ⊆ L3.filter fun a => v ∈ a := by
      intro a ha
      rcases mem_insert.mp ha with rfl | haKb
      · exact mem_filter.mpr ⟨hbL3, hvb⟩
      · exact mem_filter.mpr ⟨hKb_sub (mem_filter.mp haKb).1, (mem_filter.mp haKb).2⟩
    have hnm : b ∉ Kb.filter (fun a => v ∈ a) := fun h => hbnot (mem_filter.mp h).1
    have hc := (card_le_card hsub).trans (hdeg3 v)
    rw [card_insert_of_notMem hnm] at hc
    have := hdeg_W₇ v hvW; omega
  have hdegR : ∀ v ∈ R₆, (rem.filter fun b => v ∈ b).card ≤ 2 := by
    intro v hvR
    let Sv := rem.filter fun b => v ∈ b
    have hpw : (Sv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_sdiff.mp (mem_filter.mp ha).1).1
        b (mem_sdiff.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hsub : Sv.biUnion (fun b => b.erase v) ⊆ R₆.erase v := by
      intro x hx
      obtain ⟨b, hbSv, hxb⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, hrem_sub b (mem_filter.mp hbSv).1 (mem_erase.mp hxb).2⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem hvR, hR₆_card] at hc
    have h2Sv : ∑ b ∈ Sv, (b.erase v).card = 2 * Sv.card := by
      calc _ = ∑ _b ∈ Sv, 2 := sum_congr rfl fun b hb => by
              rw [card_erase_of_mem (mem_filter.mp hb).2, hrem3 b (mem_filter.mp hb).1]
        _ = 2 * Sv.card := by rw [sum_const, smul_eq_mul, mul_comm]
    change Sv.card ≤ 2; omega
  have hcnt : 3 * rem.card ≤ 12 := by
    calc 3 * rem.card = ∑ _b ∈ rem, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ b ∈ rem, b.card := sum_congr rfl fun b hb => (hrem3 b hb).symm
      _ = ∑ b ∈ rem, ∑ v ∈ R₆, if v ∈ b then 1 else 0 := sum_congr rfl fun b hb => by
            rw [← card_filter]
            have heq : R₆.filter (fun v => v ∈ b) = b := by
              ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hrem_sub b hb hv
            rw [heq]
      _ = ∑ v ∈ R₆, ∑ b ∈ rem, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ v ∈ R₆, (rem.filter fun b => v ∈ b).card := sum_congr rfl fun v _ => by rw [card_filter]
      _ ≤ ∑ _v ∈ R₆, 2 := sum_le_sum hdegR
      _ = 12 := by rw [sum_const, smul_eq_mul, hR₆_card]
  omega

set_option maxHeartbeats 1600000 in
/-- Degree-list Brooks 6-coloring of `L3` (`|L3| = 12`, unique 4-block `b₁` in color 0, `Δ_{L3} ≤ 3`). -/
private lemma exists_six_coloring_n4_1 (L3 : Finset Block13) (b₁ : Block13)
    (hb₁ : b₁ ∈ L3) (hb₁4 : b₁.card = 4)
    (hother3 : ∀ b ∈ L3, b ≠ b₁ → b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard12 : L3.card = 12)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∃ c : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let T3 := L3.erase b₁
  have hT3_card : T3.card = 11 := by rw [card_erase_of_mem hb₁, hcard12]
  have hnoK7 := no_K7_in_T3 L3 b₁ hb₁ hb₁4 hother3 hlin hcard12 hdeg3
  have hnoK6 := no_K6_in_Nb1 L3 b₁ hb₁ hb₁4 hother3 hlin hcard12 hdeg3
  -- Allowed color palette for each a ∈ T3: {1..5} if a hits b₁, {0..5} if a is disjoint from b₁
  let pal (a : Block13) : Finset (Fin 6) :=
    if (a ∩ b₁).Nonempty then univ.erase 0 else univ
  have hpal_card : ∀ a : Block13, (pal a).card = if (a ∩ b₁).Nonempty then 5 else 6 := by
    intro a; dsimp only [pal]; split_ifs
    · rw [card_erase_of_mem (mem_univ (0 : Fin 6)), card_univ, Fintype.card_fin]
    · rw [card_univ, Fintype.card_fin]
  have hone_mem : ∀ a : Block13, (1 : Fin 6) ∈ pal a := fun a => by
    dsimp only [pal]; split_ifs
    · exact mem_erase.mpr ⟨by decide, mem_univ _⟩
    · exact mem_univ _
  have hdeg_T3 : ∀ a ∈ T3, ((T3.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ (pal a).card := by
    intro a haT
    have haL3 : a ∈ L3 := mem_of_mem_erase haT
    have hane : a ≠ b₁ := (mem_erase.mp haT).1
    have ha3 : a.card = 3 := hother3 a haL3 hane
    have hsub : (T3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
        a.biUnion fun v => (T3.erase a).filter fun b => v ∈ b := by
      intro b hb; obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_inter.mp hv).2⟩⟩
    have hpt_le : ∀ v ∈ a, ((T3.erase a).filter fun b => v ∈ b).card ≤ if v ∈ b₁ then 1 else 2 := by
      intro v hva
      have heq : (T3.erase a).filter (fun b => v ∈ b) = ((L3.filter fun b => v ∈ b).erase b₁).erase a := by
        ext b; simp only [T3, mem_filter, mem_erase]; tauto
      rw [heq]
      have ha_in : a ∈ (L3.filter fun b => v ∈ b).erase b₁ :=
        mem_erase.mpr ⟨hane, mem_filter.mpr ⟨haL3, hva⟩⟩
      rw [card_erase_of_mem ha_in]
      split_ifs with hvb₁
      · rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁, hvb₁⟩)]; have := hdeg3 v; omega
      · have hle : ((L3.filter fun b => v ∈ b).erase b₁).card ≤ (L3.filter fun b => v ∈ b).card := card_erase_le
        have hle3 : (L3.filter fun b => v ∈ b).card ≤ 3 := hdeg3 v; omega
    have hbd := (card_le_card hsub).trans card_biUnion_le
    rw [hpal_card a]
    split_ifs with hhit
    · obtain ⟨v₀, hv₀⟩ := hhit
      have hv₀a : v₀ ∈ a := (mem_inter.mp hv₀).1
      have hv₀b : v₀ ∈ b₁ := (mem_inter.mp hv₀).2
      have hsum5 : ∑ v ∈ a, ((T3.erase a).filter fun b => v ∈ b).card ≤ 5 := by
        rw [← add_sum_erase a (fun v => ((T3.erase a).filter fun b => v ∈ b).card) hv₀a]
        have h1 := hpt_le v₀ hv₀a; rw [if_pos hv₀b] at h1
        have hrest : ∑ v ∈ a.erase v₀, ((T3.erase a).filter fun b => v ∈ b).card ≤ 4 := by
          calc _ ≤ ∑ _v ∈ a.erase v₀, 2 := sum_le_sum fun v hv => by
                  have := hpt_le v (mem_of_mem_erase hv); split_ifs at this <;> omega
            _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv₀a, ha3]
        omega
      omega
    · have hsum6 : ∑ v ∈ a, ((T3.erase a).filter fun b => v ∈ b).card ≤ 6 := by
        calc _ ≤ ∑ _v ∈ a, 2 := sum_le_sum fun v hv => by
                have := hpt_le v hv; split_ifs at this <;> omega
          _ = 6 := by rw [sum_const, smul_eq_mul, ha3]
      omega
  -- List-color every subset U ⊆ T3 with palette `pal`
  have hgeneral : ∀ n : ℕ, ∀ U : Finset Block13, U.card = n → U ⊆ T3 →
      ∃ c : ↑U → Fin 6, (∀ A : ↑U, c A ∈ pal A.1) ∧
        (∀ A B : ↑U, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUcard hUT
      by_cases hlt : ∃ a ∈ U, ((U.erase a).filter fun b => (a ∩ b).Nonempty).card < (pal a).card
      · obtain ⟨a, haU, hdega⟩ := hlt
        have her_card : (U.erase a).card < n := by
          have hpos : 0 < U.card := card_pos.mpr ⟨a, haU⟩
          rw [card_erase_of_mem haU]; omega
        obtain ⟨c', hc'pal, hc'prop⟩ := ih (U.erase a).card her_card (U.erase a) rfl ((erase_subset a U).trans hUT)
        let nbrs := (U.erase a).filter fun b => (a ∩ b).Nonempty
        let used : Finset (Fin 6) := nbrs.attach.image fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩
        have hused_lt : used.card < (pal a).card := by
          have h1 : used.card ≤ nbrs.card := card_image_le.trans (by rw [card_attach])
          dsimp only [nbrs] at h1; omega
        have hex_col : ∃ col ∈ pal a, col ∉ used := by
          by_contra hall; push Not at hall
          have hsub : pal a ⊆ used := fun col hcol => hall col hcol
          have := card_le_card hsub; omega
        obtain ⟨col, hcol_pal, hcol_not⟩ := hex_col
        refine ⟨fun B => if h : B.1 = a then col else c' ⟨B.1, mem_erase.mpr ⟨h, B.2⟩⟩, ?_, ?_⟩
        · intro B; by_cases hB : B.1 = a
          · simp only [dif_pos hB]; exact hB ▸ hcol_pal
          · simp only [dif_neg hB]; exact hc'pal ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
        · intro A B hne hinter
          by_cases hA : A.1 = a
          · have hB : B.1 ≠ a := fun h => hne (Subtype.ext (hA.trans h.symm))
            simp only [dif_pos hA, dif_neg hB]
            intro heq; apply hcol_not
            exact mem_image.mpr ⟨⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
          · by_cases hB : B.1 = a
            · simp only [dif_neg hA, dif_pos hB]
              intro heq; apply hcol_not
              exact mem_image.mpr ⟨⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA, A.2⟩, by rw [inter_comm]; exact hB ▸ hinter⟩⟩, mem_attach _ _, heq⟩
            · simp only [dif_neg hA, dif_neg hB]
              exact hc'prop ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
                (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U.erase a) → Block13) h))) hinter
      · have htight : ∀ a ∈ U, ((U.erase a).filter fun b => (a ∩ b).Nonempty).card = (pal a).card := by
          intro a haU
          have hge : (pal a).card ≤ ((U.erase a).filter fun b => (a ∩ b).Nonempty).card := by
            by_contra hlt'; exact hlt ⟨a, haU, by omega⟩
          have hle : ((U.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ (pal a).card :=
            (card_le_card (filter_subset_filter _ (erase_subset_erase a hUT))).trans (hdeg_T3 a (hUT haU))
          omega
        have hpal_56 : ∀ a ∈ U, 5 ≤ (pal a).card ∧ (pal a).card ≤ 6 := fun a _ => by
          rw [hpal_card a]; split_ifs <;> omega
        by_cases hU0 : U.card = 0
        · have hUem : U = ∅ := card_eq_zero.mp hU0
          have hem : ∀ A : ↑U, False := fun A => notMem_empty A.1 (hUem ▸ A.2)
          exact ⟨fun A => (hem A).elim, fun A => (hem A).elim, fun A => (hem A).elim⟩
        have hUle11 : U.card ≤ 11 := (card_le_card hUT).trans (by omega)
        have hex_nonadj : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬ (x ∩ y).Nonempty := by
          by_contra hall; push Not at hall
          have hclq : ∀ a ∈ U, ∀ b ∈ U, (a ∩ b).Nonempty := fun a ha b hb => by
            by_cases hab : a = b
            · subst hab
              have h3 := hother3 a (mem_of_mem_erase (hUT ha)) (mem_erase.mp (hUT ha)).1
              simpa [inter_self] using card_pos.mp (by omega : 0 < a.card)
            · exact hall a ha b hb hab
          have hcard_eq : ∀ a ∈ U, U.card = (pal a).card + 1 := by
            intro a ha
            have hfe : (U.erase a).filter (fun b => (a ∩ b).Nonempty) = U.erase a := by
              ext b; simp only [mem_filter, and_iff_left_iff_imp]
              intro hb; exact hclq a ha b (mem_of_mem_erase hb)
            have ht := htight a ha; rw [hfe, card_erase_of_mem ha] at ht
            have := card_pos.mpr ⟨a, ha⟩; omega
          by_cases hdisj : ∃ a ∈ U, ¬ (a ∩ b₁).Nonempty
          · obtain ⟨a, haU, hna⟩ := hdisj
            have hU7 : U.card = 7 := by have := hcard_eq a haU; rw [hpal_card a, if_neg hna] at this; exact this
            exact hnoK7 U hUT hU7 hclq
          · push Not at hdisj
            obtain ⟨a, haU⟩ := card_pos.mp (by omega : 0 < U.card)
            have hU6 : U.card = 6 := by have := hcard_eq a haU; rw [hpal_card a, if_pos (hdisj a haU)] at this; exact this
            have hUN : U ⊆ T3.filter (fun b => (b ∩ b₁).Nonempty) := fun b hb => mem_filter.mpr ⟨hUT hb, hdisj b hb⟩
            exact hnoK6 U hUN hU6 hclq
        obtain ⟨x, hxU, y, hyU, hxy_ne, hxy_disj⟩ := hex_nonadj
        let Nx := (U.erase x).filter fun b => (x ∩ b).Nonempty
        let Ny := (U.erase y).filter fun b => (y ∩ b).Nonempty
        let V := (U.erase x).erase y
        have hV_card : V.card = U.card - 2 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hxy_ne.symm, hyU⟩), card_erase_of_mem hxU]; omega
        have hNx_sub : Nx ⊆ V := fun b hb => by
          have hbU : b ∈ U := mem_of_mem_erase (mem_filter.mp hb).1
          have hbx : b ≠ x := (mem_erase.mp (mem_filter.mp hb).1).1
          have hby : b ≠ y := fun h => hxy_disj (h ▸ (mem_filter.mp hb).2)
          exact mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbU⟩⟩
        have hNy_sub : Ny ⊆ V := fun b hb => by
          have hbU : b ∈ U := mem_of_mem_erase (mem_filter.mp hb).1
          have hby : b ≠ y := (mem_erase.mp (mem_filter.mp hb).1).1
          have hbx : b ≠ x := fun h => hxy_disj (by rw [inter_comm]; exact h ▸ (mem_filter.mp hb).2)
          exact mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbU⟩⟩
        have hNx_56 : 5 ≤ Nx.card ∧ Nx.card ≤ 6 := by rw [htight x hxU]; exact hpal_56 x hxU
        have hNy_56 : 5 ≤ Ny.card ∧ Ny.card ≤ 6 := by rw [htight y hyU]; exact hpal_56 y hyU
        have hNxy_ne : (Nx ∩ Ny).Nonempty := by
          have hu := card_union_add_card_inter Nx Ny
          have hle := card_le_card (union_subset hNx_sub hNy_sub)
          exact card_pos.mp (by omega)
        obtain ⟨z, hzxy⟩ := hNxy_ne
        have hzV : z ∈ V := hNx_sub (mem_inter.mp hzxy).1
        -- Since |V| <= 9 and every vertex in V has deg_U >= 5, V is connected!
        have hV_conn : ∀ A ⊆ V, A.Nonempty → (V \ A).Nonempty →
            ∃ a ∈ A, ∃ b ∈ V \ A, (a ∩ b).Nonempty := by
          intro A hAV hAne hBne
          by_contra hno_ex
          have hno_edge : ∀ a ∈ A, ∀ b ∈ V \ A, ¬ (a ∩ b).Nonempty := fun a ha b hb h => hno_ex ⟨a, ha, b, hb, h⟩
          let B := V \ A
          have hAB_sum : A.card + B.card = V.card := by
            have := card_sdiff_add_card_eq_card hAV; dsimp only [B]; omega
          have hdeg_xy : ∀ (W : Finset Block13), W ⊆ V →
              (∀ w ∈ W, ∀ v ∈ V \ W, ¬ (w ∩ v).Nonempty) →
              ∀ w ∈ W, 5 - (W.card - 1) ≤ (if w ∈ Nx then 1 else 0) + (if w ∈ Ny then 1 else 0) := by
            intro W hWV hiso w hwW
            have hwV : w ∈ V := hWV hwW
            have hwU : w ∈ U := mem_of_mem_erase (mem_of_mem_erase hwV)
            have hwx : w ≠ x := (mem_erase.mp (mem_of_mem_erase hwV)).1
            have hwy : w ≠ y := (mem_erase.mp hwV).1
            let Nw := (U.erase w).filter fun b => (w ∩ b).Nonempty
            have hNw_sub : Nw ⊆ (W.erase w) ∪ (if w ∈ Nx then {x} else ∅) ∪ (if w ∈ Ny then {y} else ∅) := by
              intro b hb
              have hbU : b ∈ U := mem_of_mem_erase (mem_filter.mp hb).1
              have hbw : b ≠ w := (mem_erase.mp (mem_filter.mp hb).1).1
              have hwb : (w ∩ b).Nonempty := (mem_filter.mp hb).2
              by_cases hbx : b = x
              · subst hbx
                have hwNx : w ∈ Nx := mem_filter.mpr ⟨mem_erase.mpr ⟨hwx, hwU⟩, by rw [inter_comm]; exact hwb⟩
                exact mem_union_left _ (mem_union_right _ (by simp [hwNx]))
              · by_cases hby : b = y
                · subst hby
                  have hwNy : w ∈ Ny := mem_filter.mpr ⟨mem_erase.mpr ⟨hwy, hwU⟩, by rw [inter_comm]; exact hwb⟩
                  exact mem_union_right _ (by simp [hwNy])
                · have hbV : b ∈ V := mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbU⟩⟩
                  by_cases hbW : b ∈ W
                  · exact mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hbw, hbW⟩))
                  · exact (hiso w hwW b (mem_sdiff.mpr ⟨hbV, hbW⟩) hwb).elim
            have hc := (card_le_card hNw_sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
            have h5 : 5 ≤ Nw.card := by rw [htight w hwU]; exact (hpal_56 w hwU).1
            rw [card_erase_of_mem hwW] at hc
            have hix : (if w ∈ Nx then ({x} : Finset Block13) else ∅).card = if w ∈ Nx then 1 else 0 := by
              split_ifs <;> simp
            have hiy : (if w ∈ Ny then ({y} : Finset Block13) else ∅).card = if w ∈ Ny then 1 else 0 := by
              split_ifs <;> simp
            rw [hix, hiy] at hc; omega
          have hB_iso : ∀ w ∈ B, ∀ v ∈ V \ B, ¬ (w ∩ v).Nonempty := by
            intro w hwB v hvVB hhit
            have hvA : v ∈ A := by
              by_contra hnotA; exact (mem_sdiff.mp hvVB).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hvVB).1, hnotA⟩)
            exact hno_edge v hvA w hwB (by rw [inter_comm]; exact hhit)
          have hsum_xy : ∀ (W : Finset Block13), W ⊆ V →
              (∀ w ∈ W, ∀ v ∈ V \ W, ¬ (w ∩ v).Nonempty) →
              W.card * (6 - W.card) ≤ (W ∩ Nx).card + (W ∩ Ny).card := by
            intro W hWV hiso
            by_cases hW0 : W.card = 0
            · simp [hW0]
            · calc W.card * (6 - W.card) = ∑ _w ∈ W, (5 - (W.card - 1)) := by
                      rw [sum_const, smul_eq_mul]; congr 1; omega
                _ ≤ ∑ w ∈ W, ((if w ∈ Nx then 1 else 0) + (if w ∈ Ny then 1 else 0)) :=
                      sum_le_sum fun w hw => hdeg_xy W hWV hiso w hw
                _ = (∑ w ∈ W, if w ∈ Nx then 1 else 0) + (∑ w ∈ W, if w ∈ Ny then 1 else 0) := sum_add_distrib
                _ = (W ∩ Nx).card + (W ∩ Ny).card := by
                      rw [← card_filter, ← card_filter]
                      have h1 : W.filter (fun w => w ∈ Nx) = W ∩ Nx := by ext w; simp [mem_inter]
                      have h2 : W.filter (fun w => w ∈ Ny) = W ∩ Ny := by ext w; simp [mem_inter]
                      rw [h1, h2]
          have hA_bd := hsum_xy A hAV hno_edge
          have hB_bd := hsum_xy B sdiff_subset hB_iso
          have htot_xy : (A ∩ Nx).card + (B ∩ Nx).card + ((A ∩ Ny).card + (B ∩ Ny).card) ≤ 12 := by
            have hdx : Disjoint (A ∩ Nx) (B ∩ Nx) :=
              disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
            have hdy : Disjoint (A ∩ Ny) (B ∩ Ny) :=
              disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left
            have hxle := card_le_card (union_subset (inter_subset_right (s₁ := A) (s₂ := Nx)) (inter_subset_right (s₁ := B) (s₂ := Nx)))
            have hyle := card_le_card (union_subset (inter_subset_right (s₁ := A) (s₂ := Ny)) (inter_subset_right (s₁ := B) (s₂ := Ny)))
            rw [card_union_of_disjoint hdx] at hxle
            rw [card_union_of_disjoint hdy] at hyle; omega
          have hApos : 1 ≤ A.card := card_pos.mpr hAne
          have hBpos : 1 ≤ B.card := card_pos.mpr hBne
          have hA_ge4 : 4 ≤ A.card := by
            have h1 : (A ∩ Nx).card ≤ A.card := card_le_card inter_subset_left
            have h2 : (A ∩ Ny).card ≤ A.card := card_le_card inter_subset_left
            by_contra hlt'
            have : A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
            rcases this with h | h | h <;> (rw [h] at hA_bd h1 h2; omega)
          have hB_ge4 : 4 ≤ B.card := by
            have h1 : (B ∩ Nx).card ≤ B.card := card_le_card inter_subset_left
            have h2 : (B ∩ Ny).card ≤ B.card := card_le_card inter_subset_left
            by_contra hlt'
            have : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
            rcases this with h | h | h <;> (rw [h] at hB_bd h1 h2; omega)
          have hA_45 : A.card = 4 ∨ A.card = 5 := by omega
          have hB_45 : B.card = 4 ∨ B.card = 5 := by omega
          rcases hA_45 with hA | hA <;> rcases hB_45 with hB | hB <;>
            (rw [hA] at hA_bd; rw [hB] at hB_bd; omega)
        let step : Finset Block13 → Finset Block13 := fun R =>
          R ∪ V.filter fun v => ∃ u ∈ R, (u ∩ v).Nonempty
        let shell : ℕ → Finset Block13 := fun d => Nat.rec {z} (fun _ R => step R) d
        have hshell_sub : ∀ d, shell d ⊆ V := by
          intro d; induction d with
          | zero => exact singleton_subset_iff.mpr hzV
          | succ d ih => exact union_subset ih (filter_subset _ _)
        have hshell_mono : ∀ d, shell d ⊆ shell (d + 1) := fun _ => subset_union_left
        have hshell_ne : ∀ d, (shell d).Nonempty := by
          intro d; induction d with
          | zero => exact ⟨z, mem_singleton_self z⟩
          | succ d ih => obtain ⟨w, hw⟩ := ih; exact ⟨w, subset_union_left hw⟩
        have hshell_strict : ∀ d, shell d ≠ V → (shell d).card < (shell (d + 1)).card := by
          intro d hne
          have hBne : (V \ shell d).Nonempty := by
            by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
            exact hne (Subset.antisymm (hshell_sub d) hem)
          obtain ⟨u, hu, v, hv, huv⟩ := hV_conn (shell d) (hshell_sub d) (hshell_ne d) hBne
          have hv1 : v ∈ shell (d + 1) := mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, u, hu, huv⟩)
          have hss : shell d ⊂ shell (d + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hshell_mono d, fun heq => (mem_sdiff.mp hv).2 (heq ▸ hv1)⟩
          exact card_lt_card hss
        have hshell_all : shell 11 = V := by
          apply Classical.byContradiction
          intro hne
          have hstep_ge : ∀ d ≤ 11, d + 1 ≤ (shell d).card := by
            intro d hd; induction d with
            | zero => simp [shell]
            | succ d ih =>
              have hne_d : shell d ≠ V := fun h => by
                have hst : ∀ k, shell (d + k) = V := by
                  intro k; induction k with
                  | zero => exact h
                  | succ k ihk => exact Subset.antisymm (hshell_sub (d + (k + 1))) (by rw [← Nat.add_assoc]; exact ihk ▸ hshell_mono (d + k))
                have := hst (11 - d); rw [show d + (11 - d) = 11 by omega] at this; exact hne this
              have := hshell_strict d hne_d; have := ih (by omega); omega
          have h12 := hstep_ge 11 le_rfl; have hle := card_le_card (hshell_sub 11); omega
        let Dset (v : Block13) : Finset ℕ := @Finset.filter ℕ (fun d => v ∈ shell d) (Classical.decPred _) (range 12)
        have hDset_mem : ∀ (v : Block13) (d : ℕ), d ∈ Dset v ↔ d < 12 ∧ v ∈ shell d := fun v d => by
          dsimp only [Dset]; rw [@Finset.mem_filter ℕ (fun d => v ∈ shell d) (Classical.decPred _) (range 12) d, mem_range]
        let dist0 (v : Block13) : ℕ :=
          if h : v ∈ V then (Dset v).min' ⟨11, (hDset_mem v 11).mpr ⟨by omega, hshell_all.symm ▸ h⟩⟩ else 12
        have hdist_mem : ∀ v ∈ V, v ∈ shell (dist0 v) := fun v hv => by
          simp only [dist0, dif_pos hv]; exact ((hDset_mem v _).mp (min'_mem (Dset v) _)).2
        have hdist_le : ∀ v ∈ V, ∀ d ≤ 11, v ∈ shell d → dist0 v ≤ d := fun v hv d hd hvd => by
          simp only [dist0, dif_pos hv]; exact min'_le (Dset v) d ((hDset_mem v d).mpr ⟨by omega, hvd⟩)
        have hdist_z : dist0 z = 0 := Nat.eq_zero_of_le_zero (hdist_le z hzV 0 (by omega) (mem_singleton_self z))
        have hdist_prev : ∀ v ∈ V, v ≠ z → ∃ u ∈ V, dist0 u < dist0 v ∧ (u ∩ v).Nonempty := by
          intro v hv hne_z
          have hpos : 0 < dist0 v := by
            by_contra h0; have hd0 : dist0 v = 0 := by omega
            have hm := hdist_mem v hv; rw [hd0] at hm; exact hne_z (mem_singleton.mp hm)
          obtain ⟨d, hd⟩ : ∃ d, dist0 v = d + 1 := ⟨dist0 v - 1, by omega⟩
          have hv_sd1 : v ∈ shell (d + 1) := hd ▸ hdist_mem v hv
          have hlt12 : dist0 v < 12 := by simp only [dist0, dif_pos hv]; exact ((hDset_mem v _).mp (min'_mem (Dset v) _)).1
          have hv_not_sd : v ∉ shell d := fun h => by have := hdist_le v hv d (by omega) h; omega
          rcases mem_union.mp hv_sd1 with h0 | h1
          · exact (hv_not_sd h0).elim
          · obtain ⟨_, u, hu, huv⟩ := mem_filter.mp h1
            have huV : u ∈ V := hshell_sub d hu
            have hdu : dist0 u ≤ d := hdist_le u huV d (by omega) hu
            exact ⟨u, huV, by omega, huv⟩
        have hbuild : ∀ k : ℕ, ∀ A ⊆ V, z ∈ A →
            (∀ v ∈ A, ∀ u ∈ V, dist0 u < dist0 v → u ∈ A) →
            (U \ A).card = k →
            ∃ c : ↑(U \ A) → Fin 6,
              (∀ B : ↑(U \ A), c B ∈ pal B.1) ∧
              (∀ B : ↑(U \ A), (B.1 = x ∨ B.1 = y) → c B = 1) ∧
              (∀ B₁ B₂ : ↑(U \ A), B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → c B₁ ≠ c B₂) := by
          intro k
          induction k with
          | zero =>
            intro A hAV _ _ hk0
            have hxnotA : x ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase (hAV h))).1 rfl
            have hpos : 0 < (U \ A).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxU, hxnotA⟩⟩
            omega
          | succ k ih =>
            intro A hAV hzA hdown hk
            by_cases hA_eq_V : A = V
            · have hUV : U \ A = {x, y} := by
                rw [hA_eq_V]; ext b; simp only [V, mem_sdiff, mem_erase, mem_insert, mem_singleton]
                by_cases hbx : b = x <;> by_cases hby : b = y <;> simp [hbx, hby, hxU, hyU]
              refine ⟨fun _ => 1, fun B => hone_mem B.1, fun _ _ => rfl, fun B₁ B₂ hne hinter => ?_⟩
              exfalso
              have h1 : B₁.1 = x ∨ B₁.1 = y := by have hm : B₁.1 ∈ ({x, y} : Finset Block13) := hUV ▸ B₁.2; simpa using hm
              have h2 : B₂.1 = x ∨ B₂.1 = y := by have hm : B₂.1 ∈ ({x, y} : Finset Block13) := hUV ▸ B₂.2; simpa using hm
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact hne (Subtype.ext (h1.trans h2.symm))
              · exact hxy_disj (h1 ▸ h2 ▸ hinter)
              · exact hxy_disj (by rw [inter_comm]; exact h1 ▸ h2 ▸ hinter)
              · exact hne (Subtype.ext (h1.trans h2.symm))
            · have hVA_ne : (V \ A).Nonempty := by
                by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
                exact hA_eq_V (Subset.antisymm hAV hem)
              obtain ⟨w, hwVA, hw_min⟩ := exists_min_image (V \ A) dist0 hVA_ne
              have hwV : w ∈ V := (mem_sdiff.mp hwVA).1
              have hwNotA : w ∉ A := (mem_sdiff.mp hwVA).2
              have hwU : w ∈ U := mem_of_mem_erase (mem_of_mem_erase hwV)
              have hw_ne_z : w ≠ z := fun h => hwNotA (h ▸ hzA)
              let A' := insert w A
              have hA'V : A' ⊆ V := insert_subset hwV hAV
              have hA'_down : ∀ v ∈ A', ∀ u ∈ V, dist0 u < dist0 v → u ∈ A' := by
                intro v hv u hu hlt'
                rcases mem_insert.mp hv with rfl | hvA
                · by_cases huA : u ∈ A
                  · exact mem_insert_of_mem huA
                  · have hge := hw_min u (mem_sdiff.mpr ⟨hu, huA⟩); omega
                · exact mem_insert_of_mem (hdown v hvA u hu hlt')
              have hdiff_eq : U \ A = insert w (U \ A') := by
                ext b; simp only [A', mem_sdiff, mem_insert, not_or]
                by_cases hbw : b = w
                · subst hbw; simp [hwU, hwNotA]
                · simp [hbw]
              have hwnot : w ∉ U \ A' := fun h => (mem_sdiff.mp h).2 (mem_insert_self w A)
              have hcard_prev : (U \ A').card = k := by
                rw [hdiff_eq, card_insert_of_notMem hwnot] at hk; omega
              obtain ⟨c', hc'pal, hc'1, hc'prop⟩ := ih A' hA'V (mem_insert_of_mem hzA) hA'_down hcard_prev
              obtain ⟨u, huV, hdu_lt, huw⟩ := hdist_prev w hwV hw_ne_z
              have huA : u ∈ A := by
                by_contra huNotA; have hge := hw_min u (mem_sdiff.mpr ⟨huV, huNotA⟩); omega
              have huNotCol : u ∉ U \ A' := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem huA)
              have huU : u ∈ U := mem_of_mem_erase (mem_of_mem_erase huV)
              have huw_ne : u ≠ w := fun h => by subst h; omega
              let nbrs := (U \ A').filter fun b => (w ∩ b).Nonempty
              have hnbrs_lt : nbrs.card < (pal w).card := by
                have hsub : nbrs ⊆ ((U.erase w).filter fun b => (w ∩ b).Nonempty).erase u := by
                  intro b hb
                  have hbUA' := (mem_filter.mp hb).1
                  have hwb := (mem_filter.mp hb).2
                  have hbu : b ≠ u := fun h => huNotCol (h ▸ hbUA')
                  have hbw : b ≠ w := fun h => hwnot (h ▸ hbUA')
                  exact mem_erase.mpr ⟨hbu, mem_filter.mpr ⟨mem_erase.mpr ⟨hbw, (mem_sdiff.mp hbUA').1⟩, hwb⟩⟩
                have hu_in : u ∈ (U.erase w).filter fun b => (w ∩ b).Nonempty :=
                  mem_filter.mpr ⟨mem_erase.mpr ⟨huw_ne, huU⟩, by rw [inter_comm]; exact huw⟩
                have hc := card_le_card hsub
                rw [card_erase_of_mem hu_in, htight w hwU] at hc
                have := (hpal_56 w hwU).1; omega
              let used : Finset (Fin 6) := nbrs.attach.image fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩
              have hused_lt : used.card < (pal w).card :=
                (card_image_le.trans (by rw [card_attach])).trans_lt hnbrs_lt
              have hex_col : ∃ col ∈ pal w, col ∉ used := by
                by_contra hall; push Not at hall
                have := card_le_card (fun col hcol => hall col hcol); omega
              obtain ⟨col, hcol_pal, hcol_not⟩ := hex_col
              have hw_ne_x : w ≠ x := (mem_erase.mp (mem_of_mem_erase hwV)).1
              have hw_ne_y : w ≠ y := (mem_erase.mp hwV).1
              have hmem_prev : ∀ b ∈ U \ A, b ≠ w → b ∈ U \ A' := fun b hb hne => by
                rw [hdiff_eq] at hb; rcases mem_insert.mp hb with rfl | h; exact (hne rfl).elim; exact h
              refine ⟨fun B => if h : B.1 = w then col else c' ⟨B.1, hmem_prev B.1 B.2 h⟩, ?_, ?_, ?_⟩
              · intro B; by_cases hB : B.1 = w
                · simp only [dif_pos hB]; exact hB ▸ hcol_pal
                · simp only [dif_neg hB]; exact hc'pal ⟨B.1, hmem_prev B.1 B.2 hB⟩
              · intro B hxy
                have hne : B.1 ≠ w := by rcases hxy with h | h <;> rw [h] <;> [exact hw_ne_x.symm; exact hw_ne_y.symm]
                simp only [dif_neg hne]; exact hc'1 ⟨B.1, hmem_prev B.1 B.2 hne⟩ hxy
              · intro B₁ B₂ hne hinter
                by_cases h1 : B₁.1 = w
                · have h2 : B₂.1 ≠ w := fun h => hne (Subtype.ext (h1.trans h.symm))
                  simp only [dif_pos h1, dif_neg h2]; intro heq; apply hcol_not
                  exact mem_image.mpr ⟨⟨B₂.1, mem_filter.mpr ⟨hmem_prev B₂.1 B₂.2 h2, h1 ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
                · by_cases h2 : B₂.1 = w
                  · simp only [dif_neg h1, dif_pos h2]; intro heq; apply hcol_not
                    exact mem_image.mpr ⟨⟨B₁.1, mem_filter.mpr ⟨hmem_prev B₁.1 B₁.2 h1, by rw [inter_comm]; exact h2 ▸ hinter⟩⟩, mem_attach _ _, heq⟩
                  · simp only [dif_neg h1, dif_neg h2]
                    exact hc'prop ⟨B₁.1, hmem_prev B₁.1 B₁.2 h1⟩ ⟨B₂.1, hmem_prev B₂.1 B₂.2 h2⟩
                      (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ A') → Block13) h))) hinter
        have hAz_sub : ({z} : Finset Block13) ⊆ V := singleton_subset_iff.mpr hzV
        have hAz_down : ∀ v ∈ ({z} : Finset Block13), ∀ u ∈ V, dist0 u < dist0 v → u ∈ ({z} : Finset Block13) := by
          intro v hv u _ hlt'; rw [mem_singleton.mp hv, hdist_z] at hlt'; omega
        obtain ⟨c', hc'pal, hc'1, hc'prop⟩ := hbuild (U \ {z}).card {z} hAz_sub (mem_singleton_self z) hAz_down rfl
        have hUz_eq : U \ {z} = U.erase z := sdiff_singleton_eq_erase z U
        let Nz := (U.erase z).filter fun b => (z ∩ b).Nonempty
        have hxNz : x ∈ Nz := mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hzV)).1.symm, hxU⟩,
          by rw [inter_comm]; exact (mem_filter.mp (mem_inter.mp hzxy).1).2⟩
        have hyNz : y ∈ Nz := mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hzV).1.symm, hyU⟩,
          by rw [inter_comm]; exact (mem_filter.mp (mem_inter.mp hzxy).2).2⟩
        let used : Finset (Fin 6) := Nz.attach.image fun B => c' ⟨B.1, hUz_eq.symm ▸ (mem_filter.mp B.2).1⟩
        have hused_lt : used.card < (pal z).card := by
          have hsub : used ⊆ (Nz.erase y).attach.image fun B => c' ⟨B.1, hUz_eq.symm ▸ (mem_filter.mp (mem_of_mem_erase B.2)).1⟩ := by
            intro col hcol
            obtain ⟨⟨b, hb⟩, _, rfl⟩ := mem_image.mp hcol
            by_cases hby : b = y
            · have hcx1 : c' ⟨x, hUz_eq.symm ▸ (mem_filter.mp hxNz).1⟩ = 1 := hc'1 _ (Or.inl rfl)
              have hcb1 : c' ⟨b, hUz_eq.symm ▸ (mem_filter.mp hb).1⟩ = 1 := hc'1 _ (Or.inr hby)
              rw [hcb1, ← hcx1]
              exact mem_image.mpr ⟨⟨x, mem_erase.mpr ⟨hxy_ne, hxNz⟩⟩, mem_attach _ _, rfl⟩
            · exact mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hby, hb⟩⟩, mem_attach _ _, rfl⟩
          have hc := (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
          have hzU : z ∈ U := mem_of_mem_erase (mem_of_mem_erase hzV)
          rw [card_erase_of_mem hyNz, htight z hzU] at hc
          have := (hpal_56 z hzU).1; omega
        have hex_col : ∃ col ∈ pal z, col ∉ used := by
          by_contra hall; push Not at hall
          have := card_le_card (fun col hcol => hall col hcol); omega
        obtain ⟨col, hcol_pal, hcol_not⟩ := hex_col
        refine ⟨fun B => if h : B.1 = z then col else c' ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨h, B.2⟩⟩, ?_, ?_⟩
        · intro B; by_cases hB : B.1 = z
          · simp only [dif_pos hB]; exact hB ▸ hcol_pal
          · simp only [dif_neg hB]; exact hc'pal ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩
        · intro A B hne hinter
          by_cases hA : A.1 = z
          · have hB : B.1 ≠ z := fun h => hne (Subtype.ext (hA.trans h.symm))
            simp only [dif_pos hA, dif_neg hB]; intro heq; apply hcol_not
            exact mem_image.mpr ⟨⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
          · by_cases hB : B.1 = z
            · simp only [dif_neg hA, dif_pos hB]; intro heq; apply hcol_not
              exact mem_image.mpr ⟨⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA, A.2⟩, by rw [inter_comm]; exact hB ▸ hinter⟩⟩, mem_attach _ _, heq⟩
            · simp only [dif_neg hA, dif_neg hB]
              exact hc'prop ⟨A.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩
                (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ {z}) → Block13) h))) hinter
  obtain ⟨cT, hcT_pal, hcT_prop⟩ := hgeneral T3.card T3 rfl Subset.rfl
  refine ⟨fun A => if h : A.1 = b₁ then 0 else cT ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, ?_⟩
  intro A B hne hinter
  by_cases hA : A.1 = b₁
  · have hB : B.1 ≠ b₁ := fun h => hne (Subtype.ext (hA.trans h.symm))
    simp only [dif_pos hA, dif_neg hB]
    have hmem := hcT_pal ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
    have hhit : (B.1 ∩ b₁).Nonempty := by rw [inter_comm]; exact hA ▸ hinter
    dsimp only [pal] at hmem; rw [if_pos hhit] at hmem
    exact (mem_erase.mp hmem).1.symm
  · by_cases hB : B.1 = b₁
    · simp only [dif_neg hA, dif_pos hB]
      have hmem := hcT_pal ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩
      have hhit : (A.1 ∩ b₁).Nonempty := hB ▸ hinter
      dsimp only [pal] at hmem; rw [if_pos hhit] at hmem
      exact (mem_erase.mp hmem).1
    · simp only [dif_neg hA, dif_neg hB]
      exact hcT_prop ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
        (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑T3 → Block13) h))) hinter

private lemma acyclic_of_card_le_two (E : Finset Block13) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (hT2 : T.card ≤ 2) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  refine ⟨x, hxB, ?_⟩
  have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ (B.erase x).image (fun y => ({x, y} : Block13)) := by
    intro e he
    obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
    have her : (e.erase x).card = 1 := by rw [card_erase_of_mem hxe, hE2 e heE]
    obtain ⟨y, hy_eq⟩ := card_eq_one.mp her
    have hy_mem : y ∈ e.erase x := hy_eq ▸ mem_singleton_self y
    have hyx : y ≠ x := (mem_erase.mp hy_mem).1
    have hye : y ∈ e := (mem_erase.mp hy_mem).2
    refine mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, heB hye⟩, ?_⟩
    ext z; simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl); exact hxe; exact hye
    · intro hze
      by_cases hzx : z = x; exact Or.inl hzx
      exact Or.inr (mem_singleton.mp (hy_eq ▸ mem_erase.mpr ⟨hzx, hze⟩))
  have hc := (card_le_card hsub).trans card_image_le
  have hB2 : B.card ≤ 2 := (card_le_card hBT).trans hT2
  rw [card_erase_of_mem hxB] at hc; omega

set_option maxHeartbeats 2400000 in
/-- Algebraic closure of `n = 13`, `n_4 = 1`, `12 ≤ |L_3| ≤ 13`, `Δ_{L_3} ≤ 3` via `hMcore`. -/
theorem absurd_of_n4_1_deg_le_3_ge12 (L : Finset Block13) (b₁ : Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hge12 : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hother_le3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hdeg3 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 3) :
    False := by
  set L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hother3 : ∀ b ∈ L3, b ≠ b₁ → b.card = 3 := fun b hb hne => by
    have h1 := (mem_filter.mp hb).2; have h2 := hother_le3 b (mem_filter.mp hb).1 hne; omega
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  let dL (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  -- Sum of dL(v) = 3 * |L3| + 1
  have hsum_dL : ∑ v : Fin 13, dL v = 3 * L3.card + 1 := by
    have hsum_card : ∑ b ∈ L3, b.card = 3 * L3.card + 1 := by
      rw [← add_sum_erase L3 (fun b => b.card) hb₁L3, hb₁4]
      have hrest : ∑ b ∈ L3.erase b₁, b.card = 3 * (L3.card - 1) := by
        calc ∑ b ∈ L3.erase b₁, b.card = ∑ _b ∈ L3.erase b₁, 3 :=
              sum_congr rfl fun b hb => hother3 b (mem_of_mem_erase hb) (mem_erase.mp hb).1
          _ = 3 * (L3.erase b₁).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 3 * (L3.card - 1) := by rw [card_erase_of_mem hb₁L3]
      omega
    calc ∑ v : Fin 13, dL v = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by dsimp only [dL]; rw [card_filter]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; simp
      _ = 3 * L3.card + 1 := hsum_card
  have hsum_le39 : ∑ v : Fin 13, dL v ≤ 39 := by
    calc _ ≤ ∑ _v : Fin 13, 3 := sum_le_sum fun v _ => hdeg3 v
      _ = 39 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  have hL3_12 : L3.card = 12 := by omega
  -- Exact d2 identity: d2(v) + 2*dL(v) + (if v ∈ b₁ then 1 else 0) = 12
  have hd2_eq : ∀ v : Fin 13, d2 v + 2 * dL v + (if v ∈ b₁ then 1 else 0) = 12 := by
    intro v
    let Lv := L.filter fun b => v ∈ b
    have hpw : (Lv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hcov_v : Lv.biUnion (fun b => b.erase v) = univ.erase v := by
      ext x; simp only [mem_biUnion, Lv, mem_filter, mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨_, _, hxv, _⟩; exact hxv
      · intro hxv; obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm
        exact ⟨e, ⟨heL, hve⟩, hxv, hxe⟩
    have h12 : ∑ b ∈ Lv, (b.erase v).card = 12 := by
      rw [← card_biUnion hpw, hcov_v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    let Lv2 := L.filter fun e => e.card = 2 ∧ v ∈ e
    let Lv3 := L3.filter fun b => v ∈ b
    have hLv_eq : Lv = Lv2 ∪ Lv3 := by
      ext b; simp only [Lv, Lv2, Lv3, L3, mem_union, mem_filter]
      constructor
      · rintro ⟨hbL, hvb⟩; have := hsize b hbL
        by_cases h2 : b.card = 2
        · exact Or.inl ⟨hbL, h2, hvb⟩
        · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
      · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
    have hdisj : Disjoint Lv2 Lv3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    rw [hLv_eq, sum_union hdisj] at h12
    have hs2 : ∑ b ∈ Lv2, (b.erase v).card = d2 v := by
      calc _ = ∑ _b ∈ Lv2, 1 := sum_congr rfl fun b hb => by
              rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
        _ = d2 v := by simp [Lv2, d2]
    have hs3 : ∑ b ∈ Lv3, (b.erase v).card = 2 * dL v + (if v ∈ b₁ then 1 else 0) := by
      by_cases hvb₁ : v ∈ b₁
      · rw [if_pos hvb₁]
        have hb₁_in : b₁ ∈ Lv3 := mem_filter.mpr ⟨hb₁L3, hvb₁⟩
        rw [← add_sum_erase Lv3 (fun b => (b.erase v).card) hb₁_in, card_erase_of_mem hvb₁, hb₁4]
        have hrest : ∑ b ∈ Lv3.erase b₁, (b.erase v).card = 2 * (Lv3.card - 1) := by
          calc _ = ∑ _b ∈ Lv3.erase b₁, 2 := sum_congr rfl fun b hb => by
                  rw [card_erase_of_mem (mem_filter.mp (mem_of_mem_erase hb)).2,
                    hother3 b (mem_filter.mp (mem_of_mem_erase hb)).1 (mem_erase.mp hb).1]
            _ = 2 * (Lv3.erase b₁).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 2 * (Lv3.card - 1) := by rw [card_erase_of_mem hb₁_in]
        have hpos : 0 < Lv3.card := card_pos.mpr ⟨b₁, hb₁_in⟩
        change 3 + ∑ b ∈ Lv3.erase b₁, (b.erase v).card = 2 * Lv3.card + 1; omega
      · rw [if_neg hvb₁, add_zero]
        calc _ = ∑ _b ∈ Lv3, 2 := sum_congr rfl fun b hb => by
                have hne : b ≠ b₁ := fun h => hvb₁ (h ▸ (mem_filter.mp hb).2)
                rw [card_erase_of_mem (mem_filter.mp hb).2, hother3 b (mem_filter.mp hb).1 hne]
          _ = 2 * dL v := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨c0, hc0⟩ := exists_six_coloring_n4_1 L3 b₁ hb₁L3 hb₁4 hother3 hlin3 hL3_12 hdeg3
  let G2N (v : Fin 13) : Finset (Fin 13) := (univ.erase v).filter fun w => ({v, w} : Block13) ∈ L
  have hG2N_card : ∀ v : Fin 13, (G2N v).card = d2 v := by
    intro v
    refine card_bij (fun w _ => ({v, w} : Block13)) ?_ ?_ ?_
    · intro w hw
      have hwne : w ≠ v := (mem_erase.mp (mem_filter.mp hw).1).1
      exact mem_filter.mpr ⟨(mem_filter.mp hw).2, card_pair hwne.symm, mem_insert_self v {w}⟩
    · intro w1 h1 w2 h2 heq
      have hne1 : w1 ≠ v := (mem_erase.mp (mem_filter.mp h1).1).1
      have hm : w1 ∈ ({v, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
      rcases mem_insert.mp hm with rfl | h; exact (hne1 rfl).elim; exact mem_singleton.mp h
    · intro e he
      obtain ⟨heL, he2, hve⟩ := mem_filter.mp he
      obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hve, he2] : (e.erase v).card = 1)
      have hwm : w ∈ e.erase v := hw_eq ▸ mem_singleton_self w
      have hwne : w ≠ v := (mem_erase.mp hwm).1
      have hwe : w ∈ e := (mem_erase.mp hwm).2
      have he_eq : ({v, w} : Block13) = e := by
        ext z; simp only [mem_insert, mem_singleton]
        constructor
        · rintro (rfl | rfl); exact hve; exact hwe
        · intro hze; by_cases hzv : z = v; exact Or.inl hzv
          exact Or.inr (mem_singleton.mp (hw_eq ▸ mem_erase.mpr ⟨hzv, hze⟩))
      exact ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨hwne, mem_univ w⟩, he_eq.symm ▸ heL⟩, he_eq⟩
  have hM2_sdiff_le : ∀ (N : Fin 6 → Finset Block13) (v : Fin 13) (E : Finset Block13),
      E ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) → E ⊆ univ.biUnion N →
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card + E.card ≤ d2 v := by
    intro N v E hEL hEN
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ E := fun e he =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp (mem_sdiff.mp he).1).1,
        (mem_filter.mp (mem_sdiff.mp he).1).2⟩, fun heE => (mem_sdiff.mp he).2 (hEN heE)⟩
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hEL] at hc
    have hELc : E.card ≤ d2 v := card_le_card hEL
    change ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ d2 v - E.card at hc
    omega
  have hE2_rem : ∀ (N : Fin 6 → Finset Block13),
      ∀ e ∈ (M.filter fun e => e.card = 2) \ univ.biUnion N, e.card = 2 :=
    fun _ _ he => (mem_filter.mp (mem_sdiff.mp he).1).2
  -- Helper for any valid 6-coloring c3 of L3: S(col) properties
  have hS_props : ∀ (c3 : ↑L3 → Fin 6), (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      let S := fun col : Fin 6 => (L3.attach.filter fun A => c3 A = col).biUnion fun A => A.1
      (∀ v : Fin 13, (univ.filter fun col : Fin 6 => v ∈ S col).card = dL v) ∧
      (∑ col : Fin 6, (S col).card = 37) ∧
      (∀ (N : Fin 6 → Finset Block13), (∀ col, ∀ e ∈ N col, Disjoint (S col) e) →
        ∀ A : ↑L3, ∀ e, e ∈ N (c3 A) → Disjoint A.1 e) := by
    intro c3 hc3 S
    have hcnt : ∀ v : Fin 13, (univ.filter fun col : Fin 6 => v ∈ S col).card = dL v := by
      intro v
      refine card_bij (fun col hcol => (Classical.choose (mem_biUnion.mp (mem_filter.mp hcol).2)).1) ?_ ?_ ?_
      · intro col hcol
        have hspec := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hcol).2)
        exact mem_filter.mpr ⟨(Classical.choose (mem_biUnion.mp (mem_filter.mp hcol).2)).2, hspec.2⟩
      · intro c1 h1 c2 h2 heq
        have s1 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h1).2)
        have s2 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h2).2)
        have hAeq : Classical.choose (mem_biUnion.mp (mem_filter.mp h1).2) =
            Classical.choose (mem_biUnion.mp (mem_filter.mp h2).2) := Subtype.ext heq
        rw [← (mem_filter.mp s1.1).2, ← (mem_filter.mp s2.1).2, hAeq]
      · intro b hb
        have hbL3 := (mem_filter.mp hb).1; have hvb := (mem_filter.mp hb).2
        let col := c3 ⟨b, hbL3⟩
        have hvS : v ∈ S col := mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcol_mem : col ∈ univ.filter (fun c : Fin 6 => v ∈ S c) := mem_filter.mpr ⟨mem_univ col, hvS⟩
        refine ⟨col, hcol_mem, ?_⟩
        set A := Classical.choose (mem_biUnion.mp (mem_filter.mp hcol_mem).2)
        have hspec := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hcol_mem).2)
        by_contra hne
        exact hc3 A ⟨b, hbL3⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hspec.2, hvb⟩⟩
          (mem_filter.mp hspec.1).2
    have hsumS : ∑ col : Fin 6, (S col).card = 37 := by
      calc ∑ col : Fin 6, (S col).card
          = ∑ col : Fin 6, ∑ v : Fin 13, if v ∈ S col then 1 else 0 := sum_congr rfl fun col _ => by rw [← card_filter]; simp
        _ = ∑ v : Fin 13, ∑ col : Fin 6, if v ∈ S col then 1 else 0 := sum_comm
        _ = ∑ v : Fin 13, (univ.filter fun col : Fin 6 => v ∈ S col).card := sum_congr rfl fun v _ => by rw [card_filter]
        _ = ∑ v : Fin 13, dL v := sum_congr rfl fun v _ => hcnt v
        _ = 37 := by omega
    refine ⟨hcnt, hsumS, fun N hN A e he => ?_⟩
    exact disjoint_left.mpr fun v hvA hve =>
      disjoint_left.mp (hN (c3 A) e he)
        (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩) hve
  -- Total deficit ∑ (3 - dL v) = 2!
  have hdef_sum : ∑ v : Fin 13, (3 - dL v) = 2 := by
    have h1 : (∑ v : Fin 13, (3 - dL v)) + ∑ v : Fin 13, dL v = 39 := by
      calc _ = ∑ v : Fin 13, ((3 - dL v) + dL v) := sum_add_distrib.symm
        _ = ∑ _v : Fin 13, 3 := sum_congr rfl fun v _ => by have hle3 : dL v ≤ 3 := hdeg3 v; omega
        _ = 39 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    omega
  -- Helper: no vertex has dL v = 0 (since sum (3 - dL v) = 2!)
  have hno_d0 : ∀ v : Fin 13, 1 ≤ dL v := by
    intro v
    have hle : 3 - dL v ≤ ∑ w : Fin 13, (3 - dL w) :=
      single_le_sum (f := fun w => 3 - dL w) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  by_cases hprof_a : ∃ v0 : Fin 13, dL v0 = 1
  · -- Profile (a): unique v0 with dL v0 = 1, ALL other 12 vertices have dL v = 3 (6 + d2 v <= 12)!
    obtain ⟨v0, hv0_d1⟩ := hprof_a
    have hother3_v : ∀ v : Fin 13, v ≠ v0 → dL v = 3 := by
      intro v hne
      have h1 : (3 - dL v0) + (3 - dL v) ≤ ∑ w : Fin 13, (3 - dL w) := by
        have hsub : ({v0, v} : Finset (Fin 13)) ⊆ univ := subset_univ _
        have hs := sum_le_sum_of_subset (f := fun w => 3 - dL w) hsub
        rw [sum_pair hne.symm] at hs; exact hs
      have hle3 : dL v ≤ 3 := hdeg3 v; omega
    -- Possibly split one full color into an empty color if v0 ∉ b₁ and >= 3 free colors have |S| >= 10
    have hex_good_col : ∃ c3 : ↑L3 → Fin 6,
        (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        let S := fun col : Fin 6 => (L3.attach.filter fun A => c3 A = col).biUnion fun A => A.1
        (univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).card ≥ 3 := by
      let S0 (col : Fin 6) := (L3.attach.filter fun A => c0 A = col).biUnion fun A => A.1
      obtain ⟨hcnt0, hsum0, _⟩ := hS_props c0 hc0
      let Cf0 := univ.filter fun col : Fin 6 => v0 ∉ S0 col
      have hCf0_card : Cf0.card = 5 := by
        have h1 : Cf0.card + (univ.filter fun col : Fin 6 => v0 ∈ S0 col).card = 6 := by
          have hd : Disjoint Cf0 (univ.filter fun col : Fin 6 => v0 ∈ S0 col) :=
            disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
          rw [← card_union_of_disjoint hd]
          have hu : Cf0 ∪ (univ.filter fun col : Fin 6 => v0 ∈ S0 col) = univ := by
            ext c; simp only [Cf0, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
          rw [hu, card_univ, Fintype.card_fin]
        rw [hcnt0 v0, hv0_d1] at h1; omega
      by_cases hge3 : (univ.filter fun col : Fin 6 => v0 ∉ S0 col ∧ (S0 col).card ≤ 9).card ≥ 3
      · exact ⟨c0, hc0, hge3⟩
      · -- At least 3 colors in Cf0 have |S0 col| >= 10!
        let Big := Cf0.filter fun col => 10 ≤ (S0 col).card
        let Small := Cf0.filter fun col => (S0 col).card ≤ 9
        have hBig_ge3 : 3 ≤ Big.card := by
          have hSmall_eq : Small = univ.filter fun col : Fin 6 => v0 ∉ S0 col ∧ (S0 col).card ≤ 9 := by
            ext c; simp [Small, Cf0]
          have hdisj : Disjoint Big Small := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hu : Big ∪ Small = Cf0 := by
            ext c; simp only [Big, Small, mem_union, mem_filter]
            constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases h10 : 10 ≤ (S0 c).card; exact Or.inl ⟨h, h10⟩; exact Or.inr ⟨h, by omega⟩
          have hc : Big.card + Small.card = 5 := by rw [← card_union_of_disjoint hdisj, hu, hCf0_card]
          rw [hSmall_eq] at hc; omega
        -- The unique color containing v0 has |S0| >= 3
        obtain ⟨c_v0, hc_v0⟩ := card_pos.mp (by rw [hcnt0 v0, hv0_d1]; omega : 0 < (univ.filter fun col : Fin 6 => v0 ∈ S0 col).card)
        have hcv0_ge3 : 3 ≤ (S0 c_v0).card := by
          obtain ⟨A, hAf, _⟩ := mem_biUnion.mp (mem_filter.mp hc_v0).2
          have hsub : A.1 ⊆ S0 c_v0 := fun v hv => mem_biUnion.mpr ⟨A, hAf, hv⟩
          exact ((mem_filter.mp A.2).2).trans (card_le_card hsub)
        have hcv0_notCf : c_v0 ∉ Cf0 := fun h => (mem_filter.mp h).2 (mem_filter.mp hc_v0).2
        have hSmall_sum : ∑ col ∈ Small, (S0 col).card ≤ 4 := by
          have hsub : insert c_v0 (Big ∪ Small) ⊆ univ := subset_univ _
          have hs := sum_le_sum_of_subset (f := fun col => (S0 col).card) hsub
          have hnm : c_v0 ∉ Big ∪ Small := fun h => hcv0_notCf (by
            rcases mem_union.mp h with h1 | h2; exact (mem_filter.mp h1).1; exact (mem_filter.mp h2).1)
          have hdisj : Disjoint Big Small := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          rw [sum_insert hnm, sum_union hdisj, hsum0] at hs
          have hBig_ge30 : 30 ≤ ∑ col ∈ Big, (S0 col).card := by
            calc 30 ≤ 10 * Big.card := by omega
              _ = ∑ _col ∈ Big, 10 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ col ∈ Big, (S0 col).card := sum_le_sum fun col hc => (mem_filter.mp hc).2
          omega
        -- Small has card <= 2 and sum <= 4, and every nonempty color class has card >= 3, so some c_em ∈ Small has S0 c_em = ∅!
        -- Wait: if Small.card = 0, then Big.card = 5 -> sum >= 50 > 37, impossible! If Small.card = 1, Big.card = 4 -> sum >= 40 > 37, impossible!
        have hSmall_eq2 : Small.card = 2 := by
          have hBig_le3 : Big.card ≤ 3 := by
            have hBig_ge : 10 * Big.card ≤ 37 := by
              calc 10 * Big.card = ∑ _col ∈ Big, 10 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ ∑ col ∈ Big, (S0 col).card := sum_le_sum fun col hc => (mem_filter.mp hc).2
                _ ≤ ∑ col : Fin 6, (S0 col).card := sum_le_sum_of_subset (subset_univ _)
                _ = 37 := hsum0
            omega
          have hdisj : Disjoint Big Small := disjoint_left.mpr fun c h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
          have hu : Big ∪ Small = Cf0 := by
            ext c; simp only [Big, Small, mem_union, mem_filter]
            constructor; · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases h10 : 10 ≤ (S0 c).card; exact Or.inl ⟨h, h10⟩; exact Or.inr ⟨h, by omega⟩
          have hc : Big.card + Small.card = 5 := by rw [← card_union_of_disjoint hdisj, hu, hCf0_card]
          omega
        obtain ⟨cs1, cs2, hcs12, hSmall_2⟩ := card_eq_two.mp hSmall_eq2
        have hex_em : ∃ c_em ∈ Small, S0 c_em = ∅ := by
          by_contra hall; push Not at hall
          have hge3_s : ∀ c ∈ Small, 3 ≤ (S0 c).card := fun c hc => by
            obtain ⟨v, hv⟩ := hall c hc
            obtain ⟨A, hAf, _⟩ := mem_biUnion.mp hv
            exact ((mem_filter.mp A.2).2).trans (card_le_card fun w hw => mem_biUnion.mpr ⟨A, hAf, hw⟩)
          have h1 := hge3_s cs1 (hSmall_2 ▸ mem_insert_self cs1 {cs2})
          have h2 := hge3_s cs2 (hSmall_2 ▸ mem_insert_of_mem (mem_singleton_self cs2))
          rw [hSmall_2, sum_pair hcs12] at hSmall_sum; omega
        obtain ⟨c_em, hcem_S, hcem_eq⟩ := hex_em
        obtain ⟨c_hi, hchi_B⟩ := card_pos.mp (by omega : 0 < Big.card)
        have hchi_ne : c_hi ≠ c_em := fun h => by
          have := (mem_filter.mp hchi_B).2; rw [h, hcem_eq] at this; simp at this
        have hchi_ge10 : 10 ≤ (S0 c_hi).card := (mem_filter.mp hchi_B).2
        have hchi_ne_em : (L3.attach.filter fun A => c0 A = c_hi).Nonempty := by
          by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
          have : S0 c_hi = ∅ := by dsimp only [S0]; rw [hem]; simp
          rw [this] at hchi_ge10; simp at hchi_ge10
        obtain ⟨A0, hA0f⟩ := hchi_ne_em
        have hA0_col : c0 A0 = c_hi := (mem_filter.mp hA0f).2
        -- Move A0 from c_hi to c_em!
        let c1 : ↑L3 → Fin 6 := fun A => if A = A0 then c_em else c0 A
        have hc1 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c1 A ≠ c1 B := by
          intro A B hne hinter
          dsimp only [c1]; split_ifs with hA hB
          · exact (hne (hA.trans hB.symm)).elim
          · intro heq
            have hB_in : B.1 ⊆ S0 c_em := fun v hv =>
              mem_biUnion.mpr ⟨B, mem_filter.mpr ⟨mem_attach _ _, heq.symm⟩, hv⟩
            rw [hcem_eq] at hB_in
            have h3 := (mem_filter.mp B.2).2; have hle0 := card_le_card hB_in; rw [card_empty] at hle0; omega
          · intro heq
            have hA_in : A.1 ⊆ S0 c_em := fun v hv =>
              mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, heq⟩, hv⟩
            rw [hcem_eq] at hA_in
            have h3 := (mem_filter.mp A.2).2; have hle0 := card_le_card hA_in; rw [card_empty] at hle0; omega
          · exact hc0 A B hne hinter
        let S1 (col : Fin 6) := (L3.attach.filter fun A => c1 A = col).biUnion fun A => A.1
        have hS1_em : S1 c_em = A0.1 := by
          ext v; simp only [S1, mem_biUnion, mem_filter, mem_attach, true_and, c1]
          constructor
          · rintro ⟨A, hcol, hvA⟩; split_ifs at hcol with hA
            · exact hA ▸ hvA
            · exfalso
              have hmem : v ∈ S0 c_em := mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcol⟩, hvA⟩
              rw [hcem_eq] at hmem; exact notMem_empty _ hmem
          · intro hv; exact ⟨A0, by simp, hv⟩
        have hS1_hi_sub : S1 c_hi ⊆ S0 c_hi \ A0.1 := by
          intro v hv
          obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp hv
          have hcA := (mem_filter.mp hAf).2; dsimp only [c1] at hcA
          have hAne : A ≠ A0 := fun h => by rw [if_pos h] at hcA; exact hchi_ne hcA.symm
          rw [if_neg hAne] at hcA
          refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hvA⟩, fun hv0 => ?_⟩
          exact hc0 A A0 hAne ⟨v, mem_inter.mpr ⟨hvA, hv0⟩⟩ (hcA.trans hA0_col.symm)
        have hA0_sub_hi : A0.1 ⊆ S0 c_hi := fun v hv => mem_biUnion.mpr ⟨A0, hA0f, hv⟩
        have hS1_hi_le9 : (S1 c_hi).card ≤ 9 := by
          have hv0_not : v0 ∉ S0 c_hi := (mem_filter.mp (mem_filter.mp hchi_B).1).2
          have hle12 : (S0 c_hi).card ≤ 12 := by
            have hsub : S0 c_hi ⊆ univ.erase v0 := fun v hv => mem_erase.mpr ⟨fun h => hv0_not (h ▸ hv), mem_univ v⟩
            have := card_le_card hsub; rw [card_erase_of_mem (mem_univ v0), card_univ, Fintype.card_fin] at this; exact this
          have h1 := card_le_card hS1_hi_sub
          rw [card_sdiff_of_subset hA0_sub_hi] at h1
          have h3 := (mem_filter.mp A0.2).2; omega
        have hS1_em_le4 : (S1 c_em).card ≤ 4 := by
          rw [hS1_em]
          by_cases h : A0.1 = b₁
          · rw [h, hb₁4]
          · have := hother3 A0.1 A0.2 h; omega
        have hS1_other : ∀ col : Fin 6, col ≠ c_hi → col ≠ c_em → S1 col = S0 col := by
          intro col h1 h2; ext v; simp only [S1, S0, mem_biUnion, mem_filter, mem_attach, true_and, c1]
          constructor
          · rintro ⟨A, hcA, hvA⟩; split_ifs at hcA with hA
            · exact (h2 hcA.symm).elim
            · exact ⟨A, hcA, hvA⟩
          · rintro ⟨A, hcA, hvA⟩
            have hAne : A ≠ A0 := fun h => h1 (by rw [← hcA, h, hA0_col])
            exact ⟨A, by rw [if_neg hAne]; exact hcA, hvA⟩
        -- The 3 colors {c_hi, cs1, cs2} are all in the good set for c1!
        refine ⟨c1, hc1, ?_⟩
        have hsub3 : insert c_hi Small ⊆ univ.filter (fun col : Fin 6 => v0 ∉ S1 col ∧ (S1 col).card ≤ 9) := by
          intro col hcol
          rcases mem_insert.mp hcol with rfl | hS
          · refine mem_filter.mpr ⟨mem_univ _, fun hv => ?_, hS1_hi_le9⟩
            exact (mem_filter.mp (mem_filter.mp hchi_B).1).2 (sdiff_subset (hS1_hi_sub hv))
          · by_cases hce : col = c_em
            · subst hce
              refine mem_filter.mpr ⟨mem_univ _, fun hv => ?_, by omega⟩
              rw [hS1_em] at hv
              exact (mem_filter.mp (mem_filter.mp hchi_B).1).2 (hA0_sub_hi hv)
            · have hch : col ≠ c_hi := fun h => by
                have h1 := (mem_filter.mp hS).2; have h2 := (mem_filter.mp hchi_B).2; rw [h] at h1; omega
              rw [mem_filter]
              refine ⟨mem_univ _, ?_, ?_⟩
              · rw [hS1_other col hch hce]; exact (mem_filter.mp (mem_filter.mp hS).1).2
              · rw [hS1_other col hch hce]; exact (mem_filter.mp hS).2
        have hchi_notS : c_hi ∉ Small := fun h => by
          have := (mem_filter.mp h).2; omega
        have hc3 : (insert c_hi Small).card = 3 := by rw [card_insert_of_notMem hchi_notS, hSmall_eq2]
        exact hc3 ▸ card_le_card hsub3
    obtain ⟨c3, hc3, hgood3⟩ := hex_good_col
    let S (col : Fin 6) := (L3.attach.filter fun A => c3 A = col).biUnion fun A => A.1
    obtain ⟨hS_cnt, hS_sum, hdisj_of_notS⟩ := hS_props c3 hc3
    let Cf := univ.filter fun col : Fin 6 => v0 ∉ S col
    have hCf_card : Cf.card = 5 := by
      have h1 : Cf.card + (univ.filter fun col : Fin 6 => v0 ∈ S col).card = 6 := by
        have hd : Disjoint Cf (univ.filter fun col : Fin 6 => v0 ∈ S col) :=
          disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
        rw [← card_union_of_disjoint hd]
        have hu : Cf ∪ (univ.filter fun col : Fin 6 => v0 ∈ S col) = univ := by
          ext c; simp only [Cf, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
        rw [hu, card_univ, Fintype.card_fin]
      rw [hS_cnt v0, hv0_d1] at h1; omega
    have hCf_sum : ∑ col ∈ Cf, (S col).card ≤ 34 - (if v0 ∈ b₁ then 1 else 0) := by
      obtain ⟨c_v0, hc_v0⟩ := card_pos.mp (by rw [hS_cnt v0, hv0_d1]; omega : 0 < (univ.filter fun col : Fin 6 => v0 ∈ S col).card)
      have hv0_ge : 3 + (if v0 ∈ b₁ then 1 else 0) ≤ (S c_v0).card := by
        obtain ⟨A, hAf, hv0A⟩ := mem_biUnion.mp (mem_filter.mp hc_v0).2
        have hsub : A.1 ⊆ S c_v0 := fun v hv => mem_biUnion.mpr ⟨A, hAf, hv⟩
        split_ifs with hvb₁
        · have hAeq : A.1 = b₁ := by
            by_contra hne
            have h2 : 2 ≤ dL v0 := by
              have hsub2 : ({A.1, b₁} : Finset Block13) ⊆ L3.filter fun b => v0 ∈ b :=
                insert_subset (mem_filter.mpr ⟨A.2, hv0A⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb₁L3, hvb₁⟩))
              exact (card_pair hne) ▸ card_le_card hsub2
            omega
          change 4 ≤ (S c_v0).card
          rw [← hb₁4, ← hAeq]; exact card_le_card hsub
        · exact ((mem_filter.mp A.2).2).trans (card_le_card hsub)
      have hnm : c_v0 ∉ Cf := fun h => (mem_filter.mp h).2 (mem_filter.mp hc_v0).2
      have hle := sum_le_sum_of_subset (f := fun col => (S col).card) (subset_univ (insert c_v0 Cf))
      rw [sum_insert hnm, hS_sum] at hle; omega
    -- Extract the 3 smallest colors in Cf: c_a (smallest, <=6), c_b (2nd smallest, <=8), c_c (3rd smallest, <=9)!
    obtain ⟨c_a, hca_Cf, hca_min⟩ := exists_min_image Cf (fun col => (S col).card) (card_pos.mp (by omega))
    have hca_le6 : (S c_a).card ≤ 6 := by
      have h5 : 5 * (S c_a).card ≤ ∑ col ∈ Cf, (S col).card := by
        calc 5 * (S c_a).card = ∑ _col ∈ Cf, (S c_a).card := by rw [sum_const, smul_eq_mul, hCf_card]
          _ ≤ ∑ col ∈ Cf, (S col).card := sum_le_sum hca_min
      omega
    have hCf1_ne : (Cf.erase c_a).Nonempty := card_pos.mp (by rw [card_erase_of_mem hca_Cf, hCf_card]; omega)
    obtain ⟨c_b, hcb_er, hcb_min⟩ := exists_min_image (Cf.erase c_a) (fun col => (S col).card) hCf1_ne
    have hcb_Cf : c_b ∈ Cf := mem_of_mem_erase hcb_er
    have hba : c_b ≠ c_a := (mem_erase.mp hcb_er).1
    have hcb_le8 : (S c_b).card ≤ 8 := by
      have h4 : 4 * (S c_b).card ≤ ∑ col ∈ Cf.erase c_a, (S col).card := by
        calc 4 * (S c_b).card = ∑ _col ∈ Cf.erase c_a, (S c_b).card := by
              rw [sum_const, smul_eq_mul, card_erase_of_mem hca_Cf, hCf_card]
          _ ≤ ∑ col ∈ Cf.erase c_a, (S col).card := sum_le_sum hcb_min
      have hle : ∑ col ∈ Cf.erase c_a, (S col).card ≤ ∑ col ∈ Cf, (S col).card :=
        sum_le_sum_of_subset (erase_subset _ _)
      omega
    have hex_cc : ∃ c_c ∈ Cf, c_c ≠ c_a ∧ c_c ≠ c_b ∧ (S c_c).card ≤ 9 := by
      have hpos : 0 < (((univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).erase c_a).erase c_b).card := by
        have h1 : (((univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).erase c_a).erase c_b).card + 2 ≥
            (univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).card := by
          have ha := card_erase_add_one (s := univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9) (a := c_a)
          have hb := card_erase_add_one (s := (univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).erase c_a) (a := c_b)
          by_cases h1' : c_a ∈ univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9
          · by_cases h2' : c_b ∈ (univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).erase c_a
            · have := card_erase_of_mem h1'; have := card_erase_of_mem h2'; omega
            · have := card_erase_of_mem h1'; rw [erase_eq_of_notMem h2']; omega
          · rw [erase_eq_of_notMem h1']
            by_cases h2' : c_b ∈ univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9
            · have := card_erase_of_mem h2'; omega
            · rw [erase_eq_of_notMem h2']; omega
        change 3 ≤ (univ.filter fun col : Fin 6 => v0 ∉ S col ∧ (S col).card ≤ 9).card at hgood3
        omega
      obtain ⟨c_c, hcc⟩ := card_pos.mp hpos
      have hcb_ne : c_c ≠ c_b := (mem_erase.mp hcc).1
      have hca_ne : c_c ≠ c_a := (mem_erase.mp (mem_of_mem_erase hcc)).1
      have hcc_m := mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hcc))
      exact ⟨c_c, mem_filter.mpr ⟨mem_univ _, hcc_m.2.1⟩, hca_ne, hcb_ne, hcc_m.2.2⟩
    obtain ⟨c_c, hcc_Cf, hca_ne, hcb_ne, hcc_le9⟩ := hex_cc
    by_cases hv0b₁ : v0 ∈ b₁
    · -- d2 v0 = 9: absorb 2 edges {v0, w1} in c_b, {v0, w2} in c_a!
      have hd2_9 : d2 v0 = 9 := by have := hd2_eq v0; rw [if_pos hv0b₁] at this; omega
      have hw1_ex : (G2N v0 \ S c_b).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter (G2N v0) (S c_b)
        have hi : (G2N v0 ∩ S c_b).card ≤ (S c_b).card := card_le_card inter_subset_right
        rw [hG2N_card v0] at this; omega)
      obtain ⟨w1, hw1⟩ := hw1_ex
      have hw2_ex : ((G2N v0 \ S c_a).erase w1).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter (G2N v0) (S c_a)
        have hi : (G2N v0 ∩ S c_a).card ≤ (S c_a).card := card_le_card inter_subset_right
        rw [hG2N_card v0] at this
        by_cases hm : w1 ∈ G2N v0 \ S c_a
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega)
      obtain ⟨w2, hw2⟩ := hw2_ex
      have hw12 : w2 ≠ w1 := (mem_erase.mp hw2).1
      have hw1_G2 : w1 ∈ G2N v0 := (mem_sdiff.mp hw1).1
      have hw1_notS : w1 ∉ S c_b := (mem_sdiff.mp hw1).2
      have hw1_ne : w1 ≠ v0 := (mem_erase.mp (mem_filter.mp hw1_G2).1).1
      have hw2_G2 : w2 ∈ G2N v0 := (mem_sdiff.mp (mem_of_mem_erase hw2)).1
      have hw2_notS : w2 ∉ S c_a := (mem_sdiff.mp (mem_of_mem_erase hw2)).2
      have hw2_ne : w2 ≠ v0 := (mem_erase.mp (mem_filter.mp hw2_G2).1).1
      let N : Fin 6 → Finset Block13 := fun col =>
        if col = c_b then {({v0, w1} : Block13)} else if col = c_a then {({v0, w2} : Block13)} else ∅
      have hv0_deg : ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        have hne_e : ({v0, w1} : Block13) ≠ {v0, w2} := fun h => by
          have hm : w1 ∈ ({v0, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self w1)
          rcases mem_insert.mp hm with h1 | h2; exact hw1_ne h1; exact hw12 (mem_singleton.mp h2).symm
        have hEL : ({({v0, w1} : Block13), {v0, w2}} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) := by
          intro e he; rcases mem_insert.mp he with rfl | h
          · exact mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne.symm, mem_insert_self v0 _⟩
          · rw [mem_singleton.mp h]; exact mem_filter.mpr ⟨(mem_filter.mp hw2_G2).2, card_pair hw2_ne.symm, mem_insert_self v0 _⟩
        have hEN : ({({v0, w1} : Block13), {v0, w2}} : Finset Block13) ⊆ univ.biUnion N := by
          intro e he; rcases mem_insert.mp he with rfl | h
          · exact mem_biUnion.mpr ⟨c_b, mem_univ _, by simp [N]⟩
          · rw [mem_singleton.mp h]; exact mem_biUnion.mpr ⟨c_a, mem_univ _, by simp [N, hba.symm]⟩
        have hle := hM2_sdiff_le N v0 _ hEL hEN
        rw [card_pair hne_e] at hle; omega
      apply hnoMAF
      refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
      · intro col e1 h1 e2 h2 hne
        dsimp only [N] at h1 h2; split_ifs at h1 h2
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · exact (notMem_empty _ h1).elim
      · refine hdisj_of_notS N fun col e he => ?_
        dsimp only [N] at he; split_ifs at he with h1 h2
        · subst h1; rw [mem_singleton.mp he]
          refine disjoint_right.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hcb_Cf).2 hxS; exact hw1_notS (mem_singleton.mp h ▸ hxS)
        · subst h2; rw [mem_singleton.mp he]
          refine disjoint_right.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hca_Cf).2 hxS; exact hw2_notS (mem_singleton.mp h ▸ hxS)
        · exact (notMem_empty _ he).elim
      · intro v
        by_cases hv : v = v0
        · subst hv; omega
        · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
          have := hother3_v v hv; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
      · have hT_sub : (univ.filter fun v : Fin 13 =>
            6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) ⊆ {v0} := by
          intro v hv; have h13 := (mem_filter.mp hv).2
          by_contra hne; have hvne : v ≠ v0 := fun h => hne (mem_singleton.mpr h)
          have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
          have := hother3_v v hvne; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
        exact acyclic_of_card_le_two _ (hE2_rem N) _ ((card_le_card hT_sub).trans (by simp))
    · -- v0 ∉ b₁: d2 v0 = 10, absorb 3 edges in c_c (|S|<=9), c_b (|S|<=8), c_a (|S|<=6)!
      have hd2_10 : d2 v0 = 10 := by have := hd2_eq v0; rw [if_neg hv0b₁] at this; omega
      have hw1_ex : (G2N v0 \ S c_c).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter (G2N v0) (S c_c)
        have hi : (G2N v0 ∩ S c_c).card ≤ (S c_c).card := card_le_card inter_subset_right
        rw [hG2N_card v0] at this; omega)
      obtain ⟨w1, hw1⟩ := hw1_ex
      have hw2_ex : ((G2N v0 \ S c_b).erase w1).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter (G2N v0) (S c_b)
        have hi : (G2N v0 ∩ S c_b).card ≤ (S c_b).card := card_le_card inter_subset_right
        rw [hG2N_card v0] at this
        by_cases hm : w1 ∈ G2N v0 \ S c_b
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega)
      obtain ⟨w2, hw2⟩ := hw2_ex
      have hw3_ex : (((G2N v0 \ S c_a).erase w1).erase w2).Nonempty := card_pos.mp (by
        have := card_sdiff_add_card_inter (G2N v0) (S c_a)
        have hi : (G2N v0 ∩ S c_a).card ≤ (S c_a).card := card_le_card inter_subset_right
        rw [hG2N_card v0] at this
        have h1 : ((G2N v0 \ S c_a).erase w1).card + 1 ≥ (G2N v0 \ S c_a).card := by
          by_cases hm : w1 ∈ G2N v0 \ S c_a
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        have h2 : (((G2N v0 \ S c_a).erase w1).erase w2).card + 1 ≥ ((G2N v0 \ S c_a).erase w1).card := by
          by_cases hm : w2 ∈ (G2N v0 \ S c_a).erase w1
          · rw [card_erase_of_mem hm]; omega
          · rw [erase_eq_of_notMem hm]; omega
        omega)
      obtain ⟨w3, hw3⟩ := hw3_ex
      have hw21 : w2 ≠ w1 := (mem_erase.mp hw2).1
      have hw32 : w3 ≠ w2 := (mem_erase.mp hw3).1
      have hw31 : w3 ≠ w1 := (mem_erase.mp (mem_of_mem_erase hw3)).1
      have hw1_G2 : w1 ∈ G2N v0 := (mem_sdiff.mp hw1).1
      have hw1_notS : w1 ∉ S c_c := (mem_sdiff.mp hw1).2
      have hw1_ne : w1 ≠ v0 := (mem_erase.mp (mem_filter.mp hw1_G2).1).1
      have hw2_G2 : w2 ∈ G2N v0 := (mem_sdiff.mp (mem_of_mem_erase hw2)).1
      have hw2_notS : w2 ∉ S c_b := (mem_sdiff.mp (mem_of_mem_erase hw2)).2
      have hw2_ne : w2 ≠ v0 := (mem_erase.mp (mem_filter.mp hw2_G2).1).1
      have hw3_G2 : w3 ∈ G2N v0 := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hw3))).1
      have hw3_notS : w3 ∉ S c_a := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hw3))).2
      have hw3_ne : w3 ≠ v0 := (mem_erase.mp (mem_filter.mp hw3_G2).1).1
      let N : Fin 6 → Finset Block13 := fun col =>
        if col = c_c then {({v0, w1} : Block13)}
        else if col = c_b then {({v0, w2} : Block13)}
        else if col = c_a then {({v0, w3} : Block13)} else ∅
      have hv0_deg : ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 7 := by
        have hne12 : ({v0, w1} : Block13) ≠ {v0, w2} := fun h => by
          have hm : w1 ∈ ({v0, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self w1)
          rcases mem_insert.mp hm with h1 | h2; exact hw1_ne h1; exact hw21 (mem_singleton.mp h2).symm
        have hne13 : ({v0, w1} : Block13) ≠ {v0, w3} := fun h => by
          have hm : w1 ∈ ({v0, w3} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self w1)
          rcases mem_insert.mp hm with h1 | h2; exact hw1_ne h1; exact hw31 (mem_singleton.mp h2).symm
        have hne23 : ({v0, w2} : Block13) ≠ {v0, w3} := fun h => by
          have hm : w2 ∈ ({v0, w3} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self w2)
          rcases mem_insert.mp hm with h1 | h2; exact hw2_ne h1; exact hw32 (mem_singleton.mp h2).symm
        let E3 : Finset Block13 := {({v0, w1} : Block13), {v0, w2}, {v0, w3}}
        have hE3_card : E3.card = 3 := by
          rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
        have hEL : E3 ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) := by
          intro e he; rcases mem_insert.mp he with rfl | h
          · exact mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne.symm, mem_insert_self v0 _⟩
          · rcases mem_insert.mp h with rfl | h'
            · exact mem_filter.mpr ⟨(mem_filter.mp hw2_G2).2, card_pair hw2_ne.symm, mem_insert_self v0 _⟩
            · rw [mem_singleton.mp h']; exact mem_filter.mpr ⟨(mem_filter.mp hw3_G2).2, card_pair hw3_ne.symm, mem_insert_self v0 _⟩
        have hEN : E3 ⊆ univ.biUnion N := by
          intro e he; rcases mem_insert.mp he with rfl | h
          · exact mem_biUnion.mpr ⟨c_c, mem_univ _, by simp [N]⟩
          · rcases mem_insert.mp h with rfl | h'
            · exact mem_biUnion.mpr ⟨c_b, mem_univ _, by simp [N, hcb_ne.symm]⟩
            · rw [mem_singleton.mp h']; exact mem_biUnion.mpr ⟨c_a, mem_univ _, by simp [N, hca_ne.symm, hba.symm]⟩
        have hle := hM2_sdiff_le N v0 E3 hEL hEN
        rw [hE3_card] at hle; omega
      apply hnoMAF
      refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
      · intro col e1 h1 e2 h2 hne
        dsimp only [N] at h1 h2; split_ifs at h1 h2
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
        · exact (notMem_empty _ h1).elim
      · refine hdisj_of_notS N fun col e he => ?_
        dsimp only [N] at he; split_ifs at he with h1 h2 h3
        · subst h1; rw [mem_singleton.mp he]
          refine disjoint_right.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hcc_Cf).2 hxS; exact hw1_notS (mem_singleton.mp h ▸ hxS)
        · subst h2; rw [mem_singleton.mp he]
          refine disjoint_right.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hcb_Cf).2 hxS; exact hw2_notS (mem_singleton.mp h ▸ hxS)
        · subst h3; rw [mem_singleton.mp he]
          refine disjoint_right.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hca_Cf).2 hxS; exact hw3_notS (mem_singleton.mp h ▸ hxS)
        · exact (notMem_empty _ he).elim
      · intro v
        by_cases hv : v = v0
        · subst hv; omega
        · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
          have := hother3_v v hv; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
      · have hT_sub : (univ.filter fun v : Fin 13 =>
            6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) ⊆ {v0} := by
          intro v hv; have h13 := (mem_filter.mp hv).2
          by_contra hne; have hvne : v ≠ v0 := fun h => hne (mem_singleton.mpr h)
          have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
          have := hother3_v v hvne; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
        exact acyclic_of_card_le_two _ (hE2_rem N) _ ((card_le_card hT_sub).trans (by simp))
  · -- Profile (b): NO vertex has dL = 1, so exactly two vertices v0, v1 have dL = 2, all other 11 have dL = 3!
    let H0 := univ.filter fun v : Fin 13 => dL v = 2
    have hH0_eq : ∀ v : Fin 13, 3 - dL v = if v ∈ H0 then 1 else 0 := by
      intro v
      have hge1 := hno_d0 v
      have hne1 : dL v ≠ 1 := fun h => hprof_a ⟨v, h⟩
      have hle3 : dL v ≤ 3 := hdeg3 v
      by_cases h2 : dL v = 2
      · simp [H0, h2]
      · have h3 : dL v = 3 := by omega
        simp [H0, h3]
    have hH0_card : H0.card = 2 := by
      have h1 : ∑ v : Fin 13, (3 - dL v) = H0.card := by
        calc _ = ∑ v : Fin 13, if v ∈ H0 then 1 else 0 := sum_congr rfl fun v _ => hH0_eq v
          _ = H0.card := by rw [← card_filter]; simp
      omega
    obtain ⟨v0, v1, hv01, hH0_2⟩ := card_eq_two.mp hH0_card
    have hv0_d2 : dL v0 = 2 := (mem_filter.mp (by rw [hH0_2]; simp : v0 ∈ H0)).2
    have hv1_d2 : dL v1 = 2 := (mem_filter.mp (by rw [hH0_2]; simp : v1 ∈ H0)).2
    have hother3_v : ∀ v : Fin 13, v ≠ v0 → v ≠ v1 → dL v = 3 := by
      intro v h0 h1
      have hnot : v ∉ H0 := by rw [hH0_2]; simp [h0, h1]
      have hge1 := hno_d0 v; have hne1 : dL v ≠ 1 := fun h => hprof_a ⟨v, h⟩
      have hne2 : dL v ≠ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
      have hle3 : dL v ≤ 3 := hdeg3 v; omega
    let S (col : Fin 6) := (L3.attach.filter fun A => c0 A = col).biUnion fun A => A.1
    obtain ⟨hS_cnt, _, hdisj_of_notS⟩ := hS_props c0 hc0
    let Cf (v : Fin 13) : Finset (Fin 6) := univ.filter fun col : Fin 6 => v ∉ S col
    have hCf_4 : ∀ v : Fin 13, dL v = 2 → (Cf v).card = 4 := by
      intro v hv
      have h1 : (Cf v).card + (univ.filter fun col : Fin 6 => v ∈ S col).card = 6 := by
        have hd : Disjoint (Cf v) (univ.filter fun col : Fin 6 => v ∈ S col) :=
          disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
        rw [← card_union_of_disjoint hd]
        have hu : Cf v ∪ (univ.filter fun col : Fin 6 => v ∈ S col) = univ := by
          ext c; simp only [Cf, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
        rw [hu, card_univ, Fintype.card_fin]
      rw [hS_cnt v, hv] at h1; omega
    -- For any v with dL v = 2 and v ∉ b₁ (so d2 v = 8), ∑_{col ∈ Cf v} |G2N v \ S col| >= 8!
    have hfree_sum8 : ∀ v : Fin 13, dL v = 2 → v ∉ b₁ →
        8 ≤ ∑ col ∈ Cf v, (G2N v \ S col).card := by
      intro v hdv hnb
      have hd2_8 : d2 v = 8 := by have := hd2_eq v; rw [if_neg hnb] at this; omega
      have hge : ∑ w ∈ G2N v, ((Cf v).card - 3) ≤ ∑ col ∈ Cf v, (G2N v \ S col).card := by
        calc ∑ w ∈ G2N v, ((Cf v).card - 3)
            ≤ ∑ w ∈ G2N v, ((Cf v).filter fun col => w ∉ S col).card := sum_le_sum fun w _ => by
                have h1 : ((Cf v).filter fun col => w ∉ S col).card + ((Cf v).filter fun col => w ∈ S col).card = (Cf v).card := by
                  have hd : Disjoint ((Cf v).filter fun col => w ∉ S col) ((Cf v).filter fun col => w ∈ S col) :=
                    disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
                  rw [← card_union_of_disjoint hd]
                  have hu : ((Cf v).filter fun col => w ∉ S col) ∪ ((Cf v).filter fun col => w ∈ S col) = Cf v := by
                    ext c; simp only [mem_union, mem_filter]; tauto
                  rw [hu]
                have h2 : ((Cf v).filter fun col => w ∈ S col).card ≤ 3 := by
                  calc _ ≤ (univ.filter fun col : Fin 6 => w ∈ S col).card := card_le_card (filter_subset_filter _ (subset_univ _))
                    _ = dL w := hS_cnt w
                    _ ≤ 3 := hdeg3 w
                omega
          _ = ∑ w ∈ G2N v, ∑ col ∈ Cf v, if w ∉ S col then 1 else 0 := sum_congr rfl fun w _ => by rw [card_filter]
          _ = ∑ col ∈ Cf v, ∑ w ∈ G2N v, if w ∉ S col then 1 else 0 := sum_comm
          _ = ∑ col ∈ Cf v, (G2N v \ S col).card := sum_congr rfl fun col _ => by
                rw [← card_filter]; congr 1; ext w; simp [mem_filter, mem_sdiff]
      rw [hCf_4 v hdv, sum_const, smul_eq_mul, hG2N_card v, hd2_8] at hge
      exact hge
    -- Helper: pick (c', w') for v with dL v = 2, v ∉ b₁ avoiding at most 1 forbidden pair in 1 color!
    have hpick : ∀ (v : Fin 13) (bad : Fin 6 → Finset (Fin 13)),
        dL v = 2 → v ∉ b₁ → ∑ col ∈ Cf v, (bad col).card ≤ 2 →
        ∃ col ∈ Cf v, ∃ w ∈ (G2N v \ S col) \ bad col, True := by
      intro v bad hdv hnb hbad
      have hsum := hfree_sum8 v hdv hnb
      by_contra hall; push Not at hall
      have hle : ∀ col ∈ Cf v, (G2N v \ S col).card ≤ (bad col).card := fun col hcol =>
        card_le_card fun w hw => by by_contra hn; exact hall col hcol w (mem_sdiff.mpr ⟨hw, hn⟩)
      have htot := (sum_le_sum hle).trans hbad
      omega
    -- Construct N covering whichever of {v0, v1} lie outside b₁ (needs <= 1 edge each)!
    have hex_N : ∃ N : Fin 6 → Finset Block13,
        (∀ col, ∀ e1 ∈ N col, ∀ e2 ∈ N col, e1 ≠ e2 → Disjoint e1 e2) ∧
        (∀ col, ∀ e ∈ N col, Disjoint (S col) e) ∧
        ((M.filter fun e => e.card = 2 ∧ v0 ∈ e) \ univ.biUnion N).card ≤ 7 ∧
        ((M.filter fun e => e.card = 2 ∧ v1 ∈ e) \ univ.biUnion N).card ≤ 7 := by
      by_cases h0b : v0 ∈ b₁
      · by_cases h1b : v1 ∈ b₁
        · refine ⟨fun _ => ∅, fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim, ?_, ?_⟩
          · have hle := hM2_sdiff_le (fun _ => ∅) v0 ∅ (empty_subset _) (empty_subset _)
            have := hd2_eq v0; rw [if_pos h0b] at this; simp at hle; omega
          · have hle := hM2_sdiff_le (fun _ => ∅) v1 ∅ (empty_subset _) (empty_subset _)
            have := hd2_eq v1; rw [if_pos h1b] at this; simp at hle; omega
        · obtain ⟨c1, hc1C, w1, hw1, _⟩ := hpick v1 (fun _ => ∅) hv1_d2 h1b (by simp)
          have hw1_G2 : w1 ∈ G2N v1 := (mem_sdiff.mp (mem_sdiff.mp hw1).1).1
          have hw1_notS : w1 ∉ S c1 := (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
          have hw1_ne : w1 ≠ v1 := (mem_erase.mp (mem_filter.mp hw1_G2).1).1
          let N : Fin 6 → Finset Block13 := fun col => if col = c1 then {({v1, w1} : Block13)} else ∅
          refine ⟨N, ?_, ?_, ?_, ?_⟩
          · intro col e1 h1 e2 h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
            · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
            · exact (notMem_empty _ h1).elim
          · intro col e he; dsimp only [N] at he; split_ifs at he with hc
            · subst hc; rw [mem_singleton.mp he]
              refine disjoint_right.mpr fun x hx hxS => ?_
              rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc1C).2 hxS; exact hw1_notS (mem_singleton.mp h ▸ hxS)
            · exact (notMem_empty _ he).elim
          · have hle := hM2_sdiff_le N v0 ∅ (empty_subset _) (empty_subset _)
            have := hd2_eq v0; rw [if_pos h0b] at this; simp at hle; omega
          · have hEL : ({({v1, w1} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
              singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne.symm, mem_insert_self v1 _⟩)
            have hEN : ({({v1, w1} : Block13)} : Finset Block13) ⊆ univ.biUnion N :=
              singleton_subset_iff.mpr (mem_biUnion.mpr ⟨c1, mem_univ _, by simp [N]⟩)
            have hle := hM2_sdiff_le N v1 _ hEL hEN
            have := hd2_eq v1; rw [if_neg h1b] at this; rw [card_singleton] at hle; omega
      · obtain ⟨c0', hc0'C, w0, hw0, _⟩ := hpick v0 (fun _ => ∅) hv0_d2 h0b (by simp)
        have hw0_G2 : w0 ∈ G2N v0 := (mem_sdiff.mp (mem_sdiff.mp hw0).1).1
        have hw0_notS : w0 ∉ S c0' := (mem_sdiff.mp (mem_sdiff.mp hw0).1).2
        have hw0_ne : w0 ≠ v0 := (mem_erase.mp (mem_filter.mp hw0_G2).1).1
        by_cases h1b : v1 ∈ b₁
        · let N : Fin 6 → Finset Block13 := fun col => if col = c0' then {({v0, w0} : Block13)} else ∅
          refine ⟨N, ?_, ?_, ?_, ?_⟩
          · intro col e1 h1 e2 h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
            · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
            · exact (notMem_empty _ h1).elim
          · intro col e he; dsimp only [N] at he; split_ifs at he with hc
            · subst hc; rw [mem_singleton.mp he]
              refine disjoint_right.mpr fun x hx hxS => ?_
              rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc0'C).2 hxS; exact hw0_notS (mem_singleton.mp h ▸ hxS)
            · exact (notMem_empty _ he).elim
          · have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) :=
              singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0_G2).2, card_pair hw0_ne.symm, mem_insert_self v0 _⟩)
            have hEN : ({({v0, w0} : Block13)} : Finset Block13) ⊆ univ.biUnion N :=
              singleton_subset_iff.mpr (mem_biUnion.mpr ⟨c0', mem_univ _, by simp [N]⟩)
            have hle := hM2_sdiff_le N v0 _ hEL hEN
            have := hd2_eq v0; rw [if_neg h0b] at this; rw [card_singleton] at hle; omega
          · have hle := hM2_sdiff_le N v1 ∅ (empty_subset _) (empty_subset _)
            have := hd2_eq v1; rw [if_pos h1b] at this; simp at hle; omega
        · let bad1 : Fin 6 → Finset (Fin 13) := fun col => if col = c0' then {v0, w0} else ∅
          have hbad1_sum : ∑ col ∈ Cf v1, (bad1 col).card ≤ 2 := by
            calc ∑ col ∈ Cf v1, (bad1 col).card
                ≤ ∑ col : Fin 6, if col = c0' then ({v0, w0} : Finset (Fin 13)).card else 0 :=
                    (sum_le_sum fun col _ => by dsimp only [bad1]; split_ifs <;> simp).trans (sum_le_sum_of_subset (subset_univ _))
              _ = ({v0, w0} : Finset (Fin 13)).card := by simp
              _ ≤ 2 := card_insert_le _ _
          obtain ⟨c1', hc1'C, w1, hw1, _⟩ := hpick v1 bad1 hv1_d2 h1b hbad1_sum
          have hw1_G2 : w1 ∈ G2N v1 := (mem_sdiff.mp (mem_sdiff.mp hw1).1).1
          have hw1_notS : w1 ∉ S c1' := (mem_sdiff.mp (mem_sdiff.mp hw1).1).2
          have hw1_ne : w1 ≠ v1 := (mem_erase.mp (mem_filter.mp hw1_G2).1).1
          let add1 : Prop := ¬ (c1' = c0' ∧ v1 ∈ ({v0, w0} : Block13))
          let N : Fin 6 → Finset Block13 := fun col =>
            (if col = c0' then {({v0, w0} : Block13)} else ∅) ∪
            (if col = c1' ∧ add1 then {({v1, w1} : Block13)} else ∅)
          have he0_in : ({v0, w0} : Block13) ∈ univ.biUnion N :=
            mem_biUnion.mpr ⟨c0', mem_univ _, mem_union_left _ (by simp)⟩
          refine ⟨N, ?_, ?_, ?_, ?_⟩
          · intro col e1 h1 e2 h2 hne
            have hcases : ∀ e ∈ N col, (col = c0' ∧ e = {v0, w0}) ∨ (col = c1' ∧ add1 ∧ e = {v1, w1}) := by
              intro e he; rcases mem_union.mp he with h1' | h2'
              · split_ifs at h1' with hc; exact Or.inl ⟨hc, mem_singleton.mp h1'⟩; exact (notMem_empty _ h1').elim
              · split_ifs at h2' with hc; exact Or.inr ⟨hc.1, hc.2, mem_singleton.mp h2'⟩; exact (notMem_empty _ h2').elim
            have hd01 : c1' = c0' → add1 → Disjoint ({v0, w0} : Block13) {v1, w1} := by
              intro hceq ha1
              have hv1not : v1 ∉ ({v0, w0} : Block13) := fun hm => ha1 ⟨hceq, hm⟩
              have hw1not : w1 ∉ ({v0, w0} : Block13) := by
                have hb := (mem_sdiff.mp hw1).2; dsimp only [bad1] at hb; rw [if_pos hceq] at hb; exact hb
              refine disjoint_right.mpr fun x hx1 hx0 => ?_
              rcases mem_insert.mp hx1 with rfl | h; exact hv1not hx0; exact hw1not (mem_singleton.mp h ▸ hx0)
            rcases hcases e1 h1 with ⟨hc1, rfl⟩ | ⟨hc1, ha1, rfl⟩ <;>
            rcases hcases e2 h2 with ⟨hc2, rfl⟩ | ⟨hc2, hb1, rfl⟩
            · exact (hne rfl).elim
            · exact hd01 (hc2.symm.trans hc1) hb1
            · exact (hd01 (hc1.symm.trans hc2) ha1).symm
            · exact (hne rfl).elim
          · intro col e he
            rcases mem_union.mp he with h1' | h2'
            · split_ifs at h1' with hc
              · subst hc; rw [mem_singleton.mp h1']
                refine disjoint_right.mpr fun x hx hxS => ?_
                rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc0'C).2 hxS; exact hw0_notS (mem_singleton.mp h ▸ hxS)
              · exact (notMem_empty _ h1').elim
            · split_ifs at h2' with hc
              · rcases hc with ⟨rfl, _⟩; rw [mem_singleton.mp h2']
                refine disjoint_right.mpr fun x hx hxS => ?_
                rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc1'C).2 hxS; exact hw1_notS (mem_singleton.mp h ▸ hxS)
              · exact (notMem_empty _ h2').elim
          · have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) :=
              singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0_G2).2, card_pair hw0_ne.symm, mem_insert_self v0 _⟩)
            have hle := hM2_sdiff_le N v0 _ hEL (singleton_subset_iff.mpr he0_in)
            have := hd2_eq v0; rw [if_neg h0b] at this; rw [card_singleton] at hle; omega
          · by_cases ha1 : add1
            · have he1_in : ({v1, w1} : Block13) ∈ univ.biUnion N :=
                mem_biUnion.mpr ⟨c1', mem_univ _, mem_union_right _ (by simp [ha1])⟩
              have hEL : ({({v1, w1} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
                singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw1_G2).2, card_pair hw1_ne.symm, mem_insert_self v1 _⟩)
              have hle := hM2_sdiff_le N v1 _ hEL (singleton_subset_iff.mpr he1_in)
              have := hd2_eq v1; rw [if_neg h1b] at this; rw [card_singleton] at hle; omega
            · have hv1_in0 : v1 ∈ ({v0, w0} : Block13) := by dsimp only [add1] at ha1; push Not at ha1; exact ha1.2
              have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v1 ∈ e) :=
                singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0_G2).2, card_pair hw0_ne.symm, hv1_in0⟩)
              have hle := hM2_sdiff_le N v1 _ hEL (singleton_subset_iff.mpr he0_in)
              have := hd2_eq v1; rw [if_neg h1b] at this; rw [card_singleton] at hle; omega
    obtain ⟨N, hN_match, hN_notS, hv0_deg, hv1_deg⟩ := hex_N
    apply hnoMAF
    refine ⟨6, c0, N, hc0, hN_match, hdisj_of_notS N hN_notS, ?_, ?_⟩
    · intro v
      by_cases h0 : v = v0; · subst h0; omega
      by_cases h1 : v = v1; · subst h1; omega
      have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
      have := hother3_v v h0 h1; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
    · have hT_sub : (univ.filter fun v : Fin 13 =>
          6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) ⊆ {v0, v1} := by
        intro v hv; have h13 := (mem_filter.mp hv).2
        by_contra hnot
        have h0 : v ≠ v0 := fun h => hnot (by subst h; exact mem_insert_self v {v1})
        have h1 : v ≠ v1 := fun h => hnot (by subst h; exact mem_insert_of_mem (mem_singleton_self v))
        have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3_v v h0 h1; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
      exact acyclic_of_card_le_two _ (hE2_rem N) _ ((card_le_card hT_sub).trans (card_insert_le _ _))

end E19H42OneFour

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, `n_4 = 1`, `Δ_{L_3} = 6` (vertex in 6 large blocks, outside `b_1`), `hMcore`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 6) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 1`, `Δ_{L_3} = 5` (max large-block degree equals 5), `hMcore`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, `n_4 = 1`, `Δ_{L_3} = 4` (max large-block degree equals 4), `hMcore`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  11 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13`, `n_4 = 1`, `Δ_{L_3} ≤ 3` and `|L_3| = 11`, `hMcore`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  L3.card = 11 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge11 hle13 hLlo hLhi hW12 hex4
  obtain ⟨b₁, hb₁L, hb₁4, hother_le3⟩ := hex4
  have hd_le6 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 6 := by
    intro v
    let Sv := L3.filter fun b => v ∈ b
    have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hsub : Sv.biUnion (fun b => b.erase v) ⊆ univ.erase v := fun x hx => by
      obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    have h2Sv : 2 * Sv.card ≤ ∑ b ∈ Sv, (b.erase v).card := by
      calc 2 * Sv.card = ∑ _b ∈ Sv, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ Sv, (b.erase v).card := sum_le_sum fun b hb => by
              have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
              rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
    change Sv.card ≤ 6; omega
  have hex4' : ∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3 := ⟨b₁, hb₁L, hb₁4, hother_le3⟩
  by_cases h6 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 6
  · exact h1 L hsize hlin hcov hMcore hge11 hle13 hLlo hLhi hW12 hex4' h6
  · have hd_le5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5 := fun v => by
      have := hd_le6 v; have : (L3.filter fun b => v ∈ b).card ≠ 6 := fun h => h6 ⟨v, h⟩; omega
    by_cases h5 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5
    · exact h2 L hsize hlin hcov hMcore hge11 hle13 hLlo hLhi hW12 hex4' h5 hd_le5
    · have hd_le4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4 := fun v => by
        have := hd_le5 v; have : (L3.filter fun b => v ∈ b).card ≠ 5 := fun h => h5 ⟨v, h⟩; omega
      by_cases h4' : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4
      · exact h3 L hsize hlin hcov hMcore hge11 hle13 hLlo hLhi hW12 hex4' h4' hd_le4
      · have hd_le3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3 := fun v => by
          have := hd_le4 v; have : (L3.filter fun b => v ∈ b).card ≠ 4 := fun h => h4' ⟨v, h⟩; omega
        by_cases h11 : L3.card = 11
        · exact h4 L hsize hlin hcov hMcore h11 hLlo hLhi hW12 hex4' hd_le3
        · exact (E19H42OneFour.absurd_of_n4_1_deg_le_3_ge12 L b₁ hsize hlin hcov hMcore
            (by change 12 ≤ L3.card; omega) hle13 hb₁L hb₁4 hother_le3 hd_le3).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
