import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1

/-!
# Analytic Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H4.R1.H3`

Closes the unique `deg_{L₃}(v) = 1` core (`n₁ = 1`, `n₂ ≤ 1`, `3 ≤ |H₅| ≤ 4`, profiles
`(1,0,2), (1,0,3), (1,1,1)`) using:
1. Exact `8`-pair-coloring `c₃ : L₃ → Fin 8` (`E19H4H4Pair8.pair_color_8_of_card_16`),
2. Stage 1: Pure constructive defect-Hall star absorption producing a valid matching `M₀`
   with `∀ v : Fin 12, deg_{G'}(v) ≤ 4` (zero potential minimization needed),
3. Stage 2: Minimizing `1000 * |T(M)| + |M|` over valid matchings with `∀ v, deg_{G'}(v) ≤ 4`
   to prove `T = {v : deg_{G'}(v) = 4}` is acyclic (no triangles since `2 + 3 + 4 = 9 > 8`,
   and no 4-cycle in `(1,0,3)` because `v₁` is matched in `≥ 3` colors of `B_col` with all
   Move-2 partners forced to equal the single vertex `c₁`),
4. `E19H4H4Pair8.color_of_match_absorb_fournier_12`.
-/

section

open Finset
open scoped Classical

namespace E19H14H3

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block

private def L3 (L : Space) : Space := L.filter (fun b => 3 ≤ b.card)
private def E2 (L : Space) : Space := L.filter (fun b => b.card = 2)
private def inc (S : Space) (v : Fin 12) : Space := S.filter (fun b => v ∈ b)
private def deg (S : Space) (v : Fin 12) : ℕ := (inc S v).card
private def H5 (L : Space) : Block := univ.filter (fun v => deg (L3 L) v ≤ 3)

private def Cset (K : Space) (c3 : ↑K → Fin 8) (i : Fin 8) : Block :=
  (K.attach.filter (fun A => c3 A = i)).biUnion (fun A => A.1)

private def Uset (K : Space) (c3 : ↑K → Fin 8) (i : Fin 8) : Block :=
  univ \ Cset K c3 i

private def Grem (L : Space) (M : Fin 8 → Space) : Space :=
  E2 L \ univ.biUnion M

private def IsValid (L : Space) (c3 : ↑(L3 L) → Fin 8) (M : Fin 8 → Space) : Prop :=
  (∀ i, M i ⊆ E2 L) ∧
  (∀ i, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
  (∀ i, ∀ e ∈ M i, e ⊆ Uset (L3 L) c3 i)

/- ## Section 1: Basic Linear-Space & Pair-8 Identities -/

private lemma card_eq_three_of_mem_L3 {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {b : Block} (hb : b ∈ L3 L) : b.card = 3 := by
  have hb' := mem_filter.mp hb; have := hle3 b hb'.1; omega

private lemma pair_card_eq_two_mem {e : Block} {v : Fin 12} (he2 : e.card = 2) (hv : v ∈ e) :
    ∃ w, w ≠ v ∧ e = {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, pair_comm a v⟩

private lemma pair_eq_block_of_lin {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {i j : Fin 12} (hij : i ≠ j) {a b : Block}
    (ha : a ∈ L) (hb : b ∈ L) (hia : i ∈ a) (hja : j ∈ a) (hib : i ∈ b) (hjb : j ∈ b) :
    a = b := by
  by_contra hne
  have hsub : ({i, j} : Block) ⊆ a ∩ b := fun x hx => by
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
  have h2 : 2 ≤ (a ∩ b).card := (card_pair hij).symm ▸ card_le_card hsub
  have := hlin a ha b hb hne; omega

private lemma deg_E2_add_two_L3_eq_11 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3) (v : Fin 12) :
    deg (E2 L) v + 2 * deg (L3 L) v = 11 := by
  have hdisj : Set.PairwiseDisjoint (inc L v : Set Block) (fun e => e.erase v) := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]; intro w hwa hwb
    have ha' := mem_filter.mp (mem_coe.mp ha); have hb' := mem_filter.mp (mem_coe.mp hb)
    have hwa' := mem_erase.mp hwa; have hwb' := mem_erase.mp hwb
    exact hne (pair_eq_block_of_lin hlin hwa'.1 ha'.1 hb'.1 hwa'.2 ha'.2 hwb'.2 hb'.2)
  have hpart : (inc L v).biUnion (fun e => e.erase v) = univ.erase v := by
    ext w; simp only [mem_biUnion, mem_erase, mem_univ, and_true, inc, mem_filter]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hwv
      obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
      exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩
  have hcard : ∑ e ∈ inc L v, (e.erase v).card = 11 := by
    rw [← card_biUnion hdisj, hpart, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  have hsplit : inc L v = inc (E2 L) v ∪ inc (L3 L) v := by
    ext e; simp only [inc, E2, L3, mem_union, mem_filter]
    constructor
    · rintro ⟨heL, hve⟩; have h2 := hsize e heL; have h3 := hle3 e heL
      by_cases he2 : e.card = 2
      · exact Or.inl ⟨⟨heL, he2⟩, hve⟩
      · exact Or.inr ⟨⟨heL, by omega⟩, hve⟩
    · rintro (⟨⟨heL, _⟩, hve⟩ | ⟨⟨heL, _⟩, hve⟩) <;> exact ⟨heL, hve⟩
  have hdisj23 : Disjoint (inc (E2 L) v) (inc (L3 L) v) := by
    rw [disjoint_left]; intro e h2 h3
    have := (mem_filter.mp (mem_filter.mp h2).1).2
    have := (mem_filter.mp (mem_filter.mp h3).1).2; omega
  rw [hsplit, sum_union hdisj23] at hcard
  have h2sum : ∑ e ∈ inc (E2 L) v, (e.erase v).card = deg (E2 L) v := by
    have hpt : ∀ e ∈ inc (E2 L) v, (e.erase v).card = 1 := fun e he => by
      have he' := mem_filter.mp he
      rw [card_erase_of_mem he'.2, (mem_filter.mp he'.1).2]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_one]; rfl
  have h3sum : ∑ e ∈ inc (L3 L) v, (e.erase v).card = 2 * deg (L3 L) v := by
    have hpt : ∀ e ∈ inc (L3 L) v, (e.erase v).card = 2 := fun e he => by
      have he' := mem_filter.mp he
      rw [card_erase_of_mem he'.2, card_eq_three_of_mem_L3 hle3 he'.1]
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]; rfl
  rw [h2sum, h3sum] at hcard; exact hcard

private lemma deg_matching_le_one {S : Space}
    (hmatch : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg S v ≤ 1 := by
  by_contra hgt
  unfold deg at hgt
  obtain ⟨e₁, h1, e₂, h2, hne⟩ := one_lt_card.mp (by omega : 1 < (inc S v).card)
  exact disjoint_left.mp (hmatch e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 hne)
    (mem_filter.mp h1).2 (mem_filter.mp h2).2

private lemma deg_matching_eq_one_iff {S : Space}
    (hmatch : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg S v = 1 ↔ ∃ e ∈ S, v ∈ e := by
  constructor
  · intro h1
    unfold deg at h1
    obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (inc S v).card)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  · rintro ⟨e, heS, hve⟩
    have hpos : 0 < (inc S v).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heS, hve⟩⟩
    have hle := deg_matching_le_one hmatch v
    unfold deg at hle ⊢; omega

private lemma deg_matching_eq_zero_iff {S : Space}
    (hmatch : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg S v = 0 ↔ ∀ e ∈ S, v ∉ e := by
  have h1 := deg_matching_eq_one_iff hmatch v
  have hle := deg_matching_le_one hmatch v
  constructor
  · intro h0 e heS hve; have := h1.mpr ⟨e, heS, hve⟩; omega
  · intro hno; by_contra hne
    obtain ⟨e, heS, hve⟩ := h1.mp (by omega)
    exact hno e heS hve

private lemma deg_biUnion_eq_sum {M : Fin 8 → Space}
    (hdisj : ∀ i j, i ≠ j → Disjoint (M i) (M j)) (v : Fin 12) :
    deg (univ.biUnion M) v = ∑ i : Fin 8, deg (M i) v := by
  have heq : inc (univ.biUnion M) v = univ.biUnion (fun i => inc (M i) v) := by
    ext e; simp only [inc, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hve⟩; exact ⟨i, hi, hve⟩
    · rintro ⟨i, hi, hve⟩; exact ⟨⟨i, hi⟩, hve⟩
  unfold deg; rw [heq, card_biUnion]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]; intro e h1 h2
    exact disjoint_left.mp (hdisj i j hij) (mem_filter.mp h1).1 (mem_filter.mp h2).1

private lemma deg_Grem_add_sum_M {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) (v : Fin 12) :
    deg (Grem L M) v + ∑ i : Fin 8, deg (M i) v = deg (E2 L) v := by
  have hsub : inc (univ.biUnion M) v ⊆ inc (E2 L) v := fun e he => by
    have he' := mem_filter.mp he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he'.1
    exact mem_filter.mpr ⟨hV.1 i hi, he'.2⟩
  have hsdiff : inc (Grem L M) v = inc (E2 L) v \ inc (univ.biUnion M) v := by
    ext e; simp only [inc, Grem, mem_filter, mem_sdiff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, fun h => h2 h.1⟩,
           fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, fun h => h2 ⟨h, h3⟩⟩, h3⟩⟩
  rw [← deg_biUnion_eq_sum hV.2.2.1 v]
  unfold deg; rw [hsdiff]
  exact card_sdiff_add_card_eq_card hsub

private lemma card_covered_colors_eq_deg {K : Space} {c3 : ↑K → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 12) :
    (univ.filter fun i : Fin 8 => v ∈ Cset K c3 i).card = deg K v := by
  have himg : (inc K v).attach.image (fun A => c3 ⟨A.1, (mem_filter.mp A.2).1⟩) =
      univ.filter (fun i : Fin 8 => v ∈ Cset K c3 i) := by
    ext i; simp only [mem_image, mem_attach, true_and, mem_filter, mem_univ, Cset, mem_biUnion]
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨⟨A.1, (mem_filter.mp A.2).1⟩, rfl, (mem_filter.mp A.2).2⟩
    · rintro ⟨A, rfl, hvA⟩
      exact ⟨⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩, rfl⟩
  rw [← himg, card_image_of_injective, card_attach]; rfl
  intro A₁ A₂ heq
  have hne_imp : (⟨A₁.1, (mem_filter.mp A₁.2).1⟩ : ↑K) = ⟨A₂.1, (mem_filter.mp A₂.2).1⟩ := by
    by_contra hne
    exact hc3 _ _ hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp A₁.2).2, (mem_filter.mp A₂.2).2⟩⟩ heq
  exact Subtype.ext (congrArg (fun x : ↑K => x.1) hne_imp)

private lemma card_uncovered_colors_eq {K : Space} {c3 : ↑K → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 12) :
    (univ.filter fun i : Fin 8 => v ∈ Uset K c3 i).card = 8 - deg K v := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 8))) (p := fun i => v ∈ Cset K c3 i)
  rw [card_covered_colors_eq_deg hc3 v, card_univ, Fintype.card_fin] at h1
  have h2 : (univ.filter fun i : Fin 8 => v ∈ Uset K c3 i) = univ.filter (fun i : Fin 8 => ¬ v ∈ Cset K c3 i) := by
    ext i; simp [Uset, mem_sdiff]
  rw [h2]; omega

private lemma card_Cset_eq_six {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2) (i : Fin 8) :
    (Cset (L3 L) c3 i).card = 6 := by
  unfold Cset
  rw [card_biUnion]
  · have hpt : ∀ A ∈ (L3 L).attach.filter (fun A => c3 A = i), A.1.card = 3 := fun A _ =>
      card_eq_three_of_mem_L3 hle3 A.2
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hpair i]
  · intro A hA B hB hne
    rw [Function.onFun, disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hint
    exact hc3 A B hne hint ((mem_filter.mp (mem_coe.mp hA)).2.trans (mem_filter.mp (mem_coe.mp hB)).2.symm)

private lemma card_Uset_eq_six {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2) (i : Fin 8) :
    (Uset (L3 L) c3 i).card = 6 := by
  unfold Uset
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_Cset_eq_six hle3 hc3 hpair i]

/- ## Section 2: Pair-Counting Lower Bounds & Defect-Hall Star Extension -/

private lemma sum_pairs_L3_on_Z_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (Z : Block) :
    ∑ b ∈ L3 L, (b ∩ Z).card * ((b ∩ Z).card - 1) ≤ Z.card * (Z.card - 1) := by
  let P := Z.offDiag
  have hPcard : P.card = Z.card * (Z.card - 1) := by
    dsimp only [P]; rw [offDiag_card]; cases hZ : Z.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  have hdisj : Set.PairwiseDisjoint (L3 L : Set Block) (fun b => (b ∩ Z).offDiag) := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]; intro p hp1 hp2
    have h1 := mem_offDiag.mp hp1; have h2 := mem_offDiag.mp hp2
    exact hne (pair_eq_block_of_lin hlin h1.2.2 (mem_filter.mp (mem_coe.mp ha)).1
      (mem_filter.mp (mem_coe.mp hb)).1 (mem_inter.mp h1.1).1 (mem_inter.mp h1.2.1).1
      (mem_inter.mp h2.1).1 (mem_inter.mp h2.2.1).1)
  have hsub : (L3 L).biUnion (fun b => (b ∩ Z).offDiag) ⊆ P := by
    intro p hp; obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
    have h := mem_offDiag.mp hpb
    exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdisj, hPcard] at hle
  have hpt : ∀ b ∈ L3 L, ((b ∩ Z).offDiag).card = (b ∩ Z).card * ((b ∩ Z).card - 1) := fun b _ => by
    rw [offDiag_card]; cases (b ∩ Z).card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  rwa [sum_congr rfl hpt] at hle

private lemma color_pairs_linear_lb {L : Space} (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (c : Fin 8) (Z : Block) :
    let m := (Z ∩ Cset (L3 L) c3 c).card
    let ps := ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
    m ≤ 6 ∧ 4 * m ≤ ps + 12 ∧ 2 * m ≤ ps + 4 := by
  intro m ps
  have hm6 : m ≤ 6 := (card_le_card inter_subset_right).trans_eq (card_Cset_eq_six hle3 hc3 hpair c)
  obtain ⟨A, B, hAB, hF⟩ := card_eq_two.mp (hpair c)
  have hdisj : Disjoint A.1 B.1 := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hint
    have hAm : A ∈ (L3 L).attach.filter (fun A => c3 A = c) := hF.symm ▸ mem_insert_self A {B}
    have hBm : B ∈ (L3 L).attach.filter (fun A => c3 A = c) := hF.symm ▸ mem_insert_of_mem (mem_singleton_self B)
    exact hc3 A B hAB hint ((mem_filter.mp hAm).2.trans (mem_filter.mp hBm).2.symm)
  have hCeq : Cset (L3 L) c3 c = A.1 ∪ B.1 := by
    unfold Cset; rw [hF, biUnion_insert, singleton_biUnion]
  have hm_eq : m = (A.1 ∩ Z).card + (B.1 ∩ Z).card := by
    dsimp only [m]; rw [hCeq, inter_union_distrib_left, card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
      inter_comm Z A.1, inter_comm Z B.1]
  have hps_eq : ps = (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1) + (B.1 ∩ Z).card * ((B.1 ∩ Z).card - 1) := by
    dsimp only [ps]; rw [hF, sum_pair hAB]
  have ha3 : (A.1 ∩ Z).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (card_eq_three_of_mem_L3 hle3 A.2)
  have hb3 : (B.1 ∩ Z).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (card_eq_three_of_mem_L3 hle3 B.2)
  set a := (A.1 ∩ Z).card
  set b := (B.1 ∩ Z).card
  refine ⟨hm6, ?_, ?_⟩
  · rw [hm_eq, hps_eq]; interval_cases a <;> interval_cases b <;> omega
  · rw [hm_eq, hps_eq]; interval_cases a <;> interval_cases b <;> omega

private lemma sum_colors_pairs_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {c3 : ↑(L3 L) → Fin 8} (J : Finset (Fin 8)) (Z : Block) :
    ∑ c ∈ J, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
      ≤ Z.card * (Z.card - 1) := by
  calc ∑ c ∈ J, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
      ≤ ∑ c : Fin 8, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1) :=
          sum_le_sum_of_subset (subset_univ J)
    _ = ∑ A ∈ (L3 L).attach, (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1) :=
          sum_fiberwise_of_maps_to (g := c3) (fun _ _ => mem_univ _) _
    _ = ∑ b ∈ L3 L, (b ∩ Z).card * ((b ∩ Z).card - 1) :=
          sum_attach (L3 L) (fun b => (b ∩ Z).card * ((b ∩ Z).card - 1))
    _ ≤ Z.card * (Z.card - 1) := sum_pairs_L3_on_Z_le hlin Z

private lemma hall_defect {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (avail : α → Finset β)
    (_hsub : ∀ a ∈ A, avail a ⊆ B) (k : ℕ) (hk : k ≤ A.card)
    (hhall : ∀ J ⊆ A, k + J.card ≤ A.card + (J.biUnion avail).card) :
    ∃ S ⊆ A, S.card = k ∧ ∃ f : α → β, Set.InjOn f S ∧ ∀ a ∈ S, f a ∈ avail a := by
  let d := A.card - k
  let t : {a // a ∈ A} → Finset (β ⊕ Fin d) := fun a =>
    (avail a.1).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr
  have hcond : ∀ J : Finset {a // a ∈ A}, J.card ≤ (J.biUnion t).card := by
    intro J
    by_cases hJe : J = ∅
    · subst hJe; simp
    set J0 : Finset α := J.image Subtype.val
    have hJ0sub : J0 ⊆ A := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
    have hJ0card : J0.card = J.card := card_image_of_injective _ Subtype.val_injective
    have hbi_eq : J.biUnion t = (J0.biUnion avail).image Sum.inl ∪ (univ : Finset (Fin d)).image Sum.inr := by
      ext z; simp only [t, J0, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
      rcases z with b | r
      · constructor
        · rintro ⟨a, haJ, ⟨b', hb', hEq⟩ | ⟨_, hEq⟩⟩
          · injection hEq with hb; subst hb; exact Or.inl ⟨b', ⟨a.1, ⟨a, haJ, rfl⟩, hb'⟩, rfl⟩
          · nomatch hEq
        · rintro (⟨b', ⟨a, ⟨x, hxJ, rfl⟩, hb'⟩, hEq⟩ | ⟨_, hEq⟩)
          · injection hEq with hb; subst hb; exact ⟨x, hxJ, Or.inl ⟨b', hb', rfl⟩⟩
          · nomatch hEq
      · constructor
        · intro _; exact Or.inr ⟨r, rfl⟩
        · intro _; obtain ⟨x, hxJ⟩ := nonempty_iff_ne_empty.mpr hJe
          exact ⟨x, hxJ, Or.inr ⟨r, rfl⟩⟩
    have hdisj : Disjoint ((J0.biUnion avail).image Sum.inl) ((univ : Finset (Fin d)).image Sum.inr) := by
      rw [disjoint_left]; intro z h1 h2
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, hEq⟩ := mem_image.mp h2
      nomatch hEq
    rw [hbi_eq, card_union_of_disjoint hdisj,
      card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
    have := hhall J0 hJ0sub; omega
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hcond
  set S_sub : Finset {a // a ∈ A} := univ.filter fun a => ∃ b : β, g a = Sum.inl b
  set Bad_sub : Finset {a // a ∈ A} := univ.filter fun a => ¬ ∃ b : β, g a = Sum.inl b
  have hBad_le : Bad_sub.card ≤ d := by
    have hsub_inr : Bad_sub.image g ⊆ (univ : Finset (Fin d)).image Sum.inr := by
      intro z hz; obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have hnot := (mem_filter.mp ha).2
      rcases hg : g a with b | r
      · exact absurd ⟨b, hg⟩ hnot
      · exact mem_image.mpr ⟨r, mem_univ r, rfl⟩
    calc Bad_sub.card = (Bad_sub.image g).card := (card_image_of_injective _ hginj).symm
      _ ≤ ((univ : Finset (Fin d)).image Sum.inr).card := card_le_card hsub_inr
      _ = d := by rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin]
  have hS_add : S_sub.card + Bad_sub.card = A.card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset {a // a ∈ A}))
      (p := fun a => ∃ b : β, g a = Sum.inl b)
    simpa [S_sub, Bad_sub] using this
  have hS_ge : k ≤ S_sub.card := by omega
  obtain ⟨S0, hS0sub, hS0card⟩ := exists_subset_card_eq hS_ge
  set S : Finset α := S0.image Subtype.val
  have hSA : S ⊆ A := fun a ha => by obtain ⟨x, _, rfl⟩ := mem_image.mp ha; exact x.2
  have hScard : S.card = k := by rw [card_image_of_injective _ Subtype.val_injective, hS0card]
  have hex_b : ∀ a (ha : a ∈ S), ∃ b ∈ avail a, g ⟨a, hSA ha⟩ = Sum.inl b := by
    intro a ha
    obtain ⟨x, hxS0, rfl⟩ := mem_image.mp ha
    obtain ⟨b, hb⟩ := (mem_filter.mp (hS0sub hxS0)).2
    have hgm := hgmem x; rw [hb] at hgm
    rcases mem_union.mp hgm with hl | hr
    · obtain ⟨b', hb', hEq⟩ := mem_image.mp hl
      injection hEq with hbb; subst hbb; exact ⟨b', hb', hb⟩
    · obtain ⟨_, _, hEq⟩ := mem_image.mp hr; nomatch hEq
  let f : α → β := fun a => if ha : a ∈ S then (hex_b a ha).choose else Classical.arbitrary β
  refine ⟨S, hSA, hScard, f, ?_, ?_⟩
  · intro a₁ h1 a₂ h2 heq
    have h1S : a₁ ∈ S := mem_coe.mp h1; have h2S : a₂ ∈ S := mem_coe.mp h2
    simp only [f, h1S, h2S, dite_true] at heq
    have hg1 := (hex_b a₁ h1S).choose_spec.2
    have hg2 := (hex_b a₂ h2S).choose_spec.2
    have hgeq : g ⟨a₁, hSA h1S⟩ = g ⟨a₂, hSA h2S⟩ := by rw [hg1, hg2, heq]
    exact congrArg Subtype.val (hginj hgeq)
  · intro a ha; simp only [f, ha, dite_true]; exact (hex_b a ha).choose_spec.1

/-- Generic constructive star-matching extension via defect-Hall + linear pair-8 bounds. -/
private lemma extend_star_matching {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV : IsValid L c3 M)
    (u : Fin 12) (C_u : Finset (Fin 8)) (N_u : Block) (need B_cap : ℕ)
    (hCu : ∀ c ∈ C_u, u ∈ Uset (L3 L) c3 c ∧ deg (M c) u = 0)
    (hNu : ∀ w ∈ N_u, w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c)
    (hneed : need ≤ C_u.card)
    (hBcap : ∀ J ⊆ C_u, ∑ c ∈ J, (N_u.filter fun w => deg (M c) w = 1).card ≤ B_cap)
    (harith : ∀ s z : ℕ, s ≤ C_u.card → z ≤ N_u.card → N_u.card + C_u.card + 1 ≤ z + need + s →
      6 * s + B_cap < s * z ∨
      z * (z - 1) + 4 * B_cap + 12 * s < 4 * s * z ∨
      z * (z - 1) + 2 * B_cap + 4 * s < 2 * s * z) :
    ∃ M' : Fin 8 → Space, IsValid L c3 M' ∧
      (∀ c, M c ⊆ M' c) ∧
      (∀ v, deg (Grem L M') v ≤ deg (Grem L M) v) ∧
      deg (Grem L M') u + need = deg (Grem L M) u ∧
      (∑ c : Fin 8, (M' c).card = (∑ c : Fin 8, (M c).card) + need) ∧
      (∀ c e, e ∈ M' c → e ∈ M c ∨ ∃ w ∈ N_u, e = {u, w}) := by
  let avail : Fin 8 → Block := fun c => N_u.filter fun w => w ∈ Uset (L3 L) c3 c ∧ deg (M c) w = 0
  have hhall : ∀ J ⊆ C_u, need + J.card ≤ C_u.card + (J.biUnion avail).card := by
    intro J hJ
    by_contra hlt
    have hsub_N : J.biUnion avail ⊆ N_u := fun w hw => by
      obtain ⟨c, _, hwc⟩ := mem_biUnion.mp hw; exact (mem_filter.mp hwc).1
    set Z : Block := N_u \ J.biUnion avail
    have hZadd : Z.card + (J.biUnion avail).card = N_u.card := card_sdiff_add_card_eq_card hsub_N
    have hZle : Z.card ≤ N_u.card := by omega
    have hJle : J.card ≤ C_u.card := card_le_card hJ
    have hcond : N_u.card + C_u.card + 1 ≤ Z.card + need + J.card := by omega
    -- For every c ∈ J, every w ∈ Z has w ∈ Cset c or deg (M c) w = 1!
    have hcov_Z : ∀ c ∈ J, Z.card ≤ (Z ∩ Cset (L3 L) c3 c).card + (N_u.filter fun w => deg (M c) w = 1).card := by
      intro c hcJ
      have hsub : Z ⊆ (Z ∩ Cset (L3 L) c3 c) ∪ (N_u.filter fun w => deg (M c) w = 1) := fun w hwZ => by
        have hwN : w ∈ N_u := (mem_sdiff.mp hwZ).1
        have hw_not : w ∉ avail c := fun ha => (mem_sdiff.mp hwZ).2 (mem_biUnion.mpr ⟨c, hcJ, ha⟩)
        by_cases hC : w ∈ Cset (L3 L) c3 c
        · exact mem_union_left _ (mem_inter.mpr ⟨hwZ, hC⟩)
        · apply mem_union_right
          have hwU : w ∈ Uset (L3 L) c3 c := mem_sdiff.mpr ⟨mem_univ w, hC⟩
          have hne0 : deg (M c) w ≠ 0 := fun h0 => hw_not (mem_filter.mpr ⟨hwN, hwU, h0⟩)
          have hle1 := deg_matching_le_one (hV.2.1 c) w
          exact mem_filter.mpr ⟨hwN, by omega⟩
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hsum_Z : J.card * Z.card ≤ (∑ c ∈ J, (Z ∩ Cset (L3 L) c3 c).card) +
        ∑ c ∈ J, (N_u.filter fun w => deg (M c) w = 1).card := by
      rw [← sum_add_distrib]
      calc J.card * Z.card = ∑ _c ∈ J, Z.card := by rw [sum_const, smul_eq_mul]
        _ ≤ _ := sum_le_sum hcov_Z
    have hcap := hBcap J hJ
    have hsum_m6 : ∑ c ∈ J, (Z ∩ Cset (L3 L) c3 c).card ≤ 6 * J.card := by
      calc ∑ c ∈ J, (Z ∩ Cset (L3 L) c3 c).card
          ≤ ∑ _c ∈ J, 6 := sum_le_sum fun c _ => (color_pairs_linear_lb hle3 hc3 hpair c Z).1
        _ = 6 * J.card := by rw [sum_const, smul_eq_mul, mul_comm]
    let ps : Fin 8 → ℕ := fun c =>
      ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
    have hps_le : ∑ c ∈ J, ps c ≤ Z.card * (Z.card - 1) := sum_colors_pairs_le hlin J Z
    have h4 : 4 * ∑ c ∈ J, (Z ∩ Cset (L3 L) c3 c).card ≤ (∑ c ∈ J, ps c) + 12 * J.card := by
      rw [mul_sum]
      calc ∑ c ∈ J, 4 * (Z ∩ Cset (L3 L) c3 c).card
          ≤ ∑ c ∈ J, (ps c + 12) := sum_le_sum fun c _ => (color_pairs_linear_lb hle3 hc3 hpair c Z).2.1
        _ = (∑ c ∈ J, ps c) + 12 * J.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have h2 : 2 * ∑ c ∈ J, (Z ∩ Cset (L3 L) c3 c).card ≤ (∑ c ∈ J, ps c) + 4 * J.card := by
      rw [mul_sum]
      calc ∑ c ∈ J, 2 * (Z ∩ Cset (L3 L) c3 c).card
          ≤ ∑ c ∈ J, (ps c + 4) := sum_le_sum fun c _ => (color_pairs_linear_lb hle3 hc3 hpair c Z).2.2
        _ = (∑ c ∈ J, ps c) + 4 * J.card := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    rcases harith J.card Z.card hJle hZle hcond with hA | hB | hC
    · omega
    · rw [Nat.mul_assoc] at hB; omega
    · rw [Nat.mul_assoc] at hC; omega
  obtain ⟨S, hSC, hScard, f, hfinj, hfavail⟩ :=
    hall_defect C_u N_u avail (fun _ _ => filter_subset _ _) need hneed hhall
  let M' : Fin 8 → Space := fun c => if c ∈ S then insert ({u, f c} : Block) (M c) else M c
  have hnot_in : ∀ c ∈ S, ({u, f c} : Block) ∉ M c := fun c hc =>
    (hNu (f c) (mem_filter.mp (hfavail c hc)).1).2.2 c
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
      · rcases mem_insert.mp he with rfl | heM
        · exact (hNu (f c) (mem_filter.mp (hfavail c hc)).1).2.1
        · exact hV.1 c heM
      · exact hV.1 c he
    · intro c e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; split_ifs at h1 h2 with hc
      · rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with hzu | hzf
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) u).mp (hCu c (hSC hc)).2 e₂ h2M (hzu ▸ hz2)
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) (f c)).mp (mem_filter.mp (hfavail c hc)).2.2 e₂ h2M (hzf ▸ hz2)
        · rw [disjoint_right]; intro z hz2 hz1
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with hzu | hzf
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) u).mp (hCu c (hSC hc)).2 e₁ h1M (hzu ▸ hz1)
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) (f c)).mp (mem_filter.mp (hfavail c hc)).2.2 e₁ h1M (hzf ▸ hz1)
        · exact hV.2.1 c e₁ h1M e₂ h2M hne
      · exact hV.2.1 c e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj
      dsimp only [M'] at hi hj
      have hdisj_old := disjoint_left.mp (hV.2.2.1 i j hij)
      by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp only [hiS, hjS, ite_true, ite_false] at hi hj
      · rcases mem_insert.mp hi with rfl | hiM <;> rcases mem_insert.mp hj with hEq | hjM
        · have hfi_mem : f i ∈ ({u, f j} : Block) := hEq ▸ mem_insert_of_mem (mem_singleton_self (f i))
          simp only [mem_insert, mem_singleton] at hfi_mem
          rcases hfi_mem with hu | hfj
          · exact (hNu (f i) (mem_filter.mp (hfavail i hiS)).1).1 hu
          · exact hij (hfinj (mem_coe.mpr hiS) (mem_coe.mpr hjS) hfj)
        · exact (hNu (f i) (mem_filter.mp (hfavail i hiS)).1).2.2 j hjM
        · exact (hNu (f j) (mem_filter.mp (hfavail j hjS)).1).2.2 i (hEq ▸ hiM)
        · exact hdisj_old hiM hjM
      · rcases mem_insert.mp hi with rfl | hiM
        · exact (hNu (f i) (mem_filter.mp (hfavail i hiS)).1).2.2 j hj
        · exact hdisj_old hiM hj
      · rcases mem_insert.mp hj with rfl | hjM
        · exact (hNu (f j) (mem_filter.mp (hfavail j hjS)).1).2.2 i hi
        · exact hdisj_old hi hjM
      · exact hdisj_old hi hj
    · intro c e he; dsimp only [M'] at he; split_ifs at he with hc
      · rcases mem_insert.mp he with rfl | heM
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (hCu c (hSC hc)).1
          · exact (mem_filter.mp (hfavail c hc)).2.1
        · exact hV.2.2.2 c e heM
      · exact hV.2.2.2 c e he
  have hsubM : ∀ c, M c ⊆ M' c := fun c => by
    dsimp only [M']; split_ifs; exact subset_insert _ _; exact subset_rfl
  have hdeg_le : ∀ v, deg (Grem L M') v ≤ deg (Grem L M) v := fun v => by
    have hsubG : inc (Grem L M') v ⊆ inc (Grem L M) v := fun e he => by
      have he' := mem_filter.mp he; have hs := mem_sdiff.mp he'.1
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs.1, fun hU => hs.2 ?_⟩, he'.2⟩
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hU
      exact mem_biUnion.mpr ⟨c, mem_univ c, hsubM c hc⟩
    exact card_le_card hsubG
  have hdeg_u_M' : ∑ c : Fin 8, deg (M' c) u = (∑ c : Fin 8, deg (M c) u) + need := by
    have hpt : ∀ c : Fin 8, deg (M' c) u = deg (M c) u + (if c ∈ S then 1 else 0) := fun c => by
      by_cases hc : c ∈ S
      · have h0 := (hCu c (hSC hc)).2
        have h1 : deg (M' c) u = 1 := (deg_matching_eq_one_iff (hV'.2.1 c) u).mpr
          ⟨{u, f c}, by dsimp only [M']; rw [if_pos hc]; exact mem_insert_self _ _, mem_insert_self u _⟩
        simp [hc, h0, h1]
      · simp [M', hc]
    rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, ← card_filter, filter_mem_eq_inter, univ_inter, hScard]
  have hdeg_u : deg (Grem L M') u + need = deg (Grem L M) u := by
    have h1 := deg_Grem_add_sum_M hV u; have h2 := deg_Grem_add_sum_M hV' u; omega
  have hcard_M' : ∑ c : Fin 8, (M' c).card = (∑ c : Fin 8, (M c).card) + need := by
    have hpt : ∀ c : Fin 8, (M' c).card = (M c).card + (if c ∈ S then 1 else 0) := fun c => by
      by_cases hc : c ∈ S
      · dsimp only [M']; rw [if_pos hc, card_insert_of_notMem (hnot_in c hc)]; simp [hc]
      · simp [M', hc]
    rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, ← card_filter, filter_mem_eq_inter, univ_inter, hScard]
  refine ⟨M', hV', hsubM, hdeg_le, hdeg_u, hcard_M', fun c e he => ?_⟩
  dsimp only [M'] at he; split_ifs at he with hc
  · rcases mem_insert.mp he with rfl | heM
    · exact Or.inr ⟨f c, (mem_filter.mp (hfavail c hc)).1, rfl⟩
    · exact Or.inl heM
  · exact Or.inl he

private lemma sum_cap_le_two_card {M : Fin 8 → Space}
    (hL2 : ∀ c, M c ⊆ E2 L)
    (hmatch : ∀ c, ∀ e₁ ∈ M c, ∀ e₂ ∈ M c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (N : Block) (J : Finset (Fin 8)) :
    ∑ c ∈ J, (N.filter fun w => deg (M c) w = 1).card ≤ 2 * ∑ c : Fin 8, (M c).card := by
  calc ∑ c ∈ J, (N.filter fun w => deg (M c) w = 1).card
      ≤ ∑ c : Fin 8, (N.filter fun w => deg (M c) w = 1).card := sum_le_sum_of_subset (subset_univ J)
    _ ≤ ∑ c : Fin 8, 2 * (M c).card := sum_le_sum fun c _ => by
        have hsub : N.filter (fun w => deg (M c) w = 1) ⊆ (M c).biUnion id := fun w hw => by
          obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hmatch c) w).mp (mem_filter.mp hw).2
          exact mem_biUnion.mpr ⟨e, heM, hwe⟩
        calc (N.filter fun w => deg (M c) w = 1).card
            ≤ ((M c).biUnion id).card := card_le_card hsub
          _ ≤ ∑ e ∈ M c, e.card := card_biUnion_le
          _ = ∑ _e ∈ M c, 2 := sum_congr rfl fun e he => (mem_filter.mp (hL2 c he)).2
          _ = 2 * (M c).card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ = 2 * ∑ c : Fin 8, (M c).card := (mul_sum _ _ _).symm

/- ## Section 3: Stage 1 — Constructive `∀ v, deg_{G'}(v) ≤ 4` for All `H3` Profiles -/

private lemma exists_deg_le_four_n2_zero {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (hge1 : ∀ v : Fin 12, 1 ≤ deg (L3 L) v)
    (hn1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card = 1)
    (hn2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 0)
    (hH5_le4 : (H5 L).card ≤ 4) :
    ∃ M : Fin 8 → Space, IsValid L c3 M ∧ ∀ v : Fin 12, deg (Grem L M) v ≤ 4 := by
  obtain ⟨v1, hv1f⟩ := card_eq_one.mp hn1
  have hv1m : v1 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 1) := hv1f.symm ▸ mem_singleton_self v1
  have hv1_d1 : deg (L3 L) v1 = 1 := (mem_filter.mp hv1m).2
  have hother_ge3 : ∀ w : Fin 12, w ≠ v1 → 3 ≤ deg (L3 L) w := fun w hne => by
    have h1 := hge1 w
    have hne1 : deg (L3 L) w ≠ 1 := fun h => hne (mem_singleton.mp (hv1f ▸ mem_filter.mpr ⟨mem_univ w, h⟩))
    have hne2 : deg (L3 L) w ≠ 2 := fun h => by
      have hpos : 0 < (univ.filter fun u : Fin 12 => deg (L3 L) u = 2).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, h⟩⟩
      omega
    omega
  set C3 := (H5 L).erase v1
  have hv1_H5 : v1 ∈ H5 L := mem_filter.mpr ⟨mem_univ v1, by omega⟩
  have hC3_le3 : C3.card ≤ 3 := by rw [card_erase_of_mem hv1_H5]; omega
  -- Inductively match every c ∈ S ⊆ C3 (at most 1 edge per vertex!)
  have hstep_C3 : ∀ S : Block, S ⊆ C3 →
      ∃ M : Fin 8 → Space, IsValid L c3 M ∧ (∑ c : Fin 8, (M c).card ≤ S.card) ∧
        (∀ x ∈ S, deg (Grem L M) x ≤ 4) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun _ => ∅, ⟨fun _ => empty_subset _, fun _ _ h => (notMem_empty _ h).elim,
        fun _ _ _ => disjoint_empty_left _, fun _ _ h => (notMem_empty _ h).elim⟩, by simp,
        fun _ h => (notMem_empty _ h).elim⟩
    | insert x S' hxS' ih =>
      intro hsub
      obtain ⟨M, hV, hcardM, hdegS'⟩ := ih (subset_trans (subset_insert x S') hsub)
      have hxC3 : x ∈ C3 := hsub (mem_insert_self x S')
      have hxd3 : deg (L3 L) x = 3 := by
        have h1 := (mem_filter.mp (mem_erase.mp hxC3).2).2
        have h2 := hother_ge3 x (mem_erase.mp hxC3).1; omega
      have hxd2 : deg (E2 L) x = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x; omega
      by_cases hx4 : deg (Grem L M) x ≤ 4
      · refine ⟨M, hV, le_trans hcardM (by rw [card_insert_of_notMem hxS']; omega), fun y hy => ?_⟩
        rcases mem_insert.mp hy with rfl | hy'
        · exact hx4
        · exact hdegS' y hy'
      · have hxg5 : deg (Grem L M) x = 5 := by have := deg_Grem_add_sum_M hV x; omega
        have hxm0 : ∑ c : Fin 8, deg (M c) x = 0 := by have := deg_Grem_add_sum_M hV x; omega
        have hxm0_each : ∀ c : Fin 8, deg (M c) x = 0 := fun c => by
          have := single_le_sum (f := fun i : Fin 8 => deg (M i) x) (fun _ _ => Nat.zero_le _) (mem_univ c); omega
        let Cx : Finset (Fin 8) := univ.filter fun c => x ∈ Uset (L3 L) c3 c
        let Nx : Block := univ.filter fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 L
        have hCx5 : Cx.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hxd3]
        have hNx5 : Nx.card = 5 := by
          have himg : Nx.image (fun w => ({x, w} : Block)) = inc (E2 L) x := by
            ext e; simp only [Nx, inc, mem_image, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨w, ⟨_, hE2⟩, rfl⟩; exact ⟨hE2, mem_insert_self x {w}⟩
            · rintro ⟨hE2, hxe⟩
              obtain ⟨w, hwx, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 hxe
              exact ⟨w, ⟨hwx, hE2⟩, rfl⟩
          have hinj : Set.InjOn (fun w => ({x, w} : Block)) ↑Nx := by
            intro w₁ h1 w₂ h2 heq; dsimp only at heq
            have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
            have hm : w₁ ∈ ({x, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
            simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
          rw [← card_image_of_injOn hinj, himg]; exact hxd2
        have hS'le2 : S'.card ≤ 2 := by
          have := card_le_card hsub; rw [card_insert_of_notMem hxS'] at this; omega
        obtain ⟨M', hV', _, hdeg_le, hdeg_x, hcard_M', _⟩ :=
          extend_star_matching hlin hle3 hc3 hpair hV x Cx Nx 1 4
            (fun c hc => ⟨(mem_filter.mp hc).2, hxm0_each c⟩)
            (fun w hw => ⟨(mem_filter.mp hw).2.1, (mem_filter.mp hw).2.2, fun c hM =>
              (deg_matching_eq_zero_iff (hV.2.1 c) x).mp (hxm0_each c) {x, w} hM (mem_insert_self x _)⟩)
            (by omega)
            (fun J _ => (sum_cap_le_two_card hV.1 hV.2.1 Nx J).trans (by omega))
            (fun s z hs hz hcond => by
              rw [hCx5] at hs hcond; rw [hNx5] at hz hcond
              have hs5 : s = 5 := by omega
              have hz5 : z = 5 := by omega
              subst hs5; subst hz5; right; left; omega)
        refine ⟨M', hV', by rw [card_insert_of_notMem hxS']; omega, fun y hy => ?_⟩
        rcases mem_insert.mp hy with rfl | hy'
        · omega
        · exact (hdeg_le y).trans (hdegS' y hy')
  obtain ⟨M, hV, hcardM, hdegC3⟩ := hstep_C3 C3 subset_rfl
  by_cases hv1_4 : deg (Grem L M) v1 ≤ 4
  · refine ⟨M, hV, fun v => ?_⟩
    by_cases hvH : v ∈ H5 L
    · by_cases hvv1 : v = v1
      · exact hvv1 ▸ hv1_4
      · exact hdegC3 v (mem_erase.mpr ⟨hvv1, hvH⟩)
    · have hd4 : 4 ≤ deg (L3 L) v := by
        have := mem_filter.not.mp hvH; simp only [mem_univ, true_and, not_le] at this; omega
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
      have := deg_Grem_add_sum_M hV v; omega
  -- Otherwise extend at v1 to reach deg_{G'}(v1) ≤ 4!
  have hv1_d2 : deg (E2 L) v1 = 9 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v1; omega
  set t := ∑ c : Fin 8, deg (M c) v1
  have ht_eq : deg (Grem L M) v1 + t = 9 := by have := deg_Grem_add_sum_M hV v1; omega
  have ht_le3 : t ≤ 3 := by
    have h1 : t ≤ ∑ c : Fin 8, (M c).card := sum_le_sum fun c _ => card_le_card (filter_subset _ _)
    omega
  set need := 5 - t
  let Cv : Finset (Fin 8) := univ.filter fun c => v1 ∈ Uset (L3 L) c3 c ∧ deg (M c) v1 = 0
  let Nv : Block := univ.filter fun w => w ≠ v1 ∧ ({v1, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({v1, w} : Block) ∉ M c
  have hCv_card : Cv.card = 7 - t := by
    have hU := card_uncovered_colors_eq hc3 v1
    have hM1 : (univ.filter fun c : Fin 8 => deg (M c) v1 = 1).card = t := by
      dsimp only [t]; rw [card_filter]; refine sum_congr rfl fun c _ => ?_
      have := deg_matching_le_one (hV.2.1 c) v1
      by_cases h1 : deg (M c) v1 = 1 <;> simp [h1]; omega
    have hsub : (univ.filter fun c : Fin 8 => deg (M c) v1 = 1) ⊆ univ.filter (fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c) :=
      fun c hc => by
        obtain ⟨e, heM, hv1e⟩ := (deg_matching_eq_one_iff (hV.2.1 c) v1).mp (mem_filter.mp hc).2
        exact mem_filter.mpr ⟨mem_univ c, hV.2.2.2 c e heM hv1e⟩
    have heq : Cv = (univ.filter fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c) \ (univ.filter fun c : Fin 8 => deg (M c) v1 = 1) := by
      ext c; simp only [Cv, mem_filter, mem_sdiff, mem_univ, true_and]
      have := deg_matching_le_one (hV.2.1 c) v1
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [heq, card_sdiff_of_subset hsub, hU, hM1, hv1_d1]
  have hNv_card : Nv.card = 9 - t := by
    have himg : Nv.image (fun w => ({v1, w} : Block)) = inc (Grem L M) v1 := by
      ext e; simp only [Nv, inc, Grem, mem_image, mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨w, ⟨_, hE2, hnoM⟩, rfl⟩
        exact ⟨⟨hE2, fun ⟨c, hc⟩ => hnoM c hc⟩, mem_insert_self v1 {w}⟩
      · rintro ⟨⟨hE2, hnoU⟩, hv1e⟩
        obtain ⟨w, hwv1, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 hv1e
        exact ⟨w, ⟨hwv1, hE2, fun c hc => hnoU ⟨c, hc⟩⟩, rfl⟩
    have hinj : Set.InjOn (fun w => ({v1, w} : Block)) ↑Nv := by
      intro w₁ h1 w₂ h2 heq; dsimp only at heq
      have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
      have hm : w₁ ∈ ({v1, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
      simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
    rw [← card_image_of_injOn hinj, himg]; change deg (Grem L M) v1 = 9 - t; omega
  have hBcap : ∀ J ⊆ Cv, ∑ c ∈ J, (Nv.filter fun w => deg (M c) w = 1).card ≤ 2 * (3 - t) := by
    intro J _
    have hle_rem : ∑ c : Fin 8, (Nv.filter fun w => deg (M c) w = 1).card ≤
        2 * ∑ c : Fin 8, ((M c).filter fun e => v1 ∉ e).card := by
      rw [mul_sum]; refine sum_le_sum fun c _ => ?_
      have hsub : Nv.filter (fun w => deg (M c) w = 1) ⊆ ((M c).filter fun e => v1 ∉ e).biUnion id := fun w hw => by
        have hw' := mem_filter.mp hw
        obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 c) w).mp hw'.2
        have hv1_ne : v1 ∉ e := fun hv1e => by
          have heq : e = {v1, w} := by
            obtain ⟨z, hzv1, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 c heM)).2 hv1e
            simp only [mem_insert, mem_singleton] at hwe
            rcases hwe with h | rfl
            · exact ((mem_filter.mp hw'.1).2.1 h).elim
            · rfl
          exact (mem_filter.mp hw'.1).2.2.2 c (heq ▸ heM)
        exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heM, hv1_ne⟩, hwe⟩
      calc (Nv.filter fun w => deg (M c) w = 1).card
          ≤ (((M c).filter fun e => v1 ∉ e).biUnion id).card := card_le_card hsub
        _ ≤ ∑ e ∈ (M c).filter (fun e => v1 ∉ e), e.card := card_biUnion_le
        _ = ∑ _e ∈ (M c).filter (fun e => v1 ∉ e), 2 :=
            sum_congr rfl fun e he => (mem_filter.mp (hV.1 c (mem_filter.mp he).1)).2
        _ = 2 * ((M c).filter fun e => v1 ∉ e).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsplit_M : ∀ c : Fin 8, deg (M c) v1 + ((M c).filter fun e => v1 ∉ e).card = (M c).card := fun c =>
      card_filter_add_card_filter_not (s := M c) (p := fun e => v1 ∈ e)
    have hsum_split : t + ∑ c : Fin 8, ((M c).filter fun e => v1 ∉ e).card = ∑ c : Fin 8, (M c).card := by
      dsimp only [t]; rw [← sum_add_distrib, sum_congr rfl fun c _ => hsplit_M c]
    calc ∑ c ∈ J, (Nv.filter fun w => deg (M c) w = 1).card
        ≤ ∑ c : Fin 8, (Nv.filter fun w => deg (M c) w = 1).card := sum_le_sum_of_subset (subset_univ J)
      _ ≤ 2 * ∑ c : Fin 8, ((M c).filter fun e => v1 ∉ e).card := hle_rem
      _ ≤ 2 * (3 - t) := by omega
  obtain ⟨M', hV', _, hdeg_le, hdeg_v1, _, _⟩ :=
    extend_star_matching hlin hle3 hc3 hpair hV v1 Cv Nv need (2 * (3 - t))
      (fun c hc => (mem_filter.mp hc).2)
      (fun w hw => (mem_filter.mp hw).2)
      (by omega) hBcap
      (fun s z hs hz hcond => by
        rw [hCv_card] at hs hcond; rw [hNv_card] at hz hcond
        dsimp only [need] at hcond
        have hs7 : s ≤ 7 := by omega
        have hz9 : z ≤ 9 := by omega
        have ht3 : t ≤ 3 := ht_le3
        interval_cases t <;> interval_cases s <;> interval_cases z <;> first | (left; omega) | (right; left; omega))
  refine ⟨M', hV', fun v => ?_⟩
  by_cases hvH : v ∈ H5 L
  · by_cases hvv1 : v = v1
    · subst hvv1; omega
    · exact (hdeg_le v).trans (hdegC3 v (mem_erase.mpr ⟨hvv1, hvH⟩))
  · have hd4 : 4 ≤ deg (L3 L) v := by
      have := mem_filter.not.mp hvH; simp only [mem_univ, true_and, not_le] at this; omega
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    have := deg_Grem_add_sum_M hV' v; omega

private lemma exists_deg_le_four_n2_one {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (hge1 : ∀ v : Fin 12, 1 ≤ deg (L3 L) v)
    (hn1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card = 1)
    (hn2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1)
    (hH5_eq3 : (H5 L).card = 3) :
    ∃ M : Fin 8 → Space, IsValid L c3 M ∧ ∀ v : Fin 12, deg (Grem L M) v ≤ 4 := by
  obtain ⟨v1, hv1f⟩ := card_eq_one.mp hn1
  obtain ⟨v2, hv2f⟩ := card_eq_one.mp hn2
  have hv1m : v1 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 1) := hv1f.symm ▸ mem_singleton_self v1
  have hv2m : v2 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := hv2f.symm ▸ mem_singleton_self v2
  have hv1_d1 : deg (L3 L) v1 = 1 := (mem_filter.mp hv1m).2
  have hv2_d3 : deg (L3 L) v2 = 2 := (mem_filter.mp hv2m).2
  have hv12 : v1 ≠ v2 := fun h => by rw [h] at hv1_d1; omega
  have hv1_H5 : v1 ∈ H5 L := mem_filter.mpr ⟨mem_univ v1, by omega⟩
  have hv2_H5 : v2 ∈ H5 L := mem_filter.mpr ⟨mem_univ v2, by omega⟩
  have hrem1 : (((H5 L).erase v1).erase v2).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, hv2_H5⟩), card_erase_of_mem hv1_H5, hH5_eq3]
  obtain ⟨v3, hv3f⟩ := card_eq_one.mp hrem1
  have hv3_in : v3 ∈ ((H5 L).erase v1).erase v2 := hv3f.symm ▸ mem_singleton_self v3
  have hv3_ne2 : v3 ≠ v2 := (mem_erase.mp hv3_in).1
  have hv3_ne1 : v3 ≠ v1 := (mem_erase.mp (mem_erase.mp hv3_in).2).1
  have hv3_H5 : v3 ∈ H5 L := (mem_erase.mp (mem_erase.mp hv3_in).2).2
  have hv3_d3 : deg (L3 L) v3 = 3 := by
    have h1 := hge1 v3
    have hle := (mem_filter.mp hv3_H5).2
    have hne1 : deg (L3 L) v3 ≠ 1 := fun h => hv3_ne1 (mem_singleton.mp (hv1f ▸ mem_filter.mpr ⟨mem_univ v3, h⟩))
    have hne2 : deg (L3 L) v3 ≠ 2 := fun h => hv3_ne2 (mem_singleton.mp (hv2f ▸ mem_filter.mpr ⟨mem_univ v3, h⟩))
    omega
  have hH5_eq : H5 L = {v1, v2, v3} := by
    apply (eq_of_subset_of_card_le (fun x hx => by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hv1_H5; exact hv2_H5; exact hv3_H5) _).symm
    rw [card_insert_of_notMem (by simp [hv12, hv3_ne1.symm]), card_pair hv3_ne2.symm, hH5_eq3]
  have hv1_d2 : deg (E2 L) v1 = 9 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v1; omega
  have hv2_d2 : deg (E2 L) v2 = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v2; omega
  have hv3_d2 : deg (E2 L) v3 = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v3; omega
  -- Step 0: If {v1, v2} ∈ E2 L, match {v1, v2} in a common uncovered color col_ab!
  have hstep0 : ∃ (M0 : Fin 8 → Space) (ab : ℕ), IsValid L c3 M0 ∧ (ab = 0 ∨ ab = 1) ∧
      (ab = 1 → ({v1, v2} : Block) ∈ E2 L ∧ ∃ col_ab : Fin 8, M0 col_ab = {{v1, v2}} ∧ ∀ c ≠ col_ab, M0 c = ∅) ∧
      (ab = 0 → ({v1, v2} : Block) ∉ E2 L ∧ ∀ c : Fin 8, M0 c = ∅) := by
    by_cases h12 : ({v1, v2} : Block) ∈ E2 L
    · have hU1 := card_uncovered_colors_eq hc3 v1
      have hU2 := card_uncovered_colors_eq hc3 v2
      have hne : ((univ.filter fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c) ∩
          (univ.filter fun c : Fin 8 => v2 ∈ Uset (L3 L) c3 c)).Nonempty := by
        apply card_pos.mp
        have hu := card_inter_add_card_union (univ.filter fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c)
          (univ.filter fun c : Fin 8 => v2 ∈ Uset (L3 L) c3 c)
        have hle8 : ((univ.filter fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c) ∪
            (univ.filter fun c : Fin 8 => v2 ∈ Uset (L3 L) c3 c)).card ≤ 8 :=
          (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
        omega
      obtain ⟨col_ab, hcol⟩ := hne
      have hc1 := (mem_filter.mp (mem_inter.mp hcol).1).2
      have hc2 := (mem_filter.mp (mem_inter.mp hcol).2).2
      let M0 : Fin 8 → Space := fun c => if c = col_ab then {{v1, v2}} else ∅
      have hV0 : IsValid L c3 M0 := by
        refine ⟨fun c e he => ?_, fun c e₁ h1 e₂ h2 hne => ?_, fun i j hij => ?_, fun c e he => ?_⟩
        · dsimp only [M0] at he; split_ifs at he
          · exact (mem_singleton.mp he) ▸ h12
          · exact (notMem_empty e he).elim
        · dsimp only [M0] at h1 h2; split_ifs at h1 h2
          · exact (hne ((mem_singleton.mp h1).trans (mem_singleton.mp h2).symm)).elim
          · exact (notMem_empty e₁ h1).elim
        · rw [disjoint_left]; intro e hi hj; dsimp only [M0] at hi hj
          split_ifs at hi hj with h1 h2
          · exact hij (h1.trans h2.symm)
          · exact notMem_empty e hj
          · exact notMem_empty e hi
          · exact notMem_empty e hi
        · dsimp only [M0] at he; split_ifs at he with hc
          · rw [mem_singleton.mp he, hc]; intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl; exact hc1; exact hc2
          · exact (notMem_empty e he).elim
      exact ⟨M0, 1, hV0, Or.inr rfl, fun _ => ⟨h12, col_ab, by simp [M0], fun c h => by simp [M0, h]⟩, fun h => by omega⟩
    · refine ⟨fun _ => ∅, 0, ⟨fun _ => empty_subset _, fun _ _ h => (notMem_empty _ h).elim,
        fun _ _ _ => disjoint_empty_left _, fun _ _ h => (notMem_empty _ h).elim⟩, Or.inl rfl,
        fun h => by omega, fun _ => ⟨h12, fun _ => rfl⟩⟩
  obtain ⟨M0, ab, hV0, hab01, hab1, hab0⟩ := hstep0
  have hM0_card : ∑ c : Fin 8, (M0 c).card = ab := by
    rcases hab01 with rfl | rfl
    · simp [(hab0 rfl).2]
    · obtain ⟨_, col_ab, h1, h2⟩ := hab1 rfl
      rw [sum_eq_single col_ab (fun c _ hc => by rw [h2 c hc]; simp) (fun h => (h (mem_univ _)).elim), h1, card_singleton]
  have hM0_only12 : ∀ c e, e ∈ M0 c → e = {v1, v2} := fun c e he => by
    rcases hab01 with rfl | rfl
    · rw [(hab0 rfl).2 c] at he; exact (notMem_empty e he).elim
    · obtain ⟨_, col_ab, h1, h2⟩ := hab1 rfl
      by_cases hc : c = col_ab
      · rw [hc, h1] at he; exact mem_singleton.mp he
      · rw [h2 c hc] at he; exact (notMem_empty e he).elim
  have hM0_deg_other : ∀ w, w ≠ v1 → w ≠ v2 → ∀ c, deg (M0 c) w = 0 := fun w h1 h2 c =>
    (deg_matching_eq_zero_iff (hV0.2.1 c) w).mpr fun e he hw => by
      have heq := hM0_only12 c e he; rw [heq, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl; exact h1 rfl; exact h2 rfl
  have hM0_deg_v1 : ∑ c : Fin 8, deg (M0 c) v1 = ab := by
    rcases hab01 with rfl | rfl
    · simp [(hab0 rfl).2, deg, inc]
    · obtain ⟨_, col_ab, h1, h2⟩ := hab1 rfl
      rw [sum_eq_single col_ab (fun c _ hc => by rw [h2 c hc]; simp [deg, inc]) (fun h => (h (mem_univ _)).elim)]
      exact (deg_matching_eq_one_iff (hV0.2.1 col_ab) v1).mpr ⟨{v1, v2}, h1.symm ▸ mem_singleton_self _, mem_insert_self v1 _⟩
  have hM0_deg_v2 : ∑ c : Fin 8, deg (M0 c) v2 = ab := by
    rcases hab01 with rfl | rfl
    · simp [(hab0 rfl).2, deg, inc]
    · obtain ⟨_, col_ab, h1, h2⟩ := hab1 rfl
      rw [sum_eq_single col_ab (fun c _ hc => by rw [h2 c hc]; simp [deg, inc]) (fun h => (h (mem_univ _)).elim)]
      exact (deg_matching_eq_one_iff (hV0.2.1 col_ab) v2).mpr ⟨{v1, v2}, h1.symm ▸ mem_singleton_self _, mem_insert_of_mem (mem_singleton_self v2)⟩
  -- Step 1: Match 1 edge at v3 avoiding {v1, v2} completely!
  let Cv3 : Finset (Fin 8) := univ.filter fun c => v3 ∈ Uset (L3 L) c3 c
  let Nv3 : Block := (univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L) \ {v1, v2}
  have hCv3_card : Cv3.card = 5 := by rw [card_uncovered_colors_eq hc3 v3, hv3_d3]
  have hNv3_ge3 : 3 ≤ Nv3.card := by
    have h5 : (univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L).card = 5 := by
      have himg : (univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L).image (fun w => ({v3, w} : Block)) = inc (E2 L) v3 := by
        ext e; simp only [inc, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, ⟨_, hE2⟩, rfl⟩; exact ⟨hE2, mem_insert_self v3 {w}⟩
        · rintro ⟨hE2, h3e⟩
          obtain ⟨w, hw3, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 h3e
          exact ⟨w, ⟨hw3, hE2⟩, rfl⟩
      have hinj : Set.InjOn (fun w => ({v3, w} : Block)) ↑(univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L) := by
        intro w₁ h1 w₂ h2 heq; dsimp only at heq
        have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
        have hm : w₁ ∈ ({v3, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
        simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
      rw [← card_image_of_injOn hinj, himg]; exact hv3_d2
    have hs := card_sdiff_add_card_inter (univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L) {v1, v2}
    have hle2 : ((univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L) ∩ {v1, v2}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    dsimp only [Nv3]; omega
  obtain ⟨M1, hV1, hM01, hdeg01, hdeg_v3, hcard_M1, hnew1⟩ :=
    extend_star_matching hlin hle3 hc3 hpair hV0 v3 Cv3 Nv3 1 0
      (fun c hc => ⟨(mem_filter.mp hc).2, hM0_deg_other v3 hv3_ne1 hv3_ne2 c⟩)
      (fun w hw => by
        have hw' := mem_sdiff.mp hw; have hwf := (mem_filter.mp hw'.1).2
        have hne12 : w ≠ v1 ∧ w ≠ v2 := by simpa [mem_insert, mem_singleton, not_or] using hw'.2
        exact ⟨hwf.1, hwf.2, fun c hM => by
          have heq := hM0_only12 c _ hM
          have hm : v3 ∈ ({v1, v2} : Block) := heq ▸ mem_insert_self v3 {w}
          simp [hv3_ne1, hv3_ne2] at hm⟩)
      (by omega)
      (fun J _ => by
        have hzero : ∀ c ∈ J, (Nv3.filter fun w => deg (M0 c) w = 1).card = 0 := fun c _ => by
          rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
          have hw' := mem_filter.mp hw
          have hne12 : w ≠ v1 ∧ w ≠ v2 := by simpa [Nv3, mem_sdiff, mem_insert, mem_singleton, not_or] using (mem_sdiff.mp hw'.1).2
          have := hM0_deg_other w hne12.1 hne12.2 c; omega
        rw [sum_congr rfl hzero, sum_const_zero])
      (fun s z hs hz hcond => by
        have hNle5 : Nv3.card ≤ 5 := by
          have h5 : (univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L).card = 5 := by
            have himg : (univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L).image (fun w => ({v3, w} : Block)) = inc (E2 L) v3 := by
              ext e; simp only [inc, mem_image, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨w, ⟨_, hE2⟩, rfl⟩; exact ⟨hE2, mem_insert_self v3 {w}⟩
              · rintro ⟨hE2, h3e⟩
                obtain ⟨w, hw3, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 h3e
                exact ⟨w, ⟨hw3, hE2⟩, rfl⟩
            have hinj : Set.InjOn (fun w => ({v3, w} : Block)) ↑(univ.filter fun w => w ≠ v3 ∧ ({v3, w} : Block) ∈ E2 L) := by
              intro w₁ h1 w₂ h2 heq; dsimp only at heq
              have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
              have hm : w₁ ∈ ({v3, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
              simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
            rw [← card_image_of_injOn hinj, himg]; exact hv3_d2
          exact (card_le_card sdiff_subset).trans_eq h5
        rw [hCv3_card] at hs hcond
        have hs5 : s = 5 := by omega
        have hz3 : 3 ≤ z := by omega
        have hz5 : z ≤ 5 := by omega
        subst hs5
        interval_cases z <;> right <;> right <;> omega)
  have hdeg_v3_le4 : deg (Grem L M1) v3 ≤ 4 := by
    have := deg_Grem_add_sum_M hV0 v3; omega
  -- Notice M1's new edge does NOT touch v1 or v2!
  have hM1_v1_eq : ∀ c, deg (M1 c) v1 = deg (M0 c) v1 := fun c => by
    have heq : inc (M1 c) v1 = inc (M0 c) v1 := by
      ext e; simp only [inc, mem_filter]
      exact ⟨fun ⟨h1, hv1e⟩ => ⟨(hnew1 c e h1).resolve_right (by
        rintro ⟨w, hw, rfl⟩; simp only [mem_insert, mem_singleton] at hv1e
        rcases hv1e with h | h; exact hv3_ne1 h.symm
        exact (mem_sdiff.mp hw).2 (h ▸ mem_insert_self v1 {v2})), hv1e⟩, fun ⟨h0, hv1e⟩ => ⟨hM01 c h0, hv1e⟩⟩
    unfold deg; rw [heq]
  have hM1_v2_eq : ∀ c, deg (M1 c) v2 = deg (M0 c) v2 := fun c => by
    have heq : inc (M1 c) v2 = inc (M0 c) v2 := by
      ext e; simp only [inc, mem_filter]
      exact ⟨fun ⟨h1, hv2e⟩ => ⟨(hnew1 c e h1).resolve_right (by
        rintro ⟨w, hw, rfl⟩; simp only [mem_insert, mem_singleton] at hv2e
        rcases hv2e with h | h; exact hv3_ne2 h.symm
        exact (mem_sdiff.mp hw).2 (h ▸ mem_insert_of_mem (mem_singleton_self v2))), hv2e⟩, fun ⟨h0, hv2e⟩ => ⟨hM01 c h0, hv2e⟩⟩
    unfold deg; rw [heq]
  -- Step 2: Match (3 - ab) edges at v2 avoiding v1!
  let Cv2 : Finset (Fin 8) := univ.filter fun c => v2 ∈ Uset (L3 L) c3 c ∧ deg (M1 c) v2 = 0
  let Nv2 : Block := (univ.filter fun w => w ≠ v2 ∧ ({v2, w} : Block) ∈ E2 L).erase v1
  have hCv2_card : Cv2.card = 6 - ab := by
    have hU := card_uncovered_colors_eq hc3 v2
    have hM1_v2 : (univ.filter fun c : Fin 8 => deg (M1 c) v2 = 1).card = ab := by
      rw [← hM0_deg_v2, card_filter]; refine sum_congr rfl fun c _ => ?_
      rw [hM1_v2_eq c]; have := deg_matching_le_one (hV0.2.1 c) v2
      by_cases h1 : deg (M0 c) v2 = 1 <;> simp [h1]; omega
    have hsub : (univ.filter fun c : Fin 8 => deg (M1 c) v2 = 1) ⊆ univ.filter (fun c : Fin 8 => v2 ∈ Uset (L3 L) c3 c) :=
      fun c hc => by
        obtain ⟨e, heM, hv2e⟩ := (deg_matching_eq_one_iff (hV1.2.1 c) v2).mp (mem_filter.mp hc).2
        exact mem_filter.mpr ⟨mem_univ c, hV1.2.2.2 c e heM hv2e⟩
    have heq : Cv2 = (univ.filter fun c : Fin 8 => v2 ∈ Uset (L3 L) c3 c) \ (univ.filter fun c : Fin 8 => deg (M1 c) v2 = 1) := by
      ext c; simp only [Cv2, mem_filter, mem_sdiff, mem_univ, true_and]
      have := deg_matching_le_one (hV1.2.1 c) v2
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [heq, card_sdiff_of_subset hsub, hU, hM1_v2, hv2_d3]
  have hNv2_card : Nv2.card = 7 - ab := by
    have h7 : (univ.filter fun w => w ≠ v2 ∧ ({v2, w} : Block) ∈ E2 L).card = 7 := by
      have himg : (univ.filter fun w => w ≠ v2 ∧ ({v2, w} : Block) ∈ E2 L).image (fun w => ({v2, w} : Block)) = inc (E2 L) v2 := by
        ext e; simp only [inc, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, ⟨_, hE2⟩, rfl⟩; exact ⟨hE2, mem_insert_self v2 {w}⟩
        · rintro ⟨hE2, h2e⟩
          obtain ⟨w, hw2, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 h2e
          exact ⟨w, ⟨hw2, hE2⟩, rfl⟩
      have hinj : Set.InjOn (fun w => ({v2, w} : Block)) ↑(univ.filter fun w => w ≠ v2 ∧ ({v2, w} : Block) ∈ E2 L) := by
        intro w₁ h1 w₂ h2 heq; dsimp only at heq
        have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
        have hm : w₁ ∈ ({v2, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
        simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
      rw [← card_image_of_injOn hinj, himg]; exact hv2_d2
    dsimp only [Nv2]
    rcases hab01 with rfl | rfl
    · rw [erase_eq_of_notMem (fun h => (hab0 rfl).1 (by rw [pair_comm]; exact (mem_filter.mp h).2.2)), h7]
    · rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ v1, hv12, by rw [pair_comm]; exact (hab1 rfl).1⟩), h7]
  have hBcap2 : ∀ J ⊆ Cv2, ∑ c ∈ J, (Nv2.filter fun w => deg (M1 c) w = 1).card ≤ 2 := by
    intro J _
    have hle : ∑ c : Fin 8, (Nv2.filter fun w => deg (M1 c) w = 1).card ≤
        2 * ∑ c : Fin 8, ((M1 c) \ (M0 c)).card := by
      rw [mul_sum]; refine sum_le_sum fun c _ => ?_
      have hsub : Nv2.filter (fun w => deg (M1 c) w = 1) ⊆ ((M1 c) \ (M0 c)).biUnion id := fun w hw => by
        have hw' := mem_filter.mp hw
        obtain ⟨e, heM1, hwe⟩ := (deg_matching_eq_one_iff (hV1.2.1 c) w).mp hw'.2
        have hnot0 : e ∉ M0 c := fun h0 => by
          have heq := hM0_only12 c e h0; rw [heq, mem_insert, mem_singleton] at hwe
          rcases hwe with rfl | rfl
          · exact (mem_erase.mp hw'.1).1 rfl
          · exact (mem_filter.mp (mem_erase.mp hw'.1).2).2.1 rfl
        exact mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨heM1, hnot0⟩, hwe⟩
      calc (Nv2.filter fun w => deg (M1 c) w = 1).card
          ≤ (((M1 c) \ (M0 c)).biUnion id).card := card_le_card hsub
        _ ≤ ∑ e ∈ (M1 c) \ (M0 c), e.card := card_biUnion_le
        _ = ∑ _e ∈ (M1 c) \ (M0 c), 2 := sum_congr rfl fun e he => (mem_filter.mp (hV1.1 c (mem_sdiff.mp he).1)).2
        _ = 2 * ((M1 c) \ (M0 c)).card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hdiff_sum : ∑ c : Fin 8, ((M1 c) \ (M0 c)).card = 1 := by
      have hpt : ∀ c : Fin 8, ((M1 c) \ (M0 c)).card + (M0 c).card = (M1 c).card := fun c =>
        card_sdiff_add_card_eq_card (hM01 c)
      have hs : (∑ c : Fin 8, ((M1 c) \ (M0 c)).card) + ∑ c : Fin 8, (M0 c).card = ∑ c : Fin 8, (M1 c).card := by
        rw [← sum_add_distrib, sum_congr rfl fun c _ => hpt c]
      omega
    exact (sum_le_sum_of_subset (subset_univ J)).trans (hle.trans (by omega))
  obtain ⟨M2, hV2, hM12, hdeg12, hdeg_v2, hcard_M2, hnew2⟩ :=
    extend_star_matching hlin hle3 hc3 hpair hV1 v2 Cv2 Nv2 (3 - ab) 2
      (fun c hc => (mem_filter.mp hc).2)
      (fun w hw => by
        have hw' := mem_erase.mp hw; have hwf := (mem_filter.mp hw'.2).2
        refine ⟨hwf.1, hwf.2, fun c hM1 => ?_⟩
        rcases hnew1 c _ hM1 with h0 | ⟨w', hw', hEq⟩
        · have heq := hM0_only12 c _ h0
          have hm : w ∈ ({v1, v2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
          simp [hw'.1, hwf.1] at hm
        · have hm : v2 ∈ ({v3, w'} : Block) := hEq ▸ mem_insert_self v2 {w}
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h; exact hv3_ne2 h.symm
          exact (mem_sdiff.mp hw').2 (h ▸ mem_insert_of_mem (mem_singleton_self v2)))
      (by omega) hBcap2
      (fun s z hs hz hcond => by
        rw [hCv2_card] at hs hcond; rw [hNv2_card] at hz hcond
        rcases hab01 with rfl | rfl
        · interval_cases s <;> interval_cases z <;> first | (left; omega) | (right; left; omega)
        · interval_cases s <;> interval_cases z <;> first | (left; omega) | (right; left; omega))
  have hdeg_v2_le4 : deg (Grem L M2) v2 ≤ 4 := by
    have h1 := deg_Grem_add_sum_M hV1 v2
    have h2 : ∑ c : Fin 8, deg (M1 c) v2 = ab := by rw [sum_congr rfl fun c _ => hM1_v2_eq c]; exact hM0_deg_v2
    omega
  -- Notice M2's new edges do NOT touch v1!
  have hM2_v1_eq : ∀ c, deg (M2 c) v1 = deg (M0 c) v1 := fun c => by
    have heq : inc (M2 c) v1 = inc (M0 c) v1 := by
      ext e; simp only [inc, mem_filter]
      constructor
      · rintro ⟨h2, hv1e⟩
        rcases hnew2 c e h2 with h1 | ⟨w, hw, rfl⟩
        · have : e ∈ inc (M1 c) v1 := mem_filter.mpr ⟨h1, hv1e⟩
          have h10 := hM1_v1_eq c
          rcases hnew1 c e h1 with h0 | ⟨w', hw', rfl⟩
          · exact ⟨h0, hv1e⟩
          · simp only [mem_insert, mem_singleton] at hv1e
            rcases hv1e with h | h; exact (hv3_ne1 h.symm).elim
            exact ((mem_sdiff.mp hw').2 (h ▸ mem_insert_self v1 {v2})).elim
        · simp only [mem_insert, mem_singleton] at hv1e
          rcases hv1e with h | h; exact (hv12 h).elim
          exact ((mem_erase.mp hw).1 h.symm).elim
      · rintro ⟨h0, hv1e⟩; exact ⟨hM12 c (hM01 c h0), hv1e⟩
    unfold deg; rw [heq]
  -- Step 3: Match (5 - ab) edges at v1 avoiding v2!
  let Cv1 : Finset (Fin 8) := univ.filter fun c => v1 ∈ Uset (L3 L) c3 c ∧ deg (M2 c) v1 = 0
  let Nv1 : Block := (univ.filter fun w => w ≠ v1 ∧ ({v1, w} : Block) ∈ E2 L).erase v2
  have hCv1_card : Cv1.card = 7 - ab := by
    have hU := card_uncovered_colors_eq hc3 v1
    have hM2_v1 : (univ.filter fun c : Fin 8 => deg (M2 c) v1 = 1).card = ab := by
      rw [← hM0_deg_v1, card_filter]; refine sum_congr rfl fun c _ => ?_
      rw [hM2_v1_eq c]; have := deg_matching_le_one (hV0.2.1 c) v1
      by_cases h1 : deg (M0 c) v1 = 1 <;> simp [h1]; omega
    have hsub : (univ.filter fun c : Fin 8 => deg (M2 c) v1 = 1) ⊆ univ.filter (fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c) :=
      fun c hc => by
        obtain ⟨e, heM, hv1e⟩ := (deg_matching_eq_one_iff (hV2.2.1 c) v1).mp (mem_filter.mp hc).2
        exact mem_filter.mpr ⟨mem_univ c, hV2.2.2.2 c e heM hv1e⟩
    have heq : Cv1 = (univ.filter fun c : Fin 8 => v1 ∈ Uset (L3 L) c3 c) \ (univ.filter fun c : Fin 8 => deg (M2 c) v1 = 1) := by
      ext c; simp only [Cv1, mem_filter, mem_sdiff, mem_univ, true_and]
      have := deg_matching_le_one (hV2.2.1 c) v1
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [heq, card_sdiff_of_subset hsub, hU, hM2_v1, hv1_d1]
  have hNv1_card : Nv1.card = 9 - ab := by
    have h9 : (univ.filter fun w => w ≠ v1 ∧ ({v1, w} : Block) ∈ E2 L).card = 9 := by
      have himg : (univ.filter fun w => w ≠ v1 ∧ ({v1, w} : Block) ∈ E2 L).image (fun w => ({v1, w} : Block)) = inc (E2 L) v1 := by
        ext e; simp only [inc, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨w, ⟨_, hE2⟩, rfl⟩; exact ⟨hE2, mem_insert_self v1 {w}⟩
        · rintro ⟨hE2, h1e⟩
          obtain ⟨w, hw1, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 h1e
          exact ⟨w, ⟨hw1, hE2⟩, rfl⟩
      have hinj : Set.InjOn (fun w => ({v1, w} : Block)) ↑(univ.filter fun w => w ≠ v1 ∧ ({v1, w} : Block) ∈ E2 L) := by
        intro w₁ h1 w₂ h2 heq; dsimp only at heq
        have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
        have hm : w₁ ∈ ({v1, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
        simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
      rw [← card_image_of_injOn hinj, himg]; exact hv1_d2
    dsimp only [Nv1]
    rcases hab01 with rfl | rfl
    · rw [erase_eq_of_notMem (fun h => (hab0 rfl).1 (mem_filter.mp h).2.2), h9]
    · rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ v2, hv12.symm, (hab1 rfl).1⟩), h9]
  -- Bound B_cap at v1: M1\M0 (1 edge) contributes ≤ 2, M2\M1 (3 - ab edges at v2 ∉ Nv1) contributes ≤ 3 - ab!
  have hBcap1 : ∀ J ⊆ Cv1, ∑ c ∈ J, (Nv1.filter fun w => deg (M2 c) w = 1).card ≤ 5 - ab := by
    intro J _
    have hpt : ∀ c : Fin 8, (Nv1.filter fun w => deg (M2 c) w = 1).card ≤
        2 * ((M1 c) \ (M0 c)).card + ((M2 c) \ (M1 c)).card := fun c => by
      have hsub : Nv1.filter (fun w => deg (M2 c) w = 1) ⊆
          (((M1 c) \ (M0 c)).biUnion id) ∪ (((M2 c) \ (M1 c)).biUnion fun e => e.erase v2) := fun w hw => by
        have hw' := mem_filter.mp hw
        have hw_ne2 : w ≠ v2 := (mem_erase.mp hw'.1).1
        have hw_ne1 : w ≠ v1 := (mem_filter.mp (mem_erase.mp hw'.1).2).2.1
        obtain ⟨e, heM2, hwe⟩ := (deg_matching_eq_one_iff (hV2.2.1 c) w).mp hw'.2
        by_cases h1 : e ∈ M1 c
        · apply mem_union_left
          have hnot0 : e ∉ M0 c := fun h0 => by
            have heq := hM0_only12 c e h0; rw [heq, mem_insert, mem_singleton] at hwe
            rcases hwe with rfl | rfl; exact hw_ne1 rfl; exact hw_ne2 rfl
          exact mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨h1, hnot0⟩, hwe⟩
        · apply mem_union_right
          exact mem_biUnion.mpr ⟨e, mem_sdiff.mpr ⟨heM2, h1⟩, mem_erase.mpr ⟨hw_ne2, hwe⟩⟩
      have h1 : (((M1 c) \ (M0 c)).biUnion id).card ≤ 2 * ((M1 c) \ (M0 c)).card := by
        calc (((M1 c) \ (M0 c)).biUnion id).card
            ≤ ∑ e ∈ (M1 c) \ (M0 c), e.card := card_biUnion_le
          _ = ∑ _e ∈ (M1 c) \ (M0 c), 2 := sum_congr rfl fun e he => (mem_filter.mp (hV1.1 c (mem_sdiff.mp he).1)).2
          _ = 2 * ((M1 c) \ (M0 c)).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h2 : (((M2 c) \ (M1 c)).biUnion fun e => e.erase v2).card ≤ ((M2 c) \ (M1 c)).card := by
        calc (((M2 c) \ (M1 c)).biUnion fun e => e.erase v2).card
            ≤ ∑ e ∈ (M2 c) \ (M1 c), (e.erase v2).card := card_biUnion_le
          _ = ∑ _e ∈ (M2 c) \ (M1 c), 1 := sum_congr rfl fun e he => by
              have hne1 := (mem_sdiff.mp he).2
              obtain ⟨w, _, rfl⟩ := (hnew2 c e (mem_sdiff.mp he).1).resolve_left hne1
              rw [card_erase_of_mem (mem_insert_self v2 _), (mem_filter.mp (hV2.1 c (mem_sdiff.mp he).1)).2]
          _ = ((M2 c) \ (M1 c)).card := by rw [sum_const, smul_eq_mul, mul_one]
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add h1 h2))
    have hd1 : ∑ c : Fin 8, ((M1 c) \ (M0 c)).card = 1 := by
      have h := fun c => card_sdiff_add_card_eq_card (hM01 c)
      have hs : (∑ c : Fin 8, ((M1 c) \ (M0 c)).card) + ∑ c : Fin 8, (M0 c).card = ∑ c : Fin 8, (M1 c).card := by
        rw [← sum_add_distrib, sum_congr rfl fun c _ => h c]
      omega
    have hd2 : ∑ c : Fin 8, ((M2 c) \ (M1 c)).card = 3 - ab := by
      have h := fun c => card_sdiff_add_card_eq_card (hM12 c)
      have hs : (∑ c : Fin 8, ((M2 c) \ (M1 c)).card) + ∑ c : Fin 8, (M1 c).card = ∑ c : Fin 8, (M2 c).card := by
        rw [← sum_add_distrib, sum_congr rfl fun c _ => h c]
      omega
    calc ∑ c ∈ J, (Nv1.filter fun w => deg (M2 c) w = 1).card
        ≤ ∑ c : Fin 8, (Nv1.filter fun w => deg (M2 c) w = 1).card := sum_le_sum_of_subset (subset_univ J)
      _ ≤ ∑ c : Fin 8, (2 * ((M1 c) \ (M0 c)).card + ((M2 c) \ (M1 c)).card) := sum_le_sum fun c _ => hpt c
      _ = 2 * (∑ c : Fin 8, ((M1 c) \ (M0 c)).card) + ∑ c : Fin 8, ((M2 c) \ (M1 c)).card := by
          rw [sum_add_distrib, mul_sum]
      _ = 5 - ab := by omega
  obtain ⟨M3, hV3, _, hdeg23, hdeg_v1, _, _⟩ :=
    extend_star_matching hlin hle3 hc3 hpair hV2 v1 Cv1 Nv1 (5 - ab) (5 - ab)
      (fun c hc => (mem_filter.mp hc).2)
      (fun w hw => by
        have hw' := mem_erase.mp hw; have hwf := (mem_filter.mp hw'.2).2
        refine ⟨hwf.1, hwf.2, fun c hM2 => ?_⟩
        rcases hnew2 c _ hM2 with h1 | ⟨w', _, hEq⟩
        · rcases hnew1 c _ h1 with h0 | ⟨w'', hw'', hEq⟩
          · have heq := hM0_only12 c _ h0
            have hm : w ∈ ({v1, v2} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w)
            simp [hwf.1, hw'.1] at hm
          · have hm : v1 ∈ ({v3, w''} : Block) := hEq ▸ mem_insert_self v1 {w}
            simp only [mem_insert, mem_singleton] at hm
            rcases hm with h | h; exact hv3_ne1 h.symm
            exact (mem_sdiff.mp hw'').2 (h ▸ mem_insert_self v1 {v2})
        · have hm : v2 ∈ ({v1, w} : Block) := hEq.symm ▸ mem_insert_self v2 {w'}
          simp [hv12.symm, hw'.1.symm] at hm)
      (by omega) hBcap1
      (fun s z hs hz hcond => by
        rw [hCv1_card] at hs hcond; rw [hNv1_card] at hz hcond
        rcases hab01 with rfl | rfl
        · interval_cases s <;> interval_cases z <;> first | (left; omega) | (right; left; omega)
        · interval_cases s <;> interval_cases z <;> first | (left; omega) | (right; left; omega))
  refine ⟨M3, hV3, fun v => ?_⟩
  by_cases hvH : v ∈ H5 L
  · rw [hH5_eq, mem_insert, mem_insert, mem_singleton] at hvH
    rcases hvH with hv1 | hv2 | hv3
    · rw [hv1]
      have h1 := deg_Grem_add_sum_M hV2 v1
      have h2 : ∑ c : Fin 8, deg (M2 c) v1 = ab := by rw [sum_congr rfl fun c _ => hM2_v1_eq c]; exact hM0_deg_v1
      omega
    · rw [hv2]; exact (hdeg23 v2).trans hdeg_v2_le4
    · rw [hv3]; exact (hdeg23 v3).trans ((hdeg12 v3).trans hdeg_v3_le4)
  · have hd4 : 4 ≤ deg (L3 L) v := by
      have := mem_filter.not.mp hvH; simp only [mem_univ, true_and, not_le] at this; omega
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    have := deg_Grem_add_sum_M hV3 v; omega

/- ## Section 4: Stage 2 — `T`-Acyclicity Over `{M : Valid ∧ ∀ v, deg_{G'}(v) ≤ 4}` -/

private def IsV4 (L : Space) (c3 : ↑(L3 L) → Fin 8) (M : Fin 8 → Space) : Prop :=
  IsValid L c3 M ∧ ∀ v : Fin 12, deg (Grem L M) v ≤ 4

private def scoreT (L : Space) (M : Fin 8 → Space) : ℕ :=
  1000 * (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).card + ∑ c : Fin 8, (M c).card

private lemma exists_min_V4 {L : Space} {c3 : ↑(L3 L) → Fin 8}
    (M₀ : Fin 8 → Space) (h0 : IsV4 L c3 M₀) :
    ∃ M : Fin 8 → Space, IsV4 L c3 M ∧ ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M' := by
  let S : Finset (Fin 8 → Space) := (Fintype.piFinset fun _ : Fin 8 => (E2 L).powerset).filter fun M => IsV4 L c3 M
  have h0S : M₀ ∈ S := mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c => mem_powerset.mpr (h0.1.1 c), h0⟩
  obtain ⟨M, hMS, hmin⟩ := exists_min_image S (scoreT L) ⟨M₀, h0S⟩
  exact ⟨M, (mem_filter.mp hMS).2, fun M' hV4' =>
    hmin M' (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun c => mem_powerset.mpr (hV4'.1.1 c), hV4'⟩)⟩

private lemma add_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {x y : Fin 12}
    (hxyG : ({x, y} : Block) ∈ Grem L M)
    (hxU : x ∈ Uset (L3 L) c3 c) (hyU : y ∈ Uset (L3 L) c3 c)
    (hx0 : deg (M c) x = 0) (hy0 : deg (M c) y = 0) :
    let M' : Fin 8 → Space := Function.update M c (insert {x, y} (M c))
    IsValid L c3 M' ∧
    (∀ v : Fin 12, deg (Grem L M') v = deg (Grem L M) v - (if v = x ∨ v = y then 1 else 0)) := by
  intro M'
  have hE2 : ({x, y} : Block) ∈ E2 L := (mem_sdiff.mp hxyG).1
  have hxy : x ≠ y := by
    intro h; subst h
    have h2 : ({x, x} : Block).card = 2 := (mem_filter.mp hE2).2
    simp at h2
  have hnotM : ∀ j : Fin 8, ({x, y} : Block) ∉ M j := fun j hj =>
    (mem_sdiff.mp hxyG).2 (mem_biUnion.mpr ⟨j, mem_univ j, hj⟩)
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM; exact hE2; exact hV.1 i heM
      · rw [Function.update_of_ne hi] at he; exact hV.1 i he
    · intro i e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with hzx | hzy
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp hx0 e₂ h2M (hzx ▸ hz2)
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) y).mp hy0 e₂ h2M (hzy ▸ hz2)
        · rw [disjoint_right]; intro z hz2 hz1; simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with hzx | hzy
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp hx0 e₁ h1M (hzx ▸ hz1)
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) y).mp hy0 e₁ h1M (hzy ▸ hz1)
        · exact hV.2.1 i e₁ h1M e₂ h2M hne
      · rw [Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj; dsimp only [M'] at hi hj
      by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi; rw [Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hiM
        · exact hnotM j hj
        · exact disjoint_left.mp (hV.2.2.1 i j hij) hiM hj
      · rw [Function.update_of_ne hic] at hi
        by_cases hjc : j = c
        · subst hjc; rw [Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hjM
          · exact hnotM i hi
          · exact disjoint_left.mp (hV.2.2.1 i j hij) hi hjM
        · rw [Function.update_of_ne hjc] at hj; exact disjoint_left.mp (hV.2.2.1 i j hij) hi hj
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hxU; exact hyU
        · exact hV.2.2.2 i e heM
      · rw [Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hG' : Grem L M' = (Grem L M).erase {x, y} := by
    ext e; simp only [Grem, mem_sdiff, mem_erase, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨he2, hnot⟩
      refine ⟨fun heq => hnot ⟨c, by dsimp only [M']; rw [Function.update_self, heq]; exact mem_insert_self _ _⟩,
        he2, fun ⟨i, hi⟩ => hnot ⟨i, ?_⟩⟩
      dsimp only [M']; by_cases hic : i = c
      · subst hic; rw [Function.update_self]; exact mem_insert_of_mem hi
      · rw [Function.update_of_ne hic]; exact hi
    · rintro ⟨hne, he2, hnot⟩
      refine ⟨he2, fun ⟨i, hi⟩ => ?_⟩
      dsimp only [M'] at hi; by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi
        rcases mem_insert.mp hi with rfl | hiM; exact hne rfl; exact hnot ⟨i, hiM⟩
      · rw [Function.update_of_ne hic] at hi; exact hnot ⟨i, hi⟩
  refine ⟨hV', fun v => ?_⟩
  unfold deg; rw [hG']
  by_cases hv : v = x ∨ v = y
  · have hmem : ({x, y} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨hxyG, by rcases hv with rfl | rfl <;> simp⟩
    have heq : inc ((Grem L M).erase {x, y}) v = (inc (Grem L M) v).erase {x, y} := by
      ext e; simp only [inc, mem_filter, mem_erase]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, card_erase_of_mem hmem, if_pos hv]
  · have heq : inc ((Grem L M).erase {x, y}) v = inc (Grem L M) v := by
      ext e; simp only [inc, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h2, h3⟩, fun ⟨h2, h3⟩ => ⟨⟨fun h => hv (by rw [h] at h3; simpa using h3), h2⟩, h3⟩⟩
    rw [heq, if_neg hv]; omega

private lemma swap_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {x y z : Fin 12}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyG : ({x, y} : Block) ∈ Grem L M) (hyzM : ({y, z} : Block) ∈ M c)
    (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (M c) x = 0) :
    let M' : Fin 8 → Space := Function.update M c (insert {x, y} ((M c).erase {y, z}))
    IsValid L c3 M' ∧
    (∑ i : Fin 8, (M' i).card = ∑ i : Fin 8, (M i).card) ∧
    (∀ v : Fin 12, deg (Grem L M') v =
      if v = x then deg (Grem L M) x - 1
      else if v = z then deg (Grem L M) z + 1
      else deg (Grem L M) v) := by
  intro M'
  have hE2_xy : ({x, y} : Block) ∈ E2 L := (mem_sdiff.mp hxyG).1
  have hE2_yz : ({y, z} : Block) ∈ E2 L := hV.1 c hyzM
  have hnotM_xy : ∀ j : Fin 8, ({x, y} : Block) ∉ M j := fun j hj =>
    (mem_sdiff.mp hxyG).2 (mem_biUnion.mpr ⟨j, mem_univ j, hj⟩)
  have hxy_ne_yz : ({x, y} : Block) ≠ {y, z} := fun h => by
    have hm : x ∈ ({y, z} : Block) := h ▸ mem_insert_self x {y}; simp [hxy, hxz] at hm
  have hyU : y ∈ Uset (L3 L) c3 c := hV.2.2.2 c {y, z} hyzM (mem_insert_self y {z})
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM; exact hE2_xy; exact hV.1 i (mem_erase.mp heM).2
      · rw [Function.update_of_ne hi] at he; exact hV.1 i he
    · intro i e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · have h2' := mem_erase.mp h2M
          rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with hwx | hwy
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp hx0 e₂ h2'.2 (hwx ▸ hw2)
          · exact disjoint_left.mp (hV.2.1 i e₂ h2'.2 {y, z} hyzM h2'.1) (hwy ▸ hw2) (mem_insert_self y {z})
        · have h1' := mem_erase.mp h1M
          rw [disjoint_right]; intro w hw2 hw1; simp only [mem_insert, mem_singleton] at hw2
          rcases hw2 with hwx | hwy
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp hx0 e₁ h1'.2 (hwx ▸ hw1)
          · exact disjoint_left.mp (hV.2.1 i e₁ h1'.2 {y, z} hyzM h1'.1) (hwy ▸ hw1) (mem_insert_self y {z})
        · exact hV.2.1 i e₁ (mem_erase.mp h1M).2 e₂ (mem_erase.mp h2M).2 hne
      · rw [Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj; dsimp only [M'] at hi hj
      by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi; rw [Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hiM
        · exact hnotM_xy j hj
        · exact disjoint_left.mp (hV.2.2.1 i j hij) (mem_erase.mp hiM).2 hj
      · rw [Function.update_of_ne hic] at hi
        by_cases hjc : j = c
        · subst hjc; rw [Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hjM
          · exact hnotM_xy i hi
          · exact disjoint_left.mp (hV.2.2.1 i j hij) hi (mem_erase.mp hjM).2
        · rw [Function.update_of_ne hjc] at hj; exact disjoint_left.mp (hV.2.2.1 i j hij) hi hj
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hxU; exact hyU
        · exact hV.2.2.2 i e (mem_erase.mp heM).2
      · rw [Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hcard_eq : ∑ i : Fin 8, (M' i).card = ∑ i : Fin 8, (M i).card := by
    refine sum_congr rfl fun i _ => ?_
    dsimp only [M']; by_cases hi : i = c
    · subst hi; rw [Function.update_self, card_insert_of_notMem (fun h => hnotM_xy i (mem_erase.mp h).2),
        card_erase_of_mem hyzM]
      have hpos : 0 < (M i).card := card_pos.mpr ⟨{y, z}, hyzM⟩; omega
    · rw [Function.update_of_ne hi]
  have hG' : Grem L M' = insert {y, z} ((Grem L M).erase {x, y}) := by
    ext e; simp only [Grem, mem_sdiff, mem_insert, mem_erase, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨he2, hnot⟩
      by_cases heyz : e = {y, z}
      · exact Or.inl heyz
      · right; refine ⟨fun hexy => hnot ⟨c, by dsimp only [M']; rw [Function.update_self, hexy]; exact mem_insert_self _ _⟩,
          he2, fun ⟨i, hi⟩ => hnot ⟨i, ?_⟩⟩
        dsimp only [M']; by_cases hi_c : i = c
        · subst hi_c; rw [Function.update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨heyz, hi⟩)
        · rw [Function.update_of_ne hi_c]; exact hi
    · rintro (rfl | ⟨hne_xy, he2, hnot⟩)
      · refine ⟨hE2_yz, fun ⟨i, hi⟩ => ?_⟩
        dsimp only [M'] at hi; by_cases hi_c : i = c
        · subst hi_c; rw [Function.update_self] at hi
          rcases mem_insert.mp hi with h | h; exact hxy_ne_yz h.symm; exact (mem_erase.mp h).1 rfl
        · rw [Function.update_of_ne hi_c] at hi
          exact disjoint_left.mp (hV.2.2.1 i c hi_c) hi hyzM
      · refine ⟨he2, fun ⟨i, hi⟩ => ?_⟩
        dsimp only [M'] at hi; by_cases hi_c : i = c
        · subst hi_c; rw [Function.update_self] at hi
          rcases mem_insert.mp hi with rfl | h; exact hne_xy rfl; exact hnot ⟨i, (mem_erase.mp h).2⟩
        · rw [Function.update_of_ne hi_c] at hi; exact hnot ⟨i, hi⟩
  have hyz_notG : ({y, z} : Block) ∉ (Grem L M).erase {x, y} := fun h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, hyzM⟩)
  refine ⟨hV', hcard_eq, fun v => ?_⟩
  unfold deg; rw [hG']
  by_cases hvx : v = x
  · subst hvx
    have h2 : inc (insert {y, z} ((Grem L M).erase {v, y})) v = (inc (Grem L M) v).erase {v, y} := by
      ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, hv⟩
        · simp [hxy, hxz] at hv
        · exact ⟨h1, h2, hv⟩
      · rintro ⟨h1, h2, hv⟩; exact ⟨Or.inr ⟨h1, h2⟩, hv⟩
    have hmem : ({v, y} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨hxyG, mem_insert_self v {y}⟩
    rw [h2, card_erase_of_mem hmem, if_pos rfl]
  · by_cases hvz : v = z
    · subst hvz
      have h2 : inc (insert {y, v} ((Grem L M).erase {x, y})) v = insert {y, v} (inc (Grem L M) v) := by
        ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, h2⟩, hv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h2, hv⟩
        · rintro (rfl | ⟨h2, hv⟩)
          · exact ⟨Or.inl rfl, mem_insert_of_mem (mem_singleton_self v)⟩
          · exact ⟨Or.inr ⟨fun h => by rw [h] at hv; simp [hxz.symm, hyz.symm] at hv, h2⟩, hv⟩
      have hnot : ({y, v} : Block) ∉ inc (Grem L M) v := fun h =>
        hyz_notG (mem_erase.mpr ⟨hxy_ne_yz.symm, (mem_filter.mp h).1⟩)
      rw [h2, card_insert_of_notMem hnot, if_neg hvx, if_pos rfl]
    · by_cases hvy : v = y
      · subst hvy
        have h2 : inc (insert {v, z} ((Grem L M).erase {x, v})) v = insert {v, z} ((inc (Grem L M) v).erase {x, v}) := by
          ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨h1, h2⟩, hv⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, h2, hv⟩
          · rintro (rfl | ⟨h1, h2, hv⟩)
            · exact ⟨Or.inl rfl, mem_insert_self v {z}⟩
            · exact ⟨Or.inr ⟨h1, h2⟩, hv⟩
        have hmem : ({x, v} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨hxyG, mem_insert_of_mem (mem_singleton_self v)⟩
        have hnot : ({v, z} : Block) ∉ (inc (Grem L M) v).erase {x, v} := fun h =>
          hyz_notG (mem_erase.mpr ⟨(mem_erase.mp h).1, (mem_filter.mp (mem_erase.mp h).2).1⟩)
        rw [h2, card_insert_of_notMem hnot, card_erase_of_mem hmem, if_neg hvx, if_neg hvz]
        have hpos : 0 < (inc (Grem L M) v).card := card_pos.mpr ⟨{x, v}, hmem⟩; omega
      · have h2 : inc (insert {y, z} ((Grem L M).erase {x, y})) v = inc (Grem L M) v := by
          ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, h2⟩, hv⟩
            · simp [hvy, hvz] at hv
            · exact ⟨h2, hv⟩
          · rintro ⟨h2, hv⟩
            exact ⟨Or.inr ⟨fun h => by rw [h] at hv; simp [hvx, hvy] at hv, h2⟩, hv⟩
        rw [h2, if_neg hvx, if_neg hvz]

private lemma no_addable_edge_of_min {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV4 : IsV4 L c3 M) (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M')
    {c : Fin 8} {x y : Fin 12} (hxyG : ({x, y} : Block) ∈ Grem L M)
    (hx4 : deg (Grem L M) x = 4)
    (hxU : x ∈ Uset (L3 L) c3 c) (hyU : y ∈ Uset (L3 L) c3 c)
    (hx0 : deg (M c) x = 0) (hy0 : deg (M c) y = 0) : False := by
  obtain ⟨hV', hdeg'⟩ := add_edge_valid hV4.1 hxyG hxU hyU hx0 hy0
  set M' := Function.update M c (insert {x, y} (M c))
  have hV4' : IsV4 L c3 M' := ⟨hV', fun v => by rw [hdeg' v]; have := hV4.2 v; split_ifs <;> omega⟩
  have hTsub : (univ.filter fun v : Fin 12 => deg (Grem L M') v = 4) ⊆
      (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).erase x := fun v hv => by
    have hv4 : deg (Grem L M') v = 4 := (mem_filter.mp hv).2
    rw [hdeg' v] at hv4
    have hle := hV4.2 v
    refine mem_erase.mpr ⟨fun h => by subst h; simp [hx4] at hv4, mem_filter.mpr ⟨mem_univ v, ?_⟩⟩
    split_ifs at hv4 <;> omega
  have hx_in : x ∈ univ.filter (fun v : Fin 12 => deg (Grem L M) v = 4) := mem_filter.mpr ⟨mem_univ x, hx4⟩
  have hTlt : (univ.filter fun v : Fin 12 => deg (Grem L M') v = 4).card + 1 ≤
      (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).card := by
    have h1 := card_le_card hTsub; rw [card_erase_of_mem hx_in] at h1
    have hpos : 0 < (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).card := card_pos.mpr ⟨x, hx_in⟩
    omega
  have hcard_le : ∑ i : Fin 8, (M' i).card ≤ (∑ i : Fin 8, (M i).card) + 1 := by
    have h1 : ∀ i : Fin 8, (M' i).card ≤ (M i).card + (if i = c then 1 else 0) := fun i => by
      dsimp only [M']; by_cases hi : i = c
      · subst hi; rw [Function.update_self, if_pos rfl]; exact card_insert_le _ _
      · rw [Function.update_of_ne hi, if_neg hi]; omega
    calc ∑ i : Fin 8, (M' i).card
        ≤ ∑ i : Fin 8, ((M i).card + (if i = c then 1 else 0)) := sum_le_sum fun i _ => h1 i
      _ = (∑ i : Fin 8, (M i).card) + 1 := by rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ c)]
  have hle_sc := hmin M' hV4'
  unfold scoreT at hle_sc; omega

private lemma swap_partner_ge_three_of_min {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV4 : IsV4 L c3 M) (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M')
    {c : Fin 8} {x y z : Fin 12} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyG : ({x, y} : Block) ∈ Grem L M) (hyzM : ({y, z} : Block) ∈ M c)
    (hx4 : deg (Grem L M) x = 4)
    (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (M c) x = 0) :
    3 ≤ deg (Grem L M) z := by
  by_contra hlt
  obtain ⟨hV', hcard', hdeg'⟩ := swap_edge_valid hV4.1 hxy hyz hxz hxyG hyzM hxU hx0
  set M' := Function.update M c (insert {x, y} ((M c).erase {y, z}))
  have hV4' : IsV4 L c3 M' := ⟨hV', fun v => by
    rw [hdeg' v]; have := hV4.2 v; split_ifs <;> omega⟩
  have hTsub : (univ.filter fun v : Fin 12 => deg (Grem L M') v = 4) ⊆
      (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).erase x := fun v hv => by
    have hv4 : deg (Grem L M') v = 4 := (mem_filter.mp hv).2
    rw [hdeg' v] at hv4
    refine mem_erase.mpr ⟨fun h => by subst h; simp [hx4] at hv4, mem_filter.mpr ⟨mem_univ v, ?_⟩⟩
    split_ifs at hv4 <;> omega
  have hx_in : x ∈ univ.filter (fun v : Fin 12 => deg (Grem L M) v = 4) := mem_filter.mpr ⟨mem_univ x, hx4⟩
  have hTlt : (univ.filter fun v : Fin 12 => deg (Grem L M') v = 4).card + 1 ≤
      (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).card := by
    have h1 := card_le_card hTsub; rw [card_erase_of_mem hx_in] at h1
    have hpos : 0 < (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).card := card_pos.mpr ⟨x, hx_in⟩
    omega
  have hle_sc := hmin M' hV4'
  unfold scoreT at hle_sc; omega

private lemma forest_tight_H3 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hge1 : ∀ v : Fin 12, 1 ≤ deg (L3 L) v)
    (hn1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card = 1)
    (hn2_le1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card ≤ 1)
    (hH5_le4 : (H5 L).card ≤ 4)
    (h4_imp_n2_0 : (H5 L).card = 4 → (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 0)
    {M : Fin 8 → Space} (hV4 : IsV4 L c3 M)
    (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M') :
    ∀ B : Block, B ⊆ univ.filter (fun v => deg (Grem L M) v = 4) → B.Nonempty →
      ∃ x ∈ B, ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_contra hno; push Not at hno
  have hBdeg : ∀ x ∈ B, 2 ≤ ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => hno x hx
  have hB_H5 : B ⊆ H5 L := fun v hvB => by
    have hv4 : deg (Grem L M) v = 4 := (mem_filter.mp (hBT hvB)).2
    have := deg_Grem_add_sum_M hV4.1 v
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    exact mem_filter.mpr ⟨mem_univ v, by omega⟩
  let Cfree : Fin 12 → Finset (Fin 8) := fun v =>
    univ.filter fun c => v ∈ Uset (L3 L) c3 c ∧ deg (M c) v = 0
  have hCfree_card : ∀ v ∈ B, (Cfree v).card = deg (L3 L) v + 1 := fun v hvB => by
    have hv4 : deg (Grem L M) v = 4 := (mem_filter.mp (hBT hvB)).2
    have hadd := deg_Grem_add_sum_M hV4.1 v
    have h11 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    have hU := card_uncovered_colors_eq hc3 v
    have hM1 : (univ.filter fun c : Fin 8 => deg (M c) v = 1).card = ∑ c : Fin 8, deg (M c) v := by
      rw [card_filter]; refine sum_congr rfl fun c _ => ?_
      have := deg_matching_le_one (hV4.1.2.1 c) v
      by_cases h1 : deg (M c) v = 1 <;> simp [h1]; omega
    have hsub : (univ.filter fun c : Fin 8 => deg (M c) v = 1) ⊆ univ.filter (fun c : Fin 8 => v ∈ Uset (L3 L) c3 c) :=
      fun c hc => by
        obtain ⟨e, heM, hve⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) v).mp (mem_filter.mp hc).2
        exact mem_filter.mpr ⟨mem_univ c, hV4.1.2.2.2 c e heM hve⟩
    have heq : Cfree v = (univ.filter fun c : Fin 8 => v ∈ Uset (L3 L) c3 c) \ (univ.filter fun c : Fin 8 => deg (M c) v = 1) := by
      ext c; simp only [Cfree, mem_filter, mem_sdiff, mem_univ, true_and]
      have := deg_matching_le_one (hV4.1.2.1 c) v
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [heq, card_sdiff_of_subset hsub, hU, hM1]; omega
  have hB_disj : ∀ x ∈ B, ∀ y ∈ B, ({x, y} : Block) ∈ Grem L M → Disjoint (Cfree x) (Cfree y) :=
    fun x hxB y _ hxyG => by
      rw [disjoint_left]; intro c hcx hcy
      have hx' := (mem_filter.mp hcx).2; have hy' := (mem_filter.mp hcy).2
      exact no_addable_edge_of_min hV4 hmin hxyG (mem_filter.mp (hBT hxB)).2 hx'.1 hy'.1 hx'.2 hy'.2
  have hB_nbrs : ∀ x ∈ B, 2 ≤ (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card := fun x hxB => by
    have hsub : ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B) ⊆
        (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).image (fun y => ({x, y} : Block)) := fun e he => by
      have he' := mem_filter.mp he
      obtain ⟨y, hyx, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp he'.1).1).2 he'.2.1
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨he'.2.2 (mem_insert_of_mem (mem_singleton_self y)), hyx, he'.1⟩, rfl⟩
    exact (hBdeg x hxB).trans ((card_le_card hsub).trans card_image_le)
  -- No triangle in B (since 2 + 3 + 4 = 9 > 8)!
  have hno_tri : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c →
      ({a, b} : Block) ∈ Grem L M → ({a, c} : Block) ∈ Grem L M → ({b, c} : Block) ∈ Grem L M → False := by
    intro a ha b hb c hc hab hac hbc h1 h2 h3
    have hd12 := hB_disj a ha b hb h1
    have hd13 := hB_disj a ha c hc h2
    have hd23 := hB_disj b hb c hc h3
    have hsum_le8 : (Cfree a).card + (Cfree b).card + (Cfree c).card ≤ 8 := by
      have hu1 : (Cfree a ∪ Cfree b).card = (Cfree a).card + (Cfree b).card := card_union_of_disjoint hd12
      have hd123 : Disjoint (Cfree a ∪ Cfree b) (Cfree c) := disjoint_union_left.mpr ⟨hd13, hd23⟩
      have hu2 : (Cfree a ∪ Cfree b ∪ Cfree c).card = (Cfree a).card + (Cfree b).card + (Cfree c).card := by
        rw [card_union_of_disjoint hd123, hu1]
      rw [← hu2]; exact (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
    have hda := hge1 a; have hdb := hge1 b; have hdc := hge1 c
    have h1a : deg (L3 L) a = 1 → deg (L3 L) b ≠ 1 ∧ deg (L3 L) c ≠ 1 := fun h => by
      obtain ⟨v1, hv1⟩ := card_eq_one.mp hn1
      have ha1 : a = v1 := mem_singleton.mp (hv1 ▸ mem_filter.mpr ⟨mem_univ a, h⟩)
      exact ⟨fun hb1 => hab (ha1.trans (mem_singleton.mp (hv1 ▸ mem_filter.mpr ⟨mem_univ b, hb1⟩)).symm),
             fun hc1 => hac (ha1.trans (mem_singleton.mp (hv1 ▸ mem_filter.mpr ⟨mem_univ c, hc1⟩)).symm)⟩
    have h1b : deg (L3 L) b = 1 → deg (L3 L) c ≠ 1 := fun h hc1 => by
      obtain ⟨v1, hv1⟩ := card_eq_one.mp hn1
      exact hbc ((mem_singleton.mp (hv1 ▸ mem_filter.mpr ⟨mem_univ b, h⟩)).trans
        (mem_singleton.mp (hv1 ▸ mem_filter.mpr ⟨mem_univ c, hc1⟩)).symm)
    have h2ab : deg (L3 L) a = 2 → deg (L3 L) b = 2 → False := fun h1' h2' => by
      have hsub : ({a, b} : Block) ⊆ univ.filter (fun v => deg (L3 L) v = 2) := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub; rw [card_pair hab] at this; omega
    have h2ac : deg (L3 L) a = 2 → deg (L3 L) c = 2 → False := fun h1' h2' => by
      have hsub : ({a, c} : Block) ⊆ univ.filter (fun v => deg (L3 L) v = 2) := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub; rw [card_pair hac] at this; omega
    have h2bc : deg (L3 L) b = 2 → deg (L3 L) c = 2 → False := fun h1' h2' => by
      have hsub : ({b, c} : Block) ⊆ univ.filter (fun v => deg (L3 L) v = 2) := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have := card_le_card hsub; rw [card_pair hbc] at this; omega
    have hca := hCfree_card a ha; have hcb := hCfree_card b hb; have hcc := hCfree_card c hc
    by_cases ha1 : deg (L3 L) a = 1
    · have ⟨hb1, hc1⟩ := h1a ha1
      by_cases hb2 : deg (L3 L) b = 2
      · have hc2 : deg (L3 L) c ≠ 2 := fun h => h2bc hb2 h; omega
      · omega
    · by_cases ha2 : deg (L3 L) a = 2
      · have hb2 : deg (L3 L) b ≠ 2 := fun h => h2ab ha2 h
        have hc2 : deg (L3 L) c ≠ 2 := fun h => h2ac ha2 h
        by_cases hb1 : deg (L3 L) b = 1
        · have hc1 := h1b hb1; omega
        · omega
      · by_cases hb1 : deg (L3 L) b = 1
        · have hc1 := h1b hb1; omega
        · by_cases hb2 : deg (L3 L) b = 2
          · have hc2 : deg (L3 L) c ≠ 2 := fun h => h2bc hb2 h; omega
          · omega
  -- Therefore |B| ≥ 4, so |B| = 4 = |H5 L| and B = H5 L with profile (1, 0, 3)!
  have hBge3 : 3 ≤ B.card := by
    obtain ⟨x, hxB⟩ := hBne
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by have := hB_nbrs x hxB; omega : 1 < (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card)
    have hsub : ({x, y, z} : Block) ⊆ B := fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact hxB; exact (mem_filter.mp hy).1; exact (mem_filter.mp hz).1
    have h3 : ({x, y, z} : Block).card = 3 := by
      rw [card_insert_of_notMem (by simp [(mem_filter.mp hy).2.1.symm, (mem_filter.mp hz).2.1.symm]), card_pair hyz]
    exact h3 ▸ card_le_card hsub
  have hBge4 : 4 ≤ B.card := by
    by_contra hlt
    have hB3 : B.card = 3 := by omega
    obtain ⟨x, hxB⟩ := hBne
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (by have := hB_nbrs x hxB; omega : 1 < (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card)
    have hy' := mem_filter.mp hy; have hz' := mem_filter.mp hz
    have hBeq : B = {x, y, z} := (eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact hxB; exact hy'.1; exact hz'.1)
      (by rw [card_insert_of_notMem (by simp [hy'.2.1.symm, hz'.2.1.symm]), card_pair hyz, hB3])).symm
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by have := hB_nbrs y hy'.1; omega : 1 < (B.filter fun w => w ≠ y ∧ ({y, w} : Block) ∈ Grem L M).card)
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have hz_nbr : ({y, z} : Block) ∈ Grem L M := by
      have h1 := hu'.1; have h2 := hv'.1
      rw [hBeq, mem_insert, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · rcases h2 with rfl | rfl | rfl
        · exact (huv rfl).elim
        · exact (hv'.2.1 rfl).elim
        · exact hv'.2.2
      · exact (hu'.2.1 rfl).elim
      · exact hu'.2.2
    exact hno_tri x hxB y hy'.1 z hz'.1 hy'.2.1.symm hz'.2.1.symm hyz hy'.2.2 hz'.2.2 hz_nbr
  have hB4 : B.card = 4 := by have := card_le_card hB_H5; omega
  have hH5_4 : (H5 L).card = 4 := by have := card_le_card hB_H5; omega
  have hBeq_H5 : B = H5 L := eq_of_subset_of_card_le hB_H5 (by omega)
  have hn2_0 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 0 := h4_imp_n2_0 hH5_4
  -- Extract v1 ∈ B and its two neighbors c2, c3 ∈ B, and the 4th vertex c1 ∈ B!
  obtain ⟨v1, hv1f⟩ := card_eq_one.mp hn1
  have hv1m : v1 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 1) := hv1f.symm ▸ mem_singleton_self v1
  have hv1_d1 : deg (L3 L) v1 = 1 := (mem_filter.mp hv1m).2
  have hv1B : v1 ∈ B := hBeq_H5.symm ▸ mem_filter.mpr ⟨mem_univ v1, by omega⟩
  obtain ⟨c2, hc2f, c3v, hc3f, hc23⟩ := one_lt_card.mp
    (by have := hB_nbrs v1 hv1B; omega : 1 < (B.filter fun y => y ≠ v1 ∧ ({v1, y} : Block) ∈ Grem L M).card)
  have hc2' := mem_filter.mp hc2f; have hc3' := mem_filter.mp hc3f
  have hBrem : (B \ {v1, c2, c3v}).card = 1 := by
    have hsub : ({v1, c2, c3v} : Block) ⊆ B := fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact hv1B; exact hc2'.1; exact hc3'.1
    rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hc2'.2.1.symm, hc3'.2.1.symm]), card_pair hc23, hB4]
  obtain ⟨c1, hc1f⟩ := card_eq_one.mp hBrem
  have hc1_mem : c1 ∈ B \ {v1, c2, c3v} := hc1f.symm ▸ mem_singleton_self c1
  have hc1B : c1 ∈ B := (mem_sdiff.mp hc1_mem).1
  have hc1_ne : c1 ≠ v1 ∧ c1 ≠ c2 ∧ c1 ≠ c3v := by simpa [mem_insert, mem_singleton, not_or] using (mem_sdiff.mp hc1_mem).2
  have hB_eq : B = {v1, c1, c2, c3v} := by
    apply (eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl; exact hv1B; exact hc1B; exact hc2'.1; exact hc3'.1) _).symm
    rw [card_insert_of_notMem (by simp [hc1_ne.1.symm, hc2'.2.1.symm, hc3'.2.1.symm]),
      card_insert_of_notMem (by simp [hc1_ne.2.1, hc1_ne.2.2]), card_pair hc23, hB4]
  have hd3_of_ne : ∀ w ∈ B, w ≠ v1 → deg (L3 L) w = 3 := fun w hwB hne => by
    have h1 := hge1 w; have hle := (mem_filter.mp (hB_H5 hwB)).2
    have hne1 : deg (L3 L) w ≠ 1 := fun h => hne (mem_singleton.mp (hv1f ▸ mem_filter.mpr ⟨mem_univ w, h⟩))
    have hne2 : deg (L3 L) w ≠ 2 := fun h => by
      have hpos : 0 < (univ.filter fun u : Fin 12 => deg (L3 L) u = 2).card :=
        card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, h⟩⟩
      omega
    omega
  have hc1_d3 : deg (L3 L) c1 = 3 := hd3_of_ne c1 hc1B hc1_ne.1
  have hc2_d3 : deg (L3 L) c2 = 3 := hd3_of_ne c2 hc2'.1 hc2'.2.1
  have hc3_d3 : deg (L3 L) c3v = 3 := hd3_of_ne c3v hc3'.1 hc3'.2.1
  -- Since B is triangle-free, {c2, c3v} ∉ G', so c2 and c3v must both be adj to c1!
  have hc23_notG : ({c2, c3v} : Block) ∉ Grem L M := fun hG =>
    hno_tri v1 hv1B c2 hc2'.1 c3v hc3'.1 hc2'.2.1.symm hc3'.2.1.symm hc23 hc2'.2.2 hc3'.2.2 hG
  have hc12_G : ({c1, c2} : Block) ∈ Grem L M := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp
      (by have := hB_nbrs c2 hc2'.1; omega : 1 < (B.filter fun w => w ≠ c2 ∧ ({c2, w} : Block) ∈ Grem L M).card)
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have h1 := hu'.1; have h2 := hv'.1
    rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact (huv rfl).elim
      · rw [pair_comm]; exact hv'.2.2
      · exact (hv'.2.1 rfl).elim
      · exact (hc23_notG hv'.2.2).elim
    · rw [pair_comm]; exact hu'.2.2
    · exact (hu'.2.1 rfl).elim
    · exact (hc23_notG hu'.2.2).elim
  have hc13_G : ({c1, c3v} : Block) ∈ Grem L M := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp
      (by have := hB_nbrs c3v hc3'.1; omega : 1 < (B.filter fun w => w ≠ c3v ∧ ({c3v, w} : Block) ∈ Grem L M).card)
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have h1 := hu'.1; have h2 := hv'.1
    rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact (huv rfl).elim
      · rw [pair_comm]; exact hv'.2.2
      · exact (hc23_notG (by rw [pair_comm]; exact hv'.2.2)).elim
      · exact (hv'.2.1 rfl).elim
    · rw [pair_comm]; exact hu'.2.2
    · exact (hc23_notG (by rw [pair_comm]; exact hu'.2.2)).elim
    · exact (hu'.2.1 rfl).elim
  -- Therefore Cfree c2 = Cfree c3v = Bcol (size 4), and Cfree v1 is disjoint from Bcol!
  set Bcol := Cfree c2
  have hBcol4 : Bcol.card = 4 := by rw [hCfree_card c2 hc2'.1, hc2_d3]
  have hCfc1_4 : (Cfree c1).card = 4 := by rw [hCfree_card c1 hc1B, hc1_d3]
  have hCfc3_4 : (Cfree c3v).card = 4 := by rw [hCfree_card c3v hc3'.1, hc3_d3]
  have hCfc2_eq_c3 : Cfree c3v = Bcol := by
    have hd12 := hB_disj c1 hc1B c2 hc2'.1 hc12_G
    have hd13 := hB_disj c1 hc1B c3v hc3'.1 hc13_G
    have hcomp : Bcol = univ \ Cfree c1 := by
      apply eq_of_subset_of_card_le (fun c hc => mem_sdiff.mpr ⟨mem_univ c, disjoint_right.mp hd12 hc⟩)
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hCfc1_4, hBcol4]
    rw [hcomp]
    exact eq_of_subset_of_card_le (fun c hc => mem_sdiff.mpr ⟨mem_univ c, disjoint_right.mp hd13 hc⟩)
      (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hCfc1_4, hCfc3_4])
  have hv1_disj_Bcol : Disjoint (Cfree v1) Bcol := hB_disj v1 hv1B c2 hc2'.1 hc2'.2.2
  -- v1 is covered in ≤ 1 color of Bcol and free in 0 colors of Bcol ⇒ matched in ≥ 3 colors of Bcol!
  set Mv1_B := Bcol.filter fun c => deg (M c) v1 = 1
  have hMv1_ge3 : 3 ≤ Mv1_B.card := by
    have hsub : Bcol ⊆ Mv1_B ∪ (univ.filter fun c : Fin 8 => v1 ∈ Cset (L3 L) c3 c) := fun c hcB => by
      by_cases hC : v1 ∈ Cset (L3 L) c3 c
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hC⟩)
      · apply mem_union_left
        have hv1U : v1 ∈ Uset (L3 L) c3 c := mem_sdiff.mpr ⟨mem_univ v1, hC⟩
        have hnot0 : deg (M c) v1 ≠ 0 := fun h0 =>
          disjoint_right.mp hv1_disj_Bcol hcB (mem_filter.mpr ⟨mem_univ c, hv1U, h0⟩)
        have hle1 := deg_matching_le_one (hV4.1.2.1 c) v1
        exact mem_filter.mpr ⟨hcB, by omega⟩
    have hcov1 : (univ.filter fun c : Fin 8 => v1 ∈ Cset (L3 L) c3 c).card = 1 := by
      rw [card_covered_colors_eq_deg hc3 v1, hv1_d1]
    have := (card_le_card hsub).trans (card_union_le _ _); omega
  -- Every c ∈ Mv1_B matches v1 to some z; by Move 2 at c2, deg_{G'}(z) ≥ 3 and h(z) ≥ 1 ⇒ z ∈ B,
  -- and z ≠ v1, c2, c3v ⇒ z = c1!
  have hall_c1 : ∀ c ∈ Mv1_B, ({v1, c1} : Block) ∈ M c := by
    intro c hc
    have hc' := mem_filter.mp hc
    obtain ⟨e, heM, hv1e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) v1).mp hc'.2
    obtain ⟨z, hzv1, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 hv1e
    have hzc2 : z ≠ c2 := fun h => by
      subst h
      have h0 := (mem_filter.mp hc'.1).2.2
      exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp h0 {v1, z} heM (mem_insert_of_mem (mem_singleton_self z))
    have hzc3 : z ≠ c3v := fun h => by
      subst h
      have h0 := (mem_filter.mp (hCfc2_eq_c3.symm ▸ hc'.1)).2.2
      exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp h0 {v1, z} heM (mem_insert_of_mem (mem_singleton_self z))
    have hz_ge3 : 3 ≤ deg (Grem L M) z :=
      swap_partner_ge_three_of_min hV4 hmin hc2'.2.1 hzv1.symm hzc2.symm
        (by rw [pair_comm]; exact hc2'.2.2) heM (mem_filter.mp (hBT hc2'.1)).2
        (mem_filter.mp hc'.1).2.1 (mem_filter.mp hc'.1).2.2
    have hzh1 : 1 ≤ ∑ i : Fin 8, deg (M i) z := by
      have h1 : deg (M c) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c) z).mpr ⟨{v1, z}, heM, mem_insert_of_mem (mem_singleton_self z)⟩
      have := single_le_sum (f := fun i : Fin 8 => deg (M i) z) (fun _ _ => Nat.zero_le _) (mem_univ c); omega
    have hzB : z ∈ B := by
      rw [hBeq_H5]; refine mem_filter.mpr ⟨mem_univ z, ?_⟩
      have := deg_Grem_add_sum_M hV4.1 z
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z; omega
    rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hzB
    rcases hzB with rfl | rfl | rfl | rfl
    · exact (hzv1 rfl).elim
    · exact heM
    · exact (hzc2 rfl).elim
    · exact (hzc3 rfl).elim
  obtain ⟨cA, hcA, cB, hcB, hcAB⟩ := one_lt_card.mp (by omega : 1 < Mv1_B.card)
  exact disjoint_left.mp (hV4.1.2.2.1 cA cB hcAB) (hall_c1 cA hcA) (hall_c1 cB hcB)

/- ## Section 5: Main Theorem for `H3` -/

theorem solve_H3 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hge1 : ∀ v : Fin 12, 1 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card)
    (hn1 : (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 1).card = 1)
    (hn2_le1 : (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card ≤ 1)
    (hH5_ge3 : 3 ≤ (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card)
    (hH5_le4 : (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 4) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hdeg_eq : ∀ v : Fin 12, deg (L3 L) v = (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := fun v => by
    unfold deg inc L3; congr 1; ext b; simp only [mem_filter]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hge1' : ∀ v : Fin 12, 1 ≤ deg (L3 L) v := fun v => by rw [hdeg_eq]; exact hge1 v
  have hn1' : (univ.filter fun v : Fin 12 => deg (L3 L) v = 1).card = 1 := by
    convert hn1 using 2; ext v; simp [hdeg_eq]
  have hn2_le1' : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card ≤ 1 := by
    convert hn2_le1 using 2; ext v; simp [hdeg_eq]
  have hH5_ge3' : 3 ≤ (H5 L).card := by
    convert hH5_ge3 using 2; unfold H5; ext v; simp [hdeg_eq]
  have hH5_le4' : (H5 L).card ≤ 4 := by
    convert hH5_le4 using 2; unfold H5; ext v; simp [hdeg_eq]
  -- Eliminate (1, 1, 2) via E19H4H4Pair8.sum_deg2_subset_le:
  -- if |H5| = 4 and n2 = 1, then sum_{v ∈ H5} d2(v) = 9 + 7 + 5 + 5 = 26 > 18 + C(4,2) = 24!
  have h4_imp_n2_0 : (H5 L).card = 4 → (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 0 := by
    intro h4; by_contra hne0
    have hn2_1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1 := by omega
    obtain ⟨v1, hv1f⟩ := card_eq_one.mp hn1'
    obtain ⟨v2, hv2f⟩ := card_eq_one.mp hn2_1
    have hv1m : v1 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 1) := hv1f.symm ▸ mem_singleton_self v1
    have hv2m : v2 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := hv2f.symm ▸ mem_singleton_self v2
    have hv1_d1 : deg (L3 L) v1 = 1 := (mem_filter.mp hv1m).2
    have hv2_d2 : deg (L3 L) v2 = 2 := (mem_filter.mp hv2m).2
    have hv12 : v1 ≠ v2 := fun h => by rw [h] at hv1_d1; omega
    have hv1_H5 : v1 ∈ H5 L := mem_filter.mpr ⟨mem_univ v1, by omega⟩
    have hv2_H5 : v2 ∈ H5 L := mem_filter.mpr ⟨mem_univ v2, by omega⟩
    have hrem2 : (((H5 L).erase v1).erase v2).card = 2 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hv12.symm, hv2_H5⟩), card_erase_of_mem hv1_H5, h4]
    have hsum_d2 : ∑ v ∈ H5 L, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 26 := by
      have heq2 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg (E2 L) v := fun v => by
        unfold deg inc E2; congr 1; ext e; simp only [mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [sum_congr rfl fun v _ => heq2 v]
      have hsplit1 : H5 L = insert v1 ((H5 L).erase v1) := (insert_erase hv1_H5).symm
      have hsplit2 : (H5 L).erase v1 = insert v2 (((H5 L).erase v1).erase v2) :=
        (insert_erase (mem_erase.mpr ⟨hv12.symm, hv2_H5⟩)).symm
      rw [hsplit1, sum_insert (notMem_erase v1 _), hsplit2, sum_insert (notMem_erase v2 _)]
      have h1 : deg (E2 L) v1 = 9 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v1; omega
      have h2 : deg (E2 L) v2 = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v2; omega
      have h3 : ∑ v ∈ ((H5 L).erase v1).erase v2, deg (E2 L) v = 10 := by
        have hpt : ∀ v ∈ ((H5 L).erase v1).erase v2, deg (E2 L) v = 5 := fun v hv => by
          have hv2' := (mem_erase.mp hv).1
          have hv1' := (mem_erase.mp (mem_erase.mp hv).2).1
          have hvH := (mem_erase.mp (mem_erase.mp hv).2).2
          have h1v := hge1' v; have hlev := (mem_filter.mp hvH).2
          have hne1 : deg (L3 L) v ≠ 1 := fun h => hv1' (mem_singleton.mp (hv1f ▸ mem_filter.mpr ⟨mem_univ v, h⟩))
          have hne2 : deg (L3 L) v ≠ 2 := fun h => hv2' (mem_singleton.mp (hv2f ▸ mem_filter.mpr ⟨mem_univ v, h⟩))
          have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hrem2]
      omega
    have hbound := E19H4H4Pair8.sum_deg2_subset_le L hsize hle3 hL34 hL3_16 (H5 L)
    rw [h4, hsum_d2] at hbound; omega
  -- Exact 8-pair-coloring from E19H4H4Pair8:
  obtain ⟨c3, hc3, hpair⟩ := E19H4H4Pair8.pair_color_8_of_card_16 (L3 L)
    (fun A hA => card_eq_three_of_mem_L3 hle3 hA)
    (fun A hA B hB hne => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne) hL3_16
  -- Stage 1: Construct M₀ with ∀ v, deg_{G'}(v) ≤ 4!
  have hexM0 : ∃ M₀ : Fin 8 → Space, IsV4 L c3 M₀ := by
    by_cases hn2_0 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 0
    · exact exists_deg_le_four_n2_zero hsize hlin hcov hle3 hc3 hpair hge1' hn1' hn2_0 hH5_le4'
    · have hn2_1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1 := by omega
      have hH5_3 : (H5 L).card = 3 := by
        by_contra hne3; exact hn2_0 (h4_imp_n2_0 (by omega))
      exact exists_deg_le_four_n2_one hsize hlin hcov hle3 hc3 hpair hge1' hn1' hn2_1 hH5_3
  -- Stage 2: Minimize scoreT over IsV4 to get T-acyclicity!
  obtain ⟨M₀, hM0⟩ := hexM0
  obtain ⟨M, hV4, hmin⟩ := exists_min_V4 M₀ hM0
  have hfor := forest_tight_H3 hsize hlin hcov hle3 hc3 hge1' hn1' hn2_le1' hH5_le4' h4_imp_n2_0 hV4 hmin
  have hdegG_eq : ∀ v : Fin 12,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion M).card = deg (Grem L M) v := fun v => by
    unfold deg inc Grem E2; congr 1; ext e; simp only [mem_sdiff, mem_filter]
    exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩, fun ⟨⟨⟨h1, h2⟩, h4⟩, h3⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
  refine E19H4H4Pair8.color_of_match_absorb_fournier_12 L hsize 8 (by omega) c3 hc3 M hV4.1.1 hV4.1.2.1 hV4.1.2.2.1 ?_ hV4.2 hfor
  intro i e he A hcA
  rw [disjoint_left]; intro w hwe hwA
  exact (mem_sdiff.mp (hV4.1.2.2.2 i e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hwA⟩)

end E19H14H3

end

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro L hsize hlin hcov hle3 hL34 hL3_16 hge1 hn1 hn2_le1 hH5_ge3 hH5_le4 _hMpack
  exact E19H14H3.solve_H3 L hsize hlin hcov hle3 hL34 hL3_16 hge1 hn1 hn2_le1 hH5_ge3 hH5_le4
