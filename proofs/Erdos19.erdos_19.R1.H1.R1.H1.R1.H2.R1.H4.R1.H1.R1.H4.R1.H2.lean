import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1

/-!
# Analytic Proof of `Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2`

Closes the moderate-degree core (`∀ v, 2 ≤ deg_{L₃}(v)`, `1 ≤ n₂ ≤ 2`, `3 ≤ |H₅| ≤ 5`, profiles
`(0,1,2), (0,1,3), (0,1,4), (0,2,1), (0,2,2)`) using:
1. Exact `8`-pair-coloring `c₃ : L₃ → Fin 8` (`E19H4H4Pair8.pair_color_8_of_card_16`),
2. Stage 1: Pure constructive defect-Hall star absorption producing a valid matching `M₀`
   with `∀ v : Fin 12, deg_{G'}(v) ≤ 4` (for both `n₂ = 1` and `n₂ = 2`),
3. Stage 2: Minimizing `1000 * |T(M)| + |M|` over valid matchings with `∀ v, deg_{G'}(v) ≤ 4`
   to prove `T = {v : deg_{G'}(v) = 4}` is acyclic:
   - Triangle-free (`3 + 3 + 4 = 10 > 8`), eliminating `|B| = 3` (hence `(0,1,2)` and `(0,2,1)`),
   - `|H₅| = 4` (`(0,1,3)` and `(0,2,2)`): 4-cycle `B = H₅` forces `v₂` to match the opposite
     vertex in `≥ 2` colors of `Bcol`, contradicting disjoint matchings,
   - `|H₅| = 5` (only `(0,1,4)`, with `n₂ = 1, n₃ = 4, n₄ = 1, n₅ = 6`): maximal 2-core `B` is
     `K_{2,3}` or `C₄`, closed via `all4 ≤ 2`, Move 1/2, and the Pair-8 subset bound,
4. `E19H4H4Pair8.color_of_match_absorb_fournier_12`.
-/

section

open Finset
open scoped Classical

namespace E19H14H2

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

/- ## Section 2: Pair-Counting Lower Bounds, `all4 ≤ 2`, & Defect-Hall Star Extension -/

private lemma sum_pairs_L3_add_E2_on_Z_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (Z : Block) (F : Space)
    (hFE2 : F ⊆ E2 L) (hFZ : ∀ e ∈ F, e ⊆ Z) :
    (∑ b ∈ L3 L, (b ∩ Z).card * ((b ∩ Z).card - 1)) + 2 * F.card ≤ Z.card * (Z.card - 1) := by
  let P := Z.offDiag
  have hPcard : P.card = Z.card * (Z.card - 1) := by
    dsimp only [P]; rw [offDiag_card]; cases hZ : Z.card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  have hdisj_L3 : Set.PairwiseDisjoint (L3 L : Set Block) (fun b => (b ∩ Z).offDiag) := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]; intro p hp1 hp2
    have h1 := mem_offDiag.mp hp1; have h2 := mem_offDiag.mp hp2
    exact hne (pair_eq_block_of_lin hlin h1.2.2 (mem_filter.mp (mem_coe.mp ha)).1
      (mem_filter.mp (mem_coe.mp hb)).1 (mem_inter.mp h1.1).1 (mem_inter.mp h1.2.1).1
      (mem_inter.mp h2.1).1 (mem_inter.mp h2.2.1).1)
  have hdisj_F : Set.PairwiseDisjoint (F : Set Block) (fun e => e.offDiag) := by
    intro a ha b hb hne
    rw [Function.onFun, disjoint_left]; intro p hp1 hp2
    have h1 := mem_offDiag.mp hp1; have h2 := mem_offDiag.mp hp2
    exact hne (pair_eq_block_of_lin hlin h1.2.2 (mem_filter.mp (hFE2 (mem_coe.mp ha))).1
      (mem_filter.mp (hFE2 (mem_coe.mp hb))).1 h1.1 h1.2.1 h2.1 h2.2.1)
  have hdisj_both : Disjoint ((L3 L).biUnion fun b => (b ∩ Z).offDiag) (F.biUnion fun e => e.offDiag) := by
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨b, hbL3, hpb⟩ := mem_biUnion.mp hp1
    obtain ⟨e, heF, hpe⟩ := mem_biUnion.mp hp2
    have h1 := mem_offDiag.mp hpb; have h2 := mem_offDiag.mp hpe
    have heq := pair_eq_block_of_lin hlin h1.2.2 (mem_filter.mp hbL3).1 (mem_filter.mp (hFE2 heF)).1
      (mem_inter.mp h1.1).1 (mem_inter.mp h1.2.1).1 h2.1 h2.2.1
    have hb3 := (mem_filter.mp hbL3).2; have he2 := (mem_filter.mp (hFE2 heF)).2
    rw [heq] at hb3; omega
  have hsub : ((L3 L).biUnion fun b => (b ∩ Z).offDiag) ∪ (F.biUnion fun e => e.offDiag) ⊆ P := by
    intro p hp; rcases mem_union.mp hp with hp1 | hp2
    · obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp1; have h := mem_offDiag.mp hpb
      exact mem_offDiag.mpr ⟨(mem_inter.mp h.1).2, (mem_inter.mp h.2.1).2, h.2.2⟩
    · obtain ⟨e, heF, hpe⟩ := mem_biUnion.mp hp2; have h := mem_offDiag.mp hpe
      exact mem_offDiag.mpr ⟨hFZ e heF h.1, hFZ e heF h.2.1, h.2.2⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisj_both, card_biUnion hdisj_L3, card_biUnion hdisj_F, hPcard] at hle
  have hpt1 : ∀ b ∈ L3 L, ((b ∩ Z).offDiag).card = (b ∩ Z).card * ((b ∩ Z).card - 1) := fun b _ => by
    rw [offDiag_card]; cases (b ∩ Z).card with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  have hpt2 : ∀ e ∈ F, (e.offDiag).card = 2 := fun e he => by
    rw [offDiag_card, (mem_filter.mp (hFE2 he)).2]
  rw [sum_congr rfl hpt1, sum_congr rfl hpt2, sum_const, smul_eq_mul, mul_comm] at hle
  exact hle

private lemma sum_pairs_L3_on_Z_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (Z : Block) :
    ∑ b ∈ L3 L, (b ∩ Z).card * ((b ∩ Z).card - 1) ≤ Z.card * (Z.card - 1) := by
  have := sum_pairs_L3_add_E2_on_Z_le hlin Z ∅ (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
  simpa using this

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

private lemma sum_colors_pairs_add_E2_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {c3 : ↑(L3 L) → Fin 8} (J : Finset (Fin 8)) (Z : Block) (F : Space)
    (hFE2 : F ⊆ E2 L) (hFZ : ∀ e ∈ F, e ⊆ Z) :
    (∑ c ∈ J, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)) +
      2 * F.card ≤ Z.card * (Z.card - 1) := by
  have h1 : ∑ c ∈ J, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
      ≤ ∑ b ∈ L3 L, (b ∩ Z).card * ((b ∩ Z).card - 1) := by
    calc ∑ c ∈ J, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
        ≤ ∑ c : Fin 8, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1) :=
            sum_le_sum_of_subset (subset_univ J)
      _ = ∑ A ∈ (L3 L).attach, (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1) :=
            sum_fiberwise_of_maps_to (g := c3) (fun _ _ => mem_univ _) _
      _ = ∑ b ∈ L3 L, (b ∩ Z).card * ((b ∩ Z).card - 1) :=
            sum_attach (L3 L) (fun b => (b ∩ Z).card * ((b ∩ Z).card - 1))
  have h2 := sum_pairs_L3_add_E2_on_Z_le hlin Z F hFE2 hFZ
  omega

private lemma sum_colors_pairs_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {c3 : ↑(L3 L) → Fin 8} (J : Finset (Fin 8)) (Z : Block) :
    ∑ c ∈ J, ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
      ≤ Z.card * (Z.card - 1) := by
  have := sum_colors_pairs_add_E2_le hlin (c3 := c3) J Z ∅ (empty_subset _) (fun _ h => (notMem_empty _ h).elim)
  simpa using this

private lemma card_all4_le_two {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (C : Finset (Fin 8)) (hC4 : C.card = 4) :
    (univ.filter fun w : Fin 12 => ∀ c ∈ C, w ∈ Cset (L3 L) c3 c).card ≤ 2 := by
  by_contra hgt
  obtain ⟨Z, hZsub, hZ3⟩ := exists_subset_card_eq (show 3 ≤ (univ.filter fun w : Fin 12 => ∀ c ∈ C, w ∈ Cset (L3 L) c3 c).card by omega)
  let ps : Fin 8 → ℕ := fun c =>
    ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Z).card * ((A.1 ∩ Z).card - 1)
  have hps_le : ∑ c ∈ C, ps c ≤ 6 := by
    have := sum_colors_pairs_le hlin (c3 := c3) C Z; rw [hZ3] at this; exact this
  have h2_each : ∀ c ∈ C, 2 ≤ ps c := fun c hc => by
    have hlb := (color_pairs_linear_lb hle3 hc3 hpair c Z).2.2
    have hZinter : Z ∩ Cset (L3 L) c3 c = Z := inter_eq_left.mpr fun w hw => (mem_filter.mp (hZsub hw)).2 c hc
    rw [hZinter, hZ3] at hlb; dsimp only [ps]; omega
  have hge8 : 8 ≤ ∑ c ∈ C, ps c := by
    calc 8 = ∑ _c ∈ C, 2 := by rw [sum_const, smul_eq_mul, hC4]
      _ ≤ ∑ c ∈ C, ps c := sum_le_sum h2_each
  omega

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

/-- Match 1 edge at an unmatched `d₃ = 3` vertex `u` (`|C_u| = 5, |N_u| = 5`) when `∑ |M c| ≤ 3`. -/
private lemma extend_one_edge_le3 {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV : IsValid L c3 M)
    (hcardM : ∑ c : Fin 8, (M c).card ≤ 3)
    (u : Fin 12) (C_u : Finset (Fin 8)) (N_u : Block)
    (hCu5 : C_u.card = 5) (hNu5 : N_u.card = 5)
    (hCu : ∀ c ∈ C_u, u ∈ Uset (L3 L) c3 c ∧ deg (M c) u = 0)
    (hNu : ∀ w ∈ N_u, w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c) :
    ∃ M' : Fin 8 → Space, IsValid L c3 M' ∧
      (∀ c, M c ⊆ M' c) ∧
      (∀ v, deg (Grem L M') v ≤ deg (Grem L M) v) ∧
      deg (Grem L M') u + 1 = deg (Grem L M) u ∧
      (∑ c : Fin 8, (M' c).card = (∑ c : Fin 8, (M c).card) + 1) ∧
      (∀ c e, e ∈ M' c → e ∈ M c ∨ ∃ w ∈ N_u, e = {u, w}) := by
  have hex : ∃ c ∈ C_u, ∃ w ∈ N_u, w ∈ Uset (L3 L) c3 c ∧ deg (M c) w = 0 := by
    by_contra hno; push Not at hno
    let ps : Fin 8 → ℕ := fun c =>
      ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ N_u).card * ((A.1 ∩ N_u).card - 1)
    have hps_le20 : ∑ c ∈ C_u, ps c ≤ 20 := by
      have := sum_colors_pairs_le hlin (c3 := c3) C_u N_u; rw [hNu5] at this; exact this
    set E := C_u.filter fun c => (M c).card = 0
    set F := C_u.filter fun c => (M c).card ≠ 0
    have hEF_card : E.card + F.card = 5 := by
      have := card_filter_add_card_filter_not (s := C_u) (p := fun c => (M c).card = 0)
      rw [hCu5] at this; exact this
    have hF_le3 : F.card ≤ 3 := by
      calc F.card = ∑ _c ∈ F, 1 := by simp
        _ ≤ ∑ c ∈ F, (M c).card := sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
        _ ≤ ∑ c : Fin 8, (M c).card := sum_le_sum_of_subset (subset_univ F)
        _ ≤ 3 := hcardM
    have hE_ge2 : 2 ≤ E.card := by omega
    have hE_lb : ∀ c ∈ E, 8 ≤ ps c := fun c hc => by
      have hcC : c ∈ C_u := (mem_filter.mp hc).1
      have hc0 : (M c).card = 0 := (mem_filter.mp hc).2
      have hsub : N_u ⊆ Cset (L3 L) c3 c := fun w hw => by
        by_contra hnot
        have hwU : w ∈ Uset (L3 L) c3 c := mem_sdiff.mpr ⟨mem_univ w, hnot⟩
        have hne0 := hno c hcC w hw hwU
        have hMc_empty : M c = ∅ := card_eq_zero.mp hc0
        have h0 : deg (M c) w = 0 := by unfold deg inc; rw [hMc_empty]; simp
        exact hne0 h0
      have hlb := (color_pairs_linear_lb hle3 hc3 hpair c N_u).2.1
      rw [inter_eq_left.mpr hsub, hNu5] at hlb; dsimp only [ps]; omega
    have hF_lb : ∀ c ∈ F, 6 ≤ ps c + 4 * (M c).card := fun c hc => by
      have hcC : c ∈ C_u := (mem_filter.mp hc).1
      have hsub : N_u ⊆ (N_u ∩ Cset (L3 L) c3 c) ∪ (M c).biUnion id := fun w hw => by
        by_cases hC : w ∈ Cset (L3 L) c3 c
        · exact mem_union_left _ (mem_inter.mpr ⟨hw, hC⟩)
        · apply mem_union_right
          have hne0 := hno c hcC w hw (mem_sdiff.mpr ⟨mem_univ w, hC⟩)
          have hle1 := deg_matching_le_one (hV.2.1 c) w
          obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 c) w).mp (by omega)
          exact mem_biUnion.mpr ⟨e, heM, hwe⟩
      have hbi_le : ((M c).biUnion id).card ≤ 2 * (M c).card := by
        calc ((M c).biUnion id).card ≤ ∑ e ∈ M c, e.card := card_biUnion_le
          _ = ∑ _e ∈ M c, 2 := sum_congr rfl fun e he => (mem_filter.mp (hV.1 c he)).2
          _ = 2 * (M c).card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h5le : 5 ≤ (N_u ∩ Cset (L3 L) c3 c).card + 2 * (M c).card := by
        have := (card_le_card hsub).trans (card_union_le _ _); rw [hNu5] at this; omega
      have hlb := (color_pairs_linear_lb hle3 hc3 hpair c N_u).2.2
      dsimp only [ps]; omega
    have hsumE : 8 * E.card ≤ ∑ c ∈ E, ps c := by
      calc 8 * E.card = ∑ _c ∈ E, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ E, ps c := sum_le_sum hE_lb
    have hsumF : 6 * F.card ≤ (∑ c ∈ F, ps c) + 4 * ∑ c ∈ F, (M c).card := by
      rw [mul_sum, ← sum_add_distrib]
      calc 6 * F.card = ∑ _c ∈ F, 6 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ c ∈ F, (ps c + 4 * (M c).card) := sum_le_sum hF_lb
    have hdisj : Disjoint E F := disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : E ∪ F = C_u := by
      ext c; simp only [E, F, mem_union, mem_filter]; by_cases h : (M c).card = 0 <;> simp [h]
    have hps_split : (∑ c ∈ E, ps c) + ∑ c ∈ F, ps c = ∑ c ∈ C_u, ps c := by
      rw [← sum_union hdisj, hunion]
    have hF_M_le : ∑ c ∈ F, (M c).card ≤ 3 :=
      (sum_le_sum_of_subset (subset_univ F)).trans hcardM
    omega
  obtain ⟨c0, hc0, w0, hw0, hw0U, hw0deg⟩ := hex
  let M' : Fin 8 → Space := Function.update M c0 (insert ({u, w0} : Block) (M c0))
  have hnot_in : ({u, w0} : Block) ∉ M c0 := (hNu w0 hw0).2.2 c0
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c e he; dsimp only [M'] at he; by_cases hc : c = c0
      · subst hc; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · exact (hNu w0 hw0).2.1
        · exact hV.1 c heM
      · rw [Function.update_of_ne hc] at he; exact hV.1 c he
    · intro c e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; by_cases hc : c = c0
      · subst hc; rw [Function.update_self] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp (hCu c hc0).2 e₂ h2M hz2
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp hw0deg e₂ h2M hz2
        · rw [disjoint_right]; intro z hz2 hz1
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp (hCu c hc0).2 e₁ h1M hz1
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp hw0deg e₁ h1M hz1
        · exact hV.2.1 c e₁ h1M e₂ h2M hne
      · rw [Function.update_of_ne hc] at h1 h2; exact hV.2.1 c e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj; dsimp only [M'] at hi hj
      by_cases hi0 : i = c0
      · subst hi0; rw [Function.update_self] at hi; rw [Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hiM
        · exact (hNu w0 hw0).2.2 j hj
        · exact disjoint_left.mp (hV.2.2.1 i j hij) hiM hj
      · rw [Function.update_of_ne hi0] at hi
        by_cases hj0 : j = c0
        · subst hj0; rw [Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hjM
          · exact (hNu w0 hw0).2.2 i hi
          · exact disjoint_left.mp (hV.2.2.1 i j hij) hi hjM
        · rw [Function.update_of_ne hj0] at hj
          exact disjoint_left.mp (hV.2.2.1 i j hij) hi hj
    · intro c e he; dsimp only [M'] at he; by_cases hc : c = c0
      · subst hc; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact (hCu c hc0).1; exact hw0U
        · exact hV.2.2.2 c e heM
      · rw [Function.update_of_ne hc] at he; exact hV.2.2.2 c e he
  have hsubM : ∀ c, M c ⊆ M' c := fun c => by
    dsimp only [M']; by_cases hc : c = c0
    · subst hc; rw [Function.update_self]; exact subset_insert _ _
    · rw [Function.update_of_ne hc]
  have hdeg_le : ∀ v, deg (Grem L M') v ≤ deg (Grem L M) v := fun v => by
    have hsubG : inc (Grem L M') v ⊆ inc (Grem L M) v := fun e he => by
      have he' := mem_filter.mp he; have hs := mem_sdiff.mp he'.1
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs.1, fun hU => hs.2 ?_⟩, he'.2⟩
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hU
      exact mem_biUnion.mpr ⟨c, mem_univ c, hsubM c hc⟩
    exact card_le_card hsubG
  have hdeg_u_M' : ∑ c : Fin 8, deg (M' c) u = (∑ c : Fin 8, deg (M c) u) + 1 := by
    have hpt : ∀ c : Fin 8, deg (M' c) u = deg (M c) u + (if c = c0 then 1 else 0) := fun c => by
      by_cases hc : c = c0
      · subst hc; rw [if_pos rfl]
        have h0 := (hCu c hc0).2
        have h1 : deg (M' c) u = 1 := (deg_matching_eq_one_iff (hV'.2.1 c) u).mpr
          ⟨{u, w0}, by dsimp only [M']; rw [Function.update_self]; exact mem_insert_self _ _, mem_insert_self u _⟩
        omega
      · rw [if_neg hc]; dsimp only [M']; rw [Function.update_of_ne hc]; omega
    rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, sum_ite_eq', if_pos (mem_univ c0)]
  have hdeg_u : deg (Grem L M') u + 1 = deg (Grem L M) u := by
    have h1 := deg_Grem_add_sum_M hV u; have h2 := deg_Grem_add_sum_M hV' u; omega
  have hcard_M' : ∑ c : Fin 8, (M' c).card = (∑ c : Fin 8, (M c).card) + 1 := by
    have hpt : ∀ c : Fin 8, (M' c).card = (M c).card + (if c = c0 then 1 else 0) := fun c => by
      by_cases hc : c = c0
      · subst hc; rw [if_pos rfl]; dsimp only [M']; rw [Function.update_self, card_insert_of_notMem hnot_in]
      · rw [if_neg hc]; dsimp only [M']; rw [Function.update_of_ne hc]; omega
    rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, sum_ite_eq', if_pos (mem_univ c0)]
  refine ⟨M', hV', hsubM, hdeg_le, hdeg_u, hcard_M', fun c e he => ?_⟩
  dsimp only [M'] at he; by_cases hc : c = c0
  · subst hc; rw [Function.update_self] at he
    rcases mem_insert.mp he with rfl | heM
    · exact Or.inr ⟨w0, hw0, rfl⟩
    · exact Or.inl heM
  · rw [Function.update_of_ne hc] at he; exact Or.inl he

/-- Bound blocked neighbors when every non-`u` matched edge meets `N_u` in at most `1` vertex. -/
private lemma sum_cap_le_one_per_non_u {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) (u : Fin 12) (N_u : Block) (J : Finset (Fin 8))
    (hNu : ∀ w ∈ N_u, w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c)
    (hone : ∀ c : Fin 8, ∀ e ∈ M c, u ∉ e → (e ∩ N_u).card ≤ 1) :
    ∑ c ∈ J, (N_u.filter fun w => deg (M c) w = 1).card ≤
      (∑ c : Fin 8, (M c).card) - ∑ c : Fin 8, deg (M c) u := by
  have hle_rem : ∑ c : Fin 8, (N_u.filter fun w => deg (M c) w = 1).card ≤
      ∑ c : Fin 8, ((M c).filter fun e => u ∉ e).card := by
    refine sum_le_sum fun c _ => ?_
    have hsub : N_u.filter (fun w => deg (M c) w = 1) ⊆
        ((M c).filter fun e => u ∉ e).biUnion (fun e => e ∩ N_u) := fun w hw => by
      have hw' := mem_filter.mp hw
      obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 c) w).mp hw'.2
      have hu_ne : u ∉ e := fun hue => by
        obtain ⟨z, hzu, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 c heM)).2 hue
        simp only [mem_insert, mem_singleton] at hwe
        rcases hwe with rfl | rfl
        · exact (hNu w hw'.1).1 rfl
        · exact (hNu w hw'.1).2.2 c heM
      exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heM, hu_ne⟩, mem_inter.mpr ⟨hwe, hw'.1⟩⟩
    calc (N_u.filter fun w => deg (M c) w = 1).card
        ≤ (((M c).filter fun e => u ∉ e).biUnion (fun e => e ∩ N_u)).card := card_le_card hsub
      _ ≤ ∑ e ∈ (M c).filter (fun e => u ∉ e), (e ∩ N_u).card := card_biUnion_le
      _ ≤ ∑ _e ∈ (M c).filter (fun e => u ∉ e), 1 := sum_le_sum fun e he =>
          hone c e (mem_filter.mp he).1 (mem_filter.mp he).2
      _ = ((M c).filter fun e => u ∉ e).card := by simp
  have hsplit : ∀ c : Fin 8, deg (M c) u + ((M c).filter fun e => u ∉ e).card = (M c).card := fun c =>
    card_filter_add_card_filter_not (s := M c) (p := fun e => u ∈ e)
  have hsum_eq : (∑ c : Fin 8, deg (M c) u) + ∑ c : Fin 8, ((M c).filter fun e => u ∉ e).card =
      ∑ c : Fin 8, (M c).card := by
    rw [← sum_add_distrib, sum_congr rfl fun c _ => hsplit c]
  have hJle := sum_le_sum_of_subset (f := fun c => (N_u.filter fun w => deg (M c) w = 1).card) (subset_univ J)
  omega

/-- Direct single-edge insertion `{u, w}` when `u` and `w` share an uncovered unmatched color. -/
private lemma add_direct_edge {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {u w : Fin 12} (huw : u ≠ w) (hE2 : ({u, w} : Block) ∈ E2 L)
    (hnoM : ∀ c : Fin 8, ({u, w} : Block) ∉ M c)
    {c0 : Fin 8} (huU : u ∈ Uset (L3 L) c3 c0) (hwU : w ∈ Uset (L3 L) c3 c0)
    (hu0 : deg (M c0) u = 0) (hw0 : deg (M c0) w = 0) :
    let M' := Function.update M c0 (insert ({u, w} : Block) (M c0))
    IsValid L c3 M' ∧
      (∀ c, M c ⊆ M' c) ∧
      (∀ v, deg (Grem L M') v ≤ deg (Grem L M) v) ∧
      deg (Grem L M') u + 1 = deg (Grem L M) u ∧
      deg (Grem L M') w + 1 = deg (Grem L M) w ∧
      (∑ c : Fin 8, (M' c).card = (∑ c : Fin 8, (M c).card) + 1) ∧
      (∀ c e, e ∈ M' c → e ∈ M c ∨ e = {u, w}) := by
  intro M'
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c e he; dsimp only [M'] at he; by_cases hc : c = c0
      · subst hc; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM; exact hE2; exact hV.1 c heM
      · rw [Function.update_of_ne hc] at he; exact hV.1 c he
    · intro c e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; by_cases hc : c = c0
      · subst hc; rw [Function.update_self] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp hu0 e₂ h2M hz2
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp hw0 e₂ h2M hz2
        · rw [disjoint_right]; intro z hz2 hz1
          simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp hu0 e₁ h1M hz1
          · exact (deg_matching_eq_zero_iff (hV.2.1 c) z).mp hw0 e₁ h1M hz1
        · exact hV.2.1 c e₁ h1M e₂ h2M hne
      · rw [Function.update_of_ne hc] at h1 h2; exact hV.2.1 c e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj; dsimp only [M'] at hi hj
      by_cases hi0 : i = c0
      · subst hi0; rw [Function.update_self] at hi; rw [Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hiM
        · exact hnoM j hj
        · exact disjoint_left.mp (hV.2.2.1 i j hij) hiM hj
      · rw [Function.update_of_ne hi0] at hi
        by_cases hj0 : j = c0
        · subst hj0; rw [Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hjM
          · exact hnoM i hi
          · exact disjoint_left.mp (hV.2.2.1 i j hij) hi hjM
        · rw [Function.update_of_ne hj0] at hj
          exact disjoint_left.mp (hV.2.2.1 i j hij) hi hj
    · intro c e he; dsimp only [M'] at he; by_cases hc : c = c0
      · subst hc; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact huU; exact hwU
        · exact hV.2.2.2 c e heM
      · rw [Function.update_of_ne hc] at he; exact hV.2.2.2 c e he
  have hsubM : ∀ c, M c ⊆ M' c := fun c => by
    dsimp only [M']; by_cases hc : c = c0
    · subst hc; rw [Function.update_self]; exact subset_insert _ _
    · rw [Function.update_of_ne hc]
  have hdeg_le : ∀ v, deg (Grem L M') v ≤ deg (Grem L M) v := fun v => by
    have hsubG : inc (Grem L M') v ⊆ inc (Grem L M) v := fun e he => by
      have he' := mem_filter.mp he; have hs := mem_sdiff.mp he'.1
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs.1, fun hU => hs.2 ?_⟩, he'.2⟩
      obtain ⟨c, _, hc⟩ := mem_biUnion.mp hU
      exact mem_biUnion.mpr ⟨c, mem_univ c, hsubM c hc⟩
    exact card_le_card hsubG
  have hdeg_inc : ∀ x, x ∈ ({u, w} : Block) → deg (M c0) x = 0 → deg (Grem L M') x + 1 = deg (Grem L M) x :=
    fun x hx hx0 => by
      have hsum : ∑ c : Fin 8, deg (M' c) x = (∑ c : Fin 8, deg (M c) x) + 1 := by
        have hpt : ∀ c : Fin 8, deg (M' c) x = deg (M c) x + (if c = c0 then 1 else 0) := fun c => by
          by_cases hc : c = c0
          · subst hc; rw [if_pos rfl]
            have h1 : deg (M' c) x = 1 := (deg_matching_eq_one_iff (hV'.2.1 c) x).mpr
              ⟨{u, w}, by dsimp only [M']; rw [Function.update_self]; exact mem_insert_self _ _, hx⟩
            omega
          · rw [if_neg hc]; dsimp only [M']; rw [Function.update_of_ne hc]; omega
        rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, sum_ite_eq', if_pos (mem_univ c0)]
      have h1 := deg_Grem_add_sum_M hV x; have h2 := deg_Grem_add_sum_M hV' x; omega
  have hcard_M' : ∑ c : Fin 8, (M' c).card = (∑ c : Fin 8, (M c).card) + 1 := by
    have hpt : ∀ c : Fin 8, (M' c).card = (M c).card + (if c = c0 then 1 else 0) := fun c => by
      by_cases hc : c = c0
      · subst hc; rw [if_pos rfl]; dsimp only [M']; rw [Function.update_self, card_insert_of_notMem (hnoM c)]
      · rw [if_neg hc]; dsimp only [M']; rw [Function.update_of_ne hc]; omega
    rw [sum_congr rfl fun c _ => hpt c, sum_add_distrib, sum_ite_eq', if_pos (mem_univ c0)]
  refine ⟨hV', hsubM, hdeg_le,
    hdeg_inc u (mem_insert_self u _) hu0,
    hdeg_inc w (mem_insert_of_mem (mem_singleton_self w)) hw0,
    hcard_M', fun c e he => ?_⟩
  dsimp only [M'] at he; by_cases hc : c = c0
  · subst hc; rw [Function.update_self] at he
    rcases mem_insert.mp he with rfl | heM; exact Or.inr rfl; exact Or.inl heM
  · rw [Function.update_of_ne hc] at he; exact Or.inl he

private lemma card_free_colors_of_valid {L : Space} {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {M : Fin 8 → Space} (hV : IsValid L c3 M) (v : Fin 12) :
    (univ.filter fun c : Fin 8 => v ∈ Uset (L3 L) c3 c ∧ deg (M c) v = 0).card =
      8 - deg (L3 L) v - ∑ c : Fin 8, deg (M c) v := by
  have hU := card_uncovered_colors_eq hc3 v
  have hM1 : (univ.filter fun c : Fin 8 => deg (M c) v = 1).card = ∑ c : Fin 8, deg (M c) v := by
    rw [card_filter]; refine sum_congr rfl fun c _ => ?_
    have := deg_matching_le_one (hV.2.1 c) v
    by_cases h1 : deg (M c) v = 1 <;> simp [h1]; omega
  have hsub : (univ.filter fun c : Fin 8 => deg (M c) v = 1) ⊆
      univ.filter (fun c : Fin 8 => v ∈ Uset (L3 L) c3 c) := fun c hc => by
    obtain ⟨e, heM, hve⟩ := (deg_matching_eq_one_iff (hV.2.1 c) v).mp (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ c, hV.2.2.2 c e heM hve⟩
  have heq : (univ.filter fun c : Fin 8 => v ∈ Uset (L3 L) c3 c ∧ deg (M c) v = 0) =
      (univ.filter fun c : Fin 8 => v ∈ Uset (L3 L) c3 c) \
      (univ.filter fun c : Fin 8 => deg (M c) v = 1) := by
    ext c; simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    have := deg_matching_le_one (hV.2.1 c) v
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  rw [heq, card_sdiff_of_subset hsub, hU, hM1]

private lemma card_Grem_nbrs {L : Space} {M : Fin 8 → Space} (u : Fin 12) :
    (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c).card =
      deg (Grem L M) u := by
  set N := univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c
  have himg : N.image (fun w => ({u, w} : Block)) = inc (Grem L M) u := by
    ext e; simp only [N, inc, Grem, mem_image, mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨_, hE2, hnoM⟩, rfl⟩
      exact ⟨⟨hE2, fun ⟨c, hc⟩ => hnoM c hc⟩, mem_insert_self u {w}⟩
    · rintro ⟨⟨hE2, hnoU⟩, hue⟩
      obtain ⟨w, hwu, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp hE2).2 hue
      exact ⟨w, ⟨hwu, hE2, fun c hc => hnoU ⟨c, hc⟩⟩, rfl⟩
  have hinj : Set.InjOn (fun w => ({u, w} : Block)) ↑N := by
    intro w₁ h1 w₂ h2 heq; dsimp only at heq
    have h1' := (mem_filter.mp (mem_coe.mp h1)).2.1
    have hm : w₁ ∈ ({u, w₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self w₁)
    simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1'
  rw [← card_image_of_injOn hinj, himg]; rfl

/- ## Section 3: Stage 1 — Constructive `∀ v, deg_{G'}(v) ≤ 4` for All `H2` Profiles -/

private lemma exists_deg_le_four_n2_one {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (hge2 : ∀ v : Fin 12, 2 ≤ deg (L3 L) v)
    (hn2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1)
    (hH5_le5 : (H5 L).card ≤ 5) :
    ∃ M : Fin 8 → Space, IsValid L c3 M ∧ ∀ v : Fin 12, deg (Grem L M) v ≤ 4 := by
  obtain ⟨v2, hv2f⟩ := card_eq_one.mp hn2
  have hv2m : v2 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := hv2f.symm ▸ mem_singleton_self v2
  have hv2_d3 : deg (L3 L) v2 = 2 := (mem_filter.mp hv2m).2
  have hv2_d2 : deg (E2 L) v2 = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v2; omega
  have hv2_H5 : v2 ∈ H5 L := mem_filter.mpr ⟨mem_univ v2, by omega⟩
  set C3 := (H5 L).erase v2
  have hC3_le4 : C3.card ≤ 4 := by rw [card_erase_of_mem hv2_H5]; omega
  have hC3_d3 : ∀ x ∈ C3, deg (L3 L) x = 3 := fun x hx => by
    have h1 := hge2 x; have hle := (mem_filter.mp (mem_erase.mp hx).2).2
    have hne2 : deg (L3 L) x ≠ 2 := fun h =>
      (mem_erase.mp hx).1 (mem_singleton.mp (hv2f ▸ mem_filter.mpr ⟨mem_univ x, h⟩))
    omega
  -- Step 1: Greedily match up to 3 neighbors of v2 in C3 directly to v2.
  set C3_nbr := C3.filter fun x => ({v2, x} : Block) ∈ E2 L
  have hstep1 : ∀ S : Block, S ⊆ C3_nbr → S.card ≤ 3 →
      ∃ M : Fin 8 → Space, IsValid L c3 M ∧
        (∑ c : Fin 8, (M c).card = S.card) ∧
        (∑ c : Fin 8, deg (M c) v2 = S.card) ∧
        (∀ x ∈ S, deg (Grem L M) x ≤ 4) ∧
        (∀ c e, e ∈ M c → ∃ y ∈ S, e = {v2, y}) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      refine ⟨fun _ => ∅, ⟨fun _ => empty_subset _, fun _ _ h => (notMem_empty _ h).elim,
        fun _ _ _ => disjoint_empty_left _, fun _ _ h => (notMem_empty _ h).elim⟩,
        by simp, by simp [deg, inc], fun _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim⟩
    | insert x S' hxS' ih =>
      intro hsub hcard3
      have hS'card : S'.card ≤ 2 := by rw [card_insert_of_notMem hxS'] at hcard3; omega
      obtain ⟨M, hV, hMcard, hMdeg2, hdegS', hall_v2⟩ :=
        ih (subset_trans (subset_insert x S') hsub) (by omega)
      have hxC3n : x ∈ C3_nbr := hsub (mem_insert_self x S')
      have hxC3 : x ∈ C3 := (mem_filter.mp hxC3n).1
      have hxv2 : x ≠ v2 := (mem_erase.mp hxC3).1
      have hE2x : ({v2, x} : Block) ∈ E2 L := (mem_filter.mp hxC3n).2
      have hxd3 : deg (L3 L) x = 3 := hC3_d3 x hxC3
      have hxd2 : deg (E2 L) x = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x; omega
      have hx_not_in_M : ∀ c e, e ∈ M c → x ∉ e := fun c e heM hxe => by
        obtain ⟨y, hyS', rfl⟩ := hall_v2 c e heM
        simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl; exact hxv2 rfl; exact hxS' hyS'
      have hx_deg0 : ∀ c : Fin 8, deg (M c) x = 0 := fun c =>
        (deg_matching_eq_zero_iff (hV.2.1 c) x).mpr (hx_not_in_M c)
      have hnoMx : ∀ c : Fin 8, ({v2, x} : Block) ∉ M c := fun c hmem =>
        hx_not_in_M c {v2, x} hmem (mem_insert_of_mem (mem_singleton_self x))
      -- Free colors at v2 (≥ 4) + uncovered colors at x (= 5) ≥ 9 > 8 ⇒ common color c0!
      set Fv2 := univ.filter fun c : Fin 8 => v2 ∈ Uset (L3 L) c3 c ∧ deg (M c) v2 = 0
      set Ux := univ.filter fun c : Fin 8 => x ∈ Uset (L3 L) c3 c
      have hFv2_card : Fv2.card = 6 - S'.card := by
        rw [card_free_colors_of_valid hc3 hV v2, hv2_d3, hMdeg2]
      have hUx_card : Ux.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hxd3]
      have hne : (Fv2 ∩ Ux).Nonempty := by
        apply card_pos.mp
        have hu := card_inter_add_card_union Fv2 Ux
        have hle8 : (Fv2 ∪ Ux).card ≤ 8 := (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
        omega
      obtain ⟨c0, hc0⟩ := hne
      have hc0_v2 := (mem_filter.mp (mem_inter.mp hc0).1).2
      have hc0_x := (mem_filter.mp (mem_inter.mp hc0).2).2
      obtain ⟨hV', _, hdeg_le, hdeg_v2', hdeg_x', hcard_M', hnew⟩ :=
        add_direct_edge hV hxv2.symm hE2x hnoMx hc0_v2.1 hc0_x hc0_v2.2 (hx_deg0 c0)
      refine ⟨Function.update M c0 (insert ({v2, x} : Block) (M c0)), hV',
        by rw [hcard_M', hMcard, card_insert_of_notMem hxS'],
        ?_, ?_, ?_⟩
      · have h1 := deg_Grem_add_sum_M hV v2; have h2 := deg_Grem_add_sum_M hV' v2
        rw [card_insert_of_notMem hxS']; omega
      · intro y hy; rcases mem_insert.mp hy with rfl | hy'
        · have h1 := deg_Grem_add_sum_M hV y
          have hsum0 : ∑ c : Fin 8, deg (M c) y = 0 := by simp [hx_deg0]
          omega
        · exact (hdeg_le y).trans (hdegS' y hy')
      · intro c e he; rcases hnew c e he with heM | rfl
        · obtain ⟨y, hyS', rfl⟩ := hall_v2 c e heM; exact ⟨y, mem_insert_of_mem hyS', rfl⟩
        · exact ⟨x, mem_insert_self x S', rfl⟩
  -- Pick S_direct ⊆ C3_nbr of size t = min(3, C3_nbr.card).
  have hex_S : ∃ S_dir ⊆ C3_nbr, S_dir.card ≤ 3 ∧ (S_dir.card < 3 → S_dir = C3_nbr) := by
    by_cases h3 : 3 ≤ C3_nbr.card
    · obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq h3
      exact ⟨S, hSsub, by omega, fun h => by omega⟩
    · exact ⟨C3_nbr, subset_rfl, by omega, fun _ => rfl⟩
  obtain ⟨S_dir, hSdir_sub, hSdir_le3, hSdir_full⟩ := hex_S
  obtain ⟨M1, hV1, hM1_card, hM1_deg2, hM1_degS, hM1_edges⟩ := hstep1 S_dir hSdir_sub hSdir_le3
  -- Step 2: Match each remaining x ∈ C3 \ S_dir using extend_one_edge_le3.
  set Rem := C3 \ S_dir
  have hSdir_C3 : S_dir ⊆ C3 := subset_trans hSdir_sub (filter_subset _ _)
  have hRem_card : S_dir.card + Rem.card = C3.card := by
    rw [add_comm]; exact card_sdiff_add_card_eq_card hSdir_C3
  have hstep2 : ∀ R : Block, R ⊆ Rem →
      ∃ M : Fin 8 → Space, IsValid L c3 M ∧
        (∑ c : Fin 8, (M c).card ≤ S_dir.card + R.card) ∧
        (∀ c, M1 c ⊆ M c) ∧
        (∀ x ∈ S_dir ∪ R, deg (Grem L M) x ≤ 4) ∧
        (∀ c e, e ∈ M c → v2 ∈ e ∨ ∃ y ∈ R, y ∈ e) := by
    intro R
    induction R using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨M1, hV1, by rw [hM1_card]; simp, fun _ => subset_rfl,
        fun x hx => hM1_degS x (by simpa using hx),
        fun c e he => Or.inl (by obtain ⟨y, _, rfl⟩ := hM1_edges c e he; exact mem_insert_self v2 _)⟩
    | insert x R' hxR' ih =>
      intro hRsub
      obtain ⟨M, hV, hMcard, hM1M, hdegSR, hedges⟩ := ih (subset_trans (subset_insert x R') hRsub)
      have hxRem : x ∈ Rem := hRsub (mem_insert_self x R')
      have hxC3 : x ∈ C3 := (mem_sdiff.mp hxRem).1
      have hxd3 : deg (L3 L) x = 3 := hC3_d3 x hxC3
      have hxd2 : deg (E2 L) x = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x; omega
      by_cases hx4 : deg (Grem L M) x ≤ 4
      · refine ⟨M, hV, le_trans hMcard (by rw [card_insert_of_notMem hxR']; omega), hM1M, fun y hy => ?_, fun c e he => ?_⟩
        · rcases mem_union.mp hy with hyS | hyR
          · exact hdegSR y (mem_union_left _ hyS)
          · rcases mem_insert.mp hyR with rfl | hyR'
            · exact hx4
            · exact hdegSR y (mem_union_right _ hyR')
        · rcases hedges c e he with hv2 | ⟨y, hyR', hye⟩
          · exact Or.inl hv2
          · exact Or.inr ⟨y, mem_insert_of_mem hyR', hye⟩
      · have hxm0 : ∑ c : Fin 8, deg (M c) x = 0 := by have := deg_Grem_add_sum_M hV x; omega
        have hxm0_each : ∀ c : Fin 8, deg (M c) x = 0 := fun c => by
          have := single_le_sum (f := fun i : Fin 8 => deg (M i) x) (fun _ _ => Nat.zero_le _) (mem_univ c); omega
        have hR'le : S_dir.card + R'.card ≤ 3 := by
          have := card_le_card hRsub; rw [card_insert_of_notMem hxR'] at this; omega
        let Cx : Finset (Fin 8) := univ.filter fun c => x ∈ Uset (L3 L) c3 c
        let Nx : Block := univ.filter fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({x, w} : Block) ∉ M c
        have hCx5 : Cx.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hxd3]
        have hNx5 : Nx.card = 5 := by
          rw [card_Grem_nbrs]; have := deg_Grem_add_sum_M hV x; omega
        obtain ⟨M', hV', hMM', hdeg_le, hdeg_x, hcard_M', hnew⟩ :=
          extend_one_edge_le3 hlin hle3 hc3 hpair hV (by omega) x Cx Nx hCx5 hNx5
            (fun c hc => ⟨(mem_filter.mp hc).2, hxm0_each c⟩)
            (fun w hw => (mem_filter.mp hw).2)
        refine ⟨M', hV', by rw [hcard_M', card_insert_of_notMem hxR']; omega,
          fun c => subset_trans (hM1M c) (hMM' c), fun y hy => ?_, fun c e he => ?_⟩
        · rcases mem_union.mp hy with hyS | hyR
          · exact (hdeg_le y).trans (hdegSR y (mem_union_left _ hyS))
          · rcases mem_insert.mp hyR with rfl | hyR'
            · have := deg_Grem_add_sum_M hV y; omega
            · exact (hdeg_le y).trans (hdegSR y (mem_union_right _ hyR'))
        · rcases hnew c e he with heM | ⟨w, _, rfl⟩
          · rcases hedges c e heM with hv2 | ⟨y, hyR', hye⟩
            · exact Or.inl hv2
            · exact Or.inr ⟨y, mem_insert_of_mem hyR', hye⟩
          · exact Or.inr ⟨x, mem_insert_self x R', mem_insert_self x _⟩
  obtain ⟨M2, hV2, hM2_card, hM12, hM2_deg, hM2_edges⟩ := hstep2 Rem subset_rfl
  have hM2_degC3 : ∀ x ∈ C3, deg (Grem L M2) x ≤ 4 := fun x hx =>
    hM2_deg x (by by_cases h : x ∈ S_dir; exact mem_union_left _ h; exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩))
  by_cases hv2_4 : deg (Grem L M2) v2 ≤ 4
  · refine ⟨M2, hV2, fun v => ?_⟩
    by_cases hvH : v ∈ H5 L
    · by_cases hvv2 : v = v2
      · exact hvv2 ▸ hv2_4
      · exact hM2_degC3 v (mem_erase.mpr ⟨hvv2, hvH⟩)
    · have hd4 : 4 ≤ deg (L3 L) v := by
        have := mem_filter.not.mp hvH; simp only [mem_univ, true_and, not_le] at this; omega
      have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
      have := deg_Grem_add_sum_M hV2 v; omega
  -- Otherwise deg (Grem L M2) v2 ≥ 5, so t = deg_M2(v2) ≤ 2, hence S_dir.card ≤ 2 and S_dir = C3_nbr!
  set t := ∑ c : Fin 8, deg (M2 c) v2
  have ht_eq : deg (Grem L M2) v2 + t = 7 := by have := deg_Grem_add_sum_M hV2 v2; omega
  have ht_le2 : t ≤ 2 := by omega
  have hSdir_le_t : S_dir.card ≤ t := by
    rw [← hM1_deg2]; refine sum_le_sum fun c _ => card_le_card (filter_subset_filter _ (hM12 c))
  have hSdir_eq : S_dir = C3_nbr := hSdir_full (by omega)
  -- Every y ∈ Rem has {v2, y} ∉ E2 L!
  have hRem_non_nbr : ∀ y ∈ Rem, ({v2, y} : Block) ∉ E2 L := fun y hy hE2 =>
    (mem_sdiff.mp hy).2 (hSdir_eq.symm ▸ mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hE2⟩)
  let Cv : Finset (Fin 8) := univ.filter fun c => v2 ∈ Uset (L3 L) c3 c ∧ deg (M2 c) v2 = 0
  let Nv : Block := univ.filter fun w => w ≠ v2 ∧ ({v2, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({v2, w} : Block) ∉ M2 c
  have hCv_card : Cv.card = 6 - t := by rw [card_free_colors_of_valid hc3 hV2 v2, hv2_d3]
  have hNv_card : Nv.card = 7 - t := by rw [card_Grem_nbrs]; omega
  have hone : ∀ c : Fin 8, ∀ e ∈ M2 c, v2 ∉ e → (e ∩ Nv).card ≤ 1 := fun c e heM hv2e => by
    rcases hM2_edges c e heM with hv2in | ⟨y, hyRem, hye⟩
    · exact (hv2e hv2in).elim
    · have hy_not_Nv : y ∉ Nv := fun hyN => hRem_non_nbr y hyRem (mem_filter.mp hyN).2.2.1
      have hsub : e ∩ Nv ⊆ e.erase y := fun z hz =>
        mem_erase.mpr ⟨fun hzy => hy_not_Nv (hzy ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
      have he2 : e.card = 2 := (mem_filter.mp (hV2.1 c heM)).2
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hye, he2])
  have hM2_le4 : ∑ c : Fin 8, (M2 c).card ≤ 4 := by omega
  set need := 3 - t
  obtain ⟨M3, hV3, _, hdeg_le, hdeg_v2, _, _⟩ :=
    extend_star_matching hlin hle3 hc3 hpair hV2 v2 Cv Nv need (4 - t)
      (fun c hc => (mem_filter.mp hc).2)
      (fun w hw => (mem_filter.mp hw).2)
      (by omega)
      (fun J _ => (sum_cap_le_one_per_non_u hV2 v2 Nv J (fun w hw => (mem_filter.mp hw).2) hone).trans (by omega))
      (fun s z hs hz hcond => by
        rw [hCv_card] at hs hcond; rw [hNv_card] at hz hcond; dsimp only [need] at hcond
        have ht2 : t ≤ 2 := ht_le2
        have hs6 : s ≤ 6 := by omega
        have hz7 : z ≤ 7 := by omega
        interval_cases t <;> interval_cases s <;> interval_cases z <;>
          first | (left; omega) | (right; left; omega))
  refine ⟨M3, hV3, fun v => ?_⟩
  by_cases hvH : v ∈ H5 L
  · by_cases hvv2 : v = v2
    · subst hvv2; omega
    · exact (hdeg_le v).trans (hM2_degC3 v (mem_erase.mpr ⟨hvv2, hvH⟩))
  · have hd4 : 4 ≤ deg (L3 L) v := by
      have := mem_filter.not.mp hvH; simp only [mem_univ, true_and, not_le] at this; omega
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    have := deg_Grem_add_sum_M hV3 v; omega

/-- Helper for `n₂ = 2`: extend a `d₃ = 2` vertex `u` when `t_u ≤ 3` and every non-`u` edge meets `N_G'(u)` in `≤ 1` vertex. -/
private lemma extend_v2_one_block {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV : IsValid L c3 M)
    (u : Fin 12) (hu_d3 : deg (L3 L) u = 2) (B_cap : ℕ)
    (hB_le : (∑ c : Fin 8, (M c).card) - (∑ c : Fin 8, deg (M c) u) ≤ B_cap)
    (hB_ok : (∑ c : Fin 8, deg (M c) u = 0 → B_cap ≤ 5) ∧
             (∑ c : Fin 8, deg (M c) u = 1 → B_cap ≤ 4) ∧
             (∑ c : Fin 8, deg (M c) u = 2 → B_cap ≤ 2))
    (hone : ∀ c : Fin 8, ∀ e ∈ M c, u ∉ e →
      (e ∩ univ.filter (fun w => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ i : Fin 8, ({u, w} : Block) ∉ M i)).card ≤ 1) :
    ∃ M' : Fin 8 → Space, IsValid L c3 M' ∧
      (∀ c, M c ⊆ M' c) ∧
      (∀ v, deg (Grem L M') v ≤ deg (Grem L M) v) ∧
      deg (Grem L M') u ≤ 4 ∧
      (∑ c : Fin 8, (M' c).card ≤ (∑ c : Fin 8, (M c).card) + (3 - ∑ c : Fin 8, deg (M c) u)) ∧
      (∀ c e, e ∈ M' c → e ∈ M c ∨ u ∈ e) := by
  have hu_d2 : deg (E2 L) u = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 u; omega
  set t := ∑ c : Fin 8, deg (M c) u
  have ht_eq : deg (Grem L M) u + t = 7 := by have := deg_Grem_add_sum_M hV u; omega
  by_cases ht3 : 3 ≤ t
  · exact ⟨M, hV, fun _ => subset_rfl, fun _ => le_rfl, by omega, by omega, fun _ _ h => Or.inl h⟩
  let Cu : Finset (Fin 8) := univ.filter fun c => u ∈ Uset (L3 L) c3 c ∧ deg (M c) u = 0
  let Nu : Block := univ.filter fun w => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c
  have hCu_card : Cu.card = 6 - t := by rw [card_free_colors_of_valid hc3 hV u, hu_d3]
  have hNu_card : Nu.card = 7 - t := by rw [card_Grem_nbrs]; omega
  set need := 3 - t
  obtain ⟨M', hV', hMM', hdeg_le, hdeg_u, hcard_M', hnew⟩ :=
    extend_star_matching hlin hle3 hc3 hpair hV u Cu Nu need B_cap
      (fun c hc => (mem_filter.mp hc).2)
      (fun w hw => (mem_filter.mp hw).2)
      (by omega)
      (fun J _ => (sum_cap_le_one_per_non_u hV u Nu J (fun w hw => (mem_filter.mp hw).2) hone).trans hB_le)
      (fun s z hs hz hcond => by
        rw [hCu_card] at hs hcond; rw [hNu_card] at hz hcond; dsimp only [need] at hcond
        have ht2 : t ≤ 2 := by omega
        have hs6 : s ≤ 6 := by omega
        have hz7 : z ≤ 7 := by omega
        interval_cases t
        · have hB5 : B_cap ≤ 5 := hB_ok.1 rfl
          interval_cases B_cap <;> interval_cases s <;> interval_cases z <;>
            first | (left; omega) | (right; left; omega)
        · have hB4 : B_cap ≤ 4 := hB_ok.2.1 rfl
          interval_cases B_cap <;> interval_cases s <;> interval_cases z <;>
            first | (left; omega) | (right; left; omega)
        · have hB2 : B_cap ≤ 2 := hB_ok.2.2 rfl
          interval_cases B_cap <;> interval_cases s <;> interval_cases z <;>
            first | (left; omega) | (right; left; omega))
  exact ⟨M', hV', hMM', hdeg_le, by omega, by omega,
    fun c e he => (hnew c e he).imp id (fun ⟨w, _, hEq⟩ => hEq ▸ mem_insert_self u {w})⟩

private lemma exists_deg_le_four_n2_two {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (hge2 : ∀ v : Fin 12, 2 ≤ deg (L3 L) v)
    (hn2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 2)
    (hH5_le4 : (H5 L).card ≤ 4) :
    ∃ M : Fin 8 → Space, IsValid L c3 M ∧ ∀ v : Fin 12, deg (Grem L M) v ≤ 4 := by
  obtain ⟨a, b, hab, h2f⟩ := card_eq_two.mp hn2
  have ham : a ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := h2f.symm ▸ mem_insert_self a {b}
  have hbm : b ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := h2f.symm ▸ mem_insert_of_mem (mem_singleton_self b)
  have ha_d3 : deg (L3 L) a = 2 := (mem_filter.mp ham).2
  have hb_d3 : deg (L3 L) b = 2 := (mem_filter.mp hbm).2
  have ha_H5 : a ∈ H5 L := mem_filter.mpr ⟨mem_univ a, by omega⟩
  have hb_H5 : b ∈ H5 L := mem_filter.mpr ⟨mem_univ b, by omega⟩
  set C3 := ((H5 L).erase a).erase b
  have hC3_le2 : C3.card ≤ 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb_H5⟩), card_erase_of_mem ha_H5]; omega
  have hC3_d3 : ∀ x ∈ C3, deg (L3 L) x = 3 := fun x hx => by
    have h1 := hge2 x
    have hxb : x ≠ b := (mem_erase.mp hx).1
    have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx).2).1
    have hle := (mem_filter.mp (mem_erase.mp (mem_erase.mp hx).2).2).2
    have hne2 : deg (L3 L) x ≠ 2 := fun h => by
      have hm : x ∈ ({a, b} : Block) := h2f ▸ mem_filter.mpr ⟨mem_univ x, h⟩
      simp [hxa, hxb] at hm
    omega
  -- Step 0: If {a, b} ∈ E2 L, match {a, b} in a common uncovered color.
  have hstep0 : ∃ (M0 : Fin 8 → Space) (ab : ℕ), IsValid L c3 M0 ∧ (ab = 0 ∨ ab = 1) ∧
      (∑ c : Fin 8, (M0 c).card = ab) ∧
      (∑ c : Fin 8, deg (M0 c) a = ab) ∧
      (∑ c : Fin 8, deg (M0 c) b = ab) ∧
      (({a, b} : Block) ∈ E2 L → ∃ c : Fin 8, ({a, b} : Block) ∈ M0 c) ∧
      (∀ c e, e ∈ M0 c → e = {a, b}) := by
    by_cases hEab : ({a, b} : Block) ∈ E2 L
    · have hUa := card_uncovered_colors_eq hc3 a; have hUb := card_uncovered_colors_eq hc3 b
      have hne : ((univ.filter fun c : Fin 8 => a ∈ Uset (L3 L) c3 c) ∩
          (univ.filter fun c : Fin 8 => b ∈ Uset (L3 L) c3 c)).Nonempty := by
        apply card_pos.mp
        have hu := card_inter_add_card_union (univ.filter fun c : Fin 8 => a ∈ Uset (L3 L) c3 c)
          (univ.filter fun c : Fin 8 => b ∈ Uset (L3 L) c3 c)
        have hle8 : ((univ.filter fun c : Fin 8 => a ∈ Uset (L3 L) c3 c) ∪
            (univ.filter fun c : Fin 8 => b ∈ Uset (L3 L) c3 c)).card ≤ 8 :=
          (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
        omega
      obtain ⟨c0, hc0⟩ := hne
      have hVemp : IsValid L c3 (fun _ => ∅) :=
        ⟨fun _ => empty_subset _, fun _ _ h => (notMem_empty _ h).elim,
         fun _ _ _ => disjoint_empty_left _, fun _ _ h => (notMem_empty _ h).elim⟩
      obtain ⟨hV0, _, _, hda, hdb, hcard, hnew⟩ :=
        add_direct_edge hVemp hab hEab (fun _ => notMem_empty _)
          (mem_filter.mp (mem_inter.mp hc0).1).2 (mem_filter.mp (mem_inter.mp hc0).2).2
          (by simp [deg, inc]) (by simp [deg, inc])
      let M0 := Function.update (fun _ : Fin 8 => (∅ : Space)) c0 (insert ({a, b} : Block) ∅)
      refine ⟨M0, 1, hV0, Or.inr rfl, by dsimp only [M0]; simpa using hcard, ?_, ?_,
        fun _ => ⟨c0, by dsimp only [M0]; rw [Function.update_self]; exact mem_insert_self _ _⟩,
        fun c e he => (hnew c e he).resolve_left (notMem_empty _)⟩
      · rw [sum_eq_single c0 (fun c _ hc => by dsimp only [M0]; rw [Function.update_of_ne hc]; simp [deg, inc]) (fun h => (h (mem_univ _)).elim)]
        exact (deg_matching_eq_one_iff (hV0.2.1 c0) a).mpr ⟨{a, b}, by rw [Function.update_self]; exact mem_insert_self _ _, mem_insert_self a _⟩
      · rw [sum_eq_single c0 (fun c _ hc => by dsimp only [M0]; rw [Function.update_of_ne hc]; simp [deg, inc]) (fun h => (h (mem_univ _)).elim)]
        exact (deg_matching_eq_one_iff (hV0.2.1 c0) b).mpr ⟨{a, b}, by rw [Function.update_self]; exact mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self b)⟩
    · refine ⟨fun _ => ∅, 0, ⟨fun _ => empty_subset _, fun _ _ h => (notMem_empty _ h).elim,
        fun _ _ _ => disjoint_empty_left _, fun _ _ h => (notMem_empty _ h).elim⟩, Or.inl rfl,
        by simp, by simp [deg, inc], by simp [deg, inc], fun h => (hEab h).elim,
        fun _ _ h => (notMem_empty _ h).elim⟩
  obtain ⟨M0, ab, hV0, hab01, hM0_card, hM0_da, hM0_db, hM0_ab, hM0_only⟩ := hstep0
  -- Step 1: Inductively match every x ∈ C3 (≤ 2 vertices): directly to a or b if possible, else 1 edge via extend_one_edge_le3.
  have hstep1 : ∀ S : Block, S ⊆ C3 →
      ∃ M : Fin 8 → Space, IsValid L c3 M ∧
        (∀ c, M0 c ⊆ M c) ∧
        (∑ c : Fin 8, (M c).card ≤ ab + S.card) ∧
        (∀ x ∈ S, deg (Grem L M) x ≤ 4) ∧
        (∀ c e, e ∈ M c → a ∈ e ∨ b ∈ e ∨ ∃ y ∈ S, y ∈ e ∧ ({a, y} : Block) ∉ E2 L ∧ ({b, y} : Block) ∉ E2 L) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨M0, hV0, fun _ => subset_rfl, by omega, fun _ h => (notMem_empty _ h).elim,
        fun c e he => Or.inl (hM0_only c e he ▸ mem_insert_self a _)⟩
    | insert x S' hxS' ih =>
      intro hsub
      obtain ⟨M, hV, hM0M, hMcard, hdegS', hedges⟩ := ih (subset_trans (subset_insert x S') hsub)
      have hxC3 : x ∈ C3 := hsub (mem_insert_self x S')
      have hxb : x ≠ b := (mem_erase.mp hxC3).1
      have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hxC3).2).1
      have hxd3 : deg (L3 L) x = 3 := hC3_d3 x hxC3
      have hxd2 : deg (E2 L) x = 5 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x; omega
      have hS'le1 : S'.card ≤ 1 := by have := card_le_card hsub; rw [card_insert_of_notMem hxS'] at this; omega
      by_cases hx4 : deg (Grem L M) x ≤ 4
      · refine ⟨M, hV, hM0M, le_trans hMcard (by rw [card_insert_of_notMem hxS']; omega),
          fun y hy => by rcases mem_insert.mp hy with rfl | hy'; exact hx4; exact hdegS' y hy',
          fun c e he => ?_⟩
        rcases hedges c e he with h1 | h2 | ⟨y, hyS', hy3⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨y, mem_insert_of_mem hyS', hy3⟩)
      · have hxm0 : ∑ c : Fin 8, deg (M c) x = 0 := by have := deg_Grem_add_sum_M hV x; omega
        have hxm0_each : ∀ c : Fin 8, deg (M c) x = 0 := fun c => by
          have := single_le_sum (f := fun i : Fin 8 => deg (M i) x) (fun _ _ => Nat.zero_le _) (mem_univ c); omega
        have hda_le2 : ∑ c : Fin 8, deg (M c) a ≤ 2 := by
          have h1 : ∑ c : Fin 8, deg (M c) a ≤ ∑ c : Fin 8, (M c).card :=
            sum_le_sum fun c _ => card_le_card (filter_subset _ _)
          omega
        have hdb_le2 : ∑ c : Fin 8, deg (M c) b ≤ 2 := by
          have h1 : ∑ c : Fin 8, deg (M c) b ≤ ∑ c : Fin 8, (M c).card :=
            sum_le_sum fun c _ => card_le_card (filter_subset _ _)
          omega
        by_cases hax : ({a, x} : Block) ∈ E2 L
        · set Fa := univ.filter fun c : Fin 8 => a ∈ Uset (L3 L) c3 c ∧ deg (M c) a = 0
          set Ux := univ.filter fun c : Fin 8 => x ∈ Uset (L3 L) c3 c
          have hFa_ge4 : 4 ≤ Fa.card := by rw [card_free_colors_of_valid hc3 hV a, ha_d3]; omega
          have hUx_5 : Ux.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hxd3]
          have hne : (Fa ∩ Ux).Nonempty := by
            apply card_pos.mp
            have hu := card_inter_add_card_union Fa Ux
            have hle8 : (Fa ∪ Ux).card ≤ 8 := (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
            omega
          obtain ⟨c0, hc0⟩ := hne
          have hnoMax : ∀ c : Fin 8, ({a, x} : Block) ∉ M c := fun c hmem =>
            (deg_matching_eq_zero_iff (hV.2.1 c) x).mp (hxm0_each c) {a, x} hmem (mem_insert_of_mem (mem_singleton_self x))
          obtain ⟨hV', hMM', hdeg_le, _, hdeg_x', hcard_M', hnew⟩ :=
            add_direct_edge hV hxa.symm hax hnoMax (mem_filter.mp (mem_inter.mp hc0).1).2.1
              (mem_filter.mp (mem_inter.mp hc0).2).2 (mem_filter.mp (mem_inter.mp hc0).1).2.2 (hxm0_each c0)
          refine ⟨Function.update M c0 (insert ({a, x} : Block) (M c0)), hV',
            fun c => subset_trans (hM0M c) (hMM' c), by rw [hcard_M', card_insert_of_notMem hxS']; omega,
            fun y hy => by
              rcases mem_insert.mp hy with rfl | hy'
              · have := deg_Grem_add_sum_M hV y; omega
              · exact (hdeg_le y).trans (hdegS' y hy'),
            fun c e he => ?_⟩
          rcases hnew c e he with heM | rfl
          · rcases hedges c e heM with h1 | h2 | ⟨y, hyS', hy3⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨y, mem_insert_of_mem hyS', hy3⟩)
          · exact Or.inl (mem_insert_self a _)
        · by_cases hbx : ({b, x} : Block) ∈ E2 L
          · set Fb := univ.filter fun c : Fin 8 => b ∈ Uset (L3 L) c3 c ∧ deg (M c) b = 0
            set Ux := univ.filter fun c : Fin 8 => x ∈ Uset (L3 L) c3 c
            have hFb_ge4 : 4 ≤ Fb.card := by rw [card_free_colors_of_valid hc3 hV b, hb_d3]; omega
            have hUx_5 : Ux.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hxd3]
            have hne : (Fb ∩ Ux).Nonempty := by
              apply card_pos.mp
              have hu := card_inter_add_card_union Fb Ux
              have hle8 : (Fb ∪ Ux).card ≤ 8 := (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
              omega
            obtain ⟨c0, hc0⟩ := hne
            have hnoMbx : ∀ c : Fin 8, ({b, x} : Block) ∉ M c := fun c hmem =>
              (deg_matching_eq_zero_iff (hV.2.1 c) x).mp (hxm0_each c) {b, x} hmem (mem_insert_of_mem (mem_singleton_self x))
            obtain ⟨hV', hMM', hdeg_le, _, hdeg_x', hcard_M', hnew⟩ :=
              add_direct_edge hV hxb.symm hbx hnoMbx (mem_filter.mp (mem_inter.mp hc0).1).2.1
                (mem_filter.mp (mem_inter.mp hc0).2).2 (mem_filter.mp (mem_inter.mp hc0).1).2.2 (hxm0_each c0)
            refine ⟨Function.update M c0 (insert ({b, x} : Block) (M c0)), hV',
              fun c => subset_trans (hM0M c) (hMM' c), by rw [hcard_M', card_insert_of_notMem hxS']; omega,
              fun y hy => by
                rcases mem_insert.mp hy with rfl | hy'
                · have := deg_Grem_add_sum_M hV y; omega
                · exact (hdeg_le y).trans (hdegS' y hy'),
              fun c e he => ?_⟩
            rcases hnew c e he with heM | rfl
            · rcases hedges c e heM with h1 | h2 | ⟨y, hyS', hy3⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨y, mem_insert_of_mem hyS', hy3⟩)
            · exact Or.inr (Or.inl (mem_insert_self b _))
          · -- Neither {a, x} nor {b, x} is in E2 L; match 1 edge at x via extend_one_edge_le3.
            let Cx : Finset (Fin 8) := univ.filter fun c => x ∈ Uset (L3 L) c3 c
            let Nx : Block := univ.filter fun w => w ≠ x ∧ ({x, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({x, w} : Block) ∉ M c
            have hCx5 : Cx.card = 5 := by rw [card_uncovered_colors_eq hc3 x, hxd3]
            have hNx5 : Nx.card = 5 := by rw [card_Grem_nbrs]; have := deg_Grem_add_sum_M hV x; omega
            obtain ⟨M', hV', hMM', hdeg_le, hdeg_x, hcard_M', hnew⟩ :=
              extend_one_edge_le3 hlin hle3 hc3 hpair hV (by omega) x Cx Nx hCx5 hNx5
                (fun c hc => ⟨(mem_filter.mp hc).2, hxm0_each c⟩)
                (fun w hw => (mem_filter.mp hw).2)
            refine ⟨M', hV', fun c => subset_trans (hM0M c) (hMM' c),
              by rw [hcard_M', card_insert_of_notMem hxS']; omega,
              fun y hy => by
                rcases mem_insert.mp hy with rfl | hy'
                · have := deg_Grem_add_sum_M hV y; omega
                · exact (hdeg_le y).trans (hdegS' y hy'),
              fun c e he => ?_⟩
            rcases hnew c e he with heM | ⟨w, _, rfl⟩
            · rcases hedges c e heM with h1 | h2 | ⟨y, hyS', hy3⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨y, mem_insert_of_mem hyS', hy3⟩)
            · exact Or.inr (Or.inr ⟨x, mem_insert_self x S', mem_insert_self x _, hax, hbx⟩)
  obtain ⟨M1, hV1, hM01, hM1_card, hM1_degC3, hM1_edges⟩ := hstep1 C3 subset_rfl
  -- Helper: given a pair (u, v) = (a, b) or (b, a) with ta ≥ tb, finish both u and v!
  have hfinish_pair : ∀ (u v : Fin 12), (u = a ∧ v = b) ∨ (u = b ∧ v = a) →
      (∑ c : Fin 8, deg (M1 c) v) ≤ (∑ c : Fin 8, deg (M1 c) u) →
      ∃ M : Fin 8 → Space, IsValid L c3 M ∧ ∀ x : Fin 12, deg (Grem L M) x ≤ 4 := by
    intro u v huv htu_ge
    have huv_ne : u ≠ v := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
    have hu_d3 : deg (L3 L) u = 2 := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ha_d3; exact hb_d3
    have hv_d3 : deg (L3 L) v = 2 := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb_d3; exact ha_d3
    have hM1_uv : ({u, v} : Block) ∈ E2 L → ∃ c : Fin 8, ({u, v} : Block) ∈ M1 c := fun hE => by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨c, hc⟩ := hM0_ab hE; exact ⟨c, hM01 c hc⟩
      · obtain ⟨c, hc⟩ := hM0_ab (by rw [pair_comm]; exact hE)
        exact ⟨c, by rw [pair_comm]; exact hM01 c hc⟩
    have hM1_edges' : ∀ c e, e ∈ M1 c → u ∈ e ∨ v ∈ e ∨ ∃ y ∈ C3, y ∈ e ∧ ({u, y} : Block) ∉ E2 L ∧ ({v, y} : Block) ∉ E2 L := by
      intro c e he
      rcases hM1_edges c e he with h1 | h2 | ⟨y, hy, hye, ha', hb'⟩
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl h1; exact Or.inr (Or.inl h1)
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr (Or.inl h2); exact Or.inl h2
      · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨y, hy, hye, ha', hb'⟩)
        · exact Or.inr (Or.inr ⟨y, hy, hye, hb', ha'⟩)
    -- Every edge e ∈ M c touching x with {x, w} ∈ E2 → M c already covers {x, w} meets N_G'(u) in ≤ 1 vertex.
    have hone_gen : ∀ {M : Fin 8 → Space} (hV : IsValid L c3 M) (x w : Fin 12),
        (∀ c, M1 c ⊆ M c) →
        (∀ c e, e ∈ M c → x ∈ e ∨ w ∈ e ∨ ∃ y ∈ C3, y ∈ e ∧ ({x, y} : Block) ∉ E2 L) →
        (({x, w} : Block) ∈ E2 L → ∃ c : Fin 8, ({x, w} : Block) ∈ M c) →
        ∀ c : Fin 8, ∀ e ∈ M c, x ∉ e →
          (e ∩ univ.filter (fun z => z ≠ x ∧ ({x, z} : Block) ∈ E2 L ∧ ∀ i : Fin 8, ({x, z} : Block) ∉ M i)).card ≤ 1 := by
      intro M hV x w _ hedges_xw hxw_cov c e heM hxe
      set Nx := univ.filter (fun z => z ≠ x ∧ ({x, z} : Block) ∈ E2 L ∧ ∀ i : Fin 8, ({x, z} : Block) ∉ M i)
      have he2 : e.card = 2 := (mem_filter.mp (hV.1 c heM)).2
      rcases hedges_xw c e heM with hx_in | hw_in | ⟨y, _, hye, hxy_not⟩
      · exact (hxe hx_in).elim
      · have hw_not : w ∉ Nx := fun hwN => by
          obtain ⟨c', hc'⟩ := hxw_cov (mem_filter.mp hwN).2.2.1
          exact (mem_filter.mp hwN).2.2.2 c' hc'
        have hsub : e ∩ Nx ⊆ e.erase w := fun z hz =>
          mem_erase.mpr ⟨fun hzw => hw_not (hzw ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hw_in, he2])
      · have hy_not : y ∉ Nx := fun hyN => hxy_not (mem_filter.mp hyN).2.2.1
        have hsub : e ∩ Nx ⊆ e.erase y := fun z hz =>
          mem_erase.mpr ⟨fun hzy => hy_not (hzy ▸ (mem_inter.mp hz).2), (mem_inter.mp hz).1⟩
        exact (card_le_card hsub).trans (by rw [card_erase_of_mem hye, he2])
    set tu := ∑ c : Fin 8, deg (M1 c) u
    set tv := ∑ c : Fin 8, deg (M1 c) v
    have htu_ab : ab ≤ tu := by
      have : ∑ c : Fin 8, deg (M0 c) u = ab := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hM0_da; exact hM0_db
      rw [← this]; exact sum_le_sum fun c _ => card_le_card (filter_subset_filter _ (hM01 c))
    have htv_ab : ab ≤ tv := by
      have : ∑ c : Fin 8, deg (M0 c) v = ab := by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hM0_db; exact hM0_da
      rw [← this]; exact sum_le_sum fun c _ => card_le_card (filter_subset_filter _ (hM01 c))
    have hE1_le : ∑ c : Fin 8, (M1 c).card ≤ ab + 2 := by omega
    have hfinish_from : ∀ {M : Fin 8 → Space}, IsValid L c3 M →
        (∀ c, M1 c ⊆ M c) → deg (Grem L M) u ≤ 4 → deg (Grem L M) v ≤ 4 →
        (∀ x ∈ C3, deg (Grem L M) x ≤ 4) →
        ∃ M' : Fin 8 → Space, IsValid L c3 M' ∧ ∀ x : Fin 12, deg (Grem L M') x ≤ 4 := by
      intro M hV _ hdu hdv hdC3
      refine ⟨M, hV, fun x => ?_⟩
      by_cases hxH : x ∈ H5 L
      · by_cases hxu : x = u
        · exact hxu ▸ hdu
        · by_cases hxv : x = v
          · exact hxv ▸ hdv
          · apply hdC3 x
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hxH⟩⟩
            · exact mem_erase.mpr ⟨hxu, mem_erase.mpr ⟨hxv, hxH⟩⟩
      · have hd4 : 4 ≤ deg (L3 L) x := by
          have := mem_filter.not.mp hxH; simp only [mem_univ, true_and, not_le] at this; omega
        have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 x
        have := deg_Grem_add_sum_M hV x; omega
    -- Split by tu ≥ 2 (extend u first, then v) vs tu ≤ 1 (extend v first, then u)!
    by_cases htu2 : 2 ≤ tu
    · -- Extend u first (B_cap ≤ 2 if tu=2, or trivial if tu≥3), then extend v!
      obtain ⟨M2, hV2, hM12, hdeg12, hdu2, hcard2, hnew2⟩ :=
        extend_v2_one_block hsize hlin hcov hle3 hc3 hpair hV1 u hu_d3 2 (by omega)
          ⟨fun h => by omega, fun h => by omega, fun _ => le_rfl⟩
          (hone_gen hV1 u v (fun _ => subset_rfl)
            (fun c e he => by
              rcases hM1_edges' c e he with h1 | h2 | ⟨y, hy, hye, hu', _⟩
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr ⟨y, hy, hye, hu'⟩))
            hM1_uv)
      set tv2 := ∑ c : Fin 8, deg (M2 c) v
      have htv2_ge : tv ≤ tv2 := sum_le_sum fun c _ => card_le_card (filter_subset_filter _ (hM12 c))
      have hB2_le : (∑ c : Fin 8, (M2 c).card) - tv2 ≤ if tv2 = 2 then 2 else 3 := by
        split_ifs with h2
        · -- tv2 = 2: since tu ≥ 2 and tv2 = 2 and M1_card ≤ ab + 2:
          -- if ab = 0, then M1_card ≤ 2 and u, v disjoint edges ⇒ tu + tv ≤ 2 ⇒ impossible since tu ≥ 2, tv ≤ 2!
          -- Wait: if ab = 0 and tu = 2 and tv = 0, could M2 add edge {u, v}? NO, {u, v} ∉ E2!
          -- So tv2 = tv! Check: if ab = 0, M1_card ≤ 2, tu ≥ 2 ⇒ every edge of M1 touches u (and NOT v since {u,v}∉E2)!
          -- Wait: so if ab = 0 and tu = 2, tv2 = 0 (never 2)! And if ab = 1, M1_card ≤ 3, M2_card ≤ 4, 4 - 2 = 2!
          rcases hab01 with rfl | rfl
          · have htv2_eq_tv : tv2 = tv := by
              -- Every new edge in M2 touches u, and if it touched v it would be {u,v} ∈ E2, contradicting ab = 0!
              have hno_uv : ({u, v} : Block) ∉ E2 L := fun hE => by
                obtain ⟨c, hc⟩ := hM1_uv hE
                have := single_le_sum (f := fun i : Fin 8 => (M1 i).card) (fun _ _ => Nat.zero_le _) (mem_univ c)
                -- Wait: hM0_ab gives {a,b} ∈ M0 c, so ab ≥ 1!
                have hM0_uv : ∃ c0, ({a, b} : Block) ∈ M0 c0 := by
                  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hM0_ab hE
                  · exact hM0_ab (by rw [pair_comm]; exact hE)
                obtain ⟨c0, hc0⟩ := hM0_uv
                have hpos : 1 ≤ (M0 c0).card := card_pos.mpr ⟨_, hc0⟩
                have := single_le_sum (f := fun i : Fin 8 => (M0 i).card) (fun _ _ => Nat.zero_le _) (mem_univ c0)
                omega
              have heq_each : ∀ c : Fin 8, deg (M2 c) v = deg (M1 c) v := fun c => by
                unfold deg; congr 1; ext e; simp only [inc, mem_filter]
                refine ⟨fun ⟨he2, hve⟩ => ⟨(hnew2 c e he2).resolve_right (fun hue => hno_uv ?_), hve⟩,
                        fun ⟨he1, hve⟩ => ⟨hM12 c he1, hve⟩⟩
                have heE2 := hV2.1 c he2
                obtain ⟨z, hzu, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp heE2).2 hue
                simp only [mem_insert, mem_singleton] at hve
                rcases hve with rfl | rfl; exact (huv_ne rfl).elim; exact heE2
              dsimp only [tv2, tv]; exact sum_congr rfl fun c _ => heq_each c
            -- Also with ab = 0, u and v share no edge in M1, so tu + tv ≤ M1_card ≤ 2!
            have hdisj_uv : ∀ c : Fin 8, deg (M1 c) u + deg (M1 c) v ≤ (M1 c).card := fun c => by
              have hd : Disjoint (inc (M1 c) u) (inc (M1 c) v) := by
                rw [disjoint_left]; intro e h1 h2
                have he1 := (mem_filter.mp h1).1; have hue := (mem_filter.mp h1).2; have hve := (mem_filter.mp h2).2
                have heE2 := hV1.1 c he1
                obtain ⟨z, hzu, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp heE2).2 hue
                simp only [mem_insert, mem_singleton] at hve
                rcases hve with rfl | rfl; exact huv_ne rfl
                have hM0_uv : ∃ c0, ({a, b} : Block) ∈ M0 c0 := by
                  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hM0_ab heE2
                  · exact hM0_ab (by rw [pair_comm]; exact heE2)
                obtain ⟨c0, hc0⟩ := hM0_uv
                have hpos : 1 ≤ (M0 c0).card := card_pos.mpr ⟨_, hc0⟩
                have := single_le_sum (f := fun i : Fin 8 => (M0 i).card) (fun _ _ => Nat.zero_le _) (mem_univ c0)
                omega
              calc deg (M1 c) u + deg (M1 c) v = (inc (M1 c) u ∪ inc (M1 c) v).card := (card_union_of_disjoint hd).symm
                _ ≤ (M1 c).card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
            have hsum_uv : tu + tv ≤ ∑ c : Fin 8, (M1 c).card := by
              dsimp only [tu, tv]; rw [← sum_add_distrib]; exact sum_le_sum fun c _ => hdisj_uv c
            omega
          · omega
        · omega
      obtain ⟨M3, hV3, hM23, hdeg23, hdv3, _, _⟩ :=
        extend_v2_one_block hsize hlin hcov hle3 hc3 hpair hV2 v hv_d3 (if tv2 = 2 then 2 else 3) hB2_le
          ⟨fun _ => by split_ifs <;> omega, fun _ => by split_ifs <;> omega, fun h => by split_ifs <;> omega⟩
          (hone_gen hV2 v u hM12
            (fun c e he => by
              rcases hnew2 c e he with he1 | hue
              · rcases hM1_edges' c e he1 with h1 | h2 | ⟨y, hy, hye, _, hv'⟩
                · exact Or.inr (Or.inl h1)
                · exact Or.inl h2
                · exact Or.inr (Or.inr ⟨y, hy, hye, hv'⟩)
              · exact Or.inr (Or.inl hue))
            (fun hE => by obtain ⟨c, hc⟩ := hM1_uv (by rw [pair_comm]; exact hE)
                          exact ⟨c, hM12 c (by rw [pair_comm]; exact hc)⟩))
      exact hfinish_from hV3 (fun c => subset_trans (hM12 c) (hM23 c))
        ((hdeg23 u).trans hdu2) hdv3 (fun x hx => (hdeg23 x).trans ((hdeg12 x).trans (hM1_degC3 x hx)))
    · -- tu ≤ 1 (so tv ≤ tu ≤ 1): extend v first (B_cap ≤ 2), then extend u (B_cap ≤ 5 - tv ≤ 5 if tu=0, ≤ 4 if tu=1)!
      obtain ⟨M2, hV2, hM12, hdeg12, hdv2, hcard2, hnew2⟩ :=
        extend_v2_one_block hsize hlin hcov hle3 hc3 hpair hV1 v hv_d3 2 (by omega)
          ⟨fun _ => by omega, fun _ => by omega, fun _ => le_rfl⟩
          (hone_gen hV1 v u (fun _ => subset_rfl)
            (fun c e he => by
              rcases hM1_edges' c e he with h1 | h2 | ⟨y, hy, hye, _, hv'⟩
              · exact Or.inr (Or.inl h1)
              · exact Or.inl h2
              · exact Or.inr (Or.inr ⟨y, hy, hye, hv'⟩))
            (fun hE => by obtain ⟨c, hc⟩ := hM1_uv (by rw [pair_comm]; exact hE)
                          exact ⟨c, by rw [pair_comm]; exact hc⟩))
      set tu2 := ∑ c : Fin 8, deg (M2 c) u
      have htu2_ge : tu ≤ tu2 := sum_le_sum fun c _ => card_le_card (filter_subset_filter _ (hM12 c))
      -- Notice (∑ |M2 c|) - tu2 ≤ (ab + 2) + (3 - tv) - tu ≤ 5 - (tu + tv - ab)!
      -- If tu2 = 0 ⇒ tu = 0, ab = 0 ⇒ B_cap ≤ 5.
      -- If tu2 = 1 ⇒ either (tu = 1, so ab + 2 + 3 - tv - 1 = 4 + ab - tv ≤ 4!) or (tu = 0, tu2 = 1, so ab = 0, 0+2+3-0-1 = 4!).
      -- If tu2 = 2 ⇒ M2_card ≤ 5 ⇒ 5 - 2 = 3? Wait: if tu2 ≥ 2, could tu2 = 2 when tu ≤ 1?
      -- Only if a new edge in M2 touched BOTH v and u, i.e., {u, v} ∈ E2! Impossible since if {u, v} ∈ E2 it was ALREADY in M0!
      have htu2_eq : tu2 = tu := by
        have heq_each : ∀ c : Fin 8, deg (M2 c) u = deg (M1 c) u := fun c => by
          unfold deg; congr 1; ext e; simp only [inc, mem_filter]
          refine ⟨fun ⟨he2, hue⟩ => ⟨?_, hue⟩, fun ⟨he1, hue⟩ => ⟨hM12 c he1, hue⟩⟩
          rcases hnew2 c e he2 with he1 | hve
          · exact he1
          · have heE2 := hV2.1 c he2
            obtain ⟨z, hzu, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp heE2).2 hue
            simp only [mem_insert, mem_singleton] at hve
            rcases hve with rfl | rfl
            · exact (huv_ne rfl).elim
            · obtain ⟨c1, hc1⟩ := hM1_uv heE2
              by_cases hcc : c = c1
              · exact hcc ▸ hc1
              · exact (disjoint_left.mp (hV2.2.2.1 c c1 hcc) he2 (hM12 c1 hc1)).elim
        dsimp only [tu2, tu]; exact sum_congr rfl fun c _ => heq_each c
      obtain ⟨M3, hV3, hM23, hdeg23, hdu3, _, _⟩ :=
        extend_v2_one_block hsize hlin hcov hle3 hc3 hpair hV2 u hu_d3 (if tu2 = 0 then 5 else 4)
          (by split_ifs <;> omega)
          ⟨fun _ => by split_ifs <;> omega, fun _ => by split_ifs <;> omega, fun h => by omega⟩
          (hone_gen hV2 u v hM12
            (fun c e he => by
              rcases hnew2 c e he with he1 | hve
              · rcases hM1_edges' c e he1 with h1 | h2 | ⟨y, hy, hye, hu', _⟩
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨y, hy, hye, hu'⟩)
              · exact Or.inr (Or.inl hve))
            (fun hE => by obtain ⟨c, hc⟩ := hM1_uv hE; exact ⟨c, hM12 c hc⟩))
      exact hfinish_from hV3 (fun c => subset_trans (hM12 c) (hM23 c))
        hdu3 ((hdeg23 v).trans hdv2) (fun x hx => (hdeg23 x).trans ((hdeg12 x).trans (hM1_degC3 x hx)))
  by_cases hda_ge : (∑ c : Fin 8, deg (M1 c) b) ≤ ∑ c : Fin 8, deg (M1 c) a
  · exact hfinish_pair a b (Or.inl ⟨rfl, rfl⟩) hda_ge
  · exact hfinish_pair b a (Or.inr ⟨rfl, rfl⟩) (by omega)

/- ## Section 4: Stage 2 — `scoreT` Minimization Over `IsV4` & `T`-Acyclicity -/

private def IsV4 (L : Space) (c3 : ↑(L3 L) → Fin 8) (M : Fin 8 → Space) : Prop :=
  IsValid L c3 M ∧ ∀ v : Fin 12, deg (Grem L M) v ≤ 4

private def scoreT (L : Space) (M : Fin 8 → Space) : ℕ :=
  1000 * (univ.filter fun v : Fin 12 => deg (Grem L M) v = 4).card + ∑ c : Fin 8, (M c).card

private lemma exists_min_V4 {L : Space} {c3 : ↑(L3 L) → Fin 8}
    (M₀ : Fin 8 → Space) (hM₀ : IsV4 L c3 M₀) :
    ∃ M : Fin 8 → Space, IsV4 L c3 M ∧ ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M' := by
  have hne : (Set.range (fun p : {M : Fin 8 → Space // IsV4 L c3 M} => scoreT L p.1)).Nonempty :=
    ⟨scoreT L M₀, ⟨⟨M₀, hM₀⟩, rfl⟩⟩
  let m := Nat.find (show ∃ n, ∃ M, IsV4 L c3 M ∧ scoreT L M = n from ⟨scoreT L M₀, M₀, hM₀, rfl⟩)
  obtain ⟨M, hVM, hscM⟩ := Nat.find_spec (show ∃ n, ∃ M, IsV4 L c3 M ∧ scoreT L M = n from ⟨scoreT L M₀, M₀, hM₀, rfl⟩)
  refine ⟨M, hVM, fun M' hVM' => ?_⟩
  rw [hscM]
  exact Nat.find_min' _ ⟨M', hVM', rfl⟩

private lemma add_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {x y : Fin 12}
    (hxyG : ({x, y} : Block) ∈ Grem L M)
    (hxU : x ∈ Uset (L3 L) c3 c) (hyU : y ∈ Uset (L3 L) c3 c)
    (hx0 : deg (M c) x = 0) (hy0 : deg (M c) y = 0) :
    let M' := Function.update M c (insert ({x, y} : Block) (M c))
    IsValid L c3 M' ∧
      ∀ v : Fin 12, deg (Grem L M') v = deg (Grem L M) v - (if v = x ∨ v = y then 1 else 0) := by
  intro M'
  have hxyE2 : ({x, y} : Block) ∈ E2 L := (mem_sdiff.mp hxyG).1
  have hxy_notM : ∀ i : Fin 8, ({x, y} : Block) ∉ M i := fun i hi =>
    (mem_sdiff.mp hxyG).2 (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM; exact hxyE2; exact hV.1 i heM
      · rw [Function.update_of_ne hi] at he; exact hV.1 i he
    · intro i e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro z hz1 hz2; simp only [mem_insert, mem_singleton] at hz1
          rcases hz1 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) z).mp hx0 e₂ h2M hz2
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) z).mp hy0 e₂ h2M hz2
        · rw [disjoint_right]; intro z hz2 hz1; simp only [mem_insert, mem_singleton] at hz2
          rcases hz2 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) z).mp hx0 e₁ h1M hz1
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) z).mp hy0 e₁ h1M hz1
        · exact hV.2.1 i e₁ h1M e₂ h2M hne
      · rw [Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj; dsimp only [M'] at hi hj
      by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi; rw [Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hiM
        · exact hxy_notM j hj
        · exact disjoint_left.mp (hV.2.2.1 i j hij) hiM hj
      · rw [Function.update_of_ne hic] at hi
        by_cases hjc : j = c
        · subst hjc; rw [Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hjM
          · exact hxy_notM i hi
          · exact disjoint_left.mp (hV.2.2.1 i j hij) hi hjM
        · rw [Function.update_of_ne hjc] at hj
          exact disjoint_left.mp (hV.2.2.1 i j hij) hi hj
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact hxU; exact hyU
        · exact hV.2.2.2 i e heM
      · rw [Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hGeq : Grem L M' = (Grem L M).erase {x, y} := by
    ext e; simp only [Grem, M', mem_sdiff, mem_erase, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨heE2, hno⟩
      refine ⟨fun hEq => hno ⟨c, by rw [Function.update_self, hEq]; exact mem_insert_self _ _⟩, heE2, ?_⟩
      rintro ⟨i, hi⟩; apply hno; refine ⟨i, ?_⟩
      by_cases hic : i = c
      · subst hic; rw [Function.update_self]; exact mem_insert_of_mem hi
      · rw [Function.update_of_ne hic]; exact hi
    · rintro ⟨hne, heE2, hno⟩
      refine ⟨heE2, ?_⟩
      rintro ⟨i, hi⟩; by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi
        rcases mem_insert.mp hi with rfl | hiM
        · exact hne rfl
        · exact hno ⟨i, hiM⟩
      · rw [Function.update_of_ne hic] at hi; exact hno ⟨i, hi⟩
  refine ⟨hV', fun v => ?_⟩
  unfold deg; rw [hGeq]
  by_cases hv : v = x ∨ v = y
  · rw [if_pos hv]
    have hmem : ({x, y} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨hxyG, by rcases hv with rfl | rfl <;> simp⟩
    have hinc : inc ((Grem L M).erase {x, y}) v = (inc (Grem L M) v).erase {x, y} := by
      ext e; simp only [inc, mem_filter, mem_erase]; tauto
    rw [hinc, card_erase_of_mem hmem]
  · rw [if_neg hv]
    have hinc : inc ((Grem L M).erase {x, y}) v = inc (Grem L M) v := by
      ext e; simp only [inc, mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun hEq => by rw [hEq] at h2; simp [not_or.mp hv] at h2, h1⟩, h2⟩⟩
    rw [hinc]; omega

private lemma swap_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV : IsValid L c3 M) {c : Fin 8} {x y z : Fin 12}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyG : ({x, y} : Block) ∈ Grem L M) (hyzM : ({y, z} : Block) ∈ M c)
    (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (M c) x = 0) :
    let M' := Function.update M c (insert ({x, y} : Block) ((M c).erase {y, z}))
    IsValid L c3 M' ∧
      (∑ i : Fin 8, (M' i).card = ∑ i : Fin 8, (M i).card) ∧
      ∀ v : Fin 12, deg (Grem L M') v =
        if v = x then deg (Grem L M) x - 1
        else if v = z then deg (Grem L M) z + 1
        else deg (Grem L M) v := by
  intro M'
  have hxyE2 : ({x, y} : Block) ∈ E2 L := (mem_sdiff.mp hxyG).1
  have hyzE2 : ({y, z} : Block) ∈ E2 L := hV.1 c hyzM
  have hyU : y ∈ Uset (L3 L) c3 c := hV.2.2.2 c {y, z} hyzM (mem_insert_self y _)
  have hxy_notM : ∀ i : Fin 8, ({x, y} : Block) ∉ M i := fun i hi =>
    (mem_sdiff.mp hxyG).2 (mem_biUnion.mpr ⟨i, mem_univ i, hi⟩)
  have hxy_ne_yz : ({x, y} : Block) ≠ {y, z} := fun h => by
    have hm : x ∈ ({y, z} : Block) := h ▸ mem_insert_self x _
    simp [hxy, hxz] at hm
  have hy_only : ∀ e ∈ (M c).erase {y, z}, y ∉ e := fun e he hye => by
    have he' := mem_erase.mp he
    exact disjoint_left.mp (hV.2.1 c e he'.2 {y, z} hyzM he'.1) hye (mem_insert_self y _)
  have hV' : IsValid L c3 M' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · exact hxyE2
        · exact hV.1 i (mem_erase.mp heM).2
      · rw [Function.update_of_ne hi] at he; exact hV.1 i he
    · intro i e₁ h1 e₂ h2 hne; dsimp only [M'] at h1 h2; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at h1 h2
        rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) w).mp hx0 e₂ (mem_erase.mp h2M).2 hw2
          · exact hy_only e₂ h2M hw2
        · rw [disjoint_right]; intro w hw2 hw1; simp only [mem_insert, mem_singleton] at hw2
          rcases hw2 with rfl | rfl
          · exact (deg_matching_eq_zero_iff (hV.2.1 i) w).mp hx0 e₁ (mem_erase.mp h1M).2 hw1
          · exact hy_only e₁ h1M hw1
        · exact hV.2.1 i e₁ (mem_erase.mp h1M).2 e₂ (mem_erase.mp h2M).2 hne
      · rw [Function.update_of_ne hi] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj; dsimp only [M'] at hi hj
      by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi; rw [Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hiM
        · exact hxy_notM j hj
        · exact disjoint_left.mp (hV.2.2.1 i j hij) (mem_erase.mp hiM).2 hj
      · rw [Function.update_of_ne hic] at hi
        by_cases hjc : j = c
        · subst hjc; rw [Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hjM
          · exact hxy_notM i hi
          · exact disjoint_left.mp (hV.2.2.1 i j hij) hi (mem_erase.mp hjM).2
        · rw [Function.update_of_ne hjc] at hj
          exact disjoint_left.mp (hV.2.2.1 i j hij) hi hj
    · intro i e he; dsimp only [M'] at he; by_cases hi : i = c
      · subst hi; rw [Function.update_self] at he
        rcases mem_insert.mp he with rfl | heM
        · intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl; exact hxU; exact hyU
        · exact hV.2.2.2 i e (mem_erase.mp heM).2
      · rw [Function.update_of_ne hi] at he; exact hV.2.2.2 i e he
  have hcard_eq : ∑ i : Fin 8, (M' i).card = ∑ i : Fin 8, (M i).card := by
    refine sum_congr rfl fun i _ => ?_
    dsimp only [M']; by_cases hi : i = c
    · subst hi; rw [Function.update_self, card_insert_of_notMem (fun h => hxy_notM i (mem_erase.mp h).2), card_erase_of_mem hyzM]
      have hpos : 0 < (M i).card := card_pos.mpr ⟨{y, z}, hyzM⟩; omega
    · rw [Function.update_of_ne hi]
  have hyz_notM_other : ∀ i : Fin 8, i ≠ c → ({y, z} : Block) ∉ M i := fun i hi hmem =>
    disjoint_left.mp (hV.2.2.1 i c hi) hmem hyzM
  have hGeq : Grem L M' = insert ({y, z} : Block) ((Grem L M).erase {x, y}) := by
    ext e; simp only [Grem, M', mem_insert, mem_sdiff, mem_erase, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨heE2, hno⟩
      by_cases heyz : e = {y, z}
      · exact Or.inl heyz
      · refine Or.inr ⟨fun hEq => hno ⟨c, by rw [Function.update_self, hEq]; exact mem_insert_self _ _⟩, heE2, ?_⟩
        rintro ⟨i, hi⟩; apply hno; refine ⟨i, ?_⟩
        by_cases hic : i = c
        · subst hic; rw [Function.update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨heyz, hi⟩)
        · rw [Function.update_of_ne hic]; exact hi
    · rintro (rfl | ⟨hne, heE2, hno⟩)
      · refine ⟨hyzE2, ?_⟩
        rintro ⟨i, hi⟩; by_cases hic : i = c
        · subst hic; rw [Function.update_self] at hi
          rcases mem_insert.mp hi with hEq | hiM
          · exact hxy_ne_yz hEq.symm
          · exact (mem_erase.mp hiM).1 rfl
        · rw [Function.update_of_ne hic] at hi; exact hyz_notM_other i hic hi
      · refine ⟨heE2, ?_⟩
        rintro ⟨i, hi⟩; by_cases hic : i = c
        · subst hic; rw [Function.update_self] at hi
          rcases mem_insert.mp hi with rfl | hiM
          · exact hne rfl
          · exact hno ⟨i, (mem_erase.mp hiM).2⟩
        · rw [Function.update_of_ne hic] at hi; exact hno ⟨i, hi⟩
  have hyz_notG : ({y, z} : Block) ∉ (Grem L M).erase {x, y} := fun h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, hyzM⟩)
  refine ⟨hV', hcard_eq, fun v => ?_⟩
  unfold deg; rw [hGeq]
  by_cases hvx : v = x
  · subst hvx
    have hmem : ({v, y} : Block) ∈ inc (Grem L M) v := mem_filter.mpr ⟨hxyG, mem_insert_self v _⟩
    have h1' : inc (insert {y, z} ((Grem L M).erase {v, y})) v = (inc (Grem L M) v).erase {v, y} := by
      ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨h1, h2⟩, hv⟩
        · simp [hxy, hxz] at hv
        · exact ⟨h1, h2, hv⟩
      · rintro ⟨h1, h2, hv⟩; exact ⟨Or.inr ⟨h1, h2⟩, hv⟩
    rw [h1', card_erase_of_mem hmem, if_pos rfl]
  · by_cases hvz : v = z
    · subst hvz
      have h2 : inc (insert {y, v} ((Grem L M).erase {x, y})) v = insert {y, v} (inc (Grem L M) v) := by
        ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, h2⟩, hv⟩; exact Or.inl rfl; exact Or.inr ⟨h2, hv⟩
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
          · rintro ⟨rfl | ⟨h1, h2⟩, hv⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hv⟩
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
          · rintro ⟨rfl | ⟨_, h2⟩, hv⟩; simp [hvy, hvz] at hv; exact ⟨h2, hv⟩
          · rintro ⟨h2, hv⟩; exact ⟨Or.inr ⟨fun h => by rw [h] at hv; simp [hvx, hvy] at hv, h2⟩, hv⟩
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
  have hV4' : IsV4 L c3 M' := ⟨hV', fun v => by rw [hdeg' v]; have := hV4.2 v; split_ifs <;> omega⟩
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

/-- Helper: `Cfree` definition as a top-level `def` (avoiding `whnf` blowup on `let`). -/
private def Cfree (L : Space) (c3 : ↑(L3 L) → Fin 8) (M : Fin 8 → Space) (v : Fin 12) : Finset (Fin 8) :=
  univ.filter fun c => v ∈ Uset (L3 L) c3 c ∧ deg (M c) v = 0

private lemma Cfree_Uset {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space} {v : Fin 12} {c : Fin 8}
    (h : c ∈ Cfree L c3 M v) : v ∈ Uset (L3 L) c3 c := (mem_filter.mp h).2.1

private lemma Cfree_deg0 {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space} {v : Fin 12} {c : Fin 8}
    (h : c ∈ Cfree L c3 M v) : deg (M c) v = 0 := (mem_filter.mp h).2.2

private lemma card_Cfree_eq {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {M : Fin 8 → Space} (hV : IsValid L c3 M) (v : Fin 12) :
    (Cfree L c3 M v).card = deg (Grem L M) v + deg (L3 L) v - 3 := by
  unfold Cfree
  rw [card_free_colors_of_valid hc3 hV v]
  have h1 := deg_Grem_add_sum_M hV v
  have h2 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
  omega

private lemma Cfree_disj_of_Grem {L : Space} {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV4 : IsV4 L c3 M) (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M')
    {x y : Fin 12} (hx4 : deg (Grem L M) x = 4) (hxyG : ({x, y} : Block) ∈ Grem L M) :
    Disjoint (Cfree L c3 M x) (Cfree L c3 M y) := by
  rw [disjoint_left]; intro c hcx hcy
  have hx' := (mem_filter.mp hcx).2; have hy' := (mem_filter.mp hcy).2
  exact no_addable_edge_of_min hV4 hmin hxyG hx4 hx'.1 hy'.1 hx'.2 hy'.2

/-- Move-2 partner of any edge `{y, z} ∈ M c` with `c ∈ Cfree x`, `{x, y} ∈ G'`, `x ∈ T` lies in `H5 L`! -/
private lemma swap_partner_mem_H5 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV4 : IsV4 L c3 M) (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M')
    {c : Fin 8} {x y z : Fin 12} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hxyG : ({x, y} : Block) ∈ Grem L M) (hyzM : ({y, z} : Block) ∈ M c)
    (hx4 : deg (Grem L M) x = 4) (hcx : c ∈ Cfree L c3 M x) :
    z ∈ H5 L ∧ 3 ≤ deg (Grem L M) z := by
  have hx' := (mem_filter.mp hcx).2
  have hz3 := swap_partner_ge_three_of_min hV4 hmin hxy hyz hxz hxyG hyzM hx4 hx'.1 hx'.2
  have hzh1 : 1 ≤ ∑ i : Fin 8, deg (M i) z := by
    have h1 : deg (M c) z = 1 :=
      (deg_matching_eq_one_iff (hV4.1.2.1 c) z).mpr ⟨{y, z}, hyzM, mem_insert_of_mem (mem_singleton_self z)⟩
    have := single_le_sum (f := fun i : Fin 8 => deg (M i) z) (fun _ _ => Nat.zero_le _) (mem_univ c); omega
  refine ⟨mem_filter.mpr ⟨mem_univ z, ?_⟩, hz3⟩
  have := deg_Grem_add_sum_M hV4.1 z
  have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z; omega

/-- No vertex of `P5` (`d₃ = 5, d₂ = 1`) matched in `M` if it touches `G'`; thus every `w ∈ P5` in `N_{G'}(u)` is covered in all of `Cfree u`! -/
private lemma cov_all_Cfree_of_d3_five {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8} {M : Fin 8 → Space}
    (hV4 : IsV4 L c3 M) (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M')
    {u w : Fin 12} (hu4 : deg (Grem L M) u = 4) (huwG : ({u, w} : Block) ∈ Grem L M)
    (hw5 : deg (L3 L) w = 5) :
    (∀ c ∈ Cfree L c3 M u, w ∈ Cset (L3 L) c3 c) ∧
    (∀ u' : Fin 12, ({u', w} : Block) ∈ Grem L M → u' = u) := by
  have hw_d2 : deg (E2 L) w = 1 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 w; omega
  have hwg_pos : 1 ≤ deg (Grem L M) w :=
    card_pos.mpr ⟨{u, w}, mem_filter.mpr ⟨huwG, mem_insert_of_mem (mem_singleton_self w)⟩⟩
  have hwm0 : ∑ i : Fin 8, deg (M i) w = 0 := by have := deg_Grem_add_sum_M hV4.1 w; omega
  have hwg1 : deg (Grem L M) w = 1 := by have := deg_Grem_add_sum_M hV4.1 w; omega
  refine ⟨fun c hc => ?_, fun u' hu'w => ?_⟩
  · by_contra hnot
    have hwU : w ∈ Uset (L3 L) c3 c := mem_sdiff.mpr ⟨mem_univ w, hnot⟩
    have hw0 : deg (M c) w = 0 := by
      have := single_le_sum (f := fun i : Fin 8 => deg (M i) w) (fun _ _ => Nat.zero_le _) (mem_univ c); omega
    have hu' := (mem_filter.mp hc).2
    exact no_addable_edge_of_min hV4 hmin huwG hu4 hu'.1 hwU hu'.2 hw0
  · have hmem1 : ({u, w} : Block) ∈ inc (Grem L M) w := mem_filter.mpr ⟨huwG, mem_insert_of_mem (mem_singleton_self w)⟩
    have hmem2 : ({u', w} : Block) ∈ inc (Grem L M) w := mem_filter.mpr ⟨hu'w, mem_insert_of_mem (mem_singleton_self w)⟩
    have heq : ({u', w} : Block) = {u, w} := by
      obtain ⟨e0, he0⟩ := card_eq_one.mp hwg1
      exact (mem_singleton.mp (he0 ▸ hmem2)).trans (mem_singleton.mp (he0 ▸ hmem1)).symm
    have hu'_ne_w : u' ≠ w := by
      have h2 := (mem_filter.mp (mem_sdiff.mp hu'w).1).2
      intro h; subst h; simp at h2
    have hm : u' ∈ ({u, w} : Block) := heq ▸ mem_insert_self u' _
    simp only [mem_insert, mem_singleton] at hm
    exact hm.resolve_right hu'_ne_w

/-- Exact `S_A` size-6 kill for `C4 v0 in BA` in `(0, 1, 4)` (zero case splits: `32 + 2k > 30`). -/
private lemma kill_SA_size6_014 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    {M : Fin 8 → Space} (hV4 : IsV4 L c3 M)
    (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M')
    {v0 a2 b1 b2 : Fin 12} (hv0_ne_a2 : v0 ≠ a2) (hb1_ne_b2 : b1 ≠ b2)
    (hv0_4 : deg (Grem L M) v0 = 4) (ha2_4 : deg (Grem L M) a2 = 4)
    (hb1_4 : deg (Grem L M) b1 = 4) (hb2_4 : deg (Grem L M) b2 = 4)
    (hv0_d3 : deg (L3 L) v0 = 2) (ha2_d3 : deg (L3 L) a2 = 3)
    (hb1_d3 : deg (L3 L) b1 = 3) (hb2_d3 : deg (L3 L) b2 = 3)
    (hG_01 : ({v0, b1} : Block) ∈ Grem L M) (hG_02 : ({v0, b2} : Block) ∈ Grem L M)
    (hG_a1 : ({a2, b1} : Block) ∈ Grem L M) (hG_a2 : ({a2, b2} : Block) ∈ Grem L M)
    (hsub_v0 : ∀ w : Fin 12, w ≠ b1 → w ≠ b2 → ({v0, w} : Block) ∈ Grem L M → deg (L3 L) w = 5)
    (hsub_a2 : ∀ w : Fin 12, w ≠ b1 → w ≠ b2 → ({a2, w} : Block) ∈ Grem L M → deg (L3 L) w = 5) :
    False := by
  set Acol := Cfree L c3 M a2
  set C0 := Cfree L c3 M v0
  have hA4 : Acol.card = 4 := by rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 a2, ha2_4, ha2_d3]
  have hC0_3 : C0.card = 3 := by rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 v0, hv0_4, hv0_d3]
  have hB1_4 : (Cfree L c3 M b1).card = 4 := by rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 b1, hb1_4, hb1_d3]
  have hB2_4 : (Cfree L c3 M b2).card = 4 := by rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 b2, hb2_4, hb2_d3]
  have hdisj_a1 := Cfree_disj_of_Grem hV4 hmin ha2_4 hG_a1
  have hdisj_01 := Cfree_disj_of_Grem hV4 hmin hv0_4 hG_01
  have hdisj_a2 := Cfree_disj_of_Grem hV4 hmin ha2_4 hG_a2
  have hA_comp : Acol = univ \ Cfree L c3 M b1 := by
    apply eq_of_subset_of_card_le (fun c hc => mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisj_a1 hc⟩)
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB1_4, hA4]
  have hC0_sub_A : C0 ⊆ Acol := fun c hc => hA_comp.symm ▸ mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp hdisj_01 hc⟩
  have hrem1 : (Acol \ C0).card = 1 := by rw [card_sdiff_of_subset hC0_sub_A, hA4, hC0_3]
  obtain ⟨cstar, hcstar_f⟩ := card_eq_one.mp hrem1
  have hcstar_mem : cstar ∈ Acol \ C0 := hcstar_f.symm ▸ mem_singleton_self cstar
  have hcstar_A : cstar ∈ Acol := (mem_sdiff.mp hcstar_mem).1
  have hcstar_not0 : cstar ∉ C0 := (mem_sdiff.mp hcstar_mem).2
  have hA_split : Acol = insert cstar C0 := by
    apply (eq_of_subset_of_card_le (insert_subset hcstar_A hC0_sub_A) _).symm
    rw [card_insert_of_notMem hcstar_not0, hC0_3, hA4]
  -- Extract the 2 P5-neighbors of v0 and 2 P5-neighbors of a2 (all 4 distinct!).
  set W0 := (univ.filter fun w : Fin 12 => w ≠ v0 ∧ ({v0, w} : Block) ∈ Grem L M) \ {b1, b2}
  set Wa := (univ.filter fun w : Fin 12 => w ≠ a2 ∧ ({a2, w} : Block) ∈ Grem L M) \ {b1, b2}
  have hG_nbr_card : ∀ u : Fin 12, (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ Grem L M).card = deg (Grem L M) u := fun u => by
    have heq : (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ Grem L M) =
        univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c := by
      ext w; simp only [Grem, mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and, not_exists]
    rw [heq, card_Grem_nbrs]
  have hb12_in_0 : ({b1, b2} : Block) ⊆ univ.filter (fun w => w ≠ v0 ∧ ({v0, w} : Block) ∈ Grem L M) := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · have h2 := (mem_filter.mp (mem_sdiff.mp hG_01).1).2
      exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, hG_01⟩
    · have h2 := (mem_filter.mp (mem_sdiff.mp hG_02).1).2
      exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, hG_02⟩
  have hb12_in_a : ({b1, b2} : Block) ⊆ univ.filter (fun w => w ≠ a2 ∧ ({a2, w} : Block) ∈ Grem L M) := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · have h2 := (mem_filter.mp (mem_sdiff.mp hG_a1).1).2
      exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, hG_a1⟩
    · have h2 := (mem_filter.mp (mem_sdiff.mp hG_a2).1).2
      exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, hG_a2⟩
  have hW0_card : W0.card = 2 := by
    rw [card_sdiff_of_subset hb12_in_0, hG_nbr_card v0, hv0_4, card_pair hb1_ne_b2]
  have hWa_card : Wa.card = 2 := by
    rw [card_sdiff_of_subset hb12_in_a, hG_nbr_card a2, ha2_4, card_pair hb1_ne_b2]
  have hW0_d3 : ∀ w ∈ W0, deg (L3 L) w = 5 := fun w hw => by
    have h1 := mem_sdiff.mp hw; have hne : w ≠ b1 ∧ w ≠ b2 := by simpa [mem_insert, mem_singleton, not_or] using h1.2
    exact hsub_v0 w hne.1 hne.2 (mem_filter.mp h1.1).2.2
  have hWa_d3 : ∀ w ∈ Wa, deg (L3 L) w = 5 := fun w hw => by
    have h1 := mem_sdiff.mp hw; have hne : w ≠ b1 ∧ w ≠ b2 := by simpa [mem_insert, mem_singleton, not_or] using h1.2
    exact hsub_a2 w hne.1 hne.2 (mem_filter.mp h1.1).2.2
  have hdisj_W : Disjoint W0 Wa := by
    rw [disjoint_left]; intro w h0 ha
    have huniq := (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hv0_4
      (mem_filter.mp (mem_sdiff.mp h0).1).2.2 (hW0_d3 w h0)).2 a2 (mem_filter.mp (mem_sdiff.mp ha).1).2.2
    exact hv0_ne_a2 huniq.symm
  have hdisj_B_W0 : Disjoint ({b1, b2} : Block) W0 := disjoint_sdiff_self_right
  have hdisj_B_Wa : Disjoint ({b1, b2} : Block) Wa := disjoint_sdiff_self_right
  set S : Block := {b1, b2} ∪ W0 ∪ Wa
  have hS_card : S.card = 6 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_B_Wa, hdisj_W⟩),
      card_union_of_disjoint hdisj_B_W0, card_pair hb1_ne_b2, hW0_card, hWa_card]
  -- Count covered vertices of S in C0 (3 colors) and cstar:
  -- Every w ∈ W0 is covered in all of C0; every w ∈ Wa is covered in all of Acol = insert cstar C0!
  have hW0_cov : ∀ w ∈ W0, ∀ c ∈ C0, w ∈ Cset (L3 L) c3 c := fun w hw c hc =>
    (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hv0_4
      (mem_filter.mp (mem_sdiff.mp hw).1).2.2 (hW0_d3 w hw)).1 c hc
  have hWa_cov : ∀ w ∈ Wa, ∀ c ∈ Acol, w ∈ Cset (L3 L) c3 c := fun w hw c hc =>
    (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin ha2_4
      (mem_filter.mp (mem_sdiff.mp hw).1).2.2 (hWa_d3 w hw)).1 c hc
  -- For b ∈ {b1, b2}: b is covered in exactly 3 colors of Acol (since d3(b) = 3 and Cfree b is disjoint from Acol,
  -- wait: Cfree b1 = Cfree b2 = univ \ Acol, so b is covered in 0 colors of Cfree b ⇒ all 3 covered colors lie in Acol!).
  have hb_cov_A : ∀ b, b ∈ ({b1, b2} : Block) → (Acol.filter fun c => b ∈ Cset (L3 L) c3 c).card = 3 := fun b hb => by
    have hbd3 : deg (L3 L) b = 3 := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exact hb1_d3; exact hb2_d3
    have hbC : (Cfree L c3 M b).card = 4 := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exact hB1_4; exact hB2_4
    have hdisj_b : Disjoint Acol (Cfree L c3 M b) := by
      simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exact hdisj_a1; exact hdisj_a2
    have hsub_cov : (univ.filter fun c : Fin 8 => b ∈ Cset (L3 L) c3 c) ⊆ Acol := fun c hc => by
      have hcC : b ∈ Cset (L3 L) c3 c := (mem_filter.mp hc).2
      have hnot_Cb : c ∉ Cfree L c3 M b := fun hcb => (mem_sdiff.mp (mem_filter.mp hcb).2.1).2 hcC
      have hcomp_b : Acol = univ \ Cfree L c3 M b := by
        apply eq_of_subset_of_card_le (fun x hx => mem_sdiff.mpr ⟨mem_univ x, disjoint_left.mp hdisj_b hx⟩)
        rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hbC, hA4]
      exact hcomp_b.symm ▸ mem_sdiff.mpr ⟨mem_univ c, hnot_Cb⟩
    have heq : Acol.filter (fun c => b ∈ Cset (L3 L) c3 c) = univ.filter (fun c : Fin 8 => b ∈ Cset (L3 L) c3 c) := by
      ext c; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hsub_cov (mem_filter.mpr ⟨mem_univ c, h⟩), h⟩⟩
    rw [heq, card_covered_colors_eq_deg hc3 b, hbd3]
  -- Let k1, k2 ∈ {0, 1} indicate whether b1, b2 are NOT covered in cstar (so covered in 2+k_i colors of C0, and 1-k_i in cstar).
  set k1 := if b1 ∈ Cset (L3 L) c3 cstar then 0 else 1
  set k2 := if b2 ∈ Cset (L3 L) c3 cstar then 0 else 1
  have hb1_C0 : (C0.filter fun c => b1 ∈ Cset (L3 L) c3 c).card = 2 + k1 := by
    have h3 := hb_cov_A b1 (mem_insert_self b1 _)
    rw [hA_split, filter_insert] at h3
    dsimp only [k1]; split_ifs at h3 ⊢ with h
    · rw [card_insert_of_notMem (fun hm => hcstar_not0 (mem_filter.mp hm).1)] at h3; omega
    · omega
  have hb2_C0 : (C0.filter fun c => b2 ∈ Cset (L3 L) c3 c).card = 2 + k2 := by
    have h3 := hb_cov_A b2 (mem_insert_of_mem (mem_singleton_self b2))
    rw [hA_split, filter_insert] at h3
    dsimp only [k2]; split_ifs at h3 ⊢ with h
    · rw [card_insert_of_notMem (fun hm => hcstar_not0 (mem_filter.mp hm).1)] at h3; omega
    · omega
  -- Sum of m_c(S) over C0 is 3*4 + (2+k1) + (2+k2) = 16 + k1 + k2!
  have hsum_C0 : ∑ c ∈ C0, (S ∩ Cset (L3 L) c3 c).card = 16 + k1 + k2 := by
    have hswap : ∑ c ∈ C0, (S ∩ Cset (L3 L) c3 c).card = ∑ w ∈ S, (C0.filter fun c => w ∈ Cset (L3 L) c3 c).card := by
      simp only [card_eq_sum_ones, sum_filter]
      trans ∑ c ∈ C0, ∑ w ∈ S, if w ∈ Cset (L3 L) c3 c then 1 else 0
      · refine sum_congr rfl fun c _ => ?_
        rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl); ext w; simp [mem_inter]
      · rw [sum_comm]
    rw [hswap]
    dsimp only [S]
    rw [sum_union (disjoint_union_left.mpr ⟨hdisj_B_Wa, hdisj_W⟩), sum_union hdisj_B_W0,
      sum_pair hb1_ne_b2, hb1_C0, hb2_C0]
    have hW0_sum : ∑ w ∈ W0, (C0.filter fun c => w ∈ Cset (L3 L) c3 c).card = 6 := by
      have hpt : ∀ w ∈ W0, (C0.filter fun c => w ∈ Cset (L3 L) c3 c).card = 3 := fun w hw => by
        rw [filter_true_of_mem (fun c hc => hW0_cov w hw c hc), hC0_3]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hW0_card]
    have hWa_sum : ∑ w ∈ Wa, (C0.filter fun c => w ∈ Cset (L3 L) c3 c).card = 6 := by
      have hpt : ∀ w ∈ Wa, (C0.filter fun c => w ∈ Cset (L3 L) c3 c).card = 3 := fun w hw => by
        rw [filter_true_of_mem (fun c hc => hWa_cov w hw c (hC0_sub_A hc)), hC0_3]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hWa_card]
    omega
  -- On cstar: m_{cstar}(S) ≥ 4 - k1 - k2!
  have hm_cstar : 4 - k1 - k2 ≤ (S ∩ Cset (L3 L) c3 cstar).card := by
    have hsub : (({b1, b2} : Block).filter fun b => b ∈ Cset (L3 L) c3 cstar) ∪ Wa ⊆ S ∩ Cset (L3 L) c3 cstar := by
      intro w hw; rcases mem_union.mp hw with h1 | h2
      · have h1' := mem_filter.mp h1
        exact mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ h1'.1), h1'.2⟩
      · exact mem_inter.mpr ⟨mem_union_right _ h2, hWa_cov w h2 cstar hcstar_A⟩
    have hdisj_sub : Disjoint (({b1, b2} : Block).filter fun b => b ∈ Cset (L3 L) c3 cstar) Wa :=
      hdisj_B_Wa.mono_left (filter_subset _ _)
    have hcard_b : (({b1, b2} : Block).filter fun b => b ∈ Cset (L3 L) c3 cstar).card = (1 - k1) + (1 - k2) := by
      rw [filter_insert, filter_singleton]
      dsimp only [k1, k2]; split_ifs <;> simp [hb1_ne_b2]
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj_sub, hcard_b, hWa_card] at hle
    dsimp only [k1, k2] at hle ⊢; split_ifs at hle ⊢ <;> omega
  let ps : Fin 8 → ℕ := fun c =>
    ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ S).card * ((A.1 ∩ S).card - 1)
  have hps_le30 : ∑ c ∈ Acol, ps c ≤ 30 := by
    have := sum_colors_pairs_le hlin (c3 := c3) Acol S; rw [hS_card] at this; exact this
  rw [hA_split, sum_insert hcstar_not0] at hps_le30
  have h4_C0 : 4 * ∑ c ∈ C0, (S ∩ Cset (L3 L) c3 c).card ≤ (∑ c ∈ C0, ps c) + 36 := by
    rw [mul_sum]
    calc ∑ c ∈ C0, 4 * (S ∩ Cset (L3 L) c3 c).card
        ≤ ∑ c ∈ C0, (ps c + 12) := sum_le_sum fun c _ => (color_pairs_linear_lb hle3 hc3 hpair c S).2.1
      _ = (∑ c ∈ C0, ps c) + 36 := by rw [sum_add_distrib, sum_const, smul_eq_mul, hC0_3]
  have h2_cstar : 2 * (S ∩ Cset (L3 L) c3 cstar).card ≤ ps cstar + 4 :=
    (color_pairs_linear_lb hle3 hc3 hpair cstar S).2.2
  dsimp only [k1, k2] at hsum_C0 hm_cstar
  split_ifs at hsum_C0 hm_cstar <;> omega

/-- Exact `S_5` size-5 pair-8 kill: `|S| = 5`, `C = {c1, c2, c3, c4}` (size 4),
    `m_{c1}, m_{c2} ≥ 3`, `m_{c3} = m_{c4} = 5`, and `|F| ≥ 1` `E2`-edge inside `S` gives `22 > 20`! -/
private lemma kill_S5_pair8 {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (S : Block) (hS5 : S.card = 5)
    (C : Finset (Fin 8)) (hC4 : C.card = 4)
    (c1 c2 : Fin 8) (hc1 : c1 ∈ C) (hc2 : c2 ∈ C) (hc12 : c1 ≠ c2)
    (hm1 : 3 ≤ (S ∩ Cset (L3 L) c3 c1).card)
    (hm2 : 3 ≤ (S ∩ Cset (L3 L) c3 c2).card)
    (hm34 : ∀ c ∈ (C.erase c1).erase c2, (S ∩ Cset (L3 L) c3 c).card = 5)
    (e0 : Block) (he0E2 : e0 ∈ E2 L) (he0S : e0 ⊆ S) : False := by
  let ps : Fin 8 → ℕ := fun c =>
    ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ S).card * ((A.1 ∩ S).card - 1)
  have hle20 : (∑ c ∈ C, ps c) + 2 ≤ 20 := by
    have := sum_colors_pairs_add_E2_le hlin (c3 := c3) C S {e0}
      (singleton_subset_iff.mpr he0E2) (fun e he => (mem_singleton.mp he) ▸ he0S)
    rw [hS5, card_singleton] at this; exact this
  set C34 := (C.erase c1).erase c2
  have hC34_card : C34.card = 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hc12.symm, hc2⟩), card_erase_of_mem hc1, hC4]
  have hC_split : C = insert c1 (insert c2 C34) := by
    rw [insert_erase (mem_erase.mpr ⟨hc12.symm, hc2⟩), insert_erase hc1]
  have hps_split : ∑ c ∈ C, ps c = ps c1 + ps c2 + ∑ c ∈ C34, ps c := by
    conv_lhs => rw [hC_split]
    rw [sum_insert (by simp [C34, hc12]), sum_insert (notMem_erase c2 _), add_assoc]
  have hp1 : 2 ≤ ps c1 := by have := (color_pairs_linear_lb hle3 hc3 hpair c1 S).2.2; dsimp only [ps]; omega
  have hp2 : 2 ≤ ps c2 := by have := (color_pairs_linear_lb hle3 hc3 hpair c2 S).2.2; dsimp only [ps]; omega
  have hp34 : 16 ≤ ∑ c ∈ C34, ps c := by
    calc 16 = ∑ _c ∈ C34, 8 := by rw [sum_const, smul_eq_mul, hC34_card]
      _ ≤ ∑ c ∈ C34, ps c := sum_le_sum fun c hc => by
          have := (color_pairs_linear_lb hle3 hc3 hpair c S).2.1
          rw [hm34 c hc] at this; dsimp only [ps]; omega
  omega

set_option maxHeartbeats 1200000 in
/-- Stage 2 `T`-acyclicity for all `H2` profiles (`∀ v, 2 ≤ d₃(v)`, `1 ≤ n₂ ≤ 2`, `3 ≤ |H₅| ≤ 5`). -/
private lemma forest_tight_H2 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL3_16 : (L3 L).card = 16)
    {c3 : ↑(L3 L) → Fin 8}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hpair : ∀ i : Fin 8, ((L3 L).attach.filter fun A => c3 A = i).card = 2)
    (hge2 : ∀ v : Fin 12, 2 ≤ deg (L3 L) v)
    (hn2_pos : 1 ≤ (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card)
    (hn2_le2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card ≤ 2)
    (hH5_le5 : (H5 L).card ≤ 5)
    (h5_imp_n2_1 : (H5 L).card = 5 → (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1)
    {M : Fin 8 → Space} (hV4 : IsV4 L c3 M)
    (hmin : ∀ M', IsV4 L c3 M' → scoreT L M ≤ scoreT L M') :
    ∀ B0 : Block, B0 ⊆ univ.filter (fun v => deg (Grem L M) v = 4) → B0.Nonempty →
      ∃ x ∈ B0, ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B0).card ≤ 1 := by
  intro B0 hB0T hB0ne
  by_contra hno0; push Not at hno0
  set T := univ.filter fun v : Fin 12 => deg (Grem L M) v = 4
  -- Maximize |B| over all non-empty 2-cores B ⊆ T!
  set Cores := T.powerset.filter fun B => B.Nonempty ∧ ∀ x ∈ B, 2 ≤ ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card
  have hB0_core : B0 ∈ Cores := mem_filter.mpr ⟨mem_powerset.mpr hB0T, hB0ne, hno0⟩
  obtain ⟨B, hB_core, hB_max⟩ := exists_max_image Cores Finset.card ⟨B0, hB0_core⟩
  have hBT : B ⊆ T := mem_powerset.mp (mem_filter.mp hB_core).1
  have hBne : B.Nonempty := (mem_filter.mp hB_core).2.1
  have hBdeg : ∀ x ∈ B, 2 ≤ ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B).card := (mem_filter.mp hB_core).2.2
  have hT_H5 : T ⊆ H5 L := fun v hvT => by
    have hv4 : deg (Grem L M) v = 4 := (mem_filter.mp hvT).2
    have := deg_Grem_add_sum_M hV4.1 v
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v
    exact mem_filter.mpr ⟨mem_univ v, by omega⟩
  have hB_H5 : B ⊆ H5 L := subset_trans hBT hT_H5
  have hCfree_card : ∀ v ∈ B, (Cfree L c3 M v).card = deg (L3 L) v + 1 := fun v hvB => by
    have hv4 : deg (Grem L M) v = 4 := (mem_filter.mp (hBT hvB)).2
    rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 v, hv4]; have := hge2 v; omega
  have hB_disj : ∀ x ∈ B, ∀ y ∈ B, ({x, y} : Block) ∈ Grem L M → Disjoint (Cfree L c3 M x) (Cfree L c3 M y) :=
    fun x hxB _ _ hxyG => Cfree_disj_of_Grem hV4 hmin (mem_filter.mp (hBT hxB)).2 hxyG
  have hB_nbrs : ∀ x ∈ B, 2 ≤ (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card := fun x hxB => by
    have hsub : ((Grem L M).filter fun e => x ∈ e ∧ e ⊆ B) ⊆
        (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).image (fun y => ({x, y} : Block)) := fun e he => by
      have he' := mem_filter.mp he
      obtain ⟨y, hyx, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp he'.1).1).2 he'.2.1
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨he'.2.2 (mem_insert_of_mem (mem_singleton_self y)), hyx, he'.1⟩, rfl⟩
    exact (hBdeg x hxB).trans ((card_le_card hsub).trans card_image_le)
  -- Maximality: no vertex w ∈ T \ B has ≥ 2 neighbors in B!
  have hB_maximal : ∀ w ∈ T, w ∉ B → (B.filter fun u => ({w, u} : Block) ∈ Grem L M).card ≤ 1 := by
    intro w hwT hwB
    by_contra hgt
    have hw_deg : 2 ≤ ((Grem L M).filter fun e => w ∈ e ∧ e ⊆ insert w B).card := by
      have himg : (B.filter fun u => ({w, u} : Block) ∈ Grem L M).image (fun u => ({w, u} : Block)) ⊆
          (Grem L M).filter (fun e => w ∈ e ∧ e ⊆ insert w B) := fun e he => by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp he; have hu' := mem_filter.mp hu
        refine mem_filter.mpr ⟨hu'.2, mem_insert_self w _, fun z hz => ?_⟩
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        · exact mem_insert_self z B
        · exact mem_insert_of_mem hu'.1
      have hinj : Set.InjOn (fun u => ({w, u} : Block)) ↑(B.filter fun u => ({w, u} : Block) ∈ Grem L M) := by
        intro u₁ h1 u₂ h2 heq; dsimp only at heq
        have h1ne : u₁ ≠ w := fun h => hwB (h ▸ (mem_filter.mp (mem_coe.mp h1)).1)
        have hm : u₁ ∈ ({w, u₂} : Block) := heq ▸ mem_insert_of_mem (mem_singleton_self u₁)
        simp only [mem_insert, mem_singleton] at hm; exact hm.resolve_left h1ne
      have hcard := card_le_card himg
      rw [card_image_of_injOn hinj] at hcard; omega
    have hins_core : insert w B ∈ Cores := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hwT hBT), ⟨w, mem_insert_self w B⟩, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hxB
      · exact hw_deg
      · exact (hBdeg x hxB).trans (card_le_card fun e he => by
          have he' := mem_filter.mp he
          exact mem_filter.mpr ⟨he'.1, he'.2.1, subset_trans he'.2.2 (subset_insert w B)⟩)
    have hle := hB_max (insert w B) hins_core
    rw [card_insert_of_notMem hwB] at hle; omega
  -- No triangle in B (since n2 ≤ 2 ⇒ 3 + 3 + 4 = 10 > 8)!
  have hno_tri : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a ≠ b → a ≠ c → b ≠ c →
      ({a, b} : Block) ∈ Grem L M → ({a, c} : Block) ∈ Grem L M → ({b, c} : Block) ∈ Grem L M → False := by
    intro a ha b hb c hc hab hac hbc h1 h2 h3
    have hd12 := hB_disj a ha b hb h1
    have hd13 := hB_disj a ha c hc h2
    have hd23 := hB_disj b hb c hc h3
    have hsum_le8 : (Cfree L c3 M a).card + (Cfree L c3 M b).card + (Cfree L c3 M c).card ≤ 8 := by
      have hu1 := card_union_of_disjoint hd12
      have hd123 : Disjoint (Cfree L c3 M a ∪ Cfree L c3 M b) (Cfree L c3 M c) := disjoint_union_left.mpr ⟨hd13, hd23⟩
      have hu2 : (Cfree L c3 M a ∪ Cfree L c3 M b ∪ Cfree L c3 M c).card =
          (Cfree L c3 M a).card + (Cfree L c3 M b).card + (Cfree L c3 M c).card := by
        rw [card_union_of_disjoint hd123, hu1]
      rw [← hu2]; exact (card_le_card (subset_univ _)).trans_eq (by rw [card_univ, Fintype.card_fin])
    have hca := hCfree_card a ha; have hcb := hCfree_card b hb; have hcc := hCfree_card c hc
    have hda := hge2 a; have hdb := hge2 b; have hdc := hge2 c
    omega
  -- Therefore |B| ≥ 4!
  have hBge3 : 3 ≤ B.card := by
    obtain ⟨x, hxB⟩ := hBne
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp
      (by have := hB_nbrs x hxB; omega : 1 < (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card)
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
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp
      (by have := hB_nbrs x hxB; omega : 1 < (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card)
    have hy' := mem_filter.mp hy; have hz' := mem_filter.mp hz
    have hBeq : B = {x, y, z} := (eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact hxB; exact hy'.1; exact hz'.1)
      (by rw [card_insert_of_notMem (by simp [hy'.2.1.symm, hz'.2.1.symm]), card_pair hyz, hB3])).symm
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp
      (by have := hB_nbrs y hy'.1; omega : 1 < (B.filter fun w => w ≠ y ∧ ({y, w} : Block) ∈ Grem L M).card)
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have hz_nbr : ({y, z} : Block) ∈ Grem L M := by
      have h1 := hu'.1; have h2 := hv'.1
      rw [hBeq, mem_insert, mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · rcases h2 with rfl | rfl | rfl; exact (huv rfl).elim; exact (hv'.2.1 rfl).elim; exact hv'.2.2
      · exact (hu'.2.1 rfl).elim
      · exact hu'.2.2
    exact hno_tri x hxB y hy'.1 z hz'.1 hy'.2.1.symm hz'.2.1.symm hyz hy'.2.2 hz'.2.2 hz_nbr
  -- Reusable helper: if v0 ∈ B has d3 = 2 and has a unique non-neighbor a2 in H5 (with all other vertices of H5 in N_G'(v0) ∩ B),
  -- and some b ∈ N_G'(v0) ∩ B has d3 = 3, then v0 is matched in ≥ 2 colors of Cfree b to a2 ⇒ contradiction!
  have hkill_unique_opp : ∀ (v0 a2 b1 : Fin 12), v0 ∈ B → b1 ∈ B → a2 ∈ H5 L →
      v0 ≠ a2 → v0 ≠ b1 → deg (L3 L) v0 = 2 → deg (L3 L) b1 = 3 →
      ({v0, b1} : Block) ∈ Grem L M →
      (∀ z ∈ H5 L, z ≠ v0 → z ≠ a2 → ({v0, z} : Block) ∈ Grem L M) → False := by
    intro v0 a2 b1 hv0B hb1B _ hv0a hv0b hv0_d3 hb1_d3 hG01 hall_nbr
    set Bcol := Cfree L c3 M b1
    have hBcol4 : Bcol.card = 4 := by rw [hCfree_card b1 hb1B, hb1_d3]
    have hdisj := hB_disj v0 hv0B b1 hb1B hG01
    set Mv0 := Bcol.filter fun c => deg (M c) v0 = 1
    have hMv0_ge2 : 2 ≤ Mv0.card := by
      have hsub : Bcol ⊆ Mv0 ∪ (univ.filter fun c : Fin 8 => v0 ∈ Cset (L3 L) c3 c) := fun c hcB => by
        by_cases hC : v0 ∈ Cset (L3 L) c3 c
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hC⟩)
        · apply mem_union_left
          have hv0U : v0 ∈ Uset (L3 L) c3 c := mem_sdiff.mpr ⟨mem_univ v0, hC⟩
          have hne0 : deg (M c) v0 ≠ 0 := fun h0 =>
            disjoint_right.mp hdisj hcB (mem_filter.mpr ⟨mem_univ c, hv0U, h0⟩)
          have hle1 := deg_matching_le_one (hV4.1.2.1 c) v0
          exact mem_filter.mpr ⟨hcB, by omega⟩
      have hcov2 : (univ.filter fun c : Fin 8 => v0 ∈ Cset (L3 L) c3 c).card = 2 := by
        rw [card_covered_colors_eq_deg hc3 v0, hv0_d3]
      have := (card_le_card hsub).trans (card_union_le _ _); omega
    have hall_a2 : ∀ c ∈ Mv0, ({v0, a2} : Block) ∈ M c := fun c hc => by
      have hc' := mem_filter.mp hc
      obtain ⟨e, heM, hv0e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) v0).mp hc'.2
      obtain ⟨z, hzv0, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 hv0e
      have hzb1 : z ≠ b1 := fun h => by
        subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (mem_filter.mp hc'.1).2.2 {v0, z} heM
          (mem_insert_of_mem (mem_singleton_self z))
      have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hv0b.symm hzv0.symm hzb1.symm
        (by rw [pair_comm]; exact hG01) heM (mem_filter.mp (hBT hb1B)).2 hc'.1).1
      by_cases hza2 : z = a2
      · exact hza2 ▸ heM
      · exfalso
        have hGz := hall_nbr z hzH5 hzv0 hza2
        exact (mem_sdiff.mp hGz).2 (mem_biUnion.mpr ⟨c, mem_univ c, heM⟩)
    obtain ⟨cA, hcA, cB, hcB, hcAB⟩ := one_lt_card.mp (by omega : 1 < Mv0.card)
    exact disjoint_left.mp (hV4.1.2.2.1 cA cB hcAB) (hall_a2 cA hcA) (hall_a2 cB hcB)
  -- Split by |H5 L| = 4 vs |H5 L| = 5!
  have hH5_ge4 : 4 ≤ (H5 L).card := hBge4.trans (card_le_card hB_H5)
  by_cases hH5_4 : (H5 L).card = 4
  · -- Case |H5| = 4: B = H5 is a 4-cycle containing v0 (d3 = 2) and at least two d3 = 3 vertices!
    have hBeq_H5 : B = H5 L := eq_of_subset_of_card_le hB_H5 (by omega)
    have hB4 : B.card = 4 := by rw [hBeq_H5, hH5_4]
    obtain ⟨v0, hv0f⟩ := card_pos.mp (by omega : 0 < (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card)
    have hv0_d3 : deg (L3 L) v0 = 2 := (mem_filter.mp hv0f).2
    have hv0B : v0 ∈ B := hBeq_H5.symm ▸ mem_filter.mpr ⟨mem_univ v0, by omega⟩
    obtain ⟨b1, hb1f, b2, hb2f, hb12⟩ := one_lt_card.mp
      (by have := hB_nbrs v0 hv0B; omega : 1 < (B.filter fun y => y ≠ v0 ∧ ({v0, y} : Block) ∈ Grem L M).card)
    have hb1' := mem_filter.mp hb1f; have hb2' := mem_filter.mp hb2f
    have hBrem : (B \ {v0, b1, b2}).card = 1 := by
      have hsub : ({v0, b1, b2} : Block) ⊆ B := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hv0B; exact hb1'.1; exact hb2'.1
      rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hb1'.2.1.symm, hb2'.2.1.symm]), card_pair hb12, hB4]
    obtain ⟨a2, ha2f⟩ := card_eq_one.mp hBrem
    have ha2_mem : a2 ∈ B \ {v0, b1, b2} := ha2f.symm ▸ mem_singleton_self a2
    have ha2B : a2 ∈ B := (mem_sdiff.mp ha2_mem).1
    have ha2_ne : a2 ≠ v0 ∧ a2 ≠ b1 ∧ a2 ≠ b2 := by simpa [mem_insert, mem_singleton, not_or] using (mem_sdiff.mp ha2_mem).2
    have hB_eq : B = {v0, a2, b1, b2} := by
      apply (eq_of_subset_of_card_le (fun w hw => by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl; exact hv0B; exact ha2B; exact hb1'.1; exact hb2'.1) _).symm
      rw [card_insert_of_notMem (by simp [ha2_ne.1.symm, hb1'.2.1.symm, hb2'.2.1.symm]),
        card_insert_of_notMem (by simp [ha2_ne.2.1, ha2_ne.2.2]), card_pair hb12, hB4]
    have hall_nbr : ∀ z ∈ H5 L, z ≠ v0 → z ≠ a2 → ({v0, z} : Block) ∈ Grem L M := fun z hz hzv hza => by
      rw [← hBeq_H5, hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (hzv rfl).elim
      · exact (hza rfl).elim
      · exact hb1'.2.2
      · exact hb2'.2.2
    -- Since n2 ≤ 2 and v0 already has d3 = 2, at least one of b1, b2 has d3 = 3!
    have hex_b3 : deg (L3 L) b1 = 3 ∨ deg (L3 L) b2 = 3 := by
      by_contra hno; push Not at hno
      have hb1_2 : deg (L3 L) b1 = 2 := by have := hge2 b1; have := (mem_filter.mp (hB_H5 hb1'.1)).2; omega
      have hb2_2 : deg (L3 L) b2 = 2 := by have := hge2 b2; have := (mem_filter.mp (hB_H5 hb2'.1)).2; omega
      have hsub : ({v0, b1, b2} : Block) ⊆ univ.filter (fun v => deg (L3 L) v = 2) := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by assumption⟩
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hb1'.2.1.symm, hb2'.2.1.symm]), card_pair hb12] at h3; omega
    rcases hex_b3 with hb1_3 | hb2_3
    · exact hkill_unique_opp v0 a2 b1 hv0B hb1'.1 (hB_H5 ha2B) ha2_ne.1.symm hb1'.2.1.symm hv0_d3 hb1_3 hb1'.2.2 hall_nbr
    · exact hkill_unique_opp v0 a2 b2 hv0B hb2'.1 (hB_H5 ha2B) ha2_ne.1.symm hb2'.2.1.symm hv0_d3 hb2_3 hb2'.2.2 hall_nbr
  -- Remaining case: |H5 L| = 5 ⇒ profile (0, 1, 4) with n2 = 1, n3 = 4, n4 = 1, n5 = 6!
  have hH5_5 : (H5 L).card = 5 := by omega
  have hn2_1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1 := h5_imp_n2_1 hH5_5
  obtain ⟨v0, hv0f⟩ := card_eq_one.mp hn2_1
  have hv0m : v0 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := hv0f.symm ▸ mem_singleton_self v0
  have hv0_d3 : deg (L3 L) v0 = 2 := (mem_filter.mp hv0m).2
  have hv0_H5 : v0 ∈ H5 L := mem_filter.mpr ⟨mem_univ v0, by omega⟩
  have hd3_H5_ne : ∀ w ∈ H5 L, w ≠ v0 → deg (L3 L) w = 3 := fun w hw hne => by
    have h2 := hge2 w; have hle := (mem_filter.mp hw).2
    have hne2 : deg (L3 L) w ≠ 2 := fun h => hne (mem_singleton.mp (hv0f ▸ mem_filter.mpr ⟨mem_univ w, h⟩))
    omega
  -- Compute n4 = 1, n5 = 6 from ∑_{v} d3(v) = 3 * 16 = 48!
  have hsum_d3_48 : ∑ v : Fin 12, deg (L3 L) v = 48 := by
    have h1 : ∑ v : Fin 12, deg (L3 L) v = ∑ b ∈ L3 L, b.card := by
      simp only [deg, inc, card_eq_sum_ones, sum_filter]
      rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter]; congr 1; ext v; simp
    have hpt : ∀ b ∈ L3 L, b.card = 3 := fun b hb => card_eq_three_of_mem_L3 hle3 hb
    rw [h1, sum_congr rfl hpt, sum_const, smul_eq_mul, hL3_16]
  have hsum_H5_14 : ∑ v ∈ H5 L, deg (L3 L) v = 14 := by
    rw [← insert_erase hv0_H5, sum_insert (notMem_erase v0 _), hv0_d3]
    have hpt : ∀ w ∈ (H5 L).erase v0, deg (L3 L) w = 3 := fun w hw =>
      hd3_H5_ne w (mem_erase.mp hw).2 (mem_erase.mp hw).1
    rw [sum_congr rfl hpt, sum_const, smul_eq_mul, card_erase_of_mem hv0_H5, hH5_5]
  have hdeg_le5 : ∀ v : Fin 12, deg (L3 L) v ≤ 5 := fun v => by
    have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
  set Out := univ \ H5 L
  have hOut_card : Out.card = 7 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hH5_5]
  have hsum_Out : ∑ v ∈ Out, deg (L3 L) v = 34 := by
    have hsp := sum_sdiff (subset_univ (H5 L)) (f := fun v => deg (L3 L) v)
    change (∑ v ∈ Out, deg (L3 L) v) + ∑ v ∈ H5 L, deg (L3 L) v = ∑ v : Fin 12, deg (L3 L) v at hsp
    omega
  have hn4_1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 4).card = 1 := by
    set P4 := Out.filter fun v => deg (L3 L) v = 4
    set P5 := Out.filter fun v => deg (L3 L) v = 5
    have hOut_d : ∀ v ∈ Out, deg (L3 L) v = 4 ∨ deg (L3 L) v = 5 := fun v hv => by
      have hnot := (mem_sdiff.mp hv).2
      have hgt3 : 4 ≤ deg (L3 L) v := by
        have := mem_filter.not.mp hnot; simp only [mem_univ, true_and, not_le] at this; omega
      have h5 := hdeg_le5 v; omega
    have hpart : P4 ∪ P5 = Out := by
      ext v; simp only [P4, P5, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hv => (hOut_d v hv).imp (fun h => ⟨hv, h⟩) (fun h => ⟨hv, h⟩)⟩
    have hdisj45 : Disjoint P4 P5 := by
      rw [disjoint_left]; intro v h4 h5; have := (mem_filter.mp h4).2; have := (mem_filter.mp h5).2; omega
    have hc45 : P4.card + P5.card = 7 := by rw [← card_union_of_disjoint hdisj45, hpart, hOut_card]
    have hs45 : 4 * P4.card + 5 * P5.card = 34 := by
      rw [← hsum_Out, ← hpart, sum_union hdisj45]
      have h4s : ∑ v ∈ P4, deg (L3 L) v = 4 * P4.card := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
      have h5s : ∑ v ∈ P5, deg (L3 L) v = 5 * P5.card := by
        rw [sum_congr rfl fun v hv => (mem_filter.mp hv).2, sum_const, smul_eq_mul, mul_comm]
      omega
    have hP4_eq : P4 = univ.filter (fun v : Fin 12 => deg (L3 L) v = 4) := by
      ext v; simp only [P4, Out, H5, mem_filter, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    rw [← hP4_eq]; omega
  obtain ⟨v4, hv4f⟩ := card_eq_one.mp hn4_1
  have hv4m : v4 ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 4) := hv4f.symm ▸ mem_singleton_self v4
  have hv4_d3 : deg (L3 L) v4 = 4 := (mem_filter.mp hv4m).2
  have hv4_notH5 : v4 ∉ H5 L := fun h => by have := (mem_filter.mp h).2; omega
  have hd3_five_of_not : ∀ w : Fin 12, w ∉ H5 L → w ≠ v4 → deg (L3 L) w = 5 := fun w hwH hw4 => by
    have hgt3 : 4 ≤ deg (L3 L) w := by
      have := mem_filter.not.mp hwH; simp only [mem_univ, true_and, not_le] at this; omega
    have hne4 : deg (L3 L) w ≠ 4 := fun h => hw4 (mem_singleton.mp (hv4f ▸ mem_filter.mpr ⟨mem_univ w, h⟩))
    have hle5 := hdeg_le5 w; omega
  -- Helper A: no vertex w can touch both a vertex u (Cfree u = Acol, size 4) and a vertex v (Cfree v = Bcol, size 4, disjoint from Acol).
  have hno_both4 : ∀ (w u v : Fin 12), u ∈ B → v ∈ B →
      (Cfree L c3 M u).card = 4 → (Cfree L c3 M v).card = 4 →
      Disjoint (Cfree L c3 M u) (Cfree L c3 M v) →
      ({u, w} : Block) ∈ Grem L M → ({v, w} : Block) ∈ Grem L M → False := by
    intro w u v huB hvB hu4 hv4 hdisj huw hvw
    have huv_ne : u ≠ v := fun h => by
      subst h; have := disjoint_self.mp hdisj; rw [this] at hu4; simp at hu4
    have hw_deg2 : 2 ≤ deg (Grem L M) w := by
      have hsub : ({({u, w} : Block), ({v, w} : Block)} : Space) ⊆ inc (Grem L M) w := fun e he => by
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_filter.mpr ⟨huw, mem_insert_of_mem (mem_singleton_self w)⟩
        · exact mem_filter.mpr ⟨hvw, mem_insert_of_mem (mem_singleton_self w)⟩
      have hne_e : ({u, w} : Block) ≠ {v, w} := fun h => by
        have hwu : u ≠ w := by have h2 := (mem_filter.mp (mem_sdiff.mp huw).1).2; intro heq; subst heq; simp at h2
        have hm : u ∈ ({v, w} : Block) := h ▸ mem_insert_self u _
        simp [huv_ne, hwu] at hm
      exact (card_pair hne_e).symm ▸ card_le_card hsub
    have hCw_pos : 1 ≤ (Cfree L c3 M w).card := by
      rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 w]; have := hge2 w; omega
    obtain ⟨c, hc⟩ := card_pos.mp hCw_pos
    have hdu := Cfree_disj_of_Grem hV4 hmin (mem_filter.mp (hBT huB)).2 huw
    have hdv := Cfree_disj_of_Grem hV4 hmin (mem_filter.mp (hBT hvB)).2 hvw
    have hunion : Cfree L c3 M u ∪ Cfree L c3 M v = univ := eq_univ_of_card _
      (by rw [card_union_of_disjoint hdisj, hu4, hv4, Fintype.card_fin])
    have hc_in : c ∈ Cfree L c3 M u ∪ Cfree L c3 M v := hunion.symm ▸ mem_univ c
    rcases mem_union.mp hc_in with hcu | hcv
    · exact disjoint_left.mp hdu hcu hc
    · exact disjoint_left.mp hdv hcv hc
  -- Helper A': v4 (d3 = 4) cannot touch BOTH v0 (|Cfree|=3) AND any b ∈ B (|Cfree|=4, disjoint from Cfree v0)!
  have hno_v4_both : ∀ (b : Fin 12), v0 ∈ B → b ∈ B → (Cfree L c3 M b).card = 4 →
      Disjoint (Cfree L c3 M v0) (Cfree L c3 M b) →
      ({v0, v4} : Block) ∈ Grem L M → ({b, v4} : Block) ∈ Grem L M → False := by
    intro b hv0B hbB hb4 hdisj h04 hb4G
    have hbv0 : v0 ≠ b := fun h => by
      subst h; have := disjoint_self.mp hdisj; rw [this] at hb4; simp at hb4
    have hw_deg2 : 2 ≤ deg (Grem L M) v4 := by
      have hsub : ({({v0, v4} : Block), ({b, v4} : Block)} : Space) ⊆ inc (Grem L M) v4 := fun e he => by
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact mem_filter.mpr ⟨h04, mem_insert_of_mem (mem_singleton_self v4)⟩
        · exact mem_filter.mpr ⟨hb4G, mem_insert_of_mem (mem_singleton_self v4)⟩
      have hne_e : ({v0, v4} : Block) ≠ {b, v4} := fun h => by
        have h0ne4 : v0 ≠ v4 := fun heq => hv4_notH5 (heq ▸ hv0_H5)
        have hm : v0 ∈ ({b, v4} : Block) := h ▸ mem_insert_self v0 _
        simp [hbv0, h0ne4] at hm
      exact (card_pair hne_e).symm ▸ card_le_card hsub
    have hCv4_ge3 : 3 ≤ (Cfree L c3 M v4).card := by
      rw [card_Cfree_eq hsize hlin hcov hle3 hc3 hV4.1 v4, hv4_d3]; omega
    have hC0_3 : (Cfree L c3 M v0).card = 3 := by rw [hCfree_card v0 hv0B, hv0_d3]
    have hd0 := Cfree_disj_of_Grem hV4 hmin (mem_filter.mp (hBT hv0B)).2 h04
    have hdb := Cfree_disj_of_Grem hV4 hmin (mem_filter.mp (hBT hbB)).2 hb4G
    have hsub_compl : Cfree L c3 M v4 ⊆ univ \ (Cfree L c3 M v0 ∪ Cfree L c3 M b) := fun c hc =>
      mem_sdiff.mpr ⟨mem_univ c, fun hu => by
        rcases mem_union.mp hu with h0 | hb
        · exact disjoint_left.mp hd0 h0 hc
        · exact disjoint_left.mp hdb hb hc⟩
    have hle1 : (univ \ (Cfree L c3 M v0 ∪ Cfree L c3 M b)).card ≤ 1 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_union_of_disjoint hdisj, hC0_3, hb4]
    have := card_le_card hsub_compl; omega
  -- Split by |B| = 5 vs |B| = 4!
  by_cases hB5 : B.card = 5
  · -- Case |B| = 5 ⇒ B = H5 L. Since B is triangle-free and not C5, B must be K_{2,3}!
    have hBeq_H5 : B = H5 L := eq_of_subset_of_card_le hB_H5 (by omega)
    have hv0B : v0 ∈ B := hBeq_H5.symm ▸ hv0_H5
    -- First show B cannot be 2-regular (i.e. C5 is impossible!):
    have hex_deg3 : ∃ x ∈ B, 3 ≤ (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card := by
      by_contra hno; push Not at hno
      -- Every x ∈ B has exactly 2 neighbors in B (so B is a 5-cycle)!
      have hdeg2 : ∀ x ∈ B, (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L M).card = 2 := fun x hx => by
        have := hB_nbrs x hx; have := hno x hx; omega
      -- Pick a d3 = 3 vertex u1 ∈ B; its 2 neighbors u0, u2 ∈ B cannot be adjacent (no triangle).
      obtain ⟨u1, hu1_e⟩ := card_pos.mp (by rw [card_erase_of_mem hv0B, hB5]; omega : 0 < (B.erase v0).card)
      have hu1B : u1 ∈ B := (mem_erase.mp hu1_e).2
      have hu1_d3 : deg (L3 L) u1 = 3 := hd3_H5_ne u1 (hB_H5 hu1B) (mem_erase.mp hu1_e).1
      obtain ⟨u0, u2, hu02, hNu1⟩ := card_eq_two.mp (hdeg2 u1 hu1B)
      have hu0' := mem_filter.mp (hNu1.symm ▸ mem_insert_self u0 {u2})
      have hu2' := mem_filter.mp (hNu1.symm ▸ mem_insert_of_mem (mem_singleton_self u2))
      have hG02_not : ({u0, u2} : Block) ∉ Grem L M := fun hG =>
        hno_tri u1 hu1B u0 hu0'.1 u2 hu2'.1 hu0'.2.1.symm hu2'.2.1.symm hu02 hu0'.2.2 hu2'.2.2 hG
      -- At least one of u0, u2 has d3 = 3 (WLOG u2, or check both); let the remaining 2 vertices of B be {u3, u4}.
      have hBrem2 : (B \ {u1, u0, u2}).card = 2 := by
        have hsub : ({u1, u0, u2} : Block) ⊆ B := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hu1B; exact hu0'.1; exact hu2'.1
        rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hu0'.2.1.symm, hu2'.2.1.symm]), card_pair hu02, hB5]
      obtain ⟨u3, u4, hu34, hrem2⟩ := card_eq_two.mp hBrem2
      have hu3m := mem_sdiff.mp (hrem2.symm ▸ mem_insert_self u3 {u4})
      have hu4m := mem_sdiff.mp (hrem2.symm ▸ mem_insert_of_mem (mem_singleton_self u4))
      have hu3_ne : u3 ≠ u1 ∧ u3 ≠ u0 ∧ u3 ≠ u2 := by simpa [mem_insert, mem_singleton, not_or] using hu3m.2
      have hu4_ne : u4 ≠ u1 ∧ u4 ≠ u0 ∧ u4 ≠ u2 := by simpa [mem_insert, mem_singleton, not_or] using hu4m.2
      have hBeq5 : B = {u1, u0, u2, u3, u4} := by
        apply (eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl; exact hu1B; exact hu0'.1; exact hu2'.1; exact hu3m.1; exact hu4m.1) _).symm
        rw [card_insert_of_notMem (by simp [hu0'.2.1.symm, hu2'.2.1.symm, hu3_ne.1.symm, hu4_ne.1.symm]),
          card_insert_of_notMem (by simp [hu02, hu3_ne.2.1.symm, hu4_ne.2.1.symm]),
          card_insert_of_notMem (by simp [hu3_ne.2.2.symm, hu4_ne.2.2.symm]), card_pair hu34, hB5]
      -- Neither u3 nor u4 is adj to u1 (since N_B(u1) = {u0, u2}).
      have hnot13 : ({u1, u3} : Block) ∉ Grem L M := fun hG => by
        have hm : u3 ∈ ({u0, u2} : Block) := hNu1 ▸ mem_filter.mpr ⟨hu3m.1, hu3_ne.1, hG⟩
        simp [hu3_ne.2.1, hu3_ne.2.2] at hm
      have hnot14 : ({u1, u4} : Block) ∉ Grem L M := fun hG => by
        have hm : u4 ∈ ({u0, u2} : Block) := hNu1 ▸ mem_filter.mpr ⟨hu4m.1, hu4_ne.1, hG⟩
        simp [hu4_ne.2.1, hu4_ne.2.2] at hm
      -- u3 has 2 neighbors in B \ {u1, u3} = {u0, u2, u4}; u4 has 2 neighbors in {u0, u2, u3}.
      -- And u0 has 1 neighbor in {u3, u4} (its 2nd nbr after u1); u2 has 1 neighbor in {u3, u4}.
      -- If u3 adj u4: then u3 has 1 nbr in {u0, u2}, u4 has the other (else triangle with u3-u4), so C5!
      -- Either way: {u3, u4} ∈ G' ⇒ C5 contradiction; {u3, u4} ∉ G' ⇒ u3 adj BOTH u0, u2 and u4 adj BOTH u0, u2 ⇒ deg_B(u0) ≥ 3!
      have hG34 : ({u3, u4} : Block) ∈ Grem L M := by
        by_contra hnot34
        -- Then N_B(u3) = {u0, u2} and N_B(u4) = {u0, u2}, giving u0 three neighbors {u1, u3, u4} in B!
        have hu3_sub : B.filter (fun y => y ≠ u3 ∧ ({u3, y} : Block) ∈ Grem L M) ⊆ {u0, u2} := fun y hy => by
          have hy' := mem_filter.mp hy; have hyB := hy'.1
          rw [hBeq5, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hyB
          rcases hyB with rfl | rfl | rfl | rfl | rfl
          · exact (hnot13 (by rw [pair_comm]; exact hy'.2.2)).elim
          · exact mem_insert_self y _
          · exact mem_insert_of_mem (mem_singleton_self y)
          · exact (hy'.2.1 rfl).elim
          · exact (hnot34 hy'.2.2).elim
        have hu3_eq : B.filter (fun y => y ≠ u3 ∧ ({u3, y} : Block) ∈ Grem L M) = {u0, u2} :=
          eq_of_subset_of_card_le hu3_sub (by rw [card_pair hu02, hdeg2 u3 hu3m.1])
        have hu4_sub : B.filter (fun y => y ≠ u4 ∧ ({u4, y} : Block) ∈ Grem L M) ⊆ {u0, u2} := fun y hy => by
          have hy' := mem_filter.mp hy; have hyB := hy'.1
          rw [hBeq5, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hyB
          rcases hyB with rfl | rfl | rfl | rfl | rfl
          · exact (hnot14 (by rw [pair_comm]; exact hy'.2.2)).elim
          · exact mem_insert_self y _
          · exact mem_insert_of_mem (mem_singleton_self y)
          · exact (hnot34 (by rw [pair_comm]; exact hy'.2.2)).elim
          · exact (hy'.2.1 rfl).elim
        have hu4_eq : B.filter (fun y => y ≠ u4 ∧ ({u4, y} : Block) ∈ Grem L M) = {u0, u2} :=
          eq_of_subset_of_card_le hu4_sub (by rw [card_pair hu02, hdeg2 u4 hu4m.1])
        have hG03 : ({u0, u3} : Block) ∈ Grem L M := by
          rw [pair_comm]; exact (mem_filter.mp (hu3_eq.symm ▸ mem_insert_self u0 {u2})).2.2
        have hG04 : ({u0, u4} : Block) ∈ Grem L M := by
          rw [pair_comm]; exact (mem_filter.mp (hu4_eq.symm ▸ mem_insert_self u0 {u2})).2.2
        have h3sub : ({u1, u3, u4} : Block) ⊆ B.filter (fun y => y ≠ u0 ∧ ({u0, y} : Block) ∈ Grem L M) := fun y hy => by
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hu1B, hu0'.2.1.symm, by rw [pair_comm]; exact hu0'.2.2⟩
          · exact mem_filter.mpr ⟨hu3m.1, hu3_ne.2.1, hG03⟩
          · exact mem_filter.mpr ⟨hu4m.1, hu4_ne.2.1, hG04⟩
        have h3le := card_le_card h3sub
        rw [card_insert_of_notMem (by simp [hu3_ne.1.symm, hu4_ne.1.symm]), card_pair hu34, hdeg2 u0 hu0'.1] at h3le
        omega
      -- Now {u3, u4} ∈ G'! Since Cfree u0, Cfree u2 ⊆ univ \ Cfree u1 (size 4), and u3 is adj to one of {u0, u2},
      -- u4 is adj to the other of {u0, u2}:
      -- Wait: Cfree u1 has size 4. Both Cfree u0 and Cfree u2 are subsets of univ \ Cfree u1 (size 4)!
      -- Every vertex in B has |Cfree| ≥ 3, with at most ONE vertex having |Cfree| = 3 (namely v0)!
      -- Check: u3 has a neighbor in {u0, u2} (call it p) and u4 has a neighbor in {u0, u2} (call it q), with p ≠ q (no triangle)!
      have hu3_nbr_02 : ({u3, u0} : Block) ∈ Grem L M ∨ ({u3, u2} : Block) ∈ Grem L M := by
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by rw [hdeg2 u3 hu3m.1]; omega :
          1 < (B.filter fun w => w ≠ u3 ∧ ({u3, w} : Block) ∈ Grem L M).card)
        have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
        have hxB := hx'.1; have hyB := hy'.1
        rw [hBeq5, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hxB hyB
        rcases hxB with rfl | rfl | rfl | rfl | rfl
        · exact (hnot13 (by rw [pair_comm]; exact hx'.2.2)).elim
        · exact Or.inl hx'.2.2
        · exact Or.inr hx'.2.2
        · exact (hx'.2.1 rfl).elim
        · rcases hyB with rfl | rfl | rfl | rfl | rfl
          · exact (hnot13 (by rw [pair_comm]; exact hy'.2.2)).elim
          · exact Or.inl hy'.2.2
          · exact Or.inr hy'.2.2
          · exact (hy'.2.1 rfl).elim
          · exact (hxy rfl).elim
      have hu4_nbr_02 : ({u4, u0} : Block) ∈ Grem L M ∨ ({u4, u2} : Block) ∈ Grem L M := by
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by rw [hdeg2 u4 hu4m.1]; omega :
          1 < (B.filter fun w => w ≠ u4 ∧ ({u4, w} : Block) ∈ Grem L M).card)
        have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
        have hxB := hx'.1; have hyB := hy'.1
        rw [hBeq5, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hxB hyB
        rcases hxB with rfl | rfl | rfl | rfl | rfl
        · exact (hnot14 (by rw [pair_comm]; exact hx'.2.2)).elim
        · exact Or.inl hx'.2.2
        · exact Or.inr hx'.2.2
        · rcases hyB with rfl | rfl | rfl | rfl | rfl
          · exact (hnot14 (by rw [pair_comm]; exact hy'.2.2)).elim
          · exact Or.inl hy'.2.2
          · exact Or.inr hy'.2.2
          · exact (hxy rfl).elim
          · exact (hy'.2.1 rfl).elim
        · exact (hx'.2.1 rfl).elim
      -- In any 5-cycle (a-b-c-d-e-a) where |Cfree| ∈ {3, 4} and at most one is 3:
      -- Pick a vertex x with |Cfree x| = 4 whose neighbor y ALSO has |Cfree y| = 4!
      -- Even simpler directly on u1-u0-p-q-u2-u1 (or u1-u2-p-q-u0-u1):
      -- We have a 5-cycle v_a - v_b - v_c - v_d - v_e - v_a with v_a = u1 (|Cfree|=4)!
      have hkill_C5 : ∀ (a b c d e : Fin 12), a ∈ B → b ∈ B → c ∈ B → d ∈ B → e ∈ B →
          ({a, b} : Block) ∈ Grem L M → ({b, c} : Block) ∈ Grem L M →
          ({c, d} : Block) ∈ Grem L M → ({d, e} : Block) ∈ Grem L M → ({e, a} : Block) ∈ Grem L M →
          a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → False := by
        intro a b c d e ha hb hc hd he h1 h2 h3 h4 h5 hab hac had hae hbc hbd hbe hcd hce hde
        -- One of the 5 edges has BOTH endpoints ≠ v0 (since only 1 vertex is v0)!
        -- In fact, in any 5-cycle, if x-y-z-w-r-x with |Cfree x| = |Cfree y| = 4:
        -- Cfree z ⊆ Cfree x (size 4), Cfree r ⊆ Cfree y (size 4), so Cfree z ∪ Cfree r has size |Cfree z| + |Cfree r| ≥ 3 + 4 = 7
        -- (since z ≠ r, at most one of z, r is v0!), and Cfree w is disjoint from Cfree z ∪ Cfree r ⇒ |Cfree w| ≤ 1 < 3!
        have hstep_C5 : ∀ (x y z w r : Fin 12), x ∈ B → y ∈ B → z ∈ B → w ∈ B → r ∈ B →
            z ≠ r → ({x, y} : Block) ∈ Grem L M → ({y, z} : Block) ∈ Grem L M →
            ({z, w} : Block) ∈ Grem L M → ({w, r} : Block) ∈ Grem L M → ({r, x} : Block) ∈ Grem L M →
            x ≠ v0 → y ≠ v0 → False := by
          intro x y z w r hx hy hz hw hr hzr hxy hyz hzw hwr hrx hxv hyv
          have hCx4 : (Cfree L c3 M x).card = 4 := by rw [hCfree_card x hx, hd3_H5_ne x (hB_H5 hx) hxv]
          have hCy4 : (Cfree L c3 M y).card = 4 := by rw [hCfree_card y hy, hd3_H5_ne y (hB_H5 hy) hyv]
          have hdxy := hB_disj x hx y hy hxy
          have hdyz := hB_disj y hy z hz hyz
          have hdzw := hB_disj z hz w hw hzw
          have hdwr := hB_disj w hw r hr hwr
          have hdrx := hB_disj r hr x hx hrx
          have hCz_sub : Cfree L c3 M z ⊆ Cfree L c3 M x := fun col hcol => by
            have hu : Cfree L c3 M x ∪ Cfree L c3 M y = univ := eq_univ_of_card _
              (by rw [card_union_of_disjoint hdxy, hCx4, hCy4, Fintype.card_fin])
            rcases mem_union.mp (hu.symm ▸ mem_univ col) with hx' | hy'
            · exact hx'
            · exact (disjoint_left.mp hdyz hy' hcol).elim
          have hCr_sub : Cfree L c3 M r ⊆ Cfree L c3 M y := fun col hcol => by
            have hu : Cfree L c3 M x ∪ Cfree L c3 M y = univ := eq_univ_of_card _
              (by rw [card_union_of_disjoint hdxy, hCx4, hCy4, Fintype.card_fin])
            rcases mem_union.mp (hu.symm ▸ mem_univ col) with hx' | hy'
            · exact (disjoint_right.mp hdrx hx' hcol).elim
            · exact hy'
          have hdzr : Disjoint (Cfree L c3 M z) (Cfree L c3 M r) := hdxy.mono hCz_sub hCr_sub
          have hdw_disj : Disjoint (Cfree L c3 M w) (Cfree L c3 M z ∪ Cfree L c3 M r) :=
            disjoint_union_right.mpr ⟨hdzw.symm, hdwr⟩
          have hsum_le8 : (Cfree L c3 M w).card + (Cfree L c3 M z).card + (Cfree L c3 M r).card ≤ 8 := by
            have hu1 := card_union_of_disjoint hdw_disj
            rw [card_union_of_disjoint hdzr] at hu1
            have hle := (card_le_card (subset_univ (Cfree L c3 M w ∪ (Cfree L c3 M z ∪ Cfree L c3 M r)))).trans_eq
              (by rw [card_univ, Fintype.card_fin])
            omega
          have hcw := hCfree_card w hw; have hcz := hCfree_card z hz; have hcr := hCfree_card r hr
          have hdw := hge2 w; have hdz := hge2 z; have hdr := hge2 r
          have hzr_ge7 : 7 ≤ (Cfree L c3 M z).card + (Cfree L c3 M r).card := by
            by_cases hzv : z = v0
            · have hrv : r ≠ v0 := fun h => hzr (hzv.trans h.symm)
              have := hd3_H5_ne r (hB_H5 hr) hrv; omega
            · have := hd3_H5_ne z (hB_H5 hz) hzv; omega
          omega
        by_cases ha0 : a = v0
        · exact hstep_C5 b c d e a hb hc hd he ha had.symm h2 h3 h4 h5 h1 (fun h => hab (ha0.trans h.symm)) (fun h => hac (ha0.trans h.symm))
        · by_cases hb0 : b = v0
          · exact hstep_C5 c d e a b hc hd he ha hb hbe.symm h3 h4 h5 h1 h2 (fun h => hbc (hb0.trans h.symm)) (fun h => hbd (hb0.trans h.symm))
          · exact hstep_C5 a b c d e ha hb hc hd he hce h1 h2 h3 h4 h5 ha0 hb0
      rcases hu3_nbr_02 with h30 | h32 <;> rcases hu4_nbr_02 with h40 | h42
      · exact hno_tri u0 hu0'.1 u3 hu3m.1 u4 hu4m.1 hu3_ne.2.1.symm hu4_ne.2.1.symm hu34
          (by rw [pair_comm]; exact h30) (by rw [pair_comm]; exact h40) hG34
      · exact hkill_C5 u1 u0 u3 u4 u2 hu1B hu0'.1 hu3m.1 hu4m.1 hu2'.1
          hu0'.2.2 (by rw [pair_comm]; exact h30) hG34 h42 (by rw [pair_comm]; exact hu2'.2.2)
          hu0'.2.1.symm hu3_ne.1.symm hu4_ne.1.symm hu2'.2.1.symm hu3_ne.2.1.symm hu4_ne.2.1.symm hu02 hu34 hu3_ne.2.2 hu4_ne.2.2
      · exact hkill_C5 u1 u2 u3 u4 u0 hu1B hu2'.1 hu3m.1 hu4m.1 hu0'.1
          hu2'.2.2 (by rw [pair_comm]; exact h32) hG34 h40 (by rw [pair_comm]; exact hu0'.2.2)
          hu2'.2.1.symm hu3_ne.1.symm hu4_ne.1.symm hu0'.2.1.symm hu3_ne.2.2.symm hu4_ne.2.2.symm hu02.symm hu34 hu3_ne.2.1 hu4_ne.2.1
      · exact hno_tri u2 hu2'.1 u3 hu3m.1 u4 hu4m.1 hu3_ne.2.2.symm hu4_ne.2.2.symm hu34
          (by rw [pair_comm]; exact h32) (by rw [pair_comm]; exact h42) hG34
    -- Now some a1 ∈ B has ≥ 3 neighbors {b1, b2, b3} in B!
    -- Since B is triangle-free, {b1, b2, b3} is an independent set, so the 5th vertex a2 must be adj to all of {b1, b2, b3}!
    -- Thus B = K_{2,3} with BA = {a1, a2}, BB = {b1, b2, b3}!
    obtain ⟨a1, ha1B, ha1_deg3⟩ := hex_deg3
    obtain ⟨BB, hBBsub, hBB3⟩ := exists_subset_card_eq ha1_deg3
    have hBB_B : BB ⊆ B := subset_trans hBBsub (filter_subset _ _)
    have ha1_not_BB : a1 ∉ BB := fun h => (mem_filter.mp (hBBsub h)).2.1 rfl
    have hBB_ind : ∀ x ∈ BB, ∀ y ∈ BB, ({x, y} : Block) ∉ Grem L M := fun x hx y hy hG => by
      have hx' := mem_filter.mp (hBBsub hx); have hy' := mem_filter.mp (hBBsub hy)
      have hxy : x ≠ y := by have h2 := (mem_filter.mp (mem_sdiff.mp hG).1).2; intro h; subst h; simp at h2
      exact hno_tri a1 ha1B x hx'.1 y hy'.1 hx'.2.1.symm hy'.2.1.symm hxy hx'.2.2 hy'.2.2 hG
    have hBrem1 : ((B \ BB).erase a1).card = 1 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨ha1B, ha1_not_BB⟩), card_sdiff_of_subset hBB_B, hB5, hBB3]
    obtain ⟨a2, ha2f⟩ := card_eq_one.mp hBrem1
    have ha2m := mem_erase.mp (ha2f.symm ▸ mem_singleton_self a2)
    have ha2_ne_a1 : a2 ≠ a1 := ha2m.1
    have ha2B : a2 ∈ B := (mem_sdiff.mp ha2m.2).1
    have ha2_not_BB : a2 ∉ BB := (mem_sdiff.mp ha2m.2).2
    have hB_split : B = insert a1 (insert a2 BB) := by
      apply (eq_of_subset_of_card_le (insert_subset ha1B (insert_subset ha2B hBB_B)) _).symm
      rw [card_insert_of_notMem (by simp [ha2_ne_a1.symm, ha1_not_BB]), card_insert_of_notMem ha2_not_BB, hBB3, hB5]
    -- Every b ∈ BB has ≥ 2 neighbors in B, none in BB, so b MUST be adj to BOTH a1 and a2!
    have hK23_a1 : ∀ b ∈ BB, ({a1, b} : Block) ∈ Grem L M := fun b hb => (mem_filter.mp (hBBsub hb)).2.2
    have hK23_a2 : ∀ b ∈ BB, ({a2, b} : Block) ∈ Grem L M := fun b hb => by
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp
        (by have := hB_nbrs b (hBB_B hb); omega : 1 < (B.filter fun w => w ≠ b ∧ ({b, w} : Block) ∈ Grem L M).card)
      have hx' := mem_filter.mp hx; have hy' := mem_filter.mp hy
      have hxB := hx'.1; have hyB := hy'.1
      rw [hB_split, mem_insert, mem_insert] at hxB hyB
      rcases hxB with rfl | rfl | hxBB
      · rcases hyB with rfl | rfl | hyBB
        · exact (hxy rfl).elim
        · rw [pair_comm]; exact hy'.2.2
        · exact (hBB_ind b hb y hyBB hy'.2.2).elim
      · rw [pair_comm]; exact hx'.2.2
      · exact (hBB_ind b hb x hxBB hx'.2.2).elim
    -- Subcase K23-A: v0 ∈ {a1, a2}! Instant 2-line kill via hkill_unique_opp!
    by_cases hv0_BA : v0 = a1 ∨ v0 = a2
    · obtain ⟨b1, hb1BB⟩ := card_pos.mp (by omega : 0 < BB.card)
      have hb1_ne_v0 : b1 ≠ v0 := fun h => by rcases hv0_BA with rfl | rfl <;> exact absurd (h ▸ hb1BB) (by assumption)
      have hb1_d3 : deg (L3 L) b1 = 3 := hd3_H5_ne b1 (hB_H5 (hBB_B hb1BB)) hb1_ne_v0
      rcases hv0_BA with rfl | rfl
      · exact hkill_unique_opp v0 a2 b1 ha1B (hBB_B hb1BB) (hB_H5 ha2B) ha2_ne_a1.symm hb1_ne_v0.symm hv0_d3 hb1_d3
          (hK23_a1 b1 hb1BB) (fun z hz hzv hza => by
            rw [← hBeq_H5, hB_split, mem_insert, mem_insert] at hz
            rcases hz with rfl | rfl | hzBB; exact (hzv rfl).elim; exact (hza rfl).elim; exact hK23_a1 z hzBB)
      · exact hkill_unique_opp v0 a1 b1 ha2B (hBB_B hb1BB) (hB_H5 ha1B) ha2_ne_a1 hb1_ne_v0.symm hv0_d3 hb1_d3
          (hK23_a2 b1 hb1BB) (fun z hz hzv hza => by
            rw [← hBeq_H5, hB_split, mem_insert, mem_insert] at hz
            rcases hz with rfl | rfl | hzBB; exact (hza rfl).elim; exact (hzv rfl).elim; exact hK23_a2 z hzBB)
    · -- Subcase K23-B: v0 ∈ BB! Let BB = {v0, b1, b2} (so a1, a2, b1, b2 all have d3 = 3!).
      have hv0_ne_a1 : v0 ≠ a1 := fun h => hv0_BA (Or.inl h)
      have hv0_ne_a2 : v0 ≠ a2 := fun h => hv0_BA (Or.inr h)
      have hv0BB : v0 ∈ BB := by
        have h := hv0B; rw [hB_split, mem_insert, mem_insert] at h
        rcases h with h1 | h2 | h3; exact (hv0_ne_a1 h1).elim; exact (hv0_ne_a2 h2).elim; exact h3
      obtain ⟨b1, b2, hb12, hBB_e⟩ := card_eq_two.mp (by rw [card_erase_of_mem hv0BB, hBB3] : (BB.erase v0).card = 2)
      have hb1_e := mem_erase.mp (hBB_e.symm ▸ mem_insert_self b1 {b2})
      have hb2_e := mem_erase.mp (hBB_e.symm ▸ mem_insert_of_mem (mem_singleton_self b2))
      have hBB_eq : BB = {v0, b1, b2} := by
        rw [← insert_erase hv0BB, hBB_e]
      have ha1_d3 : deg (L3 L) a1 = 3 := hd3_H5_ne a1 (hB_H5 ha1B) hv0_ne_a1.symm
      have ha2_d3 : deg (L3 L) a2 = 3 := hd3_H5_ne a2 (hB_H5 ha2B) hv0_ne_a2.symm
      have hb1_d3 : deg (L3 L) b1 = 3 := hd3_H5_ne b1 (hB_H5 (hBB_B hb1_e.2)) hb1_e.1
      have hb2_d3 : deg (L3 L) b2 = 3 := hd3_H5_ne b2 (hB_H5 (hBB_B hb2_e.2)) hb2_e.1
      have ha1_4 : deg (Grem L M) a1 = 4 := (mem_filter.mp (hBT ha1B)).2
      have ha2_4 : deg (Grem L M) a2 = 4 := (mem_filter.mp (hBT ha2B)).2
      have hb1_4 : deg (Grem L M) b1 = 4 := (mem_filter.mp (hBT (hBB_B hb1_e.2))).2
      have hb2_4 : deg (Grem L M) b2 = 4 := (mem_filter.mp (hBT (hBB_B hb2_e.2))).2
      have hv0_4 : deg (Grem L M) v0 = 4 := (mem_filter.mp (hBT hv0B)).2
      -- Acol = Cfree a1 = Cfree a2 (size 4); Bcol = Cfree b1 = Cfree b2 = univ \ Acol (size 4); Cfree v0 ⊂ Bcol (size 3).
      set Acol := Cfree L c3 M a1
      set Bcol := Cfree L c3 M b1
      have hA4 : Acol.card = 4 := by rw [hCfree_card a1 ha1B, ha1_d3]
      have hB4 : Bcol.card = 4 := by rw [hCfree_card b1 (hBB_B hb1_e.2), hb1_d3]
      have hdisj_AB : Disjoint Acol Bcol := hB_disj a1 ha1B b1 (hBB_B hb1_e.2) (hK23_a1 b1 hb1_e.2)
      have hAB_univ : Acol ∪ Bcol = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint hdisj_AB, hA4, hB4, Fintype.card_fin])
      have hCfa2_eq : Cfree L c3 M a2 = Acol := by
        have hd := hB_disj a2 ha2B b1 (hBB_B hb1_e.2) (hK23_a2 b1 hb1_e.2)
        have hsub : Cfree L c3 M a2 ⊆ Acol := fun c hc =>
          (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_right (disjoint_left.mp hd hc)
        exact eq_of_subset_of_card_le hsub (by rw [hCfree_card a2 ha2B, ha2_d3, hA4])
      have hCfb2_eq : Cfree L c3 M b2 = Bcol := by
        have hd := hB_disj a1 ha1B b2 (hBB_B hb2_e.2) (hK23_a1 b2 hb2_e.2)
        have hsub : Cfree L c3 M b2 ⊆ Bcol := fun c hc =>
          (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_left (disjoint_right.mp hd hc)
        exact eq_of_subset_of_card_le hsub (by rw [hCfree_card b2 (hBB_B hb2_e.2), hb2_d3, hB4])
      have hCf0_sub : Cfree L c3 M v0 ⊆ Bcol := fun c hc =>
        (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_left
          (disjoint_right.mp (hB_disj a1 ha1B v0 hv0B (hK23_a1 v0 hv0BB)) hc)
      -- Step 1: v0 is matched in ≥ 2 colors of Acol, with Move-2 partners in {b1, b2} ⇒ {v0, b1} ∈ M and {v0, b2} ∈ M (using h(b1)=h(b2)=1)!
      have hMv0_A : (Acol.filter fun c => deg (M c) v0 = 1).card ≥ 2 := by
        have hsub : Acol ⊆ (Acol.filter fun c => deg (M c) v0 = 1) ∪ (univ.filter fun c => v0 ∈ Cset (L3 L) c3 c) := fun c hcA => by
          by_cases hC : v0 ∈ Cset (L3 L) c3 c
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hC⟩)
          · apply mem_union_left
            have hne0 : deg (M c) v0 ≠ 0 := fun h0 =>
              disjoint_left.mp (hB_disj a1 ha1B v0 hv0B (hK23_a1 v0 hv0BB)) hcA
                (mem_filter.mpr ⟨mem_univ c, mem_sdiff.mpr ⟨mem_univ v0, hC⟩, h0⟩)
            have := deg_matching_le_one (hV4.1.2.1 c) v0
            exact mem_filter.mpr ⟨hcA, by omega⟩
        have hcov2 : (univ.filter fun c => v0 ∈ Cset (L3 L) c3 c).card = 2 := by
          rw [card_covered_colors_eq_deg hc3 v0, hv0_d3]
        have := (card_le_card hsub).trans (card_union_le _ _); omega
      have hv0_match_b : ∀ c ∈ Acol.filter (fun c => deg (M c) v0 = 1),
          ({v0, b1} : Block) ∈ M c ∨ ({v0, b2} : Block) ∈ M c := fun c hc => by
        have hc' := mem_filter.mp hc
        obtain ⟨e, heM, hv0e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) v0).mp hc'.2
        obtain ⟨z, hzv0, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 hv0e
        have hza1 : z ≠ a1 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (mem_filter.mp hc'.1).2.2 {v0, z} heM
            (mem_insert_of_mem (mem_singleton_self z))
        have hza2 : z ≠ a2 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp
            (Cfree_deg0 (hCfa2_eq.symm ▸ hc'.1)) {v0, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hv0_ne_a1.symm hzv0.symm hza1.symm
          (hK23_a1 v0 hv0BB) heM ha1_4 hc'.1).1
        rw [← hBeq_H5, hB_split, hBB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
        rcases hzH5 with rfl | rfl | rfl | rfl | rfl
        · exact (hza1 rfl).elim
        · exact (hza2 rfl).elim
        · exact (hzv0 rfl).elim
        · exact Or.inl heM
        · exact Or.inr heM
      obtain ⟨cm1, hcm1, cm2, hcm2, hcm12⟩ := one_lt_card.mp (by omega : 1 < (Acol.filter fun c => deg (M c) v0 = 1).card)
      have hb1_matched_v0 : ∃ c ∈ Acol, ({v0, b1} : Block) ∈ M c := by
        rcases hv0_match_b cm1 hcm1 with h1 | h1 <;> rcases hv0_match_b cm2 hcm2 with h2 | h2
        · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
        · exact ⟨cm1, (mem_filter.mp hcm1).1, h1⟩
        · exact ⟨cm2, (mem_filter.mp hcm2).1, h2⟩
        · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
      have hb2_matched_v0 : ∃ c ∈ Acol, ({v0, b2} : Block) ∈ M c := by
        rcases hv0_match_b cm1 hcm1 with h1 | h1 <;> rcases hv0_match_b cm2 hcm2 with h2 | h2
        · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
        · exact ⟨cm2, (mem_filter.mp hcm2).1, h2⟩
        · exact ⟨cm1, (mem_filter.mp hcm1).1, h1⟩
        · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
      -- Since h(b1) = h(b2) = 1 and both are already matched in Acol to v0, neither b1 nor b2 is matched in Bcol!
      -- Similarly a1 is matched in Bcol to a2 (using h(a1)=h(a2)=1), so a1, a2 have no other matched edges!
      have ha1_m_B : ∃ c ∈ Bcol, ({a1, a2} : Block) ∈ M c := by
        have hsum1 : ∑ c : Fin 8, deg (M c) a1 = 1 := by
          have := deg_Grem_add_sum_M hV4.1 a1; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 a1; omega
        obtain ⟨c, _, hcpos⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ c : Fin 8, deg (M c) a1 ≠ 0)
        have hc1 : deg (M c) a1 = 1 := by have := deg_matching_le_one (hV4.1.2.1 c) a1; omega
        have hcB : c ∈ Bcol := by
          have hnotA : c ∉ Acol := fun h => by have := (mem_filter.mp h).2.2; omega
          exact (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_left hnotA
        obtain ⟨e, heM, ha1e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) a1).mp hc1
        obtain ⟨z, hza1, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 ha1e
        have hzb1 : z ≠ b1 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (mem_filter.mp hcB).2.2 {a1, z} heM
            (mem_insert_of_mem (mem_singleton_self z))
        have hzb2 : z ≠ b2 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (Cfree_deg0 (hCfb2_eq.symm ▸ hcB)) {a1, z} heM
            (mem_insert_of_mem (mem_singleton_self z))
        have hzv0 : z ≠ v0 := fun h => by
          subst h; exact (mem_sdiff.mp (hK23_a1 z hv0BB)).2 (mem_biUnion.mpr ⟨c, mem_univ c, heM⟩)
        have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin (fun (h : b1 = a1) => ha1_not_BB (h ▸ hb1_e.2))
          hza1.symm hzb1.symm (by rw [pair_comm]; exact hK23_a1 b1 hb1_e.2) heM hb1_4 hcB).1
        rw [← hBeq_H5, hB_split, hBB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
        rcases hzH5 with rfl | rfl | rfl | rfl | rfl
        · exact (hza1 rfl).elim
        · exact ⟨c, hcB, heM⟩
        · exact (hzv0 rfl).elim
        · exact (hzb1 rfl).elim
        · exact (hzb2 rfl).elim
      -- Also v0 is covered in ALL 2 colors of Acol \ {cm1, cm2}, hence covered in 0 colors of Bcol!
      have hv0_cov_B0 : ∀ c ∈ Bcol, v0 ∉ Cset (L3 L) c3 c := fun c hcB hcov => by
        have hA_cov2 : 2 ≤ (Acol.filter fun i => v0 ∈ Cset (L3 L) c3 i).card := by
          -- v0 has 0 free colors in Acol, and is matched in at most 2 colors of Acol (wait: if matched in ≥ 3 colors of Acol,
          -- pigeonhole forces 2 same partner in {b1, b2}!).
          have hMv0_le2 : (Acol.filter fun i => deg (M i) v0 = 1).card ≤ 2 := by
            by_contra hgt
            obtain ⟨i1, hi1, i2, hi2, i3, hi3, h12, h13, h23⟩ :=
              Finset.two_lt_card.mp (by omega : 2 < (Acol.filter fun i => deg (M i) v0 = 1).card)
            rcases hv0_match_b i1 hi1 with m1 | m1 <;> rcases hv0_match_b i2 hi2 with m2 | m2 <;>
              rcases hv0_match_b i3 hi3 with m3 | m3
            · exact disjoint_left.mp (hV4.1.2.2.1 i1 i2 h12) m1 m2
            · exact disjoint_left.mp (hV4.1.2.2.1 i1 i2 h12) m1 m2
            · exact disjoint_left.mp (hV4.1.2.2.1 i1 i3 h13) m1 m3
            · exact disjoint_left.mp (hV4.1.2.2.1 i2 i3 h23) m2 m3
            · exact disjoint_left.mp (hV4.1.2.2.1 i2 i3 h23) m2 m3
            · exact disjoint_left.mp (hV4.1.2.2.1 i1 i3 h13) m1 m3
            · exact disjoint_left.mp (hV4.1.2.2.1 i1 i2 h12) m1 m2
            · exact disjoint_left.mp (hV4.1.2.2.1 i1 i2 h12) m1 m2
          have hsub : Acol ⊆ (Acol.filter fun i => deg (M i) v0 = 1) ∪ (Acol.filter fun i => v0 ∈ Cset (L3 L) c3 i) :=
            fun i hiA => by
              by_cases hC : v0 ∈ Cset (L3 L) c3 i
              · exact mem_union_right _ (mem_filter.mpr ⟨hiA, hC⟩)
              · apply mem_union_left
                have hne0 : deg (M i) v0 ≠ 0 := fun h0 =>
                  disjoint_left.mp (hB_disj a1 ha1B v0 hv0B (hK23_a1 v0 hv0BB)) hiA
                    (mem_filter.mpr ⟨mem_univ i, mem_sdiff.mpr ⟨mem_univ v0, hC⟩, h0⟩)
                have := deg_matching_le_one (hV4.1.2.1 i) v0
                exact mem_filter.mpr ⟨hiA, by omega⟩
          have := (card_le_card hsub).trans (card_union_le _ _); omega
        have htot : (univ.filter fun i : Fin 8 => v0 ∈ Cset (L3 L) c3 i).card = 2 := by
          rw [card_covered_colors_eq_deg hc3 v0, hv0_d3]
        have hsub : insert c (Acol.filter fun i => v0 ∈ Cset (L3 L) c3 i) ⊆
            univ.filter (fun i : Fin 8 => v0 ∈ Cset (L3 L) c3 i) := by
          intro i hi; rcases mem_insert.mp hi with rfl | hi'
          · exact mem_filter.mpr ⟨mem_univ i, hcov⟩
          · exact mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi').2⟩
        have hc_not : c ∉ Acol.filter (fun i => v0 ∈ Cset (L3 L) c3 i) := fun h =>
          disjoint_right.mp hdisj_AB hcB (mem_filter.mp h).1
        have hle := card_le_card hsub
        rw [card_insert_of_notMem hc_not, htot] at hle; omega
      -- Step 2: Analyze extra G'-neighbors of b1 and b2 (2 each, outside B = H5, inside {v4} ∪ P5)!
      set Nb1 := (univ.filter fun w : Fin 12 => w ≠ b1 ∧ ({b1, w} : Block) ∈ Grem L M) \ {a1, a2}
      set Nb2 := (univ.filter fun w : Fin 12 => w ≠ b2 ∧ ({b2, w} : Block) ∈ Grem L M) \ {a1, a2}
      have hG_nbr_c : ∀ u : Fin 12, (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ Grem L M).card = deg (Grem L M) u := fun u => by
        have heq : (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ Grem L M) =
            univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c := by
          ext w; simp only [Grem, mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and, not_exists]
        rw [heq, card_Grem_nbrs]
      have hNb_card : ∀ b, b ∈ ({b1, b2} : Block) →
          ((univ.filter fun w : Fin 12 => w ≠ b ∧ ({b, w} : Block) ∈ Grem L M) \ {a1, a2}).card = 2 := fun b hb => by
        have hbBB : b ∈ BB := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exact hb1_e.2; exact hb2_e.2
        have hb4_e : deg (Grem L M) b = 4 := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exact hb1_4; exact hb2_4
        have hsub : ({a1, a2} : Block) ⊆ univ.filter (fun w => w ≠ b ∧ ({b, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, fun h => ha1_not_BB (h ▸ hbBB), by rw [pair_comm]; exact hK23_a1 b hbBB⟩
          · exact mem_filter.mpr ⟨mem_univ _, fun h => ha2_not_BB (h ▸ hbBB), by rw [pair_comm]; exact hK23_a2 b hbBB⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c b, hb4_e, card_pair ha2_ne_a1.symm]
      have hNb1_2 : Nb1.card = 2 := hNb_card b1 (mem_insert_self b1 _)
      have hNb2_2 : Nb2.card = 2 := hNb_card b2 (mem_insert_of_mem (mem_singleton_self b2))
      have hNb_out : ∀ b ∈ ({b1, b2} : Block), ∀ w ∈ (univ.filter fun w => w ≠ b ∧ ({b, w} : Block) ∈ Grem L M) \ {a1, a2},
          w ∉ H5 L := fun b hb w hw hwH5 => by
        have hbBB : b ∈ BB := by simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl; exact hb1_e.2; exact hb2_e.2
        have hw' := mem_sdiff.mp hw
        have hwa : w ≠ a1 ∧ w ≠ a2 := by simpa [mem_insert, mem_singleton, not_or] using hw'.2
        rw [← hBeq_H5, hB_split, mem_insert, mem_insert] at hwH5
        rcases hwH5 with rfl | rfl | hwBB
        · exact hwa.1 rfl
        · exact hwa.2 rfl
        · exact hBB_ind b hbBB w hwBB (mem_filter.mp hw'.1).2.2
      -- Every w ∈ (Nb1 \ {v4}) ∪ (Nb2 \ {v4}) has d3 = 5 ⇒ covered in ALL 4 colors of Bcol!
      -- And (Nb1 \ {v4}) and (Nb2 \ {v4}) are disjoint (d2 = 1)!
      set P5_1 := Nb1.erase v4
      set P5_2 := Nb2.erase v4
      have hP5_1_all : ∀ w ∈ P5_1, deg (L3 L) w = 5 ∧ ∀ c ∈ Bcol, w ∈ Cset (L3 L) c3 c := fun w hw => by
        have hwe := mem_erase.mp hw
        have hd5 := hd3_five_of_not w (hNb_out b1 (mem_insert_self b1 _) w hwe.2) hwe.1
        exact ⟨hd5, (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb1_4
          (mem_filter.mp (mem_sdiff.mp hwe.2).1).2.2 hd5).1⟩
      have hP5_2_all : ∀ w ∈ P5_2, deg (L3 L) w = 5 ∧ ∀ c ∈ Bcol, w ∈ Cset (L3 L) c3 c := fun w hw => by
        have hwe := mem_erase.mp hw
        have hd5 := hd3_five_of_not w (hNb_out b2 (mem_insert_of_mem (mem_singleton_self b2)) w hwe.2) hwe.1
        refine ⟨hd5, fun c hcB => (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb2_4
          (mem_filter.mp (mem_sdiff.mp hwe.2).1).2.2 hd5).1 c (hCfb2_eq.symm ▸ hcB)⟩
      have hdisj_P5_12 : Disjoint P5_1 P5_2 := by
        rw [disjoint_left]; intro w h1 h2
        have huniq := (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb1_4
          (mem_filter.mp (mem_sdiff.mp (mem_erase.mp h1).2).1).2.2 (hP5_1_all w h1).1).2 b2
          (mem_filter.mp (mem_sdiff.mp (mem_erase.mp h2).2).1).2.2
        exact hb12 huniq.symm
      have hP5_12_le2 : P5_1.card + P5_2.card ≤ 2 := by
        rw [← card_union_of_disjoint hdisj_P5_12]
        have hsub : P5_1 ∪ P5_2 ⊆ univ.filter (fun w => ∀ c ∈ Bcol, w ∈ Cset (L3 L) c3 c) := fun w hw =>
          mem_filter.mpr ⟨mem_univ w, (mem_union.mp hw).elim (fun h => (hP5_1_all w h).2) (fun h => (hP5_2_all w h).2)⟩
        exact (card_le_card hsub).trans (card_all4_le_two hlin hle3 hc3 hpair Bcol hB4)
      -- Therefore v4 ∈ Nb1 AND v4 ∈ Nb2, and P5_1.card = 1, P5_2.card = 1!
      have hv4_in_1 : v4 ∈ Nb1 := by
        by_contra hnot
        have h1 : P5_1.card = 2 := by dsimp only [P5_1]; rw [erase_eq_of_notMem hnot, hNb1_2]
        have h2 : 1 ≤ P5_2.card := by
          dsimp only [P5_2]; by_cases h : v4 ∈ Nb2
          · rw [card_erase_of_mem h, hNb2_2]
          · rw [erase_eq_of_notMem h, hNb2_2]; omega
        omega
      have hv4_in_2 : v4 ∈ Nb2 := by
        by_contra hnot
        have h2 : P5_2.card = 2 := by dsimp only [P5_2]; rw [erase_eq_of_notMem hnot, hNb2_2]
        have h1 : P5_1.card = 1 := by dsimp only [P5_1]; rw [card_erase_of_mem hv4_in_1, hNb1_2]
        omega
      have hP5_1_1 : P5_1.card = 1 := by rw [card_erase_of_mem hv4_in_1, hNb1_2]
      have hP5_2_1 : P5_2.card = 1 := by rw [card_erase_of_mem hv4_in_2, hNb2_2]
      have hGb1_v4 : ({b1, v4} : Block) ∈ Grem L M := (mem_filter.mp (mem_sdiff.mp hv4_in_1).1).2.2
      have hGb2_v4 : ({b2, v4} : Block) ∈ Grem L M := (mem_filter.mp (mem_sdiff.mp hv4_in_2).1).2.2
      -- Since P5_1 ∪ P5_2 ALREADY has size 2 inside All4(Bcol), v4 cannot be covered in all 4 colors of Bcol!
      have hv4_not_all4 : ∃ c ∈ Bcol, v4 ∉ Cset (L3 L) c3 c := by
        by_contra hall; push Not at hall
        have hsub : insert v4 (P5_1 ∪ P5_2) ⊆ univ.filter (fun w => ∀ c ∈ Bcol, w ∈ Cset (L3 L) c3 c) := fun w hw => by
          rcases mem_insert.mp hw with rfl | hw'
          · exact mem_filter.mpr ⟨mem_univ _, hall⟩
          · exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hw').elim (fun h => (hP5_1_all w h).2) (fun h => (hP5_2_all w h).2)⟩
        have hv4_not : v4 ∉ P5_1 ∪ P5_2 := by simp [P5_1, P5_2]
        have hle := (card_le_card hsub).trans (card_all4_le_two hlin hle3 hc3 hpair Bcol hB4)
        rw [card_insert_of_notMem hv4_not, card_union_of_disjoint hdisj_P5_12, hP5_1_1, hP5_2_1] at hle; omega
      obtain ⟨cv4, hcv4_B, hv4_notC⟩ := hv4_not_all4
      -- v4 is NOT free in cv4 (Move 1 at b1), so v4 is matched in cv4 to some z ∈ H5 (Move 2 at b1)!
      have hv4_m_cv4 : deg (M cv4) v4 = 1 := by
        have hne0 : deg (M cv4) v4 ≠ 0 := fun h0 =>
          no_addable_edge_of_min hV4 hmin hGb1_v4 hb1_4 (mem_filter.mp hcv4_B).2.1
            (mem_sdiff.mpr ⟨mem_univ v4, hv4_notC⟩) (mem_filter.mp hcv4_B).2.2 h0
        have := deg_matching_le_one (hV4.1.2.1 cv4) v4; omega
      -- Also deg_{G'}(v4) ≥ 2 (adj to b1 and b2) and d2(v4) = 3 ⇒ h(v4) = 1 (cv4 is v4's ONLY matched edge!).
      have hv4_deg2 : 2 ≤ deg (Grem L M) v4 := by
        have hsub : ({({b1, v4} : Block), ({b2, v4} : Block)} : Space) ⊆ inc (Grem L M) v4 := fun e he => by
          simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨hGb1_v4, mem_insert_of_mem (mem_singleton_self v4)⟩
          · exact mem_filter.mpr ⟨hGb2_v4, mem_insert_of_mem (mem_singleton_self v4)⟩
        have hne : ({b1, v4} : Block) ≠ {b2, v4} := fun h => by
          have hb1v4 : b1 ≠ v4 := fun heq => hv4_notH5 (heq ▸ hB_H5 (hBB_B hb1_e.2))
          have hm : b1 ∈ ({b2, v4} : Block) := h ▸ mem_insert_self b1 _
          simp [hb12, hb1v4] at hm
        exact (card_pair hne).symm ▸ card_le_card hsub
      have hv4_h1 : ∑ c : Fin 8, deg (M c) v4 = 1 := by
        have h1 := deg_Grem_add_sum_M hV4.1 v4
        have h2 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v4
        have h3 := single_le_sum (f := fun c : Fin 8 => deg (M c) v4) (fun _ _ => Nat.zero_le _) (mem_univ cv4)
        omega
      -- Therefore v4 is covered in the other 3 colors of Bcol!
      have hv4_cov_B3 : (Bcol.filter fun c => v4 ∈ Cset (L3 L) c3 c).card = 3 := by
        have hsub : Bcol.erase cv4 ⊆ Bcol.filter (fun c => v4 ∈ Cset (L3 L) c3 c) := fun c hc => by
          have hc' := mem_erase.mp hc; refine mem_filter.mpr ⟨hc'.2, ?_⟩
          by_contra hnot
          have h0 : deg (M c) v4 = 0 := by
            have hle := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) v4) (fun _ _ => Nat.zero_le _)
              (mem_univ c) (mem_univ cv4) hc'.1
            omega
          exact no_addable_edge_of_min hV4 hmin hGb1_v4 hb1_4 (mem_filter.mp hc'.2).2.1
            (mem_sdiff.mpr ⟨mem_univ v4, hnot⟩) (mem_filter.mp hc'.2).2.2 h0
        have hle3 : (Bcol.filter fun c => v4 ∈ Cset (L3 L) c3 c).card ≤ 3 := by
          have hsub2 : Bcol.filter (fun c => v4 ∈ Cset (L3 L) c3 c) ⊆ Bcol.erase cv4 := fun c hc =>
            mem_erase.mpr ⟨fun h => hv4_notC (h ▸ (mem_filter.mp hc).2), (mem_filter.mp hc).1⟩
          exact (card_le_card hsub2).trans (by rw [card_erase_of_mem hcv4_B, hB4])
        have hge3 := card_le_card hsub; rw [card_erase_of_mem hcv4_B, hB4] at hge3; omega
      -- And v4's unique matched edge in cv4 MUST be {v4, v0}!
      have hv4_m_v0 : ({v4, v0} : Block) ∈ M cv4 := by
        obtain ⟨e, heM, hv4e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 cv4) v4).mp hv4_m_cv4
        obtain ⟨z, hzv4, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 cv4 heM)).2 hv4e
        have hzb1 : z ≠ b1 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 cv4) z).mp (mem_filter.mp hcv4_B).2.2 {v4, z} heM
            (mem_insert_of_mem (mem_singleton_self z))
        have hzb2 : z ≠ b2 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 cv4) z).mp (Cfree_deg0 (hCfb2_eq.symm ▸ hcv4_B))
            {v4, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hb1v4 : b1 ≠ v4 := fun h => hv4_notH5 (h ▸ hB_H5 (hBB_B hb1_e.2))
        have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hb1v4 hzv4.symm hzb1.symm hGb1_v4 heM hb1_4 hcv4_B).1
        -- Also z ≠ a1, a2 because h(a1) = h(a2) = 1 is already used by {a1, a2} ∈ M c_a!
        obtain ⟨ca, _, hca⟩ := ha1_m_B
        have hza1 : z ≠ a1 := fun h => by
          subst h
          have hsum1 : ∑ i : Fin 8, deg (M i) z = 1 := by
            have := deg_Grem_add_sum_M hV4.1 z; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z; omega
          have h1 : deg (M cv4) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 cv4) z).mpr ⟨{v4, z}, heM, mem_insert_of_mem (mem_singleton_self z)⟩
          have h2 : deg (M ca) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 ca) z).mpr ⟨{z, a2}, hca, mem_insert_self z _⟩
          have hcc : cv4 = ca := by
            by_contra hne
            have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) z) (fun _ _ => Nat.zero_le _) (mem_univ cv4) (mem_univ ca) hne
            omega
          subst hcc
          have hne_e : ({v4, z} : Block) ≠ {z, a2} := fun heq => hv4_notH5 (by
            have hm : v4 ∈ ({z, a2} : Block) := heq ▸ mem_insert_self v4 _
            simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hB_H5 ha1B; exact hB_H5 ha2B)
          exact disjoint_left.mp (hV4.1.2.1 cv4 {v4, z} heM {z, a2} hca hne_e) (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_self z _)
        have hza2 : z ≠ a2 := fun h => by
          subst h
          have hsum1 : ∑ i : Fin 8, deg (M i) z = 1 := by
            have := deg_Grem_add_sum_M hV4.1 z; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z; omega
          have h1 : deg (M cv4) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 cv4) z).mpr ⟨{v4, z}, heM, mem_insert_of_mem (mem_singleton_self z)⟩
          have h2 : deg (M ca) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 ca) z).mpr ⟨{a1, z}, hca, mem_insert_of_mem (mem_singleton_self z)⟩
          have hcc : cv4 = ca := by
            by_contra hne
            have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) z) (fun _ _ => Nat.zero_le _) (mem_univ cv4) (mem_univ ca) hne
            omega
          subst hcc
          have hne_e : ({v4, z} : Block) ≠ {a1, z} := fun heq => hv4_notH5 (by
            have hm : v4 ∈ ({a1, z} : Block) := heq ▸ mem_insert_self v4 _
            simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hB_H5 ha1B; exact hB_H5 ha2B)
          exact disjoint_left.mp (hV4.1.2.1 cv4 {v4, z} heM {a1, z} hca hne_e) (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_of_mem (mem_singleton_self z))
        rw [← hBeq_H5, hB_split, hBB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
        rcases hzH5 with rfl | rfl | rfl | rfl | rfl
        · exact (hza1 rfl).elim
        · exact (hza2 rfl).elim
        · exact heM
        · exact (hzb1 rfl).elim
        · exact (hzb2 rfl).elim
      -- Therefore v4 ∉ N_{G'}(a1), v4 ∉ N_{G'}(a2) (by hno_both4), AND v4 ∉ N_{G'}(v0) (already matched to v0 in cv4)!
      -- So ALL 6 vertices of P5 = Out.erase v4 are partitioned into:
      --   P5_1 (1 vertex, cov_B = 4), P5_2 (1 vertex, cov_B = 4),
      --   Na1 (1 vertex, cov_A = 4 ⇒ cov_B = 1), Na2 (1 vertex, cov_A = 4 ⇒ cov_B = 1),
      --   Nv0 (2 vertices, cov_B ≥ 3 each)!
      -- Sum of cov_B over all 12 vertices ≥ 3 (a1) + 3 (a2) + 3 (v4) + 4 + 4 + 1 + 1 + 3 + 3 = 25 > 24!!
      set Na1 := (univ.filter fun w : Fin 12 => w ≠ a1 ∧ ({a1, w} : Block) ∈ Grem L M) \ BB
      set Na2 := (univ.filter fun w : Fin 12 => w ≠ a2 ∧ ({a2, w} : Block) ∈ Grem L M) \ BB
      set Nv0 := (univ.filter fun w : Fin 12 => w ≠ v0 ∧ ({v0, w} : Block) ∈ Grem L M) \ {a1, a2}
      have hNa1_1 : Na1.card = 1 := by
        have hsub : BB ⊆ univ.filter (fun w => w ≠ a1 ∧ ({a1, w} : Block) ∈ Grem L M) := fun w hw =>
          mem_filter.mpr ⟨mem_univ w, fun h => ha1_not_BB (h ▸ hw), hK23_a1 w hw⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c a1, ha1_4, hBB3]
      have hNa2_1 : Na2.card = 1 := by
        have hsub : BB ⊆ univ.filter (fun w => w ≠ a2 ∧ ({a2, w} : Block) ∈ Grem L M) := fun w hw =>
          mem_filter.mpr ⟨mem_univ w, fun h => ha2_not_BB (h ▸ hw), hK23_a2 w hw⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c a2, ha2_4, hBB3]
      have hNv0_2 : Nv0.card = 2 := by
        have hsub : ({a1, a2} : Block) ⊆ univ.filter (fun w => w ≠ v0 ∧ ({v0, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hv0_ne_a1.symm, by rw [pair_comm]; exact hK23_a1 v0 hv0BB⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv0_ne_a2.symm, by rw [pair_comm]; exact hK23_a2 v0 hv0BB⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c v0, hv0_4, card_pair ha2_ne_a1.symm]
      have hNa1_d5 : ∀ w ∈ Na1, deg (L3 L) w = 5 := fun w hw => by
        have hw' := mem_sdiff.mp hw; have hG := (mem_filter.mp hw'.1).2.2
        have hw_notH5 : w ∉ H5 L := fun hwH => by
          rw [← hBeq_H5, hB_split, mem_insert, mem_insert] at hwH
          rcases hwH with rfl | rfl | hwBB
          · exact (mem_filter.mp hw'.1).2.1 rfl
          · exact (mem_sdiff.mp hG).2 (mem_biUnion.mpr ⟨ha1_m_B.choose, mem_univ _, ha1_m_B.choose_spec.2⟩)
          · exact hw'.2 hwBB
        have hw_nev4 : w ≠ v4 := fun h => hno_both4 w a1 b1 ha1B (hBB_B hb1_e.2) hA4 hB4 hdisj_AB hG (h ▸ hGb1_v4)
        exact hd3_five_of_not w hw_notH5 hw_nev4
      have hNa2_d5 : ∀ w ∈ Na2, deg (L3 L) w = 5 := fun w hw => by
        have hw' := mem_sdiff.mp hw; have hG := (mem_filter.mp hw'.1).2.2
        have hw_notH5 : w ∉ H5 L := fun hwH => by
          rw [← hBeq_H5, hB_split, mem_insert, mem_insert] at hwH
          rcases hwH with rfl | rfl | hwBB
          · obtain ⟨ca, _, hca⟩ := ha1_m_B
            exact (mem_sdiff.mp hG).2 (mem_biUnion.mpr ⟨ca, mem_univ ca, by rw [pair_comm]; exact hca⟩)
          · exact (mem_filter.mp hw'.1).2.1 rfl
          · exact hw'.2 hwBB
        have hw_nev4 : w ≠ v4 := fun h => hno_both4 w a2 b1 ha2B (hBB_B hb1_e.2) (by rw [hCfa2_eq, hA4]) hB4
          (by rw [hCfa2_eq]; exact hdisj_AB) hG (h ▸ hGb1_v4)
        exact hd3_five_of_not w hw_notH5 hw_nev4
      have hNv0_d5 : ∀ w ∈ Nv0, deg (L3 L) w = 5 := fun w hw => by
        have hw' := mem_sdiff.mp hw; have hG := (mem_filter.mp hw'.1).2.2
        have hw_notH5 : w ∉ H5 L := fun hwH => by
          have hne : w ≠ a1 ∧ w ≠ a2 := by simpa [mem_insert, mem_singleton, not_or] using hw'.2
          rw [← hBeq_H5, hB_split, mem_insert, mem_insert] at hwH
          rcases hwH with rfl | rfl | hwBB; exact hne.1 rfl; exact hne.2 rfl; exact hBB_ind v0 hv0BB w hwBB hG
        have hw_nev4 : w ≠ v4 := fun h =>
          (mem_sdiff.mp hG).2 (mem_biUnion.mpr ⟨cv4, mem_univ cv4, by rw [h, pair_comm]; exact hv4_m_v0⟩)
        exact hd3_five_of_not w hw_notH5 hw_nev4
      -- Count total covered slots in Bcol (must equal 4 * 6 = 24)!
      have hsum_Bcol_24 : ∑ w : Fin 12, (Bcol.filter fun c => w ∈ Cset (L3 L) c3 c).card = 24 := by
        have hswap : ∑ w : Fin 12, (Bcol.filter fun c => w ∈ Cset (L3 L) c3 c).card =
            ∑ c ∈ Bcol, (Cset (L3 L) c3 c).card := by
          simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]
          refine sum_congr rfl fun c _ => ?_; rw [← sum_filter]; congr 1; ext w; simp
        rw [hswap, sum_congr rfl fun c _ => card_Cset_eq_six hle3 hc3 hpair c, sum_const, smul_eq_mul, hB4]
      -- The 6 sets {a1, a2}, {v4}, P5_1, P5_2, Na1, Na2, Nv0 are pairwise disjoint!
      -- Even simpler: let Wbig = {a1, a2, v4} ∪ P5_1 ∪ P5_2 ∪ Na1 ∪ Na2 ∪ Nv0; check disjointness via unique G'-neighbor of P5!
      have hdisj_of_u : ∀ {u1 u2 : Fin 12} {S1 S2 : Block}, u1 ≠ u2 →
          (∀ w ∈ S1, deg (L3 L) w = 5 ∧ ({u1, w} : Block) ∈ Grem L M) →
          (∀ w ∈ S2, deg (L3 L) w = 5 ∧ ({u2, w} : Block) ∈ Grem L M) →
          deg (Grem L M) u1 = 4 → Disjoint S1 S2 := fun hu12 h1 h2 hu1_4 => by
        rw [disjoint_left]; intro w hw1 hw2
        exact hu12 ((cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hu1_4 (h1 w hw1).2 (h1 w hw1).1).2 _ (h2 w hw2).2).symm
      have hP5_1_G : ∀ w ∈ P5_1, deg (L3 L) w = 5 ∧ ({b1, w} : Block) ∈ Grem L M := fun w hw =>
        ⟨(hP5_1_all w hw).1, (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2.2⟩
      have hP5_2_G : ∀ w ∈ P5_2, deg (L3 L) w = 5 ∧ ({b2, w} : Block) ∈ Grem L M := fun w hw =>
        ⟨(hP5_2_all w hw).1, (mem_filter.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2.2⟩
      have hNa1_G : ∀ w ∈ Na1, deg (L3 L) w = 5 ∧ ({a1, w} : Block) ∈ Grem L M := fun w hw =>
        ⟨hNa1_d5 w hw, (mem_filter.mp (mem_sdiff.mp hw).1).2.2⟩
      have hNa2_G : ∀ w ∈ Na2, deg (L3 L) w = 5 ∧ ({a2, w} : Block) ∈ Grem L M := fun w hw =>
        ⟨hNa2_d5 w hw, (mem_filter.mp (mem_sdiff.mp hw).1).2.2⟩
      have hNv0_G : ∀ w ∈ Nv0, deg (L3 L) w = 5 ∧ ({v0, w} : Block) ∈ Grem L M := fun w hw =>
        ⟨hNv0_d5 w hw, (mem_filter.mp (mem_sdiff.mp hw).1).2.2⟩
      -- Lower bound ∑_{w ∈ univ} cov_B(w) by summing over the 6 disjoint pieces (each ≤ ∑_{w ∈ univ})!
      let fB : Fin 12 → ℕ := fun w => (Bcol.filter fun c => w ∈ Cset (L3 L) c3 c).card
      have hf_a1 : fB a1 = 3 := by
        have hsub : univ.filter (fun c : Fin 8 => a1 ∈ Cset (L3 L) c3 c) ⊆ Bcol := fun c hc =>
          (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_left fun hcA =>
            (mem_sdiff.mp (mem_filter.mp hcA).2.1).2 (mem_filter.mp hc).2
        have heq : Bcol.filter (fun c => a1 ∈ Cset (L3 L) c3 c) = univ.filter (fun c => a1 ∈ Cset (L3 L) c3 c) := by
          ext c; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hsub (mem_filter.mpr ⟨mem_univ c, h⟩), h⟩⟩
        dsimp only [fB]; rw [heq, card_covered_colors_eq_deg hc3 a1, ha1_d3]
      have hf_a2 : fB a2 = 3 := by
        have hsub : univ.filter (fun c : Fin 8 => a2 ∈ Cset (L3 L) c3 c) ⊆ Bcol := fun c hc =>
          (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_left fun hcA =>
            (mem_sdiff.mp (Cfree_Uset (hCfa2_eq.symm ▸ hcA))).2 (mem_filter.mp hc).2
        have heq : Bcol.filter (fun c => a2 ∈ Cset (L3 L) c3 c) = univ.filter (fun c => a2 ∈ Cset (L3 L) c3 c) := by
          ext c; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨hsub (mem_filter.mpr ⟨mem_univ c, h⟩), h⟩⟩
        dsimp only [fB]; rw [heq, card_covered_colors_eq_deg hc3 a2, ha2_d3]
      have hf_P5_1 : ∑ w ∈ P5_1, fB w = 4 := by
        have hpt : ∀ w ∈ P5_1, fB w = 4 := fun w hw => by
          dsimp only [fB]; rw [filter_true_of_mem (fun c hc => (hP5_1_all w hw).2 c hc), hB4]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hP5_1_1]
      have hf_P5_2 : ∑ w ∈ P5_2, fB w = 4 := by
        have hpt : ∀ w ∈ P5_2, fB w = 4 := fun w hw => by
          dsimp only [fB]; rw [filter_true_of_mem (fun c hc => (hP5_2_all w hw).2 c hc), hB4]
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hP5_2_1]
      have hf_Na1 : 1 ≤ ∑ w ∈ Na1, fB w := by
        have hpt : ∀ w ∈ Na1, 1 ≤ fB w := fun w hw => by
          have hd5 := hNa1_d5 w hw
          have hcov5 := card_covered_colors_eq_deg hc3 w
          have hsub : univ.filter (fun c : Fin 8 => w ∈ Cset (L3 L) c3 c) ⊆ Acol ∪ Bcol.filter (fun c => w ∈ Cset (L3 L) c3 c) :=
            fun c hc => by
              rcases mem_union.mp (hAB_univ.symm ▸ mem_univ c) with hA | hB
              · exact mem_union_left _ hA
              · exact mem_union_right _ (mem_filter.mpr ⟨hB, (mem_filter.mp hc).2⟩)
          have hle := (card_le_card hsub).trans (card_union_le _ _); rw [hcov5, hd5, hA4] at hle; dsimp only [fB]; omega
        calc 1 = ∑ _w ∈ Na1, 1 := by rw [sum_const, smul_eq_mul, hNa1_1]
          _ ≤ ∑ w ∈ Na1, fB w := sum_le_sum hpt
      have hf_Na2 : 1 ≤ ∑ w ∈ Na2, fB w := by
        have hpt : ∀ w ∈ Na2, 1 ≤ fB w := fun w hw => by
          have hd5 := hNa2_d5 w hw
          have hcov5 := card_covered_colors_eq_deg hc3 w
          have hsub : univ.filter (fun c : Fin 8 => w ∈ Cset (L3 L) c3 c) ⊆ Acol ∪ Bcol.filter (fun c => w ∈ Cset (L3 L) c3 c) :=
            fun c hc => by
              rcases mem_union.mp (hAB_univ.symm ▸ mem_univ c) with hA | hB
              · exact mem_union_left _ hA
              · exact mem_union_right _ (mem_filter.mpr ⟨hB, (mem_filter.mp hc).2⟩)
          have hle := (card_le_card hsub).trans (card_union_le _ _); rw [hcov5, hd5, hA4] at hle; dsimp only [fB]; omega
        calc 1 = ∑ _w ∈ Na2, 1 := by rw [sum_const, smul_eq_mul, hNa2_1]
          _ ≤ ∑ w ∈ Na2, fB w := sum_le_sum hpt
      have hf_Nv0 : 6 ≤ ∑ w ∈ Nv0, fB w := by
        have hpt : ∀ w ∈ Nv0, 3 ≤ fB w := fun w hw => by
          have hsub : Cfree L c3 M v0 ⊆ Bcol.filter (fun c => w ∈ Cset (L3 L) c3 c) := fun c hc =>
            mem_filter.mpr ⟨hCf0_sub hc, (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hv0_4
              (hNv0_G w hw).2 (hNv0_G w hw).1).1 c hc⟩
          have h3 : (Cfree L c3 M v0).card = 3 := by rw [hCfree_card v0 hv0B, hv0_d3]
          dsimp only [fB]; exact h3 ▸ card_le_card hsub
        calc 6 = ∑ _w ∈ Nv0, 3 := by rw [sum_const, smul_eq_mul, hNv0_2]
          _ ≤ ∑ w ∈ Nv0, fB w := sum_le_sum hpt
      -- Build the disjoint union U_all = ({a1, a2, v4} ∪ P5_1 ∪ P5_2 ∪ Na1 ∪ Na2 ∪ Nv0)!
      have hdisj_base : ∀ S : Block, (∀ w ∈ S, deg (L3 L) w = 5) → Disjoint ({a1, a2, v4} : Block) S := fun S hS => by
        rw [disjoint_left]; intro w hw1 hw2
        have h5 := hS w hw2
        simp only [mem_insert, mem_singleton] at hw1
        rcases hw1 with rfl | rfl | rfl <;> omega
      have hbase_sum : ∑ w ∈ ({a1, a2, v4} : Block), fB w = 9 := by
        have ha1v4 : a1 ≠ v4 := fun h => hv4_notH5 (h ▸ hB_H5 ha1B)
        have ha2v4 : a2 ≠ v4 := fun h => hv4_notH5 (h ▸ hB_H5 ha2B)
        rw [sum_insert (by simp [ha2_ne_a1.symm, ha1v4]), sum_pair ha2v4, hf_a1, hf_a2]
        dsimp only [fB]; rw [hv4_cov_B3]
        rfl
      have hd_12 : Disjoint P5_1 P5_2 := hdisj_P5_12
      have hd_1a1 : Disjoint P5_1 Na1 := hdisj_of_u (fun (h : b1 = a1) => ha1_not_BB (h ▸ hb1_e.2)) hP5_1_G hNa1_G hb1_4
      have hd_1a2 : Disjoint P5_1 Na2 := hdisj_of_u (fun (h : b1 = a2) => ha2_not_BB (h ▸ hb1_e.2)) hP5_1_G hNa2_G hb1_4
      have hd_1v0 : Disjoint P5_1 Nv0 := hdisj_of_u hb1_e.1 hP5_1_G hNv0_G hb1_4
      have hd_2a1 : Disjoint P5_2 Na1 := hdisj_of_u (fun (h : b2 = a1) => ha1_not_BB (h ▸ hb2_e.2)) hP5_2_G hNa1_G hb2_4
      have hd_2a2 : Disjoint P5_2 Na2 := hdisj_of_u (fun (h : b2 = a2) => ha2_not_BB (h ▸ hb2_e.2)) hP5_2_G hNa2_G hb2_4
      have hd_2v0 : Disjoint P5_2 Nv0 := hdisj_of_u hb2_e.1 hP5_2_G hNv0_G hb2_4
      have hd_a1a2 : Disjoint Na1 Na2 := hdisj_of_u ha2_ne_a1.symm hNa1_G hNa2_G ha1_4
      have hd_a1v0 : Disjoint Na1 Nv0 := hdisj_of_u hv0_ne_a1.symm hNa1_G hNv0_G ha1_4
      have hd_a2v0 : Disjoint Na2 Nv0 := hdisj_of_u hv0_ne_a2.symm hNa2_G hNv0_G ha2_4
      set Uall := ((((({a1, a2, v4} : Block) ∪ P5_1) ∪ P5_2) ∪ Na1) ∪ Na2) ∪ Nv0
      have hUsum : ∑ w ∈ Uall, fB w = (∑ w ∈ ({a1, a2, v4} : Block), fB w) +
          (∑ w ∈ P5_1, fB w) + (∑ w ∈ P5_2, fB w) + (∑ w ∈ Na1, fB w) + (∑ w ∈ Na2, fB w) + (∑ w ∈ Nv0, fB w) := by
        dsimp only [Uall]
        have hd_base_P1 : Disjoint ({a1, a2, v4} : Block) P5_1 := hdisj_base P5_1 (fun w h => (hP5_1_all w h).1)
        have hd_base_P2 : Disjoint ({a1, a2, v4} : Block) P5_2 := hdisj_base P5_2 (fun w h => (hP5_2_all w h).1)
        have hd_base_Na1 : Disjoint ({a1, a2, v4} : Block) Na1 := hdisj_base Na1 hNa1_d5
        have hd_base_Na2 : Disjoint ({a1, a2, v4} : Block) Na2 := hdisj_base Na2 hNa2_d5
        have hd_base_Nv0 : Disjoint ({a1, a2, v4} : Block) Nv0 := hdisj_base Nv0 hNv0_d5
        have hd_u5 : Disjoint ((((({a1, a2, v4} : Block) ∪ P5_1) ∪ P5_2) ∪ Na1) ∪ Na2) Nv0 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_base_Nv0, hd_1v0⟩, hd_2v0⟩, hd_a1v0⟩, hd_a2v0⟩
        have hd_u4 : Disjoint (((({a1, a2, v4} : Block) ∪ P5_1) ∪ P5_2) ∪ Na1) Na2 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_base_Na2, hd_1a2⟩, hd_2a2⟩, hd_a1a2⟩
        have hd_u3 : Disjoint ((({a1, a2, v4} : Block) ∪ P5_1) ∪ P5_2) Na1 :=
          disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hd_base_Na1, hd_1a1⟩, hd_2a1⟩
        have hd_u2 : Disjoint (({a1, a2, v4} : Block) ∪ P5_1) P5_2 :=
          disjoint_union_left.mpr ⟨hd_base_P2, hd_12⟩
        rw [sum_union hd_u5, sum_union hd_u4, sum_union hd_u3, sum_union hd_u2, sum_union hd_base_P1]
      have hle24 : ∑ w ∈ Uall, fB w ≤ 24 := (sum_le_sum_of_subset (subset_univ Uall)).trans_eq hsum_Bcol_24
      omega
  -- Remaining case: |H5| = 5 and |B| = 4! B is a 4-cycle!
  have hB4 : B.card = 4 := by have := card_le_card hB_H5; omega
  have hH5rem1 : (H5 L \ B).card = 1 := by rw [card_sdiff_of_subset hB_H5, hH5_5, hB4]
  obtain ⟨other, hother_f⟩ := card_eq_one.mp hH5rem1
  have hother_H5 : other ∈ H5 L := (mem_sdiff.mp (hother_f.symm ▸ mem_singleton_self other)).1
  have hother_notB : other ∉ B := (mem_sdiff.mp (hother_f.symm ▸ mem_singleton_self other)).2
  have hH5_eq_ins : H5 L = insert other B := by
    apply (eq_of_subset_of_card_le (insert_subset hother_H5 hB_H5) _).symm
    rw [card_insert_of_notMem hother_notB, hB4, hH5_5]
  -- Extract the 4-cycle structure of B: pick a1 ∈ B (choosing a1 = v0 if v0 ∈ B!), neighbors b1, b2, opposite a2!
  have hex_a1 : ∃ a1 ∈ B, v0 ∈ B → a1 = v0 := by
    by_cases hv : v0 ∈ B
    · exact ⟨v0, hv, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := hBne; exact ⟨x, hx, fun h => (hv h).elim⟩
  obtain ⟨a1, ha1B, ha1_v0⟩ := hex_a1
  obtain ⟨b1, hb1f, b2, hb2f, hb12⟩ := one_lt_card.mp
    (by have := hB_nbrs a1 ha1B; omega : 1 < (B.filter fun y => y ≠ a1 ∧ ({a1, y} : Block) ∈ Grem L M).card)
  have hb1' := mem_filter.mp hb1f; have hb2' := mem_filter.mp hb2f
  have hBrem1 : (B \ {a1, b1, b2}).card = 1 := by
    have hsub : ({a1, b1, b2} : Block) ⊆ B := fun w hw => by
      simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact ha1B; exact hb1'.1; exact hb2'.1
    rw [card_sdiff_of_subset hsub, card_insert_of_notMem (by simp [hb1'.2.1.symm, hb2'.2.1.symm]), card_pair hb12, hB4]
  obtain ⟨a2, ha2f⟩ := card_eq_one.mp hBrem1
  have ha2m := mem_sdiff.mp (ha2f.symm ▸ mem_singleton_self a2)
  have ha2B : a2 ∈ B := ha2m.1
  have ha2_ne : a2 ≠ a1 ∧ a2 ≠ b1 ∧ a2 ≠ b2 := by simpa [mem_insert, mem_singleton, not_or] using ha2m.2
  have hB_eq : B = {a1, a2, b1, b2} := by
    apply (eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl; exact ha1B; exact ha2B; exact hb1'.1; exact hb2'.1) _).symm
    rw [card_insert_of_notMem (by simp [ha2_ne.1.symm, hb1'.2.1.symm, hb2'.2.1.symm]),
      card_insert_of_notMem (by simp [ha2_ne.2.1, ha2_ne.2.2]), card_pair hb12, hB4]
  have hb12_notG : ({b1, b2} : Block) ∉ Grem L M := fun hG =>
    hno_tri a1 ha1B b1 hb1'.1 b2 hb2'.1 hb1'.2.1.symm hb2'.2.1.symm hb12 hb1'.2.2 hb2'.2.2 hG
  have hGa2_b1 : ({a2, b1} : Block) ∈ Grem L M := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp
      (by have := hB_nbrs b1 hb1'.1; omega : 1 < (B.filter fun w => w ≠ b1 ∧ ({b1, w} : Block) ∈ Grem L M).card)
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have h1 := hu'.1; have h2 := hv'.1
    rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h2 with rfl | rfl | rfl | rfl; exact (huv rfl).elim; rw [pair_comm]; exact hv'.2.2
      · exact (hv'.2.1 rfl).elim
      · exact (hb12_notG hv'.2.2).elim
    · rw [pair_comm]; exact hu'.2.2
    · exact (hu'.2.1 rfl).elim
    · exact (hb12_notG hu'.2.2).elim
  have hGa2_b2 : ({a2, b2} : Block) ∈ Grem L M := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp
      (by have := hB_nbrs b2 hb2'.1; omega : 1 < (B.filter fun w => w ≠ b2 ∧ ({b2, w} : Block) ∈ Grem L M).card)
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have h1 := hu'.1; have h2 := hv'.1
    rw [hB_eq, mem_insert, mem_insert, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl
    · rcases h2 with rfl | rfl | rfl | rfl; exact (huv rfl).elim; rw [pair_comm]; exact hv'.2.2
      · exact (hb12_notG (by rw [pair_comm]; exact hv'.2.2)).elim
      · exact (hv'.2.1 rfl).elim
    · rw [pair_comm]; exact hu'.2.2
    · exact (hb12_notG (by rw [pair_comm]; exact hu'.2.2)).elim
    · exact (hu'.2.1 rfl).elim
  have ha1_4 : deg (Grem L M) a1 = 4 := (mem_filter.mp (hBT ha1B)).2
  have ha2_4 : deg (Grem L M) a2 = 4 := (mem_filter.mp (hBT ha2B)).2
  have hb1_4 : deg (Grem L M) b1 = 4 := (mem_filter.mp (hBT hb1'.1)).2
  have hb2_4 : deg (Grem L M) b2 = 4 := (mem_filter.mp (hBT hb2'.1)).2
  have hG_nbr_c : ∀ u : Fin 12, (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ Grem L M).card = deg (Grem L M) u := fun u => by
    have heq : (univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ Grem L M) =
        univ.filter fun w : Fin 12 => w ≠ u ∧ ({u, w} : Block) ∈ E2 L ∧ ∀ c : Fin 8, ({u, w} : Block) ∉ M c := by
      ext w; simp only [Grem, mem_filter, mem_sdiff, mem_biUnion, mem_univ, true_and, not_exists]
    rw [heq, card_Grem_nbrs]
  -- Every vertex in {a2, b1, b2} has d3 = 3!
  have ha2_d3 : deg (L3 L) a2 = 3 := hd3_H5_ne a2 (hB_H5 ha2B) (fun h => ha2_ne.1 (h.trans (ha1_v0 (h ▸ ha2B)).symm))
  have hb1_d3 : deg (L3 L) b1 = 3 := hd3_H5_ne b1 (hB_H5 hb1'.1) (fun h => hb1'.2.1 (h.trans (ha1_v0 (h ▸ hb1'.1)).symm))
  have hb2_d3 : deg (L3 L) b2 = 3 := hd3_H5_ne b2 (hB_H5 hb2'.1) (fun h => hb2'.2.1 (h.trans (ha1_v0 (h ▸ hb2'.1)).symm))
  set Acol := Cfree L c3 M a2
  set Bcol := Cfree L c3 M b1
  have hA4 : Acol.card = 4 := by rw [hCfree_card a2 ha2B, ha2_d3]
  have hB4 : Bcol.card = 4 := by rw [hCfree_card b1 hb1'.1, hb1_d3]
  have hdisj_AB : Disjoint Acol Bcol := hB_disj a2 ha2B b1 hb1'.1 hGa2_b1
  have hAB_univ : Acol ∪ Bcol = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint hdisj_AB, hA4, hB4, Fintype.card_fin])
  have hCfb2_eq : Cfree L c3 M b2 = Bcol := by
    have hd := hB_disj a2 ha2B b2 hb2'.1 hGa2_b2
    have hsub : Cfree L c3 M b2 ⊆ Bcol := fun c hc =>
      (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_left (disjoint_right.mp hd hc)
    exact eq_of_subset_of_card_le hsub (by rw [hCfree_card b2 hb2'.1, hb2_d3, hB4])
  -- Helper for any pair (p1, p2) = (a1, a2) or (b1, b2) both having Cfree = Col (size 4), adjacent to (q1, q2):
  -- At most 2 of the 4 extra G'-neighbors of p1, p2 lie in P5, so deg_{G'}(other, {p1, p2}) + deg_{G'}(v4, {p1, p2}) ≥ 2!
  have hdeg_pair_ge2 : ∀ (p1 p2 q1 q2 : Fin 12) (Col : Finset (Fin 8)),
      p1 ≠ p2 → q1 ≠ q2 → p1 ∈ B → p2 ∈ B → q1 ∈ B → q2 ∈ B →
      B = {p1, p2, q1, q2} → Col.card = 4 →
      Cfree L c3 M p1 = Col → Cfree L c3 M p2 = Col →
      ({p1, q1} : Block) ∈ Grem L M → ({p1, q2} : Block) ∈ Grem L M →
      ({p2, q1} : Block) ∈ Grem L M → ({p2, q2} : Block) ∈ Grem L M →
      (if ({p1, other} : Block) ∈ Grem L M then 1 else 0) + (if ({p2, other} : Block) ∈ Grem L M then 1 else 0) +
      (if ({p1, v4} : Block) ∈ Grem L M then 1 else 0) + (if ({p2, v4} : Block) ∈ Grem L M then 1 else 0) ≥ 2 := by
    intro p1 p2 q1 q2 Col hp12 hq12 hp1B hp2B hq1B hq2B hBeq' hCol4 hC1 hC2 h11 h12 h21 h22
    have hp1_4 : deg (Grem L M) p1 = 4 := (mem_filter.mp (hBT hp1B)).2
    have hp2_4 : deg (Grem L M) p2 = 4 := (mem_filter.mp (hBT hp2B)).2
    have hp12_notG : ({p1, p2} : Block) ∉ Grem L M := fun hG => by
      have hd := hB_disj p1 hp1B p2 hp2B hG; rw [hC1, hC2, disjoint_self] at hd; rw [hd] at hCol4; simp at hCol4
    set N1 := (univ.filter fun w : Fin 12 => w ≠ p1 ∧ ({p1, w} : Block) ∈ Grem L M) \ {q1, q2}
    set N2 := (univ.filter fun w : Fin 12 => w ≠ p2 ∧ ({p2, w} : Block) ∈ Grem L M) \ {q1, q2}
    have hN1_2 : N1.card = 2 := by
      have hsub : ({q1, q2} : Block) ⊆ univ.filter (fun w => w ≠ p1 ∧ ({p1, w} : Block) ∈ Grem L M) := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
        · have h2 := (mem_filter.mp (mem_sdiff.mp h11).1).2
          exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h11⟩
        · have h2 := (mem_filter.mp (mem_sdiff.mp h12).1).2
          exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h12⟩
      rw [card_sdiff_of_subset hsub, hG_nbr_c p1, hp1_4, card_pair hq12]
    have hN2_2 : N2.card = 2 := by
      have hsub : ({q1, q2} : Block) ⊆ univ.filter (fun w => w ≠ p2 ∧ ({p2, w} : Block) ∈ Grem L M) := fun w hw => by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl
        · have h2 := (mem_filter.mp (mem_sdiff.mp h21).1).2
          exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h21⟩
        · have h2 := (mem_filter.mp (mem_sdiff.mp h22).1).2
          exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h22⟩
      rw [card_sdiff_of_subset hsub, hG_nbr_c p2, hp2_4, card_pair hq12]
    set X1 := N1 \ {other, v4}
    set X2 := N2 \ {other, v4}
    have hX1_all : ∀ w ∈ X1, deg (L3 L) w = 5 ∧ ∀ c ∈ Col, w ∈ Cset (L3 L) c3 c := fun w hw => by
      have hw1 := mem_sdiff.mp hw; have hw2 := mem_sdiff.mp hw1.1
      have hne_ov : w ≠ other ∧ w ≠ v4 := by simpa [mem_insert, mem_singleton, not_or] using hw1.2
      have hne_q : w ≠ q1 ∧ w ≠ q2 := by simpa [mem_insert, mem_singleton, not_or] using hw2.2
      have hw_notH5 : w ∉ H5 L := fun hwH => by
        rw [hH5_eq_ins, mem_insert] at hwH
        rcases hwH with rfl | hwB
        · exact hne_ov.1 rfl
        · rw [hBeq', mem_insert, mem_insert, mem_insert, mem_singleton] at hwB
          rcases hwB with rfl | rfl | rfl | rfl
          · exact (mem_filter.mp hw2.1).2.1 rfl
          · exact hp12_notG (mem_filter.mp hw2.1).2.2
          · exact hne_q.1 rfl
          · exact hne_q.2 rfl
      have hd5 := hd3_five_of_not w hw_notH5 hne_ov.2
      exact ⟨hd5, fun c hc => (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hp1_4 (mem_filter.mp hw2.1).2.2 hd5).1 c (hC1.symm ▸ hc)⟩
    have hX2_all : ∀ w ∈ X2, deg (L3 L) w = 5 ∧ ∀ c ∈ Col, w ∈ Cset (L3 L) c3 c := fun w hw => by
      have hw1 := mem_sdiff.mp hw; have hw2 := mem_sdiff.mp hw1.1
      have hne_ov : w ≠ other ∧ w ≠ v4 := by simpa [mem_insert, mem_singleton, not_or] using hw1.2
      have hne_q : w ≠ q1 ∧ w ≠ q2 := by simpa [mem_insert, mem_singleton, not_or] using hw2.2
      have hw_notH5 : w ∉ H5 L := fun hwH => by
        rw [hH5_eq_ins, mem_insert] at hwH
        rcases hwH with rfl | hwB
        · exact hne_ov.1 rfl
        · rw [hBeq', mem_insert, mem_insert, mem_insert, mem_singleton] at hwB
          rcases hwB with rfl | rfl | rfl | rfl
          · exact hp12_notG (by rw [pair_comm]; exact (mem_filter.mp hw2.1).2.2)
          · exact (mem_filter.mp hw2.1).2.1 rfl
          · exact hne_q.1 rfl
          · exact hne_q.2 rfl
      have hd5 := hd3_five_of_not w hw_notH5 hne_ov.2
      exact ⟨hd5, fun c hc => (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hp2_4 (mem_filter.mp hw2.1).2.2 hd5).1 c (hC2.symm ▸ hc)⟩
    have hdisj_X : Disjoint X1 X2 := by
      rw [disjoint_left]; intro w h1 h2
      have hu := (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hp1_4
        (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h1).1).1).2.2 (hX1_all w h1).1).2 p2
        (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp h2).1).1).2.2
      exact hp12 hu.symm
    have hX_le2 : X1.card + X2.card ≤ 2 := by
      rw [← card_union_of_disjoint hdisj_X]
      have hsub : X1 ∪ X2 ⊆ univ.filter (fun w => ∀ c ∈ Col, w ∈ Cset (L3 L) c3 c) := fun w hw =>
        mem_filter.mpr ⟨mem_univ w, (mem_union.mp hw).elim (fun h => (hX1_all w h).2) (fun h => (hX2_all w h).2)⟩
      exact (card_le_card hsub).trans (card_all4_le_two hlin hle3 hc3 hpair Col hCol4)
    have hI1 : (N1 ∩ {other, v4}).card ≤ (if ({p1, other} : Block) ∈ Grem L M then 1 else 0) + (if ({p1, v4} : Block) ∈ Grem L M then 1 else 0) := by
      have hne_ov : other ≠ v4 := fun h => hv4_notH5 (h ▸ hother_H5)
      have hsub : N1 ∩ {other, v4} ⊆ ({other, v4} : Block).filter (fun w => ({p1, w} : Block) ∈ Grem L M) := fun w hw => by
        have h := mem_inter.mp hw
        exact mem_filter.mpr ⟨h.2, (mem_filter.mp (mem_sdiff.mp h.1).1).2.2⟩
      have hle := card_le_card hsub
      rw [filter_insert, filter_singleton] at hle; split_ifs at hle ⊢ <;> simp [hne_ov] at hle ⊢ <;> omega
    have hI2 : (N2 ∩ {other, v4}).card ≤ (if ({p2, other} : Block) ∈ Grem L M then 1 else 0) + (if ({p2, v4} : Block) ∈ Grem L M then 1 else 0) := by
      have hne_ov : other ≠ v4 := fun h => hv4_notH5 (h ▸ hother_H5)
      have hsub : N2 ∩ {other, v4} ⊆ ({other, v4} : Block).filter (fun w => ({p2, w} : Block) ∈ Grem L M) := fun w hw => by
        have h := mem_inter.mp hw
        exact mem_filter.mpr ⟨h.2, (mem_filter.mp (mem_sdiff.mp h.1).1).2.2⟩
      have hle := card_le_card hsub
      rw [filter_insert, filter_singleton] at hle; split_ifs at hle ⊢ <;> simp [hne_ov] at hle ⊢ <;> omega
    have hs1 := card_sdiff_add_card_inter N1 {other, v4}
    have hs2 := card_sdiff_add_card_inter N2 {other, v4}
    dsimp only [X1, X2] at hX_le2; omega
  -- Split C4 by whether v0 ∈ B or v0 ∉ B!
  by_cases hv0B : v0 ∈ B
  · -- Subcase C4-A: v0 ∈ B ⇒ a1 = v0, other = u3 (d3 = 3), BA = {v0, a2}, BB = {b1, b2}!
    have ha1_eq : a1 = v0 := ha1_v0 hv0B
    subst a1
    set u3 := other
    have hu3_d3 : deg (L3 L) u3 = 3 := hd3_H5_ne u3 hother_H5 (fun h => hother_notB (h ▸ hv0B))
    have hCf0_sub : Cfree L c3 M v0 ⊆ Acol := fun c hc =>
      (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_right
        (disjoint_left.mp (hB_disj v0 hv0B b1 hb1'.1 hb1'.2.2) hc)
    -- Step 1: v0 is matched in ≥ 2 colors of Bcol, with Move-2 partners in {a2, u3}!
    -- Therefore {v0, a2} ∈ M c1 and {v0, u3} ∈ M c2 for distinct c1, c2 ∈ Bcol!
    set Mv0_B := Bcol.filter fun c => deg (M c) v0 = 1
    have hMv0_ge2 : 2 ≤ Mv0_B.card := by
      have hsub : Bcol ⊆ Mv0_B ∪ (univ.filter fun c => v0 ∈ Cset (L3 L) c3 c) := fun c hcB => by
        by_cases hC : v0 ∈ Cset (L3 L) c3 c
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hC⟩)
        · apply mem_union_left
          have hne0 : deg (M c) v0 ≠ 0 := fun h0 =>
            disjoint_right.mp (hB_disj v0 hv0B b1 hb1'.1 hb1'.2.2) hcB
              (mem_filter.mpr ⟨mem_univ c, mem_sdiff.mpr ⟨mem_univ v0, hC⟩, h0⟩)
          have := deg_matching_le_one (hV4.1.2.1 c) v0; exact mem_filter.mpr ⟨hcB, by omega⟩
      have hcov2 : (univ.filter fun c => v0 ∈ Cset (L3 L) c3 c).card = 2 := by
        rw [card_covered_colors_eq_deg hc3 v0, hv0_d3]
      have := (card_le_card hsub).trans (card_union_le _ _); omega
    have hv0_partner : ∀ c ∈ Mv0_B, ({v0, a2} : Block) ∈ M c ∨ ({v0, u3} : Block) ∈ M c := fun c hc => by
      have hc' := mem_filter.mp hc
      obtain ⟨e, heM, hv0e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) v0).mp hc'.2
      obtain ⟨z, hzv0, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 hv0e
      have hzb1 : z ≠ b1 := fun h => by
        subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (mem_filter.mp hc'.1).2.2 {v0, z} heM
          (mem_insert_of_mem (mem_singleton_self z))
      have hzb2 : z ≠ b2 := fun h => by
        subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (Cfree_deg0 (hCfb2_eq.symm ▸ hc'.1))
          {v0, z} heM (mem_insert_of_mem (mem_singleton_self z))
      have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hb1'.2.1 hzv0.symm hzb1.symm
        (by rw [pair_comm]; exact hb1'.2.2) heM hb1_4 hc'.1).1
      rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
      rcases hzH5 with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr heM
      · exact (hzv0 rfl).elim
      · exact Or.inl heM
      · exact (hzb1 rfl).elim
      · exact (hzb2 rfl).elim
    obtain ⟨cm1, hcm1, cm2, hcm2, hcm12⟩ := one_lt_card.mp (by omega : 1 < Mv0_B.card)
    have hex_c12 : ∃ c1 ∈ Bcol, ∃ c2 ∈ Bcol, c1 ≠ c2 ∧ ({v0, a2} : Block) ∈ M c1 ∧ ({v0, u3} : Block) ∈ M c2 := by
      rcases hv0_partner cm1 hcm1 with h1 | h1 <;> rcases hv0_partner cm2 hcm2 with h2 | h2
      · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
      · exact ⟨cm1, (mem_filter.mp hcm1).1, cm2, (mem_filter.mp hcm2).1, hcm12, h1, h2⟩
      · exact ⟨cm2, (mem_filter.mp hcm2).1, cm1, (mem_filter.mp hcm1).1, hcm12.symm, h2, h1⟩
      · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
    obtain ⟨c1, hc1B, c2, hc2B, hc12, hM_0a, hM_0u⟩ := hex_c12
    have hu3_ge3 : 3 ≤ deg (Grem L M) u3 := by
      have hu3_ne0 : u3 ≠ v0 := fun h => hother_notB (h ▸ hv0B)
      have hu3_neb1 : u3 ≠ b1 := fun h => hother_notB (h ▸ hb1'.1)
      exact (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hb1'.2.1 hu3_ne0.symm hu3_neb1.symm
        (by rw [pair_comm]; exact hb1'.2.2) hM_0u hb1_4 hc2B).2
    have hG_0a_not : ({v0, a2} : Block) ∉ Grem L M := fun hG => (mem_sdiff.mp hG).2 (mem_biUnion.mpr ⟨c1, mem_univ c1, hM_0a⟩)
    have hG_0u_not : ({v0, u3} : Block) ∉ Grem L M := fun hG => (mem_sdiff.mp hG).2 (mem_biUnion.mpr ⟨c2, mem_univ c2, hM_0u⟩)
    -- Also v0 is covered in the other 2 colors of Bcol (c ∈ (Bcol.erase c1).erase c2)!
    have hv0_cov_34 : ∀ c ∈ (Bcol.erase c1).erase c2, v0 ∈ Cset (L3 L) c3 c := fun c hc => by
      have hc2' := (mem_erase.mp hc).1; have hc1' := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcB := (mem_erase.mp (mem_erase.mp hc).2).2
      by_contra hnot
      have h1 : deg (M c) v0 = 1 := by
        have hne0 : deg (M c) v0 ≠ 0 := fun h0 =>
          disjoint_right.mp (hB_disj v0 hv0B b1 hb1'.1 hb1'.2.2) hcB
            (mem_filter.mpr ⟨mem_univ c, mem_sdiff.mpr ⟨mem_univ v0, hnot⟩, h0⟩)
        have := deg_matching_le_one (hV4.1.2.1 c) v0; omega
      rcases hv0_partner c (mem_filter.mpr ⟨hcB, h1⟩) with h | h
      · exact disjoint_left.mp (hV4.1.2.2.1 c c1 hc1') h hM_0a
      · exact disjoint_left.mp (hV4.1.2.2.1 c c2 hc2') h hM_0u
    -- And a2 has h(a2) = 1 (used by {v0, a2} in c1), so a2 is covered in ALL 3 colors of Bcol.erase c1!
    have ha2_cov_B : ∀ c ∈ Bcol.erase c1, a2 ∈ Cset (L3 L) c3 c := fun c hc => by
      have hc' := mem_erase.mp hc
      by_contra hnot
      have hsum1 : ∑ i : Fin 8, deg (M i) a2 = 1 := by
        have := deg_Grem_add_sum_M hV4.1 a2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 a2; omega
      have h1 : deg (M c1) a2 = 1 :=
        (deg_matching_eq_one_iff (hV4.1.2.1 c1) a2).mpr ⟨{v0, a2}, hM_0a, mem_insert_of_mem (mem_singleton_self a2)⟩
      have h0 : deg (M c) a2 = 0 := by
        have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) a2) (fun _ _ => Nat.zero_le _) (mem_univ c) (mem_univ c1) hc'.1
        omega
      exact disjoint_right.mp hdisj_AB hc'.2 (mem_filter.mpr ⟨mem_univ c, mem_sdiff.mpr ⟨mem_univ a2, hnot⟩, h0⟩)
    -- Apply hdeg_pair_ge2 on BB = {b1, b2}: deg(u3, BB) + deg(v4, BB) ≥ 2!
    have hBB_ge2 := hdeg_pair_ge2 b1 b2 v0 a2 Bcol hb12 ha2_ne.1.symm hb1'.1 hb2'.1 hv0B ha2B
      (by rw [hB_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hB4 rfl hCfb2_eq
      (by rw [pair_comm]; exact hb1'.2.2) (by rw [pair_comm]; exact hGa2_b1)
      (by rw [pair_comm]; exact hb2'.2.2) (by rw [pair_comm]; exact hGa2_b2)
    -- Helper: if neither u3 nor v4 touches a2, and v4 does not touch v0, then kill_SA_size6_014 finishes immediately!
    have hkill_if_no_BA : ({a2, u3} : Block) ∉ Grem L M → ({a2, v4} : Block) ∉ Grem L M →
        ({v0, v4} : Block) ∉ Grem L M → False := fun hau hav h0v =>
      kill_SA_size6_014 hsize hlin hcov hle3 hc3 hpair hV4 hmin ha2_ne.1.symm hb12
        ha1_4 ha2_4 hb1_4 hb2_4 hv0_d3 ha2_d3 hb1_d3 hb2_d3 hb1'.2.2 hb2'.2.2 hGa2_b1 hGa2_b2
        (fun w hw1 hw2 hGw => by
          have hw_notH5 : w ∉ H5 L := fun hwH => by
            rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hwH
            rcases hwH with rfl | rfl | rfl | rfl | rfl
            · exact hG_0u_not hGw
            · have h2 := (mem_filter.mp (mem_sdiff.mp hGw).1).2; simp at h2
            · exact hG_0a_not hGw
            · exact hw1 rfl
            · exact hw2 rfl
          exact hd3_five_of_not w hw_notH5 (fun h => h0v (h ▸ hGw)))
        (fun w hw1 hw2 hGw => by
          have hw_notH5 : w ∉ H5 L := fun hwH => by
            rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hwH
            rcases hwH with rfl | rfl | rfl | rfl | rfl
            · exact hau hGw
            · exact hG_0a_not (by rw [pair_comm]; exact hGw)
            · have h2 := (mem_filter.mp (mem_sdiff.mp hGw).1).2; simp at h2
            · exact hw1 rfl
            · exact hw2 rfl
          exact hd3_five_of_not w hw_notH5 (fun h => hav (h ▸ hGw)))
    -- Note: if v4 touches b1 or b2, then v4 cannot touch a2 (hno_both4) OR v0 (hno_v4_both)!
    -- If u3 touches b1 or b2, then u3 cannot touch a2 (hno_both4)!
    have hv4_blocks_BA : (({b1, v4} : Block) ∈ Grem L M ∨ ({b2, v4} : Block) ∈ Grem L M) →
        ({a2, v4} : Block) ∉ Grem L M ∧ ({v0, v4} : Block) ∉ Grem L M := fun hv => by
      rcases hv with h1 | h2
      · exact ⟨fun h => hno_both4 v4 a2 b1 ha2B hb1'.1 hA4 hB4 hdisj_AB h h1,
               fun h => hno_v4_both b1 hv0B hb1'.1 hB4 (hB_disj v0 hv0B b1 hb1'.1 hb1'.2.2) h h1⟩
      · exact ⟨fun h => hno_both4 v4 a2 b2 ha2B hb2'.1 hA4 (by rw [hCfb2_eq, hB4]) (by rw [hCfb2_eq]; exact hdisj_AB) h h2,
               fun h => hno_v4_both b2 hv0B hb2'.1 (by rw [hCfb2_eq, hB4]) (hB_disj v0 hv0B b2 hb2'.1 hb2'.2.2) h h2⟩
    have hu3_blocks_a2 : (({b1, u3} : Block) ∈ Grem L M ∨ ({b2, u3} : Block) ∈ Grem L M) →
        ({a2, u3} : Block) ∉ Grem L M := fun hu h => by
      rcases hu with h1 | h2
      · exact hno_both4 u3 a2 b1 ha2B hb1'.1 hA4 hB4 hdisj_AB h h1
      · exact hno_both4 u3 a2 b2 ha2B hb2'.1 hA4 (by rw [hCfb2_eq, hB4]) (by rw [hCfb2_eq]; exact hdisj_AB) h h2
    -- If BOTH u3 and v4 touch BB, instant kill via hkill_if_no_BA!
    by_cases hboth_BB : (({b1, u3} : Block) ∈ Grem L M ∨ ({b2, u3} : Block) ∈ Grem L M) ∧
        (({b1, v4} : Block) ∈ Grem L M ∨ ({b2, v4} : Block) ∈ Grem L M)
    · have h1 := hu3_blocks_a2 hboth_BB.1
      have ⟨h2, h3⟩ := hv4_blocks_BA hboth_BB.2
      exact hkill_if_no_BA h1 h2 h3
    -- Otherwise, by hBB_ge2, EITHER (u3 touches BOTH b1, b2 AND v4 touches NEITHER) OR (v4 touches BOTH b1, b2 AND u3 touches NEITHER)!
    by_cases hu3_both : ({b1, u3} : Block) ∈ Grem L M ∧ ({b2, u3} : Block) ∈ Grem L M
    · -- u3 touches BOTH b1 and b2, and v4 touches NEITHER b1 nor b2!
      have hv4_no : ({b1, v4} : Block) ∉ Grem L M ∧ ({b2, v4} : Block) ∉ Grem L M :=
        ⟨fun h => hboth_BB ⟨Or.inl hu3_both.1, Or.inl h⟩, fun h => hboth_BB ⟨Or.inl hu3_both.1, Or.inr h⟩⟩
      -- So S_B = {v0, a2, u3, w1, w2} (size 5) where w1 ∈ Y[b1] ∩ P5, w2 ∈ Y[b2] ∩ P5!
      set W1 := (univ.filter fun w : Fin 12 => w ≠ b1 ∧ ({b1, w} : Block) ∈ Grem L M) \ {v0, a2, u3}
      set W2 := (univ.filter fun w : Fin 12 => w ≠ b2 ∧ ({b2, w} : Block) ∈ Grem L M) \ {v0, a2, u3}
      have hu3_ne0 : u3 ≠ v0 := fun h => hother_notB (h ▸ hv0B)
      have hu3_nea2 : u3 ≠ a2 := fun h => hother_notB (h ▸ ha2B)
      have hu3_neb1 : u3 ≠ b1 := fun h => hother_notB (h ▸ hb1'.1)
      have hu3_neb2 : u3 ≠ b2 := fun h => hother_notB (h ▸ hb2'.1)
      have hW1_1 : W1.card = 1 := by
        have hsub : ({v0, a2, u3} : Block) ⊆ univ.filter (fun w => w ≠ b1 ∧ ({b1, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hb1'.2.1.symm, by rw [pair_comm]; exact hb1'.2.2⟩
          · exact mem_filter.mpr ⟨mem_univ _, ha2_ne.2.1, by rw [pair_comm]; exact hGa2_b1⟩
          · exact mem_filter.mpr ⟨mem_univ _, hu3_neb1, hu3_both.1⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c b1, hb1_4, card_insert_of_notMem (by simp [ha2_ne.1.symm, hu3_ne0.symm]), card_pair hu3_nea2.symm]
      have hW2_1 : W2.card = 1 := by
        have hsub : ({v0, a2, u3} : Block) ⊆ univ.filter (fun w => w ≠ b2 ∧ ({b2, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hb2'.2.1.symm, by rw [pair_comm]; exact hb2'.2.2⟩
          · exact mem_filter.mpr ⟨mem_univ _, ha2_ne.2.2, by rw [pair_comm]; exact hGa2_b2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hu3_neb2, hu3_both.2⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c b2, hb2_4, card_insert_of_notMem (by simp [ha2_ne.1.symm, hu3_ne0.symm]), card_pair hu3_nea2.symm]
      obtain ⟨w1, hw1f⟩ := card_eq_one.mp hW1_1
      obtain ⟨w2, hw2f⟩ := card_eq_one.mp hW2_1
      have hw1m := mem_sdiff.mp (hw1f.symm ▸ mem_singleton_self w1)
      have hw2m := mem_sdiff.mp (hw2f.symm ▸ mem_singleton_self w2)
      have hw1_G : ({b1, w1} : Block) ∈ Grem L M := (mem_filter.mp hw1m.1).2.2
      have hw2_G : ({b2, w2} : Block) ∈ Grem L M := (mem_filter.mp hw2m.1).2.2
      have hw1_d5 : deg (L3 L) w1 = 5 := by
        have hne : w1 ≠ v0 ∧ w1 ≠ a2 ∧ w1 ≠ u3 := by simpa [mem_insert, mem_singleton, not_or] using hw1m.2
        have hnotH5 : w1 ∉ H5 L := fun h => by
          rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hne.2.2 rfl
          · exact hne.1 rfl
          · exact hne.2.1 rfl
          · exact (mem_filter.mp hw1m.1).2.1 rfl
          · exact hb12_notG hw1_G
        exact hd3_five_of_not w1 hnotH5 (fun h => hv4_no.1 (h ▸ hw1_G))
      have hw2_d5 : deg (L3 L) w2 = 5 := by
        have hne : w2 ≠ v0 ∧ w2 ≠ a2 ∧ w2 ≠ u3 := by simpa [mem_insert, mem_singleton, not_or] using hw2m.2
        have hnotH5 : w2 ∉ H5 L := fun h => by
          rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hne.2.2 rfl
          · exact hne.1 rfl
          · exact hne.2.1 rfl
          · exact hb12_notG (by rw [pair_comm]; exact hw2_G)
          · exact (mem_filter.mp hw2m.1).2.1 rfl
        exact hd3_five_of_not w2 hnotH5 (fun h => hv4_no.2 (h ▸ hw2_G))
      have hw12 : w1 ≠ w2 := fun h =>
        hb12 ((cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb1_4 hw1_G hw1_d5).2 b2 (h ▸ hw2_G)).symm
      have hw1_cov : ∀ c ∈ Bcol, w1 ∈ Cset (L3 L) c3 c :=
        (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb1_4 hw1_G hw1_d5).1
      have hw2_cov : ∀ c ∈ Bcol, w2 ∈ Cset (L3 L) c3 c := fun c hc =>
        (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb2_4 hw2_G hw2_d5).1 c (hCfb2_eq.symm ▸ hc)
      -- u3 is covered in ALL 3 colors of Bcol.erase c2 (since Move 2 at b1 forces any matched partner of u3 in Bcol to lie in {v0, a2},
      -- NOT v0 since already matched in c2, NOT a2 since h(a2)=1 used by {v0, a2} in c1!).
      have hu3_cov_B : ∀ c ∈ Bcol.erase c2, u3 ∈ Cset (L3 L) c3 c := fun c hc => by
        have hc' := mem_erase.mp hc
        by_contra hnot
        have h1 : deg (M c) u3 = 1 := by
          have hne0 : deg (M c) u3 ≠ 0 := fun h0 =>
            no_addable_edge_of_min hV4 hmin hu3_both.1 hb1_4 (mem_filter.mp hc'.2).2.1
              (mem_sdiff.mpr ⟨mem_univ u3, hnot⟩) (mem_filter.mp hc'.2).2.2 h0
          have := deg_matching_le_one (hV4.1.2.1 c) u3; omega
        obtain ⟨e, heM, hu3e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) u3).mp h1
        obtain ⟨z, hzu3, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 hu3e
        have hzb1 : z ≠ b1 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (mem_filter.mp hc'.2).2.2 {u3, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hzb2 : z ≠ b2 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (Cfree_deg0 (hCfb2_eq.symm ▸ hc'.2)) {u3, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hu3_neb1.symm hzu3.symm hzb1.symm hu3_both.1 heM hb1_4 hc'.2).1
        rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
        rcases hzH5 with rfl | rfl | rfl | rfl | rfl
        · exact hzu3 rfl
        · exact disjoint_left.mp (hV4.1.2.2.1 c c2 hc'.1) heM (by rw [pair_comm]; exact hM_0u)
        · have hsum1 : ∑ i : Fin 8, deg (M i) z = 1 := by
            have := deg_Grem_add_sum_M hV4.1 z; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z; omega
          have hm1 : deg (M c) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c) z).mpr ⟨{u3, z}, heM, mem_insert_of_mem (mem_singleton_self z)⟩
          have hm2 : deg (M c1) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c1) z).mpr ⟨{v0, z}, hM_0a, mem_insert_of_mem (mem_singleton_self z)⟩
          have hcc : c = c1 := by
            by_contra hne
            have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) z) (fun _ _ => Nat.zero_le _) (mem_univ c) (mem_univ c1) hne
            omega
          subst hcc
          have hne_e : ({u3, z} : Block) ≠ {v0, z} := fun heq => by
            have hm : u3 ∈ ({v0, z} : Block) := heq ▸ mem_insert_self u3 _
            simp [hu3_ne0, hzu3.symm] at hm
          exact disjoint_left.mp (hV4.1.2.1 c {u3, z} heM {v0, z} hM_0a hne_e) (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_of_mem (mem_singleton_self z))
        · exact hzb1 rfl
        · exact hzb2 rfl
      -- Now apply kill_S5_pair8 on S = {v0, a2, u3, w1, w2} with c1, c2 ∈ Bcol and {v0, a2} ∈ E2!
      set S : Block := {v0, a2, u3, w1, w2}
      have hw1_ne : w1 ≠ v0 ∧ w1 ≠ a2 ∧ w1 ≠ u3 := by simpa [mem_insert, mem_singleton, not_or] using hw1m.2
      have hw2_ne : w2 ≠ v0 ∧ w2 ≠ a2 ∧ w2 ≠ u3 := by simpa [mem_insert, mem_singleton, not_or] using hw2m.2
      have hS5 : S.card = 5 := by
        dsimp only [S]
        rw [card_insert_of_notMem (by simp [ha2_ne.1.symm, hu3_ne0.symm, hw1_ne.1.symm, hw2_ne.1.symm]),
            card_insert_of_notMem (by simp [hu3_nea2.symm, hw1_ne.2.1.symm, hw2_ne.2.1.symm]),
            card_insert_of_notMem (by simp [hw1_ne.2.2.symm, hw2_ne.2.2.symm]), card_pair hw12]
      refine kill_S5_pair8 hlin hle3 hc3 hpair S hS5 Bcol hB4 c1 c2 hc1B hc2B hc12 ?_ ?_ ?_ {v0, a2} (hV4.1.1 c1 hM_0a) ?_
      · have hsub : ({u3, w1, w2} : Block) ⊆ S ∩ Cset (L3 L) c3 c1 := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with hw | rfl | rfl
          · rw [hw]; exact mem_inter.mpr ⟨by simp [S], hu3_cov_B c1 (mem_erase.mpr ⟨hc12, hc1B⟩)⟩
          · exact mem_inter.mpr ⟨by simp [S], hw1_cov c1 hc1B⟩
          · exact mem_inter.mpr ⟨by simp [S], hw2_cov c1 hc1B⟩
        exact (by rw [card_insert_of_notMem (by simp [hw1_ne.2.2.symm, hw2_ne.2.2.symm]), card_pair hw12] : ({u3, w1, w2} : Block).card = 3) ▸ card_le_card hsub
      · have hsub : ({a2, w1, w2} : Block) ⊆ S ∩ Cset (L3 L) c3 c2 := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨by simp [S], ha2_cov_B c2 (mem_erase.mpr ⟨hc12.symm, hc2B⟩)⟩
          · exact mem_inter.mpr ⟨by simp [S], hw1_cov c2 hc2B⟩
          · exact mem_inter.mpr ⟨by simp [S], hw2_cov c2 hc2B⟩
        exact (by rw [card_insert_of_notMem (by simp [hw1_ne.2.1.symm, hw2_ne.2.1.symm]), card_pair hw12] : ({a2, w1, w2} : Block).card = 3) ▸ card_le_card hsub
      · intro c hc
        have hc2' := (mem_erase.mp hc).1; have hc1' := (mem_erase.mp (mem_erase.mp hc).2).1
        have hcB := (mem_erase.mp (mem_erase.mp hc).2).2
        have hsub : S ⊆ Cset (L3 L) c3 c := fun w hw => by
          dsimp only [S] at hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · exact hv0_cov_34 c hc
          · exact ha2_cov_B c (mem_erase.mpr ⟨hc1', hcB⟩)
          · exact hu3_cov_B c (mem_erase.mpr ⟨hc2', hcB⟩)
          · exact hw1_cov c hcB
          · exact hw2_cov c hcB
        rw [inter_eq_left.mpr hsub, hS5]
      · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp [S]
    · -- Remaining branch of C4-A: v4 touches BOTH b1 and b2, and u3 touches NEITHER b1 nor b2!
      have hv4_both : ({b1, v4} : Block) ∈ Grem L M ∧ ({b2, v4} : Block) ∈ Grem L M := by
        have h12 : ¬ (({b1, u3} : Block) ∈ Grem L M ∧ ({b2, u3} : Block) ∈ Grem L M) := hu3_both
        have hnot_u : ({b1, u3} : Block) ∉ Grem L M ∧ ({b2, u3} : Block) ∉ Grem L M := by
          by_cases hu : ({b1, u3} : Block) ∈ Grem L M ∨ ({b2, u3} : Block) ∈ Grem L M
          · have hv_no : ({b1, v4} : Block) ∉ Grem L M ∧ ({b2, v4} : Block) ∉ Grem L M :=
              ⟨fun h => hboth_BB ⟨hu, Or.inl h⟩, fun h => hboth_BB ⟨hu, Or.inr h⟩⟩
            rw [if_neg hv_no.1, if_neg hv_no.2] at hBB_ge2
            by_cases h1 : ({b1, u3} : Block) ∈ Grem L M <;> by_cases h2 : ({b2, u3} : Block) ∈ Grem L M
            · exact (h12 ⟨h1, h2⟩).elim
            · rw [if_pos h1, if_neg h2] at hBB_ge2; omega
            · rw [if_neg h1, if_pos h2] at hBB_ge2; omega
            · rw [if_neg h1, if_neg h2] at hBB_ge2; omega
          · exact ⟨fun h => hu (Or.inl h), fun h => hu (Or.inr h)⟩
        rw [if_neg hnot_u.1, if_neg hnot_u.2] at hBB_ge2
        by_cases h3 : ({b1, v4} : Block) ∈ Grem L M <;> by_cases h4 : ({b2, v4} : Block) ∈ Grem L M
        · exact ⟨h3, h4⟩
        · rw [if_pos h3, if_neg h4] at hBB_ge2; omega
        · rw [if_neg h3, if_pos h4] at hBB_ge2; omega
        · rw [if_neg h3, if_neg h4] at hBB_ge2; omega
      have hu3_no : ({b1, u3} : Block) ∉ Grem L M ∧ ({b2, u3} : Block) ∉ Grem L M :=
        ⟨fun h => hboth_BB ⟨Or.inl h, Or.inl hv4_both.1⟩, fun h => hboth_BB ⟨Or.inr h, Or.inl hv4_both.1⟩⟩
      have ⟨hv4_no_a2, hv4_no_v0⟩ := hv4_blocks_BA (Or.inl hv4_both.1)
      -- Extract w1 ∈ Y[b1] ∩ P5 and w2 ∈ Y[b2] ∩ P5!
      set W1 := (univ.filter fun w : Fin 12 => w ≠ b1 ∧ ({b1, w} : Block) ∈ Grem L M) \ {v0, a2, v4}
      set W2 := (univ.filter fun w : Fin 12 => w ≠ b2 ∧ ({b2, w} : Block) ∈ Grem L M) \ {v0, a2, v4}
      have hv4_ne0 : v4 ≠ v0 := fun h => hv4_notH5 (h ▸ hv0_H5)
      have hv4_nea2 : v4 ≠ a2 := fun h => hv4_notH5 (h ▸ hB_H5 ha2B)
      have hv4_neb1 : v4 ≠ b1 := fun h => hv4_notH5 (h ▸ hB_H5 hb1'.1)
      have hv4_neb2 : v4 ≠ b2 := fun h => hv4_notH5 (h ▸ hB_H5 hb2'.1)
      have hW1_1 : W1.card = 1 := by
        have hsub : ({v0, a2, v4} : Block) ⊆ univ.filter (fun w => w ≠ b1 ∧ ({b1, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hb1'.2.1.symm, by rw [pair_comm]; exact hb1'.2.2⟩
          · exact mem_filter.mpr ⟨mem_univ _, ha2_ne.2.1, by rw [pair_comm]; exact hGa2_b1⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv4_neb1, hv4_both.1⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c b1, hb1_4, card_insert_of_notMem (by simp [ha2_ne.1.symm, hv4_ne0.symm]), card_pair hv4_nea2.symm]
      have hW2_1 : W2.card = 1 := by
        have hsub : ({v0, a2, v4} : Block) ⊆ univ.filter (fun w => w ≠ b2 ∧ ({b2, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hb2'.2.1.symm, by rw [pair_comm]; exact hb2'.2.2⟩
          · exact mem_filter.mpr ⟨mem_univ _, ha2_ne.2.2, by rw [pair_comm]; exact hGa2_b2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv4_neb2, hv4_both.2⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c b2, hb2_4, card_insert_of_notMem (by simp [ha2_ne.1.symm, hv4_ne0.symm]), card_pair hv4_nea2.symm]
      obtain ⟨w1, hw1f⟩ := card_eq_one.mp hW1_1
      obtain ⟨w2, hw2f⟩ := card_eq_one.mp hW2_1
      have hw1m := mem_sdiff.mp (hw1f.symm ▸ mem_singleton_self w1)
      have hw2m := mem_sdiff.mp (hw2f.symm ▸ mem_singleton_self w2)
      have hw1_G : ({b1, w1} : Block) ∈ Grem L M := (mem_filter.mp hw1m.1).2.2
      have hw2_G : ({b2, w2} : Block) ∈ Grem L M := (mem_filter.mp hw2m.1).2.2
      have hw1_d5 : deg (L3 L) w1 = 5 := by
        have hne : w1 ≠ v0 ∧ w1 ≠ a2 ∧ w1 ≠ v4 := by simpa [mem_insert, mem_singleton, not_or] using hw1m.2
        have hnotH5 : w1 ∉ H5 L := fun h => by
          rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hu3_no.1 hw1_G
          · exact hne.1 rfl
          · exact hne.2.1 rfl
          · exact (mem_filter.mp hw1m.1).2.1 rfl
          · exact hb12_notG hw1_G
        exact hd3_five_of_not w1 hnotH5 hne.2.2
      have hw2_d5 : deg (L3 L) w2 = 5 := by
        have hne : w2 ≠ v0 ∧ w2 ≠ a2 ∧ w2 ≠ v4 := by simpa [mem_insert, mem_singleton, not_or] using hw2m.2
        have hnotH5 : w2 ∉ H5 L := fun h => by
          rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hu3_no.2 hw2_G
          · exact hne.1 rfl
          · exact hne.2.1 rfl
          · exact hb12_notG (by rw [pair_comm]; exact hw2_G)
          · exact (mem_filter.mp hw2m.1).2.1 rfl
        exact hd3_five_of_not w2 hnotH5 hne.2.2
      have hw12 : w1 ≠ w2 := fun h =>
        hb12 ((cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb1_4 hw1_G hw1_d5).2 b2 (h ▸ hw2_G)).symm
      have hw1_cov : ∀ c ∈ Bcol, w1 ∈ Cset (L3 L) c3 c :=
        (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb1_4 hw1_G hw1_d5).1
      have hw2_cov : ∀ c ∈ Bcol, w2 ∈ Cset (L3 L) c3 c := fun c hc =>
        (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hb2_4 hw2_G hw2_d5).1 c (hCfb2_eq.symm ▸ hc)
      -- Since w1, w2 ALREADY fill All4(Bcol) ≤ 2, v4 is NOT covered in some cv ∈ Bcol!
      have hex_cv : ∃ cv ∈ Bcol, v4 ∉ Cset (L3 L) c3 cv := by
        by_contra hall; push Not at hall
        have hsub : ({v4, w1, w2} : Block) ⊆ univ.filter (fun w => ∀ c ∈ Bcol, w ∈ Cset (L3 L) c3 c) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_univ _, hall⟩
          · exact mem_filter.mpr ⟨mem_univ _, hw1_cov⟩
          · exact mem_filter.mpr ⟨mem_univ _, hw2_cov⟩
        have hw1_nev4 : w1 ≠ v4 := (by simpa [mem_insert, mem_singleton, not_or] using hw1m.2 : w1 ≠ v0 ∧ w1 ≠ a2 ∧ w1 ≠ v4).2.2
        have hw2_nev4 : w2 ≠ v4 := (by simpa [mem_insert, mem_singleton, not_or] using hw2m.2 : w2 ≠ v0 ∧ w2 ≠ a2 ∧ w2 ≠ v4).2.2
        have hle := (card_le_card hsub).trans (card_all4_le_two hlin hle3 hc3 hpair Bcol hB4)
        rw [card_insert_of_notMem (by simp [hw1_nev4.symm, hw2_nev4.symm]), card_pair hw12] at hle; omega
      obtain ⟨cv, hcvB, hv4_notC⟩ := hex_cv
      -- v4 is matched in cv (its ONLY matched edge since deg_{G'}(v4) ≥ 2 and d2(v4) = 3!), and its Move-2 partner MUST be u3!
      have hv4_m_cv : deg (M cv) v4 = 1 := by
        have hne0 : deg (M cv) v4 ≠ 0 := fun h0 =>
          no_addable_edge_of_min hV4 hmin hv4_both.1 hb1_4 (mem_filter.mp hcvB).2.1
            (mem_sdiff.mpr ⟨mem_univ v4, hv4_notC⟩) (mem_filter.mp hcvB).2.2 h0
        have := deg_matching_le_one (hV4.1.2.1 cv) v4; omega
      have hv4_deg2 : 2 ≤ deg (Grem L M) v4 := by
        have hsub : ({({b1, v4} : Block), ({b2, v4} : Block)} : Space) ⊆ inc (Grem L M) v4 := fun e he => by
          simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
          · exact mem_filter.mpr ⟨hv4_both.1, mem_insert_of_mem (mem_singleton_self v4)⟩
          · exact mem_filter.mpr ⟨hv4_both.2, mem_insert_of_mem (mem_singleton_self v4)⟩
        have hne : ({b1, v4} : Block) ≠ {b2, v4} := fun h => by
          have hm : b1 ∈ ({b2, v4} : Block) := h ▸ mem_insert_self b1 _
          simp [hb12, hv4_neb1.symm] at hm
        exact (card_pair hne).symm ▸ card_le_card hsub
      have hv4_h1 : ∑ c : Fin 8, deg (M c) v4 = 1 := by
        have := deg_Grem_add_sum_M hV4.1 v4; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v4
        have := single_le_sum (f := fun c : Fin 8 => deg (M c) v4) (fun _ _ => Nat.zero_le _) (mem_univ cv)
        omega
      have hv4_m_u3 : ({v4, u3} : Block) ∈ M cv := by
        obtain ⟨e, heM, hv4e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 cv) v4).mp hv4_m_cv
        obtain ⟨z, hzv4, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 cv heM)).2 hv4e
        have hzb1 : z ≠ b1 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 cv) z).mp (mem_filter.mp hcvB).2.2 {v4, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hzb2 : z ≠ b2 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 cv) z).mp (Cfree_deg0 (hCfb2_eq.symm ▸ hcvB)) {v4, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hv4_neb1.symm hzv4.symm hzb1.symm hv4_both.1 heM hb1_4 hcvB).1
        rw [hH5_eq_ins, hB_eq, mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
        rcases hzH5 with rfl | rfl | rfl | rfl | rfl
        · exact heM
        · -- z = v0 impossible: in c1, c2 v0 is matched to a2, u3; in Bcol \ {c1, c2} v0 is covered!
          by_cases hcv1 : cv = c1
          · subst hcv1
            have hne_e : ({v4, z} : Block) ≠ {z, a2} := fun heq => hv4_notH5 (by
              have hm : v4 ∈ ({z, a2} : Block) := heq ▸ mem_insert_self v4 _
              simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hv0_H5; exact hB_H5 ha2B)
            exact (disjoint_left.mp (hV4.1.2.1 cv {v4, z} heM {z, a2} hM_0a hne_e)
              (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_self z _)).elim
          · by_cases hcv2 : cv = c2
            · subst hcv2
              have hne_e : ({v4, z} : Block) ≠ {z, u3} := fun heq => hv4_notH5 (by
                have hm : v4 ∈ ({z, u3} : Block) := heq ▸ mem_insert_self v4 _
                simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hv0_H5; exact hother_H5)
              exact (disjoint_left.mp (hV4.1.2.1 cv {v4, z} heM {z, u3} hM_0u hne_e)
                (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_self z _)).elim
            · exact ((mem_sdiff.mp (hV4.1.2.2.2 cv {v4, z} heM (mem_insert_of_mem (mem_singleton_self z)))).2
                (hv0_cov_34 cv (mem_erase.mpr ⟨hcv2, mem_erase.mpr ⟨hcv1, hcvB⟩⟩))).elim
        · -- z = a2 impossible: h(a2) = 1 already used by {v0, a2} in c1!
          have hsum1 : ∑ i : Fin 8, deg (M i) z = 1 := by
            have := deg_Grem_add_sum_M hV4.1 z; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 z; omega
          have hm1 : deg (M cv) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 cv) z).mpr ⟨{v4, z}, heM, mem_insert_of_mem (mem_singleton_self z)⟩
          have hm2 : deg (M c1) z = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c1) z).mpr ⟨{v0, z}, hM_0a, mem_insert_of_mem (mem_singleton_self z)⟩
          have hcc : cv = c1 := by
            by_contra hne
            have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) z) (fun _ _ => Nat.zero_le _) (mem_univ cv) (mem_univ c1) hne
            omega
          subst hcc
          have hne_e : ({v4, z} : Block) ≠ {v0, z} := fun heq => hv4_notH5 (by
            have hm : v4 ∈ ({v0, z} : Block) := heq ▸ mem_insert_self v4 _
            simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hv0_H5; exact hB_H5 ha2B)
          exact (disjoint_left.mp (hV4.1.2.1 cv {v4, z} heM {v0, z} hM_0a hne_e)
            (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_of_mem (mem_singleton_self z))).elim
        · exact (hzb1 rfl).elim
        · exact (hzb2 rfl).elim
      -- Notice cv ≠ c2 (since {v0, u3} ∈ M c2 and {v4, u3} ∈ M cv both contain u3!).
      have hcv_ne2 : cv ≠ c2 := fun h => by
        subst h
        have hne_e : ({v4, u3} : Block) ≠ {v0, u3} := fun heq => hv4_notH5 (by
          have hm : v4 ∈ ({v0, u3} : Block) := heq ▸ mem_insert_self v4 _
          simp only [mem_insert, mem_singleton] at hm; rcases hm with rfl | rfl; exact hv0_H5; exact hother_H5)
        exact disjoint_left.mp (hV4.1.2.1 cv {v4, u3} hv4_m_u3 {v0, u3} hM_0u hne_e)
          (mem_insert_of_mem (mem_singleton_self u3)) (mem_insert_of_mem (mem_singleton_self u3))
      -- THEREFORE u3 is matched in TWO distinct colors c2, cv ∈ Bcol!
      -- Since deg_{G'}(u3) ≥ 3 and d2(u3) = 5, h(u3) ≤ 2 ⇒ u3 has 0 matched edges in Acol!
      -- And d3(u3) = 3 < 4 = |Acol| ⇒ u3 is FREE in at least 1 color of Acol ⇒ {a2, u3} ∉ Grem L M!!
      -- Then hkill_if_no_BA kills it in 1 line WITHOUT even checking cv = c1 vs cv ≠ c1!!
      have hu3_h2 : ∑ c : Fin 8, deg (M c) u3 = 2 := by
        have h1 := deg_Grem_add_sum_M hV4.1 u3; have h2 := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 u3
        have hm1 : deg (M c2) u3 = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c2) u3).mpr ⟨{v0, u3}, hM_0u, mem_insert_of_mem (mem_singleton_self u3)⟩
        have hm2 : deg (M cv) u3 = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 cv) u3).mpr ⟨{v4, u3}, hv4_m_u3, mem_insert_of_mem (mem_singleton_self u3)⟩
        have hle := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) u3) (fun _ _ => Nat.zero_le _) (mem_univ c2) (mem_univ cv) hcv_ne2.symm
        omega
      have hu3_no_a2 : ({a2, u3} : Block) ∉ Grem L M := fun hG => by
        -- Find a color c ∈ Acol where u3 is NOT covered (since |Acol| = 4 > 3 = d3(u3))!
        have hex_c : ∃ c ∈ Acol, u3 ∉ Cset (L3 L) c3 c := by
          by_contra hall; push Not at hall
          have hsub : Acol ⊆ univ.filter (fun c => u3 ∈ Cset (L3 L) c3 c) := fun c hc => mem_filter.mpr ⟨mem_univ c, hall c hc⟩
          have hle := card_le_card hsub; rw [card_covered_colors_eq_deg hc3 u3, hu3_d3, hA4] at hle; omega
        obtain ⟨c, hcA, hu3_notC⟩ := hex_c
        have hc_ne2 : c ≠ c2 := fun h => disjoint_left.mp hdisj_AB hcA (h ▸ hc2B)
        have hc_nev : c ≠ cv := fun h => disjoint_left.mp hdisj_AB hcA (h ▸ hcvB)
        have hu3_m0 : deg (M c) u3 = 0 := by
          have hm1 : deg (M c2) u3 = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c2) u3).mpr ⟨{v0, u3}, hM_0u, mem_insert_of_mem (mem_singleton_self u3)⟩
          have hm2 : deg (M cv) u3 = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 cv) u3).mpr ⟨{v4, u3}, hv4_m_u3, mem_insert_of_mem (mem_singleton_self u3)⟩
          have h3sub : ({c, c2, cv} : Finset (Fin 8)) ⊆ univ := subset_univ _
          have hle := sum_le_sum_of_subset (f := fun i : Fin 8 => deg (M i) u3) h3sub
          rw [sum_insert (by simp [hc_ne2, hc_nev]), sum_pair hcv_ne2.symm, hm1, hm2, hu3_h2] at hle; omega
        exact no_addable_edge_of_min hV4 hmin hG ha2_4 (mem_filter.mp hcA).2.1
          (mem_sdiff.mpr ⟨mem_univ u3, hu3_notC⟩) (mem_filter.mp hcA).2.2 hu3_m0
      exact hkill_if_no_BA hu3_no_a2 hv4_no_a2 hv4_no_v0
  · -- Subcase C4-B: v0 ∉ B ⇒ other = v0, and ALL 4 vertices a1, a2, b1, b2 have d3 = 3!
    have hother_eq : other = v0 := by
      have h := hv0_H5; rw [hH5_eq_ins, mem_insert] at h
      exact (h.resolve_right hv0B).symm
    subst other
    have ha1_d3 : deg (L3 L) a1 = 3 := hd3_H5_ne a1 (hB_H5 ha1B) (fun h => hv0B (h ▸ ha1B))
    have hCfa1_eq : Cfree L c3 M a1 = Acol := by
      have hd := hB_disj a1 ha1B b1 hb1'.1 hb1'.2.2
      have hsub : Cfree L c3 M a1 ⊆ Acol := fun c hc =>
        (mem_union.mp (hAB_univ.symm ▸ mem_univ c)).resolve_right (disjoint_left.mp hd hc)
      exact eq_of_subset_of_card_le hsub (by rw [hCfree_card a1 ha1B, ha1_d3, hA4])
    -- By hdeg_pair_ge2 on BOTH sides (BA and BB):
    have hBA_ge2 := hdeg_pair_ge2 a1 a2 b1 b2 Acol ha2_ne.1.symm hb12 ha1B ha2B hb1'.1 hb2'.1
      hB_eq hA4 hCfa1_eq rfl hb1'.2.2 hb2'.2.2 hGa2_b1 hGa2_b2
    have hBB_ge2 := hdeg_pair_ge2 b1 b2 a1 a2 Bcol hb12 ha2_ne.1.symm hb1'.1 hb2'.1 ha1B ha2B
      (by rw [hB_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hB4 rfl hCfb2_eq
      (by rw [pair_comm]; exact hb1'.2.2) (by rw [pair_comm]; exact hGa2_b1)
      (by rw [pair_comm]; exact hb2'.2.2) (by rw [pair_comm]; exact hGa2_b2)
    -- Neither v0 nor v4 can touch BOTH BA and BB (by hno_both4)!
    -- Helper: given a side (p1, p2) with Cfree = Pcol, opp (q1, q2) with Cfree = Qcol, such that
    -- v0 touches BOTH p1, p2 AND v4 touches NEITHER p1, p2: kill via kill_S5_pair8 on S = {q1, q2, v0, w1, w2}!
    have hkill_side : ∀ (p1 p2 q1 q2 : Fin 12) (Pcol Qcol : Finset (Fin 8)),
        p1 ≠ p2 → q1 ≠ q2 → p1 ∈ B → p2 ∈ B → q1 ∈ B → q2 ∈ B →
        B = {p1, p2, q1, q2} → Pcol.card = 4 → Qcol.card = 4 → Disjoint Pcol Qcol →
        Cfree L c3 M p1 = Pcol → Cfree L c3 M p2 = Pcol →
        Cfree L c3 M q1 = Qcol → Cfree L c3 M q2 = Qcol →
        ({p1, q1} : Block) ∈ Grem L M → ({p1, q2} : Block) ∈ Grem L M →
        ({p2, q1} : Block) ∈ Grem L M → ({p2, q2} : Block) ∈ Grem L M →
        ({p1, v0} : Block) ∈ Grem L M → ({p2, v0} : Block) ∈ Grem L M →
        ({p1, v4} : Block) ∉ Grem L M → ({p2, v4} : Block) ∉ Grem L M → False := by
      intro p1 p2 q1 q2 Pcol Qcol hp12 hq12 hp1B hp2B hq1B hq2B hBeq' hP4 hQ4 hdisj_PQ
        hCp1 hCp2 hCq1 hCq2 h11 h12 h21 h22 hp10 hp20 hp14 hp24
      have hp1_4 : deg (Grem L M) p1 = 4 := (mem_filter.mp (hBT hp1B)).2
      have hp2_4 : deg (Grem L M) p2 = 4 := (mem_filter.mp (hBT hp2B)).2
      have hq1_4 : deg (Grem L M) q1 = 4 := (mem_filter.mp (hBT hq1B)).2
      have hq2_4 : deg (Grem L M) q2 = 4 := (mem_filter.mp (hBT hq2B)).2
      have hq1_d3 : deg (L3 L) q1 = 3 := hd3_H5_ne q1 (hB_H5 hq1B) (fun h => hother_notB (h ▸ hq1B))
      have hq2_d3 : deg (L3 L) q2 = 3 := hd3_H5_ne q2 (hB_H5 hq2B) (fun h => hother_notB (h ▸ hq2B))
      have hp12_notG : ({p1, p2} : Block) ∉ Grem L M := fun hG => by
        have hd := hB_disj p1 hp1B p2 hp2B hG; rw [hCp1, hCp2, disjoint_self] at hd; rw [hd] at hP4; simp at hP4
      have hPQ_univ : Pcol ∪ Qcol = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint hdisj_PQ, hP4, hQ4, Fintype.card_fin])
      -- v0 is free in 0 colors of Pcol (Move 1 at p1), covered in ≤ 2 colors of Pcol ⇒ matched in ≥ 2 colors of Pcol!
      -- Move 2 at p1 forces every partner of v0 in Pcol to lie in {q1, q2} ⇒ {v0, q1} ∈ M c1, {v0, q2} ∈ M c2!
      set Mv0_P := Pcol.filter fun c => deg (M c) v0 = 1
      have hMv0_ge2 : 2 ≤ Mv0_P.card := by
        have hsub : Pcol ⊆ Mv0_P ∪ (univ.filter fun c => v0 ∈ Cset (L3 L) c3 c) := fun c hcP => by
          by_cases hC : v0 ∈ Cset (L3 L) c3 c
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hC⟩)
          · apply mem_union_left
            have hne0 : deg (M c) v0 ≠ 0 := fun h0 =>
              no_addable_edge_of_min hV4 hmin hp10 hp1_4 (Cfree_Uset (hCp1.symm ▸ hcP))
                (mem_sdiff.mpr ⟨mem_univ v0, hC⟩) (Cfree_deg0 (hCp1.symm ▸ hcP)) h0
            have := deg_matching_le_one (hV4.1.2.1 c) v0; exact mem_filter.mpr ⟨hcP, by omega⟩
        have hcov2 : (univ.filter fun c => v0 ∈ Cset (L3 L) c3 c).card = 2 := by
          rw [card_covered_colors_eq_deg hc3 v0, hv0_d3]
        have := (card_le_card hsub).trans (card_union_le _ _); omega
      have hv0_p : ∀ c ∈ Mv0_P, ({v0, q1} : Block) ∈ M c ∨ ({v0, q2} : Block) ∈ M c := fun c hc => by
        have hc' := mem_filter.mp hc
        obtain ⟨e, heM, hv0e⟩ := (deg_matching_eq_one_iff (hV4.1.2.1 c) v0).mp hc'.2
        obtain ⟨z, hzv0, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV4.1.1 c heM)).2 hv0e
        have hzp1 : z ≠ p1 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (Cfree_deg0 (hCp1.symm ▸ hc'.1)) {v0, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hzp2 : z ≠ p2 := fun h => by
          subst h; exact (deg_matching_eq_zero_iff (hV4.1.2.1 c) z).mp (Cfree_deg0 (hCp2.symm ▸ hc'.1)) {v0, z} heM (mem_insert_of_mem (mem_singleton_self z))
        have hp1v0 : p1 ≠ v0 := fun h => hother_notB (h ▸ hp1B)
        have hzH5 := (swap_partner_mem_H5 hsize hlin hcov hle3 hV4 hmin hp1v0 hzv0.symm hzp1.symm hp10 heM hp1_4 (hCp1.symm ▸ hc'.1)).1
        rw [hH5_eq_ins, hBeq', mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at hzH5
        rcases hzH5 with rfl | rfl | rfl | rfl | rfl
        · exact (hzv0 rfl).elim
        · exact (hzp1 rfl).elim
        · exact (hzp2 rfl).elim
        · exact Or.inl heM
        · exact Or.inr heM
      obtain ⟨cm1, hcm1, cm2, hcm2, hcm12⟩ := one_lt_card.mp (by omega : 1 < Mv0_P.card)
      have hex_c12 : ∃ c1 ∈ Pcol, ∃ c2 ∈ Pcol, c1 ≠ c2 ∧ ({v0, q1} : Block) ∈ M c1 ∧ ({v0, q2} : Block) ∈ M c2 := by
        rcases hv0_p cm1 hcm1 with h1 | h1 <;> rcases hv0_p cm2 hcm2 with h2 | h2
        · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
        · exact ⟨cm1, (mem_filter.mp hcm1).1, cm2, (mem_filter.mp hcm2).1, hcm12, h1, h2⟩
        · exact ⟨cm2, (mem_filter.mp hcm2).1, cm1, (mem_filter.mp hcm1).1, hcm12.symm, h2, h1⟩
        · exact (disjoint_left.mp (hV4.1.2.2.1 cm1 cm2 hcm12) h1 h2).elim
      obtain ⟨c1, hc1P, c2, hc2P, hc12, hM_01, hM_02⟩ := hex_c12
      -- v0 covered in (Pcol.erase c1).erase c2; q1 covered in Pcol.erase c1; q2 covered in Pcol.erase c2!
      have hv0_cov_34 : ∀ c ∈ (Pcol.erase c1).erase c2, v0 ∈ Cset (L3 L) c3 c := fun c hc => by
        have hc2' := (mem_erase.mp hc).1; have hc1' := (mem_erase.mp (mem_erase.mp hc).2).1
        have hcP := (mem_erase.mp (mem_erase.mp hc).2).2
        by_contra hnot
        have h1 : deg (M c) v0 = 1 := by
          have hne0 : deg (M c) v0 ≠ 0 := fun h0 =>
            no_addable_edge_of_min hV4 hmin hp10 hp1_4 (Cfree_Uset (hCp1.symm ▸ hcP))
              (mem_sdiff.mpr ⟨mem_univ v0, hnot⟩) (Cfree_deg0 (hCp1.symm ▸ hcP)) h0
          have := deg_matching_le_one (hV4.1.2.1 c) v0; omega
        rcases hv0_p c (mem_filter.mpr ⟨hcP, h1⟩) with h | h
        · exact disjoint_left.mp (hV4.1.2.2.1 c c1 hc1') h hM_01
        · exact disjoint_left.mp (hV4.1.2.2.1 c c2 hc2') h hM_02
      have hq1_cov_P : ∀ c ∈ Pcol.erase c1, q1 ∈ Cset (L3 L) c3 c := fun c hc => by
        have hc' := mem_erase.mp hc
        by_contra hnot
        have hsum1 : ∑ i : Fin 8, deg (M i) q1 = 1 := by
          have := deg_Grem_add_sum_M hV4.1 q1; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 q1; omega
        have h1 : deg (M c1) q1 = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c1) q1).mpr ⟨{v0, q1}, hM_01, mem_insert_of_mem (mem_singleton_self q1)⟩
        have h0 : deg (M c) q1 = 0 := by
          have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) q1) (fun _ _ => Nat.zero_le _) (mem_univ c) (mem_univ c1) hc'.1
          omega
        exact disjoint_left.mp hdisj_PQ hc'.2 (hCq1.symm ▸ mem_filter.mpr ⟨mem_univ c, mem_sdiff.mpr ⟨mem_univ q1, hnot⟩, h0⟩)
      have hq2_cov_P : ∀ c ∈ Pcol.erase c2, q2 ∈ Cset (L3 L) c3 c := fun c hc => by
        have hc' := mem_erase.mp hc
        by_contra hnot
        have hsum1 : ∑ i : Fin 8, deg (M i) q2 = 1 := by
          have := deg_Grem_add_sum_M hV4.1 q2; have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 q2; omega
        have h1 : deg (M c2) q2 = 1 := (deg_matching_eq_one_iff (hV4.1.2.1 c2) q2).mpr ⟨{v0, q2}, hM_02, mem_insert_of_mem (mem_singleton_self q2)⟩
        have h0 : deg (M c) q2 = 0 := by
          have := add_le_sum (s := univ) (f := fun i : Fin 8 => deg (M i) q2) (fun _ _ => Nat.zero_le _) (mem_univ c) (mem_univ c2) hc'.1
          omega
        exact disjoint_left.mp hdisj_PQ hc'.2 (hCq2.symm ▸ mem_filter.mpr ⟨mem_univ c, mem_sdiff.mpr ⟨mem_univ q2, hnot⟩, h0⟩)
      -- Extract w1 ∈ Y[p1] ∩ P5 and w2 ∈ Y[p2] ∩ P5!
      set W1 := (univ.filter fun w : Fin 12 => w ≠ p1 ∧ ({p1, w} : Block) ∈ Grem L M) \ {q1, q2, v0}
      set W2 := (univ.filter fun w : Fin 12 => w ≠ p2 ∧ ({p2, w} : Block) ∈ Grem L M) \ {q1, q2, v0}
      have hv0_neq1 : v0 ≠ q1 := fun h => hother_notB (h ▸ hq1B)
      have hv0_neq2 : v0 ≠ q2 := fun h => hother_notB (h ▸ hq2B)
      have hv0_nep1 : v0 ≠ p1 := fun h => hother_notB (h ▸ hp1B)
      have hv0_nep2 : v0 ≠ p2 := fun h => hother_notB (h ▸ hp2B)
      have hW1_1 : W1.card = 1 := by
        have hsub : ({q1, q2, v0} : Block) ⊆ univ.filter (fun w => w ≠ p1 ∧ ({p1, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · have h2 := (mem_filter.mp (mem_sdiff.mp h11).1).2
            exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h11⟩
          · have h2 := (mem_filter.mp (mem_sdiff.mp h12).1).2
            exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h12⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv0_nep1, hp10⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c p1, hp1_4, card_insert_of_notMem (by simp [hq12, hv0_neq1.symm]), card_pair hv0_neq2.symm]
      have hW2_1 : W2.card = 1 := by
        have hsub : ({q1, q2, v0} : Block) ⊆ univ.filter (fun w => w ≠ p2 ∧ ({p2, w} : Block) ∈ Grem L M) := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · have h2 := (mem_filter.mp (mem_sdiff.mp h21).1).2
            exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h21⟩
          · have h2 := (mem_filter.mp (mem_sdiff.mp h22).1).2
            exact mem_filter.mpr ⟨mem_univ _, fun h => by subst h; simp at h2, h22⟩
          · exact mem_filter.mpr ⟨mem_univ _, hv0_nep2, hp20⟩
        rw [card_sdiff_of_subset hsub, hG_nbr_c p2, hp2_4, card_insert_of_notMem (by simp [hq12, hv0_neq1.symm]), card_pair hv0_neq2.symm]
      obtain ⟨w1, hw1f⟩ := card_eq_one.mp hW1_1
      obtain ⟨w2, hw2f⟩ := card_eq_one.mp hW2_1
      have hw1m := mem_sdiff.mp (hw1f.symm ▸ mem_singleton_self w1)
      have hw2m := mem_sdiff.mp (hw2f.symm ▸ mem_singleton_self w2)
      have hw1_G : ({p1, w1} : Block) ∈ Grem L M := (mem_filter.mp hw1m.1).2.2
      have hw2_G : ({p2, w2} : Block) ∈ Grem L M := (mem_filter.mp hw2m.1).2.2
      have hw1_ne : w1 ≠ q1 ∧ w1 ≠ q2 ∧ w1 ≠ v0 := by simpa [mem_insert, mem_singleton, not_or] using hw1m.2
      have hw2_ne : w2 ≠ q1 ∧ w2 ≠ q2 ∧ w2 ≠ v0 := by simpa [mem_insert, mem_singleton, not_or] using hw2m.2
      have hw1_d5 : deg (L3 L) w1 = 5 := by
        have hnotH5 : w1 ∉ H5 L := fun h => by
          rw [hH5_eq_ins, hBeq', mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hw1_ne.2.2 rfl
          · exact (mem_filter.mp hw1m.1).2.1 rfl
          · exact hp12_notG hw1_G
          · exact hw1_ne.1 rfl
          · exact hw1_ne.2.1 rfl
        exact hd3_five_of_not w1 hnotH5 (fun h => hp14 (h ▸ hw1_G))
      have hw2_d5 : deg (L3 L) w2 = 5 := by
        have hnotH5 : w2 ∉ H5 L := fun h => by
          rw [hH5_eq_ins, hBeq', mem_insert, mem_insert, mem_insert, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact hw2_ne.2.2 rfl
          · exact hp12_notG (by rw [pair_comm]; exact hw2_G)
          · exact (mem_filter.mp hw2m.1).2.1 rfl
          · exact hw2_ne.1 rfl
          · exact hw2_ne.2.1 rfl
        exact hd3_five_of_not w2 hnotH5 (fun h => hp24 (h ▸ hw2_G))
      have hw12 : w1 ≠ w2 := fun h =>
        hp12 ((cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hp1_4 hw1_G hw1_d5).2 p2 (h ▸ hw2_G)).symm
      have hw1_cov : ∀ c ∈ Pcol, w1 ∈ Cset (L3 L) c3 c := fun c hc =>
        (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hp1_4 hw1_G hw1_d5).1 c (hCp1.symm ▸ hc)
      have hw2_cov : ∀ c ∈ Pcol, w2 ∈ Cset (L3 L) c3 c := fun c hc =>
        (cov_all_Cfree_of_d3_five hsize hlin hcov hle3 hV4 hmin hp2_4 hw2_G hw2_d5).1 c (hCp2.symm ▸ hc)
      set S : Block := {q1, q2, v0, w1, w2}
      have hS5 : S.card = 5 := by
        dsimp only [S]
        rw [card_insert_of_notMem (by simp [hq12, hv0_neq1.symm, hw1_ne.1.symm, hw2_ne.1.symm]),
            card_insert_of_notMem (by simp [hv0_neq2.symm, hw1_ne.2.1.symm, hw2_ne.2.1.symm]),
            card_insert_of_notMem (by simp [hw1_ne.2.2.symm, hw2_ne.2.2.symm]), card_pair hw12]
      refine kill_S5_pair8 hlin hle3 hc3 hpair S hS5 Pcol hP4 c1 c2 hc1P hc2P hc12 ?_ ?_ ?_ {v0, q1} (hV4.1.1 c1 hM_01) ?_
      · have hsub : ({q2, w1, w2} : Block) ⊆ S ∩ Cset (L3 L) c3 c1 := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨by simp [S], hq2_cov_P c1 (mem_erase.mpr ⟨hc12, hc1P⟩)⟩
          · exact mem_inter.mpr ⟨by simp [S], hw1_cov c1 hc1P⟩
          · exact mem_inter.mpr ⟨by simp [S], hw2_cov c1 hc1P⟩
        exact (by rw [card_insert_of_notMem (by simp [hw1_ne.2.1.symm, hw2_ne.2.1.symm]), card_pair hw12] : ({q2, w1, w2} : Block).card = 3) ▸ card_le_card hsub
      · have hsub : ({q1, w1, w2} : Block) ⊆ S ∩ Cset (L3 L) c3 c2 := fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
          · exact mem_inter.mpr ⟨by simp [S], hq1_cov_P c2 (mem_erase.mpr ⟨hc12.symm, hc2P⟩)⟩
          · exact mem_inter.mpr ⟨by simp [S], hw1_cov c2 hc2P⟩
          · exact mem_inter.mpr ⟨by simp [S], hw2_cov c2 hc2P⟩
        exact (by rw [card_insert_of_notMem (by simp [hw1_ne.1.symm, hw2_ne.1.symm]), card_pair hw12] : ({q1, w1, w2} : Block).card = 3) ▸ card_le_card hsub
      · intro c hc
        have hc2' := (mem_erase.mp hc).1; have hc1' := (mem_erase.mp (mem_erase.mp hc).2).1
        have hcP := (mem_erase.mp (mem_erase.mp hc).2).2
        have hsub : S ⊆ Cset (L3 L) c3 c := fun w hw => by
          dsimp only [S] at hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          · exact hq1_cov_P c (mem_erase.mpr ⟨hc1', hcP⟩)
          · exact hq2_cov_P c (mem_erase.mpr ⟨hc2', hcP⟩)
          · exact hv0_cov_34 c hc
          · exact hw1_cov c hcP
          · exact hw2_cov c hcP
        rw [inter_eq_left.mpr hsub, hS5]
      · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> simp [S]
    -- Now combine hBA_ge2, hBB_ge2, and hno_both4:
    -- Since neither v0 nor v4 can touch BOTH BA and BB, one of the two sides has v0 touching BOTH vertices and v4 touching NEITHER!
    have hv0_not_both : ¬ ((({a1, v0} : Block) ∈ Grem L M ∨ ({a2, v0} : Block) ∈ Grem L M) ∧
        (({b1, v0} : Block) ∈ Grem L M ∨ ({b2, v0} : Block) ∈ Grem L M)) := by
      rintro ⟨hA, hB⟩
      rcases hA with ha | ha <;> rcases hB with hb | hb
      · exact hno_both4 v0 a1 b1 ha1B hb1'.1 (by rw [hCfa1_eq, hA4]) hB4 (by rw [hCfa1_eq]; exact hdisj_AB) ha hb
      · exact hno_both4 v0 a1 b2 ha1B hb2'.1 (by rw [hCfa1_eq, hA4]) (by rw [hCfb2_eq, hB4]) (by rw [hCfa1_eq, hCfb2_eq]; exact hdisj_AB) ha hb
      · exact hno_both4 v0 a2 b1 ha2B hb1'.1 hA4 hB4 hdisj_AB ha hb
      · exact hno_both4 v0 a2 b2 ha2B hb2'.1 hA4 (by rw [hCfb2_eq, hB4]) (by rw [hCfb2_eq]; exact hdisj_AB) ha hb
    have hv4_not_both : ¬ ((({a1, v4} : Block) ∈ Grem L M ∨ ({a2, v4} : Block) ∈ Grem L M) ∧
        (({b1, v4} : Block) ∈ Grem L M ∨ ({b2, v4} : Block) ∈ Grem L M)) := by
      rintro ⟨hA, hB⟩
      rcases hA with ha | ha <;> rcases hB with hb | hb
      · exact hno_both4 v4 a1 b1 ha1B hb1'.1 (by rw [hCfa1_eq, hA4]) hB4 (by rw [hCfa1_eq]; exact hdisj_AB) ha hb
      · exact hno_both4 v4 a1 b2 ha1B hb2'.1 (by rw [hCfa1_eq, hA4]) (by rw [hCfb2_eq, hB4]) (by rw [hCfa1_eq, hCfb2_eq]; exact hdisj_AB) ha hb
      · exact hno_both4 v4 a2 b1 ha2B hb1'.1 hA4 hB4 hdisj_AB ha hb
      · exact hno_both4 v4 a2 b2 ha2B hb2'.1 hA4 (by rw [hCfb2_eq, hB4]) (by rw [hCfb2_eq]; exact hdisj_AB) ha hb
    have hpair_force : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s],
        (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0) + (if s then 1 else 0) ≥ 2 →
        ¬ p → ¬ q → r ∧ s := fun p q r s _ _ _ _ hge hnp hnq => by
      rw [if_neg hnp, if_neg hnq] at hge
      by_cases hr : r <;> by_cases hs : s
      · exact ⟨hr, hs⟩
      · rw [if_pos hr, if_neg hs] at hge; omega
      · rw [if_neg hr, if_pos hs] at hge; omega
      · rw [if_neg hr, if_neg hs] at hge; omega
    by_cases hv0_BA : ({a1, v0} : Block) ∈ Grem L M ∧ ({a2, v0} : Block) ∈ Grem L M
    · have hv0_no_BB : ({b1, v0} : Block) ∉ Grem L M ∧ ({b2, v0} : Block) ∉ Grem L M :=
        ⟨fun h => hv0_not_both ⟨Or.inl hv0_BA.1, Or.inl h⟩, fun h => hv0_not_both ⟨Or.inl hv0_BA.1, Or.inr h⟩⟩
      have hv4_BB : ({b1, v4} : Block) ∈ Grem L M ∧ ({b2, v4} : Block) ∈ Grem L M :=
        hpair_force _ _ _ _ hBB_ge2 hv0_no_BB.1 hv0_no_BB.2
      have hv4_no_BA : ({a1, v4} : Block) ∉ Grem L M ∧ ({a2, v4} : Block) ∉ Grem L M :=
        ⟨fun h => hv4_not_both ⟨Or.inl h, Or.inl hv4_BB.1⟩, fun h => hv4_not_both ⟨Or.inr h, Or.inl hv4_BB.1⟩⟩
      exact hkill_side a1 a2 b1 b2 Acol Bcol ha2_ne.1.symm hb12 ha1B ha2B hb1'.1 hb2'.1 hB_eq hA4 hB4 hdisj_AB
        hCfa1_eq rfl rfl hCfb2_eq hb1'.2.2 hb2'.2.2 hGa2_b1 hGa2_b2 hv0_BA.1 hv0_BA.2 hv4_no_BA.1 hv4_no_BA.2
    · have hv4_BA : ({a1, v4} : Block) ∈ Grem L M ∧ ({a2, v4} : Block) ∈ Grem L M := by
        by_cases hv0_anyA : ({a1, v0} : Block) ∈ Grem L M ∨ ({a2, v0} : Block) ∈ Grem L M
        · have hv0_no_BB : ({b1, v0} : Block) ∉ Grem L M ∧ ({b2, v0} : Block) ∉ Grem L M :=
            ⟨fun h => hv0_not_both ⟨hv0_anyA, Or.inl h⟩, fun h => hv0_not_both ⟨hv0_anyA, Or.inr h⟩⟩
          have hv4_BB : ({b1, v4} : Block) ∈ Grem L M ∧ ({b2, v4} : Block) ∈ Grem L M :=
            hpair_force _ _ _ _ hBB_ge2 hv0_no_BB.1 hv0_no_BB.2
          have hv4_no_BA : ({a1, v4} : Block) ∉ Grem L M ∧ ({a2, v4} : Block) ∉ Grem L M :=
            ⟨fun h => hv4_not_both ⟨Or.inl h, Or.inl hv4_BB.1⟩, fun h => hv4_not_both ⟨Or.inr h, Or.inl hv4_BB.1⟩⟩
          rw [if_neg hv4_no_BA.1, if_neg hv4_no_BA.2] at hBA_ge2
          by_cases h1 : ({a1, v0} : Block) ∈ Grem L M <;> by_cases h2 : ({a2, v0} : Block) ∈ Grem L M
          · exact (hv0_BA ⟨h1, h2⟩).elim
          · rw [if_pos h1, if_neg h2] at hBA_ge2; omega
          · rw [if_neg h1, if_pos h2] at hBA_ge2; omega
          · rw [if_neg h1, if_neg h2] at hBA_ge2; omega
        · exact hpair_force _ _ _ _ hBA_ge2 (fun h => hv0_anyA (Or.inl h)) (fun h => hv0_anyA (Or.inr h))
      have hv4_no_BB : ({b1, v4} : Block) ∉ Grem L M ∧ ({b2, v4} : Block) ∉ Grem L M :=
        ⟨fun h => hv4_not_both ⟨Or.inl hv4_BA.1, Or.inl h⟩, fun h => hv4_not_both ⟨Or.inl hv4_BA.1, Or.inr h⟩⟩
      have hv0_BB : ({b1, v0} : Block) ∈ Grem L M ∧ ({b2, v0} : Block) ∈ Grem L M := by
        rw [if_neg hv4_no_BB.1, if_neg hv4_no_BB.2] at hBB_ge2
        by_cases h1 : ({b1, v0} : Block) ∈ Grem L M <;> by_cases h2 : ({b2, v0} : Block) ∈ Grem L M
        · exact ⟨h1, h2⟩
        · rw [if_pos h1, if_neg h2] at hBB_ge2; omega
        · rw [if_neg h1, if_pos h2] at hBB_ge2; omega
        · rw [if_neg h1, if_neg h2] at hBB_ge2; omega
      exact hkill_side b1 b2 a1 a2 Bcol Acol hb12 ha2_ne.1.symm hb1'.1 hb2'.1 ha1B ha2B
        (by rw [hB_eq]; ext x; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp, by rintro (rfl|rfl|rfl|rfl) <;> simp⟩) hB4 hA4 hdisj_AB.symm
        rfl hCfb2_eq hCfa1_eq rfl (by rw [pair_comm]; exact hb1'.2.2) (by rw [pair_comm]; exact hGa2_b1)
        (by rw [pair_comm]; exact hb2'.2.2) (by rw [pair_comm]; exact hGa2_b2) hv0_BB.1 hv0_BB.2 hv4_no_BB.1 hv4_no_BB.2

/- ## Section 5: Main Theorem for `H2` -/

theorem solve_H2 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hL34 : L.card = 34)
    (hL3_16 : (L.filter fun b => 3 ≤ b.card).card = 16)
    (hge2 : ∀ v : Fin 12, 2 ≤ (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card)
    (hn2_pos : 1 ≤ (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card)
    (hn2_le2 : (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card = 2).card ≤ 2)
    (_hH5_ge3 : 3 ≤ (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card)
    (hH5_le5 : (univ.filter fun v : Fin 12 => (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card ≤ 3).card ≤ 5) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  have hdeg_eq : ∀ v : Fin 12, deg (L3 L) v = (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card := fun v => by
    unfold deg inc L3; congr 1; ext b; simp only [mem_filter]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  have hge2' : ∀ v : Fin 12, 2 ≤ deg (L3 L) v := fun v => by rw [hdeg_eq]; exact hge2 v
  have hn2_pos' : 1 ≤ (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card := by
    convert hn2_pos using 2; ext v; simp [hdeg_eq]
  have hn2_le2' : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card ≤ 2 := by
    convert hn2_le2 using 2; ext v; simp [hdeg_eq]
  have hH5_le5' : (H5 L).card ≤ 5 := by
    convert hH5_le5 using 2; unfold H5; ext v; simp [hdeg_eq]
  -- Eliminate (0, 2, 3) via E19H4H4Pair8.sum_deg2_subset_le:
  -- if |H5| = 5 and n2 = 2, then sum_{v ∈ H5} d2(v) = 7 + 7 + 5 + 5 + 5 = 29 > 18 + C(5,2) = 28!
  have h5_imp_n2_1 : (H5 L).card = 5 → (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1 := by
    intro h5; by_contra hne1
    have hn2_2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 2 := by omega
    obtain ⟨a, b, hab, h2f⟩ := card_eq_two.mp hn2_2
    have ham : a ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := h2f.symm ▸ mem_insert_self a {b}
    have hbm : b ∈ univ.filter (fun v : Fin 12 => deg (L3 L) v = 2) := h2f.symm ▸ mem_insert_of_mem (mem_singleton_self b)
    have ha_d3 : deg (L3 L) a = 2 := (mem_filter.mp ham).2
    have hb_d3 : deg (L3 L) b = 2 := (mem_filter.mp hbm).2
    have ha_H5 : a ∈ H5 L := mem_filter.mpr ⟨mem_univ a, by omega⟩
    have hb_H5 : b ∈ H5 L := mem_filter.mpr ⟨mem_univ b, by omega⟩
    have hrem3 : (((H5 L).erase a).erase b).card = 3 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb_H5⟩), card_erase_of_mem ha_H5, h5]
    have hsum_d2 : ∑ v ∈ H5 L, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 29 := by
      have heq2 : ∀ v : Fin 12, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = deg (E2 L) v := fun v => by
        unfold deg inc E2; congr 1; ext e; simp only [mem_filter]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
      rw [sum_congr rfl fun v _ => heq2 v]
      have hsplit1 : H5 L = insert a ((H5 L).erase a) := (insert_erase ha_H5).symm
      have hsplit2 : (H5 L).erase a = insert b (((H5 L).erase a).erase b) :=
        (insert_erase (mem_erase.mpr ⟨hab.symm, hb_H5⟩)).symm
      rw [hsplit1, sum_insert (notMem_erase a _), hsplit2, sum_insert (notMem_erase b _)]
      have h1 : deg (E2 L) a = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 a; omega
      have h2 : deg (E2 L) b = 7 := by have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 b; omega
      have h3 : ∑ v ∈ ((H5 L).erase a).erase b, deg (E2 L) v = 15 := by
        have hpt : ∀ v ∈ ((H5 L).erase a).erase b, deg (E2 L) v = 5 := fun v hv => by
          have hvb := (mem_erase.mp hv).1
          have hva := (mem_erase.mp (mem_erase.mp hv).2).1
          have hvH := (mem_erase.mp (mem_erase.mp hv).2).2
          have h2v := hge2' v; have hlev := (mem_filter.mp hvH).2
          have hne2 : deg (L3 L) v ≠ 2 := fun h => by
            have hm : v ∈ ({a, b} : Block) := h2f ▸ mem_filter.mpr ⟨mem_univ v, h⟩
            simp [hva, hvb] at hm
          have := deg_E2_add_two_L3_eq_11 hsize hlin hcov hle3 v; omega
        rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hrem3]
      omega
    have hbound := E19H4H4Pair8.sum_deg2_subset_le L hsize hle3 hL34 hL3_16 (H5 L)
    rw [h5, hsum_d2] at hbound; omega
  -- Exact 8-pair-coloring from E19H4H4Pair8:
  obtain ⟨c3, hc3, hpair⟩ := E19H4H4Pair8.pair_color_8_of_card_16 (L3 L)
    (fun A hA => card_eq_three_of_mem_L3 hle3 hA)
    (fun A hA B hB hne => hlin A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hne) hL3_16
  -- Stage 1: Construct M₀ with ∀ v, deg_{G'}(v) ≤ 4!
  have hexM0 : ∃ M₀ : Fin 8 → Space, IsV4 L c3 M₀ := by
    by_cases hn2_1 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 1
    · exact exists_deg_le_four_n2_one hsize hlin hcov hle3 hc3 hpair hge2' hn2_1 hH5_le5'
    · have hn2_2 : (univ.filter fun v : Fin 12 => deg (L3 L) v = 2).card = 2 := by omega
      have hH5_le4 : (H5 L).card ≤ 4 := by
        by_contra hgt; have := h5_imp_n2_1 (by omega); omega
      exact exists_deg_le_four_n2_two hsize hlin hcov hle3 hc3 hpair hge2' hn2_2 hH5_le4
  -- Stage 2: Minimize scoreT over IsV4 to get T-acyclicity!
  obtain ⟨M₀, hM0⟩ := hexM0
  obtain ⟨M, hV4, hmin⟩ := exists_min_V4 M₀ hM0
  have hfor := forest_tight_H2 hsize hlin hcov hle3 hL3_16 hc3 hpair hge2' hn2_pos' hn2_le2' hH5_le5' h5_imp_n2_1 hV4 hmin
  refine E19H4H4Pair8.color_of_match_absorb_fournier_12 L hsize 8 (by omega) c3 hc3 M hV4.1.1 hV4.1.2.1 hV4.1.2.2.1 ?_ hV4.2 hfor
  intro i e he A hcA
  rw [disjoint_left]; intro w hwe hwA
  exact (mem_sdiff.mp (hV4.1.2.2.2 i e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hcA⟩, hwA⟩)

end E19H14H2

end

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro L hsize hlin hcov hle3 hL34 hL3_16 hge2 hn2_pos hn2_le2 hH5_ge3 hH5_le5 _hMpack
  exact E19H14H2.solve_H2 L hsize hlin hcov hle3 hL34 hL3_16 hge2 hn2_pos hn2_le2 hH5_ge3 hH5_le5
