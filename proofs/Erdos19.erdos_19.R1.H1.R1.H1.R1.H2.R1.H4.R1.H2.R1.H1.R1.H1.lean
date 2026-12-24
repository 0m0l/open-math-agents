import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1

/-!
Purely analytic proof of
`OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1` (Group B, k = 4).

We minimize the convex degree potential `Phi(N) = sum_{v : Fin 12} (deg_{G'}(v) - 7)^2` over
valid matchings `N : Fin 4 -> Space` satisfying the Stage-1 cone bounds `deg_{G'}(c0) <= 7`
and `deg_{G'}(c1) <= 8`.
1. Part 1 (`deg_Grem_le_eight`): if `deg_{G'}(x) >= 9`, then `x in W` has `d2 = 9, h = 0`,
   3 free colors, and `c0, c1` supply >= 3 distinct `W`-partners with `d2 = 9, h = 1`,
   at least one outside `b_x`, giving a Move 1 contradiction.
2. Part 2 (`forest_tight_of_min`): if a nonempty 2-core `B` exists inside `{v : deg_{G'}(v) = 8}`,
   pick `u1 != u2 in BA` and `v in BB` with `{u1, v}, {u2, v} in G'`. Every vertex in the
   remaining set `Q` is not free in any of the 4 colors, hence has `deg_{G'} <= 6`. Counting
   blocks inside `S_avail` and pairs on `Q` closes both Subcase A (`b_{u1} = b_{u2}`) and
   Subcase B (`{u1, u2} in N`).
-/

section

open Finset
open scoped Classical

namespace E19H21H1

abbrev Block := Finset (Fin 12)
abbrev Space := Finset Block

def L3 (L : Space) : Space := L.filter fun b => 3 ≤ b.card
def E2 (L : Space) : Space := L.filter fun b => b.card = 2
def Wset (L : Space) : Block := (L3 L).biUnion id

def inc (S : Space) (v : Fin 12) : Space := S.filter fun e => v ∈ e
def deg (S : Space) (v : Fin 12) : ℕ := (inc S v).card

def Cset (L3S : Space) (c3 : ↑L3S → Fin 4) (c : Fin 4) : Block :=
  (L3S.attach.filter fun A => c3 A = c).biUnion fun A => A.1

def Uset (L3S : Space) (c3 : ↑L3S → Fin 4) (c : Fin 4) : Block :=
  univ \ Cset L3S c3 c

def Grem (L : Space) (N : Fin 4 → Space) : Space :=
  E2 L \ univ.biUnion N

def phi (L : Space) (N : Fin 4 → Space) : ℕ :=
  ∑ v : Fin 12, (deg (Grem L N) v - 7) ^ 2

def IsValid (L : Space) (c3 : ↑(L3 L) → Fin 4) (c0 c1 : Fin 12) (N : Fin 4 → Space) : Prop :=
  (∀ i, N i ⊆ E2 L) ∧
  (∀ i, ∀ e₁ ∈ N i, ∀ e₂ ∈ N i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
  (∀ i j : Fin 4, i ≠ j → Disjoint (N i) (N j)) ∧
  (∀ i, ∀ e ∈ N i, e ⊆ Uset (L3 L) c3 i) ∧
  deg (Grem L N) c0 ≤ 7 ∧
  deg (Grem L N) c1 ≤ 8

private lemma pair_card_eq_two_mem {e : Block} {v : Fin 12} (he : e.card = 2) (hv : v ∈ e) :
    ∃ w : Fin 12, w ≠ v ∧ e = {v, w} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact ⟨b, hab.symm, rfl⟩
  · exact ⟨a, hab, pair_comm _ _⟩

private lemma deg_matching_le_one {S : Space}
    (hm : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg S v ≤ 1 := by
  refine card_le_one.mpr ?_
  intro e₁ he₁ e₂ he₂
  by_contra hne
  exact disjoint_left.mp (hm e₁ (mem_filter.mp he₁).1 e₂ (mem_filter.mp he₂).1 hne)
    (mem_filter.mp he₁).2 (mem_filter.mp he₂).2

private lemma deg_matching_eq_zero_iff {S : Space}
    (_hm : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg S v = 0 ↔ ∀ e ∈ S, v ∉ e := by
  simp only [deg, inc, card_eq_zero, eq_empty_iff_forall_notMem, mem_filter, not_and]

private lemma deg_matching_eq_one_iff {S : Space}
    (hm : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂) (v : Fin 12) :
    deg S v = 1 ↔ ∃ e ∈ S, v ∈ e := by
  constructor
  · intro h1
    obtain ⟨e, he⟩ := card_pos.mp (by unfold deg at h1; omega : 0 < (inc S v).card)
    exact ⟨e, (mem_filter.mp he).1, (mem_filter.mp he).2⟩
  · rintro ⟨e, he, hve⟩
    have hpos : 0 < deg S v := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩⟩
    have hle := deg_matching_le_one hm v
    omega

private lemma deg_biUnion_eq_sum {N : Fin 4 → Space}
    (hpw : ∀ i j : Fin 4, i ≠ j → Disjoint (N i) (N j)) (v : Fin 12) :
    deg (univ.biUnion N) v = ∑ i : Fin 4, deg (N i) v := by
  unfold deg inc
  have hfilter : (univ.biUnion N).filter (fun e => v ∈ e) = univ.biUnion (fun i => inc (N i) v) := by
    ext e; simp [inc, mem_biUnion, mem_filter]
  rw [hfilter, card_biUnion]
  · rfl
  · intro i _ j _ hij
    exact (hpw i j hij).mono (filter_subset _ _) (filter_subset _ _)

private lemma deg_Grem_add_sum_N {L : Space} {c3 : ↑(L3 L) → Fin 4} {c0 c1 : Fin 12} {N : Fin 4 → Space}
    (hV : IsValid L c3 c0 c1 N) (v : Fin 12) :
    deg (Grem L N) v + ∑ i : Fin 4, deg (N i) v = deg (E2 L) v := by
  have hsub : univ.biUnion N ⊆ E2 L := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hV.1 i hi
  have hsub_inc : inc (univ.biUnion N) v ⊆ inc (E2 L) v := filter_subset_filter _ hsub
  have hGinc : inc (Grem L N) v = inc (E2 L) v \ inc (univ.biUnion N) v := by
    ext e; simp only [inc, Grem, mem_filter, mem_sdiff]; tauto
  rw [← deg_biUnion_eq_sum hV.2.2.1 v]
  unfold deg
  rw [hGinc, card_sdiff_add_card_eq_card hsub_inc]

/-- Linear-space degree identity on `Fin 12`: `deg (E2 L) v + ∑_{b ∈ inc (L3 L) v} (b.card - 1) = 11`. -/
private lemma deg_E2_add_sum_L3_eq_11 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (v : Fin 12) :
    deg (E2 L) v + ∑ b ∈ inc (L3 L) v, (b.card - 1) = 11 := by
  have hdisj : (inc L v : Set Block).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro w hwa hwb
    have hwv : w ≠ v := (mem_erase.mp hwa).1
    have hwa' : w ∈ a := (mem_erase.mp hwa).2
    have hwb' : w ∈ b := (mem_erase.mp hwb).2
    have hva : v ∈ a := (mem_filter.mp ha).2
    have hvb : v ∈ b := (mem_filter.mp hb).2
    have h2 : ({v, w} : Block) ⊆ a ∩ b := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_inter.mpr ⟨by assumption, by assumption⟩
    have hle := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    have := card_le_card h2; rw [card_pair hwv.symm] at this; omega
  have hun : (inc L v).biUnion (fun b => b.erase v) = univ.erase v := by
    ext w
    simp only [mem_biUnion, mem_erase, mem_univ, and_true, inc, mem_filter]
    constructor
    · rintro ⟨_, _, hwv, _⟩; exact hwv
    · intro hwv
      obtain ⟨e, heL, hve, hwe⟩ := hcov v w hwv.symm
      exact ⟨e, ⟨heL, hve⟩, hwv, hwe⟩
  have h11 : ∑ b ∈ inc L v, (b.card - 1) = 11 := by
    have hcard : ((inc L v).biUnion (fun b => b.erase v)).card = 11 := by
      rw [hun, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    rw [card_biUnion hdisj] at hcard
    rw [← hcard]
    refine sum_congr rfl fun b hb => ?_
    rw [card_erase_of_mem (mem_filter.mp hb).2]
  have hsplit : inc L v = inc (E2 L) v ∪ inc (L3 L) v := by
    ext b; simp only [inc, E2, L3, mem_union, mem_filter]
    constructor
    · rintro ⟨hbL, hvb⟩; have := hsize b hbL; by_cases h2 : b.card = 2
      · exact Or.inl ⟨⟨hbL, h2⟩, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨⟨hbL, _⟩, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  have hdisj23 : Disjoint (inc (E2 L) v) (inc (L3 L) v) := by
    rw [disjoint_left]; intro b h2 h3
    have hc2 := (mem_filter.mp (mem_filter.mp h2).1).2
    have hc3 := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  rw [hsplit, sum_union hdisj23] at h11
  have h2sum : ∑ b ∈ inc (E2 L) v, (b.card - 1) = deg (E2 L) v := by
    calc ∑ b ∈ inc (E2 L) v, (b.card - 1)
        = ∑ _b ∈ inc (E2 L) v, 1 := sum_congr rfl fun b hb => by
            have hc2 := (mem_filter.mp (mem_filter.mp hb).1).2; omega
      _ = deg (E2 L) v := by simp [deg]
  omega

private lemma deg_E2_add_two_L3_le_11 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) (v : Fin 12) :
    deg (E2 L) v + 2 * deg (L3 L) v ≤ 11 := by
  have h11 := deg_E2_add_sum_L3_eq_11 hsize hlin hcov v
  have hge : 2 * deg (L3 L) v ≤ ∑ b ∈ inc (L3 L) v, (b.card - 1) := by
    calc 2 * deg (L3 L) v = ∑ _b ∈ inc (L3 L) v, 2 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∑ b ∈ inc (L3 L) v, (b.card - 1) := sum_le_sum fun b hb => by
          have := (mem_filter.mp (mem_filter.mp hb).1).2; omega
  omega

private lemma deg_E2_eq_11_of_not_W {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 12} (hv : v ∉ Wset L) :
    deg (E2 L) v = 11 := by
  have h11 := deg_E2_add_sum_L3_eq_11 hsize hlin hcov v
  have hemp : inc (L3 L) v = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro b hb
    exact hv (mem_biUnion.mpr ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩)
  rw [hemp, sum_empty, add_zero] at h11; exact h11

private lemma pair_mem_E2_of_not_W {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Fin 12} (huv : u ≠ v) (hu : u ∉ Wset L) :
    ({u, v} : Block) ∈ E2 L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have hge2 := hsize e heL
  have hlt3 : ¬ 3 ≤ e.card := fun h3 => hu (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨heL, h3⟩, hue⟩)
  have he2 : e.card = 2 := by omega
  have hsub : ({u, v} : Block) ⊆ e := fun w hw => by
    simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have heq : ({u, v} : Block) = e := eq_of_subset_of_card_le hsub (by rw [card_pair huv, he2])
  rw [heq]; exact mem_filter.mpr ⟨heL, he2⟩

private lemma unique_block_of_deg_L3_eq_1 {L : Space} {v : Fin 12} (hd : deg (L3 L) v = 1) :
    ∃ b ∈ L3 L, v ∈ b ∧ ∀ b' ∈ L3 L, v ∈ b' → b' = b := by
  obtain ⟨b, hb⟩ := card_eq_one.mp hd
  have hb' : b ∈ inc (L3 L) v := hb.symm ▸ mem_singleton_self b
  refine ⟨b, (mem_filter.mp hb').1, (mem_filter.mp hb').2, fun b' hb'L hvb' => ?_⟩
  have hm : b' ∈ ({b} : Space) := hb ▸ mem_filter.mpr ⟨hb'L, hvb'⟩
  exact mem_singleton.mp hm

private lemma unique_triple_of_deg_E2_eq_9 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 12} (hvW : v ∈ Wset L) (hd9 : deg (E2 L) v = 9) :
    ∃ b ∈ L3 L, v ∈ b ∧ b.card = 3 ∧ deg (L3 L) v = 1 ∧ (∀ b' ∈ L3 L, v ∈ b' → b' = b) := by
  have hpos : 1 ≤ deg (L3 L) v := by
    obtain ⟨b, hb3, hvb⟩ := mem_biUnion.mp hvW
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hvb⟩⟩
  have hle := deg_E2_add_two_L3_le_11 hsize hlin hcov v
  have hd1 : deg (L3 L) v = 1 := by omega
  obtain ⟨b, hb3, hvb, huniq⟩ := unique_block_of_deg_L3_eq_1 hd1
  have h11 := deg_E2_add_sum_L3_eq_11 hsize hlin hcov v
  have hinc_eq : inc (L3 L) v = {b} := by
    ext b'; simp only [inc, mem_filter, mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => huniq b' h1 h2, fun h => h ▸ ⟨hb3, hvb⟩⟩
  rw [hinc_eq, sum_singleton] at h11
  exact ⟨b, hb3, hvb, by omega, hd1, huniq⟩

private lemma pair_mem_E2_of_not_in_unique_block {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v w : Fin 12} {b : Block} (hvw : v ≠ w)
    (huniq : ∀ b' ∈ L3 L, v ∈ b' → b' = b) (hw : w ∉ b) :
    ({v, w} : Block) ∈ E2 L := by
  obtain ⟨e, heL, hve, hwe⟩ := hcov v w hvw
  have hge2 := hsize e heL
  have hlt3 : ¬ 3 ≤ e.card := fun h3 => by
    have heq := huniq e (mem_filter.mpr ⟨heL, h3⟩) hve
    exact hw (heq ▸ hwe)
  have he2 : e.card = 2 := by omega
  have hsub : ({v, w} : Block) ⊆ e := fun z hz => by
    simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
  have heq : ({v, w} : Block) = e := eq_of_subset_of_card_le hsub (by rw [card_pair hvw, he2])
  rw [heq]; exact mem_filter.mpr ⟨heL, he2⟩

private lemma card_covered_colors_eq_deg {L : Space} {c3 : ↑(L3 L) → Fin 4}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 12) :
    (univ.filter fun i : Fin 4 => v ∈ Cset (L3 L) c3 i).card = deg (L3 L) v := by
  have himg : univ.filter (fun i : Fin 4 => v ∈ Cset (L3 L) c3 i) =
      ((L3 L).attach.filter fun A => v ∈ A.1).image c3 := by
    ext i; simp only [Cset, mem_filter, mem_univ, true_and, mem_biUnion, mem_image]
    constructor
    · rintro ⟨A, ⟨_, rfl⟩, hvA⟩; exact ⟨A, ⟨mem_attach _ _, hvA⟩, rfl⟩
    · rintro ⟨A, ⟨_, hvA⟩, rfl⟩; exact ⟨A, ⟨mem_attach _ _, rfl⟩, hvA⟩
  rw [himg, card_image_of_injOn]
  · unfold deg inc
    refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ⟨⟨b, (mem_filter.mp hb).1⟩,
        mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩)
  · intro A hA B hB hEq
    by_contra hne
    exact hc3 A B hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2, (mem_filter.mp (mem_coe.mp hB)).2⟩⟩ hEq

private lemma card_uncovered_colors_eq {L : Space} {c3 : ↑(L3 L) → Fin 4}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (v : Fin 12) :
    (univ.filter fun i : Fin 4 => v ∈ Uset (L3 L) c3 i).card = 4 - deg (L3 L) v := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (p := fun i => v ∈ Cset (L3 L) c3 i)
  have heq : (univ.filter fun i : Fin 4 => ¬ v ∈ Cset (L3 L) c3 i) =
      (univ.filter fun i : Fin 4 => v ∈ Uset (L3 L) c3 i) := by
    ext i; simp [Uset, mem_filter, mem_sdiff]
  rw [heq, card_covered_colors_eq_deg hc3 v, card_univ, Fintype.card_fin] at h1
  omega

/-- Convert any valid matching `N₀` (not necessarily disjoint across colors) into a pairwise-disjoint
valid matching `N` with the exact same `univ.biUnion`. -/
private lemma exists_min_valid {L : Space} {c3 : ↑(L3 L) → Fin 4} {c0 c1 : Fin 12}
    (N₀ : Fin 4 → Space)
    (hN0L2 : ∀ c, N₀ c ⊆ E2 L)
    (hN0match : ∀ c, ∀ e₁ ∈ N₀ c, ∀ e₂ ∈ N₀ c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0L3 : ∀ (A : ↑(L3 L)) e, e ∈ N₀ (c3 A) → Disjoint A.1 e)
    (hN0c0 : deg (Grem L N₀) c0 ≤ 7)
    (hN0c1 : deg (Grem L N₀) c1 ≤ 8) :
    ∃ N : Fin 4 → Space, IsValid L c3 c0 c1 N ∧ ∀ N', IsValid L c3 c0 c1 N' → phi L N ≤ phi L N' := by
  let N₁ : Fin 4 → Space := fun i => N₀ i \ (univ.filter (fun j : Fin 4 => j < i)).biUnion N₀
  have hbi_eq : univ.biUnion N₁ = univ.biUnion N₀ := by
    ext e; simp only [N₁, mem_biUnion, mem_univ, true_and, mem_sdiff, mem_filter]
    constructor
    · rintro ⟨i, hi, _⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      let S := univ.filter fun j : Fin 4 => e ∈ N₀ j
      have hSne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      let j₀ := S.min' hSne
      have hj₀ : e ∈ N₀ j₀ := (mem_filter.mp (min'_mem S hSne)).2
      refine ⟨j₀, hj₀, ?_⟩
      rintro ⟨j, hjlt, hj⟩
      have hle : j₀ ≤ j := min'_le S j (mem_filter.mpr ⟨mem_univ j, hj⟩)
      exact not_le_of_gt hjlt hle
  have hN1V : IsValid L c3 c0 c1 N₁ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i e he; exact hN0L2 i (mem_sdiff.mp he).1
    · intro i e₁ h1 e₂ h2 hne; exact hN0match i e₁ (mem_sdiff.mp h1).1 e₂ (mem_sdiff.mp h2).1 hne
    · intro i j hij; rw [disjoint_left]; intro e hi hj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (mem_sdiff.mp hj).2 (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hlt⟩, (mem_sdiff.mp hi).1⟩)
      · exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hgt⟩, (mem_sdiff.mp hj).1⟩)
    · intro i e he w hwe
      refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
      intro hwC
      obtain ⟨A, hAf, hwA⟩ := mem_biUnion.mp hwC
      have hcA : c3 A = i := (mem_filter.mp hAf).2
      exact disjoint_left.mp (hN0L3 A e (hcA.symm ▸ (mem_sdiff.mp he).1)) hwA hwe
    · simpa [Grem, hbi_eq] using hN0c0
    · simpa [Grem, hbi_eq] using hN0c1
  let allN : Finset (Fin 4 → Space) := Fintype.piFinset fun _ : Fin 4 => (E2 L).powerset
  let validS : Finset (Fin 4 → Space) := allN.filter fun N => IsValid L c3 c0 c1 N
  have hne : validS.Nonempty := ⟨N₁, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (hN1V.1 i), hN1V⟩⟩
  obtain ⟨N, hNmem, hNmin⟩ := exists_min_image validS (phi L) hne
  refine ⟨N, (mem_filter.mp hNmem).2, fun N' hV' => hNmin N' ?_⟩
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_powerset.mpr (hV'.1 i), hV'⟩

/-- Move 1: adding an edge `{u, v} ∈ Grem L N` to `N c` where both `u, v` are uncovered and unmatched. -/
private lemma add_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 4} {c0 c1 : Fin 12} {N : Fin 4 → Space}
    (hV : IsValid L c3 c0 c1 N) {c : Fin 4} {u v : Fin 12} (huv : u ≠ v)
    (heG : ({u, v} : Block) ∈ Grem L N)
    (huU : u ∈ Uset (L3 L) c3 c) (hvU : v ∈ Uset (L3 L) c3 c)
    (hu0 : deg (N c) u = 0) (hv0 : deg (N c) v = 0) :
    let N' := Function.update N c (insert ({u, v} : Block) (N c))
    IsValid L c3 c0 c1 N' ∧
    ∀ w : Fin 12, deg (Grem L N') w = deg (Grem L N) w - (if w = u ∨ w = v then 1 else 0) := by
  have heE2 : ({u, v} : Block) ∈ E2 L := (mem_sdiff.mp heG).1
  have heNotU : ({u, v} : Block) ∉ univ.biUnion N := (mem_sdiff.mp heG).2
  have huNo : ∀ e ∈ N c, u ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) u).mp hu0
  have hvNo : ∀ e ∈ N c, v ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) v).mp hv0
  let N' := Function.update N c (insert ({u, v} : Block) (N c))
  have hbi_eq : univ.biUnion N' = insert ({u, v} : Block) (univ.biUnion N) := by
    ext e; simp only [N', mem_biUnion, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi; rcases mem_insert.mp hi with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨i, h⟩
      · rw [Function.update_of_ne hic] at hi; exact Or.inr ⟨i, hi⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨c, by rw [Function.update_self]; exact mem_insert_self _ _⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by rw [Function.update_self]; exact mem_insert_of_mem hi⟩
        · exact ⟨i, by rw [Function.update_of_ne hic]; exact hi⟩
  have hG_eq : Grem L N' = (Grem L N).erase ({u, v} : Block) := by
    ext e; simp only [Grem, hbi_eq, mem_sdiff, mem_erase, mem_insert, not_or]; tauto
  have hdeg' : ∀ w : Fin 12, deg (Grem L N') w = deg (Grem L N) w - (if w = u ∨ w = v then 1 else 0) := by
    intro w
    unfold deg inc
    rw [hG_eq]
    have hfeq : ((Grem L N).erase ({u, v} : Block)).filter (fun e => w ∈ e) =
        (inc (Grem L N) w).erase ({u, v} : Block) := by
      ext e; simp only [inc, mem_filter, mem_erase]; tauto
    rw [hfeq]
    by_cases hw : w = u ∨ w = v
    · rw [if_pos hw]
      have hmem : ({u, v} : Block) ∈ inc (Grem L N) w := mem_filter.mpr ⟨heG, by rcases hw with rfl | rfl <;> simp⟩
      rw [card_erase_of_mem hmem]; rfl
    · rw [if_neg hw]
      have hnmem : ({u, v} : Block) ∉ inc (Grem L N) w := fun h => by
        have hm := (mem_filter.mp h).2; simp only [mem_insert, mem_singleton] at hm; exact hw hm
      rw [erase_eq_of_notMem hnmem]; rfl
  have hV' : IsValid L c3 c0 c1 N' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self]; exact insert_subset_iff.mpr ⟨heE2, hV.1 i⟩
      · simp only [N', Function.update_of_ne hic]; exact hV.1 i
    · intro i e₁ h1 e₂ h2 hne
      by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self, mem_insert] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl; exact huNo e₂ h2 hw2; exact hvNo e₂ h2 hw2
        · rw [disjoint_right]; intro w hw2 hw1; simp only [mem_insert, mem_singleton] at hw2
          rcases hw2 with rfl | rfl; exact huNo e₁ h1 hw1; exact hvNo e₁ h1 hw1
        · exact hV.2.1 i e₁ h1 e₂ h2 hne
      · simp only [N', Function.update_of_ne hic] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij
      by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self, Function.update_of_ne hij.symm]
        rw [disjoint_left]; intro e he1 he2
        rcases mem_insert.mp he1 with rfl | he1'
        · exact heNotU (mem_biUnion.mpr ⟨j, mem_univ j, he2⟩)
        · exact disjoint_left.mp (hV.2.2.1 i j hij) he1' he2
      · by_cases hjc : j = c
        · subst hjc; simp only [N', Function.update_self, Function.update_of_ne hic]
          rw [disjoint_right]; intro e he2 he1
          rcases mem_insert.mp he2 with rfl | he2'
          · exact heNotU (mem_biUnion.mpr ⟨i, mem_univ i, he1⟩)
          · exact disjoint_left.mp (hV.2.2.1 i j hij) he1 he2'
        · simp only [N', Function.update_of_ne hic, Function.update_of_ne hjc]; exact hV.2.2.1 i j hij
    · intro i e he; by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self, mem_insert] at he
        rcases he with rfl | he'
        · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact huU; exact hvU
        · exact hV.2.2.2.1 i e he'
      · simp only [N', Function.update_of_ne hic] at he; exact hV.2.2.2.1 i e he
    · rw [hdeg' c0]; have := hV.2.2.2.2.1; omega
    · rw [hdeg' c1]; have := hV.2.2.2.2.2; omega
  exact ⟨hV', hdeg'⟩

/-- Move 2: swapping `{y, z} ∈ N c` with `{x, y} ∈ Grem L N` (requiring cone bounds to be preserved). -/
private lemma swap_edge_valid {L : Space} {c3 : ↑(L3 L) → Fin 4} {c0 c1 : Fin 12} {N : Fin 4 → Space}
    (hV : IsValid L c3 c0 c1 N) {c : Fin 4} {x y z : Fin 12}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (heG : ({x, y} : Block) ∈ Grem L N) (heM : ({y, z} : Block) ∈ N c)
    (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (N c) x = 0)
    (hc0_ok : z = c0 → deg (Grem L N) c0 ≤ 6)
    (hc1_ok : z = c1 → deg (Grem L N) c1 ≤ 7) :
    let N' := Function.update N c (insert ({x, y} : Block) ((N c).erase ({y, z} : Block)))
    IsValid L c3 c0 c1 N' ∧
    ∀ w : Fin 12, deg (Grem L N') w =
      if w = x then deg (Grem L N) x - 1
      else if w = z then deg (Grem L N) z + 1
      else deg (Grem L N) w := by
  have heE2 : ({x, y} : Block) ∈ E2 L := (mem_sdiff.mp heG).1
  have heNotU : ({x, y} : Block) ∉ univ.biUnion N := (mem_sdiff.mp heG).2
  have hyzE2 : ({y, z} : Block) ∈ E2 L := hV.1 c heM
  have hxNo : ∀ e ∈ N c, x ∉ e := (deg_matching_eq_zero_iff (hV.2.1 c) x).mp hx0
  have hyNoEr : ∀ e ∈ (N c).erase ({y, z} : Block), y ∉ e := fun e he => by
    have hne : e ≠ {y, z} := (mem_erase.mp he).1
    have he' : e ∈ N c := (mem_erase.mp he).2
    exact fun hy => disjoint_left.mp (hV.2.1 c e he' {y, z} heM hne) hy (mem_insert_self y {z})
  have hyU : y ∈ Uset (L3 L) c3 c := hV.2.2.2.1 c {y, z} heM (mem_insert_self y {z})
  have hne_xy_yz : ({x, y} : Block) ≠ {y, z} := fun h => by
    have hx : x ∈ ({y, z} : Block) := h ▸ mem_insert_self x {y}
    simp [hxy, hxz] at hx
  let N' := Function.update N c (insert ({x, y} : Block) ((N c).erase ({y, z} : Block)))
  have hbi_eq : univ.biUnion N' = insert ({x, y} : Block) ((univ.biUnion N).erase ({y, z} : Block)) := by
    ext e; simp only [N', mem_biUnion, mem_univ, true_and, mem_insert, mem_erase]
    constructor
    · rintro ⟨i, hi⟩
      by_cases hic : i = c
      · subst hic; rw [Function.update_self] at hi
        rcases mem_insert.mp hi with rfl | h
        · exact Or.inl rfl
        · exact Or.inr ⟨(mem_erase.mp h).1, i, (mem_erase.mp h).2⟩
      · rw [Function.update_of_ne hic] at hi
        have hne : e ≠ {y, z} := fun heq => disjoint_left.mp (hV.2.2.1 i c hic) hi (heq ▸ heM)
        exact Or.inr ⟨hne, i, hi⟩
    · rintro (rfl | ⟨hne, i, hi⟩)
      · exact ⟨c, by rw [Function.update_self]; exact mem_insert_self _ _⟩
      · by_cases hic : i = c
        · subst hic; exact ⟨i, by rw [Function.update_self]; exact mem_insert_of_mem (mem_erase.mpr ⟨hne, hi⟩)⟩
        · exact ⟨i, by rw [Function.update_of_ne hic]; exact hi⟩
  have hG_eq : Grem L N' = insert ({y, z} : Block) ((Grem L N).erase ({x, y} : Block)) := by
    ext e; simp only [Grem, hbi_eq, mem_sdiff, mem_insert, mem_erase, not_or, not_and]
    constructor
    · rintro ⟨he2, hne1, hnot2⟩
      by_cases h2 : e = {y, z}
      · exact Or.inl h2
      · exact Or.inr ⟨hne1, he2, hnot2 h2⟩
    · rintro (rfl | ⟨hne1, he2, hnotU⟩)
      · exact ⟨hyzE2, hne_xy_yz.symm, fun h => (h rfl).elim⟩
      · exact ⟨he2, hne1, fun _ => hnotU⟩
  have hyz_notG : ({y, z} : Block) ∉ (Grem L N).erase ({x, y} : Block) := fun h =>
    (mem_sdiff.mp (mem_erase.mp h).2).2 (mem_biUnion.mpr ⟨c, mem_univ c, heM⟩)
  have hdeg' : ∀ w : Fin 12, deg (Grem L N') w =
      if w = x then deg (Grem L N) x - 1
      else if w = z then deg (Grem L N) z + 1
      else deg (Grem L N) w := by
    intro w; unfold deg inc; rw [hG_eq]
    have hfeq : (insert ({y, z} : Block) ((Grem L N).erase ({x, y} : Block))).filter (fun e => w ∈ e) =
        if w ∈ ({y, z} : Block) then insert ({y, z} : Block) ((inc (Grem L N) w).erase ({x, y} : Block))
        else (inc (Grem L N) w).erase ({x, y} : Block) := by
      split_ifs with hw
      · ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hw'⟩; exact Or.inl rfl; exact Or.inr ⟨h1, h2, hw'⟩
        · rintro (rfl | ⟨h1, h2, h3⟩); exact ⟨Or.inl rfl, hw⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      · ext e; simp only [inc, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2⟩, hw'⟩; exact (hw hw').elim; exact ⟨h1, h2, hw'⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
    rw [hfeq]
    by_cases hwx : w = x
    · subst hwx
      have hnyz : w ∉ ({y, z} : Block) := by simp [hxy, hxz]
      have hm : ({w, y} : Block) ∈ inc (Grem L N) w := mem_filter.mpr ⟨heG, mem_insert_self w {y}⟩
      rw [if_neg hnyz, if_pos rfl, card_erase_of_mem hm]; rfl
    · by_cases hwz : w = z
      · subst hwz
        have hmyz : w ∈ ({y, w} : Block) := mem_insert_of_mem (mem_singleton_self w)
        have hnxy : ({x, y} : Block) ∉ inc (Grem L N) w := fun h => by
          have hm := (mem_filter.mp h).2; simp [hxz.symm, hyz.symm] at hm
        have hnot_in : ({y, w} : Block) ∉ inc (Grem L N) w := fun h =>
          hyz_notG (mem_erase.mpr ⟨hne_xy_yz.symm, (mem_filter.mp h).1⟩)
        rw [if_pos hmyz, if_neg hwx, if_pos rfl, erase_eq_of_notMem hnxy, card_insert_of_notMem hnot_in]; rfl
      · by_cases hwy : w = y
        · subst hwy
          have hmyz : w ∈ ({w, z} : Block) := mem_insert_self w {z}
          have hmxy : ({x, w} : Block) ∈ inc (Grem L N) w := mem_filter.mpr ⟨heG, mem_insert_of_mem (mem_singleton_self w)⟩
          have hnot_in : ({w, z} : Block) ∉ (inc (Grem L N) w).erase ({x, w} : Block) := fun h =>
            hyz_notG (mem_erase.mpr ⟨(mem_erase.mp h).1, (mem_filter.mp (mem_erase.mp h).2).1⟩)
          rw [if_pos hmyz, if_neg hwx, if_neg hwz, card_insert_of_notMem hnot_in, card_erase_of_mem hmxy]
          have hpos : 1 ≤ deg (Grem L N) w := card_pos.mpr ⟨{x, w}, hmxy⟩
          change deg (Grem L N) w - 1 + 1 = deg (Grem L N) w; omega
        · have hnyz : w ∉ ({y, z} : Block) := by simp [hwy, hwz]
          have hnxy : ({x, y} : Block) ∉ inc (Grem L N) w := fun h => by
            have hm := (mem_filter.mp h).2; simp [hwx, hwy] at hm
          rw [if_neg hnyz, if_neg hwx, if_neg hwz, erase_eq_of_notMem hnxy]; rfl
  have hV' : IsValid L c3 c0 c1 N' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self]
        exact insert_subset_iff.mpr ⟨heE2, (erase_subset _ _).trans (hV.1 i)⟩
      · simp only [N', Function.update_of_ne hic]; exact hV.1 i
    · intro i e₁ h1 e₂ h2 hne
      by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self, mem_insert] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact (hne rfl).elim
        · rw [disjoint_left]; intro w hw1 hw2; simp only [mem_insert, mem_singleton] at hw1
          rcases hw1 with rfl | rfl; exact hxNo e₂ (mem_of_mem_erase h2) hw2; exact hyNoEr e₂ h2 hw2
        · rw [disjoint_right]; intro w hw2 hw1; simp only [mem_insert, mem_singleton] at hw2
          rcases hw2 with rfl | rfl; exact hxNo e₁ (mem_of_mem_erase h1) hw1; exact hyNoEr e₁ h1 hw1
        · exact hV.2.1 i e₁ (mem_of_mem_erase h1) e₂ (mem_of_mem_erase h2) hne
      · simp only [N', Function.update_of_ne hic] at h1 h2; exact hV.2.1 i e₁ h1 e₂ h2 hne
    · intro i j hij
      by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self, Function.update_of_ne hij.symm]
        rw [disjoint_left]; intro e he1 he2
        rcases mem_insert.mp he1 with rfl | he1'
        · exact heNotU (mem_biUnion.mpr ⟨j, mem_univ j, he2⟩)
        · exact disjoint_left.mp (hV.2.2.1 i j hij) (mem_of_mem_erase he1') he2
      · by_cases hjc : j = c
        · subst hjc; simp only [N', Function.update_self, Function.update_of_ne hic]
          rw [disjoint_right]; intro e he2 he1
          rcases mem_insert.mp he2 with rfl | he2'
          · exact heNotU (mem_biUnion.mpr ⟨i, mem_univ i, he1⟩)
          · exact disjoint_left.mp (hV.2.2.1 i j hij) he1 (mem_of_mem_erase he2')
        · simp only [N', Function.update_of_ne hic, Function.update_of_ne hjc]; exact hV.2.2.1 i j hij
    · intro i e he; by_cases hic : i = c
      · subst hic; simp only [N', Function.update_self, mem_insert] at he
        rcases he with rfl | he'
        · intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl; exact hxU; exact hyU
        · exact hV.2.2.2.1 i e (mem_of_mem_erase he')
      · simp only [N', Function.update_of_ne hic] at he; exact hV.2.2.2.1 i e he
    · rw [hdeg' c0]; split_ifs with h1 h2
      · rw [← h1]; have := hV.2.2.2.2.1; omega
      · rw [← h2]; have := hc0_ok h2.symm; omega
      · exact hV.2.2.2.2.1
    · rw [hdeg' c1]; split_ifs with h1 h2
      · rw [← h1]; have := hV.2.2.2.2.2; omega
      · rw [← h2]; have := hc1_ok h2.symm; omega
      · exact hV.2.2.2.2.2
  exact ⟨hV', hdeg'⟩

/-- Optimality consequence of Move 1: no edge `{u, v} ∈ Grem L N` with `8 ≤ deg_{G'} u`
can have both `u, v` uncovered and unmatched in `c`. -/
private lemma no_addable_edge_of_min {L : Space} {c3 : ↑(L3 L) → Fin 4} {c0 c1 : Fin 12} {N : Fin 4 → Space}
    (hV : IsValid L c3 c0 c1 N) (hmin : ∀ N', IsValid L c3 c0 c1 N' → phi L N ≤ phi L N')
    {c : Fin 4} {u v : Fin 12} (huv : u ≠ v)
    (heG : ({u, v} : Block) ∈ Grem L N) (hu8 : 8 ≤ deg (Grem L N) u)
    (huU : u ∈ Uset (L3 L) c3 c) (hvU : v ∈ Uset (L3 L) c3 c)
    (hu0 : deg (N c) u = 0) : deg (N c) v ≠ 0 := by
  intro hv0
  obtain ⟨hV', hdeg'⟩ := add_edge_valid hV huv heG huU hvU hu0 hv0
  have hle := hmin _ hV'
  have hstrict : phi L (Function.update N c (insert ({u, v} : Block) (N c))) < phi L N := by
    refine sum_lt_sum (fun w _ => ?_) ⟨u, mem_univ u, ?_⟩
    · rw [hdeg' w]; split_ifs
      · exact Nat.pow_le_pow_left (by omega) 2
      · simp
    · rw [hdeg' u, if_pos (Or.inl rfl)]
      have : (deg (Grem L N) u - 1 - 7) < (deg (Grem L N) u - 7) := by omega
      exact Nat.pow_lt_pow_left this (by omega)
  omega

/-- Optimality consequence of Move 2: if `{x, y} ∈ Grem L N`, `{y, z} ∈ N c`, `x` is free in `c`,
`8 ≤ deg_{G'} x`, and `z ≠ c0`, then `deg_{G'} x - 1 ≤ deg_{G'} z`. -/
private lemma swap_partner_deg_ge_of_min {L : Space} {c3 : ↑(L3 L) → Fin 4} {c0 c1 : Fin 12} {N : Fin 4 → Space}
    (hV : IsValid L c3 c0 c1 N) (hmin : ∀ N', IsValid L c3 c0 c1 N' → phi L N ≤ phi L N')
    {c : Fin 4} {x y z : Fin 12} (hxy : x ≠ y) (hyz : y ≠ z) (hzc0 : z ≠ c0)
    (heG : ({x, y} : Block) ∈ Grem L N) (heM : ({y, z} : Block) ∈ N c)
    (hx8 : 8 ≤ deg (Grem L N) x) (hx9 : deg (Grem L N) x ≤ 9) (hxU : x ∈ Uset (L3 L) c3 c) (hx0 : deg (N c) x = 0) :
    deg (Grem L N) x - 1 ≤ deg (Grem L N) z := by
  have hxz : x ≠ z := fun h => by
    subst h
    exact (deg_matching_eq_zero_iff (hV.2.1 c) x).mp hx0 {y, x} heM (mem_insert_of_mem (mem_singleton_self x))
  by_contra hlt
  have hz_le : deg (Grem L N) z + 2 ≤ deg (Grem L N) x := by omega
  have hc1_ok : z = c1 → deg (Grem L N) c1 ≤ 7 := fun h => by
    subst h; omega
  obtain ⟨hV', hdeg'⟩ := swap_edge_valid hV hxy hyz hxz heG heM hxU hx0 (fun h => (hzc0 h).elim) hc1_ok
  have hle := hmin _ hV'
  let N' := Function.update N c (insert ({x, y} : Block) ((N c).erase ({y, z} : Block)))
  have hsplit : ∀ f : Fin 12 → ℕ,
      ∑ w : Fin 12, f w = f x + f z + ∑ w ∈ (univ.erase x).erase z, f w := by
    intro f
    rw [← add_sum_erase univ f (mem_univ x),
      ← add_sum_erase (univ.erase x) f (mem_erase.mpr ⟨hxz.symm, mem_univ z⟩), add_assoc]
  have hrest : ∑ w ∈ (univ.erase x).erase z, (deg (Grem L N') w - 7) ^ 2 =
      ∑ w ∈ (univ.erase x).erase z, (deg (Grem L N) w - 7) ^ 2 := by
    refine sum_congr rfl fun w hw => ?_
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hwx : w ≠ x := (mem_erase.mp (mem_erase.mp hw).2).1
    rw [hdeg' w, if_neg hwx, if_neg hwz]
  have hdx' : deg (Grem L N') x = deg (Grem L N) x - 1 := by rw [hdeg' x, if_pos rfl]
  have hdz' : deg (Grem L N') z = deg (Grem L N) z + 1 := by rw [hdeg' z, if_neg hxz.symm, if_pos rfl]
  have hphiN := hsplit (fun w => (deg (Grem L N) w - 7) ^ 2)
  have hphiN' := hsplit (fun w => (deg (Grem L N') w - 7) ^ 2)
  have hdrop : (deg (Grem L N) x - 1 - 7) ^ 2 + (deg (Grem L N) z + 1 - 7) ^ 2 <
      (deg (Grem L N) x - 7) ^ 2 + (deg (Grem L N) z - 7) ^ 2 := by
    set dx := deg (Grem L N) x
    set dz := deg (Grem L N) z
    by_cases hdz6 : dz ≤ 6
    · have h1 : (dz + 1 - 7) ^ 2 = 0 := by
        have h : dz + 1 - 7 = 0 := by omega
        rw [h]; rfl
      have h2 : (dz - 7) ^ 2 = 0 := by
        have h : dz - 7 = 0 := by omega
        rw [h]; rfl
      rw [h1, h2]; exact Nat.pow_lt_pow_left (by omega) (by omega)
    · have ha : dx - 1 - 7 + 1 = dx - 7 := by omega
      have hb : dz + 1 - 7 = (dz - 7) + 1 := by omega
      have hlt' : dz - 7 < dx - 1 - 7 := by omega
      rw [hb, ← ha]; nlinarith
  change phi L N ≤ phi L N' at hle
  unfold phi at hle
  rw [hphiN, hphiN', hrest, hdx', hdz'] at hle
  omega

/-- Part 1: At a global minimum `N` of `phi` over `IsValid`, every vertex has `deg_{G'}(v) ≤ 8`. -/
private lemma deg_Grem_le_eight_of_min {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hw10 : (Wset L).card = 10)
    {c3 : ↑(L3 L) → Fin 4}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    {c0 c1 : Fin 12} (hc0W : c0 ∉ Wset L) (hc1W : c1 ∉ Wset L) (hc01 : c0 ≠ c1)
    {N : Fin 4 → Space} (hV : IsValid L c3 c0 c1 N)
    (hmin : ∀ N', IsValid L c3 c0 c1 N' → phi L N ≤ phi L N') :
    ∀ v : Fin 12, deg (Grem L N) v ≤ 8 := by
  intro x
  by_contra hgt
  have hx9_ge : 9 ≤ deg (Grem L N) x := by omega
  have hx_ne_c0 : x ≠ c0 := fun h => by subst h; have := hV.2.2.2.2.1; omega
  have hx_ne_c1 : x ≠ c1 := fun h => by subst h; have := hV.2.2.2.2.2; omega
  have hxW : x ∈ Wset L := by
    by_contra hxnotW
    have hcomp : (univ \ Wset L).card = 2 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw10]
    have hsub : ({c0, c1} : Block) ⊆ univ \ Wset L := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩
    have heq : ({c0, c1} : Block) = univ \ Wset L := eq_of_subset_of_card_le hsub (by rw [card_pair hc01, hcomp])
    have hxin : x ∈ ({c0, c1} : Block) := heq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hxnotW⟩
    simp [hx_ne_c0, hx_ne_c1] at hxin
  have hd2_le9 : deg (E2 L) x ≤ 9 := by
    have hpos : 1 ≤ deg (L3 L) x := by
      obtain ⟨b, hb3, hxb⟩ := mem_biUnion.mp hxW
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hxb⟩⟩
    have := deg_E2_add_two_L3_le_11 hsize hlin hcov x; omega
  have haddx := deg_Grem_add_sum_N hV x
  have hd2x9 : deg (E2 L) x = 9 := by omega
  have hgx9 : deg (Grem L N) x = 9 := by omega
  have hNx0 : ∀ i : Fin 4, deg (N i) x = 0 := fun i => by
    have hsum0 : ∑ j : Fin 4, deg (N j) x = 0 := by omega
    exact Nat.eq_zero_of_le_zero ((single_le_sum (f := fun j : Fin 4 => deg (N j) x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hsum0)
  obtain ⟨bx, hbx3, hxbx, hbx_card, hdx1, hbx_uniq⟩ := unique_triple_of_deg_E2_eq_9 hsize hlin hcov hxW hd2x9
  -- Cfx = 3 colors where x is uncovered (hence free!)
  set Cfx : Finset (Fin 4) := univ.filter fun i => x ∈ Uset (L3 L) c3 i
  have hCfx3 : Cfx.card = 3 := by rw [card_uncovered_colors_eq hc3 x, hdx1]
  -- Every edge {x, u} ∈ E2 L is in Grem L N (since h(x) = 0)!
  have hE2_to_G : ∀ u : Fin 12, ({x, u} : Block) ∈ E2 L → ({x, u} : Block) ∈ Grem L N := fun u he => by
    refine mem_sdiff.mpr ⟨he, fun hU => ?_⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
    exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp (hNx0 i) {x, u} hi (mem_insert_self x {u})
  -- c0 is matched in ALL 4 colors; c1 is matched in ≥ 3 colors!
  have hc0_all : ∀ i : Fin 4, deg (N i) c0 = 1 := by
    have hd11 := deg_E2_eq_11_of_not_W hsize hlin hcov hc0W
    have hadd0 := deg_Grem_add_sum_N hV c0
    have hle7 := hV.2.2.2.2.1
    have hsum4 : ∑ j : Fin 4, deg (N j) c0 = 4 := by
      have hle4 : ∑ j : Fin 4, deg (N j) c0 ≤ 4 := by
        calc _ ≤ ∑ _j : Fin 4, 1 := sum_le_sum fun j _ => deg_matching_le_one (hV.2.1 j) c0
          _ = 4 := by simp
      omega
    intro i; by_contra hne1
    have h0 : deg (N i) c0 = 0 := by have := deg_matching_le_one (hV.2.1 i) c0; omega
    have hlt4 : ∑ j : Fin 4, deg (N j) c0 ≤ 3 := by
      rw [← add_sum_erase _ _ (mem_univ i), h0, zero_add]
      calc _ ≤ ∑ _j ∈ univ.erase i, 1 := sum_le_sum fun j _ => deg_matching_le_one (hV.2.1 j) c0
        _ = 3 := by rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have hc1_ge2 : 2 ≤ (Cfx.filter fun i => deg (N i) c1 = 1).card := by
    have hd11 := deg_E2_eq_11_of_not_W hsize hlin hcov hc1W
    have hadd1 := deg_Grem_add_sum_N hV c1
    have hle8 := hV.2.2.2.2.2
    have hge3 : 3 ≤ (univ.filter fun i : Fin 4 => deg (N i) c1 = 1).card := by
      have hsum : ∑ i : Fin 4, deg (N i) c1 = (univ.filter fun i : Fin 4 => deg (N i) c1 = 1).card := by
        rw [card_filter]; refine sum_congr rfl fun i _ => ?_
        have := deg_matching_le_one (hV.2.1 i) c1
        by_cases h1 : deg (N i) c1 = 1
        · simp [h1]
        · simp [h1]; omega
      omega
    have hu := card_inter_add_card_union Cfx (univ.filter fun i : Fin 4 => deg (N i) c1 = 1)
    have hle4 : (Cfx ∪ univ.filter fun i : Fin 4 => deg (N i) c1 = 1).card ≤ 4 :=
      (card_le_univ _).trans_eq (Fintype.card_fin 4)
    have heq : Cfx ∩ (univ.filter fun i : Fin 4 => deg (N i) c1 = 1) = Cfx.filter fun i => deg (N i) c1 = 1 := by
      ext i; simp [mem_inter, mem_filter]
    rw [heq] at hu; omega
  -- For any cone y ∈ {c0, c1} and i ∈ Cfx with {y, z} ∈ N i and z ∈ W: z has d2=9, h=1, deg_{G'}=8, deg_{L3}=1!
  have hpartner_props : ∀ (y : Fin 12), (y = c0 ∨ y = c1) → ∀ i ∈ Cfx, ∀ z : Fin 12,
      y ≠ z → ({y, z} : Block) ∈ N i → z ∈ Wset L →
      deg (Grem L N) z = 8 ∧ deg (L3 L) z = 1 ∧ ∑ j : Fin 4, deg (N j) z = 1 := by
    intro y hy i hi z hyz heM hzW
    have hxy : x ≠ y := by rcases hy with rfl | rfl; exact hx_ne_c0; exact hx_ne_c1
    have hzc0 : z ≠ c0 := fun h => hc0W (h ▸ hzW)
    have heG : ({x, y} : Block) ∈ Grem L N := hE2_to_G y (by rw [pair_comm]; exact pair_mem_E2_of_not_W hsize hcov hxy.symm (by rcases hy with rfl | rfl <;> assumption))
    have hz8 : 8 ≤ deg (Grem L N) z := by
      have := swap_partner_deg_ge_of_min hV hmin hxy hyz hzc0 heG heM (by omega) (by omega) (mem_filter.mp hi).2 (hNx0 i)
      omega
    have hd2z_le9 : deg (E2 L) z ≤ 9 := by
      have hpos : 1 ≤ deg (L3 L) z := by
        obtain ⟨b, hb3, hzb⟩ := mem_biUnion.mp hzW
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hzb⟩⟩
      have := deg_E2_add_two_L3_le_11 hsize hlin hcov z; omega
    have haddz := deg_Grem_add_sum_N hV z
    have hhz1 : 1 ≤ ∑ j : Fin 4, deg (N j) z := by
      calc 1 = deg (N i) z := ((deg_matching_eq_one_iff (hV.2.1 i) z).mpr ⟨{y, z}, heM, mem_insert_of_mem (mem_singleton_self z)⟩).symm
        _ ≤ ∑ j : Fin 4, deg (N j) z := single_le_sum (f := fun j : Fin 4 => deg (N j) z) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hdz1 : deg (L3 L) z = 1 := by
      have hpos : 1 ≤ deg (L3 L) z := by
        obtain ⟨b, hb3, hzb⟩ := mem_biUnion.mp hzW
        exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hzb⟩⟩
      have := deg_E2_add_two_L3_le_11 hsize hlin hcov z; omega
    exact ⟨by omega, hdz1, by omega⟩
  -- Collect all W-partners of c0 and c1 in Cfx!
  let PW : Block := (Wset L).filter fun z => ∃ i ∈ Cfx, ({c0, z} : Block) ∈ N i ∨ ({c1, z} : Block) ∈ N i
  have hPW_ge3 : 3 ≤ PW.card := by
    -- Biject pairs (cone, i) ∈ ({0, 1} × Cfx) whose edge is NOT {c0, c1} into PW!
    let P0 := Cfx.filter fun i => ({c0, c1} : Block) ∉ N i
    let P1 := (Cfx.filter fun i => deg (N i) c1 = 1).filter fun i => ({c0, c1} : Block) ∉ N i
    have h01_le1 : (Cfx.filter fun i => ({c0, c1} : Block) ∈ N i).card ≤ 1 := by
      refine card_le_one.mpr fun i1 h1 i2 h2 => ?_
      by_contra hne
      exact disjoint_left.mp (hV.2.2.1 i1 i2 hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hP0_ge : P0.card + (Cfx.filter fun i => ({c0, c1} : Block) ∈ N i).card = 3 := by
      rw [← hCfx3, add_comm]; exact card_filter_add_card_filter_not (s := Cfx) (p := fun i => ({c0, c1} : Block) ∈ N i)
    have hP1_ge : P1.card + ((Cfx.filter fun i => deg (N i) c1 = 1).filter fun i => ({c0, c1} : Block) ∈ N i).card =
        (Cfx.filter fun i => deg (N i) c1 = 1).card := by
      rw [add_comm]; exact card_filter_add_card_filter_not _
    have hsub01 : (Cfx.filter fun i => deg (N i) c1 = 1).filter (fun i => ({c0, c1} : Block) ∈ N i) ⊆
        Cfx.filter fun i => ({c0, c1} : Block) ∈ N i := filter_subset_filter _ (filter_subset _ _)
    have hsum_ge3 : 3 ≤ P0.card + P1.card := by
      have := card_le_card hsub01; omega
    -- Extract the partner of c0 in i ∈ P0, and of c1 in i ∈ P1!
    have hget0 : ∀ i ∈ P0, ∃ z ∈ PW, z ≠ c0 ∧ ({c0, z} : Block) ∈ N i := fun i hi => by
      have hiC : i ∈ Cfx := (mem_filter.mp hi).1
      have hnot01 : ({c0, c1} : Block) ∉ N i := (mem_filter.mp hi).2
      obtain ⟨e, heM, hc0e⟩ := (deg_matching_eq_one_iff (hV.2.1 i) c0).mp (hc0_all i)
      obtain ⟨z, hzc0, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 i heM)).2 hc0e
      have hzc1 : z ≠ c1 := fun h => hnot01 (h ▸ heM)
      have hzW : z ∈ Wset L := by
        by_contra hnotW
        have hcomp : (univ \ Wset L).card = 2 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw10]
        have heq : ({c0, c1} : Block) = univ \ Wset L := eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩)
          (by rw [card_pair hc01, hcomp])
        have hzin : z ∈ ({c0, c1} : Block) := heq.symm ▸ mem_sdiff.mpr ⟨mem_univ z, hnotW⟩
        simp [hzc0, hzc1] at hzin
      exact ⟨z, mem_filter.mpr ⟨hzW, i, hiC, Or.inl heM⟩, hzc0, heM⟩
    have hget1 : ∀ i ∈ P1, ∃ z ∈ PW, z ≠ c1 ∧ ({c1, z} : Block) ∈ N i := fun i hi => by
      have hi1 := mem_filter.mp (mem_filter.mp hi).1
      have hnot01 : ({c0, c1} : Block) ∉ N i := (mem_filter.mp hi).2
      obtain ⟨e, heM, hc1e⟩ := (deg_matching_eq_one_iff (hV.2.1 i) c1).mp hi1.2
      obtain ⟨z, hzc1, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 i heM)).2 hc1e
      have hzc0 : z ≠ c0 := fun h => hnot01 (by rw [pair_comm]; exact h ▸ heM)
      have hzW : z ∈ Wset L := by
        by_contra hnotW
        have hcomp : (univ \ Wset L).card = 2 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw10]
        have heq : ({c0, c1} : Block) = univ \ Wset L := eq_of_subset_of_card_le (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩)
          (by rw [card_pair hc01, hcomp])
        have hzin : z ∈ ({c0, c1} : Block) := heq.symm ▸ mem_sdiff.mpr ⟨mem_univ z, hnotW⟩
        simp [hzc0, hzc1] at hzin
      exact ⟨z, mem_filter.mpr ⟨hzW, i, hi1.1, Or.inr heM⟩, hzc1, heM⟩
    choose f0 hf0P hf0ne hf0M using hget0
    choose f1 hf1P hf1ne hf1M using hget1
    let S0 : Block := P0.attach.image fun i => f0 i.1 i.2
    let S1 : Block := P1.attach.image fun i => f1 i.1 i.2
    have hS0_card : S0.card = P0.card := by
      rw [card_image_of_injective _ (fun i1 i2 heq => by
        have hsame : f0 i1.1 i1.2 = f0 i2.1 i2.2 := heq
        by_contra hne
        have hi12 : i1.1 ≠ i2.1 := fun h => hne (Subtype.ext h)
        exact disjoint_left.mp (hV.2.2.1 i1.1 i2.1 hi12) (hf0M i1.1 i1.2) (hsame ▸ hf0M i2.1 i2.2)), card_attach]
    have hS1_card : S1.card = P1.card := by
      rw [card_image_of_injective _ (fun i1 i2 heq => by
        have hsame : f1 i1.1 i1.2 = f1 i2.1 i2.2 := heq
        by_contra hne
        have hi12 : i1.1 ≠ i2.1 := fun h => hne (Subtype.ext h)
        exact disjoint_left.mp (hV.2.2.1 i1.1 i2.1 hi12) (hf1M i1.1 i1.2) (hsame ▸ hf1M i2.1 i2.2)), card_attach]
    have hdisj01 : Disjoint S0 S1 := by
      rw [disjoint_left]; intro z h0 h1
      obtain ⟨i0, _, rfl⟩ := mem_image.mp h0
      obtain ⟨i1, _, heq⟩ := mem_image.mp h1
      have hprops := hpartner_props c0 (Or.inl rfl) i0.1 (mem_filter.mp i0.2).1 _ (hf0ne i0.1 i0.2).symm (hf0M i0.1 i0.2) (mem_filter.mp (hf0P i0.1 i0.2)).1
      set z := f0 i0.1 i0.2
      have he1M : ({c1, z} : Block) ∈ N i1.1 := heq ▸ hf1M i1.1 i1.2
      by_cases hi_eq : i0.1 = i1.1
      · have he1' : ({c1, z} : Block) ∈ N i0.1 := hi_eq ▸ he1M
        have hne_e : ({c0, z} : Block) ≠ {c1, z} := fun h => by
          have hm : c0 ∈ ({c1, z} : Block) := h ▸ mem_insert_self c0 {z}
          simp [hc01] at hm
          exact (hf0ne i0.1 i0.2) hm.symm
        exact disjoint_left.mp (hV.2.1 i0.1 _ (hf0M i0.1 i0.2) _ he1' hne_e)
          (mem_insert_of_mem (mem_singleton_self z)) (mem_insert_of_mem (mem_singleton_self z))
      · have h1a : deg (N i0.1) z = 1 := (deg_matching_eq_one_iff (hV.2.1 i0.1) z).mpr ⟨{c0, z}, hf0M i0.1 i0.2, mem_insert_of_mem (mem_singleton_self z)⟩
        have h1b : deg (N i1.1) z = 1 := (deg_matching_eq_one_iff (hV.2.1 i1.1) z).mpr ⟨{c1, z}, he1M, mem_insert_of_mem (mem_singleton_self z)⟩
        have hge2 : 2 ≤ ∑ j : Fin 4, deg (N j) z := by
          calc 2 = deg (N i0.1) z + deg (N i1.1) z := by omega
            _ = ∑ j ∈ ({i0.1, i1.1} : Finset (Fin 4)), deg (N j) z := (sum_pair (f := fun j : Fin 4 => deg (N j) z) hi_eq).symm
            _ ≤ ∑ j : Fin 4, deg (N j) z := sum_le_sum_of_subset (subset_univ _)
        omega
    have hun_sub : S0 ∪ S1 ⊆ PW := union_subset
      (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hf0P i.1 i.2)
      (fun z hz => by obtain ⟨i, _, rfl⟩ := mem_image.mp hz; exact hf1P i.1 i.2)
    have hle := card_le_card hun_sub
    rw [card_union_of_disjoint hdisj01, hS0_card, hS1_card] at hle; omega
  -- Since x ∉ PW (as h(x) = 0) and (bx.erase x).card = 2 < 3 ≤ PW.card, pick z ∈ PW \ bx!
  have hx_not_PW : x ∉ PW := fun h => by
    obtain ⟨_, i, _, hm | hm⟩ := mem_filter.mp h
    · exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp (hNx0 i) _ hm (mem_insert_of_mem (mem_singleton_self x))
    · exact (deg_matching_eq_zero_iff (hV.2.1 i) x).mp (hNx0 i) _ hm (mem_insert_of_mem (mem_singleton_self x))
  have hdiff_pos : 0 < (PW \ bx).card := by
    have hsub : PW ∩ bx ⊆ bx.erase x := fun z hz =>
      mem_erase.mpr ⟨fun h => hx_not_PW (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩
    have hle2 : (PW ∩ bx).card ≤ 2 := (card_le_card hsub).trans (by rw [card_erase_of_mem hxbx, hbx_card])
    have hs := card_sdiff_add_card_inter PW bx
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hdiff_pos
  have hzPW : z ∈ PW := (mem_sdiff.mp hz).1
  have hz_not_bx : z ∉ bx := (mem_sdiff.mp hz).2
  have hxz : x ≠ z := fun h => hz_not_bx (h ▸ hxbx)
  obtain ⟨hzW, i₀, hi₀C, hM01⟩ := mem_filter.mp hzPW
  have hprops : deg (Grem L N) z = 8 ∧ deg (L3 L) z = 1 ∧ ∑ j : Fin 4, deg (N j) z = 1 := by
    rcases hM01 with hM0 | hM1
    · exact hpartner_props c0 (Or.inl rfl) i₀ hi₀C z (fun h => hc0W (h ▸ hzW)) hM0 hzW
    · exact hpartner_props c1 (Or.inr rfl) i₀ hi₀C z (fun h => hc1W (h ▸ hzW)) hM1 hzW
  -- z has deg_{L3} z = 1 and h(z) = 1, so z is FREE in 4 - 1 - 1 = 2 colors!
  let Cfz : Finset (Fin 4) := univ.filter fun i => z ∈ Uset (L3 L) c3 i ∧ deg (N i) z = 0
  have hCfz2 : Cfz.card = 2 := by
    have hU3 : (univ.filter fun i : Fin 4 => z ∈ Uset (L3 L) c3 i).card = 3 := by
      rw [card_uncovered_colors_eq hc3 z, hprops.2.1]
    have hM1c : (univ.filter fun i : Fin 4 => deg (N i) z = 1).card = 1 := by
      have hsum : ∑ i : Fin 4, deg (N i) z = (univ.filter fun i : Fin 4 => deg (N i) z = 1).card := by
        rw [card_filter]; refine sum_congr rfl fun i _ => ?_
        have := deg_matching_le_one (hV.2.1 i) z
        by_cases h1 : deg (N i) z = 1
        · simp [h1]
        · simp [h1]; omega
      omega
    have hsubM : (univ.filter fun i : Fin 4 => deg (N i) z = 1) ⊆
        (univ.filter fun i : Fin 4 => z ∈ Uset (L3 L) c3 i) := fun i hi => by
      obtain ⟨e, heM, hze⟩ := (deg_matching_eq_one_iff (hV.2.1 i) z).mp (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ i, hV.2.2.2.1 i e heM hze⟩
    have hCeq : Cfz = (univ.filter fun i : Fin 4 => z ∈ Uset (L3 L) c3 i) \
        (univ.filter fun i : Fin 4 => deg (N i) z = 1) := by
      ext i; simp only [Cfz, mem_filter, mem_sdiff, mem_univ, true_and]
      have := deg_matching_le_one (hV.2.1 i) z
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hCeq, card_sdiff_of_subset hsubM, hU3, hM1c]
  -- |Cfx| + |Cfz| = 3 + 2 = 5 > 4 ⇒ common free color c!
  have hinter_pos : 0 < (Cfx ∩ Cfz).card := by
    have hu := card_inter_add_card_union Cfx Cfz
    have hle4 : (Cfx ∪ Cfz).card ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin 4)
    omega
  obtain ⟨c, hc⟩ := card_pos.mp hinter_pos
  have hxzG : ({x, z} : Block) ∈ Grem L N :=
    hE2_to_G z (pair_mem_E2_of_not_in_unique_block hsize hcov hxz hbx_uniq hz_not_bx)
  exact no_addable_edge_of_min hV hmin hxz hxzG (by omega)
    (mem_filter.mp (mem_inter.mp hc).1).2 (mem_filter.mp (mem_inter.mp hc).2).2.1 (hNx0 c)
    (mem_filter.mp (mem_inter.mp hc).2).2.2

/-- Elementary linear-space block bounds on a small vertex set `S`. -/
private lemma blocks_in_set_le_1_of_card_le_4 {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {S : Block} (hS4 : S.card ≤ 4) :
    ((L3 L).filter fun b => b ⊆ S).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  by_contra hne
  have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
  have ha3 : 3 ≤ a.card := (mem_filter.mp ha'.1).2
  have hb3 : 3 ≤ b.card := (mem_filter.mp hb'.1).2
  have h1 := hlin a (mem_filter.mp ha'.1).1 b (mem_filter.mp hb'.1).1 hne
  have hu := card_inter_add_card_union a b
  have hle : (a ∪ b).card ≤ 4 := (card_le_card (union_subset ha'.2 hb'.2)).trans hS4
  omega

private lemma blocks_in_set_le_2_of_card_le_5 {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {S : Block} (hS5 : S.card ≤ 5) :
    ((L3 L).filter fun b => b ⊆ S).card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ ((L3 L).filter fun b => b ⊆ S).card := by omega
  obtain ⟨b1, hb1⟩ := card_pos.mp (by omega : 0 < ((L3 L).filter fun b => b ⊆ S).card)
  obtain ⟨b2, hb2e⟩ := card_pos.mp (by rw [card_erase_of_mem hb1]; omega : 0 < (((L3 L).filter fun b => b ⊆ S).erase b1).card)
  have h12 : b1 ≠ b2 := (mem_erase.mp hb2e).1.symm
  have hb2 : b2 ∈ (L3 L).filter fun b => b ⊆ S := (mem_erase.mp hb2e).2
  obtain ⟨b3, hb3e⟩ := card_pos.mp (by rw [card_erase_of_mem hb2e, card_erase_of_mem hb1]; omega :
    0 < ((((L3 L).filter fun b => b ⊆ S).erase b1).erase b2).card)
  have h23 : b2 ≠ b3 := (mem_erase.mp hb3e).1.symm
  have h13 : b1 ≠ b3 := (mem_erase.mp (mem_erase.mp hb3e).2).1.symm
  have hb3 : b3 ∈ (L3 L).filter fun b => b ⊆ S := (mem_erase.mp (mem_erase.mp hb3e).2).2
  have ha1 := mem_filter.mp hb1; have ha2 := mem_filter.mp hb2; have ha3 := mem_filter.mp hb3
  have hc1 : 3 ≤ b1.card := (mem_filter.mp ha1.1).2
  have hc2 : 3 ≤ b2.card := (mem_filter.mp ha2.1).2
  have hc3 : 3 ≤ b3.card := (mem_filter.mp ha3.1).2
  have hi12 := hlin b1 (mem_filter.mp ha1.1).1 b2 (mem_filter.mp ha2.1).1 h12
  have hi13 := hlin b1 (mem_filter.mp ha1.1).1 b3 (mem_filter.mp ha3.1).1 h13
  have hi23 := hlin b2 (mem_filter.mp ha2.1).1 b3 (mem_filter.mp ha3.1).1 h23
  -- b1 ∪ b2 has card ≥ 5, so b1 ∪ b2 = S, hence b3 ⊆ b1 ∪ b2 ⇒ |b3| = |(b3 ∩ b1) ∪ (b3 ∩ b2)| ≤ 2 < 3!
  have hu12 := card_inter_add_card_union b1 b2
  have hle12 : (b1 ∪ b2).card ≤ 5 := (card_le_card (union_subset ha1.2 ha2.2)).trans hS5
  have heq12 : b1 ∪ b2 = S := eq_of_subset_of_card_le (union_subset ha1.2 ha2.2) (by omega)
  have hb3_sub : b3 ⊆ (b3 ∩ b1) ∪ (b3 ∩ b2) := fun w hw => by
    have hwu : w ∈ b1 ∪ b2 := heq12.symm ▸ ha3.2 hw
    rcases mem_union.mp hwu with h1 | h2
    · exact mem_union_left _ (mem_inter.mpr ⟨hw, h1⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hw, h2⟩)
  have hle2 : b3.card ≤ 2 := (card_le_card hb3_sub).trans ((card_union_le _ _).trans (by
    rw [inter_comm b3 b1, inter_comm b3 b2]; omega))
  omega

private lemma deg_in_set_le_2_of_card_le_6 {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {S : Block} (hS6 : S.card ≤ 6) (v : Fin 12) (hv : v ∈ S) :
    ((L3 L).filter fun b => b ⊆ S ∧ v ∈ b).card ≤ 2 := by
  let F := (L3 L).filter fun b => b ⊆ S ∧ v ∈ b
  have hdisj : (F : Set Block).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro w hwa hwb
    have hwv : w ≠ v := (mem_erase.mp hwa).1
    have h2 : ({v, w} : Block) ⊆ a ∩ b := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_filter.mp ha).2.2, (mem_filter.mp hb).2.2⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hwa).2, (mem_erase.mp hwb).2⟩
    have hle := hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab
    have := card_le_card h2; rw [card_pair hwv.symm] at this; omega
  have hsub : F.biUnion (fun b => b.erase v) ⊆ S.erase v := by
    intro w hw; obtain ⟨b, hb, hwb⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hwb).1, (mem_filter.mp hb).2.1 (mem_erase.mp hwb).2⟩
  have hle5 : (F.biUnion (fun b => b.erase v)).card ≤ 5 :=
    (card_le_card hsub).trans (by rw [card_erase_of_mem hv]; omega)
  rw [card_biUnion hdisj] at hle5
  have hge : 2 * F.card ≤ ∑ b ∈ F, (b.erase v).card := by
    calc 2 * F.card = ∑ _b ∈ F, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ F, (b.erase v).card := sum_le_sum fun b hb => by
          have hb3 := (mem_filter.mp (mem_filter.mp hb).1).2
          rw [card_erase_of_mem (mem_filter.mp hb).2.2]; omega
  change F.card ≤ 2; omega

/-- Pair-counting upper bound for `L3` blocks restricted to any subset `Q : Block`. -/
private lemma sum_pairs_L3_on_Q_le {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) (Q : Block) :
    ∑ b ∈ L3 L, (b ∩ Q).card * ((b ∩ Q).card - 1) ≤ Q.card * (Q.card - 1) := by
  let P := (Q ×ˢ Q).filter fun p => p.1 ≠ p.2
  have hP_card : P.card = Q.card * (Q.card - 1) := by
    have hsplit : P ∪ Q.image (fun x => (x, x)) = Q ×ˢ Q := by
      ext ⟨x, y⟩; simp only [P, mem_union, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨h, _⟩ | ⟨z, hz, rfl, rfl⟩); exact h; exact ⟨hz, hz⟩
      · rintro ⟨hx, hy⟩; by_cases hxy : x = y
        · exact Or.inr ⟨x, hx, rfl, hxy⟩
        · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
    have hdisj : Disjoint P (Q.image fun x => (x, x)) := by
      rw [disjoint_left]; intro ⟨x, y⟩ h1 h2
      obtain ⟨z, _, rfl, rfl⟩ := mem_image.mp h2
      exact (mem_filter.mp h1).2 rfl
    have hdiag : (Q.image fun x => (x, x)).card = Q.card :=
      card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    have htot := card_union_of_disjoint hdisj
    rw [hsplit, card_product, hdiag] at htot
    cases hQ : Q.card with
    | zero => rw [hQ] at htot; omega
    | succ m => rw [hQ] at htot; simp only [Nat.add_sub_cancel]; nlinarith
  let f : Block → Finset (Fin 12 × Fin 12) := fun b => ((b ∩ Q) ×ˢ (b ∩ Q)).filter fun p => p.1 ≠ p.2
  have hf_card : ∀ b : Block, (f b).card = (b ∩ Q).card * ((b ∩ Q).card - 1) := fun b => by
    let R := b ∩ Q
    have hsplit : f b ∪ R.image (fun x => (x, x)) = R ×ˢ R := by
      ext ⟨x, y⟩; simp only [f, R, mem_union, mem_filter, mem_product, mem_image, Prod.mk.injEq]
      constructor
      · rintro (⟨h, _⟩ | ⟨z, hz, rfl, rfl⟩); exact h; exact ⟨hz, hz⟩
      · rintro ⟨hx, hy⟩; by_cases hxy : x = y
        · exact Or.inr ⟨x, hx, rfl, hxy⟩
        · exact Or.inl ⟨⟨hx, hy⟩, hxy⟩
    have hdisj : Disjoint (f b) (R.image fun x => (x, x)) := by
      rw [disjoint_left]; intro ⟨x, y⟩ h1 h2
      obtain ⟨z, _, rfl, rfl⟩ := mem_image.mp h2
      exact (mem_filter.mp h1).2 rfl
    have hdiag : (R.image fun x => (x, x)).card = R.card :=
      card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
    have htot := card_union_of_disjoint hdisj
    rw [hsplit, card_product, hdiag] at htot
    cases hR : R.card with
    | zero => rw [hR] at htot; omega
    | succ m => rw [hR] at htot; simp only [Nat.add_sub_cancel]; nlinarith
  have hdisj_f : (L3 L : Set Block).PairwiseDisjoint f := by
    intro a ha b hb hab; rw [Function.onFun, disjoint_left]; intro ⟨x, y⟩ h1 h2
    have h1' := mem_filter.mp h1; have h2' := mem_filter.mp h2
    have hxy : x ≠ y := h1'.2
    have h2sub : ({x, y} : Block) ⊆ a ∩ b := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp h1'.1).1).1, (mem_inter.mp (mem_product.mp h2'.1).1).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_product.mp h1'.1).2).1, (mem_inter.mp (mem_product.mp h2'.1).2).1⟩
    have hle := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    have := card_le_card h2sub; rw [card_pair hxy] at this; omega
  have hsub : (L3 L).biUnion f ⊆ P := by
    intro ⟨x, y⟩ h; obtain ⟨b, _, hb⟩ := mem_biUnion.mp h
    have hb' := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp (mem_product.mp hb'.1).1).2,
      (mem_inter.mp (mem_product.mp hb'.1).2).2⟩, hb'.2⟩
  calc ∑ b ∈ L3 L, (b ∩ Q).card * ((b ∩ Q).card - 1)
      = ∑ b ∈ L3 L, (f b).card := sum_congr rfl fun b _ => (hf_card b).symm
    _ = ((L3 L).biUnion f).card := (card_biUnion hdisj_f).symm
    _ ≤ P.card := card_le_card hsub
    _ = Q.card * (Q.card - 1) := hP_card

/-- Per-color pair lower bound on `Q`:
- if color `c` has at most 1 block hitting `Q`, then ordered pairs ≥ `k*(k-1)` where `k = |Q ∩ Cset c|`;
- if color `c` has at most 2 blocks, then ordered pairs ≥ `2*k - 4` (and ≥ `4` when `k = 4`, ≥ `8` when `k = 5`). -/
private lemma color_pairs_on_Q_lb {L : Space} {c3 : ↑(L3 L) → Fin 4}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin 4, ((L3 L).attach.filter fun A => c3 A = c).card ≤ 2)
    (c : Fin 4) (Q : Block) :
    let Fc := (L3 L).attach.filter fun A => c3 A = c
    let k := (Q ∩ Cset (L3 L) c3 c).card
    let ps := ∑ A ∈ Fc, (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1)
    ((Fc.filter fun A => (A.1 ∩ Q).Nonempty).card ≤ 1 → k * (k - 1) ≤ ps) ∧
    (k = 3 → 2 ≤ ps) ∧ (k = 4 → 4 ≤ ps) ∧ (k = 5 → 8 ≤ ps) := by
  intro Fc k ps
  have hFc2 := hFc_le2 c
  -- Split on Fc.card ∈ {0, 1, 2}!
  have hsum_eq : ∑ A ∈ Fc, (A.1 ∩ Q).card = k := by
    have hdisj : (Fc : Set ↑(L3 L)).PairwiseDisjoint (fun A => A.1 ∩ Q) := by
      intro A hA B hB hAB; rw [Function.onFun, disjoint_left]; intro w hwA hwB
      exact hc3 A B hAB ⟨w, mem_inter.mpr ⟨(mem_inter.mp hwA).1, (mem_inter.mp hwB).1⟩⟩
        ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
    have hun : Fc.biUnion (fun A => A.1 ∩ Q) = Q ∩ Cset (L3 L) c3 c := by
      ext w; simp only [Cset, Fc, mem_biUnion, mem_inter, mem_filter]
      constructor
      · rintro ⟨A, hA, hwA, hwQ⟩; exact ⟨hwQ, A, hA, hwA⟩
      · rintro ⟨hwQ, A, hA, hwA⟩; exact ⟨A, hA, hwA, hwQ⟩
    rw [← card_biUnion hdisj, hun]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h1
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · obtain ⟨A, hA⟩ := card_pos.mp (by
        by_contra h0; push Not at h0
        have heq0 : k = 0 := by
          rw [← hsum_eq]; refine sum_eq_zero fun B hB => ?_
          by_contra hpos
          have hne : (B.1 ∩ Q).Nonempty := card_pos.mp (by omega)
          have hmem : B ∈ Fc.filter (fun A => (A.1 ∩ Q).Nonempty) := mem_filter.mpr ⟨hB, hne⟩
          have := card_pos.mpr ⟨B, hmem⟩; omega
        omega : 0 < (Fc.filter fun A => (A.1 ∩ Q).Nonempty).card)
      have huniq : ∀ B ∈ Fc, B ≠ A → (B.1 ∩ Q).card = 0 := fun B hB hBA => by
        by_contra hpos
        have hne : (B.1 ∩ Q).Nonempty := card_pos.mp (by omega)
        have hmem : B ∈ Fc.filter (fun A => (A.1 ∩ Q).Nonempty) := mem_filter.mpr ⟨hB, hne⟩
        exact hBA (card_le_one.mp h1 B hmem A hA)
      have hA_in : A ∈ Fc := (mem_filter.mp hA).1
      have hkA : (A.1 ∩ Q).card = k := by
        rw [← hsum_eq, ← add_sum_erase _ _ hA_in]
        have h0 : ∑ B ∈ Fc.erase A, (B.1 ∩ Q).card = 0 := sum_eq_zero fun B hB => huniq B (mem_of_mem_erase hB) (mem_erase.mp hB).1
        omega
      calc k * (k - 1) = (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) := by rw [hkA]
        _ ≤ ps := single_le_sum (f := fun B : ↑(L3 L) => (B.1 ∩ Q).card * ((B.1 ∩ Q).card - 1)) (fun _ _ => Nat.zero_le _) hA_in
  · intro hk3
    interval_cases hFc : Fc.card
    · rw [card_eq_zero.mp hFc, sum_empty] at hsum_eq; omega
    · obtain ⟨A, hAeq⟩ := card_eq_one.mp hFc
      rw [hAeq, sum_singleton] at hsum_eq
      change 2 ≤ ∑ B ∈ Fc, _; rw [hAeq, sum_singleton, hsum_eq, hk3]; omega
    · obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp hFc
      rw [hABeq, sum_pair hAB] at hsum_eq
      change 2 ≤ ∑ C ∈ Fc, _; rw [hABeq, sum_pair hAB]
      set a := (A.1 ∩ Q).card; set b := (B.1 ∩ Q).card
      have : a ≤ 3 := by omega
      have : b ≤ 3 := by omega
      interval_cases a <;> interval_cases b <;> omega
  · intro hk4
    interval_cases hFc : Fc.card
    · rw [card_eq_zero.mp hFc, sum_empty] at hsum_eq; omega
    · obtain ⟨A, hAeq⟩ := card_eq_one.mp hFc
      rw [hAeq, sum_singleton] at hsum_eq
      change 4 ≤ ∑ B ∈ Fc, _; rw [hAeq, sum_singleton, hsum_eq, hk4]; omega
    · obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp hFc
      rw [hABeq, sum_pair hAB] at hsum_eq
      change 4 ≤ ∑ C ∈ Fc, _; rw [hABeq, sum_pair hAB]
      set a := (A.1 ∩ Q).card; set b := (B.1 ∩ Q).card
      have : a ≤ 4 := by omega
      have : b ≤ 4 := by omega
      interval_cases a <;> interval_cases b <;> omega
  · intro hk5
    interval_cases hFc : Fc.card
    · rw [card_eq_zero.mp hFc, sum_empty] at hsum_eq; omega
    · obtain ⟨A, hAeq⟩ := card_eq_one.mp hFc
      rw [hAeq, sum_singleton] at hsum_eq
      change 8 ≤ ∑ B ∈ Fc, _; rw [hAeq, sum_singleton, hsum_eq, hk5]; omega
    · obtain ⟨A, B, hAB, hABeq⟩ := card_eq_two.mp hFc
      rw [hABeq, sum_pair hAB] at hsum_eq
      change 8 ≤ ∑ C ∈ Fc, _; rw [hABeq, sum_pair hAB]
      set a := (A.1 ∩ Q).card; set b := (B.1 ∩ Q).card
      have : a ≤ 5 := by omega
      have : b ≤ 5 := by omega
      interval_cases a <;> interval_cases b <;> omega

/-- Standalone arithmetic closure for the `Q`-counting contradiction in `forest_tight_of_min`. -/
private lemma q_counting_contradiction {L : Space}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    {c3 : ↑(L3 L) → Fin 4}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin 4, ((L3 L).attach.filter fun A => c3 A = c).card ≤ 2)
    (Q S_avail : Block) (cA0 cA1 cB0 cB1 : Fin 4)
    (h4cols : ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) = univ)
    (hc_ne : cA0 ≠ cA1 ∧ cA0 ≠ cB0 ∧ cA0 ≠ cB1 ∧ cA1 ≠ cB0 ∧ cA1 ≠ cB1 ∧ cB0 ≠ cB1)
    (hQ_sub_S : Q ⊆ S_avail)
    (hQ_card : 3 ≤ Q.card ∧ Q.card ≤ 5)
    -- Every block hitting Q in cA0, cA1, cB1 lies in S_avail (and in cB0 if isSubA)
    (isSubA : Bool)
    (hQ_subB : isSubA = false → 4 ≤ Q.card)
    (hb_in_S : ∀ c : Fin 4, (c ≠ cB0 ∨ isSubA = true) →
      ∀ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Q).Nonempty → A.1 ⊆ S_avail)
    -- In cA0 (and cB0 if isSubA), at most 1 block hits Q!
    (h1blk_A0 : (((L3 L).attach.filter fun A => c3 A = cA0).filter fun A => (A.1 ∩ Q).Nonempty).card ≤ 1)
    (h1blk_B0 : isSubA = true → (((L3 L).attach.filter fun A => c3 A = cB0).filter fun A => (A.1 ∩ Q).Nonempty).card ≤ 1)
    (hkB0_le4 : isSubA = false → (Q ∩ Cset (L3 L) c3 cB0).card ≤ 4)
    -- Bounds on S_avail size and covered counts k_c = |Q ∩ Cset c|
    (hS_card : 5 ≤ S_avail.card ∧ S_avail.card ≤ 7)
    (hsum_k :
      let kA0 := (Q ∩ Cset (L3 L) c3 cA0).card
      let kA1 := (Q ∩ Cset (L3 L) c3 cA1).card
      let kB0 := (Q ∩ Cset (L3 L) c3 cB0).card
      let kB1 := (Q ∩ Cset (L3 L) c3 cB1).card
      let p0 := 7 - S_avail.card
      (isSubA = true →
        (Q.card = 3 → 9 ≤ kA0 + kA1 + kB0 + kB1 + 2 * p0 ∧ (p0 = 0 → 5 ≤ kA0 + kB0)) ∧
        (Q.card = 4 → 12 ≤ kA0 + kA1 + kB0 + kB1 + 2 * p0 ∧ (p0 = 0 → 4 ≤ kA0 ∧ 4 ≤ kA1 ∨ 7 ≤ kA0 + kB0)) ∧
        (Q.card = 5 → 16 ≤ kA0 + kA1 + kB0 + kB1 + 2 * p0 ∧ (p0 = 0 → 5 ≤ kA0 ∧ 5 ≤ kA1))) ∧
      (isSubA = false →
        (Q.card = 4 → 15 ≤ kA0 + kA1 + kB0 + kB1 + 2 * p0 ∧ (p0 = 0 → 3 ≤ kA0 ∧ 4 ≤ kA1)) ∧
        (Q.card = 5 → 18 ≤ kA0 + kA1 + kB0 + kB1 + 2 * p0 ∧ (p0 = 0 → 5 ≤ kA0 ∧ 5 ≤ kA1)))) :
    False := by
  set kA0 := (Q ∩ Cset (L3 L) c3 cA0).card
  set kA1 := (Q ∩ Cset (L3 L) c3 cA1).card
  set kB0 := (Q ∩ Cset (L3 L) c3 cB0).card
  set kB1 := (Q ∩ Cset (L3 L) c3 cB1).card
  set p0 := 7 - S_avail.card
  have hk_le : kA0 ≤ Q.card ∧ kA1 ≤ Q.card ∧ kB0 ≤ Q.card ∧ kB1 ≤ Q.card :=
    ⟨card_le_card inter_subset_left, card_le_card inter_subset_left,
     card_le_card inter_subset_left, card_le_card inter_subset_left⟩
  -- Total pair bound across the 4 colors on Q:
  let ps : Fin 4 → ℕ := fun c => ∑ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1)
  have hps_sum_le : ps cA0 + ps cA1 + ps cB0 + ps cB1 ≤ Q.card * (Q.card - 1) := by
    have htot := sum_pairs_L3_on_Q_le hlin Q
    have hpart : ∑ c : Fin 4, ps c = ∑ b ∈ L3 L, (b ∩ Q).card * ((b ∩ Q).card - 1) := by
      have h1 : ∑ c : Fin 4, ps c = ∑ A ∈ (L3 L).attach, (A.1 ∩ Q).card * ((A.1 ∩ Q).card - 1) := by
        rw [← sum_fiberwise_of_maps_to (g := c3) (fun _ _ => mem_univ _)]
      rw [h1, sum_attach (L3 L) (fun b => (b ∩ Q).card * ((b ∩ Q).card - 1))]
    have h4sum : ∑ c : Fin 4, ps c = ps cA0 + ps cA1 + ps cB0 + ps cB1 := by
      rw [← h4cols, sum_insert (by simp [hc_ne.1, hc_ne.2.1, hc_ne.2.2.1]),
        sum_insert (by simp [hc_ne.2.2.2.1, hc_ne.2.2.2.2.1]), sum_pair hc_ne.2.2.2.2.2]; omega
    omega
  -- Per-color bounds from color_pairs_on_Q_lb:
  have hlbA0 := color_pairs_on_Q_lb hc3 hFc_le2 cA0 Q
  have hlbA1 := color_pairs_on_Q_lb hc3 hFc_le2 cA1 Q
  have hlbB0 := color_pairs_on_Q_lb hc3 hFc_le2 cB0 Q
  have hlbB1 := color_pairs_on_Q_lb hc3 hFc_le2 cB1 Q
  have hpsA0 : kA0 * (kA0 - 1) ≤ ps cA0 := hlbA0.1 h1blk_A0
  -- Case split on S_avail.card ∈ {5, 6, 7}!
  by_cases hS5 : S_avail.card = 5
  · -- At most 2 blocks of L3 lie inside S_avail!
    have hblk2 := blocks_in_set_le_2_of_card_le_5 hlin (by omega : S_avail.card ≤ 5)
    -- Every color c with (c ≠ cB0 ∨ isSubA) has all Q-hitting blocks inside S_avail (and pairwise disjoint across colors!),
    -- so at most 1 block in each such color, AND at most 2 such colors have k_c > 0!
    have h1blk_in : ∀ c : Fin 4, (c ≠ cB0 ∨ isSubA = true) →
        (((L3 L).attach.filter fun A => c3 A = c).filter fun A => (A.1 ∩ Q).Nonempty).card ≤ 1 := fun c hc => by
      by_contra hgt
      obtain ⟨A1, hA1, A2, hA2, h12⟩ := one_lt_card.mp (by omega : 1 < (((L3 L).attach.filter fun A => c3 A = c).filter fun A => (A.1 ∩ Q).Nonempty).card)
      have hA1' := mem_filter.mp hA1; have hA2' := mem_filter.mp hA2
      have hdisj : Disjoint A1.1 A2.1 := by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hint
        exact hc3 A1 A2 h12 hint ((mem_filter.mp hA1'.1).2.trans (mem_filter.mp hA2'.1).2.symm)
      have hsub1 := hb_in_S c hc A1 hA1'.1 hA1'.2
      have hsub2 := hb_in_S c hc A2 hA2'.1 hA2'.2
      have h6 : 6 ≤ (A1.1 ∪ A2.1).card := by
        rw [card_union_of_disjoint hdisj]
        have := (mem_filter.mp A1.2).2; have := (mem_filter.mp A2.2).2; omega
      have h5 := (card_le_card (union_subset hsub1 hsub2)).trans_eq hS5
      omega
    have hpsA1 : kA1 * (kA1 - 1) ≤ ps cA1 := hlbA1.1 (h1blk_in cA1 (Or.inl hc_ne.2.2.2.1))
    have hpsB1 : kB1 * (kB1 - 1) ≤ ps cB1 := hlbB1.1 (h1blk_in cB1 (Or.inl hc_ne.2.2.2.2.2.symm))
    have hnz_le2 : ∀ (Cset_chk : Finset (Fin 4)), (∀ c ∈ Cset_chk, c ≠ cB0 ∨ isSubA = true) →
        (Cset_chk.filter fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card).card ≤ 2 := fun Cset_chk hCok => by
      have hpick : ∀ c ∈ Cset_chk.filter (fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card),
          ∃ b ∈ (L3 L).filter (fun b => b ⊆ S_avail), ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c := by
        intro c hc
        have hc' := mem_filter.mp hc
        obtain ⟨w, hw⟩ := card_pos.mp hc'.2
        obtain ⟨A, hAf, hwA⟩ := mem_biUnion.mp (mem_inter.mp hw).2
        have hne : (A.1 ∩ Q).Nonempty := ⟨w, mem_inter.mpr ⟨hwA, (mem_inter.mp hw).1⟩⟩
        exact ⟨A.1, mem_filter.mpr ⟨A.2, hb_in_S c (hCok c hc'.1) A hAf hne⟩, A.2, (mem_filter.mp hAf).2⟩
      choose fb hfb_in hfb_L hfb_c using hpick
      have hinj : Set.InjOn (fun c => if h : c ∈ Cset_chk.filter (fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card) then fb c h else ∅)
          ↑(Cset_chk.filter fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card) := by
        intro c1 h1 c2 h2 heq
        have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2
        simp only [h1', h2', dite_true] at heq
        have hsub_eq : (⟨fb c1 h1', hfb_L c1 h1'⟩ : ↑(L3 L)) = ⟨fb c2 h2', hfb_L c2 h2'⟩ := Subtype.ext heq
        rw [← hfb_c c1 h1', ← hfb_c c2 h2', hsub_eq]
      have hmaps : Set.MapsTo (fun c => if h : c ∈ Cset_chk.filter (fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card) then fb c h else ∅)
          ↑(Cset_chk.filter fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card) ↑((L3 L).filter fun b => b ⊆ S_avail) := by
        intro c hc; have h1 := mem_coe.mp hc; simp only [h1, dite_true, mem_coe]; exact hfb_in c h1
      exact (card_le_card_of_injOn _ hmaps hinj).trans hblk2
    have h2_lb : ∀ a b : ℕ,
        (a ≤ 3 → b ≤ 3 → 5 ≤ a + b → 8 ≤ a * (a - 1) + b * (b - 1)) ∧
        (a ≤ 4 → b ≤ 4 → 7 ≤ a + b → 18 ≤ a * (a - 1) + b * (b - 1)) ∧
        (a ≤ 5 → b ≤ 5 → 10 ≤ a + b → 40 ≤ a * (a - 1) + b * (b - 1)) := by
      intro a b
      refine ⟨fun h1 h2 h3 => by interval_cases a <;> interval_cases b <;> omega,
        fun h1 h2 h3 => by interval_cases a <;> interval_cases b <;> omega,
        fun h1 h2 h3 => by interval_cases a <;> interval_cases b <;> omega⟩
    have hp0_eq : p0 = 2 := by omega
    cases hsub : isSubA
    · -- isSubA = false: Q.card ∈ {4, 5}, at most 2 of {cA0, cA1, cB1} have k > 0, and kB0 ≤ 4!
      have hnz := hnz_le2 {cA0, cA1, cB1} (fun c hc => by
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl | rfl
        · exact Or.inl hc_ne.2.1
        · exact Or.inl hc_ne.2.2.2.1
        · exact Or.inl hc_ne.2.2.2.2.2.symm)
      have h0_one : kA0 = 0 ∨ kA1 = 0 ∨ kB1 = 0 := by
        by_contra hpos; push Not at hpos
        have hall : ({cA0, cA1, cB1} : Finset (Fin 4)).filter (fun c => 0 < (Q ∩ Cset (L3 L) c3 c).card) = {cA0, cA1, cB1} := by
          ext c; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
          rintro (rfl | rfl | rfl) <;> omega
        rw [hall, card_insert_of_notMem (by simp [hc_ne.1, hc_ne.2.2.1]), card_pair hc_ne.2.2.2.2.1] at hnz; omega
      have hB0_4 := hkB0_le4 hsub
      have hQge4 := hQ_subB hsub
      have hF := hsum_k.2 hsub
      rcases (by omega : Q.card = 4 ∨ Q.card = 5) with hQ4 | hQ5
      · have hs := (hF.1 hQ4).1; rw [hQ4] at hps_sum_le hk_le
        rcases h0_one with h0 | h0 | h0
        · have := (h2_lb kA1 kB1).2.1 hk_le.2.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA0 kB1).2.1 hk_le.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA0 kA1).2.1 hk_le.1 hk_le.2.1 (by omega); omega
      · have hs := (hF.2 hQ5).1; rw [hQ5] at hps_sum_le hk_le
        rcases h0_one with h0 | h0 | h0
        · have := (h2_lb kA1 kB1).2.2 hk_le.2.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA0 kB1).2.2 hk_le.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA0 kA1).2.2 hk_le.1 hk_le.2.1 (by omega); omega
    · -- isSubA = true: at most 2 of ALL 4 colors have k > 0, and ALL 4 have ps ≥ k*(k-1)!
      have hpsB0 : kB0 * (kB0 - 1) ≤ ps cB0 := hlbB0.1 (h1blk_in cB0 (Or.inr hsub))
      have hnz := hnz_le2 univ (fun _ _ => Or.inr hsub)
      have h2zero : (kA0 = 0 ∧ kA1 = 0) ∨ (kA0 = 0 ∧ kB0 = 0) ∨ (kA0 = 0 ∧ kB1 = 0) ∨
          (kA1 = 0 ∧ kB0 = 0) ∨ (kA1 = 0 ∧ kB1 = 0) ∨ (kB0 = 0 ∧ kB1 = 0) := by
        by_contra hno
        have hcnt : ((univ.filter fun c : Fin 4 => 0 < (Q ∩ Cset (L3 L) c3 c).card).card) =
            (if 0 < kA0 then 1 else 0) + (if 0 < kA1 then 1 else 0) +
            (if 0 < kB0 then 1 else 0) + (if 0 < kB1 then 1 else 0) := by
          rw [card_filter, ← h4cols, sum_insert (by simp [hc_ne.1, hc_ne.2.1, hc_ne.2.2.1]),
            sum_insert (by simp [hc_ne.2.2.2.1, hc_ne.2.2.2.2.1]), sum_pair hc_ne.2.2.2.2.2]
          dsimp only [kA0, kA1, kB0, kB1]; omega
        rw [hcnt] at hnz
        by_cases h1 : 0 < kA0 <;> by_cases h2 : 0 < kA1 <;> by_cases h3 : 0 < kB0 <;> by_cases h4 : 0 < kB1 <;>
          simp only [h1, h2, h3, h4, ite_true, ite_false] at hnz <;> omega
      have hT := hsum_k.1 hsub
      rcases (by omega : Q.card = 3 ∨ Q.card = 4 ∨ Q.card = 5) with hQ3 | hQ4 | hQ5
      · have hs := (hT.1 hQ3).1; rw [hQ3] at hps_sum_le hk_le
        rcases h2zero with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := (h2_lb kB0 kB1).1 hk_le.2.2.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA1 kB1).1 hk_le.2.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA1 kB0).1 hk_le.2.1 hk_le.2.2.1 (by omega); omega
        · have := (h2_lb kA0 kB1).1 hk_le.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA0 kB0).1 hk_le.1 hk_le.2.2.1 (by omega); omega
        · have := (h2_lb kA0 kA1).1 hk_le.1 hk_le.2.1 (by omega); omega
      · have hs := (hT.2.1 hQ4).1; rw [hQ4] at hps_sum_le hk_le
        rcases h2zero with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := (h2_lb kB0 kB1).2.1 hk_le.2.2.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA1 kB1).2.1 hk_le.2.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA1 kB0).2.1 hk_le.2.1 hk_le.2.2.1 (by omega); omega
        · have := (h2_lb kA0 kB1).2.1 hk_le.1 hk_le.2.2.2 (by omega); omega
        · have := (h2_lb kA0 kB0).2.1 hk_le.1 hk_le.2.2.1 (by omega); omega
        · have := (h2_lb kA0 kA1).2.1 hk_le.1 hk_le.2.1 (by omega); omega
      · have hs := (hT.2.2 hQ5).1; rw [hQ5] at hps_sum_le hk_le
        rcases h2zero with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · by_cases hS6 : S_avail.card = 6
    · -- Every w ∈ Q has ≤ 2 blocks in L3 lying inside S_avail!
      have hp0_eq : p0 = 1 := by omega
      have hdeg2 : ∀ w ∈ Q, ((L3 L).filter fun b => b ⊆ S_avail ∧ w ∈ b).card ≤ 2 :=
        fun w hw => deg_in_set_le_2_of_card_le_6 hlin (by omega) w (hQ_sub_S hw)
      have hsum_deg_le : ∀ (Cset_chk : Finset (Fin 4)), (∀ c ∈ Cset_chk, c ≠ cB0 ∨ isSubA = true) →
          ∑ c ∈ Cset_chk, (Q ∩ Cset (L3 L) c3 c).card ≤ 2 * Q.card := fun Cset_chk hCok => by
        have hswap : ∑ c ∈ Cset_chk, (Q ∩ Cset (L3 L) c3 c).card =
            ∑ w ∈ Q, (Cset_chk.filter fun c => w ∈ Cset (L3 L) c3 c).card := by
          calc ∑ c ∈ Cset_chk, (Q ∩ Cset (L3 L) c3 c).card
              = ∑ c ∈ Cset_chk, ∑ w ∈ Q, (if w ∈ Cset (L3 L) c3 c then 1 else 0) :=
                  sum_congr rfl fun c _ => by rw [← card_filter]; rfl
            _ = ∑ w ∈ Q, ∑ c ∈ Cset_chk, (if w ∈ Cset (L3 L) c3 c then 1 else 0) := sum_comm
            _ = ∑ w ∈ Q, (Cset_chk.filter fun c => w ∈ Cset (L3 L) c3 c).card :=
                  sum_congr rfl fun w _ => by rw [card_filter]
        rw [hswap]
        calc ∑ w ∈ Q, (Cset_chk.filter fun c => w ∈ Cset (L3 L) c3 c).card
            ≤ ∑ w ∈ Q, ((L3 L).filter fun b => b ⊆ S_avail ∧ w ∈ b).card := sum_le_sum fun w hw => by
              have hpick : ∀ c ∈ Cset_chk.filter (fun c => w ∈ Cset (L3 L) c3 c),
                  ∃ b ∈ (L3 L).filter (fun b => b ⊆ S_avail ∧ w ∈ b), ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c := by
                intro c hc; have hc' := mem_filter.mp hc
                obtain ⟨A, hAf, hwA⟩ := mem_biUnion.mp hc'.2
                have hne : (A.1 ∩ Q).Nonempty := ⟨w, mem_inter.mpr ⟨hwA, hw⟩⟩
                exact ⟨A.1, mem_filter.mpr ⟨A.2, hb_in_S c (hCok c hc'.1) A hAf hne, hwA⟩, A.2, (mem_filter.mp hAf).2⟩
              choose fb hfb_in hfb_L hfb_c using hpick
              refine card_le_card_of_injOn (fun c => if h : c ∈ Cset_chk.filter (fun c => w ∈ Cset (L3 L) c3 c) then fb c h else ∅) ?_ ?_
              · intro c hc; have h1 := mem_coe.mp hc; simp only [h1, dite_true, mem_coe]; exact hfb_in c h1
              · intro c1 h1 c2 h2 heq
                have h1' := mem_coe.mp h1; have h2' := mem_coe.mp h2; simp only [h1', h2', dite_true] at heq
                have hse : (⟨fb c1 h1', hfb_L c1 h1'⟩ : ↑(L3 L)) = ⟨fb c2 h2', hfb_L c2 h2'⟩ := Subtype.ext heq
                rw [← hfb_c c1 h1', ← hfb_c c2 h2', hse]
          _ ≤ ∑ _w ∈ Q, 2 := sum_le_sum hdeg2
          _ = 2 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]
      cases hsub : isSubA
      · have hle := hsum_deg_le {cA0, cA1, cB1} (fun c hc => by
          simp only [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl | rfl
          · exact Or.inl hc_ne.2.1
          · exact Or.inl hc_ne.2.2.2.1
          · exact Or.inl hc_ne.2.2.2.2.2.symm)
        rw [sum_insert (by simp [hc_ne.1, hc_ne.2.2.1]), sum_pair hc_ne.2.2.2.2.1] at hle
        have hB0_4 := hkB0_le4 hsub
        have hQge4 := hQ_subB hsub
        have hF := hsum_k.2 hsub
        rcases (by omega : Q.card = 4 ∨ Q.card = 5) with hQ4 | hQ5
        · have hs := (hF.1 hQ4).1; omega
        · have hs := (hF.2 hQ5).1; omega
      · have hle := hsum_deg_le univ (fun _ _ => Or.inr hsub)
        rw [← h4cols, sum_insert (by simp [hc_ne.1, hc_ne.2.1, hc_ne.2.2.1]),
          sum_insert (by simp [hc_ne.2.2.2.1, hc_ne.2.2.2.2.1]), sum_pair hc_ne.2.2.2.2.2] at hle
        have hT := hsum_k.1 hsub
        rcases (by omega : Q.card = 3 ∨ Q.card = 4 ∨ Q.card = 5) with hQ3 | hQ4 | hQ5
        · have hs := (hT.1 hQ3).1; omega
        · have hs := (hT.2.1 hQ4).1; omega
        · have hs := (hT.2.2 hQ5).1; omega
    · -- S_avail.card = 7, so p0 = 0!
      have hS7 : S_avail.card = 7 := by omega
      have hp0_eq : p0 = 0 := by omega
      cases hsub : isSubA
      · have hF := hsum_k.2 hsub
        have hB0_4 := hkB0_le4 hsub
        have hQge4 := hQ_subB hsub
        rcases (by omega : Q.card = 4 ∨ Q.card = 5) with hQ4 | hQ5
        · obtain ⟨hsum15, hk01⟩ := hF.1 hQ4
          obtain ⟨hk0_3, hk1_4⟩ := hk01 hp0_eq
          have hk1_eq : kA1 = 4 := by omega
          have hp1 : 4 ≤ ps cA1 := hlbA1.2.2.1 hk1_eq
          have hk0_or : kA0 = 3 ∨ kA0 = 4 := by omega
          rcases hk0_or with h3 | h4
          · -- kA0 = 3 (ps ≥ 6), kA1 = 4 (ps ≥ 4), kB0 + kB1 ≥ 8 ⇒ kB0 = 4, kB1 = 4 ⇒ psB1 ≥ 4 ⇒ 6+4+4=14 > 12!
            have hkB1_eq : kB1 = 4 := by omega
            have hp3 : 4 ≤ ps cB1 := hlbB1.2.2.1 hkB1_eq
            rw [h3] at hpsA0; rw [hQ4] at hps_sum_le; omega
          · rw [h4] at hpsA0; rw [hQ4] at hps_sum_le; omega
        · obtain ⟨_, hk01⟩ := hF.2 hQ5
          obtain ⟨hk0_5, hk1_5⟩ := hk01 hp0_eq
          have hk0_eq : kA0 = 5 := by omega
          have hk1_eq : kA1 = 5 := by omega
          have hp1 : 8 ≤ ps cA1 := hlbA1.2.2.2 hk1_eq
          rw [hk0_eq] at hpsA0; rw [hQ5] at hps_sum_le; omega
      · have hT := hsum_k.1 hsub
        have hpsB0 : kB0 * (kB0 - 1) ≤ ps cB0 := hlbB0.1 (h1blk_B0 hsub)
        rcases (by omega : Q.card = 3 ∨ Q.card = 4 ∨ Q.card = 5) with hQ3 | hQ4 | hQ5
        · obtain ⟨_, h5⟩ := hT.1 hQ3
          have h5' := h5 hp0_eq
          rw [hQ3] at hps_sum_le hk_le
          have : kA0 ≤ 3 := hk_le.1; have : kB0 ≤ 3 := hk_le.2.2.1
          interval_cases kA0 <;> interval_cases kB0 <;> omega
        · obtain ⟨_, hor⟩ := hT.2.1 hQ4
          rcases hor hp0_eq with ⟨hk0_4, hk1_4⟩ | h7
          · have hk0_eq : kA0 = 4 := by omega
            have hk1_eq : kA1 = 4 := by omega
            have hp1 : 4 ≤ ps cA1 := hlbA1.2.2.1 hk1_eq
            rw [hk0_eq] at hpsA0; rw [hQ4] at hps_sum_le; omega
          · rw [hQ4] at hps_sum_le hk_le
            have : kA0 ≤ 4 := hk_le.1; have : kB0 ≤ 4 := hk_le.2.2.1
            interval_cases kA0 <;> interval_cases kB0 <;> omega
        · obtain ⟨_, h55⟩ := hT.2.2 hQ5
          obtain ⟨hk0_5, hk1_5⟩ := h55 hp0_eq
          have hk0_eq : kA0 = 5 := by omega
          have hk1_eq : kA1 = 5 := by omega
          have hp1 : 8 ≤ ps cA1 := hlbA1.2.2.2 hk1_eq
          rw [hk0_eq] at hpsA0; rw [hQ5] at hps_sum_le; omega

set_option maxHeartbeats 1500000 in
/-- Part 2: At a global minimum `N` of `phi`, `T = {v : deg_{G'}(v) = 8}` is acyclic. -/
private lemma forest_tight_of_min {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm4 : 4 ≤ (L3 L).card)
    (hw10 : (Wset L).card = 10)
    {c3 : ↑(L3 L) → Fin 4}
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin 4, ((L3 L).attach.filter fun A => c3 A = c).card ≤ 2)
    {c0 c1 : Fin 12} (hc0W : c0 ∉ Wset L) (hc1W : c1 ∉ Wset L) (hc01 : c0 ≠ c1)
    {N : Fin 4 → Space} (hV : IsValid L c3 c0 c1 N)
    (hmin : ∀ N', IsValid L c3 c0 c1 N' → phi L N ≤ phi L N') :
    ∀ B : Block, B ⊆ univ.filter (fun v => deg (Grem L N) v = 8) → B.Nonempty →
      ∃ x ∈ B, ((Grem L N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT hBne
  by_contra hno; push Not at hno
  have hBdeg : ∀ x ∈ B, 2 ≤ ((Grem L N).filter fun e => x ∈ e ∧ e ⊆ B).card := fun x hx => hno x hx
  have hnotW_eq : univ \ Wset L = {c0, c1} := by
    have hcomp : (univ \ Wset L).card = 2 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw10]
    exact (eq_of_subset_of_card_le (fun w hw => by
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_sdiff.mpr ⟨mem_univ _, by assumption⟩) (by rw [card_pair hc01, hcomp])).symm
  have hc0_notB : c0 ∉ B := fun h => by
    have h8 := (mem_filter.mp (hBT h)).2; have hle7 := hV.2.2.2.2.1; omega
  let Cfree : Fin 12 → Finset (Fin 4) := fun v =>
    univ.filter fun i => v ∈ Uset (L3 L) c3 i ∧ deg (N i) v = 0
  have hB_edge_disj : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ({x, y} : Block) ∈ Grem L N →
      Disjoint (Cfree x) (Cfree y) := fun x hxB y hyB hxy heG => by
    rw [disjoint_left]; intro i hix hiy
    have hx' := (mem_filter.mp hix).2; have hy' := (mem_filter.mp hiy).2
    exact no_addable_edge_of_min hV hmin hxy heG (by rw [(mem_filter.mp (hBT hxB)).2])
      hx'.1 hy'.1 hx'.2 hy'.2
  -- Helper: count free colors of any vertex v
  have hCfree_card : ∀ v : Fin 12, (Cfree v).card = 4 - deg (L3 L) v - ∑ i : Fin 4, deg (N i) v := fun v => by
    have hU := card_uncovered_colors_eq hc3 v
    have hM : (univ.filter fun i : Fin 4 => deg (N i) v = 1).card = ∑ i : Fin 4, deg (N i) v := by
      rw [card_filter]; refine sum_congr rfl fun i _ => ?_
      have := deg_matching_le_one (hV.2.1 i) v
      by_cases h1 : deg (N i) v = 1
      · simp [h1]
      · simp [h1]; omega
    have hsub : (univ.filter fun i : Fin 4 => deg (N i) v = 1) ⊆ (univ.filter fun i : Fin 4 => v ∈ Uset (L3 L) c3 i) :=
      fun i hi => by
        obtain ⟨e, heM, hve⟩ := (deg_matching_eq_one_iff (hV.2.1 i) v).mp (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ i, hV.2.2.2.1 i e heM hve⟩
    have hCeq : Cfree v = (univ.filter fun i : Fin 4 => v ∈ Uset (L3 L) c3 i) \
        (univ.filter fun i : Fin 4 => deg (N i) v = 1) := by
      ext i; simp only [Cfree, mem_filter, mem_sdiff, mem_univ, true_and]
      have := deg_matching_le_one (hV.2.1 i) v
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hCeq, card_sdiff_of_subset hsub, hU, hM]
  -- Every w ∈ B ∩ W has d2 = 9, deg_{L3} = 1, |b_w| = 3, h = 1, |Cfree| = 2!
  have hBW_props : ∀ w ∈ B, w ∈ Wset L →
      deg (Grem L N) w = 8 ∧ deg (E2 L) w = 9 ∧ deg (L3 L) w = 1 ∧
      (∑ i : Fin 4, deg (N i) w = 1) ∧ (Cfree w).card = 2 := by
    intro w hwB hwW
    have hg8 : deg (Grem L N) w = 8 := (mem_filter.mp (hBT hwB)).2
    have hadd := deg_Grem_add_sum_N hV w
    have hpos : 1 ≤ deg (L3 L) w := by
      obtain ⟨b, hb3, hwb⟩ := mem_biUnion.mp hwW
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hwb⟩⟩
    have hle := deg_E2_add_two_L3_le_11 hsize hlin hcov w
    have hd1 : deg (L3 L) w = 1 := by omega
    have hd2_ge8 : 8 ≤ deg (E2 L) w := by omega
    have hd2_le9 : deg (E2 L) w ≤ 9 := by omega
    -- Kill deg (E2 L) w = 8 (which would give h = 0, |Cfree w| = 3, leaving ≤ 1 neighbor c1 in B)!
    have hd2_9 : deg (E2 L) w = 9 := by
      by_contra hne9
      have hd2_8 : deg (E2 L) w = 8 := by omega
      have hCf3 : (Cfree w).card = 3 := by rw [hCfree_card w]; omega
      -- Any neighbor z ∈ B of w must have |Cfree z| ≤ 1, forcing z = c1!
      have hsub_c1 : ((Grem L N).filter fun e => w ∈ e ∧ e ⊆ B) ⊆ {({w, c1} : Block)} := by
        intro e he; have he' := mem_filter.mp he
        obtain ⟨z, hzw, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp he'.1).1).2 he'.2.1
        have hzB : z ∈ B := he'.2.2 (mem_insert_of_mem (mem_singleton_self z))
        have hdisj := hB_edge_disj w hwB z hzB hzw.symm he'.1
        have hCfz_le1 : (Cfree z).card ≤ 1 := by
          have := card_union_of_disjoint hdisj
          have hle4 : (Cfree w ∪ Cfree z).card ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin 4)
          omega
        have hzc1 : z = c1 := by
          by_contra hne
          have hzW : z ∈ Wset L := by
            by_contra hnotW
            have hzin : z ∈ ({c0, c1} : Block) := hnotW_eq ▸ mem_sdiff.mpr ⟨mem_univ z, hnotW⟩
            simp only [mem_insert, mem_singleton] at hzin
            rcases hzin with rfl | rfl; exact hc0_notB hzB; exact hne rfl
          have hzg8 : deg (Grem L N) z = 8 := (mem_filter.mp (hBT hzB)).2
          have hzpos : 1 ≤ deg (L3 L) z := by
            obtain ⟨b, hb3, hzb⟩ := mem_biUnion.mp hzW
            exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hzb⟩⟩
          have hzle := deg_E2_add_two_L3_le_11 hsize hlin hcov z
          have hzadd := deg_Grem_add_sum_N hV z
          have hzCf := hCfree_card z
          omega
        exact mem_singleton.mpr (by rw [hzc1])
      have hle1 : ((Grem L N).filter fun e => w ∈ e ∧ e ⊆ B).card ≤ 1 := (card_le_card hsub_c1).trans (by simp)
      have := hBdeg w hwB; omega
    have hh1 : ∑ i : Fin 4, deg (N i) w = 1 := by omega
    have hCf2 : (Cfree w).card = 2 := by rw [hCfree_card w]; omega
    exact ⟨hg8, hd2_9, hd1, hh1, hCf2⟩
  -- Every vertex in B is in Wset L or equals c1!
  have hB_mem : ∀ w ∈ B, w ∈ Wset L ∨ w = c1 := fun w hwB => by
    by_cases hwW : w ∈ Wset L
    · exact Or.inl hwW
    · have hwin : w ∈ ({c0, c1} : Block) := hnotW_eq ▸ mem_sdiff.mpr ⟨mem_univ w, hwW⟩
      simp only [mem_insert, mem_singleton] at hwin
      rcases hwin with rfl | rfl; exact (hc0_notB hwB).elim; exact Or.inr rfl
  -- Helper: B-neighbors of x ∈ B
  have hB_nbrs : ∀ x ∈ B, 2 ≤ (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L N).card := fun x hxB => by
    have hsub : ((Grem L N).filter fun e => x ∈ e ∧ e ⊆ B) ⊆
        (B.filter fun y => y ≠ x ∧ ({x, y} : Block) ∈ Grem L N).image (fun y => ({x, y} : Block)) := by
      intro e he; have he' := mem_filter.mp he
      obtain ⟨y, hyx, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (mem_sdiff.mp he'.1).1).2 he'.2.1
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨he'.2.2 (mem_insert_of_mem (mem_singleton_self y)), hyx, he'.1⟩, rfl⟩
    exact (hBdeg x hxB).trans ((card_le_card hsub).trans card_image_le)
  -- Find an edge {v0, u0} ∈ G' inside B ∩ W, AND extract u1 ≠ u2 ∈ BA, v ∈ BB with {u1, v}, {u2, v} ∈ G'!
  have hex_u1u2v : ∃ (u1 u2 v : Fin 12), u1 ∈ B ∧ u2 ∈ B ∧ v ∈ B ∧
      u1 ∈ Wset L ∧ u2 ∈ Wset L ∧ v ∈ Wset L ∧
      u1 ≠ u2 ∧ u1 ≠ v ∧ u2 ≠ v ∧
      Cfree u1 = Cfree u2 ∧ Cfree v = univ \ Cfree u1 ∧
      ({u1, v} : Block) ∈ Grem L N ∧ ({u2, v} : Block) ∈ Grem L N := by
    obtain ⟨w₀, hw₀B⟩ := hBne
    -- Pick a vertex a₀ ∈ B ∩ W
    have hex_a0 : ∃ a₀ ∈ B, a₀ ∈ Wset L := by
      rcases hB_mem w₀ hw₀B with hW | rfl
      · exact ⟨w₀, hw₀B, hW⟩
      · obtain ⟨y, hy⟩ := card_pos.mp (by have := hB_nbrs w₀ hw₀B; omega : 0 < (B.filter fun y => y ≠ w₀ ∧ ({w₀, y} : Block) ∈ Grem L N).card)
        have hy' := mem_filter.mp hy
        rcases hB_mem y hy'.1 with hW | hEq
        · exact ⟨y, hy'.1, hW⟩
        · exact (hy'.2.1 hEq).elim
    obtain ⟨a₀, ha₀B, ha₀W⟩ := hex_a0
    -- a₀ has ≥ 2 neighbors in B, so at least 1 neighbor b₀ ∈ B ∩ W!
    have hnb_a0 := hB_nbrs a₀ ha₀B
    have hpos_b0 : 0 < ((B.filter fun y => y ≠ a₀ ∧ ({a₀, y} : Block) ∈ Grem L N).erase c1).card := by
      have := pred_card_le_card_erase (s := B.filter fun y => y ≠ a₀ ∧ ({a₀, y} : Block) ∈ Grem L N) (a := c1); omega
    obtain ⟨b₀, hb₀e⟩ := card_pos.mp hpos_b0
    have hb₀_nec1 : b₀ ≠ c1 := (mem_erase.mp hb₀e).1
    have hb₀f := mem_filter.mp (mem_erase.mp hb₀e).2
    have hb₀B : b₀ ∈ B := hb₀f.1
    have hb₀W : b₀ ∈ Wset L := (hB_mem b₀ hb₀B).resolve_right hb₀_nec1
    have hab_ne : a₀ ≠ b₀ := hb₀f.2.1.symm
    have hab_G : ({a₀, b₀} : Block) ∈ Grem L N := hb₀f.2.2
    have hcomp_ab : Cfree b₀ = univ \ Cfree a₀ := by
      have hd := hB_edge_disj a₀ ha₀B b₀ hb₀B hab_ne hab_G
      have hsub : Cfree b₀ ⊆ univ \ Cfree a₀ := fun i hi => mem_sdiff.mpr ⟨mem_univ i, disjoint_right.mp hd hi⟩
      have hc1 := (hBW_props a₀ ha₀B ha₀W).2.2.2.2
      have hc2 := (hBW_props b₀ hb₀B hb₀W).2.2.2.2
      exact eq_of_subset_of_card_le hsub (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hc1, hc2])
    -- Pick which of {a₀, b₀} has NO edge to c1 in B (at least one of them does not, because if c1 ∈ B then |Cfree c1| = 1,
    -- and Cfree a₀, Cfree b₀ partition Fin 4 so c1's free color lies in one of them!):
    have hno_c1_side : (({a₀, c1} : Block) ∉ Grem L N ∨ c1 ∉ B) ∨ (({b₀, c1} : Block) ∉ Grem L N ∨ c1 ∉ B) := by
      by_cases hc1B : c1 ∈ B
      · have hc1_g8 := (mem_filter.mp (hBT hc1B)).2
        have hd11 := deg_E2_eq_11_of_not_W hsize hlin hcov hc1W
        have hadd1 := deg_Grem_add_sum_N hV c1
        have hL3_0 : deg (L3 L) c1 = 0 := by
          unfold deg inc; rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro b hb; exact hc1W (mem_biUnion.mpr ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩)
        have hCf1 : (Cfree c1).card = 1 := by rw [hCfree_card c1, hL3_0]; omega
        obtain ⟨cstar, hcstar⟩ := card_pos.mp (by omega : 0 < (Cfree c1).card)
        by_cases hA : cstar ∈ Cfree a₀
        · exact Or.inl (Or.inl fun hG => disjoint_left.mp (hB_edge_disj a₀ ha₀B c1 hc1B (fun h => hc1W (h ▸ ha₀W)) hG) hA hcstar)
        · have hB : cstar ∈ Cfree b₀ := hcomp_ab.symm ▸ mem_sdiff.mpr ⟨mem_univ cstar, hA⟩
          exact Or.inr (Or.inl fun hG => disjoint_left.mp (hB_edge_disj b₀ hb₀B c1 hc1B (fun h => hc1W (h ▸ hb₀W)) hG) hB hcstar)
      · exact Or.inl (Or.inr hc1B)
    -- Whichever side `v ∈ {a₀, b₀}` has no B-neighbor equal to c1 has ALL ≥ 2 B-neighbors in W with complementary Cfree!
    have hfinish : ∀ v ∈ B, v ∈ Wset L → (({v, c1} : Block) ∉ Grem L N ∨ c1 ∉ B) →
        ∃ (u1 u2 : Fin 12), u1 ∈ B ∧ u2 ∈ B ∧ u1 ∈ Wset L ∧ u2 ∈ Wset L ∧
          u1 ≠ u2 ∧ u1 ≠ v ∧ u2 ≠ v ∧
          Cfree u1 = Cfree u2 ∧ Cfree v = univ \ Cfree u1 ∧
          ({u1, v} : Block) ∈ Grem L N ∧ ({u2, v} : Block) ∈ Grem L N := by
      intro v hvB hvW hnoc1
      have h2 := hB_nbrs v hvB
      obtain ⟨u1, hu1f, u2, hu2f, hu12⟩ := one_lt_card.mp (by omega : 1 < (B.filter fun y => y ≠ v ∧ ({v, y} : Block) ∈ Grem L N).card)
      have hu1' := mem_filter.mp hu1f; have hu2' := mem_filter.mp hu2f
      have hu1W : u1 ∈ Wset L := (hB_mem u1 hu1'.1).resolve_right fun h => by
        subst h; rcases hnoc1 with h1 | h2; exact h1 hu1'.2.2; exact h2 hu1'.1
      have hu2W : u2 ∈ Wset L := (hB_mem u2 hu2'.1).resolve_right fun h => by
        subst h; rcases hnoc1 with h1 | h2; exact h1 hu2'.2.2; exact h2 hu2'.1
      have hc_v2 := (hBW_props v hvB hvW).2.2.2.2
      have hC1 : Cfree u1 = univ \ Cfree v := eq_of_subset_of_card_le
        (fun i hi => mem_sdiff.mpr ⟨mem_univ i, disjoint_right.mp (hB_edge_disj v hvB u1 hu1'.1 hu1'.2.1.symm hu1'.2.2) hi⟩)
        (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hc_v2, (hBW_props u1 hu1'.1 hu1W).2.2.2.2])
      have hC2 : Cfree u2 = univ \ Cfree v := eq_of_subset_of_card_le
        (fun i hi => mem_sdiff.mpr ⟨mem_univ i, disjoint_right.mp (hB_edge_disj v hvB u2 hu2'.1 hu2'.2.1.symm hu2'.2.2) hi⟩)
        (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hc_v2, (hBW_props u2 hu2'.1 hu2W).2.2.2.2])
      have hCv : Cfree v = univ \ Cfree u1 := by rw [hC1]; ext i; simp
      exact ⟨u1, u2, hu1'.1, hu2'.1, hu1W, hu2W, hu12, hu1'.2.1, hu2'.2.1, hC1.trans hC2.symm, hCv,
        by rw [pair_comm]; exact hu1'.2.2, by rw [pair_comm]; exact hu2'.2.2⟩
    rcases hno_c1_side with ha | hb
    · obtain ⟨u1, u2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hfinish a₀ ha₀B ha₀W ha
      exact ⟨u1, u2, a₀, h1, h2, ha₀B, h3, h4, ha₀W, h5, h6, h7, h8, h9, h10, h11⟩
    · obtain ⟨u1, u2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hfinish b₀ hb₀B hb₀W hb
      exact ⟨u1, u2, b₀, h1, h2, hb₀B, h3, h4, hb₀W, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨u1, u2, v, hu1B, hu2B, hvB, hu1W, hu2W, hvW, hu12, hu1v, hu2v, hCu12, hCv_comp, hu1vG, hu2vG⟩ := hex_u1u2v
  have hpu1 := hBW_props u1 hu1B hu1W
  have hpu2 := hBW_props u2 hu2B hu2W
  have hpv := hBW_props v hvB hvW
  -- Unique triples and matched edges of u1, u2, v!
  obtain ⟨bu1, hbu1_3, hu1_bu1, hbu1_c3, _, hbu1_uniq⟩ := unique_triple_of_deg_E2_eq_9 hsize hlin hcov hu1W hpu1.2.1
  obtain ⟨bu2, hbu2_3, hu2_bu2, hbu2_c3, _, hbu2_uniq⟩ := unique_triple_of_deg_E2_eq_9 hsize hlin hcov hu2W hpu2.2.1
  obtain ⟨bv, hbv_3, hv_bv, hbv_c3, _, hbv_uniq⟩ := unique_triple_of_deg_E2_eq_9 hsize hlin hcov hvW hpv.2.1
  -- Extract unique matched color + partner for any w ∈ {u1, u2, v}:
  have hget_match : ∀ w ∈ B, w ∈ Wset L → ∃ (c : Fin 4) (z : Fin 12), z ≠ w ∧ ({w, z} : Block) ∈ N c ∧ c ∉ Cfree w := by
    intro w hwB hwW
    have hh1 := (hBW_props w hwB hwW).2.2.2.1
    have hex : ∃ c : Fin 4, deg (N c) w = 1 := by
      by_contra h0; push Not at h0
      have : ∑ i : Fin 4, deg (N i) w = 0 := sum_eq_zero fun i _ => by have := deg_matching_le_one (hV.2.1 i) w; have := h0 i; omega
      omega
    obtain ⟨c, hc1⟩ := hex
    obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 c) w).mp hc1
    obtain ⟨z, hzw, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 c heM)).2 hwe
    exact ⟨c, z, hzw, heM, fun hCf => by have := (mem_filter.mp hCf).2.2; omega⟩
  obtain ⟨cu1, zu1, hzu1_ne, hzu1_M, hcu1_nCf⟩ := hget_match u1 hu1B hu1W
  obtain ⟨cu2, zu2, hzu2_ne, hzu2_M, hcu2_nCf⟩ := hget_match u2 hu2B hu2W
  obtain ⟨cA1, zv, hzv_ne, hzv_M, hcA1_nCf⟩ := hget_match v hvB hvW
  -- Name the 4 colors: cA0 = c3 bv, cA1 (v's matched color), cB0 = c3 bu1, cB1 = cu1!
  set cA0 : Fin 4 := c3 ⟨bv, hbv_3⟩
  set cB0 : Fin 4 := c3 ⟨bu1, hbu1_3⟩
  set cB1 : Fin 4 := cu1
  -- Show Cfree u1 = {cA0, cA1} and Cfree v = {cB0, cB1}!
  have hcA0_nCfv : cA0 ∉ Cfree v := fun h =>
    (mem_sdiff.mp (mem_filter.mp h).2.1).2 (mem_biUnion.mpr ⟨⟨bv, hbv_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv_bv⟩)
  have hcA0_A1 : cA0 ≠ cA1 := fun h =>
    (mem_sdiff.mp (hV.2.2.2.1 cA1 {v, zv} hzv_M (mem_insert_self v {zv}))).2
      (h ▸ mem_biUnion.mpr ⟨⟨bv, hbv_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv_bv⟩)
  have hCfu1_eq : Cfree u1 = {cA0, cA1} := by
    have hsub : ({cA0, cA1} : Finset (Fin 4)) ⊆ Cfree u1 := fun c hc => by
      simp only [mem_insert, mem_singleton] at hc
      have hnotv : c ∉ Cfree v := by rcases hc with rfl | rfl; exact hcA0_nCfv; exact hcA1_nCf
      by_contra hnotu
      exact hnotv (hCv_comp.symm ▸ mem_sdiff.mpr ⟨mem_univ c, hnotu⟩)
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hcA0_A1, hpu1.2.2.2.2])).symm
  have hcB0_nCfu : cB0 ∉ Cfree u1 := fun h =>
    (mem_sdiff.mp (mem_filter.mp h).2.1).2 (mem_biUnion.mpr ⟨⟨bu1, hbu1_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu1_bu1⟩)
  have hcB0_B1 : cB0 ≠ cB1 := fun h =>
    (mem_sdiff.mp (hV.2.2.2.1 cB1 {u1, zu1} hzu1_M (mem_insert_self u1 {zu1}))).2
      (h ▸ mem_biUnion.mpr ⟨⟨bu1, hbu1_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu1_bu1⟩)
  have hCfv_eq : Cfree v = {cB0, cB1} := by
    have hsub : ({cB0, cB1} : Finset (Fin 4)) ⊆ Cfree v := fun c hc => by
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hCv_comp.symm ▸ mem_sdiff.mpr ⟨mem_univ cB0, hcB0_nCfu⟩
      · exact hCv_comp.symm ▸ mem_sdiff.mpr ⟨mem_univ cB1, hcu1_nCf⟩
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hcB0_B1, hpv.2.2.2.2])).symm
  have hc_ne : cA0 ≠ cA1 ∧ cA0 ≠ cB0 ∧ cA0 ≠ cB1 ∧ cA1 ≠ cB0 ∧ cA1 ≠ cB1 ∧ cB0 ≠ cB1 := by
    have hdisj : Disjoint ({cA0, cA1} : Finset (Fin 4)) {cB0, cB1} := by
      rw [← hCfu1_eq, ← hCfv_eq, hCv_comp]; exact disjoint_sdiff
    refine ⟨hcA0_A1, ?_, ?_, ?_, ?_, hcB0_B1⟩
    · intro h
      have h1 : cA0 ∈ ({cA0, cA1} : Finset (Fin 4)) := mem_insert_self _ _
      have h2 : cA0 ∈ ({cB0, cB1} : Finset (Fin 4)) := by rw [h]; exact mem_insert_self _ _
      exact disjoint_left.mp hdisj h1 h2
    · intro h
      have h1 : cA0 ∈ ({cA0, cA1} : Finset (Fin 4)) := mem_insert_self _ _
      have h2 : cA0 ∈ ({cB0, cB1} : Finset (Fin 4)) := by rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
      exact disjoint_left.mp hdisj h1 h2
    · intro h
      have h1 : cA1 ∈ ({cA0, cA1} : Finset (Fin 4)) := mem_insert_of_mem (mem_singleton_self _)
      have h2 : cA1 ∈ ({cB0, cB1} : Finset (Fin 4)) := by rw [h]; exact mem_insert_self _ _
      exact disjoint_left.mp hdisj h1 h2
    · intro h
      have h1 : cA1 ∈ ({cA0, cA1} : Finset (Fin 4)) := mem_insert_of_mem (mem_singleton_self _)
      have h2 : cA1 ∈ ({cB0, cB1} : Finset (Fin 4)) := by rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
      exact disjoint_left.mp hdisj h1 h2
  have h4cols : ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem (by simp [hc_ne.1, hc_ne.2.1, hc_ne.2.2.1]),
      card_insert_of_notMem (by simp [hc_ne.2.2.2.1, hc_ne.2.2.2.2.1]), card_pair hc_ne.2.2.2.2.2]
  -- Precompute free-color memberships to avoid `mem_filter.mp (... ▸ ...)` whnf blowups!
  have hfree_u1_A0 : u1 ∈ Uset (L3 L) c3 cA0 ∧ deg (N cA0) u1 = 0 :=
    (mem_filter.mp (show cA0 ∈ Cfree u1 by rw [hCfu1_eq]; exact mem_insert_self _ _)).2
  have hfree_u1_A1 : u1 ∈ Uset (L3 L) c3 cA1 ∧ deg (N cA1) u1 = 0 :=
    (mem_filter.mp (show cA1 ∈ Cfree u1 by rw [hCfu1_eq]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hfree_u2_A0 : u2 ∈ Uset (L3 L) c3 cA0 ∧ deg (N cA0) u2 = 0 :=
    (mem_filter.mp (show cA0 ∈ Cfree u2 by rw [← hCu12, hCfu1_eq]; exact mem_insert_self _ _)).2
  have hfree_u2_A1 : u2 ∈ Uset (L3 L) c3 cA1 ∧ deg (N cA1) u2 = 0 :=
    (mem_filter.mp (show cA1 ∈ Cfree u2 by rw [← hCu12, hCfu1_eq]; exact mem_insert_of_mem (mem_singleton_self _))).2
  have hfree_v_B0 : v ∈ Uset (L3 L) c3 cB0 ∧ deg (N cB0) v = 0 :=
    (mem_filter.mp (show cB0 ∈ Cfree v by rw [hCfv_eq]; exact mem_insert_self _ _)).2
  have hfree_v_B1 : v ∈ Uset (L3 L) c3 cB1 ∧ deg (N cB1) v = 0 :=
    (mem_filter.mp (show cB1 ∈ Cfree v by rw [hCfv_eq]; exact mem_insert_of_mem (mem_singleton_self _))).2
  -- Notice u1, u2 ∉ bv (since u1, u2 are free in cA0 = c3 bv!) and v ∉ bu1, bu2!
  have hu1_nbv : u1 ∉ bv := fun h =>
    (mem_sdiff.mp hfree_u1_A0.1).2
      (mem_biUnion.mpr ⟨⟨bv, hbv_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, h⟩)
  have hu2_nbv : u2 ∉ bv := fun h =>
    (mem_sdiff.mp hfree_u2_A0.1).2
      (mem_biUnion.mpr ⟨⟨bv, hbv_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, h⟩)
  have hv_nbu1 : v ∉ bu1 := fun h =>
    (mem_sdiff.mp hfree_v_B0.1).2
      (mem_biUnion.mpr ⟨⟨bu1, hbu1_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, h⟩)
  -- Helper: {u1, u2} ∉ Grem L N (since both are free in cA0!)
  have hu12_notG : ({u1, u2} : Block) ∉ Grem L N := fun hG =>
    no_addable_edge_of_min hV hmin hu12 hG (by omega)
      hfree_u1_A0.1 hfree_u2_A0.1 hfree_u1_A0.2 hfree_u2_A0.2
  -- Helper: for any w ∈ {u1, u2, v}, its ONLY matched edge is the one we extracted!
  have hM_uniq : ∀ (w z : Fin 12) (cw : Fin 4), (∑ i : Fin 4, deg (N i) w = 1) →
      ({w, z} : Block) ∈ N cw → ∀ i : Fin 4, ∀ e ∈ N i, w ∈ e → e = {w, z} ∧ i = cw := by
    intro w z cw hh1 heM i e heNi hwe
    have hd1_cw : deg (N cw) w = 1 := (deg_matching_eq_one_iff (hV.2.1 cw) w).mpr ⟨{w, z}, heM, mem_insert_self w {z}⟩
    have hd1_i : deg (N i) w = 1 := (deg_matching_eq_one_iff (hV.2.1 i) w).mpr ⟨e, heNi, hwe⟩
    have hi_eq : i = cw := by
      by_contra hne
      have hge2 : 2 ≤ ∑ j : Fin 4, deg (N j) w := by
        calc 2 = deg (N i) w + deg (N cw) w := by omega
          _ = ∑ j ∈ ({i, cw} : Finset (Fin 4)), deg (N j) w := (sum_pair (f := fun j => deg (N j) w) hne).symm
          _ ≤ ∑ j : Fin 4, deg (N j) w := sum_le_sum_of_subset (subset_univ _)
      omega
    subst hi_eq
    have he_eq : e = {w, z} := by
      by_contra hne
      exact disjoint_left.mp (hV.2.1 i e heNi {w, z} heM hne) hwe (mem_insert_self w {z})
    exact ⟨he_eq, rfl⟩
  -- Key dichotomy: EITHER bu1 = bu2 (Subcase A) OR {u1, u2} ∈ N cB1 (Subcase B)!
  have hAB_dich : bu1 = bu2 ∨ ({u1, u2} : Block) ∈ N cB1 := by
    by_cases heq : bu1 = bu2
    · exact Or.inl heq
    · right
      have hu2_nbu1 : u2 ∉ bu1 := fun h => heq (hbu2_uniq bu1 hbu1_3 h)
      have heE2 : ({u1, u2} : Block) ∈ E2 L := pair_mem_E2_of_not_in_unique_block hsize hcov hu12 hbu1_uniq hu2_nbu1
      have heU : ({u1, u2} : Block) ∈ univ.biUnion N := by
        by_contra hnot; exact hu12_notG (mem_sdiff.mpr ⟨heE2, hnot⟩)
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp heU
      obtain ⟨he_eq, hi_eq⟩ := hM_uniq u1 zu1 cB1 hpu1.2.2.2.1 hzu1_M i {u1, u2} hi (mem_insert_self u1 {u2})
      exact hi_eq ▸ hi
  -- Define Q and S_avail cleanly in BOTH Subcase A and Subcase B!
  let isSubA : Bool := decide (bu1 = bu2)
  let Q : Block := if bu1 = bu2 then Wset L \ (bu1 ∪ bv ∪ {zv}) else Wset L \ (bv ∪ {u1, u2, zv})
  -- Every w ∈ Q is adjacent in G' to (u1 or u2) AND to v!
  have hQ_sub_W : Q ⊆ Wset L := by
    dsimp only [Q]; split_ifs <;> exact sdiff_subset
  have hQ_adj_v : ∀ w ∈ Q, w ≠ v ∧ ({v, w} : Block) ∈ Grem L N := fun w hw => by
    have hwW : w ∈ Wset L := hQ_sub_W hw
    have hnot : w ∉ bv ∧ w ≠ zv := by
      dsimp only [Q] at hw; split_ifs at hw
      · have h := (mem_sdiff.mp hw).2; simp only [mem_union, mem_singleton, not_or] at h; exact ⟨h.1.2, h.2⟩
      · have h := (mem_sdiff.mp hw).2; simp only [mem_union, mem_insert, mem_singleton, not_or] at h; exact ⟨h.1, h.2.2.2⟩
    have hwv : w ≠ v := fun h => hnot.1 (h ▸ hv_bv)
    have hE2 : ({v, w} : Block) ∈ E2 L := pair_mem_E2_of_not_in_unique_block hsize hcov hwv.symm hbv_uniq hnot.1
    refine ⟨hwv, mem_sdiff.mpr ⟨hE2, fun hU => ?_⟩⟩
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
    obtain ⟨he_eq, _⟩ := hM_uniq v zv cA1 hpv.2.2.2.1 hzv_M i {v, w} hi (mem_insert_self v {w})
    have hwin : w ∈ ({v, zv} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self w)
    simp [hwv, hnot.2] at hwin
  -- For BOTH Subcase A and Subcase B, every w ∈ Fin 12 \ (if bu1=bu2 then bu1 else {u1, u2}) is adj in G' to u1 or u2!
  have hall_adj_u12 : ∀ w : Fin 12, (bu1 = bu2 → w ∉ bu1) → (bu1 ≠ bu2 → w ≠ u1 ∧ w ≠ u2) →
      (w ≠ u1 ∧ ({u1, w} : Block) ∈ Grem L N) ∨ (w ≠ u2 ∧ ({u2, w} : Block) ∈ Grem L N) := by
    intro w hA hB
    rcases hAB_dich with heq | hM12
    · -- Subcase A: bu1 = bu2, so cu2 = cB1 and zu1 ≠ zu2!
      have hwn : w ∉ bu1 := hA heq
      have hwu1 : w ≠ u1 := fun h => hwn (h ▸ hu1_bu1)
      have hwu2 : w ≠ u2 := fun h => hwn (h ▸ heq.symm ▸ hu2_bu2)
      have hcu2_eq : cu2 = cB1 := by
        have hnotB0 : cu2 ≠ cB0 := fun h =>
          (mem_sdiff.mp (hV.2.2.2.1 cu2 {u2, zu2} hzu2_M (mem_insert_self u2 {zu2}))).2
            (h ▸ mem_biUnion.mpr ⟨⟨bu1, hbu1_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, heq ▸ hu2_bu2⟩)
        have hnotA : cu2 ∉ ({cA0, cA1} : Finset (Fin 4)) := by rw [← hCfu1_eq, hCu12]; exact hcu2_nCf
        have hm : cu2 ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ cu2
        simp only [mem_insert, mem_singleton, not_or] at hnotA hm
        rcases hm with rfl | rfl | rfl | rfl
        · exact (hnotA.1 rfl).elim
        · exact (hnotA.2 rfl).elim
        · exact (hnotB0 rfl).elim
        · rfl
      have hzu12_ne : zu1 ≠ zu2 := fun hz_eq => by
        have h1 : ({u1, zu1} : Block) ∈ N cB1 := hzu1_M
        have h2 : ({u2, zu1} : Block) ∈ N cB1 := hz_eq ▸ hcu2_eq ▸ hzu2_M
        have hne_e : ({u1, zu1} : Block) ≠ {u2, zu1} := fun h => by
          have hm : u1 ∈ ({u2, zu1} : Block) := h ▸ mem_insert_self u1 {zu1}
          simp [hu12, hzu1_ne.symm] at hm
        exact disjoint_left.mp (hV.2.1 cB1 _ h1 _ h2 hne_e)
          (mem_insert_of_mem (mem_singleton_self zu1)) (mem_insert_of_mem (mem_singleton_self zu1))
      by_cases hwz1 : w = zu1
      · right
        have hE2 : ({u2, w} : Block) ∈ E2 L := pair_mem_E2_of_not_in_unique_block hsize hcov hwu2.symm hbu2_uniq (heq ▸ hwn)
        refine ⟨hwu2, mem_sdiff.mpr ⟨hE2, fun hU => ?_⟩⟩
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
        obtain ⟨he_eq, _⟩ := hM_uniq u2 zu2 cu2 hpu2.2.2.2.1 hzu2_M i {u2, w} hi (mem_insert_self u2 {w})
        have hwin : w ∈ ({u2, zu2} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self w)
        rw [mem_insert, mem_singleton] at hwin
        rcases hwin with h | h
        · exact hwu2 h
        · exact hzu12_ne (hwz1.symm.trans h)
      · left
        have hE2 : ({u1, w} : Block) ∈ E2 L := pair_mem_E2_of_not_in_unique_block hsize hcov hwu1.symm hbu1_uniq hwn
        refine ⟨hwu1, mem_sdiff.mpr ⟨hE2, fun hU => ?_⟩⟩
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
        obtain ⟨he_eq, _⟩ := hM_uniq u1 zu1 cB1 hpu1.2.2.2.1 hzu1_M i {u1, w} hi (mem_insert_self u1 {w})
        have hwin : w ∈ ({u1, zu1} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self w)
        simp [hwu1, hwz1] at hwin
    · -- Subcase B: {u1, u2} ∈ N cB1, so bu1 and bu2 are DISJOINT triples of color cB0!
      have hne_b : bu1 ≠ bu2 := fun h =>
        (mem_sdiff.mp (hV.2.2.2.1 cB1 {u1, u2} hM12 (mem_insert_self u1 {u2}))).2
          (by
            have : c3 ⟨bu1, hbu1_3⟩ = cB0 := rfl
            -- actually {u1, u2} ∈ E2 L contradicts u1, u2 ∈ bu1!
            have hE2 := hV.1 cB1 hM12
            have h2 := hlin bu1 (mem_filter.mp hbu1_3).1 {u1, u2} (mem_filter.mp hE2).1 (fun h' => by
              have hc2 := (mem_filter.mp hE2).2; rw [← h'] at hc2; omega)
            have hsub : ({u1, u2} : Block) ⊆ bu1 ∩ {u1, u2} := fun z hz => by
              have hz' := hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with h1 | h2
              · exact mem_inter.mpr ⟨h1 ▸ hu1_bu1, hz'⟩
              · exact mem_inter.mpr ⟨h2 ▸ h ▸ hu2_bu2, hz'⟩
            have := card_le_card hsub; rw [card_pair hu12] at this; omega)
      have ⟨hwu1, hwu2⟩ := hB hne_b
      have hcbu2_B0 : c3 ⟨bu2, hbu2_3⟩ = cB0 := by
        have hnotB1 : c3 ⟨bu2, hbu2_3⟩ ≠ cB1 := fun h =>
          (mem_sdiff.mp (hV.2.2.2.1 cB1 {u1, u2} hM12 (mem_insert_of_mem (mem_singleton_self u2)))).2
            (h ▸ mem_biUnion.mpr ⟨⟨bu2, hbu2_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu2_bu2⟩)
        have hnotA : c3 ⟨bu2, hbu2_3⟩ ∉ ({cA0, cA1} : Finset (Fin 4)) := fun h => by
          have hCf : c3 ⟨bu2, hbu2_3⟩ ∈ Cfree u2 := hCu12 ▸ hCfu1_eq.symm ▸ h
          exact (mem_sdiff.mp (mem_filter.mp hCf).2.1).2
            (mem_biUnion.mpr ⟨⟨bu2, hbu2_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu2_bu2⟩)
        have hm : c3 ⟨bu2, hbu2_3⟩ ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ _
        simp only [mem_insert, mem_singleton, not_or] at hnotA hm
        rcases hm with h | h | h | h
        · exact (hnotA.1 h).elim
        · exact (hnotA.2 h).elim
        · exact h
        · exact (hnotB1 h).elim
      have hdisj_b12 : Disjoint bu1 bu2 := by
        rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]; intro hint
        exact hc3 ⟨bu1, hbu1_3⟩ ⟨bu2, hbu2_3⟩ (fun h => hne_b (congrArg Subtype.val h)) hint hcbu2_B0.symm
      by_cases hwb1 : w ∈ bu1
      · right
        have hwn2 : w ∉ bu2 := disjoint_left.mp hdisj_b12 hwb1
        have hE2 : ({u2, w} : Block) ∈ E2 L := pair_mem_E2_of_not_in_unique_block hsize hcov hwu2.symm hbu2_uniq hwn2
        refine ⟨hwu2, mem_sdiff.mpr ⟨hE2, fun hU => ?_⟩⟩
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
        obtain ⟨he_eq, _⟩ := hM_uniq u2 u1 cB1 hpu2.2.2.2.1 (by rw [pair_comm]; exact hM12) i {u2, w} hi (mem_insert_self u2 {w})
        have hwin : w ∈ ({u2, u1} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self w)
        simp [hwu2, hwu1] at hwin
      · left
        have hE2 : ({u1, w} : Block) ∈ E2 L := pair_mem_E2_of_not_in_unique_block hsize hcov hwu1.symm hbu1_uniq hwb1
        refine ⟨hwu1, mem_sdiff.mpr ⟨hE2, fun hU => ?_⟩⟩
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
        obtain ⟨he_eq, _⟩ := hM_uniq u1 u2 cB1 hpu1.2.2.2.1 hM12 i {u1, w} hi (mem_insert_self u1 {w})
        have hwin : w ∈ ({u1, u2} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self w)
        simp [hwu1, hwu2] at hwin
  have hQ_adj_u12 : ∀ w ∈ Q, (w ≠ u1 ∧ ({u1, w} : Block) ∈ Grem L N) ∨ (w ≠ u2 ∧ ({u2, w} : Block) ∈ Grem L N) := fun w hw => by
    apply hall_adj_u12 w
    · intro hA; dsimp only [Q] at hw; rw [if_pos hA] at hw
      have h := (mem_sdiff.mp hw).2; simp only [mem_union, mem_singleton, not_or] at h; exact h.1.1
    · intro hB; dsimp only [Q] at hw; rw [if_neg hB] at hw
      have h := (mem_sdiff.mp hw).2; simp only [mem_union, mem_insert, mem_singleton, not_or] at h; exact ⟨h.2.1, h.2.2.1⟩
  -- Every w ∈ Q is NOT free in any of the 4 colors, hence deg_{L3}(w) + h(w) = 4 and deg_{G'}(w) ≤ 6!
  have hQ_props : ∀ w ∈ Q, (∀ c : Fin 4, w ∈ Cset (L3 L) c3 c ∨ deg (N c) w = 1) ∧ deg (Grem L N) w ≤ 6 := by
    intro w hw
    have hnot_free : ∀ c : Fin 4, w ∈ Cset (L3 L) c3 c ∨ deg (N c) w = 1 := fun c => by
      by_contra hno_c; push Not at hno_c
      have hwU : w ∈ Uset (L3 L) c3 c := mem_sdiff.mpr ⟨mem_univ w, hno_c.1⟩
      have hw0 : deg (N c) w = 0 := by have := deg_matching_le_one (hV.2.1 c) w; omega
      have hcm : c ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ c
      simp only [mem_insert, mem_singleton] at hcm
      rcases hcm with rfl | rfl | rfl | rfl
      · rcases hQ_adj_u12 w hw with ⟨hne, hG⟩ | ⟨hne, hG⟩
        · exact no_addable_edge_of_min hV hmin hne.symm hG (by omega) hfree_u1_A0.1 hwU hfree_u1_A0.2 hw0
        · exact no_addable_edge_of_min hV hmin hne.symm hG (by omega) hfree_u2_A0.1 hwU hfree_u2_A0.2 hw0
      · rcases hQ_adj_u12 w hw with ⟨hne, hG⟩ | ⟨hne, hG⟩
        · exact no_addable_edge_of_min hV hmin hne.symm hG (by omega) hfree_u1_A1.1 hwU hfree_u1_A1.2 hw0
        · exact no_addable_edge_of_min hV hmin hne.symm hG (by omega) hfree_u2_A1.1 hwU hfree_u2_A1.2 hw0
      · obtain ⟨hne, hG⟩ := hQ_adj_v w hw
        exact no_addable_edge_of_min hV hmin hne.symm hG (by omega) hfree_v_B0.1 hwU hfree_v_B0.2 hw0
      · obtain ⟨hne, hG⟩ := hQ_adj_v w hw
        exact no_addable_edge_of_min hV hmin hne.symm hG (by omega) hfree_v_B1.1 hwU hfree_v_B1.2 hw0
    have hCf0 : (Cfree w).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro c hc
      have hc' := (mem_filter.mp hc).2
      rcases hnot_free c with hC | h1
      · exact (mem_sdiff.mp hc'.1).2 hC
      · omega
    have hCf_eq := hCfree_card w
    have hpos : 1 ≤ deg (L3 L) w := by
      obtain ⟨b, hb3, hwb⟩ := mem_biUnion.mp (hQ_sub_W hw)
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hwb⟩⟩
    have hle11 := deg_E2_add_two_L3_le_11 hsize hlin hcov w
    have hadd := deg_Grem_add_sum_N hV w
    exact ⟨hnot_free, by omega⟩
  -- For any w ∈ Q, c : Fin 4, and {w, p} ∈ N c:
  -- (1) p ∉ Q, (2) if c ∈ {cA0, cA1} then p ≠ c0 ∧ p ≠ c1, (3) if c ∈ {cB0, cB1} then p ≠ c0 (if zv ≠ c0) ∧ p ≠ c1 (if zv ≠ c1),
  -- (4) if p ∈ Wset L then deg_{G'} p ≥ 7, deg_{L3} p = 1, ∑ deg (N i) p ≤ 2!
  have hc0_adj_u12 : (c0 ≠ u1 ∧ ({u1, c0} : Block) ∈ Grem L N) ∨ (c0 ≠ u2 ∧ ({u2, c0} : Block) ∈ Grem L N) :=
    hall_adj_u12 c0 (fun _ h => hc0W (mem_biUnion.mpr ⟨bu1, hbu1_3, h⟩))
      (fun _ => ⟨fun h => hc0W (h ▸ hu1W), fun h => hc0W (h ▸ hu2W)⟩)
  have hc1_adj_u12 : (c1 ≠ u1 ∧ ({u1, c1} : Block) ∈ Grem L N) ∨ (c1 ≠ u2 ∧ ({u2, c1} : Block) ∈ Grem L N) :=
    hall_adj_u12 c1 (fun _ h => hc1W (mem_biUnion.mpr ⟨bu1, hbu1_3, h⟩))
      (fun _ => ⟨fun h => hc1W (h ▸ hu1W), fun h => hc1W (h ▸ hu2W)⟩)
  have hQ_partner : ∀ w ∈ Q, ∀ c : Fin 4, ∀ p : Fin 12, p ≠ w → ({w, p} : Block) ∈ N c →
      p ∉ Q ∧
      (c = cA0 ∨ c = cA1 → p ≠ c0 ∧ p ≠ c1) ∧
      (c = cB0 ∨ c = cB1 → (zv ≠ c0 → p ≠ c0) ∧ (zv ≠ c1 → p ≠ c1)) ∧
      (p ∈ Wset L → deg (Grem L N) p ≥ 7 ∧ deg (L3 L) p = 1 ∧ ∑ i : Fin 4, deg (N i) p ≤ 2) := by
    intro w hw c p hpw heM
    have hw6 : deg (Grem L N) w ≤ 6 := (hQ_props w hw).2
    have hwc0 : w ≠ c0 := fun h => hc0W (h ▸ hQ_sub_W hw)
    have hnot_c0_A : (c = cA0 ∨ c = cA1) → p ≠ c0 := fun hc hp => by
      subst p
      have hCf_u : (u1 ∈ Uset (L3 L) c3 c ∧ deg (N c) u1 = 0) ∧ (u2 ∈ Uset (L3 L) c3 c ∧ deg (N c) u2 = 0) := by
        rcases hc with h | h <;> rw [h]
        · exact ⟨hfree_u1_A0, hfree_u2_A0⟩
        · exact ⟨hfree_u1_A1, hfree_u2_A1⟩
      rcases hc0_adj_u12 with ⟨hne, hG⟩ | ⟨hne, hG⟩
      · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw hwc0 hG (by rw [pair_comm]; exact heM) (by omega) (by omega)
          hCf_u.1.1 hCf_u.1.2; omega
      · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw hwc0 hG (by rw [pair_comm]; exact heM) (by omega) (by omega)
          hCf_u.2.1 hCf_u.2.2; omega
    have hnot_c1_A : (c = cA0 ∨ c = cA1) → p ≠ c1 := fun hc hp => by
      subst p
      have hCf_u : (u1 ∈ Uset (L3 L) c3 c ∧ deg (N c) u1 = 0) ∧ (u2 ∈ Uset (L3 L) c3 c ∧ deg (N c) u2 = 0) := by
        rcases hc with h | h <;> rw [h]
        · exact ⟨hfree_u1_A0, hfree_u2_A0⟩
        · exact ⟨hfree_u1_A1, hfree_u2_A1⟩
      rcases hc1_adj_u12 with ⟨hne, hG⟩ | ⟨hne, hG⟩
      · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw hwc0 hG (by rw [pair_comm]; exact heM) (by omega) (by omega)
          hCf_u.1.1 hCf_u.1.2; omega
      · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw hwc0 hG (by rw [pair_comm]; exact heM) (by omega) (by omega)
          hCf_u.2.1 hCf_u.2.2; omega
    have hnot_c_B : (c = cB0 ∨ c = cB1) → (zv ≠ c0 → p ≠ c0) ∧ (zv ≠ c1 → p ≠ c1) := fun hc => by
      have hCfv : v ∈ Uset (L3 L) c3 c ∧ deg (N c) v = 0 := by
        rcases hc with h | h <;> rw [h]
        · exact hfree_v_B0
        · exact hfree_v_B1
      refine ⟨fun hne hp => ?_, fun hne hp => ?_⟩
      · subst p
        have hvc0 : v ≠ c0 := fun h => hc0W (h ▸ hvW)
        have hG : ({v, c0} : Block) ∈ Grem L N := by
          refine mem_sdiff.mpr ⟨by rw [pair_comm]; exact pair_mem_E2_of_not_W hsize hcov hvc0.symm hc0W, fun hU => ?_⟩
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
          obtain ⟨he_eq, _⟩ := hM_uniq v zv cA1 hpv.2.2.2.1 hzv_M i {v, c0} hi (mem_insert_self v {c0})
          have hm : c0 ∈ ({v, zv} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self c0)
          simp [hvc0.symm, hne.symm] at hm
        have := swap_partner_deg_ge_of_min hV hmin hvc0 hpw hwc0 hG (by rw [pair_comm]; exact heM) (by omega) (by omega)
          hCfv.1 hCfv.2; omega
      · subst p
        have hvc1 : v ≠ c1 := fun h => hc1W (h ▸ hvW)
        have hG : ({v, c1} : Block) ∈ Grem L N := by
          refine mem_sdiff.mpr ⟨by rw [pair_comm]; exact pair_mem_E2_of_not_W hsize hcov hvc1.symm hc1W, fun hU => ?_⟩
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp hU
          obtain ⟨he_eq, _⟩ := hM_uniq v zv cA1 hpv.2.2.2.1 hzv_M i {v, c1} hi (mem_insert_self v {c1})
          have hm : c1 ∈ ({v, zv} : Block) := he_eq ▸ mem_insert_of_mem (mem_singleton_self c1)
          simp [hvc1.symm, hne.symm] at hm
        have := swap_partner_deg_ge_of_min hV hmin hvc1 hpw hwc0 hG (by rw [pair_comm]; exact heM) (by omega) (by omega)
          hCfv.1 hCfv.2; omega
    have hp_deg7 : p ≠ c0 → 7 ≤ deg (Grem L N) p := fun hpc0 => by
      have hcm : c ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ c
      simp only [mem_insert, mem_singleton] at hcm
      rcases hcm with rfl | rfl | rfl | rfl
      · rcases hQ_adj_u12 w hw with ⟨hne, hG⟩ | ⟨hne, hG⟩
        · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw.symm hpc0 hG heM (by omega) (by omega) hfree_u1_A0.1 hfree_u1_A0.2; omega
        · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw.symm hpc0 hG heM (by omega) (by omega) hfree_u2_A0.1 hfree_u2_A0.2; omega
      · rcases hQ_adj_u12 w hw with ⟨hne, hG⟩ | ⟨hne, hG⟩
        · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw.symm hpc0 hG heM (by omega) (by omega) hfree_u1_A1.1 hfree_u1_A1.2; omega
        · have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw.symm hpc0 hG heM (by omega) (by omega) hfree_u2_A1.1 hfree_u2_A1.2; omega
      · obtain ⟨hne, hG⟩ := hQ_adj_v w hw
        have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw.symm hpc0 hG heM (by omega) (by omega) hfree_v_B0.1 hfree_v_B0.2; omega
      · obtain ⟨hne, hG⟩ := hQ_adj_v w hw
        have := swap_partner_deg_ge_of_min hV hmin hne.symm hpw.symm hpc0 hG heM (by omega) (by omega) hfree_v_B1.1 hfree_v_B1.2; omega
    refine ⟨fun hpQ => by have := hp_deg7 (fun h => hc0W (h ▸ hQ_sub_W hpQ)); have := (hQ_props p hpQ).2; omega,
      fun hc => ⟨hnot_c0_A hc, hnot_c1_A hc⟩, hnot_c_B, fun hpW => ?_⟩
    have h7 := hp_deg7 (fun h => hc0W (h ▸ hpW))
    have hpos : 1 ≤ deg (L3 L) p := by
      obtain ⟨b, hb3, hpb⟩ := mem_biUnion.mp hpW
      exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb3, hpb⟩⟩
    have hle11 := deg_E2_add_two_L3_le_11 hsize hlin hcov p
    have haddp := deg_Grem_add_sum_N hV p
    have hhp1 : 1 ≤ ∑ i : Fin 4, deg (N i) p := by
      calc 1 = deg (N c) p := ((deg_matching_eq_one_iff (hV.2.1 c) p).mpr ⟨{w, p}, heM, mem_insert_of_mem (mem_singleton_self p)⟩).symm
        _ ≤ ∑ i : Fin 4, deg (N i) p := single_le_sum (f := fun i : Fin 4 => deg (N i) p) (fun _ _ => Nat.zero_le _) (mem_univ c)
    exact ⟨h7, by omega, by omega⟩
  -- Define P0_base = (if bu1=bu2 then (bu1 \ {u1, u2}) ∪ (bv \ {v}) else bv \ {v}), P0 = P0_base ∩ {p : ∃ c, ∃ w ∈ Q, {w,p} ∈ N c},
  -- and S_avail = (W \ {u1, u2, v}) \ P0!
  let Wrem : Block := ((Wset L).erase u1).erase u2 |>.erase v
  have hWrem_card : Wrem.card = 7 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hu2v.symm, mem_erase.mpr ⟨hu1v.symm, hvW⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨hu12.symm, hu2W⟩), card_erase_of_mem hu1W, hw10]
  let P0_base : Block := if bu1 = bu2 then (bu1 \ {u1, u2}) ∪ (bv.erase v) else bv.erase v
  let P0 : Block := P0_base.filter fun p => ∃ c : Fin 4, ∃ w ∈ Q, ({w, p} : Block) ∈ N c
  let S_avail : Block := Wrem \ P0
  have hP0_sub_Wrem : P0 ⊆ Wrem := fun p hp => by
    have hp' := (mem_filter.mp hp).1
    dsimp only [P0_base] at hp'
    have hMem_W : p ∈ Wset L ∧ p ≠ u1 ∧ p ≠ u2 ∧ p ≠ v := by
      split_ifs at hp' with hA
      · rcases mem_union.mp hp' with h1 | h2
        · have h1' := mem_sdiff.mp h1
          have hne12 : p ≠ u1 ∧ p ≠ u2 := by simpa [mem_insert, mem_singleton, not_or] using h1'.2
          exact ⟨mem_biUnion.mpr ⟨bu1, hbu1_3, h1'.1⟩, hne12.1, hne12.2, fun h => hv_nbu1 (h ▸ h1'.1)⟩
        · have h2' := mem_erase.mp h2
          exact ⟨mem_biUnion.mpr ⟨bv, hbv_3, h2'.2⟩, fun h => hu1_nbv (h ▸ h2'.2), fun h => hu2_nbv (h ▸ h2'.2), h2'.1⟩
      · have h2' := mem_erase.mp hp'
        exact ⟨mem_biUnion.mpr ⟨bv, hbv_3, h2'.2⟩, fun h => hu1_nbv (h ▸ h2'.2), fun h => hu2_nbv (h ▸ h2'.2), h2'.1⟩
    exact mem_erase.mpr ⟨hMem_W.2.2.2, mem_erase.mpr ⟨hMem_W.2.2.1, mem_erase.mpr ⟨hMem_W.2.1, hMem_W.1⟩⟩⟩
  have hS_avail_card : S_avail.card + P0.card = 7 := by
    rw [← hWrem_card]; exact card_sdiff_add_card_eq_card hP0_sub_Wrem
  have hP0_le3 : P0.card ≤ 3 := by
    have hbase : P0_base.card ≤ 3 := by
      dsimp only [P0_base]; split_ifs with hA
      · have h1 : (bu1 \ {u1, u2}).card = 1 := by
          have hsub : ({u1, u2} : Block) ⊆ bu1 := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hu1_bu1; exact hA ▸ hu2_bu2
          rw [card_sdiff_of_subset hsub, hbu1_c3, card_pair hu12]
        have h2 : (bv.erase v).card = 2 := by rw [card_erase_of_mem hv_bv, hbv_c3]
        exact (card_union_le _ _).trans (by omega)
      · rw [card_erase_of_mem hv_bv, hbv_c3]; omega
    exact (card_le_card (filter_subset _ _)).trans hbase
  -- Every block A ∈ L3 with c3 A ≠ cB0 (or isSubA = true) and (A ∩ Q).Nonempty lies inside S_avail!
  have hb_in_S : ∀ c : Fin 4, (c ≠ cB0 ∨ isSubA = true) →
      ∀ A ∈ (L3 L).attach.filter (fun A => c3 A = c), (A.1 ∩ Q).Nonempty → A.1 ⊆ S_avail := by
    intro c hc A hAf hne w hwA
    have hcA : c3 A = c := (mem_filter.mp hAf).2
    have hA_ne_bv : A.1 ≠ bv := fun h => by
      obtain ⟨q, hq⟩ := hne
      have hqQ := (mem_inter.mp hq).2; have hqbv : q ∈ bv := h ▸ (mem_inter.mp hq).1
      dsimp only [Q] at hqQ; split_ifs at hqQ
      · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_union_right _ hqbv))
      · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ hqbv)
    have hA_ne_bu1 : A.1 ≠ bu1 := fun h => by
      rcases hc with hncB0 | hsubA
      · exact hncB0 (hcA.symm.trans (congrArg c3 (Subtype.ext h)))
      · have hAeq : bu1 = bu2 := of_decide_eq_true hsubA
        obtain ⟨q, hq⟩ := hne
        have hqQ := (mem_inter.mp hq).2; dsimp only [Q] at hqQ; rw [if_pos hAeq] at hqQ
        exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_union_left _ (h ▸ (mem_inter.mp hq).1)))
    have hwW : w ∈ Wset L := mem_biUnion.mpr ⟨A.1, A.2, hwA⟩
    have hwu1 : w ≠ u1 := fun h => hA_ne_bu1 (hbu1_uniq A.1 A.2 (h ▸ hwA))
    have hwu2 : w ≠ u2 := fun h => by
      have hA_eq_bu2 := hbu2_uniq A.1 A.2 (h ▸ hwA)
      rcases hc with hncB0 | hsubA
      · rcases hAB_dich with hAeq | hM12
        · exact hA_ne_bu1 (hA_eq_bu2.trans hAeq.symm)
        · -- In Subcase B, c3 bu2 = cB0!
          have hcbu2 : c3 ⟨bu2, hbu2_3⟩ = cB0 := by
            have hnotB1 : c3 ⟨bu2, hbu2_3⟩ ≠ cB1 := fun h' =>
              (mem_sdiff.mp (hV.2.2.2.1 cB1 {u1, u2} hM12 (mem_insert_of_mem (mem_singleton_self u2)))).2
                (h' ▸ mem_biUnion.mpr ⟨⟨bu2, hbu2_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu2_bu2⟩)
            have hnotA : c3 ⟨bu2, hbu2_3⟩ ∉ ({cA0, cA1} : Finset (Fin 4)) := fun h' => by
              have hmem : c3 ⟨bu2, hbu2_3⟩ ∈ Cfree u2 := by rw [← hCu12, hCfu1_eq]; exact h'
              exact (mem_sdiff.mp (mem_filter.mp hmem).2.1).2
                (mem_biUnion.mpr ⟨⟨bu2, hbu2_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu2_bu2⟩)
            have hm : c3 ⟨bu2, hbu2_3⟩ ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ _
            simp only [mem_insert, mem_singleton, not_or] at hnotA hm
            rcases hm with h' | h' | h' | h'; exact (hnotA.1 h').elim; exact (hnotA.2 h').elim; exact h'; exact (hnotB1 h').elim
          exact hncB0 (hcA.symm.trans ((congrArg c3 (Subtype.ext hA_eq_bu2)).trans hcbu2))
      · exact hA_ne_bu1 (hA_eq_bu2.trans (of_decide_eq_true hsubA).symm)
    have hwv : w ≠ v := fun h => hA_ne_bv (hbv_uniq A.1 A.2 (h ▸ hwA))
    have hw_not_P0 : w ∉ P0 := fun hwP0 => by
      obtain ⟨hw_base, c', q, hqQ, hM'⟩ := mem_filter.mp hwP0
      have hqw : w ≠ q := fun h => by
        subst h
        dsimp only [Q] at hqQ; dsimp only [P0_base] at hw_base
        split_ifs at hqQ hw_base
        · rcases mem_union.mp hw_base with h1 | h2
          · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_union_left _ (mem_sdiff.mp h1).1))
          · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_union_right _ (mem_erase.mp h2).2))
        · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_erase.mp hw_base).2)
      have hd1 := (hQ_partner q hqQ c' w hqw hM').2.2.2 hwW
      -- w already lies in bu1 (if SubA and w ∈ bu1) or bv, and A.1 ≠ bu1, bv ⇒ deg (L3 L) w ≥ 2!
      have hge2 : ∃ b0 ∈ L3 L, w ∈ b0 ∧ b0 ≠ A.1 := by
        dsimp only [P0_base] at hw_base; split_ifs at hw_base
        · rcases mem_union.mp hw_base with h1 | h2
          · exact ⟨bu1, hbu1_3, (mem_sdiff.mp h1).1, hA_ne_bu1.symm⟩
          · exact ⟨bv, hbv_3, (mem_erase.mp h2).2, hA_ne_bv.symm⟩
        · exact ⟨bv, hbv_3, (mem_erase.mp hw_base).2, hA_ne_bv.symm⟩
      obtain ⟨b0, hb0_3, hwb0, hb0ne⟩ := hge2
      have hsub2 : ({b0, A.1} : Space) ⊆ inc (L3 L) w := fun b hb => by
        simp only [mem_insert, mem_singleton] at hb; rcases hb with rfl | rfl
        · exact mem_filter.mpr ⟨hb0_3, hwb0⟩
        · exact mem_filter.mpr ⟨A.2, hwA⟩
      have h2le : 2 ≤ deg (L3 L) w := (card_pair hb0ne).symm ▸ card_le_card hsub2
      omega
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu2, mem_erase.mpr ⟨hwu1, hwW⟩⟩⟩, hw_not_P0⟩
  -- Kill S_avail.card ≤ 4 immediately via hm4 (only possible when bu1 = bu2 and P0.card = 3)!
  have hS_ge5 : 5 ≤ S_avail.card := by
    by_contra hlt5
    have hS4 : S_avail.card ≤ 4 := by omega
    have hP0_3 : P0.card = 3 := by omega
    have hAeq : bu1 = bu2 := by
      by_contra hne
      have hbase2 : P0_base.card = 2 := by dsimp only [P0_base]; rw [if_neg hne, card_erase_of_mem hv_bv, hbv_c3]
      have hP0_le2 : P0.card ≤ P0_base.card := card_le_card (filter_subset _ _); omega
    -- Every b ∈ L3 \ {bu1, bv} lies inside S_avail!
    have hsub_all : (L3 L) \ {bu1, bv} ⊆ (L3 L).filter fun b => b ⊆ S_avail := by
      intro b hb
      have hbL := (mem_sdiff.mp hb).1
      have hne_u1 : b ≠ bu1 := fun h => (mem_sdiff.mp hb).2 (by rw [h]; exact mem_insert_self bu1 {bv})
      have hne_v : b ≠ bv := fun h => (mem_sdiff.mp hb).2 (by rw [h]; exact mem_insert_of_mem (mem_singleton_self bv))
      refine mem_filter.mpr ⟨hbL, fun w hwb => ?_⟩
      have hwW : w ∈ Wset L := mem_biUnion.mpr ⟨b, hbL, hwb⟩
      have hwu1 : w ≠ u1 := fun h => hne_u1 (hbu1_uniq b hbL (h ▸ hwb))
      have hwu2 : w ≠ u2 := fun h => hne_u1 ((hbu2_uniq b hbL (h ▸ hwb)).trans hAeq.symm)
      have hwv : w ≠ v := fun h => hne_v (hbv_uniq b hbL (h ▸ hwb))
      have hw_nP0 : w ∉ P0 := fun hwP0 => by
        obtain ⟨hw_base, c', q, hqQ, hM'⟩ := mem_filter.mp hwP0
        have hqw : w ≠ q := fun h => by
          subst h; dsimp only [Q] at hqQ; dsimp only [P0_base] at hw_base
          rw [if_pos hAeq] at hqQ hw_base
          rcases mem_union.mp hw_base with h1 | h2
          · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_union_left _ (mem_sdiff.mp h1).1))
          · exact (mem_sdiff.mp hqQ).2 (mem_union_left _ (mem_union_right _ (mem_erase.mp h2).2))
        have hd1 := (hQ_partner q hqQ c' w hqw hM').2.2.2 hwW
        dsimp only [P0_base] at hw_base; rw [if_pos hAeq] at hw_base
        have hex : ∃ b0 ∈ L3 L, w ∈ b0 ∧ b0 ≠ b := by
          rcases mem_union.mp hw_base with h1 | h2
          · exact ⟨bu1, hbu1_3, (mem_sdiff.mp h1).1, hne_u1.symm⟩
          · exact ⟨bv, hbv_3, (mem_erase.mp h2).2, hne_v.symm⟩
        obtain ⟨b0, hb0_3, hwb0, hb0ne⟩ := hex
        have h2le : 2 ≤ deg (L3 L) w := (card_pair hb0ne).symm ▸ card_le_card (fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl
          exact mem_filter.mpr ⟨hb0_3, hwb0⟩; exact mem_filter.mpr ⟨hbL, hwb⟩)
        omega
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu2, mem_erase.mpr ⟨hwu1, hwW⟩⟩⟩, hw_nP0⟩
    have hle1 := (card_le_card hsub_all).trans (blocks_in_set_le_1_of_card_le_4 hlin hS4)
    have hdiff := card_sdiff_add_card_inter (L3 L) {bu1, bv}
    have hinter_le2 : ((L3 L) ∩ {bu1, bv}).card ≤ 2 := (card_le_card inter_subset_right).trans (card_le_two)
    omega
  -- Verify Q ⊆ S_avail and 3 ≤ Q.card ≤ 5!
  have hQ_sub_S : Q ⊆ S_avail := fun w hw => by
    have hwW := hQ_sub_W hw
    have hnot : w ≠ u1 ∧ w ≠ u2 ∧ w ≠ v ∧ w ∉ P0_base := by
      dsimp only [Q, P0_base] at hw ⊢
      split_ifs at hw ⊢ with hA
      · have h := (mem_sdiff.mp hw).2; simp only [mem_union, mem_singleton, not_or] at h
        refine ⟨fun he => h.1.1 (he ▸ hu1_bu1), fun he => h.1.1 (he ▸ hA ▸ hu2_bu2),
          fun he => h.1.2 (he ▸ hv_bv), fun hp => ?_⟩
        rcases mem_union.mp hp with h1 | h2
        · exact h.1.1 (mem_sdiff.mp h1).1
        · exact h.1.2 (mem_erase.mp h2).2
      · have h := (mem_sdiff.mp hw).2; simp only [mem_union, mem_insert, mem_singleton, not_or] at h
        exact ⟨h.2.1, h.2.2.1, fun he => h.1 (he ▸ hv_bv), fun hp => h.1 (mem_erase.mp hp).2⟩
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hnot.2.2.1, mem_erase.mpr ⟨hnot.2.1, mem_erase.mpr ⟨hnot.1, hwW⟩⟩⟩,
      fun hp => hnot.2.2.2 (mem_filter.mp hp).1⟩
  have hQ_card_bounds : (bu1 = bu2 → 3 ≤ Q.card ∧ Q.card ≤ 5) ∧ (bu1 ≠ bu2 → 4 ≤ Q.card ∧ Q.card ≤ 5) := by
    have hbv_sub_W : bv ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bv, hbv_3, hz⟩
    have hbu1_sub_W : bu1 ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bu1, hbu1_3, hz⟩
    constructor
    · intro hA; dsimp only [Q]; rw [if_pos hA]
      have h1 : (bu1 ∪ bv).card ≤ 6 := (card_union_le _ _).trans (by rw [hbu1_c3, hbv_c3])
      have h2 : 5 ≤ (bu1 ∪ bv).card := by
        have hu := card_inter_add_card_union bu1 bv
        have hne : bu1 ≠ bv := fun h => hu1_nbv (h ▸ hu1_bu1)
        have hi := hlin bu1 (mem_filter.mp hbu1_3).1 bv (mem_filter.mp hbv_3).1 hne
        omega
      have h3 : (bu1 ∪ bv ∪ {zv}).card ≤ 7 := (card_union_le _ _).trans (by simp; omega)
      have h4 : 5 ≤ ((Wset L) ∩ (bu1 ∪ bv ∪ {zv})).card :=
        h2.trans (card_le_card (subset_inter (union_subset hbu1_sub_W hbv_sub_W) subset_union_left))
      have h5 : ((Wset L) ∩ (bu1 ∪ bv ∪ {zv})).card ≤ 7 := (card_le_card inter_subset_right).trans h3
      have hs := card_sdiff_add_card_inter (Wset L) (bu1 ∪ bv ∪ {zv})
      omega
    · intro hB; dsimp only [Q]; rw [if_neg hB]
      have h5 : (bv ∪ {u1, u2}).card = 5 := by
        have hd : Disjoint bv {u1, u2} := by
          rw [disjoint_right]; intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl; exact hu1_nbv; exact hu2_nbv
        rw [card_union_of_disjoint hd, hbv_c3, card_pair hu12]
      have hsub5 : bv ∪ {u1, u2} ⊆ (Wset L) ∩ (bv ∪ {u1, u2, zv}) := by
        intro z hz; refine mem_inter.mpr ⟨?_, ?_⟩
        · rcases mem_union.mp hz with h1 | h2
          · exact hbv_sub_W h1
          · simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl; exact hu1W; exact hu2W
        · rcases mem_union.mp hz with h1 | h2
          · exact mem_union_left _ h1
          · simp only [mem_insert, mem_singleton] at h2; rcases h2 with rfl | rfl <;> simp
      have hle6 : (bv ∪ {u1, u2, zv}).card ≤ 6 := by
        have : bv ∪ {u1, u2, zv} = (bv ∪ {u1, u2}) ∪ {zv} := by
          ext z; simp only [mem_union, mem_insert, mem_singleton]
          exact ⟨fun h => by rcases h with h1 | h2 | h3 | h4; exact Or.inl (Or.inl h1); exact Or.inl (Or.inr (Or.inl h2)); exact Or.inl (Or.inr (Or.inr h3)); exact Or.inr h4,
                 fun h => by rcases h with (h1 | h2 | h3) | h4; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)); exact Or.inr (Or.inr (Or.inr h4))⟩
        rw [this]; exact (card_union_le _ _).trans (by rw [h5]; simp)
      have hge5 := h5 ▸ card_le_card hsub5
      have hle6' : ((Wset L) ∩ (bv ∪ {u1, u2, zv})).card ≤ 6 := (card_le_card inter_subset_right).trans hle6
      have hs := card_sdiff_add_card_inter (Wset L) (bv ∪ {u1, u2, zv})
      omega
  have hQ_35 : 3 ≤ Q.card ∧ Q.card ≤ 5 := by
    by_cases hA : bu1 = bu2
    · exact hQ_card_bounds.1 hA
    · have := hQ_card_bounds.2 hA; omega
  -- 1-block bounds on cA0 (and cB0 when SubA) and kB0 ≤ 4 when SubB:
  have h1blk_A0 : (((L3 L).attach.filter fun A => c3 A = cA0).filter fun A => (A.1 ∩ Q).Nonempty).card ≤ 1 := by
    have hbv_in : ⟨bv, hbv_3⟩ ∈ (L3 L).attach.filter (fun A => c3 A = cA0) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
    have hbv_not : ⟨bv, hbv_3⟩ ∉ ((L3 L).attach.filter fun A => c3 A = cA0).filter (fun A => (A.1 ∩ Q).Nonempty) := by
      intro h; obtain ⟨w, hw⟩ := (mem_filter.mp h).2
      have hwQ := (mem_inter.mp hw).2; dsimp only [Q] at hwQ; split_ifs at hwQ
      · exact (mem_sdiff.mp hwQ).2 (mem_union_left _ (mem_union_right _ (mem_inter.mp hw).1))
      · exact (mem_sdiff.mp hwQ).2 (mem_union_left _ (mem_inter.mp hw).1)
    have hsub : ((L3 L).attach.filter fun A => c3 A = cA0).filter (fun A => (A.1 ∩ Q).Nonempty) ⊆
        ((L3 L).attach.filter fun A => c3 A = cA0).erase ⟨bv, hbv_3⟩ :=
      fun A hA => mem_erase.mpr ⟨fun h => hbv_not (h ▸ hA), (mem_filter.mp hA).1⟩
    have := card_le_card hsub; rw [card_erase_of_mem hbv_in] at this; have := hFc_le2 cA0; omega
  have h1blk_B0 : isSubA = true → (((L3 L).attach.filter fun A => c3 A = cB0).filter fun A => (A.1 ∩ Q).Nonempty).card ≤ 1 := fun hsubA => by
    have hAeq : bu1 = bu2 := of_decide_eq_true hsubA
    have hbu1_in : ⟨bu1, hbu1_3⟩ ∈ (L3 L).attach.filter (fun A => c3 A = cB0) := mem_filter.mpr ⟨mem_attach _ _, rfl⟩
    have hbu1_not : ⟨bu1, hbu1_3⟩ ∉ ((L3 L).attach.filter fun A => c3 A = cB0).filter (fun A => (A.1 ∩ Q).Nonempty) := by
      intro h; obtain ⟨w, hw⟩ := (mem_filter.mp h).2
      have hwQ := (mem_inter.mp hw).2; dsimp only [Q] at hwQ; rw [if_pos hAeq] at hwQ
      exact (mem_sdiff.mp hwQ).2 (mem_union_left _ (mem_union_left _ (mem_inter.mp hw).1))
    have hsub : ((L3 L).attach.filter fun A => c3 A = cB0).filter (fun A => (A.1 ∩ Q).Nonempty) ⊆
        ((L3 L).attach.filter fun A => c3 A = cB0).erase ⟨bu1, hbu1_3⟩ :=
      fun A hA => mem_erase.mpr ⟨fun h => hbu1_not (h ▸ hA), (mem_filter.mp hA).1⟩
    have := card_le_card hsub; rw [card_erase_of_mem hbu1_in] at this; have := hFc_le2 cB0; omega
  have hkB0_le4 : isSubA = false → (Q ∩ Cset (L3 L) c3 cB0).card ≤ 4 := fun hsubB => by
    have hne : bu1 ≠ bu2 := of_decide_eq_false hsubB
    have hM12 : ({u1, u2} : Block) ∈ N cB1 := hAB_dich.resolve_left hne
    have hcbu2 : c3 ⟨bu2, hbu2_3⟩ = cB0 := by
      have hnotB1 : c3 ⟨bu2, hbu2_3⟩ ≠ cB1 := fun h' =>
        (mem_sdiff.mp (hV.2.2.2.1 cB1 {u1, u2} hM12 (mem_insert_of_mem (mem_singleton_self u2)))).2
          (h' ▸ mem_biUnion.mpr ⟨⟨bu2, hbu2_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu2_bu2⟩)
      have hnotA : c3 ⟨bu2, hbu2_3⟩ ∉ ({cA0, cA1} : Finset (Fin 4)) := fun h' => by
        have hmem : c3 ⟨bu2, hbu2_3⟩ ∈ Cfree u2 := by rw [← hCu12, hCfu1_eq]; exact h'
        exact (mem_sdiff.mp (mem_filter.mp hmem).2.1).2
          (mem_biUnion.mpr ⟨⟨bu2, hbu2_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hu2_bu2⟩)
      have hm : c3 ⟨bu2, hbu2_3⟩ ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ _
      simp only [mem_insert, mem_singleton, not_or] at hnotA hm
      rcases hm with h' | h' | h' | h'; exact (hnotA.1 h').elim; exact (hnotA.2 h').elim; exact h'; exact (hnotB1 h').elim
    have hpair_ne : (⟨bu1, hbu1_3⟩ : ↑(L3 L)) ≠ ⟨bu2, hbu2_3⟩ := fun h => hne (congrArg Subtype.val h)
    have hF_eq : (L3 L).attach.filter (fun A => c3 A = cB0) = {⟨bu1, hbu1_3⟩, ⟨bu2, hbu2_3⟩} :=
      (eq_of_subset_of_card_le (fun A hA => by
        simp only [mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl
        · exact mem_filter.mpr ⟨mem_attach _ _, rfl⟩
        · exact mem_filter.mpr ⟨mem_attach _ _, hcbu2⟩) (by rw [card_pair hpair_ne]; exact hFc_le2 cB0)).symm
    have hsub : Q ∩ Cset (L3 L) c3 cB0 ⊆ (bu1.erase u1) ∪ (bu2.erase u2) := fun w hw => by
      have hwQ := (mem_inter.mp hw).1; dsimp only [Q] at hwQ; rw [if_neg hne] at hwQ
      have hne12 : w ≠ u1 ∧ w ≠ u2 := by
        have h := (mem_sdiff.mp hwQ).2; simp only [mem_union, mem_insert, mem_singleton, not_or] at h; exact ⟨h.2.1, h.2.2.1⟩
      obtain ⟨A, hAf, hwA⟩ := mem_biUnion.mp (mem_inter.mp hw).2
      rw [hF_eq, mem_insert, mem_singleton] at hAf
      rcases hAf with rfl | rfl
      · exact mem_union_left _ (mem_erase.mpr ⟨hne12.1, hwA⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hne12.2, hwA⟩)
    calc (Q ∩ Cset (L3 L) c3 cB0).card ≤ ((bu1.erase u1) ∪ (bu2.erase u2)).card := card_le_card hsub
      _ ≤ (bu1.erase u1).card + (bu2.erase u2).card := card_union_le _ _
      _ = 4 := by rw [card_erase_of_mem hu1_bu1, card_erase_of_mem hu2_bu2, hbu1_c3, hbu2_c3]
  -- Count matched edges incident to Q across the 4 colors!
  let mQ : Fin 4 → ℕ := fun c => (Q.filter fun w => deg (N c) w = 1).card
  have hkm_eq : ∀ c : Fin 4, (Q ∩ Cset (L3 L) c3 c).card + mQ c = Q.card := fun c => by
    have hdisj : Disjoint (Q ∩ Cset (L3 L) c3 c) (Q.filter fun w => deg (N c) w = 1) := by
      rw [disjoint_left]; intro w h1 h2
      obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 c) w).mp (mem_filter.mp h2).2
      exact (mem_sdiff.mp (hV.2.2.2.1 c e heM hwe)).2 (mem_inter.mp h1).2
    have hun : (Q ∩ Cset (L3 L) c3 c) ∪ (Q.filter fun w => deg (N c) w = 1) = Q := by
      ext w; simp only [mem_union, mem_inter, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw; rcases (hQ_props w hw).1 c with hC | h1; exact Or.inl ⟨hw, hC⟩; exact Or.inr ⟨hw, h1⟩
    rw [← card_union_of_disjoint hdisj, hun]
  -- Every (c, w) with w ∈ Q, deg (N c) w = 1 maps to a unique matched partner p(c, w) ∈ P0 ∪ {zv} ∪ (if SubA then {u1, u2} else ∅)!
  -- Specifically:
  --   * in cA0: partner ∈ P0 ∪ ({zv} ∩ W)
  --   * in cA1: partner ∈ P0
  --   * in cB0: partner ∈ P0 ∪ {zv}
  --   * in cB1: partner ∈ P0 ∪ {zv} ∪ (if SubA then {u1, u2} else ∅)
  -- And total edges from Q to P0 across all 4 colors ≤ 2 * P0.card!
  -- Total edges from Q to zv: ≤ 1 if zv ∈ W (since {v, zv} ∈ N cA1 already uses 1 of h(zv) ≤ 2!), else ≤ 2 (only in cB0, cB1)!
  -- Total edges from Q to {u1, u2}: ≤ 2 if SubA (only in cB1), else 0!
  have hmQ_bounds :
      (mQ cA0 ≤ P0.card + (if zv ∈ Wset L then 1 else 0)) ∧
      (mQ cA1 ≤ P0.card) ∧
      (mQ cA0 + mQ cB0 ≤ 2 * P0.card + (if zv ∈ Wset L then 1 else 2)) ∧
      (mQ cA0 + mQ cA1 + mQ cB0 + mQ cB1 ≤
        2 * P0.card + (if zv ∈ Wset L then 1 else 2) + (if bu1 = bu2 then 2 else 0)) := by
    -- Extract partner for every (c, w) ∈ Mpairs = {(c, w) ∈ univ ×ˢ Q : deg (N c) w = 1}!
    let Mpairs := (univ ×ˢ Q).filter fun p : Fin 4 × Fin 12 => deg (N p.1) p.2 = 1
    have hMpairs_card : Mpairs.card = mQ cA0 + mQ cA1 + mQ cB0 + mQ cB1 := by
      have h1 : Mpairs = univ.biUnion (fun c : Fin 4 => (Q.filter fun w => deg (N c) w = 1).image fun w => (c, w)) := by
        ext ⟨c, w⟩; simp only [Mpairs, mem_filter, mem_product, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hw, h1⟩; exact ⟨c, w, ⟨hw, h1⟩, rfl, rfl⟩
        · rintro ⟨c', w', ⟨hw, h1⟩, rfl, rfl⟩; exact ⟨hw, h1⟩
      rw [h1, card_biUnion]
      · have h2 : ∑ c : Fin 4, ((Q.filter fun w => deg (N c) w = 1).image fun w => (c, w)).card = ∑ c : Fin 4, mQ c :=
          sum_congr rfl fun c _ => card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
        rw [h2, ← h4cols, sum_insert (by simp [hc_ne.1, hc_ne.2.1, hc_ne.2.2.1]),
          sum_insert (by simp [hc_ne.2.2.2.1, hc_ne.2.2.2.2.1]), sum_pair hc_ne.2.2.2.2.2]; omega
      · intro a _ b _ hab; rw [Function.onFun, disjoint_left]; intro p h1 h2
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, h2'⟩ := mem_image.mp h2
        exact hab (Prod.mk.inj h2').1.symm
    have hpick_p : ∀ q ∈ Mpairs, ∃ p : Fin 12, p ≠ q.2 ∧ ({q.2, p} : Block) ∈ N q.1 := fun q hq => by
      obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 q.1) q.2).mp (mem_filter.mp hq).2
      obtain ⟨p, hpw, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 q.1 heM)).2 hwe
      exact ⟨p, hpw, heM⟩
    choose fp hfp_ne hfp_M using hpick_p
    -- Classify fp q hq for every q ∈ Mpairs!
    have hfp_class : ∀ q (hq : q ∈ Mpairs),
        fp q hq ∈ P0 ∨
        (fp q hq = zv ∧ q.1 ≠ cA1 ∧ (q.1 = cA0 → zv ∈ Wset L)) ∨
        (bu1 = bu2 ∧ (fp q hq = u1 ∨ fp q hq = u2) ∧ q.1 = cB1) := by
      intro q hq
      have hqW := (mem_product.mp (mem_filter.mp hq).1).2
      set p := fp q hq
      have hpr := hQ_partner q.2 hqW q.1 p (hfp_ne q hq) (hfp_M q hq)
      -- First check p = zv:
      by_cases hpz : p = zv
      · right; left
        refine ⟨hpz, fun hA1 => ?_, fun hA0 => ?_⟩
        · have h1 : ({q.2, zv} : Block) ∈ N cA1 := hpz ▸ hA1 ▸ hfp_M q hq
          have hne_e : ({q.2, zv} : Block) ≠ {v, zv} := fun h => by
            have hm : q.2 ∈ ({v, zv} : Block) := h ▸ mem_insert_self q.2 _
            have hqz : q.2 ≠ zv := fun he => (hfp_ne q hq) (hpz.trans he.symm)
            rw [mem_insert, mem_singleton] at hm
            rcases hm with h' | h'
            · exact (hQ_adj_v q.2 hqW).1 h'
            · exact hqz h'
          exact disjoint_left.mp (hV.2.1 cA1 _ h1 _ hzv_M hne_e)
            (mem_insert_of_mem (mem_singleton_self zv)) (mem_insert_of_mem (mem_singleton_self zv))
        · by_contra hnotW
          have hzin : zv ∈ ({c0, c1} : Block) := hnotW_eq ▸ mem_sdiff.mpr ⟨mem_univ zv, hnotW⟩
          simp only [mem_insert, mem_singleton] at hzin
          rcases hzin with hz0 | hz1
          · exact (hpr.2.1 (Or.inl hA0)).1 (hpz.trans hz0)
          · exact (hpr.2.1 (Or.inl hA0)).2 (hpz.trans hz1)
      -- Next check p ∈ Wset L (must hold, since p ≠ zv, c0, c1!):
      have hpW : p ∈ Wset L := by
        by_contra hnotW
        have hpin : p ∈ ({c0, c1} : Block) := hnotW_eq ▸ mem_sdiff.mpr ⟨mem_univ p, hnotW⟩
        have hcm : q.1 ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ q.1
        simp only [mem_insert, mem_singleton] at hpin hcm
        rcases hpin with rfl | rfl <;> rcases hcm with h | h | h | h
        · exact (hpr.2.1 (Or.inl h)).1 rfl
        · exact (hpr.2.1 (Or.inr h)).1 rfl
        · exact (hpr.2.2.1 (Or.inl h)).1 (Ne.symm hpz) rfl
        · exact (hpr.2.2.1 (Or.inr h)).1 (Ne.symm hpz) rfl
        · exact (hpr.2.1 (Or.inl h)).2 rfl
        · exact (hpr.2.1 (Or.inr h)).2 rfl
        · exact (hpr.2.2.1 (Or.inl h)).2 (Ne.symm hpz) rfl
        · exact (hpr.2.2.1 (Or.inr h)).2 (Ne.symm hpz) rfl
      -- Next check p = v (impossible: v's only matched edge is {v, zv} in cA1, and q.2 ≠ zv!):
      have hpv_ne : p ≠ v := fun hpv' => by
        obtain ⟨he_eq, _⟩ := hM_uniq v zv cA1 hpv.2.2.2.1 hzv_M q.1 {q.2, p} (hfp_M q hq) (hpv' ▸ mem_insert_of_mem (mem_singleton_self p))
        have hqin : q.2 ∈ ({v, zv} : Block) := he_eq ▸ mem_insert_self q.2 _
        have hqz : q.2 ≠ zv := fun h => by
          dsimp only [Q] at hqW; split_ifs at hqW
          · exact (mem_sdiff.mp hqW).2 (mem_union_right _ (mem_singleton.mpr h))
          · exact (mem_sdiff.mp hqW).2 (mem_union_right _ (by simp [h]))
        simp [(hQ_adj_v q.2 hqW).1, hqz] at hqin
      -- Check p = u1 or p = u2:
      by_cases hpu12 : p = u1 ∨ p = u2
      · right; right
        have hAeq : bu1 = bu2 := by
          by_contra hB
          have hM12 : ({u1, u2} : Block) ∈ N cB1 := hAB_dich.resolve_left hB
          rcases hpu12 with hp1 | hp2
          · obtain ⟨he_eq, _⟩ := hM_uniq u1 u2 cB1 hpu1.2.2.2.1 hM12 q.1 {q.2, u1} (hp1 ▸ hfp_M q hq) (mem_insert_of_mem (mem_singleton_self u1))
            have hqin : q.2 ∈ ({u1, u2} : Block) := he_eq ▸ mem_insert_self q.2 _
            dsimp only [Q] at hqW; rw [if_neg hB] at hqW
            simp only [mem_insert, mem_singleton] at hqin
            rcases hqin with h | h <;> exact (mem_sdiff.mp hqW).2 (mem_union_right _ (by simp [h]))
          · obtain ⟨he_eq, _⟩ := hM_uniq u2 u1 cB1 hpu2.2.2.2.1 (by rw [pair_comm]; exact hM12) q.1 {q.2, u2} (hp2 ▸ hfp_M q hq) (mem_insert_of_mem (mem_singleton_self u2))
            have hqin : q.2 ∈ ({u2, u1} : Block) := he_eq ▸ mem_insert_self q.2 _
            dsimp only [Q] at hqW; rw [if_neg hB] at hqW
            simp only [mem_insert, mem_singleton] at hqin
            rcases hqin with h | h <;> exact (mem_sdiff.mp hqW).2 (mem_union_right _ (by simp [h]))
        have hq1_B1 : q.1 = cB1 := by
          rcases hpu12 with hp1 | hp2
          · exact (hM_uniq u1 zu1 cB1 hpu1.2.2.2.1 hzu1_M q.1 {q.2, u1} (hp1 ▸ hfp_M q hq) (mem_insert_of_mem (mem_singleton_self u1))).2
          · have hcu2_eq : cu2 = cB1 := by
              have hnotB0 : cu2 ≠ cB0 := fun h =>
                (mem_sdiff.mp (hV.2.2.2.1 cu2 {u2, zu2} hzu2_M (mem_insert_self u2 {zu2}))).2
                  (h ▸ mem_biUnion.mpr ⟨⟨bu1, hbu1_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hAeq ▸ hu2_bu2⟩)
              have hnotA : cu2 ∉ ({cA0, cA1} : Finset (Fin 4)) := by rw [← hCfu1_eq, hCu12]; exact hcu2_nCf
              have hm : cu2 ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ cu2
              simp only [mem_insert, mem_singleton, not_or] at hnotA hm
              rcases hm with rfl | rfl | rfl | rfl; exact (hnotA.1 rfl).elim; exact (hnotA.2 rfl).elim; exact (hnotB0 rfl).elim; rfl
            exact (hM_uniq u2 zu2 cu2 hpu2.2.2.2.1 hzu2_M q.1 {q.2, u2} (hp2 ▸ hfp_M q hq) (mem_insert_of_mem (mem_singleton_self u2))).2.trans hcu2_eq
        exact ⟨hAeq, hpu12, hq1_B1⟩
      -- Otherwise p ∈ W \ Q, p ≠ v, u1, u2, zv ⇒ p ∈ P0_base, hence p ∈ P0!
      left
      refine mem_filter.mpr ⟨?_, q.1, q.2, hqW, hfp_M q hq⟩
      have hp_nQ : p ∉ Q := hpr.1
      dsimp only [Q] at hp_nQ; dsimp only [P0_base]
      split_ifs at hp_nQ ⊢ with hA
      · have hm : p ∈ bu1 ∪ bv ∪ {zv} := by by_contra h; exact hp_nQ (mem_sdiff.mpr ⟨hpW, h⟩)
        simp only [mem_union, mem_singleton] at hm
        rcases hm with (h1 | h2) | h3
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, by simp [hpu12]⟩)
        · exact mem_union_right _ (mem_erase.mpr ⟨hpv_ne, h2⟩)
        · exact (hpz h3).elim
      · have hm : p ∈ bv ∪ {u1, u2, zv} := by by_contra h; exact hp_nQ (mem_sdiff.mpr ⟨hpW, h⟩)
        simp only [mem_union, mem_insert, mem_singleton] at hm
        rcases hm with h1 | h2 | h3 | h4
        · exact mem_erase.mpr ⟨hpv_ne, h1⟩
        · exact (hpu12 (Or.inl h2)).elim
        · exact (hpu12 (Or.inr h3)).elim
        · exact (hpz h4).elim
    -- Now partition Mpairs.attach by where fp maps!
    let MP_P0 := Mpairs.attach.filter fun q => fp q.1 q.2 ∈ P0
    let MP_zv := Mpairs.attach.filter fun q => fp q.1 q.2 = zv ∧ q.1.1 ≠ cA1 ∧ (q.1.1 = cA0 → zv ∈ Wset L)
    let MP_u := Mpairs.attach.filter fun q => bu1 = bu2 ∧ (fp q.1 q.2 = u1 ∨ fp q.1 q.2 = u2) ∧ q.1.1 = cB1
    have hMP_P0_le : MP_P0.card ≤ 2 * P0.card := by
      have hsub : MP_P0.image (fun q => (q.1.1, fp q.1 q.2)) ⊆
          P0.biUnion (fun p => (univ.filter fun c : Fin 4 => deg (N c) p = 1).image fun c => (c, p)) := by
        intro x hx; obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
        refine mem_biUnion.mpr ⟨fp q.1 q.2, (mem_filter.mp hq).2,
          mem_image.mpr ⟨q.1.1, mem_filter.mpr ⟨mem_univ _, (deg_matching_eq_one_iff (hV.2.1 q.1.1) (fp q.1 q.2)).mpr
            ⟨{q.1.2, fp q.1 q.2}, hfp_M q.1 q.2, mem_insert_of_mem (mem_singleton_self _)⟩⟩, rfl⟩⟩
      have hinj : Set.InjOn (fun q : ↑Mpairs => (q.1.1, fp q.1 q.2)) ↑MP_P0 := by
        intro q1 _ q2 _ heq
        have hc_eq : q1.1.1 = q2.1.1 := (Prod.mk.inj heq).1
        have hp_eq : fp q1.1 q1.2 = fp q2.1 q2.2 := (Prod.mk.inj heq).2
        have hM2' : ({q2.1.2, fp q1.1 q1.2} : Block) ∈ N q1.1.1 := hp_eq ▸ hc_eq ▸ hfp_M q2.1 q2.2
        have he_eq : ({q1.1.2, fp q1.1 q1.2} : Block) = {q2.1.2, fp q1.1 q1.2} := by
          by_contra hne
          exact disjoint_left.mp (hV.2.1 q1.1.1 _ (hfp_M q1.1 q1.2) _ hM2' hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        have hw_in : q1.1.2 ∈ ({q2.1.2, fp q1.1 q1.2} : Block) := he_eq ▸ mem_insert_self q1.1.2 _
        simp only [mem_insert, mem_singleton] at hw_in
        have hw_eq : q1.1.2 = q2.1.2 := hw_in.resolve_right (hfp_ne q1.1 q1.2).symm
        exact Subtype.ext (Prod.ext hc_eq hw_eq)
      calc MP_P0.card = (MP_P0.image (fun q => (q.1.1, fp q.1 q.2))).card := (card_image_of_injOn hinj).symm
        _ ≤ (P0.biUnion (fun p => (univ.filter fun c : Fin 4 => deg (N c) p = 1).image fun c => (c, p))).card := card_le_card hsub
        _ ≤ ∑ p ∈ P0, ((univ.filter fun c : Fin 4 => deg (N c) p = 1).image fun c => (c, p)).card := card_biUnion_le
        _ ≤ ∑ p ∈ P0, (univ.filter fun c : Fin 4 => deg (N c) p = 1).card := sum_le_sum fun p _ => card_image_le
        _ ≤ ∑ _p ∈ P0, 2 := sum_le_sum fun p hp => by
            obtain ⟨hp_base, c', w', hw'Q, hM'⟩ := mem_filter.mp hp
            have hpW : p ∈ Wset L := by
              have := hP0_sub_Wrem hp
              exact (mem_erase.mp (mem_erase.mp (mem_erase.mp this).2).2).2
            have hwp : p ≠ w' := fun h => by
              subst h; dsimp only [Q] at hw'Q; dsimp only [P0_base] at hp_base
              split_ifs at hw'Q hp_base
              · rcases mem_union.mp hp_base with h1 | h2
                exact (mem_sdiff.mp hw'Q).2 (mem_union_left _ (mem_union_left _ (mem_sdiff.mp h1).1))
                exact (mem_sdiff.mp hw'Q).2 (mem_union_left _ (mem_union_right _ (mem_erase.mp h2).2))
              · exact (mem_sdiff.mp hw'Q).2 (mem_union_left _ (mem_erase.mp hp_base).2)
            have hle2 := (hQ_partner w' hw'Q c' p hwp hM').2.2.2 hpW
            have hsum : ∑ c : Fin 4, deg (N c) p = (univ.filter fun c : Fin 4 => deg (N c) p = 1).card := by
              rw [card_filter]; refine sum_congr rfl fun c _ => ?_
              have := deg_matching_le_one (hV.2.1 c) p
              by_cases h1 : deg (N c) p = 1
              · simp [h1]
              · simp [h1]; omega
            omega
        _ = 2 * P0.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hMP_zv_le : MP_zv.card ≤ if zv ∈ Wset L then 1 else 2 := by
      have hinj : Set.InjOn (fun q : ↑Mpairs => q.1.1) ↑MP_zv := by
        intro q1 h1 q2 h2 hc_eq
        dsimp only at hc_eq
        have hp1 : fp q1.1 q1.2 = zv := (mem_filter.mp (mem_coe.mp h1)).2.1
        have hp2 : fp q2.1 q2.2 = zv := (mem_filter.mp (mem_coe.mp h2)).2.1
        have hM1' : ({q1.1.2, zv} : Block) ∈ N q1.1.1 := hp1 ▸ hfp_M q1.1 q1.2
        have hM2' : ({q2.1.2, zv} : Block) ∈ N q1.1.1 := by rw [hc_eq, ← hp2]; exact hfp_M q2.1 q2.2
        have he_eq : ({q1.1.2, zv} : Block) = {q2.1.2, zv} := by
          by_contra hne
          exact disjoint_left.mp (hV.2.1 q1.1.1 _ hM1' _ hM2' hne)
            (mem_insert_of_mem (mem_singleton_self zv)) (mem_insert_of_mem (mem_singleton_self zv))
        have hw_in : q1.1.2 ∈ ({q2.1.2, zv} : Block) := he_eq ▸ mem_insert_self q1.1.2 _
        simp only [mem_insert, mem_singleton] at hw_in
        have hw_eq : q1.1.2 = q2.1.2 := hw_in.resolve_right (hp1 ▸ (hfp_ne q1.1 q1.2).symm)
        exact Subtype.ext (Prod.ext hc_eq hw_eq)
      split_ifs with hzvW
      · -- zv ∈ Wset L: if MP_zv is nonempty, then h(zv) ≤ 2, and deg (N cA1) zv = 1, so ≤ 1 color ≠ cA1!
        by_cases hemp : MP_zv.card = 0
        · omega
        · obtain ⟨q0, hq0⟩ := card_pos.mp (by omega : 0 < MP_zv.card)
          have hq0' := mem_filter.mp hq0
          have hq0W := (mem_product.mp (mem_filter.mp q0.2).1).2
          have hle2 := (hQ_partner q0.1.2 hq0W q0.1.1 zv (hq0'.2.1 ▸ hfp_ne q0.1 q0.2) (hq0'.2.1 ▸ hfp_M q0.1 q0.2)).2.2.2 hzvW
          have hsub : MP_zv.image (fun q => q.1.1) ⊆ (univ.filter fun c : Fin 4 => deg (N c) zv = 1).erase cA1 := by
            intro c hc; obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
            have hq' := mem_filter.mp hq
            exact mem_erase.mpr ⟨hq'.2.2.1, mem_filter.mpr ⟨mem_univ _, (deg_matching_eq_one_iff (hV.2.1 q.1.1) zv).mpr
              ⟨{q.1.2, zv}, hq'.2.1 ▸ hfp_M q.1 q.2, mem_insert_of_mem (mem_singleton_self zv)⟩⟩⟩
          have hcA1_in : cA1 ∈ univ.filter (fun c : Fin 4 => deg (N c) zv = 1) :=
            mem_filter.mpr ⟨mem_univ _, (deg_matching_eq_one_iff (hV.2.1 cA1) zv).mpr ⟨{v, zv}, hzv_M, mem_insert_of_mem (mem_singleton_self zv)⟩⟩
          have hsum : ∑ c : Fin 4, deg (N c) zv = (univ.filter fun c : Fin 4 => deg (N c) zv = 1).card := by
            rw [card_filter]; refine sum_congr rfl fun c _ => ?_
            have := deg_matching_le_one (hV.2.1 c) zv
            by_cases h1 : deg (N c) zv = 1
            · simp [h1]
            · simp [h1]; omega
          calc MP_zv.card = (MP_zv.image fun q => q.1.1).card := (card_image_of_injOn hinj).symm
            _ ≤ ((univ.filter fun c : Fin 4 => deg (N c) zv = 1).erase cA1).card := card_le_card hsub
            _ ≤ 1 := by rw [card_erase_of_mem hcA1_in]; omega
      · -- zv ∉ Wset L: image of q.1.1 lies in {cB0, cB1} (size 2)!
        have hsub : MP_zv.image (fun q => q.1.1) ⊆ {cB0, cB1} := by
          intro c hc; obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
          have hq' := mem_filter.mp hq
          have hcm : q.1.1 ∈ ({cA0, cA1, cB0, cB1} : Finset (Fin 4)) := h4cols.symm ▸ mem_univ _
          simp only [mem_insert, mem_singleton] at hcm ⊢
          rcases hcm with h | h | h | h
          · exact (hzvW (hq'.2.2.2 h)).elim
          · exact (hq'.2.2.1 h).elim
          · exact Or.inl h
          · exact Or.inr h
        calc MP_zv.card = (MP_zv.image fun q => q.1.1).card := (card_image_of_injOn hinj).symm
          _ ≤ ({cB0, cB1} : Finset (Fin 4)).card := card_le_card hsub
          _ = 2 := card_pair hc_ne.2.2.2.2.2
    have hMP_u_le : MP_u.card ≤ if bu1 = bu2 then 2 else 0 := by
      split_ifs with hA
      · have hinj : Set.InjOn (fun q : ↑Mpairs => fp q.1 q.2) ↑MP_u := by
          intro q1 h1 q2 h2 hp_eq
          dsimp only at hp_eq
          have hc1 : q1.1.1 = cB1 := (mem_filter.mp (mem_coe.mp h1)).2.2.2
          have hc2 : q2.1.1 = cB1 := (mem_filter.mp (mem_coe.mp h2)).2.2.2
          have hM1' : ({q1.1.2, fp q1.1 q1.2} : Block) ∈ N cB1 := hc1 ▸ hfp_M q1.1 q1.2
          have hM2' : ({q2.1.2, fp q1.1 q1.2} : Block) ∈ N cB1 := by rw [hp_eq, ← hc2]; exact hfp_M q2.1 q2.2
          have he_eq : ({q1.1.2, fp q1.1 q1.2} : Block) = {q2.1.2, fp q1.1 q1.2} := by
            by_contra hne
            exact disjoint_left.mp (hV.2.1 cB1 _ hM1' _ hM2' hne)
              (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
          have hw_in : q1.1.2 ∈ ({q2.1.2, fp q1.1 q1.2} : Block) := he_eq ▸ mem_insert_self q1.1.2 _
          simp only [mem_insert, mem_singleton] at hw_in
          exact Subtype.ext (Prod.ext (hc1.trans hc2.symm) (hw_in.resolve_right (hfp_ne q1.1 q1.2).symm))
        have hsub : MP_u.image (fun q => fp q.1 q.2) ⊆ {u1, u2} := by
          intro x hx; obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
          rcases (mem_filter.mp hq).2.2.1 with h | h <;> simp [h]
        calc MP_u.card = (MP_u.image fun q => fp q.1 q.2).card := (card_image_of_injOn hinj).symm
          _ ≤ ({u1, u2} : Block).card := card_le_card hsub
          _ = 2 := card_pair hu12
      · have hemp : MP_u = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro q hq; exact hA (mem_filter.mp hq).2.1
        rw [hemp]; simp
    have hcov_all : Mpairs.attach ⊆ MP_P0 ∪ MP_zv ∪ MP_u := fun q _ => by
      rcases hfp_class q.1 q.2 with h1 | h2 | h3
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_attach _ _, h1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_attach _ _, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_attach _ _, h3⟩)
    have htot_le : Mpairs.card ≤ MP_P0.card + MP_zv.card + MP_u.card := by
      have h1 := card_le_card hcov_all; rw [card_attach] at h1
      exact h1.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    -- Single-color bounds on mQ cA0, mQ cA1, and mQ cA0 + mQ cB0:
    have hm_cA0 : mQ cA0 ≤ P0.card + (if zv ∈ Wset L then 1 else 0) := by
      let S := Mpairs.attach.filter fun q => q.1.1 = cA0
      have hScard : S.card = mQ cA0 := by
        refine card_bij (fun q _ => q.1.2) (fun q hq => by
          have hc := (mem_filter.mp hq).2
          exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp q.2).1).2, hc ▸ (mem_filter.mp q.2).2⟩)
          (fun q1 h1 q2 h2 hw => Subtype.ext (Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hw))
          (fun w hw => ⟨⟨(cA0, w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩)
      have hinj : Set.InjOn (fun q : ↑Mpairs => fp q.1 q.2) ↑S := by
        intro q1 h1 q2 h2 hp_eq
        dsimp only at hp_eq
        have hc1 := (mem_filter.mp (mem_coe.mp h1)).2; have hc2 := (mem_filter.mp (mem_coe.mp h2)).2
        have hM1' : ({q1.1.2, fp q1.1 q1.2} : Block) ∈ N cA0 := hc1 ▸ hfp_M q1.1 q1.2
        have hM2' : ({q2.1.2, fp q1.1 q1.2} : Block) ∈ N cA0 := by rw [hp_eq, ← hc2]; exact hfp_M q2.1 q2.2
        have he_eq : ({q1.1.2, fp q1.1 q1.2} : Block) = {q2.1.2, fp q1.1 q1.2} := by
          by_contra hne
          exact disjoint_left.mp (hV.2.1 cA0 _ hM1' _ hM2' hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        have hw_in : q1.1.2 ∈ ({q2.1.2, fp q1.1 q1.2} : Block) := he_eq ▸ mem_insert_self q1.1.2 _
        simp only [mem_insert, mem_singleton] at hw_in
        exact Subtype.ext (Prod.ext (hc1.trans hc2.symm) (hw_in.resolve_right (hfp_ne q1.1 q1.2).symm))
      have hsub : S.image (fun q => fp q.1 q.2) ⊆ if zv ∈ Wset L then insert zv P0 else P0 := by
        intro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        have hc := (mem_filter.mp hq).2
        rcases hfp_class q.1 q.2 with h1 | h2 | h3
        · split_ifs; exact mem_insert_of_mem h1; exact h1
        · have hzw := h2.2.2 hc; rw [if_pos hzw, h2.1]; exact mem_insert_self _ _
        · exact (hc_ne.2.2.1 (hc.symm.trans h3.2.2)).elim
      rw [← hScard, ← card_image_of_injOn hinj]
      refine (card_le_card hsub).trans ?_
      split_ifs
      · exact card_insert_le _ _
      · exact le_rfl
    have hm_cA1 : mQ cA1 ≤ P0.card := by
      let S := Mpairs.attach.filter fun q => q.1.1 = cA1
      have hScard : S.card = mQ cA1 := by
        refine card_bij (fun q _ => q.1.2) (fun q hq => by
          have hc := (mem_filter.mp hq).2
          exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp q.2).1).2, hc ▸ (mem_filter.mp q.2).2⟩)
          (fun q1 h1 q2 h2 hw => Subtype.ext (Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hw))
          (fun w hw => ⟨⟨(cA1, w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩⟩,
            mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩)
      have hinj : Set.InjOn (fun q : ↑Mpairs => fp q.1 q.2) ↑S := by
        intro q1 h1 q2 h2 hp_eq
        dsimp only at hp_eq
        have hc1 := (mem_filter.mp (mem_coe.mp h1)).2; have hc2 := (mem_filter.mp (mem_coe.mp h2)).2
        have hM1' : ({q1.1.2, fp q1.1 q1.2} : Block) ∈ N cA1 := hc1 ▸ hfp_M q1.1 q1.2
        have hM2' : ({q2.1.2, fp q1.1 q1.2} : Block) ∈ N cA1 := by rw [hp_eq, ← hc2]; exact hfp_M q2.1 q2.2
        have he_eq : ({q1.1.2, fp q1.1 q1.2} : Block) = {q2.1.2, fp q1.1 q1.2} := by
          by_contra hne
          exact disjoint_left.mp (hV.2.1 cA1 _ hM1' _ hM2' hne)
            (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        have hw_in : q1.1.2 ∈ ({q2.1.2, fp q1.1 q1.2} : Block) := he_eq ▸ mem_insert_self q1.1.2 _
        simp only [mem_insert, mem_singleton] at hw_in
        exact Subtype.ext (Prod.ext (hc1.trans hc2.symm) (hw_in.resolve_right (hfp_ne q1.1 q1.2).symm))
      have hsub : S.image (fun q => fp q.1 q.2) ⊆ P0 := by
        intro p hp; obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        have hc := (mem_filter.mp hq).2
        rcases hfp_class q.1 q.2 with h1 | h2 | h3
        · exact h1
        · exact (h2.2.1 hc).elim
        · exact (hc_ne.2.2.2.2.1 (hc.symm.trans h3.2.2)).elim
      rw [← hScard, ← card_image_of_injOn hinj]
      exact card_le_card hsub
    have hm_A0B0 : mQ cA0 + mQ cB0 ≤ 2 * P0.card + (if zv ∈ Wset L then 1 else 2) := by
      let S := Mpairs.attach.filter fun q => q.1.1 = cA0 ∨ q.1.1 = cB0
      have hScard : S.card = mQ cA0 + mQ cB0 := by
        let SA := Mpairs.attach.filter fun q => q.1.1 = cA0
        let SB := Mpairs.attach.filter fun q => q.1.1 = cB0
        have hdisj : Disjoint SA SB := by
          rw [disjoint_left]; intro q h1 h2; exact hc_ne.2.1 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
        have hun : SA ∪ SB = S := by
          ext q; simp only [SA, SB, S, mem_union, mem_filter]
          exact ⟨fun h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact ⟨h1, Or.inl h2⟩; exact ⟨h1, Or.inr h2⟩,
                 fun ⟨h1, h2⟩ => by rcases h2 with h2 | h2; exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩⟩
        have hA_c : SA.card = mQ cA0 :=
          card_bij (fun q _ => q.1.2)
            (fun q hq => mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp q.2).1).2, (mem_filter.mp hq).2 ▸ (mem_filter.mp q.2).2⟩)
            (fun q1 h1 q2 h2 hw => Subtype.ext (Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hw))
            (fun w hw => ⟨⟨(cA0, w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩⟩,
              mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩)
        have hB_c : SB.card = mQ cB0 :=
          card_bij (fun q _ => q.1.2)
            (fun q hq => mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp q.2).1).2, (mem_filter.mp hq).2 ▸ (mem_filter.mp q.2).2⟩)
            (fun q1 h1 q2 h2 hw => Subtype.ext (Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hw))
            (fun w hw => ⟨⟨(cB0, w), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, (mem_filter.mp hw).1⟩, (mem_filter.mp hw).2⟩⟩,
              mem_filter.mpr ⟨mem_attach _ _, rfl⟩, rfl⟩)
        rw [← hun, card_union_of_disjoint hdisj, hA_c, hB_c]
      have hsub : S ⊆ MP_P0 ∪ MP_zv := fun q hq => by
        have hc := (mem_filter.mp hq).2
        rcases hfp_class q.1 q.2 with h1 | h2 | h3
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_attach _ _, h1⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_attach _ _, h2⟩)
        · rcases hc with h | h
          · exact (hc_ne.2.2.1 (h.symm.trans h3.2.2)).elim
          · exact (hc_ne.2.2.2.2.2 (h.symm.trans h3.2.2)).elim
      rw [← hScard]
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    exact ⟨hm_cA0, hm_cA1, hm_A0B0, by omega⟩
  -- Feed everything to q_counting_contradiction!
  have hS_le7 : S_avail.card ≤ 7 := by omega
  refine q_counting_contradiction hlin hc3 hFc_le2 Q S_avail cA0 cA1 cB0 cB1 h4cols hc_ne
    hQ_sub_S hQ_35 isSubA (fun hB => (hQ_card_bounds.2 (of_decide_eq_false hB)).1) hb_in_S h1blk_A0 h1blk_B0 hkB0_le4 ⟨hS_ge5, hS_le7⟩ ?_
  have h0 := hkm_eq cA0; have h1 := hkm_eq cA1; have h2 := hkm_eq cB0; have h3 := hkm_eq cB1
  have hp0_eq : 7 - S_avail.card = P0.card := by omega
  -- Helper: check when zv ∈ Wset L is forced!
  have hzv_in_W_of_Q3 : bu1 = bu2 → Q.card = 3 → zv ∈ Wset L := fun hA hQ3 => by
    by_contra hnotW
    have hbv_sub_W : bv ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bv, hbv_3, hz⟩
    have hbu1_sub_W : bu1 ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bu1, hbu1_3, hz⟩
    have hQeq : Q = Wset L \ (bu1 ∪ bv) := by
      dsimp only [Q]; rw [if_pos hA]; ext w; simp only [mem_sdiff, mem_union, mem_singleton]
      constructor
      · rintro ⟨hwW, hnot⟩; exact ⟨hwW, fun h => hnot (Or.inl h)⟩
      · rintro ⟨hwW, hnot⟩; exact ⟨hwW, by rintro (h | rfl); exact hnot h; exact hnotW hwW⟩
    have hle6 : (bu1 ∪ bv).card ≤ 6 := (card_union_le _ _).trans (by rw [hbu1_c3, hbv_c3])
    have hs := card_sdiff_add_card_eq_card (union_subset hbu1_sub_W hbv_sub_W)
    rw [← hQeq, hw10] at hs; omega
  have hzv_in_W_of_SubB_Q4 : bu1 ≠ bu2 → Q.card = 4 → zv ∈ Wset L := fun hB hQ4 => by
    by_contra hnotW
    have hbv_sub_W : bv ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bv, hbv_3, hz⟩
    have hQeq : Q = Wset L \ (bv ∪ {u1, u2}) := by
      dsimp only [Q]; rw [if_neg hB]; ext w; simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hwW, hnot⟩
        refine ⟨hwW, fun h => hnot ?_⟩
        rcases h with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
      · rintro ⟨hwW, hnot⟩; exact ⟨hwW, by rintro (h1 | rfl | rfl | rfl); exact hnot (Or.inl h1); exact hnot (Or.inr (Or.inl rfl)); exact hnot (Or.inr (Or.inr rfl)); exact hnotW hwW⟩
    have h5 : (bv ∪ {u1, u2}).card = 5 := by
      have hd : Disjoint bv {u1, u2} := by
        rw [disjoint_right]; intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl; exact hu1_nbv; exact hu2_nbv
      rw [card_union_of_disjoint hd, hbv_c3, card_pair hu12]
    have hsub : bv ∪ {u1, u2} ⊆ Wset L := union_subset hbv_sub_W (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exact hu1W; exact hu2W)
    have hs := card_sdiff_add_card_eq_card hsub
    rw [← hQeq, h5, hw10] at hs; omega
  have hzv_not_W_of_Q5 : Q.card = 5 → zv ∉ Wset L ∨ (bu1 = bu2 ∧ zv ∈ bu1 ∪ bv) ∨ (bu1 ≠ bu2 ∧ zv ∈ bv ∪ {u1, u2}) := fun hQ5 => by
    by_cases hA : bu1 = bu2
    · by_cases hzW : zv ∈ Wset L
      · by_cases hzU : zv ∈ bu1 ∪ bv
        · exact Or.inr (Or.inl ⟨hA, hzU⟩)
        · exfalso
          have hbv_sub_W : bv ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bv, hbv_3, hz⟩
          have hbu1_sub_W : bu1 ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bu1, hbu1_3, hz⟩
          have hge5 : 5 ≤ (bu1 ∪ bv).card := by
            have hu := card_inter_add_card_union bu1 bv
            have hne : bu1 ≠ bv := fun h => hu1_nbv (h ▸ hu1_bu1)
            have hi := hlin bu1 (mem_filter.mp hbu1_3).1 bv (mem_filter.mp hbv_3).1 hne; omega
          have hge6 : 6 ≤ (bu1 ∪ bv ∪ {zv}).card := by
            rw [union_singleton, card_insert_of_notMem hzU]; omega
          have hsub : bu1 ∪ bv ∪ {zv} ⊆ Wset L := union_subset (union_subset hbu1_sub_W hbv_sub_W) (singleton_subset_iff.mpr hzW)
          have hQeq : Q = Wset L \ (bu1 ∪ bv ∪ {zv}) := by dsimp only [Q]; rw [if_pos hA]
          have hs := card_sdiff_add_card_eq_card hsub; rw [← hQeq, hw10] at hs; omega
      · exact Or.inl hzW
    · by_cases hzW : zv ∈ Wset L
      · by_cases hzU : zv ∈ bv ∪ {u1, u2}
        · exact Or.inr (Or.inr ⟨hA, hzU⟩)
        · exfalso
          have hbv_sub_W : bv ⊆ Wset L := fun z hz => mem_biUnion.mpr ⟨bv, hbv_3, hz⟩
          have h5 : (bv ∪ {u1, u2}).card = 5 := by
            have hd : Disjoint bv {u1, u2} := by
              rw [disjoint_right]; intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl; exact hu1_nbv; exact hu2_nbv
            rw [card_union_of_disjoint hd, hbv_c3, card_pair hu12]
          have hsub : (bv ∪ {u1, u2, zv}) ⊆ Wset L := by
            intro z hz; simp only [mem_union, mem_insert, mem_singleton] at hz
            rcases hz with h1 | rfl | rfl | rfl; exact hbv_sub_W h1; exact hu1W; exact hu2W; exact hzW
          have h6 : (bv ∪ {u1, u2, zv}).card = 6 := by
            have heq : bv ∪ {u1, u2, zv} = insert zv (bv ∪ {u1, u2}) := by
              ext z; simp only [mem_union, mem_insert, mem_singleton]
              exact ⟨fun h => by rcases h with h1 | h2 | h3 | h4; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inr (Or.inr h3)); exact Or.inl h4,
                     fun h => by rcases h with h4 | h1 | h2 | h3; exact Or.inr (Or.inr (Or.inr h4)); exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3))⟩
            rw [heq, card_insert_of_notMem hzU, h5]
          have hQeq : Q = Wset L \ (bv ∪ {u1, u2, zv}) := by dsimp only [Q]; rw [if_neg hA]
          have hs := card_sdiff_add_card_eq_card hsub; rw [← hQeq, h6, hw10] at hs; omega
      · exact Or.inl hzW
  -- Note: if zv ∈ bv, impossible (since {v, zv} ∈ E2 L contradicts v, zv ∈ bv!).
  have hzv_nbv : zv ∉ bv := fun hz => by
    have hE2 := hV.1 cA1 hzv_M
    have h2 := hlin bv (mem_filter.mp hbv_3).1 {v, zv} (mem_filter.mp hE2).1 (fun h => by have hc2 := (mem_filter.mp hE2).2; rw [← h] at hc2; omega)
    have hsub : ({v, zv} : Block) ⊆ bv ∩ {v, zv} := fun z hz' => by
      have hz0 := hz'
      simp only [mem_insert, mem_singleton] at hz'; rcases hz' with h1 | h2
      · exact mem_inter.mpr ⟨h1 ▸ hv_bv, hz0⟩
      · exact mem_inter.mpr ⟨h2 ▸ hz, hz0⟩
    have := card_le_card hsub; rw [card_pair hzv_ne.symm] at this; omega
  have hzv_nu12 : zv ≠ u1 ∧ zv ≠ u2 := ⟨fun h => (mem_sdiff.mp hu1vG).2 (mem_biUnion.mpr ⟨cA1, mem_univ cA1, by rw [pair_comm]; exact h ▸ hzv_M⟩),
    fun h => (mem_sdiff.mp hu2vG).2 (mem_biUnion.mpr ⟨cA1, mem_univ cA1, by rw [pair_comm]; exact h ▸ hzv_M⟩)⟩
  -- Also if bu1 = bu2 and zv ∈ bu1: then zv ∈ bu1 \ {u1, u2} ⊆ P0_base, so if P0 = ∅ then zv ∉ P0 ⇒ 0 edges from Q to zv too!
  -- Actually in that case (Q.card = 5, P0 = ∅), if zv ∈ bu1 \ {u1, u2}, then zv ∈ P0_base and P0 = ∅ ⇒ NO w ∈ Q matches to zv in ANY color, so mQ cA0 = 0!
  have hmQ_cA0_of_P0_0 : P0.card = 0 → (bu1 = bu2 → zv ∈ bu1 → mQ cA0 = 0) := fun hP0 hA hzb => by
    have hzv_base : zv ∈ P0_base := by
      dsimp only [P0_base]; rw [if_pos hA]
      exact mem_union_left _ (mem_sdiff.mpr ⟨hzb, by simp [hzv_nu12.1, hzv_nu12.2]⟩)
    have hzv_nP0 : zv ∉ P0 := fun h => by rw [card_eq_zero.mp hP0] at h; exact notMem_empty zv h
    have hno_zv : ∀ w ∈ Q, ({w, zv} : Block) ∉ N cA0 := fun w hw hM =>
      hzv_nP0 (mem_filter.mpr ⟨hzv_base, cA0, w, hw, hM⟩)
    -- Then mQ cA0 = 0 because every w ∈ Q matched in cA0 must match to P0 (empty!) or zv (forbidden!)!
    by_contra hpos
    dsimp only [mQ] at hpos
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (Q.filter fun w => deg (N cA0) w = 1).card)
    have hw' := mem_filter.mp hw
    obtain ⟨e, heM, hwe⟩ := (deg_matching_eq_one_iff (hV.2.1 cA0) w).mp hw'.2
    obtain ⟨p, hpw, rfl⟩ := pair_card_eq_two_mem (mem_filter.mp (hV.1 cA0 heM)).2 hwe
    have hpr := hQ_partner w hw'.1 cA0 p hpw heM
    have hpW : p ∈ Wset L := by
      by_contra hnotW
      have hpin : p ∈ ({c0, c1} : Block) := hnotW_eq ▸ mem_sdiff.mpr ⟨mem_univ p, hnotW⟩
      simp only [mem_insert, mem_singleton] at hpin
      rcases hpin with rfl | rfl; exact (hpr.2.1 (Or.inl rfl)).1 rfl; exact (hpr.2.1 (Or.inl rfl)).2 rfl
    have hpz : p ≠ zv := fun h => hno_zv w hw'.1 (h ▸ heM)
    have hpv' : p ≠ v := fun h => (mem_sdiff.mp (hV.2.2.2.1 cA0 {w, p} heM (mem_insert_of_mem (mem_singleton_self p)))).2
      (h ▸ mem_biUnion.mpr ⟨⟨bv, hbv_3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hv_bv⟩)
    have hpu1' : p ≠ u1 := fun h => (deg_matching_eq_zero_iff (hV.2.1 cA0) u1).mp
      hfree_u1_A0.2 {w, p} heM (h ▸ mem_insert_of_mem (mem_singleton_self p))
    have hpu2' : p ≠ u2 := fun h => (deg_matching_eq_zero_iff (hV.2.1 cA0) u2).mp
      hfree_u2_A0.2 {w, p} heM (h ▸ mem_insert_of_mem (mem_singleton_self p))
    have hp_nQ : p ∉ Q := hpr.1
    dsimp only [Q] at hp_nQ; rw [if_pos hA] at hp_nQ
    have hm : p ∈ bu1 ∪ bv ∪ {zv} := by by_contra h; exact hp_nQ (mem_sdiff.mpr ⟨hpW, h⟩)
    simp only [mem_union, mem_singleton] at hm
    have hp_base : p ∈ P0_base := by
      dsimp only [P0_base]; rw [if_pos hA]
      rcases hm with (h1 | h2) | h3
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h1, by simp [hpu1', hpu2']⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hpv', h2⟩)
      · exact (hpz h3).elim
    have hpP0 : p ∈ P0 := mem_filter.mpr ⟨hp_base, cA0, w, hw'.1, heM⟩
    rw [card_eq_zero.mp hP0] at hpP0; exact notMem_empty p hpP0
  constructor
  · intro hsubA
    have hAeq : bu1 = bu2 := of_decide_eq_true hsubA
    obtain ⟨hm0, hm1, hm02, hmtot⟩ := hmQ_bounds
    rw [if_pos hAeq] at hmtot
    refine ⟨fun hQ3 => ?_, fun hQ4 => ?_, fun hQ5 => ?_⟩
    · have hzW := hzv_in_W_of_Q3 hAeq hQ3
      rw [if_pos hzW] at hm02 hmtot
      exact ⟨by omega, fun hp0 => by omega⟩
    · refine ⟨by split_ifs at hmtot <;> omega, fun hp0 => ?_⟩
      by_cases hzW : zv ∈ Wset L
      · rw [if_pos hzW] at hm02; right; omega
      · rw [if_neg hzW] at hm0; left; omega
    · refine ⟨by split_ifs at hmtot <;> omega, fun hp0 => ?_⟩
      rcases hzv_not_W_of_Q5 hQ5 with hnotW | ⟨_, hzbv⟩ | ⟨hB, _⟩
      · rw [if_neg hnotW] at hm0; omega
      · rcases mem_union.mp hzbv with hzb | hzv'
        · have := hmQ_cA0_of_P0_0 (by omega) hAeq hzb; omega
        · exact (hzv_nbv hzv').elim
      · exact (hB hAeq).elim
  · intro hsubB
    have hBne : bu1 ≠ bu2 := of_decide_eq_false hsubB
    obtain ⟨hm0, hm1, _, hmtot⟩ := hmQ_bounds
    rw [if_neg hBne] at hmtot
    refine ⟨fun hQ4 => ?_, fun hQ5 => ?_⟩
    · have hzW := hzv_in_W_of_SubB_Q4 hBne hQ4
      rw [if_pos hzW] at hm0 hmtot
      exact ⟨by omega, fun hp0 => by omega⟩
    · rcases hzv_not_W_of_Q5 hQ5 with hnotW | ⟨hA, _⟩ | ⟨_, hzu⟩
      · rw [if_neg hnotW] at hm0 hmtot; exact ⟨by omega, fun hp0 => by omega⟩
      · exact (hBne hA).elim
      · exfalso; simp only [mem_union, mem_insert, mem_singleton] at hzu
        rcases hzu with h1 | h2 | h3
        · exact hzv_nbv h1
        · exact hzv_nu12.1 h2
        · exact hzv_nu12.2 h3

theorem solve_H1 (L : Space)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hm4 : 4 ≤ (L3 L).card)
    (hw10 : (Wset L).card = 10)
    (c3 : ↑(L3 L) → Fin 4)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hFc_le2 : ∀ c : Fin 4, ((L3 L).attach.filter fun A => c3 A = c).card ≤ 2)
    (N₀ : Fin 4 → Space)
    (hN0L2 : ∀ c, N₀ c ⊆ E2 L)
    (hN0match : ∀ c, ∀ e₁ ∈ N₀ c, ∀ e₂ ∈ N₀ c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0L3 : ∀ (A : ↑(L3 L)) e, e ∈ N₀ (c3 A) → Disjoint A.1 e)
    (hcone12 : ∀ v ∉ Wset L, 4 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N₀).card ≤ 12)
    (hcone11 : ∃ c₁ ∉ Wset L, ∀ v ∉ Wset L, v ≠ c₁ → 4 + ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N₀).card ≤ 11) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  obtain ⟨c1, hc1W, hc11⟩ := hcone11
  have hcomp2 : (univ \ Wset L).card = 2 := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hw10]
  have hc1_in : c1 ∈ univ \ Wset L := mem_sdiff.mpr ⟨mem_univ c1, hc1W⟩
  obtain ⟨c0, hc0e⟩ := card_pos.mp (by rw [card_erase_of_mem hc1_in, hcomp2]; omega : 0 < ((univ \ Wset L).erase c1).card)
  have hc01 : c0 ≠ c1 := (mem_erase.mp hc0e).1
  have hc0W : c0 ∉ Wset L := (mem_sdiff.mp (mem_erase.mp hc0e).2).2
  have hdeg_eq : ∀ (N : Fin 4 → Space) (v : Fin 12),
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = deg (Grem L N) v := fun N v => by
    congr 1; ext e; simp only [Grem, E2, inc, mem_sdiff, mem_filter]; tauto
  have hN0c0 : deg (Grem L N₀) c0 ≤ 7 := by have := hc11 c0 hc0W hc01; rw [hdeg_eq] at this; omega
  have hN0c1 : deg (Grem L N₀) c1 ≤ 8 := by have := hcone12 c1 hc1W; rw [hdeg_eq] at this; omega
  obtain ⟨N, hV, hmin⟩ := exists_min_valid N₀ hN0L2 hN0match hN0L3 hN0c0 hN0c1
  have hdeg8 := deg_Grem_le_eight_of_min hsize hlin hcov hw10 hc3 hc0W hc1W hc01 hV hmin
  have hfor := forest_tight_of_min hsize hlin hcov hm4 hw10 hc3 hFc_le2 hc0W hc1W hc01 hV hmin
  refine E19H2R1Analytic.color_of_match_absorb_fournier_12 L hsize 4 (by omega) c3 N hc3 hV.2.1 ?_ ?_ ?_
  · intro A e he
    rw [disjoint_left]; intro w hwA hwe
    exact (mem_sdiff.mp (hV.2.2.2.1 (c3 A) e he hwe)).2 (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hwA⟩)
  · intro v; rw [hdeg_eq]; have := hdeg8 v; omega
  · intro B hBT hBne
    refine hfor B ?_ hBne
    intro v hv; have := (mem_filter.mp (hBT hv)).2; rw [hdeg_eq] at this
    exact mem_filter.mpr ⟨mem_univ v, by omega⟩

end E19H21H1

end

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro L hsize hlin hcov _hle5 _hLcard hm4 hw10 c3 hc3 hFc_le2 _hm0 _hm1
    N hNL2 hNmatch hNL3 hcone12 hcone11 _hw8
  exact E19H21H1.solve_H1 L hsize hlin hcov hm4 hw10 c3 hc3 hFc_le2 N hNL2 hNmatch hNL3 hcone12 hcone11
